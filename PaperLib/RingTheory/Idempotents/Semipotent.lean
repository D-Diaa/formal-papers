module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.Idempotents.Peirce
public import PaperLib.RingTheory.Noetherian.FormalTriangular
public import PaperLib.RingTheory.LocalRing.Semilocal.Semipotent
public import PaperLib.RingTheory.Idempotents.VonNeumannRegular.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import TauCeti.RingTheory.Jacobson.Semiperfect

import PaperLib.RingTheory.Idempotents.Equivalence
import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
import PaperLib.RingTheory.Semisimple.Homological
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import TauCeti.RingTheory.Idempotents.Semiperfect
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Potent Rings, Semipotent Permanence, Regularity Bridges, Levitzki's Lemma, and Clean Corners

This module builds on the canonical semipotent ($I_0$) ring predicate `PaperLib.IsSemipotentRing`
from `PaperLib.RingTheory.LocalRing.Semilocal.Semipotent`, together with the canonical regularity
classes in `PaperLib.RingTheory.Idempotents.VonNeumannRegular.Basic`
(`PaperLib.Ring.IsStronglyRegular`, `PaperLib.Ring.IsUnitRegular`, `PaperLib.Ring.IsPiRegular`,
`PaperLib.Ring.IsSemiRegular`) and the clean/exchange hierarchy in
`PaperLib.RingTheory.Idempotents.CleanExchange`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Semipotent permanence and potent rings (`\label{subsec:idem-semipotent-classes}`)**:
   `Ring.IsPotentRing` (extending `IsSemipotentRing`), Jacobson-quotient and corner permanence for
   `IsSemipotentRing`, `MulOpposite`/`Prod` instances and equivalences for `IsSemipotentRing` and
   `Ring.IsPotentRing`, and `RingEquiv` invariance of `Ring.IsPotentRing`.
2. **Regularity, exchange, local, and Jacobson bridges
   (`\label{subsec:idem-semipotent-bridges}`)**:
   Nicholson's `Ring.isSemiRegular_iff_exists_sub_mem_jacobson`, `MulOpposite`/`Prod` permanence
   for `PaperLib.Ring.IsSemiRegular`, `Ring.IsExchangeRing.toIsPotentRing`,
   `Ring.IsStronglyRegular.toIsStronglyCleanRing`, `IsLocalRing.toIsSemiRegular`, and Jacobson's
   $x^k = x$ theorem.
3. **Levitzki's matrix-units theorem (`\label{subsec:idem-semipotent-levitzki}`)** and
   **Han--Nicholson and Camillo--Yu (`\label{subsec:idem-semipotent-clean-corners}`)**:
   $2 \times 2$ matrix-corner extraction for semipotent semiprimitive rings, corner cleanness, and
   cleanness of semiperfect, semiprimary, and left Artinian rings.
4. **Concrete positive and separation witnesses (`\label{subsec:idem-semipotent-witnesses}`)**:
   `ℤ`, `ZMod n`, `Matrix (Fin 2) (Fin 2) ℚ`, `Module.End ℚ (ℕ →₀ ℚ)`, and
   `FormalTriangular ℚ ℚ ℚ`.

## Main declarations

* `Ring.IsPotentRing`, `Ring.isPotentRing_iff`.
* `Ring.isSemipotentRing_quotient_jacobson`, `Ring.isSemipotentRing_mulOpposite`,
  `Ring.isSemipotentRing_prod`, `Ring.instIsPotentRingMulOpposite`,
  `Ring.instIsPotentRingProd`, `IsIdempotentElem.isSemipotentRing_corner`,
  `RingEquiv.isPotentRing_iff`, `MulOpposite.isPotentRing_iff`, `Prod.isSemipotentRing_iff`,
  `Prod.isPotentRing_iff`.
* `MulOpposite.isSemiRegular_iff`, `Prod.isSemiRegular_iff`,
  `Ring.isSemiRegular_iff_exists_sub_mem_jacobson`,
  `Ring.mem_jacobson_iff_forall_exists_mul_one_sub`, `Ring.IsExchangeRing.toIsPotentRing`,
  `Ring.IsStronglyRegular.toIsStronglyCleanRing`, `Ring.IsStronglyRegular.toIsCleanRing`,
  `Ring.isStronglyRegular_iff_isVonNeumannRegular_of_commRing`,
  `Ring.isStronglyRegular_of_forall_pow_eq_self`, `Ring.isCleanRing_of_forall_pow_eq_self`,
  `IsLocalRing.toIsSemiRegular`.
* `Ring.exists_isIdempotentElem_corner_ringEquiv_matrix_two`,
  `Ring.isReduced_of_isSemipotentRing_of_jacobson_eq_bot_of_not_matrix_two`,
  `Ring.isReduced_of_isSemipotentRing_of_isIdempotentCentral_of_jacobson_eq_bot`.
* `Ring.IsCleanRing.of_isCleanRing_corner`, `Ring.IsCleanRing.of_completeOrthogonalIdempotents`,
  `Ring.IsCleanRing.of_isSemiperfectRing`, `Ring.IsCleanRing.of_isSemiprimaryRing`,
  `Ring.IsCleanRing.of_isArtinianRing`.
* `Int.not_isPotentRing`, `ZMod.isSemiRegular`, `ZMod.isPotentRing`, `ZMod.isSemipotentRing`,
  `ZMod.isCleanRing_four`, `Matrix.isCleanRing_fin_two_rat`,
  `Module.End.isVonNeumannRegular_of_divisionRing`, `Module.End.isVonNeumannRegular_finsupp_rat`,
  `Module.End.not_isUnitRegular_finsupp_rat`, `FormalTriangular.jacobson_rat_eq_offDiagIdeal`,
  `FormalTriangular.isSemiprimaryRing_rat`, `FormalTriangular.isStronglyCleanRing_rat`,
  `FormalTriangular.isCleanRing_rat`, `FormalTriangular.isSemiRegular_rat`,
  `FormalTriangular.isPotentRing_rat`, `FormalTriangular.isSemipotentRing_rat`,
  `FormalTriangular.not_isIdempotentCentral_rat`, `FormalTriangular.not_isVonNeumannRegular_rat`.
-/

public section

/-! ### 1. Potent Rings and Semipotent Permanence -/

namespace Ring

section ClassDefs
variable (R : Type*) [Ring R]

/-- A ring `R` is *potent* if it is semipotent (`IsSemipotentRing R`) and idempotents lift modulo
`Ring.jacobson R`. -/
class IsPotentRing : Prop extends PaperLib.IsSemipotentRing R where
  /-- Every idempotent in `R ⧸ Ring.jacobson R` lifts to an idempotent of `R`. -/
  exists_isIdempotentElem_mk_eq :
    ∀ e : R ⧸ Ring.jacobson R, IsIdempotentElem e →
      ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson R) f = e

end ClassDefs

section ClassIff
variable {R : Type*} [Ring R]

/-- Unfolding characterization of `Ring.IsPotentRing`. -/
@[grind =] theorem isPotentRing_iff :
    IsPotentRing R ↔ PaperLib.IsSemipotentRing R ∧
      ∀ e : R ⧸ Ring.jacobson R, IsIdempotentElem e →
        ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson R) f = e :=
  ⟨fun h ↦ ⟨h.toIsSemipotentRing, h.exists_isIdempotentElem_mk_eq⟩, fun ⟨_, h2⟩ ↦ ⟨h2⟩⟩

end ClassIff

section PrivateHelpers

private theorem eq_zero_of_isIdempotentElem_mem_jacobson {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) (hJ : e ∈ Ring.jacobson R) : e = 0 :=
  (by simpa [sub_eq_add_neg] using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ
    (-1)) : IsUnit (1 - e)).mul_left_eq_zero.mp he.mul_one_sub_self

private theorem isReduced_of_forall_sq_eq_zero {R : Type*} [MonoidWithZero R]
    (hsq : ∀ x : R, x * x = 0 → x = 0) : IsReduced R where
  eq_zero a ha := by
    obtain ⟨n, hn⟩ := ha
    induction n using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      rcases n with _ | _ | k
      · rw [← one_mul a, (by simpa using hn : (1 : R) = 0), zero_mul]
      · simpa using hn
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : k + 2 ≤ (k + 1) + (k + 1))
        exact ih (k + 1) (Nat.lt_succ_self _) a
          (hsq _ (by rw [← pow_add, hm, pow_add, hn, zero_mul]))

private theorem exists_sq_eq_zero_of_not_isReduced {R : Type*} [MonoidWithZero R]
    (h : ¬ IsReduced R) : ∃ a : R, a ≠ 0 ∧ a * a = 0 := by
  by_contra hno; push Not at hno
  exact h (isReduced_of_forall_sq_eq_zero fun x hx ↦ by_contra fun hx0 ↦ hno x hx0 hx)

private theorem ringEquiv_mem_jacobson_iff {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    {x : R} : φ x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  exact ⟨fun h y ↦ by simpa using (by simpa [map_add, map_one, map_mul] using h (φ y) :
      IsUnit (φ (1 + y * x))).map φ.symm.toMonoidHom,
    fun h z ↦ let ⟨y, hy⟩ := φ.surjective z; by
      simpa [← hy, map_add, map_one, map_mul] using (h y).map φ.toMonoidHom⟩

private def quotientJacobsonRingEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) :
    (R ⧸ Ring.jacobson R) ≃+* (S ⧸ Ring.jacobson S) :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ring.jacobson S)).comp φ.toRingHom) fun _ hx ↦
      (Ideal.Quotient.eq_zero_iff_mem).mpr ((ringEquiv_mem_jacobson_iff φ).mpr hx))
    (Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ring.jacobson R)).comp φ.symm.toRingHom)
      fun _ hy ↦
        (Ideal.Quotient.eq_zero_iff_mem).mpr ((ringEquiv_mem_jacobson_iff φ.symm).mpr hy))
    (by apply Ideal.Quotient.ringHom_ext; ext y : 1; simp)
    (by apply Ideal.Quotient.ringHom_ext; ext x : 1; simp)

@[simp] private theorem quotientJacobsonRingEquiv_mk {R S : Type*} [Ring R] [Ring S]
    (φ : R ≃+* S) (x : R) :
    quotientJacobsonRingEquiv φ (Ideal.Quotient.mk (Ring.jacobson R) x) =
      Ideal.Quotient.mk (Ring.jacobson S) (φ x) := rfl

private theorem lift_idem_ringEquiv_of {A B : Type*} [Ring A] [Ring B] (ψ : A ≃+* B)
    (hlift : ∀ e : A ⧸ Ring.jacobson A, IsIdempotentElem e →
      ∃ f : A, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson A) f = e) :
    ∀ e : B ⧸ Ring.jacobson B, IsIdempotentElem e →
      ∃ f : B, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson B) f = e := fun e he ↦ by
  let eqv := quotientJacobsonRingEquiv ψ
  obtain ⟨f, hf, hmk⟩ := hlift (eqv.symm e) (he.map eqv.symm)
  exact ⟨ψ f, hf.map ψ, by rw [← quotientJacobsonRingEquiv_mk ψ f, hmk, eqv.apply_symm_apply]⟩

private theorem mem_jacobson_prod_iff {R S : Type*} [Ring R] [Ring S] {p : R × S} :
    p ∈ Ring.jacobson (R × S) ↔ p.1 ∈ Ring.jacobson R ∧ p.2 ∈ Ring.jacobson S := by
  simp only [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left, Prod.forall, Prod.fst_add,
    Prod.snd_add, Prod.fst_one, Prod.snd_one, Prod.fst_mul, Prod.snd_mul, Prod.isUnit_iff]
  exact ⟨fun h ↦ ⟨fun x ↦ (h x 0).1, fun y ↦ (h 0 y).2⟩, fun ⟨h1, h2⟩ x y ↦ ⟨h1 x, h2 y⟩⟩

private noncomputable def quotientJacobsonProdEquiv (R S : Type*) [Ring R] [Ring S] :
    ((R × S) ⧸ Ring.jacobson (R × S)) ≃+* (R ⧸ Ring.jacobson R) × (S ⧸ Ring.jacobson S) :=
  let φ : R × S →+* (R ⧸ Ring.jacobson R) × (S ⧸ Ring.jacobson S) :=
    ⟨⟨⟨fun p ↦ (Ideal.Quotient.mk _ p.1, Ideal.Quotient.mk _ p.2), rfl⟩, fun _ _ ↦ rfl⟩, rfl,
      fun _ _ ↦ rfl⟩
  (Ideal.quotEquivOfEq (by
    ext p; change (Ideal.Quotient.mk _ p.1, Ideal.Quotient.mk _ p.2) = 0 ↔ _
    rw [Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
      mem_jacobson_prod_iff] : RingHom.ker φ = Ring.jacobson (R × S)).symm).trans
    (RingHom.quotientKerEquivOfSurjective fun ⟨a, b⟩ ↦
      let ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a
      let ⟨y, hy⟩ := Ideal.Quotient.mk_surjective b; ⟨(x, y), Prod.ext hx hy⟩)

@[simp] private theorem quotientJacobsonProdEquiv_mk {R S : Type*} [Ring R] [Ring S] (p : R × S) :
    quotientJacobsonProdEquiv R S (Ideal.Quotient.mk (Ring.jacobson (R × S)) p) =
      (Ideal.Quotient.mk (Ring.jacobson R) p.1, Ideal.Quotient.mk (Ring.jacobson S) p.2) := rfl

private theorem lift_idem_mulOpposite_iff {R : Type*} [Ring R] :
    (∀ E : Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ, IsIdempotentElem E →
      ∃ F : Rᵐᵒᵖ, IsIdempotentElem F ∧ Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) F = E) ↔
    (∀ e : R ⧸ Ring.jacobson R, IsIdempotentElem e →
      ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson R) f = e) := by
  let eqv := TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv R
  refine ⟨fun h e he ↦ ?_, fun h E hE ↦ ?_⟩
  · obtain ⟨F, hF, hmk⟩ := h (eqv.symm (MulOpposite.op e)) (he.op.map eqv.symm)
    have h1 := (congrArg eqv hmk).trans (eqv.apply_symm_apply _)
    rw [← MulOpposite.op_unop F, TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv_mk] at h1
    exact ⟨F.unop, congrArg MulOpposite.unop hF.eq, MulOpposite.op_injective h1⟩
  · obtain ⟨f, hf, hmk⟩ := h (eqv E).unop (congrArg MulOpposite.unop (hE.map eqv).eq)
    exact ⟨MulOpposite.op f, hf.op, eqv.injective (by
      rw [TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv_mk, hmk, MulOpposite.op_unop])⟩

private theorem lift_idem_prod_iff {R S : Type*} [Ring R] [Ring S] :
    (∀ e : (R × S) ⧸ Ring.jacobson (R × S), IsIdempotentElem e →
      ∃ f : R × S, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson (R × S)) f = e) ↔
    (∀ e : R ⧸ Ring.jacobson R, IsIdempotentElem e →
      ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson R) f = e) ∧
    (∀ e : S ⧸ Ring.jacobson S, IsIdempotentElem e →
      ∃ f : S, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson S) f = e) := by
  let eqv := quotientJacobsonProdEquiv R S
  refine ⟨fun hlift ↦ ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩, fun ⟨hlR, hlS⟩ e he ↦ ?_⟩
  · obtain ⟨f, hf, hmk⟩ :=
      hlift (eqv.symm (e, 0)) (IsIdempotentElem.map (Prod.ext he.eq (mul_zero 0)) eqv.symm)
    exact ⟨f.1, congrArg Prod.fst hf.eq, by simpa [eqv] using congrArg (fun z ↦ (eqv z).1) hmk⟩
  · obtain ⟨f, hf, hmk⟩ :=
      hlift (eqv.symm (0, e)) (IsIdempotentElem.map (Prod.ext (mul_zero 0) he.eq) eqv.symm)
    exact ⟨f.2, congrArg Prod.snd hf.eq, by simpa [eqv] using congrArg (fun z ↦ (eqv z).2) hmk⟩
  · obtain ⟨f1, hf1, hmk1⟩ := hlR (eqv e).1 (congrArg Prod.fst (he.map eqv).eq)
    obtain ⟨f2, hf2, hmk2⟩ := hlS (eqv e).2 (congrArg Prod.snd (he.map eqv).eq)
    exact ⟨(f1, f2), Prod.ext hf1.eq hf2.eq, eqv.injective (by
      rw [quotientJacobsonProdEquiv_mk, hmk1, hmk2, ← Prod.eta (eqv e)])⟩

end PrivateHelpers

section SemipotentAPI
variable {R S : Type*} [Ring R] [Ring S]

/-- The Jacobson quotient `R ⧸ Ring.jacobson R` of a semipotent ring `R` is semipotent. -/
theorem isSemipotentRing_quotient_jacobson [PaperLib.IsSemipotentRing R] :
    PaperLib.IsSemipotentRing (R ⧸ Ring.jacobson R) :=
  PaperLib.isSemipotentRing_iff_exists_mul_right.mpr fun xbar hxbar ↦ by
    rw [Ring.jacobson_quotient_jacobson, Submodule.mem_bot] at hxbar
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    obtain ⟨r, har0, har⟩ := PaperLib.isSemipotentRing_iff_exists_mul_right.mp ‹_› a
      (fun hm ↦ hxbar ((Ideal.Quotient.eq_zero_iff_mem).mpr hm))
    exact ⟨Ideal.Quotient.mk _ r, by
      rw [← map_mul]; intro hmk
      exact har0 (eq_zero_of_isIdempotentElem_mem_jacobson har
        ((Ideal.Quotient.eq_zero_iff_mem).mp hmk)),
      by rw [← map_mul]; exact har.map _⟩

/-- Semipotence is inherited by the opposite ring `Rᵐᵒᵖ`. -/
theorem isSemipotentRing_mulOpposite [PaperLib.IsSemipotentRing R] :
    PaperLib.IsSemipotentRing Rᵐᵒᵖ :=
  PaperLib.isSemipotentRing_mulOpposite_iff.mpr ‹_›

/-- Binary products of semipotent rings are semipotent. -/
theorem isSemipotentRing_prod [PaperLib.IsSemipotentRing R] [PaperLib.IsSemipotentRing S] :
    PaperLib.IsSemipotentRing (R × S) :=
  PaperLib.isSemipotentRing_iff_exists_mul_right.mpr fun p hp ↦ by
    rw [mem_jacobson_prod_iff] at hp
    by_cases h1 : p.1 ∈ Ring.jacobson R
    · obtain ⟨r, her0, her⟩ :=
        PaperLib.isSemipotentRing_iff_exists_mul_right.mp ‹_› p.2 fun h2 ↦ hp ⟨h1, h2⟩
      exact ⟨(0, r), fun h0 ↦ her0 (congrArg Prod.snd h0),
        Prod.ext (by simp) (by simpa [IsIdempotentElem] using her.eq)⟩
    · obtain ⟨r, her0, her⟩ := PaperLib.isSemipotentRing_iff_exists_mul_right.mp ‹_› p.1 h1
      exact ⟨(r, 0), fun h0 ↦ her0 (congrArg Prod.fst h0),
        Prod.ext (by simpa [IsIdempotentElem] using her.eq) (by simp)⟩

/-- Potency is inherited by the opposite ring `Rᵐᵒᵖ`. -/
instance instIsPotentRingMulOpposite [IsPotentRing R] : IsPotentRing Rᵐᵒᵖ where
  toIsSemipotentRing := isSemipotentRing_mulOpposite
  exists_isIdempotentElem_mk_eq :=
    lift_idem_mulOpposite_iff.mpr IsPotentRing.exists_isIdempotentElem_mk_eq

/-- Binary products of potent rings are potent. -/
instance instIsPotentRingProd [IsPotentRing R] [IsPotentRing S] : IsPotentRing (R × S) where
  toIsSemipotentRing := isSemipotentRing_prod
  exists_isIdempotentElem_mk_eq :=
    lift_idem_prod_iff.mpr
      ⟨IsPotentRing.exists_isIdempotentElem_mk_eq, IsPotentRing.exists_isIdempotentElem_mk_eq⟩

end SemipotentAPI
end Ring

namespace IsIdempotentElem

/-- **Corner hereditariness of semipotent rings**: every idempotent corner `he.Corner` of a
semipotent ring `R` is semipotent. -/
theorem isSemipotentRing_corner {R : Type*} [Ring R] [PaperLib.IsSemipotentRing R] {e : R}
    (he : IsIdempotentElem e) : PaperLib.IsSemipotentRing he.Corner :=
  PaperLib.isSemipotentRing_iff_exists_mul_right.mpr fun c hc ↦ by
    obtain ⟨r, hcr0, hcr⟩ := PaperLib.isSemipotentRing_iff_exists_mul_right.mp ‹_› c.1
      (fun hmem ↦ hc (he.mem_jacobson_corner_iff.mpr hmem))
    have hef : e * (c.1 * r) = c.1 * r := by rw [← mul_assoc, he.mul_corner_val]
    let g : he.Corner := c * he.compress r
    have hg1 : g.1 = (c.1 * r) * e := by
      simp only [g, Corner.val_mul, val_compress, ← mul_assoc, he.corner_val_mul]
    refine ⟨he.compress r, fun hg0 ↦ hcr0 ?_, Subtype.ext ?_⟩
    · have hg0' : g.1 = 0 := congrArg Subtype.val hg0
      have hrc0 : c.1 * r * c.1 = 0 := by
        calc c.1 * r * c.1 = c.1 * r * (e * c.1) := by rw [he.mul_corner_val c]
          _ = (c.1 * r * e) * c.1 := by simp only [mul_assoc]
          _ = g.1 * c.1 := by rw [← hg1]
          _ = 0 := by rw [hg0', zero_mul]
      calc c.1 * r = (c.1 * r) * (c.1 * r) := hcr.eq.symm
        _ = (c.1 * r * c.1) * r := by simp only [mul_assoc]
        _ = 0 := by rw [hrc0, zero_mul]
    · change (g * g).1 = g.1
      rw [Corner.val_mul, hg1, mul_assoc (c.1 * r) e ((c.1 * r) * e), ← mul_assoc e (c.1 * r) e,
        hef, ← mul_assoc (c.1 * r) (c.1 * r) e, hcr.eq]

end IsIdempotentElem

namespace RingEquiv
variable {R S : Type*} [Ring R] [Ring S]

/-- Ring isomorphisms preserve and reflect `Ring.IsPotentRing`. -/
theorem isPotentRing_iff (φ : R ≃+* S) : Ring.IsPotentRing R ↔ Ring.IsPotentRing S := by
  rw [Ring.isPotentRing_iff, Ring.isPotentRing_iff, PaperLib.RingEquiv.isSemipotentRing_iff φ]
  exact and_congr_right fun _ ↦
    ⟨Ring.lift_idem_ringEquiv_of φ, Ring.lift_idem_ringEquiv_of φ.symm⟩

end RingEquiv

namespace MulOpposite
variable {R : Type*} [Ring R]

/-- Potency is left-right symmetric. -/
@[simp] theorem isPotentRing_iff : Ring.IsPotentRing Rᵐᵒᵖ ↔ Ring.IsPotentRing R := by
  rw [Ring.isPotentRing_iff, Ring.isPotentRing_iff, PaperLib.isSemipotentRing_mulOpposite_iff,
    Ring.lift_idem_mulOpposite_iff]

/-- Semiregularity is left-right symmetric. -/
@[simp] theorem isSemiRegular_iff :
    PaperLib.Ring.IsSemiRegular Rᵐᵒᵖ ↔ PaperLib.Ring.IsSemiRegular R := by
  rw [PaperLib.Ring.isSemiRegular_iff, PaperLib.Ring.isSemiRegular_iff,
    ((TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv R).isVonNeumannRegular_iff).trans
      PaperLib.MulOpposite.isVonNeumannRegular_iff, Ring.lift_idem_mulOpposite_iff]

end MulOpposite

namespace Prod
variable {R S : Type*} [Ring R] [Ring S]

/-- A binary product `R × S` is semipotent iff both `R` and `S` are semipotent. -/
@[simp, grind =] theorem isSemipotentRing_iff :
    PaperLib.IsSemipotentRing (R × S) ↔
      PaperLib.IsSemipotentRing R ∧ PaperLib.IsSemipotentRing S := by
  refine ⟨fun _ ↦ ⟨PaperLib.isSemipotentRing_iff_exists_mul_right.mpr fun a ha ↦ ?_,
      PaperLib.isSemipotentRing_iff_exists_mul_right.mpr fun b hb ↦ ?_⟩,
    fun ⟨_, _⟩ ↦ Ring.isSemipotentRing_prod⟩
  · obtain ⟨r, har0, har⟩ :=
      PaperLib.isSemipotentRing_iff_exists_mul_right.mp ‹_› (a, (0 : S))
        (fun hm ↦ ha (Ring.mem_jacobson_prod_iff.mp hm).1)
    exact ⟨r.1, fun h0 ↦ har0 (Prod.ext h0 (by simp)), congrArg Prod.fst har.eq⟩
  · obtain ⟨r, hbr0, hbr⟩ :=
      PaperLib.isSemipotentRing_iff_exists_mul_right.mp ‹_› ((0 : R), b)
        (fun hm ↦ hb (Ring.mem_jacobson_prod_iff.mp hm).2)
    exact ⟨r.2, fun h0 ↦ hbr0 (Prod.ext (by simp) h0), congrArg Prod.snd hbr.eq⟩

/-- A binary product `R × S` is potent iff both `R` and `S` are potent. -/
@[simp, grind =] theorem isPotentRing_iff :
    Ring.IsPotentRing (R × S) ↔ Ring.IsPotentRing R ∧ Ring.IsPotentRing S := by
  rw [Ring.isPotentRing_iff, Ring.isPotentRing_iff, Ring.isPotentRing_iff, isSemipotentRing_iff,
    Ring.lift_idem_prod_iff]; tauto

/-- A binary product `R × S` is semiregular iff both `R` and `S` are semiregular. -/
@[simp, grind =] theorem isSemiRegular_iff :
    PaperLib.Ring.IsSemiRegular (R × S) ↔
      PaperLib.Ring.IsSemiRegular R ∧ PaperLib.Ring.IsSemiRegular S := by
  rw [PaperLib.Ring.isSemiRegular_iff, PaperLib.Ring.isSemiRegular_iff,
    PaperLib.Ring.isSemiRegular_iff,
    ((Ring.quotientJacobsonProdEquiv R S).isVonNeumannRegular_iff).trans
      PaperLib.Prod.isVonNeumannRegular_iff, Ring.lift_idem_prod_iff]; tauto

end Prod

/-! ### 2. Bridges with Regularity, Exchange, Clean, and Local Rings -/

namespace Ring
section Bridges
variable {R : Type*} [Ring R]

/-- **Nicholson's characterization of semiregular rings**: `R` is semiregular if and only if for
every `a : R` there exist an idempotent `e = r * a` with `a - a * e ∈ Ring.jacobson R`. -/
theorem isSemiRegular_iff_exists_sub_mem_jacobson :
    PaperLib.Ring.IsSemiRegular R ↔
      ∀ a : R, ∃ e r : R, IsIdempotentElem e ∧ e = r * a ∧ a - a * e ∈ Ring.jacobson R := by
  rw [PaperLib.Ring.isSemiRegular_iff]; set π := Ideal.Quotient.mk (Ring.jacobson R)
  refine ⟨fun ⟨hvnr, hlift⟩ a ↦ ?_, fun h ↦ ⟨⟨fun abar ↦ ?_⟩, fun ebar hebar ↦ ?_⟩⟩
  · obtain ⟨xbar, hxbar⟩ := hvnr.exists_mul_self (π a)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    obtain ⟨f, hf, hmk⟩ := hlift _ (show IsIdempotentElem (π (x * a)) by
      change (π x * π a) * (π x * π a) = π x * π a
      rw [mul_assoc (π x) (π a), ← mul_assoc (π a) (π x) (π a), hxbar])
    have hj : f - x * a ∈ Ring.jacobson R :=
      (Ideal.Quotient.eq_zero_iff_mem).mp (by rw [map_sub, hmk, sub_self])
    obtain ⟨w, hwu⟩ : IsUnit (1 - (f - x * a)) := by
      simpa [sub_eq_add_neg] using
        TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj (-1)
    have hfw : f * (w : R) = f * x * a := by
      calc f * (w : R) = f - f * f + f * (x * a) := by rw [hwu]; noncomm_ring
        _ = f * x * a := by rw [hf.eq, sub_self, zero_add, mul_assoc]
    have h_eq : (↑w⁻¹ : R) * f * (w : R) = (↑w⁻¹ : R) * f * x * a := by simp only [mul_assoc, hfw]
    have hπw : π (w : R) = 1 := by
      rw [hwu, map_sub, map_one, (Ideal.Quotient.eq_zero_iff_mem).mpr hj, sub_zero]
    have hπwinv : π (↑w⁻¹ : R) = 1 := by
      simpa only [map_mul, map_one, hπw, mul_one] using congrArg π w.inv_mul
    refine ⟨(↑w⁻¹ : R) * f * x * a, (↑w⁻¹ : R) * f * x, h_eq ▸ ?_, by simp only [mul_assoc], ?_⟩
    · change (↑w⁻¹ * f * ↑w) * (↑w⁻¹ * f * ↑w) = _
      rw [show ↑w⁻¹ * f * ↑w * (↑w⁻¹ * f * ↑w) = ↑w⁻¹ * ((f * (↑w * ↑w⁻¹)) * f) * ↑w by
        simp only [mul_assoc], w.mul_inv, mul_one, hf.eq]
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← h_eq, map_mul, map_mul, hπwinv,
        hmk, hπw, one_mul, mul_one, map_mul, ← mul_assoc, hxbar, sub_self]
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar; obtain ⟨e, r, _, rfl, hsub⟩ := h a
    have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hsub
    rw [map_sub, sub_eq_zero, map_mul, map_mul, ← mul_assoc] at h0; exact ⟨π r, h0.symm⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ebar; obtain ⟨e, r, he, her, hsub⟩ := h a
    have hae : π a * π e = π a := Eq.symm (sub_eq_zero.mp (by
      rw [← map_mul, ← map_sub]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr hsub))
    have hea : π e * π a = π e := by rw [her, map_mul, mul_assoc, hebar.eq, ← map_mul, ← her]
    refine ⟨IsIdempotentElem.rightShear e a, he.isIdempotentElem_rightShear a, ?_⟩
    rw [IsIdempotentElem.rightShear_def, map_add, map_mul, map_mul, map_sub, map_one,
      mul_assoc, hae, sub_mul, one_mul, hea, add_sub_cancel]

/-- Elementwise left-inverse characterization of the Jacobson radical. -/
theorem mem_jacobson_iff_forall_exists_mul_one_sub {a : R} :
    a ∈ Ring.jacobson R ↔ ∀ x : R, ∃ y : R, y * (1 - x * a) = 1 :=
  ⟨fun h x ↦ let ⟨u, hu⟩ := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h) (-x)
      ⟨↑u⁻¹, by rw [← (by simpa [sub_eq_add_neg] using hu : (u : R) = 1 - x * a), u.inv_mul]⟩,
   fun h ↦ by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]; intro z; obtain ⟨w, hw⟩ := h (-z)
    have h0 : w * (1 - (-z) * a) - 1 = 0 := by rw [hw, sub_self]
    exact ⟨w, Ideal.mem_bot.mpr (by rw [← h0]; noncomm_ring)⟩⟩

/-- **Nicholson's exchange-to-potent implication**: every exchange ring is potent. -/
instance (priority := 100) IsExchangeRing.toIsPotentRing [IsExchangeRing R] : IsPotentRing R where
  exists_isIdempotentElem_mk_eq _ he :=
    IsExchangeRing.exists_isIdempotentElem_mk_eq (Ring.jacobson R) he

/-- Every strongly regular ring is strongly clean. -/
theorem IsStronglyRegular.toIsStronglyCleanRing [PaperLib.Ring.IsStronglyRegular R] :
    IsStronglyCleanRing R :=
  have _ : IsIdempotentCentral R :=
    (PaperLib.Ring.isStronglyRegular_iff_isVonNeumannRegular_and_isIdempotentCentral.mp ‹_›).2
  ((isExchangeRing_tfae (R := R)).out 3 1).mp (inferInstance : IsExchangeRing R)

/-- Every strongly regular ring is clean. -/
theorem IsStronglyRegular.toIsCleanRing [PaperLib.Ring.IsStronglyRegular R] : IsCleanRing R :=
  ⟨fun x ↦ (IsStronglyRegular.toIsStronglyCleanRing.isStronglyCleanElem x).isCleanElem⟩

/-- Over a commutative ring `C`, strong regularity is equivalent to von Neumann regularity. -/
theorem isStronglyRegular_iff_isVonNeumannRegular_of_commRing (C : Type*) [CommRing C] :
    PaperLib.Ring.IsStronglyRegular C ↔ IsVonNeumannRegular C :=
  PaperLib.Ring.isStronglyRegular_iff_isVonNeumannRegular_and_isIdempotentCentral.trans
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

/-- **Jacobson's $x^k = x$ strong regularity theorem**: every ring satisfying `x ^ k = x` for some
`k ≥ 2` and all `x : R` is strongly regular. -/
theorem isStronglyRegular_of_forall_pow_eq_self {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ x : R, x ^ k = x) : PaperLib.Ring.IsStronglyRegular R where
  exists_sq_mul a := ⟨a ^ (k - 2), by rw [← pow_add, add_tsub_cancel_of_le hk, h a]⟩

/-- Every ring satisfying `x ^ k = x` (`k ≥ 2`) for all `x : R` is clean (and strongly clean). -/
theorem isCleanRing_of_forall_pow_eq_self {k : ℕ} (hk : 2 ≤ k) (h : ∀ x : R, x ^ k = x) :
    IsCleanRing R :=
  have _ : PaperLib.Ring.IsStronglyRegular R := isStronglyRegular_of_forall_pow_eq_self hk h
  IsStronglyRegular.toIsCleanRing

end Bridges
end Ring

namespace IsLocalRing

/-- Every local ring (even noncommutative) is semiregular. -/
theorem toIsSemiRegular {R : Type*} [Ring R] [IsLocalRing R] :
    PaperLib.Ring.IsSemiRegular R := Ring.isSemiRegular_iff_exists_sub_mem_jacobson.mpr fun a ↦ by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    exact ⟨1, ↑u⁻¹, IsIdempotentElem.one, u.inv_mul.symm,
      by rw [mul_one, sub_self]; exact zero_mem _⟩
  · refine ⟨0, 0, IsIdempotentElem.zero, (zero_mul a).symm, ?_⟩
    rw [mul_zero, sub_zero, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]; intro y
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (by abel : (-(y * a)) + (1 + y * a) = 1) with
      hy | h1y
    · exfalso; obtain ⟨v, hv⟩ := hy.neg
      have hinv_a : ((↑v⁻¹ : R) * y) * a = 1 := by
        rw [mul_assoc, ← (by rw [hv, neg_neg] : (v : R) = y * a), Units.inv_mul]
      have he : IsIdempotentElem (a * ((↑v⁻¹ : R) * y)) := show (_ * _) * (_ * _) = _ by
        rw [mul_assoc a, ← mul_assoc ((↑v⁻¹ : R) * y) a, hinv_a, one_mul]
      rcases he.eq_zero_or_eq_one_of_isLocalRing with he0 | he1
      · exact one_ne_zero (by rw [← hinv_a, show a = 0 by
          rw [← mul_one a, ← hinv_a, ← mul_assoc, he0, zero_mul], mul_zero])
      · exact ha (isUnit_iff_exists.mpr ⟨(↑v⁻¹ : R) * y, he1, hinv_a⟩)
    · exact h1y

end IsLocalRing

/-! ### 3. Levitzki's $2 \times 2$ Matrix-Units Corner Theorem -/

namespace Ring
section Levitzki
universe u

/-- **Levitzki's $2 \times 2$ matrix-units corner theorem**: in a semipotent ring `R` with
`Ring.jacobson R = ⊥`, every nonzero element `a : R` with `a * a = 0` generates an idempotent
corner `he.Corner` isomorphic to `Matrix (Fin 2) (Fin 2) T` for a nontrivial ring `T`. -/
theorem exists_isIdempotentElem_corner_ringEquiv_matrix_two {R : Type u} [Ring R]
    [PaperLib.IsSemipotentRing R] (hJ : Ring.jacobson R = ⊥) {a : R} (ha0 : a ≠ 0)
    (ha2 : a * a = 0) :
    ∃ (e : R) (he : IsIdempotentElem e) (T : Type u) (_ : Ring T) (_ : Nontrivial T),
      Nonempty (he.Corner ≃+* Matrix (Fin 2) (Fin 2) T) := by
  obtain ⟨r, hfar0, hf⟩ := PaperLib.isSemipotentRing_iff_exists_mul_right.mp ‹_› a
    (fun hmem ↦ ha0 (by rwa [hJ, Submodule.mem_bot] at hmem) : a ∉ Ring.jacobson R)
  let f : R := a * r
  let b : R := f * a; let y : R := (1 - f) * r * f
  have haf : a * f = 0 := by rw [show f = a * r from rfl, ← mul_assoc, ha2, zero_mul]
  have hbf : b * f = 0 := by simp only [b, mul_assoc, haf, mul_zero]
  have hfb : f * b = b := by simp only [b, ← mul_assoc]; rw [hf.eq]
  have hbb : b * b = 0 := by
    simp only [b, mul_assoc]; rw [← mul_assoc a f, haf, zero_mul, mul_zero]
  have hfy : f * y = 0 := by
    simp only [y, ← mul_assoc]; rw [hf.mul_one_sub_self, zero_mul, zero_mul]
  have hyf : y * f = y := by simp only [y, mul_assoc]; rw [hf.eq]
  have hby : b * y = f := by
    rw [show b * y = (b - b * f) * r * f by simp only [y]; noncomm_ring, hbf, sub_zero]
    simp only [b]; rw [mul_assoc f a r, show a * r = f from rfl, mul_assoc, hf.eq, hf.eq]
  have hyy : y * y = 0 := by
    simp only [y, mul_assoc]; rw [← mul_assoc f (1 - f), hf.mul_one_sub_self]; simp
  let E₀ : Fin 2 → Fin 2 → R | 0, 0 => f | 0, 1 => b | 1, 0 => y | 1, 1 => y * b
  have hE_mul : ∀ i j l : Fin 2, E₀ i j * E₀ j l = E₀ i l := fun i j l ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp only [E₀]
    all_goals first
      | exact hf.eq | exact hfb | exact hby | exact hyf
      | rw [← mul_assoc, hby, hfb] | rw [mul_assoc, hby, hyf]
      | rw [mul_assoc, ← mul_assoc b y b, hby, hfb]
  have hE_orth : ∀ i j m l : Fin 2, j ≠ m → E₀ i j * E₀ m l = 0 := fun i j m l hjm ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases m <;> fin_cases l <;> simp only [E₀]
    all_goals first
      | exact absurd rfl hjm | exact hfy | exact hbf | exact hbb | exact hyy
      | rw [← mul_assoc, hfy, zero_mul] | rw [mul_assoc, hbf, mul_zero]
      | rw [mul_assoc, hbb, mul_zero] | rw [← mul_assoc, hyy, zero_mul]
  let e : R := E₀ 0 0 + E₀ 1 1
  have he_left (i j : Fin 2) : e * E₀ i j = E₀ i j := by
    fin_cases i <;> simp [e, add_mul, hE_mul, hE_orth]
  have he_right (i j : Fin 2) : E₀ i j * e = E₀ i j := by
    fin_cases j <;> simp [e, mul_add, hE_mul, hE_orth]
  have he : IsIdempotentElem e := show (E₀ 0 0 + E₀ 1 1) * e = e by
    rw [add_mul, he_right 0 0, he_right 1 1]
  let E : Fin 2 → Fin 2 → he.Corner := fun i j ↦
    ⟨E₀ i j, (Subsemigroup.mem_corner_iff he).mpr ⟨he_left i j, he_right i j⟩⟩
  have hE : IsMatrixUnits E := isMatrixUnits_iff.mpr ⟨fun i j l ↦ Subtype.ext (hE_mul i j l),
    fun i j m l h ↦ Subtype.ext (hE_orth i j m l h), Subtype.ext (by rw [Fin.sum_univ_two]; rfl)⟩
  refine ⟨e, he, (hE.isIdempotentElem_diag 0).Corner, inferInstance, ⟨⟨1, 0, fun h10 ↦ hfar0 ?_⟩⟩,
    ⟨hE.ringEquivMatrixCorner 0⟩⟩
  simpa [E, E₀, f] using congrArg (fun z : (hE.isIdempotentElem_diag 0).Corner ↦ z.1.1) h10

/-- If a semipotent ring `R` has `Ring.jacobson R = ⊥` and admits no idempotent corner isomorphic
to `Matrix (Fin 2) (Fin 2) T` for a nontrivial ring `T`, then `R` is reduced. -/
theorem isReduced_of_isSemipotentRing_of_jacobson_eq_bot_of_not_matrix_two {R : Type u} [Ring R]
    [PaperLib.IsSemipotentRing R] (hJ : Ring.jacobson R = ⊥)
    (hno : ¬ ∃ (e : R) (he : IsIdempotentElem e) (T : Type u) (_ : Ring T) (_ : Nontrivial T),
      Nonempty (he.Corner ≃+* Matrix (Fin 2) (Fin 2) T)) : IsReduced R := by
  by_contra hred; obtain ⟨a, ha0, ha2⟩ := exists_sq_eq_zero_of_not_isReduced hred
  exact hno (exists_isIdempotentElem_corner_ringEquiv_matrix_two hJ ha0 ha2)

/-- Every abelian (`Ring.IsIdempotentCentral`) semipotent ring with vanishing Jacobson radical is
reduced. -/
theorem isReduced_of_isSemipotentRing_of_isIdempotentCentral_of_jacobson_eq_bot {R : Type u}
    [Ring R] [PaperLib.IsSemipotentRing R] [IsIdempotentCentral R] (hJ : Ring.jacobson R = ⊥) :
    IsReduced R := by
  refine isReduced_of_isSemipotentRing_of_jacobson_eq_bot_of_not_matrix_two hJ ?_
  rintro ⟨e, he, T, _, hnt, ⟨eqv⟩⟩
  have hcent : IsIdempotentCentral (Matrix (Fin 2) (Fin 2) T) :=
    (eqv.isIdempotentCentral_iff).mp inferInstance
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) T ↦ M 0 1)
    (hcent.commute_of_isIdempotentElem (by simp [IsIdempotentElem] :
      IsIdempotentElem (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : T)))
      (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : T))).eq
  simp at h01

end Levitzki
end Ring

/-! ### 4. Han--Nicholson Corner Cleanness and Camillo--Yu's Theorem -/

namespace Ring
section CleanCorners
variable {R : Type*} [Ring R]

/-- **Han--Nicholson corner theorem**: if `e : R` is idempotent and both corners `he.Corner` and
`he.one_sub.Corner` are clean rings, then `R` is a clean ring. -/
theorem IsCleanRing.of_isCleanRing_corner {e : R} (he : IsIdempotentElem e)
    [IsCleanRing he.Corner] [IsCleanRing he.one_sub.Corner] : IsCleanRing R where
  isCleanElem a := by
    let e₂ := 1 - e; have he₂ : IsIdempotentElem e₂ := he.one_sub
    have orth₁₂ (x : he.Corner) (y : he₂.Corner) : x.1 * y.1 = 0 := by
      rw [← he.corner_val_mul x, ← he₂.mul_corner_val y, mul_assoc x.1, ← mul_assoc e e₂,
        he.mul_one_sub_self, zero_mul, mul_zero]
    have orth₂₁ (x : he₂.Corner) (y : he.Corner) : x.1 * y.1 = 0 := by
      rw [← he₂.corner_val_mul x, ← he.mul_corner_val y, mul_assoc x.1, ← mul_assoc e₂ e,
        he.one_sub_mul_self, zero_mul, mul_zero]
    let a₁₁ := he.compress a; let a₁₂ := e * a * e₂
    let a₂₁ := e₂ * a * e; let a₂₂₀ := he₂.compress a
    obtain ⟨f₁, _, hf₁, ⟨w₁, rfl⟩, ha₁₁⟩ := IsCleanRing.isCleanElem a₁₁
    let u₁ : he.Corner := w₁; let v₁ : he.Corner := ↑w₁⁻¹
    have hu₁v₁ : u₁.1 * v₁.1 = e := congrArg Subtype.val w₁.mul_inv
    have hv₁u₁ : v₁.1 * u₁.1 = e := congrArg Subtype.val w₁.inv_mul
    let schur : R := a₂₁ * v₁.1 * a₁₂
    obtain ⟨f₂, _, hf₂, ⟨w₂, rfl⟩, ha₂₂⟩ := IsCleanRing.isCleanElem (a₂₂₀ - he₂.compress schur)
    let u₂ : he₂.Corner := w₂; let v₂ : he₂.Corner := ↑w₂⁻¹
    have hu₂v₂ : u₂.1 * v₂.1 = e₂ := congrArg Subtype.val w₂.mul_inv
    have hv₂u₂ : v₂.1 * u₂.1 = e₂ := congrArg Subtype.val w₂.inv_mul
    have hschur : (he₂.compress schur).1 = schur := by
      rw [IsIdempotentElem.val_compress, show e₂ * schur * e₂ =
        (e₂ * e₂) * (a * e * v₁.1 * e * a) * (e₂ * e₂) by simp only [schur, a₂₁, a₁₂, mul_assoc],
        he₂.eq]; simp only [schur, a₂₁, a₁₂, mul_assoc]
    have hp : IsIdempotentElem (f₁.1 + f₂.1) := show (_ + _) * (_ + _) = _ by
      rw [add_mul, mul_add, mul_add, orth₁₂ f₁ f₂, orth₂₁ f₂ f₁,
        ← IsIdempotentElem.Corner.val_mul, ← IsIdempotentElem.Corner.val_mul,
        hf₁.eq, hf₂.eq, add_zero, zero_add]
    have ha₂₁v₁ : (a₂₁ * v₁.1) * (a₂₁ * v₁.1) = 0 := by
      rw [mul_assoc a₂₁, ← mul_assoc v₁.1, show v₁.1 * a₂₁ = 0 by
        rw [← he.corner_val_mul v₁]; simp only [a₂₁, e₂, mul_assoc]
        rw [← mul_assoc e (1 - e), he.mul_one_sub_self, zero_mul, mul_zero], zero_mul, mul_zero]
    have hv₁a₁₂ : (v₁.1 * a₁₂) * (v₁.1 * a₁₂) = 0 := by
      rw [mul_assoc v₁.1, ← mul_assoc a₁₂, show a₁₂ * v₁.1 = 0 by
        rw [← he.mul_corner_val v₁]; simp only [a₁₂, e₂, mul_assoc]
        rw [← mul_assoc (1 - e) e, he.one_sub_mul_self, zero_mul, mul_zero, mul_zero],
        zero_mul, mul_zero]
    have u1 (z : R) (hz : z * z = 0) : IsUnit (1 + z) := isUnit_iff_exists.mpr ⟨1 - z,
      by rw [show (1 + z) * (1 - z) = 1 - z * z by noncomm_ring, hz, sub_zero],
      by rw [show (1 - z) * (1 + z) = 1 - z * z by noncomm_ring, hz, sub_zero]⟩
    have hD : IsUnit (u₁.1 + u₂.1) := isUnit_iff_exists.mpr ⟨v₁.1 + v₂.1,
      by rw [add_mul, mul_add, mul_add, hu₁v₁, orth₁₂ u₁ v₂, orth₂₁ u₂ v₁, hu₂v₂]
         simp only [e₂]; abel,
      by rw [add_mul, mul_add, mul_add, hv₁u₁, orth₁₂ v₁ u₂, orth₂₁ v₂ u₁, hv₂u₂]
         simp only [e₂]; abel⟩
    have hLD : (1 + a₂₁ * v₁.1) * (u₁.1 + u₂.1) = u₁.1 + u₂.1 + a₂₁ := by
      rw [add_mul, one_mul, mul_add, mul_assoc a₂₁, hv₁u₁, mul_assoc a₂₁, orth₁₂ v₁ u₂,
        mul_zero, add_zero]; simp only [a₂₁, mul_assoc, he.eq]
    have ha2 : f₂.1 + (u₂.1 + schur) = a₂₂₀.1 := by
      have h' := congrArg Subtype.val ha₂₂
      rw [IsIdempotentElem.Corner.val_sub, IsIdempotentElem.Corner.val_add, hschur] at h'
      rw [← add_assoc, ← h', sub_add_cancel]
    refine ⟨f₁.1 + f₂.1, (1 + a₂₁ * v₁.1) * (u₁.1 + u₂.1) * (1 + v₁.1 * a₁₂), hp,
      ((u1 _ ha₂₁v₁).mul hD).mul (u1 _ hv₁a₁₂), ?_⟩
    rw [hLD, mul_add, mul_one, add_mul, add_mul, ← mul_assoc u₁.1, hu₁v₁,
      show e * a₁₂ = a₁₂ by simp only [a₁₂, ← mul_assoc, he.eq],
      ← mul_assoc u₂.1, orth₂₁ u₂ v₁, zero_mul, add_zero, ← mul_assoc a₂₁,
      show a = a₁₁.1 + a₁₂ + a₂₁ + a₂₂₀.1 by
        simp only [a₁₁, a₂₂₀, IsIdempotentElem.val_compress, a₁₂, a₂₁, e₂]; noncomm_ring,
      show a₁₁.1 = f₁.1 + u₁.1 by rw [← IsIdempotentElem.Corner.val_add, ← ha₁₁], ← ha2]
    simp only [schur]; abel

/-- **Finite orthogonal decomposition of clean corners**. -/
theorem IsCleanRing.of_completeOrthogonalIdempotents :
    ∀ {n : ℕ} {R : Type*} [Ring R] {f : Fin n → R} (hf : CompleteOrthogonalIdempotents f),
      (∀ i, IsCleanRing (hf.idem i).Corner) → IsCleanRing R
  | 0, R, _, f, hf, _ => by
    have _ : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hf.complete)
    exact ⟨fun _ ↦ ⟨0, 1, IsIdempotentElem.zero, isUnit_one, Subsingleton.elim _ _⟩⟩
  | n + 1, R, _, f, hf, hclean => by
    let e := f 0; have he : IsIdempotentElem e := hf.idem 0
    let e' := 1 - e; have he' : IsIdempotentElem e' := he.one_sub
    have _ : IsCleanRing he.Corner := hclean 0
    let g : Fin n → he'.Corner := fun i ↦ ⟨f i.succ, (Subsemigroup.mem_corner_iff he').mpr
      ⟨by rw [sub_mul, one_mul, hf.ortho (Fin.succ_ne_zero i).symm, sub_zero],
       by rw [mul_sub, mul_one, hf.ortho (Fin.succ_ne_zero i), sub_zero]⟩⟩
    have hg : CompleteOrthogonalIdempotents g := by
      refine ⟨⟨fun i ↦ Subtype.ext (hf.idem i.succ).eq,
        fun i j hij ↦ Subtype.ext (hf.ortho (Fin.succ_inj.ne.mpr hij))⟩, Subtype.ext ?_⟩
      let valHom : he'.Corner →+ R :=
        ⟨⟨Subtype.val, IsIdempotentElem.Corner.val_zero⟩, IsIdempotentElem.Corner.val_add⟩
      rw [show (∑ i : Fin n, g i).1 = ∑ i : Fin n, f i.succ from map_sum valHom g Finset.univ,
        IsIdempotentElem.Corner.val_one]
      exact eq_sub_of_add_eq' (by rw [← Fin.sum_univ_succ f, hf.complete])
    have hg_clean : ∀ i : Fin n, IsCleanRing (hg.idem i).Corner := fun i ↦ by
      let eqv : (hg.idem i).Corner ≃+* (hf.idem i.succ).Corner :=
        { toFun z := ⟨z.1.1, (Subsemigroup.mem_corner_iff (hf.idem i.succ)).mpr
            ⟨congrArg Subtype.val ((hg.idem i).mul_corner_val z),
             congrArg Subtype.val ((hg.idem i).corner_val_mul z)⟩⟩
          invFun w := ⟨⟨w.1, (Subsemigroup.mem_corner_iff he').mpr
            ⟨by rw [← (hf.idem i.succ).mul_corner_val w, ← mul_assoc, sub_mul, one_mul,
                hf.ortho (Fin.succ_ne_zero i).symm, sub_zero],
             by rw [← (hf.idem i.succ).corner_val_mul w, mul_assoc, mul_sub, mul_one,
                hf.ortho (Fin.succ_ne_zero i), sub_zero]⟩⟩,
            (Subsemigroup.mem_corner_iff (hg.idem i)).mpr
              ⟨Subtype.ext ((hf.idem i.succ).mul_corner_val w),
               Subtype.ext ((hf.idem i.succ).corner_val_mul w)⟩⟩
          left_inv _ := rfl, right_inv _ := rfl, map_mul' _ _ := rfl, map_add' _ _ := rfl }
      have _ := hclean i.succ
      exact IsCleanRing.of_surjective eqv.symm.toRingHom fun y ↦ ⟨eqv y, eqv.symm_apply_apply y⟩
    have _ : IsCleanRing he'.Corner := IsCleanRing.of_completeOrthogonalIdempotents hg hg_clean
    exact IsCleanRing.of_isCleanRing_corner he

/-- **Camillo--Yu's theorem**: every semiperfect ring is clean. -/
theorem IsCleanRing.of_isSemiperfectRing [TauCeti.IsSemiperfectRing R] : IsCleanRing R := by
  obtain ⟨n, f, hf, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := R)
  exact IsCleanRing.of_completeOrthogonalIdempotents hf fun i ↦
    have _ : IsLocalRing (hf.idem i).Corner := hloc i; inferInstance

/-- Every semiprimary ring is clean. -/
theorem IsCleanRing.of_isSemiprimaryRing [IsSemiprimaryRing R] : IsCleanRing R :=
  have _ : TauCeti.IsSemiperfectRing R := @TauCeti.IsSemiperfectRing.of_isSemiprimaryRing R _ ‹_›
  IsCleanRing.of_isSemiperfectRing

/-- Every left Artinian ring is clean. -/
theorem IsCleanRing.of_isArtinianRing [IsArtinianRing R] : IsCleanRing R :=
  IsCleanRing.of_isSemiprimaryRing

end CleanCorners
end Ring

/-! ### 5. Concrete Positive and Separation Witnesses -/

namespace Int

/-- `ℤ` is not a potent ring. -/
theorem not_isPotentRing : ¬ Ring.IsPotentRing ℤ :=
  fun h ↦ PaperLib.not_isSemipotentRing_int h.toIsSemipotentRing

end Int

namespace ZMod

/-- For every nonzero modulus `n : ℕ`, `ZMod n` is semiregular. -/
theorem isSemiRegular (n : ℕ) [NeZero n] : PaperLib.Ring.IsSemiRegular (ZMod n) :=
  have _ := @TauCeti.IsSemiperfectRing.of_isSemiprimaryRing (ZMod n) _ inferInstance
  inferInstance

/-- For every nonzero modulus `n : ℕ`, `ZMod n` is potent. -/
theorem isPotentRing (n : ℕ) [NeZero n] : Ring.IsPotentRing (ZMod n) :=
  have _ := isSemiRegular n; inferInstance

/-- For every nonzero modulus `n : ℕ`, `ZMod n` is semipotent. -/
theorem isSemipotentRing (n : ℕ) [NeZero n] : PaperLib.IsSemipotentRing (ZMod n) :=
  (isPotentRing n).toIsSemipotentRing

/-- `ZMod 4` is a clean ring. -/
theorem isCleanRing_four : Ring.IsCleanRing (ZMod 4) :=
  Ring.IsCleanRing.of_isArtinianRing

end ZMod

namespace Matrix

/-- `Matrix (Fin 2) (Fin 2) ℚ` is clean. -/
theorem isCleanRing_fin_two_rat : Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) ℚ) :=
  have _ : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℚ) := inferInstance
  Ring.IsCleanRing.of_isArtinianRing

end Matrix

namespace Module.End

/-- Every endomorphism ring of a vector space over a division ring is von Neumann regular. -/
theorem isVonNeumannRegular_of_divisionRing (K V : Type*) [DivisionRing K] [AddCommGroup V]
    [Module K V] : Ring.IsVonNeumannRegular (Module.End K V) where
  exists_mul_self f :=
    have _ : IsSemisimpleModule K V := inferInstance
    let ⟨g, hg⟩ := LinearMap.exists_comp_comp_eq_self f; ⟨g, hg⟩

/-- The endomorphism ring `Module.End ℚ (ℕ →₀ ℚ)` is von Neumann regular. -/
theorem isVonNeumannRegular_finsupp_rat : Ring.IsVonNeumannRegular (Module.End ℚ (ℕ →₀ ℚ)) :=
  isVonNeumannRegular_of_divisionRing ℚ (ℕ →₀ ℚ)

/-- `Module.End ℚ (ℕ →₀ ℚ)` is not unit-regular. -/
theorem not_isUnitRegular_finsupp_rat :
    ¬ PaperLib.Ring.IsUnitRegular (Module.End ℚ (ℕ →₀ ℚ)) := fun h ↦ by
  have hrl := h.isDedekindFiniteMonoid.mul_eq_one_symm
    Ring.natFinsuppLeftShift_mul_natFinsuppRightShift
  rw [← Ring.natFinsuppShiftProj_def] at hrl; exact Ring.natFinsuppShiftProj_ne_one hrl

end Module.End

namespace FormalTriangular

private theorem isSemisimpleRing_prod_rat : IsSemisimpleRing (ℚ × ℚ) := by
  rw [isSemisimpleRing_iff_pi_matrix_divisionRing]
  refine ⟨2, fun _ ↦ ℚ, fun _ ↦ 1, fun _ ↦ inferInstance, ⟨{
    toFun p i := Matrix.of fun _ _ ↦ if i = 0 then p.1 else p.2
    invFun M := (M 0 0 0, M 1 0 0)
    left_inv _ := by ext <;> rfl
    right_inv M := by ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
    map_mul' _ _ := by
      ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply]
    map_add' _ _ := by ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl }⟩⟩

/-- The Jacobson radical of `FormalTriangular ℚ ℚ ℚ` equals `offDiagIdeal ℚ ℚ ℚ`. -/
theorem jacobson_rat_eq_offDiagIdeal :
    Ring.jacobson (FormalTriangular ℚ ℚ ℚ) = offDiagIdeal ℚ ℚ ℚ := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have _ : IsSemisimpleRing (FormalTriangular ℚ ℚ ℚ ⧸ offDiagIdeal ℚ ℚ ℚ) :=
      (quotientOffDiagIdealRingEquiv ℚ ℚ ℚ).isSemisimpleRing_iff.mpr isSemisimpleRing_prod_rat
    have hmk : Ideal.Quotient.mk (offDiagIdeal ℚ ℚ ℚ) x ∈
        Ring.jacobson (FormalTriangular ℚ ℚ ℚ ⧸ offDiagIdeal ℚ ℚ ℚ) := by
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]; intro ybar
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
      simpa [map_add, map_one, map_mul] using (Ideal.Quotient.mk (offDiagIdeal ℚ ℚ ℚ)).isUnit_map
        (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx y)
    rwa [IsSemisimpleRing.jacobson_eq_bot, Submodule.mem_bot,
      Ideal.Quotient.eq_zero_iff_mem] at hmk
  · rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]; intro y; let u := y * x
    have hsq : u * u = 0 := mul_eq_zero_of_mem_offDiagIdeal
      (Ideal.mul_mem_left _ y hx) (Ideal.mul_mem_left _ y hx)
    exact isUnit_iff_exists.mpr ⟨1 - u,
      by rw [show (1 + u) * (1 - u) = 1 - u * u by noncomm_ring, hsq, sub_zero],
      by rw [show (1 - u) * (1 + u) = 1 - u * u by noncomm_ring, hsq, sub_zero]⟩

/-- `FormalTriangular ℚ ℚ ℚ` is semiprimary. -/
theorem isSemiprimaryRing_rat : IsSemiprimaryRing (FormalTriangular ℚ ℚ ℚ) :=
  ⟨((Ideal.quotEquivOfEq jacobson_rat_eq_offDiagIdeal).trans
      (quotientOffDiagIdealRingEquiv ℚ ℚ ℚ)).isSemisimpleRing_iff.mpr isSemisimpleRing_prod_rat,
    ⟨2, by rw [jacobson_rat_eq_offDiagIdeal]; exact offDiagIdeal_sq⟩⟩

/-- `FormalTriangular ℚ ℚ ℚ` is strongly clean. -/
theorem isStronglyCleanRing_rat : Ring.IsStronglyCleanRing (FormalTriangular ℚ ℚ ℚ) := ⟨fun x ↦ by
  have isU (z : FormalTriangular ℚ ℚ ℚ) (h1 : z.fst ≠ 0) (h2 : z.snd ≠ 0) : IsUnit z :=
    isUnit_iff_exists.mpr ⟨⟨z.fst⁻¹, -(z.fst⁻¹ * z.offDiag * z.snd⁻¹), z.snd⁻¹⟩,
      by ext <;> simp [mul_offDiag] <;> field_simp [h1, h2]; ring,
      by ext <;> simp [mul_offDiag] <;> field_simp [h1, h2]; ring⟩
  by_cases h0 : x.fst ≠ 0 ∧ x.snd ≠ 0
  · exact ⟨0, x, IsIdempotentElem.zero, isU x h0.1 h0.2, Commute.zero_left _, by abel⟩
  · by_cases h1 : x.fst = 0 ∧ x.snd = 1
    · exact ⟨⟨1, -x.offDiag, 0⟩, x - ⟨1, -x.offDiag, 0⟩, by ext <;> simp [mul_offDiag],
        isU _ (by simp [h1.1]) (by simp [h1.2]),
        by simp only [Commute, SemiconjBy]; ext <;> simp [mul_offDiag, h1.1, h1.2], by abel⟩
    · by_cases h2 : x.fst = 1 ∧ x.snd = 0
      · exact ⟨⟨0, -x.offDiag, 1⟩, x - ⟨0, -x.offDiag, 1⟩, by ext <;> simp [mul_offDiag],
          isU _ (by simp [h2.1]) (by simp [h2.2]),
          by simp only [Commute, SemiconjBy]; ext <;> simp [mul_offDiag, h2.1, h2.2], by abel⟩
      · have hne : x.fst ≠ 1 ∧ x.snd ≠ 1 := by
          by_cases hx0 : x.fst = 0 <;> by_cases hy0 : x.snd = 0 <;> simp_all
        exact ⟨1, x - 1, IsIdempotentElem.one, isU (x - 1) (sub_ne_zero.mpr hne.1)
          (sub_ne_zero.mpr hne.2), Commute.one_left _, by abel⟩⟩

/-- `FormalTriangular ℚ ℚ ℚ` is clean. -/
theorem isCleanRing_rat : Ring.IsCleanRing (FormalTriangular ℚ ℚ ℚ) :=
  @Ring.IsCleanRing.of_isSemiprimaryRing _ _ isSemiprimaryRing_rat

/-- `FormalTriangular ℚ ℚ ℚ` is semiregular. -/
theorem isSemiRegular_rat : PaperLib.Ring.IsSemiRegular (FormalTriangular ℚ ℚ ℚ) :=
  @PaperLib.IsSemiperfectRing.toIsSemiRegular _ _
    (@TauCeti.IsSemiperfectRing.of_isSemiprimaryRing _ _ isSemiprimaryRing_rat)

/-- `FormalTriangular ℚ ℚ ℚ` is potent. -/
theorem isPotentRing_rat : Ring.IsPotentRing (FormalTriangular ℚ ℚ ℚ) :=
  have _ := isSemiRegular_rat; inferInstance

/-- `FormalTriangular ℚ ℚ ℚ` is semipotent. -/
theorem isSemipotentRing_rat : PaperLib.IsSemipotentRing (FormalTriangular ℚ ℚ ℚ) :=
  isPotentRing_rat.toIsSemipotentRing

/-- `FormalTriangular ℚ ℚ ℚ` is not abelian (`Ring.IsIdempotentCentral`). -/
theorem not_isIdempotentCentral_rat : ¬ Ring.IsIdempotentCentral (FormalTriangular ℚ ℚ ℚ) :=
  fun h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) <| by
    simpa [mul_offDiag] using congrArg FormalTriangular.offDiag
      (h.commute_of_isIdempotentElem (isIdempotentElem_idemLeft (A := ℚ) (B := ℚ) (M := ℚ))
        ⟨0, 1, 0⟩).eq

/-- `FormalTriangular ℚ ℚ ℚ` is not von Neumann regular. -/
theorem not_isVonNeumannRegular_rat : ¬ Ring.IsVonNeumannRegular (FormalTriangular ℚ ℚ ℚ) :=
  fun h ↦ offDiagIdeal_ne_bot (jacobson_rat_eq_offDiagIdeal.symm.trans
    (@Ring.IsVonNeumannRegular.jacobson_eq_bot _ _ h))

end FormalTriangular
