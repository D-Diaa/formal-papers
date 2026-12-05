/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.VanDerBlij
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Unit

import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Characteristic
import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates

/-!
# Unimodular Intersection Forms, Wu Characteristic Elements, and Signature Modulo 8

This module develops the mod-2 reduction `L / 2L`, Wu characteristic-element theory, `ℤ/4ℤ`-valued
quadratic Gauss sums on `L / 2L`, van der Blij's signature congruence modulo `8`, blowup invariants
under `Q ⊕ ⟨±1⟩`, and indefinite odd stabilization isometries for `E₈` and the hyperbolic plane `H`,
all under standard Lean axioms.

## Main results

* `LowDimTopology.WuCerfSeifertPlumb.modTwoQuotient`, `modTwoForm`, `modTwoWuFunctional`,
  `isCharacteristicVector_iff_modTwoForm`: mod-2 reduction `L / 2L`, nondegeneracy of the
  induced `ZMod 2`-bilinear form for unimodular `L`, and representability of the Wu functional.
* `LowDimTopology.WuCerfSeifertPlumb.modTwoQuadMod4`, `modTwoGaussSum`, `modTwoGaussSum_sq_eq`:
  the `ℤ/4ℤ`-valued quadratic refinement on `L / 2L` and the Gauss-sum identity
  `G(L)² = 2 ^ rank(L) · i ^ Q(w, w)` for every characteristic vector `w`, together with explicit
  evaluations on `⟨+1⟩`, `⟨-1⟩`, `H`, and `E₈`.
* `LowDimTopology.WuCerfSeifertPlumb.isCharacteristicElement_vanDerBlij_modEight`,
  `bilinForm_isCharacteristic_vanDerBlij_modEight`, `evenUnimodularLattice_signatureDivByEight`:
  Wu--van der Blij's congruence `σ(L) ≡ Q(w, w) (mod 8)` and `8 ∣ σ(L)` for even unimodular forms.
* `LowDimTopology.WuCerfSeifertPlumb.posBlowup`, `negBlowup`, `unitBlowup`: signature, parity,
  unimodularity, and characteristic-vector behavior under `Q ⊕ ⟨±1⟩` blowups.
* `LowDimTopology.WuCerfSeifertPlumb.indefiniteOdd_addOneNegOne_e8PlusH_iso`: explicit
  stabilization isometries `(-E₈) ⊕ ⟨+1⟩ ≅ ⟨+1⟩ ⊕ 8⟨-1⟩`, `E₈ ⊕ ⟨-1⟩ ≅ 8⟨+1⟩ ⊕ ⟨-1⟩`,
  `H ⊕ ⟨-1⟩ ≅ ⟨+1⟩ ⊕ 2⟨-1⟩`, and `(E₈ ⊕ H) ⊕ ⟨-1⟩ ≅ 9⟨+1⟩ ⊕ 2⟨-1⟩`.
* Non-vacuity and sharpness witnesses for `⟨±1⟩`, `H`, `E₈`, `(-E₈) ⊕ ⟨+1⟩`, `⟨2⟩`, and `I₁`.
-/

public section

namespace LowDimTopology.WuCerfSeifertPlumb

open Module TauCeti TauCeti.IntegralLattice
open scoped BigOperators Pointwise

universe u v

/-! ### Mod-2 Reduction, Wu Functional, and Gauss Sums on `L / 2L` -/

section ModTwoWuGaussSum

variable {V : Type u} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)

/-- The submodule `2L` of doubled lattice vectors inside `L`. -/
def twoCarrierSubmodule : Submodule ℤ L :=
  (2 : ℤ) • (⊤ : Submodule ℤ L)

/-- Membership in `2L` means being of the form `2 • y` for some `y : L`. -/
@[simp]
theorem mem_twoCarrierSubmodule_iff (x : L) :
    x ∈ twoCarrierSubmodule L ↔ ∃ y : L, (2 : ℤ) • y = x := by
  change x ∈ (2 : ℤ) • (⊤ : Submodule ℤ L) ↔ ∃ y : L, (2 : ℤ) • y = x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

/-- The mod-2 reduction `L / 2L` of an integral lattice. -/
def modTwoQuotient : Type u := L ⧸ twoCarrierSubmodule L

instance instAddCommGroupModTwoQuotient : AddCommGroup (modTwoQuotient L) :=
  inferInstanceAs (AddCommGroup (L ⧸ twoCarrierSubmodule L))

/-- The canonical quotient homomorphism `L →+ L / 2L`. -/
def modTwoMk : L →+ modTwoQuotient L := (twoCarrierSubmodule L).mkQ.toAddMonoidHom

@[simp] theorem modTwoMk_add (x y : L) : modTwoMk L (x + y) = modTwoMk L x + modTwoMk L y :=
  map_add (modTwoMk L) x y

@[simp] theorem modTwoMk_zero : modTwoMk L 0 = 0 := map_zero (modTwoMk L)

theorem modTwoMk_surjective : Function.Surjective (modTwoMk L) :=
  Submodule.Quotient.mk_surjective (twoCarrierSubmodule L)

theorem modTwoMk_eq_zero_iff (x : L) : modTwoMk L x = 0 ↔ ∃ y : L, (2 : ℤ) • y = x := by
  change (twoCarrierSubmodule L).mkQ x = 0 ↔ ∃ y : L, (2 : ℤ) • y = x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_twoCarrierSubmodule_iff]

theorem modTwoMk_eq_iff (x y : L) : modTwoMk L x = modTwoMk L y ↔ ∃ v : L, x - y = (2 : ℤ) • v := by
  rw [← sub_eq_zero, ← map_sub, modTwoMk_eq_zero_iff]; exact exists_congr fun _ ↦ eq_comm

@[elab_as_elim]
theorem modTwoQuotient_ind {P : modTwoQuotient L → Prop}
    (h : ∀ x : L, P (modTwoMk L x)) (u : modTwoQuotient L) : P u :=
  Submodule.Quotient.induction_on (twoCarrierSubmodule L) u h

/-- Every element of `L / 2L` has order dividing `2`. -/
theorem two_nsmul_eq_zero_modTwoQuotient (u : modTwoQuotient L) : (2 : ℕ) • u = 0 := by
  induction u using modTwoQuotient_ind with
  | h a => rw [← map_nsmul, modTwoMk_eq_zero_iff]; exact ⟨a, by simp [two_nsmul, two_zsmul]⟩

@[simp]
theorem modTwoMk_neg (x : L) : modTwoMk L (-x) = modTwoMk L x := by
  have h : modTwoMk L (-x) + modTwoMk L x = 0 := by
    rw [← modTwoMk_add, neg_add_cancel, modTwoMk_zero]
  exact add_right_cancel (h.trans (by
    simpa [two_nsmul] using (two_nsmul_eq_zero_modTwoQuotient L (modTwoMk L x)).symm))

instance instModuleZModTwoModTwoQuotient : Module (ZMod 2) (modTwoQuotient L) :=
  AddCommGroup.zmodModule (two_nsmul_eq_zero_modTwoQuotient L)

@[simp] theorem modTwoQuotient_add_self (u : modTwoQuotient L) : u + u = 0 := by
  simpa [two_nsmul] using two_nsmul_eq_zero_modTwoQuotient L u

@[simp] theorem modTwoQuotient_neg_eq_self (u : modTwoQuotient L) : -u = u :=
  neg_eq_iff_add_eq_zero.mpr (modTwoQuotient_add_self L u)

private noncomputable def modTwoLift {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (f : L →+ M) (hf : ∀ y : L, f ((2 : ℤ) • y) = 0) : modTwoQuotient L →ₗ[ZMod 2] M := by
  have hker : twoCarrierSubmodule L ≤ f.toIntLinearMap.ker := by
    intro x hx; obtain ⟨y, rfl⟩ := (mem_twoCarrierSubmodule_iff L x).mp hx; exact hf y
  let q : modTwoQuotient L →+ M :=
    (Submodule.liftQ (twoCarrierSubmodule L) f.toIntLinearMap hker).toAddMonoidHom
  exact q.toZModLinearMap 2

private lemma modTwoLift_mk {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (f : L →+ M) (hf : ∀ y : L, f ((2 : ℤ) • y) = 0) (x : L) :
    modTwoLift L f hf (modTwoMk L x) = f x := rfl

private lemma int_sub_zmod2_val (n : ℤ) : ∃ c : ℤ, n - ((n : ZMod 2).val : ℤ) = 2 * c :=
  ⟨n / 2, by rw [ZMod.val_intCast]; omega⟩

private lemma basis_repr_sum_smul {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ L) (c : ι → ℤ) (i : ι) : b.repr (∑ j, c j • b j) i = c i := by
  classical
  simp [Finsupp.single_apply]

private noncomputable def modTwoQuotientEquivAux {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ L) : modTwoQuotient L ≃ₗ[ZMod 2] (ι → ZMod 2) := by
  let f : L →+ (ι → ZMod 2) :=
    { toFun := fun x i ↦ ((b.repr x i : ℤ) : ZMod 2)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp [map_add] }
  let qf := modTwoLift L f fun y ↦ by
    ext i; simp [f, map_smul, show (2 : ZMod 2) = 0 by decide]
  refine
    { qf with
      invFun := fun v ↦ modTwoMk L (∑ i, ((v i).val : ℤ) • b i)
      left_inv := fun u ↦ by
        induction u using modTwoQuotient_ind with
        | h x =>
          change modTwoMk L (∑ i, (((b.repr x i : ℤ) : ZMod 2).val : ℤ) • b i) = modTwoMk L x
          rw [eq_comm, modTwoMk_eq_iff]
          choose c hc using fun i ↦ int_sub_zmod2_val (b.repr x i)
          refine ⟨∑ i, c i • b i, ?_⟩
          nth_rw 1 [← b.sum_repr x]
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← sub_smul, smul_smul, hc i]
      right_inv := fun v ↦ by
        ext i
        change ((b.repr (∑ j, ((v j).val : ℤ) • b j) i : ℤ) : ZMod 2) = v i
        rw [basis_repr_sum_smul]
        simp }

/-- Choosing a `ℤ`-basis of `L` identifies `L / 2L` with `Fin (rank L) → ZMod 2`. -/
noncomputable def modTwoQuotientEquivFin :
    modTwoQuotient L ≃ₗ[ZMod 2] (Fin (Module.finrank ℤ L) → ZMod 2) :=
  let b := (Module.Free.chooseBasis ℤ L).reindex
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ L)).symm)
  modTwoQuotientEquivAux L b

/-- The mod-2 reduction `L / 2L` is finite because `L` is finitely generated over `ℤ`. -/
theorem finite_modTwoQuotient : Finite (modTwoQuotient L) :=
  Finite.of_equiv (Fin (Module.finrank ℤ L) → ZMod 2) (modTwoQuotientEquivFin L).toEquiv.symm

noncomputable instance instFintypeModTwoQuotient : Fintype (modTwoQuotient L) :=
  let _ := finite_modTwoQuotient L
  Fintype.ofFinite (modTwoQuotient L)

theorem card_modTwoQuotient : Fintype.card (modTwoQuotient L) = 2 ^ Module.finrank ℤ L := by
  rw [Fintype.card_congr (modTwoQuotientEquivFin L).toEquiv, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

theorem modTwoQuotient_finrank :
    Module.finrank (ZMod 2) (modTwoQuotient L) = Module.finrank ℤ L := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using (modTwoQuotientEquivFin L).finrank_eq.trans (Module.finrank_fin_fun (ZMod 2))

private noncomputable def modTwoFormRow (x : L) : modTwoQuotient L →ₗ[ZMod 2] ZMod 2 :=
  modTwoLift L ((Int.castAddHom (ZMod 2)).comp (L.integralForm x).toAddMonoidHom) fun y ↦ by
    simp [map_smul, show (2 : ZMod 2) = 0 by decide]

/-- The induced `ZMod 2`-bilinear form on `L / 2L`. -/
noncomputable def modTwoForm : LinearMap.BilinForm (ZMod 2) (modTwoQuotient L) :=
  let g : L →+ (modTwoQuotient L →ₗ[ZMod 2] ZMod 2) :=
    { toFun := modTwoFormRow L
      map_zero' := by ext u; induction u using modTwoQuotient_ind with
        | h y => simp [modTwoFormRow, modTwoLift_mk]
      map_add' := fun _ _ ↦ by ext u; induction u using modTwoQuotient_ind with
        | h y => simp [modTwoFormRow, modTwoLift_mk, map_add] }
  modTwoLift L g fun y ↦ by
    ext u; induction u using modTwoQuotient_ind with
    | h z => simp [g, modTwoFormRow, modTwoLift_mk, map_smul, show (2 : ZMod 2) = 0 by decide]

@[simp]
theorem modTwoForm_apply (x y : L) :
    modTwoForm L (modTwoMk L x) (modTwoMk L y) = (L.integralForm x y : ZMod 2) := by
  unfold modTwoForm modTwoFormRow modTwoLift modTwoMk; rfl

theorem isSymm_modTwoForm : (modTwoForm L).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  induction u using modTwoQuotient_ind with
  | h x => induction v using modTwoQuotient_ind with
    | h y => simp only [modTwoForm_apply]; rw [L.isSymm_integralForm.eq x y]

/-- For a unimodular lattice, `modTwoForm` is nondegenerate on `L / 2L`. -/
theorem nondegenerate_modTwoForm_of_isUnimodular (hL : L.IsUnimodular) :
    (modTwoForm L).Nondegenerate := by
  have hl : (modTwoForm L).SeparatingLeft := by
    intro u hu
    induction u using modTwoQuotient_ind with
    | h x =>
      have := hL.isPerfPair_integralForm
      let b := Module.Free.chooseBasis ℤ L
      have heven : ∀ i, (2 : ℤ) ∣ L.integralForm x (b i) := fun i ↦ by
        have hi := hu (modTwoMk L (b i))
        rwa [modTwoForm_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
      choose c hc using heven
      let v : L := L.integralForm.toPerfPair.symm (b.constr ℤ c)
      have hv : L.integralForm v = b.constr ℤ c :=
        L.integralForm.apply_symm_toPerfPair_self (b.constr ℤ c)
      rw [modTwoMk_eq_zero_iff]
      refine ⟨v, L.integralForm.toPerfPair.injective (b.ext fun i ↦ ?_)⟩
      simp only [LinearMap.toPerfPair_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [show L.integralForm v (b i) = c i by rw [hv, Basis.constr_basis], ← hc i]
  exact ⟨hl, fun u hu ↦ hl u fun v ↦ (isSymm_modTwoForm L).eq u v |>.trans (hu v)⟩

/-- For a unimodular lattice, `modTwoForm` induces a linear bijection `L / 2L ≃ (L / 2L)*`. -/
theorem bijective_modTwoForm_of_isUnimodular (hL : L.IsUnimodular) :
    Function.Bijective (modTwoForm L) := by
  have hinj : Function.Injective (modTwoForm L) :=
    (LinearMap.ker_eq_bot).mp (nondegenerate_modTwoForm_of_isUnimodular L hL).ker_eq_bot
  let b₀ : Basis (Fin (Module.finrank ℤ L)) (ZMod 2) (modTwoQuotient L) :=
    (Pi.basisFun (ZMod 2) (Fin (Module.finrank ℤ L))).map (modTwoQuotientEquivFin L).symm
  let dualEquiv : Module.Dual (ZMod 2) (modTwoQuotient L) ≃ (Fin (Module.finrank ℤ L) → ZMod 2) :=
    { toFun := fun φ i ↦ φ (b₀ i)
      invFun := b₀.constr (ZMod 2)
      left_inv := fun φ ↦ b₀.ext fun i ↦ by simp
      right_inv := fun f ↦ by ext i; simp }
  have hcomp : Function.Bijective (fun f ↦ dualEquiv (modTwoForm L (b₀.equivFun.symm f))) :=
    Finite.injective_iff_bijective.mp
      (dualEquiv.injective.comp (hinj.comp b₀.equivFun.symm.injective))
  simpa only [Function.comp_def, Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply] using
    dualEquiv.symm.bijective.comp (hcomp.comp b₀.equivFun.bijective)

/-- The mod-2 Wu linear functional `x ↦ Q(x, x) (mod 2)` on `L / 2L`. -/
noncomputable def modTwoWuFunctional : modTwoQuotient L →ₗ[ZMod 2] ZMod 2 :=
  modTwoLift L L.normParity fun y ↦ by
    rw [L.normParity_apply, L.integralNorm_zsmul]
    simp [show (4 : ZMod 2) = 0 by decide]

@[simp]
theorem modTwoWuFunctional_mk (x : L) :
    modTwoWuFunctional L (modTwoMk L x) = (L.integralNorm x : ZMod 2) := by
  change modTwoLift L L.normParity _ (modTwoMk L x) = _
  rw [modTwoLift_mk, L.normParity_apply]

/-- A vector `w : L` is characteristic iff its class `[w] ∈ L / 2L` represents the Wu functional
under `modTwoForm`. -/
theorem isCharacteristicVector_iff_modTwoForm (w : L) :
    L.IsCharacteristicVector w ↔ modTwoForm L (modTwoMk L w) = modTwoWuFunctional L := by
  rw [L.isCharacteristicVector_iff_forall_integralForm_eq_normParity, LinearMap.ext_iff]
  constructor
  · intro hw u; induction u using modTwoQuotient_ind with
    | h x => simpa [modTwoForm_apply, modTwoWuFunctional_mk, L.normParity_apply] using hw x
  · intro hw x
    simpa [modTwoForm_apply, modTwoWuFunctional_mk, L.normParity_apply] using hw (modTwoMk L x)

/-- Every unimodular lattice has a characteristic vector, constructed via `modTwoForm` duality. -/
theorem exists_isCharacteristicVector_modTwo (hL : L.IsUnimodular) :
    ∃ w : L, L.IsCharacteristicVector w := by
  obtain ⟨u, hu⟩ := (bijective_modTwoForm_of_isUnimodular L hL).2 (modTwoWuFunctional L)
  obtain ⟨w, rfl⟩ := modTwoMk_surjective L u
  exact ⟨w, (isCharacteristicVector_iff_modTwoForm L w).mpr hu⟩

/-- In a unimodular lattice, any two characteristic vectors have the same mod-2 class in
`L / 2L`. -/
theorem modTwoMk_eq_of_isCharacteristicVector (hL : L.IsUnimodular) {w₁ w₂ : L}
    (h₁ : L.IsCharacteristicVector w₁) (h₂ : L.IsCharacteristicVector w₂) :
    modTwoMk L w₁ = modTwoMk L w₂ := by
  apply (bijective_modTwoForm_of_isUnimodular L hL).1
  rw [(isCharacteristicVector_iff_modTwoForm L w₁).mp h₁,
    (isCharacteristicVector_iff_modTwoForm L w₂).mp h₂]

/-- Adding twice a lattice vector preserves `Q(x, x)` modulo `4`. -/
theorem integralNorm_add_two_smul_modFour (x y : L) :
    L.integralNorm (x + (2 : ℤ) • y) ≡ L.integralNorm x [ZMOD 4] := by
  rw [Int.modEq_iff_dvd, L.integralNorm_add, L.integralNorm_zsmul, map_smul, smul_eq_mul]
  exact ⟨-(L.integralForm x y + L.integralNorm y), by ring⟩

private noncomputable def modTwoQuadMod4Aux : L ⧸ twoCarrierSubmodule L → ZMod 4 :=
  Quotient.lift (fun x : L ↦ (L.integralNorm x : ZMod 4)) fun a b hab ↦ by
    obtain ⟨v, hv⟩ := (mem_twoCarrierSubmodule_iff L (a - b)).mp
      ((Submodule.quotientRel_def (twoCarrierSubmodule L)).mp hab)
    have ha : a = b + (2 : ℤ) • v := by rw [hv]; abel
    rw [ha]
    exact (ZMod.intCast_eq_intCast_iff _ _ 4).mpr (integralNorm_add_two_smul_modFour L b v)

/-- The well-defined `ZMod 4`-valued quadratic function `x ↦ Q(x, x) (mod 4)` on `L / 2L`. -/
noncomputable def modTwoQuadMod4 : modTwoQuotient L → ZMod 4 :=
  modTwoQuadMod4Aux L

@[simp]
theorem modTwoQuadMod4_mk (x : L) :
    modTwoQuadMod4 L (modTwoMk L x) = (L.integralNorm x : ZMod 4) := by
  unfold modTwoQuadMod4 modTwoQuadMod4Aux modTwoMk; rfl

theorem modTwoQuadMod4_add (u v : modTwoQuotient L) :
    modTwoQuadMod4 L (u + v) =
      modTwoQuadMod4 L u + modTwoQuadMod4 L v + 2 * ((modTwoForm L u v).val : ZMod 4) := by
  induction u using modTwoQuotient_ind with
  | h x => induction v using modTwoQuotient_ind with
    | h y =>
      rw [← modTwoMk_add, modTwoQuadMod4_mk, modTwoQuadMod4_mk, modTwoQuadMod4_mk,
        modTwoForm_apply, L.integralNorm_add]
      obtain ⟨k, hk⟩ := int_sub_zmod2_val (L.integralForm x y)
      have hmod : (2 : ℤ) * ((L.integralForm x y : ZMod 2).val : ℤ) ≡
          2 * L.integralForm x y [ZMOD 4] :=
        Int.modEq_iff_dvd.mpr ⟨k, by linarith⟩
      have h2 : (2 : ZMod 4) * ((L.integralForm x y : ZMod 2).val : ZMod 4) =
          ((2 * L.integralForm x y : ℤ) : ZMod 4) := by
        simpa using (ZMod.intCast_eq_intCast_iff _ _ 4).mpr hmod
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      rw [h2, Int.cast_mul, Int.cast_ofNat]

/-- The quadratic Gauss sum `∑_{x ∈ L / 2L} i ^ Q(x, x)` on `L / 2L`. -/
noncomputable def modTwoGaussSum : ℂ :=
  ∑ x : modTwoQuotient L, Complex.I ^ (modTwoQuadMod4 L x).val

theorem modTwoGaussSum_def :
    modTwoGaussSum L = ∑ x : modTwoQuotient L, Complex.I ^ (modTwoQuadMod4 L x).val := (rfl)

private lemma cI_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

private lemma cI_pow_zmod4_val_intCast (k : ℤ) : Complex.I ^ (k : ZMod 4).val = Complex.I ^ k := by
  have hmod := (ZMod.intCast_eq_intCast_iff ((k : ZMod 4).val : ℤ) k 4).mp (by simp)
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod
  norm_cast at hm
  have hk : k = ((k : ZMod 4).val : ℤ) + 4 * m := by linarith
  conv_rhs => rw [hk]
  rw [zpow_add₀ Complex.I_ne_zero, zpow_mul,
    show (Complex.I : ℂ) ^ (4 : ℤ) = 1 from by exact_mod_cast Complex.I_pow_four,
    one_zpow, mul_one, zpow_natCast]

private lemma cI_pow_zmod4_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, cI_pow_mod_four, pow_add]

private lemma cI_pow_two_mul_int (k : ℤ) :
    Complex.I ^ ((2 * k : ℤ) : ZMod 4).val = (-1 : ℂ) ^ (k : ZMod 2).val := by
  rw [cI_pow_zmod4_val_intCast]
  obtain ⟨m, hm⟩ := int_sub_zmod2_val k
  have hk : 2 * k = 2 * ((k : ZMod 2).val : ℤ) + 4 * m := by linarith
  rw [hk, zpow_add₀ Complex.I_ne_zero, zpow_mul, zpow_mul,
    show (Complex.I : ℂ) ^ (4 : ℤ) = 1 from by exact_mod_cast Complex.I_pow_four,
    one_zpow, mul_one, zpow_natCast, zpow_ofNat, Complex.I_sq]

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma sum_neg_one_pow_linear_eq_zero {ℓ : modTwoQuotient L →ₗ[ZMod 2] ZMod 2}
    (hℓ : ℓ ≠ 0) : ∑ y : modTwoQuotient L, (-1 : ℂ) ^ (ℓ y).val = 0 := by
  have hex : ∃ y₀ : modTwoQuotient L, ℓ y₀ = 1 := by
    by_contra h; apply hℓ; ext y; push Not at h
    rcases zmod2_cases (ℓ y) with hy | hy
    · exact hy
    · exact absurd hy (h y)
  obtain ⟨y₀, hy₀⟩ := hex
  let S : ℂ := ∑ y : modTwoQuotient L, (-1 : ℂ) ^ (ℓ y).val
  have hshift : S = -S := by
    calc S = ∑ y : modTwoQuotient L, (-1 : ℂ) ^ (ℓ (y + y₀)).val :=
          (Fintype.sum_equiv (Equiv.addRight y₀) _ _ fun _ ↦ rfl).symm
      _ = ∑ y : modTwoQuotient L, -((-1 : ℂ) ^ (ℓ y).val) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [map_add, hy₀]
          rcases zmod2_cases (ℓ y) with hy | hy
          · rw [hy, show (0 + 1 : ZMod 2).val = 1 from rfl,
              show (0 : ZMod 2).val = 0 from rfl]; norm_num
          · rw [hy, show (1 + 1 : ZMod 2).val = 0 from rfl,
              show (1 : ZMod 2).val = 1 from rfl]; norm_num
      _ = -S := by dsimp [S]; rw [Finset.sum_neg_distrib]
  exact (mul_eq_zero.mp (by linear_combination hshift : (2 : ℂ) * S = 0)).resolve_left (by norm_num)

/-- **Gauss sum square identity on `L / 2L`**: for any unimodular lattice `L` and any
characteristic vector `w : L`, `(modTwoGaussSum L) ^ 2 = 2 ^ rank(L) * i ^ Q(w, w)`. -/
theorem modTwoGaussSum_sq_eq (hL : L.IsUnimodular) {w : L} (hw : L.IsCharacteristicVector w) :
    (modTwoGaussSum L) ^ 2 = (2 : ℂ) ^ (Module.finrank ℤ L) * Complex.I ^ (L.integralNorm w) := by
  rw [modTwoGaussSum_def, sq]
  have h1 :
      (∑ x : modTwoQuotient L, Complex.I ^ (modTwoQuadMod4 L x).val) *
        (∑ y : modTwoQuotient L, Complex.I ^ (modTwoQuadMod4 L y).val) =
      ∑ u : modTwoQuotient L, Complex.I ^ (modTwoQuadMod4 L u).val *
        ∑ y : modTwoQuotient L, (-1 : ℂ) ^ (modTwoForm L (u + modTwoMk L w) y).val := by
    calc (∑ x : modTwoQuotient L, Complex.I ^ (modTwoQuadMod4 L x).val) *
          (∑ y : modTwoQuotient L, Complex.I ^ (modTwoQuadMod4 L y).val)
        = ∑ y : modTwoQuotient L, ∑ u : modTwoQuotient L,
            Complex.I ^ (modTwoQuadMod4 L (u + y)).val * Complex.I ^ (modTwoQuadMod4 L y).val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul ..).trans ?_
          exact (Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ ↦ rfl).symm
      _ = ∑ u : modTwoQuotient L, ∑ y : modTwoQuotient L,
            Complex.I ^ (modTwoQuadMod4 L (u + y)).val *
              Complex.I ^ (modTwoQuadMod4 L y).val := Finset.sum_comm
      _ = ∑ u : modTwoQuotient L, Complex.I ^ (modTwoQuadMod4 L u).val *
            ∑ y : modTwoQuotient L, (-1 : ℂ) ^ (modTwoForm L (u + modTwoMk L w) y).val := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          induction u using modTwoQuotient_ind with
          | h u₀ => induction y using modTwoQuotient_ind with
            | h y₀ =>
              rw [← modTwoMk_add, modTwoQuadMod4_mk, modTwoQuadMod4_mk, modTwoQuadMod4_mk,
                ← cI_pow_zmod4_add, ← modTwoMk_add, modTwoForm_apply]
              obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((L.isCharacteristicVector_iff w).mp hw y₀)
              have heq : (L.integralNorm (u₀ + y₀) + L.integralNorm y₀) ≡
                  (L.integralNorm u₀ + 2 * L.integralForm (u₀ + w) y₀) [ZMOD 4] := by
                rw [Int.modEq_iff_dvd, L.integralNorm_add, map_add, LinearMap.add_apply]
                exact ⟨-k, by linear_combination -2 * hk⟩
              have hcong : ((L.integralNorm (u₀ + y₀) : ZMod 4) + L.integralNorm y₀) =
                  ((L.integralNorm u₀ : ZMod 4) +
                    ((2 * L.integralForm (u₀ + w) y₀ : ℤ) : ZMod 4)) := by
                simpa only [Int.cast_add] using (ZMod.intCast_eq_intCast_iff _ _ 4).mpr heq
              rw [hcong, cI_pow_zmod4_add, cI_pow_two_mul_int]
  rw [h1]
  have hsingle : ∀ u ∈ (Finset.univ : Finset (modTwoQuotient L)), u ≠ modTwoMk L w →
      Complex.I ^ (modTwoQuadMod4 L u).val *
        ∑ y : modTwoQuotient L, (-1 : ℂ) ^ (modTwoForm L (u + modTwoMk L w) y).val = 0 := by
    intro u _ huw
    have hne : modTwoForm L (u + modTwoMk L w) ≠ 0 := fun hzero ↦ huw <| by
      have hbi := (nondegenerate_modTwoForm_of_isUnimodular L hL).1 _
        fun y ↦ DFunLike.congr_fun hzero y
      exact add_right_cancel (hbi.trans (modTwoQuotient_add_self L (modTwoMk L w)).symm)
    rw [sum_neg_one_pow_linear_eq_zero L hne, mul_zero]
  rw [Finset.sum_eq_single (modTwoMk L w) hsingle (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [modTwoQuotient_add_self, map_zero, LinearMap.zero_apply, ZMod.val_zero, pow_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_modTwoQuotient,
    modTwoQuadMod4_mk, cI_pow_zmod4_val_intCast, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Lattice isometries induce `ZMod 2`-linear equivalences on `L / 2L`. -/
noncomputable def isometryModTwoQuotientEquiv {W : Type v} [AddCommGroup W] [Module ℚ W]
    {M : IntegralLattice W} (e : Isometry L M) : modTwoQuotient L ≃ₗ[ZMod 2] modTwoQuotient M :=
  let qf := modTwoLift L ((modTwoMk M).comp e.carrierEquiv.toAddMonoidHom) fun y ↦ by
    change modTwoMk M (e.carrierEquiv ((2 : ℤ) • y)) = 0
    rw [map_smul, modTwoMk_eq_zero_iff]; exact ⟨e.carrierEquiv y, rfl⟩
  let qg := modTwoLift M ((modTwoMk L).comp e.carrierEquiv.symm.toAddMonoidHom) fun y ↦ by
    change modTwoMk L (e.carrierEquiv.symm ((2 : ℤ) • y)) = 0
    rw [map_smul, modTwoMk_eq_zero_iff]; exact ⟨e.carrierEquiv.symm y, rfl⟩
  { qf with
    invFun := qg
    left_inv := fun u ↦ by induction u using modTwoQuotient_ind with
      | h x => change modTwoMk L (e.carrierEquiv.symm (e.carrierEquiv x)) = modTwoMk L x; simp
    right_inv := fun v ↦ by induction v using modTwoQuotient_ind with
      | h y => change modTwoMk M (e.carrierEquiv (e.carrierEquiv.symm y)) = modTwoMk M y; simp }

@[simp]
theorem isometryModTwoQuotientEquiv_mk {W : Type v} [AddCommGroup W] [Module ℚ W]
    {M : IntegralLattice W} (e : Isometry L M) (x : L) :
    isometryModTwoQuotientEquiv L e (modTwoMk L x) = modTwoMk M (e.carrierEquiv x) := by
  unfold isometryModTwoQuotientEquiv modTwoLift modTwoMk; rfl

theorem modTwoGaussSum_eq_of_isometry {W : Type v} [AddCommGroup W] [Module ℚ W]
    {M : IntegralLattice W} (e : Isometry L M) : modTwoGaussSum L = modTwoGaussSum M := by
  rw [modTwoGaussSum_def, modTwoGaussSum_def]
  refine Fintype.sum_equiv (isometryModTwoQuotientEquiv L e).toEquiv _ _ fun u ↦ ?_
  induction u using modTwoQuotient_ind with
  | h x =>
    rw [LinearEquiv.coe_toEquiv, isometryModTwoQuotientEquiv_mk, modTwoQuadMod4_mk,
      modTwoQuadMod4_mk, e.integralNorm_carrierEquiv x]

/-- Mod-2 reduction of an orthogonal sum splits as the product of the mod-2 reductions. -/
noncomputable def modTwoQuotientOrthogonalSumEquiv {W : Type v} [AddCommGroup W] [Module ℚ W]
    (M : IntegralLattice W) :
    modTwoQuotient (L.orthogonalSum M) ≃ₗ[ZMod 2] modTwoQuotient L × modTwoQuotient M :=
  let f : L.orthogonalSum M →+ modTwoQuotient L × modTwoQuotient M :=
    ((modTwoMk L).comp (orthogonalSumFst L M).toAddMonoidHom).prod
      ((modTwoMk M).comp (orthogonalSumSnd L M).toAddMonoidHom)
  let qf := modTwoLift (L.orthogonalSum M) f fun y ↦ by
    ext
    · change modTwoMk L (orthogonalSumFst L M ((2 : ℤ) • y)) = 0
      rw [map_smul, modTwoMk_eq_zero_iff]; exact ⟨orthogonalSumFst L M y, rfl⟩
    · change modTwoMk M (orthogonalSumSnd L M ((2 : ℤ) • y)) = 0
      rw [map_smul, modTwoMk_eq_zero_iff]; exact ⟨orthogonalSumSnd L M y, rfl⟩
  let qg1 := modTwoLift L ((modTwoMk (L.orthogonalSum M)).comp
    (orthogonalSumInl L M).toAddMonoidHom) fun y ↦ by
    change modTwoMk (L.orthogonalSum M) (orthogonalSumInl L M ((2 : ℤ) • y)) = 0
    rw [map_smul, modTwoMk_eq_zero_iff]; exact ⟨orthogonalSumInl L M y, rfl⟩
  let qg2 := modTwoLift M ((modTwoMk (L.orthogonalSum M)).comp
    (orthogonalSumInr L M).toAddMonoidHom) fun y ↦ by
    change modTwoMk (L.orthogonalSum M) (orthogonalSumInr L M ((2 : ℤ) • y)) = 0
    rw [map_smul, modTwoMk_eq_zero_iff]; exact ⟨orthogonalSumInr L M y, rfl⟩
  { qf with
    invFun := qg1.coprod qg2
    left_inv := fun u ↦ by induction u using modTwoQuotient_ind with
      | h p =>
        change modTwoMk (L.orthogonalSum M) (orthogonalSumInl L M (orthogonalSumFst L M p)) +
          modTwoMk (L.orthogonalSum M) (orthogonalSumInr L M (orthogonalSumSnd L M p)) =
          modTwoMk (L.orthogonalSum M) p
        rw [← modTwoMk_add, orthogonalSumInl_fst_add_inr_snd_eq]
    right_inv := fun ⟨u, v⟩ ↦ by induction u using modTwoQuotient_ind with
      | h a => induction v using modTwoQuotient_ind with
        | h b =>
          ext
          · change modTwoMk L (orthogonalSumFst L M
              (orthogonalSumInl L M a + orthogonalSumInr L M b)) = modTwoMk L a; simp
          · change modTwoMk M (orthogonalSumSnd L M
              (orthogonalSumInl L M a + orthogonalSumInr L M b)) = modTwoMk M b; simp }

theorem modTwoGaussSum_orthogonalSum {W : Type v} [AddCommGroup W] [Module ℚ W]
    (M : IntegralLattice W) :
    modTwoGaussSum (L.orthogonalSum M) = modTwoGaussSum L * modTwoGaussSum M := by
  rw [modTwoGaussSum_def, modTwoGaussSum_def, modTwoGaussSum_def, Finset.sum_mul]
  let e := modTwoQuotientOrthogonalSumEquiv L M
  have hre : ∑ x : modTwoQuotient (L.orthogonalSum M),
      Complex.I ^ (modTwoQuadMod4 (L.orthogonalSum M) x).val =
      ∑ p : modTwoQuotient L × modTwoQuotient M,
        Complex.I ^ (modTwoQuadMod4 L p.1).val * Complex.I ^ (modTwoQuadMod4 M p.2).val := by
    refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_
    induction x using modTwoQuotient_ind with
    | h p =>
      have he : e (modTwoMk (L.orthogonalSum M) p) =
          (modTwoMk L (orthogonalSumFst L M p), modTwoMk M (orthogonalSumSnd L M p)) := rfl
      rw [LinearEquiv.coe_toEquiv, he, modTwoQuadMod4_mk, modTwoQuadMod4_mk,
        modTwoQuadMod4_mk, integralNorm_orthogonalSum, cI_pow_zmod4_val_intCast,
        cI_pow_zmod4_val_intCast, cI_pow_zmod4_val_intCast, zpow_add₀ Complex.I_ne_zero]
  rw [hre, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only
  rw [← Finset.mul_sum]

private noncomputable def rankOneCarrierEquiv (a : ℤ) : ℤ ≃ₗ[ℤ] rankOne a where
  toFun n := ⟨(n : ℚ), (mem_rankOne_carrier_iff a _).mpr ⟨n, rfl⟩⟩
  invFun x := (x : ℚ).num
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)
  left_inv n := Rat.num_intCast n
  right_inv x := by
    obtain ⟨k, hk⟩ := (mem_rankOne_carrier_iff a (x : ℚ)).mp x.property
    exact Subtype.ext (by change ((x : ℚ).num : ℚ) = x; rw [← hk, Rat.num_intCast])

theorem modTwoGaussSum_rankOne (a : ℤ) : modTwoGaussSum (rankOne a) = 1 + Complex.I ^ a := by
  rw [modTwoGaussSum_def]
  let b : Basis Unit ℤ (rankOne a) := (Basis.singleton Unit ℤ).map (rankOneCarrierEquiv a)
  let e := (modTwoQuotientEquivAux (rankOne a) b).toEquiv.trans (Equiv.funUnique Unit (ZMod 2))
  let v1 : rankOne a := b ()
  have h0 : e.symm 0 = modTwoMk (rankOne a) 0 := by apply e.injective; simp [e]
  have h1 : e.symm 1 = modTwoMk (rankOne a) v1 := by
    apply e.injective; rw [e.apply_symm_apply]
    change 1 = ((b.repr (b ()) () : ℤ) : ZMod 2); simp
  have hv1 : (v1 : ℚ) = (1 : ℤ) := by simp [v1, b, rankOneCarrierEquiv]
  have hsum := Fintype.sum_equiv e.symm
    (fun c : ZMod 2 ↦ Complex.I ^ (modTwoQuadMod4 (rankOne a) (e.symm c)).val)
    (fun x ↦ Complex.I ^ (modTwoQuadMod4 (rankOne a) x).val) (fun _ ↦ rfl)
  rw [← hsum]
  change (∑ c : Fin 2, Complex.I ^ (modTwoQuadMod4 (rankOne a) (e.symm c)).val) = 1 + Complex.I ^ a
  rw [Fin.sum_univ_two]
  change Complex.I ^ (modTwoQuadMod4 (rankOne a) (e.symm 0)).val +
    Complex.I ^ (modTwoQuadMod4 (rankOne a) (e.symm 1)).val = 1 + Complex.I ^ a
  rw [h0, h1, modTwoQuadMod4_mk, modTwoQuadMod4_mk, integralNorm_zero,
    integralNorm_rankOne_eq v1 hv1]
  simp [cI_pow_zmod4_val_intCast]

theorem modTwoGaussSum_rankOne_one : modTwoGaussSum (rankOne 1) = 1 + Complex.I := by
  simpa using modTwoGaussSum_rankOne 1

theorem modTwoGaussSum_rankOne_negOne : modTwoGaussSum (rankOne (-1)) = 1 - Complex.I := by
  rw [modTwoGaussSum_rankOne, zpow_neg_one, Complex.inv_I]; ring

theorem modTwoGaussSum_hyperbolicPlane : modTwoGaussSum hyperbolicPlane = 2 := by
  rw [modTwoGaussSum_def]
  let piTwo : (Fin 2 → ZMod 2) ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun v ↦ (v 0, v 1), invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e := (modTwoQuotientEquivAux hyperbolicPlane hyperbolicPlaneBasis).toEquiv.trans piTwo
  have he_symm : ∀ p : ZMod 2 × ZMod 2,
      e.symm p = modTwoMk hyperbolicPlane
        (∑ j : Fin 2, ((![p.1, p.2] j).val : ℤ) • hyperbolicPlaneBasis j) := fun p ↦ by
    apply e.injective; rw [e.apply_symm_apply]
    ext
    · change p.1 = ((hyperbolicPlaneBasis.repr _ 0 : ℤ) : ZMod 2)
      rw [basis_repr_sum_smul]; simp
    · change p.2 = ((hyperbolicPlaneBasis.repr _ 1 : ℤ) : ZMod 2)
      rw [basis_repr_sum_smul]; simp
  have hsum := Fintype.sum_equiv e.symm
    (fun p : ZMod 2 × ZMod 2 ↦ Complex.I ^ (2 * ((p.1).val : ℤ) * ((p.2).val : ℤ)))
    (fun x ↦ Complex.I ^ (modTwoQuadMod4 hyperbolicPlane x).val) fun p ↦ by
      rw [he_symm p, modTwoQuadMod4_mk, cI_pow_zmod4_val_intCast]
      congr 1; apply Int.cast_injective (α := ℚ)
      rw [integralNorm_cast, norm_apply, hyperbolicPlane_form_apply]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add,
        Submodule.coe_smul_of_tower, coe_hyperbolicPlaneBasis, Pi.add_apply, Pi.smul_apply,
        Pi.single_apply]
      norm_num; ring
  rw [← hsum, Fintype.sum_prod_type]
  change (∑ x : Fin 2, ∑ y : Fin 2, Complex.I ^ (2 * (x.val : ℤ) * (y.val : ℤ))) = 2
  rw [Fin.sum_univ_two]; simp only [Fin.sum_univ_two]; norm_num [Complex.I_sq]

end ModTwoWuGaussSum

/-! ### Wu--van der Blij Congruence and Even Unimodular Signature Divisibility by 8 -/

section WuVanDerBlij

/-- **Wu--van der Blij congruence:** for every unimodular integral lattice `L` and every
characteristic vector `w : L`, `σ(L) = sigPos - sigNeg ≡ Q(w, w) (mod 8)`. -/
theorem isCharacteristicElement_vanDerBlij_modEight {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hL : L.IsUnimodular) {w : L} (hw : L.IsCharacteristicVector w) :
    ((L.sigPos : ℤ) - L.sigNeg) ≡ L.integralNorm w [ZMOD 8] :=
  L.vanDerBlij hL hw

/-- Translating a characteristic vector by `2 • v` leaves its norm unchanged modulo `8`. -/
theorem isCharacteristicVector_add_two_smul_norm_modEight {V : Type u} [AddCommGroup V]
    [Module ℚ V] (L : IntegralLattice V) {w : L} (hw : L.IsCharacteristicVector w) (v : L) :
    L.integralNorm (w + (2 : ℤ) • v) ≡ L.integralNorm w [ZMOD 8] :=
  hw.integralNorm_add_two_smul_modEq v

/-- Any two characteristic vectors of a unimodular lattice have congruent norms modulo `8`. -/
theorem characteristicVector_norm_modEight_unique {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hL : L.IsUnimodular) {w₁ w₂ : L}
    (h₁ : L.IsCharacteristicVector w₁) (h₂ : L.IsCharacteristicVector w₂) :
    L.integralNorm w₁ ≡ L.integralNorm w₂ [ZMOD 8] :=
  hL.characteristicVector_integralNorm_modEq h₁ h₂

/-- **Wu--van der Blij congruence for abstract integral bilinear forms:** if `B` is a symmetric
perfect pairing on a finite free `ℤ`-module `A` and `w : A` is characteristic (`B w x ≡ B x x
(mod 2)` for all `x`), then `σ(B ⊗ ℚ) ≡ B w w (mod 8)`. -/
theorem bilinForm_isCharacteristic_vanDerBlij_modEight {A : Type u} [AddCommGroup A]
    [Module.Free ℤ A] [Module.Finite ℤ A] (B : LinearMap.BilinForm ℤ A)
    (hB : B.IsSymm) [B.IsPerfPair] {w : A} (hw : B.IsCharacteristic w) :
    ((_root_.sigPos (B.baseChange ℚ).toQuadraticMap : ℤ) -
      _root_.sigNeg (B.baseChange ℚ).toQuadraticMap) ≡ B w w [ZMOD 8] := by
  let L := ofIntegralForm B hB
  let e := ofIntegralForm.carrierIsometry B hB
  have hnd : L.form.Nondegenerate := by
    rw [ofIntegralForm_form]
    exact (LinearMap.BilinForm.nondegenerate_baseChange_iff B
      (Module.Free.chooseBasis ℤ A)).mpr (LinearMap.IsPerfPair.nondegenerate ‹_›)
  let _ : L.IsNondegenerate := ⟨hnd⟩
  have hU : L.IsUnimodular := by
    rw [L.isUnimodular_iff_integralForm_bijective]
    constructor
    · intro x₁ x₂ hx
      apply e.symm.injective; apply (LinearMap.IsPerfPair.bijective_left B).1; ext y
      calc B (e.symm x₁) y = L.integralForm (e (e.symm x₁)) (e y) := (e.map_app _ _).symm
        _ = L.integralForm x₁ (e y) := by rw [e.apply_symm_apply]
        _ = L.integralForm x₂ (e y) := DFunLike.congr_fun hx (e y)
        _ = L.integralForm (e (e.symm x₂)) (e y) := by rw [e.apply_symm_apply]
        _ = B (e.symm x₂) y := e.map_app _ _
    · intro φ
      obtain ⟨a, ha⟩ := (LinearMap.IsPerfPair.bijective_left B).2
        (φ.comp e.toLinearEquiv.toLinearMap)
      refine ⟨e a, ?_⟩; ext y
      change L.integralForm (e a) y = φ y
      rw [← e.apply_symm_apply y, e.map_app]
      exact DFunLike.congr_fun ha (e.symm y)
  have hwL : L.IsCharacteristicVector (e w) :=
    (L.isCharacteristicVector_iff_isCharacteristic (e w)).mpr (e.isCharacteristic_apply_iff.mpr hw)
  have hvan := isCharacteristicElement_vanDerBlij_modEight L hU hwL
  have hnorm : L.integralNorm (e w) = B w w := by rw [L.integralNorm_apply, e.map_app]
  simpa only [L, TauCeti.IntegralLattice.sigPos, TauCeti.IntegralLattice.sigNeg,
    ofIntegralForm_form, hnorm] using hvan

/-- **Signature divisibility by 8:** every even unimodular integral lattice satisfies
`8 ∣ sigPos - sigNeg`. -/
theorem evenUnimodularLattice_signatureDivByEight {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hE : L.IsEven) (hU : L.IsUnimodular) :
    (8 : ℤ) ∣ (L.sigPos : ℤ) - L.sigNeg := by
  have hw : L.IsCharacteristicVector 0 := (L.isEven_iff_isCharacteristicVector_zero).mp hE
  have hvan := isCharacteristicElement_vanDerBlij_modEight L hU hw
  rw [L.integralNorm_zero] at hvan
  exact Int.modEq_zero_iff_dvd.mp hvan

/-- Every positive-definite even unimodular lattice has rank divisible by `8`. -/
theorem evenUnimodularLattice_posDef_finrankDivByEight {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hE : L.IsEven) (hU : L.IsUnimodular) (hP : L.IsPosDef) :
    8 ∣ Module.finrank ℤ L := by
  have hs := hP.signature_eq
  simp only [signature, Prod.mk.injEq] at hs
  have hdvd := evenUnimodularLattice_signatureDivByEight L hE hU
  rw [hs.1, hs.2.2, Nat.cast_zero, sub_zero] at hdvd
  exact Int.ofNat_dvd.mp hdvd

/-- Every negative-definite even unimodular lattice has rank divisible by `8`. -/
theorem evenUnimodularLattice_negDef_finrankDivByEight {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hE : L.IsEven) (hU : L.IsUnimodular) (hN : L.IsNegDef) :
    8 ∣ Module.finrank ℤ L := by
  have hu : (-L).IsUnimodular := by
    rwa [isUnimodular_iff_discriminant_eq_one, discriminant_neg,
      ← isUnimodular_iff_discriminant_eq_one]
  simpa only [finrank_neg] using evenUnimodularLattice_posDef_finrankDivByEight
    (-L) ((isEven_neg_iff L).mpr hE) hu ((isPosDef_neg_iff L).mpr hN)

end WuVanDerBlij

/-! ### Blowup Invariants under `Q ⊕ ⟨±1⟩` -/

section BlowupInvariants

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- Blowup by a unit rank-one form `⟨ε⟩` (`ε : ℤˣ`). -/
noncomputable abbrev unitBlowup (L : IntegralLattice V) (ε : ℤˣ) : IntegralLattice (V × ℚ) :=
  L.orthogonalSum (rankOne (ε : ℤ))

/-- Positive blowup `L ⊕ ⟨+1⟩` (corresponding to `X # ℂℙ²`). -/
noncomputable abbrev posBlowup (L : IntegralLattice V) : IntegralLattice (V × ℚ) :=
  L.orthogonalSum (rankOne 1)

/-- Negative blowup `L ⊕ ⟨-1⟩` (corresponding to `X # \overline{ℂℙ²}`). -/
noncomputable abbrev negBlowup (L : IntegralLattice V) : IntegralLattice (V × ℚ) :=
  L.orthogonalSum (rankOne (-1))

theorem unitBlowup_def (L : IntegralLattice V) (ε : ℤˣ) :
    unitBlowup L ε = L.orthogonalSum (rankOne (ε : ℤ)) := (rfl)

theorem posBlowup_def (L : IntegralLattice V) : posBlowup L = L.orthogonalSum (rankOne 1) := (rfl)

theorem negBlowup_def (L : IntegralLattice V) :
    negBlowup L = L.orthogonalSum (rankOne (-1)) := (rfl)

theorem posBlowup_eq_unitBlowup_one (L : IntegralLattice V) : posBlowup L = unitBlowup L 1 := by
  simp only [posBlowup_def, unitBlowup_def, Units.val_one]

theorem negBlowup_eq_unitBlowup_negOne (L : IntegralLattice V) :
    negBlowup L = unitBlowup L (-1) := by
  simp only [negBlowup_def, unitBlowup_def, Units.val_neg, Units.val_one]

/-- An orthogonal sum of integral lattices is unimodular iff both summands are unimodular. -/
theorem isUnimodular_orthogonalSum_iff {W : Type v} [AddCommGroup W] [Module ℚ W]
    (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).IsUnimodular ↔ L.IsUnimodular ∧ M.IsUnimodular := by
  rw [isUnimodular_iff_discriminant_eq_one, isUnimodular_iff_discriminant_eq_one,
    isUnimodular_iff_discriminant_eq_one, discriminant_orthogonalSum]
  exact ⟨fun h ↦ ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2, mul_one]⟩

theorem isUnimodular_unitBlowup_iff (L : IntegralLattice V) (ε : ℤˣ) :
    (unitBlowup L ε).IsUnimodular ↔ L.IsUnimodular := by
  rw [unitBlowup_def, isUnimodular_orthogonalSum_iff, isUnimodular_rankOne_iff]
  exact and_iff_left ε.isUnit

theorem isUnimodular_posBlowup_iff (L : IntegralLattice V) :
    (posBlowup L).IsUnimodular ↔ L.IsUnimodular := by
  rw [posBlowup_eq_unitBlowup_one, isUnimodular_unitBlowup_iff]

theorem isUnimodular_negBlowup_iff (L : IntegralLattice V) :
    (negBlowup L).IsUnimodular ↔ L.IsUnimodular := by
  rw [negBlowup_eq_unitBlowup_negOne, isUnimodular_unitBlowup_iff]

/-- Blowing up by `⟨±1⟩` always destroys evenness. -/
theorem not_isEven_unitBlowup (L : IntegralLattice V) (ε : ℤˣ) : ¬ (unitBlowup L ε).IsEven := by
  rw [unitBlowup_def, isEven_orthogonalSum_iff, isEven_rankOne_iff]
  rintro ⟨_, he⟩; rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at he

theorem not_isEven_posBlowup (L : IntegralLattice V) : ¬ (posBlowup L).IsEven :=
  posBlowup_eq_unitBlowup_one L ▸ not_isEven_unitBlowup L 1

theorem not_isEven_negBlowup (L : IntegralLattice V) : ¬ (negBlowup L).IsEven :=
  negBlowup_eq_unitBlowup_negOne L ▸ not_isEven_unitBlowup L (-1)

private lemma rankOne_one_sigs :
    (rankOne 1).sigPos = 1 ∧ (rankOne 1).sigNull = 0 ∧ (rankOne 1).sigNeg = 0 := by
  simpa [signature] using rankOne_signature_of_pos (by norm_num : (0 : ℤ) < 1)

private lemma rankOne_negOne_sigs :
    (rankOne (-1)).sigPos = 0 ∧ (rankOne (-1)).sigNull = 0 ∧ (rankOne (-1)).sigNeg = 1 := by
  simpa [signature] using rankOne_signature_of_neg (by norm_num : (-1 : ℤ) < 0)

theorem sigPos_posBlowup (L : IntegralLattice V) :
    (posBlowup L).sigPos = L.sigPos + 1 := by
  rw [posBlowup_def, sigPos_orthogonalSum, rankOne_one_sigs.1]

theorem sigNeg_posBlowup (L : IntegralLattice V) : (posBlowup L).sigNeg = L.sigNeg := by
  rw [posBlowup_def, sigNeg_orthogonalSum, rankOne_one_sigs.2.2, add_zero]

theorem sigNull_posBlowup (L : IntegralLattice V) : (posBlowup L).sigNull = L.sigNull := by
  rw [posBlowup_def, sigNull_orthogonalSum, rankOne_one_sigs.2.1, add_zero]

theorem signature_posBlowup (L : IntegralLattice V) :
    (posBlowup L).signature = (L.sigPos + 1, L.sigNull, L.sigNeg) := by
  simp only [signature, sigPos_posBlowup, sigNull_posBlowup, sigNeg_posBlowup]

theorem sigPos_sub_sigNeg_posBlowup (L : IntegralLattice V) :
    ((posBlowup L).sigPos : ℤ) - (posBlowup L).sigNeg = (L.sigPos : ℤ) - L.sigNeg + 1 := by
  simp only [sigPos_posBlowup, sigNeg_posBlowup, Nat.cast_add, Nat.cast_one]; ring

theorem sigPos_negBlowup (L : IntegralLattice V) : (negBlowup L).sigPos = L.sigPos := by
  rw [negBlowup_def, sigPos_orthogonalSum, rankOne_negOne_sigs.1, add_zero]

theorem sigNeg_negBlowup (L : IntegralLattice V) :
    (negBlowup L).sigNeg = L.sigNeg + 1 := by
  rw [negBlowup_def, sigNeg_orthogonalSum, rankOne_negOne_sigs.2.2]

theorem sigNull_negBlowup (L : IntegralLattice V) : (negBlowup L).sigNull = L.sigNull := by
  rw [negBlowup_def, sigNull_orthogonalSum, rankOne_negOne_sigs.2.1, add_zero]

theorem signature_negBlowup (L : IntegralLattice V) :
    (negBlowup L).signature = (L.sigPos, L.sigNull, L.sigNeg + 1) := by
  simp only [signature, sigPos_negBlowup, sigNull_negBlowup, sigNeg_negBlowup]

theorem sigPos_sub_sigNeg_negBlowup (L : IntegralLattice V) :
    ((negBlowup L).sigPos : ℤ) - (negBlowup L).sigNeg = (L.sigPos : ℤ) - L.sigNeg - 1 := by
  simp only [sigPos_negBlowup, sigNeg_negBlowup, Nat.cast_add, Nat.cast_one]; ring

/-- Canonical pairing of a lattice vector `w : L` with an integer multiple `c : ℤ` of the
exceptional generator in `L ⊕ ⟨a⟩`. -/
noncomputable def blowupVector (L : IntegralLattice V) (a : ℤ) (w : L) (c : ℤ) :
    L.orthogonalSum (rankOne a) :=
  (orthogonalSumCarrierEquiv L (rankOne a)).symm
    (w, ⟨(c : ℚ), (mem_rankOne_carrier_iff a c).mpr ⟨c, rfl⟩⟩)

theorem orthogonalSumFst_blowupVector (L : IntegralLattice V) (a : ℤ) (w : L) (c : ℤ) :
    orthogonalSumFst L (rankOne a) (blowupVector L a w c) = w := by
  unfold blowupVector; rw [orthogonalSumFst_apply, LinearEquiv.apply_symm_apply]

theorem coe_orthogonalSumSnd_blowupVector (L : IntegralLattice V) (a : ℤ) (w : L) (c : ℤ) :
    ((orthogonalSumSnd L (rankOne a) (blowupVector L a w c) : rankOne a) : ℚ) = (c : ℤ) := by
  unfold blowupVector; rw [orthogonalSumSnd_apply, LinearEquiv.apply_symm_apply]

theorem integralNorm_blowupVector (L : IntegralLattice V) (a : ℤ) (w : L) (c : ℤ) :
    (L.orthogonalSum (rankOne a)).integralNorm (blowupVector L a w c) =
      L.integralNorm w + a * c ^ 2 := by
  rw [integralNorm_orthogonalSum, orthogonalSumFst_blowupVector,
    integralNorm_rankOne_eq _ (coe_orthogonalSumSnd_blowupVector L a w c)]

/-- Characteristic vectors of `rankOne (ε : ℤ)` (`ε : ℤˣ`) are precisely the odd integers. -/
theorem isCharacteristicVector_rankOne_unit_iff (ε : ℤˣ) (x : rankOne (ε : ℤ)) :
    (rankOne (ε : ℤ)).IsCharacteristicVector x ↔ ∃ c : ℤ, Odd c ∧ (c : ℚ) = x := by
  rw [(rankOne (ε : ℤ)).isCharacteristicVector_iff]
  obtain ⟨k, hk⟩ := (mem_rankOne_carrier_iff (ε : ℤ) (x : ℚ)).mp x.property
  constructor
  · intro hx; refine ⟨k, ?_, hk⟩
    let e : rankOne (ε : ℤ) := ⟨1, (mem_rankOne_carrier_iff (ε : ℤ) 1).mpr ⟨1, by norm_num⟩⟩
    have he : (e : ℚ) = (1 : ℤ) := by norm_num [e]
    have h1 := hx e
    rw [integralForm_rankOne_eq x e hk.symm he, integralNorm_rankOne_eq e he, mul_one,
      one_pow, mul_one, Int.modEq_iff_dvd] at h1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at h1 <;>
      apply Int.odd_iff.mpr <;> omega
  · rintro ⟨c, hc, hcx⟩ y
    obtain ⟨l, hl⟩ := (mem_rankOne_carrier_iff (ε : ℤ) (y : ℚ)).mp y.property
    rw [integralForm_rankOne_eq x y hcx.symm hl.symm, integralNorm_rankOne_eq y hl.symm,
      Int.modEq_iff_dvd]
    obtain ⟨m, rfl⟩ := hc
    obtain ⟨d, hd⟩ := Int.two_dvd_mul_add_one l
    refine ⟨(ε : ℤ) * (d - (m + 1) * l), ?_⟩
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> nlinarith

/-- Characterization of characteristic vectors in a unit blowup `L ⊕ ⟨ε⟩`. -/
theorem isCharacteristicVector_unitBlowup_iff (L : IntegralLattice V) (ε : ℤˣ)
    (u : unitBlowup L ε) :
    (unitBlowup L ε).IsCharacteristicVector u ↔
      L.IsCharacteristicVector (orthogonalSumFst L (rankOne (ε : ℤ)) u) ∧
        ∃ c : ℤ, Odd c ∧ (c : ℚ) = (orthogonalSumSnd L (rankOne (ε : ℤ)) u : rankOne (ε : ℤ)) := by
  rw [isCharacteristicVector_orthogonalSum_iff, isCharacteristicVector_rankOne_unit_iff]

theorem isCharacteristicVector_blowupVector_unit_iff (L : IntegralLattice V) (ε : ℤˣ)
    (w : L) (c : ℤ) :
    (unitBlowup L ε).IsCharacteristicVector (blowupVector L (ε : ℤ) w c) ↔
      L.IsCharacteristicVector w ∧ Odd c := by
  rw [isCharacteristicVector_unitBlowup_iff, orthogonalSumFst_blowupVector]
  constructor
  · rintro ⟨hw, ⟨c', hc', hcc'⟩⟩
    rw [coe_orthogonalSumSnd_blowupVector] at hcc'
    exact ⟨hw, (Int.cast_injective (α := ℚ) hcc') ▸ hc'⟩
  · rintro ⟨hw, hc⟩
    exact ⟨hw, ⟨c, hc, (coe_orthogonalSumSnd_blowupVector L (ε : ℤ) w c).symm⟩⟩

theorem integralNorm_posBlowup_characteristic_modEight (L : IntegralLattice V)
    (hL : L.IsUnimodular) {w : L} (hw : L.IsCharacteristicVector w) :
    (posBlowup L).integralNorm (blowupVector L 1 w 1) ≡
      ((posBlowup L).sigPos : ℤ) - (posBlowup L).sigNeg [ZMOD 8] :=
  (isCharacteristicElement_vanDerBlij_modEight (posBlowup L)
    ((isUnimodular_posBlowup_iff L).mpr hL)
    ((isCharacteristicVector_blowupVector_unit_iff L 1 w 1).mpr ⟨hw, odd_one⟩)).symm

theorem integralNorm_negBlowup_characteristic_modEight (L : IntegralLattice V)
    (hL : L.IsUnimodular) {w : L} (hw : L.IsCharacteristicVector w) :
    (negBlowup L).integralNorm (blowupVector L (-1) w 1) ≡
      ((negBlowup L).sigPos : ℤ) - (negBlowup L).sigNeg [ZMOD 8] :=
  (isCharacteristicElement_vanDerBlij_modEight (negBlowup L)
    ((isUnimodular_negBlowup_iff L).mpr hL)
    ((isCharacteristicVector_blowupVector_unit_iff L (-1) w 1).mpr ⟨hw, odd_one⟩)).symm

end BlowupInvariants

/-! ### Indefinite Odd Stabilization Isometries for `E₈` and `H` -/

section StabilizationIsometries

private def e8StabFwd {R : Type*} [Ring R] (p : (Fin 8 → R) × R) : R × (Fin 8 → R) :=
  let a := p.1; let t := p.2
  (a 1 + 3 * t, ![
    a 0 - a 1 - t, -a 0 - a 1 + a 2 - t, -a 1 - a 2 + a 3 - t,
    -a 3 + a 4 - t, -a 4 + a 5 - t, -a 5 + a 6 - t, -a 6 + a 7 - t, -a 7 - t])

private def e8StabBwd {R : Type*} [Ring R] (q : R × (Fin 8 → R)) : (Fin 8 → R) × R :=
  let h := q.1; let y := q.2
  (![
    -5 * h - y 0 - 2 * (y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7),
    -8 * h - 3 * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7),
    -10 * h - 3 * y 0 - 3 * y 1 - 4 * (y 2 + y 3 + y 4 + y 5 + y 6 + y 7),
    -15 * h - 5 * (y 0 + y 1 + y 2) - 6 * (y 3 + y 4 + y 5 + y 6 + y 7),
    -12 * h - 4 * (y 0 + y 1 + y 2 + y 3) - 5 * (y 4 + y 5 + y 6 + y 7),
    -9 * h - 3 * (y 0 + y 1 + y 2 + y 3 + y 4) - 4 * (y 5 + y 6 + y 7),
    -6 * h - 2 * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5) - 3 * (y 6 + y 7),
    -3 * h - (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6) - 2 * y 7
  ], 3 * h + (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7))

private noncomputable def e8StabLinearEquiv : ((Fin 8 → ℚ) × ℚ) ≃ₗ[ℚ] (ℚ × (Fin 8 → ℚ)) where
  toFun := e8StabFwd
  invFun := e8StabBwd
  map_add' p₁ p₂ := by
    ext i
    · simp [e8StabFwd]; ring
    · simp only [e8StabFwd, Pi.add_apply, Prod.fst_add, Prod.snd_add]; fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    · simp [e8StabFwd]; ring
    · simp only [e8StabFwd, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
        RingHom.id_apply]; fin_cases i <;> simp <;> ring
  left_inv p := by
    ext i
    · fin_cases i <;> simp [e8StabFwd, e8StabBwd] <;> ring
    · simp [e8StabFwd, e8StabBwd]; ring
  right_inv q := by
    ext i
    · simp [e8StabFwd, e8StabBwd]; ring
    · simp only [e8StabFwd, e8StabBwd]; fin_cases i <;> simp <;> ring

private lemma e8StabFwd_intCast (z : Fin 8 → ℤ) (t : ℤ) :
    e8StabFwd (fun i ↦ (z i : ℚ), (t : ℚ)) =
      (((e8StabFwd (z, t)).1 : ℚ), fun i ↦ ((e8StabFwd (z, t)).2 i : ℚ)) := by
  ext i <;> [simp [e8StabFwd]; (fin_cases i <;> simp [e8StabFwd])]

private lemma e8StabBwd_intCast (h : ℤ) (z : Fin 8 → ℤ) :
    e8StabBwd ((h : ℚ), fun i ↦ (z i : ℚ)) =
      (fun i ↦ ((e8StabBwd (h, z)).1 i : ℚ), ((e8StabBwd (h, z)).2 : ℚ)) := by
  ext i <;> [(fin_cases i <;> simp [e8StabBwd]); simp [e8StabBwd]]

/-- **Negative `E₈` stabilization isometry:** `(-E₈) ⊕ ⟨+1⟩ ≅ ⟨+1⟩ ⊕ 8⟨-1⟩`. -/
theorem negE8_orthogonalSum_posOne_iso :
    Nonempty (Isometry ((-typeE₈RootLattice).orthogonalSum (rankOne 1))
      ((rankOne 1).orthogonalSum (-unitLattice (Fin 8)))) := by
  refine ⟨{
    toLinearEquiv := e8StabLinearEquiv
    map_app' := fun p₁ p₂ ↦ by
      have h1 := form_ofGramMatrix_basisFun_apply (G := CartanMatrix.E 8)
        (hG := CartanMatrix.E_isSymm 8) p₁.1 p₂.1
      simp only [orthogonalSum_form, neg_form, LinearMap.BilinForm.prod_apply,
        LinearMap.neg_apply, rankOne_form_apply, unitLattice_form_apply, typeE₈RootLattice_def]
      rw [h1]
      change ((1 : ℤ) : ℚ) * (e8StabFwd p₁).1 * (e8StabFwd p₂).1 +
          -∑ i : Fin 8, (e8StabFwd p₁).2 i * (e8StabFwd p₂).2 i =
        -(∑ i : Fin 8, p₁.1 i * ∑ j : Fin 8, ((CartanMatrix.E 8 i j : ℤ) : ℚ) * p₂.1 j) +
          ((1 : ℤ) : ℚ) * p₁.2 * p₂.2
      simp only [e8StabFwd, Fin.sum_univ_eight, CartanMatrix.E_eight_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num; ring
    map_carrier := by
      ext q; rw [Submodule.mem_map]
      simp only [orthogonalSum_carrier, Submodule.mem_prod, neg_carrier,
        mem_typeE₈RootLattice_carrier_iff, mem_rankOne_carrier_iff, mem_unitLattice_carrier_iff]
      constructor
      · rintro ⟨p, ⟨ha, ⟨t, ht⟩⟩, rfl⟩; choose z hz using ha
        have hp : p = (fun i ↦ (z i : ℚ), (t : ℚ)) :=
          Prod.ext (funext fun i ↦ (hz i).symm) ht.symm
        change (∃ z₁ : ℤ, (z₁ : ℚ) = (e8StabFwd p).1) ∧
          ∀ i, ∃ z₂ : ℤ, (z₂ : ℚ) = (e8StabFwd p).2 i
        rw [hp, e8StabFwd_intCast]
        exact ⟨⟨(e8StabFwd (z, t)).1, rfl⟩, fun i ↦ ⟨(e8StabFwd (z, t)).2 i, rfl⟩⟩
      · rintro ⟨⟨h, hqh⟩, hy⟩; choose z hz using hy
        have hq : q = ((h : ℚ), fun i ↦ (z i : ℚ)) :=
          Prod.ext hqh.symm (funext fun i ↦ (hz i).symm)
        have heq : e8StabLinearEquiv.symm q =
            (fun i ↦ ((e8StabBwd (h, z)).1 i : ℚ), ((e8StabBwd (h, z)).2 : ℚ)) := by
          change e8StabBwd q = _; rw [hq, e8StabBwd_intCast]
        refine ⟨e8StabLinearEquiv.symm q, ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩⟩
        · rw [heq]; exact ⟨(e8StabBwd (h, z)).1 i, rfl⟩
        · rw [heq]; exact ⟨(e8StabBwd (h, z)).2, rfl⟩
        · exact e8StabLinearEquiv.apply_symm_apply q
  }⟩

private lemma neg_orthogonalSum {V : Type u} [AddCommGroup V] [Module ℚ V]
    {W : Type v} [AddCommGroup W] [Module ℚ W] (L : IntegralLattice V) (M : IntegralLattice W) :
    -(L.orthogonalSum M) = (-L).orthogonalSum (-M) := by
  apply IntegralLattice.ext
  · simp [neg_carrier, orthogonalSum_carrier]
  · exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
      simp [neg_form, orthogonalSum_form]; ring

private lemma neg_rankOne_one : -rankOne 1 = rankOne (-1) := by
  simpa using (rankOne_eq_neg_rankOne_neg (-1)).symm

private lemma neg_rankOne_negOne : -rankOne (-1) = rankOne 1 :=
  (rankOne_eq_neg_rankOne_neg 1).symm

/-- **Positive `E₈` stabilization isometry:** `E₈ ⊕ ⟨-1⟩ ≅ 8⟨+1⟩ ⊕ ⟨-1⟩`. -/
theorem e8_orthogonalSum_negOne_iso :
    Nonempty (Isometry (typeE₈RootLattice.orthogonalSum (rankOne (-1)))
      ((unitLattice (Fin 8)).orthogonalSum (rankOne (-1)))) := by
  obtain ⟨e⟩ := negE8_orthogonalSum_posOne_iso
  have hL : (-1 : ℤ) • ((-typeE₈RootLattice).orthogonalSum (rankOne 1)) =
      typeE₈RootLattice.orthogonalSum (rankOne (-1)) := by
    rw [← neg_def, neg_orthogonalSum, neg_neg, neg_rankOne_one]
  have hM : (-1 : ℤ) • ((rankOne 1).orthogonalSum (-unitLattice (Fin 8))) =
      (rankOne (-1)).orthogonalSum (unitLattice (Fin 8)) := by
    rw [← neg_def, neg_orthogonalSum, neg_neg, neg_rankOne_one]
  refine ⟨((Isometry.ofEq hL).symm.trans (e.smul (-1))).trans
    ((Isometry.ofEq hM).trans (Isometry.orthogonalSumComm _ _))⟩

private noncomputable def hypStabLinearEquiv :
    ((Fin 2 → ℚ) × ℚ) ≃ₗ[ℚ] (ℚ × (Fin 2 → ℚ)) where
  toFun p := (p.1 0 + p.1 1 + p.2, ![p.1 0 + p.2, p.1 1 + p.2])
  invFun q := (![q.1 - q.2 1, q.1 - q.2 0], q.2 0 + q.2 1 - q.1)
  map_add' p₁ p₂ := by
    ext i
    · simp; ring
    · fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    · simp; ring
    · fin_cases i <;> simp <;> ring
  left_inv p := by
    ext i
    · fin_cases i <;> simp
    · simp; ring
  right_inv q := by
    ext i
    · simp; ring
    · fin_cases i <;> simp

/-- **Hyperbolic plane negative blowup isometry:** `H ⊕ ⟨-1⟩ ≅ ⟨+1⟩ ⊕ 2⟨-1⟩`. -/
theorem hyperbolicPlane_orthogonalSum_negOne_iso :
    Nonempty (Isometry (hyperbolicPlane.orthogonalSum (rankOne (-1)))
      ((rankOne 1).orthogonalSum (-unitLattice (Fin 2)))) := by
  refine ⟨{
    toLinearEquiv := hypStabLinearEquiv
    map_app' := fun p₁ p₂ ↦ by
      simp only [orthogonalSum_form, neg_form, LinearMap.BilinForm.prod_apply,
        LinearMap.BilinForm.neg_apply, rankOne_form_apply, unitLattice_form_apply,
        hyperbolicPlane_form_apply, Fin.sum_univ_two]
      change ((1 : ℤ) : ℚ) * (p₁.1 0 + p₁.1 1 + p₁.2) * (p₂.1 0 + p₂.1 1 + p₂.2) +
          -((p₁.1 0 + p₁.2) * (p₂.1 0 + p₂.2) + (p₁.1 1 + p₁.2) * (p₂.1 1 + p₂.2)) =
        p₁.1 0 * p₂.1 1 + p₁.1 1 * p₂.1 0 + (-1 : ℤ) * p₁.2 * p₂.2
      norm_num; ring
    map_carrier := by
      ext q; rw [Submodule.mem_map]
      simp only [orthogonalSum_carrier, Submodule.mem_prod, neg_carrier,
        mem_hyperbolicPlane_carrier_iff, mem_rankOne_carrier_iff, mem_unitLattice_carrier_iff]
      constructor
      · rintro ⟨p, ⟨ha, ⟨t, ht⟩⟩, rfl⟩; choose z hz using ha
        refine ⟨⟨z 0 + z 1 + t, by
          change ((z 0 + z 1 + t : ℤ) : ℚ) =
            p.1 0 + p.1 1 + p.2; simp [hz 0, hz 1, ht]⟩, fun i ↦ ?_⟩
        fin_cases i
        · exact ⟨z 0 + t, by change ((z 0 + t : ℤ) : ℚ) = p.1 0 + p.2; simp [hz 0, ht]⟩
        · exact ⟨z 1 + t, by change ((z 1 + t : ℤ) : ℚ) = p.1 1 + p.2; simp [hz 1, ht]⟩
      · rintro ⟨⟨h, hqh⟩, hy⟩; choose z hz using hy
        refine ⟨hypStabLinearEquiv.symm q, ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩⟩
        · fin_cases i
          · exact ⟨h - z 1, by change ((h - z 1 : ℤ) : ℚ) = q.1 - q.2 1; simp [hqh, hz 1]⟩
          · exact ⟨h - z 0, by change ((h - z 0 : ℤ) : ℚ) = q.1 - q.2 0; simp [hqh, hz 0]⟩
        · exact ⟨z 0 + z 1 - h,
            by change ((z 0 + z 1 - h : ℤ) : ℚ) = q.2 0 + q.2 1 - q.1; simp [hqh, hz 0, hz 1]⟩
        · exact hypStabLinearEquiv.apply_symm_apply q
  }⟩

private def hyperbolicPlaneNegIso : Isometry (-hyperbolicPlane) hyperbolicPlane where
  toLinearEquiv :=
    { toFun := fun x ↦ ![-x 0, x 1], invFun := fun y ↦ ![-y 0, y 1]
      map_add' := fun x₁ x₂ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp }
  map_app' x y := by
    simp only [neg_form, LinearMap.BilinForm.neg_apply, hyperbolicPlane_form_apply]
    change (-x 0) * y 1 + x 1 * (-y 0) = -(x 0 * y 1 + x 1 * y 0); ring
  map_carrier := by
    ext y; rw [Submodule.mem_map]; simp only [neg_carrier, mem_hyperbolicPlane_carrier_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ i; choose z hz using hx
      fin_cases i
      · exact ⟨-z 0, by simp [hz 0]⟩
      · exact ⟨z 1, by simp [hz 1]⟩
    · intro hy; choose z hz using hy
      refine ⟨![-y 0, y 1], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact ⟨-z 0, by simp [hz 0]⟩
        · exact ⟨z 1, by simp [hz 1]⟩
      · ext i; fin_cases i <;> simp

/-- **Hyperbolic plane positive blowup isometry:** `H ⊕ ⟨+1⟩ ≅ 2⟨+1⟩ ⊕ ⟨-1⟩`. -/
theorem hyperbolicPlane_orthogonalSum_posOne_iso :
    Nonempty (Isometry (hyperbolicPlane.orthogonalSum (rankOne 1))
      ((unitLattice (Fin 2)).orthogonalSum (rankOne (-1)))) := by
  obtain ⟨e⟩ := hyperbolicPlane_orthogonalSum_negOne_iso
  have h1 : (-1 : ℤ) • (hyperbolicPlane.orthogonalSum (rankOne (-1))) =
      (-hyperbolicPlane).orthogonalSum (rankOne 1) := by
    rw [← neg_def, neg_orthogonalSum, neg_rankOne_negOne]
  have h2 : (-1 : ℤ) • ((rankOne 1).orthogonalSum (-unitLattice (Fin 2))) =
      (rankOne (-1)).orthogonalSum (unitLattice (Fin 2)) := by
    rw [← neg_def, neg_orthogonalSum, neg_neg, neg_rankOne_one]
  let e1 := hyperbolicPlaneNegIso.symm.orthogonalSum (Isometry.refl (rankOne 1))
  let e2 := ((Isometry.ofEq h1).symm.trans (e.smul (-1))).trans (Isometry.ofEq h2)
  exact ⟨(e1.trans e2).trans (Isometry.orthogonalSumComm _ _)⟩

private noncomputable def unitLatticeSuccIso (n : ℕ) :
    Isometry ((unitLattice (Fin n)).orthogonalSum (rankOne 1)) (unitLattice (Fin (n + 1))) where
  toLinearEquiv :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun y ↦ (Fin.init y, y (Fin.last n))
      map_add' := fun p₁ p₂ ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      map_smul' := fun c p ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      left_inv := fun p ↦ by ext <;> simp [Fin.init_snoc]
      right_inv := fun y ↦ Fin.snoc_init_self y }
  map_app' p₁ p₂ := by
    simp only [orthogonalSum_form, LinearMap.BilinForm.prod_apply, unitLattice_form_apply,
      rankOne_form_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring
  map_carrier := by
    ext y; rw [Submodule.mem_map]
    simp only [orthogonalSum_carrier, Submodule.mem_prod, mem_unitLattice_carrier_iff,
      mem_rankOne_carrier_iff]
    constructor
    · rintro ⟨p, ⟨hx, ⟨t, ht⟩⟩, rfl⟩ i; choose z hz using hx
      refine Fin.lastCases ⟨t, by simp [ht]⟩ (fun j ↦ ⟨z j, by simp [hz j]⟩) i
    · intro hy; choose z hz using hy
      refine ⟨(Fin.init y, y (Fin.last n)), ⟨fun j ↦ ⟨z j.castSucc, hz j.castSucc⟩,
        ⟨z (Fin.last n), hz (Fin.last n)⟩⟩, Fin.snoc_init_self y⟩

private noncomputable def unitLatticeOneIsoRankOne :
    Isometry (unitLattice (Fin 1)) (rankOne 1) where
  toLinearEquiv := LinearEquiv.funUnique (Fin 1) ℚ ℚ
  map_app' x y := by simp [unitLattice_form_apply, rankOne_form_apply]
  map_carrier := by
    ext y; rw [Submodule.mem_map]; simp only [mem_unitLattice_carrier_iff, mem_rankOne_carrier_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx 0
    · rintro ⟨z, rfl⟩; exact ⟨fun _ ↦ z, fun _ ↦ ⟨z, rfl⟩, rfl⟩

private noncomputable def negUnitLatticeTwoIso :
    Isometry (-unitLattice (Fin 2)) ((rankOne (-1)).orthogonalSum (rankOne (-1))) := by
  let eA : Isometry (-unitLattice (Fin 2))
      ((-1 : ℤ) • ((unitLattice (Fin 1)).orthogonalSum (rankOne 1))) :=
    by simpa only [← neg_def] using (unitLatticeSuccIso 1).symm.smul (-1)
  have hB : (-1 : ℤ) • ((unitLattice (Fin 1)).orthogonalSum (rankOne 1)) =
      (-unitLattice (Fin 1)).orthogonalSum (rankOne (-1)) := by
    rw [← neg_def, neg_orthogonalSum, neg_rankOne_one]
  have hR : (-1 : ℤ) • rankOne 1 = rankOne (-1) := by rw [← neg_def, neg_rankOne_one]
  exact eA.trans ((Isometry.ofEq hB).trans
    (((unitLatticeOneIsoRankOne.smul (-1)).trans (Isometry.ofEq hR)).orthogonalSum
      (Isometry.refl _)))

private noncomputable def isoSwapFirstTwo {A B C : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    (L₁ : IntegralLattice A) (L₂ : IntegralLattice B) (L₃ : IntegralLattice C) :
    Isometry (L₁.orthogonalSum (L₂.orthogonalSum L₃))
      (L₂.orthogonalSum (L₁.orthogonalSum L₃)) :=
  ((Isometry.orthogonalSumAssoc L₁ L₂ L₃).symm.trans
    ((Isometry.orthogonalSumComm L₁ L₂).orthogonalSum (Isometry.refl L₃))).trans
    (Isometry.orthogonalSumAssoc L₂ L₁ L₃)

/-- **Indefinite odd stabilization isometries for `E₈` and `H`:** bundles all four canonical
stabilization isometries: `(-E₈) ⊕ ⟨+1⟩ ≅ ⟨+1⟩ ⊕ 8⟨-1⟩`, `E₈ ⊕ ⟨-1⟩ ≅ 8⟨+1⟩ ⊕ ⟨-1⟩`,
`H ⊕ ⟨-1⟩ ≅ ⟨+1⟩ ⊕ 2⟨-1⟩`, and `(E₈ ⊕ H) ⊕ ⟨-1⟩ ≅ 9⟨+1⟩ ⊕ 2⟨-1⟩`. -/
theorem indefiniteOdd_addOneNegOne_e8PlusH_iso :
    Nonempty (Isometry ((-typeE₈RootLattice).orthogonalSum (rankOne 1))
      ((rankOne 1).orthogonalSum (-unitLattice (Fin 8)))) ∧
    Nonempty (Isometry (typeE₈RootLattice.orthogonalSum (rankOne (-1)))
      ((unitLattice (Fin 8)).orthogonalSum (rankOne (-1)))) ∧
    Nonempty (Isometry (hyperbolicPlane.orthogonalSum (rankOne (-1)))
      ((rankOne 1).orthogonalSum (-unitLattice (Fin 2)))) ∧
    Nonempty (Isometry ((typeE₈RootLattice.orthogonalSum hyperbolicPlane).orthogonalSum
      (rankOne (-1))) ((unitLattice (Fin 9)).orthogonalSum (-unitLattice (Fin 2)))) := by
  refine ⟨negE8_orthogonalSum_posOne_iso, e8_orthogonalSum_negOne_iso,
    hyperbolicPlane_orthogonalSum_negOne_iso, ?_⟩
  obtain ⟨eE8⟩ := e8_orthogonalSum_negOne_iso
  obtain ⟨eH⟩ := hyperbolicPlane_orthogonalSum_negOne_iso
  let r1 := rankOne (1 : ℤ); let rm1 := rankOne (-1 : ℤ)
  let s1 := Isometry.orthogonalSumAssoc typeE₈RootLattice hyperbolicPlane rm1
  let s2 := (Isometry.refl typeE₈RootLattice).orthogonalSum eH
  let s3 := (Isometry.refl typeE₈RootLattice).orthogonalSum
    ((Isometry.refl r1).orthogonalSum negUnitLatticeTwoIso)
  let s4 := (Isometry.refl typeE₈RootLattice).orthogonalSum (isoSwapFirstTwo r1 rm1 rm1)
  let s5 := (Isometry.orthogonalSumAssoc typeE₈RootLattice rm1 (r1.orthogonalSum rm1)).symm
  let s6 := eE8.orthogonalSum (Isometry.refl (r1.orthogonalSum rm1))
  let s7 := (Isometry.orthogonalSumAssoc (unitLattice (Fin 8)) rm1 _).trans <|
    ((Isometry.refl _).orthogonalSum (isoSwapFirstTwo rm1 r1 rm1)).trans
      (Isometry.orthogonalSumAssoc (unitLattice (Fin 8)) r1 _).symm
  let s8 := (unitLatticeSuccIso 8).orthogonalSum negUnitLatticeTwoIso.symm
  exact ⟨((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8⟩

/-- Exact mod-2 Gauss sum evaluation on `unitLattice (Fin n)`: `G(I_n) = (1 + i)^n`. -/
theorem modTwoGaussSum_unitLattice (n : ℕ) :
    modTwoGaussSum (unitLattice (Fin n)) = (1 + Complex.I) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, modTwoGaussSum_def]
    have hcard : Fintype.card (modTwoQuotient (unitLattice (Fin 0))) = 1 := by
      rw [card_modTwoQuotient, finrank_unitLattice, Fintype.card_fin, pow_zero]
    have _ : Subsingleton (modTwoQuotient (unitLattice (Fin 0))) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard.le
    rw [Fintype.sum_subsingleton _ 0, ← modTwoMk_zero, modTwoQuadMod4_mk, integralNorm_zero]; simp
  | succ k ih =>
    rw [← modTwoGaussSum_eq_of_isometry _ (unitLatticeSuccIso k), modTwoGaussSum_orthogonalSum,
      ih, modTwoGaussSum_rankOne_one, pow_succ]

/-- Exact mod-2 Gauss sum evaluation on the `E₈` root lattice: `G(E₈) = 16`. -/
theorem modTwoGaussSum_typeE8 : modTwoGaussSum typeE₈RootLattice = 16 := by
  obtain ⟨e⟩ := e8_orthogonalSum_negOne_iso
  have hmul : modTwoGaussSum typeE₈RootLattice * (1 - Complex.I) =
      (1 + Complex.I) ^ 8 * (1 - Complex.I) := by
    rw [← modTwoGaussSum_rankOne_negOne, ← modTwoGaussSum_orthogonalSum,
      modTwoGaussSum_eq_of_isometry _ e, modTwoGaussSum_orthogonalSum,
      modTwoGaussSum_unitLattice, modTwoGaussSum_rankOne_negOne]
  have hne : (1 - Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have h2 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
  calc modTwoGaussSum typeE₈RootLattice = (1 + Complex.I) ^ 8 := mul_right_cancel₀ hne hmul
    _ = ((1 + Complex.I) ^ 2) ^ 4 := by ring
    _ = (2 * Complex.I) ^ 4 := by rw [h2]
    _ = 16 := by rw [mul_pow, Complex.I_pow_four]; norm_num

end StabilizationIsometries

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete witness on `⟨+1⟩`: odd unimodular, characteristic vector `1`, `1 ≡ 1 (mod 8)`, and
Gauss sum `1 + i`. -/
theorem rankOne_one_wu_witness :
    let L := rankOne 1
    let w : L := ⟨1, (mem_rankOne_carrier_iff 1 1).mpr ⟨1, by norm_num⟩⟩
    L.IsUnimodular ∧ ¬ L.IsEven ∧ L.IsCharacteristicVector w ∧ L.integralNorm w = 1 ∧
      ((L.sigPos : ℤ) - L.sigNeg) ≡ L.integralNorm w [ZMOD 8] ∧
      modTwoGaussSum L = 1 + Complex.I := by
  intro L w
  have hw : L.IsCharacteristicVector w :=
    (isCharacteristicVector_rankOne_one_iff w).mpr ⟨1, odd_one, by norm_num [w]⟩
  have hU : L.IsUnimodular := (isUnimodular_rankOne_iff 1).mpr isUnit_one
  refine ⟨hU, ?_, hw, integralNorm_rankOne_eq w (by norm_num [w] : (w : ℚ) = (1 : ℤ)),
    isCharacteristicElement_vanDerBlij_modEight L hU hw, modTwoGaussSum_rankOne_one⟩
  rw [isEven_rankOne_iff]; decide

/-- Concrete witness on `⟨-1⟩`: odd unimodular, characteristic vector `1`, `-1 ≡ -1 (mod 8)`, and
Gauss sum `1 - i`. -/
theorem rankOne_negOne_wu_witness :
    let L := rankOne (-1)
    let w : L := ⟨1, (mem_rankOne_carrier_iff (-1) 1).mpr ⟨1, by norm_num⟩⟩
    L.IsUnimodular ∧ ¬ L.IsEven ∧ L.IsCharacteristicVector w ∧ L.integralNorm w = -1 ∧
      ((L.sigPos : ℤ) - L.sigNeg) ≡ L.integralNorm w [ZMOD 8] ∧
      modTwoGaussSum L = 1 - Complex.I := by
  intro L w
  have hU : L.IsUnimodular := (isUnimodular_rankOne_iff (-1)).mpr isUnit_neg_one
  have hw : L.IsCharacteristicVector w := by
    simpa using (isCharacteristicVector_rankOne_unit_iff (-1) w).mpr ⟨1, odd_one, by norm_num [w]⟩
  refine ⟨hU, ?_, hw, integralNorm_rankOne_eq w (by norm_num [w] : (w : ℚ) = (1 : ℤ)),
    isCharacteristicElement_vanDerBlij_modEight L hU hw, modTwoGaussSum_rankOne_negOne⟩
  rw [isEven_rankOne_iff]; decide

/-- Concrete witness on the hyperbolic plane `H`: even unimodular indefinite, `σ(H) = 0`,
`8 ∣ 0`, and Gauss sum `2`. -/
theorem hyperbolicPlane_wu_witness :
    hyperbolicPlane.IsEven ∧ hyperbolicPlane.IsUnimodular ∧ hyperbolicPlane.IsIndefinite ∧
      hyperbolicPlane.IsCharacteristicVector 0 ∧ hyperbolicPlane.signature = (1, 0, 1) ∧
      (8 : ℤ) ∣ (hyperbolicPlane.sigPos : ℤ) - hyperbolicPlane.sigNeg ∧
      modTwoGaussSum hyperbolicPlane = 2 := by
  have hU : hyperbolicPlane.IsUnimodular := by
    rw [isUnimodular_iff_discriminant_eq_one, hyperbolicPlane_discriminant]
  exact ⟨isEven_hyperbolicPlane, hU, isIndefinite_hyperbolicPlane,
    (hyperbolicPlane.isEven_iff_isCharacteristicVector_zero).mp isEven_hyperbolicPlane,
    hyperbolicPlane_signature,
    evenUnimodularLattice_signatureDivByEight hyperbolicPlane isEven_hyperbolicPlane hU,
    modTwoGaussSum_hyperbolicPlane⟩

/-- Concrete witness on `E₈`: even unimodular positive-definite of rank `8`, `σ(E₈) = 8`,
and Gauss sum `16`. -/
theorem typeE8_wu_witness :
    typeE₈RootLattice.IsEven ∧ typeE₈RootLattice.IsUnimodular ∧ typeE₈RootLattice.IsPosDef ∧
      typeE₈RootLattice.IsCharacteristicVector 0 ∧ typeE₈RootLattice.signature = (8, 0, 0) ∧
      8 ∣ Module.finrank ℤ typeE₈RootLattice ∧ modTwoGaussSum typeE₈RootLattice = 16 :=
  ⟨isEven_typeE₈RootLattice, isUnimodular_typeE₈RootLattice, isPosDef_typeE₈RootLattice,
    (typeE₈RootLattice.isEven_iff_isCharacteristicVector_zero).mp isEven_typeE₈RootLattice,
    by simpa [finrank_carrier, typeE₈RootLattice_def] using isPosDef_typeE₈RootLattice.signature_eq,
    evenUnimodularLattice_posDef_finrankDivByEight typeE₈RootLattice isEven_typeE₈RootLattice
      isUnimodular_typeE₈RootLattice isPosDef_typeE₈RootLattice,
    modTwoGaussSum_typeE8⟩

/-- Concrete witness on `(-E₈) ⊕ ⟨+1⟩`: odd unimodular indefinite with characteristic vector
`(0, 1)` of norm `1`, signature `(1, 0, 8)`, and `1 - 8 ≡ 1 (mod 8)`. -/
theorem negE8_posBlowup_wu_witness :
    let L := posBlowup (-typeE₈RootLattice)
    let w : L := blowupVector (-typeE₈RootLattice) 1 0 1
    L.IsUnimodular ∧ ¬ L.IsEven ∧ L.IsCharacteristicVector w ∧
      L.signature = (1, 0, 8) ∧ L.integralNorm w = 1 ∧
      ((L.sigPos : ℤ) - L.sigNeg) ≡ L.integralNorm w [ZMOD 8] := by
  intro L w
  have hU8 : (-typeE₈RootLattice).IsUnimodular := by
    rw [isUnimodular_iff_discriminant_eq_one, discriminant_neg,
      ← isUnimodular_iff_discriminant_eq_one]; exact isUnimodular_typeE₈RootLattice
  have hU : L.IsUnimodular := (isUnimodular_posBlowup_iff _).mpr hU8
  have hw : L.IsCharacteristicVector w := (isCharacteristicVector_blowupVector_unit_iff _ 1 0 1).mpr
    ⟨((-typeE₈RootLattice).isEven_iff_isCharacteristicVector_zero).mp
      ((isEven_neg_iff _).mpr isEven_typeE₈RootLattice), odd_one⟩
  have hsig8 : (-typeE₈RootLattice).signature = (0, 0, 8) := by
    have hp := isPosDef_typeE₈RootLattice.signature_eq
    have hr : Module.finrank ℤ typeE₈RootLattice = 8 := by rw [finrank_carrier]; simp
    rw [signature_neg]; simp only [signature, Prod.mk.injEq] at hp; rw [hp.1, hp.2.1, hp.2.2, hr]
  simp only [signature, Prod.mk.injEq] at hsig8
  exact ⟨hU, not_isEven_posBlowup _, hw,
    by rw [signature_posBlowup, hsig8.1, hsig8.2.1, hsig8.2.2],
    by dsimp [L, w]; rw [integralNorm_blowupVector]; simp,
    isCharacteristicElement_vanDerBlij_modEight L hU hw⟩

/-- Sharpness witness for unimodularity: `⟨2⟩` is even with `0` characteristic, yet fails
unimodularity and fails van der Blij's congruence (`σ = 1 ≢ 0 (mod 8)`). -/
theorem rankOne_two_nonUnimodular_sharpness :
    (rankOne 2).IsEven ∧ ¬ (rankOne 2).IsUnimodular ∧ (rankOne 2).IsCharacteristicVector 0 ∧
      ¬ (((rankOne 2).sigPos : ℤ) - (rankOne 2).sigNeg) ≡
        (rankOne 2).integralNorm 0 [ZMOD 8] := by
  refine ⟨isEven_rankOne_two_mul 1, ?_, isCharacteristicVector_rankOne_two 0,
    fun h ↦ (not_integralNorm_rankOne_two_modEq_signature 0) h.symm⟩
  rw [isUnimodular_rankOne_iff]; decide

/-- Sharpness witness for evenness: `unitLattice (Fin 1)` is unimodular and odd, and its
signature `1` is not divisible by `8`. -/
theorem unitLattice_one_odd_sharpness :
    (unitLattice (Fin 1)).IsUnimodular ∧ ¬ (unitLattice (Fin 1)).IsEven ∧
      ¬ ((8 : ℤ) ∣ ((unitLattice (Fin 1)).sigPos : ℤ) - (unitLattice (Fin 1)).sigNeg) := by
  refine ⟨isUnimodular_unitLattice (Fin 1), not_isEven_unitLattice (Fin 1), ?_⟩
  rw [show ((unitLattice (Fin 1)).sigPos : ℤ) - (unitLattice (Fin 1)).sigNeg = 1 by
    have hs := unitLattice_signature (ι := Fin 1)
    simp only [signature, Prod.mk.injEq, Fintype.card_fin] at hs; rw [hs.1, hs.2.2]; norm_num]
  decide

/-- Concrete witness for the `LinearMap.BilinForm ℤ` bridge on `LinearMap.mul ℤ ℤ`. -/
theorem bilinForm_mul_int_wu_witness :
    let B : LinearMap.BilinForm ℤ ℤ := LinearMap.mul ℤ ℤ
    B.IsSymm ∧ B.IsPerfPair ∧ B.IsCharacteristic (1 : ℤ) ∧
      ((_root_.sigPos (B.baseChange ℚ).toQuadraticMap : ℤ) -
        _root_.sigNeg (B.baseChange ℚ).toQuadraticMap) ≡ B 1 1 [ZMOD 8] := by
  intro B
  have hSymm : B.IsSymm := ⟨fun x y ↦ mul_comm x y⟩
  have hPerf : B.IsPerfPair := by
    refine ⟨⟨fun x y h ↦ ?_, fun φ ↦ ⟨φ 1, by ext; simp [B, mul_comm]⟩⟩,
      ⟨fun x y h ↦ ?_, fun φ ↦ ⟨φ 1, by ext; simp [B, mul_comm]⟩⟩⟩ <;>
      simpa [B] using DFunLike.congr_fun h 1
  have hchar : B.IsCharacteristic (1 : ℤ) := by
    rw [LinearMap.BilinForm.isCharacteristic_iff]
    intro x; rcases Int.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m - 2 * m ^ 2, by simp [B]; ring⟩
    · exact ⟨-m - 2 * m ^ 2, by simp [B]; ring⟩
  exact ⟨hSymm, hPerf, hchar, bilinForm_isCharacteristic_vanDerBlij_modEight B hSymm hchar⟩

end Witnesses

end LowDimTopology.WuCerfSeifertPlumb
