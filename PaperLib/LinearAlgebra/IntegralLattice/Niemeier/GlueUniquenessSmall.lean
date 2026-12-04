/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Signed

import Mathlib.GroupTheory.OrderOfElement
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.OrthogonalGroup
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Glue.Lagrangian

/-!
# Uniqueness of Root-Free Lagrangian Glue Codes for the 15 Smaller Niemeier Types

For each of the 15 smaller rootful Niemeier types (`E₈³`, `D₂₄`, `D₁₆ E₈`, `A₂₄`, `D₁₂²`,
`A₁₇ E₇`, `D₁₀ E₇²`, `A₁₅ D₉`, `D₈³`, `A₁₂²`, `A₁₁ D₇ E₆`, `E₆⁴`, `A₉² D₆`, `D₆⁴`, `A₈³`),
every Lagrangian root-free glue subgroup `H ≤ r.glueModule` produces a glued lattice isometric
to `r.lattice`. We also export a reusable automorphism toolkit for even type-`D` outer
automorphisms, componentwise sign changes, and component-preserving permutations.
All proofs use only standard Lean axioms.
-/

public section

namespace PaperLib.NiemeierClassification

open TauCeti TauCeti.IntegralLattice TauCeti.DynkinType TauCeti.RootfulNiemeierType

/-! ## Part 1: Outer diagram automorphism of `Dₙ` (`n ≥ 4`) -/

section TypeDOuterAut

private def lastNegSign (n : ℕ) [NeZero n] : Fin n → ℤˣ := fun i ↦ if i = ⊤ then -1 else 1

/-- The coordinate reflection of `checkerboardLattice n` negating its last coordinate. -/
noncomputable def checkerboardLastNeg (n : ℕ) [NeZero n] :
    IntegralLattice.Isometry (checkerboardLattice n) (checkerboardLattice n) where
  toIsometryEquiv :=
    { toLinearEquiv := signedEquiv (R := ℚ) (lastNegSign n) (Equiv.refl (Fin n))
      map_app' x y := by
        rw [checkerboardLattice_form_apply, checkerboardLattice_form_apply]
        simpa [dotProduct] using
          dotProduct_signedEquiv (R := ℚ) (lastNegSign n) (Equiv.refl _) x y }
  map_carrier := by
    rw [checkerboardLattice_carrier]
    refine le_antisymm
      (fun _ ⟨x, hx, h⟩ ↦ h ▸ (signedEquiv_mem_checkerboardCarrier_iff _ x).2 hx)
      fun x hx ↦ ⟨signedEquiv (lastNegSign n) (Equiv.refl _) x,
        (signedEquiv_mem_checkerboardCarrier_iff _ x).2 hx, signedEquiv_signedEquiv _ x⟩

@[simp]
theorem checkerboardLastNeg_apply (n : ℕ) [NeZero n] (x : Fin n → ℚ) (i : Fin n) :
    checkerboardLastNeg n x i = if i = ⊤ then -x i else x i := by
  change signedEquiv (R := ℚ) (lastNegSign n) (Equiv.refl (Fin n)) x i = _
  rw [signedEquiv_apply]; change ((lastNegSign n i : ℤ) : ℚ) * x i = _
  unfold lastNegSign; split_ifs <;> simp

@[simp]
theorem discriminantGroupEquiv_checkerboardLastNeg_vectorClass (n : ℕ) [NeZero n] :
    (checkerboardLastNeg n).discriminantGroupEquiv (checkerboardVectorClass n) =
      checkerboardVectorClass n := by
  conv_lhs => rw [checkerboardVectorClass_def n]
  rw [Isometry.discriminantGroupEquiv_mk, mk_eq_checkerboardVectorClass_iff,
    Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum (fun i ↦ if i = ⊤ then -2 else 0) (fun i ↦ by
    simp only [Pi.sub_apply, checkerboardLastNeg_apply, checkerboardVector_apply]
    split_ifs <;> norm_num)
    ⟨-1, by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num⟩

@[simp]
theorem discriminantGroupEquiv_checkerboardLastNeg_spinorClass (n : ℕ) [NeZero n] :
    (checkerboardLastNeg n).discriminantGroupEquiv (checkerboardSpinorClass n) =
      checkerboardCospinorClass n := by
  rw [checkerboardSpinorClass_def, Isometry.discriminantGroupEquiv_mk,
    mk_eq_checkerboardCospinorClass_iff, Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum 0 (fun i ↦ by
    simp only [Pi.sub_apply, checkerboardLastNeg_apply, checkerboardSpinor_apply,
      checkerboardCospinor_apply, Pi.zero_apply, Int.cast_zero]; split_ifs <;> norm_num)
    ⟨0, by simp⟩

@[simp]
theorem discriminantGroupEquiv_checkerboardLastNeg_cospinorClass (n : ℕ) [NeZero n] :
    (checkerboardLastNeg n).discriminantGroupEquiv (checkerboardCospinorClass n) =
      checkerboardSpinorClass n := by
  rw [checkerboardCospinorClass_def, Isometry.discriminantGroupEquiv_mk,
    mk_eq_checkerboardSpinorClass_iff, Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum 0 (fun i ↦ by
    simp only [Pi.sub_apply, checkerboardLastNeg_apply, checkerboardSpinor_apply,
      checkerboardCospinor_apply, Pi.zero_apply, Int.cast_zero]; split_ifs <;> norm_num)
    ⟨0, by simp⟩

/-- The outer diagram automorphism of `(D n).rootLattice ht` (`n ≥ 4`), transported from the
last-coordinate reflection of `checkerboardLattice n`. -/
noncomputable def typeDOuterAut (n : ℕ) (hn : 4 ≤ n) (ht : (DynkinType.D n).IsSimplyLaced) :
    IntegralLattice.Isometry ((DynkinType.D n).rootLattice ht) ((DynkinType.D n).rootLattice ht) :=
  have : NeZero n := ⟨by omega⟩
  (rootLatticeIsometryCheckerboard n hn ht).symm.conjMulEquiv (checkerboardLastNeg n)

theorem typeDOuterAut_apply (n : ℕ) (hn : 4 ≤ n) (ht : (DynkinType.D n).IsSimplyLaced)
    (x : Fin (DynkinType.D n).rank → ℚ) :
    have : NeZero n := ⟨by omega⟩
    typeDOuterAut n hn ht x = (rootLatticeIsometryCheckerboard n hn ht).symm
      (checkerboardLastNeg n (rootLatticeIsometryCheckerboard n hn ht x)) := by
  have : NeZero n := ⟨by omega⟩; rw [typeDOuterAut, Isometry.conjMulEquiv_apply, Isometry.symm_symm]

private def zmodTwoSpinorSwap : ZMod 2 × ZMod 2 ≃+ ZMod 2 × ZMod 2 :=
  { toFun p := (p.1 + p.2, p.2), invFun p := (p.1 + p.2, p.2),
    left_inv := by decide, right_inv := by decide, map_add' _ _ := by ext <;> dsimp; ring }

/-- The spinor--cospinor swap involution on `(D n).glueAlphabet ht` for even `n`, fixing labels
`0` and `2` and swapping `1 ↔ 3`. -/
noncomputable def typeDSpinorSwap (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n) :
    ((DynkinType.D n).glueAlphabet ht) ≃+ ((DynkinType.D n).glueAlphabet ht) :=
  let e : ((DynkinType.D n).glueAlphabet ht) ≃+ (ZMod 2 × ZMod 2) :=
    (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn)).toAddEquiv
  (e.trans zmodTwoSpinorSwap).trans e.symm

theorem typeDSpinorSwap_ofEq (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n)
    (x : (DynkinType.D n).glueAlphabet ht) :
    (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn)
        (typeDSpinorSwap n ht hn x) : ZMod 2 × ZMod 2) =
      let p : ZMod 2 × ZMod 2 :=
        FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn) x
      (p.1 + p.2, p.2) := by
  let e : ((DynkinType.D n).glueAlphabet ht) ≃+ (ZMod 2 × ZMod 2) :=
    (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn)).toAddEquiv
  change e (e.symm (zmodTwoSpinorSwap (e x))) = _; rw [e.apply_symm_apply]; rfl

@[simp]
theorem typeDSpinorSwap_apply_apply (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n)
    (x : (DynkinType.D n).glueAlphabet ht) :
    typeDSpinorSwap n ht hn (typeDSpinorSwap n ht hn x) = x := by
  apply (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn)).toAddEquiv.injective
  change (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn) _ : ZMod 2 × ZMod 2)
    = _; rw [typeDSpinorSwap_ofEq, typeDSpinorSwap_ofEq]; exact zmodTwoSpinorSwap.left_inv _

@[simp]
theorem typeDSpinorSwap_symm (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n) :
    (typeDSpinorSwap n ht hn).symm = typeDSpinorSwap n ht hn :=
  AddEquiv.ext fun x ↦
    (typeDSpinorSwap n ht hn).symm_apply_eq.mpr (typeDSpinorSwap_apply_apply n ht hn x).symm

@[simp]
theorem typeDSpinorSwap_glueLabelEquiv (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n)
    (i : Fin 4) :
    typeDSpinorSwap n ht hn ((DynkinType.D n).glueLabelEquiv ht i) =
      (DynkinType.D n).glueLabelEquiv ht (if i = 1 then 3 else if i = 3 then 1 else i) := by
  apply (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn)).toAddEquiv.injective
  change (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn) _ : ZMod 2 × ZMod 2)
    = (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn) _ : ZMod 2 × ZMod 2)
  rw [typeDSpinorSwap_ofEq, glueLabelEquiv_D_of_even, glueLabelEquiv_D_of_even]
  exact (by decide : ∀ j : Fin 4,
    ((((j.val / 2 : ℕ) : ZMod 2) + ((j.val % 2 : ℕ) : ZMod 2), ((j.val % 2 : ℕ) : ZMod 2)) :
      ZMod 2 × ZMod 2) =
    ((((if j = 1 then (3 : Fin 4) else if j = 3 then 1 else j).val / 2 : ℕ) : ZMod 2),
      (((if j = 1 then (3 : Fin 4) else if j = 3 then 1 else j).val % 2 : ℕ) : ZMod 2))) i

/-- **Compatibility of `typeDOuterAut` with `typeDSpinorSwap`**: the outer diagram automorphism
of `Dₙ` (for even `n ≥ 4`) induces `typeDSpinorSwap` on the glue alphabet. -/
theorem typeDOuterAut_discriminant (n : ℕ) (hv : (DynkinType.D n).Valid)
    (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n)
    (x : (DynkinType.D n).glueAlphabet ht) :
    (DynkinType.D n).glueAlphabetIsometry hv ht (typeDSpinorSwap n ht hn x) =
      (typeDOuterAut n (valid_D.mp hv) ht).discriminantQuadraticIsometry
        ((DynkinType.D n).isEven_rootLattice ht)
        ((DynkinType.D n).glueAlphabetIsometry hv ht x) := by
  have hn4 : 4 ≤ n := valid_D.mp hv; have : NeZero n := ⟨by omega⟩
  refine Eq.trans ?_ (Isometry.discriminantQuadraticIsometry_apply
    (typeDOuterAut n hn4 ht) ((DynkinType.D n).isEven_rootLattice ht) _).symm
  have houter : typeDOuterAut n hn4 ht =
      ((rootLatticeIsometryCheckerboard n hn4 ht).trans (checkerboardLastNeg n)).trans
        (rootLatticeIsometryCheckerboard n hn4 ht).symm :=
    Isometry.ext fun y ↦ by rw [typeDOuterAut_apply, Isometry.trans_apply, Isometry.trans_apply]
  rw [houter, Isometry.discriminantGroupEquiv_trans, Isometry.discriminantGroupEquiv_trans]
  change _ = (rootLatticeIsometryCheckerboard n hn4 ht).symm.discriminantGroupEquiv
    ((checkerboardLastNeg n).discriminantGroupEquiv
      ((rootLatticeIsometryCheckerboard n hn4 ht).discriminantGroupEquiv _))
  rw [glueAlphabetIsometry_D_apply_of_even n hv ht hn,
    glueAlphabetIsometry_D_apply_of_even n hv ht hn, Isometry.discriminantGroupEquiv_symm,
    LinearEquiv.apply_symm_apply]; congr 1
  let f := zmodTwoProdAddEquivCheckerboardDiscriminantGroup n hn
  let p : ZMod 2 × ZMod 2 := FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn) x
  change f (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn)
    (typeDSpinorSwap n ht hn x) : ZMod 2 × ZMod 2) =
    (checkerboardLastNeg n).discriminantGroupEquiv (f p)
  rw [typeDSpinorSwap_ofEq]; change f (p.1 + p.2, p.2) = _
  rcases (by decide : ∀ q : ZMod 2 × ZMod 2,
      q = (0, 0) ∨ q = (1, 0) ∨ q = (0, 1) ∨ q = (1, 1)) p with h | h | h | h <;> rw [h]
  · change f 0 = (checkerboardLastNeg n).discriminantGroupEquiv (f 0); simp only [map_zero]
  · change f (1, 0) = _; rw [zmodTwoProdAddEquivCheckerboardDiscriminantGroup_apply_one_zero,
      discriminantGroupEquiv_checkerboardLastNeg_vectorClass]
  · change f (1, 1) = _; rw [zmodTwoProdAddEquivCheckerboardDiscriminantGroup_apply_one_one,
      zmodTwoProdAddEquivCheckerboardDiscriminantGroup_apply_zero_one,
      discriminantGroupEquiv_checkerboardLastNeg_spinorClass]
  · change f (0, 1) = _; rw [zmodTwoProdAddEquivCheckerboardDiscriminantGroup_apply_zero_one,
      zmodTwoProdAddEquivCheckerboardDiscriminantGroup_apply_one_one,
      discriminantGroupEquiv_checkerboardLastNeg_cospinorClass]

/-- Either the outer automorphism of `Dₙ` (`b = true`) or the identity (`b = false`). -/
noncomputable def typeDOuterAutBool (n : ℕ) (hn : 4 ≤ n) (ht : (DynkinType.D n).IsSimplyLaced)
    (b : Bool) :
    IntegralLattice.Isometry ((DynkinType.D n).rootLattice ht) ((DynkinType.D n).rootLattice ht) :=
  if b then typeDOuterAut n hn ht else Isometry.refl _

/-- Either `typeDSpinorSwap` (`b = true`) or the identity (`b = false`). -/
noncomputable def typeDSpinorSwapBool (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n)
    (b : Bool) : ((DynkinType.D n).glueAlphabet ht) ≃+ ((DynkinType.D n).glueAlphabet ht) :=
  if b then typeDSpinorSwap n ht hn else AddEquiv.refl _

theorem typeDOuterAutBool_discriminant (n : ℕ) (hv : (DynkinType.D n).Valid)
    (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n) (b : Bool)
    (x : (DynkinType.D n).glueAlphabet ht) :
    (DynkinType.D n).glueAlphabetIsometry hv ht (typeDSpinorSwapBool n ht hn b x) =
      (typeDOuterAutBool n (valid_D.mp hv) ht b).discriminantQuadraticIsometry
        ((DynkinType.D n).isEven_rootLattice ht)
        ((DynkinType.D n).glueAlphabetIsometry hv ht x) := by
  cases b
  · simp only [typeDOuterAutBool, typeDSpinorSwapBool, Bool.false_eq_true, ↓reduceIte,
      AddEquiv.refl_apply]
    refine ((Isometry.discriminantQuadraticIsometry_apply (Isometry.refl _)
      ((DynkinType.D n).isEven_rootLattice ht) _).trans ?_).symm
    rw [Isometry.discriminantGroupEquiv_refl]; rfl
  · exact typeDOuterAut_discriminant n hv ht hn x

end TypeDOuterAut
/-! ## Part 2: Reusable glue-lattice automorphism toolkit -/
section GlueAutToolkit
/-- Sign multiplication `Isometry.unitsSMul u` on a root lattice induces scalar multiplication
by `u` on its glue alphabet. -/
theorem unitsSMul_discriminant_glueAlphabet (t : DynkinType) (hv : t.Valid) (ht : t.IsSimplyLaced)
    (u : ℤˣ) (x : t.glueAlphabet ht) :
    t.glueAlphabetIsometry hv ht (u • x) =
      (Isometry.unitsSMul u (t.rootLattice ht)).discriminantQuadraticIsometry
        (t.isEven_rootLattice ht) (t.glueAlphabetIsometry hv ht x) := by
  refine Eq.trans ?_ ((Isometry.discriminantQuadraticIsometry_apply
    (Isometry.unitsSMul u (t.rootLattice ht)) (t.isEven_rootLattice ht) _).trans
    (Isometry.discriminantGroupEquiv_unitsSMul_apply u _ _)).symm
  exact map_zsmul (t.glueAlphabetIsometry hv ht) (u : ℤ) x

/-- **Glued-lattice isometry from componentwise automorphisms and a component-preserving
permutation.** -/
noncomputable def gluedLatticeIsometryOfComponentAutsPerm
    {ι : Type*} [Fintype ι] {t : ι → DynkinType}
    {ht : ∀ i, (t i).IsSimplyLaced} (hv : ∀ i, (t i).Valid)
    {H H' : AddSubgroup (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i))}
    (hH : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic H)
    (hH' : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic H')
    (f : ∀ i, IntegralLattice.Isometry ((t i).rootLattice (ht i)) ((t i).rootLattice (ht i)))
    (g : ∀ i, (t i).glueAlphabet (ht i) → (t i).glueAlphabet (ht i))
    (hfg : ∀ i x, (t i).glueAlphabetIsometry (hv i) (ht i) (g i x) =
      (f i).discriminantQuadraticIsometry ((t i).isEven_rootLattice (ht i))
        ((t i).glueAlphabetIsometry (hv i) (ht i) x))
    (σ : Equiv.Perm ι) (hσ : ∀ i, t (σ i) = t i)
    (hHH' : ∀ w, piGlueAlphabetCongr t ht σ hσ (fun i ↦ g i (w i)) ∈ H' ↔ w ∈ H) :
    IntegralLattice.Isometry (gluedLattice t ht hv H hH) (gluedLattice t ht hv H' hH') :=
  let eσ := piGlueAlphabetCongr t ht σ hσ
  let Hmid := H'.comap eσ.toAddEquiv.toAddMonoidHom
  have hHmid : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic Hmid :=
    (FiniteQuadraticModule.isIsotropic_def _).mpr fun w hw ↦
      (eσ.map_app w).symm.trans (((FiniteQuadraticModule.isIsotropic_def _).mp hH') _ hw)
  (gluedLatticePiIsometry t ht hv H hH hv hHmid f g hfg hHH').trans
    (gluedLatticeIsometryOfEq t ht hv Hmid hHmid hv hH' σ hσ fun _ ↦ Iff.rfl)

private theorem natCard_eq_glueOrder_of_isLagrangian (r : RootfulNiemeierType)
    {H : AddSubgroup r.glueModule} (hH : r.glueModule.IsLagrangian H) :
    Nat.card H = r.glueOrder := by
  have hmul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement _
    (isNondegenerate_pi_glueAlphabet r.componentType r.isSimplyLaced_componentType) H
  rw [← hH.eq_orthogonalComplement, ← pow_two, ← r.glueOrder_sq_eq_natCard_glueModule] at hmul
  exact Nat.pow_left_injective two_ne_zero hmul

/-- **Reduction of glue-code uniqueness to forward inclusion** `r.glueSubgroup ≤ H.map φ`. -/
theorem nonempty_isometry_gluedLattice_of_le_map
    (r : RootfulNiemeierType) (H : AddSubgroup r.glueModule) (hH : r.glueModule.IsLagrangian H)
    (f : ∀ i, IntegralLattice.Isometry
      ((r.componentType i).rootLattice (r.isSimplyLaced_componentType i))
      ((r.componentType i).rootLattice (r.isSimplyLaced_componentType i)))
    (g : ∀ i, (r.componentType i).glueAlphabet (r.isSimplyLaced_componentType i) ≃+
      (r.componentType i).glueAlphabet (r.isSimplyLaced_componentType i))
    (hfg : ∀ i x, (r.componentType i).glueAlphabetIsometry
        (r.valid_componentType i) (r.isSimplyLaced_componentType i) (g i x) =
      (f i).discriminantQuadraticIsometry
        ((r.componentType i).isEven_rootLattice (r.isSimplyLaced_componentType i))
        ((r.componentType i).glueAlphabetIsometry
          (r.valid_componentType i) (r.isSimplyLaced_componentType i) x))
    (σ : Equiv.Perm (Fin r.components.length)) (hσ : ∀ i, r.componentType (σ i) = r.componentType i)
    (hsub : r.glueSubgroup ≤ H.map (AddEquiv.toAddMonoidHom ((AddEquiv.piCongrRight g).trans
      (piGlueAlphabetCongr r.componentType r.isSimplyLaced_componentType σ hσ).toAddEquiv))) :
    Nonempty (IntegralLattice.Isometry (gluedLattice r.componentType r.isSimplyLaced_componentType
      r.valid_componentType H hH.isIsotropic) r.lattice) := by
  let φ : r.glueModule ≃+ r.glueModule := (AddEquiv.piCongrRight g).trans
    (piGlueAlphabetCongr r.componentType r.isSimplyLaced_componentType σ hσ).toAddEquiv
  have heq : r.glueSubgroup = H.map φ.toAddMonoidHom := AddSubgroup.eq_of_le_of_card_ge hsub <| by
    rw [AddSubgroup.card_map_of_injective φ.injective, natCard_eq_glueOrder_of_isLagrangian r hH,
      r.natCard_glueSubgroup]
  rw [r.lattice_def]
  exact ⟨gluedLatticeIsometryOfComponentAutsPerm r.valid_componentType hH.isIsotropic
    r.isIsotropic_glueSubgroup f (fun i x ↦ g i x) hfg σ hσ fun w ↦
      heq.symm ▸ AddSubgroup.mem_map_iff_mem (f := φ.toAddMonoidHom) φ.injective⟩

/-- **Reduction of glue-code uniqueness to reverse inclusion** `H.map φ ≤ r.glueSubgroup`. -/
theorem nonempty_isometry_gluedLattice_of_map_le
    (r : RootfulNiemeierType) (H : AddSubgroup r.glueModule) (hH : r.glueModule.IsLagrangian H)
    (f : ∀ i, IntegralLattice.Isometry
      ((r.componentType i).rootLattice (r.isSimplyLaced_componentType i))
      ((r.componentType i).rootLattice (r.isSimplyLaced_componentType i)))
    (g : ∀ i, (r.componentType i).glueAlphabet (r.isSimplyLaced_componentType i) ≃+
      (r.componentType i).glueAlphabet (r.isSimplyLaced_componentType i))
    (hfg : ∀ i x, (r.componentType i).glueAlphabetIsometry
        (r.valid_componentType i) (r.isSimplyLaced_componentType i) (g i x) =
      (f i).discriminantQuadraticIsometry
        ((r.componentType i).isEven_rootLattice (r.isSimplyLaced_componentType i))
        ((r.componentType i).glueAlphabetIsometry
          (r.valid_componentType i) (r.isSimplyLaced_componentType i) x))
    (σ : Equiv.Perm (Fin r.components.length)) (hσ : ∀ i, r.componentType (σ i) = r.componentType i)
    (hsub : H.map (AddEquiv.toAddMonoidHom ((AddEquiv.piCongrRight g).trans
      (piGlueAlphabetCongr r.componentType r.isSimplyLaced_componentType σ hσ).toAddEquiv)) ≤
      r.glueSubgroup) :
    Nonempty (IntegralLattice.Isometry (gluedLattice r.componentType r.isSimplyLaced_componentType
      r.valid_componentType H hH.isIsotropic) r.lattice) :=
  let φ : r.glueModule ≃+ r.glueModule := (AddEquiv.piCongrRight g).trans
    (piGlueAlphabetCongr r.componentType r.isSimplyLaced_componentType σ hσ).toAddEquiv
  nonempty_isometry_gluedLattice_of_le_map r H hH f g hfg σ hσ <|
    (AddSubgroup.eq_of_le_of_card_ge hsub <| by
      rw [AddSubgroup.card_map_of_injective φ.injective, natCard_eq_glueOrder_of_isLagrangian r hH,
        r.natCard_glueSubgroup]).symm.le

end GlueAutToolkit
/-! ## Part 3: Explicit-family transport and compact coordinate bridges -/
section SmallHelpers
private noncomputable abbrev GluePi {m : ℕ} (t : Fin m → DynkinType)
    (ht : ∀ i, (t i).IsSimplyLaced) := FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)
private abbrev GlueUniq (r : RootfulNiemeierType) : Prop :=
  ∀ (H : AddSubgroup r.glueModule) (hH : r.glueModule.IsLagrangian H),
    (∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (r.componentType i).glueMinimum (r.isSimplyLaced_componentType i) (w i)) →
    Nonempty (IntegralLattice.Isometry (gluedLattice r.componentType r.isSimplyLaced_componentType
      r.valid_componentType H hH.isIsotropic) r.lattice)
private def unitsSMulAddEquiv {M : Type*} [AddCommGroup M] (u : ℤˣ) : M ≃+ M :=
  { toFun := (u • ·), invFun := (u • ·), map_add' := smul_add u,
    left_inv _ := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp,
    right_inv _ := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp }
private theorem refl_discriminant_addEquiv (t : DynkinType) (hv : t.Valid) (ht : t.IsSimplyLaced)
    (x : t.glueAlphabet ht) :
    t.glueAlphabetIsometry hv ht (AddEquiv.refl _ x) =
      (Isometry.refl (t.rootLattice ht)).discriminantQuadraticIsometry
        (t.isEven_rootLattice ht) (t.glueAlphabetIsometry hv ht x) := by
  rw [AddEquiv.refl_apply]
  refine ((Isometry.discriminantQuadraticIsometry_apply (Isometry.refl (t.rootLattice ht))
    (t.isEven_rootLattice ht) _).trans ?_).symm
  rw [Isometry.discriminantGroupEquiv_refl]; rfl
private theorem card_nsmul_eq_zero_of_mem {G : Type*} [AddCommGroup G] [Finite G]
    {H : AddSubgroup G} {x : G} (hx : x ∈ H) : Nat.card H • x = 0 := by
  have : Fintype H := Fintype.ofFinite H
  exact congrArg Subtype.val (show Nat.card H • (⟨x, hx⟩ : H) = 0 by
    rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero)
private theorem map_units_smul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M ≃+ N) (u : ℤˣ) (x : M) : f (u • x) = (u : ℤ) • f x := by rw [Units.smul_def, map_zsmul]
private theorem zmod_align_unit {m : ℕ} {a b : ZMod m} (h : a = b ∨ a = -b) :
    ((if a = b then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) • a = b := by
  rcases h with rfl | rfl; exacts [by simp, by by_cases h' : -b = b <;> simp [h']]
private theorem mem_ite_zero {G : Type*} [AddGroup G] {K : AddSubgroup G} (p : Prop) [Decidable p]
    {x : G} (hx : x ∈ K) : (if p then x else 0) ∈ K := by split_ifs; exacts [hx, K.zero_mem]
private theorem dvd_zmod_val_of_nsmul_eq_zero {m k : ℕ} [NeZero m] {a : ZMod m}
    (hk : k • a = 0) (hdvd : k ∣ m) (hk0 : 0 < k) : (m / k) ∣ a.val := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Nat.mul_div_cancel_left q hk0]
  exact Nat.dvd_of_mul_dvd_mul_left hk0 <| (ZMod.natCast_eq_zero_iff _ _).mp <| by
    rwa [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
private theorem mem_zmultiples_of_dvd {m d : ℕ} [NeZero m] (a : ZMod m) (h : d ∣ a.val) :
    a ∈ AddSubgroup.zmultiples (d : ZMod m) :=
  let ⟨k, hk⟩ := h; ⟨(k : ℤ), by
    change (k : ℤ) • (d : ZMod m) = a; rw [zsmul_eq_mul, ← ZMod.natCast_zmod_val a, hk]
    push_cast; ring⟩
private theorem card_zmultiples_zmod {m : ℕ} [NeZero m] (d : ℕ) (x : ZMod m) (hx : x = d) :
    Nat.card (AddSubgroup.zmultiples x) = m / Nat.gcd m d := by
  rw [hx, Nat.card_zmultiples, ZMod.addOrderOf_coe d (NeZero.ne m)]
private theorem card_le_two_of_unique_nonzero {G : Type*} [AddGroup G] {K : AddSubgroup G}
    (huniq : ∀ a ∈ K, ∀ b ∈ K, a ≠ 0 → b ≠ 0 → a = b) : Nat.card K ≤ 2 := by
  classical
  refine (Nat.card_le_card_of_injective (fun x : K ↦ decide (x.1 = 0)) fun a b hab ↦ Subtype.ext ?_
    ).trans (by simp [Nat.card_eq_fintype_card])
  by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;>
    first | exact ha.trans hb.symm | exact huniq a.1 a.2 b.1 b.2 ha hb | simp [ha, hb] at hab
private def isValidGlueNorm (q : ℚ) : Prop := q.den = 1 ∧ 2 ∣ q.num ∧ 4 ≤ q.num
private instance instDecidableIsValidGlueNorm (q : ℚ) : Decidable (isValidGlueNorm q) :=
  inferInstanceAs (Decidable (q.den = 1 ∧ 2 ∣ q.num ∧ 4 ≤ q.num))
private theorem isValidGlueNorm_sum {m : ℕ} (t : Fin m → DynkinType)
    (ht : ∀ i, (t i).IsSimplyLaced) {K : AddSubgroup (GluePi t ht)}
    (hK : (GluePi t ht).IsIsotropic K)
    (hmin : ∀ w ∈ K, w ≠ 0 → 4 ≤ ∑ i, (t i).glueMinimum (ht i) (w i))
    {w : GluePi t ht} (hw : w ∈ K) (hw0 : w ≠ 0) :
    isValidGlueNorm (∑ i, (t i).glueMinimum (ht i) (w i)) := by
  have hq := ((FiniteQuadraticModule.isIsotropic_def _).mp hK) w hw
  rw [quadratic_pi_glueAlphabet_eq_sum_glueMinimum_div_two] at hq
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).mp hq
  have h2k : ∑ i, (t i).glueMinimum (ht i) (w i) = ((2 * k : ℤ) : ℚ) := by
    rw [zsmul_eq_mul, mul_one] at hk; push_cast; linarith
  have h4 := hmin w hw hw0; rw [h2k] at h4 ⊢
  exact ⟨Rat.den_intCast (2 * k), by rw [Rat.num_intCast]; exact dvd_mul_right 2 k,
    by rw [Rat.num_intCast]; exact_mod_cast h4⟩
private theorem nonempty_isometry_via_family
    (r : RootfulNiemeierType) {m : ℕ} (t : Fin m → DynkinType)
    (ht : ∀ i, (t i).IsSimplyLaced) (hv : ∀ i, (t i).Valid)
    (hm : r.components.length = m) (hcomp : ∀ i, t (Fin.cast hm i) = r.componentType i)
    (hsolve : ∀ (K : AddSubgroup (GluePi t ht)), (GluePi t ht).IsIsotropic K →
      Nat.card K = r.glueOrder → (∀ w ∈ K, w ≠ 0 → 4 ≤ ∑ i, (t i).glueMinimum (ht i) (w i)) →
      ∃ (f : ∀ i, IntegralLattice.Isometry ((t i).rootLattice (ht i)) ((t i).rootLattice (ht i)))
        (g : ∀ i, (t i).glueAlphabet (ht i) ≃+ (t i).glueAlphabet (ht i)),
        (∀ i x, (t i).glueAlphabetIsometry (hv i) (ht i) (g i x) =
          (f i).discriminantQuadraticIsometry ((t i).isEven_rootLattice (ht i))
            ((t i).glueAlphabetIsometry (hv i) (ht i) x)) ∧
        ((∀ l ∈ r.glueWords, ∃ w ∈ K, encodeGlueWord t ht (fun i ↦ g i (w i)) = l) ∨
          (∀ w ∈ K, (fun i ↦ g i (w i)) ∈
            AddSubgroup.closure {v | ∃ l ∈ r.glueWords, decodeGlueWord t ht l = some v}))) :
    GlueUniq r := fun H hH hmin ↦ by
  let e := r.glueModuleIsometry ht hm hcomp
  let K := H.map e.toAddEquiv.toAddMonoidHom
  let Kr := r.glueSubgroup.map e.toAddEquiv.toAddMonoidHom
  have hKiso := (FiniteQuadraticModule.Isometry.isIsotropic_map_iff _ e H).mpr hH.isIsotropic
  have hKriso := (FiniteQuadraticModule.Isometry.isIsotropic_map_iff _ e r.glueSubgroup).mpr
    r.isIsotropic_glueSubgroup
  have hcardK : Nat.card K = r.glueOrder := by
    rw [AddSubgroup.card_map_of_injective e.toAddEquiv.injective,
      natCard_eq_glueOrder_of_isLagrangian r hH]
  have hcardKr : Nat.card Kr = r.glueOrder := by
    rw [AddSubgroup.card_map_of_injective e.toAddEquiv.injective, r.natCard_glueSubgroup]
  obtain ⟨f, g, hfg, hinc⟩ := hsolve K hKiso hcardK fun _ ⟨v, hvH, hv⟩ hv0 ↦ by
    subst hv; have := hmin v hvH (fun h ↦ hv0 (by simp [h]))
    rwa [← sum_glueMinimum_glueModuleIsometry r ht hm hcomp v] at this
  have hmap_eq : K.map (AddEquiv.piCongrRight g).toAddMonoidHom = Kr := by
    have hcardMap : Nat.card (K.map (AddEquiv.piCongrRight g).toAddMonoidHom) = r.glueOrder := by
      rw [AddSubgroup.card_map_of_injective (AddEquiv.piCongrRight g).injective, hcardK]
    have hKr : Kr = AddSubgroup.closure {v | ∃ l ∈ r.glueWords, decodeGlueWord t ht l = some v} :=
      r.map_glueSubgroup_glueModuleIsometry ht hm hcomp
    rw [hKr] at hcardKr ⊢
    rcases hinc with hle | hge
    · refine (AddSubgroup.eq_of_le_of_card_ge ?_ (by rw [hcardMap, hcardKr])).symm
      rw [AddSubgroup.closure_le]; rintro v ⟨l, hl, hdec⟩; obtain ⟨w, hwK, henc⟩ := hle l hl
      exact ⟨w, hwK, encodeGlueWord_injective t ht
        (henc.trans ((decodeGlueWord_eq_some_iff t ht l v).mp hdec))⟩
    · exact AddSubgroup.eq_of_le_of_card_ge (by rintro _ ⟨w, hwK, rfl⟩; exact hge w hwK)
        (by rw [hcardMap, hcardKr])
  have hσ : ∀ k : Fin m, r.componentType ((finCongr hm).symm k) = t k := fun k ↦ by
    have := (hcomp ((finCongr hm).symm k)).symm; simpa [finCongr] using this
  have hmem (S : AddSubgroup r.glueModule) (w : r.glueModule) :
      piGlueAlphabetCongr r.componentType r.isSimplyLaced_componentType (finCongr hm).symm hσ w ∈
        S.map e.toAddEquiv.toAddMonoidHom ↔ w ∈ S := by
    rw [show piGlueAlphabetCongr r.componentType r.isSimplyLaced_componentType
        (finCongr hm).symm hσ w = e w from encodeGlueWord_injective t ht (by
      rw [encodeGlueWord_glueModuleIsometry, encodeGlueWord_piGlueAlphabetCongr_eq_ofFn,
        encodeGlueWord_def]; subst hm; rfl)]
    exact AddSubgroup.mem_map_iff_mem (f := e.toAddEquiv.toAddMonoidHom) e.toAddEquiv.injective
  rw [r.lattice_def]
  exact ⟨((gluedLatticeIsometryOfEq r.componentType r.isSimplyLaced_componentType
    r.valid_componentType H hH.isIsotropic hv hKiso (finCongr hm).symm hσ (hmem H)).trans
    (gluedLatticePiIsometry t ht hv K hKiso hv hKriso f (fun i x ↦ g i x) hfg fun w ↦ by
      change (fun i ↦ g i (w i)) ∈ Kr ↔ w ∈ K; rw [← hmap_eq]
      exact AddSubgroup.mem_map_iff_mem (f := (AddEquiv.piCongrRight g).toAddMonoidHom)
        (AddEquiv.piCongrRight g).injective)).trans
    (gluedLatticeIsometryOfEq r.componentType r.isSimplyLaced_componentType
      r.valid_componentType r.glueSubgroup r.isIsotropic_glueSubgroup hv hKriso (finCongr hm).symm
      hσ (hmem r.glueSubgroup)).symm⟩
private theorem uniq_signs (r : RootfulNiemeierType) {m : ℕ} (t : Fin m → DynkinType)
    (ht : ∀ i, (t i).IsSimplyLaced) (hv : ∀ i, (t i).Valid)
    (hm : r.components.length = m) (hcomp : ∀ i, t (Fin.cast hm i) = r.componentType i)
    (hsolve : ∀ (K : AddSubgroup (GluePi t ht)), Nat.card K = r.glueOrder →
      (∀ w ∈ K, w ≠ 0 → isValidGlueNorm (∑ i, (t i).glueMinimum (ht i) (w i))) →
      ∃ u : Fin m → ℤˣ, ∀ l ∈ r.glueWords, ∃ w ∈ K, encodeGlueWord t ht (fun i ↦ u i • w i) = l) :
    GlueUniq r :=
  nonempty_isometry_via_family r t ht hv hm hcomp fun K hK hcard hKmin ↦
    let ⟨u, hu⟩ := hsolve K hcard fun _ hwK hw0 ↦ isValidGlueNorm_sum t ht hK hKmin hwK hw0
    ⟨fun i ↦ Isometry.unitsSMul (u i) ((t i).rootLattice (ht i)), fun i ↦ unitsSMulAddEquiv (u i),
      fun i x ↦ unitsSMul_discriminant_glueAlphabet (t i) (hv i) (ht i) (u i) x, Or.inl hu⟩
private theorem mem_closure_of_encode {m : ℕ} (t : Fin m → DynkinType)
    (ht : ∀ i, (t i).IsSimplyLaced) {r : RootfulNiemeierType} {w : GluePi t ht}
    (hl : encodeGlueWord t ht w ∈ r.glueWords) :
    w ∈ AddSubgroup.closure {v | ∃ l ∈ r.glueWords, decodeGlueWord t ht l = some v} :=
  AddSubgroup.subset_closure ⟨encodeGlueWord t ht w, hl, decodeGlueWord_encodeGlueWord t ht w⟩
private theorem encode_fin1 {t : Fin 1 → DynkinType} {ht : ∀ i, (t i).IsSimplyLaced} (w) :
    encodeGlueWord t ht w = [(((t 0).glueLabelEquiv (ht 0)).symm (w 0)).val] := by
  simp [encodeGlueWord_def]
private theorem encode_fin2 {t : Fin 2 → DynkinType} {ht : ∀ i, (t i).IsSimplyLaced} (w) :
    encodeGlueWord t ht w = [(((t 0).glueLabelEquiv (ht 0)).symm (w 0)).val,
    (((t 1).glueLabelEquiv (ht 1)).symm (w 1)).val] := by simp [encodeGlueWord_def, List.ofFn_succ]
private theorem encode_fin3 {t : Fin 3 → DynkinType} {ht : ∀ i, (t i).IsSimplyLaced} (w) :
    encodeGlueWord t ht w = [(((t 0).glueLabelEquiv (ht 0)).symm (w 0)).val,
    (((t 1).glueLabelEquiv (ht 1)).symm (w 1)).val,
    (((t 2).glueLabelEquiv (ht 2)).symm (w 2)).val] := by simp [encodeGlueWord_def, List.ofFn_succ]
private theorem encode_fin4 {t : Fin 4 → DynkinType} {ht : ∀ i, (t i).IsSimplyLaced} (w) :
    encodeGlueWord t ht w = [(((t 0).glueLabelEquiv (ht 0)).symm (w 0)).val,
    (((t 1).glueLabelEquiv (ht 1)).symm (w 1)).val,
    (((t 2).glueLabelEquiv (ht 2)).symm (w 2)).val,
    (((t 3).glueLabelEquiv (ht 3)).symm (w 3)).val] := by simp [encodeGlueWord_def, List.ofFn_succ]
private theorem ne_zero_of_apply {G H : Type*} [AddGroup G] [AddGroup H] {φ : G →+ H}
    {x : G} {y : H} (h : φ x = y) (hy : y ≠ 0) : x ≠ 0 := fun h0 ↦ hy (by rw [← h, h0, map_zero])
private theorem exists_ne_zero_of_one_lt_card {G : Type*} [AddGroup G] {K : AddSubgroup G}
    (hcard : 1 < Nat.card K) : ∃ w ∈ K, w ≠ 0 := by
  by_contra h; push Not at h
  rw [show K = ⊥ from eq_bot_iff.mpr fun w hw ↦ h w hw, AddSubgroup.card_bot] at hcard; omega
private theorem card_map_of_trivial_ker {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {K : AddSubgroup G} (φ : G →+ H) (hker : ∀ x ∈ K, φ x = 0 → x = 0) :
    Nat.card (K.map φ) = Nat.card K :=
  (Nat.card_congr <| Equiv.ofBijective (fun x : K ↦ (⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩ : K.map φ))
    ⟨fun a b h ↦ Subtype.ext <| sub_eq_zero.mp <| hker (a.1 - b.1) (K.sub_mem a.2 b.2)
       (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val h)),
     fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩).symm
private theorem surjective_of_trivial_ker_of_card_eq {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite H] {K : AddSubgroup G} (φ : G →+ H) (hcard : Nat.card K = Nat.card H)
    (hker : ∀ x ∈ K, φ x = 0 → x = 0) : ∀ y : H, ∃ x ∈ K, φ x = y := fun y ↦
  show y ∈ K.map φ from
    (AddSubgroup.eq_of_le_of_card_ge (H := K.map φ) le_top
      (by rw [card_map_of_trivial_ker φ hker, hcard, AddSubgroup.card_top])).symm ▸ trivial
private theorem zmod_mem_map_of_trivial_ker {G : Type*} [AddCommGroup G] [Finite G]
    {K : AddSubgroup G} {m d k : ℕ} [NeZero m] (φ : G →+ ZMod m) (hcard : Nat.card K = k)
    (hmd : m = k * d) (hk0 : 0 < k) (hd : m / Nat.gcd m d = k)
    (hker : ∀ x ∈ K, φ x = 0 → x = 0) : ∃ x ∈ K, φ x = (d : ZMod m) := by
  have heq : K.map φ = AddSubgroup.zmultiples (d : ZMod m) :=
    AddSubgroup.eq_of_le_of_card_ge (fun _ ⟨w, hwK, hw⟩ ↦ by
      rw [← hw]; exact mem_zmultiples_of_dvd _ <|
        (show m / k = d by rw [hmd, Nat.mul_div_cancel_left d hk0]) ▸ dvd_zmod_val_of_nsmul_eq_zero
          (by rw [← map_nsmul, ← hcard, card_nsmul_eq_zero_of_mem hwK, map_zero]) ⟨d, hmd⟩ hk0)
      (by rw [card_map_of_trivial_ker φ hker, hcard, card_zmultiples_zmod d (d : ZMod m) rfl, hd])
  exact show (d : ZMod m) ∈ K.map φ by rw [heq]; exact AddSubgroup.mem_zmultiples _
private theorem card_ker_mul_card_map {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (K : AddSubgroup G) (φ : G →+ H) :
    Nat.card ((φ.comp K.subtype).ker) * Nat.card (K.map φ) = Nat.card K := by
  have hq : Nat.card (K ⧸ (φ.comp K.subtype).ker) = Nat.card (K.map φ) := by
    rw [← show (φ.comp K.subtype).range = K.map φ by
      ext y; simp [AddMonoidHom.mem_range, AddSubgroup.mem_map]]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange _).toEquiv
  rw [← hq, mul_comm, ← AddSubgroup.index_eq_card, AddSubgroup.index_mul_card]
private theorem card_ker_top_of_bounds {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype H]
    {K : AddSubgroup G} (φ : G →+ H) {a : ℕ} (ha : 0 < a)
    (hcard : Nat.card K = a * Fintype.card H) (hker : Nat.card ((φ.comp K.subtype).ker) ≤ a) :
    Nat.card ((φ.comp K.subtype).ker) = a ∧ K.map φ = ⊤ := by
  have hH : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  have him : Nat.card (K.map φ) ≤ Fintype.card H :=
    (AddSubgroup.card_le_of_le (le_top : K.map φ ≤ ⊤)).trans (by simp [Nat.card_eq_fintype_card])
  have hmul := card_ker_mul_card_map K φ
  exact ⟨by nlinarith, AddSubgroup.eq_of_le_of_card_ge le_top
    (by simp only [AddSubgroup.card_top, Nat.card_eq_fintype_card]; nlinarith)⟩
private noncomputable def eA (n : ℕ) (ht : (DynkinType.A n).IsSimplyLaced) :
    ((DynkinType.A n).glueAlphabet ht) ≃+ ZMod (n + 1) := AddEquiv.refl _
private noncomputable def eE6 (ht : DynkinType.E6.IsSimplyLaced) :
    (DynkinType.E6.glueAlphabet ht) ≃+ ZMod 3 := AddEquiv.refl _
private noncomputable def eE7 (ht : DynkinType.E7.IsSimplyLaced) :
    (DynkinType.E7.glueAlphabet ht) ≃+ ZMod 2 := AddEquiv.refl _
private noncomputable def eDEven (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n) :
    ((DynkinType.D n).glueAlphabet ht) ≃+ (ZMod 2 × ZMod 2) :=
  (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn)).toAddEquiv
private noncomputable def eDOdd (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Odd n) :
    ((DynkinType.D n).glueAlphabet ht) ≃+ ZMod 4 :=
  (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_odd n ht hn)).toAddEquiv
private def dEvenMin (n : ℕ) (p : ZMod 2 × ZMod 2) : ℚ :=
  if p.2 = 1 then (n : ℚ) / 4 else if p.1 = 1 then 1 else 0
private def d2Label (p : ZMod 2 × ZMod 2) : ℕ := 2 * p.1.val + p.2.val
private def swapPair (b : Bool) (p : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if b then (p.1 + p.2, p.2) else p
private theorem dEvenMin_swapPair (n : ℕ) (b : Bool) (p : ZMod 2 × ZMod 2) :
    dEvenMin n (swapPair b p) = dEvenMin n p := by
  have hp : p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by revert p; decide
  cases b <;> rcases hp with rfl | rfl | rfl | rfl <;> simp [swapPair, dEvenMin]
private theorem swapPair_00 (b : Bool) : swapPair b (0, 0) = (0, 0) := by cases b <;> decide
private theorem swapPair_10 (b : Bool) : swapPair b (1, 0) = (1, 0) := by cases b <;> decide
private theorem swapPair_to_01 {p : ZMod 2 × ZMod 2} (hp : p = (0, 1) ∨ p = (1, 1)) :
    swapPair (decide (p = (1, 1))) p = (0, 1) := by rcases hp with rfl | rfl <;> decide
private theorem swapPair_to_11 {p : ZMod 2 × ZMod 2} (hp : p = (0, 1) ∨ p = (1, 1)) :
    swapPair (decide (p = (0, 1))) p = (1, 1) := by rcases hp with rfl | rfl <;> decide
private theorem swapPair_other {p q : ZMod 2 × ZMod 2} (hp : p = (0, 1) ∨ p = (1, 1))
    (hq : q = (0, 1) ∨ q = (1, 1)) (hpq : p + q = (1, 0)) :
    swapPair (decide (p = (1, 1))) q = (1, 1) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    first | decide | exact absurd hpq (by decide)
private theorem val_symm_A (n : ℕ) (ht : (DynkinType.A n).IsSimplyLaced) (x) :
    (((DynkinType.A n).glueLabelEquiv ht).symm x).val = (eA n ht x).val := by
  change (((DynkinType.A n).glueLabelEquiv ht).symm (eA n ht x)).val = _
  rw [glueLabelEquiv_A_symm_apply]
private theorem val_symm_E6 (ht : DynkinType.E6.IsSimplyLaced) (x) :
    ((DynkinType.E6.glueLabelEquiv ht).symm x).val = (eE6 ht x).val := by
  have hy : x = DynkinType.E6.glueLabelEquiv ht ⟨(eE6 ht x).val, ZMod.val_lt _⟩ := by
    change eE6 ht x = _; rw [glueLabelEquiv_E6, ZMod.natCast_zmod_val]
  conv_lhs => rw [hy]; rw [Equiv.symm_apply_apply]
private theorem val_symm_E7 (ht : DynkinType.E7.IsSimplyLaced) (x) :
    ((DynkinType.E7.glueLabelEquiv ht).symm x).val = (eE7 ht x).val := by
  have hy : x = DynkinType.E7.glueLabelEquiv ht ⟨(eE7 ht x).val, ZMod.val_lt _⟩ := by
    change eE7 ht x = _; rw [glueLabelEquiv_E7, ZMod.natCast_zmod_val]
  conv_lhs => rw [hy]; rw [Equiv.symm_apply_apply]
private theorem val_symm_D_even (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n) (x) :
    (((DynkinType.D n).glueLabelEquiv ht).symm x).val = d2Label (eDEven n ht hn x) := by
  conv_rhs => rw [(((DynkinType.D n).glueLabelEquiv ht).apply_symm_apply x).symm]
  have h' : eDEven n ht hn ((DynkinType.D n).glueLabelEquiv ht
      (((DynkinType.D n).glueLabelEquiv ht).symm x)) = _ := glueLabelEquiv_D_of_even n ht hn _
  have hlt : (((DynkinType.D n).glueLabelEquiv ht).symm x).val < 4 := Fin.isLt _
  dsimp [d2Label]; rw [h', ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
  omega
private theorem val_symm_D_odd (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Odd n) (x) :
    (((DynkinType.D n).glueLabelEquiv ht).symm x).val = (eDOdd n ht hn x).val := by
  conv_rhs => rw [(((DynkinType.D n).glueLabelEquiv ht).apply_symm_apply x).symm]
  have h' : eDOdd n ht hn ((DynkinType.D n).glueLabelEquiv ht
      (((DynkinType.D n).glueLabelEquiv ht).symm x)) = _ := glueLabelEquiv_D_of_odd n ht hn _
  rw [h', ZMod.val_natCast_of_lt (Fin.isLt _)]
private theorem min_of_val {t : DynkinType} {ht : t.IsSimplyLaced} {x : t.glueAlphabet ht} {k : ℕ}
    (hk : ((t.glueLabelEquiv ht).symm x).val = k) : t.glueMinimum ht x = t.glueLabelMinimum k := by
  rw [← hk, ← glueMinimum_glueLabelEquiv, Equiv.apply_symm_apply]
private theorem min_A (n : ℕ) (ht : (DynkinType.A n).IsSimplyLaced) (x) :
    (DynkinType.A n).glueMinimum ht x = (DynkinType.A n).glueLabelMinimum (eA n ht x).val :=
  min_of_val (val_symm_A n ht x)
private theorem min_E6 (ht : DynkinType.E6.IsSimplyLaced) (x) :
    DynkinType.E6.glueMinimum ht x = DynkinType.E6.glueLabelMinimum (eE6 ht x).val :=
  min_of_val (val_symm_E6 ht x)
private theorem min_E7 (ht : DynkinType.E7.IsSimplyLaced) (x) :
    DynkinType.E7.glueMinimum ht x = DynkinType.E7.glueLabelMinimum (eE7 ht x).val :=
  min_of_val (val_symm_E7 ht x)
private theorem min_D_odd (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Odd n) (x) :
    (DynkinType.D n).glueMinimum ht x = (DynkinType.D n).glueLabelMinimum (eDOdd n ht hn x).val :=
  min_of_val (val_symm_D_odd n ht hn x)
private theorem min_D_even (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n) (x) :
    (DynkinType.D n).glueMinimum ht x = dEvenMin n (eDEven n ht hn x) := by
  rw [glueMinimum_D_of_even n ht hn x (eDEven n ht hn x) rfl]; generalize eDEven n ht hn x = p
  rcases (by decide : ∀ q : ZMod 2 × ZMod 2,
    q = (0, 0) ∨ q = (1, 0) ∨ q = (0, 1) ∨ q = (1, 1)) p with rfl | rfl | rfl | rfl <;>
    simp [dEvenMin]
private theorem eDEven_swapBool (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n)
    (b : Bool) (x) : eDEven n ht hn (typeDSpinorSwapBool n ht hn b x) =
      swapPair b (eDEven n ht hn x) := by cases b; exacts [rfl, typeDSpinorSwap_ofEq n ht hn x]
private theorem val_symm_D_even_swap (n : ℕ) (ht : (DynkinType.D n).IsSimplyLaced) (hn : Even n)
    (b : Bool) (x) : (((DynkinType.D n).glueLabelEquiv ht).symm
      (typeDSpinorSwapBool n ht hn b x)).val = d2Label (swapPair b (eDEven n ht hn x)) := by
  rw [val_symm_D_even n ht hn, eDEven_swapBool]
private theorem uniq_D_const (r : RootfulNiemeierType) (m n : ℕ) (hn4 : 4 ≤ n) (heven : Even n)
    (hm : r.components.length = m) (hcomp : ∀ i, DynkinType.D n = r.componentType i)
    (hsolve : ∀ (K : AddSubgroup (GluePi (fun _ : Fin m ↦ .D n) (fun _ ↦ isSimplyLaced_D n))),
      Nat.card K = r.glueOrder →
      (∀ w ∈ K, w ≠ 0 →
        isValidGlueNorm (∑ i, dEvenMin n (eDEven n (isSimplyLaced_D n) heven (w i)))) →
      ∃ b : Fin m → Bool,
        (∀ l ∈ r.glueWords, ∃ w ∈ K, encodeGlueWord (fun _ : Fin m ↦ .D n)
          (fun _ ↦ isSimplyLaced_D n)
          (fun i ↦ typeDSpinorSwapBool n (isSimplyLaced_D n) heven (b i) (w i)) = l) ∨
        (∀ w ∈ K, (fun i ↦ typeDSpinorSwapBool n (isSimplyLaced_D n) heven (b i) (w i)) ∈
          AddSubgroup.closure {v | ∃ l ∈ r.glueWords,
            decodeGlueWord (fun _ : Fin m ↦ .D n) (fun _ ↦ isSimplyLaced_D n) l = some v})) :
    GlueUniq r :=
  nonempty_isometry_via_family r (fun _ : Fin m ↦ .D n) (fun _ ↦ isSimplyLaced_D n)
    (fun _ ↦ valid_D.mpr hn4) hm hcomp fun K hK hcard hKmin ↦
    let ⟨b, hb⟩ := hsolve K hcard fun _ hwK hw0 ↦ by
      simpa only [min_D_even n _ heven] using isValidGlueNorm_sum _ _ hK hKmin hwK hw0
    ⟨fun i ↦ typeDOuterAutBool n hn4 (isSimplyLaced_D n) (b i),
      fun i ↦ typeDSpinorSwapBool n (isSimplyLaced_D n) heven (b i),
      fun i x ↦ typeDOuterAutBool_discriminant n (valid_D.mpr hn4)
        (isSimplyLaced_D n) heven (b i) x, hb⟩
private theorem a9d6_ker_nz : ∀ (b : ZMod 10) (p : ZMod 2 × ZMod 2), isValidGlueNorm
    ((DynkinType.A 9).glueLabelMinimum (0 : ZMod 10).val +
      (DynkinType.A 9).glueLabelMinimum b.val + dEvenMin 6 p) →
    b = 5 ∧ (p = (0, 1) ∨ p = (1, 1)) := by decide +kernel
private def bSign (b : Bool) : ℤˣ := if b then 1 else -1
private theorem bSign_smul {M : Type*} [AddCommGroup M] (b : Bool) (x : M) :
    (bSign b : ℤ) • x = if b then x else -x := by cases b <;> simp [bSign]
private def nz3 (x : ZMod 3) : ℕ := if x = 0 then 0 else 1
end SmallHelpers
/-! ## Part 4: The 15 smaller rootful Niemeier types -/
section SmallCases
private theorem uniq_e8Cubed : GlueUniq e8Cubed := fun H hH _ ↦
  nonempty_isometry_gluedLattice_of_map_le e8Cubed H hH
    (fun _ ↦ Isometry.refl _) (fun _ ↦ AddEquiv.refl _)
    (fun _ x ↦ refl_discriminant_addEquiv _ _ _ x) (Equiv.refl _) (fun _ ↦ rfl) fun w _ ↦ by
      rw [Subsingleton.elim w 0]; exact e8Cubed.glueSubgroup.zero_mem
private theorem uniq_d24 : GlueUniq d24 :=
  uniq_D_const d24 1 24 (by omega) (by decide) rfl (fun i ↦ by fin_cases i; rfl)
    fun K hcard hKnorm ↦ by
  change Nat.card K = 2 at hcard
  obtain ⟨w, hwK, hw0⟩ := exists_ne_zero_of_one_lt_card (by omega : 1 < Nat.card K)
  have hv := hKnorm w hwK hw0; rw [Fin.sum_univ_one] at hv
  let e := eDEven 24 (isSimplyLaced_D 24) (by decide)
  have hp : e (w 0) = (0, 1) ∨ e (w 0) = (1, 1) := (by decide +kernel : ∀ p : ZMod 2 × ZMod 2,
    isValidGlueNorm (dEvenMin 24 p) → p = (0, 1) ∨ p = (1, 1)) _ hv
  refine ⟨fun _ ↦ decide (e (w 0) = (1, 1)), Or.inl fun l hl ↦ ?_⟩
  rcases Finset.mem_singleton.mp (show l ∈ ({[1]} : Finset (List ℕ)) from hl) with rfl
  exact ⟨w, hwK, by rw [encode_fin1, val_symm_D_even_swap 24 _ (by decide),
    swapPair_to_01 hp]; decide⟩
private theorem uniq_d16e8 : GlueUniq d16e8 := by
  let t : Fin 2 → DynkinType := fun i ↦ match i with | ⟨0, _⟩ => .D 16 | ⟨1, _⟩ => .E8
  have ht : ∀ i, (t i).IsSimplyLaced := fun i ↦ by fin_cases i <;> decide
  have hv : ∀ i, (t i).Valid := fun i ↦ by fin_cases i <;> decide
  refine nonempty_isometry_via_family d16e8 t ht hv rfl (fun i ↦ by fin_cases i <;> rfl)
    fun K hK hcard hKmin ↦ ?_
  change Nat.card K = 2 at hcard
  obtain ⟨w, hwK, hw0⟩ := exists_ne_zero_of_one_lt_card (by omega : 1 < Nat.card K)
  have hval := isValidGlueNorm_sum t ht hK hKmin hwK hw0; rw [Fin.sum_univ_two] at hval
  change isValidGlueNorm ((DynkinType.D 16).glueMinimum (ht 0) (w 0) +
    DynkinType.E8.glueMinimum (ht 1) (w 1)) at hval
  rw [min_D_even 16 (ht 0) (by decide), glueMinimum_E8, add_zero] at hval
  let e := eDEven 16 (ht 0) (by decide); let b : Bool := decide (e (w 0) = (1, 1))
  have hp : e (w 0) = (0, 1) ∨ e (w 0) = (1, 1) := (by decide +kernel : ∀ p : ZMod 2 × ZMod 2,
    isValidGlueNorm (dEvenMin 16 p) → p = (0, 1) ∨ p = (1, 1)) _ hval
  refine ⟨(fun i ↦ match i with
      | ⟨0, _⟩ => typeDOuterAutBool 16 (by omega) (ht 0) b | ⟨1, _⟩ => Isometry.refl _),
    (fun i ↦ match i with
      | ⟨0, _⟩ => typeDSpinorSwapBool 16 (ht 0) (by decide) b | ⟨1, _⟩ => AddEquiv.refl _),
    fun i x ↦ by fin_cases i <;>
      first | exact typeDOuterAutBool_discriminant 16 (hv 0) (ht 0) (by decide) b x
            | exact refl_discriminant_addEquiv _ _ _ x, Or.inl fun l hl ↦ ?_⟩
  rcases Finset.mem_singleton.mp (show l ∈ ({[1, 0]} : Finset (List ℕ)) from hl) with rfl
  refine ⟨w, hwK, ?_⟩; rw [encode_fin2]
  change [(((DynkinType.D 16).glueLabelEquiv (ht 0)).symm _).val,
    (((t 1).glueLabelEquiv (ht 1)).symm (w 1)).val] = [1, 0]
  rw [val_symm_D_even_swap 16 (ht 0) (by decide), swapPair_to_01 hp,
    Subsingleton.elim (((t 1).glueLabelEquiv (ht 1)).symm (w 1)) ⟨0, by decide⟩]; decide
private theorem uniq_a24 : GlueUniq a24 :=
  uniq_signs a24 (fun _ : Fin 1 ↦ .A 24) (fun _ ↦ isSimplyLaced_A 24)
    (fun _ ↦ valid_A.mpr (by omega)) rfl (fun i ↦ by fin_cases i; rfl) fun K hcard _ ↦ by
  change Nat.card K = 5 at hcard; let e := eA 24 (isSimplyLaced_A 24)
  obtain ⟨w, hwK, hw0⟩ := exists_ne_zero_of_one_lt_card (by omega : 1 < Nat.card K)
  have h5 : (5 : ℕ) • e (w 0) = 0 := congrFun (hcard ▸ card_nsmul_eq_zero_of_mem hwK) 0
  have hne : e (w 0) ≠ 0 := fun h ↦ hw0 (funext fun i ↦ by fin_cases i; exact e.injective h)
  obtain ⟨k, hk⟩ := (by decide : ∀ x : ZMod 25, (5 : ℕ) • x = 0 → x ≠ 0 →
    ∃ k : Fin 5, (k : ℕ) • x = 5) _ h5 hne
  refine ⟨fun _ ↦ 1, fun l hl ↦ ?_⟩
  rcases Finset.mem_singleton.mp (show l ∈ ({[5]} : Finset (List ℕ)) from hl) with rfl
  refine ⟨(k : ℕ) • w, K.nsmul_mem hwK k, ?_⟩
  rw [encode_fin1, val_symm_A, one_smul]; change [((k : ℕ) • e (w 0)).val] = [5]; rw [hk]; rfl
private theorem uniq_d12Squared : GlueUniq d12Squared :=
  uniq_D_const d12Squared 2 12 (by omega) (by decide) rfl (fun i ↦ by fin_cases i <;> rfl)
    fun K hcard hKnorm ↦ by
  change Nat.card K = 4 at hcard; let e := eDEven 12 (isSimplyLaced_D 12) (by decide)
  have hnorm : ∀ w ∈ K, w ≠ 0 → isValidGlueNorm (dEvenMin 12 (e (w 0)) + dEvenMin 12 (e (w 1))) :=
    fun w hwK hw0 ↦ by simpa only [Fin.sum_univ_two] using hKnorm w hwK hw0
  let π : GluePi (fun _ : Fin 2 ↦ .D 12) (fun _ ↦ isSimplyLaced_D 12) →+ (ZMod 2 × ZMod 2) :=
    { toFun w := ((e (w 0)).2, (e (w 1)).2)
      map_zero' := Prod.ext (show (e 0).2 = 0 by simp) (show (e 0).2 = 0 by simp)
      map_add' _ _ := Prod.ext (by simp [Pi.add_apply]) (by simp [Pi.add_apply]) }
  have hsurj := surjective_of_trivial_ker_of_card_eq (K := K) π
    (by simp [hcard, Nat.card_eq_fintype_card]) fun w hwK hπ ↦ by
      by_contra hw0; exact (by decide +kernel : ∀ p q : ZMod 2 × ZMod 2, p.2 = 0 → q.2 = 0 →
        ¬ isValidGlueNorm (dEvenMin 12 p + dEvenMin 12 q)) (e (w 0)) (e (w 1))
        (congrArg Prod.fst hπ) (congrArg Prod.snd hπ) (hnorm w hwK hw0)
  obtain ⟨u, huK, huπ⟩ := hsurj (1, 0); obtain ⟨v, hvK, hvπ⟩ := hsurj (0, 1)
  have hchk : ∀ p q : ZMod 2 × ZMod 2, p.2 = 1 → q.2 = 0 →
      isValidGlueNorm (dEvenMin 12 p + dEvenMin 12 q) → (p = (0, 1) ∨ p = (1, 1)) ∧ q = (1, 0) :=
    by decide +kernel
  have hu := hchk (e (u 0)) (e (u 1)) (congrArg Prod.fst huπ) (congrArg Prod.snd huπ)
    (hnorm u huK (ne_zero_of_apply huπ (by decide)))
  have hv := hchk (e (v 1)) (e (v 0)) (congrArg Prod.snd hvπ) (congrArg Prod.fst hvπ)
    (by rw [add_comm]; exact hnorm v hvK (ne_zero_of_apply hvπ (by decide)))
  let b0 := decide (e (u 0) = (1, 1)); let b1 := decide (e (v 1) = (1, 1))
  let b : Fin 2 → Bool := ![b0, b1]
  have henc (x : GluePi (fun _ : Fin 2 ↦ .D 12) (fun _ ↦ isSimplyLaced_D 12)) :
      encodeGlueWord (fun _ : Fin 2 ↦ .D 12) (fun _ ↦ isSimplyLaced_D 12)
        (fun i ↦ typeDSpinorSwapBool 12 _ (by decide) (b i) (x i)) =
      [d2Label (swapPair b0 (e (x 0))), d2Label (swapPair b1 (e (x 1)))] := by
    rw [encode_fin2, val_symm_D_even_swap 12 _ (by decide), val_symm_D_even_swap 12 _ (by decide)]
    rfl
  refine ⟨b, Or.inl fun l hl ↦ ?_⟩
  rw [show d12Squared.glueWords = {[1, 2], [2, 1]} by decide, Finset.mem_insert,
    Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact ⟨u, huK, by rw [henc, swapPair_to_01 hu.1, hu.2, swapPair_10]; decide⟩
  · exact ⟨v, hvK, by rw [henc, swapPair_to_01 hv.1, hv.2, swapPair_10]; decide⟩
private theorem uniq_a17e7 : GlueUniq a17e7 := by
  let t : Fin 2 → DynkinType := fun i ↦ match i with | ⟨0, _⟩ => .A 17 | ⟨1, _⟩ => .E7
  have ht : ∀ i, (t i).IsSimplyLaced := fun i ↦ by fin_cases i <;> decide
  have hv : ∀ i, (t i).Valid := fun i ↦ by fin_cases i <;> decide
  refine uniq_signs a17e7 t ht hv rfl (fun i ↦ by fin_cases i <;> rfl) fun K hcard hKnorm ↦ ?_
  change Nat.card K = 6 at hcard
  let mA := (DynkinType.A 17).glueLabelMinimum; let mE := DynkinType.E7.glueLabelMinimum
  have hnorm : ∀ w ∈ K, w ≠ 0 →
      isValidGlueNorm (mA (eA 17 (ht 0) (w 0)).val + mE (eE7 (ht 1) (w 1)).val) :=
    fun w hwK hw0 ↦ by
      have hval := hKnorm w hwK hw0; rw [Fin.sum_univ_two] at hval
      change isValidGlueNorm ((DynkinType.A 17).glueMinimum (ht 0) (w 0) +
        DynkinType.E7.glueMinimum (ht 1) (w 1)) at hval
      rwa [min_A 17 (ht 0), min_E7 (ht 1)] at hval
  let π : GluePi t ht →+ ZMod 18 :=
    { toFun w := eA 17 (ht 0) (w 0), map_zero' := rfl, map_add' _ _ := rfl }
  obtain ⟨w, hwK, hw0_eq⟩ := zmod_mem_map_of_trivial_ker (K := K) (d := 3) π hcard rfl (by omega)
    (by decide) fun w hwK hπ ↦ by
      by_contra hw0; have hn := hnorm w hwK hw0; rw [show eA 17 (ht 0) (w 0) = 0 from hπ] at hn
      exact (by decide +kernel : ∀ b : ZMod 2, ¬ isValidGlueNorm (mA (0 : ZMod 18).val + mE b.val))
        _ hn
  have hb : eE7 (ht 1) (w 1) = 1 := (by decide +kernel : ∀ b : ZMod 2,
      isValidGlueNorm (mA (3 : ZMod 18).val + mE b.val) → b = 1) _ <| by
    have hn := hnorm w hwK (ne_zero_of_apply hw0_eq (by decide))
    rwa [show eA 17 (ht 0) (w 0) = 3 from hw0_eq] at hn
  refine ⟨fun _ ↦ 1, fun l hl ↦ ?_⟩
  rcases Finset.mem_singleton.mp (show l ∈ ({[3, 1]} : Finset (List ℕ)) from hl) with rfl
  refine ⟨w, hwK, ?_⟩; rw [encode_fin2]
  change [(((DynkinType.A 17).glueLabelEquiv (ht 0)).symm ((1 : ℤˣ) • w 0)).val,
    ((DynkinType.E7.glueLabelEquiv (ht 1)).symm ((1 : ℤˣ) • w 1)).val] = [3, 1]
  rw [val_symm_A, val_symm_E7, one_smul, one_smul, show eA 17 (ht 0) (w 0) = 3 from hw0_eq, hb]; rfl
private theorem uniq_d10e7Squared : GlueUniq d10e7Squared := by
  let t : Fin 3 → DynkinType :=
    fun i ↦ match i with | ⟨0, _⟩ => .D 10 | ⟨1, _⟩ => .E7 | ⟨2, _⟩ => .E7
  have ht : ∀ i, (t i).IsSimplyLaced := fun i ↦ by fin_cases i <;> decide
  have hv : ∀ i, (t i).Valid := fun i ↦ by fin_cases i <;> decide
  refine nonempty_isometry_via_family d10e7Squared t ht hv rfl
    (fun i ↦ by fin_cases i <;> rfl) fun K hK hcard hKmin ↦ ?_
  change Nat.card K = 4 at hcard; let e0 := eDEven 10 (ht 0) (by decide)
  let m7 := DynkinType.E7.glueLabelMinimum
  let π : GluePi t ht →+ (ZMod 2 × ZMod 2) :=
    { toFun w := (eE7 (ht 1) (w 1), eE7 (ht 2) (w 2)), map_zero' := rfl, map_add' _ _ := rfl }
  have hnorm : ∀ w ∈ K, w ≠ 0 → isValidGlueNorm (dEvenMin 10 (e0 (w 0)) +
      m7 (eE7 (ht 1) (w 1)).val + m7 (eE7 (ht 2) (w 2)).val) := fun w hwK hw0 ↦ by
    have hval := isValidGlueNorm_sum t ht hK hKmin hwK hw0; rw [Fin.sum_univ_three] at hval
    change isValidGlueNorm ((DynkinType.D 10).glueMinimum (ht 0) (w 0) +
      DynkinType.E7.glueMinimum (ht 1) (w 1) + DynkinType.E7.glueMinimum (ht 2) (w 2)) at hval
    rwa [min_D_even 10 (ht 0) (by decide), min_E7 (ht 1), min_E7 (ht 2)] at hval
  have hsurj := surjective_of_trivial_ker_of_card_eq (K := K) π
    (by simp [hcard, Nat.card_eq_fintype_card]) fun w hwK hπ ↦ by
      by_contra hw0; have hn := hnorm w hwK hw0
      rw [show eE7 (ht 1) (w 1) = 0 from congrArg Prod.fst hπ,
        show eE7 (ht 2) (w 2) = 0 from congrArg Prod.snd hπ] at hn
      exact (by decide +kernel : ∀ p : ZMod 2 × ZMod 2,
        ¬ isValidGlueNorm (dEvenMin 10 p + m7 (0 : ZMod 2).val + m7 (0 : ZMod 2).val)) _ hn
  obtain ⟨u, huK, huπ⟩ := hsurj (1, 0); obtain ⟨v, hvK, hvπ⟩ := hsurj (0, 1)
  have hu1 : eE7 (ht 1) (u 1) = 1 := congrArg Prod.fst huπ
  have hu2 : eE7 (ht 2) (u 2) = 0 := congrArg Prod.snd huπ
  have hv1 : eE7 (ht 1) (v 1) = 0 := congrArg Prod.fst hvπ
  have hv2 : eE7 (ht 2) (v 2) = 1 := congrArg Prod.snd hvπ
  have hsp : ∀ p : ZMod 2 × ZMod 2,
      isValidGlueNorm (dEvenMin 10 p + m7 (1 : ZMod 2).val + m7 (0 : ZMod 2).val) →
      p = (0, 1) ∨ p = (1, 1) := by decide +kernel
  have hu0 : e0 (u 0) = (0, 1) ∨ e0 (u 0) = (1, 1) :=
    hsp _ <| by simpa only [hu1, hu2] using hnorm u huK (ne_zero_of_apply huπ (by decide))
  have hv0 : e0 (v 0) = (0, 1) ∨ e0 (v 0) = (1, 1) := hsp _ <| by
    have hn := hnorm v hvK (ne_zero_of_apply hvπ (by decide))
    rwa [hv1, hv2, add_right_comm] at hn
  have huv0 : e0 (u 0) + e0 (v 0) = (1, 0) := by
    have h1 : eE7 (ht 1) ((u + v) 1) = 1 := by rw [Pi.add_apply, map_add, hu1, hv1]; decide
    have h2 : eE7 (ht 2) ((u + v) 2) = 1 := by rw [Pi.add_apply, map_add, hu2, hv2]; decide
    have hn := hnorm (u + v) (K.add_mem huK hvK) (ne_zero_of_apply
      (show π (u + v) = (1, 1) by rw [map_add, huπ, hvπ]; decide) (by decide))
    rw [h1, h2, Pi.add_apply, map_add] at hn
    exact (by decide +kernel : ∀ p : ZMod 2 × ZMod 2,
      isValidGlueNorm (dEvenMin 10 p + m7 (1 : ZMod 2).val + m7 (1 : ZMod 2).val) → p = (1, 0)) _ hn
  let b : Bool := decide (e0 (u 0) = (1, 1))
  let g : ∀ i, (t i).glueAlphabet (ht i) ≃+ (t i).glueAlphabet (ht i) := fun i ↦ match i with
    | ⟨0, _⟩ => typeDSpinorSwapBool 10 (ht 0) (by decide) b
    | ⟨1, _⟩ => AddEquiv.refl _ | ⟨2, _⟩ => AddEquiv.refl _
  refine ⟨(fun i ↦ match i with
      | ⟨0, _⟩ => typeDOuterAutBool 10 (by omega) (ht 0) b
      | ⟨1, _⟩ => Isometry.refl _ | ⟨2, _⟩ => Isometry.refl _), g,
    fun i x ↦ by fin_cases i <;>
      first | exact typeDOuterAutBool_discriminant 10 (hv 0) (ht 0) (by decide) b x
            | exact refl_discriminant_addEquiv _ _ _ x, Or.inl fun l hl ↦ ?_⟩
  have henc (y : GluePi t ht) : encodeGlueWord t ht (fun i ↦ g i (y i)) =
      [d2Label (swapPair b (e0 (y 0))), (eE7 (ht 1) (y 1)).val, (eE7 (ht 2) (y 2)).val] := by
    rw [encode_fin3]; change [(((DynkinType.D 10).glueLabelEquiv (ht 0)).symm _).val,
      ((DynkinType.E7.glueLabelEquiv (ht 1)).symm (y 1)).val,
      ((DynkinType.E7.glueLabelEquiv (ht 2)).symm (y 2)).val] = _
    rw [val_symm_D_even_swap 10 (ht 0) (by decide), val_symm_E7, val_symm_E7]
  rw [show d10e7Squared.glueWords = {[1, 1, 0], [3, 0, 1]} by decide, Finset.mem_insert,
    Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact ⟨u, huK, by rw [henc, hu1, hu2, swapPair_to_01 hu0]; decide⟩
  · exact ⟨v, hvK, by rw [henc, hv1, hv2, swapPair_other hu0 hv0 huv0]; decide⟩
private theorem uniq_a15d9 : GlueUniq a15d9 := by
  let t : Fin 2 → DynkinType := fun i ↦ match i with | ⟨0, _⟩ => .A 15 | ⟨1, _⟩ => .D 9
  have ht : ∀ i, (t i).IsSimplyLaced := fun i ↦ by fin_cases i <;> decide
  have hv : ∀ i, (t i).Valid := fun i ↦ by fin_cases i <;> decide
  refine uniq_signs a15d9 t ht hv rfl (fun i ↦ by fin_cases i <;> rfl) fun K hcard hKnorm ↦ ?_
  change Nat.card K = 8 at hcard; let eD9 := eDOdd 9 (ht 1) (by decide)
  let mA := (DynkinType.A 15).glueLabelMinimum; let mD := (DynkinType.D 9).glueLabelMinimum
  have hnorm : ∀ w ∈ K, w ≠ 0 →
      isValidGlueNorm (mA (eA 15 (ht 0) (w 0)).val + mD (eD9 (w 1)).val) := fun w hwK hw0 ↦ by
    have hval := hKnorm w hwK hw0; rw [Fin.sum_univ_two] at hval
    change isValidGlueNorm ((DynkinType.A 15).glueMinimum (ht 0) (w 0) +
      (DynkinType.D 9).glueMinimum (ht 1) (w 1)) at hval
    rwa [min_A 15 (ht 0), min_D_odd 9 (ht 1) (by decide)] at hval
  let π : GluePi t ht →+ ZMod 16 :=
    { toFun w := eA 15 (ht 0) (w 0), map_zero' := rfl, map_add' _ _ := rfl }
  obtain ⟨w, hwK, hw0_eq⟩ := zmod_mem_map_of_trivial_ker (K := K) (d := 2) π hcard rfl (by omega)
    (by decide) fun w hwK hπ ↦ by
      by_contra hw0; have hn := hnorm w hwK hw0; rw [show eA 15 (ht 0) (w 0) = 0 from hπ] at hn
      exact (by decide +kernel : ∀ d : Fin 4, ¬ isValidGlueNorm (mA (0 : ZMod 16).val + mD d))
        ⟨(eD9 (w 1)).val, ZMod.val_lt _⟩ hn
  have hd1 : eD9 (w 1) = 1 ∨ eD9 (w 1) = -1 := (by decide +kernel : ∀ d : ZMod 4,
      isValidGlueNorm (mA (2 : ZMod 16).val + mD d.val) → d = 1 ∨ d = -1) _ <| by
    have hn := hnorm w hwK (ne_zero_of_apply hw0_eq (by decide))
    rwa [show eA 15 (ht 0) (w 0) = 2 from hw0_eq] at hn
  refine ⟨![1, if eD9 (w 1) = 1 then 1 else -1], fun l hl ↦ ?_⟩
  rcases Finset.mem_singleton.mp (show l ∈ ({[2, 1]} : Finset (List ℕ)) from hl) with rfl
  refine ⟨w, hwK, ?_⟩; rw [encode_fin2]
  change [(((DynkinType.A 15).glueLabelEquiv (ht 0)).symm ((1 : ℤˣ) • w 0)).val,
    (((DynkinType.D 9).glueLabelEquiv (ht 1)).symm
      ((if eD9 (w 1) = 1 then (1 : ℤˣ) else -1) • w 1)).val] = [2, 1]
  rw [val_symm_A, val_symm_D_odd 9 (ht 1) (by decide), one_smul,
    show eA 15 (ht 0) (w 0) = 2 from hw0_eq, map_units_smul, zmod_align_unit hd1]; rfl
private theorem uniq_d8Cubed : GlueUniq d8Cubed :=
  uniq_D_const d8Cubed 3 8 (by omega) (by decide) rfl (fun i ↦ by fin_cases i <;> rfl)
    fun K hcard hKnorm ↦ by
  change Nat.card K = 8 at hcard; let e := eDEven 8 (isSimplyLaced_D 8) (by decide)
  have hnorm : ∀ w ∈ K, w ≠ 0 →
      isValidGlueNorm (dEvenMin 8 (e (w 0)) + dEvenMin 8 (e (w 1)) + dEvenMin 8 (e (w 2))) :=
    fun w hwK hw0 ↦ by simpa only [Fin.sum_univ_three] using hKnorm w hwK hw0
  let π : GluePi (fun _ : Fin 3 ↦ .D 8) (fun _ ↦ isSimplyLaced_D 8) →+ (Fin 3 → ZMod 2) :=
    { toFun w i := (e (w i)).2, map_zero' := funext fun _ ↦ show (e 0).2 = 0 by simp,
      map_add' _ _ := funext fun _ ↦ by simp [Pi.add_apply] }
  have hsurj := surjective_of_trivial_ker_of_card_eq (K := K) π
    (by simp [hcard, Nat.card_eq_fintype_card]) fun w hwK hπ ↦ by
      by_contra hw0; exact (by decide +kernel : ∀ p q r : ZMod 2 × ZMod 2, p.2 = 0 → q.2 = 0 →
        r.2 = 0 → ¬ isValidGlueNorm (dEvenMin 8 p + dEvenMin 8 q + dEvenMin 8 r)) _ _ _
        (congrFun hπ 0) (congrFun hπ 1) (congrFun hπ 2) (hnorm w hwK hw0)
  obtain ⟨u₀, hu₀K, hu₀π⟩ := hsurj ![1, 0, 0]; obtain ⟨u₁, hu₁K, hu₁π⟩ := hsurj ![0, 1, 0]
  obtain ⟨u₂, hu₂K, hu₂π⟩ := hsurj ![0, 0, 1]
  have hforce : ∀ p q r : ZMod 2 × ZMod 2, p.2 = 1 → q.2 = 0 → r.2 = 0 →
      isValidGlueNorm (dEvenMin 8 p + dEvenMin 8 q + dEvenMin 8 r) →
      (p = (0, 1) ∨ p = (1, 1)) ∧ q = (1, 0) ∧ r = (1, 0) := by decide +kernel
  have h0 := hforce _ _ _ (congrFun hu₀π 0) (congrFun hu₀π 1) (congrFun hu₀π 2)
    (hnorm u₀ hu₀K (ne_zero_of_apply hu₀π (by decide)))
  have h1 := hforce _ _ _ (congrFun hu₁π 1) (congrFun hu₁π 0) (congrFun hu₁π 2)
    (by convert hnorm u₁ hu₁K (ne_zero_of_apply hu₁π (by decide)) using 1; ring)
  have h2 := hforce _ _ _ (congrFun hu₂π 2) (congrFun hu₂π 0) (congrFun hu₂π 1)
    (by convert hnorm u₂ hu₂K (ne_zero_of_apply hu₂π (by decide)) using 1; ring)
  let b0 := decide (e (u₀ 0) = (1, 1)); let b1 := decide (e (u₁ 1) = (1, 1))
  let b2 := decide (e (u₂ 2) = (1, 1)); let b : Fin 3 → Bool := ![b0, b1, b2]
  have henc (x : GluePi (fun _ : Fin 3 ↦ .D 8) (fun _ ↦ isSimplyLaced_D 8)) :
      encodeGlueWord (fun _ : Fin 3 ↦ .D 8) (fun _ ↦ isSimplyLaced_D 8)
        (fun i ↦ typeDSpinorSwapBool 8 _ (by decide) (b i) (x i)) =
      [d2Label (swapPair b0 (e (x 0))), d2Label (swapPair b1 (e (x 1))),
        d2Label (swapPair b2 (e (x 2)))] := by
    rw [encode_fin3, val_symm_D_even_swap 8 _ (by decide), val_symm_D_even_swap 8 _ (by decide),
      val_symm_D_even_swap 8 _ (by decide)]; rfl
  refine ⟨b, Or.inl fun l hl ↦ ?_⟩; have hs := swapPair_10
  rw [show d8Cubed.glueWords = {[1, 2, 2], [2, 1, 2], [2, 2, 1]} by decide, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨u₀, hu₀K, by rw [henc, swapPair_to_01 h0.1, h0.2.1, h0.2.2, hs, hs]; decide⟩
  · exact ⟨u₁, hu₁K, by rw [henc, swapPair_to_01 h1.1, h1.2.1, h1.2.2, hs, hs]; decide⟩
  · exact ⟨u₂, hu₂K, by rw [henc, swapPair_to_01 h2.1, h2.2.1, h2.2.2, hs, hs]; decide⟩
private theorem uniq_a12Squared : GlueUniq a12Squared :=
  uniq_signs a12Squared (fun _ : Fin 2 ↦ .A 12) (fun _ ↦ isSimplyLaced_A 12)
    (fun _ ↦ valid_A.mpr (by omega)) rfl (fun i ↦ by fin_cases i <;> rfl)
    fun K hcard hKnorm ↦ by
  change Nat.card K = 13 at hcard; let e := eA 12 (isSimplyLaced_A 12)
  let m := (DynkinType.A 12).glueLabelMinimum
  have hnorm : ∀ w ∈ K, w ≠ 0 → isValidGlueNorm (m (e (w 0)).val + m (e (w 1)).val) :=
    fun w hwK hw0 ↦ by simpa only [Fin.sum_univ_two, min_A 12] using hKnorm w hwK hw0
  let π : GluePi (fun _ : Fin 2 ↦ .A 12) (fun _ ↦ isSimplyLaced_A 12) →+ ZMod 13 :=
    { toFun w := e (w 0), map_zero' := rfl, map_add' _ _ := rfl }
  obtain ⟨w, hwK, hw0_eq⟩ := surjective_of_trivial_ker_of_card_eq (K := K) π
    (by simp [hcard, Nat.card_eq_fintype_card]) (fun w hwK hπ ↦ by
      by_contra hw0; have hn := hnorm w hwK hw0; rw [show e (w 0) = 0 from hπ] at hn
      exact (by decide +kernel : ∀ d : ZMod 13,
        ¬ isValidGlueNorm (m (0 : ZMod 13).val + m d.val)) _ hn) 1
  have hb : e (w 1) = 5 ∨ e (w 1) = -5 := (by decide +kernel : ∀ d : ZMod 13,
      isValidGlueNorm (m (1 : ZMod 13).val + m d.val) → d = 5 ∨ d = -5) _ <| by
    have hn := hnorm w hwK (ne_zero_of_apply hw0_eq (by decide))
    rwa [show e (w 0) = 1 from hw0_eq] at hn
  refine ⟨![1, if e (w 1) = 5 then 1 else -1], fun l hl ↦ ?_⟩
  rcases Finset.mem_singleton.mp (show l ∈ ({[1, 5]} : Finset (List ℕ)) from hl) with rfl
  refine ⟨w, hwK, ?_⟩; rw [encode_fin2]
  change [(((DynkinType.A 12).glueLabelEquiv _).symm ((1 : ℤˣ) • w 0)).val,
    (((DynkinType.A 12).glueLabelEquiv _).symm
      ((if e (w 1) = 5 then (1 : ℤˣ) else -1) • w 1)).val] = [1, 5]
  rw [val_symm_A, val_symm_A, one_smul, show e (w 0) = 1 from hw0_eq, map_units_smul]
  exact congrArg (fun z : ZMod 13 ↦ [(1 : ZMod 13).val, z.val]) (zmod_align_unit hb)
private theorem uniq_a11d7e6 : GlueUniq a11d7e6 := by
  let t : Fin 3 → DynkinType :=
    fun i ↦ match i with | ⟨0, _⟩ => .A 11 | ⟨1, _⟩ => .D 7 | ⟨2, _⟩ => .E6
  have ht : ∀ i, (t i).IsSimplyLaced := fun i ↦ by fin_cases i <;> decide
  have hv : ∀ i, (t i).Valid := fun i ↦ by fin_cases i <;> decide
  refine uniq_signs a11d7e6 t ht hv rfl (fun i ↦ by fin_cases i <;> rfl) fun K hcard hKnorm ↦ ?_
  change Nat.card K = 12 at hcard; let eD7 := eDOdd 7 (ht 1) (by decide)
  let mA := (DynkinType.A 11).glueLabelMinimum; let mD := (DynkinType.D 7).glueLabelMinimum
  let mE := DynkinType.E6.glueLabelMinimum
  have hnorm : ∀ w ∈ K, w ≠ 0 → isValidGlueNorm
      (mA (eA 11 (ht 0) (w 0)).val + mD (eD7 (w 1)).val + mE (eE6 (ht 2) (w 2)).val) :=
    fun w hwK hw0 ↦ by
      have hval := hKnorm w hwK hw0; rw [Fin.sum_univ_three] at hval
      change isValidGlueNorm ((DynkinType.A 11).glueMinimum (ht 0) (w 0) +
        (DynkinType.D 7).glueMinimum (ht 1) (w 1) + DynkinType.E6.glueMinimum (ht 2) (w 2)) at hval
      rwa [min_A 11 (ht 0), min_D_odd 7 (ht 1) (by decide), min_E6 (ht 2)] at hval
  let π : GluePi t ht →+ ZMod 12 :=
    { toFun w := eA 11 (ht 0) (w 0), map_zero' := rfl, map_add' _ _ := rfl }
  obtain ⟨w, hwK, hw0_eq⟩ := surjective_of_trivial_ker_of_card_eq (K := K) π
    (by simp [hcard, Nat.card_eq_fintype_card]) (fun w hwK hπ ↦ by
      by_contra hw0; have hn := hnorm w hwK hw0; rw [show eA 11 (ht 0) (w 0) = 0 from hπ] at hn
      exact (by decide +kernel : ∀ (b : ZMod 4) (c : ZMod 3),
        ¬ isValidGlueNorm (mA (0 : ZMod 12).val + mD b.val + mE c.val)) _ _ hn) 1
  have hbc : (eD7 (w 1) = 1 ∨ eD7 (w 1) = -1) ∧ (eE6 (ht 2) (w 2) = 1 ∨ eE6 (ht 2) (w 2) = -1) :=
    (by decide +kernel : ∀ (b : ZMod 4) (c : ZMod 3),
      isValidGlueNorm (mA (1 : ZMod 12).val + mD b.val + mE c.val) →
      (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1)) _ _ <| by
    have hn := hnorm w hwK (ne_zero_of_apply hw0_eq (by decide))
    rwa [show eA 11 (ht 0) (w 0) = 1 from hw0_eq] at hn
  refine ⟨![1, if eD7 (w 1) = 1 then 1 else -1, if eE6 (ht 2) (w 2) = 1 then 1 else -1],
    fun l hl ↦ ?_⟩
  rcases Finset.mem_singleton.mp (show l ∈ ({[1, 1, 1]} : Finset (List ℕ)) from hl) with rfl
  refine ⟨w, hwK, ?_⟩; rw [encode_fin3]
  change [(((DynkinType.A 11).glueLabelEquiv (ht 0)).symm ((1 : ℤˣ) • w 0)).val,
    (((DynkinType.D 7).glueLabelEquiv (ht 1)).symm
      ((if eD7 (w 1) = 1 then (1 : ℤˣ) else -1) • w 1)).val,
    ((DynkinType.E6.glueLabelEquiv (ht 2)).symm
      ((if eE6 (ht 2) (w 2) = 1 then (1 : ℤˣ) else -1) • w 2)).val] = [1, 1, 1]
  rw [val_symm_A, val_symm_D_odd 7 (ht 1) (by decide), val_symm_E6, one_smul,
    show eA 11 (ht 0) (w 0) = 1 from hw0_eq, map_units_smul, map_units_smul,
    zmod_align_unit hbc.1, zmod_align_unit hbc.2]; rfl
private theorem uniq_e6Fourth : GlueUniq e6Fourth :=
  uniq_signs e6Fourth (fun _ : Fin 4 ↦ .E6) (fun _ ↦ isSimplyLaced_E6)
    (fun _ ↦ valid_E6) rfl (fun i ↦ by fin_cases i <;> rfl) fun K hcard hKnorm ↦ by
  change Nat.card K = 9 at hcard; let e := eE6 isSimplyLaced_E6
  let m := DynkinType.E6.glueLabelMinimum
  have hnorm : ∀ w ∈ K, w ≠ 0 → isValidGlueNorm
      (m (e (w 0)).val + m (e (w 1)).val + m (e (w 2)).val + m (e (w 3)).val) := fun w hwK hw0 ↦ by
    have hv := hKnorm w hwK hw0; rwa [Fin.sum_univ_four, min_E6, min_E6, min_E6, min_E6] at hv
  let π : GluePi (fun _ : Fin 4 ↦ .E6) (fun _ ↦ isSimplyLaced_E6) →+ (ZMod 3 × ZMod 3) :=
    { toFun w := (e (w 0), e (w 1)), map_zero' := rfl, map_add' _ _ := rfl }
  have hsurj := surjective_of_trivial_ker_of_card_eq (K := K) π
    (by simp [hcard, Nat.card_eq_fintype_card]) fun w hwK hπ ↦ by
      by_contra hw0; have hn := hnorm w hwK hw0
      rw [show e (w 0) = 0 from congrArg Prod.fst hπ,
        show e (w 1) = 0 from congrArg Prod.snd hπ] at hn
      exact (by decide +kernel : ∀ c d : ZMod 3,
        ¬ isValidGlueNorm (m (0 : ZMod 3).val + m (0 : ZMod 3).val + m c.val + m d.val)) _ _ hn
  obtain ⟨u, huK, huπ⟩ := hsurj (1, 0); obtain ⟨v, hvK, hvπ⟩ := hsurj (0, 1)
  have hu0 : e (u 0) = 1 := congrArg Prod.fst huπ; have hu1 : e (u 1) = 0 := congrArg Prod.snd huπ
  have hv0 : e (v 0) = 0 := congrArg Prod.fst hvπ; have hv1 : e (v 1) = 1 := congrArg Prod.snd hvπ
  have hwt3 : ∀ a b c d : ZMod 3, isValidGlueNorm (m a.val + m b.val + m c.val + m d.val) →
      nz3 a + nz3 b + nz3 c + nz3 d = 3 := by decide +kernel
  have hw := fun w (hwK : w ∈ K) (hw0 : w ≠ 0) ↦ hwt3 _ _ _ _ (hnorm w hwK hw0)
  let b2 : Bool := decide (e (u 2) = 1); let b3 : Bool := decide (e (u 3) = 2)
  let b1 : Bool := decide ((if b2 then e (v 2) else -e (v 2)) = 1)
  have ⟨h1, h2, h3, h4⟩ := (by decide : ∀ a b c d : ZMod 3,
    nz3 1 + nz3 0 + nz3 a + nz3 b = 3 → nz3 (1 + 0) + nz3 (0 + 1) + nz3 (a + c) + nz3 (b + d) = 3 →
    nz3 (1 - 0) + nz3 (0 - 1) + nz3 (a - c) + nz3 (b - d) = 3 →
    let f2 := decide (a = 1); let f3 := decide (b = 2)
    let f1 := decide ((if f2 then c else -c) = 1)
    (if f2 then a else -a) = 1 ∧ (if f3 then b else -b) = 2 ∧
      (if f1 then (if f2 then c else -c) else -(if f2 then c else -c)) = 1 ∧
      (if f1 then (if f3 then d else -d) else -(if f3 then d else -d)) = 1)
    (e (u 2)) (e (u 3)) (e (v 2)) (e (v 3))
    (by simpa only [hu0, hu1] using hw u huK (ne_zero_of_apply huπ (by decide)))
    (by
      simpa only [Pi.add_apply, map_add, hu0, hu1, hv0, hv1] using hw (u + v) (K.add_mem huK hvK)
        (ne_zero_of_apply (show π (u + v) = (1, 1) by rw [map_add, huπ, hvπ]; decide) (by decide)))
    (by
      simpa only [Pi.sub_apply, map_sub, hu0, hu1, hv0, hv1] using hw (u - v) (K.sub_mem huK hvK)
        (ne_zero_of_apply (show π (u - v) = (1, -1) by rw [map_sub, huπ, hvπ]; decide) (by decide)))
  let s1 := bSign b1; let s2 := bSign b2; let s3 := bSign b3; let v' := (s1 : ℤ) • v
  let s : Fin 4 → ℤˣ := ![1, s1, s2, s3]
  have hu2' : (s2 : ℤ) • e (u 2) = 1 := (bSign_smul _ _).trans h1
  have hu3' : (s3 : ℤ) • e (u 3) = 2 := (bSign_smul _ _).trans h2
  have hv'e : e (v' 0) = 0 ∧ (s1 : ℤ) • e (v' 1) = 1 ∧ (s2 : ℤ) • e (v' 2) = 1 ∧
      (s3 : ℤ) • e (v' 3) = 1 :=
    ⟨by simp [v', hv0],
     by dsimp only [v']; rw [Pi.smul_apply, map_zsmul, hv1]
        rcases Int.units_eq_one_or s1 with h | h <;> simp [h],
     by dsimp only [v']; rw [Pi.smul_apply, map_zsmul, smul_comm, bSign_smul, bSign_smul]; exact h3,
     by dsimp only [v']; rw [Pi.smul_apply, map_zsmul, smul_comm, bSign_smul, bSign_smul]; exact h4⟩
  have henc (x : GluePi (fun _ : Fin 4 ↦ .E6) (fun _ ↦ isSimplyLaced_E6)) :
      encodeGlueWord (fun _ : Fin 4 ↦ .E6) (fun _ ↦ isSimplyLaced_E6) (fun i ↦ s i • x i) =
      [(e (x 0)).val, ((s1 : ℤ) • e (x 1)).val, ((s2 : ℤ) • e (x 2)).val,
        ((s3 : ℤ) • e (x 3)).val] := by
    rw [encode_fin4]; dsimp only [s, Matrix.cons_val]
    rw [val_symm_E6, val_symm_E6, val_symm_E6, val_symm_E6, one_smul, map_units_smul,
      map_units_smul, map_units_smul]
  refine ⟨s, fun l hl ↦ ?_⟩
  rw [show e6Fourth.glueWords = {[1, 0, 1, 2], [1, 1, 2, 0], [1, 2, 0, 1]} by decide,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨u, huK, by rw [henc, hu0, hu1, smul_zero, hu2', hu3']; decide⟩
  · exact ⟨u + v', K.add_mem huK (K.zsmul_mem hvK s1), by
      rw [henc]; simp only [Pi.add_apply, map_add, smul_add, smul_zero, hu0, hu1, hu2', hu3',
        hv'e.1, hv'e.2.1, hv'e.2.2.1, hv'e.2.2.2]; decide⟩
  · exact ⟨u - v', K.sub_mem huK (K.zsmul_mem hvK s1), by
      rw [henc]; simp only [Pi.sub_apply, map_sub, smul_sub, smul_zero, hu0, hu1, hu2', hu3',
        hv'e.1, hv'e.2.1, hv'e.2.2.1, hv'e.2.2.2]; decide⟩
private theorem uniq_a9SquaredD6 : GlueUniq a9SquaredD6 := by
  let t : Fin 3 → DynkinType :=
    fun i ↦ match i with | ⟨0, _⟩ => .A 9 | ⟨1, _⟩ => .A 9 | ⟨2, _⟩ => .D 6
  have ht : ∀ i, (t i).IsSimplyLaced := fun i ↦ by fin_cases i <;> decide
  have hv : ∀ i, (t i).Valid := fun i ↦ by fin_cases i <;> decide
  refine nonempty_isometry_via_family a9SquaredD6 t ht hv rfl
    (fun i ↦ by fin_cases i <;> rfl) fun K hK hcard hKmin ↦ ?_
  change Nat.card K = 20 at hcard; let e6 := eDEven 6 (ht 2) (by decide)
  let m := (DynkinType.A 9).glueLabelMinimum
  have hnorm : ∀ w ∈ K, w ≠ 0 → isValidGlueNorm
      (m (eA 9 (ht 0) (w 0)).val + m (eA 9 (ht 1) (w 1)).val + dEvenMin 6 (e6 (w 2))) :=
    fun w hwK hw0 ↦ by
      have hval := isValidGlueNorm_sum t ht hK hKmin hwK hw0; rw [Fin.sum_univ_three] at hval
      change isValidGlueNorm ((DynkinType.A 9).glueMinimum (ht 0) (w 0) +
        (DynkinType.A 9).glueMinimum (ht 1) (w 1) + (DynkinType.D 6).glueMinimum (ht 2) (w 2))
        at hval
      rwa [min_A 9 (ht 0), min_A 9 (ht 1), min_D_even 6 (ht 2) (by decide)] at hval
  let π0 : GluePi t ht →+ ZMod 10 :=
    { toFun w := eA 9 (ht 0) (w 0), map_zero' := rfl, map_add' _ _ := rfl }
  have hker_nz : ∀ w ∈ K, π0 w = 0 → w ≠ 0 →
      eA 9 (ht 1) (w 1) = 5 ∧ (e6 (w 2) = (0, 1) ∨ e6 (w 2) = (1, 1)) := fun w hwK hπ hw0 ↦ by
    have hn := hnorm w hwK hw0; rw [show eA 9 (ht 0) (w 0) = 0 from hπ] at hn
    exact a9d6_ker_nz _ _ hn
  obtain ⟨hker2, him_top⟩ := card_ker_top_of_bounds (K := K) π0 (a := 2) (by omega)
    (by simp [hcard]) <| card_le_two_of_unique_nonzero fun a ha b hb ha0 hb0 ↦ by
      by_contra hab
      have h5 := (hker_nz (a.1 - b.1) (K.sub_mem a.2 b.2)
        (by rw [map_sub, show π0 a.1 = 0 from ha, show π0 b.1 = 0 from hb, sub_self])
        (fun h ↦ hab (Subtype.ext (sub_eq_zero.mp h)))).1
      rw [Pi.sub_apply, map_sub, (hker_nz a.1 a.2 ha (fun h ↦ ha0 (Subtype.ext h))).1,
        (hker_nz b.1 b.2 hb (fun h ↦ hb0 (Subtype.ext h))).1, sub_self] at h5
      exact absurd h5 (by decide)
  obtain ⟨⟨v, hvK⟩, hvπ, hv0'⟩ :=
    exists_ne_zero_of_one_lt_card (by omega : 1 < Nat.card ((π0.comp K.subtype).ker))
  have hv0 : eA 9 (ht 0) (v 0) = 0 := hvπ
  have hv_prop := hker_nz v hvK hvπ (fun h ↦ hv0' (Subtype.ext h))
  obtain ⟨x, hxK, hx0⟩ : (1 : ZMod 10) ∈ K.map π0 := him_top.symm ▸ trivial
  let w5 := (2 : ℕ) • x; let u0 := (5 : ℕ) • x
  have hw5_0 : eA 9 (ht 0) (w5 0) = 2 := by
    dsimp [w5]; rw [map_nsmul, show eA 9 (ht 0) (x 0) = 1 from hx0]; decide
  have hw5_2 : w5 2 = 0 := e6.injective (by
    change e6 ((2 : ℕ) • x 2) = e6 0; rw [map_nsmul, map_zero]
    exact (by decide : ∀ p : ZMod 2 × ZMod 2, (2 : ℕ) • p = 0) (e6 (x 2)))
  have hw5_1 : eA 9 (ht 1) (w5 1) = 4 ∨ eA 9 (ht 1) (w5 1) = -4 := (by decide +kernel :
      ∀ b : ZMod 10, isValidGlueNorm (m (2 : ZMod 10).val + m b.val + dEvenMin 6 0) →
      b = 4 ∨ b = -4) _ <| by
    have hn := hnorm w5 (K.nsmul_mem hxK 2) (ne_zero_of_apply (φ := π0) hw5_0 (by decide))
    rwa [hw5_0, hw5_2, map_zero] at hn
  let u := if eA 9 (ht 1) (u0 1) = 0 then u0 else u0 + v
  have huK : u ∈ K := by
    dsimp [u]; split_ifs; exacts [K.nsmul_mem hxK 5, K.add_mem (K.nsmul_mem hxK 5) hvK]
  have hu0 : eA 9 (ht 0) (u 0) = 5 := by
    have h0 : eA 9 (ht 0) (u0 0) = 5 := by
      dsimp [u0]; rw [map_nsmul, show eA 9 (ht 0) (x 0) = 1 from hx0]; decide
    dsimp [u]; split_ifs; exacts [h0, by rw [Pi.add_apply, map_add, h0, hv0, add_zero]]
  have hu1 : eA 9 (ht 1) (u 1) = 0 := by
    have h1 : eA 9 (ht 1) (u0 1) = 0 ∨ eA 9 (ht 1) (u0 1) = 5 := by
      dsimp [u0]; rw [map_nsmul]
      exact (by decide : ∀ y : ZMod 10, (5 : ℕ) • y = 0 ∨ (5 : ℕ) • y = 5) _
    dsimp [u]; split_ifs with h
    exacts [h, by rw [Pi.add_apply, map_add, h1.resolve_left h, hv_prop.1]; decide]
  have hu2d : e6 (u 2) = (0, 1) ∨ e6 (u 2) = (1, 1) := (by decide +kernel :
      ∀ p : ZMod 2 × ZMod 2, isValidGlueNorm (m (5 : ZMod 10).val + m (0 : ZMod 10).val +
      dEvenMin 6 p) → p = (0, 1) ∨ p = (1, 1)) _ <| by
    have hn := hnorm u huK (ne_zero_of_apply (φ := π0) hu0 (by decide))
    rwa [hu0, hu1] at hn
  have huv2d : e6 (u 2) + e6 (v 2) = (1, 0) := by
    have h0 : eA 9 (ht 0) ((u + v) 0) = 5 := by rw [Pi.add_apply, map_add, hu0, hv0]; decide
    have h1 : eA 9 (ht 1) ((u + v) 1) = 5 := by rw [Pi.add_apply, map_add, hu1, hv_prop.1]; decide
    have hn := hnorm (u + v) (K.add_mem huK hvK) (ne_zero_of_apply (φ := π0) h0 (by decide))
    rw [h0, h1, Pi.add_apply, map_add] at hn
    exact (by decide +kernel : ∀ p : ZMod 2 × ZMod 2,
      isValidGlueNorm (m (5 : ZMod 10).val + m (5 : ZMod 10).val + dEvenMin 6 p) → p = (1, 0)) _ hn
  let s1 : ℤˣ := if eA 9 (ht 1) (w5 1) = 4 then 1 else -1
  let b2 : Bool := decide (e6 (u 2) = (1, 1))
  let g : ∀ i, (t i).glueAlphabet (ht i) ≃+ (t i).glueAlphabet (ht i) := fun i ↦ match i with
    | ⟨0, _⟩ => AddEquiv.refl _ | ⟨1, _⟩ => unitsSMulAddEquiv s1
    | ⟨2, _⟩ => typeDSpinorSwapBool 6 (ht 2) (by decide) b2
  refine ⟨(fun i ↦ match i with
      | ⟨0, _⟩ => Isometry.refl _ | ⟨1, _⟩ => Isometry.unitsSMul s1 ((DynkinType.A 9).rootLattice _)
      | ⟨2, _⟩ => typeDOuterAutBool 6 (by omega) (ht 2) b2), g,
    fun i x ↦ by
      fin_cases i <;>
        first | exact refl_discriminant_addEquiv _ _ _ x
              | exact unitsSMul_discriminant_glueAlphabet _ _ _ s1 x
              | exact typeDOuterAutBool_discriminant 6 (hv 2) (ht 2) (by decide) b2 x,
    Or.inl fun l hl ↦ ?_⟩
  have henc (y : GluePi t ht) : encodeGlueWord t ht (fun i ↦ g i (y i)) =
      [(eA 9 (ht 0) (y 0)).val, ((s1 : ℤ) • eA 9 (ht 1) (y 1)).val,
        d2Label (swapPair b2 (e6 (y 2)))] := by
    rw [encode_fin3]; change [(((DynkinType.A 9).glueLabelEquiv _).symm (y 0)).val,
      (((DynkinType.A 9).glueLabelEquiv _).symm (s1 • y 1)).val,
      (((DynkinType.D 6).glueLabelEquiv _).symm _).val] = _
    rw [val_symm_A, val_symm_A, val_symm_D_even_swap 6 (ht 2) (by decide), map_units_smul]
  rw [show a9SquaredD6.glueWords = {[2, 4, 0], [5, 0, 1], [0, 5, 3]} by decide,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨w5, K.nsmul_mem hxK 2, by rw [henc, hw5_0, zmod_align_unit hw5_1, hw5_2, map_zero,
      show (0 : ZMod 2 × ZMod 2) = (0, 0) from rfl, swapPair_00]; decide⟩
  · exact ⟨u, huK, by rw [henc, hu0, hu1, smul_zero, swapPair_to_01 hu2d]; decide⟩
  · exact ⟨v, hvK, by rw [henc, hv0, hv_prop.1, swapPair_other hu2d hv_prop.2 huv2d,
      show (s1 : ℤ) • (5 : ZMod 10) = 5 by
        rcases Int.units_eq_one_or s1 with h | h <;> rw [h] <;> decide]; decide⟩
private theorem uniq_d6Fourth : GlueUniq d6Fourth :=
  uniq_D_const d6Fourth 4 6 (by omega) (by decide) rfl (fun i ↦ by fin_cases i <;> rfl)
    fun K hcard hKnorm ↦ by
  change Nat.card K = 16 at hcard; let e := eDEven 6 (isSimplyLaced_D 6) (by decide)
  have hnorm : ∀ w ∈ K, w ≠ 0 → isValidGlueNorm (dEvenMin 6 (e (w 0)) + dEvenMin 6 (e (w 1)) +
      dEvenMin 6 (e (w 2)) + dEvenMin 6 (e (w 3))) := fun w hwK hw0 ↦ by
    simpa only [Fin.sum_univ_four] using hKnorm w hwK hw0
  let π : GluePi (fun _ : Fin 4 ↦ .D 6) (fun _ ↦ isSimplyLaced_D 6) →+ (Fin 4 → ZMod 2) :=
    { toFun w i := (e (w i)).2, map_zero' := funext fun _ ↦ show (e 0).2 = 0 by simp,
      map_add' _ _ := funext fun _ ↦ by simp [Pi.add_apply] }
  let v2 : GluePi (fun _ : Fin 4 ↦ .D 6) (fun _ ↦ isSimplyLaced_D 6) := fun _ ↦ e.symm (1, 0)
  have hv2e : ∀ i, e (v2 i) = (1, 0) := fun _ ↦ e.apply_symm_apply (1, 0)
  have hker_sub : ∀ w ∈ K, π w = 0 → w = 0 ∨ w = v2 := fun w hwK hπ ↦ by
    by_cases hw0 : w = 0; · exact Or.inl hw0
    right; have hn := hnorm w hwK hw0
    have hi : ∀ i, e (w i) = ((e (w i)).1, 0) := fun i ↦ Prod.ext rfl (congrFun hπ i)
    rw [hi 0, hi 1, hi 2, hi 3] at hn
    have h4 := (by decide +kernel : ∀ a0 a1 a2 a3 : ZMod 2,
      isValidGlueNorm (dEvenMin 6 (a0, 0) + dEvenMin 6 (a1, 0) +
        dEvenMin 6 (a2, 0) + dEvenMin 6 (a3, 0)) → a0 = 1 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 1) _ _ _ _ hn
    funext i; apply e.injective; rw [hv2e i, hi i]
    fin_cases i <;>
      exact Prod.ext (by first | exact h4.1 | exact h4.2.1 | exact h4.2.2.1 | exact h4.2.2.2) rfl
  let E4 : AddSubgroup (Fin 4 → ZMod 2) := AddMonoidHom.ker
    { toFun := fun x : Fin 4 → ZMod 2 ↦ x 0 + x 1 + x 2 + x 3
      map_zero' := by decide, map_add' := fun _ _ ↦ by simp [Pi.add_apply]; ring }
  have hE4_card : Nat.card E4 = 8 := by
    rw [Nat.card_congr (show E4 ≃ (Fin 3 → ZMod 2) from
      { toFun x := ![x.1 0, x.1 1, x.1 2]
        invFun y := ⟨![y 0, y 1, y 2, y 0 + y 1 + y 2],
          (by decide : ∀ z : ZMod 2, z + z = 0) (y 0 + y 1 + y 2)⟩
        left_inv x := Subtype.ext <| funext fun i ↦ by fin_cases i <;>
          first | rfl | exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ x.2
        right_inv y := funext fun i ↦ by fin_cases i <;> rfl }), Nat.card_eq_fintype_card]; decide
  have him_le : K.map π ≤ E4 := by
    rintro _ ⟨w, hwK, rfl⟩
    by_cases hw0 : w = 0; · rw [hw0, map_zero]; exact E4.zero_mem
    exact (by decide +kernel : ∀ p0 p1 p2 p3 : ZMod 2 × ZMod 2,
      isValidGlueNorm (dEvenMin 6 p0 + dEvenMin 6 p1 + dEvenMin 6 p2 + dEvenMin 6 p3) →
      p0.2 + p1.2 + p2.2 + p3.2 = 0) _ _ _ _ (hnorm w hwK hw0)
  have ⟨hker2, him8⟩ : Nat.card ((π.comp K.subtype).ker) = 2 ∧ Nat.card (K.map π) = 8 := by
    have := card_ker_mul_card_map K π; have := hE4_card ▸ AddSubgroup.card_le_of_le him_le
    have : Nat.card ((π.comp K.subtype).ker) ≤ 2 := card_le_two_of_unique_nonzero fun a ha b hb
      ha0 hb0 ↦ Subtype.ext <|
        ((hker_sub a.1 a.2 ha).resolve_left fun h ↦ ha0 (Subtype.ext h)).trans
          ((hker_sub b.1 b.2 hb).resolve_left fun h ↦ hb0 (Subtype.ext h)).symm
    exact ⟨by nlinarith, by nlinarith⟩
  have hv2K : v2 ∈ K := by
    obtain ⟨⟨x, hxK⟩, hxker, hx0⟩ :=
      exists_ne_zero_of_one_lt_card (by omega : 1 < Nat.card ((π.comp K.subtype).ker))
    exact ((hker_sub x hxK hxker).resolve_left (fun h ↦ hx0 (Subtype.ext h))) ▸ hxK
  have hnorm0 : ∀ (y : Fin 4 → ZMod 2), y 0 + y 1 + y 2 + y 3 = 0 → ∀ i, y i = 0 →
      ∃ x ∈ K, π x = y ∧ e (x i) = (0, 0) := fun y hy i hyi ↦ by
    obtain ⟨x, hxK, hxπ⟩ : y ∈ K.map π :=
      (AddSubgroup.eq_of_le_of_card_ge him_le (by rw [him8, hE4_card])).symm ▸ hy
    have hxi : (e (x i)).2 = 0 := by rw [← hyi, ← hxπ]; rfl
    rcases (by decide : ∀ p : ZMod 2 × ZMod 2, p.2 = 0 → p = (0, 0) ∨ p = (1, 0)) _ hxi with h0 | h1
    · exact ⟨x, hxK, hxπ, h0⟩
    · exact ⟨x + v2, K.add_mem hxK hv2K, by
        rw [map_add, show π v2 = 0 from funext fun j ↦ by change (e (v2 j)).2 = 0; rw [hv2e j],
          add_zero, hxπ], by rw [Pi.add_apply, map_add, h1, hv2e i]; decide⟩
  obtain ⟨u, huK, huπ, hu0⟩ := hnorm0 ![0, 1, 0, 1] (by decide) 0 rfl
  obtain ⟨v, hvK, hvπ, hv1⟩ := hnorm0 ![1, 0, 1, 0] (by decide) 1 rfl
  obtain ⟨w, hwK, hwπ, hw0⟩ := hnorm0 ![0, 0, 1, 1] (by decide) 0 rfl
  have hwt2 : ∀ p0 p1 p2 p3 : ZMod 2 × ZMod 2, p0 = (0, 0) → p1.2 = 0 → p2.2 = 1 → p3.2 = 1 →
      isValidGlueNorm (dEvenMin 6 p0 + dEvenMin 6 p1 + dEvenMin 6 p2 + dEvenMin 6 p3) →
      p1 = (1, 0) := by decide +kernel
  have hu2 : e (u 2) = (1, 0) := hwt2 _ _ _ _ hu0 (congrFun huπ 2) (congrFun huπ 1) (congrFun huπ 3)
    (by convert hnorm u huK (ne_zero_of_apply huπ (by decide)) using 1; ring)
  have hv3 : e (v 3) = (1, 0) := hwt2 _ _ _ _ hv1 (congrFun hvπ 3) (congrFun hvπ 0) (congrFun hvπ 2)
    (by convert hnorm v hvK (ne_zero_of_apply hvπ (by decide)) using 1; ring)
  have hw1 : e (w 1) = (1, 0) := hwt2 _ _ _ _ hw0 (congrFun hwπ 1) (congrFun hwπ 2) (congrFun hwπ 3)
    (hnorm w hwK (ne_zero_of_apply hwπ (by decide)))
  let b : Fin 4 → Bool := ![decide (e (v 0) = (1, 1)), decide (e (u 1) = (1, 1)),
    decide (e (v 2) = (0, 1)), decide (e (u 3) = (0, 1))]
  let g : GluePi (fun _ : Fin 4 ↦ .D 6) (fun _ ↦ isSimplyLaced_D 6) ≃+ _ :=
    AddEquiv.piCongrRight fun i ↦ typeDSpinorSwapBool 6 (isSimplyLaced_D 6) (by decide) (b i)
  have hge : ∀ i x, e (g x i) = swapPair (b i) (e (x i)) :=
    fun i x ↦ eDEven_swapBool 6 _ (by decide) (b i) (x i)
  have hmin_g : ∀ x ∈ K, x ≠ 0 → isValidGlueNorm (dEvenMin 6 (e (g x 0)) + dEvenMin 6 (e (g x 1)) +
      dEvenMin 6 (e (g x 2)) + dEvenMin 6 (e (g x 3))) := fun x hxK hx0 ↦ by
    simp only [hge, dEvenMin_swapPair]; exact hnorm x hxK hx0
  have hsp : ∀ p : ZMod 2 × ZMod 2, p.2 = 1 → p = (0, 1) ∨ p = (1, 1) := by decide
  have hgu : e (g u 0) = (0, 0) ∧ e (g u 1) = (0, 1) ∧ e (g u 2) = (1, 0) ∧ e (g u 3) = (1, 1) :=
    ⟨by rw [hge 0, hu0, swapPair_00], by rw [hge 1]; exact swapPair_to_01 (hsp _ (congrFun huπ 1)),
     by rw [hge 2, hu2, swapPair_10], by rw [hge 3]; exact swapPair_to_11 (hsp _ (congrFun huπ 3))⟩
  have hgv : e (g v 0) = (0, 1) ∧ e (g v 1) = (0, 0) ∧ e (g v 2) = (1, 1) ∧ e (g v 3) = (1, 0) :=
    ⟨by rw [hge 0]; exact swapPair_to_01 (hsp _ (congrFun hvπ 0)), by rw [hge 1, hv1, swapPair_00],
     by rw [hge 2]; exact swapPair_to_11 (hsp _ (congrFun hvπ 2)), by rw [hge 3, hv3, swapPair_10]⟩
  have hgw : e (g w 0) = (0, 0) ∧ e (g w 1) = (1, 0) ∧ e (g w 2) = (1, 1) ∧ e (g w 3) = (0, 1) := by
    have h0 : e (g w 0) = (0, 0) := by rw [hge 0, hw0, swapPair_00]
    have h1 : e (g w 1) = (1, 0) := by rw [hge 1, hw1, swapPair_10]
    have hs : ∀ i : Fin 4, (e (w i)).2 = 1 → (e (g w i)).2 = 1 := fun i hi ↦ by
      rw [hge i]; cases b i <;> simp [swapPair, hi]
    have h2 : e (g w 2) = (1, 1) := by
      have hn := hmin_g (v + w) (K.add_mem hvK hwK) (ne_zero_of_apply
        (show π (v + w) = ![1, 0, 0, 1] by rw [map_add, hvπ, hwπ]; decide) (by decide))
      simp only [map_add, Pi.add_apply, hgv.1, hgv.2.1, hgv.2.2.1, hgv.2.2.2, h0, h1] at hn
      exact (by decide +kernel : ∀ p q : ZMod 2 × ZMod 2, p.2 = 1 → q.2 = 1 →
        isValidGlueNorm (dEvenMin 6 ((0, 1) + (0, 0)) + dEvenMin 6 ((0, 0) + (1, 0)) +
          dEvenMin 6 ((1, 1) + p) + dEvenMin 6 ((1, 0) + q)) → p = (1, 1)) _ _
        (hs 2 (congrFun hwπ 2)) (hs 3 (congrFun hwπ 3)) hn
    refine ⟨h0, h1, h2, ?_⟩
    have hn := hmin_g (u + w) (K.add_mem huK hwK) (ne_zero_of_apply
      (show π (u + w) = ![0, 1, 1, 0] by rw [map_add, huπ, hwπ]; decide) (by decide))
    simp only [map_add, Pi.add_apply, hgu.1, hgu.2.1, hgu.2.2.1, hgu.2.2.2, h0, h1, h2] at hn
    exact (by decide +kernel : ∀ q : ZMod 2 × ZMod 2, q.2 = 1 →
      isValidGlueNorm (dEvenMin 6 ((0, 0) + (0, 0)) + dEvenMin 6 ((0, 1) + (1, 0)) +
        dEvenMin 6 ((1, 0) + (1, 1)) + dEvenMin 6 ((1, 1) + q)) → q = (0, 1)) _
      (hs 3 (congrFun hwπ 3)) hn
  let C := AddSubgroup.closure {x : GluePi (fun _ : Fin 4 ↦ .D 6) (fun _ ↦ isSimplyLaced_D 6) |
    ∃ l ∈ d6Fourth.glueWords, decodeGlueWord _ _ l = some x}
  have hmemC : ∀ x, [d2Label (e (g x 0)), d2Label (e (g x 1)), d2Label (e (g x 2)),
      d2Label (e (g x 3))] ∈ d6Fourth.glueWords → g x ∈ C := fun x hx ↦
    mem_closure_of_encode (r := d6Fourth) _ _ (by
      rw [encode_fin4, val_symm_D_even 6 _ (by decide), val_symm_D_even 6 _ (by decide),
        val_symm_D_even 6 _ (by decide), val_symm_D_even 6 _ (by decide)]; exact hx)
  have hguC : g u ∈ C := hmemC u (by rw [hgu.1, hgu.2.1, hgu.2.2.1, hgu.2.2.2]; decide)
  have hgvC : g v ∈ C := hmemC v (by rw [hgv.1, hgv.2.1, hgv.2.2.1, hgv.2.2.2]; decide)
  have hgwC : g w ∈ C := hmemC w (by rw [hgw.1, hgw.2.1, hgw.2.2.1, hgw.2.2.2]; decide)
  have hgv2C : g v2 ∈ C := by
    have hgv2 : ∀ i, e (g v2 i) = (1, 0) := fun i ↦ by rw [hge i, hv2e i, swapPair_10]
    rw [show g v2 = g (u + v2) - g u by rw [map_add, add_sub_cancel_left]]
    exact C.sub_mem (hmemC (u + v2) (by
      simp only [map_add, Pi.add_apply, hgu.1, hgu.2.1, hgu.2.2.1, hgu.2.2.2, hgv2]; decide)) hguC
  refine ⟨b, Or.inr fun x hxK ↦ ?_⟩; change g x ∈ C
  let c0 := (e (x 0)).2; let c1 := (e (x 1)).2; let c2 := (e (x 2)).2; let c3 := (e (x 3)).2
  let y := x - (if c0 = 1 then v else 0) - (if c1 = 1 then u else 0) -
    (if c0 + c2 = 1 then w else 0)
  have hyK : y ∈ K := K.sub_mem (K.sub_mem (K.sub_mem hxK (mem_ite_zero _ hvK))
    (mem_ite_zero _ huK)) (mem_ite_zero _ hwK)
  have hyπ : π y = 0 := funext fun i ↦ by
    have hxπ : π x i = ![c0, c1, c2, c3] i := by fin_cases i <;> rfl
    simp only [y, map_sub, Pi.sub_apply, apply_ite π, map_zero, hvπ, huπ, hwπ,
      apply_ite (fun f : Fin 4 → ZMod 2 ↦ f i), Pi.zero_apply, hxπ]
    exact (by decide : ∀ a0 a1 a2 a3 : ZMod 2, a0 + a1 + a2 + a3 = 0 → ∀ j : Fin 4,
      ![a0, a1, a2, a3] j - (if a0 = 1 then (![1, 0, 1, 0] : Fin 4 → ZMod 2) j else 0) -
        (if a1 = 1 then (![0, 1, 0, 1] : Fin 4 → ZMod 2) j else 0) -
        (if a0 + a2 = 1 then (![0, 0, 1, 1] : Fin 4 → ZMod 2) j else 0) = 0)
      c0 c1 c2 c3 (him_le ⟨x, hxK, rfl⟩) i
  have hgi : ∀ (p : Prop) [Decidable p] {z}, g z ∈ C → g (if p then z else 0) ∈ C :=
    fun p _ z hz ↦ by split_ifs; exacts [hz, by rw [map_zero]; exact C.zero_mem]
  rw [show x = y + (if c0 + c2 = 1 then w else 0) + (if c1 = 1 then u else 0) +
    (if c0 = 1 then v else 0) by dsimp [y]; abel, map_add, map_add, map_add]
  refine C.add_mem (C.add_mem (C.add_mem ?_ (hgi _ hgwC)) (hgi _ hguC)) (hgi _ hgvC)
  rcases hker_sub y hyK hyπ with h0 | h2
  exacts [by rw [h0, map_zero]; exact C.zero_mem, h2 ▸ hgv2C]
private theorem uniq_a8Cubed : GlueUniq a8Cubed :=
  uniq_signs a8Cubed (fun _ : Fin 3 ↦ .A 8) (fun _ ↦ isSimplyLaced_A 8)
    (fun _ ↦ valid_A.mpr (by omega)) rfl (fun i ↦ by fin_cases i <;> rfl)
    fun K hcard hKnorm ↦ by
  change Nat.card K = 27 at hcard; let e := eA 8 (isSimplyLaced_A 8)
  let m := (DynkinType.A 8).glueLabelMinimum
  have hsq : ∀ w ∈ K, (e (w 0)) ^ 2 + (e (w 1)) ^ 2 + (e (w 2)) ^ 2 = 0 := fun w hwK ↦ by
    by_cases hw0 : w = 0; · rw [hw0]; change e 0 ^ 2 + e 0 ^ 2 + e 0 ^ 2 = 0; simp
    have hv := hKnorm w hwK hw0
    rw [Fin.sum_univ_three, min_A 8, min_A 8, min_A 8, glueLabelMinimum_A, glueLabelMinimum_A,
      glueLabelMinimum_A] at hv
    have hlt : ∀ i, (e (w i)).val ≤ 9 := fun i ↦ le_of_lt (ZMod.val_lt _)
    set N : ℕ := (e (w 0)).val * (9 - (e (w 0)).val) + (e (w 1)).val * (9 - (e (w 1)).val) +
      (e (w 2)).val * (9 - (e (w 2)).val)
    set S : ℚ := ((e (w 0)).val : ℚ) * (8 + 1 - (e (w 0)).val) / (8 + 1) +
      ((e (w 1)).val : ℚ) * (8 + 1 - (e (w 1)).val) / (8 + 1) +
      ((e (w 2)).val : ℚ) * (8 + 1 - (e (w 2)).val) / (8 + 1)
    have hS_den : S.den = 1 := hv.1
    have hcast : (N : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff N 9).mpr <| Int.ofNat_dvd.mp
      ⟨S.num, by exact_mod_cast (show (9 : ℚ) * (S.num : ℚ) = (N : ℚ) by
        rw [show (S.num : ℚ) = S by rw [← Rat.num_div_den S, hS_den]; simp]
        simp only [S, N, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hlt 0), Nat.cast_sub (hlt 1),
          Nat.cast_sub (hlt 2), Nat.cast_ofNat]; ring).symm⟩
    simp only [N, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hlt 0), Nat.cast_sub (hlt 1),
      Nat.cast_sub (hlt 2), ZMod.natCast_zmod_val, show ((9 : ℕ) : ZMod 9) = 0 by decide] at hcast
    linear_combination -hcast
  let π0 : GluePi (fun _ : Fin 3 ↦ .A 8) (fun _ ↦ isSimplyLaced_A 8) →+ ZMod 9 :=
    { toFun w := e (w 0), map_zero' := rfl, map_add' _ _ := rfl }
  let π1 : GluePi (fun _ : Fin 3 ↦ .A 8) (fun _ ↦ isSimplyLaced_A 8) →+ ZMod 9 :=
    { toFun w := e (w 1), map_zero' := rfl, map_add' _ _ := rfl }
  let K0 := K ⊓ π0.ker
  have hK0_div : ∀ w ∈ K0, 3 ∣ (e (w 1)).val ∧ 3 ∣ (e (w 2)).val := fun w hw ↦ by
    have h := hsq w hw.1; rw [show e (w 0) = 0 from hw.2, zero_pow two_ne_zero, zero_add] at h
    exact (by decide : ∀ b c : ZMod 9, b ^ 2 + c ^ 2 = 0 → 3 ∣ b.val ∧ 3 ∣ c.val) _ _ h
  have hker1 : ∀ w ∈ K0, π1 w = 0 → w = 0 := fun w hw hπ1 ↦ by
    by_contra hw0; have hv := hKnorm w hw.1 hw0
    rw [Fin.sum_univ_three, min_A 8, min_A 8, min_A 8, show e (w 0) = 0 from hw.2,
      show e (w 1) = 0 from hπ1] at hv
    exact (by decide +kernel : ∀ c : Fin 9, ¬ isValidGlueNorm
      (m (0 : ZMod 9).val + m (0 : ZMod 9).val + m c)) ⟨(e (w 2)).val, ZMod.val_lt _⟩ hv
  have hK0_eq_ker : Nat.card K0 = Nat.card ((π0.comp K.subtype).ker) := Nat.card_congr
    { toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩, invFun y := ⟨y.1.1, y.1.2, y.2⟩
      left_inv _ := rfl, right_inv _ := rfl }
  obtain ⟨hker3, him_top⟩ := card_ker_top_of_bounds (K := K) π0 (a := 3) (by omega)
    (by simp [hcard]) <| hK0_eq_ker ▸ (card_map_of_trivial_ker π1 hker1).symm.le.trans <|
      (AddSubgroup.card_le_of_le (show K0.map π1 ≤ AddSubgroup.zmultiples (3 : ZMod 9) from
        fun _ ⟨w, hw, hw'⟩ ↦ hw' ▸ mem_zmultiples_of_dvd _ (hK0_div w hw).1)).trans
        (by rw [card_zmultiples_zmod 3 (3 : ZMod 9) rfl]; decide)
  obtain ⟨z, hz0, hz_ne⟩ := exists_ne_zero_of_one_lt_card (by omega : 1 < Nat.card K0)
  obtain ⟨w0, hw0K, hw0_0⟩ : (1 : ZMod 9) ∈ K.map π0 := him_top.symm ▸ trivial
  have hz12 : (e (z 1) = 3 ∨ e (z 1) = -3) ∧ (e (z 2) = 6 ∨ e (z 2) = -6) := by
    have hv := hKnorm z hz0.1 hz_ne
    rw [Fin.sum_univ_three, min_A 8, min_A 8, min_A 8, show e (z 0) = 0 from hz0.2] at hv
    exact (by decide +kernel : ∀ b c : ZMod 9, 3 ∣ b.val → 3 ∣ c.val →
      isValidGlueNorm (m (0 : ZMod 9).val + m b.val + m c.val) →
      (b = 3 ∨ b = -3) ∧ (c = 6 ∨ c = -6)) _ _ (hK0_div z hz0).1 (hK0_div z hz0).2 hv
  let s1 : ℤˣ := if e (z 1) = 3 then 1 else -1; let s2 : ℤˣ := if e (z 2) = 6 then 1 else -1
  have hz1' : (s1 : ℤ) • e (z 1) = 3 := zmod_align_unit hz12.1
  have hz2' : (s2 : ℤ) • e (z 2) = 6 := zmod_align_unit hz12.2
  have hsm : ∀ (u : ℤˣ) (x : ZMod 9), ((u : ℤ) • x) ^ 2 = x ^ 2 := fun u x ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  let b : ZMod 9 := (s1 : ℤ) • e (w0 1); let c : ZMod 9 := (s2 : ℤ) • e (w0 2)
  have h1 : (1 : ZMod 9) + b ^ 2 + c ^ 2 = 0 := by
    have h := hsq w0 hw0K; rw [show e (w0 0) = 1 from hw0_0, one_pow] at h
    simpa only [b, c, hsm] using h
  have h2 : (1 : ZMod 9) + (b + 3) ^ 2 + (c + 6) ^ 2 = 0 := by
    have h := hsq (w0 + z) (K.add_mem hw0K hz0.1)
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, map_add, map_add, map_add,
      show e (w0 0) = 1 from hw0_0, show e (z 0) = 0 from hz0.2, add_zero, one_pow,
      ← hsm s1 (e (w0 1) + e (z 1)), ← hsm s2 (e (w0 2) + e (z 2)),
      smul_add, smul_add, hz1', hz2'] at h; exact h
  obtain ⟨b0, bt, k, hk0, hk1, hk2⟩ := (by decide : ∀ b c : ZMod 9,
    1 + b ^ 2 + c ^ 2 = 0 → 1 + (b + 3) ^ 2 + (c + 6) ^ 2 = 0 →
    ∃ (b0 bt : Bool) (k : Fin 3),
      (if bt then (if b0 then (1 : ZMod 9) else -1) else -(if b0 then 1 else -1)) = 1 ∧
      (if bt then b else -b) + k.val • (3 : ZMod 9) = 1 ∧
      (if bt then c else -c) + k.val • (6 : ZMod 9) = 4) b c h1 h2
  let s : Fin 3 → ℤˣ := ![bSign b0, s1, s2]; let w' := (bSign bt : ℤ) • w0 + k.val • z
  have hw'K : w' ∈ K := K.add_mem (K.zsmul_mem hw0K _) (K.nsmul_mem hz0.1 _)
  have hw'e : (bSign b0 : ℤ) • e (w' 0) = 1 ∧ (s1 : ℤ) • e (w' 1) = 1 ∧
      (s2 : ℤ) • e (w' 2) = 4 :=
    ⟨by dsimp only [w']; rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, map_add, map_zsmul,
        map_nsmul, show e (w0 0) = 1 from hw0_0, show e (z 0) = 0 from hz0.2, smul_zero, add_zero,
        smul_comm, bSign_smul, bSign_smul]; exact hk0,
     by dsimp only [w']; rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, map_add, map_zsmul,
        map_nsmul, smul_add, smul_comm (s1 : ℤ), smul_comm (s1 : ℤ), hz1', bSign_smul]; exact hk1,
     by dsimp only [w']; rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, map_add, map_zsmul,
        map_nsmul, smul_add, smul_comm (s2 : ℤ), smul_comm (s2 : ℤ), hz2', bSign_smul]; exact hk2⟩
  have henc (x : GluePi (fun _ : Fin 3 ↦ .A 8) (fun _ ↦ isSimplyLaced_A 8)) :
      encodeGlueWord (fun _ : Fin 3 ↦ .A 8) (fun _ ↦ isSimplyLaced_A 8) (fun i ↦ s i • x i) =
      [((bSign b0 : ℤ) • e (x 0)).val, ((s1 : ℤ) • e (x 1)).val, ((s2 : ℤ) • e (x 2)).val] := by
    rw [encode_fin3]; dsimp only [s, Matrix.cons_val]
    rw [val_symm_A, val_symm_A, val_symm_A, map_units_smul, map_units_smul, map_units_smul]
  refine ⟨s, fun l hl ↦ ?_⟩
  rw [show a8Cubed.glueWords = {[1, 1, 4], [1, 4, 1], [4, 1, 1]} by decide,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨w', hw'K, by rw [henc, hw'e.1, hw'e.2.1, hw'e.2.2]; decide⟩
  · exact ⟨w' + z, K.add_mem hw'K hz0.1, by rw [henc]; simp only [Pi.add_apply, map_add, smul_add,
      hw'e.1, hw'e.2.1, hw'e.2.2, show e (z 0) = 0 from hz0.2, smul_zero, hz1', hz2']; decide⟩
  · exact ⟨(4 : ℕ) • w' - z, K.sub_mem (K.nsmul_mem hw'K 4) hz0.1, by
      rw [henc]; simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_nsmul, smul_sub,
        smul_comm _ (4 : ℕ), hw'e.1, hw'e.2.1, hw'e.2.2, show e (z 0) = 0 from hz0.2, smul_zero,
        hz1', hz2']; decide⟩
end SmallCases
/-! ## Part 5: Main theorem for the 15 smaller rootful Niemeier types -/
/-- **Uniqueness of root-free Lagrangian glue codes for the 15 smaller rootful Niemeier types**:
for each of `E₈³`, `D₂₄`, `D₁₆ E₈`, `A₂₄`, `D₁₂²`, `A₁₇ E₇`, `D₁₀ E₇²`, `A₁₅ D₉`, `D₈³`,
`A₁₂²`, `A₁₁ D₇ E₆`, `E₆⁴`, `A₉² D₆`, `D₆⁴`, and `A₈³`, every Lagrangian glue subgroup
`H ≤ r.glueModule` whose nonzero words have glue minimum at least `4` yields a glued lattice
isometric to `r.lattice`. -/
theorem nonempty_isometry_gluedLattice_of_isSmall
    (r : TauCeti.RootfulNiemeierType)
    (hr : r ∈ ([.e8Cubed, .d24, .d16e8, .a24, .d12Squared, .a17e7, .d10e7Squared,
      .a15d9, .d8Cubed, .a12Squared, .a11d7e6, .e6Fourth, .a9SquaredD6,
      .d6Fourth, .a8Cubed] : List TauCeti.RootfulNiemeierType))
    (H : AddSubgroup r.glueModule)
    (hH : r.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (r.componentType i).glueMinimum (r.isSimplyLaced_componentType i) (w i)) :
    Nonempty (TauCeti.IntegralLattice.Isometry
      (TauCeti.DynkinType.gluedLattice r.componentType r.isSimplyLaced_componentType
        r.valid_componentType H hH.isIsotropic)
      r.lattice) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
  first
  | exact uniq_e8Cubed H hH hmin | exact uniq_d24 H hH hmin | exact uniq_d16e8 H hH hmin
  | exact uniq_a24 H hH hmin | exact uniq_d12Squared H hH hmin | exact uniq_a17e7 H hH hmin
  | exact uniq_d10e7Squared H hH hmin | exact uniq_a15d9 H hH hmin | exact uniq_d8Cubed H hH hmin
  | exact uniq_a12Squared H hH hmin | exact uniq_a11d7e6 H hH hmin | exact uniq_e6Fourth H hH hmin
  | exact uniq_a9SquaredD6 H hH hmin | exact uniq_d6Fourth H hH hmin | exact uniq_a8Cubed H hH hmin
end PaperLib.NiemeierClassification
