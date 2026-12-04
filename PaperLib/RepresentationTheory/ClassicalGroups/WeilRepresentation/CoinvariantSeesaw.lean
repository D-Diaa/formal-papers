/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Tensor.External

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import PaperLib.RepresentationTheory.Rep.DirectSum
import PaperLib.RepresentationTheory.Tensor.External
import TauCeti.Data.ZMod.Two

/-!
# Kudla's Universal Coinvariant Seesaw Identity and External Tensor Branching

General algebraic theory of Kudla's seesaw correspondence on coinvariants and intertwining
spaces of linear representations over arbitrary commutative rings, developed unconditionally under
standard Lean axioms.

1. **Abstract big-theta coinvariants and dual adjunction**:
   `PaperLib.WeilRepresentation.bigThetaCoinv` on `Representation.Coinvariants (ρG.tprod π)` with
   commuting `H`-action, congruence functoriality `PaperLib.WeilRepresentation.bigThetaCoinvCongr`,
   the universal adjunction `PaperLib.WeilRepresentation.coinvariantsTprodDualEquiv`, and the
   `H`-equivariant contragredient isomorphism `PaperLib.WeilRepresentation.bigThetaCoinvDualEquiv`.
2. **Universal coinvariant and intertwining seesaw identities**:
   `PaperLib.WeilRepresentation.seesawCoinvEquiv` over arbitrary monoids and commutative rings,
   `PaperLib.WeilRepresentation.seesawDualIntertwiningEquiv` over groups, quotient and equivalence
   transfers `PaperLib.WeilRepresentation.seesawQuotientInjLeft` and
   `PaperLib.WeilRepresentation.seesawEquivTransfer`, and field dimension / multiplicity-one /
   nonvanishing corollaries.
3. **External tensor coinvariants and Kudla–Prasad branching**:
   `PaperLib.WeilRepresentation.externalProdCoinvariantsEquiv` factoring `(V ⊗ W)_{G₁ × G₂} ≃
   V_{G₁} ⊗ W_{G₂}`, `PaperLib.WeilRepresentation.bigThetaExternalProdEquiv` factoring big-theta
   lifts of external tensor products, and `PaperLib.WeilRepresentation.seesawTensorBranchingEquiv`
   identifying `Hom_H(Θ(π₁) ⊗ Θ(π₂), σ^*)` with `Hom_{G₁ × G₂}(Θ_H(σ), (π₁ ⊠ π₂)^*)`.

## Main definitions

* `PaperLib.WeilRepresentation.bigThetaCoinv`, `PaperLib.WeilRepresentation.bigThetaCoinvCongr`:
  abstract big-theta coinvariant representation $\Theta_{G,H}(\pi) = (\Omega \otimes_k U)_G$.
* `PaperLib.WeilRepresentation.coinvariantsTprodDualEquiv`,
  `PaperLib.WeilRepresentation.homDualRep`, `PaperLib.WeilRepresentation.bigThetaCoinvDualEquiv`:
  coinvariant–dual intertwiner adjunction.
* `PaperLib.WeilRepresentation.jointCoinvRep`,
  `PaperLib.WeilRepresentation.thetaIteratedLeftEquiv`,
  `PaperLib.WeilRepresentation.thetaIteratedRightEquiv`,
  `PaperLib.WeilRepresentation.seesawCoinvEquiv`,
  `PaperLib.WeilRepresentation.seesawDualIntertwiningEquiv`: Kudla's seesaw isomorphisms.
* `PaperLib.WeilRepresentation.seesawQuotientInjLeft`,
  `PaperLib.WeilRepresentation.seesawEquivTransfer`: quotient and equivalence seesaw transfers.
* `PaperLib.WeilRepresentation.externalProdCoinvariantsEquiv`,
  `PaperLib.WeilRepresentation.bigThetaExternalProdEquiv`,
  `PaperLib.WeilRepresentation.seesawTensorBranchingEquiv`: external tensor coinvariants and
  tensor-product seesaw branching.

## Main results

* `PaperLib.WeilRepresentation.seesawCoinvEquiv_apply_mk`,
  `PaperLib.WeilRepresentation.seesawDualIntertwiningEquiv_apply`: explicit generator formulas for
  Kudla's seesaw isomorphism.
* `PaperLib.WeilRepresentation.seesawQuotientInjLeft_injective`,
  `PaperLib.WeilRepresentation.seesaw_finrank_eq`, `PaperLib.WeilRepresentation.seesaw_finrank_le`,
  `PaperLib.WeilRepresentation.seesaw_multiplicity_le_one`,
  `PaperLib.WeilRepresentation.seesaw_theta_nonvanishing`: multiplicity bounds and nonvanishing
  from seesaw duality.
* `PaperLib.WeilRepresentation.externalProdCoinvariantsEquiv_apply_mk`,
  `PaperLib.WeilRepresentation.seesawTensorBranchingEquiv_apply`: tensor coinvariant factorization
  and Kudla–Prasad seesaw branching.

## References

* S. S. Kudla, *Seesaw dual reductive pairs*, Automorphic Forms of Several Variables (Katata,
  1983), Progr. Math. 46, Birkhäuser, Boston, 1984, 244–268.
* D. Prasad, *Theta correspondence for unitary groups*, Pacific J. Math. 194 (2000), 427–438.
* R. Howe, *Transcending Classical Invariant Theory*, J. Amer. Math. Soc. 2 (1989), 535–552.
-/

public section

namespace PaperLib

namespace WeilRepresentation

open PaperLib
open scoped TensorProduct

/-! ### 1. Abstract Big-Theta Coinvariants and Dual Intertwining Adjunction -/

section BigThetaCoinv

variable {k G H Ω U₁ U₂ : Type*} [CommRing k] [Monoid G] [Monoid H]
  [AddCommGroup Ω] [Module k Ω] [AddCommGroup U₁] [Module k U₁]
  [AddCommGroup U₂] [Module k U₂]

private noncomputable def bigThetaActionMap (ρG : Representation k G Ω)
    (ρH : Representation k H Ω) (hcomm : ∀ (g : G) (h : H), Commute (ρG g) (ρH h))
    (π : Representation k G U₁) (h : H) :
    (ρG.tprod π).IntertwiningMap (ρG.tprod π) where
  toLinearMap := TensorProduct.map (ρH h) LinearMap.id
  isIntertwining' g := by
    apply TensorProduct.ext'
    intro ω u
    have hc := congrArg (fun f : Module.End k Ω ↦ f ω) (hcomm g h).eq
    simp only [mul_apply_eq_comp] at hc
    simp only [Representation.tprod_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_coe, id_eq] at ⊢
    change ρH h (ρG g ω) ⊗ₜ[k] π g u = ρG g (ρH h ω) ⊗ₜ[k] π g u
    rw [← hc]

/-- The **big-theta coinvariant representation** $\Theta_{G,H}(\pi) = (\Omega \otimes_k U)_G$ as
an $H$-representation, defined for any commuting pair of monoid representations over a commutative
ring `k`. -/
noncomputable def bigThetaCoinv (ρG : Representation k G Ω) (ρH : Representation k H Ω)
    (hcomm : ∀ (g : G) (h : H), Commute (ρG g) (ρH h)) (π : Representation k G U₁) :
    Representation k H (Representation.Coinvariants (ρG.tprod π)) where
  toFun h := Representation.Coinvariants.map (ρG.tprod π) (ρG.tprod π)
    (bigThetaActionMap ρG ρH hcomm π h)
  map_one' := by
    apply Representation.Coinvariants.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
        simp only [LinearMap.comp_apply, map_add] at hx hy ⊢
        rw [hx, hy]
    | tmul ω u =>
        simp [bigThetaActionMap]
  map_mul' h₁ h₂ := by
    apply Representation.Coinvariants.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
        simp only [LinearMap.comp_apply, map_add] at hx hy ⊢
        rw [hx, hy]
    | tmul ω u =>
        simp [Representation.Coinvariants.map_mk, bigThetaActionMap]

@[simp]
theorem bigThetaCoinv_apply_mk (ρG : Representation k G Ω) (ρH : Representation k H Ω)
    (hcomm : ∀ (g : G) (h : H), Commute (ρG g) (ρH h)) (π : Representation k G U₁)
    (h : H) (ω : Ω) (u : U₁) :
    bigThetaCoinv ρG ρH hcomm π h (Representation.Coinvariants.mk (ρG.tprod π) (ω ⊗ₜ[k] u)) =
      Representation.Coinvariants.mk (ρG.tprod π) (ρH h ω ⊗ₜ[k] u) := by
  simp [bigThetaCoinv, Representation.Coinvariants.map_mk, bigThetaActionMap]

/-- Equivalent `G`-representations yield `H`-equivariant big-theta coinvariant spaces. -/
noncomputable def bigThetaCoinvCongr (ρG : Representation k G Ω) (ρH : Representation k H Ω)
    (hcomm : ∀ (g : G) (h : H), Commute (ρG g) (ρH h))
    {π₁ : Representation k G U₁} {π₂ : Representation k G U₂} (e : π₁.Equiv π₂) :
    (bigThetaCoinv ρG ρH hcomm π₁).Equiv (bigThetaCoinv ρG ρH hcomm π₂) := by
  let htprod : (ρG.tprod π₁).Equiv (ρG.tprod π₂) :=
    Representation.Equiv.mk (TensorProduct.congr (LinearEquiv.refl k Ω) e.toLinearEquiv)
      fun g ↦ TensorProduct.ext' fun ω u ↦ by
        have he := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) u
        simp only [LinearMap.comp_apply] at he
        simp [he]
  refine Representation.Equiv.mk (Representation.Coinvariants.mapEquiv htprod) fun h ↦ ?_
  apply Representation.Coinvariants.hom_ext
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [LinearMap.comp_apply, map_add] at hx hy ⊢
      rw [hx, hy]
  | tmul ω u =>
      simp [Representation.Coinvariants.mapEquiv_apply_mk, htprod]

end BigThetaCoinv

section DualAdjunction

variable {k G H Ω U V : Type*} [CommRing k] [Group G]
  [AddCommGroup Ω] [Module k Ω] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]

/-- Canonical $k$-linear adjunction isomorphism
$\mathrm{Hom}_k((V \otimes_k U)_G, k) \simeq \mathrm{Hom}_G(V, U^*)$ over any commutative ring
`k`. -/
noncomputable def coinvariantsTprodDualEquiv (ρ : Representation k G V)
    (π : Representation k G U) :
    Module.Dual k (Representation.Coinvariants (ρ.tprod π)) ≃ₗ[k] ρ.IntertwiningMap π.dual where
  toFun ℓ :=
    { toLinearMap :=
        { toFun := fun v ↦
            { toFun := fun u ↦ ℓ (Representation.Coinvariants.mk (ρ.tprod π) (v ⊗ₜ[k] u))
              map_add' := fun u₁ u₂ ↦ by simp [TensorProduct.tmul_add]
              map_smul' := fun r u ↦ by simp [TensorProduct.tmul_smul] }
          map_add' := fun v₁ v₂ ↦ by
            ext u; simp [TensorProduct.add_tmul]
          map_smul' := fun r v ↦ by
            ext u; simp [TensorProduct.smul_tmul] }
      isIntertwining' := fun g ↦ by
        ext v u
        have hmk := Representation.Coinvariants.mk_self_apply (ρ.tprod π) g
          (v ⊗ₜ[k] (π g⁻¹) u)
        simp only [Representation.tprod_apply, TensorProduct.map_tmul,
          ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          one_apply_eq_self] at hmk
        simp only [Representation.dual_apply, LinearMap.comp_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Module.Dual.transpose_apply]
        exact congrArg ℓ hmk }
  invFun Φ :=
    Representation.Coinvariants.lift (ρ.tprod π)
      (TensorProduct.lift Φ.toLinearMap) fun g ↦ by
        apply TensorProduct.ext'
        intro v u
        have hi := congrArg (fun f : Module.Dual k U ↦ f (π g u))
          (LinearMap.congr_fun (Φ.isIntertwining' g) v)
        simp only [LinearMap.comp_apply, Representation.dual_apply, Module.Dual.transpose_apply,
          ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
          Representation.IntertwiningMap.coe_toLinearMap] at hi
        simpa [Representation.tprod_apply] using hi
  map_add' _ _ := by
    apply Representation.IntertwiningMap.ext
    ext v u; simp
  map_smul' _ _ := by
    apply Representation.IntertwiningMap.ext
    ext v u; simp
  left_inv ℓ := by
    apply Representation.Coinvariants.hom_ext
    apply TensorProduct.ext'
    intro v u
    simp
  right_inv Φ := by
    apply Representation.IntertwiningMap.ext
    ext v u
    simp

@[simp]
theorem coinvariantsTprodDualEquiv_apply (ρ : Representation k G V) (π : Representation k G U)
    (ℓ : Module.Dual k (Representation.Coinvariants (ρ.tprod π))) (v : V) (u : U) :
    coinvariantsTprodDualEquiv ρ π ℓ v u =
      ℓ (Representation.Coinvariants.mk (ρ.tprod π) (v ⊗ₜ[k] u)) := by rfl

@[simp]
theorem coinvariantsTprodDualEquiv_symm_apply_mk (ρ : Representation k G V)
    (π : Representation k G U) (Φ : ρ.IntertwiningMap π.dual) (v : V) (u : U) :
    (coinvariantsTprodDualEquiv ρ π).symm Φ
        (Representation.Coinvariants.mk (ρ.tprod π) (v ⊗ₜ[k] u)) = Φ v u := by
  simp [coinvariantsTprodDualEquiv]

/-- Left action of `H` on `Hom_G(Ω, π^*)` by precomposition `(h · Φ)(ω) = Φ(ρH h⁻¹ ω)`. -/
noncomputable def homDualRep [Group H] (ρG : Representation k G Ω) (ρH : Representation k H Ω)
    (hcomm : ∀ (g : G) (h : H), Commute (ρG g) (ρH h)) (π : Representation k G U) :
    Representation k H (ρG.IntertwiningMap π.dual) where
  toFun h :=
    { toFun := fun Φ ↦
        Φ.comp
          { toLinearMap := ρH h⁻¹
            isIntertwining' := fun g ↦ (hcomm g h⁻¹).eq.symm }
      map_add' := fun _ _ ↦ by
        apply Representation.IntertwiningMap.ext
        ext ω u; simp
      map_smul' := fun _ _ ↦ by
        apply Representation.IntertwiningMap.ext
        ext ω u; simp }
  map_one' := by
    ext Φ ω u
    simp
  map_mul' h₁ h₂ := by
    ext Φ ω u
    simp [mul_inv_rev]

@[simp]
theorem homDualRep_apply_apply [Group H] (ρG : Representation k G Ω) (ρH : Representation k H Ω)
    (hcomm : ∀ (g : G) (h : H), Commute (ρG g) (ρH h)) (π : Representation k G U)
    (h : H) (Φ : ρG.IntertwiningMap π.dual) (ω : Ω) :
    homDualRep ρG ρH hcomm π h Φ ω = Φ (ρH h⁻¹ ω) := by rfl

/-- The contragredient of `bigThetaCoinv` is `H`-equivariantly isomorphic to `Hom_G(Ω, π^*)`. -/
noncomputable def bigThetaCoinvDualEquiv [Group H] (ρG : Representation k G Ω)
    (ρH : Representation k H Ω) (hcomm : ∀ (g : G) (h : H), Commute (ρG g) (ρH h))
    (π : Representation k G U) :
    ((bigThetaCoinv ρG ρH hcomm π).dual).Equiv (homDualRep ρG ρH hcomm π) :=
  Representation.Equiv.mk (coinvariantsTprodDualEquiv ρG π) fun h ↦ by
    ext ℓ ω u
    simp [Representation.dual_apply, Module.Dual.transpose_apply]

@[simp]
theorem bigThetaCoinvDualEquiv_toLinearEquiv [Group H] (ρG : Representation k G Ω)
    (ρH : Representation k H Ω) (hcomm : ∀ (g : G) (h : H), Commute (ρG g) (ρH h))
    (π : Representation k G U) :
    (bigThetaCoinvDualEquiv ρG ρH hcomm π).toLinearEquiv = coinvariantsTprodDualEquiv ρG π := by
  rfl

end DualAdjunction

/-! ### 2. Kudla's Universal Coinvariant Seesaw and Dual Intertwining Seesaw -/

section SeesawTransfer

variable {k G₁ G₂ H₁ H₂ Ω U₁ U₂ : Type*} [CommRing k]
  [Monoid G₁] [Monoid G₂] [Monoid H₁] [Monoid H₂]
  [AddCommGroup Ω] [Module k Ω] [AddCommGroup U₁] [Module k U₁]
  [AddCommGroup U₂] [Module k U₂]

/-- Joint `(G₁ × H₂)`-representation on `(Ω ⊗_k U₁) ⊗_k U₂` underlying Kudla's seesaw. -/
noncomputable def jointCoinvRep (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcomm : ∀ (g₁ : G₁) (h₂ : H₂), Commute (ρG₂ (ιG g₁)) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂) :
    Representation k (G₁ × H₂) ((Ω ⊗[k] U₁) ⊗[k] U₂) where
  toFun p := TensorProduct.map
    (TensorProduct.map (ρG₂ (ιG p.1) ∘ₗ ρH₁ (ιH p.2)) (π₁ p.1)) (σ₂ p.2)
  map_one' := by
    apply TensorProduct.ext'
    intro x u₂
    induction x using TensorProduct.inductionOn with
    | add a b ha hb =>
        simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢
        rw [ha, hb]
    | tmul ω u₁ => simp
  map_mul' p q := by
    apply TensorProduct.ext'
    intro x u₂
    induction x using TensorProduct.inductionOn with
    | add a b ha hb =>
        simp only [TensorProduct.add_tmul, map_add, mul_apply_eq_comp] at ha hb ⊢
        rw [ha, hb]
    | tmul ω u₁ =>
        have hc := congrArg (fun f : Module.End k Ω ↦ f (ρH₁ (ιH q.2) ω))
          (hcomm q.1 p.2).eq
        simp only [mul_apply_eq_comp] at hc
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_apply_eq_comp,
          TensorProduct.map_tmul, LinearMap.comp_apply]
        congr 2
        exact congrArg (ρG₂ (ιG p.1)) hc

@[simp]
theorem jointCoinvRep_apply_tmul (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcomm : ∀ (g₁ : G₁) (h₂ : H₂), Commute (ρG₂ (ιG g₁)) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (g₁ : G₁) (h₂ : H₂) (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    jointCoinvRep ιG ιH ρG₂ ρH₁ hcomm π₁ σ₂ (g₁, h₂) ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂) =
      (ρG₂ (ιG g₁) (ρH₁ (ιH h₂) ω) ⊗ₜ[k] π₁ g₁ u₁) ⊗ₜ[k] σ₂ h₂ u₂ := by rfl

private noncomputable def thetaLeftPairMap (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcomm : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂) :
    Representation.Coinvariants (Representation.tprod (ρG₂.comp ιG) π₁) ⊗[k] U₂ →ₗ[k]
      Representation.Coinvariants
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcomm g₁ (ιH h₂)) π₁ σ₂) :=
  let J := jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcomm g₁ (ιH h₂)) π₁ σ₂
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun u₂ ↦
            Representation.Coinvariants.lift (Representation.tprod (ρG₂.comp ιG) π₁)
              (Representation.Coinvariants.mk J ∘ₗ
                (TensorProduct.mk k (Ω ⊗[k] U₁) U₂).flip u₂)
              (fun g₁ ↦ by
                apply TensorProduct.ext'
                intro ω u₁
                have hmk := Representation.Coinvariants.mk_self_apply J (g₁, 1)
                  ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)
                simpa [J] using hmk) x
          map_add' := fun u₂ v₂ ↦ by
            induction x using Representation.Coinvariants.induction_on with
            | h y =>
                induction y using TensorProduct.inductionOn with
                | add a b ha hb =>
                    simp only [map_add] at ha hb ⊢
                    rw [ha, hb]; abel
                | tmul ω u₁ => simp
          map_smul' := fun r u₂ ↦ by
            induction x using Representation.Coinvariants.induction_on with
            | h y =>
                induction y using TensorProduct.inductionOn with
                | add a b ha hb =>
                    simp only [map_add, RingHom.id_apply, smul_add] at ha hb ⊢
                    rw [ha, hb]
                | tmul ω u₁ => simp }
      map_add' := fun _ _ ↦ by ext u₂; simp
      map_smul' := fun _ _ ↦ by ext u₂; simp }

private theorem thetaLeftPairMap_tmul_mk (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcomm : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    thetaLeftPairMap ιG ιH ρG₂ ρH₁ hcomm π₁ σ₂
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂) =
      Representation.Coinvariants.mk
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcomm g₁ (ιH h₂)) π₁ σ₂)
        ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂) := by
  simp [thetaLeftPairMap]

private noncomputable def thetaLeftToFun (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcomm : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂) :
    Representation.Coinvariants
        (Representation.tprod ((bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcomm π₁).comp ιH) σ₂) →ₗ[k]
      Representation.Coinvariants
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcomm g₁ (ιH h₂)) π₁ σ₂) :=
  Representation.Coinvariants.lift _ (thetaLeftPairMap ιG ιH ρG₂ ρH₁ hcomm π₁ σ₂) fun h₂ ↦ by
    apply TensorProduct.ext'
    intro x u₂
    induction x using Representation.Coinvariants.induction_on with
    | h y =>
        induction y using TensorProduct.inductionOn with
        | add a b ha hb =>
            simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
              map_add, TensorProduct.add_tmul] at ha hb ⊢
            rw [ha, hb]
        | tmul ω u₁ =>
            have hmk := Representation.Coinvariants.mk_self_apply
              (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcomm g₁ (ιH h₂)) π₁ σ₂) (1, h₂)
              ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)
            simpa [thetaLeftPairMap_tmul_mk] using hmk

private theorem thetaLeftToFun_mk (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcomm : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    thetaLeftToFun ιG ιH ρG₂ ρH₁ hcomm π₁ σ₂
        (Representation.Coinvariants.mk _
          (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)) =
      Representation.Coinvariants.mk
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcomm g₁ (ιH h₂)) π₁ σ₂)
        ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂) := by
  rw [thetaLeftToFun, Representation.Coinvariants.lift_mk, thetaLeftPairMap_tmul_mk]

private noncomputable def thetaLeftInvFun (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcomm : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂) :
    Representation.Coinvariants
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcomm g₁ (ιH h₂)) π₁ σ₂) →ₗ[k]
      Representation.Coinvariants
        (Representation.tprod ((bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcomm π₁).comp ιH) σ₂) :=
  Representation.Coinvariants.lift _
    (Representation.Coinvariants.mk _ ∘ₗ
      TensorProduct.map
        (Representation.Coinvariants.mk (Representation.tprod (ρG₂.comp ιG) π₁)) LinearMap.id)
    fun p ↦ by
      apply TensorProduct.ext'
      intro y u₂
      induction y using TensorProduct.inductionOn with
      | add a b ha hb =>
          simp only [LinearMap.comp_apply, map_add, TensorProduct.add_tmul] at ha hb ⊢
          rw [ha, hb]
      | tmul ω u₁ =>
          have hc := congrArg (fun f : Module.End k Ω ↦ f ω) (hcomm p.1 (ιH p.2)).eq
          simp only [mul_apply_eq_comp] at hc
          have hinner := Representation.Coinvariants.mk_self_apply
            (Representation.tprod (ρG₂.comp ιG) π₁) p.1 (ω ⊗ₜ[k] u₁)
          have houter := Representation.Coinvariants.mk_self_apply
            (Representation.tprod ((bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcomm π₁).comp ιH) σ₂) p.2
            (Representation.Coinvariants.mk
              (Representation.tprod (ρG₂.comp ιG) π₁) (ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)
          simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Representation.tprod_apply,
            TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
            jointCoinvRep] at hinner houter ⊢
          change Representation.Coinvariants.mk _
              (Representation.Coinvariants.mk (Representation.tprod (ρG₂.comp ιG) π₁)
                (ρG₂ (ιG p.1) (ρH₁ (ιH p.2) ω) ⊗ₜ[k] π₁ p.1 u₁) ⊗ₜ[k] σ₂ p.2 u₂) =
            Representation.Coinvariants.mk _
              (Representation.Coinvariants.mk (Representation.tprod (ρG₂.comp ιG) π₁)
                (ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)
          rw [hc]
          have hsub : Representation.Coinvariants.mk (Representation.tprod (ρG₂.comp ιG) π₁)
              (ρH₁ (ιH p.2) (ρG₂ (ιG p.1) ω) ⊗ₜ[k] π₁ p.1 u₁) =
              bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcomm π₁ (ιH p.2)
                (Representation.Coinvariants.mk (Representation.tprod (ρG₂.comp ιG) π₁)
                  (ρG₂ (ιG p.1) ω ⊗ₜ[k] π₁ p.1 u₁)) :=
            (bigThetaCoinv_apply_mk _ _ _ _ _ _ _).symm
          rw [hsub, hinner]
          exact houter

private theorem thetaLeftInvFun_mk (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcomm : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    thetaLeftInvFun ιG ιH ρG₂ ρH₁ hcomm π₁ σ₂
        (Representation.Coinvariants.mk
          (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcomm g₁ (ιH h₂)) π₁ σ₂)
          ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)) =
      Representation.Coinvariants.mk _
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂) := by
  rw [thetaLeftInvFun, Representation.Coinvariants.lift_mk]
  rfl

/-- Canonical identification of the iterated coinvariants `(Θ_{G₁}(π₁) ⊗ σ₂)_{H₂}` with the
joint `(G₁ × H₂)`-coinvariants of `(Ω ⊗ U₁) ⊗ U₂`. -/
noncomputable def thetaIteratedLeftEquiv (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcomm : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂) :
    Representation.Coinvariants
        (Representation.tprod
          ((bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcomm π₁).comp ιH) σ₂) ≃ₗ[k]
      Representation.Coinvariants
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcomm g₁ (ιH h₂)) π₁ σ₂) := by
  refine LinearEquiv.ofLinearMap
    (thetaLeftToFun ιG ιH ρG₂ ρH₁ hcomm π₁ σ₂)
    (thetaLeftInvFun ιG ιH ρG₂ ρH₁ hcomm π₁ σ₂) ?_ ?_
  · apply Representation.Coinvariants.hom_ext
    apply TensorProduct.ext'
    intro y u₂
    induction y using TensorProduct.inductionOn with
    | add a b ha hb =>
        simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at ha hb ⊢
        rw [ha, hb]
    | tmul ω u₁ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply,
          thetaLeftInvFun_mk, thetaLeftToFun_mk]
  · apply Representation.Coinvariants.hom_ext
    apply TensorProduct.ext'
    intro x u₂
    induction x using Representation.Coinvariants.induction_on with
    | h y =>
        induction y using TensorProduct.inductionOn with
        | add a b ha hb =>
            simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at ha hb ⊢
            rw [ha, hb]
        | tmul ω u₁ =>
            simp only [LinearMap.comp_apply, LinearMap.id_apply,
              thetaLeftToFun_mk, thetaLeftInvFun_mk]

@[simp]
theorem thetaIteratedLeftEquiv_apply_mk (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcomm : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    thetaIteratedLeftEquiv ιG ιH ρG₂ ρH₁ hcomm π₁ σ₂
      (Representation.Coinvariants.mk _
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)) =
      Representation.Coinvariants.mk
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcomm g₁ (ιH h₂)) π₁ σ₂)
        ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂) := by
  rw [thetaIteratedLeftEquiv, LinearEquiv.coe_ofLinearMap, thetaLeftToFun_mk]

@[simp]
theorem thetaIteratedLeftEquiv_symm_apply_mk (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcomm : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    (thetaIteratedLeftEquiv ιG ιH ρG₂ ρH₁ hcomm π₁ σ₂).symm
      (Representation.Coinvariants.mk
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcomm g₁ (ιH h₂)) π₁ σ₂)
        ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)) =
      Representation.Coinvariants.mk _
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂) :=
  (LinearEquiv.symm_apply_eq _).mpr
    (thetaIteratedLeftEquiv_apply_mk ιG ιH ρG₂ ρH₁ hcomm π₁ σ₂ ω u₁ u₂).symm

private noncomputable def jointCoinvSwapEquiv (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂) :
    Representation.Coinvariants
        (jointCoinvRep ιH ιG ρH₁ ρG₂ (fun h₂ g₁ ↦ (hcommR (ιG g₁) h₂).symm) σ₂ π₁) ≃ₗ[k]
      Representation.Coinvariants
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcommL g₁ (ιH h₂)) π₁ σ₂) :=
  let J₁ := jointCoinvRep ιH ιG ρH₁ ρG₂ (fun h₂ g₁ ↦ (hcommR (ιG g₁) h₂).symm) σ₂ π₁
  let J₂ := jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcommL g₁ (ιH h₂)) π₁ σ₂
  let eflip : (Ω ⊗[k] U₂) ⊗[k] U₁ ≃ₗ[k] (Ω ⊗[k] U₁) ⊗[k] U₂ :=
    (TensorProduct.assoc k Ω U₂ U₁).trans
      ((TensorProduct.congr (LinearEquiv.refl k Ω) (TensorProduct.comm k U₂ U₁)).trans
        (TensorProduct.assoc k Ω U₁ U₂).symm)
  let toFun : Representation.Coinvariants J₁ →ₗ[k] Representation.Coinvariants J₂ :=
    Representation.Coinvariants.lift J₁
      (Representation.Coinvariants.mk J₂ ∘ₗ eflip.toLinearMap) fun q ↦ by
        rcases q with ⟨h₂, g₁⟩
        apply TensorProduct.ext'
        intro y u₁
        induction y using TensorProduct.inductionOn with
        | add a b ha hb =>
            simp only [LinearMap.comp_apply, map_add, TensorProduct.add_tmul] at ha hb ⊢
            rw [ha, hb]
        | tmul ω u₂ =>
            have hc := congrArg (fun f : Module.End k Ω ↦ f ω) (hcommR (ιG g₁) h₂).eq.symm
            simp only [mul_apply_eq_comp] at hc
            have hmk := Representation.Coinvariants.mk_self_apply J₂ (g₁, h₂)
              ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eflip, LinearEquiv.trans_apply,
              TensorProduct.assoc_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
              TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, J₁, J₂,
              jointCoinvRep_apply_tmul] at hmk ⊢
            rw [hc]
            exact hmk
  let invFun : Representation.Coinvariants J₂ →ₗ[k] Representation.Coinvariants J₁ :=
    Representation.Coinvariants.lift J₂
      (Representation.Coinvariants.mk J₁ ∘ₗ eflip.symm.toLinearMap) fun p ↦ by
        rcases p with ⟨g₁, h₂⟩
        apply TensorProduct.ext'
        intro y u₂
        induction y using TensorProduct.inductionOn with
        | add a b ha hb =>
            simp only [LinearMap.comp_apply, map_add, TensorProduct.add_tmul] at ha hb ⊢
            rw [ha, hb]
        | tmul ω u₁ =>
            have hc := congrArg (fun f : Module.End k Ω ↦ f ω) (hcommL g₁ (ιH h₂)).eq
            simp only [mul_apply_eq_comp] at hc
            have hmk := Representation.Coinvariants.mk_self_apply J₁ (h₂, g₁)
              ((ω ⊗ₜ[k] u₂) ⊗ₜ[k] u₁)
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_trans_apply,
              LinearEquiv.symm_symm, TensorProduct.assoc_tmul, TensorProduct.congr_symm,
              LinearEquiv.refl_symm, LinearEquiv.refl_apply, TensorProduct.congr_tmul,
              TensorProduct.comm_symm, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
              eflip, J₁, J₂, jointCoinvRep_apply_tmul] at hmk ⊢
            rw [hc]
            exact hmk
  LinearEquiv.ofLinearMap toFun invFun
    (Representation.Coinvariants.hom_ext <| LinearMap.ext fun x ↦ by
      dsimp only [toFun, invFun, J₁, J₂]
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Representation.Coinvariants.lift_mk,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply])
    (Representation.Coinvariants.hom_ext <| LinearMap.ext fun x ↦ by
      dsimp only [toFun, invFun, J₁, J₂]
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Representation.Coinvariants.lift_mk,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])

private theorem jointCoinvSwapEquiv_apply_mk (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    jointCoinvSwapEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂
        (Representation.Coinvariants.mk _ ((ω ⊗ₜ[k] u₂) ⊗ₜ[k] u₁)) =
      Representation.Coinvariants.mk _ ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂) := by
  simp [jointCoinvSwapEquiv]

/-- Canonical identification of the dual-side iterated coinvariants `(Θ_{H₂}(σ₂) ⊗ π₁)_{G₁}` with
the same joint `(G₁ × H₂)`-coinvariants of `(Ω ⊗ U₁) ⊗ U₂`. -/
noncomputable def thetaIteratedRightEquiv (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂) :
    Representation.Coinvariants
        (Representation.tprod
          ((bigThetaCoinv (ρH₁.comp ιH) ρG₂
            (fun h g ↦ (hcommR g h).symm) σ₂).comp ιG) π₁) ≃ₗ[k]
      Representation.Coinvariants
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcommL g₁ (ιH h₂)) π₁ σ₂) :=
  (thetaIteratedLeftEquiv ιH ιG ρH₁ ρG₂ (fun h₂ g₂ ↦ (hcommR g₂ h₂).symm) σ₂ π₁).trans
    (jointCoinvSwapEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂)

@[simp]
theorem thetaIteratedRightEquiv_apply_mk (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    thetaIteratedRightEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂
      (Representation.Coinvariants.mk _
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₂) ⊗ₜ[k] u₁)) =
      Representation.Coinvariants.mk
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcommL g₁ (ιH h₂)) π₁ σ₂)
        ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂) := by
  rw [thetaIteratedRightEquiv, LinearEquiv.trans_apply, thetaIteratedLeftEquiv_apply_mk,
    jointCoinvSwapEquiv_apply_mk]

@[simp]
theorem thetaIteratedRightEquiv_symm_apply_mk (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    (thetaIteratedRightEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂).symm
      (Representation.Coinvariants.mk
        (jointCoinvRep ιG ιH ρG₂ ρH₁ (fun g₁ h₂ ↦ hcommL g₁ (ιH h₂)) π₁ σ₂)
        ((ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)) =
      Representation.Coinvariants.mk _
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₂) ⊗ₜ[k] u₁) :=
  (LinearEquiv.symm_apply_eq _).mpr
    (thetaIteratedRightEquiv_apply_mk ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂ ω u₁ u₂).symm

/-- **Kudla's Universal Coinvariant Seesaw Identity (Kudla 1984)**: for any monoid morphisms
`ιG : G₁ →* G₂`, `ιH : H₂ →* H₁` and commuting dual-pair actions `(G₁, H₁)` and `(G₂, H₂)` on
`Ω` over a commutative ring `k`, there is a canonical $k$-linear isomorphism
$(\Theta_{G_1}(\pi_1) \otimes_k \sigma_2)_{H_2} \simeq
(\Theta_{H_2}(\sigma_2) \otimes_k \pi_1)_{G_1}$. -/
noncomputable def seesawCoinvEquiv (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂) :
    Representation.Coinvariants
        (Representation.tprod ((bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcommL π₁).comp ιH) σ₂) ≃ₗ[k]
      Representation.Coinvariants
        (Representation.tprod
          ((bigThetaCoinv (ρH₁.comp ιH) ρG₂
            (fun h g ↦ (hcommR g h).symm) σ₂).comp ιG) π₁) :=
  (thetaIteratedLeftEquiv ιG ιH ρG₂ ρH₁ hcommL π₁ σ₂).trans
    (thetaIteratedRightEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂).symm

@[simp]
theorem seesawCoinvEquiv_apply_mk (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    seesawCoinvEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂
      (Representation.Coinvariants.mk _
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)) =
      Representation.Coinvariants.mk _
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₂) ⊗ₜ[k] u₁) := by
  simp [seesawCoinvEquiv]

@[simp]
theorem seesawCoinvEquiv_symm_apply_mk (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    (seesawCoinvEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂).symm
      (Representation.Coinvariants.mk _
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₂) ⊗ₜ[k] u₁)) =
      Representation.Coinvariants.mk _
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₁) ⊗ₜ[k] u₂) := by
  simp [seesawCoinvEquiv]

end SeesawTransfer

/-! ### 3. Dual Intertwining Seesaw, Quotient Transfers, and Multiplicity Bounds -/

section DualSeesawTransfer

variable {k G₁ G₂ H₁ H₂ Ω U₁ U₂ V₁ V₂ : Type*} [CommRing k]
  [Group G₁] [Group G₂] [Group H₁] [Group H₂]
  [AddCommGroup Ω] [Module k Ω] [AddCommGroup U₁] [Module k U₁]
  [AddCommGroup U₂] [Module k U₂] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂]

/-- **Kudla's Dual-Intertwining Seesaw Identity (Kudla 1984)**:
$\mathrm{Hom}_{H_2}(\Theta_{G_1}(\pi_1), \sigma_2^*) \simeq
\mathrm{Hom}_{G_1}(\Theta_{H_2}(\sigma_2), \pi_1^*)$
canonically over any commutative ring `k`. -/
noncomputable def seesawDualIntertwiningEquiv (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂) :
    Representation.IntertwiningMap
        ((bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcommL π₁).comp ιH) σ₂.dual ≃ₗ[k]
      Representation.IntertwiningMap
        ((bigThetaCoinv (ρH₁.comp ιH) ρG₂ (fun h g ↦ (hcommR g h).symm) σ₂).comp ιG)
        π₁.dual :=
  (coinvariantsTprodDualEquiv _ σ₂).symm.trans
    ((LinearEquiv.dualMap (seesawCoinvEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂).symm).trans
      (coinvariantsTprodDualEquiv _ π₁))

@[simp]
theorem seesawDualIntertwiningEquiv_apply (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (Φ : Representation.IntertwiningMap
      ((bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcommL π₁).comp ιH) σ₂.dual)
    (ω : Ω) (u₂ : U₂) (u₁ : U₁) :
    seesawDualIntertwiningEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂ Φ
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₂)) u₁ =
      Φ (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₁)) u₂ := by
  simp [seesawDualIntertwiningEquiv]

@[simp]
theorem seesawDualIntertwiningEquiv_symm_apply (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (Ψ : Representation.IntertwiningMap
      ((bigThetaCoinv (ρH₁.comp ιH) ρG₂ (fun h g ↦ (hcommR g h).symm) σ₂).comp ιG)
      π₁.dual)
    (ω : Ω) (u₁ : U₁) (u₂ : U₂) :
    (seesawDualIntertwiningEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂).symm Ψ
        (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₁)) u₂ =
      Ψ (Representation.Coinvariants.mk _ (ω ⊗ₜ[k] u₂)) u₁ := by
  simp [seesawDualIntertwiningEquiv]

private lemma flip_isIntertwining {G : Type*} [Group G]
    (ρ : Representation k G V₁) (σ : Representation k G V₂)
    (Φ : ρ.IntertwiningMap σ.dual) (g : G) :
    Φ.toLinearMap.flip ∘ₗ σ g = ρ.dual g ∘ₗ Φ.toLinearMap.flip := by
  ext v₂ v₁
  have hi := congrArg (fun l : Module.Dual k V₂ ↦ l (σ g v₂))
    (LinearMap.congr_fun (Φ.isIntertwining' g) (ρ g⁻¹ v₁))
  simp only [LinearMap.comp_apply, Representation.dual_apply, Module.Dual.transpose_apply,
    Representation.IntertwiningMap.coe_toLinearMap, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel, inv_mul_cancel, map_one] at hi
  simpa [Representation.dual_apply, Module.Dual.transpose_apply] using hi

/-- Contragredient symmetry $\mathrm{Hom}_G(\rho, \sigma^*) \simeq \mathrm{Hom}_G(\sigma, \rho^*)$
given by flipping arguments. -/
noncomputable def intertwiningMapDualSymmEquiv (ρ : Representation k G₁ V₁)
    (σ : Representation k G₁ V₂) :
    ρ.IntertwiningMap σ.dual ≃ₗ[k] σ.IntertwiningMap ρ.dual where
  toFun Φ :=
    { toLinearMap := Φ.toLinearMap.flip
      isIntertwining' := flip_isIntertwining ρ σ Φ }
  invFun Ψ :=
    { toLinearMap := Ψ.toLinearMap.flip
      isIntertwining' := flip_isIntertwining σ ρ Ψ }
  map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext _ _; rfl
  map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext _ _; rfl
  left_inv _ := by apply Representation.IntertwiningMap.ext; ext _ _; rfl
  right_inv _ := by apply Representation.IntertwiningMap.ext; ext _ _; rfl

@[simp]
theorem intertwiningMapDualSymmEquiv_apply (ρ : Representation k G₁ V₁)
    (σ : Representation k G₁ V₂) (Φ : ρ.IntertwiningMap σ.dual) (v₂ : V₂) (v₁ : V₁) :
    intertwiningMapDualSymmEquiv ρ σ Φ v₂ v₁ = Φ v₁ v₂ := by rfl

@[simp]
theorem intertwiningMapDualSymmEquiv_symm_apply (ρ : Representation k G₁ V₁)
    (σ : Representation k G₁ V₂) (Ψ : σ.IntertwiningMap ρ.dual) (v₁ : V₁) (v₂ : V₂) :
    (intertwiningMapDualSymmEquiv ρ σ).symm Ψ v₁ v₂ = Ψ v₂ v₁ := by rfl

end DualSeesawTransfer

section MonoidIntertwiningAPI

variable {k G₁ G₂ U₁ U₂ V₁ : Type*} [CommRing k] [Monoid G₁] [Monoid G₂]
  [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
  [AddCommGroup V₁] [Module k V₁]

/-- Precomposition along an intertwining map `q : ρ₁ → ρ₂` induces a linear map
`Hom(ρ₂, τ) → Hom(ρ₁, τ)`. -/
noncomputable def intertwiningMapPrecompLinear {ρ₁ : Representation k G₁ U₁}
    {ρ₂ : Representation k G₁ U₂} (τ : Representation k G₁ V₁) (q : ρ₁.IntertwiningMap ρ₂) :
    (ρ₂.IntertwiningMap τ) →ₗ[k] (ρ₁.IntertwiningMap τ) where
  toFun f := f.comp q
  map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext _; rfl
  map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext _; rfl

@[simp]
theorem intertwiningMapPrecompLinear_apply {ρ₁ : Representation k G₁ U₁}
    {ρ₂ : Representation k G₁ U₂} (τ : Representation k G₁ V₁) (q : ρ₁.IntertwiningMap ρ₂)
    (f : ρ₂.IntertwiningMap τ) (u₁ : U₁) :
    intertwiningMapPrecompLinear τ q f u₁ = f (q u₁) := by rfl

theorem intertwiningMapPrecompLinear_injective_of_surjective
    {ρ₁ : Representation k G₁ U₁} {ρ₂ : Representation k G₁ U₂} (τ : Representation k G₁ V₁)
    (q : ρ₁.IntertwiningMap ρ₂) (hq : Function.Surjective q) :
    Function.Injective (intertwiningMapPrecompLinear τ q) := by
  intro f₁ f₂ hfeq
  apply Representation.IntertwiningMap.ext
  ext u₂
  obtain ⟨u₁, rfl⟩ := hq u₂
  exact congrArg (fun g : ρ₁.IntertwiningMap τ ↦ g u₁) hfeq

/-- Pullback of an equivariant map along a monoid homomorphism `φ : G₁ →* G₂`. -/
def intertwiningMapCompHom {ρ₁ : Representation k G₂ U₁} {ρ₂ : Representation k G₂ U₂}
    (f : ρ₁.IntertwiningMap ρ₂) (φ : G₁ →* G₂) :
    Representation.IntertwiningMap (ρ₁.comp φ) (ρ₂.comp φ) where
  toLinearMap := f.toLinearMap
  isIntertwining' g := f.isIntertwining' (φ g)

@[simp]
theorem intertwiningMapCompHom_apply {ρ₁ : Representation k G₂ U₁} {ρ₂ : Representation k G₂ U₂}
    (f : ρ₁.IntertwiningMap ρ₂) (φ : G₁ →* G₂) (u₁ : U₁) :
    intertwiningMapCompHom f φ u₁ = f u₁ := by rfl

/-- Precomposition along an equivariant isomorphism `e : ρ₁.Equiv ρ₂` induces a $k$-linear
isomorphism `Hom(ρ₂, τ) ≃ Hom(ρ₁, τ)`. -/
noncomputable def intertwiningMapPrecompEquiv {ρ₁ : Representation k G₁ U₁}
    {ρ₂ : Representation k G₁ U₂} (τ : Representation k G₁ V₁) (e : ρ₁.Equiv ρ₂) :
    (ρ₂.IntertwiningMap τ) ≃ₗ[k] (ρ₁.IntertwiningMap τ) where
  toFun f := f.comp e.toIntertwiningMap
  invFun g := g.comp e.symm.toIntertwiningMap
  map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext _; rfl
  map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext _; rfl
  left_inv f := by apply Representation.IntertwiningMap.ext; ext u₂; simp
  right_inv g := by apply Representation.IntertwiningMap.ext; ext u₁; simp

@[simp]
theorem intertwiningMapPrecompEquiv_apply {ρ₁ : Representation k G₁ U₁}
    {ρ₂ : Representation k G₁ U₂} (τ : Representation k G₁ V₁) (e : ρ₁.Equiv ρ₂)
    (f : ρ₂.IntertwiningMap τ) (u₁ : U₁) :
    intertwiningMapPrecompEquiv τ e f u₁ = f (e u₁) := by rfl

@[simp]
theorem intertwiningMapPrecompEquiv_symm_apply {ρ₁ : Representation k G₁ U₁}
    {ρ₂ : Representation k G₁ U₂} (τ : Representation k G₁ V₁) (e : ρ₁.Equiv ρ₂)
    (g : ρ₁.IntertwiningMap τ) (u₂ : U₂) :
    (intertwiningMapPrecompEquiv τ e).symm g u₂ = g (e.symm u₂) := by rfl

end MonoidIntertwiningAPI

section DualSeesawTransfer2

variable {k G₁ G₂ H₁ H₂ Ω U₁ U₂ V₁ V₂ : Type*} [CommRing k]
  [Group G₁] [Group G₂] [Group H₁] [Group H₂]
  [AddCommGroup Ω] [Module k Ω] [AddCommGroup U₁] [Module k U₁]
  [AddCommGroup U₂] [Module k U₂] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂]

/-- Quotient transfer on Kudla's seesaw: any surjective $H_1$-quotient
$\Theta_1 \twoheadrightarrow \theta_1$ together with a $G_2$-equivalence $\Theta_2 \simeq \theta_2$
embeds $\mathrm{Hom}_{H_2}(\theta_1, \sigma_2^*)$ into
$\mathrm{Hom}_{G_1}(\theta_2, \pi_1^*)$. -/
noncomputable def seesawQuotientInjLeft (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    {θ₁ : Representation k H₁ V₁} {θ₂ : Representation k G₂ V₂}
    (q₁ : (bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcommL π₁).IntertwiningMap θ₁)
    (e₂ : (bigThetaCoinv (ρH₁.comp ιH) ρG₂
      (fun h g ↦ (hcommR g h).symm) σ₂).Equiv θ₂) :
    Representation.IntertwiningMap (θ₁.comp ιH) σ₂.dual →ₗ[k]
      Representation.IntertwiningMap (θ₂.comp ιG) π₁.dual :=
  (intertwiningMapPrecompLinear π₁.dual
      (intertwiningMapCompHom e₂.symm.toIntertwiningMap ιG)).comp
    ((seesawDualIntertwiningEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂).toLinearMap.comp
      (intertwiningMapPrecompLinear σ₂.dual (intertwiningMapCompHom q₁ ιH)))

theorem seesawQuotientInjLeft_injective (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    {θ₁ : Representation k H₁ V₁} {θ₂ : Representation k G₂ V₂}
    (q₁ : (bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcommL π₁).IntertwiningMap θ₁)
    (hq₁ : Function.Surjective q₁)
    (e₂ : (bigThetaCoinv (ρH₁.comp ιH) ρG₂
      (fun h g ↦ (hcommR g h).symm) σ₂).Equiv θ₂) :
    Function.Injective
      (seesawQuotientInjLeft ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂ q₁ e₂) := by
  have hinj1 : Function.Injective (intertwiningMapPrecompLinear σ₂.dual
      (intertwiningMapCompHom q₁ ιH)) :=
    intertwiningMapPrecompLinear_injective_of_surjective _ _ hq₁
  have hinj2 : Function.Injective (intertwiningMapPrecompLinear π₁.dual
      (intertwiningMapCompHom e₂.symm.toIntertwiningMap ιG)) :=
    intertwiningMapPrecompLinear_injective_of_surjective _ _ e₂.symm.toLinearEquiv.surjective
  exact hinj2.comp
    ((seesawDualIntertwiningEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂).injective.comp hinj1)

/-- Symmetric equivalence transfer along equivariant isomorphisms `e₁ : Θ₁ ≃ θ₁` and
`e₂ : Θ₂ ≃ θ₂`. -/
noncomputable def seesawEquivTransfer (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    {θ₁ : Representation k H₁ V₁} {θ₂ : Representation k G₂ V₂}
    (e₁ : (bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcommL π₁).Equiv θ₁)
    (e₂ : (bigThetaCoinv (ρH₁.comp ιH) ρG₂
      (fun h g ↦ (hcommR g h).symm) σ₂).Equiv θ₂) :
    Representation.IntertwiningMap (θ₁.comp ιH) σ₂.dual ≃ₗ[k]
      Representation.IntertwiningMap (θ₂.comp ιG) π₁.dual :=
  (intertwiningMapPrecompEquiv σ₂.dual
      (Representation.Equiv.mk e₁.toLinearEquiv
        fun h₂ ↦ e₁.toIntertwiningMap.isIntertwining' (ιH h₂))).trans
    ((seesawDualIntertwiningEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂).trans
      (intertwiningMapPrecompEquiv π₁.dual
        (Representation.Equiv.mk e₂.symm.toLinearEquiv
          fun g₁ ↦ e₂.symm.toIntertwiningMap.isIntertwining' (ιG g₁))))

/-- Nonvanishing criterion: a nonzero $H_2$-intertwining map $\Theta_{G_1}(\pi_1) \to \sigma_2^*$
guarantees a nonzero $G_1$-intertwining map $\Theta_{H_2}(\sigma_2) \to \pi_1^*$ and nontriviality
of $\Theta_{H_2}(\sigma_2)$ over any commutative ring `k`. -/
theorem seesaw_theta_nonvanishing (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    (Φ : Representation.IntertwiningMap
      ((bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcommL π₁).comp ιH) σ₂.dual)
    (hΦ : Φ ≠ 0) :
    (seesawDualIntertwiningEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂ Φ ≠ 0) ∧
      Nontrivial (Representation.Coinvariants (Representation.tprod (ρH₁.comp ιH) σ₂)) := by
  have hΨ : seesawDualIntertwiningEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂ Φ ≠ 0 := by
    intro h0
    apply hΦ
    exact (seesawDualIntertwiningEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂).injective
      (h0.trans (map_zero _).symm)
  refine ⟨hΨ, ?_⟩
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  apply hΨ
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have hsub : Subsingleton (Representation.Coinvariants (Representation.tprod (ρH₁.comp ιH) σ₂)) :=
    hnot
  have hx : x = 0 := @Subsingleton.elim _ hsub x 0
  rw [hx, map_zero]
  rfl

end DualSeesawTransfer2

section FieldSeesawCorollaries

variable {k G₁ G₂ H₁ H₂ Ω U₁ U₂ V₁ V₂ : Type*} [Field k]
  [Group G₁] [Group G₂] [Group H₁] [Group H₂]
  [AddCommGroup Ω] [Module k Ω] [AddCommGroup U₁] [Module k U₁]
  [AddCommGroup U₂] [Module k U₂] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂]

/-- Equal intertwining dimensions in Kudla's seesaw over a field `k`. -/
theorem seesaw_finrank_eq (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂) :
    Module.finrank k (Representation.IntertwiningMap
        ((bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcommL π₁).comp ιH) σ₂.dual) =
      Module.finrank k (Representation.IntertwiningMap
        ((bigThetaCoinv (ρH₁.comp ιH) ρG₂ (fun h g ↦ (hcommR g h).symm) σ₂).comp ιG)
        π₁.dual) :=
  (seesawDualIntertwiningEquiv ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂).finrank_eq

/-- Dimension inequality under surjective quotient transfer when the target Hom-space is
finite-dimensional. -/
theorem seesaw_finrank_le (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    {θ₁ : Representation k H₁ V₁} {θ₂ : Representation k G₂ V₂}
    (q₁ : (bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcommL π₁).IntertwiningMap θ₁)
    (hq₁ : Function.Surjective q₁)
    (e₂ : (bigThetaCoinv (ρH₁.comp ιH) ρG₂
      (fun h g ↦ (hcommR g h).symm) σ₂).Equiv θ₂)
    [Module.Finite k (Representation.IntertwiningMap (θ₂.comp ιG) π₁.dual)] :
    Module.finrank k (Representation.IntertwiningMap (θ₁.comp ιH) σ₂.dual) ≤
      Module.finrank k (Representation.IntertwiningMap (θ₂.comp ιG) π₁.dual) :=
  LinearMap.finrank_le_finrank_of_injective
    (seesawQuotientInjLeft_injective ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂ q₁ hq₁ e₂)

/-- Multiplicity-one transfer: if `Hom_{G₁}(θ₂, π₁^*)` has dimension at most `1`, then so does
`Hom_{H₂}(θ₁, σ₂^*)`. -/
theorem seesaw_multiplicity_le_one (ιG : G₁ →* G₂) (ιH : H₂ →* H₁)
    (ρG₂ : Representation k G₂ Ω) (ρH₁ : Representation k H₁ Ω)
    (hcommL : ∀ (g₁ : G₁) (h₁ : H₁), Commute (ρG₂ (ιG g₁)) (ρH₁ h₁))
    (hcommR : ∀ (g₂ : G₂) (h₂ : H₂), Commute (ρG₂ g₂) (ρH₁ (ιH h₂)))
    (π₁ : Representation k G₁ U₁) (σ₂ : Representation k H₂ U₂)
    {θ₁ : Representation k H₁ V₁} {θ₂ : Representation k G₂ V₂}
    (q₁ : (bigThetaCoinv (ρG₂.comp ιG) ρH₁ hcommL π₁).IntertwiningMap θ₁)
    (hq₁ : Function.Surjective q₁)
    (e₂ : (bigThetaCoinv (ρH₁.comp ιH) ρG₂
      (fun h g ↦ (hcommR g h).symm) σ₂).Equiv θ₂)
    [Module.Finite k (Representation.IntertwiningMap (θ₂.comp ιG) π₁.dual)]
    (hmul : Module.finrank k (Representation.IntertwiningMap (θ₂.comp ιG) π₁.dual) ≤ 1) :
    Module.finrank k (Representation.IntertwiningMap (θ₁.comp ιH) σ₂.dual) ≤ 1 :=
  (seesaw_finrank_le ιG ιH ρG₂ ρH₁ hcommL hcommR π₁ σ₂ q₁ hq₁ e₂).trans hmul

end FieldSeesawCorollaries

/-! ### 4. External Tensor Coinvariant Factorization and Kudla–Prasad Seesaw Branching -/

section ExternalTensorCoinvariants

variable {k G₁ G₂ H M₁ M₂ Ω₁ Ω₂ U₁ U₂ : Type*} [CommRing k]
  [Monoid G₁] [Monoid G₂] [Monoid H]
  [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
  [AddCommGroup Ω₁] [Module k Ω₁] [AddCommGroup Ω₂] [Module k Ω₂]
  [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]

private noncomputable def extCoinvBackwardMap (ρ₁ : Representation k G₁ M₁)
    (ρ₂ : Representation k G₂ M₂) :
    Representation.Coinvariants ρ₁ ⊗[k] Representation.Coinvariants ρ₂ →ₗ[k]
      Representation.Coinvariants (ρ₁.externalTensor ρ₂) :=
  TensorProduct.lift
    { toFun := fun x₁ ↦
        Representation.Coinvariants.lift ρ₂
          { toFun := fun m₂ ↦
              Representation.Coinvariants.lift ρ₁
                (Representation.Coinvariants.mk (ρ₁.externalTensor ρ₂) ∘ₗ
                  (TensorProduct.mk k M₁ M₂).flip m₂)
                (fun g₁ ↦ by
                  apply LinearMap.ext
                  intro m₁
                  have hmk := Representation.Coinvariants.mk_self_apply (ρ₁.externalTensor ρ₂)
                    (g₁, 1) (m₁ ⊗ₜ[k] m₂)
                  simpa using hmk) x₁
            map_add' := fun m₂ n₂ ↦ by
              induction x₁ using Representation.Coinvariants.induction_on with
              | h m₁ => simp
            map_smul' := fun r m₂ ↦ by
              induction x₁ using Representation.Coinvariants.induction_on with
              | h m₁ => simp }
          (fun g₂ ↦ by
            apply LinearMap.ext
            intro m₂
            induction x₁ using Representation.Coinvariants.induction_on with
            | h m₁ =>
                have hmk := Representation.Coinvariants.mk_self_apply (ρ₁.externalTensor ρ₂)
                  (1, g₂) (m₁ ⊗ₜ[k] m₂)
                simpa using hmk)
      map_add' := fun x₁ y₁ ↦ by
        apply Representation.Coinvariants.hom_ext
        apply LinearMap.ext
        intro m₂
        simp
      map_smul' := fun r x₁ ↦ by
        apply Representation.Coinvariants.hom_ext
        apply LinearMap.ext
        intro m₂
        simp }

/-- Canonical $k$-linear factorization of `(G₁ × G₂)`-coinvariants of an external tensor product:
`(M₁ ⊗_k M₂)_{G₁ × G₂} ≃ (M₁)_{G₁} ⊗_k (M₂)_{G₂}` over any commutative ring `k`. -/
noncomputable def externalProdCoinvariantsEquiv (ρ₁ : Representation k G₁ M₁)
    (ρ₂ : Representation k G₂ M₂) :
    Representation.Coinvariants (ρ₁.externalTensor ρ₂) ≃ₗ[k]
      Representation.Coinvariants ρ₁ ⊗[k] Representation.Coinvariants ρ₂ := by
  let toFun : Representation.Coinvariants (ρ₁.externalTensor ρ₂) →ₗ[k]
      Representation.Coinvariants ρ₁ ⊗[k] Representation.Coinvariants ρ₂ :=
    Representation.Coinvariants.lift (ρ₁.externalTensor ρ₂)
      (TensorProduct.map (Representation.Coinvariants.mk ρ₁) (Representation.Coinvariants.mk ρ₂))
      fun p ↦ by
        apply TensorProduct.ext'
        intro m₁ m₂
        simp
  let invFun := extCoinvBackwardMap ρ₁ ρ₂
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply TensorProduct.ext'
    intro x₁ x₂
    induction x₁ using Representation.Coinvariants.induction_on with
    | h m₁ =>
        induction x₂ using Representation.Coinvariants.induction_on with
        | h m₂ =>
            simp [toFun, invFun, extCoinvBackwardMap]
  · apply Representation.Coinvariants.hom_ext
    apply TensorProduct.ext'
    intro m₁ m₂
    simp [toFun, invFun, extCoinvBackwardMap]

@[simp]
theorem externalProdCoinvariantsEquiv_apply_mk (ρ₁ : Representation k G₁ M₁)
    (ρ₂ : Representation k G₂ M₂) (m₁ : M₁) (m₂ : M₂) :
    externalProdCoinvariantsEquiv ρ₁ ρ₂
        (Representation.Coinvariants.mk (ρ₁.externalTensor ρ₂) (m₁ ⊗ₜ[k] m₂)) =
      Representation.Coinvariants.mk ρ₁ m₁ ⊗ₜ[k] Representation.Coinvariants.mk ρ₂ m₂ := by
  simp [externalProdCoinvariantsEquiv]

@[simp]
theorem externalProdCoinvariantsEquiv_symm_tmul (ρ₁ : Representation k G₁ M₁)
    (ρ₂ : Representation k G₂ M₂) (m₁ : M₁) (m₂ : M₂) :
    (externalProdCoinvariantsEquiv ρ₁ ρ₂).symm
        (Representation.Coinvariants.mk ρ₁ m₁ ⊗ₜ[k] Representation.Coinvariants.mk ρ₂ m₂) =
      Representation.Coinvariants.mk (ρ₁.externalTensor ρ₂) (m₁ ⊗ₜ[k] m₂) := by
  simp [externalProdCoinvariantsEquiv, extCoinvBackwardMap]

/-- External tensor product on `G₁ × G₂` commutes with the diagonal `H`-action on `Ω₁ ⊗ Ω₂`. -/
theorem commute_externalTensor_tprod (ρG₁ : Representation k G₁ Ω₁)
    (ρH₁ : Representation k H Ω₁) (hcomm₁ : ∀ (g : G₁) (h : H), Commute (ρG₁ g) (ρH₁ h))
    (ρG₂ : Representation k G₂ Ω₂) (ρH₂ : Representation k H Ω₂)
    (hcomm₂ : ∀ (g : G₂) (h : H), Commute (ρG₂ g) (ρH₂ h))
    (p : G₁ × G₂) (h : H) :
    Commute ((ρG₁.externalTensor ρG₂) p) ((ρH₁.tprod ρH₂) h) := by
  apply TensorProduct.ext'
  intro ω₁ ω₂
  have hc₁ := congrArg (fun f : Module.End k Ω₁ ↦ f ω₁) (hcomm₁ p.1 h).eq
  have hc₂ := congrArg (fun f : Module.End k Ω₂ ↦ f ω₂) (hcomm₂ p.2 h).eq
  simp only [mul_apply_eq_comp, Representation.externalTensor_apply_tmul,
    Representation.tprod_apply, TensorProduct.map_tmul] at hc₁ hc₂ ⊢
  rw [hc₁, hc₂]

/-- Big-theta coinvariants factor across external tensor products as $H$-representations:
$\Theta_{G_1 \times G_2}(\pi_1 \boxtimes \pi_2) \simeq
\Theta_{G_1}(\pi_1) \otimes_k \Theta_{G_2}(\pi_2)$. -/
noncomputable def bigThetaExternalProdEquiv (ρG₁ : Representation k G₁ Ω₁)
    (ρH₁ : Representation k H Ω₁) (hcomm₁ : ∀ (g : G₁) (h : H), Commute (ρG₁ g) (ρH₁ h))
    (ρG₂ : Representation k G₂ Ω₂) (ρH₂ : Representation k H Ω₂)
    (hcomm₂ : ∀ (g : G₂) (h : H), Commute (ρG₂ g) (ρH₂ h))
    (π₁ : Representation k G₁ U₁) (π₂ : Representation k G₂ U₂) :
    (bigThetaCoinv (ρG₁.externalTensor ρG₂) (ρH₁.tprod ρH₂)
        (commute_externalTensor_tprod ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂)
        (π₁.externalTensor π₂)).Equiv
      ((bigThetaCoinv ρG₁ ρH₁ hcomm₁ π₁).tprod (bigThetaCoinv ρG₂ ρH₂ hcomm₂ π₂)) := by
  let erearr : (Ω₁ ⊗[k] Ω₂) ⊗[k] (U₁ ⊗[k] U₂) ≃ₗ[k] (Ω₁ ⊗[k] U₁) ⊗[k] (Ω₂ ⊗[k] U₂) :=
    TensorProduct.tensorTensorTensorComm k Ω₁ Ω₂ U₁ U₂
  let hequiv : ((ρG₁.externalTensor ρG₂).tprod (π₁.externalTensor π₂)).Equiv
      ((ρG₁.tprod π₁).externalTensor (ρG₂.tprod π₂)) :=
    Representation.Equiv.mk erearr fun p ↦ TensorProduct.ext' fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | add a b ha hb =>
          simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at ha hb ⊢
          rw [ha, hb]
      | tmul ω₁ ω₂ =>
          induction y using TensorProduct.inductionOn with
          | add c d hc hd =>
              simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add] at hc hd ⊢
              rw [hc, hd]
          | tmul u₁ u₂ =>
              simp [erearr]
  let e : Representation.Coinvariants
        ((ρG₁.externalTensor ρG₂).tprod (π₁.externalTensor π₂)) ≃ₗ[k]
      Representation.Coinvariants (ρG₁.tprod π₁) ⊗[k]
        Representation.Coinvariants (ρG₂.tprod π₂) :=
    (Representation.Coinvariants.mapEquiv hequiv).trans
      (externalProdCoinvariantsEquiv (ρG₁.tprod π₁) (ρG₂.tprod π₂))
  refine Representation.Equiv.mk e fun h ↦ ?_
  apply Representation.Coinvariants.hom_ext
  apply TensorProduct.ext'
  intro x y
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
      simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at ha hb ⊢
      rw [ha, hb]
  | tmul ω₁ ω₂ =>
      induction y using TensorProduct.inductionOn with
      | add c d hc hd =>
          simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add] at hc hd ⊢
          rw [hc, hd]
      | tmul u₁ u₂ =>
          simp [e, hequiv, erearr, Representation.Coinvariants.mapEquiv_apply_mk]

@[simp]
theorem bigThetaExternalProdEquiv_apply_mk (ρG₁ : Representation k G₁ Ω₁)
    (ρH₁ : Representation k H Ω₁) (hcomm₁ : ∀ (g : G₁) (h : H), Commute (ρG₁ g) (ρH₁ h))
    (ρG₂ : Representation k G₂ Ω₂) (ρH₂ : Representation k H Ω₂)
    (hcomm₂ : ∀ (g : G₂) (h : H), Commute (ρG₂ g) (ρH₂ h))
    (π₁ : Representation k G₁ U₁) (π₂ : Representation k G₂ U₂)
    (ω₁ : Ω₁) (ω₂ : Ω₂) (u₁ : U₁) (u₂ : U₂) :
    bigThetaExternalProdEquiv ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂ π₁ π₂
        (Representation.Coinvariants.mk _ ((ω₁ ⊗ₜ[k] ω₂) ⊗ₜ[k] (u₁ ⊗ₜ[k] u₂))) =
      Representation.Coinvariants.mk (ρG₁.tprod π₁) (ω₁ ⊗ₜ[k] u₁) ⊗ₜ[k]
        Representation.Coinvariants.mk (ρG₂.tprod π₂) (ω₂ ⊗ₜ[k] u₂) := by
  simp [bigThetaExternalProdEquiv, Representation.Coinvariants.mapEquiv_apply_mk]

end ExternalTensorCoinvariants

section ExternalTensorSeesawBranching

variable {k G₁ G₂ H Ω₁ Ω₂ U₁ U₂ V : Type*} [CommRing k]
  [Group G₁] [Group G₂] [Group H]
  [AddCommGroup Ω₁] [Module k Ω₁] [AddCommGroup Ω₂] [Module k Ω₂]
  [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
  [AddCommGroup V] [Module k V]

private noncomputable def bigThetaCompIdRightEquiv
    (ρG : Representation k G₁ Ω₁) (ρH : Representation k H Ω₁)
    (hcomm : ∀ (g : G₁) (h : H), Commute (ρG g) (ρH h))
    (π : Representation k G₁ U₁) :
    Representation.Equiv
      ((bigThetaCoinv (ρG.comp (MonoidHom.id G₁)) ρH hcomm π).comp (MonoidHom.id H))
      (bigThetaCoinv ρG ρH hcomm π) :=
  let he : Representation.Equiv
      (Representation.tprod (ρG.comp (MonoidHom.id G₁)) π) (ρG.tprod π) :=
    Representation.Equiv.mk (LinearEquiv.refl k (Ω₁ ⊗[k] U₁)) fun _ ↦ rfl
  Representation.Equiv.mk (Representation.Coinvariants.mapEquiv he) fun h ↦ by
    apply Representation.Coinvariants.hom_ext
    apply TensorProduct.ext'
    intro ω u
    have hhe : ∀ x : Ω₁ ⊗[k] U₁, he x = x := fun _ ↦ rfl
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, MonoidHom.id_apply,
      LinearEquiv.coe_coe, bigThetaCoinv_apply_mk,
      Representation.Coinvariants.mapEquiv_apply_mk, hhe]

private theorem bigThetaCompIdRightEquiv_apply_mk
    (ρG : Representation k G₁ Ω₁) (ρH : Representation k H Ω₁)
    (hcomm : ∀ (g : G₁) (h : H), Commute (ρG g) (ρH h))
    (π : Representation k G₁ U₁) (ω : Ω₁) (u : U₁) :
    bigThetaCompIdRightEquiv ρG ρH hcomm π
        (Representation.Coinvariants.mk
          (Representation.tprod (ρG.comp (MonoidHom.id G₁)) π) (ω ⊗ₜ[k] u)) =
      Representation.Coinvariants.mk (ρG.tprod π) (ω ⊗ₜ[k] u) := by
  rw [bigThetaCompIdRightEquiv, Representation.Equiv.mk_apply,
    Representation.Coinvariants.mapEquiv_apply_mk]
  rfl

private theorem bigThetaCompIdRightEquiv_symm_apply_mk
    (ρG : Representation k G₁ Ω₁) (ρH : Representation k H Ω₁)
    (hcomm : ∀ (g : G₁) (h : H), Commute (ρG g) (ρH h))
    (π : Representation k G₁ U₁) (ω : Ω₁) (u : U₁) :
    (bigThetaCompIdRightEquiv ρG ρH hcomm π).symm
        (Representation.Coinvariants.mk (ρG.tprod π) (ω ⊗ₜ[k] u)) =
      Representation.Coinvariants.mk
        (Representation.tprod (ρG.comp (MonoidHom.id G₁)) π) (ω ⊗ₜ[k] u) := by
  rw [← Representation.Equiv.coe_symm]
  exact (LinearEquiv.symm_apply_eq _).mpr
    (bigThetaCompIdRightEquiv_apply_mk ρG ρH hcomm π ω u).symm

private noncomputable def bigThetaBranchEquivL
    (ρG₁ : Representation k G₁ Ω₁) (ρH₁ : Representation k H Ω₁)
    (hcomm₁ : ∀ (g : G₁) (h : H), Commute (ρG₁ g) (ρH₁ h))
    (ρG₂ : Representation k G₂ Ω₂) (ρH₂ : Representation k H Ω₂)
    (hcomm₂ : ∀ (g : G₂) (h : H), Commute (ρG₂ g) (ρH₂ h))
    (π₁ : Representation k G₁ U₁) (π₂ : Representation k G₂ U₂) :
    Representation.Equiv
      ((bigThetaCoinv ((ρG₁.externalTensor ρG₂).comp (MonoidHom.id (G₁ × G₂))) (ρH₁.tprod ρH₂)
          (commute_externalTensor_tprod ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂)
          (π₁.externalTensor π₂)).comp (MonoidHom.id H))
      ((bigThetaCoinv ρG₁ ρH₁ hcomm₁ π₁).tprod (bigThetaCoinv ρG₂ ρH₂ hcomm₂ π₂)) :=
  let e₁ := bigThetaCompIdRightEquiv (ρG₁.externalTensor ρG₂) (ρH₁.tprod ρH₂)
    (commute_externalTensor_tprod ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂) (π₁.externalTensor π₂)
  let e₂ := bigThetaExternalProdEquiv ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂ π₁ π₂
  Representation.Equiv.mk (e₁.toLinearEquiv.trans e₂.toLinearEquiv) fun h ↦
    LinearMap.ext fun z ↦ by
      have h₁ := LinearMap.congr_fun (e₁.toIntertwiningMap.isIntertwining' h) z
      have h₂ := LinearMap.congr_fun (e₂.toIntertwiningMap.isIntertwining' h) (e₁ z)
      exact (congrArg e₂ h₁).trans h₂

private theorem bigThetaBranchEquivL_apply_mk
    (ρG₁ : Representation k G₁ Ω₁) (ρH₁ : Representation k H Ω₁)
    (hcomm₁ : ∀ (g : G₁) (h : H), Commute (ρG₁ g) (ρH₁ h))
    (ρG₂ : Representation k G₂ Ω₂) (ρH₂ : Representation k H Ω₂)
    (hcomm₂ : ∀ (g : G₂) (h : H), Commute (ρG₂ g) (ρH₂ h))
    (π₁ : Representation k G₁ U₁) (π₂ : Representation k G₂ U₂)
    (ω₁ : Ω₁) (ω₂ : Ω₂) (u₁ : U₁) (u₂ : U₂) :
    bigThetaBranchEquivL ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂ π₁ π₂
        (Representation.Coinvariants.mk _ ((ω₁ ⊗ₜ[k] ω₂) ⊗ₜ[k] (u₁ ⊗ₜ[k] u₂))) =
      Representation.Coinvariants.mk (ρG₁.tprod π₁) (ω₁ ⊗ₜ[k] u₁) ⊗ₜ[k]
        Representation.Coinvariants.mk (ρG₂.tprod π₂) (ω₂ ⊗ₜ[k] u₂) := by
  have hL : bigThetaCompIdRightEquiv (ρG₁.externalTensor ρG₂) (ρH₁.tprod ρH₂)
        (commute_externalTensor_tprod ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂) (π₁.externalTensor π₂)
        (Representation.Coinvariants.mk _ ((ω₁ ⊗ₜ[k] ω₂) ⊗ₜ[k] (u₁ ⊗ₜ[k] u₂))) =
      Representation.Coinvariants.mk _ ((ω₁ ⊗ₜ[k] ω₂) ⊗ₜ[k] (u₁ ⊗ₜ[k] u₂)) := by
    rw [bigThetaCompIdRightEquiv, Representation.Equiv.mk_apply,
      Representation.Coinvariants.mapEquiv_apply_mk]
    rfl
  rw [bigThetaBranchEquivL, Representation.Equiv.mk_apply, LinearEquiv.trans_apply]
  change bigThetaExternalProdEquiv ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂ π₁ π₂
      (bigThetaCompIdRightEquiv _ _ _ _ _) = _
  rw [hL, bigThetaExternalProdEquiv_apply_mk]

/-- **Kudla–Prasad Tensor-Product Seesaw Branching**: for `[Group G₁] [Group G₂] [Group H]` acting
on `Ω₁ ⊗_k Ω₂` via `(ρG₁ ⊠ ρG₂, ρH₁ ⊗ ρH₂)`, there is a canonical isomorphism
$\mathrm{Hom}_H(\Theta_{G_1}(\pi_1) \otimes_k \Theta_{G_2}(\pi_2), \sigma^*) \simeq
\mathrm{Hom}_{G_1 \times G_2}(\Theta_H(\sigma), (\pi_1 \boxtimes \pi_2)^*)$. -/
noncomputable def seesawTensorBranchingEquiv
    (ρG₁ : Representation k G₁ Ω₁) (ρH₁ : Representation k H Ω₁)
    (hcomm₁ : ∀ (g : G₁) (h : H), Commute (ρG₁ g) (ρH₁ h))
    (ρG₂ : Representation k G₂ Ω₂) (ρH₂ : Representation k H Ω₂)
    (hcomm₂ : ∀ (g : G₂) (h : H), Commute (ρG₂ g) (ρH₂ h))
    (π₁ : Representation k G₁ U₁) (π₂ : Representation k G₂ U₂) (σ : Representation k H V) :
    ((bigThetaCoinv ρG₁ ρH₁ hcomm₁ π₁).tprod (bigThetaCoinv ρG₂ ρH₂ hcomm₂ π₂)).IntertwiningMap
        σ.dual ≃ₗ[k]
      (bigThetaCoinv (ρH₁.tprod ρH₂) (ρG₁.externalTensor ρG₂)
          (fun h p ↦ (commute_externalTensor_tprod ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂ p h).symm)
          σ).IntertwiningMap
        (π₁.externalTensor π₂).dual :=
  let hcommLR := commute_externalTensor_tprod ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂
  let eCompL := bigThetaBranchEquivL ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂ π₁ π₂
  let eCompR := bigThetaCompIdRightEquiv (ρH₁.tprod ρH₂) (ρG₁.externalTensor ρG₂)
    (fun h p ↦ (hcommLR p h).symm) σ
  (intertwiningMapPrecompEquiv σ.dual eCompL).trans
    ((seesawDualIntertwiningEquiv (MonoidHom.id (G₁ × G₂)) (MonoidHom.id H)
        (ρG₁.externalTensor ρG₂) (ρH₁.tprod ρH₂) hcommLR hcommLR
        (π₁.externalTensor π₂) σ).trans
      (intertwiningMapPrecompEquiv (π₁.externalTensor π₂).dual eCompR.symm))

@[simp]
theorem seesawTensorBranchingEquiv_apply
    (ρG₁ : Representation k G₁ Ω₁) (ρH₁ : Representation k H Ω₁)
    (hcomm₁ : ∀ (g : G₁) (h : H), Commute (ρG₁ g) (ρH₁ h))
    (ρG₂ : Representation k G₂ Ω₂) (ρH₂ : Representation k H Ω₂)
    (hcomm₂ : ∀ (g : G₂) (h : H), Commute (ρG₂ g) (ρH₂ h))
    (π₁ : Representation k G₁ U₁) (π₂ : Representation k G₂ U₂) (σ : Representation k H V)
    (Φ : ((bigThetaCoinv ρG₁ ρH₁ hcomm₁ π₁).tprod
      (bigThetaCoinv ρG₂ ρH₂ hcomm₂ π₂)).IntertwiningMap σ.dual)
    (ω₁ : Ω₁) (ω₂ : Ω₂) (v : V) (u₁ : U₁) (u₂ : U₂) :
    seesawTensorBranchingEquiv ρG₁ ρH₁ hcomm₁ ρG₂ ρH₂ hcomm₂ π₁ π₂ σ Φ
        (Representation.Coinvariants.mk _ ((ω₁ ⊗ₜ[k] ω₂) ⊗ₜ[k] v)) (u₁ ⊗ₜ[k] u₂) =
      Φ (Representation.Coinvariants.mk _ (ω₁ ⊗ₜ[k] u₁) ⊗ₜ[k]
          Representation.Coinvariants.mk _ (ω₂ ⊗ₜ[k] u₂)) v := by
  rw [seesawTensorBranchingEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    intertwiningMapPrecompEquiv_apply, bigThetaCompIdRightEquiv_symm_apply_mk,
    seesawDualIntertwiningEquiv_apply, intertwiningMapPrecompEquiv_apply,
    bigThetaBranchEquivL_apply_mk]

end ExternalTensorSeesawBranching

/-! ### 5. Non-Vacuity Examples -/

section Examples

example :
    let G := Multiplicative (ZMod 2)
    let χ : Representation ℚ G ℚ :=
      { toFun := fun g ↦ (Representation.zmodTwoSignCharacterRat g : ℚ) • LinearMap.id
        map_one' := by
          apply LinearMap.ext
          intro a
          simp [Representation.zmodTwoSignCharacterRat_one]
        map_mul' := fun g₁ g₂ ↦ by
          apply LinearMap.ext
          intro a
          simp [mul_smul, smul_eq_mul]
          ring }
    let hcomm : ∀ x y : G, Commute (χ x) (χ y) := fun x y ↦ LinearMap.ext fun a ↦ by
      change (Representation.zmodTwoSignCharacterRat x : ℚ) *
          ((Representation.zmodTwoSignCharacterRat y : ℚ) * a) =
        (Representation.zmodTwoSignCharacterRat y : ℚ) *
          ((Representation.zmodTwoSignCharacterRat x : ℚ) * a)
      ring
    ∃ Φ : Representation.IntertwiningMap
        ((bigThetaCoinv χ χ hcomm χ).comp (MonoidHom.id G)) χ.dual,
      Φ ≠ 0 ∧
        seesawDualIntertwiningEquiv (MonoidHom.id G) (MonoidHom.id G) χ χ hcomm hcomm χ χ Φ ≠
          0 ∧
        Nontrivial (Representation.Coinvariants
          (Representation.tprod (χ.comp (MonoidHom.id G)) χ)) := by
  intro G χ hcomm
  have hz2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  have hsq : ∀ g : G, (Representation.zmodTwoSignCharacterRat g : ℚ) *
      (Representation.zmodTwoSignCharacterRat g : ℚ) = 1 := by
    intro g
    rcases hz2 (Multiplicative.toAdd g) with h0 | h1
    · simp [Representation.zmodTwoSignCharacterRat_def, h0]
    · simp [Representation.zmodTwoSignCharacterRat_def, h1]
  have hinv : ∀ g : G, (Representation.zmodTwoSignCharacterRat g⁻¹ : ℚ) =
      (Representation.zmodTwoSignCharacterRat g : ℚ) := by
    intro g
    rcases hz2 (Multiplicative.toAdd g) with h0 | h1
    · have hg : g = 1 := Multiplicative.toAdd.injective h0
      simp [hg, Representation.zmodTwoSignCharacterRat_one]
    · have : Multiplicative.toAdd g⁻¹ = -Multiplicative.toAdd g := rfl
      have hneg1 : (-1 : ZMod 2) = 1 := by decide
      simp [Representation.zmodTwoSignCharacterRat_def, this, h1, hneg1]
  have htriv : ∀ (g : G), (χ.tprod χ) g = LinearMap.id := by
    intro g
    apply TensorProduct.ext'
    intro a b
    rw [Representation.tprod_apply, TensorProduct.map_tmul]
    change ((Representation.zmodTwoSignCharacterRat g : ℚ) • a) ⊗ₜ[ℚ]
        ((Representation.zmodTwoSignCharacterRat g : ℚ) • b) = a ⊗ₜ[ℚ] b
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, hsq g, one_smul]
  let mulLift : Representation.Coinvariants (χ.tprod χ) →ₗ[ℚ] ℚ :=
    Representation.Coinvariants.lift (χ.tprod χ) (TensorProduct.lift (LinearMap.mul ℚ ℚ))
      fun g ↦ by rw [htriv g]; rfl
  let Φ : Representation.IntertwiningMap
      ((bigThetaCoinv χ χ hcomm χ).comp (MonoidHom.id G)) χ.dual :=
    { toLinearMap := (LinearMap.mul ℚ ℚ).comp mulLift
      isIntertwining' := fun g ↦ by
        apply Representation.Coinvariants.hom_ext
        apply TensorProduct.ext'
        intro a b
        apply LinearMap.ext
        intro c
        simp only [LinearMap.comp_apply, Representation.dual_apply, Module.Dual.transpose_apply]
        change mulLift (bigThetaCoinv χ χ hcomm χ g
            (Representation.Coinvariants.mk (χ.tprod χ) (a ⊗ₜ[ℚ] b))) * c =
          mulLift (Representation.Coinvariants.mk (χ.tprod χ) (a ⊗ₜ[ℚ] b)) * (χ g⁻¹ c)
        rw [bigThetaCoinv_apply_mk]
        change mulLift (Representation.Coinvariants.mk (χ.tprod χ)
            (((Representation.zmodTwoSignCharacterRat g : ℚ) • a) ⊗ₜ[ℚ] b)) * c =
          mulLift (Representation.Coinvariants.mk (χ.tprod χ) (a ⊗ₜ[ℚ] b)) *
            ((Representation.zmodTwoSignCharacterRat g⁻¹ : ℚ) * c)
        simp only [mulLift, Representation.Coinvariants.lift_mk, TensorProduct.lift.tmul,
          LinearMap.mul_apply', smul_eq_mul, hinv g]
        ring }
  have hΦ : Φ ≠ 0 := by
    intro h0
    have heval := congrArg (fun ψ : Representation.IntertwiningMap _ χ.dual ↦
      ψ (Representation.Coinvariants.mk (χ.tprod χ) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) (1 : ℚ)) h0
    simp [Φ, mulLift] at heval
  exact ⟨Φ, hΦ,
    seesaw_theta_nonvanishing (MonoidHom.id G) (MonoidHom.id G) χ χ hcomm hcomm χ χ Φ hΦ⟩

end Examples

end WeilRepresentation

end PaperLib
