/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathBasis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.LinearYoneda

/-!
# Telescoping Eilenberg–Zilber Contraction on `WreathCB`

Building on `GlWreathBasis`, this module constructs the explicit Eilenberg–Zilber telescoping
contracting homotopy `wreathBaseHomotopy` on `WreathCB G ℓ` (via `baseHomotopyTerm`), proving that
it contracts the acyclic summand in degree `0` (`wreathBaseHomotopy_contract_zero`) and in every
positive degree `m + 1` (`wreathBaseHomotopy_contract_succ`), and lands inside the acyclic summand
(`wreathBaseHomotopy_maps_to_acyclic`).

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

section TelescopingContraction

variable (G : Type) [Group G] [Finite G] (ℓ : ℕ) [Fact ℓ.Prime]

/-! ### 3. Telescoping Eilenberg–Zilber Contraction on `WreathCB G ℓ` -/

/-- Coordinatewise Eilenberg–Zilber telescoping homotopy term `h_r` on a `powCochain deg f`:
`(-1)^{prefixDegSum deg r} • (πH^{⊗ <r} ⊗ sG ⊗ id^{⊗ >r})(f)`. -/
def baseHomotopyTerm {m : ℕ} (deg : ZMod ℓ → ℕ) (hdeg : ∑ i, deg i = m + 1)
    (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) (r : ZMod ℓ) : WreathCB G ℓ m :=
  if hr : 0 < deg r then
    ((-1 : ℤ) ^ prefixDegSum deg r) •
      powCochain G ℓ (Function.update deg r (deg r - 1))
        (sum_update_nat_sub_one deg hdeg r hr)
        (fun i ↦
          if hi : i = r then
            (by rw [hi, Function.update_self] :
              Function.update deg r (deg r - 1) i = deg r - 1).symm ▸
              wreathSG G ℓ (deg r - 1) ((Nat.sub_add_cancel hr).symm ▸ f r)
          else if i.val < r.val then
            (by rw [Function.update_of_ne hi] :
              Function.update deg r (deg r - 1) i = deg i).symm ▸ wreathPiH G ℓ (deg i) (f i)
          else
            (by rw [Function.update_of_ne hi] :
              Function.update deg r (deg r - 1) i = deg i).symm ▸ f i)
  else 0

/-- Telescoping homotopy `wreathBaseHomotopy m : WreathCB G ℓ (m + 1) →ₗ WreathCB G ℓ m`. -/
def wreathBaseHomotopy (m : ℕ) : WreathCB G ℓ (m + 1) →ₗ[ZMod ℓ] WreathCB G ℓ m :=
  (wreathPowBasis G ℓ (m + 1)).constr (ZMod ℓ) fun p ↦
    ∑ r : ZMod ℓ, baseHomotopyTerm G ℓ p.1.1 p.1.2
      (fun i ↦ wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i)) r

private def evalWCG' {d : ℕ} (f : WreathCG G ℓ d) (x : NonDegTuple G d) : ZMod ℓ :=
  f.hom (Finsupp.single x (1 : ZMod ℓ))

/-- Multilinearity of `baseHomotopyTerm` yields the closed form of `wreathBaseHomotopy` on every
`powCochain deg f`. -/
theorem wreathBaseHomotopy_powCochain {m : ℕ} (deg : ZMod ℓ → ℕ) (hdeg : ∑ i, deg i = m + 1)
    (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) :
    wreathBaseHomotopy G ℓ m (powCochain G ℓ deg hdeg f) =
      ∑ r : ZMod ℓ, baseHomotopyTerm G ℓ deg hdeg f r := by
  have hexp : ∀ (k : ℕ) (d : ZMod ℓ → ℕ) (hd : ∑ i, d i = k) (g : ∀ i, WreathCG G ℓ (d i)),
      powCochain G ℓ d hd g =
        ∑ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (d i),
          (∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (d i)).repr (g i) (ι i)) •
            wreathPowBasisVec G ℓ ⟨⟨d, hd⟩, ι⟩ := fun k d hd g ↦ by
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ k) ↦ LinearMap.ext_ring ?_
    change (powCochain G ℓ d hd g).hom (Finsupp.single x (1 : ZMod ℓ)) =
      (∑ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (d i),
        (∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (d i)).repr (g i) (ι i)) •
          wreathPowBasisVec G ℓ ⟨⟨d, hd⟩, ι⟩).hom (Finsupp.single x (1 : ZMod ℓ))
    let vx : ((normBarPowResolution (ZMod ℓ) G ℓ).complex.X k) := Finsupp.single x (1 : ZMod ℓ)
    rw [powCochain_apply_single]
    change _ = (∑ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (d i),
      (∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (d i)).repr (g i) (ι i)) •
        wreathPowBasisVec G ℓ ⟨⟨d, hd⟩, ι⟩).hom vx
    rw [rep_hom_finset_sum]
    by_cases hx : ∀ i : ZMod ℓ, (x.val i).1 = d i
    · rw [dite_eq_left hx]
      have hterm : ∀ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (d i),
          ((∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (d i)).repr (g i) (ι i)) •
            wreathPowBasisVec G ℓ ⟨⟨d, hd⟩, ι⟩).hom vx =
          ∏ i : ZMod ℓ, ((wreathAdaptedBasis G ℓ (d i)).repr (g i) (ι i) *
            evalWCG' G ℓ (wreathAdaptedVec G ℓ (d i) (ι i)) ((hx i) ▸ (x.val i).2)) := by
        intro ι; rw [show ∀ {H : Type} [Group H] {A B : Rep (ZMod ℓ) H} (c : ZMod ℓ) (f : A ⟶ B)
          (v : A), (c • f).hom v = c • f.hom v from fun _ _ _ ↦ rfl, smul_eq_mul]
        have hpc : (wreathPowBasisVec G ℓ ⟨⟨d, hd⟩, ι⟩).hom vx =
            ∏ i : ZMod ℓ,
              evalWCG' G ℓ (wreathAdaptedVec G ℓ (d i) (ι i)) ((hx i) ▸ (x.val i).2) := by
          rw [wreathPowBasisVec_def]
          change (powCochain G ℓ d hd _).hom (Finsupp.single x (1 : ZMod ℓ)) = _
          rw [powCochain_apply_single]; exact dite_eq_left hx
        rw [hpc, ← Finset.prod_mul_distrib]
      change (∏ i : ZMod ℓ, evalWCG' G ℓ (g i) ((hx i) ▸ (x.val i).2)) = _
      rw [Finset.sum_congr rfl fun ι _ ↦ hterm ι,
        ← Fintype.prod_sum (fun i j ↦ (wreathAdaptedBasis G ℓ (d i)).repr (g i) j *
          evalWCG' G ℓ (wreathAdaptedVec G ℓ (d i) j) ((hx i) ▸ (x.val i).2))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      let vi : ((normBarResolution (ZMod ℓ) G).complex.X (d i)) :=
        Finsupp.single ((hx i) ▸ (x.val i).2) (1 : ZMod ℓ)
      have hval := congrArg (fun φ : WreathCG G ℓ (d i) ↦ φ.hom vi)
        ((wreathAdaptedBasis G ℓ (d i)).sum_repr (g i))
      rw [rep_hom_finset_sum] at hval
      change (g i).hom vi = _
      have hsmul : ∀ {H : Type} [Group H] {A B : Rep (ZMod ℓ) H} (c : ZMod ℓ) (φ : A ⟶ B) (v : A),
          (c • φ).hom v = c • φ.hom v := fun _ _ _ ↦ rfl
      rw [← hval]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsmul, smul_eq_mul, wreathAdaptedBasis_apply]; rfl
    · rw [dite_eq_right hx]
      symm
      refine Finset.sum_eq_zero fun ι _ ↦ ?_
      rw [show ∀ (c : ZMod ℓ) (φ : WreathCB G ℓ k), (c • φ).hom vx = c • φ.hom vx from
        fun _ _ ↦ rfl, wreathPowBasisVec_def]
      change _ • (powCochain G ℓ d hd _).hom (Finsupp.single x (1 : ZMod ℓ)) = 0
      rw [powCochain_apply_single, dite_eq_right hx, smul_zero]
  rw [hexp (m + 1) deg hdeg f, map_sum]
  have hstep : ∀ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (deg i),
      wreathBaseHomotopy G ℓ m
        ((∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (deg i)).repr (f i) (ι i)) •
          wreathPowBasisVec G ℓ ⟨⟨deg, hdeg⟩, ι⟩) =
      ∑ r : ZMod ℓ,
        (∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (deg i)).repr (f i) (ι i)) •
          baseHomotopyTerm G ℓ deg hdeg (fun i ↦ wreathAdaptedVec G ℓ (deg i) (ι i)) r := by
    intro ι
    rw [map_smul, ← wreathPowBasis_apply, wreathBaseHomotopy, Module.Basis.constr_basis,
      Finset.smul_sum]
  rw [Finset.sum_congr rfl fun ι _ ↦ hstep ι, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  unfold baseHomotopyTerm
  by_cases hr : 0 < deg r
  · rw [dite_eq_left hr]
    simp_rw [dite_eq_left hr, smul_comm (_ : ZMod ℓ) (_ : ℤ), ← Finset.smul_sum]
    congr 1
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ m) ↦ LinearMap.ext_ring ?_
    let vx : ((normBarPowResolution (ZMod ℓ) G ℓ).complex.X m) := Finsupp.single x (1 : ZMod ℓ)
    let fCoord (ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (deg i)) :
        ∀ i : ZMod ℓ, WreathCG G ℓ (Function.update deg r (deg r - 1) i) := fun i ↦
      if hi : i = r then
        (by rw [hi, Function.update_self] :
          Function.update deg r (deg r - 1) i = deg r - 1).symm ▸
          wreathSG G ℓ (deg r - 1) ((Nat.sub_add_cancel hr).symm ▸
            wreathAdaptedVec G ℓ (deg r) (ι r))
      else if i.val < r.val then
        (by rw [Function.update_of_ne hi] :
          Function.update deg r (deg r - 1) i = deg i).symm ▸
          wreathPiH G ℓ (deg i) (wreathAdaptedVec G ℓ (deg i) (ι i))
      else
        (by rw [Function.update_of_ne hi] :
          Function.update deg r (deg r - 1) i = deg i).symm ▸
          wreathAdaptedVec G ℓ (deg i) (ι i)
    change (∑ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (deg i),
        ((∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (deg i)).repr (f i) (ι i)) •
          powCochain G ℓ (Function.update deg r (deg r - 1))
            (sum_update_nat_sub_one deg hdeg r hr) (fCoord ι) : WreathCB G ℓ m)).hom vx =
      (powCochain G ℓ (Function.update deg r (deg r - 1))
        (sum_update_nat_sub_one deg hdeg r hr) _).hom (Finsupp.single x (1 : ZMod ℓ))
    rw [rep_hom_finset_sum, powCochain_apply_single]
    by_cases hx : ∀ i : ZMod ℓ, (x.val i).1 = Function.update deg r (deg r - 1) i
    · rw [dite_eq_left hx]
      let gCoord : ∀ (i : ZMod ℓ), WreathCG G ℓ (deg i) →
          WreathCG G ℓ (Function.update deg r (deg r - 1) i) := fun i u ↦
        if hi : i = r then
          (by rw [hi, Function.update_self] :
            Function.update deg r (deg r - 1) i = deg r - 1).symm ▸
            wreathSG G ℓ (deg r - 1) ((Nat.sub_add_cancel hr).symm ▸ (hi ▸ u))
        else if i.val < r.val then
          (by rw [Function.update_of_ne hi] :
            Function.update deg r (deg r - 1) i = deg i).symm ▸ wreathPiH G ℓ (deg i) u
        else
          (by rw [Function.update_of_ne hi] :
            Function.update deg r (deg r - 1) i = deg i).symm ▸ u
      have hterm : ∀ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (deg i),
          ((∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (deg i)).repr (f i) (ι i)) •
            powCochain G ℓ (Function.update deg r (deg r - 1))
              (sum_update_nat_sub_one deg hdeg r hr) (fCoord ι)).hom vx =
          ∏ i : ZMod ℓ, ((wreathAdaptedBasis G ℓ (deg i)).repr (f i) (ι i) *
            evalWCG' G ℓ (gCoord i (wreathAdaptedVec G ℓ (deg i) (ι i)))
              ((hx i) ▸ (x.val i).2)) := fun ι ↦ by
        rw [show ∀ (c : ZMod ℓ) (f : WreathCB G ℓ m), (c • f).hom vx = c • f.hom vx from
          fun _ _ ↦ rfl, smul_eq_mul]
        have hpc : (powCochain G ℓ (Function.update deg r (deg r - 1))
              (sum_update_nat_sub_one deg hdeg r hr) (fCoord ι)).hom vx =
            ∏ i : ZMod ℓ,
              evalWCG' G ℓ (gCoord i (wreathAdaptedVec G ℓ (deg i) (ι i)))
                ((hx i) ▸ (x.val i).2) := by
          change (powCochain G ℓ (Function.update deg r (deg r - 1))
              (sum_update_nat_sub_one deg hdeg r hr) (fCoord ι)).hom
              (Finsupp.single x (1 : ZMod ℓ)) = _
          rw [powCochain_apply_single, dite_eq_left hx]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          dsimp only [fCoord, gCoord, evalWCG']
          by_cases hi : i = r
          · subst hi; simp only [↓reduceDIte]
          · simp only [hi, ↓reduceDIte]
        rw [hpc, ← Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl fun ι _ ↦ hterm ι,
        ← Fintype.prod_sum (fun i j ↦ (wreathAdaptedBasis G ℓ (deg i)).repr (f i) j *
          evalWCG' G ℓ (gCoord i (wreathAdaptedVec G ℓ (deg i) j)) ((hx i) ▸ (x.val i).2))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hlin : ∀ (L : WreathCG G ℓ (deg i) →ₗ[ZMod ℓ] ZMod ℓ),
          ∑ j : WreathAdaptedIdx G ℓ (deg i),
            (wreathAdaptedBasis G ℓ (deg i)).repr (f i) j *
              L (wreathAdaptedVec G ℓ (deg i) j) = L (f i) := fun L ↦ by
        have hsr := (wreathAdaptedBasis G ℓ (deg i)).sum_repr (f i)
        conv_rhs => rw [← hsr, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul, wreathAdaptedBasis_apply]
      have hev_add : ∀ {k : ℕ} (z₁ z₂ : WreathCG G ℓ k) (y : NonDegTuple G k),
          evalWCG' G ℓ (z₁ + z₂) y = evalWCG' G ℓ z₁ y + evalWCG' G ℓ z₂ y := fun {k} z₁ z₂ y ↦ by
        let _vy : ((normBarResolution (ZMod ℓ) G).complex.X k) := Finsupp.single y (1 : ZMod ℓ)
        exact rfl
      have hev_smul : ∀ {k : ℕ} (c : ZMod ℓ) (z : WreathCG G ℓ k) (y : NonDegTuple G k),
          evalWCG' G ℓ (c • z) y = c • evalWCG' G ℓ z y := fun {k} c z y ↦ by
        exact rfl
      by_cases hi : i = r
      · subst hi
        have hl := hlin
          { toFun := fun u ↦ evalWCG' G ℓ ((by rw [Function.update_self] :
                Function.update deg i (deg i - 1) i = deg i - 1).symm ▸
                wreathSG G ℓ (deg i - 1) ((Nat.sub_add_cancel hr).symm ▸ u))
              ((hx i) ▸ (x.val i).2)
            map_add' := fun u v ↦ by
              have hc : ∀ (a b k : ℕ) (h1 : a = b + 1) (h2 : k = b)
                  (u' v' : WreathCG G ℓ a) (y : NonDegTuple G k),
                  evalWCG' G ℓ (h2.symm ▸ wreathSG G ℓ b (h1 ▸ (u' + v'))) y =
                  evalWCG' G ℓ (h2.symm ▸ wreathSG G ℓ b (h1 ▸ u')) y +
                  evalWCG' G ℓ (h2.symm ▸ wreathSG G ℓ b (h1 ▸ v')) y := by
                rintro _ _ _ rfl rfl u' v' y; rw [map_add, hev_add]
              exact hc (deg i) (deg i - 1) (Function.update deg i (deg i - 1) i)
                (Nat.sub_add_cancel hr).symm (Function.update_self i _ deg) u v _
            map_smul' := fun c u ↦ by
              have hc : ∀ (a b k : ℕ) (h1 : a = b + 1) (h2 : k = b)
                  (u' : WreathCG G ℓ a) (y : NonDegTuple G k),
                  evalWCG' G ℓ (h2.symm ▸ wreathSG G ℓ b (h1 ▸ (c • u'))) y =
                  c • evalWCG' G ℓ (h2.symm ▸ wreathSG G ℓ b (h1 ▸ u')) y := by
                rintro _ _ _ rfl rfl u' y; rw [map_smul, hev_smul]
              exact hc (deg i) (deg i - 1) (Function.update deg i (deg i - 1) i)
                (Nat.sub_add_cancel hr).symm (Function.update_self i _ deg) u _ }
        change _ = evalWCG' G ℓ _ ((hx i) ▸ (x.val i).2)
        simpa only [gCoord, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk] using hl
      · by_cases hlt : i.val < r.val
        · have hl := hlin
            { toFun := fun u ↦ evalWCG' G ℓ ((by rw [Function.update_of_ne hi] :
                  Function.update deg r (deg r - 1) i = deg i).symm ▸ wreathPiH G ℓ (deg i) u)
                ((hx i) ▸ (x.val i).2)
              map_add' := fun u v ↦ by
                have hc : ∀ (k : ℕ) (hk : k = deg i) (y : NonDegTuple G k),
                    evalWCG' G ℓ (hk.symm ▸ wreathPiH G ℓ (deg i) (u + v)) y =
                    evalWCG' G ℓ (hk.symm ▸ wreathPiH G ℓ (deg i) u) y +
                    evalWCG' G ℓ (hk.symm ▸ wreathPiH G ℓ (deg i) v) y := by
                  rintro _ rfl _; rw [map_add, hev_add]
                exact hc _ (Function.update_of_ne hi _ deg) _
              map_smul' := fun c u ↦ by
                have hc : ∀ (k : ℕ) (hk : k = deg i) (y : NonDegTuple G k),
                    evalWCG' G ℓ (hk.symm ▸ wreathPiH G ℓ (deg i) (c • u)) y =
                    c • evalWCG' G ℓ (hk.symm ▸ wreathPiH G ℓ (deg i) u) y := by
                  rintro _ rfl _; rw [map_smul, hev_smul]
                exact hc _ (Function.update_of_ne hi _ deg) _ }
          change _ = evalWCG' G ℓ _ ((hx i) ▸ (x.val i).2)
          simpa only [gCoord, hi, hlt, ↓reduceDIte, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
            using hl
        · have hl := hlin
            { toFun := fun u ↦ evalWCG' G ℓ ((by rw [Function.update_of_ne hi] :
                  Function.update deg r (deg r - 1) i = deg i).symm ▸ u)
                ((hx i) ▸ (x.val i).2)
              map_add' := fun u v ↦ by
                have hc : ∀ (k : ℕ) (hk : k = deg i) (y : NonDegTuple G k),
                    evalWCG' G ℓ (hk.symm ▸ (u + v)) y =
                    evalWCG' G ℓ (hk.symm ▸ u) y + evalWCG' G ℓ (hk.symm ▸ v) y := by
                  rintro _ rfl _; exact hev_add u v _
                exact hc _ (Function.update_of_ne hi _ deg) _
              map_smul' := fun c u ↦ by
                have hc : ∀ (k : ℕ) (hk : k = deg i) (y : NonDegTuple G k),
                    evalWCG' G ℓ (hk.symm ▸ (c • u)) y =
                    c • evalWCG' G ℓ (hk.symm ▸ u) y := by
                  rintro _ rfl _; exact hev_smul c u _
                exact hc _ (Function.update_of_ne hi _ deg) _ }
          change _ = evalWCG' G ℓ _ ((hx i) ▸ (x.val i).2)
          simpa only [gCoord, hi, hlt, ↓reduceDIte, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
            using hl
    · rw [dite_eq_right hx]
      refine Finset.sum_eq_zero fun ι _ ↦ ?_
      rw [show ∀ (c : ZMod ℓ) (f : WreathCB G ℓ m), (c • f).hom vx = c • f.hom vx from
        fun _ _ ↦ rfl]
      change _ • (powCochain G ℓ (Function.update deg r (deg r - 1))
        (sum_update_nat_sub_one deg hdeg r hr) _).hom (Finsupp.single x (1 : ZMod ℓ)) = 0
      rw [powCochain_apply_single, dite_eq_right hx, smul_zero]
  · simp [hr]

private def teleState {m : ℕ} (deg : ZMod ℓ → ℕ) (hdeg : ∑ i, deg i = m)
    (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) (k : ℕ) : WreathCB G ℓ m :=
  powCochain G ℓ deg hdeg fun i ↦ if i.val < k then wreathPiH G ℓ (deg i) (f i) else f i

private lemma sum_teleState_sub {m : ℕ} (deg : ZMod ℓ → ℕ) (hdeg : ∑ i, deg i = m)
    (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) :
    (∑ r : ZMod ℓ, powCochain G ℓ deg hdeg fun i ↦
        if i = r then f i - wreathPiH G ℓ (deg i) (f i)
        else if i.val < r.val then wreathPiH G ℓ (deg i) (f i)
        else f i) =
      powCochain G ℓ deg hdeg f -
        powCochain G ℓ deg hdeg (fun i ↦ wreathPiH G ℓ (deg i) (f i)) := by
  have hstep : ∀ r : ZMod ℓ,
      (powCochain G ℓ deg hdeg fun i ↦
        if i = r then f i - wreathPiH G ℓ (deg i) (f i)
        else if i.val < r.val then wreathPiH G ℓ (deg i) (f i)
        else f i) = teleState G ℓ deg hdeg f r.val - teleState G ℓ deg hdeg f (r.val + 1) := by
    intro r
    let base : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i) := fun i ↦
      if i.val < r.val then wreathPiH G ℓ (deg i) (f i) else f i
    have h1 : (fun i ↦ if i = r then f i - wreathPiH G ℓ (deg i) (f i)
        else if i.val < r.val then wreathPiH G ℓ (deg i) (f i) else f i) =
        Function.update base r (f r - wreathPiH G ℓ (deg r) (f r)) := by
      funext i; by_cases hi : i = r
      · subst hi; simp [Function.update_self]
      · simp [base, hi]
    have h2 : Function.update base r (f r) = base := by
      funext i; by_cases hi : i = r
      · subst hi; simp [base]
      · simp [Function.update_of_ne hi]
    have h3 : Function.update base r (wreathPiH G ℓ (deg r) (f r)) =
        fun i ↦ if i.val < r.val + 1 then wreathPiH G ℓ (deg i) (f i) else f i := by
      funext i; by_cases hi : i = r
      · subst hi; simp [Function.update_self]
      · have hne : i.val ≠ r.val := fun hv ↦ hi (ZMod.val_injective ℓ hv)
        have hiff : i.val < r.val + 1 ↔ i.val < r.val := by omega
        simp [base, Function.update_of_ne hi, hiff]
    rw [h1, powCochain_update_sub, h2, h3]; rfl
  rw [Finset.sum_congr rfl fun r _ ↦ hstep r]
  have hbij : ∑ r : ZMod ℓ, (teleState G ℓ deg hdeg f r.val -
        teleState G ℓ deg hdeg f (r.val + 1)) =
      ∑ k ∈ Finset.range ℓ, (teleState G ℓ deg hdeg f k - teleState G ℓ deg hdeg f (k + 1)) := by
    refine Finset.sum_nbij' (fun r ↦ r.val) (fun k ↦ (k : ZMod ℓ))
      (fun r _ ↦ Finset.mem_range.mpr (ZMod.val_lt r)) (fun _ _ ↦ Finset.mem_univ _)
      (fun r _ ↦ ZMod.natCast_zmod_val r)
      (fun k hk ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)) (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_range_sub']
  refine congrArg₂ (· - ·) ?_ ?_
  · exact congrArg (powCochain G ℓ deg hdeg) (funext fun i ↦ ite_eq_right (Nat.not_lt_zero _))
  · exact congrArg (powCochain G ℓ deg hdeg) (funext fun i ↦ ite_eq_left (ZMod.val_lt i))

private lemma wreathProjAcyclic_eq_sub_allHarm (m : ℕ) (x : WreathCB G ℓ m) :
    wreathProjPred G ℓ m (isAcyclicIdx G ℓ) x =
      x - wreathProjPred G ℓ m (isAllHarmIdx G ℓ) x := by
  classical
  have h : wreathProjPred G ℓ m (isAcyclicIdx G ℓ) =
      LinearMap.id - wreathProjPred G ℓ m (isAllHarmIdx G ℓ) :=
    (wreathPowBasis G ℓ m).ext fun p ↦ by
      simp only [LinearMap.sub_apply, LinearMap.id_apply, wreathPowBasis_apply,
        wreathProjPred_powBasisVec]
      by_cases ha : isAllHarmIdx G ℓ p
      · rw [ite_eq_right ((isAcyclicIdx_iff G ℓ p).not.mpr (not_not.mpr ha)),
          ite_eq_left ha, sub_self]
      · rw [ite_eq_left ((isAcyclicIdx_iff G ℓ p).mpr ha), ite_eq_right ha, sub_zero]
  exact LinearMap.congr_fun h x

/-- **Contractibility of the Acyclic Summand in Degree `0`**:
`wreathBaseHomotopy 0 (wreathDB 0 F) = wreathProjPred 0 isAcyclicIdx F`. -/
theorem wreathBaseHomotopy_contract_zero (F : WreathCB G ℓ 0) :
    wreathBaseHomotopy G ℓ 0 (wreathDB G ℓ 0 F) = wreathProjPred G ℓ 0 (isAcyclicIdx G ℓ) F := by
  classical
  rw [wreathProjAcyclic_eq_sub_allHarm G ℓ 0]
  have hmain : (wreathBaseHomotopy G ℓ 0).comp (wreathDB G ℓ 0) =
      LinearMap.id - wreathProjPred G ℓ 0 (isAllHarmIdx G ℓ) :=
    (wreathPowBasis G ℓ 0).ext fun p ↦ by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        wreathPowBasis_apply]
      rw [wreathPowBasisVec_def, wreathDB_powCochain, map_sum, wreathProjAllHarm_powCochain]
      have hd0 : ∀ i : ZMod ℓ, p.1.1 i = 0 := fun i ↦
        Finset.sum_eq_zero_iff.mp p.1.2 i (Finset.mem_univ i)
      rw [← sum_teleState_sub G ℓ p.1.1 p.1.2 (fun i ↦ wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_zsmul, wreathBaseHomotopy_powCochain, Finset.sum_eq_single r]
      · unfold baseHomotopyTerm
        have hr_pos : 0 < Function.update p.1.1 r (p.1.1 r + 1) r := by simp
        rw [dite_eq_left hr_pos, ← mul_zsmul]
        have hpref : prefixDegSum (Function.update p.1.1 r (p.1.1 r + 1)) r =
            prefixDegSum p.1.1 r := by
          simp_rw [prefixDegSum_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hlt
          · exact Function.update_of_ne (fun h ↦ by subst h; exact lt_irrefl _ hlt) _ _
          · rfl
        rw [hpref, ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow, one_zsmul]
        have hdeg_eq : Function.update (Function.update p.1.1 r (p.1.1 r + 1)) r
            (Function.update p.1.1 r (p.1.1 r + 1) r - 1) = p.1.1 := by
          funext i; by_cases hi : i = r <;> simp [hi]
        have hstep : ∀ (d' : ZMod ℓ → ℕ) (hd' : d' = p.1.1) (hsum : ∑ i, d' i = 0)
            (g : ∀ i : ZMod ℓ, WreathCG G ℓ (d' i))
            (_hg : ∀ i : ZMod ℓ, (congrFun hd' i ▸ g i : WreathCG G ℓ (p.1.1 i)) =
              if i = r then wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i) -
                  wreathPiH G ℓ (p.1.1 i) (wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i))
              else if i.val < r.val then
                wreathPiH G ℓ (p.1.1 i) (wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i))
              else wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i)),
            powCochain G ℓ d' hsum g =
              powCochain G ℓ p.1.1 p.1.2 (fun i ↦
                if i = r then wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i) -
                    wreathPiH G ℓ (p.1.1 i) (wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i))
                else if i.val < r.val then
                  wreathPiH G ℓ (p.1.1 i) (wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i))
                else wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i)) := by
          rintro _ rfl _ g hg; exact congrArg (powCochain G ℓ p.1.1 p.1.2) (funext hg)
        refine hstep _ hdeg_eq _ _ fun i ↦ ?_
        by_cases hi : i = r
        · subst hi; simp only [↓reduceDIte, ↓reduceIte]
          have h0 : p.1.1 i = 0 := hd0 i
          have hcc : ∀ (a b c d : ℕ) (h1 : a = b) (h2 : a = c) (h3 : b + 1 = d)
              (h4 : d = c + 1) (_h5 : c = 0) (u : WreathCG G ℓ c),
              (h2 ▸ (h1.symm ▸ wreathSG G ℓ b (h3.symm ▸ (h4.symm ▸ wreathDG G ℓ c u))) :
                WreathCG G ℓ c) = u - wreathPiH G ℓ c u := by
            rintro _ _ _ _ rfl rfl rfl _ rfl u; exact wreathSG_dG_zero G ℓ u
          exact hcc _ _ (p.1.1 i) _ (Function.update_self i _ _) _ (Nat.sub_add_cancel hr_pos)
            (Function.update_self i _ p.1.1) h0 _
        · by_cases hlt : i.val < r.val
          · simp only [hi, hlt, ↓reduceDIte, ↓reduceIte]
            have hc : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (h3 : a = c) (u : WreathCG G ℓ c),
                (h3 ▸ (h1.symm ▸ wreathPiH G ℓ b (h2.symm ▸ u)) : WreathCG G ℓ c) =
                  wreathPiH G ℓ c u := by rintro _ _ _ rfl rfl _ _; rfl
            exact hc _ (Function.update p.1.1 r (p.1.1 r + 1) i) (p.1.1 i)
              (Function.update_of_ne hi _ _) (Function.update_of_ne hi _ _) _ _
          · simp only [hi, hlt, ↓reduceDIte, ↓reduceIte]
            have hc : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (h3 : a = c) (u : WreathCG G ℓ c),
                (h3 ▸ (h1.symm ▸ (h2.symm ▸ u)) : WreathCG G ℓ c) = u := by
              rintro _ _ _ rfl rfl _ _; rfl
            exact hc _ (Function.update p.1.1 r (p.1.1 r + 1) i) (p.1.1 i)
              (Function.update_of_ne hi _ _) (Function.update_of_ne hi _ _) _ _
      · intro i _ hne
        unfold baseHomotopyTerm
        have hi0 : ¬ 0 < Function.update p.1.1 r (p.1.1 r + 1) i := by
          rw [Function.update_of_ne hne, hd0 i]; exact lt_irrefl 0
        rw [dite_eq_right hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
  exact LinearMap.congr_fun hmain F

/-- **Contractibility of the Acyclic Summand in Degree `m + 1`**:
`wreathDB m (wreathBaseHomotopy m F) + wreathBaseHomotopy (m + 1) (wreathDB (m + 1) F) =
  wreathProjPred (m + 1) isAcyclicIdx F`. -/
theorem wreathBaseHomotopy_contract_succ (m : ℕ) (F : WreathCB G ℓ (m + 1)) :
    wreathDB G ℓ m (wreathBaseHomotopy G ℓ m F) +
        wreathBaseHomotopy G ℓ (m + 1) (wreathDB G ℓ (m + 1) F) =
      wreathProjPred G ℓ (m + 1) (isAcyclicIdx G ℓ) F := by
  classical
  rw [wreathProjAcyclic_eq_sub_allHarm G ℓ (m + 1)]
  suffices hmain : (wreathDB G ℓ m).comp (wreathBaseHomotopy G ℓ m) +
      (wreathBaseHomotopy G ℓ (m + 1)).comp (wreathDB G ℓ (m + 1)) =
      LinearMap.id - wreathProjPred G ℓ (m + 1) (isAllHarmIdx G ℓ) from
    LinearMap.congr_fun hmain F
  refine (wreathPowBasis G ℓ (m + 1)).ext fun p ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    wreathPowBasis_apply]
  rw [wreathPowBasisVec_def]
  rw [wreathBaseHomotopy_powCochain, map_sum, wreathDB_powCochain, map_sum,
    wreathProjAllHarm_powCochain, ← sum_teleState_sub G ℓ p.1.1 p.1.2]
  let fUpd (i : ZMod ℓ) : ∀ j : ZMod ℓ, WreathCG G ℓ (Function.update p.1.1 i (p.1.1 i + 1) j) :=
    fun j ↦ if hj : j = i then
      (by rw [hj, Function.update_self] :
        Function.update p.1.1 i (p.1.1 i + 1) j = p.1.1 i + 1).symm ▸
        wreathDG G ℓ (p.1.1 i) (wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i))
    else
      (by rw [Function.update_of_ne hj] :
        Function.update p.1.1 i (p.1.1 i + 1) j = p.1.1 j).symm ▸
        wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)
  -- Expand the second double sum and swap `∑ i, ∑ r` to `∑ r, ∑ i`!
  have hS2 : (∑ i : ZMod ℓ, wreathBaseHomotopy G ℓ (m + 1)
        (((-1 : ℤ) ^ prefixDegSum p.1.1 i) •
          powCochain G ℓ (Function.update p.1.1 i (p.1.1 i + 1))
            (sum_update_nat_add_one p.1.1 p.1.2 i) (fUpd i))) =
      ∑ r : ZMod ℓ, ∑ i : ZMod ℓ,
        ((-1 : ℤ) ^ prefixDegSum p.1.1 i) •
          baseHomotopyTerm G ℓ (Function.update p.1.1 i (p.1.1 i + 1))
            (sum_update_nat_add_one p.1.1 p.1.2 i) (fUpd i) r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, wreathBaseHomotopy_powCochain, Finset.smul_sum]
  rw [hS2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  -- Split the `r`-th contribution into `i = r`, `i < r` (both 0), and `r < i` (exact cancellation).
  let fDown (hr : 0 < p.1.1 r) (i : ZMod ℓ) :
      ∀ j : ZMod ℓ, WreathCG G ℓ (Function.update (Function.update p.1.1 r (p.1.1 r - 1)) i
        (Function.update p.1.1 r (p.1.1 r - 1) i + 1) j) :=
    fun j ↦ if hj : j = i then
      (by rw [hj, Function.update_self] :
        Function.update (Function.update p.1.1 r (p.1.1 r - 1)) i
          (Function.update p.1.1 r (p.1.1 r - 1) i + 1) j =
        Function.update p.1.1 r (p.1.1 r - 1) i + 1).symm ▸
        wreathDG G ℓ (Function.update p.1.1 r (p.1.1 r - 1) i)
          (if hi : i = r then
            (by rw [hi, Function.update_self] :
              Function.update p.1.1 r (p.1.1 r - 1) i = p.1.1 r - 1).symm ▸
              wreathSG G ℓ (p.1.1 r - 1) ((Nat.sub_add_cancel hr).symm ▸
                wreathAdaptedVec G ℓ (p.1.1 r) (p.2 r))
          else if i.val < r.val then
            (by rw [Function.update_of_ne hi] :
              Function.update p.1.1 r (p.1.1 r - 1) i = p.1.1 i).symm ▸
              wreathPiH G ℓ (p.1.1 i) (wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i))
          else
            (by rw [Function.update_of_ne hi] :
              Function.update p.1.1 r (p.1.1 r - 1) i = p.1.1 i).symm ▸
              wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i))
    else
      (by rw [Function.update_of_ne hj] :
        Function.update (Function.update p.1.1 r (p.1.1 r - 1)) i
          (Function.update p.1.1 r (p.1.1 r - 1) i + 1) j =
        Function.update p.1.1 r (p.1.1 r - 1) j).symm ▸
        (if hjr : j = r then
          (by rw [hjr, Function.update_self] :
            Function.update p.1.1 r (p.1.1 r - 1) j = p.1.1 r - 1).symm ▸
            wreathSG G ℓ (p.1.1 r - 1) ((Nat.sub_add_cancel hr).symm ▸
              wreathAdaptedVec G ℓ (p.1.1 r) (p.2 r))
        else if j.val < r.val then
          (by rw [Function.update_of_ne hjr] :
            Function.update p.1.1 r (p.1.1 r - 1) j = p.1.1 j).symm ▸
            wreathPiH G ℓ (p.1.1 j) (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j))
        else
          (by rw [Function.update_of_ne hjr] :
            Function.update p.1.1 r (p.1.1 r - 1) j = p.1.1 j).symm ▸
            wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j))
  have hS1_r : wreathDB G ℓ m (baseHomotopyTerm G ℓ p.1.1 p.1.2
        (fun j ↦ wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)) r) =
      ∑ i : ZMod ℓ, if hr : 0 < p.1.1 r then
        ((-1 : ℤ) ^ (prefixDegSum p.1.1 r +
          prefixDegSum (Function.update p.1.1 r (p.1.1 r - 1)) i)) •
          powCochain G ℓ
            (Function.update (Function.update p.1.1 r (p.1.1 r - 1)) i
              (Function.update p.1.1 r (p.1.1 r - 1) i + 1))
            (sum_update_nat_add_one _ (sum_update_nat_sub_one p.1.1 p.1.2 r hr) i)
            (fDown hr i)
      else 0 := by
    unfold baseHomotopyTerm
    by_cases hr : 0 < p.1.1 r
    · simp_rw [dite_eq_left hr]
      rw [map_zsmul, wreathDB_powCochain, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← mul_zsmul, ← pow_add]
    · simp [hr]
  rw [hS1_r, ← Finset.sum_add_distrib, Finset.sum_eq_single r]
  · -- Diagonal term `i = r`: `dG (sG f_r) + sG (dG f_r) = f_r - πH f_r`!
    have hdiag_S2 : ((-1 : ℤ) ^ prefixDegSum p.1.1 r) •
        baseHomotopyTerm G ℓ (Function.update p.1.1 r (p.1.1 r + 1))
          (sum_update_nat_add_one p.1.1 p.1.2 r) (fUpd r) r =
        powCochain G ℓ p.1.1 p.1.2 fun j ↦
          if j = r then wreathSG G ℓ (p.1.1 j) (wreathDG G ℓ (p.1.1 j)
              (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)))
          else if j.val < r.val then
            wreathPiH G ℓ (p.1.1 j) (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j))
          else wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j) := by
      unfold baseHomotopyTerm
      have hrp : 0 < Function.update p.1.1 r (p.1.1 r + 1) r := by simp
      rw [dite_eq_left hrp, ← mul_zsmul]
      have hpref :
          prefixDegSum (Function.update p.1.1 r (p.1.1 r + 1)) r = prefixDegSum p.1.1 r := by
        simp_rw [prefixDegSum_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hlt
        · exact Function.update_of_ne (fun h ↦ by subst h; exact lt_irrefl _ hlt) _ _
        · rfl
      rw [hpref, ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow, one_zsmul]
      have hdeg_eq : Function.update (Function.update p.1.1 r (p.1.1 r + 1)) r
          (Function.update p.1.1 r (p.1.1 r + 1) r - 1) = p.1.1 := by
        funext j; by_cases hj : j = r <;> simp [hj]
      have htr : ∀ (d' : ZMod ℓ → ℕ) (hd' : d' = p.1.1) (hsum : ∑ j, d' j = m + 1)
          (g : ∀ j, WreathCG G ℓ (d' j))
          (_hg : ∀ j, (congrFun hd' j ▸ g j : WreathCG G ℓ (p.1.1 j)) =
            if j = r then wreathSG G ℓ (p.1.1 j) (wreathDG G ℓ (p.1.1 j)
                (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)))
            else if j.val < r.val then
              wreathPiH G ℓ (p.1.1 j) (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j))
            else wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)),
          powCochain G ℓ d' hsum g = powCochain G ℓ p.1.1 p.1.2 (fun j ↦
            if j = r then wreathSG G ℓ (p.1.1 j) (wreathDG G ℓ (p.1.1 j)
                (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)))
            else if j.val < r.val then
              wreathPiH G ℓ (p.1.1 j) (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j))
            else wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)) := by
        rintro _ rfl _ g hg; exact congrArg (powCochain G ℓ p.1.1 p.1.2) (funext hg)
      refine htr _ hdeg_eq _ _ fun j ↦ ?_
      dsimp only [fUpd]
      by_cases hj : j = r
      · subst hj; simp only [↓reduceDIte, ↓reduceIte]
        have hc : ∀ (a b c d : ℕ) (h1 : a = b) (h2 : a = c) (h3 : b + 1 = d) (h4 : d = c + 1)
            (u : WreathCG G ℓ c),
            (h2 ▸ (h1.symm ▸ wreathSG G ℓ b (h3.symm ▸ (h4.symm ▸ wreathDG G ℓ c u))) :
              WreathCG G ℓ c) =
              wreathSG G ℓ c (wreathDG G ℓ c u) := by rintro _ _ _ _ rfl rfl rfl _ _; rfl
        exact hc _ _ (p.1.1 j) _ (Function.update_self j _ _) _ (Nat.sub_add_cancel hrp)
          (Function.update_self j _ p.1.1) _
      · by_cases hlt : j.val < r.val
        · simp only [hj, hlt, ↓reduceDIte, ↓reduceIte]
          have hc : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (h3 : a = c) (u : WreathCG G ℓ c),
              (h3 ▸ (h1.symm ▸ wreathPiH G ℓ b (h2.symm ▸ u)) : WreathCG G ℓ c) =
                wreathPiH G ℓ c u := by rintro _ _ _ rfl rfl _ _; rfl
          exact hc _ (Function.update p.1.1 r (p.1.1 r + 1) j) (p.1.1 j)
            (Function.update_of_ne hj _ _) (Function.update_of_ne hj _ _) _ _
        · simp only [hj, hlt, ↓reduceDIte, ↓reduceIte]
          have hc : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (h3 : a = c) (u : WreathCG G ℓ c),
              (h3 ▸ (h1.symm ▸ (h2.symm ▸ u)) : WreathCG G ℓ c) = u := by
            rintro _ _ _ rfl rfl _ _; rfl
          exact hc _ (Function.update p.1.1 r (p.1.1 r + 1) j) (p.1.1 j)
            (Function.update_of_ne hj _ _) (Function.update_of_ne hj _ _) _ _
    rw [hdiag_S2]
    rcases Nat.eq_zero_or_pos (p.1.1 r) with hr0 | hr_pos
    · rw [dite_eq_right (by omega : ¬ 0 < p.1.1 r), zero_add]
      refine congrArg (powCochain G ℓ p.1.1 p.1.2) (funext fun j ↦ ?_)
      by_cases hj : j = r
      · subst hj; simp only [↓reduceIte]
        have hstep : ∀ (d : ℕ) (_hd : d = 0) (u : WreathCG G ℓ d),
            wreathSG G ℓ d (wreathDG G ℓ d u) = u - wreathPiH G ℓ d u := by
          rintro _ rfl u; exact wreathSG_dG_zero G ℓ u
        exact hstep (p.1.1 j) hr0 _
      · simp [hj]
    · rw [dite_eq_left hr_pos]
      have hpref :
          prefixDegSum (Function.update p.1.1 r (p.1.1 r - 1)) r = prefixDegSum p.1.1 r := by
        simp_rw [prefixDegSum_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hlt
        · exact Function.update_of_ne (fun h ↦ by subst h; exact lt_irrefl _ hlt) _ _
        · rfl
      rw [hpref, ← two_mul, (even_two_mul _).neg_one_pow, one_zsmul]
      have hdeg_eq : Function.update (Function.update p.1.1 r (p.1.1 r - 1)) r
          (Function.update p.1.1 r (p.1.1 r - 1) r + 1) = p.1.1 := by
        funext j; by_cases hj : j = r
        · subst hj; simp; omega
        · simp [hj]
      let targetS1 : ∀ j : ZMod ℓ, WreathCG G ℓ (p.1.1 j) := fun j ↦
        if hj : j = r then hj.symm ▸ ((Nat.sub_add_cancel hr_pos) ▸ wreathDG G ℓ (p.1.1 r - 1)
            (wreathSG G ℓ (p.1.1 r - 1)
              ((Nat.sub_add_cancel hr_pos).symm ▸ wreathAdaptedVec G ℓ (p.1.1 r) (p.2 r))))
        else if j.val < r.val then
          wreathPiH G ℓ (p.1.1 j) (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j))
        else wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)
      have hdiag_S1 : powCochain G ℓ
            (Function.update (Function.update p.1.1 r (p.1.1 r - 1)) r
              (Function.update p.1.1 r (p.1.1 r - 1) r + 1))
            (sum_update_nat_add_one _ (sum_update_nat_sub_one p.1.1 p.1.2 r hr_pos) r)
            (fDown hr_pos r) =
          powCochain G ℓ p.1.1 p.1.2 targetS1 := by
        have htr : ∀ (d' : ZMod ℓ → ℕ) (hd' : d' = p.1.1) (hsum : ∑ j, d' j = m + 1)
            (g : ∀ j, WreathCG G ℓ (d' j))
            (_hg : ∀ j, (congrFun hd' j ▸ g j : WreathCG G ℓ (p.1.1 j)) = targetS1 j),
            powCochain G ℓ d' hsum g = powCochain G ℓ p.1.1 p.1.2 targetS1 := by
          rintro _ rfl _ g hg; exact congrArg (powCochain G ℓ p.1.1 p.1.2) (funext hg)
        refine htr _ hdeg_eq _ _ fun j ↦ ?_
        dsimp only [fDown, targetS1]
        by_cases hj : j = r
        · subst hj; simp only [↓reduceDIte]
          have hc : ∀ (a b c d : ℕ) (h1 : a = b + 1) (h2 : a = c) (h3 : b = d)
              (h4 : d + 1 = c) (u : WreathCG G ℓ c),
              (h2 ▸ (h1.symm ▸ wreathDG G ℓ b (h3.symm ▸ wreathSG G ℓ d (h4.symm ▸ u))) :
                WreathCG G ℓ c) =
                h4 ▸ wreathDG G ℓ d (wreathSG G ℓ d (h4.symm ▸ u)) := by
            rintro _ _ _ _ rfl rfl rfl _ _; rfl
          exact hc _ (Function.update p.1.1 j (p.1.1 j - 1) j) (p.1.1 j) (p.1.1 j - 1)
            (Function.update_self j _ _) _ (Function.update_self j _ _)
            (Nat.sub_add_cancel hr_pos) _
        · by_cases hlt : j.val < r.val
          · simp only [hj, hlt, ↓reduceDIte, ↓reduceIte]
            have hc : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (h3 : a = c) (u : WreathCG G ℓ c),
                (h3 ▸ (h1.symm ▸ (h2.symm ▸ wreathPiH G ℓ c u)) : WreathCG G ℓ c) =
                  wreathPiH G ℓ c u := by rintro _ _ _ rfl rfl _ _; rfl
            exact hc _ (Function.update p.1.1 r (p.1.1 r - 1) j) (p.1.1 j)
              (Function.update_of_ne hj _ _) (Function.update_of_ne hj _ _) _ _
          · simp only [hj, hlt, ↓reduceDIte, ↓reduceIte]
            have hc : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (h3 : a = c) (u : WreathCG G ℓ c),
                (h3 ▸ (h1.symm ▸ (h2.symm ▸ u)) : WreathCG G ℓ c) = u := by
              rintro _ _ _ rfl rfl _ _; rfl
            exact hc _ (Function.update p.1.1 r (p.1.1 r - 1) j) (p.1.1 j)
              (Function.update_of_ne hj _ _) (Function.update_of_ne hj _ _) _ _
      rw [hdiag_S1]
      let base : ∀ j : ZMod ℓ, WreathCG G ℓ (p.1.1 j) := fun j ↦
        if j.val < r.val then wreathPiH G ℓ (p.1.1 j) (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j))
        else wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)
      have hupd1 : targetS1 = Function.update base r ((Nat.sub_add_cancel hr_pos) ▸
          wreathDG G ℓ (p.1.1 r - 1) (wreathSG G ℓ (p.1.1 r - 1)
            ((Nat.sub_add_cancel hr_pos).symm ▸ wreathAdaptedVec G ℓ (p.1.1 r) (p.2 r)))) := by
        funext j; dsimp only [targetS1]; by_cases hj : j = r
        · subst hj; simp
        · simp [base, hj]
      have hupd2 : (fun j ↦ if j = r then wreathSG G ℓ (p.1.1 j) (wreathDG G ℓ (p.1.1 j)
              (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)))
          else if j.val < r.val then
            wreathPiH G ℓ (p.1.1 j) (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j))
          else wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)) =
          Function.update base r (wreathSG G ℓ (p.1.1 r) (wreathDG G ℓ (p.1.1 r)
            (wreathAdaptedVec G ℓ (p.1.1 r) (p.2 r)))) := by
        funext j; by_cases hj : j = r
        · subst hj; simp
        · simp [base, hj]
      have hupd3 : (fun j ↦ if j = r then wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j) -
            wreathPiH G ℓ (p.1.1 j) (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j))
          else if j.val < r.val then
            wreathPiH G ℓ (p.1.1 j) (wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j))
          else wreathAdaptedVec G ℓ (p.1.1 j) (p.2 j)) =
          Function.update base r (wreathAdaptedVec G ℓ (p.1.1 r) (p.2 r) -
            wreathPiH G ℓ (p.1.1 r) (wreathAdaptedVec G ℓ (p.1.1 r) (p.2 r))) := by
        funext j; by_cases hj : j = r
        · subst hj; simp
        · simp [base, hj]
      rw [hupd1, hupd2, hupd3, ← powCochain_update_add]
      congr 1; congr 1
      have hstep : ∀ (k d : ℕ) (hd : k = d + 1) (hd' : d + 1 = k) (u : WreathCG G ℓ k),
          (hd' ▸ wreathDG G ℓ d (wreathSG G ℓ d (hd ▸ u)) : WreathCG G ℓ k) +
            wreathSG G ℓ k (wreathDG G ℓ k u) = u - wreathPiH G ℓ k u := by
        rintro _ d rfl _ u; exact wreathDG_sG_add_sG_dG G ℓ d u
      exact hstep (p.1.1 r) (p.1.1 r - 1)
        (Nat.sub_add_cancel hr_pos).symm (Nat.sub_add_cancel hr_pos) _
  · -- Off-diagonal `i ≠ r`: zero for `i < r`, opposite signs for `r < i`!
    intro i _ hne
    rcases lt_or_gt_of_ne (fun hv ↦ hne (ZMod.val_injective ℓ hv)) with hlt | hgt
    · -- `i.val < r.val`: both `dG (πH f_i) = 0` and `πH (dG f_i) = 0`!
      have h1 : (if hr : 0 < p.1.1 r then
          ((-1 : ℤ) ^ (prefixDegSum p.1.1 r +
            prefixDegSum (Function.update p.1.1 r (p.1.1 r - 1)) i)) •
            powCochain G ℓ
              (Function.update (Function.update p.1.1 r (p.1.1 r - 1)) i
                (Function.update p.1.1 r (p.1.1 r - 1) i + 1))
              (sum_update_nat_add_one _ (sum_update_nat_sub_one p.1.1 p.1.2 r hr) i)
              (fDown hr i)
          else (0 : WreathCB G ℓ (m + 1))) = 0 := by
        split_ifs with hr
        · rw [powCochain_eq_zero_of_coord_zero G ℓ _ _ _ i (by
            dsimp only [fDown]
            simp only [↓reduceDIte, hne, hlt, ↓reduceIte]
            have hc : ∀ (a b c : ℕ) (h1 : a = b + 1) (h2 : b = c) (u : WreathCG G ℓ c),
                (h1.symm ▸ wreathDG G ℓ b (h2.symm ▸ wreathPiH G ℓ c u) : WreathCG G ℓ a) = 0 := by
              rintro _ _ _ rfl rfl u; exact wreathDG_piH G ℓ _ u
            exact hc _ _ _ (Function.update_self i _ _)
              (Function.update_of_ne hne _ _) _), smul_zero]
        · rfl
      have h2 : ((-1 : ℤ) ^ prefixDegSum p.1.1 i) •
          baseHomotopyTerm G ℓ (Function.update p.1.1 i (p.1.1 i + 1))
            (sum_update_nat_add_one p.1.1 p.1.2 i) (fUpd i) r = 0 := by
        unfold baseHomotopyTerm
        split_ifs with hr
        · rw [powCochain_eq_zero_of_coord_zero G ℓ _ _ _ i (by
            dsimp only [fUpd]
            simp only [hne, hlt, ↓reduceDIte, ↓reduceIte]
            have hc : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c + 1) (u : WreathCG G ℓ c),
                (h1.symm ▸ wreathPiH G ℓ b (h2.symm ▸ wreathDG G ℓ c u) : WreathCG G ℓ a) = 0 := by
              rintro _ _ _ rfl rfl u; exact wreathPiH_dG G ℓ _ u
            exact hc _ _ _ (Function.update_of_ne hne _ _)
              (Function.update_self i _ p.1.1) _), smul_zero, smul_zero]
        · rw [smul_zero]
      rw [h1, h2, add_zero]
    · -- `r.val < i.val`: opposite signs!
      by_cases hr : 0 < p.1.1 r
      · have hr' : 0 < Function.update p.1.1 i (p.1.1 i + 1) r := by
          rwa [Function.update_of_ne (Ne.symm hne)]
        rw [dite_eq_left hr]; unfold baseHomotopyTerm; rw [dite_eq_left hr', ← mul_zsmul, ← pow_add]
        have hdeg_eq :
            Function.update (Function.update p.1.1 r (p.1.1 r - 1)) i
              (Function.update p.1.1 r (p.1.1 r - 1) i + 1) =
            Function.update (Function.update p.1.1 i (p.1.1 i + 1)) r
              (Function.update p.1.1 i (p.1.1 i + 1) r - 1) := by
          funext j
          by_cases hj1 : j = r
          · subst hj1; simp [Ne.symm hne]
          · by_cases hj2 : j = i
            · subst hj2; simp [hne]
            · simp [hj1, hj2]
        let gRight : ∀ j : ZMod ℓ, WreathCG G ℓ
            (Function.update (Function.update p.1.1 i (p.1.1 i + 1)) r
              (Function.update p.1.1 i (p.1.1 i + 1) r - 1) j) :=
          fun j ↦ if hj : j = r then
            (by rw [hj, Function.update_self] :
              Function.update (Function.update p.1.1 i (p.1.1 i + 1)) r
                (Function.update p.1.1 i (p.1.1 i + 1) r - 1) j =
              Function.update p.1.1 i (p.1.1 i + 1) r - 1).symm ▸
              wreathSG G ℓ (Function.update p.1.1 i (p.1.1 i + 1) r - 1)
                ((Nat.sub_add_cancel hr').symm ▸ fUpd i r)
          else if j.val < r.val then
            (by rw [Function.update_of_ne hj] :
              Function.update (Function.update p.1.1 i (p.1.1 i + 1)) r
                (Function.update p.1.1 i (p.1.1 i + 1) r - 1) j =
              Function.update p.1.1 i (p.1.1 i + 1) j).symm ▸
              wreathPiH G ℓ (Function.update p.1.1 i (p.1.1 i + 1) j) (fUpd i j)
          else
            (by rw [Function.update_of_ne hj] :
              Function.update (Function.update p.1.1 i (p.1.1 i + 1)) r
                (Function.update p.1.1 i (p.1.1 i + 1) r - 1) j =
              Function.update p.1.1 i (p.1.1 i + 1) j).symm ▸ fUpd i j
        have hpc_eq : powCochain G ℓ
              (Function.update (Function.update p.1.1 r (p.1.1 r - 1)) i
                (Function.update p.1.1 r (p.1.1 r - 1) i + 1))
              (sum_update_nat_add_one _ (sum_update_nat_sub_one p.1.1 p.1.2 r hr) i)
              (fDown hr i) =
            powCochain G ℓ
              (Function.update (Function.update p.1.1 i (p.1.1 i + 1)) r
                (Function.update p.1.1 i (p.1.1 i + 1) r - 1))
              (sum_update_nat_sub_one _ (sum_update_nat_add_one p.1.1 p.1.2 i) r hr')
              gRight := by
          have htr : ∀ (d₁ d₂ : ZMod ℓ → ℕ) (hd : d₁ = d₂) (h1 : ∑ j, d₁ j = m + 1)
              (h2 : ∑ j, d₂ j = m + 1) (g₁ : ∀ j, WreathCG G ℓ (d₁ j))
              (g₂ : ∀ j, WreathCG G ℓ (d₂ j))
              (_hg : ∀ j, (congrFun hd j ▸ g₁ j : WreathCG G ℓ (d₂ j)) = g₂ j),
              powCochain G ℓ d₁ h1 g₁ = powCochain G ℓ d₂ h2 g₂ := by
            rintro _ _ rfl _ _ g₁ g₂ hg; exact congrArg (powCochain G ℓ _ _) (funext hg)
          refine htr _ _ hdeg_eq _ _ _ _ fun j ↦ ?_
          dsimp only [fDown, gRight, fUpd]
          by_cases hj1 : j = r
          · subst hj1
            have hne' : j ≠ i := Ne.symm hne
            simp only [hne', ↓reduceDIte]
            have hc : ∀ (a b c d e f : ℕ) (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : a = d)
                (h5 : c + 1 = p.1.1 j) (h6 : e + 1 = f) (h7 : f = p.1.1 j)
                (u : WreathCG G ℓ (p.1.1 j)),
                (h4 ▸ (h1.symm ▸ (h2.symm ▸ wreathSG G ℓ c (h5.symm ▸ u))) : WreathCG G ℓ d) =
                (h3.symm ▸ wreathSG G ℓ e (h6.symm ▸ (h7.symm ▸ u)) : WreathCG G ℓ d) := by
              rintro _ _ _ _ _ _ rfl rfl rfl rfl h5 h6 rfl u; rfl
            exact hc _ (Function.update p.1.1 j (p.1.1 j - 1) j) (p.1.1 j - 1) _
              (Function.update p.1.1 i (p.1.1 i + 1) j - 1)
              (Function.update p.1.1 i (p.1.1 i + 1) j)
              (Function.update_of_ne hne' _ _) (Function.update_self j _ _)
              (Function.update_self j _ _) (congrFun hdeg_eq j) (Nat.sub_add_cancel hr)
              (Nat.sub_add_cancel hr') (Function.update_of_ne hne' _ _) _
          · by_cases hj2 : j = i
            · subst hj2
              have hnotlt : ¬ j.val < r.val := Nat.not_lt.mpr (le_of_lt hgt)
              simp only [hj1, hnotlt, ↓reduceDIte, ↓reduceIte]
              have hc : ∀ (a b c d e : ℕ) (h1 : a = b + 1) (h2 : b = c) (h3 : d = e)
                  (h4 : e = c + 1) (h5 : a = d) (u : WreathCG G ℓ c),
                  (h5 ▸ (h1.symm ▸ wreathDG G ℓ b (h2.symm ▸ u)) : WreathCG G ℓ d) =
                  (h3.symm ▸ (h4.symm ▸ wreathDG G ℓ c u) : WreathCG G ℓ d) := by
                rintro _ _ _ _ _ rfl rfl rfl rfl _ _; rfl
              exact hc _ (Function.update p.1.1 r (p.1.1 r - 1) j) (p.1.1 j) _
                (Function.update p.1.1 j (p.1.1 j + 1) j) (Function.update_self j _ _)
                (Function.update_of_ne hj1 _ _) (Function.update_of_ne hj1 _ _)
                (Function.update_self j _ _) (congrFun hdeg_eq j) _
            · by_cases hlt' : j.val < r.val
              · simp only [hj1, hj2, hlt', ↓reduceDIte, ↓reduceIte]
                have hc : ∀ (a b c d e : ℕ) (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : e = c)
                    (h5 : a = d) (u : WreathCG G ℓ c),
                    (h5 ▸ (h1.symm ▸ (h2.symm ▸ wreathPiH G ℓ c u)) : WreathCG G ℓ d) =
                    (h3.symm ▸ wreathPiH G ℓ e (h4.symm ▸ u) : WreathCG G ℓ d) := by
                  rintro _ _ _ _ _ rfl rfl rfl rfl _ _; rfl
                exact hc _ (Function.update p.1.1 r (p.1.1 r - 1) j) (p.1.1 j) _
                  (Function.update p.1.1 i (p.1.1 i + 1) j) (Function.update_of_ne hj2 _ _)
                  (Function.update_of_ne hj1 _ _) (Function.update_of_ne hj1 _ _)
                  (Function.update_of_ne hj2 _ _) (congrFun hdeg_eq j) _
              · simp only [hj1, hj2, hlt', ↓reduceDIte, ↓reduceIte]
                have hc : ∀ (a b c d e : ℕ) (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : e = c)
                    (h5 : a = d) (u : WreathCG G ℓ c),
                    (h5 ▸ (h1.symm ▸ (h2.symm ▸ u)) : WreathCG G ℓ d) =
                    (h3.symm ▸ (h4.symm ▸ u) : WreathCG G ℓ d) := by
                  rintro _ _ _ _ _ rfl rfl rfl rfl _ _; rfl
                exact hc _ (Function.update p.1.1 r (p.1.1 r - 1) j) (p.1.1 j) _
                  (Function.update p.1.1 i (p.1.1 i + 1) j) (Function.update_of_ne hj2 _ _)
                  (Function.update_of_ne hj1 _ _) (Function.update_of_ne hj1 _ _)
                  (Function.update_of_ne hj2 _ _) (congrFun hdeg_eq j) _
        change _ + _ • powCochain G ℓ _ _ gRight = 0
        rw [hpc_eq, ← add_zsmul]
        have hp1 :
            prefixDegSum (Function.update p.1.1 i (p.1.1 i + 1)) r = prefixDegSum p.1.1 r := by
          simp_rw [prefixDegSum_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · exact Function.update_of_ne (fun h ↦ by rw [h] at hj; omega) _ _
          · rfl
        have hp2 : prefixDegSum p.1.1 i =
            prefixDegSum (Function.update p.1.1 r (p.1.1 r - 1)) i + 1 := by
          simp_rw [prefixDegSum_eq]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          have hrest : ∑ j ∈ Finset.univ.erase r, (if j.val < i.val then p.1.1 j else 0) =
              ∑ j ∈ Finset.univ.erase r,
                (if j.val < i.val then Function.update p.1.1 r (p.1.1 r - 1) j else 0) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest, ite_eq_left hgt, ite_eq_left hgt, Function.update_self]; omega
        rw [hp1, hp2]
        have hsum0 : (-1 : ℤ) ^ (prefixDegSum p.1.1 r +
              prefixDegSum (Function.update p.1.1 r (p.1.1 r - 1)) i) +
            (-1 : ℤ) ^ (prefixDegSum (Function.update p.1.1 r (p.1.1 r - 1)) i + 1 +
              prefixDegSum p.1.1 r) = 0 := by
          rw [show prefixDegSum (Function.update p.1.1 r (p.1.1 r - 1)) i + 1 +
              prefixDegSum p.1.1 r =
            (prefixDegSum p.1.1 r + prefixDegSum (Function.update p.1.1 r (p.1.1 r - 1)) i) + 1
            by omega, pow_succ]; ring
        rw [hsum0, zero_zsmul]
      · have hr' : ¬ 0 < Function.update p.1.1 i (p.1.1 i + 1) r := by
          rwa [Function.update_of_ne (Ne.symm hne)]
        rw [dite_eq_right hr]; unfold baseHomotopyTerm; rw [dite_eq_right hr', smul_zero, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `wreathBaseHomotopy` preserves the acyclic summand `K_B`. -/
theorem wreathBaseHomotopy_maps_to_acyclic (m : ℕ) (F : WreathCB G ℓ (m + 1)) :
    wreathProjPred G ℓ m (isAcyclicIdx G ℓ) (wreathBaseHomotopy G ℓ m F) =
      wreathBaseHomotopy G ℓ m F := by
  classical
  rw [wreathProjAcyclic_eq_sub_allHarm G ℓ m, sub_eq_self]
  have hmain : (wreathProjPred G ℓ m (isAllHarmIdx G ℓ)).comp (wreathBaseHomotopy G ℓ m) = 0 :=
    (wreathPowBasis G ℓ (m + 1)).ext fun p ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, wreathPowBasis_apply]
      rw [wreathPowBasisVec_def, wreathBaseHomotopy_powCochain, map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      unfold baseHomotopyTerm
      split_ifs with hr
      · rw [map_zsmul, wreathProjAllHarm_powCochain]
        rw [powCochain_eq_zero_of_coord_zero G ℓ _ _ _ r (by
          simp only [↓reduceDIte]
          have hc : ∀ (a b : ℕ) (h : a = b) (u : WreathCG G ℓ (b + 1)),
              wreathPiH G ℓ a (h.symm ▸ wreathSG G ℓ b u) = 0 := by
            rintro _ _ rfl u; exact wreathPiH_sG G ℓ _ u
          exact hc _ _ (Function.update_self r _ p.1.1) _), smul_zero]
      · exact map_zero _
  exact LinearMap.congr_fun hmain F


end TelescopingContraction

end PaperLib.Algebra.KTheory.QuillenFiniteField
