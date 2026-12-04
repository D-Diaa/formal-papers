/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.Resolution
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring
public import TauCeti.Algebra.Homology.Monoidal.Cup

import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.FinCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.Algebra.Homology.Monoidal.Tensor.Cochain
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution

/-!
# Resolution-Independent Group Cohomology Cup Products via Diagonal Comparison

This module proves that the algebraic cup product `groupCohomology.trivialCup` on group cohomology
with trivial coefficients can be computed from *any* projective resolution `P` of
`Rep.trivial k G k` equipped with an augmentation-preserving chain diagonal
`D : P.complex ⟶ HomologicalComplex.tensorObj P.complex P.complex`:

1. **Contractibility of `barComplex ⊗ barComplex`**:
   - Constructs an explicit `k`-linear contracting homotopy on `Rep.barComplex k G` and lifts it
     to an explicit `k`-linear contracting homotopy on
     `HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)`, proving exactness
     in all positive degrees and at degree `0` against `barTensorAug k G`.
   - Constructs chain homotopies between augmentation-agreeing chain maps out of any projective
     chain complex (`exists_homotopy_of_exact_aug`).
2. **Bar Alexander–Whitney Diagonal & Universal Comparison Theorem**:
   - Constructs `barDiagonal k G`, verifies that `TauCeti.ChainComplex.cup` along `barDiagonal k G`
     agrees with `groupCohomology.trivialCup k G` (`cup_barDiagonal_eq_trivialCup`), and deduces
     the universal comparison theorems `groupCohomologyIso_trivialCup_eq_cup` and
     `groupCohomologyIso_zero_unit`.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapters I and V.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Rep TauCeti
open scoped TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

universe u

/-! ### 1. Exact Lifting, Bar Contraction, and Acyclicity of `barComplex ⊗ barComplex` -/

section BarTensorAcyclic

private def liftOfExact {C : Type*} [Category* C] [Abelian C]
    {S : ShortComplex C} (hS : S.Exact) {W : C} [Projective W]
    (u : W ⟶ S.X₂) (hu : u ≫ S.g = 0) :
    (v : W ⟶ S.X₁) ×' v ≫ S.f = u :=
  have : Epi S.toCycles := hS.epi_toCycles
  ⟨Projective.factorThru (S.liftCycles u hu) S.toCycles, by
    rw [← S.toCycles_i, ← Category.assoc, Projective.factorThru_comp, S.liftCycles_i]⟩

/-- Build a chain homotopy `Homotopy f₁ f₂` between chain maps `P ⟶ Q` when `P` has projective
terms, `Q` is exact in positive degrees and at `0` with augmentation `ε : Q.X 0 ⟶ T`, and
`f₁.f 0 ≫ ε = f₂.f 0 ≫ ε`. -/
theorem exists_homotopy_of_exact_aug {C : Type*} [Category* C] [Abelian C]
    {P Q : ChainComplex C ℕ} [∀ n, Projective (P.X n)] {T : C} (ε : Q.X 0 ⟶ T)
    (hdε : Q.d 1 0 ≫ ε = 0)
    (hEx0 : (ShortComplex.mk (Q.d 1 0) ε hdε).Exact)
    (hExSucc : ∀ n : ℕ, (ShortComplex.mk (Q.d (n + 2) (n + 1)) (Q.d (n + 1) n)
      (Q.d_comp_d _ _ _)).Exact)
    {f₁ f₂ : P ⟶ Q} (h0 : f₁.f 0 ≫ ε = f₂.f 0 ≫ ε) :
    Nonempty (Homotopy f₁ f₂) := by
  let e : P ⟶ Q := f₁ - f₂
  have he0 : e.f 0 ≫ ε = 0 := by
    change (f₁.f 0 - f₂.f 0) ≫ ε = 0; rw [Preadditive.sub_comp, h0, sub_self]
  let l0 := liftOfExact hEx0 (e.f 0) he0
  have hs0 : l0.1 ≫ Q.d 1 0 = e.f 0 := l0.2
  have he1_ker : (e.f 1 - P.d 1 0 ≫ l0.1) ≫ Q.d 1 0 = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hs0, e.comm 1 0, sub_self]
  let l1 := liftOfExact (hExSucc 0) (e.f 1 - P.d 1 0 ≫ l0.1) he1_ker
  have hs1' : e.f 1 = P.d 1 0 ≫ l0.1 + l1.1 ≫ Q.d 2 1 := by rw [l1.2, add_sub_cancel]
  refine ⟨(Homotopy.equivSubZero (f := f₁) (g := f₂)).symm ?_⟩
  refine Homotopy.mkInductive e l0.1 (by simpa using hs0.symm) l1.1 (by simpa using hs1')
    fun n ⟨_, hprev, hcomm⟩ ↦ ?_
  have hker : (e.f (n + 2) - P.d (n + 2) (n + 1) ≫ hprev) ≫ Q.d (n + 2) (n + 1) = 0 := by
    rw [Preadditive.sub_comp, Category.assoc]
    have hmul := congrArg (P.d (n + 2) (n + 1) ≫ ·) hcomm
    rw [Preadditive.comp_add, ← Category.assoc, P.d_comp_d (n + 2) (n + 1) n, zero_comp,
      zero_add] at hmul
    rw [← hmul, e.comm (n + 2) (n + 1), sub_self]
  let lnext := liftOfExact (hExSucc (n + 1)) (e.f (n + 2) - P.d (n + 2) (n + 1) ≫ hprev) hker
  exact ⟨lnext.1, by rw [lnext.2, add_sub_cancel]⟩

variable {k G : Type u} [CommRing k] [Group G]

variable (k G) in
/-- Standard free generator `[g]` of `(Rep.barComplex k G).X n = Rep.free k G (Fin n → G)`. -/
def barGen {n : ℕ} (g : Fin n → G) : (Rep.barComplex k G).X n :=
  Finsupp.single g (MonoidAlgebra.single (1 : G) (1 : k))

variable (k G) in
/-- Left `G`-translate `h • [g]` in `(Rep.barComplex k G).X n`. -/
def barCell {n : ℕ} (h : G) (g : Fin n → G) : (Rep.barComplex k G).X n :=
  Finsupp.single g (MonoidAlgebra.single h (1 : k))

@[simp]
theorem barCell_one {n : ℕ} (g : Fin n → G) : barCell k G 1 g = barGen k G g := by rfl

variable (k G) in
/-- Augmentation `(Rep.barComplex k G).X 0 ⟶ Rep.trivial k G k`. -/
private def barAug : (Rep.barComplex k G).X 0 ⟶ Rep.trivial k G k :=
  (Rep.barResolution k G).π.f 0

private lemma bar_d_comp_barAug :
    (Rep.barComplex k G).d 1 0 ≫ barAug k G = 0 :=
  (Rep.barResolution k G).complex_d_comp_π_f_zero

private lemma barCell_eq_ρ_barGen {n : ℕ} (h : G) (g : Fin n → G) :
    barCell k G h g = ((Rep.barComplex k G).X n).ρ h (barGen k G g) := by
  change Finsupp.single g (MonoidAlgebra.single h (1 : k)) =
    Representation.free k G (Fin n → G) h (Finsupp.single g (MonoidAlgebra.single 1 1))
  simp [Representation.free, Representation.ofMulAction_single, smul_eq_mul]

private lemma bar_d_barCell {n : ℕ} (h : G) (g : Fin (n + 1) → G) :
    ((Rep.barComplex k G).d (n + 1) n).hom (barCell k G h g) =
      barCell k G (h * g 0) (fun i ↦ g i.succ) +
        ∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) •
          barCell k G h (Fin.contractNth j (· * ·) g) := by
  rw [barCell_eq_ρ_barGen, Rep.barComplex.d_def, Rep.hom_comm_apply]
  dsimp only [barGen]
  rw [Rep.barComplex.d_single, map_add, map_sum]
  congr 1
  · change Representation.free k G (Fin n → G) h
      (Finsupp.single (fun i ↦ g i.succ) (MonoidAlgebra.single (g 0) 1)) = _
    simp [barCell, Representation.free, Representation.ofMulAction_single, smul_eq_mul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Representation.free k G (Fin n → G) h
      (Finsupp.single (Fin.contractNth j (· * ·) g)
        (MonoidAlgebra.single 1 ((-1 : k) ^ (j.val + 1)))) = _
    simp [barCell, Representation.free, Representation.ofMulAction_single, smul_eq_mul]

variable (k G) in
private def barUnit : k →ₗ[k] (Rep.barComplex k G).X 0 :=
  LinearMap.toSpanSingleton k _ (barGen k G Fin.elim0)

variable (k G) in
private def barContract (n : ℕ) :
    (Rep.barComplex k G).X n →ₗ[k] (Rep.barComplex k G).X (n + 1) :=
  Finsupp.lsum k fun g : Fin n → G ↦
    (Finsupp.lsum k fun h : G ↦
      LinearMap.toSpanSingleton k _ (barGen k G (Fin.cons h g))).comp
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private lemma barContract_barCell (n : ℕ) (h : G) (g : Fin n → G) :
    barContract k G n (barCell k G h g) = barGen k G (Fin.cons h g) := by
  simp only [barContract, barCell, Finsupp.lsum_single, LinearMap.comp_apply,
    LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    LinearMap.toSpanSingleton_apply, one_smul]

private lemma barAug_barCell (h : G) (g : Fin 0 → G) :
    (barAug k G).hom (barCell k G h g) = (1 : k) := by
  have hg : g = Fin.elim0 := Subsingleton.elim _ _
  subst hg
  have hρ : (barAug k G).hom (barCell k G h Fin.elim0) =
      (barAug k G).hom (barGen k G Fin.elim0) := by
    rw [barCell_eq_ρ_barGen, Rep.hom_comm_apply]
    rfl
  rw [hρ]
  change (Rep.standardComplex.ε k G).hom
    ((Rep.diagonalSuccIsoFree k G 0).inv.hom
      (Finsupp.single Fin.elim0 (MonoidAlgebra.single (1 : G) (1 : k)))) = 1
  have hstep : (Rep.diagonalSuccIsoFree k G 0).inv.hom
      (Finsupp.single Fin.elim0 (MonoidAlgebra.single (1 : G) (1 : k))) =
      MonoidAlgebra.single ((Action.diagonalSuccIsoTensorTrivial G 0).inv.hom.hom
        ((1 : G), (Fin.elim0 : Fin 0 → G))) (1 : k) := by
    simp only [Rep.diagonalSuccIsoFree, Rep.diagonalSuccIsoTensorTrivial, Iso.trans_inv,
      Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    have step1 : ((Rep.leftRegularTensorTrivialIsoFree k G (Fin 0 → G)).inv).hom
        (Finsupp.single Fin.elim0 (MonoidAlgebra.single (1 : G) (1 : k))) =
        MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k]
          MonoidAlgebra.single (Fin.elim0 : Fin 0 → G) (1 : k) :=
      Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single Fin.elim0 1 1
    rw [step1]
    simp only [Rep.linearizationOfMulActionIso, Rep.linearizationTrivialIso,
      Representation.linearizeOfMulActionIso, Action.tensorObj_V, Rep.tensor_V, Rep.tensor_ρ,
      Representation.linearizeTrivialIso]
    have key₁ := Representation.linearizeMap_single (k := k)
      (Action.diagonalSuccIsoTensorTrivial G 0).inv ((1 : G), (Fin.elim0 : Fin 0 → G))
      ((1 : k) * (1 : k))
    have key₂ := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
      (X := Action.leftRegular G) (Y := Action.trivial G (Fin 0 → G))
      (1 : G) (Fin.elim0 : Fin 0 → G) (1 : k) (1 : k)
    exact ((congrArg (fun z ↦ (Representation.linearizeMap
      (Action.diagonalSuccIsoTensorTrivial G 0).inv) z) key₂).trans key₁).trans (by simp)
  rw [hstep]
  simp [Rep.standardComplex.ε]

private lemma bar_ext_cell {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
    {L₁ L₂ : (Rep.barComplex k G).X n →ₗ[k] V}
    (h : ∀ (a : G) (g : Fin n → G), L₁ (barCell k G a g) = L₂ (barCell k G a g)) :
    L₁ = L₂ := by
  refine Finsupp.lhom_ext' fun g ↦ MonoidAlgebra.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
  exact h a g

private lemma bar_contract_zero (x : (Rep.barComplex k G).X 0) :
    ((Rep.barComplex k G).d 1 0).hom (barContract k G 0 x) +
      barUnit k G ((barAug k G).hom x) = x := by
  have hlin : ((((Rep.barComplex k G).d 1 0).hom.toLinearMap.comp (barContract k G 0)) +
      (barUnit k G).comp (barAug k G).hom.toLinearMap) = LinearMap.id := by
    refine bar_ext_cell fun a g ↦ ?_
    have hg : g = Fin.elim0 := Subsingleton.elim _ _
    subst hg
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      Representation.IntertwiningMap.coe_toLinearMap]
    rw [barContract_barCell, barAug_barCell]
    simp only [barUnit, LinearMap.toSpanSingleton_apply, one_smul]
    have h1 : barGen k G (Fin.cons a Fin.elim0) = barCell k G 1 (Fin.cons a Fin.elim0) := rfl
    rw [h1, bar_d_barCell]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, one_mul, Fin.cons_zero]
    have hsub1 : (fun i : Fin 0 ↦ (Fin.cons a Fin.elim0 : Fin 1 → G) i.succ) = Fin.elim0 :=
      funext fun i ↦ Fin.elim0 i
    have hsub2 : Fin.contractNth (0 : Fin 1) (· * ·) (Fin.cons a Fin.elim0 : Fin 1 → G) =
        Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rw [hsub1, hsub2]
    change barCell k G a Fin.elim0 + -barGen k G Fin.elim0 + barGen k G Fin.elim0 =
      barCell k G a Fin.elim0
    abel
  exact LinearMap.congr_fun hlin x

private lemma bar_contract_succ (n : ℕ) (x : (Rep.barComplex k G).X (n + 1)) :
    ((Rep.barComplex k G).d (n + 2) (n + 1)).hom (barContract k G (n + 1) x) +
      barContract k G n (((Rep.barComplex k G).d (n + 1) n).hom x) = x := by
  have hlin : ((((Rep.barComplex k G).d (n + 2) (n + 1)).hom.toLinearMap.comp
      (barContract k G (n + 1))) +
      (barContract k G n).comp ((Rep.barComplex k G).d (n + 1) n).hom.toLinearMap) =
      LinearMap.id := by
    refine bar_ext_cell fun a g ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      Representation.IntertwiningMap.coe_toLinearMap]
    rw [barContract_barCell, bar_d_barCell, map_add, map_sum, barContract_barCell]
    have hsum_c : ∑ j : Fin (n + 1), barContract k G n
        ((-1 : k) ^ (j.val + 1) • barCell k G a (Fin.contractNth j (· * ·) g)) =
        ∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) •
          barGen k G (Fin.cons a (Fin.contractNth j (· * ·) g)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, barContract_barCell]
    rw [hsum_c]
    have h1 : barGen k G (Fin.cons a g) = barCell k G 1 (Fin.cons a g) := rfl
    rw [h1, bar_d_barCell]
    rw [Fin.sum_univ_succ]
    simp only [one_mul, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, zero_add,
      pow_one, neg_smul, one_smul, Fin.val_succ]
    have h0 : Fin.contractNth (0 : Fin (n + 2)) (· * ·) (Fin.cons a g) =
        Fin.cons (a * g 0) (fun i : Fin n ↦ g i.succ) := by
      ext i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.contractNth_apply_of_eq (0 : Fin (n + 2)) (· * ·) (Fin.cons a g) (0 : Fin (n + 1))
          rfl]
        rfl
      | succ j =>
        rw [Fin.contractNth_apply_of_gt (0 : Fin (n + 2)) (· * ·) (Fin.cons a g) j.succ
          (Nat.succ_pos _)]
        rfl
    have hsucc : ∀ j : Fin (n + 1),
        Fin.contractNth j.succ (· * ·) (Fin.cons a g) =
          Fin.cons a (Fin.contractNth j (· * ·) g) := fun j ↦ by
      ext i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.contractNth_apply_of_lt j.succ (· * ·) (Fin.cons a g) (0 : Fin (n + 1))
          (Nat.succ_pos _)]
        rfl
      | succ l =>
        rcases lt_trichotomy (l : ℕ) (j : ℕ) with hlt | heq | hgt
        · rw [Fin.contractNth_apply_of_lt j.succ (· * ·) (Fin.cons a g) l.succ
            (Nat.succ_lt_succ hlt), show l.succ.castSucc = l.castSucc.succ from rfl,
            Fin.cons_succ, Fin.cons_succ, Fin.contractNth_apply_of_lt j (· * ·) g l hlt]
        · rw [Fin.contractNth_apply_of_eq j.succ (· * ·) (Fin.cons a g) l.succ
            (congrArg Nat.succ heq), show l.succ.castSucc = l.castSucc.succ from rfl,
            Fin.cons_succ, Fin.cons_succ, Fin.cons_succ,
            Fin.contractNth_apply_of_eq j (· * ·) g l heq]
        · rw [Fin.contractNth_apply_of_gt j.succ (· * ·) (Fin.cons a g) l.succ
            (Nat.succ_lt_succ hgt), Fin.cons_succ, Fin.cons_succ,
            Fin.contractNth_apply_of_gt j (· * ·) g l hgt]
    rw [h0]
    have hterm : ∑ j : Fin (n + 1),
        (-1 : k) ^ (j.val + 1 + 1) •
          barCell k G 1 (Fin.contractNth j.succ (· * ·) (Fin.cons a g)) =
        -(∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) •
          barGen k G (Fin.cons a (Fin.contractNth j (· * ·) g))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsucc j, pow_succ, mul_neg_one, neg_smul]
      rfl
    rw [hterm]
    change barCell k G a g +
      (-barGen k G (Fin.cons (a * g 0) fun i ↦ g i.succ) +
        -(∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) •
          barGen k G (Fin.cons a (Fin.contractNth j (· * ·) g)))) +
      (barGen k G (Fin.cons (a * g 0) fun i ↦ g i.succ) +
        ∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) •
          barGen k G (Fin.cons a (Fin.contractNth j (· * ·) g))) = barCell k G a g
    abel
  exact LinearMap.congr_fun hlin x

variable (k G) in
/-- The tensor augmentation `(barComplex ⊗ barComplex)_0 ⟶ k`. -/
def barTensorAug :
    (HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).X 0 ⟶
      Rep.trivial k G k :=
  HomologicalComplex.mapBifunctorDesc fun p q h ↦
    have hp : p = 0 := by have hpq : p + q = 0 := h; omega
    have hq : q = 0 := by have hpq : p + q = 0 := h; omega
    (((Rep.barComplex k G).XIsoOfEq hp).hom ⊗ₘ ((Rep.barComplex k G).XIsoOfEq hq).hom) ≫
      (barAug k G ⊗ₘ barAug k G) ≫ (λ_ (Rep.trivial k G k)).hom

private lemma barTensorAug_ι_zero :
    ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) 0 0 0 rfl ≫ barTensorAug k G =
      (barAug k G ⊗ₘ barAug k G) ≫ (λ_ (Rep.trivial k G k)).hom := by
  simp [barTensorAug, HomologicalComplex.XIsoOfEq_rfl]

private lemma barTensor_d_comp_aug :
    (HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).d 1 0 ≫
      barTensorAug k G = 0 := by
  let B := Rep.barComplex k G
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
  have hpq : p + q = 1 := h
  have hd : (HomologicalComplex.tensorObj B B).d 1 0 =
      HomologicalComplex.mapBifunctor.D₁ B B (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) 1 0 +
      HomologicalComplex.mapBifunctor.D₂ B B (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) 1 0 :=
    HomologicalComplex.mapBifunctor.d_eq _ _ _ _ 1 0
  rw [hd, Preadditive.add_comp, Preadditive.comp_add, comp_zero]
  rcases p with _ | p
  · have hq : q = 1 := by omega
    subst hq
    rw [ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp, zero_add,
      ChainComplex.ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp, Category.assoc,
      barTensorAug_ι_zero, pow_zero, one_zsmul, whiskerLeft_comp_tensorHom_assoc,
      bar_d_comp_barAug, MonoidalPreadditive.tensor_zero, zero_comp]
  · have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    rw [ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp, add_zero,
      ChainComplex.ιTensorObj_D₁_succ_assoc, barTensorAug_ι_zero,
      whiskerRight_comp_tensorHom_assoc,
      bar_d_comp_barAug, MonoidalPreadditive.zero_tensor, zero_comp]

private abbrev barTensorIndex (n : ℕ) :=
  (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) ⁻¹' {n}

private instance barTensorIndex_finite (n : ℕ) : Finite (barTensorIndex n) :=
  Finite.of_injective
    (fun c ↦ (⟨c.1.1, by have h : c.1.1 + c.1.2 = n := c.2; omega⟩ : Fin (n + 1)))
    fun a b h ↦ Subtype.ext <| Prod.ext (congrArg Fin.val h) (by
      have ha : a.1.1 + a.1.2 = n := a.2
      have hb : b.1.1 + b.1.2 = n := b.2
      have h1 : a.1.1 = b.1.1 := congrArg Fin.val h
      omega)

private noncomputable instance barTensorIndex_fintype (n : ℕ) : Fintype (barTensorIndex n) :=
  Fintype.ofFinite _

variable (k G) in
private abbrev barTensorSummand (n : ℕ)
    (c : barTensorIndex n) : Rep.{u} k G :=
  (Rep.barComplex k G).X c.1.1 ⊗ (Rep.barComplex k G).X c.1.2

private lemma barTensor_preservesColimit (n : ℕ) :
    PreservesColimit (Discrete.functor (barTensorSummand k G n))
      (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)) := by
  have : PreservesColimitsOfShape (Discrete (barTensorIndex n))
      (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)) :=
    PreservesFiniteColimits.preservesFiniteColimits (Discrete (barTensorIndex n))
  infer_instance

variable (k G) in
private def barTensorContract (n : ℕ) :
    ((HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).X n : Type u) →ₗ[k]
      ((HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).X (n + 1) :
        Type u) := by
  let B := Rep.barComplex k G
  let F := forget₂ (Rep.{u} k G) (ModuleCat.{u} k)
  let T := HomologicalComplex.tensorObj B B
  let f := barTensorSummand k G n
  have := barTensor_preservesColimit (k := k) (G := G) n
  let desc : (∐ fun c ↦ F.obj (f c)) ⟶ F.obj (T.X (n + 1)) :=
    Sigma.desc fun ⟨⟨p, q⟩, hpq⟩ ↦
      have hpq' : p + q = n := hpq
      let term1 : F.obj (B.X p ⊗ B.X q) ⟶ F.obj (T.X (n + 1)) :=
        ModuleCat.ofHom (TensorProduct.map (barContract k G p) LinearMap.id) ≫
          F.map (ιTensorObj B B (p + 1) q (n + 1) (by omega))
      let term2 : F.obj (B.X p ⊗ B.X q) ⟶ F.obj (T.X (n + 1)) :=
        if hp : p = 0 then
          ModuleCat.ofHom (TensorProduct.map
            ((barUnit k G).comp
              ((barAug k G).hom.toLinearMap.comp (B.XIsoOfEq hp).hom.hom.toLinearMap))
            (barContract k G q)) ≫
            F.map (ιTensorObj B B 0 (q + 1) (n + 1) (by omega))
        else 0
      term1 + term2
  exact ((PreservesCoproduct.iso F f).hom ≫ desc).hom

private lemma barTensorContract_ι_tmul (p q n : ℕ) (hpq : p + q = n)
    (x : (Rep.barComplex k G).X p) (y : (Rep.barComplex k G).X q) :
    barTensorContract k G n
        ((ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) p q n hpq).hom (x ⊗ₜ[k] y)) =
      (ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) (p + 1) q (n + 1) (by omega)).hom
          (barContract k G p x ⊗ₜ[k] y) +
      if hp : p = 0 then
        (ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) 0 (q + 1) (n + 1) (by omega)).hom
          (barUnit k G
            ((barAug k G).hom (((Rep.barComplex k G).XIsoOfEq hp).hom.hom x))
            ⊗ₜ[k] barContract k G q y)
      else 0 := by
  let B := Rep.barComplex k G
  let F := forget₂ (Rep.{u} k G) (ModuleCat.{u} k)
  let T := HomologicalComplex.tensorObj B B
  let f := barTensorSummand k G n
  have := barTensor_preservesColimit (k := k) (G := G) n
  let c : barTensorIndex n := ⟨(p, q), hpq⟩
  let desc : (∐ fun d ↦ F.obj (f d)) ⟶ F.obj (T.X (n + 1)) :=
    Sigma.desc fun ⟨⟨p', q'⟩, hpq'⟩ ↦
      have hpq'' : p' + q' = n := hpq'
      (ModuleCat.ofHom (TensorProduct.map (barContract k G p') LinearMap.id) ≫
        F.map (ιTensorObj B B (p' + 1) q' (n + 1) (by omega))) +
      (if hp' : p' = 0 then
        ModuleCat.ofHom (TensorProduct.map
          ((barUnit k G).comp
            ((barAug k G).hom.toLinearMap.comp (B.XIsoOfEq hp').hom.hom.toLinearMap))
          (barContract k G q')) ≫
          F.map (ιTensorObj B B 0 (q' + 1) (n + 1) (by omega))
      else 0)
  have hι : F.map (Sigma.ι f c) ≫ (PreservesCoproduct.iso F f).hom =
      Sigma.ι (fun d ↦ F.obj (f d)) c := by
    rw [← Iso.eq_comp_inv]
    exact (ι_comp_sigmaComparison F f c).symm
  let t1 : F.obj (B.X p ⊗ B.X q) ⟶ F.obj (T.X (n + 1)) :=
    ModuleCat.ofHom (TensorProduct.map (barContract k G p) LinearMap.id) ≫
      F.map (ιTensorObj B B (p + 1) q (n + 1) (by omega))
  let t2 : F.obj (B.X p ⊗ B.X q) ⟶ F.obj (T.X (n + 1)) :=
    if hp : p = 0 then
      ModuleCat.ofHom (TensorProduct.map
        ((barUnit k G).comp
          ((barAug k G).hom.toLinearMap.comp (B.XIsoOfEq hp).hom.hom.toLinearMap))
        (barContract k G q)) ≫
        F.map (ιTensorObj B B 0 (q + 1) (n + 1) (by omega))
    else 0
  have hcomp : F.map (Sigma.ι f c) ≫ (PreservesCoproduct.iso F f).hom ≫ desc = t1 + t2 := by
    rw [← Category.assoc, hι, Sigma.ι_comp_desc]
  have hev := ConcreteCategory.congr_hom hcomp (x ⊗ₜ[k] y)
  change (((PreservesCoproduct.iso F f).hom ≫ desc).hom) ((F.map (Sigma.ι f c)) (x ⊗ₜ[k] y)) = _
  rw [← ModuleCat.comp_apply]
  refine hev.trans ?_
  change (t1 + t2).hom (x ⊗ₜ[k] y) = _
  rw [ModuleCat.hom_add, LinearMap.add_apply]
  congr 1
  dsimp only [t2]
  split_ifs with hp <;> rfl

private lemma barTensor_contract_hom_ext {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
    {L₁ L₂ : ((HomologicalComplex.tensorObj (Rep.barComplex k G)
      (Rep.barComplex k G)).X n : Type u) →ₗ[k] V}
    (h : ∀ (p q : ℕ) (hpq : p + q = n) (x : (Rep.barComplex k G).X p)
      (y : (Rep.barComplex k G).X q),
      L₁ ((ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) p q n hpq).hom (x ⊗ₜ[k] y)) =
      L₂ ((ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) p q n hpq).hom (x ⊗ₜ[k] y))) :
    L₁ = L₂ := by
  let F := forget₂ (Rep.{u} k G) (ModuleCat.{u} k)
  let f := barTensorSummand k G n
  have := barTensor_preservesColimit (k := k) (G := G) n
  let M₁ : F.obj (∐ f) ⟶ ModuleCat.of k V := ModuleCat.ofHom L₁
  let M₂ : F.obj (∐ f) ⟶ ModuleCat.of k V := ModuleCat.ofHom L₂
  have hm : M₁ = M₂ := by
    rw [← cancel_epi (PreservesCoproduct.iso F f).inv]
    refine Sigma.hom_ext _ _ fun ⟨⟨p, q⟩, hpq⟩ ↦ ?_
    rw [← Category.assoc, ← Category.assoc, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
    refine ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ ?_
    exact h p q hpq x y
  exact congrArg ModuleCat.Hom.hom hm

private lemma barTensor_d_ι_tmul_succ_zero (p n : ℕ) (hpq : p + 1 + 0 = n + 1)
    (x : (Rep.barComplex k G).X (p + 1)) (y : (Rep.barComplex k G).X 0) :
    ((HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).d (n + 1) n).hom
        ((ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) (p + 1) 0 (n + 1) hpq).hom
          (x ⊗ₜ[k] y)) =
      (ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) p 0 n (by omega)).hom
          (((Rep.barComplex k G).d (p + 1) p).hom x ⊗ₜ[k] y) := by
  have hpn : p = n := by omega
  subst hpn
  let B := Rep.barComplex k G
  have hd : (HomologicalComplex.tensorObj B B).d (p + 1) p =
      HomologicalComplex.mapBifunctor.D₁ B B (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (p + 1) p +
      HomologicalComplex.mapBifunctor.D₂ B B (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (p + 1) p :=
    HomologicalComplex.mapBifunctor.d_eq _ _ _ _ (p + 1) p
  have hcomp : ιTensorObj B B (p + 1) 0 (p + 1) hpq ≫
      (HomologicalComplex.tensorObj B B).d (p + 1) p =
      (B.d (p + 1) p ▷ B.X 0) ≫ ιTensorObj B B p 0 p (by omega) := by
    rw [hd, Preadditive.comp_add, ChainComplex.ιTensorObj_D₁_succ,
      ChainComplex.ιTensorObj_D₂_zero, add_zero]
  exact congrArg (fun φ ↦ φ.hom (x ⊗ₜ[k] y)) hcomp

private lemma barTensor_d_ι_tmul_succ_succ (p q n : ℕ) (hpq : p + 1 + (q + 1) = n + 1)
    (x : (Rep.barComplex k G).X (p + 1)) (y : (Rep.barComplex k G).X (q + 1)) :
    ((HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).d (n + 1) n).hom
        ((ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) (p + 1) (q + 1) (n + 1) hpq).hom
          (x ⊗ₜ[k] y)) =
      (ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) p (q + 1) n (by omega)).hom
          (((Rep.barComplex k G).d (p + 1) p).hom x ⊗ₜ[k] y) +
        ((-1 : ℤ) ^ (p + 1)) •
          (ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) (p + 1) q n (by omega)).hom
            (x ⊗ₜ[k] ((Rep.barComplex k G).d (q + 1) q).hom y) := by
  let B := Rep.barComplex k G
  have hd : (HomologicalComplex.tensorObj B B).d (n + 1) n =
      HomologicalComplex.mapBifunctor.D₁ B B (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (n + 1) n +
      HomologicalComplex.mapBifunctor.D₂ B B (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (n + 1) n :=
    HomologicalComplex.mapBifunctor.d_eq _ _ _ _ (n + 1) n
  have hcomp : ιTensorObj B B (p + 1) (q + 1) (n + 1) hpq ≫
      (HomologicalComplex.tensorObj B B).d (n + 1) n =
      (B.d (p + 1) p ▷ B.X (q + 1)) ≫ ιTensorObj B B p (q + 1) n (by omega) +
        ((-1 : ℤ) ^ (p + 1)) •
          ((B.X (p + 1) ◁ B.d (q + 1) q) ≫ ιTensorObj B B (p + 1) q n (by omega)) := by
    rw [hd, Preadditive.comp_add, ChainComplex.ιTensorObj_D₁_succ, ChainComplex.ιTensorObj_D₂_succ]
  exact congrArg (fun φ ↦ φ.hom (x ⊗ₜ[k] y)) hcomp

private lemma barTensor_d_ι_tmul_zero_left (q : ℕ)
    (x : (Rep.barComplex k G).X 0) (y : (Rep.barComplex k G).X (q + 1)) :
    ((HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).d (q + 1) q).hom
        ((ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) 0 (q + 1) (q + 1)
          (Nat.zero_add _)).hom (x ⊗ₜ[k] y)) =
      (ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) 0 q q (Nat.zero_add _)).hom
        (x ⊗ₜ[k] ((Rep.barComplex k G).d (q + 1) q).hom y) := by
  let B := Rep.barComplex k G
  have hd : (HomologicalComplex.tensorObj B B).d (q + 1) q =
      HomologicalComplex.mapBifunctor.D₁ B B (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (q + 1) q +
      HomologicalComplex.mapBifunctor.D₂ B B (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (q + 1) q :=
    HomologicalComplex.mapBifunctor.d_eq _ _ _ _ (q + 1) q
  have hcomp : ιTensorObj B B 0 (q + 1) (q + 1) (Nat.zero_add _) ≫
      (HomologicalComplex.tensorObj B B).d (q + 1) q =
      (B.X 0 ◁ B.d (q + 1) q) ≫ ιTensorObj B B 0 q q (Nat.zero_add _) := by
    rw [hd, Preadditive.comp_add, ChainComplex.ιTensorObj_D₁_zero, zero_add,
      ChainComplex.ιTensorObj_D₂_succ, pow_zero, one_zsmul]
  exact congrArg (fun φ ↦ φ.hom (x ⊗ₜ[k] y)) hcomp

private lemma barTensor_exact_zero :
    (ShortComplex.mk
      ((HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).d 1 0)
      (barTensorAug k G) barTensor_d_comp_aug).Exact := by
  let B := Rep.barComplex k G
  let T := HomologicalComplex.tensorObj B B
  apply (forget₂ (Rep k G) (ModuleCat k)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  refine ⟨barTensorContract k G 0 z, ?_⟩
  let η : (Rep.trivial k G k : Type u) →ₗ[k] (T.X 0 : Type u) :=
    (ιTensorObj B B 0 0 0 rfl).hom.toLinearMap.comp
      (LinearMap.toSpanSingleton k _ (barGen k G Fin.elim0 ⊗ₜ[k] barGen k G Fin.elim0))
  have hcont : ∀ w : T.X 0, (T.d 1 0).hom (barTensorContract k G 0 w) +
      η ((barTensorAug k G).hom w) = w := by
    have hlin : (T.d 1 0).hom.toLinearMap.comp (barTensorContract k G 0) +
        η.comp (barTensorAug k G).hom.toLinearMap = LinearMap.id := by
      refine barTensor_contract_hom_ext fun p q hpq x y ↦ ?_
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        Representation.IntertwiningMap.coe_toLinearMap]
      rw [barTensorContract_ι_tmul]
      simp only [↓reduceDIte, map_add, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Rep.hom_id,
        Representation.IntertwiningMap.id_apply]
      have h1 := barTensor_d_ι_tmul_succ_zero (k := k) (G := G) 0 0 rfl (barContract k G 0 x) y
      have h2 := barTensor_d_ι_tmul_zero_left (k := k) (G := G) 0
        (barUnit k G ((barAug k G).hom x)) (barContract k G 0 y)
      have haug : (barTensorAug k G).hom ((ιTensorObj B B 0 0 0 rfl).hom (x ⊗ₜ[k] y)) =
          (barAug k G).hom x * (barAug k G).hom y := by
        have := ConcreteCategory.congr_hom
          (congrArg (forget₂ (Rep k G) (ModuleCat k)).map (barTensorAug_ι_zero (k := k) (G := G)))
          (x ⊗ₜ[k] y)
        simpa [Rep.hom_tensorHom, TensorProduct.map_tmul, smul_eq_mul] using this
      change ((HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).d 1 0).hom _
        + ((HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).d 1 0).hom _ +
        η ((barTensorAug k G).hom ((ιTensorObj B B 0 0 0 rfl).hom (x ⊗ₜ[k] y))) = _
      rw [h1, h2, haug]
      have hη : η ((barAug k G).hom x * (barAug k G).hom y) =
          (ιTensorObj B B 0 0 0 rfl).hom
            (barUnit k G ((barAug k G).hom x) ⊗ₜ[k] barUnit k G ((barAug k G).hom y)) := by
        simp only [η, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, barUnit,
          Representation.IntertwiningMap.coe_toLinearMap]
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm, map_smul]
      rw [hη, add_assoc, ← map_add, ← TensorProduct.tmul_add, bar_contract_zero,
        ← map_add, ← TensorProduct.add_tmul, bar_contract_zero]
    exact LinearMap.congr_fun hlin
  have hz' := hcont z
  rw [show (barTensorAug k G).hom z = 0 from hz, map_zero, add_zero] at hz'
  exact hz'

private lemma barTensor_exact_succ (n : ℕ) :
    (ShortComplex.mk
      ((HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).d (n + 2) (n + 1))
      ((HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).d (n + 1) n)
      ((HomologicalComplex.tensorObj (Rep.barComplex k G)
        (Rep.barComplex k G)).d_comp_d _ _ _)).Exact := by
  let B := Rep.barComplex k G
  let T := HomologicalComplex.tensorObj B B
  apply (forget₂ (Rep k G) (ModuleCat k)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  refine ⟨barTensorContract k G (n + 1) z, ?_⟩
  have hlin : (T.d (n + 2) (n + 1)).hom.toLinearMap.comp (barTensorContract k G (n + 1)) +
      (barTensorContract k G n).comp (T.d (n + 1) n).hom.toLinearMap = LinearMap.id := by
    refine barTensor_contract_hom_ext fun p q hpq x y ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      Representation.IntertwiningMap.coe_toLinearMap]
    rcases p with _ | p
    · rcases q with _ | q'
      · omega
      have hqn : q' = n := by omega
      subst hqn
      rw [barTensorContract_ι_tmul]
      simp only [↓reduceDIte, map_add, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Rep.hom_id,
        Representation.IntertwiningMap.id_apply]
      rw [barTensor_d_ι_tmul_succ_succ 0 q' (q' + 1) (by omega),
        barTensor_d_ι_tmul_zero_left (q' + 1),
        barTensor_d_ι_tmul_zero_left q',
        barTensorContract_ι_tmul]
      simp only [↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Rep.hom_id,
        Representation.IntertwiningMap.id_apply]
      have hterm : (ιTensorObj B B 0 (q' + 1) (q' + 1) (by omega)).hom
          (barUnit k G ((barAug k G).hom x) ⊗ₜ[k]
            (((B.d (q' + 2) (q' + 1)).hom (barContract k G (q' + 1) y)) +
              barContract k G q' ((B.d (q' + 1) q').hom y))) =
          (ιTensorObj B B 0 (q' + 1) (q' + 1) (by omega)).hom
            (barUnit k G ((barAug k G).hom x) ⊗ₜ[k] y) := by
        rw [bar_contract_succ]
      have h1 : (ιTensorObj B B 0 (q' + 1) (q' + 1) (by omega)).hom
            (((B.d 1 0).hom (barContract k G 0 x)) ⊗ₜ[k] y) +
          (ιTensorObj B B 0 (q' + 1) (q' + 1) (by omega)).hom
            (barUnit k G ((barAug k G).hom x) ⊗ₜ[k] y) =
          (ιTensorObj B B 0 (q' + 1) (q' + 1) (by omega)).hom (x ⊗ₜ[k] y) := by
        rw [← map_add, ← TensorProduct.add_tmul, bar_contract_zero]
      rw [← h1, ← hterm, TensorProduct.tmul_add, map_add]
      abel
    · have hπd : ∀ (hp0 : p = 0),
          (barAug k G).hom ((B.XIsoOfEq hp0).hom.hom ((B.d (p + 1) p).hom x)) = 0 := fun hp0 ↦ by
        subst hp0
        simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Rep.hom_id,
          Representation.IntertwiningMap.id_apply]
        have := ConcreteCategory.congr_hom
          (congrArg (forget₂ (Rep k G) (ModuleCat k)).map (bar_d_comp_barAug (k := k) (G := G))) x
        simpa using this
      have hkill : (if hp : p = 0 then
          (ιTensorObj B B 0 (q + 1) (n + 1) (by omega)).hom
            (barUnit k G ((barAug k G).hom
              ((B.XIsoOfEq hp).hom.hom ((B.d (p + 1) p).hom x))) ⊗ₜ[k] barContract k G q y)
        else 0) = 0 := by
        split_ifs with hp
        · rw [hπd hp, map_zero, TensorProduct.zero_tmul, map_zero]
        · rfl
      rcases q with _ | q'
      · have hpn : p = n := by omega
        subst hpn
        rw [barTensorContract_ι_tmul]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, add_zero]
        rw [barTensor_d_ι_tmul_succ_zero (p + 1) (p + 1) (by omega),
          barTensor_d_ι_tmul_succ_zero p p hpq,
          barTensorContract_ι_tmul, hkill]
        refine (congrArg₂ (· + ·) rfl (add_zero _)).trans ?_
        rw [← map_add, ← TensorProduct.add_tmul, bar_contract_succ]
      · rw [barTensorContract_ι_tmul]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, add_zero]
        rw [barTensor_d_ι_tmul_succ_succ (p + 1) q' (n + 1) (by omega),
          barTensor_d_ι_tmul_succ_succ p q' n hpq, map_add, map_zsmul,
          barTensorContract_ι_tmul, hkill, add_zero, barTensorContract_ι_tmul]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, add_zero]
        have hsign : (-1 : ℤ) ^ (p + 1 + 1) + (-1 : ℤ) ^ (p + 1) = 0 := by
          rw [pow_succ]; ring
        have hcancel :
            ((-1 : ℤ) ^ (p + 1 + 1)) •
              (ιTensorObj B B (p + 2) q' (n + 1) (by omega)).hom
                (barContract k G (p + 1) x ⊗ₜ[k] (B.d (q' + 1) q').hom y) +
            ((-1 : ℤ) ^ (p + 1)) •
              (ιTensorObj B B (p + 2) q' (n + 1) (by omega)).hom
                (barContract k G (p + 1) x ⊗ₜ[k] (B.d (q' + 1) q').hom y) = 0 := by
          rw [← add_zsmul, hsign, zero_zsmul]
        have hmain :
            (ιTensorObj B B (p + 1) (q' + 1) (n + 1) hpq).hom
              ((B.d (p + 2) (p + 1)).hom (barContract k G (p + 1) x) ⊗ₜ[k] y) +
            (ιTensorObj B B (p + 1) (q' + 1) (n + 1) hpq).hom
              (barContract k G p ((B.d (p + 1) p).hom x) ⊗ₜ[k] y) =
            (ιTensorObj B B (p + 1) (q' + 1) (n + 1) hpq).hom (x ⊗ₜ[k] y) := by
          rw [← map_add, ← TensorProduct.add_tmul, bar_contract_succ]
        calc _ = ((ιTensorObj B B (p + 1) (q' + 1) (n + 1) hpq).hom
                ((B.d (p + 2) (p + 1)).hom (barContract k G (p + 1) x) ⊗ₜ[k] y) +
              (ιTensorObj B B (p + 1) (q' + 1) (n + 1) hpq).hom
                (barContract k G p ((B.d (p + 1) p).hom x) ⊗ₜ[k] y)) +
              (((-1 : ℤ) ^ (p + 1 + 1)) •
                (ιTensorObj B B (p + 2) q' (n + 1) (by omega)).hom
                  (barContract k G (p + 1) x ⊗ₜ[k] (B.d (q' + 1) q').hom y) +
              ((-1 : ℤ) ^ (p + 1)) •
                (ιTensorObj B B (p + 2) q' (n + 1) (by omega)).hom
                  (barContract k G (p + 1) x ⊗ₜ[k] (B.d (q' + 1) q').hom y)) := by abel
          _ = (ιTensorObj B B (p + 1) (q' + 1) (n + 1) hpq).hom (x ⊗ₜ[k] y) + 0 := by
                rw [hmain, hcancel]
          _ = _ := add_zero _
  have hz' := LinearMap.congr_fun hlin z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    Representation.IntertwiningMap.coe_toLinearMap] at hz'
  rw [show (T.d (n + 1) n).hom z = 0 from hz, map_zero, add_zero] at hz'
  exact hz'

end BarTensorAcyclic

/-! ### 2. Bar Alexander–Whitney Diagonal and Universal Cup-Product Comparison -/

section BarDiagonalAndComparison

variable {k G : Type u} [CommRing k] [Group G]

private def frontTuple {n : ℕ} (p : ℕ) (hp : p ≤ n) (g : Fin n → G) : Fin p → G :=
  fun i ↦ g ⟨i.val, lt_of_lt_of_le i.isLt hp⟩

private def backTuple {n : ℕ} (p q : ℕ) (hpq : p + q = n) (g : Fin n → G) : Fin q → G :=
  fun j ↦ g ⟨p + j.val, by omega⟩

private lemma prefixProd_contractNth_lt {r p : ℕ} (hp : p ≤ r) (j : Fin (r + 1))
    (hj : (j : ℕ) < p) (g : Fin (r + 1) → G) :
    groupCohomology.prefixProd p (Fin.contractNth j (· * ·) g) =
      groupCohomology.prefixProd (p + 1) g := by
  induction p with
  | zero => omega
  | succ p ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | hjeq
    · rw [groupCohomology.prefixProd_succ_of_lt hp, ih (Nat.le_of_lt hp) hjlt,
        groupCohomology.prefixProd_succ_of_lt (Nat.succ_lt_succ hp)]
      exact congrArg _ (Fin.contractNth_apply_of_gt j (· * ·) g ⟨p, hp⟩ hjlt)
    · rw [groupCohomology.prefixProd_succ_of_lt hp,
        groupCohomology.prefixProd_succ_of_lt (Nat.succ_lt_succ hp),
        groupCohomology.prefixProd_succ_of_lt (Nat.lt_succ_of_lt hp), mul_assoc]
      exact congrArg₂ (· * ·)
        (groupCohomology.prefixProd_congr (Nat.le_of_lt hp) (Nat.le_of_lt (Nat.lt_succ_of_lt hp))
          fun i hi₁ _ hi ↦ Fin.contractNth_apply_of_lt j (· * ·) g ⟨i, hi₁⟩ (hjeq ▸ hi))
        (Fin.contractNth_apply_of_eq j (· * ·) g ⟨p, hp⟩ hjeq.symm)

private lemma prefixProd_contractNth_ge {r p : ℕ} (hp : p ≤ r) (j : Fin (r + 1))
    (hj : p ≤ (j : ℕ)) (g : Fin (r + 1) → G) :
    groupCohomology.prefixProd p (Fin.contractNth j (· * ·) g) =
      groupCohomology.prefixProd p g :=
  groupCohomology.prefixProd_congr hp (Nat.le_succ_of_le hp) fun i hi₁ _ hi ↦
    Fin.contractNth_apply_of_lt j (· * ·) g ⟨i, hi₁⟩ (Nat.lt_of_lt_of_le hi hj)

variable (k G) in
private def barDiagonalF (n : ℕ) :
    (Rep.barComplex k G).X n ⟶
      (HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).X n :=
  Rep.freeLift k G _ fun g : Fin n → G ↦
    ∑ p : Fin (n + 1),
      (ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) p.val (n - p.val) n
        (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
        (barGen k G (frontTuple p.val (Nat.le_of_lt_succ p.isLt) g) ⊗ₜ[k]
          barCell k G (groupCohomology.prefixProd p.val g)
            (backTuple p.val (n - p.val) (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) g))

private lemma barDiagonalF_barGen (n : ℕ) (g : Fin n → G) :
    (barDiagonalF k G n).hom (barGen k G g) =
      ∑ p : Fin (n + 1),
        (ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) p.val (n - p.val) n
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          (barGen k G (frontTuple p.val (Nat.le_of_lt_succ p.isLt) g) ⊗ₜ[k]
            barCell k G (groupCohomology.prefixProd p.val g)
              (backTuple p.val (n - p.val) (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) g)) := by
  simp [barDiagonalF, barGen, Representation.freeLift_single_single]

private lemma barDiagonalF_comm (n : ℕ) :
    (Rep.barComplex k G).d (n + 1) n ≫ barDiagonalF k G n =
      barDiagonalF k G (n + 1) ≫
        (HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G)).d (n + 1) n := by
  let B := Rep.barComplex k G
  let T := HomologicalComplex.tensorObj B B
  refine Rep.free_ext k G _ _ _ fun g ↦ ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  change (barDiagonalF k G n).hom (((Rep.barComplex k G).d (n + 1) n).hom (barGen k G g)) =
    (T.d (n + 1) n).hom ((barDiagonalF k G (n + 1)).hom (barGen k G g))
  have h1 : barGen k G g = barCell k G 1 g := rfl
  rw [h1, bar_d_barCell, map_add, map_sum]
  simp only [one_mul, map_smul]
  let A (p : Fin (n + 1)) : T.X n :=
    (ιTensorObj B B p.val (n - p.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
      (barCell k G (g 0) (frontTuple p.val (Nat.le_of_lt_succ p.isLt) (fun i ↦ g i.succ)) ⊗ₜ[k]
        barCell k G (groupCohomology.prefixProd (p.val + 1) g)
          (backTuple (p.val + 1) (n - p.val) (by omega) g))
  let Fsum (p : Fin (n + 1)) : T.X n :=
    ∑ j : Fin p.val, (-1 : k) ^ (j.val + 1) •
      (ιTensorObj B B p.val (n - p.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
        (barGen k G (Fin.contractNth j.castSucc (· * ·)
          (frontTuple (p.val + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g)) ⊗ₜ[k]
          barCell k G (groupCohomology.prefixProd (p.val + 1) g)
            (backTuple (p.val + 1) (n - p.val) (by omega) g))
  let Gsum (p : Fin (n + 1)) : T.X n :=
    ∑ l : Fin (n - p.val + 1), (-1 : k) ^ (p.val + l.val + 1) •
      (ιTensorObj B B p.val (n - p.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
        (barGen k G (frontTuple p.val (Nat.le_of_lt_succ (Nat.lt_succ_of_lt p.isLt)) g) ⊗ₜ[k]
          barCell k G (groupCohomology.prefixProd p.val g)
            (Fin.contractNth l (· * ·) (backTuple p.val (n - p.val + 1) (by omega) g)))
  let Mid (p : Fin (n + 1)) : T.X n :=
    ((-1 : k) ^ (p.val + 1)) •
      (ιTensorObj B B p.val (n - p.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
        (barGen k G (frontTuple p.val (Nat.le_of_lt_succ (Nat.lt_succ_of_lt p.isLt)) g) ⊗ₜ[k]
          barCell k G (groupCohomology.prefixProd (p.val + 1) g)
            (backTuple (p.val + 1) (n - p.val) (by omega) g))
  have hleft0 : (barDiagonalF k G n).hom (barCell k G (g 0) (fun i ↦ g i.succ)) =
      ∑ p : Fin (n + 1), A p := by
    rw [barCell_eq_ρ_barGen, Rep.hom_comm_apply, barDiagonalF_barGen, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Rep.hom_comm_apply]
    change (ιTensorObj B B p.val (n - p.val) n _).hom
      (((B.X p.val).ρ (g 0) (barGen k G _)) ⊗ₜ[k] ((B.X (n - p.val)).ρ (g 0) (barCell k G _ _))) = _
    rw [← barCell_eq_ρ_barGen]
    dsimp only [A]
    congr 2
    rw [barCell_eq_ρ_barGen, ← mul_apply_eq_comp, ← map_mul, ← barCell_eq_ρ_barGen,
      groupCohomology.prefixProd_succ_eq_mul_tail (Nat.le_of_lt_succ p.isLt) g]
    congr 1
    funext j
    exact congrArg g (Fin.ext (by dsimp [backTuple]; omega))
  have hleft1 :
      (∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) •
        (barDiagonalF k G n).hom (barCell k G 1 (Fin.contractNth j (· * ·) g))) =
      ∑ p : Fin (n + 1), (Fsum p + Gsum p) := by
    have hcell : ∀ j : Fin (n + 1),
        (barDiagonalF k G n).hom (barCell k G 1 (Fin.contractNth j (· * ·) g)) =
        ∑ p : Fin (n + 1),
          (ιTensorObj B B p.val (n - p.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
            (barGen k G (frontTuple p.val (Nat.le_of_lt_succ p.isLt) (Fin.contractNth j (· * ·) g))
              ⊗ₜ[k] barCell k G (groupCohomology.prefixProd p.val (Fin.contractNth j (· * ·) g))
                (backTuple p.val (n - p.val) (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))
                  (Fin.contractNth j (· * ·) g))) := fun j ↦ barDiagonalF_barGen n _
    simp_rw [hcell, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsplit : n + 1 = p.val + (n - p.val + 1) := by omega
    rw [← Fin.sum_congr' _ hsplit.symm, Fin.sum_univ_add]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ ↦ ?_) (Finset.sum_congr rfl fun l _ ↦ ?_)
    · simp only [Fin.val_cast, Fin.val_castAdd]
      refine congrArg (_ • ·) (congrArg _ (congrArg₂ (· ⊗ₜ[k] ·) (congrArg _ ?_)
        (congrArg₂ _ ?_ ?_)))
      · funext i
        rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt' | heq' | hgt'
        · rw [frontTuple, Fin.contractNth_apply_of_lt _ _ _ _ (by simp [hlt']),
            Fin.contractNth_apply_of_lt _ _ _ _ (by simp [hlt'])]; rfl
        · rw [frontTuple, Fin.contractNth_apply_of_eq _ _ _ _ (by simp [heq']),
            Fin.contractNth_apply_of_eq _ _ _ _ (by simp [heq'])]; rfl
        · rw [frontTuple, Fin.contractNth_apply_of_gt _ _ _ _ (by simp [hgt']),
            Fin.contractNth_apply_of_gt _ _ _ _ (by simp [hgt'])]; rfl
      · exact prefixProd_contractNth_lt (Nat.le_of_lt_succ p.isLt) _ (by simp [j.isLt]) g
      · funext i
        rw [backTuple, Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
        exact congrArg g (Fin.ext (by dsimp [backTuple]; omega))
    · simp only [Fin.val_cast, Fin.val_natAdd]
      refine congrArg (_ • ·) (congrArg _ (congrArg₂ (· ⊗ₜ[k] ·) (congrArg _ ?_)
        (congrArg₂ _ ?_ ?_)))
      · funext i
        rw [frontTuple, Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]
        rfl
      · exact prefixProd_contractNth_ge (Nat.le_of_lt_succ p.isLt) _ (by simp) g
      · funext i
        rcases lt_trichotomy (i : ℕ) (l : ℕ) with hlt' | heq' | hgt'
        · rw [backTuple, Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega),
            Fin.contractNth_apply_of_lt _ _ _ _ hlt']
          rfl
        · rw [backTuple, Fin.contractNth_apply_of_eq _ _ _ _ (by simp; omega),
            Fin.contractNth_apply_of_eq _ _ _ _ heq']
          exact congrArg₂ (· * ·) rfl (congrArg g (Fin.ext (by dsimp [backTuple]; omega)))
        · rw [backTuple, Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega),
            Fin.contractNth_apply_of_gt _ _ _ _ hgt']
          exact congrArg g (Fin.ext (by dsimp [backTuple]; omega))
  rw [hleft0, hleft1, ← h1, barDiagonalF_barGen, map_sum]
  rw [Fin.sum_univ_succ (f := fun p : Fin (n + 2) ↦
    (T.d (n + 1) n).hom ((ιTensorObj B B p.val (n + 1 - p.val) (n + 1)
      (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
      (barGen k G (frontTuple p.val (Nat.le_of_lt_succ p.isLt) g) ⊗ₜ[k]
        barCell k G (groupCohomology.prefixProd p.val g)
          (backTuple p.val (n + 1 - p.val) (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) g))))]
  have hr0 : (T.d (n + 1) n).hom ((ιTensorObj B B 0 (n + 1) (n + 1) (by omega)).hom
      (barGen k G (frontTuple 0 (Nat.zero_le _) g) ⊗ₜ[k]
        barCell k G (groupCohomology.prefixProd 0 g)
          (backTuple 0 (n + 1) (by omega) g))) = -Mid 0 + Gsum 0 := by
    rw [barTensor_d_ι_tmul_zero_left]
    have hf0 : frontTuple 0 (Nat.zero_le (n + 1)) g = Fin.elim0 := Subsingleton.elim _ _
    have hb0 : backTuple 0 (n + 1) (by omega) g = g := by funext i; simp [backTuple]
    rw [hf0, hb0, groupCohomology.prefixProd_zero, bar_d_barCell, one_mul, TensorProduct.tmul_add,
      map_add, TensorProduct.tmul_sum, map_sum]
    congr 1
    · dsimp only [Mid]
      simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, neg_neg,
        groupCohomology.prefixProd_succ_of_lt (Nat.zero_lt_succ n), groupCohomology.prefixProd_zero,
        one_mul]
      refine congrArg _ (congrArg₂ (· ⊗ₜ[k] ·) (congrArg _ (Subsingleton.elim _ _)) (congrArg _ ?_))
      funext j
      exact congrArg g (Fin.ext (by dsimp [backTuple]; omega))
    · dsimp only [Gsum]
      refine Finset.sum_bij (fun l _ ↦ l.cast (by simp)) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun l _ ↦ ⟨l.cast (by simp), Finset.mem_univ _, Fin.ext rfl⟩) fun l _ ↦ ?_
      simp only [TensorProduct.tmul_smul, map_smul, Fin.val_zero, zero_add,
        groupCohomology.prefixProd_zero]
      refine congrArg (_ • ·) (congrArg _ (congrArg₂ (· ⊗ₜ[k] ·)
        (congrArg _ (Subsingleton.elim _ _)) (congrArg _ ?_)))
      funext i
      rcases lt_trichotomy (i : ℕ) (l : ℕ) with hlt' | heq' | hgt'
      · rw [Fin.contractNth_apply_of_lt _ _ _ _ hlt',
          Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hlt')]
        exact congrArg g (Fin.ext (by dsimp [backTuple]; omega))
      · rw [Fin.contractNth_apply_of_eq _ _ _ _ heq',
          Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using heq')]
        exact congrArg₂ (· * ·) (congrArg g (Fin.ext (by dsimp [backTuple]; omega)))
          (congrArg g (Fin.ext (by dsimp [backTuple]; omega)))
      · rw [Fin.contractNth_apply_of_gt _ _ _ _ hgt',
          Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hgt')]
        exact congrArg g (Fin.ext (by dsimp [backTuple]; omega))
  have hr_succ : ∀ p : Fin (n + 1),
      (T.d (n + 1) n).hom ((ιTensorObj B B (p.val + 1) (n - p.val) (n + 1) (by omega)).hom
        (barGen k G (frontTuple (p.val + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g) ⊗ₜ[k]
          barCell k G (groupCohomology.prefixProd (p.val + 1) g)
            (backTuple (p.val + 1) (n - p.val) (by omega) g))) =
      A p + Fsum p + Mid p +
        (if hlt : p.val < n then -Mid ⟨p.val + 1, Nat.succ_lt_succ hlt⟩ +
          Gsum ⟨p.val + 1, Nat.succ_lt_succ hlt⟩ else 0) := fun p ↦ by
    have hfront_d : ((B.d (p.val + 1) p.val).hom
        (barGen k G (frontTuple (p.val + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g))) =
        barCell k G (g 0) (frontTuple p.val (Nat.le_of_lt_succ p.isLt) (fun i ↦ g i.succ)) +
          ∑ j : Fin (p.val + 1), (-1 : k) ^ (j.val + 1) •
            barGen k G (Fin.contractNth j (· * ·)
              (frontTuple (p.val + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g)) := by
      have h0 : barGen k G (frontTuple (p.val + 1)
          (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g) =
          barCell k G 1 (frontTuple (p.val + 1)
            (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g) := rfl
      rw [h0, bar_d_barCell, one_mul]
      congr 1
    have hfront_eval :
        (ιTensorObj B B p.val (n - p.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          ((B.d (p.val + 1) p.val).hom
            (barGen k G (frontTuple (p.val + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g))
            ⊗ₜ[k] barCell k G (groupCohomology.prefixProd (p.val + 1) g)
              (backTuple (p.val + 1) (n - p.val) (by omega) g)) =
        A p + Fsum p + Mid p := by
      rw [hfront_d, TensorProduct.add_tmul, map_add, TensorProduct.sum_tmul, map_sum,
        Fin.sum_univ_castSucc]
      simp only [Fin.val_last, ← TensorProduct.smul_tmul', map_smul]
      have hlast :
          ((-1 : k) ^ (p.val + 1)) •
            (ιTensorObj B B p.val (n - p.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
              (barGen k G (Fin.contractNth (Fin.last p.val) (· * ·)
                (frontTuple (p.val + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g)) ⊗ₜ[k]
                barCell k G (groupCohomology.prefixProd (p.val + 1) g)
                  (backTuple (p.val + 1) (n - p.val) (by omega) g)) = Mid p := by
        dsimp only [Mid]
        refine congrArg (_ • ·) (congrArg _ (congrArg₂ (· ⊗ₜ[k] ·) (congrArg _ ?_) rfl))
        funext i
        rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp [i.isLt])]
        rfl
      rw [hlast]
      change A p + (Fsum p + Mid p) = A p + Fsum p + Mid p
      rw [add_assoc]
    by_cases hlt : p.val < n
    · simp only [hlt, ↓reduceDIte]
      have hq' : n - p.val = (n - (p.val + 1)) + 1 := by omega
      have hstep : ∀ (q : ℕ) (hq : p.val + 1 + q = n + 1) (hqeq : q = (n - (p.val + 1)) + 1),
          (T.d (n + 1) n).hom ((ιTensorObj B B (p.val + 1) q (n + 1) hq).hom
            (barGen k G (frontTuple (p.val + 1)
              (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g) ⊗ₜ[k]
              barCell k G (groupCohomology.prefixProd (p.val + 1) g)
                (backTuple (p.val + 1) q hq g))) =
          (ιTensorObj B B p.val q n (by omega)).hom
            ((B.d (p.val + 1) p.val).hom
              (barGen k G (frontTuple (p.val + 1)
                (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g)) ⊗ₜ[k]
              barCell k G (groupCohomology.prefixProd (p.val + 1) g)
                (backTuple (p.val + 1) q hq g)) +
          ((-1 : ℤ) ^ (p.val + 1)) •
            (ιTensorObj B B (p.val + 1) (n - (p.val + 1)) n (by omega)).hom
              (barGen k G (frontTuple (p.val + 1)
                (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g) ⊗ₜ[k]
                (B.d (n - (p.val + 1) + 1) (n - (p.val + 1))).hom
                  (barCell k G (groupCohomology.prefixProd (p.val + 1) g)
                    (backTuple (p.val + 1) (n - (p.val + 1) + 1) (by omega) g))) := by
        rintro _ hq rfl
        exact barTensor_d_ι_tmul_succ_succ p.val (n - (p.val + 1)) n hq _ _
      rw [hstep (n - p.val) (by omega) hq', hfront_eval, bar_d_barCell, TensorProduct.tmul_add,
        map_add, smul_add, TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
      congr 1
      refine congrArg₂ (· + ·) ?_ ?_
      · dsimp only [Mid]
        rw [← Int.cast_smul_eq_zsmul k]
        simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, pow_succ, mul_neg_one, neg_smul,
          neg_neg, groupCohomology.prefixProd_succ_of_lt (Nat.succ_lt_succ hlt)]
        refine congrArg (-·) (congrArg (_ • ·) (congrArg _
          (congrArg₂ (· ⊗ₜ[k] ·) rfl (congrArg₂ _ ?_ ?_))))
        · simp [backTuple]
        · funext j; exact congrArg g (Fin.ext (by dsimp [backTuple]; omega))
      · dsimp only [Gsum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [TensorProduct.tmul_smul, map_smul, ← Int.cast_smul_eq_zsmul k, smul_smul]
        simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add]
        have hexp : p.val + 1 + (l.val + 1) = p.val + 1 + l.val + 1 := by omega
        rw [hexp]
    · simp only [hlt, ↓reduceDIte, add_zero]
      have h0 : n - p.val = 0 := by omega
      have hstep : ∀ (q : ℕ) (hq : p.val + 1 + q = n + 1) (_hq0 : q = 0),
          (T.d (n + 1) n).hom ((ιTensorObj B B (p.val + 1) q (n + 1) hq).hom
            (barGen k G (frontTuple (p.val + 1)
              (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g) ⊗ₜ[k]
              barCell k G (groupCohomology.prefixProd (p.val + 1) g)
                (backTuple (p.val + 1) q hq g))) =
          (ιTensorObj B B p.val q n (by omega)).hom
            ((B.d (p.val + 1) p.val).hom
              (barGen k G (frontTuple (p.val + 1)
                (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g)) ⊗ₜ[k]
              barCell k G (groupCohomology.prefixProd (p.val + 1) g)
                (backTuple (p.val + 1) q hq g)) := by
        rintro _ hq rfl
        exact barTensor_d_ι_tmul_succ_zero p.val n hq _ _
      rw [hstep (n - p.val) (by omega) h0, hfront_eval]
  have hcast : ∀ (p : Fin (n + 1)) (q : ℕ) (_hq : q = n - p.val) (hpq : p.val + 1 + q = n + 1),
      (T.d (n + 1) n).hom ((ιTensorObj B B (p.val + 1) q (n + 1) hpq).hom
        (barGen k G (frontTuple (p.val + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) g) ⊗ₜ[k]
          barCell k G (groupCohomology.prefixProd (p.val + 1) g)
            (backTuple (p.val + 1) q hpq g))) =
      A p + Fsum p + Mid p +
        (if hlt : p.val < n then -Mid ⟨p.val + 1, Nat.succ_lt_succ hlt⟩ +
          Gsum ⟨p.val + 1, Nat.succ_lt_succ hlt⟩ else 0) := by
    rintro p _ rfl _hpq; exact hr_succ p
  have hRHS_eq :
      (T.d (n + 1) n).hom ((ιTensorObj B B (0 : Fin (n + 2)).val (n + 1 - (0 : Fin (n + 2)).val)
        (n + 1) (Nat.add_sub_of_le (Nat.le_of_lt_succ (0 : Fin (n + 2)).isLt))).hom
        (barGen k G (frontTuple (0 : Fin (n + 2)).val
          (Nat.le_of_lt_succ (0 : Fin (n + 2)).isLt) g) ⊗ₜ[k]
          barCell k G (groupCohomology.prefixProd (0 : Fin (n + 2)).val g)
            (backTuple (0 : Fin (n + 2)).val (n + 1 - (0 : Fin (n + 2)).val)
              (Nat.add_sub_of_le (Nat.le_of_lt_succ (0 : Fin (n + 2)).isLt)) g))) +
      ∑ p : Fin (n + 1),
        (T.d (n + 1) n).hom ((ιTensorObj B B p.succ.val (n + 1 - p.succ.val)
          (n + 1) (Nat.add_sub_of_le (Nat.le_of_lt_succ p.succ.isLt))).hom
          (barGen k G (frontTuple p.succ.val (Nat.le_of_lt_succ p.succ.isLt) g) ⊗ₜ[k]
            barCell k G (groupCohomology.prefixProd p.succ.val g)
              (backTuple p.succ.val (n + 1 - p.succ.val)
                (Nat.add_sub_of_le (Nat.le_of_lt_succ p.succ.isLt)) g))) =
      (-Mid 0 + Gsum 0) + ∑ p : Fin (n + 1),
        (A p + Fsum p + Mid p +
          if hlt : p.val < n then -Mid ⟨p.val + 1, Nat.succ_lt_succ hlt⟩ +
            Gsum ⟨p.val + 1, Nat.succ_lt_succ hlt⟩ else 0) :=
    congrArg₂ (· + ·) hr0 (Finset.sum_congr rfl fun p _ ↦
      hcast p (n + 1 - p.succ.val) (Nat.succ_sub_succ n p.val) _)
  rw [hRHS_eq]
  have hshift :
      (∑ p : Fin (n + 1),
        if hlt : p.val < n then -Mid ⟨p.val + 1, Nat.succ_lt_succ hlt⟩ +
          Gsum ⟨p.val + 1, Nat.succ_lt_succ hlt⟩ else 0) =
      ∑ p : Fin n, (-Mid p.succ + Gsum p.succ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [Fin.val_castSucc, p.isLt, ↓reduceDIte]; rfl
  simp only [Finset.sum_add_distrib, hshift, Finset.sum_neg_distrib]
  have hG : Gsum 0 + ∑ p : Fin n, Gsum p.succ = ∑ p : Fin (n + 1), Gsum p :=
    (Fin.sum_univ_succ Gsum).symm
  have hM : Mid 0 + ∑ p : Fin n, Mid p.succ = ∑ p : Fin (n + 1), Mid p :=
    (Fin.sum_univ_succ Mid).symm
  have hcancel : -Mid 0 + -(∑ p : Fin n, Mid p.succ) + ∑ p : Fin (n + 1), Mid p = 0 := by
    rw [← neg_add, hM, neg_add_cancel]
  rw [← hG]
  calc (∑ x : Fin (n + 1), A x) + ((∑ x : Fin (n + 1), Fsum x) +
          (Gsum 0 + ∑ p : Fin n, Gsum p.succ))
      = (∑ x : Fin (n + 1), A x) + (∑ x : Fin (n + 1), Fsum x) +
          (Gsum 0 + ∑ p : Fin n, Gsum p.succ) + 0 := by rw [add_zero, add_assoc]
    _ = (∑ x : Fin (n + 1), A x) + (∑ x : Fin (n + 1), Fsum x) +
          (Gsum 0 + ∑ p : Fin n, Gsum p.succ) +
          (-Mid 0 + -(∑ p : Fin n, Mid p.succ) + ∑ p : Fin (n + 1), Mid p) := by rw [hcancel]
    _ = -Mid 0 + Gsum 0 +
          ((∑ x : Fin (n + 1), A x) + (∑ x : Fin (n + 1), Fsum x) + (∑ x : Fin (n + 1), Mid x) +
            (-(∑ p : Fin n, Mid p.succ) + ∑ p : Fin n, Gsum p.succ)) := by abel

variable (k G) in
/-- **Bar Alexander–Whitney diagonal**
`barComplex k G ⟶ HomologicalComplex.tensorObj (barComplex k G) (barComplex k G)`. -/
def barDiagonal :
    Rep.barComplex k G ⟶
      HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G) where
  f := barDiagonalF k G
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    exact (barDiagonalF_comm (k := k) (G := G) j).symm

private lemma barDiagonal_f_zero_comp_aug :
    (barDiagonal k G).f 0 ≫ barTensorAug k G = barAug k G := by
  refine Rep.free_ext k G _ _ _ fun g ↦ ?_
  have hg : g = Fin.elim0 := Subsingleton.elim _ _
  subst hg
  simp only [barDiagonal, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  change (barTensorAug k G).hom ((barDiagonalF k G 0).hom (barGen k G Fin.elim0)) =
    (barAug k G).hom (barGen k G Fin.elim0)
  rw [barDiagonalF_barGen, Fin.sum_univ_one]
  have h0 : (barTensorAug k G).hom
      ((ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) 0 0 0 rfl).hom
        (barGen k G Fin.elim0 ⊗ₜ[k] barCell k G 1 Fin.elim0)) =
      (barAug k G).hom (barGen k G Fin.elim0) * (barAug k G).hom (barCell k G 1 Fin.elim0) := by
    have := ConcreteCategory.congr_hom
      (congrArg (forget₂ (Rep k G) (ModuleCat k)).map (barTensorAug_ι_zero (k := k) (G := G)))
      (barGen k G Fin.elim0 ⊗ₜ[k] barCell k G 1 Fin.elim0)
    simpa [Rep.hom_tensorHom, TensorProduct.map_tmul, smul_eq_mul] using this
  have hfr : frontTuple 0 (Nat.le_refl 0) (Fin.elim0 : Fin 0 → G) = Fin.elim0 :=
    Subsingleton.elim _ _
  have hbk : backTuple 0 0 rfl (Fin.elim0 : Fin 0 → G) = Fin.elim0 :=
    Subsingleton.elim _ _
  simp only [Fin.val_zero, Nat.sub_zero, groupCohomology.prefixProd_zero, hfr, hbk]
  rw [h0, show barGen k G Fin.elim0 = barCell k G 1 Fin.elim0 from rfl, barAug_barCell, mul_one]

variable (k G) in
/-- Trivial-representation multiplication pairing `k ⊗ k ⟶ k` typed explicitly on `Rep.trivial`. -/
@[expose] def trivialPairing : Rep.trivial k G k ⊗ Rep.trivial k G k ⟶ Rep.trivial k G k :=
  (λ_ (Rep.trivial k G k)).hom

theorem trivialPairing_apply (a b : k) :
    (trivialPairing k G).hom (a ⊗ₜ[k] b) = a * b := smul_eq_mul a b

/-- Under `groupCohomology.inhomogeneousCochainsIso`, `TauCeti.ChainComplex.cup` along
`barDiagonal k G` equals `groupCohomology.trivialCup k G`. -/
theorem cup_barDiagonal_eq_trivialCup (p q n : ℕ) (h : p + q = n)
    (α : groupCohomology (Rep.trivial k G k) p) (β : groupCohomology (Rep.trivial k G k) q) :
    TauCeti.ChainComplex.cup k (barDiagonal k G) (trivialPairing k G) p q n h
      (HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso
        (Rep.trivial k G k)).hom p α)
      (HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso
        (Rep.trivial k G k)).hom q β) =
    HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso
      (Rep.trivial k G k)).hom n (groupCohomology.trivialCup k G p q n h α β) := by
  let T := Rep.trivial k G k
  let iso := groupCohomology.inhomogeneousCochainsIso T
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p α
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q β
  change TauCeti.ChainComplex.cup k (barDiagonal k G) (trivialPairing k G) p q n h
      (HomologicalComplex.homologyMap iso.hom p (groupCohomology.π T p a))
      (HomologicalComplex.homologyMap iso.hom q (groupCohomology.π T q b)) =
    HomologicalComplex.homologyMap iso.hom n
      (groupCohomology.trivialCup k G p q n h (groupCohomology.π T p a) (groupCohomology.π T q b))
  rw [groupCohomology.trivialCup_def, groupCohomology.cupWith_π_π]
  change TauCeti.ChainComplex.cup k (barDiagonal k G) (trivialPairing k G) p q n h
      (HomologicalComplex.homologyMap iso.hom p
        ((groupCohomology.inhomogeneousCochains T).homologyπ p a))
      (HomologicalComplex.homologyMap iso.hom q
        ((groupCohomology.inhomogeneousCochains T).homologyπ q b)) =
    HomologicalComplex.homologyMap iso.hom n
      ((groupCohomology.inhomogeneousCochains T).homologyπ n _)
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    TauCeti.ChainComplex.cup_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [TauCeti.ChainComplex.iCycles_cupCycles]
  have hia : ((Rep.barComplex k G).linearYonedaObj k T).iCycles p
      (HomologicalComplex.cyclesMap iso.hom p a) =
      (iso.hom.f p ((groupCohomology.inhomogeneousCochains T).iCycles p a) :
        (Rep.barComplex k G).X p ⟶ T) := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i]; rfl
  have hib : ((Rep.barComplex k G).linearYonedaObj k T).iCycles q
      (HomologicalComplex.cyclesMap iso.hom q b) =
      (iso.hom.f q ((groupCohomology.inhomogeneousCochains T).iCycles q b) :
        (Rep.barComplex k G).X q ⟶ T) := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i]; rfl
  have hin : ∀ hcoc, ((Rep.barComplex k G).linearYonedaObj k T).iCycles n
      (HomologicalComplex.cyclesMap iso.hom n
        (groupCohomology.cocyclesMk (groupCohomology.cochainCupWith (λ_ T).hom p q n h
          (groupCohomology.iCocycles T p a) (groupCohomology.iCocycles T q b)) hcoc)) =
      iso.hom.f n (groupCohomology.cochainCupWith (λ_ T).hom p q n h
        ((groupCohomology.inhomogeneousCochains T).iCycles p a)
        ((groupCohomology.inhomogeneousCochains T).iCycles q b)) := fun hcoc ↦ by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply,
      groupCohomology.iCocycles_mk]
  change TauCeti.ChainComplex.cupCochain k (barDiagonal k G) (trivialPairing k G) p q n h
      (((Rep.barComplex k G).linearYonedaObj k T).iCycles p
        (HomologicalComplex.cyclesMap iso.hom p a))
      (((Rep.barComplex k G).linearYonedaObj k T).iCycles q
        (HomologicalComplex.cyclesMap iso.hom q b)) =
    ((Rep.barComplex k G).linearYonedaObj k T).iCycles n
      (HomologicalComplex.cyclesMap iso.hom n _)
  rw [hia, hib, hin]
  let fp : (Rep.barComplex k G).X p ⟶ T :=
    iso.hom.f p ((groupCohomology.inhomogeneousCochains T).iCycles p a)
  let fq : (Rep.barComplex k G).X q ⟶ T :=
    iso.hom.f q ((groupCohomology.inhomogeneousCochains T).iCycles q b)
  change TauCeti.ChainComplex.cupCochain k (barDiagonal k G) (trivialPairing k G) p q n h fp fq =
    (iso.hom.f n (groupCohomology.cochainCupWith (λ_ T).hom p q n h
      ((groupCohomology.inhomogeneousCochains T).iCycles p a)
      ((groupCohomology.inhomogeneousCochains T).iCycles q b)) : (Rep.barComplex k G).X n ⟶ T)
  rw [TauCeti.ChainComplex.cupCochain_apply]
  refine Rep.free_ext k G _ _ _ fun g ↦ ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  change (TauCeti.ChainComplex.tensorCochain (trivialPairing k G) fp fq n).hom
      ((barDiagonalF k G n).hom (barGen k G g)) =
    ((iso.hom.f n) (groupCohomology.cochainCupWith (λ_ T).hom p q n h _ _)).hom (barGen k G g)
  rw [barDiagonalF_barGen, map_sum, Finset.sum_eq_single ⟨p, by omega⟩]
  · have hqeq : q = n - p := by omega
    have hkey : ∀ (q' : ℕ) (hq' : q = q') (hpq' : p + q' = n),
        (TauCeti.ChainComplex.tensorCochain (trivialPairing k G) fp fq n).hom
          ((ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) p q' n hpq').hom
            (barGen k G (frontTuple p (by omega) g) ⊗ₜ[k]
              barCell k G (groupCohomology.prefixProd p g) (backTuple p q' hpq' g))) =
        ((iso.hom.f n) (groupCohomology.cochainCupWith (λ_ T).hom p q n h
          ((groupCohomology.inhomogeneousCochains T).iCycles p a)
          ((groupCohomology.inhomogeneousCochains T).iCycles q b))).hom (barGen k G g) := by
      rintro _ rfl hpq'
      have hc : (TauCeti.ChainComplex.tensorCochain (trivialPairing k G) fp fq n).hom
          ((ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) p q n hpq').hom
            (barGen k G (frontTuple p (by omega) g) ⊗ₜ[k]
              barCell k G (groupCohomology.prefixProd p g) (backTuple p q hpq' g))) =
          (trivialPairing k G).hom
            (fp.hom (barGen k G (frontTuple p (by omega) g)) ⊗ₜ[k]
              fq.hom (barCell k G (groupCohomology.prefixProd p g) (backTuple p q hpq' g))) := by
        have h0 := congrArg (fun φ ↦ φ.hom (barGen k G (frontTuple p (by omega) g) ⊗ₜ[k]
          barCell k G (groupCohomology.prefixProd p g) (backTuple p q hpq' g)))
          (TauCeti.ChainComplex.ιTensorObj_tensorCochain (trivialPairing k G) fp fq n hpq')
        rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
          Representation.IntertwiningMap.comp_apply, Rep.hom_tensorHom] at h0
        change _ = (trivialPairing k G).hom
          (TensorProduct.map fp.hom.toLinearMap fq.hom.toLinearMap _) at h0
        rw [TensorProduct.map_tmul] at h0
        exact h0
      have hcell : fq.hom (barCell k G (groupCohomology.prefixProd p g) (backTuple p q hpq' g)) =
          fq.hom (barGen k G (backTuple p q hpq' g)) := by
        rw [barCell_eq_ρ_barGen, Rep.hom_comm_apply]; rfl
      have hiso_eval : ∀ (m : ℕ) (f : (Fin m → G) → T) (x : Fin m → G),
          (iso.hom.f m f).hom (barGen k G x) = f x := fun m f x ↦ by
        change (Representation.freeLift T.ρ f) (Finsupp.single x (MonoidAlgebra.single 1 1)) = f x
        rw [Representation.freeLift_single_single, map_one, one_apply_eq_self, one_smul]
      rw [hc, hcell]
      change (λ_ T).hom.hom ((iso.hom.f p _).hom (barGen k G _) ⊗ₜ[k]
          (iso.hom.f q _).hom (barGen k G _)) =
        (iso.hom.f n _).hom (barGen k G g)
      rw [hiso_eval, hiso_eval, hiso_eval, groupCohomology.cochainCupWith_apply,
        groupCohomology.cochainCup_apply]
      rfl
    exact hkey (n - p) hqeq _
  · rintro i - hi
    have hne : (i : ℕ) ≠ p := fun heq ↦ hi (Fin.ext heq)
    have hc := congrArg (fun φ ↦ φ.hom
        (barGen k G (frontTuple i.val (Nat.le_of_lt_succ i.isLt) g) ⊗ₜ[k]
          barCell k G (groupCohomology.prefixProd i.val g)
            (backTuple i.val (n - i.val) (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)) g)))
      (TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left (trivialPairing k G) fp fq
        (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)) hne)
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hc
    exact hc
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Universal Resolution-Independent Cup-Product Comparison Theorem**:
for *any* projective resolution `P` of `Rep.trivial k G k` and *any* chain diagonal
`D : P.complex ⟶ HomologicalComplex.tensorObj P.complex P.complex` preserving the augmentation,
`groupCohomologyIso (Rep.trivial k G k) _ P` intertwines `groupCohomology.trivialCup k G` with
`TauCeti.ChainComplex.cup k D (trivialPairing k G)`. -/
theorem groupCohomologyIso_trivialCup_eq_cup
    (P : ProjectiveResolution (Rep.trivial k G k))
    (D : P.complex ⟶ HomologicalComplex.tensorObj P.complex P.complex)
    (hD0 : D.f 0 ≫ HomologicalComplex.mapBifunctorDesc (fun p q h ↦
        have hp : p = 0 := by have hpq : p + q = 0 := h; omega
        have hq : q = 0 := by have hpq : p + q = 0 := h; omega
        ((P.complex.XIsoOfEq hp).hom ⊗ₘ (P.complex.XIsoOfEq hq).hom) ≫
          ((P.π.f 0 : P.complex.X 0 ⟶ Rep.trivial k G k) ⊗ₘ
            (P.π.f 0 : P.complex.X 0 ⟶ Rep.trivial k G k)) ≫
          (trivialPairing k G)) = (P.π.f 0 : P.complex.X 0 ⟶ Rep.trivial k G k))
    (p q n : ℕ) (h : p + q = n)
    (α : groupCohomology (Rep.trivial k G k) p) (β : groupCohomology (Rep.trivial k G k) q) :
    TauCeti.ChainComplex.cup k D (trivialPairing k G) p q n h
        ((groupCohomologyIso (Rep.trivial k G k) p P).hom α)
        ((groupCohomologyIso (Rep.trivial k G k) q P).hom β) =
      (groupCohomologyIso (Rep.trivial k G k) n P).hom
        (groupCohomology.trivialCup k G p q n h α β) := by
  let T := Rep.trivial k G k
  let ψ : P.complex ⟶ Rep.barComplex k G :=
    ProjectiveResolution.lift (𝟙 T) P (Rep.barResolution k G)
  have hψ0 : ψ.f 0 ≫ barAug k G = (P.π.f 0 : P.complex.X 0 ⟶ T) :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 T) P (Rep.barResolution k G)).trans
      (Category.comp_id _)
  let φ : Rep.barComplex k G ⟶ P.complex :=
    ProjectiveResolution.lift (𝟙 T) (Rep.barResolution k G) P
  have hφ0 : φ.f 0 ≫ (P.π.f 0 : P.complex.X 0 ⟶ T) = barAug k G :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 T) (Rep.barResolution k G) P).trans
      (Category.comp_id _)
  let Y : (ChainComplex (Rep k G) ℕ)ᵒᵖ ⥤ CochainComplex (ModuleCat k) ℕ :=
    TauCeti.ChainComplex.linearYonedaFunctor k T
  let YB := (Rep.barComplex k G).linearYonedaObj k T
  let YP := P.complex.linearYonedaObj k T
  have hhom_eq : ∀ m : ℕ,
      (groupCohomologyIso T m P).hom =
        HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso T).hom m ≫
          HomologicalComplex.homologyMap (K := YB) (L := YP) (Y.map ψ.op) m := fun m ↦ by
    have hinv : (groupCohomologyIso T m P).inv =
        HomologicalComplex.homologyMap (K := YP) (L := YB) (Y.map φ.op) m ≫
        HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso T).inv m := by
      rw [TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap T P φ hφ0 m]
      exact HomologicalComplex.homologyMap_comp (K := YP) (L := YB)
        (M := groupCohomology.inhomogeneousCochains T)
        (Y.map φ.op) (groupCohomology.inhomogeneousCochainsIso T).inv m
    have hψφ : Nonempty (Homotopy (φ ≫ ψ) (𝟙 (Rep.barComplex k G))) := by
      refine ⟨ProjectiveResolution.liftHomotopy (P := Rep.barResolution k G)
        (Q := Rep.barResolution k G) (𝟙 T) (φ ≫ ψ) (𝟙 (Rep.barComplex k G)) ?_ ?_⟩
      · refine HomologicalComplex.Hom.ext (funext fun i ↦ ?_)
        cases i with
        | zero =>
          change (φ.f 0 ≫ ψ.f 0) ≫ barAug k G = barAug k G ≫ 𝟙 T
          rw [Category.assoc, hψ0]; exact hφ0.trans (Category.comp_id _).symm
        | succ r =>
          exact (HomologicalComplex.isZero_single_obj_X _ 0 _ (r + 1) r.succ_ne_zero).eq_of_tgt _ _
      · refine HomologicalComplex.Hom.ext (funext fun i ↦ ?_)
        cases i with
        | zero =>
          exact (Category.id_comp (barAug k G)).trans (Category.comp_id (barAug k G)).symm
        | succ r =>
          exact (HomologicalComplex.isZero_single_obj_X _ 0 _ (r + 1) r.succ_ne_zero).eq_of_tgt _ _
    obtain ⟨H⟩ := hψφ
    have hcomp_id :
        HomologicalComplex.homologyMap (K := YB) (L := YP) (Y.map ψ.op) m ≫
          HomologicalComplex.homologyMap (K := YP) (L := YB) (Y.map φ.op) m = 𝟙 _ := by
      have h1 : HomologicalComplex.homologyMap (K := YB) (L := YP) (Y.map ψ.op) m ≫
            HomologicalComplex.homologyMap (K := YP) (L := YB) (Y.map φ.op) m =
          HomologicalComplex.homologyMap (K := YB) (L := YB) (Y.map (φ ≫ ψ).op) m := by
        rw [op_comp, Functor.map_comp]
        exact (HomologicalComplex.homologyMap_comp (K := YB) (L := YP) (M := YB)
          (Y.map ψ.op) (Y.map φ.op) m).symm
      have hH := (H.linearYonedaFunctorMap k T).homologyMap_eq m
      have hid : Y.map (𝟙 (Rep.barComplex k G)).op = 𝟙 _ := Y.map_id _
      exact h1.trans (hH.trans (by rw [hid]; exact HomologicalComplex.homologyMap_id _ m))
    rw [← cancel_mono (groupCohomologyIso T m P).inv, Iso.hom_inv_id, hinv]
    calc 𝟙 (groupCohomology T m)
        = HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso T).hom m ≫
            (𝟙 _) ≫
            HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso T).inv m := by
          rw [Category.id_comp, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
            HomologicalComplex.homologyMap_id]; rfl
      _ = HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso T).hom m ≫
            (HomologicalComplex.homologyMap (K := YB) (L := YP) (Y.map ψ.op) m ≫
              HomologicalComplex.homologyMap (K := YP) (L := YB) (Y.map φ.op) m) ≫
            HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso T).inv m := by
          rw [hcomp_id]
      _ = _ := by simp only [Category.assoc]
  have haug_comm :
      (D ≫ HomologicalComplex.tensorHom ψ ψ).f 0 ≫ barTensorAug k G =
      (ψ ≫ barDiagonal k G).f 0 ≫ barTensorAug k G := by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      barDiagonal_f_zero_comp_aug, hψ0]
    let π0 : P.complex.X 0 ⟶ T := P.π.f 0
    have htensor_aug : (HomologicalComplex.tensorHom ψ ψ).f 0 ≫ barTensorAug k G =
        HomologicalComplex.mapBifunctorDesc (fun p q h ↦
          have hp : p = 0 := by have hpq : p + q = 0 := h; omega
          have hq : q = 0 := by have hpq : p + q = 0 := h; omega
          ((P.complex.XIsoOfEq hp).hom ⊗ₘ (P.complex.XIsoOfEq hq).hom) ≫
            (π0 ⊗ₘ π0) ≫ trivialPairing k G) := by
      refine HomologicalComplex.mapBifunctor.hom_ext fun r s hrs ↦ ?_
      have hrs' : r + s = 0 := hrs
      have hr : r = 0 := by omega
      have hs : s = 0 := by omega
      subst hr; subst hs
      rw [HomologicalComplex.ι_tensorHom_assoc, barTensorAug_ι_zero,
        HomologicalComplex.ι_mapBifunctorDesc, tensorHom_comp_tensorHom_assoc]
      have hψ0' : ψ.f 0 ≫ barAug k G = π0 := hψ0
      rw [hψ0']
      change (π0 ⊗ₘ π0) ≫ trivialPairing k G =
        ((P.complex.XIsoOfEq rfl).hom ⊗ₘ (P.complex.XIsoOfEq rfl).hom) ≫
          (π0 ⊗ₘ π0) ≫ trivialPairing k G
      rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, tensorHom_id, id_whiskerRight,
        Category.id_comp]
    rw [htensor_aug]
    exact hD0
  have : ∀ m, Projective (P.complex.X m) := P.projective
  obtain ⟨Hdiag⟩ := exists_homotopy_of_exact_aug (barTensorAug k G) barTensor_d_comp_aug
    barTensor_exact_zero barTensor_exact_succ haug_comm
  rw [hhom_eq p, hhom_eq q, hhom_eq n, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  have hnat := TauCeti.ChainComplex.cup_naturality (k := k)
    (D := D ≫ HomologicalComplex.tensorHom ψ ψ)
    (μ := trivialPairing k G) (D' := D) (e := 𝟙 P.complex) (f := ψ) (g := ψ)
    (by simp) p q n h
    (HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso T).hom p α)
    (HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso T).hom q β)
  have hid_hom : HomologicalComplex.homologyMap
      (K := P.complex.linearYonedaObj k T) (L := P.complex.linearYonedaObj k T)
      ((TauCeti.ChainComplex.linearYonedaFunctor k T).map (𝟙 P.complex).op) n = 𝟙 _ := by
    have hid : ((TauCeti.ChainComplex.linearYonedaFunctor k T).map (𝟙 P.complex).op) = 𝟙 _ :=
      (TauCeti.ChainComplex.linearYonedaFunctor k T).map_id _
    rw [hid]
    exact HomologicalComplex.homologyMap_id _ n
  rw [hid_hom, ModuleCat.id_apply] at hnat
  exact hnat.trans <|
    (TauCeti.ChainComplex.cup_eq_of_homotopy (D ≫ HomologicalComplex.tensorHom ψ ψ)
      (trivialPairing k G) Hdiag p q n h _ _).trans <|
    (TauCeti.ChainComplex.cup_precomp (barDiagonal k G) (trivialPairing k G) ψ p q n h _ _).trans <|
    congrArg _ (cup_barDiagonal_eq_trivialCup p q n h α β)

/-- Under `groupCohomologyIso (Rep.trivial k G k) 0 P`, the degree-zero unit
`(H0IsoOfIsTrivial _).inv 1` maps to the cohomology class of the augmentation `P.π.f 0`. -/
theorem groupCohomologyIso_zero_unit (P : ProjectiveResolution (Rep.trivial k G k)) :
    (groupCohomologyIso (Rep.trivial k G k) 0 P).hom
        ((groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)) =
      (P.complex.linearYonedaObj k (Rep.trivial k G k)).homologyπ 0
        ((P.complex.linearYonedaObj k (Rep.trivial k G k)).cyclesMk
          (P.π.f 0 : (P.complex.linearYonedaObj k (Rep.trivial k G k)).X 0) 1 (by simp)
          (by
            change P.complex.d 1 0 ≫ (P.π.f 0 : P.complex.X 0 ⟶ Rep.trivial k G k) = 0
            exact P.complex_d_comp_π_f_zero)) := by
  let T := Rep.trivial k G k
  let π0 : (P.complex.linearYonedaObj k T).X 0 := (P.π.f 0 : P.complex.X 0 ⟶ T)
  let z0 : (P.complex.linearYonedaObj k T).cycles 0 :=
    (P.complex.linearYonedaObj k T).cyclesMk π0 1 (by simp)
      (by
        change P.complex.d 1 0 ≫ (P.π.f 0 : P.complex.X 0 ⟶ T) = 0
        exact P.complex_d_comp_π_f_zero)
  let φ : Rep.barComplex k G ⟶ P.complex :=
    ProjectiveResolution.lift (𝟙 T) (Rep.barResolution k G) P
  have hφ0 : φ.f 0 ≫ (P.π.f 0 : P.complex.X 0 ⟶ T) = barAug k G :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 T) (Rep.barResolution k G) P).trans
      (Category.comp_id _)
  apply (ModuleCat.mono_iff_injective (groupCohomologyIso T 0 P).inv).mp inferInstance
  rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  have hinv : (groupCohomologyIso T 0 P).inv =
      HomologicalComplex.homologyMap
        (K := P.complex.linearYonedaObj k T)
        (L := (Rep.barComplex k G).linearYonedaObj k T)
        ((TauCeti.ChainComplex.linearYonedaFunctor k T).map φ.op) 0 ≫
      HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso T).inv 0 := by
    rw [TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap T P φ hφ0 0]
    exact HomologicalComplex.homologyMap_comp
      (K := P.complex.linearYonedaObj k T)
      (L := (Rep.barComplex k G).linearYonedaObj k T)
      (M := groupCohomology.inhomogeneousCochains T)
      ((TauCeti.ChainComplex.linearYonedaFunctor k T).map φ.op)
      (groupCohomology.inhomogeneousCochainsIso T).inv 0
  change (groupCohomology.H0IsoOfIsTrivial T).inv 1 =
    (groupCohomologyIso T 0 P).inv ((P.complex.linearYonedaObj k T).homologyπ 0 z0)
  rw [hinv, ConcreteCategory.comp_apply,
    TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    ← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply]
  apply (ModuleCat.mono_iff_injective (groupCohomology.H0IsoOfIsTrivial T).hom).mp inferInstance
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  let z1 : (groupCohomology.inhomogeneousCochains T).cycles 0 :=
    HomologicalComplex.cyclesMap (groupCohomology.inhomogeneousCochainsIso T).inv 0
      (HomologicalComplex.cyclesMap
        (K := P.complex.linearYonedaObj k T)
        (L := (Rep.barComplex k G).linearYonedaObj k T)
        ((TauCeti.ChainComplex.linearYonedaFunctor k T).map φ.op) 0 z0)
  have hval : ((groupCohomology.inhomogeneousCochains T).iCycles 0 z1) Fin.elim0 = 1 := by
    dsimp only [z1]
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply,
      TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply]
    have hi0 : (P.complex.linearYonedaObj k T).iCycles 0 z0 = π0 :=
      (P.complex.linearYonedaObj k T).i_cyclesMk π0 1 (by simp) _
    rw [hi0]
    have hφ0' : φ.f 0 ≫ π0 = barAug k G := hφ0
    change ((groupCohomology.inhomogeneousCochainsIso T).inv.f 0 (φ.f 0 ≫ π0)) Fin.elim0 = 1
    rw [hφ0']
    exact barAug_barCell (k := k) (G := G) 1 Fin.elim0
  symm
  change ((groupCohomology.cocyclesIso₀ T).hom
    ((groupCohomology.inhomogeneousCochains T).isoHomologyπ₀.inv
      ((groupCohomology.inhomogeneousCochains T).homologyπ 0 z1))).1 = 1
  have hπ : ((groupCohomology.inhomogeneousCochains T).isoHomologyπ₀.inv
      ((groupCohomology.inhomogeneousCochains T).homologyπ 0 z1)) = z1 := by
    change ((groupCohomology.inhomogeneousCochains T).isoHomologyπ₀.hom ≫
      (groupCohomology.inhomogeneousCochains T).isoHomologyπ₀.inv) z1 = z1
    rw [Iso.hom_inv_id, ModuleCat.id_apply]
  rw [hπ]
  exact (groupCohomology.cocyclesIso₀_hom_comp_f_apply T z1).trans hval

end BarDiagonalAndComparison

end PaperLib.Algebra.KTheory.QuillenFiniteField
