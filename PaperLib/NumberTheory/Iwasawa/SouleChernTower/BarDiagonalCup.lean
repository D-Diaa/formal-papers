/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Homological.CupProduct.Basic
public import TauCeti.Algebra.Homology.Monoidal.Cup

import Mathlib.Tactic.Abel

/-!
# Bar-Resolution Alexander–Whitney Diagonal and Inhomogeneous Cup Comparison

Following K. S. Brown (*Cohomology of Groups*, GTM **87**, Springer, 1982, Ch. V, §3), this module
constructs the explicit `G`-equivariant Alexander–Whitney diagonal `standardDiagonal` on
`Rep.standardComplex k G`, transports it along `Rep.barComplex.isoStandardComplex k G` to
`barDiagonal` on `Rep.barComplex k G`, proves its augmentation compatibility `barDiagonal_aug`, and
proves that under `groupCohomology.inhomogeneousCochainsIso.inv` the resulting `ChainComplex.cup`
coincides on the nose with `groupCohomology.cupWith`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex TauCeti
open scoped BigOperators MonoidAlgebra TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.BarDiagonalCup

universe u

/-- Upgrades a `k`-linear pairing `μ : M ⊗ N ⟶ P` in `ModuleCat k` to a `G`-equivariant pairing
of trivial representations `Rep.trivial k G M ⊗ Rep.trivial k G N ⟶ Rep.trivial k G P`
(`\label{def:sct-ccb-triv-pair}`). -/
@[expose] def trivialRepPairing {k G : Type u} [CommRing k] [Group G]
    {M N P : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P]
    (μ : ModuleCat.of k M ⊗ ModuleCat.of k N ⟶ ModuleCat.of k P) :
    Rep.trivial k G M ⊗ Rep.trivial k G N ⟶ Rep.trivial k G P :=
  Rep.ofHom
    { toLinearMap := μ.hom
      isIntertwining' := fun g ↦ LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul x y =>
          change μ.hom ((1 : Module.End k M) x ⊗ₜ[k] (1 : Module.End k N) y) =
            (1 : Module.End k P) (μ.hom (x ⊗ₜ[k] y))
          simp
        | add z₁ z₂ ih₁ ih₂ =>
          simp only [map_add, ih₁, ih₂] }

/-- Pointwise evaluation of `trivialRepPairing` on pure tensors
(`\label{def:sct-ccb-triv-pair}`). -/
theorem trivialRepPairing_tmul {k G : Type u} [CommRing k] [Group G]
    {M N P : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P]
    (μ : ModuleCat.of k M ⊗ ModuleCat.of k N ⟶ ModuleCat.of k P) (x : M) (y : N) :
    (trivialRepPairing (G := G) μ).hom (x ⊗ₜ[k] y) = μ.hom (x ⊗ₜ[k] y) :=
  rfl

/-! ### 1. Standard-Resolution and Bar-Resolution Alexander–Whitney Diagonals -/

section BarDiagonal

variable (k G : Type u) [CommRing k] [Group G]

private def frontTuple {n : ℕ} (a : ℕ) (ha : a ≤ n) (h : Fin (n + 1) → G) : Fin (a + 1) → G :=
  fun i ↦ h ⟨i.1, by omega⟩

private def backTuple {n : ℕ} (a b : ℕ) (hab : a + b = n) (h : Fin (n + 1) → G) :
    Fin (b + 1) → G :=
  fun j ↦ h ⟨a + j.1, by omega⟩

private theorem frontTuple_smul {n a : ℕ} (ha : a ≤ n) (g : G) (h : Fin (n + 1) → G) :
    frontTuple G a ha (g • h) = g • frontTuple G a ha h :=
  rfl

private theorem backTuple_smul {n a b : ℕ} (hab : a + b = n) (g : G) (h : Fin (n + 1) → G) :
    backTuple G a b hab (g • h) = g • backTuple G a b hab h :=
  rfl

/-- Degree-`n` component of the Alexander–Whitney diagonal on `Rep.standardComplex k G`
(`\label{def:sct-ccb-std-diag}`). -/
def standardDiagonalF (n : ℕ) :
    (Rep.standardComplex k G).X n ⟶
      (HomologicalComplex.tensorObj (Rep.standardComplex k G) (Rep.standardComplex k G)).X n :=
  let S := Rep.standardComplex k G
  let toLin : k[Fin (n + 1) → G] →ₗ[k] ((HomologicalComplex.tensorObj S S).X n).V :=
    (Finsupp.lift _ k (Fin (n + 1) → G) fun h ↦
      ∑ p : Fin (n + 1),
        (ιTensorObj S S p.1 (n - p.1) n (by omega)).hom
          (MonoidAlgebra.single (frontTuple G p.1 (by omega) h) (1 : k) ⊗ₜ[k]
            MonoidAlgebra.single (backTuple G p.1 (n - p.1) (by omega) h) (1 : k))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  Rep.ofHom
    { toLinearMap := toLin
      isIntertwining' := fun g ↦
        MonoidAlgebra.lhom_ext' fun (h : Fin (n + 1) → G) ↦ LinearMap.ext_ring <| by
          change toLin (((S.X n).ρ g) (MonoidAlgebra.single h 1)) =
            ((HomologicalComplex.tensorObj S S).X n).ρ g (toLin (MonoidAlgebra.single h 1))
          have hact : ((S.X n).ρ g) (MonoidAlgebra.single h (1 : k)) =
              MonoidAlgebra.single (g • h) (1 : k) :=
            Representation.ofMulAction_single (k := k) (G := G) (H := Fin (n + 1) → G) g h (1 : k)
          rw [hact]
          simp only [toLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.lift_apply,
            Finsupp.sum_single_index, one_smul, map_sum, zero_smul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hint := LinearMap.congr_fun
            ((ιTensorObj S S p.1 (n - p.1) n (by omega)).hom.isIntertwining' g)
            (MonoidAlgebra.single (frontTuple G p.1 (by omega) h) (1 : k) ⊗ₜ[k]
              MonoidAlgebra.single (backTuple G p.1 (n - p.1) (by omega) h) (1 : k))
          have hact1 : (S.X p.1).ρ g
              (MonoidAlgebra.single (frontTuple G p.1 (by omega) h) (1 : k)) =
              MonoidAlgebra.single (g • frontTuple G p.1 (by omega) h) (1 : k) :=
            Representation.ofMulAction_single (k := k) (G := G)
              (H := Fin (p.1 + 1) → G) g _ (1 : k)
          have hact2 : (S.X (n - p.1)).ρ g
              (MonoidAlgebra.single (backTuple G p.1 (n - p.1) (by omega) h) (1 : k)) =
              MonoidAlgebra.single (g • backTuple G p.1 (n - p.1) (by omega) h) (1 : k) :=
            Representation.ofMulAction_single (k := k) (G := G)
              (H := Fin (n - p.1 + 1) → G) g _ (1 : k)
          exact (congrArg (ιTensorObj S S p.1 (n - p.1) n (by omega)).hom (by
            change _ =
              (S.X p.1).ρ g (MonoidAlgebra.single (frontTuple G p.1 (by omega) h) (1 : k)) ⊗ₜ[k]
                (S.X (n - p.1)).ρ g
                  (MonoidAlgebra.single (backTuple G p.1 (n - p.1) (by omega) h) (1 : k))
            rw [hact1, hact2, frontTuple_smul, backTuple_smul]
            rfl)).trans hint }

private theorem standardDiagonalF_single (n : ℕ) (h : Fin (n + 1) → G) :
    (standardDiagonalF k G n).hom
        (MonoidAlgebra.single h (1 : k) : ((Rep.standardComplex k G).X n).V) =
      ∑ p : Fin (n + 1),
        (ιTensorObj (Rep.standardComplex k G) (Rep.standardComplex k G) p.1 (n - p.1) n
          (by omega)).hom
          (MonoidAlgebra.single (frontTuple G p.1 (by omega) h) (1 : k) ⊗ₜ[k]
            MonoidAlgebra.single (backTuple G p.1 (n - p.1) (by omega) h) (1 : k)) := by
  change ((Finsupp.lift _ k (Fin (n + 1) → G) _)
    (MonoidAlgebra.coeffLinearEquiv k (MonoidAlgebra.single h (1 : k)))) = _
  simp only [MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.lift_apply, Finsupp.sum_single_index, one_smul, zero_smul]

private theorem standardDiagonalF_comm (n : ℕ) :
    standardDiagonalF k G (n + 1) ≫
        (HomologicalComplex.tensorObj (Rep.standardComplex k G)
          (Rep.standardComplex k G)).d (n + 1) n =
      (Rep.standardComplex k G).d (n + 1) n ≫ standardDiagonalF k G n := by
  let S := Rep.standardComplex k G
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    MonoidAlgebra.lhom_ext' fun (h : Fin (n + 2) → G) ↦ LinearMap.ext_ring <| ?_
  change (standardDiagonalF k G (n + 1) ≫
      (HomologicalComplex.tensorObj S S).d (n + 1) n).hom (MonoidAlgebra.single h 1) =
    (S.d (n + 1) n ≫ standardDiagonalF k G n).hom (MonoidAlgebra.single h 1)
  have hd_eq : (HomologicalComplex.tensorObj S S).d (n + 1) n =
      mapBifunctor.D₁ S S (curriedTensor (Rep.{u} k G)) (ComplexShape.down ℕ) (n + 1) n +
        mapBifunctor.D₂ S S (curriedTensor (Rep.{u} k G)) (ComplexShape.down ℕ) (n + 1) n :=
    mapBifunctor.d_eq _ _ _ _ _ _
  have hD₁_zero : ∀ v,
      (ιTensorObj S S 0 (n + 1) (n + 1) (by omega) ≫
        mapBifunctor.D₁ S S (curriedTensor (Rep.{u} k G))
          (ComplexShape.down ℕ) (n + 1) n).hom v = 0 := fun v ↦ by
    rw [ChainComplex.ιTensorObj_D₁_zero]
    rfl
  have hD₁_succ : ∀ (r : ℕ) (hr : r + 1 ≤ n + 1) (v),
      (ιTensorObj S S (r + 1) (n - r) (n + 1) (by omega) ≫
        mapBifunctor.D₁ S S (curriedTensor (Rep.{u} k G))
          (ComplexShape.down ℕ) (n + 1) n).hom v =
        ((S.d (r + 1) r ▷ S.X (n - r)) ≫
          ιTensorObj S S r (n - r) n (by omega)).hom v := fun r hr v ↦
    congrArg (fun f ↦ f.hom v) (ChainComplex.ιTensorObj_D₁_succ S S r (n - r) n (by omega))
  have hD₂_zero : ∀ v,
      (ιTensorObj S S (n + 1) 0 (n + 1) (by omega) ≫
        mapBifunctor.D₂ S S (curriedTensor (Rep.{u} k G))
          (ComplexShape.down ℕ) (n + 1) n).hom v = 0 := fun v ↦ by
    rw [ChainComplex.ιTensorObj_D₂_zero]
    rfl
  let sumRep : ∀ {A : Rep.{u} k G} {ι : Type} [Fintype ι], (ι → A.V) → A.V :=
    fun {_ _ _} f ↦ ∑ i, f i
  let smulRep : ∀ {A : Rep.{u} k G}, k → A.V → A.V :=
    fun {_} c x ↦ c • x
  have hsmul_tmul : ∀ {A B : Rep.{u} k G} (c : k) (x : A.V) (y : B.V),
      (smulRep (A := A) c x) ⊗ₜ[k] y =
        smulRep (A := A ⊗ B) c (x ⊗ₜ[k] y : (A ⊗ B : Rep.{u} k G).V) := fun {_ _} c x y ↦
    TensorProduct.smul_tmul' c x y
  have htmul_smul : ∀ {A B : Rep.{u} k G} (c : k) (x : A.V) (y : B.V),
      x ⊗ₜ[k] (smulRep (A := B) c y) =
        smulRep (A := A ⊗ B) c (x ⊗ₜ[k] y : (A ⊗ B : Rep.{u} k G).V) := fun {_ _} c x y ↦
    TensorProduct.tmul_smul c x y
  have hmap_smul : ∀ {A B : Rep.{u} k G} (φ : A ⟶ B) (c : k) (x : A.V),
      φ.hom (smulRep (A := A) c x) = smulRep (A := B) c (φ.hom x) := fun {_ _} φ c x ↦
    map_smul φ.hom c x
  have hd_eval : ∀ (m : ℕ) (w : Fin (m + 2) → G),
      (S.d (m + 1) m).hom (MonoidAlgebra.single w (1 : k) : (S.X (m + 1)).V) =
        sumRep (A := S.X m)
          (fun p : Fin (m + 2) ↦
            (MonoidAlgebra.single (w ∘ p.succAbove) ((-1 : k) ^ p.1) : (S.X m).V)) :=
    fun m w ↦
      (LinearMap.congr_fun (Rep.standardComplex.d_eq k G m)
        (MonoidAlgebra.single w (1 : k))).trans (Rep.standardComplex.d_of w)
  have hsum_tmul : ∀ {A B : Rep.{u} k G} {ι : Type} [Fintype ι] (f : ι → A.V) (y : B.V),
      (sumRep (A := A) f) ⊗ₜ[k] y =
        ∑ i : ι, (f i ⊗ₜ[k] y : (A ⊗ B : Rep.{u} k G).V) := fun {_ _ _ _} f y ↦
    TensorProduct.sum_tmul Finset.univ f y
  have htmul_sum : ∀ {A B : Rep.{u} k G} {ι : Type} [Fintype ι] (x : A.V) (f : ι → B.V),
      x ⊗ₜ[k] (sumRep (A := B) f) =
        ∑ i : ι, (x ⊗ₜ[k] f i : (A ⊗ B : Rep.{u} k G).V) := fun {_ _ _ _} x f ↦
    TensorProduct.tmul_sum x Finset.univ f
  have hmap_sum : ∀ {A B : Rep.{u} k G} {ι : Type} [Fintype ι] (φ : A ⟶ B) (f : ι → A.V),
      φ.hom (sumRep (A := A) f) = ∑ i : ι, φ.hom (f i) := fun {_ _ _ _} φ f ↦
    map_sum φ.hom f Finset.univ
  have hD₁_succ' : ∀ (r : ℕ) (hr : r ≤ n) (b : ℕ) (hb : b = n - r)
      (hsum : (r + 1) + b = n + 1) (u : Fin (r + 2) → G) (w : Fin (b + 1) → G),
      (mapBifunctor.D₁ S S (curriedTensor (Rep.{u} k G)) (ComplexShape.down ℕ) (n + 1) n).hom
          ((ιTensorObj S S (r + 1) b (n + 1) hsum).hom
            ((MonoidAlgebra.single u (1 : k) : (S.X (r + 1)).V) ⊗ₜ[k]
              (MonoidAlgebra.single w (1 : k) : (S.X b).V))) =
        ∑ i : Fin (r + 2),
          ((-1 : k) ^ i.1) • (ιTensorObj S S r (n - r) n (by omega)).hom
            ((MonoidAlgebra.single (u ∘ i.succAbove) (1 : k) : (S.X r).V) ⊗ₜ[k]
              (MonoidAlgebra.single (fun l : Fin (n - r + 1) ↦ w ⟨l.1, by omega⟩) (1 : k) :
                (S.X (n - r)).V)) := by
    intro r hr b hb hsum u w
    subst hb
    have hstep := hD₁_succ r (by omega)
      ((MonoidAlgebra.single u (1 : k) : (S.X (r + 1)).V) ⊗ₜ[k]
        (MonoidAlgebra.single w (1 : k) : (S.X (n - r)).V))
    refine hstep.trans ?_
    change (ιTensorObj S S r (n - r) n (by omega)).hom
      (((S.d (r + 1) r).hom (MonoidAlgebra.single u (1 : k) : (S.X (r + 1)).V)) ⊗ₜ[k]
        (MonoidAlgebra.single w (1 : k) : (S.X (n - r)).V)) = _
    refine (congrArg (fun v : (S.X r).V ↦ (ιTensorObj S S r (n - r) n (by omega)).hom
        (v ⊗ₜ[k] (MonoidAlgebra.single w (1 : k) : (S.X (n - r)).V))) (hd_eval r u)).trans ?_
    refine (congrArg (ιTensorObj S S r (n - r) n (by omega)).hom
      (hsum_tmul (A := S.X r) (B := S.X (n - r)) _ _)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsm : (MonoidAlgebra.single (u ∘ i.succAbove) ((-1 : k) ^ i.1) : (S.X r).V) =
        smulRep (A := S.X r) ((-1 : k) ^ i.1)
          (MonoidAlgebra.single (u ∘ i.succAbove) (1 : k) : (S.X r).V) := by
      change MonoidAlgebra.single (u ∘ i.succAbove) ((-1 : k) ^ i.1) =
        ((-1 : k) ^ i.1) • MonoidAlgebra.single (u ∘ i.succAbove) (1 : k)
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    refine (congrArg (fun v : (S.X r).V ↦ (ιTensorObj S S r (n - r) n (by omega)).hom
        (v ⊗ₜ[k] (MonoidAlgebra.single w (1 : k) : (S.X (n - r)).V))) hsm).trans ?_
    refine (congrArg (ιTensorObj S S r (n - r) n (by omega)).hom
      (hsmul_tmul (A := S.X r) (B := S.X (n - r)) _ _ _)).trans ?_
    exact (hmap_smul (ιTensorObj S S r (n - r) n (by omega)) _ _).trans rfl
  have hD₂_zero' : ∀ (b : ℕ) (hb : b = 0) (hsum : (n + 1) + b = n + 1)
      (v : ((S.X (n + 1) ⊗ S.X b : Rep.{u} k G)).V),
      (mapBifunctor.D₂ S S (curriedTensor (Rep.{u} k G)) (ComplexShape.down ℕ) (n + 1) n).hom
        ((ιTensorObj S S (n + 1) b (n + 1) hsum).hom v) = 0 := by
    intro b hb hsum v
    subst hb
    exact hD₂_zero v
  have hD₂_succ : ∀ (r : ℕ) (hr : r ≤ n) (b : ℕ) (hb : b = n - r + 1)
      (hsum : r + b = n + 1) (u : Fin (r + 1) → G) (w : Fin (b + 1) → G),
      (mapBifunctor.D₂ S S (curriedTensor (Rep.{u} k G)) (ComplexShape.down ℕ) (n + 1) n).hom
          ((ιTensorObj S S r b (n + 1) hsum).hom
            ((MonoidAlgebra.single u (1 : k) : (S.X r).V) ⊗ₜ[k]
              (MonoidAlgebra.single w (1 : k) : (S.X b).V))) =
        ∑ j : Fin (n - r + 2),
          ((-1 : k) ^ (r + j.1)) • (ιTensorObj S S r (n - r) n (by omega)).hom
            ((MonoidAlgebra.single u (1 : k) : (S.X r).V) ⊗ₜ[k]
              (MonoidAlgebra.single (fun l : Fin (n - r + 1) ↦ w ⟨(j.succAbove l).1, by omega⟩)
                (1 : k) : (S.X (n - r)).V)) := by
    intro r hr b hb hsum u w
    subst hb
    have hstep := congrArg (fun f ↦ f.hom
      ((MonoidAlgebra.single u (1 : k) : (S.X r).V) ⊗ₜ[k]
        (MonoidAlgebra.single w (1 : k) : (S.X (n - r + 1)).V)))
      (ChainComplex.ιTensorObj_D₂_succ S S r (n - r) n (by omega))
    refine hstep.trans ?_
    change ((-1 : ℤ) ^ r) • (ιTensorObj S S r (n - r) n (by omega)).hom
      ((MonoidAlgebra.single u (1 : k) : (S.X r).V) ⊗ₜ[k]
        ((S.d (n - r + 1) (n - r)).hom (MonoidAlgebra.single w (1 : k) : (S.X (n - r + 1)).V))) =
      _
    refine (congrArg (fun v : (S.X (n - r)).V ↦ ((-1 : ℤ) ^ r) •
        (ιTensorObj S S r (n - r) n (by omega)).hom
          ((MonoidAlgebra.single u (1 : k) : (S.X r).V) ⊗ₜ[k] v)) (hd_eval (n - r) w)).trans ?_
    refine (congrArg (fun t ↦ ((-1 : ℤ) ^ r) • (ιTensorObj S S r (n - r) n (by omega)).hom t)
      (htmul_sum (A := S.X r) (B := S.X (n - r)) _ _)).trans ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsm : (MonoidAlgebra.single (w ∘ j.succAbove) ((-1 : k) ^ j.1) : (S.X (n - r)).V) =
        smulRep (A := S.X (n - r)) ((-1 : k) ^ j.1)
          (MonoidAlgebra.single (w ∘ j.succAbove) (1 : k) : (S.X (n - r)).V) := by
      change MonoidAlgebra.single (w ∘ j.succAbove) ((-1 : k) ^ j.1) =
        ((-1 : k) ^ j.1) • MonoidAlgebra.single (w ∘ j.succAbove) (1 : k)
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hstep1 : (ιTensorObj S S r (n - r) n (by omega)).hom
          ((MonoidAlgebra.single u (1 : k) : (S.X r).V) ⊗ₜ[k]
            (MonoidAlgebra.single (w ∘ j.succAbove) ((-1 : k) ^ j.1) : (S.X (n - r)).V)) =
        ((-1 : k) ^ j.1) • (ιTensorObj S S r (n - r) n (by omega)).hom
          ((MonoidAlgebra.single u (1 : k) : (S.X r).V) ⊗ₜ[k]
            (MonoidAlgebra.single (w ∘ j.succAbove) (1 : k) : (S.X (n - r)).V)) :=
      (congrArg (fun v : (S.X (n - r)).V ↦ (ιTensorObj S S r (n - r) n (by omega)).hom
        ((MonoidAlgebra.single u (1 : k) : (S.X r).V) ⊗ₜ[k] v)) hsm).trans
        ((congrArg (ιTensorObj S S r (n - r) n (by omega)).hom
          (htmul_smul (A := S.X r) (B := S.X (n - r)) _ _ _)).trans
          (hmap_smul (ιTensorObj S S r (n - r) n (by omega)) _ _))
    rw [hstep1, ← Int.cast_smul_eq_zsmul k, Int.cast_pow,
      Int.cast_neg, Int.cast_one, smul_smul, ← pow_add]
    rfl
  have hLHS : (standardDiagonalF k G (n + 1) ≫
        (HomologicalComplex.tensorObj S S).d (n + 1) n).hom (MonoidAlgebra.single h 1) =
      (∑ r : Fin (n + 1), ∑ i : Fin (r.1 + 2),
        ((-1 : k) ^ i.1) • (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
          (MonoidAlgebra.single (frontTuple G (r.1 + 1) (by omega) h ∘ i.succAbove) 1 ⊗ₜ[k]
            MonoidAlgebra.single (backTuple G (r.1 + 1) (n - r.1) (by omega) h) 1)) +
      (∑ r : Fin (n + 1), ∑ j : Fin (n - r.1 + 2),
        ((-1 : k) ^ (r.1 + j.1)) • (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
          (MonoidAlgebra.single (frontTuple G r.1 (by omega) h) 1 ⊗ₜ[k]
            MonoidAlgebra.single (fun l : Fin (n - r.1 + 1) ↦
              backTuple G r.1 (n + 1 - r.1) (by omega) h ⟨(j.succAbove l).1, by omega⟩) 1)) := by
    change ((HomologicalComplex.tensorObj S S).d (n + 1) n).hom
      ((standardDiagonalF k G (n + 1)).hom (MonoidAlgebra.single h 1)) = _
    rw [standardDiagonalF_single, hd_eq]
    change (mapBifunctor.D₁ S S (curriedTensor (Rep.{u} k G))
        (ComplexShape.down ℕ) (n + 1) n).hom _ +
      (mapBifunctor.D₂ S S (curriedTensor (Rep.{u} k G))
        (ComplexShape.down ℕ) (n + 1) n).hom _ = _
    rw [map_sum, map_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Fin.sum_univ_succ]
      have h0 : (mapBifunctor.D₁ S S (curriedTensor (Rep.{u} k G))
          (ComplexShape.down ℕ) (n + 1) n).hom
          ((ιTensorObj (Rep.standardComplex k G) (Rep.standardComplex k G)
            (0 : Fin (n + 2)).1 (n + 1 - (0 : Fin (n + 2)).1) (n + 1) (by omega)).hom
            (MonoidAlgebra.single (frontTuple G (0 : Fin (n + 2)).1 (by omega) h) (1 : k) ⊗ₜ[k]
              MonoidAlgebra.single
                (backTuple G (0 : Fin (n + 2)).1 (n + 1 - (0 : Fin (n + 2)).1) (by omega) h)
                (1 : k))) = 0 :=
        hD₁_zero _
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Fin.val_succ]
      exact (hD₁_succ' r.1 (by omega) (n + 1 - (r.1 + 1)) (by omega) (by omega)
        (frontTuple G (r.1 + 1) (by omega) h)
        (backTuple G (r.1 + 1) (n + 1 - (r.1 + 1)) (by omega) h)).trans (by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rfl)
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last]
      rw [hD₂_zero' (n + 1 - (n + 1)) (by omega) (by omega), add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact hD₂_succ r.1 (by omega) (n + 1 - r.1) (by omega) (by omega)
        (frontTuple G r.1 (by omega) h) (backTuple G r.1 (n + 1 - r.1) (by omega) h)
  have hRHS : ((Rep.standardComplex k G).d (n + 1) n ≫ standardDiagonalF k G n).hom
        (MonoidAlgebra.single h 1) =
      ∑ r : Fin (n + 1),
        ((∑ i : Fin (r.1 + 1),
          ((-1 : k) ^ i.1) • (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
            (MonoidAlgebra.single
              (frontTuple G r.1 (by omega) (h ∘ (⟨i.1, by omega⟩ : Fin (n + 2)).succAbove)) 1 ⊗ₜ[k]
              MonoidAlgebra.single (backTuple G r.1 (n - r.1) (by omega)
                (h ∘ (⟨i.1, by omega⟩ : Fin (n + 2)).succAbove)) 1)) +
        (∑ j : Fin (n - r.1 + 1),
          ((-1 : k) ^ (r.1 + j.1 + 1)) • (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
            (MonoidAlgebra.single (frontTuple G r.1 (by omega)
              (h ∘ (⟨r.1 + 1 + j.1, by omega⟩ : Fin (n + 2)).succAbove)) 1 ⊗ₜ[k]
              MonoidAlgebra.single (backTuple G r.1 (n - r.1) (by omega)
                (h ∘ (⟨r.1 + 1 + j.1, by omega⟩ : Fin (n + 2)).succAbove)) 1))) := by
    change (standardDiagonalF k G n).hom
      ((S.d (n + 1) n).hom (MonoidAlgebra.single h 1 : (S.X (n + 1)).V)) = _
    refine (congrArg (standardDiagonalF k G n).hom (hd_eval n h)).trans ?_
    refine (hmap_sum (standardDiagonalF k G n) _).trans ?_
    have hsplit : (∑ m : Fin (n + 2),
          (standardDiagonalF k G n).hom
            (MonoidAlgebra.single (h ∘ m.succAbove) ((-1 : k) ^ m.1) :
              ((Rep.standardComplex k G).X n).V)) =
        ∑ r : Fin (n + 1), ∑ m : Fin (n + 2),
          ((-1 : k) ^ m.1) • (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
            (MonoidAlgebra.single (frontTuple G r.1 (by omega) (h ∘ m.succAbove)) 1 ⊗ₜ[k]
              MonoidAlgebra.single
                (backTuple G r.1 (n - r.1) (by omega) (h ∘ m.succAbove)) 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsm : (MonoidAlgebra.single (h ∘ m.succAbove) ((-1 : k) ^ m.1) :
            ((Rep.standardComplex k G).X n).V) =
          smulRep (A := S.X n) ((-1 : k) ^ m.1)
            (MonoidAlgebra.single (h ∘ m.succAbove) (1 : k) :
              ((Rep.standardComplex k G).X n).V) := by
        change MonoidAlgebra.single (h ∘ m.succAbove) ((-1 : k) ^ m.1) =
          ((-1 : k) ^ m.1) • MonoidAlgebra.single (h ∘ m.succAbove) (1 : k)
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      refine (congrArg (standardDiagonalF k G n).hom hsm).trans ?_
      refine (hmap_smul (standardDiagonalF k G n) _ _).trans ?_
      change ((-1 : k) ^ m.1) • (standardDiagonalF k G n).hom
          (MonoidAlgebra.single (h ∘ m.succAbove) (1 : k)) = _
      rw [standardDiagonalF_single, Finset.smul_sum]
    rw [hsplit]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : r.1 ≤ n := Nat.lt_succ_iff.mp r.isLt
    have heq : (∑ m : Fin (n + 2),
          ((-1 : k) ^ m.1) • (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
            (MonoidAlgebra.single (frontTuple G r.1 (by omega) (h ∘ m.succAbove)) 1 ⊗ₜ[k]
              MonoidAlgebra.single
                (backTuple G r.1 (n - r.1) (by omega) (h ∘ m.succAbove)) 1)) =
        ∑ m : Fin ((r.1 + 1) + (n - r.1 + 1)),
          ((-1 : k) ^ m.1) • (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
            (MonoidAlgebra.single
              (frontTuple G r.1 (by omega) (h ∘ (m.cast (by omega)).succAbove)) 1 ⊗ₜ[k]
              MonoidAlgebra.single
                (backTuple G r.1 (n - r.1) (by omega) (h ∘ (m.cast (by omega)).succAbove)) 1) :=
      Fintype.sum_equiv (finCongr (show n + 2 = (r.1 + 1) + (n - r.1 + 1) by omega)) _ _
        fun m ↦ by
          simp only [finCongr_apply, Fin.val_cast]
          rw [show (m.cast (show n + 2 = (r.1 + 1) + (n - r.1 + 1) by omega)).cast
              (show (r.1 + 1) + (n - r.1 + 1) = n + 2 by omega) = m from Fin.ext rfl]
    rw [heq, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    · rfl
    · simp only [Fin.val_natAdd, add_right_comm]
      have hfin : (Fin.natAdd (r.1 + 1) j).cast
            (show (r.1 + 1) + (n - r.1 + 1) = n + 2 by omega) =
          (⟨r.1 + j.1 + 1, by omega⟩ : Fin (n + 2)) := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_natAdd]
        omega
      rw [hfin]
  rw [hLHS, hRHS, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fin.sum_univ_castSucc (n := r.1 + 1)]
  conv_lhs =>
    arg 2
    rw [Fin.sum_univ_succ (n := n - r.1 + 1)]
  have hmid : ((-1 : k) ^ (Fin.last (r.1 + 1)).1) •
        (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
          (MonoidAlgebra.single
            (frontTuple G (r.1 + 1) (by omega) h ∘ (Fin.last (r.1 + 1)).succAbove) 1 ⊗ₜ[k]
            MonoidAlgebra.single (backTuple G (r.1 + 1) (n - r.1) (by omega) h) 1) +
      ((-1 : k) ^ (r.1 + (0 : Fin (n - r.1 + 2)).1)) •
        (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
          (MonoidAlgebra.single (frontTuple G r.1 (by omega) h) 1 ⊗ₜ[k]
            MonoidAlgebra.single (fun l : Fin (n - r.1 + 1) ↦
              backTuple G r.1 (n + 1 - r.1) (by omega) h
                ⟨((0 : Fin (n - r.1 + 2)).succAbove l).1, by omega⟩) 1) = 0 := by
    have hf : frontTuple G (r.1 + 1) (by omega) h ∘ (Fin.last (r.1 + 1)).succAbove =
        frontTuple G r.1 (by omega) h := by
      funext l
      simp [frontTuple, Fin.succAbove_last]
    have hb : (fun l : Fin (n - r.1 + 1) ↦ backTuple G r.1 (n + 1 - r.1) (by omega) h
          ⟨((0 : Fin (n - r.1 + 2)).succAbove l).1, by omega⟩) =
        backTuple G (r.1 + 1) (n - r.1) (by omega) h := by
      funext l
      simp only [backTuple, Fin.succAbove_zero, Fin.val_succ]
      congr 1
      ext
      dsimp
      omega
    rw [hf, hb, Fin.val_last, Fin.val_zero, add_zero, pow_succ, mul_neg_one, neg_smul,
      neg_add_cancel]
  have hL1 : (∑ i : Fin (r.1 + 1),
        ((-1 : k) ^ i.castSucc.1) • (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
          (MonoidAlgebra.single
            (frontTuple G (r.1 + 1) (by omega) h ∘ i.castSucc.succAbove) 1 ⊗ₜ[k]
            MonoidAlgebra.single (backTuple G (r.1 + 1) (n - r.1) (by omega) h) 1)) =
      ∑ i : Fin (r.1 + 1),
        ((-1 : k) ^ i.1) • (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
          (MonoidAlgebra.single
            (frontTuple G r.1 (by omega) (h ∘ (⟨i.1, by omega⟩ : Fin (n + 2)).succAbove)) 1 ⊗ₜ[k]
            MonoidAlgebra.single (backTuple G r.1 (n - r.1) (by omega)
              (h ∘ (⟨i.1, by omega⟩ : Fin (n + 2)).succAbove)) 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hf : frontTuple G (r.1 + 1) (by omega) h ∘ i.castSucc.succAbove =
        frontTuple G r.1 (by omega) (h ∘ (⟨i.1, by omega⟩ : Fin (n + 2)).succAbove) := by
      funext l
      simp only [Function.comp_apply, frontTuple, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs
      · congr 1
      · congr 1
    have hb : backTuple G (r.1 + 1) (n - r.1) (by omega) h =
        backTuple G r.1 (n - r.1) (by omega) (h ∘ (⟨i.1, by omega⟩ : Fin (n + 2)).succAbove) := by
      funext l
      simp only [Function.comp_apply, backTuple, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      have hge : ¬ (r.1 + l.1 < i.1) := by omega
      rw [ite_eq_right hge]
      congr 1
      ext
      simp only [Fin.val_succ]
      omega
    rw [Fin.val_castSucc, hf, hb]
  have hL2 : (∑ j : Fin (n - r.1 + 1),
        ((-1 : k) ^ (r.1 + j.succ.1)) • (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
          (MonoidAlgebra.single (frontTuple G r.1 (by omega) h) 1 ⊗ₜ[k]
            MonoidAlgebra.single (fun l : Fin (n - r.1 + 1) ↦
              backTuple G r.1 (n + 1 - r.1) (by omega) h
                ⟨(j.succ.succAbove l).1, by omega⟩) 1)) =
      ∑ j : Fin (n - r.1 + 1),
        ((-1 : k) ^ (r.1 + j.1 + 1)) • (ιTensorObj S S r.1 (n - r.1) n (by omega)).hom
          (MonoidAlgebra.single (frontTuple G r.1 (by omega)
            (h ∘ (⟨r.1 + 1 + j.1, by omega⟩ : Fin (n + 2)).succAbove)) 1 ⊗ₜ[k]
            MonoidAlgebra.single (backTuple G r.1 (n - r.1) (by omega)
              (h ∘ (⟨r.1 + 1 + j.1, by omega⟩ : Fin (n + 2)).succAbove)) 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hf : frontTuple G r.1 (by omega) h =
        frontTuple G r.1 (by omega) (h ∘ (⟨r.1 + 1 + j.1, by omega⟩ : Fin (n + 2)).succAbove) := by
      funext l
      simp only [Function.comp_apply, frontTuple, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      have hlt : l.1 < r.1 + 1 + j.1 := by omega
      rw [ite_eq_left hlt]
      rfl
    have hb : (fun l : Fin (n - r.1 + 1) ↦
          backTuple G r.1 (n + 1 - r.1) (by omega) h ⟨(j.succ.succAbove l).1, by omega⟩) =
        backTuple G r.1 (n - r.1) (by omega)
          (h ∘ (⟨r.1 + 1 + j.1, by omega⟩ : Fin (n + 2)).succAbove) := by
      funext l
      simp only [Function.comp_apply, backTuple]
      by_cases hlt : l.1 < j.1 + 1
      · have h1 : l.castSucc < j.succ := Fin.lt_def.mpr hlt
        have h2 : (⟨r.1 + l.1, by omega⟩ : Fin (n + 1)).castSucc <
            (⟨r.1 + 1 + j.1, by omega⟩ : Fin (n + 2)) :=
          Fin.lt_def.mpr (show r.1 + l.1 < r.1 + 1 + j.1 by omega)
        refine congrArg h (Fin.ext ?_)
        change r.1 + (j.succ.succAbove l).1 =
          ((⟨r.1 + 1 + j.1, by omega⟩ : Fin (n + 2)).succAbove ⟨r.1 + l.1, by omega⟩).1
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
        simp only [Fin.val_castSucc]
      · have h1 : j.succ ≤ l.castSucc :=
          Fin.le_def.mpr (show j.1 + 1 ≤ l.1 by omega)
        have h2 : (⟨r.1 + 1 + j.1, by omega⟩ : Fin (n + 2)) ≤
            (⟨r.1 + l.1, by omega⟩ : Fin (n + 1)).castSucc :=
          Fin.le_def.mpr (show r.1 + 1 + j.1 ≤ r.1 + l.1 by omega)
        refine congrArg h (Fin.ext ?_)
        change r.1 + (j.succ.succAbove l).1 =
          ((⟨r.1 + 1 + j.1, by omega⟩ : Fin (n + 2)).succAbove ⟨r.1 + l.1, by omega⟩).1
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
        simp only [Fin.val_succ]
        omega
    rw [Fin.val_succ, ← add_assoc, hf, hb]
  rw [hL1, hL2, add_assoc]
  conv_lhs =>
    arg 2
    rw [← add_assoc]
  rw [hmid, zero_add]

/-- **Alexander–Whitney Diagonal on `Rep.standardComplex k G`**
(`\label{def:sct-ccb-std-diag}`). -/
def standardDiagonal :
    Rep.standardComplex k G ⟶
      HomologicalComplex.tensorObj (Rep.standardComplex k G) (Rep.standardComplex k G) where
  f := standardDiagonalF k G
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    exact standardDiagonalF_comm k G j

/-- Degree-`n` component of `standardDiagonal` (`\label{def:sct-ccb-std-diag}`). -/
@[simp] theorem standardDiagonal_f (n : ℕ) :
    (standardDiagonal k G).f n = standardDiagonalF k G n := by
  rfl

/-- **Alexander–Whitney Diagonal on `Rep.barComplex k G`**, obtained by conjugating
`standardDiagonal` along `Rep.barComplex.isoStandardComplex k G`
(`\label{def:sct-ccb-bar-diag}`). -/
def barDiagonal :
    Rep.barComplex k G ⟶
      HomologicalComplex.tensorObj (Rep.barComplex k G) (Rep.barComplex k G) :=
  (Rep.barComplex.isoStandardComplex k G).hom ≫
    standardDiagonal k G ≫
    HomologicalComplex.tensorHom (Rep.barComplex.isoStandardComplex k G).inv
      (Rep.barComplex.isoStandardComplex k G).inv

private theorem diagonalSuccIsoFree_inv_single (m : ℕ) (f : Fin m → G) (g : G) (r : k) :
    (Rep.diagonalSuccIsoFree k G m).inv.hom (Finsupp.single f (MonoidAlgebra.single g r)) =
      MonoidAlgebra.single (g • Fin.partialProd f) r := by
  simp only [Rep.diagonalSuccIsoFree, Rep.diagonalSuccIsoTensorTrivial, Iso.trans_inv,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  have step1 : (Rep.Hom.hom (Rep.leftRegularTensorTrivialIsoFree k G (Fin m → G)).inv)
      (Finsupp.single f (MonoidAlgebra.single g r)) =
      MonoidAlgebra.single g 1 ⊗ₜ[k] MonoidAlgebra.single f r :=
    Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single f g r
  rw [step1]
  have key₁ := Representation.linearizeMap_single (k := k)
    (Action.diagonalSuccIsoTensorTrivial G m).inv (g, f) ((1 : k) * r)
  have key₂ := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
    (X := Action.leftRegular G) (Y := Action.trivial G (Fin m → G)) g f 1 r
  exact ((congrArg (fun z ↦ (Representation.linearizeMap
    (Action.diagonalSuccIsoTensorTrivial G m).inv) z) key₂).trans key₁).trans (by
      rw [one_mul]
      exact congrArg (MonoidAlgebra.single · r)
        (Action.diagonalSuccIsoTensorTrivial_inv_hom_apply g f))

private theorem diagonalSuccIsoFree_hom_single (m : ℕ) (f : Fin m → G) (g : G) (r : k) :
    (Rep.diagonalSuccIsoFree k G m).hom.hom (MonoidAlgebra.single (g • Fin.partialProd f) r) =
      Finsupp.single f (MonoidAlgebra.single g r) := by
  rw [← diagonalSuccIsoFree_inv_single k G m f g r]
  exact congrArg (fun u : Rep.free k G (Fin m → G) ⟶ Rep.free k G (Fin m → G) ↦
    u.hom (Finsupp.single f (MonoidAlgebra.single g r)))
    (Rep.diagonalSuccIsoFree k G m).inv_hom_id

private theorem partialProd_eq_prefixProd {n : ℕ} (g : Fin n → G) (i : Fin (n + 1)) :
    Fin.partialProd g i = groupCohomology.prefixProd i.1 g := by
  induction n with
  | zero =>
    fin_cases i
    simp
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · rw [Fin.partialProd_succ', ih (Fin.tail g) j, Fin.val_succ,
        groupCohomology.prefixProd_succ_eq_mul_tail (Nat.le_of_lt_succ j.isLt)]
      rfl

private theorem barDiagonal_cupCochain_eq_cochainCupWith {M N P : Rep.{u} k G} (μ : M ⊗ N ⟶ P)
    (p q n : ℕ) (hpq : p + q = n)
    (φ : (Rep.barComplex k G).X p ⟶ M) (ψ : (Rep.barComplex k G).X q ⟶ N) :
    ((groupCohomology.inhomogeneousCochainsIso P).inv.f n).hom
        (TauCeti.ChainComplex.cupCochain k (barDiagonal k G) μ p q n hpq φ ψ) =
      groupCohomology.cochainCupWith μ p q n hpq
        (((groupCohomology.inhomogeneousCochainsIso M).inv.f p).hom φ)
        (((groupCohomology.inhomogeneousCochainsIso N).inv.f q).hom ψ) := by
  funext g
  have hinv_apply : ∀ (A : Rep.{u} k G) (m : ℕ) (u : (Rep.barComplex k G).X m ⟶ A)
      (x : Fin m → G),
      ((groupCohomology.inhomogeneousCochainsIso A).inv.f m).hom u x =
        u.hom (Finsupp.single x (MonoidAlgebra.single 1 1)) := fun _ _ _ _ ↦ rfl
  rw [hinv_apply, groupCohomology.cochainCupWith_apply, groupCohomology.cochainCup_apply]
  rw [TauCeti.ChainComplex.cupCochain_apply]
  dsimp only [barDiagonal]
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    TauCeti.ChainComplex.tensorHom_f_comp_tensorCochain]
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  have hbar_to_std : ((Rep.barComplex.isoStandardComplex k G).hom.f n).hom
      (Finsupp.single g (MonoidAlgebra.single 1 1)) =
      (MonoidAlgebra.single (Fin.partialProd g) (1 : k) :
        ((Rep.standardComplex k G).X n).V) := by
    change (Rep.diagonalSuccIsoFree k G n).inv.hom (Finsupp.single g (MonoidAlgebra.single 1 1)) = _
    rw [diagonalSuccIsoFree_inv_single, one_smul]
    rfl
  rw [hbar_to_std, show (standardDiagonal k G).f n = standardDiagonalF k G n from rfl,
    standardDiagonalF_single k G n (Fin.partialProd g), map_sum]
  let pFin : Fin (n + 1) := ⟨p, by omega⟩
  rw [Finset.sum_eq_single pFin]
  · have hq_eq : n - pFin.1 = q := by
      change n - p = q
      omega
    have hfront : frontTuple G pFin.1 (by omega) (Fin.partialProd g) =
        (1 : G) • Fin.partialProd (fun i : Fin p ↦ g ⟨i.1, by omega⟩) := by
      funext i
      rw [one_smul, frontTuple, partialProd_eq_prefixProd, partialProd_eq_prefixProd]
      exact groupCohomology.prefixProd_congr (show i.1 ≤ n from by omega)
        (show i.1 ≤ p from by omega) fun _ _ _ _ ↦ rfl
    have hback : backTuple G pFin.1 (n - pFin.1) (by omega) (Fin.partialProd g) =
        groupCohomology.prefixProd p g •
          Fin.partialProd (fun j : Fin (n - pFin.1) ↦ g ⟨p + j.1, by omega⟩) := by
      funext j
      change Fin.partialProd g ⟨p + j.1, by omega⟩ =
        groupCohomology.prefixProd p g *
          Fin.partialProd (fun l : Fin (n - pFin.1) ↦ g ⟨p + l.1, by omega⟩) j
      rw [partialProd_eq_prefixProd, partialProd_eq_prefixProd,
        groupCohomology.prefixProd_add (by omega : p + j.1 ≤ n)]
      congr 1
      exact groupCohomology.prefixProd_congr (by omega) (by omega) fun _ _ _ _ ↦ rfl
    have hι : (ιTensorObj (Rep.standardComplex k G) (Rep.standardComplex k G)
          pFin.1 (n - pFin.1) n (by omega) ≫
        TauCeti.ChainComplex.tensorCochain μ
          (((Rep.barComplex.isoStandardComplex k G).inv.f p) ≫ φ)
          (((Rep.barComplex.isoStandardComplex k G).inv.f q) ≫ ψ) n) =
        ((((Rep.barComplex.isoStandardComplex k G).inv.f p) ≫ φ) ⊗ₘ
          ((Rep.standardComplex k G).XIsoOfEq hq_eq).hom ≫
            (((Rep.barComplex.isoStandardComplex k G).inv.f q) ≫ ψ)) ≫ μ := by
      have hgen : ∀ (q' : ℕ) (hq' : q' = q) (hsum : p + q' = n),
          ιTensorObj (Rep.standardComplex k G) (Rep.standardComplex k G) p q' n hsum ≫
            TauCeti.ChainComplex.tensorCochain μ
              (((Rep.barComplex.isoStandardComplex k G).inv.f p) ≫ φ)
              (((Rep.barComplex.isoStandardComplex k G).inv.f q) ≫ ψ) n =
          ((((Rep.barComplex.isoStandardComplex k G).inv.f p) ≫ φ) ⊗ₘ
            ((Rep.standardComplex k G).XIsoOfEq hq').hom ≫
              (((Rep.barComplex.isoStandardComplex k G).inv.f q) ≫ ψ)) ≫ μ := fun q' hq' hsum ↦ by
        subst hq'
        simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
        exact TauCeti.ChainComplex.ιTensorObj_tensorCochain μ _ _ n hsum
      exact hgen (n - pFin.1) hq_eq (by omega)
    have heval := congrArg (fun f ↦ f.hom
      (MonoidAlgebra.single (frontTuple G pFin.1 (by omega) (Fin.partialProd g)) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single
          (backTuple G pFin.1 (n - pFin.1) (by omega) (Fin.partialProd g)) (1 : k))) hι
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at heval
    refine heval.trans ?_
    have hstd_L : (((Rep.barComplex.isoStandardComplex k G).inv.f p) ≫ φ).hom
        (MonoidAlgebra.single (frontTuple G pFin.1 (by omega) (Fin.partialProd g)) (1 : k)) =
        φ.hom (Finsupp.single (fun i : Fin p ↦ g ⟨i.1, by omega⟩) (MonoidAlgebra.single 1 1)) := by
      change φ.hom (((Rep.barComplex.isoStandardComplex k G).inv.f p).hom
        (MonoidAlgebra.single (frontTuple G pFin.1 (by omega) (Fin.partialProd g)) (1 : k))) = _
      rw [hfront]
      exact congrArg φ.hom (diagonalSuccIsoFree_hom_single k G p _ 1 1)
    have hstd_R : (((Rep.standardComplex k G).XIsoOfEq hq_eq).hom ≫
          (((Rep.barComplex.isoStandardComplex k G).inv.f q) ≫ ψ)).hom
        (MonoidAlgebra.single
          (backTuple G pFin.1 (n - pFin.1) (by omega) (Fin.partialProd g)) (1 : k)) =
        N.ρ (groupCohomology.prefixProd p g)
          (ψ.hom (Finsupp.single (fun j : Fin q ↦ g ⟨p + j.1, by omega⟩)
            (MonoidAlgebra.single 1 1))) := by
      have hgen : ∀ (q' : ℕ) (hq' : q' = q)
          (w : Fin (q' + 1) → G)
          (hw : w = groupCohomology.prefixProd p g •
            Fin.partialProd (fun j : Fin q' ↦ g ⟨p + j.1, by omega⟩)),
          (((Rep.standardComplex k G).XIsoOfEq hq').hom ≫
            (((Rep.barComplex.isoStandardComplex k G).inv.f q) ≫ ψ)).hom
            (MonoidAlgebra.single w (1 : k)) =
          N.ρ (groupCohomology.prefixProd p g)
            (ψ.hom (Finsupp.single (fun j : Fin q ↦ g ⟨p + j.1, by omega⟩)
              (MonoidAlgebra.single 1 1))) := fun q' hq' w hw ↦ by
        subst hq'
        rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp, hw]
        let fR : (Rep.standardComplex k G).X q' ⟶ N :=
          (Rep.barComplex.isoStandardComplex k G).inv.f q' ≫ ψ
        have hact : ((Rep.standardComplex k G).X q').ρ (groupCohomology.prefixProd p g)
              (MonoidAlgebra.single
                (Fin.partialProd (fun j : Fin q' ↦ g ⟨p + j.1, by omega⟩)) (1 : k)) =
            MonoidAlgebra.single
              (groupCohomology.prefixProd p g •
                Fin.partialProd (fun j : Fin q' ↦ g ⟨p + j.1, by omega⟩)) (1 : k) :=
          Representation.ofMulAction_single (k := k) (G := G) (H := Fin (q' + 1) → G)
            (groupCohomology.prefixProd p g) _ (1 : k)
        have hbase : fR.hom (MonoidAlgebra.single
              (Fin.partialProd (fun j : Fin q' ↦ g ⟨p + j.1, by omega⟩)) (1 : k)) =
            ψ.hom (Finsupp.single (fun j : Fin q' ↦ g ⟨p + j.1, by omega⟩)
              (MonoidAlgebra.single 1 (1 : k))) := by
          change ψ.hom ((Rep.diagonalSuccIsoFree k G q').hom.hom
            (MonoidAlgebra.single _ (1 : k))) = _
          rw [← one_smul G (Fin.partialProd _)]
          exact congrArg ψ.hom (diagonalSuccIsoFree_hom_single k G q' _ 1 1)
        change fR.hom (MonoidAlgebra.single _ (1 : k)) = _
        exact (congrArg fR.hom hact.symm).trans
          ((LinearMap.congr_fun (fR.hom.isIntertwining' (groupCohomology.prefixProd p g)) _).trans
            (congrArg (N.ρ (groupCohomology.prefixProd p g)) hbase))
      exact hgen (n - pFin.1) hq_eq _ hback
    change μ.hom ((((Rep.barComplex.isoStandardComplex k G).inv.f p) ≫ φ).hom _ ⊗ₜ[k]
      (((Rep.standardComplex k G).XIsoOfEq hq_eq).hom ≫
        (((Rep.barComplex.isoStandardComplex k G).inv.f q) ≫ ψ)).hom _) = _
    rw [hstd_L, hstd_R, hinv_apply, hinv_apply]
  · intro b _ hb
    have hne : b.1 ≠ p := fun heq ↦ hb (Fin.ext heq)
    have h0 := TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left μ
      (((Rep.barComplex.isoStandardComplex k G).inv.f p) ≫ φ)
      (((Rep.barComplex.isoStandardComplex k G).inv.f q) ≫ ψ)
      (i := b.1) (j := n - b.1) (n := n) (by omega) hne
    exact congrArg (fun f ↦ f.hom
      (MonoidAlgebra.single (frontTuple G b.1 (by omega) (Fin.partialProd g)) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single
          (backTuple G b.1 (n - b.1) (by omega) (Fin.partialProd g)) (1 : k))) h0
  · intro hmem
    exact absurd (Finset.mem_univ pFin) hmem

/-- Under `groupCohomology.inhomogeneousCochainsIso.inv`, the cohomology cup product along
`barDiagonal k G` equals `groupCohomology.cupWith` (`\label{thm:sct-ccb-bar-cup}`). -/
theorem homologyMap_inhomogeneousCochainsIso_inv_cup_barDiagonal
    {M N P : Rep.{u} k G} (μ : M ⊗ N ⟶ P) (p q n : ℕ) (hpq : p + q = n)
    (a : ((Rep.barComplex k G).linearYonedaObj k M).homology p)
    (b : ((Rep.barComplex k G).linearYonedaObj k N).homology q) :
    HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso P).inv n
        (TauCeti.ChainComplex.cup k (barDiagonal k G) μ p q n hpq a b) =
      groupCohomology.cupWith μ p q n hpq
        (HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso M).inv p a)
        (HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso N).inv q b) := by
  obtain ⟨ac, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p a
  obtain ⟨bc, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  rw [TauCeti.ChainComplex.cup_homologyπ]
  have hπP := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (groupCohomology.inhomogeneousCochainsIso P).inv n)
    (TauCeti.ChainComplex.cupCycles k (barDiagonal k G) μ p q n hpq ac bc)
  have hπM := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (groupCohomology.inhomogeneousCochainsIso M).inv p) ac
  have hπN := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (groupCohomology.inhomogeneousCochainsIso N).inv q) bc
  simp only [ConcreteCategory.comp_apply] at hπP hπM hπN
  rw [hπP, hπM, hπN]
  change groupCohomology.π P n _ = groupCohomology.cupWith μ p q n hpq
    (groupCohomology.π M p _) (groupCohomology.π N q _)
  rw [groupCohomology.cupWith_π_π]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  have hiP := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (groupCohomology.inhomogeneousCochainsIso P).inv n)
    (TauCeti.ChainComplex.cupCycles k (barDiagonal k G) μ p q n hpq ac bc)
  have hiM := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (groupCohomology.inhomogeneousCochainsIso M).inv p) ac
  have hiN := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (groupCohomology.inhomogeneousCochainsIso N).inv q) bc
  simp only [ConcreteCategory.comp_apply] at hiP hiM hiN
  rw [hiP, TauCeti.ChainComplex.iCycles_cupCycles]
  rw [groupCohomology.iCocycles_mk]
  change _ = groupCohomology.cochainCupWith μ p q n hpq _ _
  rw [hiM, hiN]
  exact barDiagonal_cupCochain_eq_cochainCupWith k G μ p q n hpq _ _


/-- Augmentation compatibility of `barDiagonal` (`\label{thm:sct-bdc-bar-aug}`). -/
theorem barDiagonal_aug :
    (barDiagonal k G).f 0 ≫
        (mapBifunctorDesc fun i j hij ↦
          have hij' : i + j = 0 := hij
          have hi : i = 0 := by omega
          have hj : j = 0 := by omega
          (((Rep.barComplex k G).XIsoOfEq hi).hom ⊗ₘ ((Rep.barComplex k G).XIsoOfEq hj).hom) ≫
            ((Rep.barResolution k G).π.f 0 ⊗ₘ (Rep.barResolution k G).π.f 0) ≫
            (λ_ (Rep.trivial k G k)).hom) =
      (Rep.barResolution k G).π.f 0 := by
  refine Rep.free_ext k G _ _ _ fun x ↦ ?_
  have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  subst hx
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  dsimp only [barDiagonal]
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Rep.hom_comp, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.comp_apply]
  have h1 : ((Rep.barComplex.isoStandardComplex k G).hom.f 0).hom
      (Finsupp.single Fin.elim0 (MonoidAlgebra.single 1 1)) =
      (MonoidAlgebra.single (Fin.partialProd (M := G) Fin.elim0) (1 : k) :
        ((Rep.standardComplex k G).X 0).V) := by
    change (Rep.diagonalSuccIsoFree k G 0).inv.hom
      (Finsupp.single Fin.elim0 (MonoidAlgebra.single 1 1)) = _
    rw [diagonalSuccIsoFree_inv_single, one_smul]
    rfl
  have hdiag0 : ((standardDiagonal k G).f 0).hom
      ((Rep.barComplex.isoStandardComplex k G).hom.f 0 |>.hom
        (Finsupp.single Fin.elim0 (MonoidAlgebra.single 1 1))) =
      (ιTensorObj (Rep.standardComplex k G) (Rep.standardComplex k G) 0 0 0 rfl).hom
        (MonoidAlgebra.single (frontTuple G 0 le_rfl (Fin.partialProd (M := G) Fin.elim0))
          (1 : k) ⊗ₜ[k]
          MonoidAlgebra.single (backTuple G 0 0 rfl (Fin.partialProd (M := G) Fin.elim0))
            (1 : k)) := by
    rw [h1]
    exact (standardDiagonalF_single k G 0 (Fin.partialProd (M := G) Fin.elim0)).trans
      (Fin.sum_univ_one _)
  rw [hdiag0]
  have hε0 : (Rep.standardComplex.εToSingle₀ k G).f 0 = Rep.standardComplex.ε k G := by
    dsimp only [Rep.standardComplex.εToSingle₀]
    exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  have hπ0 : (Rep.barComplex.isoStandardComplex k G).inv.f 0 ≫ (Rep.barResolution k G).π.f 0 =
      Rep.standardComplex.ε k G := by
    change (Rep.barComplex.isoStandardComplex k G).inv.f 0 ≫
      ((Rep.barComplex.isoStandardComplex k G).hom.f 0 ≫
        (Rep.standardComplex.εToSingle₀ k G).f 0) = _
    rw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
      HomologicalComplex.id_f, Category.id_comp, hε0]
  have hdesc : ιTensorObj (Rep.barComplex k G) (Rep.barComplex k G) 0 0 0 rfl ≫
      (mapBifunctorDesc fun i j hij ↦
        have hij' : i + j = 0 := hij
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        (((Rep.barComplex k G).XIsoOfEq hi).hom ⊗ₘ ((Rep.barComplex k G).XIsoOfEq hj).hom) ≫
          ((Rep.barResolution k G).π.f 0 ⊗ₘ (Rep.barResolution k G).π.f 0) ≫
          (λ_ (Rep.trivial k G k)).hom) =
      ((Rep.barResolution k G).π.f 0 ⊗ₘ (Rep.barResolution k G).π.f 0) ≫
        (λ_ (Rep.trivial k G k)).hom := by
    rw [ι_mapBifunctorDesc]
    have h00 : ∀ (hi : 0 = 0) (hj : 0 = 0),
        (((Rep.barComplex k G).XIsoOfEq hi).hom ⊗ₘ ((Rep.barComplex k G).XIsoOfEq hj).hom) ≫
          (((Rep.barResolution k G).π.f 0 ⊗ₘ (Rep.barResolution k G).π.f 0) ≫
            (λ_ (Rep.trivial k G k)).hom) =
        ((Rep.barResolution k G).π.f 0 ⊗ₘ (Rep.barResolution k G).π.f 0) ≫
          (λ_ (Rep.trivial k G k)).hom := fun _ _ ↦ by
      rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
        Category.id_comp]
      rfl
    exact h00 _ _
  have hcomp : ιTensorObj (Rep.standardComplex k G) (Rep.standardComplex k G) 0 0 0 rfl ≫
      (HomologicalComplex.tensorHom (Rep.barComplex.isoStandardComplex k G).inv
        (Rep.barComplex.isoStandardComplex k G).inv).f 0 ≫
      (mapBifunctorDesc fun i j hij ↦
        have hij' : i + j = 0 := hij
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        (((Rep.barComplex k G).XIsoOfEq hi).hom ⊗ₘ ((Rep.barComplex k G).XIsoOfEq hj).hom) ≫
          ((Rep.barResolution k G).π.f 0 ⊗ₘ (Rep.barResolution k G).π.f 0) ≫
          (λ_ (Rep.trivial k G k)).hom) =
      (Rep.standardComplex.ε k G ⊗ₘ Rep.standardComplex.ε k G) ≫ (λ_ (Rep.trivial k G k)).hom := by
    rw [HomologicalComplex.ι_tensorHom_assoc, hdesc]
    let π0 : (Rep.barComplex k G).X 0 ⟶ Rep.trivial k G k :=
      (Rep.barResolution k G).π.f 0
    change ((Rep.barComplex.isoStandardComplex k G).inv.f 0 ⊗ₘ
        (Rep.barComplex.isoStandardComplex k G).inv.f 0) ≫
      (π0 ⊗ₘ π0) ≫ (λ_ (Rep.trivial k G k)).hom = _
    rw [tensorHom_comp_tensorHom_assoc]
    have hπ0' : (Rep.barComplex.isoStandardComplex k G).inv.f 0 ≫ π0 =
        Rep.standardComplex.ε k G := hπ0
    rw [hπ0']
    rfl
  have hpt := congrArg (fun f ↦ f.hom
    (MonoidAlgebra.single (frontTuple G 0 le_rfl (Fin.partialProd (M := G) Fin.elim0)) (1 : k) ⊗ₜ[k]
      MonoidAlgebra.single
        (backTuple G 0 0 rfl (Fin.partialProd (M := G) Fin.elim0)) (1 : k))) hcomp
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hpt
  have hπ_rhs : ((Rep.barResolution k G).π.f 0).hom
      (Finsupp.single Fin.elim0 (MonoidAlgebra.single 1 1)) =
      (Rep.standardComplex.ε k G).hom
        (MonoidAlgebra.single (Fin.partialProd (M := G) Fin.elim0) (1 : k)) := by
    have hπf : (Rep.barResolution k G).π.f 0 =
        (Rep.barComplex.isoStandardComplex k G).hom.f 0 ≫ Rep.standardComplex.ε k G := by
      change (Rep.barComplex.isoStandardComplex k G).hom.f 0 ≫
        (Rep.standardComplex.εToSingle₀ k G).f 0 = _
      rw [hε0]
      rfl
    rw [hπf]
    change (Rep.standardComplex.ε k G).hom
      (((Rep.barComplex.isoStandardComplex k G).hom.f 0).hom _) = _
    rw [h1]
    rfl
  refine hpt.trans (Eq.trans ?_ hπ_rhs.symm)
  change (Rep.standardComplex.ε k G).hom (MonoidAlgebra.single _ 1) *
      (Rep.standardComplex.ε k G).hom (MonoidAlgebra.single _ 1) =
    (Rep.standardComplex.ε k G).hom (MonoidAlgebra.single _ 1)
  simp [Rep.standardComplex.ε]

end BarDiagonal

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.BarDiagonalCup
