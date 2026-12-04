/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomDiag
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathAw

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Explicit Diagonal Chain Map on the Product Resolution `P_D`

Constructs the augmentation-preserving `(G × C_ℓ)`-equivariant diagonal chain map
`diagProdDiagonal : P_D ⟶ P_D ⊗ P_D` combining `cyclicDiagPairs` on the cyclic factor with the
Alexander–Whitney front/back splitting on `NormBar k G`.

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
-/

public noncomputable section
open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped BigOperators TensorProduct
namespace PaperLib.Algebra.KTheory.QuillenFiniteField
section DiagProdCup
variable (k : Type) [CommRing k]

/-- Image of a basis element `⟨i, (q', x)⟩ ∈ (P_D)_n` under the equivariant diagonal
`diagProdDiagonal : P_D ⟶ P_D ⊗ P_D`. -/
@[expose] def diagProdDiagTerm (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (b : CyclicTensorB (NormBar k G) ℓ n) :
    (HomologicalComplex.tensorObj (diagProdResolution k G ℓ).complex
      (diagProdResolution k G ℓ).complex).X n :=
  let P := (diagProdResolution k G ℓ).complex
  ∑ a : Fin (b.1.val + 1),
    ∑ p : Fin (n - b.1.val + 1),
      ((-1 : ℤ) ^ ((b.1.val - a.val) * p.val)) •
        ((cyclicDiagPairs ℓ a.val (b.1.val - a.val)).map fun uv ↦
          (ιTensorObj P P (a.val + p.val) (n - (a.val + p.val)) n
            (by have := a.isLt; have := b.1.isLt; have := p.isLt; omega)).hom
            (Finsupp.single (⟨⟨a.val, by omega⟩, (b.2.1 * uv.1,
                (by omega : p.val = a.val + p.val - a.val) ▸ frontNonDeg p b.2.2)⟩ :
                CyclicTensorB (NormBar k G) ℓ (a.val + p.val)) (1 : k) ⊗ₜ[k]
             Finsupp.single (⟨⟨b.1.val - a.val, by
               have := a.isLt; have := b.1.isLt; have := p.isLt; omega⟩,
                (b.2.1 * uv.2,
                (by have := a.isLt; have := b.1.isLt; have := p.isLt; omega :
                  n - b.1.val - p.val = n - (a.val + p.val) - (b.1.val - a.val)) ▸
                  backNonDeg p b.2.2)⟩ :
                CyclicTensorB (NormBar k G) ℓ (n - (a.val + p.val))) (1 : k))).sum
theorem diagProdDiagTerm_eq (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (b : CyclicTensorB (NormBar k G) ℓ n) :
    diagProdDiagTerm k G ℓ n b =
      let P := (diagProdResolution k G ℓ).complex
      ∑ a : Fin (b.1.val + 1), ∑ p : Fin (n - b.1.val + 1),
        ((-1 : ℤ) ^ ((b.1.val - a.val) * p.val)) •
          ((cyclicDiagPairs ℓ a.val (b.1.val - a.val)).map fun uv ↦
            (ιTensorObj P P (a.val + p.val) (n - (a.val + p.val)) n
              (by have := a.isLt; have := b.1.isLt; have := p.isLt; omega)).hom
              (Finsupp.single (⟨⟨a.val, by omega⟩, (b.2.1 * uv.1,
                  (by omega : p.val = a.val + p.val - a.val) ▸ frontNonDeg p b.2.2)⟩ :
                  CyclicTensorB (NormBar k G) ℓ (a.val + p.val)) (1 : k) ⊗ₜ[k]
               Finsupp.single (⟨⟨b.1.val - a.val, by
                 have := a.isLt; have := b.1.isLt; have := p.isLt; omega⟩,
                  (b.2.1 * uv.2,
                  (by have := a.isLt; have := b.1.isLt; have := p.isLt; omega :
                    n - b.1.val - p.val = n - (a.val + p.val) - (b.1.val - a.val)) ▸
                    backNonDeg p b.2.2)⟩ :
                  CyclicTensorB (NormBar k G) ℓ (n - (a.val + p.val))) (1 : k))).sum := rfl
private lemma diagProdDiagTerm_equivariant (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (g : G × CyclicGrp ℓ) (b : CyclicTensorB (NormBar k G) ℓ n) :
    diagProdDiagTerm k G ℓ n ⟨b.1, (g.2 * b.2.1, b.2.2.mulLeft g.1)⟩ =
      ((HomologicalComplex.tensorObj (diagProdResolution k G ℓ).complex
        (diagProdResolution k G ℓ).complex).X n).ρ g (diagProdDiagTerm k G ℓ n b) := by
  let P := (diagProdResolution k G ℓ).complex
  unfold diagProdDiagTerm
  dsimp only
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_zsmul]; congr 1
  rw [map_list_sum, List.map_map]; congr 1
  refine List.map_congr_left fun uv _ ↦ ?_
  dsimp only [Function.comp_apply]
  let bL : CyclicTensorB (NormBar k G) ℓ (a.val + p.val) :=
    ⟨⟨a.val, by omega⟩, (b.2.1 * uv.1,
      (by omega : p.val = a.val + p.val - a.val) ▸ frontNonDeg p b.2.2)⟩
  let bR : CyclicTensorB (NormBar k G) ℓ (n - (a.val + p.val)) :=
    ⟨⟨b.1.val - a.val, by have := a.isLt; have := b.1.isLt; have := p.isLt; omega⟩,
      (b.2.1 * uv.2,
        (by have := a.isLt; have := b.1.isLt; have := p.isLt; omega :
          n - b.1.val - p.val = n - (a.val + p.val) - (b.1.val - a.val)) ▸
          backNonDeg p b.2.2)⟩
  have hcomm := Rep.hom_comm_apply
    (ιTensorObj P P (a.val + p.val) (n - (a.val + p.val)) n
      (by have := a.isLt; have := b.1.isLt; have := p.isLt; omega)) g
    (Finsupp.single bL (1 : k) ⊗ₜ[k] Finsupp.single bR (1 : k))
  rw [← hcomm]
  congr 1
  change _ = (P.X (a.val + p.val)).ρ g (Finsupp.single bL 1) ⊗ₜ[k]
    (P.X (n - (a.val + p.val))).ρ g (Finsupp.single bR 1)
  have hact : ∀ (m : ℕ) (s : Fin (m + 1)) (u : CyclicGrp ℓ) (y : NonDegTuple G (m - s.val)),
      (P.X m).ρ g (Finsupp.single (⟨s, (u, y)⟩ : CyclicTensorB (NormBar k G) ℓ m) (1 : k)) =
        Finsupp.single (⟨s, (g.2 * u, y.mulLeft g.1)⟩ : CyclicTensorB (NormBar k G) ℓ m) 1 :=
    fun m s u y ↦ diagProdRep_single k ℓ m g ⟨s, (u, y)⟩ (1 : k)
  rw [hact, hact, mul_assoc, mul_assoc]
  have hcast_mul : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (y : NonDegTuple G m₁),
      (h ▸ y.mulLeft g.1 : NonDegTuple G m₂) = (h ▸ y).mulLeft g.1 := by
    rintro _ _ rfl _; rfl
  rw [frontNonDeg_mulLeft, backNonDeg_mulLeft, hcast_mul, hcast_mul]
private def diagToP (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (m : ℕ) :
    (CyclicTensorB (NormBar k G) ℓ m →₀ k) →ₗ[k]
      ((diagProdResolution k G ℓ).complex.X m : Type) :=
  LinearMap.id
private lemma diagProd_d_single (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (m : ℕ)
    (c : CyclicTensorB (NormBar k G) ℓ (m + 1)) :
    ((diagProdResolution k G ℓ).complex.d (m + 1) m).hom
        (diagToP k G ℓ (m + 1) (Finsupp.single c 1)) =
      diagToP k G ℓ m (cyclicTensorHoriz (NormBar k G) ℓ m c) +
        diagToP k G ℓ m (cyclicTensorVert (NormBar k G) ℓ m c) := by
  dsimp only [diagToP]; rw [diagProdResolution_d]
  exact (BasisComplex.diffLin_single (CyclicTensorBasis (NormBar k G) ℓ) m c 1).trans (one_smul k _)
private def diagProdCell (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ) (q' : CyclicGrp ℓ)
    (a b' p q : ℕ) (habpq : a + p + (b' + q) = n) (u v : CyclicGrp ℓ)
    (y : NonDegTuple G p) (z : NonDegTuple G q) :
    (HomologicalComplex.tensorObj (diagProdResolution k G ℓ).complex
      (diagProdResolution k G ℓ).complex).X n :=
  let P := (diagProdResolution k G ℓ).complex
  (ιTensorObj P P (a + p) (b' + q) n habpq).hom
    (diagToP k G ℓ (a + p) (Finsupp.single (⟨⟨a, by omega⟩, (q' * u,
        (by omega : p = a + p - a) ▸ y)⟩ : CyclicTensorB (NormBar k G) ℓ (a + p)) (1 : k)) ⊗ₜ[k]
     diagToP k G ℓ (b' + q) (Finsupp.single (⟨⟨b', by omega⟩, (q' * v,
        (by omega : q = b' + q - b') ▸ z)⟩ : CyclicTensorB (NormBar k G) ℓ (b' + q)) (1 : k)))
private lemma diagProdCell_of_toP (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (q' : CyclicGrp ℓ) (a b' p q m₁ m₂ : ℕ) (hm1 : m₁ = a + p) (hm2 : m₂ = b' + q)
    (hsum : m₁ + m₂ = n) (u v : CyclicGrp ℓ) (y : NonDegTuple G p) (z : NonDegTuple G q) :
    let P := (diagProdResolution k G ℓ).complex
    (ιTensorObj P P m₁ m₂ n hsum).hom
      (diagToP k G ℓ m₁ (Finsupp.single (⟨⟨a, by omega⟩, (q' * u,
          (by omega : p = m₁ - a) ▸ y)⟩ : CyclicTensorB (NormBar k G) ℓ m₁) (1 : k)) ⊗ₜ[k]
       diagToP k G ℓ m₂ (Finsupp.single (⟨⟨b', by omega⟩, (q' * v,
          (by omega : q = m₂ - b') ▸ z)⟩ : CyclicTensorB (NormBar k G) ℓ m₂) (1 : k))) =
    diagProdCell k G ℓ n q' a b' p q (by omega) u v y z := by
  intro P; subst hm1; subst hm2; rfl
private lemma finsupp_sum_smul_add {α M : Type} [AddCommMonoid M] [Module k M]
    (u₁ u₂ : α →₀ k) (g : α → M) :
    (u₁ + u₂).sum (fun y c ↦ c • g y) =
      u₁.sum (fun y c ↦ c • g y) + u₂.sum (fun y c ↦ c • g y) :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul k _) (fun _ _ _ ↦ add_smul _ _ _)
private lemma finsupp_sum_smul_single {α M : Type} [AddCommMonoid M] [Module k M]
    (y : α) (c : k) (g : α → M) :
    (Finsupp.single y c).sum (fun z d ↦ d • g z) = c • g y :=
  Finsupp.sum_single_index (zero_smul k _)
private lemma diagProdDiagTerm_dL (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 1 + 1)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val))
    (a : Fin (i.val + 1)) (p : Fin (n + 1 - i.val + 1)) (u1 : CyclicGrp ℓ)
    (m : ℕ) (hm : a.val + p.val = m + 1) (m2 : ℕ) (hsum : m + m2 = n)
    (z2 : ((diagProdResolution k G ℓ).complex.X m2 : Type)) :
    let P := (diagProdResolution k G ℓ).complex
    let toP := diagToP k G ℓ
    (ιTensorObj P P m m2 n hsum).hom
      ((P.d (m + 1) m).hom (toP (m + 1) (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * u1,
          (by omega : p.val = m + 1 - a.val) ▸ frontNonDeg p x)⟩ :
          CyclicTensorB (NormBar k G) ℓ (m + 1)) (1 : k))) ⊗ₜ[k] z2) =
    (if ha : 0 < a.val then
      if Even (a.val - 1) then
        (ιTensorObj P P m m2 n hsum).hom
          (toP m (Finsupp.single (⟨⟨a.val - 1, by omega⟩, (q' * (cyclicGrpGen ℓ * u1),
            (by omega : p.val = m - (a.val - 1)) ▸ frontNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ m) 1) ⊗ₜ[k] z2) -
        (ιTensorObj P P m m2 n hsum).hom
          (toP m (Finsupp.single (⟨⟨a.val - 1, by omega⟩, (q' * u1,
            (by omega : p.val = m - (a.val - 1)) ▸ frontNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ m) 1) ⊗ₜ[k] z2)
      else
        ∑ j ∈ Finset.range ℓ, (ιTensorObj P P m m2 n hsum).hom
          (toP m (Finsupp.single (⟨⟨a.val - 1, by omega⟩, (q' * (cyclicGrpGen ℓ ^ j * u1),
            (by omega : p.val = m - (a.val - 1)) ▸ frontNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ m) 1) ⊗ₜ[k] z2)
    else 0) +
    (if hp : 0 < p.val then
      ((-1 : ℤ) ^ a.val) •
        ((NormBar k G).diff (p.val - 1) ((Nat.sub_add_cancel hp).symm ▸ frontNonDeg p x)).sum
          fun y c ↦ c • (ιTensorObj P P m m2 n hsum).hom
            (toP m (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * u1,
              (by omega : p.val - 1 = m - a.val) ▸ y)⟩ :
              CyclicTensorB (NormBar k G) ℓ m) 1) ⊗ₜ[k] z2)
    else 0) := by
  intro P toP
  rw [diagProd_d_single, TensorProduct.add_tmul, map_add]
  congr 1
  · simp_rw [cyclicTensorHoriz_eq]
    by_cases ha : 0 < a.val
    · rw [dite_eq_left ha, dite_eq_left ha]
      have hcast_f : ∀ {k₁ k₂ k₃ : ℕ} (h1 : k₁ = k₂) (h2 : k₂ = k₃) (w : NonDegTuple G k₁),
          (h2 ▸ (h1 ▸ w : NonDegTuple G k₂) : (NormBar k G).B k₃) = (h1.trans h2) ▸ w := by
        rintro _ _ _ rfl rfl _; rfl
      split_ifs
      · rw [map_sub, TensorProduct.sub_tmul, map_sub]
        simp only [hcast_f, mul_left_comm (cyclicGrpGen ℓ) q']; rfl
      · rw [map_sum, TensorProduct.sum_tmul, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [hcast_f, mul_left_comm (cyclicGrpGen ℓ ^ j) q']; rfl
    · rw [dite_eq_right ha, dite_eq_right ha, map_zero, TensorProduct.zero_tmul, map_zero]
  · simp_rw [cyclicTensorVert_eq]
    have hpos_iff : 0 < m + 1 - a.val ↔ 0 < p.val := by omega
    by_cases hp : 0 < p.val
    · have hztmul : ∀ (s : ℤ) (u : P.X m),
          (ιTensorObj P P m m2 n hsum).hom ((s • u) ⊗ₜ[k] z2) =
            s • (ιTensorObj P P m m2 n hsum).hom (u ⊗ₜ[k] z2) := fun s u ↦ by
        rw [← Int.cast_smul_eq_zsmul k, ← TensorProduct.smul_tmul', map_smul,
          Int.cast_smul_eq_zsmul]
      rw [dite_eq_left (hpos_iff.mpr hp), dite_eq_left hp, map_zsmul, hztmul]
      congr 1
      have hstep : ∀ (d : ℕ) (_hd1 : m + 1 - a.val = d + 1) (_hd2 : d = p.val - 1)
          (hd3 : d = m - a.val) (w : NonDegTuple G (d + 1)),
          (ιTensorObj P P m m2 n hsum).hom
            (toP m (((NormBar k G).diff d w).sum fun y c ↦
              Finsupp.single (⟨⟨a.val, by omega⟩, (q' * u1, hd3 ▸ y)⟩ :
                CyclicTensorB (NormBar k G) ℓ m) c) ⊗ₜ[k] z2) =
          ((NormBar k G).diff d w).sum fun y c ↦ c • (ιTensorObj P P m m2 n hsum).hom
            (toP m (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * u1, hd3 ▸ y)⟩ :
              CyclicTensorB (NormBar k G) ℓ m) 1) ⊗ₜ[k] z2) := by
        intro d _ _ hd3 w
        rw [Finsupp.sum, Finsupp.sum, map_sum, TensorProduct.sum_tmul, map_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finsupp.smul_single_one, map_smul, ← TensorProduct.smul_tmul', map_smul]
      have hcast_w : ∀ (k₁ k₂ k₃ : ℕ) (h1 : k₁ = k₂) (h2 : k₂ = k₃) (h3 : k₁ = k₃)
          (w : NonDegTuple G k₁),
          (h2 ▸ (h1 ▸ w : NonDegTuple G k₂) : (NormBar k G).B k₃) = h3 ▸ w := by
        rintro _ _ _ rfl rfl _ _; rfl
      have hsub_eq : m + 1 - a.val - 1 = p.val - 1 := by omega
      refine (hstep (m + 1 - a.val - 1) (by omega) hsub_eq (by omega) _).trans ?_
      have hcast_d : ∀ (d : ℕ) (hd : d = p.val - 1) (hd1 : p.val = d + 1) (hd2 : d = m - a.val),
          ((NormBar k G).diff d (hd1 ▸ frontNonDeg p x)).sum (fun y c ↦ c •
            (ιTensorObj P P m m2 n hsum).hom
              (toP m (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * u1, hd2 ▸ y)⟩ :
                CyclicTensorB (NormBar k G) ℓ m) 1) ⊗ₜ[k] z2)) =
          ((NormBar k G).diff (p.val - 1) ((Nat.sub_add_cancel hp).symm ▸ frontNonDeg p x)).sum
            fun y c ↦ c • (ιTensorObj P P m m2 n hsum).hom
              (toP m (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * u1, (by omega : p.val - 1 =
                m - a.val) ▸ y)⟩ :
                CyclicTensorB (NormBar k G) ℓ m) 1) ⊗ₜ[k] z2) := by
        rintro _ rfl _ _; rfl
      rw [hcast_w _ _ _ _ _ (by omega : p.val = m + 1 - a.val - 1 + 1)]
      exact hcast_d (m + 1 - a.val - 1) hsub_eq (by omega) (by omega)
    · rw [dite_eq_right (mt hpos_iff.mp hp), dite_eq_right hp, map_zero,
        TensorProduct.zero_tmul, map_zero]
private lemma diagProdDiagTerm_dR (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 1 + 1)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val))
    (a : Fin (i.val + 1)) (p : Fin (n + 1 - i.val + 1)) (u2 : CyclicGrp ℓ)
    (m1 m : ℕ) (hm : (i.val - a.val) + (n + 1 - i.val - p.val) = m + 1) (hsum : m1 + m = n)
    (z1 : ((diagProdResolution k G ℓ).complex.X m1 : Type)) :
    let P := (diagProdResolution k G ℓ).complex
    let toP := diagToP k G ℓ
    let r := i.val - a.val
    let q := n + 1 - i.val - p.val
    (ιTensorObj P P m1 m n hsum).hom
      (z1 ⊗ₜ[k] (P.d (m + 1) m).hom (toP (m + 1) (Finsupp.single (⟨⟨r, by omega⟩, (q' * u2,
          (by omega : n + 1 - i.val - p.val = m + 1 - r) ▸ backNonDeg p x)⟩ :
          CyclicTensorB (NormBar k G) ℓ (m + 1)) (1 : k)))) =
    (if hr : 0 < r then
      if Even (r - 1) then
        (ιTensorObj P P m1 m n hsum).hom
          (z1 ⊗ₜ[k] toP m (Finsupp.single (⟨⟨r - 1, by omega⟩, (q' * (cyclicGrpGen ℓ * u2),
            (by omega : n + 1 - i.val - p.val = m - (r - 1)) ▸ backNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ m) 1)) -
        (ιTensorObj P P m1 m n hsum).hom
          (z1 ⊗ₜ[k] toP m (Finsupp.single (⟨⟨r - 1, by omega⟩, (q' * u2,
            (by omega : n + 1 - i.val - p.val = m - (r - 1)) ▸ backNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ m) 1))
      else
        ∑ j ∈ Finset.range ℓ, (ιTensorObj P P m1 m n hsum).hom
          (z1 ⊗ₜ[k] toP m (Finsupp.single (⟨⟨r - 1, by omega⟩, (q' * (cyclicGrpGen ℓ ^ j * u2),
            (by omega : n + 1 - i.val - p.val = m - (r - 1)) ▸ backNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ m) 1))
    else 0) +
    (if hq : 0 < q then
      ((-1 : ℤ) ^ r) •
        ((NormBar k G).diff (q - 1) ((Nat.sub_add_cancel hq).symm ▸ backNonDeg p x)).sum
          fun z c ↦ c • (ιTensorObj P P m1 m n hsum).hom
            (z1 ⊗ₜ[k] toP m (Finsupp.single (⟨⟨r, by omega⟩, (q' * u2,
              (by omega : q - 1 = m - r) ▸ z)⟩ :
              CyclicTensorB (NormBar k G) ℓ m) 1))
    else 0) := by
  intro P toP r q
  rw [diagProd_d_single, TensorProduct.tmul_add, map_add]
  congr 1
  · simp_rw [cyclicTensorHoriz_eq]
    by_cases hr : 0 < r
    · rw [dite_eq_left hr, dite_eq_left hr]
      have hcast_b : ∀ {k₁ k₂ k₃ : ℕ} (h1 : k₁ = k₂) (h2 : k₂ = k₃) (w : NonDegTuple G k₁),
          (h2 ▸ (h1 ▸ w : NonDegTuple G k₂) : (NormBar k G).B k₃) = (h1.trans h2) ▸ w := by
        rintro _ _ _ rfl rfl _; rfl
      split_ifs
      · rw [map_sub, TensorProduct.tmul_sub, map_sub]
        simp only [hcast_b, mul_left_comm (cyclicGrpGen ℓ) q']; rfl
      · rw [map_sum, TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [hcast_b, mul_left_comm (cyclicGrpGen ℓ ^ j) q']; rfl
    · rw [dite_eq_right hr, dite_eq_right hr, map_zero, TensorProduct.tmul_zero, map_zero]
  · simp_rw [cyclicTensorVert_eq]
    have hpos_iff : 0 < m + 1 - r ↔ 0 < q := by omega
    by_cases hq : 0 < q
    · have hztmul : ∀ (s : ℤ) (u : P.X m),
          (ιTensorObj P P m1 m n hsum).hom (z1 ⊗ₜ[k] (s • u)) =
            s • (ιTensorObj P P m1 m n hsum).hom (z1 ⊗ₜ[k] u) := fun s u ↦ by
        rw [← Int.cast_smul_eq_zsmul k, TensorProduct.tmul_smul, map_smul, Int.cast_smul_eq_zsmul]
      rw [dite_eq_left (hpos_iff.mpr hq), dite_eq_left hq, map_zsmul, hztmul]
      congr 1
      have hstep : ∀ (d : ℕ) (_hd1 : m + 1 - r = d + 1) (_hd2 : d = q - 1)
          (hd3 : d = m - r) (w : NonDegTuple G (d + 1)),
          (ιTensorObj P P m1 m n hsum).hom
            (z1 ⊗ₜ[k] toP m (((NormBar k G).diff d w).sum fun z c ↦
              Finsupp.single (⟨⟨r, by omega⟩, (q' * u2, hd3 ▸ z)⟩ :
                CyclicTensorB (NormBar k G) ℓ m) c)) =
          ((NormBar k G).diff d w).sum fun z c ↦ c • (ιTensorObj P P m1 m n hsum).hom
            (z1 ⊗ₜ[k] toP m (Finsupp.single (⟨⟨r, by omega⟩, (q' * u2, hd3 ▸ z)⟩ :
              CyclicTensorB (NormBar k G) ℓ m) 1)) := by
        intro d _ _ hd3 w
        rw [Finsupp.sum, Finsupp.sum, map_sum, TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← Finsupp.smul_single_one, map_smul, TensorProduct.tmul_smul, map_smul]
      have hcast_w : ∀ (k₁ k₂ k₃ : ℕ) (h1 : k₁ = k₂) (h2 : k₂ = k₃) (h3 : k₁ = k₃)
          (w : NonDegTuple G k₁),
          (h2 ▸ (h1 ▸ w : NonDegTuple G k₂) : (NormBar k G).B k₃) = h3 ▸ w := by
        rintro _ _ _ rfl rfl _ _; rfl
      have hsub_eq : m + 1 - r - 1 = q - 1 := by omega
      refine (hstep (m + 1 - r - 1) (by omega) hsub_eq (by omega) _).trans ?_
      have hcast_d : ∀ (d : ℕ) (hd : d = q - 1) (hd1 : n + 1 - i.val - p.val = d + 1)
          (hd2 : d = m - r),
          ((NormBar k G).diff d (hd1 ▸ backNonDeg p x)).sum (fun z c ↦ c •
            (ιTensorObj P P m1 m n hsum).hom
              (z1 ⊗ₜ[k] toP m (Finsupp.single (⟨⟨r, by omega⟩, (q' * u2, hd2 ▸ z)⟩ :
                CyclicTensorB (NormBar k G) ℓ m) 1))) =
          ((NormBar k G).diff (q - 1) ((Nat.sub_add_cancel hq).symm ▸ backNonDeg p x)).sum
            fun z c ↦ c • (ιTensorObj P P m1 m n hsum).hom
              (z1 ⊗ₜ[k] toP m (Finsupp.single (⟨⟨r, by omega⟩, (q' * u2, (by omega : q - 1 =
                m - r) ▸ z)⟩ :
                CyclicTensorB (NormBar k G) ℓ m) 1)) := by
        rintro _ rfl _ _; rfl
      rw [hcast_w _ _ _ _ _ (by omega : n + 1 - i.val - p.val = m + 1 - r - 1 + 1)]
      exact hcast_d (m + 1 - r - 1) hsub_eq (by omega) (by omega)
    · rw [dite_eq_right (mt hpos_iff.mp hq), dite_eq_right hq, map_zero,
        TensorProduct.tmul_zero, map_zero]
private lemma diagProdDiagTerm_d_single_pos (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 1 + 1)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val))
    (a : Fin (i.val + 1)) (p : Fin (n + 1 - i.val + 1)) (uv : CyclicGrp ℓ × CyclicGrp ℓ)
    (happos : 0 < a.val + p.val) (hrqpos : 0 < (i.val - a.val) + (n + 1 - i.val - p.val)) :
    let P := (diagProdResolution k G ℓ).complex
    let T := HomologicalComplex.tensorObj P P
    let cell := diagProdCell k G ℓ n q'
    let r := i.val - a.val
    let q := n + 1 - i.val - p.val
    (T.d (n + 1) n).hom
      ((ιTensorObj P P (a.val + p.val) (n + 1 - (a.val + p.val)) (n + 1)
        (by have := a.isLt; have := i.isLt; have := p.isLt; omega)).hom
        (diagToP k G ℓ (a.val + p.val) (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1,
            (by omega : p.val = a.val + p.val - a.val) ▸ frontNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ (a.val + p.val)) (1 : k)) ⊗ₜ[k]
         diagToP k G ℓ (n + 1 - (a.val + p.val)) (Finsupp.single (⟨⟨r, by
           dsimp [r]; have := a.isLt; have := i.isLt; have := p.isLt; omega⟩,
            (q' * uv.2,
            (by dsimp [r]; have := a.isLt; have := i.isLt; have := p.isLt; omega :
              n + 1 - i.val - p.val = n + 1 - (a.val + p.val) - r) ▸ backNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ (n + 1 - (a.val + p.val))) (1 : k)))) =
      (if ha : 0 < a.val then
        if Even (a.val - 1) then
          cell (a.val - 1) r p.val q (by
            dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
            (cyclicGrpGen ℓ * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x) -
          cell (a.val - 1) r p.val q (by
            dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
            uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
        else
          ∑ j ∈ Finset.range ℓ,
            cell (a.val - 1) r p.val q (by
              dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
              (cyclicGrpGen ℓ ^ j * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x)
      else 0) +
      (if hr : 0 < r then
        ((-1 : ℤ) ^ (a.val + p.val)) •
          if Even (r - 1) then
            cell a.val (r - 1) p.val q (by
              dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
              uv.1 (cyclicGrpGen ℓ * uv.2) (frontNonDeg p x) (backNonDeg p x) -
            cell a.val (r - 1) p.val q (by
              dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
              uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
          else
            ∑ j ∈ Finset.range ℓ,
              cell a.val (r - 1) p.val q (by
                dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
                uv.1 (cyclicGrpGen ℓ ^ j * uv.2) (frontNonDeg p x) (backNonDeg p x)
      else 0) +
      (if hp : 0 < p.val then
        ((-1 : ℤ) ^ a.val) •
          ((NormBar k G).diff (p.val - 1) ((Nat.sub_add_cancel hp).symm ▸ frontNonDeg p x)).sum
            fun y c ↦ c • cell a.val r (p.val - 1) q
              (by dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
              uv.1 uv.2 y (backNonDeg p x)
      else 0) +
      (if hq : 0 < q then
        ((-1 : ℤ) ^ (a.val + p.val + r)) •
          ((NormBar k G).diff (q - 1) ((Nat.sub_add_cancel hq).symm ▸ backNonDeg p x)).sum
            fun z c ↦ c • cell a.val r p.val (q - 1)
              (by dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
              uv.1 uv.2 (frontNonDeg p x) z
      else 0) := by
  intro P T cell r q
  let toP := diagToP k G ℓ
  have hrq : r + q = n + 1 - (a.val + p.val) := by
    dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega
  obtain ⟨m1, hm1⟩ : ∃ m1, a.val + p.val = m1 + 1 := ⟨a.val + p.val - 1, by omega⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, r + q = m2 + 1 := ⟨r + q - 1, by omega⟩
  have hcast_ss : ∀ (k1 k2 : ℕ) (hk1 : k1 = m1 + 1) (hk2 : k2 = m2 + 1)
      (hsum : k1 + k2 = n + 1) (z1 : P.X k1) (z2 : P.X k2),
      (T.d (n + 1) n).hom ((ιTensorObj P P k1 k2 (n + 1) hsum).hom (z1 ⊗ₜ[k] z2)) =
      (ιTensorObj P P m1 (m2 + 1) n (by omega)).hom
        ((P.d (m1 + 1) m1).hom (hk1 ▸ z1) ⊗ₜ[k] (hk2 ▸ z2)) +
      ((-1 : ℤ) ^ (m1 + 1)) • (ιTensorObj P P (m1 + 1) m2 n (by omega)).hom
        ((hk1 ▸ z1) ⊗ₜ[k] (P.d (m2 + 1) m2).hom (hk2 ▸ z2)) := by
    rintro _ _ rfl rfl hsum z1 z2
    exact tensorObj_d_ι_tmul_succ_succ P m1 m2 n hsum z1 z2
  rw [hcast_ss (a.val + p.val) (n + 1 - (a.val + p.val)) hm1 (by omega) _ _ _]
  have hcz1 : ∀ (k1 : ℕ) (hk1 : k1 = m1 + 1) (h1 : p.val = k1 - a.val)
      (h2 : p.val = m1 + 1 - a.val),
      (hk1 ▸ toP k1 (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1, h1 ▸ frontNonDeg p x)⟩ :
        CyclicTensorB (NormBar k G) ℓ k1) (1 : k)) : P.X (m1 + 1)) =
      toP (m1 + 1) (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1, h2 ▸ frontNonDeg p x)⟩ :
        CyclicTensorB (NormBar k G) ℓ (m1 + 1)) 1) := by rintro _ rfl _ _; rfl
  have hcz2 : ∀ (k2 : ℕ) (hk2 : k2 = m2 + 1)
      (h1 : n + 1 - i.val - p.val = k2 - r) (h2 : n + 1 - i.val - p.val = m2 + 1 - r),
      (hk2 ▸ toP k2 (Finsupp.single (⟨⟨r, by omega⟩, (q' * uv.2, h1 ▸ backNonDeg p x)⟩ :
        CyclicTensorB (NormBar k G) ℓ k2) (1 : k)) : P.X (m2 + 1)) =
      toP (m2 + 1) (Finsupp.single (⟨⟨r, by omega⟩, (q' * uv.2, h2 ▸ backNonDeg p x)⟩ :
        CyclicTensorB (NormBar k G) ℓ (m2 + 1)) 1) := by rintro _ rfl _ _; rfl
  have hz1_eq := hcz1 (a.val + p.val) hm1 (by omega) (by omega)
  have hz2_eq := hcz2 (n + 1 - (a.val + p.val)) (by omega) (by omega) (by omega)
  have hL_eq :=
    (congrArg₂ (fun u v ↦ (ιTensorObj P P m1 (m2 + 1) n (by omega)).hom
      ((P.d (m1 + 1) m1).hom u ⊗ₜ[k] v)) hz1_eq hz2_eq).trans
      (diagProdDiagTerm_dL k G ℓ n i q' x a p uv.1 m1 hm1 (m2 + 1) (by omega) _)
  have hR_eq :=
    (congrArg₂ (fun u v ↦ (ιTensorObj P P (m1 + 1) m2 n (by omega)).hom
      (u ⊗ₜ[k] (P.d (m2 + 1) m2).hom v)) hz1_eq hz2_eq).trans
      (diagProdDiagTerm_dR k G ℓ n i q' x a p uv.2 (m1 + 1) m2 hm2 (by omega) _)
  have hL_cells : (ιTensorObj P P m1 (m2 + 1) n (by omega)).hom
      ((P.d (m1 + 1) m1).hom (hm1 ▸ toP (a.val + p.val) (Finsupp.single (⟨⟨a.val, by omega⟩,
          (q' * uv.1, (by omega : p.val = a.val + p.val - a.val) ▸ frontNonDeg p x)⟩ :
          CyclicTensorB (NormBar k G) ℓ (a.val + p.val)) (1 : k))) ⊗ₜ[k]
       ((by omega : n + 1 - (a.val + p.val) = m2 + 1) ▸ toP (n + 1 - (a.val + p.val))
          (Finsupp.single (⟨⟨r, by omega⟩, (q' * uv.2,
            (by omega : n + 1 - i.val - p.val = n + 1 - (a.val + p.val) - r) ▸ backNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ (n + 1 - (a.val + p.val))) (1 : k)))) =
      (if ha : 0 < a.val then
        if Even (a.val - 1) then
          cell (a.val - 1) r p.val q (by dsimp [r, q]; omega)
            (cyclicGrpGen ℓ * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x) -
          cell (a.val - 1) r p.val q (by dsimp [r, q]; omega)
            uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
        else
          ∑ j ∈ Finset.range ℓ,
            cell (a.val - 1) r p.val q (by dsimp [r, q]; omega)
              (cyclicGrpGen ℓ ^ j * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x)
      else 0) +
      (if hp : 0 < p.val then
        ((-1 : ℤ) ^ a.val) •
          ((NormBar k G).diff (p.val - 1) ((Nat.sub_add_cancel hp).symm ▸ frontNonDeg p x)).sum
            fun y c ↦ c • cell a.val r (p.val - 1) q (by dsimp [r, q]; omega)
              uv.1 uv.2 y (backNonDeg p x)
      else 0) := by
    refine hL_eq.trans (congrArg₂ (· + ·) ?_ ?_)
    · by_cases ha : 0 < a.val
      · rw [dite_eq_left ha, dite_eq_left ha]
        split_ifs
        · exact congrArg₂ (· - ·)
            (diagProdCell_of_toP k G ℓ n q' (a.val - 1) r p.val q m1 (m2 + 1) (by omega)
              hm2.symm (by omega) (cyclicGrpGen ℓ * uv.1) uv.2
              (frontNonDeg p x) (backNonDeg p x))
            (diagProdCell_of_toP k G ℓ n q' (a.val - 1) r p.val q m1 (m2 + 1) (by omega)
              hm2.symm (by omega) uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x))
        · refine Finset.sum_congr rfl fun j _ ↦
            diagProdCell_of_toP k G ℓ n q' (a.val - 1) r p.val q m1 (m2 + 1) (by omega)
              hm2.symm (by omega) (cyclicGrpGen ℓ ^ j * uv.1) uv.2
              (frontNonDeg p x) (backNonDeg p x)
      · rw [dite_eq_right ha, dite_eq_right ha]
    · by_cases hp : 0 < p.val
      · rw [dite_eq_left hp, dite_eq_left hp]; congr 1
        refine Finsupp.sum_congr fun y _ ↦ ?_
        congr 1
        exact diagProdCell_of_toP k G ℓ n q' a.val r (p.val - 1) q m1 (m2 + 1) (by omega)
          hm2.symm (by omega) uv.1 uv.2 y (backNonDeg p x)
      · rw [dite_eq_right hp, dite_eq_right hp]
  have hR_cells : ((-1 : ℤ) ^ (m1 + 1)) • (ιTensorObj P P (m1 + 1) m2 n (by omega)).hom
      ((hm1 ▸ toP (a.val + p.val) (Finsupp.single (⟨⟨a.val, by omega⟩,
          (q' * uv.1, (by omega : p.val = a.val + p.val - a.val) ▸ frontNonDeg p x)⟩ :
          CyclicTensorB (NormBar k G) ℓ (a.val + p.val)) (1 : k))) ⊗ₜ[k]
       (P.d (m2 + 1) m2).hom ((by omega : n + 1 - (a.val + p.val) = m2 + 1) ▸
          toP (n + 1 - (a.val + p.val)) (Finsupp.single (⟨⟨r, by omega⟩, (q' * uv.2,
            (by omega : n + 1 - i.val - p.val = n + 1 - (a.val + p.val) - r) ▸ backNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ (n + 1 - (a.val + p.val))) (1 : k)))) =
      (if hr : 0 < r then
        ((-1 : ℤ) ^ (a.val + p.val)) •
          if Even (r - 1) then
            cell a.val (r - 1) p.val q (by dsimp [r, q]; omega)
              uv.1 (cyclicGrpGen ℓ * uv.2) (frontNonDeg p x) (backNonDeg p x) -
            cell a.val (r - 1) p.val q (by dsimp [r, q]; omega)
              uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
          else
            ∑ j ∈ Finset.range ℓ,
              cell a.val (r - 1) p.val q (by dsimp [r, q]; omega)
                uv.1 (cyclicGrpGen ℓ ^ j * uv.2) (frontNonDeg p x) (backNonDeg p x)
      else 0) +
      (if hq : 0 < q then
        ((-1 : ℤ) ^ (a.val + p.val + r)) •
          ((NormBar k G).diff (q - 1) ((Nat.sub_add_cancel hq).symm ▸ backNonDeg p x)).sum
            fun z c ↦ c • cell a.val r p.val (q - 1) (by dsimp [r, q]; omega)
              uv.1 uv.2 (frontNonDeg p x) z
      else 0) := by
    have hpow1 : ((-1 : ℤ) ^ (m1 + 1)) = (-1 : ℤ) ^ (a.val + p.val) :=
      congrArg ((-1 : ℤ) ^ ·) hm1.symm
    refine ((congrArg (((-1 : ℤ) ^ (m1 + 1)) • ·) hR_eq).trans (smul_add _ _ _)).trans ?_
    rw [hpow1]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hr : 0 < r
      · rw [dite_eq_left hr, dite_eq_left hr]; congr 1
        split_ifs
        · exact congrArg₂ (· - ·)
            (diagProdCell_of_toP k G ℓ n q' a.val (r - 1) p.val q (m1 + 1) m2 hm1.symm
              (by omega) (by omega) uv.1 (cyclicGrpGen ℓ * uv.2)
              (frontNonDeg p x) (backNonDeg p x))
            (diagProdCell_of_toP k G ℓ n q' a.val (r - 1) p.val q (m1 + 1) m2 hm1.symm
              (by omega) (by omega) uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x))
        · refine Finset.sum_congr rfl fun j _ ↦
            diagProdCell_of_toP k G ℓ n q' a.val (r - 1) p.val q (m1 + 1) m2 hm1.symm
              (by omega) (by omega) uv.1 (cyclicGrpGen ℓ ^ j * uv.2)
              (frontNonDeg p x) (backNonDeg p x)
      · rw [dite_eq_right hr, dite_eq_right hr, smul_zero]
    · by_cases hq : 0 < q
      · rw [dite_eq_left hq, dite_eq_left hq, ← mul_zsmul, ← pow_add]; congr 1
        refine Finsupp.sum_congr fun z _ ↦ ?_
        congr 1
        exact diagProdCell_of_toP k G ℓ n q' a.val r p.val (q - 1) (m1 + 1) m2 hm1.symm
          (by omega) (by omega) uv.1 uv.2 (frontNonDeg p x) z
      · rw [dite_eq_right hq, dite_eq_right hq, smul_zero]
  rw [hL_cells, hR_cells]; abel
private lemma diagProdDiagTerm_d_single (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 1 + 1)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val))
    (a : Fin (i.val + 1)) (p : Fin (n + 1 - i.val + 1)) (uv : CyclicGrp ℓ × CyclicGrp ℓ) :
    let P := (diagProdResolution k G ℓ).complex
    let T := HomologicalComplex.tensorObj P P
    let cell := diagProdCell k G ℓ n q'
    let r := i.val - a.val
    let q := n + 1 - i.val - p.val
    (T.d (n + 1) n).hom
      ((ιTensorObj P P (a.val + p.val) (n + 1 - (a.val + p.val)) (n + 1)
        (by have := a.isLt; have := i.isLt; have := p.isLt; omega)).hom
        (diagToP k G ℓ (a.val + p.val) (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1,
            (by omega : p.val = a.val + p.val - a.val) ▸ frontNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ (a.val + p.val)) (1 : k)) ⊗ₜ[k]
         diagToP k G ℓ (n + 1 - (a.val + p.val)) (Finsupp.single (⟨⟨r, by
           dsimp [r]; have := a.isLt; have := i.isLt; have := p.isLt; omega⟩,
            (q' * uv.2,
            (by dsimp [r]; have := a.isLt; have := i.isLt; have := p.isLt; omega :
              n + 1 - i.val - p.val = n + 1 - (a.val + p.val) - r) ▸ backNonDeg p x)⟩ :
            CyclicTensorB (NormBar k G) ℓ (n + 1 - (a.val + p.val))) (1 : k)))) =
      (if ha : 0 < a.val then
        if Even (a.val - 1) then
          cell (a.val - 1) r p.val q (by
            dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
            (cyclicGrpGen ℓ * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x) -
          cell (a.val - 1) r p.val q (by
            dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
            uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
        else
          ∑ j ∈ Finset.range ℓ,
            cell (a.val - 1) r p.val q (by
              dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
              (cyclicGrpGen ℓ ^ j * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x)
      else 0) +
      (if hr : 0 < r then
        ((-1 : ℤ) ^ (a.val + p.val)) •
          if Even (r - 1) then
            cell a.val (r - 1) p.val q (by
              dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
              uv.1 (cyclicGrpGen ℓ * uv.2) (frontNonDeg p x) (backNonDeg p x) -
            cell a.val (r - 1) p.val q (by
              dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
              uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
          else
            ∑ j ∈ Finset.range ℓ,
              cell a.val (r - 1) p.val q (by
                dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
                uv.1 (cyclicGrpGen ℓ ^ j * uv.2) (frontNonDeg p x) (backNonDeg p x)
      else 0) +
      (if hp : 0 < p.val then
        ((-1 : ℤ) ^ a.val) •
          ((NormBar k G).diff (p.val - 1) ((Nat.sub_add_cancel hp).symm ▸ frontNonDeg p x)).sum
            fun y c ↦ c • cell a.val r (p.val - 1) q
              (by dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
              uv.1 uv.2 y (backNonDeg p x)
      else 0) +
      (if hq : 0 < q then
        ((-1 : ℤ) ^ (a.val + p.val + r)) •
          ((NormBar k G).diff (q - 1) ((Nat.sub_add_cancel hq).symm ▸ backNonDeg p x)).sum
            fun z c ↦ c • cell a.val r p.val (q - 1)
              (by dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega)
              uv.1 uv.2 (frontNonDeg p x) z
      else 0) := by
    intro P T cell r q
    let toP := diagToP k G ℓ
    have hrq : r + q = n + 1 - (a.val + p.val) := by
      dsimp [r, q]; have := a.isLt; have := i.isLt; have := p.isLt; omega
    -- Now combine using `tensorObj_d_ι_tmul_*` across the 3 cases
    rcases Nat.eq_zero_or_pos (a.val + p.val) with hap0 | happos
    · have _ha0 : a.val = 0 := by omega
      have _hp0 : p.val = 0 := by omega
      have hcast_0 : ∀ (m1 m2 : ℕ) (hm1 : m1 = 0) (hm2 : m2 = n + 1) (hsum : m1 + m2 = n + 1)
          (z1 : P.X m1) (z2 : P.X m2),
          (T.d (n + 1) n).hom ((ιTensorObj P P m1 m2 (n + 1) hsum).hom (z1 ⊗ₜ[k] z2)) =
          (ιTensorObj P P 0 n n (zero_add n)).hom
            ((hm1 ▸ z1) ⊗ₜ[k] (P.d (n + 1) n).hom (hm2 ▸ z2)) := by
        rintro _ _ rfl rfl _ z1 z2; exact tensorObj_d_ι_tmul_zero_left P n z1 z2
      rw [hcast_0 (a.val + p.val) (n + 1 - (a.val + p.val)) hap0 (by omega) _ _ _]
      have hpow0 : ((-1 : ℤ) ^ (a.val + p.val)) = 1 := by rw [hap0, pow_zero]
      have hpowr : ((-1 : ℤ) ^ (a.val + p.val + r)) = (-1 : ℤ) ^ r := by rw [hap0, zero_add]
      rw [dite_eq_right (by omega : ¬ 0 < a.val), dite_eq_right (by omega : ¬ 0 < p.val),
        zero_add, add_zero, hpow0, hpowr]
      simp only [one_zsmul]
      have hcast_z : ∀ (m : ℕ) (hm : m = n + 1)
          (h1 : n + 1 - i.val - p.val = m - r) (h2 : n + 1 - i.val - p.val = n + 1 - r),
          (hm ▸ toP m (Finsupp.single (⟨⟨r, by omega⟩, (q' * uv.2, h1 ▸ backNonDeg p x)⟩ :
              CyclicTensorB (NormBar k G) ℓ m) (1 : k)) : P.X (n + 1)) =
          toP (n + 1) (Finsupp.single (⟨⟨r, by omega⟩, (q' * uv.2, h2 ▸ backNonDeg p x)⟩ :
              CyclicTensorB (NormBar k G) ℓ (n + 1)) (1 : k)) := by
        rintro _ rfl _ _; rfl
      rw [hcast_z (n + 1 - (a.val + p.val)) (by omega) _ (by omega),
        diagProdDiagTerm_dR k G ℓ n i q' x a p uv.2 0 n (by omega) (zero_add n)]
      have hcast_0' : ∀ (m : ℕ) (hm : m = 0) (hm2 : ℕ) (hsum : m + hm2 = n) (hsum0 : 0 + hm2 = n)
          (z2 : P.X hm2),
          (ιTensorObj P P 0 hm2 n hsum0).hom
            ((hm ▸ toP m (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1,
              (by omega : p.val = m - a.val) ▸ frontNonDeg p x)⟩ :
              CyclicTensorB (NormBar k G) ℓ m) (1 : k))) ⊗ₜ[k] z2) =
          (ιTensorObj P P m hm2 n hsum).hom
            (toP m (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1,
              (by omega : p.val = m - a.val) ▸ frontNonDeg p x)⟩ :
              CyclicTensorB (NormBar k G) ℓ m) (1 : k)) ⊗ₜ[k] z2) := by
        rintro _ rfl _ _ _ _; rfl
      congr 1
      · by_cases hr : 0 < r
        · rw [dite_eq_left hr, dite_eq_left hr]
          split_ifs
          · rw [hcast_0' (a.val + p.val) hap0 n (by omega) (zero_add n),
              hcast_0' (a.val + p.val) hap0 n (by omega) (zero_add n)]
            exact congrArg₂ (· - ·)
              (diagProdCell_of_toP k G ℓ n q' a.val (r - 1) p.val q _ n rfl (by omega) (by omega)
                uv.1 (cyclicGrpGen ℓ * uv.2) (frontNonDeg p x) (backNonDeg p x))
              (diagProdCell_of_toP k G ℓ n q' a.val (r - 1) p.val q _ n rfl (by omega) (by omega)
                uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x))
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hcast_0' (a.val + p.val) hap0 n (by omega) (zero_add n)]
            exact diagProdCell_of_toP k G ℓ n q' a.val (r - 1) p.val q _ n rfl (by omega)
              (by omega) uv.1 (cyclicGrpGen ℓ ^ j * uv.2) (frontNonDeg p x) (backNonDeg p x)
        · rw [dite_eq_right hr, dite_eq_right hr]
      · by_cases hq : 0 < q
        · rw [dite_eq_left hq, dite_eq_left hq]
          congr 1; refine Finsupp.sum_congr fun z _c ↦ ?_; congr 1
          rw [hcast_0' (a.val + p.val) hap0 n (by omega) (zero_add n)]
          exact diagProdCell_of_toP k G ℓ n q' a.val r p.val (q - 1) _ n rfl (by omega) (by omega)
            uv.1 uv.2 (frontNonDeg p x) z
        · rw [dite_eq_right hq, dite_eq_right hq]
    · rcases Nat.eq_zero_or_pos (r + q) with hrq0 | hrqpos
      · have hr0 : r = 0 := by omega
        have _hq0 : q = 0 := by omega
        have hap_eq : a.val + p.val = n + 1 := by omega
        have hcast_0 : ∀ (m1 m2 : ℕ) (hm1 : m1 = n + 1) (hm2 : m2 = 0) (hsum : m1 + m2 = n + 1)
            (z1 : P.X m1) (z2 : P.X m2),
            (T.d (n + 1) n).hom ((ιTensorObj P P m1 m2 (n + 1) hsum).hom (z1 ⊗ₜ[k] z2)) =
            (ιTensorObj P P n 0 n (add_zero n)).hom
              ((P.d (n + 1) n).hom (hm1 ▸ z1) ⊗ₜ[k] (hm2 ▸ z2)) := by
          rintro _ _ rfl rfl _ z1 z2; exact tensorObj_d_ι_tmul_succ_zero P n z1 z2
        rw [hcast_0 (a.val + p.val) (n + 1 - (a.val + p.val)) hap_eq (by omega) _ _ _]
        rw [dite_eq_right (by omega : ¬ 0 < r), dite_eq_right (by omega : ¬ 0 < q),
          add_zero, add_zero]
        have hcast_z : ∀ (m : ℕ) (hm : m = n + 1) (h1 : p.val = m - a.val)
            (h2 : p.val = n + 1 - a.val),
            (hm ▸ toP m (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1, h1 ▸ frontNonDeg p x)⟩ :
                CyclicTensorB (NormBar k G) ℓ m) (1 : k)) : P.X (n + 1)) =
            toP (n + 1) (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1, h2 ▸ frontNonDeg p x)⟩ :
                CyclicTensorB (NormBar k G) ℓ (n + 1)) (1 : k)) := by
          rintro _ rfl _ _; rfl
        rw [hcast_z (a.val + p.val) hap_eq _ (by omega),
          diagProdDiagTerm_dL k G ℓ n i q' x a p uv.1 n hap_eq 0 (add_zero n)]
        have hcast_0' : ∀ (m : ℕ) (hm : m = 0) (hm1 : ℕ) (hsum : hm1 + m = n) (hsum0 : hm1 + 0 = n)
            (z1 : P.X hm1),
            (ιTensorObj P P hm1 0 n hsum0).hom
              (z1 ⊗ₜ[k] (hm ▸ toP m (Finsupp.single (⟨⟨r, by omega⟩, (q' * uv.2,
                (by omega : n + 1 - i.val - p.val = m - r) ▸ backNonDeg p x)⟩ :
                CyclicTensorB (NormBar k G) ℓ m) (1 : k)))) =
            (ιTensorObj P P hm1 m n hsum).hom
              (z1 ⊗ₜ[k] toP m (Finsupp.single (⟨⟨r, by omega⟩, (q' * uv.2,
                (by omega : n + 1 - i.val - p.val = m - r) ▸ backNonDeg p x)⟩ :
                CyclicTensorB (NormBar k G) ℓ m) (1 : k))) := by
          rintro _ rfl _ _ _ _; rfl
        congr 1
        · have hcell_h : ∀ (_ha : 0 < a.val) (m₁ m₂ : ℕ) (hm1 : m₁ = a.val - 1 + p.val)
              (hm2 : m₂ = r + q) (hsum : m₁ + m₂ = n) (u' : CyclicGrp ℓ),
              (ιTensorObj P P m₁ m₂ n hsum).hom
                (toP m₁ (Finsupp.single (⟨⟨a.val - 1, by omega⟩, (q' * u',
                  (by omega : p.val = m₁ - (a.val - 1)) ▸ frontNonDeg p x)⟩ :
                  CyclicTensorB (NormBar k G) ℓ m₁) 1) ⊗ₜ[k]
                 toP m₂ (Finsupp.single (⟨⟨r, by omega⟩, (q' * uv.2,
                  (by omega : n + 1 - i.val - p.val = m₂ - r) ▸ backNonDeg p x)⟩ :
                  CyclicTensorB (NormBar k G) ℓ m₂) 1)) =
              cell (a.val - 1) r p.val q (by dsimp [r, q]; omega) u' uv.2
                (frontNonDeg p x) (backNonDeg p x) := by rintro _ _ _ rfl rfl _ _; rfl
          by_cases ha : 0 < a.val
          · rw [dite_eq_left ha, dite_eq_left ha]
            split_ifs
            · rw [hcast_0' (n + 1 - (a.val + p.val)) (by omega) n (by omega) (add_zero n),
                hcast_0' (n + 1 - (a.val + p.val)) (by omega) n (by omega) (add_zero n)]
              exact congrArg₂ (· - ·)
                (hcell_h ha n _ (by omega) hrq.symm (by omega) (cyclicGrpGen ℓ * uv.1))
                (hcell_h ha n _ (by omega) hrq.symm (by omega) uv.1)
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hcast_0' (n + 1 - (a.val + p.val)) (by omega) n (by omega) (add_zero n)]
              exact hcell_h ha n _ (by omega) hrq.symm (by omega) (cyclicGrpGen ℓ ^ j * uv.1)
          · rw [dite_eq_right ha, dite_eq_right ha]
        · by_cases hp : 0 < p.val
          · rw [dite_eq_left hp, dite_eq_left hp]; congr 1
            refine Finsupp.sum_congr fun y _c ↦ ?_; congr 1
            rw [hcast_0' (n + 1 - (a.val + p.val)) (by omega) n (by omega) (add_zero n)]
            have hcell_v : ∀ (m₁ m₂ : ℕ) (hm1 : m₁ = a.val + (p.val - 1)) (hm2 : m₂ = r + q)
                (hsum : m₁ + m₂ = n),
                (ιTensorObj P P m₁ m₂ n hsum).hom
                  (toP m₁ (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1,
                    (by omega : p.val - 1 = m₁ - a.val) ▸ y)⟩ :
                    CyclicTensorB (NormBar k G) ℓ m₁) 1) ⊗ₜ[k]
                   toP m₂ (Finsupp.single (⟨⟨r, by omega⟩, (q' * uv.2,
                    (by omega : n + 1 - i.val - p.val = m₂ - r) ▸ backNonDeg p x)⟩ :
                    CyclicTensorB (NormBar k G) ℓ m₂) 1)) =
                cell a.val r (p.val - 1) q (by dsimp [r, q]; omega) uv.1 uv.2 y
                  (backNonDeg p x) := by rintro _ _ rfl rfl _; rfl
            exact hcell_v n _ (by omega) hrq.symm (by omega)
          · rw [dite_eq_right hp, dite_eq_right hp]
      · exact diagProdDiagTerm_d_single_pos k G ℓ n i q' x a p uv happos hrqpos
private lemma diagProdCell_eq (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ) (q' : CyclicGrp ℓ)
    (a b' p q : ℕ) (habpq : a + p + (b' + q) = n) (h2 : b' + q = n - (a + p))
    (u v : CyclicGrp ℓ) (y : NonDegTuple G p) (z : NonDegTuple G q) :
    let P := (diagProdResolution k G ℓ).complex
    (ιTensorObj P P (a + p) (n - (a + p)) n (by omega)).hom
      (Finsupp.single (⟨⟨a, by omega⟩, (q' * u, (by omega : p = a + p - a) ▸ y)⟩ :
          CyclicTensorB (NormBar k G) ℓ (a + p)) (1 : k) ⊗ₜ[k]
       Finsupp.single (⟨⟨b', by omega⟩, (q' * v,
          (by omega : q = n - (a + p) - b') ▸ z)⟩ :
          CyclicTensorB (NormBar k G) ℓ (n - (a + p))) (1 : k)) =
    diagProdCell k G ℓ n q' a b' p q habpq u v y z := by
  intro P
  have hstep : ∀ (m : ℕ) (hm : b' + q = m) (hsum : a + p + m = n),
      (ιTensorObj P P (a + p) m n hsum).hom
        (Finsupp.single (⟨⟨a, by omega⟩, (q' * u, (by omega : p = a + p - a) ▸ y)⟩ :
            CyclicTensorB (NormBar k G) ℓ (a + p)) (1 : k) ⊗ₜ[k]
         Finsupp.single (⟨⟨b', by omega⟩, (q' * v, (by omega : q = m - b') ▸ z)⟩ :
            CyclicTensorB (NormBar k G) ℓ m) (1 : k)) =
      diagProdCell k G ℓ n q' a b' p q habpq u v y z := by
    rintro _ rfl _; rfl
  exact hstep (n - (a + p)) h2 (by omega)
private lemma diagProdDiagTerm_comm_horiz (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 1 + 1)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val)) :
    let cell := diagProdCell k G ℓ n q'
    (∑ p : Fin (n + 1 - i.val + 1), ∑ a : Fin (i.val + 1),
      ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) •
        ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
          (if ha : 0 < a.val then
            if Even (a.val - 1) then
              cell (a.val - 1) (i.val - a.val) p.val (n + 1 - i.val - p.val) (by
                have := a.isLt; have := i.isLt; have := p.isLt; omega)
                (cyclicGrpGen ℓ * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x) -
              cell (a.val - 1) (i.val - a.val) p.val (n + 1 - i.val - p.val) (by
                have := a.isLt; have := i.isLt; have := p.isLt; omega)
                uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
            else
              ∑ j ∈ Finset.range ℓ,
                cell (a.val - 1) (i.val - a.val) p.val (n + 1 - i.val - p.val) (by
                  have := a.isLt; have := i.isLt; have := p.isLt; omega)
                  (cyclicGrpGen ℓ ^ j * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x)
          else 0) +
          (if hr : 0 < i.val - a.val then
            ((-1 : ℤ) ^ (a.val + p.val)) •
              if Even (i.val - a.val - 1) then
                cell a.val (i.val - a.val - 1) p.val (n + 1 - i.val - p.val) (by
                  have := a.isLt; have := i.isLt; have := p.isLt; omega)
                  uv.1 (cyclicGrpGen ℓ * uv.2) (frontNonDeg p x) (backNonDeg p x) -
                cell a.val (i.val - a.val - 1) p.val (n + 1 - i.val - p.val) (by
                  have := a.isLt; have := i.isLt; have := p.isLt; omega)
                  uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
              else
                ∑ j ∈ Finset.range ℓ,
                  cell a.val (i.val - a.val - 1) p.val (n + 1 - i.val - p.val) (by
                    have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    uv.1 (cyclicGrpGen ℓ ^ j * uv.2) (frontNonDeg p x) (backNonDeg p x)
          else 0)).sum) =
    (Finsupp.linearCombination k (diagProdDiagTerm k G ℓ n))
      (cyclicTensorHoriz (NormBar k G) ℓ n ⟨i, (q', x)⟩) := by
    intro cell
    let P := (diagProdResolution k G ℓ).complex
    let T := HomologicalComplex.tensorObj P P
    have hcell_eq := diagProdCell_eq k G ℓ n q'
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · simp_rw [cyclicTensorHoriz_eq]; rw [dite_eq_right (by omega), map_zero]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      have ha0 : a.val = 0 := by have := a.isLt; omega
      simp [ha0, hi0]
    · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
      simp_rw [cyclicTensorHoriz_eq]; rw [dite_eq_left hipos]
      have hsub_i : i.val - 1 = i' := by omega
      -- Rewrite RHS via `diagProdDiagTerm`
      have hRHS_H : (Finsupp.linearCombination k (diagProdDiagTerm k G ℓ n))
          (if Even (i.val - 1) then
            Finsupp.single ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
              (cyclicGrpGen ℓ * q', (by omega : n + 1 - i.val = n - (i.val - 1)) ▸ x)⟩ 1 -
            Finsupp.single ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
              (q', (by omega : n + 1 - i.val = n - (i.val - 1)) ▸ x)⟩ 1
          else
            ∑ j ∈ Finset.range ℓ, Finsupp.single ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
              (cyclicGrpGen ℓ ^ j * q', (by omega : n + 1 - i.val = n - (i.val - 1)) ▸ x)⟩ 1) =
          ∑ p : Fin (n + 1 - i.val + 1), ∑ a : Fin (i' + 1),
            ((-1 : ℤ) ^ ((i' - a.val) * p.val)) •
              ((cyclicDiagPairs ℓ a.val (i' - a.val)).map fun uv ↦
                if Even i' then
                  cell a.val (i' - a.val) p.val (n + 1 - i.val - p.val) (by
                    have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    (cyclicGrpGen ℓ * uv.1) (cyclicGrpGen ℓ * uv.2) (frontNonDeg p x)
                      (backNonDeg p x) -
                  cell a.val (i' - a.val) p.val (n + 1 - i.val - p.val) (by
                    have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
                else
                  ∑ j ∈ Finset.range ℓ,
                    cell a.val (i' - a.val) p.val (n + 1 - i.val - p.val) (by
                      have := a.isLt; have := i.isLt; have := p.isLt; omega)
                      (cyclicGrpGen ℓ ^ j * uv.1) (cyclicGrpGen ℓ ^ j * uv.2) (frontNonDeg p x)
                        (backNonDeg p x)).sum := by
        have hdiag_q : ∀ (u : CyclicGrp ℓ),
            diagProdDiagTerm k G ℓ n ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
              (u * q', (by omega : n + 1 - i.val = n - (i.val - 1)) ▸ x)⟩ =
            ∑ p : Fin (n + 1 - i.val + 1), ∑ a : Fin (i' + 1),
              ((-1 : ℤ) ^ ((i' - a.val) * p.val)) •
                ((cyclicDiagPairs ℓ a.val (i' - a.val)).map fun uv ↦
                  cell a.val (i' - a.val) p.val (n + 1 - i.val - p.val) (by
                    have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    (u * uv.1) (u * uv.2) (frontNonDeg p x) (backNonDeg p x)).sum := fun u ↦ by
          unfold diagProdDiagTerm; dsimp only
          rw [Finset.sum_comm]
          refine Finset.sum_nbij'
            (fun p : Fin (n - (i.val - 1) + 1) ↦ (⟨p.val, by have := p.isLt; omega⟩ : Fin (n +
              1 - i.val + 1)))
            (fun p : Fin (n + 1 - i.val + 1) ↦ (⟨p.val, by have := p.isLt; omega⟩ : Fin (n -
              (i.val - 1) + 1)))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun p _ ↦ ?_
          refine Finset.sum_nbij'
            (fun a : Fin (i.val - 1 + 1) ↦ (⟨a.val, by have := a.isLt; omega⟩ : Fin (i' + 1)))
            (fun a : Fin (i' + 1) ↦ (⟨a.val, by have := a.isLt; omega⟩ : Fin (i.val - 1 + 1)))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun a _ ↦ ?_
          have hstep_a : ∀ (k' : ℕ) (hk' : i' = k') (q₂ : ℕ) (hq₂ : n + 1 - i.val = q₂)
              (a' : Fin (k' + 1)) (p' : Fin (q₂ + 1))
              (ha_lt : a'.val ≤ k') (hp_lt : p'.val ≤ q₂)
              (hsum_lt : a'.val + p'.val ≤ n),
              ((-1 : ℤ) ^ ((k' - a'.val) * p'.val)) •
                ((cyclicDiagPairs ℓ a'.val (k' - a'.val)).map fun uv ↦
                  (ιTensorObj P P (a'.val + p'.val) (n - (a'.val + p'.val)) n
                    (Nat.add_sub_of_le hsum_lt)).hom
                    (Finsupp.single (⟨⟨a'.val, by omega⟩, (u * q' * uv.1,
                        (by omega : p'.val = a'.val + p'.val - a'.val) ▸
                          frontNonDeg p' (hq₂ ▸ x))⟩ :
                        CyclicTensorB (NormBar k G) ℓ (a'.val + p'.val)) (1 : k) ⊗ₜ[k]
                     Finsupp.single (⟨⟨k' - a'.val, by omega⟩, (u * q' * uv.2,
                        (by omega : q₂ - p'.val = n - (a'.val + p'.val) - (k' - a'.val)) ▸
                          backNonDeg p' (hq₂ ▸ x))⟩ :
                        CyclicTensorB (NormBar k G) ℓ (n - (a'.val + p'.val))) (1 : k))).sum =
              ((-1 : ℤ) ^ ((i' - a'.val) * p'.val)) •
                ((cyclicDiagPairs ℓ a'.val (i' - a'.val)).map fun uv ↦
                  cell a'.val (i' - a'.val) p'.val (n + 1 - i.val - p'.val)
                    (by omega) (u * uv.1) (u * uv.2)
                    (frontNonDeg (⟨p'.val, by omega⟩ : Fin (n + 1 - i.val + 1)) x)
                    (backNonDeg (⟨p'.val, by omega⟩ : Fin (n + 1 - i.val + 1)) x)).sum := by
            rintro _ rfl _ rfl a' p' _ _ _
            congr 2
            refine List.map_congr_left fun uv _ ↦ ?_
            have h1 : u * q' * uv.1 = q' * (u * uv.1) := by rw [mul_comm u q', mul_assoc]
            have h2 : u * q' * uv.2 = q' * (u * uv.2) := by rw [mul_comm u q', mul_assoc]
            have heqL : (Finsupp.single (⟨⟨a'.val, by omega⟩, (u * q' * uv.1,
                  (by omega : p'.val = a'.val + p'.val - a'.val) ▸ frontNonDeg p' x)⟩ :
                  CyclicTensorB (NormBar k G) ℓ (a'.val + p'.val)) (1 : k) :
                  P.X (a'.val + p'.val)) =
                Finsupp.single (⟨⟨a'.val, by omega⟩, (q' * (u * uv.1),
                  (by omega : p'.val = a'.val + p'.val - a'.val) ▸ frontNonDeg p' x)⟩ :
                  CyclicTensorB (NormBar k G) ℓ (a'.val + p'.val)) (1 : k) := by rw [h1]
            have heqR : (Finsupp.single (⟨⟨i' - a'.val, by omega⟩, (u * q' * uv.2,
                  (by omega : (n + 1 - i.val) - p'.val = n - (a'.val + p'.val) - (i' - a'.val)) ▸
                    backNonDeg p' x)⟩ :
                  CyclicTensorB (NormBar k G) ℓ (n - (a'.val + p'.val))) (1 : k) :
                  P.X (n - (a'.val + p'.val))) =
                Finsupp.single (⟨⟨i' - a'.val, by omega⟩, (q' * (u * uv.2),
                  (by omega : (n + 1 - i.val) - p'.val = n - (a'.val + p'.val) - (i' - a'.val)) ▸
                    backNonDeg p' x)⟩ :
                  CyclicTensorB (NormBar k G) ℓ (n - (a'.val + p'.val))) (1 : k) := by rw [h2]
            exact (congrArg (ιTensorObj P P (a'.val + p'.val) (n - (a'.val + p'.val)) n _).hom
              (congrArg₂ (· ⊗ₜ[k] ·) heqL heqR)).trans
              (hcell_eq a'.val (i' - a'.val) p'.val (n + 1 - i.val - p'.val) (by omega) (by omega)
                (u * uv.1) (u * uv.2) (frontNonDeg p' x) (backNonDeg p' x))
          exact hstep_a (i.val - 1) hsub_i.symm (n - (i.val - 1)) (by omega) a p
            (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ p.isLt)
            (by have := a.isLt; have := p.isLt; omega)
        have he_iff : Even (i.val - 1) ↔ Even i' := by rw [hsub_i]
        by_cases he : Even i'
        · rw [ite_eq_left (he_iff.mpr he), map_sub, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single, one_smul, one_smul, hdiag_q (cyclicGrpGen ℓ),
            show q' = 1 * q' from (one_mul q').symm, hdiag_q 1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← smul_sub]; congr 1
          simp only [he, ↓reduceIte]
          induction (cyclicDiagPairs ℓ a.val (i' - a.val)) with
          | nil => simp
          | cons uv l ih => simp only [List.map_cons, List.sum_cons, one_mul, ← ih]; abel
        · rw [ite_eq_right (mt he_iff.mp he), map_sum]
          simp_rw [Finsupp.linearCombination_single, one_smul, hdiag_q]
          simp only [he, ↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.smul_sum]; congr 1
          induction (cyclicDiagPairs ℓ a.val (i' - a.val)) with
          | nil => simp
          | cons uv l ih =>
            simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      rw [hRHS_H]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      -- Split LHS `a : Fin (i' + 2)` into `∂_L` (dropping `a = 0`) and `∂_R` (dropping `a = i' +
      -- 1`)
      trans (∑ a : Fin (i' + 1), ((-1 : ℤ) ^ ((i' - a.val) * p.val)) •
            (((cyclicDiagPairs ℓ (a.val + 1) (i' - a.val)).map fun uv ↦
              if Even a.val then
                cell a.val (i' - a.val) p.val (n + 1 - i.val - p.val) (by
                  have := a.isLt; have := i.isLt; have := p.isLt; omega)
                  (cyclicGrpGen ℓ * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x) -
                cell a.val (i' - a.val) p.val (n + 1 - i.val - p.val) (by
                  have := a.isLt; have := i.isLt; have := p.isLt; omega)
                  uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
              else
                ∑ j ∈ Finset.range ℓ,
                  cell a.val (i' - a.val) p.val (n + 1 - i.val - p.val) (by
                    have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    (cyclicGrpGen ℓ ^ j * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x)).sum +
            ((-1 : ℤ) ^ a.val) • ((cyclicDiagPairs ℓ a.val ((i' - a.val) + 1)).map fun uv ↦
              if Even (i' - a.val) then
                cell a.val (i' - a.val) p.val (n + 1 - i.val - p.val) (by
                  have := a.isLt; have := i.isLt; have := p.isLt; omega)
                  uv.1 (cyclicGrpGen ℓ * uv.2) (frontNonDeg p x) (backNonDeg p x) -
                cell a.val (i' - a.val) p.val (n + 1 - i.val - p.val) (by
                  have := a.isLt; have := i.isLt; have := p.isLt; omega)
                  uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
              else
                ∑ j ∈ Finset.range ℓ,
                  cell a.val (i' - a.val) p.val (n + 1 - i.val - p.val) (by
                    have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    uv.1 (cyclicGrpGen ℓ ^ j * uv.2) (frontNonDeg p x) (backNonDeg p x)).sum))
      · have hlist_add : ∀ (l : List (CyclicGrp ℓ × CyclicGrp ℓ)) (f g : CyclicGrp ℓ × CyclicGrp ℓ →
          T.X n),
            (l.map fun uv ↦ f uv + g uv).sum = (l.map f).sum + (l.map g).sum := fun l f g ↦ by
          induction l with
          | nil => simp
          | cons uv l ih => simp only [List.map_cons, List.sum_cons, ih]; abel
        have hlist_zsmul : ∀ (l : List (CyclicGrp ℓ × CyclicGrp ℓ)) (f : CyclicGrp ℓ × CyclicGrp ℓ →
          T.X n) (s : ℤ),
            (l.map fun uv ↦ s • f uv).sum = s • (l.map f).sum := fun l f s ↦ by
          induction l with
          | nil => simp
          | cons uv l ih => simp only [List.map_cons, List.sum_cons, ih, smul_add]
        simp_rw [hlist_add, smul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, List.map_const',
            List.sum_replicate, smul_zero, zero_add]
          refine Finset.sum_nbij'
            (fun a : Fin i.val ↦ (⟨a.val, by have := a.isLt; omega⟩ : Fin (i' + 1)))
            (fun a : Fin (i' + 1) ↦ (⟨a.val, by have := a.isLt; omega⟩ : Fin i.val))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun a _ ↦ ?_
          have hsub : i.val - (a.val + 1) = i' - a.val := by omega
          simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.succ_pos, ↓reduceDIte, hsub]
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, Nat.sub_self, Nat.not_lt_zero, ↓reduceDIte, List.map_const',
            List.sum_replicate, smul_zero, add_zero]
          refine Finset.sum_nbij'
            (fun a : Fin i.val ↦ (⟨a.val, by have := a.isLt; omega⟩ : Fin (i' + 1)))
            (fun a : Fin (i' + 1) ↦ (⟨a.val, by have := a.isLt; omega⟩ : Fin i.val))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun a _ ↦ ?_
          have hr_eq : i.val - a.val = (i' - a.val) + 1 := by have := a.isLt; omega
          have hsign : ((-1 : ℤ) ^ (((i' - a.val) + 1) * p.val)) * ((-1 : ℤ) ^ (a.val + p.val)) =
              ((-1 : ℤ) ^ ((i' - a.val) * p.val)) * ((-1 : ℤ) ^ a.val) := by
            rw [← pow_add, ← pow_add, add_mul, one_mul,
              show (i' - a.val) * p.val + p.val + (a.val + p.val) =
                (i' - a.val) * p.val + a.val + 2 * p.val by ring,
              pow_add, pow_mul]; simp
          simp only [Fin.val_castSucc, hr_eq, Nat.succ_pos, Nat.add_sub_cancel, ↓reduceDIte]
          rw [hlist_zsmul, ← mul_zsmul, hsign, mul_zsmul]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        have har : a.val + (i' - a.val) = i' := by have := a.isLt; omega
        have hcb := cyclicDiag_bdry ℓ a.val (i' - a.val)
          (fun u v ↦ cell a.val (i' - a.val) p.val (n + 1 - i.val - p.val)
            (by have := a.isLt; have := i.isLt; have := p.isLt; omega)
            u v (frontNonDeg p x) (backNonDeg p x))
        rw [har] at hcb
        exact hcb
private lemma diagProdDiagTerm_comm_vert_rhs (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 1 + 1)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val))
    (q₀ : ℕ) (hq₀ : n + 1 - i.val = q₀ + 1) :
    let cell := diagProdCell k G ℓ n q'
    ((-1 : ℤ) ^ i.val) •
      (((NormBar k G).diff (n + 1 - i.val - 1)
          ((by omega : n + 1 - i.val = n + 1 - i.val - 1 + 1) ▸ x)).sum fun y c ↦
        (Finsupp.linearCombination k (diagProdDiagTerm k G ℓ n))
          (Finsupp.single (⟨⟨i.val, by omega⟩, (q', (by omega : n + 1 - i.val - 1 =
            n - i.val) ▸ y)⟩ :
            CyclicTensorB (NormBar k G) ℓ n) c)) =
      ∑ a : Fin (i.val + 1), ((-1 : ℤ) ^ i.val) •
        ((NormBar k G).diff q₀ (hq₀ ▸ x)).sum fun y c ↦ c • ∑ p : Fin (q₀ + 1),
          ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) •
            ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
              cell a.val (i.val - a.val) p.val (q₀ - p.val) (by
                have := a.isLt; have := p.isLt; omega)
                uv.1 uv.2 (frontNonDeg p y) (backNonDeg p y)).sum := by
  intro cell
  let P := (diagProdResolution k G ℓ).complex
  have hcell_eq := diagProdCell_eq k G ℓ n q'
  rw [← Finset.smul_sum]; congr 1
  have hstep : ∀ (m : ℕ) (hm1 : n + 1 - i.val = m + 1) (hm2 : m = n - i.val) (hm3 : q₀ = m)
      (u : NonDegTuple G m →₀ k),
      (u.sum fun y c ↦ (Finsupp.linearCombination k (diagProdDiagTerm k G ℓ n))
        (Finsupp.single (⟨⟨i.val, by omega⟩, (q', hm2 ▸ y)⟩ :
          CyclicTensorB (NormBar k G) ℓ n) c)) =
      ∑ a : Fin (i.val + 1), (hm3.symm ▸ u : NonDegTuple G q₀ →₀ k).sum fun y c ↦ c •
        ∑ p : Fin (q₀ + 1), ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) •
          ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
            cell a.val (i.val - a.val) p.val (q₀ - p.val) (by
              have := a.isLt; have := p.isLt; omega)
              uv.1 uv.2 (frontNonDeg p y) (backNonDeg p y)).sum := by
    rintro _ _ hm2 rfl u
    dsimp only
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
        hu₁, hu₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])]
    | single y c =>
      rw [Finsupp.sum_single_index (by simp), Finsupp.linearCombination_single]
      unfold diagProdDiagTerm; dsimp only
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_rhs => rw [Finsupp.sum_single_index (by simp)]
      congr 1
      refine Finset.sum_nbij'
        (fun p : Fin (n - i.val + 1) ↦ (⟨p.val, by have := p.isLt; omega⟩ : Fin (q₀ + 1)))
        (fun p : Fin (q₀ + 1) ↦ (⟨p.val, by have := p.isLt; omega⟩ : Fin (n - i.val + 1)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun p _ ↦ ?_
      congr 1; congr 1
      refine List.map_congr_left fun uv _ ↦ ?_
      have hstep_c : ∀ (q₁ : ℕ) (hq₁ : q₀ = q₁) (p' : Fin (q₀ + 1)),
          (ιTensorObj P P (a.val + p'.val) (n - (a.val + p'.val)) n (by
            have := a.isLt; have := p'.isLt; omega)).hom
            (Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1,
                (by omega : p'.val = a.val + p'.val - a.val) ▸ frontNonDeg ⟨p'.val, by
                  have := p'.isLt; omega⟩ (hq₁ ▸ y))⟩ :
                CyclicTensorB (NormBar k G) ℓ (a.val + p'.val)) (1 : k) ⊗ₜ[k]
             Finsupp.single (⟨⟨i.val - a.val, by have := a.isLt; have := p'.isLt; omega⟩,
               (q' * uv.2,
                (by have := a.isLt; have := p'.isLt; omega :
                  q₁ - p'.val = n - (a.val + p'.val) - (i.val - a.val)) ▸ backNonDeg ⟨p'.val,
                    by have := p'.isLt; omega⟩ (hq₁ ▸ y))⟩ :
                CyclicTensorB (NormBar k G) ℓ (n - (a.val + p'.val))) (1 : k)) =
          cell a.val (i.val - a.val) p'.val (q₀ - p'.val) (by
            have := a.isLt; have := p'.isLt; omega)
            uv.1 uv.2 (frontNonDeg p' y) (backNonDeg p' y) := by
        rintro _ rfl p'; exact hcell_eq a.val (i.val - a.val) p'.val
          (q₀ - p'.val) (by have := a.isLt; have := p'.isLt; omega)
          (by have := a.isLt; have := p'.isLt; omega) uv.1 uv.2 _ _
      exact hstep_c (n - i.val) hm2 ⟨p.val, by have := p.isLt; omega⟩
  have hdiff_c : ∀ (m₁ m₂ : ℕ) (h1 : n + 1 - i.val = m₁ + 1) (h2 : n + 1 - i.val = m₂ + 1)
      (h12 : m₁ = m₂),
      (h12 ▸ ((NormBar k G).diff m₁ (h1 ▸ x)) : NonDegTuple G m₂ →₀ k) =
        (NormBar k G).diff m₂ (h2 ▸ x) := by rintro _ _ _ _ rfl; rfl
  rw [← hdiff_c (n + 1 - i.val - 1) q₀ (by omega) hq₀ (by omega)]
  exact hstep (n + 1 - i.val - 1) (by omega) (by omega) (by omega) _
private lemma diagProdDiagTerm_comm_vert (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 1 + 1)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val)) :
    let cell := diagProdCell k G ℓ n q'
    (∑ a : Fin (i.val + 1), ∑ p : Fin (n + 1 - i.val + 1),
      ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) •
        ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
          (if hp : 0 < p.val then
            ((-1 : ℤ) ^ a.val) •
              ((NormBar k G).diff (p.val - 1)
                ((Nat.sub_add_cancel hp).symm ▸ frontNonDeg p x)).sum
                fun y c ↦ c • cell a.val (i.val - a.val) (p.val - 1) (n + 1 - i.val - p.val)
                  (by have := a.isLt; have := i.isLt; have := p.isLt; omega)
                  uv.1 uv.2 y (backNonDeg p x)
          else 0) +
          (if hq : 0 < n + 1 - i.val - p.val then
            ((-1 : ℤ) ^ (a.val + p.val + (i.val - a.val))) •
              ((NormBar k G).diff (n + 1 - i.val - p.val - 1)
                ((Nat.sub_add_cancel hq).symm ▸ backNonDeg p x)).sum
                fun z c ↦ c • cell a.val (i.val - a.val) p.val (n + 1 - i.val - p.val - 1)
                  (by have := a.isLt; have := i.isLt; have := p.isLt; omega)
                  uv.1 uv.2 (frontNonDeg p x) z
          else 0)).sum) =
    (Finsupp.linearCombination k (diagProdDiagTerm k G ℓ n))
      (cyclicTensorVert (NormBar k G) ℓ n ⟨i, (q', x)⟩) := by
    intro cell
    let P := (diagProdResolution k G ℓ).complex
    let T := HomologicalComplex.tensorObj P P
    rcases Nat.eq_zero_or_pos (n + 1 - i.val) with hq0 | hqpos
    · simp_rw [cyclicTensorVert_eq]; rw [dite_eq_right (by omega), map_zero]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      have hp0 : p.val = 0 := by have := p.isLt; omega
      simp [hp0, hq0]
    · obtain ⟨q₀, hq₀⟩ : ∃ q₀, n + 1 - i.val = q₀ + 1 := ⟨n + 1 - i.val - 1, by omega⟩
      simp_rw [cyclicTensorVert_eq]; rw [dite_eq_left hqpos, map_zsmul, map_finsuppSum]
      rw [diagProdDiagTerm_comm_vert_rhs k G ℓ n i q' x q₀ hq₀]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      -- Apply `normBarAW_comm` with `B p q y z := (-1)^((i - a) * p) • ∑_{uv ∈ Δ} cell a (i - a) p
      -- q uv.1 uv.2 y z`
      have haw := normBarAW_comm (k := k) q₀ (hq₀ ▸ x)
        (fun p q hpq y z ↦ ((-1 : ℤ) ^ ((i.val - a.val) * p)) •
          ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
            cell a.val (i.val - a.val) p q (by have := a.isLt; omega) uv.1 uv.2 y z).sum)
      rw [haw, Finset.smul_sum]
      refine Finset.sum_nbij'
        (fun p : Fin (n + 1 - i.val + 1) ↦ (⟨p.val, by have := p.isLt; omega⟩ : Fin (q₀ + 2)))
        (fun p : Fin (q₀ + 2) ↦ (⟨p.val, by have := p.isLt; omega⟩ : Fin (n + 1 - i.val + 1)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun p _ ↦ ?_
      have hlist_add : ∀ (l : List (CyclicGrp ℓ × CyclicGrp ℓ)) (f g : CyclicGrp ℓ × CyclicGrp ℓ →
        T.X n),
          (l.map fun uv ↦ f uv + g uv).sum = (l.map f).sum + (l.map g).sum := fun l f g ↦ by
        induction l with
        | nil => simp
        | cons uv l ih => simp only [List.map_cons, List.sum_cons, ih]; abel
      have hlist_smul : ∀ (l : List (CyclicGrp ℓ × CyclicGrp ℓ)) (f : CyclicGrp ℓ × CyclicGrp ℓ →
        T.X n) (c : k),
          (l.map fun uv ↦ c • f uv).sum = c • (l.map f).sum := fun l f c ↦ by
        induction l with
        | nil => simp
        | cons uv l ih => simp only [List.map_cons, List.sum_cons, ih, smul_add]
      have hlist_zsmul : ∀ (l : List (CyclicGrp ℓ × CyclicGrp ℓ)) (f : CyclicGrp ℓ × CyclicGrp ℓ →
        T.X n) (s : ℤ),
          (l.map fun uv ↦ s • f uv).sum = s • (l.map f).sum := fun l f s ↦ by
        induction l with
        | nil => simp
        | cons uv l ih => simp only [List.map_cons, List.sum_cons, ih, smul_add]
      rw [hlist_add, smul_add, smul_add]
      congr 1
      · by_cases hp : 0 < p.val
        · simp only [hp, ↓reduceDIte]
          have hsign : ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) * ((-1 : ℤ) ^ a.val) =
              ((-1 : ℤ) ^ i.val) * ((-1 : ℤ) ^ ((i.val - a.val) * (p.val - 1))) := by
            rw [← pow_add, ← pow_add,
              show (i.val - a.val) * p.val + a.val =
                i.val + (i.val - a.val) * (p.val - 1) by
                  have _h1 : p.val = (p.val - 1) + 1 := by omega
                  have h2 : a.val ≤ i.val := by have := a.isLt; omega
                  zify [h2, hp]; ring]
          have hf_eq : frontNonDeg (⟨p.val, by have := p.isLt; omega⟩ : Fin (q₀ + 2)) (hq₀ ▸ x) =
              frontNonDeg p x := by
            have hstep : ∀ (q' : ℕ) (hq' : n + 1 - i.val = q') (p' : Fin (n + 1 - i.val + 1)),
                frontNonDeg (⟨p'.val, by have := p'.isLt; omega⟩ : Fin (q' + 1)) (hq' ▸ x) =
                  frontNonDeg p' x := by rintro _ rfl _; rfl
            exact hstep (q₀ + 1) hq₀ p
          have hb_eq : ∀ (q' : ℕ) (hq' : n + 1 - i.val = q') (p' : Fin (n + 1 - i.val + 1))
              (hsub : q' - p'.val = n + 1 - i.val - p'.val),
              (hsub ▸ backNonDeg (⟨p'.val, by have := p'.isLt; omega⟩ : Fin (q' + 1)) (hq' ▸ x)) =
                backNonDeg p' x := by rintro _ rfl _ _; rfl
          rw [hf_eq]
          have hpull : ∀ (u : NonDegTuple G (p.val - 1) →₀ k),
              ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) •
                ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
                  ((-1 : ℤ) ^ a.val) • u.sum fun y c ↦ c • cell a.val (i.val - a.val) (p.val - 1)
                    (n + 1 - i.val - p.val) (by
                      have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    uv.1 uv.2 y (backNonDeg p x)).sum =
              ((-1 : ℤ) ^ i.val) • u.sum fun y c ↦ c • ((-1 : ℤ) ^ ((i.val - a.val) *
                (p.val - 1))) •
                ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
                  cell a.val (i.val - a.val) (p.val - 1) (q₀ + 1 - p.val)
                    (by have := a.isLt; have := p.isLt; omega) uv.1 uv.2 y
                    (backNonDeg ⟨p.val, by have := p.isLt; omega⟩ (hq₀ ▸ x))).sum := fun u ↦ by
            induction u using Finsupp.induction_linear with
            | zero => simp
            | add u₁ u₂ hu₁ hu₂ =>
              simp_rw [finsupp_sum_smul_add, smul_add]
              rw [hlist_add, smul_add, hu₁, hu₂, ← smul_add]
            | single y c =>
              simp_rw [finsupp_sum_smul_single, hlist_zsmul, hlist_smul]
              rw [smul_comm c, ← mul_zsmul, hsign, mul_zsmul]
              congr 4
              refine List.map_congr_left fun uv _ ↦ ?_
              have hq1 : q₀ + 1 - p.val = n + 1 - i.val - p.val := by omega
              have hcell_b : ∀ (k₁ k₂ : ℕ) (hk12 : k₁ = k₂)
                  (h1 : a.val + (p.val - 1) + (i.val - a.val + k₁) = n)
                  (h2 : a.val + (p.val - 1) + (i.val - a.val + k₂) = n)
                  (z : NonDegTuple G k₁),
                  cell a.val (i.val - a.val) (p.val - 1) k₂ h2 uv.1 uv.2 y (hk12 ▸ z) =
                    cell a.val (i.val - a.val) (p.val - 1) k₁ h1 uv.1 uv.2 y z := by
                rintro _ _ rfl _ _ _; rfl
              rw [← hb_eq (q₀ + 1) hq₀ p hq1, hcell_b]
          exact hpull _
        · simp only [hp, ↓reduceDIte, List.map_const', List.sum_replicate, smul_zero]
      · have hq_iff : 0 < n + 1 - i.val - p.val ↔ 0 < q₀ + 1 - p.val := by omega
        by_cases hq : 0 < n + 1 - i.val - p.val
        · simp only [hq, hq_iff.mp hq, ↓reduceDIte]
          have hsign : ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) *
                ((-1 : ℤ) ^ (a.val + p.val + (i.val - a.val))) =
              ((-1 : ℤ) ^ i.val) * (((-1 : ℤ) ^ p.val) * ((-1 : ℤ) ^ ((i.val - a.val) * p.val))) :=
                by
            rw [← pow_add, ← pow_add, ← pow_add]
            have ha_le : a.val ≤ i.val := by have := a.isLt; omega
            congr 1; zify [ha_le]; ring
          have hpull : ∀ (q' : ℕ) (hq' : q' = n + 1 - i.val - p.val)
              (hpos' : 0 < q') (z0 : NonDegTuple G q'),
              ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) •
                ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
                  ((-1 : ℤ) ^ (a.val + p.val + (i.val - a.val))) •
                    ((NormBar k G).diff (q' - 1) ((Nat.sub_add_cancel hpos').symm ▸ z0)).sum
                      fun z c ↦ c • cell a.val (i.val - a.val) p.val (q' - 1)
                        (by have := a.isLt; have := i.isLt; have := p.isLt; omega)
                        uv.1 uv.2 (frontNonDeg p x) z).sum =
              ((-1 : ℤ) ^ i.val) • ((-1 : ℤ) ^ p.val) •
                ((NormBar k G).diff (q' - 1) ((Nat.sub_add_cancel hpos').symm ▸ z0)).sum
                  fun z c ↦ c • ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) •
                    ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
                      cell a.val (i.val - a.val) p.val (q' - 1)
                        (by have := a.isLt; have := i.isLt; have := p.isLt; omega)
                        uv.1 uv.2 (frontNonDeg p x) z).sum := fun q' hq' hpos' z0 ↦ by
            generalize (NormBar k G).diff (q' - 1) ((Nat.sub_add_cancel hpos').symm ▸ z0) = u
            induction u using Finsupp.induction_linear with
            | zero => simp
            | add u₁ u₂ hu₁ hu₂ =>
              simp_rw [finsupp_sum_smul_add, smul_add]
              rw [hlist_add, smul_add, hu₁, hu₂, ← smul_add, ← smul_add]
            | single z c =>
              simp_rw [finsupp_sum_smul_single, hlist_zsmul, hlist_smul]
              rw [smul_comm c, ← mul_zsmul, hsign, mul_zsmul, mul_zsmul]
          have hq_eq : q₀ + 1 - p.val = n + 1 - i.val - p.val := by omega
          have hstep_b : ∀ (q₁ : ℕ) (hq₁ : n + 1 - i.val = q₁) (x' : NonDegTuple G q₁),
              hq₁ ▸ x = x' →
              ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) •
                ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
                  ((-1 : ℤ) ^ (a.val + p.val + (i.val - a.val))) •
                    ((NormBar k G).diff (n + 1 - i.val - p.val - 1)
                      ((Nat.sub_add_cancel hq).symm ▸ backNonDeg p x)).sum
                      fun z c ↦ c • cell a.val (i.val - a.val) p.val (n + 1 - i.val - p.val - 1)
                        (by have := a.isLt; have := i.isLt; have := p.isLt; omega)
                        uv.1 uv.2 (frontNonDeg p x) z).sum =
              ((-1 : ℤ) ^ i.val) • ((-1 : ℤ) ^ p.val) •
                ((NormBar k G).diff (q₁ - p.val - 1)
                  ((Nat.sub_add_cancel (by omega : 0 < q₁ - p.val)).symm ▸
                    backNonDeg (⟨p.val, by have := p.isLt; omega⟩ : Fin (q₁ + 1)) x')).sum
                  fun z c ↦ c • ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) •
                    ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
                      cell a.val (i.val - a.val) p.val (q₁ - p.val - 1)
                        (by have := a.isLt; have := i.isLt; have := p.isLt; omega)
                        uv.1 uv.2 (frontNonDeg (⟨p.val, by have := p.isLt; omega⟩ :
                          Fin (q₁ + 1)) x') z).sum := by
            rintro _ rfl _ rfl
            exact hpull (n + 1 - i.val - p.val) rfl hq (backNonDeg p x)
          exact hstep_b (q₀ + 1) hq₀ (hq₀ ▸ x) rfl
        · simp only [hq, mt hq_iff.mpr hq, ↓reduceDIte, List.map_const', List.sum_replicate,
            smul_zero]
private lemma diagProdDiagTerm_comm (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (b : CyclicTensorB (NormBar k G) ℓ (n + 1)) :
    ((HomologicalComplex.tensorObj (diagProdResolution k G ℓ).complex
        (diagProdResolution k G ℓ).complex).d (n + 1) n).hom
      (diagProdDiagTerm k G ℓ (n + 1) b) =
    (Finsupp.linearCombination k (diagProdDiagTerm k G ℓ n))
      ((CyclicTensorBasis (NormBar k G) ℓ).diff n b) := by
  let P := (diagProdResolution k G ℓ).complex
  let T := HomologicalComplex.tensorObj P P
  rcases b with ⟨i, q', x⟩
  let cell := diagProdCell k G ℓ n q'
  have hd_term := diagProdDiagTerm_d_single k G ℓ n i q' x
  unfold diagProdDiagTerm
  dsimp only
  rw [map_sum]
  trans
      (∑ p : Fin (n + 1 - i.val + 1), ∑ a : Fin (i.val + 1),
        ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) •
          ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
            (if ha : 0 < a.val then
              if Even (a.val - 1) then
                cell (a.val - 1) (i.val - a.val) p.val (n + 1 - i.val - p.val) (by
                  have := a.isLt; have := i.isLt; have := p.isLt; omega)
                  (cyclicGrpGen ℓ * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x) -
                cell (a.val - 1) (i.val - a.val) p.val (n + 1 - i.val - p.val) (by
                  have := a.isLt; have := i.isLt; have := p.isLt; omega)
                  uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
              else
                ∑ j ∈ Finset.range ℓ,
                  cell (a.val - 1) (i.val - a.val) p.val (n + 1 - i.val - p.val) (by
                    have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    (cyclicGrpGen ℓ ^ j * uv.1) uv.2 (frontNonDeg p x) (backNonDeg p x)
            else 0) +
            (if hr : 0 < i.val - a.val then
              ((-1 : ℤ) ^ (a.val + p.val)) •
                if Even (i.val - a.val - 1) then
                  cell a.val (i.val - a.val - 1) p.val (n + 1 - i.val - p.val) (by
                    have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    uv.1 (cyclicGrpGen ℓ * uv.2) (frontNonDeg p x) (backNonDeg p x) -
                  cell a.val (i.val - a.val - 1) p.val (n + 1 - i.val - p.val) (by
                    have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    uv.1 uv.2 (frontNonDeg p x) (backNonDeg p x)
                else
                  ∑ j ∈ Finset.range ℓ,
                    cell a.val (i.val - a.val - 1) p.val (n + 1 - i.val - p.val) (by
                      have := a.isLt; have := i.isLt; have := p.isLt; omega)
                      uv.1 (cyclicGrpGen ℓ ^ j * uv.2) (frontNonDeg p x) (backNonDeg p x)
            else 0)).sum) +
      (∑ a : Fin (i.val + 1), ∑ p : Fin (n + 1 - i.val + 1),
        ((-1 : ℤ) ^ ((i.val - a.val) * p.val)) •
          ((cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦
            (if hp : 0 < p.val then
              ((-1 : ℤ) ^ a.val) •
                ((NormBar k G).diff (p.val - 1)
                  ((Nat.sub_add_cancel hp).symm ▸ frontNonDeg p x)).sum
                  fun y c ↦ c • cell a.val (i.val - a.val) (p.val - 1) (n + 1 - i.val - p.val)
                    (by have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    uv.1 uv.2 y (backNonDeg p x)
            else 0) +
            (if hq : 0 < n + 1 - i.val - p.val then
              ((-1 : ℤ) ^ (a.val + p.val + (i.val - a.val))) •
                ((NormBar k G).diff (n + 1 - i.val - p.val - 1)
                  ((Nat.sub_add_cancel hq).symm ▸ backNonDeg p x)).sum
                  fun z c ↦ c • cell a.val (i.val - a.val) p.val (n + 1 - i.val - p.val - 1)
                    (by have := a.isLt; have := i.isLt; have := p.isLt; omega)
                    uv.1 uv.2 (frontNonDeg p x) z
            else 0)).sum)
  · rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_zsmul, map_list_sum, List.map_map, ← smul_add]
    congr 1
    have hsplit : ∀ (l : List (CyclicGrp ℓ × CyclicGrp ℓ)) (f g : CyclicGrp ℓ × CyclicGrp ℓ →
      T.X n),
        (l.map fun uv ↦ f uv + g uv).sum = (l.map f).sum + (l.map g).sum := fun l f g ↦ by
      induction l with
      | nil => simp
      | cons uv l ih => simp only [List.map_cons, List.sum_cons, ih]; abel
    rw [← hsplit]
    refine congrArg List.sum (List.map_congr_left fun uv _ ↦ ?_)
    dsimp only [Function.comp_apply]
    refine (hd_term a p uv).trans ?_; dsimp only; abel
  change _ = (Finsupp.linearCombination k (diagProdDiagTerm k G ℓ n))
    (cyclicTensorHoriz (NormBar k G) ℓ n ⟨i, (q', x)⟩ +
      cyclicTensorVert (NormBar k G) ℓ n ⟨i, (q', x)⟩)
  rw [map_add]
  exact congrArg₂ (· + ·) (diagProdDiagTerm_comm_horiz k G ℓ n i q' x)
    (diagProdDiagTerm_comm_vert k G ℓ n i q' x)
/-- **Equivariant Diagonal on `P_D`**: augmentation-preserving chain map `P_D ⟶ P_D ⊗ P_D`. -/
@[expose] def diagProdDiagonal (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    (diagProdResolution k G ℓ).complex ⟶
      HomologicalComplex.tensorObj (diagProdResolution k G ℓ).complex
        (diagProdResolution k G ℓ).complex where
  f n := Rep.ofHom
    ⟨Finsupp.linearCombination k (diagProdDiagTerm k G ℓ n),
      fun g ↦ Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring <| by
        change (Finsupp.linearCombination k (diagProdDiagTerm k G ℓ n))
            (diagProdRep k G ℓ n g (Finsupp.single b 1)) =
          ((HomologicalComplex.tensorObj (diagProdResolution k G ℓ).complex
            (diagProdResolution k G ℓ).complex).X n).ρ g
            ((Finsupp.linearCombination k (diagProdDiagTerm k G ℓ n)) (Finsupp.single b 1))
        rw [diagProdRep_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul]
        exact diagProdDiagTerm_equivariant k G ℓ n g b⟩
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    change ((HomologicalComplex.tensorObj (diagProdResolution k G ℓ).complex
        (diagProdResolution k G ℓ).complex).d (j + 1) j).hom
        ((Finsupp.linearCombination k (diagProdDiagTerm k G ℓ (j + 1))) (Finsupp.single b 1)) =
      (Finsupp.linearCombination k (diagProdDiagTerm k G ℓ j))
        (((diagProdResolution k G ℓ).complex.d (j + 1) j).hom (Finsupp.single b 1))
    rw [Finsupp.linearCombination_single, one_smul]
    have hd : ((diagProdResolution k G ℓ).complex.d (j + 1) j).hom (Finsupp.single b 1) =
        (CyclicTensorBasis (NormBar k G) ℓ).diff j b := by
      rw [diagProdResolution_d]
      change (CyclicTensorBasis (NormBar k G) ℓ).diffLin j (Finsupp.single b 1) = _
      rw [BasisComplex.diffLin_single, one_smul]
    rw [hd]
    exact diagProdDiagTerm_comm k G ℓ j b
/-- `diagProdDiagonal` preserves the augmentation `P_D → k`. -/
theorem diagProdDiagonal_aug (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    (diagProdDiagonal k G ℓ).f 0 ≫ HomologicalComplex.mapBifunctorDesc (fun p q h ↦
        have hp : p = 0 := by have hpq : p + q = 0 := h; omega
        have hq : q = 0 := by have hpq : p + q = 0 := h; omega
        (((diagProdResolution k G ℓ).complex.XIsoOfEq hp).hom ⊗ₘ
          ((diagProdResolution k G ℓ).complex.XIsoOfEq hq).hom) ≫
          (((diagProdResolution k G ℓ).π.f 0 : _ ⟶ Rep.trivial k (G × CyclicGrp ℓ) k) ⊗ₘ
            ((diagProdResolution k G ℓ).π.f 0 : _ ⟶ Rep.trivial k (G × CyclicGrp ℓ) k)) ≫
          trivialPairing k (G × CyclicGrp ℓ)) =
      ((diagProdResolution k G ℓ).π.f 0 : _ ⟶ Rep.trivial k (G × CyclicGrp ℓ) k) := by
  let P := (diagProdResolution k G ℓ).complex
  let π0 : P.X 0 ⟶ Rep.trivial k (G × CyclicGrp ℓ) k := (diagProdResolution k G ℓ).π.f 0
  let desc : (HomologicalComplex.tensorObj P P).X 0 ⟶ Rep.trivial k (G × CyclicGrp ℓ) k :=
    HomologicalComplex.mapBifunctorDesc fun p q h ↦
      have hp : p = 0 := by have hpq : p + q = 0 := h; omega
      have hq : q = 0 := by have hpq : p + q = 0 := h; omega
      ((P.XIsoOfEq hp).hom ⊗ₘ (P.XIsoOfEq hq).hom) ≫ (π0 ⊗ₘ π0) ≫
        trivialPairing k (G × CyclicGrp ℓ)
  have hcomp : ιTensorObj P P 0 0 0 rfl ≫ desc = (π0 ⊗ₘ π0) ≫ trivialPairing k (G × CyclicGrp ℓ) :=
    by
      dsimp only [desc]
      rw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
        tensorHom_id, id_whiskerRight]; exact Category.id_comp _
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  rcases b with ⟨a, q', x⟩
  have ha0 : a = 0 := Fin.ext (by have := a.isLt; omega); subst ha0
  let zL : P.X 0 := diagToP k G ℓ 0 (Finsupp.single (⟨0, (q' * 1, frontNonDeg 0 x)⟩ :
    CyclicTensorB (NormBar k G) ℓ 0) 1)
  let zR : P.X 0 := diagToP k G ℓ 0 (Finsupp.single (⟨0, (q' * 1, backNonDeg 0 x)⟩ :
    CyclicTensorB (NormBar k G) ℓ 0) 1)
  change desc.hom ((Finsupp.linearCombination k (diagProdDiagTerm k G ℓ 0))
      (Finsupp.single (⟨0, (q', x)⟩ : CyclicTensorB (NormBar k G) ℓ 0) 1)) =
    π0.hom (Finsupp.single ⟨0, (q', x)⟩ 1)
  rw [Finsupp.linearCombination_single, one_smul]
  unfold diagProdDiagTerm; dsimp only
  have hu1 : (Finset.univ : Finset (Fin ((0 : Fin 1).val + 1))) = {0} := by
    ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    have := a.isLt; simp only [Fin.val_zero, zero_add] at this; omega
  rw [map_sum, hu1, Finset.sum_singleton, map_sum, Finset.sum_singleton, map_zsmul, map_list_sum]
  have he0 : ((0 : Fin 1).val - (0 : Fin ((0 : Fin 1).val + 1)).val) *
      (0 : Fin (0 - (0 : Fin 1).val + 1)).val = 0 := rfl
  have hc0 : cyclicDiagPairs ℓ (0 : Fin ((0 : Fin 1).val + 1)).val
      ((0 : Fin 1).val - (0 : Fin ((0 : Fin 1).val + 1)).val) = [(1, 1)] :=
    cyclicDiagPairs_even_left ℓ 0 0 Even.zero
  rw [he0, pow_zero, one_zsmul, hc0, List.map_cons, List.map_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  have hdesc' := congrArg (fun φ ↦ φ.hom (zL ⊗ₜ[k] zR)) hcomp
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hdesc'
  refine hdesc'.trans ?_
  change (cyclicTensorContraction (normBarContraction k G) ℓ).augLin (Finsupp.single _ 1) *
    (cyclicTensorContraction (normBarContraction k G) ℓ).augLin (Finsupp.single _ 1) =
    (cyclicTensorContraction (normBarContraction k G) ℓ).augLin (Finsupp.single _ 1)
  rw [BasisContraction.augLin_single, BasisContraction.augLin_single,
    BasisContraction.augLin_single]
  simp
end DiagProdCup
end PaperLib.Algebra.KTheory.QuillenFiniteField
