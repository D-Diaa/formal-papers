/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathSimplexBar

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Equivariant Diagonal Chain Map for Cyclic Wreath Products

Assembles the Cartan–Eilenberg periodic diagonal `wDiagElem` and the simplex-to-bar evaluation
`evalBar ∘ cubeDiag` from `WreathSimplexBar` in unsheared coordinates via `unshearEquiv.symm` to
construct the explicit `k[C_p × H]`-equivariant chain map

`diagToWreath : (cyclicProdResolution k (cycGen p) (cycGen_mem_zpowers p) H).complex ⟶`
`  ((Rep.resFunctor (wreathDiagIncl H p)).mapHomologicalComplex _).obj`
`    (wreathResolution k H p).complex`

covering `𝟙 k` for every commutative ring `k`, group `H`, and positive integer `p`:

1. **Unsheared Pairing (`embedUnsheared`, `embedPair`)**:
   pairs a coefficient in `k[C_p × C_p]` with a `B_{d - u}(H)^{⊗ p}` chain inside
   `UnshearedIdx H p d →₀ k`, verifying equivariance under `wreathDiagIncl (c, h₀)` and exact
   commutation with `unshearedDiffH`, `unshearedDiffV`, and `wBoundaryOp`.
2. **Diagonal Chain Map (`diagToWreath`)**:
   verifies exact chain-map commutativity `diagToWreathF_comm` and degree-`0` augmentation
   preservation `diagToWreath_f_zero_comp_π`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press, 1956, Chapter XII.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Ann. of Math. Studies **50**,
  Princeton Univ. Press, 1962, Chapter VII.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology Finset
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeChains
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResComplex
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathSimplexBar

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathDiagMap

/-! ### Section 1: Unsheared Pairing `embedUnsheared` and `embedPair` -/

section UnshearedPairing

variable (k : Type) [CommRing k] (H : Type) [Group H] (p : ℕ)

/-- Embeds `B_{d - u}(H)^{⊗ p}` into the `(u, c₁)` slice of `UnshearedIdx H p d →₀ k`. -/
@[expose] def embedUnsheared (d : ℕ) (u : Fin (d + 1)) (c₁ : Cyc p) :
    (free k (Fin p → H) (TensorBarIdx H p (d - u.val))).V →ₗ[k] (UnshearedIdx H p d →₀ k) :=
  Finsupp.lsum k fun y ↦
    (Finsupp.lsum k fun g : Fin p → H ↦
      LinearMap.toSpanSingleton k _ (Finsupp.single ⟨u, c₁, g, y⟩ 1)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

lemma embedUnsheared_single (d : ℕ) (u : Fin (d + 1)) (c₁ : Cyc p)
    (y : TensorBarIdx H p (d - u.val)) (g : Fin p → H) (r : k) :
    embedUnsheared k H p d u c₁ (Finsupp.single y (MonoidAlgebra.single g r)) =
      Finsupp.single ⟨u, c₁, g, y⟩ r := by
  simp [embedUnsheared, Finsupp.smul_single]

end UnshearedPairing

section DiagChainMap

variable (k : Type) [CommRing k] (H : Type) [Group H] (p : ℕ) [NeZero p]

/-- Action of `m ∈ k[Cyc p × Cyc p]` pairing `(u, c₁)` with `cycShiftBar c₂ v` inside
`UnshearedIdx H p d →₀ k` (`\label{def:sct-wdm-diagmap}`). -/
@[expose] def embedPair (d : ℕ) (u : Fin (d + 1)) (m : MonoidAlgebra k (Cyc p × Cyc p))
    (v : (free k (Fin p → H) (TensorBarIdx H p (d - u.val))).V) :
    UnshearedIdx H p d →₀ k :=
  ((Finsupp.lsum k fun cc : Cyc p × Cyc p ↦
    LinearMap.toSpanSingleton k _
      (embedUnsheared k H p d u cc.1 (cycShiftBar k H p (d - u.val) cc.2 v))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) m

lemma embedPair_single (d : ℕ) (u : Fin (d + 1)) (c₁ c₂ : Cyc p) (r : k)
    (v : (free k (Fin p → H) (TensorBarIdx H p (d - u.val))).V) :
    embedPair k H p d u (MonoidAlgebra.single (c₁, c₂) r) v =
      r • embedUnsheared k H p d u c₁ (cycShiftBar k H p (d - u.val) c₂ v) := by
  simp [embedPair]

private lemma embedPair_add_left (d : ℕ) (u : Fin (d + 1))
    (m₁ m₂ : MonoidAlgebra k (Cyc p × Cyc p))
    (v : (free k (Fin p → H) (TensorBarIdx H p (d - u.val))).V) :
    embedPair k H p d u (m₁ + m₂) v = embedPair k H p d u m₁ v + embedPair k H p d u m₂ v :=
  map_add _ m₁ m₂

private lemma embedPair_smul_left (d : ℕ) (u : Fin (d + 1)) (r : k)
    (m : MonoidAlgebra k (Cyc p × Cyc p))
    (v : (free k (Fin p → H) (TensorBarIdx H p (d - u.val))).V) :
    embedPair k H p d u (r • m) v = r • embedPair k H p d u m v :=
  map_smul _ r m

private lemma embedPair_add_right (d : ℕ) (u : Fin (d + 1))
    (m : MonoidAlgebra k (Cyc p × Cyc p))
    (v₁ v₂ : (free k (Fin p → H) (TensorBarIdx H p (d - u.val))).V) :
    embedPair k H p d u m (v₁ + v₂) = embedPair k H p d u m v₁ + embedPair k H p d u m v₂ := by
  induction m using MonoidAlgebra.induction_on with
  | of cc =>
    rw [MonoidAlgebra.of_apply, embedPair_single, embedPair_single, embedPair_single,
      map_add, map_add, one_smul, one_smul, one_smul]
  | add _ _ h₁ h₂ => simp only [embedPair_add_left, h₁, h₂]; abel
  | smul _ _ hm => simp only [embedPair_smul_left, hm, smul_add]

private lemma embedPair_zero_right (d : ℕ) (u : Fin (d + 1))
    (m : MonoidAlgebra k (Cyc p × Cyc p)) :
    embedPair k H p d u m 0 = 0 := by
  induction m using MonoidAlgebra.induction_on with
  | of cc => rw [MonoidAlgebra.of_apply, embedPair_single, map_zero, map_zero, smul_zero]
  | add _ _ h₁ h₂ => rw [embedPair_add_left, h₁, h₂, add_zero]
  | smul _ _ hm => rw [embedPair_smul_left, hm, smul_zero]

private lemma embedPair_smul_right (d : ℕ) (u : Fin (d + 1))
    (m : MonoidAlgebra k (Cyc p × Cyc p)) (r : k)
    (v : (free k (Fin p → H) (TensorBarIdx H p (d - u.val))).V) :
    embedPair k H p d u m (r • v) = r • embedPair k H p d u m v := by
  induction m using MonoidAlgebra.induction_on with
  | of cc =>
    rw [MonoidAlgebra.of_apply, embedPair_single, embedPair_single, map_smul, map_smul,
      one_smul, one_smul]
  | add _ _ h₁ h₂ => simp only [embedPair_add_left, h₁, h₂, smul_add]
  | smul _ _ hm => rw [embedPair_smul_left, embedPair_smul_left, hm, smul_comm]

private lemma embedPair_sum_right {ι : Type*} (d : ℕ) (u : Fin (d + 1))
    (m : MonoidAlgebra k (Cyc p × Cyc p)) (s : Finset ι)
    (f : ι → (free k (Fin p → H) (TensorBarIdx H p (d - u.val))).V) :
    embedPair k H p d u m (∑ i ∈ s, f i) = ∑ i ∈ s, embedPair k H p d u m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, embedPair_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, embedPair_add_right, ih, Finset.sum_insert ha]

/-- Unsheared image of `diagToWreathF d` on basis element `⟨n, h⟩ : ProdIdx H d`
(`\label{def:sct-wdm-diagmap}`). -/
@[expose] def diagToWreathUnsheared (d : ℕ) (n : Fin (d + 1)) (h : Fin (d - n.val) → H) :
    UnshearedIdx H p d →₀ k :=
  ∑ u : Fin (n.val + 1),
    embedPair k H p d ⟨u.val, by omega⟩ (wDiagElem k p u.val (n.val - u.val))
      (evalBar k H p (d - n.val) (d - u.val) h
        (cubeDiag (NeZero.pos p) (d - n.val) (n.val - u.val)))

@[simp] theorem diagToWreathUnsheared_eq (d : ℕ) (n : Fin (d + 1)) (h : Fin (d - n.val) → H) :
    diagToWreathUnsheared k H p d n h =
      ∑ u : Fin (n.val + 1),
        embedPair k H p d ⟨u.val, by omega⟩ (wDiagElem k p u.val (n.val - u.val))
          (evalBar k H p (d - n.val) (d - u.val) h
            (cubeDiag (NeZero.pos p) (d - n.val) (n.val - u.val))) := rfl

/-- Degree-`d` equivariant diagonal map `free k (C_p × H) (ProdIdx H d) ⟶ Res(wreathDiagIncl) (...)`
(`\label{def:sct-wdm-diagmap}`). -/
@[expose] def diagToWreathF (d : ℕ) :
    free k (Cyc p × H) (ProdIdx H d) ⟶
      (Rep.resFunctor (wreathDiagIncl H p)).obj (free k (WreathCyc H p) (WreathIdx H p d)) :=
  freeLift k (Cyc p × H) _ fun ⟨n, h⟩ ↦
    (unshearEquiv k H p d).symm (diagToWreathUnsheared k H p d n h)

lemma unshearEquiv_diagToWreathF_single (d : ℕ) (n : Fin (d + 1)) (h : Fin (d - n.val) → H) :
    unshearEquiv k H p d ((diagToWreathF k H p d).hom
        (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))) =
      diagToWreathUnsheared k H p d n h := by
  simp [diagToWreathF, show (fun _ : Fin p ↦ (1 : H)) = 1 from rfl]

/-- How `wreathDiagIncl (c, h₀)` acts in unsheared coordinates
(`\label{lem:sct-wdm-unshear-act}`). -/
private lemma unshearEquiv_rho_diagIncl (d : ℕ) (c : Cyc p) (h₀ : H)
    (u : Fin (d + 1)) (c₁ : Cyc p) (g : Fin p → H) (y : TensorBarIdx H p (d - u.val)) :
    unshearEquiv k H p d
        ((free k (WreathCyc H p) (WreathIdx H p d)).ρ (wreathDiagIncl H p (c, h₀))
          ((unshearEquiv k H p d).symm (Finsupp.single ⟨u, c₁, g, y⟩ 1))) =
      Finsupp.single ⟨u, c * c₁, fun i ↦ h₀ * g (c⁻¹ • i), cycActBar c y⟩
        (cycActSign c y.deg : k) := by
  have hsymm : (unshearEquiv k H p d).symm (Finsupp.single ⟨u, c₁, g, y⟩ 1) =
      Finsupp.single ⟨u, cycActBar c₁⁻¹ y⟩
        (MonoidAlgebra.single (SemidirectProduct.mk g c₁) (cycActSign c₁⁻¹ y.deg : k)) := by
    rw [unshearEquiv_symm_single, one_mul]
  rw [hsymm]
  have hrho : (free k (WreathCyc H p) (WreathIdx H p d)).ρ (wreathDiagIncl H p (c, h₀))
        (Finsupp.single ⟨u, cycActBar c₁⁻¹ y⟩
          (MonoidAlgebra.single (SemidirectProduct.mk g c₁) (cycActSign c₁⁻¹ y.deg : k))) =
      Finsupp.single ⟨u, cycActBar c₁⁻¹ y⟩
        (MonoidAlgebra.single (wreathDiagIncl H p (c, h₀) * SemidirectProduct.mk g c₁)
          (cycActSign c₁⁻¹ y.deg : k)) := by
    simp [Rep.free, Representation.ofMulAction_single, mul_assoc]
  rw [hrho, unshearEquiv_single]
  have hright : (wreathDiagIncl H p (c, h₀) * SemidirectProduct.mk g c₁).right = c * c₁ := rfl
  have hleft : (wreathDiagIncl H p (c, h₀) * SemidirectProduct.mk g c₁).left =
      fun i ↦ h₀ * g (c⁻¹ • i) := by
    funext i; rw [TauCeti.PermutationWreathProduct.mul_left]; rfl
  rw [hright, hleft, cycActBar_mul, ← cycActBar_mul c₁, mul_inv_cancel, cycActBar_one]
  congr 1
  rw [cycActBar_deg, ← Int.cast_mul, mul_comm, cycActSign_mul, mul_assoc, cycActSign_mul_inv,
    mul_one]
  have hd : shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c₁).val
      (shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c₁⁻¹).val y.deg) = y.deg := by
    rw [← cycActBar_deg, ← cycActBar_deg, ← cycActBar_mul, mul_inv_cancel, cycActBar_one]
  rw [hd]

private lemma unshearEquiv_rho_diagIncl_embedPair (d : ℕ) (c : Cyc p) (h₀ : H)
    (u : Fin (d + 1)) (m : MonoidAlgebra k (Cyc p × Cyc p))
    (v : (free k (Fin p → H) (TensorBarIdx H p (d - u.val))).V) :
    unshearEquiv k H p d
        ((free k (WreathCyc H p) (WreathIdx H p d)).ρ (wreathDiagIncl H p (c, h₀))
          ((unshearEquiv k H p d).symm (embedPair k H p d u m v))) =
      embedPair k H p d u (MonoidAlgebra.single (c, c) 1 * m)
        ((free k (Fin p → H) (TensorBarIdx H p (d - u.val))).ρ (fun _ ↦ h₀) v) := by
  induction m using MonoidAlgebra.induction_on with
  | of cc =>
    rcases cc with ⟨c₁, c₂⟩
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, Prod.mk_mul_mk,
      embedPair_single, embedPair_single, one_smul, one_smul]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single y a =>
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        rw [MonoidAlgebra.of_apply, cycShiftBar_single, embedUnsheared_single, one_mul]
        have hsmul : Finsupp.single (⟨u, c₁, fun i ↦ g (c₂⁻¹ • i), cycActBar c₂ y⟩ :
              UnshearedIdx H p d) (cycActSign c₂ y.deg : k) =
            (cycActSign c₂ y.deg : k) •
              Finsupp.single ⟨u, c₁, fun i ↦ g (c₂⁻¹ • i), cycActBar c₂ y⟩ 1 := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsmul, map_smul, map_smul, map_smul, unshearEquiv_rho_diagIncl]
        have hrho : (free k (Fin p → H) (TensorBarIdx H p (d - u.val))).ρ (fun _ ↦ h₀)
              (Finsupp.single y (MonoidAlgebra.single g 1)) =
            Finsupp.single y (MonoidAlgebra.single ((fun _ ↦ h₀) * g) 1) := by
          simp [Rep.free, Representation.ofMulAction_single]
        rw [hrho, cycShiftBar_single, embedUnsheared_single, one_mul, Finsupp.smul_single,
          smul_eq_mul, cycActBar_mul, cycActBar_deg, ← Int.cast_mul, mul_comm (cycActSign c₂ y.deg),
          ← cycActSign_mul]
        refine congrArg₂ Finsupp.single ?_ rfl
        refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext ?_ rfl)))
        funext i; simp only [Pi.mul_apply, mul_inv_rev, mul_smul]
      | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂]
      | smul _ _ ha =>
        rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, map_smul,
          map_smul, map_smul, map_smul, ha]
  | add _ _ h₁ h₂ => simp only [mul_add, embedPair_add_left, map_add, h₁, h₂]
  | smul _ _ hm => simp only [mul_smul_comm, embedPair_smul_left, map_smul, hm]

private lemma unshearedDiffH_embedPair_succ (d : ℕ) (s : Fin (d + 1))
    (m : MonoidAlgebra k (Cyc p × Cyc p))
    (v : (free k (Fin p → H) (TensorBarIdx H p (d + 1 - s.succ.val))).V) :
    unshearedDiffH k H p d (embedPair k H p (d + 1) s.succ m v) =
      embedPair k H p d s (m * cycLeftMA k p (perDiffElem k (cycGen p) (s.val + 1)))
        (Finsupp.mapDomain (fun y ↦ ⟨y.deg, y.sum_deg.trans (Nat.succ_sub_succ_eq_sub d s.val),
          y.tuple⟩) v) := by
  induction m using MonoidAlgebra.induction_on with
  | of cc =>
    rcases cc with ⟨c₁, c₂⟩
    rw [MonoidAlgebra.of_apply, embedPair_single, one_smul]
    induction v using Finsupp.induction_linear with
    | zero => simp [Finsupp.mapDomain_zero, embedPair_zero_right]
    | add _ _ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂, Finsupp.mapDomain_add, embedPair_add_right]
    | single y a =>
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        rw [MonoidAlgebra.of_apply, cycShiftBar_single, embedUnsheared_single, one_mul,
          Finsupp.mapDomain_single]
        let y₀ : TensorBarIdx H p (d - s.val) :=
          ⟨y.deg, y.sum_deg.trans (Nat.succ_sub_succ_eq_sub d s.val), y.tuple⟩
        have hact_eq :
            (⟨(cycActBar c₂ y).deg,
              (cycActBar c₂ y).sum_deg.trans (Nat.succ_sub_succ_eq_sub d s.val),
              (cycActBar c₂ y).tuple⟩ : TensorBarIdx H p (d - s.val)) = cycActBar c₂ y₀ := by
          refine (TensorBarIdx.ext_iff' _ _).2 ⟨by rw [cycActBar_deg, cycActBar_deg], ?_⟩
          refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_
          obtain rfl : i₁ = i₂ := eq_of_heq hi
          exact (shiftBarIdxPow_tuple (NeZero.pos p) _ y i₁).trans
            (shiftBarIdxPow_tuple (NeZero.pos p) _ y₀ i₁).symm
        rw [unshearedDiffH_single, Fin.cases_succ, hact_eq]
        by_cases hodd : Odd (s.val + 1)
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd hodd h), perDiffElem_of_odd k (cycGen p) hodd,
            map_sub, cycLeftMA_single, cycLeftMA_single, single_one_pair, mul_sub, mul_one,
            MonoidAlgebra.single_mul_single, one_mul, Prod.mk_mul_mk, mul_one,
            sub_eq_add_neg (MonoidAlgebra.single (c₁ * cycGen p, c₂) (1 : k)),
            ← neg_one_smul k (MonoidAlgebra.single (c₁, c₂) (1 : k)),
            embedPair_add_left, embedPair_smul_left, embedPair_single, embedPair_single,
            one_smul, one_smul]
          change (cycActSign c₂ y.deg : k) •
              (Finsupp.single ⟨s, c₁ * cycGen p, fun i ↦ g (c₂⁻¹ • i), cycActBar c₂ y₀⟩ 1 -
               Finsupp.single ⟨s, c₁, fun i ↦ g (c₂⁻¹ • i), cycActBar c₂ y₀⟩ 1) =
            embedUnsheared k H p d s (c₁ * cycGen p)
              (cycShiftBar k H p (d - s.val) c₂ (Finsupp.single y₀ (MonoidAlgebra.single g 1))) +
            (-1 : k) • embedUnsheared k H p d s c₁
              (cycShiftBar k H p (d - s.val) c₂ (Finsupp.single y₀ (MonoidAlgebra.single g 1)))
          rw [cycShiftBar_single, embedUnsheared_single, embedUnsheared_single, one_mul,
            smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one,
            neg_one_smul, ← sub_eq_add_neg]
        · simp only [hodd, ↓reduceIte, perDiffElem_of_even k (cycGen p) hodd, map_sum,
            cycLeftMA_single, Finset.mul_sum, MonoidAlgebra.single_mul_single,
            Prod.mk_mul_mk, mul_one, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
          have hsum_ep : ∀ (t : Finset (Cyc p)) (f : Cyc p → MonoidAlgebra k (Cyc p × Cyc p)),
              embedPair k H p d s (∑ q ∈ t, f q)
                  (Finsupp.single y₀ (MonoidAlgebra.single g 1)) =
                ∑ q ∈ t, embedPair k H p d s (f q)
                  (Finsupp.single y₀ (MonoidAlgebra.single g 1)) := by
            intro t f; classical
            induction t using Finset.induction_on with
            | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact map_zero _
            | insert q s' hq ih =>
              rw [Finset.sum_insert hq, embedPair_add_left, ih, Finset.sum_insert hq]
          rw [hsum_ep]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [embedPair_single, one_smul, cycShiftBar_single, embedUnsheared_single, one_mul]
      | add _ _ h₁ h₂ =>
        rw [Finsupp.single_add, map_add, map_add, map_add, h₁, h₂, Finsupp.mapDomain_add,
          embedPair_add_right]
      | smul _ _ ha =>
        rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, Finsupp.mapDomain_smul,
          embedPair_smul_right, ha]
  | add _ _ h₁ h₂ => simp only [add_mul, embedPair_add_left, map_add, h₁, h₂]
  | smul _ _ hm => simp only [smul_mul_assoc, embedPair_smul_left, map_smul, hm]

private lemma unshearedDiffV_embedPair_castSucc (d : ℕ) (s : Fin (d + 1)) (a : ℕ) (h : Fin a → H)
    (m : MonoidAlgebra k (Cyc p × Cyc p)) (v : CubeChains a p) :
    unshearedDiffV k H p d
        (embedPair k H p (d + 1) s.castSucc m
          (evalBar k H p a (d + 1 - s.castSucc.val) h v)) =
      (-1 : k) ^ s.val •
        embedPair k H p d s m (evalBar k H p a (d - s.val) h (dTensor v)) := by
  have hsub : d + 1 - s.castSucc.val = (d - s.val) + 1 := Nat.succ_sub (Nat.le_of_lt_succ s.2)
  induction m using MonoidAlgebra.induction_on with
  | of cc =>
    rcases cc with ⟨c₁, c₂⟩
    rw [MonoidAlgebra.of_apply, embedPair_single, embedPair_single, one_smul, one_smul]
    have hc2 : c₂ = cycGen p ^ (Multiplicative.toAdd c₂).val := by
      apply Multiplicative.toAdd.injective; rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val]
    rw [hc2, ← evalBar_cyclicShift_pow, ← evalBar_cyclicShift_pow]
    have hcomm : dTensor (((cyclicShift (NeZero.pos p)) ^ (Multiplicative.toAdd c₂).val) v) =
        ((cyclicShift (NeZero.pos p)) ^ (Multiplicative.toAdd c₂).val) (dTensor v) := by
      generalize (Multiplicative.toAdd c₂).val = t
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', mul_apply_eq_comp, dTensor_cyclicShift, ih, mul_apply_eq_comp]
    rw [← hcomm]
    generalize ((cyclicShift (NeZero.pos p)) ^ (Multiplicative.toAdd c₂).val) v = v'
    have hstep : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂ + 1) (hn2 : n₂ = d - s.val)
        (u : (free k (Fin p → H) (TensorBarIdx H p n₁)).V),
        unshearedDiffV k H p d (embedUnsheared k H p (d + 1) s.castSucc c₁
            (Finsupp.mapDomain (fun y ↦ ⟨y.deg, y.sum_deg.trans (by omega), y.tuple⟩) u)) =
          (-1 : k) ^ s.val • embedUnsheared k H p d s c₁
            (Finsupp.mapDomain (fun y ↦ ⟨y.deg, y.sum_deg.trans hn2, y.tuple⟩)
              ((tensorBarDiff k H p n₂).hom
                (Finsupp.mapDomain (fun y ↦ ⟨y.deg, y.sum_deg.trans hn, y.tuple⟩) u))) := by
      rintro _ n rfl rfl u
      induction u using Finsupp.induction_linear with
      | zero => simp [Finsupp.mapDomain_zero]
      | add _ _ h₁ h₂ => simp only [Finsupp.mapDomain_add, map_add, h₁, h₂, smul_add]
      | single y b =>
        induction b using MonoidAlgebra.induction_on with
        | of g =>
          rw [MonoidAlgebra.of_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
            embedUnsheared_single]
          rw [unshearedDiffV_single, Fin.lastCases_castSucc, one_smul]
          dsimp only
          congr 1
          have hmd : ∀ w : (free k (Fin p → H) (TensorBarIdx H p (d - s.val))).V,
              embedUnsheared k H p d s c₁ w =
                embedUnsheared k H p d s c₁ (Finsupp.mapDomain
                  (fun z : TensorBarIdx H p (d - s.val) ↦ ⟨z.deg, z.sum_deg, z.tuple⟩) w) := by
            intro w; congr 1
            have hid : (fun z : TensorBarIdx H p (d - s.val) ↦
                (⟨z.deg, z.sum_deg, z.tuple⟩ : TensorBarIdx H p (d - s.val))) = id := by
              funext z; cases z; rfl
            rw [hid, Finsupp.mapDomain_id]
          exact hmd _
        | add _ _ h₁ h₂ =>
          simp only [Finsupp.single_add, Finsupp.mapDomain_add, map_add, h₁, h₂, smul_add]
        | smul _ _ hb =>
          rw [← Finsupp.smul_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, map_smul,
            map_smul, map_smul, Finsupp.mapDomain_smul, map_smul, hb, smul_comm]
    have hs := hstep (d + 1 - s.castSucc.val) (d - s.val) hsub rfl
      (evalBar k H p a (d + 1 - s.castSucc.val) h v')
    have hid1 : (fun y : TensorBarIdx H p (d + 1 - s.castSucc.val) ↦
        (⟨y.deg, y.sum_deg.trans rfl, y.tuple⟩ : TensorBarIdx H p (d + 1 - s.castSucc.val))) =
        id := by funext y; cases y; rfl
    have hid2 : (fun y : TensorBarIdx H p (d - s.val) ↦
        (⟨y.deg, y.sum_deg.trans rfl, y.tuple⟩ : TensorBarIdx H p (d - s.val))) = id := by
      funext y; cases y; rfl
    rw [hid1, hid2, Finsupp.mapDomain_id, Finsupp.mapDomain_id] at hs
    rw [hs]
    congr 2
    rw [← evalBar_dTensor k p a (d - s.val) h v']
    congr 1
    have hcomp : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂),
        Finsupp.mapDomain (fun y : TensorBarIdx H p n₁ ↦
          (⟨y.deg, y.sum_deg.trans hn, y.tuple⟩ : TensorBarIdx H p n₂))
          (evalBar k H p a n₁ h v') = evalBar k H p a n₂ h v' := by
      rintro n _ rfl
      have hid : (fun y : TensorBarIdx H p n ↦
          (⟨y.deg, y.sum_deg, y.tuple⟩ : TensorBarIdx H p n)) = id := by
        funext y; cases y; rfl
      rw [hid, Finsupp.mapDomain_id]
    exact hcomp _ _ hsub
  | add _ _ h₁ h₂ => simp only [embedPair_add_left, map_add, h₁, h₂, smul_add]
  | smul _ _ hm => rw [embedPair_smul_left, embedPair_smul_left, map_smul, hm, smul_comm]

private lemma embedPair_wBoundaryOp (d : ℕ) (s : Fin (d + 1)) (a r : ℕ) (h : Fin a → H)
    (m : MonoidAlgebra k (Cyc p × Cyc p)) (v : CubeChains a p) :
    embedPair k H p d s m (evalBar k H p a (d - s.val) h (wBoundaryOp (NeZero.pos p) r v)) =
      embedPair k H p d s (m * cycRightMA k p (perDiffElem k (cycGen p) (r + 1)))
        (evalBar k H p a (d - s.val) h v) := by
  induction m using MonoidAlgebra.induction_on with
  | of cc =>
    rcases cc with ⟨c₁, c₂⟩
    rw [MonoidAlgebra.of_apply, embedPair_single, one_smul, wBoundaryOp_eq]
    by_cases hr : Even r
    · have hodd : Odd (r + 1) := hr.add_one
      rw [ite_eq_left_iff.2 (fun h' ↦ absurd hr h'), map_sub, map_sub, map_sub,
        evalBar_cyclicShift, perDiffElem_of_odd k (cycGen p) hodd, map_sub, cycRightMA_single,
        cycRightMA_single, single_one_pair, mul_sub, mul_one, MonoidAlgebra.single_mul_single,
        one_mul, Prod.mk_mul_mk, mul_one,
        sub_eq_add_neg (MonoidAlgebra.single (c₁, c₂ * cycGen p) (1 : k)),
        ← neg_one_smul k (MonoidAlgebra.single (c₁, c₂) (1 : k)),
        embedPair_add_left, embedPair_smul_left, embedPair_single, embedPair_single,
        one_smul, one_smul, cycShiftBar_mul, neg_one_smul, ← sub_eq_add_neg]
    · have hne : ¬ Odd (r + 1) := Nat.not_odd_iff_even.mpr (Nat.not_even_iff_odd.1 hr).add_one
      rw [ite_eq_right_iff.2 (fun h' ↦ absurd h' hr), perDiffElem_of_even k (cycGen p) hne,
        cyclicNorm_apply, map_sum, map_sum, map_sum, cyc_norm_eq_range, map_sum, Finset.mul_sum]
      have hsum_ep : ∀ (t : Finset ℕ) (f : ℕ → MonoidAlgebra k (Cyc p × Cyc p)),
          embedPair k H p d s (∑ l ∈ t, f l) (evalBar k H p a (d - s.val) h v) =
            ∑ l ∈ t, embedPair k H p d s (f l) (evalBar k H p a (d - s.val) h v) := by
        intro t f; classical
        induction t using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact map_zero _
        | insert l s' hl ih =>
          rw [Finset.sum_insert hl, embedPair_add_left, ih, Finset.sum_insert hl]
      rw [hsum_ep]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [cycRightMA_single, MonoidAlgebra.single_mul_single, one_mul, Prod.mk_mul_mk, mul_one,
        evalBar_cyclicShift_pow, embedPair_single, one_smul, cycShiftBar_mul]
  | add _ _ h₁ h₂ => simp only [add_mul, embedPair_add_left, h₁, h₂]
  | smul _ _ hm => simp only [smul_mul_assoc, embedPair_smul_left, hm]

private lemma unshearedDiffH_embedPair_zero (d : ℕ) (m : MonoidAlgebra k (Cyc p × Cyc p))
    (v : (free k (Fin p → H) (TensorBarIdx H p (d + 1 - (0 : Fin (d + 2)).val))).V) :
    unshearedDiffH k H p d (embedPair k H p (d + 1) 0 m v) = 0 := by
  induction m using MonoidAlgebra.induction_on with
  | of cc =>
    rw [MonoidAlgebra.of_apply, embedPair_single, one_smul]
    generalize cycShiftBar k H p _ cc.2 v = w
    induction w using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
    | single y b =>
      induction b using MonoidAlgebra.induction_on with
      | of g =>
        rw [MonoidAlgebra.of_apply, embedUnsheared_single]
        rw [unshearedDiffH_single, Fin.cases_zero, smul_zero]
      | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, add_zero]
      | smul _ _ hb => rw [← Finsupp.smul_single, map_smul, map_smul, hb, smul_zero]
  | add _ _ h₁ h₂ => simp only [embedPair_add_left, map_add, h₁, h₂, add_zero]
  | smul _ _ hm => simp only [embedPair_smul_left, map_smul, hm, smul_zero]

private lemma unshearedDiffV_embedPair_last (d : ℕ) (m : MonoidAlgebra k (Cyc p × Cyc p))
    (v : (free k (Fin p → H) (TensorBarIdx H p (d + 1 - (Fin.last (d + 1)).val))).V) :
    unshearedDiffV k H p d (embedPair k H p (d + 1) (Fin.last (d + 1)) m v) = 0 := by
  induction m using MonoidAlgebra.induction_on with
  | of cc =>
    rw [MonoidAlgebra.of_apply, embedPair_single, one_smul]
    generalize cycShiftBar k H p _ cc.2 v = w
    induction w using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
    | single y b =>
      induction b using MonoidAlgebra.induction_on with
      | of g =>
        rw [MonoidAlgebra.of_apply, embedUnsheared_single]
        rw [unshearedDiffV_single, Fin.lastCases_last, smul_zero]
      | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, add_zero]
      | smul _ _ hb => rw [← Finsupp.smul_single, map_smul, map_smul, hb, smul_zero]
  | add _ _ h₁ h₂ => simp only [embedPair_add_left, map_add, h₁, h₂, add_zero]
  | smul _ _ hm => simp only [embedPair_smul_left, map_smul, hm, smul_zero]

private lemma evalBar_cubeDiag_zero_zero (n : ℕ) (hn : n = 0) (h0 : Fin n → H) :
    evalBar k H p n n h0 (cubeDiag (NeZero.pos p) n 0) =
      Finsupp.single ⟨(emptyTensorBar H p).deg, hn ▸ (emptyTensorBar H p).sum_deg,
        (emptyTensorBar H p).tuple⟩ (MonoidAlgebra.single 1 1) := by
  subst hn
  rw [cubeDiag_zero_zero, evalBar_single]
  have htot : totDeg (baseVertexTuple 0 p) = 0 := by
    simp [totDeg_eq, baseVertexTuple_apply, neDeg_neSingleton]
  rw [dite_eq_left_of_eq_true (eq_true htot), Int.cast_one]
  refine congrArg₂ Finsupp.single (eq_emptyTensorBar _) ?_
  congr 1; funext i
  simp only [evalBarHead_apply, evalBarFaceHead_eq, Pi.one_apply]
  have h0v : (faceEmb (baseVertexTuple 0 p i) 0).val = 0 := by
    have := (faceEmb (baseVertexTuple 0 p i) 0).isLt; omega
  rw [h0v, prefixProd_zero]

/-! ### Section 2: Equivariant Diagonal Chain Map `diagToWreath` -/

private lemma diagToWreathF_comm_last (d : ℕ) (h : Fin (d + 1 - (Fin.last (d + 1)).val) → H) :
    unshearedDiffH k H p d (diagToWreathUnsheared k H p (d + 1) (Fin.last (d + 1)) h) +
      unshearedDiffV k H p d (diagToWreathUnsheared k H p (d + 1) (Fin.last (d + 1)) h) =
    Fin.cases (motive := fun n : Fin (d + 2) ↦ (Fin (d + 1 - n.val) → H) →
        UnshearedIdx H p d →₀ k)
      (fun _ ↦ 0)
      (fun r h' ↦ ∑ u : Fin (r.val + 1),
        embedPair k H p d ⟨u.val, by omega⟩
          (cycDiagMA k p (perDiffElem k (cycGen p) (r.val + 1)) *
            wDiagElem k p u.val (r.val - u.val))
          (evalBar k H p (d - r.val) (d - u.val)
            (h' ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r.val).symm)
            (cubeDiag (NeZero.pos p) (d - r.val) (r.val - u.val)))) (Fin.last (d + 1)) h + 0 := by
  rw [add_zero]
  have h0_eval : ∀ (a : ℕ) (ha : a = 0) (v : ℕ) (hv : v ≠ 0) (h0 : Fin a → H) (m : ℕ),
      evalBar k H p a m h0 (cubeDiag (NeZero.pos p) a v) = 0 := by
    rintro _ rfl v hv h0 m
    obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
    rw [cubeDiag_zero_succ, map_zero]
  have hdiag_last : diagToWreathUnsheared k H p (d + 1) (Fin.last (d + 1)) h =
      embedPair k H p (d + 1) (Fin.last (d + 1)) (wDiagElem k p (d + 1) 0)
        (evalBar k H p (d + 1 - (Fin.last (d + 1)).val)
          (d + 1 - (Fin.last (d + 1)).val) h
          (cubeDiag (NeZero.pos p) (d + 1 - (Fin.last (d + 1)).val) 0)) := by
    unfold diagToWreathUnsheared
    rw [Finset.sum_eq_single (Fin.last (Fin.last (d + 1)).val)]
    · simp only [Fin.val_last, Nat.sub_self]; rfl
    · intro u _ hu
      have hne : (Fin.last (d + 1)).val - u.val ≠ 0 := by
        have := u.isLt; simp only [Fin.val_last] at hu ⊢
        intro h0; apply hu; apply Fin.ext; simp only [Fin.val_last]; omega
      rw [h0_eval _ (by simp) _ hne, embedPair_zero_right]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hdiag_last, unshearedDiffV_embedPair_last, add_zero]
  have hRHS_eq : Fin.cases (motive := fun n : Fin (d + 2) ↦ (Fin (d + 1 - n.val) → H) →
        UnshearedIdx H p d →₀ k)
      (fun _ ↦ 0)
      (fun r h' ↦ ∑ u : Fin (r.val + 1),
        embedPair k H p d ⟨u.val, by omega⟩
          (cycDiagMA k p (perDiffElem k (cycGen p) (r.val + 1)) *
            wDiagElem k p u.val (r.val - u.val))
          (evalBar k H p (d - r.val) (d - u.val)
            (h' ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r.val).symm)
            (cubeDiag (NeZero.pos p) (d - r.val) (r.val - u.val)))) (Fin.last (d + 1)) h =
      embedPair k H p d (Fin.last d)
        (cycDiagMA k p (perDiffElem k (cycGen p) (d + 1)) * wDiagElem k p d 0)
        (evalBar k H p (d - (Fin.last d).val) (d - (Fin.last d).val)
          (h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d (Fin.last d).val).symm)
          (cubeDiag (NeZero.pos p) (d - (Fin.last d).val) 0)) := by
    change Fin.cases (motive := fun n : Fin (d + 2) ↦ (Fin (d + 1 - n.val) → H) →
        UnshearedIdx H p d →₀ k)
      (fun _ ↦ 0)
      (fun r h' ↦ ∑ u : Fin (r.val + 1),
        embedPair k H p d ⟨u.val, by omega⟩
          (cycDiagMA k p (perDiffElem k (cycGen p) (r.val + 1)) *
            wDiagElem k p u.val (r.val - u.val))
          (evalBar k H p (d - r.val) (d - u.val)
            (h' ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r.val).symm)
            (cubeDiag (NeZero.pos p) (d - r.val) (r.val - u.val)))) (Fin.last d).succ h = _
    rw [Fin.cases_succ, Finset.sum_eq_single (Fin.last (Fin.last d).val)]
    · simp only [Fin.val_last, Nat.sub_self]; rfl
    · intro u _ hu
      have hne : (Fin.last d).val - u.val ≠ 0 := by
        have := u.isLt; simp only [Fin.val_last] at hu ⊢
        intro h0; apply hu; apply Fin.ext; simp only [Fin.val_last]; omega
      rw [h0_eval _ (by simp) _ hne, embedPair_zero_right]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hRHS_eq]
  change unshearedDiffH k H p d (embedPair k H p (d + 1) (Fin.last d).succ _ _) = _
  rw [unshearedDiffH_embedPair_succ]
  have htriv : ∀ (c₁ c₂ : Cyc p),
      embedPair k H p d (Fin.last d) (MonoidAlgebra.single (c₁, c₂) 1)
        (evalBar k H p (d - (Fin.last d).val) (d - (Fin.last d).val)
          (h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d (Fin.last d).val).symm)
          (cubeDiag (NeZero.pos p) (d - (Fin.last d).val) 0)) =
      embedPair k H p d (Fin.last d) (MonoidAlgebra.single (c₁, 1) 1)
        (evalBar k H p (d - (Fin.last d).val) (d - (Fin.last d).val)
          (h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d (Fin.last d).val).symm)
          (cubeDiag (NeZero.pos p) (d - (Fin.last d).val) 0)) := by
    intro c₁ c₂
    rw [embedPair_single, embedPair_single, one_smul, one_smul,
      evalBar_cubeDiag_zero_zero k H p _ (by simp), cycShiftBar_single, cycShiftBar_single,
      cycActBar_one, cycActSign_one, Int.cast_one, mul_one]
    have he1 : cycActBar c₂ (⟨(emptyTensorBar H p).deg, by simp [emptyTensorBar_deg],
        (emptyTensorBar H p).tuple⟩ : TensorBarIdx H p (d - (Fin.last d).val)) =
        ⟨(emptyTensorBar H p).deg, by simp [emptyTensorBar_deg], (emptyTensorBar H p).tuple⟩ := by
      have haux : ∀ (n : ℕ) (hn : n = 0) (z : TensorBarIdx H p n),
          z = ⟨(emptyTensorBar H p).deg, hn ▸ (emptyTensorBar H p).sum_deg,
            (emptyTensorBar H p).tuple⟩ := by rintro _ rfl z; exact eq_emptyTensorBar z
      exact haux _ (by simp) _
    have hs1 : cycActSign c₂ (emptyTensorBar H p).deg = 1 := by
      have hall : ∀ t : ℕ, shiftDegSignPow (NeZero.pos p) t (fun _ : Fin p ↦ 0) = 1 := by
        intro t; induction t with
        | zero => rfl
        | succ t ih =>
          rw [shiftDegSignPow_succ, ih, mul_one]
          have h0 : shiftDegPow (NeZero.pos p) t (fun _ : Fin p ↦ 0) = fun _ ↦ 0 := by
            funext i; rw [shiftDegPow_apply]
          rw [h0]; exact shiftDegSign_const_zero (NeZero.pos p)
      exact hall _
    rw [he1, hs1, Int.cast_one, mul_one]; rfl
  have hdrop : ∀ (m : MonoidAlgebra k (Cyc p × Cyc p)),
      embedPair k H p d (Fin.last d) m
        (evalBar k H p (d - (Fin.last d).val) (d - (Fin.last d).val)
          (h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d (Fin.last d).val).symm)
          (cubeDiag (NeZero.pos p) (d - (Fin.last d).val) 0)) =
      embedPair k H p d (Fin.last d)
        (MonoidAlgebra.mapDomain (fun cc : Cyc p × Cyc p ↦ (cc.1, (1 : Cyc p))) m)
        (evalBar k H p (d - (Fin.last d).val) (d - (Fin.last d).val)
          (h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d (Fin.last d).val).symm)
          (cubeDiag (NeZero.pos p) (d - (Fin.last d).val) 0)) := by
    intro m; induction m using MonoidAlgebra.induction_on with
    | of cc =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]; exact htriv cc.1 cc.2
    | add _ _ h₁ h₂ =>
      rw [MonoidAlgebra.mapDomain_add, embedPair_add_left, embedPair_add_left, h₁, h₂]
    | smul _ _ hm =>
      rw [MonoidAlgebra.mapDomain_smul, embedPair_smul_left, embedPair_smul_left, hm]
  have hmd_eval : Finsupp.mapDomain (fun y ↦ ⟨y.deg,
        y.sum_deg.trans (Nat.succ_sub_succ_eq_sub d (Fin.last d).val), y.tuple⟩)
      (evalBar k H p (d + 1 - (Fin.last (d + 1)).val) (d + 1 - (Fin.last (d + 1)).val) h
        (cubeDiag (NeZero.pos p) (d + 1 - (Fin.last (d + 1)).val) 0)) =
      evalBar k H p (d - (Fin.last d).val) (d - (Fin.last d).val)
        (h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d (Fin.last d).val).symm)
        (cubeDiag (NeZero.pos p) (d - (Fin.last d).val) 0) := by
    rw [evalBar_cubeDiag_zero_zero k H p _ (by simp),
      evalBar_cubeDiag_zero_zero k H p _ (by simp), Finsupp.mapDomain_single]
  refine (congrArg (embedPair k H p d (Fin.last d) _) hmd_eval).trans ?_
  rw [hdrop, hdrop (cycDiagMA k p _ * _)]
  congr 1
  have h1 : ∀ (n : ℕ), wDiagElem k p n 0 =
      MonoidAlgebra.single ((1 : Cyc p), if Odd n then cycGen p else 1) 1 := fun n ↦ by
    rw [wDiagElem_zero_right]
  have hmd_mul : ∀ (a : MonoidAlgebra k (Cyc p)) (b : Cyc p),
      MonoidAlgebra.mapDomain (fun cc : Cyc p × Cyc p ↦ (cc.1, (1 : Cyc p)))
        (MonoidAlgebra.single (1, b) 1 * cycLeftMA k p a) = cycLeftMA k p a := by
    intro a b; induction a using MonoidAlgebra.induction_on with
    | of c =>
      rw [MonoidAlgebra.of_apply, cycLeftMA_single, MonoidAlgebra.single_mul_single,
        one_mul, Prod.mk_mul_mk, one_mul, mul_one, MonoidAlgebra.mapDomain_single]
    | add _ _ h₁ h₂ =>
      rw [map_add, mul_add, MonoidAlgebra.mapDomain_add, h₁, h₂]
    | smul _ _ ha =>
      rw [map_smul, mul_smul_comm, MonoidAlgebra.mapDomain_smul, ha]
  have hmd_diag : ∀ (a : MonoidAlgebra k (Cyc p)) (b : Cyc p),
      MonoidAlgebra.mapDomain (fun cc : Cyc p × Cyc p ↦ (cc.1, (1 : Cyc p)))
        (cycDiagMA k p a * MonoidAlgebra.single (1, b) 1) = cycLeftMA k p a := by
    intro a b; induction a using MonoidAlgebra.induction_on with
    | of c =>
      rw [MonoidAlgebra.of_apply, cycDiagMA_single, cycLeftMA_single,
        MonoidAlgebra.single_mul_single, one_mul, Prod.mk_mul_mk, mul_one,
        MonoidAlgebra.mapDomain_single]
    | add _ _ h₁ h₂ =>
      rw [map_add, add_mul, MonoidAlgebra.mapDomain_add, h₁, h₂, map_add]
    | smul _ _ ha =>
      rw [map_smul, smul_mul_assoc, MonoidAlgebra.mapDomain_smul, ha, map_smul]
  rw [h1 (d + 1), h1 d, Fin.val_last, hmd_mul, hmd_diag]

private lemma diagToWreath_lhsH_castSucc (d : ℕ) (r : Fin (d + 1))
    (h : Fin (d + 1 - r.castSucc.val) → H) :
    unshearedDiffH k H p d (diagToWreathUnsheared k H p (d + 1) r.castSucc h) =
      Fin.cases (motive := fun r : Fin (d + 1) ↦ (Fin (d + 1 - r.castSucc.val) → H) →
          UnshearedIdx H p d →₀ k)
        (fun _ ↦ 0)
        (fun r₀ h' ↦ ∑ u : Fin (r₀.val + 1),
          embedPair k H p d ⟨u.val, by omega⟩
            (wDiagElem k p (u.val + 1) (r₀.val - u.val) *
              cycLeftMA k p (perDiffElem k (cycGen p) (u.val + 1)))
            (evalBar k H p (d - r₀.val) (d - u.val)
              (h' ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r₀.val).symm)
              (cubeDiag (NeZero.pos p) (d - r₀.val) (r₀.val - u.val)))) r h := by
  revert h
  refine Fin.cases ?_ ?_ r
  · intro h
    unfold diagToWreathUnsheared
    rw [Fin.cases_zero, Finset.sum_eq_single (0 : Fin ((0 : Fin (d + 1)).castSucc.val + 1))]
    · exact unshearedDiffH_embedPair_zero k H p d _ _
    · intro u _ hu; exact absurd (Fin.ext (by have := u.isLt; simp at this ⊢; omega)) hu
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro r₀ h
    unfold diagToWreathUnsheared
    rw [map_sum, Fin.cases_succ]
    let F : Fin (r₀.succ.castSucc.val + 1) → UnshearedIdx H p d →₀ k := fun u ↦
      unshearedDiffH k H p d
        (embedPair k H p (d + 1) ⟨u.val, by omega⟩
          (wDiagElem k p u.val (r₀.succ.castSucc.val - u.val))
          (evalBar k H p (d + 1 - r₀.succ.castSucc.val) (d + 1 - u.val) h
            (cubeDiag (NeZero.pos p) (d + 1 - r₀.succ.castSucc.val)
              (r₀.succ.castSucc.val - u.val))))
    have hlen : r₀.succ.castSucc.val + 1 = (r₀.val + 1) + 1 := by simp
    change ∑ u : Fin (r₀.succ.castSucc.val + 1), F u = _
    rw [← Equiv.sum_comp (finCongr hlen.symm), Fin.sum_univ_succ]
    have h0 : F (finCongr hlen.symm 0) = 0 := unshearedDiffH_embedPair_zero k H p d _ _
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [F]
    have huv : (finCongr hlen.symm u.succ).val = u.val + 1 := by simp
    have hEq : unshearedDiffH k H p d (embedPair k H p (d + 1)
          ⟨(finCongr hlen.symm u.succ).val, by omega⟩
          (wDiagElem k p (finCongr hlen.symm u.succ).val
            (r₀.succ.castSucc.val - (finCongr hlen.symm u.succ).val))
          (evalBar k H p (d + 1 - r₀.succ.castSucc.val)
            (d + 1 - (finCongr hlen.symm u.succ).val) h
            (cubeDiag (NeZero.pos p) (d + 1 - r₀.succ.castSucc.val)
              (r₀.succ.castSucc.val - (finCongr hlen.symm u.succ).val)))) =
        unshearedDiffH k H p d (embedPair k H p (d + 1)
          (⟨u.val, by omega⟩ : Fin (d + 1)).succ
          (wDiagElem k p (u.val + 1) (r₀.val - u.val))
          (evalBar k H p (d + 1 - r₀.succ.castSucc.val)
            (d + 1 - (⟨u.val, by omega⟩ : Fin (d + 1)).succ.val) h
            (cubeDiag (NeZero.pos p) (d + 1 - r₀.succ.castSucc.val) (r₀.val - u.val)))) := by
      have hgen : ∀ (v₁ v₂ q₁ q₂ : ℕ) (hv : v₁ = v₂) (hq : q₁ = q₂)
          (h1 : v₁ < d + 2) (h2 : v₂ < d + 2),
          unshearedDiffH k H p d (embedPair k H p (d + 1) ⟨v₁, h1⟩
            (wDiagElem k p v₁ q₁)
            (evalBar k H p (d + 1 - r₀.succ.castSucc.val) (d + 1 - v₁) h
              (cubeDiag (NeZero.pos p) (d + 1 - r₀.succ.castSucc.val) q₁))) =
          unshearedDiffH k H p d (embedPair k H p (d + 1) ⟨v₂, h2⟩
            (wDiagElem k p v₂ q₂)
            (evalBar k H p (d + 1 - r₀.succ.castSucc.val) (d + 1 - v₂) h
              (cubeDiag (NeZero.pos p) (d + 1 - r₀.succ.castSucc.val) q₂))) := by
        rintro _ v _ q rfl rfl _ _; rfl
      have hqv : r₀.succ.castSucc.val - (finCongr hlen.symm u.succ).val = r₀.val - u.val := by
        simp
      exact hgen _ _ _ _ huv hqv _ _
    rw [hEq, unshearedDiffH_embedPair_succ]
    have hmd : ∀ (n₁ n₂ m₁ m₂ : ℕ) (hn : n₁ = n₂) (hm : m₁ = m₂)
        (f : Fin n₁ → H) (v : ℕ),
        Finsupp.mapDomain (fun y : TensorBarIdx H p m₁ ↦
          (⟨y.deg, y.sum_deg.trans hm, y.tuple⟩ : TensorBarIdx H p m₂))
          (evalBar k H p n₁ m₁ f (cubeDiag (NeZero.pos p) n₁ v)) =
        evalBar k H p n₂ m₂ (f ∘ Fin.cast hn.symm) (cubeDiag (NeZero.pos p) n₂ v) := by
      rintro n _ m _ rfl rfl f v
      have hid : (fun y : TensorBarIdx H p m ↦
          (⟨y.deg, y.sum_deg, y.tuple⟩ : TensorBarIdx H p m)) = id := by
        funext y; cases y; rfl
      rw [hid, Finsupp.mapDomain_id]; rfl
    exact congrArg (embedPair k H p d ⟨u.val, by omega⟩ _)
      (hmd _ _ _ _ (Nat.succ_sub_succ_eq_sub d r₀.val) (Nat.succ_sub_succ_eq_sub d u.val) _ _)

private lemma diagToWreath_lhsV_castSucc (d : ℕ) (r : Fin (d + 1))
    (h : Fin (d + 1 - r.castSucc.val) → H) :
    unshearedDiffV k H p d (diagToWreathUnsheared k H p (d + 1) r.castSucc h) =
      (∑ u : Fin (r.val + 1),
        (-1 : k) ^ u.val •
          embedPair k H p d ⟨u.val, by omega⟩ (wDiagElem k p u.val (r.val - u.val))
            (evalBar k H p (d - r.val + 1) (d - u.val)
              (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm)
              (match r.val - u.val with
                | 0 => 0
                | v' + 1 => wBoundaryOp (NeZero.pos p) v'
                    (cubeDiag (NeZero.pos p) (d - r.val + 1) v')))) +
      (∑ u : Fin (r.val + 1),
        (-1 : k) ^ r.val •
          embedPair k H p d ⟨u.val, by omega⟩ (wDiagElem k p u.val (r.val - u.val))
            (evalBar k H p (d - r.val + 1) (d - u.val)
              (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm)
              (∑ i : Fin (d - r.val + 2), zSign i.val •
                faceMap i (cubeDiag (NeZero.pos p) (d - r.val) (r.val - u.val))))) := by
  set a := d - r.val
  have ha : d + 1 - r.castSucc.val = a + 1 := Nat.succ_sub (Nat.le_of_lt_succ r.2)
  let h'' : Fin (a + 1) → H := h ∘ Fin.cast ha.symm
  have hcast_eb : ∀ (u : Fin (r.val + 1)),
      evalBar k H p (d + 1 - r.castSucc.val) (d + 1 - u.val) h
        (cubeDiag (NeZero.pos p) (d + 1 - r.castSucc.val) (r.castSucc.val - u.val)) =
      evalBar k H p (a + 1) (d + 1 - u.val) h''
        (cubeDiag (NeZero.pos p) (a + 1) (r.val - u.val)) := fun u ↦ by
    have hgen : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (f : Fin n₁ → H) (v : ℕ),
        evalBar k H p n₁ (d + 1 - u.val) f (cubeDiag (NeZero.pos p) n₁ v) =
          evalBar k H p n₂ (d + 1 - u.val) (f ∘ Fin.cast hn.symm)
            (cubeDiag (NeZero.pos p) n₂ v) := by
      rintro n _ rfl f v; rfl
    exact hgen (d + 1 - r.castSucc.val) (a + 1) ha h (r.val - u.val)
  unfold diagToWreathUnsheared
  rw [map_sum, ← Finset.sum_add_distrib]
  have hsum_cast : ∑ u : Fin (r.castSucc.val + 1),
        unshearedDiffV k H p d
          (embedPair k H p (d + 1) ⟨u.val, by omega⟩
            (wDiagElem k p u.val (r.castSucc.val - u.val))
            (evalBar k H p (d + 1 - r.castSucc.val) (d + 1 - u.val) h
              (cubeDiag (NeZero.pos p) (d + 1 - r.castSucc.val) (r.castSucc.val - u.val)))) =
      ∑ u : Fin (r.val + 1),
        unshearedDiffV k H p d
          (embedPair k H p (d + 1) (⟨u.val, by omega⟩ : Fin (d + 1)).castSucc
            (wDiagElem k p u.val (r.val - u.val))
            (evalBar k H p (a + 1) (d + 1 - (⟨u.val, by omega⟩ : Fin (d + 1)).castSucc.val) h''
              (cubeDiag (NeZero.pos p) (a + 1) (r.val - u.val)))) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hcast_eb u]; rfl
  rw [hsum_cast]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [unshearedDiffV_embedPair_castSucc, dTensor_cubeDiag (NeZero.pos p) a (r.val - u.val),
    map_add, map_zsmul, ← Int.cast_smul_eq_zsmul k, embedPair_add_right, embedPair_smul_right,
    smul_add, smul_smul]
  congr 1
  have hsign : (-1 : k) ^ u.val * (zSign (r.val - u.val) : k) = (-1 : k) ^ r.val := by
    rw [zSign_cast_eq, ← pow_add, show u.val + (r.val - u.val) = r.val by have := u.isLt; omega]
  rw [hsign]

private lemma diagToWreathF_comm_castSucc (d : ℕ) (r : Fin (d + 1))
    (h : Fin (d + 1 - r.castSucc.val) → H) :
    unshearedDiffH k H p d (diagToWreathUnsheared k H p (d + 1) r.castSucc h) +
      unshearedDiffV k H p d (diagToWreathUnsheared k H p (d + 1) r.castSucc h) =
    Fin.cases (motive := fun n : Fin (d + 2) ↦ (Fin (d + 1 - n.val) → H) →
        UnshearedIdx H p d →₀ k)
      (fun _ ↦ 0)
      (fun r' h' ↦ ∑ u : Fin (r'.val + 1),
        embedPair k H p d ⟨u.val, by omega⟩
          (cycDiagMA k p (perDiffElem k (cycGen p) (r'.val + 1)) *
            wDiagElem k p u.val (r'.val - u.val))
          (evalBar k H p (d - r'.val) (d - u.val)
            (h' ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r'.val).symm)
            (cubeDiag (NeZero.pos p) (d - r'.val) (r'.val - u.val)))) r.castSucc h +
    ∑ u : Fin (r.val + 1),
      (-1 : k) ^ r.val •
        embedPair k H p d ⟨u.val, by omega⟩ (wDiagElem k p u.val (r.val - u.val))
          (evalBar k H p (d - r.val + 1) (d - u.val)
            (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm)
            (∑ i : Fin (d - r.val + 2), zSign i.val •
              faceMap i (cubeDiag (NeZero.pos p) (d - r.val) (r.val - u.val)))) := by
  rw [diagToWreath_lhsH_castSucc, diagToWreath_lhsV_castSucc, ← add_assoc]
  refine congrArg (· + _) ?_
  revert h
  refine Fin.cases ?_ ?_ r
  · intro h
    rw [Fin.cases_zero, zero_add]
    have hrhs0 : Fin.cases (motive := fun n : Fin (d + 2) ↦ (Fin (d + 1 - n.val) → H) →
          UnshearedIdx H p d →₀ k)
        (fun _ ↦ 0)
        (fun r' h' ↦ ∑ u : Fin (r'.val + 1),
          embedPair k H p d ⟨u.val, by omega⟩
            (cycDiagMA k p (perDiffElem k (cycGen p) (r'.val + 1)) *
              wDiagElem k p u.val (r'.val - u.val))
            (evalBar k H p (d - r'.val) (d - u.val)
              (h' ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r'.val).symm)
              (cubeDiag (NeZero.pos p) (d - r'.val) (r'.val - u.val))))
        (0 : Fin (d + 1)).castSucc h = 0 := rfl
    rw [hrhs0, Finset.sum_eq_single (0 : Fin ((0 : Fin (d + 1)).val + 1))]
    · change (-1 : k) ^ 0 • embedPair k H p d ⟨0, by omega⟩ (wDiagElem k p 0 0)
        (evalBar k H p (d - 0 + 1) (d - 0)
          (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ (0 : Fin (d + 1)).2)).symm) 0) = 0
      rw [map_zero, embedPair_zero_right, smul_zero]
    · intro u _ hu; exact absurd (Fin.ext (by have := u.isLt; simp at this ⊢; omega)) hu
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro r₀ h
    rw [Fin.cases_succ]
    have hrhs_s : Fin.cases (motive := fun n : Fin (d + 2) ↦ (Fin (d + 1 - n.val) → H) →
          UnshearedIdx H p d →₀ k)
        (fun _ ↦ 0)
        (fun r' h' ↦ ∑ u : Fin (r'.val + 1),
          embedPair k H p d ⟨u.val, by omega⟩
            (cycDiagMA k p (perDiffElem k (cycGen p) (r'.val + 1)) *
              wDiagElem k p u.val (r'.val - u.val))
            (evalBar k H p (d - r'.val) (d - u.val)
              (h' ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r'.val).symm)
              (cubeDiag (NeZero.pos p) (d - r'.val) (r'.val - u.val))))
        r₀.succ.castSucc h =
        ∑ u : Fin (r₀.val + 1),
          embedPair k H p d ⟨u.val, by omega⟩
            (cycDiagMA k p (perDiffElem k (cycGen p) (r₀.val + 1)) *
              wDiagElem k p u.val (r₀.val - u.val))
            (evalBar k H p (d - r₀.val) (d - u.val)
              (h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r₀.val).symm)
              (cubeDiag (NeZero.pos p) (d - r₀.val) (r₀.val - u.val))) := rfl
    rw [hrhs_s]
    have hsplit : ∑ u : Fin (r₀.succ.val + 1),
          (-1 : k) ^ u.val •
            embedPair k H p d ⟨u.val, by omega⟩ (wDiagElem k p u.val (r₀.succ.val - u.val))
              (evalBar k H p (d - r₀.succ.val + 1) (d - u.val)
                (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r₀.succ.2)).symm)
                (match r₀.succ.val - u.val with
                  | 0 => 0
                  | v' + 1 => wBoundaryOp (NeZero.pos p) v'
                      (cubeDiag (NeZero.pos p) (d - r₀.succ.val + 1) v'))) =
        ∑ u : Fin (r₀.val + 1),
          (-1 : k) ^ u.val •
            embedPair k H p d ⟨u.val, by omega⟩ (wDiagElem k p u.val (r₀.val + 1 - u.val))
              (evalBar k H p (d - (r₀.val + 1) + 1) (d - u.val)
                (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r₀.succ.2)).symm)
                (match r₀.val + 1 - u.val with
                  | 0 => 0
                  | v' + 1 => wBoundaryOp (NeZero.pos p) v'
                      (cubeDiag (NeZero.pos p) (d - (r₀.val + 1) + 1) v'))) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.sub_self]
      rw [map_zero, embedPair_zero_right, smul_zero, add_zero]
      rfl
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsub1 : r₀.val + 1 - u.val = (r₀.val - u.val) + 1 := by have := u.isLt; omega
    have hsub_a : d - (r₀.val + 1) + 1 = d - r₀.val := by have := r₀.isLt; omega
    have hmatch :
        (match r₀.val + 1 - u.val with
          | 0 => (0 : CubeChains (d - (r₀.val + 1) + 1) p)
          | v' + 1 => wBoundaryOp (NeZero.pos p) v'
              (cubeDiag (NeZero.pos p) (d - (r₀.val + 1) + 1) v')) =
        wBoundaryOp (NeZero.pos p) (r₀.val - u.val)
          (cubeDiag (NeZero.pos p) (d - (r₀.val + 1) + 1) (r₀.val - u.val)) := by
      rw [hsub1]
    rw [hmatch, embedPair_wBoundaryOp]
    have heb_eq : evalBar k H p (d - (r₀.val + 1) + 1) (d - u.val)
          (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r₀.succ.2)).symm)
          (cubeDiag (NeZero.pos p) (d - (r₀.val + 1) + 1) (r₀.val - u.val)) =
        evalBar k H p (d - r₀.val) (d - u.val)
          (h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r₀.val).symm)
          (cubeDiag (NeZero.pos p) (d - r₀.val) (r₀.val - u.val)) := by
      have hgen : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (f : Fin n₁ → H),
          evalBar k H p n₁ (d - u.val) f (cubeDiag (NeZero.pos p) n₁ (r₀.val - u.val)) =
            evalBar k H p n₂ (d - u.val) (f ∘ Fin.cast hn.symm)
              (cubeDiag (NeZero.pos p) n₂ (r₀.val - u.val)) := by
        rintro n _ rfl f; rfl
      exact hgen _ _ hsub_a _
    rw [hsub1, heb_eq, ← embedPair_smul_left, ← embedPair_add_left]
    congr 1
    have hb := wDiagElem_boundary k p u.val (r₀.val - u.val)
    rw [show u.val + (r₀.val - u.val) = r₀.val by have := u.isLt; omega] at hb
    exact hb.symm

private lemma diagToWreath_rhsH (d : ℕ) (n : Fin (d + 2)) (h : Fin (d + 1 - n.val) → H) :
    unshearEquiv k H p d ((diagToWreathF k H p d).hom
      ((prodDiffH k (cycGen p) H d).hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1)))) =
      Fin.cases (motive := fun n : Fin (d + 2) ↦ (Fin (d + 1 - n.val) → H) →
          UnshearedIdx H p d →₀ k)
        (fun _ ↦ 0)
        (fun r h' ↦ ∑ u : Fin (r.val + 1),
          embedPair k H p d ⟨u.val, by omega⟩
            (cycDiagMA k p (perDiffElem k (cycGen p) (r.val + 1)) *
              wDiagElem k p u.val (r.val - u.val))
            (evalBar k H p (d - r.val) (d - u.val)
              (h' ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r.val).symm)
              (cubeDiag (NeZero.pos p) (d - r.val) (r.val - u.val)))) n h := by
  revert h
  refine Fin.cases ?_ ?_ n
  · intro h; rw [prodDiffH_single_zero, map_zero, map_zero, Fin.cases_zero]
  · intro r h
    rw [prodDiffH_single_succ, Fin.cases_succ]
    let h₀ := h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r.val).symm
    have hact : ∀ (a : MonoidAlgebra k (Cyc p)),
        unshearEquiv k H p d ((diagToWreathF k H p d).hom
          (Finsupp.single ⟨r, h₀⟩ (inlMA k (Cyc p) H a))) =
        ∑ u : Fin (r.val + 1),
          embedPair k H p d ⟨u.val, by omega⟩
            (cycDiagMA k p a * wDiagElem k p u.val (r.val - u.val))
            (evalBar k H p (d - r.val) (d - u.val) h₀
              (cubeDiag (NeZero.pos p) (d - r.val) (r.val - u.val))) := fun a ↦ by
      induction a using MonoidAlgebra.induction_on with
      | of c =>
        rw [MonoidAlgebra.of_apply, inlMA_single, cycDiagMA_single]
        have hs : Finsupp.single (⟨r, h₀⟩ : ProdIdx H d)
              (MonoidAlgebra.single (c, (1 : H)) (1 : k)) =
            (free k (Cyc p × H) (ProdIdx H d)).ρ (c, (1 : H))
              (Finsupp.single ⟨r, h₀⟩ (MonoidAlgebra.single 1 1)) := by
          simp [Rep.free, Representation.ofMulAction_single]
        rw [hs, Rep.hom_comm_apply,
          ← (unshearEquiv k H p d).symm_apply_apply ((diagToWreathF k H p d).hom _),
          unshearEquiv_diagToWreathF_single]
        change unshearEquiv k H p d
          ((free k (WreathCyc H p) (WreathIdx H p d)).ρ (wreathDiagIncl H p (c, 1))
            ((unshearEquiv k H p d).symm (diagToWreathUnsheared k H p d r h₀))) = _
        unfold diagToWreathUnsheared
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [unshearEquiv_rho_diagIncl_embedPair]
        have h1 : (fun _ : Fin p ↦ (1 : H)) = 1 := rfl
        rw [h1, map_one]; rfl
      | add _ _ h₁ h₂ =>
        simp only [map_add, Finsupp.single_add, add_mul, embedPair_add_left,
          Finset.sum_add_distrib, h₁, h₂]
      | smul _ _ ha =>
        rw [map_smul, ← Finsupp.smul_single, map_smul, map_smul, ha, Finset.smul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_smul, smul_mul_assoc, embedPair_smul_left]
    exact hact (perDiffElem k (cycGen p) (r.val + 1))

private lemma diagToWreath_rhsV (d : ℕ) (n : Fin (d + 2)) (h : Fin (d + 1 - n.val) → H) :
    unshearEquiv k H p d ((diagToWreathF k H p d).hom
      ((prodDiffV k (Cyc p) H d).hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1)))) =
      Fin.lastCases (motive := fun n : Fin (d + 2) ↦ (Fin (d + 1 - n.val) → H) →
          UnshearedIdx H p d →₀ k)
        (fun _ ↦ 0)
        (fun r h' ↦
          let h'' : Fin (d - r.val + 1) → H :=
            h' ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm
          ∑ u : Fin (r.val + 1),
            (-1 : k) ^ r.val •
              embedPair k H p d ⟨u.val, by omega⟩ (wDiagElem k p u.val (r.val - u.val))
                (evalBar k H p (d - r.val + 1) (d - u.val) h''
                  (∑ i : Fin (d - r.val + 2), zSign i.val •
                    faceMap i (cubeDiag (NeZero.pos p) (d - r.val) (r.val - u.val))))) n h := by
  revert h
  refine Fin.lastCases ?_ ?_ n
  · intro h; rw [prodDiffV_single_last, map_zero, map_zero, Fin.lastCases_last]
  · intro r h
    rw [prodDiffV_single_castSucc, Fin.lastCases_castSucc, map_smul, map_smul, map_add,
      map_add, map_sum, map_sum]
    let h'' : Fin (d - r.val + 1) → H :=
      h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm
    have hhead : unshearEquiv k H p d ((diagToWreathF k H p d).hom
          (Finsupp.single ⟨r, fun i ↦ h'' i.succ⟩ (MonoidAlgebra.single (1, h'' 0) 1))) =
        ∑ u : Fin (r.val + 1),
          embedPair k H p d ⟨u.val, by omega⟩ (wDiagElem k p u.val (r.val - u.val))
            (evalBar k H p (d - r.val + 1) (d - u.val) h''
              (faceMap 0 (cubeDiag (NeZero.pos p) (d - r.val) (r.val - u.val)))) := by
      have hs : Finsupp.single (⟨r, fun i ↦ h'' i.succ⟩ : ProdIdx H d)
            (MonoidAlgebra.single ((1 : Cyc p), h'' 0) (1 : k)) =
          (free k (Cyc p × H) (ProdIdx H d)).ρ (1, h'' 0)
            (Finsupp.single ⟨r, fun i ↦ h'' i.succ⟩ (MonoidAlgebra.single 1 1)) := by
        simp [Rep.free, Representation.ofMulAction_single]
      rw [hs, Rep.hom_comm_apply,
        ← (unshearEquiv k H p d).symm_apply_apply ((diagToWreathF k H p d).hom _),
        unshearEquiv_diagToWreathF_single]
      change unshearEquiv k H p d
        ((free k (WreathCyc H p) (WreathIdx H p d)).ρ (wreathDiagIncl H p (1, h'' 0))
          ((unshearEquiv k H p d).symm
            (diagToWreathUnsheared k H p d r (fun i ↦ h'' i.succ)))) = _
      unfold diagToWreathUnsheared
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [unshearEquiv_rho_diagIncl_embedPair, single_one_pair, one_mul, evalBar_faceMap_zero]
    have htail : ∑ j : Fin (d - r.val + 1),
          unshearEquiv k H p d ((diagToWreathF k H p d).hom
            (Finsupp.single ⟨r, j.contractNth (· * ·) h''⟩
              (MonoidAlgebra.single (1, 1) ((-1 : k) ^ (j.val + 1))))) =
        ∑ u : Fin (r.val + 1),
          ∑ j : Fin (d - r.val + 1),
            embedPair k H p d ⟨u.val, by omega⟩ (wDiagElem k p u.val (r.val - u.val))
              (evalBar k H p (d - r.val + 1) (d - u.val) h''
                (zSign (j.val + 1) •
                  faceMap j.succ (cubeDiag (NeZero.pos p) (d - r.val) (r.val - u.val)))) := by
      have hterm : ∀ j : Fin (d - r.val + 1),
          unshearEquiv k H p d ((diagToWreathF k H p d).hom
            (Finsupp.single ⟨r, j.contractNth (· * ·) h''⟩
              (MonoidAlgebra.single (1, 1) ((-1 : k) ^ (j.val + 1))))) =
          ∑ u : Fin (r.val + 1),
            embedPair k H p d ⟨u.val, by omega⟩ (wDiagElem k p u.val (r.val - u.val))
              (evalBar k H p (d - r.val + 1) (d - u.val) h''
                (zSign (j.val + 1) •
                  faceMap j.succ (cubeDiag (NeZero.pos p) (d - r.val) (r.val - u.val)))) :=
        fun j ↦ by
          have hsc : Finsupp.single (⟨r, j.contractNth (· * ·) h''⟩ : ProdIdx H d)
                (MonoidAlgebra.single ((1 : Cyc p), (1 : H)) ((-1 : k) ^ (j.val + 1))) =
              (-1 : k) ^ (j.val + 1) • Finsupp.single ⟨r, j.contractNth (· * ·) h''⟩
                (MonoidAlgebra.single (1 : Cyc p × H) 1) := by
            rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]; rfl
          rw [hsc, map_smul, map_smul, unshearEquiv_diagToWreathF_single]
          unfold diagToWreathUnsheared
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul k, zSign_cast_eq,
            embedPair_smul_right, evalBar_faceMap_succ]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_comm]
    rw [hhead, htail, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    conv_rhs =>
      rw [Fin.sum_univ_succ, Fin.val_zero, zSign_zero, one_smul, map_add, map_sum,
        embedPair_add_right, embedPair_sum_right]
    rfl

/-- Exact chain-map commutativity of `diagToWreathF` (`\label{thm:sct-wdm-diagmap}`). -/
theorem diagToWreathF_comm (d : ℕ) :
    diagToWreathF k H p (d + 1) ≫
        (Rep.resFunctor (wreathDiagIncl H p)).map (wreathDiff k H p d) =
      prodDiff k (cycGen p) H d ≫ diagToWreathF k H p d := by
  refine free_ext _ _ _ _ _ fun ⟨n, h⟩ ↦ ?_
  apply (unshearEquiv k H p d).injective
  rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply]
  change unshearEquiv k H p d ((wreathDiff k H p d).hom ((diagToWreathF k H p (d + 1)).hom
      (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1)))) =
    unshearEquiv k H p d ((diagToWreathF k H p d).hom ((prodDiff k (cycGen p) H d).hom
      (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))))
  rw [wreathDiff_eq_add, Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply,
    map_add, unshearEquiv_wreathDiffH, unshearEquiv_wreathDiffV, unshearEquiv_diagToWreathF_single,
    prodDiff_eq_add, Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply,
    map_add, map_add, diagToWreath_rhsH, diagToWreath_rhsV]
  revert h
  refine Fin.lastCases ?_ ?_ n
  · intro h
    simpa only [Fin.lastCases_last] using diagToWreathF_comm_last k H p d h
  · intro r h
    simpa only [Fin.lastCases_castSucc] using diagToWreathF_comm_castSucc k H p d r h

/-- **Equivariant diagonal chain map `P_•(C_p) ⊗ B_•(H) ⟶ Res(wreathDiagIncl)(W_• ⊗ B_•(H)^{⊗ p})`**
(`\label{thm:sct-wdm-diagmap}`). -/
@[expose] def diagToWreath :
    (cyclicProdResolution k (cycGen p) (cycGen_mem_zpowers p) H).complex ⟶
      ((Rep.resFunctor (wreathDiagIncl H p)).mapHomologicalComplex _).obj
        (wreathResolution k H p).complex where
  f := diagToWreathF k H p
  comm' := by
    rintro i j rfl
    rw [cyclicProdResolution_complex_d, Functor.mapHomologicalComplex_obj_d,
      wreathResolution_complex_d]
    exact diagToWreathF_comm k H p j

/-- `diagToWreath` preserves the degree-`0` augmentation over `𝟙 k`
(`\label{thm:sct-wdm-diagmap}`). -/
theorem diagToWreath_f_zero_comp_π :
    (diagToWreath k H p).f 0 ≫
        (Rep.resFunctor (wreathDiagIncl H p)).map ((wreathResolution k H p).π.f 0) =
      (cyclicProdResolution k (cycGen p) (cycGen_mem_zpowers p) H).π.f 0 := by
  rw [wreathResolution_π_f_zero, cyclicProdResolution_π_f_zero]
  change diagToWreathF k H p 0 ≫ (Rep.resFunctor (wreathDiagIncl H p)).map (wreathAug k H p) =
    cyclicProdAug k (Cyc p) H
  refine free_ext _ _ _ _ _ fun ⟨n, h⟩ ↦ ?_
  obtain rfl : n = 0 := Fin.eq_zero n
  change (wreathAug k H p).hom ((diagToWreathF k H p 0).hom
      (Finsupp.single ⟨0, h⟩ (MonoidAlgebra.single 1 1))) =
    (cyclicProdAug k (Cyc p) H).hom (Finsupp.single ⟨0, h⟩ (MonoidAlgebra.single 1 1))
  rw [cyclicProdAug_single_one]
  have hu : diagToWreathUnsheared k H p 0 0 h =
      Finsupp.single ⟨0, 1, 1, emptyTensorBar H p⟩ 1 := by
    unfold diagToWreathUnsheared
    rw [Finset.sum_eq_single (0 : Fin ((0 : Fin 1).val + 1))]
    · simp only [Fin.val_zero, Nat.sub_zero, wDiagElem_zero_left,
        embedPair_single, one_smul, cubeDiag_zero_zero]
      rw [evalBar_single]
      have htot : totDeg (baseVertexTuple 0 p) = 0 := by
        simp [totDeg_eq, baseVertexTuple_apply, neDeg_neSingleton]
      rw [dite_eq_left_of_eq_true (eq_true htot), Int.cast_one, cycShiftBar_single,
        embedUnsheared_single, cycActBar_one, cycActSign_one, Int.cast_one, mul_one]
      refine congrArg (fun idx ↦ Finsupp.single idx (1 : k))
        (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext ?_ (eq_emptyTensorBar _)))))
      funext i
      simp only [evalBarHead_apply, evalBarFaceHead_eq, Pi.one_apply]
      have h0v : (faceEmb (baseVertexTuple 0 p ((1 : Cyc p)⁻¹ • i)) 0).val = 0 := by
        have := (faceEmb (baseVertexTuple 0 p ((1 : Cyc p)⁻¹ • i)) 0).isLt; omega
      rw [h0v, prefixProd_zero]
    · intro u _ hu; exact absurd (Fin.ext (by have := u.isLt; simp at this; omega)) hu
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hd0 : (diagToWreathF k H p 0).hom (Finsupp.single ⟨0, h⟩ (MonoidAlgebra.single 1 1)) =
      Finsupp.single ⟨0, emptyTensorBar H p⟩ (MonoidAlgebra.single 1 1) := by
    apply (unshearEquiv k H p 0).injective
    rw [unshearEquiv_diagToWreathF_single, hu, unshearEquiv_single, one_mul,
      show (1 : WreathCyc H p).right = 1 from rfl, show (1 : WreathCyc H p).left = 1 from rfl,
      cycActBar_one, cycActSign_one, Int.cast_one]
  rw [hd0, wreathAug_single_one]

end DiagChainMap

/-! ### Section 3: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `WreathDiagMap`:
`diagToWreath` preserves the degree-`0` augmentation for `(H, p, k) = (Cyc 2, 2, ZMod 2)` and
`(Cyc 3, 3, ZMod 3)`. -/
theorem ground_and_sharpness_wreathDiagMap :
    (diagToWreath (ZMod 2) (Cyc 2) 2).f 0 ≫
        (Rep.resFunctor (wreathDiagIncl (Cyc 2) 2)).map
          ((wreathResolution (ZMod 2) (Cyc 2) 2).π.f 0) =
      (cyclicProdResolution (ZMod 2) (cycGen 2) (cycGen_mem_zpowers 2) (Cyc 2)).π.f 0 ∧
    (diagToWreath (ZMod 3) (Cyc 3) 3).f 0 ≫
        (Rep.resFunctor (wreathDiagIncl (Cyc 3) 3)).map
          ((wreathResolution (ZMod 3) (Cyc 3) 3).π.f 0) =
      (cyclicProdResolution (ZMod 3) (cycGen 3) (cycGen_mem_zpowers 3) (Cyc 3)).π.f 0 :=
  ⟨diagToWreath_f_zero_comp_π (ZMod 2) (Cyc 2) 2,
    diagToWreath_f_zero_comp_π (ZMod 3) (Cyc 3) 3⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathDiagMap
