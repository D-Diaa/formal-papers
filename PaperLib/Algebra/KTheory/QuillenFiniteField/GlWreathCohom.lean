/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathDiag
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathProj
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective Resolutions and Equivariant Chain Maps for Cyclic Wreath Products

Building on `GlWreathProj` and `GlWreathDiag`, this module instantiates the projective resolutions
of `G`, `B = (ZMod ℓ → G)`, `W = G ≀ C_ℓ`, and `D = G × C_ℓ` together with the augmentation-
preserving equivariant chain maps computing `res_B^W`, `(f ≀ id)^*`, and `res_D^W`:

1. **The Four Resolutions**: `normBarResolution`, `normBarPowResolution`, `wreathResolution`,
   and `diagProdResolution`.
2. **Equivariant Chain Maps**: `wreathBaseInclChainMap`, `wreathMapChainMap`, and
   `wreathDiagChainMap` (built from Brown's 4-case diagonal on `R` and `normBarSteenrod`),
   with exact augmentation preservation (`*_aug`).

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Math. Studies **50**,
  Princeton Univ. Press, 1962, Ch. VII.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped BigOperators MonoidAlgebra

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 3. The Four Projective Resolutions (`G`, `B`, `W`, `D`) and Chain Maps -/

section WreathResolutions
variable (k : Type) [CommRing k]
/-- Base inclusion `B = (ZMod ℓ → G) ↪ G ≀ C_ℓ`. -/
abbrev wreathBaseIncl (G : Type) [Group G] (ℓ : ℕ) : (ZMod ℓ → G) →* CyclicWreath G ℓ :=
  SemidirectProduct.inl
@[simp] theorem wreathBaseIncl_left (G : Type) [Group G] (ℓ : ℕ) (f : ZMod ℓ → G) :
    (wreathBaseIncl G ℓ f).left = f := rfl
@[simp] theorem wreathBaseIncl_right (G : Type) [Group G] (ℓ : ℕ) (f : ZMod ℓ → G) :
    (wreathBaseIncl G ℓ f).right = 1 := rfl
theorem wreathBaseIncl_eq (G : Type) [Group G] (ℓ : ℕ) :
    wreathBaseIncl G ℓ = SemidirectProduct.inl := rfl
/-- Functorial wreath map `f ≀ id : G ≀ C_ℓ →* H ≀ C_ℓ`. -/
@[expose] def wreathMap {G H : Type} [Group G] [Group H] (ℓ : ℕ) (f : G →* H) :
    CyclicWreath G ℓ →* CyclicWreath H ℓ where
  toFun w := ⟨fun i ↦ f (w.left i), w.right⟩
  map_one' := SemidirectProduct.ext (funext fun _ ↦ map_one f) rfl
  map_mul' w₁ w₂ := SemidirectProduct.ext (funext fun i ↦ by simp [map_mul]) rfl
/-- Rooted non-degenerate tuples `(1, g_1, …, g_m)` forming a `G`-basis of `(NormBar k G)_m`. -/
abbrev RootedNonDeg (G : Type) [Group G] (m : ℕ) : Type := { x : NonDegTuple G m // x.1 0 = 1 }
/-- Left `G`-representation on `(NormBar k G)_m`. -/
@[expose] def normBarRep (G : Type) [Group G] (m : ℕ) :
    Representation k G (NonDegTuple G m →₀ k) where
  toFun g := (normBarMulLeftHom k G g).toLin m
  map_one' := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, one_apply_eq_self]
    rw [BasisHom.toLin_single, one_smul]
    change Finsupp.single (x.mulLeft 1) (1 : k) = Finsupp.single x 1
    congr 1; apply Subtype.ext; funext i; exact one_mul _
  map_mul' g₁ g₂ := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp]
    rw [BasisHom.toLin_single, BasisHom.toLin_single, one_smul, one_smul]
    change Finsupp.single (x.mulLeft (g₁ * g₂)) (1 : k) =
      (normBarMulLeftHom k G g₁).toLin m (Finsupp.single (x.mulLeft g₂) (1 : k))
    rw [BasisHom.toLin_single, one_smul]
    congr 1; apply Subtype.ext; funext i; exact mul_assoc _ _ _
/-- Projective resolution of `Rep.trivial k G k` given by the normalized bar complex. -/
@[expose] def normBarResolution (G : Type) [Group G] : ProjectiveResolution (Rep.trivial k G k) :=
  basisProjectiveResolution (NormBar k G) (normBarContraction k G) (normBarRep k G)
    (fun n g z ↦ (normBarMulLeftHom k G g).diffLin_toLin n z)
    (fun g z ↦ by
      induction z using Finsupp.induction_linear with
      | zero => simp | add u v hu hv => simp [hu, hv]
      | single x c =>
        change (normBarContraction k G).augLin ((normBarMulLeftHom k G g).toLin 0
          (Finsupp.single x c)) = _
        rw [BasisHom.toLin_single, map_smul]
        change c • (normBarContraction k G).augLin (Finsupp.single (x.mulLeft g) 1) = _
        rw [BasisContraction.augLin_single, BasisContraction.augLin_single]; simp)
    (fun m ↦ projective_of_signedOrbitEquiv (normBarRep k G m)
      { toFun := fun (p : G × RootedNonDeg G m) ↦ p.2.1.mulLeft p.1
        invFun := fun x ↦ (x.1 0, ⟨x.mulLeft (x.1 0)⁻¹, by
          change (x.1 0)⁻¹ * x.1 0 = 1; exact inv_mul_cancel _⟩)
        left_inv := fun ⟨g, ⟨x₀, hx₀⟩⟩ ↦ by
          refine Prod.ext (by change g * x₀.1 0 = g; rw [hx₀, mul_one])
            (Subtype.ext (Subtype.ext ?_))
          funext i; change (g * x₀.1 0)⁻¹ * (g * x₀.1 i) = x₀.1 i
          rw [hx₀, mul_one, inv_mul_cancel_left]
        right_inv := fun x ↦ by
          apply Subtype.ext; funext i; change x.1 0 * ((x.1 0)⁻¹ * x.1 i) = x.1 i
          exact mul_inv_cancel_left _ _ }
      (fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun g₁ g₂ r ↦ by
        simp only [one_zsmul]
        change (normBarMulLeftHom k G g₁).toLin m (Finsupp.single (r.1.mulLeft g₂) 1) =
          Finsupp.single (r.1.mulLeft (g₁ * g₂)) 1
        rw [BasisHom.toLin_single, one_smul]
        change Finsupp.single ((r.1.mulLeft g₂).mulLeft g₁) 1 = _
        congr 1; apply Subtype.ext; funext i; exact (mul_assoc _ _ _).symm))
@[simp] theorem normBarResolution_d (G : Type) [Group G] (n : ℕ) :
    (normBarResolution k G).complex.d (n + 1) n =
      Rep.ofHom (X := Rep.of (normBarRep k G (n + 1))) (Y := Rep.of (normBarRep k G n))
        ⟨(NormBar k G).diffLin n, fun g ↦ LinearMap.ext fun z ↦ by
          change (NormBar k G).diffLin n ((normBarMulLeftHom k G g).toLin (n + 1) z) =
            (normBarMulLeftHom k G g).toLin n ((NormBar k G).diffLin n z)
          exact (normBarMulLeftHom k G g).diffLin_toLin n z⟩ := by
  unfold normBarResolution; exact basisProjectiveResolution_complex_d _ _ _ _ _ _ n
/-- Functorial `BasisHom (NormBar k G) (NormBar k H)` induced by `f : G →* H`. -/
@[expose] def normBarMapHom {G H : Type} [Group G] [Group H] (f : G →* H) :
    BasisHom (NormBar k G) (NormBar k H) where
  map _ x := by
    classical
    exact if h : IsNonDeg (f ∘ x.1) then Finsupp.single ⟨f ∘ x.1, h⟩ (1 : k) else 0
  comm m x := by
    classical
    have hcomp : ∀ y : Fin (m + 2) → G,
        (if h : IsNonDeg (f ∘ y) then normBarDiff k H m ⟨f ∘ y, h⟩ else 0) =
        ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
          if h : IsNonDeg (f ∘ (y ∘ j.succAbove)) then
            Finsupp.single ⟨f ∘ (y ∘ j.succAbove), h⟩ (1 : k) else 0 := fun y ↦ by
      by_cases h : IsNonDeg (f ∘ y)
      · rw [dite_eq_left h]; rfl
      · rw [dite_eq_right h]; exact (normBar_degen_diff_zero k (f ∘ y) h).symm
    change (NormBar k H).diffLin m
        (if h : IsNonDeg (f ∘ x.1) then Finsupp.single ⟨f ∘ x.1, h⟩ (1 : k) else 0) =
      (Finsupp.linearCombination k fun y : NonDegTuple G m ↦
          if h : IsNonDeg (f ∘ y.1) then Finsupp.single ⟨f ∘ y.1, h⟩ (1 : k) else 0)
        (normBarDiff k G m x)
    rw [normBarDiff_eq, map_sum]
    have hL : (NormBar k H).diffLin m (if h : IsNonDeg (f ∘ x.1) then
        Finsupp.single ⟨f ∘ x.1, h⟩ (1 : k) else 0) =
        if h : IsNonDeg (f ∘ x.1) then normBarDiff k H m ⟨f ∘ x.1, h⟩ else 0 := by
      split_ifs with h
      · rw [BasisComplex.diffLin_single, one_smul]
      · rw [map_zero]
    rw [hL, hcomp x.1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul]; congr 1
    by_cases h1 : IsNonDeg (x.1 ∘ j.succAbove)
    · rw [dite_eq_left h1, Finsupp.linearCombination_single, one_smul]
    · have h2 : ¬ IsNonDeg (f ∘ (x.1 ∘ j.succAbove)) := fun h ↦
        h1 fun i heq ↦ h i (congrArg f heq)
      rw [dite_eq_right h1, dite_eq_right h2, map_zero]
theorem normBarMapHom_map {G H : Type} [Group G] [Group H] (f : G →* H) (m : ℕ)
    (x : NonDegTuple G m) [Decidable (IsNonDeg (f ∘ x.1))] :
    (normBarMapHom k f).map m x =
      if h : IsNonDeg (f ∘ x.1) then Finsupp.single ⟨f ∘ x.1, h⟩ (1 : k) else 0 := by
  unfold normBarMapHom; dsimp only
  by_cases h : IsNonDeg (f ∘ x.1) <;> simp [h]
/-- Coordinatewise base multiplication `b • x` on `PowCell (NonDegTuple G) ℓ n`. -/
@[expose] def PowCell.mulBase {G : Type} [Group G] {ℓ n : ℕ} [NeZero ℓ]
    (b : ZMod ℓ → G) (x : PowCell (NonDegTuple G) ℓ n) : PowCell (NonDegTuple G) ℓ n :=
  ⟨fun i ↦ ⟨(x.val i).1, (x.val i).2.mulLeft (b i)⟩, x.sum_deg⟩
@[simp] theorem PowCell.mulBase_val {G : Type} [Group G] {ℓ n : ℕ} [NeZero ℓ]
    (b : ZMod ℓ → G) (x : PowCell (NonDegTuple G) ℓ n) (i : ZMod ℓ) :
    (x.mulBase b).val i = ⟨(x.val i).1, (x.val i).2.mulLeft (b i)⟩ := rfl
@[simp]
theorem PowCell.mulBase_deg {G : Type} [Group G] {ℓ n : ℕ} [NeZero ℓ]
    (b : ZMod ℓ → G) (x : PowCell (NonDegTuple G) ℓ n) :
    (x.mulBase b).deg = x.deg := rfl
theorem PowCell.mulBase_one {G : Type} [Group G] {ℓ n : ℕ} [NeZero ℓ]
    (x : PowCell (NonDegTuple G) ℓ n) : x.mulBase 1 = x := by
  apply PowCell.ext; funext i; refine Sigma.ext rfl (heq_of_eq ?_)
  apply Subtype.ext; funext j; exact one_mul _
theorem PowCell.mulBase_mul {G : Type} [Group G] {ℓ n : ℕ} [NeZero ℓ]
    (b₁ b₂ : ZMod ℓ → G) (x : PowCell (NonDegTuple G) ℓ n) :
    (x.mulBase b₂).mulBase b₁ = x.mulBase (b₁ * b₂) := by
  apply PowCell.ext; funext i; refine Sigma.ext rfl (heq_of_eq ?_)
  apply Subtype.ext; funext j; exact (mul_assoc _ _ _).symm
theorem PowCell.shift_mulBase {G : Type} [Group G] {ℓ n : ℕ} [NeZero ℓ]
    (σ : Equiv.Perm (ZMod ℓ)) (b : ZMod ℓ → G) (x : PowCell (NonDegTuple G) ℓ n) :
    (x.mulBase b).shift σ = (x.shift σ).mulBase (fun i ↦ b (σ⁻¹ i)) := by
  apply PowCell.ext; funext i; rfl
/-- Linear base-multiplication operator on `((NormBar k G).pow ℓ)_n`. -/
@[expose] def powMulBaseLin (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ → G) (n : ℕ) :
    (((NormBar k G).pow ℓ).B n →₀ k) →ₗ[k] (((NormBar k G).pow ℓ).B n →₀ k) :=
  Finsupp.linearCombination k fun x ↦ Finsupp.single (x.mulBase b) (1 : k)
@[simp]
theorem powMulBaseLin_single {G : Type} [Group G] {ℓ : ℕ} [NeZero ℓ] (b : ZMod ℓ → G) (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ n) (c : k) :
    powMulBaseLin k G ℓ b n (Finsupp.single x c) = Finsupp.single (x.mulBase b) c := by
  rw [powMulBaseLin, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
theorem powMulBaseLin_comm_diff {G : Type} [Group G] (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ → G) (n : ℕ)
    (z : ((NormBar k G).pow ℓ).B (n + 1) →₀ k) :
    ((NormBar k G).pow ℓ).diffLin n (powMulBaseLin k G ℓ b (n + 1) z) =
      powMulBaseLin k G ℓ b n (((NormBar k G).pow ℓ).diffLin n z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x c =>
    rw [powMulBaseLin_single, BasisComplex.diffLin_single, BasisComplex.diffLin_single,
      map_smul]
    congr 1
    change (NormBar k G).powDiff ℓ n (x.mulBase b) =
      powMulBaseLin k G ℓ b n ((NormBar k G).powDiff ℓ n x)
    simp_rw [BasisComplex.powDiff_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < (x.val i).1
    · have hi' : 0 < ((x.mulBase b).val i).1 := hi
      simp only [hi, hi', ↓reduceDIte, PowCell.mulBase_deg, map_zsmul]
      congr 1
      simp_rw [powReplace_eq]
      rw [map_finsuppSum]
      have hdiff_mul : normBarDiff k G (((x.mulBase b).val i).1 - 1)
          ((Nat.sub_add_cancel hi').symm ▸ ((x.mulBase b).val i).2) =
          (normBarMulLeftHom k G (b i)).toLin ((x.val i).1 - 1)
            (normBarDiff k G ((x.val i).1 - 1)
              ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)) := by
        have hstep : ∀ (d : ℕ) (hd : 0 < d) (v : NonDegTuple G d),
            normBarDiff k G (d - 1) ((Nat.sub_add_cancel hd).symm ▸ v.mulLeft (b i)) =
            (normBarMulLeftHom k G (b i)).toLin (d - 1)
              (normBarDiff k G (d - 1) ((Nat.sub_add_cancel hd).symm ▸ v)) := by
          intro d hd v
          obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
          have hc' := (normBarMulLeftHom k G (b i)).comm m v
          change (NormBar k G).diffLin m (Finsupp.single (v.mulLeft (b i)) 1) = _ at hc'
          rw [BasisComplex.diffLin_single, one_smul] at hc'
          exact hc'
        exact hstep (x.val i).1 hi (x.val i).2
      rw [hdiff_mul]
      have hupd : ∀ (z : PowCell (NonDegTuple G) ℓ (n + 1)) (_hz : 0 < (z.val i).1)
          (y : NonDegTuple G ((z.val i).1 - 1)),
          ∑ j : ZMod ℓ, (Function.update z.val i ⟨(z.val i).1 - 1, y⟩ j).1 = n := fun z hz y ↦ by
        have h1 : (∑ j : ZMod ℓ, (Function.update z.val i ⟨(z.val i).1 - 1, y⟩ j).1) + 1 =
            ∑ j : ZMod ℓ, (z.val j).1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j ↦ (z.val j).1) (Finset.mem_univ i),
            Function.update_self, add_right_comm, Nat.sub_add_cancel hz]
          congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [z.sum_deg] at h1; omega
      have hlin : ∀ (u : NonDegTuple G ((x.val i).1 - 1) →₀ k),
          ((normBarMulLeftHom k G (b i)).toLin ((x.val i).1 - 1) u).sum (fun y c' ↦
            Finsupp.single ((x.mulBase b).update i ⟨(x.val i).1 - 1, y⟩
              (hupd (x.mulBase b) hi' y)) c') =
          u.sum fun y c' ↦
            powMulBaseLin k G ℓ b n (Finsupp.single (x.update i ⟨(x.val i).1 - 1, y⟩
              (hupd x hi y)) c') := by
        intro u
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add u₁ u₂ hu₁ hu₂ =>
          rw [map_add, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
            hu₁, hu₂,
            Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add])]
        | single y c' =>
          rw [BasisHom.toLin_single, Finsupp.sum_single_index (by simp), powMulBaseLin_single]
          change (c' • Finsupp.single (y.mulLeft (b i)) (1 : k)).sum _ = _
          rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
          congr 1; apply PowCell.ext; funext j
          change Function.update (x.mulBase b).val i ⟨(x.val i).1 - 1, y.mulLeft (b i)⟩ j =
            (fun s : Σ d, NonDegTuple G d ↦ (⟨s.1, s.2.mulLeft (b j)⟩ : Σ d, NonDegTuple G d))
              (Function.update x.val i ⟨(x.val i).1 - 1, y⟩ j)
          by_cases hj : j = i
          · subst hj; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl
      exact hlin _
    · simp [hi]
theorem powMulBaseLin_const_eq_powHom {G : Type} [Group G] (ℓ : ℕ) [NeZero ℓ] (g : G) (n : ℕ)
    (z : ((NormBar k G).pow ℓ).B n →₀ k) :
    powMulBaseLin k G ℓ (fun _ ↦ g) n z =
      ((normBarMulLeftHom k G g).pow ℓ).toLin n z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x c =>
    rw [powMulBaseLin_single, BasisHom.toLin_single]
    change Finsupp.single (x.mulBase (fun _ ↦ g)) c =
      c • powTensor x.deg x.sum_deg (fun i ↦ Finsupp.single ((x.val i).2.mulLeft g) (1 : k))
    rw [powTensor_single, Finset.prod_const_one, Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1
/-- Base group `B = ZMod ℓ → G` representation on `((NormBar k G).pow ℓ)_n`. -/
@[expose] def normBarPowRep (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    Representation k (ZMod ℓ → G) (((NormBar k G).pow ℓ).B n →₀ k) where
  toFun b := powMulBaseLin k G ℓ b n
  map_one' := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, one_apply_eq_self]
    rw [powMulBaseLin_single, PowCell.mulBase_one]
  map_mul' b₁ b₂ := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp]
    rw [powMulBaseLin_single, powMulBaseLin_single, powMulBaseLin_single, PowCell.mulBase_mul]
/-- Projective resolution of `Rep.trivial k (ZMod ℓ → G) k` given by `(NormBar k G).pow ℓ`. -/
@[expose] def normBarPowResolution (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    ProjectiveResolution (Rep.trivial k (ZMod ℓ → G) k) :=
  basisProjectiveResolution ((NormBar k G).pow ℓ) ((normBarContraction k G).pow ℓ)
    (normBarPowRep k G ℓ)
    (fun n b z ↦ powMulBaseLin_comm_diff k ℓ b n z)
    (fun b z ↦ by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single x c =>
        change ((normBarContraction k G).pow ℓ).augLin (powMulBaseLin k G ℓ b 0
          (Finsupp.single x c)) = _
        rw [powMulBaseLin_single, BasisContraction.augLin_single, BasisContraction.augLin_single]
        simp)
    (fun n ↦ projective_of_signedOrbitEquiv (normBarPowRep k G ℓ n)
      { toFun := fun (p : (ZMod ℓ → G) ×
            { x : PowCell (NonDegTuple G) ℓ n // ∀ i, (x.val i).2.1 0 = 1 }) ↦ p.2.1.mulBase p.1
        invFun := fun x ↦ (fun i ↦ (x.val i).2.1 0,
          ⟨x.mulBase (fun i ↦ ((x.val i).2.1 0)⁻¹), fun i ↦ by
            change ((x.val i).2.1 0)⁻¹ * (x.val i).2.1 0 = 1; exact inv_mul_cancel _⟩)
        left_inv := fun ⟨b, x₀, hx₀⟩ ↦ by
          refine Prod.ext (funext fun i ↦ by
              change b i * (x₀.val i).2.1 0 = b i; rw [hx₀ i, mul_one])
            (Subtype.ext (PowCell.ext (funext fun i ↦ ?_)))
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦ ?_)))
          change (b i * (x₀.val i).2.1 0)⁻¹ * (b i * (x₀.val i).2.1 j) = (x₀.val i).2.1 j
          rw [hx₀ i, mul_one, inv_mul_cancel_left]
        right_inv := fun x ↦ by
          apply PowCell.ext; funext i
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦ ?_)))
          change (x.val i).2.1 0 * (((x.val i).2.1 0)⁻¹ * (x.val i).2.1 j) = (x.val i).2.1 j
          exact mul_inv_cancel_left _ _ }
      (fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun b₁ b₂ r ↦ by
        simp only [one_zsmul]
        change powMulBaseLin k G ℓ b₁ n (Finsupp.single (r.1.mulBase b₂) 1) =
          Finsupp.single (r.1.mulBase (b₁ * b₂)) 1
        rw [powMulBaseLin_single, PowCell.mulBase_mul]))
@[simp] theorem normBarPowResolution_d (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    (normBarPowResolution k G ℓ).complex.d (n + 1) n =
      Rep.ofHom (X := Rep.of (normBarPowRep k G ℓ (n + 1))) (Y := Rep.of (normBarPowRep k G ℓ n))
        ⟨((NormBar k G).pow ℓ).diffLin n, fun b ↦ LinearMap.ext fun z ↦ by
          change ((NormBar k G).pow ℓ).diffLin n (powMulBaseLin k G ℓ b (n + 1) z) =
            powMulBaseLin k G ℓ b n (((NormBar k G).pow ℓ).diffLin n z)
          exact powMulBaseLin_comm_diff k ℓ b n z⟩ := by
  unfold normBarPowResolution; exact basisProjectiveResolution_complex_d _ _ _ _ _ _ n
/-- Wreath-group representation of `W = CyclicWreath G ℓ` on
`CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ`. -/
@[expose] def wreathRep (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    Representation k (CyclicWreath G ℓ)
      ((CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).B n →₀ k) where
  toFun w := Finsupp.linearCombination k fun b ↦
    koszulSign (cyclicShiftPerm w.right) b.2.2.deg •
      Finsupp.single ⟨b.1, (w.right * b.2.1,
        (b.2.2.shift (cyclicShiftPerm w.right)).mulBase w.left)⟩ (1 : k)
  map_one' := by
    refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, one_apply_eq_self]
    rw [Finsupp.linearCombination_single, one_smul]
    change koszulSign (cyclicShiftPerm (1 : CyclicGrp ℓ)) b.2.2.deg •
      Finsupp.single (⟨b.1, (1 * b.2.1, (b.2.2.shift (cyclicShiftPerm 1)).mulBase 1)⟩ :
        CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) (1 : k) = _
    rw [cyclicShiftPerm_one, koszulSign_one, one_zsmul, one_mul, PowCell.shift_one,
      PowCell.mulBase_one]
  map_mul' w₁ w₂ := by
    refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp]
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
      map_zsmul, Finsupp.linearCombination_single, one_smul, ← mul_zsmul]
    have hdeg : ((b.2.2.shift (cyclicShiftPerm w₂.right)).mulBase w₂.left).deg =
        b.2.2.deg ∘ (cyclicShiftPerm w₂.right).symm := rfl
    rw [hdeg, mul_comm (koszulSign _ b.2.2.deg), ← koszulSign_mul, ← cyclicShiftPerm_mul]
    congr 1; congr 1
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (mul_assoc w₁.right w₂.right b.2.1) ?_))
    dsimp only
    rw [PowCell.shift_mulBase, ← PowCell.shift_mul, PowCell.mulBase_mul, ← cyclicShiftPerm_mul]
    congr 1
@[simp]
theorem wreathRep_single {G : Type} [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (w : CyclicWreath G ℓ) (b : CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) (c : k) :
    wreathRep k G ℓ n w (Finsupp.single b c) =
      c • koszulSign (cyclicShiftPerm w.right) b.2.2.deg •
        Finsupp.single ⟨b.1, (w.right * b.2.1,
          (b.2.2.shift (cyclicShiftPerm w.right)).mulBase w.left)⟩ (1 : k) := by
  change Finsupp.linearCombination k _ (Finsupp.single b c) = _
  rw [Finsupp.linearCombination_single]
theorem wreathRep_comm_diff {G : Type} [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (w : CyclicWreath G ℓ) (z : (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).B (n + 1) →₀ k) :
    (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin n (wreathRep k G ℓ (n + 1) w z) =
      wreathRep k G ℓ n w ((CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin n z) := by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single b c =>
        rcases b with ⟨s, q', x⟩
        rw [wreathRep_single, BasisComplex.diffLin_single, map_smul, map_zsmul, map_smul]
        congr 1
        rw [BasisComplex.diffLin_single, one_smul]
        change koszulSign (cyclicShiftPerm w.right) x.deg •
            (cyclicTensorHoriz ((NormBar k G).pow ℓ) ℓ n _ +
              cyclicTensorVert ((NormBar k G).pow ℓ) ℓ n _) =
          wreathRep k G ℓ n w (cyclicTensorHoriz ((NormBar k G).pow ℓ) ℓ n ⟨s, (q', x)⟩ +
            cyclicTensorVert ((NormBar k G).pow ℓ) ℓ n ⟨s, (q', x)⟩)
        rw [smul_add, map_add]
        congr 1
        · simp_rw [cyclicTensorHoriz_eq]
          by_cases hs : 0 < s.val
          · rw [dite_eq_left hs, dite_eq_left hs]
            have hdeg_cast : ∀ (m : ℕ) (h : n + 1 - s.val = m)
                (y : PowCell (NonDegTuple G) ℓ (n + 1 - s.val)),
                (h ▸ y : PowCell (NonDegTuple G) ℓ m).deg = y.deg := by
              rintro _ rfl _; rfl
            have hshift_cast : ∀ (m : ℕ) (h : n + 1 - s.val = m)
                (y : PowCell (NonDegTuple G) ℓ (n + 1 - s.val)),
                h ▸ ((y.shift (cyclicShiftPerm w.right)).mulBase w.left) =
                  ((h ▸ y : PowCell (NonDegTuple G) ℓ m).shift (cyclicShiftPerm w.right)).mulBase
                    w.left := by
              rintro _ rfl _; rfl
            split_ifs
            · rw [smul_sub, map_sub]
              change _ = wreathRep k G ℓ n w (Finsupp.single _ 1) -
                wreathRep k G ℓ n w (Finsupp.single _ 1)
              rw [wreathRep_single, wreathRep_single, one_smul, one_smul]
              dsimp only
              rw [hdeg_cast (n - (s.val - 1)) (by omega) x,
                ← hshift_cast (n - (s.val - 1)) (by omega) x,
                mul_left_comm (cyclicGrpGen ℓ) w.right]
            · rw [Finset.smul_sum, map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [wreathRep_single, one_smul]
              dsimp only
              rw [hdeg_cast (n - (s.val - 1)) (by omega) x,
                ← hshift_cast (n - (s.val - 1)) (by omega) x,
                mul_left_comm (cyclicGrpGen ℓ ^ j) w.right]
          · rw [dite_eq_right hs, dite_eq_right hs, smul_zero, map_zero]
        · simp_rw [cyclicTensorVert_eq]
          by_cases ht : 0 < n + 1 - s.val
          · rw [dite_eq_left ht, dite_eq_left ht, map_zsmul, smul_comm (koszulSign _ _)]
            congr 1
            have hstep : ∀ (d : ℕ) (hd : n + 1 - s.val = d + 1) (hd' : d = n - s.val)
                (y : PowCell (NonDegTuple G) ℓ (d + 1)),
                koszulSign (cyclicShiftPerm w.right) y.deg •
                  (((NormBar k G).pow ℓ).diff d
                    ((y.shift (cyclicShiftPerm w.right)).mulBase w.left)).sum
                    (fun z c' ↦ Finsupp.single (⟨⟨s.val, by omega⟩, (w.right * q', hd' ▸ z)⟩ :
                      CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c') =
                wreathRep k G ℓ n w ((((NormBar k G).pow ℓ).diff d y).sum fun z c' ↦
                  Finsupp.single (⟨⟨s.val, by omega⟩, (q', hd' ▸ z)⟩ :
                    CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c') := by
              intro d _ hd' y
              let liftW : (((NormBar k G).pow ℓ).B d →₀ k) →ₗ[k]
                  CyclicTensorB ((NormBar k G).pow ℓ) ℓ n →₀ k :=
                Finsupp.linearCombination k fun z ↦
                  Finsupp.single ⟨⟨s.val, by omega⟩, (w.right * q', hd' ▸ z)⟩ (1 : k)
              have hL : koszulSign (cyclicShiftPerm w.right) y.deg •
                  (((NormBar k G).pow ℓ).diff d
                    ((y.shift (cyclicShiftPerm w.right)).mulBase w.left)).sum (fun z c' ↦
                      Finsupp.single (⟨⟨s.val, by omega⟩, (w.right * q', hd' ▸ z)⟩ :
                        CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c') =
                  liftW (((NormBar k G).pow ℓ).diffLin d
                    (powMulBaseLin k G ℓ w.left (d + 1)
                      ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm w.right) (d + 1)
                        (Finsupp.single y (1 : k))))) := by
                rw [BasisComplex.powShiftLin_single, one_smul, map_zsmul, powMulBaseLin_single,
                  map_zsmul, BasisComplex.diffLin_single, one_smul, map_zsmul]
                congr 1
                dsimp only [liftW]
                rw [Finsupp.linearCombination_apply]
                refine Finsupp.sum_congr fun z _c' ↦ by
                  rw [Finsupp.smul_single, smul_eq_mul, mul_one]
              rw [hL, powMulBaseLin_comm_diff, BasisComplex.powShiftLin_comm,
                BasisComplex.diffLin_single, one_smul]
              change liftW (powMulBaseLin k G ℓ w.left d
                ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm w.right) d
                  (((NormBar k G).pow ℓ).diff d y))) = _
              have hR : ∀ u : PowCell (NonDegTuple G) ℓ d →₀ k,
                  liftW (powMulBaseLin k G ℓ w.left d
                    ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm w.right) d u)) =
                  wreathRep k G ℓ n w (u.sum fun z c' ↦
                    Finsupp.single (⟨⟨s.val, by omega⟩, (q', hd' ▸ z)⟩ :
                      CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c') := fun u ↦ by
                induction u using Finsupp.induction_linear with
                | zero => simp
                | add u₁ u₂ hu₁ hu₂ =>
                  rw [map_add, map_add, map_add, hu₁, hu₂,
                    Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
                    map_add]
                | single z c' =>
                  rw [BasisComplex.powShiftLin_single, map_smul, map_zsmul, powMulBaseLin_single,
                    map_smul, map_zsmul, Finsupp.linearCombination_single, one_smul,
                    Finsupp.sum_single_index (by simp), wreathRep_single]
                  congr 1
                  change koszulSign (cyclicShiftPerm w.right) z.deg •
                      Finsupp.single (⟨⟨s.val, by omega⟩,
                        (w.right * q',
                          hd' ▸ ((z.shift (cyclicShiftPerm w.right)).mulBase w.left))⟩ :
                        CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) (1 : k) =
                    koszulSign (cyclicShiftPerm w.right) (hd' ▸ z : PowCell _ ℓ (n - s.val)).deg •
                      Finsupp.single (⟨⟨s.val, by omega⟩,
                        (w.right * q',
                          ((hd' ▸ z : PowCell _ ℓ (n - s.val)).shift
                            (cyclicShiftPerm w.right)).mulBase w.left)⟩ :
                        CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) (1 : k)
                  cases hd'; rfl
              exact hR _
            have hcast : ∀ (m d : ℕ) (hd : m = d + 1) (z : PowCell (NonDegTuple G) ℓ m),
                (hd ▸ ((z.shift (cyclicShiftPerm w.right)).mulBase w.left) :
                  PowCell (NonDegTuple G) ℓ (d + 1)) =
                (((hd ▸ z : PowCell (NonDegTuple G) ℓ (d + 1)).shift
                  (cyclicShiftPerm w.right)).mulBase w.left) := by
              rintro _ d rfl _; rfl
            have hdeg_eq : ∀ (m d : ℕ) (h : m = d + 1) (z : PowCell (NonDegTuple G) ℓ m),
                z.deg = (h ▸ z : PowCell (NonDegTuple G) ℓ (d + 1)).deg := by
              rintro _ d rfl _; rfl
            rw [hcast (n + 1 - s.val) (n + 1 - s.val - 1) (by omega) x,
              hdeg_eq (n + 1 - s.val) (n + 1 - s.val - 1) (by omega) x]
            exact hstep (n + 1 - s.val - 1) (by omega) (by omega) _
          · rw [dite_eq_right ht, dite_eq_right ht, smul_zero, map_zero]
/-- Explicit projective resolution `P_W = R ⊗ N^{⊗ ℓ}` of `Rep.trivial k (CyclicWreath G ℓ) k`. -/
@[expose] def wreathResolution (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    ProjectiveResolution (Rep.trivial k (CyclicWreath G ℓ) k) :=
  basisProjectiveResolution (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ)
    (cyclicTensorContraction ((normBarContraction k G).pow ℓ) ℓ) (wreathRep k G ℓ)
    (wreathRep_comm_diff k ℓ)
    (fun w z ↦ by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single b c =>
        rcases b with ⟨s, q', x⟩
        have hs0 : s.val = 0 := by have := s.isLt; omega
        have hx0 : x.deg = fun _ ↦ 0 := funext fun i ↦ by
          have hsum : ∑ j : ZMod ℓ, (x.val j).1 = 0 := by simpa [hs0] using x.sum_deg
          exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
        have hkz : koszulSign (cyclicShiftPerm w.right) x.deg = 1 := by
          rw [koszulSign_eq, koszulInvCount_eq, hx0]; simp
        change (cyclicTensorContraction ((normBarContraction k G).pow ℓ) ℓ).augLin
          (wreathRep k G ℓ 0 w (Finsupp.single ⟨s, (q', x)⟩ c)) = _
        rw [wreathRep_single, hkz, one_zsmul, map_smul, BasisContraction.augLin_single,
          BasisContraction.augLin_single]
        simp)
    (fun n ↦ projective_of_signedOrbitEquiv (wreathRep k G ℓ n)
      { toFun := fun (p : CyclicWreath G ℓ ×
            Σ s : Fin (n + 1), { x : PowCell (NonDegTuple G) ℓ (n - s.val) //
              ∀ i, (x.val i).2.1 0 = 1 }) ↦
          ⟨p.2.1, (p.1.right, (p.2.2.1.shift (cyclicShiftPerm p.1.right)).mulBase p.1.left)⟩
        invFun := fun b ↦
          let q := b.2.1
          let base : ZMod ℓ → G := fun i ↦ (b.2.2.val i).2.1 0
          let x₀ : PowCell (NonDegTuple G) ℓ (n - b.1.val) :=
            (b.2.2.mulBase (fun i ↦ (base i)⁻¹)).shift (cyclicShiftPerm q⁻¹)
          (⟨base, q⟩, ⟨b.1, ⟨x₀, fun i ↦ by
            change ((b.2.2.val ((cyclicShiftPerm q⁻¹).symm i)).2.1 0)⁻¹ *
              (b.2.2.val ((cyclicShiftPerm q⁻¹).symm i)).2.1 0 = 1
            exact inv_mul_cancel _⟩⟩)
        left_inv := fun ⟨⟨base, q⟩, ⟨s, ⟨x₀, hx₀⟩⟩⟩ ↦ by
          have hbase : ∀ i : ZMod ℓ,
              (((x₀.shift (cyclicShiftPerm q)).mulBase base).val i).2.1 0 = base i := fun i ↦ by
            change base i * (x₀.val ((cyclicShiftPerm q).symm i)).2.1 0 = base i
            rw [hx₀ _, mul_one]
          refine Prod.ext (SemidirectProduct.ext (funext hbase) rfl)
            (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
          dsimp only
          simp_rw [hbase]
          rw [PowCell.mulBase_mul, show (fun i ↦ (base i)⁻¹) * base = 1 from
            funext fun i ↦ inv_mul_cancel _, PowCell.mulBase_one, ← PowCell.shift_mul,
            ← cyclicShiftPerm_mul, inv_mul_cancel, cyclicShiftPerm_one, PowCell.shift_one]
        right_inv := fun ⟨s, q, x⟩ ↦ by
          refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
          dsimp only
          rw [← PowCell.shift_mul, ← cyclicShiftPerm_mul, mul_inv_cancel, cyclicShiftPerm_one,
            PowCell.shift_one, PowCell.mulBase_mul,
            show (fun i ↦ (x.val i).2.1 0) * (fun i ↦ ((x.val i).2.1 0)⁻¹) = 1 from
              funext fun i ↦ mul_inv_cancel _, PowCell.mulBase_one] }
      (fun w r ↦ koszulSign (cyclicShiftPerm w.right) r.2.1.deg)
      (fun _ _ ↦ by simp_rw [koszulSign_eq]; rw [← pow_add, ← two_mul]; simp)
      (fun w₁ w₂ r ↦ by
        simp only [Equiv.coe_fn_mk]
        rw [map_zsmul, wreathRep_single, one_smul, ← mul_zsmul]
        have hdeg : ((r.2.1.shift (cyclicShiftPerm w₂.right)).mulBase w₂.left).deg =
            r.2.1.deg ∘ (cyclicShiftPerm w₂.right).symm := rfl
        rw [hdeg, mul_comm (koszulSign _ r.2.1.deg), ← koszulSign_mul, ← cyclicShiftPerm_mul]
        congr 1; congr 1
        refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
        dsimp only
        rw [PowCell.shift_mulBase, ← PowCell.shift_mul, PowCell.mulBase_mul,
          ← cyclicShiftPerm_mul]
        congr 1))
@[simp] theorem wreathResolution_d (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    (wreathResolution k G ℓ).complex.d (n + 1) n =
      Rep.ofHom ⟨(CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin n,
        fun w ↦ LinearMap.ext fun z ↦ wreathRep_comm_diff k ℓ n w z⟩ := by
  unfold wreathResolution; exact basisProjectiveResolution_complex_d _ _ _ _ _ _ n
/-- Representation of `D = G × C_ℓ` on `CyclicTensorBasis (NormBar k G) ℓ`. -/
@[expose] def diagProdRep (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    Representation k (G × CyclicGrp ℓ) ((CyclicTensorBasis (NormBar k G) ℓ).B n →₀ k) where
  toFun p := Finsupp.linearCombination k fun b ↦
    Finsupp.single ⟨b.1, (p.2 * b.2.1, b.2.2.mulLeft p.1)⟩ (1 : k)
  map_one' := by
    refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, one_apply_eq_self]
    rw [Finsupp.linearCombination_single, one_smul]
    congr 1; refine Sigma.ext rfl (heq_of_eq (Prod.ext (one_mul _) ?_))
    apply Subtype.ext; funext i; exact one_mul _
  map_mul' p₁ p₂ := by
    refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp]
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
      Finsupp.linearCombination_single, one_smul]
    congr 1; refine Sigma.ext rfl (heq_of_eq (Prod.ext (mul_assoc p₁.2 p₂.2 b.2.1) ?_))
    apply Subtype.ext; funext i; exact mul_assoc p₁.1 p₂.1 (b.2.2.1 i)
@[simp]
theorem diagProdRep_single {G : Type} [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (p : G × CyclicGrp ℓ) (b : CyclicTensorB (NormBar k G) ℓ n) (c : k) :
    diagProdRep k G ℓ n p (Finsupp.single b c) =
      Finsupp.single ⟨b.1, (p.2 * b.2.1, b.2.2.mulLeft p.1)⟩ c := by
  change Finsupp.linearCombination k _ (Finsupp.single b c) = _
  rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
theorem diagProdRep_comm_diff {G : Type} [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (p : G × CyclicGrp ℓ) (z : (CyclicTensorBasis (NormBar k G) ℓ).B (n + 1) →₀ k) :
    (CyclicTensorBasis (NormBar k G) ℓ).diffLin n (diagProdRep k G ℓ (n + 1) p z) =
      diagProdRep k G ℓ n p ((CyclicTensorBasis (NormBar k G) ℓ).diffLin n z) := by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single b c =>
        rcases b with ⟨s, q', x⟩
        rw [diagProdRep_single, BasisComplex.diffLin_single, BasisComplex.diffLin_single,
          map_smul]; congr 1
        change cyclicTensorHoriz (NormBar k G) ℓ n _ + cyclicTensorVert (NormBar k G) ℓ n _ =
          diagProdRep k G ℓ n p (cyclicTensorHoriz (NormBar k G) ℓ n ⟨s, (q', x)⟩ +
            cyclicTensorVert (NormBar k G) ℓ n ⟨s, (q', x)⟩)
        rw [map_add]
        congr 1
        · simp_rw [cyclicTensorHoriz_eq]
          by_cases hs : 0 < s.val
          · rw [dite_eq_left hs, dite_eq_left hs]
            have hmul_cast : ∀ (m : ℕ) (h : n + 1 - s.val = m) (y : NonDegTuple G (n + 1 - s.val)),
                h ▸ y.mulLeft p.1 = (h ▸ y : NonDegTuple G m).mulLeft p.1 := by
              rintro _ rfl _; rfl
            split_ifs
            · rw [map_sub]
              simp only [diagProdRep, MonoidHom.coe_mk, OneHom.coe_mk,
                Finsupp.linearCombination_single, one_smul, hmul_cast,
                mul_left_comm (cyclicGrpGen ℓ) p.2]
            · rw [map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by
                simp only [diagProdRep, MonoidHom.coe_mk, OneHom.coe_mk,
                  Finsupp.linearCombination_single, one_smul, hmul_cast,
                  mul_left_comm (cyclicGrpGen ℓ ^ j) p.2]
          · rw [dite_eq_right hs, dite_eq_right hs, map_zero]
        · simp_rw [cyclicTensorVert_eq]
          by_cases ht : 0 < n + 1 - s.val
          · rw [dite_eq_left ht, dite_eq_left ht, map_zsmul]
            congr 1
            have hstep : ∀ (d : ℕ) (hd : n + 1 - s.val = d + 1) (hd' : d = n - s.val)
                (y : NonDegTuple G (d + 1)),
                (normBarDiff k G d (y.mulLeft p.1)).sum (fun z c' ↦
                  Finsupp.single (⟨⟨s.val, by omega⟩, (p.2 * q', hd' ▸ z)⟩ :
                    CyclicTensorB (NormBar k G) ℓ n) c') =
                diagProdRep k G ℓ n p ((normBarDiff k G d y).sum fun z c' ↦
                  Finsupp.single (⟨⟨s.val, by omega⟩, (q', hd' ▸ z)⟩ :
                    CyclicTensorB (NormBar k G) ℓ n) c') := by
              intro d _ hd' y
              have hL : normBarDiff k G d (y.mulLeft p.1) =
                  (normBarMulLeftHom k G p.1).toLin d (normBarDiff k G d y) := by
                have hcomm := (normBarMulLeftHom k G p.1).comm d y
                change (NormBar k G).diffLin d (Finsupp.single (y.mulLeft p.1) 1) = _ at hcomm
                rw [BasisComplex.diffLin_single, one_smul] at hcomm
                exact hcomm
              rw [hL]
              have hlin : ∀ u : NonDegTuple G d →₀ k,
                  ((normBarMulLeftHom k G p.1).toLin d u).sum (fun z c' ↦
                    Finsupp.single (⟨⟨s.val, by omega⟩, (p.2 * q', hd' ▸ z)⟩ :
                      CyclicTensorB (NormBar k G) ℓ n) c') =
                  diagProdRep k G ℓ n p (u.sum fun z c' ↦
                    Finsupp.single (⟨⟨s.val, by omega⟩, (q', hd' ▸ z)⟩ :
                      CyclicTensorB (NormBar k G) ℓ n) c') := fun u ↦ by
                induction u using Finsupp.induction_linear with
                | zero => simp
                | add u₁ u₂ hu₁ hu₂ =>
                  rw [map_add,
                    Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
                    hu₁, hu₂,
                    Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
                    map_add]
                | single z c' =>
                  rw [BasisHom.toLin_single, Finsupp.sum_single_index (by simp), diagProdRep_single]
                  change (c' • Finsupp.single (z.mulLeft p.1) (1 : k)).sum _ = _
                  rw [Finsupp.smul_single, smul_eq_mul, mul_one,
                    Finsupp.sum_single_index (by simp)]
                  cases hd'; rfl
              exact hlin _
            have hcast : ∀ (m d : ℕ) (hd : m = d + 1) (z : NonDegTuple G m),
                (hd ▸ z.mulLeft p.1 : NonDegTuple G (d + 1)) = (hd ▸ z).mulLeft p.1 := by
              rintro _ d rfl _; rfl
            rw [hcast (n + 1 - s.val) (n + 1 - s.val - 1) (by omega) x]
            exact hstep (n + 1 - s.val - 1) (by omega) (by omega) _
          · rw [dite_eq_right ht, dite_eq_right ht, map_zero]
/-- Explicit projective resolution `P_D = R ⊗ N` of `Rep.trivial k (G × CyclicGrp ℓ) k`. -/
@[expose] def diagProdResolution (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    ProjectiveResolution (Rep.trivial k (G × CyclicGrp ℓ) k) :=
  basisProjectiveResolution (CyclicTensorBasis (NormBar k G) ℓ)
    (cyclicTensorContraction (normBarContraction k G) ℓ) (diagProdRep k G ℓ)
    (diagProdRep_comm_diff k ℓ)
    (fun p z ↦ by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single b c =>
        change (cyclicTensorContraction (normBarContraction k G) ℓ).augLin
          (diagProdRep k G ℓ 0 p (Finsupp.single b c)) = _
        rw [diagProdRep_single, BasisContraction.augLin_single, BasisContraction.augLin_single]
        simp)
    (fun n ↦ projective_of_signedOrbitEquiv (diagProdRep k G ℓ n)
      { toFun := fun (p : (G × CyclicGrp ℓ) ×
            Σ s : Fin (n + 1), RootedNonDeg G (n - s.val)) ↦
          ⟨p.2.1, (p.1.2, p.2.2.1.mulLeft p.1.1)⟩
        invFun := fun b ↦ ((b.2.2.1 0, b.2.1),
          ⟨b.1, ⟨b.2.2.mulLeft (b.2.2.1 0)⁻¹, by
            change (b.2.2.1 0)⁻¹ * b.2.2.1 0 = 1; exact inv_mul_cancel _⟩⟩)
        left_inv := fun ⟨⟨g, q⟩, ⟨s, ⟨x₀, hx₀⟩⟩⟩ ↦ by
          refine Prod.ext (Prod.ext (by change g * x₀.1 0 = g; rw [hx₀, mul_one]) rfl)
            (Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext (funext fun i ↦ ?_)))))
          change (g * x₀.1 0)⁻¹ * (g * x₀.1 i) = x₀.1 i
          rw [hx₀, mul_one, inv_mul_cancel_left]
        right_inv := fun ⟨s, q, x⟩ ↦ by
          refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subtype.ext (funext fun i ↦ ?_))))
          change x.1 0 * ((x.1 0)⁻¹ * x.1 i) = x.1 i; exact mul_inv_cancel_left _ _ }
      (fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun p₁ p₂ r ↦ by
        simp only [Equiv.coe_fn_mk, one_zsmul]
        rw [diagProdRep_single]
        congr 1; refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
        apply Subtype.ext; funext i; exact (mul_assoc p₁.1 p₂.1 (r.2.1.1 i)).symm))
@[simp] theorem diagProdResolution_d (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    (diagProdResolution k G ℓ).complex.d (n + 1) n =
      Rep.ofHom ⟨(CyclicTensorBasis (NormBar k G) ℓ).diffLin n,
        fun p ↦ LinearMap.ext fun z ↦ diagProdRep_comm_diff k ℓ n p z⟩ := by
  unfold diagProdResolution; exact basisProjectiveResolution_complex_d _ _ _ _ _ _ n
private theorem basisRes_d {G : Type} [Group G] {C : BasisComplex k} {s : BasisContraction C}
    {ρ : ∀ n, Representation k G (C.B n →₀ k)}
    {hd : ∀ n g z, C.diffLin n (ρ (n + 1) g z) = ρ n g (C.diffLin n z)}
    {ha : ∀ g z, s.augLin (ρ 0 g z) = s.augLin z} {hp : ∀ n, Projective (Rep.of (ρ n))} (j : ℕ) :
    (basisProjectiveResolution C s ρ hd ha hp).complex.d (j + 1) j =
      Rep.ofHom ⟨C.diffLin j, fun g ↦ LinearMap.ext fun z ↦ hd j g z⟩ :=
  basisProjectiveResolution_complex_d C s ρ hd ha hp j
/-- Augmentation-preserving chain map `P_B ⟶ res_B(P_W)` computing `res_B^W`. -/
@[expose] def wreathBaseInclChainMap (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    (normBarPowResolution k G ℓ).complex ⟶
      ((Rep.resFunctor (wreathBaseIncl G ℓ)).mapHomologicalComplex _).obj
        (wreathResolution k G ℓ).complex where
  f n := Rep.ofHom
    ⟨Finsupp.linearCombination k fun x : PowCell (NonDegTuple G) ℓ n ↦
        Finsupp.single (⟨0, (1, x)⟩ : CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) (1 : k),
      fun b ↦ Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| by
        change (Finsupp.linearCombination k fun y : PowCell (NonDegTuple G) ℓ n ↦
            Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) (1 : k))
            (powMulBaseLin k G ℓ b n (Finsupp.single x 1)) =
          wreathRep k G ℓ n (wreathBaseIncl G ℓ b)
            ((Finsupp.linearCombination k fun y : PowCell (NonDegTuple G) ℓ n ↦
              Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) (1 : k))
              (Finsupp.single x 1))
        rw [powMulBaseLin_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul, wreathRep_single, one_smul]
        change Finsupp.single (⟨0, (1, x.mulBase b)⟩ : CyclicTensorB ((NormBar k G).pow ℓ) ℓ n)
            (1 : k) =
          koszulSign (cyclicShiftPerm (1 : CyclicGrp ℓ)) x.deg •
            Finsupp.single (⟨0, (1 * 1, (x.shift (cyclicShiftPerm 1)).mulBase b)⟩ :
              CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) (1 : k)
        rw [cyclicShiftPerm_one, koszulSign_one, one_zsmul, one_mul, PowCell.shift_one]⟩
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [Functor.mapHomologicalComplex_obj_d,
      show (normBarPowResolution k G ℓ).complex.d (j + 1) j = _ from basisRes_d k j,
      show (wreathResolution k G ℓ).complex.d (j + 1) j = _ from basisRes_d k j]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    symm
    change (Finsupp.linearCombination k fun y : PowCell (NonDegTuple G) ℓ j ↦
        Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB ((NormBar k G).pow ℓ) ℓ j) (1 : k))
        (((NormBar k G).pow ℓ).diffLin j (Finsupp.single x (1 : k))) =
      (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin j
        ((Finsupp.linearCombination k fun y : PowCell (NonDegTuple G) ℓ (j + 1) ↦
          Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB ((NormBar k G).pow ℓ) ℓ (j + 1)) (1 : k))
          (Finsupp.single x (1 : k)))
    rw [Finsupp.linearCombination_single, one_smul, BasisComplex.diffLin_single,
      BasisComplex.diffLin_single, one_smul, one_smul]
    change (Finsupp.linearCombination k fun y : PowCell (NonDegTuple G) ℓ j ↦
        Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB ((NormBar k G).pow ℓ) ℓ j) (1 : k))
        (((NormBar k G).pow ℓ).diff j x) =
      cyclicTensorHoriz ((NormBar k G).pow ℓ) ℓ j ⟨0, (1, x)⟩ +
        cyclicTensorVert ((NormBar k G).pow ℓ) ℓ j ⟨0, (1, x)⟩
    have hh0 : cyclicTensorHoriz ((NormBar k G).pow ℓ) ℓ j ⟨0, (1, x)⟩ = 0 := by
      simp_rw [cyclicTensorHoriz_eq]; simp
    rw [hh0, zero_add]
    simp_rw [cyclicTensorVert_eq]; simp [Finsupp.linearCombination_apply, Finsupp.smul_single]
theorem wreathBaseInclChainMap_aug (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    (wreathBaseInclChainMap k G ℓ).f 0 ≫
        (Rep.resFunctor (wreathBaseIncl G ℓ)).map ((wreathResolution k G ℓ).π.f 0) =
      (normBarPowResolution k G ℓ).π.f 0 := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap]
  change (cyclicTensorContraction ((normBarContraction k G).pow ℓ) ℓ).augLin
      ((Finsupp.linearCombination k fun y : PowCell (NonDegTuple G) ℓ 0 ↦
        Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB ((NormBar k G).pow ℓ) ℓ 0) (1 : k))
        (Finsupp.single x 1)) =
    ((normBarContraction k G).pow ℓ).augLin (Finsupp.single x 1)
  rw [Finsupp.linearCombination_single, one_smul, BasisContraction.augLin_single,
    BasisContraction.augLin_single]; rfl
/-- Underlying linear map of `wreathMapChainMap` in degree `n`. -/
abbrev wreathMapLin {G H : Type} [Group G] [Group H] (ℓ : ℕ) [NeZero ℓ] (f : G →* H)
    (n : ℕ) : (CyclicTensorB ((NormBar k G).pow ℓ) ℓ n →₀ k) →ₗ[k]
      CyclicTensorB ((NormBar k H).pow ℓ) ℓ n →₀ k :=
  Finsupp.linearCombination k fun b : CyclicTensorB ((NormBar k G).pow ℓ) ℓ n ↦
    (((normBarMapHom k f).pow ℓ).map (n - b.1.val) b.2.2).sum fun y c ↦
      Finsupp.single ⟨b.1, (b.2.1, y)⟩ c
theorem wreathMapLin_single {G H : Type} [Group G] [Group H] (ℓ : ℕ) [NeZero ℓ]
    (f : G →* H) (n : ℕ) (b : CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) (c : k) :
    wreathMapLin k ℓ f n (Finsupp.single b c) =
      c • (((normBarMapHom k f).pow ℓ).map (n - b.1.val) b.2.2).sum fun y r ↦
        Finsupp.single ⟨b.1, (b.2.1, y)⟩ r :=
  Finsupp.linearCombination_single k c b
theorem wreathMapLin_intertwine {G H : Type} [Group G] [Group H] (ℓ : ℕ) [NeZero ℓ]
    (f : G →* H) (n : ℕ) (w : CyclicWreath G ℓ) (b : CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) :
    wreathMapLin k ℓ f n (wreathRep k G ℓ n w (Finsupp.single b (1 : k))) =
      wreathRep k H ℓ n (wreathMap ℓ f w) (wreathMapLin k ℓ f n (Finsupp.single b (1 : k))) := by
  classical
  rcases b with ⟨s, q', x⟩
  rw [wreathRep_single, one_smul, map_zsmul, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul, map_finsuppSum]
  have hcomm_base : ∀ (m : ℕ) (y : PowCell (NonDegTuple G) ℓ m),
      ((normBarMapHom k f).pow ℓ).map m (y.mulBase w.left) =
      powMulBaseLin k H ℓ (fun i ↦ f (w.left i)) m
        (((normBarMapHom k f).pow ℓ).map m y) := by
    intro m y
    change powTensor y.deg y.sum_deg (fun i ↦ (normBarMapHom k f).map (y.val i).1
        ((y.val i).2.mulLeft (w.left i))) =
      powMulBaseLin k H ℓ (fun i ↦ f (w.left i)) m
        (powTensor y.deg y.sum_deg
          (fun i ↦ (normBarMapHom k f).map (y.val i).1 (y.val i).2))
    have hcoord : ∀ i : ZMod ℓ,
        (normBarMapHom k f).map (y.val i).1 ((y.val i).2.mulLeft (w.left i)) =
          (normBarMulLeftHom k H (f (w.left i))).toLin (y.val i).1
            ((normBarMapHom k f).map (y.val i).1 (y.val i).2) := fun i ↦ by
      change (if h : IsNonDeg (f ∘ (fun j ↦ w.left i * (y.val i).2.1 j)) then
          Finsupp.single ⟨_, h⟩ (1 : k) else 0) =
        (normBarMulLeftHom k H (f (w.left i))).toLin (y.val i).1
          (if h : IsNonDeg (f ∘ (y.val i).2.1) then Finsupp.single ⟨_, h⟩ (1 : k) else 0)
      have hcomp_eq : f ∘ (fun j ↦ w.left i * (y.val i).2.1 j) =
          fun j ↦ f (w.left i) * (f ∘ (y.val i).2.1) j := funext fun j ↦ map_mul f _ _
      have hiff : IsNonDeg (f ∘ (fun j ↦ w.left i * (y.val i).2.1 j)) ↔
          IsNonDeg (f ∘ (y.val i).2.1) := by
        rw [hcomp_eq]
        exact ⟨fun h j heq ↦ h j (congrArg (f (w.left i) * ·) heq),
          fun h j heq ↦ h j (mul_left_cancel heq)⟩
      by_cases h : IsNonDeg (f ∘ (y.val i).2.1)
      · rw [dite_eq_left (hiff.mpr h), dite_eq_left h, BasisHom.toLin_single, one_smul]
        congr 1; apply Subtype.ext; exact hcomp_eq
      · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h, map_zero]
    by_cases hall : ∀ i : ZMod ℓ, IsNonDeg (f ∘ (y.val i).2.1)
    · have h1 : ∀ i : ZMod ℓ, (normBarMapHom k f).map (y.val i).1 (y.val i).2 =
          Finsupp.single ⟨f ∘ (y.val i).2.1, hall i⟩ (1 : k) := fun i ↦ dite_eq_left (hall i)
      have h2 : ∀ i : ZMod ℓ,
          (normBarMapHom k f).map (y.val i).1 ((y.val i).2.mulLeft (w.left i)) =
          Finsupp.single (NonDegTuple.mulLeft (f (w.left i))
            ⟨f ∘ (y.val i).2.1, hall i⟩) (1 : k) := fun i ↦ by
        rw [hcoord i, h1 i, BasisHom.toLin_single, one_smul]; rfl
      simp_rw [h1, h2]
      rw [powTensor_single, powTensor_single, Finset.prod_const_one, powMulBaseLin_single]
      rfl
    · simp_rw [powTensor_eq]
      rw [map_sum]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have h0 : (normBarMapHom k f).map (y.val i₀).1 (y.val i₀).2 = 0 := dite_eq_right hi₀
      have h0' :
          (normBarMapHom k f).map (y.val i₀).1 ((y.val i₀).2.mulLeft (w.left i₀)) = 0 := by
        rw [hcoord i₀, h0, map_zero]
      have he1 : Fintype.piFinset (fun i ↦
          ((normBarMapHom k f).map (y.val i).1 (y.val i).2).support) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
          have := (Fintype.mem_piFinset.mp hg) i₀
          rw [h0] at this; exact Finset.notMem_empty _ this
      have he2 : Fintype.piFinset (fun i ↦
          ((normBarMapHom k f).map (y.val i).1
            ((y.val i).2.mulLeft (w.left i))).support) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
          have := (Fintype.mem_piFinset.mp hg) i₀
          rw [h0'] at this; exact Finset.notMem_empty _ this
      rw [he1, he2, Finset.sum_empty, Finset.sum_empty]
  rw [hcomm_base]
  have hshift := (normBarMapHom k f).pow_shift ℓ (cyclicShiftPerm w.right) (n - s.val)
    (Finsupp.single x (1 : k))
  rw [BasisComplex.powShiftLin_single, BasisHom.toLin_single, one_smul, one_smul,
    map_zsmul, BasisHom.toLin_single, one_smul] at hshift
  let L : (PowCell (NonDegTuple H) ℓ (n - s.val) →₀ k) →ₗ[k]
      CyclicTensorB ((NormBar k H).pow ℓ) ℓ n →₀ k :=
    Finsupp.linearCombination k fun y ↦ Finsupp.single ⟨s, (w.right * q', y)⟩ (1 : k)
  have hL_eq : ∀ u : PowCell (NonDegTuple H) ℓ (n - s.val) →₀ k,
      L u = u.sum fun y c ↦ Finsupp.single ⟨s, (w.right * q', y)⟩ c := fun u ↦ by
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun y _c ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← hL_eq, ← map_zsmul, ← map_zsmul, hshift]
  have hfinal : ∀ u : PowCell (NonDegTuple H) ℓ (n - s.val) →₀ k,
      L (powMulBaseLin k H ℓ (fun i ↦ f (w.left i)) (n - s.val)
          ((NormBar k H).powShiftLin ℓ (cyclicShiftPerm w.right) (n - s.val) u)) =
      u.sum fun y c ↦
        c • koszulSign (cyclicShiftPerm w.right) y.deg •
          Finsupp.single ⟨s, (w.right * q',
            (y.shift (cyclicShiftPerm w.right)).mulBase (fun i ↦ f (w.left i)))⟩ (1 : k) := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      rw [map_add, map_add, map_add, hu₁, hu₂,
        Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [add_smul])]
    | single y c =>
      rw [BasisComplex.powShiftLin_single, map_smul, map_zsmul, powMulBaseLin_single,
        map_smul, map_zsmul, Finsupp.linearCombination_single, one_smul,
        Finsupp.sum_single_index (by simp)]
  rw [hfinal, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun y _ ↦
    (wreathRep_single k ℓ n (wreathMap ℓ f w) ⟨s, (q', y)⟩ _).symm
theorem wreathMapLin_comm {G H : Type} [Group G] [Group H] (ℓ : ℕ) [NeZero ℓ] (f : G →* H)
    (j : ℕ) (b : CyclicTensorB ((NormBar k G).pow ℓ) ℓ (j + 1)) :
    wreathMapLin k ℓ f j
        ((CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin j (Finsupp.single b 1)) =
      (CyclicTensorBasis ((NormBar k H).pow ℓ) ℓ).diffLin j
        (wreathMapLin k ℓ f (j + 1) (Finsupp.single b 1)) := by
  rcases b with ⟨s, q', x⟩
  rw [BasisComplex.diffLin_single, one_smul, Finsupp.linearCombination_single, one_smul]
  change wreathMapLin k ℓ f j
      (cyclicTensorHoriz ((NormBar k G).pow ℓ) ℓ j ⟨s, (q', x)⟩ +
        cyclicTensorVert ((NormBar k G).pow ℓ) ℓ j ⟨s, (q', x)⟩) =
    (CyclicTensorBasis ((NormBar k H).pow ℓ) ℓ).diffLin j
      ((((normBarMapHom k f).pow ℓ).map (j + 1 - s.val) x).sum fun y c ↦
        Finsupp.single ⟨s, (q', y)⟩ c)
  rw [map_add, map_finsuppSum]
  have hsplit_R : (((normBarMapHom k f).pow ℓ).map (j + 1 - s.val) x).sum (fun y c ↦
      (CyclicTensorBasis ((NormBar k H).pow ℓ) ℓ).diffLin j (Finsupp.single ⟨s, (q', y)⟩ c)) =
      ((((normBarMapHom k f).pow ℓ).map (j + 1 - s.val) x).sum fun y c ↦
        c • cyclicTensorHoriz ((NormBar k H).pow ℓ) ℓ j ⟨s, (q', y)⟩) +
      ((((normBarMapHom k f).pow ℓ).map (j + 1 - s.val) x).sum fun y c ↦
        c • cyclicTensorVert ((NormBar k H).pow ℓ) ℓ j ⟨s, (q', y)⟩) := by
    rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by rw [BasisComplex.diffLin_single, smul_add]
  rw [hsplit_R]
  congr 1
  · simp_rw [cyclicTensorHoriz_eq]
    by_cases hs : 0 < s.val
    · rw [dite_eq_left hs]
      have hcast' : ∀ (q'' : CyclicGrp ℓ) (m₁ m₂ : ℕ) (h : m₁ = m₂) (h2 : m₂ = j - (s.val - 1))
          (z : PowCell (NonDegTuple G) ℓ m₁),
          (((normBarMapHom k f).pow ℓ).map m₂ (h ▸ z)).sum (fun y c ↦
            Finsupp.single (⟨⟨s.val - 1, by have := s.isLt; omega⟩, (q'', h2 ▸ y)⟩ :
              CyclicTensorB ((NormBar k H).pow ℓ) ℓ j) c) =
          (((normBarMapHom k f).pow ℓ).map m₁ z).sum fun y c ↦
            Finsupp.single (⟨⟨s.val - 1, by have := s.isLt; omega⟩, (q'', (h.trans h2) ▸ y)⟩ :
              CyclicTensorB ((NormBar k H).pow ℓ) ℓ j) c := by
        rintro _ _ _ rfl rfl _; rfl
      split_ifs with he
      · rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          one_smul, one_smul, hcast' _ (j + 1 - s.val) (j - (s.val - 1)) (by omega) rfl,
          hcast' _ (j + 1 - s.val) (j - (s.val - 1)) (by omega) rfl,
          Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ by
          rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      · rw [map_sum]
        simp_rw [Finsupp.linearCombination_single, one_smul,
          hcast' _ (j + 1 - s.val) (j - (s.val - 1)) (by omega) rfl, Finsupp.sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [dite_eq_right hs, map_zero, Finsupp.sum]
      symm; exact Finset.sum_eq_zero fun y _ ↦ by rw [dite_eq_right hs, smul_zero]
  · simp_rw [cyclicTensorVert_eq]
    by_cases ht : 0 < j + 1 - s.val
    · rw [dite_eq_left ht, map_zsmul, map_finsuppSum]
      have hstep : ∀ (d : ℕ) (hd : j + 1 - s.val = d + 1) (hd' : d = j - s.val)
          (z : PowCell (NonDegTuple G) ℓ (d + 1)),
          ((-1 : ℤ) ^ s.val) • ((((NormBar k G).pow ℓ).diff d z).sum fun y c ↦
            c • (((normBarMapHom k f).pow ℓ).map (j - s.val) (hd' ▸ y)).sum fun y' c' ↦
              Finsupp.single (⟨⟨s.val, by omega⟩, (q', y')⟩ :
                CyclicTensorB ((NormBar k H).pow ℓ) ℓ j) c') =
          (((normBarMapHom k f).pow ℓ).map (d + 1) z).sum fun y c ↦
            c • ((-1 : ℤ) ^ s.val) • (((NormBar k H).pow ℓ).diff d y).sum fun y' c' ↦
              Finsupp.single (⟨⟨s.val, by omega⟩, (q', hd' ▸ y')⟩ :
                CyclicTensorB ((NormBar k H).pow ℓ) ℓ j) c' := by
        intro m _ hm z
        subst hm
        have hc := ((normBarMapHom k f).pow ℓ).comm (j - s.val) z
        let L : (PowCell (NonDegTuple H) ℓ (j - s.val) →₀ k) →ₗ[k]
            CyclicTensorB ((NormBar k H).pow ℓ) ℓ j →₀ k :=
          Finsupp.linearCombination k fun y' ↦ Finsupp.single ⟨⟨s.val, by omega⟩, (q', y')⟩ 1
        have hL_eq : ∀ u : PowCell (NonDegTuple H) ℓ (j - s.val) →₀ k,
            L u = u.sum fun y' c' ↦ Finsupp.single ⟨⟨s.val, by omega⟩, (q', y')⟩ c' := fun u ↦ by
          rw [Finsupp.linearCombination_apply]
          refine Finsupp.sum_congr fun y' _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        have hL : ((((NormBar k G).pow ℓ).diff (j - s.val) z).sum fun y c ↦
            c • (((normBarMapHom k f).pow ℓ).map (j - s.val) y).sum fun y' c' ↦
              Finsupp.single (⟨⟨s.val, by omega⟩, (q', y')⟩ :
                CyclicTensorB ((NormBar k H).pow ℓ) ℓ j) c') =
            L (Finsupp.linearCombination k (((normBarMapHom k f).pow ℓ).map (j - s.val))
              (((NormBar k G).pow ℓ).diff (j - s.val) z)) := by
          rw [Finsupp.linearCombination_apply (R := k)
              (v := ((normBarMapHom k f).pow ℓ).map (j - s.val)),
            map_finsuppSum]
          refine Finsupp.sum_congr fun y _ ↦ by rw [map_smul, hL_eq]
        rw [hL, ← hc, BasisComplex.diffLin_eq,
          Finsupp.linearCombination_apply (R := k) (v := ((NormBar k H).pow ℓ).diff (j - s.val)),
          map_finsuppSum, Finsupp.smul_sum]
        refine Finsupp.sum_congr fun y _ ↦ by rw [map_smul, smul_comm _ ((-1 : ℤ) ^ s.val), hL_eq]
      have hLHS_eq : (((NormBar k G).pow ℓ).diff (j + 1 - s.val - 1)
          ((by omega : j + 1 - s.val = j + 1 - s.val - 1 + 1) ▸ x)).sum (fun y c ↦
            wreathMapLin k ℓ f j
              (Finsupp.single (⟨⟨s.val, by omega⟩,
                (q', (by omega : j + 1 - s.val - 1 = j - s.val) ▸ y)⟩ :
                CyclicTensorB ((NormBar k G).pow ℓ) ℓ j) c)) =
          (((NormBar k G).pow ℓ).diff (j + 1 - s.val - 1)
            ((by omega : j + 1 - s.val = j + 1 - s.val - 1 + 1) ▸ x)).sum fun y c ↦
            c • (((normBarMapHom k f).pow ℓ).map (j - s.val)
              ((by omega : j + 1 - s.val - 1 = j - s.val) ▸ y)).sum fun y' c' ↦
              Finsupp.single (⟨⟨s.val, by omega⟩, (q', y')⟩ :
                CyclicTensorB ((NormBar k H).pow ℓ) ℓ j) c' :=
        Finsupp.sum_congr fun y _ ↦ Finsupp.linearCombination_single k _ _
      rw [hLHS_eq]
      simp only [ht, ↓reduceDIte]
      have hcast_R : ∀ (m d : ℕ) (hd : m = d + 1) (hd' : d = j - s.val)
          (z : PowCell (NonDegTuple G) ℓ m),
          (((normBarMapHom k f).pow ℓ).map (d + 1) (hd ▸ z)).sum (fun y c ↦
            c • ((-1 : ℤ) ^ s.val) • (((NormBar k H).pow ℓ).diff d y).sum fun y' c' ↦
              Finsupp.single (⟨⟨s.val, by omega⟩, (q', hd' ▸ y')⟩ :
                CyclicTensorB ((NormBar k H).pow ℓ) ℓ j) c') =
          (((normBarMapHom k f).pow ℓ).map m z).sum fun y c ↦
            c • ((-1 : ℤ) ^ s.val) • (((NormBar k H).pow ℓ).diff d (hd ▸ y)).sum fun y' c' ↦
              Finsupp.single (⟨⟨s.val, by omega⟩, (q', hd' ▸ y')⟩ :
                CyclicTensorB ((NormBar k H).pow ℓ) ℓ j) c' := by
        rintro _ d rfl _ _; rfl
      rw [← hcast_R (j + 1 - s.val) (j + 1 - s.val - 1) (by omega) (by omega) x]
      exact hstep (j + 1 - s.val - 1) (by omega) (by omega) _
    · rw [dite_eq_right ht, map_zero, Finsupp.sum]
      symm; exact Finset.sum_eq_zero fun y _ ↦ by rw [dite_eq_right ht, smul_zero]
/-- Augmentation-preserving chain map `P_{G ≀ C_ℓ} ⟶ res_{f ≀ id}(P_{H ≀ C_ℓ})` computing
`(f ≀ id)^*`. -/
@[expose] def wreathMapChainMap {G H : Type} [Group G] [Group H] (ℓ : ℕ) [NeZero ℓ] (f : G →* H) :
    (wreathResolution k G ℓ).complex ⟶
      ((Rep.resFunctor (wreathMap ℓ f)).mapHomologicalComplex _).obj
        (wreathResolution k H ℓ).complex where
  f n := Rep.ofHom ⟨wreathMapLin k ℓ f n, fun w ↦ Finsupp.lhom_ext' fun b ↦
    LinearMap.ext_ring (wreathMapLin_intertwine k ℓ f n w b)⟩
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [Functor.mapHomologicalComplex_obj_d,
      show (wreathResolution k G ℓ).complex.d (j + 1) j = _ from basisRes_d k j,
      show (wreathResolution k H ℓ).complex.d (j + 1) j = _ from basisRes_d k j]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring (wreathMapLin_comm k ℓ f j b).symm
theorem wreathMapChainMap_aug {G H : Type} [Group G] [Group H] (ℓ : ℕ) [NeZero ℓ] (f : G →* H) :
    (wreathMapChainMap k ℓ f).f 0 ≫
        (Rep.resFunctor (wreathMap ℓ f)).map ((wreathResolution k H ℓ).π.f 0) =
      (wreathResolution k G ℓ).π.f 0 := by
  classical
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  rcases b with ⟨s, q', x⟩
  have hs0 : s.val = 0 := by have := s.isLt; omega
  have hdeg0 : ∀ i : ZMod ℓ, (x.val i).1 = 0 := by simpa [hs0] using x.sum_deg
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap]
  change (cyclicTensorContraction ((normBarContraction k H).pow ℓ) ℓ).augLin
      ((Finsupp.linearCombination k fun b' : CyclicTensorB ((NormBar k G).pow ℓ) ℓ 0 ↦
        (((normBarMapHom k f).pow ℓ).map (0 - b'.1.val) b'.2.2).sum fun y c ↦
          Finsupp.single ⟨b'.1, (b'.2.1, y)⟩ c) (Finsupp.single ⟨s, (q', x)⟩ 1)) =
    (cyclicTensorContraction ((normBarContraction k G).pow ℓ) ℓ).augLin
      (Finsupp.single ⟨s, (q', x)⟩ 1)
  rw [Finsupp.linearCombination_single, one_smul]
  have hnd : ∀ i : ZMod ℓ, IsNonDeg (f ∘ (x.val i).2.1) := fun i j ↦ by
    have h0 := hdeg0 i; rw [h0] at j; exact Fin.elim0 j
  have hmap : ((normBarMapHom k f).pow ℓ).map (0 - s.val) x =
      Finsupp.single ⟨fun i ↦ ⟨(x.val i).1, ⟨f ∘ (x.val i).2.1, hnd i⟩⟩, x.sum_deg⟩ (1 : k) := by
    have hmap_i : ∀ i : ZMod ℓ, (normBarMapHom k f).map (x.val i).1 (x.val i).2 =
        Finsupp.single ⟨f ∘ (x.val i).2.1, hnd i⟩ (1 : k) := fun i ↦ dite_eq_left (hnd i)
    change powTensor x.deg x.sum_deg
      (fun i ↦ (normBarMapHom k f).map (x.val i).1 (x.val i).2) = _
    simp_rw [hmap_i]
    rw [powTensor_single, Finset.prod_const_one]
  rw [hmap, Finsupp.sum_single_index (by simp), BasisContraction.augLin_single,
    BasisContraction.augLin_single]
  simp
/-- Brown's 4-case diagonal pair list `Δ_{a, b}` on the 2-periodic cyclic resolution of `C_ℓ`. -/
@[expose] def cyclicDiagPairs (ℓ a b : ℕ) : List (CyclicGrp ℓ × CyclicGrp ℓ) :=
  if Even a then [(1, 1)]
  else if Even b then [(1, cyclicGrpGen ℓ)]
  else (List.range ℓ).flatMap fun u ↦
    ((List.range ℓ).filter (u < ·)).map fun v ↦ (cyclicGrpGen ℓ ^ u, cyclicGrpGen ℓ ^ v)
theorem cyclicDiagPairs_even_left (ℓ a b : ℕ) (ha : Even a) :
    cyclicDiagPairs ℓ a b = [(1, 1)] := ite_eq_left ha
theorem cyclicDiagPairs_odd_even (ℓ a b : ℕ) (ha : ¬ Even a) (hb : Even b) :
    cyclicDiagPairs ℓ a b = [(1, cyclicGrpGen ℓ)] := by
  unfold cyclicDiagPairs; rw [ite_eq_right ha, ite_eq_left hb]
theorem cyclicDiagPairs_two_odd_odd (a b : ℕ) (ha : ¬ Even a) (hb : ¬ Even b) :
    cyclicDiagPairs 2 a b = [(1, cyclicGrpGen 2)] := by
  unfold cyclicDiagPairs; rw [ite_eq_right ha, ite_eq_right hb]
  decide
/-- Equivariant diagonal formula on a basis element `⟨i, q', x⟩ ∈ (P_D)_n`, built from
`cyclicDiagPairs` and `normBarSteenrod` toward the diagonal map `P_D ⟶ res_D(P_W)`. -/
@[expose] def wreathDiagTerm (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (b : CyclicTensorB (NormBar k G) ℓ n) :
    CyclicTensorB ((NormBar k G).pow ℓ) ℓ n →₀ k :=
  ∑ a : Fin (b.1.val + 1),
    let r := b.1.val - a.val
    let q := n - b.1.val
    let z : ((NormBar k G).pow ℓ).B (r + q) →₀ k := normBarSteenrod k G ℓ r q b.2.2
    ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
      ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (b.2.1 * uv.2)) (r + q) z).sum fun y c ↦
        Finsupp.single (⟨⟨a.val, by have := a.isLt; have := b.1.isLt; omega⟩,
          (b.2.1 * uv.1, (by dsimp [r, q]; omega : r + q = n - a.val) ▸ y)⟩ :
          CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c).sum
theorem wreathDiagTerm_eq (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (b : CyclicTensorB (NormBar k G) ℓ n) :
    wreathDiagTerm k G ℓ n b = ∑ a : Fin (b.1.val + 1),
      let r := b.1.val - a.val; let q := n - b.1.val
      ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
        ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (b.2.1 * uv.2)) (r + q)
          (normBarSteenrod k G ℓ r q b.2.2)).sum fun y c ↦
          Finsupp.single (⟨⟨a.val, by have := a.isLt; have := b.1.isLt; omega⟩,
            (b.2.1 * uv.1, (by dsimp [r, q]; omega : r + q = n - a.val) ▸ y)⟩ :
            CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c).sum := rfl
theorem wreathDiagTerm_equivariant (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (p : G × CyclicGrp ℓ) (b : CyclicTensorB (NormBar k G) ℓ n) :
    wreathDiagTerm k G ℓ n ⟨b.1, (p.2 * b.2.1, b.2.2.mulLeft p.1)⟩ =
      wreathRep k G ℓ n (wreathDiagHom G ℓ p) (wreathDiagTerm k G ℓ n b) := by
  unfold wreathDiagTerm
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun uv _ ↦ ?_
  dsimp only [Function.comp_apply]
  set r := b.1.val - a.val
  set q := n - b.1.val
  have ha : a.val ≤ b.1.val := Nat.le_of_lt_succ a.isLt
  have _hb : b.1.val ≤ n := Nat.le_of_lt_succ b.1.isLt
  have hrq : r + q = n - a.val := by omega
  rw [normBarSteenrod_mulLeft, ← BasisHom.pow_shift]
  have hshift_mul : (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (p.2 * b.2.1 * uv.2)) (r + q)
      (normBarSteenrod k G ℓ r q b.2.2) =
      (NormBar k G).powShiftLin ℓ (cyclicShiftPerm p.2) (r + q)
        ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (b.2.1 * uv.2)) (r + q)
          (normBarSteenrod k G ℓ r q b.2.2)) := by
    rw [← BasisComplex.powShiftLin_mul, ← cyclicShiftPerm_mul, mul_assoc]
  rw [hshift_mul, ← powMulBaseLin_const_eq_powHom]
  have hlin : ∀ u : PowCell (NonDegTuple G) ℓ (r + q) →₀ k,
      (powMulBaseLin k G ℓ (fun _ ↦ p.1) (r + q)
        ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm p.2) (r + q) u)).sum (fun y c ↦
          Finsupp.single (⟨⟨a.val, by omega⟩,
            (p.2 * b.2.1 * uv.1, hrq ▸ y)⟩ : CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c) =
      wreathRep k G ℓ n (wreathDiagHom G ℓ p)
        (u.sum fun y c ↦ Finsupp.single (⟨⟨a.val, by omega⟩,
          (b.2.1 * uv.1, hrq ▸ y)⟩ : CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c) := fun u ↦ by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      rw [map_add, map_add,
        Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]), hu₁, hu₂,
        Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]), map_add]
    | single y c =>
      rw [BasisComplex.powShiftLin_single, map_smul, map_zsmul, powMulBaseLin_single,
        Finsupp.sum_single_index (by simp), wreathRep_single,
        Finsupp.smul_single, Finsupp.smul_single, Finsupp.sum_single_index (by simp),
        Finsupp.smul_single, Finsupp.smul_single]
      have hcast_eq : ∀ (m : ℕ) (hm : m = n - a.val) (z : PowCell (NonDegTuple G) ℓ m),
          Finsupp.single (⟨⟨a.val, by omega⟩,
              (p.2 * b.2.1 * uv.1, hm ▸ ((z.shift (cyclicShiftPerm p.2)).mulBase (fun _ ↦ p.1)))⟩ :
              CyclicTensorB ((NormBar k G).pow ℓ) ℓ n)
            (c • (koszulSign (cyclicShiftPerm p.2) z.deg • (1 : k))) =
          Finsupp.single (⟨⟨a.val, by omega⟩,
              ((wreathDiagHom G ℓ p).right * (b.2.1 * uv.1),
                ((hm ▸ z : PowCell (NonDegTuple G) ℓ (n - a.val)).shift
                  (cyclicShiftPerm (wreathDiagHom G ℓ p).right)).mulBase
                    (wreathDiagHom G ℓ p).left)⟩ : CyclicTensorB ((NormBar k G).pow ℓ) ℓ n)
            (c • (koszulSign (cyclicShiftPerm (wreathDiagHom G ℓ p).right)
              (hm ▸ z : PowCell (NonDegTuple G) ℓ (n - a.val)).deg • (1 : k))) := by
        rintro _ rfl z
        simp [wreathDiagHom_apply, mul_assoc]
      exact hcast_eq (r + q) hrq y
  exact hlin _
theorem normBarSteenrod_diff_zero_deg (G : Type) (ℓ : ℕ) [NeZero ℓ]
    (s : ℕ) (x : NonDegTuple G 0) :
    ((NormBar k G).pow ℓ).diffLin s (normBarSteenrod k G ℓ (s + 1) 0 x) =
      cycDiffOp (NormBar k G) ℓ s s (normBarSteenrod k G ℓ s 0 x) := by
  have h1 : normBarSteenrod k G ℓ (s + 1) 0 x = 0 :=
    normBarSteenrod_eq_zero_of_gt k G ℓ (s + 1) 0 (by omega) x
  rw [h1, map_zero]
  cases s with
  | zero =>
    rw [normBarSteenrod_zero_zero, cycDiffOp_eq, ite_eq_left Even.zero, LinearMap.sub_apply,
      LinearMap.id_apply, BasisComplex.powShiftLin_single, one_smul]
    have hkz : koszulSign (cyclicShiftPerm (cyclicGrpGen ℓ))
        (⟨fun _ ↦ ⟨0, x⟩, by simp⟩ : PowCell (NonDegTuple G) ℓ 0).deg = 1 := by
      rw [koszulSign_eq, koszulInvCount_eq]; simp
    have hsh : (⟨fun _ ↦ ⟨0, x⟩, by simp⟩ : PowCell (NonDegTuple G) ℓ 0).shift
        (cyclicShiftPerm (cyclicGrpGen ℓ)) = ⟨fun _ ↦ ⟨0, x⟩, by simp⟩ :=
      PowCell.ext (funext fun _ ↦ rfl)
    rw [hkz, one_zsmul, hsh, sub_self]
  | succ s' =>
    rw [normBarSteenrod_eq_zero_of_gt k G ℓ (s' + 1) 0 (by omega) x, map_zero]
theorem cyclicDiag_bdry (ℓ : ℕ) [NeZero ℓ] (a b : ℕ)
    {M : Type} [AddCommGroup M] (F : CyclicGrp ℓ → CyclicGrp ℓ → M) :
    let dL : ℕ → CyclicGrp ℓ → CyclicGrp ℓ → M := fun m u v ↦
      if Even m then F (cyclicGrpGen ℓ * u) v - F u v
      else ∑ j ∈ Finset.range ℓ, F (cyclicGrpGen ℓ ^ j * u) v
    let dR : ℕ → CyclicGrp ℓ → CyclicGrp ℓ → M := fun m u v ↦
      if Even m then F u (cyclicGrpGen ℓ * v) - F u v
      else ∑ j ∈ Finset.range ℓ, F u (cyclicGrpGen ℓ ^ j * v)
    ((cyclicDiagPairs ℓ (a + 1) b).map fun uv ↦ dL a uv.1 uv.2).sum +
      ((-1 : ℤ) ^ a) • ((cyclicDiagPairs ℓ a (b + 1)).map fun uv ↦ dR b uv.1 uv.2).sum =
    ((cyclicDiagPairs ℓ a b).map fun uv ↦
      if Even (a + b) then F (cyclicGrpGen ℓ * uv.1) (cyclicGrpGen ℓ * uv.2) - F uv.1 uv.2
      else ∑ j ∈ Finset.range ℓ,
        F (cyclicGrpGen ℓ ^ j * uv.1) (cyclicGrpGen ℓ ^ j * uv.2)).sum := by
  intro dL dR
  have hpow_ℓ : cyclicGrpGen ℓ ^ ℓ = 1 := by
    apply Multiplicative.toAdd.injective; simp [toAdd_cyclicGrpGen]
  have hℓ : 0 < ℓ := NeZero.pos ℓ
  have hsum_flatMap : ∀ {α : Type} (L : List α) (f : α → List M),
      (L.flatMap f).sum = (L.map fun x ↦ (f x).sum).sum := fun L f ↦ by
    induction L with | nil => simp | cons hd tl ih => simp [List.flatMap_cons, ih]
  have hsum_range : ∀ (m : ℕ) (f : ℕ → M),
      ((List.range m).map f).sum = ∑ u ∈ Finset.range m, f u := fun m f ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ]
  have hsum_filter : ∀ (L : List ℕ) (p : ℕ → Bool) (f : ℕ → M), L.Nodup →
      ((L.filter p).map f).sum = ∑ v ∈ L.toFinset.filter (fun x ↦ p x = true), f v := by
    intro L p f hnd; induction L with
    | nil => simp
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      have hnotin : hd ∉ tl.toFinset.filter (fun x ↦ p x = true) := fun hm ↦
        hnd.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
      by_cases hp : p hd = true
      · simp only [List.filter_cons_of_pos hp, List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.filter_insert, hp, ↓reduceIte, Finset.sum_insert hnotin, ih hnd.2]
      · rw [List.filter_cons_of_neg (by simpa using hp), List.toFinset_cons,
          Finset.filter_insert, ite_eq_right hp, ih hnd.2]
  have hflat : ∀ (g : ℕ → ℕ → M),
      (((List.range ℓ).flatMap fun u ↦
        ((List.range ℓ).filter (u < ·)).map fun v ↦
          (cyclicGrpGen ℓ ^ u, cyclicGrpGen ℓ ^ v)).map fun uv ↦ g
            (Multiplicative.toAdd uv.1).val (Multiplicative.toAdd uv.2).val).sum =
      ∑ u ∈ Finset.range ℓ, ∑ v ∈ (Finset.range ℓ).filter (u < ·), g u v := fun g ↦ by
    rw [List.map_flatMap, hsum_flatMap, hsum_range]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_lt : u < ℓ := Finset.mem_range.mp hu
    rw [List.map_map, hsum_filter (List.range ℓ) (fun x ↦ decide (u < x)) _ List.nodup_range]
    have hset : (List.range ℓ).toFinset.filter (fun x ↦ decide (u < x) = true) =
        (Finset.range ℓ).filter (u < ·) := by ext x; simp
    rw [hset]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_lt : v < ℓ := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    have hu_val : (Multiplicative.toAdd (cyclicGrpGen ℓ ^ u)).val = u := by
      simp [toAdd_cyclicGrpGen, ZMod.val_natCast_of_lt hu_lt]
    have hv_val : (Multiplicative.toAdd (cyclicGrpGen ℓ ^ v)).val = v := by
      simp [toAdd_cyclicGrpGen, ZMod.val_natCast_of_lt hv_lt]
    dsimp only [Function.comp_apply]; rw [hu_val, hv_val]
  have hflat_uv : ∀ (H : CyclicGrp ℓ → CyclicGrp ℓ → M),
      (((List.range ℓ).flatMap fun u ↦
        ((List.range ℓ).filter (u < ·)).map fun v ↦
          (cyclicGrpGen ℓ ^ u, cyclicGrpGen ℓ ^ v)).map fun uv ↦ H uv.1 uv.2).sum =
      ∑ u ∈ Finset.range ℓ, ∑ v ∈ (Finset.range ℓ).filter (u < ·),
        H (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v) := fun H ↦ by
    have h := hflat (fun u v ↦ H (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v))
    convert h using 2
    refine List.map_congr_left fun uv huv ↦ ?_
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at huv
    rcases huv with ⟨u, hu, v, ⟨hv, _⟩, rfl⟩
    have hu_p : cyclicGrpGen ℓ ^ (Multiplicative.toAdd (cyclicGrpGen ℓ ^ u)).val =
        cyclicGrpGen ℓ ^ u := by
      apply Multiplicative.toAdd.injective; simp [toAdd_cyclicGrpGen, ZMod.val_natCast_of_lt hu]
    have hv_p : cyclicGrpGen ℓ ^ (Multiplicative.toAdd (cyclicGrpGen ℓ ^ v)).val =
        cyclicGrpGen ℓ ^ v := by
      apply Multiplicative.toAdd.injective; simp [toAdd_cyclicGrpGen, ZMod.val_natCast_of_lt hv]
    rw [hu_p, hv_p]
  have htele_S : (∑ u ∈ Finset.range ℓ, ∑ v ∈ (Finset.range ℓ).filter (u < ·),
        (F (cyclicGrpGen ℓ * cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v) -
          F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v))) =
      (∑ j ∈ Finset.range ℓ, F (cyclicGrpGen ℓ ^ j) (cyclicGrpGen ℓ ^ j)) -
        ∑ j ∈ Finset.range ℓ, F 1 (cyclicGrpGen ℓ ^ j) := by
    have h1 : ∀ u ∈ Finset.range ℓ, ∀ v ∈ (Finset.range ℓ).filter (u < ·),
        F (cyclicGrpGen ℓ * cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v) -
          F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v) =
        F (cyclicGrpGen ℓ ^ (u + 1)) (cyclicGrpGen ℓ ^ v) -
          F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v) := fun u _ v _ ↦ by rw [pow_succ']
    have hswap : (∑ u ∈ Finset.range ℓ, ∑ v ∈ (Finset.range ℓ).filter (u < ·),
          (F (cyclicGrpGen ℓ ^ (u + 1)) (cyclicGrpGen ℓ ^ v) -
            F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v))) =
        ∑ v ∈ Finset.range ℓ, ∑ u ∈ Finset.range v,
          (F (cyclicGrpGen ℓ ^ (u + 1)) (cyclicGrpGen ℓ ^ v) -
            F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v)) := by
      trans ∑ u ∈ Finset.range ℓ, ∑ v ∈ Finset.range ℓ,
          if u < v then F (cyclicGrpGen ℓ ^ (u + 1)) (cyclicGrpGen ℓ ^ v) -
            F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v) else 0
      · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_filter _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv_lt : v < ℓ := Finset.mem_range.mp hv
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext u; simp; omega) fun _ _ ↦ rfl
    calc _ = ∑ u ∈ Finset.range ℓ, ∑ v ∈ (Finset.range ℓ).filter (u < ·),
            (F (cyclicGrpGen ℓ ^ (u + 1)) (cyclicGrpGen ℓ ^ v) -
              F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v)) :=
          Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ h1 u hu v hv
      _ = ∑ v ∈ Finset.range ℓ, ∑ u ∈ Finset.range v,
            (F (cyclicGrpGen ℓ ^ (u + 1)) (cyclicGrpGen ℓ ^ v) -
              F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v)) := hswap
      _ = ∑ v ∈ Finset.range ℓ, (F (cyclicGrpGen ℓ ^ v) (cyclicGrpGen ℓ ^ v) -
            F 1 (cyclicGrpGen ℓ ^ v)) := Finset.sum_congr rfl fun v _ ↦ by
          rw [Finset.sum_range_sub (fun u ↦ F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v)), pow_zero]
      _ = _ := Finset.sum_sub_distrib _ _
  have htele_R : (∑ u ∈ Finset.range ℓ, ∑ v ∈ (Finset.range ℓ).filter (u < ·),
        (F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ * cyclicGrpGen ℓ ^ v) -
          F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v))) =
      (∑ j ∈ Finset.range ℓ, F (cyclicGrpGen ℓ ^ j) 1) -
        ∑ j ∈ Finset.range ℓ, F (cyclicGrpGen ℓ ^ j) (cyclicGrpGen ℓ ^ j * cyclicGrpGen ℓ) := by
    refine Eq.trans (Finset.sum_congr rfl fun u hu ↦ ?_) (Finset.sum_sub_distrib _ _)
    have hu_lt : u < ℓ := Finset.mem_range.mp hu
    have hfilt_eq : (Finset.range ℓ).filter (u < ·) = Finset.Ico (u + 1) ℓ := by
      ext v; simp; omega
    rw [hfilt_eq]
    have hshift : ∑ v ∈ Finset.Ico (u + 1) ℓ,
          (F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ * cyclicGrpGen ℓ ^ v) -
            F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v)) =
        ∑ k' ∈ Finset.range (ℓ - (u + 1)),
          (F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ (u + 1 + (k' + 1))) -
            F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ (u + 1 + k'))) := by
      refine Finset.sum_nbij' (fun v ↦ v - (u + 1)) (fun k' ↦ u + 1 + k') ?_ ?_ ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_Ico, Finset.mem_range] at hv ⊢; omega
      · intro k' hk'; simp only [Finset.mem_Ico, Finset.mem_range] at hk' ⊢; omega
      · intro v hv; simp only [Finset.mem_Ico] at hv; omega
      · intro k' _; omega
      · intro v hv
        simp only [Finset.mem_Ico] at hv
        rw [← pow_succ', show u + 1 + (v - (u + 1) + 1) = v + 1 by omega,
          show u + 1 + (v - (u + 1)) = v by omega]
    rw [hshift,
      Finset.sum_range_sub (fun k' ↦ F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ (u + 1 + k'))),
      show u + 1 + (ℓ - (u + 1)) = ℓ by omega, hpow_ℓ, add_zero, pow_succ]
  by_cases ha : Even a <;> by_cases hb : Even b
  · have ha1 : ¬ Even (a + 1) := Nat.even_add_one.not_left.mpr ha
    have _hb1 : ¬ Even (b + 1) := Nat.even_add_one.not_left.mpr hb
    have hab : Even (a + b) := ha.add hb
    simp only [cyclicDiagPairs_even_left _ _ _ ha, cyclicDiagPairs_odd_even _ _ _ ha1 hb,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, dL, dR, ha, hb, hab,
      ↓reduceIte, ha.neg_one_pow, one_zsmul, mul_one]; abel
  · have ha1 : ¬ Even (a + 1) := Nat.even_add_one.not_left.mpr ha
    have hb1 : Even (b + 1) := Nat.even_add_one.mpr hb
    have hab : ¬ Even (a + b) := by
      rcases ha with ⟨m, rfl⟩; obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hb
      exact Nat.not_even_iff_odd.mpr ⟨m + k, by omega⟩
    simp only [cyclicDiagPairs_even_left _ _ _ ha, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, dL, dR, ha, hb, hab, ↓reduceIte, ha.neg_one_pow, one_zsmul, mul_one]
    unfold cyclicDiagPairs
    rw [ite_eq_right ha1, ite_eq_right hb,
      hflat_uv (fun u v ↦ F (cyclicGrpGen ℓ * u) v - F u v), htele_S]; abel
  · have ha1 : Even (a + 1) := Nat.even_add_one.mpr ha
    have hb1 : ¬ Even (b + 1) := Nat.even_add_one.not_left.mpr hb
    have hab : ¬ Even (a + b) := by
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp ha; rcases hb with ⟨k, rfl⟩
      exact Nat.not_even_iff_odd.mpr ⟨m + k, by omega⟩
    simp only [cyclicDiagPairs_even_left _ _ _ ha1, cyclicDiagPairs_odd_even _ _ _ ha hb,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, dL, dR, ha, hb, hab,
      ↓reduceIte, (Nat.not_even_iff_odd.mp ha).neg_one_pow, neg_one_zsmul, mul_one]
    unfold cyclicDiagPairs
    rw [ite_eq_right ha, ite_eq_right hb1,
      hflat_uv (fun u v ↦ F u (cyclicGrpGen ℓ * v) - F u v), htele_R]; abel
  · have ha1 : Even (a + 1) := Nat.even_add_one.mpr ha
    have hb1 : Even (b + 1) := Nat.even_add_one.mpr hb
    have hab : Even (a + b) := by
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp ha
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hb
      exact ⟨m + k + 1, by omega⟩
    simp only [cyclicDiagPairs_even_left _ _ _ ha1, cyclicDiagPairs_odd_even _ _ _ ha hb1,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, dL, dR, ha, hb, hab,
      ↓reduceIte, (Nat.not_even_iff_odd.mp ha).neg_one_pow, neg_one_zsmul, mul_one]
    unfold cyclicDiagPairs
    rw [ite_eq_right ha, ite_eq_right hb,
      hflat_uv (fun u v ↦ F (cyclicGrpGen ℓ * u) (cyclicGrpGen ℓ * v) - F u v)]
    have hshift_v : ∑ j ∈ Finset.range ℓ, F 1 (cyclicGrpGen ℓ ^ j * cyclicGrpGen ℓ) =
        ∑ j ∈ Finset.range ℓ, F 1 (cyclicGrpGen ℓ ^ j) := by
      have hmul : ∀ j : ℕ, cyclicGrpGen ℓ ^ j * cyclicGrpGen ℓ = cyclicGrpGen ℓ ^ (j + 1) :=
        fun j ↦ (pow_succ _ _).symm
      simp_rw [hmul]
      have hrange : Finset.range ℓ = Finset.range ((ℓ - 1) + 1) :=
        congrArg Finset.range (by omega)
      rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ', pow_zero,
        show (ℓ - 1) + 1 = ℓ by omega, hpow_ℓ, add_comm]
    rw [hshift_v]
    have hS1 : (∑ u ∈ Finset.range ℓ, ∑ v ∈ (Finset.range ℓ).filter (u < ·),
          F (cyclicGrpGen ℓ * cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ * cyclicGrpGen ℓ ^ v)) =
        (∑ u ∈ (Finset.range ℓ).filter (0 < ·), ∑ v ∈ (Finset.range ℓ).filter (u < ·),
          F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v)) +
        ((∑ u ∈ Finset.range ℓ, F (cyclicGrpGen ℓ ^ u) 1) - F 1 1) := by
      have hpow_step : ∀ u v : ℕ,
          F (cyclicGrpGen ℓ * cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ * cyclicGrpGen ℓ ^ v) =
          F (cyclicGrpGen ℓ ^ (u + 1)) (cyclicGrpGen ℓ ^ (v + 1)) := fun u v ↦ by
        rw [← pow_succ', ← pow_succ']
      simp_rw [hpow_step]
      have hsplit_v : ∀ u ∈ Finset.range ℓ,
          (∑ v ∈ (Finset.range ℓ).filter (u < ·),
            F (cyclicGrpGen ℓ ^ (u + 1)) (cyclicGrpGen ℓ ^ (v + 1))) =
          (∑ v ∈ ((Finset.range ℓ).filter (u < ·)).filter (· < ℓ - 1),
            F (cyclicGrpGen ℓ ^ (u + 1)) (cyclicGrpGen ℓ ^ (v + 1))) +
          (if u < ℓ - 1 then F (cyclicGrpGen ℓ ^ (u + 1)) 1 else 0) := fun u hu ↦ by
        have _hu_lt : u < ℓ := Finset.mem_range.mp hu
        rw [← Finset.sum_filter_add_sum_filter_not _ (· < ℓ - 1)]
        congr 1
        by_cases hlt : u < ℓ - 1
        · rw [ite_eq_left hlt]
          have hsing : ((Finset.range ℓ).filter (u < ·)).filter (fun v ↦ ¬ v < ℓ - 1) =
              {ℓ - 1} := by ext v; simp; omega
          rw [hsing, Finset.sum_singleton, show ℓ - 1 + 1 = ℓ by omega, hpow_ℓ]
        · rw [ite_eq_right hlt]
          have hemp : ((Finset.range ℓ).filter (u < ·)).filter (fun v ↦ ¬ v < ℓ - 1) = ∅ := by
            ext v; simp; omega
          rw [hemp, Finset.sum_empty]
      rw [Finset.sum_congr rfl hsplit_v, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_filter_add_sum_filter_not (Finset.range ℓ) (· < ℓ - 1)]
        have hlast : ∑ u ∈ (Finset.range ℓ).filter (fun u ↦ ¬ u < ℓ - 1),
            ∑ v ∈ ((Finset.range ℓ).filter (u < ·)).filter (· < ℓ - 1),
              F (cyclicGrpGen ℓ ^ (u + 1)) (cyclicGrpGen ℓ ^ (v + 1)) = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            have hu' := Finset.mem_filter.mp hu
            have hemp : ((Finset.range ℓ).filter (u < ·)).filter (· < ℓ - 1) = ∅ := by
              ext v; simp; omega
            rw [hemp, Finset.sum_empty]
        rw [hlast, add_zero]
        refine Finset.sum_nbij' (fun u ↦ u + 1) (fun u' ↦ u' - 1)
          (fun u hu ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega)
          (fun u' hu' ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hu' ⊢; omega)
          (fun _ _ ↦ by omega)
          (fun u' hu' ↦ by simp only [Finset.mem_filter] at hu'; omega) fun u _ ↦
          Finset.sum_nbij' (fun v ↦ v + 1) (fun v' ↦ v' - 1)
            (fun v hv ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢; omega)
            (fun v' hv' ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hv' ⊢; omega)
            (fun _ _ ↦ by omega)
            (fun v' hv' ↦ by simp only [Finset.mem_filter] at hv'; omega) (fun _ _ ↦ rfl)
      · rw [← Finset.sum_filter,
          show (Finset.range ℓ).filter (· < ℓ - 1) = Finset.range (ℓ - 1) by ext u; simp; omega,
          show Finset.range ℓ = Finset.range ((ℓ - 1) + 1) from congrArg Finset.range (by omega),
          Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    have hS2 : (∑ u ∈ Finset.range ℓ, ∑ v ∈ (Finset.range ℓ).filter (u < ·),
          F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v)) =
        (∑ u ∈ (Finset.range ℓ).filter (0 < ·), ∑ v ∈ (Finset.range ℓ).filter (u < ·),
          F (cyclicGrpGen ℓ ^ u) (cyclicGrpGen ℓ ^ v)) +
        ((∑ v ∈ Finset.range ℓ, F 1 (cyclicGrpGen ℓ ^ v)) - F 1 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range ℓ) (0 < ·)]
      congr 1
      have h0 : (Finset.range ℓ).filter (fun u ↦ ¬ 0 < u) = {0} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor <;> intro h <;> omega
      rw [h0, Finset.sum_singleton, pow_zero,
        show Finset.range ℓ = Finset.range ((ℓ - 1) + 1) from congrArg Finset.range (by omega),
        Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
      refine Finset.sum_nbij' (fun v ↦ v - 1) (fun k' ↦ k' + 1)
        (fun v hv ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢; omega)
        (fun k' hk' ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk' ⊢; omega)
        (fun v hv ↦ by simp only [Finset.mem_filter] at hv; omega) (fun _ _ ↦ by omega)
        (fun v hv ↦ by simp only [Finset.mem_filter] at hv; rw [show v - 1 + 1 = v by omega])
    simp_rw [Finset.sum_sub_distrib]; rw [hS1, hS2]; abel
end WreathResolutions
end PaperLib.Algebra.KTheory.QuillenFiniteField
