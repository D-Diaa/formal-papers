/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Semimodule.Flat

import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Permanence of Limit-Flatness and Projectivity of Finitely Presented Flat Semimodules

This module establishes mono-flatness, inheritance of additive cancellation and zero-sum-freeness,
permanence properties (retracts, equivalences, subsingletons, binary products, direct sums,
finitely supported functions, base change, scalar-tower transitivity, tensor products, directed
colimits, and localizations) for limit-flat semimodules (`Module.IsLimitFlat`), as well as the
equivalence between projectivity and limit-flatness for finitely presented semimodules over a
commutative semiring.

## Main declarations

- `Module.IsLimitFlat.lTensor_injective`, `Module.IsLimitFlat.rTensor_injective`,
  `Module.IsLimitFlat.instFlat`: preservation of injective linear maps under left and right tensor
  products and agreement with mono-flatness (`Module.Flat`).
- `Module.IsLimitFlat.isCancelAdd`, `Module.IsLimitFlat.eq_zero_of_add_eq_zero`,
  `Module.IsLimitFlat.isZeroSumFree`: inheritance of additive cancellation and zero-sum-freeness
  from the base semiring to limit-flat semimodules.
- `Module.IsLimitFlat.of_retract`, `Module.IsLimitFlat.of_linearEquiv`,
  `Module.IsLimitFlat.equiv_iff`, `Module.IsLimitFlat.instSubsingleton`,
  `Module.IsLimitFlat.instProd`, `Module.IsLimitFlat.instDFinsupp`,
  `Module.IsLimitFlat.instDirectSum`, `Module.IsLimitFlat.instFinsupp`,
  `Module.IsLimitFlat.instBaseChange`, `Module.IsLimitFlat.trans`,
  `Module.IsLimitFlat.instTensorProduct`, `Module.IsLimitFlat.instDirectLimit`: permanence of
  limit-flatness under retracts, linear equivalences, subsingletons, products, direct sums,
  base change, scalar-tower transitivity, tensor products, and directed colimits.
- `IsLocalization.isLimitFlat`, `IsLocalizedModule.isLimitFlat`,
  `IsLocalizedModule.isLimitFlat_of_isLocalization`: limit-flatness of localized semirings and
  localized semimodules.
- `Module.exists_isCoequalizerPresentation_of_projective`, `Module.IsLimitFlat.of_projective`,
  `Module.projective_of_isCoequalizerPresentation_of_isLimitFlat`,
  `Module.isLimitFlat_iff_projective_of_isCoequalizerPresentation`,
  `Module.finite_of_isCoequalizerPresentation`,
  `Module.finite_and_projective_iff_exists_isCoequalizerPresentation_and_isLimitFlat`:
  finite coequalizer presentations of finitely generated projectives, limit-flatness of projectives,
  projectivity of finitely presented limit-flats, and the equivalence of finite generation plus
  projectivity with finite presentation plus limit-flatness.
- `Module.isLimitFlat_nat_cancel_zeroSumFree_witness`, `Module.isLimitFlat_and_not_projective_rat`:
  nontrivial positive, negative, and sharpness witnesses.
-/

@[expose] public section

open TensorProduct

universe u v w w₁ w₂

namespace Module

section ConsequencesAndPermanence

variable {R : Type u} [CommSemiring R]

/-- Tensoring on the left with a limit-flat `R`-semimodule `P` preserves injectivity of `R`-linear
maps across all universes. -/
theorem IsLimitFlat.lTensor_injective (P : Type v) [AddCommMonoid P] [Module R P]
    [IsLimitFlat R P] {N₁ : Type w₁} {N₂ : Type w₂} [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] {f : N₁ →ₗ[R] N₂} (hf : Function.Injective f) :
    Function.Injective (f.lTensor P) := by
  intro z₁ z₂ hz
  let e := TensorProduct.prodRight R R P N₁ N₁
  let z : P ⊗[R] (N₁ × N₁) := e.symm (z₁, z₂)
  have hfst : (LinearMap.fst R N₁ N₁).lTensor P z = z₁ := by
    have h : ∀ w : P ⊗[R] (N₁ × N₁), (LinearMap.fst R N₁ N₁).lTensor P w = (e w).1 := fun w ↦
      TensorProduct.inductionOn w (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by
        rw [map_add, map_add, Prod.fst_add, hx, hy]
    rw [h z, e.apply_symm_apply]
  have hsnd : (LinearMap.snd R N₁ N₁).lTensor P z = z₂ := by
    have h : ∀ w : P ⊗[R] (N₁ × N₁), (LinearMap.snd R N₁ N₁).lTensor P w = (e w).2 := fun w ↦
      TensorProduct.inductionOn w (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by
        rw [map_add, map_add, Prod.snd_add, hx, hy]
    rw [h z, e.apply_symm_apply]
  have hmem : z ∈ LinearMap.eqLocus ((f ∘ₗ LinearMap.fst R N₁ N₁).lTensor P)
      ((f ∘ₗ LinearMap.snd R N₁ N₁).lTensor P) := by
    rw [LinearMap.mem_eqLocus, LinearMap.lTensor_comp, LinearMap.lTensor_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, hfst, hsnd, hz]
  obtain ⟨w, hw⟩ := (IsLimitFlat.eqLocusMap_bijective P (f ∘ₗ LinearMap.fst R N₁ N₁)
    (f ∘ₗ LinearMap.snd R N₁ N₁)).2 ⟨z, hmem⟩
  have hw' : (LinearMap.eqLocus (f ∘ₗ LinearMap.fst R N₁ N₁)
      (f ∘ₗ LinearMap.snd R N₁ N₁)).subtype.lTensor P w = z := congrArg Subtype.val hw
  have hdiag : LinearMap.fst R N₁ N₁ ∘ₗ (LinearMap.eqLocus (f ∘ₗ LinearMap.fst R N₁ N₁)
      (f ∘ₗ LinearMap.snd R N₁ N₁)).subtype =
      LinearMap.snd R N₁ N₁ ∘ₗ (LinearMap.eqLocus (f ∘ₗ LinearMap.fst R N₁ N₁)
      (f ∘ₗ LinearMap.snd R N₁ N₁)).subtype :=
    LinearMap.ext fun q ↦ hf q.2
  calc
    z₁ = ((LinearMap.fst R N₁ N₁).lTensor P ∘ₗ
        (LinearMap.eqLocus _ _).subtype.lTensor P) w := by rw [LinearMap.comp_apply, hw', hfst]
    _ = ((LinearMap.snd R N₁ N₁).lTensor P ∘ₗ
        (LinearMap.eqLocus _ _).subtype.lTensor P) w := by
      rw [← LinearMap.lTensor_comp, hdiag, LinearMap.lTensor_comp]
    _ = z₂ := by rw [LinearMap.comp_apply, hw', hsnd]

/-- Tensoring on the right with a limit-flat `R`-semimodule `P` preserves injectivity of `R`-linear
maps across all universes. -/
theorem IsLimitFlat.rTensor_injective (P : Type v) [AddCommMonoid P] [Module R P]
    [IsLimitFlat R P] {N₁ : Type w₁} {N₂ : Type w₂} [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] {f : N₁ →ₗ[R] N₂} (hf : Function.Injective f) :
    Function.Injective (f.rTensor P) :=
  (f.lTensor_inj_iff_rTensor_inj P).mp (IsLimitFlat.lTensor_injective P hf)

/-- Every limit-flat `R`-semimodule is mono-flat (`Module.Flat R P`). -/
instance IsLimitFlat.instFlat {P : Type v} [AddCommMonoid P] [Module R P] [IsLimitFlat R P] :
    Module.Flat R P :=
  Module.Flat.iff_rTensor_injectiveₛ.mpr fun _ _ _ _ ↦
    IsLimitFlat.rTensor_injective P Subtype.val_injective

/-- Any limit-flat semimodule over an additively cancellative commutative semiring is additively
cancellative. -/
theorem IsLimitFlat.isCancelAdd {M : Type v} [AddCommMonoid M] [Module R M] [IsCancelAdd R]
    [IsLimitFlat R M] : IsCancelAdd M := by
  have hleft : ∀ z x y : M, z + x = z + y → x = y := fun z x y h ↦ by
    have hrs : ∑ i : Fin 3, (![(1 : R), 0, 1] i) • (![x, y, z] i) =
        ∑ i : Fin 3, (![(0 : R), 1, 1] i) • (![x, y, z] i) := by
      simp [Fin.sum_univ_three, add_comm x z, add_comm y z, h]
    obtain ⟨n, a, w, hvw, ha⟩ := IsLimitFlat.isRectifiableRelation hrs
    have ha01 (j : Fin n) : a 0 j = a 1 j := by
      simpa [Fin.sum_univ_three] using ha j
    calc
      x = ![x, y, z] 0 := rfl
      _ = ∑ j, a 0 j • w j := hvw 0
      _ = ∑ j, a 1 j • w j := Finset.sum_congr rfl fun j _ ↦ by rw [ha01 j]
      _ = y := (hvw 1).symm
  exact
    { add_left_cancel := hleft
      add_right_cancel := fun z {_ _} h ↦ hleft z _ _ (by simpa [add_comm] using h) }

/-- If `R` is zero-sum-free (`∀ a b : R, a + b = 0 → a = 0`), then so is any limit-flat
`R`-semimodule `M`. -/
theorem IsLimitFlat.eq_zero_of_add_eq_zero {M : Type v} [AddCommMonoid M] [Module R M]
    [IsLimitFlat R M] (hR : ∀ a b : R, a + b = 0 → a = 0) {x y : M} (hxy : x + y = 0) :
    x = 0 := by
  have hrs : ∑ i : Fin 2, (![(1 : R), 1] i) • (![x, y] i) =
      ∑ i : Fin 2, (![(0 : R), 0] i) • (![x, y] i) := by simp [Fin.sum_univ_two, hxy]
  obtain ⟨n, a, w, hvw, ha⟩ := IsLimitFlat.isRectifiableRelation hrs
  have ha0 (j : Fin n) : a 0 j = 0 := hR (a 0 j) (a 1 j) (by simpa [Fin.sum_univ_two] using ha j)
  calc
    x = ![x, y] 0 := rfl
    _ = ∑ j, a 0 j • w j := hvw 0
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [ha0 j, zero_smul]

/-- Any limit-flat semimodule over a zero-sum-free commutative semiring is zero-sum-free. -/
theorem IsLimitFlat.isZeroSumFree {M : Type v} [AddCommMonoid M] [Module R M] [IsZeroSumFree R]
    [IsLimitFlat R M] : IsZeroSumFree M :=
  IsZeroSumFree.of_comm fun {_ _} hab ↦
    IsLimitFlat.eq_zero_of_add_eq_zero (R := R)
      (fun _ _ ↦ IsZeroSumFree.eq_zero_of_add_eq_zero_left) hab

/-- Any `R`-linear retract of a limit-flat `R`-semimodule is limit-flat. -/
theorem IsLimitFlat.of_retract {M : Type v} {N : Type w} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [IsLimitFlat R N] (i : M →ₗ[R] N) (r : N →ₗ[R] M)
    (hri : r ∘ₗ i = .id) : IsLimitFlat R M := by
  rw [isLimitFlat_iff_rectifiable]
  intro m u v x hx
  have hxN : ∑ k, u k • i (x k) = ∑ k, v k • i (x k) := by
    simpa only [map_sum, map_smul] using congrArg i hx
  obtain ⟨n, a, y, hy, ha⟩ := IsLimitFlat.isRectifiableRelation hxN
  refine ⟨n, a, fun j ↦ r (y j), fun k ↦ ?_, ha⟩
  calc
    x k = r (i (x k)) := (LinearMap.congr_fun hri (x k)).symm
    _ = r (∑ j, a k j • y j) := congrArg r (hy k)
    _ = ∑ j, a k j • r (y j) := by rw [map_sum]; simp only [map_smul]

/-- Transfer of `Module.IsLimitFlat` along an `R`-linear equivalence. -/
theorem IsLimitFlat.of_linearEquiv {M : Type v} {N : Type w} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [IsLimitFlat R M] (e : M ≃ₗ[R] N) : IsLimitFlat R N :=
  IsLimitFlat.of_retract e.symm.toLinearMap e.toLinearMap (LinearMap.ext e.apply_symm_apply)

/-- `Module.IsLimitFlat` is invariant under `R`-linear equivalence. -/
theorem IsLimitFlat.equiv_iff {M : Type v} {N : Type w} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) : IsLimitFlat R M ↔ IsLimitFlat R N :=
  ⟨fun _ ↦ IsLimitFlat.of_linearEquiv e, fun _ ↦ IsLimitFlat.of_linearEquiv e.symm⟩

/-- Every subsingleton `R`-semimodule is limit-flat. -/
instance IsLimitFlat.instSubsingleton {M : Type v} [AddCommMonoid M] [Module R M] [Subsingleton M] :
    IsLimitFlat R M :=
  isLimitFlat_iff_rectifiable.mpr fun _ _ _ _ _ ↦
    ⟨0, 0, Fin.elim0, fun _ ↦ Subsingleton.elim _ _, fun j ↦ j.elim0⟩

/-- Binary products of limit-flat `R`-semimodules are limit-flat. -/
instance IsLimitFlat.instProd {M : Type v} {N : Type w} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [IsLimitFlat R M] [IsLimitFlat R N] :
    IsLimitFlat R (M × N) := by
  rw [isLimitFlat_iff_rectifiable]
  intro m r s x hx
  have hx1 : ∑ i, r i • (x i).1 = ∑ i, s i • (x i).1 := by
    simpa only [map_sum, map_smul, LinearMap.fst_apply] using congrArg (LinearMap.fst R M N) hx
  have hx2 : ∑ i, r i • (x i).2 = ∑ i, s i • (x i).2 := by
    simpa only [map_sum, map_smul, LinearMap.snd_apply] using congrArg (LinearMap.snd R M N) hx
  obtain ⟨n₁, a₁, y₁, hx₁, ha₁⟩ := IsLimitFlat.isRectifiableRelation hx1
  obtain ⟨n₂, a₂, y₂, hx₂, ha₂⟩ := IsLimitFlat.isRectifiableRelation hx2
  refine ⟨n₁ + n₂, Matrix.of fun i ↦ Fin.append (a₁ i) (a₂ i),
    Fin.append (fun j ↦ (y₁ j, 0)) (fun j ↦ (0, y₂ j)), fun i ↦ ?_, fun j ↦ ?_⟩
  · apply Prod.ext
    · calc
        (x i).1 = ∑ j₁, a₁ i j₁ • y₁ j₁ := hx₁ i
        _ = (∑ j₁ : Fin n₁, a₁ i j₁ • y₁ j₁) + ∑ j₂ : Fin n₂, a₂ i j₂ • (0 : M) := by simp
        _ = (∑ j : Fin (n₁ + n₂), Fin.append (a₁ i) (a₂ i) j •
              Fin.append (fun l ↦ (y₁ l, (0 : N))) (fun l ↦ ((0 : M), y₂ l)) j).1 := by
          rw [Prod.fst_sum, Fin.sum_univ_add]
          simp [Fin.append_left, Fin.append_right]
    · calc
        (x i).2 = ∑ j₂, a₂ i j₂ • y₂ j₂ := hx₂ i
        _ = (∑ j₁ : Fin n₁, a₁ i j₁ • (0 : N)) + ∑ j₂ : Fin n₂, a₂ i j₂ • y₂ j₂ := by simp
        _ = (∑ j : Fin (n₁ + n₂), Fin.append (a₁ i) (a₂ i) j •
              Fin.append (fun l ↦ (y₁ l, (0 : N))) (fun l ↦ ((0 : M), y₂ l)) j).2 := by
          rw [Prod.snd_sum, Fin.sum_univ_add]
          simp [Fin.append_left, Fin.append_right]
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simpa [Fin.append_left] using ha₁ j₁
    · simpa [Fin.append_right] using ha₂ j₂

private theorem isLimitFlat_fin_pi : ∀ (n : ℕ) {G : Fin n → Type v} [∀ k, AddCommMonoid (G k)]
    [∀ k, Module R (G k)] [∀ k, IsLimitFlat R (G k)], IsLimitFlat R (∀ k, G k)
  | 0, _, _, _, _ => inferInstance
  | n + 1, G, _, _, _ => by
    have : IsLimitFlat R (∀ k : Fin n, G k.castSucc) := isLimitFlat_fin_pi n
    let e : (G (Fin.last n) × ∀ k : Fin n, G k.castSucc) ≃ₗ[R] ∀ k : Fin (n + 1), G k :=
      { toFun := fun p ↦ Fin.snoc p.2 p.1
        invFun := fun f ↦ (f (Fin.last n), Fin.init f)
        left_inv := fun p ↦ Prod.ext (Fin.snoc_last _ _) (Fin.init_snoc _ _)
        right_inv := fun f ↦ Fin.snoc_init_self f
        map_add' := fun _ _ ↦ funext <| Fin.lastCases (by simp) (fun _ ↦ by simp)
        map_smul' := fun _ _ ↦ funext <| Fin.lastCases (by simp) (fun _ ↦ by simp) }
    exact IsLimitFlat.of_linearEquiv e

/-- Arbitrary direct sums `Π₀ k, G k` of limit-flat `R`-semimodules are limit-flat. -/
instance IsLimitFlat.instDFinsupp {κ : Type v} {G : κ → Type w} [∀ k, AddCommMonoid (G k)]
    [∀ k, Module R (G k)] [∀ k, IsLimitFlat R (G k)] : IsLimitFlat R (Π₀ k, G k) := by
  classical
  rw [isLimitFlat_iff_rectifiable]
  intro m r s x hx
  let S : Finset κ := Finset.univ.biUnion fun i ↦ (x i).support
  let eS := S.equivFin
  let incl : (∀ j : Fin S.card, G (eS.symm j)) →ₗ[R] Π₀ k, G k :=
    ∑ j : Fin S.card, DFinsupp.lsingle (eS.symm j).1 ∘ₗ LinearMap.proj j
  let projS : (Π₀ k, G k) →ₗ[R] ∀ j : Fin S.card, G (eS.symm j) :=
    LinearMap.pi fun j ↦ DFinsupp.lapply (eS.symm j).1
  have hsingle_eq {a b : κ} (hab : a = b) (v : G a) :
      (DFinsupp.single a v) b = hab ▸ v := by
    subst hab; simp
  have hx_eq (i : Fin m) : incl (projS (x i)) = x i := DFinsupp.ext fun k ↦ by
    have heval (f : ∀ j : Fin S.card, G (eS.symm j)) :
        incl f k = ∑ j : Fin S.card, DFinsupp.single (eS.symm j).1 (f j) k := by
      simp only [incl, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        DFinsupp.lsingle_apply]
      rw [DFinsupp.coe_finsetSum, Finset.sum_apply]
    rw [heval]
    by_cases hk : k ∈ S
    · rw [Finset.sum_eq_single (eS ⟨k, hk⟩)
        (fun j _ hj ↦ DFinsupp.single_eq_of_ne fun h : k = (eS.symm j).1 ↦
          hj (eS.symm_apply_eq.mp (Subtype.ext h.symm)))
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hsub : (eS.symm (eS ⟨k, hk⟩)).1 = k := by simp
      have hdep : ∀ {a b : κ} (hab : a = b), hab ▸ x i a = x i b := by
        intro a b hab; subst hab; rfl
      exact (hsingle_eq hsub (projS (x i) (eS ⟨k, hk⟩))).trans (hdep hsub)
    · rw [Finset.sum_eq_zero fun j _ ↦
        DFinsupp.single_eq_of_ne fun h : k = (eS.symm j).1 ↦ hk (h ▸ (eS.symm j).2)]
      symm; by_contra hxk
      exact hk (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, (DFinsupp.mem_support_toFun _ _).mpr hxk⟩)
  have : IsLimitFlat R (∀ j : Fin S.card, G (eS.symm j)) := isLimitFlat_fin_pi S.card
  have hrsS : ∑ i, r i • projS (x i) = ∑ i, s i • projS (x i) := by
    simpa only [map_sum, map_smul] using congrArg projS hx
  obtain ⟨n, a, y, hy, ha⟩ := IsLimitFlat.isRectifiableRelation hrsS
  refine ⟨n, a, fun j ↦ incl (y j), fun i ↦ ?_, ha⟩
  calc
    x i = incl (projS (x i)) := (hx_eq i).symm
    _ = incl (∑ j, a i j • y j) := congrArg incl (hy i)
    _ = ∑ j, a i j • incl (y j) := by rw [map_sum]; simp only [map_smul]

/-- Direct sums `DirectSum κ G` of limit-flat `R`-semimodules are limit-flat. -/
instance IsLimitFlat.instDirectSum {κ : Type v} {G : κ → Type w} [∀ k, AddCommMonoid (G k)]
    [∀ k, Module R (G k)] [∀ k, IsLimitFlat R (G k)] : IsLimitFlat R (DirectSum κ G) :=
  inferInstanceAs (IsLimitFlat R (Π₀ (i : κ), G i))

/-- Finitely supported function modules `κ →₀ M` with limit-flat fiber `M` are limit-flat. -/
instance IsLimitFlat.instFinsupp {κ : Type v} {M : Type w} [AddCommMonoid M] [Module R M]
    [IsLimitFlat R M] : IsLimitFlat R (κ →₀ M) := by
  classical
  exact IsLimitFlat.of_linearEquiv (finsuppLequivDFinsupp R).symm

private noncomputable def baseChangeCancel (S : Type w) [CommSemiring S] [Algebra R S]
    (M : Type v) [AddCommMonoid M] [Module R M] (P : Type w) [AddCommMonoid P]
    [Module R P] [Module S P] [IsScalarTower R S P] :
    ((S ⊗[R] M) ⊗[S] P) ≃ₗ[R] (M ⊗[R] P) :=
  (TensorProduct.comm S (S ⊗[R] M) P).restrictScalars R ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange R S S P M).restrictScalars R ≪≫ₗ
    TensorProduct.comm R P M

/-- Base change `S ⊗[R] M` of a limit-flat `R`-semimodule `M` along a commutative `R`-algebra `S`
is limit-flat over `S`. -/
instance IsLimitFlat.instBaseChange (S : Type w) [CommSemiring S] [Algebra R S] {M : Type v}
    [AddCommMonoid M] [Module R M] [IsLimitFlat R M] : IsLimitFlat S (S ⊗[R] M) := by
  refine ⟨fun N₁ N₂ _ _ _ _ f g ↦ ?_⟩
  let _ : Module R N₁ := Module.compHom N₁ (algebraMap R S)
  let _ : Module R N₂ := Module.compHom N₂ (algebraMap R S)
  have : IsScalarTower R S N₁ := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R S N₂ := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let fR : N₁ →ₗ[R] N₂ := f.restrictScalars R
  let gR : N₁ →ₗ[R] N₂ := g.restrictScalars R
  have : IsScalarTower R S (LinearMap.eqLocus f g) :=
    ⟨fun r s x ↦ Subtype.ext (smul_assoc r s (x : N₁))⟩
  let eqLocusEquiv : LinearMap.eqLocus f g ≃ₗ[R] LinearMap.eqLocus fR gR :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eDom : (S ⊗[R] M) ⊗[S] LinearMap.eqLocus f g ≃ₗ[R] M ⊗[R] LinearMap.eqLocus fR gR :=
    baseChangeCancel S M (LinearMap.eqLocus f g) ≪≫ₗ eqLocusEquiv.lTensor M
  have hnat {P Q : Type w} [AddCommMonoid P] [Module R P] [Module S P] [IsScalarTower R S P]
      [AddCommMonoid Q] [Module R Q] [Module S Q] [IsScalarTower R S Q]
      (h : P →ₗ[S] Q) (z : (S ⊗[R] M) ⊗[S] P) :
      baseChangeCancel S M Q (h.lTensor (S ⊗[R] M) z) =
        (h.restrictScalars R).lTensor M (baseChangeCancel S M P z) := by
    refine TensorProduct.inductionOn z (fun sm p ↦ ?_) (fun _ _ hx hy ↦ by
      rw [map_add, map_add, hx, hy, map_add, map_add])
    refine TensorProduct.inductionOn sm (fun s m ↦ ?_) (fun _ _ hx hy ↦ by
      rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, ← map_add, ← map_add,
        ← TensorProduct.add_tmul])
    change m ⊗ₜ[R] (s • h p) = m ⊗ₜ[R] h (s • p)
    rw [map_smul]
  let eCod : LinearMap.eqLocus (f.lTensor (S ⊗[R] M)) (g.lTensor (S ⊗[R] M)) ≃ₗ[R]
      LinearMap.eqLocus (fR.lTensor M) (gR.lTensor M) :=
    { toFun := fun z ↦ ⟨baseChangeCancel S M N₁ z.1, LinearMap.mem_eqLocus.mpr <| by
        rw [← hnat f z.1, ← hnat g z.1, LinearMap.mem_eqLocus.mp z.2]⟩
      invFun := fun z ↦ ⟨(baseChangeCancel S M N₁).symm z.1, LinearMap.mem_eqLocus.mpr <|
        (baseChangeCancel S M N₂).injective <| by
          rw [hnat f, hnat g, LinearEquiv.apply_symm_apply]; exact LinearMap.mem_eqLocus.mp z.2⟩
      left_inv := fun z ↦ Subtype.ext ((baseChangeCancel S M N₁).symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext ((baseChangeCancel S M N₁).apply_symm_apply z.1)
      map_add' := fun x y ↦ Subtype.ext (map_add (baseChangeCancel S M N₁) x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (baseChangeCancel S M N₁) r x.1) }
  have hcomm (w : (S ⊗[R] M) ⊗[S] LinearMap.eqLocus f g) :
      eCod (TensorProduct.eqLocusMap (S ⊗[R] M) f g w) =
        TensorProduct.eqLocusMap M fR gR (eDom w) := by
    refine Subtype.ext ?_
    change baseChangeCancel S M N₁ ((LinearMap.eqLocus f g).subtype.lTensor (S ⊗[R] M) w) =
      ((LinearMap.eqLocus fR gR).subtype.lTensor M)
        ((eqLocusEquiv.toLinearMap.lTensor M) (baseChangeCancel S M (LinearMap.eqLocus f g) w))
    rw [hnat (LinearMap.eqLocus f g).subtype w, ← LinearMap.lTensor_comp_apply]
    rfl
  refine (Function.Bijective.of_comp_iff' eCod.bijective _).mp ?_
  rw [show ⇑eCod ∘ ⇑(TensorProduct.eqLocusMap (S ⊗[R] M) f g) =
    ⇑(TensorProduct.eqLocusMap M fR gR) ∘ ⇑eDom from funext hcomm]
  exact (IsLimitFlat.eqLocusMap_bijective M fR gR).comp eDom.bijective

/-- Transitivity of limit-flatness along scalar towers `R → S → N`: if `S` is limit-flat over `R`
and `N` is limit-flat over `S`, then `N` is limit-flat over `R`. -/
theorem IsLimitFlat.trans (S : Type v) {N : Type w} [CommSemiring S] [Algebra R S]
    [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    [IsLimitFlat R S] [IsLimitFlat S N] : IsLimitFlat R N := by
  classical
  rw [isLimitFlat_iff_rectifiable]
  intro m r s x hx
  have hxS : ∑ i, algebraMap R S (r i) • x i = ∑ i, algebraMap R S (s i) • x i := by
    simpa only [algebraMap_smul] using hx
  obtain ⟨n, b, y, hxy, hb⟩ := IsLimitFlat.isRectifiableRelation (R := S) (M := N) hxS
  have hbR (j : Fin n) : ∑ i, r i • b i j = ∑ i, s i • b i j := by
    simpa only [Algebra.smul_def] using hb j
  choose k c t hct hrc using fun j ↦ IsLimitFlat.isRectifiableRelation (R := R) (M := S) (hbR j)
  let eIdx : (Σ j : Fin n, Fin (k j)) ≃ Fin (Fintype.card (Σ j : Fin n, Fin (k j))) :=
    Fintype.equivFin _
  refine ⟨_, Matrix.of fun i p ↦ c (eIdx.symm p).1 i (eIdx.symm p).2,
    fun p ↦ t (eIdx.symm p).1 (eIdx.symm p).2 • y (eIdx.symm p).1, fun i ↦ ?_,
    fun p ↦ hrc (eIdx.symm p).1 (eIdx.symm p).2⟩
  have hsum : ∑ p, c (eIdx.symm p).1 i (eIdx.symm p).2 •
      (t (eIdx.symm p).1 (eIdx.symm p).2 • y (eIdx.symm p).1) =
      ∑ q : Σ j : Fin n, Fin (k j), c q.1 i q.2 • (t q.1 q.2 • y q.1) :=
    (Fintype.sum_equiv eIdx (fun q ↦ c q.1 i q.2 • (t q.1 q.2 • y q.1))
      (fun p ↦ c (eIdx.symm p).1 i (eIdx.symm p).2 •
        (t (eIdx.symm p).1 (eIdx.symm p).2 • y (eIdx.symm p).1))
      fun q ↦ by rw [eIdx.symm_apply_apply]).symm
  simp only [Matrix.of_apply]
  rw [hsum, Fintype.sum_sigma, hxy i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hct' : b i j = ∑ l, c j i l • t j l := hct j i
  rw [hct', Finset.sum_smul]
  exact Finset.sum_congr rfl fun l _ ↦ smul_assoc (c j i l) (t j l) (y j)

/-- Tensor products `M ⊗[R] N` of limit-flat `R`-semimodules are limit-flat. -/
instance IsLimitFlat.instTensorProduct {M : Type v} {N : Type w} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [IsLimitFlat R M] [IsLimitFlat R N] :
    IsLimitFlat R (M ⊗[R] N) := by
  refine ⟨fun P₁ P₂ _ _ _ _ f g ↦ ?_⟩
  let assoc (Q : Type u) [AddCommMonoid Q] [Module R Q] :
      (M ⊗[R] N) ⊗[R] Q ≃ₗ[R] M ⊗[R] (N ⊗[R] Q) :=
    TensorProduct.assoc R M N Q
  have hnat {Q₁ Q₂ : Type u} [AddCommMonoid Q₁] [Module R Q₁] [AddCommMonoid Q₂] [Module R Q₂]
      (h : Q₁ →ₗ[R] Q₂) (z : (M ⊗[R] N) ⊗[R] Q₁) :
      assoc Q₂ (h.lTensor (M ⊗[R] N) z) = (h.lTensor N).lTensor M (assoc Q₁ z) := by
    refine TensorProduct.inductionOn z (fun mn q ↦ ?_) (fun _ _ hx hy ↦ by
      rw [map_add, map_add, hx, hy, map_add, map_add])
    refine TensorProduct.inductionOn mn (fun _ _ ↦ rfl) fun x₁ x₂ hx hy ↦ ?_
    rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, map_add, map_add]
  let eCod : LinearMap.eqLocus (f.lTensor (M ⊗[R] N)) (g.lTensor (M ⊗[R] N)) ≃ₗ[R]
      LinearMap.eqLocus ((f.lTensor N).lTensor M) ((g.lTensor N).lTensor M) :=
    { toFun := fun z ↦ ⟨assoc P₁ z.1, LinearMap.mem_eqLocus.mpr <| by
        rw [← hnat f z.1, ← hnat g z.1, LinearMap.mem_eqLocus.mp z.2]⟩
      invFun := fun z ↦ ⟨(assoc P₁).symm z.1, LinearMap.mem_eqLocus.mpr <|
        (assoc P₂).injective <| by
          rw [hnat f, hnat g, LinearEquiv.apply_symm_apply]; exact LinearMap.mem_eqLocus.mp z.2⟩
      left_inv := fun z ↦ Subtype.ext ((assoc P₁).symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext ((assoc P₁).apply_symm_apply z.1)
      map_add' := fun x y ↦ Subtype.ext (map_add (assoc P₁) x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (assoc P₁) r x.1) }
  have hmid : Function.Bijective (TensorProduct.eqLocusMap M (f.lTensor N) (g.lTensor N) ∘ₗ
      (TensorProduct.eqLocusMap N f g).lTensor M ∘ₗ
      (assoc (LinearMap.eqLocus f g)).toLinearMap) := by
    refine (IsLimitFlat.eqLocusMap_bijective M (f.lTensor N) (g.lTensor N)).comp ?_
    let eN := LinearEquiv.ofBijective (TensorProduct.eqLocusMap N f g)
      (IsLimitFlat.eqLocusMap_bijective N f g)
    have heN : (TensorProduct.eqLocusMap N f g).lTensor M = (eN.lTensor M).toLinearMap := rfl
    rw [LinearMap.coe_comp, heN]
    exact (eN.lTensor M).bijective.comp (assoc _).bijective
  have hcomm (w : (M ⊗[R] N) ⊗[R] LinearMap.eqLocus f g) :
      eCod (TensorProduct.eqLocusMap (M ⊗[R] N) f g w) =
        (TensorProduct.eqLocusMap M (f.lTensor N) (g.lTensor N) ∘ₗ
          (TensorProduct.eqLocusMap N f g).lTensor M ∘ₗ
          (assoc (LinearMap.eqLocus f g)).toLinearMap) w := by
    refine Subtype.ext ?_
    change assoc P₁ ((LinearMap.eqLocus f g).subtype.lTensor (M ⊗[R] N) w) =
      ((LinearMap.eqLocus (f.lTensor N) (g.lTensor N)).subtype.lTensor M ∘ₗ
        (TensorProduct.eqLocusMap N f g).lTensor M) (assoc (LinearMap.eqLocus f g) w)
    rw [hnat (LinearMap.eqLocus f g).subtype w, ← LinearMap.lTensor_comp]
    rfl
  refine (Function.Bijective.of_comp_iff' eCod.bijective _).mp ?_
  rw [show ⇑eCod ∘ ⇑(TensorProduct.eqLocusMap (M ⊗[R] N) f g) = _ from funext hcomm]
  exact hmid

/-- Directed colimits `Module.DirectLimit G f` of limit-flat `R`-semimodules are limit-flat. -/
instance IsLimitFlat.instDirectLimit {ι : Type v} [DecidableEq ι] [Preorder ι] [IsDirectedOrder ι]
    {G : ι → Type w} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
    {f : ∀ i j, i ≤ j → G i →ₗ[R] G j} [DirectedSystem G (f · · ·)]
    [∀ i, IsLimitFlat R (G i)] : IsLimitFlat R (Module.DirectLimit G f) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · infer_instance
  · rw [isLimitFlat_iff_rectifiable]
    intro m r s x hx
    have hex : ∀ k : ℕ, (hk : k ≤ m) → ∃ (i₀ : ι) (x₀ : Fin k → G i₀),
        ∀ l : Fin k, Module.DirectLimit.of R ι G f i₀ (x₀ l) = x ⟨l.1, l.2.trans_le hk⟩ := by
      intro k hk
      induction k with
      | zero => exact ⟨hNonempty.some, Fin.elim0, fun l ↦ l.elim0⟩
      | succ k ih =>
        obtain ⟨i₁, x₁, hx₁⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨i₂, y₂, hy₂⟩ := Module.DirectLimit.exists_of (x ⟨k, hk⟩)
        obtain ⟨i₀, hi₁, hi₂⟩ := exists_ge_ge i₁ i₂
        refine ⟨i₀, Fin.snoc (fun l ↦ f i₁ i₀ hi₁ (x₁ l)) (f i₂ i₀ hi₂ y₂), fun l ↦ ?_⟩
        refine Fin.lastCases ?_ (fun l' ↦ ?_) l
        · simp [Fin.snoc_last, hy₂]
        · simp [Fin.snoc_castSucc, hx₁ l']
    obtain ⟨i₀, x₀, hx₀⟩ := hex m le_rfl
    have heq_of : Module.DirectLimit.of R ι G f i₀ (∑ l, r l • x₀ l) =
        Module.DirectLimit.of R ι G f i₀ (∑ l, s l • x₀ l) := by
      simpa only [map_sum, map_smul, hx₀] using hx
    obtain ⟨i₁, hi₀₁, hfi₁⟩ := Module.DirectLimit.exists_eq_of_of_eq heq_of
    have hrs₁ : ∑ l, r l • f i₀ i₁ hi₀₁ (x₀ l) = ∑ l, s l • f i₀ i₁ hi₀₁ (x₀ l) := by
      simpa only [map_sum, map_smul] using hfi₁
    obtain ⟨n, a, y, hy, ha⟩ := IsLimitFlat.isRectifiableRelation (M := G i₁) hrs₁
    refine ⟨n, a, fun j ↦ Module.DirectLimit.of R ι G f i₁ (y j), fun l ↦ ?_, ha⟩
    calc
      x l = Module.DirectLimit.of R ι G f i₀ (x₀ l) := (hx₀ l).symm
      _ = Module.DirectLimit.of R ι G f i₁ (f i₀ i₁ hi₀₁ (x₀ l)) :=
        (Module.DirectLimit.of_f (i := i₀) (j := i₁) (hij := hi₀₁) (x := x₀ l)).symm
      _ = Module.DirectLimit.of R ι G f i₁ (∑ j, a l j • y j) :=
        congrArg (Module.DirectLimit.of R ι G f i₁) (hy l)
      _ = ∑ j, a l j • Module.DirectLimit.of R ι G f i₁ (y j) := by
        rw [map_sum]; simp only [map_smul]

/-- Any localization `S` of a commutative semiring `R` at a submonoid `W` is limit-flat over `R`. -/
theorem _root_.IsLocalization.isLimitFlat (W : Submonoid R) (S : Type v) [CommSemiring S]
    [Algebra R S] [IsLocalization W S] : IsLimitFlat R S := by
  rw [isLimitFlat_iff_rectifiable]
  intro m r s x hx
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite W x
  choose c hc using hd
  have hxd (i : Fin m) : x i = c i • IsLocalization.mk' S 1 d := by
    apply (IsLocalization.map_units S d).mul_right_injective
    calc
      algebraMap R S d * x i = (d : R) • x i := (Algebra.smul_def _ _).symm
      _ = algebraMap R S (c i) := (hc i).symm
      _ = algebraMap R S d * (c i • IsLocalization.mk' S 1 d) := by
        rw [Algebra.smul_def, mul_left_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one,
          IsLocalization.mk'_self, mul_one]
  have hmk : IsLocalization.mk' S (∑ i, r i * c i) d = IsLocalization.mk' S (∑ i, s i * c i) d := by
    have h1 (v : Fin m → R) : ∑ i, v i • x i = IsLocalization.mk' S (∑ i, v i * c i) d := by
      calc
        ∑ i, v i • x i = (∑ i, v i * c i) • IsLocalization.mk' S 1 d := by
          simp_rw [hxd, smul_smul, Finset.sum_smul]
        _ = IsLocalization.mk' S (∑ i, v i * c i) d := by
          rw [Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]
    rw [← h1 r, ← h1 s, hx]
  obtain ⟨u, hu⟩ := IsLocalization.eq.mp hmk
  have hu' : ∑ i, r i * ((u : R) * (d : R) * c i) = ∑ i, s i * ((u : R) * (d : R) * c i) := by
    have hmul : (u : R) * ((d : R) * ∑ i, r i * c i) = (u : R) * ((d : R) * ∑ i, s i * c i) := hu
    simp only [Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun i _ ↦ by ring).trans (hmul.trans ?_)
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨1, fun i _ ↦ (u : R) * (d : R) * c i, fun _ ↦ IsLocalization.mk' S 1 (u * d * d),
    fun i ↦ ?_, fun _ ↦ hu'⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [hxd i, Algebra.smul_def, Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, mul_one, IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap R S) (by simp [Submonoid.coe_mul]; ring)

/-- Any localized semimodule `M'` of a limit-flat `R`-semimodule `M` at `W : Submonoid R` is
limit-flat over `R`. -/
theorem _root_.IsLocalizedModule.isLimitFlat (W : Submonoid R) {M : Type v} {M' : Type w}
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] (f : M →ₗ[R] M')
    [IsLocalizedModule W f] [IsLimitFlat R M] : IsLimitFlat R M' := by
  have : IsLimitFlat R (Localization W) := IsLocalization.isLimitFlat W (Localization W)
  have : IsLimitFlat (Localization W) (Localization W ⊗[R] M) := inferInstance
  have : IsLimitFlat R (Localization W ⊗[R] M) :=
    IsLimitFlat.trans (Localization W)
  let e : Localization W ⊗[R] M ≃ₗ[R] M' :=
    (LocalizedModule.equivTensorProduct W M).symm.restrictScalars R ≪≫ₗ IsLocalizedModule.iso W f
  exact IsLimitFlat.of_linearEquiv e

/-- Any localized semimodule `M'` of a limit-flat `R`-semimodule `M` over a localization `S` of `R`
at `W` is limit-flat over `S`. -/
theorem _root_.IsLocalizedModule.isLimitFlat_of_isLocalization (W : Submonoid R) (S : Type w₁)
    [CommSemiring S] [Algebra R S] [IsLocalization W S] {M : Type v} {M' : Type w}
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] [Module S M']
    [IsScalarTower R S M'] (f : M →ₗ[R] M') [IsLocalizedModule W f] [IsLimitFlat R M] :
    IsLimitFlat S M' :=
  IsLimitFlat.of_linearEquiv (IsLocalizedModule.isBaseChange W S f).equiv

end ConsequencesAndPermanence

section ProjectiveAndFlat

variable {R : Type u} [CommSemiring R]

/-- Every finitely generated projective `R`-semimodule admits a split finite coequalizer
presentation `R^n ⇉ R^n → M` by `(id, s ∘ₗ p)`. -/
theorem exists_isCoequalizerPresentation_of_projective (M : Type v) [AddCommMonoid M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (s : M →ₗ[R] (Fin n → R)) (p : (Fin n → R) →ₗ[R] M),
      p ∘ₗ s = .id ∧ LinearMap.IsCoequalizerPresentation .id (s ∘ₗ p) p := by
  obtain ⟨n, p, s, hp, -, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine ⟨n, s, p, hps, ?_, hp, fun Q _ _ g hg ↦ ⟨g ∘ₗ s, ?_⟩⟩
  · rw [LinearMap.comp_id, ← LinearMap.comp_assoc, hps, LinearMap.id_comp]
  · rw [LinearMap.comp_assoc, ← hg, LinearMap.comp_id]

/-- Every projective `R`-semimodule over a commutative semiring is limit-flat. -/
instance IsLimitFlat.of_projective {M : Type v} [AddCommMonoid M] [Module R M]
    [Module.Projective R M] : IsLimitFlat R M := by
  obtain ⟨F, _, _, _, i, s, hsi⟩ := Module.Projective.iff_split.mp ‹Module.Projective R M›
  exact IsLimitFlat.of_retract i s hsi

/-- Every finitely presented limit-flat `R`-semimodule (given by a finite coequalizer presentation
`p, q : (Fin k → R) →ₗ[R] (Fin m → R)` and `π : (Fin m → R) →ₗ[R] M`) is projective. -/
theorem projective_of_isCoequalizerPresentation_of_isLimitFlat {M : Type v} [AddCommMonoid M]
    [Module R M] {k m : ℕ} {p q : (Fin k → R) →ₗ[R] (Fin m → R)} {π : (Fin m → R) →ₗ[R] M}
    (hπ : LinearMap.IsCoequalizerPresentation p q π) [IsLimitFlat R M] :
    Module.Projective R M := by
  have hrect := (isLimitFlat_iff_rectifiable (R := R) (M := M)).mp inferInstance
  obtain ⟨n, g, h, hhg, hgp⟩ := exists_factorization_of_comp_eq hrect p q π hπ.1
  obtain ⟨s, hs, -⟩ := hπ.existsUnique_comp_eq g hgp
  refine Module.Projective.of_split s h (LinearMap.ext fun x ↦ ?_)
  obtain ⟨v, rfl⟩ := hπ.2.1 x
  calc
    (h ∘ₗ s) (π v) = h (g v) := congrArg h (LinearMap.congr_fun hs v)
    _ = π v := LinearMap.congr_fun hhg v

/-- For a finitely presented `R`-semimodule (equipped with a finite coequalizer presentation),
limit-flatness is equivalent to projectivity. -/
theorem isLimitFlat_iff_projective_of_isCoequalizerPresentation {M : Type v} [AddCommMonoid M]
    [Module R M] {k m : ℕ} {p q : (Fin k → R) →ₗ[R] (Fin m → R)} {π : (Fin m → R) →ₗ[R] M}
    (hπ : LinearMap.IsCoequalizerPresentation p q π) :
    IsLimitFlat R M ↔ Module.Projective R M :=
  ⟨fun _ ↦ projective_of_isCoequalizerPresentation_of_isLimitFlat hπ, fun _ ↦ inferInstance⟩

/-- Every `R`-semimodule admitting a finite coequalizer presentation is finitely generated. -/
theorem finite_of_isCoequalizerPresentation {M : Type v} [AddCommMonoid M] [Module R M]
    {k m : ℕ} {p q : (Fin k → R) →ₗ[R] (Fin m → R)} {π : (Fin m → R) →ₗ[R] M}
    (hπ : LinearMap.IsCoequalizerPresentation p q π) : Module.Finite R M :=
  Module.Finite.of_surjective π hπ.2.1

/-- An `R`-semimodule `M` is finitely generated and projective if and only if it admits a finite
coequalizer presentation and is limit-flat. -/
theorem finite_and_projective_iff_exists_isCoequalizerPresentation_and_isLimitFlat
    (M : Type v) [AddCommMonoid M] [Module R M] :
    (Module.Finite R M ∧ Module.Projective R M) ↔
      (∃ (k m : ℕ) (p q : (Fin k → R) →ₗ[R] (Fin m → R)) (π : (Fin m → R) →ₗ[R] M),
        LinearMap.IsCoequalizerPresentation p q π) ∧ IsLimitFlat R M := by
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun ⟨⟨_, _, _, _, _, hπ⟩, _⟩ ↦ ?_⟩
  · obtain ⟨n, _, p, _, hπ⟩ := exists_isCoequalizerPresentation_of_projective (R := R) M
    exact ⟨⟨n, n, .id, _, p, hπ⟩, inferInstance⟩
  · exact ⟨finite_of_isCoequalizerPresentation hπ,
      projective_of_isCoequalizerPresentation_of_isLimitFlat hπ⟩

end ProjectiveAndFlat

section Witnesses

/-- Positive non-ring witness: `ℕ` over `ℕ` is nontrivial, limit-flat, additively cancellative, and
zero-sum-free. -/
theorem isLimitFlat_nat_cancel_zeroSumFree_witness :
    Nontrivial ℕ ∧ IsLimitFlat ℕ ℕ ∧ IsCancelAdd ℕ ∧ IsZeroSumFree ℕ :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Sharpness witness: `ℚ` over `ℤ` is nontrivial and limit-flat, but not projective (showing finite
presentation cannot be dropped in `projective_of_isCoequalizerPresentation_of_isLimitFlat`). -/
theorem isLimitFlat_and_not_projective_rat :
    Nontrivial ℚ ∧ IsLimitFlat ℤ ℚ ∧ ¬ Module.Projective ℤ ℚ := by
  refine ⟨inferInstance, IsLocalization.isLimitFlat (nonZeroDivisors ℤ) ℚ, fun hProj ↦ ?_⟩
  obtain ⟨s, hs⟩ := hProj.out
  have hs0 : s 1 = 0 := by
    ext q
    by_contra hq
    let k : ℕ := (s 1 q).natAbs
    have hk : 0 < k := Int.natAbs_pos.mpr hq
    have hdiv : ((k + 1 : ℕ) : ℤ) • s ((k + 1 : ℚ)⁻¹) = s 1 := by
      rw [← map_zsmul]
      congr 1
      have hne : (k + 1 : ℚ) ≠ 0 := by positivity
      simpa [zsmul_eq_mul] using mul_inv_cancel₀ hne
    have hcoord : ((k + 1 : ℕ) : ℤ) * s ((k + 1 : ℚ)⁻¹) q = s 1 q := by
      simpa using congrArg (fun f : ℚ →₀ ℤ ↦ f q) hdiv
    have hdvd : (k + 1 : ℕ) ∣ k := by
      refine ⟨(s ((k + 1 : ℚ)⁻¹) q).natAbs, ?_⟩
      have habs := congrArg Int.natAbs hcoord
      rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
      exact habs.symm
    exact Nat.not_lt.mpr (Nat.le_of_dvd hk hdvd) (Nat.lt_succ_self k)
  have h10 : (1 : ℚ) = 0 := by
    have := hs 1
    rw [hs0, map_zero] at this
    exact this.symm
  exact one_ne_zero h10

end Witnesses

end Module

