module

public import PaperLib.LowDimTopology.Bordered.TypeD
public import TauCeti.LowDimTopology.Bordered.TypeA

import TauCeti.Data.Fin.Tuple.Basic

/-!
# Strictly Unital Type `A` Modules and Restricted `A∞` Box-Tensor Differentials

This module establishes the foundations for restricted Type `A`–Type `D` box tensor products:
`LinearMap.homologyCongr` for equal square-zero endomorphisms, strictly unital ungraded right `A∞`
modules over idempotent families (`IsIdempotentUnital`) with their Stasheff right-idempotent
equivariance identities (`act_zero_smul_idem`, `smul_idem_act_succ`), block-matrix height bounds
for upper-triangular cones (`exists_lt_fromBlocks`, `matrixAct_fromBlocks_eq_zero_of_lt`),
preservation of `N.boxTensor M` by `N.typeABoxDifferential Mm` under operational boundedness,
`N.IsBounded`, or strict height functions, the resulting restricted square-zero differentials and
box-tensor homology modules, and the identity-morphism unit laws on `N.boxTensor M`.

## Main declarations

* `LinearMap.homologyCongr`, `LinearMap.homologyCongr_def`, `LinearMap.homologyCongr_mk`,
  `LinearMap.homologyCongr_symm_mk`:
  canonical linear equivalence between homologies of equal square-zero endomorphisms.
* `TauCeti.UngradedAInfinityRightModule.IsIdempotentUnital`,
  `TauCeti.UngradedAInfinityRightModule.isIdempotentUnital_iff`,
  `TauCeti.UngradedAInfinityRightModule.isIdempotentUnital_def`,
  `TauCeti.UngradedAInfinityRightModule.IsIdempotentUnital.act_one_apply`,
  `TauCeti.UngradedAInfinityRightModule.act_zero_smul_idem`,
  `TauCeti.UngradedAInfinityRightModule.smul_idem_act_succ`,
  `TauCeti.IsUngradedDGRightModule.isIdempotentUnital_toUngradedAInfinityRightModule`:
  strict unitality over idempotent families and Stasheff right-idempotent equivariance.
* `TauCeti.TypeDStructure.exists_lt_fromBlocks`,
  `TauCeti.TypeDStructure.matrixAct_fromBlocks_eq_zero_of_lt`:
  strict height functions and vanishing of `matrixAct` on upper-triangular block matrices.
* `TauCeti.TypeDStructure.typeABoxDifferential_mem_boxTensor_of_act_eq_zero`,
  `TauCeti.TypeDStructure.typeABoxDifferential_mem_boxTensor_of_isBounded`,
  `TauCeti.TypeDStructure.typeABoxDifferential_mem_boxTensor_of_lt`,
  `TauCeti.TypeDStructure.typeABoxTensorDifferentialOfActEqZero`,
  `TauCeti.TypeDStructure.typeABoxTensorHomologyOfActEqZero`,
  `TauCeti.TypeDStructure.typeABoxTensorDifferentialOfIsBounded`,
  `TauCeti.TypeDStructure.typeABoxTensorDifferentialOfLt`,
  `TauCeti.TypeDStructure.typeABoxTensorHomologyOfLt`,
  `TauCeti.TypeDStructure.typeABoxMap_idMorphism_of_mem_boxTensor_of_act_eq_zero`,
  `TauCeti.TypeDStructure.typeABoxMap_idMorphism_of_mem_boxTensor_of_lt`:
  restricted `A∞` box-tensor differentials, homology modules, and identity-morphism unit laws.
-/

public section

open Finset MulOpposite

namespace LinearMap

section HomologyCongr

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M] {d e : M →ₗ[S] M}

/-- Canonical `S`-linear equivalence between homologies of equal square-zero endomorphisms. -/
noncomputable def homologyCongr (h : d = e) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) :
    d.homology hd ≃ₗ[S] e.homology he :=
  (LinearEquiv.refl S M).homologyEquiv hd he (by simp [h])

/-- Definitional equation for `LinearMap.homologyCongr` via `LinearEquiv.refl`. -/
theorem homologyCongr_def (h : d = e) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) :
    homologyCongr h hd he = (LinearEquiv.refl S M).homologyEquiv hd he (by simp [h]) := (rfl)

/-- Evaluating `LinearMap.homologyCongr` on the homology class of a cycle `z` transports its
kernel membership along `h : d = e`. -/
@[simp]
theorem homologyCongr_mk (h : d = e) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (z : ker d) :
    homologyCongr h hd he (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨z.1, h ▸ z.2⟩ := by
  simp [homologyCongr_def]

/-- Evaluating `(LinearMap.homologyCongr h hd he).symm` on the homology class of a cycle `z`
transports its kernel membership along `h.symm`. -/
@[simp]
theorem homologyCongr_symm_mk (h : d = e) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (z : ker e) :
    (homologyCongr h hd he).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨z.1, h.symm ▸ z.2⟩ := by
  apply (homologyCongr h hd he).injective
  simp

end HomologyCongr

end LinearMap

namespace TauCeti

/-! ### Strictly unital ungraded right `A∞` modules over idempotent families -/

namespace UngradedAInfinityRightModule

section StrictlyUnital
variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] {d : A →ₗ[R] A} {I : Type*}

/-- An ungraded right `A∞` module `Mm` over `(A, d)` is **strictly unital** over `ι : I → A` if
`m₂(m, a) = op a • m` agrees with the right `A`-action on `M` and every `m_{n+1}` (`n ≥ 2`)
vanishes whenever one of its algebra inputs equals `ι s`. -/
structure IsIdempotentUnital (Mm : UngradedAInfinityRightModule d M) (ι : I → A) : Prop where
  /-- The binary operation `m₂ = act 1` coincides with the right `A`-module action on `M`. -/
  act_one (a : Fin 1 → A) (m : M) : Mm.act 1 a m = op (a 0) • m
  /-- Every operation `m_{n+1} = act n` with `2 ≤ n` vanishes when an algebra slot holds `ι s`. -/
  act_eq_zero_of_eq_idem {n : ℕ} (hn : 2 ≤ n) (a : Fin n → A) (r : Fin n) (s : I)
      (ha : a r = ι s) : Mm.act n a = 0

/-- Characterization of `IsIdempotentUnital` as agreement of `act 1` with the right `A`-action
and vanishing of `act n` (`2 ≤ n`) whenever an input slot equals `ι s`. -/
@[simp, grind =] theorem isIdempotentUnital_iff {Mm : UngradedAInfinityRightModule d M}
    {ι : I → A} : Mm.IsIdempotentUnital ι ↔ (∀ (a : Fin 1 → A) (m : M), Mm.act 1 a m = op (a 0) • m)
      ∧ ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (a : Fin n → A) (r : Fin n) (s : I), a r = ι s → Mm.act n a = 0 :=
  ⟨fun h ↦ ⟨h.act_one, fun _ hn a r s ha ↦ h.act_eq_zero_of_eq_idem hn a r s ha⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun hn a r s ha ↦ h₂ hn a r s ha⟩⟩

/-- Propositional equality unfolding `IsIdempotentUnital` into its two defining conditions. -/
theorem isIdempotentUnital_def (Mm : UngradedAInfinityRightModule d M) (ι : I → A) :
    Mm.IsIdempotentUnital ι = ((∀ (a : Fin 1 → A) (m : M), Mm.act 1 a m = op (a 0) • m) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (a : Fin n → A) (r : Fin n) (s : I), a r = ι s → Mm.act n a = 0) :=
  propext isIdempotentUnital_iff

/-- Evaluating `act 1` of a strictly unital module on `fun _ ↦ a` gives `op a • m`. -/
theorem IsIdempotentUnital.act_one_apply {Mm : UngradedAInfinityRightModule d M} {ι : I → A}
    (hM : Mm.IsIdempotentUnital ι) (a : A) (m : M) : Mm.act 1 (fun _ ↦ a) m = op a • m :=
  hM.act_one (fun _ ↦ a) m

/-- Over `[CharP R 2]` with `d (ι s) = 0`, `m₁ = act 0` commutes with `op (ι s) • ·`. -/
theorem act_zero_smul_idem [CharP R 2] {Mm : UngradedAInfinityRightModule d M} {ι : I → A}
    (hι : ∀ s, d (ι s) = 0) (hM : Mm.IsIdempotentUnital ι) (s : I) (m : M) :
    Mm.act 0 Fin.elim0 (op (ι s) • m) = op (ι s) • Mm.act 0 Fin.elim0 m := by
  have hrel := Mm.stasheff 1 (fun _ ↦ ι s) m
  rw [ungradedStasheffComp_def, Fin.sum_univ_two, ungradedStasheffDiff_def, LinearMap.sum_apply,
    Fin.sum_univ_one, ungradedStasheffMul_succ, Fin.sum_univ_zero, LinearMap.zero_apply,
    add_zero] at hrel
  have he0 (f : Fin 0 → A) : f = Fin.elim0 := Subsingleton.elim _ _
  have hdiff : Mm.act 1 (Function.update (fun _ : Fin 1 ↦ ι s) 0 (d (ι s))) m = 0 := by
    rw [hι s, (Mm.act 1).map_coord_zero 0 (Function.update_self 0 0 _), LinearMap.zero_apply]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, he0, hM.act_one_apply, hdiff,
    add_zero] at hrel; exact ((add_eq_zero_iff_eq_of_charTwo R).mp hrel).symm

/-- Over `[CharP R 2]` with `d (ι s) = 0`, `op (ι s) • ·` absorbs into the last algebra slot. -/
theorem smul_idem_act_succ [CharP R 2] {Mm : UngradedAInfinityRightModule d M} {ι : I → A}
    (hι : ∀ s, d (ι s) = 0) (hM : Mm.IsIdempotentUnital ι) (n : ℕ) (a : Fin (n + 1) → A)
    (s : I) (m : M) : op (ι s) • Mm.act (n + 1) a m =
      Mm.act (n + 1) (Function.update a (Fin.last n) (a (Fin.last n) * ι s)) m := by
  have hout {q : ℕ} (hq : q = 1) (f : Fin q → A) (hf : ∀ l, f l = ι s) (y : M) :
      Mm.act q f y = op (ι s) • y := by subst hq; rw [hM.act_one, hf 0]
  cases n with
  | zero => rw [hM.act_one, hM.act_one]; simp [Fin.last_zero, ← mul_smul, ← op_mul]
  | succ k =>
    set b : Fin (k + 3) → A := Fin.snoc a (ι s)
    have hb_last : b (Fin.last (k + 2)) = ι s := Fin.snoc_last _ _
    have hrel := Mm.stasheff (k + 3) b m
    have hcomp : ungradedStasheffComp Mm.act (k + 3) b m = op (ι s) • Mm.act (k + 2) a m := by
      rw [ungradedStasheffComp_def, Finset.sum_eq_single (⟨k + 2, by omega⟩ : Fin (k + 4))]
      · have ha_eq : (fun l : Fin (k + 2) ↦ b ⟨l, by have := l.isLt; omega⟩) = a := funext fun l ↦
          by have hl : (⟨(l : ℕ), by have := l.isLt; omega⟩ : Fin (k + 3)) = l.castSucc := rfl
             simp [b, hl]
        dsimp only; rw [ha_eq]
        exact hout (by omega) _ (fun l ↦ by
          convert hb_last using 2; exact Fin.ext (by simp; have := l.isLt; omega)) _
      · intro p _ hp
        rcases lt_or_gt_of_ne (fun h : (p : ℕ) = k + 2 ↦ hp (Fin.ext h)) with hlt | hgt
        · let r : Fin (k + 3 - (p : ℕ)) := ⟨k + 2 - (p : ℕ), by omega⟩
          have hr : b ⟨(p : ℕ) + (r : ℕ), by omega⟩ = ι s := by
            convert hb_last using 2; exact Fin.ext (by simp [r]; omega)
          rw [hM.act_eq_zero_of_eq_idem (by omega) _ r s hr, LinearMap.zero_apply]
        · let r : Fin (p : ℕ) := ⟨k + 2, by have := p.isLt; omega⟩
          rw [hM.act_eq_zero_of_eq_idem (by omega) _ r s hb_last, LinearMap.zero_apply, map_zero]
      · simp
    have hdiff : ungradedStasheffDiff Mm.act d (k + 3) b m = 0 := by
      rw [ungradedStasheffDiff_def, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rcases eq_or_ne l (Fin.last (k + 2)) with rfl | hl
      · rw [hb_last, hι s, (Mm.act (k + 3)).map_coord_zero _ (Function.update_self _ _ _),
          LinearMap.zero_apply]
      · rw [hM.act_eq_zero_of_eq_idem (by omega) _ (Fin.last (k + 2)) s
          (by rw [Function.update_of_ne hl.symm, hb_last]), LinearMap.zero_apply]
    have hmul : ungradedStasheffMul Mm.act (k + 3) b m =
        Mm.act (k + 2) (Function.update a (Fin.last (k + 1)) (a (Fin.last (k + 1)) * ι s)) m := by
      rw [ungradedStasheffMul_succ, Finset.sum_eq_single (Fin.last (k + 1))]
      · congr 2; rw [show b = Fin.snoc a (ι s) from rfl, Fin.contractNth_castSucc_last_snoc]
        exact funext (Fin.lastCases (by simp) fun j ↦ by
          rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_lt_last j).ne, Fin.init])
      · intro l _ hl; induction l using Fin.lastCases with
        | last => exact absurd rfl hl
        | cast j =>
          rw [hM.act_eq_zero_of_eq_idem (by omega) _ (Fin.last (k + 1)) s
            (by rw [Fin.contractNth_castSucc_castSucc_apply_last, hb_last])]
      · simp
    rw [hcomp, hdiff, hmul, add_zero] at hrel; exact (add_eq_zero_iff_eq_of_charTwo R).mp hrel
end StrictlyUnital
end UngradedAInfinityRightModule

namespace IsUngradedDGRightModule

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [CharP R 2] {d : A →ₗ[R] A} {dM : M →ₗ[R] M}

/-- Over `[CharP R 2]`, every differential right `A`-module is strictly unital over `ι`. -/
theorem isIdempotentUnital_toUngradedAInfinityRightModule (hM : IsUngradedDGRightModule d dM)
    {I : Type*} (ι : I → A) : hM.toUngradedAInfinityRightModule.IsIdempotentUnital ι where
  act_one a m := hM.toUngradedAInfinityRightModule_act_one a m
  act_eq_zero_of_eq_idem {n} hn _ _ _ _ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact DFunLike.congr_fun (hM.toUngradedAInfinityRightModule_act_add_two k) _
end IsUngradedDGRightModule

/-! ### Restriction of `typeABoxDifferential` and identity morphisms to `N.boxTensor M` -/

namespace TypeDStructure

section AmbientHelpers
variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A} {I : Type*} {ι : I → A} {X X' : Type*} [Fintype X] [Fintype X']
  {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}

private def shiftedSumHeight (h : X → ℕ) (h' : X' → ℕ) : X ⊕ X' → ℕ :=
  Sum.elim h fun y ↦ univ.sup h + 1 + h' y

private theorem fromBlocks_lt_shiftedSumHeight {h : X → ℕ}
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) {h' : X' → ℕ}
    (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) (F : Matrix X X' A) (a b : X ⊕ X')
    (hab : Matrix.fromBlocks N.coeff F 0 N'.coeff a b ≠ 0) :
    shiftedSumHeight h h' a < shiftedSumHeight h h' b := by
  have hle (x : X) : h x ≤ univ.sup h := le_sup (f := h) (mem_univ x)
  rcases a with x | x <;> rcases b with y | y <;>
    simp only [shiftedSumHeight, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] at hab ⊢
  exacts [hh x y hab, by have := hle x; omega, by simp at hab, by have := hh' x y hab; omega]

/-- Given strict height functions on `N` and `N'`, the upper-triangular block matrix
`Matrix.fromBlocks N.coeff F 0 N'.coeff` admits a strict height function on `X ⊕ X'`. -/
theorem exists_lt_fromBlocks {h : X → ℕ} (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) {h' : X' → ℕ}
    (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) (F : Matrix X X' A) :
    ∃ h₂ : X ⊕ X' → ℕ, ∀ a b, Matrix.fromBlocks N.coeff F 0 N'.coeff a b ≠ 0 → h₂ a < h₂ b :=
  ⟨shiftedSumHeight h h', fromBlocks_lt_shiftedSumHeight hh hh' F⟩

/-- Under strict height functions on `N` and `N'`, `Mm.matrixAct` vanishes on
`Matrix.fromBlocks N.coeff F 0 N'.coeff` in degrees at least `univ.sup h + univ.sup h' + 2`. -/
theorem matrixAct_fromBlocks_eq_zero_of_lt [DecidableEq X] [DecidableEq X']
    (Mm : UngradedAInfinityRightModule d M)
    {h : X → ℕ} (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) {h' : X' → ℕ}
    (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) (F : Matrix X X' A) (n : ℕ)
    (hn : univ.sup h + univ.sup h' + 2 ≤ n) :
    (Mm.matrixAct (X ⊕ X') n fun _ ↦ Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0 := by
  have hsup : univ.sup (shiftedSumHeight h h') ≤ univ.sup h + univ.sup h' + 1 :=
    Finset.sup_le fun a _ ↦ by
      rcases a with x | y
      · have := le_sup (f := h) (mem_univ x); simp only [shiftedSumHeight, Sum.elim_inl]; omega
      · have := le_sup (f := h') (mem_univ y); simp only [shiftedSumHeight, Sum.elim_inr]; omega
  exact Mm.matrixAct_eq_zero_of_lt (X ⊕ X') (shiftedSumHeight h h') (by omega)
    fun _ ↦ fromBlocks_lt_shiftedSumHeight hh hh' F

end AmbientHelpers

section RestrictedBoxTensor
variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] {d : A →ₗ[R] A} {I : Type*} {ι : I → A}
  {X : Type*} [Fintype X] [DecidableEq X]

private theorem typeABoxDifferential_mem_boxTensor_of_matrixAct_eq_zero [CharP R 2]
    (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0)
    (hM : Mm.IsIdempotentUnital ι) {K : ℕ}
    (hK : ∀ n, K ≤ n → (Mm.matrixAct X n fun _ ↦ N.coeff) = 0) {φ : X → M}
    (hφ : φ ∈ N.boxTensor M) : N.typeABoxDifferential Mm φ ∈ N.boxTensor M := by
  rw [mem_boxTensor_iff] at hφ ⊢; intro z
  rw [N.typeABoxDifferential_apply_eq_sum Mm hK φ z, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx; swap; · exact smul_zero _
  cases n with
  | zero =>
    have hx0 : x 0 = z := by simpa [Fin.last_zero] using hx
    rw [Subsingleton.elim (fun l : Fin 0 ↦ N.coeff (x l.castSucc) (x l.succ)) Fin.elim0,
      hx0, ← Mm.act_zero_smul_idem hι hM, hφ z]
  | succ k =>
    rw [Mm.smul_idem_act_succ hι hM]
    have hlast : N.coeff (x (Fin.last k).castSucc) (x (Fin.last k).succ) * ι (N.idem z) =
        N.coeff (x (Fin.last k).castSucc) (x (Fin.last k).succ) := by
      rw [Fin.succ_last, hx, N.coeff_mul_idem]
    rw [hlast, Function.update_eq_self]

/-- When `M` is operationally bounded, `typeABoxDifferential` preserves `N.boxTensor M`. -/
theorem typeABoxDifferential_mem_boxTensor_of_act_eq_zero [CharP R 2] (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0) (hM : Mm.IsIdempotentUnital ι)
    {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0) {φ : X → M} (hφ : φ ∈ N.boxTensor M) :
    N.typeABoxDifferential Mm φ ∈ N.boxTensor M :=
  typeABoxDifferential_mem_boxTensor_of_matrixAct_eq_zero (K := K) N Mm hι hM
    (fun n hn ↦ by simp [Mm.matrixAct_eq_zero_of_act_eq_zero X (hK n hn)]) hφ

/-- When `N.IsBounded`, `typeABoxDifferential` preserves `N.boxTensor M`. -/
theorem typeABoxDifferential_mem_boxTensor_of_isBounded [CharP R 2] (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0) (hM : Mm.IsIdempotentUnital ι)
    (hN : N.IsBounded) {φ : X → M} (hφ : φ ∈ N.boxTensor M) :
    N.typeABoxDifferential Mm φ ∈ N.boxTensor M := by
  obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
  exact typeABoxDifferential_mem_boxTensor_of_matrixAct_eq_zero (K := K) N Mm hι hM
    (fun n hn ↦ N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero Mm (hK n hn) fun _ ↦ Or.inl rfl) hφ

/-- When `N` admits a strict height function, `typeABoxDifferential` preserves `N.boxTensor M`. -/
theorem typeABoxDifferential_mem_boxTensor_of_lt [CharP R 2] (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0) (hM : Mm.IsIdempotentUnital ι)
    {h : X → ℕ} (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) {φ : X → M} (hφ : φ ∈ N.boxTensor M) :
    N.typeABoxDifferential Mm φ ∈ N.boxTensor M :=
  N.typeABoxDifferential_mem_boxTensor_of_isBounded Mm hι hM (N.isBounded_of_lt h hh) hφ

section Differentials
variable [CharP R 2] (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M)
  (hι : ∀ s, d (ι s) = 0) (hM : Mm.IsIdempotentUnital ι)

/-- Restricted `A∞` box-tensor differential on `N.boxTensor M` for operationally bounded `Mm`. -/
noncomputable def typeABoxTensorDifferentialOfActEqZero {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0) :
    N.boxTensor M →ₗ[R] N.boxTensor M := (N.typeABoxDifferential Mm).restrict fun _ ↦
    N.typeABoxDifferential_mem_boxTensor_of_act_eq_zero Mm hι hM hK

/-- Coercion of `typeABoxTensorDifferentialOfActEqZero` applied to `φ` recovers
`N.typeABoxDifferential Mm φ`. -/
@[simp, grind =] theorem coe_typeABoxTensorDifferentialOfActEqZero_apply {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) (φ : N.boxTensor M) :
    (N.typeABoxTensorDifferentialOfActEqZero Mm hι hM hK φ : X → M) =
      N.typeABoxDifferential Mm φ := (rfl)

/-- Applying `typeABoxTensorDifferentialOfActEqZero` twice to any `φ ∈ N.boxTensor M` gives `0`. -/
@[simp] theorem typeABoxTensorDifferentialOfActEqZero_apply_self {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) (φ : N.boxTensor M) :
    N.typeABoxTensorDifferentialOfActEqZero Mm hι hM hK
      (N.typeABoxTensorDifferentialOfActEqZero Mm hι hM hK φ) = 0 :=
  Subtype.ext (N.typeABoxDifferential_typeABoxDifferential_of_act_eq_zero Mm hK φ)

/-- The restricted `A∞` box-tensor differential of an operationally bounded module squares to 0. -/
theorem typeABoxTensorDifferentialOfActEqZero_comp_self {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0) :
    N.typeABoxTensorDifferentialOfActEqZero Mm hι hM hK ∘ₗ
      N.typeABoxTensorDifferentialOfActEqZero Mm hι hM hK = 0 :=
  LinearMap.ext (N.typeABoxTensorDifferentialOfActEqZero_apply_self Mm hι hM hK)

/-- Homology `H(M ⊠_A N)` for an operationally bounded strictly unital module `Mm`. -/
abbrev typeABoxTensorHomologyOfActEqZero {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0) : Type _ :=
  (N.typeABoxTensorDifferentialOfActEqZero Mm hι hM hK).homology
    (N.typeABoxTensorDifferentialOfActEqZero_comp_self Mm hι hM hK)

/-- Restricted `A∞` box-tensor differential on `N.boxTensor M` when `N.IsBounded`. -/
noncomputable def typeABoxTensorDifferentialOfIsBounded (hN : N.IsBounded) :
    N.boxTensor M →ₗ[R] N.boxTensor M := (N.typeABoxDifferential Mm).restrict fun _ ↦
    N.typeABoxDifferential_mem_boxTensor_of_isBounded Mm hι hM hN

/-- Coercion of `typeABoxTensorDifferentialOfIsBounded` applied to `φ` recovers
`N.typeABoxDifferential Mm φ`. -/
@[simp, grind =] theorem coe_typeABoxTensorDifferentialOfIsBounded_apply (hN : N.IsBounded)
    (φ : N.boxTensor M) : (N.typeABoxTensorDifferentialOfIsBounded Mm hι hM hN φ : X → M) =
      N.typeABoxDifferential Mm φ := (rfl)

/-- Applying `typeABoxTensorDifferentialOfIsBounded` twice to any `φ ∈ N.boxTensor M` gives `0`. -/
@[simp] theorem typeABoxTensorDifferentialOfIsBounded_apply_self (hN : N.IsBounded)
    (φ : N.boxTensor M) : N.typeABoxTensorDifferentialOfIsBounded Mm hι hM hN
      (N.typeABoxTensorDifferentialOfIsBounded Mm hι hM hN φ) = 0 :=
  Subtype.ext (N.typeABoxDifferential_typeABoxDifferential_of_isBounded Mm hN φ)

/-- The restricted `A∞` box-tensor differential of a bounded type `D` structure squares to zero. -/
theorem typeABoxTensorDifferentialOfIsBounded_comp_self (hN : N.IsBounded) :
    N.typeABoxTensorDifferentialOfIsBounded Mm hι hM hN ∘ₗ
      N.typeABoxTensorDifferentialOfIsBounded Mm hι hM hN = 0 :=
  LinearMap.ext (N.typeABoxTensorDifferentialOfIsBounded_apply_self Mm hι hM hN)

/-- Restricted `A∞` box-tensor differential on `N.boxTensor M` under a strict height function. -/
noncomputable def typeABoxTensorDifferentialOfLt {h : X → ℕ}
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) : N.boxTensor M →ₗ[R] N.boxTensor M :=
  (N.typeABoxDifferential Mm).restrict fun _ ↦
    N.typeABoxDifferential_mem_boxTensor_of_lt Mm hι hM hh

/-- Coercion of `typeABoxTensorDifferentialOfLt` applied to `φ` recovers
`N.typeABoxDifferential Mm φ`. -/
@[simp, grind =] theorem coe_typeABoxTensorDifferentialOfLt_apply {h : X → ℕ}
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (φ : N.boxTensor M) :
    (N.typeABoxTensorDifferentialOfLt Mm hι hM hh φ : X → M) = N.typeABoxDifferential Mm φ := (rfl)

/-- Applying `typeABoxTensorDifferentialOfLt` twice to any `φ ∈ N.boxTensor M` gives `0`. -/
@[simp] theorem typeABoxTensorDifferentialOfLt_apply_self {h : X → ℕ}
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (φ : N.boxTensor M) :
    N.typeABoxTensorDifferentialOfLt Mm hι hM hh
      (N.typeABoxTensorDifferentialOfLt Mm hι hM hh φ) = 0 :=
  Subtype.ext (N.typeABoxDifferential_typeABoxDifferential_of_lt Mm h hh φ)

/-- The restricted `A∞` box-tensor differential under a strict height function squares to zero. -/
theorem typeABoxTensorDifferentialOfLt_comp_self {h : X → ℕ}
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) : N.typeABoxTensorDifferentialOfLt Mm hι hM hh ∘ₗ
      N.typeABoxTensorDifferentialOfLt Mm hι hM hh = 0 :=
  LinearMap.ext (N.typeABoxTensorDifferentialOfLt_apply_self Mm hι hM hh)

/-- Homology `H(M ⊠_A N)` when `N` admits a strict height function. -/
abbrev typeABoxTensorHomologyOfLt {h : X → ℕ} (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) : Type _ :=
  (N.typeABoxTensorDifferentialOfLt Mm hι hM hh).homology
    (N.typeABoxTensorDifferentialOfLt_comp_self Mm hι hM hh)
end Differentials

/-- For operationally bounded strictly unital `Mm`, `N.idMorphism` fixes every `φ ∈ boxTensor`. -/
theorem typeABoxMap_idMorphism_of_mem_boxTensor_of_act_eq_zero (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (hM : Mm.IsIdempotentUnital ι) {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) {φ : X → M} (hφ : φ ∈ N.boxTensor M) :
    typeABoxMap N N Mm N.idMorphism φ = φ :=
  TauCeti.TypeDStructure.typeABoxMap_idMorphism_of_act_eq_zero
    (Mm.isStrictlyUnital_iff.mpr fun _ hn a r s ha ↦ hM.act_eq_zero_of_eq_idem hn a r s ha) hK
    (mem_typeABoxTensor_iff.mpr fun z ↦ by rw [hM.act_one_apply, mem_boxTensor_iff.mp hφ z])

/-- Under a strict height function on `N`, `N.idMorphism` fixes every `φ ∈ N.boxTensor M`. -/
theorem typeABoxMap_idMorphism_of_mem_boxTensor_of_lt (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (hM : Mm.IsIdempotentUnital ι) {h : X → ℕ}
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) {φ : X → M} (hφ : φ ∈ N.boxTensor M) :
    typeABoxMap N N Mm N.idMorphism φ = φ :=
  TauCeti.TypeDStructure.typeABoxMap_idMorphism_of_lt
    (Mm.isStrictlyUnital_iff.mpr fun _ hn a r s ha ↦ hM.act_eq_zero_of_eq_idem hn a r s ha) h hh
    (mem_typeABoxTensor_iff.mpr fun z ↦ by rw [hM.act_one_apply, mem_boxTensor_iff.mp hφ z])

end RestrictedBoxTensor

end TypeDStructure

end TauCeti
