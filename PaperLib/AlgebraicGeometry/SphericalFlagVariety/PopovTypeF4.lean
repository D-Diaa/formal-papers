/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovShellEval
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable

import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.Algebra.Lie.NormTwoShell.Folding.Basic
import TauCeti.Algebra.Lie.NormTwoShell.Reindex
import TauCeti.LinearAlgebra.Matrix.Cartan.Folding.Basic
import TauCeti.LinearAlgebra.Matrix.OrderedSignCover.Reindex

/-!
# Type $F_4$ Maximal-Parabolic Generic Multi-Transitivity Classification

This module completely classifies generic $n$-transitivity of a Chevalley group of type $F_4$ on
maximal-parabolic flag varieties $F_4 / P_i$ ($i \in \{1, 2, 3, 4\}$) over an algebraically closed
field $K$ of characteristic zero:
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ DynkinType.F4.InPopovMaximalParabolicTable n (i.1 + 1)`.

We realize $K \otimes_{\mathbb{Q}} \mathfrak{f}_4$ as the fixed-point Lie subalgebra of the pinned
diagram involution `σE6` acting on $K \otimes_{\mathbb{Z}} \mathrm{ShellLieAlgebra}(E_6)$:
- Nodes `1` and `2` (Bourbaki `2` and `3`) carry at least `18` linearly independent negative fixed
  root-orbit vectors, yielding `3 * 18 = 54 > 52 = dim F_4` via
  `dim_bound_of_isGenericallyTransitiveOnFlag`.
- Nodes `0` and `3` (Bourbaki `1` and `4`) induce $5$-gradings with $\dim \mathfrak{g}_2 = 1$ and
  $\dim \mathfrak{g}_2 = 7$, respectively, obstructed at $n = 3$ via
  `not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective`.

## Main declarations

- `TauCeti.PopovProof.popov_typeF4_iff`: complete classification of generic $n$-transitivity on
  maximal-parabolic flag varieties $F_4 / P_{\{i\}^c}$.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open PaperLib.AlgebraicGeometry.SphericalFlagVariety
open scoped TensorProduct _root_.Matrix

section TypeF4

/-! ### Section 1: Folding `E_6` to `F_4` inside `K ⊗[ℤ] ShellLieAlgebra (E 6)` -/

private def σE6Fun : Fin 6 → Fin 6
  | 0 => 5 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 0
private def σE6 : Equiv.Perm (Fin 6) where
  toFun := σE6Fun
  invFun := σE6Fun
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
private theorem σE6_symm : σE6.symm = σE6 := rfl
private theorem e6_reindex_eq :
    (CartanMatrix.E 6).reindex σE6 σE6 = CartanMatrix.E 6 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private abbrev f4I0 : Fin DynkinType.F4.rank := ⟨0, by decide⟩
private abbrev f4I1 : Fin DynkinType.F4.rank := ⟨1, by decide⟩
private abbrev f4I2 : Fin DynkinType.F4.rank := ⟨2, by decide⟩
private abbrev f4I3 : Fin DynkinType.F4.rank := ⟨3, by decide⟩

private def f4OrbRep (j : Fin DynkinType.F4.rank) : Fin 6 :=
  match j.1 with
  | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0
private def f4Orb (j : Fin DynkinType.F4.rank) : Quotient (Equiv.Perm.SameCycle.setoid σE6) :=
  Quotient.mk _ (f4OrbRep j)
private theorem σE6_involutive (i : Fin 6) : σE6 (σE6 i) = i := by
  fin_cases i <;> rfl

private theorem σE6_sameCycle_iff (a b : Fin 6) :
    σE6.SameCycle a b ↔ a = b ∨ σE6 a = b := by
  constructor
  · rintro ⟨k, rfl⟩
    have hpow : ∀ n : ℕ, (σE6 ^ n) a = a ∨ (σE6 ^ n) a = σE6 a := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h
        · right; rw [h]
        · left; rw [h, σE6_involutive]
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact (hpow n).imp Eq.symm Eq.symm
    · have hinv : (σE6 ^ n)⁻¹ = σE6 ^ n := by rw [← inv_pow]; rfl
      simpa [zpow_neg, zpow_natCast, hinv] using (hpow n).imp Eq.symm Eq.symm
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.refl σE6 a
    · exact ⟨1, by simp⟩

private theorem f4Orb_injective : Function.Injective f4Orb := by
  intro i j h
  have hsc : σE6.SameCycle (f4OrbRep i) (f4OrbRep j) := Quotient.exact h
  rw [σE6_sameCycle_iff] at hsc
  fin_cases i <;> fin_cases j <;> simp only [f4OrbRep] at hsc <;>
    first | rfl | exact absurd hsc (by decide)
private theorem f4Orb_sameCycle_filter (j : Fin DynkinType.F4.rank) :
    Finset.filter (fun i : Fin 6 ↦ σE6.SameCycle i (f4Orb j).out) Finset.univ =
      match j.1 with | 0 => {1} | 1 => {3} | 2 => {2, 4} | _ => {0, 5} := by
  have hout : σE6.SameCycle (f4Orb j).out (f4OrbRep j) :=
    Quotient.exact (Quotient.out_eq (f4Orb j))
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hiff : σE6.SameCycle i (f4Orb j).out ↔
      σE6.SameCycle i (f4OrbRep j) :=
    ⟨fun h ↦ h.trans hout, fun h ↦ h.trans hout.symm⟩
  rw [hiff, σE6_sameCycle_iff]
  fin_cases j <;> fin_cases i <;> decide
private theorem f4Orb_foldingScale (j : Fin DynkinType.F4.rank) :
    (CartanMatrix.E 6).foldingScale σE6 (f4Orb j) = 1 := by
  have hout : σE6.SameCycle (f4OrbRep j) (f4Orb j).out :=
    (Quotient.exact (Quotient.out_eq (f4Orb j))).symm
  rw [_root_.Matrix.foldingScale_eq_of_sameCycle e6_reindex_eq hout, f4Orb_sameCycle_filter j]
  fin_cases j <;> decide
private theorem f4Orb_foldedCartanMatrix (j k : Fin DynkinType.F4.rank) :
    (CartanMatrix.E 6).foldedCartanMatrix σE6 (f4Orb j) (f4Orb k) =
      DynkinType.F4.cartanMatrixᵀ j k := by
  have hout : σE6.SameCycle (f4OrbRep k) (f4Orb k).out :=
    (Quotient.exact (Quotient.out_eq (f4Orb k))).symm
  rw [_root_.Matrix.foldedCartanMatrix_apply_of_sameCycle e6_reindex_eq (f4Orb j) hout,
    f4Orb_foldingScale j, one_mul, f4Orb_sameCycle_filter j, DynkinType.cartanMatrix_F4]
  fin_cases j <;> fin_cases k <;> decide

private noncomputable def e6ReindexK (K : Type u) [Field K] :
    (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) →ₗ⁅K⁆
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) :=
  let f := (_root_.Matrix.ShellLieAlgebra.reindex σE6 e6_reindex_eq).toLinearMap.baseChange K
  { f with
    map_lie' := fun {x y} ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul a u =>
        induction y using TensorProduct.inductionOn with
        | tmul b v =>
          change (a * b) ⊗ₜ[ℤ]
              _root_.Matrix.ShellLieAlgebra.reindex σE6 e6_reindex_eq ⁅u, v⁆ =
            ⁅a ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.reindex σE6 e6_reindex_eq u,
             b ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.reindex σE6 e6_reindex_eq v⁆
          rw [LieAlgebra.ExtendScalars.bracket_tmul,
            _root_.Matrix.ShellLieAlgebra.reindex_lie σE6 e6_reindex_eq
              (CartanMatrix.E_isSymm 6)]
        | add v₁ v₂ h₁ h₂ =>
          change f ⁅a ⊗ₜ[ℤ] u, v₁ + v₂⁆ = ⁅f (a ⊗ₜ[ℤ] u), f (v₁ + v₂)⁆
          rw [lie_add, map_add, map_add, lie_add]
          exact congrArg₂ (· + ·) h₁ h₂
      | add u₁ u₂ h₁ h₂ =>
        change f ⁅u₁ + u₂, y⁆ = ⁅f (u₁ + u₂), f y⁆
        rw [add_lie, map_add, map_add, add_lie]
        exact congrArg₂ (· + ·) h₁ h₂ }

private theorem e6ReindexK_tmul (K : Type u) [Field K] (c : K)
    (x : _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) :
    e6ReindexK K (c ⊗ₜ[ℤ] x) =
      c ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.reindex σE6 e6_reindex_eq x := rfl
private theorem e6ReindexK_cartan (K : Type u) [Field K] (h : Fin 6 → ℤ) :
    e6ReindexK K (shellCartan (CartanMatrix.E 6) K h) =
      shellCartan (CartanMatrix.E 6) K (h ∘ σE6.symm) := by
  rw [shellCartan_def, shellCartan_def, e6ReindexK_tmul,
    _root_.Matrix.ShellLieAlgebra.reindex_cartan]
private theorem e6ReindexK_root (K : Type u) [Field K]
    (a : (CartanMatrix.E 6).normTwoShell) :
    e6ReindexK K (shellRoot (CartanMatrix.E 6) K a) =
      ((_root_.Matrix.inversionSign (CartanMatrix.E 6) σE6 a.1 : ℤ) : K) •
        shellRoot (CartanMatrix.E 6) K (_root_.Matrix.normTwoShellCongr e6_reindex_eq a) := by
  rw [shellRoot_def, shellRoot_def, e6ReindexK_tmul,
    _root_.Matrix.ShellLieAlgebra.reindex_root, Units.smul_def, TensorProduct.tmul_smul,
    ← Int.cast_smul_eq_zsmul K]

private noncomputable def f4Fix (K : Type u) [Field K] :
    LieSubalgebra K (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) where
  carrier := {v | e6ReindexK K v = v}
  add_mem' := fun {x y} hx hy ↦ by
    change e6ReindexK K (x + y) = x + y
    rw [map_add, hx, hy]
  zero_mem' := map_zero (e6ReindexK K)
  smul_mem' := fun c {x} hx ↦ by
    change e6ReindexK K (c • x) = c • x
    rw [map_smul, hx]
  lie_mem' := fun {x y} hx hy ↦ by
    change e6ReindexK K ⁅x, y⁆ = ⁅x, y⁆
    rw [LieHom.map_lie, hx, hy]
private theorem mem_f4Fix_iff (K : Type u) [Field K]
    (v : K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) :
    v ∈ f4Fix K ↔ e6ReindexK K v = v := Iff.rfl

private def e6NonFixed24 : List (List ℤ) :=
  [ [-1, -1, -2, -2, -1, -1], [-1, -1, -2, -2, -1, 0], [-1, -1, -1, -2, -1, 0],
    [-1, -1, -1, -1, -1, 0], [-1, -1, -1, -1, 0, 0], [-1, 0, -1, -1, -1, 0],
    [-1, 0, -1, -1, 0, 0], [-1, 0, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0],
    [0, -1, -1, -1, 0, 0], [0, 0, -1, -1, 0, 0], [0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1],
    [0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1], [0, 0, 1, 1, 1, 1],
    [0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 1, 1], [0, 1, 1, 1, 1, 1],
    [0, 1, 1, 2, 1, 1], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1] ]
private def e6ReindexList (a : List ℤ) : List ℤ :=
  [a.getD 5 0, a.getD 1 0, a.getD 4 0, a.getD 3 0, a.getD 2 0, a.getD 0 0]
private theorem vecOfList_e6ReindexList (a : List ℤ) :
    vecOfList 6 (e6ReindexList a) = vecOfList 6 a ∘ σE6.symm := by
  ext i
  fin_cases i <;> rfl
private theorem e6NonFixed24_check :
    e6NonFixed24.all (eIsRoot 6) && e6NonFixed24.Nodup &&
      e6NonFixed24.all (fun r ↦ e6NonFixed24.all fun s ↦ e6ReindexList r != s) = true := by
  decide

private theorem finrank_f4Fix_le (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    Module.finrank K (f4Fix K) ≤ 52 := by
  let L6 := K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)
  have hfin6 : Module.finrank K L6 = 78 := by
    rw [← (e6ShellEquiv K valid_E6).toLinearEquiv.finrank_eq, finrank_lieAlgebra_baseChange,
      DynkinType.rank_E6, DynkinType.numRoots_E6]
  have hfd : FiniteDimensional K L6 := Module.Finite.equiv (e6ShellEquiv K valid_E6).toLinearEquiv
  let T : L6 →ₗ[K] L6 := (e6ReindexK K).toLinearMap - LinearMap.id
  have hker : LinearMap.ker T = (f4Fix K).toSubmodule := by
    ext v
    simp only [LinearMap.mem_ker, T, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      LieHom.coe_toLinearMap, LieSubalgebra.mem_toSubmodule]
    exact (mem_f4Fix_iff K v).symm
  have hrn : Module.finrank K (LinearMap.range T) + Module.finrank K (LinearMap.ker T) = 78 := by
    rw [LinearMap.finrank_range_add_finrank_ker T, hfin6]
  have hchk := e6NonFixed24_check
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
  obtain ⟨⟨hroots, hnodup⟩, hdisj⟩ := hchk
  have hlen : e6NonFixed24.length = 24 := rfl
  let rootAt : Fin 24 → (CartanMatrix.E 6).normTwoShell := fun k ↦
    let rk := e6NonFixed24.get ⟨k.1, by omega⟩
    ⟨vecOfList 6 rk, ((eIsRoot_eq_true_iff 6 rk).mp (hroots rk (List.get_mem _ _))).2⟩
  let vecs : Fin 26 → LinearMap.range T := fun k ↦
    if h0 : k.1 = 0 then
      ⟨T (shellCartan (CartanMatrix.E 6) K (Pi.single 0 1)), ⟨_, rfl⟩⟩
    else if h1 : k.1 = 1 then
      ⟨T (shellCartan (CartanMatrix.E 6) K (Pi.single 2 1)), ⟨_, rfl⟩⟩
    else
      ⟨T (shellRoot (CartanMatrix.E 6) K (rootAt ⟨k.1 - 2, by omega⟩)), ⟨_, rfl⟩⟩
  let sb := shellBasis (CartanMatrix.E 6) K
  have hli : LinearIndependent K vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    let target : Fin 6 ⊕ (CartanMatrix.E 6).normTwoShell :=
      if k.1 = 0 then .inl 0
      else if k.1 = 1 then .inl 2
      else .inr (rootAt ⟨k.1 - 2, by omega⟩)
    have hcoord := congrArg (fun z : LinearMap.range T ↦ sb.repr z.1 target) hc
    rw [Submodule.coe_sum, Submodule.coe_zero, map_sum, map_zero, Finsupp.zero_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply] at hcoord
    have hterm : ∀ j : Fin 26, sb.repr (c j • vecs j).1 target =
        if j = k then -c k else 0 := by
      intro j
      rw [SetLike.val_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hTv : sb.repr (vecs j).1 target = if j = k then -1 else 0 := by
        by_cases hj0 : j.1 = 0
        · have hv : (vecs j).1 = shellCartan (CartanMatrix.E 6) K
              ((Pi.single 0 1 : Fin 6 → ℤ) ∘ σE6.symm) -
              shellCartan (CartanMatrix.E 6) K (Pi.single 0 1) := by
            simp only [vecs, hj0, ↓reduceDIte, T, LinearMap.sub_apply, LinearMap.id_apply,
              LieHom.coe_toLinearMap, e6ReindexK_cartan K]
          rw [hv, map_sub, Finsupp.sub_apply]
          by_cases hk0 : k.1 = 0
          · have hjk : j = k := Fin.ext (by omega)
            simp only [target, hk0, ↓reduceIte, hjk, sb, shellBasis_repr_shellCartan_inl,
              Function.comp_apply]
            have h05 : (Pi.single 0 (1 : ℤ) : Fin 6 → ℤ) (σE6.symm 0) = 0 := by decide
            simp [h05]
          · have hjk : j ≠ k := fun h ↦ hk0 (by rw [← h]; exact hj0)
            simp only [hjk, ↓reduceIte]
            by_cases hk1 : k.1 = 1
            · simp only [target, hk0, ↓reduceIte]
              simp only [hk1, ↓reduceIte, sb, shellBasis_repr_shellCartan_inl,
                Function.comp_apply]
              have h2 : (Pi.single 0 (1 : ℤ) : Fin 6 → ℤ) (σE6.symm 2) = 0 := by decide
              simp [h2]
            · simp [target, hk0, hk1, sb, shellBasis_repr_shellCartan_inr]
        · by_cases hj1 : j.1 = 1
          · have hv : (vecs j).1 = shellCartan (CartanMatrix.E 6) K
                ((Pi.single 2 1 : Fin 6 → ℤ) ∘ σE6.symm) -
                shellCartan (CartanMatrix.E 6) K (Pi.single 2 1) := by
              simp only [vecs, hj0, ↓reduceDIte]
              simp only [hj1, ↓reduceDIte, T, LinearMap.sub_apply, LinearMap.id_apply,
                LieHom.coe_toLinearMap, e6ReindexK_cartan K]
            rw [hv, map_sub, Finsupp.sub_apply]
            by_cases hk0 : k.1 = 0
            · have hjk : j ≠ k := fun h ↦ hj0 (by rw [h]; exact hk0)
              simp only [target, hk0, ↓reduceIte, hjk, sb, shellBasis_repr_shellCartan_inl,
                Function.comp_apply]
              have h0 : (Pi.single 2 (1 : ℤ) : Fin 6 → ℤ) (σE6.symm 0) = 0 := by decide
              simp [h0]
            · by_cases hk1 : k.1 = 1
              · have hjk : j = k := Fin.ext (by omega)
                simp only [target, hk0, ↓reduceIte]
                simp only [hk1, ↓reduceIte, hjk, sb, shellBasis_repr_shellCartan_inl,
                  Function.comp_apply]
                have h2 : (Pi.single 2 (1 : ℤ) : Fin 6 → ℤ) (σE6.symm 2) = 0 := by decide
                simp [h2]
              · have hjk : j ≠ k := fun h ↦ hk1 (by rw [← h]; exact hj1)
                simp [target, hk0, hk1, hjk, sb, shellBasis_repr_shellCartan_inr]
          · have hv : (vecs j).1 =
                ((_root_.Matrix.inversionSign (CartanMatrix.E 6) σE6
                    (rootAt ⟨j.1 - 2, by omega⟩).1 : ℤ) : K) •
                  shellRoot (CartanMatrix.E 6) K
                    (_root_.Matrix.normTwoShellCongr e6_reindex_eq
                      (rootAt ⟨j.1 - 2, by omega⟩)) -
                  shellRoot (CartanMatrix.E 6) K (rootAt ⟨j.1 - 2, by omega⟩) := by
              simp only [vecs, hj0, hj1, ↓reduceDIte, T, LinearMap.sub_apply, LinearMap.id_apply,
                LieHom.coe_toLinearMap, e6ReindexK_root K]
            rw [hv, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
            by_cases hk0 : k.1 = 0
            · have hjk : j ≠ k := fun h ↦ hj0 (by rw [h]; exact hk0)
              simp [target, hk0, hjk, sb, shellBasis_repr_shellRoot_inl]
            · by_cases hk1 : k.1 = 1
              · have hjk : j ≠ k := fun h ↦ hj1 (by rw [h]; exact hk1)
                simp only [target, hk0, ↓reduceIte]
                simp [hk1, hjk, sb, shellBasis_repr_shellRoot_inl]
              · simp only [target, hk0, hk1, ↓reduceIte, sb, shellBasis_repr_shellRoot_inr]
                have hne_sig : _root_.Matrix.normTwoShellCongr e6_reindex_eq
                    (rootAt ⟨j.1 - 2, by omega⟩) ≠ rootAt ⟨k.1 - 2, by omega⟩ := by
                  intro heq
                  have hvec := congrArg Subtype.val heq
                  dsimp only [rootAt] at hvec
                  rw [_root_.Matrix.coe_normTwoShellCongr_apply, ← vecOfList_e6ReindexList] at hvec
                  have hlen1 : (e6ReindexList (e6NonFixed24.get ⟨j.1 - 2, by omega⟩)).length = 6 :=
                    rfl
                  have hlen2 : (e6NonFixed24.get ⟨k.1 - 2, by omega⟩).length = 6 :=
                    ((eIsRoot_eq_true_iff 6 _).mp (hroots _ (List.get_mem _ _))).1
                  have hlist := (vecOfList_eq_iff hlen1 hlen2).mp hvec
                  exact hdisj _ (List.get_mem _ _) _ (List.get_mem _ _) hlist
                simp only [hne_sig, ↓reduceIte, mul_zero, zero_sub]
                have heq_iff : rootAt ⟨j.1 - 2, by omega⟩ = rootAt ⟨k.1 - 2, by omega⟩ ↔ j = k := by
                  rw [Subtype.ext_iff]
                  dsimp only [rootAt]
                  rw [vecOfList_eq_iff
                    ((eIsRoot_eq_true_iff 6 _).mp (hroots _ (List.get_mem _ _))).1
                    ((eIsRoot_eq_true_iff 6 _).mp (hroots _ (List.get_mem _ _))).1,
                    List.Nodup.get_inj_iff hnodup, Fin.ext_iff]
                  dsimp only
                  constructor
                  · intro h; exact Fin.ext (by omega)
                  · intro h; rw [h]
                by_cases hjk : j = k
                · rw [heq_iff.mpr hjk]; simp [hjk]
                · have hne := mt heq_iff.mp hjk
                  simp [hne, hjk]
      rw [hTv]
      split_ifs with hjk
      · subst hjk; ring
      · ring
    simp_rw [hterm] at hcoord
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_eq_zero] at hcoord
    exact hcoord
  have h26 : 26 ≤ Module.finrank K (LinearMap.range T) := by
    simpa using hli.fintype_card_le_finrank
  have hker_eq : Module.finrank K (f4Fix K) = Module.finrank K (LinearMap.ker T) := by
    rw [hker]; rfl
  omega

private theorem isSerreSystem_f4Fix (K : Type u) [Field K] :
    TauCeti.IsSerreSystem K DynkinType.F4.cartanMatrixᵀ
      (fun j ↦ (⟨(1 : K) ⊗ₜ[ℤ]
        _root_.Matrix.ShellLieAlgebra.foldedH (CartanMatrix.E 6) σE6 (f4Orb j), by
        rw [mem_f4Fix_iff, e6ReindexK_tmul,
          _root_.Matrix.ShellLieAlgebra.reindex_foldedH σE6 e6_reindex_eq]⟩ : f4Fix K))
      (fun j ↦ (⟨(1 : K) ⊗ₜ[ℤ]
        _root_.Matrix.ShellLieAlgebra.foldedE (CartanMatrix.E_diag 6) σE6 (f4Orb j), by
        rw [mem_f4Fix_iff, e6ReindexK_tmul,
          _root_.Matrix.ShellLieAlgebra.reindex_foldedE (CartanMatrix.E_diag 6)
            σE6 e6_reindex_eq]⟩ : f4Fix K))
      (fun j ↦ (⟨(1 : K) ⊗ₜ[ℤ]
        _root_.Matrix.ShellLieAlgebra.foldedF (CartanMatrix.E_diag 6) σE6 (f4Orb j), by
        rw [mem_f4Fix_iff, e6ReindexK_tmul,
          _root_.Matrix.ShellLieAlgebra.reindex_foldedF (CartanMatrix.E_diag 6)
            σE6 e6_reindex_eq]⟩ : f4Fix K)) := by
  have hZ := _root_.Matrix.ShellLieAlgebra.isSerreSystem_folded σE6
    instFactPosDefE6.out (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_reindex_eq
  let fZ : _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6) →ₗ⁅ℤ⁆
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) :=
    { toFun := fun x ↦ (1 : K) ⊗ₜ[ℤ] x
      map_add' := fun x y ↦ TensorProduct.tmul_add (1 : K) x y
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, TensorProduct.tmul_smul]
      map_lie' := fun {x y} ↦ by simp [LieAlgebra.ExtendScalars.bracket_tmul] }
  have hmap := hZ.map fZ
  have hpow : ∀ (m : ℕ) (u v : f4Fix K),
      ((LieAlgebra.ad K (f4Fix K) u ^ m) v).1 =
        (LieAlgebra.ad ℤ
          (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) u.1 ^ m) v.1 := by
    intro m u v; induction m generalizing v with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change ⁅u.1, ((LieAlgebra.ad K (f4Fix K) u ^ m) v).1⁆ = _
      rw [ih]; rfl
  exact
    { lie_H_H := fun i j ↦ Subtype.ext (hmap.lie_H_H (f4Orb i) (f4Orb j))
      lie_E_F_self := fun i ↦ Subtype.ext (hmap.lie_E_F_self (f4Orb i))
      lie_E_F_of_ne := fun i j hij ↦
        Subtype.ext (hmap.lie_E_F_of_ne (f4Orb i) (f4Orb j) (f4Orb_injective.ne hij))
      lie_H_E := fun i j ↦ Subtype.ext (by
        rw [← f4Orb_foldedCartanMatrix i j]; exact hmap.lie_H_E (f4Orb i) (f4Orb j))
      lie_H_F := fun i j ↦ Subtype.ext (by
        rw [← f4Orb_foldedCartanMatrix i j]; exact hmap.lie_H_F (f4Orb i) (f4Orb j))
      ad_pow_lie_E_E := fun i j ↦ Subtype.ext (by
        rw [← f4Orb_foldedCartanMatrix i j, hpow]; exact hmap.ad_pow_lie_E_E (f4Orb i) (f4Orb j))
      ad_pow_lie_F_F := fun i j ↦ Subtype.ext (by
        rw [← f4Orb_foldedCartanMatrix i j, hpow]; exact hmap.ad_pow_lie_F_F (f4Orb i) (f4Orb j)) }

private theorem foldedE_f4Orb_eq (j : Fin DynkinType.F4.rank) :
    let E := _root_.Matrix.ShellLieAlgebra.chevalleyE (CartanMatrix.E 6) (CartanMatrix.E_diag 6)
    _root_.Matrix.ShellLieAlgebra.foldedE (CartanMatrix.E_diag 6) σE6 (f4Orb j) =
      match j.1 with | 0 => E 1 | 1 => E 3 | 2 => E 2 + E 4 | _ => E 0 + E 5 := by
  intro E
  rw [_root_.Matrix.ShellLieAlgebra.foldedE_def, f4Orb_sameCycle_filter j]
  fin_cases j <;> simp [E, Finset.sum_pair (show (2 : Fin 6) ≠ 4 by decide),
    Finset.sum_pair (show (0 : Fin 6) ≠ 5 by decide)]
private theorem foldedF_f4Orb_eq (j : Fin DynkinType.F4.rank) :
    let F := _root_.Matrix.ShellLieAlgebra.chevalleyF (CartanMatrix.E 6) (CartanMatrix.E_diag 6)
    _root_.Matrix.ShellLieAlgebra.foldedF (CartanMatrix.E_diag 6) σE6 (f4Orb j) =
      match j.1 with | 0 => F 1 | 1 => F 3 | 2 => F 2 + F 4 | _ => F 0 + F 5 := by
  intro F
  rw [_root_.Matrix.ShellLieAlgebra.foldedF_def, f4Orb_foldingScale j, one_zsmul,
    f4Orb_sameCycle_filter j]
  fin_cases j <;> simp [F, Finset.sum_pair (show (2 : Fin 6) ≠ 4 by decide),
    Finset.sum_pair (show (0 : Fin 6) ≠ 5 by decide)]

private noncomputable def f4ShellEquiv (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.F4.Valid) :
    (K ⊗[ℚ] DynkinType.F4.lieAlgebra ht) ≃ₗ⁅K⁆ f4Fix K := by
  let φ : (K ⊗[ℚ] DynkinType.F4.lieAlgebra ht) →ₗ⁅K⁆ f4Fix K :=
    lieHomBaseChangeOfIsSerreSystem K (ht := ht) (isSerreSystem_f4Fix K)
  have hne : φ ≠ 0 := by
    intro h0
    have he := congrArg (fun f : (K ⊗[ℚ] DynkinType.F4.lieAlgebra ht) →ₗ⁅K⁆ f4Fix K ↦
      (f ((1 : K) ⊗ₜ[ℚ] (DynkinType.F4.lieBasis ht).e f4I0)).1) h0
    dsimp only [φ] at he
    rw [lieHomBaseChangeOfIsSerreSystem_e, zero_apply, ZeroMemClass.coe_zero] at he
    dsimp only at he
    rw [foldedE_f4Orb_eq f4I0] at he
    change (1 : K) ⊗ₜ[ℤ]
        _root_.Matrix.ShellLieAlgebra.chevalleyE (CartanMatrix.E 6) (CartanMatrix.E_diag 6) 1 =
        0 at he
    have hroot : (1 : K) ⊗ₜ[ℤ]
        _root_.Matrix.ShellLieAlgebra.chevalleyE (CartanMatrix.E 6) (CartanMatrix.E_diag 6) 1 =
        shellBasis (CartanMatrix.E 6) K
          (.inr ⟨Pi.single 1 1, _root_.Matrix.single_mem_normTwoShell
            (CartanMatrix.E_diag 6 1)⟩) := by
      rw [shellBasis_inr, _root_.Matrix.ShellLieAlgebra.chevalleyE_def]
    rw [hroot] at he
    exact (shellBasis (CartanMatrix.E 6) K).ne_zero _ he
  have hsimple := isSimple_lieAlgebra_baseChange (t := .F4) (ht := ht) K
  have hinj : Function.Injective φ := by
    have hker : φ.ker = ⊥ :=
      (hsimple.eq_bot_or_eq_top φ.ker).resolve_right fun htop ↦
        hne (LieHom.ext fun x ↦ by
          have hx : x ∈ φ.ker := by rw [htop]; trivial
          exact hx)
    exact (LieHom.ker_eq_bot φ).mp hker
  have hsurj : Function.Surjective φ := by
    change Function.Surjective φ.toLinearMap
    rw [← LinearMap.range_eq_top]
    let _ : FiniteDimensional K (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) :=
      Module.Finite.equiv (e6ShellEquiv K valid_E6).toLinearEquiv
    have hfd : FiniteDimensional K (f4Fix K) :=
      Submodule.finiteDimensional_of_le (le_top : (f4Fix K).toSubmodule ≤ ⊤)
    refine Submodule.eq_top_of_finrank_eq ?_
    have hfr_range : Module.finrank K (LinearMap.range φ.toLinearMap) = 52 := by
      rw [LinearMap.finrank_range_of_inj hinj, finrank_lieAlgebra_baseChange,
        DynkinType.rank_F4, DynkinType.numRoots_F4]
    have hle1 : Module.finrank K (LinearMap.range φ.toLinearMap) ≤ Module.finrank K (f4Fix K) :=
      Submodule.finrank_le _
    have hle2 : Module.finrank K (f4Fix K) ≤ 52 := finrank_f4Fix_le K
    omega
  exact LieEquiv.ofBijective φ ⟨hinj, hsurj⟩

private theorem f4ShellEquiv_e (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.F4.Valid) (k : Fin DynkinType.F4.rank) :
    (f4ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.F4.lieBasis ht).e k)).1 =
      (1 : K) ⊗ₜ[ℤ]
        _root_.Matrix.ShellLieAlgebra.foldedE (CartanMatrix.E_diag 6) σE6 (f4Orb k) :=
  congrArg Subtype.val
    (lieHomBaseChangeOfIsSerreSystem_e K (ht := ht) (isSerreSystem_f4Fix K) k)
private theorem f4ShellEquiv_f (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.F4.Valid) (k : Fin DynkinType.F4.rank) :
    (f4ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.F4.lieBasis ht).f k)).1 =
      (1 : K) ⊗ₜ[ℤ]
        _root_.Matrix.ShellLieAlgebra.foldedF (CartanMatrix.E_diag 6) σE6 (f4Orb k) :=
  congrArg Subtype.val
    (lieHomBaseChangeOfIsSerreSystem_f K (ht := ht) (isSerreSystem_f4Fix K) k)

/-! ### Section 2: Coordinate Gradings and Computable Fixed-Point Evaluation -/

private def f4Weight (j : Fin DynkinType.F4.rank) : Fin 6 → ℤ :=
  match j.1 with
  | 0 => ![0, 1, 0, 0, 0, 0]
  | 1 => ![0, 0, 0, 1, 0, 0]
  | 2 => ![0, 0, 1, 0, 1, 0]
  | _ => ![1, 0, 0, 0, 0, 1]
private theorem f4Weight_comp_σE6 (j : Fin DynkinType.F4.rank) (m : Fin 6) :
    f4Weight j (σE6 m) = f4Weight j m := by
  fin_cases j <;> fin_cases m <;> decide
private theorem f4Weight_dot_comp (j : Fin DynkinType.F4.rank) (a : Fin 6 → ℤ) :
    f4Weight j ⬝ᵥ (a ∘ σE6.symm) = f4Weight j ⬝ᵥ a := by
  simp only [dotProduct, Function.comp_apply]
  refine Fintype.sum_equiv σE6.symm _ _ fun m ↦ ?_
  have hsym : σE6.symm m = σE6 m := rfl
  rw [hsym, f4Weight_comp_σE6]

private theorem e6ReindexK_shellGradeDeriv (K : Type u) [Field K] (j : Fin DynkinType.F4.rank)
    (v : K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) :
    e6ReindexK K (shellGradeDeriv (CartanMatrix.E 6) K (f4Weight j) v) =
      shellGradeDeriv (CartanMatrix.E 6) K (f4Weight j) (e6ReindexK K v) := by
  let L := LinearMap.comp (e6ReindexK K).toLinearMap
    (shellGradeDeriv (CartanMatrix.E 6) K (f4Weight j))
  let R := LinearMap.comp (shellGradeDeriv (CartanMatrix.E 6) K (f4Weight j))
    (e6ReindexK K).toLinearMap
  change L v = R v
  suffices h : L = R by rw [h]
  refine (shellBasis (CartanMatrix.E 6) K).ext fun idx ↦ ?_
  rcases idx with m | a
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      shellBasis_inl, ← shellCartan_def, shellGradeDeriv_cartan, map_zero, e6ReindexK_cartan,
      shellGradeDeriv_cartan]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      shellBasis_inr, ← shellRoot_def, shellGradeDeriv_root, map_smul, e6ReindexK_root,
      map_smul, shellGradeDeriv_root, _root_.Matrix.coe_normTwoShellCongr_apply,
      f4Weight_dot_comp, smul_comm]

private noncomputable def f4GradeDeriv (K : Type u) [Field K] (j : Fin DynkinType.F4.rank) :
    f4Fix K →ₗ[K] f4Fix K where
  toFun v := ⟨shellGradeDeriv (CartanMatrix.E 6) K (f4Weight j) v.1, by
    rw [mem_f4Fix_iff, e6ReindexK_shellGradeDeriv, (mem_f4Fix_iff K v.1).mp v.2]⟩
  map_add' u v := Subtype.ext (map_add _ u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul _ c v.1)
private theorem f4GradeDeriv_lie (K : Type u) [Field K] (j : Fin DynkinType.F4.rank)
    (u v : f4Fix K) :
    f4GradeDeriv K j ⁅u, v⁆ = ⁅f4GradeDeriv K j u, v⁆ + ⁅u, f4GradeDeriv K j v⁆ :=
  Subtype.ext (shellGradeDeriv_lie (CartanMatrix.E 6) K (f4Weight j) u.1 v.1)

private theorem shellGradeDeriv_f4Weight_chevalleyE (K : Type u) [Field K]
    (j : Fin DynkinType.F4.rank) (m : Fin 6) :
    shellGradeDeriv (CartanMatrix.E 6) K (f4Weight j)
      ((1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyE (CartanMatrix.E 6)
        (CartanMatrix.E_diag 6) m) =
      (f4Weight j m : K) • ((1 : K) ⊗ₜ[ℤ]
        _root_.Matrix.ShellLieAlgebra.chevalleyE (CartanMatrix.E 6)
          (CartanMatrix.E_diag 6) m) := by
  rw [_root_.Matrix.ShellLieAlgebra.chevalleyE_def, ← shellRoot_def, shellGradeDeriv_root]
  simp
private theorem shellGradeDeriv_f4Weight_chevalleyF (K : Type u) [Field K]
    (j : Fin DynkinType.F4.rank) (m : Fin 6) :
    shellGradeDeriv (CartanMatrix.E 6) K (f4Weight j)
      ((1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyF (CartanMatrix.E 6)
        (CartanMatrix.E_diag 6) m) =
      (-f4Weight j m : K) • ((1 : K) ⊗ₜ[ℤ]
        _root_.Matrix.ShellLieAlgebra.chevalleyF (CartanMatrix.E 6)
          (CartanMatrix.E_diag 6) m) := by
  rw [_root_.Matrix.ShellLieAlgebra.chevalleyF_def, ← shellRoot_def, shellGradeDeriv_root]
  simp

private theorem f4GradeDeriv_e (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.F4.Valid) (j k : Fin DynkinType.F4.rank) :
    f4GradeDeriv K j (f4ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.F4.lieBasis ht).e k)) =
      (if k = j then (1 : K) else 0) •
        f4ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.F4.lieBasis ht).e k) := by
  apply Subtype.ext
  change shellGradeDeriv (CartanMatrix.E 6) K (f4Weight j)
      (f4ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.F4.lieBasis ht).e k)).1 =
    (if k = j then (1 : K) else 0) •
      (f4ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.F4.lieBasis ht).e k)).1
  rw [f4ShellEquiv_e, foldedE_f4Orb_eq k]
  fin_cases k <;> fin_cases j <;>
    simp only [TensorProduct.tmul_add, map_add, shellGradeDeriv_f4Weight_chevalleyE] <;>
    simp [f4Weight]
private theorem f4GradeDeriv_f (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.F4.Valid) (j k : Fin DynkinType.F4.rank) :
    f4GradeDeriv K j (f4ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.F4.lieBasis ht).f k)) =
      (if k = j then (-1 : K) else 0) •
        f4ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.F4.lieBasis ht).f k) := by
  apply Subtype.ext
  change shellGradeDeriv (CartanMatrix.E 6) K (f4Weight j)
      (f4ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.F4.lieBasis ht).f k)).1 =
    (if k = j then (-1 : K) else 0) •
      (f4ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.F4.lieBasis ht).f k)).1
  rw [f4ShellEquiv_f, foldedF_f4Orb_eq k]
  fin_cases k <;> fin_cases j <;>
    simp only [TensorProduct.tmul_add, map_add, shellGradeDeriv_f4Weight_chevalleyF] <;>
    simp [f4Weight]

private theorem f4_mem_gradeSubmodule_iff (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.F4.Valid) (j : Fin DynkinType.F4.rank) (m : ℤ)
    (x : K ⊗[ℚ] DynkinType.F4.lieAlgebra ht) :
    x ∈ gradeSubmodule .F4 ht j m K ↔
      (m ≠ 0 → ∀ q : Fin 6,
        (shellBasis (CartanMatrix.E 6) K).repr (f4ShellEquiv K ht x).1 (.inl q) = 0) ∧
        ∀ a : (CartanMatrix.E 6).normTwoShell, f4Weight j ⬝ᵥ a.1 ≠ m →
          (shellBasis (CartanMatrix.E 6) K).repr (f4ShellEquiv K ht x).1 (.inr a) = 0 := by
  rw [mem_gradeSubmodule_iff_deriv K (f4ShellEquiv K ht) j (f4GradeDeriv K j)
    (f4GradeDeriv_lie K j) (f4GradeDeriv_e K ht j) (f4GradeDeriv_f K ht j) m x,
    Subtype.ext_iff]
  exact shellGradeDeriv_eq_smul_iff (CartanMatrix.E 6) K (f4Weight j) m (f4ShellEquiv K ht x).1

private theorem f4_abs_rootCoord_le (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.F4.Valid) (j : Fin DynkinType.F4.rank) {M : ℤ} (hM : 0 ≤ M)
    (hbound : ∀ a : (CartanMatrix.E 6).normTwoShell, |f4Weight j ⬝ᵥ a.1| ≤ M)
    (γ : Fin DynkinType.F4.numRoots) :
    |rootCoord .F4 ht γ j| ≤ M := by
  by_cases h0 : rootCoord .F4 ht γ j = 0
  · simpa [h0] using hM
  · obtain ⟨v, hv_ne, hv_eq⟩ := exists_ne_zero_deriv_eq_rootCoord K (f4ShellEquiv K ht) j
      (f4GradeDeriv K j) (f4GradeDeriv_lie K j)
      (f4GradeDeriv_e K ht j) (f4GradeDeriv_f K ht j) γ
    have hval : shellGradeDeriv (CartanMatrix.E 6) K (f4Weight j) v.1 =
        (rootCoord .F4 ht γ j : K) • v.1 := congrArg Subtype.val hv_eq
    obtain ⟨hcart, hroot⟩ :=
      (shellGradeDeriv_eq_smul_iff (CartanMatrix.E 6) K (f4Weight j) _ v.1).mp hval
    have hex : ∃ a : (CartanMatrix.E 6).normTwoShell,
        (shellBasis (CartanMatrix.E 6) K).repr v.1 (.inr a) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv_ne
      apply Subtype.ext
      apply (shellBasis (CartanMatrix.E 6) K).repr.injective
      ext (q | a) <;> simp only [ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
      · exact hcart h0 q
      · exact hall a
    obtain ⟨a, ha⟩ := hex
    have heq : f4Weight j ⬝ᵥ a.1 = rootCoord .F4 ht γ j := by
      by_contra hne
      exact ha (hroot a hne)
    rw [← heq]
    exact hbound a

private theorem f4_exists_rootCoord_eq (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.F4.Valid) (j : Fin DynkinType.F4.rank) {m : ℤ} (hm : m ≠ 0) (v : f4Fix K)
    (hv_ne : v ≠ 0) (hv_eq : f4GradeDeriv K j v = (m : K) • v) :
    ∃ γ : Fin DynkinType.F4.numRoots, rootCoord .F4 ht γ j = m := by
  let φ := f4ShellEquiv K ht
  let x := φ.symm v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv_ne (by
    have h1 := congrArg φ h0
    simpa [x] using h1)
  have hx_mem : x ∈ gradeSubmodule .F4 ht j m K := by
    rw [mem_gradeSubmodule_iff_deriv K φ j (f4GradeDeriv K j)
      (f4GradeDeriv_lie K j) (f4GradeDeriv_e K ht j) (f4GradeDeriv_f K ht j) m x]
    simpa [x] using hv_eq
  obtain ⟨hcart, hroot⟩ := (mem_gradeSubmodule_iff (t := .F4) (ht := ht) K j m x).mp hx_mem
  have hex : ∃ γ : Fin DynkinType.F4.numRoots,
      ((chevalleyLieBasis .F4 ht).baseChange K).repr x (.inr γ) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx_ne
    apply ((chevalleyLieBasis .F4 ht).baseChange K).repr.injective
    ext (q | γ) <;> simp only [map_zero, Finsupp.zero_apply]
    · exact hcart hm q
    · exact hall γ
  obtain ⟨γ, hγ⟩ := hex
  refine ⟨γ, ?_⟩
  by_contra hne
  exact hγ (hroot γ hne)

private theorem e6_inversionForm_eq (a : Fin 6 → ℤ) :
    _root_.Matrix.inversionForm (CartanMatrix.E 6) σE6 a a =
      -(a 2 * a 0 + a 3 * a 2 + a 4 * a 3 + a 5 * a 4) := by
  have hg : σE6 0 = 5 ∧ σE6 1 = 1 ∧ σE6 2 = 4 ∧
      σE6 3 = 3 ∧ σE6 4 = 2 ∧ σE6 5 = 0 := by decide
  rw [_root_.Matrix.inversionForm_apply]
  simp only [Fin.sum_univ_six, CartanMatrix.E_six_eq, hg.1, hg.2.1, hg.2.2.1,
    hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
  norm_num
  ring
private def e6InvSign (a : List ℤ) : ℤ :=
  if (a.getD 2 0 * a.getD 0 0 + a.getD 3 0 * a.getD 2 0 +
      a.getD 4 0 * a.getD 3 0 + a.getD 5 0 * a.getD 4 0) % 2 == 0 then 1 else -1
private theorem e6_inversionSign_eq (a : List ℤ) :
    ((_root_.Matrix.inversionSign (CartanMatrix.E 6) σE6 (vecOfList 6 a) : ℤ)) =
      e6InvSign a := by
  rw [_root_.Matrix.inversionSign_def, e6_inversionForm_eq]
  set k : ℤ := a.getD 2 0 * a.getD 0 0 + a.getD 3 0 * a.getD 2 0 +
    a.getD 4 0 * a.getD 3 0 + a.getD 5 0 * a.getD 4 0
  change (((-k).negOnePow : ℤˣ) : ℤ) = if (k % 2 == 0) = true then 1 else -1
  rw [Int.negOnePow_neg]
  by_cases hpar : k % 2 = 0
  · have hev : Even k := Int.even_iff.mpr hpar
    simp [hpar, Int.negOnePow_even k hev]
  · have hodd : Odd k := Int.odd_iff.mpr (by omega)
    simp [hpar, Int.negOnePow_odd k hodd]

private def rootTermsSpec : List (List ℤ × ℤ) → ShellSpec
  | [] => cartanSpec (vecZero 6)
  | (r, c) :: rest => addSpec 6 (scaleSpec 6 c (rootSpec 6 r)) (rootTermsSpec rest)
private theorem rootTermsSpec_valid {l : List (List ℤ × ℤ)}
    (hl : l.all (fun p ↦ eIsRoot 6 p.1) = true) :
    (rootTermsSpec l).Valid 6 = true := by
  induction l with
  | nil => exact cartanSpec_valid (vecZero_length 6)
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    exact addSpec_valid (scaleSpec_valid p.2 (rootSpec_valid hl.1)) (ih hl.2)
private def e6ReindexTerms (l : List (List ℤ × ℤ)) : List (List ℤ × ℤ) :=
  l.map fun p ↦ (e6ReindexList p.1, e6InvSign p.1 * p.2)
private theorem e6ReindexList_isRoot {r : List ℤ} (hr : eIsRoot 6 r = true) :
    eIsRoot 6 (e6ReindexList r) = true := by
  rw [eIsRoot_eq_true_iff]; refine ⟨rfl, ?_⟩; rw [vecOfList_e6ReindexList]
  simpa only [_root_.Matrix.coe_normTwoShellCongr_apply] using
    (_root_.Matrix.normTwoShellCongr e6_reindex_eq
      ⟨vecOfList 6 r, ((eIsRoot_eq_true_iff 6 r).mp hr).2⟩).2

private theorem e6ReindexK_rootTermsSpec (K : Type u) [Field K] {l : List (List ℤ × ℤ)}
    (hl : l.all (fun p ↦ eIsRoot 6 p.1) = true) :
    e6ReindexK K (evalShellK K (CartanMatrix.E 6) (rootTermsSpec l)) =
      evalShellK K (CartanMatrix.E 6) (rootTermsSpec (e6ReindexTerms l)) := by
  induction l with
  | nil =>
    simp only [rootTermsSpec, e6ReindexTerms, List.map_nil, evalShellK_cartanSpec,
      vecOfList_vecZero, shellCartan_def, map_zero, TensorProduct.tmul_zero]
  | cons p rest ih =>
    rcases p with ⟨r, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [rootTermsSpec, e6ReindexTerms, List.map_cons, evalShellK_addSpec,
      evalShellK_scaleSpec, evalShellK_rootSpec K hl.1,
      evalShellK_rootSpec K (e6ReindexList_isRoot hl.1), map_add, map_smul, e6ReindexK_root,
      e6_inversionSign_eq, smul_smul, Int.cast_mul, mul_comm, ih hl.2]
    congr 3; apply Subtype.ext
    rw [_root_.Matrix.coe_normTwoShellCongr_apply]; exact (vecOfList_e6ReindexList r).symm
private theorem e6ReindexTerms_valid {l : List (List ℤ × ℤ)}
    (hl : l.all (fun p ↦ eIsRoot 6 p.1) = true) :
    (e6ReindexTerms l).all (fun p ↦ eIsRoot 6 p.1) = true := by
  rw [List.all_eq_true] at hl ⊢
  intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact e6ReindexList_isRoot (hl q hq)

private theorem evalShellK_rootTermsSpec_mem_f4Fix (K : Type u) [Field K]
    {l : List (List ℤ × ℤ)}
    (hl : l.all (fun p ↦ eIsRoot 6 p.1) = true)
    (hfix : isZeroSpec (addSpec 6 (rootTermsSpec (e6ReindexTerms l))
      (scaleSpec 6 (-1) (rootTermsSpec l))) = true) :
    evalShellK K (CartanMatrix.E 6) (rootTermsSpec l) ∈ f4Fix K := by
  rw [mem_f4Fix_iff, e6ReindexK_rootTermsSpec K hl]
  have hval := addSpec_valid (rootTermsSpec_valid (e6ReindexTerms_valid hl))
    (scaleSpec_valid (-1) (rootTermsSpec_valid hl))
  have h0 := evalShellK_eq_zero_of_isZeroSpec K hval hfix
  rw [evalShellK_addSpec, evalShellK_scaleSpec, Int.cast_neg, Int.cast_one, neg_one_smul] at h0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)

private def f4WeightList (j : Fin DynkinType.F4.rank) (r : List ℤ) : ℤ :=
  match j.1 with
  | 0 => r.getD 1 0
  | 1 => r.getD 3 0
  | 2 => r.getD 2 0 + r.getD 4 0
  | _ => r.getD 0 0 + r.getD 5 0
private theorem f4Weight_dot_vecOfList (j : Fin DynkinType.F4.rank) (r : List ℤ) :
    f4Weight j ⬝ᵥ vecOfList 6 r = f4WeightList j r := by
  fin_cases j <;>
    simp [dotProduct, Fin.sum_univ_six, f4Weight, f4WeightList, vecOfList_length_getD]

private theorem shellGradeDeriv_rootTermsSpec (K : Type u) [Field K]
    (j : Fin DynkinType.F4.rank) (m : ℤ)
    {l : List (List ℤ × ℤ)}
    (hl : l.all (fun p ↦ eIsRoot 6 p.1 && decide (f4WeightList j p.1 = m)) = true) :
    shellGradeDeriv (CartanMatrix.E 6) K (f4Weight j)
      (evalShellK K (CartanMatrix.E 6) (rootTermsSpec l)) =
      (m : K) • evalShellK K (CartanMatrix.E 6) (rootTermsSpec l) := by
  induction l with
  | nil =>
    simp only [rootTermsSpec, evalShellK_cartanSpec, vecOfList_vecZero, shellCartan_def,
      map_zero, TensorProduct.tmul_zero, smul_zero]
  | cons p rest ih =>
    rcases p with ⟨r, c⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [rootTermsSpec, evalShellK_addSpec, evalShellK_scaleSpec,
      evalShellK_rootSpec K hl.1.1, map_add, map_smul, shellGradeDeriv_root,
      f4Weight_dot_vecOfList, hl.1.2, ih hl.2, smul_add, smul_comm (c : K) (m : K)]

private theorem f4ShellEquiv_symm_rootTermsSpec_mem_grade (K : Type u) [Field K] [IsAlgClosed K]
    [CharZero K] (ht : DynkinType.F4.Valid) (j : Fin DynkinType.F4.rank) (m : ℤ)
    {l : List (List ℤ × ℤ)}
    (hl : l.all (fun p ↦ eIsRoot 6 p.1 && decide (f4WeightList j p.1 = m)) = true)
    (hfix : isZeroSpec (addSpec 6 (rootTermsSpec (e6ReindexTerms l))
      (scaleSpec 6 (-1) (rootTermsSpec l))) = true) :
    have hroots : l.all (fun p ↦ eIsRoot 6 p.1) = true :=
      List.all_eq_true.mpr fun p hp ↦ (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hl p hp)).1
    (f4ShellEquiv K ht).symm ⟨evalShellK K (CartanMatrix.E 6) (rootTermsSpec l),
      evalShellK_rootTermsSpec_mem_f4Fix K hroots hfix⟩ ∈ gradeSubmodule .F4 ht j m K := by
  intro hroots
  rw [mem_gradeSubmodule_iff_deriv K (f4ShellEquiv K ht) j (f4GradeDeriv K j)
    (f4GradeDeriv_lie K j) (f4GradeDeriv_e K ht j) (f4GradeDeriv_f K ht j) m,
    LieEquiv.apply_symm_apply]
  exact Subtype.ext (shellGradeDeriv_rootTermsSpec K j m hl)

private theorem shellBasis_repr_e6ReindexK_inr (K : Type u) [Field K]
    (v : K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6))
    (b : (CartanMatrix.E 6).normTwoShell) :
    let b' := _root_.Matrix.normTwoShellCongr e6_reindex_eq b
    (shellBasis (CartanMatrix.E 6) K).repr (e6ReindexK K v) (.inr b) =
      ((_root_.Matrix.inversionSign (CartanMatrix.E 6) σE6 b'.1 : ℤ) : K) *
        (shellBasis (CartanMatrix.E 6) K).repr v (.inr b') := by
  intro b'
  let sb := shellBasis (CartanMatrix.E 6) K
  have hinv : _root_.Matrix.normTwoShellCongr e6_reindex_eq b' = b := by
    apply Subtype.ext; ext i
    simp only [b', _root_.Matrix.coe_normTwoShellCongr_apply, Function.comp_apply,
      σE6_symm, σE6_involutive]
  conv_lhs => rw [← shellBasis_sum_repr (CartanMatrix.E 6) K v]
  rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ idx ∈ (sb.repr v).support,
      sb.repr (e6ReindexK K (sb.repr v idx • sb idx)) (.inr b) =
        if idx = .inr b' then
          ((_root_.Matrix.inversionSign (CartanMatrix.E 6) σE6 b'.1 : ℤ) : K) *
            sb.repr v (.inr b')
        else 0 := by
    intro idx _
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    cases idx with
    | inl m =>
      rw [shellBasis_inl, ← shellCartan_def, e6ReindexK_cartan, shellBasis_repr_shellCartan_inr,
        mul_zero]
      simp
    | inr a =>
      rw [shellBasis_inr, ← shellRoot_def, e6ReindexK_root, map_smul, Finsupp.smul_apply,
        smul_eq_mul, shellBasis_repr_shellRoot_inr]
      have heq_iff : _root_.Matrix.normTwoShellCongr e6_reindex_eq a = b ↔ a = b' := by
        constructor
        · intro h
          apply Subtype.ext; ext i
          have h1 := congrFun (congrArg Subtype.val h) (σE6.symm i)
          simpa only [b', _root_.Matrix.coe_normTwoShellCongr_apply, Function.comp_apply,
            σE6_symm, σE6_involutive] using h1
        · intro h; rw [h, hinv]
      by_cases hab : a = b'
      · subst hab; rw [heq_iff.mpr rfl]; simp [mul_comm]
      · have hne := mt heq_iff.mp hab; simp [hne, hab]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : (.inr b') ∈ (sb.repr v).support
  · simp [sb, hmem]
  · have h0 : sb.repr v (.inr b') = 0 := Finsupp.notMem_support_iff.mp hmem
    simp [sb, hmem, h0]

/-! ### Section 3: Nodes 1 and 2 (`dim_bound`: `3 * 18 > 52`) -/

private def f4OrbitTerms (r : List ℤ) : List (List ℤ × ℤ) :=
  if e6ReindexList r == r then [(r, 1)] else [(r, 1), (e6ReindexList r, e6InvSign r)]
private def f4CommonNeg17 : List (List ℤ) :=
  [ [-1, -2, -2, -3, -2, -1], [-1, -1, -2, -3, -2, -1], [-1, -1, -2, -2, -2, -1],
    [-1, -1, -2, -2, -1, -1], [-1, -1, -2, -2, -1, 0],  [-1, -1, -1, -2, -1, -1],
    [-1, -1, -1, -2, -1, 0],  [-1, -1, -1, -1, -1, -1], [-1, -1, -1, -1, -1, 0],
    [-1, -1, -1, -1, 0, 0],   [-1, 0, -1, -1, -1, -1],  [-1, 0, -1, -1, -1, 0],
    [-1, 0, -1, -1, 0, 0],    [0, -1, -1, -2, -1, 0],   [0, -1, -1, -1, -1, 0],
    [0, -1, -1, -1, 0, 0],    [0, 0, -1, -1, -1, 0] ]
private def f4Node1Neg18 : List (List ℤ × List (List ℤ × ℤ)) :=
  (f4CommonNeg17 ++ [[0, -1, 0, -1, 0, 0]]).map fun r ↦ (r, f4OrbitTerms r)
private def f4Node2Neg18 : List (List ℤ × List (List ℤ × ℤ)) :=
  (f4CommonNeg17 ++ [[-1, 0, -1, 0, 0, 0]]).map fun r ↦ (r, f4OrbitTerms r)

private def checkF4NegOrbitList (j : Fin DynkinType.F4.rank)
    (items : List (List ℤ × List (List ℤ × ℤ))) : Bool :=
  let specs := items.map fun p ↦ rootTermsSpec p.2
  let reps := items.map Prod.fst
  items.all (fun p ↦
    decide (f4WeightList j p.1 < 0) &&
    p.2.all (fun t ↦ eIsRoot 6 t.1 && decide (f4WeightList j t.1 = f4WeightList j p.1)) &&
    isZeroSpec (addSpec 6 (rootTermsSpec (e6ReindexTerms p.2))
      (scaleSpec 6 (-1) (rootTermsSpec p.2)))) &&
  checkValidRoots 6 reps && checkTriangular specs reps

private theorem f4_card_negRoots_ge_of_check (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.F4.Valid) (j : Fin DynkinType.F4.rank)
    (items : List (List ℤ × List (List ℤ × ℤ)))
    (hchk : checkF4NegOrbitList j items = true) :
    items.length ≤
      Nat.card {γ : Fin DynkinType.F4.numRoots // γ ∉ parabolicRoots .F4 ht ({j}ᶜ)} := by
  let φ := f4ShellEquiv K ht
  simp only [checkF4NegOrbitList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hitems, hreps⟩, htri⟩ := hchk
  let specs := items.map fun p ↦ rootTermsSpec p.2
  let reps := items.map Prod.fst
  have hvalid_specs : specs.all (ShellSpec.Valid 6) = true := by
    rw [List.all_eq_true]
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact rootTermsSpec_valid (List.all_eq_true.mpr fun t ht' ↦
      (hitems p hp).1.2 t ht' |>.1)
  let mkVec : Fin items.length → negUnipotentSubmodule .F4 ht ({j}ᶜ) K := fun k ↦
    let p := items.get k
    have hp := hitems p (List.get_mem items k)
    have hroots : p.2.all (fun t ↦ eIsRoot 6 t.1) = true :=
      List.all_eq_true.mpr fun t ht' ↦ (hp.1.2 t ht').1
    have hgrd : p.2.all (fun t ↦ eIsRoot 6 t.1 &&
        decide (f4WeightList j t.1 = f4WeightList j p.1)) = true :=
      List.all_eq_true.mpr fun t ht' ↦ by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact hp.1.2 t ht'
    ⟨φ.symm ⟨evalShellK K (CartanMatrix.E 6) (rootTermsSpec p.2),
        evalShellK_rootTermsSpec_mem_f4Fix K hroots hp.2⟩,
      gradeSubmodule_le_negUnipotent K hp.1.1
        (f4ShellEquiv_symm_rootTermsSpec_mem_grade K ht j (f4WeightList j p.1) hgrd hp.2)⟩
  let xs : List (negUnipotentSubmodule .F4 ht ({j}ᶜ) K) := (List.finRange items.length).map mkVec
  let f : negUnipotentSubmodule .F4 ht ({j}ᶜ) K →ₗ[K]
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) :=
    ((f4Fix K).toSubmodule.subtype.comp φ.toLinearMap).comp (Submodule.subtype _)
  have hli : LinearIndependent K mkVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hlen_reps : reps.length = items.length := List.length_map _
    have hlen_xs : xs.length = reps.length := by
      simp only [xs, List.length_map, List.length_finRange, hlen_reps]
    have hc' : f (∑ k : Fin reps.length,
        c ⟨k.1, by rw [← hlen_reps]; exact k.2⟩ •
          xs.get ⟨k.1, hlen_xs.symm ▸ k.2⟩) = 0 := by
      have hsum_eq : (∑ k : Fin reps.length,
            c ⟨k.1, by rw [← hlen_reps]; exact k.2⟩ •
              xs.get ⟨k.1, hlen_xs.symm ▸ k.2⟩) =
          ∑ k : Fin items.length, c k • mkVec k := by
        refine Finset.sum_equiv (finCongr hlen_reps) (fun _ ↦ by simp) fun k _ ↦ ?_
        simp [xs, Fin.cast]
      rw [hsum_eq, hc, map_zero]
    have h0 := injective_on_span_of_checkTriangular K f xs specs reps
      (by simp [xs, reps]) hvalid_specs hreps htri (fun k ↦ by
        have hk : k.1 < items.length := by rw [← hlen_reps]; exact k.2
        have hkm : k.1 < specs.length := by simp [specs, hk]
        simp only [xs, f, specs, List.get_eq_getElem, List.getElem_map, List.getElem_finRange,
          LinearMap.comp_apply, Submodule.coe_subtype, LieHom.coe_toLinearMap,
          LieEquiv.coe_toLieHom, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm,
          Option.getD_some]
        change (φ (φ.symm _)).1 = _
        rw [LieEquiv.apply_symm_apply]
        rfl)
      (fun k ↦ c ⟨k.1, by rw [← hlen_reps]; exact k.2⟩) hc'
    intro k
    exact h0 ⟨k.1, by rw [hlen_reps]; exact k.2⟩
  rw [card_not_mem_parabolicRoots_eq_finrank_of_equiv K
    (LieEquiv.refl : (K ⊗[ℚ] DynkinType.F4.lieAlgebra ht) ≃ₗ⁅K⁆ _) j
    (negUnipotentSubmodule .F4 ht ({j}ᶜ) K) (fun _ ↦ Iff.rfl)]
  simpa using hli.fintype_card_le_finrank

private theorem f4_node1_check : checkF4NegOrbitList f4I1 f4Node1Neg18 = true := by decide
private theorem f4_node2_check : checkF4NegOrbitList f4I2 f4Node2Neg18 = true := by decide

/-! ### Section 4: Nodes 0 and 3 (5-Grading `n = 3` Obstructions) -/

private theorem f4_hself (ht : DynkinType.F4.Valid) (j : Fin DynkinType.F4.rank)
    (γ : Fin DynkinType.F4.numRoots) :
    rootCoord .F4 ht (longestRootPerm .F4 ht γ) j = -rootCoord .F4 ht γ j :=
  rootCoord_longestRootPerm_self_of_forall_diagramSymmetry .F4 ht (i := j)
    (fun σ hσ ↦ by rw [diagramSymmetry_F4_eq_bot, Subgroup.mem_bot] at hσ; rw [hσ]; rfl) γ

private def f4HighestRoot : List ℤ := [1, 2, 2, 3, 2, 1]
private theorem f4_highestRoot_valid :
    ([(f4HighestRoot, (1 : ℤ))]).all (fun p ↦ eIsRoot 6 p.1) = true := by decide
private theorem f4_highestRoot_fix :
    isZeroSpec (addSpec 6 (rootTermsSpec (e6ReindexTerms [(f4HighestRoot, 1)]))
      (scaleSpec 6 (-1) (rootTermsSpec [(f4HighestRoot, 1)]))) = true := by decide

private theorem f4_exists_rootCoord_eq_two (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.F4.Valid) (j : Fin DynkinType.F4.rank)
    (hgrd : ([(f4HighestRoot, (1 : ℤ))]).all
      (fun p ↦ eIsRoot 6 p.1 && decide (f4WeightList j p.1 = 2)) = true) :
    ∃ γ : Fin DynkinType.F4.numRoots, rootCoord .F4 ht γ j = 2 := by
  let vθ : f4Fix K := ⟨evalShellK K (CartanMatrix.E 6) (rootTermsSpec [(f4HighestRoot, 1)]),
    evalShellK_rootTermsSpec_mem_f4Fix K f4_highestRoot_valid f4_highestRoot_fix⟩
  have hvθ_ne : vθ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : f4Fix K ↦
      (shellBasis (CartanMatrix.E 6) K).repr z.1
        (.inr ⟨vecOfList 6 f4HighestRoot,
          ((eIsRoot_eq_true_iff 6 f4HighestRoot).mp (by decide)).2⟩)) h0
    rw [ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply,
      shellBasis_repr_evalShellK_inr K (rootTermsSpec_valid f4_highestRoot_valid) (by decide)] at h1
    have hrc : rootCoeffSpec (rootTermsSpec [(f4HighestRoot, 1)]) f4HighestRoot = 1 := by decide
    rw [hrc, Int.cast_one] at h1
    exact one_ne_zero h1
  exact f4_exists_rootCoord_eq K ht j (by decide) vθ hvθ_ne
    (Subtype.ext (shellGradeDeriv_rootTermsSpec K j 2 hgrd))

private theorem f4_ad_pow_coe (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.F4.Valid) (W : K ⊗[ℚ] DynkinType.F4.lieAlgebra ht) (r : ℕ)
    (z : K ⊗[ℚ] DynkinType.F4.lieAlgebra ht) :
    (f4ShellEquiv K ht ((LieAlgebra.ad K _ W ^ r) z)).1 =
      (LieAlgebra.ad K _ (f4ShellEquiv K ht W).1 ^ r) (f4ShellEquiv K ht z).1 := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change (f4ShellEquiv K ht ⁅W, (LieAlgebra.ad K _ W ^ r) z⁆).1 = _
    rw [LieEquiv.map_lie, LieSubalgebra.coe_bracket, ih]; rfl
private theorem f4_ad_pow_four_apply (K : Type u) [Field K] {L : Type*} [LieRing L]
    [LieAlgebra K L] (W y : L) :
    (LieAlgebra.ad K L W ^ 4) y = ⁅W, ⁅W, ⁅W, ⁅W, y⁆⁆⁆⁆ := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', mul_apply_eq_comp,
    show (3 : ℕ) = 2 + 1 from rfl, pow_succ', mul_apply_eq_comp,
    show (2 : ℕ) = 1 + 1 from rfl, pow_succ', mul_apply_eq_comp, pow_one]; rfl
private theorem f4_ad_pow_two_apply (K : Type u) [Field K] {L : Type*} [LieRing L]
    [LieAlgebra K L] (W y : L) :
    (LieAlgebra.ad K L W ^ 2) y = ⁅W, ⁅W, y⁆⁆ := by
  rw [sq, mul_apply_eq_comp]; rfl

private def f4Node0W1 : List (List ℤ × ℤ) :=
  [([-1, -1, -1, -1, -1, -1], 1), ([0, -1, -1, -2, -1, 0], 1)]
private def f4Node0Y2 : List (List ℤ × ℤ) :=
  [([-1, -2, -2, -3, -2, -1], 1)]
private theorem f4_node0_W1_check :
    f4Node0W1.all (fun p ↦ eIsRoot 6 p.1 && decide (f4WeightList f4I0 p.1 = -1)) &&
    isZeroSpec (addSpec 6 (rootTermsSpec (e6ReindexTerms f4Node0W1))
      (scaleSpec 6 (-1) (rootTermsSpec f4Node0W1))) &&
    decide (rootCoeffSpec (iterBracketSpec 6 4 (rootTermsSpec f4Node0W1)
      (rootTermsSpec [(f4HighestRoot, 1)])) [-1, -2, -2, -3, -2, -1] ≠ 0) = true := by decide
private theorem f4_node0_Y2_check :
    f4Node0Y2.all (fun p ↦ eIsRoot 6 p.1 && decide (f4WeightList f4I0 p.1 = -2)) &&
    isZeroSpec (addSpec 6 (rootTermsSpec (e6ReindexTerms f4Node0Y2))
      (scaleSpec 6 (-1) (rootTermsSpec f4Node0Y2))) &&
    decide (rootCoeffSpec (iterBracketSpec 6 2 (rootTermsSpec f4Node0Y2)
      (rootTermsSpec [(f4HighestRoot, 1)])) [-1, -2, -2, -3, -2, -1] ≠ 0) = true := by decide

private theorem f4_node0_not_three {ht : DynkinType.F4.Valid}
    (D : DynkinType.ChevalleyDatum .F4 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({f4I0}ᶜ) 3 := by
  let φ := f4ShellEquiv K ht
  have h5 : ∀ γ : Fin DynkinType.F4.numRoots, |rootCoord .F4 ht γ f4I0| ≤ 2 := by
    refine f4_abs_rootCoord_le K ht f4I0 (by omega) fun a ↦ ?_
    have hsq := abs_coord_le_of_dualVec (B := CartanMatrix.E 6) instFactPosDefE6.out
      (i := 1) (w := ![1, 2, 2, 3, 2, 1]) (d := 1) (by omega) (by decide) a
    have hdot : f4Weight f4I0 ⬝ᵥ a.1 = a.1 1 := by simp [dotProduct, Fin.sum_univ_six, f4Weight]
    rw [hdot, abs_le]
    have h4 : a.1 1 ^ 2 ≤ 4 := by simpa using hsq
    constructor <;> nlinarith
  have hθ_grd : ([(f4HighestRoot, (1 : ℤ))]).all (fun p ↦ eIsRoot 6 p.1 &&
      decide (f4WeightList f4I0 p.1 = 2)) = true := by decide
  have h2_nonempty := f4_exists_rootCoord_eq_two K ht f4I0 hθ_grd
  let vθ : f4Fix K := ⟨evalShellK K (CartanMatrix.E 6) (rootTermsSpec [(f4HighestRoot, 1)]),
    evalShellK_rootTermsSpec_mem_f4Fix K f4_highestRoot_valid f4_highestRoot_fix⟩
  let yθ : gradeSubmodule .F4 ht f4I0 2 K :=
    ⟨φ.symm vθ, f4ShellEquiv_symm_rootTermsSpec_mem_grade K ht f4I0 2 hθ_grd f4_highestRoot_fix⟩
  have hspan_y : ∀ y : gradeSubmodule .F4 ht f4I0 2 K, ∃ c : K, y = c • yθ := by
    intro y
    let sb := shellBasis (CartanMatrix.E 6) K
    let aθ : (CartanMatrix.E 6).normTwoShell :=
      ⟨vecOfList 6 f4HighestRoot, ((eIsRoot_eq_true_iff 6 f4HighestRoot).mp (by decide)).2⟩
    refine ⟨sb.repr (φ y.1).1 (.inr aθ), Subtype.ext (φ.injective (Subtype.ext ?_))⟩
    obtain ⟨hcart, hroot⟩ := (f4_mem_gradeSubmodule_iff K ht f4I0 2 y.1).mp y.2
    have hvyθ : (φ (sb.repr (φ y.1).1 (.inr aθ) • yθ.1)).1 =
        sb.repr (φ y.1).1 (.inr aθ) • shellRoot (CartanMatrix.E 6) K aθ := by
      rw [map_smul, SetLike.val_smul]
      congr 1; change (φ (φ.symm vθ)).1 = _; rw [LieEquiv.apply_symm_apply]
      dsimp only [vθ, rootTermsSpec]
      rw [evalShellK_addSpec, evalShellK_scaleSpec, evalShellK_rootSpec K (by decide),
        evalShellK_cartanSpec, vecOfList_vecZero, shellCartan_def, map_zero,
        TensorProduct.tmul_zero, add_zero, Int.cast_one, one_smul]
    change (φ y.1).1 = (φ (sb.repr (φ y.1).1 (.inr aθ) • yθ.1)).1
    rw [hvyθ]; apply sb.repr.injective; ext (q | a)
    · rw [hcart (by decide) q, map_smul, Finsupp.smul_apply, smul_eq_mul,
        shellBasis_repr_shellRoot_inl, mul_zero]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, shellBasis_repr_shellRoot_inr]
      by_cases ha : a.1 1 = 2
      · have haeq : a = aθ := Subtype.ext (eq_highestRoot_of_coord_eq_two instFactPosDefE6.out
          (i := 1) (θ := vecOfList 6 f4HighestRoot) aθ.2 (by decide) ha)
        subst haeq; simp
      · have hdot : f4Weight f4I0 ⬝ᵥ a.1 ≠ 2 := by
          simpa [dotProduct, Fin.sum_univ_six, f4Weight] using ha
        have hne : aθ ≠ a := fun heq ↦ ha (by rw [← heq]; decide)
        rw [hroot a hdot]; simp [hne]
  have h1d_inj : ∀ (m : ℕ) (spec : List (List ℤ × ℤ))
      (hvr : spec.all (fun p ↦ eIsRoot 6 p.1) = true)
      (hrc : rootCoeffSpec (iterBracketSpec 6 m (rootTermsSpec spec)
        (rootTermsSpec [(f4HighestRoot, 1)])) [-1, -2, -2, -3, -2, -1] ≠ 0)
      (W : K ⊗[ℚ] DynkinType.F4.lieAlgebra ht)
      (hW : (φ W).1 = evalShellK K (CartanMatrix.E 6) (rootTermsSpec spec))
      (y : gradeSubmodule .F4 ht f4I0 2 K),
      (LieAlgebra.ad K _ W ^ m) y.1 = 0 → y = 0 := by
    intro m spec hvr hrc W hW y hy
    obtain ⟨c, rfl⟩ := hspan_y y
    have hy0 : (φ yθ.1).1 =
        evalShellK K (CartanMatrix.E 6) (rootTermsSpec [(f4HighestRoot, 1)]) :=
      congrArg Subtype.val (LieEquiv.apply_symm_apply φ _)
    have h0 : c • evalShellK K (CartanMatrix.E 6)
        (iterBracketSpec 6 m (rootTermsSpec spec) (rootTermsSpec [(f4HighestRoot, 1)])) = 0 := by
      rw [evalShellK_iterBracketSpec K m (rootTermsSpec_valid hvr)
        (rootTermsSpec_valid f4_highestRoot_valid), ← hW, ← hy0]
      have hmap := congrArg (fun z ↦ (φ z).1) hy
      rw [f4_ad_pow_coe, SetLike.val_smul, map_smul, SetLike.val_smul, map_smul, map_zero,
        ZeroMemClass.coe_zero] at hmap
      exact hmap
    let aNeg : (CartanMatrix.E 6).normTwoShell :=
      ⟨vecOfList 6 [-1, -2, -2, -3, -2, -1],
        ((eIsRoot_eq_true_iff 6 [-1, -2, -2, -3, -2, -1]).mp (by decide)).2⟩
    have hval := congrArg (fun z ↦ (shellBasis (CartanMatrix.E 6) K).repr z (.inr aNeg)) h0
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply,
      shellBasis_repr_evalShellK_inr K (iterBracketSpec_valid m (rootTermsSpec_valid hvr)
        (rootTermsSpec_valid f4_highestRoot_valid)) (by decide)] at hval
    rw [(mul_eq_zero.mp hval).resolve_right (Int.cast_ne_zero.mpr hrc), zero_smul]
  have hW1_c := f4_node0_W1_check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hW1_c
  have hW1_r : f4Node0W1.all (fun p ↦ eIsRoot 6 p.1) = true :=
    List.all_eq_true.mpr fun p hp ↦ (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp hW1_c.1.1 p hp)).1
  let W₁ : gradeSubmodule .F4 ht f4I0 (-1) K :=
    ⟨φ.symm ⟨evalShellK K (CartanMatrix.E 6) (rootTermsSpec f4Node0W1),
        evalShellK_rootTermsSpec_mem_f4Fix K hW1_r hW1_c.1.2⟩,
      f4ShellEquiv_symm_rootTermsSpec_mem_grade K ht f4I0 (-1) hW1_c.1.1 hW1_c.1.2⟩
  have hY2_c := f4_node0_Y2_check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hY2_c
  have hY2_r : f4Node0Y2.all (fun p ↦ eIsRoot 6 p.1) = true :=
    List.all_eq_true.mpr fun p hp ↦ (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp hY2_c.1.1 p hp)).1
  let Y₂ : gradeSubmodule .F4 ht f4I0 (-2) K :=
    ⟨φ.symm ⟨evalShellK K (CartanMatrix.E 6) (rootTermsSpec f4Node0Y2),
        evalShellK_rootTermsSpec_mem_f4Fix K hY2_r hY2_c.1.2⟩,
      f4ShellEquiv_symm_rootTermsSpec_mem_grade K ht f4I0 (-2) hY2_c.1.1 hY2_c.1.2⟩
  refine not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective K D h5
    (f4_hself ht f4I0) h2_nonempty W₁
    (fun y hy ↦ h1d_inj 4 f4Node0W1 hW1_r hW1_c.2 W₁.1
      (congrArg Subtype.val (LieEquiv.apply_symm_apply φ _)) y
      (by rw [f4_ad_pow_four_apply]; exact hy))
    Y₂ (fun y hy ↦ h1d_inj 2 f4Node0Y2 hY2_r hY2_c.2 Y₂.1
      (congrArg Subtype.val (LieEquiv.apply_symm_apply φ _)) y
      (by rw [f4_ad_pow_two_apply]; exact hy))

private def f4Node3G2 : List (List ℤ × List (List ℤ × ℤ)) :=
  [ ([1, 0, 1, 1, 1, 1], [([1, 0, 1, 1, 1, 1], 1)]),
    ([1, 1, 1, 1, 1, 1], [([1, 1, 1, 1, 1, 1], 1)]),
    ([1, 1, 1, 2, 1, 1], [([1, 1, 1, 2, 1, 1], 1)]),
    ([1, 1, 1, 2, 2, 1], [([1, 1, 1, 2, 2, 1], 1), ([1, 1, 2, 2, 1, 1], -1)]),
    ([1, 1, 2, 2, 2, 1], [([1, 1, 2, 2, 2, 1], 1)]),
    ([1, 1, 2, 3, 2, 1], [([1, 1, 2, 3, 2, 1], 1)]),
    ([1, 2, 2, 3, 2, 1], [([1, 2, 2, 3, 2, 1], 1)]) ]
private def f4Node3W1 : List (List ℤ × ℤ) :=
  [([-1, -1, -1, -1, -1, 0], 1), ([-1, 0, -1, -1, 0, 0], 1),
   ([0, -1, -1, -1, -1, -1], -1), ([0, 0, 0, -1, -1, -1], 1)]
private def f4Node3Y2 : List (List ℤ × ℤ) :=
  [([-1, -1, -2, -2, -1, -1], 1), ([-1, -1, -1, -2, -2, -1], -1)]
private def f4Node3Targets : List (List ℤ) :=
  [ [-1, -2, -2, -3, -2, -1], [-1, -1, -2, -3, -2, -1], [-1, -1, -2, -2, -2, -1],
    [-1, -1, -2, -2, -1, -1], [-1, -1, -1, -2, -1, -1], [-1, -1, -1, -1, -1, -1],
    [-1, 0, -1, -1, -1, -1] ]
private def f4Node3Imgs (m : ℕ) (spec : List (List ℤ × ℤ)) : List ShellSpec :=
  f4Node3G2.map fun p ↦ iterBracketSpec 6 m (rootTermsSpec spec) (rootTermsSpec p.2)

private theorem e6_root_abs_zero_and_five (a : (CartanMatrix.E 6).normTwoShell) :
    |a.1 0| ≤ 1 ∧ |a.1 5| ≤ 1 := by
  have ha0 : |a.1 0| ≤ 1 := by
    have h := e6_quad_sos a; rw [abs_le]; constructor <;> nlinarith
  have ha5 : |a.1 5| ≤ 1 := by
    have h := e6_quad_sos (_root_.Matrix.normTwoShellCongr e6_reindex_eq a)
    have hg0 : σE6 0 = 5 := by decide
    have h05 : (_root_.Matrix.normTwoShellCongr e6_reindex_eq a).1 0 = a.1 5 := by
      rw [_root_.Matrix.coe_normTwoShellCongr_apply, Function.comp_apply, σE6_symm, hg0]
    rw [h05] at h; rw [abs_le]; constructor <;> nlinarith
  exact ⟨ha0, ha5⟩

private theorem e6_quad_sos_a0_a5_one {a : (CartanMatrix.E 6).normTwoShell}
    (h0 : a.1 0 = 1) (h5 : a.1 5 = 1) :
    (2 * a.1 2 - 3) ^ 2 + (2 * (a.1 3 - a.1 2) - 1) ^ 2 +
      (2 * (a.1 1 + a.1 4 - a.1 3) - 1) ^ 2 + (2 * (a.1 4 - a.1 1) - 1) ^ 2 = 4 := by
  have h := _root_.Matrix.mem_normTwoShell.mp a.2; rw [e6_quad_eq, h0, h5] at h; linarith

private theorem f4_node3_e6_roots_classify {a : (CartanMatrix.E 6).normTwoShell}
    (hsum : a.1 0 + a.1 5 = 2) :
    a.1 = vecOfList 6 [1, 0, 1, 1, 1, 1] ∨ a.1 = vecOfList 6 [1, 1, 1, 1, 1, 1] ∨
    a.1 = vecOfList 6 [1, 1, 1, 2, 1, 1] ∨ a.1 = vecOfList 6 [1, 1, 1, 2, 2, 1] ∨
    a.1 = vecOfList 6 [1, 1, 2, 2, 1, 1] ∨ a.1 = vecOfList 6 [1, 1, 2, 2, 2, 1] ∨
    a.1 = vecOfList 6 [1, 1, 2, 3, 2, 1] ∨ a.1 = vecOfList 6 [1, 2, 2, 3, 2, 1] := by
  obtain ⟨ha0, ha5⟩ := e6_root_abs_zero_and_five a
  have h0 : a.1 0 = 1 := by rw [abs_le] at ha0 ha5; omega
  have h5 : a.1 5 = 1 := by rw [abs_le] at ha0 ha5; omega
  have hsos := e6_quad_sos_a0_a5_one h0 h5
  have hodd : ∀ z : ℤ, 1 ≤ (2 * z - 1) ^ 2 := fun z ↦ by
    rcases le_or_gt z 0 with hz | hz <;> nlinarith
  have h1 : 1 ≤ (2 * a.1 2 - 3) ^ 2 := by
    simpa [show 2 * (a.1 2 - 1) - 1 = 2 * a.1 2 - 3 by ring] using hodd (a.1 2 - 1)
  have h2 := hodd (a.1 3 - a.1 2); have h3 := hodd (a.1 1 + a.1 4 - a.1 3)
  have h4 := hodd (a.1 4 - a.1 1)
  have h01 : ∀ z : ℤ, (2 * z - 1) ^ 2 = 1 → z = 0 ∨ z = 1 := fun z hz ↦ by
    rcases sq_eq_one_iff.mp hz with h | h <;> omega
  have he1 : a.1 2 = 1 ∨ a.1 2 = 2 := by
    rcases sq_eq_one_iff.mp (by linarith : (2 * a.1 2 - 3) ^ 2 = 1) with h | h <;> omega
  have he2 := h01 (a.1 3 - a.1 2) (by linarith)
  have he3 := h01 (a.1 1 + a.1 4 - a.1 3) (by linarith)
  have he4 := h01 (a.1 4 - a.1 1) (by linarith)
  have hv : ∀ {x0 x1 x2 x3 x4 x5 : ℤ},
      a.1 0 = x0 → a.1 1 = x1 → a.1 2 = x2 → a.1 3 = x3 → a.1 4 = x4 → a.1 5 = x5 →
      a.1 = vecOfList 6 [x0, x1, x2, x3, x4, x5] := fun c0 c1 c2 c3 c4 c5 ↦ by
    ext i; fin_cases i <;> simp [vecOfList_length_getD, c0, c1, c2, c3, c4, c5]
  rcases he1 with c2 | c2 <;> rcases he2 with c3 | c3 <;>
    rcases he3 with c14 | c14 <;> rcases he4 with c41 | c41
  all_goals try (exfalso; omega)
  · left; refine hv ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · right; left; refine hv ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · right; right; left; refine hv ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · right; right; right; left; refine hv ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · right; right; right; right; left; refine hv ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · right; right; right; right; right; left; refine hv ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · right; right; right; right; right; right; left; refine hv ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · right; right; right; right; right; right; right; refine hv ?_ ?_ ?_ ?_ ?_ ?_ <;> omega

private theorem f4_node3_g2_check :
    f4Node3G2.all (fun p ↦
      eIsRoot 6 p.1 &&
      p.2.all (fun t ↦ eIsRoot 6 t.1 && decide (f4WeightList f4I3 t.1 = 2)) &&
      isZeroSpec (addSpec 6 (rootTermsSpec (e6ReindexTerms p.2))
        (scaleSpec 6 (-1) (rootTermsSpec p.2)))) = true := by decide
private theorem f4_node3_g2_rep_coeff :
    ∀ j k : Fin 7,
      rootCoeffSpec (rootTermsSpec (f4Node3G2.get ⟨k.1, k.2⟩).2)
        (f4Node3G2.get ⟨j.1, j.2⟩).1 = if k = j then 1 else 0 := by decide
private theorem f4_node3_W1_check :
    f4Node3W1.all (fun p ↦ eIsRoot 6 p.1 && decide (f4WeightList f4I3 p.1 = -1)) &&
    isZeroSpec (addSpec 6 (rootTermsSpec (e6ReindexTerms f4Node3W1))
      (scaleSpec 6 (-1) (rootTermsSpec f4Node3W1))) &&
    (f4Node3Imgs 4 f4Node3W1).all (ShellSpec.Valid 6) && checkValidRoots 6 f4Node3Targets &&
    checkTriangular (f4Node3Imgs 4 f4Node3W1) f4Node3Targets = true := by decide
private theorem f4_node3_Y2_check :
    f4Node3Y2.all (fun p ↦ eIsRoot 6 p.1 && decide (f4WeightList f4I3 p.1 = -2)) &&
    isZeroSpec (addSpec 6 (rootTermsSpec (e6ReindexTerms f4Node3Y2))
      (scaleSpec 6 (-1) (rootTermsSpec f4Node3Y2))) &&
    (f4Node3Imgs 2 f4Node3Y2).all (ShellSpec.Valid 6) && checkValidRoots 6 f4Node3Targets &&
    checkTriangular (f4Node3Imgs 2 f4Node3Y2) f4Node3Targets = true := by decide

private theorem f4_node3_not_three {ht : DynkinType.F4.Valid}
    (D : DynkinType.ChevalleyDatum .F4 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({f4I3}ᶜ) 3 := by
  let φ := f4ShellEquiv K ht
  let sb := shellBasis (CartanMatrix.E 6) K
  have h5 : ∀ γ : Fin DynkinType.F4.numRoots, |rootCoord .F4 ht γ f4I3| ≤ 2 := by
    refine f4_abs_rootCoord_le K ht f4I3 (by omega) fun a ↦ ?_
    obtain ⟨ha0, ha5⟩ := e6_root_abs_zero_and_five a
    have hdot : f4Weight f4I3 ⬝ᵥ a.1 = a.1 0 + a.1 5 := by
      simp [dotProduct, Fin.sum_univ_six, f4Weight]
    rw [hdot, abs_le] at *; omega
  have h2_nonempty := f4_exists_rootCoord_eq_two K ht f4I3 (by decide)
  have hg2_chk := f4_node3_g2_check
  simp only [List.all_eq_true, Bool.and_eq_true] at hg2_chk
  let mkG2 : Fin 7 → gradeSubmodule .F4 ht f4I3 2 K := fun k ↦
    let p := f4Node3G2.get ⟨k.1, k.2⟩
    have hp := hg2_chk p (List.get_mem f4Node3G2 ⟨k.1, k.2⟩)
    have hroots : p.2.all (fun t ↦ eIsRoot 6 t.1) = true :=
      List.all_eq_true.mpr fun t ht' ↦ (hp.1.2 t ht').1
    have hgrd : p.2.all (fun t ↦ eIsRoot 6 t.1 && decide (f4WeightList f4I3 t.1 = 2)) = true :=
      List.all_eq_true.mpr fun t ht' ↦ Bool.and_eq_true _ _ |>.mpr (hp.1.2 t ht')
    ⟨φ.symm ⟨evalShellK K (CartanMatrix.E 6) (rootTermsSpec p.2),
        evalShellK_rootTermsSpec_mem_f4Fix K hroots hp.2⟩,
      f4ShellEquiv_symm_rootTermsSpec_mem_grade K ht f4I3 2 hgrd hp.2⟩
  let xs : List (gradeSubmodule .F4 ht f4I3 2 K) := (List.finRange 7).map mkG2
  have hspan_y : ∀ y : gradeSubmodule .F4 ht f4I3 2 K,
      ∃ c : Fin 7 → K, y = ∑ k : Fin 7, c k • mkG2 k := by
    intro y
    let repRoot : Fin 7 → (CartanMatrix.E 6).normTwoShell := fun k ↦
      let r := (f4Node3G2.get ⟨k.1, k.2⟩).1
      have hr := (hg2_chk _ (List.get_mem f4Node3G2 ⟨k.1, k.2⟩)).1.1
      ⟨vecOfList 6 r, ((eIsRoot_eq_true_iff 6 r).mp hr).2⟩
    let c : Fin 7 → K := fun k ↦ sb.repr (φ y.1).1 (.inr (repRoot k))
    refine ⟨c, Subtype.ext (φ.injective (Subtype.ext ?_))⟩
    obtain ⟨hcart, hroot⟩ := (f4_mem_gradeSubmodule_iff K ht f4I3 2 y.1).mp y.2
    have hrhs_val : (φ (∑ k : Fin 7, c k • mkG2 k).1).1 =
        ∑ k : Fin 7, c k • evalShellK K (CartanMatrix.E 6)
          (rootTermsSpec (f4Node3G2.get ⟨k.1, k.2⟩).2) := by
      rw [Submodule.coe_sum, map_sum]
      change (f4Fix K).subtype (∑ k : Fin 7, φ (c k • mkG2 k).1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (φ (c k • mkG2 k).1).1 = _
      rw [SetLike.val_smul, map_smul, SetLike.val_smul]
      congr 1; exact congrArg Subtype.val (LieEquiv.apply_symm_apply φ _)
    change (φ y.1).1 = (φ (∑ k : Fin 7, c k • mkG2 k).1).1
    rw [hrhs_val]
    have hcoeff_sum : ∀ r : List ℤ, (hr : eIsRoot 6 r = true) →
        sb.repr (∑ k : Fin 7, c k • evalShellK K (CartanMatrix.E 6)
            (rootTermsSpec (f4Node3G2.get ⟨k.1, k.2⟩).2))
          (.inr ⟨vecOfList 6 r, ((eIsRoot_eq_true_iff 6 r).mp hr).2⟩) =
        ∑ k : Fin 7, c k *
          (rootCoeffSpec (rootTermsSpec (f4Node3G2.get ⟨k.1, k.2⟩).2) r : K) := by
      intro r hr
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hroots_k : (f4Node3G2.get ⟨k.1, k.2⟩).2.all (fun t ↦ eIsRoot 6 t.1) = true :=
        List.all_eq_true.mpr fun t ht' ↦
          ((hg2_chk _ (List.get_mem f4Node3G2 ⟨k.1, k.2⟩)).1.2 t ht').1
      rw [shellBasis_repr_evalShellK_inr K (rootTermsSpec_valid hroots_k) hr]
    have hrep_case : ∀ (j : Fin 7) (a : (CartanMatrix.E 6).normTwoShell),
        a.1 = vecOfList 6 (f4Node3G2.get ⟨j.1, j.2⟩).1 →
        sb.repr (φ y.1).1 (.inr a) =
          sb.repr (∑ k : Fin 7, c k • evalShellK K (CartanMatrix.E 6)
            (rootTermsSpec (f4Node3G2.get ⟨k.1, k.2⟩).2)) (.inr a) := by
      intro j a ha
      have ha_sub : a = repRoot j := Subtype.ext ha
      rw [ha_sub, hcoeff_sum _ (hg2_chk _ (List.get_mem f4Node3G2 ⟨j.1, j.2⟩)).1.1]
      simp_rw [f4_node3_g2_rep_coeff j]
      simp [c]
    apply sb.repr.injective
    ext (q | a)
    · rw [hcart (by decide) q, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hmemk := (f4_mem_gradeSubmodule_iff K ht f4I3 2 (mkG2 k).1).mp (mkG2 k).2
      have hvalk : (φ (mkG2 k).1).1 =
          evalShellK K (CartanMatrix.E 6) (rootTermsSpec (f4Node3G2.get ⟨k.1, k.2⟩).2) :=
        congrArg Subtype.val (LieEquiv.apply_symm_apply φ _)
      rw [← hvalk, hmemk.1 (by decide) q, mul_zero]
    · by_cases hsum2 : f4Weight f4I3 ⬝ᵥ a.1 = 2
      · have h05 : a.1 0 + a.1 5 = 2 := by
          simpa [dotProduct, Fin.sum_univ_six, f4Weight] using hsum2
        rcases f4_node3_e6_roots_classify h05 with ha | ha | ha | ha | ha | ha | ha | ha
        · exact hrep_case 0 a ha
        · exact hrep_case 1 a ha
        · exact hrep_case 2 a ha
        · exact hrep_case 3 a ha
        · have ha_sub : a = ⟨vecOfList 6 [1, 1, 2, 2, 1, 1],
              ((eIsRoot_eq_true_iff 6 [1, 1, 2, 2, 1, 1]).mp (by decide)).2⟩ := Subtype.ext ha
          rw [ha_sub, hcoeff_sum [1, 1, 2, 2, 1, 1] (by decide)]
          have hrc : ∀ k : Fin 7,
              rootCoeffSpec (rootTermsSpec (f4Node3G2.get ⟨k.1, k.2⟩).2) [1, 1, 2, 2, 1, 1] =
                if k = 3 then -1 else 0 := by decide
          simp only [hrc, apply_ite Int.cast, Int.cast_neg, Int.cast_one, Int.cast_zero,
            mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hfix_y : e6ReindexK K (φ y.1).1 = (φ y.1).1 := (mem_f4Fix_iff K _).mp (φ y.1).2
          have hrep := shellBasis_repr_e6ReindexK_inr K (φ y.1).1
            ⟨vecOfList 6 [1, 1, 2, 2, 1, 1],
              ((eIsRoot_eq_true_iff 6 [1, 1, 2, 2, 1, 1]).mp (by decide)).2⟩
          rw [hfix_y] at hrep
          have hpair : _root_.Matrix.normTwoShellCongr e6_reindex_eq
              ⟨vecOfList 6 [1, 1, 2, 2, 1, 1],
                ((eIsRoot_eq_true_iff 6 [1, 1, 2, 2, 1, 1]).mp (by decide)).2⟩ =
              repRoot 3 := by
            apply Subtype.ext; ext i
            rw [_root_.Matrix.coe_normTwoShellCongr_apply]
            dsimp only [repRoot]
            fin_cases i <;> decide
          rw [hpair] at hrep
          have hsign : ((_root_.Matrix.inversionSign (CartanMatrix.E 6) σE6
              (repRoot 3).1 : ℤ) : K) = -1 := by
            have h1 := e6_inversionSign_eq [1, 1, 1, 2, 2, 1]
            have h2 : e6InvSign [1, 1, 1, 2, 2, 1] = -1 := by decide
            change ((_root_.Matrix.inversionSign (CartanMatrix.E 6) σE6
              (vecOfList 6 [1, 1, 1, 2, 2, 1]) : ℤ) : K) = -1
            rw [h1, h2, Int.cast_neg, Int.cast_one]
          rw [hrep, hsign, neg_one_mul]
        · exact hrep_case 4 a ha
        · exact hrep_case 5 a ha
        · exact hrep_case 6 a ha
      · rw [hroot a hsum2, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        have hmemk := (f4_mem_gradeSubmodule_iff K ht f4I3 2 (mkG2 k).1).mp (mkG2 k).2
        have hvalk : (φ (mkG2 k).1).1 =
            evalShellK K (CartanMatrix.E 6) (rootTermsSpec (f4Node3G2.get ⟨k.1, k.2⟩).2) :=
          congrArg Subtype.val (LieEquiv.apply_symm_apply φ _)
        rw [← hvalk, hmemk.2 a hsum2, mul_zero]
  have hinj_iter : ∀ (m : ℕ) (spec : List (List ℤ × ℤ))
      (hvr : spec.all (fun p ↦ eIsRoot 6 p.1) = true)
      (hvi : (f4Node3Imgs m spec).all (ShellSpec.Valid 6) = true)
      (hvt : checkValidRoots 6 f4Node3Targets = true)
      (htri : checkTriangular (f4Node3Imgs m spec) f4Node3Targets = true)
      (W : K ⊗[ℚ] DynkinType.F4.lieAlgebra ht)
      (hW : (φ W).1 = evalShellK K (CartanMatrix.E 6) (rootTermsSpec spec))
      (y : gradeSubmodule .F4 ht f4I3 2 K),
      (LieAlgebra.ad K (K ⊗[ℚ] DynkinType.F4.lieAlgebra ht) W ^ m) y.1 = 0 → y = 0 := by
    intro m spec hvr hvi hvt htri W hW y hy
    let f : gradeSubmodule .F4 ht f4I3 2 K →ₗ[K]
        (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) :=
      ((f4Fix K).toSubmodule.subtype.comp φ.toLinearMap).comp
        ((LieAlgebra.ad K (K ⊗[ℚ] DynkinType.F4.lieAlgebra ht) W ^ m).comp (Submodule.subtype _))
    obtain ⟨c, rfl⟩ := hspan_y y
    have hlen_t : f4Node3Targets.length = 7 := rfl
    have hlen_xs : xs.length = f4Node3Targets.length := by
      simp only [xs, List.length_map, List.length_finRange, hlen_t]
    have hf0 : f (∑ k : Fin f4Node3Targets.length,
        c ⟨k.1, by omega⟩ • xs.get ⟨k.1, by omega⟩) = 0 := by
      have hsum_eq : (∑ k : Fin f4Node3Targets.length,
            c ⟨k.1, by omega⟩ • xs.get ⟨k.1, by omega⟩) =
          ∑ k : Fin 7, c k • mkG2 k :=
        Finset.sum_equiv (finCongr hlen_t) (fun _ ↦ by simp) fun k _ ↦ by
          simp only [xs, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
          rfl
      rw [hsum_eq]
      change (φ ((LieAlgebra.ad K _ W ^ m) (∑ k : Fin 7, c k • mkG2 k).1)).1 = 0
      rw [hy, map_zero, ZeroMemClass.coe_zero]
    have h0 := injective_on_span_of_checkTriangular K f xs (f4Node3Imgs m spec) f4Node3Targets
      hlen_xs hvi hvt htri (fun k ↦ by
        have hk7 : k.1 < 7 := by omega
        have hkm : k.1 < (f4Node3Imgs m spec).length := by
          simp only [f4Node3Imgs, List.length_map]; exact hk7
        have hyk : (φ (mkG2 ⟨k.1, hk7⟩).1).1 =
            evalShellK K (CartanMatrix.E 6) (rootTermsSpec (f4Node3G2.get ⟨k.1, hk7⟩).2) :=
          congrArg Subtype.val (LieEquiv.apply_symm_apply φ _)
        have hroots_k :
            (f4Node3G2.get ⟨k.1, hk7⟩).2.all (fun t ↦ eIsRoot 6 t.1) = true :=
          List.all_eq_true.mpr fun t ht' ↦
            ((hg2_chk _ (List.get_mem f4Node3G2 ⟨k.1, hk7⟩)).1.2 t ht').1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm, Option.getD_some]
        simp only [xs, f4Node3Imgs, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
        change (φ ((LieAlgebra.ad K _ W ^ m) (mkG2 ⟨k.1, hk7⟩).1)).1 = _
        rw [f4_ad_pow_coe, hW, hyk, ← evalShellK_iterBracketSpec K m (rootTermsSpec_valid hvr)
          (rootTermsSpec_valid hroots_k)]
        congr 1) (fun k ↦ c ⟨k.1, by omega⟩) hf0
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hck : c k = 0 := h0 ⟨k.1, by omega⟩
      rw [hck, zero_smul]
  have hW1_c := f4_node3_W1_check
  simp only [Bool.and_eq_true] at hW1_c
  have hW1_r : f4Node3W1.all (fun p ↦ eIsRoot 6 p.1) = true :=
    List.all_eq_true.mpr fun p hp ↦ (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp hW1_c.1.1.1.1 p hp)).1
  let W₁ : gradeSubmodule .F4 ht f4I3 (-1) K :=
    ⟨φ.symm ⟨evalShellK K (CartanMatrix.E 6) (rootTermsSpec f4Node3W1),
        evalShellK_rootTermsSpec_mem_f4Fix K hW1_r hW1_c.1.1.1.2⟩,
      f4ShellEquiv_symm_rootTermsSpec_mem_grade K ht f4I3 (-1) hW1_c.1.1.1.1 hW1_c.1.1.1.2⟩
  have hY2_c := f4_node3_Y2_check
  simp only [Bool.and_eq_true] at hY2_c
  have hY2_r : f4Node3Y2.all (fun p ↦ eIsRoot 6 p.1) = true :=
    List.all_eq_true.mpr fun p hp ↦ (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp hY2_c.1.1.1.1 p hp)).1
  let Y₂ : gradeSubmodule .F4 ht f4I3 (-2) K :=
    ⟨φ.symm ⟨evalShellK K (CartanMatrix.E 6) (rootTermsSpec f4Node3Y2),
        evalShellK_rootTermsSpec_mem_f4Fix K hY2_r hY2_c.1.1.1.2⟩,
      f4ShellEquiv_symm_rootTermsSpec_mem_grade K ht f4I3 (-2) hY2_c.1.1.1.1 hY2_c.1.1.1.2⟩
  refine not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective K D h5
    (f4_hself ht f4I3) h2_nonempty W₁
    (fun y hy ↦ hinj_iter 4 f4Node3W1 hW1_r hW1_c.1.1.2 hW1_c.1.2 hW1_c.2 W₁.1
      (congrArg Subtype.val (LieEquiv.apply_symm_apply φ _)) y
      (by rw [f4_ad_pow_four_apply]; exact hy))
    Y₂ (fun y hy ↦ hinj_iter 2 f4Node3Y2 hY2_r hY2_c.1.1.2 hY2_c.1.2 hY2_c.2 Y₂.1
      (congrArg Subtype.val (LieEquiv.apply_symm_apply φ _)) y
      (by rw [f4_ad_pow_two_apply]; exact hy))

/-! ### Section 5: Main Type $F_4$ Classification Theorem -/

/-- **Type $F_4$ Popov classification**: over an algebraically closed field $K$ of characteristic
zero, a Chevalley group of type $F_4$ satisfies
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ DynkinType.F4.InPopovMaximalParabolicTable n (i.1 + 1)` on the maximal-parabolic flag
variety $F_4 / P_{\{i\}^c}$ (omitting Bourbaki simple root $i + 1$), which is equivalent to
$n \le 2$ since the Popov table is empty for type $F_4$. -/
theorem popov_typeF4_iff {ht : DynkinType.F4.Valid} (D : DynkinType.ChevalleyDatum .F4 ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin DynkinType.F4.rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔
      n ≤ 2 ∨ DynkinType.F4.InPopovMaximalParabolicTable n (i.1 + 1) := by
  simp only [not_inPopovMaximalParabolicTable_F4, or_false]
  constructor
  · intro hgen
    by_contra hgt
    have hn3 : 3 ≤ n := by omega
    have h3 : IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3 :=
      isGenericallyTransitiveOnFlag_mono_nat D hn3 hgen
    have hdim18 : ∀ (j : Fin DynkinType.F4.rank) (items : List (List ℤ × List (List ℤ × ℤ))),
        items.length = 18 → checkF4NegOrbitList j items = true →
        ¬ IsGenericallyTransitiveOnFlag D K ({j}ᶜ) 3 := fun j items hlen hchk h3j ↦ by
      have hdim := dim_bound_of_isGenericallyTransitiveOnFlag D K ({j}ᶜ) 3 h3j
      have hcard := f4_card_negRoots_ge_of_check K ht j items hchk
      rw [hlen] at hcard
      simp only [DynkinType.rank_F4, DynkinType.numRoots_F4] at hdim
      have hle : 3 * 18 ≤ 4 + 48 := (Nat.mul_le_mul_left 3 hcard).trans hdim
      omega
    fin_cases i
    · exact f4_node0_not_three D K h3
    · exact hdim18 f4I1 f4Node1Neg18 rfl f4_node1_check h3
    · exact hdim18 f4I2 f4Node2Neg18 rfl f4_node2_check h3
    · exact f4_node3_not_three D K h3
  · intro hn
    exact isGenericallyTransitiveOnFlag_le_two D K ({i}ᶜ) hn

end TypeF4

end TauCeti.PopovProof
