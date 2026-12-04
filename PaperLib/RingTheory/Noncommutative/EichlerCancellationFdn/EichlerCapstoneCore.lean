module

public import PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.SwanLocallyFree
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Eichler-Swan Cancellation Core Infrastructure for Orders

This module develops higher-rank Milnor patching infrastructure and Swan's reduced-norm
classification and cancellation theorems for locally free modules over orders, building on
`PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.SwanLocallyFree`.

## Main Results

1. **General Cancellation Reductions**:
   - `exists_compl_of_retract`, `stablyIso_of_prod_equiv_retract`,
     `stablyIso_of_prod_equiv_locallyFree`, `locallyFreeClassGroup_of_eq_of_prod_equiv`:
     cancellation of a locally free summand implies stable isomorphism and equality in `Cl(Λ)`.
   - `cancel_free_of_cancel_one`, `cancel_locallyFree_of_cancel_one`: rank-1 free
     cancellation implies cancellation of arbitrary locally free summands.
2. **Higher-Rank Milnor Patching Modules (`MilnorModuleRank`)**:
   - `milnorModuleRank_one_equiv`, `milnorModuleRank_equiv_of_doubleCoset`,
     `milnorModuleRank_blockDiag_equiv`, `milnorModuleRank_prod_free_equiv`,
     `milnorModuleRank_one_dim_equiv`: algebraic properties of rank-`r` glued modules
     over a Milnor square.
3. **Block-Matrix Reduced Norms & Strong Approximation Lifting**:
   - `matrixBlockRingEquiv`, `glMatrixEquiv`, `piMatrixRingEquiv`, `piUnitsEquiv`,
     `glSemisimpleEquiv`, `semisimpleRankDet`, `semisimpleQuotHom`: block-matrix and
     componentwise reduced-norm homomorphisms on `MatGL r (∏ i, M_{d_i}(R))`.
   - `semisimpleRankDet_blockDiagMatGL`, `semisimpleRankDet_map_quotient`,
     `exists_lift_glSemisimple_of_det_eq`: multiplicativity, quotient naturality, and lifting
     for `MatGL r (∏ i, M_{d_i}(R / I))`.
4. **Swan's Structure, Splitting, and Eichler-Swan Cancellation for Milnor Modules**:
   - `swan_milnorModuleRank_iso_of_reducedNorm`: rank-`r` Milnor modules over a
     semisimple matrix order are determined up to isomorphism by their reduced norm.
   - `swan_milnorModuleRank_split_free`: every rank-`r` (`r ≥ 1`) Milnor module splits
     as a rank-1 Milnor module plus a free module of rank `r - 1`.
   - `eichler_swan_cancel_milnorModuleRank`: cancellation for higher-rank Milnor modules
     when the stabilized reduced norm on the second corner is realized at rank `r`.

## References

- R. G. Swan, *Projective Modules Over Group Rings and Maximal Orders*, Ann. of Math. **76**
  (1962), 55–61, DOI `10.2307/1970264`.
- J. W. Milnor, *Introduction to Algebraic K-Theory*, Princeton University Press, 1971,
  DOI `10.1515/9781400881796`.
- I. Reiner, *Maximal Orders*, Oxford University Press, 2003,
  DOI `10.1093/oso/9780198526735.001.0001`.
-/

public section

namespace PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.EichlerCapstoneCore

open PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.SwanLocallyFree

universe u

/-! ### Section 1: General Cancellation Machinery and Stable Isomorphism Reductions -/

/-- If `ι : M →ₗ[Λ] N` has a left inverse `π : N →ₗ[Λ] M`, then `N` decomposes as the
direct sum `M × ker π`. -/
lemma exists_compl_of_retract {Λ M N : Type*} [Ring Λ]
    [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
    (ι : M →ₗ[Λ] N) (π : N →ₗ[Λ] M) (h : Function.LeftInverse π ι) :
    Nonempty ((M × LinearMap.ker π) ≃ₗ[Λ] N) :=
  ⟨{
  toFun := fun p => ι p.1 + p.2.1
  map_add' := fun p q => by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
    abel
  map_smul' := fun r p => by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, smul_add,
      RingHom.id_apply]
  invFun := fun n => (π n, ⟨n - ι (π n), by simp [LinearMap.mem_ker, h (π n)]⟩)
  left_inv := fun ⟨m, ⟨k, hk⟩⟩ => by
    rw [LinearMap.mem_ker] at hk
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [h m, hk]
    · simp [h m, hk]
  right_inv := fun n => by
    dsimp
    abel
}⟩

/-- If `P × T ≃ₗ[Λ] Q × T` and `T` is a retract of a finitely generated free `Λ`-module,
then `P` and `Q` are stably isomorphic. -/
lemma stablyIso_of_prod_equiv_retract {Λ P Q T : Type*} [Ring Λ]
    [AddCommGroup P] [Module Λ P] [AddCommGroup Q] [Module Λ Q]
    [AddCommGroup T] [Module Λ T]
    (e : (P × T) ≃ₗ[Λ] (Q × T))
    (k : ℕ) (ι : T →ₗ[Λ] (Fin k → Λ)) (π : (Fin k → Λ) →ₗ[Λ] T)
    (hπ : Function.LeftInverse π ι) :
    StablyIso Λ (M := P) (N := Q) := by
  obtain ⟨eT⟩ := exists_compl_of_retract ι π hπ
  refine ⟨k, ⟨?_⟩⟩
  let assocP : (P × (T × LinearMap.ker π)) ≃ₗ[Λ] ((P × T) × LinearMap.ker π) :=
    { toFun := fun x => ((x.1, x.2.1), x.2.2)
      invFun := fun x => (x.1.1, (x.1.2, x.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let assocQ : ((Q × T) × LinearMap.ker π) ≃ₗ[Λ] (Q × (T × LinearMap.ker π)) :=
    { toFun := fun x => (x.1.1, (x.1.2, x.2))
      invFun := fun x => ((x.1, x.2.1), x.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ((LinearEquiv.refl Λ P).prodCongr eT.symm).trans
    (assocP.trans
      ((e.prodCongr (LinearEquiv.refl Λ (LinearMap.ker π))).trans
        (assocQ.trans ((LinearEquiv.refl Λ Q).prodCongr eT))))

/-- If `P × T ≃ₗ[Λ] Q × T` where `T` is locally free of finite rank over `Λ`,
then `P` and `Q` are stably isomorphic. -/
theorem stablyIso_of_prod_equiv_locallyFree {R Λ P Q T : Type*}
    [CommRing R] [Ring Λ] [Algebra R Λ]
    [AddCommGroup P] [Module Λ P] [AddCommGroup Q] [Module Λ Q]
    [AddCommGroup T] [Module Λ T]
    {s : ℕ} (hT : IsLocallyFreeOfRank R Λ T s)
    (e : (P × T) ≃ₗ[Λ] (Q × T)) :
    StablyIso Λ (M := P) (N := Q) := by
  obtain ⟨k, ι, π, hπ⟩ := exists_retract_of_isLocallyFreeOfRank hT
  exact stablyIso_of_prod_equiv_retract e k ι π hπ

/-- If `P × T ≃ₗ[Λ] Q × T` for locally free `Λ`-modules `P, Q, T`, then `P` and `Q`
define the same class in the locally free class group `LocallyFreeClassGroup R Λ`. -/
theorem locallyFreeClassGroup_of_eq_of_prod_equiv {R : Type*} {Λ : Type*}
    [CommRing R] [Ring Λ] [Algebra R Λ]
    (P Q T : LocallyFreeMod R Λ)
    (e : (P.carrier × T.carrier) ≃ₗ[Λ] (Q.carrier × T.carrier)) :
    LocallyFreeClassGroup.of P = LocallyFreeClassGroup.of Q := by
  have h : LocallyFreeClassGroup.of (P.prod T) = LocallyFreeClassGroup.of (Q.prod T) := by
    rw [LocallyFreeClassGroup.of_eq_iff_exists_free]
    exact ⟨0, 0, ⟨e.prodCongr (LinearEquiv.refl Λ _)⟩⟩
  rw [LocallyFreeClassGroup.of_prod, LocallyFreeClassGroup.of_prod] at h
  exact add_right_cancel h

/-- Rank-1 free cancellation implies cancellation of `Fin k → Λ` for every `k : ℕ`
within any class of `Λ`-modules closed under taking direct sums with `Λ`. -/
lemma cancel_free_of_cancel_one {Λ : Type u} [Ring Λ]
    (Pred : ∀ (M : Type u), [AddCommGroup M] → [Module Λ M] → Prop)
    (hadd : ∀ (M : Type u) [AddCommGroup M] [Module Λ M],
      Pred M → Pred (M × Λ))
    (hcancel1 : ∀ (M N : Type u) [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N],
      Pred M → Pred N → Nonempty ((M × Λ) ≃ₗ[Λ] (N × Λ)) → Nonempty (M ≃ₗ[Λ] N))
    {P Q : Type u} [AddCommGroup P] [Module Λ P] [AddCommGroup Q] [Module Λ Q]
    (hP : Pred P) (hQ : Pred Q) (k : ℕ)
    (e : (P × (Fin k → Λ)) ≃ₗ[Λ] (Q × (Fin k → Λ))) :
    Nonempty (P ≃ₗ[Λ] Q) := by
  induction k generalizing P Q with
  | zero =>
    have e0 : ∀ (M : Type u) [AddCommGroup M] [Module Λ M],
        M ≃ₗ[Λ] (M × (Fin 0 → Λ)) := fun M _ _ =>
      { toFun := fun m => (m, 0)
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i)
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    exact ⟨(e0 P).trans (e.trans (e0 Q).symm)⟩
  | succ k ih =>
    have eSucc : ∀ (M : Type u) [AddCommGroup M] [Module Λ M],
        (M × (Fin (k + 1) → Λ)) ≃ₗ[Λ] ((M × Λ) × (Fin k → Λ)) := fun M _ _ =>
      { toFun := fun ⟨m, f⟩ => ((m, f 0), fun i => f i.succ)
        invFun := fun ⟨⟨m, r⟩, g⟩ => (m, Fin.cons r g)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun i => Fin.cases rfl (fun _ => rfl) i)
        right_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Prod.ext rfl rfl) (funext fun _ => rfl)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 : Nonempty ((P × Λ) ≃ₗ[Λ] (Q × Λ)) :=
      ih (hadd P hP) (hadd Q hQ) ((eSucc P).symm.trans (e.trans (eSucc Q)))
    exact hcancel1 P Q hP hQ h1

/-- Rank-1 free cancellation implies cancellation of any locally free summand `T`. -/
theorem cancel_locallyFree_of_cancel_one {R : Type*} {Λ : Type u}
    [CommRing R] [Ring Λ] [Algebra R Λ]
    (Pred : ∀ (M : Type u), [AddCommGroup M] → [Module Λ M] → Prop)
    (hadd : ∀ (M : Type u) [AddCommGroup M] [Module Λ M],
      Pred M → Pred (M × Λ))
    (hcancel1 : ∀ (M N : Type u) [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N],
      Pred M → Pred N → Nonempty ((M × Λ) ≃ₗ[Λ] (N × Λ)) → Nonempty (M ≃ₗ[Λ] N))
    {P Q : Type u} {T : Type*} [AddCommGroup P] [Module Λ P] [AddCommGroup Q] [Module Λ Q]
    [AddCommGroup T] [Module Λ T]
    (hP : Pred P) (hQ : Pred Q) {s : ℕ} (hT : IsLocallyFreeOfRank R Λ T s)
    (e : (P × T) ≃ₗ[Λ] (Q × T)) :
    Nonempty (P ≃ₗ[Λ] Q) := by
  obtain ⟨k, ⟨ek⟩⟩ := stablyIso_of_prod_equiv_locallyFree hT e
  exact cancel_free_of_cancel_one Pred hadd hcancel1 hP hQ k ek

/-! ### Section 2: Higher-Rank Milnor Patching Modules -/

/-- General linear group `(Matrix (Fin r) (Fin r) A)ˣ` over any (possibly noncommutative)
ring `A`. -/
abbrev MatGL (r : ℕ) (A : Type*) [Ring A] := (Matrix (Fin r) (Fin r) A)ˣ

/-- Functoriality of `MatGL r` along any ring homomorphism `f : A →+* B`. -/
@[expose] def mapMatGL {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (r : ℕ) :
    MatGL r A →* MatGL r B :=
  Units.map f.mapMatrix.toMonoidHom

/-- A rank-`r` Milnor patching module associated to a Milnor square `S` and an
invertible gluing matrix `u ∈ MatGL r Λbar`. Elements are pairs `(x₁, x₂)` with
`x₁ : Fin r → Λ₁`, `x₂ : Fin r → Λ₂` satisfying `j₁ ∘ x₁ = vecMul (j₂ ∘ x₂) u`. -/
structure MilnorModuleRank {Λ Λ₁ Λ₂ Λbar : Type*}
    [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) (r : ℕ) (u : MatGL r Λbar) where
  /-- First component in `Λ₁^r`. -/
  fst : Fin r → Λ₁
  /-- Second component in `Λ₂^r`. -/
  snd : Fin r → Λ₂
  /-- Compatibility along `u` in `Λbar^r`. -/
  compat : (fun i => S.j₁ (fst i)) = Matrix.vecMul (fun j => S.j₂ (snd j)) u.val

@[ext]
lemma MilnorModuleRank.ext {Λ Λ₁ Λ₂ Λbar : Type*}
    [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    {S : MilnorSquare Λ Λ₁ Λ₂ Λbar} {r : ℕ} {u : MatGL r Λbar}
    {x y : MilnorModuleRank S r u} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

instance {Λ Λ₁ Λ₂ Λbar : Type*}
    [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) (r : ℕ) (u : MatGL r Λbar) :
    AddCommGroup (MilnorModuleRank S r u) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd, by
    funext i
    have hx := congr_fun x.compat i
    have hy := congr_fun y.compat i
    simp only [Pi.add_apply, map_add, Matrix.vecMul, dotProduct, add_mul,
      Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy]⟩
  zero := ⟨0, 0, by
    funext i
    simp only [Pi.zero_apply, map_zero, Matrix.vecMul, dotProduct, zero_mul,
      Finset.sum_const_zero]⟩
  neg x := ⟨-x.fst, -x.snd, by
    funext i
    have hx := congr_fun x.compat i
    simp only [Pi.neg_apply, map_neg, Matrix.vecMul, dotProduct, neg_mul,
      Finset.sum_neg_distrib] at hx ⊢
    rw [hx]⟩
  nsmul k x := ⟨k • x.fst, k • x.snd, by
    funext i
    have hx := congr_fun x.compat i
    simp only [Pi.smul_apply, map_nsmul, Matrix.vecMul, dotProduct, smul_mul_assoc,
      ← Finset.smul_sum] at hx ⊢
    rw [hx]⟩
  zsmul k x := ⟨k • x.fst, k • x.snd, by
    funext i
    have hx := congr_fun x.compat i
    simp only [Pi.smul_apply, map_zsmul, Matrix.vecMul, dotProduct, smul_mul_assoc,
      ← Finset.smul_sum] at hx ⊢
    rw [hx]⟩
  add_assoc x y z := MilnorModuleRank.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := MilnorModuleRank.ext (zero_add _) (zero_add _)
  add_zero x := MilnorModuleRank.ext (add_zero _) (add_zero _)
  neg_add_cancel x := MilnorModuleRank.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := MilnorModuleRank.ext (add_comm _ _) (add_comm _ _)
  nsmul_zero x := MilnorModuleRank.ext (AddMonoid.nsmul_zero x.fst)
    (AddMonoid.nsmul_zero x.snd)
  nsmul_succ k x := MilnorModuleRank.ext (AddMonoid.nsmul_succ k x.fst)
    (AddMonoid.nsmul_succ k x.snd)
  zsmul_zero' x := MilnorModuleRank.ext (SubNegMonoid.zsmul_zero' x.fst)
    (SubNegMonoid.zsmul_zero' x.snd)
  zsmul_succ' k x := MilnorModuleRank.ext (SubNegMonoid.zsmul_succ' k x.fst)
    (SubNegMonoid.zsmul_succ' k x.snd)
  zsmul_neg' k x := MilnorModuleRank.ext (SubNegMonoid.zsmul_neg' k x.fst)
    (SubNegMonoid.zsmul_neg' k x.snd)

instance {Λ Λ₁ Λ₂ Λbar : Type*}
    [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) (r : ℕ) (u : MatGL r Λbar) :
    Module Λ (MilnorModuleRank S r u) where
  smul a x := ⟨fun i => S.i₁ a * x.fst i, fun i => S.i₂ a * x.snd i, by
    funext i
    have hx := congr_fun x.compat i
    simp only [map_mul, Matrix.vecMul, dotProduct] at hx ⊢
    have hcomm : S.j₁ (S.i₁ a) = S.j₂ (S.i₂ a) := RingHom.congr_fun S.comm a
    rw [hcomm, hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]⟩
  one_smul x := MilnorModuleRank.ext
    (funext fun i => by change S.i₁ 1 * x.fst i = x.fst i; rw [map_one, one_mul])
    (funext fun i => by change S.i₂ 1 * x.snd i = x.snd i; rw [map_one, one_mul])
  mul_smul a b x := MilnorModuleRank.ext
    (funext fun i => by
      change S.i₁ (a * b) * x.fst i = S.i₁ a * (S.i₁ b * x.fst i)
      rw [map_mul, mul_assoc])
    (funext fun i => by
      change S.i₂ (a * b) * x.snd i = S.i₂ a * (S.i₂ b * x.snd i)
      rw [map_mul, mul_assoc])
  smul_zero a := MilnorModuleRank.ext
    (funext fun i => by change S.i₁ a * 0 = 0; rw [mul_zero])
    (funext fun i => by change S.i₂ a * 0 = 0; rw [mul_zero])
  smul_add a x y := MilnorModuleRank.ext
    (funext fun i => by
      change S.i₁ a * (x.fst i + y.fst i) = S.i₁ a * x.fst i + S.i₁ a * y.fst i
      rw [mul_add])
    (funext fun i => by
      change S.i₂ a * (x.snd i + y.snd i) = S.i₂ a * x.snd i + S.i₂ a * y.snd i
      rw [mul_add])
  add_smul a b x := MilnorModuleRank.ext
    (funext fun i => by
      change S.i₁ (a + b) * x.fst i = S.i₁ a * x.fst i + S.i₁ b * x.fst i
      rw [map_add, add_mul])
    (funext fun i => by
      change S.i₂ (a + b) * x.snd i = S.i₂ a * x.snd i + S.i₂ b * x.snd i
      rw [map_add, add_mul])
  zero_smul x := MilnorModuleRank.ext
    (funext fun i => by change S.i₁ 0 * x.fst i = 0; rw [map_zero, zero_mul])
    (funext fun i => by change S.i₂ 0 * x.snd i = 0; rw [map_zero, zero_mul])

/-- The `1 × 1` invertible matrix over `A` associated to a unit `u : Aˣ`. -/
@[expose] def unitToMatGLOne {A : Type*} [Ring A] (u : Aˣ) : MatGL 1 A where
  val := Matrix.of fun _ _ => u.val
  inv := Matrix.of fun _ _ => u.inv
  val_inv := by
    ext i j
    fin_cases i; fin_cases j
    change ∑ k : Fin 1, u.val * u.inv = 1
    simp
  inv_val := by
    ext i j
    fin_cases i; fin_cases j
    change ∑ k : Fin 1, u.inv * u.val = 1
    simp

/-- Block-diagonal embedding of `MatGL r A × MatGL s A` into `MatGL (r + s) A`. -/
@[expose] def blockDiagMatGL {A : Type*} [Ring A] {r s : ℕ}
    (u : MatGL r A) (v : MatGL s A) : MatGL (r + s) A where
  val := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks u.val 0 0 v.val)
  inv := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks u.inv 0 0 v.inv)
  val_inv := by
    have hmul : ∀ X Y : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) A,
        Matrix.reindex finSumFinEquiv finSumFinEquiv X *
          Matrix.reindex finSumFinEquiv finSumFinEquiv Y =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (X * Y) := fun X Y => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp finSumFinEquiv.symm
        (fun k => X (finSumFinEquiv.symm i) k * Y k (finSumFinEquiv.symm j))
    rw [hmul, Matrix.fromBlocks_multiply]
    simp only [u.val_inv, v.val_inv]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  inv_val := by
    have hmul : ∀ X Y : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) A,
        Matrix.reindex finSumFinEquiv finSumFinEquiv X *
          Matrix.reindex finSumFinEquiv finSumFinEquiv Y =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (X * Y) := fun X Y => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp finSumFinEquiv.symm
        (fun k => X (finSumFinEquiv.symm i) k * Y k (finSumFinEquiv.symm j))
    rw [hmul, Matrix.fromBlocks_multiply]
    simp only [u.inv_val, v.inv_val]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

/-- For the identity gluing matrix, `MilnorModuleRank S r 1` is isomorphic to `Fin r → Λ`. -/
lemma milnorModuleRank_one_equiv {Λ Λ₁ Λ₂ Λbar : Type*}
    [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) (r : ℕ) :
    Nonempty (MilnorModuleRank S r 1 ≃ₗ[Λ] (Fin r → Λ)) := by
  obtain ⟨e⟩ := milnorModule_one_equiv S
  let e₁ : MilnorModuleRank S r 1 ≃ₗ[Λ] (Fin r → MilnorModule S 1) :=
    { toFun := fun x i => ⟨x.fst i, x.snd i, by
        simpa [Matrix.vecMul_one] using congr_fun x.compat i⟩
      invFun := fun f => ⟨fun i => (f i).fst, fun i => (f i).snd, by
        funext i
        simpa [Matrix.vecMul_one] using (f i).3⟩
      map_add' := fun x y => by
        funext i
        exact MilnorModule.ext rfl rfl
      map_smul' := fun a x => by
        funext i
        exact MilnorModule.ext rfl rfl
      left_inv := fun x => MilnorModuleRank.ext rfl rfl
      right_inv := fun f => by
        funext i
        exact MilnorModule.ext rfl rfl }
  exact ⟨e₁.trans (LinearEquiv.piCongrRight fun _ => e)⟩

/-- Gluing matrices in the same `(MatGL r Λ₂, MatGL r Λ₁)`-double coset yield isomorphic
rank-`r` Milnor modules. -/
lemma milnorModuleRank_equiv_of_doubleCoset {Λ Λ₁ Λ₂ Λbar : Type*}
    [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) {r : ℕ} {u v : MatGL r Λbar}
    (g₁ : MatGL r Λ₁) (g₂ : MatGL r Λ₂)
    (h : u = mapMatGL S.j₂ r g₂ * v * mapMatGL S.j₁ r g₁) :
    Nonempty (MilnorModuleRank S r u ≃ₗ[Λ] MilnorModuleRank S r v) := by
  have hmap₁ : ∀ (w : Fin r → Λ₁) (M : Matrix (Fin r) (Fin r) Λ₁),
      (fun i => S.j₁ (Matrix.vecMul w M i)) =
        Matrix.vecMul (fun j => S.j₁ (w j)) (S.j₁.mapMatrix M) := fun w M => by
    funext i
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
  have hmap₂ : ∀ (w : Fin r → Λ₂) (M : Matrix (Fin r) (Fin r) Λ₂),
      (fun i => S.j₂ (Matrix.vecMul w M i)) =
        Matrix.vecMul (fun j => S.j₂ (w j)) (S.j₂.mapMatrix M) := fun w M => by
    funext i
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
  have hu₁ : u.val * (mapMatGL S.j₁ r g₁).inv = (mapMatGL S.j₂ r g₂).val * v.val := by
    rw [h, Units.val_mul, Units.val_mul, mul_assoc, Units.val_inv, mul_one]
  have hu₂ : (mapMatGL S.j₂ r g₂).inv * u.val = v.val * (mapMatGL S.j₁ r g₁).val := by
    rw [h, Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, Units.inv_val, one_mul]
  refine ⟨{
    toFun := fun x => ⟨Matrix.vecMul x.fst g₁.inv, Matrix.vecMul x.snd g₂.val, by
      rw [hmap₁, hmap₂, x.compat, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      exact congrArg (Matrix.vecMul _) hu₁⟩
    invFun := fun y => ⟨Matrix.vecMul y.fst g₁.val, Matrix.vecMul y.snd g₂.inv, by
      rw [hmap₁, hmap₂, y.compat, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      exact congrArg (Matrix.vecMul _) hu₂.symm⟩
    left_inv := fun x => MilnorModuleRank.ext
      (by dsimp only; rw [Matrix.vecMul_vecMul, g₁.inv_val, Matrix.vecMul_one])
      (by dsimp only; rw [Matrix.vecMul_vecMul, g₂.val_inv, Matrix.vecMul_one])
    right_inv := fun y => MilnorModuleRank.ext
      (by dsimp only; rw [Matrix.vecMul_vecMul, g₁.val_inv, Matrix.vecMul_one])
      (by dsimp only; rw [Matrix.vecMul_vecMul, g₂.inv_val, Matrix.vecMul_one])
    map_add' := fun x y => MilnorModuleRank.ext
      (Matrix.add_vecMul g₁.inv x.fst y.fst)
      (Matrix.add_vecMul g₂.val x.snd y.snd)
    map_smul' := fun a x => MilnorModuleRank.ext
      (funext fun i => by
        change ∑ j, S.i₁ a * x.fst j * g₁.inv j i = S.i₁ a * ∑ j, x.fst j * g₁.inv j i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _)
      (funext fun i => by
        change ∑ j, S.i₂ a * x.snd j * g₂.val j i = S.i₂ a * ∑ j, x.snd j * g₂.val j i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _)
  }⟩

/-- The direct sum of `MilnorModuleRank S r u` and `MilnorModuleRank S s v` is isomorphic
to `MilnorModuleRank S (r + s) (blockDiagMatGL u v)`. -/
lemma milnorModuleRank_blockDiag_equiv {Λ Λ₁ Λ₂ Λbar : Type*}
    [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) {r s : ℕ}
    (u : MatGL r Λbar) (v : MatGL s Λbar) :
    Nonempty ((MilnorModuleRank S r u × MilnorModuleRank S s v) ≃ₗ[Λ]
      MilnorModuleRank S (r + s) (blockDiagMatGL u v)) := by
  refine ⟨{
    toFun := fun p => ⟨
      fun i => Sum.elim p.1.fst p.2.fst (finSumFinEquiv.symm i),
      fun i => Sum.elim p.1.snd p.2.snd (finSumFinEquiv.symm i),
      by
        funext i
        simp only [Matrix.vecMul, dotProduct, blockDiagMatGL, Matrix.reindex_apply,
          Matrix.submatrix_apply]
        rw [Equiv.sum_comp finSumFinEquiv.symm
          (fun k => S.j₂ (Sum.elim p.1.snd p.2.snd k) *
            Matrix.fromBlocks u.val 0 0 v.val k (finSumFinEquiv.symm i)),
          Fintype.sum_sum_type]
        cases finSumFinEquiv.symm i with
        | inl a =>
          simp only [Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
            add_zero]
          exact congr_fun p.1.compat a
        | inr b =>
          simp only [Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
            zero_add]
          exact congr_fun p.2.compat b⟩
    invFun := fun z => (
      ⟨fun a => z.fst (finSumFinEquiv (Sum.inl a)),
       fun a => z.snd (finSumFinEquiv (Sum.inl a)),
       by
         funext a
         have hz := congr_fun z.compat (finSumFinEquiv (Sum.inl a))
         simp only [Matrix.vecMul, dotProduct, blockDiagMatGL, Matrix.reindex_apply,
           Matrix.submatrix_apply, Equiv.symm_apply_apply] at hz ⊢
         rw [hz, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
         simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
           Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
           add_zero]⟩,
      ⟨fun b => z.fst (finSumFinEquiv (Sum.inr b)),
       fun b => z.snd (finSumFinEquiv (Sum.inr b)),
       by
         funext b
         have hz := congr_fun z.compat (finSumFinEquiv (Sum.inr b))
         simp only [Matrix.vecMul, dotProduct, blockDiagMatGL, Matrix.reindex_apply,
           Matrix.submatrix_apply, Equiv.symm_apply_apply] at hz ⊢
         rw [hz, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
         simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
           Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
           zero_add]⟩)
    map_add' := fun p q => by
      refine MilnorModuleRank.ext (funext fun i => ?_) (funext fun i => ?_)
      · change Sum.elim (p.1.fst + q.1.fst) (p.2.fst + q.2.fst) (finSumFinEquiv.symm i) =
          Sum.elim p.1.fst p.2.fst (finSumFinEquiv.symm i) +
          Sum.elim q.1.fst q.2.fst (finSumFinEquiv.symm i)
        cases finSumFinEquiv.symm i <;> rfl
      · change Sum.elim (p.1.snd + q.1.snd) (p.2.snd + q.2.snd) (finSumFinEquiv.symm i) =
          Sum.elim p.1.snd p.2.snd (finSumFinEquiv.symm i) +
          Sum.elim q.1.snd q.2.snd (finSumFinEquiv.symm i)
        cases finSumFinEquiv.symm i <;> rfl
    map_smul' := fun a p => by
      refine MilnorModuleRank.ext (funext fun i => ?_) (funext fun i => ?_)
      · change Sum.elim (fun k => S.i₁ a * p.1.fst k) (fun k => S.i₁ a * p.2.fst k)
            (finSumFinEquiv.symm i) =
          S.i₁ a * Sum.elim p.1.fst p.2.fst (finSumFinEquiv.symm i)
        cases finSumFinEquiv.symm i <;> rfl
      · change Sum.elim (fun k => S.i₂ a * p.1.snd k) (fun k => S.i₂ a * p.2.snd k)
            (finSumFinEquiv.symm i) =
          S.i₂ a * Sum.elim p.1.snd p.2.snd (finSumFinEquiv.symm i)
        cases finSumFinEquiv.symm i <;> rfl
    left_inv := fun p => by
      refine Prod.ext (MilnorModuleRank.ext ?_ ?_) (MilnorModuleRank.ext ?_ ?_) <;>
      · funext a
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    right_inv := fun z => by
      refine MilnorModuleRank.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      · dsimp only
        cases h : finSumFinEquiv.symm i with
        | inl a => simp only [Sum.elim_inl]; rw [← h, Equiv.apply_symm_apply]
        | inr b => simp only [Sum.elim_inr]; rw [← h, Equiv.apply_symm_apply]
  }⟩

/-- Adding a free summand `Fin s → Λ` to `MilnorModuleRank S r u` corresponds to
stabilizing `u` by the identity matrix `1` in `MatGL s Λbar`. -/
lemma milnorModuleRank_prod_free_equiv {Λ Λ₁ Λ₂ Λbar : Type*}
    [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) {r s : ℕ} (u : MatGL r Λbar) :
    Nonempty ((MilnorModuleRank S r u × (Fin s → Λ)) ≃ₗ[Λ]
      MilnorModuleRank S (r + s) (blockDiagMatGL u 1)) := by
  obtain ⟨e₁⟩ := milnorModuleRank_one_equiv S s
  obtain ⟨e₂⟩ := milnorModuleRank_blockDiag_equiv S u (1 : MatGL s Λbar)
  exact ⟨(LinearEquiv.prodCongr (LinearEquiv.refl Λ _) e₁.symm).trans e₂⟩

/-- Rank-1 `MilnorModuleRank` agrees with `SwanLocallyFree.MilnorModule`. -/
lemma milnorModuleRank_one_dim_equiv {Λ Λ₁ Λ₂ Λbar : Type*}
    [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) (u : Λbarˣ) :
    Nonempty (MilnorModuleRank S 1 (unitToMatGLOne u) ≃ₗ[Λ] MilnorModule S u) := by
  refine ⟨{
    toFun := fun x => ⟨x.fst 0, x.snd 0, by
      have hx := congr_fun x.compat 0
      simpa [Matrix.vecMul, dotProduct, unitToMatGLOne] using hx⟩
    invFun := fun y => ⟨fun _ => y.fst, fun _ => y.snd, by
      funext i
      fin_cases i
      simpa [Matrix.vecMul, dotProduct, unitToMatGLOne] using y.compat⟩
    map_add' := fun _ _ => MilnorModule.ext rfl rfl
    map_smul' := fun _ _ => MilnorModule.ext rfl rfl
    left_inv := fun x => MilnorModuleRank.ext
      (funext fun i => by fin_cases i; rfl)
      (funext fun i => by fin_cases i; rfl)
    right_inv := fun _ => MilnorModule.ext rfl rfl
  }⟩

/-! ### Section 3: Block-Matrix Equivalence & Reduced Norms for Semisimple Matrix Orders -/

/-- Flattening `r × r` matrices over `Matrix (Fin n) (Fin n) R` into `(r * n) × (r * n)`
matrices over `R`, as a ring isomorphism. -/
@[expose] def matrixBlockRingEquiv (R : Type*) [CommRing R] (r n : ℕ) :
    Matrix (Fin r) (Fin r) (Matrix (Fin n) (Fin n) R) ≃+*
      Matrix (Fin (r * n)) (Fin (r * n)) R where
  toFun M := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.of fun p q => M p.1 q.1 p.2 q.2)
  invFun N i j := Matrix.of fun a b => N (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))
  left_inv M := by
    ext i j a b
    simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
  right_inv N := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Prod.mk.eta, Equiv.apply_symm_apply]
  map_mul' M N := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.mul_apply]
  map_add' M N := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.of_apply]

/-- Group isomorphism `MatGL r (M_n(R)) ≃* GL (Fin (r * n)) R`. -/
@[expose] def glMatrixEquiv (R : Type*) [CommRing R] (r n : ℕ) :
    MatGL r (Matrix (Fin n) (Fin n) R) ≃* GL (Fin (r * n)) R :=
  Units.mapEquiv (matrixBlockRingEquiv R r n).toMulEquiv

/-- Ring isomorphism between `M_r(∏ i, M_{d_i}(R))` and `∏ i, M_r(M_{d_i}(R))`. -/
@[expose] def piMatrixRingEquiv (R : Type*) [CommRing R] {ι : Type*} (d : ι → ℕ) (r : ℕ) :
    Matrix (Fin r) (Fin r) (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) ≃+*
      (∀ i, Matrix (Fin r) (Fin r) (Matrix (Fin (d i)) (Fin (d i)) R)) where
  toFun M i a b := M a b i
  invFun N a b i := N i a b
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' M N := by
    funext i
    ext a b c e
    change ((M * N) a b i) c e =
      ((Matrix.of fun a b => M a b i) * (Matrix.of fun a b => N a b i)) a b c e
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.mul_apply]
  map_add' _ _ := rfl

/-- Canonical isomorphism `(∀ i, M i)ˣ ≃* (∀ i, (M i)ˣ)`. -/
@[expose] def piUnitsEquiv {ι : Type*} (M : ι → Type*) [∀ i, Monoid (M i)] :
    (∀ i, M i)ˣ ≃* (∀ i, (M i)ˣ) where
  toFun u i := ⟨u.val i, u.inv i, congr_fun u.val_inv i, congr_fun u.inv_val i⟩
  invFun f := ⟨fun i => (f i).val, fun i => (f i).inv,
    funext fun i => (f i).val_inv, funext fun i => (f i).inv_val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Group isomorphism `MatGL r (∏ i, M_{d_i}(R)) ≃* ∏ i, GL (Fin (r * d i)) R`. -/
@[expose] def glSemisimpleEquiv (R : Type*) [CommRing R] {ι : Type*} (d : ι → ℕ) (r : ℕ) :
    MatGL r (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) ≃*
      (∀ i, GL (Fin (r * d i)) R) :=
  ((Units.mapEquiv (piMatrixRingEquiv R d r).toMulEquiv).trans
    (piUnitsEquiv fun i => Matrix (Fin r) (Fin r) (Matrix (Fin (d i)) (Fin (d i)) R))).trans
    (MulEquiv.piCongrRight fun i => glMatrixEquiv R r (d i))

/-- The reduced norm (componentwise determinant) on `MatGL r (∏ i, M_{d_i}(R))`. -/
@[expose] def semisimpleRankDet (R : Type*) [CommRing R] {ι : Type*} (d : ι → ℕ) (r : ℕ) :
    MatGL r (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) →* (ι → Rˣ) where
  toFun g i := Matrix.GeneralLinearGroup.det (glSemisimpleEquiv R d r g i)
  map_one' := by
    funext i
    simp only [map_one, Pi.one_apply]
  map_mul' g h := by
    funext i
    simp only [map_mul, Pi.mul_apply]

/-- The reduced norm is multiplicative on block-diagonal matrices. -/
lemma semisimpleRankDet_blockDiagMatGL {R : Type*} [CommRing R] {ι : Type*} (d : ι → ℕ)
    {r s : ℕ}
    (u : MatGL r (∀ i, Matrix (Fin (d i)) (Fin (d i)) R))
    (v : MatGL s (∀ i, Matrix (Fin (d i)) (Fin (d i)) R)) :
    semisimpleRankDet R d (r + s) (blockDiagMatGL u v) =
      semisimpleRankDet R d r u * semisimpleRankDet R d s v := by
  funext i
  apply Units.ext
  change Matrix.det (glSemisimpleEquiv R d (r + s) (blockDiagMatGL u v) i).val =
    Matrix.det (glSemisimpleEquiv R d r u i).val * Matrix.det (glSemisimpleEquiv R d s v i).val
  have hval : ∀ {k : ℕ} (g : MatGL k (∀ i, Matrix (Fin (d i)) (Fin (d i)) R))
      (x y : Fin (k * d i)),
      (glSemisimpleEquiv R d k g i).val x y =
        g.val (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 i
          (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2 :=
    fun _ _ _ => rfl
  let e : Fin (r * d i) ⊕ Fin (s * d i) ≃ Fin ((r + s) * d i) :=
    ((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
      (Equiv.sumProdDistrib (Fin r) (Fin s) (Fin (d i))).symm).trans
      ((Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin (d i)))).trans finProdFinEquiv)
  rw [← Matrix.det_reindex_self e.symm (glSemisimpleEquiv R d (r + s) (blockDiagMatGL u v) i).val]
  have hmat : Matrix.reindex e.symm e.symm
      (glSemisimpleEquiv R d (r + s) (blockDiagMatGL u v) i).val =
      Matrix.fromBlocks (glSemisimpleEquiv R d r u i).val 0 0
        (glSemisimpleEquiv R d s v i).val := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hval]
    cases a <;> cases b <;>
      simp [e, Equiv.sumProdDistrib, blockDiagMatGL, hval]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁]

/-- Componentwise quotient ring homomorphism on `∏ i, M_{d_i}(R)`. -/
@[expose] def semisimpleQuotHom (R : Type*) [CommRing R] {ι : Type*} (d : ι → ℕ) (I : Ideal R) :
    (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) →+*
      (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ I)) :=
  RingHom.pi fun i => (Ideal.Quotient.mk I).mapMatrix.comp (Pi.evalRingHom _ i)

/-- Naturality of `semisimpleRankDet` with respect to quotient maps `R →+* R ⧸ I`. -/
lemma semisimpleRankDet_map_quotient {R : Type*} [CommRing R] {ι : Type*} (d : ι → ℕ)
    (I : Ideal R) (r : ℕ)
    (g : MatGL r (∀ i, Matrix (Fin (d i)) (Fin (d i)) R)) :
    semisimpleRankDet (R ⧸ I) d r (mapMatGL (semisimpleQuotHom R d I) r g) =
      semisimpleUnitsMap ι I (semisimpleRankDet R d r g) := by
  funext i
  apply Units.ext
  change (glSemisimpleEquiv (R ⧸ I) d r (mapMatGL (semisimpleQuotHom R d I) r g) i).val.det =
    Ideal.Quotient.mk I (glSemisimpleEquiv R d r g i).val.det
  rw [RingHom.map_det]
  congr 1

/-- Strong approximation lifting for `MatGL r (∏ i, M_{d_i}(R ⧸ I))` with prescribed
reduced norm in `∏ i, Rˣ`. -/
lemma exists_lift_glSemisimple_of_det_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {ι : Type*} (d : ι → ℕ) [∀ i, NeZero (d i)] (r : ℕ) [NeZero r]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ) (he : ∀ p ∈ S, 0 < e p)
    (g : MatGL r (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p)))
    (c : ι → Rˣ)
    (hdet : semisimpleRankDet (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p) d r g =
      semisimpleUnitsMap ι (∏ p ∈ S, p.asIdeal ^ e p) c) :
    ∃ γ : MatGL r (∀ i, Matrix (Fin (d i)) (Fin (d i)) R),
      mapMatGL (semisimpleQuotHom R d (∏ p ∈ S, p.asIdeal ^ e p)) r γ = g := by
  have hlift : ∀ i : ι, ∃ γi : GL (Fin (r * d i)) R,
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p)) γi =
        glSemisimpleEquiv (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p) d r g i := fun i =>
    exists_lift_GL_quotient_of_det_eq (r * d i) S e he
      (glSemisimpleEquiv (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p) d r g i) (c i)
      (congr_fun hdet i)
  choose γ_comp hγ_comp using hlift
  refine ⟨(glSemisimpleEquiv R d r).symm γ_comp, ?_⟩
  apply Units.ext
  ext a b i c' e'
  have h := congr_arg
    (fun M : GL (Fin (r * d i)) (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p) =>
      M.val (finProdFinEquiv (a, c')) (finProdFinEquiv (b, e')))
    (hγ_comp i)
  change (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p))
      ((γ_comp i).val (finProdFinEquiv (a, c')) (finProdFinEquiv (b, e'))) =
      g.val (finProdFinEquiv.symm (finProdFinEquiv (a, c'))).1
        (finProdFinEquiv.symm (finProdFinEquiv (b, e'))).1 i
        (finProdFinEquiv.symm (finProdFinEquiv (a, c'))).2
        (finProdFinEquiv.symm (finProdFinEquiv (b, e'))).2 at h
  simp only [Equiv.symm_apply_apply] at h
  exact h

/-! ### Section 4: Eichler-Swan Structure and Cancellation for Milnor Modules -/

/-- **Swan's Reduced-Norm Classification for Higher-Rank Milnor Modules**:
Over a Milnor square with `Λ₁ = ∏ i, M_{d_i}(R)` and `Λbar = ∏ i, M_{d_i}(R / I)`
(`I = ∏_{p ∈ S} p^{e(p)}`), two rank-`r` (`r ≥ 1`) Milnor modules whose gluing matrices
agree in reduced norm modulo `im(∏ i, Rˣ)` and `nr(MatGL r Λ₂)` are isomorphic. -/
theorem swan_milnorModuleRank_iso_of_reducedNorm {R Λ Λ₂ : Type*}
    [CommRing R] [IsDedekindDomain R] [Ring Λ] [Ring Λ₂]
    {ι : Type*} (d : ι → ℕ) [∀ i, NeZero (d i)] (r : ℕ) [NeZero r]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ) (he : ∀ p ∈ S, 0 < e p)
    (MS : MilnorSquare Λ
      (∀ i, Matrix (Fin (d i)) (Fin (d i)) R)
      Λ₂
      (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p)))
    (hj₁ : MS.j₁ = semisimpleQuotHom R d (∏ p ∈ S, p.asIdeal ^ e p))
    {u v : MatGL r (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p))}
    (g₂ : MatGL r Λ₂) (c : ι → Rˣ)
    (hdet : semisimpleRankDet (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p) d r u =
      semisimpleRankDet (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p) d r (mapMatGL MS.j₂ r g₂) *
      semisimpleRankDet (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p) d r v *
      semisimpleUnitsMap ι (∏ p ∈ S, p.asIdeal ^ e p) c) :
    Nonempty (MilnorModuleRank MS r u ≃ₗ[Λ] MilnorModuleRank MS r v) := by
  set w := v⁻¹ * (mapMatGL MS.j₂ r g₂)⁻¹ * u
  have hw : semisimpleRankDet (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p) d r w =
      semisimpleUnitsMap ι (∏ p ∈ S, p.asIdeal ^ e p) c := by
    simp only [w, map_mul, map_inv, hdet, mul_assoc, inv_mul_cancel_left]
  obtain ⟨γ, hγ⟩ := exists_lift_glSemisimple_of_det_eq d r S e he w c hw
  refine milnorModuleRank_equiv_of_doubleCoset MS γ g₂ ?_
  simp only [hj₁, hγ, w, mul_assoc, mul_inv_cancel_left]

/-- **Swan's Splitting Theorem (1962)**:
Every rank-`r` (`r ≥ 1`) Milnor module over a semisimple matrix order Milnor square splits
as the direct sum of a rank-1 Milnor module and a free module of rank `r - 1`. -/
theorem swan_milnorModuleRank_split_free {R Λ Λ₂ : Type*}
    [CommRing R] [IsDedekindDomain R] [Ring Λ] [Ring Λ₂]
    {ι : Type*} (d : ι → ℕ) [∀ i, NeZero (d i)] (r : ℕ) [NeZero r]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ) (he : ∀ p ∈ S, 0 < e p)
    (MS : MilnorSquare Λ
      (∀ i, Matrix (Fin (d i)) (Fin (d i)) R)
      Λ₂
      (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p)))
    (hj₁ : MS.j₁ = semisimpleQuotHom R d (∏ p ∈ S, p.asIdeal ^ e p))
    (u : MatGL r (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p))) :
    ∃ w : (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p))ˣ,
      Nonempty (MilnorModuleRank MS r u ≃ₗ[Λ] (MilnorModule MS w × (Fin (r - 1) → Λ))) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 1 + k := ⟨r - 1, by have := NeZero.pos r; omega⟩
  rw [show 1 + k - 1 = k by omega]
  let I : Ideal R := ∏ p ∈ S, p.asIdeal ^ e p
  let δ : ι → (R ⧸ I)ˣ := semisimpleRankDet (R ⧸ I) d (1 + k) u
  let w : (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ I))ˣ :=
    ⟨fun i => Matrix.diagonal (fun j => if j = 0 then (δ i).val else 1),
     fun i => Matrix.diagonal (fun j => if j = 0 then (δ i).inv else 1),
     by
       funext i
       simp only [Pi.mul_apply, Pi.one_apply]
       rw [Matrix.diagonal_mul_diagonal]
       convert Matrix.diagonal_one
       split_ifs <;> simp,
     by
       funext i
       simp only [Pi.mul_apply, Pi.one_apply]
       rw [Matrix.diagonal_mul_diagonal]
       convert Matrix.diagonal_one
       split_ifs <;> simp⟩
  have hdet_w : semisimpleRankDet (R ⧸ I) d 1 (unitToMatGLOne w) = δ := by
    funext i
    apply Units.ext
    change Matrix.det (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.of fun (p q : Fin 1 × Fin (d i)) =>
        (unitToMatGLOne w).val p.1 q.1 i p.2 q.2)) = (δ i).val
    rw [Matrix.det_reindex_self]
    have hmat :
        (Matrix.of fun (p q : Fin 1 × Fin (d i)) =>
          (unitToMatGLOne w).val p.1 q.1 i p.2 q.2) =
        Matrix.reindex (Equiv.uniqueProd (Fin (d i)) (Fin 1)).symm
          (Equiv.uniqueProd (Fin (d i)) (Fin 1)).symm (w.val i) := by
      ext p q
      simp [unitToMatGLOne, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hmat, Matrix.det_reindex_self]
    change Matrix.det (Matrix.diagonal (fun j : Fin (d i) =>
      if j = 0 then (δ i).val else 1)) = (δ i).val
    rw [Matrix.det_diagonal, Finset.prod_ite_eq']
    simp
  have h1 : semisimpleUnitsMap ι I 1 = 1 := map_one _
  have hdet :
      semisimpleRankDet (R ⧸ I) d (1 + k) u =
        semisimpleRankDet (R ⧸ I) d (1 + k) (mapMatGL MS.j₂ (1 + k) 1) *
        semisimpleRankDet (R ⧸ I) d (1 + k) (blockDiagMatGL (unitToMatGLOne w) (1 : MatGL k _)) *
        semisimpleUnitsMap ι I 1 := by
    rw [semisimpleRankDet_blockDiagMatGL, hdet_w, h1, map_one, map_one, map_one, one_mul, mul_one,
      mul_one]
  obtain ⟨e₁⟩ := swan_milnorModuleRank_iso_of_reducedNorm d (1 + k) S e he MS hj₁ 1 1 hdet
  obtain ⟨e₂⟩ := milnorModuleRank_prod_free_equiv MS (s := k) (unitToMatGLOne w)
  obtain ⟨e₃⟩ := milnorModuleRank_one_dim_equiv MS w
  exact ⟨w, ⟨e₁.trans (e₂.symm.trans (LinearEquiv.prodCongr e₃ (LinearEquiv.refl Λ _)))⟩⟩

/-- **Eichler-Swan Cancellation for Higher-Rank Milnor Modules**:
If two rank-`r` (`r ≥ 1`) gluing matrices `u, v` become double-coset equivalent after
stabilization by `1_s`, and the reduced norm of the stabilizing `MatGL (r + s) Λ₂` factor
is realized in `MatGL r Λ₂`, then `MilnorModuleRank MS r u ≃ₗ[Λ] MilnorModuleRank MS r v`. -/
theorem eichler_swan_cancel_milnorModuleRank {R Λ Λ₂ : Type*}
    [CommRing R] [IsDedekindDomain R] [Ring Λ] [Ring Λ₂]
    {ι : Type*} (d : ι → ℕ) [∀ i, NeZero (d i)] (r s : ℕ) [NeZero r]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ) (he : ∀ p ∈ S, 0 < e p)
    (MS : MilnorSquare Λ
      (∀ i, Matrix (Fin (d i)) (Fin (d i)) R)
      Λ₂
      (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p)))
    (hj₁ : MS.j₁ = semisimpleQuotHom R d (∏ p ∈ S, p.asIdeal ^ e p))
    {u v : MatGL r (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p))}
    (G₁ : MatGL (r + s) (∀ i, Matrix (Fin (d i)) (Fin (d i)) R))
    (G₂ : MatGL (r + s) Λ₂)
    (hstab : blockDiagMatGL u (1 : MatGL s _) =
      mapMatGL MS.j₂ (r + s) G₂ * blockDiagMatGL v 1 * mapMatGL MS.j₁ (r + s) G₁)
    (hG₂ : ∃ g₂ : MatGL r Λ₂,
      semisimpleRankDet (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p) d r (mapMatGL MS.j₂ r g₂) =
      semisimpleRankDet (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p) d (r + s)
        (mapMatGL MS.j₂ (r + s) G₂)) :
    Nonempty (MilnorModuleRank MS r u ≃ₗ[Λ] MilnorModuleRank MS r v) := by
  obtain ⟨g₂, hg₂⟩ := hG₂
  have hdet := congr_arg (semisimpleRankDet (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p) d (r + s)) hstab
  simp only [map_mul, semisimpleRankDet_blockDiagMatGL, map_one, mul_one, hj₁,
    semisimpleRankDet_map_quotient, ← hg₂] at hdet
  exact swan_milnorModuleRank_iso_of_reducedNorm d r S e he MS hj₁ g₂
    (semisimpleRankDet R d (r + s) G₁) hdet



end PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.EichlerCapstoneCore
