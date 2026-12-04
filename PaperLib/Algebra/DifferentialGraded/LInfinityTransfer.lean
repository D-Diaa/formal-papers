/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.ShiftedLInfinity
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Transfer.Basic

/-!
# Lada–Markl Symmetrization and Homotopy Transfer for Shifted $L_\infty$-Algebras

This module constructs the Lada–Markl Koszul graded symmetrization functor from $A_\infty$-algebras
(`TauCeti.AInfinityAlgebra`) to all-arity shifted $L_\infty$-algebras
(`DifferentialGraded.ShiftedLInfinityAlgebra`), and specializes it to homotopy transfer along
homogeneous special contractions. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Algebra.DifferentialGraded.gradedSymmetrize`: Koszul graded symmetrization of
  multilinear maps on an `InternalGrading R V ℤ`.
* `PaperLib.Algebra.DifferentialGraded.aInfinityTaylor`: the `n`-ary bar Taylor maps of a
  `TauCeti.AInfinityAlgebra`.
* `PaperLib.Algebra.DifferentialGraded.ShiftedLInfinityAlgebra.ofAInfinity`: Lada–Markl
  symmetrization from $A_\infty$-algebras to shifted $L_\infty$-algebras.
* `PaperLib.Algebra.DifferentialGraded.ShiftedLInfinityAlgebra.ofAInfinityTransfer`: homotopy
  transfer of $A_\infty$-induced shifted $L_\infty$-algebras along homogeneous special
  contractions.

## Main results

* `PaperLib.Algebra.DifferentialGraded.gradedSymmetrize_apply_of_mem`,
  `PaperLib.Algebra.DifferentialGraded.isHomogeneous_gradedSymmetrize`,
  `PaperLib.Algebra.DifferentialGraded.isGradedSymmetric_gradedSymmetrize`: homogeneous evaluation,
  degree preservation, and graded symmetry of `gradedSymmetrize`.
* `PaperLib.Algebra.DifferentialGraded.aInfinityTaylor_zero`,
  `PaperLib.Algebra.DifferentialGraded.aInfinityTaylor_apply_pos`,
  `PaperLib.Algebra.DifferentialGraded.isHomogeneous_aInfinityTaylor`: evaluation and degree `+1`
  homogeneity of `aInfinityTaylor` on `𝒜.grading.shift 1`.
* `PaperLib.Algebra.DifferentialGraded.ShiftedLInfinityAlgebra.ofAInfinity_grading`,
  `PaperLib.Algebra.DifferentialGraded.ShiftedLInfinityAlgebra.ofAInfinity_b`,
  `PaperLib.Algebra.DifferentialGraded.ShiftedLInfinityAlgebra.ofAInfinity_differential`:
  structural properties of the Lada–Markl shifted $L_\infty$-algebra `ofAInfinity 𝒜`.
* `PaperLib.Algebra.DifferentialGraded.ShiftedLInfinityAlgebra.ofAInfinityTransfer_b`,
  `PaperLib.Algebra.DifferentialGraded.ShiftedLInfinityAlgebra.ofAInfinityTransfer_grading`,
  `PaperLib.Algebra.DifferentialGraded.ShiftedLInfinityAlgebra.ofAInfinityTransfer_differential`:
  brackets, shifted grading, and differential of `ofAInfinityTransfer`.

## References

* T. Lada and M. Markl, *Strongly homotopy Lie algebras*, Comm. Algebra **23** (1995), no. 6,
  2147–2161.
* V. K. A. M. Gugenheim, L. A. Lambe, and J. D. Stasheff, *Perturbation theory in differential
  homological algebra. II*, Illinois J. Math. **35** (1991), no. 3, 357–373.
* J. Huebschmann and T. Kadeishvili, *Small models for chain algebras*, Math. Z. **207** (1991),
  245–280.
* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, doi:10.1017/CBO9781139644136,
  ISBN 0-521-43500-5, MR1269324.

## Tags

L-infinity algebra, A-infinity algebra, Lada-Markl symmetrization, Koszul sign, homotopy transfer
-/

public section

open scoped BigOperators
open TauCeti DifferentialGraded

namespace PaperLib.Algebra.DifferentialGraded

section LadaMarkl

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The graded symmetrization of an `n`-ary multilinear map `f : V^n → W` with respect to
`G : InternalGrading R V ℤ`, given on homogeneous inputs `x_i ∈ G.piece (d i)` by
`∑_{π ∈ S_n} ε(π; d) • f (x ∘ π)`. -/
noncomputable def gradedSymmetrize (G : InternalGrading R V ℤ) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) W) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) W :=
  InternalGrading.multilinearFromPieces (fun _ : Fin n ↦ G) fun d ↦
    ∑ π : Equiv.Perm (Fin n),
      ((koszulSign d π : ℤ) : R) •
        ((f.domDomCongr π).compLinearMap fun i ↦ (G.piece (d i)).subtype)

/-- Definitional formula for `gradedSymmetrize`. -/
theorem gradedSymmetrize_def (G : InternalGrading R V ℤ) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) W) :
    gradedSymmetrize G f =
      InternalGrading.multilinearFromPieces (fun _ : Fin n ↦ G) fun d ↦
        ∑ π : Equiv.Perm (Fin n),
          ((koszulSign d π : ℤ) : R) •
            ((f.domDomCongr π).compLinearMap fun i ↦ (G.piece (d i)).subtype) := by rfl

/-- Evaluation of `gradedSymmetrize` on homogeneous inputs. -/
theorem gradedSymmetrize_apply_of_mem (G : InternalGrading R V ℤ) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) W) {d : Fin n → ℤ} {x : Fin n → V}
    (hx : ∀ i, x i ∈ G.piece (d i)) :
    gradedSymmetrize G f x = ∑ π : Equiv.Perm (Fin n), koszulSign d π • f (x ∘ π) := by
  let x' : ∀ i : Fin n, G.piece (d i) := fun i ↦ ⟨x i, hx i⟩
  have h := InternalGrading.multilinearFromPieces_apply (fun _ : Fin n ↦ G)
    (fun deg ↦ ∑ π : Equiv.Perm (Fin n), ((koszulSign deg π : ℤ) : R) •
      ((f.domDomCongr π).compLinearMap fun i ↦ (G.piece (deg i)).subtype)) d x'
  change gradedSymmetrize G f x = _ at h
  rw [h, sum_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [smul_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.domDomCongr_apply, Submodule.coe_subtype, x', Int.cast_smul_eq_zsmul,
    ← Units.smul_def]
  rfl

/-- Graded symmetrization preserves homogeneity of any degree `q`. -/
theorem isHomogeneous_gradedSymmetrize {G : InternalGrading R V ℤ} {H : InternalGrading R W ℤ}
    {n : ℕ} {f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) W} {q : ℤ}
    (hf : TauCeti.MultilinearMap.IsHomogeneous f (fun _ ↦ G.piece) H.piece q) :
    TauCeti.MultilinearMap.IsHomogeneous (gradedSymmetrize G f) (fun _ ↦ G.piece) H.piece q := by
  rw [TauCeti.MultilinearMap.isHomogeneous_def]
  intro d x hx
  rw [gradedSymmetrize_apply_of_mem G f hx]
  refine Submodule.sum_mem _ fun π _ ↦ ?_
  have hmem := hf.map_mem (d ∘ π) (x ∘ π) (fun i ↦ hx (π i))
  dsimp only [Function.comp_apply] at hmem
  rw [Equiv.sum_comp π d] at hmem
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
  exact (H.piece _).smul_mem _ hmem

/-- The graded symmetrization of any multilinear map is graded symmetric. -/
theorem isGradedSymmetric_gradedSymmetrize (G : InternalGrading R V ℤ) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) W) :
    IsGradedSymmetric G (gradedSymmetrize G f) := by
  rw [isGradedSymmetric_iff]
  intro τ d x hx
  rw [gradedSymmetrize_apply_of_mem G f (d := d ∘ τ) (x := x ∘ τ) (fun i ↦ hx (τ i)),
    gradedSymmetrize_apply_of_mem G f hx, Finset.smul_sum]
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Equiv.coe_mulLeft, smul_smul, koszulSign_mul d τ π, ← mul_assoc,
    Int.units_mul_self, one_mul]
  rfl

/-- The `n`-ary Taylor multilinear map of a `TauCeti.AInfinityAlgebra` (`0` for `n = 0`). -/
noncomputable def aInfinityTaylor {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) : ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A
  | 0 => 0
  | n + 1 =>
    (𝒜.taylor.comp (ReducedTensorWords.of R A ⟨n + 1, Nat.succ_pos n⟩)).compMultilinearMap
      (PiTensorProduct.tprod R)

/-- The nullary Taylor map of an $A_\infty$-algebra vanishes. -/
@[simp]
theorem aInfinityTaylor_zero {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) : aInfinityTaylor 𝒜 0 = 0 := by rfl

/-- Evaluation of `aInfinityTaylor` at positive arity. -/
theorem aInfinityTaylor_apply_pos {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) {n : ℕ} (hn : 0 < n) (x : Fin n → A) :
    aInfinityTaylor 𝒜 n x =
      𝒜.taylor (ReducedTensorWords.of R A ⟨n, hn⟩ (PiTensorProduct.tprod R x)) := by
  cases n with
  | zero => omega
  | succ _ => rfl

/-- Each positive-arity Taylor map of an $A_\infty$-algebra is homogeneous of degree `+1` on
`𝒜.grading.shift 1`. -/
theorem isHomogeneous_aInfinityTaylor {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) {n : ℕ} (hn : 0 < n) :
    TauCeti.MultilinearMap.IsHomogeneous (aInfinityTaylor 𝒜 n)
      (fun _ ↦ (𝒜.grading.shift 1).piece) (𝒜.grading.shift 1).piece 1 := by
  rw [TauCeti.MultilinearMap.isHomogeneous_def]
  intro d x hx
  rw [aInfinityTaylor_apply_pos 𝒜 hn]
  exact (𝒜.taylor_isSuspension.isHomogeneous 𝒜.m_degree).map_mem
    (ReducedTensorWords.mem_gradedPiece_of_tprod (𝒜.grading.shift 1) hn x d hx)

section PrivatePermHelpers

private noncomputable def embedLeft (p q : ℕ) (α : Equiv.Perm (Fin p)) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr α 1)

private theorem embedLeft_castAdd {p q : ℕ} (α : Equiv.Perm (Fin p)) (i : Fin p) :
    embedLeft p q α (Fin.castAdd q i) = Fin.castAdd q (α i) := by
  simp [embedLeft, ← finSumFinEquiv_apply_left]

private theorem embedLeft_natAdd {p q : ℕ} (α : Equiv.Perm (Fin p)) (j : Fin q) :
    embedLeft p q α (Fin.natAdd p j) = Fin.natAdd p j := by
  simp [embedLeft, ← finSumFinEquiv_apply_right]

private noncomputable def embedRight (p q : ℕ) (γ : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr 1 γ)

private theorem embedRight_castAdd {p q : ℕ} (γ : Equiv.Perm (Fin q)) (i : Fin p) :
    embedRight p q γ (Fin.castAdd q i) = Fin.castAdd q i := by
  simp [embedRight, ← finSumFinEquiv_apply_left]

private theorem embedRight_natAdd {p q : ℕ} (γ : Equiv.Perm (Fin q)) (j : Fin q) :
    embedRight p q γ (Fin.natAdd p j) = Fin.natAdd p (γ j) := by
  simp [embedRight, ← finSumFinEquiv_apply_right]

private def liftSucc (q : ℕ) (γ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q + 1)) where
  toFun := Fin.cases 0 (fun k ↦ (γ k).succ)
  invFun := Fin.cases 0 (fun k ↦ (γ.symm k).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

private theorem liftSucc_zero (q : ℕ) (γ : Equiv.Perm (Fin q)) : liftSucc q γ 0 = 0 := rfl

private theorem liftSucc_succ (q : ℕ) (γ : Equiv.Perm (Fin q)) (k : Fin q) :
    liftSucc q γ k.succ = (γ k).succ := rfl

private def insertZero (q : ℕ) (a : Fin (q + 1)) : Equiv.Perm (Fin (q + 1)) where
  toFun i :=
    if h1 : i.1 < a.1 then ⟨i.1 + 1, by have := a.isLt; omega⟩
    else if i.1 = a.1 then 0 else i
  invFun k :=
    if k.1 = 0 then a
    else if k.1 ≤ a.1 then ⟨k.1 - 1, by have := a.isLt; omega⟩ else k
  left_inv i := by
    by_cases h1 : i.1 < a.1
    · simp [h1, show i.1 + 1 ≤ a.1 by omega]
    · by_cases h2 : i.1 = a.1
      · exact (Fin.ext h2 : i = a) ▸ by simp
      · simp [h1, h2, show i.1 ≠ 0 by omega, show ¬(i.1 ≤ a.1) by omega]
  right_inv k := by
    by_cases h0 : k.1 = 0
    · simp only [h0, ↓reduceIte, lt_irrefl, ↓reduceDIte]
      exact Fin.ext h0.symm
    · by_cases hle : k.1 ≤ a.1
      · simp only [h0, hle, ↓reduceIte, ↓reduceDIte, show k.1 - 1 < a.1 by omega]
        exact Fin.ext (by dsimp; omega)
      · simp [h0, hle, show ¬(k.1 < a.1) by omega, show k.1 ≠ a.1 by omega]

private theorem insertZero_lt {q : ℕ} (a i : Fin (q + 1)) (h : i.1 < a.1) :
    insertZero q a i = (⟨i.1, by have := a.isLt; omega⟩ : Fin q).succ := by
  simp only [insertZero, Equiv.coe_fn_mk, h, ↓reduceDIte]
  rfl

private theorem insertZero_eq {q : ℕ} (a i : Fin (q + 1)) (h : i.1 = a.1) :
    insertZero q a i = 0 := by
  simp only [insertZero, Equiv.coe_fn_mk, h, lt_irrefl, ↓reduceDIte, ↓reduceIte]

private theorem insertZero_gt {q : ℕ} (a i : Fin (q + 1)) (h1 : ¬(i.1 < a.1)) (h2 : i.1 ≠ a.1) :
    insertZero q a i = (⟨i.1 - 1, by have := i.isLt; omega⟩ : Fin q).succ := by
  simp only [insertZero, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, ↓reduceIte]
  exact Fin.ext (by simp; omega)

private def shiftBlock (p q : ℕ) (a : Fin (q + 1)) : Equiv.Perm (Fin (p + q)) where
  toFun i :=
    if h1 : i.1 < a.1 then Fin.natAdd p ⟨i.1, by have := a.isLt; omega⟩
    else if h2 : i.1 < a.1 + p then Fin.castAdd q ⟨i.1 - a.1, by omega⟩ else i
  invFun k :=
    if h1 : k.1 < p then ⟨a.1 + k.1, by have := a.isLt; omega⟩
    else if k.1 < p + a.1 then ⟨k.1 - p, by have := a.isLt; omega⟩ else k
  left_inv i := by
    by_cases h1 : i.1 < a.1
    · simp [h1, not_lt.mpr (Nat.le_add_right p _), show p + i.1 < p + a.1 by omega]
    · by_cases h2 : i.1 < a.1 + p
      · simp only [h1, h2, ↓reduceDIte, Fin.val_castAdd, show i.1 - a.1 < p by omega]
        exact Fin.ext (by dsimp; omega)
      · simp [h1, h2, show ¬(i.1 < p) by omega, show ¬(i.1 < p + a.1) by omega]
  right_inv k := by
    by_cases h1 : k.1 < p
    · simp [h1, not_lt.mpr (Nat.le_add_right a.1 k.1), show a.1 + k.1 < a.1 + p by omega]
    · by_cases h2 : k.1 < p + a.1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, show k.1 - p < a.1 by omega]
        exact Fin.ext (by simp; omega)
      · simp [h1, h2, show ¬(k.1 < a.1) by omega, show ¬(k.1 < a.1 + p) by omega]

private theorem sum_fin_dite_lt_eq {M : Type*} [AddCommMonoid M] {n m : ℕ} (hn : n ≤ m)
    (f : ∀ j : Fin m, j.1 < n → M) :
    (∑ i : Fin n, f ⟨i.1, lt_of_lt_of_le i.isLt hn⟩ i.isLt) =
      ∑ j : Fin m, if hj : j.1 < n then f j hj else 0 := by
  refine Finset.sum_of_injOn (fun i : Fin n ↦ (⟨i.1, lt_of_lt_of_le i.isLt hn⟩ : Fin m))
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ hnot ↦ dite_eq_right_iff.mpr fun hj ↦
      False.elim (hnot ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩))
    (fun i _ ↦ (dite_eq_left_iff.mpr fun h ↦ absurd i.isLt h).symm)

private theorem koszulExp_embedLeft {p q : ℕ} (e : Fin (p + q) → ℤ) (α : Equiv.Perm (Fin p)) :
    koszulExp e (embedLeft p q α) = koszulExp (e ∘ Fin.castAdd q) α := by
  rw [koszulExp_def, koszulExp_def, Fin.sum_univ_add]
  have hR : (∑ i : Fin q, ∑ j : Fin (p + q),
      if Fin.natAdd p i < j ∧ embedLeft p q α j < embedLeft p q α (Fin.natAdd p i)
      then e (embedLeft p q α (Fin.natAdd p i)) * e (embedLeft p q α j) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      ite_eq_right_iff.mpr fun ⟨hij, hji⟩ ↦ by
        have hj : ¬(j.1 < p) := by have : p + i.1 < j.1 := hij; omega
        have hj_eq : j = Fin.natAdd p ⟨j.1 - p, by have := j.isLt; omega⟩ :=
          Fin.ext (by simp; omega)
        rw [embedLeft_natAdd, hj_eq, embedLeft_natAdd] at hji
        exact absurd (lt_trans hij (hj_eq ▸ hji)) (lt_irrefl _)
  rw [hR, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_add]
  have hC : (∑ j : Fin q,
      if Fin.castAdd q i < Fin.natAdd p j ∧
          embedLeft p q α (Fin.natAdd p j) < embedLeft p q α (Fin.castAdd q i)
      then e (embedLeft p q α (Fin.castAdd q i)) * e (embedLeft p q α (Fin.natAdd p j))
      else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨_, hji⟩ ↦ by
      rw [embedLeft_castAdd, embedLeft_natAdd] at hji
      have : p + j.1 < (α i).1 := hji
      have := (α i).isLt
      omega
  rw [hC, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [embedLeft_castAdd, Fin.lt_def, Fin.val_castAdd, Function.comp_apply]

private theorem koszulExp_embedRight {p q : ℕ} (e : Fin (p + q) → ℤ) (γ : Equiv.Perm (Fin q)) :
    koszulExp e (embedRight p q γ) = koszulExp (e ∘ Fin.natAdd p) γ := by
  rw [koszulExp_def, koszulExp_def, Fin.sum_univ_add]
  have hL : (∑ i : Fin p, ∑ j : Fin (p + q),
      if Fin.castAdd q i < j ∧ embedRight p q γ j < embedRight p q γ (Fin.castAdd q i)
      then e (embedRight p q γ (Fin.castAdd q i)) * e (embedRight p q γ j) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      ite_eq_right_iff.mpr fun ⟨hij, hji⟩ ↦ by
        rw [embedRight_castAdd] at hji
        by_cases hj : j.1 < p
        · have hj_eq : j = Fin.castAdd q ⟨j.1, hj⟩ := rfl
          rw [hj_eq, embedRight_castAdd] at hji
          exact absurd (lt_trans hij (hj_eq ▸ hji)) (lt_irrefl _)
        · rw [show j = Fin.natAdd p ⟨j.1 - p, by have := j.isLt; omega⟩ from
              Fin.ext (by simp; omega), embedRight_natAdd] at hji
          have : p + (γ _).1 < i.1 := hji
          have := i.isLt
          omega
  rw [hL, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_add]
  have hC : (∑ j : Fin p,
      if Fin.natAdd p i < Fin.castAdd q j ∧
          embedRight p q γ (Fin.castAdd q j) < embedRight p q γ (Fin.natAdd p i)
      then e (embedRight p q γ (Fin.natAdd p i)) * e (embedRight p q γ (Fin.castAdd q j))
      else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨hij, _⟩ ↦ by
      have : p + i.1 < j.1 := hij
      have := j.isLt
      omega
  rw [hC, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [embedRight_natAdd, Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left,
      Function.comp_apply]

private theorem koszulExp_liftSucc {q : ℕ} (e : Fin (q + 1) → ℤ) (γ : Equiv.Perm (Fin q)) :
    koszulExp e (liftSucc q γ) = koszulExp (e ∘ Fin.succ) γ := by
  rw [koszulExp_def, koszulExp_def, Fin.sum_univ_succ]
  have h0 : (∑ j : Fin (q + 1), if 0 < j ∧ liftSucc q γ j < liftSucc q γ 0
      then e (liftSucc q γ 0) * e (liftSucc q γ j) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨_, hji⟩ ↦ by simp [liftSucc] at hji
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succ]
  have h1 : (if i.succ < 0 ∧ liftSucc q γ 0 < liftSucc q γ i.succ
      then e (liftSucc q γ i.succ) * e (liftSucc q γ 0) else 0) = 0 := by simp
  rw [h1, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [liftSucc]

private theorem koszulExp_insertZero {q : ℕ} (e : Fin (q + 1) → ℤ) (a : Fin (q + 1)) :
    koszulExp e (insertZero q a) =
      (∑ i : Fin a.1, e ⟨i.1 + 1, by have := a.isLt; omega⟩) * e 0 := by
  rw [koszulExp_def, Finset.sum_mul]
  have hinner : ∀ i : Fin (q + 1),
      (∑ j : Fin (q + 1), if i < j ∧ insertZero q a j < insertZero q a i
        then e (insertZero q a i) * e (insertZero q a j) else 0) =
      if hi : i.1 < a.1 then e ⟨i.1 + 1, by have := a.isLt; omega⟩ * e 0 else 0 := fun i ↦ by
    by_cases hi : i.1 < a.1
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single a]
      · rw [insertZero_lt a i hi, insertZero_eq a a rfl]
        have hia : i < a := hi
        simp [hia]
      · intro j _ hja
        refine ite_eq_right_iff.mpr fun ⟨hij, hji⟩ ↦ ?_
        have hja' : j.1 ≠ a.1 := fun hc ↦ hja (Fin.ext hc)
        rw [insertZero_lt a i hi] at hji
        by_cases hjlt : j.1 < a.1
        · rw [insertZero_lt a j hjlt] at hji
          have : j.1 + 1 < i.1 + 1 := hji
          have : i.1 < j.1 := hij
          omega
        · rw [insertZero_gt a j hjlt hja'] at hji
          have : j.1 - 1 + 1 < i.1 + 1 := hji
          omega
      · exact fun h ↦ absurd (Finset.mem_univ a) h
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨hij, hji⟩ ↦ ?_
      have hj1 : ¬(j.1 < a.1) := by have : i.1 < j.1 := hij; omega
      have hj2 : j.1 ≠ a.1 := by have : i.1 < j.1 := hij; omega
      by_cases hia : i.1 = a.1
      · rw [insertZero_eq a i hia] at hji
        exact absurd hji (Fin.not_lt_zero _)
      · rw [insertZero_gt a i hi hia, insertZero_gt a j hj1 hj2] at hji
        have : j.1 - 1 + 1 < i.1 - 1 + 1 := hji
        have : i.1 < j.1 := hij
        omega
  simp_rw [hinner]
  exact (sum_fin_dite_lt_eq (by omega) fun i _ ↦
    e ⟨i.1 + 1, by have := a.isLt; omega⟩ * e 0).symm

private theorem koszulExp_shiftBlock {p q : ℕ} (e : Fin (p + q) → ℤ) (a : Fin (q + 1)) :
    koszulExp e (shiftBlock p q a) =
      (∑ i : Fin a.1, e (Fin.natAdd p ⟨i.1, by have := a.isLt; omega⟩)) *
        (∑ k : Fin p, e (Fin.castAdd q k)) := by
  rw [koszulExp_def, Finset.sum_mul]
  have hinner : ∀ i : Fin (p + q),
      (∑ j : Fin (p + q), if i < j ∧ shiftBlock p q a j < shiftBlock p q a i
        then e (shiftBlock p q a i) * e (shiftBlock p q a j) else 0) =
      if hi : i.1 < a.1 then
        e (Fin.natAdd p ⟨i.1, by have := a.isLt; omega⟩) * (∑ k : Fin p, e (Fin.castAdd q k))
      else 0 := fun i ↦ by
    by_cases hi : i.1 < a.1
    · simp only [hi, ↓reduceDIte, Finset.mul_sum]
      have hterm : ∀ j : Fin (p + q),
          (if i < j ∧ shiftBlock p q a j < shiftBlock p q a i
            then e (shiftBlock p q a i) * e (shiftBlock p q a j) else 0) =
          if hj : a.1 ≤ j.1 ∧ j.1 < a.1 + p then
            e (Fin.natAdd p ⟨i.1, by have := a.isLt; omega⟩) *
              e (Fin.castAdd q ⟨j.1 - a.1, by omega⟩)
          else 0 := fun j ↦ by
        by_cases hj : a.1 ≤ j.1 ∧ j.1 < a.1 + p
        · have hij : i < j := Fin.lt_def.mpr (lt_of_lt_of_le hi hj.1)
          have hji : shiftBlock p q a j < shiftBlock p q a i := by
            simp only [shiftBlock, Equiv.coe_fn_mk, hi, not_lt.mpr hj.1, hj.2, ↓reduceDIte,
              Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
            omega
          have hite : (if i < j ∧ shiftBlock p q a j < shiftBlock p q a i
              then e (shiftBlock p q a i) * e (shiftBlock p q a j) else 0) =
              e (shiftBlock p q a i) * e (shiftBlock p q a j) :=
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hij, hji⟩ h
          have hsb1 : shiftBlock p q a i = Fin.natAdd p ⟨i.1, by have := a.isLt; omega⟩ := by
            simp [shiftBlock, hi]
          have hsb2 : shiftBlock p q a j = Fin.castAdd q ⟨j.1 - a.1, by omega⟩ := by
            simp [shiftBlock, not_lt.mpr hj.1, hj.2]
          rw [hite, hsb1, hsb2]
          simp [hj]
        · simp only [hj, ↓reduceDIte]
          refine ite_eq_right_iff.mpr fun ⟨hij, hji⟩ ↦ ?_
          by_cases hj1 : j.1 < a.1
          · simp only [shiftBlock, Equiv.coe_fn_mk, hi, hj1, ↓reduceDIte, Fin.lt_def,
              Fin.val_natAdd] at hji
            have : i.1 < j.1 := hij
            omega
          · have hj2 : ¬(j.1 < a.1 + p) := fun h ↦ hj ⟨Nat.le_of_not_lt hj1, h⟩
            simp only [shiftBlock, Equiv.coe_fn_mk, hi, hj1, hj2, ↓reduceDIte, Fin.lt_def,
              Fin.val_natAdd] at hji
            omega
      simp_rw [hterm]
      symm
      refine Finset.sum_of_injOn
        (fun k : Fin p ↦ (⟨a.1 + k.1, by have := a.isLt; omega⟩ : Fin (p + q)))
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ hnot ↦ by
          by_cases hj : a.1 ≤ j.1 ∧ j.1 < a.1 + p
          · exact False.elim (hnot ⟨⟨j.1 - a.1, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp; omega)⟩)
          · simp [hj])
        (fun k _ ↦ by
          have hk : a.1 ≤ a.1 + k.1 ∧ a.1 + k.1 < a.1 + p := ⟨Nat.le_add_right _ _, by omega⟩
          simp [hk])
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨hij, hji⟩ ↦ ?_
      have hj1 : ¬(j.1 < a.1) := by have : i.1 < j.1 := hij; omega
      by_cases hi2 : i.1 < a.1 + p
      · by_cases hj2 : j.1 < a.1 + p
        · simp only [shiftBlock, Equiv.coe_fn_mk, hi, hi2, hj1, hj2, ↓reduceDIte, Fin.lt_def,
            Fin.val_castAdd] at hji
          have : i.1 < j.1 := hij
          omega
        · simp only [shiftBlock, Equiv.coe_fn_mk, hi, hi2, hj1, hj2, ↓reduceDIte, Fin.lt_def,
            Fin.val_castAdd] at hji
          omega
      · have hj2 : ¬(j.1 < a.1 + p) := by have : i.1 < j.1 := hij; omega
        simp only [shiftBlock, Equiv.coe_fn_mk, hi, hi2, hj1, hj2, ↓reduceDIte] at hji
        exact absurd (lt_trans hij hji) (lt_irrefl _)
  simp_rw [hinner]
  exact (sum_fin_dite_lt_eq (by have := a.isLt; omega) fun i _ ↦
    e (Fin.natAdd p ⟨i.1, by have := a.isLt; omega⟩) *
      (∑ k : Fin p, e (Fin.castAdd q k))).symm

private noncomputable def permSuccEquiv (q : ℕ) :
    Fin (q + 1) × Equiv.Perm (Fin q) ≃ Equiv.Perm (Fin (q + 1)) :=
  Equiv.ofBijective (fun p ↦ liftSucc q p.2 * insertZero q p.1)
    ⟨fun ⟨a₁, γ₁⟩ ⟨a₂, γ₂⟩ h ↦ by
      dsimp only at h
      have hsym : ∀ (a : Fin (q + 1)) (γ : Equiv.Perm (Fin q)),
          (liftSucc q γ * insertZero q a).symm 0 = a := fun a γ ↦
        (Equiv.symm_apply_eq _).mpr <| by
          change 0 = liftSucc q γ (insertZero q a a)
          rw [insertZero_eq a a rfl]
          rfl
      have ha : a₁ = a₂ := by
        simpa [hsym] using congrArg (fun τ : Equiv.Perm (Fin (q + 1)) ↦ τ.symm 0) h
      subst ha
      refine Prod.ext rfl (Equiv.ext fun k ↦ Fin.succ_injective _ ?_)
      simpa [liftSucc] using Equiv.congr_fun (mul_right_cancel h) k.succ,
    fun β ↦ by
      let a := β.symm 0
      let τ := β * (insertZero q a)⁻¹
      have hτ0 : τ 0 = 0 := by
        change β ((insertZero q a).symm 0) = 0
        rw [show (insertZero q a).symm 0 = a from by simp [insertZero], Equiv.apply_symm_apply]
      have hne : ∀ k : Fin q, τ k.succ ≠ 0 := fun k hc ↦
        Fin.succ_ne_zero k (τ.injective (hc.trans hτ0.symm))
      have hne' : ∀ k : Fin q, τ.symm k.succ ≠ 0 := fun k hc ↦ by
        have := congrArg τ hc
        rw [Equiv.apply_symm_apply, hτ0] at this
        exact Fin.succ_ne_zero k this
      let γ : Equiv.Perm (Fin q) :=
        { toFun := fun k ↦ (τ k.succ).pred (hne k)
          invFun := fun k ↦ (τ.symm k.succ).pred (hne' k)
          left_inv := fun k ↦ by simp
          right_inv := fun k ↦ by simp }
      refine ⟨(a, γ), ?_⟩
      dsimp only
      have hlift : liftSucc q γ = τ := by
        ext i
        cases i using Fin.cases with
        | zero => exact congrArg Fin.val hτ0.symm
        | succ k => simp [liftSucc, γ]
      rw [hlift, mul_assoc, inv_mul_cancel, mul_one]⟩

private theorem permSuccEquiv_apply (q : ℕ) (p : Fin (q + 1) × Equiv.Perm (Fin q)) :
    permSuccEquiv q p = liftSucc q p.2 * insertZero q p.1 := rfl

private theorem unshuffle_eq_of_image_eq {p q : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin (p + q))}
    (h₁ : IsUnshuffle p q σ₁) (h₂ : IsUnshuffle p q σ₂)
    (himg : Finset.univ.image (fun i : Fin p ↦ σ₁ (Fin.castAdd q i)) =
      Finset.univ.image (fun i : Fin p ↦ σ₂ (Fin.castAdd q i))) : σ₁ = σ₂ := by
  have hmono : ∀ {m : ℕ} (f g : Fin m → Fin (p + q)), StrictMono f → StrictMono g →
      Finset.univ.image f = Finset.univ.image g → f = g := fun f g hf hg heq ↦
    (StrictMono.range_inj_of_wellFoundedLT hf hg).mp <| by
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
        congrArg (fun s : Finset (Fin (p + q)) ↦ (s : Set (Fin (p + q)))) heq
  have hL := hmono _ _ (isUnshuffle_iff.mp h₁).1 (isUnshuffle_iff.mp h₂).1 himg
  have hcompl : ∀ σ : Equiv.Perm (Fin (p + q)),
      Finset.univ.image (fun j : Fin q ↦ σ (Fin.natAdd p j)) =
        (Finset.univ.image (fun i : Fin p ↦ σ (Fin.castAdd q i)))ᶜ := fun σ ↦ by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl]
    refine ⟨fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ ?_, fun hnot ↦ ?_⟩
    · have := congrArg Fin.val (σ.injective (hi.trans hj.symm)); simp at this; omega
    · by_cases hlt : (σ.symm y).1 < p
      · exact absurd ⟨⟨(σ.symm y).1, hlt⟩, by simp⟩ hnot
      · exact ⟨⟨(σ.symm y).1 - p, by have := (σ.symm y).isLt; omega⟩, by
          rw [show Fin.natAdd p ⟨(σ.symm y).1 - p, by have := (σ.symm y).isLt; omega⟩ = σ.symm y
            from Fin.ext (by simp; omega), Equiv.apply_symm_apply]⟩
  have hR :=
    hmono _ _ (isUnshuffle_iff.mp h₁).2 (isUnshuffle_iff.mp h₂).2 (by rw [hcompl σ₁, hcompl σ₂,
      himg])
  ext x
  by_cases hx : x.1 < p
  · exact congrArg Fin.val (congrFun hL ⟨x.1, hx⟩)
  · rw [show x = Fin.natAdd p ⟨x.1 - p, by have := x.isLt; omega⟩ from Fin.ext (by simp; omega)]
    exact congrArg Fin.val (congrFun hR ⟨x.1 - p, by have := x.isLt; omega⟩)

private theorem unshuffleFactor_injective (p q : ℕ) :
    Function.Injective fun t : ↥(unshuffles p q) × Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ↦
      t.1.1 * embedLeft p q t.2.1 * embedRight p q t.2.2 := by
  rintro ⟨⟨σ₁, h₁⟩, α₁, γ₁⟩ ⟨⟨σ₂, h₂⟩, α₂, γ₂⟩ h
  dsimp only at h
  have himg : ∀ (σ : Equiv.Perm (Fin (p + q))) (α : Equiv.Perm (Fin p)) (γ : Equiv.Perm (Fin q)),
      Finset.univ.image (fun i : Fin p ↦
        (σ * embedLeft p q α * embedRight p q γ) (Fin.castAdd q i)) =
      Finset.univ.image (fun i : Fin p ↦ σ (Fin.castAdd q i)) := fun σ α γ ↦ by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨α i, by
        simpa [Equiv.Perm.mul_apply, embedRight_castAdd, embedLeft_castAdd] using hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨α.symm i, by
        simpa [Equiv.Perm.mul_apply, embedRight_castAdd, embedLeft_castAdd] using hi⟩⟩
  have hσ : σ₁ = σ₂ :=
    unshuffle_eq_of_image_eq (mem_unshuffles.mp h₁) (mem_unshuffles.mp h₂)
      (by rw [← himg σ₁ α₁ γ₁, ← himg σ₂ α₂ γ₂, h])
  subst hσ
  have h' : σ₁ * (embedLeft p q α₁ * embedRight p q γ₁) =
      σ₁ * (embedLeft p q α₂ * embedRight p q γ₂) := by simpa [mul_assoc] using h
  have h2 := mul_left_cancel h'
  have hα : α₁ = α₂ := Equiv.ext fun i ↦ Fin.ext <| by
    simpa [Equiv.Perm.mul_apply, embedRight_castAdd, embedLeft_castAdd] using
      congrArg Fin.val (Equiv.congr_fun h2 (Fin.castAdd q i))
  subst hα
  have hγ : γ₁ = γ₂ := Equiv.ext fun j ↦ Fin.ext <| by
    simpa [embedRight_natAdd] using
      congrArg Fin.val (Equiv.congr_fun (mul_left_cancel h2) (Fin.natAdd p j))
  subst hγ
  rfl

private theorem unshuffleFactor_surjective (p q : ℕ) :
    Function.Surjective fun t : ↥(unshuffles p q) × Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ↦
      t.1.1 * embedLeft p q t.2.1 * embedRight p q t.2.2 := by
  intro τ
  -- Step 1: Extract the `(p, q)`-unshuffle `σ` matching the image of `τ` on the left `p` block.
  let S : Finset (Fin (p + q)) := Finset.univ.image (fun i : Fin p ↦ τ (Fin.castAdd q i))
  have hS : S.card = p := by
    rw [Finset.card_image_of_injective _ fun a b hab ↦
      Fin.castAdd_injective p q (τ.injective hab), Finset.card_univ, Fintype.card_fin]
  have hSc : Sᶜ.card = q := by
    have := Finset.card_compl S
    rw [Fintype.card_fin, hS] at this
    omega
  let σ : Equiv.Perm (Fin (p + q)) :=
    Equiv.ofBijective
      (fun i ↦ if h : i.1 < p then S.orderEmbOfFin hS ⟨i.1, h⟩
        else Sᶜ.orderEmbOfFin hSc ⟨i.1 - p, by have := i.isLt; omega⟩)
      ((Finite.injective_iff_bijective).mp fun i j hij ↦ by
        by_cases hi : i.1 < p <;> by_cases hj : j.1 < p
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact Fin.ext (Fin.mk.inj ((S.orderEmbOfFin hS).injective hij))
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact absurd (hij ▸ Finset.orderEmbOfFin_mem S hS ⟨i.1, hi⟩)
            (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc _))
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact absurd (hij.symm ▸ Finset.orderEmbOfFin_mem S hS ⟨j.1, hj⟩)
            (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc _))
        · simp only [hi, hj, ↓reduceDIte] at hij
          have he := Fin.mk.inj ((Sᶜ.orderEmbOfFin hSc).injective hij)
          exact Fin.ext (by omega))
  have hσ : σ ∈ unshuffles p q := mem_unshuffles.mpr <| isUnshuffle_iff.mpr
    ⟨fun i j hij ↦ by simpa [σ, i.isLt, j.isLt] using (S.orderEmbOfFin hS).strictMono hij,
     fun i j hij ↦ by
       have hi : ¬((Fin.natAdd p i).1 < p) := by simp
       have hj : ¬((Fin.natAdd p j).1 < p) := by simp
       simpa [σ, hi, hj] using (Sᶜ.orderEmbOfFin hSc).strictMono hij⟩
  -- Step 2: Restrict `σ⁻¹ * τ` to internal permutations `α` on `Fin p` and `γ` on `Fin q`.
  have hlt : ∀ i : Fin p, ((σ.symm * τ) (Fin.castAdd q i)).1 < p := fun i ↦ by
    have hmem : τ (Fin.castAdd q i) ∈ Set.range (S.orderEmbOfFin hS) :=
      (Finset.range_orderEmbOfFin S hS).symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hmem
    have hσk : σ (Fin.castAdd q k) = τ (Fin.castAdd q i) := by simpa [σ, k.isLt] using hk
    have : (σ.symm * τ) (Fin.castAdd q i) = Fin.castAdd q k := by
      change σ.symm (τ (Fin.castAdd q i)) = _
      rw [← hσk, Equiv.symm_apply_apply]
    rw [this]
    exact k.isLt
  have hge : ∀ j : Fin q, ¬(((σ.symm * τ) (Fin.natAdd p j)).1 < p) := fun j hlt' ↦ by
    set k : Fin p := ⟨((σ.symm * τ) (Fin.natAdd p j)).1, hlt'⟩
    have h1 : σ (Fin.castAdd q k) = τ (Fin.natAdd p j) := by
      have : Fin.castAdd q k = (σ.symm * τ) (Fin.natAdd p j) := rfl
      rw [this]
      exact Equiv.apply_symm_apply σ _
    have hmem : τ (Fin.natAdd p j) ∈ S := by
      rw [← h1]
      simp only [σ, Equiv.ofBijective_apply, Fin.val_castAdd, k.isLt, ↓reduceDIte]
      exact Finset.orderEmbOfFin_mem S hS k
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have := congrArg Fin.val (τ.injective hi)
    simp at this
    omega
  let α : Equiv.Perm (Fin p) :=
    Equiv.ofBijective (fun i ↦ ⟨((σ.symm * τ) (Fin.castAdd q i)).1, hlt i⟩)
      ((Finite.injective_iff_bijective).mp fun i₁ i₂ heq ↦ Fin.castAdd_injective p q <|
        (σ.symm * τ).injective (Fin.ext (by have h' := congrArg Fin.val heq; simpa using h')))
  let γ : Equiv.Perm (Fin q) :=
    Equiv.ofBijective (fun j ↦ ⟨((σ.symm * τ) (Fin.natAdd p j)).1 - p,
        by have := ((σ.symm * τ) (Fin.natAdd p j)).isLt; have := hge j; omega⟩)
      ((Finite.injective_iff_bijective).mp fun j₁ j₂ heq ↦ Fin.natAdd_injective q p <|
        (σ.symm * τ).injective (Fin.ext (by
          have h1 := hge j₁
          have h2 := hge j₂
          have h' : ((σ.symm * τ) (Fin.natAdd p j₁)).1 - p =
              ((σ.symm * τ) (Fin.natAdd p j₂)).1 - p := congrArg Fin.val heq
          omega)))
  refine ⟨(⟨σ, hσ⟩, α, γ), ?_⟩
  dsimp only
  ext x
  by_cases hx : x.1 < p
  · have hx' : x = Fin.castAdd q ⟨x.1, hx⟩ := rfl
    have he : (embedLeft p q α * embedRight p q γ) (Fin.castAdd q ⟨x.1, hx⟩) =
        (σ.symm * τ) (Fin.castAdd q ⟨x.1, hx⟩) := by
      rw [Equiv.Perm.mul_apply, embedRight_castAdd, embedLeft_castAdd]
      ext
      simp [α]
    rw [hx', mul_assoc]
    exact congrArg Fin.val (by
      change σ ((embedLeft p q α * embedRight p q γ) (Fin.castAdd q ⟨x.1, hx⟩)) = _
      rw [he]
      exact Equiv.apply_symm_apply σ _)
  · have hx' : x = Fin.natAdd p ⟨x.1 - p, by have := x.isLt; omega⟩ := Fin.ext (by simp; omega)
    have he : (embedLeft p q α * embedRight p q γ)
        (Fin.natAdd p ⟨x.1 - p, by have := x.isLt; omega⟩) =
        (σ.symm * τ) (Fin.natAdd p ⟨x.1 - p, by have := x.isLt; omega⟩) := by
      have hge' : ¬(σ.symm (τ (Fin.natAdd p ⟨x.1 - p, by have := x.isLt; omega⟩))).1 < p :=
        hge ⟨x.1 - p, by have := x.isLt; omega⟩
      rw [Equiv.Perm.mul_apply, embedRight_natAdd, embedLeft_natAdd]
      ext
      simp only [Fin.val_natAdd, γ, Equiv.ofBijective_apply, Equiv.Perm.mul_apply]
      omega
    rw [hx', mul_assoc]
    exact congrArg Fin.val (by
      change σ ((embedLeft p q α * embedRight p q γ)
        (Fin.natAdd p ⟨x.1 - p, by have := x.isLt; omega⟩)) = _
      rw [he]
      exact Equiv.apply_symm_apply σ _)

private noncomputable def unshuffleFactorEquiv (p q : ℕ) :
    ↥(unshuffles p q) × Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ≃ Equiv.Perm (Fin (p + q)) :=
  Equiv.ofBijective (fun t ↦ t.1.1 * embedLeft p q t.2.1 * embedRight p q t.2.2)
    ⟨unshuffleFactor_injective p q, unshuffleFactor_surjective p q⟩

end PrivatePermHelpers

section PrivateBarJacobiHelpers

private noncomputable def barSpliceTerm {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n) (e : Fin n → ℤ)
    (y : Fin n → A) (a : Fin (n - p + 1)) : A :=
  (∑ j : Fin a.1, e ⟨j.1, by omega⟩).negOnePow •
    aInfinityTaylor 𝒜 (n - p + 1)
      (fun j : Fin (n - p + 1) ↦
        if j.1 < a.1 then y ⟨j.1, by omega⟩
        else if j.1 = a.1 then aInfinityTaylor 𝒜 p (fun k : Fin p ↦ y ⟨a.1 + k.1, by omega⟩)
        else y ⟨j.1 + p - 1, by omega⟩)

private theorem taylor_of_tprod_eq_aInfinityTaylor {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (h : m₁ = m₂)
    (u : Fin m₁ → A) (v : Fin m₂ → A)
    (huv : ∀ (k : ℕ) (hk₁ : k < m₁) (hk₂ : k < m₂), u ⟨k, hk₁⟩ = v ⟨k, hk₂⟩) :
    𝒜.taylor (ReducedTensorWords.of R A ⟨m₁, hm₁⟩ (PiTensorProduct.tprod R u)) =
      aInfinityTaylor 𝒜 m₂ v := by
  subst h
  rw [aInfinityTaylor_apply_pos 𝒜 hm₁]
  congr 3
  ext k
  exact huv k.1 k.2 k.2

private theorem aInfinityTaylor_bar_sq {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) {n : ℕ} (hn : 0 < n) (e : Fin n → ℤ) (y : Fin n → A)
    (hy : ∀ i, y i ∈ (𝒜.grading.shift 1).piece (e i)) :
    (∑ p ∈ Finset.Icc 1 n,
      if hp : 1 ≤ p ∧ p ≤ n then
        ∑ a : Fin (n - p + 1), barSpliceTerm 𝒜 hp.1 hp.2 e y a
      else 0) = 0 := by
  -- Step 1: Apply `barDifferential² = 0` on `tprod R y` and rewrite each `(a, p)` splice term.
  have hsq := ReducedTensorWords.taylorComponent_comp_gradedCoderiv_of_tprod_of_homogeneous
    (𝒜.grading.shift 1) 𝒜.barDifferential 𝒜.taylor 1 hn y e hy
  rw [← 𝒜.barDifferential_def, 𝒜.barDifferential_sq, 𝒜.letter_comp_barDifferential,
    LinearMap.taylorComponent_zero, LinearMap.zero_apply] at hsq
  have hterm : ∀ (a : ℕ) (ha : a < n) (p : ℕ) (hp : 1 ≤ p) (hpa : p ≤ n - a),
      (((1 * ∑ j ∈ Finset.range a, if h : j < n then e ⟨j, h⟩ else 0).negOnePow : ℤ) : R) •
        𝒜.taylor (ReducedTensorWords.splice R y 0 n a p
          (𝒜.taylor (ReducedTensorWords.subword R y a p))) =
      barSpliceTerm 𝒜 hp (show p ≤ n by omega) e y ⟨a, by omega⟩ := fun a ha p hp hpa ↦ by
    have hsum : (1 * ∑ j ∈ Finset.range a, if h : j < n then e ⟨j, h⟩ else 0) =
        ∑ j : Fin a, e ⟨j.1, by omega⟩ := by
      rw [one_mul, ← Fin.sum_univ_eq_sum_range (fun j ↦ if h : j < n then e ⟨j, h⟩ else 0)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [show j.1 < n by omega]
    rw [barSpliceTerm, hsum, ← negOnePowCast_eq_intCast,
      ← negOnePow_smul_eq_negOnePowCast_smul (R := R)]
    congr 1
    rw [ReducedTensorWords.subword_eq_of_tprod R y (by omega) (by omega),
      ReducedTensorWords.splice_eq_of_tprod R y _ (by omega) (by omega) (by omega),
      ← aInfinityTaylor_apply_pos 𝒜 (show 0 < p by omega)]
    refine taylor_of_tprod_eq_aInfinityTaylor 𝒜 (m₁ := n + 1 - p) (m₂ := n - p + 1)
      (by omega) (by omega) _ _ fun k hk1 hk2 ↦ ?_
    by_cases h1 : k < a
    · simp [h1]
    · by_cases h2 : k = a
      · simp only [h2, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      · simp [h1, h2]
  -- Step 2: Swap the summation order from `(a, p)` to `(p, a)`.
  let F : ℕ → ℕ → A := fun p a ↦
    if h : 1 ≤ p ∧ p ≤ n ∧ a < n - p + 1 then barSpliceTerm 𝒜 h.1 h.2.1 e y ⟨a, h.2.2⟩ else 0
  have hswap :
      (∑ a ∈ Finset.range n, ∑ p ∈ Finset.Icc 1 (n - a),
          (((1 * ∑ j ∈ Finset.range a, if h : j < n then e ⟨j, h⟩ else 0).negOnePow : ℤ) : R) •
            𝒜.taylor (ReducedTensorWords.splice R y 0 n a p
              (𝒜.taylor (ReducedTensorWords.subword R y a p)))) =
      ∑ p ∈ Finset.Icc 1 n,
        if hp : 1 ≤ p ∧ p ≤ n then
          ∑ a : Fin (n - p + 1), barSpliceTerm 𝒜 hp.1 hp.2 e y a
        else 0 := by
    calc
      _ = ∑ a ∈ Finset.range n, ∑ p ∈ Finset.Icc 1 n, if p ≤ n - a then F p a else 0 := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha' : a < n := Finset.mem_range.mp ha
        rw [← Finset.sum_filter,
          show (Finset.Icc 1 n).filter (fun p ↦ p ≤ n - a) = Finset.Icc 1 (n - a) from by
            ext p; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hp1, hpa⟩ := Finset.mem_Icc.mp hp
        rw [hterm a ha' p hp1 hpa]
        simp only [F, hp1, show p ≤ n by omega, show a < n - p + 1 by omega, and_self, ↓reduceDIte]
      _ = ∑ p ∈ Finset.Icc 1 n, ∑ a ∈ Finset.range n, if p ≤ n - a then F p a else 0 :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hp1, hpn⟩ := Finset.mem_Icc.mp hp
        simp only [hp1, hpn, and_self, ↓reduceDIte]
        rw [← Finset.sum_filter,
          show (Finset.range n).filter (fun a ↦ p ≤ n - a) = Finset.range (n - p + 1) from by
            ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega,
          ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun a _ ↦ by
          simp only [F, hp1, hpn, a.isLt, and_self, ↓reduceDIte]
  rw [← hswap, ← hsq]

private theorem barSplice_perm_sum_eq {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (d : Fin n → ℤ) (x : Fin n → A) :
    let q := n - p
    let e : Fin (p + q) ≃ Fin n := finCongr (Nat.add_sub_of_le hpn)
    (∑ ρ : Equiv.Perm (Fin n), ∑ a : Fin (q + 1),
      koszulSign d ρ • barSpliceTerm 𝒜 hp1 hpn (d ∘ ρ) (x ∘ ρ) a) =
    ∑ a : Fin (q + 1), ∑ ρ : Equiv.Perm (Fin (p + q)),
      (koszulSign (d ∘ e) ρ *
        (∑ j : Fin a.1, (d ∘ e) (ρ ⟨j.1, by omega⟩)).negOnePow) •
        aInfinityTaylor 𝒜 (q + 1)
          (fun j : Fin (q + 1) ↦
            if j.1 < a.1 then (x ∘ e) (ρ ⟨j.1, by omega⟩)
            else if j.1 = a.1 then
              aInfinityTaylor 𝒜 p (fun k : Fin p ↦ (x ∘ e) (ρ ⟨a.1 + k.1, by omega⟩))
            else (x ∘ e) (ρ ⟨j.1 + p - 1, by omega⟩)) := by
  intro q e
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.permCongr e)]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [barSpliceTerm, smul_smul]
  have hks : koszulSign d (Equiv.permCongr e ρ) = koszulSign (d ∘ e) ρ := by
    rw [koszulSign_def, koszulSign_def]
    congr 1
    rw [koszulExp_def, koszulExp_def, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt1 : e i < e j ↔ i < j := Iff.rfl
    have hlt2 : e (ρ j) < e (ρ i) ↔ ρ j < ρ i := Iff.rfl
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, hlt1, hlt2, Function.comp_apply]
  refine congrArg₂ (· • ·) ?_ ?_
  · rw [hks]
    exact congrArg (koszulSign (d ∘ e) ρ * ·) (congrArg Int.negOnePow
      (Finset.sum_congr rfl fun j _ ↦ by simp [Equiv.permCongr_apply, e]))
  · exact congrArg (aInfinityTaylor 𝒜 (q + 1)) (funext fun j ↦ by
      split_ifs with h1 h2 <;> simp [Equiv.permCongr_apply, e])

private theorem unshuffleTerm_gradedSymmetrize_eq {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) {p q : ℕ} (hp1 : 1 ≤ p)
    (d' : Fin (p + q) → ℤ) (x' : Fin (p + q) → A)
    (hx' : ∀ i : Fin (p + q), x' i ∈ (𝒜.grading.shift 1).piece (d' i)) :
    let G := 𝒜.grading.shift 1
    (∑ σ ∈ unshuffles p q, koszulSign d' σ •
      gradedSymmetrize G (aInfinityTaylor 𝒜 (q + 1))
        (Fin.cons (gradedSymmetrize G (aInfinityTaylor 𝒜 p) fun i ↦ x' (σ (Fin.castAdd q i)))
          (fun j ↦ x' (σ (Fin.natAdd p j))))) =
    ∑ a : Fin (q + 1),
      ∑ τ : ↥(unshuffles p q) × Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
        (koszulSign d' τ.1.1 * koszulSign (d' ∘ τ.1.1 ∘ Fin.castAdd q) τ.2.1 *
          koszulSign (Fin.cons ((∑ k : Fin p, d' (τ.1.1 (Fin.castAdd q k))) + 1)
            (fun j ↦ d' (τ.1.1 (Fin.natAdd p j)))) (liftSucc q τ.2.2 * insertZero q a)) •
          aInfinityTaylor 𝒜 (q + 1)
            ((Fin.cons (aInfinityTaylor 𝒜 p fun k ↦ x' (τ.1.1 (Fin.castAdd q (τ.2.1 k))))
              (fun j ↦ x' (τ.1.1 (Fin.natAdd p j)))) ∘
                ⇑(liftSucc q τ.2.2 * insertZero q a)) := by
  intro G
  let Fσ : Equiv.Perm (Fin (p + q)) → A := fun σ ↦
    ∑ α : Equiv.Perm (Fin p), ∑ β : Equiv.Perm (Fin (q + 1)),
      (koszulSign d' σ * koszulSign (d' ∘ σ ∘ Fin.castAdd q) α *
        koszulSign (Fin.cons ((∑ k : Fin p, d' (σ (Fin.castAdd q k))) + 1)
          (fun j ↦ d' (σ (Fin.natAdd p j)))) β) •
        aInfinityTaylor 𝒜 (q + 1)
          ((Fin.cons (aInfinityTaylor 𝒜 p fun k ↦ x' (σ (Fin.castAdd q (α k))))
            (fun j ↦ x' (σ (Fin.natAdd p j)))) ∘ β)
  have h1 : ∀ σ ∈ unshuffles p q,
      koszulSign d' σ •
        gradedSymmetrize G (aInfinityTaylor 𝒜 (q + 1))
          (Fin.cons
            (gradedSymmetrize G (aInfinityTaylor 𝒜 p) fun i ↦ x' (σ (Fin.castAdd q i)))
            (fun j ↦ x' (σ (Fin.natAdd p j)))) = Fσ σ := fun σ _ ↦ by
    rw [gradedSymmetrize_apply_of_mem G (aInfinityTaylor 𝒜 p)
      (d := fun i ↦ d' (σ (Fin.castAdd q i))) (fun i ↦ hx' (σ (Fin.castAdd q i)))]
    let v0 : Fin (q + 1) → A := Fin.cons 0 (fun j ↦ x' (σ (Fin.natAdd p j)))
    have hupd : ∀ u : A,
        Fin.cons u (fun j ↦ x' (σ (Fin.natAdd p j))) = Function.update v0 0 u := fun u ↦ by
      ext i
      cases i using Fin.cases <;> simp [v0]
    rw [hupd, (gradedSymmetrize G (aInfinityTaylor 𝒜 (q + 1))).map_update_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hsm : koszulSign (fun i ↦ d' (σ (Fin.castAdd q i))) α •
        aInfinityTaylor 𝒜 p ((fun i ↦ x' (σ (Fin.castAdd q i))) ∘ α) =
        ((koszulSign (fun i ↦ d' (σ (Fin.castAdd q i))) α : ℤ) : R) •
        aInfinityTaylor 𝒜 p ((fun i ↦ x' (σ (Fin.castAdd q i))) ∘ α) := by
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
    rw [hsm, (gradedSymmetrize G (aInfinityTaylor 𝒜 (q + 1))).map_update_smul,
      RingHom.id_apply, Int.cast_smul_eq_zsmul R, ← Units.smul_def, ← hupd]
    have hmem_tp : aInfinityTaylor 𝒜 p ((fun i ↦ x' (σ (Fin.castAdd q i))) ∘ α) ∈
        G.piece ((∑ k : Fin p, d' (σ (Fin.castAdd q k))) + 1) := by
      have hm := (isHomogeneous_aInfinityTaylor 𝒜 hp1).map_mem
        (fun k ↦ d' (σ (Fin.castAdd q (α k)))) (fun k ↦ x' (σ (Fin.castAdd q (α k))))
        (fun k ↦ hx' _)
      rwa [Equiv.sum_comp α (fun k ↦ d' (σ (Fin.castAdd q k)))] at hm
    rw [gradedSymmetrize_apply_of_mem G (aInfinityTaylor 𝒜 (q + 1)) (d :=
      Fin.cons ((∑ k : Fin p, d' (σ (Fin.castAdd q k))) + 1)
        (fun j ↦ d' (σ (Fin.natAdd p j))))
      (fun i ↦ by cases i using Fin.cases with | zero => exact hmem_tp | succ => exact hx' _)]
    simp_rw [Finset.smul_sum, smul_smul, mul_assoc]
    rfl
  rw [Finset.sum_congr rfl h1, ← Finset.sum_coe_sort (unshuffles p q)]
  simp_rw [← Equiv.sum_comp (permSuccEquiv q), Fintype.sum_prod_type, permSuccEquiv_apply]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin p))))
    (t := (Finset.univ : Finset (Fin (q + 1))))]
  rw [Finset.sum_comm]

private theorem koszulSign_unshuffleFactor_eq {p q : ℕ} (d' : Fin (p + q) → ℤ)
    (σ : Equiv.Perm (Fin (p + q))) (α : Equiv.Perm (Fin p)) (γ : Equiv.Perm (Fin q))
    (a : Fin (q + 1)) :
    let ρ0 : Equiv.Perm (Fin (p + q)) := σ * embedLeft p q α * embedRight p q γ
    let ρ : Equiv.Perm (Fin (p + q)) := ρ0 * shiftBlock p q a
    koszulSign d' σ * koszulSign (d' ∘ σ ∘ Fin.castAdd q) α *
      koszulSign (Fin.cons ((∑ k : Fin p, d' (σ (Fin.castAdd q k))) + 1)
        (fun j ↦ d' (σ (Fin.natAdd p j)))) (liftSucc q γ * insertZero q a) =
    koszulSign d' ρ * (∑ j : Fin a.1, d' (ρ ⟨j.1, by omega⟩)).negOnePow := by
  intro ρ0 ρ
  have h1 : koszulSign d' ρ = koszulSign d' σ * koszulSign (d' ∘ σ) (embedLeft p q α) *
      koszulSign (d' ∘ σ ∘ embedLeft p q α) (embedRight p q γ) *
      koszulSign (d' ∘ ρ0) (shiftBlock p q a) := by
    simp only [ρ, ρ0, koszulSign_mul]
    rfl
  have h2 : koszulSign (d' ∘ σ) (embedLeft p q α) =
      koszulSign (d' ∘ σ ∘ Fin.castAdd q) α := by
    rw [koszulSign_def, koszulSign_def, koszulExp_embedLeft]
    rfl
  have h3 : koszulSign (d' ∘ σ ∘ embedLeft p q α) (embedRight p q γ) =
      koszulSign (Fin.cons ((∑ k : Fin p, d' (σ (Fin.castAdd q k))) + 1)
        (fun j ↦ d' (σ (Fin.natAdd p j)))) (liftSucc q γ) := by
    rw [koszulSign_def, koszulSign_def, koszulExp_embedRight, koszulExp_liftSucc]
    congr 2
    ext j
    simp [embedLeft_natAdd]
  have h4 : koszulSign ((Fin.cons ((∑ k : Fin p, d' (σ (Fin.castAdd q k))) + 1)
        (fun j ↦ d' (σ (Fin.natAdd p j)))) ∘ liftSucc q γ) (insertZero q a) =
      koszulSign (d' ∘ ρ0) (shiftBlock p q a) *
        (∑ j : Fin a.1, d' (ρ ⟨j.1, by omega⟩)).negOnePow := by
    rw [koszulSign_def, koszulSign_def, koszulExp_insertZero, koszulExp_shiftBlock,
      ← Int.negOnePow_add]
    congr 1
    have hsp : (∑ k : Fin p, (d' ∘ ρ0) (Fin.castAdd q k)) =
        ∑ k : Fin p, d' (σ (Fin.castAdd q k)) := by
      rw [← Equiv.sum_comp α (fun k ↦ d' (σ (Fin.castAdd q k)))]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Function.comp_apply, ρ0, Equiv.Perm.mul_apply, embedRight_castAdd,
          embedLeft_castAdd]
    have hsa : (∑ i : Fin a.1,
          (Fin.cons ((∑ k : Fin p, d' (σ (Fin.castAdd q k))) + 1)
            (fun j ↦ d' (σ (Fin.natAdd p j))) ∘ liftSucc q γ)
              ⟨i.1 + 1, by have := a.isLt; omega⟩) =
        ∑ i : Fin a.1, (d' ∘ ρ0) (Fin.natAdd p ⟨i.1, by have := a.isLt; omega⟩) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Function.comp_apply, show (⟨i.1 + 1, by have := a.isLt; omega⟩ : Fin (q + 1)) =
          (⟨i.1, by have := a.isLt; omega⟩ : Fin q).succ from rfl]
        simp only [liftSucc, Equiv.coe_fn_mk, Fin.cases_succ, Fin.cons_succ,
          Function.comp_apply, ρ0, Equiv.Perm.mul_apply, embedRight_natAdd, embedLeft_natAdd]
    have hsa' : (∑ j : Fin a.1, d' (ρ ⟨j.1, by have := a.isLt; have := j.isLt; omega⟩)) =
        ∑ i : Fin a.1, (d' ∘ ρ0) (Fin.natAdd p ⟨i.1, by have := a.isLt; omega⟩) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [ρ, shiftBlock, i.isLt]
    rw [hsp, hsa, hsa']
    change _ * (_ + 1) = _
    ring
  rw [koszulSign_mul, h1, h2, h3, h4]
  simp only [mul_assoc]

private theorem aInfinityTaylor_unshuffleFactor_eq {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) {p q : ℕ} (hp1 : 1 ≤ p) (x' : Fin (p + q) → A)
    (σ : Equiv.Perm (Fin (p + q))) (α : Equiv.Perm (Fin p)) (γ : Equiv.Perm (Fin q))
    (a : Fin (q + 1)) :
    let ρ : Equiv.Perm (Fin (p + q)) :=
      (σ * embedLeft p q α * embedRight p q γ) * shiftBlock p q a
    aInfinityTaylor 𝒜 (q + 1)
      ((Fin.cons (aInfinityTaylor 𝒜 p fun k ↦ x' (σ (Fin.castAdd q (α k))))
        (fun j ↦ x' (σ (Fin.natAdd p j)))) ∘ ⇑(liftSucc q γ * insertZero q a)) =
    aInfinityTaylor 𝒜 (q + 1)
      (fun j : Fin (q + 1) ↦
        if j.1 < a.1 then x' (ρ ⟨j.1, by omega⟩)
        else if j.1 = a.1 then aInfinityTaylor 𝒜 p (fun k : Fin p ↦ x' (ρ ⟨a.1 + k.1, by omega⟩))
        else x' (ρ ⟨j.1 + p - 1, by omega⟩)) := by
  intro ρ
  set ρ0 := σ * embedLeft p q α * embedRight p q γ
  refine congrArg (aInfinityTaylor 𝒜 (q + 1)) (funext fun j ↦ ?_)
  simp only [Function.comp_apply, Equiv.Perm.mul_apply]
  by_cases hj1 : j.1 < a.1
  · rw [insertZero_lt a j hj1, liftSucc_succ, Fin.cons_succ]
    simp only [hj1, ↓reduceIte]
    have hsb : shiftBlock p q a ⟨j.1, by have := a.isLt; omega⟩ =
        Fin.natAdd p ⟨j.1, by have := a.isLt; omega⟩ := by simp [shiftBlock, hj1]
    rw [show ρ ⟨j.1, by omega⟩ = ρ0 (shiftBlock p q a ⟨j.1, by have := a.isLt; omega⟩) from rfl,
      hsb]
    simp only [ρ0, Equiv.Perm.mul_apply, embedRight_natAdd, embedLeft_natAdd]
  · by_cases hj2 : j.1 = a.1
    · rw [insertZero_eq a j hj2, liftSucc_zero]
      simp only [hj2, lt_irrefl, ↓reduceIte, Fin.cons_zero]
      refine congrArg (aInfinityTaylor 𝒜 p) (funext fun k ↦ ?_)
      have hsb : shiftBlock p q a ⟨a.1 + k.1, by have := a.isLt; omega⟩ = Fin.castAdd q k := by
        simp only [shiftBlock, Equiv.coe_fn_mk, not_lt.mpr (Nat.le_add_right a.1 k.1),
          show a.1 + k.1 < a.1 + p by omega, ↓reduceDIte]
        exact Fin.ext (by simp)
      simp only [ρ, Equiv.Perm.mul_apply, hsb, embedRight_castAdd, embedLeft_castAdd]
    · rw [insertZero_gt a j hj1 hj2, liftSucc_succ, Fin.cons_succ]
      have hsb : shiftBlock p q a ⟨j.1 + p - 1, by have := j.isLt; omega⟩ =
          Fin.natAdd p ⟨j.1 - 1, by have := j.isLt; omega⟩ := by
        simp only [shiftBlock, Equiv.coe_fn_mk, show ¬(j.1 + p - 1 < a.1) by omega,
          show ¬(j.1 + p - 1 < a.1 + p) by omega, ↓reduceDIte]
        exact Fin.ext (by simp; omega)
      simp only [hj1, hj2, ↓reduceIte, ρ, Equiv.Perm.mul_apply, hsb,
        embedRight_natAdd, embedLeft_natAdd]

end PrivateBarJacobiHelpers

/-- **Lada–Markl symmetrization**: given any $A_\infty$-algebra `𝒜 : TauCeti.AInfinityAlgebra R A`,
the graded symmetrization of its bar Taylor brackets on `𝒜.grading.shift 1` forms an all-arity
shifted $L_\infty$-algebra. -/
noncomputable def ShiftedLInfinityAlgebra.ofAInfinity {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) : ShiftedLInfinityAlgebra R A where
  grading := 𝒜.grading.shift 1
  b n := gradedSymmetrize (𝒜.grading.shift 1) (aInfinityTaylor 𝒜 n)
  b_zero := by
    refine (InternalGrading.multilinearMap_ext (fun _ ↦ 𝒜.grading.shift 1)) fun d x hx ↦ ?_
    rw [gradedSymmetrize_apply_of_mem _ _ hx]
    simp
  b_degree n hn := isHomogeneous_gradedSymmetrize (isHomogeneous_aInfinityTaylor 𝒜 hn)
  b_symm n := isGradedSymmetric_gradedSymmetrize (𝒜.grading.shift 1) (aInfinityTaylor 𝒜 n)
  gen_jacobi n hn d x hx := by
    classical
    -- Step 1: Sum `aInfinityTaylor_bar_sq` over `ρ ∈ S_n` weighted by `koszulSign d ρ`.
    have hbar :
        (∑ ρ : Equiv.Perm (Fin n), koszulSign d ρ •
          ∑ p ∈ Finset.Icc 1 n,
            if hp : 1 ≤ p ∧ p ≤ n then
              ∑ a : Fin (n - p + 1), barSpliceTerm 𝒜 hp.1 hp.2 (d ∘ ρ) (x ∘ ρ) a
            else 0) = 0 :=
      Finset.sum_eq_zero fun ρ _ ↦ by
        rw [aInfinityTaylor_bar_sq 𝒜 hn (d ∘ ρ) (x ∘ ρ) (fun i ↦ hx (ρ i)), smul_zero]
    rw [← hbar, unshuffleEval_def]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hp1, hpn⟩ := Finset.mem_Icc.mp hp
    simp only [hp1, hpn, and_self, ↓reduceDIte, Finset.smul_sum]
    rw [unshuffleTerm_def]
    set q := n - p
    let e : Fin (p + q) ≃ Fin n := finCongr (Nat.add_sub_of_le hpn)
    set d' := d ∘ e
    set x' := x ∘ e
    have hx' : ∀ i : Fin (p + q), x' i ∈ (𝒜.grading.shift 1).piece (d' i) := fun i ↦ hx (e i)
    -- Step 2: Reindex the bar-splice side along `e` and expand the symmetrized unshuffle side.
    rw [barSplice_perm_sum_eq 𝒜 hp1 hpn d x, unshuffleTerm_gradedSymmetrize_eq 𝒜 hp1 d' x' hx']
    -- Step 3: Biject `((σ, α, γ))` with `ρ = (σ * embedLeft α * embedRight γ) * shiftBlock a`.
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp ((unshuffleFactorEquiv p q).trans (Equiv.mulRight (shiftBlock p q a)))]
    refine Finset.sum_congr rfl fun ⟨⟨σ, hσ⟩, α, γ⟩ _ ↦ ?_
    have hρ : ((unshuffleFactorEquiv p q).trans (Equiv.mulRight (shiftBlock p q a)))
        (⟨σ, hσ⟩, α, γ) = (σ * embedLeft p q α * embedRight p q γ) * shiftBlock p q a := rfl
    rw [hρ]
    change _ =
      (koszulSign d' ((σ * embedLeft p q α * embedRight p q γ) * shiftBlock p q a) * _) • _
    -- Step 4: Match Koszul signs and Taylor arguments term by term.
    rw [koszulSign_unshuffleFactor_eq d' σ α γ a,
      aInfinityTaylor_unshuffleFactor_eq 𝒜 hp1 x' σ α γ a]

/-- The grading of `ofAInfinity 𝒜` is `𝒜.grading.shift 1`. -/
@[simp]
theorem ShiftedLInfinityAlgebra.ofAInfinity_grading {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) :
    (ShiftedLInfinityAlgebra.ofAInfinity 𝒜).grading = 𝒜.grading.shift 1 := by rfl

/-- The `n`-ary bracket of `ofAInfinity 𝒜` is the graded symmetrization of `aInfinityTaylor 𝒜 n`. -/
@[simp]
theorem ShiftedLInfinityAlgebra.ofAInfinity_b {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) (n : ℕ) :
    (ShiftedLInfinityAlgebra.ofAInfinity 𝒜).b n =
      gradedSymmetrize (𝒜.grading.shift 1) (aInfinityTaylor 𝒜 n) := by rfl

/-- The linear differential of `ofAInfinity 𝒜` coincides with `𝒜.differential`. -/
@[simp]
theorem ShiftedLInfinityAlgebra.ofAInfinity_differential {A : Type*} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) :
    (ShiftedLInfinityAlgebra.ofAInfinity 𝒜).differential = 𝒜.differential := by
  refine (𝒜.grading.shift 1).linearMap_ext fun p x hx ↦ ?_
  simp only [ShiftedLInfinityAlgebra.differential_apply, AInfinityAlgebra.differential_apply]
  change gradedSymmetrize (𝒜.grading.shift 1) (aInfinityTaylor 𝒜 1) ![x] = 𝒜.m 1 ![x]
  rw [gradedSymmetrize_apply_of_mem _ _ (d := ![p]) (fun i ↦ by fin_cases i; exact hx),
    show (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} from by
      ext σ; simp [Subsingleton.elim σ 1],
    Finset.sum_singleton, koszulSign_one, one_smul]
  change aInfinityTaylor 𝒜 1 ![x] = 𝒜.m 1 ![x]
  rw [aInfinityTaylor_apply_pos 𝒜 (by decide), ← 𝒜.taylor_ofLetter x,
    ReducedTensorWords.ofLetter_eq_of_tprod]
  congr 3
  ext i
  fin_cases i
  rfl

section Transfer

variable {A H : Type*} [AddCommGroup A] [Module R A] [AddCommGroup H] [Module R H]
  (𝒜 : AInfinityAlgebra R A) {GH : InternalGrading R H ℤ} {dH : Module.End R H}
  (c : LinearSpecialContraction 𝒜.differential dH)
  (hh : TauCeti.LinearMap.IsHomogeneous c.homotopy 𝒜.grading.piece 𝒜.grading.piece (-1))
  (hincl : TauCeti.LinearMap.IsHomogeneous c.incl GH.piece 𝒜.grading.piece 0)
  (hproj : TauCeti.LinearMap.IsHomogeneous c.proj 𝒜.grading.piece GH.piece 0)

/-- **Homotopy Transfer for $A_\infty$-induced $L_\infty$-algebras**: applying Lada–Markl
symmetrization to `𝒜.transfer c hh hincl hproj` yields a transferred shifted $L_\infty$-algebra
on any contraction target `(H, GH, dH)`. -/
noncomputable def ShiftedLInfinityAlgebra.ofAInfinityTransfer : ShiftedLInfinityAlgebra R H :=
  ShiftedLInfinityAlgebra.ofAInfinity (𝒜.transfer c hh hincl hproj)

/-- Definitional characterization of `ofAInfinityTransfer` as `ofAInfinity` of the transferred
$A_\infty$-algebra. -/
theorem ShiftedLInfinityAlgebra.ofAInfinityTransfer_def :
    ShiftedLInfinityAlgebra.ofAInfinityTransfer 𝒜 c hh hincl hproj =
      ShiftedLInfinityAlgebra.ofAInfinity (𝒜.transfer c hh hincl hproj) := by
  rw [ShiftedLInfinityAlgebra.ofAInfinityTransfer]

/-- The `n`-ary bracket of `ofAInfinityTransfer` is the graded symmetrization of the transferred
$A_\infty$ Taylor map. -/
@[simp]
theorem ShiftedLInfinityAlgebra.ofAInfinityTransfer_b (n : ℕ) :
    (ShiftedLInfinityAlgebra.ofAInfinityTransfer 𝒜 c hh hincl hproj).b n =
      gradedSymmetrize (GH.shift 1) (aInfinityTaylor (𝒜.transfer c hh hincl hproj) n) := by
  rw [ShiftedLInfinityAlgebra.ofAInfinityTransfer_def, ShiftedLInfinityAlgebra.ofAInfinity_b,
    𝒜.transfer_grading]

/-- The transferred shifted $L_\infty$-algebra carries the shifted target grading `GH.shift 1`. -/
@[simp]
theorem ShiftedLInfinityAlgebra.ofAInfinityTransfer_grading :
    (ShiftedLInfinityAlgebra.ofAInfinityTransfer 𝒜 c hh hincl hproj).grading = GH.shift 1 := by
  rw [ShiftedLInfinityAlgebra.ofAInfinityTransfer, ShiftedLInfinityAlgebra.ofAInfinity_grading,
    𝒜.transfer_grading]

/-- The linear differential of the transferred shifted $L_\infty$-algebra is `dH`. -/
@[simp]
theorem ShiftedLInfinityAlgebra.ofAInfinityTransfer_differential :
    (ShiftedLInfinityAlgebra.ofAInfinityTransfer 𝒜 c hh hincl hproj).differential = dH := by
  rw [ShiftedLInfinityAlgebra.ofAInfinityTransfer, ShiftedLInfinityAlgebra.ofAInfinity_differential,
    𝒜.differential_transfer]

end Transfer

end LadaMarkl

end PaperLib.Algebra.DifferentialGraded
