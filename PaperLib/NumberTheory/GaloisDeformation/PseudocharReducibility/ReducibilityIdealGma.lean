/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility.TaylorPseudochar
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bellaïche–Chenevier Generalized Matrix Algebras, Reducibility Ideals, and Ribet Extensions

Generalized Matrix Algebras (GMAs) over commutative rings, total reducibility ideals, the Exact
Reducibility Ideal Theorem, and the Bellaïche–Chenevier / Ribet non-split `1`-cocycle extension
construction, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. General `r × r` GMAs (`GenMatrixAlg`, `GmaElem`), central trace, `I_tot`, algebra-level theorem.
2. Canonical `r × r` Iwahori GMA (`iwahoriGma`), `I_tot = (p)`, matrix map & `TaylorPseudochar`.
3. Explicit `2 × 2` GMAs (`GmaTwo`, `GmaTwoElem`), determinant, Cayley–Hamilton, `S_3(Tr) = 0`.
4. Exact Reducibility Ideal Theorem (algebra level & spanning representation level).
5. Bellaïche–Chenevier / Ribet `1`-cocycle & non-coboundary theorems (idempotent & diagonalized).
6. Concrete realizations & sharp counterexamples over `ℤ/9ℤ`, `ℤ/25ℤ`, `ℤ`, and `ℤ/3ℤ`.

## References
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324**, SMF (2009), Ch. 1 §§1.3–1.5, ISBN 978-2-85629-264-8.
* K. A. Ribet, *A modular construction of unramified p-extensions of Q(mu_p)*,
  Invent. Math. **34** (1976), no. 3, 151–162, DOI 10.1007/BF01403065.
* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. **63** (1991), no. 2, 281–332, DOI 10.1215/S0012-7094-91-06312-X.
-/

public section
open scoped BigOperators
namespace PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility
universe u v w

/-! ### 1. General `r × r` Generalized Matrix Algebras (`GenMatrixAlg`) -/
section GeneralGma
/-- A **Generalized Matrix Algebra (GMA)** over a commutative ring `R` indexed by `ι`
(Bellaïche–Chenevier 2009, Ch. 1 §1.3): `R`-modules `A i j` with diagonal identifications
`A i i ≃ₗ[R] R` and associative `R`-bilinear pairings `mul i j k : A i j →ₗ[R] A j k →ₗ[R] A i k`
obeying diagonal unit laws and trace symmetry. -/
structure GenMatrixAlg (R : Type u) [CommRing R] (ι : Type v) (A : ι → ι → Type w)
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)] where
  /-- Canonical `R`-linear identification `A_{i,i} ≃ₗ[R] R` of each diagonal block. -/
  diagEquiv : ∀ i, A i i ≃ₗ[R] R
  /-- Bilinear multiplication pairings `φ_{i,j,k} : A_{i,j} →ₗ[R] A_{j,k} →ₗ[R] A_{i,k}`. -/
  mul : ∀ i j k, A i j →ₗ[R] A j k →ₗ[R] A i k
  /-- Associativity of the bilinear pairings. -/
  mul_assoc' : ∀ i j k l (x : A i j) (y : A j k) (z : A k l),
    mul i k l (mul i j k x y) z = mul i j l x (mul j k l y z)
  /-- Left unit law along diagonal blocks. -/
  mul_diag_left : ∀ i j (x : A i i) (y : A i j), mul i i j x y = diagEquiv i x • y
  /-- Right unit law along diagonal blocks. -/
  mul_diag_right : ∀ i j (x : A i j) (y : A j j), mul i j j x y = diagEquiv j y • x
  /-- Trace symmetry: `φ_{i,j,i}(x, y) = φ_{j,i,j}(y, x)` after identifying diagonal blocks. -/
  trace_symm : ∀ i j (x : A i j) (y : A j i),
    diagEquiv i (mul i j i x y) = diagEquiv j (mul j i j y x)
/-- Elements of a general `r × r` Generalized Matrix Algebra `G`. -/
structure GmaElem {R : Type u} [CommRing R] {ι : Type v} {A : ι → ι → Type w}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)] (G : GenMatrixAlg R ι A) where
  /-- Matrix of block entries `a_{i,j} ∈ A i j`. -/
  entry : ∀ i j : ι, A i j
/-- Extensionality for `GmaElem`. -/
@[ext] theorem GmaElem.ext {R : Type u} [CommRing R] {ι : Type v} {A : ι → ι → Type w}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)] {G : GenMatrixAlg R ι A}
    {x y : GmaElem G} (h : ∀ i j, x.entry i j = y.entry i j) : x = y := by
  cases x; cases y; congr; funext i j; exact h i j
variable {R : Type u} [CommRing R] {ι : Type v} {A : ι → ι → Type w}
  [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)] {G : GenMatrixAlg R ι A}
/-- Additive commutative group structure on `GmaElem G`. -/
instance instAddCommGroupGmaElem : AddCommGroup (GmaElem G) where
  zero := ⟨fun _ _ ↦ 0⟩
  add x y := ⟨fun i j ↦ x.entry i j + y.entry i j⟩
  neg x := ⟨fun i j ↦ -x.entry i j⟩
  sub x y := ⟨fun i j ↦ x.entry i j - y.entry i j⟩
  nsmul n x := ⟨fun i j ↦ n • x.entry i j⟩
  zsmul n x := ⟨fun i j ↦ n • x.entry i j⟩
  add_assoc _ _ _ := GmaElem.ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := GmaElem.ext fun _ _ ↦ zero_add _
  add_zero _ := GmaElem.ext fun _ _ ↦ add_zero _
  add_comm _ _ := GmaElem.ext fun _ _ ↦ add_comm _ _
  neg_add_cancel _ := GmaElem.ext fun _ _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := GmaElem.ext fun _ _ ↦ sub_eq_add_neg _ _
  nsmul_zero _ := GmaElem.ext fun _ _ ↦ zero_nsmul _
  nsmul_succ n _ := GmaElem.ext fun _ _ ↦ succ_nsmul _ _
  zsmul_zero' _ := GmaElem.ext fun _ _ ↦ zero_zsmul _
  zsmul_succ' n _ := GmaElem.ext fun _ _ ↦ by
    change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n _ := GmaElem.ext fun _ _ ↦ by
    change Int.negSucc n • _ = -((n.succ : ℤ) • _); rw [negSucc_zsmul, natCast_zsmul]
/-- `R`-module structure on `GmaElem G`. -/
instance instModuleGmaElem : Module R (GmaElem G) where
  smul r x := ⟨fun i j ↦ r • x.entry i j⟩
  one_smul _ := GmaElem.ext fun _ _ ↦ one_smul R _
  mul_smul r s _ := GmaElem.ext fun _ _ ↦ mul_smul r s _
  smul_zero r := GmaElem.ext fun _ _ ↦ smul_zero r
  smul_add r _ _ := GmaElem.ext fun _ _ ↦ smul_add r _ _
  add_smul r s _ := GmaElem.ext fun _ _ ↦ add_smul r s _
  zero_smul _ := GmaElem.ext fun _ _ ↦ zero_smul R _
/-- Entry formula for the zero element of `GmaElem G`. -/
@[simp] theorem GmaElem.zero_entry (i j : ι) : (0 : GmaElem G).entry i j = 0 := rfl
/-- Entry formula for a sum in `GmaElem G`. -/
@[simp] theorem GmaElem.add_entry (x y : GmaElem G) (i j : ι) :
    (x + y).entry i j = x.entry i j + y.entry i j := rfl
/-- Entry formula for a scalar multiple in `GmaElem G`. -/
@[simp] theorem GmaElem.smul_entry (r : R) (x : GmaElem G) (i j : ι) :
    (r • x).entry i j = r • x.entry i j := rfl
/-- Associative unital ring structure on `GmaElem G` for finite index sets `ι`. -/
instance instRingGmaElem [Fintype ι] [DecidableEq ι] : Ring (GmaElem G) where
  one := ⟨fun i j ↦ if h : i = j then h ▸ (G.diagEquiv i).symm 1 else 0⟩
  mul x y := ⟨fun i j ↦ ∑ k : ι, G.mul i k j (x.entry i k) (y.entry k j)⟩
  mul_assoc x y z := GmaElem.ext fun i j ↦ by
    change ∑ l : ι, G.mul i l j (∑ k : ι, G.mul i k l (x.entry i k) (y.entry k l)) (z.entry l j) =
      ∑ k : ι, G.mul i k j (x.entry i k) (∑ l : ι, G.mul k l j (y.entry k l) (z.entry l j))
    simp only [map_sum, LinearMap.sum_apply, G.mul_assoc']; exact Finset.sum_comm
  zero_mul x := GmaElem.ext fun i j ↦ by
    change ∑ k : ι, G.mul i k j ((0 : GmaElem G).entry i k) (x.entry k j) = _; simp
  mul_zero x := GmaElem.ext fun i j ↦ by
    change ∑ k : ι, G.mul i k j (x.entry i k) ((0 : GmaElem G).entry k j) = _; simp
  left_distrib x y z := GmaElem.ext fun i j ↦ by
    rw [GmaElem.add_entry]; change ∑ k : ι, G.mul i k j (x.entry i k) ((y + z).entry k j) = _
    simp only [GmaElem.add_entry, map_add, Finset.sum_add_distrib]; rfl
  right_distrib x y z := GmaElem.ext fun i j ↦ by
    rw [GmaElem.add_entry]; change ∑ k : ι, G.mul i k j ((x + y).entry i k) (z.entry k j) = _
    simp only [GmaElem.add_entry, map_add, LinearMap.add_apply, Finset.sum_add_distrib]; rfl
  one_mul x := GmaElem.ext fun i j ↦ by
    change ∑ k : ι, G.mul i k j
      (if h : i = k then h ▸ (G.diagEquiv i).symm 1 else 0) (x.entry k j) = x.entry i j
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceDIte, G.mul_diag_left, LinearEquiv.apply_symm_apply, one_smul]
  mul_one x := GmaElem.ext fun i j ↦ by
    change ∑ k : ι, G.mul i k j (x.entry i k)
      (if h : k = j then h ▸ (G.diagEquiv k).symm 1 else 0) = x.entry i j
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceDIte, G.mul_diag_right, LinearEquiv.apply_symm_apply, one_smul]
  natCast n := ⟨fun i j ↦ if h : i = j then h ▸ (G.diagEquiv i).symm (n : R) else 0⟩
  natCast_zero := GmaElem.ext fun i j ↦ by
    dsimp only; split_ifs with h <;> first | (subst h; simp) | rfl
  natCast_succ n := GmaElem.ext fun i j ↦ by
    rw [GmaElem.add_entry]; dsimp only [Nat.cast, OfNat.ofNat, One.one]
    split_ifs with h <;> first | (subst h; simp; rfl) | (simp; rfl)
  intCast z := ⟨fun i j ↦ if h : i = j then h ▸ (G.diagEquiv i).symm (z : R) else 0⟩
  intCast_ofNat n := GmaElem.ext fun i j ↦ by
    dsimp only [Nat.cast]; split_ifs with h <;> first | (subst h; simp) | rfl
  intCast_negSucc n := GmaElem.ext fun i j ↦ by
    have hneg : ∀ x : GmaElem G, (-x).entry i j = -x.entry i j := fun _ ↦ rfl
    rw [hneg]; dsimp only [Nat.cast]; split_ifs with h <;> first | (subst h; simp) | simp
/-- Entry formula for the identity element of `GmaElem G`. -/
@[simp] theorem GmaElem.one_entry [Fintype ι] [DecidableEq ι] (i j : ι) :
    (1 : GmaElem G).entry i j = if h : i = j then h ▸ (G.diagEquiv i).symm 1 else 0 := rfl
/-- Entry formula for a product in `GmaElem G`. -/
@[simp] theorem GmaElem.mul_entry [Fintype ι] [DecidableEq ι] (x y : GmaElem G) (i j : ι) :
    (x * y).entry i j = ∑ k : ι, G.mul i k j (x.entry i k) (y.entry k j) := rfl
/-- `R`-algebra structure on `GmaElem G`. -/
instance instAlgebraGmaElem [Fintype ι] [DecidableEq ι] : Algebra R (GmaElem G) where
  algebraMap :=
    { toFun := fun r ↦ ⟨fun i j ↦ if h : i = j then h ▸ (G.diagEquiv i).symm r else 0⟩
      map_one' := GmaElem.ext fun _ _ ↦ rfl
      map_mul' := fun r s ↦ GmaElem.ext fun i j ↦ by
        rw [GmaElem.mul_entry]; dsimp only
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceDIte, G.mul_diag_left, LinearEquiv.apply_symm_apply,
            ← map_smul, smul_eq_mul]
        · simp [hij]
      map_zero' := GmaElem.ext fun i j ↦ by
        rw [GmaElem.zero_entry]; dsimp only; split_ifs with h <;> first | (subst h; simp) | rfl
      map_add' := fun r s ↦ GmaElem.ext fun i j ↦ by
        rw [GmaElem.add_entry]; dsimp only; split_ifs with h <;> first | (subst h; simp) | simp }
  commutes' r x := GmaElem.ext fun i j ↦ by
    rw [GmaElem.mul_entry, GmaElem.mul_entry,
      Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [G.mul_diag_left, G.mul_diag_right]
  smul_def' r x := GmaElem.ext fun i j ↦ by
    rw [GmaElem.smul_entry, GmaElem.mul_entry,
      Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [G.mul_diag_left]
/-- Entry formula for `algebraMap R (GmaElem G) r`. -/
@[simp] theorem GmaElem.algebraMap_entry [Fintype ι] [DecidableEq ι] (r : R) (i j : ι) :
    (algebraMap R (GmaElem G) r).entry i j =
      if h : i = j then h ▸ (G.diagEquiv i).symm r else 0 := rfl
/-- Single-block element supported at `(i, j)` with entry `x : A i j`. -/
@[expose] def GenMatrixAlg.single [DecidableEq ι] (G : GenMatrixAlg R ι A) (i j : ι) (x : A i j) :
    GmaElem G :=
  ⟨fun p q ↦ if hi : i = p then if hj : j = q then hi ▸ hj ▸ x else 0 else 0⟩
/-- Orthogonal diagonal idempotent `e_i` of a general GMA. -/
@[expose] def GenMatrixAlg.idemp [DecidableEq ι] (G : GenMatrixAlg R ι A) (i : ι) : GmaElem G :=
  G.single i i ((G.diagEquiv i).symm 1)
/-- Multiplication of single-block elements in a general GMA. -/
theorem GenMatrixAlg.single_mul_single [Fintype ι] [DecidableEq ι] (G : GenMatrixAlg R ι A)
    (i j j' k : ι) (x : A i j) (y : A j' k) :
    G.single i j x * G.single j' k y =
      if h : j = j' then G.single i k (G.mul i j k x (h ▸ y)) else 0 := by
  ext p q; rw [GmaElem.mul_entry]; dsimp only [GenMatrixAlg.single]
  by_cases hjj : j = j'
  · subst hjj; simp only [↓reduceDIte]
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Ne.symm hlj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hip : i = p
    · subst hip; by_cases hkq : k = q
      · subst hkq; simp
      · simp [hkq]
    · simp [hip]
  · simp only [hjj, ↓reduceDIte, GmaElem.zero_entry]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hjl : j = l
    · subst hjl; simp [Ne.symm hjj]
    · simp [hjl]
/-- Left action of `G.idemp i` on `G.single i j x`. -/
theorem GenMatrixAlg.idemp_mul_single [Fintype ι] [DecidableEq ι] (G : GenMatrixAlg R ι A)
    (i j : ι) (x : A i j) : G.idemp i * G.single i j x = G.single i j x := by
  unfold GenMatrixAlg.idemp; rw [G.single_mul_single]
  simp only [↓reduceDIte, G.mul_diag_left, LinearEquiv.apply_symm_apply, one_smul]
/-- Right action of `G.idemp i` on an off-diagonal block `G.single i j x` (`i ≠ j`) vanishes. -/
theorem GenMatrixAlg.single_mul_idemp_of_ne [Fintype ι] [DecidableEq ι] (G : GenMatrixAlg R ι A)
    {i j : ι} (hij : i ≠ j) (x : A i j) : G.single i j x * G.idemp i = 0 := by
  unfold GenMatrixAlg.idemp; rw [G.single_mul_single]; simp [Ne.symm hij]
/-- Canonical trace functional `Tr(a) = ∑ i, diagEquiv i (a_{i,i})` on a general GMA. -/
@[expose] def GenMatrixAlg.trace [Fintype ι] (G : GenMatrixAlg R ι A) (a : GmaElem G) : R :=
  ∑ i : ι, G.diagEquiv i (a.entry i i)
/-- Normalization of the general GMA trace: `G.trace 1 = Fintype.card ι`. -/
@[simp] theorem GenMatrixAlg.trace_one [Fintype ι] [DecidableEq ι] (G : GenMatrixAlg R ι A) :
    G.trace 1 = (Fintype.card ι : R) := by unfold GenMatrixAlg.trace; simp
/-- Centrality of the general GMA trace: `G.trace (a * b) = G.trace (b * a)`. -/
theorem GenMatrixAlg.trace_mul_comm [Fintype ι] [DecidableEq ι] (G : GenMatrixAlg R ι A)
    (a b : GmaElem G) : G.trace (a * b) = G.trace (b * a) := by
  unfold GenMatrixAlg.trace; simp only [GmaElem.mul_entry, map_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ G.trace_symm i k _ _
/-- **Total reducibility ideal** `I_tot` of a general `r × r` GMA `G`: ideal generated by all
off-diagonal products `φ_{i,j,i}(x, y)` (`i ≠ j`) (Bellaïche–Chenevier 2009, Ch. 1 §1.5). -/
@[expose] def GenMatrixAlg.totalReducibilityIdeal (G : GenMatrixAlg R ι A) : Ideal R :=
  Ideal.span { r : R | ∃ (i j : ι) (_ : i ≠ j) (x : A i j) (y : A j i),
    G.diagEquiv i (G.mul i j i x y) = r }
/-- Every off-diagonal product `φ_{i,j,i}(x, y)` (`i ≠ j`) lies in `G.totalReducibilityIdeal`. -/
theorem GenMatrixAlg.mem_totalReducibilityIdeal (G : GenMatrixAlg R ι A) {i j : ι} (hij : i ≠ j)
    (x : A i j) (y : A j i) : G.diagEquiv i (G.mul i j i x y) ∈ G.totalReducibilityIdeal :=
  Ideal.subset_span ⟨i, j, hij, x, y, rfl⟩
/-- Diagonal quotient `R`-algebra homomorphism `GmaElem G →ₐ[R] R ⧸ I` when `I_tot ≤ I`. -/
@[expose] def GenMatrixAlg.diagModHom [Fintype ι] [DecidableEq ι] (G : GenMatrixAlg R ι A)
    (I : Ideal R) (hI : G.totalReducibilityIdeal ≤ I) (i : ι) : GmaElem G →ₐ[R] R ⧸ I where
  toFun a := Ideal.Quotient.mk I (G.diagEquiv i (a.entry i i))
  map_one' := by simp
  map_mul' a b := by
    rw [GmaElem.mul_entry, map_sum, map_sum, Finset.sum_eq_single i
      (fun k _ hki ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        (hI (G.mem_totalReducibilityIdeal (Ne.symm hki) _ _)))
      (fun h ↦ absurd (Finset.mem_univ _) h), G.mul_diag_left, map_smul, smul_eq_mul, map_mul]
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' r := by rw [GmaElem.algebraMap_entry, Ideal.Quotient.algebraMap_eq]; simp
/-- Pointwise evaluation of `GenMatrixAlg.diagModHom`. -/
@[simp] theorem GenMatrixAlg.diagModHom_apply [Fintype ι] [DecidableEq ι] (G : GenMatrixAlg R ι A)
    (I : Ideal R) (hI : G.totalReducibilityIdeal ≤ I) (i : ι) (a : GmaElem G) :
    G.diagModHom I hI i a = Ideal.Quotient.mk I (G.diagEquiv i (a.entry i i)) := rfl
/-- Every `R`-algebra homomorphism from a general GMA into a commutative `R`-algebra annihilates
all off-diagonal single-block elements `G.single i j x` (`i ≠ j`). -/
theorem GenMatrixAlg.algHom_single_eq_zero_of_ne [Fintype ι] [DecidableEq ι] {S : Type*}
    [CommRing S] [Algebra R S] (G : GenMatrixAlg R ι A) (ψ : GmaElem G →ₐ[R] S) {i j : ι}
    (hij : i ≠ j) (x : A i j) : ψ (G.single i j x) = 0 := by
  calc ψ (G.single i j x) = ψ (G.idemp i * G.single i j x) := by rw [G.idemp_mul_single]
    _ = ψ (G.idemp i) * ψ (G.single i j x) := map_mul ψ _ _
    _ = ψ (G.single i j x) * ψ (G.idemp i) := mul_comm _ _
    _ = ψ (G.single i j x * G.idemp i) := (map_mul ψ _ _).symm
    _ = 0 := by rw [G.single_mul_idemp_of_ne hij, map_zero]
/-- **General `r × r` Exact Reducibility Ideal Theorem (algebra level)**:
`G.totalReducibilityIdeal ≤ I` if and only if the reduced trace `a ↦ mk I (G.trace a)` splits as
a finite sum of `R`-algebra homomorphisms `GmaElem G →ₐ[R] R ⧸ I`. -/
theorem GenMatrixAlg.totalReducibilityIdeal_le_iff_trace_splits [Fintype ι] [DecidableEq ι]
    (G : GenMatrixAlg R ι A) (I : Ideal R) :
    G.totalReducibilityIdeal ≤ I ↔
      ∃ (m : ℕ) (ψ : Fin m → (GmaElem G →ₐ[R] R ⧸ I)),
        ∀ a : GmaElem G, Ideal.Quotient.mk I (G.trace a) = ∑ k : Fin m, ψ k a := by
  constructor
  · intro hI; let e := Fintype.equivFin ι
    refine ⟨Fintype.card ι, fun k ↦ G.diagModHom I hI (e.symm k), fun a ↦ ?_⟩
    unfold GenMatrixAlg.trace; rw [map_sum, ← Equiv.sum_comp e.symm]
    simp only [GenMatrixAlg.diagModHom_apply]
  · rintro ⟨m, ψ, hsplit⟩; rw [GenMatrixAlg.totalReducibilityIdeal, Ideal.span_le]
    rintro r ⟨i, j, hij, x, y, rfl⟩; rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem]
    have htr : G.trace (G.single i j x * G.single j i y) = G.diagEquiv i (G.mul i j i x y) := by
      rw [G.single_mul_single]; simp only [↓reduceDIte, GenMatrixAlg.trace, GenMatrixAlg.single]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    rw [← htr, hsplit]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [map_mul, G.algHom_single_eq_zero_of_ne (ψ k) hij x, zero_mul]
end GeneralGma

/-! ### 2. Canonical `r × r` Iwahori GMA and Trace-Preserving Matrix Embedding -/
section IwahoriGma
/-- Iwahori cocycle exponent `e(i, j, k) = δ(i, j) + δ(j, k) - δ(i, k) ∈ {0, 1}`, where
`δ(a, b) = 1` if `b < a` and `0` otherwise. -/
@[expose] def iwahoriExp {r : ℕ} (i j k : Fin r) : ℕ :=
  (if j < i then 1 else 0) + (if k < j then 1 else 0) - (if k < i then 1 else 0)
private theorem iwahoriExp_assoc {r : ℕ} (i j k l : Fin r) :
    iwahoriExp i j k + iwahoriExp i k l = iwahoriExp i j l + iwahoriExp j k l := by
  unfold iwahoriExp
  by_cases h1 : j < i <;> by_cases h2 : k < j <;> by_cases h3 : k < i <;>
    by_cases h4 : l < k <;> by_cases h5 : l < j <;> by_cases h6 : l < i <;>
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte] <;> omega
/-- Canonical `r × r` Iwahori Generalized Matrix Algebra over `R` with parameter `p : R`,
having blocks `A_{i,j} = R` and pairings `φ_{i,j,k}(x, y) = p ^ iwahoriExp i j k * x * y`. -/
@[expose] def iwahoriGma (R : Type*) [CommRing R] (r : ℕ) (p : R) :
    GenMatrixAlg R (Fin r) (fun _ _ ↦ R) where
  diagEquiv _ := LinearEquiv.refl R R
  mul i j k := LinearMap.mk₂ R (fun x y ↦ p ^ iwahoriExp i j k * x * y)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp only [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp only [smul_eq_mul]; ring)
  mul_assoc' i j k l x y z := by
    simp only [LinearMap.mk₂_apply]
    calc p ^ iwahoriExp i k l * (p ^ iwahoriExp i j k * x * y) * z
        = p ^ (iwahoriExp i j k + iwahoriExp i k l) * (x * y * z) := by rw [pow_add]; ring
      _ = p ^ (iwahoriExp i j l + iwahoriExp j k l) * (x * y * z) := by rw [iwahoriExp_assoc]
      _ = p ^ iwahoriExp i j l * x * (p ^ iwahoriExp j k l * y * z) := by rw [pow_add]; ring
  mul_diag_left i j x y := by
    have h : iwahoriExp i i j = 0 := by unfold iwahoriExp; by_cases hlt : j < i <;> simp [hlt]
    simp [h]
  mul_diag_right i j x y := by
    have h : iwahoriExp i j j = 0 := by unfold iwahoriExp; by_cases hlt : j < i <;> simp [hlt]
    simp [h, mul_comm]
  trace_symm i j x y := by
    have h : iwahoriExp i j i = iwahoriExp j i j := by
      unfold iwahoriExp; by_cases h1 : j < i <;> by_cases h2 : i < j <;> simp [h1, h2]
    simp only [LinearEquiv.refl_apply, LinearMap.mk₂_apply, h]; ring
/-- Scalar entry extraction `a.entry i j : R` for an element of `iwahoriGma R r p`. -/
@[expose] def iwahoriEntry {R : Type*} [CommRing R] {r : ℕ} {p : R}
    (a : GmaElem (iwahoriGma R r p)) (i j : Fin r) : R := a.entry i j
/-- For every `r ≥ 2`, the total reducibility ideal of `iwahoriGma R r p` is exactly `(p)`. -/
theorem iwahoriGma_totalReducibilityIdeal {R : Type*} [CommRing R] {r : ℕ} (hr : 2 ≤ r) (p : R) :
    (iwahoriGma R r p).totalReducibilityIdeal = Ideal.span {p} := by
  apply le_antisymm
  · rw [GenMatrixAlg.totalReducibilityIdeal, Ideal.span_le]; rintro a ⟨i, j, hij, x, y, rfl⟩
    have hexp : iwahoriExp i j i = 1 := by
      unfold iwahoriExp; rcases lt_or_gt_of_ne hij with h | h <;> simp [h, not_lt.mpr (le_of_lt h)]
    let x' : R := x; let y' : R := y
    change p ^ iwahoriExp i j i * x' * y' ∈ Ideal.span {p}
    rw [hexp, pow_one, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton p))
  · rw [Ideal.span_singleton_le_iff_mem]
    let i₀ : Fin r := ⟨0, by omega⟩; let i₁ : Fin r := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hmem := (iwahoriGma R r p).mem_totalReducibilityIdeal hne (1 : R) (1 : R)
    have hexp : iwahoriExp i₀ i₁ i₀ = 1 := by
      unfold iwahoriExp; have h : i₀ < i₁ := Nat.zero_lt_one; simp [h, not_lt.mpr (le_of_lt h)]
    change p ^ iwahoriExp i₀ i₁ i₀ * (1 : R) * (1 : R) ∈
      (iwahoriGma R r p).totalReducibilityIdeal at hmem
    simpa [hexp] using hmem
/-- Trace-preserving `R`-algebra homomorphism `GmaElem (iwahoriGma R r p) →ₐ[R] M_r(R)` sending
`(i, j) ↦ p ^ (if j < i then 1 else 0) * a_{i,j}`. -/
@[expose] def iwahoriToMatrix (R : Type*) [CommRing R] (r : ℕ) (p : R) :
    GmaElem (iwahoriGma R r p) →ₐ[R] Matrix (Fin r) (Fin r) R where
  toFun a := Matrix.of fun i j ↦ p ^ (if j < i then 1 else 0) * iwahoriEntry a i j
  map_one' := by
    ext i j; simp only [Matrix.of_apply, iwahoriEntry, GmaElem.one_entry, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte, ↓reduceIte, lt_self_iff_false, pow_zero]; exact one_mul 1
    · simp only [hij, ↓reduceDIte, ↓reduceIte]; exact mul_zero _
  map_mul' a b := by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, iwahoriEntry, GmaElem.mul_entry]
    change p ^ (if j < i then 1 else 0) *
      (∑ k : Fin r, p ^ iwahoriExp i k j * iwahoriEntry a i k * iwahoriEntry b k j) = _
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : (if j < i then 1 else 0) + iwahoriExp i k j =
        (if k < i then 1 else 0) + (if j < k then 1 else 0) := by
      unfold iwahoriExp
      by_cases h1 : k < i <;> by_cases h2 : j < k <;> by_cases h3 : j < i <;>
        simp only [h1, h2, h3, ↓reduceIte]; omega
    calc p ^ (if j < i then 1 else 0) *
          (p ^ iwahoriExp i k j * iwahoriEntry a i k * iwahoriEntry b k j)
        = p ^ ((if j < i then 1 else 0) + iwahoriExp i k j) *
            (iwahoriEntry a i k * iwahoriEntry b k j) := by rw [pow_add]; ring
      _ = (p ^ (if k < i then 1 else 0) * iwahoriEntry a i k) *
            (p ^ (if j < k then 1 else 0) * iwahoriEntry b k j) := by rw [hexp, pow_add]; ring
  map_zero' := by ext i j; exact mul_zero _
  map_add' a b := by ext i j; exact mul_add _ (iwahoriEntry a i j) (iwahoriEntry b i j)
  commutes' s := by
    ext i j; rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    simp only [Matrix.of_apply, iwahoriEntry, GmaElem.algebraMap_entry]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte, ↓reduceIte, lt_self_iff_false, pow_zero]; exact one_mul s
    · simp only [hij, ↓reduceDIte, ↓reduceIte]; exact mul_zero _
/-- `iwahoriToMatrix` preserves the trace identically. -/
@[simp] theorem iwahoriToMatrix_trace {R : Type*} [CommRing R] (r : ℕ) (p : R)
    (a : GmaElem (iwahoriGma R r p)) :
    (iwahoriToMatrix R r p a).trace = (iwahoriGma R r p).trace a := by
  change ∑ i : Fin r, p ^ (if i < i then 1 else 0) * iwahoriEntry a i i = _
  simp [GenMatrixAlg.trace, iwahoriGma, iwahoriEntry]
/-- Any representation into `iwahoriGma R r p` has trace an `r`-dimensional Taylor pseudocharacter
(connecting general GMAs to `TaylorPseudochar`). -/
@[expose] def iwahoriTracePseudochar {G R : Type*} [Monoid G] [CommRing R] (r : ℕ) (p : R)
    (ρ : G →* GmaElem (iwahoriGma R r p)) : TaylorPseudochar G R r :=
  TaylorPseudochar.ofMatrixRep r ((iwahoriToMatrix R r p).toMonoidHom.comp ρ)
/-- Pointwise evaluation of `iwahoriTracePseudochar`. -/
@[simp] theorem iwahoriTracePseudochar_apply {G R : Type*} [Monoid G] [CommRing R] (r : ℕ) (p : R)
    (ρ : G →* GmaElem (iwahoriGma R r p)) (g : G) :
    iwahoriTracePseudochar r p ρ g = (iwahoriGma R r p).trace (ρ g) := by
  simp [iwahoriTracePseudochar]
end IwahoriGma
/-! ### 3. Explicit `2 × 2` Generalized Matrix Algebras and `2D` Taylor Pseudocharacters -/
section GmaTwoCore
/-- A **`2 × 2` Generalized Matrix Algebra** over a commutative ring `R` with off-diagonal
`R`-modules `B` (`A_{1,2}`) and `C` (`A_{2,1}`) and bilinear pairing `mul : B →ₗ[R] C →ₗ[R] R`
satisfying the Bellaïche–Chenevier associativity identities. -/
structure GmaTwo (R B C : Type*) [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] where
  /-- Off-diagonal pairing `φ : B ⊗_R C → R`. -/
  mul : B →ₗ[R] C →ₗ[R] R
  /-- Left associativity: `φ(b₁, c) • b₂ = φ(b₂, c) • b₁`. -/
  assoc_left : ∀ b₁ b₂ : B, ∀ c : C, mul b₁ c • b₂ = mul b₂ c • b₁
  /-- Right associativity: `φ(b, c₁) • c₂ = φ(b, c₂) • c₁`. -/
  assoc_right : ∀ b : B, ∀ c₁ c₂ : C, mul b c₁ • c₂ = mul b c₂ • c₁
/-- An element `[[a, b], [c, d]]` of a `2 × 2` GMA `A : GmaTwo R B C`. -/
structure GmaTwoElem {R B C : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (A : GmaTwo R B C) where
  /-- Upper-left diagonal entry `a ∈ R`. -/
  a : R
  /-- Upper-right off-diagonal entry `b ∈ B`. -/
  b : B
  /-- Lower-left off-diagonal entry `c ∈ C`. -/
  c : C
  /-- Lower-right diagonal entry `d ∈ R`. -/
  d : R
/-- Extensionality for `GmaTwoElem`. -/
@[ext] theorem GmaTwoElem.ext {R B C : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {A : GmaTwo R B C} {x y : GmaTwoElem A}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all
variable {R B C : Type*} [CommRing R] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] {A : GmaTwo R B C}
/-- Additive commutative group structure on `GmaTwoElem A`. -/
instance instAddCommGroupGmaTwoElem : AddCommGroup (GmaTwoElem A) where
  zero := ⟨0, 0, 0, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
  neg x := ⟨-x.a, -x.b, -x.c, -x.d⟩
  sub x y := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
  nsmul n x := ⟨n • x.a, n • x.b, n • x.c, n • x.d⟩
  zsmul n x := ⟨n • x.a, n • x.b, n • x.c, n • x.d⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by
    ext <;> (change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
             rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n _ := by
    ext <;> (change Int.negSucc n • _ = -((n.succ : ℤ) • _); rw [negSucc_zsmul, natCast_zsmul])
/-- `R`-module structure on `GmaTwoElem A`. -/
instance instModuleGmaTwoElem : Module R (GmaTwoElem A) where
  smul r x := ⟨r * x.a, r • x.b, r • x.c, r * x.d⟩
  one_smul _ := GmaTwoElem.ext (one_mul _) (one_smul R _) (one_smul R _) (one_mul _)
  mul_smul r s _ := GmaTwoElem.ext (mul_assoc _ _ _) (mul_smul r s _)
    (mul_smul r s _) (mul_assoc _ _ _)
  smul_zero r := GmaTwoElem.ext (mul_zero _) (smul_zero r) (smul_zero r) (mul_zero _)
  smul_add r _ _ := GmaTwoElem.ext (mul_add _ _ _) (smul_add r _ _) (smul_add r _ _) (mul_add _ _ _)
  add_smul r s _ := GmaTwoElem.ext (add_mul _ _ _) (add_smul r s _) (add_smul r s _) (add_mul _ _ _)
  zero_smul _ := GmaTwoElem.ext (zero_mul _) (zero_smul R _) (zero_smul R _) (zero_mul _)
/-- Explicit tuple formula for `0 : GmaTwoElem A`. -/
theorem GmaTwoElem.zero_def : (0 : GmaTwoElem A) = ⟨0, 0, 0, 0⟩ := rfl
/-- Explicit tuple formula for `x + y : GmaTwoElem A`. -/
theorem GmaTwoElem.add_def (x y : GmaTwoElem A) :
    x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := rfl
/-- Explicit tuple formula for `r • x : GmaTwoElem A`. -/
theorem GmaTwoElem.smul_def (r : R) (x : GmaTwoElem A) :
    r • x = ⟨r * x.a, r • x.b, r • x.c, r * x.d⟩ := rfl
/-- Upper-left entry of `0 : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.zero_a : (0 : GmaTwoElem A).a = 0 := rfl
/-- Upper-right entry of `0 : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.zero_b : (0 : GmaTwoElem A).b = 0 := rfl
/-- Lower-left entry of `0 : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.zero_c : (0 : GmaTwoElem A).c = 0 := rfl
/-- Lower-right entry of `0 : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.zero_d : (0 : GmaTwoElem A).d = 0 := rfl
/-- Upper-left entry of `x + y : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.add_a (x y : GmaTwoElem A) : (x + y).a = x.a + y.a := rfl
/-- Upper-right entry of `x + y : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.add_b (x y : GmaTwoElem A) : (x + y).b = x.b + y.b := rfl
/-- Lower-left entry of `x + y : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.add_c (x y : GmaTwoElem A) : (x + y).c = x.c + y.c := rfl
/-- Lower-right entry of `x + y : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.add_d (x y : GmaTwoElem A) : (x + y).d = x.d + y.d := rfl
/-- Upper-left entry of `r • x : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.smul_a (r : R) (x : GmaTwoElem A) : (r • x).a = r * x.a := rfl
/-- Upper-right entry of `r • x : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.smul_b (r : R) (x : GmaTwoElem A) : (r • x).b = r • x.b := rfl
/-- Lower-left entry of `r • x : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.smul_c (r : R) (x : GmaTwoElem A) : (r • x).c = r • x.c := rfl
/-- Lower-right entry of `r • x : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.smul_d (r : R) (x : GmaTwoElem A) : (r • x).d = r * x.d := rfl
/-- Associative unital ring structure on `GmaTwoElem A`. -/
instance instRingGmaTwoElem : Ring (GmaTwoElem A) where
  one := ⟨1, 0, 0, 1⟩
  mul x y :=
    ⟨x.a * y.a + A.mul x.b y.c, x.a • y.b + y.d • x.b,
     y.a • x.c + x.d • y.c, A.mul y.b x.c + x.d * y.d⟩
  mul_assoc x y z := GmaTwoElem.ext
    (by change (x.a * y.a + A.mul x.b y.c) * z.a + A.mul (x.a • y.b + y.d • x.b) z.c =
          x.a * (y.a * z.a + A.mul y.b z.c) + A.mul x.b (z.a • y.c + y.d • z.c)
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by change (x.a * y.a + A.mul x.b y.c) • z.b + z.d • (x.a • y.b + y.d • x.b) =
          x.a • (y.a • z.b + z.d • y.b) + (A.mul z.b y.c + y.d * z.d) • x.b
        simp only [add_smul, smul_add, mul_smul]
        rw [A.assoc_left x.b z.b y.c, smul_comm z.d x.a y.b, smul_comm z.d y.d x.b]; abel)
    (by change z.a • (y.a • x.c + x.d • y.c) + (A.mul y.b x.c + x.d * y.d) • z.c =
          (y.a * z.a + A.mul y.b z.c) • x.c + x.d • (z.a • y.c + y.d • z.c)
        simp only [add_smul, smul_add, mul_smul]
        rw [A.assoc_right y.b x.c z.c, smul_comm z.a y.a x.c, smul_comm z.a x.d y.c]; abel)
    (by change A.mul z.b (y.a • x.c + x.d • y.c) + (A.mul y.b x.c + x.d * y.d) * z.d =
          A.mul (y.a • z.b + z.d • y.b) x.c + x.d * (A.mul z.b y.c + y.d * z.d)
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
  zero_mul x := GmaTwoElem.ext (by change 0 * x.a + A.mul 0 x.c = 0; simp)
    (by change (0 : R) • x.b + x.d • (0 : B) = 0; simp)
    (by change x.a • (0 : C) + (0 : R) • x.c = 0; simp) (by change A.mul x.b 0 + 0 * x.d = 0; simp)
  mul_zero x := GmaTwoElem.ext (by change x.a * 0 + A.mul x.b 0 = 0; simp)
    (by change x.a • (0 : B) + (0 : R) • x.b = 0; simp)
    (by change (0 : R) • x.c + x.d • (0 : C) = 0; simp) (by change A.mul 0 x.c + x.d * 0 = 0; simp)
  one_mul x := GmaTwoElem.ext (by change 1 * x.a + A.mul 0 x.c = x.a; simp)
    (by change (1 : R) • x.b + x.d • (0 : B) = x.b; simp)
    (by change x.a • (0 : C) + (1 : R) • x.c = x.c; simp)
    (by change A.mul x.b 0 + 1 * x.d = x.d; simp)
  mul_one x := GmaTwoElem.ext (by change x.a * 1 + A.mul x.b 0 = x.a; simp)
    (by change x.a • (0 : B) + (1 : R) • x.b = x.b; simp)
    (by change (1 : R) • x.c + x.d • (0 : C) = x.c; simp)
    (by change A.mul 0 x.c + x.d * 1 = x.d; simp)
  left_distrib x y z := GmaTwoElem.ext
    (by change x.a * (y.a + z.a) + A.mul x.b (y.c + z.c) =
          (x.a * y.a + A.mul x.b y.c) + (x.a * z.a + A.mul x.b z.c); simp only [map_add]; ring)
    (by change x.a • (y.b + z.b) + (y.d + z.d) • x.b =
          (x.a • y.b + y.d • x.b) + (x.a • z.b + z.d • x.b); simp only [smul_add, add_smul]; abel)
    (by change (y.a + z.a) • x.c + x.d • (y.c + z.c) =
          (y.a • x.c + x.d • y.c) + (z.a • x.c + x.d • z.c); simp only [smul_add, add_smul]; abel)
    (by change A.mul (y.b + z.b) x.c + x.d * (y.d + z.d) =
          (A.mul y.b x.c + x.d * y.d) + (A.mul z.b x.c + x.d * z.d)
        simp only [map_add, LinearMap.add_apply]; ring)
  right_distrib x y z := GmaTwoElem.ext
    (by change (x.a + y.a) * z.a + A.mul (x.b + y.b) z.c =
          (x.a * z.a + A.mul x.b z.c) + (y.a * z.a + A.mul y.b z.c)
        simp only [map_add, LinearMap.add_apply]; ring)
    (by change (x.a + y.a) • z.b + z.d • (x.b + y.b) =
          (x.a • z.b + z.d • x.b) + (y.a • z.b + z.d • y.b); simp only [smul_add, add_smul]; abel)
    (by change z.a • (x.c + y.c) + (x.d + y.d) • z.c =
          (z.a • x.c + x.d • z.c) + (z.a • y.c + y.d • z.c); simp only [smul_add, add_smul]; abel)
    (by change A.mul z.b (x.c + y.c) + (x.d + y.d) * z.d =
          (A.mul z.b x.c + x.d * z.d) + (A.mul z.b y.c + y.d * z.d); simp only [map_add]; ring)
  natCast n := ⟨(n : R), 0, 0, (n : R)⟩
  natCast_zero := GmaTwoElem.ext Nat.cast_zero rfl rfl Nat.cast_zero
  natCast_succ n :=
    GmaTwoElem.ext (Nat.cast_succ n) (add_zero 0).symm (add_zero 0).symm (Nat.cast_succ n)
  intCast z := ⟨(z : R), 0, 0, (z : R)⟩
  intCast_ofNat n := GmaTwoElem.ext (Int.cast_natCast n) rfl rfl (Int.cast_natCast n)
  intCast_negSucc n :=
    GmaTwoElem.ext (Int.cast_negSucc n) neg_zero.symm neg_zero.symm (Int.cast_negSucc n)
/-- Explicit tuple formula for `1 : GmaTwoElem A`. -/
theorem GmaTwoElem.one_def : (1 : GmaTwoElem A) = ⟨1, 0, 0, 1⟩ := rfl
/-- Upper-left entry of `1 : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.one_a : (1 : GmaTwoElem A).a = 1 := rfl
/-- Upper-right entry of `1 : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.one_b : (1 : GmaTwoElem A).b = 0 := rfl
/-- Lower-left entry of `1 : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.one_c : (1 : GmaTwoElem A).c = 0 := rfl
/-- Lower-right entry of `1 : GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.one_d : (1 : GmaTwoElem A).d = 1 := rfl
/-- Upper-left entry of a product in `GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.mul_a (x y : GmaTwoElem A) :
    (x * y).a = x.a * y.a + A.mul x.b y.c := rfl
/-- Upper-right entry of a product in `GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.mul_b (x y : GmaTwoElem A) : (x * y).b = x.a • y.b + y.d • x.b := rfl
/-- Lower-left entry of a product in `GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.mul_c (x y : GmaTwoElem A) : (x * y).c = y.a • x.c + x.d • y.c := rfl
/-- Lower-right entry of a product in `GmaTwoElem A`. -/
@[simp] theorem GmaTwoElem.mul_d (x y : GmaTwoElem A) :
    (x * y).d = A.mul y.b x.c + x.d * y.d := rfl
/-- `R`-algebra structure on `GmaTwoElem A`. -/
instance instAlgebraGmaTwoElem : Algebra R (GmaTwoElem A) where
  algebraMap :=
    { toFun := fun r ↦ ⟨r, 0, 0, r⟩
      map_one' := GmaTwoElem.one_def.symm
      map_mul' := fun _ _ ↦ by ext <;> simp
      map_zero' := GmaTwoElem.zero_def.symm
      map_add' := fun _ _ ↦ by rw [GmaTwoElem.add_def]; ext <;> simp }
  commutes' _ _ := by ext <;> simp [mul_comm]
  smul_def' _ _ := by rw [GmaTwoElem.smul_def]; ext <;> simp
/-- Upper-left entry of `algebraMap R (GmaTwoElem A) r`. -/
@[simp] theorem GmaTwoElem.algebraMap_a (r : R) : (algebraMap R (GmaTwoElem A) r).a = r := rfl
/-- Upper-right entry of `algebraMap R (GmaTwoElem A) r`. -/
@[simp] theorem GmaTwoElem.algebraMap_b (r : R) : (algebraMap R (GmaTwoElem A) r).b = 0 := rfl
/-- Lower-left entry of `algebraMap R (GmaTwoElem A) r`. -/
@[simp] theorem GmaTwoElem.algebraMap_c (r : R) : (algebraMap R (GmaTwoElem A) r).c = 0 := rfl
/-- Lower-right entry of `algebraMap R (GmaTwoElem A) r`. -/
@[simp] theorem GmaTwoElem.algebraMap_d (r : R) : (algebraMap R (GmaTwoElem A) r).d = r := rfl
/-- First diagonal idempotent `e₁ = [[1, 0], [0, 0]]`. -/
@[expose] def GmaTwo.e₁ (A : GmaTwo R B C) : GmaTwoElem A := ⟨1, 0, 0, 0⟩
/-- Second diagonal idempotent `e₂ = [[0, 0], [0, 1]]`. -/
@[expose] def GmaTwo.e₂ (A : GmaTwo R B C) : GmaTwoElem A := ⟨0, 0, 0, 1⟩
/-- Upper-right nilpotent embedding `b ↦ [[0, b], [0, 0]]`. -/
@[expose] def GmaTwo.upper (A : GmaTwo R B C) (b : B) : GmaTwoElem A := ⟨0, b, 0, 0⟩
/-- Lower-left nilpotent embedding `c ↦ [[0, 0], [c, 0]]`. -/
@[expose] def GmaTwo.lower (A : GmaTwo R B C) (c : C) : GmaTwoElem A := ⟨0, 0, c, 0⟩
private theorem GmaTwo.e₁_mul_upper (A : GmaTwo R B C) (b : B) :
    A.e₁ * A.upper b = A.upper b := by ext <;> simp [GmaTwo.e₁, GmaTwo.upper]
private theorem GmaTwo.upper_mul_e₁ (A : GmaTwo R B C) (b : B) :
    A.upper b * A.e₁ = 0 := by rw [GmaTwoElem.zero_def]; ext <;> simp [GmaTwo.e₁, GmaTwo.upper]
/-- Canonical trace `Tr(x) = x.a + x.d` of a `2 × 2` GMA. -/
@[expose] def GmaTwo.trace (A : GmaTwo R B C) (x : GmaTwoElem A) : R := x.a + x.d
/-- Canonical determinant `det(x) = x.a * x.d - φ(x.b, x.c)` of a `2 × 2` GMA. -/
@[expose] def GmaTwo.det (A : GmaTwo R B C) (x : GmaTwoElem A) : R := x.a * x.d - A.mul x.b x.c
/-- Normalization `A.trace 1 = 2`. -/
@[simp] theorem GmaTwo.trace_one (A : GmaTwo R B C) : A.trace 1 = 2 := by
  unfold GmaTwo.trace; simp; norm_num
/-- Additivity of `A.trace`. -/
@[simp] theorem GmaTwo.trace_add (A : GmaTwo R B C) (x y : GmaTwoElem A) :
    A.trace (x + y) = A.trace x + A.trace y := by unfold GmaTwo.trace; simp; ring
/-- `R`-linearity of `A.trace`. -/
@[simp] theorem GmaTwo.trace_smul (A : GmaTwo R B C) (r : R) (x : GmaTwoElem A) :
    A.trace (r • x) = r * A.trace x := by unfold GmaTwo.trace; simp; ring
/-- Centrality `A.trace (x * y) = A.trace (y * x)`. -/
theorem GmaTwo.trace_mul_comm (A : GmaTwo R B C) (x y : GmaTwoElem A) :
    A.trace (x * y) = A.trace (y * x) := by unfold GmaTwo.trace; simp; ring
/-- Normalization `A.det 1 = 1`. -/
@[simp] theorem GmaTwo.det_one (A : GmaTwo R B C) : A.det 1 = 1 := by
  unfold GmaTwo.det; rw [GmaTwoElem.one_def]; simp
/-- **Multiplicativity of the `2 × 2` GMA determinant**: `A.det (x * y) = A.det x * A.det y`. -/
theorem GmaTwo.det_mul (A : GmaTwo R B C) (x y : GmaTwoElem A) :
    A.det (x * y) = A.det x * A.det y := by
  have hswap : A.mul x.b y.c * A.mul y.b x.c = A.mul x.b x.c * A.mul y.b y.c := by
    calc A.mul x.b y.c * A.mul y.b x.c = A.mul (A.mul x.b y.c • y.b) x.c := by simp [smul_eq_mul]
      _ = A.mul (A.mul y.b y.c • x.b) x.c := by rw [A.assoc_left x.b y.b y.c]
      _ = A.mul x.b x.c * A.mul y.b y.c := by simp [smul_eq_mul, mul_comm]
  unfold GmaTwo.det
  simp only [GmaTwoElem.mul_a, GmaTwoElem.mul_b, GmaTwoElem.mul_c, GmaTwoElem.mul_d,
    map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  linear_combination hswap
/-- **`2 × 2` GMA Cayley–Hamilton identity**: `x^2 - Tr(x) • x + det(x) • 1 = 0`. -/
theorem GmaTwo.cayleyHamilton (A : GmaTwo R B C) (x : GmaTwoElem A) :
    x ^ 2 - A.trace x • x + A.det x • 1 = 0 := by
  rw [sq, sub_eq_add_neg]; unfold GmaTwo.trace GmaTwo.det
  exact GmaTwoElem.ext
    (by change x.a * x.a + A.mul x.b x.c + -((x.a + x.d) * x.a) +
          (x.a * x.d - A.mul x.b x.c) * 1 = 0; ring)
    (by change x.a • x.b + x.d • x.b + -((x.a + x.d) • x.b) + _ • (0 : B) = 0
        simp only [smul_zero, add_zero, add_smul, add_neg_cancel])
    (by change x.a • x.c + x.d • x.c + -((x.a + x.d) • x.c) + _ • (0 : C) = 0
        simp only [smul_zero, add_zero, add_smul, add_neg_cancel])
    (by change A.mul x.b x.c + x.d * x.d + -((x.a + x.d) * x.d) +
          (x.a * x.d - A.mul x.b x.c) * 1 = 0; ring)
/-- **Unconditional `S_3(Tr) = 0` identity for every `2 × 2` GMA** (Bellaïche–Chenevier 2009):
the trace functional of any `2 × 2` GMA annihilates Taylor's alternating `3`-form. -/
theorem GmaTwo.taylorForm_three_trace_eq_zero (A : GmaTwo R B C) (x y z : GmaTwoElem A) :
    taylorForm 3 A.trace ![x, y, z] = 0 := by
  rw [taylorForm_three]; unfold GmaTwo.trace
  simp only [GmaTwoElem.mul_a, GmaTwoElem.mul_b, GmaTwoElem.mul_c, GmaTwoElem.mul_d,
    map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
/-- **The trace of any `2 × 2` GMA representation is ALWAYS a `2`-dimensional Taylor
pseudocharacter** (`TaylorPseudochar G R 2`), connecting GMAs directly to `TaylorPseudochar`. -/
@[expose] def gmaTwoTracePseudochar {G : Type*} [Monoid G] (A : GmaTwo R B C)
    (ρ : G →* GmaTwoElem A) : TaylorPseudochar G R 2 where
  toFun g := A.trace (ρ g)
  map_one' := by rw [map_one, A.trace_one]; norm_num
  comm' g h := by rw [map_mul, map_mul, A.trace_mul_comm]
  taylorForm_eq_zero' g := by
    rw [taylorForm_comp ρ]
    have hvec : (ρ ∘ g) = ![ρ (g 0), ρ (g 1), ρ (g 2)] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hvec]; exact A.taylorForm_three_trace_eq_zero _ _ _
/-- Pointwise evaluation of `gmaTwoTracePseudochar`. -/
@[simp] theorem gmaTwoTracePseudochar_apply {G : Type*} [Monoid G] (A : GmaTwo R B C)
    (ρ : G →* GmaTwoElem A) (g : G) : gmaTwoTracePseudochar A ρ g = A.trace (ρ g) := rfl
/-- Doubled determinant identity for `2 × 2` GMA representations:
`twiceDetTwo (gmaTwoTracePseudochar A ρ) g = 2 * A.det (ρ g)`. -/
theorem twiceDetTwo_gmaTwoTracePseudochar {G : Type*} [Monoid G] (A : GmaTwo R B C)
    (ρ : G →* GmaTwoElem A) (g : G) :
    twiceDetTwo (gmaTwoTracePseudochar A ρ) g = 2 * A.det (ρ g) := by
  rw [twiceDetTwo_apply]; unfold GmaTwo.det
  simp only [gmaTwoTracePseudochar_apply, map_pow, GmaTwo.trace]
  rw [sq, sq, GmaTwoElem.mul_a, GmaTwoElem.mul_d]; ring
/-- Exact agreement between Taylor's reconstructed `detTwo` and the GMA determinant `A.det`
whenever `2` is invertible in `R`. -/
@[simp] theorem detTwo_gmaTwoTracePseudochar {G : Type*} [Monoid G] [Invertible (2 : R)]
    (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A) (g : G) :
    detTwo (gmaTwoTracePseudochar A ρ) g = A.det (ρ g) := by
  rw [detTwo_apply]
  change ⅟(2 : R) * twiceDetTwo (gmaTwoTracePseudochar A ρ) g = A.det (ρ g)
  rw [twiceDetTwo_gmaTwoTracePseudochar, ← mul_assoc, invOf_mul_self, one_mul]
end GmaTwoCore
/-- Canonical construction of a `2 × 2` GMA from a scaling parameter `p : R` on `B = C = R` with
`φ(b, c) = p * b * c`. -/
@[expose] def gmaTwoScale (R : Type*) [CommRing R] (p : R) : GmaTwo R R R where
  mul := LinearMap.mk₂ R (fun b c ↦ p * b * c)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp only [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp only [smul_eq_mul]; ring)
  assoc_left _ _ _ := by simp only [LinearMap.mk₂_apply, smul_eq_mul]; ring
  assoc_right _ _ _ := by simp only [LinearMap.mk₂_apply, smul_eq_mul]; ring
/-- Block type family for embedding `GmaTwo R B C` into `GenMatrixAlg R (Fin 2)`. -/
@[expose] def GmaTwoBlock (R B C : Type u) : Fin 2 → Fin 2 → Type u
  | ⟨0, _⟩, ⟨0, _⟩ => R | ⟨0, _⟩, ⟨_ + 1, _⟩ => B
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => C | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => R
/-- Additive commutative group structure on `GmaTwoBlock R B C i j`. -/
instance instAddCommGroupGmaTwoBlock {R B C : Type u} [AddCommGroup R] [AddCommGroup B]
    [AddCommGroup C] (i j : Fin 2) : AddCommGroup (GmaTwoBlock R B C i j) where
  zero := match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (0 : R) | ⟨0, _⟩, ⟨_ + 1, _⟩ => (0 : B)
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => (0 : C) | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => (0 : R)
  add := match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (· + · : R → R → R) | ⟨0, _⟩, ⟨_ + 1, _⟩ => (· + · : B → B → B)
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => (· + · : C → C → C) | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => (· + · : R → R → R)
  neg := match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (-· : R → R) | ⟨0, _⟩, ⟨_ + 1, _⟩ => (-· : B → B)
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => (-· : C → C) | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => (-· : R → R)
  sub := match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (· - · : R → R → R) | ⟨0, _⟩, ⟨_ + 1, _⟩ => (· - · : B → B → B)
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => (· - · : C → C → C) | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => (· - · : R → R → R)
  nsmul n := match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (n • · : R → R) | ⟨0, _⟩, ⟨_ + 1, _⟩ => (n • · : B → B)
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => (n • · : C → C) | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => (n • · : R → R)
  zsmul n := match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (n • · : R → R) | ⟨0, _⟩, ⟨_ + 1, _⟩ => (n • · : B → B)
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => (n • · : C → C) | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => (n • · : R → R)
  add_assoc := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact add_assoc
  zero_add := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact zero_add
  add_zero := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact add_zero
  add_comm := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact add_comm
  neg_add_cancel := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact neg_add_cancel
  sub_eq_add_neg := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact sub_eq_add_neg
  nsmul_zero := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact zero_nsmul
  nsmul_succ := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact fun n x ↦ succ_nsmul x n
  zsmul_zero' := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact zero_zsmul
  zsmul_succ' := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> intro n x <;>
    (change ((n + 1 : ℕ) : ℤ) • x = (n : ℤ) • x + x
     rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> intro n x <;>
    (change Int.negSucc n • x = -((n.succ : ℤ) • x)
     rw [negSucc_zsmul, natCast_zsmul])
/-- `R`-module structure on `GmaTwoBlock R B C i j` (defeq to `AddCommGroup.toIntModule`
over `ℤ`). -/
instance instModuleGmaTwoBlock {R B C : Type u} [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (i j : Fin 2) : Module R (GmaTwoBlock R B C i j) where
  smul r := match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (r • · : R → R) | ⟨0, _⟩, ⟨_ + 1, _⟩ => (r • · : B → B)
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => (r • · : C → C) | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => (r • · : R → R)
  one_smul := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact one_smul R
  mul_smul := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact mul_smul
  smul_zero := by
    rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;> dsimp only [GmaTwoBlock]
    · exact fun r ↦ (smul_zero r : r • (0 : R) = 0)
    · exact fun r ↦ (smul_zero r : r • (0 : B) = 0)
    · exact fun r ↦ (smul_zero r : r • (0 : C) = 0)
    · exact fun r ↦ (smul_zero r : r • (0 : R) = 0)
  smul_add := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact smul_add
  add_smul := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact add_smul
  zero_smul := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
    dsimp only [GmaTwoBlock] <;> exact zero_smul R
/-- Diagonal block identifications `GmaTwoBlock R B C i i ≃ₗ[R] R`. -/
@[expose] def GmaTwoBlock.diagEquiv {R B C : Type u} [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] : ∀ i : Fin 2, GmaTwoBlock R B C i i ≃ₗ[R] R
  | ⟨0, _⟩ => LinearEquiv.refl R R | ⟨_ + 1, _⟩ => LinearEquiv.refl R R
/-- Bilinear block multiplication pairings for `GmaTwo.toGenMatrixAlg`. -/
@[expose] def GmaTwoBlock.mul {R B C : Type u} [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (A : GmaTwo R B C) :
    ∀ i j k : Fin 2, GmaTwoBlock R B C i j →ₗ[R] GmaTwoBlock R B C j k →ₗ[R] GmaTwoBlock R B C i k
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => LinearMap.mul R R
  | ⟨0, _⟩, ⟨0, _⟩, ⟨_ + 1, _⟩ => LinearMap.lsmul R B
  | ⟨0, _⟩, ⟨_ + 1, _⟩, ⟨0, _⟩ => A.mul
  | ⟨0, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => (LinearMap.lsmul R B).flip
  | ⟨_ + 1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (LinearMap.lsmul R C).flip
  | ⟨_ + 1, _⟩, ⟨0, _⟩, ⟨_ + 1, _⟩ => A.mul.flip
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨0, _⟩ => LinearMap.lsmul R C
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => LinearMap.mul R R
/-- Embedding of `GmaTwo R B C` into the general `r × r` framework (`GenMatrixAlg R (Fin 2)`). -/
@[expose] def GmaTwo.toGenMatrixAlg {R B C : Type u} [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (A : GmaTwo R B C) :
    GenMatrixAlg R (Fin 2) (GmaTwoBlock R B C) where
  diagEquiv := GmaTwoBlock.diagEquiv
  mul := GmaTwoBlock.mul A
  mul_assoc' i j k l x y z := by
    rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
      rcases k with ⟨_ | _, _⟩ <;> rcases l with ⟨_ | _, _⟩ <;>
      dsimp only [GmaTwoBlock] at x y z
    · exact mul_assoc x y z
    · exact mul_smul x y z
    · change A.mul (x • y) z = x * A.mul y z; simp [smul_eq_mul]
    · exact smul_comm z x y
    · change A.mul x y * z = A.mul x (z • y); simp [smul_eq_mul, mul_comm]
    · exact A.assoc_left x z y
    · change A.mul (y • x) z = A.mul x (y • z); simp
    · change z • (y • x) = (y * z) • x; rw [mul_comm, mul_smul]
    · change z • (y • x) = (y * z) • x; rw [mul_comm, mul_smul]
    · change A.mul z (y • x) = A.mul (y • z) x; simp
    · exact A.assoc_right y x z
    · change A.mul y x * z = A.mul (z • y) x; simp [smul_eq_mul, mul_comm]
    · exact smul_comm z x y
    · change A.mul z (x • y) = x * A.mul z y; simp [smul_eq_mul]
    · exact mul_smul x y z
    · exact mul_assoc x y z
  mul_diag_left i j x y := by rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;> rfl
  mul_diag_right i j x y := by
    rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
      first | rfl | exact mul_comm (G := R) x y
  trace_symm i j x y := by
    rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;>
      first | rfl | exact mul_comm (G := R) x y

/-! ### 4. Total Reducibility Ideal and Exact Reducibility Ideal Theorem -/
section ReducibilityIdeal
variable {R B C : Type*} [CommRing R] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
/-- **Total reducibility ideal** `I_tot` of a `2 × 2` GMA `A`: the ideal of `R` generated by the
image of `A.mul : B × C → R` (Bellaïche–Chenevier 2009, Ch. 1 §1.5). -/
@[expose] def GmaTwo.totalReducibilityIdeal (A : GmaTwo R B C) : Ideal R :=
  Ideal.span { r : R | ∃ (b : B) (c : C), A.mul b c = r }
/-- Every pairing value `A.mul b c` lies in `A.totalReducibilityIdeal`. -/
theorem GmaTwo.mem_totalReducibilityIdeal (A : GmaTwo R B C) (b : B) (c : C) :
    A.mul b c ∈ A.totalReducibilityIdeal := Ideal.subset_span ⟨b, c, rfl⟩
/-- Criterion `A.totalReducibilityIdeal ≤ I ↔ ∀ b c, A.mul b c ∈ I`. -/
theorem GmaTwo.totalReducibilityIdeal_le_iff (A : GmaTwo R B C) (I : Ideal R) :
    A.totalReducibilityIdeal ≤ I ↔ ∀ (b : B) (c : C), A.mul b c ∈ I := by
  rw [GmaTwo.totalReducibilityIdeal, Ideal.span_le]
  exact ⟨fun h b c ↦ h ⟨b, c, rfl⟩, fun h r ⟨b, c, hr⟩ ↦ hr ▸ h b c⟩
/-- First diagonal character `x ↦ mk I x.a` as an `R`-algebra hom when `I_tot ≤ I`. -/
@[expose] def GmaTwo.diagModHomOne (A : GmaTwo R B C) (I : Ideal R)
    (hI : A.totalReducibilityIdeal ≤ I) : GmaTwoElem A →ₐ[R] R ⧸ I where
  toFun x := Ideal.Quotient.mk I x.a
  map_one' := rfl
  map_mul' x y := by
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr (hI (A.mem_totalReducibilityIdeal x.b y.c))]
  map_zero' := rfl
  map_add' x y := map_add (Ideal.Quotient.mk I) x.a y.a
  commutes' _ := rfl
/-- Second diagonal character `x ↦ mk I x.d` as an `R`-algebra hom when `I_tot ≤ I`. -/
@[expose] def GmaTwo.diagModHomTwo (A : GmaTwo R B C) (I : Ideal R)
    (hI : A.totalReducibilityIdeal ≤ I) : GmaTwoElem A →ₐ[R] R ⧸ I where
  toFun x := Ideal.Quotient.mk I x.d
  map_one' := rfl
  map_mul' x y := by
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr (hI (A.mem_totalReducibilityIdeal y.b x.c))]
  map_zero' := rfl
  map_add' x y := map_add (Ideal.Quotient.mk I) x.d y.d
  commutes' _ := rfl
/-- Every `R`-algebra hom from `GmaTwoElem A` to a commutative `R`-algebra kills `upper b`. -/
theorem GmaTwo.algHom_upper_eq_zero {S : Type*} [CommRing S] [Algebra R S] (A : GmaTwo R B C)
    (ψ : GmaTwoElem A →ₐ[R] S) (b : B) : ψ (A.upper b) = 0 := by
  calc ψ (A.upper b) = ψ (A.e₁ * A.upper b) := by rw [A.e₁_mul_upper]
    _ = ψ A.e₁ * ψ (A.upper b) := map_mul ψ _ _
    _ = ψ (A.upper b) * ψ A.e₁ := mul_comm _ _
    _ = ψ (A.upper b * A.e₁) := (map_mul ψ _ _).symm
    _ = 0 := by rw [A.upper_mul_e₁, map_zero]
/-- **Exact Reducibility Ideal Theorem (`2 × 2` GMA, algebra level)**:
`A.totalReducibilityIdeal ≤ I` if and only if the reduced trace `x ↦ mk I (A.trace x)` splits as
a sum `ψ₁ + ψ₂` of two `R`-algebra homomorphisms `GmaTwoElem A →ₐ[R] R ⧸ I`. -/
theorem GmaTwo.totalReducibilityIdeal_le_iff_trace_splits (A : GmaTwo R B C) (I : Ideal R) :
    A.totalReducibilityIdeal ≤ I ↔
      ∃ ψ₁ ψ₂ : GmaTwoElem A →ₐ[R] R ⧸ I,
        ∀ x : GmaTwoElem A, Ideal.Quotient.mk I (A.trace x) = ψ₁ x + ψ₂ x := by
  constructor
  · intro hI; exact ⟨A.diagModHomOne I hI, A.diagModHomTwo I hI,
      fun x ↦ map_add (Ideal.Quotient.mk I) x.a x.d⟩
  · rintro ⟨ψ₁, ψ₂, hsplit⟩
    rw [A.totalReducibilityIdeal_le_iff]; intro b c; rw [← Ideal.Quotient.eq_zero_iff_mem]
    have htr : A.trace (A.upper b * A.lower c) = A.mul b c := by
      unfold GmaTwo.trace GmaTwo.upper GmaTwo.lower; simp
    rw [← htr, hsplit, map_mul, map_mul, A.algHom_upper_eq_zero ψ₁ b,
      A.algHom_upper_eq_zero ψ₂ b, zero_mul, zero_mul, add_zero]
/-- **Forward Reducibility Ideal Theorem (representation level)**: if `I_tot ≤ I`, the reduced
trace pseudocharacter splits as the sum of the two diagonal characters `χ₁ + χ₂`. -/
theorem gmaTwoTracePseudochar_map_eq_ofTwoChars {G : Type*} [Monoid G] (A : GmaTwo R B C)
    (ρ : G →* GmaTwoElem A) (I : Ideal R) (hI : A.totalReducibilityIdeal ≤ I) :
    (gmaTwoTracePseudochar A ρ).map (Ideal.Quotient.mk I) =
      TaylorPseudochar.ofTwoChars ((A.diagModHomOne I hI).toMonoidHom.comp ρ)
        ((A.diagModHomTwo I hI).toMonoidHom.comp ρ) := by
  ext g; exact map_add (Ideal.Quotient.mk I) (ρ g).a (ρ g).d
/-- **Converse Exact Reducibility Ideal Theorem (spanning representation level,
Bellaïche–Chenevier 2009, Prop. 1.5.1)**: if `ρ : G →* GmaTwoElem A` spans `GmaTwoElem A` as an
`R`-module and `mk I (A.trace (ρ g)) = χ₁ g + χ₂ g` for distinguishable characters `χ₁, χ₂`
(`∃ g₀, ∀ r : R ⧸ I, r * (χ₁ g₀ - χ₂ g₀) = 0 → r = 0`), then `A.totalReducibilityIdeal ≤ I`. -/
theorem totalReducibilityIdeal_le_of_spanning_trace_split {G : Type*} [Monoid G]
    (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A) (hspan : Submodule.span R (Set.range ρ) = ⊤)
    (I : Ideal R) (χ₁ χ₂ : G →* R ⧸ I)
    (hsplit : ∀ g : G, Ideal.Quotient.mk I (A.trace (ρ g)) = χ₁ g + χ₂ g)
    (hdist : ∃ g₀ : G, ∀ r : R ⧸ I, r * (χ₁ g₀ - χ₂ g₀) = 0 → r = 0) :
    A.totalReducibilityIdeal ≤ I := by
  let Lρ := MonoidAlgebra.lift R (GmaTwoElem A) G ρ
  let L₁ := MonoidAlgebra.lift R (R ⧸ I) G χ₁
  let L₂ := MonoidAlgebra.lift R (R ⧸ I) G χ₂
  have hsurj : Function.Surjective Lρ := fun x ↦ by
    have hr : LinearMap.range Lρ.toLinearMap = ⊤ := eq_top_iff.mpr <| by
      rw [← hspan, Submodule.span_le]; rintro _ ⟨g, rfl⟩
      exact ⟨MonoidAlgebra.single g 1, by simp [Lρ]⟩
    exact LinearMap.mem_range.mp (by rw [hr]; trivial)
  have htr : ∀ u : MonoidAlgebra R G, Ideal.Quotient.mk I (A.trace (Lρ u)) = L₁ u + L₂ u := by
    intro u; induction u using MonoidAlgebra.induction with
    | zero => simp [GmaTwo.trace]
    | single_add g r u _ _ ih =>
      simp only [map_add, A.trace_add, ih, Lρ, L₁, L₂, MonoidAlgebra.lift_single, A.trace_smul]
      rw [map_mul, Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, hsplit g]; ring
  obtain ⟨g₀, hg₀⟩ := hdist
  have hker : ∀ u : MonoidAlgebra R G, Lρ u = 0 → L₁ u = 0 ∧ L₂ u = 0 := fun u hu ↦ by
    have h0 : L₁ u + L₂ u = 0 := by rw [← htr u, hu]; simp [GmaTwo.trace]
    have h1 : L₁ u * χ₁ g₀ + L₂ u * χ₂ g₀ = 0 := by
      have htr1 := htr (u * MonoidAlgebra.single g₀ 1)
      rw [map_mul, hu, zero_mul, map_mul, map_mul] at htr1
      simp only [L₁, L₂, MonoidAlgebra.lift_single, one_smul] at htr1
      simpa [GmaTwo.trace] using htr1.symm
    have hL1 : L₁ u = 0 := hg₀ (L₁ u) (by linear_combination h1 - χ₂ g₀ * h0)
    exact ⟨hL1, by linear_combination h0 - hL1⟩
  rw [A.totalReducibilityIdeal_le_iff]; intro b c; rw [← Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨u, hu⟩ := hsurj (A.upper b); obtain ⟨v, hv⟩ := hsurj (A.lower c)
  obtain ⟨e, he⟩ := hsurj A.e₁
  have h1 := hker (e * u - u) (by rw [map_sub, map_mul, he, hu, A.e₁_mul_upper, sub_self])
  have h2 := hker (u * e) (by rw [map_mul, hu, he, A.upper_mul_e₁])
  have hkill : ∀ L : MonoidAlgebra R G →ₐ[R] R ⧸ I, L (e * u - u) = 0 → L (u * e) = 0 → L u = 0 :=
    fun L ha hb ↦ by rw [map_sub, map_mul] at ha; rw [map_mul] at hb; linear_combination -ha + hb
  have htruv : A.trace (Lρ (u * v)) = A.mul b c := by
    rw [map_mul, hu, hv]; unfold GmaTwo.trace GmaTwo.upper GmaTwo.lower; simp
  rw [← htruv, htr (u * v), map_mul, map_mul, hkill L₁ h1.1 h2.1, hkill L₂ h1.2 h2.2,
    zero_mul, zero_mul, add_zero]
/-- **Exact Reducibility Ideal Theorem over a domain quotient** (`IsDomain (R ⧸ I)` with distinct
characters `χ₁ ≠ χ₂`): `A.totalReducibilityIdeal ≤ I` follows from trace splitting of a spanning
GMA representation. -/
theorem totalReducibilityIdeal_le_of_spanning_domain_split {G : Type*} [Monoid G]
    (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A) (hspan : Submodule.span R (Set.range ρ) = ⊤)
    (I : Ideal R) [IsDomain (R ⧸ I)] (χ₁ χ₂ : G →* R ⧸ I) (hne : χ₁ ≠ χ₂)
    (hsplit : ∀ g : G, Ideal.Quotient.mk I (A.trace (ρ g)) = χ₁ g + χ₂ g) :
    A.totalReducibilityIdeal ≤ I := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, χ₁ g₀ ≠ χ₂ g₀ := by
    by_contra hall; push Not at hall; exact hne (MonoidHom.ext hall)
  exact totalReducibilityIdeal_le_of_spanning_trace_split A ρ hspan I χ₁ χ₂ hsplit
    ⟨g₀, fun r hr ↦ (mul_eq_zero.mp hr).resolve_right (sub_ne_zero.mpr hg₀)⟩
end ReducibilityIdeal
/-- The total reducibility ideal of `gmaTwoScale R p` is `(p)`. -/
@[simp] theorem gmaTwoScale_totalReducibilityIdeal (R : Type*) [CommRing R] (p : R) :
    (gmaTwoScale R p).totalReducibilityIdeal = Ideal.span {p} := by
  apply le_antisymm
  · rw [GmaTwo.totalReducibilityIdeal_le_iff]; intro b c; change p * b * c ∈ Ideal.span {p}
    rw [mul_assoc]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton p))
  · rw [Ideal.span_singleton_le_iff_mem]
    simpa [gmaTwoScale] using (gmaTwoScale R p).mem_totalReducibilityIdeal 1 1
/-- The `2 × 2` total reducibility ideal agrees with `A.toGenMatrixAlg.totalReducibilityIdeal`. -/
theorem GmaTwo.totalReducibilityIdeal_toGenMatrixAlg {R B C : Type u} [CommRing R]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (A : GmaTwo R B C) :
    A.toGenMatrixAlg.totalReducibilityIdeal = A.totalReducibilityIdeal := by
  apply le_antisymm
  · rw [GenMatrixAlg.totalReducibilityIdeal, Ideal.span_le]
    rintro r ⟨i, j, hij, x, y, rfl⟩
    rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
    · exact absurd rfl hij
    · exact A.mem_totalReducibilityIdeal x y
    · exact A.mem_totalReducibilityIdeal y x
    · exact absurd (Fin.ext (show i + 1 = j + 1 by omega)) hij
  · rw [GmaTwo.totalReducibilityIdeal_le_iff]
    intro b c; exact A.toGenMatrixAlg.mem_totalReducibilityIdeal (by decide : (0 : Fin 2) ≠ 1) b c

/-! ### 5. Bellaïche–Chenevier / Ribet 1-Cocycle and Non-Split Extension Theorem -/
section RibetExtension
/-- A **twisted `1`-cocycle** `c ∈ Z¹(G, M(χ))`: `c(g * h) = c(g) + χ(g) • c(h)`. -/
@[expose] def IsTwistedOneCocycle {G R M : Type*} [Monoid G] [CommRing R] [AddCommGroup M]
    [Module R M] (χ : G →* Rˣ) (c : G → M) : Prop :=
  ∀ g h : G, c (g * h) = c g + (χ g : R) • c h
/-- A **twisted `1`-coboundary** `c ∈ B¹(G, M(χ))`: `∃ m, ∀ g, c(g) = χ(g) • m - m`. -/
@[expose] def IsTwistedCoboundary {G R M : Type*} [Monoid G] [CommRing R] [AddCommGroup M]
    [Module R M] (χ : G →* Rˣ) (c : G → M) : Prop :=
  ∃ m : M, ∀ g : G, c g = (χ g : R) • m - m
/-- Every twisted `1`-cocycle vanishes at the identity: `c 1 = 0`. -/
theorem IsTwistedOneCocycle.map_one {G R M : Type*} [Monoid G] [CommRing R] [AddCommGroup M]
    [Module R M] {χ : G →* Rˣ} {c : G → M} (hc : IsTwistedOneCocycle χ c) : c 1 = 0 := by
  have h := hc 1 1; rw [mul_one, χ.map_one, Units.val_one, one_smul] at h
  exact left_eq_add.mp h
/-- Every twisted `1`-coboundary is a twisted `1`-cocycle (`B¹ ⊆ Z¹`). -/
theorem isTwistedOneCocycle_of_coboundary {G R M : Type*} [Monoid G] [CommRing R] [AddCommGroup M]
    [Module R M] {χ : G →* Rˣ} {c : G → M} (hc : IsTwistedCoboundary χ c) :
    IsTwistedOneCocycle χ c := by
  obtain ⟨m, hm⟩ := hc; intro g h
  rw [hm (g * h), hm g, hm h, map_mul, Units.val_mul, mul_smul, smul_sub]; abel
variable {G R B C : Type*} [Group G] [CommRing R] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
/-- First diagonal unit-valued character `χ₁ : G →* (R ⧸ I)ˣ` when `I_tot ≤ I`. -/
@[expose] def GmaTwo.diagCharOne (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A) (I : Ideal R)
    (hI : A.totalReducibilityIdeal ≤ I) : G →* (R ⧸ I)ˣ :=
  Units.liftRight ((A.diagModHomOne I hI).toMonoidHom.comp ρ)
    (fun g ↦ ⟨A.diagModHomOne I hI (ρ g), A.diagModHomOne I hI (ρ g⁻¹),
      by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one],
      by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]⟩) (fun _ ↦ rfl)
/-- Second diagonal unit-valued character `χ₂ : G →* (R ⧸ I)ˣ` when `I_tot ≤ I`. -/
@[expose] def GmaTwo.diagCharTwo (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A) (I : Ideal R)
    (hI : A.totalReducibilityIdeal ≤ I) : G →* (R ⧸ I)ˣ :=
  Units.liftRight ((A.diagModHomTwo I hI).toMonoidHom.comp ρ)
    (fun g ↦ ⟨A.diagModHomTwo I hI (ρ g), A.diagModHomTwo I hI (ρ g⁻¹),
      by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one],
      by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]⟩) (fun _ ↦ rfl)
/-- Pointwise coercion of `diagCharOne`. -/
@[simp] theorem GmaTwo.diagCharOne_coe (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A) (I : Ideal R)
    (hI : A.totalReducibilityIdeal ≤ I) (g : G) :
    ((A.diagCharOne ρ I hI g : (R ⧸ I)ˣ) : R ⧸ I) = Ideal.Quotient.mk I (ρ g).a := rfl
/-- Pointwise coercion of `diagCharTwo`. -/
@[simp] theorem GmaTwo.diagCharTwo_coe (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A) (I : Ideal R)
    (hI : A.totalReducibilityIdeal ≤ I) (g : G) :
    ((A.diagCharTwo ρ I hI g : (R ⧸ I)ˣ) : R ⧸ I) = Ideal.Quotient.mk I (ρ g).d := rfl
/-- Ratio character `χ₁ χ₂⁻¹ : G →* (R ⧸ I)ˣ` governing the Ribet extension cocycle. -/
@[expose] def GmaTwo.twistChar (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A) (I : Ideal R)
    (hI : A.totalReducibilityIdeal ≤ I) : G →* (R ⧸ I)ˣ :=
  A.diagCharOne ρ I hI * (A.diagCharTwo ρ I hI)⁻¹
/-- **Bellaïche–Chenevier / Ribet normalized upper-right map**
`c(g) = χ₂(g)⁻¹ • overline{(ρ g).b} ∈ B ⧸ (I • ⊤)`. -/
@[expose] def GmaTwo.ribetCocycle (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A) (I : Ideal R)
    (hI : A.totalReducibilityIdeal ≤ I) (g : G) : B ⧸ (I • (⊤ : Submodule R B)) :=
  ((A.diagCharTwo ρ I hI g⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) •
    Submodule.Quotient.mk (p := (I • (⊤ : Submodule R B))) (ρ g).b
/-- **Cocycle Theorem (Bellaïche–Chenevier 2009, Ch. 1 §1.5; Ribet 1976)**:
for any group representation `ρ : G →* GmaTwoElem A` and `I ≥ I_tot`, `A.ribetCocycle` is a
genuine twisted `1`-cocycle `Z¹(G, (B ⧸ I B)(χ₁ χ₂⁻¹))`. -/
theorem GmaTwo.isTwistedOneCocycle_ribetCocycle (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A)
    (I : Ideal R) (hI : A.totalReducibilityIdeal ≤ I) :
    IsTwistedOneCocycle (A.twistChar ρ I hI) (A.ribetCocycle ρ I hI) := by
  intro g h; let N : Submodule R B := I • (⊤ : Submodule R B); let χ₂ := A.diagCharTwo ρ I hI
  have hmk : ∀ (r : R) (b : B), Ideal.Quotient.mk I r • Submodule.Quotient.mk (p := N) b =
      Submodule.Quotient.mk (p := N) (r • b) := fun _ _ ↦ rfl
  have hd_mul : ((χ₂ (g * h)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) = (χ₂ g⁻¹ : R ⧸ I) * (χ₂ h⁻¹ : R ⧸ I) := by
    rw [mul_inv_rev, map_mul, Units.val_mul, mul_comm]
  have hd_inv : (χ₂ h⁻¹ : R ⧸ I) * Ideal.Quotient.mk I (ρ h).d = 1 := by
    have h2 := congrArg Units.val (show (χ₂ h⁻¹ * χ₂ h : (R ⧸ I)ˣ) = 1 by
      rw [← map_mul, inv_mul_cancel, map_one])
    rw [Units.val_mul, Units.val_one] at h2; exact h2
  have htw : ((A.twistChar ρ I hI g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (ρ g).a * (χ₂ g⁻¹ : R ⧸ I) := by simp [GmaTwo.twistChar, χ₂, map_inv]
  unfold GmaTwo.ribetCocycle
  rw [map_mul, GmaTwoElem.mul_b, Submodule.Quotient.mk_add, smul_add, hd_mul, ← hmk, ← hmk, htw,
    add_comm]
  congr 1
  · rw [mul_smul, ← mul_smul (χ₂ h⁻¹ : R ⧸ I), hd_inv, one_smul]
  · rw [← mul_smul, ← mul_smul]; congr 1; ring
/-- **Character Distinctness from Adapted Idempotent**: if `A.e₁ ∈ span_R(ρ(G))` and `I ≠ ⊤`,
then the two diagonal characters modulo `I` are distinct (`χ₁ ≠ χ₂`). -/
theorem GmaTwo.diagCharOne_ne_diagCharTwo_of_idemp (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A)
    (I : Ideal R) (hI : A.totalReducibilityIdeal ≤ I) (hI_ne : I ≠ ⊤)
    (he₁ : A.e₁ ∈ Submodule.span R (Set.range ρ)) :
    A.diagCharOne ρ I hI ≠ A.diagCharTwo ρ I hI := by
  intro heq
  let L : GmaTwoElem A →ₗ[R] R ⧸ I :=
    { toFun := fun x ↦ Ideal.Quotient.mk I x.a - Ideal.Quotient.mk I x.d
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by
        simp only [GmaTwoElem.smul_a, GmaTwoElem.smul_d, map_mul, RingHom.id_apply]
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]; ring }
  have hker : Submodule.span R (Set.range ρ) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]; rintro _ ⟨g, rfl⟩
    exact sub_eq_zero.mpr (congrArg (fun f : G →* (R ⧸ I)ˣ ↦ (f g : R ⧸ I)) heq)
  have h1 : Ideal.Quotient.mk I (1 : R) = 0 := by
    have h0 := hker he₁
    change Ideal.Quotient.mk I (1 : R) - Ideal.Quotient.mk I (0 : R) = 0 at h0; simpa using h0
  exact hI_ne (Ideal.eq_top_of_isUnit_mem I (Ideal.Quotient.eq_zero_iff_mem.mp h1) isUnit_one)
/-- **Bellaïche–Chenevier Non-Split Extension Theorem (adapted-idempotent version)**:
if `A.e₁ ∈ span_R(ρ(G))`, the upper-right entries `(ρ g).b` span `B`, and `B ≠ I B`, then
`A.ribetCocycle` defines a **non-coboundary** cohomology class in
`H¹(G, (B ⧸ I B)(χ₁ χ₂⁻¹))`. -/
theorem GmaTwo.not_isTwistedCoboundary_ribetCocycle_of_idemp (A : GmaTwo R B C)
    (ρ : G →* GmaTwoElem A) (I : Ideal R) (hI : A.totalReducibilityIdeal ≤ I)
    (he₁ : A.e₁ ∈ Submodule.span R (Set.range ρ))
    (hb_span : Submodule.span R (Set.range fun g : G ↦ (ρ g).b) = ⊤)
    (hb_ne : I • (⊤ : Submodule R B) ≠ ⊤) :
    ¬ IsTwistedCoboundary (A.twistChar ρ I hI) (A.ribetCocycle ρ I hI) := by
  rintro ⟨m, hm⟩
  let N : Submodule R B := I • (⊤ : Submodule R B); let χ₂ := A.diagCharTwo ρ I hI
  let Φ : GmaTwoElem A →ₗ[R] (B ⧸ N) :=
    { toFun := fun x ↦ Submodule.Quotient.mk (p := N) x.b -
        (Ideal.Quotient.mk I x.a - Ideal.Quotient.mk I x.d) • m
      map_add' := fun x y ↦ by
        simp only [GmaTwoElem.add_a, GmaTwoElem.add_b, GmaTwoElem.add_d, Submodule.Quotient.mk_add,
          map_add, add_sub_add_comm, add_smul]
      map_smul' := fun r x ↦ by
        simp only [GmaTwoElem.smul_a, GmaTwoElem.smul_b, GmaTwoElem.smul_d,
          Submodule.Quotient.mk_smul, map_mul, RingHom.id_apply]
        have h2 : ∀ z : B ⧸ N, Ideal.Quotient.mk I r • z = r • z := fun z ↦ by
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective N z; rfl
        rw [← mul_sub, mul_smul, h2, smul_sub] }
  have hvan : ∀ g : G, Φ (ρ g) = 0 := fun g ↦ by
    have hmg := hm g; unfold GmaTwo.ribetCocycle at hmg
    have htw : ((A.twistChar ρ I hI g : (R ⧸ I)ˣ) : R ⧸ I) =
        Ideal.Quotient.mk I (ρ g).a * (χ₂ g⁻¹ : R ⧸ I) := by simp [GmaTwo.twistChar, χ₂, map_inv]
    have hd_inv : Ideal.Quotient.mk I (ρ g).d * (χ₂ g⁻¹ : R ⧸ I) = 1 := by
      have h2 := congrArg Units.val (show (χ₂ g * χ₂ g⁻¹ : (R ⧸ I)ˣ) = 1 by
        rw [← map_mul, mul_inv_cancel, map_one])
      rw [Units.val_mul, Units.val_one] at h2; exact h2
    have hmul := congrArg (fun z : B ⧸ N ↦ Ideal.Quotient.mk I (ρ g).d • z) hmg
    rw [← mul_smul, hd_inv, one_smul, htw, smul_sub, ← mul_smul,
      mul_left_comm (Ideal.Quotient.mk I (ρ g).d), hd_inv, mul_one] at hmul
    change Submodule.Quotient.mk (p := N) (ρ g).b -
      (Ideal.Quotient.mk I (ρ g).a - Ideal.Quotient.mk I (ρ g).d) • m = 0
    rw [hmul, sub_smul, sub_self]
  have hker : Submodule.span R (Set.range ρ) ≤ LinearMap.ker Φ :=
    Submodule.span_le.mpr fun _ ⟨g, hg⟩ ↦ hg ▸ hvan g
  have hm0 : m = 0 := by
    have h0 := hker he₁
    change Submodule.Quotient.mk (p := N) (0 : B) -
      (Ideal.Quotient.mk I (1 : R) - Ideal.Quotient.mk I (0 : R)) • m = 0 at h0
    simpa [Submodule.Quotient.mk_zero] using h0
  have hle : Submodule.span R (Set.range fun g : G ↦ (ρ g).b) ≤ N :=
    Submodule.span_le.mpr fun _ ⟨g, hg⟩ ↦ by
      subst hg; have h := hvan g
      change Submodule.Quotient.mk (p := N) (ρ g).b -
        (Ideal.Quotient.mk I (ρ g).a - Ideal.Quotient.mk I (ρ g).d) • m = 0 at h
      rw [hm0, smul_zero, sub_zero] at h; exact (Submodule.Quotient.mk_eq_zero N).mp h
  rw [hb_span] at hle; exact hb_ne (eq_top_iff.mpr hle)
/-- **Ribet's Non-Split Extension Theorem (diagonalized-element version)**:
if `(ρ g).b` span `B`, `B ≠ I B`, and there exists `g₀ ∈ G` with `(ρ g₀).b ∈ I B` and
`IsUnit (χ₁(g₀) - χ₂(g₀))` in `R ⧸ I`, then `A.ribetCocycle` is NOT a coboundary. -/
theorem GmaTwo.not_isTwistedCoboundary_ribetCocycle_of_diag_elem (A : GmaTwo R B C)
    (ρ : G →* GmaTwoElem A) (I : Ideal R) (hI : A.totalReducibilityIdeal ≤ I)
    (hb_span : Submodule.span R (Set.range fun g : G ↦ (ρ g).b) = ⊤)
    (hb_ne : I • (⊤ : Submodule R B) ≠ ⊤)
    (hdiag : ∃ g₀ : G, (ρ g₀).b ∈ I • (⊤ : Submodule R B) ∧
      IsUnit (((A.diagCharOne ρ I hI g₀ : (R ⧸ I)ˣ) : R ⧸ I) -
        ((A.diagCharTwo ρ I hI g₀ : (R ⧸ I)ˣ) : R ⧸ I))) :
    ¬ IsTwistedCoboundary (A.twistChar ρ I hI) (A.ribetCocycle ρ I hI) := by
  rintro ⟨m, hm⟩
  let N : Submodule R B := I • (⊤ : Submodule R B)
  let χ₁ := A.diagCharOne ρ I hI; let χ₂ := A.diagCharTwo ρ I hI
  obtain ⟨g₀, hb₀, hunit⟩ := hdiag
  have h1 : (((A.twistChar ρ I hI g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1) • m = 0 := by
    rw [sub_smul, one_smul, ← hm g₀]; unfold GmaTwo.ribetCocycle
    rw [(Submodule.Quotient.mk_eq_zero N).mpr hb₀, smul_zero]
  have hu2 : IsUnit (((A.twistChar ρ I hI g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1) := by
    have hd_inv : (χ₂ g₀ : R ⧸ I) * ((χ₂ g₀)⁻¹ : (R ⧸ I)ˣ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hfac : ((A.twistChar ρ I hI g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1 =
        ((χ₁ g₀ : R ⧸ I) - (χ₂ g₀ : R ⧸ I)) * ((χ₂ g₀)⁻¹ : (R ⧸ I)ˣ) := by
      simp only [GmaTwo.twistChar, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
      change (χ₁ g₀ : R ⧸ I) * ((χ₂ g₀)⁻¹ : (R ⧸ I)ˣ) - 1 = _; linear_combination hd_inv
    rw [hfac]; exact hunit.mul (χ₂ g₀)⁻¹.isUnit
  obtain ⟨u, hu⟩ := hu2
  have hm0 : m = 0 := by
    have h := congrArg (fun z : B ⧸ N ↦ ((u⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) • z) h1
    rwa [← mul_smul, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, smul_zero] at h
  have hle : Submodule.span R (Set.range fun g : G ↦ (ρ g).b) ≤ N :=
    Submodule.span_le.mpr fun _ ⟨g, hg⟩ ↦ by
      subst hg; have hmg := hm g; rw [hm0, smul_zero, sub_zero] at hmg
      unfold GmaTwo.ribetCocycle at hmg
      have hmul := congrArg (fun z : B ⧸ N ↦ (χ₂ g : R ⧸ I) • z) hmg
      rw [← mul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
        one_smul, smul_zero] at hmul; exact (Submodule.Quotient.mk_eq_zero N).mp hmul
  rw [hb_span] at hle; exact hb_ne (eq_top_iff.mpr hle)
end RibetExtension

/-! ### 6. Closed Concrete Realizations and Sharp Counterexamples -/
section ConcreteRealizations
private theorem span_singleton_ne_top {R : Type*} [CommRing R] {p : R}
    (h : ∀ c : R, p * c ≠ 1) : Ideal.span {p} ≠ ⊤ := fun htop ↦ by
  have h1 : (1 : R) ∈ Ideal.span {p} := by rw [htop]; trivial
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1; exact h c hc.symm
private theorem span_eq_top_of_one_mem {R : Type*} [CommRing R] {S : Set R}
    (h1 : (1 : R) ∈ S) : Submodule.span R S = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ by simpa using Submodule.smul_mem _ x (Submodule.subset_span h1)
private theorem map_inv_eq_of_mul_eq_one {G M : Type*} [Group G] [Monoid M]
    (ρ : G →* M) (g : G) {v : M} (h : v * ρ g = 1) : ρ g⁻¹ = v := by
  calc ρ g⁻¹ = (v * ρ g) * ρ g⁻¹ := by rw [h, one_mul]
    _ = v * (ρ g * ρ g⁻¹) := mul_assoc _ _ _
    _ = v := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
private theorem commutator_trace_of_two_chars {G S : Type*} [Group G] [CommRing S]
    (χ₁ χ₂ : G →* S) (g h : G) : χ₁ (g * h * g⁻¹ * h⁻¹) + χ₂ (g * h * g⁻¹ * h⁻¹) = 2 := by
  have hc : ∀ χ : G →* S, χ (g * h * g⁻¹ * h⁻¹) = 1 := fun χ ↦ by
    calc χ (g * h * g⁻¹ * h⁻¹) = (χ g * χ g⁻¹) * (χ h * χ h⁻¹) := by simp only [map_mul]; ring
      _ = 1 := by rw [← map_mul, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, one_mul]
  rw [hc χ₁, hc χ₂]; norm_num
/-- Explicit `2 × 2` GMA representation of `FreeGroup (Fin 2)` over `ZMod 9` with `I_tot = (3)`:
`g₁ ↦ (1, 1; 0, 2)`, `g₂ ↦ (2, 0; 1, 1)`. -/
@[expose] def freeGroupGmaZMod9Rep :
    FreeGroup (Fin 2) →* GmaTwoElem (gmaTwoScale (ZMod 9) 3) :=
  (Units.coeHom _).comp <| FreeGroup.lift fun i : Fin 2 ↦ match i with
    | 0 => ⟨⟨1, 1, 0, 2⟩, ⟨1, 4, 0, 5⟩, by ext <;> decide, by ext <;> decide⟩
    | 1 => ⟨⟨2, 0, 1, 1⟩, ⟨5, 0, 4, 1⟩, by ext <;> decide, by ext <;> decide⟩
/-- Explicit `2 × 2` GMA representation of `FreeGroup (Fin 2)` over `ZMod 25` with `I_tot = (5)`:
`g₁ ↦ (1, 1; 0, 2)`, `g₂ ↦ (2, 0; 1, 1)`. -/
@[expose] def freeGroupGmaZMod25Rep :
    FreeGroup (Fin 2) →* GmaTwoElem (gmaTwoScale (ZMod 25) 5) :=
  (Units.coeHom _).comp <| FreeGroup.lift fun i : Fin 2 ↦ match i with
    | 0 => ⟨⟨1, 1, 0, 2⟩, ⟨1, 12, 0, 13⟩, by ext <;> decide, by ext <;> decide⟩
    | 1 => ⟨⟨2, 0, 1, 1⟩, ⟨13, 0, 12, 1⟩, by ext <;> decide, by ext <;> decide⟩
/-- Explicit `2 × 2` GMA representation of `FreeGroup (Fin 2)` over `ℤ` with `I_tot = (3)` via
involutions `g₁ ↦ (1, 1; 0, -1)`, `g₂ ↦ (-1, 0; 1, 1)`. -/
@[expose] def freeGroupGmaIntRep :
    FreeGroup (Fin 2) →* GmaTwoElem (gmaTwoScale ℤ 3) :=
  (Units.coeHom _).comp <| FreeGroup.lift fun i : Fin 2 ↦ match i with
    | 0 => ⟨⟨1, 1, 0, -1⟩, ⟨1, 1, 0, -1⟩, by ext <;> decide, by ext <;> decide⟩
    | 1 => ⟨⟨-1, 0, 1, 1⟩, ⟨-1, 0, 1, 1⟩, by ext <;> decide, by ext <;> decide⟩
/-- Explicit `3 × 3` Iwahori GMA representation of `FreeGroup (Fin 2)` over `ℤ` (`p = 3`). -/
@[expose] def freeGroupIwahori3IntRep :
    FreeGroup (Fin 2) →* GmaElem (iwahoriGma ℤ 3 3) :=
  let m₁ : GmaElem (iwahoriGma ℤ 3 3) := ⟨![ ![1, 1, 0], ![0, -1, 0], ![0, 0, 1] ]⟩
  let m₂ : GmaElem (iwahoriGma ℤ 3 3) := ⟨![ ![-1, 0, 0], ![1, 1, 1], ![0, 0, -1] ]⟩
  have h1 : m₁ * m₁ = 1 := GmaElem.ext fun i j ↦ by
    rw [GmaElem.mul_entry, GmaElem.one_entry, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> rfl
  have h2 : m₂ * m₂ = 1 := GmaElem.ext fun i j ↦ by
    rw [GmaElem.mul_entry, GmaElem.one_entry, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> rfl
  (Units.coeHom _).comp <| FreeGroup.lift fun i : Fin 2 ↦ match i with
    | 0 => ⟨m₁, m₁, h1, h1⟩ | 1 => ⟨m₂, m₂, h2, h2⟩
/-- **Concrete Realization 1 (`2 × 2` GMA over `ℤ/9ℤ`, `p = 3`)**: verifies `I_tot = (3)`,
`S_3(Tr) = 0`, exact reducibility iff `(3) ≤ I`, genuine non-coboundary 1-cocycle mod `(3)`, and
distinctness of diagonal characters mod `(3)`. -/
theorem gmaTwo_zmod9_realization :
    let A := gmaTwoScale (ZMod 9) 3; let ρ := freeGroupGmaZMod9Rep
    let I₃ : Ideal (ZMod 9) := Ideal.span {(3 : ZMod 9)}
    let hI : A.totalReducibilityIdeal ≤ I₃ := le_of_eq (gmaTwoScale_totalReducibilityIdeal _ _)
    let g₁ : FreeGroup (Fin 2) := FreeGroup.of 0; let g₂ : FreeGroup (Fin 2) := FreeGroup.of 1
    A.totalReducibilityIdeal = I₃ ∧
      taylorForm 3 (gmaTwoTracePseudochar A ρ) ![1, g₁, g₂] = 0 ∧
      (∀ I : Ideal (ZMod 9), I₃ ≤ I ↔
        ∃ ψ₁ ψ₂ : GmaTwoElem A →ₐ[ZMod 9] ZMod 9 ⧸ I,
          ∀ x, Ideal.Quotient.mk I (A.trace x) = ψ₁ x + ψ₂ x) ∧
      IsTwistedOneCocycle (A.twistChar ρ I₃ hI) (A.ribetCocycle ρ I₃ hI) ∧
      ¬ IsTwistedCoboundary (A.twistChar ρ I₃ hI) (A.ribetCocycle ρ I₃ hI) ∧
      A.diagCharOne ρ I₃ hI ≠ A.diagCharTwo ρ I₃ hI := by
  intro A ρ I₃ hI g₁ g₂
  have hg1 : ρ g₁ = ⟨1, 1, 0, 2⟩ := by simp [ρ, freeGroupGmaZMod9Rep, g₁]
  have hg2 : ρ g₂ = ⟨2, 0, 1, 1⟩ := by simp [ρ, freeGroupGmaZMod9Rep, g₂]
  have he₁_mem : A.e₁ ∈ Submodule.span (ZMod 9) (Set.range ρ) := by
    let S := Submodule.span (ZMod 9) (Set.range ρ)
    have hm : ∀ g, ρ g ∈ S := fun g ↦ Submodule.subset_span ⟨g, rfl⟩
    rw [show A.e₁ = (5 : ZMod 9) • (ρ (g₁ * g₂) - ρ g₁ - (2 : ZMod 9) • ρ g₂ +
        (2 : ZMod 9) • ρ 1) by rw [map_mul, map_one, hg1, hg2]; ext <;> decide]
    exact S.smul_mem _ (S.add_mem (S.sub_mem (S.sub_mem (hm _) (hm _)) (S.smul_mem _ (hm _)))
      (S.smul_mem _ (hm _)))
  have hI3_ne : I₃ ≠ ⊤ := span_singleton_ne_top (by decide : ∀ c : ZMod 9, 3 * c ≠ 1)
  refine ⟨gmaTwoScale_totalReducibilityIdeal _ _,
    (gmaTwoTracePseudochar A ρ).taylorForm_eq_zero ![1, g₁, g₂],
    fun I ↦ by dsimp only [I₃]; rw [← gmaTwoScale_totalReducibilityIdeal (ZMod 9) 3]
               exact A.totalReducibilityIdeal_le_iff_trace_splits I,
    A.isTwistedOneCocycle_ribetCocycle ρ I₃ hI,
    A.not_isTwistedCoboundary_ribetCocycle_of_idemp ρ I₃ hI he₁_mem
      (span_eq_top_of_one_mem ⟨g₁, by dsimp only; rw [hg1]⟩) (by simpa [I₃] using hI3_ne),
    A.diagCharOne_ne_diagCharTwo_of_idemp ρ I₃ hI hI3_ne he₁_mem⟩
/-- **Concrete Realization 2 (`2 × 2` GMA over `ℤ/25ℤ`, `p = 5`)**: verifies `I_tot = (5)`,
exact reducibility iff `(5) ≤ I`, and a genuine non-coboundary 1-cocycle mod `(5)` via Ribet's
diagonalized-element criterion. -/
theorem gmaTwo_zmod25_realization :
    let A := gmaTwoScale (ZMod 25) 5; let ρ := freeGroupGmaZMod25Rep
    let I₅ : Ideal (ZMod 25) := Ideal.span {(5 : ZMod 25)}
    let hI : A.totalReducibilityIdeal ≤ I₅ := le_of_eq (gmaTwoScale_totalReducibilityIdeal _ _)
    A.totalReducibilityIdeal = I₅ ∧
      (∀ I : Ideal (ZMod 25), I₅ ≤ I ↔
        ∃ ψ₁ ψ₂ : GmaTwoElem A →ₐ[ZMod 25] ZMod 25 ⧸ I,
          ∀ x, Ideal.Quotient.mk I (A.trace x) = ψ₁ x + ψ₂ x) ∧
      IsTwistedOneCocycle (A.twistChar ρ I₅ hI) (A.ribetCocycle ρ I₅ hI) ∧
      ¬ IsTwistedCoboundary (A.twistChar ρ I₅ hI) (A.ribetCocycle ρ I₅ hI) := by
  intro A ρ I₅ hI
  let g₁ : FreeGroup (Fin 2) := FreeGroup.of 0; let g₂ : FreeGroup (Fin 2) := FreeGroup.of 1
  have hg1 : ρ g₁ = ⟨1, 1, 0, 2⟩ := by simp [ρ, freeGroupGmaZMod25Rep, g₁]
  have hg2 : ρ g₂ = ⟨2, 0, 1, 1⟩ := by simp [ρ, freeGroupGmaZMod25Rep, g₂]
  have hI5_ne : I₅ ≠ ⊤ := span_singleton_ne_top (by decide : ∀ c : ZMod 25, 5 * c ≠ 1)
  have hdiag : ∃ g₀ : FreeGroup (Fin 2), (ρ g₀).b ∈ I₅ • (⊤ : Submodule (ZMod 25) (ZMod 25)) ∧
      IsUnit (((A.diagCharOne ρ I₅ hI g₀ : (ZMod 25 ⧸ I₅)ˣ) : ZMod 25 ⧸ I₅) -
        ((A.diagCharTwo ρ I₅ hI g₀ : (ZMod 25 ⧸ I₅)ˣ) : ZMod 25 ⧸ I₅)) := by
    refine ⟨g₂, by rw [hg2]; exact Submodule.zero_mem _, ?_⟩
    simp only [GmaTwo.diagCharOne_coe, GmaTwo.diagCharTwo_coe, hg2]; rw [← map_sub]; norm_num
  refine ⟨gmaTwoScale_totalReducibilityIdeal _ _,
    fun I ↦ by dsimp only [I₅]; rw [← gmaTwoScale_totalReducibilityIdeal (ZMod 25) 5]
               exact A.totalReducibilityIdeal_le_iff_trace_splits I,
    A.isTwistedOneCocycle_ribetCocycle ρ I₅ hI,
    A.not_isTwistedCoboundary_ribetCocycle_of_diag_elem ρ I₅ hI
      (span_eq_top_of_one_mem ⟨g₁, by dsimp only; rw [hg1]⟩) (by simpa [I₅] using hI5_ne) hdiag⟩
/-- **Concrete Realization 3 (`2 × 2` GMA over `ℤ`, `p = 3`)**: verifies `I_tot = (3)`,
`span_ℤ(ρ(G)) = ⊤`, exact representation-level reducibility IFF for **every** ideal `I : Ideal ℤ`
(`(3) ≤ I ↔ Tr ∘ ρ mod I = χ₁ + χ₂`), and genuine non-coboundary 1-cocycle mod `(3)`. -/
theorem gmaTwo_int_realization :
    let A := gmaTwoScale ℤ 3; let ρ := freeGroupGmaIntRep
    let I₃ : Ideal ℤ := Ideal.span {(3 : ℤ)}
    let hI : A.totalReducibilityIdeal ≤ I₃ := le_of_eq (gmaTwoScale_totalReducibilityIdeal ℤ 3)
    A.totalReducibilityIdeal = I₃ ∧
      Submodule.span ℤ (Set.range ρ) = ⊤ ∧
      (∀ I : Ideal ℤ, I₃ ≤ I ↔
        ∃ χ₁ χ₂ : FreeGroup (Fin 2) →* ℤ ⧸ I,
          ∀ g, Ideal.Quotient.mk I (A.trace (ρ g)) = χ₁ g + χ₂ g) ∧
      IsTwistedOneCocycle (A.twistChar ρ I₃ hI) (A.ribetCocycle ρ I₃ hI) ∧
      ¬ IsTwistedCoboundary (A.twistChar ρ I₃ hI) (A.ribetCocycle ρ I₃ hI) := by
  intro A ρ I₃ hI
  let g₁ : FreeGroup (Fin 2) := FreeGroup.of 0; let g₂ : FreeGroup (Fin 2) := FreeGroup.of 1
  have hg1 : ρ g₁ = ⟨1, 1, 0, -1⟩ := by simp [ρ, freeGroupGmaIntRep, g₁]
  have hg2 : ρ g₂ = ⟨-1, 0, 1, 1⟩ := by simp [ρ, freeGroupGmaIntRep, g₂]
  let S := Submodule.span ℤ (Set.range ρ)
  have hm : ∀ g, ρ g ∈ S := fun g ↦ Submodule.subset_span ⟨g, rfl⟩
  have he₁_mem : A.e₁ ∈ S :=
    (show A.e₁ = -(ρ (g₁ * g₂) - ρ g₁ + ρ g₂ - ρ 1) by
      rw [map_mul, map_one, hg1, hg2]; ext <;> decide) ▸
    S.neg_mem (S.sub_mem (S.add_mem (S.sub_mem (hm _) (hm _)) (hm _)) (hm _))
  have he₂_mem : A.e₂ ∈ S :=
    (show A.e₂ = ρ 1 - A.e₁ by rw [map_one]; ext <;> decide) ▸ S.sub_mem (hm _) he₁_mem
  have hu_mem : A.upper 1 ∈ S :=
    (show A.upper 1 = ρ g₁ - A.e₁ + A.e₂ by rw [hg1]; ext <;> decide) ▸
      S.add_mem (S.sub_mem (hm _) he₁_mem) he₂_mem
  have hl_mem : A.lower 1 ∈ S :=
    (show A.lower 1 = ρ g₂ + A.e₁ - A.e₂ by rw [hg2]; ext <;> decide) ▸
      S.sub_mem (S.add_mem (hm _) he₁_mem) he₂_mem
  have hspan : S = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [show x = x.a • A.e₁ + x.b • A.upper 1 + x.c • A.lower 1 + x.d • A.e₂ from by
      ext <;> (simp only [GmaTwoElem.add_a, GmaTwoElem.add_b, GmaTwoElem.add_c, GmaTwoElem.add_d,
        GmaTwoElem.smul_a, GmaTwoElem.smul_b, GmaTwoElem.smul_c, GmaTwoElem.smul_d,
        GmaTwo.e₁, GmaTwo.e₂, GmaTwo.upper, GmaTwo.lower, smul_eq_mul]; ring)]
    exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ he₁_mem) (S.smul_mem _ hu_mem))
      (S.smul_mem _ hl_mem)) (S.smul_mem _ he₂_mem)
  have hcomm_tr : A.trace (ρ (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)) = -1 := by
    rw [map_mul, map_mul, map_mul, hg1, hg2,
      map_inv_eq_of_mul_eq_one ρ g₁ (v := ⟨1, 1, 0, -1⟩) (by rw [hg1]; ext <;> decide),
      map_inv_eq_of_mul_eq_one ρ g₂ (v := ⟨-1, 0, 1, 1⟩) (by rw [hg2]; ext <;> decide)]
    unfold GmaTwo.trace; decide
  have hI3_ne : I₃ ≠ ⊤ := span_singleton_ne_top fun c hc ↦ by omega
  refine ⟨gmaTwoScale_totalReducibilityIdeal ℤ 3, hspan, fun I ↦ ⟨fun hle ↦ ?_, ?_⟩,
    A.isTwistedOneCocycle_ribetCocycle ρ I₃ hI,
    A.not_isTwistedCoboundary_ribetCocycle_of_idemp ρ I₃ hI he₁_mem
      (span_eq_top_of_one_mem ⟨g₁, by dsimp only; rw [hg1]⟩) (by simpa [I₃] using hI3_ne)⟩
  · have hle' : A.totalReducibilityIdeal ≤ I := by rwa [gmaTwoScale_totalReducibilityIdeal]
    exact ⟨(A.diagModHomOne I hle').toMonoidHom.comp ρ,
      (A.diagModHomTwo I hle').toMonoidHom.comp ρ,
      fun g ↦ map_add (Ideal.Quotient.mk I) (ρ g).a (ρ g).d⟩
  · rintro ⟨χ₁, χ₂, hsplit⟩; rw [Ideal.span_singleton_le_iff_mem]
    have hc := hsplit (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)
    rw [hcomm_tr, commutator_trace_of_two_chars χ₁ χ₂ g₁ g₂] at hc
    exact Ideal.Quotient.eq_zero_iff_mem.mp <| by
      rw [show (3 : ℤ) = (2 : ℤ) - (-1 : ℤ) by norm_num, map_sub, hc]; simp
/-- **Concrete Realization 4 (`3 × 3` Iwahori GMA over `ℤ` and `ℤ/9ℤ`, `p = 3`)**: verifies
`I_tot = (3)`, `S_4(Tr) = 0`, exact 3-character splitting mod `(3)`, and failure mod `⊥`. -/
theorem iwahori3_realization :
    let GZ := iwahoriGma ℤ 3 3; let G9 := iwahoriGma (ZMod 9) 3 3
    let ρ := freeGroupIwahori3IntRep; let I₃ : Ideal ℤ := Ideal.span {(3 : ℤ)}
    let g₁ : FreeGroup (Fin 2) := FreeGroup.of 0; let g₂ : FreeGroup (Fin 2) := FreeGroup.of 1
    GZ.totalReducibilityIdeal = I₃ ∧
      G9.totalReducibilityIdeal = Ideal.span {(3 : ZMod 9)} ∧
      taylorForm 4 (iwahoriTracePseudochar 3 (3 : ℤ) ρ) ![1, g₁, g₂, g₁ * g₂] = 0 ∧
      (∃ χ : Fin 3 → (FreeGroup (Fin 2) →* ℤ ⧸ I₃),
        ∀ g, Ideal.Quotient.mk I₃ (GZ.trace (ρ g)) = ∑ i : Fin 3, χ i g) ∧
      ¬ (∃ (m : ℕ) (ψ : Fin m → (GmaElem GZ →ₐ[ℤ] ℤ ⧸ (⊥ : Ideal ℤ))),
        ∀ a, Ideal.Quotient.mk (⊥ : Ideal ℤ) (GZ.trace a) = ∑ k : Fin m, ψ k a) := by
  intro GZ G9 ρ I₃ g₁ g₂
  have hIZ : GZ.totalReducibilityIdeal = I₃ := iwahoriGma_totalReducibilityIdeal (by decide) 3
  have hI9 : G9.totalReducibilityIdeal = Ideal.span {(3 : ZMod 9)} :=
    iwahoriGma_totalReducibilityIdeal (by decide) (3 : ZMod 9)
  refine ⟨hIZ, hI9, (iwahoriTracePseudochar 3 (3 : ℤ) ρ).taylorForm_eq_zero ![1, g₁, g₂, g₁ * g₂],
    ⟨fun i ↦ (GZ.diagModHom I₃ (le_of_eq hIZ) i).toMonoidHom.comp ρ, fun g ↦ by
      unfold GenMatrixAlg.trace; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (GZ.diagModHom_apply I₃ (le_of_eq hIZ) i (ρ g)).symm⟩,
    fun hbot ↦ ?_⟩
  have hle := (GZ.totalReducibilityIdeal_le_iff_trace_splits ⊥).mpr hbot
  rw [hIZ, Ideal.span_singleton_le_iff_mem, Ideal.mem_bot] at hle; omega
/-- **Sharp Counterexample 1 (Split diagonal GMA)**: when `φ = 0` (`p = 0`), `I_tot = ⊥` and any
diagonal representation produces the identically zero coboundary cocycle. -/
theorem counterexample_split_diagonal_gma :
    let A := gmaTwoScale ℤ 0
    let ρ : Multiplicative ℤ →* GmaTwoElem A :=
      { toFun := fun n ↦ ⟨1, 0, 0, (((-1 : ℤˣ) ^ Multiplicative.toAdd n : ℤˣ) : ℤ)⟩
        map_one' := by simp; rfl
        map_mul' := fun x y ↦ GmaTwoElem.ext (by simp) (by simp) (by simp) (by
          change (((-1 : ℤˣ) ^ Multiplicative.toAdd (x * y) : ℤˣ) : ℤ) =
            0 * 0 * 0 + (((-1 : ℤˣ) ^ Multiplicative.toAdd x : ℤˣ) : ℤ) *
              (((-1 : ℤˣ) ^ Multiplicative.toAdd y : ℤˣ) : ℤ)
          rw [toAdd_mul, zpow_add, Units.val_mul]; ring) }
    let hI : A.totalReducibilityIdeal ≤ ⊥ := by simp [A]
    A.totalReducibilityIdeal = ⊥ ∧ (∀ g, A.ribetCocycle ρ ⊥ hI g = 0) ∧
      IsTwistedCoboundary (A.twistChar ρ ⊥ hI) (A.ribetCocycle ρ ⊥ hI) := by
  intro A ρ hI
  have hzero : ∀ g, A.ribetCocycle ρ ⊥ hI g = 0 := fun g ↦ by
    unfold GmaTwo.ribetCocycle
    rw [show (ρ g).b = 0 from rfl, Submodule.Quotient.mk_zero, smul_zero]
  exact ⟨by simp [A], hzero, ⟨0, fun g ↦ by rw [hzero g, smul_zero, sub_zero]⟩⟩
/-- **Sharp Counterexample 2 (Ideal not containing `I_tot` breaks character-sum splitting)**:
for `A = gmaTwoScale (ZMod 9) 3`, `I = ⊥` fails `I_tot ≤ ⊥`, and the trace of
`freeGroupGmaZMod9Rep` does NOT split as a sum of two characters (`Tr([g₁, g₂]) = 8 ≠ 2`). -/
theorem counterexample_ideal_not_containing_reducibility :
    let A := gmaTwoScale (ZMod 9) 3; let ρ := freeGroupGmaZMod9Rep
    let g₁ : FreeGroup (Fin 2) := FreeGroup.of 0; let g₂ : FreeGroup (Fin 2) := FreeGroup.of 1
    ¬ (A.totalReducibilityIdeal ≤ ⊥) ∧ A.trace (ρ (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)) = 8 ∧
      ¬ (∃ χ₁ χ₂ : FreeGroup (Fin 2) →* ZMod 9, ∀ g, A.trace (ρ g) = χ₁ g + χ₂ g) := by
  intro A ρ g₁ g₂
  have hnotle : ¬ (A.totalReducibilityIdeal ≤ ⊥) := by
    rw [gmaTwoScale_totalReducibilityIdeal, Ideal.span_singleton_le_iff_mem, Ideal.mem_bot]; decide
  have htr : A.trace (ρ (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)) = 8 := by
    have hg1 : ρ g₁ = ⟨1, 1, 0, 2⟩ := by simp [ρ, freeGroupGmaZMod9Rep, g₁]
    have hg2 : ρ g₂ = ⟨2, 0, 1, 1⟩ := by simp [ρ, freeGroupGmaZMod9Rep, g₂]
    rw [map_mul, map_mul, map_mul, hg1, hg2,
      map_inv_eq_of_mul_eq_one ρ g₁ (v := ⟨1, 4, 0, 5⟩) (by rw [hg1]; ext <;> decide),
      map_inv_eq_of_mul_eq_one ρ g₂ (v := ⟨5, 0, 4, 1⟩) (by rw [hg2]; ext <;> decide)]
    unfold GmaTwo.trace; decide
  refine ⟨hnotle, htr, fun ⟨χ₁, χ₂, hsplit⟩ ↦ ?_⟩
  have hc := hsplit (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)
  rw [htr, commutator_trace_of_two_chars χ₁ χ₂ g₁ g₂] at hc
  exact (by decide : (8 : ZMod 9) ≠ 2) hc
/-- **Sharp Counterexample 3 (Equal characters `χ₁ = χ₂` and unadaptedness)**:
(a) when `χ₁ = χ₂ = 1` on `Multiplicative (ZMod 2)` over `ZMod 3`, every twisted `1`-cocycle is
identically zero (a coboundary) and `e₁ ∉ span(ρ(G))`; (b) for `χ₁ ≠ χ₂`, conjugating a diagonal
rep gives spanning upper-right entries whose Ribet cocycle IS a coboundary (adaptedness is
essential). -/
theorem counterexample_equal_chars_and_unadapted :
    let A := gmaTwoScale (ZMod 3) 0; let G₂ := Multiplicative (ZMod 2)
    let hI : A.totalReducibilityIdeal ≤ ⊥ := by simp [A]
    let ρ_eq : G₂ →* GmaTwoElem A := ⟨⟨fun _ ↦ 1, rfl⟩, fun _ _ ↦ (one_mul 1).symm⟩
    let χ₁ : G₂ →* ZMod 3 := ⟨⟨fun _ ↦ 1, rfl⟩, fun _ _ ↦ (one_mul 1).symm⟩
    let χ₂ : G₂ →* ZMod 3 :=
      { toFun := fun x ↦ if x = 1 then 1 else -1, map_one' := by simp
        map_mul' := fun x y ↦ by
          rw [show x = Multiplicative.ofAdd (Multiplicative.toAdd x) from rfl,
            show y = Multiplicative.ofAdd (Multiplicative.toAdd y) from rfl]
          generalize Multiplicative.toAdd x = a; generalize Multiplicative.toAdd y = b
          fin_cases a <;> fin_cases b <;> decide }
    let ρ_conj : G₂ →* GmaTwoElem A :=
      { toFun := fun g ↦ ⟨χ₁ g, χ₂ g - χ₁ g, 0, χ₂ g⟩
        map_one' := by
          rw [GmaTwoElem.one_def]; exact GmaTwoElem.ext rfl (by simp [χ₁, χ₂]) rfl (by simp [χ₂])
        map_mul' := fun x y ↦ GmaTwoElem.ext
          (by change χ₁ (x * y) = χ₁ x * χ₁ y + 0 * (χ₂ x - χ₁ x) * 0; simp [map_mul])
          (by change χ₂ (x * y) - χ₁ (x * y) = χ₁ x * (χ₂ y - χ₁ y) + χ₂ y * (χ₂ x - χ₁ x)
              simp only [map_mul]; ring)
          (by simp)
          (by change χ₂ (x * y) = 0 * (χ₂ y - χ₁ y) * 0 + χ₂ x * χ₂ y; simp [map_mul]) }
    (A.diagCharOne ρ_eq ⊥ hI = A.diagCharTwo ρ_eq ⊥ hI ∧
      A.e₁ ∉ Submodule.span (ZMod 3) (Set.range ρ_eq) ∧
      ∀ c : G₂ → ZMod 3, IsTwistedOneCocycle (1 : G₂ →* (ZMod 3)ˣ) c →
        IsTwistedCoboundary (1 : G₂ →* (ZMod 3)ˣ) c) ∧
    (A.diagCharOne ρ_conj ⊥ hI ≠ A.diagCharTwo ρ_conj ⊥ hI ∧
      Submodule.span (ZMod 3) (Set.range fun g ↦ (ρ_conj g).b) = ⊤ ∧
      IsTwistedCoboundary (A.twistChar ρ_conj ⊥ hI) (A.ribetCocycle ρ_conj ⊥ hI)) := by
  intro A G₂ hI ρ_eq χ₁ χ₂ ρ_conj
  have hρeq : A.diagCharOne ρ_eq ⊥ hI = A.diagCharTwo ρ_eq ⊥ hI :=
    MonoidHom.ext fun g ↦ Units.ext (by simp [ρ_eq])
  have he1_not : A.e₁ ∉ Submodule.span (ZMod 3) (Set.range ρ_eq) := fun hmem ↦
    A.diagCharOne_ne_diagCharTwo_of_idemp ρ_eq ⊥ hI bot_ne_top hmem hρeq
  have hc_triv : ∀ c : G₂ → ZMod 3, IsTwistedOneCocycle (1 : G₂ →* (ZMod 3)ˣ) c →
      IsTwistedCoboundary (1 : G₂ →* (ZMod 3)ˣ) c := fun c hc ↦ ⟨0, fun g ↦ by
    have hsq : g * g = 1 := by
      rw [show g = Multiplicative.ofAdd (Multiplicative.toAdd g) from rfl]
      generalize Multiplicative.toAdd g = a; fin_cases a <;> decide
    have h2 : c g + c g = 0 := by have h := hc g g; rw [hsq, hc.map_one] at h; simpa using h.symm
    have h := congrArg (fun z : ZMod 3 ↦ (2 : ZMod 3) * z) (show (2 : ZMod 3) * c g = 0 by
      linear_combination h2)
    rw [mul_zero, ← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul] at h; simp [h]⟩
  let g₀ : G₂ := Multiplicative.ofAdd (1 : ZMod 2)
  have hg₀_ne : g₀ ≠ 1 := fun h ↦
    (by decide : (1 : ZMod 2) ≠ 0) (by simpa [g₀] using congrArg Multiplicative.toAdd h)
  have hχ_ne : A.diagCharOne ρ_conj ⊥ hI ≠ A.diagCharTwo ρ_conj ⊥ hI := fun heq ↦ by
    have h := congrArg (fun f : G₂ →* (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ ↦ Units.val (f g₀)) heq
    simp only [GmaTwo.diagCharOne_coe, GmaTwo.diagCharTwo_coe, ρ_conj, MonoidHom.coe_mk,
      OneHom.coe_mk, χ₁, χ₂, hg₀_ne, ↓reduceIte] at h
    have hdiff : ((1 : ZMod 3) - (-1 : ZMod 3)) ∈ (⊥ : Ideal (ZMod 3)) := Ideal.Quotient.eq.mp h
    rw [Ideal.mem_bot] at hdiff; exact (by decide : (1 : ZMod 3) - (-1 : ZMod 3) ≠ 0) hdiff
  have hb_span : Submodule.span (ZMod 3) (Set.range fun g ↦ (ρ_conj g).b) = ⊤ :=
    span_eq_top_of_one_mem ⟨g₀, by
      change (if g₀ = 1 then (1 : ZMod 3) else -1) - 1 = 1; simp only [hg₀_ne, ↓reduceIte]; decide⟩
  have hcob : IsTwistedCoboundary (A.twistChar ρ_conj ⊥ hI) (A.ribetCocycle ρ_conj ⊥ hI) := by
    let N : Submodule (ZMod 3) (ZMod 3) := (⊥ : Ideal (ZMod 3)) • ⊤
    refine ⟨Submodule.Quotient.mk (p := N) (-1 : ZMod 3), fun g ↦ ?_⟩; unfold GmaTwo.ribetCocycle
    have htw : ((A.twistChar ρ_conj ⊥ hI g : (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) : _) =
        Ideal.Quotient.mk (⊥ : Ideal (ZMod 3)) (χ₁ g * χ₂ g⁻¹) := by
      rw [GmaTwo.twistChar, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, ← map_inv,
        GmaTwo.diagCharOne_coe, GmaTwo.diagCharTwo_coe, ← map_mul]; rfl
    have hd_inv : χ₂ g⁻¹ * χ₂ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [htw, GmaTwo.diagCharTwo_coe]
    change Submodule.Quotient.mk (p := N) (χ₂ g⁻¹ * (χ₂ g - χ₁ g)) =
      Submodule.Quotient.mk (p := N) ((χ₁ g * χ₂ g⁻¹) * (-1 : ZMod 3)) -
        Submodule.Quotient.mk (p := N) (-1 : ZMod 3)
    rw [← Submodule.Quotient.mk_sub]; congr 1; linear_combination hd_inv
  exact ⟨⟨hρeq, he1_not, hc_triv⟩, ⟨hχ_ne, hb_span, hcob⟩⟩
end ConcreteRealizations

end PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility
