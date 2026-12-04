/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathSimplex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal `C_ℓ`-Equivariant Steenrod Diagonal and `c_1 ≠ 0`

Building on `GlWreathSimplex`, this module constructs the universal `C_ℓ`-equivariant Steenrod
diagonal `steenrodVal k ℓ s q ∈ ((SimplexN k q).pow ℓ)_{s + q}` and its descent `normBarSteenrod`
to `NormBar k G`, proving:

1. **Cyclic Resolution Differential Operator (`cycDiffOp`, `cycDiffOp_comp`)**:
   The alternating `t - 1` / `N = ∑_{i < ℓ} t^i` operator on `C.pow ℓ`, commuting with `powDiff`
   and `BasisHom.pow`.
2. **Universal Steenrod Diagonal (`steenrodVal`, `steenrodVal_diff_and_degen`)**:
   Simultaneous strong induction proving both the exact `R ⊗ SimplexN` boundary equation and
   degeneracy vanishing under every `degenHom i`.
3. **Non-Vanishing `steenrodConst ℓ 1 ≠ 0` and Normalized Bar Descent (`normBarSteenrod`)**:
   Proves free-orbit exactness `cycDiffOp_exact_of_free`, deduces `steenrodConst ℓ 1 ≠ 0` for
   every prime `ℓ`, and descends `steenrodVal` to the `G`-equivariant chain map `normBarSteenrod`
   on `NormBar k G` with exact top-degree evaluation `normBarSteenrod_top`.

## References

* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Math. Studies **50**,
  Princeton Univ. Press, 1962, Ch. VII.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

section SteenrodDiagonal

section CycDiffOp
variable {k : Type} [CommRing k]

/-! ### 1. Cyclic Resolution Operator `cycDiffOp` -/

/-- Cyclic resolution differential operator on `C.pow ℓ`: `t - 1` when `Even s`
(`∂_R : R_{s+1} → R_s` for odd `s + 1`), and `N = ∑_{i < ℓ} t^i` when `¬ Even s`. -/
@[expose] def cycDiffOp (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (s n : ℕ) :
    ((C.pow ℓ).B n →₀ k) →ₗ[k] ((C.pow ℓ).B n →₀ k) :=
  if Even s then
    C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ)) n - LinearMap.id
  else
    ∑ i ∈ Finset.range ℓ, C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ i)) n

theorem cycDiffOp_eq (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (s n : ℕ) :
    cycDiffOp C ℓ s n =
      if Even s then
        C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ)) n - LinearMap.id
      else
        ∑ i ∈ Finset.range ℓ, C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ i)) n := rfl

theorem cycDiffOp_comm_diff (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (s n : ℕ)
    (z : (C.pow ℓ).B (n + 1) →₀ k) :
    (C.pow ℓ).diffLin n (cycDiffOp C ℓ s (n + 1) z) =
      cycDiffOp C ℓ s n ((C.pow ℓ).diffLin n z) := by
  unfold cycDiffOp
  split_ifs
  · simp [C.powShiftLin_comm]
  · simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum, C.powShiftLin_comm]

theorem cycDiffOp_comm_powHom {C D : BasisComplex k} (f : BasisHom C D) (ℓ : ℕ) [NeZero ℓ]
    (s n : ℕ) (z : (C.pow ℓ).B n →₀ k) :
    (f.pow ℓ).toLin n (cycDiffOp C ℓ s n z) = cycDiffOp D ℓ s n ((f.pow ℓ).toLin n z) := by
  unfold cycDiffOp
  split_ifs
  · simp [f.pow_shift]
  · simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum, f.pow_shift]

theorem cycDiffOp_comp (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (s n : ℕ)
    (z : (C.pow ℓ).B n →₀ k) :
    cycDiffOp C ℓ s n (cycDiffOp C ℓ (s + 1) n z) = 0 := by
  have hpow_ℓ : cyclicGrpGen ℓ ^ ℓ = 1 := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_cyclicGrpGen]
  have hshift_N : C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ)) n
      (∑ i ∈ Finset.range ℓ, C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ i)) n z) =
      ∑ i ∈ Finset.range ℓ, C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ i)) n z := by
    rw [map_sum]
    have hmul : ∀ i : ℕ,
        C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ)) n
          (C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ i)) n z) =
        C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ (i + 1))) n z := fun i ↦ by
      rw [← C.powShiftLin_mul, ← cyclicShiftPerm_mul, pow_succ']
    simp_rw [hmul]
    have hrange : ∀ (m : ℕ) (f : ℕ → ((C.pow ℓ).B n →₀ k)),
        f m = f 0 → 0 < m → ∑ i ∈ Finset.range m, f (i + 1) = ∑ i ∈ Finset.range m, f i := by
      intro m f hper hm
      cases m with
      | zero => omega
      | succ m => rw [Finset.sum_range_succ, Finset.sum_range_succ', hper, add_comm]
    exact hrange ℓ (fun i ↦ C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ i)) n z)
      (by rw [hpow_ℓ, pow_zero]) (NeZero.pos ℓ)
  unfold cycDiffOp
  by_cases hs : Even s
  · have hs1 : ¬ Even (s + 1) := Nat.even_add_one.not_left.mpr hs
    simp only [hs, hs1, ↓reduceIte, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.coe_sum, Finset.sum_apply, hshift_N, sub_self]
  · have hs1 : Even (s + 1) := Nat.even_add_one.mpr hs
    rw [ite_eq_right hs, ite_eq_left hs1, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.coe_sum, Finset.sum_apply]
    simp_rw [map_sub]
    rw [Finset.sum_sub_distrib]
    have hcomm : ∀ i : ℕ,
        C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ i)) n
          (C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ)) n z) =
        C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ (i + 1))) n z := fun i ↦ by
      rw [← C.powShiftLin_mul, ← cyclicShiftPerm_mul, pow_succ]
    simp_rw [hcomm]
    have hrange : ∀ (m : ℕ) (f : ℕ → ((C.pow ℓ).B n →₀ k)),
        f m = f 0 → 0 < m → ∑ i ∈ Finset.range m, f (i + 1) = ∑ i ∈ Finset.range m, f i := by
      intro m f hper hm
      cases m with
      | zero => omega
      | succ m => rw [Finset.sum_range_succ, Finset.sum_range_succ', hper, add_comm]
    rw [hrange ℓ (fun i ↦ C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ i)) n z)
      (by rw [hpow_ℓ, pow_zero]) (NeZero.pos ℓ), sub_self]

theorem cycDiffOp_add_two (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (s n : ℕ) :
    cycDiffOp C ℓ (s + 2) n = cycDiffOp C ℓ s n := by
  unfold cycDiffOp; simp [Nat.even_add]

end CycDiffOp

/-! ### 2. Universal Steenrod Diagonal `steenrodVal` -/

/-- Cast along `a = b` on `((SimplexN k q).pow ℓ).B _ →₀ k`. -/
@[expose] def simplexPowCast (k : Type) [CommRing k] (ℓ q : ℕ) [NeZero ℓ] {a b : ℕ} (h : a = b)
    (z : ((SimplexN k q).pow ℓ).B a →₀ k) : ((SimplexN k q).pow ℓ).B b →₀ k :=
  h ▸ z

@[simp]
theorem simplexPowCast_rfl (k : Type) [CommRing k] (ℓ q a : ℕ) [NeZero ℓ]
    (z : ((SimplexN k q).pow ℓ).B a →₀ k) :
    simplexPowCast k ℓ q rfl z = z := rfl

private lemma simplexPowCast_trans (k : Type) [CommRing k] (ℓ q : ℕ) [NeZero ℓ]
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : ((SimplexN k q).pow ℓ).B a →₀ k) :
    simplexPowCast k ℓ q h2 (simplexPowCast k ℓ q h1 z) =
      simplexPowCast k ℓ q (h1.trans h2) z := by
  subst h1; subst h2; rfl

private lemma simplexPowCast_zero (k : Type) [CommRing k] (ℓ q : ℕ) [NeZero ℓ]
    {a b : ℕ} (h : a = b) :
    simplexPowCast k ℓ q h (0 : ((SimplexN k q).pow ℓ).B a →₀ k) = 0 := by
  subst h; rfl

private lemma simplexPowCast_add (k : Type) [CommRing k] (ℓ q : ℕ) [NeZero ℓ]
    {a b : ℕ} (h : a = b) (u v : ((SimplexN k q).pow ℓ).B a →₀ k) :
    simplexPowCast k ℓ q h (u + v) =
      simplexPowCast k ℓ q h u + simplexPowCast k ℓ q h v := by
  subst h; rfl

private lemma simplexPowCast_zsmul (k : Type) [CommRing k] (ℓ q : ℕ) [NeZero ℓ]
    {a b : ℕ} (h : a = b) (c : ℤ) (z : ((SimplexN k q).pow ℓ).B a →₀ k) :
    simplexPowCast k ℓ q h (c • z) = c • simplexPowCast k ℓ q h z := by
  subst h; rfl

private lemma simplexPowCast_sum (k : Type) [CommRing k] (ℓ q : ℕ) [NeZero ℓ]
    {ι : Type} (s : Finset ι) {a b : ℕ} (h : a = b)
    (f : ι → ((SimplexN k q).pow ℓ).B a →₀ k) :
    simplexPowCast k ℓ q h (∑ i ∈ s, f i) = ∑ i ∈ s, simplexPowCast k ℓ q h (f i) := by
  subst h; rfl

private lemma eqRec_trans {F : ℕ → Type} {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : F a) :
    h2 ▸ (h1 ▸ z) = (h1.trans h2) ▸ z := by
  subst h1; subst h2; rfl

private lemma eqRec_add {F : ℕ → Type} [∀ n, AddCommGroup (F n)] {a b : ℕ} (h : a = b)
    (u v : F a) : h ▸ (u + v) = (h ▸ u) + (h ▸ v) := by
  subst h; rfl

private lemma eqRec_zsmul {F : ℕ → Type} [∀ n, AddCommGroup (F n)] {a b : ℕ} (h : a = b)
    (c : ℤ) (z : F a) : h ▸ (c • z) = c • (h ▸ z) := by
  subst h; rfl

private lemma eqRec_sum {F : ℕ → Type} [∀ n, AddCommGroup (F n)] {ι : Type} (s : Finset ι)
    {a b : ℕ} (h : a = b) (f : ι → F a) :
    h ▸ (∑ i ∈ s, f i) = ∑ i ∈ s, (h ▸ f i) := by
  subst h; rfl

/-- Universal Steenrod diagonal `steenrodVal k ℓ s q ∈ ((SimplexN k q).pow ℓ)_{s + q}` defined by
strong recursion on `s + q` via the telescoping simplex contraction. -/
def steenrodVal (k : Type) [CommRing k] (ℓ : ℕ) [NeZero ℓ] :
    (s q : ℕ) → ((SimplexN k q).pow ℓ).B (s + q) →₀ k
  | 0, 0 => Finsupp.single ⟨fun _ ↦ ⟨0, simplexTop 0⟩, by simp⟩ (1 : k)
  | _ + 1, 0 => 0
  | 0, q + 1 =>
    simplexPowCast k ℓ (q + 1) (zero_add (q + 1)).symm
      (((simplexContraction k (q + 1)).pow ℓ).homLin q
        (∑ j : Fin (q + 2), ((-1 : ℤ) ^ j.val) •
          ((simplexMap k (faceHom j)).pow ℓ).toLin q
            (simplexPowCast k ℓ q (zero_add q) (steenrodVal k ℓ 0 q))))
  | s + 1, q + 1 =>
    simplexPowCast k ℓ (q + 1) (by omega : (s + (q + 1)) + 1 = (s + 1) + (q + 1))
      (((simplexContraction k (q + 1)).pow ℓ).homLin (s + (q + 1))
        (cycDiffOp (SimplexN k (q + 1)) ℓ s (s + (q + 1)) (steenrodVal k ℓ s (q + 1)) +
          ((-1 : ℤ) ^ (s + 1)) • ∑ j : Fin (q + 2), ((-1 : ℤ) ^ j.val) •
            simplexPowCast k ℓ (q + 1) (by omega : (s + 1) + q = s + (q + 1))
              (((simplexMap k (faceHom j)).pow ℓ).toLin ((s + 1) + q)
                (steenrodVal k ℓ (s + 1) q))))
termination_by s q => s + q

/-- Expected `R ⊗ SimplexN` boundary of `steenrodVal k ℓ s q` in degree `s + q - 1`. -/
@[expose] def steenrodBdry (k : Type) [CommRing k] (ℓ : ℕ) [NeZero ℓ] :
    (s q : ℕ) → ((SimplexN k q).pow ℓ).B (s + q - 1) →₀ k
  | 0, 0 => 0
  | _ + 1, 0 => 0
  | 0, q + 1 =>
    simplexPowCast k ℓ (q + 1) (by omega : q = 0 + (q + 1) - 1)
      (∑ j : Fin (q + 2), ((-1 : ℤ) ^ j.val) •
        ((simplexMap k (faceHom j)).pow ℓ).toLin q
          (simplexPowCast k ℓ q (zero_add q) (steenrodVal k ℓ 0 q)))
  | s + 1, q + 1 =>
    simplexPowCast k ℓ (q + 1) (by omega : s + (q + 1) = (s + 1) + (q + 1) - 1)
      (cycDiffOp (SimplexN k (q + 1)) ℓ s (s + (q + 1)) (steenrodVal k ℓ s (q + 1)) +
        ((-1 : ℤ) ^ (s + 1)) • ∑ j : Fin (q + 2), ((-1 : ℤ) ^ j.val) •
          simplexPowCast k ℓ (q + 1) (by omega : (s + 1) + q = s + (q + 1))
            (((simplexMap k (faceHom j)).pow ℓ).toLin ((s + 1) + q)
              (steenrodVal k ℓ (s + 1) q)))

private lemma simplexPowCast_diffLin (k : Type) [CommRing k] (ℓ q : ℕ) [NeZero ℓ]
    {a b : ℕ} (h : a + 1 = b + 1) (z : ((SimplexN k q).pow ℓ).B (a + 1) →₀ k) :
    ((SimplexN k q).pow ℓ).diffLin b (simplexPowCast k ℓ q h z) =
      simplexPowCast k ℓ q (by omega : a = b) (((SimplexN k q).pow ℓ).diffLin a z) := by
  have hab : a = b := by omega
  subst hab; rfl

private lemma simplexPowCast_powMap (k : Type) [CommRing k] (ℓ q q' : ℕ) [NeZero ℓ]
    (α : Fin (q + 1) →o Fin (q' + 1)) {a b : ℕ} (h : a = b)
    (z : ((SimplexN k q).pow ℓ).B a →₀ k) :
    ((simplexMap k α).pow ℓ).toLin b (simplexPowCast k ℓ q h z) =
      simplexPowCast k ℓ q' h (((simplexMap k α).pow ℓ).toLin a z) := by
  subst h; rfl

private lemma simplexPowCast_cycDiffOp (k : Type) [CommRing k] (ℓ q s : ℕ) [NeZero ℓ]
    {a b : ℕ} (h : a = b) (z : ((SimplexN k q).pow ℓ).B a →₀ k) :
    cycDiffOp (SimplexN k q) ℓ s b (simplexPowCast k ℓ q h z) =
      simplexPowCast k ℓ q h (cycDiffOp (SimplexN k q) ℓ s a z) := by
  subst h; rfl

private lemma simplex_double_face_sum_zero (k : Type) [CommRing k] (ℓ q m : ℕ) [NeZero ℓ]
    (z : ((SimplexN k q).pow ℓ).B m →₀ k) :
    ∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
      ∑ t : Fin (q + 2), ((-1 : ℤ) ^ t.val) •
        ((simplexMap k ((faceHom j).comp (faceHom t))).pow ℓ).toLin m z = 0 := by
  classical
  have hcan := simplicial_sum_cancel q (id : Fin (q + 3) → Fin (q + 3))
    fun g ↦ if hg : Monotone g then ((simplexMap k ⟨g, hg⟩).pow ℓ).toLin m z else 0
  refine Eq.trans ?_ hcan
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hm : Monotone (id ∘ j.succAbove ∘ t.succAbove) :=
    (Fin.succAboveOrderEmb j).strictMono.monotone.comp
      (Fin.succAboveOrderEmb t).strictMono.monotone
  rw [smul_smul, ← pow_add, dite_eq_left hm]
  rfl

/-- Simultaneous strong induction proving BOTH:
1. `∂(steenrodVal k ℓ s q) = steenrodBdry k ℓ s q` (chain-map equation), and
2. `((simplexMap k (degenHom i)).pow ℓ)(steenrodVal k ℓ s q) = 0` (degeneracy vanishing). -/
theorem steenrodVal_diff_and_degen (k : Type) [CommRing k] (ℓ : ℕ) [NeZero ℓ] :
    ∀ N s q : ℕ, s + q = N →
      (∀ (hpos : 0 < s + q),
        ((SimplexN k q).pow ℓ).diffLin (s + q - 1)
          (simplexPowCast k ℓ q (by omega : s + q = (s + q - 1) + 1) (steenrodVal k ℓ s q)) =
          steenrodBdry k ℓ s q) ∧
      (∀ (q' : ℕ) (hq : q = q' + 1) (i : Fin (q' + 1)),
        ((simplexMap k (degenHom i)).pow ℓ).toLin (s + q)
          (hq ▸ steenrodVal k ℓ s q) = 0) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro s q hsq
    constructor
    · intro hpos
      match s, q with
      | 0, 0 => omega
      | s + 1, 0 =>
        simp only [steenrodVal, steenrodBdry, simplexPowCast_zero, map_zero]
      | 0, q + 1 =>
        simp only [steenrodVal, steenrodBdry]
        rw [simplexPowCast_trans, simplexPowCast_diffLin]
        congr 1
        cases q with
        | zero =>
          rw [((simplexContraction k 1).pow ℓ).diffLin_homLin_zero]
          have haug0 : ((simplexContraction k 1).pow ℓ).augLin
              (∑ j : Fin 2, ((-1 : ℤ) ^ j.val) •
                ((simplexMap k (faceHom j)).pow ℓ).toLin 0
                  (simplexPowCast k ℓ 0 (zero_add 0) (steenrodVal k ℓ 0 0))) = 0 := by
            rw [map_sum, Fin.sum_univ_two]
            simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
              map_neg, steenrodVal, simplexPowCast_rfl]
            have hface : ∀ j : Fin 2,
                ((simplexContraction k 1).pow ℓ).augLin
                  (((simplexMap k (faceHom j)).pow ℓ).toLin 0
                    (Finsupp.single ⟨fun _ ↦ ⟨0, simplexTop 0⟩, by simp⟩ (1 : k))) = 1 := fun j ↦ by
              rw [BasisHom.toLin_single, one_smul]
              have hsm : StrictMono (faceHom j ∘ (simplexTop 0).1) :=
                (Fin.succAboveOrderEmb j).strictMono.comp (simplexTop 0).2
              have hev : (simplexMap k (faceHom j)).map 0 (simplexTop 0) =
                  Finsupp.single (⟨faceHom j ∘ (simplexTop 0).1, hsm⟩ :
                    SimplexBasis 1 0) (1 : k) := by
                rw [simplexMap_map, dite_eq_left hsm]
              change ((simplexContraction k 1).pow ℓ).augLin
                (powTensor (fun _ ↦ 0) (by simp)
                  (fun _ ↦ (simplexMap k (faceHom j)).map 0 (simplexTop 0))) = 1
              simp_rw [hev]
              rw [powTensor_single, Finset.prod_const_one, BasisContraction.augLin_single, one_mul]
              exact Finset.prod_eq_one fun _ _ ↦ rfl
            rw [hface 0, hface 1, add_neg_cancel]
          rw [haug0, Finsupp.single_zero, sub_zero]
        | succ q =>
          have hcycle : ((SimplexN k (q + 2)).pow ℓ).diffLin q
              (∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
                ((simplexMap k (faceHom j)).pow ℓ).toLin (q + 1)
                  (simplexPowCast k ℓ (q + 1) (zero_add (q + 1))
                    (steenrodVal k ℓ 0 (q + 1)))) = 0 := by
            rw [map_sum]
            have hstep : ∀ j : Fin (q + 3),
                ((SimplexN k (q + 2)).pow ℓ).diffLin q
                  (((-1 : ℤ) ^ j.val) •
                    ((simplexMap k (faceHom j)).pow ℓ).toLin (q + 1)
                      (simplexPowCast k ℓ (q + 1) (zero_add (q + 1))
                        (steenrodVal k ℓ 0 (q + 1)))) =
                ((-1 : ℤ) ^ j.val) • ∑ t : Fin (q + 2), ((-1 : ℤ) ^ t.val) •
                  ((simplexMap k ((faceHom j).comp (faceHom t))).pow ℓ).toLin q
                    (simplexPowCast k ℓ q (zero_add q) (steenrodVal k ℓ 0 q)) := fun j ↦ by
              rw [map_zsmul, BasisHom.diffLin_toLin]
              have hih := (ih (q + 1) (by omega) 0 (q + 1) (by omega)).1 (by omega)
              simp only [steenrodBdry] at hih
              have hih' : ((SimplexN k (q + 1)).pow ℓ).diffLin q
                  (simplexPowCast k ℓ (q + 1) (zero_add (q + 1)) (steenrodVal k ℓ 0 (q + 1))) =
                  ∑ t : Fin (q + 2), ((-1 : ℤ) ^ t.val) •
                    ((simplexMap k (faceHom t)).pow ℓ).toLin q
                      (simplexPowCast k ℓ q (zero_add q) (steenrodVal k ℓ 0 q)) := by
                have h := congrArg (simplexPowCast k ℓ (q + 1) (by omega : 0 + (q + 1) - 1 = q)) hih
                rw [← simplexPowCast_diffLin k ℓ (q + 1) (by omega), simplexPowCast_trans,
                  simplexPowCast_trans, simplexPowCast_rfl] at h
                exact h
              rw [hih', map_sum]; congr 1
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [map_zsmul, ← BasisHom.pow_comp, ← simplexMap_comp_hom]
            simp_rw [hstep]
            exact simplex_double_face_sum_zero k ℓ q q
              (simplexPowCast k ℓ q (zero_add q) (steenrodVal k ℓ 0 q))
          have hcs := ((simplexContraction k (q + 2)).pow ℓ).diffLin_homLin_succ q
            (∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
              ((simplexMap k (faceHom j)).pow ℓ).toLin (q + 1)
                (simplexPowCast k ℓ (q + 1) (zero_add (q + 1)) (steenrodVal k ℓ 0 (q + 1))))
          rw [hcycle, map_zero, add_zero] at hcs
          exact hcs
      | s + 1, q + 1 =>
        simp only [steenrodVal, steenrodBdry]
        rw [simplexPowCast_trans, simplexPowCast_diffLin]
        congr 1
        set B := cycDiffOp (SimplexN k (q + 1)) ℓ s (s + (q + 1)) (steenrodVal k ℓ s (q + 1)) +
          ((-1 : ℤ) ^ (s + 1)) • ∑ j : Fin (q + 2), ((-1 : ℤ) ^ j.val) •
            simplexPowCast k ℓ (q + 1) (by omega : (s + 1) + q = s + (q + 1))
              (((simplexMap k (faceHom j)).pow ℓ).toLin ((s + 1) + q)
                (steenrodVal k ℓ (s + 1) q))
        have hcycle : ((SimplexN k (q + 1)).pow ℓ).diffLin (s + q)
            (simplexPowCast k ℓ (q + 1) (by omega : s + (q + 1) = (s + q) + 1) B) = 0 := by
          have hadd_c : simplexPowCast k ℓ (q + 1) (by omega : s + (q + 1) = (s + q) + 1) B =
              cycDiffOp (SimplexN k (q + 1)) ℓ s ((s + q) + 1)
                (simplexPowCast k ℓ (q + 1) (by omega) (steenrodVal k ℓ s (q + 1))) +
              ((-1 : ℤ) ^ (s + 1)) • ∑ j : Fin (q + 2), ((-1 : ℤ) ^ j.val) •
                simplexPowCast k ℓ (q + 1) (by omega : (s + 1) + q = (s + q) + 1)
                  (((simplexMap k (faceHom j)).pow ℓ).toLin ((s + 1) + q)
                    (steenrodVal k ℓ (s + 1) q)) := by
            dsimp only [B]
            rw [simplexPowCast_add, ← simplexPowCast_cycDiffOp, simplexPowCast_zsmul,
              simplexPowCast_sum]
            congr 2
          rw [hadd_c, map_add, cycDiffOp_comm_diff, map_zsmul, map_sum]
          have hih1 := (ih (s + (q + 1)) (by omega) s (q + 1) rfl).1 (by omega)
          have hih1' : ((SimplexN k (q + 1)).pow ℓ).diffLin (s + q)
              (simplexPowCast k ℓ (q + 1) (by omega) (steenrodVal k ℓ s (q + 1))) =
              simplexPowCast k ℓ (q + 1) (by omega) (steenrodBdry k ℓ s (q + 1)) := by
            have h := congrArg
              (simplexPowCast k ℓ (q + 1) (by omega : s + (q + 1) - 1 = s + q)) hih1
            rw [← simplexPowCast_diffLin k ℓ (q + 1) (by omega), simplexPowCast_trans] at h
            exact h
          rw [hih1', simplexPowCast_cycDiffOp]
          have hsecond : ∑ j : Fin (q + 2), ((SimplexN k (q + 1)).pow ℓ).diffLin (s + q)
              (((-1 : ℤ) ^ j.val) •
                simplexPowCast k ℓ (q + 1) (by omega : (s + 1) + q = (s + q) + 1)
                  (((simplexMap k (faceHom j)).pow ℓ).toLin ((s + 1) + q)
                    (steenrodVal k ℓ (s + 1) q))) =
              ∑ j : Fin (q + 2), ((-1 : ℤ) ^ j.val) •
                ((simplexMap k (faceHom j)).pow ℓ).toLin (s + q)
                  (simplexPowCast k ℓ q (by omega : (s + 1) + q - 1 = s + q)
                    (steenrodBdry k ℓ (s + 1) q)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_zsmul, ← simplexPowCast_powMap, BasisHom.diffLin_toLin]
            congr 2
            have hih2 := (ih ((s + 1) + q) (by omega) (s + 1) q rfl).1 (by omega)
            have h := congrArg (simplexPowCast k ℓ q (by omega : (s + 1) + q - 1 = s + q)) hih2
            rw [← simplexPowCast_diffLin k ℓ q (by omega), simplexPowCast_trans] at h; exact h
          rw [hsecond]
          cases s with
          | zero =>
            cases q with
            | zero =>
              simp only [steenrodBdry, zero_add, map_zero, smul_zero,
                Finset.sum_const_zero, add_zero, simplexPowCast_rfl]
              rw [map_sum, Fin.sum_univ_two]
              have hinv : ∀ j : Fin 2,
                  cycDiffOp (SimplexN k 1) ℓ 0 0
                    (((simplexMap k (faceHom j)).pow ℓ).toLin 0 (steenrodVal k ℓ 0 0)) = 0 :=
                fun j ↦ by
                rw [← cycDiffOp_comm_powHom]
                have h0 : cycDiffOp (SimplexN k 0) ℓ 0 0 (steenrodVal k ℓ 0 0) = 0 := by
                  unfold cycDiffOp steenrodVal
                  rw [ite_eq_left Even.zero, LinearMap.sub_apply, LinearMap.id_apply,
                    BasisComplex.powShiftLin_single, one_smul]
                  have hk : koszulSign (cyclicShiftPerm (cyclicGrpGen ℓ))
                      (⟨fun _ ↦ ⟨0, simplexTop 0⟩, by simp⟩ :
                        PowCell (SimplexBasis 0) ℓ 0).deg = 1 := by
                    rw [koszulSign_cyclicGen_const 0]; simp
                  rw [hk, one_zsmul]
                  have hsh : (⟨fun _ ↦ ⟨0, simplexTop 0⟩, by simp⟩ :
                        PowCell (SimplexBasis 0) ℓ 0).shift
                      (cyclicShiftPerm (cyclicGrpGen ℓ)) =
                        ⟨fun _ ↦ ⟨0, simplexTop 0⟩, by simp⟩ :=
                    PowCell.ext (funext fun _ ↦ rfl)
                  rw [hsh, sub_self]
                rw [h0, map_zero]
              simp [hinv]
            | succ q =>
              simp only [steenrodBdry, simplexPowCast_trans, simplexPowCast_rfl]
              have hfac : ∀ j : Fin (q + 3),
                  ((simplexMap k (faceHom j)).pow ℓ).toLin (0 + (q + 1))
                    (cycDiffOp (SimplexN k (q + 1)) ℓ 0 (0 + (q + 1))
                        (steenrodVal k ℓ 0 (q + 1)) +
                      ((-1 : ℤ) ^ 1) • ∑ t : Fin (q + 2), ((-1 : ℤ) ^ t.val) •
                        simplexPowCast k ℓ (q + 1) (by omega)
                          (((simplexMap k (faceHom t)).pow ℓ).toLin (1 + q)
                            (steenrodVal k ℓ 1 q))) =
                  cycDiffOp (SimplexN k (q + 2)) ℓ 0 (0 + (q + 1))
                    (((simplexMap k (faceHom j)).pow ℓ).toLin (0 + (q + 1))
                      (steenrodVal k ℓ 0 (q + 1))) -
                  ∑ t : Fin (q + 2), ((-1 : ℤ) ^ t.val) •
                    ((simplexMap k ((faceHom j).comp (faceHom t))).pow ℓ).toLin (0 + (q + 1))
                      (simplexPowCast k ℓ q (by omega) (steenrodVal k ℓ 1 q)) := fun j ↦ by
                rw [map_add, cycDiffOp_comm_powHom, pow_one, neg_one_zsmul,
                  map_neg, map_sum, ← sub_eq_add_neg]
                congr 1
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [map_zsmul, simplexPowCast_powMap, ← BasisHom.pow_comp, ← simplexMap_comp_hom,
                  ← simplexPowCast_powMap]
              have hcast_lhs : simplexPowCast k ℓ (q + 2) (by omega : q + 1 = 0 + (q + 1))
                  (∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
                    ((simplexMap k (faceHom j)).pow ℓ).toLin (q + 1)
                      (simplexPowCast k ℓ (q + 1) (zero_add (q + 1))
                        (steenrodVal k ℓ 0 (q + 1)))) =
                  ∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
                    ((simplexMap k (faceHom j)).pow ℓ).toLin (0 + (q + 1))
                      (steenrodVal k ℓ 0 (q + 1)) := by
                rw [simplexPowCast_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [simplexPowCast_zsmul, ← simplexPowCast_powMap, simplexPowCast_trans,
                  simplexPowCast_rfl]
              rw [hcast_lhs]
              simp_rw [hfac, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul]
              rw [pow_one, neg_one_zsmul, neg_sub]
              have hcan : ∀ a b : ((SimplexN k (q + 2)).pow ℓ).B (0 + (q + 1)) →₀ k,
                  a + (b - a) = b := fun a b ↦ by abel
              exact (hcan _ _).trans (simplex_double_face_sum_zero k ℓ q (0 + (q + 1))
                (simplexPowCast k ℓ q (by omega) (steenrodVal k ℓ 1 q)))
          | succ s =>
            cases q with
            | zero =>
              simp only [steenrodBdry, simplexPowCast_zero, map_zero, smul_zero,
                Finset.sum_const_zero, add_zero]
              have h0 : steenrodVal k ℓ (s + 1) 0 = 0 := by simp [steenrodVal]
              simp only [h0, map_zero, simplexPowCast_zero, smul_zero, Finset.sum_const_zero,
                add_zero]
              rw [simplexPowCast_cycDiffOp, ← cycDiffOp_add_two _ ℓ s, cycDiffOp_comp,
                simplexPowCast_zero, simplexPowCast_zero]
            | succ q =>
              simp only [steenrodBdry, simplexPowCast_trans]
              have hterm1 : cycDiffOp (SimplexN k (q + 2)) ℓ (s + 1) (s + 1 + (q + 1))
                  (simplexPowCast k ℓ (q + 2) (by omega)
                    (cycDiffOp (SimplexN k (q + 2)) ℓ s (s + (q + 2)) (steenrodVal k ℓ s (q + 2)) +
                      ((-1 : ℤ) ^ (s + 1)) • ∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
                        simplexPowCast k ℓ (q + 2) (by omega)
                          (((simplexMap k (faceHom j)).pow ℓ).toLin (s + 1 + (q + 1))
                            (steenrodVal k ℓ (s + 1) (q + 1))))) =
                  ((-1 : ℤ) ^ (s + 1)) • ∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
                    cycDiffOp (SimplexN k (q + 2)) ℓ (s + 1) (s + 1 + (q + 1))
                      (((simplexMap k (faceHom j)).pow ℓ).toLin (s + 1 + (q + 1))
                        (steenrodVal k ℓ (s + 1) (q + 1))) := by
                have hsplit_c :
                    simplexPowCast k ℓ (q + 2) (by omega : s + (q + 2) = s + 1 + (q + 1))
                    (cycDiffOp (SimplexN k (q + 2)) ℓ s (s + (q + 2)) (steenrodVal k ℓ s (q + 2)) +
                      ((-1 : ℤ) ^ (s + 1)) • ∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
                        simplexPowCast k ℓ (q + 2) (by omega)
                          (((simplexMap k (faceHom j)).pow ℓ).toLin (s + 1 + (q + 1))
                            (steenrodVal k ℓ (s + 1) (q + 1)))) =
                    cycDiffOp (SimplexN k (q + 2)) ℓ s (s + 1 + (q + 1))
                      (simplexPowCast k ℓ (q + 2) (by omega) (steenrodVal k ℓ s (q + 2))) +
                    ((-1 : ℤ) ^ (s + 1)) • ∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
                      (((simplexMap k (faceHom j)).pow ℓ).toLin (s + 1 + (q + 1))
                        (steenrodVal k ℓ (s + 1) (q + 1))) := by
                  rw [simplexPowCast_add, ← simplexPowCast_cycDiffOp, simplexPowCast_zsmul,
                    simplexPowCast_sum]
                  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [simplexPowCast_zsmul, simplexPowCast_trans, simplexPowCast_rfl]
                rw [hsplit_c, map_add, map_zsmul, map_sum, ← cycDiffOp_add_two _ ℓ s,
                  cycDiffOp_comp, zero_add]
                congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul]
              set R := cycDiffOp (SimplexN k (q + 1)) ℓ (s + 1) (s + 1 + (q + 1))
                  (steenrodVal k ℓ (s + 1) (q + 1)) +
                ((-1 : ℤ) ^ (s + 2)) • ∑ t : Fin (q + 2), ((-1 : ℤ) ^ t.val) •
                  simplexPowCast k ℓ (q + 1) (by omega)
                    (((simplexMap k (faceHom t)).pow ℓ).toLin (s + 2 + q)
                      (steenrodVal k ℓ (s + 2) q))
              have hterm2 : ∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
                  ((simplexMap k (faceHom j)).pow ℓ).toLin (s + 1 + (q + 1))
                    (simplexPowCast k ℓ (q + 1) (by omega) R) =
                  ∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
                    cycDiffOp (SimplexN k (q + 2)) ℓ (s + 1) (s + 1 + (q + 1))
                      (((simplexMap k (faceHom j)).pow ℓ).toLin (s + 1 + (q + 1))
                        (steenrodVal k ℓ (s + 1) (q + 1))) := by
                have hinner : ∀ j : Fin (q + 3),
                    ((simplexMap k (faceHom j)).pow ℓ).toLin (s + 1 + (q + 1))
                      (simplexPowCast k ℓ (q + 1) (by omega) R) =
                    cycDiffOp (SimplexN k (q + 2)) ℓ (s + 1) (s + 1 + (q + 1))
                      (((simplexMap k (faceHom j)).pow ℓ).toLin (s + 1 + (q + 1))
                        (steenrodVal k ℓ (s + 1) (q + 1))) +
                    ((-1 : ℤ) ^ (s + 2)) • ∑ t : Fin (q + 2), ((-1 : ℤ) ^ t.val) •
                      ((simplexMap k ((faceHom j).comp (faceHom t))).pow ℓ).toLin (s + 1 + (q + 1))
                        (simplexPowCast k ℓ q (by omega) (steenrodVal k ℓ (s + 2) q)) := fun j ↦ by
                  dsimp only [R]
                  rw [simplexPowCast_rfl, map_add, cycDiffOp_comm_powHom, map_zsmul, map_sum]
                  congr 2; refine Finset.sum_congr rfl fun t _ ↦ ?_
                  rw [map_zsmul, simplexPowCast_powMap, ← BasisHom.pow_comp, ← simplexMap_comp_hom,
                    ← simplexPowCast_powMap]
                simp_rw [hinner, smul_add, Finset.sum_add_distrib]
                have hcan0 : ∑ j : Fin (q + 3), ((-1 : ℤ) ^ j.val) •
                    (((-1 : ℤ) ^ (s + 2)) • ∑ t : Fin (q + 2), ((-1 : ℤ) ^ t.val) •
                      ((simplexMap k ((faceHom j).comp (faceHom t))).pow ℓ).toLin (s + 1 + (q + 1))
                        (simplexPowCast k ℓ q (by omega) (steenrodVal k ℓ (s + 2) q))) = 0 := by
                  simp_rw [smul_comm ((-1 : ℤ) ^ (_ : ℕ)) ((-1 : ℤ) ^ (s + 2)), ← Finset.smul_sum]
                  rw [simplex_double_face_sum_zero, smul_zero]
                rw [hcan0, add_zero]
              rw [← simplexPowCast_cycDiffOp, simplexPowCast_trans, hterm1, hterm2, ← add_zsmul,
                show (-1 : ℤ) ^ (s + 1) + (-1 : ℤ) ^ (s + 1 + 1) = 0 by
                  rw [pow_succ (-1) (s + 1)]; ring,
                zero_zsmul]
        have hcs := ((simplexContraction k (q + 1)).pow ℓ).diffLin_homLin_succ (s + q)
          (simplexPowCast k ℓ (q + 1) (by omega : s + (q + 1) = (s + q) + 1) B)
        rw [hcycle, map_zero, add_zero] at hcs
        have hcs' := congrArg
          (simplexPowCast k ℓ (q + 1) (by omega : (s + q) + 1 = s + (q + 1))) hcs
        rw [← simplexPowCast_diffLin k ℓ (q + 1) (by omega), simplexPowCast_trans] at hcs'
        have hhom_c : simplexPowCast k ℓ (q + 1) (by omega : (s + q) + 1 + 1 = s + (q + 1) + 1)
            (((simplexContraction k (q + 1)).pow ℓ).homLin ((s + q) + 1)
              (simplexPowCast k ℓ (q + 1) (by omega : s + (q + 1) = (s + q) + 1) B)) =
            ((simplexContraction k (q + 1)).pow ℓ).homLin (s + (q + 1)) B := by
          have hgen : ∀ (a b : ℕ) (h : a = b) (z : ((SimplexN k (q + 1)).pow ℓ).B a →₀ k),
              simplexPowCast k ℓ (q + 1) (congrArg (· + 1) h.symm)
                (((simplexContraction k (q + 1)).pow ℓ).homLin b (simplexPowCast k ℓ (q + 1) h z)) =
                ((simplexContraction k (q + 1)).pow ℓ).homLin a z := fun a b h z ↦ by
            subst h; rfl
          exact hgen _ _ (by omega) B
        rw [hhom_c, simplexPowCast_rfl] at hcs'
        exact hcs'
    · intro q' hq i
      subst hq
      have hsm0 : ∀ f : Fin 1 → Fin (q' + 1), StrictMono f := fun f a b hab ↦ by
        rw [Fin.eq_zero a, Fin.eq_zero b] at hab; exact absurd hab (lt_irrefl _)
      have hcomm_c : ∀ m (z : ((SimplexN k (q' + 1)).pow ℓ).B m →₀ k),
          ((simplexMap k (degenHom i)).pow ℓ).toLin (m + 1)
            (((simplexContraction k (q' + 1)).pow ℓ).homLin m z) =
          ((simplexContraction k q').pow ℓ).homLin m
            (((simplexMap k (degenHom i)).pow ℓ).toLin m z) := fun m z ↦
        (simplexMap k (degenHom i)).pow_contraction ℓ
          (fun _ ↦ by
            rw [simplexMap_map, dite_eq_left (hsm0 _), BasisContraction.augLin_single,
              simplexContraction_aug, simplexContraction_aug, one_mul])
          (by
            rw [simplexMap_map, dite_eq_left (hsm0 _)]
            exact congrArg (Finsupp.single · (1 : k))
              (Subtype.ext (funext fun t ↦ by
                rw [Fin.eq_zero t]; simp [degenHom_zero i])))
          (fun d f ↦ simplexMap_comm_contraction (degenHom i) (degenHom_zero i) d f) m z
      have hface_cancel : ∀ (t : ℕ) (_ht : t + q' < N),
          ((simplexMap k (degenHom i)).pow ℓ).toLin (t + q')
            (∑ j : Fin (q' + 2), ((-1 : ℤ) ^ j.val) •
              ((simplexMap k (faceHom j)).pow ℓ).toLin (t + q') (steenrodVal k ℓ t q')) = 0 := by
        intro t ht
        rw [map_sum]
        have hcomp_term : ∀ j : Fin (q' + 2),
            ((simplexMap k (degenHom i)).pow ℓ).toLin (t + q')
              (((-1 : ℤ) ^ j.val) •
                ((simplexMap k (faceHom j)).pow ℓ).toLin (t + q') (steenrodVal k ℓ t q')) =
            ((-1 : ℤ) ^ j.val) •
              ((simplexMap k ((degenHom i).comp (faceHom j))).pow ℓ).toLin (t + q')
                (steenrodVal k ℓ t q') := fun j ↦ by
          rw [map_zsmul, ← BasisHom.pow_comp, ← simplexMap_comp_hom]
        simp_rw [hcomp_term]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨Fin.castSucc_lt_succ.ne', Finset.mem_univ i.succ⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase i.castSucc).erase i.succ,
            ((-1 : ℤ) ^ j.val) •
              ((simplexMap k ((degenHom i).comp (faceHom j))).pow ℓ).toLin (t + q')
                (steenrodVal k ℓ t q') = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj1 : j ≠ i.castSucc := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hj2 : j ≠ i.succ := Finset.ne_of_mem_erase hj
          cases q' with
          | zero =>
            have hval : j.val < 2 := j.isLt
            have _hi0 : i.val = 0 := Fin.val_eq_zero i
            have : j = i.castSucc ∨ j = i.succ := by
              have h01 : j.val = 0 ∨ j.val = 1 := by omega
              rcases h01 with h0 | h1
              · left; exact Fin.ext (by simp [h0])
              · right; exact Fin.ext (by simp [h1])
            rcases this with rfl | rfl <;> contradiction
          | succ q'' =>
            have hj1v : j.val ≠ i.val := fun h ↦ hj1 (Fin.ext h)
            have hj2v : j.val ≠ i.val + 1 := fun h ↦ hj2 (Fin.ext h)
            by_cases hlt : j.val < i.val
            · rw [degenHom_comp_faceHom_of_lt i j hlt, simplexMap_comp_hom, BasisHom.pow_comp]
              have hih_d := (ih (t + (q'' + 1)) (by omega) t (q'' + 1) rfl).2 q'' rfl
                (i.pred (fun h0 ↦ by simp [h0] at hlt))
              rw [hih_d, map_zero, smul_zero]
            · have hgt : i.val + 1 < j.val := by omega
              rw [degenHom_comp_faceHom_of_gt i j hgt, simplexMap_comp_hom, BasisHom.pow_comp]
              have hih_d := (ih (t + (q'' + 1)) (by omega) t (q'' + 1) rfl).2 q'' rfl
                ⟨i.val, by omega⟩
              rw [hih_d, map_zero, smul_zero]
        rw [hrest, add_zero, degenHom_comp_faceHom_castSucc, degenHom_comp_faceHom_succ,
          ← add_zsmul, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, add_neg_cancel,
          zero_zsmul]
      cases s with
      | zero =>
        simp only [steenrodVal]
        rw [simplexPowCast_powMap, hcomm_c q']
        have hf0 := hface_cancel 0 (by omega)
        have hf0' : ((simplexMap k (degenHom i)).pow ℓ).toLin q'
            (∑ j : Fin (q' + 2), ((-1 : ℤ) ^ j.val) •
              ((simplexMap k (faceHom j)).pow ℓ).toLin q'
                (simplexPowCast k ℓ q' (zero_add q') (steenrodVal k ℓ 0 q'))) = 0 := by
          have h := congrArg (simplexPowCast k ℓ q' (zero_add q')) hf0
          rw [simplexPowCast_zero, ← simplexPowCast_powMap, simplexPowCast_sum] at h
          refine Eq.trans ?_ h
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [simplexPowCast_zsmul, ← simplexPowCast_powMap]
        rw [hf0', map_zero, simplexPowCast_zero]
      | succ s =>
        simp only [steenrodVal]
        rw [simplexPowCast_powMap, hcomm_c (s + (q' + 1)), map_add, cycDiffOp_comm_powHom]
        have hih_s := (ih (s + (q' + 1)) (by omega) s (q' + 1) rfl).2 q' rfl i
        rw [hih_s, map_zero, zero_add, map_zsmul]
        have hsum_cast : ((simplexMap k (degenHom i)).pow ℓ).toLin (s + (q' + 1))
            (∑ j : Fin (q' + 2), ((-1 : ℤ) ^ j.val) •
              simplexPowCast k ℓ (q' + 1) (by omega : (s + 1) + q' = s + (q' + 1))
                (((simplexMap k (faceHom j)).pow ℓ).toLin ((s + 1) + q')
                  (steenrodVal k ℓ (s + 1) q'))) =
            simplexPowCast k ℓ q' (by omega : (s + 1) + q' = s + (q' + 1))
              (((simplexMap k (degenHom i)).pow ℓ).toLin ((s + 1) + q')
                (∑ j : Fin (q' + 2), ((-1 : ℤ) ^ j.val) •
                  ((simplexMap k (faceHom j)).pow ℓ).toLin ((s + 1) + q')
                    (steenrodVal k ℓ (s + 1) q'))) := by
          rw [map_sum, map_sum, simplexPowCast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_zsmul, map_zsmul, simplexPowCast_zsmul, simplexPowCast_powMap]
        rw [hsum_cast, hface_cancel (s + 1) (by omega), simplexPowCast_zero, smul_zero, map_zero,
          simplexPowCast_zero]

/-! ### 3. Top-Degree Constant `steenrodConst` and `steenrodConst ℓ 1 ≠ 0` -/

/-- Universal top-degree Steenrod constant `c_d ∈ ZMod ℓ`: coefficient of `(simplexTop d)^{⊗ ℓ}`
in `steenrodVal (ZMod ℓ) ℓ ((ℓ - 1) * d) d`. -/
@[expose] def steenrodConst (ℓ : ℕ) [NeZero ℓ] (d : ℕ) : ZMod ℓ :=
  (steenrodVal (ZMod ℓ) ℓ ((ℓ - 1) * d) d)
    ⟨fun _ ↦ ⟨d, simplexTop d⟩, by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      have hℓ : 1 ≤ ℓ := NeZero.one_le
      zify [hℓ]; ring⟩

/-- Every element of `PowCell (SimplexBasis d) ℓ n` has total degree `n ≤ ℓ * d`, and when
`n = ℓ * d` it equals `⟨fun _ ↦ ⟨d, simplexTop d⟩, _⟩`. -/
theorem simplexPowTuple_deg_le {d ℓ n : ℕ} [NeZero ℓ] (x : PowCell (SimplexBasis d) ℓ n)
    (i : ZMod ℓ) : (x.val i).1 ≤ d := by
  by_contra hgt
  exact (simplexBasis_isEmpty_of_gt (Nat.lt_of_not_le hgt)).false (x.val i).2

theorem simplexPowTuple_isEmpty_of_gt {d ℓ n : ℕ} [NeZero ℓ] (h : ℓ * d < n) :
    IsEmpty (PowCell (SimplexBasis d) ℓ n) := by
  refine ⟨fun x ↦ ?_⟩
  have hle : ∑ i : ZMod ℓ, (x.val i).1 ≤ ∑ _i : ZMod ℓ, d :=
    Finset.sum_le_sum fun i _ ↦ simplexPowTuple_deg_le x i
  rw [x.sum_deg, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hle
  omega

theorem simplexPowTuple_eq_top {d ℓ n : ℕ} [NeZero ℓ] (hn : n = ℓ * d)
    (x : PowCell (SimplexBasis d) ℓ n) :
    x = ⟨fun _ ↦ ⟨d, simplexTop d⟩, by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, hn]⟩ := by
  have hall : ∀ i : ZMod ℓ, (x.val i).1 = d := by
    by_contra hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    have hlt : (x.val i₀).1 < d := lt_of_le_of_ne (simplexPowTuple_deg_le x i₀) hi₀
    have hsum_lt : ∑ i : ZMod ℓ, (x.val i).1 < ∑ _i : ZMod ℓ, d :=
      Finset.sum_lt_sum (fun i _ ↦ simplexPowTuple_deg_le x i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
    rw [x.sum_deg, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum_lt
    omega
  apply PowCell.ext; funext i
  refine Sigma.ext (hall i) ?_
  have hd := hall i
  rcases hx : x.val i with ⟨m, f⟩
  rw [hx] at hd; dsimp only at hd; subst hd
  rw [simplexBasis_eq_top f]

theorem steenrodVal_top_eq_single (ℓ : ℕ) [NeZero ℓ] (d : ℕ) :
    steenrodVal (ZMod ℓ) ℓ ((ℓ - 1) * d) d =
      Finsupp.single ⟨fun _ ↦ ⟨d, simplexTop d⟩, by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
        have hℓ : 1 ≤ ℓ := NeZero.one_le; zify [hℓ]; ring⟩ (steenrodConst ℓ d) := by
  ext y
  have hℓ : 1 ≤ ℓ := NeZero.one_le
  have hdeg : (ℓ - 1) * d + d = ℓ * d := by zify [hℓ]; ring
  have hy : y = ⟨fun _ ↦ ⟨d, simplexTop d⟩, by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      zify [hℓ]; ring⟩ := simplexPowTuple_eq_top hdeg y
  subst hy; rw [Finsupp.single_eq_same]; rfl

/-- Free `C_ℓ`-orbit exactness on a `BasisComplex` power degree where `C_ℓ` acts freely on the
basis `PowCell C.B ℓ n`. -/
private lemma cycDiffOp_exact_of_free {ℓ : ℕ} [Fact ℓ.Prime] {C : BasisComplex (ZMod ℓ)} {n : ℕ}
    (hfree : ∀ (x : PowCell C.B ℓ n) (a : ZMod ℓ), a ≠ 0 →
      x.shift (Equiv.addLeft a) ≠ x)
    (s : ℕ) (z : (C.pow ℓ).B n →₀ ZMod ℓ)
    (hz : cycDiffOp C ℓ s n z = 0) :
    ∃ w : (C.pow ℓ).B n →₀ ZMod ℓ, cycDiffOp C ℓ (s + 1) n w = z := by
  classical
  have haddZero : Equiv.addLeft (0 : ZMod ℓ) = 1 := by ext i; simp
  have haddMul : ∀ a b : ZMod ℓ, Equiv.addLeft a * Equiv.addLeft b = Equiv.addLeft (a + b) :=
    fun a b ↦ by ext i; simp
  have hshiftOne : ∀ x : PowCell C.B ℓ n, x.shift 1 = x := fun _ ↦
    PowCell.ext (funext fun _ ↦ rfl)
  let orbRel : PowCell C.B ℓ n → PowCell C.B ℓ n → Prop :=
    fun x y ↦ ∃ a : ZMod ℓ, x.shift (Equiv.addLeft a) = y
  have horb_equiv : Equivalence orbRel :=
    ⟨fun x ↦ ⟨0, by rw [haddZero, hshiftOne]⟩,
     fun ⟨a, ha⟩ ↦ ⟨-a, by
       rw [← ha, ← PowCell.shift_mul, haddMul, neg_add_cancel, haddZero, hshiftOne]⟩,
     fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨b + a, by
       rw [← hb, ← ha, ← PowCell.shift_mul, haddMul]⟩⟩
  let S : Setoid (PowCell C.B ℓ n) := ⟨orbRel, horb_equiv⟩
  let rep : PowCell C.B ℓ n → PowCell C.B ℓ n := fun x ↦ Quotient.out (Quotient.mk S x)
  have hrep_rel : ∀ x, orbRel (rep x) x := fun x ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk S x))
  let pos : PowCell C.B ℓ n → ZMod ℓ := fun x ↦ Classical.choose (hrep_rel x)
  have hpos_spec : ∀ x, (rep x).shift (Equiv.addLeft (pos x)) = x := fun x ↦
    Classical.choose_spec (hrep_rel x)
  have hrep_shift : ∀ x (a : ZMod ℓ), rep (x.shift (Equiv.addLeft a)) = rep x := fun x a ↦ by
    dsimp only [rep]; congr 1; exact Quotient.sound ⟨-a, by
      rw [← PowCell.shift_mul, haddMul, neg_add_cancel, haddZero, hshiftOne]⟩
  have hpos_shift : ∀ x (a : ZMod ℓ), pos (x.shift (Equiv.addLeft a)) = pos x + a := fun x a ↦ by
    have h1 := hpos_spec (x.shift (Equiv.addLeft a))
    rw [hrep_shift] at h1
    have h2 : (rep x).shift (Equiv.addLeft (a + pos x)) = x.shift (Equiv.addLeft a) := by
      conv_rhs => rw [← hpos_spec x]
      rw [← PowCell.shift_mul, haddMul]
    have h3 : (rep x).shift (Equiv.addLeft (pos (x.shift (Equiv.addLeft a)) - (a + pos x))) =
        rep x := by
      have h' := congrArg (PowCell.shift (Equiv.addLeft (-(a + pos x)))) (h1.trans h2.symm)
      rw [← PowCell.shift_mul, ← PowCell.shift_mul, haddMul, haddMul, neg_add_cancel,
        haddZero, hshiftOne, neg_add_eq_sub] at h'
      exact h'
    by_contra hne
    have hsub : pos (x.shift (Equiv.addLeft a)) - (a + pos x) ≠ 0 := by
      intro h0; exact hne (by rw [sub_eq_zero.mp h0, add_comm])
    exact hfree (rep x) _ hsub h3
  have hrep_idem : ∀ x, rep (rep x) = rep x := fun x ↦ by
    dsimp only [rep]; congr 1; exact Quotient.out_eq _
  have hpos_rep : ∀ x, pos (rep x) = 0 := fun x ↦ by
    have h1 := hpos_spec (rep x); rw [hrep_idem] at h1
    by_contra hne; exact hfree (rep x) _ hne h1
  let ε : PowCell C.B ℓ n → ℤ := fun x ↦ koszulSign (Equiv.addLeft (pos x)) (rep x).deg
  have hε_sq : ∀ x, ε x * ε x = 1 := fun x ↦ by
    dsimp only [ε]; simp_rw [koszulSign_eq]; rw [← pow_add, ← two_mul]
    exact (even_two_mul _).neg_one_pow
  have hε_rep : ∀ x, ε (rep x) = 1 := fun x ↦ by
    dsimp only [ε]; rw [hpos_rep, haddZero]; exact koszulSign_one _
  have hε_shift : ∀ x (a : ZMod ℓ),
      koszulSign (Equiv.addLeft a) x.deg * ε x = ε (x.shift (Equiv.addLeft a)) := fun x a ↦ by
    dsimp only [ε]
    rw [hrep_shift, hpos_shift, add_comm (pos x) a, ← haddMul, koszulSign_mul]
    congr 2
    conv_lhs => rw [← hpos_spec x]
    rfl
  have hshift_eval : ∀ (u : (C.pow ℓ).B n →₀ ZMod ℓ) (a : ZMod ℓ) (y : PowCell C.B ℓ n),
      C.powShiftLin ℓ (Equiv.addLeft a) n u y =
        (koszulSign (Equiv.addLeft a) (y.shift (Equiv.addLeft (-a))).deg : ZMod ℓ) *
          u (y.shift (Equiv.addLeft (-a))) := fun u a y ↦ by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂, mul_add]
    | single x c =>
      rw [BasisComplex.powShiftLin_single, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, zsmul_eq_mul]
      by_cases hxy : x.shift (Equiv.addLeft a) = y
      · subst hxy
        have hback : (x.shift (Equiv.addLeft a)).shift (Equiv.addLeft (-a)) = x := by
          rw [← PowCell.shift_mul, haddMul, neg_add_cancel, haddZero, hshiftOne]
        rw [hback, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one, mul_comm]
      · have hne : x ≠ y.shift (Equiv.addLeft (-a)) := fun h ↦ hxy (by
          rw [h, ← PowCell.shift_mul, haddMul, add_neg_cancel, haddZero, hshiftOne])
        rw [Finsupp.single_eq_of_ne (Ne.symm hxy), Finsupp.single_eq_of_ne (Ne.symm hne),
          mul_zero, mul_zero, mul_zero]
  by_cases hs : Even s
  · have hs1 : ¬ Even (s + 1) := Nat.even_add_one.not_left.mpr hs
    have hzt : ∀ y, (ε y : ZMod ℓ) * z y = (ε (rep y) : ZMod ℓ) * z (rep y) := fun y ↦ by
      have hstep : ∀ x, (ε (x.shift (Equiv.addLeft 1)) : ZMod ℓ) * z (x.shift (Equiv.addLeft 1)) =
          (ε x : ZMod ℓ) * z x := fun x ↦ by
        have h0 := congrArg (fun f : (C.pow ℓ).B n →₀ ZMod ℓ ↦ f (x.shift (Equiv.addLeft 1))) hz
        unfold cycDiffOp at h0
        rw [ite_eq_left hs, LinearMap.sub_apply, LinearMap.id_apply, Finsupp.sub_apply,
          Finsupp.zero_apply, sub_eq_zero] at h0
        change C.powShiftLin ℓ (Equiv.addLeft 1) n z (x.shift (Equiv.addLeft 1)) =
          z (x.shift (Equiv.addLeft 1)) at h0
        rw [hshift_eval] at h0
        have hback : (x.shift (Equiv.addLeft 1)).shift (Equiv.addLeft (-1)) = x := by
          rw [← PowCell.shift_mul, haddMul, neg_add_cancel, haddZero, hshiftOne]
        rw [hback] at h0
        rw [← h0, ← hε_shift x 1]
        have hksq_int : koszulSign (Equiv.addLeft 1) x.deg *
            koszulSign (Equiv.addLeft 1) x.deg = 1 := by
          simp_rw [koszulSign_eq]; rw [← pow_add, ← two_mul]; exact (even_two_mul _).neg_one_pow
        have hksq : (koszulSign (Equiv.addLeft 1) x.deg : ZMod ℓ) *
            (koszulSign (Equiv.addLeft 1) x.deg : ZMod ℓ) = 1 := by
          rw [← Int.cast_mul, hksq_int, Int.cast_one]
        push_cast
        calc ((koszulSign (Equiv.addLeft 1) x.deg : ZMod ℓ) * (ε x : ZMod ℓ)) *
              ((koszulSign (Equiv.addLeft 1) x.deg : ZMod ℓ) * z x)
            = ((koszulSign (Equiv.addLeft 1) x.deg : ZMod ℓ) *
                (koszulSign (Equiv.addLeft 1) x.deg : ZMod ℓ)) * ((ε x : ZMod ℓ) * z x) := by ring
          _ = (ε x : ZMod ℓ) * z x := by rw [hksq, one_mul]
      have hpow : ∀ m : ℕ, ∀ x,
          (ε (x.shift (Equiv.addLeft (m : ZMod ℓ))) : ZMod ℓ) *
            z (x.shift (Equiv.addLeft (m : ZMod ℓ))) = (ε x : ZMod ℓ) * z x := fun m ↦ by
        induction m with
        | zero =>
          intro x; rw [Nat.cast_zero, haddZero, hshiftOne]
        | succ m ihm =>
          intro x
          have hs' : x.shift (Equiv.addLeft ((m + 1 : ℕ) : ZMod ℓ)) =
              (x.shift (Equiv.addLeft (m : ZMod ℓ))).shift (Equiv.addLeft 1) := by
            rw [← PowCell.shift_mul, haddMul, Nat.cast_add, Nat.cast_one, add_comm]
          rw [hs', hstep, ihm]
      have h := hpow (pos y).val (rep y)
      rw [ZMod.natCast_zmod_val, hpos_spec y] at h
      exact h
    let w : (C.pow ℓ).B n →₀ ZMod ℓ :=
      z.support.sum fun x ↦ if pos x = 0 then Finsupp.single x (z x) else 0
    have hw_eval : ∀ x, w x = if pos x = 0 then z x else 0 := fun x ↦ by
      dsimp only [w]; rw [finsupp_sum_eval]
      by_cases hx : x ∈ z.support
      · rw [Finset.sum_eq_single x]
        · split_ifs <;> simp
        · intro y _ hy
          split_ifs
          · exact Finsupp.single_eq_of_ne (Ne.symm hy)
          · rfl
        · intro h; exact absurd hx h
      · rw [Finsupp.notMem_support_iff.mp hx, ite_self]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
        split_ifs
        · exact Finsupp.single_eq_of_ne (Ne.symm hne)
        · rfl
    refine ⟨w, ?_⟩
    unfold cycDiffOp; rw [ite_eq_right hs1]
    ext y
    rw [LinearMap.coe_sum, Finset.sum_apply, finsupp_sum_eval]
    have hterm : ∀ i : ℕ, C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ i)) n w y =
        if (i : ZMod ℓ) = pos y then z y else 0 := fun i ↦ by
      have hperm : cyclicShiftPerm (cyclicGrpGen ℓ ^ i) = Equiv.addLeft (i : ZMod ℓ) := by
        ext r; simp [cyclicShiftPerm_apply, toAdd_cyclicGrpGen]
      rw [hperm, hshift_eval, hw_eval, hpos_shift]
      by_cases hi : (i : ZMod ℓ) = pos y
      · have h0 : pos y + -(i : ZMod ℓ) = 0 := by rw [hi, add_neg_cancel]
        rw [ite_eq_left h0, ite_eq_left hi]
        have hrep_eq : y.shift (Equiv.addLeft (-(i : ZMod ℓ))) = rep y := by
          conv_lhs => rw [← hpos_spec y]
          rw [← PowCell.shift_mul, hi, haddMul, neg_add_cancel, haddZero, hshiftOne]
        rw [hrep_eq]
        have hε_y := hzt y
        rw [hε_rep, Int.cast_one, one_mul] at hε_y
        have hε_val : (koszulSign (Equiv.addLeft (i : ZMod ℓ)) (rep y).deg : ZMod ℓ) =
            (ε y : ZMod ℓ) := by dsimp only [ε]; rw [hi]
        rw [hε_val, ← hε_y, ← mul_assoc]
        have hsq : (ε y : ZMod ℓ) * (ε y : ZMod ℓ) = 1 := by
          rw [← Int.cast_mul, hε_sq y, Int.cast_one]
        rw [hsq, one_mul]
      · have hne : pos y + -(i : ZMod ℓ) ≠ 0 := fun h0 ↦
          hi (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)).symm
        rw [ite_eq_right hne, ite_eq_right hi, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (pos y).val]
    · rw [ZMod.natCast_zmod_val, ite_eq_left rfl]
    · intro i hi hne
      rw [ite_eq_right]; intro heq; apply hne
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)] at this
    · intro h; exact absurd (Finset.mem_range.mpr (ZMod.val_lt _)) h
  · have hs1 : Even (s + 1) := Nat.even_add_one.mpr hs
    have horb_sum : ∀ x,
        ∑ m ∈ Finset.range ℓ, (ε ((rep x).shift (Equiv.addLeft (m : ZMod ℓ))) : ZMod ℓ) *
          z ((rep x).shift (Equiv.addLeft (m : ZMod ℓ))) = 0 := fun x ↦ by
      have h0 := congrArg (fun f : (C.pow ℓ).B n →₀ ZMod ℓ ↦ f (rep x)) hz
      unfold cycDiffOp at h0
      rw [ite_eq_right hs, LinearMap.coe_sum, Finset.sum_apply, finsupp_sum_eval,
        Finsupp.zero_apply] at h0
      have hterm : ∀ i ∈ Finset.range ℓ,
          C.powShiftLin ℓ (cyclicShiftPerm (cyclicGrpGen ℓ ^ i)) n z (rep x) =
          (ε ((rep x).shift (Equiv.addLeft (-(i : ZMod ℓ)))) : ZMod ℓ) *
            z ((rep x).shift (Equiv.addLeft (-(i : ZMod ℓ)))) := fun i _ ↦ by
        have hperm : cyclicShiftPerm (cyclicGrpGen ℓ ^ i) = Equiv.addLeft (i : ZMod ℓ) := by
          ext r; simp [cyclicShiftPerm_apply, toAdd_cyclicGrpGen]
        rw [hperm, hshift_eval]; congr 1
        have h1 := hε_shift ((rep x).shift (Equiv.addLeft (-(i : ZMod ℓ)))) (i : ZMod ℓ)
        have hback : ((rep x).shift (Equiv.addLeft (-(i : ZMod ℓ)))).shift
            (Equiv.addLeft (i : ZMod ℓ)) = rep x := by
          rw [← PowCell.shift_mul, haddMul, add_neg_cancel, haddZero, hshiftOne]
        rw [hback, hε_rep] at h1
        have hmul := congrArg (· * ε ((rep x).shift (Equiv.addLeft (-(i : ZMod ℓ))))) h1
        rw [mul_assoc, hε_sq, mul_one, one_mul] at hmul
        exact congrArg (Int.cast (R := ZMod ℓ)) hmul
      rw [Finset.sum_congr rfl hterm] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_nbij' (fun m ↦ (-(m : ZMod ℓ)).val) (fun i ↦ (-(i : ZMod ℓ)).val)
        ?_ ?_ ?_ ?_ ?_
      · intro m _; exact Finset.mem_range.mpr (ZMod.val_lt _)
      · intro i _; exact Finset.mem_range.mpr (ZMod.val_lt _)
      · intro m hm
        rw [ZMod.natCast_zmod_val, neg_neg, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)]
      · intro i hi
        rw [ZMod.natCast_zmod_val, neg_neg, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
      · intro m _; rw [ZMod.natCast_zmod_val, neg_neg]
    let orbSupp : Finset (PowCell C.B ℓ n) :=
      z.support.biUnion fun x ↦ (Finset.range ℓ).image fun m : ℕ ↦
        (rep x).shift (Equiv.addLeft (m : ZMod ℓ))
    let wFun : PowCell C.B ℓ n → ZMod ℓ := fun y ↦
      -(ε y : ZMod ℓ) * ∑ m ∈ Finset.range ((pos y).val + 1),
        (ε ((rep y).shift (Equiv.addLeft (m : ZMod ℓ))) : ZMod ℓ) *
          z ((rep y).shift (Equiv.addLeft (m : ZMod ℓ)))
    have hw_zero_outside : ∀ y, y ∉ orbSupp → wFun y = 0 := fun y hy ↦ by
      dsimp only [wFun]
      have h0 : ∑ m ∈ Finset.range ((pos y).val + 1),
          (ε ((rep y).shift (Equiv.addLeft (m : ZMod ℓ))) : ZMod ℓ) *
            z ((rep y).shift (Equiv.addLeft (m : ZMod ℓ))) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hnot : (rep y).shift (Equiv.addLeft (m : ZMod ℓ)) ∉ z.support := by
          intro hmem; apply hy; rw [Finset.mem_biUnion]
          refine ⟨(rep y).shift (Equiv.addLeft (m : ZMod ℓ)), hmem, Finset.mem_image.mpr ?_⟩
          refine ⟨(pos y).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
          rw [hrep_shift, hrep_idem, ZMod.natCast_zmod_val, hpos_spec y]
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
      rw [h0, mul_zero]
    let w : (C.pow ℓ).B n →₀ ZMod ℓ := orbSupp.sum fun y ↦ Finsupp.single y (wFun y)
    have hw_eval : ∀ y, w y = wFun y := fun y ↦ by
      dsimp only [w]; rw [finsupp_sum_eval]
      by_cases hy : y ∈ orbSupp
      · rw [Finset.sum_eq_single y]
        · exact Finsupp.single_eq_same
        · intro x _ hx; exact Finsupp.single_eq_of_ne (Ne.symm hx)
        · intro h; exact absurd hy h
      · rw [hw_zero_outside y hy]
        exact Finset.sum_eq_zero fun x hx ↦ Finsupp.single_eq_of_ne (fun h ↦ hy (h.symm ▸ hx))
    refine ⟨w, ?_⟩
    unfold cycDiffOp; rw [ite_eq_left hs1]
    ext y
    rw [LinearMap.sub_apply, LinearMap.id_apply, Finsupp.sub_apply]
    change C.powShiftLin ℓ (Equiv.addLeft 1) n w y - w y = z y
    rw [hshift_eval, hw_eval, hw_eval]
    have hε_prev : (koszulSign (Equiv.addLeft 1) (y.shift (Equiv.addLeft (-1))).deg : ZMod ℓ) *
        (ε (y.shift (Equiv.addLeft (-1))) : ZMod ℓ) = (ε y : ZMod ℓ) := by
      have h := hε_shift (y.shift (Equiv.addLeft (-1))) 1
      have hback : (y.shift (Equiv.addLeft (-1))).shift (Equiv.addLeft 1) = y := by
        rw [← PowCell.shift_mul, haddMul, add_neg_cancel, haddZero, hshiftOne]
      rw [hback] at h
      rw [← Int.cast_mul, h]
    dsimp only [wFun]
    rw [hrep_shift, hpos_shift, neg_mul, mul_neg, ← mul_assoc, hε_prev]
    have hstep_sum :
        (∑ m ∈ Finset.range ((pos y).val + 1),
          (ε ((rep y).shift (Equiv.addLeft (m : ZMod ℓ))) : ZMod ℓ) *
            z ((rep y).shift (Equiv.addLeft (m : ZMod ℓ)))) -
        (∑ m ∈ Finset.range ((pos y + -1).val + 1),
          (ε ((rep y).shift (Equiv.addLeft (m : ZMod ℓ))) : ZMod ℓ) *
            z ((rep y).shift (Equiv.addLeft (m : ZMod ℓ)))) =
        (ε y : ZMod ℓ) * z y := by
      have hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
      by_cases hp0 : (pos y).val = 0
      · have hpos0 : pos y = 0 := by rw [← ZMod.natCast_zmod_val (pos y), hp0, Nat.cast_zero]
        have hneg1 : (-1 : ZMod ℓ).val = ℓ - 1 := by
          have hcast : (-1 : ZMod ℓ) = (((ℓ - 1 : ℕ) : ZMod ℓ)) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
          rw [hcast, ZMod.val_natCast_of_lt (by omega)]
        have hprev : (pos y + -1).val + 1 = ℓ := by
          rw [hpos0, zero_add, hneg1]; omega
        rw [hprev, horb_sum y, sub_zero, hp0, Finset.sum_range_one, Nat.cast_zero]
        have hy0 : (rep y).shift (Equiv.addLeft (0 : ZMod ℓ)) = y := by
          rw [← hpos0, hpos_spec y]
        rw [hy0]
      · have hp_pos : 0 < (pos y).val := Nat.pos_of_ne_zero hp0
        have hlt : (pos y).val < ℓ := ZMod.val_lt (pos y)
        have hprev : (pos y + -1).val + 1 = (pos y).val := by
          have heq : pos y + -1 = (((pos y).val - 1 : ℕ) : ZMod ℓ) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one, sub_eq_add_neg]
          rw [heq, ZMod.val_natCast_of_lt (by omega)]; omega
        rw [hprev, Finset.sum_range_succ, add_sub_cancel_left, ZMod.natCast_zmod_val, hpos_spec y]
    have hsq : (ε y : ZMod ℓ) * (ε y : ZMod ℓ) = 1 := by
      rw [← Int.cast_mul, hε_sq y, Int.cast_one]
    calc -((ε y : ZMod ℓ) * _) - -(ε y : ZMod ℓ) * _
        = (ε y : ZMod ℓ) * ((∑ m ∈ Finset.range ((pos y).val + 1), _) -
            ∑ m ∈ Finset.range ((pos y + -1).val + 1), _) := by ring
      _ = (ε y : ZMod ℓ) * ((ε y : ZMod ℓ) * z y) := by rw [hstep_sum]
      _ = z y := by rw [← mul_assoc, hsq, one_mul]

/-- **Universal non-vanishing `c_1 ≠ 0`**: for every prime `ℓ`, `steenrodConst ℓ 1 ≠ 0` in
`ZMod ℓ`. -/
theorem steenrodConst_one_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] : steenrodConst ℓ 1 ≠ 0 := by
  intro hc0
  have hℓ : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  -- Free `C_ℓ`-action on `(SimplexN (ZMod ℓ) 1).pow ℓ` in every degree `1 ≤ n < ℓ`
  have hfree : ∀ (n : ℕ), 0 < n → n < ℓ →
      ∀ (x : PowCell (SimplexBasis 1) ℓ n) (a : ZMod ℓ), a ≠ 0 →
        x.shift (Equiv.addLeft a) ≠ x := fun n hn0 hnℓ x a ha hfix ↦ by
    have hconst : ∀ i : ZMod ℓ, (x.val i).1 = (x.val 0).1 := fun i ↦ by
      have hstep : ∀ k : ℕ, (x.val ((k : ZMod ℓ) * a)).1 = (x.val 0).1 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 := congrArg (fun z : PowCell (SimplexBasis 1) ℓ n ↦
            (z.val (((k + 1 : ℕ) : ZMod ℓ) * a)).1) hfix
          simp only [PowCell.shift_val, Equiv.Perm.inv_def, Equiv.addLeft_symm,
            Equiv.coe_addLeft] at h1
          have hsub : -a + ((k + 1 : ℕ) : ZMod ℓ) * a = (k : ZMod ℓ) * a := by push_cast; ring
          rw [hsub] at h1; exact h1.symm.trans ih
      have := hstep (i * a⁻¹).val
      rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ha, mul_one] at this
    have hsum : ∑ i : ZMod ℓ, (x.val i).1 = ℓ * (x.val 0).1 := by
      simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    rw [x.sum_deg] at hsum
    have hle : (x.val 0).1 ≤ 1 := simplexPowTuple_deg_le x 0
    have : (x.val 0).1 = 0 ∨ (x.val 0).1 = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, mul_zero] at hsum; omega
    · rw [h1, mul_one] at hsum; omega
  -- Downward induction on `s` from `ℓ - 1` down to `0`
  have hdesc : ∀ k s : ℕ, s + k = ℓ - 1 →
      ∃ (w : ((SimplexN (ZMod ℓ) 1).pow ℓ).B (s + 1) →₀ ZMod ℓ)
        (u : ((SimplexN (ZMod ℓ) 1).pow ℓ).B (s + 2) →₀ ZMod ℓ),
        steenrodVal (ZMod ℓ) ℓ s 1 =
          cycDiffOp (SimplexN (ZMod ℓ) 1) ℓ (s + 1) (s + 1) w +
          ((SimplexN (ZMod ℓ) 1).pow ℓ).diffLin (s + 1) u := by
    intro k
    induction k with
    | zero =>
      intro s hsk
      refine ⟨0, 0, ?_⟩
      simp only [map_zero, add_zero]
      have htop' : ∀ (a : ℕ) (_ha : a = (ℓ - 1) * 1), steenrodVal (ZMod ℓ) ℓ a 1 = 0 :=
        fun a ha ↦ by subst ha; rw [steenrodVal_top_eq_single, hc0, Finsupp.single_zero]
      exact htop' s (by omega)
    | succ k ih =>
      intro s hsk
      obtain ⟨w'', u'', hw''⟩ := ih (s + 1) (by omega)
      have hs_lt : s + 1 < ℓ := by omega
      have hbdry := (steenrodVal_diff_and_degen (ZMod ℓ) ℓ (s + 2) (s + 1) 1 (by omega)).1
        (by omega)
      have hdiff_s1 : ((SimplexN (ZMod ℓ) 1).pow ℓ).diffLin (s + 1)
          (steenrodVal (ZMod ℓ) ℓ (s + 1) 1) =
          cycDiffOp (SimplexN (ZMod ℓ) 1) ℓ s (s + 1) (steenrodVal (ZMod ℓ) ℓ s 1) := by
        simp only [steenrodBdry] at hbdry
        have hzero0 : steenrodVal (ZMod ℓ) ℓ (s + 1) 0 = 0 := by simp [steenrodVal]
        simp only [hzero0, map_zero, simplexPowCast_zero, smul_zero, Finset.sum_const_zero,
          add_zero] at hbdry
        have h := congrArg (simplexPowCast (ZMod ℓ) ℓ 1 (by omega : s + 1 + 1 - 1 = s + 1)) hbdry
        rw [← simplexPowCast_diffLin (ZMod ℓ) ℓ 1 (by omega), simplexPowCast_trans,
          simplexPowCast_trans, simplexPowCast_rfl, simplexPowCast_rfl] at h
        exact h
      have hker : cycDiffOp (SimplexN (ZMod ℓ) 1) ℓ s (s + 1)
          (steenrodVal (ZMod ℓ) ℓ s 1 -
            ((SimplexN (ZMod ℓ) 1).pow ℓ).diffLin (s + 1) w'') = 0 := by
        rw [map_sub, ← hdiff_s1, hw'', map_add, cycDiffOp_comm_diff, BasisComplex.diffLin_comp,
          add_zero, cycDiffOp_add_two, sub_self]
      obtain ⟨w, hw⟩ := cycDiffOp_exact_of_free (hfree (s + 1) (by omega) hs_lt) s _ hker
      refine ⟨w, w'', ?_⟩
      rw [hw, sub_add_cancel]
  obtain ⟨w, u, h0⟩ := hdesc (ℓ - 1) 0 (zero_add _)
  have hbdry0 := (steenrodVal_diff_and_degen (ZMod ℓ) ℓ 1 0 1 rfl).1 (by omega)
  simp only [steenrodBdry] at hbdry0
  have hbdry0' : ((SimplexN (ZMod ℓ) 1).pow ℓ).diffLin 0
      (simplexPowCast (ZMod ℓ) ℓ 1 (zero_add 1) (steenrodVal (ZMod ℓ) ℓ 0 1)) =
      ∑ j : Fin 2, ((-1 : ℤ) ^ j.val) •
        ((simplexMap (ZMod ℓ) (faceHom j)).pow ℓ).toLin 0 (steenrodVal (ZMod ℓ) ℓ 0 0) := by
    have h := congrArg (simplexPowCast (ZMod ℓ) ℓ 1 (by omega : 0 + 1 - 1 = 0)) hbdry0
    rw [← simplexPowCast_diffLin (ZMod ℓ) ℓ 1 (by omega), simplexPowCast_trans,
      simplexPowCast_trans, simplexPowCast_rfl] at h
    exact h
  rw [h0, simplexPowCast_rfl, map_add, cycDiffOp_comm_diff, BasisComplex.diffLin_comp,
    add_zero] at hbdry0'
  -- Evaluate both sides at `x₁ = [v_1]^{⊗ ℓ}`
  let v₁ : SimplexBasis 1 0 := ⟨fun _ ↦ 1, fun a b hab ↦ by
    rw [Fin.eq_zero a, Fin.eq_zero b] at hab; exact absurd hab (lt_irrefl _)⟩
  let x₁ : PowCell (SimplexBasis 1) ℓ 0 := ⟨fun _ ↦ ⟨0, v₁⟩, by simp⟩
  have heval := congrArg (fun f : ((SimplexN (ZMod ℓ) 1).pow ℓ).B 0 →₀ ZMod ℓ ↦ f x₁) hbdry0'
  -- LHS is `N(∂ w)(x₁) = ℓ * (∂ w)(x₁) = 0`
  have hLHS : cycDiffOp (SimplexN (ZMod ℓ) 1) ℓ 1 0
      (((SimplexN (ZMod ℓ) 1).pow ℓ).diffLin 0 w) x₁ = 0 := by
    unfold cycDiffOp
    rw [ite_eq_right (by decide : ¬ Even 1), LinearMap.coe_sum, Finset.sum_apply, finsupp_sum_eval]
    have hshift_x₁ : ∀ (z : ((SimplexN (ZMod ℓ) 1).pow ℓ).B 0 →₀ ZMod ℓ) (σ : Equiv.Perm (ZMod ℓ)),
        (SimplexN (ZMod ℓ) 1).powShiftLin ℓ σ 0 z x₁ = z x₁ := fun z σ ↦ by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single y c =>
        rw [BasisComplex.powShiftLin_single, Finsupp.smul_apply, Finsupp.smul_apply,
          smul_eq_mul, zsmul_eq_mul]
        have hy0 : y.deg = fun _ ↦ 0 := funext fun i ↦
          Finset.sum_eq_zero_iff.mp y.sum_deg i (Finset.mem_univ i)
        have hkz : koszulSign σ y.deg = 1 := by
          rw [koszulSign_eq, koszulInvCount_eq, hy0]; simp
        rw [hkz, Int.cast_one, one_mul]
        have hiff : y.shift σ = x₁ ↔ y = x₁ := by
          constructor
          · intro h
            apply PowCell.ext; funext i
            have := congrArg (fun z : PowCell (SimplexBasis 1) ℓ 0 ↦ z.val (σ i)) h
            simpa [PowCell.shift_val, x₁] using this
          · intro h; subst h; exact PowCell.ext (funext fun _ ↦ rfl)
        by_cases hy : y = x₁
        · rw [hiff.mpr hy, hy, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]
        · rw [Finsupp.single_eq_of_ne (Ne.symm (mt hiff.mp hy)),
            Finsupp.single_eq_of_ne (Ne.symm hy), mul_zero]
    simp_rw [hshift_x₁, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  -- RHS is `([v_1]^{⊗ ℓ} - [v_0]^{⊗ ℓ})(x₁) = 1`
  have hRHS : (∑ j : Fin 2, ((-1 : ℤ) ^ j.val) •
      ((simplexMap (ZMod ℓ) (faceHom j)).pow ℓ).toLin 0 (steenrodVal (ZMod ℓ) ℓ 0 0)) x₁ = 1 := by
    rw [Fin.sum_univ_two, Finsupp.add_apply]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      Finsupp.neg_apply, steenrodVal]
    have h0 : (((simplexMap (ZMod ℓ) (faceHom (0 : Fin 2))).pow ℓ).toLin 0
        (Finsupp.single ⟨fun _ ↦ ⟨0, simplexTop 0⟩, by simp⟩ (1 : ZMod ℓ))) x₁ = 1 := by
      rw [BasisHom.toLin_single, one_smul]
      have hsm : StrictMono (faceHom (0 : Fin 2) ∘ (simplexTop 0).1) :=
        (Fin.succAboveOrderEmb (0 : Fin 2)).strictMono.comp (simplexTop 0).2
      have hev : (simplexMap (ZMod ℓ) (faceHom (0 : Fin 2))).map 0 (simplexTop 0) =
          Finsupp.single v₁ (1 : ZMod ℓ) := by
        rw [simplexMap_map, dite_eq_left hsm]
        exact congrArg (Finsupp.single · (1 : ZMod ℓ))
          (Subtype.ext (funext fun t ↦ by rw [Fin.eq_zero t]; rfl))
      change (powTensor (fun _ ↦ 0) (by simp)
        (fun _ ↦ (simplexMap (ZMod ℓ) (faceHom (0 : Fin 2))).map 0 (simplexTop 0))) x₁ = 1
      simp_rw [hev]
      rw [powTensor_single, Finset.prod_const_one]
      exact Finsupp.single_eq_same
    have h1 : (((simplexMap (ZMod ℓ) (faceHom (1 : Fin 2))).pow ℓ).toLin 0
        (Finsupp.single ⟨fun _ ↦ ⟨0, simplexTop 0⟩, by simp⟩ (1 : ZMod ℓ))) x₁ = 0 := by
      rw [BasisHom.toLin_single, one_smul]
      have hsm : StrictMono (faceHom (1 : Fin 2) ∘ (simplexTop 0).1) :=
        (Fin.succAboveOrderEmb (1 : Fin 2)).strictMono.comp (simplexTop 0).2
      let v₀ : SimplexBasis 1 0 := ⟨faceHom (1 : Fin 2) ∘ (simplexTop 0).1, hsm⟩
      have hev : (simplexMap (ZMod ℓ) (faceHom (1 : Fin 2))).map 0 (simplexTop 0) =
          Finsupp.single v₀ (1 : ZMod ℓ) := by
        rw [simplexMap_map, dite_eq_left hsm]
      change (powTensor (fun _ ↦ 0) (by simp)
        (fun _ ↦ (simplexMap (ZMod ℓ) (faceHom (1 : Fin 2))).map 0 (simplexTop 0))) x₁ = 0
      simp_rw [hev]
      rw [powTensor_single, Finset.prod_const_one]
      refine Finsupp.single_eq_of_ne fun heq ↦ ?_
      have h0' := congrArg (fun z : PowCell (SimplexBasis 1) ℓ 0 ↦ z.val 0) heq.symm
      have hf := eq_of_heq (Sigma.mk.inj_iff.mp h0').2
      have hval := congrArg (fun f : SimplexBasis 1 0 ↦ f.1 0) hf
      have hval' : (0 : Fin 2) = 1 := hval
      exact absurd hval' (by decide)
    rw [h0, h1, neg_zero, add_zero]
  rw [hLHS, hRHS] at heval
  exact zero_ne_one heval

/-! ### 4. Descent of the Steenrod Diagonal to `NormBar k G` -/

/-- `G`-equivariant Steenrod diagonal on the normalized bar complex `NormBar k G`:
`normBarSteenrod k G ℓ s q x ∈ ((NormBar k G).pow ℓ)_{s + q}`. -/
def normBarSteenrod (k : Type) [CommRing k] (G : Type) (ℓ : ℕ) [NeZero ℓ]
    (s q : ℕ) (x : NonDegTuple G q) : ((NormBar k G).pow ℓ).B (s + q) →₀ k :=
  ((normBarEvalSimplex k x.1).pow ℓ).toLin (s + q) (steenrodVal k ℓ s q)

theorem normBarSteenrod_zero_zero (k : Type) [CommRing k] (G : Type) (ℓ : ℕ) [NeZero ℓ]
    (x : NonDegTuple G 0) :
    normBarSteenrod k G ℓ 0 0 x = Finsupp.single ⟨fun _ ↦ ⟨0, x⟩, by simp⟩ (1 : k) := by
  classical
  unfold normBarSteenrod steenrodVal
  rw [BasisHom.toLin_single, one_smul]
  have hev : (normBarEvalSimplex k x.1).map 0 (simplexTop 0) = Finsupp.single x (1 : k) := by
    rw [normBarEvalSimplex_map, simplexTop_val]
    simp only [Function.comp_id, x.2, ↓reduceDIte]
  change powTensor (fun _ ↦ 0) (by simp)
    (fun _ ↦ (normBarEvalSimplex k x.1).map 0 (simplexTop 0)) = _
  simp_rw [hev]
  rw [powTensor_single, Finset.prod_const_one]

theorem normBarSteenrod_mulLeft (k : Type) [CommRing k] (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ]
    (g : G) (s q : ℕ) (x : NonDegTuple G q) :
    normBarSteenrod k G ℓ s q (x.mulLeft g) =
      ((normBarMulLeftHom k G g).pow ℓ).toLin (s + q) (normBarSteenrod k G ℓ s q x) := by
  unfold normBarSteenrod
  rw [← BasisHom.pow_comp, ← normBarEvalSimplex_mulLeft]; rfl

theorem normBarSteenrod_eq_zero_of_gt (k : Type) [CommRing k] (G : Type)
    (ℓ : ℕ) [NeZero ℓ] (s q : ℕ) (h : (ℓ - 1) * q < s) (x : NonDegTuple G q) :
    normBarSteenrod k G ℓ s q x = 0 := by
  have hℓ : 1 ≤ ℓ := NeZero.one_le
  have hgt : ℓ * q < s + q := by zify [hℓ] at h ⊢; nlinarith
  have hempty : IsEmpty (((SimplexN k q).pow ℓ).B (s + q)) := simplexPowTuple_isEmpty_of_gt hgt
  have h0 : steenrodVal k ℓ s q = 0 := by ext y; exact (hempty.false y).elim
  unfold normBarSteenrod; rw [h0, map_zero]

theorem normBarSteenrod_top (G : Type) (ℓ : ℕ) [NeZero ℓ] (d : ℕ) (x : NonDegTuple G d) :
    normBarSteenrod (ZMod ℓ) G ℓ ((ℓ - 1) * d) d x =
      Finsupp.single ⟨fun _ ↦ ⟨d, x⟩, by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
        have hℓ : 1 ≤ ℓ := NeZero.one_le; zify [hℓ]; ring⟩ (steenrodConst ℓ d) := by
  classical
  unfold normBarSteenrod
  rw [steenrodVal_top_eq_single, BasisHom.toLin_single]
  have hev : (normBarEvalSimplex (ZMod ℓ) x.1).map d (simplexTop d) =
      Finsupp.single x (1 : ZMod ℓ) := by
    rw [normBarEvalSimplex_map, simplexTop_val]
    simp only [Function.comp_id, x.2, ↓reduceDIte]
  change steenrodConst ℓ d • powTensor (fun _ ↦ d) (by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      have hℓ : 1 ≤ ℓ := NeZero.one_le; zify [hℓ]; ring)
    (fun _ ↦ (normBarEvalSimplex (ZMod ℓ) x.1).map d (simplexTop d)) = _
  simp_rw [hev]
  rw [powTensor_single, Finset.prod_const_one, Finsupp.smul_single]
  exact congrArg (Finsupp.single _) (by rw [smul_eq_mul, mul_one])

/-- Degenerate tuples vanish under `normBarEvalSimplex` composed with `steenrodVal`. -/
theorem normBarEvalSimplex_steenrodVal_eq_zero_of_not_nonDeg (k : Type) [CommRing k]
    (G : Type) (ℓ : ℕ) [NeZero ℓ] (s q : ℕ) (y : Fin (q + 1) → G) (hnot : ¬ IsNonDeg y) :
    ((normBarEvalSimplex k y).pow ℓ).toLin (s + q) (steenrodVal k ℓ s q) = 0 := by
  rw [isNonDeg_iff] at hnot; push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  cases q with
  | zero => exact Fin.elim0 i
  | succ q' =>
    let y' : Fin (q' + 1) → G := y ∘ i.succ.succAbove
    have hfac : y = y' ∘ degenHom i := by
      funext j
      change y j = y (i.succ.succAbove (degenHom i j))
      by_cases hle : j.val ≤ i.val
      · have hD : degenHom i j = ⟨j.val, by have := i.isLt; omega⟩ := by
          rw [degenHom_apply, dite_eq_left hle]
        rw [hD, Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]
        rfl
      · have hD : degenHom i j = ⟨j.val - 1, by have := j.isLt; omega⟩ := by
          rw [degenHom_apply, dite_eq_right hle]
        by_cases heq : j.val = i.val + 1
        · have hj : j = i.succ := Fin.ext heq
          have hDi : degenHom i j = i := by
            rw [hD]; exact Fin.ext (by change j.val - 1 = i.val; omega)
          rw [hDi, Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp), hj, hi]
        · have hle' :
              i.succ ≤ (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (q' + 1)).castSucc := by
            rw [Fin.le_def]; change i.val + 1 ≤ j.val - 1; omega
          rw [hD, Fin.succAbove_of_le_castSucc _ _ hle']
          have hj : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (q' + 1)).succ = j :=
            Fin.ext (by change j.val - 1 + 1 = j.val; omega)
          rw [hj]
    rw [hfac, normBarEvalSimplex_comp_simplexMap, BasisHom.pow_comp]
    have hd := (steenrodVal_diff_and_degen k ℓ (s + (q' + 1)) s (q' + 1) rfl).2 q' rfl i
    rw [hd, map_zero]

/-- Boundary formula for `normBarSteenrod` in degree `s + q > 0`:
for `s = 0`, `∂(ψ_{0, q+1}(x)) = ψ_{0, q}(∂x)`;
for `s ≥ 1`, `∂(ψ_{s, q+1}(x)) = cycDiffOp (s - 1) (ψ_{s-1, q+1}(x)) + (-1)^s ψ_{s, q}(∂x)`. -/
theorem normBarSteenrod_diff_zero (k : Type) [CommRing k] (G : Type) (ℓ : ℕ) [NeZero ℓ]
    (q : ℕ) (x : NonDegTuple G (q + 1)) :
    ((NormBar k G).pow ℓ).diffLin q
        ((zero_add (q + 1)) ▸ normBarSteenrod k G ℓ 0 (q + 1) x) =
      (zero_add q) ▸
        (Finsupp.linearCombination k (normBarSteenrod k G ℓ 0 q)) ((NormBar k G).diff q x) := by
  classical
  have hcast : ∀ {a b : ℕ} (h : a = b) (z : ((SimplexN k (q + 1)).pow ℓ).B a →₀ k),
      ((normBarEvalSimplex k x.1).pow ℓ).toLin b (simplexPowCast k ℓ (q + 1) h z) =
        h ▸ ((normBarEvalSimplex k x.1).pow ℓ).toLin a z := fun h z ↦ by subst h; rfl
  unfold normBarSteenrod
  rw [← hcast (zero_add (q + 1)), BasisHom.diffLin_toLin]
  have hbdry := (steenrodVal_diff_and_degen k ℓ (q + 1) 0 (q + 1) (by omega)).1 (by omega)
  simp only [steenrodBdry] at hbdry
  have hbdry' : ((SimplexN k (q + 1)).pow ℓ).diffLin q
      (simplexPowCast k ℓ (q + 1) (zero_add (q + 1)) (steenrodVal k ℓ 0 (q + 1))) =
      ∑ j : Fin (q + 2), ((-1 : ℤ) ^ j.val) •
        ((simplexMap k (faceHom j)).pow ℓ).toLin q
          (simplexPowCast k ℓ q (zero_add q) (steenrodVal k ℓ 0 q)) := by
    have h := congrArg (simplexPowCast k ℓ (q + 1) (by omega : 0 + (q + 1) - 1 = q)) hbdry
    rw [← simplexPowCast_diffLin k ℓ (q + 1) (by omega), simplexPowCast_trans,
      simplexPowCast_trans, simplexPowCast_rfl] at h
    exact h
  rw [hbdry', map_sum]
  change _ = (zero_add q) ▸
    (Finsupp.linearCombination k (normBarSteenrod k G ℓ 0 q)) (normBarDiff k G q x)
  simp_rw [normBarDiff_eq]
  rw [map_sum, eqRec_sum (F := fun m ↦ ((NormBar k G).pow ℓ).B m →₀ k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_zsmul, eqRec_zsmul (F := fun m ↦ ((NormBar k G).pow ℓ).B m →₀ k)]; congr 1
  rw [← BasisHom.pow_comp, ← normBarEvalSimplex_comp_simplexMap]
  have hcast_j : ∀ {a b : ℕ} (h : a = b) (z : ((SimplexN k q).pow ℓ).B a →₀ k),
      ((normBarEvalSimplex k (x.1 ∘ faceHom j)).pow ℓ).toLin b (simplexPowCast k ℓ q h z) =
        h ▸ ((normBarEvalSimplex k (x.1 ∘ faceHom j)).pow ℓ).toLin a z := fun h z ↦ by
    subst h; rfl
  rw [hcast_j]
  congr 1
  by_cases hnd : IsNonDeg (x.1 ∘ j.succAbove)
  · rw [dite_eq_left hnd, Finsupp.linearCombination_single, one_smul]; rfl
  · rw [dite_eq_right hnd, map_zero]
    exact normBarEvalSimplex_steenrodVal_eq_zero_of_not_nonDeg k G ℓ 0 q (x.1 ∘ j.succAbove) hnd

theorem normBarSteenrod_diff_succ (k : Type) [CommRing k] (G : Type) (ℓ : ℕ) [NeZero ℓ]
    (s q : ℕ) (x : NonDegTuple G (q + 1)) :
    ((NormBar k G).pow ℓ).diffLin (s + q + 1)
      ((by omega : (s + 1) + (q + 1) = (s + q + 1) + 1) ▸ normBarSteenrod k G ℓ (s + 1) (q + 1) x) =
      ((by omega : s + (q + 1) = s + q + 1) ▸
        cycDiffOp (NormBar k G) ℓ s (s + (q + 1)) (normBarSteenrod k G ℓ s (q + 1) x)) +
      ((-1 : ℤ) ^ (s + 1)) •
        ((by omega : (s + 1) + q = s + q + 1) ▸
          (Finsupp.linearCombination k (normBarSteenrod k G ℓ (s + 1) q))
            ((NormBar k G).diff q x)) := by
  classical
  have hbdry := (steenrodVal_diff_and_degen k ℓ ((s + 1) + (q + 1)) (s + 1) (q + 1) rfl).1
    (by omega)
  simp only [steenrodBdry] at hbdry
  have hcast : ∀ {a b : ℕ} (h : a = b) (z : ((SimplexN k (q + 1)).pow ℓ).B a →₀ k),
      ((normBarEvalSimplex k x.1).pow ℓ).toLin b (simplexPowCast k ℓ (q + 1) h z) =
        h ▸ ((normBarEvalSimplex k x.1).pow ℓ).toLin a z := fun h z ↦ by subst h; rfl
  have hL : ((NormBar k G).pow ℓ).diffLin (s + q + 1)
      ((by omega : (s + 1) + (q + 1) = (s + q + 1) + 1) ▸
        normBarSteenrod k G ℓ (s + 1) (q + 1) x) =
      ((normBarEvalSimplex k x.1).pow ℓ).toLin (s + q + 1)
        (((SimplexN k (q + 1)).pow ℓ).diffLin (s + q + 1)
          (simplexPowCast k ℓ (q + 1) (by omega) (steenrodVal k ℓ (s + 1) (q + 1)))) := by
    unfold normBarSteenrod
    rw [← hcast (by omega : (s + 1) + (q + 1) = (s + q + 1) + 1), BasisHom.diffLin_toLin]
  rw [hL]
  have hbdry' : ((SimplexN k (q + 1)).pow ℓ).diffLin (s + q + 1)
      (simplexPowCast k ℓ (q + 1) (by omega) (steenrodVal k ℓ (s + 1) (q + 1))) =
      simplexPowCast k ℓ (q + 1) (by omega : s + (q + 1) = s + q + 1)
        (cycDiffOp (SimplexN k (q + 1)) ℓ s (s + (q + 1)) (steenrodVal k ℓ s (q + 1)) +
          ((-1 : ℤ) ^ (s + 1)) • ∑ j : Fin (q + 2), ((-1 : ℤ) ^ j.val) •
            simplexPowCast k ℓ (q + 1) (by omega : (s + 1) + q = s + (q + 1))
              (((simplexMap k (faceHom j)).pow ℓ).toLin ((s + 1) + q)
                (steenrodVal k ℓ (s + 1) q))) := by
    have h := congrArg
      (simplexPowCast k ℓ (q + 1) (by omega : (s + 1) + (q + 1) - 1 = s + q + 1)) hbdry
    rw [← simplexPowCast_diffLin k ℓ (q + 1) (by omega), simplexPowCast_trans,
      simplexPowCast_trans] at h
    exact h
  rw [hbdry', hcast, map_add, cycDiffOp_comm_powHom, map_zsmul, map_sum]
  rw [eqRec_add (F := fun m ↦ ((NormBar k G).pow ℓ).B m →₀ k) (by omega : s + (q + 1) = s + q + 1),
    eqRec_zsmul (F := fun m ↦ ((NormBar k G).pow ℓ).B m →₀ k) (by omega : s + (q + 1) = s + q + 1)]
  congr 2
  have hface_sum : ∑ j : Fin (q + 2),
      ((normBarEvalSimplex k x.1).pow ℓ).toLin (s + (q + 1))
        (((-1 : ℤ) ^ j.val) •
          simplexPowCast k ℓ (q + 1) (by omega : (s + 1) + q = s + (q + 1))
            (((simplexMap k (faceHom j)).pow ℓ).toLin ((s + 1) + q)
              (steenrodVal k ℓ (s + 1) q))) =
      (by omega : (s + 1) + q = s + (q + 1)) ▸
        (Finsupp.linearCombination k (normBarSteenrod k G ℓ (s + 1) q))
          ((NormBar k G).diff q x) := by
    change _ = (by omega : (s + 1) + q = s + (q + 1)) ▸
      (Finsupp.linearCombination k (normBarSteenrod k G ℓ (s + 1) q)) (normBarDiff k G q x)
    simp_rw [normBarDiff_eq]
    rw [map_sum, eqRec_sum (F := fun m ↦ ((NormBar k G).pow ℓ).B m →₀ k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, hcast, map_zsmul, eqRec_zsmul (F := fun m ↦ ((NormBar k G).pow ℓ).B m →₀ k),
      ← BasisHom.pow_comp, ← normBarEvalSimplex_comp_simplexMap]
    congr 2
    by_cases hnd : IsNonDeg (x.1 ∘ j.succAbove)
    · rw [dite_eq_left hnd, Finsupp.linearCombination_single, one_smul]; rfl
    · rw [dite_eq_right hnd, map_zero]
      exact normBarEvalSimplex_steenrodVal_eq_zero_of_not_nonDeg k G ℓ (s + 1) q
        (x.1 ∘ j.succAbove) hnd
  rw [hface_sum]

end SteenrodDiagonal

end PaperLib.Algebra.KTheory.QuillenFiniteField
