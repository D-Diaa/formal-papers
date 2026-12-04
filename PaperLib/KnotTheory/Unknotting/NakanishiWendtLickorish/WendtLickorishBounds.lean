/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Unknotting.NakanishiWendtLickorish.DoubleCoverBounds
public import PaperLib.KnotTheory.Unknotting.NakanishiWendtLickorish.DoubleCoverIsometry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Braid.Word
import TauCeti.KnotTheory.BraidWord.SeifertMatrix.Basic

/-!
# Branched-Cover Homology, Crossing-Word, and Knot-Determinant Bounds

Reusable knot-theoretic and linear-algebraic lemmas supporting the Nakanishi, Wendt, and
Lickorish unknotting-number bounds under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Cyclic branched cover homology invariance and rank bounds**: S-equivalence invariance of
   `m`-fold cyclic branched cover homology and the Nakanishi generator bound
   `μ_ℤ(H₁(Σ_m(K); ℤ)) ≤ (m - 1) * m(K)`.
2. **`p`-rank, crossing-flip, and braid-word Seifert-loop helpers**: `p`-rank lower bounds from
   surjections onto `Fin k → ZMod p`, crossing steps via letter sign flips, two-step
   crossing-graph distance bounds, Seifert-loop classification for two-block six-crossing braid
   words, and a `3`-rank lower bound from mod-`3` row congruences.
3. **Determinant helpers**: submatrix reindexing invariance of `knotDeterminant`.

## Main results

* `PaperLib.KnotTheory.Unknotting.sEquivalent_nonempty_cyclicBranchedHomology_linearEquiv`:
  S-equivalent integral square matrices have `ℤ`-linearly isomorphic `m`-fold cyclic branched
  cover homology modules.
* `PaperLib.KnotTheory.Unknotting.moduleMinGen_cyclicBranchedHomology_le_mul_nakanishiIndex`:
  for `m > 0` and any Seifert matrix `V` representing a knot `K`, `cyclicBranchedHomology m V` is
  finitely generated over `ℤ` by at most `(m - 1) * nakanishiIndex K` elements.
* `PaperLib.KnotTheory.Unknotting.pRank_ge_of_surjective_pi_zmod`: a surjection from a finite
  abelian group `Q` onto `Fin k → ZMod p` forces `k ≤ AddCommGroup.pRank Q p`.
* `PaperLib.KnotTheory.Unknotting.crossingStep_word_flip` and
  `PaperLib.KnotTheory.Unknotting.edist_crossingGraph_le_two_of_steps`: crossing-step letter
  sign-flip and two-step unknotting-number bounds.
* `PaperLib.KnotTheory.Unknotting.sixLoopWord_mem_seifertLoops_iff` and
  `PaperLib.KnotTheory.Unknotting.sixLoop_two_le_pRank`: six-crossing two-block Seifert-loop
  classification and double-branched-cover `3`-rank bound.
* `PaperLib.KnotTheory.Unknotting.knotDeterminant_submatrix`: reindexing invariance of
  `knotDeterminant`.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer-Verlag, New York, 1997, Chapters 2, 6, and 8.
* W. B. R. Lickorish, *The unknotting number of a classical knot*, Contemp. Math. 44 (1985),
  117–121.
* Y. Nakanishi, *A note on unknotting number*, Math. Sem. Notes Kobe Univ. 9 (1981), 99–108.
* H. Wendt, *Die Gordische Auflösung von Knoten*, Math. Z. 42 (1937), 680–696.
-/

public section

open scoped Matrix Polynomial
open Matrix LaurentPolynomial TauCeti TauCeti.KnotTheory KnotTheory.Unknotting

namespace PaperLib.KnotTheory.Unknotting

/-! ### Section 1: Cyclic Branched Cover Homology Invariance and Generator Bounds -/

section CyclicBranchedHomology

private noncomputable def cyclicBranchedHomologyCongr {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ℕ) {V : Matrix ι ι ℤ} {W : Matrix κ κ ℤ}
    (eM : SeifertAlexanderModule V ≃ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule W) :
    cyclicBranchedHomology m V ≃ₗ[ℤ] cyclicBranchedHomology m W := by
  let J₁ := LinearMap.range ((T (m : ℤ) - (1 : ℤ[T;T⁻¹])) •
    (LinearMap.id : SeifertAlexanderModule V →ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule V))
  let J₂ := LinearMap.range ((T (m : ℤ) - (1 : ℤ[T;T⁻¹])) •
    (LinearMap.id : SeifertAlexanderModule W →ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule W))
  have hmap : (J₁.restrictScalars ℤ).map (eM.restrictScalars ℤ).toLinearMap =
      J₂.restrictScalars ℤ := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨eM x, by simp [map_smul]⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨(T (m : ℤ) - (1 : ℤ[T;T⁻¹])) • eM.symm y, ⟨eM.symm y, rfl⟩, ?_⟩
      simp [map_smul]
  exact Submodule.Quotient.equiv (J₁.restrictScalars ℤ) (J₂.restrictScalars ℤ)
    (eM.restrictScalars ℤ) hmap

private noncomputable def cyclicBranchedHomologySubmatrixEquiv {ι κ : Type*} [Fintype ι]
    [Fintype κ] (m : ℕ) (V : Matrix ι ι ℤ) (e : κ ≃ ι) :
    cyclicBranchedHomology m (V.submatrix e e) ≃ₗ[ℤ] cyclicBranchedHomology m V :=
  cyclicBranchedHomologyCongr m (seifertAlexanderModuleSubmatrixEquiv V e)

/-- S-equivalent square matrices have `ℤ`-linearly isomorphic `m`-fold cyclic branched cover
homologies `cyclicBranchedHomology m V`. -/
theorem sEquivalent_nonempty_cyclicBranchedHomology_linearEquiv (m : ℕ)
    {V W : IntegralSquareMatrix} (h : IntegralSquareMatrix.SEquivalent V W) :
    Nonempty (cyclicBranchedHomology m V.2 ≃ₗ[ℤ] cyclicBranchedHomology m W.2) :=
  let ⟨eM⟩ := sEquivalent_nonempty_seifertAlexanderModule_linearEquiv h
  ⟨cyclicBranchedHomologyCongr m eM⟩

/-- For any knot `K`, representing Seifert matrix `V`, and `m > 0`, `cyclicBranchedHomology m V`
is finitely generated over `ℤ` by at most `(m - 1) * nakanishiIndex K` elements. -/
theorem moduleMinGen_cyclicBranchedHomology_le_mul_nakanishiIndex {K : BraidKnotQuotient}
    {ι : Type*} [Fintype ι] {V : Matrix ι ι ℤ}
    (hK : IsBraidKnot K) (hV_rep : RepresentsKnot K V) {m : ℕ} (hm : 0 < m) :
    Module.Finite ℤ (cyclicBranchedHomology m V) ∧
      moduleMinGen ℤ (cyclicBranchedHomology m V) ≤ (m - 1) * nakanishiIndex K := by
  classical
  obtain ⟨n, w, hwK, hwu, hseq⟩ := (representsKnot_iff V).mp hV_rep
  have hw_knot : IsKnotSeifertMatrix w.seifertMatrix :=
    isKnotSeifertMatrix_of_representsKnot hK (representsKnot_of_toBraid_eq hwK hwu)
  obtain ⟨hfin_w, hle_w⟩ := moduleMinGen_cyclicBranchedHomology_le hw_knot hm
  obtain ⟨eMid⟩ := sEquivalent_nonempty_cyclicBranchedHomology_linearEquiv m hseq
  let eL : cyclicBranchedHomology m w.seifertMatrix ≃ₗ[ℤ]
      cyclicBranchedHomology m (braidIntegralSeifertMatrix w).2 :=
    (cyclicBranchedHomologySubmatrixEquiv m w.seifertMatrix (Fintype.equivFin _).symm).symm
  let eR : cyclicBranchedHomology m (V.submatrix (Fintype.equivFin ι).symm
      (Fintype.equivFin ι).symm) ≃ₗ[ℤ] cyclicBranchedHomology m V :=
    cyclicBranchedHomologySubmatrixEquiv m V (Fintype.equivFin ι).symm
  let eAll := (eL.trans eMid).trans eR
  have hfin : Module.Finite ℤ (cyclicBranchedHomology m V) := Module.Finite.equiv eAll
  refine ⟨hfin, ?_⟩
  rw [← moduleMinGen_congr eAll, nakanishiIndex_eq_of_toBraid_eq hwK hwu]
  exact hle_w

end CyclicBranchedHomology

/-! ### Section 2: `p`-Rank, Crossing-Flip, and Braid-Word Seifert-Loop Helpers -/

section TechnicalHelpers

/-- Lower bound on the `p`-rank of a finite abelian group `Q` from a surjective homomorphism
onto `Fin k → ZMod p`. -/
theorem pRank_ge_of_surjective_pi_zmod {Q : Type*} [AddCommGroup Q] [Finite Q]
    {p k : ℕ} (hp : p.Prime) (f : Q →+ (Fin k → ZMod p)) (hf : Function.Surjective f) :
    k ≤ AddCommGroup.pRank Q p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let H := AddCommGroup.nsmulSubgroup Q p
  have hH_le : H ≤ f.ker := by
    intro _ hx
    rw [AddCommGroup.mem_nsmulSubgroup_iff] at hx
    rcases hx with ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker, map_nsmul]
    funext i; simp [nsmul_eq_mul]
  let f' : (Q ⧸ H) →+ (Fin k → ZMod p) := QuotientAddGroup.lift H f hH_le
  have hf' : Function.Surjective f' := fun y ↦
    let ⟨x, hx⟩ := hf y; ⟨QuotientAddGroup.mk x, hx⟩
  have hcard_le : p ^ k ≤ Nat.card (Q ⧸ H) := by
    have h1 := Nat.card_le_card_of_surjective f' hf'
    simpa [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin] using h1
  have hcard_eq : Nat.card (Q ⧸ H) = Nat.card (AddSubgroup.torsionBy Q (p : ℤ)) :=
    Nat.mul_left_cancel Nat.card_pos <| by
      calc Nat.card H * Nat.card (Q ⧸ H) = Nat.card H * H.index := by rw [AddSubgroup.index_eq_card]
        _ = Nat.card Q := H.card_mul_index
        _ = Nat.card H * Nat.card (AddSubgroup.torsionBy Q (p : ℤ)) :=
            (AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy Q p).symm
  rw [hcard_eq, AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp,
    Nat.pow_le_pow_iff_right hp.one_lt] at hcard_le
  exact hcard_le

/-- Flipping the sign of a single letter in a braid word yields an `IsCrossingStep` between the
represented Markov braids. -/
theorem crossingStep_word_flip (n : ℕ) (u v : BraidWord (n + 1))
    (i : Fin (n + 1 - 1)) (ε : ℤˣ) :
    IsCrossingStep ⟨n, (u ++ (i, ε) :: v).toBraid⟩ ⟨n, (u ++ (i, -ε) :: v).toBraid⟩ := by
  exact isCrossingStep_iff.mpr ⟨n, u.toBraid, v.toBraid, i, ε,
    by rw [BraidWord.toBraid_append, BraidWord.toBraid_cons, mul_assoc],
    by rw [BraidWord.toBraid_append, BraidWord.toBraid_cons, Units.val_neg, mul_assoc]⟩

/-- Two crossing moves from `K` via `M` to `unknotBraid` witness `braidUnknottingNumber K ≤ 2`
and `IsBraidKnot K`. -/
theorem edist_crossingGraph_le_two_of_steps {K M : BraidKnotQuotient}
    (h₁ : IsCrossingMove K M) (h₂ : IsCrossingMove M unknotBraid) :
    braidUnknottingNumber K ≤ 2 ∧ IsBraidKnot K := by
  have hed : braidUnknottingNumber K ≤ 2 := by
    rw [braidUnknottingNumber_def]
    calc crossingGraph.edist K unknotBraid
        ≤ crossingGraph.edist K M + crossingGraph.edist M unknotBraid :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (edist_crossingGraph_le_one_of_isCrossingMove h₁)
          (edist_crossingGraph_le_one_of_isCrossingMove h₂)
      _ = 2 := rfl
  refine ⟨hed, ?_⟩
  rw [isBraidKnot_iff, h₁.componentCount_eq, h₂.componentCount_eq, braidComponentCount_unknot]

/-- Classification of Seifert loops for a six-crossing braid word whose first three crossings are
on strand level `0` and last three are on strand level `1`. -/
theorem sixLoopWord_mem_seifertLoops_iff {n : ℕ} (w : BraidWord n)
    (hlen : w.length = 6)
    (hlvl : ∀ k : ℕ, k < 6 → w.levelAt k = some (if k < 3 then 0 else 1))
    (p : ℕ × ℕ) :
    p ∈ w.seifertLoops ↔ p = (0, 1) ∨ p = (1, 2) ∨ p = (3, 4) ∨ p = (4, 5) := by
  rw [BraidWord.mem_seifertLoops, BraidWord.isSeifertLoop_iff, hlen]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [hlvl p.1 (by omega), hlvl p.2 h2, Option.some.injEq] at h3
    by_cases hgap : p.1 + 1 < p.2
    · have hk := h4 (p.1 + 1) hgap (by omega)
      rw [hlvl (p.1 + 1) (by omega), hlvl p.1 (by omega), ne_eq, Option.some.injEq] at hk
      split_ifs at h3 hk <;> omega
    · rcases p with ⟨a, b⟩
      change a < b at h1; change b < 6 at h2
      have hba : b = a + 1 := by omega
      subst hba
      dsimp only at h3
      have ha : a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 := by split_ifs at h3 <;> omega
      rcases ha with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;>
      refine ⟨by omega, by omega, by simp [hlvl], fun k hk1 hk2 ↦ by omega⟩

/-- A six-loop knot braid word whose reindexed symmetrized Seifert matrix has two pairs of rows
agreeing modulo `3` has double-branched-cover `3`-rank at least `2`. -/
theorem sixLoop_two_le_pRank {n : ℕ} {w : BraidWord (n + 1)}
    (hKnot : IsKnotSeifertMatrix w.seifertMatrix)
    (e : Fin 4 ≃ w.seifertLoops)
    (hrow0 : ∀ j : Fin 4,
      ((w.seifertMatrix.submatrix e e + (w.seifertMatrix.submatrix e e)ᵀ) 0 j -
       (w.seifertMatrix.submatrix e e + (w.seifertMatrix.submatrix e e)ᵀ) 1 j : ZMod 3) = 0)
    (hrow1 : ∀ j : Fin 4,
      ((w.seifertMatrix.submatrix e e + (w.seifertMatrix.submatrix e e)ᵀ) 2 j -
       (w.seifertMatrix.submatrix e e + (w.seifertMatrix.submatrix e e)ᵀ) 3 j : ZMod 3) = 0) :
    2 ≤ AddCommGroup.pRank (doubleBranchedBilinearModule w.seifertMatrix hKnot) 3 := by
  let V := w.seifertMatrix
  let V₀ := V.submatrix e e
  let G₀ := V₀ + V₀ᵀ
  obtain ⟨e₂⟩ := doubleBranchedBilinearModule_linearEquiv_cyclicBranchedHomologyTwo V hKnot
  let eVec : (Fin 4 → ℤ) ≃ₗ[ℤ] (w.seifertLoops → ℤ) :=
    { toFun := fun u a ↦ u (e.symm a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v i ↦ v (e i)
      left_inv := fun u ↦ funext fun i ↦ by simp
      right_inv := fun v ↦ funext fun a ↦ by simp }
  let e_sub : ((Fin 4 → ℤ) ⧸ LinearMap.range G₀.mulVecLin) ≃ₗ[ℤ]
      ((w.seifertLoops → ℤ) ⧸ LinearMap.range (V + Vᵀ).mulVecLin) :=
    Submodule.Quotient.equiv _ _ eVec (by
      apply le_antisymm
      · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨eVec u, funext fun a ↦ ?_⟩
        simp only [eVec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G₀, V₀, Matrix.add_apply,
          Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
        simpa [Equiv.symm_apply_apply] using
          (Equiv.sum_comp e fun x ↦ (V a x + V x a) * u (e.symm x)).symm
      · rintro _ ⟨v, rfl⟩
        refine ⟨G₀ *ᵥ (fun i ↦ v (e i)), ⟨fun i ↦ v (e i), rfl⟩, funext fun a ↦ ?_⟩
        simp only [eVec, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
          dotProduct, G₀, V₀, Matrix.add_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
          Equiv.apply_symm_apply]
        exact Equiv.sum_comp e fun x ↦ (V a x + V x a) * v x)
  let eC := cyclicBranchedHomologyTwoLinearEquiv V hKnot
  let eAll := (e₂.trans eC.toAddEquiv).trans e_sub.symm.toAddEquiv
  let _ : Finite ((Fin 4 → ℤ) ⧸ LinearMap.range G₀.mulVecLin) := Finite.of_equiv _ eAll.toEquiv
  let π : (Fin 4 → ℤ) →+ (Fin 2 → ZMod 3) :=
    { toFun := fun v ↦ ![(v 0 - v 1 : ZMod 3), (v 2 - v 3 : ZMod 3)]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := fun a b ↦ by
        ext i; fin_cases i <;> simp [Pi.add_apply] <;> ring }
  have hrow_zero : ∀ (r₀ r₁ : Fin 4) (u : Fin 4 → ℤ),
      (∀ j : Fin 4, (G₀ r₀ j - G₀ r₁ j : ZMod 3) = 0) →
      (((G₀ *ᵥ u) r₀ - (G₀ *ᵥ u) r₁ : ℤ) : ZMod 3) = 0 := fun r₀ r₁ u hrow ↦ by
    simp only [Matrix.mulVec, dotProduct, Int.cast_sub, Int.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← Int.cast_sub, ← sub_mul, Int.cast_mul, Int.cast_sub, hrow j, zero_mul]
  have hker : LinearMap.range G₀.mulVecLin ≤ π.toIntLinearMap.ker := by
    rintro _ ⟨u, rfl⟩
    change π (G₀ *ᵥ u) = 0
    ext i; fin_cases i
    · simpa [π, Int.cast_sub] using hrow_zero 0 1 u hrow0
    · simpa [π, Int.cast_sub] using hrow_zero 2 3 u hrow1
  let πQ : ((Fin 4 → ℤ) ⧸ LinearMap.range G₀.mulVecLin) →+ (Fin 2 → ZMod 3) :=
    (LinearMap.range G₀.mulVecLin).liftQ π.toIntLinearMap hker
  have hsurj : Function.Surjective πQ := fun y ↦ by
    refine ⟨Submodule.Quotient.mk ![((y 0).val : ℤ), 0, ((y 1).val : ℤ), 0], ?_⟩
    change π ![((y 0).val : ℤ), 0, ((y 1).val : ℤ), 0] = y
    ext i; fin_cases i <;> simp [π]
  rw [AddCommGroup.pRank_congr eAll]
  exact pRank_ge_of_surjective_pi_zmod (by decide) πQ hsurj

end TechnicalHelpers

/-! ### Section 3: Knot Determinant Reindexing Helper -/

section DeterminantHelpers

/-- Reindexing a square integer matrix by a bijection preserves its `knotDeterminant`. -/
theorem knotDeterminant_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι ι ℤ) (e : κ ≃ ι) :
    knotDeterminant (M.submatrix e e) = knotDeterminant M := by
  rw [knotDeterminant_def, knotDeterminant_def, Matrix.transpose_submatrix,
    show M.submatrix e e + Mᵀ.submatrix e e = (M + Mᵀ).submatrix e e from rfl,
    Matrix.det_submatrix_equiv_self]

end DeterminantHelpers

end PaperLib.KnotTheory.Unknotting
