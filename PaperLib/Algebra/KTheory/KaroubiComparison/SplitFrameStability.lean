/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.Algebra.KTheory.KaroubiComparison.SimplicialGroupHomotopy
public import PaperLib.Algebra.KTheory.SuslinLinearStability
public import PaperLib.NumberTheory.Iwasawa.SouleChernStability.UnimodularFrameAcyclic

/-!
# Split Unimodular Frames, Pure-Block Stabilizers, and Soulé-Rank Bar Factorization

Following R. Charney (*J. Pure Appl. Algebra* **19** (1980), 107–129), W. van der Kallen (*Invent.
Math.* **60** (1980), 269–295), and C. Soulé (*Invent. Math.* **55** (1979), 251–295; *J. Reine
Angew. Math.* **517** (1999), 199–209), this module develops under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, `0` megatheorems) biorthogonal split unimodular frames,
their pure-block `GL_{N-k}(R)` stabilizers, transitive elementary actions over rings of stable
range `2`, functoriality of `constGroupHomologyAddEquiv`, and the exact factorization of
`arithToDeltaBarHom` at Soulé's stability rank `souleRank i = 4 * i + 2`:

## Main definitions

* `PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability.SplitUnimodularFrame`:
  explicitly biorthogonal `k`-frames `(cols, rows)` in `R^N` satisfying `rows_a · cols_b = δ_{a,b}`.
* `PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability.stdSplitFrame`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability.splitFrameAct`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability.upperSplitShearSL`:
  coordinate split `k`-frame, contragredient `GL_N(R)`-action, and upper-right elementary shear in
  `SL_N(R)` clearing dual-row tails while fixing coordinate columns.
* `PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability.splitFrameStabilizerSubgroup`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability.splitFrameStabilizerMulEquiv`:
  stabilizer subgroup of `stdSplitFrame k N R hkn` in `GL_N(R)` and its canonical multiplicative
  isomorphism with `GL_{N-k}(R)` (with zero unipotent radical).
* `PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability.souleRankStableBarEquiv`:
  additive isomorphism `ArithHomology F₀ (souleRank i) q ≃+ SimplicialBarHomology
  (homSource (constToDeltaStable (𝓞 F₀))) q` under colimit homology stability at `souleRank i`.

## Main results

* `exists_slElementary_splitFrameAct_eq_stdSplitFrame`: over any commutative ring `R` with
  `Ring.HasStableRange 2 R` and `k + 2 ≤ N`, `slElementarySubgroup N R` acts transitively on
  `SplitUnimodularFrame k N R`.
* `upperSplitShear_fixes_cols_not_splitFrame`: sharpness showing the column-frame stabilizer
  strictly contains `splitFrameStabilizerSubgroup` whenever `1 ≤ k`, `k + 1 ≤ N`, and `[Nontrivial
  R]`.
* `constGroupHomologyAddEquiv_naturality` and `arithToDeltaBarHom_factor`: functoriality of
  `constGroupHomologyAddEquiv` along arbitrary group homomorphisms and exact factorization of
  `arithToDeltaBarHom F₀ N q` through `glHomologyToStable` and `constToDeltaStable`.
* `souleRankStableBarZeroEquiv` and `stableBarOneEquivOfIsGE2`: unconditional `q = 0` and `q = 1`
  finite-to-stable classifying-bar homology isomorphisms.

## References

* R. M. Charney, *Homology stability for $\mathrm{GL}_n$ of a Dedekind domain*, Invent. Math. **56**
  (1980), 1–17; *On a theorem of Vogtmann*, J. Pure Appl. Algebra **19** (1980), 107–129.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. **60** (1980), 269–295.
* C. Soulé, *Perfect forms and the Vandiver conjecture*, J. Reine Angew. Math. **517** (1999),
  199–209.
-/

public noncomputable section

open CategoryTheory IsDedekindDomain Matrix NumberField
open PaperLib.Algebra.KTheory.HomologyStability
  (trivialGLRep trivialStableGLRep trivialResHom glToStable glHomologyToStable
    isIso_glHomologyToStable_zero isIso_glHomologyToStable_one_of_three_le
    hasStableRange_two_of_isDedekindDomain)
open PaperLib.Algebra.KTheory.SuslinLinearStability
  (slElementarySubgroup mem_slElementarySubgroup_iff_toGL unstableToGL unstableToSL
    stabilizeGL_unstableToGL range_unstableToSL UnimodularFrame)
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.UnimodularFrameAcyclic
  (souleRank frameAct stdFrame exists_elementary_act_eq_stdFrame)
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz
open PaperLib.Algebra.KTheory.KaroubiComparison.SimplicialGroupHomotopy
open scoped BigOperators NumberField
open scoped PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz

namespace PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability

universe u v

/-! ### 1. Biorthogonal Split Unimodular Frames and Transitive Elementary Actions -/

/-- Biorthogonal split unimodular `k`-frame in `R^N` (Charney 1980), consisting of `k` column
vectors `cols` and `k` dual row vectors `rows` satisfying `∑ m, rows a m * cols b m = δ_{a, b}`
(`\label{def:kc-sfs-split-frame}`). -/
@[ext]
structure SplitUnimodularFrame (k N : ℕ) (R : Type u) [CommRing R] where
  /-- Ordered `k`-tuple of unimodular frame columns in `R^N`. -/
  cols : Fin k → Fin N → R
  /-- Ordered `k`-tuple of dual splitting rows in `(R^N)^*`. -/
  rows : Fin k → Fin N → R
  /-- Exact Kronecker biorthogonality `⟨rows a, cols b⟩ = δ_{a, b}`. -/
  biorthogonal :
    ∀ a b : Fin k, (∑ m : Fin N, rows a m * cols b m) = if a = b then 1 else 0

/-- Standard coordinate split `k`-frame `(e_0, ..., e_{k-1}; e_0^*, ..., e_{k-1}^*)` for `k ≤ N`
(`\label{def:kc-sfs-split-frame}`). -/
@[expose] def stdSplitFrame (k N : ℕ) (R : Type u) [CommRing R] (hkn : k ≤ N) :
    SplitUnimodularFrame k N R where
  cols a := Pi.single (Fin.castLE hkn a) 1
  rows a := Pi.single (Fin.castLE hkn a) 1
  biorthogonal a b := by
    rw [Finset.sum_eq_single (Fin.castLE hkn a)]
    · by_cases hab : a = b
      · subst hab
        simp
      · simp [hab, (Fin.castLE_injective hkn).ne hab]
    · intro m _ hm
      simp [Pi.single_eq_of_ne hm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Contragredient left action `g · (cols, rows) = (g · cols, (g⁻¹)ᵀ · rows)` of `GL_N(R)` on
`SplitUnimodularFrame k N R` (`\label{def:kc-sfs-split-frame}`). -/
@[expose] def splitFrameAct {k N : ℕ} {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (u : SplitUnimodularFrame k N R) : SplitUnimodularFrame k N R where
  cols a := g.val *ᵥ u.cols a
  rows a := (g⁻¹).val.transpose *ᵥ u.rows a
  biorthogonal a b := by
    change dotProduct ((g⁻¹).val.transpose *ᵥ u.rows a) (g.val *ᵥ u.cols b) = _
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Units.inv_mul, Matrix.vecMul_one]
    exact u.biorthogonal a b

/-- Forgetful projection from `SplitUnimodularFrame k N R` to `UnimodularFrame k N R`
(`\label{def:kc-sfs-split-frame}`). -/
@[expose] def toUnimodularFrame {k N : ℕ} {R : Type u} [CommRing R]
    (u : SplitUnimodularFrame k N R) : UnimodularFrame k N R :=
  ⟨u.cols, ⟨u.rows, u.biorthogonal⟩⟩

/-- Identity law for `splitFrameAct` (`\label{def:kc-sfs-split-frame}`). -/
theorem splitFrameAct_one {k N : ℕ} {R : Type u} [CommRing R] (u : SplitUnimodularFrame k N R) :
    splitFrameAct 1 u = u := by
  ext a m
  · exact congrFun (Matrix.one_mulVec (u.cols a)) m
  · simp [splitFrameAct]

/-- Multiplicative associativity of `splitFrameAct` (`\label{def:kc-sfs-split-frame}`). -/
theorem splitFrameAct_mul {k N : ℕ} {R : Type u} [CommRing R] (g h : GL (Fin N) R)
    (u : SplitUnimodularFrame k N R) :
    splitFrameAct (g * h) u = splitFrameAct g (splitFrameAct h u) := by
  ext a m
  · exact congrFun (Matrix.mulVec_mulVec (u.cols a) g.val h.val).symm m
  · have hinv : ((g * h)⁻¹).val.transpose = (g⁻¹).val.transpose * (h⁻¹).val.transpose := by
      rw [DivisionMonoid.mul_inv_rev g h, Units.val_mul, Matrix.transpose_mul]
    change (((g * h)⁻¹).val.transpose *ᵥ u.rows a) m =
      ((g⁻¹).val.transpose *ᵥ ((h⁻¹).val.transpose *ᵥ u.rows a)) m
    rw [hinv, Matrix.mulVec_mulVec]

private def upperSplitNilpotent {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (B : Fin k → Fin (N - k) → R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun p q ↦
    if hp : p.val < k then
      if hq : k ≤ q.val then B ⟨p.val, hp⟩ ⟨q.val - k, by omega⟩ else 0
    else 0

private theorem upperSplitNilpotent_mul_zero {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (B₁ B₂ : Fin k → Fin (N - k) → R) :
    upperSplitNilpotent hkn B₁ * upperSplitNilpotent hkn B₂ = 0 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  unfold upperSplitNilpotent
  simp only [Matrix.of_apply]
  by_cases hm : m.val < k
  · have hnot : ¬ (k ≤ m.val) := not_le_of_gt hm
    simp [hm, hnot]
  · simp [hm]

private theorem upperSplitNilpotent_add {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (B₁ B₂ : Fin k → Fin (N - k) → R) :
    upperSplitNilpotent hkn (B₁ + B₂) =
      upperSplitNilpotent hkn B₁ + upperSplitNilpotent hkn B₂ := by
  ext p q
  unfold upperSplitNilpotent
  simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs
  all_goals abel

private theorem one_add_upperSplit_mul {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (B₁ B₂ : Fin k → Fin (N - k) → R) :
    (1 + upperSplitNilpotent hkn B₁) * (1 + upperSplitNilpotent hkn B₂) =
      1 + upperSplitNilpotent hkn (B₁ + B₂) := by
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul,
    upperSplitNilpotent_mul_zero hkn B₁ B₂, add_zero, add_assoc, upperSplitNilpotent_add]

private theorem det_one_add_upperSplit {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (B : Fin k → Fin (N - k) → R) :
    (1 + upperSplitNilpotent hkn B).det = 1 := by
  have htri : Matrix.BlockTriangular (1 + upperSplitNilpotent hkn B) id := by
    intro p q hpq
    have hlt : q.val < p.val := hpq
    have hne : p ≠ q := ne_of_gt hpq
    unfold upperSplitNilpotent
    simp only [Matrix.add_apply, Matrix.one_apply, hne, ite_false, zero_add, Matrix.of_apply]
    by_cases hp : p.val < k
    · have hnotq : ¬ (k ≤ q.val) := by omega
      simp [hp, hnotq]
    · simp [hp]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun p _ ↦ ?_
  unfold upperSplitNilpotent
  simp only [Matrix.add_apply, Matrix.one_apply, ite_true, Matrix.of_apply]
  by_cases hp : p.val < k
  · have hnot : ¬ (k ≤ p.val) := not_le_of_gt hp
    simp [hp, hnot]
  · simp [hp]

/-- Upper-right block shear `I_N + B ∈ SL_N(R)` supported on rows `< k` and columns `≥ k`
(`\label{def:kc-sfs-shear}`). -/
def upperSplitShearSL {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (B : Fin k → Fin (N - k) → R) : SpecialLinearGroup (Fin N) R :=
  ⟨1 + upperSplitNilpotent hkn B, det_one_add_upperSplit hkn B⟩

private theorem upperSplitShearSL_zero {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N) :
    upperSplitShearSL hkn (0 : Fin k → Fin (N - k) → R) = 1 := by
  ext p q
  unfold upperSplitShearSL upperSplitNilpotent
  simp only [SpecialLinearGroup.coe_one, Matrix.add_apply, Matrix.of_apply, Pi.zero_apply]
  split_ifs
  all_goals simp

private theorem upperSplitShearSL_add {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (B₁ B₂ : Fin k → Fin (N - k) → R) :
    upperSplitShearSL hkn (B₁ + B₂) = upperSplitShearSL hkn B₁ * upperSplitShearSL hkn B₂ := by
  apply Subtype.ext
  exact (one_add_upperSplit_mul hkn B₁ B₂).symm

private theorem upperSplitShearSL_inv_val {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (B : Fin k → Fin (N - k) → R) :
    (((upperSplitShearSL hkn B).toGL⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) =
      1 + upperSplitNilpotent hkn (-B) := by
  have hmul : (upperSplitShearSL hkn B).toGL * (upperSplitShearSL hkn (-B)).toGL = 1 := by
    rw [← map_mul, ← upperSplitShearSL_add, add_neg_cancel, upperSplitShearSL_zero, map_one]
  have hinv : (upperSplitShearSL hkn B).toGL⁻¹ = (upperSplitShearSL hkn (-B)).toGL :=
    inv_eq_of_mul_eq_one_right hmul
  rw [hinv]
  rfl

private def singleEntryBlock {k M : ℕ} {R : Type u} [CommRing R] (a : Fin k) (j : Fin M)
    (c : R) : Fin k → Fin M → R :=
  fun a' j' ↦ if a' = a ∧ j' = j then c else 0

/-- Every `upperSplitShearSL hkn B` belongs to `slElementarySubgroup N R`
(`\label{thm:kc-sfs-transitive}`). -/
theorem upperSplitShearSL_mem_slElementary {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (B : Fin k → Fin (N - k) → R) :
    upperSplitShearSL hkn B ∈ slElementarySubgroup N R := by
  let e : Fin k ⊕ Fin (N - k) ≃ Fin N :=
    { toFun := Sum.elim (Fin.castLE hkn) (fun j ↦ ⟨k + j.val, by omega⟩)
      invFun := fun p ↦
        if hp : p.val < k then Sum.inl ⟨p.val, hp⟩ else Sum.inr ⟨p.val - k, by omega⟩
      left_inv := fun s ↦ by
        rcases s with a | j
        · simp [a.isLt]
        · dsimp only [Sum.elim_inr]
          have hnot : ¬ (k + j.val < k) := by omega
          split_ifs
          exact congrArg Sum.inr (Fin.ext (show k + j.val - k = j.val by omega))
      right_inv := fun p ↦ by
        by_cases hp : p.val < k
        · simp only [hp, dite_true, Sum.elim_inl]
          exact Fin.ext rfl
        · simp only [hp, dite_false, Sum.elim_inr]
          have hp_lt := p.isLt
          exact Fin.ext (show k + (p.val - k) = p.val by omega) }
  rw [mem_slElementarySubgroup_iff_toGL, ← e.map_reindexGL_elementarySubgroup (A := R)]
  refine ⟨Matrix.upperBlockGL (Matrix.of B), Matrix.upperBlockGL_mem_elementarySubgroup _, ?_⟩
  apply Units.ext
  ext p q
  change (e.reindexGL R (Matrix.upperBlockGL (Matrix.of B)) : Matrix (Fin N) (Fin N) R) p q =
    (1 + upperSplitNilpotent hkn B) p q
  simp only [Equiv.coe_reindexGL, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
    upperSplitNilpotent, Matrix.of_apply, Fin.ext_iff]
  by_cases hp : p.val < k
  · by_cases hqlt : q.val < k
    · have hnotq : ¬ (k ≤ q.val) := not_le_of_gt hqlt
      simp [e, hp, hqlt, hnotq, Matrix.one_apply, Fin.ext_iff]
    · have hq : k ≤ q.val := le_of_not_gt hqlt
      have hne : p.val ≠ q.val := by omega
      simp [e, hp, hqlt, hq, hne]
  · by_cases hqlt : q.val < k
    · have hne : p.val ≠ q.val := by omega
      simp [e, hp, hqlt, hne]
    · have hq : k ≤ q.val := le_of_not_gt hqlt
      simp only [e, Equiv.coe_fn_symm_mk, hp, hqlt, dite_false, Matrix.coe_upperBlockGL,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Fin.ext_iff, add_zero]
      by_cases hpq : p.val = q.val
      · simp [hpq]
      · have hne_sub : p.val - k ≠ q.val - k := by omega
        simp [hpq, hne_sub]

private theorem splitFrameAct_upperSplitShear_eq_std {k N : ℕ} {R : Type u} [CommRing R]
    (hkn : k ≤ N) (u : SplitUnimodularFrame k N R)
    (hcols : u.cols = (stdSplitFrame k N R hkn).cols) :
    splitFrameAct
        (upperSplitShearSL hkn fun c j ↦ u.rows c ⟨k + j.val, by omega⟩).toGL u =
      stdSplitFrame k N R hkn := by
  have hrow_head : ∀ (a : Fin k) (m : Fin N) (hm : m.val < k),
      u.rows a m = if a = ⟨m.val, hm⟩ then 1 else 0 := fun a m hm ↦ by
    let b : Fin k := ⟨m.val, hm⟩
    have hbm : Fin.castLE hkn b = m := Fin.ext rfl
    have hbi := u.biorthogonal a b
    rw [hcols] at hbi
    dsimp only [stdSplitFrame] at hbi
    rw [Finset.sum_eq_single m
      (fun x _ hxm ↦ by rw [hbm]; simp [Pi.single_eq_of_ne hxm])
      (fun h ↦ absurd (Finset.mem_univ m) h)] at hbi
    rw [hbm, Pi.single_eq_same, mul_one] at hbi
    exact hbi
  ext a m
  · dsimp only [splitFrameAct]
    rw [hcols]
    dsimp only [stdSplitFrame]
    change ((1 + upperSplitNilpotent hkn _) *ᵥ
        (Pi.single (Fin.castLE hkn a) (1 : R) : Fin N → R)) m =
      (Pi.single (Fin.castLE hkn a) (1 : R) : Fin N → R) m
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    have hzero : (upperSplitNilpotent hkn (fun c j ↦ u.rows c ⟨k + j.val, by omega⟩) *ᵥ
        Pi.single (Fin.castLE hkn a) (1 : R)) m = 0 := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.castLE hkn a)
        (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      unfold upperSplitNilpotent
      simp only [Matrix.of_apply, Fin.val_castLE]
      have hnot : ¬ (k ≤ a.val) := not_le_of_gt a.isLt
      simp [hnot]
    rw [hzero, add_zero]
  · dsimp only [splitFrameAct, stdSplitFrame]
    rw [upperSplitShearSL_inv_val, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    by_cases hm : m.val < k
    · have hzero : ((upperSplitNilpotent hkn
          (-(fun c j ↦ u.rows c ⟨k + j.val, by omega⟩))).transpose *ᵥ u.rows a) m = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        unfold upperSplitNilpotent
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        have hnot : ¬ (k ≤ m.val) := not_le_of_gt hm
        simp [hnot]
      rw [hzero, add_zero, hrow_head a m hm]
      by_cases ham : a = ⟨m.val, hm⟩
      · subst ham
        have heq : Fin.castLE hkn ⟨m.val, hm⟩ = m := Fin.ext rfl
        simp only [ite_true, heq, Pi.single_eq_same]
      · have hne : m ≠ Fin.castLE hkn a := fun h ↦ ham (Fin.ext (congrArg Fin.val h).symm)
        simp only [ham, ite_false, Pi.single_eq_of_ne hne]
    · have hge : k ≤ m.val := le_of_not_gt hm
      have hne_single : m ≠ Fin.castLE hkn a := Fin.ne_of_val_ne (by
        rw [Fin.val_castLE]
        have := a.isLt
        omega)
      rw [Pi.single_eq_of_ne hne_single]
      have htail : ((upperSplitNilpotent hkn
          (-(fun c j ↦ u.rows c ⟨k + j.val, by omega⟩))).transpose *ᵥ u.rows a) m =
          -u.rows a m := by
        rw [Matrix.mulVec, dotProduct]
        have hsplit_sum : (∑ x : Fin N,
            (upperSplitNilpotent hkn
              (-(fun c j ↦ u.rows c ⟨k + j.val, by omega⟩))).transpose m x * u.rows a x) =
            (upperSplitNilpotent hkn
              (-(fun c j ↦ u.rows c ⟨k + j.val, by omega⟩))).transpose m (Fin.castLE hkn a) *
              u.rows a (Fin.castLE hkn a) := by
          refine Finset.sum_eq_single (Fin.castLE hkn a) (fun x _ hxa ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ _) h)
          by_cases hx : x.val < k
          · have hne_ax : a ≠ ⟨x.val, hx⟩ := fun haeq ↦ hxa (Fin.ext (by rw [haeq]; rfl))
            have hrow0 : u.rows a x = 0 := by
              rw [hrow_head a x hx]
              simp only [hne_ax, ite_false]
            rw [hrow0, mul_zero]
          · unfold upperSplitNilpotent
            simp [Matrix.transpose_apply, Matrix.of_apply, hx]
        have hrow1 : u.rows a (Fin.castLE hkn a) = 1 := by
          rw [hrow_head a (Fin.castLE hkn a) a.isLt]
          exact ite_eq_left_iff.mpr fun hne ↦ absurd (Fin.ext rfl) hne
        rw [hsplit_sum, hrow1, mul_one]
        unfold upperSplitNilpotent
        have ha_lt : (Fin.castLE hkn a).val < k := a.isLt
        rw [Matrix.transpose_apply, Matrix.of_apply]
        split_ifs
        change -(u.rows ⟨(Fin.castLE hkn a).val, ha_lt⟩ ⟨k + (m.val - k), by omega⟩) =
          -u.rows a m
        have ha_eq : (⟨(Fin.castLE hkn a).val, ha_lt⟩ : Fin k) = a := Fin.ext rfl
        have hm_lt : m.val < N := m.isLt
        have hm_eq : (⟨k + (m.val - k), by omega⟩ : Fin N) = m :=
          Fin.ext (show k + (m.val - k) = m.val by omega)
        rw [ha_eq, hm_eq]
      rw [htail, add_neg_cancel]

/-- **Transitive Elementary Split-Frame Theorem**: over any commutative ring `R` satisfying
`Ring.HasStableRange 2 R` and any `k, N : ℕ` with `k + 2 ≤ N`, `slElementarySubgroup N R` acts
transitively on `SplitUnimodularFrame k N R` (`\label{thm:kc-sfs-transitive}`). -/
theorem exists_slElementary_splitFrameAct_eq_stdSplitFrame {R : Type u} [CommRing R]
    [Ring.HasStableRange 2 R] {k N : ℕ} (hN : k + 2 ≤ N) (u : SplitUnimodularFrame k N R) :
    ∃ s ∈ slElementarySubgroup N R,
      splitFrameAct s.toGL u = stdSplitFrame k N R (by omega) := by
  have hkn : k ≤ N := by omega
  obtain ⟨e, he, hu_cols⟩ := exists_elementary_act_eq_stdFrame hN (toUnimodularFrame u)
  rw [← (stabilizeGL_unstableToGL (le_refl N) 1).1, MonoidHom.mem_range] at he
  obtain ⟨x, rfl⟩ := he
  let s₁ : SpecialLinearGroup (Fin N) R := unstableToSL N R x
  have hs₁_gl : s₁.toGL = unstableToGL N R x := (range_unstableToSL N R).1 x
  have hs₁ : s₁ ∈ slElementarySubgroup N R := by
    rw [← (range_unstableToSL N R).2]
    exact ⟨x, rfl⟩
  let u₁ : SplitUnimodularFrame k N R := splitFrameAct s₁.toGL u
  have hu₁_cols : u₁.cols = (stdSplitFrame k N R hkn).cols := by
    dsimp only [u₁, splitFrameAct]
    rw [hs₁_gl]
    exact congrArg Subtype.val hu_cols
  let s₂ := upperSplitShearSL hkn fun c j ↦ u₁.rows c ⟨k + j.val, by omega⟩
  have hs₂ : s₂ ∈ slElementarySubgroup N R := upperSplitShearSL_mem_slElementary hkn _
  refine ⟨s₂ * s₁, mul_mem hs₂ hs₁, ?_⟩
  rw [map_mul, splitFrameAct_mul]
  exact splitFrameAct_upperSplitShear_eq_std hkn u₁ hu₁_cols

/-! ### 2. Pure-Block Stabilizer Isomorphism `Stab(stdSplitFrame) ≃* GL_{N-k}(R)` and Sharpness -/

/-- Stabilizer subgroup in `GL (Fin N) R` of `stdSplitFrame k N R hkn` (`k ≤ N`)
(`\label{def:kc-sfs-stabilizer}`). -/
@[expose] def splitFrameStabilizerSubgroup (k N : ℕ) (R : Type u) [CommRing R] (hkn : k ≤ N) :
    Subgroup (GL (Fin N) R) where
  carrier := {g | splitFrameAct g (stdSplitFrame k N R hkn) = stdSplitFrame k N R hkn}
  one_mem' := splitFrameAct_one _
  mul_mem' {a b} ha hb := by
    change splitFrameAct (a * b) (stdSplitFrame k N R hkn) = stdSplitFrame k N R hkn
    rw [splitFrameAct_mul, hb, ha]
  inv_mem' {a} ha := by
    change splitFrameAct a⁻¹ (stdSplitFrame k N R hkn) = stdSplitFrame k N R hkn
    have h := congrArg (splitFrameAct a⁻¹) ha
    rw [← splitFrameAct_mul, inv_mul_cancel, splitFrameAct_one] at h
    exact h.symm

private def tailBlockInclMat {k N : ℕ} {R : Type u} [CommRing R] (M : Matrix (Fin (N - k))
    (Fin (N - k)) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun p q ↦
    if p.val < k then
      if p = q then 1 else 0
    else if hq : k ≤ q.val then
      M ⟨p.val - k, by omega⟩ ⟨q.val - k, by omega⟩
    else 0

private theorem tailBlockInclMat_one (k N : ℕ) (R : Type u) [CommRing R] :
    tailBlockInclMat (k := k) (N := N) (1 : Matrix (Fin (N - k)) (Fin (N - k)) R) = 1 := by
  ext p q
  unfold tailBlockInclMat
  simp only [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  by_cases hp : p.val < k
  · simp [hp]
  · by_cases hq : k ≤ q.val
    · simp only [hp, hq, ite_false, dite_true]
      by_cases hpq : p.val = q.val
      · simp [hpq]
      · have hne : p.val - k ≠ q.val - k := by omega
        simp [hpq, hne]
    · have hne : p.val ≠ q.val := by omega
      simp [hp, hq, hne]

private theorem tailBlockInclMat_mul {k N : ℕ} {R : Type u} [CommRing R]
    (M₁ M₂ : Matrix (Fin (N - k)) (Fin (N - k)) R) :
    tailBlockInclMat M₁ * tailBlockInclMat M₂ = tailBlockInclMat (M₁ * M₂) := by
  ext p q
  rw [Matrix.mul_apply]
  unfold tailBlockInclMat
  simp only [Matrix.of_apply]
  by_cases hp : p.val < k
  · rw [Finset.sum_eq_single p
      (fun m _ hmp ↦ by simp [hp, hmp.symm])
      (fun h ↦ absurd (Finset.mem_univ p) h)]
    simp [hp]
  · simp only [hp, ite_false]
    by_cases hq : k ≤ q.val
    · simp only [hq, dite_true, Matrix.mul_apply]
      let emb : Fin (N - k) ↪ Fin N :=
        ⟨fun r ↦ ⟨k + r.val, by omega⟩,
          show Function.Injective (fun r : Fin (N - k) ↦ (⟨k + r.val, by omega⟩ : Fin N)) from
            fun r₁ r₂ hr ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hr))⟩
      let f : Fin N → R := fun m ↦
        (if hmk : k ≤ m.val then
          M₁ ⟨p.val - k, by omega⟩ ⟨m.val - k, by omega⟩ else 0) *
          (if m.val < k then if m = q then 1 else 0
            else M₂ ⟨m.val - k, by omega⟩ ⟨q.val - k, by omega⟩)
      change (∑ m : Fin N, f m) =
        ∑ r : Fin (N - k), M₁ ⟨p.val - k, by omega⟩ r * M₂ r ⟨q.val - k, by omega⟩
      rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [f, emb, Function.Embedding.coeFn_mk]
        have hr_ge : k ≤ k + r.val := Nat.le_add_right k r.val
        have hr_nlt : ¬ (k + r.val < k) := by omega
        simp only [hr_ge, hr_nlt, dite_true, ite_false]
        have hr_eq : (⟨k + r.val - k, by omega⟩ : Fin (N - k)) = r :=
          Fin.ext (show k + r.val - k = r.val by omega)
        rw [hr_eq]
      · intro m _ hm_not
        dsimp only [f]
        by_cases hmk : k ≤ m.val
        · exfalso
          exact hm_not (Finset.mem_map.mpr ⟨⟨m.val - k, by omega⟩, Finset.mem_univ _,
            Fin.ext (show k + (m.val - k) = m.val by omega)⟩)
        · simp only [hmk, dite_false, zero_mul]
    · simp only [hq, dite_false]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmk : k ≤ m.val
      · have hmlt : ¬ (m.val < k) := not_lt_of_ge hmk
        simp [hmk, hmlt]
      · simp [hmk]

private def tailBlockToStab (k N : ℕ) (R : Type u) [CommRing R] (hkn : k ≤ N) :
    GL (Fin (N - k)) R →* splitFrameStabilizerSubgroup k N R hkn where
  toFun h :=
    ⟨⟨tailBlockInclMat h.val, tailBlockInclMat (h⁻¹).val,
      (tailBlockInclMat_mul h.val (h⁻¹).val).trans
        ((congrArg tailBlockInclMat (Units.mul_inv h)).trans (tailBlockInclMat_one k N R)),
      (tailBlockInclMat_mul (h⁻¹).val h.val).trans
        ((congrArg tailBlockInclMat (Units.inv_mul h)).trans (tailBlockInclMat_one k N R))⟩,
      by
        change splitFrameAct _ (stdSplitFrame k N R hkn) = stdSplitFrame k N R hkn
        ext a m
        · dsimp only [splitFrameAct, stdSplitFrame]
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.castLE hkn a)
            (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
          unfold tailBlockInclMat
          simp only [Matrix.of_apply, Pi.single_eq_same, mul_one]
          by_cases hm : m.val < k
          · simp [hm, Pi.single_apply]
          · have hne : m ≠ Fin.castLE hkn a := Fin.ne_of_val_ne (by
              rw [Fin.val_castLE]
              have := a.isLt
              omega)
            simp [hm, Pi.single_eq_of_ne hne]
        · dsimp only [splitFrameAct, stdSplitFrame]
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.castLE hkn a)
            (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
            (fun hm ↦ absurd (Finset.mem_univ _) hm),
            Matrix.transpose_apply, Pi.single_eq_same, mul_one]
          change (tailBlockInclMat (h⁻¹).val) (Fin.castLE hkn a) m =
            (Pi.single (Fin.castLE hkn a) (1 : R) : Fin N → R) m
          unfold tailBlockInclMat
          simp [Matrix.of_apply, a.isLt, Pi.single_apply, eq_comm]⟩
  map_one' := Subtype.ext (Units.ext (tailBlockInclMat_one k N R))
  map_mul' h₁ h₂ := Subtype.ext (Units.ext (tailBlockInclMat_mul h₁.val h₂.val).symm)

private theorem stab_entry_head_col {k N : ℕ} {R : Type u} [CommRing R] {hkn : k ≤ N}
    {g : GL (Fin N) R} (hg : g ∈ splitFrameStabilizerSubgroup k N R hkn) (p : Fin N) (a : Fin k) :
    (g : Matrix (Fin N) (Fin N) R) p (Fin.castLE hkn a) =
      if p = Fin.castLE hkn a then 1 else 0 := by
  have hcol := congrArg (fun u : SplitUnimodularFrame k N R ↦ u.cols a p) hg
  dsimp only [splitFrameAct, stdSplitFrame] at hcol
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.castLE hkn a)
    (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
    (fun h ↦ absurd (Finset.mem_univ _) h)] at hcol
  simpa [Pi.single_apply, eq_comm] using hcol

private theorem stab_entry_head_row {k N : ℕ} {R : Type u} [CommRing R] {hkn : k ≤ N}
    {g : GL (Fin N) R} (hg : g ∈ splitFrameStabilizerSubgroup k N R hkn) (a : Fin k) (q : Fin N) :
    (g : Matrix (Fin N) (Fin N) R) (Fin.castLE hkn a) q =
      if Fin.castLE hkn a = q then 1 else 0 := by
  have hginv : g⁻¹ ∈ splitFrameStabilizerSubgroup k N R hkn := inv_mem hg
  have hrow := congrArg (fun u : SplitUnimodularFrame k N R ↦ u.rows a q) hginv
  dsimp only [splitFrameAct, stdSplitFrame] at hrow
  rw [inv_inv, Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.castLE hkn a)
    (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
    (fun h ↦ absurd (Finset.mem_univ _) h)] at hrow
  simpa [Matrix.transpose_apply, Pi.single_apply, eq_comm] using hrow

private theorem stab_subblock_mul {k N : ℕ} {R : Type u} [CommRing R] {hkn : k ≤ N}
    {g₁ g₂ : GL (Fin N) R} (hg₁ : g₁ ∈ splitFrameStabilizerSubgroup k N R hkn) :
    (Matrix.of fun i j : Fin (N - k) ↦
        (g₁ : Matrix (Fin N) (Fin N) R) ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) *
      (Matrix.of fun i j : Fin (N - k) ↦
        (g₂ : Matrix (Fin N) (Fin N) R) ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) =
      Matrix.of fun i j : Fin (N - k) ↦
        ((g₁ * g₂ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R)
          ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Units.val_mul]
  let emb : Fin (N - k) ↪ Fin N :=
    ⟨fun r ↦ ⟨k + r.val, by omega⟩,
      fun r₁ r₂ hr ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hr))⟩
  let f : Fin N → R := fun m ↦
    (g₁ : Matrix (Fin N) (Fin N) R) ⟨k + i.val, by omega⟩ m *
      (g₂ : Matrix (Fin N) (Fin N) R) m ⟨k + j.val, by omega⟩
  change (∑ r : Fin (N - k), f (emb r)) = ∑ m : Fin N, f m
  rw [← Finset.sum_map Finset.univ emb f]
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm_not ↦ ?_
  dsimp only [f]
  by_cases hmk : m.val < k
  · have hm_eq : m = Fin.castLE hkn ⟨m.val, hmk⟩ := Fin.ext rfl
    have hne : (⟨k + i.val, by omega⟩ : Fin N) ≠ Fin.castLE hkn ⟨m.val, hmk⟩ :=
      Fin.ne_of_val_ne (by dsimp only [Fin.val_castLE]; omega)
    rw [hm_eq, stab_entry_head_col hg₁ _ _]
    simp only [hne, ite_false, zero_mul]
  · exfalso
    exact hm_not (Finset.mem_map.mpr ⟨⟨m.val - k, by omega⟩, Finset.mem_univ _,
      Fin.ext (show k + (m.val - k) = m.val by omega)⟩)

/-- **Pure-Block Split-Frame Stabilizer Isomorphism**: for every commutative ring `R` and `k ≤ N`,
the stabilizer subgroup `splitFrameStabilizerSubgroup k N R hkn` in `GL_N(R)` is canonically
isomorphic to `GL_{N-k}(R)` (`\label{thm:kc-sfs-stabilizer}`). -/
def splitFrameStabilizerMulEquiv (k N : ℕ) (R : Type u) [CommRing R] (hkn : k ≤ N) :
    splitFrameStabilizerSubgroup k N R hkn ≃* GL (Fin (N - k)) R :=
  MonoidHom.toMulEquiv
    { toFun := fun g ↦
        ⟨Matrix.of fun i j ↦
            (g.1 : Matrix (Fin N) (Fin N) R) ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩,
         Matrix.of fun i j ↦
            ((g.1⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R)
              ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩,
         by
           rw [stab_subblock_mul g.2, mul_inv_cancel]
           ext i j
           simp [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff],
         by
           rw [stab_subblock_mul (inv_mem g.2), inv_mul_cancel]
           ext i j
           simp [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]⟩
      map_one' := Units.ext (Matrix.ext fun i j ↦ by
        simp [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff])
      map_mul' := fun g₁ g₂ ↦ Units.ext (stab_subblock_mul g₁.2).symm }
    (tailBlockToStab k N R hkn)
    (MonoidHom.ext fun g ↦ Subtype.ext (Units.ext (Matrix.ext fun p q ↦ by
      change (tailBlockInclMat _) p q = (g.1 : Matrix (Fin N) (Fin N) R) p q
      unfold tailBlockInclMat
      simp only [Matrix.of_apply]
      by_cases hp : p.val < k
      · have hp_eq : p = Fin.castLE hkn ⟨p.val, hp⟩ := Fin.ext rfl
        have hr := stab_entry_head_row g.2 ⟨p.val, hp⟩ q
        rw [← hp_eq] at hr
        simp [hp, hr]
      · simp only [hp, ite_false]
        by_cases hq : k ≤ q.val
        · simp only [hq, dite_true]
          change (g.1 : Matrix (Fin N) (Fin N) R) ⟨k + (p.val - k), by omega⟩
              ⟨k + (q.val - k), by omega⟩ =
            (g.1 : Matrix (Fin N) (Fin N) R) p q
          have hp_lt := p.isLt
          have hq_lt := q.isLt
          have hp' : (⟨k + (p.val - k), by omega⟩ : Fin N) = p :=
            Fin.ext (show k + (p.val - k) = p.val by omega)
          have hq' : (⟨k + (q.val - k), by omega⟩ : Fin N) = q :=
            Fin.ext (show k + (q.val - k) = q.val by omega)
          rw [hp', hq']
        · have hqlt : q.val < k := lt_of_not_ge hq
          have hq_eq : q = Fin.castLE hkn ⟨q.val, hqlt⟩ := Fin.ext rfl
          have hne : p ≠ Fin.castLE hkn ⟨q.val, hqlt⟩ :=
            Fin.ne_of_val_ne (by dsimp only [Fin.val_castLE]; omega)
          simp only [hq, dite_false]
          rw [hq_eq, stab_entry_head_col g.2 p ⟨q.val, hqlt⟩]
          simp only [hne, ite_false])))
    (MonoidHom.ext fun h ↦ Units.ext (Matrix.ext fun i j ↦ by
      change (tailBlockInclMat h.val) ⟨k + i.val, _⟩ ⟨k + j.val, _⟩ = h.val i j
      unfold tailBlockInclMat
      have hp : ¬ (k + i.val < k) := by omega
      have hq : k ≤ k + j.val := Nat.le_add_right k j.val
      simp only [Matrix.of_apply, hp, hq, ite_false, dite_true]
      have hi : (⟨k + i.val - k, by omega⟩ : Fin (N - k)) = i :=
        Fin.ext (show k + i.val - k = i.val by omega)
      have hj : (⟨k + j.val - k, by omega⟩ : Fin (N - k)) = j :=
        Fin.ext (show k + j.val - k = j.val by omega)
      rw [hi, hj]))

/-- **Unipotent-Radical Elimination Sharpness**: for `1 ≤ k`, `k + 1 ≤ N`, and `[Nontrivial R]`,
there exists an elementary matrix `s ∈ slElementarySubgroup N R` whose `GL_N(R)`-action fixes the
ordinary column frame `stdFrame k N R` (`frameLastStab`), yet `s.toGL ∉
splitFrameStabilizerSubgroup k N R` (`\label{thm:kc-sfs-stabilizer}`). -/
theorem upperSplitShear_fixes_cols_not_splitFrame (R : Type u) [CommRing R] [Nontrivial R]
    {k N : ℕ} (hk : 1 ≤ k) (hN : k + 1 ≤ N) :
    ∃ s ∈ slElementarySubgroup N R,
      frameAct s.toGL (stdFrame k N R (by omega)) = stdFrame k N R (by omega) ∧
        s.toGL ∉ splitFrameStabilizerSubgroup k N R (by omega) := by
  have hkn : k ≤ N := by omega
  let a₀ : Fin k := ⟨0, hk⟩
  let j₀ : Fin (N - k) := ⟨0, by omega⟩
  let s := upperSplitShearSL hkn (singleEntryBlock a₀ j₀ (1 : R))
  refine ⟨s, upperSplitShearSL_mem_slElementary hkn _, ?_, ?_⟩
  · refine Subtype.ext (funext fun a ↦ funext fun p ↦ ?_)
    change (Matrix.mulVec s.toGL.val (Pi.single (Fin.castLE hkn a) (1 : R))) p =
      (Pi.single (Fin.castLE hkn a) (1 : R) : Fin N → R) p
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.castLE hkn a)
      (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
      (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
    change (1 + upperSplitNilpotent hkn (singleEntryBlock a₀ j₀ (1 : R))) p (Fin.castLE hkn a) =
      (Pi.single (Fin.castLE hkn a) (1 : R) : Fin N → R) p
    unfold upperSplitNilpotent
    simp [Matrix.of_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  · intro hmem
    have hent := stab_entry_head_row hmem a₀ ⟨k, hN⟩
    have hne : Fin.castLE hkn a₀ ≠ ⟨k, hN⟩ := Fin.ne_of_val_ne (by
      change 0 ≠ k
      omega)
    simp only [hne, ite_false] at hent
    change (1 + upperSplitNilpotent hkn (singleEntryBlock a₀ j₀ (1 : R)))
        (Fin.castLE hkn a₀) ⟨k, hN⟩ = 0 at hent
    unfold upperSplitNilpotent singleEntryBlock at hent
    have ha_lt : (Fin.castLE hkn a₀).val < k := hk
    have hk_le : k ≤ (⟨k, hN⟩ : Fin N).val := le_rfl
    simp only [Matrix.add_apply, Matrix.one_apply, hne, ite_false, zero_add, Matrix.of_apply,
      ha_lt, hk_le, dite_true] at hent
    have ha_eq : (⟨(Fin.castLE hkn a₀).val, ha_lt⟩ : Fin k) = a₀ := Fin.ext rfl
    have hj_eq : (⟨k - k, by omega⟩ : Fin (N - k)) = j₀ := Fin.ext (Nat.sub_self k)
    rw [ha_eq, hj_eq] at hent
    simp only [and_self, ite_true] at hent
    exact one_ne_zero hent

/-! ### 3. Naturality of `constGroupHomologyAddEquiv` and Factorization of `arithToDeltaBarHom` -/

private def barComplexChainMap {G₁ G₂ : SimplicialGroup.{0}} (h₁ : HasFaceLaw G₁)
    (h₂ : HasFaceLaw G₂) (f : SimplicialGroupHom G₁ G₂) :
    simplicialBarChainComplex G₁ h₁ ⟶ simplicialBarChainComplex G₂ h₂ where
  f q := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (mapBarSimplex f q))
  comm' i j (hij : j + 1 = i) := by
    subst hij
    rw [simplicialBarChainComplex_d, simplicialBarChainComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun z ↦ (mapDomain_barDiff f j z).symm)

private theorem π_comp_sc_moduleCatHomologyIso {K : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (i j k : ℕ) (hi : (ComplexShape.down ℕ).prev j = i)
    (hk : (ComplexShape.down ℕ).next j = k) {Y : ModuleCat.{0} ℤ}
    (φ : (K.sc' i j k).moduleCatLeftHomologyData.H ≅ Y)
    (c : K.cycles j) :
    ((((K.homologyIsoSc' i j k hi hk).trans (K.sc' i j k).moduleCatHomologyIso).trans φ).hom)
        (K.homologyπ j c) =
      φ.hom ((K.sc' i j k).moduleCatLeftHomologyData.π
        ((K.sc' i j k).moduleCatCyclesIso.hom ((K.cyclesIsoSc' i j k hi hk).hom c))) := by
  have h : K.homologyπ j ≫
      (((K.homologyIsoSc' i j k hi hk).trans (K.sc' i j k).moduleCatHomologyIso).trans φ).hom =
      (K.cyclesIsoSc' i j k hi hk).hom ≫ (K.sc' i j k).moduleCatCyclesIso.hom ≫
        (K.sc' i j k).moduleCatLeftHomologyData.π ≫ φ.hom := by
    simp only [Iso.trans_hom, Category.assoc, HomologicalComplex.π_homologyIsoSc'_hom_assoc,
      ShortComplex.π_moduleCatCyclesIso_hom_assoc]
  exact (ModuleCat.comp_apply _ _ c).symm.trans
    ((congr($h c)).trans (by simp only [ModuleCat.comp_apply]))

private theorem barZeroHomologyEquiv_mk {P M N : Type}
    [AddCommGroup P] [AddCommGroup M] [AddCommGroup N]
    (f₁ : P →ₗ[ℤ] M) (g₁ : M →ₗ[ℤ] N) (h₁ : ∀ x, g₁ (f₁ x) = 0)
    (f₂ : P →ₗ[ℤ] M) (hf : f₁ = f₂) (hg : g₁ = 0) (w : LinearMap.ker g₁) :
    barZeroHomologyEquiv f₁ g₁ h₁ f₂ hf hg (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk w.1 := by
  subst hf
  subst hg
  rfl

private theorem barComplexHomologyIso_π_zero (G : SimplicialGroup.{0}) (hG : HasFaceLaw G)
    (c : (simplicialBarChainComplex G hG).cycles 0) :
    (barComplexHomologyIso G hG 0).hom ((simplicialBarChainComplex G hG).homologyπ 0 c) =
      Submodule.Quotient.mk ((simplicialBarChainComplex G hG).iCycles 0 c) := by
  let K := simplicialBarChainComplex G hG
  let w := (K.sc' 1 0 0).moduleCatCyclesIso.hom
    ((K.cyclesIsoSc' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero).hom c)
  have hw : w.1 = K.iCycles 0 c := by
    change ((K.sc' 1 0 0).moduleCatLeftHomologyData.i w) = K.iCycles 0 c
    dsimp only [w]
    rw [← ModuleCat.comp_apply, ShortComplex.moduleCatCyclesIso_hom_i,
      ← ModuleCat.comp_apply, HomologicalComplex.cyclesIsoSc'_hom_iCycles]
  refine (π_comp_sc_moduleCatHomologyIso 1 0 0 (ChainComplex.prev ℕ 0)
    ChainComplex.next_nat_zero
    (barZeroHomologyEquiv (K.sc' 1 0 0).f.hom (K.sc' 1 0 0).g.hom
      (K.sc' 1 0 0).moduleCat_zero_apply (barDiff G 0)
      (congrArg ModuleCat.Hom.hom (simplicialBarChainComplex_d G hG 0))
      (congrArg ModuleCat.Hom.hom
        (K.shape 0 0 (by simp [ComplexShape.down_Rel])))).toModuleIso c).trans ?_
  exact (barZeroHomologyEquiv_mk _ _ _ _ _ _ w).trans (congrArg Submodule.Quotient.mk hw)

private theorem barSuccHomologyEquiv_mk {P M N : Type}
    [AddCommGroup P] [AddCommGroup M] [AddCommGroup N]
    (f₁ : P →ₗ[ℤ] M) (g₁ : M →ₗ[ℤ] N) (h₁ : ∀ x, g₁ (f₁ x) = 0)
    (f₂ : P →ₗ[ℤ] M) (g₂ : M →ₗ[ℤ] N) (hf : f₁ = f₂) (hg : g₁ = g₂)
    (w : LinearMap.ker g₁) :
    barSuccHomologyEquiv f₁ g₁ h₁ f₂ g₂ hf hg (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨w.1, hg ▸ w.2⟩ := by
  subst hf
  subst hg
  rfl

private theorem barComplexHomologyIso_π_succ (G : SimplicialGroup.{0}) (hG : HasFaceLaw G)
    (p : ℕ) (c : (simplicialBarChainComplex G hG).cycles (p + 1)) :
    (barComplexHomologyIso G hG (p + 1)).hom
        ((simplicialBarChainComplex G hG).homologyπ (p + 1) c) =
      Submodule.Quotient.mk
        ⟨(simplicialBarChainComplex G hG).iCycles (p + 1) c, by
          have hd : (simplicialBarChainComplex G hG).d (p + 1) p
              ((simplicialBarChainComplex G hG).iCycles (p + 1) c) = 0 := by
            rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
            rfl
          rw [simplicialBarChainComplex_d] at hd
          exact hd⟩ := by
  let K := simplicialBarChainComplex G hG
  let w := (K.sc' (p + 2) (p + 1) p).moduleCatCyclesIso.hom
    ((K.cyclesIsoSc' (p + 2) (p + 1) p (ChainComplex.prev ℕ (p + 1))
      (ChainComplex.next_nat_succ p)).hom c)
  have hw : w.1 = K.iCycles (p + 1) c := by
    change ((K.sc' (p + 2) (p + 1) p).moduleCatLeftHomologyData.i w) = K.iCycles (p + 1) c
    dsimp only [w]
    rw [← ModuleCat.comp_apply, ShortComplex.moduleCatCyclesIso_hom_i,
      ← ModuleCat.comp_apply, HomologicalComplex.cyclesIsoSc'_hom_iCycles]
  refine (π_comp_sc_moduleCatHomologyIso (p + 2) (p + 1) p (ChainComplex.prev ℕ (p + 1))
    (ChainComplex.next_nat_succ p)
    (barSuccHomologyEquiv (K.sc' (p + 2) (p + 1) p).f.hom
      (K.sc' (p + 2) (p + 1) p).g.hom (K.sc' (p + 2) (p + 1) p).moduleCat_zero_apply
      (barDiff G (p + 1)) (barDiff G p)
      (congrArg ModuleCat.Hom.hom (simplicialBarChainComplex_d G hG (p + 1)))
      (congrArg ModuleCat.Hom.hom (simplicialBarChainComplex_d G hG p))).toModuleIso c).trans ?_
  refine (barSuccHomologyEquiv_mk _ _ _ _ _ _ _ w).trans ?_
  exact congrArg
    (Submodule.Quotient.mk
      (p := (LinearMap.range (barDiff G (p + 1))).comap (LinearMap.ker (barDiff G p)).subtype))
    (Subtype.ext hw)

private theorem barComplexHomologyIso_naturality {G₁ G₂ : SimplicialGroup.{0}}
    (h₁ : HasFaceLaw G₁) (h₂ : HasFaceLaw G₂) (f : SimplicialGroupHom G₁ G₂) (q : ℕ) :
    HomologicalComplex.homologyMap (barComplexChainMap h₁ h₂ f) q ≫
        (barComplexHomologyIso G₂ h₂ q).hom =
      (barComplexHomologyIso G₁ h₁ q).hom ≫
        ModuleCat.ofHom (mapBarHomology f q).toIntLinearMap := by
  let K₁ := simplicialBarChainComplex G₁ h₁
  let K₂ := simplicialBarChainComplex G₂ h₂
  rw [← cancel_epi (K₁.homologyπ q), HomologicalComplex.homologyπ_naturality_assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  change (barComplexHomologyIso G₂ h₂ q).hom
      (K₂.homologyπ q (HomologicalComplex.cyclesMap (barComplexChainMap h₁ h₂ f) q c)) =
    mapBarHomology f q ((barComplexHomologyIso G₁ h₁ q).hom (K₁.homologyπ q c))
  have hic : K₂.iCycles q (HomologicalComplex.cyclesMap (barComplexChainMap h₁ h₂ f) q c) =
      Finsupp.lmapDomain ℤ ℤ (mapBarSimplex f q) (K₁.iCycles q c) := by
    change (HomologicalComplex.cyclesMap (barComplexChainMap h₁ h₂ f) q ≫ K₂.iCycles q) c = _
    rw [HomologicalComplex.cyclesMap_i]
    rfl
  cases q with
  | zero =>
    rw [barComplexHomologyIso_π_zero G₂ h₂, barComplexHomologyIso_π_zero G₁ h₁]
    rw [hic]
    rfl
  | succ p =>
    rw [barComplexHomologyIso_π_succ G₂ h₂ p, barComplexHomologyIso_π_succ G₁ h₁ p]
    exact congrArg Submodule.Quotient.mk (Subtype.ext hic)

/-- Naturality of `constGroupHomologyAddEquiv` along any group homomorphism `φ : H₁ →* H₂`
(`\label{thm:kc-sfs-factor}`). -/
theorem constGroupHomologyAddEquiv_naturality {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (φ : H₁ →* H₂) (q : ℕ) (x : groupHomology (Rep.trivial ℤ H₁ ℤ) q) :
    constGroupHomologyAddEquiv H₂ q
        ((groupHomology.map φ
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
            Rep.trivial ℤ H₁ ℤ ⟶ Rep.res φ (Rep.trivial ℤ H₂ ℤ)) q).hom x) =
      mapBarHomology (mapConstSimplicial φ) q (constGroupHomologyAddEquiv H₁ q x) := by
  let fRes : Rep.trivial ℤ H₁ ℤ ⟶ Rep.res φ (Rep.trivial ℤ H₂ ℤ) :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have hchain : groupHomology.chainsMap φ fRes ≫
      (constInhomIsoBarComplex H₂).hom =
      (constInhomIsoBarComplex H₁).hom ≫
        barComplexChainMap (hasFaceLaw_constSimplicialGroup H₁)
          (hasFaceLaw_constSimplicialGroup H₂) (mapConstSimplicial φ) := by
    refine HomologicalComplex.hom_ext _ _ fun m ↦ ModuleCat.hom_ext (Finsupp.lhom_ext' fun g ↦
      LinearMap.ext_ring ?_)
    change (Finsupp.domLCongr (R := ℤ) (M := ℤ) (revSimplex H₂ m))
        ((groupHomology.chainsMap φ fRes).f m (Finsupp.single g (1 : ℤ))) =
      Finsupp.lmapDomain ℤ ℤ (mapBarSimplex (mapConstSimplicial φ) m)
        ((Finsupp.domLCongr (R := ℤ) (M := ℤ) (revSimplex H₁ m)) (Finsupp.single g (1 : ℤ)))
    rw [groupHomology.chainsMap_f_single, Finsupp.domLCongr_single, Finsupp.domLCongr_single,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  have hhom : (groupHomology.map φ fRes q ≫
      (HomologicalComplex.homologyMapIso (constInhomIsoBarComplex H₂) q).hom) ≫
      (barComplexHomologyIso (constSimplicialGroup H₂)
        (hasFaceLaw_constSimplicialGroup H₂) q).hom =
      (HomologicalComplex.homologyMapIso (constInhomIsoBarComplex H₁) q).hom ≫
        (barComplexHomologyIso (constSimplicialGroup H₁)
          (hasFaceLaw_constSimplicialGroup H₁) q).hom ≫
          ModuleCat.ofHom (mapBarHomology (mapConstSimplicial φ) q).toIntLinearMap := by
    change (HomologicalComplex.homologyMap _ q ≫ HomologicalComplex.homologyMap _ q) ≫ _ =
      HomologicalComplex.homologyMap _ q ≫ _
    rw [← HomologicalComplex.homologyMap_comp, hchain, HomologicalComplex.homologyMap_comp,
      Category.assoc, barComplexHomologyIso_naturality]
  exact congr($hhom x)

/-- Domain simplicial group of a `SimplicialGroupHom` (`\label{def:kc-sfs-factor}`). -/
@[expose] def homSource {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (_ : SimplicialGroupHom G H) : SimplicialGroup.{u} :=
  G

/-- Exact factorization of `arithToDeltaBarHom F₀ N q` through the stable colimit map on group
homology, `constGroupHomologyAddEquiv`, and `mapBarHomology (constToDeltaStable (𝓞 F₀)) q`
(`\label{thm:kc-sfs-factor}`). -/
theorem arithToDeltaBarHom_factor (F₀ : Type) [Field F₀] (N q : ℕ)
    (x : ArithHomology F₀ N q) :
    arithToDeltaBarHom F₀ N q x =
      mapBarHomology (constToDeltaStable (𝓞 F₀)) q
        (constGroupHomologyAddEquiv _ q
          ((groupHomology.map (TauCeti.StableGeneralLinearGroup.of (𝓞 F₀) N)
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
              Rep.trivial ℤ (GL (Fin N) (𝓞 F₀)) ℤ ⟶
                Rep.res (TauCeti.StableGeneralLinearGroup.of (𝓞 F₀) N)
                  (Rep.trivial ℤ (TauCeti.StableGeneralLinearGroup (𝓞 F₀)) ℤ)) q).hom x)) := by
  let x' : (groupHomology (Rep.trivial ℤ (GL (Fin N) (𝓞 F₀)) ℤ) q : Type) := x
  change mapBarHomology (compSimplicialHom (constToDeltaStable (𝓞 F₀))
        (mapConstSimplicial (TauCeti.StableGeneralLinearGroup.of (𝓞 F₀) N))) q
      (constGroupHomologyAddEquiv (GL (Fin N) (𝓞 F₀)) q x') = _
  rw [mapBarHomology_comp, AddMonoidHom.comp_apply, ← constGroupHomologyAddEquiv_naturality]

/-- Finite-rank-to-stable classifying-bar homology equivalence at `souleRank i = 4 * i + 2` under
colimit homology stability (`\label{def:kc-sfs-factor}`). -/
@[expose] def souleRankStableBarEquiv (F₀ : Type) [Field F₀] (i q : ℕ)
    (hStab : IsIso (glHomologyToStable ℤ (souleRank i) (𝓞 F₀) ℤ q)) :
    ArithHomology F₀ (souleRank i) q ≃+
      SimplicialBarHomology (homSource (constToDeltaStable (𝓞 F₀))) q :=
  (asIso (glHomologyToStable ℤ (souleRank i) (𝓞 F₀) ℤ q)).toLinearEquiv.toAddEquiv.trans
    (constGroupHomologyAddEquiv _ q)

/-- Unconditional degree-zero finite-to-stable classifying-bar homology isomorphism across all
number fields `F₀` and weights `i : ℕ` (`\label{thm:kc-sfs-factor}`). -/
@[expose] def souleRankStableBarZeroEquiv (F₀ : Type) [Field F₀] (i : ℕ) :
    ArithHomology F₀ (souleRank i) 0 ≃+
      SimplicialBarHomology (homSource (constToDeltaStable (𝓞 F₀))) 0 :=
  souleRankStableBarEquiv F₀ i 0 (isIso_glHomologyToStable_zero ℤ (souleRank i) (𝓞 F₀) ℤ)

/-- Unconditional degree-one finite-to-stable classifying-bar homology isomorphism for any Dedekind
domain `R` satisfying `[Ring.IsGE2Ring R]` and rank `3 ≤ N` (`\label{thm:kc-sfs-factor}`). -/
@[expose] def stableBarOneEquivOfIsGE2 (R : Type) [CommRing R] [IsDedekindDomain R]
    [Ring.IsGE2Ring R] {N : ℕ} (hN : 3 ≤ N) :
    (groupHomology (trivialGLRep ℤ N R ℤ) 1 : Type) ≃+
      SimplicialBarHomology (homSource (constToDeltaStable R)) 1 := by
  have _ : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  have hIso : IsIso (glHomologyToStable ℤ N R ℤ 1) :=
    isIso_glHomologyToStable_one_of_three_le ℤ hN ℤ
  exact (asIso (glHomologyToStable ℤ N R ℤ 1)).toLinearEquiv.toAddEquiv.trans
    (constGroupHomologyAddEquiv _ 1)

/-- Concrete ground producer over `ℤ` and `ℚ` exercising `SplitUnimodularFrame`,
`splitFrameStabilizerMulEquiv`, `upperSplitShear_fixes_cols_not_splitFrame`,
`souleRankStableBarZeroEquiv`, and `stableBarOneEquivOfIsGE2` (`\label{prop:kc-sfs-ground}`). -/
theorem splitFrame_ground_int_and_rat :
    (∃ s ∈ slElementarySubgroup 4 ℤ,
      frameAct s.toGL (stdFrame 1 4 ℤ (by omega)) = stdFrame 1 4 ℤ (by omega) ∧
        s.toGL ∉ splitFrameStabilizerSubgroup 1 4 ℤ (by omega)) ∧
      splitFrameStabilizerMulEquiv 2 5 ℤ (by omega) 1 = 1 ∧
      souleRankStableBarZeroEquiv ℚ 3 0 = 0 ∧
      stableBarOneEquivOfIsGE2 ℤ (N := 3) le_rfl 0 = 0 := by
  have _ : Ring.HasStableRange 2 ℤ := hasStableRange_two_of_isDedekindDomain ℤ
  exact ⟨upperSplitShear_fixes_cols_not_splitFrame ℤ le_rfl (by omega),
    map_one _, map_zero _, map_zero _⟩

end PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability
