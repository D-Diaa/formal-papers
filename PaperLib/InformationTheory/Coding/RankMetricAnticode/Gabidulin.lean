/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.RankMetricAnticode.Delsarte
public import Mathlib.Algebra.Field.ZMod

import PaperLib.FieldTheory.Finite.LinearizedPolynomial
import PaperLib.FieldTheory.Finite.MooreMatrix
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Trace.Basic

/-!
# Gabidulin MRD Codes, Dually-QMRD Codes, and Concrete Binary Witnesses

This module defines Maximum Rank Distance (`PaperLib.RankMetric.IsMatrixMRD`) and
dually-Quasi-Maximum Rank Distance (`PaperLib.RankMetric.IsDuallyQMRD`) linear matrix codes over
arbitrary fields, constructs Gabidulin MRD codes and dually-QMRD codes of every admissible
dimension over finite fields, and provides concrete `[Nontrivial]` binary witnesses on
`Fin 2 × Fin 2` and `Fin 2 × Fin 3` over `ZMod 2`, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RankMetric.IsMatrixMRD`: nonzero linear matrix codes $C \le M_{m \times n}(F)$
  attaining equality in the Singleton bound
  $\dim_F C = \max(m, n)(\min(m, n) - d_{\mathrm{rk}}(C) + 1)$.
* `PaperLib.RankMetric.IsDuallyQMRD`: proper nonzero linear matrix codes $\bot < C < \top$
  attaining both $d_{\mathrm{rk}}(C) = \min(m, n) - \lfloor (\dim_F C - 1) / \max(m, n) \rfloor$
  and $d_{\mathrm{rk}}(C^\perp) = \lfloor (\dim_F C + \max(m, n)) / \max(m, n) \rfloor$.

## Main results

* `PaperLib.RankMetric.IsMatrixMRD.matrixMinRankDist_eq`: minimum rank distance formula for MRD
  codes when $m \le n$.
* `PaperLib.RankMetric.exists_isMatrixMRD`: existence of Gabidulin MRD codes of dimension $n t$ and
  minimum rank distance $m - t + 1$ (with dual minimum rank distance $t + 1$ when $t < m$) over
  any finite field $F$.
* `PaperLib.RankMetric.exists_isDuallyQMRD`: existence of $k$-dimensional dually-QMRD codes for
  every $1 \le k \le m n - 1$ over any finite field $F$.
* `PaperLib.RankMetric.isDelsarteOptimalAnticode_rowZero_fin_two_three`,
  `PaperLib.RankMetric.not_isDelsarteOptimalAnticode_span_one_fin_two`,
  `PaperLib.RankMetric.exists_rowSpaceSubmodule_ne_colSpaceSubmodule_fin_two`,
  `PaperLib.RankMetric.exists_isMatrixMRD_fin_two_zmod_two`,
  `PaperLib.RankMetric.exists_isDuallyQMRD_not_isMatrixMRD_fin_two_three_zmod_two`,
  `PaperLib.RankMetric.exists_isMatrixMRD_fin_two_three_zmod_two`,
  `PaperLib.RankMetric.exists_not_isDuallyQMRD_fin_two_three_zmod_two`: concrete binary anticode,
  MRD, and dually-QMRD separation witnesses over `ZMod 2`.

## References

* E. M. Gabidulin, *Theory of codes with maximum rank distance*, Problems of Information
  Transmission **21** (1985), no. 1, 1–12, Zbl 0585.94013.
* P. Delsarte, *Bilinear forms over a finite field, with applications to coding theory*, J. Combin.
  Theory Ser. A **25** (1978), no. 3, 226–241, doi:10.1016/0097-3165(78)90015-8.
* A. Ravagnani, *Rank-metric codes and their duality theory*, Des. Codes Cryptogr. **80** (2016),
  no. 1, 197–216, doi:10.1007/s10623-015-0077-3.
* A. Ravagnani, *Generalized weights: An anticode approach*, J. Pure Appl. Algebra **220** (2016),
  no. 5, 1946–1962, doi:10.1016/j.jpaa.2015.10.009.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press (1996),
  doi:10.1017/cbo9780511525926.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  (1977), ISBN 0-444-85193-3.

## Tags

Gabidulin code, MRD code, dually-QMRD code, rank-metric code, linearized polynomial, Moore matrix
-/

public section

open scoped Matrix
open Polynomial RankMetric

namespace PaperLib.RankMetric

section Predicates

variable {F : Type*} [Field F] {m n : ℕ}

/-- A nonzero linear matrix code `C ≤ M_{m × n}(F)` is *Maximum Rank Distance* (`MRD`) if it
attains equality in the Singleton bound:
`dim_F C = max m n * (min m n - matrixMinRankDist C + 1)`. -/
@[expose] def IsMatrixMRD (C : Submodule F (Matrix (Fin m) (Fin n) F)) : Prop :=
  C ≠ ⊥ ∧ Module.finrank F C = max m n * (min m n - matrixMinRankDist C + 1)

/-- Definitional unfolding of `PaperLib.RankMetric.IsMatrixMRD`. -/
lemma isMatrixMRD_def (C : Submodule F (Matrix (Fin m) (Fin n) F)) :
    IsMatrixMRD C ↔
      C ≠ ⊥ ∧ Module.finrank F C = max m n * (min m n - matrixMinRankDist C + 1) := Iff.rfl

/-- Characterization of `PaperLib.RankMetric.IsMatrixMRD`. -/
lemma isMatrixMRD_iff {C : Submodule F (Matrix (Fin m) (Fin n) F)} :
    IsMatrixMRD C ↔
      C ≠ ⊥ ∧ Module.finrank F C = max m n * (min m n - matrixMinRankDist C + 1) := Iff.rfl

/-- An MRD code is nonzero. -/
lemma IsMatrixMRD.ne_bot {C : Submodule F (Matrix (Fin m) (Fin n) F)} (hC : IsMatrixMRD C) :
    C ≠ ⊥ := hC.1

/-- An MRD code attains equality in the rank-metric Singleton bound. -/
lemma IsMatrixMRD.finrank_eq {C : Submodule F (Matrix (Fin m) (Fin n) F)} (hC : IsMatrixMRD C) :
    Module.finrank F C = max m n * (min m n - matrixMinRankDist C + 1) := hC.2

/-- When `m ≤ n`, an MRD code `C` has minimum rank distance `m - (dim_F C - 1) / n`. -/
lemma IsMatrixMRD.matrixMinRankDist_eq {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : IsMatrixMRD C) (hmn : m ≤ n) :
    matrixMinRankDist C = m - (Module.finrank F C - 1) / n := by
  rcases hC with ⟨hne, hdim⟩
  rw [max_eq_right hmn, min_eq_left hmn] at hdim
  have hd1 : 1 ≤ matrixMinRankDist C := one_le_matrixMinRankDist hne
  have hdm : matrixMinRankDist C ≤ m := (matrixMinRankDist_le_min C).trans (min_le_left _ _)
  have hk1 : 1 ≤ Module.finrank F C := by
    rw [Nat.one_le_iff_ne_zero]; exact fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
  have hn1 : 1 ≤ n := by
    by_contra hn0; have : n = 0 := by omega
    subst this; simp at hdim; omega
  have hsub : Module.finrank F C - 1 = n * (m - matrixMinRankDist C) + (n - 1) := by
    have : n * (m - matrixMinRankDist C + 1) = n * (m - matrixMinRankDist C) + n := by ring
    omega
  rw [hsub, Nat.mul_add_div hn1, Nat.div_eq_of_lt (by omega : n - 1 < n), add_zero]
  omega

/-- A proper nonzero linear matrix code `C ≤ M_{m × n}(F)` (`⊥ < C < ⊤`) is *dually-QMRD* if
both `C` and `C⊥` attain the optimal rank-distance formulas:
`matrixMinRankDist C = min m n - (dim_F C - 1) / max m n` and
`matrixMinRankDist (traceDual C) = (dim_F C + max m n) / max m n`. -/
@[expose] def IsDuallyQMRD (C : Submodule F (Matrix (Fin m) (Fin n) F)) : Prop :=
  C ≠ ⊥ ∧ C ≠ ⊤ ∧
    matrixMinRankDist C = min m n - (Module.finrank F C - 1) / max m n ∧
    matrixMinRankDist (traceDual C) = (Module.finrank F C + max m n) / max m n

/-- Definitional unfolding of `PaperLib.RankMetric.IsDuallyQMRD`. -/
lemma isDuallyQMRD_def (C : Submodule F (Matrix (Fin m) (Fin n) F)) :
    IsDuallyQMRD C ↔ C ≠ ⊥ ∧ C ≠ ⊤ ∧
      matrixMinRankDist C = min m n - (Module.finrank F C - 1) / max m n ∧
      matrixMinRankDist (traceDual C) = (Module.finrank F C + max m n) / max m n := Iff.rfl

/-- Characterization of `PaperLib.RankMetric.IsDuallyQMRD`. -/
lemma isDuallyQMRD_iff {C : Submodule F (Matrix (Fin m) (Fin n) F)} :
    IsDuallyQMRD C ↔ C ≠ ⊥ ∧ C ≠ ⊤ ∧
      matrixMinRankDist C = min m n - (Module.finrank F C - 1) / max m n ∧
      matrixMinRankDist (traceDual C) = (Module.finrank F C + max m n) / max m n := Iff.rfl

/-- A dually-QMRD code is nonzero. -/
lemma IsDuallyQMRD.ne_bot {C : Submodule F (Matrix (Fin m) (Fin n) F)} (hC : IsDuallyQMRD C) :
    C ≠ ⊥ := hC.1

/-- A dually-QMRD code is proper (`C ≠ ⊤`). -/
lemma IsDuallyQMRD.ne_top {C : Submodule F (Matrix (Fin m) (Fin n) F)} (hC : IsDuallyQMRD C) :
    C ≠ ⊤ := hC.2.1

/-- A dually-QMRD code attains the optimal primal Singleton rank-distance formula. -/
lemma IsDuallyQMRD.matrixMinRankDist_eq {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : IsDuallyQMRD C) :
    matrixMinRankDist C = min m n - (Module.finrank F C - 1) / max m n := hC.2.2.1

/-- A dually-QMRD code attains the optimal dual Singleton rank-distance formula. -/
lemma IsDuallyQMRD.matrixMinRankDist_traceDual_eq {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : IsDuallyQMRD C) :
    matrixMinRankDist (traceDual C) = (Module.finrank F C + max m n) / max m n := hC.2.2.2

end Predicates

section GabidulinConstruction

private lemma mul_sub_one_div_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n * k - 1) / n = k - 1 := by
  have hsub : n * k - 1 = n * (k - 1) + (n - 1) := by
    have : n * k = n * (k - 1 + 1) := by congr 1; omega
    rw [this, mul_add, mul_one]; omega
  rw [hsub, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega : n - 1 < n), add_zero]

private lemma trace_equivFun_mul_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] {n : ℕ}
    (bE : Module.Basis (Fin n) F E) (x z : E) :
    (∑ j : Fin n, bE.equivFun x j * bE.traceDual.equivFun z j) = Algebra.trace F E (x * z) := by
  have hx : x = ∑ j : Fin n, bE.equivFun x j • bE j := (bE.sum_equivFun x).symm
  have hz : z = ∑ k : Fin n, bE.traceDual.equivFun z k • bE.traceDual k :=
    (bE.traceDual.sum_equivFun z).symm
  conv_rhs => rw [hx, hz, Finset.sum_mul]
  simp only [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_sum, map_smul,
    bE.trace_mul_traceDual, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private noncomputable def gabidulinEvalMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m n : ℕ} (q : ℕ) (bE : Module.Basis (Fin n) F E) (g : Fin m → E) :
    E[X] →ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun f := Matrix.of fun i j ↦ bE.equivFun ((Polynomial.qLinearizedMap E q f).eval (g i)) j
  map_add' f₁ f₂ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, map_add, Polynomial.eval_add, Pi.add_apply]
  map_smul' c f := by
    ext i j
    have hsmul : c • f = algebraMap F E c • f := (algebraMap_smul E c f).symm
    have hq : Polynomial.qLinearizedMap E q (c • f) =
        Polynomial.C (algebraMap F E c) * Polynomial.qLinearizedMap E q f := by
      rw [hsmul, LinearMap.map_smul, Polynomial.smul_eq_C_mul]
    simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, hq,
      Polynomial.eval_mul, Polynomial.eval_C, ← Algebra.smul_def, map_smul, Pi.smul_apply]

private lemma pow_finrank_le_natDegree_of_roots {F E : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] (S : Submodule F E) {P : E[X]} (hP : P ≠ 0)
    (hroot : ∀ x ∈ S, P.eval x = 0) :
    Nat.card F ^ Module.finrank F S ≤ P.natDegree := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Fintype P.roots.toFinset := inferInstance
  let emb : S ↪ P.roots.toFinset :=
    ⟨fun x ↦ ⟨x.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hroot x.1 x.2))⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  calc Nat.card F ^ Module.finrank F S
      = Nat.card S := (Module.natCard_eq_pow_finrank (K := F) (V := S)).symm
    _ = Fintype.card S := Nat.card_eq_fintype_card
    _ ≤ Fintype.card P.roots.toFinset := Fintype.card_le_of_injective _ emb.injective
    _ = P.roots.toFinset.card := Fintype.card_coe _
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P

private lemma qLinearizedMap_eval_linearCombination {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] {m : ℕ} (g : Fin m → E) (f : E[X]) (c : Fin m → F) :
    (Polynomial.qLinearizedMap E (Nat.card F) f).eval (∑ i : Fin m, c i • g i) =
      ∑ i : Fin m, c i • (Polynomial.qLinearizedMap E (Nat.card F) f).eval (g i) := by
  have hP_lin := Polynomial.isQLinearized_qLinearizedMap (R := E) (Nat.card F) f
  change hP_lin.evalLinearMap (∑ i : Fin m, c i • g i) =
    ∑ i : Fin m, c i • hP_lin.evalLinearMap (g i)
  simp only [map_sum, map_smul]

private lemma gabidulinEvalMap_inj_on_degreeLT {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {m n : ℕ} (bE : Module.Basis (Fin n) F E)
    {g : Fin m → E} (hli_g : LinearIndependent F g) {t : ℕ} (htm : t ≤ m)
    {f : E[X]} (hf : f ∈ Polynomial.degreeLT E t)
    (hφ0 : gabidulinEvalMap (Nat.card F) bE g f = 0) : f = 0 := by
  classical
  have hq : 1 < Nat.card F := Finite.one_lt_card
  by_contra hfne
  let P := Polynomial.qLinearizedMap E (Nat.card F) f
  have hPne : P ≠ 0 := (Polynomial.qLinearizedMap_eq_zero_iff hq).not.mpr hfne
  have hPdeg : P.natDegree = Nat.card F ^ f.natDegree :=
    Polynomial.natDegree_qLinearizedMap hq hfne
  have hfdeg : f.natDegree < t :=
    (Polynomial.natDegree_lt_iff_degree_lt hfne).mpr (Polynomial.mem_degreeLT.mp hf)
  have hPlt : P.natDegree < Nat.card F ^ m := by
    rw [hPdeg]; exact Nat.pow_lt_pow_right hq (hfdeg.trans_le htm)
  let G_sub : Submodule F E := Submodule.span F (Set.range g)
  have hG_dim : Module.finrank F G_sub = m := by
    rw [finrank_span_eq_card hli_g, Fintype.card_fin]
  have hroot : ∀ x ∈ G_sub, P.eval x = 0 := fun x hx ↦ by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    have hgi : ∀ i : Fin m, P.eval (g i) = 0 := fun i ↦ by
      have hi : bE.equivFun (P.eval (g i)) = 0 := by
        ext j
        have := congr_fun (congr_fun hφ0 i) j
        simpa [gabidulinEvalMap, P] using this
      exact bE.equivFun.injective (hi.trans (map_zero _).symm)
    rw [qLinearizedMap_eval_linearCombination g f c]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hgi i, smul_zero]
  have hle := pow_finrank_le_natDegree_of_roots G_sub hPne hroot
  rw [hG_dim] at hle
  omega

private lemma finrank_gabidulinCode {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {m n : ℕ} (bE : Module.Basis (Fin n) F E)
    {g : Fin m → E} (hli_g : LinearIndependent F g) {t : ℕ} (htm : t ≤ m) :
    Module.finrank F (((Polynomial.degreeLT E t).restrictScalars F).map
      (gabidulinEvalMap (Nat.card F) bE g)) = n * t := by
  let φ := gabidulinEvalMap (Nat.card F) bE g
  let dom := (Polynomial.degreeLT E t).restrictScalars F
  let ψ : dom →ₗ[F] Matrix (Fin m) (Fin n) F := φ.domRestrict dom
  have hrange : LinearMap.range ψ = dom.map φ := by
    ext M; simp [ψ, dom]
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨f, hf⟩ hker
    exact Subtype.ext (gabidulinEvalMap_inj_on_degreeLT bE hli_g htm hf hker)
  have hfin_dom : Module.finrank F dom = n * t := by
    let eqv : dom ≃ₗ[F] (Fin t → E) := (Polynomial.degreeLTEquiv E t).restrictScalars F
    have hFE : Module.finrank F E = n := by
      rw [Module.finrank_eq_card_basis bE, Fintype.card_fin]
    rw [eqv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hFE, mul_comm]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, hfin_dom]

private lemma matrixMinRankDist_gabidulinCode {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {m n : ℕ} (hmn : m ≤ n)
    (bE : Module.Basis (Fin n) F E) {g : Fin m → E} (hli_g : LinearIndependent F g)
    {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) :
    matrixMinRankDist (((Polynomial.degreeLT E t).restrictScalars F).map
      (gabidulinEvalMap (Nat.card F) bE g)) = m - t + 1 := by
  classical
  have hq : 1 < Nat.card F := Finite.one_lt_card
  let φ := gabidulinEvalMap (Nat.card F) bE g
  let Gab := ((Polynomial.degreeLT E t).restrictScalars F).map φ
  change matrixMinRankDist Gab = m - t + 1
  have hdim : Module.finrank F Gab = n * t := finrank_gabidulinCode bE hli_g htm
  have hne : Gab ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hdim
    have : 0 < n * t := Nat.mul_pos (by omega) ht1
    omega
  apply le_antisymm
  · have hsing := matrixMinRankDist_le_singleton hne hmn
    rw [hdim, mul_sub_one_div_eq (by omega) ht1] at hsing
    omega
  · rw [le_matrixMinRankDist_iff hne]
    rintro M ⟨f, hf, rfl⟩ hMne
    have hfne : f ≠ 0 := fun h0 ↦ hMne (by simp [h0])
    let P := Polynomial.qLinearizedMap E (Nat.card F) f
    have hPne : P ≠ 0 := (Polynomial.qLinearizedMap_eq_zero_iff hq).not.mpr hfne
    have hfdeg : f.natDegree ≤ t - 1 := by
      have hlt : f.natDegree < t :=
        (Polynomial.natDegree_lt_iff_degree_lt hfne).mpr (Polynomial.mem_degreeLT.mp hf)
      omega
    have hPdeg : P.natDegree ≤ Nat.card F ^ (t - 1) := by
      rw [Polynomial.natDegree_qLinearizedMap hq hfne]
      exact Nat.pow_le_pow_right (by omega) hfdeg
    let G_sub : Submodule F E := Submodule.span F (Set.range g)
    have hG_dim : Module.finrank F G_sub = m := by
      rw [finrank_span_eq_card hli_g, Fintype.card_fin]
    let ψ : G_sub →ₗ[F] (Fin n → F) :=
      { toFun := fun x ↦ bE.equivFun (P.eval x.1)
        map_add' := fun x y ↦ by
          have := (Polynomial.isQLinearized_qLinearizedMap (R := E) (Nat.card F) f).eval_add
            x.1 y.1
          simp [P, this]
        map_smul' := fun c x ↦ by
          have := (Polynomial.isQLinearized_qLinearizedMap (R := E) (Nat.card F) f).eval_smul
            c x.1
          simp [P, this] }
    have hψ_rng : LinearMap.range ψ = Submodule.span F (Set.range (φ f).row) := by
      apply le_antisymm
      · rintro _ ⟨⟨x, hx⟩, rfl⟩
        obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
        have hrow_eq : ψ ⟨∑ i : Fin m, c i • g i, hx⟩ = ∑ i : Fin m, c i • (φ f).row i := by
          ext j
          change bE.equivFun (P.eval (∑ i : Fin m, c i • g i)) j = _
          rw [qLinearizedMap_eval_linearCombination g f c, map_sum]
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ, gabidulinEvalMap]
        rw [hrow_eq]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨⟨g i, Submodule.subset_span ⟨i, rfl⟩⟩, ?_⟩
        ext j; rfl
    have hrank_eq : (φ f).rank = Module.finrank F (LinearMap.range ψ) := by
      rw [Matrix.rank_eq_finrank_span_row, hψ_rng]
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hG_dim, ← hrank_eq] at hrn
    have hker_dim : Module.finrank F (LinearMap.ker ψ) ≤ t - 1 := by
      let K_sub := (LinearMap.ker ψ).map G_sub.subtype
      have hK_fin : Module.finrank F K_sub = Module.finrank F (LinearMap.ker ψ) :=
        Submodule.finrank_map_subtype_eq _ _
      have hK_root : ∀ x ∈ K_sub, P.eval x = 0 := fun x hx ↦ by
        obtain ⟨⟨y, hy⟩, hyker, rfl⟩ := Submodule.mem_map.mp hx
        have h0 : bE.equivFun (P.eval y) = 0 := LinearMap.mem_ker.mp hyker
        exact bE.equivFun.injective (h0.trans (map_zero _).symm)
      have hle := pow_finrank_le_natDegree_of_roots K_sub hPne hK_root
      rw [hK_fin] at hle
      exact (Nat.pow_le_pow_iff_right hq).mp (hle.trans hPdeg)
    omega

private lemma matrixMinRankDist_traceDual_gabidulinCode {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsSeparable F E] {m n : ℕ} (hmn : m ≤ n)
    (bE : Module.Basis (Fin n) F E) {g : Fin m → E} (hli_g : LinearIndependent F g)
    {t : ℕ} (ht1 : 1 ≤ t) (htm : t < m) :
    matrixMinRankDist (traceDual (((Polynomial.degreeLT E t).restrictScalars F).map
      (gabidulinEvalMap (Nat.card F) bE g))) = t + 1 := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_basis bE
  let φ := gabidulinEvalMap (Nat.card F) bE g
  let Gab := ((Polynomial.degreeLT E t).restrictScalars F).map φ
  change matrixMinRankDist (traceDual Gab) = t + 1
  -- Step 1: Upper bound from the Singleton bound on `traceDual Gab`.
  have hdim_dual : Module.finrank F (traceDual Gab) = n * (m - t) := by
    rw [finrank_traceDual, finrank_gabidulinCode bE hli_g htm.le]
    have : n * t ≤ n * m := Nat.mul_le_mul_left n htm.le
    rw [Nat.mul_sub_left_distrib, mul_comm m n]
  have hne : traceDual Gab ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hdim_dual
    have : 0 < n * (m - t) := Nat.mul_pos (by omega) (by omega)
    omega
  apply le_antisymm
  · have hsing := matrixMinRankDist_le_singleton hne hmn
    rw [hdim_dual, mul_sub_one_div_eq (by omega) (by omega)] at hsing
    omega
  -- Step 2: Lower bound by contradiction via Moore matrix nonsingularity.
  rw [le_matrixMinRankDist_iff hne]
  intro B hBdual hBne
  by_contra! hlt
  set s := B.rank
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 ↦ hBne <| by
    by_contra hne0
    have hcol_rank := Matrix.rank_eq_finrank_span_cols B
    have hsp : Submodule.span F (Set.range B.col) = ⊥ :=
      Submodule.finrank_eq_zero.mp (hcol_rank.symm.trans h0)
    apply hne0; ext i j
    have hcol : B.col j = 0 := (Submodule.mem_bot F).mp (hsp ▸ Submodule.subset_span ⟨j, rfl⟩)
    exact congr_fun hcol i
  have hst : s ≤ t := by omega
  let bE' := bE.traceDual
  let y : Fin m → E := fun i ↦ bE'.equivFun.symm (B.row i)
  have hy_sum : ∀ r : ℕ, r < t → ∑ i : Fin m, (g i) ^ (Nat.card F ^ r) * y i = 0 := fun r hr ↦ by
    have htr0 : ∀ c : E, Algebra.trace F E (c * ∑ i : Fin m, (g i) ^ (Nat.card F ^ r) * y i) =
        0 := by
      intro c
      let f : E[X] := Polynomial.monomial r c
      have hf_mem : f ∈ Polynomial.degreeLT E t := by
        rw [Polynomial.mem_degreeLT]
        exact (Polynomial.degree_monomial_le r c).trans_lt (WithBot.coe_lt_coe.mpr hr)
      have hφf : φ f ∈ Gab := ⟨f, hf_mem, rfl⟩
      rw [mem_traceDual_iff] at hBdual
      have h0 := hBdual (φ f) hφf
      have hterm : ∀ i : Fin m, ∑ j : Fin n, (φ f) i j * B i j =
          Algebra.trace F E (c * (g i) ^ (Nat.card F ^ r) * y i) := fun i ↦ by
        have hev : (Polynomial.qLinearizedMap E (Nat.card F) f).eval (g i) =
            c * (g i) ^ (Nat.card F ^ r) := by
          simp [f, Polynomial.qLinearizedMap_monomial, Polynomial.eval_monomial]
        have hrowB : B.row i = bE'.equivFun (y i) :=
          (bE'.equivFun.apply_symm_apply (B.row i)).symm
        have hmul : ∑ j : Fin n, (φ f) i j * B i j =
            ∑ j : Fin n, bE.equivFun (c * (g i) ^ (Nat.card F ^ r)) j * bE'.equivFun (y i) j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (φ f) i j = bE.equivFun (c * (g i) ^ (Nat.card F ^ r)) j by
            simp [φ, gabidulinEvalMap, hev], show B i j = B.row i j from rfl, hrowB]
        rw [hmul, trace_equivFun_mul_eq bE]
      simp_rw [hterm, ← map_sum, mul_assoc, ← Finset.mul_sum] at h0
      exact h0
    exact (traceForm_nondegenerate F E).1 (∑ i : Fin m, (g i) ^ (Nat.card F ^ r) * y i)
      fun c ↦ by rw [Algebra.traceForm_apply, mul_comm]; exact htr0 c
  -- Step 3: Rank factorization `B = U * V` reduces `y` to a Moore system `M_s(h) *ᵥ w = 0`.
  let colSp := Submodule.span F (Set.range B.col)
  have hcol_dim : Module.finrank F colSp = s := (Matrix.rank_eq_finrank_span_cols B).symm
  let bU : Module.Basis (Fin s) F colSp := Module.finBasisOfFinrankEq F colSp hcol_dim
  let U : Matrix (Fin m) (Fin s) F := Matrix.of fun i k ↦ (bU k).1 i
  let V : Matrix (Fin s) (Fin n) F := Matrix.of fun k j ↦
    bU.repr ⟨B.col j, Submodule.subset_span ⟨j, rfl⟩⟩ k
  have hB_eq : ∀ i j, B i j = ∑ k : Fin s, U i k * V k j := fun i j ↦ by
    have hcol := bU.sum_repr ⟨B.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    have hval := congr_fun (congrArg Subtype.val hcol) i
    rw [Submodule.coe_sum, Finset.sum_apply] at hval
    change (∑ k : Fin s, ((bU.repr ⟨B.col j, Submodule.subset_span ⟨j, rfl⟩⟩ k • bU k) :
        Fin m → F) i) = B i j at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [U, V, mul_comm]
  let w : Fin s → E := fun k ↦ bE'.equivFun.symm (V.row k)
  have hy_eq : ∀ i : Fin m, y i = ∑ k : Fin s, U i k • w k := fun i ↦ by
    have hrow : B.row i = ∑ k : Fin s, U i k • V.row k := by
      ext j; simp [Matrix.row_apply, hB_eq i j, Finset.sum_apply, smul_eq_mul]
    rw [show y i = bE'.equivFun.symm (B.row i) from rfl, hrow, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]
  let h : Fin s → E := fun k ↦ ∑ i : Fin m, U i k • g i
  have hli_U : LinearIndependent F U.col := by
    have h1 : U.col = fun k : Fin s ↦ (bU k).1 := by ext k i; rfl
    rw [h1]
    exact (LinearMap.linearIndependent_iff colSp.subtype (Submodule.ker_subtype colSp)).mpr
      bU.linearIndependent
  have hli_h : LinearIndependent F h := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_g : ∑ i : Fin m, (∑ k : Fin s, c k * U i k) • g i = 0 := by
      calc ∑ i : Fin m, (∑ k : Fin s, c k * U i k) • g i
          = ∑ i : Fin m, ∑ k : Fin s, (c k * U i k) • g i :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul
        _ = ∑ k : Fin s, ∑ i : Fin m, c k • (U i k • g i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [smul_smul]
        _ = ∑ k : Fin s, c k • h k := Finset.sum_congr rfl fun k _ ↦ (Finset.smul_sum).symm
        _ = 0 := hc
    have hUi : ∀ i : Fin m, ∑ k : Fin s, c k * U i k = 0 :=
      Fintype.linearIndependent_iff.mp hli_g _ hsum_g
    have hcol_sum : ∑ k : Fin s, c k • U.col k = 0 := by
      ext i; simpa [Finset.sum_apply, smul_eq_mul] using hUi i
    exact Fintype.linearIndependent_iff.mp hli_U c hcol_sum
  have hw0 : w = 0 := by
    have : Fintype F := Fintype.ofFinite F
    have hmoore_mul : FiniteField.mooreMatrix F E s h *ᵥ w = 0 := by
      ext r
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hr_lt : r.val < t := r.isLt.trans_le hst
      have hpow_h : ∀ k : Fin s, h k ^ (Fintype.card F ^ r.val) =
          ∑ i : Fin m, U i k • (g i ^ (Nat.card F ^ r.val)) := fun k ↦ by
        rw [← Nat.card_eq_fintype_card, ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E r.val,
          map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, TauCeti.FiniteField.frobeniusAlgHom_pow_apply]
      have hcalc : ∑ k : Fin s, FiniteField.mooreMatrix F E s h r k * w k =
          ∑ i : Fin m, (g i) ^ (Nat.card F ^ r.val) * y i := by
        simp_rw [FiniteField.mooreMatrix_apply, hpow_h, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hy_eq i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def]
        ring
      rw [hcalc, hy_sum r.val hr_lt]
    exact (FiniteField.mulVec_mooreMatrix_eq_zero_iff le_rfl hli_h w).mp hmoore_mul
  have hy0 : ∀ i : Fin m, y i = 0 := fun i ↦ by simp [hy_eq i, hw0]
  apply hBne; ext i j
  have hrow0 : B.row i = 0 := by
    have h0 := congrArg bE'.equivFun (hy0 i)
    rw [map_zero] at h0
    exact (bE'.equivFun.apply_symm_apply (B.row i)).symm.trans h0
  exact congr_fun hrow0 j

private lemma gabidulin_chain_props (F : Type*) [Field F] [Finite F] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ Gab : ℕ → Submodule F (Matrix (Fin m) (Fin n) F),
      Gab 0 = ⊥ ∧
      (∀ t₁ t₂, t₁ ≤ t₂ → Gab t₁ ≤ Gab t₂) ∧
      (∀ t, t ≤ m → Module.finrank F (Gab t) = n * t) ∧
      (∀ t, 1 ≤ t → t ≤ m → matrixMinRankDist (Gab t) = m - t + 1) ∧
      (∀ t, 1 ≤ t → t < m → matrixMinRankDist (traceDual (Gab t)) = t + 1) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p, _⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero n := ⟨by omega⟩
  let E := FiniteField.Extension F p n
  have : Algebra.IsSeparable F E := Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl F)
    (AlgEquiv.refl : E ≃ₐ[F] E).toRingEquiv rfl
  let bE : Module.Basis (Fin n) F E :=
    Module.finBasisOfFinrankEq F E (FiniteField.finrank_extension F p n)
  let g : Fin m → E := bE ∘ Fin.castLE hmn
  have hli_g : LinearIndependent F g := bE.linearIndependent.comp _ (Fin.castLE_injective hmn)
  let φ := gabidulinEvalMap (Nat.card F) bE g
  let Gab : ℕ → Submodule F (Matrix (Fin m) (Fin n) F) :=
    fun t ↦ ((Polynomial.degreeLT E t).restrictScalars F).map φ
  have hGab0 : Gab 0 = ⊥ := by
    have h0 : Polynomial.degreeLT E 0 = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro f hf; ext r; rw [Polynomial.coeff_zero]
      exact (Polynomial.degree_lt_iff_coeff_zero f 0).mp
        (Polynomial.mem_degreeLT.mp hf) r (Nat.zero_le r)
    simp [Gab, h0]
  have hmono : ∀ t₁ t₂, t₁ ≤ t₂ → Gab t₁ ≤ Gab t₂ := fun _ _ h ↦
    Submodule.map_mono (Polynomial.degreeLT_mono h)
  exact ⟨Gab, hGab0, hmono,
    fun t htm ↦ finrank_gabidulinCode bE hli_g htm,
    fun t ht1 htm ↦ matrixMinRankDist_gabidulinCode hmn bE hli_g ht1 htm,
    fun t ht1 htm ↦ matrixMinRankDist_traceDual_gabidulinCode hmn bE hli_g ht1 htm⟩

/-- **Existence of Gabidulin MRD codes and duality**: over any finite field `F`, for any
`1 ≤ m ≤ n` and `1 ≤ t ≤ m`, there exists an `F`-linear MRD code `C ≤ M_{m × n}(F)` of dimension
`n * t` and minimum rank distance `m - t + 1`; if `t < m`,
`matrixMinRankDist (traceDual C) = t + 1`. -/
theorem exists_isMatrixMRD (F : Type*) [Field F] [Finite F] {m n t : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (ht1 : 1 ≤ t) (htm : t ≤ m) :
    ∃ C : Submodule F (Matrix (Fin m) (Fin n) F),
      IsMatrixMRD C ∧ Module.finrank F C = n * t ∧ matrixMinRankDist C = m - t + 1 ∧
        (t < m → matrixMinRankDist (traceDual C) = t + 1) := by
  obtain ⟨Gab, _, _, hdim, hdist, hdual⟩ := gabidulin_chain_props F hm hmn
  have hfin := hdim t htm
  have hdt := hdist t ht1 htm
  have hne : Gab t ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hfin
    have : 0 < n * t := Nat.mul_pos (by omega) ht1
    omega
  refine ⟨Gab t, ⟨hne, ?_⟩, hfin, hdt, fun hlt ↦ hdual t ht1 hlt⟩
  rw [max_eq_right hmn, min_eq_left hmn, hfin, hdt]
  congr 1; omega

private lemma exists_submodule_between_finrank {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {A₁ A₂ : Submodule F V} (h12 : A₁ ≤ A₂)
    {k : ℕ} (hk1 : Module.finrank F A₁ ≤ k) (hk2 : k ≤ Module.finrank F A₂) :
    ∃ C : Submodule F V, A₁ ≤ C ∧ C ≤ A₂ ∧ Module.finrank F C = k := by
  classical
  let A₁' : Submodule F A₂ := A₁.comap A₂.subtype
  have hA₁'_eq : A₁'.map A₂.subtype = A₁ := by
    ext x; simp only [Submodule.mem_map, Submodule.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hy1, hyx⟩ ↦ hyx ▸ hy1, fun hx ↦ ⟨x, h12 hx, hx, rfl⟩⟩
  have hA₁'_dim : Module.finrank F A₁' = Module.finrank F A₁ := by
    rw [← hA₁'_eq, Submodule.finrank_map_subtype_eq]
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl A₁'
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [hA₁'_dim] at hsum
  set r := k - Module.finrank F A₁
  have hr_le : r ≤ Module.finrank F W := by omega
  let bW := Module.finBasis F W
  let vecs : Fin r → V := fun i ↦ (bW (Fin.castLE hr_le i)).1.1
  let W₀ : Submodule F V := Submodule.span F (Set.range vecs)
  have hW₀_le : W₀ ≤ W.map A₂.subtype := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact ⟨(bW (Fin.castLE hr_le i)).1, (bW (Fin.castLE hr_le i)).2, rfl⟩
  have hW₀_le2 : W₀ ≤ A₂ := hW₀_le.trans (Submodule.map_subtype_le A₂ W)
  have hdisj : Disjoint A₁ W₀ := by
    rw [Submodule.disjoint_def]; intro x hx1 hx0
    obtain ⟨⟨x', hx2⟩, hxW, rfl⟩ := Submodule.mem_map.mp (hW₀_le hx0)
    have hxA₁' : (⟨x', hx2⟩ : A₂) ∈ A₁' := hx1
    have hbot := Submodule.disjoint_def.mp hcompl.disjoint ⟨x', hx2⟩ hxA₁' hxW
    exact congrArg Subtype.val hbot
  have hli_vecs : LinearIndependent F vecs := by
    have h1 : LinearIndependent F (fun i : Fin r ↦ (bW (Fin.castLE hr_le i)).1) :=
      (LinearMap.linearIndependent_iff W.subtype (Submodule.ker_subtype W)).mpr
        (bW.linearIndependent.comp _ (Fin.castLE_injective hr_le))
    exact (LinearMap.linearIndependent_iff A₂.subtype (Submodule.ker_subtype A₂)).mpr h1
  have hW₀_dim : Module.finrank F W₀ = r := by
    rw [finrank_span_eq_card hli_vecs, Fintype.card_fin]
  refine ⟨A₁ ⊔ W₀, le_sup_left, sup_le h12 hW₀_le2, ?_⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq A₁ W₀
  rw [hdisj.eq_bot, finrank_bot, add_zero, hW₀_dim] at hsup
  omega

/-- **Existence of dually-QMRD codes** of every admissible dimension: over any finite field `F`, for
`1 ≤ m ≤ n` and `1 ≤ k ≤ m * n - 1`, there exists a `k`-dimensional code `C ≤ M_{m × n}(F)`
satisfying `PaperLib.RankMetric.IsDuallyQMRD C`. -/
theorem exists_isDuallyQMRD (F : Type*) [Field F] [Finite F] {m n k : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ m * n - 1) :
    ∃ C : Submodule F (Matrix (Fin m) (Fin n) F),
      IsDuallyQMRD C ∧ Module.finrank F C = k := by
  have hn1 : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_one.trans_le hm) hmn
  obtain ⟨Gab, _, hmono, hdim, hdist, hdual⟩ := gabidulin_chain_props F hm hmn
  set t := (k - 1) / n
  have hdiv_mod : n * t + (k - 1) % n = k - 1 := Nat.div_add_mod (k - 1) n
  have hmod : (k - 1) % n < n := Nat.mod_lt (k - 1) hn1
  have htm : t + 1 ≤ m := by
    have hlt_mn : k - 1 < m * n := by omega
    have hdiv_lt : t < m := (Nat.div_lt_iff_lt_mul hn1).mpr (by simpa [mul_comm] using hlt_mn)
    omega
  have htk1 : n * t < k := by omega
  have htk2 : k ≤ n * (t + 1) := by
    have hmul : n * (t + 1) = n * t + n := by ring
    omega
  -- Step 1: Interpolate `C` of dimension `k` between `Gab t` and `Gab (t + 1)`.
  obtain ⟨C, hlo, hhi, hCdim⟩ := exists_submodule_between_finrank (k := k)
    (hmono t (t + 1) (Nat.le_succ t))
    (by rw [hdim t (by omega)]; exact htk1.le) (by rw [hdim (t + 1) htm]; exact htk2)
  have hCne : C ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hCdim; omega
  have hCne_top : C ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_self, mul_one] at hCdim
    omega
  -- Step 2: Primal minimum rank distance equals `m - t`.
  have hC_dist : matrixMinRankDist C = m - t := by
    apply le_antisymm
    · have hsing := matrixMinRankDist_le_singleton hCne hmn
      rw [hCdim] at hsing
      exact hsing
    · have h1 := matrixMinRankDist_antitone hCne hhi
      rw [hdist (t + 1) (Nat.succ_pos t) htm] at h1
      have hmt : m - t = m - (t + 1) + 1 := by omega
      exact hmt ▸ h1
  -- Step 3: Dual minimum rank distance equals `(k + n) / n`.
  have hdual_ne : traceDual C ≠ ⊥ := fun h0 ↦ by
    have hd := finrank_traceDual C
    rw [h0, finrank_bot, hCdim] at hd
    omega
  have hdual_dist : matrixMinRankDist (traceDual C) = (k + n) / n := by
    by_cases hkeq : k = n * (t + 1)
    · have hC_eq : C = Gab (t + 1) :=
        Submodule.eq_of_le_of_finrank_le hhi (by rw [hdim (t + 1) htm, hCdim, hkeq])
      have ht1_lt : t + 1 < m := by
        by_contra hge
        have : t + 1 = m := by omega
        rw [this, mul_comm] at hkeq; omega
      rw [hC_eq, hdual (t + 1) (Nat.succ_pos t) ht1_lt, hkeq]
      have hdiv : (n * (t + 1) + n) / n = t + 2 := by
        rw [show n * (t + 1) + n = n * (t + 2) by ring, Nat.mul_div_right _ hn1]
      exact hdiv.symm
    · have hklt : k < n * (t + 1) := Nat.lt_of_le_of_ne htk2 hkeq
      have hdiv_kn : (k + n) / n = t + 1 := by
        have h1 : (t + 1) * n ≤ k + n := by
          have hmul : (t + 1) * n = n * t + n := by ring
          omega
        have h2 : k + n < (t + 2) * n := by
          have hmul1 : (t + 2) * n = n * (t + 1) + n := by ring
          omega
        have hlo_d : t + 1 ≤ (k + n) / n := (Nat.le_div_iff_mul_le hn1).mpr h1
        have hhi_d : (k + n) / n < t + 2 := (Nat.div_lt_iff_lt_mul hn1).mpr h2
        omega
      have hdual_le : (m * n - k - 1) / n = m - t - 1 := by
        have hm1 : (t + 1) * n + (m - t - 1) * n = m * n := by
          rw [← add_mul, show t + 1 + (m - t - 1) = m by omega]
        have hm2 : t * n + (m - t) * n = m * n := by
          rw [← add_mul, show t + (m - t) = m by omega]
        have h1 : (m - t - 1) * n ≤ m * n - k - 1 := by
          have : (t + 1) * n = n * (t + 1) := mul_comm _ _
          omega
        have h2 : m * n - k - 1 < (m - t) * n := by
          have : t * n = n * t := mul_comm _ _
          omega
        have hlo_d : m - t - 1 ≤ (m * n - k - 1) / n := (Nat.le_div_iff_mul_le hn1).mpr h1
        have hhi_d : (m * n - k - 1) / n < m - t := (Nat.div_lt_iff_lt_mul hn1).mpr h2
        omega
      have hup : matrixMinRankDist (traceDual C) ≤ t + 1 := by
        have hsing := matrixMinRankDist_le_singleton hdual_ne hmn
        rw [finrank_traceDual, hCdim, hdual_le] at hsing
        have hm_sub : m - (m - t - 1) = t + 1 := by
          have hsub1 : m - t - 1 = m - (t + 1) := rfl
          rw [hsub1, Nat.sub_sub_self htm]
        exact hm_sub ▸ hsing
      have hlo_dist : t + 1 ≤ matrixMinRankDist (traceDual C) := by
        rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
        · rw [ht0, zero_add]; exact one_le_matrixMinRankDist hdual_ne
        · have hsub_dual : traceDual C ≤ traceDual (Gab t) :=
            traceDual_le_traceDual_iff.mpr hlo
          have := matrixMinRankDist_antitone hdual_ne hsub_dual
          rw [hdual t ht_pos (Nat.lt_of_succ_le htm)] at this
          exact this
      rw [hdiv_kn]
      exact le_antisymm hup hlo_dist
  refine ⟨C, ⟨hCne, hCne_top, ?_, ?_⟩, hCdim⟩
  · rw [min_eq_left hmn, max_eq_right hmn, hCdim, hC_dist]
  · rw [max_eq_right hmn, hCdim, hdual_dist]

end GabidulinConstruction

section ConcreteWitnesses

private lemma rank_single_one {F : Type*} [Field F] {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n) :
    (Matrix.single i₀ j₀ (1 : F)).rank = 1 := by
  classical
  set E : Matrix (Fin m) (Fin n) F := Matrix.single i₀ j₀ 1
  have hE_ne : E ≠ 0 := fun h ↦ by
    have := congr_fun (congr_fun h i₀) j₀
    simp [E] at this
  refine le_antisymm ?_ (Nat.pos_of_ne_zero fun h0 ↦ hE_ne ?_)
  · rw [Matrix.rank_eq_finrank_span_cols]
    let g : Fin 1 → (Fin m → F) := fun _ ↦ E.col j₀
    have hsp : Submodule.span F (Set.range E.col) ≤ Submodule.span F (Set.range g) := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      by_cases hj : j = j₀
      · subst hj; exact Submodule.subset_span ⟨0, rfl⟩
      · rw [show E.col j = 0 by ext i; simp [E, Ne.symm hj]]
        exact Submodule.zero_mem _
    exact (Submodule.finrank_mono hsp).trans ((finrank_range_le_card g).trans (by simp))
  · ext i j
    have hr : LinearMap.range E.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hmem : E.mulVec (Pi.single j 1) ∈ LinearMap.range E.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [hr, Submodule.mem_bot] at hmem
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hmem i

/-- Positive witness on `Fin 2 × Fin 3` over `ZMod 2`: matrices with second row identically zero
form a `3`-dimensional Delsarte optimal anticode of maximum rank `1`. -/
theorem isDelsarteOptimalAnticode_rowZero_fin_two_three :
    let U : Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
      (ZMod 2) ∙ (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    let A : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 3) (ZMod 2)) := colSpaceSubmodule (n := 3) U
    IsDelsarteOptimalAnticode A ∧ Module.finrank (ZMod 2) A = 3 ∧
      maxRank (A : Set (Matrix (Fin 2) (Fin 3) (ZMod 2))) = 1 := by
  let v : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  let U : Submodule (ZMod 2) (Fin 2 → ZMod 2) := (ZMod 2) ∙ v
  have hv0 : v ≠ 0 := fun h ↦ by simpa [v] using congr_fun h 0
  have hU : Module.finrank (ZMod 2) U = 1 := finrank_span_singleton hv0
  refine ⟨isDelsarteOptimalAnticode_colSpaceSubmodule (m := 2) (n := 3) (by decide) U, ?_, ?_⟩
  · rw [finrank_colSpaceSubmodule, hU]
  · rw [maxRank_colSpaceSubmodule_of_le (m := 2) (n := 3) (by decide), hU]

/-- Negative witness on `Fin 2 × Fin 2` over `ZMod 2`: the `1`-dimensional span of the identity
matrix has maximum rank `2`, hence is not a Delsarte optimal anticode (`1 ≠ 2 * 2`). -/
theorem not_isDelsarteOptimalAnticode_span_one_fin_two :
    ¬ IsDelsarteOptimalAnticode
      ((ZMod 2) ∙ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  intro hopt
  rw [isDelsarteOptimalAnticode_iff] at hopt
  have h1ne : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 0 := fun h ↦ by
    simpa using congr_fun (congr_fun h 0) 0
  have hdim : Module.finrank (ZMod 2) ((ZMod 2) ∙ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 :=
    finrank_span_singleton h1ne
  have hle : 2 ≤ maxRank (((ZMod 2) ∙ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) :
      Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
    have hmem : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
        ((ZMod 2) ∙ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
          Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) := Submodule.mem_span_singleton_self _
    have hr1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rank = 2 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    calc (2 : ℕ) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rank := hr1.symm
      _ ≤ maxRank _ := le_maxRank_of_mem hmem
  rw [hdim] at hopt
  change (1 : ℕ) = 2 * maxRank _ at hopt
  omega

/-- Sharpness witness for `RankMetric.finrank_eq_mul_maxRank_iff`: on `Fin 2 × Fin 2` over
`ZMod 2`, the row-space anticode `rowSpaceSubmodule ((ZMod 2) ∙ ![1, 0])` is Delsarte optimal,
yet is not equal to `colSpaceSubmodule U` for any `U ≤ Fin 2 → ZMod 2`. -/
theorem exists_rowSpaceSubmodule_ne_colSpaceSubmodule_fin_two :
    ∃ A : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      IsDelsarteOptimalAnticode A ∧
      ∀ U : Submodule (ZMod 2) (Fin 2 → ZMod 2), A ≠ colSpaceSubmodule U := by
  let v : Fin 2 → ZMod 2 := fun j ↦ if j = 0 then 1 else 0
  let V : Submodule (ZMod 2) (Fin 2 → ZMod 2) := (ZMod 2) ∙ v
  let A : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) := rowSpaceSubmodule (m := 2) V
  refine ⟨A, isDelsarteOptimalAnticode_rowSpaceSubmodule le_rfl V, fun U heq ↦ ?_⟩
  let M₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  have hM₁ : M₁ ∈ A := fun i ↦ by
    fin_cases i
    · have : M₁.row 0 = v := by ext j; fin_cases j <;> simp [M₁, v]
      exact this ▸ Submodule.mem_span_singleton_self v
    · have : M₁.row 1 = 0 := by ext j; simp [M₁]
      exact this ▸ V.zero_mem
  have hvU : v ∈ U := by
    rw [heq, mem_colSpaceSubmodule] at hM₁
    have : M₁.col 0 = v := by ext i; fin_cases i <;> simp [M₁, v]
    exact this ▸ hM₁ 0
  let M₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  have hM₂U : M₂ ∈ colSpaceSubmodule (n := 2) U := fun j ↦ by
    fin_cases j
    · have : M₂.col 0 = 0 := by ext i; simp [M₂]
      exact this ▸ U.zero_mem
    · have : M₂.col 1 = v := by ext i; fin_cases i <;> simp [M₂, v]
      exact this ▸ hvU
  rw [← heq] at hM₂U
  have hrow0 : M₂.row 0 ∈ V := hM₂U 0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hrow0
  have h01 := congr_fun hc 1
  simp [M₂, v] at h01

/-- Concrete `Fin 2 × Fin 2` MRD code over `ZMod 2`: the `2`-dimensional code spanned by `I₂` and
`[[0, 1], [1, 1]]` satisfies `IsMatrixMRD C`, `matrixMinRankDist C = 2`, and
`delsarteGenRankWeight C 1 = 2`, `delsarteGenRankWeight C 2 = 2`. -/
theorem exists_isMatrixMRD_fin_two_zmod_two :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      IsMatrixMRD C ∧ Module.finrank (ZMod 2) C = 2 ∧ matrixMinRankDist C = 2 ∧
      delsarteGenRankWeight C 1 = 2 ∧ delsarteGenRankWeight C 2 = 2 := by
  let M₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let M₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1
  have hcomb_det : ∀ a b : ZMod 2, (a ≠ 0 ∨ b ≠ 0) → (a • M₀ + b • M₁).det ≠ 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rcases hab with h | h <;> exact absurd rfl h
    all_goals decide
  have hli : LinearIndependent (ZMod 2) ![M₀, M₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    by_contra hne
    have h01 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra! h0; exact hne fun i ↦ by fin_cases i <;> simp [h0]
    have hdet := hcomb_det (c 0) (c 1) h01
    rw [hc, Matrix.det_zero] at hdet; exact hdet rfl
  let C := Submodule.span (ZMod 2) (Set.range ![M₀, M₁])
  have hdim : Module.finrank (ZMod 2) C = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hne : C ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
  have hdist : matrixMinRankDist C = 2 := by
    apply le_antisymm ((matrixMinRankDist_le_min C).trans (by decide))
    rw [le_matrixMinRankDist_iff hne]; intro A hA hAne
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hA
    rw [Fin.sum_univ_two] at hAne ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hAne ⊢
    have h01 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra! h0; apply hAne; simp [h0]
    have hr := Matrix.rank_of_det_ne_zero (hcomb_det (c 0) (c 1) h01)
    rw [Fintype.card_fin] at hr; exact hr.ge
  have hmrd : IsMatrixMRD C := ⟨hne, by rw [hdim, hdist]; decide⟩
  have hd1 : delsarteGenRankWeight C 1 = 2 := (delsarteGenRankWeight_one hne).trans hdist
  have hd2 : delsarteGenRankWeight C 2 = 2 := by
    apply le_antisymm
    · exact (delsarteGenRankWeight_le_min (by omega)).trans (by decide)
    · calc 2 = delsarteGenRankWeight C 1 := hd1.symm
        _ ≤ delsarteGenRankWeight C 2 := delsarteGenRankWeight_mono (by decide) (by omega)
  exact ⟨C, hmrd, hdim, hdist, hd1, hd2⟩

private lemma rank_two_of_comb_fin_two_three (a b c : ZMod 2) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    let N₀ : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
      Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    let N₁ : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
      Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0
    let N₂ : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
      Matrix.of fun i j ↦ match i.val, j.val with | 0, 2 => 1 | 1, 0 => 1 | 1, 1 => 1 | _, _ => 0
    (a • N₀ + b • N₁ + c • N₂).rank = 2 := by
  intro N₀ N₁ N₂
  set M := a • N₀ + b • N₁ + c • N₂
  apply le_antisymm M.rank_le_height
  have hminor : (M.submatrix id ![0, 1]).det ≠ 0 ∨ (M.submatrix id ![0, 2]).det ≠ 0 ∨
      (M.submatrix id ![1, 2]).det ≠ 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases c
    · rcases hne with h | h | h <;> exact absurd rfl h
    all_goals decide
  rcases hminor with h | h | h
  · exact (by simpa using Matrix.rank_of_det_ne_zero h :
      (M.submatrix id ![0, 1]).rank = 2).symm.trans_le (M.rank_submatrix_le _ _)
  · exact (by simpa using Matrix.rank_of_det_ne_zero h :
      (M.submatrix id ![0, 2]).rank = 2).symm.trans_le (M.rank_submatrix_le _ _)
  · exact (by simpa using Matrix.rank_of_det_ne_zero h :
      (M.submatrix id ![1, 2]).rank = 2).symm.trans_le (M.rank_submatrix_le _ _)

/-- Concrete `Fin 2 × Fin 3` dually-QMRD (and non-MRD) code over `ZMod 2`: a `2`-dimensional
code with `matrixMinRankDist C = 2` and `matrixMinRankDist (traceDual C) = 1`. -/
theorem exists_isDuallyQMRD_not_isMatrixMRD_fin_two_three_zmod_two :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 3) (ZMod 2)),
      IsDuallyQMRD C ∧ ¬ IsMatrixMRD C ∧ Module.finrank (ZMod 2) C = 2 ∧
      matrixMinRankDist C = 2 ∧ matrixMinRankDist (traceDual C) = 1 := by
  let N₀ : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let N₁ : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
    Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0
  have hli : LinearIndependent (ZMod 2) ![N₀, N₁] := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    rw [Fin.sum_univ_two] at hf; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    have h00 := congr_fun (congr_fun hf 0) 0
    have h01 := congr_fun (congr_fun hf 0) 1
    simp [N₀, N₁] at h00 h01
    intro i; fin_cases i <;> assumption
  let C := Submodule.span (ZMod 2) (Set.range ![N₀, N₁])
  have hdim : Module.finrank (ZMod 2) C = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hne : C ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
  have hne_top : C ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_self, mul_one] at hdim
    omega
  have hdist : matrixMinRankDist C = 2 := by
    apply le_antisymm ((matrixMinRankDist_le_min C).trans (by decide))
    rw [le_matrixMinRankDist_iff hne]; intro A hA hAne
    obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hA
    rw [Fin.sum_univ_two] at hAne ⊢; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hAne ⊢
    have h01 : f 0 ≠ 0 ∨ f 1 ≠ 0 ∨ (0 : ZMod 2) ≠ 0 := by
      by_contra! h0; apply hAne; simp [h0]
    have hr := rank_two_of_comb_fin_two_three (f 0) (f 1) 0 h01
    simp only [zero_smul, add_zero] at hr; exact hr.ge
  let E₀₂ : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.single 0 2 1
  have hE₀₂_mem : E₀₂ ∈ traceDual C := by
    rw [mem_traceDual_iff]; intro A hA
    obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hA
    rw [Fin.sum_univ_two]; simp [N₀, N₁, E₀₂, Fin.sum_univ_two, Fin.sum_univ_three]
  have hE₀₂_ne : E₀₂ ≠ 0 := fun h ↦ by simpa [E₀₂] using congr_fun (congr_fun h 0) 2
  have hE₀₂_rank : E₀₂.rank = 1 := rank_single_one 0 2
  have hdual_ne : traceDual C ≠ ⊥ := fun h0 ↦
    hE₀₂_ne ((Submodule.mem_bot (ZMod 2)).mp (h0 ▸ hE₀₂_mem))
  have hdual_dist : matrixMinRankDist (traceDual C) = 1 :=
    le_antisymm (hE₀₂_rank ▸ matrixMinRankDist_le_of_ne_zero hE₀₂_mem hE₀₂_ne)
      (one_le_matrixMinRankDist hdual_ne)
  have hdq : IsDuallyQMRD C :=
    ⟨hne, hne_top, by rw [hdim, hdist]; decide, by rw [hdim, hdual_dist]; decide⟩
  have hnmrd : ¬ IsMatrixMRD C := by
    rw [isMatrixMRD_iff]; intro ⟨_, hd⟩; rw [hdim, hdist] at hd; revert hd; decide
  exact ⟨C, hdq, hnmrd, hdim, hdist, hdual_dist⟩

/-- Concrete `Fin 2 × Fin 3` MRD code over `ZMod 2` of dimension `3` and minimum rank distance `2`.
-/
theorem exists_isMatrixMRD_fin_two_three_zmod_two :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 3) (ZMod 2)),
      IsMatrixMRD C ∧ Module.finrank (ZMod 2) C = 3 ∧ matrixMinRankDist C = 2 := by
  let N₀ : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let N₁ : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
    Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0
  let N₂ : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
    Matrix.of fun i j ↦ match i.val, j.val with | 0, 2 => 1 | 1, 0 => 1 | 1, 1 => 1 | _, _ => 0
  have hli : LinearIndependent (ZMod 2) ![N₀, N₁, N₂] := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    rw [Fin.sum_univ_three] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hf
    have h00 := congr_fun (congr_fun hf 0) 0
    have h01 := congr_fun (congr_fun hf 0) 1
    have h02 := congr_fun (congr_fun hf 0) 2
    simp [N₀, N₁, N₂] at h00 h01 h02
    intro i; fin_cases i <;> assumption
  let C := Submodule.span (ZMod 2) (Set.range ![N₀, N₁, N₂])
  have hdim : Module.finrank (ZMod 2) C = 3 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hne : C ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
  have hdist : matrixMinRankDist C = 2 := by
    apply le_antisymm ((matrixMinRankDist_le_min C).trans (by decide))
    rw [le_matrixMinRankDist_iff hne]; intro A hA hAne
    obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hA
    rw [Fin.sum_univ_three] at hAne ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hAne ⊢
    have h01 : f 0 ≠ 0 ∨ f 1 ≠ 0 ∨ f 2 ≠ 0 := by
      by_contra! h0; apply hAne; simp [h0]
    exact (rank_two_of_comb_fin_two_three (f 0) (f 1) (f 2) h01).ge
  exact ⟨C, ⟨hne, by rw [hdim, hdist]; decide⟩, hdim, hdist⟩

/-- Negative witness on `Fin 2 × Fin 3` over `ZMod 2`: a `2`-dimensional rank-`1` code failing
both `IsDuallyQMRD` and `IsMatrixMRD`. -/
theorem exists_not_isDuallyQMRD_fin_two_three_zmod_two :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 3) (ZMod 2)),
      Module.finrank (ZMod 2) C = 2 ∧ ¬ IsDuallyQMRD C ∧ ¬ IsMatrixMRD C := by
  let E₀ : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.single 0 0 1
  let E₁ : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.single 0 1 1
  have hli : LinearIndependent (ZMod 2) ![E₀, E₁] := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    rw [Fin.sum_univ_two] at hf; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    have h00 := congr_fun (congr_fun hf 0) 0
    have h01 := congr_fun (congr_fun hf 0) 1
    simp [E₀, E₁] at h00 h01
    intro i; fin_cases i <;> assumption
  let C := Submodule.span (ZMod 2) (Set.range ![E₀, E₁])
  have hdim : Module.finrank (ZMod 2) C = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hne : C ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
  have hE₀_mem : E₀ ∈ C := Submodule.subset_span ⟨0, rfl⟩
  have hE₀_ne : E₀ ≠ 0 := fun h ↦ by simpa [E₀] using congr_fun (congr_fun h 0) 0
  have hE₀_rank : E₀.rank = 1 := rank_single_one 0 0
  have hdist1 : matrixMinRankDist C = 1 :=
    le_antisymm (hE₀_rank ▸ matrixMinRankDist_le_of_ne_zero hE₀_mem hE₀_ne)
      (one_le_matrixMinRankDist hne)
  refine ⟨C, hdim, ?_, ?_⟩
  · rintro ⟨_, _, hd, _⟩; rw [hdim, hdist1] at hd; revert hd; decide
  · rintro ⟨_, hd⟩; rw [hdim, hdist1] at hd; revert hd; decide

end ConcreteWitnesses

end PaperLib.RankMetric
