/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex
public import PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration

/-!
# Rank-3 Connectedness and Fiber Blowup of the Split Unimodular Frame Complex

Following R. M. Charney (*Invent. Math.* **56** (1980), 1–17 and *J. Pure Appl. Algebra* **19**
(1980), 107–129), this module packages the ordered split unimodular frame complex `S_•(R^N)` as a
`TupleComplex`, proves its connectedness (`TExact (splitTupleComplex R N) 1`) in rank `N ≥ 3` over
every commutative ring `R` with Bass stable range `Ring.HasStableRange 2 R`, and establishes
Charney's fiber-blowup acyclicity transfer `splitBlowupComplex_tExact`.

## Main definitions

* `SplitFrameBlowup.splitTupleComplex`:
  ordered split unimodular frame complex `S_•(R^N)` packaged as a `TupleComplex`.
* `SplitFrameBlowup.splitTupleEquiv`:
  canonical bijection between `TSimplex (splitTupleComplex R N) r` and
  `SplitUnimodularFrame r N R`.
* `SplitFrameBlowup.splitBlowupComplex`:
  fiber blowup of `splitTupleComplex R M` over an auxiliary parameter space `Y`.

## Main results

* `splitTuple_boundary_comm`: compatibility of `tBoundary (splitTupleComplex R N)` with
  `splitFrameBoundary`.
* `splitFrame_connected_rank_three`: connectedness of `splitTupleComplex R N` for `3 ≤ N` over any
  commutative ring `R` with `Ring.HasStableRange 2 R`.
* `splitBlowupComplex_leftLink_tExact`: exactness of every bad-vertex left link in
  `splitBlowupComplex R M Y`.
* `splitBlowupComplex_tExact`: inductive high-acyclicity transfer from `splitTupleComplex` to
  `splitBlowupComplex`.

## References

* R. M. Charney, *Homology stability for $\mathrm{GL}_n$ of a Dedekind domain*, Invent. Math. **56**
  (1980), 1–17.
* R. M. Charney, *On a theorem of Vogtmann*, J. Pure Appl. Algebra **19** (1980), 107–129.
-/

public noncomputable section

open Matrix
open PaperLib.Algebra.KTheory.HomologyStability (hasStableRange_two_of_isDedekindDomain)
open PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability
  (SplitUnimodularFrame stdSplitFrame splitFrameAct splitFrameAct_one splitFrameAct_mul
    exists_slElementary_splitFrameAct_eq_stdSplitFrame)
open PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex
  (emptySplitFrame splitFrameFace splitFrameBoundary splitFrameBoundary_single
    splitFrameAugment splitFrameZeroChainEquiv splitFrameAugment_eq_zeroEquiv_comp_boundary
    tailStdSplitFrame exists_gl_splitFrameAct_eq_tailStdSplitFrame)
open PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration
  (TupleComplex TSimplex tBoundary tBoundary_single TExact tExact_zero_of_nonempty
    tNonempty_of_tExact_zero tExact_of_simplexRetract leftLink tExact_of_good_exact)
open scoped BigOperators Matrix

namespace PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameBlowup

universe u

/-! ### 1. Dot-Product Helpers and Split-Frame Tuple Complex -/

private theorem dotProduct_gl_act {N : ℕ} {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (r c : Fin N → R) : ((g⁻¹).val.transpose *ᵥ r) ⬝ᵥ (g.val *ᵥ c) = r ⬝ᵥ c := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Units.inv_mul,
    Matrix.vecMul_one]

private theorem dotProduct_cast_add {a b N : ℕ} {R : Type u} [CommRing R] (h : a + b = N)
    (r c : Fin N → R) :
    r ⬝ᵥ c = (fun i : Fin a ↦ r (Fin.cast h (Fin.castAdd b i))) ⬝ᵥ
        (fun i : Fin a ↦ c (Fin.cast h (Fin.castAdd b i))) +
      (fun j : Fin b ↦ r (Fin.cast h (Fin.natAdd a j))) ⬝ᵥ
        (fun j : Fin b ↦ c (Fin.cast h (Fin.natAdd a j))) := by
  subst h
  rw [dotProduct, dotProduct, dotProduct, Fin.sum_univ_add]
  rfl

private theorem dotProduct_addCases_cast {a b N : ℕ} {R : Type u} [CommRing R] (h : a + b = N)
    (u₁ u₂ : Fin a → R) (v₁ v₂ : Fin b → R) :
    ((Fin.addCases u₁ v₁ : Fin (a + b) → R) ∘ Fin.cast h.symm) ⬝ᵥ
        ((Fin.addCases u₂ v₂ : Fin (a + b) → R) ∘ Fin.cast h.symm) =
      u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  rw [dotProduct_cast_add h]
  simp

private theorem addCases_proj_eq {a b N : ℕ} {R : Type u} (h : a + b = N) (x : Fin N → R) :
    ((Fin.addCases (fun i : Fin a ↦ x (Fin.cast h (Fin.castAdd b i)))
      (fun j : Fin b ↦ x (Fin.cast h (Fin.natAdd a j))) : Fin (a + b) → R) ∘ Fin.cast h.symm) =
      x := by
  subst h
  ext m
  refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) m

/-- The ordered split unimodular frame complex `S_•(R^N)` as a `TupleComplex` on biorthogonal pairs
`(v, w) ∈ (Fin N → R) × (Fin N → R)` (`\label{def:hs-sfb-split-tuple}`). -/
@[expose] def splitTupleComplex (R : Type u) [CommRing R] (N : ℕ) :
    TupleComplex ((Fin N → R) × (Fin N → R)) where
  simplices r := { σ | ∀ a b : Fin r, (σ a).2 ⬝ᵥ (σ b).1 = if a = b then 1 else 0 }
  mem_zero a := Fin.elim0 a
  mem_face i h a b := by
    simpa only [Function.comp_apply, (Fin.strictMono_succAbove i).injective.eq_iff] using
      h (i.succAbove a) (i.succAbove b)

/-- Canonical equivalence between `r`-tuples of `splitTupleComplex R N` and
`SplitUnimodularFrame r N R` (`\label{def:hs-sfb-split-tuple}`). -/
@[expose] def splitTupleEquiv {R : Type u} [CommRing R] {r N : ℕ} :
    TSimplex (splitTupleComplex R N) r ≃ SplitUnimodularFrame r N R where
  toFun σ := ⟨fun a ↦ (σ.1 a).1, fun a ↦ (σ.1 a).2, σ.2⟩
  invFun u := ⟨fun a ↦ (u.cols a, u.rows a), u.biorthogonal⟩
  left_inv σ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv u := by
    cases u
    rfl

/-- Column projection of `splitTupleEquiv σ` (`\label{def:hs-sfb-split-tuple}`). -/
@[scoped simp]
theorem splitTupleEquiv_cols {R : Type u} [CommRing R] {r N : ℕ}
    (σ : TSimplex (splitTupleComplex R N) r) (a : Fin r) :
    (splitTupleEquiv σ).cols a = (σ.1 a).1 :=
  rfl

/-- Row projection of `splitTupleEquiv σ` (`\label{def:hs-sfb-split-tuple}`). -/
@[scoped simp]
theorem splitTupleEquiv_rows {R : Type u} [CommRing R] {r N : ℕ}
    (σ : TSimplex (splitTupleComplex R N) r) (a : Fin r) :
    (splitTupleEquiv σ).rows a = (σ.1 a).2 :=
  rfl

/-- Compatibility of `tBoundary (splitTupleComplex R N)` with `splitFrameBoundary` under
`splitTupleEquiv` (`\label{def:hs-sfb-split-tuple}`). -/
theorem splitTuple_boundary_comm {R : Type u} [CommRing R] (r N : ℕ) :
    (Finsupp.lmapDomain ℤ ℤ (splitTupleEquiv (R := R) (r := r) (N := N))).comp
        (tBoundary (splitTupleComplex R N) r) =
      (splitFrameBoundary r N R).comp
        (Finsupp.lmapDomain ℤ ℤ (splitTupleEquiv (R := R) (r := r + 1) (N := N))) := by
  refine Finsupp.lhom_ext fun σ c ↦ ?_
  simp only [LinearMap.comp_apply, tBoundary_single, splitFrameBoundary_single, map_sum,
    LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

/-! ### 2. Rank-`3` Connectedness of the Split-Frame Complex -/

private def splitFrameRel {R : Type u} [CommRing R] (N : ℕ)
    (u v : SplitUnimodularFrame 1 N R) : Prop :=
  Finsupp.single u (1 : ℤ) - Finsupp.single v 1 ∈ LinearMap.range (splitFrameBoundary 1 N R)

private def stdCoordFrame {R : Type u} [CommRing R] (N : ℕ) (m : Fin N) :
    SplitUnimodularFrame 1 N R where
  cols _ := Pi.single m 1
  rows _ := Pi.single m 1
  biorthogonal a b := by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp [Pi.single_apply]

private theorem splitFrameRel_orth {R : Type u} [CommRing R] {N : ℕ}
    (u v : SplitUnimodularFrame 1 N R) (huv : u.rows 0 ⬝ᵥ v.cols 0 = 0)
    (hvu : v.rows 0 ⬝ᵥ u.cols 0 = 0) : splitFrameRel N u v := by
  let e : SplitUnimodularFrame 2 N R :=
    { cols := ![v.cols 0, u.cols 0]
      rows := ![v.rows 0, u.rows 0]
      biorthogonal := fun a b ↦ by
        fin_cases a
        · fin_cases b
          · simpa using v.biorthogonal 0 0
          · simpa [dotProduct] using hvu
        · fin_cases b
          · simpa [dotProduct] using huv
          · simpa using u.biorthogonal 0 0 }
  refine ⟨Finsupp.single e 1, ?_⟩
  rw [splitFrameBoundary_single, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, neg_one_smul, ← sub_eq_add_neg]
  have hf0 : splitFrameFace 0 e = u := by
    ext a m
    · rw [Subsingleton.elim a 0, SplitFrameComplex.splitFrameFace_cols]
      simp [e]
    · rw [Subsingleton.elim a 0, SplitFrameComplex.splitFrameFace_rows]
      simp [e]
  have hf1 : splitFrameFace 1 e = v := by
    ext a m
    · rw [Subsingleton.elim a 0, SplitFrameComplex.splitFrameFace_cols]
      simp [e]
    · rw [Subsingleton.elim a 0, SplitFrameComplex.splitFrameFace_rows]
      simp [e]
  rw [hf0, hf1]

private theorem splitFrameRel_act {R : Type u} [CommRing R] {N : ℕ} (g : GL (Fin N) R)
    {u v : SplitUnimodularFrame 1 N R} (h : splitFrameRel N u v) :
    splitFrameRel N (splitFrameAct g u) (splitFrameAct g v) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨SplitFrameComplex.splitFrameChainAct 2 N g y, ?_⟩
  rw [SplitFrameComplex.splitFrameBoundary_chainAct, hy, map_sub,
    SplitFrameComplex.splitFrameChainAct_single, SplitFrameComplex.splitFrameChainAct_single]

private theorem splitFrameAct_transvection_stdCoordFrame {R : Type u} [CommRing R] {N : ℕ}
    {i j m : Fin N} (hij : i ≠ j) (c : R) (hmi : m ≠ i) (hmj : m ≠ j) :
    splitFrameAct (TauCeti.transvectionUnit hij c) (stdCoordFrame N m) = stdCoordFrame N m := by
  ext a p
  · rw [Subsingleton.elim a 0]
    change ((TauCeti.transvectionUnit hij c).val *ᵥ Pi.single m (1 : R)) p =
      (Pi.single m (1 : R) : Fin N → R) p
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single m
        (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hmj.symm]
  · rw [Subsingleton.elim a 0]
    change (((TauCeti.transvectionUnit hij c)⁻¹).val.transpose *ᵥ Pi.single m (1 : R)) p =
      (Pi.single m (1 : R) : Fin N → R) p
    have hinv : (TauCeti.transvectionUnit hij c)⁻¹ = TauCeti.transvectionUnit hij (-c) := by
      rw [inv_eq_iff_mul_eq_one, ← TauCeti.transvectionUnit_add, add_neg_cancel,
        TauCeti.transvectionUnit_zero]
    rw [hinv, TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec,
      dotProduct, Finset.sum_eq_single m
        (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Matrix.transpose_apply, hmi.symm]

private theorem splitFrameRel_all {R : Type u} [CommRing R] [Ring.HasStableRange 2 R] {N : ℕ}
    (hN : 3 ≤ N) (u : SplitUnimodularFrame 1 N R) :
    splitFrameRel N u (stdCoordFrame N ⟨0, by omega⟩) := by
  have hrel_refl : ∀ x : SplitUnimodularFrame 1 N R, splitFrameRel N x x := fun _ ↦
    ⟨0, by rw [map_zero, sub_self]⟩
  have hrel_symm : ∀ {x y : SplitUnimodularFrame 1 N R},
      splitFrameRel N x y → splitFrameRel N y x := fun ⟨y, hy⟩ ↦
    ⟨-y, by rw [map_neg, hy, neg_sub]⟩
  have hrel_trans : ∀ {x y w : SplitUnimodularFrame 1 N R},
      splitFrameRel N x y → splitFrameRel N y w → splitFrameRel N x w :=
    fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by
      rw [map_add, hy₁, hy₂]
      abel⟩
  have hcoord_orth : ∀ {m₁ m₂ : Fin N}, m₁ ≠ m₂ →
      splitFrameRel N (stdCoordFrame (R := R) N m₁) (stdCoordFrame (R := R) N m₂) := fun hne ↦
    splitFrameRel_orth _ _ (by simp [stdCoordFrame, dotProduct, Pi.single_apply, hne.symm])
      (by simp [stdCoordFrame, dotProduct, Pi.single_apply, hne])
  let v₀ : SplitUnimodularFrame 1 N R := stdCoordFrame N ⟨0, by omega⟩
  have htransv_rel : ∀ {i j : Fin N} (hij : i ≠ j) (c : R),
      splitFrameRel N (splitFrameAct (TauCeti.transvectionUnit hij c) v₀) v₀ := by
    intro i j hij c
    by_cases h0 : (⟨0, by omega⟩ : Fin N) ≠ i ∧ (⟨0, by omega⟩ : Fin N) ≠ j
    · rw [splitFrameAct_transvection_stdCoordFrame hij c h0.1 h0.2]
      exact hrel_refl v₀
    · have hcard : ({i, j} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card :=
        Finset.card_le_two.trans_lt (by
          rw [Finset.card_univ, Fintype.card_fin]
          omega)
      obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hmi : m ≠ i := fun h ↦ hm (by simp [h])
      have hmj : m ≠ j := fun h ↦ hm (by simp [h])
      have hm0 : m ≠ ⟨0, by omega⟩ := fun heq ↦ h0 ⟨heq ▸ hmi, heq ▸ hmj⟩
      have h1 := splitFrameRel_act (TauCeti.transvectionUnit hij c) (hcoord_orth hm0.symm)
      rw [splitFrameAct_transvection_stdCoordFrame hij c hmi hmj] at h1
      exact hrel_trans h1 (hcoord_orth hm0)
  let K : Subgroup (GL (Fin N) R) :=
    { carrier := { g | splitFrameRel N (splitFrameAct g v₀) v₀ }
      one_mem' := by
        change splitFrameRel N (splitFrameAct 1 v₀) v₀
        rw [splitFrameAct_one]
        exact hrel_refl v₀
      mul_mem' := fun {a b} ha hb ↦ by
        change splitFrameRel N (splitFrameAct (a * b) v₀) v₀
        rw [splitFrameAct_mul]
        exact hrel_trans (splitFrameRel_act a hb) ha
      inv_mem' := fun {a} ha ↦ by
        change splitFrameRel N (splitFrameAct a⁻¹ v₀) v₀
        have h := splitFrameRel_act a⁻¹ ha
        rw [← splitFrameAct_mul, inv_mul_cancel, splitFrameAct_one] at h
        exact hrel_symm h }
  have hle : TauCeti.elementarySubgroup (Fin N) R ≤ K :=
    TauCeti.elementarySubgroup_le_iff.mpr fun i j hij c ↦ htransv_rel hij c
  obtain ⟨s, hs, hsu⟩ := exists_slElementary_splitFrameAct_eq_stdSplitFrame (by omega) u
  have hstd : stdSplitFrame 1 N R (by omega) = v₀ := by
    ext a m
    · rw [Subsingleton.elim a 0]
      rfl
    · rw [Subsingleton.elim a 0]
      rfl
  rw [hstd] at hsu
  have hu_eq : u = splitFrameAct s⁻¹.toGL v₀ := by
    rw [← hsu, map_inv, ← splitFrameAct_mul, inv_mul_cancel, splitFrameAct_one]
  rw [hu_eq]
  exact hle (Algebra.KTheory.SuslinLinearStability.mem_slElementarySubgroup_iff_toGL.mp
    (inv_mem hs))

/-- **Rank-3 Connectedness of the Split-Frame Complex**: over any commutative ring `R` with
`Ring.HasStableRange 2 R`, the ordered split unimodular frame complex `S_•(R^N)` is connected
(`TExact (splitTupleComplex R N) 1`) whenever `3 ≤ N` (`\label{thm:hs-sfb-connected}`). -/
theorem splitFrame_connected_rank_three {R : Type u} [CommRing R]
    [Ring.HasStableRange 2 R] {N : ℕ} (hN : 3 ≤ N) :
    TExact (splitTupleComplex R N) 1 := by
  let S := splitTupleComplex R N
  let v₀ : SplitUnimodularFrame 1 N R := stdCoordFrame N ⟨0, by omega⟩
  intro z hz
  let z' : SplitUnimodularFrame 1 N R →₀ ℤ := Finsupp.lmapDomain ℤ ℤ splitTupleEquiv z
  have haug0 : splitFrameAugment N R z' = 0 := by
    have h0 := congrArg (Finsupp.lmapDomain ℤ ℤ (splitTupleEquiv (R := R) (r := 0) (N := N))) hz
    rw [map_zero, ← LinearMap.comp_apply, splitTuple_boundary_comm, LinearMap.comp_apply] at h0
    rw [splitFrameAugment_eq_zeroEquiv_comp_boundary, LinearMap.comp_apply, h0, map_zero]
  have hz'_decomp : z' = ∑ u ∈ z'.support, z' u • (Finsupp.single u 1 - Finsupp.single v₀ 1) := by
    have hsum_coeff : ∑ u ∈ z'.support, z' u = 0 := by
      rw [← SplitFrameComplex.splitFrameAugment_eq_sum]
      exact haug0
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_coeff, zero_smul,
      sub_zero]
    conv_lhs => rw [← Finsupp.sum_single z']
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun u _ ↦ by simp
  obtain ⟨y', hy'⟩ : z' ∈ LinearMap.range (splitFrameBoundary 1 N R) := by
    rw [hz'_decomp]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (splitFrameRel_all hN u)
  let y : TSimplex S 2 →₀ ℤ := Finsupp.lmapDomain ℤ ℤ splitTupleEquiv.symm y'
  refine ⟨y, ?_⟩
  apply Finsupp.mapDomain_injective splitTupleEquiv.injective
  change Finsupp.lmapDomain ℤ ℤ splitTupleEquiv (tBoundary S 1 y) = z'
  rw [← LinearMap.comp_apply, splitTuple_boundary_comm, LinearMap.comp_apply]
  have hy_eq : Finsupp.lmapDomain ℤ ℤ splitTupleEquiv y = y' := by
    dsimp only [y]
    change (Finsupp.lmapDomain ℤ ℤ splitTupleEquiv).comp
      (Finsupp.lmapDomain ℤ ℤ splitTupleEquiv.symm) y' = y'
    rw [← Finsupp.lmapDomain_comp, Equiv.self_comp_symm, Finsupp.lmapDomain_id, LinearMap.id_apply]
  rw [hy_eq, hy']

/-! ### 3. Split-Frame Fiber Blowup Complex -/

/-- The fiber blowup of `splitTupleComplex R M` over an auxiliary parameter space `Y`: a tuple in
`((Fin M → R) × (Fin M → R)) × Y` is valid iff its first projection is a split unimodular frame
(`\label{def:hs-sfb-blowup}`). -/
@[expose] def splitBlowupComplex (R : Type u) [CommRing R] (M : ℕ) (Y : Type u) :
    TupleComplex (((Fin M → R) × (Fin M → R)) × Y) where
  simplices r := { σ | (splitTupleComplex R M).mem r (Prod.fst ∘ σ) }
  mem_zero a := Fin.elim0 a
  mem_face i h := (splitTupleComplex R M).mem_face i h

/-- Every bad-vertex left link in `splitBlowupComplex R M Y` relative to `{ x | x.2 = 0 }` is
isomorphic to `splitTupleComplex R (M - (t + 1))`, hence exact in degree `d` whenever
`splitTupleComplex R (M - (t + 1))` is (`\label{thm:hs-sfb-blowup-acyclic}`). -/
theorem splitBlowupComplex_leftLink_tExact {R : Type u} [CommRing R]
    [Ring.HasStableRange 2 R] {M t d : ℕ} {Y : Type u} [Zero Y] (hMt : t + 3 ≤ M)
    (u : Fin (t + 1) → ((Fin M → R) × (Fin M → R)) × Y)
    (hu : (splitBlowupComplex R M Y).mem (t + 1) u)
    (hsplit : TExact (splitTupleComplex R (M - (t + 1))) d) :
    TExact (leftLink (splitBlowupComplex R M Y) { x | x.2 = 0 } u hu) d := by
  let Good : Set (((Fin M → R) × (Fin M → R)) × Y) := { x | x.2 = 0 }
  let uFrame : SplitUnimodularFrame (t + 1) M R := ⟨fun a ↦ (u a).1.1, fun a ↦ (u a).1.2, hu⟩
  obtain ⟨g, hg⟩ := exists_gl_splitFrameAct_eq_tailStdSplitFrame (Or.inr hMt) uFrame
  let M' : ℕ := M - (t + 1)
  have hMM' : M' + (t + 1) = M := by omega
  let embed : ((Fin M' → R) × (Fin M' → R)) → (((Fin M → R) × (Fin M → R)) × Y) := fun vw ↦
    ((g⁻¹.val *ᵥ ((Fin.addCases vw.1 (0 : Fin (t + 1) → R) : Fin (M' + (t + 1)) → R) ∘
        Fin.cast hMM'.symm),
      g.val.transpose *ᵥ ((Fin.addCases vw.2 (0 : Fin (t + 1) → R) : Fin (M' + (t + 1)) → R) ∘
        Fin.cast hMM'.symm)), 0)
  have hact_c : ∀ vw, g.val *ᵥ (embed vw).1.1 =
      (Fin.addCases vw.1 (0 : Fin (t + 1) → R) : Fin (M' + (t + 1)) → R) ∘ Fin.cast hMM'.symm :=
    fun _ ↦ by simp [embed, Matrix.mulVec_mulVec]
  have hact_r : ∀ vw, (g⁻¹).val.transpose *ᵥ (embed vw).1.2 =
      (Fin.addCases vw.2 (0 : Fin (t + 1) → R) : Fin (M' + (t + 1)) → R) ∘ Fin.cast hMM'.symm :=
    fun _ ↦ by
      simp only [embed, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv,
        Matrix.transpose_one, Matrix.one_mulVec]
  have htail_idx : ∀ b : Fin (t + 1),
      Fin.cast hMM'.symm (⟨M - 1 - b.1, by omega⟩ : Fin M) =
        Fin.natAdd M' ⟨t - b.1, by omega⟩ := fun b ↦
    Fin.ext (by
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega)
  have hzero_tail : ∀ {a} (τ : TSimplex (leftLink (splitBlowupComplex R M Y) Good u hu) a)
      (j : Fin a) (b : Fin (t + 1)),
      (g.val *ᵥ (τ.1 j).1.1) (Fin.cast hMM' (Fin.natAdd M' b)) = 0 ∧
        ((g⁻¹).val.transpose *ᵥ (τ.1 j).1.2) (Fin.cast hMM' (Fin.natAdd M' b)) = 0 := by
    intro a τ j b
    have hτ2 : (∀ i, (τ.1 i).2 = 0) ∧
        (splitBlowupComplex R M Y).mem (a + (t + 1)) (Fin.addCases τ.1 u) := τ.2
    let b' : Fin (t + 1) := ⟨t - b.1, by omega⟩
    have hidx : Fin.cast hMM' (Fin.natAdd M' b) = ⟨M - 1 - b'.1, by omega⟩ :=
      Fin.ext (by
        simp only [Fin.val_cast, Fin.val_natAdd, b']
        omega)
    rw [hidx]
    refine ⟨?_, ?_⟩
    · have h0 := hτ2.2 (Fin.natAdd a b') (Fin.castAdd (t + 1) j)
      have hne : Fin.natAdd a b' ≠ Fin.castAdd (t + 1) j := fun h ↦ by
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      simp only [Function.comp_apply, Fin.addCases_right, Fin.addCases_left, hne, ↓reduceIte] at h0
      rw [← dotProduct_gl_act g] at h0
      have hrow_b := congrArg (fun f : SplitUnimodularFrame (t + 1) M R ↦ f.rows b') hg
      change (g⁻¹).val.transpose *ᵥ (u b').1.2 = Pi.single ⟨M - 1 - b'.1, by omega⟩ 1 at hrow_b
      rw [hrow_b] at h0
      simpa [dotProduct, Pi.single_apply] using h0
    · have h0 := hτ2.2 (Fin.castAdd (t + 1) j) (Fin.natAdd a b')
      have hne : Fin.castAdd (t + 1) j ≠ Fin.natAdd a b' := fun h ↦ by
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      simp only [Function.comp_apply, Fin.addCases_right, Fin.addCases_left, hne, ↓reduceIte] at h0
      rw [← dotProduct_gl_act g] at h0
      have hcol_b := congrArg (fun f : SplitUnimodularFrame (t + 1) M R ↦ f.cols b') hg
      change g.val *ᵥ (u b').1.1 = Pi.single ⟨M - 1 - b'.1, by omega⟩ 1 at hcol_b
      rw [hcol_b] at h0
      simpa [dotProduct, Pi.single_apply] using h0
  refine tExact_of_simplexRetract
    (T₁ := splitTupleComplex R M')
    (T₂ := leftLink (splitBlowupComplex R M Y) Good u hu)
    (fun a σ ↦ ⟨embed ∘ σ.1, fun _ ↦ rfl, fun x y ↦ by
      rw [← dotProduct_gl_act g]
      have hcols : ∀ z : Fin (a + (t + 1)),
          g.val *ᵥ ((Fin.addCases (embed ∘ σ.1) u :
              Fin (a + (t + 1)) → ((Fin M → R) × (Fin M → R)) × Y) z).1.1 =
            (Fin.addCases (fun j ↦ (Fin.addCases (σ.1 j).1 (0 : Fin (t + 1) → R) :
                Fin (M' + (t + 1)) → R) ∘ Fin.cast hMM'.symm)
              (fun b ↦ Pi.single (⟨M - 1 - b.1, by omega⟩ : Fin M) 1) :
                Fin (a + (t + 1)) → Fin M → R) z := fun z ↦ by
        refine Fin.addCases (fun j ↦ ?_) (fun b ↦ ?_) z
        · simp only [Fin.addCases_left]
          exact hact_c _
        · simp only [Fin.addCases_right]
          exact congrArg (fun f : SplitUnimodularFrame (t + 1) M R ↦ f.cols b) hg
      have hrows : ∀ z : Fin (a + (t + 1)),
          (g⁻¹).val.transpose *ᵥ ((Fin.addCases (embed ∘ σ.1) u :
              Fin (a + (t + 1)) → ((Fin M → R) × (Fin M → R)) × Y) z).1.2 =
            (Fin.addCases (fun j ↦ (Fin.addCases (σ.1 j).2 (0 : Fin (t + 1) → R) :
                Fin (M' + (t + 1)) → R) ∘ Fin.cast hMM'.symm)
              (fun b ↦ Pi.single (⟨M - 1 - b.1, by omega⟩ : Fin M) 1) :
                Fin (a + (t + 1)) → Fin M → R) z := fun z ↦ by
        refine Fin.addCases (fun j ↦ ?_) (fun b ↦ ?_) z
        · simp only [Fin.addCases_left]
          exact hact_r _
        · simp only [Fin.addCases_right]
          exact congrArg (fun f : SplitUnimodularFrame (t + 1) M R ↦ f.rows b) hg
      rw [Function.comp_apply, Function.comp_apply, hrows x, hcols y]
      refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun b ↦ ?_) y)
        (fun a' ↦ Fin.addCases (fun j ↦ ?_) (fun b ↦ ?_) y) x
      · simp only [Fin.addCases_left, Fin.castAdd_inj, dotProduct_addCases_cast hMM',
          dotProduct_zero, add_zero]
        exact σ.2 i j
      · have hne : Fin.castAdd (t + 1) i ≠ Fin.natAdd a b := fun h ↦ by
          have := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        simp only [Fin.addCases_left, Fin.addCases_right, hne, ↓reduceIte, dotProduct]
        rw [Finset.sum_eq_single (⟨M - 1 - b.1, by omega⟩ : Fin M)
          (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
          (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one,
          Function.comp_apply, htail_idx b, Fin.addCases_right]
        rfl
      · have hne : Fin.natAdd a a' ≠ Fin.castAdd (t + 1) j := fun h ↦ by
          have := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        simp only [Fin.addCases_left, Fin.addCases_right, hne, ↓reduceIte, dotProduct]
        rw [Finset.sum_eq_single (⟨M - 1 - a'.1, by omega⟩ : Fin M)
          (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
          (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul,
          Function.comp_apply, htail_idx a', Fin.addCases_right]
        rfl
      · simp only [Fin.addCases_right, Fin.natAdd_inj]
        exact (tailStdSplitFrame (t + 1) M R (by omega)).biorthogonal a' b⟩)
    (fun a τ ↦ ⟨fun j ↦
      (fun m ↦ (g.val *ᵥ (τ.1 j).1.1) (Fin.cast hMM' (Fin.castAdd (t + 1) m)),
        fun m ↦ ((g⁻¹).val.transpose *ᵥ (τ.1 j).1.2) (Fin.cast hMM' (Fin.castAdd (t + 1) m))),
      fun i j ↦ by
        have hτ2 : (∀ k, (τ.1 k).2 = 0) ∧
            (splitBlowupComplex R M Y).mem (a + (t + 1)) (Fin.addCases τ.1 u) := τ.2
        have hij := hτ2.2 (Fin.castAdd (t + 1) i) (Fin.castAdd (t + 1) j)
        simp only [Function.comp_apply, Fin.addCases_left, Fin.castAdd_inj] at hij
        rw [← dotProduct_gl_act g, dotProduct_cast_add hMM'] at hij
        have h0 : (fun b : Fin (t + 1) ↦ ((g⁻¹).val.transpose *ᵥ (τ.1 i).1.2)
            (Fin.cast hMM' (Fin.natAdd M' b))) = 0 := funext fun b ↦ (hzero_tail τ i b).2
        rw [h0, zero_dotProduct, add_zero] at hij
        exact hij⟩)
    (fun a τ ↦ by
      have hτ2 : (∀ k, (τ.1 k).2 = 0) ∧
          (splitBlowupComplex R M Y).mem (a + (t + 1)) (Fin.addCases τ.1 u) := τ.2
      refine Subtype.ext (funext fun j ↦ Prod.ext (Prod.ext ?_ ?_) (hτ2.1 j).symm)
      · have h0 : (fun b : Fin (t + 1) ↦
            (g.val *ᵥ (τ.1 j).1.1) (Fin.cast hMM' (Fin.natAdd M' b))) = 0 :=
          funext fun b ↦ (hzero_tail τ j b).1
        dsimp only [embed, Function.comp_apply]
        rw [← h0, addCases_proj_eq hMM', Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      · have h0 : (fun b : Fin (t + 1) ↦
            ((g⁻¹).val.transpose *ᵥ (τ.1 j).1.2) (Fin.cast hMM' (Fin.natAdd M' b))) = 0 :=
          funext fun b ↦ (hzero_tail τ j b).2
        dsimp only [embed, Function.comp_apply]
        rw [← h0, addCases_proj_eq hMM', Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Units.inv_mul, Matrix.transpose_one, Matrix.one_mulVec])
    (fun _ _ ↦ Subtype.ext rfl)
    (fun _ _ ↦ Subtype.ext rfl)
    hsplit

/-- **Charney Fiber-Blowup Acyclicity Transfer**: if `splitTupleComplex R M'` is exact in all
degrees `d` with `2 * d + 1 ≤ M'` for every `M' ≤ M`, then `splitBlowupComplex R M Y` is exact
in every degree `r` with `2 * r + 1 ≤ M` (`\label{thm:hs-sfb-blowup-acyclic}`). -/
theorem splitBlowupComplex_tExact {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    {M r : ℕ} {Y : Type u} [Zero Y] (hrM : 2 * r + 1 ≤ M)
    (hIH : ∀ d M', M' ≤ M → 2 * d + 1 ≤ M' → TExact (splitTupleComplex R M') d) :
    TExact (splitBlowupComplex R M Y) r := by
  cases r with
  | zero =>
    obtain ⟨σ⟩ := tNonempty_of_tExact_zero _ (hIH 0 M le_rfl hrM)
    exact tExact_zero_of_nonempty _ ⟨⟨fun a ↦ (σ.1 a, 0), σ.2⟩⟩
  | succ q =>
    let Good : Set (((Fin M → R) × (Fin M → R)) × Y) := { x | x.2 = 0 }
    refine tExact_of_good_exact (splitBlowupComplex R M Y) Good ?_ ?_
    · exact tExact_of_simplexRetract
        (T₁ := splitTupleComplex R M)
        (T₂ := TupleComplexFiltration.goodSub (splitBlowupComplex R M Y) Good)
        (fun _ σ ↦ ⟨fun j ↦ (σ.1 j, 0), fun _ ↦ rfl, σ.2⟩)
        (fun _ τ ↦ ⟨Prod.fst ∘ τ.1, τ.2.2⟩)
        (fun _ τ ↦ Subtype.ext (funext fun j ↦ Prod.ext rfl (τ.2.1 j).symm))
        (fun _ _ ↦ Subtype.ext rfl)
        (fun _ _ ↦ Subtype.ext rfl)
        (hIH (q + 1) M le_rfl hrM)
    · intro t htq u hu _
      exact splitBlowupComplex_leftLink_tExact (by omega) u hu
        (hIH (q - t) (M - (t + 1)) (by omega) (by omega))

/-- Concrete ground verification: rank-`3` connectedness of the split unimodular frame complex
over `ℤ` and `ℚ` (`\label{prop:hs-sfb-ground}`). -/
theorem splitFrameBlowup_ground_int_and_rat :
    TExact (splitTupleComplex ℤ 3) 1 ∧ TExact (splitTupleComplex ℚ 3) 1 := by
  have : Ring.HasStableRange 2 ℤ := hasStableRange_two_of_isDedekindDomain ℤ
  have : Ring.HasStableRange 2 ℚ := hasStableRange_two_of_isDedekindDomain ℚ
  exact ⟨splitFrame_connected_rank_three (by omega), splitFrame_connected_rank_three (by omega)⟩

end PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameBlowup
