module

public import PaperLib.AlgebraicTopology.CharacteristicClass.StableInverse
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.DyerLashof.QSZeroHomology
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.VectorBundle.AssociatedBundle

import PaperLib.AlgebraicTopology.CharacteristicClass.ThomStiefelWhitney

/-!
# Stiefel–Whitney and Dual Stiefel–Whitney Characteristic Classes of Finite-Rank Vector Bundles

This module establishes the Milnor–Stasheff characteristic class theory for point-indexed real
finite-rank vector bundles (`TauCeti.FiniteRankBundleCore ℝ B`) valued in mod-$2$ singular
cohomology `(TopCat.of B).modTwoCohomology`:

1. **Graded cohomology pullback of Stiefel–Whitney operations (standard Lean axioms)**:
   - Proves that `TopCat.modTwoCohomologyMap` preserves `GradedMonoid.GOne.one`,
     `GradedMonoid.GMul.mul`, `trivialSWSeq`, `swWhitneySum`, `totalStiefelWhitney`, and the
     recursive stable inverse `invSWSeq`.
2. **Axiomatic consequences of a natural Stiefel–Whitney assignment (standard Lean axioms)**:
   - Defines the predicate `AlgebraicTopology.IsNaturalBundleStiefelWhitney` for an assignment
     `w : ∀ {B : Type} [TopologicalSpace B], TauCeti.FiniteRankBundleCore ℝ B →
       ∀ i : ℕ, (TopCat.of B).modTwoCohomology i` satisfying rank bounds (`IsStiefelWhitneySeq`),
     isomorphism invariance, pullback naturality, Whitney sum multiplicativity (`swWhitneySum`),
     nontriviality on $\gamma_1^1 \to \mathbb{R}\mathrm{P}^1$, and Wu's Steenrod formula
     (`IsWuStiefelWhitney`).
   - Proves under standard Lean axioms that any such assignment automatically vanishes on all
     trivial bundles (`trivialSWSeq`), satisfies nontriviality on $\gamma_n^1 \to
     \mathbb{R}\mathrm{P}^n$ for every $n \ge 1$, computes powers under `iteratedWhitneySum`, and
     satisfies complementary-rank vanishing `invSWSeq E.rank (w E) r = 0` for all $r > m$ whenever
     `E.AdmitsInverseOfRank m`.
3. **Thom–Steenrod existence theorem and canonical bundle characteristic classes**:
   - Proves `AlgebraicTopology.milnor_stasheff_bundle_stiefelWhitney_existence` (Milnor &
     Stasheff 1974, Theorem 4.1 & Theorem 8.1) under standard Lean axioms via the
     Thom-isomorphism construction `thomBundleSW` from
     `PaperLib.AlgebraicTopology.CharacteristicClass.ThomStiefelWhitney`, and derives
     `@[megatheorem_corollary]` canonical characteristic classes `bundleStiefelWhitney`,
     `bundleTotalStiefelWhitney`, and `bundleDualStiefelWhitney` together with their Whitney
     product, pullback, Wu, and inverse-rank obstruction theorems.

## Main declarations

- `TopCat.modTwoCohomologyMap_gOne`
- `TopCat.modTwoCohomologyMap_gMul`
- `TopCat.modTwoCohomologyMap_swWhitneySum`
- `TopCat.modTwoCohomologyMap_invSWSeq`
- `AlgebraicTopology.IsNaturalBundleStiefelWhitney`
- `AlgebraicTopology.IsNaturalBundleStiefelWhitney.eq_trivialSWSeq_trivial`
- `AlgebraicTopology.IsNaturalBundleStiefelWhitney.tautologicalLineCore_one_ne_zero`
- `AlgebraicTopology.IsNaturalBundleStiefelWhitney.invSWSeq_eq_zero_of_admitsInverseOfRank`
- `AlgebraicTopology.milnor_stasheff_bundle_stiefelWhitney_existence`
- `AlgebraicTopology.bundleStiefelWhitney`
- `AlgebraicTopology.bundleTotalStiefelWhitney`
- `AlgebraicTopology.bundleDualStiefelWhitney`
- `AlgebraicTopology.bundleDualStiefelWhitney_eq_zero_of_admitsInverseOfRank`

## References

- R. Thom, *Espaces fibrés en sphères et carrés de Steenrod*, Ann. Sci. École Norm. Sup. (3) 69
  (1952), 109–182.
- J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), Theorem 4.1 & Theorem 8.1, pp. 37–46, 91–94.
- W.-T. Wu, *Classes caractéristiques et $i$-carrés d'une variété*, C. R. Acad. Sci. Paris 230
  (1950), 508–511.
-/

public section

open CategoryTheory DirectSum

/-! ### 1. Graded Mod-2 Cohomology Pullback of Stiefel–Whitney Operations -/

namespace TopCat

section ModTwoCohomologyPullbackSW

open AlgebraicTopology PaperLib.TopCat

/-- `modTwoCohomologyMap f` preserves the degree-$0$ multiplicative unit `GradedMonoid.GOne.one`. -/
@[simp, grind =]
theorem modTwoCohomologyMap_gOne {X Y : TopCat.{0}} (f : X ⟶ Y) :
    modTwoCohomologyMap f 0 (GradedMonoid.GOne.one : Y.modTwoCohomology 0) =
      (GradedMonoid.GOne.one : X.modTwoCohomology 0) := by
  apply DirectSum.of_injective (i := 0)
  have hof : DirectSum.of X.modTwoCohomology 0
      (modTwoCohomologyMap f 0 (GradedMonoid.GOne.one : Y.modTwoCohomology 0)) =
      modTwoCohomologyRingMap f
        (DirectSum.of Y.modTwoCohomology 0 (GradedMonoid.GOne.one : Y.modTwoCohomology 0)) :=
    (modTwoCohomologyRingMap_of f 0 _).symm
  rw [hof]
  change modTwoCohomologyRingMap f 1 = 1
  exact map_one (modTwoCohomologyRingMap f)

/-- `modTwoCohomologyMap f` preserves the graded cup product `GradedMonoid.GMul.mul`. -/
theorem modTwoCohomologyMap_gMul {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (a : Y.modTwoCohomology p) (b : Y.modTwoCohomology q) :
    modTwoCohomologyMap f (p + q) (GradedMonoid.GMul.mul a b) =
      GradedMonoid.GMul.mul (modTwoCohomologyMap f p a) (modTwoCohomologyMap f q b) := by
  apply DirectSum.of_injective (i := p + q)
  have hL : DirectSum.of X.modTwoCohomology (p + q)
      (modTwoCohomologyMap f (p + q) (GradedMonoid.GMul.mul a b)) =
      modTwoCohomologyRingMap f
        (DirectSum.of Y.modTwoCohomology p a * DirectSum.of Y.modTwoCohomology q b) := by
    rw [DirectSum.of_mul_of]
    exact (modTwoCohomologyRingMap_of f (p + q) _).symm
  rw [hL, map_mul, modTwoCohomologyRingMap_of, modTwoCohomologyRingMap_of, DirectSum.of_mul_of]

/-- `modTwoCohomologyMap f` carries `trivialSWSeq` on `Y` to `trivialSWSeq` on `X`. -/
theorem modTwoCohomologyMap_trivialSWSeq {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (fun i ↦ modTwoCohomologyMap f i (trivialSWSeq (A := Y.modTwoCohomology) i)) =
      trivialSWSeq (A := X.modTwoCohomology) := by
  funext i
  cases i with
  | zero => exact modTwoCohomologyMap_gOne f
  | succ m => exact map_zero _

/-- `modTwoCohomologyMap f` commutes with the Whitney convolution `swWhitneySum`. -/
theorem modTwoCohomologyMap_swWhitneySum {X Y : TopCat.{0}} (f : X ⟶ Y)
    (u v : ∀ i : ℕ, Y.modTwoCohomology i) :
    (fun m ↦ modTwoCohomologyMap f m (swWhitneySum u v m)) =
      swWhitneySum (fun i ↦ modTwoCohomologyMap f i (u i))
        (fun j ↦ modTwoCohomologyMap f j (v j)) := by
  funext m
  rw [swWhitneySum_apply, swWhitneySum_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [swWhitneyTerm_of_le _ _ m i him, swWhitneyTerm_of_le _ _ m i him]
  have hcast : ∀ (k : ℕ) (h : i + (m - i) = k)
      (z : Y.modTwoCohomology (i + (m - i))),
      modTwoCohomologyMap f k (h ▸ z) = h ▸ modTwoCohomologyMap f (i + (m - i)) z := by
    rintro _ rfl _; rfl
  rw [hcast m (Nat.add_sub_of_le him), modTwoCohomologyMap_gMul]

/-- `modTwoCohomologyRingMap f` commutes with `totalStiefelWhitney`. -/
theorem modTwoCohomologyRingMap_totalStiefelWhitney {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (u : ∀ i : ℕ, Y.modTwoCohomology i) :
    modTwoCohomologyRingMap f (totalStiefelWhitney n u) =
      totalStiefelWhitney n (fun i ↦ modTwoCohomologyMap f i (u i)) := by
  rw [totalStiefelWhitney_def, totalStiefelWhitney_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ modTwoCohomologyRingMap_of f i (u i)

/-- Pullback along `f : X ⟶ Y` preserves `IsStiefelWhitneySeq d`. -/
theorem isStiefelWhitneySeq_modTwoCohomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) {d : ℕ}
    (u : ∀ i : ℕ, Y.modTwoCohomology i) [hu : IsStiefelWhitneySeq d u] :
    IsStiefelWhitneySeq d (fun i ↦ modTwoCohomologyMap f i (u i)) where
  w_zero := by rw [hu.w_zero, modTwoCohomologyMap_gOne]
  w_eq_zero_of_gt {i} hi := by rw [hu.w_eq_zero_of_gt hi, map_zero]

/-- `modTwoCohomologyMap f` commutes with the recursive stable inverse `invSWSeq d`. -/
theorem modTwoCohomologyMap_invSWSeq {X Y : TopCat.{0}} (f : X ⟶ Y) {d : ℕ}
    (u : ∀ i : ℕ, Y.modTwoCohomology i) [IsStiefelWhitneySeq d u] :
    (fun r ↦ modTwoCohomologyMap f r (invSWSeq d u r)) =
      invSWSeq d (fun i ↦ modTwoCohomologyMap f i (u i)) := by
  have _ : IsStiefelWhitneySeq d (fun i ↦ modTwoCohomologyMap f i (u i)) :=
    isStiefelWhitneySeq_modTwoCohomologyMap f u
  apply eq_invSWSeq_of_swWhitneySum_eq_trivial (d := d)
  rw [← modTwoCohomologyMap_swWhitneySum f u (invSWSeq d u), swWhitneySum_invSWSeq_eq_trivial u,
    modTwoCohomologyMap_trivialSWSeq]

end ModTwoCohomologyPullbackSW

end TopCat

/-! ### 2. Axiomatic Natural Stiefel–Whitney Assignment and Standard-Axioms Consequences -/

namespace AlgebraicTopology

open PaperLib

/-- Predicate stating that an assignment `w` of mod-$2$ cohomology sequences to real point-indexed
finite-rank vector bundles over spaces in `Type` is a natural Stiefel–Whitney characteristic class
family relative to a Steenrod square assignment `sqInst`: it satisfies the rank bound
(`IsStiefelWhitneySeq`), isomorphism invariance, contravariant pullback naturality, Whitney product
multiplicativity (`swWhitneySum`), nontriviality on the tautological line bundle over
$\mathbb{R}\mathrm{P}^1$, and Wu's Steenrod square formula (`IsWuStiefelWhitney`). -/
@[expose] def IsNaturalBundleStiefelWhitney
    (sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology)
    (w : ∀ {B : Type} [TopologicalSpace B], TauCeti.FiniteRankBundleCore ℝ B →
      ∀ i : ℕ, (TopCat.of B).modTwoCohomology i) : Prop :=
  (∀ (B : Type) [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B),
      IsStiefelWhitneySeq E.rank (w E)) ∧
    (∀ {B : Type} [TopologicalSpace B] {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B},
      Nonempty (E₁ ≅ E₂) → w E₁ = w E₂) ∧
    (∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
      (E : TauCeti.FiniteRankBundleCore ℝ Y) (i : ℕ),
      w (E.pullback f) i = TopCat.modTwoCohomologyMap (TopCat.ofHom f) i (w E i)) ∧
    (∀ {B : Type} [TopologicalSpace B] (E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B),
      w (TauCeti.FiniteRankBundleCore.whitneySum E₁ E₂) = swWhitneySum (w E₁) (w E₂)) ∧
    w (TauCeti.RealProjectiveSpace.tautologicalLineCore 1) 1 ≠ 0 ∧
    (∀ (B : Type) [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B),
      @IsWuStiefelWhitney (TopCat.of B).modTwoCohomology _ _ _ (sqInst (TopCat.of B)) (w E))

namespace IsNaturalBundleStiefelWhitney

variable {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
  {w : ∀ {B : Type} [TopologicalSpace B], TauCeti.FiniteRankBundleCore ℝ B →
    ∀ i : ℕ, (TopCat.of B).modTwoCohomology i}

theorem isStiefelWhitneySeq (hw : IsNaturalBundleStiefelWhitney sqInst @w)
    {B : Type} [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) :
    IsStiefelWhitneySeq E.rank (w E) :=
  hw.1 B E

theorem eq_of_iso (hw : IsNaturalBundleStiefelWhitney sqInst @w)
    {B : Type} [TopologicalSpace B] {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B}
    (hiso : E₁ ≅ E₂) : w E₁ = w E₂ :=
  hw.2.1 ⟨hiso⟩

theorem eq_of_nonempty_iso (hw : IsNaturalBundleStiefelWhitney sqInst @w)
    {B : Type} [TopologicalSpace B] {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B}
    (hiso : Nonempty (E₁ ≅ E₂)) : w E₁ = w E₂ :=
  hw.2.1 hiso

theorem pullback_apply (hw : IsNaturalBundleStiefelWhitney sqInst @w)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (E : TauCeti.FiniteRankBundleCore ℝ Y) (i : ℕ) :
    w (E.pullback f) i = TopCat.modTwoCohomologyMap (TopCat.ofHom f) i (w E i) :=
  hw.2.2.1 f E i

theorem whitneySum_eq (hw : IsNaturalBundleStiefelWhitney sqInst @w)
    {B : Type} [TopologicalSpace B] (E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B) :
    w (TauCeti.FiniteRankBundleCore.whitneySum E₁ E₂) = swWhitneySum (w E₁) (w E₂) :=
  hw.2.2.2.1 E₁ E₂

theorem tautologicalLineCore_one_dim_ne_zero (hw : IsNaturalBundleStiefelWhitney sqInst @w) :
    w (TauCeti.RealProjectiveSpace.tautologicalLineCore 1) 1 ≠ 0 :=
  hw.2.2.2.2.1

theorem isWuStiefelWhitney (hw : IsNaturalBundleStiefelWhitney sqInst @w)
    {B : Type} [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) :
    @IsWuStiefelWhitney (TopCat.of B).modTwoCohomology _ _ _ (sqInst (TopCat.of B)) (w E) :=
  hw.2.2.2.2.2 B E

/-- Under any natural Stiefel–Whitney assignment `w`, every trivial bundle `trivial ℝ B n` has
characteristic sequence `trivialSWSeq` (`1` in degree `0` and `0` in all positive degrees). -/
theorem eq_trivialSWSeq_trivial (hw : IsNaturalBundleStiefelWhitney sqInst @w)
    (B : Type) [TopologicalSpace B] (n : ℕ) :
    w (TauCeti.FiniteRankBundleCore.trivial ℝ B n) =
      trivialSWSeq (A := (TopCat.of B).modTwoCohomology) := by
  let c : C(B, PUnit.{1}) := ContinuousMap.const B PUnit.unit
  have hp : (TauCeti.FiniteRankBundleCore.trivial ℝ PUnit.{1} n).pullback c =
      TauCeti.FiniteRankBundleCore.trivial ℝ B n :=
    TauCeti.FiniteRankBundleCore.pullback_trivial c n
  rw [← hp]
  funext i
  rw [hw.pullback_apply c]
  cases i with
  | zero =>
    rw [(hw.isStiefelWhitneySeq _).w_zero, TopCat.modTwoCohomologyMap_gOne, trivialSWSeq_zero]
  | succ m =>
    have hzero : w (TauCeti.FiniteRankBundleCore.trivial ℝ PUnit.{1} n) (m + 1) = 0 :=
      TopCat.eq_zero_of_pos_modTwoCohomology_punit (Nat.succ_pos m) _
    rw [hzero, map_zero, trivialSWSeq_succ]

/-- For every $n \ge 1$, the first Stiefel–Whitney class of the tautological line bundle
$\gamma_n^1 \to \mathbb{R}\mathrm{P}^n$ is nonzero. -/
theorem tautologicalLineCore_one_ne_zero (hw : IsNaturalBundleStiefelWhitney sqInst @w)
    {n : ℕ} (hn : 1 ≤ n) :
    w (TauCeti.RealProjectiveSpace.tautologicalLineCore n) 1 ≠ 0 := by
  intro h0
  have hiso := TauCeti.RealProjectiveSpace.tautologicalLineCorePullbackInclLeIso hn
  have heq := congrFun (hw.eq_of_iso hiso).symm 1
  rw [hw.pullback_apply, h0, map_zero] at heq
  exact hw.tautologicalLineCore_one_dim_ne_zero heq

/-- Contravariant pullback naturality of the stable inverse sequence `invSWSeq E.rank (w E)`. -/
theorem invSWSeq_pullback (hw : IsNaturalBundleStiefelWhitney sqInst @w)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (E : TauCeti.FiniteRankBundleCore ℝ Y) (r : ℕ) :
    invSWSeq (E.pullback f).rank (w (E.pullback f)) r =
      TopCat.modTwoCohomologyMap (TopCat.ofHom f) r (invSWSeq E.rank (w E) r) := by
  have _ : IsStiefelWhitneySeq E.rank (w E) := hw.isStiefelWhitneySeq E
  have hpull : w (E.pullback f) =
      fun i ↦ TopCat.modTwoCohomologyMap (TopCat.ofHom f) i (w E i) :=
    funext fun i ↦ hw.pullback_apply f E i
  rw [TauCeti.FiniteRankBundleCore.rank_pullback, hpull,
    ← TopCat.modTwoCohomologyMap_invSWSeq (TopCat.ofHom f) (w E)]

/-- Complementary-rank obstruction: if `E` admits a complementary inverse bundle of rank `m`, then
`invSWSeq E.rank (w E) r = 0` for every degree `r > m`. -/
theorem invSWSeq_eq_zero_of_admitsInverseOfRank (hw : IsNaturalBundleStiefelWhitney sqInst @w)
    {B : Type} [TopologicalSpace B] {E : TauCeti.FiniteRankBundleCore ℝ B} {m : ℕ}
    (hadm : E.AdmitsInverseOfRank m) {r : ℕ} (hr : m < r) :
    invSWSeq E.rank (w E) r = 0 := by
  obtain ⟨D, rfl, ⟨e⟩⟩ := hadm
  have _ : IsStiefelWhitneySeq E.rank (w E) := hw.isStiefelWhitneySeq E
  have _ : IsStiefelWhitneySeq D.rank (w D) := hw.isStiefelWhitneySeq D
  have hsum : swWhitneySum (w E) (w D) =
      trivialSWSeq (A := (TopCat.of B).modTwoCohomology) := by
    rw [← hw.whitneySum_eq E D, hw.eq_of_iso e, hw.eq_trivialSWSeq_trivial B (E.rank + D.rank)]
  exact invSWSeq_eq_zero_of_rank_complement hsum hr

end IsNaturalBundleStiefelWhitney

/-! ### 3. Milnor–Stasheff Existence Theorem and Canonical Bundle Characteristic Classes -/

/-- **Existence of Stiefel–Whitney classes and Wu's formula on finite-rank real vector bundles**
(Milnor & Stasheff 1974, *Characteristic Classes*, Annals of Mathematics Studies 76, Princeton
University Press, Theorem 4.1 & Theorem 8.1, pp. 37–46, 91–94): under any natural mod-$2$ Steenrod
system on `TopCat.{0}`, there exists a natural assignment of mod-$2$ singular cohomology classes to
real finite-rank vector bundles satisfying the rank vanishing axiom, isomorphism invariance,
pullback naturality, the Whitney product theorem, projective-line normalization, and Wu's Steenrod
square formula. -/
theorem milnor_stasheff_bundle_stiefelWhitney_existence
    (sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology)
    (dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology)
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) :
    ∃ w : ∀ {B : Type} [TopologicalSpace B], TauCeti.FiniteRankBundleCore ℝ B →
      ∀ i : ℕ, (TopCat.of B).modTwoCohomology i,
      IsNaturalBundleStiefelWhitney sqInst @w := by
  refine ⟨fun {B} [TopologicalSpace B] E i ↦
    PaperLib.AlgebraicTopology.thomBundleSW sqInst E i, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun B _ E ↦ PaperLib.AlgebraicTopology.thomBundleSW_isStiefelWhitneySeq hSys B E
  · exact fun hiso ↦ PaperLib.AlgebraicTopology.thomBundleSW_eq_of_iso hSys hiso
  · exact fun f E i ↦ PaperLib.AlgebraicTopology.thomBundleSW_pullback hSys f E i
  · exact fun E₁ E₂ ↦ PaperLib.AlgebraicTopology.thomBundleSW_whitneySum hSys E₁ E₂
  · exact PaperLib.AlgebraicTopology.thomBundleSW_tautologicalLineCore_one_ne_zero hSys
  · exact fun B _ E ↦ PaperLib.AlgebraicTopology.thomBundleSW_isWuStiefelWhitney hSys B E

/-- Canonical $i$-th Stiefel–Whitney class $w_i(E) \in H^i(B; \mathbb{Z}/2\mathbb{Z})$ of a
point-indexed real finite-rank vector bundle `E`. -/
@[megatheorem_corollary]
noncomputable def bundleStiefelWhitney {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (i : ℕ) :
    (TopCat.of B).modTwoCohomology i :=
  (milnor_stasheff_bundle_stiefelWhitney_existence
    TopCat.instSteenrodSquaresModTwoCohomology
    TopCat.instDualSteenrodOpsModTwoHomology
    TopCat.isNaturalModTwoSteenrodSystem_inst).choose E i

/-- `bundleStiefelWhitney` satisfies all axioms of `IsNaturalBundleStiefelWhitney`. -/
@[megatheorem_corollary]
theorem isNaturalBundleStiefelWhitney_bundleStiefelWhitney :
    IsNaturalBundleStiefelWhitney TopCat.instSteenrodSquaresModTwoCohomology
      @bundleStiefelWhitney :=
  (milnor_stasheff_bundle_stiefelWhitney_existence
    TopCat.instSteenrodSquaresModTwoCohomology
    TopCat.instDualSteenrodOpsModTwoHomology
    TopCat.isNaturalModTwoSteenrodSystem_inst).choose_spec

/-- `bundleStiefelWhitney E` is a Stiefel–Whitney sequence of rank `E.rank`. -/
@[megatheorem_corollary]
instance instIsStiefelWhitneySeqBundle {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) :
    IsStiefelWhitneySeq E.rank (bundleStiefelWhitney E) :=
  isNaturalBundleStiefelWhitney_bundleStiefelWhitney.isStiefelWhitneySeq E

/-- `bundleStiefelWhitney E` satisfies Wu's Steenrod square formula (`IsWuStiefelWhitney`). -/
@[megatheorem_corollary]
instance instIsWuStiefelWhitneyBundle {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) :
    IsWuStiefelWhitney (bundleStiefelWhitney E) :=
  isNaturalBundleStiefelWhitney_bundleStiefelWhitney.isWuStiefelWhitney E

/-- Degree-$0$ normalization $w_0(E) = 1$. -/
@[megatheorem_corollary, simp, grind =]
theorem bundleStiefelWhitney_zero {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) :
    bundleStiefelWhitney E 0 = GradedMonoid.GOne.one :=
  (instIsStiefelWhitneySeqBundle E).w_zero

/-- Vanishing above bundle rank: $w_i(E) = 0$ for $i > \mathrm{rank}(E)$. -/
@[megatheorem_corollary]
theorem bundleStiefelWhitney_eq_zero_of_gt {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) {i : ℕ} (hi : E.rank < i) :
    bundleStiefelWhitney E i = 0 :=
  (instIsStiefelWhitneySeqBundle E).w_eq_zero_of_gt hi

/-- Isomorphism invariance of `bundleStiefelWhitney`. -/
@[megatheorem_corollary]
theorem bundleStiefelWhitney_eq_of_iso {B : Type} [TopologicalSpace B]
    {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B} (e : E₁ ≅ E₂) :
    bundleStiefelWhitney E₁ = bundleStiefelWhitney E₂ :=
  isNaturalBundleStiefelWhitney_bundleStiefelWhitney.eq_of_iso e

/-- Contravariant pullback naturality $w_i(f^* E) = f^*(w_i(E))$. -/
@[megatheorem_corollary, simp, grind =]
theorem bundleStiefelWhitney_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (E : TauCeti.FiniteRankBundleCore ℝ Y) (i : ℕ) :
    bundleStiefelWhitney (E.pullback f) i =
      TopCat.modTwoCohomologyMap (TopCat.ofHom f) i (bundleStiefelWhitney E i) :=
  isNaturalBundleStiefelWhitney_bundleStiefelWhitney.pullback_apply f E i

/-- Whitney product formula $w(E_1 \oplus E_2) = w(E_1) * w(E_2)$. -/
@[megatheorem_corollary, simp, grind =]
theorem bundleStiefelWhitney_whitneySum {B : Type} [TopologicalSpace B]
    (E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B) :
    bundleStiefelWhitney (TauCeti.FiniteRankBundleCore.whitneySum E₁ E₂) =
      swWhitneySum (bundleStiefelWhitney E₁) (bundleStiefelWhitney E₂) :=
  isNaturalBundleStiefelWhitney_bundleStiefelWhitney.whitneySum_eq E₁ E₂

/-- Stiefel–Whitney sequence of a trivial bundle `trivial ℝ B n` equals `trivialSWSeq`. -/
@[megatheorem_corollary, simp, grind =]
theorem bundleStiefelWhitney_trivial (B : Type) [TopologicalSpace B] (n : ℕ) :
    bundleStiefelWhitney (TauCeti.FiniteRankBundleCore.trivial ℝ B n) =
      trivialSWSeq (A := (TopCat.of B).modTwoCohomology) :=
  isNaturalBundleStiefelWhitney_bundleStiefelWhitney.eq_trivialSWSeq_trivial B n

/-- Nontriviality $w_1(\gamma_n^1) \ne 0$ on $\mathbb{R}\mathrm{P}^n$ for every $n \ge 1$. -/
@[megatheorem_corollary]
theorem bundleStiefelWhitney_tautologicalLineCore_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    bundleStiefelWhitney (TauCeti.RealProjectiveSpace.tautologicalLineCore n) 1 ≠ 0 :=
  isNaturalBundleStiefelWhitney_bundleStiefelWhitney.tautologicalLineCore_one_ne_zero hn

/-- Total Stiefel–Whitney class $w(E) = \sum_{i=0}^{\mathrm{rank}(E)} w_i(E) \in
H^*(B; \mathbb{Z}/2\mathbb{Z})$. -/
@[megatheorem_corollary]
noncomputable def bundleTotalStiefelWhitney {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) : (TopCat.of B).ModTwoCohomologyRing :=
  totalStiefelWhitney E.rank (bundleStiefelWhitney E)

/-- Whitney product formula in `ModTwoCohomologyRing`:
$w(E_1 \oplus E_2) = w(E_1) \cdot w(E_2)$. -/
@[megatheorem_corollary, simp, grind =]
theorem bundleTotalStiefelWhitney_whitneySum {B : Type} [TopologicalSpace B]
    (E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B) :
    bundleTotalStiefelWhitney (TauCeti.FiniteRankBundleCore.whitneySum E₁ E₂) =
      bundleTotalStiefelWhitney E₁ * bundleTotalStiefelWhitney E₂ := by
  rw [bundleTotalStiefelWhitney, bundleTotalStiefelWhitney, bundleTotalStiefelWhitney,
    TauCeti.FiniteRankBundleCore.rank_whitneySum, bundleStiefelWhitney_whitneySum,
    totalStiefelWhitney_swWhitneySum]

/-- Total Stiefel–Whitney class of an iterated Whitney sum:
$w(E^{\oplus k}) = w(E)^k$ in `ModTwoCohomologyRing`. -/
@[megatheorem_corollary, simp, grind =]
theorem bundleTotalStiefelWhitney_iteratedWhitneySum {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) :
    ∀ k : ℕ, bundleTotalStiefelWhitney (E.iteratedWhitneySum k) =
      bundleTotalStiefelWhitney E ^ k
  | 0 => by
    rw [TauCeti.FiniteRankBundleCore.iteratedWhitneySum_zero, pow_zero,
      bundleTotalStiefelWhitney, bundleStiefelWhitney_trivial,
      totalStiefelWhitney_trivialSWSeq]
  | k + 1 => by
    rw [TauCeti.FiniteRankBundleCore.iteratedWhitneySum_succ, pow_succ,
      bundleTotalStiefelWhitney_whitneySum,
      bundleTotalStiefelWhitney_iteratedWhitneySum E k]

/-- Pullback of `bundleTotalStiefelWhitney` along `f : C(X, Y)`. -/
@[megatheorem_corollary, simp, grind =]
theorem bundleTotalStiefelWhitney_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (E : TauCeti.FiniteRankBundleCore ℝ Y) :
    bundleTotalStiefelWhitney (E.pullback f) =
      TopCat.modTwoCohomologyRingMap (TopCat.ofHom f) (bundleTotalStiefelWhitney E) := by
  rw [bundleTotalStiefelWhitney, bundleTotalStiefelWhitney,
    TauCeti.FiniteRankBundleCore.rank_pullback,
    TopCat.modTwoCohomologyRingMap_totalStiefelWhitney]
  congr 1
  funext i
  exact bundleStiefelWhitney_pullback f E i

/-- Canonical $r$-th dual (inverse) Stiefel–Whitney class $\overline{w}_r(E) \in
H^r(B; \mathbb{Z}/2\mathbb{Z})$ of a real finite-rank bundle `E`. -/
@[megatheorem_corollary]
noncomputable def bundleDualStiefelWhitney {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (r : ℕ) :
    (TopCat.of B).modTwoCohomology r :=
  invSWSeq E.rank (bundleStiefelWhitney E) r

/-- Degree-$0$ normalization $\overline{w}_0(E) = 1$. -/
@[megatheorem_corollary, simp, grind =]
theorem bundleDualStiefelWhitney_zero {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) :
    bundleDualStiefelWhitney E 0 = GradedMonoid.GOne.one :=
  invSWSeq_zero E.rank (bundleStiefelWhitney E)

/-- Pullback naturality $\overline{w}_r(f^* E) = f^*(\overline{w}_r(E))$. -/
@[megatheorem_corollary, simp, grind =]
theorem bundleDualStiefelWhitney_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (E : TauCeti.FiniteRankBundleCore ℝ Y) (r : ℕ) :
    bundleDualStiefelWhitney (E.pullback f) r =
      TopCat.modTwoCohomologyMap (TopCat.ofHom f) r (bundleDualStiefelWhitney E r) :=
  isNaturalBundleStiefelWhitney_bundleStiefelWhitney.invSWSeq_pullback f E r

/-- Dual Whitney product formula $\overline{w}(E_1 \oplus E_2) =
\overline{w}(E_1) * \overline{w}(E_2)$. -/
@[megatheorem_corollary, simp, grind =]
theorem bundleDualStiefelWhitney_whitneySum {B : Type} [TopologicalSpace B]
    (E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B) :
    bundleDualStiefelWhitney (TauCeti.FiniteRankBundleCore.whitneySum E₁ E₂) =
      swWhitneySum (bundleDualStiefelWhitney E₁) (bundleDualStiefelWhitney E₂) := by
  change invSWSeq (E₁.rank + E₂.rank) (bundleStiefelWhitney (E₁.whitneySum E₂)) = _
  rw [bundleStiefelWhitney_whitneySum, invSWSeq_swWhitneySum]
  rfl

/-- Isomorphism invariance of `bundleDualStiefelWhitney`. -/
@[megatheorem_corollary]
theorem bundleDualStiefelWhitney_eq_of_iso {B : Type} [TopologicalSpace B]
    {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B} (e : E₁ ≅ E₂) :
    bundleDualStiefelWhitney E₁ = bundleDualStiefelWhitney E₂ := by
  have _ : IsStiefelWhitneySeq E₁.rank (bundleStiefelWhitney E₁) := instIsStiefelWhitneySeqBundle E₁
  have _ : IsStiefelWhitneySeq E₂.rank (bundleStiefelWhitney E₂) := instIsStiefelWhitneySeqBundle E₂
  have hw := bundleStiefelWhitney_eq_of_iso e
  apply eq_invSWSeq_of_swWhitneySum_eq_trivial (d := E₂.rank)
  rw [← hw]
  exact swWhitneySum_invSWSeq_eq_trivial (bundleStiefelWhitney E₁)

/-- Complementary-rank vanishing for `bundleDualStiefelWhitney`: if `E` admits a complementary
inverse bundle of rank `m`, then $\overline{w}_r(E) = 0$ for every $r > m$. -/
@[megatheorem_corollary]
theorem bundleDualStiefelWhitney_eq_zero_of_admitsInverseOfRank {B : Type} [TopologicalSpace B]
    {E : TauCeti.FiniteRankBundleCore ℝ B} {m : ℕ} (hadm : E.AdmitsInverseOfRank m)
    {r : ℕ} (hr : m < r) :
    bundleDualStiefelWhitney E r = 0 :=
  isNaturalBundleStiefelWhitney_bundleStiefelWhitney.invSWSeq_eq_zero_of_admitsInverseOfRank
    hadm hr

end AlgebraicTopology
