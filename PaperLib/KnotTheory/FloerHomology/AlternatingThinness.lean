module

public import PaperLib.KnotTheory.GaussCode.Grid
public import PaperLib.KnotTheory.PDCode.Alternating
public import PaperLib.Meta.Megatheorem
public import PaperLib.KnotTheory.FloerHomology.ThinGridHomology

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.KnotTheory.Grid.XHomotopy.SimplyBlocked

/-!
# Alternating Knot Homological Thinness and the Alternation Number

This module establishes universal-coefficient and blocked-column invariance of homological
`δ`-thinness, defines alternating grid knots
(`PaperLib.KnotTheory.FloerHomology.GridLink.IsAlternatingKnot`) and the alternation number
(`PaperLib.KnotTheory.FloerHomology.GridLink.alternationNumber`), records Ozsváth–Szabó's
alternating-knot homological thinness theorem (2003) as a canonical literature `megatheorem`, and
derives its formal `@[megatheorem_corollary]` consequences for `GH⁻` torsion order,
`K[X]`-module decomposition, smooth unknot detection, and Zhuang's alternation-number lower bound:

1. **Universal-coefficient and blocked-column invariance of `δ`-thinness** (standard Lean axioms
   only):
   bidegree-wise vanishing `G.bigradedHatHomologyPiece K i g = ⊥` is invariant across all fields `K`
   of characteristic two (`OddComponentGridDiagram.bigradedHatHomologyPiece_eq_bot_iff_zmod_two`),
   and combining this with bigraded stabilization `GH~ = G-hat * W^{n-1}` yields simultaneous
   characteristic-two field and blocked-column invariance of `IsHomologicallyThin`
   (`PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.isHomologicallyThin_iff_zmod_two`,
   `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.isHomologicallyThin_iff`,
   `PaperLib.KnotTheory.FloerHomology.GridLink.IsKnot.isHomologicallyThin_iff`).
2. **Alternating grid knots, alternation number, base cases, and sharpness** (standard Lean axioms
   only):
   defines `PaperLib.KnotTheory.FloerHomology.GridLink.IsAlternatingKnot` and
   `PaperLib.KnotTheory.FloerHomology.GridLink.alternationNumber`, proves base-column
   independence, exact finiteness `GridLink.alternationNumber L ≠ ⊤ ↔ L.IsKnot`, attainment of
   the infimum on every grid knot, and sharpness counterexamples (dropping `MovesTo`, dropping
   `IsAlternating` on the `(3, 4)` torus-knot series and higher `U^2`-torsion modules, non-planar
   virtual alternating diagrams via `toroidalGridLink`, and `alternationNumber = ⊤` on
   multi-component links such as the Hopf link).
3. **Ozsváth–Szabó Alternating-Knot Homological Thinness (2003)** (`megatheorem` +
   `@[megatheorem_corollary]`):
   states `PaperLib.KnotTheory.FloerHomology.ozsvathSzabo_alternating_isHomologicallyThin` on
   canonical `TauCeti.GridDiagram`, `TauCeti.BasedOrientedGaussCode`, and `TauCeti.OrientedPDCode`
   carriers, and deduces `torsionOrder ≤ 1`, `GH⁻(G; K) ≃ₗ[K[X]] K[X] × (K[X] / (X))^k`, exact
   torsion order `1` for nontrivial alternating knots, and Zhuang's alternation-number lower bound
   `t_K(L) - 1 ≤ alt(L)`.

## Main definitions

* `PaperLib.KnotTheory.FloerHomology.GridLink.IsAlternatingKnot`: alternating grid knot predicate
  defined via oriented Reidemeister equivalence from a planar grid Gauss code.
* `PaperLib.KnotTheory.FloerHomology.GridLink.alternationNumber`: minimum extended Gordian
  distance from a grid link to an alternating grid knot.
* `PaperLib.KnotTheory.FloerHomology.threeFourTorusKnotSeries`: model bigraded Poincaré series of
  simply blocked knot Floer homology for the non-alternating `(3, 4)` torus knot.

## Main results

(All declarations below live in `namespace PaperLib.KnotTheory.FloerHomology`.)

* `OddComponentGridDiagram.bigradedHatHomologyPiece_eq_bot_iff_zmod_two`: universal
  characteristic-two coefficient invariance of bidegree vanishing in simply blocked grid homology.
* `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.isHomologicallyThin_iff_fullyBlocked`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.isHomologicallyThin_iff_zmod_two`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.isHomologicallyThin_iff`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.IsKnot.isHomologicallyThin_iff_zmod_two`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.IsKnot.isHomologicallyThin_iff`: field and column
  invariance of `δ`-thinness.
* `PaperLib.KnotTheory.FloerHomology.GridLink.isAlternatingKnot_iff_column_zero`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.isAlternatingKnot_unknot`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.not_isAlternatingKnot_torusLink_one_one`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.isAlternatingKnot_torusLink_one_two`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.alternationNumber_ne_top_iff`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.alternationNumber_eq_top_iff`,
  `GridLink.IsKnot.exists_isAlternatingKnot_gordianEdist_eq_alternationNumber`: alternating grid
  knots and alternation-number API.
* `PaperLib.KnotTheory.FloerHomology.alternating_torsion_sharpness_drop_movesTo`,
  `PaperLib.KnotTheory.FloerHomology.threeFourTorusKnotSeries_def`,
  `PaperLib.KnotTheory.FloerHomology.maxAlexanderDegree_and_topDim_threeFourTorusKnotSeries`,
  `PaperLib.KnotTheory.FloerHomology.not_diagonal_support_threeFourTorusKnotSeries`,
  `PaperLib.KnotTheory.FloerHomology.polyTorsionOrder_thick_model`,
  `PaperLib.KnotTheory.FloerHomology.toroidalGridLink_alternating_nonplanar_sharpness`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.alternationNumber_torusLink_one_one`:
  hypothesis-sharpness counterexamples and model series calculations (under standard Lean axioms).

### Canonical `megatheorem` pillar

* `PaperLib.KnotTheory.FloerHomology.ozsvathSzabo_alternating_isHomologicallyThin`:
  Ozsváth–Szabó (2003) / Manolescu–Ozsváth–Szabó–Thurston (2007) homological thinness of
  alternating knots.

### `@[megatheorem_corollary]` consequences

* `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.isHomologicallyThin_of_isAlternatingKnot`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.IsAlternatingKnot.isHomologicallyThin`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.torsionOrder_le_one_of_isAlternatingKnot`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.IsAlternatingKnot.torsionOrder_le_one`,
  `GridDiagram.IsKnot.exists_unblockedHomology_equiv_quotient_X_of_isAlternatingKnot`,
  `PaperLib.KnotTheory.FloerHomology.torsionOrder_eq_one_of_isAlternatingKnot_of_not_unknot`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.IsKnot.torsionOrder_sub_one_le_alternationNumber`,
  `GridLink.IsKnot.torsionOrder_sub_one_le_alternationNumber_toNat`,
  `PaperLib.KnotTheory.FloerHomology.GridLink.IsKnot.torsionOrder_sub_one_le_alternationNumber_int`.

## References

* P. Ozsváth and Z. Szabó, *Heegaard Floer homology and alternating knots*, Geom. Topol. **7**
  (2003), 225–254, `doi:10.2140/gt.2003.7.225`.
* C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*,
  Geom. Topol. **11** (2007), 2339–2412, `doi:10.2140/gt.2007.11.2339`.
* P. S. Ozsváth, A. I. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, 2015, `doi:10.1090/surv/208`.
* A. Kawauchi, *On alternation numbers of links*, Topology Appl. **157** (2010), 274–279,
  `doi:10.1016/j.topol.2009.04.027`.
* A. Alishahi and E. Eftekhary, *Knot Floer homology and the unknotting number*, Geom. Topol. **24**
  (2020), 2435–2469, `doi:10.2140/gt.2020.24.2435`.
-/

public section

open MvPolynomial Polynomial Metric Set
open scoped Manifold

namespace PaperLib.KnotTheory.FloerHomology

open TauCeti

/-! ### Part 1: Standard Lean axioms universal-coefficient invariance, alternating knots, and
  sharpness -/

section ThinnessInvariance

private noncomputable def mapMvPolyAddCoord {n : ℕ} {K : Type*} [Field K]
    (ρ : K →+ ZMod 2) : MvPolynomial (Fin n) K →+ MvPolynomial (Fin n) (ZMod 2) :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom ρ).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

private lemma coeff_mapMvPolyAddCoord {n : ℕ} {K : Type*} [Field K]
    (ρ : K →+ ZMod 2) (p : MvPolynomial (Fin n) K) (d : Fin n →₀ ℕ) :
    (mapMvPolyAddCoord ρ p).coeff d = ρ (p.coeff d) :=
  rfl

private lemma mapMvPolyAddCoord_mul_map_castHom {n : ℕ} {K : Type*} [Field K] [CharP K 2]
    (ρ : K →+ ZMod 2) (hρ : ∀ (a : ZMod 2) (b : K), ρ (ZMod.castHom dvd_rfl K a * b) = a * ρ b)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) (ZMod 2)) :
    mapMvPolyAddCoord ρ (p * MvPolynomial.map (ZMod.castHom dvd_rfl K) q) =
      mapMvPolyAddCoord ρ p * q := by
  induction q using MvPolynomial.induction_on' with
  | monomial d a =>
    ext e
    change ρ ((p * MvPolynomial.map (ZMod.castHom dvd_rfl K) (monomial d a)).coeff e) = _
    rw [MvPolynomial.map_monomial, mul_comm p, MvPolynomial.coeff_monomial_mul',
      mul_comm (mapMvPolyAddCoord ρ p), MvPolynomial.coeff_monomial_mul']
    split_ifs
    · exact hρ a (p.coeff (e - d))
    · exact map_zero ρ
  | add q₁ q₂ hq₁ hq₂ => rw [map_add, mul_add, map_add, hq₁, hq₂, mul_add]

private lemma map_castHom_unblockedCoeff {n : ℕ} (G : GridDiagram n) (K : Type*)
    [Field K] [CharP K 2] (x y : GridState n) :
    MvPolynomial.map (ZMod.castHom dvd_rfl K) (G.unblockedCoefficient (ZMod 2) x y) =
      G.unblockedCoefficient K x y := by
  rw [GridDiagram.unblockedCoefficient_def, GridDiagram.unblockedCoefficient_def, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [GridDiagram.OMonomial_eq_prod_OColumns, GridDiagram.OMonomial_eq_prod_OColumns, map_prod]
    exact Finset.prod_congr rfl fun c _ ↦ MvPolynomial.map_X _ c

private lemma bigradedHatHomologyPiece_eq_bot_iff_chain {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (i : Fin n) (g : ℤ × ℤ) :
    G.bigradedHatHomologyPiece R i g = ⊥ ↔
      ∀ c ∈ G.bigradedChainMinusPiece R g,
        (∃ v : GridChainMinus R n,
          (MvPolynomial.X i : MvPolynomial (Fin n) R) • v = G.1.unblockedDifferential R c) →
        ∃ u w : GridChainMinus R n,
          (MvPolynomial.X i : MvPolynomial (Fin n) R) • w =
            c - G.1.unblockedDifferential R u := by
  rw [Submodule.eq_bot_iff]
  constructor
  · intro hbot c hc ⟨v, hv⟩
    have hker : (G.1.simplyBlockedChainEquiv R i).symm (simplyBlockedSpecialization R i c) ∈
        LinearMap.ker ((G.1.simplyBlockedComplex R i).d () ()).hom := by
      rw [G.1.mem_ker_simplyBlockedComplex_d_iff, LinearEquiv.apply_symm_apply,
        ← GridDiagram.simplyBlockedSpecialization_unblockedDifferential, ← hv]
      exact simplyBlockedSpecialization_X_smul R i v
    have hdeg : G.1.simplyBlockedChainEquiv R i
        ((G.1.simplyBlockedChainEquiv R i).symm (simplyBlockedSpecialization R i c)) ∈
        G.bigradedChainHatPiece R i g := by
      rw [LinearEquiv.apply_symm_apply]
      exact G.simplyBlockedSpecialization_mem_bigradedChainHatPiece i hc
    have hmem := G.oneVariableSpecializationHomologyClass_mem_bigradedHatHomologyPiece R i
      (z := ⟨_, hker⟩) hdeg
    have h0 : G.1.oneVariableSpecializationHomologyClass R i ⟨_, hker⟩ =
        (0 : ↑((G.1.simplyBlockedComplex R i).homology ())) := hbot _ hmem
    rw [G.1.oneVariableSpecializationHomologyClass_eq_zero_iff,
      G.1.mem_range_moduleCatToCycles_simplyBlockedComplex_iff,
      LinearEquiv.apply_symm_apply] at h0
    obtain ⟨b, hb⟩ := h0
    obtain ⟨u, rfl⟩ := simplyBlockedSpecialization_surjective R i b
    have hspec : simplyBlockedSpecialization R i (c - G.1.unblockedDifferential R u) = 0 := by
      rw [map_sub, GridDiagram.simplyBlockedSpecialization_unblockedDifferential, hb, sub_self]
    obtain ⟨w, hw⟩ := (exact_X_smul_simplyBlockedSpecialization R i _).mp hspec
    exact ⟨u, w, hw⟩
  · intro hchain y hy
    obtain ⟨z, hz, rfl⟩ := (G.mem_bigradedHatHomologyPiece_iff R i).mp hy
    obtain ⟨c, hc, hspec⟩ := G.mem_bigradedChainHatPiece_iff_exists.mp hz
    have hdiff0 : simplyBlockedSpecialization R i (G.1.unblockedDifferential R c) = 0 := by
      rw [GridDiagram.simplyBlockedSpecialization_unblockedDifferential, hspec]
      exact (G.1.mem_ker_simplyBlockedComplex_d_iff R i z.1).mp z.2
    obtain ⟨v, hv⟩ := (exact_X_smul_simplyBlockedSpecialization R i _).mp hdiff0
    obtain ⟨u, w, hw⟩ := hchain c hc ⟨v, hv⟩
    refine (G.1.oneVariableSpecializationHomologyClass_eq_zero_iff R i z).mpr
      ((G.1.mem_range_moduleCatToCycles_simplyBlockedComplex_iff R i z).mpr
        ⟨simplyBlockedSpecialization R i u, ?_⟩)
    rw [← GridDiagram.simplyBlockedSpecialization_unblockedDifferential, ← hspec, ← sub_eq_zero,
      ← map_sub, show G.1.unblockedDifferential R u - c = -(c - G.1.unblockedDifferential R u) by
        abel, map_neg, neg_eq_zero, ← hw]
    exact simplyBlockedSpecialization_X_smul R i w

/-- **Universal-coefficient invariance of bidegree vanishing in `G-hat`**: for every odd-component
grid diagram `G`, blocked column `i`, bidegree `g`, and field `K` of characteristic two,
`G.bigradedHatHomologyPiece K i g = ⊥` holds if and only if
`G.bigradedHatHomologyPiece (ZMod 2) i g = ⊥`. -/
theorem OddComponentGridDiagram.bigradedHatHomologyPiece_eq_bot_iff_zmod_two
    {n : ℕ} (G : OddComponentGridDiagram n) (K : Type*) [Field K] [CharP K 2]
    (i : Fin n) (g : ℤ × ℤ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    G.bigradedHatHomologyPiece K i g = ⊥ ↔ G.bigradedHatHomologyPiece (ZMod 2) i g = ⊥ := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra (ZMod 2) K := (ZMod.castHom dvd_rfl K).toAlgebra
  let b := Module.Basis.ofVectorSpace (ZMod 2) K
  let ιPoly : MvPolynomial (Fin n) (ZMod 2) →+* MvPolynomial (Fin n) K :=
    MvPolynomial.map (ZMod.castHom dvd_rfl K)
  let fC : GridChainMinus (ZMod 2) n →+ GridChainMinus K n :=
    Finsupp.mapRange.addMonoidHom ιPoly.toAddMonoidHom
  let gC : _ → GridChainMinus K n →+ GridChainMinus (ZMod 2) n := fun idx ↦
    Finsupp.mapRange.addMonoidHom (mapMvPolyAddCoord (n := n) (b.coord idx).toAddMonoidHom)
  have hf_smul : ∀ p c, fC (p • c) = ιPoly p • fC c := fun p c ↦
    Finsupp.ext fun x ↦ by simp [fC, Finsupp.smul_apply]
  have hg_smul : ∀ idx (p : MvPolynomial (Fin n) (ZMod 2)) (c : GridChainMinus K n),
      gC idx (ιPoly p • c) = p • gC idx c := fun idx p c ↦ Finsupp.ext fun x ↦ by
    simp only [gC, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
      Finsupp.smul_apply, smul_eq_mul, mul_comm (ιPoly p), mul_comm p]
    exact mapMvPolyAddCoord_mul_map_castHom _ (fun a r ↦ (b.coord idx).map_smul a r) (c x) p
  have hf_diff : ∀ c, fC (G.1.unblockedDifferential (ZMod 2) c) =
      G.1.unblockedDifferential K (fC c) := fun c ↦ Finsupp.ext fun y ↦ by
    simp only [fC, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
      GridDiagram.unblockedDifferential_apply_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      change ιPoly (c x * G.1.unblockedCoefficient (ZMod 2) x y) =
        ιPoly (c x) * G.1.unblockedCoefficient K x y
      rw [map_mul]
      exact congrArg (ιPoly (c x) * ·) (map_castHom_unblockedCoeff G.1 K x y)
  have hg_diff : ∀ idx c, gC idx (G.1.unblockedDifferential K c) =
      G.1.unblockedDifferential (ZMod 2) (gC idx c) := fun idx c ↦ Finsupp.ext fun y ↦ by
    simp only [gC, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
      GridDiagram.unblockedDifferential_apply_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← map_castHom_unblockedCoeff G.1 K x y,
        mapMvPolyAddCoord_mul_map_castHom _ (fun a r ↦ (b.coord idx).map_smul a r)]
      rfl
  have hf_deg : ∀ c, c ∈ G.bigradedChainMinusPiece (ZMod 2) g →
      fC c ∈ G.bigradedChainMinusPiece K g := fun c hc ↦ by
    rw [OddComponentGridDiagram.mem_bigradedChainMinusPiece] at hc ⊢
    intro x e he
    refine hc x e ?_
    rw [MvPolynomial.mem_support_iff] at he ⊢
    intro h0
    apply he
    simp [fC, ιPoly, MvPolynomial.coeff_map, h0]
  have hg_deg : ∀ idx c, c ∈ G.bigradedChainMinusPiece K g →
      gC idx c ∈ G.bigradedChainMinusPiece (ZMod 2) g := fun idx c hc ↦ by
    rw [OddComponentGridDiagram.mem_bigradedChainMinusPiece] at hc ⊢
    intro x e he
    refine hc x e ?_
    rw [MvPolynomial.mem_support_iff] at he ⊢
    intro h0
    apply he
    change (mapMvPolyAddCoord (b.coord idx).toAddMonoidHom (c x)).coeff e = 0
    rw [coeff_mapMvPolyAddCoord, h0, map_zero]
  dsimp only
  rw [bigradedHatHomologyPiece_eq_bot_iff_chain, bigradedHatHomologyPiece_eq_bot_iff_chain]
  constructor
  · intro hK c hc ⟨v, hv⟩
    obtain ⟨u, w, hw⟩ := hK (fC c) (hf_deg c hc) ⟨fC v, by
      rw [← hf_diff, ← hv, hf_smul]; simp [ιPoly]⟩
    have h1ne : b.repr (1 : K) ≠ 0 := fun h0 ↦
      one_ne_zero (b.repr.injective (h0.trans (map_zero b.repr).symm))
    obtain ⟨idx₀, hidx₀⟩ := Finsupp.support_nonempty_iff.mpr h1ne
    have hcoord1 : b.coord idx₀ 1 = 1 := by
      have hne : b.coord idx₀ 1 ≠ 0 := Finsupp.mem_support_iff.mp hidx₀
      have hz : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact hz _ hne
    have hg_f : gC idx₀ (fC c) = c := Finsupp.ext fun x ↦ MvPolynomial.ext _ _ fun d ↦ by
      change b.coord idx₀ (ZMod.castHom dvd_rfl K ((c x).coeff d)) = (c x).coeff d
      have hcast : ZMod.castHom dvd_rfl K ((c x).coeff d) = ((c x).coeff d) • (1 : K) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [hcast, map_smul, hcoord1, smul_eq_mul, mul_one]
    refine ⟨gC idx₀ u, gC idx₀ w, ?_⟩
    have hap := congrArg (gC idx₀) hw
    rw [show (MvPolynomial.X i : MvPolynomial (Fin n) K) =
        ιPoly (MvPolynomial.X i) by simp [ιPoly], hg_smul, map_sub, hg_f, hg_diff] at hap
    exact hap
  · intro h2 c hc ⟨v, hv⟩
    have hrecon : ∀ idx, ∃ u w : GridChainMinus (ZMod 2) n,
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • w =
          gC idx c - G.1.unblockedDifferential (ZMod 2) u := fun idx ↦
      h2 (gC idx c) (hg_deg idx c hc) ⟨gC idx v, by
        rw [← hg_diff, ← hv, show (MvPolynomial.X i : MvPolynomial (Fin n) K) =
          ιPoly (MvPolynomial.X i) by simp [ιPoly], hg_smul]⟩
    choose u w hw using hrecon
    let supp := c.support.biUnion fun x ↦
      (c x).support.biUnion fun d ↦ (b.repr ((c x).coeff d)).support
    have hsum_c : ∑ idx ∈ supp,
        (MvPolynomial.C (b idx) : MvPolynomial (Fin n) K) • fC (gC idx c) = c := by
      refine Finsupp.ext fun x ↦ MvPolynomial.ext _ _ fun d ↦ ?_
      rw [Finsupp.finsetSum_apply, MvPolynomial.coeff_sum]
      have hterm : ∀ idx,
          (((MvPolynomial.C (b idx) : MvPolynomial (Fin n) K) • fC (gC idx c)) x).coeff d =
            (b.repr ((c x).coeff d) idx) • b idx := fun idx ↦ by
        rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_C_mul]
        change b idx * (ιPoly (mapMvPolyAddCoord (b.coord idx).toAddMonoidHom (c x))).coeff d = _
        rw [MvPolynomial.coeff_map, coeff_mapMvPolyAddCoord]
        change b idx * ZMod.castHom dvd_rfl K (b.repr ((c x).coeff d) idx) = _
        rw [mul_comm, Algebra.smul_def]; rfl
      simp_rw [hterm]
      by_cases hx : x ∈ c.support
      · by_cases hd : d ∈ (c x).support
        · have hsub : (b.repr ((c x).coeff d)).support ⊆ supp :=
            (Finset.subset_biUnion_of_mem (u := fun d' ↦ (b.repr ((c x).coeff d')).support)
              hd).trans (Finset.subset_biUnion_of_mem
                (u := fun x' ↦ (c x').support.biUnion fun d' ↦
                  (b.repr ((c x').coeff d')).support) hx)
          rw [← Finset.sum_subset hsub fun idx _ hni ↦ by
            rw [Finsupp.notMem_support_iff.mp hni, zero_smul]]
          have hlin := b.linearCombination_repr ((c x).coeff d)
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
          exact hlin
        · rw [MvPolynomial.notMem_support_iff.mp hd]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
      · rw [Finsupp.notMem_support_iff.mp hx, AddMonoidAlgebra.coeff_zero]
        exact Finset.sum_eq_zero fun _ _ ↦ by simp
    refine ⟨∑ idx ∈ supp, (MvPolynomial.C (b idx) : MvPolynomial (Fin n) K) • fC (u idx),
      ∑ idx ∈ supp, (MvPolynomial.C (b idx) : MvPolynomial (Fin n) K) • fC (w idx), ?_⟩
    rw [Finset.smul_sum, map_sum, ← hsum_c, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [smul_comm, ← show ιPoly (MvPolynomial.X i) =
      (MvPolynomial.X i : MvPolynomial (Fin n) K) by simp [ιPoly], ← hf_smul, hw idx, map_sub,
      hf_diff, map_smul, smul_sub]

private lemma mul_W_diagonal_support_iff (P : Bigraded.Series) (c : ℤ) :
    (∀ g ∈ (P * Bigraded.W).coeff.support, g.1 - g.2 = c) ↔
      ∀ g ∈ P.coeff.support, g.1 - g.2 = c := by
  constructor
  · intro h g hg
    apply h g
    rw [Finsupp.mem_support_iff, Bigraded.coeff_mul_W]
    have hg' : P.coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg
    omega
  · intro h g hg
    rw [Finsupp.mem_support_iff, Bigraded.coeff_mul_W, ne_eq, Nat.add_eq_zero_iff,
      not_and_or] at hg
    rcases hg with h1 | h2
    · exact h g (Finsupp.mem_support_iff.mpr h1)
    · have hshift := h (g + (1, 1)) (Finsupp.mem_support_iff.mpr h2)
      dsimp at hshift
      omega

private lemma mul_W_pow_diagonal_support_iff (P : Bigraded.Series) (k : ℕ) (c : ℤ) :
    (∀ g ∈ (P * Bigraded.W ^ k).coeff.support, g.1 - g.2 = c) ↔
      ∀ g ∈ P.coeff.support, g.1 - g.2 = c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, mul_W_diagonal_support_iff, ih]

/-- **Characterization of `δ`-thinness via fully blocked grid homology**: over `ZMod 2`, a knot
grid diagram `G` is homologically thin at column `i` if and only if the support of its fully
blocked Poincaré series `GH~(G)` lies on a single diagonal `g.1 - g.2 = c`. -/
theorem GridDiagram.IsKnot.isHomologicallyThin_iff_fullyBlocked
    {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (i : Fin n) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    hG.IsHomologicallyThin (ZMod 2) i ↔
      ∃ c : ℤ, ∀ g ∈
        hG.toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries.coeff.support,
          g.1 - g.2 = c := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  rw [hG.isHomologicallyThin_iff_support (ZMod 2) i,
    hG.bigradedFullyBlockedHomologyPoincareSeries_eq_simplyBlocked_mul_W_pow i]
  exact exists_congr fun c ↦ (mul_W_pow_diagonal_support_iff _ (n - 1) c).symm

/-- **Universal-coefficient and blocked-column invariance of `IsHomologicallyThin`**: for every
knot grid diagram `G`, characteristic-two field `K`, and columns `i, j : Fin n`,
`hG.IsHomologicallyThin K i ↔ hG.IsHomologicallyThin (ZMod 2) j`. -/
theorem GridDiagram.IsKnot.isHomologicallyThin_iff_zmod_two
    {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2]
    (i j : Fin n) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    hG.IsHomologicallyThin K i ↔ hG.IsHomologicallyThin (ZMod 2) j := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  have hK : hG.IsHomologicallyThin K i ↔ hG.IsHomologicallyThin (ZMod 2) i := by
    rw [hG.isHomologicallyThin_def, hG.isHomologicallyThin_def]
    refine exists_congr fun c ↦ forall₂_congr fun m a ↦ ?_
    simp only [ne_eq, OddComponentGridDiagram.bigradedHatHomologyPiece_eq_bot_iff_zmod_two
      hG.toOddComponentGridDiagram K i (m, a)]
  exact hK.trans ((GridDiagram.IsKnot.isHomologicallyThin_iff_fullyBlocked hG i).trans
    (GridDiagram.IsKnot.isHomologicallyThin_iff_fullyBlocked hG j).symm)

/-- **Simultaneous field and blocked-column invariance of `IsHomologicallyThin`**: homological
`δ`-thinness of a knot grid diagram is independent of both the characteristic-two coefficient field
(across arbitrary universes) and the choice of blocked column. -/
theorem GridDiagram.IsKnot.isHomologicallyThin_iff
    {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2] (K' : Type*) [Field K'] [CharP K' 2]
    (i j : Fin n) :
    hG.IsHomologicallyThin K i ↔ hG.IsHomologicallyThin K' j := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (GridDiagram.IsKnot.isHomologicallyThin_iff_zmod_two hG K i j).trans
    (GridDiagram.IsKnot.isHomologicallyThin_iff_zmod_two hG K' j j).symm

/-- **Universal-coefficient invariance of `GridLink.IsKnot.IsHomologicallyThin` to `ZMod 2`**. -/
theorem GridLink.IsKnot.isHomologicallyThin_iff_zmod_two
    {L : GridLink} (hL : L.IsKnot) (K : Type*) [Field K] [CharP K 2] :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    hL.IsHomologicallyThin K ↔ hL.IsHomologicallyThin (ZMod 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  rw [hL.isHomologicallyThin_def K, hL.isHomologicallyThin_def (ZMod 2)]
  exact exists_congr fun n ↦ exists_congr fun G ↦ exists_congr fun hG ↦ exists_congr fun i ↦
    and_congr_right fun _ ↦ GridDiagram.IsKnot.isHomologicallyThin_iff_zmod_two hG K i i

/-- **Universal-coefficient invariance of `GridLink.IsKnot.IsHomologicallyThin`** across any two
characteristic-two fields (in arbitrary universes). -/
theorem GridLink.IsKnot.isHomologicallyThin_iff
    {L : GridLink} (hL : L.IsKnot)
    (K : Type*) [Field K] [CharP K 2] (K' : Type*) [Field K'] [CharP K' 2] :
    hL.IsHomologicallyThin K ↔ hL.IsHomologicallyThin K' := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (GridLink.IsKnot.isHomologicallyThin_iff_zmod_two hL K).trans
    (GridLink.IsKnot.isHomologicallyThin_iff_zmod_two hL K').symm

end ThinnessInvariance

/-! ### Alternating grid knots and the alternation number -/

section AlternatingGridKnot

/-- A grid link `L` is an **alternating knot** (`GridLink.IsAlternatingKnot L`) if it is presented
by a knot grid diagram `G` whose planar Gauss-code diagram `(hG.gaussCode c₀).toOrientedPDCode` is
oriented Reidemeister equivalent to an alternating oriented planar-diagram code. -/
def GridLink.IsAlternatingKnot (L : GridLink) : Prop :=
  ∃ (g : ℕ) (G : GridDiagram g) (hG : G.IsKnot) (c₀ : Fin g) (m : ℕ) (D : OrientedPDCode m),
    G.toGridLink = L ∧
      OrientedPDCode.ReidemeisterEquiv (hG.gaussCode c₀).toOrientedPDCode D ∧
      D.toPDCode.IsAlternating

/-- Definitional unfolding of `PaperLib.KnotTheory.FloerHomology.GridLink.IsAlternatingKnot`. -/
theorem GridLink.isAlternatingKnot_def (L : GridLink) :
    GridLink.IsAlternatingKnot L =
      (∃ (g : ℕ) (G : GridDiagram g) (hG : G.IsKnot) (c₀ : Fin g) (m : ℕ) (D : OrientedPDCode m),
        G.toGridLink = L ∧
          OrientedPDCode.ReidemeisterEquiv (hG.gaussCode c₀).toOrientedPDCode D ∧
          D.toPDCode.IsAlternating) := by
  rfl

/-- Equivalence characterization of
`PaperLib.KnotTheory.FloerHomology.GridLink.IsAlternatingKnot`. -/
theorem GridLink.isAlternatingKnot_iff {L : GridLink} :
    GridLink.IsAlternatingKnot L ↔
      ∃ (g : ℕ) (G : GridDiagram g) (hG : G.IsKnot) (c₀ : Fin g) (m : ℕ) (D : OrientedPDCode m),
        G.toGridLink = L ∧
          OrientedPDCode.ReidemeisterEquiv (hG.gaussCode c₀).toOrientedPDCode D ∧
          D.toPDCode.IsAlternating :=
  Iff.rfl

/-- Every alternating grid knot is a single-component grid knot. -/
theorem GridLink.IsAlternatingKnot.isKnot {L : GridLink} (h : GridLink.IsAlternatingKnot L) :
    L.IsKnot := by
  obtain ⟨_, G, hG, _, _, _, rfl, -, -⟩ := h
  exact (GridLink.isKnot_toGridLink G).mpr hG

/-- Base-column independence of `GridLink.IsAlternatingKnot`: the starting column `c₀` may always
be normalized to column `0`. -/
theorem GridLink.isAlternatingKnot_iff_column_zero {L : GridLink} :
    GridLink.IsAlternatingKnot L ↔
      ∃ (g : ℕ) (G : GridDiagram g) (hG : G.IsKnot) (m : ℕ) (D : OrientedPDCode m),
        G.toGridLink = L ∧
          OrientedPDCode.ReidemeisterEquiv
            (hG.gaussCode ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩).toOrientedPDCode D ∧
          D.toPDCode.IsAlternating := by
  constructor
  · rintro ⟨g, G, hG, c₀, m, D, hGL, hReid, hAlt⟩
    refine ⟨g, G, hG, m, D, hGL, ?_, hAlt⟩
    exact (hG.reidemeisterEquiv_toOrientedPDCode_gaussCode
      ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩ c₀).trans hReid
  · rintro ⟨g, G, hG, m, D, hGL, hReid, hAlt⟩
    exact ⟨g, G, hG, ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩, m, D, hGL, hReid, hAlt⟩

/-- The unknot `GridLink.unknot` is an alternating grid knot. -/
theorem GridLink.isAlternatingKnot_unknot : GridLink.IsAlternatingKnot GridLink.unknot := by
  refine ⟨2, GridDiagram.unknot 0, GridDiagram.isKnot_unknot 0, 0, 0,
    BasedOrientedGaussCode.empty.toOrientedPDCode, GridDiagram.toGridLink_unknot 0, ?_,
    PDCode.isAlternating_of_zero _⟩
  exact BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_of_sigma_eq
    (GridDiagram.sigma_mk_gaussCode_unknot 0 0)

/-- The `4 × 4` Hopf link `(GridDiagram.torusLink 1 1).toGridLink` is not an alternating grid knot.
-/
theorem GridLink.not_isAlternatingKnot_torusLink_one_one :
    ¬ GridLink.IsAlternatingKnot (GridDiagram.torusLink 1 1).toGridLink := by
  intro h
  have hk : (GridDiagram.torusLink 1 1).IsKnot :=
    (GridLink.isKnot_toGridLink (GridDiagram.torusLink 1 1)).mp
      (GridLink.IsAlternatingKnot.isKnot h)
  rw [GridDiagram.isKnot_def, GridDiagram.componentCount_torusLink_one_one] at hk
  omega

private lemma halfEdgeIsOver_toOrientedPDCode_visitHalfEdge' {m : ℕ}
    (D : BasedOrientedGaussCode m) (i : Fin (2 * m)) (outgoing : Bool) :
    D.toOrientedPDCode.toPDCode.halfEdgeIsOver (visitHalfEdgeEquiv m (i, outgoing)) = D.over i := by
  obtain ⟨z, hz⟩ := D.toOrientedPDCode.toPDCode.halfEdge.surjective
    (visitHalfEdgeEquiv m (i, outgoing))
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv m).surjective z
  have hcr : D.toOrientedPDCode.halfEdge (PDCode.crossingSlotEquiv m (c, s)) =
      visitHalfEdgeEquiv m (D.crossingVisit c s, D.crossingOutgoing c s) :=
    D.toOrientedPDCode_crossing c s
  have hpair : (D.crossingVisit c s, D.crossingOutgoing c s) = (i, outgoing) :=
    (visitHalfEdgeEquiv m).injective (hcr.symm.trans hz)
  have hi : D.crossingVisit c s = i := congrArg Prod.fst hpair
  rw [← hz, PDCode.halfEdgeIsOver_halfEdge_crossingSlotEquiv, D.toOrientedPDCode_isOver_crossing,
    hi]

private lemma isAlternating_toOrientedPDCode_of_alternating_over' {m : ℕ}
    (D : BasedOrientedGaussCode m)
    (hD : ∀ i : Fin (2 * m), D.over (finRotate (2 * m) i) = !D.over i) :
    D.toOrientedPDCode.toPDCode.IsAlternating := by
  rw [PDCode.isAlternating_iff]
  intro h
  obtain ⟨⟨i, outgoing⟩, rfl⟩ := (visitHalfEdgeEquiv m).surjective h
  rw [D.toOrientedPDCode_edgePair_visitHalfEdge]
  cases outgoing
  · simp only [Bool.false_eq_true, ↓reduceIte, halfEdgeIsOver_toOrientedPDCode_visitHalfEdge']
    have hprev := hD ((finRotate (2 * m)).symm i)
    rw [Equiv.apply_symm_apply] at hprev
    rw [hprev, Bool.not_not]
  · simp only [↓reduceIte, halfEdgeIsOver_toOrientedPDCode_visitHalfEdge']
    exact hD i

private lemma alternating_over_gaussCode_torusLink_one_two' :
    ∀ i : Fin (2 * (GridDiagram.torusLink 1 2).crossings.card),
      (GridDiagram.isKnot_torusLink_one_two.gaussCode 0).over
        (finRotate (2 * (GridDiagram.torusLink 1 2).crossings.card) i) =
      !(GridDiagram.isKnot_torusLink_one_two.gaussCode 0).over i := by
  let G := GridDiagram.torusLink 1 2
  let hG := GridDiagram.isKnot_torusLink_one_two
  have hcard : G.crossings.card = 3 := GridDiagram.card_crossings_torusLink_one_two
  have h2card : 2 * G.crossings.card = 6 := by omega
  let p1 : G.crossings := ⟨(2, 1), by rw [GridDiagram.crossings_torusLink_one_two]; decide⟩
  let p2 : G.crossings := ⟨(3, 2), by rw [GridDiagram.crossings_torusLink_one_two]; decide⟩
  let p3 : G.crossings := ⟨(1, 3), by rw [GridDiagram.crossings_torusLink_one_two]; decide⟩
  let toPass : Fin 6 → G.crossings × Bool
    | ⟨0, _⟩ => (p1, true)
    | ⟨1, _⟩ => (p2, false)
    | ⟨2, _⟩ => (p3, true)
    | ⟨3, _⟩ => (p1, false)
    | ⟨4, _⟩ => (p2, true)
    | ⟨5, _⟩ => (p3, false)
  have htrav : ∀ c : Fin 5, hG.traversalIndex 0 c =
      match c with
      | ⟨0, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨4, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨3, _⟩ => 4 := by
    intro c
    have hperm : G.componentPerm = (finRotate 5 ^ 3)⁻¹ :=
      GridDiagram.componentPerm_torusLink 1 2
    fin_cases c <;>
      · refine (hG.traversalIndex_eq_iff (by decide)).mpr ?_
        rw [hperm]
        decide
  have hfst : ∀ k : Fin 6, (ofLex (hG.visitTime 0 (toPass k))).1 =
      match k with
      | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 8 | ⟨5, _⟩ => 9 := by
    intro k
    fin_cases k <;>
      simp [toPass, p1, p2, p3, GridDiagram.IsKnot.visitTime_true,
        GridDiagram.IsKnot.visitTime_false, htrav, Equiv.Perm.one_def]
  have hstrict6 : StrictMono fun k : Fin 6 ↦ hG.visitTime 0 (toPass k) := by
    intro a b hab
    rw [Prod.Lex.lt_iff]
    left
    rw [hfst a, hfst b]
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hinj6 : Function.Injective toPass := fun a b h ↦
    hstrict6.injective (congrArg (hG.visitTime 0) h)
  have hcard_prod : Fintype.card (G.crossings × Bool) = 6 := by
    rw [Fintype.card_prod, Fintype.card_coe, hcard, Fintype.card_bool]
  have hbij6 : Function.Bijective toPass :=
    (Fintype.bijective_iff_injective_and_card toPass).mpr
      ⟨hinj6, by rw [Fintype.card_fin, hcard_prod]⟩
  let ψ : Fin (2 * G.crossings.card) ≃ G.crossings × Bool :=
    (finCongr h2card).trans (Equiv.ofBijective toPass hbij6)
  have hψ_strict : StrictMono fun j ↦ hG.visitTime 0 (ψ j) := fun a b hab ↦
    hstrict6 (Fin.cast_strictMono h2card hab)
  have hve_eq : hG.visitEquiv 0 = ψ := by
    have hrange : Set.range (hG.visitTime 0 ∘ hG.visitEquiv 0) =
        Set.range (hG.visitTime 0 ∘ ψ) := by
      rw [(hG.visitEquiv 0).surjective.range_comp, ψ.surjective.range_comp]
    have hfun := ((hG.strictMono_visitTime_visitEquiv 0).range_inj_of_wellFoundedLT hψ_strict).1
      hrange
    exact Equiv.ext fun j ↦ hG.visitTime_injective 0 (congrFun hfun j)
  intro i
  rw [GridDiagram.IsKnot.gaussCode_over, GridDiagram.IsKnot.gaussCode_over, hve_eq]
  have hrot : Fin.cast h2card (finRotate (2 * G.crossings.card) i) =
      finRotate 6 (Fin.cast h2card i) := by
    apply Fin.ext
    rw [Fin.val_cast, ← pow_one (finRotate _), ← pow_one (finRotate 6),
      Fin.coe_finRotate_pow, Fin.coe_finRotate_pow, Fin.val_cast]
    exact congrArg ((i.val + 1) % ·) h2card
  change (toPass (Fin.cast h2card (finRotate (2 * G.crossings.card) i))).2 =
    !(toPass (Fin.cast h2card i)).2
  rw [hrot]
  generalize Fin.cast h2card i = k
  fin_cases k <;> decide

/-- The `5 × 5` trefoil grid knot `(GridDiagram.torusLink 1 2).toGridLink` is an alternating grid
knot: its canonical Gauss code alternates over/under directly along the traversal. -/
theorem GridLink.isAlternatingKnot_torusLink_one_two :
    GridLink.IsAlternatingKnot (GridDiagram.torusLink 1 2).toGridLink :=
  ⟨5, GridDiagram.torusLink 1 2, GridDiagram.isKnot_torusLink_one_two, 0,
    (GridDiagram.torusLink 1 2).crossings.card,
    (GridDiagram.isKnot_torusLink_one_two.gaussCode 0).toOrientedPDCode, rfl,
    OrientedPDCode.ReidemeisterEquiv.refl _,
    isAlternating_toOrientedPDCode_of_alternating_over' _
      alternating_over_gaussCode_torusLink_one_two'⟩

/-- The **alternation number** (`GridLink.alternationNumber L`) of a grid link `L`: the minimum
extended Gordian distance from `L` to an alternating grid knot. -/
noncomputable def GridLink.alternationNumber (L : GridLink) : ℕ∞ :=
  ⨅ (A : GridLink) (_hA : GridLink.IsAlternatingKnot A), GridLink.gordianEdist L A

/-- Definitional unfolding of `PaperLib.KnotTheory.FloerHomology.GridLink.alternationNumber`. -/
theorem GridLink.alternationNumber_def (L : GridLink) :
    GridLink.alternationNumber L =
      ⨅ (A : GridLink) (_hA : GridLink.IsAlternatingKnot A), GridLink.gordianEdist L A := by
  rfl

/-- `GridLink.alternationNumber L` is bounded above by the Gordian distance from `L` to any
alternating grid knot `A`. -/
theorem GridLink.alternationNumber_le_of_isAlternatingKnot {L A : GridLink}
    (hA : GridLink.IsAlternatingKnot A) :
    GridLink.alternationNumber L ≤ GridLink.gordianEdist L A :=
  iInf_le_of_le A (iInf_le_of_le hA le_rfl)

/-- Every alternating grid knot has alternation number `0`. -/
theorem GridLink.IsAlternatingKnot.alternationNumber_eq_zero {L : GridLink}
    (hL : GridLink.IsAlternatingKnot L) :
    GridLink.alternationNumber L = 0 :=
  le_antisymm ((GridLink.alternationNumber_le_of_isAlternatingKnot hL).trans_eq
    (GridLink.gordianEdist_self L)) bot_le

/-- The alternation number of any grid link is at most its unknotting number, since the unknot is
alternating. -/
theorem GridLink.alternationNumber_le_unknottingNumber (L : GridLink) :
    GridLink.alternationNumber L ≤ L.unknottingNumber := by
  rw [← GridLink.gordianEdist_unknot_right]
  exact GridLink.alternationNumber_le_of_isAlternatingKnot GridLink.isAlternatingKnot_unknot

/-- Every grid knot has finite alternation number (`GridLink.alternationNumber L ≠ ⊤`). -/
theorem GridLink.IsKnot.alternationNumber_ne_top {L : GridLink} (hL : L.IsKnot) :
    GridLink.alternationNumber L ≠ ⊤ :=
  ne_top_of_le_ne_top hL.unknottingNumber_ne_top (GridLink.alternationNumber_le_unknottingNumber L)

/-- Every non-knot grid link has infinite alternation number (`GridLink.alternationNumber L = ⊤`),
because crossing changes preserve component count and every alternating knot has `1` component. -/
theorem GridLink.alternationNumber_eq_top_of_not_isKnot {L : GridLink} (hL : ¬ L.IsKnot) :
    GridLink.alternationNumber L = ⊤ := by
  rw [GridLink.alternationNumber_def, eq_top_iff]
  refine le_iInf₂ fun A hA ↦ ?_
  rw [GridLink.gordianEdist_eq_top_of_not_isKnot_of_isKnot hL
    (GridLink.IsAlternatingKnot.isKnot hA)]

/-- Exact finiteness criterion for `GridLink.alternationNumber`: `GridLink.alternationNumber L ≠ ⊤`
holds if and only if `L` is a knot (`L.IsKnot`). -/
theorem GridLink.alternationNumber_ne_top_iff {L : GridLink} :
    GridLink.alternationNumber L ≠ ⊤ ↔ L.IsKnot :=
  ⟨fun hne ↦ by_contra fun hnot ↦ hne (GridLink.alternationNumber_eq_top_of_not_isKnot hnot),
    fun hL ↦ GridLink.IsKnot.alternationNumber_ne_top hL⟩

/-- Exact infinity criterion for `GridLink.alternationNumber`: `GridLink.alternationNumber L = ⊤`
holds if and only if `¬ L.IsKnot`. -/
@[simp]
theorem GridLink.alternationNumber_eq_top_iff {L : GridLink} :
    GridLink.alternationNumber L = ⊤ ↔ ¬ L.IsKnot := by
  rw [← not_iff_not, ← ne_eq, GridLink.alternationNumber_ne_top_iff, not_not]

/-- For every grid knot `L`, the infimum defining `GridLink.alternationNumber L` is attained by
some alternating grid knot `A`. -/
theorem GridLink.IsKnot.exists_isAlternatingKnot_gordianEdist_eq_alternationNumber
    {L : GridLink} (hL : L.IsKnot) :
    ∃ A : GridLink,
      GridLink.IsAlternatingKnot A ∧ GridLink.gordianEdist L A = GridLink.alternationNumber L := by
  let S : Set ℕ :=
    {d : ℕ | ∃ A : GridLink,
      GridLink.IsAlternatingKnot A ∧ GridLink.gordianEdist L A = (d : ℕ∞)}
  have hSne : S.Nonempty := by
    refine ⟨L.unknottingNumber.toNat, GridLink.unknot, GridLink.isAlternatingKnot_unknot, ?_⟩
    rw [GridLink.gordianEdist_unknot_right, ENat.natCast_toNat hL.unknottingNumber_ne_top]
  obtain ⟨A, hA, hAd⟩ := Nat.sInf_mem hSne
  refine ⟨A, hA, le_antisymm ?_ (GridLink.alternationNumber_le_of_isAlternatingKnot hA)⟩
  rw [hAd, GridLink.alternationNumber_def]
  refine le_iInf₂ fun B hB ↦ ?_
  have hBne : GridLink.gordianEdist L B ≠ ⊤ :=
    hL.gordianEdist_ne_top (GridLink.IsAlternatingKnot.isKnot hB)
  have hBmem : (GridLink.gordianEdist L B).toNat ∈ S :=
    ⟨B, hB, (ENat.natCast_toNat hBne).symm⟩
  calc ((sInf S : ℕ) : ℕ∞)
      ≤ (((GridLink.gordianEdist L B).toNat : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.sInf_le hBmem)
    _ = GridLink.gordianEdist L B := ENat.natCast_toNat hBne

/-- The unknot has alternation number `0`. -/
@[simp]
theorem GridLink.alternationNumber_unknot : GridLink.alternationNumber GridLink.unknot = 0 :=
  GridLink.IsAlternatingKnot.alternationNumber_eq_zero GridLink.isAlternatingKnot_unknot

/-- The `5 × 5` trefoil grid knot `(GridDiagram.torusLink 1 2).toGridLink` has alternation number
`0`. -/
@[simp]
theorem GridLink.alternationNumber_torusLink_one_two :
    GridLink.alternationNumber (GridDiagram.torusLink 1 2).toGridLink = 0 :=
  GridLink.IsAlternatingKnot.alternationNumber_eq_zero GridLink.isAlternatingKnot_torusLink_one_two

/-- **Sharpness of `L.IsKnot` for finite alternation number**: the two-component Hopf link
`(GridDiagram.torusLink 1 1).toGridLink` has `alternationNumber = ⊤`. -/
@[simp]
theorem GridLink.alternationNumber_torusLink_one_one :
    GridLink.alternationNumber (GridDiagram.torusLink 1 1).toGridLink = ⊤ := by
  refine GridLink.alternationNumber_eq_top_of_not_isKnot fun hk ↦ ?_
  have hk' := (GridLink.isKnot_toGridLink (GridDiagram.torusLink 1 1)).mp hk
  rw [GridDiagram.isKnot_def, GridDiagram.componentCount_torusLink_one_one] at hk'
  omega

end AlternatingGridKnot

/-! ### Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples -/

section BaseCasesAndSharpness

/-- **Base-case (under standard Lean axioms) witness 1 (unknot)**: for every `n : ℕ` and every field
`K` of characteristic two, `GridLink.unknot` is alternating with `alternationNumber = 0` and
`torsionOrder K = 0 ≤ 1`, and every standard unknot grid `GridDiagram.unknot n` is homologically
`δ`-thin at every blocked column `i`. -/
private theorem unknot_alternating_thin_base_witness (n : ℕ) (i : Fin (n + 2))
    (K : Type*) [Field K] [CharP K 2] :
    GridLink.IsAlternatingKnot GridLink.unknot ∧
      (GridDiagram.isKnot_unknot n).IsHomologicallyThin K i ∧
      GridLink.isKnot_unknot.torsionOrder K = 0 ∧
      GridLink.alternationNumber GridLink.unknot = 0 :=
  ⟨GridLink.isAlternatingKnot_unknot,
    (GridDiagram.IsKnot.isHomologicallyThin_iff (GridDiagram.isKnot_unknot n) K K i 0).mpr
      (GridDiagram.IsKnot.isHomologicallyThin_unknot n K),
    GridLink.IsKnot.torsionOrder_unknot K,
    GridLink.alternationNumber_unknot⟩

/-- **Base-case (under standard Lean axioms) witness 2 (`5 × 5` trefoil knot)**: over every field
`K` of characteristic two, `(GridDiagram.torusLink 1 2).toGridLink` is a nontrivial alternating knot
satisfying `torsionOrder K = 1 ≤ 1`, `unknottingNumber = 1`, and `alternationNumber = 0`, achieving
exact equality `0 = 1 - 1` in Zhuang's alternation-number bound. -/
private theorem trefoil_alternating_torsion_sharpness_witness (K : Type*) [Field K] [CharP K 2] :
    GridLink.IsAlternatingKnot (GridDiagram.torusLink 1 2).toGridLink ∧
      GridDiagram.isKnot_torusLink_one_two.torsionOrder K = 1 ∧
      (GridDiagram.torusLink 1 2).toGridLink.unknottingNumber = 1 ∧
      GridLink.alternationNumber (GridDiagram.torusLink 1 2).toGridLink = 0 :=
  ⟨GridLink.isAlternatingKnot_torusLink_one_two,
    GridDiagram.IsKnot.torsionOrder_torusLink_one_two K,
    GridLink.unknottingNumber_toGridLink_torusLink_one_two,
    GridLink.alternationNumber_torusLink_one_two⟩

/-- **Sharpness counterexample 1 (dropping `MovesTo` between `G` and the alternating witness
`G₀`)**: `GridDiagram.unknot 0` has an alternating Gauss code and `torsionOrder K = 0`, whereas
`GridDiagram.torusLink 1 2` is not grid-move equivalent to `GridDiagram.unknot 0` and has strictly
larger torsion order `1 ≠ 0`. -/
theorem alternating_torsion_sharpness_drop_movesTo (K : Type*) [Field K] [CharP K 2] :
    ¬ (GridDiagram.torusLink 1 2).MovesTo (GridDiagram.unknot 0) ∧
      (GridDiagram.isKnot_unknot 0).torsionOrder K = 0 ∧
      GridDiagram.isKnot_torusLink_one_two.torsionOrder K = 1 := by
  have h0 : (GridDiagram.isKnot_unknot 0).torsionOrder K = 0 :=
    GridDiagram.IsKnot.torsionOrder_unknot K _
  have h1 : GridDiagram.isKnot_torusLink_one_two.torsionOrder K = 1 :=
    GridDiagram.IsKnot.torsionOrder_torusLink_one_two K
  refine ⟨fun hm ↦ ?_, h0, h1⟩
  have heq := GridDiagram.isKnot_torusLink_one_two.torsionOrder_eq_of_movesTo K
    (GridDiagram.isKnot_unknot 0) hm
  omega

/-- Model bigraded Poincaré series of simply blocked knot Floer homology for the non-alternating
`(3, 4)` torus knot (`8₁₉`): rank `1` in bidegrees `(0, 3)`, `(-1, 2)`, `(-2, 0)`, `(-3, -2)`, and
`(-4, -3)`. -/
noncomputable def threeFourTorusKnotSeries : Bigraded.Series :=
  AddMonoidAlgebra.single (0, 3) 1 + AddMonoidAlgebra.single (-1, 2) 1 +
    AddMonoidAlgebra.single (-2, 0) 1 + AddMonoidAlgebra.single (-3, -2) 1 +
    AddMonoidAlgebra.single (-4, -3) 1

/-- Definitional unfolding of `PaperLib.KnotTheory.FloerHomology.threeFourTorusKnotSeries`. -/
theorem threeFourTorusKnotSeries_def :
    threeFourTorusKnotSeries =
      AddMonoidAlgebra.single (0, 3) 1 + AddMonoidAlgebra.single (-1, 2) 1 +
        AddMonoidAlgebra.single (-2, 0) 1 + AddMonoidAlgebra.single (-3, -2) 1 +
        AddMonoidAlgebra.single (-4, -3) 1 := by
  rfl

/-- `threeFourTorusKnotSeries` has maximal Alexander degree `3` (matching the Seifert genus of the
`(3, 4)` torus knot) and top Alexander dimension `1` (matching fiberedness). -/
theorem maxAlexanderDegree_and_topDim_threeFourTorusKnotSeries :
    Bigraded.maxAlexanderDegree threeFourTorusKnotSeries = (3 : ℤ) ∧
      Bigraded.topAlexanderDim threeFourTorusKnotSeries = 1 ∧
      Bigraded.totalDim threeFourTorusKnotSeries = 5 := by
  have hmax : Bigraded.maxAlexanderDegree threeFourTorusKnotSeries = (3 : ℤ) := by
    rw [Bigraded.maxAlexanderDegree_eq_coe_iff]
    refine ⟨?_, fun b hb ↦ ?_⟩
    · simp [threeFourTorusKnotSeries]
    · simp only [threeFourTorusKnotSeries, Bigraded.alexanderDim_add, Bigraded.alexanderDim_single]
      split_ifs <;> omega
  refine ⟨hmax, ?_, ?_⟩
  · rw [Bigraded.topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq hmax]
    simp [threeFourTorusKnotSeries]
  · simp [threeFourTorusKnotSeries, map_add]

/-- **Sharpness counterexample 2a (dropping `IsAlternating` on bigraded `G-hat` series)**:
`threeFourTorusKnotSeries` fails diagonal support, since `(0, 3)` has `m - a = -3` while `(-2, 0)`
has `m - a = -2 ≠ -3`. -/
theorem not_diagonal_support_threeFourTorusKnotSeries :
    ¬ ∃ c : ℤ, ∀ g ∈ threeFourTorusKnotSeries.coeff.support, g.1 - g.2 = c := by
  rintro ⟨c, hc⟩
  have h03 : ((0 : ℤ), (3 : ℤ)) ∈ threeFourTorusKnotSeries.coeff.support := by
    rw [Finsupp.mem_support_iff]
    simp [threeFourTorusKnotSeries]
  have h20 : ((-2 : ℤ), (0 : ℤ)) ∈ threeFourTorusKnotSeries.coeff.support := by
    rw [Finsupp.mem_support_iff]
    simp [threeFourTorusKnotSeries]
  have hc1 := hc (0, 3) h03
  have hc2 := hc (-2, 0) h20
  dsimp at hc1 hc2
  omega

/-- **Sharpness counterexample 2b (higher-order `X^2`-torsion module failing `torsionOrder ≤ 1`)**:
the rank-one `K[X]`-module `K[X] × K[X] / (X^2)` (modeling `HFK⁻` of a non-alternating homologically
thick knot such as `T_{3, 4}`) has polynomial torsion order `2 > 1`. -/
theorem polyTorsionOrder_thick_model (K : Type*) [Field K] :
    Module.polyTorsionOrder K
      (Polynomial K × (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2})) = 2 := by
  rw [Module.polyTorsionOrder_prod (Module.hasBoundedXPowTorsion_self K)
      (Module.hasBoundedXPowTorsion_quotient_span_X_pow K 2),
    Module.polyTorsionOrder_self, Module.polyTorsionOrder_quotient_span_X_pow, Nat.zero_max]

/-- **Sharpness counterexample 3 (necessity of planar grid-Gauss-code realization alongside
`PDCode.IsAlternating`)**: `OrientedPDCode.toroidalGridLink` is alternating and reduced as an
abstract `PDCode`, yet is non-planar (`faceCount = 4 ≠ 6`), showing that `PDCode.IsAlternating`
without Reidemeister equivalence to a planar grid Gauss code admits virtual non-planar objects. -/
theorem toroidalGridLink_alternating_nonplanar_sharpness :
    OrientedPDCode.toroidalGridLink.toPDCode.IsAlternating ∧
      OrientedPDCode.toroidalGridLink.toPDCode.IsReduced ∧
      ¬ OrientedPDCode.toroidalGridLink.toPDCode.IsPlanar :=
  ⟨OrientedPDCode.isAlternating_toroidalGridLink,
    OrientedPDCode.isReduced_toroidalGridLink,
    OrientedPDCode.not_isPlanar_toroidalGridLink⟩

end BaseCasesAndSharpness

/-! ### Part 2: Canonical `megatheorem` pillar -/

section Megatheorem

/-- **Ozsváth–Szabó Alternating-Knot Homological Thinness Theorem (2003)** (proved for Heegaard
Floer knot homology via the oriented skein exact triangle, Kauffman states, and knot signature by
Ozsváth and Szabó, *Geom. Topol.* 7 (2003), 225–254, Theorem 1.3; identified with simply blocked
grid homology via Manolescu–Ozsváth–Szabó–Thurston, *Geom. Topol.* 11 (2007), 2339–2412,
Theorem 1.2, and Ozsváth–Stipsicz–Szabó, *Grid Homology for Knots and Links*, AMS 2015,
Theorem 10.2.1): if a knot grid diagram `G` is related by grid moves (`G.MovesTo G₀`) to a knot
grid diagram `G₀` whose planar Gauss-code diagram `(hG₀.gaussCode c₀).toOrientedPDCode` is
oriented Reidemeister equivalent to an alternating oriented planar-diagram code `D`, then `G` is
homologically `δ`-thin (`hG.IsHomologicallyThin R i`) for every blocked column `i` and every field
`R` of characteristic `2`. -/
megatheorem ozsvathSzabo_alternating_isHomologicallyThin
    {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {g : ℕ} (G₀ : GridDiagram g) (hG₀ : G₀.IsKnot) (c₀ : Fin g)
    {m : ℕ} (D : OrientedPDCode m)
    (hMoves : G.MovesTo G₀)
    (hReid : OrientedPDCode.ReidemeisterEquiv (hG₀.gaussCode c₀).toOrientedPDCode D)
    (hAlt : D.toPDCode.IsAlternating) :
    hG.IsHomologicallyThin R i

example (R : Type*) [Field R] [CharP R 2] (i : Fin 5) :
    GridDiagram.isKnot_torusLink_one_two.IsHomologicallyThin R i :=
  ozsvathSzabo_alternating_isHomologicallyThin GridDiagram.isKnot_torusLink_one_two i R
    (GridDiagram.torusLink 1 2) GridDiagram.isKnot_torusLink_one_two 0
    (GridDiagram.isKnot_torusLink_one_two.gaussCode 0).toOrientedPDCode
    ((GridDiagram.torusLink 1 2).toGridLink_eq_iff_movesTo.mp rfl)
    (OrientedPDCode.ReidemeisterEquiv.refl _)
    (isAlternating_toOrientedPDCode_of_alternating_over' _
      alternating_over_gaussCode_torusLink_one_two')

example :
    let G := GridDiagram.relabelColumns (finRotate 5) (GridDiagram.torusLink 1 2)
    have hMoves : G.MovesTo (GridDiagram.torusLink 1 2) :=
      (GridDiagram.IsMove.cyclicColumns (Or.inr rfl)).movesTo
    have hG : G.IsKnot := by
      rw [← GridLink.isKnot_toGridLink, G.toGridLink_eq_iff_movesTo.mpr hMoves,
        GridLink.isKnot_toGridLink]
      exact GridDiagram.isKnot_torusLink_one_two
    hG.IsHomologicallyThin (ULift.{1} (ZMod 2)) 0 := by
  intro G hMoves hG
  exact ozsvathSzabo_alternating_isHomologicallyThin hG 0 (ULift.{1} (ZMod 2))
    (GridDiagram.torusLink 1 2) GridDiagram.isKnot_torusLink_one_two 0
    (GridDiagram.isKnot_torusLink_one_two.gaussCode 0).toOrientedPDCode
    hMoves
    (OrientedPDCode.ReidemeisterEquiv.refl _)
    (isAlternating_toOrientedPDCode_of_alternating_over' _
      alternating_over_gaussCode_torusLink_one_two')

end Megatheorem

/-! ### Part 3: `@[megatheorem_corollary]` consequences for torsion order and alternation number -/

section Corollaries

/-- **Universe-polymorphic alternating-knot homological thinness on grid diagrams**: every knot grid
diagram `G` whose grid link `G.toGridLink` is an alternating knot is homologically `δ`-thin at every
blocked column `i` over every field `K` of characteristic two (in any universe). -/
@[megatheorem_corollary]
theorem GridDiagram.IsKnot.isHomologicallyThin_of_isAlternatingKnot
    {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2] (i : Fin n)
    (hAlt : GridLink.IsAlternatingKnot G.toGridLink) :
    hG.IsHomologicallyThin K i := by
  obtain ⟨g, G₀, hG₀, c₀, m, D, hGL, hReid, hDAlt⟩ := hAlt
  have hMoves : G.MovesTo G₀ := (G.toGridLink_eq_iff_movesTo).mp hGL.symm
  exact ozsvathSzabo_alternating_isHomologicallyThin hG i K G₀ hG₀ c₀ D hMoves hReid hDAlt

/-- **Alternating-knot homological thinness at the `GridLink` level**: every alternating grid knot
is homologically `δ`-thin over every field `K` of characteristic two. -/
@[megatheorem_corollary]
theorem GridLink.IsAlternatingKnot.isHomologicallyThin
    {L : GridLink} (hL : GridLink.IsAlternatingKnot L) (K : Type*) [Field K] [CharP K 2] :
    (GridLink.IsAlternatingKnot.isKnot hL).IsHomologicallyThin K := by
  obtain ⟨g, G, hG, c₀, m, D, rfl, hReid, hAlt⟩ := hL
  exact (GridDiagram.IsKnot.isHomologicallyThin_of_isAlternatingKnot hG K c₀
    ⟨g, G, hG, c₀, m, D, rfl, hReid, hAlt⟩).toGridLink

/-- **Alternating-knot torsion-order bound (`t_K(G) ≤ 1`)**: every knot grid diagram presenting an
alternating grid knot has polynomial torsion order at most `1` over every field `K` of
characteristic two. -/
@[megatheorem_corollary]
theorem GridDiagram.IsKnot.torsionOrder_le_one_of_isAlternatingKnot
    {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2]
    (hAlt : GridLink.IsAlternatingKnot G.toGridLink) :
    hG.torsionOrder K ≤ 1 :=
  (GridDiagram.IsKnot.isHomologicallyThin_of_isAlternatingKnot hG K
    ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩ hAlt).torsionOrder_le_one

/-- **Alternating-knot torsion-order bound at the `GridLink` level (`t_K(L) ≤ 1`)**. -/
@[megatheorem_corollary]
theorem GridLink.IsAlternatingKnot.torsionOrder_le_one
    {L : GridLink} (hL : GridLink.IsAlternatingKnot L) (K : Type*) [Field K] [CharP K 2] :
    (GridLink.IsAlternatingKnot.isKnot hL).torsionOrder K ≤ 1 :=
  (GridLink.IsAlternatingKnot.isHomologicallyThin hL K).torsionOrder_le_one

/-- **Ozsváth–Szabó `GH⁻` decomposition for alternating knots**: for every knot grid diagram `G`
presenting an alternating grid knot and every field `K` of characteristic two,
`GH⁻(G; K) ≃ₗ[K[X]] K[X] × (K[X] / (X))^k` for some `k : ℕ`. -/
@[megatheorem_corollary]
theorem GridDiagram.IsKnot.exists_unblockedHomology_equiv_quotient_X_of_isAlternatingKnot
    {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2]
    (hAlt : GridLink.IsAlternatingKnot G.toGridLink) :
    let _ := hG.unblockedHomologyModule K
    ∃ k : ℕ, Nonempty (G.unblockedHomology K ≃ₗ[Polynomial K]
      Polynomial K × (Fin k → Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K)})) :=
  (GridDiagram.IsKnot.isHomologicallyThin_of_isAlternatingKnot hG K
    ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩ hAlt).exists_unblockedHomology_equiv_quotient_X

section SmoothAlternatingUnknotDetection

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- **Exact torsion order `1` for nontrivial alternating knots**: if `G` presents a smooth knot
`K : S¹ → S³` not smoothly ambient isotopic to `TauCeti.unknot` and `G.toGridLink` is alternating,
then `hG.torsionOrder R = 1` over every field `R` of characteristic two. -/
@[megatheorem_corollary]
theorem torsionOrder_eq_one_of_isAlternatingKnot_of_not_unknot
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) (hAlt : GridLink.IsAlternatingKnot G.toGridLink)
    (hK : ¬ SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    hG.torsionOrder R = 1 :=
  torsionOrder_eq_one_of_le_one_of_not_smoothAmbientIsotopic_unknot R hGK
    (GridDiagram.IsKnot.torsionOrder_le_one_of_isAlternatingKnot hG R hAlt) hK

end SmoothAlternatingUnknotDetection

/-- **Zhuang's alternation-number lower bound in `ℕ∞`**: for every grid knot `L` and every field
`K` of characteristic two, `((hL.torsionOrder K - 1 : ℕ) : ℕ∞) ≤ GridLink.alternationNumber L`. -/
@[megatheorem_corollary]
theorem GridLink.IsKnot.torsionOrder_sub_one_le_alternationNumber
    {L : GridLink} (hL : L.IsKnot) (K : Type*) [Field K] [CharP K 2] :
    ((hL.torsionOrder K - 1 : ℕ) : ℕ∞) ≤ GridLink.alternationNumber L := by
  rw [GridLink.alternationNumber_def]
  refine le_iInf₂ fun A hA ↦ ?_
  have hdist := hL.abs_torsionOrder_sub_le_gordianEdist (GridLink.IsAlternatingKnot.isKnot hA) K
  have hA1 : (GridLink.IsAlternatingKnot.isKnot hA).torsionOrder K ≤ 1 :=
    GridLink.IsAlternatingKnot.torsionOrder_le_one hA K
  have hnat : hL.torsionOrder K - 1 ≤
      ((hL.torsionOrder K : ℤ) -
        ((GridLink.IsAlternatingKnot.isKnot hA).torsionOrder K : ℤ)).natAbs := by
    omega
  exact (Nat.cast_le.mpr hnat).trans hdist

/-- **Zhuang's alternation-number lower bound in `ℕ`**: for every grid knot `L` and every field `K`
of characteristic two, `hL.torsionOrder K - 1 ≤ (GridLink.alternationNumber L).toNat`. -/
@[megatheorem_corollary]
theorem GridLink.IsKnot.torsionOrder_sub_one_le_alternationNumber_toNat
    {L : GridLink} (hL : L.IsKnot) (K : Type*) [Field K] [CharP K 2] :
    hL.torsionOrder K - 1 ≤ (GridLink.alternationNumber L).toNat := by
  have h := GridLink.IsKnot.torsionOrder_sub_one_le_alternationNumber hL K
  rwa [← ENat.natCast_toNat (GridLink.IsKnot.alternationNumber_ne_top hL), Nat.cast_le] at h

/-- **Zhuang's alternation-number lower bound in `ℤ` (untruncated subtraction `t(K) - 1`)**: for
every grid knot `L` and every field `K` of characteristic two,
`(hL.torsionOrder K : ℤ) - 1 ≤ ((GridLink.alternationNumber L).toNat : ℤ)`. -/
@[megatheorem_corollary]
theorem GridLink.IsKnot.torsionOrder_sub_one_le_alternationNumber_int
    {L : GridLink} (hL : L.IsKnot) (K : Type*) [Field K] [CharP K 2] :
    (hL.torsionOrder K : ℤ) - 1 ≤ ((GridLink.alternationNumber L).toNat : ℤ) := by
  have h := GridLink.IsKnot.torsionOrder_sub_one_le_alternationNumber_toNat hL K
  omega

end Corollaries

end PaperLib.KnotTheory.FloerHomology
