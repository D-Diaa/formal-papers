/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.QuasiAlgClosed
public import TauCeti.Algebra.CentralSimple.Index
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic

import PaperLib.FieldTheory.IsAlgClosed.QuasiAlgClosed
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Algebra.BrauerGroup.Quaternion
import TauCeti.Algebra.CentralSimple.FiniteGalois
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.CrossedProduct.Comparison
import TauCeti.Algebra.Subalgebra.Center
import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
import TauCeti.FieldTheory.GaloisCohomology.KummerCoeffProP
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Brauer Group Vanishing, Tsen–Wedderburn, Reduced Norm Surjectivity, and Cohomological Dimension

Building on `Field.IsC1` (`PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.QuasiAlgClosed`) and
`TauCeti.Algebra.reducedNorm` (`PaperLib.Algebra.CentralSimple.ReducedCharpoly`), this module
develops the Galois-cohomological, Brauer-group, division-algebra, and reduced-norm consequences
of the $C_1$ property, proved unconditionally under standard Lean axioms:

1. **Norm surjectivity and polynomial Tsen theorem**: `Algebra.norm`, `TauCeti.Algebra.normUnits`,
   and `TauCeti.normGroup K L = ⊤` for arbitrary finite field extensions `L / K` of a $C_1$ field
   (without separability hypotheses), together with the polynomial Tsen theorem over `k[X]`.
2. **Degree-two Galois cohomology vanishing**: `H²(Gal(L/K), Lˣ) = 0` for every finite or profinite
   Galois extension `L / K` of a $C_1$ field `K`, hence `H²(G_K, (Kˢ)ˣ) = 0` in both the explicit
   model and Mathlib's `continuousCohomology`.
3. **Tsen–Wedderburn and Brauer vanishing**: every finite-dimensional central simple algebra over a
   $C_1$ field splits over `K`, has Schur index `1`, and is isomorphic to `M_n(K)`; `BrauerGroup K`
   is trivial in all universes; every finite-dimensional central division `K`-algebra is canonically
   isomorphic to `K` (`PaperLib.Field.IsC1.baseFieldAlgEquiv`); and every finite-dimensional
   division `K`-algebra (not assumed central) is commutative
   (`PaperLib.Field.IsC1.isMulCommutative_of_divisionRing`).
4. **Reduced-norm polynomiality and $C_1$ surjectivity**: in any `K`-basis, the reduced norm
   `TauCeti.Algebra.reducedNorm K A` is a homogeneous polynomial of degree `TauCeti.Algebra.deg K A`
   (`PaperLib.Algebra.exists_homogeneous_mvPolynomial_reducedNorm`), and over a $C_1$ field both
   `reducedNorm` and `reducedNormUnits` are surjective (contrasted with Hamilton's quaternions
   `ℍ[ℝ]`).
5. **Serre's theorem on cohomological dimension**: `cd_ℓ(G_K) ≤ 1` for every prime `ℓ` invertible
   in a $C_1$ field `K`, hence `cd(G_K) ≤ 1` in characteristic zero and for `RatFunc k` over any
   algebraically closed field `k` of characteristic zero.

## Main definitions

* `PaperLib.Field.IsC1.baseFieldAlgEquiv`: canonical `K`-algebra equivalence `D ≃ₐ[K] K` for a
  finite-dimensional central division algebra `D` over a $C_1$ field `K`.

## Main results

* `PaperLib.Field.IsC1.surjective_norm`, `PaperLib.Field.IsC1.surjective_normUnits`,
  `PaperLib.Field.IsC1.normGroup_eq_top`,
  `PaperLib.Polynomial.exists_ne_zero_eval_eq_zero_of_isHomogeneous`: norm surjectivity and the
  polynomial Tsen theorem.
* `PaperLib.Field.IsC1.subsingleton_H2_additive_units_of_isCyclic`,
  `PaperLib.Field.IsC1.subsingleton_H2_additive_units_of_isPGroup`,
  `PaperLib.Field.IsC1.subsingleton_H2_additive_units_of_finiteDimensional`,
  `PaperLib.Field.IsC1.subsingleton_H2_additive_units`,
  `PaperLib.Field.IsC1.subsingleton_H2_unitsCoeff`,
  `PaperLib.Field.IsC1.isZero_continuousCohomology_two_unitsCoeff`: degree-two Galois cohomology
  vanishing.
* `PaperLib.Field.IsC1.isSplittingField_self`, `PaperLib.Field.IsC1.subsingleton_brauerGroup`,
  `PaperLib.Field.IsC1.nonempty_algEquiv_baseField`,
  `PaperLib.Algebra.deg_eq_one_of_isC1_of_divisionRing`,
  `PaperLib.Field.IsC1.finrank_eq_one_of_centralDivisionRing`,
  `PaperLib.Field.IsC1.algebraMap_surjective_of_centralDivisionRing`,
  `PaperLib.Field.IsC1.center_eq_top_of_divisionRing`,
  `PaperLib.Field.IsC1.subring_center_eq_top_of_divisionRing`,
  `PaperLib.Field.IsC1.mul_comm_of_divisionRing`,
  `PaperLib.Field.IsC1.isMulCommutative_of_divisionRing`,
  `PaperLib.IsSimpleRing.exists_algEquiv_matrix_of_isC1`,
  `PaperLib.Algebra.index_eq_one_of_isC1`, `PaperLib.CSA.isBrauerTrivial`,
  `PaperLib.IsAlgClosed.subsingleton_brauerGroup_ratFunc`,
  `PaperLib.IsAlgClosed.subsingleton_brauerGroup_of_trdeg_le_one`: Brauer vanishing and
  Tsen–Wedderburn structure theorems.
* `PaperLib.Algebra.exists_homogeneous_mvPolynomial_reducedNorm`,
  `PaperLib.Field.IsC1.nonempty_algEquiv_matrix_deg`,
  `PaperLib.Field.IsC1.surjective_reducedNorm`, `PaperLib.Field.IsC1.surjective_reducedNormUnits`,
  `PaperLib.Algebra.not_surjective_reducedNorm_quaternion_real`: reduced-norm polynomiality, $C_1$
  surjectivity, and real quaternionic contrast.
* `PaperLib.Field.IsC1.cohomologicalDimensionAt_absoluteGaloisGroup_le_one`,
  `PaperLib.Field.IsC1.cohomologicalDimensionAt_fieldAbsoluteGaloisGroup_le_one`,
  `PaperLib.Field.IsC1.cohomologicalDimension_absoluteGaloisGroup_le_one_of_charZero`,
  `PaperLib.IsAlgClosed.cohomologicalDimension_absoluteGaloisGroup_ratFunc_le_one_of_charZero`,
  `PaperLib.RatFunc.subsingleton_brauerGroup_algebraicClosure_rat`,
  `PaperLib.RatFunc.cohomologicalDimension_absoluteGaloisGroup_algebraicClosure_rat_le_one`,
  `PaperLib.Real.not_isC1_and_nontrivial_brauerGroup`: Serre's cohomological dimension bound and
  concrete witnesses.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Publications de l'Université de Nancago VIII, Ch.
  X, Section 7, MR354618.
* [N. Jacobson, *Basic algebra. II*][jacobson1989] (1989), W. H. Freeman and Company, New York, Ch.
  4 & Ch. 8, ISBN 0-7167-1933-9, MR1009787.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. VI, Section 6 & Ch.
  XVII, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

C1 field, Brauer group, Tsen-Wedderburn, reduced norm, Galois cohomology, cohomological dimension
-/

public section

namespace PaperLib

open scoped Polynomial TensorProduct

universe u v w

/-! ### Norm surjectivity and polynomial Tsen theorem -/

section NormAndPolyTsen

/-- Over a $C_1$ field `K`, the algebra norm `Algebra.norm K : L →* K` is surjective for every
finite field extension `L/K` (without assuming separability). -/
theorem Field.IsC1.surjective_norm {K : Type u} {L : Type v} [Field K] [Field.IsC1 K] [Field L]
    [Algebra K L] [FiniteDimensional K L] :
    Function.Surjective (Algebra.norm K : L →* K) :=
  fun c ↦ Field.IsC1.exists_norm_eq (K := K) (L := L) c

/-- Over a $C_1$ field `K`, the unit-group norm `TauCeti.Algebra.normUnits K : Lˣ →* Kˣ` is
surjective for every finite field extension `L/K`. -/
theorem Field.IsC1.surjective_normUnits {K : Type u} {L : Type v} [Field K] [Field.IsC1 K]
    [Field L] [Algebra K L] [FiniteDimensional K L] :
    Function.Surjective (TauCeti.Algebra.normUnits K : Lˣ →* Kˣ) := by
  intro u
  obtain ⟨z, hz⟩ := Field.IsC1.surjective_norm (K := K) (L := L) (u : K)
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hz
    exact u.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa [TauCeti.Algebra.coe_normUnits] using hz)⟩

/-- Over a $C_1$ field `K`, the norm subgroup `TauCeti.normGroup K L` of `Kˣ` equals `⊤` for
every finite field extension `L/K`. -/
theorem Field.IsC1.normGroup_eq_top {K : Type u} {L : Type v} [Field K] [Field.IsC1 K] [Field L]
    [Algebra K L] [FiniteDimensional K L] :
    TauCeti.normGroup K L = ⊤ :=
  eq_top_iff.mpr fun u _ ↦
    (TauCeti.mem_normGroup_iff_exists_normUnits (K := K) (L := L)).mpr
      (Field.IsC1.surjective_normUnits (K := K) (L := L) u)

/-- **Polynomial Tsen theorem.** Over an algebraically closed field `k`, every homogeneous
polynomial of positive degree `d < n` with coefficients in `k[X]` has a nonzero zero in
`Fin n → k[X]`. -/
theorem Polynomial.exists_ne_zero_eval_eq_zero_of_isHomogeneous {k : Type u} [Field k]
    [IsAlgClosed k] {n d : ℕ} (hd : 0 < d) (hdn : d < n)
    {P : MvPolynomial (Fin n) k[X]} (hP : P.IsHomogeneous d) :
    ∃ y : Fin n → k[X], y ≠ 0 ∧ MvPolynomial.eval y P = 0 := by
  let ι : k[X] →+* RatFunc k := algebraMap k[X] (RatFunc k)
  have hPι : (MvPolynomial.map ι P).IsHomogeneous d := hP.map ι
  obtain ⟨v, hv0, hveval⟩ :=
    Field.IsC1.exists_ne_zero_eval_eq_zero (K := RatFunc k) hd hdn hPι
  let D : k[X] := ∏ i : Fin n, (v i).denom
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (v i).denom_ne_zero
  have hιD0 : ι D ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  let y : Fin n → k[X] := fun i ↦ (v i).num * ∏ j ∈ Finset.univ.erase i, (v j).denom
  have hy_eq (i : Fin n) : ι (y i) = ι D * v i := by
    have hDsplit : D = (v i).denom * ∏ j ∈ Finset.univ.erase i, (v j).denom :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (v j).denom) (Finset.mem_univ i)).symm
    have hdi0 : ι (v i).denom ≠ 0 := RatFunc.algebraMap_ne_zero (v i).denom_ne_zero
    have hdiv : ι (v i).num / ι (v i).denom = v i := RatFunc.num_div_denom (v i)
    have hnum : ι (v i).num = ι (v i).denom * v i :=
      (mul_div_cancel₀ (ι (v i).num) hdi0).symm.trans (congrArg (ι (v i).denom * ·) hdiv)
    simp only [y, hDsplit, map_mul, hnum]
    ring
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    apply hv0
    funext i
    have h0 : ι D * v i = 0 := by
      rw [← hy_eq i, congrFun hy0 i, Pi.zero_apply, map_zero]
    exact (mul_eq_zero.mp h0).resolve_left hιD0
  · apply RatFunc.algebraMap_injective k
    change ι (MvPolynomial.eval y P) = ι 0
    have heval : ι (MvPolynomial.eval y P) =
        MvPolynomial.eval (ι D • v) (MvPolynomial.map ι P) := by
      rw [MvPolynomial.eval_map]
      change ι (MvPolynomial.eval₂ (RingHom.id k[X]) y P) = _
      rw [MvPolynomial.hom_eval₂]
      simp only [RingHom.comp_id, Pi.smul_def, smul_eq_mul, hy_eq]
    rw [map_zero, heval, hPι.eval_smul (ι D) v, hveval, mul_zero]

end NormAndPolyTsen

/-! ### Degree-two Galois cohomology vanishing for $C_1$ fields -/

section GaloisCohomology

open TauCeti TauCeti.ContCohomology

private def discreteMulEquiv {G H : Type*} [Mul G] [Mul H]
    [TopologicalSpace G] [TopologicalSpace H] [DiscreteTopology G] [DiscreteTopology H]
    (e : G ≃* H) : G ≃ₜ* H :=
  { e with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

private def fixedPointsUnitsAddEquiv {E L G : Type*} [Field E] [Field L] [Algebra E L]
    [Group G] [DistribMulAction G (Additive Lˣ)]
    (act : G → L → L)
    (hsmul : ∀ (g : G) (u : Additive Lˣ), ((g • u).toMul : L) = act g (u.toMul : L))
    (F : IntermediateField E L)
    (hmem : ∀ x : L, x ∈ F ↔ ∀ g : G, act g x = x) :
    Additive Fˣ ≃+ FixedPoints.addSubgroup G (Additive Lˣ) where
  toFun u :=
    ⟨Additive.ofMul (Units.map (F.val : F →* L) u.toMul),
      (FixedPoints.mem_addSubgroup G (Additive Lˣ) _).2 fun g ↦
        Additive.toMul.injective (Units.ext <| by
          rw [hsmul]
          simpa using (hmem (u.toMul : F)).1 (u.toMul : F).2 g)⟩
  invFun v :=
    Additive.ofMul (Units.mk0
      ⟨((v : Additive Lˣ).toMul : L), (hmem _).2 fun g ↦ by
        have h := congrArg (fun w : Additive Lˣ ↦ (w.toMul : L)) (v.2 g)
        rwa [hsmul] at h⟩
      (fun h0 ↦ (v : Additive Lˣ).toMul.ne_zero (congrArg Subtype.val h0)))
  left_inv u := Additive.toMul.injective (Units.ext (Subtype.ext rfl))
  right_inv v := Subtype.ext (Additive.toMul.injective (Units.ext rfl))
  map_add' u₁ u₂ := Subtype.ext (Additive.toMul.injective (Units.ext <| by simp [toMul_add]))

private lemma subsingleton_H2_quotient_fixedPoints
    {E L G : Type*} [Field E] [Field L] [Algebra E L]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (act : G → L → L)
    [DistribMulAction G (Additive Lˣ)]
    (hsmul : ∀ (g : G) (u : Additive Lˣ), ((g • u).toMul : L) = act g (u.toMul : L))
    (N : Subgroup G) [N.Normal] (hNopen : IsOpen (N : Set G))
    (F : IntermediateField E L) [FiniteDimensional E F]
    (hmem : ∀ x : L, x ∈ F ↔ ∀ g : N, act (g : G) x = x)
    (eQ : G ⧸ N ≃* Gal(F/E))
    (heQ : ∀ (g : G) (x : F), ((eQ (g : G ⧸ N) x : F) : L) = act g (x : L))
    [TopologicalSpace (Additive Lˣ)] [DiscreteTopology (Additive Lˣ)]
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N (Additive Lˣ))]
    (hH2FE : ∀ [TopologicalSpace (Additive Fˣ)] [DiscreteTopology (Additive Fˣ)]
      [ContinuousSMul Gal(F/E) (Additive Fˣ)], Subsingleton (H2 Gal(F/E) (Additive Fˣ))) :
    Subsingleton (H2 (G ⧸ N) (FixedPoints.addSubgroup N (Additive Lˣ))) := by
  let eCoeff : Additive Fˣ ≃+ FixedPoints.addSubgroup N (Additive Lˣ) :=
    fixedPointsUnitsAddEquiv (fun (g : N) (x : L) ↦ act (g : G) x)
      (fun g u ↦ hsmul (g : G) u) F hmem
  let instTop : TopologicalSpace (Additive Fˣ) := ⊥
  have : DiscreteTopology (Additive Fˣ) := ⟨rfl⟩
  have : ContinuousSMul Gal(F/E) (Additive Fˣ) := ⟨continuous_of_discreteTopology⟩
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hNopen
  refine (explicitMap2Equiv Gal(F/E) (Additive Fˣ) (G ⧸ N)
    (FixedPoints.addSubgroup N (Additive Lˣ))
    (discreteMulEquiv eQ) eCoeff
    continuous_of_discreteTopology continuous_of_discreteTopology fun q m ↦ ?_).toEquiv
    |>.subsingleton_congr.mp hH2FE
  induction q using QuotientGroup.induction_on with
  | H g =>
    refine Subtype.ext (Additive.toMul.injective (Units.ext ?_))
    rw [coe_quotient_smul_fixedPoints_addSubgroup]
    change ((eQ (g : G ⧸ N) (m.toMul : F) : F) : L) = ((g • (eCoeff m : Additive Lˣ)).toMul : L)
    rw [hsmul]
    exact heQ g (m.toMul : F)

private lemma exists_normal_coatom_index_eq_prime
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p G) (hnt : 1 < Nat.card G) :
    ∃ N : Subgroup G, N.Normal ∧ N.index = p ∧ Nat.card N < Nat.card G := by
  have hnilp : Group.IsNilpotent G := hp.isNilpotent
  have hbot_ne_top : (⊥ : Subgroup G) ≠ ⊤ := by
    intro h
    have hsub : Subsingleton G := ⟨fun a b ↦ by
      have ha : a ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb
      exact ha.trans hb.symm⟩
    have := (Finite.card_le_one_iff_subsingleton (α := G)).mpr hsub
    omega
  obtain ⟨N, hNcoat, -⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left hbot_ne_top
  have hNnorm : N.Normal := by
    have hlt : N < Subgroup.normalizer (N : Set G) :=
      Group.normalizerCondition_of_isNilpotent (G := G) N hNcoat.lt_top
    have htop : Subgroup.normalizer (N : Set G) = ⊤ := hNcoat.2 _ hlt
    exact ⟨fun g hg x ↦ by
      have hx : x ∈ Subgroup.normalizer (N : Set G) := htop ▸ Subgroup.mem_top x
      exact (Subgroup.mem_normalizer_iff.mp hx g).mp hg⟩
  have hNidx : N.index = p := hp.isCoatom_iff_index_eq_prime.mp hNcoat
  have hNcard_lt : Nat.card N < Nat.card G := by
    have hmul := Subgroup.card_mul_index N
    rw [hNidx] at hmul
    nlinarith [(Fact.out : p.Prime).one_lt, Nat.card_pos (α := N)]
  exact ⟨N, hNnorm, hNidx, hNcard_lt⟩

/-- **Degree-two vanishing for finite cyclic extensions of a $C_1$ field.** Every finite cyclic
Galois extension `L/K` of a $C_1$ field `K` satisfies `H²(Gal(L/K), Lˣ) = 0`. -/
theorem Field.IsC1.subsingleton_H2_additive_units_of_isCyclic {K : Type u} {L : Type v}
    [Field K] [Field.IsC1 K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic Gal(L/K)] [TopologicalSpace (Additive Lˣ)] [DiscreteTopology (Additive Lˣ)]
    [ContinuousSMul Gal(L/K) (Additive Lˣ)] :
    Subsingleton (H2 Gal(L/K) (Additive Lˣ)) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  apply (explicitH2CyclicEquiv Gal(L/K) (Additive Lˣ) g hg).toEquiv.subsingleton_congr.mpr
  apply QuotientAddGroup.subsingleton_iff.mpr
  apply top_unique
  intro m _
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := K)
    (((m : Additive Lˣ).toMul : Lˣ) : L)).2 fun σ ↦ by
      simpa [AlgEquiv.smul_units_def] using
        congrArg (fun v : Additive Lˣ ↦ (v.toMul : L)) (m.2 σ)
  have ha0 : a ≠ 0 := fun h ↦
    (m : Additive Lˣ).toMul.ne_zero (ha.symm.trans (by simp [h]))
  obtain ⟨b, hb⟩ := Field.IsC1.surjective_normUnits (K := K) (L := L) (Units.mk0 a ha0)
  refine ⟨Additive.ofMul b, Additive.toMul.injective (Units.ext ?_)⟩
  simp only [groupNorm_apply, toMul_sum, Units.coe_prod, Additive.toMul_smul, toMul_ofMul,
    AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]
  rw [← Algebra.norm_eq_prod_automorphisms K (b : L), ← TauCeti.Algebra.coe_normUnits K b]
  exact (congrArg (algebraMap K L) (congrArg (fun v : Kˣ ↦ (v : K)) hb)).trans ha

private theorem subsingleton_H2_subgroup_additive_units_of_isPGroup {K : Type u} {L : Type v}
    [Field K] [Field.IsC1 K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [TopologicalSpace (Additive Lˣ)] [DiscreteTopology (Additive Lˣ)]
    [ContinuousSMul Gal(L/K) (Additive Lˣ)]
    {p : ℕ} [Fact p.Prime] :
    ∀ (n : ℕ) (H : Subgroup Gal(L/K)), IsPGroup p H → Nat.card H = n →
      Subsingleton (H2 H (Additive Lˣ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hHp hn
    classical
    -- Step 1: trivial subgroup base case; otherwise extract a maximal normal subgroup of index `p`.
    by_cases h1 : Nat.card H ≤ 1
    · have hsub : Subsingleton H :=
        (Finite.card_le_one_iff_subsingleton (α := H)).mp h1
      exact subsingleton_H2_of_subsingleton H (Additive Lˣ)
    · obtain ⟨N, hNnorm, hNidx, hNcard_lt⟩ :=
        exists_normal_coatom_index_eq_prime hHp (by omega)
      rw [hn] at hNcard_lt
      -- Step 2: deduce `H²(N, Lˣ) = 0` by induction and `H¹(N, Lˣ) = 0` by Hilbert's Theorem 90.
      let N' : Subgroup Gal(L/K) := N.map H.subtype
      let eN' : N ≃* N' := Subgroup.equivMapOfInjective N H.subtype Subtype.val_injective
      have heN'_coe (g : N) : ((eN' g : N') : Gal(L/K)) = ((g : H) : Gal(L/K)) := rfl
      have hH2N : Subsingleton (H2 N (Additive Lˣ)) :=
        have hN'p : IsPGroup p N' := (hHp.to_subgroup N).of_surjective eN'.toMonoidHom
          eN'.surjective
        have hH2N' : Subsingleton (H2 N' (Additive Lˣ)) :=
          ih (Nat.card N) hNcard_lt N' hN'p (Nat.card_congr eN'.toEquiv).symm
        (explicitMap2Equiv N' (Additive Lˣ) N (Additive Lˣ)
          (discreteMulEquiv eN') (AddEquiv.refl (Additive Lˣ))
          continuous_of_discreteTopology continuous_of_discreteTopology
          fun g m ↦ by
            refine Additive.toMul.injective (Units.ext ?_)
            simp only [AddEquiv.refl_apply, Subgroup.smul_def, Additive.toMul_smul,
              AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]
            exact congrArg (fun σ : Gal(L/K) ↦ σ (m.toMul : L)) (heN'_coe g)).toEquiv
          |>.subsingleton_congr.mp hH2N'
      let E' := IntermediateField.fixedField N'
      have hH1N : Subsingleton (H1 N (Additive Lˣ)) := by
        let eN : N ≃* Gal(L/E') :=
          eN'.trans (IntermediateField.subgroupEquivAlgEquiv N')
        have : ContinuousSMul Gal(L/E') (Additive Lˣ) := ⟨continuous_of_discreteTopology⟩
        have hH1E' : Subsingleton (H1 Gal(L/E') (Additive Lˣ)) :=
          TauCeti.subsingleton_H1_additive_units (K := E') (L := L)
        refine (explicitMap1Equiv Gal(L/E') (Additive Lˣ) N (Additive Lˣ)
          (discreteMulEquiv eN) (AddEquiv.refl (Additive Lˣ))
          continuous_of_discreteTopology continuous_of_discreteTopology fun g m ↦ ?_).toEquiv
          |>.subsingleton_congr.mp hH1E'
        refine Additive.toMul.injective (Units.ext ?_)
        simp only [AddEquiv.refl_apply, Subgroup.smul_def, Additive.toMul_smul,
          AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]
        change (IntermediateField.subgroupEquivAlgEquiv N' (eN' g)) (m.toMul : L) =
          ((g : H) : Gal(L/K)) (m.toMul : L)
        rw [IntermediateField.coe_subgroupEquivAlgEquiv_apply]
        exact congrArg (fun σ : Gal(L/K) ↦ σ (m.toMul : L)) (heN'_coe g)
      -- Step 3: vanish `H²(H/N, (L^N)ˣ)` via the cyclic $C_1$ subextension `F/E`.
      let E := IntermediateField.fixedField H
      have hEC1 : Field.IsC1 E := Field.IsC1.of_isAlgebraic (K := K) (L := E)
      let eH : H ≃* Gal(L/E) := IntermediateField.subgroupEquivAlgEquiv H
      let Q : Subgroup Gal(L/E) := N.map eH.toMonoidHom
      have hQnorm : Q.Normal := Subgroup.Normal.map hNnorm eH.toMonoidHom eH.surjective
      let F := IntermediateField.fixedField Q
      have hQgal : IsGalois E F := IsGalois.of_fixedField_normal_subgroup Q
      let eQ : H ⧸ N ≃* Gal(F/E) :=
        (QuotientGroup.congr N Q eH rfl).trans (IsGalois.normalAutEquivQuotient Q)
      have hFcard : Nat.card (H ⧸ N) = p := by rw [← Subgroup.index_eq_card, hNidx]
      have hQcyc : IsCyclic Gal(F/E) := eQ.isCyclic.mp (isCyclic_of_prime_card hFcard)
      have heH_apply (h : H) (x : L) : (eH h) x = (h : Gal(L/K)) x :=
        congrFun (IntermediateField.coe_subgroupEquivAlgEquiv_apply H h) x
      have hmemF (x : L) : x ∈ F ↔ ∀ g : N, ((g : H) : Gal(L/K)) x = x := by
        simp only [F, Q, IntermediateField.mem_fixedField_iff, Subgroup.mem_map,
          MulEquiv.coe_toMonoidHom]
        refine ⟨fun hx g ↦ ?_, ?_⟩
        · have h := hx (eH g) ⟨g, g.2, rfl⟩
          rwa [heH_apply] at h
        · rintro hx _ ⟨g, hg, rfl⟩
          rw [heH_apply]
          exact hx ⟨g, hg⟩
      have heQ_apply (h : H) (x : F) :
          ((eQ (h : H ⧸ N) x : F) : L) = (h : Gal(L/K)) (x : L) := by
        change ((IsGalois.normalAutEquivQuotient Q (QuotientGroup.mk (eH h)) x : F) : L) = _
        rw [IsGalois.normalAutEquivQuotient_apply, AlgEquiv.restrictNormalHom_apply]
        exact heH_apply h x
      have : DiscreteTopology (H ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
      have : ContinuousSMul (H ⧸ N) (FixedPoints.addSubgroup N (Additive Lˣ)) :=
        ⟨continuous_of_discreteTopology⟩
      have hH2Q : Subsingleton (H2 (H ⧸ N) (FixedPoints.addSubgroup N (Additive Lˣ))) :=
        subsingleton_H2_quotient_fixedPoints (fun (h : H) (x : L) ↦ (h : Gal(L/K)) x)
          (fun g u ↦ by simp [Subgroup.smul_def, AlgEquiv.smul_units_def])
          N (isOpen_discrete _) F hmemF eQ heQ_apply
          (fun {_} {_} {_} ↦
            Field.IsC1.subsingleton_H2_additive_units_of_isCyclic (K := E) (L := F))
      -- Step 4: conclude `H²(H, Lˣ) = 0` from exactness of inflation–restriction.
      apply subsingleton_of_forall_eq 0
      intro x
      have hxker : x ∈ (explicitRes2 H (Additive Lˣ) N).ker := by
        rw [AddMonoidHom.mem_ker]
        exact Subsingleton.elim _ 0
      rw [← explicitInfRes2_exact H (Additive Lˣ) N (isOpen_discrete _)] at hxker
      obtain ⟨y, rfl⟩ := hxker
      rw [Subsingleton.elim y 0, map_zero]

/-- **Degree-two vanishing for finite `p`-group Galois extensions of a $C_1$ field.** -/
theorem Field.IsC1.subsingleton_H2_additive_units_of_isPGroup {K : Type u} {L : Type v}
    [Field K] [Field.IsC1 K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [TopologicalSpace (Additive Lˣ)] [DiscreteTopology (Additive Lˣ)]
    [ContinuousSMul Gal(L/K) (Additive Lˣ)] {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p Gal(L/K)) :
    Subsingleton (H2 Gal(L/K) (Additive Lˣ)) := by
  let etop : Gal(L/K) ≃* (⊤ : Subgroup Gal(L/K)) := Subgroup.topEquiv.symm
  have htop_p : IsPGroup p (⊤ : Subgroup Gal(L/K)) :=
    hp.of_surjective etop.toMonoidHom etop.surjective
  have htop := subsingleton_H2_subgroup_additive_units_of_isPGroup (K := K) (L := L)
    (Nat.card (⊤ : Subgroup Gal(L/K))) (⊤ : Subgroup Gal(L/K)) htop_p rfl
  exact (explicitMap2Equiv (⊤ : Subgroup Gal(L/K)) (Additive Lˣ) Gal(L/K) (Additive Lˣ)
    (discreteMulEquiv etop) (AddEquiv.refl (Additive Lˣ))
    continuous_of_discreteTopology continuous_of_discreteTopology
    fun _ _ ↦ rfl).toEquiv.subsingleton_congr.mp htop

/-- **Degree-two vanishing for every finite Galois extension of a $C_1$ field.** Proved by
restricting to Sylow `p`-subgroups and applying `explicitCor2_comp_res2`. -/
theorem Field.IsC1.subsingleton_H2_additive_units_of_finiteDimensional {K : Type u} {L : Type v}
    [Field K] [Field.IsC1 K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [TopologicalSpace (Additive Lˣ)] [DiscreteTopology (Additive Lˣ)]
    [ContinuousSMul Gal(L/K) (Additive Lˣ)] :
    Subsingleton (H2 Gal(L/K) (Additive Lˣ)) := by
  classical
  apply subsingleton_of_forall_eq 0
  intro x
  have hord_eq_one : addOrderOf x = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p Gal(L/K)))
    have hPsub : Subsingleton (H2 P.toSubgroup (Additive Lˣ)) :=
      subsingleton_H2_subgroup_additive_units_of_isPGroup (K := K) (L := L)
        (Nat.card P.toSubgroup) P.toSubgroup P.isPGroup rfl
    have hPres : explicitRes2 Gal(L/K) (Additive Lˣ) P.toSubgroup x = 0 :=
      Subsingleton.elim _ 0
    have hPsmul : P.toSubgroup.index • x = 0 := by
      rw [← explicitCor2_comp_res2 Gal(L/K) (Additive Lˣ) P.toSubgroup (isOpen_discrete _) x,
        hPres, map_zero]
    have hord_dvd : addOrderOf x ∣ P.toSubgroup.index := addOrderOf_dvd_of_nsmul_eq_zero hPsmul
    exact P.not_dvd_index (hpdvd.trans hord_dvd)
  exact AddMonoid.addOrderOf_eq_one_iff.mp hord_eq_one

/-- **Degree-two vanishing for any Galois extension (finite or infinite) of a $C_1$ field.** -/
theorem Field.IsC1.subsingleton_H2_additive_units {K : Type u} {L : Type v}
    [Field K] [Field.IsC1 K] [Field L] [Algebra K L] [IsGalois K L]
    [TopologicalSpace (Additive Lˣ)] [DiscreteTopology (Additive Lˣ)]
    [ContinuousSMul Gal(L/K) (Additive Lˣ)] :
    Subsingleton (H2 Gal(L/K) (Additive Lˣ)) := by
  classical
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨U, y, rfl⟩ := exists_explicitInfl2_eq x
  let H : ClosedSubgroup Gal(L/K) := ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
  let F := IntermediateField.fixedField U.toSubgroup
  have hFfin : FiniteDimensional K F := by
    refine (InfiniteGalois.isOpen_iff_finite F).1 ?_
    rw [InfiniteGalois.fixingSubgroup_fixedField H]
    exact U.isOpen
  have hFgal : IsGalois K F := IsGalois.of_fixedField_normal_subgroup U.toSubgroup
  let e : Gal(L/K) ⧸ U.toSubgroup ≃* Gal(F/K) := InfiniteGalois.normalAutEquivQuotient H
  have he (σ : Gal(L/K)) (a : F) : ((e σ a : F) : L) = σ a := by
    rw [InfiniteGalois.normalAutEquivQuotient_apply]
    exact AlgEquiv.restrictNormal_commutes σ F a
  have hH2Q : Subsingleton (H2 (Gal(L/K) ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (Additive Lˣ))) :=
    subsingleton_H2_quotient_fixedPoints (fun (σ : Gal(L/K)) (x : L) ↦ σ x)
      (fun _ _ ↦ rfl) U.toSubgroup U.isOpen F
      (fun x ↦ by simp only [F, IntermediateField.mem_fixedField_iff, Subtype.forall])
      e he
      (fun {_} {_} {_} ↦
        Field.IsC1.subsingleton_H2_additive_units_of_finiteDimensional (K := K) (L := F))
  rw [Subsingleton.elim y 0, map_zero]

/-- **The explicit cohomological Brauer group of a $C_1$ field vanishes**:
`H²(G_K, (Kˢ)ˣ) = 0`. -/
theorem Field.IsC1.subsingleton_H2_unitsCoeff (K : Type u) [Field K] [Field.IsC1 K] :
    Subsingleton (H2 (TauCeti.AbsoluteGaloisGroup K) (TauCeti.UnitsCoeff K)) :=
  Field.IsC1.subsingleton_H2_additive_units (K := K) (L := SeparableClosure K)

/-- **The canonical continuous cohomological Brauer group of a $C_1$ field vanishes**:
`H²_cont(G_K, (Kˢ)ˣ) = 0`. -/
theorem Field.IsC1.isZero_continuousCohomology_two_unitsCoeff (K : Type u) [Field K]
    [Field.IsC1 K] :
    CategoryTheory.Limits.IsZero
      (continuousCohomology 2
        (TauCeti.ofDiscreteModule ℤ (TauCeti.AbsoluteGaloisGroup K) (TauCeti.UnitsCoeff K))) := by
  have hH2 := Field.IsC1.subsingleton_H2_unitsCoeff K
  let h : Subsingleton (DiscreteH2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) :=
    (discreteH2Equiv (AbsoluteGaloisGroup K) (UnitsCoeff K)).toEquiv.subsingleton_congr.mpr hH2
  rw [← (explicitH2IsoContinuousCohomology
    (AbsoluteGaloisGroup K) (UnitsCoeff K)).isZero_iff]
  rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero]
  ext x
  exact h.elim _ _

end GaloisCohomology

/-! ### Brauer group vanishing, Tsen–Wedderburn, and division algebra commutativity -/

section BrauerAndTsenWedderburn

open TauCeti

/-- Every finite-dimensional central simple algebra over a $C_1$ field `K` is split by `K` itself
(universe-polymorphic in the algebra `A`). -/
theorem Field.IsC1.isSplittingField_self {K : Type u} {A : Type v} [Field K] [Field.IsC1 K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    TauCeti.Algebra.IsSplittingField K A K := by
  have : Small.{u} A := Module.Finite.small K A
  let eA : Shrink.{u} A ≃ₐ[K] A := Shrink.algEquiv K A
  have : Algebra.IsCentral K (Shrink.{u} A) := Algebra.IsCentral.of_algEquiv' K eA.symm
  have : IsSimpleRing (Shrink.{u} A) :=
    IsSimpleRing.of_ringEquiv eA.symm.toRingEquiv inferInstance
  have : FiniteDimensional K (Shrink.{u} A) := Module.Finite.equiv eA.symm.toLinearEquiv
  have hH2 := Field.IsC1.subsingleton_H2_unitsCoeff K
  have hAddSub : Subsingleton (Additive (BrauerGroup.{u, u} K)) :=
    (TauCeti.brauerExplicitH2Equiv K).toEquiv.subsingleton_congr.mpr hH2
  have hBrSub : Subsingleton (BrauerGroup.{u, u} K) :=
    Additive.ofMul.subsingleton_congr.mp hAddSub
  have hmk : TauCeti.BrauerGroup.mk (TauCeti.CSA.of K (Shrink.{u} A)) = 1 :=
    Subsingleton.elim _ _
  have htriv : TauCeti.IsBrauerTrivial (TauCeti.CSA.of K (Shrink.{u} A)) :=
    TauCeti.BrauerGroup.mk_eq_one_iff.mp hmk
  have hsplit : TauCeti.Algebra.IsSplittingField K (Shrink.{u} A) K :=
    TauCeti.Algebra.isSplittingField_self_of_isBrauerTrivial K (Shrink.{u} A) htriv
  exact (TauCeti.Algebra.isSplittingField_congr K (Shrink.{u} A) K eA).mp hsplit

/-- **The Brauer group of every $C_1$ field vanishes** (in all algebra universes). -/
theorem Field.IsC1.subsingleton_brauerGroup (K : Type u) [Field K] [Field.IsC1 K] :
    Subsingleton (BrauerGroup.{u, v} K) :=
  TauCeti.subsingleton_brauerGroup_of_forall_isSplittingField K fun A ↦
    Field.IsC1.isSplittingField_self (K := K) (A := A)

/-- Every finite-dimensional central division algebra over a $C_1$ field `K` is `K`-algebra
isomorphic to `K` itself. -/
theorem Field.IsC1.nonempty_algEquiv_baseField {K : Type u} {D : Type v} [Field K] [Field.IsC1 K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] :
    Nonempty (D ≃ₐ[K] K) := by
  obtain ⟨n, ⟨e⟩⟩ := (TauCeti.Algebra.isSplittingField_self_iff K D).mp
    (Field.IsC1.isSplittingField_self (K := K) (A := D))
  have hlen : Module.length D D = (Fintype.card (Fin n) : ℕ∞) :=
    TauCeti.length_eq_card_of_ringEquiv_matrix e.toRingEquiv
  rw [Module.length_eq_one, Fintype.card_fin] at hlen
  have hn : n = 1 := by exact_mod_cast hlen.symm
  subst hn
  have hfin : Module.finrank K D = 1 := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  exact ⟨(AlgEquiv.ofBijective (_root_.Algebra.ofId K D)
    (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hfin)).symm⟩

/-- Every finite-dimensional central division algebra `D` over a $C_1$ field `K` is
one-dimensional over `K`. -/
@[simp]
theorem Field.IsC1.finrank_eq_one_of_centralDivisionRing (K : Type u) (D : Type v)
    [Field K] [Field.IsC1 K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] : Module.finrank K D = 1 := by
  obtain ⟨e⟩ := Field.IsC1.nonempty_algEquiv_baseField (K := K) (D := D)
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]

/-- **Tsen–Wedderburn Theorem** (central division degree form): every finite-dimensional central
division algebra `D` over a $C_1$ field `K` has reduced degree `TauCeti.Algebra.deg K D = 1`. -/
@[simp]
theorem Algebra.deg_eq_one_of_isC1_of_divisionRing (K : Type u) (D : Type v)
    [Field K] [Field.IsC1 K] [DivisionRing D] [Algebra K D] [_root_.Algebra.IsCentral K D]
    [FiniteDimensional K D] : TauCeti.Algebra.deg K D = 1 :=
  TauCeti.Algebra.deg_eq_of_finrank_eq_sq (n := 1) <| by simp

/-- Over a $C_1$ field `K`, the structure map `algebraMap K D` into every finite-dimensional
central division `K`-algebra `D` is surjective. -/
theorem Field.IsC1.algebraMap_surjective_of_centralDivisionRing (K : Type u) (D : Type v)
    [Field K] [Field.IsC1 K] [DivisionRing D] [Algebra K D] [_root_.Algebra.IsCentral K D]
    [FiniteDimensional K D] : Function.Surjective (algebraMap K D) :=
  (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (Field.IsC1.finrank_eq_one_of_centralDivisionRing K D)).2

/-- Canonical `K`-algebra equivalence `D ≃ₐ[K] K` identifying a finite-dimensional central division
algebra `D` over a $C_1$ field `K` with `K` itself. -/
noncomputable def Field.IsC1.baseFieldAlgEquiv (K : Type u) (D : Type v)
    [Field K] [Field.IsC1 K] [DivisionRing D] [Algebra K D] [_root_.Algebra.IsCentral K D]
    [FiniteDimensional K D] : D ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (_root_.Algebra.ofId K D)
    ⟨RingHom.injective (algebraMap K D),
      Field.IsC1.algebraMap_surjective_of_centralDivisionRing K D⟩).symm

/-- Definitional characterization of `PaperLib.Field.IsC1.baseFieldAlgEquiv`. -/
theorem Field.IsC1.baseFieldAlgEquiv_def (K : Type u) (D : Type v)
    [Field K] [Field.IsC1 K] [DivisionRing D] [Algebra K D] [_root_.Algebra.IsCentral K D]
    [FiniteDimensional K D] :
    Field.IsC1.baseFieldAlgEquiv K D =
      (AlgEquiv.ofBijective (_root_.Algebra.ofId K D)
        ⟨RingHom.injective (algebraMap K D),
          Field.IsC1.algebraMap_surjective_of_centralDivisionRing K D⟩).symm := by rfl

/-- The inverse of `PaperLib.Field.IsC1.baseFieldAlgEquiv K D` acts as `algebraMap K D`. -/
@[simp, grind =]
theorem Field.IsC1.baseFieldAlgEquiv_symm_apply (K : Type u) (D : Type v)
    [Field K] [Field.IsC1 K] [DivisionRing D] [Algebra K D] [_root_.Algebra.IsCentral K D]
    [FiniteDimensional K D] (a : K) :
    (Field.IsC1.baseFieldAlgEquiv K D).symm a = algebraMap K D a := by
  simpa using (Field.IsC1.baseFieldAlgEquiv K D).symm.commutes a

/-- Mapping `PaperLib.Field.IsC1.baseFieldAlgEquiv K D x` back into `D` via `algebraMap K D`
recovers `x`. -/
@[simp, grind =]
theorem Field.IsC1.algebraMap_baseFieldAlgEquiv (K : Type u) (D : Type v)
    [Field K] [Field.IsC1 K] [DivisionRing D] [Algebra K D] [_root_.Algebra.IsCentral K D]
    [FiniteDimensional K D] (x : D) :
    algebraMap K D (Field.IsC1.baseFieldAlgEquiv K D x) = x := by
  rw [← Field.IsC1.baseFieldAlgEquiv_symm_apply, AlgEquiv.symm_apply_apply]

private lemma surjective_of_center_field
    (K Z E : Type*) [Field K] [Field.IsC1 K] [Field Z] [Algebra K Z]
    [DivisionRing E] [Algebra K E] [FiniteDimensional K E] [Algebra Z E]
    [FiniteDimensional K Z]
    (htower : ∀ k : K, algebraMap Z E (algebraMap K Z k) = algebraMap K E k)
    (hcent : ∀ x : E, (∀ y : E, y * x = x * y) → ∃ z : Z, algebraMap Z E z = x) :
    Function.Surjective (algebraMap Z E) := by
  have : IsScalarTower K Z E := IsScalarTower.of_algebraMap_eq fun x ↦ (htower x).symm
  have : _root_.Algebra.IsCentral Z E :=
    { out := fun x hx ↦ _root_.Algebra.mem_bot.mpr (hcent x (Subalgebra.mem_center_iff.mp hx)) }
  have : _root_.Algebra.IsAlgebraic K Z := _root_.Algebra.IsAlgebraic.of_finite K Z
  have : Field.IsC1 Z := Field.IsC1.of_isAlgebraic (K := K) (L := Z)
  have : FiniteDimensional Z E := Module.Finite.of_restrictScalars_finite K Z E
  exact Field.IsC1.algebraMap_surjective_of_centralDivisionRing Z E

/-- **Tsen–Wedderburn Commutativity Theorem** (`Subalgebra.center` form): every finite-dimensional
division `K`-algebra `E` over a $C_1$ field `K` (not assumed central over `K`) has
`Subalgebra.center K E = ⊤`. -/
theorem Field.IsC1.center_eq_top_of_divisionRing
    (K : Type u) (E : Type v) [Field K] [Field.IsC1 K] [DivisionRing E] [Algebra K E]
    [FiniteDimensional K E] : Subalgebra.center K E = ⊤ := by
  let Z : Subalgebra K E := Subalgebra.center K E
  have hZ_inv_mem {x : E} (hx : x ∈ Z) : x⁻¹ ∈ Z := by
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [inv_zero]; exact Z.zero_mem
    · rw [Subalgebra.mem_center_iff] at hx ⊢
      intro y
      calc y * x⁻¹
        _ = (x⁻¹ * x) * (y * x⁻¹) := by rw [inv_mul_cancel₀ hx0, one_mul]
        _ = x⁻¹ * (x * y) * x⁻¹ := by simp [mul_assoc]
        _ = x⁻¹ * (y * x) * x⁻¹ := by rw [hx y]
        _ = (x⁻¹ * y) * (x * x⁻¹) := by simp [mul_assoc]
        _ = x⁻¹ * y := by rw [mul_inv_cancel₀ hx0, mul_one]
  let fZ : Field ↥Z :=
    { (inferInstance : CommRing ↥Z) with
      inv := fun z ↦ ⟨(z : E)⁻¹, hZ_inv_mem z.2⟩
      mul_inv_cancel := fun z hz ↦ Subtype.ext (mul_inv_cancel₀ fun h0 ↦ hz (Subtype.ext h0))
      inv_zero := Subtype.ext inv_zero
      nnqsmul := _
      nnqsmul_def := fun _ _ ↦ rfl
      qsmul := _
      qsmul_def := fun _ _ ↦ rfl }
  let algZE : @Algebra ↥Z E fZ.toCommSemiring _ :=
    @RingHom.toAlgebra' ↥Z E fZ.toCommSemiring _ Z.val.toRingHom fun z y ↦
      (Subalgebra.mem_center_iff.mp z.2 y).symm
  have hsurj : @Function.Surjective ↥Z E (@algebraMap ↥Z E fZ.toCommSemiring _ algZE) :=
    @surjective_of_center_field K ↥Z E _ _ fZ inferInstance _ _ _ algZE inferInstance
      (fun _ ↦ rfl) fun x hx ↦ ⟨⟨x, Subalgebra.mem_center_iff.mpr hx⟩, rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨z, rfl⟩ := hsurj x
  exact z.2

/-- Every finite-dimensional division `K`-algebra `E` over a $C_1$ field `K` has ring center
`Subring.center E = ⊤`. -/
theorem Field.IsC1.subring_center_eq_top_of_divisionRing
    (K : Type u) (E : Type v) [Field K] [Field.IsC1 K] [DivisionRing E] [Algebra K E]
    [FiniteDimensional K E] : Subring.center E = ⊤ := by
  have htop := Field.IsC1.center_eq_top_of_divisionRing K E
  rw [eq_top_iff]; intro x _
  have hx : x ∈ Subalgebra.center K E := by rw [htop]; exact _root_.Algebra.mem_top
  exact Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hx)

/-- **Tsen–Wedderburn Commutativity Theorem** (elementwise form): multiplication in every
finite-dimensional division `K`-algebra `E` over a $C_1$ field `K` is commutative. -/
theorem Field.IsC1.mul_comm_of_divisionRing
    (K : Type u) [Field K] [Field.IsC1 K] {E : Type v} [DivisionRing E] [Algebra K E]
    [FiniteDimensional K E] (x y : E) : x * y = y * x := by
  have hy : y ∈ Subalgebra.center K E := by
    rw [Field.IsC1.center_eq_top_of_divisionRing K E]; exact _root_.Algebra.mem_top
  exact Subalgebra.mem_center_iff.mp hy x

/-- Every finite-dimensional division `K`-algebra `E` over a $C_1$ field `K` satisfies
`IsMulCommutative E`. -/
theorem Field.IsC1.isMulCommutative_of_divisionRing
    (K : Type u) (E : Type v) [Field K] [Field.IsC1 K] [DivisionRing E] [Algebra K E]
    [FiniteDimensional K E] : IsMulCommutative E :=
  ⟨⟨Field.IsC1.mul_comm_of_divisionRing K⟩⟩

/-- **Tsen–Wedderburn Matrix Presentation**: every finite-dimensional central simple `K`-algebra `A`
over a $C_1$ field `K` is `K`-isomorphic to `Matrix (Fin n) (Fin n) K` for some `n ≥ 1` with
`Module.finrank K A = n ^ 2`. -/
theorem IsSimpleRing.exists_algEquiv_matrix_of_isC1
    (K : Type u) [Field K] [Field.IsC1 K]
    (A : Type v) [Ring A] [Algebra K A] [_root_.Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    ∃ (n : ℕ) (_ : NeZero n), Module.finrank K A = n ^ 2 ∧
      Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) :=
  IsSimpleRing.exists_algEquiv_matrix_of_forall_nonempty_algEquiv K A fun D ↦
    ⟨Field.IsC1.baseFieldAlgEquiv K D⟩

/-- Over a $C_1$ field `K`, every finite-dimensional central simple `K`-algebra `A` has Schur
index `1`. -/
@[simp]
theorem Algebra.index_eq_one_of_isC1 (K : Type u) (A : Type v)
    [Field K] [Field.IsC1 K] [Ring A] [Algebra K A] [_root_.Algebra.IsCentral K A]
    [IsSimpleRing A] [FiniteDimensional K A] : TauCeti.Algebra.index K A = 1 :=
  (TauCeti.Algebra.isSplittingField_self_iff_index_eq_one K A).mp
    (Field.IsC1.isSplittingField_self (K := K) (A := A))

/-- Over a $C_1$ field `K`, every finite-dimensional central simple `K`-algebra `A` in the same
universe as `K` is Brauer trivial. -/
theorem CSA.isBrauerTrivial (K : Type u) (A : Type u)
    [Field K] [Field.IsC1 K] [Ring A] [Algebra K A] [_root_.Algebra.IsCentral K A]
    [IsSimpleRing A] [FiniteDimensional K A] : IsBrauerTrivial (CSA.of K A) :=
  isBrauerTrivial_of_isSplittingField K (Field.IsC1.isSplittingField_self (K := K) (A := A))

/-- **Tsen's Brauer theorem for `k(t)`.** The Brauer group of the rational function field
`RatFunc k` over an algebraically closed field `k` is trivial. -/
theorem IsAlgClosed.subsingleton_brauerGroup_ratFunc (k : Type u) [Field k] [IsAlgClosed k] :
    Subsingleton (BrauerGroup.{u, v} (RatFunc k)) :=
  Field.IsC1.subsingleton_brauerGroup (RatFunc k)

/-- **Tsen's Brauer theorem for function fields of curves.** Every field extension `K/k` of
transcendence degree at most `1` over an algebraically closed field `k` has trivial Brauer
group. -/
theorem IsAlgClosed.subsingleton_brauerGroup_of_trdeg_le_one {k : Type u} {K : Type v}
    [Field k] [IsAlgClosed k] [Field K] [Algebra k K] (htr : _root_.Algebra.trdeg k K ≤ 1) :
    Subsingleton (BrauerGroup.{v, w} K) := by
  have : Field.IsC1 K := Field.IsC1.of_trdeg_le_one (k := k) (K₀ := K) htr
  exact Field.IsC1.subsingleton_brauerGroup K

end BrauerAndTsenWedderburn

/-! ### Homogeneous polynomiality and $C_1$ surjectivity of the CSA reduced norm -/

section ReducedNormOverC1

private lemma skolem_noether_matrix_conj {K L A : Type*} [Field K] [Field L] [Algebra K L]
    [Ring A] [Algebra K A] {d : ℕ} [NeZero d]
    (ε : L ⊗[K] A ≃ₐ[L] Matrix (Fin d) (Fin d) L) (σ : L ≃ₐ[K] L) :
    ∃ u : (Matrix (Fin d) (Fin d) L)ˣ, ∀ x : A,
      (σ : L →+* L).mapMatrix (ε (1 ⊗ₜ[K] x)) =
        (u : Matrix (Fin d) (Fin d) L) * ε (1 ⊗ₜ[K] x) * (↑u⁻¹ : Matrix (Fin d) (Fin d) L) := by
  let σA : L ⊗[K] A →ₐ[K] L ⊗[K] A :=
    _root_.Algebra.TensorProduct.map σ.symm.toAlgHom (AlgHom.id K A)
  let ψRing : Matrix (Fin d) (Fin d) L →+* Matrix (Fin d) (Fin d) L :=
    (σ : L →+* L).mapMatrix.comp (ε.toRingHom.comp (σA.toRingHom.comp ε.symm.toRingHom))
  let ψ : Matrix (Fin d) (Fin d) L →ₐ[L] Matrix (Fin d) (Fin d) L :=
    { ψRing with
      commutes' := fun c ↦ by
        have hσA : σA (algebraMap L (L ⊗[K] A) c) = algebraMap L (L ⊗[K] A) (σ.symm c) := by
          simp [σA, _root_.Algebra.TensorProduct.algebraMap_apply]
        change (σ : L →+* L).mapMatrix (ε (σA (ε.symm (algebraMap L _ c)))) = algebraMap L _ c
        rw [ε.symm.commutes, hσA, ε.commutes]
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.algebraMap_eq_diagonal, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.diagonal_apply]
        split_ifs <;> simp }
  obtain ⟨u, hu⟩ := TauCeti.skolemNoether L (AlgHom.id L (Matrix (Fin d) (Fin d) L)) ψ
  refine ⟨u, fun x ↦ ?_⟩
  have h1 : ψ (ε (1 ⊗ₜ[K] x)) = (σ : L →+* L).mapMatrix (ε (1 ⊗ₜ[K] x)) := by
    change (σ : L →+* L).mapMatrix (ε (σA (ε.symm (ε (1 ⊗ₜ[K] x))))) = _
    rw [ε.symm_apply_apply, _root_.Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  rw [← h1]
  simpa using hu (ε (1 ⊗ₜ[K] x))

private lemma exists_homogeneous_mvPolynomial_reducedNorm_of_galois (K L : Type*) {A : Type*}
    [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [Ring A] [Algebra K A] [_root_.Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A]
    (ε : L ⊗[K] A ≃ₐ[L] Matrix (Fin (TauCeti.Algebra.deg K A)) (Fin (TauCeti.Algebra.deg K A)) L)
    {m : ℕ} (b : Module.Basis (Fin m) K A) :
    ∃ F : MvPolynomial (Fin m) K, F.IsHomogeneous (TauCeti.Algebra.deg K A) ∧
      ∀ v : Fin m → K,
        MvPolynomial.eval v F = TauCeti.Algebra.reducedNorm K A (b.equivFun.symm v) := by
  classical
  -- Step 1: form the generic matrix `𝒜` over `MvPolynomial (Fin m) L` and its determinant `P`.
  set d : ℕ := TauCeti.Algebra.deg K A
  have hd_pos : 0 < d := TauCeti.Algebra.deg_pos K A
  have : NeZero d := ⟨hd_pos.ne'⟩
  let B : Fin m → Matrix (Fin d) (Fin d) L := fun k ↦ ε (1 ⊗ₜ[K] b k)
  let ιC : L →+* MvPolynomial (Fin m) L := MvPolynomial.C
  let 𝒜 : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) L) :=
    ∑ k : Fin m, (MvPolynomial.X k : MvPolynomial (Fin m) L) • ιC.mapMatrix (B k)
  have h𝒜_apply (r c : Fin d) :
      𝒜 r c = ∑ k : Fin m, MvPolynomial.C (B k r c) * MvPolynomial.X k := by
    simp [𝒜, ιC, Matrix.sum_apply, smul_eq_mul, mul_comm]
  let P : MvPolynomial (Fin m) L := 𝒜.det
  have hP_hom : P.IsHomogeneous d := by
    have hent (r c : Fin d) : (𝒜 r c).IsHomogeneous 1 := by
      rw [h𝒜_apply]
      exact MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦
        MvPolynomial.isHomogeneous_C_mul_X (B k r c) k
    simpa using MvPolynomial.det_isHomogeneous_of_entries 𝒜 hent
  -- Step 2: show `P` is `Gal(L/K)`-invariant via Skolem–Noether conjugation.
  have hP_gal (σ : L ≃ₐ[K] L) : MvPolynomial.map (σ : L →+* L) P = P := by
    obtain ⟨u, hu⟩ := skolem_noether_matrix_conj ε σ
    let U : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) L) := ιC.mapMatrix u
    let V : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) L) := ιC.mapMatrix ↑u⁻¹
    have hUV : U * V = 1 := by dsimp only [U, V]; rw [← map_mul, Units.mul_inv, map_one]
    have hmap𝒜 : (MvPolynomial.map (σ : L →+* L)).mapMatrix 𝒜 = U * 𝒜 * V := by
      dsimp only [𝒜]; rw [map_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : (MvPolynomial.map (σ : L →+* L)).mapMatrix
          ((MvPolynomial.X k : MvPolynomial (Fin m) L) • ιC.mapMatrix (B k)) =
          (MvPolynomial.X k : MvPolynomial (Fin m) L) •
            ιC.mapMatrix ((σ : L →+* L).mapMatrix (B k)) :=
        Matrix.ext fun r c ↦ by simp [ιC, Matrix.smul_apply, smul_eq_mul]
      rw [hterm, hu (b k), map_mul, map_mul, _root_.Algebra.mul_smul_comm,
        _root_.Algebra.smul_mul_assoc]
    calc MvPolynomial.map (σ : L →+* L) P
      _ = ((MvPolynomial.map (σ : L →+* L)).mapMatrix 𝒜).det :=
          RingHom.map_det (MvPolynomial.map (σ : L →+* L)) 𝒜
      _ = (U * 𝒜 * V).det := by rw [hmap𝒜]
      _ = U.det * P * V.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = P * (U.det * V.det) := by ring
      _ = P * (U * V).det := by rw [Matrix.det_mul]
      _ = P := by rw [hUV, Matrix.det_one, mul_one]
  -- Step 3: descend the coefficients of `P` from `L` to `K` as a homogeneous polynomial `F`.
  have hcoeff_mem (s : Fin m →₀ ℕ) : ∃ c : K, algebraMap K L c = P.coeff s := by
    refine IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ ↦ ?_)
    have h := congr_arg (fun q ↦ q.coeff s) (hP_gal σ)
    rwa [MvPolynomial.coeff_map] at h
  let F : MvPolynomial (Fin m) K :=
    ∑ s ∈ P.support, MvPolynomial.monomial s (Classical.choose (hcoeff_mem s))
  have hF_map : MvPolynomial.map (algebraMap K L) F = P := by
    conv_rhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [MvPolynomial.map_monomial, Classical.choose_spec (hcoeff_mem s)]
  -- Step 4: verify that `F` is homogeneous of degree `d` and evaluates to `reducedNorm K A`.
  refine ⟨F, fun s hs ↦ hP_hom <| by
    rw [← hF_map, MvPolynomial.coeff_map]
    exact fun h0 ↦ hs ((RingHom.injective (algebraMap K L)) (h0.trans (map_zero _).symm)),
    fun v ↦ ?_⟩
  apply (algebraMap K L).injective
  have hev_F :
      algebraMap K L (MvPolynomial.eval v F) = MvPolynomial.eval (algebraMap K L ∘ v) P := by
    rw [← hF_map, MvPolynomial.eval_map, MvPolynomial.eval₂_comp]
  rw [hev_F, TauCeti.Algebra.algebraMap_reducedNorm_eq_det K ε (b.equivFun.symm v)]
  have hmat : (MvPolynomial.eval (algebraMap K L ∘ v)).mapMatrix 𝒜 =
      ε (1 ⊗ₜ[K] b.equivFun.symm v) := by
    have hz_eq : ε (1 ⊗ₜ[K] b.equivFun.symm v) = ∑ k : Fin m, algebraMap K L (v k) • B k := by
      rw [b.equivFun_symm_apply, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have htmul : (1 : L) ⊗ₜ[K] (v k • b k) =
          (algebraMap K L (v k)) • ((1 : L) ⊗ₜ[K] b k) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
          _root_.Algebra.smul_def, mul_one]
      exact (congrArg ε htmul).trans (ε.toLinearMap.map_smul _ _)
    rw [hz_eq]
    refine Matrix.ext fun r c ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h𝒜_apply, map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Function.comp_apply, mul_comm]
  rw [← hmat, ← RingHom.map_det]

/-- **Homogeneous Polynomiality of the Reduced Norm**: in any `K`-basis
`b : Module.Basis (Fin m) K A` of a finite-dimensional central simple `K`-algebra `A`,
`TauCeti.Algebra.reducedNorm K A` is represented by a homogeneous polynomial
`F : MvPolynomial (Fin m) K` of degree `TauCeti.Algebra.deg K A`. -/
theorem Algebra.exists_homogeneous_mvPolynomial_reducedNorm (K : Type*) {A : Type*}
    [Field K] [Ring A] [Algebra K A] [_root_.Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] {m : ℕ} (b : Module.Basis (Fin m) K A) :
    ∃ F : MvPolynomial (Fin m) K, F.IsHomogeneous (TauCeti.Algebra.deg K A) ∧
      ∀ v : Fin m → K,
        MvPolynomial.eval v F = TauCeti.Algebra.reducedNorm K A (b.equivFun.symm v) := by
  obtain ⟨L, _, _, hLsplit⟩ := TauCeti.Algebra.exists_finiteGalois_splittingField K A
  obtain ⟨ε⟩ := hLsplit.nonempty_algEquiv_matrix_deg K A ↥L
  exact exists_homogeneous_mvPolynomial_reducedNorm_of_galois K ↥L ε b

/-- Over a $C_1$ field `K`, every finite-dimensional central simple `K`-algebra `A` is `K`-algebra
isomorphic to `Matrix (Fin (TauCeti.Algebra.deg K A)) (Fin (TauCeti.Algebra.deg K A)) K`. -/
theorem Field.IsC1.nonempty_algEquiv_matrix_deg {K : Type u} {A : Type v} [Field K] [Field.IsC1 K]
    [Ring A] [Algebra K A] [_root_.Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    Nonempty (A ≃ₐ[K] Matrix (Fin (TauCeti.Algebra.deg K A)) (Fin (TauCeti.Algebra.deg K A)) K) :=
  let ⟨e⟩ := (Field.IsC1.isSplittingField_self (K := K) (A := A)).nonempty_algEquiv_matrix_deg K A K
  ⟨(_root_.Algebra.TensorProduct.lid K A).symm.trans e⟩

/-- Over a $C_1$ field `K`, `TauCeti.Algebra.reducedNorm K A` is surjective. -/
theorem Field.IsC1.surjective_reducedNorm {K : Type u} {A : Type v} [Field K] [Field.IsC1 K]
    [Ring A] [Algebra K A] [_root_.Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    Function.Surjective (TauCeti.Algebra.reducedNorm K A) := by
  classical
  obtain ⟨e⟩ := Field.IsC1.nonempty_algEquiv_matrix_deg (K := K) (A := A)
  have hd_pos : 0 < TauCeti.Algebra.deg K A := TauCeti.Algebra.deg_pos K A
  have : NeZero (TauCeti.Algebra.deg K A) := ⟨hd_pos.ne'⟩
  let i₀ : Fin (TauCeti.Algebra.deg K A) := ⟨0, hd_pos⟩
  intro c
  refine ⟨e.symm (Matrix.diagonal (Function.update (fun _ ↦ (1 : K)) i₀ c)), ?_⟩
  rw [← TauCeti.Algebra.reducedNorm_algEquiv K e, e.apply_symm_apply,
    TauCeti.Algebra.reducedNorm_matrix, Matrix.det_diagonal,
    Finset.prod_update_of_mem (Finset.mem_univ i₀)]
  simp

/-- Over a $C_1$ field `K`, `TauCeti.Algebra.reducedNormUnits K A` is surjective. -/
theorem Field.IsC1.surjective_reducedNormUnits {K : Type u} {A : Type v} [Field K] [Field.IsC1 K]
    [Ring A] [Algebra K A] [_root_.Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    Function.Surjective (TauCeti.Algebra.reducedNormUnits K A) := fun u ↦ by
  obtain ⟨a, ha⟩ := Field.IsC1.surjective_reducedNorm (K := K) (A := A) (u : K)
  have ha_unit : IsUnit a :=
    (TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero K a).mpr (ha.symm ▸ u.ne_zero)
  obtain ⟨w, rfl⟩ := ha_unit
  exact ⟨w, Units.ext (by simpa [TauCeti.Algebra.val_reducedNormUnits] using ha)⟩

/-- Negative non-$C_1$ witness: `TauCeti.Algebra.reducedNorm ℝ (Quaternion ℝ)` is not surjective
onto `ℝ` (its image is contained in `[0, ∞)`). -/
theorem Algebra.not_surjective_reducedNorm_quaternion_real :
    ¬ Function.Surjective (TauCeti.Algebra.reducedNorm ℝ (Quaternion ℝ)) := by
  intro hsurj
  obtain ⟨q, hq⟩ := hsurj (-1)
  have hnonneg : 0 ≤ TauCeti.Algebra.reducedNorm ℝ (Quaternion ℝ) q := by
    rw [TauCeti.Algebra.reducedNorm_quaternionAlgebra]
    rw [QuaternionAlgebra.normForm_apply_coordinates]
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  linarith

end ReducedNormOverC1

/-! ### Cohomological dimension `cd_ℓ(G_K) ≤ 1` for $C_1$ fields -/

section CohomologicalDimension

open TauCeti TauCeti.ContCohomology

private theorem subsingleton_H2_unitsCoeff_fixingSubgroup {K : Type u} [Field K] [Field.IsC1 K]
    {L : Type u} [Field L] [Algebra K L] [_root_.Algebra.IsAlgebraic K L]
    (σ : L →ₐ[K] SeparableClosure K) :
    Subsingleton (H2 ↥σ.fieldRange.fixingSubgroup (UnitsCoeff K)) := by
  have : Field.IsC1 L := Field.IsC1.of_isAlgebraic (K := K) (L := L)
  have hH2L := Field.IsC1.subsingleton_H2_unitsCoeff L
  refine (explicitMap2Equiv (↥σ.fieldRange.fixingSubgroup) (UnitsCoeff K) (AbsoluteGaloisGroup L)
    (UnitsCoeff L) (absoluteGaloisGroupEquivFixingSubgroup K L σ)
    (Units.mapEquiv (separableClosureRingEquiv K L σ).symm.toMulEquiv).toAdditive
    continuous_of_discreteTopology continuous_of_discreteTopology fun g m ↦ ?_).toEquiv
    |>.subsingleton_congr.2 hH2L
  refine Additive.toMul.injective (Units.ext ?_)
  rw [Subgroup.smul_def (α := UnitsCoeff K), Additive.toMul_smul]
  simp only [MulEquiv.toAdditive_apply_apply, toMul_ofMul, Additive.toMul_smul]
  simp [AlgEquiv.smul_units_def]

private theorem subsingleton_H2_unitsCoeff_of_isClosed {K : Type u} [Field K] [Field.IsC1 K]
    (N : Subgroup (AbsoluteGaloisGroup K))
    (hN : IsClosed (N : Set (AbsoluteGaloisGroup K))) :
    Subsingleton (H2 N (UnitsCoeff K)) := by
  have h : (IntermediateField.fixedField N).val.fieldRange.fixingSubgroup = N := by
    rw [IntermediateField.fieldRange_val]
    exact InfiniteGalois.fixingSubgroup_fixedField ⟨N, hN⟩
  rw [← h]
  exact subsingleton_H2_unitsCoeff_fixingSubgroup (IntermediateField.fixedField N).val

/-- **Serre's cohomological dimension theorem for $C_1$ fields**: for every prime `ℓ` invertible
in a $C_1$ field `K : Type u`, `cd_ℓ(Gal(Kˢ/K)) ≤ 1` (for discrete torsion modules in `Type u`). -/
theorem Field.IsC1.cohomologicalDimensionAt_absoluteGaloisGroup_le_one {K : Type u} [Field K]
    [Field.IsC1 K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup K) ≤ 1 := by
  have : LocallyCompactSpace (AbsoluteGaloisGroup K) :=
    have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
    have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
      ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
    WeaklyLocallyCompactSpace.locallyCompactSpace
  obtain ⟨P, hP⟩ := exists_isProPSylow ℓ (AbsoluteGaloisGroup K)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  have : LocallyCompactSpace P := hP.isClosed.locallyCompactSpace
  rw [hP.cohomologicalDimensionAt_eq]
  refine (hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 1).2 ?_
  refine (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
    (KummerCoeff K ℓ) (natCard_kummerCoeff hℓ)
    (smul_kummerCoeff_eq_self_of_isProP hℓ hP.isProP) 2).1 ?_
  refine (explicitH2AddEquivContinuousCohomology P (KummerCoeff K ℓ)).toEquiv.subsingleton_congr.1
    ?_
  have := subsingleton_H2_unitsCoeff_of_isClosed P hP.isClosed
  exact (explicitCoeff2_kummerShortExact_restrict_incl_injective K hℓ P hP.isClosed).subsingleton

/-- **Serre's cohomological dimension theorem on Mathlib's `Field.absoluteGaloisGroup K`**:
`cd_ℓ(G_K) ≤ 1` (for discrete torsion modules in `Type u`) for every prime `ℓ` invertible in a
$C_1$ field `K : Type u`. -/
theorem Field.IsC1.cohomologicalDimensionAt_fieldAbsoluteGaloisGroup_le_one {K : Type u} [Field K]
    [Field.IsC1 K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    TauCeti.cohomologicalDimensionAt.{u} ℓ (Field.absoluteGaloisGroup K) ≤ 1 := by
  rw [TauCeti.cohomologicalDimensionAt_congr (TauCeti.absoluteGaloisGroupRestrictEquiv K)]
  exact Field.IsC1.cohomologicalDimensionAt_absoluteGaloisGroup_le_one hℓ

/-- Every $C_1$ field `K : Type u` of characteristic zero satisfies `cd(G_K) ≤ 1` (for discrete
torsion modules in `Type u`). -/
theorem Field.IsC1.cohomologicalDimension_absoluteGaloisGroup_le_one_of_charZero {K : Type u}
    [Field K] [Field.IsC1 K] [CharZero K] :
    TauCeti.cohomologicalDimension.{u} (TauCeti.AbsoluteGaloisGroup K) ≤ 1 := by
  change TauCeti.cohomologicalDimension.{u} (TauCeti.AbsoluteGaloisGroup K) ≤ ((1 : ℕ) : ℕ∞)
  rw [TauCeti.cohomologicalDimension_le_iff]
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  rw [← TauCeti.cohomologicalDimensionAt_le_iff]
  exact Field.IsC1.cohomologicalDimensionAt_absoluteGaloisGroup_le_one
    (Nat.cast_ne_zero.2 hq.ne_zero).isUnit

/-- The rational function field `RatFunc k` over an algebraically closed field `k : Type u` of
characteristic zero satisfies `cd(G_{k(t)}) ≤ 1` (for discrete torsion modules in `Type u`). -/
theorem IsAlgClosed.cohomologicalDimension_absoluteGaloisGroup_ratFunc_le_one_of_charZero
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    TauCeti.cohomologicalDimension.{u} (TauCeti.AbsoluteGaloisGroup (RatFunc k)) ≤ 1 :=
  Field.IsC1.cohomologicalDimension_absoluteGaloisGroup_le_one_of_charZero

end CohomologicalDimension

/-! ### Concrete witnesses -/

section Witnesses

/-- The rational function field over `ℚ̄` has trivial Brauer group. -/
theorem RatFunc.subsingleton_brauerGroup_algebraicClosure_rat :
    Subsingleton (BrauerGroup (RatFunc (AlgebraicClosure ℚ))) :=
  IsAlgClosed.subsingleton_brauerGroup_ratFunc (AlgebraicClosure ℚ)

/-- The absolute Galois group of `ℚ̄(t)` has cohomological dimension at most `1`. -/
theorem RatFunc.cohomologicalDimension_absoluteGaloisGroup_algebraicClosure_rat_le_one :
    TauCeti.cohomologicalDimension.{0}
      (TauCeti.AbsoluteGaloisGroup (RatFunc (AlgebraicClosure ℚ))) ≤ 1 :=
  IsAlgClosed.cohomologicalDimension_absoluteGaloisGroup_ratFunc_le_one_of_charZero
    (AlgebraicClosure ℚ)

/-- Contrast witness: `ℝ` is not $C_1$ and has a nontrivial Brauer group (witnessed by Hamilton's
quaternions `Quaternion ℝ`). -/
theorem Real.not_isC1_and_nontrivial_brauerGroup :
    ¬ Field.IsC1 ℝ ∧ Nontrivial (BrauerGroup.{0, 0} ℝ) :=
  ⟨Real.not_isC1, TauCeti.Quaternion.nontrivial_brauerGroup⟩

end Witnesses

end PaperLib

end
