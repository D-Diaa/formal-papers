/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Topology.NoetherianSpace
public import TauCeti.AlgebraicGeometry.AffineScheme
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedPoints
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.Topology.KrullDimension.Basic
public import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.AffineBertini

/-!
# Projective Space Charts, Centered Embeddings, Smoothness, and Hypersurface Slices

This module builds the projective-geometry foundation for Bertini slicing over an algebraically
closed field `K`:

1. Standard affine charts `projSpaceAwayEquiv` and `projSpaceChartIso` on
   `projSpace K n = Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)`, together with the
   origin `coordPointZero K n = [1 : 0 : … : 0]`.
2. `exists_centered_projSpace_embedding`: every projective `K`-scheme with a `K`-rational point
   `x₀` embeds as a closed subscheme of some `projSpace K N` carrying `x₀` to `coordPointZero K N`.
3. `mem_smoothLocus_iff_isRegularLocalRing_stalk` and topological Krull-dimension drop lemmas for
   closed subsets in Noetherian sober spaces (`closedSetDimLe`,
   `closedSetDimLe_singularLocus_of_isNormalScheme`, `closedSetDimLe_inter_of_avoid_genericPoints`).
4. Pullback slices along homogeneous ideals (`homogIdealClosedIncl`, `hypersurfaceSlice`) and
   their affine chart identifications (`homogIdealSlice_chart_iso`, `hypersurfaceSlice_chart_iso`).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open HomogeneousLocalization Opposite TopologicalSpace
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section ProjSpaceBasic

/-- The standard total-degree grading on `K[X₀, …, Xₙ]`. -/
abbrev projSpaceGraded (K : Type u) [CommRing K] (n : ℕ) :
    ℕ → Submodule K (MvPolynomial (Fin (n + 1)) K) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

/-- Projective `n`-space over `K` as `Proj K[X₀, …, Xₙ]`. -/
noncomputable abbrev projSpace (K : Type u) [CommRing K] (n : ℕ) : Scheme.{u} :=
  Proj (projSpaceGraded K n)

/-- Projective `n`-space over `K` as a scheme over `Spec K`. -/
noncomputable instance instOverProjSpace (K : Type u) [CommRing K] (n : ℕ) :
    (projSpace K n).Over (Spec (.of K)) where
  hom := Proj.toSpecCoeff (projSpaceGraded K n)

lemma over_projSpace (K : Type u) [CommRing K] (n : ℕ) :
    projSpace K n ↘ Spec (.of K) = Proj.toSpecCoeff (projSpaceGraded K n) :=
  rfl

/-- Every degree-zero polynomial is scalar, so `(projSpaceGraded K n 0)` is integral over `K`. -/
instance instIsIntegralProjSpaceGradedZero (K : Type u) [CommRing K] (n : ℕ) :
    Algebra.IsIntegral K (projSpaceGraded K n 0) := by
  refine Algebra.isIntegral_of_surjective fun ⟨p, hp⟩ ↦ ?_
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  refine ⟨p.coeff 0, Subtype.ext ?_⟩
  change MvPolynomial.C (p.coeff 0) = p
  conv_rhs => rw [MvPolynomial.as_sum p]
  have hsub : p.support ⊆ {0} := by
    intro s hs
    rw [Finset.mem_singleton]
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hs)
    ext j
    have h0 : ∑ i : Fin (n + 1), s i = 0 := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
    exact Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
  by_cases h0 : (0 : Fin (n + 1) →₀ ℕ) ∈ p.support
  · have hsupp : p.support = {0} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h0)
    rw [hsupp, Finset.sum_singleton, MvPolynomial.monomial_zero']
  · have hsupp : p.support = ∅ := Finset.eq_empty_of_forall_notMem fun s hs ↦
      h0 (Finset.mem_singleton.mp (hsub hs) ▸ hs)
    rw [hsupp, Finset.sum_empty, MvPolynomial.notMem_support_iff.mp h0, map_zero]

/-- Projective `n`-space over `K` is proper over `Spec K`. -/
instance instIsProperProjSpace (K : Type u) [CommRing K] (n : ℕ) :
    IsProper (projSpace K n ↘ Spec (.of K)) := by
  rw [over_projSpace]
  exact Proj.isProper_toSpecCoeff (projSpaceGraded K n)

lemma X_mem_projSpaceGraded (K : Type u) [CommRing K] (n : ℕ) (l : Fin (n + 1)) :
    (X l : MvPolynomial (Fin (n + 1)) K) ∈ projSpaceGraded K n 1 :=
  MvPolynomial.isHomogeneous_X K l

/-- Coordinate fraction `Xⱼ / Xₗ` in the standard affine chart `K[X₀, …, Xₙ]_(Xₗ)`. -/
noncomputable def projSpaceAwayCoord (K : Type u) [CommRing K] (n : ℕ) (l j : Fin (n + 1)) :
    Away (projSpaceGraded K n) (X l) :=
  Away.mk (projSpaceGraded K n) (X_mem_projSpaceGraded K n l) 1 (X j)
    (by simpa using X_mem_projSpaceGraded K n j)

lemma projSpaceAwayCoord_def (K : Type u) [CommRing K] (n : ℕ) (l j : Fin (n + 1)) :
    projSpaceAwayCoord K n l j = Away.mk (projSpaceGraded K n) (X_mem_projSpaceGraded K n l) 1
      (X j) (by simpa using X_mem_projSpaceGraded K n j) := by
  simp [projSpaceAwayCoord]

lemma projSpaceAwayCoord_self (K : Type u) [CommRing K] (n : ℕ) (l : Fin (n + 1)) :
    projSpaceAwayCoord K n l l = 1 := by
  apply HomogeneousLocalization.val_injective
  simp [projSpaceAwayCoord, Away.val_mk]

private lemma aeval_projSpaceAwayCoord {K : Type u} [CommRing K] {n : ℕ} (l : Fin (n + 1))
    {m : ℕ} {p : MvPolynomial (Fin (n + 1)) K} (hp : p ∈ projSpaceGraded K n m) :
    aeval (projSpaceAwayCoord K n l) p =
      Away.mk (projSpaceGraded K n) (X_mem_projSpaceGraded K n l) m p (by simpa using hp) := by
  let L := Localization.Away (X l : MvPolynomial (Fin (n + 1)) K)
  apply HomogeneousLocalization.val_injective
  change algebraMap (Away (projSpaceGraded K n) (X l)) L (aeval (projSpaceAwayCoord K n l) p) = _
  let a : L := Localization.mk 1 ⟨X l, 1, pow_one _⟩
  have hcoord :
      (algebraMap (Away (projSpaceGraded K n) (X l)) L ∘ projSpaceAwayCoord K n l) =
        fun j ↦ a * algebraMap (MvPolynomial (Fin (n + 1)) K) L (X j) := by
    ext j
    rw [Function.comp_apply, HomogeneousLocalization.algebraMap_apply, projSpaceAwayCoord,
      Away.val_mk, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    congr 1 <;> simp
  have hbase :
      (algebraMap (Away (projSpaceGraded K n) (X l)) L).comp (algebraMap K _) =
        (algebraMap (MvPolynomial (Fin (n + 1)) K) L).comp (algebraMap K _) :=
    (IsScalarTower.algebraMap_eq K _ L).symm.trans (IsScalarTower.algebraMap_eq K _ L)
  have hid : eval₂ (algebraMap K (MvPolynomial (Fin (n + 1)) K)) X p = p := by
    simp [MvPolynomial.algebraMap_eq]
  have hev_p : eval₂ ((algebraMap (MvPolynomial (Fin (n + 1)) K) L).comp (algebraMap K _))
      (fun j ↦ algebraMap (MvPolynomial (Fin (n + 1)) K) L (X j)) p =
      algebraMap (MvPolynomial (Fin (n + 1)) K) L p := by
    change eval₂ ((algebraMap (MvPolynomial (Fin (n + 1)) K) L).comp (algebraMap K _))
      (algebraMap (MvPolynomial (Fin (n + 1)) K) L ∘ X) p = _
    rw [← eval₂_comp_left, hid]
  rw [aeval_def, ← HomogeneousLocalization.algebraMap_apply, eval₂_comp_left, hbase, hcoord,
    ((MvPolynomial.mem_homogeneousSubmodule m p).mp hp).eval₂_const_mul, hev_p,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_pow, Localization.mk_mul]
  congr 1
  · simp
  · exact Subtype.ext (by simp)

/-- The standard chart algebra equivalence `K[X₀, …, Xₙ]_(Xₗ) ≃ₐ[K] K[Y₀, …, Yₙ₋₁]` sending
`p / Xₗᵐ ↦ dehomogenize l p`. -/
noncomputable def projSpaceAwayEquiv (K : Type u) [CommRing K] (n : ℕ) (l : Fin (n + 1)) :
    Away (projSpaceGraded K n) (X l) ≃ₐ[K] MvPolynomial (Fin n) K :=
  let toHom : Away (projSpaceGraded K n) (X l) →ₐ[K] MvPolynomial (Fin n) K :=
    { Away.lift (projSpaceGraded K n) (TauCeti.dehomogenize l).toRingHom (by
        simp [TauCeti.dehomogenize_X]) with
      commutes' := fun c ↦ by
        change Away.lift (projSpaceGraded K n) (TauCeti.dehomogenize l).toRingHom _
          (HomogeneousLocalization.fromZeroRingHom _ _ (algebraMap K _ c)) =
            algebraMap K (MvPolynomial (Fin n) K) c
        have hmk : HomogeneousLocalization.fromZeroRingHom (projSpaceGraded K n) (.powers (X l))
            (algebraMap K (projSpaceGraded K n 0) c) =
            Away.mk (projSpaceGraded K n) (X_mem_projSpaceGraded K n l) 0 (C c) (by simp) := by
          apply HomogeneousLocalization.val_injective
          simp only [Away.val_mk, HomogeneousLocalization.val_fromZeroRingHom]
          rw [← Localization.mk_one_eq_algebraMap]
          exact (Localization.mk_eq_mk_iff.mpr (by simp [Localization.r_iff_exists])).symm
        rw [hmk, Away.lift_mk]
        simp [MvPolynomial.algebraMap_eq] }
  let invHom : MvPolynomial (Fin n) K →ₐ[K] Away (projSpaceGraded K n) (X l) :=
    MvPolynomial.aeval (projSpaceAwayCoord K n l ∘ l.succAbove)
  AlgEquiv.ofAlgHom toHom invHom
    (by ext j; simp [toHom, invHom, projSpaceAwayCoord, Away.lift_mk, TauCeti.dehomogenize_X])
    (by
      apply AlgHom.ext; intro z
      obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective (projSpaceGraded K n)
        (X_mem_projSpaceGraded K n l) z
      have hto : toHom (Away.mk (projSpaceGraded K n) (X_mem_projSpaceGraded K n l) m p hp) =
          TauCeti.dehomogenize l p := by
        dsimp only [toHom]
        change Away.lift (projSpaceGraded K n) (TauCeti.dehomogenize l).toRingHom _ _ = _
        rw [Away.lift_mk]; simp [TauCeti.dehomogenize_X]
      simp only [AlgHom.comp_apply, AlgHom.id_apply, hto, invHom]
      have hins : l.insertNth (1 : Away (projSpaceGraded K n) (X l))
          (projSpaceAwayCoord K n l ∘ l.succAbove) = projSpaceAwayCoord K n l :=
        Fin.insertNth_eq_iff.mpr ⟨(projSpaceAwayCoord_self K n l).symm, rfl⟩
      rw [TauCeti.aeval_dehomogenize, hins, aeval_projSpaceAwayCoord l (by simpa using hp)])

@[simp]
lemma projSpaceAwayEquiv_mk (K : Type u) [CommRing K] (n : ℕ) (l : Fin (n + 1))
    {m : ℕ} {p : MvPolynomial (Fin (n + 1)) K} (hp : p ∈ projSpaceGraded K n (m • 1)) :
    projSpaceAwayEquiv K n l
      (Away.mk (projSpaceGraded K n) (X_mem_projSpaceGraded K n l) m p hp) =
        TauCeti.dehomogenize l p := by
  change Away.lift (projSpaceGraded K n) (TauCeti.dehomogenize l).toRingHom _ _ = _
  rw [Away.lift_mk]; simp [TauCeti.dehomogenize_X]

@[simp]
lemma projSpaceAwayEquiv_symm_X (K : Type u) [CommRing K] (n : ℕ) (l : Fin (n + 1))
    (j : Fin n) :
    (projSpaceAwayEquiv K n l).symm (X j) = projSpaceAwayCoord K n l (l.succAbove j) := by
  change aeval (projSpaceAwayCoord K n l ∘ l.succAbove) (X j) = _; simp

/-- The standard affine chart isomorphism `D₊(Xₗ) ≅ Spec K[Y₀, …, Yₙ₋₁]` in `projSpace K n`. -/
noncomputable def projSpaceChartIso (K : Type u) [CommRing K] (n : ℕ) (l : Fin (n + 1)) :
    (Proj.basicOpen (projSpaceGraded K n) (X l) : Scheme.{u}) ≅
      Spec (.of (MvPolynomial (Fin n) K)) :=
  Proj.basicOpenIsoSpec (projSpaceGraded K n) (X l) (X_mem_projSpaceGraded K n l) one_pos ≪≫
    Scheme.Spec.mapIso (projSpaceAwayEquiv K n l).symm.toRingEquiv.toCommRingCatIso.op

lemma projSpaceChartIso_inv_eq (K : Type u) [CommRing K] (n : ℕ) (l : Fin (n + 1)) :
    (projSpaceChartIso K n l).inv =
      Spec.map (CommRingCat.ofHom (projSpaceAwayEquiv K n l).toRingHom) ≫
        (Proj.basicOpenIsoSpec (projSpaceGraded K n) (X l)
          (X_mem_projSpaceGraded K n l) one_pos).inv := by
  dsimp only [projSpaceChartIso]
  rw [Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op]
  congr 2

lemma projSpaceChartIso_hom_over (K : Type u) [CommRing K] (n : ℕ) (l : Fin (n + 1)) :
    (projSpaceChartIso K n l).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))) =
        (Proj.basicOpen (projSpaceGraded K n) (X l)).ι ≫ (projSpace K n ↘ Spec (.of K)) := by
  have h1 : (projSpaceChartIso K n l).inv ≫
      (Proj.basicOpen (projSpaceGraded K n) (X l)).ι ≫ (projSpace K n ↘ Spec (.of K)) =
        Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))) := by
    rw [projSpaceChartIso_inv_eq, Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc, over_projSpace,
      Proj.awayι_toSpecCoeff, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun c ↦ (projSpaceAwayEquiv K n l).commutes c
  rw [← h1, Iso.hom_inv_id_assoc]

/-- The standard affine charts `D₊(Xₗ)` cover `projSpace K n`. -/
lemma iSup_basicOpen_projSpace_eq_top (K : Type u) [CommRing K] (n : ℕ) :
    ⨆ l : Fin (n + 1), Proj.basicOpen (projSpaceGraded K n) (X l) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top (projSpaceGraded K n) (fun l : Fin (n + 1) ↦ X l) ?_
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd p hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd.ne'
  change p ∈ projSpaceGraded K n (k + 1) at hp
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  rw [MvPolynomial.as_sum p]
  refine Ideal.sum_mem _ fun s hs ↦ ?_
  have hs_deg : ∑ l : Fin (n + 1), s l = k + 1 := by
    have hmem := hp (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hmem
  have hex : ∃ l : Fin (n + 1), 0 < s l := by
    by_contra hall
    push Not at hall
    have h0 : ∑ l : Fin (n + 1), s l = 0 :=
      Finset.sum_eq_zero fun l _ ↦ Nat.eq_zero_of_le_zero (hall l)
    omega
  obtain ⟨l, hl⟩ := hex
  have hmon : monomial s (p.coeff s) =
      monomial (s - Finsupp.single l 1) (p.coeff s) * X l := by
    rw [X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le]
    intro j
    by_cases hjl : j = l
    · subst hjl; simpa using Nat.succ_le_of_lt hl
    · simp [hjl]
  rw [hmon]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)

/-- The origin `[1 : 0 : … : 0]` in `projSpace K n` as a `K`-rational point `Spec K ⟶ ℙⁿ`. -/
noncomputable def coordPointZero (K : Type u) [CommRing K] (n : ℕ) :
    Spec (.of K) ⟶ projSpace K n :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (0 : Fin n → K))) ≫
    (projSpaceChartIso K n 0).inv ≫ (Proj.basicOpen (projSpaceGraded K n) (X 0)).ι

lemma coordPointZero_def (K : Type u) [CommRing K] (n : ℕ) :
    coordPointZero K n = Spec.map (CommRingCat.ofHom (MvPolynomial.eval (0 : Fin n → K))) ≫
      (projSpaceChartIso K n 0).inv ≫ (Proj.basicOpen (projSpaceGraded K n) (X 0)).ι := by
  simp [coordPointZero]

lemma coordPointZero_over (K : Type u) [CommRing K] (n : ℕ) :
    coordPointZero K n ≫ (projSpace K n ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
  rw [coordPointZero_def, Category.assoc, Category.assoc, ← projSpaceChartIso_hom_over,
    Iso.inv_hom_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hid : (MvPolynomial.eval (0 : Fin n → K)).comp
      (algebraMap K (MvPolynomial (Fin n) K)) = RingHom.id K := by
    ext c; simp [MvPolynomial.algebraMap_eq]
  rw [hid, CommRingCat.ofHom_id, Spec.map_id]

/-- A homogeneous polynomial `p` of positive degree vanishes at `coordPointZero K n` iff
`eval (Pi.single 0 1) p = 0`. -/
lemma coordPointZero_apply_mem_iff {K : Type u} [Field K] (n : ℕ) {d : ℕ} (hd : 0 < d)
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p ∈ projSpaceGraded K n d) :
    p ∈ (coordPointZero K n (IsLocalRing.closedPoint K)).asHomogeneousIdeal ↔
      MvPolynomial.eval (Pi.single 0 (1 : K)) p = 0 := by
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  change p ∈ (coordPointZero K n pt).asHomogeneousIdeal ↔ _
  rw [← not_iff_not, ← Proj.mem_basicOpen (𝒜 := projSpaceGraded K n)]
  dsimp only [coordPointZero]
  rw [projSpaceChartIso_inv_eq, Category.assoc, Proj.basicOpenIsoSpec_inv_ι, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, Scheme.Hom.comp_apply,
    ← Scheme.Hom.mem_preimage,
    Proj.awayι_preimage_basicOpen _ (X_mem_projSpaceGraded K n 0) one_pos hp hd]
  let φ : Away (projSpaceGraded K n) (X 0) →+* K :=
    (MvPolynomial.eval (0 : Fin n → K)).comp (projSpaceAwayEquiv K n 0).toRingHom
  have hmem : Spec.map (CommRingCat.ofHom φ) pt ∈
      PrimeSpectrum.basicOpen (Away.isLocalizationElem (X_mem_projSpaceGraded K n 0) hp) ↔
        φ (Away.isLocalizationElem (X_mem_projSpaceGraded K n 0) hp) ≠ 0 := by
    change Away.isLocalizationElem (X_mem_projSpaceGraded K n 0) hp ∉
      (PrimeSpectrum.comap φ (IsLocalRing.closedPoint K)).asIdeal ↔ _
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    change φ (Away.isLocalizationElem (X_mem_projSpaceGraded K n 0) hp) ∉
      IsLocalRing.maximalIdeal K ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  have hval : φ (Away.isLocalizationElem (X_mem_projSpaceGraded K n 0) hp) =
      MvPolynomial.eval (Pi.single 0 (1 : K)) p := by
    have helem : Away.isLocalizationElem (X_mem_projSpaceGraded K n 0) hp =
        Away.mk (projSpaceGraded K n) (X_mem_projSpaceGraded K n 0) d p (by simpa using hp) := by
      apply HomogeneousLocalization.val_injective
      simp [Away.isLocalizationElem, Away.val_mk]
    rw [helem]
    change MvPolynomial.eval (0 : Fin n → K) (projSpaceAwayEquiv K n 0
      (Away.mk (projSpaceGraded K n) (X_mem_projSpaceGraded K n 0) d p _)) = _
    rw [projSpaceAwayEquiv_mk]
    have hzero : (0 : Fin (n + 1)).insertNth (1 : K) (0 : Fin n → K) =
        (Pi.single (0 : Fin (n + 1)) (1 : K) : Fin (n + 1) → K) := by
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp
      · simp [Fin.succ_ne_zero]
    change MvPolynomial.aeval (0 : Fin n → K) (TauCeti.dehomogenize 0 p) = _
    rw [TauCeti.aeval_dehomogenize, hzero]
    rfl
  rw [← hval]
  exact hmem

/-- Every point of `projSpace K n` other than `coordPointZero K n` fails to vanish on some
coordinate `X j.succ` (`j : Fin n`). -/
lemma exists_X_succ_notMem_of_ne_coordPointZero {K : Type u} [Field K] {n : ℕ}
    {z : projSpace K n} (hz : z ≠ coordPointZero K n (IsLocalRing.closedPoint K)) :
    ∃ j : Fin n, (X j.succ : MvPolynomial (Fin (n + 1)) K) ∉ z.asHomogeneousIdeal := by
  by_contra hall
  push Not at hall
  have hX0 : (X 0 : MvPolynomial (Fin (n + 1)) K) ∉ z.asHomogeneousIdeal := by
    intro h0
    have hcov := iSup_basicOpen_projSpace_eq_top K n
    have hz_mem : z ∈ ⨆ l : Fin (n + 1), Proj.basicOpen (projSpaceGraded K n) (X l) := by
      rw [hcov]; trivial
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hz_mem
    refine Fin.cases ?_ (fun j ↦ ?_) l hl
    · exact fun h ↦ h h0
    · exact fun h ↦ h (hall j)
  apply hz
  refine ProjectiveSpectrum.ext_of_mem_pos fun d hd p hp ↦ ?_
  rw [coordPointZero_apply_mem_iff n hd hp]
  have hsub : p - C (MvPolynomial.eval (Pi.single 0 (1 : K)) p) * X 0 ^ d ∈
      z.asHomogeneousIdeal.toIdeal := by
    have hspan : p - C (MvPolynomial.eval (Pi.single 0 (1 : K)) p) * X 0 ^ d ∈
        Ideal.span (Set.range (fun j : Fin n ↦ (X j.succ : MvPolynomial (Fin (n + 1)) K))) := by
      have hp' : p.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d p).mp hp
      rw [MvPolynomial.as_sum p]
      have hterm : ∀ s ∈ p.support,
          monomial s (p.coeff s) -
            C (MvPolynomial.eval (Pi.single 0 (1 : K))
              (monomial s (p.coeff s))) * X 0 ^ d ∈
              Ideal.span
                (Set.range (fun j : Fin n ↦ (X j.succ : MvPolynomial (Fin (n + 1)) K))) := by
        intro s hs
        by_cases hall0 : ∀ j : Fin n, s j.succ = 0
        · have hs0 : s 0 = d := by
            have hdeg := hp' (MvPolynomial.mem_support_iff.mp hs)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
              Fin.sum_univ_succ] at hdeg
            have hrest : ∑ j : Fin n, s j.succ = 0 := Finset.sum_eq_zero fun j _ ↦ hall0 j
            simpa [hrest] using hdeg
          have hseq : s = Finsupp.single 0 d := by
            ext l
            refine Fin.cases ?_ (fun j ↦ ?_) l
            · simp [hs0]
            · simp [hall0 j, Fin.succ_ne_zero]
          have heq : monomial s (p.coeff s) = C (p.coeff s) * X 0 ^ d := by
            rw [hseq, C_mul_X_pow_eq_monomial]
          have hev : MvPolynomial.eval (Pi.single 0 (1 : K))
              (monomial s (p.coeff s)) = p.coeff s := by
            rw [heq, map_mul, eval_C, map_pow, eval_X, Pi.single_eq_same, one_pow, mul_one]
          rw [hev, heq, sub_self]
          exact Ideal.zero_mem _
        · push Not at hall0
          obtain ⟨j, hj⟩ := hall0
          have hev0 : MvPolynomial.eval (Pi.single 0 (1 : K)) (monomial s (p.coeff s)) = 0 := by
            rw [eval_monomial]
            refine mul_eq_zero_of_right _ ?_
            rw [Finsupp.prod_eq_zero_iff]
            exact ⟨j.succ, Finsupp.mem_support_iff.mpr hj, by simp [Fin.succ_ne_zero, hj]⟩
          rw [hev0, map_zero, zero_mul, sub_zero]
          have hmon : monomial s (p.coeff s) =
              monomial (s - Finsupp.single j.succ 1) (p.coeff s) * X j.succ := by
            rw [X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le]
            intro l
            by_cases hlj : l = j.succ
            · subst hlj; simpa using Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj)
            · simp [hlj]
          rw [hmon]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
      have hsum : (∑ s ∈ p.support, monomial s (p.coeff s)) -
          C (MvPolynomial.eval (Pi.single 0 (1 : K))
            (∑ s ∈ p.support, monomial s (p.coeff s))) * X 0 ^ d =
          ∑ s ∈ p.support, (monomial s (p.coeff s) -
            C (MvPolynomial.eval (Pi.single 0 (1 : K))
              (monomial s (p.coeff s))) * X 0 ^ d) := by
        rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [hsum]
      exact Ideal.sum_mem _ hterm
    refine (Ideal.span_le.mpr ?_) hspan
    rintro _ ⟨j, rfl⟩
    exact hall j
  constructor
  · intro hpz
    have hmul : C (MvPolynomial.eval (Pi.single 0 (1 : K)) p) * X 0 ^ d ∈
        z.asHomogeneousIdeal.toIdeal := by
      have h := z.asHomogeneousIdeal.toIdeal.sub_mem hpz hsub
      simpa using h
    rcases z.isPrime.mem_or_mem hmul with hC | hpow
    · by_contra hne
      exact z.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hC ((isUnit_iff_ne_zero.mpr hne).map C))
    · exact False.elim (hX0 (z.isPrime.mem_of_pow_mem d hpow))
  · intro hev0
    rw [hev0, map_zero, zero_mul, sub_zero] at hsub
    exact hsub

end ProjSpaceBasic

section CenteredEmbedding

/-- Two `K`-sections of a scheme `Z` over `Spec K` that agree on the unique point of `Spec K`
are equal as morphisms of schemes. -/
lemma section_eq_of_apply_eq {K : Type u} [Field K] {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    {s₁ s₂ : Spec (.of K) ⟶ Z}
    (hs₁ : s₁ ≫ (Z ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hs₂ : s₂ ≫ (Z ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hpt : s₁ (IsLocalRing.closedPoint K) = s₂ (IsLocalRing.closedPoint K)) : s₁ = s₂ := by
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  let z : Z := s₁ pt
  obtain ⟨U, hUaff, hzU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top z)
  have hsub₁ : Set.range s₁ ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t pt]
    exact hzU
  have hsub₂ : Set.range s₂ ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t pt, ← hpt]
    exact hzU
  let t₁ : Spec (.of K) ⟶ Spec Γ(Z, U) :=
    IsOpenImmersion.lift U.ι s₁ hsub₁ ≫ hUaff.isoSpec.hom
  let t₂ : Spec (.of K) ⟶ Spec Γ(Z, U) :=
    IsOpenImmersion.lift U.ι s₂ hsub₂ ≫ hUaff.isoSpec.hom
  have ht₁_fac : t₁ ≫ hUaff.fromSpec = s₁ := by
    dsimp only [t₁]
    rw [Category.assoc, hUaff.isoSpec_hom_fromSpec, IsOpenImmersion.lift_fac]
  have ht₂_fac : t₂ ≫ hUaff.fromSpec = s₂ := by
    dsimp only [t₂]
    rw [Category.assoc, hUaff.isoSpec_hom_fromSpec, IsOpenImmersion.lift_fac]
  suffices hteq : t₁ = t₂ by rw [← ht₁_fac, ← ht₂_fac, hteq]
  obtain ⟨φ₁, hφ₁⟩ := Spec.map_surjective t₁
  obtain ⟨φ₂, hφ₂⟩ := Spec.map_surjective t₂
  rw [← hφ₁, ← hφ₂]
  congr 1
  let ιK : CommRingCat.of K ⟶ Γ(Z, U) := (Z.baseRingToStructurePresheaf K).app (op U)
  have hbase : hUaff.fromSpec ≫ (Z ↘ Spec (.of K)) = Spec.map ιK := by
    rw [hUaff.fromSpec_comp_eq_SpecMap (Z ↘ Spec (.of K)),
      ← Scheme.baseRingToStructurePresheaf_app_eq_appLE K Z U]
  have hsec₁ : ιK ≫ φ₁ = 𝟙 (CommRingCat.of K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hφ₁, ← hbase, ← Category.assoc, ht₁_fac, hs₁]
  have hsec₂ : ιK ≫ φ₂ = 𝟙 (CommRingCat.of K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hφ₂, ← hbase, ← Category.assoc, ht₂_fac, hs₂]
  have hker : RingHom.ker φ₁.hom = RingHom.ker φ₂.hom := by
    have ht_pt : t₁ pt = t₂ pt := by
      apply hUaff.fromSpec.isOpenEmbedding.injective
      change (t₁ ≫ hUaff.fromSpec) pt = (t₂ ≫ hUaff.fromSpec) pt
      rw [ht₁_fac, ht₂_fac, hpt]
    rw [← hφ₁, ← hφ₂] at ht_pt
    ext a
    have hmem := congrArg (fun p : PrimeSpectrum Γ(Z, U) ↦ a ∈ p.asIdeal) ht_pt
    change φ₁.hom a = 0 ↔ φ₂.hom a = 0
    have h1 : a ∈ ((Spec.map φ₁) pt).asIdeal ↔ φ₁.hom a = 0 := by
      change φ₁.hom a ∈ IsLocalRing.maximalIdeal K ↔ _
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    have h2 : a ∈ ((Spec.map φ₂) pt).asIdeal ↔ φ₂.hom a = 0 := by
      change φ₂.hom a ∈ IsLocalRing.maximalIdeal K ↔ _
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    exact h1.symm.trans ((iff_of_eq hmem).trans h2)
  ext a
  have hsub_mem : a - ιK.hom (φ₁.hom a) ∈ RingHom.ker φ₁.hom := by
    rw [RingHom.mem_ker, map_sub, ← RingHom.comp_apply, ← CommRingCat.hom_comp, hsec₁]
    simp
  rw [hker, RingHom.mem_ker, map_sub, ← RingHom.comp_apply, ← CommRingCat.hom_comp,
    hsec₂] at hsub_mem
  exact sub_eq_zero.mp hsub_mem |>.symm

/-- **Centered projective embedding**: every projective scheme `X` over an algebraically closed
field `K` with a `K`-rational point `x₀ : Spec K ⟶ X` admits a closed immersion `i_X : X ⟶ ℙᴺ`
over `Spec K` sending `x₀` to `coordPointZero K N = [1 : 0 : … : 0]`. -/
theorem exists_centered_projSpace_embedding {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K]
    (x₀ : Spec (.of K) ⟶ X) (hx₀ : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    ∃ (N : ℕ) (i_X : X ⟶ projSpace K N),
      IsClosedImmersion i_X ∧ i_X.IsOver (Spec (.of K)) ∧ x₀ ≫ i_X = coordPointZero K N := by
  obtain ⟨M, _, _, _, f, hf_cl, hf_over⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := K) (X := X)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  have hx₀_f_over : (x₀ ≫ f) ≫ (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M) ↘
      Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    rw [Category.assoc, hf_over.comp_over, hx₀]
  let x : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M) :=
    (x₀ ≫ f) (IsLocalRing.closedPoint K)
  have hx_cl : IsClosed ({x} : Set _) := isClosed_singleton_of_section hx₀_f_over
  obtain ⟨v, hv_ne, hv_iff⟩ :=
    ProjectiveSpectrum.exists_ne_zero_forall_mem_symmetricAlgebra_iff_of_isClosed x hx_cl
  obtain ⟨m₀, hm₀_ne⟩ : ∃ m : M, v m ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (LinearMap.ext hall)
  let e₀ : M := (v m₀)⁻¹ • m₀
  have he₀ : v e₀ = 1 := by simp [e₀, hm₀_ne]
  let W : Submodule K M := LinearMap.ker v
  let bW := Module.Basis.ofVectorSpace K W
  have hfinW : Module.Finite K W := inferInstance
  let N : ℕ := Module.finrank K W
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex K W) = N := by
    rw [← Module.finrank_eq_card_basis bW]
  let eIdx : Fin N ≃ Module.Basis.ofVectorSpaceIndex K W :=
    (finCongr hcard.symm).trans (Fintype.equivFin (Module.Basis.ofVectorSpaceIndex K W)).symm
  let b : Module.Basis (Fin (N + 1)) K M := by
    let u : Fin (N + 1) → M := Fin.cons e₀ (fun j ↦ (bW (eIdx j) : M))
    have hli : LinearIndependent K u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 = 0 := by
        have hv0 := congrArg v hc
        rw [map_sum, map_zero, Fin.sum_univ_succ] at hv0
        have hrest : ∑ j : Fin N, v (c j.succ • u j.succ) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [map_smul, show v (u j.succ) = 0 from (bW (eIdx j)).2, smul_zero]
        simpa [u, he₀, hrest] using hv0
      have hrest_eq : ∑ j : Fin N, c j.succ • bW (eIdx j) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        simpa [u, h0, Fin.sum_univ_succ] using hc
      have hliW : LinearIndependent K (bW ∘ eIdx) :=
        bW.linearIndependent.comp eIdx eIdx.injective
      have hsucc : ∀ j : Fin N, c j.succ = 0 :=
        Fintype.linearIndependent_iff.mp hliW (fun j ↦ c j.succ) hrest_eq
      intro i
      exact Fin.cases h0 hsucc i
    have hsp : ⊤ ≤ Submodule.span K (Set.range u) := by
      intro m _
      have hm_ker : m - v m • e₀ ∈ W := by
        simp [W, he₀]
      have hm_spanW :
          m - v m • e₀ ∈ Submodule.span K (Set.range (fun j : Fin N ↦ (bW (eIdx j) : M))) := by
        have hmem : (⟨m - v m • e₀, hm_ker⟩ : W) ∈ Submodule.span K (Set.range (bW ∘ eIdx)) := by
          rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, bW.span_eq]
          trivial
        have hmap := Submodule.mem_map_of_mem (f := W.subtype) hmem
        rw [Submodule.map_span, ← Set.range_comp] at hmap
        exact hmap
      have he₀_mem : v m • e₀ ∈ Submodule.span K (Set.range u) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      have hsub : Submodule.span K (Set.range (fun j : Fin N ↦ (bW (eIdx j) : M))) ≤
          Submodule.span K (Set.range u) :=
        Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.succ, rfl⟩)
      have hadd := Submodule.add_mem _ (hsub hm_spanW) he₀_mem
      simpa using hadd
    exact Module.Basis.mk hli hsp
  have hb0 : b 0 = e₀ := by simp [b]
  have hbsucc : ∀ j : Fin N, v (b j.succ) = 0 := fun j ↦ by
    simp [b]
  let eqv := SymmetricAlgebra.equivMvPolynomial b
  let gFwd : TauCeti.SymmetricAlgebra.homogeneousSubmodule K M →+*ᵍ projSpaceGraded K N :=
    { toRingHom := eqv.toRingHom
      map_mem := fun {n p} hp ↦
        (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K M b n p).mpr hp }
  let gInv : projSpaceGraded K N →+*ᵍ TauCeti.SymmetricAlgebra.homogeneousSubmodule K M :=
    { toRingHom := eqv.symm.toRingHom
      map_mem := fun {n p} hp ↦ by
        change eqv.symm p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K M n
        rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K M b n (eqv.symm p)]
        simpa [eqv] using hp }
  have hfg : Function.RightInverse gInv gFwd := fun p ↦ eqv.apply_symm_apply p
  have hgf : Function.LeftInverse gInv gFwd := fun s ↦ eqv.symm_apply_apply s
  let isoProj : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M) ≅ projSpace K N :=
    (Proj.mapIso gFwd gInv hfg hgf).symm
  have hiso_over : isoProj.hom.IsOver (Spec (.of K)) := by
    rw [Scheme.Hom.isOver_iff]
    dsimp only [isoProj]
    rw [Iso.symm_hom, Proj.mapIso_inv, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, over_projSpace, Proj.toSpecCoeff_def,
      Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    change eqv.symm (C c) = algebraMap K (SymmetricAlgebra K M) c
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  let i_X : X ⟶ projSpace K N := f ≫ isoProj.hom
  have hi_over : i_X.IsOver (Spec (.of K)) := inferInstance
  have hi_cl : IsClosedImmersion i_X := inferInstance
  have hpt : (x₀ ≫ i_X) (IsLocalRing.closedPoint K) =
      coordPointZero K N (IsLocalRing.closedPoint K) := by
    refine ProjectiveSpectrum.ext_of_mem_pos fun d hd p hp ↦ ?_
    rw [coordPointZero_apply_mem_iff N hd hp]
    change p ∈ (isoProj.hom x).asHomogeneousIdeal ↔ _
    have hmem_iso : p ∈ (isoProj.hom x).asHomogeneousIdeal ↔
        gInv p ∈ x.asHomogeneousIdeal := by
      dsimp only [isoProj]
      rw [Iso.symm_hom, Proj.mapIso_inv]
      rfl
    rw [hmem_iso, hv_iff d hd (gInv p) (gInv.map_mem hp)]
    have hlift : SymmetricAlgebra.lift v (eqv.symm p) =
        MvPolynomial.eval (Pi.single 0 (1 : K)) p := by
      have hcomp : (SymmetricAlgebra.lift v).comp eqv.symm.toAlgHom =
          MvPolynomial.aeval (Pi.single 0 (1 : K)) := by
        ext j
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.aeval_X, eqv]
        have hX : (SymmetricAlgebra.equivMvPolynomial b).symm (MvPolynomial.X j) =
            SymmetricAlgebra.ι K M (b j) := by
          apply (SymmetricAlgebra.equivMvPolynomial b).injective
          simp
        rw [hX, SymmetricAlgebra.lift_ι_apply]
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp [hb0, he₀]
        · simp [hbsucc k, Fin.succ_ne_zero]
      exact AlgHom.congr_fun hcomp p
    simpa [gInv] using Iff.of_eq (congrArg (· = 0) hlift)
  have hx₀_eq : x₀ ≫ i_X = coordPointZero K N :=
    section_eq_of_apply_eq
      (by rw [Category.assoc, hi_over.comp_over, hx₀])
      (coordPointZero_over K N) hpt
  exact ⟨N, i_X, hi_cl, hi_over, hx₀_eq⟩

end CenteredEmbedding

section SmoothRegularDim

/-- Over an algebraically closed field `K`, a point of a scheme locally of finite type over `Spec K`
lies in the smooth locus if and only if its stalk is a regular local ring. -/
lemma mem_smoothLocus_iff_isRegularLocalRing_stalk {K : Type u} [Field K] [IsAlgClosed K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))] (y : Y) :
    y ∈ (Y ↘ Spec (.of K)).smoothLocus ↔ IsRegularLocalRing (Y.presheaf.stalk y) := by
  have h := congrArg (fun S : Set Y ↦ y ∈ S)
    ((Y ↘ Spec (.of K)).smoothLocus_eq_regularLocus_of_perfectField)
  exact (iff_of_eq h).trans Scheme.mem_regularLocus

/-- Dimension bound for a subset `S` of a topological space `Y`: every strictly increasing chain
of irreducible closed subsets of `Y` whose largest member is contained in `S` has length at most
`m` (with `m = ⊥` meaning `S = ∅`). -/
def closedSetDimLe {Y : Type*} [TopologicalSpace Y] (S : Set Y) (m : WithBot ℕ) : Prop :=
  ∀ l : LTSeries (IrreducibleCloseds Y), (l.last : Set Y) ⊆ S → (l.length : WithBot ℕ) ≤ m

lemma closedSetDimLe_bot_iff {Y : Type*} [TopologicalSpace Y] {S : Set Y} (hS : IsClosed S) :
    closedSetDimLe S ⊥ ↔ S = ∅ := by
  constructor
  · intro h
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    let l : LTSeries (IrreducibleCloseds Y) :=
      RelSeries.singleton _ ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hsub : (l.last : Set Y) ⊆ S := hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy)
    have hle := h l hsub
    exact not_lt_of_ge hle (WithBot.bot_lt_coe 0)
  · rintro rfl l hsub
    obtain ⟨y, hy⟩ := l.last.isIrreducible.nonempty
    exact False.elim (hsub hy)

lemma closedSetDimLe_mono {Y : Type*} [TopologicalSpace Y] {S₁ S₂ : Set Y} {m : WithBot ℕ}
    (hsub : S₁ ⊆ S₂) (h : closedSetDimLe S₂ m) : closedSetDimLe S₁ m :=
  fun l hl ↦ h l (hl.trans hsub)

lemma closedSetDimLe_univ_of_topologicalKrullDim_le {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    (h : topologicalKrullDim Y ≤ (d : WithBot ℕ∞)) :
    closedSetDimLe (Set.univ : Set Y) (d : WithBot ℕ) := by
  intro l _
  have hle : (l.length : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) :=
    (Order.LTSeries.length_le_krullDim l).trans h
  exact_mod_cast hle

lemma topologicalKrullDim_le_of_closedSetDimLe_univ {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    (h : closedSetDimLe (Set.univ : Set Y) (d : WithBot ℕ)) :
    topologicalKrullDim Y ≤ (d : WithBot ℕ∞) := by
  refine iSup_le fun l ↦ ?_
  have hle := h l (Set.subset_univ _)
  exact_mod_cast hle

/-- In a locally Noetherian normal scheme `X` over an algebraically closed field `K` of dimension
at most `g ≥ 2`, the singular locus `(X ↘ Spec K).smoothLocusᶜ` has dimension at most `g - 2`. -/
lemma closedSetDimLe_singularLocus_of_isNormalScheme {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [IsLocallyNoetherian X] [IsNormalScheme X] {g : ℕ} (hg : 2 ≤ g)
    (hdim : topologicalKrullDim X ≤ (g : WithBot ℕ∞)) :
    closedSetDimLe (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) ((g - 2 : ℕ) : WithBot ℕ) := by
  intro l hl
  let z : X := l.last.isIrreducible.genericPoint
  have hz_mem : z ∈ l.last := by
    change z ∈ (l.last : Set X)
    rw [← l.last.isIrreducible.closure_genericPoint l.last.isClosed]
    exact subset_closure (Set.mem_singleton z)
  have hz_not_reg : z ∉ X.regularLocus := by
    intro hreg
    exact hl hz_mem ((mem_smoothLocus_iff_isRegularLocalRing_stalk z).mpr
      (Scheme.mem_regularLocus.mp hreg))
  have hcoht : (2 : ℕ∞) ≤ @Order.coheight X (specializationPreorder X) z :=
    Scheme.two_le_coheight_of_notMem_regularLocus hz_not_reg
  obtain ⟨p, hp_head, hp_len⟩ :=
    @Order.exists_series_of_le_coheight X (specializationPreorder X) z 2 hcoht
  let c : X → IrreducibleCloseds X :=
    fun y ↦ ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hc_mono : ∀ {a b : X}, @LT.lt X (specializationPreorder X).toLT a b → c a < c b := by
    intro a b hab
    exact lt_of_le_of_ne (specializes_iff_closure_subset.mp hab.le) fun h ↦
      hab.not_ge (specializes_iff_closure_subset.mpr (congrArg SetLike.coe h).ge)
  have hcl_z : c z = l.last :=
    SetLike.coe_injective (l.last.isIrreducible.closure_genericPoint l.last.isClosed)
  let i0 : Fin (p.length + 1) := ⟨0, by omega⟩
  let i1 : Fin (p.length + 1) := ⟨1, by omega⟩
  let i2 : Fin (p.length + 1) := ⟨2, by omega⟩
  let p0 := p i0
  let p1 := p i1
  let p2 := p i2
  have h01 : @LT.lt X (specializationPreorder X).toLT p0 p1 :=
    p.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : @LT.lt X (specializationPreorder X).toLT p1 p2 :=
    p.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hp0 : c p0 = l.last := by
    have : p0 = z := hp_head
    rw [this, hcl_z]
  let l1 : LTSeries (IrreducibleCloseds X) := l.snoc (c p1) (hp0 ▸ hc_mono h01)
  let l2 : LTSeries (IrreducibleCloseds X) :=
    l1.snoc (c p2) (by rw [RelSeries.last_snoc]; exact hc_mono h12)
  have hlen2 : (l2.length : WithBot ℕ∞) ≤ (g : WithBot ℕ∞) :=
    (Order.LTSeries.length_le_krullDim l2).trans hdim
  have hlen_nat : l.length + 2 ≤ g := by
    have hnat : l2.length = l.length + 2 := by simp [l2, l1]
    rw [hnat] at hlen2
    exact_mod_cast hlen2
  have hle_sub : l.length ≤ g - 2 := by omega
  exact WithBot.coe_le_coe.mpr hle_sub

/-- Decrement a `WithBot ℕ` dimension bound by 1 (`0` becomes `⊥`, `⊥` stays `⊥`). -/
@[expose] def dimPred : WithBot ℕ → WithBot ℕ
  | ⊥ => ⊥
  | (0 : ℕ) => ⊥
  | (n + 1 : ℕ) => (n : ℕ)

/-- **Dimension drop by avoiding generic points of irreducible components**: in a Noetherian sober
space `Y`, if `S` is a closed subset of dimension `≤ m` and `F` is a closed subset avoiding the
generic point of every irreducible component of `S`, then `S ∩ F` has dimension `≤ dimPred m`. -/
lemma closedSetDimLe_inter_of_avoid_genericPoints {Y : Type*} [TopologicalSpace Y]
    [QuasiSober Y] {S F : Set Y} (hS : IsClosed S)
    {m : WithBot ℕ} (hm : closedSetDimLe S m)
    (havoid : ∀ W ∈ irreducibleComponents (S : Type _),
      ∀ η : Y, IsGenericPoint η ((Subtype.val : S → Y) '' W) → η ∉ F) :
    closedSetDimLe (S ∩ F) (dimPred m) := by
  cases m with
  | bot =>
    have hS0 : S = ∅ := (closedSetDimLe_bot_iff hS).mp hm
    refine closedSetDimLe_mono (S₂ := S) Set.inter_subset_left ?_
    dsimp only [dimPred]
    rwa [closedSetDimLe_bot_iff hS]
  | coe n =>
    intro l hl
    -- `l.last ⊆ S` is irreducible, so its trace in `S` lies in an irreducible component `W` of `S`.
    let Z_S : Set S := Subtype.val ⁻¹' (l.last : Set Y)
    have hZS_irr : IsIrreducible Z_S := by
      have himg : Subtype.val '' Z_S = (l.last : Set Y) :=
        Set.image_preimage_eq_iff.mpr (by
          rw [Subtype.range_coe]; exact hl.trans Set.inter_subset_left)
      have hne : Z_S.Nonempty := by
        obtain ⟨y, hy⟩ := l.last.isIrreducible.nonempty
        exact ⟨⟨y, (hl hy).1⟩, hy⟩
      refine ⟨hne, ?_⟩
      intro U V hU hV hZU hZV
      rw [isOpen_induced_iff] at hU hV
      obtain ⟨U', hU', rfl⟩ := hU
      obtain ⟨V', hV', rfl⟩ := hV
      have hZU' : ((l.last : Set Y) ∩ U').Nonempty := by
        obtain ⟨⟨y, hyS⟩, hyZ, hyU⟩ := hZU; exact ⟨y, hyZ, hyU⟩
      have hZV' : ((l.last : Set Y) ∩ V').Nonempty := by
        obtain ⟨⟨y, hyS⟩, hyZ, hyV⟩ := hZV; exact ⟨y, hyZ, hyV⟩
      obtain ⟨y, hyZ, hyU', hyV'⟩ := l.last.isIrreducible.isPreirreducible U' V' hU' hV' hZU' hZV'
      exact ⟨⟨y, (hl hyZ).1⟩, hyZ, hyU', hyV'⟩
    obtain ⟨W, hW_comp, hZW⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hZS_irr
    have hW_irr : IsIrreducible ((Subtype.val : S → Y) '' W) :=
      hW_comp.1.image Subtype.val continuous_subtype_val.continuousOn
    have hW_cl : IsClosed ((Subtype.val : S → Y) '' W) :=
      hS.isClosedEmbedding_subtypeVal.isClosedMap W
        (isClosed_of_mem_irreducibleComponents W hW_comp)
    let W_ic : IrreducibleCloseds Y := ⟨Subtype.val '' W, hW_irr, hW_cl⟩
    have hle_W : l.last ≤ W_ic := by
      intro y hy
      exact ⟨⟨y, (hl hy).1⟩, hZW hy, rfl⟩
    have hne_W : l.last ≠ W_ic := by
      intro heq
      let η : Y := W_ic.isIrreducible.genericPoint
      have hη_gen : IsGenericPoint η ((Subtype.val : S → Y) '' W) :=
        W_ic.isIrreducible.closure_genericPoint W_ic.isClosed
      have hη_mem : η ∈ (W_ic : Set Y) := by
        rw [← W_ic.isIrreducible.closure_genericPoint W_ic.isClosed]
        exact subset_closure (Set.mem_singleton η)
      rw [← heq] at hη_mem
      exact havoid W hW_comp η hη_gen (hl hη_mem).2
    let l' : LTSeries (IrreducibleCloseds Y) := l.snoc W_ic (lt_of_le_of_ne hle_W hne_W)
    have hW_sub : (l'.last : Set Y) ⊆ S := by
      dsimp only [l']
      rw [RelSeries.last_snoc]
      rintro _ ⟨⟨y, hyS⟩, _, rfl⟩
      exact hyS
    have hlen : ((l.length + 1 : ℕ) : WithBot ℕ) ≤ (n : WithBot ℕ) := by
      have h1 := hm l' hW_sub
      rwa [show l'.length = l.length + 1 by simp [l']] at h1
    have hlen_nat : l.length + 1 ≤ n := WithBot.coe_le_coe.mp hlen
    cases n with
    | zero => omega
    | succ k =>
      change (l.length : WithBot ℕ) ≤ (k : WithBot ℕ)
      exact WithBot.coe_le_coe.mpr (Nat.le_of_succ_le_succ hlen_nat)

/-- A Noetherian sober space of Krull dimension `≤ 0` is finite: every point is a generic point
of one of the finitely many irreducible components. -/
lemma finite_of_closedSetDimLe_zero {Y : Type*} [TopologicalSpace Y] [NoetherianSpace Y]
    [T0Space Y] (h0 : closedSetDimLe (Set.univ : Set Y) (0 : WithBot ℕ)) : Finite Y := by
  have hfin : (irreducibleComponents Y).Finite := NoetherianSpace.finite_irreducibleComponents
  let f : Y → irreducibleComponents Y := fun y ↦
    ⟨closure {y}, by
      have hirr : IsIrreducible (closure ({y} : Set Y)) := isIrreducible_singleton.closure
      obtain ⟨W, hW_comp, hle⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hirr
      let hW_ic : IrreducibleCloseds Y :=
        ⟨W, hW_comp.1, isClosed_of_mem_irreducibleComponents W hW_comp⟩
      let hcl_ic : IrreducibleCloseds Y := ⟨closure {y}, hirr, isClosed_closure⟩
      have heq : hcl_ic = hW_ic := by
        by_contra hne
        let l0 : LTSeries (IrreducibleCloseds Y) := RelSeries.singleton _ hcl_ic
        let l : LTSeries (IrreducibleCloseds Y) := l0.snoc hW_ic
          (lt_of_le_of_ne (show hcl_ic ≤ hW_ic from hle) hne)
        have hlen := h0 l (Set.subset_univ _)
        have hlen_nat : l.length ≤ 0 := WithBot.coe_le_coe.mp hlen
        have hl1 : l.length = 1 := rfl
        omega
      have hset : closure ({y} : Set Y) = W := by
        simpa [hcl_ic, hW_ic] using congrArg SetLike.coe heq
      rwa [hset]⟩
  have hfin_comp : Finite (irreducibleComponents Y) := hfin.to_subtype
  refine Finite.of_injective f fun y₁ y₂ heq ↦ ?_
  have hcl : closure ({y₁} : Set Y) = closure ({y₂} : Set Y) := congrArg Subtype.val heq
  exact ((specializes_iff_closure_subset.mpr hcl.ge).antisymm
    (specializes_iff_closure_subset.mpr hcl.le)).eq

/-- Pullback of a closed subset under a closed immersion does not increase `closedSetDimLe`. -/
lemma closedSetDimLe_preimage_of_isClosedEmbedding {Y' Y : Type*} [TopologicalSpace Y']
    [TopologicalSpace Y] {f : Y' → Y} (hf : Topology.IsClosedEmbedding f)
    {S : Set Y} {m : WithBot ℕ} (h : closedSetDimLe S m) :
    closedSetDimLe (f ⁻¹' S) m := by
  intro l hl
  let g : IrreducibleCloseds Y' → IrreducibleCloseds Y := fun Z ↦
    ⟨f '' (Z : Set Y'), Z.isIrreducible.image f hf.continuous.continuousOn,
      hf.isClosedMap _ Z.isClosed⟩
  have hg_mono : StrictMono g := by
    intro A B hAB
    refine lt_of_le_of_ne (Set.image_mono hAB.le) fun heq ↦ hAB.ne ?_
    exact SetLike.coe_injective
      (Set.image_injective.mpr hf.injective (congrArg SetLike.coe heq))
  let l' := l.map g hg_mono
  have hlast : (l'.last : Set Y) ⊆ S := by
    rintro _ ⟨y', hy', rfl⟩
    exact hl hy'
  exact h l' hlast

end SmoothRegularDim

section HypersurfaceSlice

variable {K : Type u} [Field K]

/-- The graded quotient homomorphism `K[X₀, …, Xₙ] →+*ᵍ K[X₀, …, Xₙ] ⧸ I`. -/
noncomputable def gradedQuotientMk {N : ℕ} (I : HomogeneousIdeal (projSpaceGraded K N)) :
    projSpaceGraded K N →+*ᵍ I.quotientGrading where
  toRingHom := Ideal.Quotient.mk I.toIdeal
  map_mem := fun hi ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hi

lemma gradedQuotientMk_apply {N : ℕ} (I : HomogeneousIdeal (projSpaceGraded K N))
    (p : MvPolynomial (Fin (N + 1)) K) :
    gradedQuotientMk I p = Ideal.Quotient.mk I.toIdeal p := by
  rfl

private noncomputable def awayQuotMap {N : ℕ} (I : HomogeneousIdeal (projSpaceGraded K N))
    (l : Fin (N + 1)) :
    Away (projSpaceGraded K N) (X l) →+*
      Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X l)) :=
  Away.map (gradedQuotientMk I) (X l)

private lemma awayQuotMap_mk {N : ℕ} (I : HomogeneousIdeal (projSpaceGraded K N))
    (l : Fin (N + 1)) (m : ℕ) (p : MvPolynomial (Fin (N + 1)) K)
    (hp : p ∈ projSpaceGraded K N (m • 1)) :
    awayQuotMap I l (Away.mk (projSpaceGraded K N) (X_mem_projSpaceGraded K N l) m p hp) =
      Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading l) m
        (Ideal.Quotient.mk I.toIdeal p)
        (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hp) := by
  exact Away.map_mk (gradedQuotientMk I) (X l) (X_mem_projSpaceGraded K N l) m p hp

/-- The closed immersion `Proj (K[X₀, …, Xₙ] ⧸ I) ⟶ projSpace K N` defined by a homogeneous
ideal `I`. -/
noncomputable def homogIdealClosedIncl {N : ℕ} (I : HomogeneousIdeal (projSpaceGraded K N)) :
    Proj I.quotientGrading ⟶ projSpace K N :=
  Proj.map (gradedQuotientMk I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective (gradedQuotientMk I)
      (fun y ↦ Ideal.Quotient.mk_surjective y))

instance isClosedImmersion_homogIdealClosedIncl {N : ℕ}
    (I : HomogeneousIdeal (projSpaceGraded K N)) :
    IsClosedImmersion (homogIdealClosedIncl I) :=
  Proj.isClosedImmersion_map (gradedQuotientMk I) _ (fun y ↦ Ideal.Quotient.mk_surjective y)

instance isOver_homogIdealClosedIncl {N : ℕ} (I : HomogeneousIdeal (projSpaceGraded K N)) :
    (homogIdealClosedIncl I).IsOver (Spec (.of K)) := by
  rw [Scheme.Hom.isOver_iff]
  dsimp only [homogIdealClosedIncl]
  rw [HomogeneousIdeal.over_proj_quotientGrading, over_projSpace, Proj.map_toSpecCoeff]
  intro r
  apply Subtype.ext
  rfl

/-- Pullback of a morphism `i_Y : Y ⟶ projSpace K N` along the closed subscheme `V₊(I)`. -/
noncomputable abbrev homogIdealSlice {N : ℕ} {Y : Scheme.{u}} (i_Y : Y ⟶ projSpace K N)
    (I : HomogeneousIdeal (projSpaceGraded K N)) : Scheme.{u} :=
  pullback i_Y (homogIdealClosedIncl I)

/-- The projection `homogIdealSlice i_Y I ⟶ Y` (a closed immersion). -/
noncomputable abbrev homogIdealSliceProj {N : ℕ} {Y : Scheme.{u}} (i_Y : Y ⟶ projSpace K N)
    (I : HomogeneousIdeal (projSpaceGraded K N)) : homogIdealSlice i_Y I ⟶ Y :=
  pullback.fst i_Y (homogIdealClosedIncl I)

instance isClosedImmersion_homogIdealSliceProj {N : ℕ} {Y : Scheme.{u}}
    (i_Y : Y ⟶ projSpace K N) (I : HomogeneousIdeal (projSpaceGraded K N)) :
    IsClosedImmersion (homogIdealSliceProj i_Y I) :=
  inferInstanceAs (IsClosedImmersion (pullback.fst i_Y (homogIdealClosedIncl I)))

private lemma chartCoord_commutes_apply {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (U : Y.Opens) (g : (U : Scheme.{u}) ⟶ Spec (.of (MvPolynomial (Fin N) K)))
    (hg_over : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin N) K))) =
      U.ι ≫ (Y ↘ Spec (.of K))) (c : K) :
    ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).inv ≫ g.appTop ≫ U.topIso.hom).hom
      (algebraMap K (MvPolynomial (Fin N) K) c) =
      ((Y.baseRingToStructurePresheaf K).app (op U)).hom c := by
  have h1 : CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin N) K)) ≫
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).inv ≫ g.appTop =
      (Scheme.ΓSpecIso (.of K)).inv ≫
        (g ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin N) K)))).appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  have hres : U.ι.appTop ≫ U.topIso.hom = Y.presheaf.map U.leTop.op := by
    change Y.presheaf.map (homOfLE le_top).op ≫ Y.presheaf.map (eqToHom U.ι_image_top.symm).op = _
    rw [← Functor.map_comp]
    rfl
  have h2 : (Scheme.ΓSpecIso (.of K)).inv ≫ (U.ι ≫ (Y ↘ Spec (.of K))).appTop ≫ U.topIso.hom =
      (Y.baseRingToStructurePresheaf K).app (op U) := by
    rw [Scheme.Hom.comp_appTop, Category.assoc, hres, Scheme.baseRingToStructurePresheaf_app,
      ← Category.assoc]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c ↦
      (Scheme.Modules.baseRingToGlobalSections_apply K Y c).symm)
  have h : CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin N) K)) ≫
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).inv ≫ g.appTop ≫ U.topIso.hom) =
      (Y.baseRingToStructurePresheaf K).app (op U) := by
    calc CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin N) K)) ≫
          ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).inv ≫ g.appTop ≫ U.topIso.hom)
        = (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin N) K)) ≫
            (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).inv ≫ g.appTop) ≫ U.topIso.hom := by
          simp only [Category.assoc]
      _ = (Scheme.ΓSpecIso (.of K)).inv ≫ (U.ι ≫ (Y ↘ Spec (.of K))).appTop ≫ U.topIso.hom := by
          rw [h1, hg_over, Category.assoc]
      _ = (Y.baseRingToStructurePresheaf K).app (op U) := h2
  have hc := ConcreteCategory.congr_hom h c
  simp only [ConcreteCategory.comp_apply] at hc
  exact hc

/-- Coordinate `K`-algebra homomorphism `K[Y₀, …, Yₙ₋₁] →ₐ[K] Γ(Y, U)` on any open
`U ≤ i_Y ⁻¹ᵁ D₊(Xₗ)`. -/
noncomputable def chartCoordAlgHom {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))] (l : Fin (N + 1))
    (U : Y.Opens) (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)) :
    let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    MvPolynomial (Fin N) K →ₐ[K] Γ(Y, U) :=
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let g : (U : Scheme.{u}) ⟶ Spec (.of (MvPolynomial (Fin N) K)) :=
    i_Y.resLE (Proj.basicOpen (projSpaceGraded K N) (X l)) U hUle ≫ (projSpaceChartIso K N l).hom
  let φ : CommRingCat.of (MvPolynomial (Fin N) K) ⟶ Γ(Y, U) :=
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).inv ≫ g.appTop ≫ U.topIso.hom
  { toRingHom := φ.hom
    commutes' := fun c ↦
      chartCoord_commutes_apply U g (by
        dsimp only [g]
        rw [Category.assoc, projSpaceChartIso_hom_over, Scheme.Hom.resLE_comp_ι_assoc,
          comp_over i_Y (Spec (.of K))]) c }

/-- Under `hU : IsAffineOpen U`, `Spec.map (chartCoordAlgHom ...)` recovers the chart morphism
`U ⟶ D₊(Xₗ) ≅ Spec K[Y₀, …, Yₙ₋₁]`. -/
lemma SpecMap_chartCoordAlgHom {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))] (l : Fin (N + 1))
    (U : Y.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)) :
    let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    hUaff.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (chartCoordAlgHom i_Y l U hUle).toRingHom) =
        i_Y.resLE (Proj.basicOpen (projSpaceGraded K N) (X l)) U hUle ≫
          (projSpaceChartIso K N l).hom := by
  dsimp only
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let g : (U : Scheme.{u}) ⟶ Spec (.of (MvPolynomial (Fin N) K)) :=
    i_Y.resLE (Proj.basicOpen (projSpaceGraded K N) (X l)) U hUle ≫ (projSpaceChartIso K N l).hom
  have hφ_def : CommRingCat.ofHom (chartCoordAlgHom i_Y l U hUle).toRingHom =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).inv ≫ g.appTop ≫ U.topIso.hom :=
    CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  rw [hφ_def, hUaff.isoSpec_hom, Scheme.Opens.toSpecΓ, Spec.map_comp, Spec.map_comp]
  simp only [Category.assoc]
  rw [← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp,
    ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- **Affine chart identification for `homogIdealSlice`**: for any affine open
`U ≤ i_Y ⁻¹ᵁ D₊(Xₗ)`, the preimage `homogIdealSliceProj⁻¹ᵁ U` is isomorphic to
`Spec (Γ(Y, U) ⧸ (I.toIdeal.map (dehomogenize l)).map φ_U)` compatibly with
`homogIdealSliceProj`. -/
theorem homogIdealSlice_chart_iso {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))]
    (I : HomogeneousIdeal (projSpaceGraded K N)) (l : Fin (N + 1))
    (U : Y.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)) :
    let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    let φ := chartCoordAlgHom i_Y l U hUle
    let J : Ideal Γ(Y, U) := (I.toIdeal.map (TauCeti.dehomogenize l)).map φ.toRingHom
    ∃ e : (homogIdealSliceProj i_Y I ⁻¹ᵁ U : Scheme.{u}) ≅ Spec (.of (Γ(Y, U) ⧸ J)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
        (homogIdealSliceProj i_Y I ∣_ U) ≫ hUaff.isoSpec.hom := by
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let φ := chartCoordAlgHom i_Y l U hUle
  let I_l : Ideal (MvPolynomial (Fin N) K) := I.toIdeal.map (TauCeti.dehomogenize l)
  let J : Ideal Γ(Y, U) := I_l.map φ.toRingHom
  let j := homogIdealSliceProj i_Y I
  let iI := homogIdealClosedIncl I
  let W_l : (projSpace K N).Opens := Proj.basicOpen (projSpaceGraded K N) (X l)
  let V_l : (Proj I.quotientGrading).Opens :=
    Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X l))
  have hpre_I : iI ⁻¹ᵁ W_l = V_l := by
    have h := Proj.map_preimage_basicOpen (gradedQuotientMk I)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective (gradedQuotientMk I)
        (fun y ↦ Ideal.Quotient.mk_surjective y)) (X l)
    rwa [gradedQuotientMk_apply] at h
  -- Identify `iI.resLE W_l V_l : V_l ⟶ W_l` with `Spec.map (Quotient.mk I_l)`.
  have hmk_mem : Ideal.Quotient.mk I.toIdeal (X l) ∈ I.quotientGrading 1 :=
    I.mk_X_mem_quotientGrading l
  let e_V : (V_l : Scheme.{u}) ≅ Spec (.of (MvPolynomial (Fin N) K ⧸ I_l)) :=
    Proj.basicOpenIsoSpec I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X l)) hmk_mem one_pos ≪≫
      Scheme.Spec.mapIso (I.awayEquivDehomogenize l).symm.toRingEquiv.toCommRingCatIso.op
  have hiI_chart : e_V.inv ≫ iI.resLE W_l V_l hpre_I.ge ≫ (projSpaceChartIso K N l).hom =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I_l)) := by
    have hmap_away : Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X l)) hmk_mem
          one_pos ≫ iI =
        Spec.map (CommRingCat.ofHom (awayQuotMap I l)) ≫
          Proj.awayι (projSpaceGraded K N) (X l) (X_mem_projSpaceGraded K N l) one_pos :=
      Proj.awayι_comp_map (gradedQuotientMk I)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective (gradedQuotientMk I)
          (fun y ↦ Ideal.Quotient.mk_surjective y)) one_pos (X l) (X_mem_projSpaceGraded K N l)
    have hkey : (Proj.basicOpenIsoSpec I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X l))
          hmk_mem one_pos).inv ≫
        iI.resLE W_l V_l hpre_I.ge ≫
        (Proj.basicOpenIsoSpec (projSpaceGraded K N) (X l) (X_mem_projSpaceGraded K N l)
          one_pos).hom =
        Spec.map (CommRingCat.ofHom (awayQuotMap I l)) := by
      rw [← cancel_mono (Proj.awayι (projSpaceGraded K N) (X l) (X_mem_projSpaceGraded K N l)
          one_pos), Category.assoc, Category.assoc, ← Proj.basicOpenIsoSpec_inv_ι,
        Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
        Proj.basicOpenIsoSpec_inv_ι, hmap_away, Proj.basicOpenIsoSpec_inv_ι]
    dsimp only [e_V, projSpaceChartIso]
    rw [Iso.trans_inv, Iso.trans_hom]
    simp only [Category.assoc]
    rw [← Category.assoc (iI.resLE W_l V_l hpre_I.ge),
      ← Category.assoc (Proj.basicOpenIsoSpec I.quotientGrading
        (Ideal.Quotient.mk I.toIdeal (X l)) hmk_mem one_pos).inv, hkey]
    simp only [Functor.mapIso_inv, Functor.mapIso_hom, Iso.op_inv, Iso.op_hom, Scheme.Spec_map,
      Quiver.Hom.unop_op]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨m, p, hp, hmk⟩ := Away.mk_surjective (projSpaceGraded K N)
      (X_mem_projSpaceGraded K N l) ((projSpaceAwayEquiv K N l).symm z)
    have hz : z = TauCeti.dehomogenize l p := by
      have := (projSpaceAwayEquiv K N l).apply_symm_apply z
      rw [← hmk, projSpaceAwayEquiv_mk] at this
      exact this.symm
    change I.awayEquivDehomogenize l
      (awayQuotMap I l ((projSpaceAwayEquiv K N l).symm z)) =
      Ideal.Quotient.mk I_l z
    rw [← hmk, awayQuotMap_mk, I.awayEquivDehomogenize_mk, hz]
  -- Show `(j ⁻¹ᵁ U)` is the pullback of `U ⟶ W_l` and `V_l ⟶ W_l`.
  have hfst_le : j ⁻¹ᵁ U ≤ (pullback.snd i_Y iI) ⁻¹ᵁ V_l := by
    intro x hx
    change pullback.snd i_Y iI x ∈ V_l
    rw [← hpre_I, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, ← pullback.condition,
      Scheme.Hom.comp_apply]
    exact hUle hx
  let q_V : (j ⁻¹ᵁ U : Scheme.{u}) ⟶ (V_l : Scheme.{u}) :=
    (pullback.snd i_Y iI).resLE V_l (j ⁻¹ᵁ U) hfst_le
  have hpb_open : IsPullback (j ∣_ U) q_V (i_Y.resLE W_l U hUle) (iI.resLE W_l V_l hpre_I.ge) := by
    have hcomm : (j ∣_ U) ≫ i_Y.resLE W_l U hUle = q_V ≫ iI.resLE W_l V_l hpre_I.ge := by
      rw [← cancel_mono W_l.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
        Scheme.Hom.resLE_comp_ι, morphismRestrict_ι_assoc]
      dsimp only [q_V, j]
      rw [Scheme.Hom.resLE_comp_ι_assoc, pullback.condition]
    have houter : IsPullback (j ∣_ U) (q_V ≫ V_l.ι) (i_Y.resLE W_l U hUle ≫ W_l.ι) iI := by
      have h1 : q_V ≫ V_l.ι = (j ⁻¹ᵁ U).ι ≫ pullback.snd i_Y iI :=
        Scheme.Hom.resLE_comp_ι (pullback.snd i_Y iI) hfst_le
      have h2 : i_Y.resLE W_l U hUle ≫ W_l.ι = U.ι ≫ i_Y := Scheme.Hom.resLE_comp_ι i_Y hUle
      rw [h1, h2]
      exact (isPullback_morphismRestrict j U).paste_vert (IsPullback.of_hasPullback i_Y iI)
    have hbot : IsPullback (iI.resLE W_l V_l hpre_I.ge) V_l.ι W_l.ι iI := by
      let eV : (iI ⁻¹ᵁ W_l : Scheme.{u}) ≅ (V_l : Scheme.{u}) :=
        { hom := (Proj I.quotientGrading).homOfLE hpre_I.le
          inv := (Proj I.quotientGrading).homOfLE hpre_I.ge
          hom_inv_id := by
            rw [← cancel_mono (iI ⁻¹ᵁ W_l).ι, Category.assoc, Scheme.homOfLE_ι,
              Scheme.homOfLE_ι, Category.id_comp]
          inv_hom_id := by
            rw [← cancel_mono V_l.ι, Category.assoc, Scheme.homOfLE_ι,
              Scheme.homOfLE_ι, Category.id_comp] }
      refine (isPullback_morphismRestrict iI W_l).of_iso eV (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ?_ ?_ (by simp) (by simp)
      · rw [← cancel_mono W_l.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
          Iso.refl_hom, Category.id_comp, morphismRestrict_ι, ← Category.assoc]
        exact congrArg (· ≫ iI) (Scheme.homOfLE_ι (Proj I.quotientGrading) hpre_I.le).symm
      · rw [Iso.refl_hom, Category.comp_id]
        exact (Scheme.homOfLE_ι (Proj I.quotientGrading) hpre_I.le).symm
    exact IsPullback.of_bot houter hcomm hbot
  -- Transport the pullback square to `Spec Γ(Y, U) ⟶ Spec K[Y] ← Spec (K[Y] ⧸ I_l)`.
  have hpb_spec : IsPullback ((j ∣_ U) ≫ hUaff.isoSpec.hom) (q_V ≫ e_V.hom)
      (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I_l))) :=
    hpb_open.of_iso (Iso.refl _) hUaff.isoSpec e_V (projSpaceChartIso K N l)
      (by simp) (by simp)
      (SpecMap_chartCoordAlgHom i_Y l U hUaff hUle).symm
      (by rw [← hiI_chart, Iso.hom_inv_id_assoc])
  -- Identify the affine pullback with `Spec (Γ(Y, U) ⧸ J)` via `quotIdealMapEquivTensorQuot`.
  let _ : Algebra (MvPolynomial (Fin N) K) Γ(Y, U) := φ.toRingHom.toAlgebra
  let htensor_iso : CommRingCat.of (Γ(Y, U) ⧸ J) ≅
      CommRingCat.of (Γ(Y, U) ⊗[MvPolynomial (Fin N) K] (MvPolynomial (Fin N) K ⧸ I_l)) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(Y, U) I_l).toRingEquiv.toCommRingCatIso
  let e_pb := hpb_spec.isoPullback ≪≫
    pullbackSpecIso (MvPolynomial (Fin N) K) Γ(Y, U) (MvPolynomial (Fin N) K ⧸ I_l) ≪≫
    Scheme.Spec.mapIso htensor_iso.op
  refine ⟨e_pb, ?_⟩
  have hfst_pb : e_pb.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      (j ∣_ U) ≫ hUaff.isoSpec.hom := by
    change (hpb_spec.isoPullback.hom ≫
        (pullbackSpecIso (MvPolynomial (Fin N) K) Γ(Y, U) (MvPolynomial (Fin N) K ⧸ I_l)).hom ≫
        Spec.map htensor_iso.hom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = (j ∣_ U) ≫ hUaff.isoSpec.hom
    simp only [Category.assoc]
    rw [← Spec.map_comp]
    have hring_mk : CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ htensor_iso.hom =
        CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
          (R := MvPolynomial (Fin N) K) (A := Γ(Y, U)) (B := MvPolynomial (Fin N) K ⧸ I_l)) := by
      ext b
      rfl
    rw [hring_mk, pullbackSpecIso_hom_fst]
    exact hpb_spec.isoPullback_hom_fst
  exact hfst_pb

/-- The homogeneous ideal generated by a degree-2 homogeneous polynomial `Q`. -/
noncomputable def quadricHomogIdeal {N : ℕ} (Q : MvPolynomial (Fin (N + 1)) K)
    (hQ : Q ∈ projSpaceGraded K N 2) : HomogeneousIdeal (projSpaceGraded K N) :=
  ⟨Ideal.span {Q}, Ideal.isHomogeneous_span_singleton (projSpaceGraded K N) ⟨2, hQ⟩⟩

/-- Hypersurface slice `Y ∩ V₊(Q)` of `i_Y : Y ⟶ projSpace K N`. -/
noncomputable abbrev hypersurfaceSlice {N : ℕ} {Y : Scheme.{u}} (i_Y : Y ⟶ projSpace K N)
    (Q : MvPolynomial (Fin (N + 1)) K) (hQ : Q ∈ projSpaceGraded K N 2) : Scheme.{u} :=
  homogIdealSlice i_Y (quadricHomogIdeal Q hQ)

/-- The closed immersion `hypersurfaceSlice i_Y Q hQ ⟶ Y`. -/
noncomputable abbrev sliceProj {N : ℕ} {Y : Scheme.{u}} (i_Y : Y ⟶ projSpace K N)
    (Q : MvPolynomial (Fin (N + 1)) K) (hQ : Q ∈ projSpaceGraded K N 2) :
    hypersurfaceSlice i_Y Q hQ ⟶ Y :=
  homogIdealSliceProj i_Y (quadricHomogIdeal Q hQ)

/-- Affine chart identification for `hypersurfaceSlice i_Y Q hQ`. -/
theorem hypersurfaceSlice_chart_iso {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))]
    (Q : MvPolynomial (Fin (N + 1)) K) (hQ : Q ∈ projSpaceGraded K N 2) (l : Fin (N + 1))
    (U : Y.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)) :
    let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    let φ := chartCoordAlgHom i_Y l U hUle
    let f : Γ(Y, U) := φ (TauCeti.dehomogenize l Q)
    ∃ e : (sliceProj i_Y Q hQ ⁻¹ᵁ U : Scheme.{u}) ≅ Spec (.of (Γ(Y, U) ⧸ Ideal.span {f})),
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) =
        (sliceProj i_Y Q hQ ∣_ U) ≫ hUaff.isoSpec.hom := by
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let φ := chartCoordAlgHom i_Y l U hUle
  let f : Γ(Y, U) := φ (TauCeti.dehomogenize l Q)
  have hJ : ((quadricHomogIdeal Q hQ).toIdeal.map (TauCeti.dehomogenize l)).map φ.toRingHom =
      Ideal.span {f} := by
    change ((Ideal.span {Q}).map (TauCeti.dehomogenize l)).map φ.toRingHom = Ideal.span {f}
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨e, he⟩ := homogIdealSlice_chart_iso i_Y (quadricHomogIdeal Q hQ) l U hUaff hUle
  refine ⟨e ≪≫ Scheme.Spec.mapIso (Ideal.quotEquivOfEq hJ).symm.toCommRingCatIso.op, ?_⟩
  rw [Iso.trans_hom, Category.assoc]
  simp only [Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op]
  rw [← Spec.map_comp]
  have hmk : CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})) ≫
      (Ideal.quotEquivOfEq hJ).symm.toCommRingCatIso.hom =
      CommRingCat.ofHom (Ideal.Quotient.mk _) :=
    CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  rw [hmk]
  exact he

/-- Set-theoretic image of `sliceProj i_Y Q hQ`: a point `y : Y` lies in the image of the slice
iff `Q ∈ (i_Y y).asHomogeneousIdeal`. -/
lemma mem_range_sliceProj_iff {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))]
    (Q : MvPolynomial (Fin (N + 1)) K) (hQ : Q ∈ projSpaceGraded K N 2) (y : Y) :
    y ∈ Set.range (sliceProj i_Y Q hQ) ↔ Q ∈ (i_Y y).asHomogeneousIdeal := by
  have hcov := iSup_basicOpen_projSpace_eq_top K N
  have hy_cov : i_Y y ∈ ⨆ l : Fin (N + 1), Proj.basicOpen (projSpaceGraded K N) (X l) := by
    rw [hcov]; trivial
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hy_cov
  obtain ⟨U, hUaff, hyU, hUle0⟩ := exists_isAffineOpen_mem_and_subset (U := i_Y ⁻¹ᵁ
    Proj.basicOpen (projSpaceGraded K N) (X l)) hl
  have hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l) := hUle0
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let φ := chartCoordAlgHom i_Y l U hUle
  let f : Γ(Y, U) := φ (TauCeti.dehomogenize l Q)
  obtain ⟨e, he⟩ := hypersurfaceSlice_chart_iso i_Y Q hQ l U hUaff hUle
  let yU : (U : Scheme.{u}) := ⟨y, hyU⟩
  let pY : (Spec Γ(Y, U) : Type u) := hUaff.isoSpec.hom yU
  have hrange_U : y ∈ Set.range (sliceProj i_Y Q hQ) ↔ f ∈ pY.asIdeal := by
    constructor
    · rintro ⟨x, rfl⟩
      have hxU : x ∈ sliceProj i_Y Q hQ ⁻¹ᵁ U := hyU
      let xU : (sliceProj i_Y Q hQ ⁻¹ᵁ U : Scheme.{u}) := ⟨x, hxU⟩
      let z := e.hom xU
      have hz : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) z = pY := by
        dsimp only [z, pY]
        rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
        congr 1
        apply Subtype.ext
        change U.ι ((sliceProj i_Y Q hQ ∣_ U) xU) = sliceProj i_Y Q hQ x
        rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
        rfl
      rw [← hz]
      change Ideal.Quotient.mk (Ideal.span {f}) f ∈ z.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
      exact z.asIdeal.zero_mem
    · intro hf_mem
      have : pY.asIdeal.IsPrime := pY.isPrime
      let P : Ideal (Γ(Y, U) ⧸ Ideal.span {f}) :=
        pY.asIdeal.map (Ideal.Quotient.mk (Ideal.span {f}))
      have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {f})) ≤ pY.asIdeal := by
        rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]
        exact hf_mem
      have hP_prime : P.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
      let z : Spec (.of (Γ(Y, U) ⧸ Ideal.span {f})) := ⟨P, hP_prime⟩
      let xU := e.inv z
      refine ⟨(sliceProj i_Y Q hQ ⁻¹ᵁ U).ι xU, ?_⟩
      have hpt_U : (sliceProj i_Y Q hQ ∣_ U) xU = yU := by
        apply hUaff.isoSpec.hom.isOpenEmbedding.injective
        change hUaff.isoSpec.hom ((sliceProj i_Y Q hQ ∣_ U) xU) = pY
        rw [← Scheme.Hom.comp_apply, ← he]
        dsimp only [xU]
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
        apply PrimeSpectrum.ext
        exact (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).trans
          (sup_eq_left.mpr hker)
      change ((sliceProj i_Y Q hQ ⁻¹ᵁ U).ι ≫ sliceProj i_Y Q hQ) xU = y
      rw [← morphismRestrict_ι, Scheme.Hom.comp_apply, hpt_U]
      rfl
  rw [hrange_U]
  -- Compare `f ∈ pY.asIdeal` with `Q ∈ (i_Y y).asHomogeneousIdeal` via `SpecMap_chartCoordAlgHom`.
  let iyW : (Proj.basicOpen (projSpaceGraded K N) (X l) : Scheme.{u}) := ⟨i_Y y, hl⟩
  have hp_img : PrimeSpectrum.comap φ.toRingHom pY = (projSpaceChartIso K N l).hom iyW := by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) (hUaff.isoSpec.hom yU) = _
    rw [← Scheme.Hom.comp_apply, SpecMap_chartCoordAlgHom i_Y l U hUaff hUle,
      Scheme.Hom.comp_apply]
    congr 1
    apply Subtype.ext
    change (Proj.basicOpen (projSpaceGraded K N) (X l)).ι _ = i_Y y
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι]
    rfl
  have hf_iff : f ∈ pY.asIdeal ↔
      TauCeti.dehomogenize l Q ∈ ((projSpaceChartIso K N l).hom iyW).asIdeal := by
    rw [← hp_img]
    rfl
  rw [hf_iff, ← not_iff_not, ← Proj.mem_basicOpen (𝒜 := projSpaceGraded K N)]
  have hQ_eq : Away.isLocalizationElem (X_mem_projSpaceGraded K N l) hQ =
      (projSpaceAwayEquiv K N l).symm (TauCeti.dehomogenize l Q) := by
    apply (projSpaceAwayEquiv K N l).injective
    rw [AlgEquiv.apply_symm_apply]
    have helem : Away.isLocalizationElem (X_mem_projSpaceGraded K N l) hQ =
        Away.mk (projSpaceGraded K N) (X_mem_projSpaceGraded K N l) 2 Q (by simpa using hQ) := by
      apply HomogeneousLocalization.val_injective
      simp [Away.isLocalizationElem, Away.val_mk]
    rw [helem, projSpaceAwayEquiv_mk]
  have hpre := Proj.awayι_preimage_basicOpen (projSpaceGraded K N)
    (X_mem_projSpaceGraded K N l) one_pos hQ (by decide : 0 < 2)
  have hmem_pre : (Proj.basicOpenIsoSpec (projSpaceGraded K N) (X l)
      (X_mem_projSpaceGraded K N l) one_pos).hom iyW ∈
      PrimeSpectrum.basicOpen (Away.isLocalizationElem (X_mem_projSpaceGraded K N l) hQ) ↔
      i_Y y ∈ Proj.basicOpen (projSpaceGraded K N) Q := by
    rw [← hpre]
    change Proj.awayι (projSpaceGraded K N) (X l) (X_mem_projSpaceGraded K N l) one_pos
        ((Proj.basicOpenIsoSpec (projSpaceGraded K N) (X l)
          (X_mem_projSpaceGraded K N l) one_pos).hom iyW) ∈
        Proj.basicOpen (projSpaceGraded K N) Q ↔ _
    rw [← Scheme.Hom.comp_apply, ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
    rfl
  rw [← hmem_pre, hQ_eq]
  change TauCeti.dehomogenize l Q ∉ ((projSpaceChartIso K N l).hom iyW).asIdeal ↔ _
  dsimp only [projSpaceChartIso]
  rw [Iso.trans_hom, Scheme.Hom.comp_apply]
  change _ ↔ (projSpaceAwayEquiv K N l).symm (TauCeti.dehomogenize l Q) ∉ _
  rfl

/-- If `x : Spec K ⟶ Y` maps to `coordPointZero K N` and `Q` vanishes at `coordPointZero K N`,
then `x` lifts to a `K`-rational point of `hypersurfaceSlice i_Y Q hQ`. -/
lemma slice_lift_section_of_eval_zero {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N)
    {x : Spec (.of K) ⟶ Y} (_hx_over : x ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hx_emb : x ≫ i_Y = coordPointZero K N)
    {Q : MvPolynomial (Fin (N + 1)) K} (hQ : Q ∈ projSpaceGraded K N 2)
    (hQ0 : MvPolynomial.eval (Pi.single 0 (1 : K)) Q = 0) :
    ∃ x' : Spec (.of K) ⟶ hypersurfaceSlice i_Y Q hQ,
      x' ≫ sliceProj i_Y Q hQ = x := by
  let I := quadricHomogIdeal Q hQ
  have hQ_dehom : TauCeti.dehomogenize 0 Q ∈ RingHom.ker (MvPolynomial.eval (0 : Fin N → K)) := by
    rw [RingHom.mem_ker]
    have hzero : (0 : Fin (N + 1)).insertNth (1 : K) (0 : Fin N → K) =
        (Pi.single 0 (1 : K) : Fin (N + 1) → K) := by
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp
      · simp [Fin.succ_ne_zero]
    change MvPolynomial.aeval (0 : Fin N → K) (TauCeti.dehomogenize 0 Q) = 0
    rw [TauCeti.aeval_dehomogenize, hzero]
    exact hQ0
  have hI_le : I.toIdeal.map (TauCeti.dehomogenize 0) ≤
      RingHom.ker (MvPolynomial.eval (0 : Fin N → K)) := by
    rw [show I.toIdeal = Ideal.span {Q} from rfl, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem]
    exact hQ_dehom
  let evQ : MvPolynomial (Fin N) K ⧸ I.toIdeal.map (TauCeti.dehomogenize 0) →+* K :=
    Ideal.Quotient.lift _ (MvPolynomial.eval (0 : Fin N → K)) (fun _ h ↦ hI_le h)
  let p_V : Spec (.of K) ⟶ Proj I.quotientGrading :=
    Spec.map (CommRingCat.ofHom evQ) ≫
      Spec.map (CommRingCat.ofHom (I.awayEquivDehomogenize 0).toRingHom) ≫
      Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0))
        (I.mk_X_mem_quotientGrading 0) one_pos
  have hp_V_fac : p_V ≫ homogIdealClosedIncl I = coordPointZero K N := by
    have hmap_away : Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0))
          (I.mk_X_mem_quotientGrading 0) one_pos ≫ homogIdealClosedIncl I =
        Spec.map (CommRingCat.ofHom (awayQuotMap I 0)) ≫
          Proj.awayι (projSpaceGraded K N) (X 0) (X_mem_projSpaceGraded K N 0) one_pos :=
      Proj.awayι_comp_map (gradedQuotientMk I)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective (gradedQuotientMk I)
          (fun y ↦ Ideal.Quotient.mk_surjective y)) one_pos (X 0) (X_mem_projSpaceGraded K N 0)
    dsimp only [p_V, coordPointZero]
    rw [projSpaceChartIso_inv_eq]
    simp only [Category.assoc]
    rw [Proj.basicOpenIsoSpec_inv_ι, hmap_away,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    congr 2
    ext z
    obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective (projSpaceGraded K N)
      (X_mem_projSpaceGraded K N 0) z
    change evQ (I.awayEquivDehomogenize 0
      (awayQuotMap I 0
        (Away.mk (projSpaceGraded K N) (X_mem_projSpaceGraded K N 0) m p hp))) =
      MvPolynomial.eval (0 : Fin N → K) (projSpaceAwayEquiv K N 0
        (Away.mk (projSpaceGraded K N) (X_mem_projSpaceGraded K N 0) m p hp))
    rw [awayQuotMap_mk, projSpaceAwayEquiv_mk, I.awayEquivDehomogenize_mk]
    rfl
  exact ⟨pullback.lift x p_V (hx_emb.trans hp_V_fac.symm), pullback.lift_fst _ _ _⟩

/-- For a closed immersion `i_Y : Y ⟶ projSpace K N`, `chartCoordAlgHom` on a basic open
`Y.basicOpen h` inside `i_Y ⁻¹ᵁ D₊(Xₗ)` has differentials spanning `Ω[Γ(Y, D(h))/K]`. -/
lemma span_kaehlerDifferential_chartCoordAlgHom_basicOpen {N : ℕ} {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y]
    [i_Y.IsOver (Spec (.of K))] (l : Fin (N + 1))
    (h : Γ(Y, i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l))) :
    let U_l := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)
    let U := Y.basicOpen h
    have hUle : U ≤ U_l := Y.basicOpen_le h
    let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    let φ := chartCoordAlgHom i_Y l U hUle
    Submodule.span Γ(Y, U)
      (Set.range (fun j : Fin N ↦ KaehlerDifferential.D K Γ(Y, U) (φ (X j)))) = ⊤ := by
  dsimp only
  let W_l := Proj.basicOpen (projSpaceGraded K N) (X l)
  let U_l := i_Y ⁻¹ᵁ W_l
  let U := Y.basicOpen h
  have hUle : U ≤ U_l := Y.basicOpen_le h
  have hW_aff : IsAffineOpen W_l :=
    Proj.isAffineOpen_basicOpen (projSpaceGraded K N) (X l) (X_mem_projSpaceGraded K N l) one_pos
  have hUl_aff : IsAffineOpen U_l := hW_aff.preimage i_Y
  have hU_aff : IsAffineOpen U := hUl_aff.basicOpen h
  let _ : Algebra K Γ(Y, U_l) := ((Y.baseRingToStructurePresheaf K).app (op U_l)).hom.toAlgebra
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let ρ : Γ(Y, U_l) ⟶ Γ(Y, U) := Y.presheaf.map (homOfLE hUle).op
  let _ : Algebra Γ(Y, U_l) Γ(Y, U) := ρ.hom.toAlgebra
  have : IsScalarTower K Γ(Y, U_l) Γ(Y, U) := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change ((Y.baseRingToStructurePresheaf K).app (op U)).hom c =
      ρ.hom (((Y.baseRingToStructurePresheaf K).app (op U_l)).hom c)
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp]
    exact ConcreteCategory.congr_hom
      ((Y.baseRingToStructurePresheaf K).naturality (homOfLE hUle).op) c
  have : IsLocalization.Away h Γ(Y, U) := hUl_aff.isLocalization_basicOpen h
  -- On `U_l`, `i_Y` is a closed immersion so `chartCoordAlgHom i_Y l U_l le_rfl` is surjective.
  have hsurj : Function.Surjective (chartCoordAlgHom i_Y l U_l le_rfl) := by
    let ψ_l : CommRingCat.of (MvPolynomial (Fin N) K) ⟶ Γ(Y, U_l) :=
      CommRingCat.ofHom (chartCoordAlgHom i_Y l U_l le_rfl).toRingHom
    have hcl_res : IsClosedImmersion
        (hUl_aff.isoSpec.inv ≫ i_Y.resLE W_l U_l le_rfl ≫ (projSpaceChartIso K N l).hom) := by
      have hres_eq : i_Y.resLE W_l U_l le_rfl = i_Y ∣_ W_l :=
        Scheme.Hom.resLE_eq_morphismRestrict i_Y
      rw [hres_eq]
      infer_instance
    rw [← SpecMap_chartCoordAlgHom i_Y l U_l hUl_aff le_rfl, Iso.inv_hom_id_assoc] at hcl_res
    let _ : IsClosedImmersion (Spec.map ψ_l) := hcl_res
    have hsurj_app := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map ψ_l)).2
    have hring_eq : ψ_l =
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).inv ≫
          (Spec.map ψ_l).appTop ≫ (Scheme.ΓSpecIso Γ(Y, U_l)).hom := by
      rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    intro y
    obtain ⟨z, hz⟩ := hsurj_app ((Scheme.ΓSpecIso Γ(Y, U_l)).inv.hom y)
    refine ⟨(Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).hom.hom z, ?_⟩
    have h1 := ConcreteCategory.congr_hom hring_eq
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).hom.hom z)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    change ψ_l.hom ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).hom.hom z) = y
    rw [h1]
    have hinv : (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).inv.hom
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).hom.hom z) = z := by
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id]; rfl
    rw [hinv, hz, ← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id]; rfl
  -- Compatibility between `chartCoordAlgHom` on `U` and `U_l`.
  have hcomp_φ : chartCoordAlgHom i_Y l U hUle =
      (IsScalarTower.toAlgHom K Γ(Y, U_l) Γ(Y, U)).comp (chartCoordAlgHom i_Y l U_l le_rfl) := by
    let ψ_U : CommRingCat.of (MvPolynomial (Fin N) K) ⟶ Γ(Y, U) :=
      CommRingCat.ofHom (chartCoordAlgHom i_Y l U hUle).toRingHom
    let ψ_l : CommRingCat.of (MvPolynomial (Fin N) K) ⟶ Γ(Y, U_l) :=
      CommRingCat.ofHom (chartCoordAlgHom i_Y l U_l le_rfl).toRingHom
    have hspec : Spec.map ψ_U = Spec.map ρ ≫ Spec.map ψ_l := by
      rw [← cancel_epi hU_aff.isoSpec.hom, SpecMap_chartCoordAlgHom i_Y l U hU_aff hUle,
        ← Category.assoc]
      have hmap_spec : hU_aff.isoSpec.hom ≫ Spec.map ρ =
          Y.homOfLE hUle ≫ hUl_aff.isoSpec.hom := by
        rw [hU_aff.isoSpec_hom, hUl_aff.isoSpec_hom]
        exact Scheme.Opens.toSpecΓ_SpecMap_presheaf_map U U_l hUle
      rw [hmap_spec, Category.assoc, SpecMap_chartCoordAlgHom i_Y l U_l hUl_aff le_rfl,
        ← Category.assoc]
      congr 1
      rw [← cancel_mono W_l.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
        Scheme.homOfLE_ι_assoc]
    rw [← Spec.map_comp] at hspec
    have hring : ψ_U = ψ_l ≫ ρ := Spec.map_injective hspec
    apply AlgHom.ext
    intro p
    have hp := ConcreteCategory.congr_hom hring p
    simp only [ConcreteCategory.comp_apply] at hp
    exact hp
  rw [hcomp_φ]
  exact span_kaehlerDifferential_of_isLocalization_away (chartCoordAlgHom i_Y l U_l le_rfl) hsurj h

end HypersurfaceSlice

end TauCeti.AlgebraicGeometry.AbelianVariety

end
