module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus

import all PaperLib.AlgebraicGeometry.Analytification.Projective
import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import PaperLib.AlgebraicTopology.Cohomology.RelativeCoefficient
import TauCeti.Geometry.Manifold.Complex.SquaredDistance
import TauCeti.Geometry.Manifold.Instances.Comap
import TauCeti.Geometry.Manifold.Morse.Exhaustion
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Geometry.Manifold.Projectivization.AffineDistance
import TauCeti.Geometry.Manifold.Projectivization.Veronese

/-!
# Affine Distance Morse Vanishing for Projective Hypersurface Complements

For a nonzero homogeneous polynomial `F ∈ ℂ[Z₀, …, Z_N]` of degree `d ≥ 1` cutting out a
projective hypersurface `H = V(F) ⊆ ℙ^N_ℂ`:

1. `projectiveSpaceAnalytificationEquivProjectivization` identifies `(projectiveSpace ℂ N)^an`
   homeomorphically with `ℙ ℂ (Fin (N + 1) → ℂ)`, carrying the image of the closed embedding
   `(projQuotientGradingι I)^an` (when `I.toIdeal = Ideal.span {F}`) onto
   `TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)`.
2. Composing the degree-`d` Veronese embedding with an explicit linear automorphism placing the
   linear form corresponding to `F` into coordinate `0` realizes `ℙ^N \ H` as a holomorphically
   immersed complex `N`-manifold in `ℂ^{M - 1}`.
3. Applying Milnor's squared-distance Morse index bound and reciprocal distance Morse vanishing
   yields a continuous nonnegative function `g : ℙ^N → ℝ` vanishing precisely on `H` and
   arbitrarily small `ε > 0` such that `H^j(ℙ^N, {g ≤ ε}; ℤ) = 0` for all `j < N`.

## Main declarations

In namespace `AlgebraicGeometry.AffineDistanceVanishing`:
* `projectiveSpaceAnalytificationEquivProjectivization`
* `projectiveSpaceAnalytificationEquivProjectivization_chart`
* `image_projectiveSpaceAnalytificationEquivProjectivization_projQuotientGrading`
* `exists_affineDistance_isZero_singularCohomology`
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology HomogeneousLocalization
open scoped ContDiff LinearAlgebra.Projectivization Manifold

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

namespace AlgebraicGeometry.AffineDistanceVanishing

/-! ### Identification of `(ℙ^N_ℂ)^an` and `V(F)^an` with `ℙ ℂ (Fin (N + 1) → ℂ)` -/

/-- Canonical homeomorphism between the complex analytification of `projectiveSpace ℂ N` and the
topological projectivization `ℙ ℂ (Fin (N + 1) → ℂ)`. -/
def projectiveSpaceAnalytificationEquivProjectivization (N : ℕ) :
    (projectiveSpace ℂ N).Analytification ℂ ≃ₜ ℙ ℂ (Fin (N + 1) → ℂ) :=
  (complexProjectiveSpaceAnalytificationHomeomorph N).trans
    (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph N)

/-- `projectiveSpaceAnalytificationEquivProjectivization N` carries the `i`-th affine chart
embedding of `(projectiveSpace ℂ N).Analytification ℂ` to the inverse of the `i`-th affine chart
on `ℙ ℂ (Fin (N + 1) → ℂ)`. -/
@[simp]
theorem projectiveSpaceAnalytificationEquivProjectivization_chart (N : ℕ) (i : Fin (N + 1))
    (w : Fin N → ℂ) :
    projectiveSpaceAnalytificationEquivProjectivization N
        (projectiveSpaceChartEmbedding ℂ N i w) =
      (Projectivization.affineChart (K := ℂ) i).symm w := by
  simp only [projectiveSpaceAnalytificationEquivProjectivization, Homeomorph.trans_apply,
    complexProjectiveSpaceAnalytificationHomeomorph_chart,
    TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph_affineParam]

private theorem mem_range_projQuotientGradingι_chart_iff {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) ℂ} (hF : F.IsHomogeneous d)
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    (hI : I.toIdeal = Ideal.span {F}) (i : Fin (N + 1)) (w : Fin N → ℂ) :
    projectiveSpaceChartEmbedding ℂ N i w ∈
        Set.range ((projQuotientGradingι I).analytificationMap (K := ℂ)) ↔
      MvPolynomial.eval (Fin.insertNth (α := fun _ ↦ ℂ) i 1 w) F = 0 := by
  let I₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) := ⊥
  let g := quotientBotToQuotientGradedHom I
  let x₀ : MvPolynomial (Fin (N + 1)) ℂ ⧸ I₀.toIdeal :=
    Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X i)
  have hx₀ : x₀ ∈ I₀.quotientGrading 1 := I₀.mk_X_mem_quotientGrading i
  have hgx₀ : g x₀ = Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i) :=
    quotientBotToQuotientGradedHom_mk I (MvPolynomial.X i)
  let j₀ : Spec (.of (Away I₀.quotientGrading x₀)) ⟶ projectiveSpace ℂ N :=
    Proj.awayι I₀.quotientGrading x₀ hx₀ Nat.one_pos
  let jI := Proj.awayι I.quotientGrading (g x₀) (g.2 hx₀) Nat.one_pos
  have hjI_over : Scheme.Hom.IsOver jI (Spec (.of ℂ)) := ⟨by
    change jI ≫ Proj.toSpecCoeff I.quotientGrading = _
    rw [Proj.awayι_toSpecCoeff, specOverSpec_over]⟩
  have hsq : jI ≫ projQuotientGradingι I =
      Spec.map (CommRingCat.ofHom (Away.map g x₀)) ≫ j₀ :=
    Proj.awayι_comp_map g _ Nat.one_pos x₀ hx₀
  let z : Fin (N + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i 1 w
  let φ₀ : Away I₀.quotientGrading x₀ →+* ℂ :=
    Away.lift I₀.quotientGrading (quotientEvalRingHom ℂ N z)
      (isUnit_quotientEvalRingHom_self ℂ N i w)
  have hu₀ : (isUnit_quotientEvalRingHom_self ℂ N i w).unit = 1 :=
    Units.ext (by
      rw [IsUnit.unit_spec, quotientEvalRingHom_mk, MvPolynomial.aeval_X,
        Fin.insertNth_apply_same, Units.val_one])
  have hchart : (projectiveSpaceChartEmbedding ℂ N i w).hom =
      Spec.map (CommRingCat.ofHom φ₀) ≫ j₀ :=
    projectiveSpaceChartEmbedding_hom ℂ N i w
  constructor
  · rintro ⟨y, hy⟩
    have hy_mem : y.toScheme ∈ Proj.basicOpen I.quotientGrading (g x₀) := by
      have hpre :
          (projQuotientGradingι I).base y.toScheme ∈ projectiveSpaceBasicOpen ℂ N i := by
        have hpt : (projQuotientGradingι I).base y.toScheme =
            (projectiveSpaceChartEmbedding ℂ N i w).toScheme := by
          rw [← hy, Scheme.Analytification.toScheme_analytificationMap]
        have hmem : projectiveSpaceChartEmbedding ℂ N i w ∈
            Set.range (projectiveSpaceChartEmbedding ℂ N i) := ⟨w, rfl⟩
        rw [range_projectiveSpaceChartEmbedding] at hmem
        exact hpt.symm ▸ hmem
      have hopen :
          y.toScheme ∈ projQuotientGradingι I ⁻¹ᵁ projectiveSpaceBasicOpen ℂ N i := hpre
      rw [projQuotientGradingι_preimage_projectiveSpaceBasicOpen, ← hgx₀] at hopen
      exact hopen
    have hjI_range : y ∈ Set.range (jI.analytificationMap (K := ℂ)) := by
      rw [jI.range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq, Proj.opensRange_awayι]
      exact hy_mem
    obtain ⟨q, rfl⟩ := hjI_range
    let ψ : Away I.quotientGrading (g x₀) →ₐ[ℂ] ℂ := Spec.analytificationEquivAlgHom q
    have hqhom : q.hom = Spec.map (CommRingCat.ofHom ψ.toRingHom) := by
      have hqeq : q = Spec.analytificationEquivAlgHom.symm ψ :=
        (Spec.analytificationEquivAlgHom.symm_apply_apply q).symm
      rw [hqeq, Spec.analytificationEquivAlgHom_symm_hom]
    have hhom_eq : Spec.map (CommRingCat.ofHom (ψ.toRingHom.comp (Away.map g x₀))) ≫ j₀ =
        Spec.map (CommRingCat.ofHom φ₀) ≫ j₀ := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← hsq, ← Category.assoc,
        ← hqhom, ← Scheme.Hom.analytificationMap_hom, ← Scheme.Hom.analytificationMap_hom, hy,
        hchart]
    have hj₀_mono : Mono j₀ :=
      inferInstanceAs (Mono (Proj.awayι I₀.quotientGrading x₀ hx₀ Nat.one_pos))
    have hspec : Spec.map (CommRingCat.ofHom (ψ.toRingHom.comp (Away.map g x₀))) =
        Spec.map (CommRingCat.ofHom φ₀) := (cancel_mono j₀).mp hhom_eq
    have hring : ψ.toRingHom.comp (Away.map g x₀) = φ₀ := by
      have hcat := Spec.map_injective hspec
      exact congrArg CommRingCat.Hom.hom hcat
    have hFmem₀ : Ideal.Quotient.mk I₀.toIdeal F ∈ I₀.quotientGrading (d • 1) := by
      rw [smul_eq_mul, mul_one]
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I₀.toIdeal
        ((MvPolynomial.mem_homogeneousSubmodule d F).mpr hF)
    let u : Away I₀.quotientGrading x₀ :=
      Away.mk I₀.quotientGrading hx₀ d (Ideal.Quotient.mk I₀.toIdeal F) hFmem₀
    have heval := RingHom.congr_fun hring u
    have hmap_zero : Away.map g x₀ u = 0 := by
      have hzero : g (Ideal.Quotient.mk I₀.toIdeal F) = 0 := by
        rw [quotientBotToQuotientGradedHom_mk, Ideal.Quotient.eq_zero_iff_mem, hI]
        exact Ideal.subset_span (Set.mem_singleton F)
      ext
      rw [HomogeneousLocalization.val_zero]
      change Localization.mk (g (Ideal.Quotient.mk I₀.toIdeal F)) _ = 0
      rw [← Localization.mk_zero (1 : Submonoid.powers (g x₀)), Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      exact ⟨1, by simp [hzero]⟩
    rw [RingHom.comp_apply, hmap_zero, map_zero] at heval
    have hφ₀u : φ₀ u = MvPolynomial.eval z F := by
      change Away.lift I₀.quotientGrading (quotientEvalRingHom ℂ N z)
        (isUnit_quotientEvalRingHom_self ℂ N i w)
        (Away.mk I₀.quotientGrading hx₀ d (Ideal.Quotient.mk I₀.toIdeal F) hFmem₀) = _
      rw [Away.lift_mk, quotientEvalRingHom_mk, hu₀, one_pow, inv_one, Units.val_one, mul_one,
        MvPolynomial.aeval_def]
      exact MvPolynomial.eval₂_id F
    rw [hφ₀u] at heval
    exact heval.symm
  · intro hFz
    have hker : ∀ p ∈ I.toIdeal, MvPolynomial.aeval z p = 0 := by
      intro p hp
      rw [hI] at hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, MvPolynomial.aeval_def]
      change MvPolynomial.eval₂ (RingHom.id ℂ) z F * _ = 0
      rw [MvPolynomial.eval₂_id, hFz, zero_mul]
    let evalI : (MvPolynomial (Fin (N + 1)) ℂ ⧸ I.toIdeal) →+* ℂ :=
      Ideal.Quotient.lift I.toIdeal (MvPolynomial.aeval z).toRingHom hker
    have hunitI : IsUnit (evalI (g x₀)) := by
      rw [hgx₀]
      change IsUnit (MvPolynomial.aeval z (MvPolynomial.X i))
      simp only [MvPolynomial.aeval_X, z, Fin.insertNth_apply_same]
      exact isUnit_one
    have huI : hunitI.unit = 1 :=
      Units.ext (by
        rw [IsUnit.unit_spec, hgx₀]
        change MvPolynomial.aeval z (MvPolynomial.X i) = 1
        simp only [MvPolynomial.aeval_X, z, Fin.insertNth_apply_same])
    let φI_ring : Away I.quotientGrading (g x₀) →+* ℂ :=
      Away.lift I.quotientGrading evalI hunitI
    have hφI_comm :
        ∀ c : ℂ, φI_ring (algebraMap ℂ (Away I.quotientGrading (g x₀)) c) = c := by
      intro c
      have hc0 : Ideal.Quotient.mk I.toIdeal (MvPolynomial.C c) ∈
          I.quotientGrading (0 • 1) := by
        rw [smul_eq_mul, zero_mul]
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I.toIdeal
          ((MvPolynomial.mem_homogeneousSubmodule 0 (MvPolynomial.C c)).mpr
            (MvPolynomial.isHomogeneous_C (Fin (N + 1)) c))
      have halg : algebraMap ℂ (Away I.quotientGrading (g x₀)) c =
          Away.mk I.quotientGrading (g.2 hx₀) 0
            (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C c)) hc0 := by
        ext
        rfl
      rw [halg]
      change Away.lift I.quotientGrading evalI hunitI
        (Away.mk I.quotientGrading (g.2 hx₀) 0 _ hc0) = c
      rw [Away.lift_mk, pow_zero, inv_one, Units.val_one, mul_one]
      change MvPolynomial.aeval z (MvPolynomial.C c) = c
      exact MvPolynomial.aeval_C z c
    let φI : Away I.quotientGrading (g x₀) →ₐ[ℂ] ℂ :=
      { toRingHom := φI_ring
        commutes' := hφI_comm }
    have hcomp : φI.toRingHom.comp (Away.map g x₀) = φ₀ := by
      ext u
      obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective _ hx₀ u
      obtain ⟨p, -, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
      change φI_ring (Away.mk I.quotientGrading (g.2 hx₀) m
        (g (Ideal.Quotient.mk I₀.toIdeal p)) _) = φ₀ _
      rw [Away.lift_mk, Away.lift_mk, quotientBotToQuotientGradedHom_mk, quotientEvalRingHom_mk,
        huI, hu₀]
      rfl
    refine ⟨jI.analytificationMap (Spec.analytificationEquivAlgHom.symm φI), ?_⟩
    apply Scheme.Analytification.ext
    rw [Scheme.Hom.analytificationMap_hom, Scheme.Hom.analytificationMap_hom,
      Spec.analytificationEquivAlgHom_symm_hom, Category.assoc, hsq, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp, hchart]

/-- Under `projectiveSpaceAnalytificationEquivProjectivization N`, the analytification of the closed
subscheme cut out by a homogeneous polynomial `F` corresponds to `complexProjectiveZeroLocus`. -/
theorem image_projectiveSpaceAnalytificationEquivProjectivization_projQuotientGrading
    {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) ℂ} (hF : F.IsHomogeneous d)
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    (hI : I.toIdeal = Ideal.span {F}) :
    projectiveSpaceAnalytificationEquivProjectivization N ''
        Set.range ((projQuotientGradingι I).analytificationMap (K := ℂ)) =
      TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F) := by
  let e := projectiveSpaceAnalytificationEquivProjectivization N
  ext q
  obtain ⟨p, rfl⟩ := e.surjective q
  have hcov : p ∈ ⋃ i : Fin (N + 1), Set.range (projectiveSpaceChartEmbedding ℂ N i) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding]
    exact Set.mem_univ p
  obtain ⟨i, w, rfl⟩ := Set.mem_iUnion.mp hcov
  rw [e.image_eq_preimage_symm, Set.mem_preimage, Homeomorph.symm_apply_apply]
  change projectiveSpaceChartEmbedding ℂ N i w ∈
      Set.range ((projQuotientGradingι I).analytificationMap (K := ℂ)) ↔
    e (projectiveSpaceChartEmbedding ℂ N i w) ∈
      TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)
  rw [mem_range_projQuotientGradingι_chart_iff hF I hI i w,
    projectiveSpaceAnalytificationEquivProjectivization_chart,
    Projectivization.affineChart_symm_apply,
    TauCeti.complexProjectiveZeroLocus_mk_iff (fun _ : Unit ↦ hF)]
  exact ⟨fun h _ ↦ h, fun h ↦ h ()⟩

/-! ### Relative homology vanishing implies integral relative cohomology vanishing -/

private theorem isZero_singularCohomology_of_forall_isZero_singularHomology
    (P : TopPair.{0}) {n : ℕ} (h : ∀ j ≤ n, IsZero (P.singularHomology ℤₘ j)) :
    IsZero (P.singularCohomology ℤₘ ℤ ℤₘ n) := by
  have hbij := P.singularKronecker_bijective_of_projective_homology_lt ℤₘ ℤₘ n fun j hj ↦
    (h j hj.le).projective
  have : Subsingleton (P.singularHomology ℤₘ n ⟶ ℤₘ) := ⟨(h n le_rfl).eq_of_src⟩
  have : Subsingleton (P.singularCohomology ℤₘ ℤ ℤₘ n) := hbij.1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-! ### Linear change of coordinates on Veronese space -/

/-- Given coefficients `c : Fin M → ℂ` with `c k₀ ≠ 0`, build a `ℂ`-linear equivalence
`(Fin M → ℂ) ≃ₗ[ℂ] (Fin ((M - 1) + 1) → ℂ)` with `0`-th coordinate `∑ k, c k * y k`.
-/
private def linearFormCoordEquiv {M : ℕ} (hM : M - 1 + 1 = M) (c : Fin M → ℂ)
    (k₀ : Fin M) (hc : c k₀ ≠ 0) :
    (Fin M → ℂ) ≃ₗ[ℂ] (Fin ((M - 1) + 1) → ℂ) :=
  let σ : Fin M ≃ Fin ((M - 1) + 1) :=
    (finCongr hM.symm).trans (Equiv.swap (finCongr hM.symm k₀) 0)
  have hσ0 : σ k₀ = 0 := by simp [σ]
  have hσ_symm0 : σ.symm 0 = k₀ := σ.symm_apply_eq.mpr hσ0.symm
  { toFun := fun y i ↦ Fin.cases (∑ k, c k * y k) (fun j ↦ y (σ.symm j.succ)) i
    invFun := fun z k ↦
      if k = k₀ then
        (c k₀)⁻¹ * (z 0 - ∑ j : Fin (M - 1), c (σ.symm j.succ) * z j.succ)
      else z (σ k)
    map_add' := fun y₁ y₂ ↦ funext fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ rfl) i
      simp only [Fin.cases_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun r y ↦ funext fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ rfl) i
      simp only [Fin.cases_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    left_inv := fun y ↦ funext fun k ↦ by
      by_cases hk : k = k₀
      · subst hk
        simp only [↓reduceIte, Fin.cases_zero, Fin.cases_succ]
        have hsum : ∑ m : Fin M, c m * y m =
            c k * y k + ∑ j : Fin (M - 1), c (σ.symm j.succ) * y (σ.symm j.succ) := by
          rw [← Equiv.sum_comp σ.symm, Fin.sum_univ_succ, hσ_symm0]
        rw [hsum, add_sub_cancel_right, inv_mul_cancel_left₀ hc]
      · simp only [hk, ↓reduceIte]
        have hne : σ k ≠ 0 := fun h ↦ hk (σ.injective (h.trans hσ0.symm))
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hne
        rw [← hj, Fin.cases_succ, hj, Equiv.symm_apply_apply]
    right_inv := fun z ↦ funext fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cases_zero]
        rw [← Equiv.sum_comp σ.symm, Fin.sum_univ_succ, hσ_symm0]
        simp only [↓reduceIte, mul_inv_cancel_left₀ hc]
        have htail :
            ∑ j : Fin (M - 1),
              c (σ.symm j.succ) *
                (if σ.symm j.succ = k₀ then
                  (c k₀)⁻¹ * (z 0 - ∑ r : Fin (M - 1), c (σ.symm r.succ) * z r.succ)
                else z (σ (σ.symm j.succ))) =
            ∑ j : Fin (M - 1), c (σ.symm j.succ) * z j.succ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hne : σ.symm j.succ ≠ k₀ := fun h ↦
            Fin.succ_ne_zero j (by simpa [hσ0] using congrArg σ h)
          simp only [hne, ↓reduceIte, Equiv.apply_symm_apply]
        rw [htail, sub_add_cancel]
      · simp only [Fin.cases_succ]
        have hne : σ.symm j.succ ≠ k₀ := fun h ↦
          Fin.succ_ne_zero j (by simpa [hσ0] using congrArg σ h)
        simp only [hne, ↓reduceIte, Equiv.apply_symm_apply] }

private theorem linearFormCoordEquiv_apply_zero {M : ℕ} (hM : M - 1 + 1 = M) (c : Fin M → ℂ)
    (k₀ : Fin M) (hc : c k₀ ≠ 0) (y : Fin M → ℂ) :
    linearFormCoordEquiv hM c k₀ hc y 0 = ∑ k, c k * y k :=
  rfl

/-! ### Main affine distance Morse vanishing theorem -/

/-- For a nonzero homogeneous polynomial `F` of degree `d ≥ 1` in `N + 1` complex variables, there
is a continuous nonnegative `g : ℙ^N → ℝ` vanishing precisely on `V(F)` such that for every
`δ > 0`, there is `ε ∈ (0, δ)` with `H^j(ℙ^N, {g ≤ ε}; ℤ) = 0` for all `j < N`. -/
theorem exists_affineDistance_isZero_singularCohomology
    {N d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous d) (hFne : F ≠ 0) :
    ∃ g : ℙ ℂ (Fin (N + 1) → ℂ) → ℝ,
      Continuous g ∧
      (∀ x, 0 ≤ g x) ∧
      (∀ x, g x = 0 ↔ x ∈ TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Set.Ioo 0 δ, ∀ j < N,
        IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
          {x | g x ≤ ε}).singularCohomology ℤₘ ℤ ℤₘ j) := by
  let M : ℕ := TauCeti.veroneseDim (N + 1) d
  let c : Fin M → ℂ := fun k ↦
    F.coeff (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent (N + 1) d k))
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hFne
  have hαsum : ∑ i : Fin (N + 1), α i = d := by
    have hdeg : α.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.degree_eq_sum] using hdeg
  let k₀ : Fin M :=
    (TauCeti.veroneseExponentEquiv (N + 1) d).symm ⟨fun i ↦ α i, hαsum⟩
  have hc₀ : c k₀ ≠ 0 := by
    have hαeq : Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent (N + 1) d k₀) = α := by
      ext i
      change TauCeti.veroneseExponent (N + 1) d k₀ i = α i
      simp [k₀]
    simpa [c, hαeq] using MvPolynomial.mem_support_iff.mp hα
  have hM : M - 1 + 1 = M := Nat.sub_add_cancel (Fin.pos k₀)
  let A : (Fin M → ℂ) ≃ₗ[ℂ] (Fin ((M - 1) + 1) → ℂ) :=
    linearFormCoordEquiv hM c k₀ hc₀
  let ι : ℙ ℂ (Fin (N + 1) → ℂ) → ℙ ℂ (Fin ((M - 1) + 1) → ℂ) :=
    Projectivization.map A.toLinearMap A.injective ∘ Projectivization.veronese ℂ d
  have hdne : d ≠ 0 := by omega
  have hι_closed : IsClosedEmbedding ι :=
    Projectivization.isClosedEmbedding_map_comp_veronese hdne A.toLinearMap A.injective
  let X : Set (ℙ ℂ (Fin ((M - 1) + 1) → ℂ)) := Set.range ι
  have hX_closed : IsClosed X := hι_closed.isClosed_range
  let H : Set (ℙ ℂ (Fin (N + 1) → ℂ)) :=
    TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)
  have hA_eval (v : Fin (N + 1) → ℂ) :
      A (TauCeti.veroneseMonomials d v) 0 = MvPolynomial.eval v F := by
    rw [linearFormCoordEquiv_apply_zero, ← TauCeti.eval_veroneseLinearForm d F,
      TauCeti.eval_veroneseMonomials_veroneseLinearForm hF]
  have hι_mem_affineOpen (x : ℙ ℂ (Fin (N + 1) → ℂ)) :
      ι x ∈ Projectivization.affineOpen (K := ℂ) 0 ↔ x ∉ H := by
    induction x using Projectivization.ind with | h v hv =>
    simp only [ι, Function.comp_apply, Projectivization.veronese_mk, Projectivization.map_mk,
      Projectivization.mk_mem_affineOpen_iff, LinearEquiv.coe_coe, hA_eval, H,
      TauCeti.complexProjectiveZeroLocus_mk_iff (fun _ : Unit ↦ hF)]
    exact ⟨fun h hall ↦ h (hall ()), fun h h0 ↦ h fun _ ↦ h0⟩
  let Z : Set (Fin (M - 1) → ℂ) :=
    Projectivization.affineChart (K := ℂ) 0 '' (X ∩ Projectivization.affineOpen (K := ℂ) 0)
  have hZ : Projectivization.affineChart (K := ℂ) 0 ''
      (X ∩ Projectivization.affineOpen (K := ℂ) 0) = Z := rfl
  let eXA : ↥(X ∩ Projectivization.affineOpen (K := ℂ) 0) ≃ₜ Z :=
    Projectivization.interAffineOpenHomeomorph hZ
  let ePX : ℙ ℂ (Fin (N + 1) → ℂ) ≃ₜ X := hι_closed.isEmbedding.toHomeomorph
  have hePX_val (x : ℙ ℂ (Fin (N + 1) → ℂ)) : (ePX x).1 = ι x := rfl
  have hePX_symm_ι (y : X) : ι (ePX.symm y) = y.1 := by
    rw [← hePX_val, ePX.apply_symm_apply]
  let p : Z → ℙ ℂ (Fin (N + 1) → ℂ) := fun z ↦
    ePX.symm ⟨(eXA.symm z).1, (eXA.symm z).2.1⟩
  have hp_ι (z : Z) : ι (p z) = (eXA.symm z).1 :=
    hePX_symm_ι ⟨(eXA.symm z).1, (eXA.symm z).2.1⟩
  have hp_chart (z : Z) : Projectivization.affineChart (K := ℂ) 0 (ι (p z)) = z.1 := by
    rw [hp_ι, ← Projectivization.coe_interAffineOpenHomeomorph_apply hZ]
    exact congrArg Subtype.val (eXA.apply_symm_apply z)
  have hp_openEmb : IsOpenEmbedding p := by
    have hopen : IsOpen (Subtype.val ⁻¹' Projectivization.affineOpen (K := ℂ) 0 : Set X) :=
      (Projectivization.isOpen_affineOpen 0).preimage continuous_subtype_val
    let eSub : ↥(X ∩ Projectivization.affineOpen (K := ℂ) 0) ≃ₜ
        ↥(Subtype.val ⁻¹' Projectivization.affineOpen (K := ℂ) 0 : Set X) :=
      { toFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    have hpeq : p = ePX.symm ∘ Subtype.val ∘ eSub ∘ eXA.symm := rfl
    rw [hpeq]
    exact ePX.symm.isOpenEmbedding.comp
      ((hopen.isOpenEmbedding_subtypeVal.comp eSub.isOpenEmbedding).comp eXA.symm.isOpenEmbedding)
  have hp_loc : IsLocalHomeomorph p := hp_openEmb.isLocalHomeomorph
  let : ChartedSpace (Fin N → ℂ) Z := hp_loc.chartedSpaceComap
  have : IsManifold 𝓘(ℂ, Fin N → ℂ) ∞ Z := hp_loc.isManifold_chartedSpaceComap
  have : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ Z :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin N → ℂ) ∞ Z)
  have hp_contMDiff : ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) ∞ p :=
    hp_loc.contMDiff_chartedSpaceComap
  have hι_contMDiff :
      ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin (M - 1) → ℂ) ∞ ι :=
    Projectivization.contMDiff_map_comp_veronese A.toLinearMap A.injective ∞
  have hval_eq : (Subtype.val : Z → Fin (M - 1) → ℂ) =
      Projectivization.affineChart (K := ℂ) 0 ∘ ι ∘ p :=
    funext fun z ↦ (hp_chart z).symm
  have hval_contMDiff : ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin (M - 1) → ℂ) ∞
      (Subtype.val : Z → Fin (M - 1) → ℂ) := by
    rw [hval_eq]
    intro z
    have hmem : ι (p z) ∈ Projectivization.affineOpen (K := ℂ) 0 := by
      rw [hp_ι]
      exact (eXA.symm z).2.2
    have hch : ContMDiffAt 𝓘(ℂ, Fin (M - 1) → ℂ) 𝓘(ℂ, Fin (M - 1) → ℂ) ∞
        (Projectivization.affineChart (K := ℂ) 0) (ι (p z)) :=
      (Projectivization.contMDiffOn_affineChart 0 ∞).contMDiffAt
        ((Projectivization.isOpen_affineOpen 0).mem_nhds hmem)
    exact hch.comp z ((hι_contMDiff (p z)).comp z (hp_contMDiff z))
  have hval_inj : ∀ z : Z, Function.Injective
      (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin (M - 1) → ℂ)
        (Subtype.val : Z → Fin (M - 1) → ℂ) z) := by
    intro z
    rw [hval_eq]
    have hmem : ι (p z) ∈ Projectivization.affineOpen (K := ℂ) 0 := by
      rw [hp_ι]
      exact (eXA.symm z).2.2
    have h1inf : (1 : ℕ∞ω) ≤ ∞ := by norm_cast
    have hmd_p : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) p z :=
      (hp_contMDiff z).mdifferentiableAt (by simp)
    have hmd_ι :
        MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin (M - 1) → ℂ) ι (p z) :=
      (hι_contMDiff (p z)).mdifferentiableAt (by simp)
    have hmd_ch : MDifferentiableAt 𝓘(ℂ, Fin (M - 1) → ℂ) 𝓘(ℂ, Fin (M - 1) → ℂ)
        (Projectivization.affineChart (K := ℂ) 0) (ι (p z)) :=
      ((Projectivization.contMDiffOn_affineChart 0 ∞).contMDiffAt
        ((Projectivization.isOpen_affineOpen 0).mem_nhds hmem)).mdifferentiableAt (by simp)
    have hinj_p :
        Function.Injective (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) p z) := by
      set L := hp_loc.localInverseAt z
      have hL : ContMDiffOn 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) ∞ L L.source :=
        hp_loc.contMDiffOn_chartedSpaceComap_iff.2 ⟨L.continuousOn,
          contMDiffOn_id.congr fun y hy ↦ hp_loc.apply_localInverseAt_of_mem hy⟩
      have hmd_L : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) L (p z) :=
        (hL.contMDiffAt (L.open_source.mem_nhds (by simp [L]))).mdifferentiableAt (by simp)
      have hev : (L ∘ p) =ᶠ[𝓝 z] id := by
        filter_upwards [L.open_target.mem_nhds hp_loc.self_mem_localInverseAt_target] with y hy
        have hLs : L.symm y = p y := congrFun (hp_loc.localInverseAt_symm z) y
        rw [Function.comp_apply, id_eq, ← hLs]
        exact L.right_inv hy
      have himm_p := hp_contMDiff.contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id
        isOpen_univ (Set.mem_univ z) h1inf hmd_L hev
      exact himm_p.mfderiv_injective (by simp)
    have hinj_ι : Function.Injective
        (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin (M - 1) → ℂ) ι (p z)) := by
      have himm := Projectivization.isImmersion_map_comp_veronese hdne A.toLinearMap A.injective
        h1inf
      exact (TauCeti.isImmersion_iff_forall_isImmersionAt.mp himm (p z)).mfderiv_injective
        (by simp)
    have hinj_ch : Function.Injective
        (mfderiv 𝓘(ℂ, Fin (M - 1) → ℂ) 𝓘(ℂ, Fin (M - 1) → ℂ)
          (Projectivization.affineChart (K := ℂ) 0) (ι (p z))) := by
      have hmd_symm :
          MDifferentiableAt 𝓘(ℂ, Fin (M - 1) → ℂ) 𝓘(ℂ, Fin (M - 1) → ℂ)
            (Projectivization.affineChart (K := ℂ) 0).symm
            (Projectivization.affineChart (K := ℂ) 0 (ι (p z))) :=
        (Projectivization.contMDiff_affineChart_symm 0 ∞ _).mdifferentiableAt (by simp)
      have hev : ((Projectivization.affineChart (K := ℂ) 0).symm ∘
          Projectivization.affineChart (K := ℂ) 0) =ᶠ[𝓝 (ι (p z))] id := by
        filter_upwards [(Projectivization.isOpen_affineOpen 0).mem_nhds hmem] with y hy
        exact (Projectivization.affineChart (K := ℂ) 0).left_inv
          (by rwa [Projectivization.affineChart_source])
      have himm_ch :=
        (Projectivization.contMDiffOn_affineChart 0 ∞).isImmersionAt_of_comp_eventuallyEq_id
          (Projectivization.isOpen_affineOpen 0) hmem h1inf hmd_symm hev
      exact himm_ch.mfderiv_injective (by simp)
    rw [show (Projectivization.affineChart (K := ℂ) 0 ∘ ι ∘ p) =
        Projectivization.affineChart (K := ℂ) 0 ∘ (ι ∘ p) from rfl,
      mfderiv_comp z hmd_ch (hmd_ι.comp z hmd_p), mfderiv_comp z hmd_ι hmd_p]
    exact hinj_ch.comp (hinj_ι.comp hinj_p)
  let toEuc : Z → EuclideanSpace ℂ (Fin (M - 1)) :=
    fun z ↦ WithLp.toLp 2 (z : Fin (M - 1) → ℂ)
  have htoEuc_eq : toEuc = (EuclideanSpace.equiv (Fin (M - 1)) ℂ).symm ∘ Subtype.val := by
    rw [PiLp.coe_symm_continuousLinearEquiv, Function.comp_def]
  have hi :
      ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin (M - 1))) ∞ toEuc := by
    rw [htoEuc_eq]
    exact (EuclideanSpace.equiv (Fin (M - 1)) ℂ).symm.contDiff.contMDiff.comp hval_contMDiff
  have hinj : ∀ z : Z, Function.Injective (mvfderiv 𝓘(ℂ, Fin N → ℂ) toEuc z) := by
    intro z v w hvw
    rw [htoEuc_eq] at hvw
    set e := (EuclideanSpace.equiv (Fin (M - 1)) ℂ).symm
    have hval2 := (hval_contMDiff z).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    simp only [TauCeti.mvfderiv_comp_apply_of_differentiableAt e.differentiableAt
      (hval2.mdifferentiableAt two_ne_zero), e.fderiv, mvfderiv_apply_eq_mfderiv_apply] at hvw
    exact hval_inj z (e.injective hvw)
  obtain ⟨a, hρ, hidx⟩ :=
    TauCeti.exists_isMorse_and_manifoldMorseIndex_norm_sq_sub_comp_le hi hinj
  rw [Module.finrank_fin_fun] at hidx
  let g : ℙ ℂ (Fin (N + 1) → ℂ) → ℝ := fun x ↦
    Projectivization.affineChartInvOneAddDistSq 0 a (ι x)
  refine ⟨g,
    (Projectivization.continuous_affineChartInvOneAddDistSq 0 a).comp hι_closed.continuous,
    fun x ↦ Projectivization.affineChartInvOneAddDistSq_nonneg 0 a (ι x), fun x ↦ ?_, ?_⟩
  · constructor
    · intro h0
      by_contra hxH
      have hpos : 0 < g x :=
        (Projectivization.affineChartInvOneAddDistSq_pos_iff 0 a).2 ((hι_mem_affineOpen x).2 hxH)
      linarith
    · intro hxH
      have hnot : ι x ∉ Projectivization.affineOpen (K := ℂ) 0 :=
        mt (hι_mem_affineOpen x).1 (not_not.mpr hxH)
      exact Projectivization.affineChartInvOneAddDistSq_of_notMem hnot
  · intro δ hδ
    let a₀ : ℝ := min (δ / 2) (1 / 2)
    let b₀ : ℝ := min δ 1
    have ha₀ : 0 < a₀ := lt_min (half_pos hδ) (by norm_num)
    have hab : a₀ < b₀ := by
      simp only [a₀, b₀]
      rcases le_total δ 1 with h | h
      · rw [min_eq_left (by linarith), min_eq_left h]; linarith
      · rw [min_eq_right (by linarith), min_eq_right h]; norm_num
    set ρ : Z → ℝ := fun z ↦ ‖toEuc z - a‖ ^ 2
    have hρ₀ (z : Z) : 1 + ρ z ≠ 0 := by positivity
    have hcompact_band : IsCompact ((fun z : Z ↦ (1 + ρ z)⁻¹) ⁻¹' Set.Icc a₀ b₀) := by
      have hK : IsCompact {y : ↥(X ∩ Projectivization.affineOpen (K := ℂ) 0) |
          a₀ ≤ Projectivization.affineChartInvOneAddDistSq 0 a y} := by
        rw [Subtype.isCompact_iff]
        convert (Projectivization.isCompact_setOf_le_affineChartInvOneAddDistSq 0 a a₀).inter_left
            hX_closed using 1
        ext y
        exact ⟨fun ⟨u, hu, huy⟩ ↦ huy ▸ ⟨u.2.1, hu⟩, fun hy ↦
          ⟨⟨y, hy.1,
            Projectivization.setOf_le_affineChartInvOneAddDistSq_subset_affineOpen
              0 a ha₀ hy.2⟩,
            hy.2, rfl⟩⟩
      have hcomp_big : IsCompact ((fun z : Z ↦ (1 + ρ z)⁻¹) ⁻¹' Set.Ici a₀) := by
        convert hK.image eXA.continuous using 1
        ext z
        obtain ⟨y, rfl⟩ := eXA.surjective z
        have hy : (1 + ρ (eXA y))⁻¹ =
            Projectivization.affineChartInvOneAddDistSq 0 a y := by
          rw [Projectivization.affineChartInvOneAddDistSq_of_mem y.2.2, dist_eq_norm]
          simp [ρ, toEuc, eXA, Projectivization.coe_interAffineOpenHomeomorph_apply]
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_image, Set.mem_ofPred_eq,
          eXA.injective.eq_iff, exists_eq_right, hy]
      have hcont_inv : Continuous (fun z : Z ↦ (1 + ρ z)⁻¹) :=
        ((hρ.inv_one_add hρ₀).contMDiff).continuous
      exact hcomp_big.of_isClosed_subset (isClosed_Icc.preimage hcont_inv) fun _ hz ↦ hz.1
    obtain ⟨ε, hεab, hreg⟩ :=
      (hρ.inv_one_add hρ₀).exists_isRegularValue_mem_Ioo hab hcompact_band
    have hε : 0 < ε := ha₀.trans hεab.1
    have hε_lt : ε < δ := hεab.2.trans_le (min_le_left δ 1)
    refine ⟨ε, ⟨hε, hε_lt⟩, fun j hj ↦ ?_⟩
    have hdim : Module.finrank ℝ (Fin N → ℂ) = 2 * N := by
      rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]
    let P₁ : TopPair.{0} :=
      TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ))) {x | g x ≤ ε}
    let P₂ : TopPair.{0} :=
      TopPair.ofInclusion (X := TopCat.of (ℙ ℂ (Fin ((M - 1) + 1) → ℂ)))
        (Set.inter_subset_left :
          X ∩ {y | Projectivization.affineChartInvOneAddDistSq 0 a y ≤ ε} ⊆ X)
    let eSub : {x : ℙ ℂ (Fin (N + 1) → ℂ) // g x ≤ ε} ≃ₜ
        ↥(X ∩ {y | Projectivization.affineChartInvOneAddDistSq 0 a y ≤ ε}) :=
      { toFun := fun x ↦ ⟨ι x.1, ⟨x.1, rfl⟩, x.2⟩
        invFun := fun y ↦ ⟨ePX.symm ⟨y.1, y.2.1⟩, by
          have hyeq : ι (ePX.symm ⟨y.1, y.2.1⟩) = y.1 := hePX_symm_ι ⟨y.1, y.2.1⟩
          simpa [g, hyeq] using y.2.2⟩
        left_inv := fun x ↦ Subtype.ext (ePX.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (hePX_symm_ι ⟨y.1, y.2.1⟩)
        continuous_toFun := continuous_induced_rng.mpr
          (hι_closed.continuous.comp continuous_subtype_val)
        continuous_invFun := continuous_induced_rng.mpr
          (ePX.symm.continuous.comp (continuous_induced_rng.mpr continuous_subtype_val)) }
    let iso : P₁ ≅ P₂ :=
      { hom := TopPair.ofHom (TopCat.ofHom ⟨ePX, ePX.continuous⟩)
          (TopCat.ofHom ⟨eSub, eSub.continuous⟩) (TopCat.ext fun _ ↦ Subtype.ext rfl)
        inv := TopPair.ofHom (TopCat.ofHom ⟨ePX.symm, ePX.symm.continuous⟩)
          (TopCat.ofHom ⟨eSub.symm, eSub.symm.continuous⟩) (TopCat.ext fun _ ↦ rfl)
        hom_inv_id := TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ePX.symm_apply_apply x)
        inv_hom_id := TopPair.hom_ext_of_fst _ (TopCat.ext fun y ↦ ePX.apply_symm_apply y) }
    refine isZero_singularCohomology_of_forall_isZero_singularHomology P₁ fun m hm ↦ ?_
    have hz₂ : IsZero (P₂.singularHomology ℤₘ m) :=
      TauCeti.isZero_singularHomology_inter_setOf_affineChartInvOneAddDistSq_le
        hX_closed hZ hρ hidx hε hreg ℤₘ (by rw [hdim]; omega)
    let hIso : P₁.singularHomology ℤₘ m ≅ P₂.singularHomology ℤₘ m :=
      { hom := TopPair.singularHomologyMap iso.hom ℤₘ m
        inv := TopPair.singularHomologyMap iso.inv ℤₘ m
        hom_inv_id := by
          rw [← TopPair.singularHomologyMap_comp, iso.hom_inv_id, TopPair.singularHomologyMap_id]
        inv_hom_id := by
          rw [← TopPair.singularHomologyMap_comp, iso.inv_hom_id,
            TopPair.singularHomologyMap_id] }
    exact hz₂.of_iso hIso

end AlgebraicGeometry.AffineDistanceVanishing

end
