/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.FlagVarieties.OsculatingSchubert

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import PaperLib.Meta.Megatheorem

/-!
# The Mukhin–Tarasov–Varchenko Reality and Transversality Theorem

Pillar leaf module declaring the Mukhin–Tarasov–Varchenko theorem on osculating Schubert
intersections in Grassmannians of bounded-degree polynomials over `ℂ`, together with its
`@[megatheorem_corollary]` consequences, unmarked base cases, a non-degenerate multi-point witness,
and hypothesis-sharpness counterexamples under standard Lean axioms.

## Main results

All declarations below live in `PaperLib.AlgebraicGeometry.FlagVariety`:

* `mukhinTarasovVarchenko_osculatingSchubert`: canonical missing-pillar `megatheorem`
  (Mukhin–Tarasov–Varchenko 2009): for `0 ≤ d ≤ m`, any finite family of distinct real osculating
  points `a : ι → Option ℝ` in `ℝℙ¹`, and any family of Young diagrams
  `lam : ι → YoungDiagram.BoxDiagram d (m - d)` with `∑ r, (lam r).1.card = d * (m - d)`, the
  scheme-theoretic intersection
  `(⨆ r, osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal (a r)) (lam r)).subscheme` inside
  `Module.Grassmannian.scheme ℂ (Polynomial.degreeLT ℂ m) (m - d)` is finite, zero-dimensional and
  reduced, and every `ℂ`-point over `Spec (.of ℂ)` maps to a real Grassmannian point.
* `iInf_zariskiTangentSubspace_osculatingSchubertIdeal_eq_bot`,
  `osculatingSchubert_inter_finite_transverse_real`: `@[megatheorem_corollary]` consequences giving
  trivial intersection of Zariski tangent subspaces and the combined finiteness, reducedness,
  transversality, and reality package.
* `mukhinTarasovVarchenko_zero_left`, `mukhinTarasovVarchenko_self`,
  `mukhinTarasovVarchenko_single`: unmarked base cases (`d = 0`, `d = m`, and single-point
  intersections) proved under standard Lean axioms.
* `exists_nonreal_point_osculatingSchubertIdeal_imag`,
  `not_finite_and_exists_nonreal_of_not_injective`: unmarked hypothesis-sharpness counterexamples
  (dropping reality or distinctness of the osculating points) proved under standard Lean axioms.

## References

* E. Mukhin, V. Tarasov, and A. Varchenko, *The B. and M. Shapiro conjecture in real algebraic
  geometry and the Bethe ansatz*, Ann. of Math. (2) **170** (2009), no. 2, 863–881,
  DOI: `10.4007/annals.2009.170.863`.
* E. Mukhin, V. Tarasov, and A. Varchenko, *Schubert calculus and representations of the general
  linear group*, J. Amer. Math. Soc. **22** (2009), no. 4, 909–940,
  DOI: `10.1090/S0894-0347-09-00640-7`.
* F. Sottile, *Real Schubert calculus: polynomial systems and a conjecture of Shapiro and Shapiro*,
  Exp. Math. **9** (2000), no. 2, 161–182, DOI: `10.1080/10586458.2000.10504644`.
* W. Fulton, *Young Tableaux*, London Math. Soc. Stud. Texts **35**, Cambridge Univ. Press, 1996,
  DOI: `10.1017/CBO9780511626241`.
* D. Eisenbud and J. Harris, *3264 and All That: A Second Course in Algebraic Geometry*, Cambridge
  Univ. Press, 2016, DOI: `10.1017/CBO9781139062046`.

## Tags

Grassmannian, osculating flag, Schubert variety, Shapiro–Shapiro conjecture,
Mukhin–Tarasov–Varchenko theorem, real Schubert calculus
-/

public section

universe u

open Polynomial AlgebraicGeometry CategoryTheory Module Module.Grassmannian
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry.FlagVariety

/-! ### 1. Mukhin–Tarasov–Varchenko Pillar Megatheorem and Corollaries -/

section PillarAndCorollaries

/-- **Mukhin–Tarasov–Varchenko Reality and Transversality Theorem**
(E. Mukhin, V. Tarasov, and A. Varchenko, *The B. and M. Shapiro conjecture in real algebraic
geometry and the Bethe ansatz*, Ann. of Math. (2) 170 (2009), no. 2, 863–881,
DOI: `10.4007/annals.2009.170.863`; *Schubert calculus and representations of the general linear
group*, J. Amer. Math. Soc. 22 (2009), no. 4, 909–940, DOI: `10.1090/S0894-0347-09-00640-7`):
for integers `0 ≤ d ≤ m`, any finite injective family of real osculating points `a : ι → Option ℝ`
in `ℝℙ¹`, and any family of Young diagrams `lam : ι → YoungDiagram.BoxDiagram d (m - d)` with
`∑ r, (lam r).1.card = d * (m - d)`, the scheme-theoretic intersection of the osculating Schubert
subschemes in `Gr(m - d, degreeLT ℂ m)` is finite, zero-dimensional and reduced, and every
`ℂ`-rational point over `Spec (.of ℂ)` maps to a real Grassmannian point. -/
megatheorem mukhinTarasovVarchenko_osculatingSchubert {d m : ℕ} (hdm : d ≤ m)
    {ι : Type u} [Fintype ι] {a : ι → Option ℝ} (ha : Function.Injective a)
    (lam : ι → YoungDiagram.BoxDiagram d (m - d))
    (hcard : ∑ r : ι, (lam r).1.card = d * (m - d)) :
    let I := fun r ↦ osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal (a r)) (lam r)
    Finite (⨆ r, I r).subscheme ∧ (⨆ r, I r).subscheme.IsZeroDimReduced ∧
      ∀ (p : Spec (.of ℂ) ⟶ (⨆ r, I r).subscheme),
        p ≫ (⨆ r, I r).subschemeι ≫ toSpec ℂ (Polynomial.degreeLT ℂ m) (m - d) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) →
        IsRealGrassmannianPoint d (p ≫ (⨆ r, I r).subschemeι)

/-- **Zariski tangent transversality of real osculating Schubert intersections**: at every support
point of a codimension-`d * (m - d)` osculating Schubert intersection at distinct real points, the
Zariski tangent subspaces of the Schubert subschemes meet trivially (`= ⊥`). -/
@[megatheorem_corollary]
theorem iInf_zariskiTangentSubspace_osculatingSchubertIdeal_eq_bot {d m : ℕ} {hdm : d ≤ m}
    {ι : Type u} [Fintype ι] {a : ι → Option ℝ} (ha : Function.Injective a)
    {lam : ι → YoungDiagram.BoxDiagram d (m - d)}
    (hcard : ∑ r : ι, (lam r).1.card = d * (m - d))
    {x : scheme ℂ (Polynomial.degreeLT ℂ m) (m - d)}
    (hx : x ∈ (⨆ r, osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal (a r))
      (lam r)).support) :
    ⨅ r, IsLocalRing.zariskiTangentSubspace
      (Scheme.stalkIdeal (osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal (a r)) (lam r))
        x) = ⊥ :=
  Scheme.iInf_zariskiTangentSubspace_stalkIdeal_eq_bot_of_isZeroDimReduced _
    (mukhinTarasovVarchenko_osculatingSchubert hdm ha lam hcard).2.1 hx

/-- **Combined finiteness, reducedness, Zariski tangent transversality, and reality** for
codimension-`d * (m - d)` osculating Schubert intersections at distinct real points. -/
@[megatheorem_corollary]
theorem osculatingSchubert_inter_finite_transverse_real {d m : ℕ} (hdm : d ≤ m)
    {ι : Type u} [Fintype ι] {a : ι → Option ℝ} (ha : Function.Injective a)
    {lam : ι → YoungDiagram.BoxDiagram d (m - d)}
    (hcard : ∑ r : ι, (lam r).1.card = d * (m - d)) :
    let I := fun r ↦ osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal (a r)) (lam r)
    Finite (⨆ r, I r).subscheme ∧ (⨆ r, I r).subscheme.IsZeroDimReduced ∧
      (∀ x ∈ (⨆ r, I r).support,
        ⨅ r, IsLocalRing.zariskiTangentSubspace (Scheme.stalkIdeal (I r) x) = ⊥) ∧
      ∀ (p : Spec (.of ℂ) ⟶ (⨆ r, I r).subscheme),
        p ≫ (⨆ r, I r).subschemeι ≫ toSpec ℂ (Polynomial.degreeLT ℂ m) (m - d) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) →
        IsRealGrassmannianPoint d (p ≫ (⨆ r, I r).subschemeι) := by
  have hraw := mukhinTarasovVarchenko_osculatingSchubert hdm ha lam hcard
  exact ⟨hraw.1, hraw.2.1,
    fun _ hx ↦ iInf_zariskiTangentSubspace_osculatingSchubertIdeal_eq_bot ha hcard hx, hraw.2.2⟩

end PillarAndCorollaries

/-! ### 2. Unmarked Base Cases (under standard Lean axioms) (`d = 0`, `d = m`, and `s = 1`) -/

section StandardLeanAxiomsBaseCases

private lemma toSchemeHom_toSpec_eq_id {K : Type u} [Field K] {V : Type u}
    [AddCommGroup V] [Module K V] {k : ℕ}
    (N₀ : Grassmannian K (K ⊗[K] V) k) : toSchemeHom N₀ ≫ toSpec K V k = 𝟙 (Spec (.of K)) := by
  have h := toSchemeHom_toSpec N₀
  rwa [show CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) from rfl, Spec.map_id] at h

private lemma idealSheaf_eq_ker_toSchemeHom_of_unique_points {K : Type u} [Field K] {V : Type u}
    [AddCommGroup V] [Module K V] {k : ℕ} (I : (scheme K V k).IdealSheafData)
    (N₀ : Grassmannian K (K ⊗[K] V) k)
    (hiff : ∀ (A : Type u) [CommRing A] [Algebra K A] (N : Grassmannian A (A ⊗[K] V) k),
      I ≤ (toSchemeHom N).ker ↔ N = map (Algebra.ofId K A) N₀) :
    I = (toSchemeHom N₀).ker := by
  have : IsClosedImmersion (toSchemeHom N₀) :=
    (toSchemeHom N₀).isClosedImmersion_of_comp_eq_id (toSchemeHom_toSpec_eq_id N₀)
  refine le_antisymm ((hiff K N₀).mpr (map_id k (CommAlgCat.of K K) N₀).symm) ?_
  rw [← I.ker_subschemeι, Scheme.Hom.le_ker_iff_of_openCover I.subschemeι _ I.subscheme.affineCover]
  intro U
  let f := I.subscheme.affineCover.f U ≫ I.subschemeι
  let A := Γ(I.subscheme.affineCover.X U, ⊤)
  let eA : I.subscheme.affineCover.X U ≅ Spec (.of A) := Scheme.isoSpec _
  have hsurj := Spec.map_surjective (eA.inv ≫ f ≫ toSpec K V k)
  let _ : Algebra K A := hsurj.choose.hom.toAlgebra
  obtain ⟨N, hN⟩ := exists_toSchemeHom_eq (eA.inv ≫ f)
    (by rw [Category.assoc, ← hsurj.choose_spec]; rfl)
  have hNeq : N = map (Algebra.ofId K A) N₀ := (hiff A N).mp <| by
    rw [hN]; dsimp [f]; rw [← Category.assoc]
    exact (I.ker_subschemeι.ge).trans (Scheme.Hom.le_ker_comp _ _)
  rw [← Scheme.Hom.ker_comp_of_isIso eA.inv f, ← hN, hNeq, toSchemeHom_map]
  exact Scheme.Hom.le_ker_comp _ _

private lemma mtv_conclusions_of_eq_ker_toSchemeHom {d m : ℕ}
    {I : (scheme ℂ (Polynomial.degreeLT ℂ m) (m - d)).IdealSheafData}
    {N₀ : Grassmannian ℂ (ℂ ⊗[ℂ] Polynomial.degreeLT ℂ m) (m - d)} (hI : I = (toSchemeHom N₀).ker)
    (hreal : IsRealSubspace
      (N₀.toSubmodule.map (TensorProduct.lid ℂ (Polynomial.degreeLT ℂ m)).toLinearMap)) :
    Finite I.subscheme ∧ I.subscheme.IsZeroDimReduced ∧
      ∀ (p : Spec (.of ℂ) ⟶ I.subscheme),
        p ≫ I.subschemeι ≫ toSpec ℂ (Polynomial.degreeLT ℂ m) (m - d) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) →
        IsRealGrassmannianPoint d (p ≫ I.subschemeι) := by
  let σ := toSchemeHom N₀
  have hσ_sec := toSchemeHom_toSpec_eq_id N₀
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id hσ_sec
  subst hI; let e : Spec (.of ℂ) ≅ σ.ker.subscheme := asIso σ.toImage
  have : Finite (Spec (.of ℂ)) := inferInstanceAs (Finite (PrimeSpectrum ℂ))
  refine ⟨Finite.of_equiv _ e.hom.homeomorph.toEquiv,
    (Scheme.isZeroDimReduced_Spec_field ℂ).of_iso e, fun p hp ↦ ?_⟩
  have hp_sec : (p ≫ σ.ker.subschemeι) ≫ toSpec ℂ (Polynomial.degreeLT ℂ m) (m - d) =
      𝟙 (Spec (.of ℂ)) := by
    simpa [Category.assoc, show CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) from rfl]
      using hp
  rw [((σ.ker_le_ker_iff_of_comp_eq_id (p ≫ σ.ker.subschemeι) hσ_sec hp_sec).mp
    ((σ.ker.ker_subschemeι.ge).trans (Scheme.Hom.le_ker_comp p σ.ker.subschemeι))).symm]
  exact (isRealGrassmannianPoint_toSchemeHom_iff d N₀).mpr hreal

private lemma rankLocus_zero_eq_bot_of_le_span_inl {K : Type u} [Field K] {V : Type u}
    [AddCommGroup V] [Module K V] {d k : ℕ} (b : Module.Basis (Fin d ⊕ Fin k) K V)
    (A : Type u) [CommRing A] [Algebra K A]
    {F : Submodule K V} (hF : F ≤ Submodule.span K (Set.range fun r : Fin d ↦ b (Sum.inl r))) :
    (((chartBasisEquiv b A).symm 0).1).rankLocus F 0 = ⊥ := by
  rw [← le_bot_iff, rankLocus_le_iff]; intro φ v hv
  have hv0 : (1 : A) ⊗ₜ[K] v 0 ∈ ((chartBasisEquiv b A).symm 0).1.toSubmodule := by
    rw [toSubmodule_chartBasisEquiv_symm]
    refine Submodule.span_induction (fun _ ⟨r, hr⟩ ↦ hr ▸ Submodule.subset_span
      ⟨r, by simp [chartGraphVector_def]⟩) (by simp)
      (fun _ _ _ _ hu hw ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hu hw)
      (fun c _ _ hu ↦ by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul A c]; exact Submodule.smul_mem _ _ hu)
      (hF (hv 0))
  exact Ideal.mem_bot.mpr (Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by
    simp [(Submodule.Quotient.mk_eq_zero _).mpr hv0])

private lemma rankLocus_zero_eq_bot_iff_eq_zero_chart {K : Type u} [Field K] {V : Type u}
    [AddCommGroup V] [Module K V] {d k : ℕ} (b : Module.Basis (Fin d ⊕ Fin k) K V)
    (A : Type u) [CommRing A] [Algebra K A] (N : Grassmannian A (A ⊗[K] V) k) :
    (∀ i : Fin d, N.rankLocus (Submodule.span K {b (Sum.inl i)}) 0 = ⊥) ↔
      N = map (Algebra.ofId K A) ((chartBasisEquiv b K).symm 0).1 := by
  rw [show map (Algebra.ofId K A) ((chartBasisEquiv b K).symm 0).1 =
      ((chartBasisEquiv b A).symm 0).1 by rw [map_chartBasisEquiv_symm]; congr 2; ext i j; simp]
  refine ⟨fun hrank ↦ ?_, fun h i ↦ h ▸ rankLocus_zero_eq_bot_of_le_span_inl b A
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨i, rfl⟩))⟩
  have hmem_inl : ∀ i : Fin d, (1 : A) ⊗ₜ[K] b (Sum.inl i) ∈ N.toSubmodule := fun i ↦ by
    have : Module.Projective A ((A ⊗[K] V) ⧸ N.toSubmodule) := N.projective_quotient
    rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff A]
    intro φ; exact Ideal.mem_bot.mp <| by
      simpa using (rankLocus_le_iff N (Submodule.span K {b (Sum.inl i)}) 0 ⊥).mp (hrank i).le
        (fun _ ↦ φ) (fun _ ↦ b (Sum.inl i)) (fun _ ↦ Submodule.subset_span rfl)
  have hchart : N ∈ chart A (fun j ↦ (1 : A) ⊗ₜ[K] b (Sum.inr j)) := by
    rw [mem_chart_iff_sup_eq_top, eq_top_iff,
      ← (Algebra.TensorProduct.basis A b).span_eq, Submodule.span_le]
    rintro _ ⟨i | j, rfl⟩
    · exact Submodule.mem_sup_left (by simpa using hmem_inl i)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, by simp⟩)
  have hmat : chartBasisEquiv b A ⟨N, hchart⟩ = 0 := by
    ext i j; rw [chartBasisEquiv_apply]
    have hker : (1 : A) ⊗ₜ[K] b (Sum.inl i) ∈ LinearMap.ker (chartEquiv A _ ⟨N, hchart⟩).1 := by
      rw [ker_chartEquiv_apply]; exact hmem_inl i
    exact congr_fun (LinearMap.mem_ker.mp hker) j
  simpa using congrArg (fun M ↦ ((chartBasisEquiv b A).symm M).1) hmat

private lemma mtv_of_unique_global_point {d m : ℕ} (hdm : d ≤ m)
    (N₀ : Grassmannian ℂ (ℂ ⊗[ℂ] Polynomial.degreeLT ℂ m) (m - d))
    (huniq : ∀ (A : Type 0) [CommRing A] [Algebra ℂ A]
        (N : Grassmannian A (A ⊗[ℂ] Polynomial.degreeLT ℂ m) (m - d)),
      N = map (Algebra.ofId ℂ A) N₀)
    (hreal : IsRealSubspace
      (N₀.toSubmodule.map (TensorProduct.lid ℂ (Polynomial.degreeLT ℂ m)).toLinearMap))
    {ι : Type u} (a : ι → Option ℝ) (lam : ι → YoungDiagram.BoxDiagram d (m - d)) :
    let I := fun r ↦ osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal (a r)) (lam r)
    Finite (⨆ r, I r).subscheme ∧ (⨆ r, I r).subscheme.IsZeroDimReduced ∧
      ∀ (p : Spec (.of ℂ) ⟶ (⨆ r, I r).subscheme),
        p ≫ (⨆ r, I r).subschemeι ≫ toSpec ℂ (Polynomial.degreeLT ℂ m) (m - d) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) →
        IsRealGrassmannianPoint d (p ≫ (⨆ r, I r).subschemeι) := by
  let G := scheme ℂ (Polynomial.degreeLT ℂ m) (m - d)
  have hbot : (⊥ : G.IdealSheafData) = (toSchemeHom N₀).ker :=
    idealSheaf_eq_ker_toSchemeHom_of_unique_points ⊥ N₀ fun A _ _ N ↦
      ⟨fun _ ↦ huniq A N, fun _ ↦ bot_le⟩
  have ⟨hfin_top, hred_top, hreal_top⟩ := mtv_conclusions_of_eq_ker_toSchemeHom hbot hreal
  let incl : (⨆ r, osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal (a r))
      (lam r)).subscheme ⟶ (⊥ : G.IdealSheafData).subscheme :=
    Scheme.IdealSheafData.inclusion bot_le
  have : Finite (⊥ : G.IdealSheafData).subscheme := hfin_top
  refine ⟨Scheme.finite_of_isClosedImmersion incl,
    Scheme.isZeroDimReduced_of_isClosedImmersion incl hred_top, fun p hp ↦ ?_⟩
  have hcomp : p ≫ (⨆ r, osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal (a r))
      (lam r)).subschemeι = (p ≫ incl) ≫ (⊥ : G.IdealSheafData).subschemeι := by simp [incl]
  rw [hcomp]
  exact hreal_top (p ≫ incl) (by rw [← Category.assoc, ← hcomp, Category.assoc]; exact hp)

/-- **Unconditional base case (under standard Lean axioms) `d = 0`** of the Mukhin–Tarasov–Varchenko
theorem. -/
theorem mukhinTarasovVarchenko_zero_left (m : ℕ) {ι : Type u} (a : ι → Option ℝ)
    (lam : ι → YoungDiagram.BoxDiagram 0 (m - 0)) :
    let I := fun r ↦
      osculatingSchubertIdeal ℂ (Nat.zero_le m) (Option.map Complex.ofReal (a r)) (lam r)
    Finite (⨆ r, I r).subscheme ∧ (⨆ r, I r).subscheme.IsZeroDimReduced ∧
      ∀ (p : Spec (.of ℂ) ⟶ (⨆ r, I r).subscheme),
        p ≫ (⨆ r, I r).subschemeι ≫ toSpec ℂ (Polynomial.degreeLT ℂ m) (m - 0) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) →
        IsRealGrassmannianPoint 0 (p ≫ (⨆ r, I r).subschemeι) := by
  let b : Module.Basis (Fin 0 ⊕ Fin (m - 0)) ℂ (Polynomial.degreeLT ℂ m) :=
    (osculatingBasis ℂ m none).reindex (Equiv.emptySum (Fin 0) (Fin m)).symm
  let N₀ := ((chartBasisEquiv b ℂ).symm 0).1
  refine mtv_of_unique_global_point (Nat.zero_le m) N₀
    (fun A _ _ N ↦ (rankLocus_zero_eq_bot_iff_eq_zero_chart b A N).mp fun i ↦ Fin.elim0 i) ?_
    a lam
  rw [show N₀.toSubmodule = ⊥ by rw [toSubmodule_chartBasisEquiv_symm]; simp [Set.range_eq_empty],
    Submodule.map_bot]; exact isRealSubspace_bot m

/-- **Unconditional base case (under standard Lean axioms) `d = m`** of the Mukhin–Tarasov–Varchenko
theorem. -/
theorem mukhinTarasovVarchenko_self (m : ℕ) {ι : Type u} (a : ι → Option ℝ)
    (lam : ι → YoungDiagram.BoxDiagram m (m - m)) :
    let I := fun r ↦ osculatingSchubertIdeal ℂ le_rfl (Option.map Complex.ofReal (a r)) (lam r)
    Finite (⨆ r, I r).subscheme ∧ (⨆ r, I r).subscheme.IsZeroDimReduced ∧
      ∀ (p : Spec (.of ℂ) ⟶ (⨆ r, I r).subscheme),
        p ≫ (⨆ r, I r).subschemeι ≫ toSpec ℂ (Polynomial.degreeLT ℂ m) (m - m) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) →
        IsRealGrassmannianPoint m (p ≫ (⨆ r, I r).subschemeι) := by
  have hEmpty : IsEmpty (Fin (m - m)) := by rw [Nat.sub_self]; infer_instance
  let b : Module.Basis (Fin m ⊕ Fin (m - m)) ℂ (Polynomial.degreeLT ℂ m) :=
    (osculatingBasis ℂ m none).reindex (Equiv.sumEmpty (Fin m) (Fin (m - m))).symm
  let N₀ := ((chartBasisEquiv b ℂ).symm 0).1
  refine mtv_of_unique_global_point le_rfl N₀ (fun A _ _ N ↦ ?_) ?_ a lam
  · have : Module.Finite A ((A ⊗[ℂ] Polynomial.degreeLT ℂ m) ⧸ N.toSubmodule) := N.finite_quotient
    have : Module.Projective A ((A ⊗[ℂ] Polynomial.degreeLT ℂ m) ⧸ N.toSubmodule) :=
      N.projective_quotient
    have : Subsingleton ((A ⊗[ℂ] Polynomial.degreeLT ℂ m) ⧸ N.toSubmodule) :=
      Module.rankAtStalk_eq_zero_iff_subsingleton.mp
        (funext fun p ↦ by simpa using N.rankAtStalk_eq p)
    have hmem : N ∈ chart A (fun j ↦ (1 : A) ⊗ₜ[ℂ] b (Sum.inr j)) := by
      rw [mem_chart_iff_sup_eq_top, eq_top_iff]
      exact fun v _ ↦ Submodule.mem_sup_left
        ((Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0))
    rw [show map (Algebra.ofId ℂ A) N₀ = ((chartBasisEquiv b A).symm 0).1 by
      rw [map_chartBasisEquiv_symm]; congr 2; ext i j; simp]
    simpa using congrArg (fun M ↦ ((chartBasisEquiv b A).symm M).1)
      (Matrix.ext fun _ j ↦ hEmpty.elim j : chartBasisEquiv b A ⟨N, hmem⟩ = 0)
  · have htop : N₀.toSubmodule = ⊤ := by
      rw [toSubmodule_chartBasisEquiv_symm, eq_top_iff,
        ← (Algebra.TensorProduct.basis ℂ b).span_eq, Submodule.span_le]
      rintro _ ⟨i | j, rfl⟩
      · exact Submodule.subset_span ⟨i, by simp [chartGraphVector_def]⟩
      · exact hEmpty.elim j
    rw [htop, Submodule.map_top, LinearEquiv.range]; exact isRealSubspace_top m

/-- **Unconditional standard Lean axioms single-point case `s = 1`** for arbitrary `d ≤ m`. -/
theorem mukhinTarasovVarchenko_single {d m : ℕ} (hdm : d ≤ m) (a : Option ℝ)
    (lam : YoungDiagram.BoxDiagram d (m - d)) (hcard : lam.1.card = d * (m - d)) :
    let I := osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal a) lam
    Finite I.subscheme ∧ I.subscheme.IsZeroDimReduced ∧
      ∀ (p : Spec (.of ℂ) ⟶ I.subscheme),
        p ≫ I.subschemeι ≫ toSpec ℂ (Polynomial.degreeLT ℂ m) (m - d) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) →
        IsRealGrassmannianPoint d (p ≫ I.subschemeι) := by
  have hlam : lam = YoungDiagram.BoxDiagram.boxTop d (m - d) :=
    Subtype.ext (YoungDiagram.ext (Finset.eq_of_subset_of_card_le lam.le_boxTop (by simp [hcard])))
  subst hlam
  let topBox := YoungDiagram.BoxDiagram.boxTop d (m - d)
  let b₀ := osculatingBasis ℂ m (Option.map Complex.ofReal a)
  let eSum : Fin d ⊕ Fin (m - d) ≃ Fin m :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hdm)).toEquiv
  let b := b₀.reindex eSum.symm
  let N₀ := ((chartBasisEquiv b ℂ).symm 0).1
  have hIeq : osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal a) topBox =
      (toSchemeHom N₀).ker :=
    idealSheaf_eq_ker_toSchemeHom_of_unique_points _ N₀ fun A _ _ N ↦ by
      rw [osculatingSchubertIdeal_def, schemeSchubertLocus_def,
        schemeRankLocus_le_ker_toSchemeHom_iff, ← rankLocus_zero_eq_bot_iff_eq_zero_chart b A N]
      have hp : ∀ i : Fin d, (lamPivotEmb hdm topBox i : ℕ) = i.1 := fun i ↦ by
        rw [coe_lamPivotEmb_apply, YoungDiagram.BoxDiagram.rowLen_boxTop, ite_eq_left i.isLt]; omega
      refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
      · have hi := h i
        rw [show (lamPivotEmb hdm topBox i : ℕ) - i.1 = 0 by rw [hp i, Nat.sub_self]] at hi
        refine le_bot_iff.mp ((N.rankLocus_mono ?_ 0).trans hi.le)
        rw [Submodule.span_singleton_le_iff_mem, show b (Sum.inl i) =
            b₀ (lamPivotEmb hdm topBox i) by
          simpa [b] using congrArg b₀ (Fin.ext (by simp [eSum, hp i]))]
        exact Submodule.subset_span ⟨_, Fin.castSucc_lt_succ, rfl⟩
      · rw [show (lamPivotEmb hdm topBox i : ℕ) - i.1 = 0 by rw [hp i, Nat.sub_self],
          (rankLocus_zero_eq_bot_iff_eq_zero_chart b A N).mp h,
          show map (Algebra.ofId ℂ A) N₀ = ((chartBasisEquiv b A).symm 0).1 by
            rw [map_chartBasisEquiv_symm]; congr 2; ext r c; simp]
        refine rankLocus_zero_eq_bot_of_le_span_inl b A ?_
        rw [Basis.flag, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
        refine Submodule.subset_span ⟨⟨j.1, by
          have := Fin.lt_def.mp hj
          rw [Fin.val_castSucc, Fin.val_succ, hp i] at this; have := i.isLt; omega⟩, ?_⟩
        simpa [b] using congrArg b₀ (Fin.ext (by simp [eSum]))
  refine mtv_conclusions_of_eq_ker_toSchemeHom hIeq ?_
  have hsub : N₀.toSubmodule.map (TensorProduct.lid ℂ (Polynomial.degreeLT ℂ m)).toLinearMap =
      b₀.flag ⟨d, Nat.lt_succ_of_le hdm⟩ := by
    rw [toSubmodule_chartBasisEquiv_symm, Submodule.map_span, ← Set.range_comp, Basis.flag]
    congr 1; ext v
    simp only [Set.mem_range, Function.comp_apply, LinearEquiv.coe_coe, Set.mem_image,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨eSum (Sum.inl i), by simp [Fin.lt_def, eSum], by
        simpa [chartGraphVector_def, b] using hi⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨⟨j.1, Fin.lt_def.mp hj⟩, ?_⟩⟩
    rw [← h, chartGraphVector_def]
    simpa [b] using congrArg b₀ (Fin.ext (by simp [eSum]))
  rw [hsub]; exact isRealSubspace_osculatingFlag m a ⟨d, Nat.lt_succ_of_le hdm⟩

end StandardLeanAxiomsBaseCases

/-! ### 3. Unmarked Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

private lemma exists_grassmannian_of_finrank_eq {m d : ℕ} (hdm : d ≤ m)
    (x : Submodule ℂ (Polynomial.degreeLT ℂ m)) (hx : Module.finrank ℂ x = d) :
    ∃ N : Grassmannian ℂ (ℂ ⊗[ℂ] Polynomial.degreeLT ℂ m) (m - d),
      N.toSubmodule.map (TensorProduct.lid ℂ (Polynomial.degreeLT ℂ m)).toLinearMap = x := by
  let lid := TensorProduct.lid ℂ (Polynomial.degreeLT ℂ m)
  let W : Submodule ℂ (ℂ ⊗[ℂ] Polynomial.degreeLT ℂ m) := x.map lid.symm.toLinearMap
  have hW_map : W.map lid.toLinearMap = x := by
    ext v; simp only [W, Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, huv⟩ ↦ by
        rw [LinearEquiv.apply_symm_apply] at huv; exact huv ▸ hu,
      fun hv ↦ ⟨lid.symm v, ⟨v, hv, rfl⟩, by simp [lid]⟩⟩
  have : Module.Finite ℂ (ℂ ⊗[ℂ] Polynomial.degreeLT ℂ m) :=
    Module.Finite.of_basis ((osculatingBasis ℂ m none).map lid.symm)
  have hW_qdim : Module.finrank ℂ ((ℂ ⊗[ℂ] Polynomial.degreeLT ℂ m) ⧸ W) = m - d := by
    have := Submodule.finrank_quotient_add_finrank W
    have hV : Module.finrank ℂ (ℂ ⊗[ℂ] Polynomial.degreeLT ℂ m) = m := by
      rw [lid.finrank_eq, (degreeLTEquiv ℂ m).finrank_eq, Module.finrank_fin_fun]
    have hW : Module.finrank ℂ W = d := by rw [← lid.finrank_map_eq, hW_map, hx]
    omega
  exact ⟨{ toSubmodule := W
           finite_quotient := inferInstance
           projective_quotient := inferInstance
           rankAtStalk_eq := fun _ ↦ by
             rw [Module.rankAtStalk_eq_finrank_of_free, hW_qdim]; rfl }, hW_map⟩

/-- **Sharpness of the real-point hypothesis (`a_r ∈ ℝℙ¹`)**: at `d = 1, m = 2, s = 1` with the
non-real osculating point `a₀ = some Complex.I` and `λ₀ = boxTop 1 1` (`|λ₀| = 1 = 1 * (2 - 1)`),
the Schubert subscheme `V(I_{λ₀}(i))` admits a `ℂ`-point over `Spec (.of ℂ)` classifying
`span {z + i}` that is **not** a real Grassmannian point. -/
theorem exists_nonreal_point_osculatingSchubertIdeal_imag :
    let hdm : (1 : ℕ) ≤ 2 := by decide
    let lam : YoungDiagram.BoxDiagram 1 (2 - 1) := YoungDiagram.BoxDiagram.boxTop 1 1
    let I := osculatingSchubertIdeal ℂ hdm (some Complex.I) lam
    lam.1.card = 1 * (2 - 1) ∧
      ∃ p : Spec (.of ℂ) ⟶ I.subscheme,
        p ≫ I.subschemeι ≫ toSpec ℂ (Polynomial.degreeLT ℂ 2) (2 - 1) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) ∧
        ¬ IsRealGrassmannianPoint 1 (p ≫ I.subschemeι) := by
  intro hdm lam I
  let v : Polynomial.degreeLT ℂ 2 :=
    ⟨X + C Complex.I, mem_degreeLT.mpr (by rw [degree_X_add_C]; decide)⟩
  let x : Submodule ℂ (Polynomial.degreeLT ℂ 2) := Submodule.span ℂ {v}
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun p : Polynomial.degreeLT ℂ 2 ↦ p.1.coeff 1) h; simp [v] at h1
  have hx_dim : Module.finrank ℂ x = 1 := finrank_span_singleton hv_ne
  have hx_mem : x ∈ osculatingSchubertSet ℂ hdm (some Complex.I) lam := by
    rw [mem_osculatingSchubertSet_iff]
    refine ⟨hx_dim, fun i ↦ ?_⟩
    fin_cases i
    have hv_flag : v ∈ (osculatingBasis ℂ 2 (some Complex.I)).flag
        (lamPivotEmb hdm lam 0).succ := by
      have hpiv : (lamPivotEmb hdm lam 0).succ = 1 :=
        Fin.ext (by simp [coe_lamPivotEmb_apply, lam])
      rw [hpiv, mem_osculatingFlag_some_iff]
      exact ⟨1, by simp [v]⟩
    have hle : x ≤ x ⊓ (osculatingBasis ℂ 2 (some Complex.I)).flag (lamPivotEmb hdm lam 0).succ :=
      le_inf le_rfl ((Submodule.span_singleton_le_iff_mem v _).mpr hv_flag)
    have : FiniteDimensional ℂ (Polynomial.degreeLT ℂ 2) :=
      Module.Finite.of_basis (osculatingBasis ℂ 2 none)
    simpa [hx_dim] using Submodule.finrank_mono hle
  obtain ⟨N, hN_map⟩ := exists_grassmannian_of_finrank_eq hdm x hx_dim
  have hker : I ≤ (toSchemeHom N).ker :=
    (osculatingSchubertIdeal_le_ker_toSchemeHom_iff hdm (some Complex.I) lam N).mpr
      (hN_map.symm ▸ hx_mem)
  let p : Spec (.of ℂ) ⟶ I.subscheme :=
    IsClosedImmersion.lift I.subschemeι (toSchemeHom N) (by rwa [I.ker_subschemeι])
  have hp_fac : p ≫ I.subschemeι = toSchemeHom N := IsClosedImmersion.lift_fac _ _ _
  refine ⟨by simp [lam], p, by rw [← Category.assoc, hp_fac]; exact toSchemeHom_toSpec N, ?_⟩
  rw [hp_fac, isRealGrassmannianPoint_toSchemeHom_iff, hN_map]
  exact not_isRealSubspace_span_X_add_I

private def oneBoxOneTwo : YoungDiagram.BoxDiagram 1 (3 - 1) :=
  (YoungDiagram.BoxDiagram.orderIsoAntitoneFun 1 (3 - 1)).symm
    ⟨![1], fun i j _ ↦ by rw [Subsingleton.elim i j], fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      decide⟩

private lemma rowLen_zero_oneBoxOneTwo : oneBoxOneTwo.1.rowLen 0 = 1 := by
  have h : ((YoungDiagram.BoxDiagram.orderIsoAntitoneFun 1 (3 - 1)) oneBoxOneTwo).1 0 = 1 := by
    rw [oneBoxOneTwo, OrderIso.apply_symm_apply]; rfl
  simpa using h

private lemma card_oneBoxOneTwo : oneBoxOneTwo.1.card = 1 := by
  rw [YoungDiagram.card_eq_sum_range_rowLen oneBoxOneTwo.1 oneBoxOneTwo.colLen_zero_le,
    Finset.sum_range_one, rowLen_zero_oneBoxOneTwo]

/-- **Sharpness of distinctness (`Function.Injective a`)**: at `d = 1, m = 3, s = 2` with the
repeated real point `a = ![none, none]` (`¬ Function.Injective a`) and `λ = ![ (1), (1) ]`
satisfying `∑ r, (λ r).1.card = 2 = 1 * (3 - 1)`, the intersection subscheme `(⨆ r, I r).subscheme`
is **neither** finite **nor** real (it contains infinitely many points `span {1 + c z}` for `c : ℂ`,
including the non-real point `span {1 + i z}`). -/
theorem not_finite_and_exists_nonreal_of_not_injective :
    let hdm : (1 : ℕ) ≤ 3 := by decide
    let a : Fin 2 → Option ℝ := ![none, none]
    let lam : Fin 2 → YoungDiagram.BoxDiagram 1 (3 - 1) := fun _ ↦
      (YoungDiagram.BoxDiagram.orderIsoAntitoneFun 1 (3 - 1)).symm
        ⟨![1], fun i j _ ↦ by rw [Subsingleton.elim i j], fun i ↦ by
          obtain rfl : i = 0 := Subsingleton.elim i 0
          decide⟩
    let I := fun r ↦ osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal (a r)) (lam r)
    ¬ Function.Injective a ∧
      (∑ r : Fin 2, (lam r).1.card = 1 * (3 - 1)) ∧
      ¬ Finite (⨆ r, I r).subscheme ∧
      ∃ p : Spec (.of ℂ) ⟶ (⨆ r, I r).subscheme,
        p ≫ (⨆ r, I r).subschemeι ≫ toSpec ℂ (Polynomial.degreeLT ℂ 3) (3 - 1) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) ∧
        ¬ IsRealGrassmannianPoint 1 (p ≫ (⨆ r, I r).subschemeι) := by
  intro hdm a lam I
  have hnot_inj : ¬ Function.Injective a := fun hinj ↦
    absurd (hinj (by simp [a] : a 0 = a 1)) (by decide)
  have hcard : ∑ r : Fin 2, (lam r).1.card = 1 * (3 - 1) := by
    have hlam : ∀ r : Fin 2, lam r = oneBoxOneTwo := fun _ ↦ rfl
    simp_rw [hlam, card_oneBoxOneTwo]; decide
  have hI_const : ∀ r : Fin 2, I r = osculatingSchubertIdeal ℂ hdm none oneBoxOneTwo := fun r ↦ by
    fin_cases r <;> rfl
  have hiSup : (⨆ r, I r) = osculatingSchubertIdeal ℂ hdm none oneBoxOneTwo :=
    le_antisymm (iSup_le fun r ↦ (hI_const r).le) (hI_const 0 ▸ le_iSup I 0)
  have hdeg_lin : ∀ c : ℂ, (1 + C c * X).degree < ((2 : ℕ) : WithBot ℕ) := fun c ↦
    ((degree_add_le _ _).trans (max_le (by rw [degree_one]; decide)
      (degree_C_mul_X_le c))).trans_lt (by decide)
  let vc : ℂ → Polynomial.degreeLT ℂ 3 := fun c ↦
    ⟨1 + C c * X, mem_degreeLT.mpr <| (hdeg_lin c).trans (by decide)⟩
  let xc : ℂ → Submodule ℂ (Polynomial.degreeLT ℂ 3) := fun c ↦ Submodule.span ℂ {vc c}
  have hvc_ne : ∀ c : ℂ, vc c ≠ 0 := fun c h ↦ by
    have h0 := congrArg (fun p : Polynomial.degreeLT ℂ 3 ↦ p.1.coeff 0) h; simp [vc] at h0
  have hxc_dim : ∀ c : ℂ, Module.finrank ℂ (xc c) = 1 := fun c ↦ finrank_span_singleton (hvc_ne c)
  have hxc_mem : ∀ c : ℂ, xc c ∈ osculatingSchubertSet ℂ hdm none oneBoxOneTwo := fun c ↦ by
    rw [mem_osculatingSchubertSet_iff]
    refine ⟨hxc_dim c, fun i ↦ ?_⟩
    fin_cases i
    have hpiv : (lamPivotEmb hdm oneBoxOneTwo 0).succ = 2 :=
      Fin.ext (by simp [coe_lamPivotEmb_apply, rowLen_zero_oneBoxOneTwo])
    have hv_flag : vc c ∈ (osculatingBasis ℂ 3 none).flag
        (lamPivotEmb hdm oneBoxOneTwo 0).succ := by
      rw [hpiv, mem_osculatingFlag_none_iff]
      exact hdeg_lin c
    have hle : xc c ≤ xc c ⊓ (osculatingBasis ℂ 3 none).flag
        (lamPivotEmb hdm oneBoxOneTwo 0).succ :=
      le_inf le_rfl ((Submodule.span_singleton_le_iff_mem (vc c) _).mpr hv_flag)
    have : FiniteDimensional ℂ (Polynomial.degreeLT ℂ 3) :=
      Module.Finite.of_basis (osculatingBasis ℂ 3 none)
    simpa [hxc_dim c] using Submodule.finrank_mono hle
  have hxc_inj : Function.Injective xc := fun c₁ c₂ heq ↦ by
    have hmem : vc c₁ ∈ xc c₂ := heq ▸ Submodule.subset_span rfl
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hmem
    have hu1 : u = 1 := by
      simpa [vc] using congrArg (fun p : Polynomial.degreeLT ℂ 3 ↦ p.1.coeff 0) hu
    simpa [vc, hu1] using congrArg (fun p : Polynomial.degreeLT ℂ 3 ↦ p.1.coeff 1) hu.symm
  have hchoose : ∀ c : ℂ, ∃ p : Spec (.of ℂ) ⟶ (⨆ r, I r).subscheme,
      ∃ N : Grassmannian ℂ (ℂ ⊗[ℂ] Polynomial.degreeLT ℂ 3) (3 - 1),
        N.toSubmodule.map (TensorProduct.lid ℂ (Polynomial.degreeLT ℂ 3)).toLinearMap = xc c ∧
        p ≫ (⨆ r, I r).subschemeι = toSchemeHom N := fun c ↦ by
    obtain ⟨N, hN⟩ := exists_grassmannian_of_finrank_eq hdm (xc c) (hxc_dim c)
    have hker : (⨆ r, I r) ≤ (toSchemeHom N).ker := by
      rw [hiSup, osculatingSchubertIdeal_le_ker_toSchemeHom_iff]
      exact hN.symm ▸ hxc_mem c
    exact ⟨IsClosedImmersion.lift (⨆ r, I r).subschemeι (toSchemeHom N)
      (by rwa [(⨆ r, I r).ker_subschemeι]), N, hN, IsClosedImmersion.lift_fac _ _ _⟩
  refine ⟨hnot_inj, hcard, ?_, ?_⟩
  · intro hfin
    let pt : ℂ → (⨆ r, I r).subscheme := fun c ↦ (hchoose c).choose ⟨⊥, Ideal.isPrime_bot⟩
    have hpt_inj : Function.Injective pt := fun c₁ c₂ hpt ↦ by
      obtain ⟨N₁, hN₁, hfac₁⟩ := (hchoose c₁).choose_spec
      obtain ⟨N₂, hN₂, hfac₂⟩ := (hchoose c₂).choose_spec
      have hsec₁ := toSchemeHom_toSpec_eq_id N₁
      have hsec₂ := toSchemeHom_toSpec_eq_id N₂
      have : IsClosedImmersion (toSchemeHom N₁) :=
        (toSchemeHom N₁).isClosedImmersion_of_comp_eq_id hsec₁
      have : IsClosedImmersion (toSchemeHom N₂) :=
        (toSchemeHom N₂).isClosedImmersion_of_comp_eq_id hsec₂
      have hbase : (toSchemeHom N₁) ⟨⊥, Ideal.isPrime_bot⟩ =
          (toSchemeHom N₂) ⟨⊥, Ideal.isPrime_bot⟩ :=
        (congrArg (fun f : Spec (.of ℂ) ⟶ _ ↦ f ⟨⊥, Ideal.isPrime_bot⟩) hfac₁).symm.trans <|
          (Scheme.Hom.comp_apply ((hchoose c₁).choose) (⨆ r, I r).subschemeι _).trans <|
          (congrArg (⨆ r, I r).subschemeι hpt).trans <|
          (Scheme.Hom.comp_apply ((hchoose c₂).choose) (⨆ r, I r).subschemeι _).symm.trans <|
          congrArg (fun f : Spec (.of ℂ) ⟶ _ ↦ f ⟨⊥, Ideal.isPrime_bot⟩) hfac₂
      have hrange : Set.range (toSchemeHom N₁) = Set.range (toSchemeHom N₂) := by
        have hsub : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
        ext z; simp only [Set.mem_range]
        exact ⟨fun ⟨u, hu⟩ ↦ ⟨⟨⊥, Ideal.isPrime_bot⟩,
            by rw [← hbase, ← hu, hsub.elim u ⟨⊥, Ideal.isPrime_bot⟩]⟩,
          fun ⟨u, hu⟩ ↦ ⟨⟨⊥, Ideal.isPrime_bot⟩,
            by rw [hbase, ← hu, hsub.elim u ⟨⊥, Ideal.isPrime_bot⟩]⟩⟩
      have hsupp : (toSchemeHom N₁).ker.support = (toSchemeHom N₂).ker.support :=
        SetLike.coe_injective <| by
          rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,
            (toSchemeHom N₁).isClosedEmbedding.isClosed_range.closure_eq,
            (toSchemeHom N₂).isClosedEmbedding.isClosed_range.closure_eq, hrange]
      have hrad : (toSchemeHom N₁).ker.radical = (toSchemeHom N₂).ker.radical := by
        rw [← Scheme.IdealSheafData.vanishingIdeal_support,
          ← Scheme.IdealSheafData.vanishingIdeal_support, hsupp]
      have hker_eq : (toSchemeHom N₁).ker = (toSchemeHom N₂).ker := by
        have hred₁ : IsReduced (toSchemeHom N₁).ker.subscheme :=
          (Scheme.isZeroDimReduced_iff.mp
            ((Scheme.isZeroDimReduced_Spec_field ℂ).of_iso (asIso (toSchemeHom N₁).toImage))).1
        have hred₂ : IsReduced (toSchemeHom N₂).ker.subscheme :=
          (Scheme.isZeroDimReduced_iff.mp
            ((Scheme.isZeroDimReduced_Spec_field ℂ).of_iso (asIso (toSchemeHom N₂).toImage))).1
        rwa [(Scheme.IdealSheafData.isReduced_subscheme_iff_radical_eq _).mp hred₁,
          (Scheme.IdealSheafData.isReduced_subscheme_iff_radical_eq _).mp hred₂] at hrad
      have hhom_eq : toSchemeHom N₁ = toSchemeHom N₂ :=
        ((toSchemeHom N₁).ker_le_ker_iff_of_comp_eq_id (toSchemeHom N₂) hsec₁ hsec₂).mp hker_eq.le
      have hN_eq : N₁ = N₂ := toSchemeHom_injective hhom_eq
      exact hxc_inj (hN₁.symm.trans (congrArg (fun N : Grassmannian ℂ _ _ ↦
        N.toSubmodule.map (TensorProduct.lid ℂ (Polynomial.degreeLT ℂ 3)).toLinearMap) hN_eq
        |>.trans hN₂))
    exact (Infinite.of_injective pt hpt_inj).not_finite hfin
  · obtain ⟨N, hN, hfac⟩ := (hchoose Complex.I).choose_spec
    refine ⟨(hchoose Complex.I).choose,
      by rw [← Category.assoc, hfac]; exact toSchemeHom_toSpec N, ?_⟩
    rw [hfac, isRealGrassmannianPoint_toSchemeHom_iff, hN, isRealSubspace_iff_conj_invariant]
    intro hconj
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (hconj (vc Complex.I)
      (Submodule.subset_span rfl))
    have hu1 : u = 1 := by
      simpa [vc, coe_conjDegreeLT] using
        congrArg (fun p : Polynomial.degreeLT ℂ 3 ↦ p.1.coeff 0) hu
    have huI : u * Complex.I = -Complex.I := by
      simpa [vc, coe_conjDegreeLT, coeff_one] using
        congrArg (fun p : Polynomial.degreeLT ℂ 3 ↦ p.1.coeff 1) hu
    rw [hu1, one_mul] at huI
    have him := congrArg Complex.im huI; norm_num at him

end SharpnessCounterexamples

/-! ### 4. Non-Degenerate Multi-Point Joint-Hypothesis Witness (under standard Lean axioms) -/

section NonDegenerateWitness

example :
    let hdm : (1 : ℕ) ≤ 3 := by decide
    let a : Fin 2 → Option ℝ := ![none, some 0]
    let lam : Fin 2 → YoungDiagram.BoxDiagram 1 (3 - 1) := fun _ ↦ oneBoxOneTwo
    let I := fun r ↦ osculatingSchubertIdeal ℂ hdm (Option.map Complex.ofReal (a r)) (lam r)
    Function.Injective a ∧
      (∑ r : Fin 2, (lam r).1.card = 1 * (3 - 1)) ∧
      ∃ p : Spec (.of ℂ) ⟶ (⨆ r, I r).subscheme,
        p ≫ (⨆ r, I r).subschemeι ≫ toSpec ℂ (Polynomial.degreeLT ℂ 3) (3 - 1) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) ∧
        IsRealGrassmannianPoint 1 (p ≫ (⨆ r, I r).subschemeι) := by
  intro hdm a lam I
  have ha : Function.Injective a := by
    intro r₁ r₂ h
    fin_cases r₁ <;> fin_cases r₂ <;> simp_all [a]
  have hcard : ∑ r : Fin 2, (lam r).1.card = 1 * (3 - 1) := by
    simp_rw [show ∀ r : Fin 2, lam r = oneBoxOneTwo from fun _ ↦ rfl, card_oneBoxOneTwo]
    decide
  let v : Polynomial.degreeLT ℂ 3 :=
    ⟨X, mem_degreeLT.mpr (by rw [degree_X]; decide)⟩
  let x : Submodule ℂ (Polynomial.degreeLT ℂ 3) := Submodule.span ℂ {v}
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun p : Polynomial.degreeLT ℂ 3 ↦ p.1.coeff 1) h
    simp [v] at h1
  have hx_dim : Module.finrank ℂ x = 1 := finrank_span_singleton hv_ne
  have hpiv : (lamPivotEmb hdm oneBoxOneTwo 0).succ = 2 :=
    Fin.ext (by simp [coe_lamPivotEmb_apply, rowLen_zero_oneBoxOneTwo])
  have hx_mem : ∀ r : Fin 2,
      x ∈ osculatingSchubertSet ℂ hdm (Option.map Complex.ofReal (a r)) (lam r) := by
    intro r
    rw [mem_osculatingSchubertSet_iff]
    refine ⟨hx_dim, fun i ↦ ?_⟩
    fin_cases i
    have hv_flag : v ∈ (osculatingBasis ℂ 3 (Option.map Complex.ofReal (a r))).flag
        (lamPivotEmb hdm (lam r) 0).succ := by
      have hlam : lam r = oneBoxOneTwo := rfl
      rw [hlam, hpiv]
      fin_cases r
      · change v ∈ (osculatingBasis ℂ 3 none).flag 2
        rw [mem_osculatingFlag_none_iff]
        rw [degree_X]; decide
      · change v ∈ (osculatingBasis ℂ 3 (some 0)).flag 2
        rw [mem_osculatingFlag_some_iff]
        simp [v]
    have hle : x ≤ x ⊓ (osculatingBasis ℂ 3 (Option.map Complex.ofReal (a r))).flag
        (lamPivotEmb hdm (lam r) 0).succ :=
      le_inf le_rfl ((Submodule.span_singleton_le_iff_mem v _).mpr hv_flag)
    have : FiniteDimensional ℂ (Polynomial.degreeLT ℂ 3) :=
      Module.Finite.of_basis (osculatingBasis ℂ 3 none)
    simpa [hx_dim] using Submodule.finrank_mono hle
  obtain ⟨N, hN_map⟩ := exists_grassmannian_of_finrank_eq hdm x hx_dim
  have hker : (⨆ r, I r) ≤ (toSchemeHom N).ker :=
    iSup_le fun r ↦
      (osculatingSchubertIdeal_le_ker_toSchemeHom_iff hdm _ (lam r) N).mpr
        (hN_map.symm ▸ hx_mem r)
  let p : Spec (.of ℂ) ⟶ (⨆ r, I r).subscheme :=
    IsClosedImmersion.lift (⨆ r, I r).subschemeι (toSchemeHom N)
      (by rwa [(⨆ r, I r).ker_subschemeι])
  have hp_fac : p ≫ (⨆ r, I r).subschemeι = toSchemeHom N :=
    IsClosedImmersion.lift_fac _ _ _
  refine ⟨ha, hcard, p, by rw [← Category.assoc, hp_fac]; exact toSchemeHom_toSpec N, ?_⟩
  rw [hp_fac, isRealGrassmannianPoint_toSchemeHom_iff, hN_map, isRealSubspace_iff_conj_invariant]
  intro f hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
  have hcv : conjDegreeLT 3 v = v := by
    apply Subtype.ext
    simp [coe_conjDegreeLT, v]
  rw [map_smulₛₗ, hcv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end NonDegenerateWitness

end PaperLib.AlgebraicGeometry.FlagVariety
