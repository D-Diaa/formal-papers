/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.ApproximationSharpness

/-!
# Conditional Retract Rationality, Relative Regular Approximation, and Curve Approximation

This module states, under standard Lean axioms, three open or conditional regularity and
approximation properties for real affine varieties in universe-polymorphic form (over arbitrary
finite index types `σ`, `τ : Type u`, plus `Fin n` and `ULift` characterizations):

1. **Uniform retract rationality property**
   (`PaperLib.Geometry.RetractRational.UniformRetractRationalProperty`; unrefereed preprint:
   Banecki (2024), `arXiv:2411.17892`; cf. Kucharz 2022, Mangolte 2020): every nonsingular retract
   rational real affine variety `Y ⊆ σ → ℝ` is uniformly retract rational, yielding local ambient
   Zariski-open regular retractions around every point
   (`PaperLib.Geometry.RetractRational.exists_ambient_zariskiOpen_retraction_of_property`).
2. **Relative compact-open regular approximation property**
   (`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`; unrefereed preprint:
   Banecki (2024), `arXiv:2408.09233`; cf. Bochnak–Kucharz 1999, Kucharz 2022): on a real affine
   variety `X ⊆ σ → ℝ` relative to a compact Zariski-closed subset `Z ⊆ X` into a nonsingular
   uniformly retract rational target `Y ⊆ τ → ℝ`, every continuous map homotopic to a regular map
   and regular on `Z` lies in the compact-open closure of regular maps extending its restriction
   to `Z`, with derived `ε`-uniform bounds on compact subsets and on compact `X`
   (`PaperLib.Geometry.RetractRational.relativeRegularApprox_of_property`,
   `PaperLib.Geometry.RetractRational.relativeRegularApprox_retractRational_of_properties`,
   `PaperLib.Geometry.RetractRational.exists_isRegularMap_eqOn_dist_lt_of_property`,
   `PaperLib.Geometry.RetractRational.exists_isRegularMap_eqOn_dist_lt_of_properties`, and
   `PaperLib.Geometry.RetractRational.exists_isRegularMap_eqOn_dist_lt_of_isCompact_of_properties`).
3. **Kucharz's curve approximation conjecture**
   (`PaperLib.Geometry.RetractRational.KucharzCurveApproximationConjecture`; Kucharz 2022,
   *Proyecciones* 41(2), 437–448, Question 4): uniform regular approximation and compact-open
   density for continuous maps from compact nonsingular real affine curves (`localKrullDim ≤ 1`)
   into nonsingular Zariski-irreducible rationally connected real affine varieties
   (`PaperLib.Geometry.RetractRational.kucharz_curveApprox_of_conjecture`,
   `PaperLib.Geometry.RetractRational.kucharz_mem_closure_regularMap_of_conjecture`).

## Main declarations

- `PaperLib.Geometry.RetractRational.UniformRetractRationalProperty`,
  `PaperLib.Geometry.RetractRational.uniformRetractRationalProperty_iff`,
  `PaperLib.Geometry.RetractRational.uniformRetractRationalProperty_iff_fin`,
  `PaperLib.Geometry.RetractRational.isUniformlyRetractRational_of_property`,
  `PaperLib.Geometry.RetractRational.exists_ambient_zariskiOpen_retraction_of_property`
- `PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`,
  `PaperLib.Geometry.RetractRational.relativeRegularApproxProperty_iff`,
  `PaperLib.Geometry.RetractRational.relativeRegularApproxProperty_iff_fin`,
  `PaperLib.Geometry.RetractRational.relativeRegularApprox_of_property`,
  `PaperLib.Geometry.RetractRational.relativeRegularApprox_retractRational_of_properties`,
  `PaperLib.Geometry.RetractRational.exists_isRegularMap_eqOn_dist_lt_of_property`,
  `PaperLib.Geometry.RetractRational.exists_isRegularMap_eqOn_dist_lt_of_properties`,
  `PaperLib.Geometry.RetractRational.exists_isRegularMap_eqOn_dist_lt_of_isCompact_of_properties`
- `PaperLib.Geometry.RetractRational.KucharzCurveApproximationConjecture`,
  `PaperLib.Geometry.RetractRational.kucharzCurveApproximationConjecture_iff`,
  `PaperLib.Geometry.RetractRational.kucharzCurveApproximationConjecture_iff_fin`,
  `PaperLib.Geometry.RetractRational.kucharz_curveApprox_of_conjecture`,
  `PaperLib.Geometry.RetractRational.kucharz_mem_closure_regularMap_of_conjecture`

## References

- Wojciech Kucharz, *Some open questions in real algebraic geometry*, Proyecciones 41 (2022), no. 2,
  437–448, Question 4. DOI: `10.22199/issn.0717-6279-5278`.
- Jacek Bochnak and Wojciech Kucharz, *The Weierstrass approximation theorem for maps between real
  algebraic varieties*, Math. Ann. 314 (1999), no. 4, 601–612. DOI: `10.1007/s002080050309`.
- Jacek Bochnak, Michel Coste, and Marie-Françoise Roy, *Real Algebraic Geometry*, Springer, 1998.
  DOI: `10.1007/978-3-662-03718-8`.
- Frédéric Mangolte, *Real Algebraic Varieties*, Springer, 2020.
  DOI: `10.1007/978-3-030-43104-4`.
- Juliusz Banecki, *Retract rational varieties are uniformly retract rational*, unrefereed preprint
  (2024), `arXiv:2411.17892`.
- Juliusz Banecki, *Relative Stone-Weierstrass theorem for mappings between varieties*, unrefereed
  preprint (2024), `arXiv:2408.09233`.
-/

open MvPolynomial Set Topology

namespace PaperLib.Geometry.RetractRational

/-! ### Internal coordinate-reindexing helpers -/

private def reindexToPreimage {K σ τ : Type*} (e : σ ≃ τ) (S : Set (σ → K))
    (x : S) : ↥((· ∘ e) ⁻¹' S) :=
  ⟨x.1 ∘ e.symm, by
    change (x.1 ∘ e.symm) ∘ e ∈ S
    rw [show (x.1 ∘ e.symm) ∘ e = x.1 from funext fun i ↦ by simp]; exact x.2⟩

private def reindexFromPreimage {K σ τ : Type*} (e : σ ≃ τ) (S : Set (σ → K))
    (y : ↥((· ∘ e) ⁻¹' S)) : S := ⟨y.1 ∘ e, y.2⟩

private lemma isRegularMap_reindexToPreimage {K σ τ : Type*} [Field K] (e : σ ≃ τ)
    (S : Set (σ → K)) : IsRegularMap (reindexToPreimage e S) :=
  fun j ↦ IsRegularFunction.coord (e.symm j)

private lemma isRegularMap_reindexFromPreimage {K σ τ : Type*} [Field K] (e : σ ≃ τ)
    (S : Set (σ → K)) : IsRegularMap (reindexFromPreimage e S) :=
  fun i ↦ IsRegularFunction.coord (e i)

private lemma reindexFromPreimage_toPreimage {K σ τ : Type*} (e : σ ≃ τ) (S : Set (σ → K))
    (x : S) : reindexFromPreimage e S (reindexToPreimage e S x) = x :=
  Subtype.ext (funext fun i ↦ by simp [reindexFromPreimage, reindexToPreimage])

private lemma areBiregularlyIsomorphic_preimage_comp_equiv {K σ τ : Type*} [Field K]
    (e : σ ≃ τ) (S : Set (σ → K)) : AreBiregularlyIsomorphic S ((· ∘ e) ⁻¹' S) :=
  ⟨reindexToPreimage e S, reindexFromPreimage e S, isRegularMap_reindexToPreimage e S,
    isRegularMap_reindexFromPreimage e S, funext (reindexFromPreimage_toPreimage e S),
    funext fun y ↦ Subtype.ext (funext fun j ↦ by simp [reindexFromPreimage, reindexToPreimage])⟩

private lemma isCompact_preimage_comp_equiv {σ τ : Type*} (e : σ ≃ τ) {S : Set (σ → ℝ)}
    (hS : IsCompact S) : IsCompact ((· ∘ e) ⁻¹' S) := by
  have heq : (· ∘ e) ⁻¹' S = (fun x : σ → ℝ ↦ x ∘ e.symm) '' S := by
    ext z
    refine ⟨fun hz ↦ ⟨z ∘ e, hz, funext fun j ↦ by simp⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    change (x ∘ e.symm) ∘ e ∈ S
    rwa [show (x ∘ e.symm) ∘ e = x from funext fun i ↦ by simp]
  rw [heq]
  exact hS.image (continuous_pi fun j ↦ continuous_apply (e.symm j))

private lemma transport_relativeRegularApprox_equiv
    {σ σ' τ τ' : Type*} [Finite τ] [Finite τ']
    (eσ : σ ≃ σ') (eτ : τ ≃ τ')
    {X Z : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hZ : IsZariskiClosedIn Z X) (hZcomp : IsCompact Z)
    (hY : IsUniformlyRetractRational Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y))
    (hhom : ∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩)
    (hfZ : IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z)))
    (hTarget : IsAlgebraicSet ℝ ((· ∘ eσ) ⁻¹' X) →
      ∀ (hZ' : IsZariskiClosedIn ((· ∘ eσ) ⁻¹' Z) ((· ∘ eσ) ⁻¹' X)),
      IsCompact ((· ∘ eσ) ⁻¹' Z) →
      IsUniformlyRetractRational ((· ∘ eτ) ⁻¹' Y) →
      IsNonsingular ℝ ((· ∘ eτ) ⁻¹' Y) →
      ∀ (f' : C(↥((· ∘ eσ) ⁻¹' X), ↥((· ∘ eτ) ⁻¹' Y))),
        (∃ (g' : ↥((· ∘ eσ) ⁻¹' X) → ↥((· ∘ eτ) ⁻¹' Y)) (hg' : IsRegularMap g'),
          f'.Homotopic ⟨g', hg'.continuous⟩) →
        IsRegularMap (fun z' : ↥((· ∘ eσ) ⁻¹' Z) ↦ f' (Set.inclusion hZ'.subset z')) →
        f' ∈ closure {f'' : C(↥((· ∘ eσ) ⁻¹' X), ↥((· ∘ eτ) ⁻¹' Y)) |
          IsRegularMap f'' ∧
            ∀ z' : ↥((· ∘ eσ) ⁻¹' Z),
              f'' (Set.inclusion hZ'.subset z') = f' (Set.inclusion hZ'.subset z')}) :
    f ∈ closure {f' : C(X, Y) |
      IsRegularMap f' ∧
        ∀ z : Z, f' (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)} := by
  cases nonempty_fintype τ
  cases nonempty_fintype τ'
  let X' : Set (σ' → ℝ) := (· ∘ eσ) ⁻¹' X
  let Z' : Set (σ' → ℝ) := (· ∘ eσ) ⁻¹' Z
  let Y' : Set (τ' → ℝ) := (· ∘ eτ) ⁻¹' Y
  have hX' : IsAlgebraicSet ℝ X' := hX.preimage_comp eσ
  have hZalg : IsAlgebraicSet ℝ Z := (hX.isZariskiClosedIn_iff.mp hZ).2
  have hZ' : IsZariskiClosedIn Z' X' :=
    hX'.isZariskiClosedIn_iff.mpr ⟨fun _ hz ↦ hZ.subset hz, hZalg.preimage_comp eσ⟩
  have hY'alg : IsAlgebraicSet ℝ Y' := hY.isAlgebraicSet.preimage_comp eτ
  have hisoY : AreBiregularlyIsomorphic Y Y' := areBiregularlyIsomorphic_preimage_comp_equiv eτ Y
  have hY' : IsUniformlyRetractRational Y' := hY.of_areBiregularlyIsomorphic hY'alg hisoY
  have hY'ns : IsNonsingular ℝ Y' := (isNonsingular_preimage_comp_equiv_iff eτ Y).mpr hYns
  let iX := reindexToPreimage eσ X; let rX := reindexFromPreimage eσ X
  have hiX := isRegularMap_reindexToPreimage eσ X; have hrX := isRegularMap_reindexFromPreimage eσ X
  let iY := reindexToPreimage eτ Y; let rY := reindexFromPreimage eτ Y
  have hiY := isRegularMap_reindexToPreimage eτ Y; have hrY := isRegularMap_reindexFromPreimage eτ Y
  let f' : C(X', Y') :=
    ⟨fun x' ↦ iY (f (rX x')), hiY.continuous.comp (f.continuous.comp hrX.continuous)⟩
  have hhom' : ∃ (g' : X' → Y') (hg' : IsRegularMap g'), f'.Homotopic ⟨g', hg'.continuous⟩ := by
    obtain ⟨g, hg, ⟨H⟩⟩ := hhom
    refine ⟨iY ∘ g ∘ rX, hiY.comp (hg.comp hrX), ⟨{
      toContinuousMap := ⟨fun p : unitInterval × X' ↦ iY (H (p.1, rX p.2)),
        hiY.continuous.comp (H.continuous.comp
          (continuous_fst.prodMk (hrX.continuous.comp continuous_snd)))⟩
      map_zero_left := fun x' ↦ by simp [f']
      map_one_left := fun x' ↦ by simp }⟩⟩
  have hf'Z : IsRegularMap (fun z' : Z' ↦ f' (Set.inclusion hZ'.subset z')) :=
    (hiY.comp (hfZ.comp (isRegularMap_reindexFromPreimage eσ Z))).congr fun _ ↦ rfl
  have hcl' := hTarget hX' hZ' (isCompact_preimage_comp_equiv eσ hZcomp) hY' hY'ns f' hhom' hf'Z
  rw [mem_closure_regularMap_eqOn_iff hZ.subset]
  intro K hK ε hε
  obtain ⟨g', hg', hgeq', hdist'⟩ :=
    (mem_closure_regularMap_eqOn_iff hZ'.subset).mp hcl' (iX '' K) (hK.image hiX.continuous) ε hε
  refine ⟨rY ∘ g' ∘ iX, hrY.comp (hg'.comp hiX), fun z ↦ ?_, fun x hxK ↦ ?_⟩
  · let z' : Z' := reindexToPreimage eσ Z z
    have hinc : iX (Set.inclusion hZ.subset z) = Set.inclusion hZ'.subset z' := Subtype.ext rfl
    have hrXinc : rX (Set.inclusion hZ'.subset z') = Set.inclusion hZ.subset z :=
      Subtype.ext (funext fun i ↦ by simp [rX, z', reindexFromPreimage, reindexToPreimage])
    change rY (g' (iX (Set.inclusion hZ.subset z))) = f (Set.inclusion hZ.subset z)
    rw [hinc, hgeq' z']
    change rY (iY (f (rX (Set.inclusion hZ'.subset z')))) = f (Set.inclusion hZ.subset z)
    rw [hrXinc]
    exact reindexFromPreimage_toPreimage eτ Y _
  · have hd := hdist' (iX x) ⟨x, hxK, rfl⟩
    change dist ((rY (g' (iX x))).1) (f x).1 < ε
    rw [dist_pi_lt_iff hε]
    intro j
    have hdj := (dist_pi_lt_iff hε).mp hd (eτ j)
    have hrxi : rX (iX x) = x := reindexFromPreimage_toPreimage eσ X x
    simpa [rY, f', iY, reindexFromPreimage, reindexToPreimage, hrxi] using hdj

private lemma transport_curveApprox_equiv
    {σ σ' τ τ' : Type*} [Fintype τ] [Fintype τ']
    (eσ : σ ≃ σ') (eτ : τ ≃ τ')
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hYrc : IsRationallyConnected Y) (hYirr : IsZariskiIrreducible Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) {ε : ℝ} (hε : 0 < ε)
    (hTarget : IsAlgebraicSet ℝ ((· ∘ eσ) ⁻¹' X) → IsCompact ((· ∘ eσ) ⁻¹' X) →
      IsNonsingular ℝ ((· ∘ eσ) ⁻¹' X) →
      (∀ x' : ↥((· ∘ eσ) ⁻¹' X), localKrullDim ℝ ((· ∘ eσ) ⁻¹' X) x' ≤ 1) →
      IsRationallyConnected ((· ∘ eτ) ⁻¹' Y) →
      IsZariskiIrreducible ((· ∘ eτ) ⁻¹' Y) →
      IsNonsingular ℝ ((· ∘ eτ) ⁻¹' Y) →
      ∀ (f' : C(↥((· ∘ eσ) ⁻¹' X), ↥((· ∘ eτ) ⁻¹' Y))),
        ∃ g' : ↥((· ∘ eσ) ⁻¹' X) → ↥((· ∘ eτ) ⁻¹' Y),
          IsRegularMap g' ∧ ∀ x' : ↥((· ∘ eσ) ⁻¹' X), dist (g' x') (f' x') < ε) :
    ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε := by
  let X' : Set (σ' → ℝ) := (· ∘ eσ) ⁻¹' X
  let Y' : Set (τ' → ℝ) := (· ∘ eτ) ⁻¹' Y
  have hX' : IsAlgebraicSet ℝ X' := hX.preimage_comp eσ
  have hX'ns : IsNonsingular ℝ X' := (isNonsingular_preimage_comp_equiv_iff eσ X).mpr hXns
  have hX'dim : ∀ x' : X', localKrullDim ℝ X' x' ≤ 1 := fun x' ↦ by
    rw [localKrullDim_preimage_comp_equiv eσ X x']
    exact hXdim ⟨x'.1 ∘ eσ, x'.2⟩
  have hY'alg : IsAlgebraicSet ℝ Y' := hYrc.isAlgebraicSet.preimage_comp eτ
  have hisoY : AreBiregularlyIsomorphic Y Y' := areBiregularlyIsomorphic_preimage_comp_equiv eτ Y
  have hY'rc : IsRationallyConnected Y' := hYrc.of_areBiregularlyIsomorphic hY'alg hisoY
  have hY'irr : IsZariskiIrreducible Y' := hisoY.isZariskiIrreducible_iff.mp hYirr
  have hY'ns : IsNonsingular ℝ Y' := (isNonsingular_preimage_comp_equiv_iff eτ Y).mpr hYns
  let iX := reindexToPreimage eσ X; let rX := reindexFromPreimage eσ X
  have hiX := isRegularMap_reindexToPreimage eσ X; have hrX := isRegularMap_reindexFromPreimage eσ X
  let iY := reindexToPreimage eτ Y; let rY := reindexFromPreimage eτ Y
  have hiY := isRegularMap_reindexToPreimage eτ Y; have hrY := isRegularMap_reindexFromPreimage eτ Y
  let f' : C(X', Y') :=
    ⟨fun x' ↦ iY (f (rX x')), hiY.continuous.comp (f.continuous.comp hrX.continuous)⟩
  obtain ⟨g', hg', hdist'⟩ := hTarget hX' (isCompact_preimage_comp_equiv eσ hXcomp)
    hX'ns hX'dim hY'rc hY'irr hY'ns f'
  refine ⟨rY ∘ g' ∘ iX, hrY.comp (hg'.comp hiX), fun x ↦ ?_⟩
  change dist ((rY (g' (iX x))).1) (f x).1 < ε
  rw [dist_pi_lt_iff hε]
  intro j
  have hdj := (dist_pi_lt_iff hε).mp (hdist' (iX x)) (eτ j)
  have hrxi : rX (iX x) = x := reindexFromPreimage_toPreimage eσ X x
  simpa [rY, f', iY, reindexFromPreimage, reindexToPreimage, hrxi] using hdj

/-! ### 1. Uniform retract rationality property -/

/-- The global property asserting that for every finite index type `τ` (`[Finite τ]`), every
nonsingular retract rational real affine variety `Y ⊆ τ → ℝ` is uniformly retract rational
(unrefereed preprint: Banecki (2024), `arXiv:2411.17892`; cf. Kucharz 2022, Mangolte 2020). -/
public def UniformRetractRationalProperty.{u} : Prop :=
  ∀ (τ : Type u) [Finite τ] (Y : Set (τ → ℝ)),
    IsRetractRational Y → IsNonsingular ℝ Y → IsUniformlyRetractRational Y

/-- Unfolding equivalence for `PaperLib.Geometry.RetractRational.UniformRetractRationalProperty`. -/
public theorem uniformRetractRationalProperty_iff.{u} :
    UniformRetractRationalProperty.{u} ↔
      ∀ (τ : Type u) [Finite τ] (Y : Set (τ → ℝ)),
        IsRetractRational Y → IsNonsingular ℝ Y → IsUniformlyRetractRational Y := Iff.rfl

private theorem uniformRetractRationalProperty_of_fin.{u}
    (hfin : ∀ (n : ℕ) (Y : Set (Fin n → ℝ)),
      IsRetractRational Y → IsNonsingular ℝ Y → IsUniformlyRetractRational Y) :
    UniformRetractRationalProperty.{u} := by
  intro τ _ Y hY hYns
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin τ
  let Y' : Set (Fin n → ℝ) := (· ∘ e) ⁻¹' Y
  have hY'alg : IsAlgebraicSet ℝ Y' := hY.isAlgebraicSet.preimage_comp e
  have hiso : AreBiregularlyIsomorphic Y Y' := areBiregularlyIsomorphic_preimage_comp_equiv e Y
  have hY'rr : IsRetractRational Y' := hY.of_areBiregularlyIsomorphic hY'alg hiso
  have hY'ns : IsNonsingular ℝ Y' := (isNonsingular_preimage_comp_equiv_iff e Y).mpr hYns
  exact (hiso.isUniformlyRetractRational_iff hY.isAlgebraicSet hY'alg).mpr
    (hfin n Y' hY'rr hY'ns)

/-- Equivalence between `UniformRetractRationalProperty.{u}` and the `Fin n → ℝ` coordinate
formulation. -/
public theorem uniformRetractRationalProperty_iff_fin.{u} :
    UniformRetractRationalProperty.{u} ↔
      ∀ (n : ℕ) (Y : Set (Fin n → ℝ)),
        IsRetractRational Y → IsNonsingular ℝ Y → IsUniformlyRetractRational Y := by
  refine ⟨fun h n Y hY hYns ↦ ?_, uniformRetractRationalProperty_of_fin.{u}⟩
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  let Y' : Set (ULift.{u} (Fin n) → ℝ) := (· ∘ e) ⁻¹' Y
  have hY'alg : IsAlgebraicSet ℝ Y' := hY.isAlgebraicSet.preimage_comp e
  have hiso : AreBiregularlyIsomorphic Y Y' := areBiregularlyIsomorphic_preimage_comp_equiv e Y
  have hY'rr : IsRetractRational Y' := hY.of_areBiregularlyIsomorphic hY'alg hiso
  have hY'ns : IsNonsingular ℝ Y' := (isNonsingular_preimage_comp_equiv_iff e Y).mpr hYns
  exact (hiso.isUniformlyRetractRational_iff hY.isAlgebraicSet hY'alg).mpr
    (h (ULift.{u} (Fin n)) Y' hY'rr hY'ns)

/-- Applying `UniformRetractRationalProperty` across arbitrary universe levels `v` to any finite
index type `τ : Type v` (`[Finite τ]`). -/
public theorem isUniformlyRetractRational_of_property.{u, v}
    {τ : Type v} [Finite τ] {Y : Set (τ → ℝ)}
    (hURR : UniformRetractRationalProperty.{u})
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y) :
    IsUniformlyRetractRational Y :=
  uniformRetractRationalProperty_of_fin.{v}
    (uniformRetractRationalProperty_iff_fin.{u}.mp hURR) τ Y hY hYns

/-- Under `UniformRetractRationalProperty`, every point `y₀` of a nonsingular retract rational real
affine variety `Y ⊆ τ → ℝ` (`[Finite τ]`) admits a Zariski-open neighborhood `W` in the ambient
affine space `Set.univ : Set (τ → ℝ)` and a regular retraction `R : W → Y` fixing `Y ∩ W`. -/
public theorem exists_ambient_zariskiOpen_retraction_of_property.{u, v}
    {τ : Type v} [Finite τ] {Y : Set (τ → ℝ)}
    (hURR : UniformRetractRationalProperty.{u})
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y) (y₀ : Y) :
    ∃ (W : Set (τ → ℝ)) (R : W → Y),
      IsZariskiOpenIn W Set.univ ∧ y₀.1 ∈ W ∧ IsRegularMap R ∧
        ∀ (y : τ → ℝ) (hyY : y ∈ Y) (hyW : y ∈ W), R ⟨y, hyW⟩ = ⟨y, hyY⟩ :=
  (isUniformlyRetractRational_of_property.{u, v} hURR hY hYns).exists_ambient_zariskiOpen_retraction
    y₀

/-! ### 2. Relative regular approximation property -/

/-- Relative compact-open regular approximation property: for any finite index types
`σ, τ : Type u`, real affine variety `X ⊆ σ → ℝ`, compact Zariski-closed subset `Z ⊆ X`, and
nonsingular uniformly retract rational target `Y ⊆ τ → ℝ`, every continuous map `f : C(X, Y)` that
is homotopic to a regular map and restricts regularly to `Z` lies in the compact-open closure of
regular maps `X → Y` agreeing with `f` on `Z` (unrefereed preprint: Banecki (2024),
`arXiv:2408.09233`; cf. Bochnak–Kucharz 1999, Kucharz 2022). -/
public def RelativeRegularApproxProperty.{u} : Prop :=
  ∀ (σ τ : Type u) [Finite σ] [Finite τ]
    (X Z : Set (σ → ℝ)) (Y : Set (τ → ℝ)),
    IsAlgebraicSet ℝ X → ∀ (hZ : IsZariskiClosedIn Z X), IsCompact Z →
    IsUniformlyRetractRational Y → IsNonsingular ℝ Y →
    ∀ (f : C(X, Y)),
      (∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩) →
      IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z)) →
      f ∈ closure {f' : C(X, Y) |
        IsRegularMap f' ∧
          ∀ z : Z, f' (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)}

/-- Unfolding equivalence for `PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`. -/
public theorem relativeRegularApproxProperty_iff.{u} :
    RelativeRegularApproxProperty.{u} ↔
      ∀ (σ τ : Type u) [Finite σ] [Finite τ]
        (X Z : Set (σ → ℝ)) (Y : Set (τ → ℝ)),
        IsAlgebraicSet ℝ X → ∀ (hZ : IsZariskiClosedIn Z X), IsCompact Z →
        IsUniformlyRetractRational Y → IsNonsingular ℝ Y →
        ∀ (f : C(X, Y)),
          (∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩) →
          IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z)) →
          f ∈ closure {f' : C(X, Y) |
            IsRegularMap f' ∧
              ∀ z : Z, f' (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)} := Iff.rfl

private theorem relativeRegularApprox_of_fin.{v}
    (hfin : ∀ (m n : ℕ) (X Z : Set (Fin m → ℝ)) (Y : Set (Fin n → ℝ)),
      IsAlgebraicSet ℝ X → ∀ (hZ : IsZariskiClosedIn Z X), IsCompact Z →
      IsUniformlyRetractRational Y → IsNonsingular ℝ Y →
      ∀ (f : C(X, Y)),
        (∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩) →
        IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z)) →
        f ∈ closure {f' : C(X, Y) |
          IsRegularMap f' ∧
            ∀ z : Z, f' (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)}) :
    RelativeRegularApproxProperty.{v} := by
  intro σ τ _ _ X Z Y hX hZ hZcomp hY hYns f hhom hfZ
  cases nonempty_fintype τ
  obtain ⟨m, ⟨eσ⟩⟩ := Finite.exists_equiv_fin σ
  exact transport_relativeRegularApprox_equiv eσ (Fintype.equivFin τ)
    hX hZ hZcomp hY hYns f hhom hfZ (hfin m (Fintype.card τ) _ _ _)

/-- Equivalence between `RelativeRegularApproxProperty.{u}` and the `Fin m → ℝ` / `Fin n → ℝ`
coordinate formulation. -/
public theorem relativeRegularApproxProperty_iff_fin.{u} :
    RelativeRegularApproxProperty.{u} ↔
      ∀ (m n : ℕ) (X Z : Set (Fin m → ℝ)) (Y : Set (Fin n → ℝ)),
        IsAlgebraicSet ℝ X → ∀ (hZ : IsZariskiClosedIn Z X), IsCompact Z →
        IsUniformlyRetractRational Y → IsNonsingular ℝ Y →
        ∀ (f : C(X, Y)),
          (∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩) →
          IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z)) →
          f ∈ closure {f' : C(X, Y) |
            IsRegularMap f' ∧
              ∀ z : Z, f' (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)} := by
  refine ⟨fun h m n X Z Y hX hZ hZcomp hY hYns f hhom hfZ ↦ ?_,
    relativeRegularApprox_of_fin.{u}⟩
  exact transport_relativeRegularApprox_equiv (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))
    (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n)) hX hZ hZcomp hY hYns f hhom hfZ
    (h (ULift.{u} (Fin m)) (ULift.{u} (Fin n)) _ _ _)

/-- Cross-universe application of `RelativeRegularApproxProperty` to arbitrary finite index types
`σ : Type v` and `τ : Type w`. -/
public theorem relativeRegularApprox_of_property.{u, v, w}
    {σ : Type v} {τ : Type w} [Finite σ] [Finite τ]
    {X Z : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hRSW : RelativeRegularApproxProperty.{u})
    (hX : IsAlgebraicSet ℝ X) (hZ : IsZariskiClosedIn Z X) (hZcomp : IsCompact Z)
    (hY : IsUniformlyRetractRational Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y))
    (hhom : ∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩)
    (hfZ : IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z))) :
    f ∈ closure {f' : C(X, Y) |
      IsRegularMap f' ∧
        ∀ z : Z, f' (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)} := by
  cases nonempty_fintype τ
  obtain ⟨m, ⟨eσ⟩⟩ := Finite.exists_equiv_fin σ
  exact transport_relativeRegularApprox_equiv eσ (Fintype.equivFin τ)
    hX hZ hZcomp hY hYns f hhom hfZ
    (relativeRegularApproxProperty_iff_fin.{u}.mp hRSW m (Fintype.card τ) _ _ _)

/-- Combining `UniformRetractRationalProperty` and `RelativeRegularApproxProperty` yields relative
compact-open regular approximation for every nonsingular retract rational target `Y ⊆ τ → ℝ`. -/
public theorem relativeRegularApprox_retractRational_of_properties.{u₁, u₂, v, w}
    {σ : Type v} {τ : Type w} [Finite σ] [Finite τ]
    {X Z : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hURR : UniformRetractRationalProperty.{u₁})
    (hRSW : RelativeRegularApproxProperty.{u₂})
    (hX : IsAlgebraicSet ℝ X) (hZ : IsZariskiClosedIn Z X) (hZcomp : IsCompact Z)
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y))
    (hhom : ∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩)
    (hfZ : IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z))) :
    f ∈ closure {f' : C(X, Y) |
      IsRegularMap f' ∧
        ∀ z : Z, f' (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)} :=
  relativeRegularApprox_of_property.{u₂, v, w} hRSW hX hZ hZcomp
    (isUniformlyRetractRational_of_property.{u₁, w} hURR hY hYns) hYns f hhom hfZ

/-- `ε`-uniform relative approximation on a compact subset `K ⊆ X` into a nonsingular uniformly
retract rational target `Y` under `RelativeRegularApproxProperty`. -/
public theorem exists_isRegularMap_eqOn_dist_lt_of_property.{u, v, w}
    {σ : Type v} {τ : Type w} [Finite σ] [Fintype τ]
    {X Z : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hRSW : RelativeRegularApproxProperty.{u})
    (hX : IsAlgebraicSet ℝ X) (hZ : IsZariskiClosedIn Z X) (hZcomp : IsCompact Z)
    (hY : IsUniformlyRetractRational Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y))
    (hhom : ∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩)
    (hfZ : IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z)))
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Y, IsRegularMap g ∧
      (∀ z : Z, g (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)) ∧
      ∀ x ∈ K, dist (g x) (f x) < ε :=
  (mem_closure_regularMap_eqOn_iff hZ.subset).mp
    (relativeRegularApprox_of_property.{u, v, w} hRSW hX hZ hZcomp hY hYns f hhom hfZ) K hK ε hε

/-- `ε`-uniform relative approximation on a compact subset `K ⊆ X` into a nonsingular retract
rational target `Y` under `UniformRetractRationalProperty` and `RelativeRegularApproxProperty`. -/
public theorem exists_isRegularMap_eqOn_dist_lt_of_properties.{u₁, u₂, v, w}
    {σ : Type v} {τ : Type w} [Finite σ] [Fintype τ]
    {X Z : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hURR : UniformRetractRationalProperty.{u₁})
    (hRSW : RelativeRegularApproxProperty.{u₂})
    (hX : IsAlgebraicSet ℝ X) (hZ : IsZariskiClosedIn Z X) (hZcomp : IsCompact Z)
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y))
    (hhom : ∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩)
    (hfZ : IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z)))
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Y, IsRegularMap g ∧
      (∀ z : Z, g (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)) ∧
      ∀ x ∈ K, dist (g x) (f x) < ε :=
  exists_isRegularMap_eqOn_dist_lt_of_property.{u₂, v, w} hRSW hX hZ hZcomp
    (isUniformlyRetractRational_of_property.{u₁, w} hURR hY hYns) hYns f hhom hfZ hK hε

/-- Global `ε`-uniform relative regular approximation on a compact real affine variety `X` into a
nonsingular retract rational target `Y` under `UniformRetractRationalProperty` and
`RelativeRegularApproxProperty`. -/
public theorem exists_isRegularMap_eqOn_dist_lt_of_isCompact_of_properties.{u₁, u₂, v, w}
    {σ : Type v} {τ : Type w} [Finite σ] [Fintype τ]
    {X Z : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hURR : UniformRetractRationalProperty.{u₁})
    (hRSW : RelativeRegularApproxProperty.{u₂})
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hZ : IsZariskiClosedIn Z X)
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y))
    (hhom : ∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩)
    (hfZ : IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Y, IsRegularMap g ∧
      (∀ z : Z, g (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)) ∧
      ∀ x : X, dist (g x) (f x) < ε :=
  (mem_closure_regularMap_eqOn_iff_of_isCompact hXcomp hZ.subset).mp
    (relativeRegularApprox_retractRational_of_properties.{u₁, u₂, v, w} hURR hRSW hX hZ
      (hXcomp.of_isClosed_subset (hX.isZariskiClosedIn_iff.mp hZ).2.isClosed hZ.subset)
      hY hYns f hhom hfZ) ε hε

/-! ### 3. Kucharz's curve approximation conjecture -/

/-- **Kucharz's curve approximation conjecture** (Kucharz 2022, *Proyecciones* 41(2), 437–448,
Question 4): for any finite index types `σ, τ : Type u` (`[Finite σ]`, `[Fintype τ]`), every
compact nonsingular real affine curve `X ⊆ σ → ℝ` (`localKrullDim ℝ X x ≤ 1`), every nonsingular
Zariski-irreducible rationally connected real affine variety `Y ⊆ τ → ℝ`, every continuous map
`f : C(X, Y)`, and every `ε > 0`, there exists a regular map `g : X → Y` uniformly within `ε` of
`f` on `X`. -/
public def KucharzCurveApproximationConjecture.{u} : Prop :=
  ∀ (σ τ : Type u) [Finite σ] [Fintype τ] (X : Set (σ → ℝ)) (Y : Set (τ → ℝ)),
    IsAlgebraicSet ℝ X → IsCompact X → IsNonsingular ℝ X →
    (∀ x : X, localKrullDim ℝ X x ≤ 1) →
    IsRationallyConnected Y → IsZariskiIrreducible Y → IsNonsingular ℝ Y →
    ∀ (f : C(X, Y)) {ε : ℝ}, 0 < ε →
      ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε

/-- Unfolding equivalence for
`PaperLib.Geometry.RetractRational.KucharzCurveApproximationConjecture`. -/
public theorem kucharzCurveApproximationConjecture_iff.{u} :
    KucharzCurveApproximationConjecture.{u} ↔
      ∀ (σ τ : Type u) [Finite σ] [Fintype τ] (X : Set (σ → ℝ)) (Y : Set (τ → ℝ)),
        IsAlgebraicSet ℝ X → IsCompact X → IsNonsingular ℝ X →
        (∀ x : X, localKrullDim ℝ X x ≤ 1) →
        IsRationallyConnected Y → IsZariskiIrreducible Y → IsNonsingular ℝ Y →
        ∀ (f : C(X, Y)) {ε : ℝ}, 0 < ε →
          ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε := Iff.rfl

private theorem kucharz_curveApprox_of_fin
    (hfin : ∀ (m n : ℕ) (X : Set (Fin m → ℝ)) (Y : Set (Fin n → ℝ)),
      IsAlgebraicSet ℝ X → IsCompact X → IsNonsingular ℝ X →
      (∀ x : X, localKrullDim ℝ X x ≤ 1) →
      IsRationallyConnected Y → IsZariskiIrreducible Y → IsNonsingular ℝ Y →
      ∀ (f : C(X, Y)) {ε : ℝ}, 0 < ε →
        ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε)
    {σ τ : Type*} [Finite σ] [Fintype τ]
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hYrc : IsRationallyConnected Y) (hYirr : IsZariskiIrreducible Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε := by
  obtain ⟨m, ⟨eσ⟩⟩ := Finite.exists_equiv_fin σ
  exact transport_curveApprox_equiv eσ (Fintype.equivFin τ)
    hX hXcomp hXns hXdim hYrc hYirr hYns f hε
    (fun hX' hX'comp hX'ns hX'dim hY'rc hY'irr hY'ns f' ↦
      hfin m (Fintype.card τ) _ _ hX' hX'comp hX'ns hX'dim hY'rc hY'irr hY'ns f' hε)

/-- Equivalence between `KucharzCurveApproximationConjecture.{u}` and the `Fin m → ℝ` / `Fin n → ℝ`
coordinate formulation. -/
public theorem kucharzCurveApproximationConjecture_iff_fin.{u} :
    KucharzCurveApproximationConjecture.{u} ↔
      ∀ (m n : ℕ) (X : Set (Fin m → ℝ)) (Y : Set (Fin n → ℝ)),
        IsAlgebraicSet ℝ X → IsCompact X → IsNonsingular ℝ X →
        (∀ x : X, localKrullDim ℝ X x ≤ 1) →
        IsRationallyConnected Y → IsZariskiIrreducible Y → IsNonsingular ℝ Y →
        ∀ (f : C(X, Y)) {ε : ℝ}, 0 < ε →
          ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε := by
  refine ⟨fun h m n X Y hX hXcomp hXns hXdim hYrc hYirr hYns f ε hε ↦ ?_,
    fun h σ τ _ _ X Y ↦ kucharz_curveApprox_of_fin h⟩
  exact transport_curveApprox_equiv (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))
    (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n)) hX hXcomp hXns hXdim hYrc hYirr hYns f hε
    (fun hX' hX'comp hX'ns hX'dim hY'rc hY'irr hY'ns f' ↦
      h (ULift.{u} (Fin m)) (ULift.{u} (Fin n)) _ _ hX' hX'comp hX'ns hX'dim
        hY'rc hY'irr hY'ns f' hε)

/-- Cross-universe application of `KucharzCurveApproximationConjecture` to arbitrary finite index
types `σ : Type v` (`[Finite σ]`) and `τ : Type w` (`[Fintype τ]`). -/
public theorem kucharz_curveApprox_of_conjecture.{u, v, w}
    {σ : Type v} {τ : Type w} [Finite σ] [Fintype τ]
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hKuch : KucharzCurveApproximationConjecture.{u})
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hYrc : IsRationallyConnected Y) (hYirr : IsZariskiIrreducible Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε :=
  kucharz_curveApprox_of_fin (kucharzCurveApproximationConjecture_iff_fin.{u}.mp hKuch)
    hX hXcomp hXns hXdim hYrc hYirr hYns f hε

/-- Compact-open closure formulation of `KucharzCurveApproximationConjecture` across arbitrary
universe levels `v`, `w`. -/
public theorem kucharz_mem_closure_regularMap_of_conjecture.{u, v, w}
    {σ : Type v} {τ : Type w} [Finite σ] [Finite τ]
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hKuch : KucharzCurveApproximationConjecture.{u})
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hYrc : IsRationallyConnected Y) (hYirr : IsZariskiIrreducible Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) :
    f ∈ closure {g : C(X, Y) | IsRegularMap g} := by
  cases nonempty_fintype τ
  exact (mem_closure_regularMap_iff_of_isCompact hXcomp).mpr fun _ hε ↦
    kucharz_curveApprox_of_conjecture.{u, v, w} hKuch hX hXcomp hXns hXdim hYrc hYirr hYns f hε

end PaperLib.Geometry.RetractRational
