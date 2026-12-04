module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Existence
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Local Bernstein–Sato Ideals, Coordinate Invariance, and Homogeneous Origin Theorem

This module develops the pointwise local Bernstein–Sato ideal `WeylAlgebra.localBernsteinSatoIdeal`
and local Bernstein–Sato polynomial `WeylAlgebra.localBernsteinSatoPolynomial` of
`f : MvPolynomial σ K` at `x : σ → K`, proving containment of `bernsteinSatoIdeal`, nonvanishing
in characteristic zero, monicity/uniqueness, global divisibility, the pointwise nonvanishing
dichotomy, `(X + 1)` divisibility, reindexing/scalar/translation/linear coordinate invariance, and
equality with the global Bernstein–Sato ideal/polynomial at `0` for homogeneous polynomials.

## Main declarations

- `WeylAlgebra.localBernsteinSatoIdeal`, `WeylAlgebra.localBernsteinSatoPolynomial`,
  `WeylAlgebra.mem_localBernsteinSatoIdeal_iff`,
  `WeylAlgebra.mem_localBernsteinSatoIdeal_poly_iff`,
  `WeylAlgebra.bernsteinSatoIdeal_le_localBernsteinSatoIdeal`,
  `WeylAlgebra.localBernsteinSatoIdeal_ne_bot`, `WeylAlgebra.monic_localBernsteinSatoPolynomial`,
  `WeylAlgebra.span_localBernsteinSatoPolynomial`,
  `WeylAlgebra.localBernsteinSatoPolynomial_dvd_iff`,
  `WeylAlgebra.localBernsteinSatoPolynomial_dvd_bernsteinSatoPolynomial`.
- `WeylAlgebra.localBernsteinSatoIdeal_eq_top_iff`,
  `WeylAlgebra.localBernsteinSatoPolynomial_eq_one_iff`,
  `WeylAlgebra.X_add_one_dvd_of_mem_localBernsteinSatoIdeal`,
  `WeylAlgebra.localBernsteinSatoPolynomial_X`,
  `WeylAlgebra.exists_nontrivial_localBernsteinSatoPolynomial_witness`.
- `WeylAlgebra.localBernsteinSatoIdeal_rename`, `WeylAlgebra.localBernsteinSatoIdeal_smul`,
  `WeylAlgebra.translatePolyAlgHom`, `WeylAlgebra.localBernsteinSatoIdeal_translate`,
  `WeylAlgebra.linCoordAlgHom`, `WeylAlgebra.localBernsteinSatoIdeal_linCoord`,
  `WeylAlgebra.localBernsteinSatoIdeal_zero_of_isHomogeneous`,
  `WeylAlgebra.localBernsteinSatoPolynomial_zero_of_isHomogeneous`.
-/

public section

open scoped Polynomial Matrix

namespace WeylAlgebra

section LocalBernsteinSatoDefs

private lemma map_ratFunc_comp_C_local {K σ : Type*} [Field K] (p : MvPolynomial σ K) :
    MvPolynomial.map (algebraMap K[X] (RatFunc K)) (MvPolynomial.map Polynomial.C p) =
      MvPolynomial.map (algebraMap K (RatFunc K)) p := by
  rw [MvPolynomial.map_map, RatFunc.algebraMap_comp_C, RatFunc.algebraMap_eq_C]

private lemma algebraMap_mvPoly_smul_away {S σ : Type*} [CommRing S] (f : MvPolynomial σ S)
    (c : S) (p : MvPolynomial σ S) :
    algebraMap (MvPolynomial σ S) (Localization.Away f) (c • p) =
      c • algebraMap (MvPolynomial σ S) (Localization.Away f) p := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul,
    IsScalarTower.algebraMap_apply S (MvPolynomial σ S) (Localization.Away f)]

private lemma val_sum_twistedLoc {S σ ι : Type*} [CommRing S] {s : S} {f : MvPolynomial σ S}
    (t : Finset ι) (g : ι → TwistedLoc S σ s f) : (∑ j ∈ t, g j).val = ∑ j ∈ t, (g j).val := by
  induction t using Finset.cons_induction <;> simp [*]

/-- Simplifies `(b • g) • fsGen K σ f` inside `ParametricFsModule K σ f`. -/
theorem smul_ofMvPolynomialX_map_smul_fsGen {K σ : Type*} [Field K] (f g : MvPolynomial σ K)
    (b : K[X]) :
    (algebraMap K[X] (RatFunc K) b •
      ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) g)) • fsGen K σ f =
      algebraMap K[X] (RatFunc K) b •
        ⟨algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) g)⟩ := by
  ext; rw [smul_assoc, TwistedLoc.val_smul, TwistedLoc.val_smul,
    val_ofMvPolynomialX_smul_twistedLoc, val_fsGen, mul_one]

/-- The local Bernstein–Sato ideal `ℐ_{f, x} ⊆ K[X]` of `f : MvPolynomial σ K` at `x : σ → K`. -/
noncomputable def localBernsteinSatoIdeal (K σ : Type*) [Field K] (f : MvPolynomial σ K)
    (x : σ → K) : Ideal K[X] where
  carrier := {b : K[X] | ∃ g : MvPolynomial σ K, MvPolynomial.eval x g ≠ 0 ∧
    ∃ P ∈ parametricSubalgebra K σ, P • fsShiftGen K σ f =
      (algebraMap K[X] (RatFunc K) b •
        ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) g)) •
          fsGen K σ f}
  add_mem' := by
    have hmem : ∀ g : MvPolynomial σ K,
        ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) g) ∈
          parametricSubalgebra K σ := fun g ↦ (mem_parametricSubalgebra_iff K σ).mpr
      ⟨ofMvPolynomialX K[X] σ (MvPolynomial.map Polynomial.C g), by
        rw [polyToRatFuncWeylAlgHom_def, ← AlgHom.coe_toRingHom, coe_mapScalarsAlgHom,
          mapScalars_ofMvPolynomialX, map_ratFunc_comp_C_local]⟩
    rintro b₁ b₂ ⟨g₁, hg₁, P₁, hP₁, hb₁⟩ ⟨g₂, hg₂, P₂, hP₂, hb₂⟩
    let G₁ := ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) g₁)
    let G₂ := ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) g₂)
    refine ⟨g₁ * g₂, by rw [map_mul]; exact mul_ne_zero hg₁ hg₂, G₂ * P₁ + G₁ * P₂,
      add_mem (mul_mem (hmem g₂) hP₁) (mul_mem (hmem g₁) hP₂), ?_⟩
    rw [add_smul, mul_smul, mul_smul, hb₁, hb₂, smul_ofMvPolynomialX_map_smul_fsGen,
      smul_ofMvPolynomialX_map_smul_fsGen, smul_ofMvPolynomialX_map_smul_fsGen]
    ext; simp only [TwistedLoc.val_add, TwistedLoc.val_smul, val_ofMvPolynomialX_smul_twistedLoc,
      G₁, G₂, map_add, map_mul, add_smul, Algebra.smul_def]; ring
  zero_mem' := ⟨1, by simp, 0, zero_mem _, by simp⟩
  smul_mem' q b := by
    rintro ⟨g, hg, P, hP, hb⟩; refine ⟨g, hg, q • P, Subalgebra.smul_mem _ hP q, ?_⟩
    rw [← IsScalarTower.algebraMap_smul (RatFunc K) q P, smul_assoc, hb, smul_eq_mul, map_mul,
      mul_smul, ← smul_assoc]

/-- Set characterization of `WeylAlgebra.localBernsteinSatoIdeal`. -/
theorem localBernsteinSatoIdeal_def (K σ : Type*) [Field K] (f : MvPolynomial σ K) (x : σ → K) :
    (localBernsteinSatoIdeal K σ f x : Set K[X]) =
      {b : K[X] | ∃ g : MvPolynomial σ K, MvPolynomial.eval x g ≠ 0 ∧
        ∃ P ∈ parametricSubalgebra K σ, P • fsShiftGen K σ f =
          (algebraMap K[X] (RatFunc K) b •
            ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) g)) •
              fsGen K σ f} := by rfl

/-- Membership characterization for `localBernsteinSatoIdeal K σ f x`. -/
@[grind =] theorem mem_localBernsteinSatoIdeal_iff {K σ : Type*} [Field K]
    {f : MvPolynomial σ K} {x : σ → K} {b : K[X]} :
    b ∈ localBernsteinSatoIdeal K σ f x ↔
      ∃ g : MvPolynomial σ K, MvPolynomial.eval x g ≠ 0 ∧
        ∃ P ∈ parametricSubalgebra K σ, P • fsShiftGen K σ f =
          (algebraMap K[X] (RatFunc K) b •
            ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) g)) •
              fsGen K σ f := Iff.rfl

/-- The global Bernstein–Sato ideal is contained in every local Bernstein–Sato ideal. -/
theorem bernsteinSatoIdeal_le_localBernsteinSatoIdeal (K σ : Type*) [Field K]
    (f : MvPolynomial σ K) (x : σ → K) :
    bernsteinSatoIdeal K σ f ≤ localBernsteinSatoIdeal K σ f x := fun _ hb ↦ by
  rcases (mem_bernsteinSatoIdeal_iff (K := K) (σ := σ)).mp hb with ⟨P, hP, hEq⟩
  refine mem_localBernsteinSatoIdeal_iff.mpr ⟨1, by simp, P, hP, ?_⟩
  rw [map_one, map_one, Algebra.smul_def, mul_one, ← weyl_scalar_smul_eq, hEq]

/-- Over a characteristic-zero field `K` and finite index set `σ`, every local Bernstein–Sato ideal
is nonzero. -/
theorem localBernsteinSatoIdeal_ne_bot (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (f : MvPolynomial σ K) (x : σ → K) : localBernsteinSatoIdeal K σ f x ≠ ⊥ := fun hbot ↦
  bernsteinSatoIdeal_ne_bot K σ f
    (le_bot_iff.mp ((bernsteinSatoIdeal_le_localBernsteinSatoIdeal K σ f x).trans_eq hbot))

/-- The local Bernstein–Sato polynomial `b_{f, x}(s) ∈ K[X]` of `f : MvPolynomial σ K` at `x`. -/
noncomputable def localBernsteinSatoPolynomial (K σ : Type*) [Field K] (f : MvPolynomial σ K)
    (x : σ → K) : K[X] :=
  let gen := Submodule.IsPrincipal.generator (localBernsteinSatoIdeal K σ f x)
  gen * Polynomial.C gen.leadingCoeff⁻¹

/-- Definitional expansion of `WeylAlgebra.localBernsteinSatoPolynomial`. -/
theorem localBernsteinSatoPolynomial_def (K σ : Type*) [Field K] (f : MvPolynomial σ K)
    (x : σ → K) : localBernsteinSatoPolynomial K σ f x =
      let gen := Submodule.IsPrincipal.generator (localBernsteinSatoIdeal K σ f x)
      gen * Polynomial.C gen.leadingCoeff⁻¹ := by rfl

section LocalMonicGeneratorProperties

variable {K σ : Type*} [Field K] [CharZero K] [Finite σ]

private lemma generator_localBernsteinSatoIdeal_ne_zero (f : MvPolynomial σ K) (x : σ → K) :
    Submodule.IsPrincipal.generator (localBernsteinSatoIdeal K σ f x) ≠ 0 := fun h0 ↦
  localBernsteinSatoIdeal_ne_bot K σ f x <| by
    simpa [h0] using
      (Submodule.IsPrincipal.span_singleton_generator (localBernsteinSatoIdeal K σ f x)).symm

/-- Monicity of the local Bernstein–Sato polynomial `localBernsteinSatoPolynomial K σ f x`. -/
theorem monic_localBernsteinSatoPolynomial (f : MvPolynomial σ K) (x : σ → K) :
    (localBernsteinSatoPolynomial K σ f x).Monic :=
  Polynomial.monic_mul_leadingCoeff_inv (generator_localBernsteinSatoIdeal_ne_zero f x)

/-- `localBernsteinSatoPolynomial K σ f x` is nonzero. -/
theorem localBernsteinSatoPolynomial_ne_zero (f : MvPolynomial σ K) (x : σ → K) :
    localBernsteinSatoPolynomial K σ f x ≠ 0 := (monic_localBernsteinSatoPolynomial f x).ne_zero

/-- `localBernsteinSatoPolynomial K σ f x` generates `localBernsteinSatoIdeal K σ f x`. -/
theorem span_localBernsteinSatoPolynomial (f : MvPolynomial σ K) (x : σ → K) :
    Ideal.span {localBernsteinSatoPolynomial K σ f x} = localBernsteinSatoIdeal K σ f x :=
  (Ideal.span_singleton_mul_right_unit ((IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero
    |>.mpr (generator_localBernsteinSatoIdeal_ne_zero f x)))).map Polynomial.C) _).trans
      (Submodule.IsPrincipal.span_singleton_generator (localBernsteinSatoIdeal K σ f x))

/-- `localBernsteinSatoPolynomial K σ f x` belongs to `localBernsteinSatoIdeal K σ f x`. -/
theorem localBernsteinSatoPolynomial_mem_localBernsteinSatoIdeal (f : MvPolynomial σ K)
    (x : σ → K) : localBernsteinSatoPolynomial K σ f x ∈ localBernsteinSatoIdeal K σ f x := by
  rw [← span_localBernsteinSatoPolynomial]; exact Ideal.mem_span_singleton_self _

/-- Divisibility characterization of `localBernsteinSatoPolynomial K σ f x`. -/
@[simp, grind =] theorem localBernsteinSatoPolynomial_dvd_iff (f : MvPolynomial σ K) (x : σ → K)
    (b : K[X]) : localBernsteinSatoPolynomial K σ f x ∣ b ↔ b ∈ localBernsteinSatoIdeal K σ f x :=
  by rw [← Ideal.mem_span_singleton, span_localBernsteinSatoPolynomial]

/-- Uniqueness of the local Bernstein–Sato polynomial. -/
theorem eq_localBernsteinSatoPolynomial_of_monic_of_span {f : MvPolynomial σ K} {x : σ → K}
    {q : K[X]} (hq_monic : q.Monic) (hq_span : Ideal.span {q} = localBernsteinSatoIdeal K σ f x) :
    q = localBernsteinSatoPolynomial K σ f x :=
  Polynomial.eq_of_monic_of_associated hq_monic (monic_localBernsteinSatoPolynomial f x)
    (Ideal.span_singleton_eq_span_singleton.mp
      (hq_span.trans (span_localBernsteinSatoPolynomial f x).symm))

/-- For every point `x : σ → K`, the local Bernstein–Sato polynomial divides the global one. -/
theorem localBernsteinSatoPolynomial_dvd_bernsteinSatoPolynomial (f : MvPolynomial σ K)
    (x : σ → K) : localBernsteinSatoPolynomial K σ f x ∣ bernsteinSatoPolynomial K σ f :=
  (localBernsteinSatoPolynomial_dvd_iff f x _).mpr
    (bernsteinSatoIdeal_le_localBernsteinSatoIdeal K σ f x
      (bernsteinSatoPolynomial_mem_bernsteinSatoIdeal f))

end LocalMonicGeneratorProperties
end LocalBernsteinSatoDefs

section PointwiseDichotomy

private noncomputable def polyTwistedToParametricLocal {K σ : Type*} [Field K]
    (f : MvPolynomial σ K) :
    TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f) →+ ParametricFsModule K σ f :=
  (TwistedLoc.congr RatFunc.algebraMap_X (map_ratFunc_comp_C_local f)).toAddMonoidHom.comp
    (TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)))

private lemma polyTwistedToParametricLocal_weylSMul {K σ : Type*} [Field K] (f : MvPolynomial σ K)
    (P : WeylAlgebra K[X] σ)
    (u : TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f)) :
    polyTwistedToParametricLocal f (P • u) =
      polyToRatFuncWeylAlgHom K σ P • polyTwistedToParametricLocal f u := by
  change TwistedLoc.congr _ _ (TwistedLoc.mapScalars _ (P • u)) = _
  rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul,
    polyToRatFuncWeylAlgHom_def, ← coe_mapScalarsAlgHom]; rfl

private lemma polyTwistedToParametricLocal_algebraMap {K σ : Type*} [Field K]
    (f g : MvPolynomial σ K) :
    polyTwistedToParametricLocal f ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C g)⟩ =
      ⟨algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) g)⟩ := by
  have hm : TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)) (s := Polynomial.X)
      (f := MvPolynomial.map Polynomial.C f) ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C g)⟩ =
      ⟨algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) g)⟩ := TwistedLoc.ext <|
    (TwistedLoc.val_mapScalars _ _).trans ((IsLocalization.map_eq _ _).trans
      (congrArg (algebraMap _ _) (map_ratFunc_comp_C_local g)))
  change TwistedLoc.congr _ _ _ = _; rw [hm, TwistedLoc.congr_algebraMap]

/-- Polynomial-level characterization of membership in `localBernsteinSatoIdeal K σ f x` inside
`TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f)`. -/
theorem mem_localBernsteinSatoIdeal_poly_iff {K σ : Type*} [Field K] {f : MvPolynomial σ K}
    {x : σ → K} {b : K[X]} :
    b ∈ localBernsteinSatoIdeal K σ f x ↔
      ∃ g : MvPolynomial σ K, MvPolynomial.eval x g ≠ 0 ∧ ∃ P₀ : WeylAlgebra K[X] σ,
        P₀ • (⟨algebraMap _ _ (MvPolynomial.map Polynomial.C f)⟩ :
          TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f)) =
          b • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C g)⟩ := by
  have hsc : ∀ u : TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f),
      polyTwistedToParametricLocal f (b • u) =
        algebraMap K[X] (RatFunc K) b • polyTwistedToParametricLocal f u := fun u ↦ by
    rw [weyl_scalar_smul_eq b, polyTwistedToParametricLocal_weylSMul, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K[X] (RatFunc K) _, ← weyl_scalar_smul_eq]
  rw [mem_localBernsteinSatoIdeal_iff]
  refine ⟨fun ⟨g, hg, P, hP_mem, hP⟩ ↦ ?_, fun ⟨g, hg, P₀, hP₀⟩ ↦ ?_⟩
  · rcases (mem_parametricSubalgebra_iff K σ).mp hP_mem with ⟨P₀, rfl⟩
    have hinj : Function.Injective (polyTwistedToParametricLocal f) :=
      (TwistedLoc.congr _ _).injective.comp fun _ _ h ↦ TwistedLoc.ext <| by
        have hval := congrArg TwistedLoc.val h
        rw [TwistedLoc.val_mapScalars, TwistedLoc.val_mapScalars] at hval
        exact (Localization.awayMap_injective_iff.mpr fun p hp ↦ ⟨0, by
          rw [MvPolynomial.map_injective _ (IsFractionRing.injective K[X] (RatFunc K))
            (hp.trans (map_zero _).symm), mul_zero]⟩) hval
    refine ⟨g, hg, P₀, hinj ?_⟩
    rw [polyTwistedToParametricLocal_weylSMul, polyTwistedToParametricLocal_algebraMap, hsc,
      polyTwistedToParametricLocal_algebraMap, ← fsShiftGen_def, hP,
      smul_ofMvPolynomialX_map_smul_fsGen]
  · refine ⟨g, hg, polyToRatFuncWeylAlgHom K σ P₀,
      (mem_parametricSubalgebra_iff K σ).mpr ⟨P₀, rfl⟩, ?_⟩
    have h1 := congrArg (polyTwistedToParametricLocal f) hP₀
    rwa [polyTwistedToParametricLocal_weylSMul, polyTwistedToParametricLocal_algebraMap, hsc,
      polyTwistedToParametricLocal_algebraMap, ← fsShiftGen_def,
      ← smul_ofMvPolynomialX_map_smul_fsGen] at h1

/-- If `MvPolynomial.eval x f ≠ 0`, then `localBernsteinSatoIdeal K σ f x = ⊤`. -/
theorem localBernsteinSatoIdeal_eq_top_of_eval_ne_zero {K σ : Type*} [Field K]
    {f : MvPolynomial σ K} {x : σ → K} (hfx : MvPolynomial.eval x f ≠ 0) :
    localBernsteinSatoIdeal K σ f x = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_localBernsteinSatoIdeal_iff]
  exact ⟨f, hfx, 1, one_mem _,
    by rw [one_smul, smul_ofMvPolynomialX_map_smul_fsGen, map_one, one_smul, fsShiftGen_def]⟩

/-- If `MvPolynomial.eval x f ≠ 0`, then `localBernsteinSatoPolynomial K σ f x = 1`. -/
theorem localBernsteinSatoPolynomial_eq_one_of_eval_ne_zero {K σ : Type*} [Field K]
    [CharZero K] [Finite σ] {f : MvPolynomial σ K} {x : σ → K} (hfx : MvPolynomial.eval x f ≠ 0) :
    localBernsteinSatoPolynomial K σ f x = 1 :=
  (eq_localBernsteinSatoPolynomial_of_monic_of_span Polynomial.monic_one
    (Ideal.span_singleton_one.trans (localBernsteinSatoIdeal_eq_top_of_eval_ne_zero hfx).symm)).symm

/-- If `f ≠ 0` and `MvPolynomial.eval x f = 0`, then `Polynomial.X + 1` divides every element of
`localBernsteinSatoIdeal K σ f x`. -/
theorem X_add_one_dvd_of_mem_localBernsteinSatoIdeal {K σ : Type*} [Field K]
    {f : MvPolynomial σ K} (hf : f ≠ 0) {x : σ → K} (hfx : MvPolynomial.eval x f = 0)
    {b : K[X]} (hb : b ∈ localBernsteinSatoIdeal K σ f x) : (Polynomial.X + 1) ∣ b := by
  rcases mem_localBernsteinSatoIdeal_poly_iff.mp hb with ⟨g, hg, P, hP⟩
  let ev : K[X] →ₐ[K] K := Polynomial.aeval (-1 : K)
  have hevC : ∀ p : MvPolynomial σ K,
      MvPolynomial.map ev.toRingHom (MvPolynomial.map Polynomial.C p) = p := fun p ↦ by
    rw [MvPolynomial.map_map, show ev.toRingHom.comp Polynomial.C = RingHom.id K from
      RingHom.ext fun r ↦ ev.commutes r, MvPolynomial.map_id]
  let spec : TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f) →+
      Localization.Away f :=
    (twistedLocZeroLinearEquiv K σ f).toAddMonoidHom.comp <|
      (TwistedLoc.shiftPowLinearEquiv (0 : K) f 1).symm.toAddMonoidHom.comp <|
        (TwistedLoc.congr (show ev.toRingHom Polynomial.X = (0 : K) - ((1 : ℕ) : K) by
          change ev Polynomial.X = _; simp [ev]) (hevC f)).toAddMonoidHom.comp
          (TwistedLoc.mapScalars ev.toRingHom)
  have hspec_smul : ∀ (Q : WeylAlgebra K[X] σ) u,
      spec (Q • u) = mapScalars ev.toRingHom Q • spec u := fun Q u ↦ by
    change twistedLocZeroLinearEquiv K σ f ((TwistedLoc.shiftPowLinearEquiv (0 : K) f 1).symm
      (TwistedLoc.congr _ _ (TwistedLoc.mapScalars ev.toRingHom (Q • u)))) = _
    rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul,
      (TwistedLoc.shiftPowLinearEquiv (0 : K) f 1).symm.map_smul,
      (twistedLocZeroLinearEquiv K σ f).map_smul]; rfl
  let s1 : Submonoid.powers f := ⟨f ^ 1, 1, rfl⟩
  have hspec_alg : ∀ p : MvPolynomial σ K,
      spec ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C p)⟩ =
        IsLocalization.mk' (Localization.Away f) 1 s1 * algebraMap _ _ p := fun p ↦ by
    have hm : TwistedLoc.mapScalars ev.toRingHom (s := Polynomial.X)
        (f := MvPolynomial.map Polynomial.C f) ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C p)⟩ =
        ⟨algebraMap _ _ p⟩ := TwistedLoc.ext <| (TwistedLoc.val_mapScalars _ _).trans
      ((IsLocalization.map_eq _ _).trans (congrArg (algebraMap _ _) (hevC p)))
    change twistedLocZeroLinearEquiv K σ f ((TwistedLoc.shiftPowLinearEquiv (0 : K) f 1).symm
      (TwistedLoc.congr _ _ _)) = _
    rw [hm, TwistedLoc.congr_algebraMap, twistedLocZeroLinearEquiv_apply,
      TwistedLoc.val_shiftPowLinearEquiv_symm_apply]
  have hs1 : algebraMap (MvPolynomial σ K) (Localization.Away f) f *
      IsLocalization.mk' (Localization.Away f) 1 s1 = 1 := by
    rw [show algebraMap _ (Localization.Away f) f = algebraMap _ _ (f ^ 1) by rw [pow_one]]
    exact (IsLocalization.mk'_spec' (Localization.Away f) 1 s1).trans (map_one _)
  have hsp := congrArg spec hP
  have hb_smul : spec (b • (⟨algebraMap _ _ (MvPolynomial.map Polynomial.C g)⟩ :
      TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f))) =
      b.eval (-1 : K) • spec ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C g)⟩ := by
    rw [weyl_scalar_smul_eq b, hspec_smul, mapScalars_algebraMap,
      show ev.toRingHom b = b.eval (-1 : K) from Polynomial.aeval_def (-1 : K) b,
      Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  rw [hspec_smul, hspec_alg f, mul_comm _ (algebraMap _ _ f), hs1, hb_smul, hspec_alg g] at hsp
  have hact := (mvPolyToLocalizationLinearMap K f).map_smul (mapScalars ev.toRingHom P) 1
  rw [mvPolyToLocalizationLinearMap_apply, mvPolyToLocalizationLinearMap_apply, map_one] at hact
  have hmul : algebraMap (MvPolynomial σ K) (Localization.Away f)
      (f * (mapScalars ev.toRingHom P • (1 : MvPolynomial σ K))) =
      algebraMap (MvPolynomial σ K) (Localization.Away f) (b.eval (-1 : K) • g) := by
    rw [map_mul, hact, hsp, mul_smul_comm, ← mul_assoc, hs1, one_mul, algebraMap_mvPoly_smul_away]
  have heval := congrArg (MvPolynomial.eval x) (IsLocalization.injective (Localization.Away f)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf)) hmul)
  rw [map_mul, hfx, zero_mul, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval_C] at heval
  simpa [sub_neg_eq_add] using
    Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp heval.symm).resolve_right hg)

/-- If `f ≠ 0` and `MvPolynomial.eval x f = 0`, then `(Polynomial.X + 1)` divides
`localBernsteinSatoPolynomial K σ f x`. -/
theorem X_add_one_dvd_localBernsteinSatoPolynomial {K σ : Type*} [Field K] [CharZero K] [Finite σ]
    {f : MvPolynomial σ K} (hf : f ≠ 0) {x : σ → K} (hfx : MvPolynomial.eval x f = 0) :
    (Polynomial.X + 1) ∣ localBernsteinSatoPolynomial K σ f x :=
  X_add_one_dvd_of_mem_localBernsteinSatoIdeal hf hfx
    (localBernsteinSatoPolynomial_mem_localBernsteinSatoIdeal f x)

/-- Pointwise nonvanishing dichotomy for `localBernsteinSatoIdeal`: for `hf : f ≠ 0`,
`localBernsteinSatoIdeal K σ f x = ⊤ ↔ MvPolynomial.eval x f ≠ 0`. -/
theorem localBernsteinSatoIdeal_eq_top_iff {K σ : Type*} [Field K] {f : MvPolynomial σ K}
    (hf : f ≠ 0) (x : σ → K) :
    localBernsteinSatoIdeal K σ f x = ⊤ ↔ MvPolynomial.eval x f ≠ 0 := by
  refine ⟨fun htop hfx ↦ ?_, localBernsteinSatoIdeal_eq_top_of_eval_ne_zero⟩
  have hdeg := Polynomial.natDegree_le_of_dvd
    (X_add_one_dvd_of_mem_localBernsteinSatoIdeal hf hfx (htop ▸ Submodule.mem_top)) one_ne_zero
  rw [show (Polynomial.X + 1 : K[X]) = Polynomial.X + Polynomial.C 1 by simp,
    Polynomial.natDegree_X_add_C, Polynomial.natDegree_one] at hdeg; omega

/-- Pointwise nonvanishing dichotomy for `localBernsteinSatoPolynomial`: for `hf : f ≠ 0` in
characteristic zero, `localBernsteinSatoPolynomial K σ f x = 1 ↔ MvPolynomial.eval x f ≠ 0`. -/
theorem localBernsteinSatoPolynomial_eq_one_iff {K σ : Type*} [Field K] [CharZero K] [Finite σ]
    {f : MvPolynomial σ K} (hf : f ≠ 0) (x : σ → K) :
    localBernsteinSatoPolynomial K σ f x = 1 ↔ MvPolynomial.eval x f ≠ 0 := by
  rw [← localBernsteinSatoIdeal_eq_top_iff hf x, ← span_localBernsteinSatoPolynomial,
    Ideal.span_singleton_eq_top]
  exact ⟨fun h ↦ h ▸ isUnit_one, fun hu ↦ Polynomial.eq_one_of_monic_natDegree_zero
    (monic_localBernsteinSatoPolynomial f x) (Polynomial.natDegree_eq_zero_of_isUnit hu)⟩

/-- Explicit local Bernstein–Sato polynomial of a coordinate variable `MvPolynomial.X i`. -/
theorem localBernsteinSatoPolynomial_X (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    [DecidableEq K] (i : σ) (x : σ → K) :
    localBernsteinSatoPolynomial K σ (MvPolynomial.X i) x =
      if x i = 0 then Polynomial.X + 1 else 1 := by
  by_cases hxi : x i = 0
  · simp only [hxi, ↓reduceIte]
    refine Polynomial.eq_of_monic_of_associated (monic_localBernsteinSatoPolynomial _ x)
      (Polynomial.monic_X_add_C 1) (associated_of_dvd_dvd ?_
        (X_add_one_dvd_localBernsteinSatoPolynomial (MvPolynomial.X_ne_zero i) (by simpa)))
    rw [← bernsteinSatoPolynomial_X (K := K) i]
    exact localBernsteinSatoPolynomial_dvd_bernsteinSatoPolynomial (MvPolynomial.X i) x
  · simp only [hxi, ↓reduceIte]
    exact localBernsteinSatoPolynomial_eq_one_of_eval_ne_zero (by simpa using hxi)

/-- Explicit evaluation of `localBernsteinSatoPolynomial` for `MvPolynomial.X 0` over `ℚ` on
`Fin 1` at `0` and `1`. -/
theorem localBernsteinSatoPolynomial_X_fin1_rat :
    localBernsteinSatoPolynomial ℚ (Fin 1) (MvPolynomial.X 0) 0 = Polynomial.X + 1 ∧
      localBernsteinSatoPolynomial ℚ (Fin 1) (MvPolynomial.X 0) (fun _ ↦ 1) = 1 :=
  ⟨by simpa using localBernsteinSatoPolynomial_X ℚ (Fin 1) 0 0,
   by simpa using localBernsteinSatoPolynomial_X ℚ (Fin 1) 0 (fun _ ↦ 1)⟩

/-- Concrete `[Nontrivial]` positive and negative witness for `localBernsteinSatoPolynomial` over
`ℚ` and `Fin 2`: at the origin `b_{X_0, 0} = s + 1`, whereas away from `X_0 = 0` it equals `1`. -/
theorem exists_nontrivial_localBernsteinSatoPolynomial_witness :
    localBernsteinSatoPolynomial ℚ (Fin 2) (MvPolynomial.X 0) 0 = Polynomial.X + 1 ∧
      localBernsteinSatoPolynomial ℚ (Fin 2) (MvPolynomial.X 0) (fun _ ↦ 1) = 1 :=
  ⟨by simpa using localBernsteinSatoPolynomial_X ℚ (Fin 2) 0 0,
   by simpa using localBernsteinSatoPolynomial_X ℚ (Fin 2) 0 (fun _ ↦ 1)⟩

end PointwiseDichotomy

section CoordinateSymmetries

private lemma twisted_intertwine_of_polyEquiv {S σ₁ σ₂ : Type*} [CommRing S] {s : S}
    {f₁ : MvPolynomial σ₁ S} {f₂ : MvPolynomial σ₂ S}
    (φ : MvPolynomial σ₁ S ≃ₐ[S] MvPolynomial σ₂ S) {u : Sˣ} (hφf : φ f₁ = (u : S) • f₂)
    (Ψ : WeylAlgebra S σ₁ →ₐ[S] WeylAlgebra S σ₂)
    (hΨX : ∀ i, Ψ (X S i) = ofMvPolynomialX S σ₂ (φ (MvPolynomial.X i)))
    (δ_loc : σ₁ → Derivation S (Localization.Away f₂) (Localization.Away f₂))
    (hδ_X : ∀ i j, δ_loc i (algebraMap _ _ (φ (MvPolynomial.X j))) =
      algebraMap _ _ (φ (MvPolynomial.pderiv i (MvPolynomial.X j))))
    (hδ_conn : ∀ i (v : TwistedLoc S σ₂ s f₂),
      (Ψ (D S i) • v).val = δ_loc i v.val + s • ((δ_loc i (algebraMap _ _ f₂) *
        IsLocalization.mk' (Localization.Away f₂) 1 ⟨f₂, Submonoid.mem_powers f₂⟩) * v.val)) :
    ∃ Φ : TwistedLoc S σ₁ s f₁ →+ TwistedLoc S σ₂ s f₂,
      (∀ Q v, Φ (Q • v) = Ψ Q • Φ v) ∧
      (∀ p, Φ ⟨algebraMap _ _ p⟩ = ⟨algebraMap _ _ (φ p)⟩) := by
  have h1 : IsUnit (algebraMap (MvPolynomial σ₂ S) (Localization.Away f₂) (φ f₁)) := by
    rw [hφf, algebraMap_mvPoly_smul_away, Algebra.smul_def]
    exact (u.isUnit.map (algebraMap S _)).mul (IsLocalization.Away.algebraMap_isUnit f₂)
  let ψ : Localization.Away f₁ →ₐ[S] Localization.Away f₂ := IsLocalization.Away.liftAlgHom f₁
    (f := (IsScalarTower.toAlgHom S (MvPolynomial σ₂ S) (Localization.Away f₂)).comp φ.toAlgHom) h1
  have hψ_alg : ∀ p, ψ (algebraMap _ _ p) = algebraMap _ _ (φ p) := fun p ↦
    IsLocalization.Away.lift_eq f₁ (g := ((IsScalarTower.toAlgHom S (MvPolynomial σ₂ S)
      (Localization.Away f₂)).comp φ.toAlgHom).toRingHom) h1 p
  have hδ_poly : ∀ i p, δ_loc i (algebraMap _ _ (φ p)) =
      algebraMap _ _ (φ (MvPolynomial.pderiv i p)) := fun i p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r =>
      have hc : algebraMap (MvPolynomial σ₂ S) (Localization.Away f₂) (φ (MvPolynomial.C r)) =
          algebraMap S (Localization.Away f₂) r := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply S (MvPolynomial σ₂ S)]
      rw [hc, (δ_loc i).map_algebraMap, MvPolynomial.pderiv_C, map_zero, map_zero]
    | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X p j ih =>
      rw [map_mul, map_mul, (δ_loc i).leibniz, smul_eq_mul, smul_eq_mul, ih, hδ_X i j,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_add, map_mul,
        map_mul]
  have hψ_der : ∀ i z, ψ (locPderiv S f₁ i z) = δ_loc i (ψ z) := fun i z ↦ by
    let _ : MulAction (Localization.Away f₁) (Localization.Away f₂) :=
      MulAction.compHom _ ψ.toMonoidHom
    exact congrFun (IsLocalization.eq_of_leibniz (Submonoid.powers f₁)
      (δ₁ := fun w ↦ ψ (locPderiv S f₁ i w)) (δ₂ := fun w ↦ δ_loc i (ψ w))
      (fun _ _ ↦ by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
      (fun _ _ ↦ by rw [map_mul, (δ_loc i).leibniz, smul_eq_mul, smul_eq_mul]; rfl)
      (fun p ↦ by rw [locPderiv_algebraMap, hψ_alg, hψ_alg, hδ_poly])) z
  have hψ_log : ∀ i, ψ (logDeriv S σ₁ f₁ i) = δ_loc i (algebraMap _ _ f₂) *
      IsLocalization.mk' (Localization.Away f₂) 1 ⟨f₂, Submonoid.mem_powers f₂⟩ := fun i ↦ by
    let sf₁ : Submonoid.powers f₁ := ⟨f₁, Submonoid.mem_powers f₁⟩
    let sf₂ : Submonoid.powers f₂ := ⟨f₂, Submonoid.mem_powers f₂⟩
    apply (IsLocalization.map_units (Localization.Away f₂) sf₂).mul_right_inj.mp
    change algebraMap _ _ f₂ * ψ (logDeriv S σ₁ f₁ i) = algebraMap _ _ f₂ * _
    have hu_eq : (u : S) • (algebraMap _ _ f₂ * ψ (logDeriv S σ₁ f₁ i)) =
        (u : S) • (algebraMap _ _ f₂ * (δ_loc i (algebraMap _ _ f₂) *
          IsLocalization.mk' (Localization.Away f₂) 1 sf₂)) := by
      have h_rhs : algebraMap _ (Localization.Away f₂) f₂ *
          (δ_loc i (algebraMap _ _ f₂) * IsLocalization.mk' (Localization.Away f₂) 1 sf₂) =
          δ_loc i (algebraMap _ _ f₂) := by
        rw [mul_left_comm, (IsLocalization.mk'_spec' _ 1 sf₂).trans (map_one _), mul_one]
      calc (u : S) • (algebraMap _ _ f₂ * ψ (logDeriv S σ₁ f₁ i))
          = ψ (algebraMap _ _ f₁ * logDeriv S σ₁ f₁ i) := by
              rw [map_mul, hψ_alg, hφf, algebraMap_mvPoly_smul_away, smul_mul_assoc]
        _ = δ_loc i (algebraMap _ _ (φ f₁)) := by
              rw [logDeriv_def, IsLocalization.mk'_spec' _ _ sf₁, hψ_alg, hδ_poly]
        _ = _ := by rw [hφf, algebraMap_mvPoly_smul_away, (δ_loc i).map_smul, h_rhs]
    simpa only [smul_smul, Units.inv_mul, one_smul] using
      congrArg (fun z ↦ ((u⁻¹ : Sˣ) : S) • z) hu_eq
  let Φ : TwistedLoc S σ₁ s f₁ →+ TwistedLoc S σ₂ s f₂ :=
    { toFun := fun v ↦ ⟨ψ v.val⟩, map_zero' := TwistedLoc.ext (map_zero _),
      map_add' := fun v w ↦ TwistedLoc.ext (map_add _ v.val w.val) }
  refine ⟨Φ, fun Q v ↦ ?_, fun p ↦ TwistedLoc.ext (hψ_alg p)⟩
  induction Q using induction_on generalizing v with
  | halg r =>
    ext; change ψ ((algebraMap S _ r • v).val) = (Ψ (algebraMap S _ r) • Φ v).val
    rw [AlgHom.commutes, ← weyl_scalar_smul_eq, ← weyl_scalar_smul_eq, TwistedLoc.val_smul,
      TwistedLoc.val_smul, map_smul]; rfl
  | hX i =>
    ext; change ψ ((X S i • v).val) = (Ψ (X S i) • Φ v).val
    rw [hΨX, val_ofMvPolynomialX_smul_twistedLoc, val_X_smul_twistedLoc, map_mul, hψ_alg]; rfl
  | hD i =>
    ext; change ψ ((D S i • v).val) = (Ψ (D S i) • Φ v).val
    rw [hδ_conn i (Φ v), val_D_smul_twistedLoc, map_add, hψ_der, map_smul, map_mul, hψ_log]; rfl
  | hadd _ _ ih₁ ih₂ => rw [add_smul, map_add, ih₁, ih₂, map_add, add_smul]
  | hmul _ _ ih₁ ih₂ => rw [mul_smul, ih₁, ih₂, map_mul, mul_smul]

private lemma logDeriv_eq_pderiv_mul_inv {S σ : Type*} [CommRing S] (f : MvPolynomial σ S)
    (i : σ) : locPderiv S f i (algebraMap _ _ f) *
      IsLocalization.mk' (Localization.Away f) 1 ⟨f, Submonoid.mem_powers f⟩ =
        logDeriv S σ f i := by
  let sf : Submonoid.powers f := ⟨f, Submonoid.mem_powers f⟩
  apply (IsLocalization.map_units (Localization.Away f) sf).mul_right_inj.mp
  change algebraMap _ _ f * _ = algebraMap _ _ f * _
  rw [locPderiv_algebraMap, mul_left_comm, IsLocalization.mk'_spec' _ 1 sf, map_one, mul_one,
    logDeriv_def, IsLocalization.mk'_spec' _ _ sf]

private lemma localBernsteinSatoIdeal_le_of_polyIntertwiner {K σ₁ σ₂ : Type*} [Field K]
    {f₁ : MvPolynomial σ₁ K} {f₂ : MvPolynomial σ₂ K} {x₁ : σ₁ → K} {x₂ : σ₂ → K}
    (φ : MvPolynomial σ₁ K →ₐ[K] MvPolynomial σ₂ K)
    (hφ_eval : ∀ g, MvPolynomial.eval x₂ (φ g) = MvPolynomial.eval x₁ g)
    (φP : MvPolynomial σ₁ K[X] ≃ₐ[K[X]] MvPolynomial σ₂ K[X])
    (hφP : ∀ p : MvPolynomial σ₁ K,
      φP (MvPolynomial.map Polynomial.C p) = MvPolynomial.map Polynomial.C (φ p))
    (c : K) (hc : c ≠ 0) (hf : φ f₁ = c • f₂)
    (Ψ : WeylAlgebra K[X] σ₁ →ₐ[K[X]] WeylAlgebra K[X] σ₂)
    (hΨX : ∀ i, Ψ (X K[X] i) = ofMvPolynomialX K[X] σ₂ (φP (MvPolynomial.X i)))
    (δ_loc : σ₁ → Derivation K[X] (Localization.Away (MvPolynomial.map Polynomial.C f₂))
      (Localization.Away (MvPolynomial.map Polynomial.C f₂)))
    (hδ_X : ∀ i j, δ_loc i (algebraMap _ _ (φP (MvPolynomial.X j))) =
      algebraMap _ _ (φP (MvPolynomial.pderiv i (MvPolynomial.X j))))
    (hδ_conn : ∀ i (v : TwistedLoc K[X] σ₂ Polynomial.X (MvPolynomial.map Polynomial.C f₂)),
      (Ψ (D K[X] i) • v).val = δ_loc i v.val + (Polynomial.X : K[X]) •
        ((δ_loc i (algebraMap _ _ (MvPolynomial.map Polynomial.C f₂)) *
          IsLocalization.mk' (Localization.Away (MvPolynomial.map Polynomial.C f₂)) 1
            ⟨MvPolynomial.map Polynomial.C f₂, Submonoid.mem_powers _⟩) * v.val)) :
    localBernsteinSatoIdeal K σ₁ f₁ x₁ ≤ localBernsteinSatoIdeal K σ₂ f₂ x₂ := by
  let cu : K[X]ˣ := Units.map Polynomial.C.toMonoidHom (Units.mk0 c hc)
  have hfP : φP (MvPolynomial.map Polynomial.C f₁) =
      (cu : K[X]) • MvPolynomial.map Polynomial.C f₂ := by
    rw [hφP, hf, Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C]; rfl
  obtain ⟨Φ, hΦ_smul, hΦ_alg⟩ :=
    twisted_intertwine_of_polyEquiv (s := Polynomial.X) φP hfP Ψ hΨX δ_loc hδ_X hδ_conn
  rintro b hb; rcases mem_localBernsteinSatoIdeal_poly_iff.mp hb with ⟨g, hg, P₀, hP₀⟩
  refine mem_localBernsteinSatoIdeal_poly_iff.mpr
    ⟨φ g, by rwa [hφ_eval], (Polynomial.C c) • Ψ P₀, ?_⟩
  have h1 := congrArg Φ hP₀
  have hΦ_b : ∀ u, Φ (b • u) = b • Φ u := fun u ↦ by
    rw [weyl_scalar_smul_eq b, hΦ_smul, AlgHom.commutes, ← weyl_scalar_smul_eq]
  rw [hΦ_smul, hΦ_alg, hΦ_b, hΦ_alg, hφP g, hfP] at h1
  have hf_shift : (⟨algebraMap _ _ ((cu : K[X]) • MvPolynomial.map Polynomial.C f₂)⟩ :
      TwistedLoc K[X] σ₂ Polynomial.X (MvPolynomial.map Polynomial.C f₂)) =
      (Polynomial.C c) • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C f₂)⟩ := by
    ext; rw [TwistedLoc.val_smul, algebraMap_mvPoly_smul_away]; rfl
  rw [hf_shift, smul_comm (Ψ P₀) (Polynomial.C c), ← smul_assoc] at h1; exact h1

private lemma localBernsteinSatoIdeal_rename_le {K σ₁ σ₂ : Type*} [Field K] (e : σ₁ ≃ σ₂)
    (q : MvPolynomial σ₁ K) (y : σ₂ → K) :
    localBernsteinSatoIdeal K σ₁ q (y ∘ e) ≤
      localBernsteinSatoIdeal K σ₂ (MvPolynomial.rename e q) y :=
  localBernsteinSatoIdeal_le_of_polyIntertwiner (MvPolynomial.rename e)
    (fun g ↦ MvPolynomial.eval_rename e y g) (MvPolynomial.renameEquiv K[X] e)
    (fun p ↦ (MvPolynomial.map_rename Polynomial.C e p).symm) 1 one_ne_zero (one_smul _ _).symm
    (lift K[X] ⟨(fun i ↦ X K[X] (e i), fun i ↦ D K[X] (e i)),
      ⟨fun i j ↦ X_mul_X (e i) (e j), fun i j ↦ D_mul_D (e i) (e j),
       fun _ _ hij ↦ D_mul_X_of_ne (e.injective.ne hij), fun i ↦ D_mul_X_self (e i)⟩⟩)
    (fun i ↦ by rw [lift_X]; simp [ofMvPolynomialX_X]) (fun i ↦ locPderiv K[X] _ (e i))
    (fun i j ↦ by
      classical
      change locPderiv _ _ (e i) (algebraMap _ _ (MvPolynomial.rename e (MvPolynomial.X j))) = _
      rw [MvPolynomial.rename_X, locPderiv_algebraMap, MvPolynomial.pderiv_X,
        MvPolynomial.pderiv_X]; by_cases hij : j = i <;> simp [hij, e.injective.ne])
    (fun i v ↦ by rw [lift_D, val_D_smul_twistedLoc, logDeriv_eq_pderiv_mul_inv])

/-- Reindexing invariance of the local Bernstein–Sato ideal under any coordinate equivalence
`e : σ₁ ≃ σ₂`. -/
theorem localBernsteinSatoIdeal_rename {K σ₁ σ₂ : Type*} [Field K] (e : σ₁ ≃ σ₂)
    (f : MvPolynomial σ₁ K) (x : σ₂ → K) :
    localBernsteinSatoIdeal K σ₂ (MvPolynomial.rename e f) x =
      localBernsteinSatoIdeal K σ₁ f (x ∘ e) := by
  refine le_antisymm ?_ (localBernsteinSatoIdeal_rename_le e f x)
  have hback := localBernsteinSatoIdeal_rename_le e.symm (MvPolynomial.rename e f) (x ∘ e)
  rwa [show MvPolynomial.rename e.symm (MvPolynomial.rename e f) = f by
    rw [MvPolynomial.rename_rename]; simp, show (x ∘ e) ∘ e.symm = x by ext; simp] at hback

/-- Reindexing invariance of the local Bernstein–Sato polynomial under any coordinate equivalence
`e : σ₁ ≃ σ₂`. -/
theorem localBernsteinSatoPolynomial_rename {K σ₁ σ₂ : Type*} [Field K] (e : σ₁ ≃ σ₂)
    (f : MvPolynomial σ₁ K) (x : σ₂ → K) :
    localBernsteinSatoPolynomial K σ₂ (MvPolynomial.rename e f) x =
      localBernsteinSatoPolynomial K σ₁ f (x ∘ e) := by
  rw [localBernsteinSatoPolynomial_def, localBernsteinSatoPolynomial_def,
    localBernsteinSatoIdeal_rename]

/-- Nonzero scalar invariance of the local Bernstein–Sato ideal. -/
theorem localBernsteinSatoIdeal_smul {K σ : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (f : MvPolynomial σ K) (x : σ → K) :
    localBernsteinSatoIdeal K σ (c • f) x = localBernsteinSatoIdeal K σ f x := by
  have hle : ∀ (d : K), d ≠ 0 → ∀ (q : MvPolynomial σ K),
      localBernsteinSatoIdeal K σ q x ≤ localBernsteinSatoIdeal K σ (d • q) x := fun d hd q ↦
    localBernsteinSatoIdeal_le_of_polyIntertwiner (AlgHom.id K _) (fun _ ↦ rfl) AlgEquiv.refl
      (fun _ ↦ rfl) d⁻¹ (inv_ne_zero hd) (inv_smul_smul₀ hd q).symm (AlgHom.id K[X] _)
      (fun i ↦ by simp [ofMvPolynomialX_X]) (fun i ↦ locPderiv K[X] _ i)
      (fun i j ↦ locPderiv_algebraMap _ _ i (MvPolynomial.X j))
      (fun i v ↦ by rw [AlgHom.id_apply, val_D_smul_twistedLoc, logDeriv_eq_pderiv_mul_inv])
  exact le_antisymm
    (by simpa [inv_smul_smul₀ hc] using hle c⁻¹ (inv_ne_zero hc) (c • f)) (hle c hc f)

/-- Nonzero scalar invariance of the local Bernstein–Sato polynomial. -/
theorem localBernsteinSatoPolynomial_smul {K σ : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (f : MvPolynomial σ K) (x : σ → K) :
    localBernsteinSatoPolynomial K σ (c • f) x = localBernsteinSatoPolynomial K σ f x := by
  rw [localBernsteinSatoPolynomial_def, localBernsteinSatoPolynomial_def,
    localBernsteinSatoIdeal_smul hc]

/-- Translation algebra endomorphism `X_i ↦ X_i + C (a i)` on `MvPolynomial σ R`. -/
noncomputable def translatePolyAlgHom {R σ : Type*} [CommRing R] (a : σ → R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i))

/-- Definitional expansion of `WeylAlgebra.translatePolyAlgHom`. -/
theorem translatePolyAlgHom_def {R σ : Type*} [CommRing R] (a : σ → R) :
    translatePolyAlgHom a =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)) := by rfl

/-- Evaluation of `translatePolyAlgHom a` on a coordinate variable `MvPolynomial.X i`. -/
@[simp, grind =] theorem translatePolyAlgHom_X {R σ : Type*} [CommRing R] (a : σ → R) (i : σ) :
    translatePolyAlgHom a (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (a i) :=
  MvPolynomial.aeval_X _ i

/-- Point evaluation of `translatePolyAlgHom a p` at `x` equals evaluation of `p` at `x + a`. -/
@[simp, grind =] theorem eval_translatePolyAlgHom {R σ : Type*} [CommRing R] (a x : σ → R)
    (p : MvPolynomial σ R) :
    MvPolynomial.eval x (translatePolyAlgHom a p) = MvPolynomial.eval (x + a) p :=
  AlgHom.congr_fun (show (MvPolynomial.aeval x).comp (translatePolyAlgHom a) =
    MvPolynomial.aeval (x + a) from MvPolynomial.algHom_ext fun _ ↦ by simp) p

private lemma map_C_aeval {K σ : Type*} [Field K] (φ : σ → MvPolynomial σ K)
    (ψ : σ → MvPolynomial σ K[X]) (h : ∀ i, ψ i = MvPolynomial.map Polynomial.C (φ i))
    (p : MvPolynomial σ K) :
    MvPolynomial.aeval ψ (MvPolynomial.map Polynomial.C p) =
      MvPolynomial.map Polynomial.C (MvPolynomial.aeval φ p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X _ _ ih =>
    rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, h, ih]

/-- Translation invariance of the local Bernstein–Sato ideal. -/
theorem localBernsteinSatoIdeal_translate {K σ : Type*} [Field K] (a : σ → K)
    (f : MvPolynomial σ K) (x : σ → K) :
    localBernsteinSatoIdeal K σ (translatePolyAlgHom a f) x =
      localBernsteinSatoIdeal K σ f (x + a) := by
  have hle : ∀ (b : σ → K) (q : MvPolynomial σ K) (y : σ → K),
      localBernsteinSatoIdeal K σ q (y + b) ≤
        localBernsteinSatoIdeal K σ (translatePolyAlgHom b q) y := fun b q y ↦
    localBernsteinSatoIdeal_le_of_polyIntertwiner (translatePolyAlgHom b)
      (fun g ↦ eval_translatePolyAlgHom b y g)
      (AlgEquiv.ofAlgHom (translatePolyAlgHom fun i ↦ Polynomial.C (b i))
        (translatePolyAlgHom fun i ↦ -Polynomial.C (b i))
        (MvPolynomial.algHom_ext fun i ↦ by simp [add_assoc])
        (MvPolynomial.algHom_ext fun i ↦ by simp [add_assoc]))
      (fun p ↦ map_C_aeval _ _ (fun i ↦ by simp) p)
      1 one_ne_zero (one_smul _ _).symm
      (lift K[X] ⟨(fun i ↦ X K[X] i + algebraMap K[X] _ (Polynomial.C (b i)), D K[X]),
        ⟨fun i j ↦ by
           simp_rw [← ofMvPolynomialX_X, ← ofMvPolynomialX_C, ← map_add, ← map_mul, mul_comm],
         fun i j ↦ D_mul_D i j,
         fun _ _ hij ↦ by rw [mul_add, add_mul, D_mul_X_of_ne hij, Algebra.commutes],
         fun i ↦ by rw [mul_add, add_mul, D_mul_X_self i, Algebra.commutes]; abel⟩⟩)
      (fun i ↦ by rw [lift_X]; change _ = ofMvPolynomialX _ _ (translatePolyAlgHom _ _)
                  rw [translatePolyAlgHom_X, map_add, ofMvPolynomialX_X, ofMvPolynomialX_C])
      (fun i ↦ locPderiv K[X] _ i)
      (fun i j ↦ by
        classical
        change locPderiv _ _ i (algebraMap _ _ (translatePolyAlgHom _ (MvPolynomial.X j))) = _
        rw [translatePolyAlgHom_X, locPderiv_algebraMap, map_add, MvPolynomial.pderiv_C, add_zero,
          MvPolynomial.pderiv_X]; by_cases hij : j = i <;> simp [hij])
      (fun i v ↦ by rw [lift_D, val_D_smul_twistedLoc, logDeriv_eq_pderiv_mul_inv])
  refine le_antisymm ?_ (hle a f x)
  have hback := hle (-a) (translatePolyAlgHom a f) (x + a)
  have hf : translatePolyAlgHom (-a) (translatePolyAlgHom a f) = f := AlgHom.congr_fun
    (show (translatePolyAlgHom (-a)).comp (translatePolyAlgHom a) = AlgHom.id K _ from
      MvPolynomial.algHom_ext fun _ ↦ by simp [add_assoc]) f
  rwa [hf, show (x + a) + (-a) = x by ext; simp] at hback

/-- Translation invariance of the local Bernstein–Sato polynomial. -/
theorem localBernsteinSatoPolynomial_translate {K σ : Type*} [Field K] (a : σ → K)
    (f : MvPolynomial σ K) (x : σ → K) :
    localBernsteinSatoPolynomial K σ (translatePolyAlgHom a f) x =
      localBernsteinSatoPolynomial K σ f (x + a) := by
  rw [localBernsteinSatoPolynomial_def, localBernsteinSatoPolynomial_def,
    localBernsteinSatoIdeal_translate]

/-- Linear coordinate change algebra endomorphism `X_i ↦ ∑ j, M i j • X_j` on `MvPolynomial σ R`. -/
noncomputable def linCoordAlgHom {R σ : Type*} [CommSemiring R] [Fintype σ] (M : Matrix σ σ R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (fun i ↦ ∑ j : σ, M i j • MvPolynomial.X j)

/-- Definitional expansion of `WeylAlgebra.linCoordAlgHom`. -/
theorem linCoordAlgHom_def {R σ : Type*} [CommSemiring R] [Fintype σ] (M : Matrix σ σ R) :
    linCoordAlgHom M = MvPolynomial.aeval (fun i ↦ ∑ j : σ, M i j • MvPolynomial.X j) := by rfl

/-- Evaluation of `linCoordAlgHom M` on a coordinate variable `MvPolynomial.X i`. -/
@[simp, grind =] theorem linCoordAlgHom_X {R σ : Type*} [CommSemiring R] [Fintype σ]
    (M : Matrix σ σ R) (i : σ) :
    linCoordAlgHom M (MvPolynomial.X i) = ∑ j : σ, M i j • MvPolynomial.X j :=
  MvPolynomial.aeval_X _ i

/-- Point evaluation of `linCoordAlgHom M p` at `x` equals evaluation of `p` at `M *ᵥ x`. -/
@[simp, grind =] theorem eval_linCoordAlgHom {R σ : Type*} [CommSemiring R] [Fintype σ]
    (M : Matrix σ σ R) (x : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval x (linCoordAlgHom M p) = MvPolynomial.eval (M.mulVec x) p :=
  AlgHom.congr_fun (show (MvPolynomial.aeval x).comp (linCoordAlgHom M) =
    MvPolynomial.aeval (M.mulVec x) from MvPolynomial.algHom_ext fun _ ↦ by
      simp [Matrix.mulVec, dotProduct, Algebra.smul_def]) p

private lemma linCoordAlgHom_mul {R σ : Type*} [CommSemiring R] [Fintype σ] (A B : Matrix σ σ R) :
    (linCoordAlgHom B).comp (linCoordAlgHom A) = linCoordAlgHom (A * B) :=
  MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.coe_comp, Function.comp_apply, linCoordAlgHom_X, map_sum, map_smul,
      Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]; rw [Finset.sum_comm]

private lemma linCoordAlgHom_one {R σ : Type*} [CommSemiring R] [Fintype σ] [DecidableEq σ] :
    linCoordAlgHom (1 : Matrix σ σ R) = AlgHom.id R (MvPolynomial σ R) :=
  MvPolynomial.algHom_ext fun i ↦ by simp [Matrix.one_apply]

/-- Invertible linear coordinate change invariance of the local Bernstein–Sato ideal. -/
theorem localBernsteinSatoIdeal_linCoord {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ K) (hM : IsUnit M.det) (f : MvPolynomial σ K) (x : σ → K) :
    localBernsteinSatoIdeal K σ (linCoordAlgHom M f) x =
      localBernsteinSatoIdeal K σ f (M.mulVec x) := by
  have hle : ∀ (A : Matrix σ σ K), IsUnit A.det → ∀ (q : MvPolynomial σ K) (y : σ → K),
      localBernsteinSatoIdeal K σ q (A.mulVec y) ≤
        localBernsteinSatoIdeal K σ (linCoordAlgHom A q) y := fun A hA q y ↦ by
    let MP := A.map Polynomial.C; let NP := A⁻¹.map Polynomial.C
    have hMN : MP * NP = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hA, Matrix.map_one _ (map_zero _) (map_one _)]
    have hNM : NP * MP = 1 := by
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul A hA, Matrix.map_one _ (map_zero _) (map_one _)]
    have hcomm : ∀ (g : σ → WeylAlgebra K[X] σ) (B : Matrix σ σ K[X]),
        (∀ a b, g a * g b = g b * g a) → ∀ i j,
        (∑ a, B i a • g a) * (∑ b, B j b • g b) = (∑ b, B j b • g b) * (∑ a, B i a • g a) :=
      fun g B hg i j ↦ by
        simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ by rw [smul_comm, hg b a]
    have hDX : ∀ i j : σ, (∑ a, NP a i • D K[X] a) * (∑ b, MP j b • X K[X] b) =
        (∑ b, MP j b • X K[X] b) * (∑ a, NP a i • D K[X] a) +
          ((MP * NP) j i) • (1 : WeylAlgebra K[X] σ) := fun i j ↦ by
      have hsp : ∀ a b : σ, D K[X] a * X K[X] b = X K[X] b * D K[X] a + if a = b then 1 else 0 :=
        fun a b ↦ by by_cases hab : a = b; · subst hab; simp [D_mul_X_self]
                     · simp [hab, D_mul_X_of_ne hab]
      simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hsp, smul_add,
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
      · rw [Matrix.mul_apply, Finset.sum_smul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Ne.symm hba])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp [smul_smul, mul_comm]
    let Ψ : WeylAlgebra K[X] σ →ₐ[K[X]] WeylAlgebra K[X] σ :=
      lift K[X] ⟨(fun i ↦ ∑ j, MP i j • X K[X] j, fun i ↦ ∑ j, NP j i • D K[X] j),
        ⟨hcomm (X K[X]) MP X_mul_X, hcomm (D K[X]) NPᵀ D_mul_D,
         fun i j hij ↦ by rw [hDX i j, hMN, Matrix.one_apply_ne (Ne.symm hij), zero_smul, add_zero],
         fun i ↦ by rw [hDX i i, hMN, Matrix.one_apply_eq, one_smul]⟩⟩
    have hsum_der : ∀ (t : Finset σ) (i : σ) (z : Localization.Away (MvPolynomial.map Polynomial.C
        (linCoordAlgHom A q))), (∑ j ∈ t, NP j i • locPderiv K[X] _ j) z =
          ∑ j ∈ t, NP j i • locPderiv K[X] _ j z := fun t i z ↦ by
      induction t using Finset.cons_induction <;> simp
    exact localBernsteinSatoIdeal_le_of_polyIntertwiner (linCoordAlgHom A)
      (fun g ↦ eval_linCoordAlgHom A y g)
      (AlgEquiv.ofAlgHom (linCoordAlgHom MP) (linCoordAlgHom NP)
        (by rw [linCoordAlgHom_mul, hNM, linCoordAlgHom_one])
        (by rw [linCoordAlgHom_mul, hMN, linCoordAlgHom_one]))
      (fun p ↦ map_C_aeval _ _
        (fun i ↦ by simp [MP, Algebra.smul_def, MvPolynomial.algebraMap_eq]) p)
      1 one_ne_zero (one_smul _ _).symm Ψ
      (fun i ↦ by dsimp only [Ψ]; rw [lift_X]; change _ = ofMvPolynomialX _ _ (linCoordAlgHom MP _)
                  rw [linCoordAlgHom_X, map_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, ofMvPolynomialX_X])
      (fun i ↦ ∑ j : σ, NP j i • locPderiv K[X] _ j)
      (fun i k ↦ by
        change (∑ j : σ, NP j i • locPderiv K[X] _ j) (algebraMap _ _ (linCoordAlgHom MP _)) = _
        rw [hsum_der, linCoordAlgHom_X]
        have hterm : ∀ j : σ, NP j i • locPderiv K[X] (MvPolynomial.map Polynomial.C
            (linCoordAlgHom A q)) j (algebraMap _ _ (∑ l, MP k l • MvPolynomial.X l)) =
            (MP k j * NP j i) • (1 : Localization.Away _) := fun j ↦ by
          rw [locPderiv_algebraMap, map_sum, Finset.sum_eq_single j
            (fun l _ hlj ↦ by rw [(MvPolynomial.pderiv j).map_smul, MvPolynomial.pderiv_X_of_ne hlj,
              smul_zero]) (fun hj ↦ absurd (Finset.mem_univ j) hj),
            (MvPolynomial.pderiv j).map_smul, MvPolynomial.pderiv_X_self,
            algebraMap_mvPoly_smul_away, map_one, smul_smul, mul_comm]
        simp_rw [hterm, ← Finset.sum_smul, ← Matrix.mul_apply, hMN, MvPolynomial.pderiv_X]
        by_cases hki : k = i; · subst hki; simp [Matrix.one_apply_eq]
        · simp [hki, Matrix.one_apply_ne hki])
      (fun i v ↦ by
        dsimp only [Ψ]; rw [lift_D, Finset.sum_smul, val_sum_twistedLoc, hsum_der, hsum_der,
          Finset.sum_mul, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_assoc, TwistedLoc.val_smul, val_D_smul_twistedLoc, smul_add, smul_mul_assoc,
          smul_mul_assoc, smul_comm (NP j i) Polynomial.X, ← logDeriv_eq_pderiv_mul_inv])
  refine le_antisymm ?_ (hle M hM f x)
  have hMinv : IsUnit M⁻¹.det := Matrix.det_nonsing_inv M ▸ hM.ringInverse
  have hback := hle M⁻¹ hMinv (linCoordAlgHom M f) (M.mulVec x)
  have hf : linCoordAlgHom M⁻¹ (linCoordAlgHom M f) = f := by
    change ((linCoordAlgHom M⁻¹).comp (linCoordAlgHom M)) f = f
    rw [linCoordAlgHom_mul, Matrix.mul_nonsing_inv M hM, linCoordAlgHom_one, AlgHom.id_apply]
  rwa [hf, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec] at hback

/-- Invertible linear coordinate change invariance of the local Bernstein–Sato polynomial. -/
theorem localBernsteinSatoPolynomial_linCoord {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ K) (hM : IsUnit M.det) (f : MvPolynomial σ K) (x : σ → K) :
    localBernsteinSatoPolynomial K σ (linCoordAlgHom M f) x =
      localBernsteinSatoPolynomial K σ f (M.mulVec x) := by
  rw [localBernsteinSatoPolynomial_def, localBernsteinSatoPolynomial_def,
    localBernsteinSatoIdeal_linCoord M hM]

end CoordinateSymmetries

section HomogeneousOrigin

private noncomputable def scalePolyAlgHom {R σ : Type*} [CommRing R] (c : R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R := MvPolynomial.aeval (fun i ↦ c • MvPolynomial.X i)

private lemma scalePolyAlgHom_of_isHomogeneous {R σ : Type*} [CommRing R] (c : R) {e : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous e) : scalePolyAlgHom c p = c ^ e • p := by
  rw [p.as_sum, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : (m.support.sum fun i ↦ m i) = e := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
  have hprod : (∏ i ∈ m.support, scalePolyAlgHom c (MvPolynomial.X i ^ m i)) =
      c ^ (m.support.sum fun i ↦ m i) •
        ∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial σ R) ^ m i := by
    simp_rw [map_pow, scalePolyAlgHom, MvPolynomial.aeval_X, Algebra.smul_def, mul_pow,
      Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, hdeg, mul_smul_comm]

/-- **Origin theorem for homogeneous polynomials**: over a characteristic-zero field `K`, for any
homogeneous polynomial `f : MvPolynomial σ K` of degree `d`, the local Bernstein–Sato ideal at `0`
coincides with the global Bernstein–Sato ideal. -/
theorem localBernsteinSatoIdeal_zero_of_isHomogeneous {K σ : Type*} [Field K] [CharZero K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) :
    localBernsteinSatoIdeal K σ f 0 = bernsteinSatoIdeal K σ f := by
  refine le_antisymm ?_ (bernsteinSatoIdeal_le_localBernsteinSatoIdeal K σ f 0)
  intro b hb; rcases mem_localBernsteinSatoIdeal_poly_iff.mp hb with ⟨g, hg0, P₀, hP₀⟩
  let scaleWeyl (c : K[X]ˣ) : WeylAlgebra K[X] σ →ₐ[K[X]] WeylAlgebra K[X] σ :=
    lift K[X] ⟨(fun i ↦ (c : K[X]) • X K[X] i, fun i ↦ ((c⁻¹ : K[X]ˣ) : K[X]) • D K[X] i),
      ⟨fun i j ↦ by
         rw [smul_mul_assoc, mul_smul_comm, X_mul_X i j, smul_mul_assoc, mul_smul_comm],
       fun i j ↦ by
         rw [smul_mul_assoc, mul_smul_comm, D_mul_D i j, smul_mul_assoc, mul_smul_comm],
       fun _ _ hij ↦ by rw [smul_mul_assoc, mul_smul_comm, D_mul_X_of_ne hij, smul_mul_assoc,
                          mul_smul_comm, smul_comm],
       fun i ↦ by
         rw [smul_mul_assoc, mul_smul_comm, D_mul_X_self i, smul_add, smul_add, smul_smul,
           Units.inv_mul, one_smul, mul_smul_comm, smul_mul_assoc, smul_smul, Units.inv_mul,
           smul_smul, Units.inv_mul, one_smul, one_smul]⟩⟩
  let fP := MvPolynomial.map Polynomial.C f
  have hscale : ∀ c : Kˣ, ((Polynomial.C ((c : K) ^ d)) •
      scaleWeyl (Units.map Polynomial.C.toMonoidHom c) P₀) •
        (⟨algebraMap _ _ fP⟩ : TwistedLoc K[X] σ Polynomial.X fP) =
      b • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C
        (∑ k ∈ Finset.range (g.totalDegree + 1),
          (c : K) ^ k • MvPolynomial.homogeneousComponent k g))⟩ := fun c ↦ by
    let cP : K[X]ˣ := Units.map Polynomial.C.toMonoidHom c
    let φP : MvPolynomial σ K[X] ≃ₐ[K[X]] MvPolynomial σ K[X] :=
      AlgEquiv.ofAlgHom (scalePolyAlgHom (cP : K[X])) (scalePolyAlgHom ((cP⁻¹ : K[X]ˣ) : K[X]))
        (MvPolynomial.algHom_ext fun i ↦ by simp [scalePolyAlgHom, smul_smul])
        (MvPolynomial.algHom_ext fun i ↦ by simp [scalePolyAlgHom, smul_smul])
    have hf2 : φP fP = ((cP ^ d : K[X]ˣ) : K[X]) • fP :=
      (Units.val_pow_eq_pow_val cP d).symm ▸ scalePolyAlgHom_of_isHomogeneous (cP : K[X]) (hf.map _)
    obtain ⟨Φ, hΦ_smul, hΦ_alg⟩ := twisted_intertwine_of_polyEquiv (s := Polynomial.X)
      φP hf2 (scaleWeyl cP)
      (fun i ↦ by dsimp only [scaleWeyl, φP]; rw [lift_X]
                  change _ = ofMvPolynomialX _ _ (scalePolyAlgHom _ _)
                  rw [scalePolyAlgHom, MvPolynomial.aeval_X, map_smul, ofMvPolynomialX_X])
      (fun i ↦ ((cP⁻¹ : K[X]ˣ) : K[X]) • locPderiv K[X] fP i)
      (fun i j ↦ by
        classical
        have hφX : φP (MvPolynomial.X j) = (cP : K[X]) • MvPolynomial.X j :=
          MvPolynomial.aeval_X _ j
        rw [hφX, smul_apply, locPderiv_algebraMap, (MvPolynomial.pderiv i).map_smul,
          algebraMap_mvPoly_smul_away, smul_smul, Units.inv_mul, one_smul, MvPolynomial.pderiv_X]
        by_cases hij : j = i <;> simp [hij])
      (fun i v ↦ by
        dsimp only [scaleWeyl]; rw [lift_D, smul_apply, smul_apply, smul_assoc,
          TwistedLoc.val_smul, val_D_smul_twistedLoc, smul_add,
          smul_comm ((cP⁻¹ : K[X]ˣ) : K[X]) Polynomial.X, ← logDeriv_eq_pderiv_mul_inv,
          smul_mul_assoc, smul_mul_assoc])
    have h1 := congrArg Φ hP₀
    have hΦ_b : ∀ u, Φ (b • u) = b • Φ u := fun u ↦ by
      rw [weyl_scalar_smul_eq b, hΦ_smul, AlgHom.commutes, ← weyl_scalar_smul_eq]
    rw [hΦ_smul, hΦ_alg, hΦ_b, hΦ_alg] at h1
    have hshift : (⟨algebraMap _ _ (φP fP)⟩ : TwistedLoc K[X] σ Polynomial.X fP) =
        (Polynomial.C ((c : K) ^ d)) • ⟨algebraMap _ _ fP⟩ := by
      rw [hf2]; ext; rw [TwistedLoc.val_smul, algebraMap_mvPoly_smul_away]
      change (Polynomial.C (c : K) ^ d) • _ = Polynomial.C ((c : K) ^ d) • _; rw [← map_pow]
    have hmap : MvPolynomial.map Polynomial.C (scalePolyAlgHom (c : K) g) =
        scalePolyAlgHom (Polynomial.C (c : K)) (MvPolynomial.map Polynomial.C g) :=
      (map_C_aeval _ _ (fun i ↦ by simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]) g).symm
    have hg_eq : (φP (MvPolynomial.map Polynomial.C g) : MvPolynomial σ K[X]) =
        MvPolynomial.map Polynomial.C (∑ k ∈ Finset.range (g.totalDegree + 1),
          (c : K) ^ k • MvPolynomial.homogeneousComponent k g) := by
      change scalePolyAlgHom (Polynomial.C (c : K)) (MvPolynomial.map Polynomial.C g) = _
      rw [← hmap]; congr 1; conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g]
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦
        scalePolyAlgHom_of_isHomogeneous _ (MvPolynomial.homogeneousComponent_isHomogeneous k g)
    rw [hshift, smul_comm (scaleWeyl cP P₀), ← smul_assoc, hg_eq] at h1; exact h1
  let M := g.totalDegree; let v : Fin (M + 1) → K := fun j ↦ ((j.1 + 1 : ℕ) : K)
  let V := Matrix.vandermonde v
  have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr <| Matrix.det_vandermonde_ne_zero_iff.mpr
    fun _ _ h ↦ Fin.ext (Nat.succ.inj (Nat.cast_injective h))
  let w : Fin (M + 1) → K := fun j ↦ V⁻¹ 0 j
  have hw_orth : ∀ k : Fin (M + 1),
      ∑ j : Fin (M + 1), w j * (v j) ^ k.1 = if k.1 = 0 then 1 else 0 := fun k ↦ by
    have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul V hV_unit) 0) k
    rw [Matrix.mul_apply] at hmul
    refine (Finset.sum_congr rfl fun j _ ↦ by
      change V⁻¹ 0 j * (v j) ^ k.1 = V⁻¹ 0 j * Matrix.vandermonde v j k
      rw [Matrix.vandermonde_apply]).trans hmul |>.trans ?_
    by_cases hk : k.1 = 0
    · have hk0 : k = 0 := Fin.ext hk; subst hk0; simp
    · simp [hk, Matrix.one_apply_ne fun h : (0 : Fin (M + 1)) = k ↦ hk (congrArg Fin.val h).symm]
  let cu : Fin (M + 1) → Kˣ := fun j ↦
    Units.mk0 (v j) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.1))
  let P_comb : WeylAlgebra K[X] σ := ∑ j : Fin (M + 1), (Polynomial.C (w j * (v j) ^ d)) •
    scaleWeyl (Units.map Polynomial.C.toMonoidHom (cu j)) P₀
  have hcomb : P_comb • (⟨algebraMap _ _ fP⟩ : TwistedLoc K[X] σ Polynomial.X fP) =
      b • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C
        (MvPolynomial.C (MvPolynomial.eval 0 g) : MvPolynomial σ K))⟩ := by
    have hstep : ∀ j : Fin (M + 1),
        ((Polynomial.C (w j * (v j) ^ d)) •
          scaleWeyl (Units.map Polynomial.C.toMonoidHom (cu j)) P₀) •
            (⟨algebraMap _ _ fP⟩ : TwistedLoc K[X] σ Polynomial.X fP) =
        b • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C (w j •
          ∑ k ∈ Finset.range (M + 1), (v j) ^ k • MvPolynomial.homogeneousComponent k g))⟩ :=
      fun j ↦ by
        rw [show Polynomial.C (w j * (v j) ^ d) = Polynomial.C (w j) * Polynomial.C ((cu j : K) ^ d)
          from map_mul Polynomial.C _ _, mul_smul, smul_assoc (Polynomial.C (w j)), hscale (cu j),
          smul_comm (Polynomial.C (w j)) b]
        congr 1; ext; rw [TwistedLoc.val_smul, ← algebraMap_mvPoly_smul_away]; congr 1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
          MvPolynomial.algebraMap_eq, MvPolynomial.map_C]; rfl
    rw [Finset.sum_smul]; simp_rw [hstep, ← Finset.smul_sum]; congr 1; ext
    rw [val_sum_twistedLoc, ← map_sum, ← map_sum]; congr 2
    simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
    simp_rw [← Finset.sum_smul, hw_orth]
    rw [Finset.sum_eq_single (0 : Fin (M + 1))
      (fun k _ hk0 ↦ by have hk : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h); simp [hk])
      (fun h0 ↦ absurd (Finset.mem_univ 0) h0)]
    simp only [Fin.val_zero, ↓reduceIte, one_smul, MvPolynomial.homogeneousComponent_zero,
      MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  let Q₀ : WeylAlgebra K[X] σ := (Polynomial.C (MvPolynomial.eval 0 g)⁻¹) • P_comb
  refine (mem_bernsteinSatoIdeal_iff (K := K) (σ := σ)).mpr ⟨polyToRatFuncWeylAlgHom K σ Q₀,
    (mem_parametricSubalgebra_iff K σ).mpr ⟨Q₀, rfl⟩, ?_⟩
  have hQ₀ : Q₀ • (⟨algebraMap _ _ fP⟩ : TwistedLoc K[X] σ Polynomial.X fP) =
      b • ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C (1 : MvPolynomial σ K))⟩ := by
    rw [show Q₀ = _ from rfl, smul_assoc, hcomb, smul_comm _ b]; congr 1; ext
    rw [TwistedLoc.val_smul, ← algebraMap_mvPoly_smul_away]; congr 1
    rw [MvPolynomial.map_C, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_mul, ← map_mul,
      inv_mul_cancel₀ hg0, map_one, map_one, map_one]
  have h1 := congrArg (polyTwistedToParametricLocal f) hQ₀
  have hsc : ∀ u : TwistedLoc K[X] σ Polynomial.X fP,
      polyTwistedToParametricLocal f (b • u) =
        algebraMap K[X] (RatFunc K) b • polyTwistedToParametricLocal f u := fun u ↦ by
    rw [weyl_scalar_smul_eq b, polyTwistedToParametricLocal_weylSMul, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K[X] (RatFunc K) _, ← weyl_scalar_smul_eq]
  rw [polyTwistedToParametricLocal_weylSMul, polyTwistedToParametricLocal_algebraMap, hsc,
    polyTwistedToParametricLocal_algebraMap, ← fsShiftGen_def, map_one] at h1
  rwa [show (⟨algebraMap (MvPolynomial σ (RatFunc K)) _ 1⟩ : ParametricFsModule K σ f) =
    fsGen K σ f by ext; rw [val_fsGen, map_one]] at h1

/-- **Origin theorem for homogeneous polynomials** (polynomial form): over a characteristic-zero
field `K`, the local Bernstein–Sato polynomial at `0` of any homogeneous polynomial `f` equals its
global Bernstein–Sato polynomial. -/
theorem localBernsteinSatoPolynomial_zero_of_isHomogeneous {K σ : Type*} [Field K] [CharZero K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) :
    localBernsteinSatoPolynomial K σ f 0 = bernsteinSatoPolynomial K σ f := by
  rw [localBernsteinSatoPolynomial_def, bernsteinSatoPolynomial_def,
    localBernsteinSatoIdeal_zero_of_isHomogeneous hf]

end HomogeneousOrigin

end WeylAlgebra
