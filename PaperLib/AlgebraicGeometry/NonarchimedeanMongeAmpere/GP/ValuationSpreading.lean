module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ProperModel
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Valuation Subring Localization and Subalgebra Spreading Primitives

Algebraic and affine-scheme primitives used to spread out an integral separated finite-type
variety over a nontrivially normed ultrametric field `K` to a Noetherian subring `R₀ ⊆ K°`:

1. Pseudo-uniformizers `π ∈ K°`, the localization `K = K°[1/π]`, and constructing finitely
   generated (hence Noetherian) subrings `R₀ ⊆ K°` with `R₁ = R₀[1/π] ⊆ K` containing any
   prescribed finite set `C ⊆ K`, fitting into a Cartesian square of spectra.
2. Open-immersion and base-change criteria for `R₁`-subalgebras of the function field `K(X)`.
3. Separated-scheme overlap identification `Γ(X, U ⊓ V) = Γ(X, U) ⊔ Γ(X, V)` inside `K(X)`.

## Main results

- `AlgebraicGeometry.exists_pseudoUniformizer_gp`
- `AlgebraicGeometry.isLocalization_away_valuationSubring`
- `AlgebraicGeometry.gp_isOpenImmersion_specValuationSubringMap`
- `AlgebraicGeometry.exists_noetherianSubring_of_finset`
- `AlgebraicGeometry.isOpenImmersion_specMap_subalgebra`
- `AlgebraicGeometry.bijective_baseChange_subalgebra`
- `AlgebraicGeometry.subalgebra_inf_eq_sup`
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry

/-! ### Part 1: Pseudo-uniformizer, Localization, and Noetherian Subrings of `K°` -/

section PseudoUniformizer

/-- Every nontrivially normed ultrametric field `K` admits a pseudo-uniformizer `π ∈ K°`, i.e.,
a nonzero element of `K°` with `‖(π : K)‖ < 1`. -/
theorem exists_pseudoUniformizer_gp (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] :
    ∃ π : NormedField.valuationSubring K, (π : K) ≠ 0 ∧ ‖(π : K)‖ < 1 := by
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
  have ha0 : 0 < ‖a‖ := zero_lt_one.trans ha
  have hlt : ‖a⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ ha
  refine ⟨⟨a⁻¹, hlt.le⟩, inv_ne_zero (norm_pos_iff.mp ha0), hlt⟩

/-- For any pseudo-uniformizer `π ∈ K°`, `K` is the localization of `K°` away from `π`. -/
theorem isLocalization_away_valuationSubring {K : Type u} [NormedField K] [IsUltrametricDist K]
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    IsLocalization.Away π K where
  map_units := by
    rintro ⟨_, n, rfl⟩
    change IsUnit ((π : K) ^ n)
    exact (pow_ne_zero n hπ0).isUnit
  surj x := by
    by_cases hx : x = 0
    · refine ⟨(0, 1), by simp [hx]⟩
    · have hpos : (0 : ℝ) < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hπ1
      have hmem : x * (π : K) ^ n ∈ NormedField.valuationSubring K := by
        rw [NormedField.mem_valuationSubring_iff, norm_mul, norm_pow]
        have hmul := mul_le_mul_of_nonneg_left hn.le (norm_nonneg x)
        rwa [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)] at hmul
      exact ⟨(⟨x * (π : K) ^ n, hmem⟩, ⟨π ^ n, n, rfl⟩), rfl⟩
  exists_of_eq {x y} hxy := ⟨1, by
    simp only [OneMemClass.coe_one, one_mul]
    exact Subtype.ext hxy⟩

/-- For any nontrivially normed ultrametric field `K`, `Spec K ⟶ Spec K°` is an open immersion. -/
theorem gp_isOpenImmersion_specValuationSubringMap (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    IsOpenImmersion (NormedField.specValuationSubringMap K) := by
  obtain ⟨π, hπ0, hπ1⟩ := exists_pseudoUniformizer_gp K
  let _ : IsLocalization.Away π K := isLocalization_away_valuationSubring hπ0 hπ1
  rw [NormedField.specValuationSubringMap_def]
  exact IsOpenImmersion.of_isLocalization π

/-- Given a pseudo-uniformizer `π ∈ K°` and a finite subset `C ⊆ K`, there exist a finitely
generated (hence Noetherian) subring `R₀ ⊆ K°` containing `π` and a subring `R₁ ⊆ K` containing
`C` such that `R₁` is the localization of `R₀` away from `π`, and `Spec K ⟶ Spec R₁` fits into
a Cartesian square over `Spec K° ⟶ Spec R₀`. -/
theorem exists_noetherianSubring_of_finset {K : Type u} [NormedField K] [IsUltrametricDist K]
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (C : Finset K) :
    ∃ (R₀ : Subring (NormedField.valuationSubring K)) (_ : IsNoetherianRing R₀)
      (R₁ : Subring K) (i₀₁ : R₀ →+* R₁),
      (∀ x ∈ C, x ∈ R₁) ∧
      (∀ r : R₀, (i₀₁ r : K) = (r.1 : K)) ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom i₀₁)) ∧
      IsPullback (Spec.map (CommRingCat.ofHom R₁.subtype))
        (NormedField.specValuationSubringMap K)
        (Spec.map (CommRingCat.ofHom i₀₁))
        (Spec.map (CommRingCat.ofHom R₀.subtype)) := by
  classical
  let _ : IsLocalization.Away π K := isLocalization_away_valuationSubring hπ0 hπ1
  have hclear : ∀ x : K, ∃ (n : ℕ) (y : NormedField.valuationSubring K),
      x * (π : K) ^ n = (y : K) := by
    intro x
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers π) x
    exact ⟨n, y, by simpa using hxy⟩
  choose deg num hnum using hclear
  let T : Finset (NormedField.valuationSubring K) := insert π (C.image num)
  let R₀ : Subring (NormedField.valuationSubring K) := Subring.closure (T : Set _)
  have hπR₀ : π ∈ R₀ := Subring.subset_closure (Finset.mem_insert_self π _)
  have hNoeth : IsNoetherianRing R₀ := by
    let φ : MvPolynomial T ℤ →+* R₀ :=
      (MvPolynomial.aeval (fun t : T ↦ (⟨t.1, Subring.subset_closure t.2⟩ : R₀))).toRingHom
    have hsurj : Function.Surjective φ := by
      intro r
      have hle : R₀ ≤ φ.range.map R₀.subtype := by
        refine Subring.closure_le.mpr fun t ht ↦ ?_
        refine ⟨⟨t, Subring.subset_closure ht⟩, ⟨MvPolynomial.X ⟨t, ht⟩, ?_⟩, rfl⟩
        simp [φ]
      obtain ⟨r', ⟨p, hp⟩, hr'⟩ := hle r.2
      exact ⟨p, hp.trans (Subtype.ext hr')⟩
    exact isNoetherianRing_of_surjective (MvPolynomial T ℤ) R₀ φ hsurj
  let R₁ : Subring K :=
    Subring.closure ((R₀.map (NormedField.valuationSubring K).subtype : Set K) ∪ {(π : K)⁻¹})
  have hR₀R₁ : ∀ r : R₀, (r.1 : K) ∈ R₁ := fun r ↦
    Subring.subset_closure (Or.inl ⟨r.1, r.2, rfl⟩)
  have hπinv : (π : K)⁻¹ ∈ R₁ := Subring.subset_closure (Or.inr rfl)
  let i₀₁ : R₀ →+* R₁ :=
    { toFun := fun r ↦ ⟨(r.1 : K), hR₀R₁ r⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let _ : Algebra R₀ R₁ := i₀₁.toAlgebra
  have hloc : IsLocalization.Away (⟨π, hπR₀⟩ : R₀) R₁ :=
    { map_units := by
        rintro ⟨_, n, rfl⟩
        refine isUnit_iff_exists_inv.mpr ⟨⟨((π : K)⁻¹) ^ n, pow_mem hπinv n⟩, Subtype.ext ?_⟩
        change (π : K) ^ n * ((π : K)⁻¹) ^ n = 1
        rw [← mul_pow, mul_inv_cancel₀ hπ0, one_pow]
      surj := by
        intro z
        have hz : ∀ x ∈ R₁, ∃ (n : ℕ) (r : R₀), x * (π : K) ^ n = (r.1 : K) := by
          intro x hx
          refine Subring.closure_induction (p := fun x _ ↦
              ∃ (n : ℕ) (r : R₀), x * (π : K) ^ n = (r.1 : K)) ?_ ?_ ?_ ?_ ?_ ?_ hx
          · rintro y (⟨a, ha, rfl⟩ | hy)
            · exact ⟨0, ⟨a, ha⟩, by simp⟩
            · rw [Set.mem_singleton_iff.mp hy]
              exact ⟨1, 1, by simp [inv_mul_cancel₀ hπ0]⟩
          · exact ⟨0, 0, by simp⟩
          · exact ⟨0, 1, by simp⟩
          · rintro a b _ _ ⟨m, r₁, hr₁⟩ ⟨n, r₂, hr₂⟩
            refine ⟨m + n, r₁ * ⟨π, hπR₀⟩ ^ n + r₂ * ⟨π, hπR₀⟩ ^ m, ?_⟩
            push_cast
            calc
              (a + b) * (π : K) ^ (m + n)
                  = a * (π : K) ^ m * (π : K) ^ n + b * (π : K) ^ n * (π : K) ^ m := by
                    rw [pow_add]; ring
              _ = (r₁.1 : K) * (π : K) ^ n + (r₂.1 : K) * (π : K) ^ m := by rw [hr₁, hr₂]
          · rintro a _ ⟨m, r₁, hr₁⟩
            exact ⟨m, -r₁, by push_cast; rw [neg_mul, hr₁]⟩
          · rintro a b _ _ ⟨m, r₁, hr₁⟩ ⟨n, r₂, hr₂⟩
            refine ⟨m + n, r₁ * r₂, ?_⟩
            push_cast
            calc
              a * b * (π : K) ^ (m + n) = (a * (π : K) ^ m) * (b * (π : K) ^ n) := by
                rw [pow_add]; ring
              _ = (r₁.1 : K) * (r₂.1 : K) := by rw [hr₁, hr₂]
        obtain ⟨n, r, hr⟩ := hz z.1 z.2
        exact ⟨(r, ⟨⟨π, hπR₀⟩ ^ n, n, rfl⟩), Subtype.ext hr⟩
      exists_of_eq := fun {x y} hxy ↦ ⟨1, by
        simp only [OneMemClass.coe_one, one_mul]
        exact Subtype.ext (Subtype.ext (congrArg (fun z : R₁ ↦ (z : K)) hxy))⟩ }
  have hCR₁ : ∀ x ∈ C, x ∈ R₁ := by
    intro x hx
    have hy : num x ∈ R₀ :=
      Subring.subset_closure (Finset.mem_insert_of_mem (Finset.mem_image_of_mem num hx))
    have hmul : ((num x : K) * ((π : K)⁻¹) ^ deg x) ∈ R₁ :=
      mul_mem (hR₀R₁ ⟨num x, hy⟩) (pow_mem hπinv (deg x))
    have heq : x = (num x : K) * ((π : K)⁻¹) ^ deg x := by
      rw [← hnum x, mul_assoc, ← mul_pow, mul_inv_cancel₀ hπ0, one_pow, mul_one]
    rwa [heq]
  have hopen₀₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom i₀₁)) :=
    IsOpenImmersion.of_isLocalization (⟨π, hπR₀⟩ : R₀)
  have hopenK : IsOpenImmersion (NormedField.specValuationSubringMap K) := by
    rw [NormedField.specValuationSubringMap_def]
    exact IsOpenImmersion.of_isLocalization π
  have hcomm : NormedField.specValuationSubringMap K ≫ Spec.map (CommRingCat.ofHom R₀.subtype) =
      Spec.map (CommRingCat.ofHom R₁.subtype) ≫ Spec.map (CommRingCat.ofHom i₀₁) := by
    rw [NormedField.specValuationSubringMap_def, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
  have hrange : Spec.map (CommRingCat.ofHom R₀.subtype) ⁻¹ᵁ
      (Spec.map (CommRingCat.ofHom i₀₁)).opensRange =
      (NormedField.specValuationSubringMap K).opensRange := by
    apply Opens.ext
    change PrimeSpectrum.comap R₀.subtype ⁻¹'
        Set.range (PrimeSpectrum.comap (algebraMap R₀ R₁)) =
      Set.range (PrimeSpectrum.comap (algebraMap (NormedField.valuationSubring K) K))
    rw [PrimeSpectrum.localization_away_comap_range R₁ (⟨π, hπR₀⟩ : R₀),
      PrimeSpectrum.localization_away_comap_range K π]
    rfl
  exact ⟨R₀, hNoeth, R₁, i₀₁, hCR₁, fun _ ↦ rfl, hopen₀₁,
    IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom R₁.subtype))
      (NormedField.specValuationSubringMap K)
      (Spec.map (CommRingCat.ofHom i₀₁))
      (Spec.map (CommRingCat.ofHom R₀.subtype)) hcomm hrange⟩

end PseudoUniformizer

/-! ### Part 2: Subalgebra Localization, Open Immersions, and Base Change -/

section SubalgebraAlgebra

/-- A multivariate polynomial over `K` whose nonzero coefficients lie in a subring `R₁ ⊆ K`
lifts to a multivariate polynomial over `R₁`. -/
theorem exists_mvPolynomial_map_eq {K : Type u} [Field K] {σ : Type*}
    (R₁ : Subring K) (p : MvPolynomial σ K)
    (hp : ∀ m ∈ p.support, p.coeff m ∈ R₁) :
    ∃ p₀ : MvPolynomial σ R₁, MvPolynomial.map R₁.subtype p₀ = p := by
  classical
  refine ⟨∑ m ∈ p.support.attach,
    MvPolynomial.monomial m.1 ⟨p.coeff m.1, hp m.1 m.2⟩, ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial, Subring.coe_subtype]
  rw [Finset.sum_attach p.support (fun m ↦ MvPolynomial.monomial m (p.coeff m))]
  exact (MvPolynomial.as_sum p).symm

/-- If `C ≤ D` are `R₁`-subalgebras of a field `L` and `f ∈ C` clears denominators of every
element of `D`, then `Localization.Away f →+* Localization.Away (C ↪ D) f` is bijective. -/
theorem bijective_awayMap_of_subalgebra {R₁ L : Type u} [CommRing R₁] [Field L]
    [Algebra R₁ L] {C D : Subalgebra R₁ L} (hCD : C ≤ D) (f : C)
    (hclear : ∀ d : D, ∃ (m : ℕ) (c : C), (f : L) ^ m * (d : L) = (c : L)) :
    Function.Bijective (Localization.awayMap (Subalgebra.inclusion hCD).toRingHom f) := by
  let ι : C →+* D := (Subalgebra.inclusion hCD).toRingHom
  let g := Localization.awayMap ι f
  by_cases hf : (f : L) = 0
  · have hfC : f = 0 := Subtype.ext hf
    have hfD : ι f = 0 := Subtype.ext hf
    have _ : Subsingleton (Localization.Away f) := by
      rw [hfC]
      exact IsLocalization.subsingleton (S := Localization.Away (0 : C))
        (M := Submonoid.powers (0 : C)) ⟨1, pow_one 0⟩
    have _ : Subsingleton (Localization.Away (ι f)) := by
      rw [hfD]
      exact IsLocalization.subsingleton (S := Localization.Away (0 : D))
        (M := Submonoid.powers (0 : D)) ⟨1, pow_one 0⟩
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have hmemL : ∀ a : Submonoid.powers f, IsUnit ((a.1 : L)) := by
      rintro ⟨_, n, rfl⟩
      exact (pow_ne_zero n hf).isUnit
    have hmemLD : ∀ a : Submonoid.powers (ι f), IsUnit ((a.1 : L)) := by
      rintro ⟨_, n, rfl⟩
      exact (pow_ne_zero n hf).isUnit
    let liftC : Localization.Away f →+* L := IsLocalization.lift (M := Submonoid.powers f)
      (g := C.val.toRingHom) hmemL
    let liftD : Localization.Away (ι f) →+* L :=
      IsLocalization.lift (M := Submonoid.powers (ι f)) (g := D.val.toRingHom) hmemLD
    have hcomp : liftD.comp g = liftC := by
      refine IsLocalization.ringHom_ext (Submonoid.powers f) ?_
      ext c
      change liftD (g (algebraMap C _ c)) = liftC (algebraMap C _ c)
      rw [show g (algebraMap C _ c) = algebraMap D _ (ι c) from IsLocalization.map_eq _ c]
      simp [liftC, liftD, ι]
    have hinjC : Function.Injective liftC := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, hzeq⟩ := IsLocalization.surj (Submonoid.powers f) z
      have hcz : (c : L) = 0 := by
        have h1 : liftC (z * algebraMap C _ (f ^ n)) = 0 := by
          rw [map_mul, hz, zero_mul]
        have h2 : liftC (algebraMap C _ c) = (c : L) := IsLocalization.lift_eq _ c
        rw [← h2, ← hzeq]
        exact h1
      have hc0 : c = 0 := Subtype.ext hcz
      have h0 : z * algebraMap C _ (f ^ n) = 0 := by
        simpa [hc0] using hzeq
      let sn : Submonoid.powers f := ⟨f ^ n, n, rfl⟩
      exact (IsLocalization.map_units (Localization.Away f) sn).mul_left_eq_zero.mp h0
    have hinj : Function.Injective g :=
      Function.Injective.of_comp (f := liftD) (by rwa [← RingHom.coe_comp, hcomp])
    refine ⟨hinj, fun y ↦ ?_⟩
    obtain ⟨⟨d, ⟨_, n, rfl⟩⟩, hd⟩ := IsLocalization.surj (Submonoid.powers (ι f)) y
    obtain ⟨m, c, hmc⟩ := hclear d
    let s : Submonoid.powers f := ⟨f ^ (m + n), m + n, rfl⟩
    let sD : Submonoid.powers (ι f) := ⟨ι f ^ (m + n), m + n, rfl⟩
    let x : Localization.Away f := IsLocalization.mk' (Localization.Away f) c s
    refine ⟨x, ?_⟩
    have hu : IsUnit (algebraMap D (Localization.Away (ι f)) (ι f ^ (m + n))) :=
      IsLocalization.map_units (Localization.Away (ι f)) sD
    refine hu.mul_right_cancel ?_
    have hx : g x * algebraMap D (Localization.Away (ι f)) (ι f ^ (m + n)) =
        algebraMap D (Localization.Away (ι f)) (ι c) := by
      have hspec := IsLocalization.mk'_spec (Localization.Away f) c s
      have hmap := congrArg g hspec
      rw [map_mul] at hmap
      have h1 : g (algebraMap C _ (f ^ (m + n))) = algebraMap D _ (ι (f ^ (m + n))) :=
        IsLocalization.map_eq _ _
      have h2 : g (algebraMap C _ c) = algebraMap D _ (ι c) := IsLocalization.map_eq _ _
      rw [h1, h2, map_pow] at hmap
      exact hmap
    have hy : y * algebraMap D (Localization.Away (ι f)) (ι f ^ (m + n)) =
        algebraMap D (Localization.Away (ι f)) (ι c) := by
      have hpow : ι f ^ (m + n) = ι f ^ n * ι f ^ m := by rw [pow_add, mul_comm]
      rw [hpow, map_mul, ← mul_assoc, hd, ← map_mul]
      congr 1
      apply Subtype.ext
      change (d : L) * (f : L) ^ m = (c : L)
      rw [mul_comm, hmc]
    exact hx.trans hy.symm

/-- If `C ≤ D` are `R₁`-subalgebras of a field `L` and `F` is a finite subset of `C` generating
the unit ideal in `D` such that every `f ∈ F` clears denominators of `D` into `C`, then
`Spec D ⟶ Spec C` is an open immersion with range `⨆ f ∈ F, PrimeSpectrum.basicOpen f`. -/
theorem isOpenImmersion_specMap_subalgebra {R₁ L : Type u} [CommRing R₁] [Field L]
    [Algebra R₁ L] {C D : Subalgebra R₁ L} (hCD : C ≤ D) (F : Finset C)
    (hspan : Ideal.span ((fun f : C ↦ (Subalgebra.inclusion hCD f : D)) '' (F : Set C)) = ⊤)
    (hclear : ∀ f ∈ F, ∀ d : D, ∃ (m : ℕ) (c : C), (f : L) ^ m * (d : L) = (c : L)) :
    ∃ _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCD).toRingHom)),
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCD).toRingHom)).opensRange =
        ⨆ f ∈ F, (PrimeSpectrum.basicOpen f : (Spec (.of C)).Opens) := by
  let ι : CommRingCat.of C ⟶ CommRingCat.of D :=
    CommRingCat.ofHom (Subalgebra.inclusion hCD).toRingHom
  let ψ : Spec (.of D) ⟶ Spec (.of C) := Spec.map ι
  let W : (Spec (.of C)).Opens := ⨆ f ∈ F, (PrimeSpectrum.basicOpen f : (Spec (.of C)).Opens)
  have hpre : ψ ⁻¹ᵁ W = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hnot : ¬ (Ideal.span ((fun f : C ↦ (Subalgebra.inclusion hCD f : D)) '' (F : Set C))
        ≤ p.asIdeal) := by
      rw [hspan]
      exact fun h ↦ p.isPrime.ne_top (top_unique h)
    rw [Ideal.span_le] at hnot
    obtain ⟨g, ⟨f, hfF, rfl⟩, hgp⟩ := Set.not_subset.mp hnot
    refine Opens.mem_iSup.mpr ⟨f, Opens.mem_iSup.mpr ⟨hfF, ?_⟩⟩
    exact hgp
  have hrange_le : Set.range ψ ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    have : p ∈ ψ ⁻¹ᵁ W := hpre.symm ▸ trivial
    exact this
  let θ : Spec (.of D) ⟶ W.toScheme := IsOpenImmersion.lift W.ι ψ hrange_le
  have hθ_fac : θ ≫ W.ι = ψ := IsOpenImmersion.lift_fac W.ι ψ hrange_le
  let 𝒰 : W.toScheme.OpenCover :=
    { I₀ := F
      X := fun f ↦ (W.ι ⁻¹ᵁ (PrimeSpectrum.basicOpen f.1 : (Spec (.of C)).Opens)).toScheme
      f := fun f ↦ (W.ι ⁻¹ᵁ (PrimeSpectrum.basicOpen f.1 : (Spec (.of C)).Opens)).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩
        obtain ⟨f, hf⟩ := Opens.mem_iSup.mp x.2
        obtain ⟨hfF, hxf⟩ := Opens.mem_iSup.mp hf
        exact ⟨⟨f, hfF⟩, ⟨x, hxf⟩, rfl⟩ }
  have hIsoθ : IsIso θ := by
    refine (MorphismProperty.isomorphisms.iff θ).mp ?_
    refine IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme) 𝒰 ?_
    intro f
    rw [MorphismProperty.isomorphisms.iff]
    let bf : (Spec (.of C)).Opens := PrimeSpectrum.basicOpen f.1
    have hle : bf ≤ W := le_iSup₂_of_le f.1 f.2 le_rfl
    let eTgt : (W.ι ⁻¹ᵁ bf).toScheme ≅ bf.toScheme := Scheme.Opens.isoOfLE hle
    let eSrc : pullback θ (𝒰.f f) ≅ (ψ ⁻¹ᵁ bf).toScheme :=
      IsOpenImmersion.isoOfRangeEq
        (pullback.fst θ (𝒰.f f))
        (ψ ⁻¹ᵁ bf).ι (by
          rw [IsOpenImmersion.range_pullbackFst, Scheme.Opens.range_ι]
          ext p
          change θ p ∈ Set.range (W.ι ⁻¹ᵁ bf).ι ↔ ψ p ∈ bf
          rw [Scheme.Opens.range_ι]
          change W.ι (θ p) ∈ bf ↔ ψ p ∈ bf
          rw [← Scheme.Hom.comp_apply, hθ_fac])
    let eArr : Arrow.mk (pullback.snd θ (𝒰.f f)) ≅ Arrow.mk (ψ ∣_ bf) :=
      Arrow.isoMk eSrc eTgt (by
        dsimp only [Arrow.mk_hom]
        rw [← cancel_mono bf.ι, Category.assoc, Category.assoc]
        have h1 : (ψ ∣_ bf) ≫ bf.ι = (ψ ⁻¹ᵁ bf).ι ≫ ψ := morphismRestrict_ι _ _
        have h2 : eTgt.hom ≫ bf.ι = (𝒰.f f) ≫ W.ι := Scheme.Opens.isoOfLE_hom_ι hle
        rw [h1, h2, ← Category.assoc, ← pullback.condition_assoc, hθ_fac]
        simp [eSrc])
    have hIsoLoc : IsIso (Spec.map (CommRingCat.ofHom
        (Localization.awayMap ι.hom f.1))) :=
      isIso_SpecMap_iff.mpr (bijective_awayMap_of_subalgebra hCD f.1 (hclear f.1 f.2))
    have hIsoRes : IsIso (ψ ∣_ bf) :=
      (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
        (SpecMapRestrictBasicOpenIso ι f.1)).mpr hIsoLoc
    exact (MorphismProperty.arrow_mk_iso_iff
      (MorphismProperty.isomorphisms Scheme) eArr).mpr hIsoRes
  have hopen : IsOpenImmersion ψ := by
    rw [← hθ_fac]
    infer_instance
  refine ⟨hopen, ?_⟩
  apply Opens.ext
  change Set.range ψ = (W : Set _)
  rw [← hθ_fac, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (TopCat.epi_iff_surjective θ.base).mp inferInstance |>.range_eq, Set.image_univ,
    Scheme.Opens.range_ι]

/-- If `B ≤ A` are `R₁`- and `K`-subalgebras of `L` generated by a family `s : σ → B`
whose `K`-relations are generated by polynomials with coefficients in `R₁`, then the canonical
multiplication map `B ⊗[R₁] K →+* A` is bijective. -/
theorem bijective_baseChange_subalgebra {K L : Type u} [Field K] [Field L] [Algebra K L]
    (R₁ : Subring K) {B : Subalgebra R₁ L} {A : Subalgebra K L}
    (hBA : ∀ b : B, (b : L) ∈ A) {σ : Type u} (s : σ → B)
    (hgenB : Function.Surjective (MvPolynomial.aeval (R := R₁) s))
    (hgenA : Function.Surjective
      (MvPolynomial.aeval (R := K) (fun k ↦ (⟨(s k : L), hBA (s k)⟩ : A))))
    (G : Set (MvPolynomial σ R₁))
    (hker : RingHom.ker
        (MvPolynomial.aeval (R := K) (fun k ↦ (⟨(s k : L), hBA (s k)⟩ : A))).toRingHom =
      Ideal.span (MvPolynomial.map R₁.subtype '' G)) :
    let _ : Algebra R₁ A := ((algebraMap K A).comp R₁.subtype).toAlgebra
    let iBA : B →ₐ[R₁] A :=
      { toFun := fun b ↦ ⟨(b : L), hBA b⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ Subtype.ext rfl }
    let iKA : K →ₐ[R₁] A :=
      { toRingHom := algebraMap K A
        commutes' := fun _ ↦ rfl }
    Function.Bijective
      (Algebra.TensorProduct.lift iBA iKA (fun _ _ ↦ Commute.all _ _)).toRingHom := by
  let _ : Algebra R₁ A := ((algebraMap K A).comp R₁.subtype).toAlgebra
  let iBA : B →ₐ[R₁] A :=
    { toFun := fun b ↦ ⟨(b : L), hBA b⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ Subtype.ext rfl }
  let iKA : K →ₐ[R₁] A :=
    { toRingHom := algebraMap K A
      commutes' := fun _ ↦ rfl }
  let μR₁ : B ⊗[R₁] K →ₐ[R₁] A :=
    Algebra.TensorProduct.lift iBA iKA (fun _ _ ↦ Commute.all _ _)
  let πK : MvPolynomial σ K →ₐ[K] A :=
    MvPolynomial.aeval (R := K) (fun k ↦ (⟨(s k : L), hBA (s k)⟩ : A))
  let πR₁ : MvPolynomial σ R₁ →ₐ[R₁] B := MvPolynomial.aeval (R := R₁) s
  let _ : Algebra K (B ⊗[R₁] K) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  let φ : MvPolynomial σ K →ₐ[K] B ⊗[R₁] K :=
    MvPolynomial.aeval (R := K) (fun k ↦ s k ⊗ₜ[R₁] (1 : K))
  have hφ_C : ∀ c : K, φ (MvPolynomial.C c) = (1 : B) ⊗ₜ[R₁] c := fun c ↦ by
    simp only [φ, MvPolynomial.aeval_C]
    rfl
  have hφ_map : ∀ p : MvPolynomial σ R₁,
      φ (MvPolynomial.map R₁.subtype p) = πR₁ p ⊗ₜ[R₁] (1 : K) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.map_C, hφ_C, Subring.coe_subtype]
      simp only [πR₁, MvPolynomial.aeval_C]
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      simp only [Algebra.smul_def, mul_one]
      rfl
    | add p q hp hq =>
      simp only [map_add, hp, hq, TensorProduct.add_tmul]
    | mul_X p k hp =>
      rw [map_mul, map_mul, MvPolynomial.map_X, hp, map_mul]
      simp only [φ, πR₁, MvPolynomial.aeval_X, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hμ_φ : ∀ p : MvPolynomial σ K, μR₁ (φ p) = πK p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      dsimp only [μR₁]
      rw [hφ_C, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      simp only [πK, MvPolynomial.aeval_C]
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, map_mul, map_mul, hp]
      dsimp only [φ, πK, μR₁]
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, Algebra.TensorProduct.lift_tmul, map_one,
        mul_one]
      rfl
  have hπR₁_eq : ∀ p : MvPolynomial σ R₁,
      (πR₁ p : L) = (πK (MvPolynomial.map R₁.subtype p) : L) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.map_C]
      simp only [πR₁, πK, MvPolynomial.aeval_C]
      rfl
    | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, map_mul, MvPolynomial.map_X, map_mul]
      simp only [Subalgebra.coe_mul, hp, πR₁, πK, MvPolynomial.aeval_X]
  have hker_le : RingHom.ker πK.toRingHom ≤ RingHom.ker φ.toRingHom := by
    rw [hker, Ideal.span_le]
    rintro _ ⟨p, hpG, rfl⟩
    have hp0 : πK (MvPolynomial.map R₁.subtype p) = 0 := by
      have : MvPolynomial.map R₁.subtype p ∈ RingHom.ker πK.toRingHom := by
        rw [hker]
        exact Ideal.subset_span ⟨p, hpG, rfl⟩
      exact this
    have hπR₁0 : πR₁ p = 0 := Subtype.ext (by rw [hπR₁_eq p, hp0]; rfl)
    change φ (MvPolynomial.map R₁.subtype p) = 0
    rw [hφ_map p, hπR₁0, TensorProduct.zero_tmul]
  let ψ : A → B ⊗[R₁] K := fun a ↦ φ (hgenA a).choose
  have hψ_πK : ∀ p : MvPolynomial σ K, ψ (πK p) = φ p := by
    intro p
    dsimp only [ψ]
    have hdiff : (hgenA (πK p)).choose - p ∈ RingHom.ker πK.toRingHom := by
      change πK ((hgenA (πK p)).choose - p) = 0
      rw [map_sub, (hgenA (πK p)).choose_spec, sub_self]
    have h0 : φ ((hgenA (πK p)).choose - p) = 0 := hker_le hdiff
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hleft : Function.LeftInverse ψ μR₁ := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      obtain ⟨p, rfl⟩ := hgenB b
      have hμ_eq : μR₁ (πR₁ p ⊗ₜ[R₁] c) =
          πK (MvPolynomial.C c * MvPolynomial.map R₁.subtype p) := by
        dsimp only [μR₁]
        rw [map_mul, MvPolynomial.aeval_C, Algebra.TensorProduct.lift_tmul, mul_comm]
        congr 1
        exact Subtype.ext (hπR₁_eq p)
      rw [hμ_eq, hψ_πK, map_mul, hφ_C, hφ_map p, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one]
    | add x y hx hy =>
      obtain ⟨px, hpx⟩ := hgenA (μR₁ x)
      obtain ⟨py, hpy⟩ := hgenA (μR₁ y)
      rw [map_add, ← hpx, ← hpy, ← map_add, hψ_πK, map_add, ← hψ_πK px, ← hψ_πK py,
        hpx, hpy, hx, hy]
  have hright : Function.RightInverse ψ μR₁ := by
    intro a
    obtain ⟨p, rfl⟩ := hgenA a
    rw [hψ_πK, hμ_φ]
  exact ⟨hleft.injective, hright.surjective⟩

end SubalgebraAlgebra

/-! ### Part 3: Separated Affine Overlap Identification -/

section AffineOverlaps

/-- A topological space covered by nonempty irreducible open sets whose pairwise intersections are
nonempty is irreducible. -/
theorem irreducibleSpace_of_openCover {Y : Type*} [TopologicalSpace Y]
    {ι : Type*} [Nonempty ι] (U : ι → Set Y) (hopen : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = Set.univ) (hirr : ∀ i, IsIrreducible (U i))
    (hinter : ∀ i j, (U i ∩ U j).Nonempty) :
    IrreducibleSpace Y where
  isPreirreducible_univ := by
    intro O₁ O₂ hO₁ hO₂ ⟨x₁, _, hx₁⟩ ⟨x₂, _, hx₂⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x₁)
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x₂)
    obtain ⟨y, hy⟩ := (hirr i).isPreirreducible O₁ (U j) hO₁ (hopen j)
      ⟨x₁, hxi, hx₁⟩ (hinter i j)
    obtain ⟨z, hz⟩ := (hirr j).isPreirreducible (O₁ ∩ U i) O₂ (hO₁.inter (hopen i)) hO₂
      ⟨y, hy.2.2, hy.2.1, hy.1⟩ ⟨x₂, hxj, hx₂⟩
    exact ⟨z, trivial, hz.2.1.1, hz.2.2⟩
  toNonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨x, _⟩ := (hirr i).nonempty
    exact ⟨x⟩

/-- For any affine open `U` of `X` over `Spec K`, the structure map `U ⟶ Spec K` agrees with
`Spec.map` of `K →+* Γ(X, U)` composed with `hU.isoSpec.hom`. -/
theorem affineOpen_comp_over_eq_specMap {K : Type u} [CommRing K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] {U : X.Opens} (hU : IsAffineOpen U) :
    U.ι ≫ (X ↘ Spec (.of K)) =
      hU.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫
        (X ↘ Spec (.of K)).appTop ≫ X.presheaf.map (homOfLE le_top).op) := by
  have h1 : (X ↘ Spec (.of K)) ≫ (Spec (.of K)).isoSpec.hom =
      X.toSpecΓ ≫ Spec.map (X ↘ Spec (.of K)).appTop := by
    simpa using Scheme.toSpecΓ_naturality (X ↘ Spec (.of K))
  have h2 : U.ι ≫ (X ↘ Spec (.of K)) ≫ (Spec (.of K)).isoSpec.hom =
      hU.isoSpec.hom ≫ Spec.map ((X ↘ Spec (.of K)).appTop ≫
        X.presheaf.map (homOfLE le_top).op) := by
    rw [h1, ← hU.isoSpec_hom_fromSpec, Category.assoc, hU.fromSpec_toSpecΓ_assoc, ← Spec.map_comp]
  rw [← cancel_mono (Spec (.of K)).isoSpec.hom, Category.assoc, h2, Category.assoc,
    Scheme.isoSpec_Spec_hom, ← Spec.map_comp]
  simp

/-- On an integral separated `K`-scheme `X`, for any two nonempty affine opens `U, V`, the
image of `Γ(X, U ⊓ V)` inside `X.functionField` equals the join of the images of `Γ(X, U)` and
`Γ(X, V)`. -/
theorem subalgebra_inf_eq_sup {K : Type u} [Field K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [IsSeparated (X ↘ Spec (.of K))]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    [Nonempty U] [Nonempty V] [Nonempty (U ⊓ V : X.Opens)] :
    let kToU (W : X.Opens) : CommRingCat.of K ⟶ Γ(X, W) :=
      (Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
        X.presheaf.map (homOfLE le_top).op
    let _ : Algebra K X.functionField := (kToU ⊤ ≫ X.germToFunctionField ⊤).hom.toAlgebra
    let algOf (W : X.Opens) [Nonempty W] : Subalgebra K X.functionField :=
      let _ : Algebra K Γ(X, W) := (kToU W).hom.toAlgebra
      ({ toRingHom := (X.germToFunctionField W).hom
         commutes' := fun c ↦ by
           change (kToU W ≫ X.germToFunctionField W).hom c =
             (kToU ⊤ ≫ X.germToFunctionField ⊤).hom c
           simp [kToU] } : Γ(X, W) →ₐ[K] X.functionField).range
    algOf (U ⊓ V) = algOf U ⊔ algOf V := by
  let kToU (W : X.Opens) : CommRingCat.of K ⟶ Γ(X, W) :=
    (Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
      X.presheaf.map (homOfLE le_top).op
  let _ : Algebra K X.functionField := (kToU ⊤ ≫ X.germToFunctionField ⊤).hom.toAlgebra
  let algOf (W : X.Opens) [Nonempty W] : Subalgebra K X.functionField :=
    let _ : Algebra K Γ(X, W) := (kToU W).hom.toAlgebra
    ({ toRingHom := (X.germToFunctionField W).hom
       commutes' := fun c ↦ by
         change (kToU W ≫ X.germToFunctionField W).hom c =
           (kToU ⊤ ≫ X.germToFunctionField ⊤).hom c
         simp [kToU] } : Γ(X, W) →ₐ[K] X.functionField).range
  have _ : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of K))
  have hUV : IsAffineOpen (U ⊓ V) := hU.inf hV
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · let _ : Algebra K Γ(X, U) := (kToU U).hom.toAlgebra
    let _ : Algebra K Γ(X, V) := (kToU V).hom.toAlgebra
    let _ : Algebra K Γ(X, U ⊓ V) := (kToU (U ⊓ V)).hom.toAlgebra
    have hpbUV : IsPullback (X.homOfLE inf_le_left) (X.homOfLE inf_le_right) U.ι V.ι :=
      IsOpenImmersion.isPullback (X.homOfLE inf_le_left) (X.homOfLE inf_le_right) U.ι V.ι
        (by simp) (by
          apply Opens.ext
          change V.ι ⁻¹' Set.range U.ι = Set.range (X.homOfLE inf_le_right)
          rw [Scheme.Opens.range_ι]
          ext x
          simp only [Set.mem_preimage, Set.mem_range]
          refine ⟨fun hx ↦ ?_, ?_⟩
          · have hmem : V.ι x ∈ (U ⊓ V : X.Opens) :=
              ⟨hx, by rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩⟩
            obtain ⟨y, hy⟩ : V.ι x ∈ Set.range (U ⊓ V).ι := by rwa [Scheme.Opens.range_ι]
            refine ⟨y, V.ι.isOpenEmbedding.injective ?_⟩
            rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, hy]
          · rintro ⟨y, rfl⟩
            have hmem : (U ⊓ V).ι y ∈ ((U ⊓ V : X.Opens) : Set X) := by
              rw [← Scheme.Opens.range_ι]; exact ⟨y, rfl⟩
            rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
            exact hmem.1)
    let eInf : (U ⊓ V : X.Opens).toScheme ≅ pullback U.ι V.ι := hpbUV.isoPullback
    have hU_over : U.ι ≫ (X ↘ Spec (.of K)) =
        hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U))) :=
      affineOpen_comp_over_eq_specMap hU
    have hV_over : V.ι ≫ (X ↘ Spec (.of K)) =
        hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, V))) :=
      affineOpen_comp_over_eq_specMap hV
    let eProd : pullback (U.ι ≫ (X ↘ Spec (.of K))) (V.ι ≫ (X ↘ Spec (.of K))) ≅
        Spec (.of (Γ(X, U) ⊗[K] Γ(X, V))) :=
      (pullback.congrHom hU_over hV_over) ≪≫
        (asIso (pullback.map _ _ _ _ hU.isoSpec.hom hV.isoSpec.hom (𝟙 _)
          (by simp) (by simp))) ≪≫
        pullbackSpecIso K Γ(X, U) Γ(X, V)
    let p : pullback U.ι V.ι ⟶
        pullback (U.ι ≫ (X ↘ Spec (.of K))) (V.ι ≫ (X ↘ Spec (.of K))) :=
      pullback.mapDesc U.ι V.ι (X ↘ Spec (.of K))
    let q : Spec Γ(X, U ⊓ V) ⟶ Spec (.of (Γ(X, U) ⊗[K] Γ(X, V))) :=
      hUV.isoSpec.inv ≫ eInf.hom ≫ p ≫ eProd.hom
    have _ : IsClosedImmersion p := inferInstance
    have _ : IsClosedImmersion q := inferInstance
    have hq_surj : Function.Surjective q.appTop :=
      (IsClosedImmersion.isAffine_surjective_of_isAffine q).2
    let fRing : CommRingCat.of (Γ(X, U) ⊗[K] Γ(X, V)) ⟶ Γ(X, U ⊓ V) :=
      (Scheme.ΓSpecIso (.of (Γ(X, U) ⊗[K] Γ(X, V)))).inv ≫ q.appTop ≫
        (Scheme.ΓSpecIso Γ(X, U ⊓ V)).hom
    have hf_surj : Function.Surjective fRing :=
      ((Scheme.ΓSpecIso Γ(X, U ⊓ V)).commRingCatIsoToRingEquiv.surjective.comp
        (hq_surj.comp
          (Scheme.ΓSpecIso (.of (Γ(X, U) ⊗[K] Γ(X, V)))).symm.commRingCatIsoToRingEquiv.surjective))
    have hq_spec : Spec.map fRing = q := by
      have hnat := Scheme.isoSpec_hom_naturality q
      rw [Scheme.isoSpec_Spec_hom, Scheme.isoSpec_Spec_hom] at hnat
      rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso (.of (Γ(X, U) ⊗[K] Γ(X, V)))).hom),
        ← Spec.map_comp, ← hnat, ← Spec.map_comp]
      simp [fRing]
    have hleft : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ fRing =
        X.presheaf.map (homOfLE inf_le_left).op := by
      apply Spec.map_injective
      have h1 : Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
          (pullbackSpecIso K Γ(X, U) Γ(X, V)).inv ≫ pullback.fst _ _ := by
        simp [pullbackSpecIso_inv_fst]
      rw [Spec.map_comp, hq_spec, h1]
      dsimp only [q, p, eProd, eInf]
      simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc, asIso_hom, pullback.lift_fst,
        pullback.congrHom_hom, pullback.lift_fst_assoc, Category.comp_id,
        IsPullback.isoPullback_hom_fst_assoc]
      rw [← cancel_epi hUV.isoSpec.hom, Iso.hom_inv_id_assoc]
      exact (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (U ⊓ V) U inf_le_left).symm
    have hright : CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := K) (A := Γ(X, U)) (B := Γ(X, V))).toRingHom ≫
        fRing = X.presheaf.map (homOfLE inf_le_right).op := by
      apply Spec.map_injective
      have h1 : Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := K) (A := Γ(X, U)) (B := Γ(X, V))).toRingHom) =
          (pullbackSpecIso K Γ(X, U) Γ(X, V)).inv ≫ pullback.snd _ _ := by
        simp [pullbackSpecIso_inv_snd]
      rw [Spec.map_comp, hq_spec, h1]
      dsimp only [q, p, eProd, eInf]
      simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc, asIso_hom, pullback.lift_snd,
        pullback.congrHom_hom, pullback.lift_snd_assoc, Category.comp_id,
        IsPullback.isoPullback_hom_snd_assoc]
      rw [← cancel_epi hUV.isoSpec.hom, Iso.hom_inv_id_assoc]
      exact (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (U ⊓ V) V inf_le_right).symm
    rintro _ ⟨a, rfl⟩
    obtain ⟨z, rfl⟩ := hf_surj a
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      have hmul : (u ⊗ₜ[K] v) = Algebra.TensorProduct.includeLeftRingHom u *
          (Algebra.TensorProduct.includeRight (R := K) (A := Γ(X, U)) (B := Γ(X, V))) v := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      change X.germToFunctionField (U ⊓ V) (fRing (u ⊗ₜ[K] v)) ∈ algOf U ⊔ algOf V
      rw [hmul, map_mul, map_mul]
      have hu : X.germToFunctionField (U ⊓ V) (fRing (Algebra.TensorProduct.includeLeftRingHom u)) ∈
          algOf U ⊔ algOf V := by
        have hlu : fRing (Algebra.TensorProduct.includeLeftRingHom u) =
            X.presheaf.map (homOfLE inf_le_left).op u :=
          ConcreteCategory.congr_hom hleft u
        rw [hlu]
        have hg : (X.presheaf.map (homOfLE inf_le_left).op ≫ X.germToFunctionField (U ⊓ V)) u =
            X.germToFunctionField U u := by
          rw [TopCat.Presheaf.germ_res]
        change (X.presheaf.map (homOfLE inf_le_left).op ≫ X.germToFunctionField (U ⊓ V)) u ∈ _
        rw [hg]
        exact (le_sup_left : algOf U ≤ algOf U ⊔ algOf V) ⟨u, rfl⟩
      have hv : X.germToFunctionField (U ⊓ V)
          (fRing ((Algebra.TensorProduct.includeRight (R := K)) v)) ∈ algOf U ⊔ algOf V := by
        have hrv : fRing ((Algebra.TensorProduct.includeRight (R := K)) v) =
            X.presheaf.map (homOfLE inf_le_right).op v :=
          ConcreteCategory.congr_hom hright v
        rw [hrv]
        have hg : (X.presheaf.map (homOfLE inf_le_right).op ≫ X.germToFunctionField (U ⊓ V)) v =
            X.germToFunctionField V v := by
          rw [TopCat.Presheaf.germ_res]
        change (X.presheaf.map (homOfLE inf_le_right).op ≫ X.germToFunctionField (U ⊓ V)) v ∈ _
        rw [hg]
        exact (le_sup_right : algOf V ≤ algOf U ⊔ algOf V) ⟨v, rfl⟩
      exact mul_mem hu hv
    | add x y hx hy =>
      change X.germToFunctionField (U ⊓ V) (fRing (x + y)) ∈ algOf U ⊔ algOf V
      rw [map_add, map_add]
      exact add_mem hx hy
  · rintro _ ⟨a, rfl⟩
    refine ⟨X.presheaf.map (homOfLE inf_le_left).op a, ?_⟩
    change (X.presheaf.map (homOfLE inf_le_left).op ≫ X.germToFunctionField (U ⊓ V)) a =
      X.germToFunctionField U a
    rw [TopCat.Presheaf.germ_res]
  · rintro _ ⟨a, rfl⟩
    refine ⟨X.presheaf.map (homOfLE inf_le_right).op a, ?_⟩
    change (X.presheaf.map (homOfLE inf_le_right).op ≫ X.germToFunctionField (U ⊓ V)) a =
      X.germToFunctionField V a
    rw [TopCat.Presheaf.germ_res]

end AffineOverlaps

end AlgebraicGeometry
