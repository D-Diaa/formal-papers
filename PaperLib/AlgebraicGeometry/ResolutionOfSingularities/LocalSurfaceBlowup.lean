module

public import PaperLib.AlgebraicGeometry.Blowup.CenterAlgebra
public import PaperLib.AlgebraicGeometry.Blowup.UniversalProperty
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.BlowupCollapse
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceBlowupTower
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Local Blowup Resolution for Complete Normal Excellent Surfaces

This module provides the local blowup-transfer and primary-center reduction machinery needed to
construct the `LocalCompleteNormalSurfaceBlowupOracle` for two-dimensional complete normal
Noetherian local domains:

* **Part 1B (Birational integral blowup transfer)**:
  `exists_blowupIso_of_integral_birational_regular` shows that if `φ : R₀ →+* A` is an injective
  integral homomorphism of integral domains inducing an isomorphism on fraction fields, and
  `J₀ : Ideal R₀` is a nonzero ideal whose blowup `Bl_{J₀}(Spec R₀)` is regular, then the blowup
  `Bl_{J₀ A}(Spec A)` is canonically isomorphic to `Bl_{J₀}(Spec R₀)`.
* **Part 1A (Primary-center reduction via the algebraic colon trick)**:
  `exists_primary_ideal_blowup_regular_of_any_blowup_and_principalization` reduces any blowup
  desingularization `Bl_{J₁}(Spec A)` of a 2D normal Noetherian local domain `(A, 𝔪)` to an
  `𝔪`-primary ideal `K ⊆ A` with `Bl_K(Spec A)` regular of Krull dimension `≤ 2`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section BirationalIntegralBlowup

/-- On an integral scheme `X`, the blowup morphism `I.blowupToBase` along any nonzero ideal sheaf
`I ≠ ⊥` is injective on global sections. -/
theorem injective_blowupToBase_appTop {X : Scheme.{u}} [IsIntegral X]
    (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    Function.Injective I.blowupToBase.appTop := by
  have hsupp_ne : (I.support : Set X) ≠ Set.univ := fun huniv ↦
    hI (I.support_eq_top_iff.mp (SetLike.ext' huniv))
  let U : X.Opens := I.support.compl
  let U' : X.Opens := U.ι ''ᵁ ⊤
  have hU'_eq : U' = U := by
    ext x
    simp [U']
  have hU'_ne : Nonempty U' := by
    rw [hU'_eq]
    exact (Set.nonempty_compl.mpr hsupp_ne).to_subtype
  have hres_inj : Function.Injective (X.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op) :=
    map_injective_of_isIntegral X _
  have hiso_res : IsIso (I.blowupToBase ∣_ U) :=
    IsBlowupAlong.isIso_morphismRestrict_compl_support I I.blowupToBase
  have hiso_appTop : IsIso (I.blowupToBase ∣_ U).appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (I.blowupToBase ∣_ U).op))
  have hiso_app : IsIso (I.blowupToBase.app U') := by
    have hcomp := AlgebraicGeometry.morphismRestrict_appTop I.blowupToBase U
    have : IsIso (I.blowupToBase.app U' ≫
        I.blowup.presheaf.map
          (eqToHom (AlgebraicGeometry.image_morphismRestrict_preimage _ _ _)).op) :=
      hcomp ▸ hiso_appTop
    exact IsIso.of_isIso_comp_right (I.blowupToBase.app U')
      (I.blowup.presheaf.map (eqToHom (AlgebraicGeometry.image_morphismRestrict_preimage _ _ _)).op)
  have happ_inj : Function.Injective (I.blowupToBase.app U') :=
    (ConcreteCategory.isIso_iff_bijective (I.blowupToBase.app U')).mp hiso_app |>.1
  have hnat :
      I.blowupToBase.appTop ≫
        I.blowup.presheaf.map (homOfLE (le_top : I.blowupToBase ⁻¹ᵁ U' ≤ ⊤)).op =
      X.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op ≫ I.blowupToBase.app U' := by
    simp [Scheme.Hom.appTop]
  intro x y hxy
  apply hres_inj
  apply happ_inj
  have h1 : (X.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op ≫ I.blowupToBase.app U') x =
      (X.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op ≫ I.blowupToBase.app U') y := by
    rw [← hnat]
    change I.blowup.presheaf.map _ (I.blowupToBase.appTop x) =
      I.blowup.presheaf.map _ (I.blowupToBase.appTop y)
    rw [hxy]
  exact h1

/-- If `J : Ideal R` is a nonzero ideal of a commutative ring `R`, then the associated ideal sheaf
`ofIdealTop (J.map (ΓSpecIso (.of R)).inv.hom)` on `Spec R` is nonzero. -/
private lemma ofIdealTop_spec_ne_bot {R : Type u} [CommRing R] {J : Ideal R} (hJ : J ≠ ⊥) :
    Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso (.of R)).inv.hom) ≠ ⊥ := by
  intro hbot
  apply hJ
  have hmap : J.map (Scheme.ΓSpecIso (.of R)).inv.hom = ⊥ := by
    have h1 := congrArg
      (fun K : (Spec (.of R)).IdealSheafData ↦ K.ideal ⟨⊤, isAffineOpen_top _⟩) hbot
    simpa using h1
  refine le_antisymm ?_ bot_le
  intro r hr
  have hmem : (Scheme.ΓSpecIso (.of R)).inv.hom r ∈ (⊥ : Ideal Γ(Spec (.of R), ⊤)) := by
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hr
  rw [Ideal.mem_bot] at hmem
  have hinj : Function.Injective (Scheme.ΓSpecIso (.of R)).inv.hom :=
    (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of R)).inv).mp inferInstance |>.1
  exact hinj (by simpa using hmem)

/-- Homogenized integral relation: if `φ : R₀ →+* A` is injective, `P : R₀[X]` is a polynomial
with `P.eval₂ φ a = 0`, and `φ s * a = φ r`, then `∑ i ≤ deg P, P.coeff i * r^i * s^(deg P - i) = 0`
in `R₀`. -/
private lemma sum_coeff_mul_pow_eq_zero {R₀ A : Type u} [CommRing R₀] [CommRing A]
    (φ : R₀ →+* A) (hφ_inj : Function.Injective φ)
    (P : Polynomial R₀) {a : A} {s r : R₀}
    (hPa : P.eval₂ φ a = 0) (hsr : φ s * a = φ r) :
    ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * r ^ i * s ^ (P.natDegree - i) = 0 := by
  apply hφ_inj
  rw [map_zero, map_sum]
  have hterm : ∀ i ∈ Finset.range (P.natDegree + 1),
      φ (P.coeff i * r ^ i * s ^ (P.natDegree - i)) =
        φ (P.coeff i) * a ^ i * (φ s) ^ P.natDegree := by
    intro i hi
    have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_mul, map_pow, map_pow, ← hsr, mul_pow]
    calc
      φ (P.coeff i) * ((φ s) ^ i * a ^ i) * (φ s) ^ (P.natDegree - i)
          = φ (P.coeff i) * a ^ i * ((φ s) ^ i * (φ s) ^ (P.natDegree - i)) := by ring
      _ = φ (P.coeff i) * a ^ i * (φ s) ^ (i + (P.natDegree - i)) := by rw [pow_add]
      _ = φ (P.coeff i) * a ^ i * (φ s) ^ P.natDegree := by rw [Nat.add_sub_of_le hi_le]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Polynomial.eval₂_eq_sum_range, hPa,
    zero_mul]

/-- Local integral closure lifting: if `S` is an integrally closed domain, `ρ : R₀ →+* S` is
injective, `s ≠ 0` in `R₀`, and `P : R₀[X]` is monic with homogenized relation
`∑ i ≤ deg P, P.coeff i * r^i * s^(deg P - i) = 0`, then `ρ s` divides `ρ r` in `S`. -/
private lemma exists_mul_eq_of_isIntegrallyClosed {R₀ S : Type u} [CommRing R₀] [CommRing S]
    [IsDomain S] [IsIntegrallyClosed S] (ρ : R₀ →+* S) (hρ_inj : Function.Injective ρ)
    (P : Polynomial R₀) (hP : P.Monic) {s r : R₀} (hs : s ≠ 0)
    (hsum : ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * r ^ i * s ^ (P.natDegree - i) = 0) :
    ∃ y : S, ρ s * y = ρ r := by
  let K := FractionRing S
  let ι : S →+* K := algebraMap S K
  have hρs_ne : ρ s ≠ 0 := fun h ↦ hs (hρ_inj (h.trans (map_zero ρ).symm))
  have hιs_ne : ι (ρ s) ≠ 0 := fun h ↦ hρs_ne
    (IsFractionRing.injective S K (h.trans (map_zero ι).symm))
  let x : K := ι (ρ r) / ι (ρ s)
  let Q : Polynomial S := P.map ρ
  have hQ_monic : Q.Monic := hP.map ρ
  have hQ_eval : Polynomial.aeval x Q = 0 := by
    have hmul : (ι (ρ s)) ^ P.natDegree * Polynomial.aeval x Q = 0 := by
      have hdeg : Q.natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
      rw [Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' (f := ι) (p := Q) (n := P.natDegree + 1)
          (Nat.lt_succ_of_le hdeg),
        Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (P.natDegree + 1),
          (ι (ρ s)) ^ P.natDegree * (ι (Q.coeff i) * x ^ i) =
            ι (ρ (P.coeff i * r ^ i * s ^ (P.natDegree - i))) := by
        intro i hi
        have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Polynomial.coeff_map, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul,
          map_pow, map_pow]
        have hxpow : (ι (ρ s)) ^ P.natDegree * x ^ i =
            (ι (ρ r)) ^ i * (ι (ρ s)) ^ (P.natDegree - i) := by
          dsimp [x]
          rw [div_pow]
          have hpow_split : (ι (ρ s)) ^ P.natDegree =
              (ι (ρ s)) ^ (P.natDegree - i) * (ι (ρ s)) ^ i := by
            rw [← pow_add, Nat.sub_add_cancel hi_le]
          rw [hpow_split, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero i hιs_ne)]
          ring
        calc
          (ι (ρ s)) ^ P.natDegree * (ι (ρ (P.coeff i)) * x ^ i)
              = ι (ρ (P.coeff i)) * ((ι (ρ s)) ^ P.natDegree * x ^ i) := by ring
          _ = ι (ρ (P.coeff i)) * ((ι (ρ r)) ^ i * (ι (ρ s)) ^ (P.natDegree - i)) := by rw [hxpow]
          _ = ι (ρ (P.coeff i)) * (ι (ρ r)) ^ i * (ι (ρ s)) ^ (P.natDegree - i) := by ring
      rw [Finset.sum_congr rfl hterm, ← map_sum, ← map_sum, hsum, map_zero, map_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero P.natDegree hιs_ne)
  have hx_int : _root_.IsIntegral S x := ⟨Q, hQ_monic, hQ_eval⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := S) (K := K) hx_int
  refine ⟨y, IsFractionRing.injective S K ?_⟩
  change ι (ρ s * y) = ι (ρ r)
  rw [map_mul, hy]
  exact mul_div_cancel₀ (ι (ρ r)) hιs_ne

/-- **Birational integral blowup transfer**: if `φ : R₀ →+* A` is an injective integral ring
homomorphism between integral domains inducing an isomorphism on fraction fields
(`∀ a : A, ∃ s ≠ 0, ∃ r, φ s * a = φ r`), and `J₀ : Ideal R₀` is a nonzero ideal such that
`Bl_{J₀}(Spec R₀)` is regular, then `Bl_{J₀ A}(Spec A)` is canonically isomorphic to
`Bl_{J₀}(Spec R₀)` over `Spec R₀`. -/
theorem exists_blowupIso_of_integral_birational_regular
    {R₀ A : Type u} [CommRing R₀] [IsDomain R₀] [CommRing A] [IsDomain A]
    (φ : R₀ →+* A) (hφ_inj : Function.Injective φ) (hφ_int : φ.IsIntegral)
    (hφ_birat : ∀ a : A, ∃ s : R₀, s ≠ 0 ∧ ∃ r : R₀, φ s * a = φ r)
    (J₀ : Ideal R₀) (hJ₀ : J₀ ≠ ⊥)
    (hreg : IsRegular (Scheme.IdealSheafData.ofIdealTop
      (J₀.map (Scheme.ΓSpecIso (.of R₀)).inv.hom)).blowup) :
    ∃ e : (Scheme.IdealSheafData.ofIdealTop
        ((J₀.map φ).map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ≅
      (Scheme.IdealSheafData.ofIdealTop
        (J₀.map (Scheme.ΓSpecIso (.of R₀)).inv.hom)).blowup,
      e.hom ≫ (Scheme.IdealSheafData.ofIdealTop
        (J₀.map (Scheme.ΓSpecIso (.of R₀)).inv.hom)).blowupToBase =
      (Scheme.IdealSheafData.ofIdealTop
        ((J₀.map φ).map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowupToBase ≫
        Spec.map (CommRingCat.ofHom φ) := by
  let I₀ : (Spec (.of R₀)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (J₀.map (Scheme.ΓSpecIso (.of R₀)).inv.hom)
  let I_A : (Spec (.of A)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop ((J₀.map φ).map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let Y₀ : Scheme.{u} := I₀.blowup
  let W : Scheme.{u} := I_A.blowup
  let π₀ : Y₀ ⟶ Spec (.of R₀) := I₀.blowupToBase
  let π_W : W ⟶ Spec (.of A) := I_A.blowupToBase
  let f : Spec (.of A) ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom φ)
  have hI₀_ne : I₀ ≠ ⊥ := ofIdealTop_spec_ne_bot hJ₀
  have hJA_ne : J₀.map φ ≠ ⊥ := by
    intro hbot
    apply hJ₀
    refine le_antisymm ?_ bot_le
    intro r hr
    have hmem : φ r ∈ (⊥ : Ideal A) := hbot ▸ Ideal.mem_map_of_mem φ hr
    rw [Ideal.mem_bot] at hmem
    exact Ideal.mem_bot.mpr (hφ_inj (hmem.trans (map_zero φ).symm))
  have hI_A_ne : I_A ≠ ⊥ := ofIdealTop_spec_ne_bot hJA_ne
  have hY₀_int : IsIntegral Y₀ := Scheme.IdealSheafData.isIntegral_blowup I₀ hI₀_ne
  have hW_int : IsIntegral W := Scheme.IdealSheafData.isIntegral_blowup I_A hI_A_ne
  have hY₀_norm : IsNormalScheme Y₀ := IsRegular.isNormal (X := Y₀)
  have hI_comap : I₀.comap f = I_A :=
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv (CommRingCat.ofHom φ) J₀
  -- Injectivity of `R₀ → Γ(Y₀, ⊤)` and `A → Γ(W, ⊤)`.
  let ρ₀ : R₀ →+* Γ(Y₀, ⊤) := π₀.appTop.hom.comp (Scheme.ΓSpecIso (.of R₀)).inv.hom
  let ρ_W : A →+* Γ(W, ⊤) := π_W.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom
  have hΓR₀_inj : Function.Injective (Scheme.ΓSpecIso (.of R₀)).inv.hom :=
    (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of R₀)).inv).mp inferInstance |>.1
  have hΓA_inj : Function.Injective (Scheme.ΓSpecIso (.of A)).inv.hom :=
    (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of A)).inv).mp inferInstance |>.1
  have hρ₀_inj : Function.Injective ρ₀ :=
    (injective_blowupToBase_appTop I₀ hI₀_ne).comp hΓR₀_inj
  have hρW_inj : Function.Injective ρ_W :=
    (injective_blowupToBase_appTop I_A hI_A_ne).comp hΓA_inj
  -- Step 1: For every `a : A`, glue a unique global section `y ∈ Γ(Y₀, ⊤)` satisfying
  -- `ρ₀ s * y = ρ₀ r` whenever `s ≠ 0` and `φ s * a = φ r`.
  have hglobal : ∀ a : A, ∃ y : Γ(Y₀, ⊤),
      ∀ (s r : R₀), s ≠ 0 → φ s * a = φ r → ρ₀ s * y = ρ₀ r := by
    intro a
    obtain ⟨s₀, hs₀, r₀, hsr₀⟩ := hφ_birat a
    obtain ⟨P, hP_monic, hPa⟩ := hφ_int a
    have hsum := sum_coeff_mul_pow_eq_zero φ hφ_inj P hPa hsr₀
    -- On every affine open `U` of `Y₀`, produce a local section `y_U ∈ Γ(Y₀, U)` with
    -- `ρ_U s₀ * y_U = ρ_U r₀`.
    have hlocal : ∀ U : Y₀.affineOpens, ∃ yU : Γ(Y₀, U.1),
        Y₀.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (ρ₀ s₀) * yU =
          Y₀.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (ρ₀ r₀) := by
      intro U
      by_cases hU : (U.1 : Set Y₀).Nonempty
      · have hUne : Nonempty U.1 := hU.to_subtype
        have : IsDomain Γ(Y₀, U.1) := IsIntegral.component_integral U.1
        have : IsIntegrallyClosed Γ(Y₀, U.1) :=
          IsNormalScheme.isIntegrallyClosed_of_isAffineOpen U.2
        let ρU : R₀ →+* Γ(Y₀, U.1) :=
          (Y₀.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op).hom.comp ρ₀
        have hρU_inj : Function.Injective ρU :=
          (map_injective_of_isIntegral Y₀ (homOfLE (le_top : U.1 ≤ ⊤))).comp hρ₀_inj
        exact exists_mul_eq_of_isIntegrallyClosed ρU hρU_inj P hP_monic hs₀ hsum
      · have hUbot : U.1 = ⊥ := by
          ext x
          exact ⟨fun hx ↦ (hU ⟨x, hx⟩).elim, False.elim⟩
        have : Subsingleton Γ(Y₀, U.1) := by
          rw [hUbot]
          infer_instance
        exact ⟨0, Subsingleton.elim _ _⟩
    choose sec hsec using hlocal
    -- Check compatibility on inclusions `V ≤ U` of affine opens.
    have hcompat : ∀ (U V : Y₀.affineOpens) (hVU : V.1 ≤ U.1),
        Y₀.presheaf.map (homOfLE hVU).op (sec U) = sec V := by
      intro U V hVU
      by_cases hV : (V.1 : Set Y₀).Nonempty
      · have hVne : Nonempty V.1 := hV.to_subtype
        have : IsDomain Γ(Y₀, V.1) := IsIntegral.component_integral V.1
        have hresV_inj : Function.Injective (Y₀.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op) :=
          map_injective_of_isIntegral Y₀ (homOfLE (le_top : V.1 ≤ ⊤))
        have hsV_ne : Y₀.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op (ρ₀ s₀) ≠ 0 := by
          intro h
          have h1 : ρ₀ s₀ = 0 := hresV_inj (h.trans (map_zero _).symm)
          exact hs₀ (hρ₀_inj (h1.trans (map_zero ρ₀).symm))
        have heq_mul :
            Y₀.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op (ρ₀ s₀) *
              Y₀.presheaf.map (homOfLE hVU).op (sec U) =
            Y₀.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op (ρ₀ s₀) * sec V := by
          have hcomp : ∀ x : Γ(Y₀, ⊤),
              Y₀.presheaf.map (homOfLE hVU).op
                (Y₀.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op x) =
              Y₀.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op x := fun x ↦
            congrArg (· x)
              (congrArg DFunLike.coe (Scheme.presheaf_map_homOfLE_comp (X := Y₀) hVU le_top))
          calc
            Y₀.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op (ρ₀ s₀) *
                Y₀.presheaf.map (homOfLE hVU).op (sec U)
                = Y₀.presheaf.map (homOfLE hVU).op
                    (Y₀.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (ρ₀ s₀) * sec U) := by
                  rw [map_mul, hcomp]
            _ = Y₀.presheaf.map (homOfLE hVU).op
                  (Y₀.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (ρ₀ r₀)) := by
                  rw [hsec U]
            _ = Y₀.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op (ρ₀ r₀) := hcomp (ρ₀ r₀)
            _ = Y₀.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op (ρ₀ s₀) * sec V := (hsec V).symm
        exact mul_left_cancel₀ hsV_ne heq_mul
      · have hVbot : V.1 = ⊥ := by
          ext x
          exact ⟨fun hx ↦ (hV ⟨x, hx⟩).elim, False.elim⟩
        have : Subsingleton Γ(Y₀, V.1) := by
          rw [hVbot]
          infer_instance
        exact Subsingleton.elim _ _
    obtain ⟨y, hy, -⟩ := Y₀.existsUnique_gluing_affineOpens sec hcompat
    have hy₀ : ρ₀ s₀ * y = ρ₀ r₀ := by
      refine Y₀.eq_of_forall_affineOpens_map_eq fun U ↦ ?_
      rw [map_mul, hy U, hsec U]
    refine ⟨y, fun s r hs hsr ↦ ?_⟩
    have hcross : s * r₀ = s₀ * r := by
      apply hφ_inj
      calc
        φ (s * r₀) = φ s * (φ s₀ * a) := by rw [map_mul, hsr₀]
        _ = φ s₀ * (φ s * a) := by ring
        _ = φ (s₀ * r) := by rw [hsr, map_mul]
    have hρs₀_ne : ρ₀ s₀ ≠ 0 := fun h ↦ hs₀ (hρ₀_inj (h.trans (map_zero ρ₀).symm))
    apply mul_left_cancel₀ hρs₀_ne
    calc
      ρ₀ s₀ * (ρ₀ s * y) = ρ₀ s * (ρ₀ s₀ * y) := by ring
      _ = ρ₀ s * ρ₀ r₀ := by rw [hy₀]
      _ = ρ₀ (s * r₀) := (map_mul ρ₀ s r₀).symm
      _ = ρ₀ (s₀ * r) := by rw [hcross]
      _ = ρ₀ s₀ * ρ₀ r := map_mul ρ₀ s₀ r
  -- Step 2: Assemble the ring homomorphism `ψ_ring : A →+* Γ(Y₀, ⊤)` extending `ρ₀`.
  choose ψFun hψFun using hglobal
  have hψ_ext : ∀ {a : A} {y : Γ(Y₀, ⊤)} {s r : R₀}, s ≠ 0 → φ s * a = φ r →
      ρ₀ s * y = ρ₀ r → y = ψFun a := by
    intro a y s r hs hsr hy
    have hρs_ne : ρ₀ s ≠ 0 := fun h ↦ hs (hρ₀_inj (h.trans (map_zero ρ₀).symm))
    exact mul_left_cancel₀ hρs_ne (hy.trans (hψFun a s r hs hsr).symm)
  let ψRing : A →+* Γ(Y₀, ⊤) :=
    { toFun := ψFun
      map_one' := (hψ_ext (r := 1) one_ne_zero (by simp) (by simp)).symm
      map_zero' := (hψ_ext (r := 0) one_ne_zero (by simp) (by simp)).symm
      map_add' := fun a b ↦ by
        obtain ⟨s₁, hs₁, r₁, hr₁⟩ := hφ_birat a
        obtain ⟨s₂, hs₂, r₂, hr₂⟩ := hφ_birat b
        have hadd : φ (s₁ * s₂) * (a + b) = φ (s₂ * r₁ + s₁ * r₂) := by
          rw [map_add, map_mul, map_mul, map_mul, ← hr₁, ← hr₂]
          ring
        have hmul : ρ₀ (s₁ * s₂) * (ψFun a + ψFun b) = ρ₀ (s₂ * r₁ + s₁ * r₂) := by
          rw [map_add, map_mul, map_mul, map_mul]
          calc
            ρ₀ s₁ * ρ₀ s₂ * (ψFun a + ψFun b)
                = ρ₀ s₂ * (ρ₀ s₁ * ψFun a) + ρ₀ s₁ * (ρ₀ s₂ * ψFun b) := by ring
            _ = ρ₀ s₂ * ρ₀ r₁ + ρ₀ s₁ * ρ₀ r₂ := by
                  rw [hψFun a s₁ r₁ hs₁ hr₁, hψFun b s₂ r₂ hs₂ hr₂]
        exact (hψ_ext (mul_ne_zero hs₁ hs₂) hadd hmul).symm
      map_mul' := fun a b ↦ by
        obtain ⟨s₁, hs₁, r₁, hr₁⟩ := hφ_birat a
        obtain ⟨s₂, hs₂, r₂, hr₂⟩ := hφ_birat b
        have hmulA : φ (s₁ * s₂) * (a * b) = φ (r₁ * r₂) := by
          rw [map_mul, map_mul, ← hr₁, ← hr₂]
          ring
        have hmulY : ρ₀ (s₁ * s₂) * (ψFun a * ψFun b) = ρ₀ (r₁ * r₂) := by
          rw [map_mul, map_mul]
          calc
            ρ₀ s₁ * ρ₀ s₂ * (ψFun a * ψFun b)
                = (ρ₀ s₁ * ψFun a) * (ρ₀ s₂ * ψFun b) := by ring
            _ = ρ₀ r₁ * ρ₀ r₂ := by rw [hψFun a s₁ r₁ hs₁ hr₁, hψFun b s₂ r₂ hs₂ hr₂]
        exact (hψ_ext (mul_ne_zero hs₁ hs₂) hmulA hmulY).symm }
  have hψ_comp : ψRing.comp φ = ρ₀ := by
    ext r
    exact (hψ_ext (r := r) one_ne_zero (by simp) (by simp)).symm
  -- Step 3: Induce `π_A : Y₀ ⟶ Spec A` with `π_A ≫ f = π₀` and lift both ways via `blowupLift`.
  let π_A : Y₀ ⟶ Spec (.of A) :=
    ΓSpec.adjunction.homEquiv Y₀ (op (.of A)) (CommRingCat.ofHom ψRing).op
  have hπA_app : (Scheme.ΓSpecIso (.of A)).inv ≫ π_A.appTop = CommRingCat.ofHom ψRing :=
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom ψRing)
  have hπA_f : π_A ≫ f = π₀ := by
    refine ext_to_Spec ?_
    change (Scheme.ΓSpecIso (.of R₀)).inv ≫ (π_A ≫ f).appTop =
      (Scheme.ΓSpecIso (.of R₀)).inv ≫ π₀.appTop
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    have hnat : (Scheme.ΓSpecIso (.of R₀)).inv ≫ f.appTop =
        CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of A)).inv :=
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
    rw [hnat, Category.assoc, hπA_app]
    ext r
    exact congrArg (fun g : R₀ →+* Γ(Y₀, ⊤) ↦ g r) hψ_comp
  have hIA_cartier : (I_A.comap π_A).IsEffectiveCartier := by
    rw [← hI_comap, ← Scheme.IdealSheafData.comap_comp, hπA_f]
    exact I₀.isEffectiveCartier_comap_blowupToBase
  have hI₀_cartier : (I₀.comap (π_W ≫ f)).IsEffectiveCartier := by
    rw [Scheme.IdealSheafData.comap_comp, hI_comap]
    exact I_A.isEffectiveCartier_comap_blowupToBase
  let α : Y₀ ⟶ W := I_A.blowupLift π_A hIA_cartier
  let β : W ⟶ Y₀ := I₀.blowupLift (π_W ≫ f) hI₀_cartier
  have hα_comp : α ≫ π_W = π_A := I_A.blowupLift_blowupToBase π_A hIA_cartier
  have hβ_comp : β ≫ π₀ = π_W ≫ f := I₀.blowupLift_blowupToBase (π_W ≫ f) hI₀_cartier
  have hαβ : α ≫ β = 𝟙 Y₀ := by
    refine I₀.blowup_hom_ext ?_ ?_
    · rw [Category.assoc, hβ_comp, ← Category.assoc, hα_comp, hπA_f, Category.id_comp]
    · rw [Category.assoc, hβ_comp, ← Category.assoc, hα_comp, hπA_f]
      exact I₀.isEffectiveCartier_comap_blowupToBase
  have hβ_πA : β ≫ π_A = π_W := by
    refine ext_to_Spec ?_
    change (Scheme.ΓSpecIso (.of A)).inv ≫ (β ≫ π_A).appTop =
      (Scheme.ΓSpecIso (.of A)).inv ≫ π_W.appTop
    let g₁ : A →+* Γ(W, ⊤) := ((Scheme.ΓSpecIso (.of A)).inv ≫ (β ≫ π_A).appTop).hom
    have hcomp_eq : g₁.comp φ = ρ_W.comp φ := by
      have hcomm : (β ≫ π_A) ≫ f = π_W ≫ f := by
        rw [Category.assoc, hπA_f, hβ_comp]
      have happ := congrArg (fun u : W ⟶ Spec (.of R₀) ↦
        ((Scheme.ΓSpecIso (.of R₀)).inv ≫ u.appTop).hom) hcomm
      have hnat : (Scheme.ΓSpecIso (.of R₀)).inv ≫ f.appTop =
          CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of A)).inv :=
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
      ext r
      have h1 : g₁ (φ r) = ((Scheme.ΓSpecIso (.of R₀)).inv ≫ ((β ≫ π_A) ≫ f).appTop) r := by
        rw [Scheme.Hom.comp_appTop (β ≫ π_A) f, ← Category.assoc, hnat, Category.assoc]
        rfl
      have h2 : ρ_W (φ r) = ((Scheme.ΓSpecIso (.of R₀)).inv ≫ (π_W ≫ f).appTop) r := by
        rw [Scheme.Hom.comp_appTop π_W f, ← Category.assoc, hnat, Category.assoc]
        rfl
      rw [RingHom.comp_apply, RingHom.comp_apply, h1, h2]
      exact congrArg (fun h : R₀ →+* Γ(W, ⊤) ↦ h r) happ
    ext a
    change g₁ a = ρ_W a
    obtain ⟨s, hs, r, hsr⟩ := hφ_birat a
    have hρWφ_ne : ρ_W (φ s) ≠ 0 := by
      intro h
      have h1 : φ s = 0 := hρW_inj (h.trans (map_zero ρ_W).symm)
      exact hs (hφ_inj (h1.trans (map_zero φ).symm))
    have hg₁_eq : g₁ (φ s) = ρ_W (φ s) :=
      congrArg (fun h : R₀ →+* Γ(W, ⊤) ↦ h s) hcomp_eq
    have hg₁_r : g₁ (φ r) = ρ_W (φ r) :=
      congrArg (fun h : R₀ →+* Γ(W, ⊤) ↦ h r) hcomp_eq
    apply mul_left_cancel₀ hρWφ_ne
    calc
      ρ_W (φ s) * g₁ a = g₁ (φ s) * g₁ a := by rw [hg₁_eq]
      _ = g₁ (φ s * a) := (map_mul g₁ _ _).symm
      _ = g₁ (φ r) := by rw [hsr]
      _ = ρ_W (φ r) := hg₁_r
      _ = ρ_W (φ s * a) := by rw [hsr]
      _ = ρ_W (φ s) * ρ_W a := map_mul ρ_W _ _
  have hβα : β ≫ α = 𝟙 W := by
    refine I_A.blowup_hom_ext ?_ ?_
    · rw [Category.assoc, hα_comp, hβ_πA, Category.id_comp]
    · rw [Category.assoc, hα_comp, hβ_πA]
      exact I_A.isEffectiveCartier_comap_blowupToBase
  exact ⟨⟨β, α, hβα, hαβ⟩, hβ_comp⟩

/-- Corollary of `exists_blowupIso_of_integral_birational_regular`: regularity and Krull dimension
transfer from `Bl_{J₀}(Spec R₀)` to `Bl_{J₀ A}(Spec A)` along an injective birational integral
extension `φ : R₀ →+* A`. -/
theorem isRegular_and_dim_blowup_of_integral_birational_regular
    {R₀ A : Type u} [CommRing R₀] [IsDomain R₀] [CommRing A] [IsDomain A]
    (φ : R₀ →+* A) (hφ_inj : Function.Injective φ) (hφ_int : φ.IsIntegral)
    (hφ_birat : ∀ a : A, ∃ s : R₀, s ≠ 0 ∧ ∃ r : R₀, φ s * a = φ r)
    (J₀ : Ideal R₀) (hJ₀ : J₀ ≠ ⊥)
    (hreg : IsRegular (Scheme.IdealSheafData.ofIdealTop
      (J₀.map (Scheme.ΓSpecIso (.of R₀)).inv.hom)).blowup)
    (hdim : topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
      (J₀.map (Scheme.ΓSpecIso (.of R₀)).inv.hom)).blowup ≤ 2) :
    IsRegular (Scheme.IdealSheafData.ofIdealTop
      ((J₀.map φ).map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ∧
    topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
      ((J₀.map φ).map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ≤ 2 := by
  obtain ⟨e, -⟩ :=
    exists_blowupIso_of_integral_birational_regular φ hφ_inj hφ_int hφ_birat J₀ hJ₀ hreg
  refine ⟨?_, ?_⟩
  · exact IsRegular.of_isOpenImmersion e.hom
  · rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
    exact hdim

end BirationalIntegralBlowup

/-! ### 2. Support-Tracked Collapse of Point-Blowup Towers -/

section SupportTrackedCollapse

/-- Restricting a composite morphism `g ≫ p` to an open `U` factors through `g ∣_ (p ⁻¹ᵁ U)` and
`p ∣_ U`; hence if both `(g ≫ p) ∣_ U` and `p ∣_ U` are isomorphisms, then `g ∣_ (p ⁻¹ᵁ U)` is also
an isomorphism. -/
private lemma isIso_morphismRestrict_left_of_comp {Z W Y : Scheme.{u}}
    (g : Z ⟶ W) (p : W ⟶ Y) (U : Y.Opens)
    [hgp : IsIso ((g ≫ p) ∣_ U)] [IsIso (p ∣_ U)] :
    IsIso (g ∣_ (p ⁻¹ᵁ U)) := by
  have h1 : IsIso ((g ∣_ (p ⁻¹ᵁ U)) ≫ (p ∣_ U)) := by
    rwa [morphismRestrict_comp] at hgp
  exact IsIso.of_isIso_comp_right (g ∣_ (p ⁻¹ᵁ U)) (p ∣_ U)

/-- **Support-tracked collapse of a point-blowup tower**: if `f : Z ⟶ Y` is a point-blowup tower
over a Noetherian scheme `Y` and `f ∣_ U` is an isomorphism over an open `U ⊆ Y`, then `f`
collapses to a single blowup `M.blowup` whose center support `M.support` is contained in `Uᶜ`. -/
theorem IsPointBlowupTower.exists_single_blowup_iso_support_subset
    {n : ℕ} {Z Y : Scheme.{u}} [IsNoetherian Y] {f : Z ⟶ Y}
    (hf : IsPointBlowupTower n f) (U : Y.Opens) [IsIso (f ∣_ U)] :
    ∃ (M : Y.IdealSheafData) (e : Z ≅ M.blowup),
      e.hom ≫ M.blowupToBase = f ∧ (M.support : Set Y) ⊆ (U : Set Y)ᶜ := by
  suffices hmain : ∀ [IsNoetherian Y] (U : Y.Opens) [IsIso (f ∣_ U)],
      ∃ (M : Y.IdealSheafData) (e : Z ≅ M.blowup),
        e.hom ≫ M.blowupToBase = f ∧ (M.support : Set Y) ⊆ (U : Set Y)ᶜ from hmain U
  clear ‹IsNoetherian Y› ‹IsIso (f ∣_ U)› U
  induction hf with
  | @zero Z₀ Y₀ f₀ hf₀ =>
    intro hNoeth U _
    have htop : (⊤ : Y₀.IdealSheafData).IsEffectiveCartier :=
      Scheme.IdealSheafData.isEffectiveCartier_top Y₀
    have : IsIso (⊤ : Y₀.IdealSheafData).blowupToBase :=
      ((⊤ : Y₀.IdealSheafData).isIso_blowupToBase_iff).mpr htop
    refine ⟨⊤, asIso f₀ ≪≫ (asIso (⊤ : Y₀.IdealSheafData).blowupToBase).symm, ?_, ?_⟩
    · simp
    · simp
  | @succ m Z₀ Y₀ _ hdim y hy g hg ih =>
    intro hNoeth U _
    let hyc : IsClosed ({y} : Set Y₀) := isClosed_singleton_of_coheight_eq_two hdim hy
    let Py : Y₀.IdealSheafData := pointIdeal Y₀ y hyc
    let πy := Py.blowupToBase
    have hy_not_U : y ∉ U := by
      intro hyU
      obtain ⟨z₁, z₂, hne, hz₁, hz₂⟩ := exists_ne_pointBlowupToBase_eq hdim hy
      obtain ⟨w₁, hw₁⟩ := hg.surjective z₁
      obtain ⟨w₂, hw₂⟩ := hg.surjective z₂
      have hw₁U : w₁ ∈ (g ≫ πy) ⁻¹ᵁ U := by
        change πy (g w₁) ∈ U
        rw [hw₁, hz₁]
        exact hyU
      have hw₂U : w₂ ∈ (g ≫ πy) ⁻¹ᵁ U := by
        change πy (g w₂) ∈ U
        rw [hw₂, hz₂]
        exact hyU
      have hinj : Function.Injective ((g ≫ πy) ∣_ U) :=
        (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso ((g ≫ πy) ∣_ U)))).injective
      have hmap_eq : ((g ≫ πy) ∣_ U) ⟨w₁, hw₁U⟩ = ((g ≫ πy) ∣_ U) ⟨w₂, hw₂U⟩ := by
        apply U.ι.isOpenEmbedding.injective
        have h1 := congrArg (fun φ : ((g ≫ πy) ⁻¹ᵁ U : Scheme.{u}) ⟶ Y₀ ↦ φ ⟨w₁, hw₁U⟩)
          (morphismRestrict_ι (g ≫ πy) U)
        have h2 := congrArg (fun φ : ((g ≫ πy) ⁻¹ᵁ U : Scheme.{u}) ⟶ Y₀ ↦ φ ⟨w₂, hw₂U⟩)
          (morphismRestrict_ι (g ≫ πy) U)
        change (((g ≫ πy) ∣_ U) ≫ U.ι) ⟨w₁, hw₁U⟩ = (((g ≫ πy) ∣_ U) ≫ U.ι) ⟨w₂, hw₂U⟩
        rw [h1, h2]
        change πy (g w₁) = πy (g w₂)
        rw [hw₁, hw₂, hz₁, hz₂]
      have hw_eq : w₁ = w₂ := congrArg Subtype.val (hinj hmap_eq)
      exact hne (by rw [← hw₁, ← hw₂, hw_eq])
    have hdisj : Disjoint (U : Set Y₀) (Py.support : Set Y₀) := by
      rw [support_pointIdeal]
      exact Set.disjoint_singleton_right.mpr hy_not_U
    have : IsIso (πy ∣_ U) :=
      IsBlowupAlong.isIso_morphismRestrict_of_disjoint_support Py πy hdisj
    have : IsIso (g ∣_ (πy ⁻¹ᵁ U)) := isIso_morphismRestrict_left_of_comp g πy U
    have : IsProper πy := (isModification_pointBlowupToBase hdim hy).toIsProper
    have : IsNoetherian Py.blowup := isNoetherian_of_finiteType πy
    obtain ⟨M', e', he'_comp, hM'_supp⟩ := ih (πy ⁻¹ᵁ U)
    obtain ⟨M, eM, heM_comp, hM_supp⟩ := exists_blowup_collapse Py M'
    refine ⟨M, e' ≪≫ eM, ?_, ?_⟩
    · rw [Iso.trans_hom, Category.assoc, heM_comp, ← Category.assoc, he'_comp]
    · rw [hM_supp, support_pointIdeal]
      rintro x (rfl | ⟨z, hz, rfl⟩)
      · exact hy_not_U
      · exact hM'_supp hz

end SupportTrackedCollapse

/-! ### 3. Algebraic Colon Trick and Primary-Center Reduction (Part 1A) -/

section PrimaryCenterReduction

/-- In a Noetherian local domain `A` of Krull dimension `≤ 2`, every prime ideal
`p ≠ maximalIdeal A` has height `≤ 1`. -/
private lemma height_le_one_of_ne_maximalIdeal {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (hdimA : ringKrullDim A ≤ 2) {p : Ideal A} [hp : p.IsPrime]
    (hne : p ≠ IsLocalRing.maximalIdeal A) : p.height ≤ 1 := by
  have hlt : p < IsLocalRing.maximalIdeal A :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) hne
  have hht_lt : p.height < (IsLocalRing.maximalIdeal A).height :=
    Ideal.height_strict_mono_of_isPrime hlt
  have hmax_le : ((IsLocalRing.maximalIdeal A).height : WithBot ℕ∞) ≤ 2 := by
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact hdimA
  have hmax_le' : (IsLocalRing.maximalIdeal A).height ≤ 2 := WithBot.coe_le_coe.mp hmax_le
  have hht_lt_two : p.height < 2 := lt_of_lt_of_le hht_lt hmax_le'
  rcases eq_or_ne p.height ⊤ with htop | hne_top
  · rw [htop] at hht_lt_two
    exact absurd hht_lt_two (not_lt_of_ge le_top)
  · lift p.height to ℕ using hne_top with k hk
    have hk_lt : k < 2 := by
      have : (k : ℕ∞) < (2 : ℕ) := by simpa [← hk] using hht_lt_two
      exact Nat.cast_lt.mp this
    exact_mod_cast Nat.le_of_lt_succ hk_lt

/-- **Algebraic colon trick**: for a 2D normal Noetherian local domain `(A, 𝔪)`, a nonzero ideal
`J₁ : Ideal A`, and a nonzero element `a ∈ J₁`, setting `D' := (a) : J₁` and
`K₀ := (D' * J₁) : (a)` yields `(a) * K₀ = D' * J₁` with `V(K₀) ⊆ {𝔪}`. Moreover, if `K₀ = ⊤`
then `J₁` is principal; otherwise `K₀` is `𝔪`-primary. -/
theorem algebraic_colon_trick {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A] (hdimA : ringKrullDim A ≤ 2)
    (J₁ : Ideal A) {a : A} (ha_ne : a ≠ 0) (ha_mem : a ∈ J₁) :
    let D' : Ideal A := (Ideal.span {a}).colon J₁
    let K₀ : Ideal A := (D' * J₁).colon (Ideal.span {a})
    Ideal.span {a} * K₀ = D' * J₁ ∧
      a ∈ D' ∧
      (∀ p : Ideal A, p.IsPrime → K₀ ≤ p → p = IsLocalRing.maximalIdeal A) ∧
      (K₀ = ⊤ → ∃ b : A, J₁ = Ideal.span {b}) ∧
      (K₀ ≠ ⊤ → K₀ ≤ IsLocalRing.maximalIdeal A ∧
        ∃ N : ℕ, IsLocalRing.maximalIdeal A ^ N ≤ K₀) := by
  intro D' K₀
  have hDJ_le : D' * J₁ ≤ Ideal.span {a} := by
    rw [Ideal.mul_le]
    intro d hd b hb
    have hmul : d * b ∈ Ideal.span {a} := by
      simpa [smul_eq_mul, mul_comm] using (Submodule.mem_colon.mp hd) b hb
    exact hmul
  have haK₀ : Ideal.span {a} * K₀ = D' * J₁ := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      have hay : a * y ∈ D' * J₁ := by
        simpa [smul_eq_mul, mul_comm] using
          (Submodule.mem_colon.mp hy) a (Ideal.subset_span (Set.mem_singleton a))
      have : a * c * y = c * (a * y) := by ring
      rw [this]
      exact (D' * J₁).mul_mem_left c hay
    · intro y hy
      have hy_a : y ∈ Ideal.span {a} := hDJ_le hy
      rw [Ideal.mem_span_singleton] at hy_a
      rcases hy_a with ⟨c, rfl⟩
      have hc : c ∈ K₀ := by
        rw [Submodule.mem_colon]
        intro x hx
        rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hx
        rcases hx with ⟨r, rfl⟩
        have : c • (a * r) = r * (a * c) := by rw [smul_eq_mul]; ring
        rw [this]
        exact (D' * J₁).mul_mem_left r hy
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton a)) hc
  have ha_D' : a ∈ D' := by
    rw [Submodule.mem_colon]
    intro b _
    rw [smul_eq_mul, Ideal.mem_span_singleton]
    exact ⟨b, rfl⟩
  have hK₀_primes : ∀ p : Ideal A, p.IsPrime → K₀ ≤ p → p = IsLocalRing.maximalIdeal A := by
    intro p hp hK₀p
    by_contra hne
    have hht : p.height ≤ 1 := height_le_one_of_ne_maximalIdeal hdimA hne
    let Ap := Localization.AtPrime p
    let ι : A →+* Ap := algebraMap A Ap
    have hι_inj : Function.Injective ι :=
      IsLocalization.injective Ap p.primeCompl_le_nonZeroDivisors
    have hPID : IsPrincipalIdealRing Ap :=
      IsLocalization.AtPrime.isPrincipalIdealRing_of_height_le_one hht Ap
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (J₁.map ι)
    have hg_span : J₁.map ι = Ideal.span ({g} : Set Ap) := hg
    -- Write `g = ι b₀ / ι t₀` with `b₀ ∈ J₁` and `t₀ ∉ p`.
    have hg_mem : g ∈ J₁.map ι := hg_span ▸ Ideal.subset_span (Set.mem_singleton g)
    obtain ⟨b₀, hb₀, t₀, ht₀, hgt₀⟩ :
        ∃ b₀ ∈ J₁, ∃ t₀ : A, t₀ ∉ p ∧ ι t₀ * g = ι b₀ := by
      rw [IsLocalization.mem_map_algebraMap_iff p.primeCompl Ap] at hg_mem
      rcases hg_mem with ⟨⟨b₀, ⟨t₀, ht₀⟩⟩, hbt⟩
      refine ⟨b₀.1, b₀.2, t₀, ht₀, ?_⟩
      simpa [ι, mul_comm] using hbt
    -- Since `a ∈ J₁`, write `ι a = g * c` in `Ap`, and `c = ι d / ι t₁` with `t₁ ∉ p`.
    have ha_span : ι a ∈ Ideal.span ({g} : Set Ap) :=
      hg_span ▸ Ideal.mem_map_of_mem ι ha_mem
    rw [Ideal.mem_span_singleton] at ha_span
    rcases ha_span with ⟨c, hc⟩
    obtain ⟨⟨d, ⟨t₁, ht₁⟩⟩, hct₁⟩ := IsLocalization.surj p.primeCompl c
    -- Generate `J₁` by a finite set `s : Finset A`.
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J₁)
    -- For each `b ∈ s`, `ι b = g * z_b`, so `ι b * c = ι a * z_b`; clear denominators `u_b ∉ p`.
    have hclear : ∀ b : A, b ∈ s → ∃ u : A, u ∉ p ∧ ∃ w : A, u * d * b = w * a := by
      intro b hb
      have hb_J₁ : b ∈ J₁ := hs ▸ Ideal.subset_span hb
      have hb_span : ι b ∈ Ideal.span ({g} : Set Ap) :=
        hg_span ▸ Ideal.mem_map_of_mem ι hb_J₁
      rw [Ideal.mem_span_singleton] at hb_span
      rcases hb_span with ⟨z, hz⟩
      obtain ⟨⟨w, ⟨u, hu⟩⟩, hzu⟩ := IsLocalization.surj p.primeCompl z
      refine ⟨u, hu, t₁ * w, hι_inj ?_⟩
      have h1 : ι b * c = ι a * z := by
        calc
          ι b * c = (g * z) * c := by rw [hz]
          _ = (g * c) * z := by ring
          _ = ι a * z := by rw [← hc]
      have hct₁' : c * ι t₁ = ι d := hct₁
      have hzu' : z * ι u = ι w := hzu
      calc
        ι (u * d * b) = ι u * ι d * ι b := by simp only [map_mul]
        _ = ι u * (c * ι t₁) * ι b := by rw [← hct₁']
        _ = ι t₁ * ι u * (ι b * c) := by ring
        _ = ι t₁ * ι u * (ι a * z) := by rw [h1]
        _ = ι t₁ * ι a * (z * ι u) := by ring
        _ = ι t₁ * ι a * ι w := by rw [hzu']
        _ = ι (t₁ * w * a) := by simp only [map_mul]; ring
    choose uFun huFun wFun hwFun using fun b : s ↦ hclear b.1 b.2
    let U : A := ∏ b ∈ s.attach, uFun b
    have hU_not_p : U ∉ p := by
      have hmem : ∀ S : Finset s, (∏ b ∈ S, uFun b) ∉ p := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty =>
          simpa using hp.one_notMem
        | @insert b S hb ih =>
          rw [Finset.prod_insert hb]
          exact fun h ↦ (hp.mem_or_mem h).elim (huFun b) ih
      exact hmem s.attach
    have hUd_D' : U * d ∈ D' := by
      rw [Submodule.mem_colon]
      intro x hx
      rw [← hs] at hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro b hb
        let bs : s := ⟨b, hb⟩
        have hdiv : uFun bs ∣ U := Finset.dvd_prod_of_mem uFun (Finset.mem_attach s bs)
        rcases hdiv with ⟨q, hq⟩
        rw [smul_eq_mul, Ideal.mem_span_singleton]
        refine ⟨q * wFun bs, ?_⟩
        calc
          U * d * b = q * (uFun bs * d * b) := by rw [hq]; ring
          _ = q * (wFun bs * a) := by rw [hwFun bs]
          _ = a * (q * wFun bs) := by ring
      · simp
      · intro x y _ _ hx' hy'
        rw [smul_eq_mul, mul_add]
        exact (Ideal.span {a}).add_mem hx' hy'
      · intro r x _ hx'
        rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm (U * d) r, mul_assoc]
        exact (Ideal.span {a}).mul_mem_left r hx'
    have hmul_eq : (U * d) * b₀ = a * (U * t₁ * t₀) := by
      apply hι_inj
      have hct₁' : c * ι t₁ = ι d := hct₁
      calc
        ι ((U * d) * b₀) = ι U * ι d * ι b₀ := by simp only [map_mul]
        _ = ι U * (c * ι t₁) * (ι t₀ * g) := by rw [← hct₁', ← hgt₀]
        _ = (g * c) * (ι U * ι t₁ * ι t₀) := by ring
        _ = ι a * (ι U * ι t₁ * ι t₀) := by rw [← hc]
        _ = ι (a * (U * t₁ * t₀)) := by simp only [map_mul]
    have hUt_K₀ : U * t₁ * t₀ ∈ K₀ := by
      rw [Submodule.mem_colon]
      intro x hx
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨r, rfl⟩
      have : (U * t₁ * t₀) • (a * r) = r * ((U * d) * b₀) := by
        rw [smul_eq_mul, hmul_eq]; ring
      rw [this]
      exact (D' * J₁).mul_mem_left r (Ideal.mul_mem_mul hUd_D' hb₀)
    have hUt_not_p : U * t₁ * t₀ ∉ p := fun h ↦
      (hp.mem_or_mem h).elim
        (fun h1 ↦ (hp.mem_or_mem h1).elim hU_not_p ht₁) ht₀
    exact hUt_not_p (hK₀p hUt_K₀)
  refine ⟨haK₀, ha_D', hK₀_primes, ?_, ?_⟩
  · intro hK₀_top
    have ha_mem_DJ : a ∈ D' * J₁ := by
      rw [← haK₀, hK₀_top, Ideal.mul_top]
      exact Ideal.subset_span (Set.mem_singleton a)
    -- Express `a ∈ D' * J₁` via `Submodule.mul_induction_on`; on the local ring `A`, some
    -- summand `d * b = a * c` has `c` a unit, making `J₁ = (b)`.
    have hex_unit : ∃ d ∈ D', ∃ b ∈ J₁, ∃ c : A, d * b = a * c ∧ IsUnit c := by
      by_contra hno
      push Not at hno
      have hle_max : ∀ z ∈ D' * J₁,
          ∃ c ∈ IsLocalRing.maximalIdeal A, z = a * c := by
        intro z hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro d hd b hb
          have hmem : d * b ∈ Ideal.span {a} := hDJ_le (Ideal.mul_mem_mul hd hb)
          rcases Ideal.mem_span_singleton.mp hmem with ⟨c, hc⟩
          have hnot_u : ¬ IsUnit c := hno d hd b hb c hc
          exact ⟨c, (IsLocalRing.mem_maximalIdeal c).mpr hnot_u, hc⟩
        · rintro x y ⟨cx, hcx, rfl⟩ ⟨cy, hcy, rfl⟩
          exact ⟨cx + cy, (IsLocalRing.maximalIdeal A).add_mem hcx hcy, by ring⟩
      obtain ⟨c, hc_max, hca⟩ := hle_max a ha_mem_DJ
      have hc_one : c = 1 := mul_left_cancel₀ ha_ne (hca.symm.trans (mul_one a).symm)
      rw [hc_one] at hc_max
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hc_max isUnit_one)
    rcases hex_unit with ⟨d, hd, b, hb, c, hdb, hu⟩
    rcases hu with ⟨u, hu_eq⟩
    refine ⟨b, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb))⟩
    intro x hx
    have hdx : d * x ∈ Ideal.span {a} := by
      simpa [smul_eq_mul] using (Submodule.mem_colon.mp hd) x hx
    rw [Ideal.mem_span_singleton] at hdx
    rcases hdx with ⟨r, hr⟩
    have hcancel : c * x = r * b := by
      apply mul_left_cancel₀ ha_ne
      calc
        a * (c * x) = (a * c) * x := by ring
        _ = (d * b) * x := by rw [← hdb]
        _ = (d * x) * b := by ring
        _ = (a * r) * b := by rw [hr]
        _ = a * (r * b) := by ring
    rw [Ideal.mem_span_singleton]
    refine ⟨(u⁻¹ : Aˣ) * r, ?_⟩
    have hux : (u : A) * x = r * b := hu_eq ▸ hcancel
    calc
      x = ((u⁻¹ : Aˣ) : A) * ((u : A) * x) := by simp [← mul_assoc]
      _ = ((u⁻¹ : Aˣ) : A) * (r * b) := by rw [hux]
      _ = b * (((u⁻¹ : Aˣ) : A) * r) := by ring
  · intro hK₀_ne_top
    have hK₀_le : K₀ ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal hK₀_ne_top
    have hrad : K₀.radical = IsLocalRing.maximalIdeal A := by
      rw [Ideal.radical_eq_sInf]
      refine le_antisymm ?_ ?_
      · exact sInf_le ⟨hK₀_le, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
      · refine le_sInf fun p ⟨hK₀p, hp⟩ ↦ ?_
        rw [hK₀_primes p hp hK₀p]
    have hfg : (IsLocalRing.maximalIdeal A).FG := IsNoetherian.noetherian _
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (hrad.ge) hfg
    exact ⟨hK₀_le, N, hN⟩

/-- Regular base case of `LocalCompleteNormalSurfaceBlowupOracle`: every regular local domain
`(A, 𝔪)` of Krull dimension `≤ 2` admits an `𝔪`-primary ideal `K` whose blowup `Bl_K(Spec A)` is
regular of Krull dimension `≤ 2`. -/
theorem exists_primary_ideal_blowup_regular_of_isRegularLocalRing
    {A : Type u} [CommRing A] [IsRegularLocalRing A] (hdimA : ringKrullDim A ≤ 2) :
    ∃ K : Ideal A, K ≤ IsLocalRing.maximalIdeal A ∧
      (∃ N : ℕ, IsLocalRing.maximalIdeal A ^ N ≤ K) ∧
      IsRegular (Scheme.IdealSheafData.ofIdealTop
        (K.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ∧
      topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
        (K.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ≤ 2 := by
  have hRegA : IsRegularRing A := TauCeti.isRegularRing_of_isRegularLocalRing
  have hRegX : IsRegular (Spec (.of A)) := (isRegular_Spec_iff (.of A)).mpr hRegA
  have hdimX : topologicalKrullDim (Spec (.of A)) ≤ 2 := by
    change topologicalKrullDim (PrimeSpectrum A) ≤ 2
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact hdimA
  refine ⟨IsLocalRing.maximalIdeal A, le_rfl, ⟨1, by simp⟩, ?_⟩
  let Imax : (Spec (.of A)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop
      ((IsLocalRing.maximalIdeal A).map (Scheme.ΓSpecIso (.of A)).inv.hom)
  -- Split by whether `ringKrullDim A` is `0`, `1`, or `2`.
  have hmax_ht : ((IsLocalRing.maximalIdeal A).height : WithBot ℕ∞) = ringKrullDim A :=
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim
  have hle2 : (IsLocalRing.maximalIdeal A).height ≤ 2 :=
    WithBot.coe_le_coe.mp (hmax_ht.trans_le hdimA)
  have hne_top : (IsLocalRing.maximalIdeal A).height ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) hle2
  lift (IsLocalRing.maximalIdeal A).height to ℕ using hne_top with d hd
  have hd_le : d ≤ 2 := by
    have : (d : ℕ∞) ≤ (2 : ℕ) := by simpa [← hd] using hle2
    exact Nat.cast_le.mp this
  have hdim_eq : ringKrullDim A = (d : WithBot ℕ∞) := hmax_ht.symm
  interval_cases d
  · -- `ringKrullDim A = 0`: `A` is a field, so `maximalIdeal A = ⊥` and `Imax.blowup` is empty.
    have hmax_bot : IsLocalRing.maximalIdeal A = ⊥ := by
      have h0 : (IsLocalRing.maximalIdeal A).height = 0 := hd.symm
      have hmin : IsLocalRing.maximalIdeal A ∈ minimalPrimes A :=
        Ideal.height_eq_zero_iff.mp h0
      have hbot_min : minimalPrimes A = {⊥} := IsDomain.minimalPrimes_eq_singleton_bot A
      rw [hbot_min, Set.mem_singleton_iff] at hmin
      exact hmin
    have hImax_bot : Imax = ⊥ := by
      simp [Imax, hmax_bot]
    have hempty : IsEmpty Imax.blowup := by
      rw [hImax_bot]
      exact not_nonempty_iff.mp
        ((Scheme.IdealSheafData.nonempty_blowup_iff_ne_bot
          (⊥ : (Spec (.of A)).IdealSheafData)).not.mpr (not_not.mpr rfl))
    refine ⟨?_, ?_⟩
    · rw [isRegular_iff_forall_stalk]
      exact ⟨inferInstance, fun z ↦ hempty.elim z⟩
    · have : IsEmpty (IrreducibleCloseds Imax.blowup) :=
        ⟨fun C ↦ hempty.elim C.isIrreducible.nonempty.some⟩
      have : topologicalKrullDim Imax.blowup = ⊥ := by
        rw [topologicalKrullDim, Order.krullDim_eq_bot_iff]
        infer_instance
      rw [this]
      exact bot_le
  · -- `ringKrullDim A = 1`: `A` is a DVR, so `maximalIdeal A` is principal nonzero and `Imax` is
    -- effective Cartier, making `Imax.blowup ≅ Spec A`.
    have hDVR : IsDiscreteValuationRing A :=
      IsDiscreteValuationRing.of_ringKrullDim_eq_one (by simpa using hdim_eq)
    obtain ⟨ϖ, hϖ⟩ := IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal A)
    have hϖ_ne : ϖ ≠ 0 := by
      intro h0
      have hmax_bot : IsLocalRing.maximalIdeal A = ⊥ := by simpa [h0] using hϖ
      exact IsDiscreteValuationRing.not_a_field A hmax_bot
    have hϖ'_ne : (Scheme.ΓSpecIso (.of A)).inv ϖ ≠ 0 := by
      intro h
      have hinj : Function.Injective (Scheme.ΓSpecIso (.of A)).inv.hom :=
        (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of A)).inv).mp inferInstance |>.1
      exact hϖ_ne (hinj (h.trans (map_zero _).symm))
    have hImax_cartier : Imax.IsEffectiveCartier := by
      have hmap : (IsLocalRing.maximalIdeal A).map (Scheme.ΓSpecIso (.of A)).inv.hom =
          Ideal.span {(Scheme.ΓSpecIso (.of A)).inv ϖ} := by
        rw [hϖ, Ideal.map_span, Set.image_singleton]
      change (Scheme.IdealSheafData.ofIdealTop
        ((IsLocalRing.maximalIdeal A).map (Scheme.ΓSpecIso (.of A)).inv.hom)).IsEffectiveCartier
      rw [hmap]
      exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_singleton _ fun V ↦ by
        by_cases hV : (V.1 : Set (Spec (.of A))).Nonempty
        · have : Nonempty V.1 := hV.to_subtype
          have : IsDomain Γ(Spec (.of A), V.1) := IsIntegral.component_integral V.1
          have hinj : Function.Injective
              ((Spec (.of A)).presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op) :=
            map_injective_of_isIntegral (Spec (.of A)) _
          have hne : (Spec (.of A)).presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op
              ((Scheme.ΓSpecIso (.of A)).inv ϖ) ≠ 0 := fun h ↦
            hϖ'_ne (hinj (h.trans (map_zero _).symm))
          exact fun _ _ h ↦ mul_left_cancel₀ hne h
        · have hVbot : V.1 = ⊥ := by
            ext x; exact ⟨fun hx ↦ (hV ⟨x, hx⟩).elim, False.elim⟩
          have : Subsingleton Γ(Spec (.of A), V.1) := by rw [hVbot]; infer_instance
          exact fun _ _ _ ↦ Subsingleton.elim _ _
    have : IsIso Imax.blowupToBase := Imax.isIso_blowupToBase_iff.mpr hImax_cartier
    refine ⟨IsRegular.of_isOpenImmersion Imax.blowupToBase, ?_⟩
    rw [IsHomeomorph.topologicalKrullDim_eq _ Imax.blowupToBase.homeomorph.isHomeomorph]
    exact hdimX
  · -- `ringKrullDim A = 2`: `Imax = pointIdeal (Spec A) x_𝔪` at the unique closed point `x_𝔪` of
    -- coheight `2`, so `isRegular_and_dim_pointBlowup` applies directly.
    let xm : Spec (.of A) :=
      ⟨IsLocalRing.maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
    have hxm_co : Order.coheight xm = 2 := by
      have h1 : (Order.coheight xm : WithBot ℕ∞) =
          ringKrullDim ((Spec (.of A)).presheaf.stalk xm) :=
        (ringKrullDim_stalk_eq_coheight xm).symm
      have hstalk_iso := Spec.stalkIso (.of A) xm
      have h2 : ringKrullDim ((Spec (.of A)).presheaf.stalk xm) =
          ringKrullDim (Localization.AtPrime (IsLocalRing.maximalIdeal A)) :=
        ringKrullDim_eq_of_ringEquiv hstalk_iso.commRingCatIsoToRingEquiv
      have h3 : ringKrullDim (Localization.AtPrime (IsLocalRing.maximalIdeal A)) = 2 := by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height (IsLocalRing.maximalIdeal A), ← hd]
        rfl
      exact WithBot.coe_injective (h1.trans (h2.trans h3))
    let hyc : IsClosed ({xm} : Set (Spec (.of A))) :=
      isClosed_singleton_of_coheight_eq_two hdimX hxm_co
    have hImax_eq : Imax = pointIdeal (Spec (.of A)) xm hyc := by
      let e : A ≃+* Γ(Spec (.of A), ⊤) :=
        (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
      let U0 : (Spec (.of A)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
      let P : Ideal Γ(Spec (.of A), ⊤) := (U0.2.primeIdealOf ⟨xm, Opens.mem_top xm⟩).asIdeal
      have hImax_top : Imax.ideal U0 = (IsLocalRing.maximalIdeal A).map e.toRingHom := by
        change (Scheme.IdealSheafData.ofIdealTop
          ((IsLocalRing.maximalIdeal A).map (Scheme.ΓSpecIso (.of A)).inv.hom)).ideal
          ⟨⊤, isAffineOpen_top _⟩ = _
        rw [Scheme.IdealSheafData.ofIdealTop_ideal]
        simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
          Ideal.map_id]
        rfl
      have hmax_I : (Imax.ideal U0).IsMaximal := by
        rw [hImax_top]
        exact Ideal.map_isMaximal_of_equiv e
      have hlocal_R : ∀ x : Γ(Spec (.of A), ⊤), x ∉ Imax.ideal U0 → IsUnit x := by
        intro x hx
        have hx' : e.symm x ∉ IsLocalRing.maximalIdeal A := fun h ↦ by
          apply hx
          rw [hImax_top, ← e.apply_symm_apply x]
          exact Ideal.mem_map_of_mem e.toRingHom h
        simpa [e.apply_symm_apply] using
          (IsLocalRing.notMem_maximalIdeal.mp hx').map e.toRingHom
      have hxm_mem : xm ∈ (Imax.support : Set (Spec (.of A))) := by
        rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus]
        change (⟨IsLocalRing.maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ :
          PrimeSpectrum A) ∈ PrimeSpectrum.zeroLocus _
        rw [PrimeSpectrum.mem_zeroLocus]
        intro r hr
        have hr' : e r ∈ (IsLocalRing.maximalIdeal A).map e.toRingHom := hr
        obtain ⟨a, ha, ha_eq⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hr'
        exact (e.injective ha_eq) ▸ ha
      let φ : Γ(Spec (.of A), ⊤) →+* (Spec (.of A)).presheaf.stalk xm :=
        ((Spec (.of A)).presheaf.germ ⊤ xm (Opens.mem_top xm)).hom
      let : Algebra Γ(Spec (.of A), ⊤) ((Spec (.of A)).presheaf.stalk xm) := φ.toAlgebra
      have hloc : IsLocalization P.primeCompl ((Spec (.of A)).presheaf.stalk xm) :=
        U0.2.isLocalization_stalk ⟨xm, Opens.mem_top xm⟩
      have hle_P : Imax.ideal U0 ≤ P := by
        have hzero : xm ∈ (Spec (.of A)).zeroLocus (U := U0.1) (Imax.ideal U0) :=
          (Imax.mem_support_iff_of_mem (U := U0) (Opens.mem_top xm)).mp hxm_mem
        intro x hx
        by_contra hxP
        have hunit : IsUnit (φ x) := IsLocalization.map_units _ (⟨x, hxP⟩ : P.primeCompl)
        have hmem_basic : xm ∈ (Spec (.of A)).basicOpen x :=
          (Scheme.mem_basicOpen_top (Spec (.of A)) x xm).mpr hunit
        exact ((Scheme.mem_zeroLocus_iff (Spec (.of A)) _ xm).mp hzero x hx) hmem_basic
      have hP_eq : P = Imax.ideal U0 :=
        (hmax_I.eq_of_le (U0.2.primeIdealOf ⟨xm, Opens.mem_top xm⟩).isPrime.ne_top hle_P).symm
      have hφ_inj : Function.Injective φ :=
        IsLocalization.injective (M := P.primeCompl) _ fun s hs ↦
          (hlocal_R s (hP_eq ▸ hs)).mem_nonZeroDivisors
      have hφ_surj : Function.Surjective φ := by
        intro y
        obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.surj P.primeCompl y
        obtain ⟨u, hu⟩ := hlocal_R s.1 (hP_eq ▸ s.2)
        refine ⟨a * u.inv, ?_⟩
        have hmul : φ (a * u.inv) * φ s.1 = y * φ s.1 := by
          rw [← map_mul, mul_assoc, ← hu, u.inv_val, mul_one, hu]
          exact hy.symm
        have hu_s : IsUnit (φ s.1) := (hlocal_R s.1 (hP_eq ▸ s.2)).map φ
        exact hu_s.mul_right_cancel hmul
      have hmap_eq : (Imax.ideal U0).map φ =
          ((pointIdeal (Spec (.of A)) xm hyc).ideal U0).map φ := by
        rw [← Imax.stalkIdeal_eq_map_germ U0 xm (Opens.mem_top xm),
          ← (pointIdeal (Spec (.of A)) xm hyc).stalkIdeal_eq_map_germ U0 xm (Opens.mem_top xm),
          stalkIdeal_pointIdeal_self, Imax.stalkIdeal_eq_map_germ U0 xm (Opens.mem_top xm),
          ← hP_eq]
        exact IsLocalization.AtPrime.map_eq_maximalIdeal P _
      refine idealSheafData_eq_of_ideal_top ?_
      ext x
      constructor
      · intro hx
        have hmem : φ x ∈ ((pointIdeal (Spec (.of A)) xm hyc).ideal U0).map φ :=
          hmap_eq ▸ Ideal.mem_map_of_mem φ hx
        obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective φ hφ_surj).mp hmem
        exact hφ_inj hyx ▸ hy
      · intro hx
        have hmem : φ x ∈ (Imax.ideal U0).map φ :=
          hmap_eq.symm ▸ Ideal.mem_map_of_mem φ hx
        obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective φ hφ_surj).mp hmem
        exact hφ_inj hyx ▸ hy
    change IsRegular Imax.blowup ∧ topologicalKrullDim Imax.blowup ≤ 2
    rw [hImax_eq]
    exact isRegular_and_dim_pointBlowup hdimX hxm_co

/-- **Part 1A (Primary-center reduction via the algebraic colon trick)**:
Given a 2D normal Noetherian local domain `(A, 𝔪)` (`ringKrullDim A ≤ 2`), a nonzero ideal
`J₁ : Ideal A` whose blowup `Bl_{J₁}(Spec A)` is regular of Krull dimension `≤ 2`, and the
regular-surface principalization oracle (which only blows up outside the Cartier locus), there
exists an `𝔪`-primary ideal `K ⊆ A` whose blowup `Bl_K(Spec A)` is regular of Krull dimension
`≤ 2`. -/
theorem exists_primary_ideal_blowup_regular_of_any_blowup_and_principalization
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A]
    (hdimA : ringKrullDim A ≤ 2)
    (J₁ : Ideal A) (hJ₁_ne : J₁ ≠ ⊥)
    (hreg₁ : IsRegular (Scheme.IdealSheafData.ofIdealTop
      (J₁.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup)
    (hdim₁ : topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
      (J₁.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ≤ 2)
    (hprinc : ∀ (Y : Scheme.{u}) [IsRegular Y] [Y.IsSeparated] [IsNoetherian Y]
      (_ : topologicalKrullDim Y ≤ 2) (I : Y.IdealSheafData)
      (_ : Dense (I.support.compl : Set Y)),
      ∃ (n : ℕ) (Z : Scheme.{u}) (h : Z ⟶ Y),
        IsPointBlowupTower n h ∧ (I.comap h).IsEffectiveCartier ∧
        (∀ U : Y.Opens, (I.comap U.ι).IsEffectiveCartier → IsIso (h ∣_ U))) :
    ∃ K : Ideal A, K ≤ IsLocalRing.maximalIdeal A ∧
      (∃ N : ℕ, IsLocalRing.maximalIdeal A ^ N ≤ K) ∧
      IsRegular (Scheme.IdealSheafData.ofIdealTop
        (K.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ∧
      topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
        (K.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ≤ 2 := by
  -- Pick a nonzero element `a ∈ J₁` and form `D' := (a) : J₁`, `K₀ := (D' * J₁) : (a)`.
  have hex_a : ∃ a ∈ J₁, a ≠ 0 := by
    by_contra h
    push Not at h
    exact hJ₁_ne (le_antisymm (fun x hx ↦ Ideal.mem_bot.mpr (h x hx)) bot_le)
  rcases hex_a with ⟨a, ha_mem, ha_ne⟩
  let D' : Ideal A := (Ideal.span {a}).colon J₁
  let K₀ : Ideal A := (D' * J₁).colon (Ideal.span {a})
  obtain ⟨haK₀, ha_D', hK₀_primes, hK₀_top_princ, hK₀_ne_top⟩ :=
    algebraic_colon_trick hdimA J₁ ha_ne ha_mem
  let I₁ : (Spec (.of A)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (J₁.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let Y₁ : Scheme.{u} := I₁.blowup
  let π₁ : Y₁ ⟶ Spec (.of A) := I₁.blowupToBase
  have hI₁_ne : I₁ ≠ ⊥ := ofIdealTop_spec_ne_bot hJ₁_ne
  have hY₁_int : IsIntegral Y₁ := Scheme.IdealSheafData.isIntegral_blowup I₁ hI₁_ne
  have hX_noeth : IsNoetherian (Spec (.of A)) := inferInstance
  -- Helper: any nonzero element `b ∈ A` generates an effective Cartier ideal sheaf on `Spec A`,
  -- and its pullback to any integral scheme via a section-injective map is effective Cartier.
  have hcartier_span : ∀ (W : Scheme.{u}) [IsIntegral W] (p : W ⟶ Spec (.of A))
      (_ : Function.Injective p.appTop) (b : A) (_ : b ≠ 0),
      ((Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {b}).map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap p).IsEffectiveCartier := by
    intro W _ p hp_inj b hb_ne
    rw [Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_map, Ideal.map_span,
      Set.image_singleton]
    have hb_top_ne : (p.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom) b ≠ 0 := by
      intro h
      have hΓ_inj : Function.Injective (Scheme.ΓSpecIso (.of A)).inv.hom :=
        (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of A)).inv).mp inferInstance |>.1
      have h1 : (Scheme.ΓSpecIso (.of A)).inv.hom b = 0 := hp_inj (h.trans (map_zero _).symm)
      exact hb_ne (hΓ_inj (h1.trans (map_zero _).symm))
    exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_singleton _ fun V ↦ by
      by_cases hV : (V.1 : Set W).Nonempty
      · have : Nonempty V.1 := hV.to_subtype
        have : IsDomain Γ(W, V.1) := IsIntegral.component_integral V.1
        have hres_inj : Function.Injective (W.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op) :=
          map_injective_of_isIntegral W _
        have hne : W.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op
            ((p.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom) b) ≠ 0 := fun h ↦
          hb_top_ne (hres_inj (h.trans (map_zero _).symm))
        exact fun _ _ h ↦ mul_left_cancel₀ hne h
      · have hVbot : V.1 = ⊥ := by
          ext x; exact ⟨fun hx ↦ (hV ⟨x, hx⟩).elim, False.elim⟩
        have : Subsingleton Γ(W, V.1) := by rw [hVbot]; infer_instance
        exact fun _ _ _ ↦ Subsingleton.elim _ _
  -- Case split: if `K₀ = ⊤`, then `J₁` is principal, so `Spec A ≅ Y₁` is already regular!
  by_cases htop : K₀ = ⊤
  · obtain ⟨b, hb_eq⟩ := hK₀_top_princ htop
    have hb_ne : b ≠ 0 := by
      intro h0
      exact hJ₁_ne (by simpa [h0] using hb_eq)
    have hI₁_cartier : I₁.IsEffectiveCartier := by
      have h := hcartier_span (Spec (.of A)) (𝟙 (Spec (.of A))) Function.injective_id b hb_ne
      simpa [I₁, hb_eq] using h
    have : IsIso π₁ := I₁.isIso_blowupToBase_iff.mpr hI₁_cartier
    have hRegX : IsRegular (Spec (.of A)) := IsRegular.of_isOpenImmersion (inv π₁)
    have hRegA : IsRegularRing A := (isRegular_Spec_iff (.of A)).mp hRegX
    have hRegLoc : IsRegularLocalRing A := by
      have hloc_reg := hRegA.isRegularLocalRing_localization (IsLocalRing.maximalIdeal A)
      exact IsRegularLocalRing.of_ringEquiv
        (IsLocalization.atUnits (S := Localization.AtPrime (IsLocalRing.maximalIdeal A))
          A (IsLocalRing.maximalIdeal A).primeCompl
          (fun x hx ↦ not_not.mp (mt (IsLocalRing.mem_maximalIdeal x).mpr hx))).toRingEquiv.symm
    exact exists_primary_ideal_blowup_regular_of_isRegularLocalRing hdimA
  -- Main case: `K₀ ≠ ⊤`, so `K₀` is `𝔪`-primary with `I₁ * I_D' = I_a * I_K₀`.
  obtain ⟨hK₀_le, N₀, hK₀_pow⟩ := hK₀_ne_top htop
  let I_D' : (Spec (.of A)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (D'.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let I_K₀ : (Spec (.of A)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (K₀.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let I_a : (Spec (.of A)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop ((Ideal.span {a}).map (Scheme.ΓSpecIso (.of A)).inv.hom)
  have hIa_cartier : I_a.IsEffectiveCartier := by
    simpa [I_a] using hcartier_span (Spec (.of A)) (𝟙 (Spec (.of A))) Function.injective_id a ha_ne
  have hmul_eq : I₁ * I_D' = I_a * I_K₀ := by
    simp only [I₁, I_D', I_a, I_K₀, ← Scheme.IdealSheafData.ofIdealTop_mul, ← Ideal.map_mul,
      mul_comm J₁ D']
    exact congrArg (fun J : Ideal A ↦ Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso (.of A)).inv.hom)) haK₀.symm
  have hI_K₀_supp : (I_K₀.support : Set (Spec (.of A))) =
      {⟨IsLocalRing.maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩} := by
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus]
    ext q
    simp only [PrimeSpectrum.mem_zeroLocus]
    constructor
    · intro hq
      have hle : K₀ ≤ q.asIdeal := fun r hr ↦ by
        simpa using hq (Ideal.mem_map_of_mem _ hr)
      exact PrimeSpectrum.ext (hK₀_primes q.asIdeal q.isPrime hle)
    · rintro rfl r hr
      have hr' : (Scheme.ΓSpecIso (.of A)).inv r ∈ K₀.map (Scheme.ΓSpecIso (.of A)).inv.hom := hr
      have hsurj : Function.Surjective (Scheme.ΓSpecIso (.of A)).inv.hom :=
        (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of A)).inv).mp inferInstance |>.2
      have hinj : Function.Injective (Scheme.ΓSpecIso (.of A)).inv.hom :=
        (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of A)).inv).mp inferInstance |>.1
      obtain ⟨x, hx, hxr⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hr'
      have hrx : r = x := (hinj hxr).symm
      rw [hrx]
      exact hK₀_le hx
  let I_D : Y₁.IdealSheafData := I_D'.comap π₁
  have hπ₁_inj : Function.Injective π₁.appTop := injective_blowupToBase_appTop I₁ hI₁_ne
  have hID_ne : I_D ≠ ⊥ := by
    intro hbot
    obtain ⟨y⟩ := ‹IsIntegral Y₁›.nonempty
    obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
    have hV_ne : Nonempty V := ⟨⟨y, hyV⟩⟩
    have hres_inj : Function.Injective (Y₁.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) :=
      map_injective_of_isIntegral Y₁ _
    have hΓ_inj : Function.Injective (Scheme.ΓSpecIso (.of A)).inv.hom :=
      (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of A)).inv).mp inferInstance |>.1
    have hmem_V : Y₁.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        (π₁.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) ∈ I_D.ideal ⟨V, hV⟩ := by
      have hID_eq : I_D = Scheme.IdealSheafData.ofIdealTop
          ((D'.map (Scheme.ΓSpecIso (.of A)).inv.hom).map π₁.appTop.hom) :=
        Scheme.IdealSheafData.comap_ofIdealTop _ π₁
      rw [hID_eq, Scheme.IdealSheafData.ofIdealTop_ideal]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha_D'))
    rw [hbot] at hmem_V
    have hzero : Y₁.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        (π₁.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) = 0 := by
      simpa using hmem_V
    have h1 : π₁.appTop ((Scheme.ΓSpecIso (.of A)).inv a) = 0 :=
      hres_inj (hzero.trans (map_zero _).symm)
    have h2 : (Scheme.ΓSpecIso (.of A)).inv a = 0 := hπ₁_inj (h1.trans (map_zero _).symm)
    exact ha_ne (hΓ_inj (h2.trans (map_zero _).symm))
  have hID_dense : Dense (I_D.support.compl : Set Y₁) := by
    have hsupp_ne : (I_D.support : Set Y₁) ≠ Set.univ := fun huniv ↦
      hID_ne (I_D.support_eq_top_iff.mp (SetLike.ext' huniv))
    exact I_D.support.compl.isOpen.dense (Set.nonempty_compl.mpr hsupp_ne)
  -- `Y₁` is regular, separated, and Noetherian of dim `≤ 2`.
  have : I₁.sheaf.IsFiniteType := inferInstance
  have : IsProjective π₁ := IsBlowupAlong.isProjective I₁ π₁
  have : IsProper π₁ := IsBlowupAlong.isProper I₁ π₁
  have : IsNoetherian Y₁ := isNoetherian_of_finiteType π₁
  have : Y₁.IsSeparated := by
    have hterm : terminal.from Y₁ = π₁ ≫ terminal.from (Spec (.of A)) := Subsingleton.elim _ _
    exact ⟨hterm ▸ inferInstance⟩
  -- On `U₁ := π₁ ⁻¹ᵁ I_K₀.support.compl`, `I_D` is already effective Cartier.
  let U_X : (Spec (.of A)).Opens := I_K₀.support.compl
  let U₁ : Y₁.Opens := π₁ ⁻¹ᵁ U_X
  have hIK₀_top_U₁ : I_K₀.comap (U₁.ι ≫ π₁) = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    ext z
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_bot,
      Set.mem_empty_iff_false, iff_false]
    exact z.2
  have hID_cartier_U₁ : (I_D.comap U₁.ι).IsEffectiveCartier := by
    by_cases hU₁ : (U₁ : Set Y₁).Nonempty
    · have : Nonempty U₁ := hU₁.to_subtype
      have : IsIntegral U₁ := isIntegral_of_isOpenImmersion U₁.ι
      have hU₁_inj : Function.Injective (U₁.ι ≫ π₁).appTop := by
        rw [Scheme.Hom.comp_appTop]
        have hι_inj : Function.Injective U₁.ι.appTop := by
          rw [Scheme.Hom.appTop, Scheme.Opens.ι_app]
          have : Nonempty (U₁.ι ''ᵁ U₁.ι ⁻¹ᵁ ⊤ : Y₁.Opens) :=
            let ⟨x, hx⟩ := hU₁; ⟨⟨x, ⟨⟨x, hx⟩, trivial, rfl⟩⟩⟩
          exact map_injective_of_isIntegral Y₁ _
        exact hι_inj.comp hπ₁_inj
      have hIa_U₁ : (I_a.comap (U₁.ι ≫ π₁)).IsEffectiveCartier :=
        hcartier_span U₁ (U₁.ι ≫ π₁) hU₁_inj a ha_ne
      have hmul_U₁ :
          (I₁.comap (U₁.ι ≫ π₁)) * (I_D.comap U₁.ι) = I_a.comap (U₁.ι ≫ π₁) := by
        calc
          (I₁.comap (U₁.ι ≫ π₁)) * (I_D.comap U₁.ι)
              = (I₁.comap (U₁.ι ≫ π₁)) * (I_D'.comap (U₁.ι ≫ π₁)) := by
                change (I₁.comap (U₁.ι ≫ π₁)) * ((I_D'.comap π₁).comap U₁.ι) = _
                rw [← Scheme.IdealSheafData.comap_comp]
          _ = (I₁ * I_D').comap (U₁.ι ≫ π₁) := (Scheme.IdealSheafData.comap_mul _ _ _).symm
          _ = (I_a * I_K₀).comap (U₁.ι ≫ π₁) := by rw [hmul_eq]
          _ = (I_a.comap (U₁.ι ≫ π₁)) * (I_K₀.comap (U₁.ι ≫ π₁)) :=
                Scheme.IdealSheafData.comap_mul _ _ _
          _ = (I_a.comap (U₁.ι ≫ π₁)) * ⊤ := by rw [hIK₀_top_U₁]
          _ = I_a.comap (U₁.ι ≫ π₁) := by rw [Scheme.IdealSheafData.mul_top]
      rw [← hmul_U₁, Scheme.IdealSheafData.isEffectiveCartier_mul_iff] at hIa_U₁
      exact hIa_U₁.2
    · have hempty : IsEmpty U₁ := not_nonempty_iff.mp fun ⟨x⟩ ↦ hU₁ ⟨x.1, x.2⟩
      have htop_U₁ : I_D.comap U₁.ι = ⊤ := by
        rw [← Scheme.IdealSheafData.support_eq_bot_iff]
        ext x; exact hempty.elim x
      rw [htop_U₁]
      exact Scheme.IdealSheafData.isEffectiveCartier_top _
  -- Apply regular-surface principalization `hprinc` to `(Y₁, I_D)`.
  obtain ⟨n, Z, h, hh_tower, hh_cartier, hh_iso_U⟩ := hprinc Y₁ hdim₁ I_D hID_dense
  have hh_iso_U₁ : IsIso (h ∣_ U₁) := hh_iso_U U₁ hID_cartier_U₁
  have hZ_reg_dim : IsRegular Z ∧ topologicalKrullDim Z ≤ 2 := hh_tower.isRegular_and_dim hdim₁
  -- Collapse `h : Z ⟶ Y₁` to a single blowup `M.blowup` with `M.support ⊆ U₁ᶜ`.
  obtain ⟨M, eM, heM_comp, hM_supp⟩ := hh_tower.exists_single_blowup_iso_support_subset U₁
  -- Step 1: `(I_D.comap M.blowupToBase)` is effective Cartier, so
  -- `M.blowup ≅ (I_D.comap M.blowupToBase).blowup`.
  have hID_M_cartier : (I_D.comap M.blowupToBase).IsEffectiveCartier := by
    have heq : I_D.comap M.blowupToBase = (I_D.comap h).comap eM.inv := by
      rw [← Scheme.IdealSheafData.comap_comp I_D eM.inv h, ← heM_comp, ← Category.assoc,
        eM.inv_hom_id, Category.id_comp]
    rw [heq]
    exact hh_cartier.comap eM.inv
  have hIso_IDM : IsIso (I_D.comap M.blowupToBase).blowupToBase :=
    ((I_D.comap M.blowupToBase).isIso_blowupToBase_iff).mpr hID_M_cartier
  let e₁ : M.blowup ≅ (I_D.comap M.blowupToBase).blowup :=
    (asIso (I_D.comap M.blowupToBase).blowupToBase).symm
  -- Step 2: Swap blowup order on `Y₁` via `CenterAlgebra.iteratedBlowupSymmIso`.
  let e₂ : (I_D.comap M.blowupToBase).blowup ≅ (M.comap I_D.blowupToBase).blowup :=
    M.iteratedBlowupSymmIso I_D
  -- Step 3: Identify `I_D.blowup ≅ I_K₀.blowup` over `Spec A`.
  let e_mul : I_D.blowup ≅ (I₁ * I_D').blowup := I₁.iteratedBlowupIsoMul I_D'
  let e_eq : (I₁ * I_D').blowup ≅ (I_a * I_K₀).blowup :=
    have : IsBlowupAlong (I₁ * I_D') (I_a * I_K₀).blowupToBase :=
      IsBlowupAlong.of_eq hmul_eq.symm rfl
    IsBlowupAlong.isoOfIsBlowupAlong (I₁ * I_D') (I₁ * I_D').blowupToBase (I_a * I_K₀).blowupToBase
  let e_twist : (I_a * I_K₀).blowup ≅ I_K₀.blowup :=
    Scheme.IdealSheafData.blowupMulLeftIsoOfIsEffectiveCartier hIa_cartier I_K₀
  let e_base : I_D.blowup ≅ I_K₀.blowup := e_mul ≪≫ e_eq ≪≫ e_twist
  have he_base_comp : e_base.hom ≫ I_K₀.blowupToBase = I_D.blowupToBase ≫ π₁ := by
    have he_eq_comp : e_eq.hom ≫ (I_a * I_K₀).blowupToBase = (I₁ * I_D').blowupToBase := by
      have : IsBlowupAlong (I₁ * I_D') (I_a * I_K₀).blowupToBase :=
        IsBlowupAlong.of_eq hmul_eq.symm rfl
      exact IsBlowupAlong.isoOfIsBlowupAlong_hom_comp (I₁ * I_D')
        (I₁ * I_D').blowupToBase (I_a * I_K₀).blowupToBase
    calc
      e_base.hom ≫ I_K₀.blowupToBase
          = e_mul.hom ≫ e_eq.hom ≫ (e_twist.hom ≫ I_K₀.blowupToBase) := by
            simp only [e_base, Iso.trans_hom, Category.assoc]
      _ = e_mul.hom ≫ e_eq.hom ≫ (I_a * I_K₀).blowupToBase := by
            rw [Scheme.IdealSheafData.blowupMulLeftIsoOfIsEffectiveCartier_hom_blowupToBase]
      _ = e_mul.hom ≫ (I₁ * I_D').blowupToBase := by rw [he_eq_comp]
      _ = I_D.blowupToBase ≫ π₁ := I₁.iteratedBlowupIsoMul_hom_blowupToBase I_D'
  -- Step 4: Transport `M.comap I_D.blowupToBase` across `e_base` to `I_W` on `I_K₀.blowup`,
  -- then collapse `I_W.blowup` onto `Spec A` via `BlowupCollapse.exists_blowup_collapse`.
  let I_W : I_K₀.blowup.IdealSheafData := (M.comap I_D.blowupToBase).comap e_base.inv
  have hIW_blowup : IsBlowupAlong I_W ((M.comap I_D.blowupToBase).blowupToBase ≫ e_base.hom) :=
    IsBlowupAlong.of_iso_target (π₂ := (M.comap I_D.blowupToBase).blowupToBase)
      e_base.symm (by simp) rfl
  let e₃ : (M.comap I_D.blowupToBase).blowup ≅ I_W.blowup :=
    IsBlowupAlong.isoBlowup I_W ((M.comap I_D.blowupToBase).blowupToBase ≫ e_base.hom)
  obtain ⟨K_sheaf, eK, -, hK_supp_eq⟩ := exists_blowup_collapse I_K₀ I_W
  -- Assemble the isomorphism `K_sheaf.blowup ≅ Z` so `K_sheaf.blowup` is regular of dim `≤ 2`.
  let eZ_K : Z ≅ K_sheaf.blowup := eM ≪≫ e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ eK
  have hZ_reg : IsRegular Z := hZ_reg_dim.1
  have hK_reg : IsRegular K_sheaf.blowup := IsRegular.of_isOpenImmersion eZ_K.inv
  have hK_dim : topologicalKrullDim K_sheaf.blowup ≤ 2 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ eZ_K.inv.homeomorph.isHomeomorph]
    exact hZ_reg_dim.2
  -- Show `(K_sheaf.support : Set (Spec A)) = (I_K₀.support : Set (Spec A)) = {x_𝔪}`.
  have hK_supp : (K_sheaf.support : Set (Spec (.of A))) =
      (I_K₀.support : Set (Spec (.of A))) := by
    rw [hK_supp_eq]
    refine Set.union_eq_left.mpr ?_
    rintro x ⟨w, hw, rfl⟩
    have hw' : e_base.inv w ∈ ((M.comap I_D.blowupToBase).support : Set I_D.blowup) := by
      have := (Set.ext_iff.mp (congrArg SetLike.coe
        (Scheme.IdealSheafData.support_comap (M.comap I_D.blowupToBase) e_base.inv)) w).mp hw
      exact this
    have hw'' : I_D.blowupToBase (e_base.inv w) ∈ (M.support : Set Y₁) := by
      have := (Set.ext_iff.mp (congrArg SetLike.coe
        (Scheme.IdealSheafData.support_comap M I_D.blowupToBase)) (e_base.inv w)).mp hw'
      exact this
    have hnot_U₁ : I_D.blowupToBase (e_base.inv w) ∉ (U₁ : Set Y₁) := hM_supp hw''
    have hx_eq : I_K₀.blowupToBase w = π₁ (I_D.blowupToBase (e_base.inv w)) := by
      have h1 : (e_base.inv ≫ e_base.hom ≫ I_K₀.blowupToBase) w =
          (e_base.inv ≫ I_D.blowupToBase ≫ π₁) w := by
        rw [he_base_comp]
      simpa [Category.assoc] using h1
    rw [hx_eq]
    exact not_not.mp hnot_U₁
  -- Recover the ideal `K ⊆ A` from `K_sheaf` on `Spec A` and check `K` is `𝔪`-primary.
  let K : Ideal A :=
    (K_sheaf.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso (.of A)).hom.hom
  have hK_sheaf_eq :
      K_sheaf = Scheme.IdealSheafData.ofIdealTop (K.map (Scheme.ΓSpecIso (.of A)).inv.hom) := by
    refine idealSheafData_eq_of_ideal_top ?_
    rw [Scheme.IdealSheafData.ofIdealTop_ideal]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
      K, Ideal.map_map]
    have hcomp : (Scheme.ΓSpecIso (.of A)).inv.hom.comp (Scheme.ΓSpecIso (.of A)).hom.hom =
        RingHom.id _ :=
      congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of A)).hom_inv_id
    rw [hcomp, RingHom.comp_id, Ideal.map_id]
  have hK_primes : ∀ p : Ideal A, p.IsPrime → K ≤ p → p = IsLocalRing.maximalIdeal A := by
    intro p hp hKp
    let q : PrimeSpectrum A := ⟨p, hp⟩
    have hq_mem : (q : Spec (.of A)) ∈ (K_sheaf.support : Set (Spec (.of A))) := by
      rw [hK_sheaf_eq, Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus]
      change q ∈ PrimeSpectrum.zeroLocus _
      rw [PrimeSpectrum.mem_zeroLocus]
      intro r hr
      have hr' : (Scheme.ΓSpecIso (.of A)).inv r ∈ K.map (Scheme.ΓSpecIso (.of A)).inv.hom := hr
      have hsurj : Function.Surjective (Scheme.ΓSpecIso (.of A)).inv.hom :=
        (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of A)).inv).mp inferInstance
          |>.2
      have hinj : Function.Injective (Scheme.ΓSpecIso (.of A)).inv.hom :=
        (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of A)).inv).mp inferInstance
          |>.1
      obtain ⟨x, hx, hxr⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hr'
      have hrx : r = x := (hinj hxr).symm
      rw [hrx]
      exact hKp hx
    rw [hK_supp, hI_K₀_supp] at hq_mem
    exact congrArg PrimeSpectrum.asIdeal (Set.mem_singleton_iff.mp hq_mem)
  have hK_le : K ≤ IsLocalRing.maximalIdeal A := by
    let xm : PrimeSpectrum A :=
      ⟨IsLocalRing.maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
    have hxm_mem : (xm : Spec (.of A)) ∈ (K_sheaf.support : Set (Spec (.of A))) := by
      rw [hK_supp, hI_K₀_supp]
      exact Set.mem_singleton xm
    rw [hK_sheaf_eq, Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus] at hxm_mem
    change xm ∈ PrimeSpectrum.zeroLocus _ at hxm_mem
    rw [PrimeSpectrum.mem_zeroLocus] at hxm_mem
    intro r hr
    simpa [xm] using hxm_mem (Ideal.mem_map_of_mem _ hr)
  have hK_rad : K.radical = IsLocalRing.maximalIdeal A := by
    rw [Ideal.radical_eq_sInf]
    refine le_antisymm ?_ ?_
    · exact sInf_le ⟨hK_le, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
    · refine le_sInf fun p ⟨hKp, hp⟩ ↦ ?_
      rw [hK_primes p hp hKp]
  obtain ⟨N, hN⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg hK_rad.ge (IsNoetherian.noetherian _)
  refine ⟨K, hK_le, ⟨N, hN⟩, ?_, ?_⟩
  · rwa [← hK_sheaf_eq]
  · rwa [← hK_sheaf_eq]

end PrimaryCenterReduction

end AlgebraicGeometry


