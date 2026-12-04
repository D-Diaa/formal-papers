module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HenselPolyRing
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import TauCeti.RingTheory.AdicCompletion.Nilpotent
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# Henselian Polynomial Neighbourhoods, System Reduction, and Spreading Out

Provides the core neighbourhood and spreading-out infrastructure linking Artin approximation
in `henselPolyRing V n` to finite-type `ℤ`-algebras:

1. `neighbourhood_quotient_pow_bijective`: every étale neighbourhood `B` of `(R, I)` induces
   a bijection `R ⧸ I ^ k →+* B.obj ⧸ (I ^ k).map (algebraMap R B.obj)` for all `k`.
2. `henselization_exists_stage_kill_finset`: finitely many elements of a neighbourhood vanishing
   in the henselization vanish in a common refinement neighbourhood.
3. `reduce_hensel_system_to_poly`: reduces any finite polynomial system over `henselPolyRing V n`
   with a formal solution in `MvPowerSeries (Fin n) Λ` to a polynomial system over
   `MvPolynomial (Fin n) V`.
4. `exists_etale_neighbourhood_of_hensel_algHom`: lifts an `MvPolynomial (Fin n) V`-algebra
   homomorphism `E →+* henselPolyRing V n` from a finitely presented algebra `E` to a single
   étale neighbourhood `B` of `(polyLocRing V n, maximalIdeal)`.
5. `polyLocRing_isLocalization_atPrime_base` and `exists_spread_out_etale_neighbourhood`:
   identifies `polyLocRing V d` with `Localization.AtPrime (basePolyMaxIdeal Λ₁ ϖ₁ d)` and
   spreads out an étale neighbourhood `B` together with `φ : E →+* B.obj` to a finite-type
   `ℤ`-algebra `B₀` with a prime `𝔭₀` whose infinitesimal neighbourhoods match `henselPolyRing`.

## Main declarations

- Étale neighbourhood quotients and filtered refinements:
  `neighbourhood_quotient_pow_bijective`, `henselization_exists_stage_map_eq`,
  `henselization_exists_stage_kill_finset`, `quotient_pow_bijective_of_isLocalization_atMaximal`.
- Polynomial-system reduction and finitely presented neighbourhood lifting:
  `reduce_hensel_system_to_poly`, `exists_etale_neighbourhood_of_hensel_algHom`.
- Base maximal ideal and spreading out over `ℤ`:
  `basePolyMaxIdeal`, `mem_basePolyMaxIdeal_iff`, `isMaximal_basePolyMaxIdeal`,
  `polyLocRing_isLocalization_atPrime_base`, `exists_spread_out_etale_neighbourhood`.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

section NeighbourhoodQuotients

/-- Every étale neighbourhood `B` of `(R, I)` induces a bijection on quotients modulo `I ^ k`
for every `k : ℕ`. -/
theorem neighbourhood_quotient_pow_bijective {R : Type u} [CommRing R] (I : Ideal R)
    (B : TauCeti.Henselization.Neighbourhood.{u, u} I) (k : ℕ) :
    Function.Bijective (TauCeti.Henselization.reducedMap (I ^ k) B.obj) := by
  let J := I.map (algebraMap R (R ⧸ I ^ k))
  have hJ : J ^ k = ⊥ := by
    simp [J, ← Ideal.map_pow, Ideal.Quotient.algebraMap_eq]
  have _ : IsAdicComplete J (R ⧸ I ^ k) :=
    isAdicComplete_of_pow_smul_eq_bot (by rw [hJ, Submodule.bot_smul])
  let fH : TauCeti.Henselization.algebra I →ₐ[R] R ⧸ I ^ k :=
    TauCeti.Henselization.lift (J := J) le_rfl
  let f : B.obj →ₐ[R] R ⧸ I ^ k := fH.comp (TauCeti.Henselization.stage I B)
  have hf : (I ^ k).map (algebraMap R B.obj) ≤ RingHom.ker f.toRingHom := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, Ideal.map_map]
    have hcomp : f.toRingHom.comp (algebraMap R B.obj) = algebraMap R (R ⧸ I ^ k) :=
      f.comp_algebraMap
    rw [hcomp, Ideal.Quotient.algebraMap_eq, Ideal.map_quotient_self]
  let g : B.obj ⧸ (I ^ k).map (algebraMap R B.obj) →ₐ[R] R ⧸ I ^ k :=
    Ideal.Quotient.liftₐ ((I ^ k).map (algebraMap R B.obj)) f (fun a ha ↦ hf ha)
  have hleft :
      g.toRingHom.comp (TauCeti.Henselization.reducedMap (I ^ k) B.obj) = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    ext r
    simp [g]
  have hright :
      (TauCeti.Henselization.reducedMap (I ^ k) B.obj).comp g.toRingHom = RingHom.id _ := by
    let Q := B.obj ⧸ (I ^ k).map (algebraMap R B.obj)
    let K := I.map (algebraMap R Q)
    have hK : K ^ k = ⊥ := by
      rw [← Ideal.map_pow, IsScalarTower.algebraMap_eq R B.obj Q, ← Ideal.map_map,
        Ideal.Quotient.algebraMap_eq, Ideal.map_quotient_self]
    have _ : IsAdicComplete K Q :=
      isAdicComplete_of_pow_smul_eq_bot (by rw [hK, Submodule.bot_smul])
    have hKjac : I.map (algebraMap R Q) ≤ Ideal.jacobson ⊥ := by
      rw [Ideal.jacobson_bot]
      exact IsAdicComplete.le_jacobson K
    let φ₁ : B.obj →ₐ[R] Q :=
      { toRingHom := ((TauCeti.Henselization.reducedMap (I ^ k) B.obj).comp g.toRingHom).comp
          (Ideal.Quotient.mk ((I ^ k).map (algebraMap R B.obj)))
        commutes' := fun r ↦ by
          change TauCeti.Henselization.reducedMap (I ^ k) B.obj
            (g (Ideal.Quotient.mk _ (algebraMap R B.obj r))) = _
          rw [← TauCeti.Henselization.reducedMap_mk]
          have hgr := DFunLike.congr_fun hleft (Ideal.Quotient.mk (I ^ k) r)
          simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe] at hgr
          rw [hgr, TauCeti.Henselization.reducedMap_mk]
          rfl }
    let φ₂ : B.obj →ₐ[R] Q := Ideal.Quotient.mkₐ R ((I ^ k).map (algebraMap R B.obj))
    have heq : φ₁ = φ₂ := B.property.algHom_ext hKjac
    apply Ideal.Quotient.ringHom_ext
    exact congrArg AlgHom.toRingHom heq
  have hl : Function.LeftInverse g (TauCeti.Henselization.reducedMap (I ^ k) B.obj) :=
    fun x ↦ DFunLike.congr_fun hleft x
  exact ⟨hl.injective, fun x ↦ ⟨g x, DFunLike.congr_fun hright x⟩⟩

/-- If two elements of an étale neighbourhood have the same image in the henselization, then
they already become equal in some refinement neighbourhood. -/
theorem henselization_exists_stage_map_eq {R : Type u} [CommRing R] (I : Ideal R)
    (B : TauCeti.Henselization.Neighbourhood.{u, u} I) (x y : B.obj)
    (h : TauCeti.Henselization.stage I B x = TauCeti.Henselization.stage I B y) :
    ∃ (C : TauCeti.Henselization.Neighbourhood.{u, u} I) (f : B ⟶ C),
      f.hom.hom x = f.hom.hom y := by
  let equiv := CategoryTheory.equivSmallModel.{u} (TauCeti.Henselization.Neighbourhood.{u, u} I)
  let _ : IsFiltered (CategoryTheory.SmallModel.{u} _) := IsFiltered.of_equivalence equiv
  let sB := equiv.functor.obj B
  let u : B ⟶ equiv.inverse.obj sB := equiv.unitIso.hom.app B
  let x' : (TauCeti.Henselization.diagram I).obj sB := u.hom.hom x
  let y' : (TauCeti.Henselization.diagram I).obj sB := u.hom.hom y
  have hinv : (TauCeti.Henselization.algebraIsoColimitDiagram I).inv.hom
      ((colimit.ι (TauCeti.Henselization.diagram I) sB).hom x') =
      (TauCeti.Henselization.algebraIsoColimitDiagram I).inv.hom
      ((colimit.ι (TauCeti.Henselization.diagram I) sB).hom y') := by
    have hx := DFunLike.congr_fun
      (TauCeti.Henselization.algebraIsoColimitDiagram_inv_comp_ι I sB) x'
    have hy := DFunLike.congr_fun
      (TauCeti.Henselization.algebraIsoColimitDiagram_inv_comp_ι I sB) y'
    simp only [AlgHom.comp_apply] at hx hy
    rw [hx, hy]
    change TauCeti.Henselization.stage I (equiv.inverse.obj sB) (u.hom.hom x) =
      TauCeti.Henselization.stage I (equiv.inverse.obj sB) (u.hom.hom y)
    rw [TauCeti.Henselization.stage_hom_apply, TauCeti.Henselization.stage_hom_apply, h]
  have hcol : (colimit.ι (TauCeti.Henselization.diagram I) sB) x' =
      (colimit.ι (TauCeti.Henselization.diagram I) sB) y' := by
    have hhom := congrArg (TauCeti.Henselization.algebraIsoColimitDiagram I).hom.hom hinv
    have hcomp := congrArg CommAlgCat.Hom.hom
      (TauCeti.Henselization.algebraIsoColimitDiagram I).inv_hom_id
    have hx := DFunLike.congr_fun hcomp ((colimit.ι (TauCeti.Henselization.diagram I) sB).hom x')
    have hy := DFunLike.congr_fun hcomp ((colimit.ι (TauCeti.Henselization.diagram I) sB).hom y')
    simp only [CommAlgCat.hom_comp, CommAlgCat.hom_id, AlgHom.comp_apply, AlgHom.id_apply] at hx hy
    exact hx.symm.trans (hhom.trans hy)
  obtain ⟨sC, g, hg⟩ := (CategoryTheory.Limits.IsColimit.eq_iff'
    (colimit.isColimit (TauCeti.Henselization.diagram I)) x' y').mp hcol
  exact ⟨equiv.inverse.obj sC, u ≫ equiv.inverse.map g, hg⟩

/-- Finitely many elements of an étale neighbourhood vanishing in the henselization simultaneously
vanish in a common refinement neighbourhood. -/
theorem henselization_exists_stage_kill_finset {R : Type u} [CommRing R] (I : Ideal R)
    (B : TauCeti.Henselization.Neighbourhood.{u, u} I) (T : Finset B.obj)
    (hT : ∀ x ∈ T, TauCeti.Henselization.stage I B x = 0) :
    ∃ (C : TauCeti.Henselization.Neighbourhood.{u, u} I) (f : B ⟶ C),
      ∀ x ∈ T, f.hom.hom x = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨B, 𝟙 B, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  | @insert a S ha ih =>
    obtain ⟨C₁, f₁, hf₁⟩ := ih (fun x hx ↦ hT x (Finset.mem_insert_of_mem hx))
    have ha0 : TauCeti.Henselization.stage I C₁ (f₁.hom.hom a) = 0 := by
      rw [TauCeti.Henselization.stage_hom_apply, hT a (Finset.mem_insert_self a S)]
    obtain ⟨C₂, f₂, hf₂⟩ := henselization_exists_stage_map_eq I C₁ (f₁.hom.hom a) 0
      (by simpa [map_zero] using ha0)
    refine ⟨C₂, f₁ ≫ f₂, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · simpa [map_zero] using hf₂
    · change f₂.hom.hom (f₁.hom.hom x) = 0
      rw [hf₁ x hxS, map_zero]

/-- If `𝔪` is a maximal ideal of `R` and `S` is a localization of `R` at `𝔪`, then
`R ⧸ 𝔪 ^ k →+* S ⧸ (𝔪 ^ k).map (algebraMap R S)` is bijective for every `k : ℕ`. -/
theorem quotient_pow_bijective_of_isLocalization_atMaximal {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (𝔪 : Ideal R) [𝔪.IsMaximal] [IsLocalization.AtPrime S 𝔪] (k : ℕ) :
    Function.Bijective (TauCeti.Henselization.reducedMap (𝔪 ^ k) S) := by
  refine TauCeti.Henselization.reducedMap_bijective_of_isLocalization (𝔪 ^ k) 𝔪.primeCompl S ?_
  intro x hx
  rcases hx with ⟨p, hp, rfl⟩
  rw [IsUnit.mem_submonoid_iff]
  have hunit_mod : IsUnit (Ideal.Quotient.mk 𝔪 p) := by
    let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    exact hp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (↑hunit_mod.unit⁻¹ : R ⧸ 𝔪)
  have h1 : Ideal.Quotient.mk 𝔪 (p * q) = 1 := by
    rw [map_mul, hq]
    exact hunit_mod.mul_val_inv
  have hsub : 1 - p * q ∈ 𝔪 := by
    have h2 : p * q - 1 ∈ 𝔪 := Ideal.Quotient.eq.mp (by simpa using h1)
    simpa [neg_sub] using Submodule.neg_mem _ h2
  have hnil : IsNilpotent (Ideal.Quotient.mk (𝔪 ^ k) (1 - p * q)) := by
    refine ⟨k, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hsub k
  have hu : IsUnit (1 - Ideal.Quotient.mk (𝔪 ^ k) (1 - p * q)) := hnil.isUnit_one_sub
  have heq : 1 - Ideal.Quotient.mk (𝔪 ^ k) (1 - p * q) =
      Ideal.Quotient.mk (𝔪 ^ k) p * Ideal.Quotient.mk (𝔪 ^ k) q := by
    rw [← map_one (Ideal.Quotient.mk (𝔪 ^ k)), ← map_sub, ← map_mul]
    congr 1
    ring
  rw [heq] at hu
  exact isUnit_of_mul_isUnit_left hu

end NeighbourhoodQuotients

section PolySystemReduction

/-- Lift an `MvPolynomial` along a surjective ring hom on coefficients. -/
private theorem exists_map_mvPolynomial_eq {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    {σ : Type*} (f : R₁ →+* R₂) (hf : Function.Surjective f) (p : MvPolynomial σ R₂) :
    ∃ q : MvPolynomial σ R₁, MvPolynomial.map f q = p := by
  classical
  choose lift hlift using hf
  refine ⟨∑ α ∈ p.support, MvPolynomial.monomial α (lift (p.coeff α)), ?_⟩
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.map_monomial, hlift]

/-- Clear denominators of a finite family of polynomials over a localization `S` of `R` at `M`
using a single common multiplier `s ∈ M`. -/
private theorem exists_clear_denominators_mvPolynomial_family {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    {ι σ : Type*} [Finite ι] (p : ι → MvPolynomial σ S) :
    ∃ (s : M) (q : ι → MvPolynomial σ R),
      ∀ i, MvPolynomial.map (algebraMap R S) (q i) = MvPolynomial.C (algebraMap R S s.1) * p i := by
  classical
  cases nonempty_fintype ι
  let coeffs : Finset S := Finset.univ.biUnion fun i ↦ (p i).support.image (p i).coeff
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples M coeffs id
  have hsingle : ∀ i : ι, ∃ qi : MvPolynomial σ R,
      MvPolynomial.map (algebraMap R S) qi = MvPolynomial.C (algebraMap R S s.1) * p i := by
    intro i
    have hcoeff : ∀ α : σ →₀ ℕ, ∃ r : R,
        algebraMap R S r = algebraMap R S s.1 * (p i).coeff α := by
      intro α
      by_cases hα : α ∈ (p i).support
      · have hmem : (p i).coeff α ∈ coeffs :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hα⟩
        obtain ⟨r, hr⟩ := hs ((p i).coeff α) hmem
        exact ⟨r, by simpa [Algebra.smul_def] using hr⟩
      · refine ⟨0, ?_⟩
        rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero, map_zero]
    choose r hr using hcoeff
    refine ⟨∑ α ∈ (p i).support, MvPolynomial.monomial α (r α), ?_⟩
    rw [map_sum]
    conv_rhs => rw [(p i).as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, hr α]
  choose q hq using hsingle
  exact ⟨s, q, hq⟩

/-- Flatten `MvPolynomial (Fin N) (MvPolynomial (Fin k) R)` into `MvPolynomial (Fin (N + k)) R`
mapping outer variable `j : Fin N` to `Fin.castAdd k j` and inner variable `l : Fin k` to
`Fin.natAdd N l`. -/
private noncomputable def flattenMvPoly {R : Type*} [CommRing R] (N k : ℕ) :
    MvPolynomial (Fin N) (MvPolynomial (Fin k) R) →+* MvPolynomial (Fin (N + k)) R :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.rename (Fin.natAdd N)).toRingHom
    (fun j ↦ MvPolynomial.X (Fin.castAdd k j))

private theorem eval₂Hom_flattenMvPoly {R T : Type*} [CommRing R] [CommRing T]
    (N k : ℕ) (φ : R →+* T) (y : Fin N → T) (z : Fin k → T)
    (P : MvPolynomial (Fin N) (MvPolynomial (Fin k) R)) :
    MvPolynomial.eval₂Hom φ (Fin.append y z) (flattenMvPoly N k P) =
      MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom φ z) y P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [flattenMvPoly, MvPolynomial.eval₂Hom_C]
    change MvPolynomial.eval₂Hom φ (Fin.append y z) (MvPolynomial.rename (Fin.natAdd N) c) =
      MvPolynomial.eval₂Hom φ z c
    rw [MvPolynomial.eval₂Hom_rename]
    exact congrArg (fun f ↦ MvPolynomial.eval₂Hom φ f c)
      (funext fun l ↦ Fin.append_right y z l)
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp [flattenMvPoly, Fin.append_left]

/-- **Polynomial-System Reduction for `henselPolyRing`**: any finite system of polynomial
equations over `henselPolyRing V n` admitting a formal power series solution `yHat` over `Λ`
reduces to a finite polynomial system over `MvPolynomial (Fin n) V` (with auxiliary variables
coming from a finite presentation of an étale neighbourhood) whose exact solutions over
`henselPolyRing V n` project to exact solutions of the original system. -/
theorem reduce_hensel_system_to_poly {V Λ : Type u} [CommRing V] [IsLocalRing V]
    [CommRing Λ] [IsLocalRing Λ] [Algebra V Λ] [IsLocalHom (algebraMap V Λ)]
    [IsAdicComplete (maximalIdeal Λ) Λ] {n m N : ℕ}
    (F : Fin m → MvPolynomial (Fin N) (henselPolyRing V n))
    (yHat : Fin N → MvPowerSeries (Fin n) Λ)
    (hF : ∀ i, MvPolynomial.eval₂Hom (henselToSeries V Λ n) yHat (F i) = 0) :
    ∃ (M' N' : ℕ) (G : Fin M' → MvPolynomial (Fin (N + N')) (MvPolynomial (Fin n) V))
      (zHat : Fin N' → MvPowerSeries (Fin n) Λ),
      (∀ j, MvPolynomial.eval₂Hom (polyToSeries V Λ n) (Fin.append yHat zHat) (G j) = 0) ∧
      (∀ (y : Fin N → henselPolyRing V n) (z : Fin N' → henselPolyRing V n),
        (∀ j, MvPolynomial.eval₂Hom (polyToHensel V n) (Fin.append y z) (G j) = 0) →
        ∀ i, MvPolynomial.eval y (F i) = 0) := by
  classical
  let R₀ := polyLocRing V n
  let A := henselPolyRing V n
  let P := MvPolynomial (Fin n) V
  let S := MvPowerSeries (Fin n) Λ
  -- 1. Collect all coefficients of `F i` and lift them to a single étale neighbourhood `B`.
  let coeffs : Finset A := Finset.univ.biUnion fun i ↦ (F i).support.image (F i).coeff
  obtain ⟨B, bLift, hbLift⟩ :=
    TauCeti.Henselization.exists_stage_family (maximalIdeal R₀) (fun c : coeffs ↦ c.1)
  have hFB_ex : ∀ i : Fin m, ∃ fb : MvPolynomial (Fin N) B.obj,
      MvPolynomial.map (TauCeti.Henselization.stage (maximalIdeal R₀) B).toRingHom fb = F i := by
    intro i
    let coeffLift : (Fin N →₀ ℕ) → B.obj := fun α ↦
      if hα : α ∈ (F i).support then
        bLift ⟨(F i).coeff α, Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hα⟩⟩
      else 0
    refine ⟨∑ α ∈ (F i).support, MvPolynomial.monomial α (coeffLift α), ?_⟩
    rw [map_sum]
    conv_rhs => rw [(F i).as_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [MvPolynomial.map_monomial]
    simp only [coeffLift, hα, ↓reduceDIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hbLift]
  choose FB hFB using hFB_ex
  -- 2. Take a finite presentation `π : R₀[Z_0, …, Z_{k-1}] →ₐ[R₀] B.obj` of the étale `R₀`-algebra.
  have _ : Algebra.Etale R₀ B.obj :=
    ((TauCeti.Henselization.isNeighbourhood_iff (maximalIdeal R₀) B.obj).mp B.property).1
  obtain ⟨k, π, hπ_surj, hker_fg⟩ := Algebra.FinitePresentation.out (R := R₀) (A := B.obj)
  obtain ⟨Sker, hSker⟩ := hker_fg
  let rCard := Sker.card
  let eKer : Fin rCard ≃ Sker := (Fintype.equivFinOfCardEq (Fintype.card_coe Sker)).symm
  let Q : Fin rCard → MvPolynomial (Fin k) R₀ := fun r ↦ (eKer r).1
  have hQ_span : Ideal.span (Set.range Q) = RingHom.ker π.toRingHom := by
    rw [← hSker]
    congr 1
    ext q
    constructor
    · rintro ⟨r, rfl⟩
      exact (eKer r).2
    · intro hq
      exact ⟨eKer.symm ⟨q, hq⟩, by simp [Q]⟩
  -- 3. Lift each `FB i` along `π` to `MvPolynomial (Fin (N + k)) R₀`.
  choose Fpoly hFpoly using fun i : Fin m ↦
    exists_map_mvPolynomial_eq π.toRingHom hπ_surj (FB i)
  let Fflat : Fin m → MvPolynomial (Fin (N + k)) R₀ := fun i ↦ flattenMvPoly N k (Fpoly i)
  -- 4. Clear denominators from `R₀ = Localization.AtPrime (polyMaxIdeal V n)` to `P = V[X]`.
  let comb : Fin (m + rCard) → MvPolynomial (Fin (N + k)) R₀ :=
    Fin.append Fflat (fun r ↦ MvPolynomial.rename (Fin.natAdd N) (Q r))
  obtain ⟨s, G, hG⟩ :=
    exists_clear_denominators_mvPolynomial_family (polyMaxIdeal V n).primeCompl comb
  let zHat : Fin k → S := fun l ↦
    henselToSeries V Λ n (TauCeti.Henselization.stage (maximalIdeal R₀) B (π (MvPolynomial.X l)))
  refine ⟨m + rCard, k, G, zHat, ?_, ?_⟩
  · -- Verify formal solution `Fin.append yHat zHat`.
    let stageS : B.obj →+* S :=
      (henselToSeries V Λ n).comp (TauCeti.Henselization.stage (maximalIdeal R₀) B).toRingHom
    have hstageS_R₀ : stageS.comp (algebraMap R₀ B.obj) = polyLocToSeries V Λ n := by
      apply RingHom.ext
      intro r
      change henselToSeries V Λ n
        (TauCeti.Henselization.stage (maximalIdeal R₀) B (algebraMap R₀ B.obj r)) = _
      rw [AlgHom.commutes, henselToSeries_algebraMap]
    have hEval_zHat : MvPolynomial.eval₂Hom (polyLocToSeries V Λ n) zHat =
        stageS.comp π.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact (DFunLike.congr_fun hstageS_R₀ r).symm
      · intro l
        simp [zHat, stageS]
    intro j
    have hev : MvPolynomial.eval₂Hom (polyToSeries V Λ n) (Fin.append yHat zHat) (G j) =
        polyToSeries V Λ n s.1 *
          MvPolynomial.eval₂Hom (polyLocToSeries V Λ n) (Fin.append yHat zHat) (comb j) := by
      rw [← polyLocToSeries_comp_algebraMap V Λ n, ← MvPolynomial.eval₂Hom_map_hom, hG j,
        map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, polyLocToSeries_algebraMap]
    rw [hev]
    refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) j
    · simp only [comb, Fin.append_left, Fflat, eval₂Hom_flattenMvPoly, hEval_zHat]
      have h1 : MvPolynomial.eval₂Hom (stageS.comp π.toRingHom) yHat (Fpoly i) =
          MvPolynomial.eval₂Hom stageS yHat (FB i) := by
        rw [← hFpoly i, MvPolynomial.eval₂Hom_map_hom]
      have h2 : MvPolynomial.eval₂Hom stageS yHat (FB i) =
          MvPolynomial.eval₂Hom (henselToSeries V Λ n) yHat (F i) := by
        rw [← hFB i, MvPolynomial.eval₂Hom_map_hom]
      rw [h1, h2, hF i, mul_zero]
    · simp only [comb, Fin.append_right]
      rw [MvPolynomial.eval₂Hom_rename]
      have hEq : Fin.append yHat zHat ∘ Fin.natAdd N = zHat := by
        ext l; simp [Fin.append_right]
      rw [hEq, hEval_zHat]
      have hQr : π (Q r) = 0 := by
        have hmem : Q r ∈ RingHom.ker π.toRingHom := by
          rw [← hQ_span]; exact Ideal.subset_span ⟨r, rfl⟩
        exact hmem
      simp [hQr]
  · -- Verify exact Henselian solution projects to a solution of `F`.
    intro y z hGz i
    have hs_unit : IsUnit (polyToHensel V n s.1) := by
      rw [polyToHensel_apply]
      exact (IsLocalization.map_units R₀ s).map (algebraMap R₀ A)
    have hcomb_zero : ∀ j : Fin (m + rCard),
        MvPolynomial.eval₂Hom (algebraMap R₀ A) (Fin.append y z) (comb j) = 0 := by
      intro j
      have hj := hGz j
      have hev : MvPolynomial.eval₂Hom (polyToHensel V n) (Fin.append y z) (G j) =
          polyToHensel V n s.1 *
            MvPolynomial.eval₂Hom (algebraMap R₀ A) (Fin.append y z) (comb j) := by
        change MvPolynomial.eval₂Hom ((algebraMap R₀ A).comp (algebraMap P R₀))
            (Fin.append y z) (G j) = _
        rw [← MvPolynomial.eval₂Hom_map_hom, hG j, map_mul, MvPolynomial.eval₂Hom_C]
        rfl
      rw [hev] at hj
      exact hs_unit.mul_right_eq_zero.mp hj
    -- Construct `ψ : B.obj →ₐ[R₀] A` sending `π (X l) ↦ z l`.
    let ψPoly : MvPolynomial (Fin k) R₀ →ₐ[R₀] A := MvPolynomial.aeval z
    have hker_le : RingHom.ker π.toRingHom ≤ RingHom.ker ψPoly.toRingHom := by
      rw [← hQ_span, Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      have hr := hcomb_zero (Fin.natAdd m r)
      simp only [comb, Fin.append_right] at hr
      rw [MvPolynomial.eval₂Hom_rename] at hr
      have hEq : Fin.append y z ∘ Fin.natAdd N = z := by
        ext l; simp [Fin.append_right]
      rw [hEq] at hr
      exact hr
    have hker_ψ : ∀ a ∈ RingHom.ker π, ψPoly a = 0 := fun a ha ↦
      RingHom.mem_ker.mp (hker_le (RingHom.mem_ker.mpr (RingHom.mem_ker.mp ha)))
    let ψ : B.obj →ₐ[R₀] A :=
      (Ideal.Quotient.liftₐ (RingHom.ker π) ψPoly hker_ψ).comp
        (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).symm.toAlgHom
    have hψ_comp : ψ.comp π = ψPoly := by
      apply AlgHom.ext
      intro p
      have hq : (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).symm (π p) =
          Ideal.Quotient.mk (RingHom.ker π) p := by
        apply (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).injective
        simp
      change Ideal.Quotient.liftₐ (RingHom.ker π) ψPoly hker_ψ
        ((Ideal.quotientKerAlgEquivOfSurjective hπ_surj).symm (π p)) = ψPoly p
      rw [hq, Ideal.Quotient.liftₐ_apply]
      rfl
    -- By étale neighbourhood uniqueness (`IsNeighbourhood.algHom_ext`), `ψ = stage B`.
    have hJac : (maximalIdeal R₀).map (algebraMap R₀ A) ≤ Ideal.jacobson ⊥ := by
      have heq : (maximalIdeal R₀).map (algebraMap R₀ A) = maximalIdeal A :=
        (TauCeti.Henselization.maximalIdeal_eq_extended (maximalIdeal R₀)).symm
      rw [heq]
      exact IsLocalRing.maximalIdeal_le_jacobson ⊥
    have hψ_eq : ψ = TauCeti.Henselization.stage (maximalIdeal R₀) B :=
      B.property.algHom_ext hJac
    -- Evaluate `comb (Fin.castAdd rCard i) = Fflat i`.
    have hi := hcomb_zero (Fin.castAdd rCard i)
    simp only [comb, Fin.append_left, Fflat, eval₂Hom_flattenMvPoly] at hi
    have hψ_ring : MvPolynomial.eval₂Hom (algebraMap R₀ A) z =
        (TauCeti.Henselization.stage (maximalIdeal R₀) B).toRingHom.comp π.toRingHom := by
      rw [← hψ_eq]
      exact congrArg AlgHom.toRingHom hψ_comp.symm
    rw [hψ_ring, ← MvPolynomial.eval₂Hom_map_hom, hFpoly i] at hi
    rw [MvPolynomial.eval, ← hFB i, MvPolynomial.eval₂Hom_map_hom, RingHom.id_comp]
    exact hi

end PolySystemReduction

section NeighbourhoodLift

/-- Lift an `MvPolynomial (Fin n) V`-compatible ring homomorphism `α : E →+* henselPolyRing V n`
from a finitely presented `MvPolynomial (Fin n) V`-algebra `E` to a single étale neighbourhood `B`
of `(polyLocRing V n, maximalIdeal)`. -/
theorem exists_etale_neighbourhood_of_hensel_algHom {V : Type u} [CommRing V] [IsLocalRing V]
    {n : ℕ} {E : Type u} [CommRing E] [Algebra (MvPolynomial (Fin n) V) E]
    [Algebra.FinitePresentation (MvPolynomial (Fin n) V) E]
    (α : E →+* henselPolyRing V n)
    (hα : α.comp (algebraMap (MvPolynomial (Fin n) V) E) = polyToHensel V n) :
    ∃ (B : TauCeti.Henselization.Neighbourhood.{u, u} (maximalIdeal (polyLocRing V n)))
      (φ : E →+* B.obj),
      φ.comp (algebraMap (MvPolynomial (Fin n) V) E) =
        (algebraMap (polyLocRing V n) B.obj).comp
          (algebraMap (MvPolynomial (Fin n) V) (polyLocRing V n)) ∧
      (TauCeti.Henselization.stage (maximalIdeal (polyLocRing V n)) B).toRingHom.comp φ = α := by
  classical
  let P := MvPolynomial (Fin n) V
  let R₀ := polyLocRing V n
  let A := henselPolyRing V n
  obtain ⟨N, π, hπ_surj, hker_fg⟩ := Algebra.FinitePresentation.out (R := P) (A := E)
  obtain ⟨Sker, hSker⟩ := hker_fg
  obtain ⟨B₁, b₁, hb₁⟩ := TauCeti.Henselization.exists_stage_family (maximalIdeal R₀)
    (fun j : Fin N ↦ α (π (MvPolynomial.X j)))
  let baseToB₁ : P →+* B₁.obj := (algebraMap R₀ B₁.obj).comp (algebraMap P R₀)
  let ev₁ : MvPolynomial (Fin N) P →+* B₁.obj := MvPolynomial.eval₂Hom baseToB₁ b₁
  have hev₁_stage :
      (TauCeti.Henselization.stage (maximalIdeal R₀) B₁).toRingHom.comp ev₁ =
        α.comp π.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, ev₁, MvPolynomial.eval₂Hom_C, baseToB₁,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact (DFunLike.congr_fun hα p).symm
    · intro j
      simp only [RingHom.comp_apply, ev₁, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hb₁ j]
  have hT_zero : ∀ x ∈ Sker.image ev₁,
      TauCeti.Henselization.stage (maximalIdeal R₀) B₁ x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hr0 : π r = 0 := by
      have : r ∈ RingHom.ker π.toRingHom := by rw [← hSker]; exact Ideal.subset_span hr
      exact this
    have h1 := DFunLike.congr_fun hev₁_stage r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr0, map_zero] at h1
    exact h1
  obtain ⟨B, f, hf⟩ :=
    henselization_exists_stage_kill_finset (maximalIdeal R₀) B₁ (Sker.image ev₁) hT_zero
  let ev : MvPolynomial (Fin N) P →+* B.obj := f.hom.hom.toRingHom.comp ev₁
  have hker_le : RingHom.ker π.toRingHom ≤ RingHom.ker ev := by
    rw [← hSker, Ideal.span_le]
    intro r hr
    exact hf (ev₁ r) (Finset.mem_image_of_mem ev₁ hr)
  let φ : E →+* B.obj :=
    (Ideal.Quotient.lift (RingHom.ker π) ev
      (fun a ha ↦ RingHom.mem_ker.mp (hker_le (by simpa using ha)))).comp
      (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).symm.toRingEquiv.toRingHom
  have hφ_comp : φ.comp π.toRingHom = ev := by
    apply RingHom.ext
    intro p
    have hq : (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).symm (π p) =
        Ideal.Quotient.mk (RingHom.ker π) p := by
      apply (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).injective
      simp
    change Ideal.Quotient.lift (RingHom.ker π) ev
      (fun a ha ↦ RingHom.mem_ker.mp (hker_le (by simpa using ha)))
      ((Ideal.quotientKerAlgEquivOfSurjective hπ_surj).symm (π p)) = ev p
    rw [hq, Ideal.Quotient.lift_mk]
  refine ⟨B, φ, ?_, ?_⟩
  · apply RingHom.ext
    intro p
    have h1 := DFunLike.congr_fun hφ_comp (MvPolynomial.C p)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    have hπC : π (MvPolynomial.C p) = algebraMap P E p := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [hπC] at h1
    rw [RingHom.comp_apply, h1]
    simp only [ev, ev₁, baseToB₁, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    rfl
  · apply RingHom.ext
    intro e
    obtain ⟨p, rfl⟩ := hπ_surj e
    have h1 := DFunLike.congr_fun hφ_comp p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    change TauCeti.Henselization.stage (maximalIdeal R₀) B (φ (π p)) = α (π p)
    rw [h1]
    change TauCeti.Henselization.stage (maximalIdeal R₀) B (f.hom.hom (ev₁ p)) = α (π p)
    rw [TauCeti.Henselization.stage_hom_apply]
    exact DFunLike.congr_fun hev₁_stage p

end NeighbourhoodLift

section SpreadOut

/-- The maximal ideal `(ϖ₁, X₀, …, X_{d-1})` of `MvPolynomial (Fin d) Λ₁`. -/
noncomputable def basePolyMaxIdeal (Λ₁ : Type u) [CommRing Λ₁] (ϖ₁ : Λ₁) (d : ℕ) :
    Ideal (MvPolynomial (Fin d) Λ₁) :=
  (Ideal.span {ϖ₁}).comap MvPolynomial.constantCoeff

/-- A polynomial belongs to `basePolyMaxIdeal Λ₁ ϖ₁ d` iff its constant coefficient lies in
`Ideal.span {ϖ₁}`. -/
@[simp, grind =]
theorem mem_basePolyMaxIdeal_iff {Λ₁ : Type u} [CommRing Λ₁] {ϖ₁ : Λ₁} {d : ℕ}
    (p : MvPolynomial (Fin d) Λ₁) :
    p ∈ basePolyMaxIdeal Λ₁ ϖ₁ d ↔ MvPolynomial.constantCoeff p ∈ Ideal.span {ϖ₁} :=
  Iff.rfl

/-- `basePolyMaxIdeal Λ₁ ϖ₁ d` is maximal whenever `Ideal.span {ϖ₁}` is maximal. -/
instance isMaximal_basePolyMaxIdeal {Λ₁ : Type u} [CommRing Λ₁] {ϖ₁ : Λ₁}
    [(Ideal.span {ϖ₁}).IsMaximal] (d : ℕ) :
    (basePolyMaxIdeal Λ₁ ϖ₁ d).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective (MvPolynomial.constantCoeff (R := Λ₁) (σ := Fin d))
    (fun r ↦ ⟨MvPolynomial.C r, by simp⟩)

/-- When `V` is the localization of a domain `Λ₁` at a maximal ideal `(ϖ₁)`, the localized
polynomial ring `polyLocRing V d` is canonically the localization of `MvPolynomial (Fin d) Λ₁`
at `basePolyMaxIdeal Λ₁ ϖ₁ d`. -/
theorem polyLocRing_isLocalization_atPrime_base {Λ₁ V : Type u} [CommRing Λ₁] [IsDomain Λ₁]
    (ϖ₁ : Λ₁) [(Ideal.span {ϖ₁}).IsMaximal]
    [CommRing V] [IsDomain V] [IsLocalRing V] [Algebra Λ₁ V]
    [IsLocalization.AtPrime V (Ideal.span {ϖ₁})] (d : ℕ) :
    let _ : Algebra (MvPolynomial (Fin d) Λ₁) (polyLocRing V d) :=
      ((algebraMap (MvPolynomial (Fin d) V) (polyLocRing V d)).comp
        (MvPolynomial.map (algebraMap Λ₁ V))).toAlgebra
    IsLocalization.AtPrime (polyLocRing V d) (basePolyMaxIdeal Λ₁ ϖ₁ d) := by
  let P₁ := MvPolynomial (Fin d) Λ₁
  let P := MvPolynomial (Fin d) V
  let R₀ := polyLocRing V d
  let φ : P₁ →+* R₀ := (algebraMap P R₀).comp (MvPolynomial.map (algebraMap Λ₁ V))
  let _ : Algebra P₁ R₀ := φ.toAlgebra
  have hmap_max : ∀ r : Λ₁, r ∈ Ideal.span {ϖ₁} ↔ algebraMap Λ₁ V r ∈ maximalIdeal V := by
    intro r
    constructor
    · intro hr
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {ϖ₁}) V]
      exact Ideal.mem_map_of_mem _ hr
    · intro hr
      by_contra hnr
      have hu : IsUnit (algebraMap Λ₁ V r) :=
        IsLocalization.map_units (M := (Ideal.span {ϖ₁}).primeCompl) V ⟨r, hnr⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hr hu
  have hinj_ΛV : Function.Injective (algebraMap Λ₁ V) :=
    IsLocalization.injective V (Ideal.span {ϖ₁}).primeCompl_le_nonZeroDivisors
  have hinj_P₁P : Function.Injective (MvPolynomial.map (algebraMap Λ₁ V) : P₁ →+* P) :=
    MvPolynomial.map_injective _ hinj_ΛV
  have hinj_PR₀ : Function.Injective (algebraMap P R₀) :=
    IsLocalization.injective R₀ (polyMaxIdeal V d).primeCompl_le_nonZeroDivisors
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    have hp' : MvPolynomial.map (algebraMap Λ₁ V) p ∉ polyMaxIdeal V d := by
      intro hmem
      rw [mem_polyMaxIdeal_iff, MvPolynomial.constantCoeff_map] at hmem
      exact hp ((mem_basePolyMaxIdeal_iff p).mpr ((hmap_max _).mpr hmem))
    exact IsLocalization.map_units (M := (polyMaxIdeal V d).primeCompl) R₀
      ⟨MvPolynomial.map (algebraMap Λ₁ V) p, hp'⟩
  · intro z
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hzb⟩ := IsLocalization.surj (polyMaxIdeal V d).primeCompl z
    let pair : Fin 2 → P := ![a, b]
    obtain ⟨⟨s, hs⟩, q, hq⟩ :=
      exists_clear_denominators_mvPolynomial_family (Ideal.span {ϖ₁}).primeCompl pair
    have hq0 : MvPolynomial.map (algebraMap Λ₁ V) (q 0) = MvPolynomial.C (algebraMap Λ₁ V s) * a :=
      hq 0
    have hq1 : MvPolynomial.map (algebraMap Λ₁ V) (q 1) = MvPolynomial.C (algebraMap Λ₁ V s) * b :=
      hq 1
    have hq1_not : q 1 ∉ basePolyMaxIdeal Λ₁ ϖ₁ d := by
      intro hmem
      rw [mem_basePolyMaxIdeal_iff, hmap_max, ← MvPolynomial.constantCoeff_map, hq1,
        map_mul, MvPolynomial.constantCoeff_C] at hmem
      have hsu : IsUnit (algebraMap Λ₁ V s) := IsLocalization.map_units V ⟨s, hs⟩
      have hb_mem : MvPolynomial.constantCoeff b ∈ maximalIdeal V := by
        have hmul := Ideal.mul_mem_left (maximalIdeal V) (↑hsu.unit⁻¹ : V) hmem
        simpa [← mul_assoc] using hmul
      exact hb ((mem_polyMaxIdeal_iff V b).mpr hb_mem)
    refine ⟨⟨q 0, ⟨q 1, hq1_not⟩⟩, ?_⟩
    change z * algebraMap P R₀ (MvPolynomial.map (algebraMap Λ₁ V) (q 1)) =
      algebraMap P R₀ (MvPolynomial.map (algebraMap Λ₁ V) (q 0))
    rw [hq0, hq1, map_mul, map_mul, ← mul_assoc, mul_comm z, mul_assoc, hzb]
  · intro x y hxy
    have hxy' : x = y := hinj_P₁P (hinj_PR₀ hxy)
    subst hxy'
    exact ⟨1, rfl⟩

private lemma spreadOut_quotient_pow_bijective {R₀ : Type u} [CommRing R₀] [IsLocalRing R₀]
    (B : TauCeti.Henselization.Neighbourhood.{u, u} (maximalIdeal R₀))
    {B₀ : Type u} [CommRing B₀]
    {𝔪B : Ideal B.obj} (h𝔪B : 𝔪B = (maximalIdeal R₀).map (algebraMap R₀ B.obj))
    [h𝔪B_max : 𝔪B.IsMaximal] {𝔭₀ : PrimeSpectrum B₀}
    (eLoc : Localization.AtPrime 𝔭₀.asIdeal ≃+* Localization.AtPrime 𝔪B)
    (locBToA : Localization.AtPrime 𝔪B →+* TauCeti.Henselization.algebra (maximalIdeal R₀))
    (hlocBToA_alg : ∀ b : B.obj,
      locBToA (algebraMap B.obj (Localization.AtPrime 𝔪B) b) =
        TauCeti.Henselization.stage (maximalIdeal R₀) B b)
    (hlocBToA_local : IsLocalHom locBToA)
    (locToHensel : Localization.AtPrime 𝔭₀.asIdeal →+*
      TauCeti.Henselization.algebra (maximalIdeal R₀))
    (hlocToHensel_eq : locToHensel = locBToA.comp eLoc.toRingHom)
    (hlocToHensel_local : IsLocalHom locToHensel) (k : ℕ) :
    Function.Bijective
      (Ideal.quotientMap
        (I := maximalIdeal (Localization.AtPrime 𝔭₀.asIdeal) ^ k)
        (maximalIdeal (TauCeti.Henselization.algebra (maximalIdeal R₀)) ^ k)
        locToHensel
        ((Ideal.pow_right_mono
          (Ideal.map_le_iff_le_comap.mp (IsLocalRing.map_maximalIdeal_le locToHensel)) k).trans
            (Ideal.le_comap_pow _ k))) := by
  let A := TauCeti.Henselization.algebra (maximalIdeal R₀)
  have _ : 𝔪B.IsPrime := h𝔪B_max.isPrime
  have heqB : (maximalIdeal R₀ ^ k).map (algebraMap R₀ B.obj) = 𝔪B ^ k := by
    rw [h𝔪B, Ideal.map_pow]
  have heqL : (𝔪B ^ k).map (algebraMap B.obj (Localization.AtPrime 𝔪B)) =
      maximalIdeal (Localization.AtPrime 𝔪B) ^ k := by
    rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪B (Localization.AtPrime 𝔪B)]
  have heqA : TauCeti.Henselization.extended (maximalIdeal R₀) ^ k = maximalIdeal A ^ k := by
    rw [TauCeti.Henselization.maximalIdeal_eq_extended]
  let qRB : (R₀ ⧸ maximalIdeal R₀ ^ k) →+* (B.obj ⧸ 𝔪B ^ k) :=
    (Ideal.quotientEquivAlgOfEq B.obj heqB).toRingEquiv.toRingHom.comp
      (TauCeti.Henselization.reducedMap (maximalIdeal R₀ ^ k) B.obj)
  let qBL : (B.obj ⧸ 𝔪B ^ k) →+*
      (Localization.AtPrime 𝔪B ⧸ maximalIdeal (Localization.AtPrime 𝔪B) ^ k) :=
    (Ideal.quotientEquivAlgOfEq (Localization.AtPrime 𝔪B) heqL).toRingEquiv.toRingHom.comp
      (TauCeti.Henselization.reducedMap (𝔪B ^ k) (Localization.AtPrime 𝔪B))
  have hqRB : Function.Bijective qRB :=
    (Ideal.quotientEquivAlgOfEq B.obj heqB).bijective.comp
      (neighbourhood_quotient_pow_bijective (maximalIdeal R₀) B k)
  have hqBL : Function.Bijective qBL :=
    (Ideal.quotientEquivAlgOfEq (Localization.AtPrime 𝔪B) heqL).bijective.comp
      (quotient_pow_bijective_of_isLocalization_atMaximal 𝔪B k)
  let fLA := Ideal.quotientMap (I := maximalIdeal (Localization.AtPrime 𝔪B) ^ k)
    (maximalIdeal A ^ k) locBToA
    ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
      (IsLocalRing.map_maximalIdeal_le locBToA)) k).trans (Ideal.le_comap_pow _ k))
  let qRA : (R₀ ⧸ maximalIdeal R₀ ^ k) ≃+* (A ⧸ maximalIdeal A ^ k) :=
    (TauCeti.Henselization.quotientPowEquiv (maximalIdeal R₀) k).toRingEquiv.trans
      (Ideal.quotientEquivAlgOfEq A heqA).toRingEquiv
  have hcomp_LA : fLA.comp (qBL.comp qRB) = qRA.toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    change fLA (Ideal.quotientEquivAlgOfEq (Localization.AtPrime 𝔪B) heqL
        (TauCeti.Henselization.reducedMap (𝔪B ^ k) (Localization.AtPrime 𝔪B)
          (Ideal.quotientEquivAlgOfEq B.obj heqB
            (TauCeti.Henselization.reducedMap (maximalIdeal R₀ ^ k) B.obj
              (Ideal.Quotient.mk (maximalIdeal R₀ ^ k) x))))) =
      Ideal.quotientEquivAlgOfEq A heqA
        (TauCeti.Henselization.quotientPowEquiv (maximalIdeal R₀) k
          (Ideal.Quotient.mk (maximalIdeal R₀ ^ k) x))
    rw [TauCeti.Henselization.reducedMap_mk, Ideal.quotientEquivAlgOfEq_mk,
      TauCeti.Henselization.reducedMap_mk, Ideal.quotientEquivAlgOfEq_mk,
      TauCeti.Henselization.quotientPowEquiv_mk, Ideal.quotientEquivAlgOfEq_mk]
    dsimp only [fLA]
    rw [Ideal.quotientMap_mk]
    congr 1
    rw [hlocBToA_alg]
    exact AlgHom.commutes (TauCeti.Henselization.stage (maximalIdeal R₀) B) x
  have hfLA : Function.Bijective fLA := by
    have h1 : Function.Bijective (fLA ∘ (qBL ∘ qRB)) := by
      have h0 : Function.Bijective qRA.toRingHom := qRA.bijective
      rwa [← hcomp_LA] at h0
    exact (Function.Bijective.of_comp_iff _ (hqBL.comp hqRB)).mp h1
  have heqE : maximalIdeal (Localization.AtPrime 𝔪B) ^ k =
      (maximalIdeal (Localization.AtPrime 𝔭₀.asIdeal) ^ k).map (eLoc : _ →+* _) := by
    rw [Ideal.map_pow]
    congr 1
    have hle : (maximalIdeal (Localization.AtPrime 𝔭₀.asIdeal)).map (eLoc : _ →+* _) ≤
        maximalIdeal (Localization.AtPrime 𝔪B) := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr
      intro hu
      have hu' : IsUnit (eLoc.symm (eLoc r)) := hu.map eLoc.symm.toRingHom
      rw [eLoc.symm_apply_apply] at hu'
      exact hr hu'
    have hge : maximalIdeal (Localization.AtPrime 𝔪B) ≤
        (maximalIdeal (Localization.AtPrime 𝔭₀.asIdeal)).map (eLoc : _ →+* _) := by
      intro x hx
      have hsym : eLoc.symm x ∈ maximalIdeal (Localization.AtPrime 𝔭₀.asIdeal) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
        intro hu
        have hu' : IsUnit (eLoc (eLoc.symm x)) := hu.map eLoc.toRingHom
        rw [eLoc.apply_symm_apply] at hu'
        exact hx hu'
      have hm := Ideal.mem_map_of_mem eLoc.toRingHom hsym
      have hxx : eLoc.toRingHom (eLoc.symm x) = x := eLoc.apply_symm_apply x
      rwa [hxx] at hm
    exact (le_antisymm hle hge).symm
  let qE : (Localization.AtPrime 𝔭₀.asIdeal ⧸ maximalIdeal (Localization.AtPrime 𝔭₀.asIdeal) ^ k)
      ≃+* (Localization.AtPrime 𝔪B ⧸ maximalIdeal (Localization.AtPrime 𝔪B) ^ k) :=
    Ideal.quotientEquiv _ _ eLoc heqE
  let fP₀A := Ideal.quotientMap (I := maximalIdeal (Localization.AtPrime 𝔭₀.asIdeal) ^ k)
    (maximalIdeal A ^ k) locToHensel
    ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
      (IsLocalRing.map_maximalIdeal_le locToHensel)) k).trans (Ideal.le_comap_pow _ k))
  have hcomp_E : fLA.comp qE.toRingHom = fP₀A := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    change fLA (Ideal.quotientEquiv _ _ eLoc heqE (Ideal.Quotient.mk _ x)) =
      fP₀A (Ideal.Quotient.mk _ x)
    rw [Ideal.quotientEquiv_mk]
    dsimp only [fLA, fP₀A]
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk]
    congr 1
    rw [hlocToHensel_eq]
    rfl
  change Function.Bijective fP₀A
  rw [← hcomp_E]
  exact hfLA.comp qE.bijective

/-- **Spreading Out an Étale Neighbourhood**: given a finite-type domain `Λ₁` over `ℤ`, a
maximal ideal `(ϖ₁)` with localization `V`, an étale neighbourhood `B` of `(polyLocRing V d, 𝔪)`,
a finitely presented `MvPolynomial (Fin d) Λ₁`-algebra `E`, and `φ : E →+* B.obj` compatible with
`P₁ := MvPolynomial (Fin d) Λ₁`, spreads `B` and `φ` out to a finite-type `ℤ`-algebra `B₀` with
a prime `𝔭₀` whose `𝔪^k`-quotients match `henselPolyRing V d ⧸ 𝔪^k` for every `k : ℕ`. -/
theorem exists_spread_out_etale_neighbourhood
    {Λ₁ V : Type u} [CommRing Λ₁] [IsDomain Λ₁] [Algebra.FiniteType ℤ Λ₁]
    (ϖ₁ : Λ₁) [(Ideal.span {ϖ₁}).IsMaximal]
    [CommRing V] [IsDomain V] [IsLocalRing V] [Algebra Λ₁ V]
    [IsLocalization.AtPrime V (Ideal.span {ϖ₁})] {d : ℕ}
    (B : TauCeti.Henselization.Neighbourhood.{u, u} (maximalIdeal (polyLocRing V d)))
    {E : Type u} [CommRing E] [Algebra (MvPolynomial (Fin d) Λ₁) E]
    [Algebra.FinitePresentation (MvPolynomial (Fin d) Λ₁) E]
    (φ : E →+* B.obj)
    (hφ : φ.comp (algebraMap (MvPolynomial (Fin d) Λ₁) E) =
      (algebraMap (polyLocRing V d) B.obj).comp
        ((algebraMap (MvPolynomial (Fin d) V) (polyLocRing V d)).comp
          (MvPolynomial.map (algebraMap Λ₁ V)))) :
    ∃ (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra.FiniteType ℤ B₀)
      (φ₀ : E →+* B₀) (ι₀ : B₀ →+* B.obj) (𝔭₀ : PrimeSpectrum B₀)
      (locToHensel : Localization.AtPrime 𝔭₀.asIdeal →+* henselPolyRing V d)
      (_ : IsLocalHom locToHensel),
      ι₀.comp φ₀ = φ ∧
      locToHensel.comp (algebraMap B₀ (Localization.AtPrime 𝔭₀.asIdeal)) =
        (TauCeti.Henselization.stage (maximalIdeal (polyLocRing V d)) B).toRingHom.comp ι₀ ∧
      ∀ k : ℕ, Function.Bijective
        (Ideal.quotientMap (I := maximalIdeal (Localization.AtPrime 𝔭₀.asIdeal) ^ k)
          (maximalIdeal (henselPolyRing V d) ^ k) locToHensel
          ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
            (IsLocalRing.map_maximalIdeal_le locToHensel)) k).trans
              (Ideal.le_comap_pow _ k))) := by
  classical
  let P₁ := MvPolynomial (Fin d) Λ₁
  let P := MvPolynomial (Fin d) V
  let R₀ := polyLocRing V d
  let A := henselPolyRing V d
  let 𝔪₁ := basePolyMaxIdeal Λ₁ ϖ₁ d
  let M : Submonoid P₁ := 𝔪₁.primeCompl
  let p1ToR₀ : P₁ →+* R₀ := (algebraMap P R₀).comp (MvPolynomial.map (algebraMap Λ₁ V))
  let _ : Algebra P₁ R₀ := p1ToR₀.toAlgebra
  have _ : IsLocalization M R₀ := polyLocRing_isLocalization_atPrime_base ϖ₁ d
  let _ : Algebra P₁ B.obj := ((algebraMap R₀ B.obj).comp p1ToR₀).toAlgebra
  have _ : IsScalarTower P₁ R₀ B.obj := IsScalarTower.of_algebraMap_eq' rfl
  -- 1. Present `B.obj` over `R₀`, clear denominators to `P₁`, and form `B₀_raw`.
  have _ : Algebra.Etale R₀ B.obj :=
    ((TauCeti.Henselization.isNeighbourhood_iff (maximalIdeal R₀) B.obj).mp B.property).1
  obtain ⟨r, πB, hπB_surj, hkerB_fg⟩ := Algebra.FinitePresentation.out (R := R₀) (A := B.obj)
  obtain ⟨SkerB, hSkerB⟩ := hkerB_fg
  let rCard := SkerB.card
  let eKerB : Fin rCard ≃ SkerB := (Fintype.equivFinOfCardEq (Fintype.card_coe SkerB)).symm
  let QB : Fin rCard → MvPolynomial (Fin r) R₀ := fun i ↦ (eKerB i).1
  obtain ⟨sB, QP, hQP⟩ := exists_clear_denominators_mvPolynomial_family M QB
  let I_raw : Ideal (MvPolynomial (Fin r) P₁) := Ideal.span (Set.range QP)
  let B₀_raw := MvPolynomial (Fin r) P₁ ⧸ I_raw
  let mapP₁R₀ : MvPolynomial (Fin r) P₁ →+* MvPolynomial (Fin r) R₀ :=
    MvPolynomial.map (algebraMap P₁ R₀)
  have hker_le_raw : I_raw ≤ RingHom.ker (πB.toRingHom.comp mapP₁R₀) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change πB (mapP₁R₀ (QP i)) = 0
    dsimp only [mapP₁R₀]
    rw [hQP i, map_mul]
    have hQi : πB (QB i) = 0 := by
      have : QB i ∈ RingHom.ker πB.toRingHom := by
        rw [← hSkerB]; exact Ideal.subset_span (eKerB i).2
      exact this
    simp [hQi]
  let ι_raw : B₀_raw →+* B.obj :=
    Ideal.Quotient.lift I_raw (πB.toRingHom.comp mapP₁R₀) (fun a ha ↦ hker_le_raw ha)
  have hι_raw_mk : ∀ q : MvPolynomial (Fin r) P₁,
      ι_raw (Ideal.Quotient.mk I_raw q) = πB (mapP₁R₀ q) := fun q ↦
    Ideal.Quotient.lift_mk (I := I_raw) (f := πB.toRingHom.comp mapP₁R₀)
      (H := fun a ha ↦ hker_le_raw ha) (a := q)
  let _ : Algebra B₀_raw B.obj := ι_raw.toAlgebra
  have hι_raw_alg : ι_raw.comp (algebraMap P₁ B₀_raw) = algebraMap P₁ B.obj := by
    apply RingHom.ext
    intro p
    change ι_raw (Ideal.Quotient.mk I_raw (MvPolynomial.C p)) = algebraMap P₁ B.obj p
    rw [hι_raw_mk]
    dsimp only [mapP₁R₀]
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rfl
  have _ : IsScalarTower P₁ B₀_raw B.obj := IsScalarTower.of_algebraMap_eq' hι_raw_alg.symm
  -- Show `B.obj` is the localization of `B₀_raw` at `M`.
  have hB_loc_raw : IsLocalization (Algebra.algebraMapSubmonoid B₀_raw M) B.obj := by
    let _ : Algebra (MvPolynomial (Fin r) P₁) (MvPolynomial (Fin r) R₀) :=
      MvPolynomial.algebraMvPolynomial
    have _ : IsLocalization (M.map (MvPolynomial.C (σ := Fin r))) (MvPolynomial (Fin r) R₀) :=
      MvPolynomial.isLocalization (S := R₀) (σ := Fin r) M
    have hcomm :
        πB.toRingHom.comp (algebraMap (MvPolynomial (Fin r) P₁) (MvPolynomial (Fin r) R₀)) =
        ι_raw.comp (Ideal.Quotient.mk I_raw) := by
      apply MvPolynomial.ringHom_ext
      · intro p
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        change πB (MvPolynomial.map (algebraMap P₁ R₀) (MvPolynomial.C p)) =
          ι_raw (Ideal.Quotient.mk I_raw (MvPolynomial.C p))
        rw [hι_raw_mk]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        change πB (MvPolynomial.map (algebraMap P₁ R₀) (MvPolynomial.X i)) =
          ι_raw (Ideal.Quotient.mk I_raw (MvPolynomial.X i))
        rw [hι_raw_mk]
    have hker_eq : RingHom.ker πB.toRingHom ≤
        (RingHom.ker (Ideal.Quotient.mk I_raw)).map
          (algebraMap (MvPolynomial (Fin r) P₁) (MvPolynomial (Fin r) R₀)) := by
      rw [Ideal.mk_ker, ← hSkerB, Ideal.span_le]
      intro q hq
      let i := eKerB.symm ⟨q, hq⟩
      have hqi : QB i = q := by simp [QB, i]
      have hsu : IsUnit (algebraMap P₁ R₀ sB.1) := IsLocalization.map_units R₀ sB
      have hmem : MvPolynomial.C (algebraMap P₁ R₀ sB.1) * q ∈
          I_raw.map (algebraMap (MvPolynomial (Fin r) P₁) (MvPolynomial (Fin r) R₀)) := by
        rw [← hqi, ← hQP i]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
      have hmul := Ideal.mul_mem_left _ (MvPolynomial.C (↑hsu.unit⁻¹ : R₀)) hmem
      simpa [← mul_assoc, ← map_mul] using hmul
    have hloc := IsLocalization.of_surjective (M.map (MvPolynomial.C (σ := Fin r)))
      (MvPolynomial (Fin r) R₀) (Ideal.Quotient.mk I_raw) Ideal.Quotient.mk_surjective
      πB.toRingHom hπB_surj hcomm hker_eq
    have hsub : (M.map (MvPolynomial.C (σ := Fin r))).map (Ideal.Quotient.mk I_raw) =
        Algebra.algebraMapSubmonoid B₀_raw M := by
      ext x
      simp [Submonoid.mem_map, Algebra.algebraMapSubmonoid]
      rfl
    rwa [hsub] at hloc
  -- 2. Spread out `φ : E →+* B.obj` to a principal localization `B₀` of `B₀_raw` at `f ∈ M`.
  obtain ⟨t, πE, hπE_surj, hkerE_fg⟩ := Algebra.FinitePresentation.out (R := P₁) (A := E)
  obtain ⟨SkerE, hSkerE⟩ := hkerE_fg
  have hgen_surj : ∀ j : Fin t, ∃ (a : B₀_raw) (s : M),
      φ (πE (MvPolynomial.X j)) * ι_raw (algebraMap P₁ B₀_raw s.1) = ι_raw a := by
    intro j
    obtain ⟨⟨a, ⟨_, s, hs, rfl⟩⟩, h⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid B₀_raw M) (φ (πE (MvPolynomial.X j)))
    exact ⟨a, ⟨s, hs⟩, h⟩
  choose aGen sGen hGen using hgen_surj
  let f₁ : M := ∏ j : Fin t, sGen j
  let B₁_tmp := Localization.Away (algebraMap P₁ B₀_raw f₁.1)
  let f₁Mem : Submonoid.powers (algebraMap P₁ B₀_raw f₁.1) :=
    ⟨algebraMap P₁ B₀_raw f₁.1, Submonoid.mem_powers _⟩
  let bGen : Fin t → B₁_tmp := fun j ↦
    IsLocalization.mk' B₁_tmp
      (aGen j * algebraMap P₁ B₀_raw (∏ l ∈ Finset.univ.erase j, (sGen l).1)) f₁Mem
  let ι₁_tmp : B₁_tmp →+* B.obj :=
    IsLocalization.Away.lift (algebraMap P₁ B₀_raw f₁.1)
      (by
        have hu : IsUnit (algebraMap P₁ R₀ f₁.1) := IsLocalization.map_units R₀ f₁
        have h := hu.map (algebraMap R₀ B.obj)
        simpa only [← IsScalarTower.algebraMap_apply P₁ R₀ B.obj,
          IsScalarTower.algebraMap_apply P₁ B₀_raw B.obj] using h)
  have hι₁_bGen : ∀ j : Fin t, ι₁_tmp (bGen j) = φ (πE (MvPolynomial.X j)) := by
    intro j
    have hmul : ι₁_tmp (bGen j) * ι_raw (algebraMap P₁ B₀_raw f₁.1) =
        ι_raw (aGen j * algebraMap P₁ B₀_raw (∏ l ∈ Finset.univ.erase j, (sGen l).1)) := by
      have h1 := IsLocalization.mk'_spec' B₁_tmp
        (aGen j * algebraMap P₁ B₀_raw (∏ l ∈ Finset.univ.erase j, (sGen l).1)) f₁Mem
      have h2 := congrArg ι₁_tmp h1
      rw [map_mul] at h2
      have h3 : ι₁_tmp (algebraMap B₀_raw B₁_tmp (algebraMap P₁ B₀_raw f₁.1)) =
          ι_raw (algebraMap P₁ B₀_raw f₁.1) := by
        dsimp only [ι₁_tmp]; exact IsLocalization.Away.lift_eq _ _ _
      have h4 : ι₁_tmp (algebraMap B₀_raw B₁_tmp
          (aGen j * algebraMap P₁ B₀_raw (∏ l ∈ Finset.univ.erase j, (sGen l).1))) =
          ι_raw (aGen j * algebraMap P₁ B₀_raw (∏ l ∈ Finset.univ.erase j, (sGen l).1)) := by
        dsimp only [ι₁_tmp]; exact IsLocalization.Away.lift_eq _ _ _
      rw [h3, h4, mul_comm] at h2
      exact h2
    have hf₁_eq : (f₁.1 : P₁) = (sGen j).1 * ∏ l ∈ Finset.univ.erase j, (sGen l).1 := by
      change (Submonoid.subtype M) (∏ l : Fin t, sGen l) = _
      rw [map_prod]
      change ∏ l : Fin t, (sGen l).1 = _
      exact (Finset.mul_prod_erase Finset.univ (fun l ↦ (sGen l).1) (Finset.mem_univ j)).symm
    have hunit : IsUnit (ι_raw (algebraMap P₁ B₀_raw f₁.1)) := by
      rw [← RingHom.comp_apply, hι_raw_alg]
      exact (IsLocalization.map_units R₀ f₁).map (algebraMap R₀ B.obj)
    apply hunit.mul_right_cancel
    rw [hmul, map_mul, hf₁_eq, map_mul, map_mul, ← mul_assoc, hGen j]
  let ψPoly : MvPolynomial (Fin t) P₁ →+* B₁_tmp :=
    MvPolynomial.eval₂Hom ((algebraMap B₀_raw B₁_tmp).comp (algebraMap P₁ B₀_raw)) bGen
  have hι₁_ψPoly : ι₁_tmp.comp ψPoly = φ.comp πE.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, ψPoly, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      have hπC : πE (MvPolynomial.C p) = algebraMap P₁ E p := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rw [hπC]
      have h1 : ι₁_tmp (algebraMap B₀_raw B₁_tmp (algebraMap P₁ B₀_raw p)) =
          ι_raw (algebraMap P₁ B₀_raw p) := by
        dsimp only [ι₁_tmp]; exact IsLocalization.Away.lift_eq _ _ _
      rw [h1, ← RingHom.comp_apply, hι_raw_alg]
      exact (DFunLike.congr_fun hφ p).symm
    · intro j
      simp [ψPoly, hι₁_bGen j]
  have hrel_kill : ∀ q ∈ SkerE, ∃ u : M,
      algebraMap B₀_raw B₁_tmp (algebraMap P₁ B₀_raw u.1) * ψPoly q = 0 := by
    intro q hq
    have hq0 : πE q = 0 := by
      have : q ∈ RingHom.ker πE.toRingHom := by rw [← hSkerE]; exact Ideal.subset_span hq
      exact this
    obtain ⟨⟨num, ⟨_, k_pow, rfl⟩⟩, hnum⟩ :=
      IsLocalization.surj (Submonoid.powers (algebraMap P₁ B₀_raw f₁.1)) (ψPoly q)
    have hnum_zero : ι_raw num = 0 := by
      have h1 := congrArg ι₁_tmp hnum
      simp only [map_mul, ι₁_tmp, IsLocalization.Away.lift_eq] at h1
      have h2 := DFunLike.congr_fun hι₁_ψPoly q
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hq0, map_zero] at h2
      rw [h2, zero_mul] at h1
      exact h1.symm
    have hnum_alg : algebraMap B₀_raw B.obj num = algebraMap B₀_raw B.obj 0 := by
      rw [map_zero]; exact hnum_zero
    obtain ⟨⟨_, u, hu, rfl⟩, hmul0⟩ :=
      (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid B₀_raw M) B.obj).mp hnum_alg
    refine ⟨⟨u, hu⟩, ?_⟩
    have hpow_unit : IsUnit (algebraMap B₀_raw B₁_tmp (algebraMap P₁ B₀_raw f₁.1 ^ k_pow)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := B₁_tmp)
        (algebraMap P₁ B₀_raw f₁.1)).pow k_pow
    apply hpow_unit.mul_right_cancel
    rw [zero_mul, mul_assoc, hnum, ← map_mul, hmul0, mul_zero, map_zero]
  choose uRel huRel using fun q : SkerE ↦ hrel_kill q.1 q.2
  let f₂ : M := ∏ q : SkerE, uRel q
  let f : M := f₁ * f₂
  let B₀ := Localization.Away (algebraMap P₁ B₀_raw f.1)
  let b1ToB₀ : B₁_tmp →+* B₀ :=
    IsLocalization.Away.lift (algebraMap P₁ B₀_raw f₁.1)
      (by
        have h : algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1) =
            algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f₁.1) *
              algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f₂.1) := by
          rw [← map_mul, ← map_mul]; rfl
        have hu : IsUnit (algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1)) :=
          IsLocalization.Away.algebraMap_isUnit (algebraMap P₁ B₀_raw f.1)
        rw [h] at hu
        exact isUnit_of_mul_isUnit_left hu)
  have hf_unit : IsUnit (algebraMap B₀_raw B.obj (algebraMap P₁ B₀_raw f.1)) := by
    have hu : IsUnit (algebraMap P₁ R₀ f.1) := IsLocalization.map_units R₀ f
    have h := hu.map (algebraMap R₀ B.obj)
    simpa only [← IsScalarTower.algebraMap_apply P₁ R₀ B.obj,
      IsScalarTower.algebraMap_apply P₁ B₀_raw B.obj] using h
  let ι₀ : B₀ →+* B.obj :=
    IsLocalization.Away.lift (algebraMap P₁ B₀_raw f.1) hf_unit
  have hι₀_b1 : ι₀.comp b1ToB₀ = ι₁_tmp := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap P₁ B₀_raw f₁.1))
    apply RingHom.ext
    intro x
    simp [ι₀, b1ToB₀, ι₁_tmp, IsLocalization.Away.lift_eq]
  have hkerE_le : RingHom.ker πE ≤ RingHom.ker (b1ToB₀.comp ψPoly) := by
    change RingHom.ker πE.toRingHom ≤ RingHom.ker (b1ToB₀.comp ψPoly)
    rw [← hSkerE, Ideal.span_le]
    intro q hq
    let q' : SkerE := ⟨q, hq⟩
    have hf₂_dvd : (uRel q').1 ∣ f₂.1 := by
      change (uRel q').1 ∣ (Submonoid.subtype M) (∏ x : SkerE, uRel x)
      rw [map_prod]
      exact Finset.dvd_prod_of_mem (fun x : SkerE ↦ (uRel x).1) (Finset.mem_univ q')
    obtain ⟨c, hc⟩ := hf₂_dvd
    have hu_unit :
        IsUnit (b1ToB₀ (algebraMap B₀_raw B₁_tmp (algebraMap P₁ B₀_raw (uRel q').1))) := by
      dsimp only [b1ToB₀]
      rw [IsLocalization.Away.lift_eq]
      have hf_eq : f.1 = (uRel q').1 * (f₁.1 * c) := by
        change f₁.1 * f₂.1 = _; rw [hc]; ring
      have hmul : algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1) =
          algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw (uRel q').1) *
            algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw (f₁.1 * c)) := by
        rw [← map_mul, ← map_mul]
        exact congrArg (fun x ↦ algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw x)) hf_eq
      have hu : IsUnit (algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1)) :=
        IsLocalization.Away.algebraMap_isUnit (algebraMap P₁ B₀_raw f.1)
      rw [hmul] at hu
      exact isUnit_of_mul_isUnit_left hu
    apply hu_unit.mul_left_cancel
    rw [mul_zero, RingHom.comp_apply, ← map_mul, huRel q', map_zero]
  let φ₀ : E →+* B₀ :=
    (Ideal.Quotient.lift (RingHom.ker πE) (b1ToB₀.comp ψPoly)
      (fun a ha ↦ RingHom.mem_ker.mp (hkerE_le ha))).comp
      (Ideal.quotientKerAlgEquivOfSurjective hπE_surj).symm.toRingEquiv.toRingHom
  have hφ₀_comp : φ₀.comp πE.toRingHom = b1ToB₀.comp ψPoly := by
    apply RingHom.ext
    intro p
    have hq : (Ideal.quotientKerAlgEquivOfSurjective hπE_surj).symm (πE p) =
        Ideal.Quotient.mk (RingHom.ker πE) p := by
      apply (Ideal.quotientKerAlgEquivOfSurjective hπE_surj).injective
      simp
    change Ideal.Quotient.lift (RingHom.ker πE) (b1ToB₀.comp ψPoly)
      (fun a ha ↦ RingHom.mem_ker.mp (hkerE_le ha))
      ((Ideal.quotientKerAlgEquivOfSurjective hπE_surj).symm (πE p)) = (b1ToB₀.comp ψPoly) p
    rw [hq, Ideal.Quotient.lift_mk]
  have hι₀_φ₀ : ι₀.comp φ₀ = φ := by
    apply RingHom.ext
    intro e
    obtain ⟨p, rfl⟩ := hπE_surj e
    have h1 := DFunLike.congr_fun hφ₀_comp p
    have h2 := DFunLike.congr_fun hι₁_ψPoly p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2 ⊢
    rw [h1, ← RingHom.comp_apply, hι₀_b1, h2]
  -- 3. `B₀` is of finite type over `ℤ`.
  have _ : Algebra.FiniteType ℤ P₁ := Algebra.FiniteType.trans (S := Λ₁) inferInstance inferInstance
  have _ : Algebra.FiniteType ℤ (MvPolynomial (Fin r) P₁) :=
    Algebra.FiniteType.trans (S := P₁) inferInstance inferInstance
  have _ : Algebra.FiniteType ℤ B₀_raw :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin r) P₁) inferInstance inferInstance
  have hB₀_ft : @Algebra.FiniteType ℤ B₀ _ _ (Ring.toIntAlgebra B₀) := by
    have hft : Algebra.FiniteType ℤ B₀ := inferInstance
    convert hft
    exact Subsingleton.elim _ _
  -- 4. Identify `Localization.AtPrime 𝔭₀` with `Localization.AtPrime 𝔪_B` and compare quotients.
  let 𝔪B : Ideal B.obj := (maximalIdeal R₀).map (algebraMap R₀ B.obj)
  have h𝔪B_max : 𝔪B.IsMaximal := by
    let eRes : (R₀ ⧸ maximalIdeal R₀) ≃+* (B.obj ⧸ 𝔪B) :=
      RingEquiv.ofBijective (TauCeti.Henselization.reducedMap (maximalIdeal R₀) B.obj)
        ((TauCeti.Henselization.isNeighbourhood_iff (maximalIdeal R₀) B.obj).mp B.property).2
    have hFieldR₀ : IsField (R₀ ⧸ maximalIdeal R₀) :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient (maximalIdeal R₀)).mp inferInstance
    have hField : IsField (B.obj ⧸ 𝔪B) :=
      { exists_pair_ne := ⟨eRes 0, eRes 1, fun h ↦ by
          have h01 : (0 : R₀ ⧸ maximalIdeal R₀) = 1 := eRes.injective h
          obtain ⟨c, d, hne⟩ := hFieldR₀.exists_pair_ne
          have hzero : ∀ x : R₀ ⧸ maximalIdeal R₀, x = 0 := fun x ↦ by
            calc x = x * 1 := (mul_one x).symm
              _ = x * 0 := by rw [← h01]
              _ = 0 := mul_zero x
          exact hne (by rw [hzero c, hzero d])⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {a} ha ↦ by
          have ha' : eRes.symm a ≠ 0 := fun h ↦ ha (by simpa using congrArg eRes h)
          obtain ⟨b, hb⟩ := hFieldR₀.mul_inv_cancel ha'
          refine ⟨eRes b, ?_⟩
          have h1 := congrArg eRes hb
          simpa [map_mul, map_one] using h1 }
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔪B).mpr hField
  have h𝔪B_prime : 𝔪B.IsPrime := h𝔪B_max.isPrime
  let 𝔭₀ : PrimeSpectrum B₀ := ⟨𝔪B.comap ι₀, Ideal.IsPrime.comap ι₀⟩
  let _ : Algebra B₀ B.obj := ι₀.toAlgebra
  have hι₀_raw : ι₀.comp (algebraMap B₀_raw B₀) = ι_raw := by
    apply RingHom.ext; intro x; dsimp only [ι₀]; exact IsLocalization.Away.lift_eq _ hf_unit x
  have _ : IsScalarTower B₀_raw B₀ B.obj := IsScalarTower.of_algebraMap_eq' hι₀_raw.symm
  let MB₀ : Submonoid B₀ := (Algebra.algebraMapSubmonoid B₀_raw M).map (algebraMap B₀_raw B₀)
  have hB_loc_B₀ : IsLocalization MB₀ B.obj := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, x, hx, rfl⟩
      have hu := IsLocalization.map_units (M := Algebra.algebraMapSubmonoid B₀_raw M) B.obj ⟨x, hx⟩
      simpa only [← IsScalarTower.algebraMap_apply B₀_raw B₀ B.obj] using hu
    · intro z
      obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B₀_raw M) z
      refine ⟨⟨algebraMap B₀_raw B₀ a, ⟨algebraMap B₀_raw B₀ s.1, s.1, s.2, rfl⟩⟩, ?_⟩
      simpa only [← IsScalarTower.algebraMap_apply B₀_raw B₀ B.obj] using h
    · intro x y hxy
      change ι₀ x = ι₀ y at hxy
      obtain ⟨⟨a, ⟨_, kx, rfl⟩⟩, hx⟩ :=
        IsLocalization.surj (Submonoid.powers (algebraMap P₁ B₀_raw f.1)) x
      obtain ⟨⟨b, ⟨_, ky, rfl⟩⟩, hy⟩ :=
        IsLocalization.surj (Submonoid.powers (algebraMap P₁ B₀_raw f.1)) y
      have hEq_raw : ι_raw (a * algebraMap P₁ B₀_raw f.1 ^ ky) =
          ι_raw (b * algebraMap P₁ B₀_raw f.1 ^ kx) := by
        have hx'' : ι₀ x * ι_raw (algebraMap P₁ B₀_raw f.1 ^ kx) = ι_raw a := by
          have h := congrArg ι₀ hx
          rw [map_mul] at h
          have h1 : ι₀ (algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1 ^ kx)) =
              ι_raw (algebraMap P₁ B₀_raw f.1 ^ kx) := DFunLike.congr_fun hι₀_raw _
          have h2 : ι₀ (algebraMap B₀_raw B₀ a) = ι_raw a := DFunLike.congr_fun hι₀_raw a
          rwa [h1, h2] at h
        have hy'' : ι₀ y * ι_raw (algebraMap P₁ B₀_raw f.1 ^ ky) = ι_raw b := by
          have h := congrArg ι₀ hy
          rw [map_mul] at h
          have h1 : ι₀ (algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1 ^ ky)) =
              ι_raw (algebraMap P₁ B₀_raw f.1 ^ ky) := DFunLike.congr_fun hι₀_raw _
          have h2 : ι₀ (algebraMap B₀_raw B₀ b) = ι_raw b := DFunLike.congr_fun hι₀_raw b
          rwa [h1, h2] at h
        calc ι_raw (a * algebraMap P₁ B₀_raw f.1 ^ ky)
            = ι_raw a * ι_raw (algebraMap P₁ B₀_raw f.1 ^ ky) := map_mul _ _ _
          _ = ι₀ x * ι_raw (algebraMap P₁ B₀_raw f.1 ^ kx) *
                ι_raw (algebraMap P₁ B₀_raw f.1 ^ ky) := by rw [← hx'']
          _ = ι₀ y * ι_raw (algebraMap P₁ B₀_raw f.1 ^ ky) *
                ι_raw (algebraMap P₁ B₀_raw f.1 ^ kx) := by rw [hxy]; ring
          _ = ι_raw b * ι_raw (algebraMap P₁ B₀_raw f.1 ^ kx) := by rw [hy'']
          _ = ι_raw (b * algebraMap P₁ B₀_raw f.1 ^ kx) := (map_mul _ _ _).symm
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists
        (Algebra.algebraMapSubmonoid B₀_raw M) B.obj).mp hEq_raw
      let fk : B₀_raw := algebraMap P₁ B₀_raw f.1 ^ (kx + ky)
      have hfk_mem : fk ∈ Algebra.algebraMapSubmonoid B₀_raw M :=
        ⟨f.1 ^ (kx + ky), pow_mem f.2 _, by simp [fk]⟩
      refine ⟨⟨algebraMap B₀_raw B₀ (c.1 * fk), c.1 * fk, mul_mem c.2 hfk_mem, rfl⟩, ?_⟩
      have h1 : algebraMap B₀_raw B₀ (c.1 * fk) * x =
          algebraMap B₀_raw B₀ (c.1 * (a * algebraMap P₁ B₀_raw f.1 ^ ky)) := by
        calc algebraMap B₀_raw B₀ (c.1 * fk) * x
            = algebraMap B₀_raw B₀ c.1 * algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1 ^ ky) *
                (x * algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1 ^ kx)) := by
              simp only [fk, pow_add, map_mul]; ring
          _ = algebraMap B₀_raw B₀ c.1 * algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1 ^ ky) *
                algebraMap B₀_raw B₀ a := by rw [hx]
          _ = algebraMap B₀_raw B₀ (c.1 * (a * algebraMap P₁ B₀_raw f.1 ^ ky)) := by
              simp only [map_mul]; ring
      have h2 : algebraMap B₀_raw B₀ (c.1 * fk) * y =
          algebraMap B₀_raw B₀ (c.1 * (b * algebraMap P₁ B₀_raw f.1 ^ kx)) := by
        calc algebraMap B₀_raw B₀ (c.1 * fk) * y
            = algebraMap B₀_raw B₀ c.1 * algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1 ^ kx) *
                (y * algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1 ^ ky)) := by
              simp only [fk, pow_add, map_mul]; ring
          _ = algebraMap B₀_raw B₀ c.1 * algebraMap B₀_raw B₀ (algebraMap P₁ B₀_raw f.1 ^ kx) *
                algebraMap B₀_raw B₀ b := by rw [hy]
          _ = algebraMap B₀_raw B₀ (c.1 * (b * algebraMap P₁ B₀_raw f.1 ^ kx)) := by
              simp only [map_mul]; ring
      rw [h1, h2, hc]
  have _ : IsLocalization.AtPrime (Localization.AtPrime 𝔪B) 𝔭₀.asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization MB₀
      (Localization.AtPrime 𝔪B) 𝔪B
  let eLoc : Localization.AtPrime 𝔭₀.asIdeal ≃ₐ[B₀] Localization.AtPrime 𝔪B :=
    IsLocalization.algEquiv 𝔭₀.asIdeal.primeCompl _ _
  -- Lift `stage B : B.obj →+* A` to `Localization.AtPrime 𝔪B →+* A`.
  have hstage_max : 𝔪B.map (TauCeti.Henselization.stage (maximalIdeal R₀) B).toRingHom ≤
      maximalIdeal A := by
    change ((maximalIdeal R₀).map (algebraMap R₀ B.obj)).map
      (TauCeti.Henselization.stage (maximalIdeal R₀) B).toRingHom ≤ maximalIdeal A
    rw [Ideal.map_map]
    have hst : (TauCeti.Henselization.stage (maximalIdeal R₀) B).toRingHom.comp
        (algebraMap R₀ B.obj) = algebraMap R₀ A :=
      (TauCeti.Henselization.stage (maximalIdeal R₀) B).comp_algebraMap
    rw [hst, TauCeti.Henselization.maximalIdeal_eq_extended]
  have hstage_units : ∀ y : 𝔪B.primeCompl,
      IsUnit (TauCeti.Henselization.stage (maximalIdeal R₀) B y.1) := by
    intro y
    by_contra hnu
    have hmem : TauCeti.Henselization.stage (maximalIdeal R₀) B y.1 ∈ maximalIdeal A :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hcomap : 𝔪B = (maximalIdeal A).comap
        (TauCeti.Henselization.stage (maximalIdeal R₀) B).toRingHom := by
      refine h𝔪B_max.eq_of_le ?_ (Ideal.map_le_iff_le_comap.mp hstage_max)
      intro htop
      have h1 : (1 : A) ∈ maximalIdeal A := by
        have : (1 : B.obj) ∈ (maximalIdeal A).comap
            (TauCeti.Henselization.stage (maximalIdeal R₀) B).toRingHom := by
          rw [htop]; trivial
        simp at this
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hy_mem : y.1 ∈ 𝔪B := (SetLike.ext_iff.mp hcomap y.1).mpr hmem
    exact y.2 hy_mem
  let locBToA : Localization.AtPrime 𝔪B →+* A :=
    IsLocalization.lift (M := 𝔪B.primeCompl)
      (g := (TauCeti.Henselization.stage (maximalIdeal R₀) B).toRingHom) hstage_units
  let locToHensel : Localization.AtPrime 𝔭₀.asIdeal →+* A := locBToA.comp eLoc.toRingHom
  have hlocToHensel_alg : locToHensel.comp (algebraMap B₀ (Localization.AtPrime 𝔭₀.asIdeal)) =
      (TauCeti.Henselization.stage (maximalIdeal R₀) B).toRingHom.comp ι₀ := by
    apply RingHom.ext
    intro x
    change locBToA (eLoc (algebraMap B₀ (Localization.AtPrime 𝔭₀.asIdeal) x)) = _
    rw [eLoc.commutes]
    change locBToA (algebraMap B.obj (Localization.AtPrime 𝔪B) (ι₀ x)) = _
    exact IsLocalization.lift_eq (M := 𝔪B.primeCompl) _ (ι₀ x)
  have hlocBToA_local : IsLocalHom locBToA := by
    refine ((IsLocalRing.local_hom_tfae locBToA).out 1 3).mpr ?_
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪B (Localization.AtPrime 𝔪B),
      Ideal.map_map]
    have hcomp : locBToA.comp (algebraMap B.obj (Localization.AtPrime 𝔪B)) =
        (TauCeti.Henselization.stage (maximalIdeal R₀) B).toRingHom :=
      RingHom.ext fun b ↦ IsLocalization.lift_eq (M := 𝔪B.primeCompl) _ b
    rw [hcomp]
    exact hstage_max
  have _ : IsLocalHom eLoc.toRingHom :=
    ⟨fun a ha ↦ by simpa using ha.map eLoc.symm.toRingHom⟩
  have hlocToHensel_local : IsLocalHom locToHensel :=
    RingHom.isLocalHom_comp locBToA eLoc.toRingHom
  refine ⟨B₀, inferInstance, hB₀_ft, φ₀, ι₀, 𝔭₀, locToHensel, hlocToHensel_local, hι₀_φ₀,
    hlocToHensel_alg, fun k ↦ spreadOut_quotient_pow_bijective B rfl eLoc.toRingEquiv
      locBToA (fun b ↦ IsLocalization.lift_eq (M := 𝔪B.primeCompl) _ b) hlocBToA_local
      locToHensel rfl hlocToHensel_local k⟩

end SpreadOut

end TauCeti.AlgebraicGeometry
