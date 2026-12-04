module

public import PaperLib.AlgebraicGeometry.ArtinModuli.AlgebraizationDescent

import Mathlib.RingTheory.AdicCompletion.RingHom
import TauCeti.RingTheory.MvPowerSeries.Evaluation

/-!
# Proof of Artin's Algebraization Theorem

This module proves `artin_algebraization_core`, the (under standard Lean axioms) core of Artin's
Algebraization Theorem
(Artin 1969, Thm. 1.6; Stacks Tag 07X8). Given a limit-preserving functor
`F : CommAlgCat.{u} k ⥤ Type u`, a complete Noetherian local `k`-algebra `(R, πR)` with residue
field `k`, and a formally versal element `ξ ∈ F(R)`, we construct a finite-type augmented
`k`-algebra `(B, πB)`, an element `η ∈ F(B)`, and a morphism `ι : B ⟶ R` inducing isomorphisms on
all infinitesimal quotients and matching `η` with `ξ` at every order:

1. **Cohen presentation** (`cohen_presentation`): present `R ≃ₐ[k] k⟦X₀, …, X_{r-1}⟧ ⧸ I` and
   identify every Artinian truncation `R ⧸ (ker πR)^n` with `k⟦X⟧ ⧸ (𝔪^n ⊔ I)`.
2. **Filtered descent & Artin approximation**: choose a standard basis `f` of `I` with syzygy lifts
   `t`, descend `ξ` to `psSubalg S₁ ⧸ psSubalgIdeal f` via `exists_subalgebra_stage_descent`,
   approximate the generators via `polynomial_artin_approximation`, and lift to an étale
   neighbourhood `E` of `(k[X], (X))` via `exists_stage_family_eq_zero`.
3. **Étale-quotient identification & Hilbert flatness** (`neighbourhood_quotient_data`): define
   `B := E ⧸ (f_E)`, show `Algebra.FiniteType k B`, identify `B ⧸ (ker πB)^n` with
   `k⟦X⟧ ⧸ (𝔪^n ⊔ I')`, and deduce equal Artinian `k`-dimensions from
   `initialIdeal_eq_of_standardBasis_perturbation`.
4. **Versal lifting & completion assembly** (`assemble_algebraization_from_lifts`): lift the
   canonical mod-`𝔪²` isomorphism compatibly using formal versality of `ξ`, upgrade surjections
   (via `surjective_of_surjective_mod_sq`) to bijections by equal dimension, and assemble their
   inverses into `ι : B ⟶ R` via `IsAdicComplete.liftAlgHom`.

## Main declarations

- `TauCeti.Deformation.artin_algebraization_core`: core pure-proof under standard Lean axioms of
  Artin's algebraization
  theorem, called by `TauCeti.Deformation.artin_algebraization`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace TauCeti.Deformation

/-! ### 1. Cohen Presentation and Power-Series Quotients -/

section CohenPresentation

/-- Cohen presentation for a complete Noetherian local `k`-algebra `(R, πR)` with residue field
`k`: there exist `r : ℕ` and a surjective `k`-algebra map `φ : k⟦X₀, …, X_{r-1}⟧ →ₐ[k] R`
intertwining `πR` with `constantCoeff` and pulling `(ker πR)^n` back to `𝔪^n ⊔ ker φ`. -/
private theorem cohen_presentation {k : Type u} [Field k]
    (R : CommAlgCat.{u} k) [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (πR : R ⟶ CommAlgCat.of k k)
    (hπR : RingHom.ker πR.hom.toRingHom = IsLocalRing.maximalIdeal R) :
    ∃ (r : ℕ) (φ : MvPowerSeries (Fin r) k →ₐ[k] R),
      Function.Surjective φ ∧
      (∀ g, πR.hom (φ g) = MvPowerSeries.constantCoeff g) ∧
      RingHom.ker φ.toRingHom ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ∧
      (∀ n : ℕ,
        RingHom.ker (((Ideal.Quotient.mkₐ k (RingHom.ker πR.hom.toRingHom ^ n)).comp φ).toRingHom) =
          IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ n ⊔ RingHom.ker φ.toRingHom) := by
  classical
  obtain ⟨Sgen, hSgen⟩ := IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)
  let r : ℕ := Sgen.card
  let xR : Fin r → R := fun i ↦ (Sgen.equivFin.symm i).1
  have hxR_span : Ideal.span (Set.range xR) = IsLocalRing.maximalIdeal R := by
    rw [← hSgen]
    congr 1
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (Sgen.equivFin.symm i).2
    · intro ha
      exact ⟨Sgen.equivFin ⟨a, ha⟩, by simp [xR]⟩
  have hres_surj : Function.Surjective
      ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).comp (algebraMap k R)) := by
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨πR.hom a, ?_⟩
    simp only [RingHom.comp_apply]
    rw [Ideal.Quotient.eq, ← hπR, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  obtain ⟨φ_ring, hφ_surj, hφ_C, hφ_X⟩ :=
    MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete (algebraMap k R) hres_surj xR hxR_span
  let P := MvPowerSeries (Fin r) k
  let 𝔪 := IsLocalRing.maximalIdeal P
  let φ : P →ₐ[k] R :=
    { toRingHom := φ_ring
      commutes' := fun c ↦ DFunLike.congr_fun hφ_C c }
  have hφ_X' : ∀ i : Fin r, φ (MvPowerSeries.X i) = xR i := hφ_X
  have hπR_comp : ∀ g : P, πR.hom (φ g) = MvPowerSeries.constantCoeff g := by
    intro g
    have hmem : g - MvPowerSeries.C (MvPowerSeries.constantCoeff g) ∈ 𝔪 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
        map_sub, MvPowerSeries.constantCoeff_C, sub_self]
      exact not_isUnit_zero
    dsimp only [𝔪] at hmem
    rw [mvPowerSeries_maximalIdeal_eq_span_X] at hmem
    have hmap_le : Ideal.span (Set.range (MvPowerSeries.X : Fin r → P)) ≤
        RingHom.ker (πR.hom.comp φ).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, hφ_X']
      have hxi : xR i ∈ RingHom.ker πR.hom.toRingHom :=
        hπR.symm ▸ (hxR_span ▸ Ideal.subset_span ⟨i, rfl⟩)
      exact hxi
    have h0 : πR.hom (φ (g - MvPowerSeries.C (MvPowerSeries.constantCoeff g))) = 0 := hmap_le hmem
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [h0]
    change πR.hom (φ (algebraMap k P (MvPowerSeries.constantCoeff g))) = _
    rw [AlgHom.commutes, AlgHom.commutes]
    rfl
  have hI_le_𝔪 : RingHom.ker φ.toRingHom ≤ 𝔪 := by
    intro g hg
    have hg0 : φ g = 0 := hg
    have hc : MvPowerSeries.constantCoeff g = 0 := by
      rw [← hπR_comp g, hg0, map_zero]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, hc]
    exact not_isUnit_zero
  have h𝔪_map : 𝔪.map φ.toRingHom = RingHom.ker πR.hom.toRingHom := by
    dsimp only [𝔪]
    rw [mvPowerSeries_maximalIdeal_eq_span_X, Ideal.map_span, ← Set.range_comp]
    have hcomp : φ.toRingHom ∘ (MvPowerSeries.X : Fin r → P) = xR := funext hφ_X'
    rw [hcomp, hxR_span, hπR]
  refine ⟨r, φ, hφ_surj, hπR_comp, hI_le_𝔪, fun n ↦ ?_⟩
  ext g
  change Ideal.Quotient.mk (RingHom.ker πR.hom.toRingHom ^ n) (φ g) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  rw [← h𝔪_map, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective φ.toRingHom hφ_surj]
  constructor
  · rintro ⟨h, hh, hgh⟩
    have hsub : g - h ∈ RingHom.ker φ.toRingHom := by
      change φ (g - h) = 0
      rw [map_sub, show φ h = φ g from hgh, sub_self]
    have hdecomp : g = h + (g - h) := by ring
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hh) (Ideal.mem_sup_right hsub)
  · intro hg
    rw [Submodule.mem_sup] at hg
    obtain ⟨h, hh, u, hu, rfl⟩ := hg
    refine ⟨h, hh, ?_⟩
    have hu0 : φ u = 0 := hu
    change φ h = φ (h + u)
    rw [map_add, hu0, add_zero]

end CohenPresentation

/-! ### 2. Étale Neighbourhood Quotients Identified with Power-Series Quotients -/

section NeighbourhoodQuotients

/-- For an étale neighbourhood `E` of `(k[X₀, …, X_{r-1}], (X))` and a finite family `f_E` in
`E.obj` mapping into `𝔪 ⊂ k⟦X⟧`, the quotient `B := E.obj ⧸ (f_E)` is of finite type over `k`,
carries the augmentation `πB` induced by `constantCoeff ∘ ψ_E`, and satisfies
`B ⧸ (ker πB)^n ≃ₐ[k] k⟦X⟧ ⧸ (𝔪^n ⊔ (ψ_E ∘ f_E))` for every `n : ℕ`. -/
private theorem neighbourhood_quotient_data {k : Type u} [Field k] {r m : ℕ}
    (E : TauCeti.Henselization.Neighbourhood.{u, u} (MvPolynomial.idealOfVars (Fin r) k))
    [Algebra k E.obj] [IsScalarTower k (MvPolynomial (Fin r) k) E.obj]
    (f_E : Fin m → E.obj)
    (hf_mem : ∀ j,
      polyHenselToPowerSeries r
        (TauCeti.Henselization.stage (MvPolynomial.idealOfVars (Fin r) k) E (f_E j)) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k)) :
    let P := MvPowerSeries (Fin r) k
    let 𝔪 := IsLocalRing.maximalIdeal P
    let ψ_E : E.obj →ₐ[MvPolynomial (Fin r) k] P :=
      (polyHenselToPowerSeries r).comp
        (TauCeti.Henselization.stage (MvPolynomial.idealOfVars (Fin r) k) E)
    let J_E : Ideal E.obj := Ideal.span (Set.range f_E)
    let I' : Ideal P := Ideal.span (Set.range fun j ↦ ψ_E (f_E j))
    ∃ (πB : (E.obj ⧸ J_E) →ₐ[k] k),
      (∀ e₀ : E.obj, πB (Ideal.Quotient.mk J_E e₀) = MvPowerSeries.constantCoeff (ψ_E e₀)) ∧
      Algebra.FiniteType k (E.obj ⧸ J_E) ∧
      ∀ n : ℕ, ∃ e : ((E.obj ⧸ J_E) ⧸ RingHom.ker πB.toRingHom ^ n) ≃ₐ[k] (P ⧸ (𝔪 ^ n ⊔ I')),
        ∀ e₀ : E.obj,
          e (Ideal.Quotient.mk (RingHom.ker πB.toRingHom ^ n) (Ideal.Quotient.mk J_E e₀)) =
            Ideal.Quotient.mk (𝔪 ^ n ⊔ I') (ψ_E e₀) := by
  let R₀ := MvPolynomial (Fin r) k
  let I₀ := MvPolynomial.idealOfVars (Fin r) k
  let P := MvPowerSeries (Fin r) k
  let 𝔪 := IsLocalRing.maximalIdeal P
  let ψ_E : E.obj →ₐ[R₀] P :=
    (polyHenselToPowerSeries r).comp (TauCeti.Henselization.stage I₀ E)
  let ψ_E_k : E.obj →ₐ[k] P := ψ_E.restrictScalars k
  let J_E : Ideal E.obj := Ideal.span (Set.range f_E)
  let I' : Ideal P := Ideal.span (Set.range fun j ↦ ψ_E (f_E j))
  have hJE_map : J_E.map ψ_E.toRingHom = I' := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  let constAlg : P →ₐ[k] k :=
    { toRingHom := MvPowerSeries.constantCoeff
      commutes' := fun c ↦ MvPowerSeries.constantCoeff_C c }
  let πE : E.obj →ₐ[k] k := constAlg.comp ψ_E_k
  have halg_coe : ∀ p : R₀, algebraMap R₀ P p = (p : P) := fun p ↦ by
    change MvPolynomial.coeToMvPowerSeries.algHom k p = (p : P)
    rw [MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self, MvPowerSeries.map_id]
    rfl
  let qE_alg (n : ℕ) : E.obj ⧸ (I₀.map (algebraMap R₀ E.obj)) ^ n →ₐ[k] P ⧸ 𝔪 ^ n :=
    Ideal.Quotient.liftₐ ((I₀.map (algebraMap R₀ E.obj)) ^ n)
      ((Ideal.Quotient.mkₐ k (𝔪 ^ n)).comp ψ_E_k) (fun a ha ↦ by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        have h1 : ψ_E a ∈ ((I₀.map (algebraMap R₀ E.obj)) ^ n).map ψ_E.toRingHom :=
          Ideal.mem_map_of_mem _ ha
        have hcomp_alg : ψ_E.toRingHom.comp (algebraMap R₀ E.obj) = algebraMap R₀ P :=
          ψ_E.comp_algebraMap
        rw [Ideal.map_pow, Ideal.map_map, hcomp_alg] at h1
        have h2 : I₀.map (algebraMap R₀ P) ≤ 𝔪 := by
          dsimp only [I₀, 𝔪]
          rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rw [SetLike.mem_coe, halg_coe, MvPolynomial.coe_X, mvPowerSeries_maximalIdeal_eq_span_X]
          exact Ideal.subset_span ⟨i, rfl⟩
        exact Ideal.pow_right_mono h2 n h1)
  have hqE_bij : ∀ n : ℕ, Function.Bijective (qE_alg n) := by
    intro n
    let eRed : (R₀ ⧸ I₀ ^ n) ≃ₐ[k] (E.obj ⧸ (I₀.map (algebraMap R₀ E.obj)) ^ n) :=
      (AlgEquiv.ofBijective
        { toRingHom := TauCeti.Henselization.reducedMap (I₀ ^ n) E.obj
          commutes' := fun c ↦ by
            change TauCeti.Henselization.reducedMap (I₀ ^ n) E.obj
              (Ideal.Quotient.mk (I₀ ^ n) (algebraMap k R₀ c)) =
              Ideal.Quotient.mk _ (algebraMap k E.obj c)
            rw [TauCeti.Henselization.reducedMap_mk,
              ← IsScalarTower.algebraMap_apply k R₀ E.obj] }
        (neighbourhood_quotient_pow_bijective I₀ E n)).trans
        (Ideal.quotientEquivAlgOfEq k (Ideal.map_pow (algebraMap R₀ E.obj) I₀ n))
    have heRed : ∀ p : R₀,
        eRed (Ideal.Quotient.mk (I₀ ^ n) p) =
          Ideal.Quotient.mk ((I₀.map (algebraMap R₀ E.obj)) ^ n) (algebraMap R₀ E.obj p) := by
      intro p
      simp only [eRed, AlgEquiv.trans_apply, AlgEquiv.ofBijective_apply]
      change Ideal.quotientEquivAlgOfEq k (Ideal.map_pow (algebraMap R₀ E.obj) I₀ n)
        (TauCeti.Henselization.reducedMap (I₀ ^ n) E.obj (Ideal.Quotient.mk (I₀ ^ n) p)) = _
      rw [TauCeti.Henselization.reducedMap_mk]
      rfl
    have hcomp : (qE_alg n).comp eRed.toAlgHom = (polyQuotientPowEquiv r n).toAlgHom := by
      apply AlgHom.ext
      intro q₀
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q₀
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, heRed]
      change Ideal.Quotient.mk (𝔪 ^ n) (ψ_E (algebraMap R₀ E.obj p)) =
        polyQuotientPowEquiv r n (Ideal.Quotient.mk (I₀ ^ n) p)
      rw [ψ_E.commutes, polyQuotientPowEquiv_mk, halg_coe p]
    have hfun : (qE_alg n : _ → _) =
        (polyQuotientPowEquiv r n : _ → _) ∘ (eRed.symm : _ → _) := by
      funext y₀
      have h := DFunLike.congr_fun hcomp (eRed.symm y₀)
      simpa using h
    rw [hfun]
    exact (polyQuotientPowEquiv r n).bijective.comp eRed.symm.bijective
  have hker_πE : RingHom.ker πE.toRingHom = I₀.map (algebraMap R₀ E.obj) := by
    ext e₀
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : πE e₀ = 0 ↔ ψ_E e₀ ∈ 𝔪 := by
      change MvPowerSeries.constantCoeff (ψ_E e₀) = 0 ↔ _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
        isUnit_iff_ne_zero, not_not]
    rw [h1, ← pow_one 𝔪, ← Ideal.Quotient.eq_zero_iff_mem]
    have h2 : Ideal.Quotient.mk (𝔪 ^ 1) (ψ_E e₀) =
        qE_alg 1 (Ideal.Quotient.mk ((I₀.map (algebraMap R₀ E.obj)) ^ 1) e₀) := rfl
    rw [h2, ← map_zero (qE_alg 1), (hqE_bij 1).1.eq_iff, Ideal.Quotient.eq_zero_iff_mem, pow_one]
  have hJE_le_ker : J_E ≤ RingHom.ker πE.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change MvPowerSeries.constantCoeff (ψ_E (f_E j)) = 0
    have hmem : ψ_E (f_E j) ∈ 𝔪 := hf_mem j
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_not] at hmem
    exact hmem
  let πB : (E.obj ⧸ J_E) →ₐ[k] k := Ideal.Quotient.liftₐ J_E πE hJE_le_ker
  have hft : Algebra.FiniteType k (E.obj ⧸ J_E) := by
    have : Algebra.Etale R₀ E.obj :=
      ((TauCeti.Henselization.isNeighbourhood_iff I₀ E.obj).mp E.property).1
    have : Algebra.FiniteType R₀ E.obj := Algebra.FiniteType.of_finitePresentation
    have : Algebra.FiniteType k E.obj :=
      Algebra.FiniteType.trans (S := R₀) inferInstance inferInstance
    exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J_E) Ideal.Quotient.mk_surjective
  have hker_πB : RingHom.ker πB.toRingHom =
      (RingHom.ker πE.toRingHom).map (Ideal.Quotient.mk J_E) := by
    ext q
    obtain ⟨e₀, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · intro h
      exact ⟨e₀, h, rfl⟩
    · rintro ⟨e₁, he₁, hmk⟩
      have h0 : πE (e₁ - e₀) = 0 := hJE_le_ker (Ideal.Quotient.eq.mp hmk)
      rw [map_sub, sub_eq_zero] at h0
      change πE e₀ = 0
      rw [← h0]
      exact he₁
  refine ⟨πB, fun _ ↦ rfl, hft, fun n ↦ ?_⟩
  have hpow : RingHom.ker πB.toRingHom ^ n =
      (RingHom.ker πE.toRingHom ^ n ⊔ J_E).map (Ideal.Quotient.mkₐ k J_E) := by
    rw [hker_πB, ← Ideal.map_pow, Ideal.map_sup]
    change (RingHom.ker πE.toRingHom ^ n).map (Ideal.Quotient.mk J_E) =
      (RingHom.ker πE.toRingHom ^ n).map (Ideal.Quotient.mk J_E) ⊔
        J_E.map (Ideal.Quotient.mk J_E)
    rw [Ideal.map_quotient_self, sup_bot_eq]
  let e1 : ((E.obj ⧸ J_E) ⧸ RingHom.ker πB.toRingHom ^ n) ≃ₐ[k]
      (E.obj ⧸ (RingHom.ker πE.toRingHom ^ n ⊔ J_E)) :=
    (Ideal.quotientEquivAlgOfEq k hpow).trans
      (DoubleQuot.quotQuotEquivQuotOfLEₐ k le_sup_right)
  let e2 : (E.obj ⧸ (RingHom.ker πE.toRingHom ^ n ⊔ J_E)) ≃ₐ[k]
      ((E.obj ⧸ RingHom.ker πE.toRingHom ^ n) ⧸
        (RingHom.ker πE.toRingHom ^ n ⊔ J_E).map (Ideal.Quotient.mkₐ k _)) :=
    (DoubleQuot.quotQuotEquivQuotOfLEₐ k le_sup_left).symm
  let qE_eq : (E.obj ⧸ RingHom.ker πE.toRingHom ^ n) ≃ₐ[k] (P ⧸ 𝔪 ^ n) :=
    (Ideal.quotientEquivAlgOfEq k (congrArg (· ^ n) hker_πE)).trans
      (AlgEquiv.ofBijective (qE_alg n) (hqE_bij n))
  have hmap_ideals : (𝔪 ^ n ⊔ I').map (Ideal.Quotient.mkₐ k (𝔪 ^ n)) =
      ((RingHom.ker πE.toRingHom ^ n ⊔ J_E).map
        (Ideal.Quotient.mkₐ k (RingHom.ker πE.toRingHom ^ n))).map qE_eq.toRingHom := by
    symm
    rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_sup]
    change ((RingHom.ker πE.toRingHom ^ n).map (Ideal.Quotient.mk _)).map qE_eq.toRingHom ⊔
        (J_E.map (Ideal.Quotient.mk _)).map qE_eq.toRingHom =
      (𝔪 ^ n).map (Ideal.Quotient.mk _) ⊔ I'.map (Ideal.Quotient.mk _)
    rw [Ideal.map_quotient_self, Ideal.map_bot, Ideal.map_quotient_self, bot_sup_eq, bot_sup_eq,
      Ideal.map_map]
    have hcomp : qE_eq.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker πE.toRingHom ^ n)) =
        (Ideal.Quotient.mk (𝔪 ^ n)).comp ψ_E.toRingHom := by
      ext e₀
      rfl
    rw [hcomp, ← Ideal.map_map, hJE_map]
  let e3 := Ideal.quotientEquivAlg _ _ qE_eq hmap_ideals
  let e4 : ((P ⧸ 𝔪 ^ n) ⧸ (𝔪 ^ n ⊔ I').map (Ideal.Quotient.mkₐ k (𝔪 ^ n))) ≃ₐ[k]
      (P ⧸ (𝔪 ^ n ⊔ I')) :=
    DoubleQuot.quotQuotEquivQuotOfLEₐ k le_sup_left
  exact ⟨e1.trans (e2.trans (e3.trans e4)), fun _ ↦ rfl⟩

end NeighbourhoodQuotients

/-! ### 3. Inductive Versal Lifting and Completion Assembly -/

section VersalAssembly

/-- Given finite-dimensional Artinian quotients of `R` and `B` of equal `k`-dimension at every
order, together with a surjective mod-`𝔪²` comparison `α1 : R ⟶ B ⧸ (ker πB)²` matching `ξ` and
`η`, inductively lift via formal versality and assemble the inverse isomorphism into `ι : B ⟶ R`. -/
private theorem assemble_algebraization_from_lifts {k : Type u} [Field k]
    (F : CommAlgCat.{u} k ⥤ Type u)
    (R : CommAlgCat.{u} k) [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (πR : R ⟶ CommAlgCat.of k k)
    (hπR : RingHom.ker πR.hom.toRingHom = IsLocalRing.maximalIdeal R)
    (ξ : F.obj R)
    (hversal : ∀ {A' A : ArtinLocalAlg.{u, u} k k} (p : A' ⟶ A),
      Function.Surjective p.hom.left.hom →
      ∀ (f : R ⟶ A.obj.left), f ≫ A.obj.hom = πR →
      ∀ (η' : F.obj A'.obj.left), F.map f ξ = F.map p.hom.left η' →
      ∃ f' : R ⟶ A'.obj.left,
        f' ≫ A'.obj.hom = πR ∧ f' ≫ p.hom.left = f ∧ F.map f' ξ = η')
    (B_ring : Type u) [CommRing B_ring] [Algebra k B_ring]
    (πB_alg : B_ring →ₐ[k] k) (η : F.obj (CommAlgCat.of k B_ring))
    (hfin_R : ∀ n : ℕ, Module.Finite k (R ⧸ RingHom.ker πR.hom.toRingHom ^ n))
    (hfin_B : ∀ n : ℕ, Module.Finite k (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ n))
    (hfinrank_eq : ∀ n : ℕ,
      Module.finrank k (R ⧸ RingHom.ker πR.hom.toRingHom ^ n) =
        Module.finrank k (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ n))
    (α1 : R ⟶ (augQuotientArtin B_ring πB_alg 1 (hfin_B 2)).obj.left)
    (hα1_surj : Function.Surjective α1.hom)
    (hα1_aug : α1 ≫ (augQuotientArtin B_ring πB_alg 1 (hfin_B 2)).obj.hom = πR)
    (hα1_F : F.map α1 ξ =
      F.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (RingHom.ker πB_alg.toRingHom ^ 2))) η) :
    let B : CommAlgCat.{u} k := CommAlgCat.of k B_ring
    let πB : B ⟶ CommAlgCat.of k k := CommAlgCat.ofHom πB_alg
    ∃ (ι : B ⟶ R) (hcomp : ι ≫ πR = πB),
      (∀ n : ℕ, Function.Bijective
        (Ideal.quotientMap (I := RingHom.ker πB.hom.toRingHom ^ (n + 1))
          (RingHom.ker πR.hom.toRingHom ^ (n + 1)) ι.hom.toRingHom
          (by
            refine (Ideal.pow_right_mono ?_ (n + 1)).trans
              (Ideal.le_comap_pow ι.hom.toRingHom (n + 1))
            intro b hb
            rw [Ideal.mem_comap, RingHom.mem_ker]
            exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hcomp) b).trans hb))) ∧
      (∀ n : ℕ,
        F.map (ι ≫ CommAlgCat.ofHom
            (Ideal.Quotient.mkₐ k (RingHom.ker πR.hom.toRingHom ^ (n + 1)))) η =
          F.map (CommAlgCat.ofHom
            (Ideal.Quotient.mkₐ k (RingHom.ker πR.hom.toRingHom ^ (n + 1)))) ξ) := by
  let I_R : Ideal R := RingHom.ker πR.hom.toRingHom
  let B : CommAlgCat.{u} k := CommAlgCat.of k B_ring
  let πB : B ⟶ CommAlgCat.of k k := CommAlgCat.ofHom πB_alg
  let B_artin (n : ℕ) : ArtinLocalAlg.{u, u} k k :=
    augQuotientArtin B_ring πB_alg n (hfin_B (n + 1))
  let transB (n : ℕ) : B_artin (n + 1) ⟶ B_artin n :=
    augQuotientTransition B_ring πB_alg n (hfin_B (n + 2)) (hfin_B (n + 1))
  let qB (n : ℕ) : B ⟶ (B_artin n).obj.left :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (RingHom.ker πB_alg.toRingHom ^ (n + 1)))
  let ηn (n : ℕ) : F.obj (B_artin n).obj.left := F.map (qB n) η
  have hqB_compat : ∀ n : ℕ, qB (n + 1) ≫ (transB n).hom.left = qB n := fun n ↦ by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro b₀
    simp only [CommAlgCat.hom_comp, transB, augQuotientTransition_hom_left_hom]
    rfl
  let LiftState (n : ℕ) :=
    { f : R ⟶ (B_artin (n + 1)).obj.left //
        f ≫ (B_artin (n + 1)).obj.hom = πR ∧ F.map f ξ = ηn (n + 1) }
  let liftStep (n : ℕ) (prev : LiftState n) :
      { next : LiftState (n + 1) // next.1 ≫ (transB (n + 1)).hom.left = prev.1 } := by
    have hcompat : F.map prev.1 ξ = F.map (transB (n + 1)).hom.left (ηn (n + 2)) := by
      rw [prev.2.2]
      change F.map (qB (n + 1)) η = F.map (transB (n + 1)).hom.left (F.map (qB (n + 2)) η)
      rw [← CategoryTheory.Functor.map_comp_apply, hqB_compat (n + 1)]
    have hex := hversal (transB (n + 1))
      (augQuotientTransition_surjective B_ring πB_alg (n + 1) (hfin_B (n + 3)) (hfin_B (n + 2)))
      prev.1 prev.2.1 (ηn (n + 2)) hcompat
    exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2⟩,
      (Classical.choose_spec hex).2.1⟩
  let α_pos : ∀ n : ℕ, LiftState n :=
    Nat.rec ⟨α1, hα1_aug, hα1_F⟩ (fun n prev ↦ (liftStep n prev).1)
  have hα_pos_compat : ∀ n : ℕ, (α_pos (n + 1)).1 ≫ (transB (n + 1)).hom.left = (α_pos n).1 :=
    fun n ↦ (liftStep n (α_pos n)).2
  let α_all : ∀ n : ℕ, R ⟶ (B_artin n).obj.left
    | 0 => (α_pos 0).1 ≫ (transB 0).hom.left
    | n + 1 => (α_pos n).1
  have hα_aug : ∀ n : ℕ, α_all n ≫ (B_artin n).obj.hom = πR := by
    intro n
    cases n with
    | zero =>
      change ((α_pos 0).1 ≫ (transB 0).hom.left) ≫ (B_artin 0).obj.hom = πR
      rw [Category.assoc, (transB 0).hom.w]
      exact (α_pos 0).2.1
    | succ n => exact (α_pos n).2.1
  have hα_F : ∀ n : ℕ, F.map (α_all n) ξ = ηn n := by
    intro n
    cases n with
    | zero =>
      change F.map ((α_pos 0).1 ≫ (transB 0).hom.left) ξ = ηn 0
      rw [CategoryTheory.Functor.map_comp_apply, (α_pos 0).2.2]
      change F.map (transB 0).hom.left (F.map (qB 1) η) = F.map (qB 0) η
      rw [← CategoryTheory.Functor.map_comp_apply, hqB_compat 0]
    | succ n => exact (α_pos n).2.2
  have hα_compat : ∀ n : ℕ, α_all (n + 1) ≫ (transB n).hom.left = α_all n := by
    intro n
    cases n with
    | zero => rfl
    | succ n => exact hα_pos_compat n
  have hker_B_artin_pow :
      ∀ n : ℕ, RingHom.ker (B_artin n).augmentation.toRingHom ^ (n + 1) = ⊥ := by
    intro n
    have hker_eq : (RingHom.ker (B_artin n).augmentation.toRingHom :
          Ideal (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ (n + 1))) =
        (RingHom.ker πB_alg.toRingHom).map
          (Ideal.Quotient.mk (RingHom.ker πB_alg.toRingHom ^ (n + 1))) := by
      ext q₀
      obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective q₀
      change (B_artin n).augmentation
          (Ideal.Quotient.mk (RingHom.ker πB_alg.toRingHom ^ (n + 1)) b₀) = 0 ↔ _
      rw [augQuotientArtin_augmentation_mk,
        Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      constructor
      · intro hb
        exact ⟨b₀, hb, rfl⟩
      · rintro ⟨b₁, hb₁, hmk⟩
        have hdiff : b₁ - b₀ ∈ RingHom.ker πB_alg.toRingHom ^ (n + 1) := Ideal.Quotient.eq.mp hmk
        have hmem : b₁ - b₀ ∈ RingHom.ker πB_alg.toRingHom :=
          Ideal.pow_le_self (Nat.succ_ne_zero n) hdiff
        have h0 : πB_alg b₁ - πB_alg b₀ = 0 := by simpa [map_sub] using hmem
        rw [← sub_eq_zero.mp h0]
        exact hb₁
    change (RingHom.ker (B_artin n).augmentation.toRingHom :
        Ideal (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ (n + 1))) ^ (n + 1) = ⊥
    rw [hker_eq, ← Ideal.map_pow, Ideal.map_quotient_self]
  have hα_ker_le : ∀ n : ℕ, I_R ^ (n + 1) ≤ RingHom.ker (α_all n).hom.toRingHom := by
    intro n
    have h1 : I_R ≤ Ideal.comap (α_all n).hom.toRingHom
        (RingHom.ker (B_artin n).augmentation.toRingHom) := by
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have h := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hα_aug n)) a
      simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, B_artin,
        augQuotientArtin_obj_hom_hom] at h
      exact h.trans ha
    have h2 : I_R ^ (n + 1) ≤ Ideal.comap (α_all n).hom.toRingHom
        (RingHom.ker (B_artin n).augmentation.toRingHom ^ (n + 1)) :=
      (Ideal.pow_right_mono h1 (n + 1)).trans (Ideal.le_comap_pow _ (n + 1))
    rw [hker_B_artin_pow n, ← RingHom.ker_eq_comap_bot] at h2
    exact h2
  let φ_n (n : ℕ) :
      (R ⧸ I_R ^ (n + 1)) →ₐ[k] (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ (n + 1)) :=
    Ideal.Quotient.liftₐ (I_R ^ (n + 1)) (α_all n).hom (hα_ker_le n)
  have hα_surj : ∀ n : ℕ, Function.Surjective (α_all n).hom := by
    intro n
    cases n with
    | zero =>
      exact (augQuotientTransition_surjective B_ring πB_alg 0 (hfin_B 2) (hfin_B 1)).comp hα1_surj
    | succ n =>
      have hred : ∀ (m : ℕ) (a : R),
          Ideal.Quotient.factor (Ideal.pow_le_pow_right (show 2 ≤ m + 2 by omega))
            ((α_all (m + 1)).hom a) = α1.hom a := by
        intro m
        induction m with
        | zero =>
          intro a
          obtain ⟨b₀, hb₀⟩ := Ideal.Quotient.mk_surjective ((α_all 1).hom a)
          change Ideal.Quotient.factor _ ((α_all 1).hom a) = α1.hom a
          rw [← hb₀, Ideal.Quotient.factor_mk, hb₀]
        | succ m ih =>
          intro a
          have hcomp := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hα_compat (m + 1))) a
          simp only [CommAlgCat.hom_comp, transB, augQuotientTransition_hom_left_hom] at hcomp
          have hcomp' : Ideal.Quotient.factor
              (Ideal.pow_le_pow_right (Nat.le_succ (m + 2))) ((α_all (m + 2)).hom a) =
              (α_all (m + 1)).hom a := hcomp
          rw [← ih a, ← hcomp']
          obtain ⟨b₀, hb₀⟩ := Ideal.Quotient.mk_surjective ((α_all (m + 2)).hom a)
          rw [← hb₀]
          rfl
      refine surjective_of_surjective_mod_sq (B_artin (n + 1)).augmentation (α_all (n + 1)).hom
        (hker_B_artin_pow (n + 1)) fun b₀ ↦ ?_
      let red1 : (B_artin (n + 1)).obj.left →ₐ[k] (B_artin 1).obj.left :=
        Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (show 2 ≤ n + 2 by omega))
      obtain ⟨a, ha⟩ := hα1_surj (red1 b₀)
      refine ⟨a, ?_⟩
      have hred_eq : red1 (b₀ - (α_all (n + 1)).hom a) = 0 := by
        rw [map_sub, ← ha, sub_eq_zero]
        exact (hred n a).symm
      obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (b₀ - (α_all (n + 1)).hom a)
      rw [← hx₀] at hred_eq ⊢
      have hx₀_mem : x₀ ∈ RingHom.ker πB_alg.toRingHom ^ 2 :=
        Ideal.Quotient.eq_zero_iff_mem.mp hred_eq
      have hmap_sub : (RingHom.ker πB_alg.toRingHom ^ 2).map
          (Ideal.Quotient.mk (RingHom.ker πB_alg.toRingHom ^ (n + 2))) ≤
          (RingHom.ker (B_artin (n + 1)).augmentation.toRingHom :
            Ideal (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ (n + 2))) ^ 2 := by
        rw [Ideal.map_pow]
        refine Ideal.pow_right_mono ?_ 2
        intro q₁ hq₁
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hq₁
        obtain ⟨y₁, hy₁, rfl⟩ := hq₁
        change (B_artin (n + 1)).augmentation
            (Ideal.Quotient.mk (RingHom.ker πB_alg.toRingHom ^ (n + 2)) y₁) = 0
        rw [augQuotientArtin_augmentation_mk]
        exact hy₁
      exact hmap_sub (Ideal.mem_map_of_mem _ hx₀_mem)
  have hφ_n_bij : ∀ n : ℕ, Function.Bijective (φ_n n) := by
    intro n
    have hsurj : Function.Surjective (φ_n n) := fun b₀ ↦ by
      obtain ⟨a, ha⟩ := hα_surj n b₀
      exact ⟨Ideal.Quotient.mk _ a, ha⟩
    have : Module.Finite k (R ⧸ I_R ^ (n + 1)) := hfin_R (n + 1)
    have : Module.Finite k (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ (n + 1)) := hfin_B (n + 1)
    have hinj : Function.Injective (φ_n n) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (φ_n n).toLinearMap)
        (hfinrank_eq (n + 1))).mpr hsurj
    exact ⟨hinj, hsurj⟩
  let e_n (n : ℕ) : (R ⧸ I_R ^ (n + 1)) ≃ₐ[k] (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ (n + 1)) :=
    AlgEquiv.ofBijective (φ_n n) (hφ_n_bij n)
  have he_n_compat : ∀ (n : ℕ) (x : R ⧸ I_R ^ (n + 2)),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) (e_n (n + 1) x) =
        e_n n (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) x) := by
    intro n x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hα_compat n)) a
    simp only [CommAlgCat.hom_comp, transB, augQuotientTransition_hom_left_hom] at h
    exact h
  have : IsAdicComplete I_R R := by
    dsimp only [I_R]
    rw [hπR]
    infer_instance
  let β : (m : ℕ) → B_ring →ₐ[k] R ⧸ I_R ^ m
    | 0 => ((Ideal.Quotient.mkₐ k (I_R ^ 0)).comp (Algebra.ofId k R)).comp πB_alg
    | n + 1 => (e_n n).symm.toAlgHom.comp
        (Ideal.Quotient.mkₐ k (RingHom.ker πB_alg.toRingHom ^ (n + 1)))
  have hβ_succ : ∀ m : ℕ,
      (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right m.le_succ)).comp (β (m + 1)) = β m := by
    intro m
    cases m with
    | zero =>
      have : Subsingleton (R ⧸ I_R ^ 0) :=
        Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
      exact AlgHom.ext fun _ ↦ Subsingleton.elim _ _
    | succ n =>
      apply AlgHom.ext
      intro b₀
      apply (e_n n).injective
      simp only [β, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk]
      change e_n n (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
        ((e_n (n + 1)).symm (Ideal.Quotient.mk _ b₀))) =
        e_n n ((e_n n).symm (Ideal.Quotient.mk _ b₀))
      rw [← he_n_compat n, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
        Ideal.Quotient.factor_mk]
  have hβ_compat : ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂),
      (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hle)).comp (β m₂) = β m₁ := by
    intro m₁ m₂ hle
    induction hle with
    | refl =>
      apply AlgHom.ext
      intro b₀
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (β m₁ b₀)
      change Ideal.Quotient.factor (Ideal.pow_le_pow_right le_rfl) (β m₁ b₀) = β m₁ b₀
      rw [← ha, Ideal.Quotient.factor_mk, ha]
    | @step m₂ hle ih =>
      have hfac : Ideal.Quotient.factorₐ k
            (Ideal.pow_le_pow_right (I := I_R) (Nat.le_succ_of_le hle)) =
          (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (I := I_R) hle)).comp
            (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (I := I_R) m₂.le_succ)) := by
        apply AlgHom.ext
        intro q₀
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q₀
        rfl
      rw [hfac, AlgHom.comp_assoc, hβ_succ m₂, ih]
  let ι_alg : B_ring →ₐ[k] R := IsAdicComplete.liftAlgHom I_R β hβ_compat
  let ι : B ⟶ R := CommAlgCat.ofHom ι_alg
  have hι_mk : ∀ (n : ℕ) (b₀ : B_ring),
      Ideal.Quotient.mk (I_R ^ (n + 1)) (ι_alg b₀) =
        (e_n n).symm (Ideal.Quotient.mk (RingHom.ker πB_alg.toRingHom ^ (n + 1)) b₀) :=
    fun n b₀ ↦ IsAdicComplete.mk_liftAlgHom I_R β hβ_compat (n + 1) b₀
  have hcomp : ι ≫ πR = πB := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro b₀
    have h1 := congrArg (e_n 0) (hι_mk 0 b₀)
    rw [AlgEquiv.apply_symm_apply] at h1
    have h2 : (α_all 0).hom (ι_alg b₀) =
        Ideal.Quotient.mk (RingHom.ker πB_alg.toRingHom ^ 1) b₀ := h1
    have h3 := congrArg (B_artin 0).augmentation h2
    rw [augQuotientArtin_augmentation_mk] at h3
    have h4 := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hα_aug 0)) (ι_alg b₀)
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, B_artin,
      augQuotientArtin_obj_hom_hom] at h4
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, πB]
    exact h4.symm.trans h3
  refine ⟨ι, hcomp, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hEq : (Ideal.quotientMap (I := RingHom.ker πB.hom.toRingHom ^ (n + 1))
        (I_R ^ (n + 1)) ι.hom.toRingHom (by
        refine (Ideal.pow_right_mono ?_ (n + 1)).trans (Ideal.le_comap_pow ι.hom.toRingHom (n + 1))
        intro b₀ hb₀
        rw [Ideal.mem_comap, RingHom.mem_ker]
        exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hcomp) b₀).trans hb₀) :
        B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ (n + 1) → R ⧸ I_R ^ (n + 1)) =
        (e_n n).symm := by
      funext q₀
      obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective q₀
      exact hι_mk n b₀
    rw [hEq]
    exact (e_n n).symm.bijective
  · let qR : R ⟶ CommAlgCat.of k (R ⧸ I_R ^ (n + 1)) :=
      CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (I_R ^ (n + 1)))
    let eInv : (B_artin n).obj.left ⟶ CommAlgCat.of k (R ⧸ I_R ^ (n + 1)) :=
      CommAlgCat.ofHom (e_n n).symm.toAlgHom
    have hleft : ι ≫ qR = qB n ≫ eInv := by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro b₀
      exact hι_mk n b₀
    have hright : α_all n ≫ eInv = qR := by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro a
      change (e_n n).symm (e_n n (Ideal.Quotient.mk (I_R ^ (n + 1)) a)) =
        Ideal.Quotient.mk (I_R ^ (n + 1)) a
      exact (e_n n).symm_apply_apply _
    rw [hleft, CategoryTheory.Functor.map_comp_apply]
    change F.map eInv (ηn n) = F.map qR ξ
    rw [← hα_F n, ← CategoryTheory.Functor.map_comp_apply, hright]

end VersalAssembly

/-! ### 4. Core Proof of Artin's Algebraization Theorem -/

section CoreTheorem

/-- Under standard Lean axioms, core of Artin's Algebraization Theorem. Given a limit-preserving
functor
`F : CommAlgCat.{u} k ⥤ Type u`, a complete Noetherian local `k`-algebra `R` with residue
augmentation `πR : R ⟶ CommAlgCat.of k k` whose kernel is `IsLocalRing.maximalIdeal R`, and an
element `ξ : F.obj R` satisfying the formal versality lifting property along surjections in
`ArtinLocalAlg.{u, u} k k`, there exist a finite-type `k`-algebra `B`, an augmentation
`πB : B ⟶ CommAlgCat.of k k`, an element `η : F.obj B`, and a morphism `ι : B ⟶ R` with
`ι ≫ πR = πB` inducing bijections on all infinitesimal quotients
`B ⧸ (ker πB)^(n + 1) ≃ R ⧸ (ker πR)^(n + 1)` and matching `η` with `ξ` modulo `(ker πR)^(n + 1)`
for every `n : ℕ`. -/
theorem artin_algebraization_core {k : Type u} [Field k]
    (F : CommAlgCat.{u} k ⥤ Type u) [CommAlgCat.IsLimitPreserving F]
    (R : CommAlgCat.{u} k) [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (πR : R ⟶ CommAlgCat.of k k)
    (hπR : RingHom.ker πR.hom.toRingHom = IsLocalRing.maximalIdeal R)
    (ξ : F.obj R)
    (hversal : ∀ {A' A : ArtinLocalAlg.{u, u} k k} (p : A' ⟶ A),
      Function.Surjective p.hom.left.hom →
      ∀ (f : R ⟶ A.obj.left), f ≫ A.obj.hom = πR →
      ∀ (η' : F.obj A'.obj.left), F.map f ξ = F.map p.hom.left η' →
      ∃ f' : R ⟶ A'.obj.left,
        f' ≫ A'.obj.hom = πR ∧ f' ≫ p.hom.left = f ∧ F.map f' ξ = η') :
    ∃ (B : CommAlgCat.{u} k) (πB : B ⟶ CommAlgCat.of k k) (η : F.obj B) (ι : B ⟶ R),
      Algebra.FiniteType k B ∧
      ∃ (hcomp : ι ≫ πR = πB),
        (∀ n : ℕ, Function.Bijective
          (Ideal.quotientMap (I := RingHom.ker πB.hom.toRingHom ^ (n + 1))
            (RingHom.ker πR.hom.toRingHom ^ (n + 1)) ι.hom.toRingHom
            (by
              refine (Ideal.pow_right_mono ?_ (n + 1)).trans
                (Ideal.le_comap_pow ι.hom.toRingHom (n + 1))
              intro b hb
              rw [Ideal.mem_comap, RingHom.mem_ker]
              exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hcomp) b).trans hb))) ∧
        (∀ n : ℕ,
          F.map (ι ≫ CommAlgCat.ofHom
              (Ideal.Quotient.mkₐ k (RingHom.ker πR.hom.toRingHom ^ (n + 1)))) η =
            F.map (CommAlgCat.ofHom
              (Ideal.Quotient.mkₐ k (RingHom.ker πR.hom.toRingHom ^ (n + 1)))) ξ) := by
  classical
  -- Step 1: Cohen presentation `φ : k⟦X₀, …, X_{r-1}⟧ →ₐ[k] R`.
  obtain ⟨r, φ, hφ_surj, hπR_comp_φ, hI_le_𝔪, hcomap_R⟩ := cohen_presentation R πR hπR
  let P := MvPowerSeries (Fin r) k
  let 𝔪 := IsLocalRing.maximalIdeal P
  let R₀ := MvPolynomial (Fin r) k
  let I₀ := MvPolynomial.idealOfVars (Fin r) k
  let I : Ideal P := RingHom.ker φ.toRingHom
  let I_R : Ideal R := RingHom.ker πR.hom.toRingHom
  let R_quotEquiv (n : ℕ) : (P ⧸ (𝔪 ^ n ⊔ I)) ≃ₐ[k] (R ⧸ I_R ^ n) :=
    (Ideal.quotientEquivAlgOfEq k (hcomap_R n).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hφ_surj))
  have hR_quotEquiv_mk : ∀ (n : ℕ) (g : P),
      R_quotEquiv n (Ideal.Quotient.mk (𝔪 ^ n ⊔ I) g) = Ideal.Quotient.mk (I_R ^ n) (φ g) :=
    fun _ _ ↦ rfl
  -- Step 2: Standard basis with syzygies + filtered colimit descent of `ξ`.
  obtain ⟨m, q, d, e, f, s, t, hI_span, hf_pow, hinit, hs_hom, _, hsyz_gen, ht_pow, hsyz⟩ :=
    exists_standardBasis_syzygies I
  let S₀ : Finset P :=
    Finset.univ.image f ∪ Finset.univ.biUnion fun ℓ ↦ Finset.univ.image (t ℓ)
  have hf_S₀ : ∀ j, f j ∈ S₀ := fun j ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ j))
  have ht_S₀ : ∀ ℓ j, t ℓ j ∈ S₀ := fun ℓ j ↦
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr
        ⟨ℓ, Finset.mem_univ ℓ, Finset.mem_image_of_mem (t ℓ) (Finset.mem_univ j)⟩)
  obtain ⟨S₁, hS₀₁, ηD, hηD⟩ :=
    exists_subalgebra_stage_descent F R φ hφ_surj f hI_span S₀ hf_S₀ ξ
  let D := psSubalg S₁
  have hf_S₁ : ∀ j, f j ∈ S₁ := fun j ↦ hS₀₁ (hf_S₀ j)
  let fD : Fin m → D := fun j ↦ ⟨f j, Algebra.subset_adjoin (Or.inr (hf_S₁ j))⟩
  let ID : Ideal D := psSubalgIdeal f hf_S₁
  have hf0 : ∀ j, φ (f j) = 0 := fun j ↦ by
    have h : f j ∈ I := hI_span.symm ▸ Ideal.subset_span ⟨j, rfl⟩
    exact h
  let projD : D ⧸ ID →ₐ[k] R := psSubalgProj φ f hf_S₁ hf0
  -- Step 3: Finite polynomial presentation of `D` + Artin approximation + neighbourhood lift.
  let M : ℕ := S₁.card
  let eS : S₁ ≃ Fin M := S₁.equivFin
  let y : Fin M → P := fun j ↦ (eS.symm j).1
  let idx_f : Fin m → Fin M := fun j ↦ eS ⟨f j, hf_S₁ j⟩
  let idx_t : Fin q → Fin m → Fin M := fun ℓ j ↦ eS ⟨t ℓ j, hS₀₁ (ht_S₀ ℓ j)⟩
  have hy_f : ∀ j, y (idx_f j) = f j := fun j ↦ by simp [y, idx_f]
  have hy_t : ∀ ℓ j, y (idx_t ℓ j) = t ℓ j := fun ℓ j ↦ by simp [y, idx_t]
  let π_poly : MvPolynomial (Fin r ⊕ Fin M) k →ₐ[k] D :=
    MvPolynomial.aeval (Sum.elim
      (fun i ↦ (⟨MvPowerSeries.X i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩ : D))
      (fun j ↦ (⟨y j, Algebra.subset_adjoin (Or.inr (eS.symm j).2)⟩ : D)))
  have hD_val_comp : D.val.comp π_poly = MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | inl i => simp [π_poly]
    | inr j => simp [π_poly]
  have hπ_poly_surj : Function.Surjective π_poly := by
    intro x
    have hx : x.1 ∈ (D.val.comp π_poly).range := by
      have hle : D ≤ (D.val.comp π_poly).range := by
        refine Algebra.adjoin_le ?_
        rintro g (⟨i, rfl⟩ | hg)
        · exact ⟨MvPolynomial.X (Sum.inl i), by simp [hD_val_comp]⟩
        · exact ⟨MvPolynomial.X (Sum.inr (eS ⟨g, hg⟩)), by simp [hD_val_comp, y]⟩
      exact hle x.2
    obtain ⟨Q₀, hQ₀⟩ := hx
    exact ⟨Q₀, Subtype.ext hQ₀⟩
  obtain ⟨Qfin, hQfin⟩ := IsNoetherian.noetherian (RingHom.ker π_poly.toRingHom)
  let K : ℕ := Qfin.card
  let Q : Fin K → MvPolynomial (Fin r ⊕ Fin M) k := fun ℓ ↦ (Qfin.equivFin.symm ℓ).1
  have hQ_span : Ideal.span (Set.range Q) = RingHom.ker π_poly.toRingHom := by
    rw [← hQfin]
    congr 1
    ext p
    constructor
    · rintro ⟨ℓ, rfl⟩
      exact (Qfin.equivFin.symm ℓ).2
    · intro hp
      exact ⟨Qfin.equivFin ⟨p, hp⟩, by simp [Q]⟩
  have hQ_zero : ∀ ℓ, MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) (Q ℓ) = 0 := by
    intro ℓ
    rw [← hD_val_comp, AlgHom.comp_apply]
    have hmem : Q ℓ ∈ RingHom.ker π_poly.toRingHom := hQ_span ▸ Ideal.subset_span ⟨ℓ, rfl⟩
    have h0 : π_poly (Q ℓ) = 0 := hmem
    rw [h0, map_zero]
  let N : ℕ := max 2 (max (Finset.univ.sup fun j : Fin m ↦ d j + 1)
    (Finset.univ.sup fun p : Fin q × Fin m ↦ e p.1 + 1 - d p.2))
  have h2_le_N : 2 ≤ N := le_max_left _ _
  have hd_le_N : ∀ j : Fin m, d j + 1 ≤ N := fun j ↦
    (Finset.le_sup (f := fun j : Fin m ↦ d j + 1) (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have he_le_N : ∀ (ℓ : Fin q) (j : Fin m), e ℓ + 1 - d j ≤ N := fun ℓ j ↦
    (Finset.le_sup (f := fun p : Fin q × Fin m ↦ e p.1 + 1 - d p.2)
      (Finset.mem_univ (ℓ, j))).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨y', hy'_Q, hy'_approx⟩ := polynomial_artin_approximation Q y hQ_zero N
  obtain ⟨E, b, hb_stage, hb_Q⟩ := exists_stage_family_eq_zero Q y' hy'_Q
  let _ : Algebra k E.obj := RingHom.toAlgebra ((algebraMap R₀ E.obj).comp (algebraMap k R₀))
  have : IsScalarTower k R₀ E.obj := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let ψ_E : E.obj →ₐ[R₀] P :=
    (polyHenselToPowerSeries r).comp (TauCeti.Henselization.stage I₀ E)
  let ψ_E_k : E.obj →ₐ[k] P := ψ_E.restrictScalars k
  have hψ_E_b : ∀ j : Fin M, ψ_E (b j) = polyHenselToPowerSeries r (y' j) := fun j ↦ by
    simp only [ψ_E, AlgHom.comp_apply]
    rw [hb_stage j]
  let evE : MvPolynomial (Fin r ⊕ Fin M) k →ₐ[k] E.obj :=
    MvPolynomial.aeval (Sum.elim (fun i ↦ algebraMap R₀ E.obj (MvPolynomial.X i)) b)
  have hevE_Q : ∀ ℓ, evE (Q ℓ) = 0 := fun ℓ ↦ hb_Q ℓ
  have hker_le_evE : ∀ p ∈ RingHom.ker π_poly, evE p = 0 := by
    intro p hp
    have hp' : p ∈ Ideal.span (Set.range Q) := hQ_span.symm ▸ hp
    have hle : Ideal.span (Set.range Q) ≤ RingHom.ker evE.toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨ℓ, rfl⟩
      exact hevE_Q ℓ
    exact hle hp'
  let θ_E : D →ₐ[k] E.obj :=
    (Ideal.Quotient.liftₐ (RingHom.ker π_poly) evE hker_le_evE).comp
      (Ideal.quotientKerAlgEquivOfSurjective hπ_poly_surj).symm.toAlgHom
  have hθ_E_comp : θ_E.comp π_poly = evE := by
    apply AlgHom.ext
    intro P₀
    have hsymm : (Ideal.quotientKerAlgEquivOfSurjective hπ_poly_surj).symm (π_poly P₀) =
        Ideal.Quotient.mk (RingHom.ker π_poly) P₀ := by
      apply (Ideal.quotientKerAlgEquivOfSurjective hπ_poly_surj).injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    simp only [θ_E, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hsymm]
    rfl
  have hθ_E_y : ∀ j : Fin M,
      θ_E ⟨y j, Algebra.subset_adjoin (Or.inr (eS.symm j).2)⟩ = b j := by
    intro j
    have h := DFunLike.congr_fun hθ_E_comp (MvPolynomial.X (Sum.inr j))
    simpa [π_poly, evE] using h
  have halg_coe : ∀ p : R₀, algebraMap R₀ P p = (p : P) := fun p ↦ by
    change MvPolynomial.coeToMvPowerSeries.algHom k p = (p : P)
    rw [MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self, MvPowerSeries.map_id]
    rfl
  have hθ_E_poly : ∀ p : R₀,
      ψ_E (θ_E (π_poly (MvPolynomial.rename Sum.inl p))) = (p : P) := by
    intro p
    rw [show θ_E (π_poly (MvPolynomial.rename Sum.inl p)) = evE (MvPolynomial.rename Sum.inl p)
      from DFunLike.congr_fun hθ_E_comp _]
    have hev_rename : evE (MvPolynomial.rename Sum.inl p) = algebraMap R₀ E.obj p := by
      change (evE.comp (MvPolynomial.rename Sum.inl)) p = (IsScalarTower.toAlgHom k R₀ E.obj) p
      congr 1
      apply MvPolynomial.algHom_ext
      intro i
      simp [evE]
      rfl
    rw [hev_rename, ψ_E.commutes, halg_coe p]
  have hψ_θ_sub : ∀ x : D, ψ_E (θ_E x) - x.1 ∈ 𝔪 ^ N := by
    intro x
    obtain ⟨P₀, rfl⟩ := hπ_poly_surj x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    change ((Ideal.Quotient.mkₐ k (𝔪 ^ N)).comp (ψ_E_k.comp (θ_E.comp π_poly))) P₀ =
      ((Ideal.Quotient.mkₐ k (𝔪 ^ N)).comp (D.val.comp π_poly)) P₀
    congr 1
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | inl i =>
      simp only [AlgHom.comp_apply, hθ_E_comp, evE, MvPolynomial.aeval_X, Sum.elim_inl,
        hD_val_comp, ψ_E_k, AlgHom.restrictScalars_apply]
      rw [ψ_E.commutes, halg_coe, MvPolynomial.coe_X]
    | inr j =>
      simp only [AlgHom.comp_apply, hθ_E_comp, evE, MvPolynomial.aeval_X, Sum.elim_inr,
        hD_val_comp, ψ_E_k, AlgHom.restrictScalars_apply, hψ_E_b, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq.mpr (hy'_approx j)
  -- Step 4: Construct `(B, πB, η)` and verify equal Artinian `k`-dimensions.
  let f_E : Fin m → E.obj := fun j ↦ b (idx_f j)
  let J_E : Ideal E.obj := Ideal.span (Set.range f_E)
  let f'_ps : Fin m → P := fun j ↦ ψ_E (f_E j)
  let I' : Ideal P := Ideal.span (Set.range f'_ps)
  have hf'_sub : ∀ j : Fin m, f'_ps j - f j ∈ 𝔪 ^ N := by
    intro j
    have h := hy'_approx (idx_f j)
    rw [hy_f j] at h
    simpa [f'_ps, f_E, hψ_E_b] using h
  have hf'_mem : ∀ j : Fin m, f'_ps j ∈ 𝔪 := by
    intro j
    have h1 : f'_ps j = (f'_ps j - f j) + f j := by ring
    rw [h1]
    have hfI : f j ∈ I := hI_span.symm ▸ Ideal.subset_span ⟨j, rfl⟩
    exact Ideal.add_mem _
      (Ideal.pow_le_self (by omega) (Ideal.pow_le_pow_right h2_le_N (hf'_sub j)))
      (hI_le_𝔪 hfI)
  obtain ⟨πB_alg, hπB_mk, hB_ft, hB_quot_ex⟩ := neighbourhood_quotient_data E f_E hf'_mem
  let B_ring := E.obj ⧸ J_E
  let B : CommAlgCat.{u} k := CommAlgCat.of k B_ring
  let B_quotEquiv (n : ℕ) : (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ n) ≃ₐ[k] (P ⧸ (𝔪 ^ n ⊔ I')) :=
    Classical.choose (hB_quot_ex n)
  have hB_quotEquiv_mk : ∀ (n : ℕ) (e₀ : E.obj),
      B_quotEquiv n (Ideal.Quotient.mk (RingHom.ker πB_alg.toRingHom ^ n)
        (Ideal.Quotient.mk J_E e₀)) = Ideal.Quotient.mk (𝔪 ^ n ⊔ I') (ψ_E e₀) :=
    fun n e₀ ↦ Classical.choose_spec (hB_quot_ex n) e₀
  let θ_B : D ⧸ ID →ₐ[k] B_ring :=
    Ideal.quotientMapₐ J_E θ_E (by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      have hfj : θ_E (fD j) = f_E j := by
        have h := hθ_E_y (idx_f j)
        convert h using 2
        exact Subtype.ext (hy_f j).symm
      change θ_E (fD j) ∈ J_E
      rw [hfj]
      exact Ideal.subset_span ⟨j, rfl⟩)
  let η : F.obj B := F.map (CommAlgCat.ofHom θ_B) ηD
  let t'_ps : Fin q → Fin m → P := fun ℓ j ↦ ψ_E (b (idx_t ℓ j))
  have ht'_pow : ∀ (ℓ : Fin q) (j : Fin m), t'_ps ℓ j ∈ 𝔪 ^ (e ℓ + 1 - d j) := by
    intro ℓ j
    have hsub : t'_ps ℓ j - t ℓ j ∈ 𝔪 ^ N := by
      have h := hy'_approx (idx_t ℓ j)
      rw [hy_t ℓ j] at h
      simpa [t'_ps, hψ_E_b] using h
    have hdecomp : t'_ps ℓ j = (t'_ps ℓ j - t ℓ j) + t ℓ j := by ring
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (he_le_N ℓ j) hsub) (ht_pow ℓ j)
  have hsyz' : ∀ ℓ : Fin q, ∑ j : Fin m, ((s ℓ j : P) + t'_ps ℓ j) * f'_ps j = 0 := by
    intro ℓ
    let sD : Fin m → D := fun j ↦ π_poly (MvPolynomial.rename Sum.inl (s ℓ j))
    let tD : Fin m → D := fun j ↦ ⟨t ℓ j, Algebra.subset_adjoin (Or.inr (hS₀₁ (ht_S₀ ℓ j)))⟩
    have hsD_val : ∀ j, (sD j : P) = (s ℓ j : P) := by
      intro j
      change (D.val.comp π_poly) (MvPolynomial.rename Sum.inl (s ℓ j)) =
        MvPolynomial.coeToMvPowerSeries.ringHom (s ℓ j)
      rw [hD_val_comp, MvPolynomial.aeval_rename]
      change (MvPolynomial.aeval MvPowerSeries.X).toRingHom (s ℓ j) = _
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
        rfl
      · intro i
        simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    have hsumD : ∑ j : Fin m, (sD j + tD j) * fD j = 0 := by
      apply Subtype.ext
      change D.val (∑ j : Fin m, (sD j + tD j) * fD j) = 0
      rw [map_sum]
      simpa [hsD_val, tD, fD] using hsyz ℓ
    have hmap0 := congrArg (fun x ↦ ψ_E (θ_E x)) hsumD
    simp only [map_sum, map_mul, map_add, map_zero] at hmap0
    refine Eq.trans ?_ hmap0
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ψ_E (θ_E (sD j)) = (s ℓ j : P) := hθ_E_poly (s ℓ j)
    have h2 : ψ_E (θ_E (tD j)) = t'_ps ℓ j := by
      have h := hθ_E_y (idx_t ℓ j)
      have htEq : tD j = ⟨y (idx_t ℓ j), Algebra.subset_adjoin (Or.inr (eS.symm (idx_t ℓ j)).2)⟩ :=
        Subtype.ext (hy_t ℓ j).symm
      rw [htEq, h]
    have h3 : ψ_E (θ_E (fD j)) = f'_ps j := by
      have h := hθ_E_y (idx_f j)
      have hfEq : fD j = ⟨y (idx_f j), Algebra.subset_adjoin (Or.inr (eS.symm (idx_f j)).2)⟩ :=
        Subtype.ext (hy_f j).symm
      rw [hfEq, h]
    rw [h1, h2, h3]
  have hinit_eq : initialIdeal I' = initialIdeal I :=
    initialIdeal_eq_of_standardBasis_perturbation hf_pow hinit hs_hom hsyz_gen
      (fun j ↦ Ideal.pow_le_pow_right (hd_le_N j) (hf'_sub j)) ht'_pow hsyz'
  have hfin_R : ∀ n : ℕ, Module.Finite k (R ⧸ I_R ^ n) := fun n ↦
    have : Module.Finite k (P ⧸ (𝔪 ^ n ⊔ I)) := (finrank_quotient_pow_sup_eq I n).1
    Module.Finite.equiv (R_quotEquiv n).toLinearEquiv
  have hfin_B : ∀ n : ℕ, Module.Finite k (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ n) := fun n ↦
    have : Module.Finite k (P ⧸ (𝔪 ^ n ⊔ I')) := (finrank_quotient_pow_sup_eq I' n).1
    Module.Finite.equiv (B_quotEquiv n).symm.toLinearEquiv
  have hfinrank_eq : ∀ n : ℕ,
      Module.finrank k (R ⧸ I_R ^ n) =
        Module.finrank k (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ n) := fun n ↦ by
    rw [← (R_quotEquiv n).toLinearEquiv.finrank_eq, (B_quotEquiv n).toLinearEquiv.finrank_eq]
    exact (finrank_quotient_eq_of_initialIdeal_eq hinit_eq n).symm
  -- Step 5: Construct base-case comparison `α1 : R ⟶ B ⧸ (ker πB)²` and assemble via Step 3.
  have hsup2 : 𝔪 ^ 2 ⊔ I' = 𝔪 ^ 2 ⊔ I := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hdecomp : f'_ps j = (f'_ps j - f j) + f j := by ring
      rw [hdecomp]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.pow_le_pow_right h2_le_N (hf'_sub j)))
        (Ideal.mem_sup_right (hI_span.symm ▸ Ideal.subset_span ⟨j, rfl⟩))
    · rw [hI_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hdecomp : f j = f'_ps j - (f'_ps j - f j) := by ring
      rw [hdecomp]
      exact Ideal.sub_mem _
        (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
        (Ideal.mem_sup_left (Ideal.pow_le_pow_right h2_le_N (hf'_sub j)))
  let iso1 : (R ⧸ I_R ^ 2) ≃ₐ[k] (B_ring ⧸ RingHom.ker πB_alg.toRingHom ^ 2) :=
    (R_quotEquiv 2).symm.trans
      ((Ideal.quotientEquivAlgOfEq k hsup2.symm).trans (B_quotEquiv 2).symm)
  let α1_alg : R →ₐ[k] (augQuotientArtin B_ring πB_alg 1 (hfin_B 2)).obj.left :=
    iso1.toAlgHom.comp (Ideal.Quotient.mkₐ k (I_R ^ 2))
  let α1 : R ⟶ (augQuotientArtin B_ring πB_alg 1 (hfin_B 2)).obj.left := CommAlgCat.ofHom α1_alg
  have hα1_surj : Function.Surjective α1.hom :=
    iso1.surjective.comp Ideal.Quotient.mk_surjective
  have hα1_aug : α1 ≫ (augQuotientArtin B_ring πB_alg 1 (hfin_B 2)).obj.hom = πR := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    obtain ⟨g, rfl⟩ := hφ_surj a
    have hmk : α1_alg (φ g) = (B_quotEquiv 2).symm (Ideal.Quotient.mk (𝔪 ^ 2 ⊔ I') g) := by
      have hsymm : (R_quotEquiv 2).symm (Ideal.Quotient.mk (I_R ^ 2) (φ g)) =
          Ideal.Quotient.mk (𝔪 ^ 2 ⊔ I) g := by
        apply (R_quotEquiv 2).injective
        rw [AlgEquiv.apply_symm_apply, hR_quotEquiv_mk]
      change (B_quotEquiv 2).symm (Ideal.quotientEquivAlgOfEq k hsup2.symm
        ((R_quotEquiv 2).symm (Ideal.Quotient.mk (I_R ^ 2) (φ g)))) = _
      rw [hsymm]
      rfl
    obtain ⟨q₀, hq₀⟩ := Ideal.Quotient.mk_surjective (α1_alg (φ g))
    obtain ⟨e₀, rfl⟩ := Ideal.Quotient.mk_surjective q₀
    have hdiff : g - ψ_E e₀ ∈ 𝔪 ^ 2 ⊔ I' := by
      rw [← Ideal.Quotient.eq]
      have hq₀' : Ideal.Quotient.mk (RingHom.ker πB_alg.toRingHom ^ 2)
          (Ideal.Quotient.mk J_E e₀) = α1_alg (φ g) := hq₀
      have h := congrArg (B_quotEquiv 2) (hq₀'.trans hmk)
      rw [AlgEquiv.apply_symm_apply, hB_quotEquiv_mk] at h
      exact h.symm
    have hle_𝔪 : 𝔪 ^ 2 ⊔ I' ≤ 𝔪 := sup_le (Ideal.pow_le_self (by decide)) (by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact hf'_mem j)
    have hmem_𝔪 : g - ψ_E e₀ ∈ 𝔪 := hle_𝔪 hdiff
    have hc : MvPowerSeries.constantCoeff g = MvPowerSeries.constantCoeff (ψ_E e₀) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
        isUnit_iff_ne_zero, not_not, map_sub, sub_eq_zero] at hmem_𝔪
      exact hmem_𝔪
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, augQuotientArtin_obj_hom_hom]
    change (augQuotientArtin B_ring πB_alg 1 (hfin_B 2)).augmentation (α1_alg (φ g)) = πR.hom (φ g)
    rw [← hq₀, augQuotientArtin_augmentation_mk, hπB_mk e₀, hπR_comp_φ g, hc]
  have hα1_F : F.map α1 ξ =
      F.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (RingHom.ker πB_alg.toRingHom ^ 2))) η := by
    have hmorph : CommAlgCat.ofHom projD ≫ α1 =
        CommAlgCat.ofHom θ_B ≫
          CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (RingHom.ker πB_alg.toRingHom ^ 2)) := by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro q₀
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q₀
      apply (B_quotEquiv 2).injective
      simp only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, AlgHom.comp_apply]
      have hlhs : α1_alg (projD (Ideal.Quotient.mk ID x)) =
          (B_quotEquiv 2).symm (Ideal.Quotient.mk (𝔪 ^ 2 ⊔ I') x.1) := by
        change iso1 (Ideal.Quotient.mk (I_R ^ 2) (φ x.1)) = _
        have hsymm : (R_quotEquiv 2).symm (Ideal.Quotient.mk (I_R ^ 2) (φ x.1)) =
            Ideal.Quotient.mk (𝔪 ^ 2 ⊔ I) x.1 := by
          apply (R_quotEquiv 2).injective
          rw [AlgEquiv.apply_symm_apply, hR_quotEquiv_mk]
        simp only [iso1, AlgEquiv.trans_apply, hsymm]
        rfl
      change B_quotEquiv 2 (α1_alg (projD (Ideal.Quotient.mk ID x))) =
        B_quotEquiv 2 (Ideal.Quotient.mk (RingHom.ker πB_alg.toRingHom ^ 2)
          (Ideal.Quotient.mk J_E (θ_E x)))
      rw [hlhs, AlgEquiv.apply_symm_apply, hB_quotEquiv_mk, Ideal.Quotient.eq]
      exact Ideal.mem_sup_left (Ideal.pow_le_pow_right h2_le_N
        (by simpa using Submodule.neg_mem _ (hψ_θ_sub x)))
    rw [← hηD]
    change F.map α1 (F.map (CommAlgCat.ofHom projD) ηD) =
      F.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (RingHom.ker πB_alg.toRingHom ^ 2)))
        (F.map (CommAlgCat.ofHom θ_B) ηD)
    rw [← CategoryTheory.Functor.map_comp_apply, ← CategoryTheory.Functor.map_comp_apply, hmorph]
    rfl
  obtain ⟨ι, hcomp, hbij, hmap⟩ :=
    assemble_algebraization_from_lifts F R πR hπR ξ hversal B_ring πB_alg η
      hfin_R hfin_B hfinrank_eq α1 hα1_surj hα1_aug hα1_F
  exact ⟨B, CommAlgCat.ofHom πB_alg, η, ι, hB_ft, hcomp, hbij, hmap⟩

end CoreTheorem

end TauCeti.Deformation
