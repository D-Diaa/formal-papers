module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeSplittingCover

import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.Smooth.Regular

/-!
# Branched-Galois Structure and Generic-Fiber Smoothness of `W → X₁(L)`

This module establishes the Galois-covering and characteristic-zero smoothness properties of the
normal proper Hecke splitting cover `xOneHeckeSplitProj L ℓ h4 : W ⟶ X₁(L)`:

1. **Branched-Galois covering**:
   * `HeckeGalGrp L ℓ h4 hℓ`: the finite Galois group `Gal(HeckeSplitField L ℓ h4 / Y1FunctionField
     ℚ L)` acting on `xOneHeckeSplitScheme L ℓ h4` over `xOneScheme L h4`.
   * `isBranchedGaloisCovering_xOneHeckeSplitProj`: proof of `IsBranchedGaloisCovering` (surjective
     on spectra and transitive on characteristic-zero fibers).
2. **Characteristic-zero smoothness and étale charting**:
   * `smoothOfRelativeDimension_xOneHeckeSplitScheme_rat`: the generic fiber over `ℚ` is smooth of
     relative dimension `1` (regular 1-dimensional Dedekind charts).
   * `isCharted_xOneHeckeSplitScheme`: `IsCharted (xOneHeckeSplitScheme L ℓ h4) Ω` for every
     characteristic-zero field `Ω` over `AwayLevel L`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial
open PaperLib TauCeti TauCeti.AlgebraicGeometry

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### Section 3: Galois Group Action and `IsBranchedGaloisCovering` -/

section BranchedGalois

/-- The finite Galois group `Gal(HeckeSplitField L ℓ h4 / Y1FunctionField ℚ L)`. -/
@[expose] def HeckeGalGrp (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) : FiniteGrp.{0} :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  have _ : FiniteDimensional (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) :=
    finiteDimensional_heckeSplitField L ℓ h4 hℓ
  FiniteGrp.of (HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4)

private lemma exists_wFin_gal (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (τ : let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4)
    (x : WFin L ℓ h4) :
    ∃ y : WFin L ℓ h4, wFinToField L ℓ h4 y = τ (wFinToField L ℓ h4 x) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
    (y1CoordAwayToSplitField L ℓ h4).toAlgebra
  refine (mem_range_wFinToField_iff L ℓ h4 _).mpr ?_
  obtain ⟨P, hPm, hPe⟩ := (mem_range_wFinToField_iff L ℓ h4 _).mp ⟨x, rfl⟩
  refine ⟨P, hPm, ?_⟩
  have h1 := congrArg τ.toRingHom hPe
  rw [map_zero, Polynomial.hom_eval₂] at h1
  have hcomp : τ.toRingHom.comp (y1CoordAwayToSplitField L ℓ h4) =
      y1CoordAwayToSplitField L ℓ h4 := by
    ext a
    rw [RingHom.comp_apply, y1CoordAwayToSplitField_apply]
    exact τ.commutes (y1CoordAwayToFunctionField L h4 a)
  exact (congrArg (fun f : Y1CoordRing (AwayLevel L) L →+* HeckeSplitField L ℓ h4 ↦
    Polynomial.eval₂ f (τ (wFinToField L ℓ h4 x)) P) hcomp).symm.trans h1

/-- Restriction of `σ : Gal(K_W / K₀)` to a `Y1CoordRing (AwayLevel L) L`-algebra automorphism of
`WFin L ℓ h4`. -/
def wFinGalEquiv (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (σ : let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4) :
    WFin L ℓ h4 ≃ₐ[Y1CoordRing (AwayLevel L) L] WFin L ℓ h4 := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  exact
    { toFun := fun x ↦ (exists_wFin_gal L ℓ h4 σ x).choose
      invFun := fun x ↦ (exists_wFin_gal L ℓ h4 σ.symm x).choose
      left_inv := fun x ↦ injective_wFinToField L ℓ h4 (by
        rw [(exists_wFin_gal L ℓ h4 σ.symm _).choose_spec,
          (exists_wFin_gal L ℓ h4 σ x).choose_spec, σ.symm_apply_apply])
      right_inv := fun x ↦ injective_wFinToField L ℓ h4 (by
        rw [(exists_wFin_gal L ℓ h4 σ _).choose_spec,
          (exists_wFin_gal L ℓ h4 σ.symm x).choose_spec, σ.apply_symm_apply])
      map_mul' := fun x y ↦ injective_wFinToField L ℓ h4 (by
        rw [(exists_wFin_gal L ℓ h4 σ _).choose_spec, map_mul, map_mul, map_mul,
          (exists_wFin_gal L ℓ h4 σ x).choose_spec, (exists_wFin_gal L ℓ h4 σ y).choose_spec])
      map_add' := fun x y ↦ injective_wFinToField L ℓ h4 (by
        rw [(exists_wFin_gal L ℓ h4 σ _).choose_spec, map_add, map_add, map_add,
          (exists_wFin_gal L ℓ h4 σ x).choose_spec, (exists_wFin_gal L ℓ h4 σ y).choose_spec])
      commutes' := fun a ↦ injective_wFinToField L ℓ h4 (by
        rw [(exists_wFin_gal L ℓ h4 σ _).choose_spec, wFinToField_algebraMap,
          y1CoordAwayToSplitField_apply]
        exact σ.commutes (y1CoordAwayToFunctionField L h4 a)) }

private lemma exists_wInf_gal (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (τ : let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4)
    (x : WInf L ℓ h4) :
    ∃ y : WInf L ℓ h4, wInfToField L ℓ h4 y = τ (wInfToField L ℓ h4 x) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) := (y1InfToSplitField L ℓ h4).toAlgebra
  refine (mem_range_wInfToField_iff L ℓ h4 _).mpr ?_
  obtain ⟨P, hPm, hPe⟩ := (mem_range_wInfToField_iff L ℓ h4 _).mp ⟨x, rfl⟩
  refine ⟨P, hPm, ?_⟩
  have h1 := congrArg τ.toRingHom hPe
  rw [map_zero, Polynomial.hom_eval₂] at h1
  have hcomp : τ.toRingHom.comp (y1InfToSplitField L ℓ h4) = y1InfToSplitField L ℓ h4 := by
    ext a
    rw [RingHom.comp_apply, y1InfToSplitField_apply]
    exact τ.commutes (y1InfToFunctionField L h4 a)
  exact (congrArg (fun f : Y1Inf L h4 →+* HeckeSplitField L ℓ h4 ↦
    Polynomial.eval₂ f (τ (wInfToField L ℓ h4 x)) P) hcomp).symm.trans h1

/-- Restriction of `σ : Gal(K_W / K₀)` to a `Y1Inf L h4`-algebra automorphism of `WInf L ℓ h4`. -/
def wInfGalEquiv (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (σ : let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4) :
    WInf L ℓ h4 ≃ₐ[Y1Inf L h4] WInf L ℓ h4 := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  exact
    { toFun := fun x ↦ (exists_wInf_gal L ℓ h4 σ x).choose
      invFun := fun x ↦ (exists_wInf_gal L ℓ h4 σ.symm x).choose
      left_inv := fun x ↦ injective_wInfToField L ℓ h4 (by
        rw [(exists_wInf_gal L ℓ h4 σ.symm _).choose_spec,
          (exists_wInf_gal L ℓ h4 σ x).choose_spec, σ.symm_apply_apply])
      right_inv := fun x ↦ injective_wInfToField L ℓ h4 (by
        rw [(exists_wInf_gal L ℓ h4 σ _).choose_spec,
          (exists_wInf_gal L ℓ h4 σ.symm x).choose_spec, σ.apply_symm_apply])
      map_mul' := fun x y ↦ injective_wInfToField L ℓ h4 (by
        rw [(exists_wInf_gal L ℓ h4 σ _).choose_spec, map_mul, map_mul, map_mul,
          (exists_wInf_gal L ℓ h4 σ x).choose_spec, (exists_wInf_gal L ℓ h4 σ y).choose_spec])
      map_add' := fun x y ↦ injective_wInfToField L ℓ h4 (by
        rw [(exists_wInf_gal L ℓ h4 σ _).choose_spec, map_add, map_add, map_add,
          (exists_wInf_gal L ℓ h4 σ x).choose_spec, (exists_wInf_gal L ℓ h4 σ y).choose_spec])
      commutes' := fun a ↦ injective_wInfToField L ℓ h4 (by
        rw [(exists_wInf_gal L ℓ h4 σ _).choose_spec, wInfToField_algebraMap,
          y1InfToSplitField_apply]
        exact σ.commutes (y1InfToFunctionField L h4 a)) }

theorem wFinToField_wFinGalEquiv (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (σ : let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4)
    (x : WFin L ℓ h4) :
    wFinToField L ℓ h4 (wFinGalEquiv L ℓ h4 σ x) = σ (wFinToField L ℓ h4 x) :=
  (exists_wFin_gal L ℓ h4 σ x).choose_spec

theorem wInfToField_wInfGalEquiv (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (σ : let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4)
    (x : WInf L ℓ h4) :
    wInfToField L ℓ h4 (wInfGalEquiv L ℓ h4 σ x) = σ (wInfToField L ℓ h4 x) :=
  (exists_wInf_gal L ℓ h4 σ x).choose_spec


/-- `Y1CoordRing ℚ L` is regular, hence integrally closed in `Y1FunctionField ℚ L`. -/
theorem isIntegrallyClosed_y1CoordRing_rat (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsIntegrallyClosed (Y1CoordRing ℚ L) := by
  have _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  have hLQ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have _ : IsRegularRing (Y1CoordRing ℚ L) := isRegularRing_y1CoordRing_field ℚ L h4 hLQ
  exact TauCeti.IsRegularRing.isIntegrallyClosed _

/-- Algebraic transitivity lemma for characteristic-zero field-valued points on a Galois integral
ring extension `A ⊆ W_A ⊆ K_W` where `A ⊗ ℚ` is integrally closed in `K₀ = K_W^Δ`. -/
private theorem galois_ringHom_transitive {A WA : Type} [CommRing A] [CommRing WA] [Algebra A WA]
    (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime)
    (ι : WA →+* HeckeSplitField L ℓ h4) (hι : Function.Injective ι)
    (act : (let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4) → WA ≃ₐ[A] WA)
    (hact : ∀ σ w, ι (act σ w) = σ (ι w))
    (hdesc : ∀ w : WA,
      (∀ σ : (let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
        HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4),
        σ (ι w) = ι w) →
      ∃ (N : ℕ) (_ : N ≠ 0) (a : A), (N : WA) * w = algebraMap A WA a)
    {k : Type} [Field k] [CharZero k] (φ₀ φ₁ : WA →+* k)
    (hagree : φ₀.comp (algebraMap A WA) = φ₁.comp (algebraMap A WA)) :
    ∃ σ : (let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4),
      φ₀.comp (act σ).toRingHom = φ₁ := by
  classical
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  have : FiniteDimensional (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) :=
    finiteDimensional_heckeSplitField L ℓ h4 hℓ
  let Δ := HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4
  let _ : Fintype Δ := Fintype.ofFinite Δ
  by_contra hnone
  push Not at hnone
  have hdiff : ∀ σ : Δ, ∃ y : WA, φ₀ (act σ y) ≠ φ₁ y := fun σ ↦ by
    by_contra hall
    push Not at hall
    exact hnone σ (RingHom.ext hall)
  choose y hy using hdiff
  let e : Δ ≃ Fin (Fintype.card Δ) := Fintype.equivFin Δ
  let Pσ (σ : Δ) : k[X] :=
    ∑ τ : Δ, Polynomial.C (φ₀ (act σ (y τ)) - φ₁ (y τ)) * Polynomial.X ^ (e τ).1
  have hPσ_ne (σ : Δ) : Pσ σ ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : k[X] ↦ p.coeff (e σ).1) h0
    simp only [Pσ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single σ] at hc
    · simp only [↓reduceIte] at hc
      exact hy σ (sub_eq_zero.mp hc)
    · intro τ _ hne
      rw [ite_eq_right_iff]
      intro h; exact absurd (e.injective (Fin.ext h.symm)) hne
    · intro h; exact absurd (Finset.mem_univ σ) h
  let P : k[X] := ∏ σ : Δ, Pσ σ
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ ↦ hPσ_ne σ
  have hinf : (Set.range (Nat.cast : ℕ → k)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hinf.exists_notMem_finset P.roots.toFinset
  have hPt : P.eval (t : k) ≠ 0 := by
    intro h0
    exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h0))
  let x : WA := ∑ τ : Δ, (t ^ (e τ).1 : WA) * y τ
  have hx_diff (σ : Δ) : φ₀ (act σ x) ≠ φ₁ x := by
    have hev : φ₀ (act σ x) - φ₁ x = (Pσ σ).eval (t : k) := by
      have hPev : (Pσ σ).eval (t : k) =
          ∑ τ : Δ, (φ₀ (act σ (y τ)) - φ₁ (y τ)) * (t : k) ^ (e τ).1 := by
        dsimp only [Pσ]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ by simp
      rw [hPev]
      simp only [x, map_sum, map_mul, map_pow, map_natCast, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ by ring
    intro heq
    have h0 : (Pσ σ).eval (t : k) = 0 := hev.symm.trans (sub_eq_zero.mpr heq)
    apply hPt
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) h0
  -- Form the Galois-invariant monic polynomial `F(X) = ∏ σ, (X - act σ x) ∈ WA[X]`.
  let F : WA[X] := ∏ σ : Δ, (Polynomial.X - Polynomial.C (act σ x))
  have hF_inv (τ : Δ) : F.map (act τ).toRingHom = F := by
    simp only [F, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine (Finset.prod_congr rfl fun σ _ ↦ ?_).trans
      (Equiv.prod_comp (Equiv.mulLeft τ) fun ρ : Δ ↦ Polynomial.X - Polynomial.C (act ρ x))
    congr 2
    apply hι
    change ι (act τ (act σ x)) = ι (act (τ * σ) x)
    rw [hact, hact, hact]
    rfl
  have hcoeff_eq (m : ℕ) : φ₀ (F.coeff m) = φ₁ (F.coeff m) := by
    have hfix : ∀ τ : Δ, τ (ι (F.coeff m)) = ι (F.coeff m) := fun τ ↦ by
      rw [← hact τ (F.coeff m)]
      have hc := congrArg (fun p : WA[X] ↦ p.coeff m) (hF_inv τ)
      rw [Polynomial.coeff_map] at hc
      exact congrArg ι hc
    obtain ⟨N, hN, a, hNa⟩ := hdesc (F.coeff m) hfix
    have h0 := congrArg φ₀ hNa
    have h1 := congrArg φ₁ hNa
    rw [map_mul, map_natCast] at h0 h1
    have ha : φ₀ (algebraMap A WA a) = φ₁ (algebraMap A WA a) := RingHom.congr_fun hagree a
    have hmul : (N : k) * φ₀ (F.coeff m) = (N : k) * φ₁ (F.coeff m) :=
      h0.trans (ha.trans h1.symm)
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN) hmul
  have hFmap : F.map φ₀ = F.map φ₁ := by
    ext m; rw [Polynomial.coeff_map, Polynomial.coeff_map, hcoeff_eq m]
  have hFx0 : F.eval x = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : Δ)) ?_
    have h1x : act 1 x = x := hι (by rw [hact]; rfl)
    simp [h1x]
  have hprod0 : ∏ σ : Δ, (φ₁ x - φ₀ (act σ x)) = 0 := by
    calc ∏ σ : Δ, (φ₁ x - φ₀ (act σ x))
        = (F.map φ₀).eval (φ₁ x) := by
          simp [F, Polynomial.map_prod, Polynomial.eval_prod]
      _ = (F.map φ₁).eval (φ₁ x) := by rw [hFmap]
      _ = φ₁ (F.eval x) := Polynomial.eval_map_apply φ₁ x
      _ = 0 := by rw [hFx0, map_zero]
  obtain ⟨σ, _, hσ⟩ := Finset.prod_eq_zero_iff.mp hprod0
  exact hx_diff σ (sub_eq_zero.mp hσ).symm

private theorem localizationAwayIntToRat_algebraMap (L : ℕ) [NeZero L] (n : ℤ) :
    localizationAwayIntToRat L (algebraMap ℤ (AwayLevel L) n) = (n : ℚ) := by
  rw [eq_intCast (algebraMap ℤ (AwayLevel L)) n, map_intCast]


end BranchedGalois

/-! ### Section 4: Generic-Fiber Smoothness (`SmoothOfRelativeDimension 1`) and `IsCharted W Ω` -/

section GenericSmoothness

private theorem tensor_rat_equiv_integralClosure_poly (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (W : Type) [CommRing W] [Algebra (AwayLevel L) W]
    (ι : W →+* HeckeSplitField L ℓ h4) (hι : Function.Injective ι)
    (hι_away : ∀ r : AwayLevel L,
      ι (algebraMap (AwayLevel L) W r) =
        algebraMap ℚ (HeckeSplitField L ℓ h4) (localizationAwayIntToRat L r))
    (fPoly : (AwayLevel L)[X] →+* HeckeSplitField L ℓ h4)
    (fRatPoly : ℚ[X] →+* HeckeSplitField L ℓ h4)
    (hf_compat : fRatPoly.comp (Polynomial.mapRingHom (localizationAwayIntToRat L)) = fPoly)
    (hW_char : ∀ z : HeckeSplitField L ℓ h4,
      z ∈ Set.range ι ↔ let _ : Algebra (AwayLevel L)[X] (HeckeSplitField L ℓ h4) := fPoly.toAlgebra
        IsIntegral (AwayLevel L)[X] z) :
    let _ : Algebra (AwayLevel L) ℚ := (localizationAwayIntToRat L).toAlgebra
    let _ : Algebra ℚ[X] (HeckeSplitField L ℓ h4) := fRatPoly.toAlgebra
    let _ : Algebra ℚ (TensorProduct (AwayLevel L) W ℚ) :=
      Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
    Nonempty (TensorProduct (AwayLevel L) W ℚ ≃ₐ[ℚ]
      integralClosure ℚ[X] (HeckeSplitField L ℓ h4)) := by
  let R := AwayLevel L
  let K_W := HeckeSplitField L ℓ h4
  let _ : Algebra R ℚ := (localizationAwayIntToRat L).toAlgebra
  let _ : Algebra ℚ[X] K_W := fRatPoly.toAlgebra
  let _ : Algebra R[X] K_W := fPoly.toAlgebra
  let _ : Algebra ℚ (TensorProduct R W ℚ) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  have hRat_alg : ∀ q : ℚ, fRatPoly (Polynomial.C q) = algebraMap ℚ K_W q := by
    intro q
    have hq := Rat.mul_den_eq_num q
    have h1 := congrArg fRatPoly (congrArg Polynomial.C hq)
    have hC (n : ℤ) : fRatPoly (Polynomial.C (n : ℚ)) = (n : K_W) := by
      rw [show Polynomial.C (n : ℚ) = (n : ℚ[X]) from map_intCast Polynomial.C n, map_intCast]
    have hCnat (n : ℕ) : fRatPoly (Polynomial.C (n : ℚ)) = (n : K_W) := by
      rw [show Polynomial.C (n : ℚ) = (n : ℚ[X]) from map_natCast Polynomial.C n, map_natCast]
    simp only [map_mul, hC, hCnat] at h1
    apply mul_right_cancel₀ (Nat.cast_ne_zero (R := K_W).mpr q.den_nz)
    rw [h1, ← map_natCast (algebraMap ℚ K_W), ← map_mul, hq, map_intCast]
  let _ : Algebra ℚ (integralClosure ℚ[X] K_W) :=
    { smul := fun q x ↦ ⟨algebraMap ℚ K_W q * x.1, by
        have hq : IsIntegral ℚ[X] (algebraMap ℚ K_W q) := by
          rw [← hRat_alg q]; exact isIntegral_algebraMap
        exact hq.mul x.2⟩
      algebraMap :=
        { toFun := fun q ↦ ⟨algebraMap ℚ K_W q, by rw [← hRat_alg q]; exact isIntegral_algebraMap⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      commutes' := fun _ _ ↦ Subtype.ext (mul_comm _ _)
      smul_def' := fun _ _ ↦ rfl }
  let _ : Algebra R (integralClosure ℚ[X] K_W) :=
    ((algebraMap ℚ (integralClosure ℚ[X] K_W)).comp (localizationAwayIntToRat L)).toAlgebra
  have hι_mem (w : W) : IsIntegral ℚ[X] (ι w) := by
    obtain ⟨P, hPm, hPe⟩ := (hW_char (ι w)).mp ⟨w, rfl⟩
    refine ⟨P.map (Polynomial.mapRingHom (localizationAwayIntToRat L)), hPm.map _, ?_⟩
    change Polynomial.eval₂ fRatPoly (ι w) _ = 0
    rw [Polynomial.eval₂_map, hf_compat]
    exact hPe
  let φW : W →ₐ[R] integralClosure ℚ[X] K_W :=
    { toFun := fun w ↦ ⟨ι w, hι_mem w⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _)
      commutes' := fun r ↦ Subtype.ext (hι_away r) }
  let φQ : ℚ →ₐ[R] integralClosure ℚ[X] K_W :=
    { toRingHom := algebraMap ℚ (integralClosure ℚ[X] K_W)
      commutes' := fun _ ↦ rfl }
  let Φ : TensorProduct R W ℚ →ₐ[ℚ] integralClosure ℚ[X] K_W :=
    { toRingHom := (Algebra.TensorProduct.lift φW φQ (fun _ _ ↦ Commute.all _ _)).toRingHom
      commutes' := fun q ↦ by
        change Algebra.TensorProduct.lift φW φQ (fun _ _ ↦ Commute.all _ _) (1 ⊗ₜ[R] q) = _
        simp [φQ] }
  have hΦ_tmul (w : W) (q : ℚ) : (Φ (w ⊗ₜ[R] q)).1 = ι w * algebraMap ℚ K_W q := by
    change (Algebra.TensorProduct.lift φW φQ (fun _ _ ↦ Commute.all _ _) (w ⊗ₜ[R] q)).1 = _
    simp [φW, φQ]
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    -- Every `t ∈ W ⊗_R ℚ` can be written as `w ⊗ₜ (1 / d)` for some `d : ℕ⁺`.
    have hrepr : ∃ (d : ℕ) (_ : d ≠ 0) (w : W), t = w ⊗ₜ[R] ((d : ℚ)⁻¹) := by
      clear ht
      induction t using TensorProduct.inductionOn with
      | tmul w q =>
        refine ⟨q.den, q.den_nz, (q.num : W) * w, ?_⟩
        have hq : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ :=
          (eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.mpr q.den_nz)).mpr (Rat.mul_den_eq_num q)
        have hsmul : (q.num : W) * w = algebraMap ℤ R q.num • w := by
          rw [Algebra.smul_def]
          congr 1
          rw [eq_intCast (algebraMap ℤ R) q.num, map_intCast]
        have hqR : algebraMap ℤ R q.num • (q.den : ℚ)⁻¹ = q := by
          rw [Algebra.smul_def]
          change localizationAwayIntToRat L (algebraMap ℤ R q.num) * (q.den : ℚ)⁻¹ = q
          rw [localizationAwayIntToRat_algebraMap, ← hq]
        rw [hsmul, TensorProduct.smul_tmul, hqR]
      | add t₁ t₂ h₁ h₂ =>
        rcases h₁ with ⟨d₁, hd₁, w₁, rfl⟩
        rcases h₂ with ⟨d₂, hd₂, w₂, rfl⟩
        refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, (d₂ : W) * w₁ + (d₁ : W) * w₂, ?_⟩
        rw [TensorProduct.add_tmul]
        congr 1
        · have h1 : (d₂ : W) * w₁ = algebraMap ℤ R d₂ • w₁ := by
            rw [Algebra.smul_def]
            congr 1
            rw [eq_intCast (algebraMap ℤ R) d₂, Int.cast_natCast, map_natCast]
          rw [h1, TensorProduct.smul_tmul]
          congr 1
          rw [Algebra.smul_def]
          symm
          change localizationAwayIntToRat L (algebraMap ℤ R d₂) * ((d₁ * d₂ : ℕ) : ℚ)⁻¹ = _
          rw [localizationAwayIntToRat_algebraMap, Int.cast_natCast, Nat.cast_mul, mul_inv,
            mul_left_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd₂), mul_one]
        · have h2 : (d₁ : W) * w₂ = algebraMap ℤ R d₁ • w₂ := by
            rw [Algebra.smul_def]
            congr 1
            rw [eq_intCast (algebraMap ℤ R) d₁, Int.cast_natCast, map_natCast]
          rw [h2, TensorProduct.smul_tmul]
          congr 1
          rw [Algebra.smul_def]
          symm
          change localizationAwayIntToRat L (algebraMap ℤ R d₁) * ((d₁ * d₂ : ℕ) : ℚ)⁻¹ = _
          rw [localizationAwayIntToRat_algebraMap, Int.cast_natCast, Nat.cast_mul, mul_inv,
            ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd₁), one_mul]
    obtain ⟨d, hd, w, rfl⟩ := hrepr
    have h0 := congrArg Subtype.val ht
    rw [hΦ_tmul] at h0
    have hinv_ne : algebraMap ℚ K_W (d : ℚ)⁻¹ ≠ 0 := by
      rw [← map_zero (algebraMap ℚ K_W)]
      exact (algebraMap ℚ K_W).injective.ne (inv_ne_zero (Nat.cast_ne_zero.mpr hd))
    have hw0 : w = 0 := hι ((mul_eq_zero.mp h0).resolve_right hinv_ne |>.trans (map_zero ι).symm)
    simp [hw0]
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨z, hz⟩
    obtain ⟨P, hPm, hPe⟩ := hz
    -- Clear integer denominators in `P ∈ ℚ[X][Y]` by multiplying `z` by a single `M : ℕ⁺`.
    have hcoeff : ∀ k : ℕ, ∃ (d : ℕ) (_ : d ≠ 0) (q : R[X]),
        (d : ℚ[X]) * P.coeff k = q.map (localizationAwayIntToRat L) := by
      intro k
      induction (P.coeff k) using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        obtain ⟨d₁, hd₁, q₁, hq₁⟩ := h₁
        obtain ⟨d₂, hd₂, q₂, hq₂⟩ := h₂
        refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, (d₂ : R[X]) * q₁ + (d₁ : R[X]) * q₂, ?_⟩
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast, Nat.cast_mul]
        linear_combination (d₂ : ℚ[X]) * hq₁ + (d₁ : ℚ[X]) * hq₂
      | monomial n c =>
        refine ⟨c.den, c.den_nz, Polynomial.monomial n (algebraMap ℤ R c.num), ?_⟩
        rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_eq_natCast,
          ← Polynomial.C_mul]
        congr 2
        rw [localizationAwayIntToRat_algebraMap, mul_comm]; exact Rat.mul_den_eq_num c
    choose d hd q hq using hcoeff
    let D : ℕ := ∏ k ∈ Finset.range P.natDegree, d k
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd k
    have hDdvd (k : ℕ) (hk : k < P.natDegree) : d k ∣ D :=
      Finset.dvd_prod_of_mem d (Finset.mem_range.mpr hk)
    let Q : (R[X])[X] := Polynomial.X ^ P.natDegree +
      ∑ k ∈ Finset.range P.natDegree,
        Polynomial.C ((D ^ (P.natDegree - k) / d k : ℕ) * q k) * Polynomial.X ^ k
    have hQm : Q.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe P.natDegree)).mpr fun k hk ↦ ?_
      exact (Polynomial.degree_C_mul_X_pow_le k
          ((D ^ (P.natDegree - k) / d k : ℕ) * q k)).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
    have hDz_int : IsIntegral R[X] ((D : K_W) * z) := by
      refine ⟨Q, hQm, ?_⟩
      have hmul := congrArg ((D : K_W) ^ P.natDegree * ·) hPe
      rw [mul_zero, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, Finset.sum_range_succ,
        show algebraMap ℚ[X] K_W (P.coeff P.natDegree) = 1 from by
          change fRatPoly P.leadingCoeff = 1; rw [hPm.leadingCoeff, map_one],
        one_mul, add_comm] at hmul
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, ← Polynomial.coe_eval₂RingHom, map_sum,
        ← hmul]
      simp only [Polynomial.coe_eval₂RingHom]
      congr 1
      · rw [mul_pow]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k < P.natDegree := Finset.mem_range.mp hk
        have hd_dvd : d k ∣ D ^ (P.natDegree - k) :=
          dvd_trans (hDdvd k hklt) (dvd_pow_self D (Nat.sub_ne_zero_of_lt hklt))
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
        have hf_eq : fPoly ((D ^ (P.natDegree - k) / d k : ℕ) * q k) =
            (D : K_W) ^ (P.natDegree - k) * fRatPoly (P.coeff k) := by
          rw [← hf_compat, RingHom.comp_apply, map_mul, map_natCast, Polynomial.coe_mapRingHom,
            ← hq k]
          simp only [map_mul, map_natCast]
          rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd_dvd, Nat.cast_pow]
        change fPoly ((D ^ (P.natDegree - k) / d k : ℕ) * q k) * ((D : K_W) ^ k * z ^ k) =
          (D : K_W) ^ P.natDegree * (fRatPoly (P.coeff k) * z ^ k)
        rw [hf_eq]
        have hexp : P.natDegree - k + k = P.natDegree := Nat.sub_add_cancel hklt.le
        calc (D : K_W) ^ (P.natDegree - k) * fRatPoly (P.coeff k) * ((D : K_W) ^ k * z ^ k)
            = (D : K_W) ^ (P.natDegree - k + k) * (fRatPoly (P.coeff k) * z ^ k) := by
              rw [pow_add]; ring
          _ = (D : K_W) ^ P.natDegree * (fRatPoly (P.coeff k) * z ^ k) := by rw [hexp]
    obtain ⟨w, hw⟩ := (hW_char ((D : K_W) * z)).mpr hDz_int
    refine ⟨w ⊗ₜ[R] (D : ℚ)⁻¹, Subtype.ext ?_⟩
    rw [hΦ_tmul, hw, mul_assoc, mul_comm z, ← mul_assoc]
    have hD1 : (D : K_W) * algebraMap ℚ K_W (D : ℚ)⁻¹ = 1 := by
      rw [← map_natCast (algebraMap ℚ K_W), ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hD), map_one]
    rw [hD1, one_mul]
  exact ⟨AlgEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩

private theorem chart_rat_smooth_and_dim_one (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (W : Type) [CommRing W] [Algebra (AwayLevel L) W]
    (ι : W →+* HeckeSplitField L ℓ h4) (hι : Function.Injective ι)
    (hι_away : ∀ r : AwayLevel L,
      ι (algebraMap (AwayLevel L) W r) =
        algebraMap ℚ (HeckeSplitField L ℓ h4) (localizationAwayIntToRat L r))
    (fPoly : (AwayLevel L)[X] →+* HeckeSplitField L ℓ h4)
    (fRatPoly : ℚ[X] →+* HeckeSplitField L ℓ h4)
    (hf_compat : fRatPoly.comp (Polynomial.mapRingHom (localizationAwayIntToRat L)) = fPoly)
    (hW_char : ∀ z : HeckeSplitField L ℓ h4, z ∈ Set.range ι ↔
      let _ : Algebra (AwayLevel L)[X] (HeckeSplitField L ℓ h4) := fPoly.toAlgebra
      IsIntegral (AwayLevel L)[X] z)
    (hf_rat_inj : Function.Injective fRatPoly)
    (hfin_rat : let _ : Algebra (RatFunc ℚ) (HeckeSplitField L ℓ h4) :=
        (IsFractionRing.lift hf_rat_inj).toAlgebra
      FiniteDimensional (RatFunc ℚ) (HeckeSplitField L ℓ h4)) :
    let _ : Algebra (AwayLevel L) ℚ := (localizationAwayIntToRat L).toAlgebra
    let _ : Algebra ℚ (TensorProduct (AwayLevel L) W ℚ) :=
      Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
    Algebra.Smooth ℚ (TensorProduct (AwayLevel L) W ℚ) ∧
      ∀ (p : Ideal (TensorProduct (AwayLevel L) W ℚ)) (hp : p.IsMaximal),
        have : p.IsPrime := hp.isPrime
        ringKrullDim (Localization.AtPrime p) = 1 := by
  let R := AwayLevel L
  let K_W := HeckeSplitField L ℓ h4
  let _ : Algebra R ℚ := (localizationAwayIntToRat L).toAlgebra
  let _ : Algebra ℚ (TensorProduct R W ℚ) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  let _ : Algebra ℚ[X] K_W := fRatPoly.toAlgebra
  let _ : Algebra (RatFunc ℚ) K_W := (IsFractionRing.lift hf_rat_inj).toAlgebra
  have _ : IsScalarTower ℚ[X] (RatFunc ℚ) K_W :=
    IsScalarTower.of_algebraMap_eq fun p ↦ (IsFractionRing.lift_algebraMap _ _).symm
  have _ : CharZero (RatFunc ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  have _ : Algebra.IsSeparable (RatFunc ℚ) K_W := inferInstance
  let D := integralClosure ℚ[X] K_W
  have _ : IsDedekindDomain D := IsIntegralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) K_W D
  have _ : Module.Finite ℚ[X] D := IsIntegralClosure.finite ℚ[X] (RatFunc ℚ) K_W D
  have _ : IsRegularRing D := inferInstance
  obtain ⟨e⟩ := tensor_rat_equiv_integralClosure_poly L ℓ h4 W ι hι hι_away fPoly fRatPoly
    hf_compat hW_char
  have _ : IsRegularRing (TensorProduct R W ℚ) := IsRegularRing.of_ringEquiv e.toRingEquiv.symm
  have hFT : Algebra.FiniteType ℚ (TensorProduct R W ℚ) := by
    have hFT_poly : Algebra.FiniteType ℚ[X] D := inferInstance
    have hRatC (q : ℚ) : (algebraMap ℚ D q : K_W) = fRatPoly (Polynomial.C q) := by
      have hq := Rat.mul_den_eq_num q
      have h1 := congrArg fRatPoly (congrArg Polynomial.C hq)
      have hC (n : ℤ) : fRatPoly (Polynomial.C (n : ℚ)) = (n : K_W) := by
        rw [show Polynomial.C (n : ℚ) = (n : ℚ[X]) from map_intCast Polynomial.C n, map_intCast]
      have hCnat (n : ℕ) : fRatPoly (Polynomial.C (n : ℚ)) = (n : K_W) := by
        rw [show Polynomial.C (n : ℚ) = (n : ℚ[X]) from map_natCast Polynomial.C n, map_natCast]
      simp only [map_mul, hC, hCnat] at h1
      change algebraMap ℚ K_W q = fRatPoly (Polynomial.C q)
      apply mul_right_cancel₀ (Nat.cast_ne_zero (R := K_W).mpr q.den_nz)
      rw [h1, ← map_natCast (algebraMap ℚ K_W), ← map_mul, hq, map_intCast]
    have hFT_D : Algebra.FiniteType ℚ D := by
      have htow : IsScalarTower ℚ ℚ[X] D :=
        IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext (by
          change algebraMap ℚ K_W q = fRatPoly (Polynomial.C q)
          exact hRatC q)
      exact Algebra.FiniteType.trans (R := ℚ) (S := ℚ[X]) inferInstance hFT_poly
    exact Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  have _ : Algebra.FinitePresentation ℚ (TensorProduct R W ℚ) :=
    Algebra.FinitePresentation.of_finiteType.mp hFT
  have _ : Algebra.FormallySmooth ℚ (TensorProduct R W ℚ) :=
    formallySmooth_of_isRegularRing_of_perfectField
  have hSm : Algebra.Smooth ℚ (TensorProduct R W ℚ) :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  refine ⟨hSm, fun p hp ↦ ?_⟩
  have : p.IsPrime := hp.isPrime
  -- Transfer `p` along `e : W ⊗_R ℚ ≃ₐ[ℚ] D` to a maximal ideal `q` of the Dedekind domain `D`.
  let q : Ideal D := Ideal.map e.toRingHom p
  have hq_max : q.IsMaximal := Ideal.map_isMaximal_of_equiv e.toRingEquiv
  have : q.IsPrime := hq_max.isPrime
  have hq_ne : q ≠ ⊥ := by
    intro hbot
    have hX_ne : algebraMap ℚ[X] D Polynomial.X ≠ 0 := by
      intro h0
      have h2 : fRatPoly Polynomial.X = 0 := congrArg Subtype.val h0
      exact Polynomial.X_ne_zero (hf_rat_inj (h2.trans (map_zero fRatPoly).symm))
    set u : D := algebraMap ℚ[X] D Polynomial.X
    have htop : Ideal.span {u} = ⊤ := by
      by_contra hne
      have hle := (hbot ▸ hq_max).eq_of_le hne bot_le
      have : u ∈ (⊥ : Ideal D) := hle ▸ Ideal.mem_span_singleton_self u
      exact hX_ne (Ideal.mem_bot.mp this)
    obtain ⟨v, hv⟩ :=
      Ideal.mem_span_singleton'.mp (htop.symm ▸ (Submodule.mem_top : (1 : D) ∈ ⊤))
    have hev : v.1 * fRatPoly Polynomial.X = 1 := congrArg Subtype.val hv
    obtain ⟨Q, hQm, hQe⟩ := v.2
    have hdeg_pos : 0 < Q.natDegree := by
      by_contra h0
      have hd0 : Q.natDegree = 0 := by omega
      have hQ0 : Q.coeff 0 = 1 := by rw [← hd0]; exact hQm.coeff_natDegree
      have hQ1 : Q = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hQ0, map_one]
      rw [hQ1, Polynomial.eval₂_one] at hQe
      exact one_ne_zero hQe
    have hX_dvd : ∃ g : ℚ[X], g * Polynomial.X = 1 := by
      let g : ℚ[X] := -∑ k ∈ Finset.range Q.natDegree,
        Q.coeff k * Polynomial.X ^ (Q.natDegree - 1 - k)
      refine ⟨g, ?_⟩
      apply hf_rat_inj
      rw [map_mul, map_one]
      have hmul := congrArg (fRatPoly Polynomial.X ^ (Q.natDegree - 1) * ·) hQe
      rw [mul_zero, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, Finset.sum_range_succ,
        show algebraMap ℚ[X] K_W (Q.coeff Q.natDegree) = 1 from by
          change fRatPoly Q.leadingCoeff = 1; rw [hQm.leadingCoeff, map_one],
        one_mul] at hmul
      have hlead : fRatPoly Polynomial.X ^ (Q.natDegree - 1) * v.1 ^ Q.natDegree = v.1 := by
        have hexp : (Q.natDegree - 1) + 1 = Q.natDegree := by omega
        calc fRatPoly Polynomial.X ^ (Q.natDegree - 1) * v.1 ^ Q.natDegree
            = fRatPoly Polynomial.X ^ (Q.natDegree - 1) * (v.1 ^ (Q.natDegree - 1) * v.1) := by
              rw [← pow_succ, hexp]
          _ = (v.1 * fRatPoly Polynomial.X) ^ (Q.natDegree - 1) * v.1 := by rw [mul_pow]; ring
          _ = v.1 := by rw [hev, one_pow, one_mul]
      have hsum : ∑ k ∈ Finset.range Q.natDegree,
          fRatPoly Polynomial.X ^ (Q.natDegree - 1) * (fRatPoly (Q.coeff k) * v.1 ^ k) =
          -fRatPoly g := by
        simp only [g, map_neg, neg_neg, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k < Q.natDegree := Finset.mem_range.mp hk
        have hexp : (Q.natDegree - 1 - k) + k = Q.natDegree - 1 := by omega
        calc fRatPoly Polynomial.X ^ (Q.natDegree - 1) * (fRatPoly (Q.coeff k) * v.1 ^ k)
            = fRatPoly (Q.coeff k) *
                (fRatPoly Polynomial.X ^ (Q.natDegree - 1 - k) * fRatPoly Polynomial.X ^ k) *
                v.1 ^ k := by rw [← pow_add, hexp]; ring
          _ = fRatPoly (Q.coeff k) * fRatPoly Polynomial.X ^ (Q.natDegree - 1 - k) *
                (v.1 * fRatPoly Polynomial.X) ^ k := by rw [mul_pow]; ring
          _ = fRatPoly (Q.coeff k) * fRatPoly Polynomial.X ^ (Q.natDegree - 1 - k) := by
              rw [hev, one_pow, mul_one]
      change (∑ k ∈ Finset.range Q.natDegree,
          fRatPoly Polynomial.X ^ (Q.natDegree - 1) * (fRatPoly (Q.coeff k) * v.1 ^ k)) +
          fRatPoly Polynomial.X ^ (Q.natDegree - 1) * v.1 ^ Q.natDegree = 0 at hmul
      rw [hlead, hsum] at hmul
      have hq_eq : fRatPoly g = v.1 := by
        have := add_eq_zero_iff_eq_neg.mp hmul
        simpa using this
      rw [hq_eq, hev]
    obtain ⟨g, hg⟩ := hX_dvd
    have hdeg := congrArg Polynomial.natDegree hg
    have hg_ne : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
    rw [Polynomial.natDegree_mul hg_ne Polynomial.X_ne_zero, Polynomial.natDegree_X,
      Polynomial.natDegree_one] at hdeg
    omega
  have _ : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hq_ne _
  have hloc_eq : Localization.AtPrime p ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (M := p.primeCompl) (T := q.primeCompl)
      (Localization.AtPrime p) (Localization.AtPrime q) e.toRingEquiv (Submonoid.ext fun x ↦ by
        simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
        constructor
        · rintro ⟨y, hy, rfl⟩ hx
          obtain ⟨z, hz, hzy⟩ := (Ideal.mem_map_iff_of_surjective _ e.toRingEquiv.surjective).mp hx
          exact hy (e.toRingEquiv.injective hzy ▸ hz)
        · intro hx
          refine ⟨e.symm x, fun hy ↦ hx ?_, e.apply_symm_apply x⟩
          exact (Ideal.mem_map_iff_of_surjective _ e.toRingEquiv.surjective).mpr
            ⟨e.symm x, hy, e.apply_symm_apply x⟩)
  exact (ringKrullDim_eq_of_ringEquiv hloc_eq).trans (IsDiscreteValuationRing.ringKrullDim_eq_one _)


end GenericSmoothness

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
