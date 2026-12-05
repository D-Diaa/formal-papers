/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenNormalization
public import Mathlib.FieldTheory.Separable
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenPerturb
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Newton
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Simultaneous Cohen Bases and Separable Degree Setup

This module develops commutative algebra and field-extension infrastructure for bivariate Cohen
lifts `φ : k⟦X⟧⟦Y⟧ →+* A` into two-dimensional complete Noetherian normal local domains `A`:

- Basic properties of bivariate Cohen lifts (locality, injectivity, finiteness, freeness) and
  existence of systems of parameters in dimension 2 (`cohenLift_finite_injective_free`,
  `exists_system_of_parameters_dim_two`).
- Simultaneous free bases under perturbations of a coefficient field and system of parameters
  (`simultaneous_basis_of_perturb`), together with fraction-field total and separable degrees
  (`totalDegree`, `sepDegree`, `fracBasis_of_basis`, `isSeparable_of_sepDegree_eq_totalDegree`).
- Primitive integral elements of the separable closure, purely inseparable `p`-th power relations
  when `sepDegree < totalDegree`, and inversion of coefficient-field perturbations
  (`exists_primitive_integral_element`, `exists_purelyInsep_relation`, `perturbCoeffField_inv_eq`).
-/

public section

universe u

namespace AlgebraicGeometry

open IsLocalRing PaperLib.Field Polynomial
open scoped PowerSeries nonZeroDivisors

/-! ### Section 1: Matrix minors, characteristic helpers, and Cohen lifts -/

section BasicFacts

theorem charP_of_injective {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [CharP R p]
    {f : R →+* S} (hf : Function.Injective f) : CharP S p :=
  ⟨fun n ↦ by rw [← map_natCast f, ← map_zero f, hf.eq_iff, CharP.cast_eq_zero_iff R p n]⟩

theorem charZero_of_injective {R S : Type*} [CommRing R] [CommRing S] [CharZero R]
    {f : R →+* S} (hf : Function.Injective f) : CharZero S :=
  ⟨fun m n h ↦ Nat.cast_injective (R := R) (hf (by simpa using h))⟩

theorem natDegree_X_pow_sub_C_eq {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (a : K) :
    (Polynomial.X ^ n - Polynomial.C a : K[X]).natDegree = n := by
  have hlt : (Polynomial.C a : K[X]).natDegree < (Polynomial.X ^ n : K[X]).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

theorem map_mem_maximalIdeal {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] (f : R →+* S) [IsLocalHom f] {r : R} (hr : r ∈ maximalIdeal R) :
    f r ∈ maximalIdeal S := fun hu ↦ hr (isUnit_of_map_unit f r hu)

/-- If the rows of an `s × e` matrix over a field `K` are linearly independent, then there is an
`s × s` submatrix with nonzero determinant. -/
theorem lip_ex_submat_det_ne_zero {K : Type*} [Field K] {s e : ℕ}
    (M : Matrix (Fin s) (Fin e) K) (hli : LinearIndependent K M) :
    ∃ τ : Fin s → Fin e, (M.submatrix id τ).det ≠ 0 := by
  classical
  rcases eq_or_ne s 0 with rfl | hs
  · exact ⟨Fin.elim0, by simp⟩
  let colRange : Set (Fin s → K) := Set.range (fun i : Fin e ↦ M.transpose i)
  have hcol_span : Submodule.span K colRange = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hker⟩ :=
      (Submodule.span K colRange).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let c : Fin s → K := fun j ↦ f (Pi.single j 1)
    have hc_ne : c ≠ 0 := by
      intro hc0; apply hf0; apply LinearMap.ext; intro v
      have hv : v = ∑ j : Fin s, v j • Pi.single j (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hfx : ∀ j : Fin s, f (Pi.single j 1) = 0 := fun j ↦ congrFun hc0 j
      rw [hv, map_sum]; simp [hfx]
    have hsum : ∑ j : Fin s, c j • M j = 0 := by
      ext i
      have hi : f (M.transpose i) = 0 := hker (Submodule.subset_span ⟨i, rfl⟩)
      have hdecomp : M.transpose i = ∑ j : Fin s, M j i • Pi.single j (1 : K) := by
        ext j; simp [Matrix.transpose_apply, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hi
      simpa [Finset.sum_apply, c, mul_comm] using hi
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c hsum))
  obtain ⟨S, hS_sub, hS_span', hS_li⟩ := exists_linearIndependent K colRange
  have hS_span : Submodule.span K S = ⊤ := hS_span'.trans hcol_span
  let b : Module.Basis S K (Fin s → K) :=
    Module.Basis.mk hS_li (by simpa [Subtype.range_coe] using hS_span.ge)
  have hcard : Nat.card S = s := by
    have h1 := Module.finrank_eq_nat_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  have _ : Finite S := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype S := Fintype.ofFinite S
  have hfin : Fintype.card S = s := by simpa [Nat.card_eq_fintype_card] using hcard
  let eqv : Fin s ≃ S := (Fintype.equivFinOfCardEq hfin).symm
  choose τ hτ using fun j : Fin s ↦ hS_sub (eqv j).2
  refine ⟨τ, ?_⟩
  have hbas_rows : LinearIndependent K (fun j : Fin s ↦ (M.submatrix id τ).transpose j) := by
    have heq : (fun j : Fin s ↦ (M.submatrix id τ).transpose j) = fun j ↦ (eqv j : Fin s → K) := by
      ext j i
      simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using congrFun (hτ j) i
    rw [heq]
    exact hS_li.comp eqv eqv.injective
  have hdet_ne : (M.submatrix id τ).transpose.det ≠ 0 :=
    ((M.submatrix id τ).transpose.isUnit_iff_isUnit_det.mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hbas_rows)).ne_zero
  rwa [Matrix.det_transpose] at hdet_ne

theorem exists_submatrix_det_ne_zero_domain {R : Type*} [CommRing R] [IsDomain R]
    {s e : ℕ} (M : Matrix (Fin s) (Fin e) R)
    (hli : LinearIndependent (FractionRing R) (fun j ↦ (M.map (algebraMap R (FractionRing R))) j)) :
    ∃ τ : Fin s → Fin e, (M.submatrix id τ).det ≠ 0 := by
  obtain ⟨τ, hτ⟩ := lip_ex_submat_det_ne_zero (M.map (algebraMap R (FractionRing R))) hli
  refine ⟨τ, fun h0 ↦ hτ ?_⟩
  have hmap : (M.map (algebraMap R (FractionRing R))).submatrix id τ =
      (algebraMap R (FractionRing R)).mapMatrix (M.submatrix id τ) := by
    ext i j; rfl
  rw [hmap, ← RingHom.map_det, h0, map_zero]

theorem isIntegrallyClosed_bivariatePowerSeries (k : Type u) [Field k] :
    IsIntegrallyClosed (PowerSeries (PowerSeries k)) := by
  have hdim : ringKrullDim (PowerSeries (PowerSeries k)) = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := PowerSeries k)
  have _ : UniqueFactorizationMonoid (PowerSeries (PowerSeries k)) :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two hdim.le
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

private theorem maximalIdeal_bivariatePowerSeries (k : Type u) [Field k] :
    maximalIdeal (PowerSeries (PowerSeries k)) =
      Ideal.span {PowerSeries.C PowerSeries.X, PowerSeries.X} :=
  TauCeti.PowerSeries.maximalIdeal_eq_span_C_X (hϖ := PowerSeries.irreducible_X (R := k))

private theorem mem_maximalIdeal_CX (k : Type u) [Field k] :
    (PowerSeries.C PowerSeries.X : PowerSeries (PowerSeries k)) ∈
      maximalIdeal (PowerSeries (PowerSeries k)) := by
  rw [maximalIdeal_bivariatePowerSeries]; exact Ideal.subset_span (Set.mem_insert _ _)

private theorem mem_maximalIdeal_X (k : Type u) [Field k] :
    (PowerSeries.X : PowerSeries (PowerSeries k)) ∈
      maximalIdeal (PowerSeries (PowerSeries k)) := by
  rw [maximalIdeal_bivariatePowerSeries]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

theorem map_maximalIdeal_bivariateLift {k : Type u} [Field k] {A : Type u} [CommRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] (σ : k →+* A) {u v : A}
    (hu : u ∈ maximalIdeal A) (hv : v ∈ maximalIdeal A) :
    (maximalIdeal (PowerSeries (PowerSeries k))).map (bivariateLift (maximalIdeal A) σ hu hv) =
      Ideal.span {u, v} := by
  rw [maximalIdeal_bivariatePowerSeries, Ideal.map_span]
  congr 1; ext z
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl | rfl, rfl⟩
    · exact Or.inl (bivariateLift_CX _ _ _ _)
    · exact Or.inr (bivariateLift_X _ _ _ _)
  · rintro (rfl | rfl)
    · exact ⟨PowerSeries.C PowerSeries.X, Or.inl rfl, bivariateLift_CX _ _ _ _⟩
    · exact ⟨PowerSeries.X, Or.inr rfl, bivariateLift_X _ _ _ _⟩

theorem isLocalHom_bivariateLift {k : Type u} [Field k] {A : Type u} [CommRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] (σ : k →+* A) {u v : A}
    (hu : u ∈ maximalIdeal A) (hv : v ∈ maximalIdeal A) :
    IsLocalHom (bivariateLift (maximalIdeal A) σ hu hv) := by
  constructor
  intro r hr
  by_contra hnu
  have hmem : r ∈ maximalIdeal (PowerSeries (PowerSeries k)) := hnu
  have hmax : bivariateLift (maximalIdeal A) σ hu hv r ∈ maximalIdeal A := by
    have hle : (maximalIdeal (PowerSeries (PowerSeries k))).map
        (bivariateLift (maximalIdeal A) σ hu hv) ≤ maximalIdeal A := by
      rw [map_maximalIdeal_bivariateLift]; exact Ideal.span_le.mpr (Set.pair_subset hu hv)
    exact hle (Ideal.mem_map_of_mem _ hmem)
  exact (IsLocalRing.mem_maximalIdeal _).mp hmax hr

theorem isHausdorff_comap_maximalIdeal {R A : Type u} [CommRing R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [Algebra R A]
    [IsLocalHom (algebraMap R A)] :
    IsHausdorff (maximalIdeal R) A := by
  have hJ_le : (maximalIdeal R).map (algebraMap R A) ≤ maximalIdeal A := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr; exact map_mem_maximalIdeal (algebraMap R A) hr
  refine ⟨fun a ha ↦ ?_⟩
  refine IsHausdorff.haus' (I := maximalIdeal A) (x := a) fun n ↦ ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  have han := SModEq.sub_mem.mp (ha n)
  rw [sub_zero] at han
  have hJn : ∀ m : ℕ, ((maximalIdeal R).map (algebraMap R A)) ^ m ≤ maximalIdeal A ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hJ_le
  have hle : (((maximalIdeal R) ^ n • (⊤ : Submodule R A) : Submodule R A) : Set A) ⊆
      ((maximalIdeal A ^ n : Ideal A) : Set A) := by
    intro x hx
    refine Submodule.smul_induction_on hx (fun r hr b _ ↦ ?_) (fun _ _ hx₁ hx₂ ↦ add_mem hx₁ hx₂)
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_right b _ (hJn n ?_)
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem (algebraMap R A) hr
  exact hle han

theorem map_ideal_subset_smul_top {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal R) :
    ((I.map (algebraMap R A) : Ideal A) : Set A) ⊆
      ((I • (⊤ : Submodule R A) : Submodule R A) : Set A) := by
  intro x hx
  refine Submodule.span_induction
    (mem := fun b hb ↦ by
      rcases hb with ⟨r, hr, rfl⟩
      have : algebraMap R A r = r • (1 : A) := by rw [Algebra.smul_def, mul_one]
      rw [this]; exact Submodule.smul_mem_smul hr Submodule.mem_top)
    (zero := zero_mem _)
    (add := fun _ _ _ _ h1 h2 ↦ add_mem h1 h2)
    (smul := fun b _ _ h ↦ by
      refine Submodule.smul_induction_on h (fun r hr a' _ ↦ ?_)
        (fun _ _ h1 h2 ↦ by rw [smul_add]; exact add_mem h1 h2)
      have : b • (r • a') = r • (b * a') := by simp [Algebra.smul_def]; ring
      rw [this]; exact Submodule.smul_mem_smul hr Submodule.mem_top) hx

/-- A bivariate lift `φ : k⟦X⟧⟦Y⟧ →+* A` from a coefficient field `σ` and a system of parameters
`(u, v)` is local, injective, finite, and makes `A` free over `k⟦X⟧⟦Y⟧`. -/
theorem cohenLift_finite_injective_free {A : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] (hdim : ringKrullDim A = 2)
    (σ : ResidueField A →+* A) (hσ : (residue A).comp σ = RingHom.id (ResidueField A))
    {u v : A} (hu : u ∈ maximalIdeal A) (hv : v ∈ maximalIdeal A)
    {N : ℕ} (hN : maximalIdeal A ^ N ≤ Ideal.span {u, v}) :
    IsLocalHom (bivariateLift (maximalIdeal A) σ hu hv) ∧
      Function.Injective (bivariateLift (maximalIdeal A) σ hu hv) ∧
      (let _ : Algebra (PowerSeries (PowerSeries (ResidueField A))) A :=
        (bivariateLift (maximalIdeal A) σ hu hv).toAlgebra
       Module.Finite (PowerSeries (PowerSeries (ResidueField A))) A ∧
       Module.Free (PowerSeries (PowerSeries (ResidueField A))) A) := by
  let k := ResidueField A
  let R := PowerSeries (PowerSeries k)
  let φ : R →+* A := bivariateLift (maximalIdeal A) σ hu hv
  have hloc : IsLocalHom φ := isLocalHom_bivariateLift σ hu hv
  have hmap_eq : (maximalIdeal R).map φ = Ideal.span {u, v} :=
    map_maximalIdeal_bivariateLift σ hu hv
  have hsurj : Function.Surjective ((residue A).comp φ) := fun α ↦
    ⟨PowerSeries.C (PowerSeries.C α), by
      rw [RingHom.comp_apply, bivariateLift_CC]
      exact RingHom.congr_fun hσ α⟩
  let _ : Algebra R A := φ.toAlgebra
  have hfin : Module.Finite R A := by
    let I := maximalIdeal R
    let J := I.map φ
    have hJ_eq : J = Ideal.span {u, v} := hmap_eq
    have hJ_le : J ≤ maximalIdeal A := by
      rw [hJ_eq]; exact Ideal.span_le.mpr (Set.pair_subset hu hv)
    have hfin_res : Module.Finite R (ResidueField A) :=
      Module.Finite.of_surjective (Algebra.linearMap R (ResidueField A)) hsurj
    have hfin_quot : Module.Finite R (A ⧸ J) := by
      let π : A ⧸ J →ₐ[R] ResidueField A :=
        Ideal.Quotient.liftₐ J (IsScalarTower.toAlgHom R A (ResidueField A)) fun a ha ↦
          (residue_eq_zero_iff a).mpr (hJ_le ha)
      have hπ_surj : Function.Surjective π := fun y ↦ by
        obtain ⟨a, rfl⟩ := residue_surjective y; exact ⟨Ideal.Quotient.mk J a, rfl⟩
      have hπ_nil : RingHom.ker π.toRingHom ≤ nilradical (A ⧸ J) := by
        intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        have ha : a ∈ maximalIdeal A := (residue_eq_zero_iff a).mp hx
        refine ⟨N, ?_⟩
        change (Ideal.Quotient.mk J a) ^ N ∈ (⊥ : Ideal (A ⧸ J))
        rw [Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, hJ_eq]
        exact hN (Ideal.pow_mem_pow ha N)
      exact Module.finite_of_surjective_of_ker_le_nilradical π hπ_surj hπ_nil
        (IsNoetherian.noetherian _)
    obtain ⟨m, y, hy⟩ := Module.Finite.exists_fin (R := R) (M := A ⧸ J)
    choose lift hlift using fun i : Fin m ↦ Ideal.Quotient.mk_surjective (y i)
    let g : (Fin m → R) →ₗ[R] A :=
      { toFun := fun c ↦ ∑ i, c i • lift i
        map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
    have _ : IsHausdorff I A := isHausdorff_comap_maximalIdeal
    have _ : IsPrecomplete I (Fin m → R) := IsPrecomplete.of_finite I (Fin m → R)
    have hmkQ : Function.Surjective ((I • (⊤ : Submodule R A)).mkQ.comp g) := by
      intro z
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hmem : Ideal.Quotient.mk J a ∈ Submodule.span R (Set.range y) := by
        rw [hy]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      refine ⟨c, ?_⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hdiff : Ideal.Quotient.mk J (g c - a) = 0 := by
        rw [map_sub, sub_eq_zero]
        calc Ideal.Quotient.mk J (g c) = ∑ i, c i • Ideal.Quotient.mk J (lift i) := by
              simp [g, Algebra.smul_def]
          _ = ∑ i, c i • y i := by simp [hlift]
          _ = Ideal.Quotient.mk J a := hc
      exact map_ideal_subset_smul_top I (Ideal.Quotient.eq_zero_iff_mem.mp hdiff)
    exact Module.Finite.of_surjective g (surjective_of_mkQ_comp_surjective (I := I) hmkQ)
  have hdimR : ringKrullDim R = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := PowerSeries k)
  have hinj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hne
    have _ : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
    have hlt : (⊥ : Ideal R) < RingHom.ker φ := bot_lt_iff_ne_bot.mpr hne
    let qφ : R ⧸ RingHom.ker φ →+* A := Ideal.Quotient.lift (RingHom.ker φ) φ fun _ h ↦ h
    let _ : Algebra (R ⧸ RingHom.ker φ) A := qφ.toAlgebra
    have hinjQ : Function.Injective qφ := fun x y h ↦ by
      obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq.mpr (by rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact h)
    have _ : FaithfulSMul (R ⧸ RingHom.ker φ) A :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hinjQ
    have _ : Algebra.IsIntegral (R ⧸ RingHom.ker φ) A := by
      have _ : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
      refine ⟨fun a ↦ ?_⟩
      obtain ⟨P, hPm, hPa⟩ := Algebra.IsIntegral.isIntegral (R := R) a
      refine ⟨P.map (Ideal.Quotient.mk (RingHom.ker φ)), hPm.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hPa
    have hdimQ : ringKrullDim (R ⧸ RingHom.ker φ) = 2 := by
      rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R ⧸ RingHom.ker φ) (S := A),
        hdim]
    have hstep := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
    have hbot : ringKrullDim (R ⧸ (⊥ : Ideal R)) = 2 := by
      rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R), hdimR]
    rw [hdimQ, hbot] at hstep
    have : (3 : ℕ) ≤ 2 := by exact_mod_cast hstep
    omega
  have hfree : Module.Free R A := by
    have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hinj
    exact TauCeti.Algebra.free_of_normal_dim_two hdimR fun 𝔮 _ ↦
      ⟨inferInstance, isIntegrallyClosed_of_isLocalization _ 𝔮.primeCompl
        (Ideal.primeCompl_le_nonZeroDivisors 𝔮)⟩
  exact ⟨hloc, hinj, hfin, hfree⟩

/-- Every 2-dimensional complete Noetherian local domain has a system of parameters `(u, v)`. -/
theorem exists_system_of_parameters_dim_two (A : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (hdim : ringKrullDim A = 2) :
    ∃ u v : A, u ∈ maximalIdeal A ∧ v ∈ maximalIdeal A ∧
      ∃ N : ℕ, 1 ≤ N ∧ maximalIdeal A ^ N ≤ Ideal.span {u, v} := by
  obtain ⟨R₀, _, _, _, _, _, _, ψ, _, _, hdimR₀, hψ_fin⟩ :=
    exists_cohen_normalization_dim_two A hdim
  obtain ⟨x₀, y₀, hxy₀⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdimR₀
  have hx₀ : x₀ ∈ maximalIdeal R₀ := hxy₀ ▸ Ideal.subset_span (Set.mem_insert x₀ {y₀})
  have hy₀ : y₀ ∈ maximalIdeal R₀ := hxy₀ ▸ Ideal.subset_span (Set.mem_insert_of_mem x₀ rfl)
  have hu : ψ x₀ ∈ maximalIdeal A := map_mem_maximalIdeal ψ hx₀
  have hv : ψ y₀ ∈ maximalIdeal A := map_mem_maximalIdeal ψ hy₀
  have hrad : maximalIdeal A ≤ (Ideal.span {ψ x₀, ψ y₀}).radical := by
    let _ : Algebra R₀ A := ψ.toAlgebra
    have _ : Algebra.IsIntegral R₀ A := Algebra.IsIntegral.of_finite R₀ A
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro 𝔮 ⟨huv, h𝔮_prime⟩
    have hmax_le : maximalIdeal R₀ ≤ 𝔮.comap ψ := by
      rw [← hxy₀, Ideal.span_le]
      rintro z (rfl | rfl)
      · exact huv (Ideal.subset_span (Set.mem_insert _ _))
      · exact huv (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have hcomap_max : (𝔮.comap ψ).IsMaximal := by
      have heq : 𝔮.comap ψ = maximalIdeal R₀ :=
        le_antisymm (IsLocalRing.le_maximalIdeal (h𝔮_prime.comap ψ).ne_top) hmax_le
      rw [heq]; exact IsLocalRing.maximalIdeal.isMaximal R₀
    have h𝔮_max : 𝔮.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap ψ
        (fun a ↦ Algebra.IsIntegral.isIntegral (R := R₀) a) 𝔮 hcomap_max
    rw [IsLocalRing.eq_maximalIdeal h𝔮_max]
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg_radical hrad (IsNoetherian.noetherian _)
  refine ⟨ψ x₀, ψ y₀, hu, hv, max N 1, le_max_right N 1, ?_⟩
  exact (Ideal.pow_le_pow_right (le_max_left N 1)).trans hN

end BasicFacts

/-! ### Section 2: Simultaneous basis and fraction-field separable degree -/

section SimultaneousBasisAndDegree

/-- If `A` has a free `k⟦X⟧⟦Y⟧`-basis of cardinality `n` and `J = (maximalIdeal R).map φ`, then
`A ⧸ J` has `k`-dimension `n`. -/
theorem quotient_finrank_eq_of_basis {k : Type u} [Field k] {A : Type u} [CommRing A]
    (σ₀ : k →+* A) (J : Ideal A) [Algebra (PowerSeries (PowerSeries k)) A]
    (hmap : (maximalIdeal (PowerSeries (PowerSeries k))).map
      (algebraMap (PowerSeries (PowerSeries k)) A) = J)
    (hres : ∀ x : k, Ideal.Quotient.mk J
      (algebraMap (PowerSeries (PowerSeries k)) A (PowerSeries.C (PowerSeries.C x))) =
      Ideal.Quotient.mk J (σ₀ x))
    {n : ℕ} (B' : Module.Basis (Fin n) (PowerSeries (PowerSeries k)) A) :
    let _ : Algebra k (A ⧸ J) := ((Ideal.Quotient.mk J).comp σ₀).toAlgebra
    Module.finrank k (A ⧸ J) = n := by
  let R := PowerSeries (PowerSeries k)
  let _ : Algebra k (A ⧸ J) := ((Ideal.Quotient.mk J).comp σ₀).toAlgebra
  let f : (Fin n → k) →ₗ[k] A ⧸ J :=
    { toFun := fun c ↦ ∑ i, c i • Ideal.Quotient.mk J (B' i)
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
  have halg (x : k) : algebraMap k (A ⧸ J) x = Ideal.Quotient.mk J (σ₀ x) := rfl
  have hf_bij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ hEq
      have hsub0 : f (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
      have hmemJ : ∑ i, (PowerSeries.C (PowerSeries.C (c₁ i - c₂ i)) : R) • B' i ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
        simpa [f, Algebra.smul_def, hres, halg] using hsub0
      rw [← hmap] at hmemJ
      have hmem_smul := map_ideal_subset_smul_top (maximalIdeal R) hmemJ
      ext i
      by_contra hne
      have hcoeff : (PowerSeries.C (PowerSeries.C (c₁ i - c₂ i)) : R) ∈ maximalIdeal R := by
        have hval : B'.repr (∑ j, (PowerSeries.C (PowerSeries.C (c₁ j - c₂ j)) : R) • B' j) i =
            PowerSeries.C (PowerSeries.C (c₁ i - c₂ i)) := by
          change Finsupp.applyAddHom i
            (B'.repr (∑ j, (PowerSeries.C (PowerSeries.C (c₁ j - c₂ j)) : R) • B' j)) = _
          rw [map_sum, map_sum]
          simp [Finsupp.single_apply]
        rw [← hval]
        refine Submodule.smul_induction_on hmem_smul (fun r hr a' _ ↦ ?_)
          (fun _ _ h1 h2 ↦ by rw [map_add, Finsupp.add_apply]; exact add_mem h1 h2)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ hr
      have hunit : IsUnit (PowerSeries.C (PowerSeries.C (c₁ i - c₂ i)) : R) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C,
          PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]
        exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
      exact (IsLocalRing.mem_maximalIdeal _).mp hcoeff hunit
    · intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨fun i ↦ PowerSeries.constantCoeff (PowerSeries.constantCoeff (B'.repr a i)), ?_⟩
      have hsum := B'.sum_repr a
      have hsub : ∀ r : R,
          r - PowerSeries.C (PowerSeries.C
            (PowerSeries.constantCoeff (PowerSeries.constantCoeff r))) ∈ maximalIdeal R := by
        intro r
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
          PowerSeries.isUnit_iff_constantCoeff]
        simp
      have hdiff : a - ∑ i, (PowerSeries.C (PowerSeries.C
          (PowerSeries.constantCoeff (PowerSeries.constantCoeff (B'.repr a i)))) : R) •
          B' i ∈ J := by
        have hrew : a - ∑ i, (PowerSeries.C (PowerSeries.C
            (PowerSeries.constantCoeff (PowerSeries.constantCoeff (B'.repr a i)))) : R) • B' i =
            (∑ i, B'.repr a i • B' i) - ∑ i, (PowerSeries.C (PowerSeries.C
            (PowerSeries.constantCoeff (PowerSeries.constantCoeff (B'.repr a i)))) : R) • B' i := by
          rw [hsum]
        rw [hrew, ← Finset.sum_sub_distrib]
        refine sum_mem fun i _ ↦ ?_
        rw [← sub_smul, Algebra.smul_def, ← hmap]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hsub (B'.repr a i)))
      rw [← sub_eq_zero]
      have hf_eq : f (fun i ↦ PowerSeries.constantCoeff (PowerSeries.constantCoeff
          (B'.repr a i))) =
          Ideal.Quotient.mk J (∑ i, (PowerSeries.C (PowerSeries.C
            (PowerSeries.constantCoeff (PowerSeries.constantCoeff (B'.repr a i)))) : R) •
            B' i) := by
        simp [f, Algebra.smul_def, hres, halg]
      rw [hf_eq, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      rw [show (∑ i, (PowerSeries.C (PowerSeries.C
          (PowerSeries.constantCoeff (PowerSeries.constantCoeff (B'.repr a i)))) : R) • B' i) - a =
          -(a - ∑ i, (PowerSeries.C (PowerSeries.C
          (PowerSeries.constantCoeff (PowerSeries.constantCoeff (B'.repr a i)))) : R) • B' i) by
        ring]
      exact neg_mem hdiff
  have heqv : (Fin n → k) ≃ₗ[k] A ⧸ J := LinearEquiv.ofBijective f hf_bij
  dsimp only
  rw [← heqv.finrank_eq, Module.finrank_fin_fun]

/-- If `(σ₁, u₁, v₁)` is a perturbation of `(σ₀, u₀, v₀)` by `δ ∈ maximalIdeal A ^ (N + 1)`, then
`Ideal.span {u₁, v₁} = Ideal.span {u₀, v₀}` and any free `R`-basis `b : Fin e → A` for `φ₀` remains
a free `R`-basis for `φ₁`. -/
theorem simultaneous_basis_of_perturb {A : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] (hdim : ringKrullDim A = 2)
    (σ₀ σ₁ : ResidueField A →+* A)
    (hσ₀ : (residue A).comp σ₀ = RingHom.id (ResidueField A))
    {u₀ v₀ u₁ v₁ δ : A} (hu₀ : u₀ ∈ maximalIdeal A) (hv₀ : v₀ ∈ maximalIdeal A)
    (hu₁ : u₁ ∈ maximalIdeal A) (hv₁ : v₁ ∈ maximalIdeal A)
    {N : ℕ} (hN : maximalIdeal A ^ N ≤ Ideal.span {u₀, v₀})
    (hδ_mem : δ ∈ maximalIdeal A ^ (N + 1))
    (hu_sub : δ ∣ u₁ - u₀) (hv_sub : δ ∣ v₁ - v₀)
    (hφ_sub : ∀ r : PowerSeries (PowerSeries (ResidueField A)),
      δ ∣ bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁ r -
          bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀ r)
    {e : ℕ} (b : Fin e → A)
    (hb₀ : let _ : Algebra (PowerSeries (PowerSeries (ResidueField A))) A :=
        (bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀).toAlgebra
      ∃ B₀ : Module.Basis (Fin e) (PowerSeries (PowerSeries (ResidueField A))) A, ⇑B₀ = b) :
    Ideal.span {u₁, v₁} = Ideal.span {u₀, v₀} ∧
      (residue A).comp σ₁ = RingHom.id (ResidueField A) ∧
      IsLocalHom (bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁) ∧
      Function.Injective (bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁) ∧
      (let _ : Algebra (PowerSeries (PowerSeries (ResidueField A))) A :=
        (bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁).toAlgebra
       Module.Finite (PowerSeries (PowerSeries (ResidueField A))) A ∧
       ∃ B₁ : Module.Basis (Fin e) (PowerSeries (PowerSeries (ResidueField A))) A, ⇑B₁ = b) := by
  let k := ResidueField A
  let R := PowerSeries (PowerSeries k)
  let φ₀ : R →+* A := bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀
  let φ₁ : R →+* A := bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁
  have hδ_max : δ ∈ maximalIdeal A := Ideal.pow_le_self (by omega) hδ_mem
  have hδ_J₀ : δ ∈ maximalIdeal A • Ideal.span {u₀, v₀} := by
    rw [smul_eq_mul]
    have : maximalIdeal A ^ (N + 1) = maximalIdeal A * maximalIdeal A ^ N := pow_succ' _ N
    rw [this] at hδ_mem
    exact Ideal.mul_mono le_rfl hN hδ_mem
  have hδ_in_J₀ : δ ∈ Ideal.span {u₀, v₀} := Submodule.smul_le_right hδ_J₀
  have hJ₀_le : Ideal.span {u₀, v₀} ≤ Ideal.span {u₁, v₁} := by
    refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
    rw [Ideal.span_le, Set.pair_subset_iff]
    constructor
    · obtain ⟨q, hq⟩ := hu_sub
      have hu0_eq : u₀ = u₁ + -(q • δ) := by rw [smul_eq_mul]; linear_combination -hq
      have hmem : u₁ + -(q • δ) ∈
          Ideal.span {u₁, v₁} ⊔ maximalIdeal A • Ideal.span {u₀, v₀} :=
        Submodule.add_mem_sup (Ideal.subset_span (Set.mem_insert u₁ {v₁}))
          (neg_mem (Submodule.smul_mem _ q hδ_J₀))
      exact hu0_eq.symm ▸ hmem
    · obtain ⟨q, hq⟩ := hv_sub
      have hv0_eq : v₀ = v₁ + -(q • δ) := by rw [smul_eq_mul]; linear_combination -hq
      have hmem : v₁ + -(q • δ) ∈
          Ideal.span {u₁, v₁} ⊔ maximalIdeal A • Ideal.span {u₀, v₀} :=
        Submodule.add_mem_sup (Ideal.subset_span (Set.mem_insert_of_mem u₁ rfl))
          (neg_mem (Submodule.smul_mem _ q hδ_J₀))
      exact hv0_eq.symm ▸ hmem
  have hJ₁_le : Ideal.span {u₁, v₁} ≤ Ideal.span {u₀, v₀} := by
    rw [Ideal.span_le, Set.pair_subset_iff]
    constructor
    · obtain ⟨q, hq⟩ := hu_sub
      have : u₁ = u₀ + δ * q := by linear_combination hq
      rw [this]
      exact add_mem (Ideal.subset_span (Set.mem_insert u₀ {v₀})) (Ideal.mul_mem_right q _ hδ_in_J₀)
    · obtain ⟨q, hq⟩ := hv_sub
      have : v₁ = v₀ + δ * q := by linear_combination hq
      rw [this]
      exact add_mem (Ideal.subset_span (Set.mem_insert_of_mem u₀ rfl))
        (Ideal.mul_mem_right q _ hδ_in_J₀)
  have hJ_eq : Ideal.span {u₁, v₁} = Ideal.span {u₀, v₀} := le_antisymm hJ₁_le hJ₀_le
  have hσ₁ : (residue A).comp σ₁ = RingHom.id k := by
    ext α
    have hsub := hφ_sub (PowerSeries.C (PowerSeries.C α))
    rw [bivariateLift_CC, bivariateLift_CC] at hsub
    obtain ⟨q, hq⟩ := hsub
    have hres0 : residue A (σ₁ α - σ₀ α) = 0 := by
      rw [hq, map_mul, (residue_eq_zero_iff δ).mpr hδ_max, zero_mul]
    rw [map_sub, sub_eq_zero] at hres0
    exact hres0.trans (RingHom.congr_fun hσ₀ α)
  have hN₁ : maximalIdeal A ^ N ≤ Ideal.span {u₁, v₁} := hN.trans hJ₀_le
  have hcohen₁ := cohenLift_finite_injective_free hdim σ₁ hσ₁ hu₁ hv₁ hN₁
  obtain ⟨hloc₁, hinj₁, hfin₁, hfree₁⟩ := hcohen₁
  let J : Ideal A := Ideal.span {u₀, v₀}
  have hdim0 : let _ : Algebra k (A ⧸ J) := ((Ideal.Quotient.mk J).comp σ₀).toAlgebra
      Module.finrank k (A ⧸ J) = e := by
    let _ : Algebra R A := φ₀.toAlgebra
    obtain ⟨B₀, -⟩ := hb₀
    exact quotient_finrank_eq_of_basis σ₀ J (map_maximalIdeal_bivariateLift σ₀ hu₀ hv₀)
      (fun x ↦ by rw [show algebraMap R A _ = φ₀ _ from rfl, bivariateLift_CC]) B₀
  have hres₁ : ∀ x : k, Ideal.Quotient.mk J (φ₁ (PowerSeries.C (PowerSeries.C x))) =
      Ideal.Quotient.mk J (σ₀ x) := fun x ↦ by
    rw [bivariateLift_CC, Ideal.Quotient.eq]
    obtain ⟨q, hq⟩ := hφ_sub (PowerSeries.C (PowerSeries.C x))
    rw [bivariateLift_CC, bivariateLift_CC] at hq
    rw [hq]; exact Ideal.mul_mem_right q _ hδ_in_J₀
  have hb₁ : let _ : Algebra R A := φ₁.toAlgebra; ∃ B₁ : Module.Basis (Fin e) R A, ⇑B₁ = b := by
    let _ : Algebra R A := φ₁.toAlgebra
    let g : (Fin e → R) →ₗ[R] A :=
      { toFun := fun c ↦ ∑ i, c i • b i
        map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
    have _ : IsHausdorff (maximalIdeal R) A := isHausdorff_comap_maximalIdeal
    have _ : IsPrecomplete (maximalIdeal R) (Fin e → R) :=
      IsPrecomplete.of_finite (maximalIdeal R) (Fin e → R)
    have hδ_in_J₁ : δ ∈ (maximalIdeal R).map φ₁ := by
      rw [map_maximalIdeal_bivariateLift, hJ_eq]; exact hδ_in_J₀
    have hmkQ : Function.Surjective (((maximalIdeal R) • (⊤ : Submodule R A)).mkQ.comp g) := by
      intro z
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨c, hc⟩ : ∃ c : Fin e → R, ∑ i, φ₀ (c i) * b i = a := by
        let _ : Algebra R A := φ₀.toAlgebra
        obtain ⟨B₀, hB₀⟩ := hb₀
        refine ⟨fun i ↦ B₀.repr a i, ?_⟩
        have hsum := B₀.sum_repr a
        rw [hB₀] at hsum
        exact hsum
      refine ⟨c, ?_⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hdiff : g c - a = ∑ i, (φ₁ (c i) - φ₀ (c i)) * b i := by
        rw [← hc]
        change (∑ i, φ₁ (c i) * b i) - ∑ i, φ₀ (c i) * b i = _
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      refine map_ideal_subset_smul_top (maximalIdeal R) ?_
      rw [hdiff]
      refine sum_mem fun i _ ↦ ?_
      obtain ⟨q, hq⟩ := hφ_sub (c i)
      rw [hq, mul_assoc]
      exact Ideal.mul_mem_right _ _ hδ_in_J₁
    have hg_surj : Function.Surjective g :=
      surjective_of_mkQ_comp_surjective (I := maximalIdeal R) hmkQ
    let B₁' := Module.Free.chooseBasis R A
    let n := Fintype.card (Module.Free.ChooseBasisIndex R A)
    let B₁'' : Module.Basis (Fin n) R A := B₁'.reindex (Fintype.equivFin _)
    have hdim1 : let _ : Algebra k (A ⧸ J) := ((Ideal.Quotient.mk J).comp σ₀).toAlgebra
        Module.finrank k (A ⧸ J) = n :=
      quotient_finrank_eq_of_basis σ₀ J
        ((map_maximalIdeal_bivariateLift σ₁ hu₁ hv₁).trans hJ_eq) hres₁ B₁''
    have hne : n = e := hdim1.symm.trans hdim0
    let eA : A ≃ₗ[R] (Fin e → R) := (B₁''.reindex (finCongr hne)).equivFun
    have hcomp_bij : Function.Bijective (eA.toLinearMap.comp g) :=
      IsNoetherian.bijective_of_surjective_endomorphism _ (eA.surjective.comp hg_surj)
    have hg_bij : Function.Bijective g :=
      ⟨fun x y h ↦ hcomp_bij.1 (by simp [h]), hg_surj⟩
    refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective g hg_bij).symm, ?_⟩
    ext i; simp [Module.Basis.ofEquivFun, g]
  exact ⟨hJ_eq, hσ₁, hloc₁, hinj₁, hfin₁, hb₁⟩

/-- Induced map on fraction fields for an injective ring hom `φ : R →+* A`. -/
@[expose] noncomputable def fracMap {R A : Type u} [CommRing R] [CommRing A]
    [IsDomain A] (φ : R →+* A) (hφ : Function.Injective φ) :
    FractionRing R →+* FractionRing A :=
  IsFractionRing.map (K := FractionRing R) (L := FractionRing A) hφ

@[simp]
theorem fracMap_algebraMap {R A : Type u} [CommRing R] [CommRing A]
    [IsDomain A] (φ : R →+* A) (hφ : Function.Injective φ) (r : R) :
    fracMap φ hφ (algebraMap R (FractionRing R) r) = algebraMap A (FractionRing A) (φ r) :=
  IsLocalization.map_eq (M := R⁰) (T := A⁰) (Q := FractionRing A)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hφ) r

/-- The total degree `[Frac(A) : Frac(R)]` for an injective `φ : R →+* A`. -/
@[expose] noncomputable def totalDegree {R A : Type u} [CommRing R] [CommRing A]
    [IsDomain A] (φ : R →+* A) (hφ : Function.Injective φ) : ℕ :=
  let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ hφ).toAlgebra
  Module.finrank (FractionRing R) (FractionRing A)

/-- The separable degree `[separableClosure(Frac(R), Frac(A)) : Frac(R)]`. -/
@[expose] noncomputable def sepDegree {R A : Type u} [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] (φ : R →+* A) (hφ : Function.Injective φ) : ℕ :=
  let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ hφ).toAlgebra
  Module.finrank (FractionRing R) (separableClosure (FractionRing R) (FractionRing A))

/-- Pushing a free `R`-basis `B : Basis (Fin e) R A` forward to `FractionRing A` over
`FractionRing R`. -/
theorem fracBasis_of_basis {R A : Type u} [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A] [Algebra R A]
    (hφ : Function.Injective (algebraMap R A)) [Module.Finite R A]
    {e : ℕ} (B : Module.Basis (Fin e) R A) :
    let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap (algebraMap R A) hφ).toAlgebra
    FiniteDimensional (FractionRing R) (FractionRing A) ∧
      totalDegree (algebraMap R A) hφ = e ∧
      ∃ BK : Module.Basis (Fin e) (FractionRing R) (FractionRing A),
        (∀ i, BK i = algebraMap A (FractionRing A) (B i)) ∧
        (∀ a i, BK.repr (algebraMap A (FractionRing A) a) i =
          algebraMap R (FractionRing R) (B.repr a i)) := by
  let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap (algebraMap R A) hφ).toAlgebra
  have _ : IsScalarTower R (FractionRing R) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R A (FractionRing A)]
      exact (fracMap_algebraMap (algebraMap R A) hφ r).symm
  have _ : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  have _ : IsIntegralClosure A R (FractionRing A) :=
    ⟨IsFractionRing.injective A (FractionRing A), fun {x} ↦
      ⟨fun hx ↦ IsIntegrallyClosed.isIntegral_iff.mp hx.tower_top,
       fun ⟨a, ha⟩ ↦ ha ▸ (Algebra.IsIntegral.isIntegral (R := R) a).map
        (IsScalarTower.toAlgHom R A (FractionRing A))⟩⟩
  have _ : Algebra.IsAlgebraic (FractionRing R) (FractionRing A) := ⟨fun x ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
    have ha : IsAlgebraic (FractionRing R) (algebraMap A (FractionRing A) a) :=
      ((Algebra.IsIntegral.isIntegral (R := R) a).map
        (IsScalarTower.toAlgHom R A (FractionRing A))).tower_top.isAlgebraic
    have hb : IsAlgebraic (FractionRing R) (algebraMap A (FractionRing A) b) :=
      ((Algebra.IsIntegral.isIntegral (R := R) b).map
        (IsScalarTower.toAlgHom R A (FractionRing A))).tower_top.isAlgebraic
    rw [div_eq_mul_inv]
    exact ha.mul hb.inv⟩
  have _ : IsLocalization (Algebra.algebraMapSubmonoid A R⁰) (FractionRing A) :=
    IsIntegralClosure.isLocalization R (FractionRing R) (FractionRing A) A
  let BK := B.localizationLocalization (FractionRing R) R⁰ (FractionRing A)
  have hfd : FiniteDimensional (FractionRing R) (FractionRing A) := Module.Finite.of_basis BK
  have htot : totalDegree (algebraMap R A) hφ = e := by
    change Module.finrank (FractionRing R) (FractionRing A) = e
    rw [Module.finrank_eq_card_basis BK, Fintype.card_fin]
  refine ⟨hfd, htot, BK, fun i ↦ ?_, fun a i ↦ ?_⟩
  · exact B.localizationLocalization_apply (FractionRing R) R⁰ (FractionRing A) i
  · have hsum : ∑ j : Fin e, (algebraMap R (FractionRing R) (B.repr a j)) • BK j =
        algebraMap A (FractionRing A) a := by
      conv_rhs => rw [← B.sum_repr a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [B.localizationLocalization_apply (FractionRing R) R⁰ (FractionRing A) j,
        Algebra.smul_def, Algebra.smul_def, map_mul,
        ← fracMap_algebraMap (algebraMap R A) hφ (B.repr a j)]
      rfl
    rw [← hsum]
    change Finsupp.applyAddHom i (BK.repr _) = _
    rw [map_sum, map_sum]
    simp only [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']; simp

theorem sepDegree_le_totalDegree {R A : Type u} [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] (φ : R →+* A) (hφ : Function.Injective φ)
    (hfd : let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ hφ).toAlgebra
      FiniteDimensional (FractionRing R) (FractionRing A)) :
    sepDegree φ hφ ≤ totalDegree φ hφ ∧ 1 ≤ sepDegree φ hφ := by
  let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ hφ).toAlgebra
  exact ⟨Submodule.finrank_le (separableClosure (FractionRing R) (FractionRing A)).toSubmodule,
    Module.finrank_pos⟩

theorem isSeparable_of_sepDegree_eq_totalDegree {R A : Type u} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] (φ : R →+* A) (hφ : Function.Injective φ)
    (hfd : let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ hφ).toAlgebra
      FiniteDimensional (FractionRing R) (FractionRing A))
    (heq : sepDegree φ hφ = totalDegree φ hφ) :
    let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ hφ).toAlgebra
    Algebra.IsSeparable (FractionRing R) (FractionRing A) := by
  let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ hφ).toAlgebra
  have htop : separableClosure (FractionRing R) (FractionRing A) = ⊤ := by
    have hsub : (separableClosure (FractionRing R) (FractionRing A)).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq heq
    ext x
    exact ⟨fun _ ↦ trivial,
      fun _ ↦ show x ∈ (separableClosure _ _).toSubmodule from hsub.symm ▸ trivial⟩
  rwa [← separableClosure.eq_top_iff]

end SimultaneousBasisAndDegree

/-! ### Section 3: Primitive element, purely inseparable relation, and perturbation inverse -/

section PrimitiveAndInsep

/-- Clear denominators of `x ∈ Frac(A)` into `A` using a free `R`-basis `B` of `A`. -/
theorem exists_clear_denom_in_base {R A : Type u} [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A] [Algebra R A]
    (hφ : Function.Injective (algebraMap R A)) [Module.Finite R A]
    {e : ℕ} (B : Module.Basis (Fin e) R A) (x : FractionRing A) :
    ∃ (r : R) (a : A), r ≠ 0 ∧
      fracMap (algebraMap R A) hφ (algebraMap R (FractionRing R) r) * x =
        algebraMap A (FractionRing A) a := by
  obtain ⟨_, _, BK, hBK_app, _⟩ := fracBasis_of_basis hφ B
  let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap (algebraMap R A) hφ).toAlgebra
  choose num den hden_ne hden_eq using
    fun i : Fin e ↦ IsFractionRing.div_surjective R (BK.repr x i)
  let r : R := ∏ i : Fin e, den i
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (hden_ne i)
  let coeff (i : Fin e) : R := num i * ∏ j ∈ Finset.univ.erase i, den j
  refine ⟨r, ∑ i : Fin e, algebraMap R A (coeff i) * B i, hr, ?_⟩
  have hsum : ∑ i : Fin e, BK.repr x i • BK i = x := BK.sum_repr x
  conv_lhs => rw [← hsum]
  change (algebraMap R (FractionRing R) r) • (∑ i : Fin e, BK.repr x i • BK i) = _
  rw [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, hBK_app i, map_mul, ← fracMap_algebraMap (algebraMap R A) hφ (coeff i)]
  change (algebraMap R (FractionRing R) r * BK.repr x i) • algebraMap A (FractionRing A) (B i) =
    (algebraMap R (FractionRing R) (coeff i)) • algebraMap A (FractionRing A) (B i)
  congr 1
  have hr_split : r = den i * ∏ j ∈ Finset.univ.erase i, den j :=
    (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
  have hd_ne : algebraMap R (FractionRing R) (den i) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]
    exact nonZeroDivisors.ne_zero (hden_ne i)
  have hmul : algebraMap R (FractionRing R) (den i) * BK.repr x i =
      algebraMap R (FractionRing R) (num i) := by
    rw [← hden_eq i, mul_comm]; exact div_mul_cancel₀ _ hd_ne
  dsimp only [coeff]
  rw [hr_split, map_mul, map_mul]
  linear_combination (algebraMap R (FractionRing R) (∏ j ∈ Finset.univ.erase i, den j)) * hmul

/-- Construct a primitive integral element `α₀ ∈ A` of `separableClosure(Frac(R), Frac(A))`
together with its monic minimal polynomial `P₀ ∈ R[X]` of degree `s` and nonvanishing derivative
`P₀'(α₀) ≠ 0`. -/
theorem exists_primitive_integral_element {R A : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra R A]
    (hφ : Function.Injective (algebraMap R A)) [Module.Finite R A]
    {e : ℕ} (B : Module.Basis (Fin e) R A) :
    let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap (algebraMap R A) hφ).toAlgebra
    let K₀ := separableClosure (FractionRing R) (FractionRing A)
    ∃ (α₀ : A) (hα₀_mem : algebraMap A (FractionRing A) α₀ ∈ K₀) (P₀ : R[X]),
      P₀.Monic ∧
      P₀.natDegree = sepDegree (algebraMap R A) hφ ∧
      P₀.eval₂ (algebraMap R A) α₀ = 0 ∧
      P₀.derivative.eval₂ (algebraMap R A) α₀ ≠ 0 ∧
      IntermediateField.adjoin (FractionRing R)
        {(⟨algebraMap A (FractionRing A) α₀, hα₀_mem⟩ : K₀)} = ⊤ := by
  let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap (algebraMap R A) hφ).toAlgebra
  have ⟨hfd, _, _, _, _⟩ := fracBasis_of_basis hφ B
  let K₀ := separableClosure (FractionRing R) (FractionRing A)
  have _ : FiniteDimensional (FractionRing R) K₀ :=
    FiniteDimensional.of_injective K₀.val.toLinearMap K₀.val.injective
  obtain ⟨α', hα'⟩ := Field.exists_primitive_element (FractionRing R) K₀
  obtain ⟨r, α₀, hr0, hr_eq⟩ := exists_clear_denom_in_base hφ B (α' : FractionRing A)
  have hα₀_mem : algebraMap A (FractionRing A) α₀ ∈ K₀ := by
    rw [← hr_eq]
    change (algebraMap R (FractionRing R) r) • (α' : FractionRing A) ∈ K₀
    exact K₀.smul_mem α'.2
  let α₀K : K₀ := ⟨algebraMap A (FractionRing A) α₀, hα₀_mem⟩
  have hgen : IntermediateField.adjoin (FractionRing R) {α₀K} = ⊤ := by
    rw [eq_top_iff, ← hα', IntermediateField.adjoin_le_iff]
    intro z hz; rw [Set.mem_singleton_iff.mp hz]
    have hrK : algebraMap R (FractionRing R) r ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]; exact hr0
    have hα'_eq : α' = (algebraMap R (FractionRing R) r)⁻¹ • α₀K := by
      apply Subtype.ext
      change (α' : FractionRing A) =
        (algebraMap R (FractionRing R) r)⁻¹ • algebraMap A (FractionRing A) α₀
      rw [← hr_eq]
      change (α' : FractionRing A) =
        (algebraMap R (FractionRing R) r)⁻¹ •
          ((algebraMap R (FractionRing R) r) • (α' : FractionRing A))
      rw [smul_smul, inv_mul_cancel₀ hrK, one_smul]
    rw [hα'_eq]
    exact (IntermediateField.adjoin (FractionRing R) {α₀K}).smul_mem
      (IntermediateField.subset_adjoin _ _ rfl)
  have _ : IsScalarTower R (FractionRing R) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R A (FractionRing A)]
      exact (fracMap_algebraMap (algebraMap R A) hφ r).symm
  have _ : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  have hα₀_int : IsIntegral R α₀ := Algebra.IsIntegral.isIntegral α₀
  let P₀ : R[X] := minpoly R α₀
  have hP₀_mon : P₀.Monic := minpoly.monic hα₀_int
  have hP₀_map : P₀.map (algebraMap R (FractionRing R)) =
      minpoly (FractionRing R) (algebraMap A (FractionRing A) α₀) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions (K := FractionRing R) (L := FractionRing A)
      hα₀_int).symm
  have hmin_eq : minpoly (FractionRing R) (algebraMap A (FractionRing A) α₀) =
      minpoly (FractionRing R) α₀K :=
    minpoly.algHom_eq K₀.val K₀.val.injective α₀K
  have hdeg : P₀.natDegree = sepDegree (algebraMap R A) hφ := by
    have h1 : P₀.natDegree = (P₀.map (algebraMap R (FractionRing R))).natDegree :=
      (Polynomial.natDegree_map_eq_of_injective
        (IsFractionRing.injective R (FractionRing R)) P₀).symm
    rw [h1, hP₀_map, hmin_eq]
    have h2 := IntermediateField.adjoin.finrank
      (Algebra.IsIntegral.isIntegral (R := FractionRing R) α₀K)
    rw [hgen, IntermediateField.finrank_top'] at h2
    exact h2.symm
  have heval0 : P₀.eval₂ (algebraMap R A) α₀ = 0 := by
    simpa [Polynomial.aeval_def] using minpoly.aeval R α₀
  have hderiv_ne : P₀.derivative.eval₂ (algebraMap R A) α₀ ≠ 0 := by
    intro h0
    have hsep : (minpoly (FractionRing R) α₀K).Separable :=
      Algebra.IsSeparable.isSeparable (FractionRing R) α₀K
    have haeval_ne := hsep.aeval_derivative_ne_zero (minpoly.aeval (FractionRing R) α₀K)
    apply haeval_ne
    apply K₀.val.injective
    change K₀.val _ = K₀.val 0
    rw [map_zero, ← aeval_algHom_apply K₀.val α₀K, ← hmin_eq, ← hP₀_map,
      Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (FractionRing R) (FractionRing A)).comp
        (algebraMap R (FractionRing R)) =
        (algebraMap A (FractionRing A)).comp (algebraMap R A) := by
      ext r; exact fracMap_algebraMap (algebraMap R A) hφ r
    rw [hcomp]
    change Polynomial.eval₂ _ (algebraMap A (FractionRing A) α₀) _ = 0
    rw [← Polynomial.hom_eval₂, h0, map_zero]
  exact ⟨α₀, hα₀_mem, P₀, hP₀_mon, hdeg, heval0, hderiv_ne, hgen⟩

private theorem adjoin_pow_prime_eq_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] [Algebra.IsSeparable K L]
    (α : L) (hgen : IntermediateField.adjoin K {α} = ⊤) :
    IntermediateField.adjoin K {α ^ p} = ⊤ := by
  let F := IntermediateField.adjoin K {α ^ p}
  rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
  rintro z hz
  rw [Set.mem_singleton_iff.mp hz]
  have _ : ExpChar L p := ExpChar.prime hp.out
  have _ : ExpChar L[X] p := ExpChar.prime hp.out
  have hsep : (minpoly F α).Separable :=
    (Algebra.IsSeparable.isSeparable K α).tower_top F
  have hroot : Polynomial.aeval α (Polynomial.X ^ p -
      Polynomial.C (⟨α ^ p, IntermediateField.subset_adjoin _ _ rfl⟩ : F)) = 0 := by simp
  have hdvd : minpoly F α ∣ Polynomial.X ^ p -
      Polynomial.C (⟨α ^ p, IntermediateField.subset_adjoin _ _ rfl⟩ : F) :=
    minpoly.dvd F α hroot
  have hmap_dvd := Polynomial.map_dvd (algebraMap F L) hdvd
  have hmap_eq : (Polynomial.X ^ p -
      Polynomial.C (⟨α ^ p, IntermediateField.subset_adjoin _ _ rfl⟩ : F)).map
        (algebraMap F L) = (Polynomial.X - Polynomial.C α) ^ p := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      sub_pow_expChar (p := p)]
    simp
  rw [hmap_eq] at hmap_dvd
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow (Polynomial.irreducible_X_sub_C α).prime p).mp hmap_dvd
  have hmon_map : ((minpoly F α).map (algebraMap F L)).Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) α)).map _
  have heq_pow : (minpoly F α).map (algebraMap F L) = (Polynomial.X - Polynomial.C α) ^ k :=
    Polynomial.eq_of_monic_of_associated hmon_map ((Polynomial.monic_X_sub_C α).pow k) hassoc
  have hk_pos : 1 ≤ k := by
    have hdeg_pos : 0 < (minpoly F α).natDegree :=
      minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := F) α)
    have hdeg_k : (minpoly F α).natDegree = k := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective, heq_pow,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    omega
  have hk_le : k ≤ 1 := by
    by_contra hgt
    have hsep_pow : ((Polynomial.X - Polynomial.C α) ^ k).Separable := heq_pow ▸ hsep.map
    have hdvd_p : Polynomial.X - Polynomial.C α ∣ (Polynomial.X - Polynomial.C α) ^ k :=
      dvd_pow_self _ (by omega)
    have hdvd_d : Polynomial.X - Polynomial.C α ∣
        ((Polynomial.X - Polynomial.C α) ^ k).derivative := by
      rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    obtain ⟨a, b, hab⟩ := hsep_pow
    have hdvd1 : Polynomial.X - Polynomial.C α ∣ 1 :=
      hab ▸ dvd_add (dvd_mul_of_dvd_right hdvd_p a) (dvd_mul_of_dvd_right hdvd_d b)
    exact (Polynomial.irreducible_X_sub_C α).not_isUnit (isUnit_of_dvd_one hdvd1)
  have hk1 : k = 1 := le_antisymm hk_le hk_pos
  have heq1 : (minpoly F α).map (algebraMap F L) = Polynomial.X - Polynomial.C α := by
    rw [heq_pow, hk1, pow_one]
  have hcoeff0 := congrArg (fun q : L[X] ↦ q.coeff 0) heq1
  simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
    Polynomial.coeff_C_zero, zero_sub] at hcoeff0
  have hα_eq : α = algebraMap F L (-(minpoly F α).coeff 0) := by
    rw [map_neg, hcoeff0, neg_neg]
  have hmem := (-(minpoly F α).coeff 0).2
  change algebraMap F L (-(minpoly F α).coeff 0) ∈ F at hmem
  rwa [← hα_eq] at hmem

/-- When `sepDegree φ < totalDegree φ` in characteristic `p`, there exist `w ∈ A` (with image
outside `K₀`) and `c : Fin s → R` such that `w ^ p = ∑ j, φ (c j) * α₀ ^ (p * j)` and at least one
`c j₀` is not a `p`-th power in `R`. -/
theorem exists_purelyInsep_relation {R A : Type u} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] {p : ℕ} [hp : Fact p.Prime]
    [CharP R p] [CharP A p] [Algebra R A]
    (hφ : Function.Injective (algebraMap R A)) [Module.Finite R A]
    {e : ℕ} (B : Module.Basis (Fin e) R A)
    (hlt : sepDegree (algebraMap R A) hφ < totalDegree (algebraMap R A) hφ)
    (α₀ : A) (hα₀_mem : let _ : Algebra (FractionRing R) (FractionRing A) :=
        (fracMap (algebraMap R A) hφ).toAlgebra
      algebraMap A (FractionRing A) α₀ ∈ separableClosure (FractionRing R) (FractionRing A))
    (hgen : let _ : Algebra (FractionRing R) (FractionRing A) :=
        (fracMap (algebraMap R A) hφ).toAlgebra
      IntermediateField.adjoin (FractionRing R)
        {(⟨algebraMap A (FractionRing A) α₀, hα₀_mem⟩ :
          separableClosure (FractionRing R) (FractionRing A))} = ⊤) :
    let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap (algebraMap R A) hφ).toAlgebra
    let K₀ := separableClosure (FractionRing R) (FractionRing A)
    ∃ (w : A) (c : Fin (sepDegree (algebraMap R A) hφ) → R),
      algebraMap A (FractionRing A) w ∉ K₀ ∧
      w ^ p = ∑ j : Fin (sepDegree (algebraMap R A) hφ), algebraMap R A (c j) * α₀ ^ (p * j.1) ∧
      (∃ j₀ : Fin (sepDegree (algebraMap R A) hφ), ¬ ∃ b : R, b ^ p = c j₀) ∧
      LinearIndependent (FractionRing R)
        (fun j : Fin (sepDegree (algebraMap R A) hφ) ↦
          algebraMap A (FractionRing A) (α₀ ^ (p * j.1))) := by
  classical
  let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap (algebraMap R A) hφ).toAlgebra
  have ⟨hfd, _, _, _, _⟩ := fracBasis_of_basis hφ B
  let K₀ := separableClosure (FractionRing R) (FractionRing A)
  have _ : CharP (FractionRing R) p :=
    charP_of_injective p (IsFractionRing.injective R (FractionRing R))
  have _ : CharP (FractionRing A) p :=
    charP_of_injective p (IsFractionRing.injective A (FractionRing A))
  have _ : CharP K₀ p := charP_of_injective p (algebraMap (FractionRing R) K₀).injective
  have _ : ExpChar K₀ p := ExpChar.prime hp.out
  have _ : ExpChar A p := ExpChar.prime hp.out
  have _ : Algebra.IsAlgebraic (FractionRing R) (FractionRing A) :=
    Algebra.IsAlgebraic.of_finite _ _
  have _ : IsPurelyInseparable K₀ (FractionRing A) :=
    separableClosure.isPurelyInseparable (FractionRing R) (FractionRing A)
  have hne_top : K₀ ≠ ⊤ := fun htop ↦ by
    have heq : sepDegree (algebraMap R A) hφ = totalDegree (algebraMap R A) hφ := by
      change Module.finrank (FractionRing R) K₀ = Module.finrank (FractionRing R) (FractionRing A)
      rw [htop, IntermediateField.finrank_top']
    omega
  obtain ⟨x, hx_nmem⟩ : ∃ x : FractionRing A, x ∉ K₀ := by
    by_contra hall; push Not at hall
    exact hne_top (top_unique fun z _ ↦ hall z)
  obtain ⟨n, y_n, hy_n⟩ := IsPurelyInseparable.pow_mem K₀ p x
  have hn_pos : ∃ m : ℕ, x ^ (p ^ m) ∈ K₀ := ⟨n, hy_n ▸ y_n.2⟩
  let m := Nat.find hn_pos
  have hm_mem : x ^ (p ^ m) ∈ K₀ := Nat.find_spec hn_pos
  have hm_ne0 : m ≠ 0 := by
    intro h0; rw [h0, pow_zero, pow_one] at hm_mem; exact hx_nmem hm_mem
  let w' : FractionRing A := x ^ (p ^ (m - 1))
  have hw'_nmem : w' ∉ K₀ :=
    Nat.find_min hn_pos (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne0) Nat.zero_lt_one)
  have hw'_pow : w' ^ p ∈ K₀ := by
    simpa only [w', ← pow_mul, ← pow_succ,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne0)] using hm_mem
  obtain ⟨r₁, w₁, hr₁0, hr₁_eq⟩ := exists_clear_denom_in_base hφ B w'
  have hw₁_nmem : algebraMap A (FractionRing A) w₁ ∉ K₀ := fun hmem ↦ by
    apply hw'_nmem
    have hr₁K : algebraMap R (FractionRing R) r₁ ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]; exact hr₁0
    have : w' =
        (algebraMap R (FractionRing R) r₁)⁻¹ • algebraMap A (FractionRing A) w₁ := by
      rw [← hr₁_eq]
      change w' = (algebraMap R (FractionRing R) r₁)⁻¹ •
        ((algebraMap R (FractionRing R) r₁) • w')
      rw [smul_smul, inv_mul_cancel₀ hr₁K, one_smul]
    rw [this]; exact K₀.smul_mem hmem
  have hw₁_pow : (algebraMap A (FractionRing A) w₁) ^ p ∈ K₀ := by
    rw [← hr₁_eq, mul_pow, ← map_pow]
    exact K₀.mul_mem (K₀.algebraMap_mem _) hw'_pow
  -- Show `α₀^p` also generates `K₀ / Frac(R)`.
  let α₀K : K₀ := ⟨algebraMap A (FractionRing A) α₀, hα₀_mem⟩
  have hgen_pow : IntermediateField.adjoin (FractionRing R) {α₀K ^ p} = ⊤ :=
    adjoin_pow_prime_eq_top p α₀K hgen
  have _ : FiniteDimensional (FractionRing R) K₀ :=
    FiniteDimensional.of_injective K₀.val.toLinearMap K₀.val.injective
  let pb := IntermediateField.adjoin.powerBasis
    (Algebra.IsIntegral.isIntegral (R := FractionRing R) (α₀K ^ p))
  have hdim_pb : pb.dim = sepDegree (algebraMap R A) hφ := by
    have h1 : Module.finrank (FractionRing R) K₀ = pb.dim := by
      rw [← pb.finrank]
      exact (IntermediateField.equivOfEq hgen_pow |>.trans
        IntermediateField.topEquiv).toLinearEquiv.finrank_eq.symm
    exact h1.symm
  let bas_p : Module.Basis (Fin (sepDegree (algebraMap R A) hφ)) (FractionRing R) K₀ :=
    (pb.basis.map (IntermediateField.equivOfEq hgen_pow |>.trans
      IntermediateField.topEquiv)).reindex (finCongr hdim_pb)
  have hbas_p_apply (j : Fin (sepDegree (algebraMap R A) hφ)) :
      (bas_p j : FractionRing A) = algebraMap A (FractionRing A) (α₀ ^ (p * j.1)) := by
    simp only [bas_p, Module.Basis.reindex_apply, Module.Basis.map_apply,
      PowerBasis.basis_eq_pow, finCongr_symm, finCongr_apply]
    change ((α₀K ^ p) ^ j.1 : FractionRing A) = _
    simp only [α₀K, ← pow_mul, map_pow]
  have hli_p : LinearIndependent (FractionRing R)
      (fun j : Fin (sepDegree (algebraMap R A) hφ) ↦
        algebraMap A (FractionRing A) (α₀ ^ (p * j.1))) := by
    have heq : (fun j : Fin (sepDegree (algebraMap R A) hφ) ↦
          algebraMap A (FractionRing A) (α₀ ^ (p * j.1))) =
        fun j ↦ K₀.val.toLinearMap (bas_p j) := funext fun j ↦ (hbas_p_apply j).symm
    rw [heq]
    exact bas_p.linearIndependent.map' K₀.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr K₀.val.injective)
  -- Expand `w₁ ^ p` in `bas_p` and clear denominators by `H ^ p`.
  let w₁pK : K₀ := ⟨(algebraMap A (FractionRing A) w₁) ^ p, hw₁_pow⟩
  let q : Fin (sepDegree (algebraMap R A) hφ) → FractionRing R := fun j ↦ bas_p.repr w₁pK j
  choose num den hden_ne hden_eq using
    fun j : Fin (sepDegree (algebraMap R A) hφ) ↦ IsFractionRing.div_surjective R (q j)
  let H : R := ∏ j : Fin (sepDegree (algebraMap R A) hφ), den j
  have hH0 : H ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (hden_ne j)
  let c : Fin (sepDegree (algebraMap R A) hφ) → R := fun j ↦
    num j * (∏ i ∈ Finset.univ.erase j, den i) * H ^ (p - 1)
  let w : A := algebraMap R A H * w₁
  have hw_nmem : algebraMap A (FractionRing A) w ∉ K₀ := fun hmem ↦ by
    apply hw₁_nmem
    have hHK : algebraMap R (FractionRing R) H ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]; exact hH0
    have : algebraMap A (FractionRing A) w₁ =
        (algebraMap R (FractionRing R) H)⁻¹ • algebraMap A (FractionRing A) w := by
      simp only [w, map_mul, ← fracMap_algebraMap (algebraMap R A) hφ H]
      change algebraMap A (FractionRing A) w₁ =
        (algebraMap R (FractionRing R) H)⁻¹ •
          ((algebraMap R (FractionRing R) H) • algebraMap A (FractionRing A) w₁)
      rw [smul_smul, inv_mul_cancel₀ hHK, one_smul]
    rw [this]; exact K₀.smul_mem hmem
  have hw_eq : w ^ p = ∑ j : Fin (sepDegree (algebraMap R A) hφ),
      algebraMap R A (c j) * α₀ ^ (p * j.1) := by
    apply IsFractionRing.injective A (FractionRing A)
    have hsum : ∑ j : Fin (sepDegree (algebraMap R A) hφ), q j • (bas_p j : FractionRing A) =
        (algebraMap A (FractionRing A) w₁) ^ p := by
      have h := congrArg K₀.val (bas_p.sum_repr w₁pK)
      rw [map_sum] at h
      exact h
    rw [map_pow, map_sum]
    simp only [w, map_mul, mul_pow, ← fracMap_algebraMap (algebraMap R A) hφ H]
    rw [← hsum, ← map_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (algebraMap R (FractionRing R) H ^ p) • (q j • (bas_p j : FractionRing A)) = _
    rw [smul_smul, hbas_p_apply j, ← fracMap_algebraMap (algebraMap R A) hφ (c j)]
    change (algebraMap R (FractionRing R) H ^ p * q j) •
        algebraMap A (FractionRing A) (α₀ ^ (p * j.1)) =
      (algebraMap R (FractionRing R) (c j)) • algebraMap A (FractionRing A) (α₀ ^ (p * j.1))
    congr 1
    have hH_split : H = den j * ∏ i ∈ Finset.univ.erase j, den i :=
      (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ j)).symm
    have hd_ne : algebraMap R (FractionRing R) (den j) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]
      exact nonZeroDivisors.ne_zero (hden_ne j)
    have hmul : algebraMap R (FractionRing R) (den j) * q j =
        algebraMap R (FractionRing R) (num j) := by
      rw [← hden_eq j, mul_comm]; exact div_mul_cancel₀ _ hd_ne
    have hp_eq : p = 1 + (p - 1) := by have := hp.out.one_le; omega
    have hHp : algebraMap R (FractionRing R) H ^ p =
        (algebraMap R (FractionRing R) (den j) *
          algebraMap R (FractionRing R) (∏ i ∈ Finset.univ.erase j, den i)) *
        algebraMap R (FractionRing R) H ^ (p - 1) := by
      conv_lhs => rw [hp_eq, pow_add, pow_one]
      rw [← map_mul, ← hH_split]
    dsimp only [c]
    rw [map_mul, map_mul, map_pow, hHp]
    linear_combination (algebraMap R (FractionRing R) (∏ i ∈ Finset.univ.erase j, den i)) *
      (algebraMap R (FractionRing R) H ^ (p - 1)) * hmul
  have hnot_ppow : ∃ j₀ : Fin (sepDegree (algebraMap R A) hφ), ¬ ∃ b : R, b ^ p = c j₀ := by
    by_contra hall; push Not at hall
    choose b hb using hall
    have hpow0 : (w - ∑ j : Fin (sepDegree (algebraMap R A) hφ),
        algebraMap R A (b j) * α₀ ^ j.1) ^ p = 0 := by
      rw [sub_pow_expChar (p := p), hw_eq, ← frobenius_def, map_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [frobenius_def, mul_pow, ← map_pow, hb j, ← pow_mul, mul_comm j.1 p]
    have hweq : w = ∑ j : Fin (sepDegree (algebraMap R A) hφ), algebraMap R A (b j) * α₀ ^ j.1 :=
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
    apply hw_nmem
    rw [hweq, map_sum]
    refine sum_mem fun j _ ↦ ?_
    rw [map_mul, map_pow, ← fracMap_algebraMap (algebraMap R A) hφ (b j)]
    exact K₀.mul_mem (K₀.algebraMap_mem (algebraMap R (FractionRing R) (b j)))
      (K₀.pow_mem hα₀_mem j.1)
  exact ⟨w, c, hw_nmem, hw_eq, hnot_ppow, hli_p⟩

/-- Perturbing a coefficient field by `+δ` and then by `-δ` recovers the original homomorphism. -/
theorem perturbCoeffField_inv_eq {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] {B : Set k} (hB : IsPBasis k p B) (b₁ : B) {S : Type u} [CommRing S] [CharP S p]
    (σ₀ : k →+* S) (δ : S) [IsAdicComplete (Ideal.span {δ}) S] :
    have _ : IsAdicComplete (Ideal.span {-δ}) S := by
      rw [Ideal.span_singleton_neg]; infer_instance
    perturbCoeffField hB b₁ (perturbCoeffField hB b₁ σ₀ δ) (-δ) = σ₀ := by
  classical
  have _ : IsAdicComplete (Ideal.span {-δ}) S := by rw [Ideal.span_singleton_neg]; infer_instance
  have _ : ExpChar S p := ExpChar.prime hp.out
  let σ₁ := perturbCoeffField hB b₁ σ₀ δ
  let σ₂ := perturbCoeffField hB b₁ σ₁ (-δ)
  have h1 (x : k) : δ ∣ σ₂ x - σ₀ x := by
    have ha := dvd_perturbCoeffField_sub hB b₁ σ₀ δ x
    have hb : δ ∣ σ₂ x - σ₁ x := by
      simpa [neg_dvd] using dvd_perturbCoeffField_sub hB b₁ σ₁ (-δ) x
    have : σ₂ x - σ₀ x = (σ₂ x - σ₁ x) + (σ₁ x - σ₀ x) := by ring
    rw [this]; exact dvd_add hb ha
  have hB_eq (b : B) : σ₂ b.1 = σ₀ b.1 := by
    by_cases hb : b = b₁
    · subst hb; simp [σ₂, σ₁, perturbCoeffField_apply_self]
    · rw [show σ₂ b.1 = σ₁ b.1 from perturbCoeffField_apply_of_ne hB b₁ σ₁ (-δ) hb]
      exact perturbCoeffField_apply_of_ne hB b₁ σ₀ δ hb
  have hmon_eq (q : ℕ) (m : PMonomial B q) : σ₂ (evalPMonomial m) = σ₀ (evalPMonomial m) := by
    rw [evalPMonomial_def, Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun b _ ↦ by rw [map_pow, map_pow, hB_eq b]
  ext x
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := Ideal.span {δ}) (x := σ₂ x - σ₀ x) fun n ↦ ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  have hpow_dvd : δ ^ (p ^ n) ∣ σ₂ x - σ₀ x := by
    let bas := hB.pPowBasis n
    have hrepr : ∑ m ∈ (bas.repr x).support, (bas.repr x m) • bas m = x := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using bas.linearCombination_repr x
    rw [← hrepr, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun m _ ↦ ?_
    obtain ⟨y, hy⟩ := (mem_pPowSubfield_iff (k := k) (p := p)).mp (bas.repr x m).2
    rw [Algebra.smul_def, hB.pPowBasis_apply n m, map_mul, map_mul, hmon_eq _ m, ← sub_mul]
    change δ ^ (p ^ n) ∣ (σ₂ (bas.repr x m : k) - σ₀ (bas.repr x m : k)) * _
    rw [← hy, map_pow, map_pow, ← sub_pow_expChar_pow (p := p)]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (h1 y) _) _
  have hle : n ≤ p ^ n := (Nat.lt_pow_self hp.out.one_lt).le
  exact (pow_dvd_pow δ hle).trans hpow_dvd

end PrimitiveAndInsep

end AlgebraicGeometry
