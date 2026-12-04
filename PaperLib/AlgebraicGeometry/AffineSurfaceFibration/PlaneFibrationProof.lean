module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Maps
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneFibrationDvr
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneFormDescent
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlanePatching

/-!
# Proof of Sathaye's $\mathbb{A}^2$-Fibration Theorem over $k[T]$

This module assembles the three main pillars of the proof of Sathaye's theorem on flat finite-type
`k[T]`-algebras with geometric affine plane fibers over a characteristic-zero field `k`:
1. **Kambayashi descent** (`PlaneFormDescent`): descends every geometric fiber
   $\overline{\kappa(\mathfrak{p})} \otimes_{k[T]} B \cong \overline{\kappa(\mathfrak{p})}[Y_0,Y_1]$
   to the schematic fiber
   $\kappa(\mathfrak{p}) \otimes_{k[T]} B \cong \kappa(\mathfrak{p})[Y_0,Y_1]$.
2. **Sathaye's DVR theorem** (`PlaneFibrationDvr`): for every nonzero prime ideal $\mathfrak{p}$ of
   $k[T]$, proves that the localization $B_{\mathfrak{p}} \cong k[T]_{\mathfrak{p}}[Y_0, Y_1]$.
3. **Bass–Connell–Wright / Quillen patching** (`PlanePatching`): patches the local polynomial
   trivializations over all prime ideals of the PID $k[T]$ into a global isomorphism
   $B \cong_{k[T]} k[T][Y_0, Y_1]$.

## Main declarations

- `Polynomial.PlaneFibration`:
  `nonempty_algEquiv_mvPolynomial_fin_two_of_hasGeometricAffinePlaneFibers`
  provides a complete proof under standard Lean axioms of Sathaye's $\mathbb{A}^2$-fibration
  theorem over
  `Polynomial k`.
-/

open scoped Polynomial TensorProduct
open MvPolynomial.PlaneFormDescent

namespace Polynomial.PlaneFibration

universe u

private lemma algEquiv_mvPolynomial_of_baseChange_equiv
    {R B S T : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
    (eST : S ≃ₐ[R] T) (eS : S ⊗[R] B ≃ₐ[S] MvPolynomial (Fin 2) S) :
    Nonempty (T ⊗[R] B ≃ₐ[T] MvPolynomial (Fin 2) T) := by
  let fwd : T ⊗[R] B →ₐ[T] MvPolynomial (Fin 2) T :=
    Algebra.TensorProduct.lift (Algebra.ofId T (MvPolynomial (Fin 2) T))
      ((MvPolynomial.mapAlgHom eST.toAlgHom).comp
        ((eS.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight))
      (fun _ _ ↦ Commute.all _ _)
  let bwd : MvPolynomial (Fin 2) T →ₐ[T] T ⊗[R] B :=
    MvPolynomial.aeval fun i ↦
      (Algebra.TensorProduct.map eST.toAlgHom (AlgHom.id R B)) (eS.symm (MvPolynomial.X i))
  have hfwd_map : ∀ z : S ⊗[R] B,
      fwd (Algebra.TensorProduct.map eST.toAlgHom (AlgHom.id R B) z) =
        MvPolynomial.map eST.toRingHom (eS z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s b =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, fwd,
        Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, MvPolynomial.mapAlgHom_apply]
      have h1 : eS (s ⊗ₜ[R] b) = MvPolynomial.C s * eS (1 ⊗ₜ[R] b) := by
        have hsmul : s ⊗ₜ[R] b = algebraMap S (S ⊗[R] B) s * (1 ⊗ₜ[R] b) := by
          change s ⊗ₜ[R] b = (s ⊗ₜ[R] 1) * (1 ⊗ₜ[R] b)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hsmul, map_mul, eS.commutes, MvPolynomial.algebraMap_eq]
      rw [h1, map_mul, MvPolynomial.map_C]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hbwd_map : ∀ Q : MvPolynomial (Fin 2) S,
      bwd (MvPolynomial.map eST.toRingHom Q) =
        Algebra.TensorProduct.map eST.toAlgHom (AlgHom.id R B) (eS.symm Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C s =>
      rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, bwd.commutes]
      have h1 : eS.symm (MvPolynomial.C s) = s ⊗ₜ[R] (1 : B) := by
        rw [← MvPolynomial.algebraMap_eq, eS.symm.commutes]; rfl
      rw [h1, Algebra.TensorProduct.map_tmul]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, MvPolynomial.map_X, bwd, MvPolynomial.aeval_X]
  refine ⟨AlgEquiv.ofAlgHom fwd bwd
    (MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, MvPolynomial.aeval_X]
      rw [hfwd_map, AlgEquiv.apply_symm_apply, MvPolynomial.map_X])
    (Algebra.TensorProduct.ext
      (AlgHom.ext fun c ↦ by
        change bwd (fwd (algebraMap T (T ⊗[R] B) c)) = algebraMap T (T ⊗[R] B) c
        rw [fwd.commutes, bwd.commutes])
      (AlgHom.ext fun b ↦ by
        change bwd (fwd (1 ⊗ₜ[R] b)) = 1 ⊗ₜ[R] b
        have h1 : fwd (1 ⊗ₜ[R] b) = MvPolynomial.map eST.toRingHom (eS (1 ⊗ₜ[R] b)) := by
          have := hfwd_map (1 ⊗ₜ[R] b)
          simpa [Algebra.TensorProduct.map_tmul] using this
        rw [h1, hbwd_map, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul]
        simp))⟩

private lemma nonempty_algEquiv_of_dvr_prime
    {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B]
    [Algebra (Polynomial k) B] [Algebra.FiniteType (Polynomial k) B]
    [Module.Flat (Polynomial k) B]
    (hsch : ∀ (p : Ideal (Polynomial k)) [p.IsPrime],
      Nonempty ((p.ResidueField ⊗[Polynomial k] B) ≃ₐ[p.ResidueField]
        MvPolynomial (Fin 2) p.ResidueField))
    (p : Ideal (Polynomial k)) [hp : p.IsPrime] (hp0 : p ≠ ⊥) :
    Nonempty ((Localization.AtPrime p ⊗[Polynomial k] B) ≃ₐ[Localization.AtPrime p]
      MvPolynomial (Fin 2) (Localization.AtPrime p)) := by
  let R := Polynomial k
  let V := Localization.AtPrime p
  let FV := FractionRing V
  let K := (⊥ : Ideal R).ResidueField
  let κ := p.ResidueField
  have hV_dvr : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp0 V
  have hκ_charZero : CharZero κ :=
    charZero_of_injective_ringHom
      ((algebraMap R κ).comp (Polynomial.C : k →+* R)).injective
  obtain ⟨π, hπ⟩ := @IsDiscreteValuationRing.exists_irreducible V _ _ hV_dvr
  have hres_surj : Function.Surjective (algebraMap V κ) := by
    rw [IsLocalRing.ResidueField.algebraMap_eq]
    exact IsLocalRing.residue_surjective
  have hker : RingHom.ker (algebraMap V κ) = Ideal.span {π} := by
    have hmax : RingHom.ker (algebraMap V κ) = IsLocalRing.maximalIdeal V := by
      ext v
      rw [RingHom.mem_ker, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.residue_eq_zero_iff]
    rw [hmax, (@IsDiscreteValuationRing.irreducible_iff_uniformizer V _ _ hV_dvr π).mp hπ]
  -- Construct `K ≃ₐ[R] FV` from the localization tower `R → V → FV`.
  have hRV_inj : Function.Injective (algebraMap R V) :=
    IsLocalization.injective V (Ideal.primeCompl_le_nonZeroDivisors p)
  have hRFV_inj : Function.Injective (algebraMap R FV) := by
    rw [IsScalarTower.algebraMap_eq R V FV]
    exact (IsFractionRing.injective V FV).comp hRV_inj
  let jKFV : K →ₐ[R] FV :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors R) (f := Algebra.ofId R FV) fun ⟨d, hd⟩ ↦
      isUnit_iff_ne_zero.mpr fun h0 ↦
        nonZeroDivisors.ne_zero hd (hRFV_inj (h0.trans (map_zero _).symm))
  let jVK : V →ₐ[R] K :=
    IsLocalization.liftAlgHom (M := p.primeCompl) (f := Algebra.ofId R K) fun ⟨d, hd⟩ ↦ by
      have hd0 : d ≠ 0 := fun h0 ↦ hd (h0 ▸ p.zero_mem)
      exact isUnit_iff_ne_zero.mpr fun h0 ↦
        hd0 ((IsFractionRing.injective R K) (h0.trans (map_zero _).symm))
  have hjVK_alg : ∀ r : R, jVK (algebraMap R V r) = algebraMap R K r := jVK.commutes
  have hjVK_inj : Function.Injective jVK := by
    intro x y hxy
    obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    obtain ⟨⟨b, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
    dsimp only at hxy ⊢
    have hmul : algebraMap R K (t * a) = algebraMap R K (s * b) := by
      have h1 : algebraMap R K s * jVK (IsLocalization.mk' V a ⟨s, hs⟩) = algebraMap R K a := by
        have hsp := congr_arg jVK (IsLocalization.mk'_spec V a ⟨s, hs⟩)
        rw [map_mul] at hsp
        change jVK (IsLocalization.mk' V a ⟨s, hs⟩) * jVK (algebraMap R V s) =
          jVK (algebraMap R V a) at hsp
        rw [hjVK_alg, hjVK_alg, mul_comm] at hsp
        exact hsp
      have h2 : algebraMap R K t * jVK (IsLocalization.mk' V b ⟨t, ht⟩) = algebraMap R K b := by
        have hsp := congr_arg jVK (IsLocalization.mk'_spec V b ⟨t, ht⟩)
        rw [map_mul] at hsp
        change jVK (IsLocalization.mk' V b ⟨t, ht⟩) * jVK (algebraMap R V t) =
          jVK (algebraMap R V b) at hsp
        rw [hjVK_alg, hjVK_alg, mul_comm] at hsp
        exact hsp
      calc algebraMap R K (t * a)
          = algebraMap R K t * (algebraMap R K s * jVK (IsLocalization.mk' V a ⟨s, hs⟩)) := by
            rw [map_mul, h1]
        _ = algebraMap R K s * (algebraMap R K t * jVK (IsLocalization.mk' V b ⟨t, ht⟩)) := by
            rw [hxy]; ring
        _ = algebraMap R K (s * b) := by rw [h2, ← map_mul]
    have hab : t * a = s * b := IsFractionRing.injective R K hmul
    exact IsLocalization.mk'_eq_iff_eq.mpr (congr_arg (algebraMap R V) hab)
  let jFVK_ring : FV →+* K :=
    IsLocalization.lift (M := nonZeroDivisors V) (g := jVK.toRingHom)
      fun ⟨d, hd⟩ ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
        nonZeroDivisors.ne_zero hd (hjVK_inj (h0.trans (map_zero jVK).symm))
  let jFVK : FV →ₐ[R] K :=
    { toRingHom := jFVK_ring
      commutes' := fun r ↦ by
        change jFVK_ring (algebraMap R FV r) = algebraMap R K r
        rw [IsScalarTower.algebraMap_apply R V FV, IsLocalization.lift_eq]
        exact jVK.commutes r }
  have hjFVK_V : ∀ v : V, jFVK (algebraMap V FV v) = jVK v := fun v ↦
    IsLocalization.lift_eq (M := nonZeroDivisors V) _ v
  let eFrac : K ≃ₐ[R] FV :=
    AlgEquiv.ofAlgHom jKFV jFVK
      (by
        apply AlgHom.ext; intro x
        obtain ⟨⟨v, ⟨w, hw⟩⟩, rfl⟩ :=
          IsLocalization.mk'_surjective (nonZeroDivisors V) x
        dsimp only
        have hw0 : algebraMap V FV w ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
        apply mul_left_cancel₀ hw0
        have hmul : algebraMap V FV w * IsLocalization.mk' FV v ⟨w, hw⟩ = algebraMap V FV v :=
          IsLocalization.mk'_spec' FV v ⟨w, hw⟩
        have hVeq : ∀ u : V, jKFV (jFVK (algebraMap V FV u)) = algebraMap V FV u := fun u ↦ by
          rw [hjFVK_V]
          obtain ⟨⟨r, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl u
          dsimp only
          have hsFV : algebraMap R FV s ≠ 0 := fun h0 ↦
            hs (by
              have hs0 : s = 0 := hRFV_inj (h0.trans (map_zero _).symm)
              rw [hs0]; exact p.zero_mem)
          apply mul_left_cancel₀ hsFV
          have h1 : algebraMap R K s * jVK (IsLocalization.mk' V r ⟨s, hs⟩) =
              algebraMap R K r := by
            have hsp := congr_arg jVK (IsLocalization.mk'_spec V r ⟨s, hs⟩)
            rw [map_mul] at hsp
            change jVK (IsLocalization.mk' V r ⟨s, hs⟩) * jVK (algebraMap R V s) =
              jVK (algebraMap R V r) at hsp
            rw [hjVK_alg, hjVK_alg, mul_comm] at hsp
            exact hsp
          have h2 : algebraMap R FV s * algebraMap V FV (IsLocalization.mk' V r ⟨s, hs⟩) =
              algebraMap R FV r := by
            rw [IsScalarTower.algebraMap_apply R V FV, ← map_mul,
              IsLocalization.mk'_spec' V r ⟨s, hs⟩, ← IsScalarTower.algebraMap_apply R V FV]
          calc algebraMap R FV s * jKFV (jVK (IsLocalization.mk' V r ⟨s, hs⟩))
              = jKFV (algebraMap R K s * jVK (IsLocalization.mk' V r ⟨s, hs⟩)) := by
                rw [map_mul, jKFV.commutes]
            _ = algebraMap R FV r := by rw [h1, jKFV.commutes]
            _ = algebraMap R FV s * algebraMap V FV (IsLocalization.mk' V r ⟨s, hs⟩) := h2.symm
        change algebraMap V FV w * jKFV (jFVK (IsLocalization.mk' FV v ⟨w, hw⟩)) =
          algebraMap V FV w * IsLocalization.mk' FV v ⟨w, hw⟩
        calc algebraMap V FV w * jKFV (jFVK (IsLocalization.mk' FV v ⟨w, hw⟩))
            = jKFV (jFVK (algebraMap V FV w * IsLocalization.mk' FV v ⟨w, hw⟩)) := by
              rw [map_mul, map_mul, hVeq w]
          _ = algebraMap V FV v := by rw [hmul, hVeq v]
          _ = algebraMap V FV w * IsLocalization.mk' FV v ⟨w, hw⟩ := hmul.symm)
      (IsLocalization.algHom_ext (nonZeroDivisors R) (AlgHom.ext fun r ↦ by
        change jFVK (jKFV (algebraMap R K r)) = algebraMap R K r
        rw [jKFV.commutes, IsScalarTower.algebraMap_apply R V FV, hjFVK_V, jVK.commutes]))
  obtain ⟨eBot⟩ := hsch (⊥ : Ideal R)
  obtain ⟨eFV_R⟩ := algEquiv_mvPolynomial_of_baseChange_equiv eFrac eBot
  let eK : FV ⊗[V] (V ⊗[R] B) ≃ₐ[FV] MvPolynomial (Fin 2) FV :=
    (Algebra.TensorProduct.cancelBaseChange R V FV FV B).trans eFV_R
  obtain ⟨eκ_R⟩ := hsch p
  let eκ : κ ⊗[V] (V ⊗[R] B) ≃ₐ[κ] MvPolynomial (Fin 2) κ :=
    (Algebra.TensorProduct.cancelBaseChange R V κ κ B).trans eκ_R
  exact @nonempty_algEquiv_mvPolynomial_fin_two_of_dvr
    V FV κ (V ⊗[R] B) _ _ hV_dvr _ _ _ _ hκ_charZero _ π hπ hres_surj hker _ _ _ _ eK eκ

/-- **Sathaye's $\mathbb{A}^2$-Fibration Theorem over $k[T]$**:
over a characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` whose geometric
fibers over all prime ideals of `k[T]` are isomorphic to affine planes is isomorphic over `k[T]`
to `MvPolynomial (Fin 2) (Polynomial k)`. -/
public theorem nonempty_algEquiv_mvPolynomial_fin_two_of_hasGeometricAffinePlaneFibers
    {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B]
    [Algebra (Polynomial k) B] [Algebra.FiniteType (Polynomial k) B]
    [Module.Flat (Polynomial k) B]
    (hfib : ∀ (p : Ideal (Polynomial k)) [p.IsPrime],
      Nonempty ((AlgebraicClosure p.ResidueField ⊗[Polynomial k] B)
        ≃ₐ[AlgebraicClosure p.ResidueField]
          MvPolynomial (Fin 2) (AlgebraicClosure p.ResidueField))) :
    Nonempty (B ≃ₐ[Polynomial k] MvPolynomial (Fin 2) (Polynomial k)) := by
  let R := Polynomial k
  -- Step 1: Descend all geometric fibers to schematic fibers via Kambayashi's theorem.
  have hsch : ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((p.ResidueField ⊗[R] B) ≃ₐ[p.ResidueField]
        MvPolynomial (Fin 2) p.ResidueField) := by
    intro p hp
    obtain ⟨egeom⟩ := hfib p
    let κ := p.ResidueField
    let L := AlgebraicClosure κ
    have hκ_charZero : CharZero κ :=
      charZero_of_injective_ringHom
        ((algebraMap R κ).comp (Polynomial.C : k →+* R)).injective
    let eL : L ⊗[κ] (κ ⊗[R] B) ≃ₐ[L] MvPolynomial (Fin 2) L :=
      (Algebra.TensorProduct.cancelBaseChange R κ L L B).trans egeom
    exact @nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_algebraicClosure
      κ (κ ⊗[R] B) _ hκ_charZero _ _ eL
  -- Step 2: Establish local polynomiality at every prime ideal `p` of `k[T]`.
  have hloc : ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((Localization.AtPrime p ⊗[R] B) ≃ₐ[Localization.AtPrime p]
        MvPolynomial (Fin 2) (Localization.AtPrime p)) := by
    intro p hp
    by_cases hp0 : p = ⊥
    · subst hp0
      obtain ⟨eBot⟩ := hsch (⊥ : Ideal R)
      have hbot : (⊥ : Ideal R).primeCompl = nonZeroDivisors R := by
        ext x; simp [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero]
      let j1 : (⊥ : Ideal R).ResidueField →ₐ[R] Localization.AtPrime (⊥ : Ideal R) :=
        IsLocalization.liftAlgHom (M := nonZeroDivisors R)
          (f := Algebra.ofId R (Localization.AtPrime (⊥ : Ideal R)))
          fun ⟨y, hy⟩ ↦ IsLocalization.map_units (Localization.AtPrime (⊥ : Ideal R))
            (⟨y, hbot.symm ▸ hy⟩ : (⊥ : Ideal R).primeCompl)
      let j2 : Localization.AtPrime (⊥ : Ideal R) →ₐ[R] (⊥ : Ideal R).ResidueField :=
        IsLocalization.liftAlgHom (M := (⊥ : Ideal R).primeCompl)
          (f := Algebra.ofId R (⊥ : Ideal R).ResidueField)
          fun ⟨y, hy⟩ ↦ IsLocalization.map_units (⊥ : Ideal R).ResidueField
            (⟨y, hbot ▸ hy⟩ : nonZeroDivisors R)
      let ebot : (⊥ : Ideal R).ResidueField ≃ₐ[R] Localization.AtPrime (⊥ : Ideal R) :=
        AlgEquiv.ofAlgHom j1 j2
          (IsLocalization.algHom_ext (⊥ : Ideal R).primeCompl (AlgHom.ext fun r ↦ by
            change j1 (j2 (algebraMap R (Localization.AtPrime (⊥ : Ideal R)) r)) =
              algebraMap R (Localization.AtPrime (⊥ : Ideal R)) r
            rw [j2.commutes, j1.commutes]))
          (IsLocalization.algHom_ext (nonZeroDivisors R) (AlgHom.ext fun r ↦ by
            change j2 (j1 (algebraMap R (⊥ : Ideal R).ResidueField r)) =
              algebraMap R (⊥ : Ideal R).ResidueField r
            rw [j1.commutes, j2.commutes]))
      exact algEquiv_mvPolynomial_of_baseChange_equiv ebot eBot
    · exact nonempty_algEquiv_of_dvr_prime hsch p hp0
  -- Step 3: Patch all local polynomial trivializations over the PID `k[T]`.
  exact nonempty_algEquiv_mvPolynomial_fin_two_of_locally_plane_pid hloc

end Polynomial.PlaneFibration
