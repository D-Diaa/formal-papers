module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.LocalField.Tame.Presentation
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
public import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup

import Mathlib.GroupTheory.SchurZassenhaus
import TauCeti.NumberTheory.LocalField.Tame.Geometric
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup

/-!
# Local Unramified, Odd-Order, and Tame Iwasawa Lifting Criteria

This module establishes the local lifting criteria for continuous homomorphisms
`π_v : AbsoluteGaloisGroup F →* Q` into finite groups along a homomorphism `α : E →* Q`:

1. **Local unramified lifting** (`exists_local_lift_of_unramified`):
   any continuous homomorphism `π_v : AbsoluteGaloisGroup F →* Q` killing the inertia subgroup
   lifts along any surjection `α : E →* Q` of finite groups to a continuous homomorphism killing
   inertia, via the isomorphism `Gal(Fᵘʳ / F) ≃ₜ* ℤ̂`.
2. **Local odd-order decomposition lifting** (`exists_local_lift_of_odd_card_range`):
   when `|α.ker| = 2` and `π_v.range` has odd cardinality, Schur–Zassenhaus splits the pullback
   extension and produces a continuous lift `β_v : G →* E`.
3. **Local tame Iwasawa lifting criterion** (`exists_local_lift_of_tame_pair`):
   when `π_v` kills wild inertia, continuous lifts `β_v : AbsoluteGaloisGroup F →* E` killing wild
   inertia correspond bijectively to pairs `(f, t) : E × E` lifting an arithmetic Frobenius lift
   and a tame inertia generator and satisfying `f * t * f⁻¹ = t ^ Nat.card 𝓀[F]`.
4. **Rational tame residue-field and wild-inertia bridge**
   (`natCard_residueField_and_wildInertia_kill_of_not_dvd`):
   for a rational prime `ℓ` not dividing `[K : ℚ]`, the residue field of the `ℓ`-adic completion
   of `ℚ` has cardinality `ℓ` and wild inertia at `ℓ` acts trivially on `K`.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.exists_local_lift_of_unramified`
- `TauCeti.Algebra.SchacherSonnProof.exists_local_lift_of_odd_card_range`
- `TauCeti.Algebra.SchacherSonnProof.exists_local_lift_of_tame_pair`
- `TauCeti.Algebra.SchacherSonnProof.natCard_residueField_and_wildInertia_kill_of_not_dvd`
-/

public section

noncomputable section

open IsDedekindDomain IntermediateField NumberField
open scoped NumberField ValuativeRel AdicCompletionExtension

namespace TauCeti.Algebra.SchacherSonnProof

open TauCeti

/-- **Local unramified lifting criterion (`exists_local_lift_of_unramified`).**
For any nonarchimedean local field `F`, if a continuous homomorphism
`π_v : AbsoluteGaloisGroup F →* Q` into a finite group `Q` kills the inertia subgroup, then for
any surjective homomorphism `α : E →* Q` of finite groups, `π_v` lifts to a continuous homomorphism
`β_v : AbsoluteGaloisGroup F →* E` that also kills the inertia subgroup. -/
theorem exists_local_lift_of_unramified
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E Q : Type} [Group E] [Finite E] [Group Q] [Finite Q]
    (α : E →* Q) (hα : Function.Surjective α)
    (π_v : AbsoluteGaloisGroup F →* Q)
    (hπ_open : IsOpen (π_v.ker : Set (AbsoluteGaloisGroup F)))
    (hunr : ∀ σ ∈ inertiaSubgroup F, π_v (absoluteGaloisGroupRestrictEquiv F σ) = 1) :
    ∃ β_v : AbsoluteGaloisGroup F →* E,
      IsOpen (β_v.ker : Set (AbsoluteGaloisGroup F)) ∧
      α.comp β_v = π_v ∧
      ∀ σ ∈ inertiaSubgroup F, β_v (absoluteGaloisGroupRestrictEquiv F σ) = 1 := by
  classical
  let _ : TopologicalSpace E := ⊥
  have _ : DiscreteTopology E := ⟨rfl⟩
  have _ : IsTopologicalGroup E := {}
  have _ : CompactSpace E := Finite.compactSpace
  let _ : TopologicalSpace Q := ⊥
  have _ : DiscreteTopology Q := ⟨rfl⟩
  have _ : IsTopologicalGroup Q := {}
  have _ : CompactSpace Q := Finite.compactSpace
  let π_alg : Field.absoluteGaloisGroup F →* Q :=
    π_v.comp (absoluteGaloisGroupRestrictEquiv F).toMonoidHom
  have hπ_alg_cont : Continuous π_alg :=
    (π_v.continuous_of_isOpen_ker hπ_open).comp (absoluteGaloisGroupRestrictEquiv F).continuous
  have hker_in : inertiaSubgroup F ≤ π_alg.ker := fun σ hσ ↦ hunr σ hσ
  let bar_π : unramifiedQuotient F →* Q := QuotientGroup.lift (inertiaSubgroup F) π_alg hker_in
  have hbar_cont : Continuous bar_π :=
    (QuotientGroup.isQuotientMap_mk (inertiaSubgroup F)).continuous_iff.mpr hπ_alg_cont
  let e_zhat : unramifiedQuotient F ≃ₜ* zHat.{0} :=
    (quotientInertiaSubgroupEquiv F).trans
      (maximalUnramifiedGaloisGroupEquivZHat F (AlgebraicClosure F))
  let ψ_Q : zHat.{0} →ₜ* Q :=
    ⟨bar_π.comp e_zhat.symm.toMonoidHom, hbar_cont.comp e_zhat.symm.continuous⟩
  obtain ⟨e₀, he₀⟩ := hα (ψ_Q zHat.gen)
  let ψ_E : zHat.{0} →ₜ* E := zHat.lift e₀
  let α_cont : E →ₜ* Q := ⟨α, continuous_of_discreteTopology⟩
  have hcomp_zhat : α_cont.comp ψ_E = ψ_Q := by
    apply zHat.hom_ext
    simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, ψ_E, zHat.lift_gen, α_cont,
      ContinuousMonoidHom.coe_mk, he₀]
  let lift_alg : Field.absoluteGaloisGroup F →* E :=
    ψ_E.toMonoidHom.comp (e_zhat.toMonoidHom.comp (QuotientGroup.mk' (inertiaSubgroup F)))
  have hlift_alg_cont : Continuous lift_alg :=
    ψ_E.continuous.comp (e_zhat.continuous.comp continuous_quot_mk)
  let β_v : AbsoluteGaloisGroup F →* E :=
    lift_alg.comp (absoluteGaloisGroupRestrictEquiv F).symm.toMonoidHom
  have hβ_cont : Continuous β_v :=
    hlift_alg_cont.comp (absoluteGaloisGroupRestrictEquiv F).symm.continuous
  have hβ_open : IsOpen (β_v.ker : Set (AbsoluteGaloisGroup F)) :=
    hβ_cont.isOpen_preimage {1} (isOpen_discrete _)
  refine ⟨β_v, hβ_open, ?_, ?_⟩
  · ext g
    obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv F).surjective g
    let qσ : unramifiedQuotient F := QuotientGroup.mk' (inertiaSubgroup F) σ
    have hcomp_eq : α (β_v (absoluteGaloisGroupRestrictEquiv F σ)) =
        α (ψ_E (e_zhat qσ)) := by
      change α (lift_alg ((absoluteGaloisGroupRestrictEquiv F).symm
        (absoluteGaloisGroupRestrictEquiv F σ))) = _
      rw [ContinuousMulEquiv.symm_apply_apply]
      rfl
    have h1 := DFunLike.congr_fun hcomp_zhat (e_zhat qσ)
    change α (ψ_E (e_zhat qσ)) = bar_π (e_zhat.symm (e_zhat qσ)) at h1
    rw [ContinuousMulEquiv.symm_apply_apply] at h1
    have hbar_eq : bar_π qσ = π_v (absoluteGaloisGroupRestrictEquiv F σ) := rfl
    exact hcomp_eq.trans (h1.trans hbar_eq)
  · intro σ hσ
    change lift_alg ((absoluteGaloisGroupRestrictEquiv F).symm
      (absoluteGaloisGroupRestrictEquiv F σ)) = 1
    rw [ContinuousMulEquiv.symm_apply_apply]
    change ψ_E (e_zhat (QuotientGroup.mk' (inertiaSubgroup F) σ)) = 1
    have hmk1 : QuotientGroup.mk' (inertiaSubgroup F) σ = 1 :=
      (QuotientGroup.eq_one_iff σ).mpr hσ
    rw [hmk1, map_one, map_one]

/-- **Local odd-order decomposition lifting criterion (`exists_local_lift_of_odd_card_range`).**
For any topological group `G`, if `α : E →* Q` is a surjective homomorphism of finite
groups with `Nat.card α.ker = 2` and `π_v : G →* Q` is a homomorphism with open kernel whose image
`π_v.range` has odd cardinality, then `π_v` lifts to a homomorphism `β_v : G →* E` with open kernel
and `α.comp β_v = π_v` by Schur–Zassenhaus. -/
theorem exists_local_lift_of_odd_card_range
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E Q : Type*} [Group E] [Group Q]
    (α : E →* Q) (hα : Function.Surjective α)
    (hcard : Nat.card α.ker = 2)
    (π_v : G →* Q) (hπ_open : IsOpen (π_v.ker : Set G))
    (hodd : Odd (Nat.card π_v.range)) :
    ∃ β_v : G →* E, IsOpen (β_v.ker : Set G) ∧ α.comp β_v = π_v := by
  let E₀ : Subgroup E := π_v.range.comap α
  let α₀ : E₀ →* π_v.range := α.subgroupComap π_v.range
  have hα₀_surj : Function.Surjective α₀ := α.subgroupComap_surjective π_v.range hα
  let N : Subgroup E₀ := α₀.ker
  have eN : N ≃* α.ker :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [MonoidHom.mem_ker]
        exact congrArg Subtype.val (MonoidHom.mem_ker.mp x.2)⟩
      invFun := fun z ↦ ⟨⟨z.1, by
        rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp z.2]
        exact π_v.range.one_mem⟩, Subtype.ext (MonoidHom.mem_ker.mp z.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcardN : Nat.card N = 2 := (Nat.card_congr eN.toEquiv).trans hcard
  have hidxN : N.index = Nat.card π_v.range := by
    rw [Subgroup.index,
      ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective α₀ hα₀_surj).toEquiv]
  have hcop : Nat.Coprime (Nat.card N) N.index := by
    rw [hcardN, hidxN, Nat.coprime_two_left]
    exact hodd
  obtain ⟨H, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  let αH : H →* π_v.range := α₀.comp H.subtype
  have hαH_bij : Function.Bijective αH := by
    refine ⟨?_, ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro h hh
      rw [MonoidHom.mem_ker] at hh
      have hhN : h.1 ∈ N := hh
      have h1 : ((1 : N), h) = (⟨h.1, hhN⟩, (1 : H)) := by
        apply hcomp.1
        change (1 : E₀) * h.1 = h.1 * 1
        rw [one_mul, mul_one]
      rw [Subgroup.mem_bot]
      exact congrArg Prod.snd h1
    · intro y
      obtain ⟨e, he⟩ := hα₀_surj y
      obtain ⟨⟨n, h⟩, hnh⟩ := hcomp.2 e
      refine ⟨h, ?_⟩
      change α₀ h.1 = y
      rw [← he, ← hnh, map_mul, MonoidHom.mem_ker.mp n.2, one_mul]
  let sec : π_v.range →* E :=
    E₀.subtype.comp (H.subtype.comp (MulEquiv.ofBijective αH hαH_bij).symm.toMonoidHom)
  have hsec : ∀ y : π_v.range, α (sec y) = y.1 := by
    intro y
    change (α₀ (H.subtype ((MulEquiv.ofBijective αH hαH_bij).symm y))).1 = y.1
    congr 1
    exact (MulEquiv.ofBijective αH hαH_bij).apply_symm_apply y
  let β_v : G →* E := sec.comp π_v.rangeRestrict
  have hker_le : π_v.ker ≤ β_v.ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    have hr : π_v.rangeRestrict g = 1 := Subtype.ext hg
    simp only [β_v, MonoidHom.comp_apply, hr, map_one]
  refine ⟨β_v, Subgroup.isOpen_mono hker_le hπ_open, ?_⟩
  ext g
  simp only [MonoidHom.comp_apply, β_v, hsec]
  rfl

/-- **Local tame Iwasawa lifting criterion (`exists_local_lift_of_tame_pair`).**
Let `F` be a nonarchimedean local field and `α : E →* Q` be a homomorphism of finite groups.
Suppose `π_v : AbsoluteGaloisGroup F →* Q` is a homomorphism with open kernel that kills wild
inertia. Fix an arithmetic Frobenius lift `σ₀` and a tame inertia generator `τ₀` of `F`. Then
`π_v` lifts to a homomorphism `β_v : AbsoluteGaloisGroup F →* E` with open kernel killing wild
inertia (`α.comp β_v = π_v`) if and only if there exist lifts `f, t : E` of
`π_v (absoluteGaloisGroupRestrictEquiv F σ₀)` and `π_v (absoluteGaloisGroupRestrictEquiv F τ₀.1)`
satisfying the Iwasawa relation `f * t * f⁻¹ = t ^ Nat.card 𝓀[F]`. -/
theorem exists_local_lift_of_tame_pair
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E Q : Type} [Group E] [Finite E] [Group Q] [Finite Q]
    (α : E →* Q)
    (π_v : AbsoluteGaloisGroup F →* Q)
    (hπ_open : IsOpen (π_v.ker : Set (AbsoluteGaloisGroup F)))
    (htame : ∀ w ∈ wildInertiaSubgroup F, π_v (absoluteGaloisGroupRestrictEquiv F w) = 1)
    {σ₀ : Field.absoluteGaloisGroup F} (hσ₀ : IsArithFrobeniusLift F σ₀)
    (τ₀ : inertiaSubgroup F)
    (hτ₀ : (Subgroup.zpowers (inertiaTameCharacter F τ₀)).topologicalClosure = ⊤) :
    (∃ β_v : AbsoluteGaloisGroup F →* E,
        IsOpen (β_v.ker : Set (AbsoluteGaloisGroup F)) ∧
        α.comp β_v = π_v ∧
        ∀ w ∈ wildInertiaSubgroup F, β_v (absoluteGaloisGroupRestrictEquiv F w) = 1) ↔
      ∃ f t : E,
        α f = π_v (absoluteGaloisGroupRestrictEquiv F σ₀) ∧
        α t = π_v (absoluteGaloisGroupRestrictEquiv F τ₀.1) ∧
        f * t * f⁻¹ = t ^ Nat.card 𝓀[F] := by
  classical
  let _ : TopologicalSpace E := ⊥
  have _ : DiscreteTopology E := ⟨rfl⟩
  have _ : IsTopologicalGroup E := {}
  have _ : CompactSpace E := Finite.compactSpace
  let _ : TopologicalSpace Q := ⊥
  have _ : DiscreteTopology Q := ⟨rfl⟩
  have _ : IsTopologicalGroup Q := {}
  have _ : CompactSpace Q := Finite.compactSpace
  let e_iw : tameQuotient F ≃ₜ* IwasawaGroup F := tameQuotientEquiv hσ₀ τ₀ hτ₀
  constructor
  · rintro ⟨β_v, hβ_open, hβ_comp, hβ_tame⟩
    let β_alg : Field.absoluteGaloisGroup F →* E :=
      β_v.comp (absoluteGaloisGroupRestrictEquiv F).toMonoidHom
    have hβ_alg_cont : Continuous β_alg :=
      (β_v.continuous_of_isOpen_ker hβ_open).comp (absoluteGaloisGroupRestrictEquiv F).continuous
    let bar_β : tameQuotient F →* E := QuotientGroup.lift (wildInertiaSubgroup F) β_alg hβ_tame
    have hbar_cont : Continuous bar_β :=
      (QuotientGroup.isQuotientMap_mk (wildInertiaSubgroup F)).continuous_iff.mpr hβ_alg_cont
    let ψ_E : IwasawaGroup F →ₜ* E :=
      ⟨bar_β.comp e_iw.symm.toMonoidHom, hbar_cont.comp e_iw.symm.continuous⟩
    refine ⟨ψ_E (iwasawaSigma F), ψ_E (iwasawaTau F), ?_, ?_, ?_⟩
    · have h1 : ψ_E (iwasawaSigma F) = β_v (absoluteGaloisGroupRestrictEquiv F σ₀) := by
        change bar_β (e_iw.symm (iwasawaSigma F)) = _
        rw [tameQuotientEquiv_symm_iwasawaSigma, toTameQuotient_apply]
        rfl
      rw [h1, ← MonoidHom.comp_apply, hβ_comp]
    · have h2 : ψ_E (iwasawaTau F) = β_v (absoluteGaloisGroupRestrictEquiv F τ₀.1) := by
        change bar_β (e_iw.symm (iwasawaTau F)) = _
        rw [tameQuotientEquiv_symm_iwasawaTau, toTameQuotient_apply]
        rfl
      rw [h2, ← MonoidHom.comp_apply, hβ_comp]
    · have hrel := congrArg ψ_E (iwasawaSigma_mul_iwasawaTau_mul_inv F)
      simpa only [map_mul, map_inv, map_pow] using hrel
  · rintro ⟨f, t, hf, ht, hrel⟩
    let freeMap : freeProfiniteGroup (ULift.{0} (Fin 2)) →ₜ* E :=
      freeProfiniteGroup.lift fun i : ULift.{0} (Fin 2) ↦ ![f⁻¹ , t] i.down
    have hkill_geom : ∀ r ∈ ({iwasawaRelatorGeometric F} :
        Set (freeProfiniteGroup (ULift.{0} (Fin 2)))), freeMap r = 1 := by
      intro r hr
      rw [Set.mem_singleton_iff.mp hr, iwasawaRelatorGeometric_def]
      simp only [map_mul, map_inv, map_pow, freeMap, freeProfiniteGroup.lift_of,
        Matrix.cons_val_zero, Matrix.cons_val_one, inv_inv]
      exact mul_inv_eq_one.mpr hrel
    let ψ_geom : IwasawaGroupGeometric F →ₜ* E := presentedProfiniteGroup.lift freeMap hkill_geom
    let ψ_E : IwasawaGroup F →ₜ* E :=
      ψ_geom.comp ⟨(iwasawaGeometricEquiv F).toMonoidHom, (iwasawaGeometricEquiv F).continuous⟩
    have hψ_sigma : ψ_E (iwasawaSigma F) = f := by
      change ψ_geom (iwasawaGeometricEquiv F (iwasawaSigma F)) = f
      rw [iwasawaGeometricEquiv_iwasawaSigma, map_inv, iwasawaSigmaGeometric_def,
        presentedProfiniteGroup.lift_of, freeProfiniteGroup.lift_of]
      simp only [Matrix.cons_val_zero, inv_inv]
    have hψ_tau : ψ_E (iwasawaTau F) = t := by
      change ψ_geom (iwasawaGeometricEquiv F (iwasawaTau F)) = t
      rw [iwasawaGeometricEquiv_iwasawaTau, iwasawaTauGeometric_def,
        presentedProfiniteGroup.lift_of, freeProfiniteGroup.lift_of]
      rfl
    let π_alg : Field.absoluteGaloisGroup F →* Q :=
      π_v.comp (absoluteGaloisGroupRestrictEquiv F).toMonoidHom
    have hπ_alg_cont : Continuous π_alg :=
      (π_v.continuous_of_isOpen_ker hπ_open).comp (absoluteGaloisGroupRestrictEquiv F).continuous
    let bar_π : tameQuotient F →* Q := QuotientGroup.lift (wildInertiaSubgroup F) π_alg htame
    have hbar_π_cont : Continuous bar_π :=
      (QuotientGroup.isQuotientMap_mk (wildInertiaSubgroup F)).continuous_iff.mpr hπ_alg_cont
    let ψ_Q : IwasawaGroup F →ₜ* Q :=
      ⟨bar_π.comp e_iw.symm.toMonoidHom, hbar_π_cont.comp e_iw.symm.continuous⟩
    let α_cont : E →ₜ* Q := ⟨α, continuous_of_discreteTopology⟩
    have hcomp_iw : α_cont.comp ψ_E = ψ_Q := by
      apply IwasawaGroup.hom_ext
      · change α (ψ_E (iwasawaSigma F)) = bar_π (e_iw.symm (iwasawaSigma F))
        rw [hψ_sigma, hf, tameQuotientEquiv_symm_iwasawaSigma, toTameQuotient_apply]
        rfl
      · change α (ψ_E (iwasawaTau F)) = bar_π (e_iw.symm (iwasawaTau F))
        rw [hψ_tau, ht, tameQuotientEquiv_symm_iwasawaTau, toTameQuotient_apply]
        rfl
    let lift_alg : Field.absoluteGaloisGroup F →* E :=
      ψ_E.toMonoidHom.comp (e_iw.toMonoidHom.comp (toTameQuotient F).toMonoidHom)
    have hlift_alg_cont : Continuous lift_alg :=
      ψ_E.continuous.comp (e_iw.continuous.comp (toTameQuotient F).continuous)
    let β_v : AbsoluteGaloisGroup F →* E :=
      lift_alg.comp (absoluteGaloisGroupRestrictEquiv F).symm.toMonoidHom
    have hβ_cont : Continuous β_v :=
      hlift_alg_cont.comp (absoluteGaloisGroupRestrictEquiv F).symm.continuous
    have hβ_open : IsOpen (β_v.ker : Set (AbsoluteGaloisGroup F)) :=
      hβ_cont.isOpen_preimage {1} (isOpen_discrete _)
    refine ⟨β_v, hβ_open, ?_, ?_⟩
    · ext g
      obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv F).surjective g
      have hcomp_eq : α (β_v (absoluteGaloisGroupRestrictEquiv F σ)) =
          α (ψ_E (e_iw (toTameQuotient F σ))) := by
        change α (lift_alg ((absoluteGaloisGroupRestrictEquiv F).symm
          (absoluteGaloisGroupRestrictEquiv F σ))) = _
        rw [ContinuousMulEquiv.symm_apply_apply]
        rfl
      have h1 := DFunLike.congr_fun hcomp_iw (e_iw (toTameQuotient F σ))
      change α (ψ_E (e_iw (toTameQuotient F σ))) =
        bar_π (e_iw.symm (e_iw (toTameQuotient F σ))) at h1
      rw [ContinuousMulEquiv.symm_apply_apply] at h1
      have hbar_eq : bar_π (toTameQuotient F σ) =
          π_v (absoluteGaloisGroupRestrictEquiv F σ) := by
        rw [toTameQuotient_apply]
        rfl
      exact hcomp_eq.trans (h1.trans hbar_eq)
    · intro w hw
      change lift_alg ((absoluteGaloisGroupRestrictEquiv F).symm
        (absoluteGaloisGroupRestrictEquiv F w)) = 1
      rw [ContinuousMulEquiv.symm_apply_apply]
      change ψ_E (e_iw (toTameQuotient F w)) = 1
      rw [(toTameQuotient_eq_one_iff (K := F)).mpr hw, map_one, map_one]

/-- At a rational prime `ℓ` not dividing `[K : ℚ]` for a finite Galois extension
`K ⊆ SeparableClosure ℚ`, the residue field of the `ℓ`-adic completion of `ℚ` has
cardinality `ℓ` and every element of the wild inertia subgroup acts trivially on `K`. -/
theorem natCard_residueField_and_wildInertia_kill_of_not_dvd
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {Q : Type} [Group Q] (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    (τ : SeparableClosure ℚ →ₐ[ℚ]
      SeparableClosure
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩).adicCompletion ℚ))
    (hnot_dvd : ¬ ℓ ∣ Module.finrank ℚ K) :
    Nat.card 𝓀[((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩).adicCompletion ℚ]
        = ℓ ∧
      ∀ w ∈ wildInertiaSubgroup
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩).adicCompletion ℚ),
        eQ ((absoluteGaloisGroupMap τ
          (absoluteGaloisGroupRestrictEquiv
            (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩).adicCompletion ℚ)
            w)).restrictNormal K) = 1 := by
  let v : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩
  let K_v := v.adicCompletion ℚ
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hcard_res : Nat.card 𝓀[K_v] = ℓ := by
    rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm,
      Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨ℓ, hℓ⟩)
  refine ⟨hcard_res, fun w hw ↦ ?_⟩
  let j_sep : K →ₐ[ℚ] SeparableClosure K_v := τ.comp K.val
  let j_alg : K →ₐ[ℚ] AlgebraicClosure K_v :=
    ((separableClosure K_v (AlgebraicClosure K_v)).val.restrictScalars ℚ).comp j_sep
  let L_alg : IntermediateField K_v (AlgebraicClosure K_v) :=
    IntermediateField.adjoin K_v (Set.range j_alg)
  obtain ⟨α_K, hα_K⟩ := Field.exists_primitive_element ℚ K
  have hL_eq : L_alg = K_v⟮j_alg α_K⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      let subK : IntermediateField ℚ K :=
        { carrier := {x | j_alg x ∈ K_v⟮j_alg α_K⟯}
          mul_mem' := fun {a b} ha hb ↦ by
            change j_alg (a * b) ∈ K_v⟮j_alg α_K⟯
            rw [map_mul]; exact mul_mem ha hb
          one_mem' := by
            change j_alg 1 ∈ K_v⟮j_alg α_K⟯
            rw [map_one]; exact one_mem _
          add_mem' := fun {a b} ha hb ↦ by
            change j_alg (a + b) ∈ K_v⟮j_alg α_K⟯
            rw [map_add]; exact add_mem ha hb
          zero_mem' := by
            change j_alg 0 ∈ K_v⟮j_alg α_K⟯
            rw [map_zero]; exact zero_mem _
          inv_mem' := fun {a} ha ↦ by
            change j_alg a⁻¹ ∈ K_v⟮j_alg α_K⟯
            rw [map_inv₀]; exact inv_mem ha
          algebraMap_mem' := fun r ↦ by
            change j_alg (algebraMap ℚ K r) ∈ K_v⟮j_alg α_K⟯
            rw [j_alg.commutes]
            change algebraMap K_v (AlgebraicClosure K_v) (algebraMap ℚ K_v r) ∈ K_v⟮j_alg α_K⟯
            exact IntermediateField.algebraMap_mem _ _ }
      have hα_in : α_K ∈ subK := IntermediateField.mem_adjoin_simple_self K_v (j_alg α_K)
      have htop : ℚ⟮α_K⟯ ≤ subK :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hα_in)
      rw [hα_K] at htop
      exact htop IntermediateField.mem_top
    · exact IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin K_v _ ⟨α_K, rfl⟩)
  have hint_α : IsIntegral K_v (j_alg α_K) := by
    have h1 : IsIntegral ℚ α_K := Algebra.IsIntegral.isIntegral α_K
    have h2 : IsIntegral ℚ (j_alg α_K) := h1.map j_alg
    exact h2.tower_top
  have : FiniteDimensional K_v L_alg := by
    rw [hL_eq]
    exact IntermediateField.adjoin.finiteDimensional hint_α
  have hsplits_L : Polynomial.Splits ((minpoly ℚ α_K).map (algebraMap ℚ L_alg)) := by
    have hspK : Polynomial.Splits ((minpoly ℚ α_K).map (algebraMap ℚ K)) :=
      Normal.splits (F := ℚ) (K := K) inferInstance α_K
    let j_to_L : K →ₐ[ℚ] L_alg :=
      { toFun := fun x ↦ ⟨j_alg x, IntermediateField.subset_adjoin K_v _ ⟨x, rfl⟩⟩
        map_one' := Subtype.ext (map_one j_alg)
        map_mul' := fun x y ↦ Subtype.ext (map_mul j_alg x y)
        map_zero' := Subtype.ext (map_zero j_alg)
        map_add' := fun x y ↦ Subtype.ext (map_add j_alg x y)
        commutes' := fun r ↦ Subtype.ext (j_alg.commutes r) }
    have hmap_eq : algebraMap ℚ L_alg = j_to_L.toRingHom.comp (algebraMap ℚ K) :=
      RingHom.ext fun r ↦ (j_to_L.commutes r).symm
    rw [hmap_eq, ← Polynomial.map_map]
    exact hspK.map j_to_L.toRingHom
  have : IsGalois K_v L_alg := by
    let p_Kv : Polynomial K_v := (minpoly ℚ α_K).map (algebraMap ℚ K_v)
    have hsp_Kv : Polynomial.Splits (p_Kv.map (algebraMap K_v L_alg)) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      exact hsplits_L
    have hadj_roots : Algebra.adjoin K_v (p_Kv.rootSet L_alg) = ⊤ := by
      rw [← IntermediateField.adjoin_eq_top_iff]
      apply top_unique
      let α_L : L_alg := ⟨j_alg α_K, IntermediateField.subset_adjoin K_v _ ⟨α_K, rfl⟩⟩
      have hα_root : α_L ∈ p_Kv.rootSet L_alg := by
        rw [Polynomial.mem_rootSet_of_ne (Polynomial.map_ne_zero (minpoly.ne_zero
          (Algebra.IsIntegral.isIntegral α_K)))]
        apply Subtype.ext
        have hlhs : ((Polynomial.aeval α_L p_Kv : L_alg) : AlgebraicClosure K_v) =
            Polynomial.aeval (j_alg α_K) p_Kv := by
          rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
            Polynomial.eval₂_eq_sum_range]
          push_cast
          rfl
        rw [hlhs, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply,
          minpoly.aeval ℚ α_K, map_zero, ZeroMemClass.coe_zero]
      have hle1 : K_v⟮α_L⟯ ≤ IntermediateField.adjoin K_v (p_Kv.rootSet L_alg) :=
        IntermediateField.adjoin_simple_le_iff.mpr
          (IntermediateField.subset_adjoin K_v (p_Kv.rootSet L_alg) hα_root)
      intro z _
      have hzL : z.1 ∈ K_v⟮j_alg α_K⟯ := hL_eq ▸ z.2
      have hmap_adjoin : (K_v⟮α_L⟯).map L_alg.val = K_v⟮j_alg α_K⟯ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton]
        rfl
      rw [← hmap_adjoin] at hzL
      obtain ⟨y, hy, hyz⟩ := hzL
      have hyeq : y = z := Subtype.ext hyz
      rw [← hyeq]
      exact hle1 hy
    have : Polynomial.IsSplittingField K_v L_alg p_Kv := ⟨hsp_Kv, hadj_roots⟩
    have hsep_min : (minpoly ℚ α_K).Separable := Algebra.IsSeparable.isSeparable ℚ α_K
    have hsep_p : p_Kv.Separable := hsep_min.map
    exact IsGalois.of_separable_splitting_field hsep_p
  let j_to_L : K →ₐ[ℚ] L_alg :=
    { toFun := fun x ↦ ⟨j_alg x, IntermediateField.subset_adjoin K_v _ ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one j_alg)
      map_mul' := fun x y ↦ Subtype.ext (map_mul j_alg x y)
      map_zero' := Subtype.ext (map_zero j_alg)
      map_add' := fun x y ↦ Subtype.ext (map_add j_alg x y)
      commutes' := fun r ↦ Subtype.ext (j_alg.commutes r) }
  let res_K : (L_alg ≃ₐ[K_v] L_alg) →* (K ≃ₐ[ℚ] K) :=
    j_to_L.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom ℚ)
  have hres_K_inj : Function.Injective res_K := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro ρ hρ
    rw [MonoidHom.mem_ker] at hρ
    have hfix_j : ∀ x : K, ρ (j_to_L x) = j_to_L x := by
      intro x
      have hc := j_to_L.restrictNormalHom_commutes (ρ.restrictScalars ℚ) x
      rw [show j_to_L.restrictNormalHom (ρ.restrictScalars ℚ) = res_K ρ from rfl, hρ,
        AlgEquiv.one_apply] at hc
      exact hc.symm
    let fixSub : IntermediateField K_v (AlgebraicClosure K_v) :=
      { carrier := {z | ∃ hz : z ∈ L_alg, ρ ⟨z, hz⟩ = ⟨z, hz⟩}
        mul_mem' := by
          rintro a b ⟨ha, hρa⟩ ⟨hb, hρb⟩
          refine ⟨mul_mem ha hb, ?_⟩
          change ρ (⟨a, ha⟩ * ⟨b, hb⟩) = ⟨a, ha⟩ * ⟨b, hb⟩
          rw [map_mul, hρa, hρb]
        one_mem' := ⟨one_mem _, map_one ρ⟩
        add_mem' := by
          rintro a b ⟨ha, hρa⟩ ⟨hb, hρb⟩
          refine ⟨add_mem ha hb, ?_⟩
          change ρ (⟨a, ha⟩ + ⟨b, hb⟩) = ⟨a, ha⟩ + ⟨b, hb⟩
          rw [map_add, hρa, hρb]
        zero_mem' := ⟨zero_mem _, map_zero ρ⟩
        inv_mem' := by
          rintro a ⟨ha, hρa⟩
          refine ⟨inv_mem ha, ?_⟩
          change ρ (⟨a, ha⟩⁻¹) = ⟨a, ha⟩⁻¹
          rw [map_inv₀, hρa]
        algebraMap_mem' := fun c ↦
          ⟨IntermediateField.algebraMap_mem L_alg c, ρ.commutes c⟩ }
    have hle_fix : L_alg ≤ fixSub := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      exact ⟨(j_to_L x).2, hfix_j x⟩
    rw [Subgroup.mem_bot]
    ext z
    obtain ⟨_, hz⟩ := hle_fix z.2
    exact congrArg Subtype.val hz
  have hfin_dvd : Module.finrank K_v L_alg ∣ Module.finrank ℚ K := by
    rw [← IsGalois.card_aut_eq_finrank K_v L_alg, ← IsGalois.card_aut_eq_finrank ℚ K]
    exact Subgroup.card_dvd_of_injective res_K hres_K_inj
  let _ : ValuativeRel L_alg :=
    finiteIntermediateFieldValuativeRel K_v (AlgebraicClosure K_v) L_alg
  let _ : TopologicalSpace L_alg :=
    finiteIntermediateFieldTopology K_v (AlgebraicClosure K_v) L_alg
  have : IsNonarchimedeanLocalField L_alg :=
    finiteIntermediateField_isNonarchimedeanLocalField K_v (AlgebraicClosure K_v) L_alg
  have : ValuativeExtension K_v L_alg :=
    finiteIntermediateField_valuativeExtension K_v (AlgebraicClosure K_v) L_alg
  have hram_dvd_fin : TauCeti.ramificationIndex K_v L_alg ∣ Module.finrank ℚ K :=
    (Dvd.intro _ (TauCeti.ramificationIndex_mul_inertiaDegree K_v L_alg)).trans hfin_dvd
  have hnot_dvd_ram : ¬ ℓ ∣ TauCeti.ramificationIndex K_v L_alg :=
    fun hd ↦ hnot_dvd (hd.trans hram_dvd_fin)
  have htame_Lalg : TauCeti.IsTamelyRamified K_v L_alg := by
    rw [TauCeti.isTamelyRamified_iff]
    have hchar : ringChar 𝓀[K_v] = ℓ := by
      have hp_char : (ringChar 𝓀[K_v]).Prime := CharP.prime_ringChar 𝓀[K_v]
      have hdvd_card : ringChar 𝓀[K_v] ∣ Nat.card 𝓀[K_v] := by
        let _ := Fintype.ofFinite 𝓀[K_v]
        rw [← CharP.cast_eq_zero_iff 𝓀[K_v] (ringChar 𝓀[K_v]), Nat.card_eq_fintype_card,
          Nat.cast_card_eq_zero]
      rw [hcard_res] at hdvd_card
      exact ((hℓ.dvd_iff_eq hp_char.ne_one).mp hdvd_card).symm
    rw [hchar]
    exact hnot_dvd_ram
  have hG1_bot : TauCeti.LocalFieldsRamification.lowerRamificationGroup K_v L_alg 1 = ⊥ :=
    (TauCeti.LocalFieldsRamification.lowerRamificationGroup_one_eq_bot_iff_isTamelyRamified
      K_v L_alg).mpr htame_Lalg
  have hw_res : AlgEquiv.restrictNormal w L_alg = 1 := by
    have hmem : AlgEquiv.restrictNormal w L_alg ∈
        TauCeti.LocalFieldsRamification.lowerRamificationGroup K_v L_alg 1 := by
      rw [← map_wildInertiaSubgroup_restrictNormalHom L_alg]
      exact ⟨w, hw, rfl⟩
    rwa [hG1_bot, Subgroup.mem_bot] at hmem
  suffices
      (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv K_v w)).restrictNormal K = 1 by
    rw [this, map_one]
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have hfix_L : DFunLike.coe (F := Gal(AlgebraicClosure K_v/K_v)) w (j_alg x) = j_alg x := by
    have hc := AlgEquiv.restrictNormal_commutes w L_alg (j_to_L x)
    rw [hw_res, AlgEquiv.one_apply] at hc
    exact hc.symm
  have hsep_coe : ((absoluteGaloisGroupRestrictEquiv K_v w (j_sep x) : SeparableClosure K_v) :
      AlgebraicClosure K_v) = DFunLike.coe (F := Gal(AlgebraicClosure K_v/K_v)) w (j_alg x) :=
    coe_absoluteGaloisGroupRestrictEquiv_apply K_v w (j_sep x)
  have hfix_sep : absoluteGaloisGroupRestrictEquiv K_v w (τ x.1) = τ x.1 :=
    Subtype.ext (hsep_coe.trans hfix_L)
  let g_glob : AbsoluteGaloisGroup ℚ :=
    absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv K_v w)
  have hcomm_K : ((g_glob.restrictNormal K x : K) : SeparableClosure ℚ) = g_glob x.1 :=
    AlgEquiv.restrictNormal_commutes g_glob K x
  rw [AlgEquiv.one_apply]
  change ((g_glob.restrictNormal K x : K) : SeparableClosure ℚ) = x.1
  rw [hcomm_K]
  apply τ.injective
  exact (absoluteGaloisGroupMap_commutes τ (absoluteGaloisGroupRestrictEquiv K_v w) x.1).trans
    hfix_sep

end TauCeti.Algebra.SchacherSonnProof
