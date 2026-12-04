module

public import PaperLib.NumberTheory.ModularityLifting.KummerExtension
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Congr
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField

import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure

/-!
# Galois Lifts on Hilbert Class Fields and Compositum Extensions

This module establishes Galois stability of `hilbertClassField F` for any totally real number
field `F` (yielding canonical lifts of `Gal(F/ℚ)` to `hilbertClassField F`) together with
compositum ramification and Galois lifting lemmas needed for Kummer reflection and the
Rubin–Kolyvagin class-group bound.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open IsCyclotomicExtension.Rat TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField

public section

namespace Iwasawa

/-! ### 1. Galois Stability of `hilbertClassField F` for Totally Real `F` -/

/-- Every `ℚ`-automorphism of a totally real number field `F` stabilizes `hilbertClassField F`
inside `SeparableClosure F`. -/
lemma hilbertClassField_separableClosureCongr_gen {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] (τ : F ≃ₐ[ℚ] F) :
    (hilbertClassField F).separableClosureCongr τ.toRingEquiv = hilbertClassField F := by
  let H := hilbertClassField F
  let H' := H.separableClosureCongr τ.toRingEquiv
  let f : H ≃+* H' := H.separableClosureCongrEquiv τ.toRingEquiv
  let fAut : Gal(H/F) ≃* Gal(H'/F) := H.separableClosureCongrAutEquiv τ.toRingEquiv
  have hdeg : Module.finrank F H' = classNumber F := by
    rw [IntermediateField.finrank_separableClosureCongr, finrank_hilbertClassField]
  have : NumberField H' := NumberField.of_module_finite F H'
  have : IsAbelianGalois F H' :=
    { toIsGalois := inferInstance
      is_comm := ⟨fun g₁ g₂ ↦ by
        obtain ⟨h₁, rfl⟩ := fAut.surjective g₁
        obtain ⟨h₂, rfl⟩ := fAut.surjective g₂
        rw [← map_mul, ← map_mul, IsMulCommutative.is_comm.comm h₁ h₂]⟩ }
  have hH_real : IsTotallyReal H :=
    IsTotallyReal.of_isUnramifiedAtInfinitePlaces (k := F) (K := H)
  have : IsTotallyReal H' := (isTotallyReal_iff_ofRingEquiv f).mp hH_real
  have hinf : IsUnramifiedAtInfinitePlaces F H' :=
    IsTotallyReal.isUnramifiedAtInfinitePlaces (k := F) (K := H')
  have hfin : ∀ w' : HeightOneSpectrum (𝓞 H'), Algebra.IsUnramifiedAt (𝓞 F) w'.asIdeal := by
    intro w'
    let fO : 𝓞 H ≃+* 𝓞 H' := RingOfIntegers.mapRingEquiv f
    let P : Ideal (𝓞 H) := Ideal.comap fO.toRingHom w'.asIdeal
    have hP_prime : P.IsPrime := Ideal.comap_isPrime fO.toRingHom w'.asIdeal
    have hP_ne_bot : P ≠ ⊥ :=
      (Ideal.comap_mapRingEquiv_eq_bot_iff w'.asIdeal f).not.mpr w'.ne_bot
    let w : HeightOneSpectrum (𝓞 H) := ⟨P, hP_prime, hP_ne_bot⟩
    have : w.asIdeal.IsMaximal := w.isMaximal
    have : w'.asIdeal.IsMaximal := w'.isMaximal
    have hw_unram : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal :=
      isUnramifiedAt_hilbertClassField F w
    have hw_inertia : w.asIdeal.inertia Gal(H/F) = ⊥ :=
      (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal w.asIdeal).mp hw_unram
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(H'/F))]
    rw [Subgroup.eq_bot_iff_forall]
    intro g' hg'
    let g : Gal(H/F) := fAut.symm g'
    have hg_mem : g ∈ w.asIdeal.inertia Gal(H/F) := by
      rw [Ideal.mem_inertia]
      intro x
      change fO (g • x - x) ∈ w'.asIdeal
      have hfO_smul : fO (g • x) = g' • (fO x) := by
        apply RingOfIntegers.coe_injective
        change f (g (x : H)) = g' (f (x : H))
        rw [show g (x : H) = f.symm (g' (f (x : H))) from
          H.separableClosureCongrAutEquiv_symm_apply τ.toRingEquiv g' (x : H)]
        exact f.apply_symm_apply _
      rw [map_sub, hfO_smul]
      exact (Ideal.mem_inertia.mp hg') (fO x)
    rw [hw_inertia, Subgroup.mem_bot] at hg_mem
    have h1 := congrArg fAut hg_mem
    simpa [g] using h1
  have hrange := fieldRange_eq_hilbertClassField_of_unramified_of_finrank_eq_classNumber
    (K := F) (L := H') H'.val hfin hinf hdeg
  simpa [IntermediateField.fieldRange_val] using hrange

/-- The `ℚ`-automorphism of `hilbertClassField F` lifting `τ : F ≃ₐ[ℚ] F` via
`RingEquiv.separableClosureCongr.symm`, for any totally real number field `F`. -/
noncomputable def hilbertClassFieldLift {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] (τ : F ≃ₐ[ℚ] F) :
    hilbertClassField F ≃ₐ[ℚ] hilbertClassField F :=
  let H := hilbertClassField F
  let hH' : H.separableClosureCongr τ.toRingEquiv = H :=
    hilbertClassField_separableClosureCongr_gen τ
  let ρ : SeparableClosure F ≃+* SeparableClosure F := τ.toRingEquiv.separableClosureCongr.symm
  { toFun := fun x ↦ ⟨ρ x.1, Eq.mp (congrArg (ρ x.1 ∈ ·) hH')
      ((IntermediateField.mem_separableClosureCongr H τ.toRingEquiv (ρ x.1)).mpr
        (by simp [ρ]))⟩
    invFun := fun x ↦ ⟨ρ.symm x.1,
      (IntermediateField.mem_separableClosureCongr H τ.toRingEquiv x.1).mp
        (Eq.mpr (congrArg (x.1 ∈ ·) hH') x.2)⟩
    left_inv := fun x ↦ Subtype.ext (ρ.symm_apply_apply x.1)
    right_inv := fun x ↦ Subtype.ext (ρ.apply_symm_apply x.1)
    map_mul' := fun x y ↦ Subtype.ext (map_mul ρ x.1 y.1)
    map_add' := fun x y ↦ Subtype.ext (map_add ρ x.1 y.1)
    commutes' := fun q ↦ Subtype.ext <| RingHom.map_rat_algebraMap ρ.toRingHom q }

lemma hilbertClassFieldLift_coe {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (τ : F ≃ₐ[ℚ] F) (x : hilbertClassField F) :
    ((hilbertClassFieldLift τ x : hilbertClassField F) : SeparableClosure F) =
      τ.toRingEquiv.separableClosureCongr.symm x.1 := by rfl

lemma hilbertClassFieldLift_algebraMap {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] (τ : F ≃ₐ[ℚ] F) (r : F) :
    hilbertClassFieldLift τ (algebraMap F _ r) = algebraMap F _ (τ r) :=
  Subtype.val_injective (RingEquiv.separableClosureCongr_symm_algebraMap τ.toRingEquiv r)

/-! ### 2. Compositum Ramification and Galois Lifting Helpers -/

private lemma restrict_sup_restrict_eq_top {F E : Type} [Field F] [Field E] [Algebra F E]
    (A B : IntermediateField F E) :
    A.restrict (le_sup_left : A ≤ A ⊔ B) ⊔
      B.restrict (le_sup_right : B ≤ A ⊔ B) = ⊤ := by
  let A' : IntermediateField F ↥(A ⊔ B) := A.restrict (le_sup_left : A ≤ A ⊔ B)
  let B' : IntermediateField F ↥(A ⊔ B) := B.restrict (le_sup_right : B ≤ A ⊔ B)
  rw [eq_top_iff]
  intro x _
  have hle : A ⊔ B ≤ (A' ⊔ B').map (A ⊔ B).val := by
    refine sup_le ?_ ?_
    · intro y hy
      refine ⟨⟨y, (le_sup_left : A ≤ A ⊔ B) hy⟩, ?_, rfl⟩
      exact (le_sup_left : A' ≤ A' ⊔ B')
        ((IntermediateField.mem_restrict (le_sup_left : A ≤ A ⊔ B) _).mpr hy)
    · intro y hy
      refine ⟨⟨y, (le_sup_right : B ≤ A ⊔ B) hy⟩, ?_, rfl⟩
      exact (le_sup_right : B' ≤ A' ⊔ B')
        ((IntermediateField.mem_restrict (le_sup_right : B ≤ A ⊔ B) _).mpr hy)
  obtain ⟨z, hz, hzx⟩ := hle x.2
  have hzx' : z = x := Subtype.ext hzx
  rwa [← hzx']

private lemma compositum_aut_eq_one_of_fix {F L : Type} [Field F] [Field L] [Algebra F L]
    (A' B' : IntermediateField F L) (htop : A' ⊔ B' = ⊤) (g : Gal(L/F))
    (hA : ∀ x : A', g x.1 = x.1) (hB : ∀ x : B', g x.1 = x.1) : g = 1 := by
  let S : IntermediateField F L :=
    { toSubalgebra := g.toAlgHom.equalizer (AlgHom.id F L)
      inv_mem' := fun x hx ↦ by
        change g x = x at hx; change g x⁻¹ = x⁻¹; rw [map_inv₀, hx] }
  have hle : A' ⊔ B' ≤ S := sup_le (fun y hy ↦ hA ⟨y, hy⟩) (fun y hy ↦ hB ⟨y, hy⟩)
  rw [htop] at hle
  ext x
  exact hle trivial

private lemma compositum_gal_props {F L : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (A' B' : IntermediateField F L) [IsGalois F A'] [IsGalois F B']
    (htop : A' ⊔ B' = ⊤) {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hA'_deg : Module.finrank F A' = p) (hB'_deg : Module.finrank F B' = 2) :
    Function.Injective
      ((AlgEquiv.restrictNormalHom A').comp (AlgEquiv.restrictScalarsHom F) :
        Gal(L/B') →* Gal(A'/F)) ∧
    Function.Bijective
      ((AlgEquiv.restrictNormalHom B').comp (AlgEquiv.restrictScalarsHom F) :
        Gal(L/A') →* Gal(B'/F)) ∧
    Module.finrank B' L = p := by
  have : FiniteDimensional B' L := FiniteDimensional.right F B' L
  have : FiniteDimensional A' L := FiniteDimensional.right F A' L
  have : FiniteDimensional F A' := Module.finite_of_finrank_pos (hA'_deg ▸ hp.out.pos)
  have : FiniteDimensional F B' := Module.finite_of_finrank_pos (by omega)
  have : IsGalois B' L := IsGalois.tower_top_of_isGalois F B' L
  have : IsGalois A' L := IsGalois.tower_top_of_isGalois F A' L
  let resA : Gal(L/B') →* Gal(A'/F) :=
    (AlgEquiv.restrictNormalHom A').comp (AlgEquiv.restrictScalarsHom F)
  let resB : Gal(L/A') →* Gal(B'/F) :=
    (AlgEquiv.restrictNormalHom B').comp (AlgEquiv.restrictScalarsHom F)
  have hresA_inj : Function.Injective resA := by
    intro g₁ g₂ h
    have hmul : g₁ * g₂⁻¹ = 1 := by
      apply AlgEquiv.restrictScalars_injective F
      refine compositum_aut_eq_one_of_fix A' B' htop _ ?_ ?_
      · intro x
        have h1 : resA (g₁ * g₂⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
        have h2 := congrArg (fun f : Gal(A'/F) ↦ (f x : L)) h1
        exact (AlgEquiv.restrictNormal_commutes
          ((g₁ * g₂⁻¹).restrictScalars F) A' x).symm.trans h2
      · intro x; exact (g₁ * g₂⁻¹).commutes x
    exact mul_inv_eq_one.mp hmul
  have hresB_inj : Function.Injective resB := by
    intro g₁ g₂ h
    have hmul : g₁ * g₂⁻¹ = 1 := by
      apply AlgEquiv.restrictScalars_injective F
      refine compositum_aut_eq_one_of_fix A' B' htop _ ?_ ?_
      · intro x; exact (g₁ * g₂⁻¹).commutes x
      · intro x
        have h1 : resB (g₁ * g₂⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
        have h2 := congrArg (fun f : Gal(B'/F) ↦ (f x : L)) h1
        exact (AlgEquiv.restrictNormal_commutes
          ((g₁ * g₂⁻¹).restrictScalars F) B' x).symm.trans h2
    exact mul_inv_eq_one.mp hmul
  have hLB'_le : Module.finrank B' L ≤ p := by
    rw [← IsGalois.card_aut_eq_finrank, ← hA'_deg, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_le_card_of_injective resA hresA_inj
  have hLB'_dvd : p ∣ Module.finrank B' L := by
    have h1 := Module.finrank_mul_finrank F B' L
    have h2 := Module.finrank_mul_finrank F A' L
    rw [hB'_deg] at h1; rw [hA'_deg] at h2
    have hcop : Nat.Coprime p 2 := hp.out.coprime_iff_not_dvd.mpr (by
      intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega)
    exact hcop.dvd_of_dvd_mul_left ⟨Module.finrank A' L, by linarith⟩
  have hLB'_deg : Module.finrank B' L = p :=
    le_antisymm hLB'_le (Nat.le_of_dvd Module.finrank_pos hLB'_dvd)
  have hLA'_deg : Module.finrank A' L = 2 := by
    have h1 := Module.finrank_mul_finrank F B' L
    have h2 := Module.finrank_mul_finrank F A' L
    rw [hB'_deg, hLB'_deg] at h1; rw [hA'_deg] at h2
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith)
  have hresB_bij : Function.Bijective resB :=
    (Nat.bijective_iff_injective_and_card resB).mpr ⟨hresB_inj, by
      rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, hLA'_deg, hB'_deg]⟩
  exact ⟨hresA_inj, hresB_bij, hLB'_deg⟩

private lemma unramified_of_algHom_le_hilbertClassField
    {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsAbelianGalois F E]
    (ι : E →ₐ[F] SeparableClosure F) (hle : ∀ y : E, ι y ∈ hilbertClassField F) :
    ∀ v : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 F) v.asIdeal :=
  ((fieldRange_le_hilbertClassField_iff ι).mp (by rintro _ ⟨y, rfl⟩; exact hle y)).1

private lemma compositum_unramified_of_left
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] (A' B' : IntermediateField F L)
    [NumberField A'] [NumberField B'] [IsGalois F A']
    (hresA_inj : Function.Injective
      ((AlgEquiv.restrictNormalHom A').comp (AlgEquiv.restrictScalarsHom F) :
        Gal(L/B') →* Gal(A'/F)))
    (hA'_unram : ∀ v : HeightOneSpectrum (𝓞 A'), Algebra.IsUnramifiedAt (𝓞 F) v.asIdeal) :
    ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.ramificationIdx (𝓞 B') = 1 := by
  have : IsGalois B' L := IsGalois.tower_top_of_isGalois F B' L
  let resA : Gal(L/B') →* Gal(A'/F) :=
    (AlgEquiv.restrictNormalHom A').comp (AlgEquiv.restrictScalarsHom F)
  intro w
  have : w.asIdeal.IsMaximal := w.isMaximal
  have hP_unram : Algebra.IsUnramifiedAt (𝓞 B') w.asIdeal := by
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(L/B'))]
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    let Q : Ideal (𝓞 A') := w.asIdeal.under (𝓞 A')
    have hQ_ne_bot : Q ≠ ⊥ := Ideal.under_ne_bot _ w.ne_bot
    let v : HeightOneSpectrum (𝓞 A') := ⟨Q, inferInstance, hQ_ne_bot⟩
    have : v.asIdeal.IsMaximal := v.isMaximal
    have hv_inertia : v.asIdeal.inertia Gal(A'/F) = ⊥ :=
      (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal v.asIdeal).mp (hA'_unram v)
    have hres_mem : resA g ∈ v.asIdeal.inertia Gal(A'/F) := by
      rw [Ideal.mem_inertia]
      intro y
      change algebraMap (𝓞 A') (𝓞 L) (resA g • y - y) ∈ w.asIdeal
      have hsmul : algebraMap (𝓞 A') (𝓞 L) (resA g • y) =
          g • algebraMap (𝓞 A') (𝓞 L) y := by
        apply RingOfIntegers.coe_injective
        change ((resA g (y : A') : A') : L) = g ((y : A') : L)
        exact AlgEquiv.restrictNormal_commutes (g.restrictScalars F) A' (y : A')
      rw [map_sub, hsmul]
      exact (Ideal.mem_inertia.mp hg) (algebraMap (𝓞 A') (𝓞 L) y)
    rw [hv_inertia, Subgroup.mem_bot] at hres_mem
    exact hresA_inj (hres_mem.trans (map_one resA).symm)
  exact ((Ideal.isUnramifiedAt_iff_ramificationIdx_eq_one_and_isSeparable_residueField
    (R := 𝓞 B') w.asIdeal).mp hP_unram).1

private lemma fixedField_conj_action {F H : Type} [Field F] [Field H] [CharZero F] [CharZero H]
    [Algebra F H] [IsAbelianGalois F H]
    (τ : Gal(F/ℚ)) (τH : H ≃ₐ[ℚ] H)
    (hτH : ∀ r : F, τH (algebraMap F H r) = algebraMap F H (τ r))
    (N : Subgroup Gal(H/F)) (ek : ℕ)
    (hconj_N : ∀ g ∈ N, conjAut τ τH hτH g ∈ N)
    (hconj_N_inv : ∀ g ∈ N, conjAut τ.symm τH.symm (fun r ↦ τH.injective (by
      rw [AlgEquiv.apply_symm_apply, hτH, AlgEquiv.apply_symm_apply])) g ∈ N)
    (heig : ∀ hH : Gal(H/F), conjAut τ τH hτH hH * (hH ^ ek)⁻¹ ∈ N) :
    let Lp_sub : IntermediateField F H := IntermediateField.fixedField N
    (∀ x : H, x ∈ Lp_sub → τH x ∈ Lp_sub) ∧
    ∃ (h2 : ∀ x : H, x ∈ Lp_sub → τH.symm x ∈ Lp_sub),
      ∀ (gSub : Gal(Lp_sub/F)) (y : Lp_sub),
        τH (gSub ⟨τH.symm y.1, h2 y.1 y.2⟩).1 = ((gSub ^ ek) y).1 := by
  intro Lp_sub
  have h1 : ∀ x : H, x ∈ Lp_sub → τH x ∈ Lp_sub := fun x hx ↦ by
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    intro g hg; have hfix := hx _ (hconj_N_inv g hg)
    rw [conjAut_apply] at hfix; simpa using congrArg τH hfix
  have h2 : ∀ x : H, x ∈ Lp_sub → τH.symm x ∈ Lp_sub := fun x hx ↦ by
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    intro g hg; have hfix := hx _ (hconj_N g hg)
    rw [conjAut_apply] at hfix; simpa using congrArg τH.symm hfix
  refine ⟨h1, h2, fun gSub y ↦ ?_⟩
  obtain ⟨hH, hhH⟩ := AlgEquiv.restrictNormalHom_surjective H gSub
  have hfix := (IntermediateField.mem_fixedField_iff N _).mp y.2 _ (heig hH)
  rw [IsMulCommutative.is_comm.comm] at hfix
  have h3 := congrArg (hH ^ ek) hfix
  change (hH ^ ek) ((hH ^ ek)⁻¹ (conjAut τ τH hτH hH y.1)) = (hH ^ ek) y.1 at h3
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, conjAut_apply] at h3
  have hl : hH (τH.symm y.1) = (gSub ⟨τH.symm y.1, h2 y.1 y.2⟩).1 := by
    rw [← hhH]
    exact (AlgEquiv.restrictNormal_commutes hH Lp_sub ⟨τH.symm y.1, h2 y.1 y.2⟩).symm
  have hr : (hH ^ ek) y.1 = ((gSub ^ ek) y).1 := by
    have hpow : AlgEquiv.restrictNormalHom Lp_sub (hH ^ ek) = gSub ^ ek := by rw [map_pow, hhH]
    rw [← hpow]
    exact (AlgEquiv.restrictNormal_commutes (hH ^ ek) Lp_sub y).symm
  rw [hl, hr] at h3; exact h3

private lemma hilbert_fixedField_conj_action
    {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] {k : ℕ}
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Algebra F (CyclotomicField p ℚ)] [Normal ℚ F]
    (M : Subgroup (ClassGroup (𝓞 F)))
    (hM_equiv : ∀ (σ : Gal(CyclotomicField p ℚ/ℚ)) (c : ClassGroup (𝓞 F)),
      QuotientGroup.mk' M
          (RingEquiv.classGroupEquiv (AlgEquiv.restrictNormalHom F σ).toRingEquiv c) =
        (QuotientGroup.mk' M c) ^
          (((galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p) ^ k).val))
    (σ : Gal(CyclotomicField p ℚ/ℚ)) :
    let H := hilbertClassField F
    let N : Subgroup Gal(H/F) := M.map (hilbertClassArtinEquiv F).toMonoidHom
    let Lp_sub : IntermediateField F H := IntermediateField.fixedField N
    let τH : H ≃ₐ[ℚ] H := hilbertClassFieldLift (AlgEquiv.restrictNormalHom F σ)
    let ek : ℕ := ((galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p) ^ k).val
    (∀ x : H, x ∈ Lp_sub → τH x ∈ Lp_sub) ∧
    ∃ (h2 : ∀ x : H, x ∈ Lp_sub → τH.symm x ∈ Lp_sub),
      ∀ (gSub : Gal(Lp_sub/F)) (y : Lp_sub),
        ((τH (gSub ⟨τH.symm y.1, h2 y.1 y.2⟩).1 : H) : SeparableClosure F) =
          (((gSub ^ ek) y).1 : SeparableClosure F) := by
  let K := CyclotomicField p ℚ
  let H := hilbertClassField F
  let artinH : ClassGroup (𝓞 F) ≃* Gal(H/F) := hilbertClassArtinEquiv F
  let N : Subgroup Gal(H/F) := M.map artinH.toMonoidHom
  let τ : Gal(F/ℚ) := AlgEquiv.restrictNormalHom F σ
  let τH : H ≃ₐ[ℚ] H := hilbertClassFieldLift τ
  have hτH : ∀ r : F, τH (algebraMap F H r) = algebraMap F H (τ r) :=
    hilbertClassFieldLift_algebraMap τ
  have hartin_eq (c : ClassGroup (𝓞 F)) :
      artinH c = unramArtinMap (isAdmissibleModulus_rayClassField (Modulus.one F)) c := by
    obtain ⟨r, rfl⟩ := oneEquivClassGroup.surjective c
    rw [unramArtinMap_oneEquivClassGroup]
    exact (hilbertClassArtinEquiv_oneEquivClassGroup r).trans (rayClassArtinEquiv_apply _ r)
  have hτH_artin (c : ClassGroup (𝓞 F)) :
      artinH (RingEquiv.classGroupEquiv τ.toRingEquiv c) = conjAut τ τH hτH (artinH c) := by
    rw [hartin_eq, hartin_eq]; exact unramArtinMap_gal_equivariant _ τ τH hτH c
  have hM_pres (σ' : Gal(K/ℚ)) (c : ClassGroup (𝓞 F)) (hc : c ∈ M) :
      RingEquiv.classGroupEquiv (AlgEquiv.restrictNormalHom F σ').toRingEquiv c ∈ M := by
    rw [← QuotientGroup.eq_one_iff] at hc ⊢
    change QuotientGroup.mk' M
      (RingEquiv.classGroupEquiv (AlgEquiv.restrictNormalHom F σ').toRingEquiv c) = 1
    rw [hM_equiv σ' c, show QuotientGroup.mk' M c = 1 from hc, one_pow]
  have hconj_N (g : Gal(H/F)) (hg : g ∈ N) : conjAut τ τH hτH g ∈ N := by
    rcases hg with ⟨c, hc, rfl⟩
    exact ⟨RingEquiv.classGroupEquiv τ.toRingEquiv c, hM_pres σ c hc, hτH_artin c⟩
  have hconj_N_inv (g : Gal(H/F)) (hg : g ∈ N) :
      conjAut τ.symm τH.symm (fun r ↦ τH.injective (by
        rw [AlgEquiv.apply_symm_apply, hτH, AlgEquiv.apply_symm_apply])) g ∈ N := by
    have hτ_symm : AlgEquiv.restrictNormalHom F σ⁻¹ = τ.symm := by rw [map_inv]; rfl
    have h1 : RingEquiv.classGroupEquiv τ.symm.toRingEquiv (artinH.symm g) ∈ M := by
      rw [← hτ_symm]
      exact hM_pres σ⁻¹ (artinH.symm g) (by rcases hg with ⟨c, hc, rfl⟩; simpa using hc)
    refine ⟨RingEquiv.classGroupEquiv τ.symm.toRingEquiv (artinH.symm g), h1, ?_⟩
    have h2 := hτH_artin (RingEquiv.classGroupEquiv τ.symm.toRingEquiv (artinH.symm g))
    rw [← MulEquiv.trans_apply τ.symm.toRingEquiv.classGroupEquiv,
      ← RingEquiv.classGroupEquiv_trans,
      show τ.symm.toRingEquiv.trans τ.toRingEquiv = RingEquiv.refl F from
        RingEquiv.ext fun r ↦ τ.apply_symm_apply r,
      RingEquiv.classGroupEquiv_refl, MulEquiv.refl_apply, MulEquiv.apply_symm_apply] at h2
    ext y
    have h3 := congrArg (fun f : Gal(H/F) ↦ τH.symm (f (τH y))) h2
    simpa [conjAut_apply] using h3.symm
  let ek : ℕ := ((galEquivZMod p K σ : ZMod p) ^ k).val
  have heig (hH : Gal(H/F)) : conjAut τ τH hτH hH * (hH ^ ek)⁻¹ ∈ N := by
    let c := artinH.symm hH
    have hq :
        QuotientGroup.mk' M (RingEquiv.classGroupEquiv τ.toRingEquiv c * (c ^ ek)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, hM_equiv σ c, mul_inv_cancel]
    refine ⟨_, (QuotientGroup.eq_one_iff _).mp hq, ?_⟩
    rw [map_mul, map_inv, map_pow, MulEquiv.coe_toMonoidHom, hτH_artin c, artinH.apply_symm_apply]
  obtain ⟨h1, h2, hact⟩ := fixedField_conj_action τ τH hτH N ek hconj_N hconj_N_inv heig
  exact ⟨h1, h2, fun gSub y ↦ congrArg Subtype.val (hact gSub y)⟩

private lemma compositum_sigma_lift {F L : Type} [Field F] [Field L] [CharZero F] [CharZero L]
    [Algebra F L]
    (A' B' : IntermediateField F L) [IsGalois F A'] [IsGalois F B']
    (hresA_inj : Function.Injective
      ((AlgEquiv.restrictNormalHom A').comp (AlgEquiv.restrictScalarsHom F) :
        Gal(L/B') →* Gal(A'/F)))
    (hresB_bij : Function.Bijective
      ((AlgEquiv.restrictNormalHom B').comp (AlgEquiv.restrictScalarsHom F) :
        Gal(L/A') →* Gal(B'/F)))
    (τ : Gal(F/ℚ)) (σB' : B' ≃ₐ[ℚ] B')
    (hσB'_F : ∀ r : F, σB' (algebraMap F B' r) = algebraMap F B' (τ r))
    (ρL : L ≃ₐ[ℚ] L) (hρL_F : ∀ r : F, ρL (algebraMap F L r) = algebraMap F L (τ r))
    (hρL_A : ∀ y : A', ρL y.1 ∈ A') (hρL_symm_A : ∀ y : A', ρL.symm y.1 ∈ A')
    (hρL_B : ∀ x : B', ρL x.1 ∈ B') (hρL_symm_B : ∀ x : B', ρL.symm x.1 ∈ B') (ek : ℕ)
    (hconj_A : ∀ (gA : Gal(A'/F)) (y : A'),
      ρL (gA ⟨ρL.symm y.1, hρL_symm_A y⟩).1 = ((gA ^ ek) y).1) :
    ∃ σL : L ≃ₐ[ℚ] L,
      (∀ x : B', σL (algebraMap B' L x) = algebraMap B' L (σB' x)) ∧
      ∀ (hσ : ∀ x : B', σL (algebraMap B' L x) = algebraMap B' L (σB' x)) (g : Gal(L/B')),
        conjAut σB' σL hσ g = g ^ ek := by
  let resA : Gal(L/B') →* Gal(A'/F) :=
    (AlgEquiv.restrictNormalHom A').comp (AlgEquiv.restrictScalarsHom F)
  let resB : Gal(L/A') →* Gal(B'/F) :=
    (AlgEquiv.restrictNormalHom B').comp (AlgEquiv.restrictScalarsHom F)
  let resBEquiv : Gal(L/A') ≃* Gal(B'/F) := MulEquiv.ofBijective resB hresB_bij
  let ρB' : B' ≃ₐ[ℚ] B' :=
    { toFun := fun x ↦ ⟨ρL x.1, hρL_B x⟩
      invFun := fun x ↦ ⟨ρL.symm x.1, hρL_symm_B x⟩
      left_inv := fun x ↦ Subtype.ext (ρL.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (ρL.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ρL x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add ρL x.1 y.1)
      commutes' := fun q ↦ Subtype.ext (ρL.commutes q) }
  have hρB'_F (r : F) : ρB' (algebraMap F B' r) = algebraMap F B' (τ r) := Subtype.ext (hρL_F r)
  let gB' : Gal(B'/F) :=
    { toRingEquiv := (ρB'.symm.trans σB').toRingEquiv
      commutes' := fun r ↦ by
        change σB' (ρB'.symm (algebraMap F B' r)) = algebraMap F B' r
        have h1 : ρB'.symm (algebraMap F B' r) = algebraMap F B' (τ.symm r) :=
          ρB'.injective (by rw [AlgEquiv.apply_symm_apply, hρB'_F, AlgEquiv.apply_symm_apply])
        rw [h1, hσB'_F, AlgEquiv.apply_symm_apply] }
  let gL : Gal(L/A') := resBEquiv.symm gB'
  let σL : L ≃ₐ[ℚ] L := ρL.trans (gL.restrictScalars ℚ)
  have hσL_B' (x : B') : σL (algebraMap B' L x) = algebraMap B' L (σB' x) := by
    change gL (ρL x.1) = (σB' x).1
    have h1 : gL (ρB' x).1 = (gB' (ρB' x)).1 := by
      have h2 := AlgEquiv.restrictNormal_commutes (gL.restrictScalars F) B' (ρB' x)
      change ((resB gL (ρB' x) : B') : L) = gL (ρB' x).1 at h2
      have hres : resB gL = gB' := resBEquiv.apply_symm_apply gB'
      rw [hres] at h2; exact h2.symm
    simpa [gB', ρB'] using h1
  refine ⟨σL, hσL_B', fun hσ g ↦ ?_⟩
  apply hresA_inj; ext y
  have hσL_A' (z : A') : σL z.1 = ρL z.1 := gL.commutes ⟨ρL z.1, hρL_A z⟩
  have hσL_symm_A' (z : A') : σL.symm z.1 = ρL.symm z.1 :=
    congrArg ρL.symm (gL.symm.commutes z)
  have h1 : ((resA (conjAut σB' σL hσ g) y : A') : L) = σL (g (σL.symm y.1)) :=
    (AlgEquiv.restrictNormal_commutes ((conjAut σB' σL hσ g).restrictScalars F) A' y).trans
      (conjAut_apply σB' σL hσ g y.1)
  have h2 : ((resA (g ^ ek) y : A') : L) = (((resA g) ^ ek) y : A') := by rw [map_pow]
  rw [h1, h2, hσL_symm_A']
  let y' : A' := ⟨ρL.symm y.1, hρL_symm_A y⟩
  have hg_y' : g y'.1 = (resA g y').1 :=
    (AlgEquiv.restrictNormal_commutes (g.restrictScalars F) A' y').symm
  change σL (g y'.1) = _
  rw [hg_y', hσL_A' (resA g y')]
  exact hconj_A (resA g) y

private lemma sup_ringEquiv_pres {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E]
    [Algebra F E] (A B : IntermediateField F E) (τ : Gal(F/ℚ)) (ρ : E ≃+* E)
    (hρ_F : ∀ r : F, ρ (algebraMap F E r) = algebraMap F E (τ r))
    (hρ_symm_F : ∀ r : F, ρ.symm (algebraMap F E r) = algebraMap F E (τ.symm r))
    (hρ_A : ∀ x ∈ A, ρ x ∈ A) (hρ_symm_A : ∀ x ∈ A, ρ.symm x ∈ A)
    (hρ_B : ∀ x ∈ B, ρ x ∈ B) (hρ_symm_B : ∀ x ∈ B, ρ.symm x ∈ B) :
    let L := ↥(A ⊔ B)
    let A' : IntermediateField F L := A.restrict le_sup_left
    let B' : IntermediateField F L := B.restrict le_sup_right
    ∃ ρL : L ≃ₐ[ℚ] L,
      (∀ x : L, (ρL x).1 = ρ x.1) ∧ (∀ x : L, (ρL.symm x).1 = ρ.symm x.1) ∧
      (∀ r : F, ρL (algebraMap F L r) = algebraMap F L (τ r)) ∧
      (∀ y : A', ρL y.1 ∈ A') ∧ (∀ y : A', ρL.symm y.1 ∈ A') ∧
      (∀ x : B', ρL x.1 ∈ B') ∧ (∀ x : B', ρL.symm x.1 ∈ B') := by
  intro L A' B'
  have hgen (e : E ≃+* E) (he_F : ∀ r : F, ∃ r' : F, e (algebraMap F E r) = algebraMap F E r')
      (he_A : ∀ x ∈ A, e x ∈ A) (he_B : ∀ x ∈ B, e x ∈ B) (x : E) (hx : x ∈ A ⊔ B) :
      e x ∈ A ⊔ B := by
    let S : IntermediateField F E :=
      ((A ⊔ B).toSubfield.comap e.toRingHom).toIntermediateField (fun r ↦ by
        obtain ⟨r', hr'⟩ := he_F r
        rw [Subfield.mem_comap, IntermediateField.mem_toSubfield,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hr']
        exact (A ⊔ B).algebraMap_mem r')
    have hAB : A ⊔ B ≤ S := sup_le
      (fun y hy ↦ by
        rw [← IntermediateField.mem_toSubfield, Subfield.toIntermediateField_toSubfield,
          Subfield.mem_comap, IntermediateField.mem_toSubfield,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        exact (le_sup_left : A ≤ A ⊔ B) (he_A y hy))
      (fun y hy ↦ by
        rw [← IntermediateField.mem_toSubfield, Subfield.toIntermediateField_toSubfield,
          Subfield.mem_comap, IntermediateField.mem_toSubfield,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        exact (le_sup_right : B ≤ A ⊔ B) (he_B y hy))
    have hxS := hAB hx
    rw [← IntermediateField.mem_toSubfield, Subfield.toIntermediateField_toSubfield,
      Subfield.mem_comap, IntermediateField.mem_toSubfield,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hxS
    exact hxS
  have hρ_L (x : E) (hx : x ∈ A ⊔ B) : ρ x ∈ A ⊔ B :=
    hgen ρ (fun r ↦ ⟨τ r, hρ_F r⟩) hρ_A hρ_B x hx
  have hρ_symm_L (x : E) (hx : x ∈ A ⊔ B) : ρ.symm x ∈ A ⊔ B :=
    hgen ρ.symm (fun r ↦ ⟨τ.symm r, hρ_symm_F r⟩) hρ_symm_A hρ_symm_B x hx
  let ρL : L ≃ₐ[ℚ] L :=
    { toFun := fun x ↦ ⟨ρ x.1, hρ_L x.1 x.2⟩
      invFun := fun x ↦ ⟨ρ.symm x.1, hρ_symm_L x.1 x.2⟩
      left_inv := fun x ↦ Subtype.ext (ρ.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (ρ.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ρ x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add ρ x.1 y.1)
      commutes' := fun q ↦ Subtype.ext <| RingHom.map_rat_algebraMap ρ.toRingHom q }
  exact ⟨ρL, fun _ ↦ rfl, fun _ ↦ rfl, fun r ↦ Subtype.ext (hρ_F r),
    fun y ↦ (IntermediateField.mem_restrict le_sup_left _).mpr
      (hρ_A y.1.1 ((IntermediateField.mem_restrict le_sup_left _).mp y.2)),
    fun y ↦ (IntermediateField.mem_restrict le_sup_left _).mpr
      (hρ_symm_A y.1.1 ((IntermediateField.mem_restrict le_sup_left _).mp y.2)),
    fun x ↦ (IntermediateField.mem_restrict le_sup_right _).mpr
      (hρ_B x.1.1 ((IntermediateField.mem_restrict le_sup_right _).mp x.2)),
    fun x ↦ (IntermediateField.mem_restrict le_sup_right _).mpr
      (hρ_symm_B x.1.1 ((IntermediateField.mem_restrict le_sup_right _).mp x.2))⟩

private lemma transfer_conj_A {F E L : Type} [Field F] [Field E] [Field L]
    [CharZero L] [Algebra F L]
    (A' : IntermediateField F L) (A0 : Type) [Field A0] [Algebra F A0]
    (eA : A0 ≃ₐ[F] A') (valA0 : A0 → E) (valL : L → E) (hvalL_inj : Function.Injective valL)
    (hval_eq : ∀ w : A0, valL (eA w).1 = valA0 w)
    (ρ : E ≃+* E) (ρL : L ≃ₐ[ℚ] L)
    (hρL_val : ∀ x : L, valL (ρL x) = ρ (valL x))
    (hρL_symm_val : ∀ x : L, valL (ρL.symm x) = ρ.symm (valL x))
    (hρL_symm_A : ∀ y : A', ρL.symm y.1 ∈ A') (ek : ℕ)
    (τA0_symm : A0 → A0) (hτ_val : ∀ y0 : A0, ρ (valA0 (τA0_symm y0)) = valA0 y0)
    (hconj0 : ∀ (gSub : Gal(A0/F)) (y0 : A0),
      ρ (valA0 (gSub (τA0_symm y0))) = valA0 ((gSub ^ ek) y0)) :
    ∀ (gA : Gal(A'/F)) (y : A'),
      ρL (gA ⟨ρL.symm y.1, hρL_symm_A y⟩).1 = ((gA ^ ek) y).1 := by
  intro gA y
  obtain ⟨y0, rfl⟩ := eA.surjective y
  let gSub : Gal(A0/F) := (AlgEquiv.autCongr eA).symm gA
  have hy0' : (⟨ρL.symm (eA y0).1, hρL_symm_A (eA y0)⟩ : A') = eA (τA0_symm y0) := by
    apply Subtype.val_injective; apply hvalL_inj; apply ρ.injective
    rw [hρL_symm_val, ρ.apply_symm_apply, hval_eq, hval_eq, hτ_val]
  have hga_sub (w0 : A0) : valL (gA (eA w0)).1 = valA0 (gSub w0) := by
    have h1 : gA (eA w0) = eA (gSub w0) := by
      simp [gSub, AlgEquiv.autCongr_symm, AlgEquiv.autCongr_apply]
    rw [h1, hval_eq]
  have hga_pow : valL ((gA ^ ek) (eA y0)).1 = valA0 ((gSub ^ ek) y0) := by
    have h1 : (gA ^ ek) (eA y0) = eA ((gSub ^ ek) y0) := by
      rw [(map_pow (AlgEquiv.autCongr eA).symm gA ek).symm]
      simp [AlgEquiv.autCongr_symm, AlgEquiv.autCongr_apply]
    rw [h1, hval_eq]
  apply hvalL_inj
  rw [hρL_val, hy0', hga_sub, hga_pow, hconj0 gSub y0]

private lemma cyclotomic_emb_pres {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    {F E : Type} [Field F] [Field E] [Algebra ℚ F] [Algebra F E]
    [Algebra F (CyclotomicField p ℚ)]
    (ιK : CyclotomicField p ℚ →ₐ[F] E) (e : E ≃+* E)
    (he_F : ∀ r : F, ∃ r' : F, e (algebraMap F E r) = algebraMap F E r') :
    ∀ x ∈ ιK.fieldRange, e x ∈ ιK.fieldRange := by
  let K := CyclotomicField p ℚ
  let ζ := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  have hadj : IntermediateField.adjoin F ({ιK ζ} : Set E) = ιK.fieldRange := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact ⟨ζ, rfl⟩
    · rintro _ ⟨y, rfl⟩
      have hy : y ∈ Algebra.adjoin ℚ ({ζ} : Set K) := by
        rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]; trivial
      refine Algebra.adjoin_induction (hx := hy) ?_ ?_ ?_ ?_
      · rintro _ rfl; exact IntermediateField.subset_adjoin F {ιK ζ} rfl
      · intro q; change ιK (algebraMap ℚ K q) ∈ _
        rw [IsScalarTower.algebraMap_apply ℚ F K q, ιK.commutes]
        exact (IntermediateField.adjoin F {ιK ζ}).algebraMap_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
      · intro a b _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
  have hprim : IsPrimitiveRoot (ιK ζ) p := hζ.map_of_injective ιK.injective
  obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one
    (by rw [← map_pow, hprim.pow_eq_one, map_one] : (e (ιK ζ)) ^ p = 1)
  let S : IntermediateField F E :=
    (ιK.fieldRange.toSubfield.comap e.toRingHom).toIntermediateField (fun r ↦ by
      obtain ⟨r', hr'⟩ := he_F r
      rw [Subfield.mem_comap, IntermediateField.mem_toSubfield,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hr']
      exact ιK.fieldRange.algebraMap_mem r')
  have h1 : IntermediateField.adjoin F ({ιK ζ} : Set E) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]; rintro _ rfl
    rw [SetLike.mem_coe, ← IntermediateField.mem_toSubfield,
      Subfield.toIntermediateField_toSubfield,
      Subfield.mem_comap, IntermediateField.mem_toSubfield,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← hj]
    exact pow_mem (show ιK ζ ∈ ιK.fieldRange from ⟨ζ, rfl⟩) j
  rw [hadj] at h1
  intro x hx
  have hxS := h1 hx
  rw [← IntermediateField.mem_toSubfield, Subfield.toIntermediateField_toSubfield,
    Subfield.mem_comap, IntermediateField.mem_toSubfield,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hxS
  exact hxS

private lemma exists_unramified_lift_of_fields {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp5 : 5 ≤ p) {k : ℕ}
    {F E A0 : Type} [Field F] [NumberField F] [Normal ℚ F]
    [Field E] [CharZero E] [Algebra F E] [Field A0] [Algebra F A0]
    [Algebra F (CyclotomicField p ℚ)]
    (A B : IntermediateField F E) [FiniteDimensional F A] [FiniteDimensional F B]
    [IsAbelianGalois F A] [IsAbelianGalois F B]
    (hA_deg : Module.finrank F A = p) (hB_deg : Module.finrank F B = 2)
    (eA0 : A0 ≃ₐ[F] A) (valA0 : A0 → E) (hvalA0 : ∀ w : A0, (eA0 w).1 = valA0 w)
    (eK : CyclotomicField p ℚ ≃ₐ[F] B)
    (hA_unram : ∀ (A' : IntermediateField F ↥(A ⊔ B)),
      A' = A.restrict (le_sup_left : A ≤ A ⊔ B) →
      ∀ [NumberField A'] (v : HeightOneSpectrum (𝓞 A')),
        Algebra.IsUnramifiedAt (𝓞 F) v.asIdeal)
    (hlift : ∀ σ : Gal(CyclotomicField p ℚ/ℚ),
      let τ : Gal(F/ℚ) := AlgEquiv.restrictNormalHom F σ
      let ek : ℕ := ((galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p) ^ k).val
      ∃ (ρ : E ≃+* E) (τA0_symm : A0 → A0),
        (∀ r : F, ρ (algebraMap F E r) = algebraMap F E (τ r)) ∧
        (∀ r : F, ρ.symm (algebraMap F E r) = algebraMap F E (τ.symm r)) ∧
        (∀ x ∈ A, ρ x ∈ A) ∧ (∀ x ∈ A, ρ.symm x ∈ A) ∧
        (∀ x ∈ B, ρ x ∈ B) ∧ (∀ x ∈ B, ρ.symm x ∈ B) ∧
        (∀ y0 : A0, ρ (valA0 (τA0_symm y0)) = valA0 y0) ∧
        (∀ (gSub : Gal(A0/F)) (y0 : A0),
          ρ (valA0 (gSub (τA0_symm y0))) = valA0 ((gSub ^ ek) y0))) :
    ∃ (K' L : Type) (_ : Field K') (_ : NumberField K') (_ : Field L) (_ : NumberField L)
      (_ : Algebra K' L) (_ : IsGalois K' L) (eK' : CyclotomicField p ℚ ≃ₐ[ℚ] K'),
      Module.finrank K' L = p ∧
      (∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.ramificationIdx (𝓞 K') = 1) ∧
      ∀ σ : Gal(CyclotomicField p ℚ/ℚ),
        let σK' : K' ≃ₐ[ℚ] K' := eK'.symm.trans (σ.trans eK')
        ∃ σL : L ≃ₐ[ℚ] L,
          (∀ x : K', σL (algebraMap K' L x) = algebraMap K' L (σK' x)) ∧
          ∀ (hσ : ∀ x : K', σL (algebraMap K' L x) = algebraMap K' L (σK' x))
            (g : Gal(L/K')),
            conjAut σK' σL hσ g =
              g ^ (((galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p) ^ k).val) := by
  let L := ↥(A ⊔ B)
  have : IsAbelianGalois F L := IsAbelianGalois.sup A B
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_sup A B
  let A' : IntermediateField F L := A.restrict (le_sup_left : A ≤ A ⊔ B)
  let B' : IntermediateField F L := B.restrict (le_sup_right : B ≤ A ⊔ B)
  let eA' : A ≃ₐ[F] A' := IntermediateField.restrictAlgEquiv (le_sup_left : A ≤ A ⊔ B)
  let eB' : B ≃ₐ[F] B' := IntermediateField.restrictAlgEquiv (le_sup_right : B ≤ A ⊔ B)
  let eK'F : CyclotomicField p ℚ ≃ₐ[F] B' := eK.trans eB'
  have hA'_deg : Module.finrank F A' = p := by rw [← eA'.toLinearEquiv.finrank_eq, hA_deg]
  have hB'_deg : Module.finrank F B' = 2 := by rw [← eB'.toLinearEquiv.finrank_eq, hB_deg]
  have : IsGalois F A' := IsGalois.of_algEquiv eA'
  have : IsGalois F B' := IsGalois.of_algEquiv eB'
  have : NumberField L := NumberField.of_module_finite F L
  have : NumberField B' := NumberField.of_module_finite F B'
  have : NumberField A' := NumberField.of_module_finite F A'
  have : IsGalois B' L := IsGalois.tower_top_of_isGalois F B' L
  obtain ⟨hresA_inj, hresB_bij, hLB'_deg⟩ :=
    compositum_gal_props A' B' (restrict_sup_restrict_eq_top A B) hp5 hA'_deg hB'_deg
  have hL_unram : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.ramificationIdx (𝓞 B') = 1 :=
    compositum_unramified_of_left A' B' hresA_inj (hA_unram A' rfl)
  refine ⟨B', L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, eK'F.restrictScalars ℚ, hLB'_deg, hL_unram, ?_⟩
  intro σ σK'
  let τ : Gal(F/ℚ) := AlgEquiv.restrictNormalHom F σ
  obtain ⟨ρ, τA0_symm, hρ_F, hρ_symm_F, hρ_A, hρ_symm_A, hρ_B, hρ_symm_B, hτ_val, hconj0⟩ :=
    hlift σ
  have hσK'_F (r : F) : σK' (algebraMap F B' r) = algebraMap F B' (τ r) := by
    change eK'F (σ (eK'F.symm (algebraMap F B' r))) = algebraMap F B' (τ r)
    rw [AlgEquiv.commutes eK'F.symm, ← AlgEquiv.restrictNormal_commutes σ F r,
      AlgEquiv.commutes eK'F]; rfl
  obtain ⟨ρL, hρL_val, hρL_symm_val, hρL_F, hρL_A', hρL_symm_A', hρL_B', hρL_symm_B'⟩ :=
    sup_ringEquiv_pres A B τ ρ hρ_F hρ_symm_F hρ_A hρ_symm_A hρ_B hρ_symm_B
  let ek := (((galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p) ^ k).val)
  refine compositum_sigma_lift A' B' hresA_inj hresB_bij τ σK' hσK'_F ρL hρL_F
    hρL_A' hρL_symm_A' hρL_B' hρL_symm_B' ek ?_
  exact transfer_conj_A A' A0 (eA0.trans eA') valA0 Subtype.val Subtype.val_injective hvalA0 ρ ρL
    hρL_val hρL_symm_val hρL_symm_A' ek τA0_symm hτ_val hconj0

/-- Construct the unramified degree-`p` extension `L / K'` and lifts of `Gal(K/ℚ)` from an
equivariant index-`p` subgroup `M ≤ Cl(F)` for a totally real base `F` with `[K : F] = 2`. -/
theorem exists_unramified_lift_of_subgroup
    {p : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    (hp5 : 5 ≤ p) {k : ℕ}
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Algebra F (CyclotomicField p ℚ)]
    [IsAbelianGalois F (CyclotomicField p ℚ)] [Normal ℚ F]
    (hKF_deg : Module.finrank F (CyclotomicField p ℚ) = 2)
    (M : Subgroup (ClassGroup (𝓞 F))) (hM_index : M.index = p)
    (hM_equiv : ∀ (σ : Gal(CyclotomicField p ℚ/ℚ)) (c : ClassGroup (𝓞 F)),
      QuotientGroup.mk' M
          (RingEquiv.classGroupEquiv (AlgEquiv.restrictNormalHom F σ).toRingEquiv c) =
        (QuotientGroup.mk' M c) ^
          (((galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p) ^ k).val)) :
    ∃ (K' L : Type) (_ : Field K') (_ : NumberField K') (_ : Field L) (_ : NumberField L)
      (_ : Algebra K' L) (_ : IsGalois K' L) (eK' : CyclotomicField p ℚ ≃ₐ[ℚ] K'),
      Module.finrank K' L = p ∧
      (∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.ramificationIdx (𝓞 K') = 1) ∧
      ∀ σ : Gal(CyclotomicField p ℚ/ℚ),
        let σK' : K' ≃ₐ[ℚ] K' := eK'.symm.trans (σ.trans eK')
        ∃ σL : L ≃ₐ[ℚ] L,
          (∀ x : K', σL (algebraMap K' L x) = algebraMap K' L (σK' x)) ∧
          ∀ (hσ : ∀ x : K', σL (algebraMap K' L x) = algebraMap K' L (σK' x))
            (g : Gal(L/K')),
            conjAut σK' σL hσ g =
              g ^ (((galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p) ^ k).val) := by
  classical
  let K := CyclotomicField p ℚ
  let H := hilbertClassField F
  let artinH : ClassGroup (𝓞 F) ≃* Gal(H/F) := hilbertClassArtinEquiv F
  let N : Subgroup Gal(H/F) := M.map artinH.toMonoidHom
  have hN_index : N.index = p := by
    have h1 : N = M.comap artinH.symm.toMonoidHom := by
      ext g; simp only [N, Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
      exact ⟨by rintro ⟨c, hc, rfl⟩; simpa using hc,
        fun hg ↦ ⟨artinH.symm g, hg, by simp⟩⟩
    rw [h1, Subgroup.index_comap_of_surjective _ artinH.symm.surjective, hM_index]
  let Lp_sub : IntermediateField F H := IntermediateField.fixedField N
  let Lp : IntermediateField F (SeparableClosure F) := Lp_sub.map H.val
  have hLp_le_H : Lp ≤ H := by rintro x ⟨y, -, rfl⟩; exact y.2
  have hLp_sub_deg : Module.finrank F Lp_sub = p := by
    rw [← IsGalois.card_aut_eq_finrank,
      ← Nat.card_congr (IsGalois.normalAutEquivQuotient N).toEquiv, ← Subgroup.index, hN_index]
  let eLp_sub : Lp_sub ≃ₐ[F] Lp := Lp_sub.equivMap H.val
  have hLp_deg : Module.finrank F Lp = p := by
    rw [← eLp_sub.toLinearEquiv.finrank_eq, hLp_sub_deg]
  have : FiniteDimensional F Lp := Module.finite_of_finrank_pos (hLp_deg ▸ hp.out.pos)
  have : IsAbelianGalois F Lp := IsAbelianGalois.of_algHom (IntermediateField.inclusion hLp_le_H)
  let ιK : K →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let K_emb : IntermediateField F (SeparableClosure F) := ιK.fieldRange
  let eK_emb : K ≃ₐ[F] K_emb := ιK.equivFieldRange
  have hK_emb_deg : Module.finrank F K_emb = 2 := by
    rw [← eK_emb.toLinearEquiv.finrank_eq, hKF_deg]
  have : FiniteDimensional F K_emb := Module.finite_of_finrank_pos (by omega)
  have : IsAbelianGalois F K_emb := IsAbelianGalois.of_algHom eK_emb.symm.toAlgHom
  refine exists_unramified_lift_of_fields hp5 (k := k) Lp K_emb hLp_deg hK_emb_deg eLp_sub
    (fun w : Lp_sub ↦ (w.1 : SeparableClosure F)) (fun _ ↦ rfl) eK_emb ?_ ?_
  · rintro A' rfl _ v
    have : IsAbelianGalois F (Lp.restrict (le_sup_left : Lp ≤ Lp ⊔ K_emb)) :=
      IsAbelianGalois.of_algHom
        (IntermediateField.restrictAlgEquiv (le_sup_left : Lp ≤ Lp ⊔ K_emb)).symm.toAlgHom
    exact unramified_of_algHom_le_hilbertClassField
      (Lp.val.comp
        (IntermediateField.restrictAlgEquiv (le_sup_left : Lp ≤ Lp ⊔ K_emb)).symm.toAlgHom)
      (fun y ↦ hLp_le_H
        ((IntermediateField.restrictAlgEquiv (le_sup_left : Lp ≤ Lp ⊔ K_emb)).symm y).2) v
  · intro σ
    let τ : Gal(F/ℚ) := AlgEquiv.restrictNormalHom F σ
    let τH : H ≃ₐ[ℚ] H := hilbertClassFieldLift τ
    let ρ : SeparableClosure F ≃+* SeparableClosure F := τ.toRingEquiv.separableClosureCongr.symm
    obtain ⟨hτH_Lp_sub, hτH_symm_Lp_sub, hlift_conj⟩ :=
      hilbert_fixedField_conj_action (k := k) M hM_equiv σ
    have hρ_Lp (x : SeparableClosure F) (hx : x ∈ Lp) : ρ x ∈ Lp := by
      rcases hx with ⟨y, hy, rfl⟩
      exact ⟨τH y, hτH_Lp_sub y hy, (hilbertClassFieldLift_coe τ y).symm⟩
    have hρ_symm_Lp (x : SeparableClosure F) (hx : x ∈ Lp) : ρ.symm x ∈ Lp := by
      rcases hx with ⟨y, hy, rfl⟩
      refine ⟨τH.symm y, hτH_symm_Lp_sub y hy, ρ.injective ?_⟩
      rw [ρ.apply_symm_apply]
      change ρ (τH.symm y).1 = y.1
      rw [← hilbertClassFieldLift_coe τ (τH.symm y), AlgEquiv.apply_symm_apply]
    refine ⟨ρ, fun y0 ↦ ⟨τH.symm y0.1, hτH_symm_Lp_sub y0.1 y0.2⟩,
      fun r ↦ RingEquiv.separableClosureCongr_symm_algebraMap _ r,
      fun r ↦ RingEquiv.separableClosureCongr_algebraMap _ r,
      hρ_Lp, hρ_symm_Lp,
      cyclotomic_emb_pres ιK ρ fun r ↦
        ⟨τ r, RingEquiv.separableClosureCongr_symm_algebraMap _ r⟩,
      cyclotomic_emb_pres ιK ρ.symm fun r ↦
        ⟨τ.symm r, RingEquiv.separableClosureCongr_algebraMap _ r⟩,
      fun y0 ↦ by rw [← hilbertClassFieldLift_coe τ (τH.symm y0.1), AlgEquiv.apply_symm_apply],
      fun gSub y0 ↦ by rw [← hilbertClassFieldLift_coe τ _]; exact hlift_conj gSub y0⟩

end Iwasawa
