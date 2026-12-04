module

public import PaperLib.RingTheory.LocalRing.AdmissibleRing.Valuation

import PaperLib.RingTheory.Artinian.QuasiFrobenius
import PaperLib.RingTheory.Gorenstein.CanonicalModule
import PaperLib.RingTheory.Gorenstein.CanonicalModuleExistence
import Mathlib.RingTheory.Filtration
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite

/-!
# Canonical Fractional Ideals and Full Biduality in Admissible Local Rings

Let `R` be an admissible one-dimensional local ring (`IsLocalRing.IsAdmissibleRing R`). Building on
the branch discrete valuation rings and residue-field identifications of
`PaperLib.RingTheory.LocalRing.AdmissibleRing.Basic`, the extended/regular branch valuations of
`PaperLib.RingTheory.LocalRing.AdmissibleRing.Valuation`, zero-dimensional Matlis duality from
`PaperLib.RingTheory.Gorenstein.CanonicalModule` and
`PaperLib.RingTheory.Gorenstein.CanonicalModuleExistence`, and Jäger's socle-length-one
criterion from `PaperLib.RingTheory.Ideal.FractionalIdeal.Canonical`, this module proves:

1. **Unconditional existence of canonical fractional ideals**
   (`IsLocalRing.IsAdmissibleRing.exists_isCanonical`,
   `IsLocalRing.IsAdmissibleRing.exists_isCanonical_le_integralClosure`): every admissible local
   ring `R` admits a canonical fractional ideal `ω : FractionalIdeal R⁰ (FractionRing R)` with
   `ω ≤ integralClosureFractionalIdeal R`.
2. **Full biduality for arbitrary (not necessarily regular) fractional ideals**
   (`FractionalIdeal.IsCanonical.colonSubmodule_colonSubmodule_eq`): over any reduced Noetherian
   local ring `R` of Krull dimension `1` whose normalization `integralClosure R (FractionRing R)`
   is module-finite over `R` (in particular, over any admissible local ring `R` via
   `IsLocalRing.IsAdmissibleRing.colonSubmodule_colonSubmodule_eq`), every canonical fractional
   ideal `J` satisfies `(J :_Q (J :_Q I)) = I` for **every** fractional ideal
   `I : FractionalIdeal R⁰ (FractionRing R)`, including non-regular fractional ideals supported on
   proper subsets of `minimalPrimes R`.

Re-exporting `AdmissibleRing.Basic` and `AdmissibleRing.Valuation`, this file also serves as the
public entrypoint `PaperLib.RingTheory.LocalRing.AdmissibleRing`.

## Main declarations

- `IsLocalRing.IsAdmissibleRing.exists_isCanonical_le_integralClosure`,
  `IsLocalRing.IsAdmissibleRing.exists_isCanonical`: existence of canonical fractional ideals in
  admissible one-dimensional local rings.
- `FractionalIdeal.IsCanonical.colonSubmodule_colonSubmodule_eq`,
  `IsLocalRing.IsAdmissibleRing.colonSubmodule_colonSubmodule_eq`: full double-colon biduality
  `(J :_Q (J :_Q I)) = I` for arbitrary (regular or non-regular) fractional ideals `I`.
- `IsLocalRing.exists_not_isRegular_and_colonSubmodule_colonSubmodule_eq_powerSeries_rat`:
  concrete `[Nontrivial]` non-regular fractional ideal (`0`) witnessing full biduality.
-/

public section

open scoped nonZeroDivisors Pointwise

/-! ### 1. Artinian Matlis-dual self-duality over residually rational Artinian PIRs -/

section ArtinianMatlisSelfDuality

private noncomputable def matlisDualPiEquiv {A E ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] [AddCommGroup E] [Module A E] (B : ι → Type*) [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] :
    TauCeti.MatlisDual A E (∀ i, B i) ≃ₗ[∀ i, B i] ∀ i, TauCeti.MatlisDual A E (B i) where
  toFun φ i := (TauCeti.MatlisDual.equivLinearMap A E (B i)).symm
    ((TauCeti.MatlisDual.equivLinearMap A E (∀ j, B j) φ).comp (LinearMap.single A B i))
  invFun ψ := (TauCeti.MatlisDual.equivLinearMap A E (∀ j, B j)).symm
    (∑ i, (TauCeti.MatlisDual.equivLinearMap A E (B i) (ψ i)).comp (LinearMap.proj i))
  left_inv φ := TauCeti.MatlisDual.ext fun b ↦ by
    simp only [LinearEquiv.apply_symm_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [← map_sum]
    exact congrArg _ (funext fun i ↦ by simp [Finset.sum_apply])
  right_inv ψ := funext fun i ↦ TauCeti.MatlisDual.ext fun x ↦ by
    simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, LinearMap.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_add' φ₁ φ₂ := funext fun i ↦ TauCeti.MatlisDual.ext fun x ↦ by simp
  map_smul' b φ := funext fun i ↦ TauCeti.MatlisDual.ext fun x ↦ by
    change TauCeti.MatlisDual.equivLinearMap A E (B i)
        ((TauCeti.MatlisDual.equivLinearMap A E (B i)).symm _) x =
      TauCeti.MatlisDual.equivLinearMap A E (B i) (b i • _) x
    rw [LinearEquiv.apply_symm_apply, TauCeti.MatlisDual.smul_algebra_apply, LinearMap.comp_apply,
      LinearMap.single_apply, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
      LinearMap.single_apply, TauCeti.MatlisDual.smul_algebra_apply]
    refine congrArg _ (funext fun j ↦ ?_)
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]

private lemma isCanonicalModule_matlisDual_of_surjective_residueField
    {A E C : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [AddCommGroup E] [Module A E] (hE : Module.IsCanonicalModule A E)
    [CommRing C] [IsLocalRing C] [Algebra A C] [Module.Finite A C]
    [IsLocalHom (algebraMap A C)]
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap A C))) :
    Module.IsCanonicalModule C (TauCeti.MatlisDual A E C) := by
  have _ : Module.Finite A (TauCeti.MatlisDual A E C) := hE.finite_matlisDual (M := C)
  have hfinC : Module.Finite C (TauCeti.MatlisDual A E C) :=
    Module.Finite.of_restrictScalars_finite A C (TauCeti.MatlisDual A E C)
  have hbaerC : Module.Baer C (TauCeti.MatlisDual A E C) := hE.baer.matlisDual
  let mC_A : Submodule A C := (IsLocalRing.maximalIdeal C).restrictScalars A
  let M_C := Submodule.torsionBySet C (TauCeti.MatlisDual A E C) (IsLocalRing.maximalIdeal C)
  let M_CA : Submodule A (TauCeti.MatlisDual A E C) := M_C.restrictScalars A
  let eSocA : M_CA ≃ₗ[A] TauCeti.MatlisDual A E (C ⧸ mC_A) :=
    { toFun := fun φ ↦ (TauCeti.MatlisDual.equivLinearMap A E (C ⧸ mC_A)).symm
        (mC_A.liftQ (TauCeti.MatlisDual.equivLinearMap A E C φ.1) fun c hc ↦ by
          rw [LinearMap.mem_ker]
          have hc' : c ∈ IsLocalRing.maximalIdeal C := hc
          have h0 := (Submodule.mem_torsionBySet_iff _ _).mp φ.2 ⟨c, hc'⟩
          have hc1 : TauCeti.MatlisDual.equivLinearMap A E C (c • φ.1) 1 =
              TauCeti.MatlisDual.equivLinearMap A E C φ.1 c := by
            rw [TauCeti.MatlisDual.smul_algebra_apply, one_mul]
          rw [← hc1, h0, map_zero, LinearMap.zero_apply])
      invFun := fun ψ ↦
        ⟨(TauCeti.MatlisDual.equivLinearMap A E C).symm
          ((TauCeti.MatlisDual.equivLinearMap A E (C ⧸ mC_A) ψ).comp mC_A.mkQ), by
          change _ ∈ M_C
          rw [Submodule.mem_torsionBySet_iff]
          rintro ⟨m, hm⟩
          apply TauCeti.MatlisDual.ext; intro x
          rw [TauCeti.MatlisDual.smul_algebra_apply, LinearEquiv.apply_symm_apply, map_zero,
            LinearMap.zero_apply, LinearMap.comp_apply, Submodule.mkQ_apply]
          have hxm : x * m ∈ mC_A := (IsLocalRing.maximalIdeal C).mul_mem_left x hm
          rw [(Submodule.Quotient.mk_eq_zero mC_A).mpr hxm, map_zero]⟩
      left_inv := fun φ ↦ Subtype.ext <| TauCeti.MatlisDual.ext fun x ↦ by
        rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
          LinearEquiv.apply_symm_apply, Submodule.liftQ_apply]
      right_inv := fun ψ ↦ TauCeti.MatlisDual.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective mC_A q
        rw [LinearEquiv.apply_symm_apply, Submodule.liftQ_apply, LinearEquiv.apply_symm_apply,
          LinearMap.comp_apply, Submodule.mkQ_apply]
      map_add' := fun φ₁ φ₂ ↦ TauCeti.MatlisDual.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective mC_A q
        rw [map_add, LinearMap.add_apply, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          Submodule.liftQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply,
          Submodule.coe_add, map_add, LinearMap.add_apply]
      map_smul' := fun a φ ↦ TauCeti.MatlisDual.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective mC_A q
        rw [RingHom.id_apply, map_smul, LinearMap.smul_apply, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, Submodule.liftQ_apply, Submodule.liftQ_apply,
          SetLike.val_smul, map_smul, LinearMap.smul_apply] }
  let resLinA : C →ₗ[A] IsLocalRing.ResidueField C :=
    { toFun := IsLocalRing.residue C
      map_add' := map_add _
      map_smul' := fun a c ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, Algebra.smul_def]; rfl }
  let e_mCA : (C ⧸ mC_A) ≃ₗ[A] IsLocalRing.ResidueField C :=
    { toFun := Submodule.liftQ mC_A resLinA fun c hc ↦
        (IsLocalRing.residue_eq_zero_iff c).mpr (show c ∈ IsLocalRing.maximalIdeal C from hc)
      invFun := fun k ↦ Submodule.Quotient.mk (IsLocalRing.residue_surjective k).choose
      left_inv := fun q ↦ by
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective mC_A q
        have hc := (IsLocalRing.residue_surjective (IsLocalRing.residue C c)).choose_spec
        have hdiff : (IsLocalRing.residue_surjective (IsLocalRing.residue C c)).choose - c ∈
            IsLocalRing.maximalIdeal C :=
          (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, hc, sub_self])
        exact (Submodule.Quotient.eq mC_A).mpr hdiff
      right_inv := fun k ↦ (IsLocalRing.residue_surjective k).choose_spec
      map_add' := map_add _
      map_smul' := map_smul _ }
  have hbij_res : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap A C)) :=
    ⟨RingHom.injective _, hres⟩
  let e_resA : IsLocalRing.ResidueField A ≃ₗ[A] IsLocalRing.ResidueField C :=
    { toFun := IsLocalRing.ResidueField.map (algebraMap A C)
      invFun := (Equiv.ofBijective _ hbij_res).symm
      left_inv := (Equiv.ofBijective _ hbij_res).left_inv
      right_inv := (Equiv.ofBijective _ hbij_res).right_inv
      map_add' := map_add _
      map_smul' := fun a k ↦ by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective k
        rw [RingHom.id_apply]
        have har : a • IsLocalRing.residue A r = IsLocalRing.residue A (a * r) := by
          rw [Algebra.smul_def, map_mul]; rfl
        rw [har, IsLocalRing.ResidueField.map_residue, map_mul, map_mul,
          ← IsLocalRing.ResidueField.map_residue (algebraMap A C) r, Algebra.smul_def]
        rfl }
  let e_tot : IsLocalRing.ResidueField A ≃ₗ[A] (C ⧸ mC_A) := e_resA.trans e_mCA.symm
  have hlenA_MC : Module.length A M_C = 1 := by
    have : Module.Finite A (C ⧸ mC_A) := Module.Finite.equiv e_tot
    change Module.length A M_CA = 1
    rw [eSocA.length_eq, hE.length_matlisDual_eq, ← e_tot.length_eq,
      TauCeti.length_residueField_eq_one]
  have hnt : Nontrivial M_C := by
    rw [← Module.length_pos_iff (R := A), hlenA_MC]; exact zero_lt_one
  have hle_len : Module.length C M_C ≤ Module.length A M_C := by
    rw [Module.length_eq_height, Module.length_eq_height, Order.height_le_iff]
    intro l _
    let f : Submodule C M_C → Submodule A M_C := fun U ↦ U.restrictScalars A
    have hf : StrictMono (fun i ↦ f (l i)) :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        have hlt := l.strictMono i.castSucc_lt_succ
        obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.exists_of_lt hlt
        exact IsConcreteLE.lt_iff_le_and_exists.mpr ⟨hlt.le, x, hx1, hx2⟩
    exact Order.length_le_height (p := .mk l.length _ hf) le_top
  have hlenC_MC : Module.length C M_C = 1 :=
    le_antisymm (hle_len.trans hlenA_MC.le) (Order.one_le_iff_pos.mpr Module.length_pos)
  refine ⟨IsArtinianRing.of_finite A C, hfinC, hbaerC, ?_⟩
  rwa [Ideal.socle_eq_torsionBySet]

private lemma nonempty_linearEquiv_self_matlisDual_of_pir
    {A E B : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [AddCommGroup E] [Module A E] (hE : Module.IsCanonicalModule A E)
    [CommRing B] [IsArtinianRing B] [IsPrincipalIdealRing B] [Algebra A B] [Module.Finite A B]
    (hres : ∀ M : MaximalSpectrum B,
      Function.Surjective ((Ideal.Quotient.mk M.asIdeal).comp (algebraMap A B))) :
    Nonempty (B ≃ₗ[B] TauCeti.MatlisDual A E B) := by
  classical
  let _ : Fintype (MaximalSpectrum B) := Fintype.ofFinite (MaximalSpectrum B)
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := B)
  have hn1 : nilradical B ^ (n + 1) = ⊥ := by rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot]
  let eAlg : B ≃ₐ[A] ∀ M : MaximalSpectrum B, B ⧸ M.asIdeal ^ (n + 1) :=
    (((AlgEquiv.quotientBot A B).symm.trans
      (Ideal.quotientEquivAlgOfEq A hn1.symm)).trans
      ((IsArtinianRing.quotNilradicalPowEquivPi B (n + 1)).restrictScalars A))
  let C : MaximalSpectrum B → Type _ := fun M ↦ B ⧸ M.asIdeal ^ (n + 1)
  have hloc (M : MaximalSpectrum B) : IsLocalRing (C M) :=
    have : M.asIdeal.IsMaximal := M.isMaximal
    Ideal.isLocalRing_quotient_pow_of_isMaximal M.asIdeal (n + 1) (Nat.succ_ne_zero n)
  have hfin (M : MaximalSpectrum B) : Module.Finite A (C M) :=
    have : Module.Finite B (C M) := Module.Finite.of_surjective
      (Algebra.linearMap B (C M)) Ideal.Quotient.mk_surjective
    Module.Finite.trans B (C M)
  have hiso (M : MaximalSpectrum B) : Nonempty (C M ≃ₗ[C M] TauCeti.MatlisDual A E (C M)) := by
    let _ := hloc M
    have : IsPrincipalIdealRing (C M) :=
      IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have hQF : IsQuasiFrobeniusRing (C M) := IsQuasiFrobeniusRing.of_isPrincipalIdealRing (C M)
    have hGA : IsLocalRing.IsGorensteinArtin (C M) :=
      (IsLocalRing.isGorensteinArtin_iff_isQuasiFrobeniusRing (S := C M)).mpr hQF
    have hself : Module.IsCanonicalModule (C M) (C M) :=
      (IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin (C M)).mpr hGA
    have hmax_C : (IsLocalRing.maximalIdeal (C M)).comap
        (Ideal.Quotient.mk (M.asIdeal ^ (n + 1))) = M.asIdeal := by
      have : M.asIdeal.IsMaximal := M.isMaximal
      have hmax_comap : ((IsLocalRing.maximalIdeal (C M)).comap
          (Ideal.Quotient.mk (M.asIdeal ^ (n + 1)))).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      have hpow_le : M.asIdeal ^ (n + 1) ≤ (IsLocalRing.maximalIdeal (C M)).comap
          (Ideal.Quotient.mk (M.asIdeal ^ (n + 1))) := by
        intro x hx
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact (IsLocalRing.maximalIdeal (C M)).zero_mem
      exact (M.isMaximal.eq_of_le hmax_comap.ne_top
        (hmax_comap.isPrime.le_of_pow_le hpow_le)).symm
    have hlocHom : IsLocalHom (algebraMap A (C M)) := by
      refine ⟨fun a ha ↦ ?_⟩
      by_contra hna
      have haM : a ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal a).mpr hna
      let ghom := (Ideal.Quotient.mk M.asIdeal).comp (algebraMap A B)
      have hmax_ker : (RingHom.ker ghom).IsMaximal := by
        have : M.asIdeal.IsMaximal := M.isMaximal
        let _ : Field (B ⧸ M.asIdeal) := Ideal.Quotient.field M.asIdeal
        exact RingHom.ker_isMaximal_of_surjective ghom (hres M)
      have hker_eq : RingHom.ker ghom = IsLocalRing.maximalIdeal A :=
        IsLocalRing.eq_maximalIdeal hmax_ker
      have hker : ghom a = 0 := RingHom.mem_ker.mp (hker_eq.symm ▸ haM)
      have haC : algebraMap A (C M) a ∈ IsLocalRing.maximalIdeal (C M) := by
        change Ideal.Quotient.mk (M.asIdeal ^ (n + 1)) (algebraMap A B a) ∈ _
        rw [← Ideal.mem_comap, hmax_C]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hker
      exact (IsLocalRing.mem_maximalIdeal _).mp haC ha
    have hres_C : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap A (C M))) := by
      intro q
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective q
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨a, ha⟩ := hres M (Ideal.Quotient.mk M.asIdeal b)
      refine ⟨IsLocalRing.residue A a, ?_⟩
      rw [IsLocalRing.ResidueField.map_residue]
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal (C M))
          (Ideal.Quotient.mk (M.asIdeal ^ (n + 1)) (algebraMap A B a)) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal (C M))
          (Ideal.Quotient.mk (M.asIdeal ^ (n + 1)) b)
      rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, hmax_C]
      exact Ideal.Quotient.eq.mp ha
    have _ := hfin M
    have hcan_dual : Module.IsCanonicalModule (C M) (TauCeti.MatlisDual A E (C M)) :=
      isCanonicalModule_matlisDual_of_surjective_residueField hE hres_C
    exact ⟨hself.linearEquiv hcan_dual⟩
  have hLocChoice : ∃ f : ∀ M, C M ≃ₗ[C M] TauCeti.MatlisDual A E (C M), True :=
    ⟨fun M ↦ Classical.choice (hiso M), trivial⟩
  obtain ⟨eLoc, _⟩ := hLocChoice
  let ePi : (∀ M, C M) ≃ₗ[∀ M, C M] ∀ M, TauCeti.MatlisDual A E (C M) :=
    { toFun := fun x M ↦ eLoc M (x M)
      invFun := fun y M ↦ (eLoc M).symm (y M)
      left_inv := fun x ↦ funext fun M ↦ (eLoc M).symm_apply_apply (x M)
      right_inv := fun y ↦ funext fun M ↦ (eLoc M).apply_symm_apply (y M)
      map_add' := fun x y ↦ funext fun M ↦ (eLoc M).map_add (x M) (y M)
      map_smul' := fun c x ↦ funext fun M ↦ (eLoc M).map_smul (c M) (x M) }
  let ePiDual : (∀ M, C M) ≃ₗ[∀ M, C M] TauCeti.MatlisDual A E (∀ M, C M) :=
    ePi.trans (matlisDualPiEquiv C).symm
  let eDualAlg : TauCeti.MatlisDual A E (∀ M, C M) ≃ₗ[A] TauCeti.MatlisDual A E B :=
    (TauCeti.MatlisDual.congr (R := A) (E := E) (A := A) eAlg.toLinearEquiv).restrictScalars A
  exact ⟨{
    toFun := fun b ↦ eDualAlg (ePiDual (eAlg b))
    invFun := fun ψ ↦ eAlg.symm (ePiDual.symm (eDualAlg.symm ψ))
    left_inv := fun b ↦ by simp
    right_inv := fun ψ ↦ by simp
    map_add' := fun b₁ b₂ ↦ by simp
    map_smul' := fun b₁ b₂ ↦ by
      rw [RingHom.id_apply, smul_eq_mul, map_mul, ← smul_eq_mul (eAlg b₁), ePiDual.map_smul]
      apply TauCeti.MatlisDual.ext; intro x
      rw [LinearEquiv.restrictScalars_apply, TauCeti.MatlisDual.congr_apply,
        TauCeti.MatlisDual.smul_algebra_apply, LinearEquiv.restrictScalars_apply,
        TauCeti.MatlisDual.smul_algebra_apply, TauCeti.MatlisDual.congr_apply]
      exact congrArg (TauCeti.MatlisDual.equivLinearMap A E (∀ M, C M) (ePiDual (eAlg b₂)))
        (map_mul eAlg x b₁).symm }⟩

end ArtinianMatlisSelfDuality

/-! ### 2. Existence of canonical fractional ideals in admissible local rings -/

namespace IsLocalRing.IsAdmissibleRing

private def matlisPerp {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (K U : Submodule A B) : Submodule A B where
  carrier := {b : B | ∀ u ∈ U, b * u ∈ K}
  add_mem' h₁ h₂ u hu := by rw [add_mul]; exact K.add_mem (h₁ u hu) (h₂ u hu)
  zero_mem' _ _ := by rw [zero_mul]; exact K.zero_mem
  smul_mem' a b hb u hu := by
    rw [show (a • b) * u = b * (a • u) by rw [Algebra.smul_def, Algebra.smul_def]; ring]
    exact hb _ (U.smul_mem a hu)

private lemma length_matlisPerp_quot_eq
    {A B E : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    [AddCommGroup E] [Module A E] (hE : Module.IsCanonicalModule A E)
    (eB : B ≃ₗ[B] TauCeti.MatlisDual A E B)
    {Um U1 : Submodule A B} (hUm_le_U1 : Um ≤ U1) :
    let K : Submodule A B := LinearMap.ker (TauCeti.MatlisDual.equivLinearMap A E B (eB 1))
    Module.length A
        (↥(matlisPerp K Um) ⧸ (matlisPerp K U1).comap (matlisPerp K Um).subtype) =
      Module.length A (↥U1 ⧸ Um.comap U1.subtype) := by
  intro K
  have hperp_le : matlisPerp K U1 ≤ matlisPerp K Um := fun b hb u hu ↦ hb u (hUm_le_U1 hu)
  have heB_perp (U : Submodule A B) (b : B) :
      b ∈ matlisPerp K U ↔ eB b ∈ LinearMap.ker (TauCeti.MatlisDual.map U.subtype) := by
    rw [LinearMap.mem_ker]
    have hb_eq : eB b = b • eB 1 := by simpa only [smul_eq_mul, mul_one] using eB.map_smul b 1
    refine ⟨fun hb ↦ TauCeti.MatlisDual.ext fun u ↦ ?_, fun h0 u hu ↦ ?_⟩
    · rw [TauCeti.MatlisDual.map_apply, Submodule.coe_subtype, map_zero, LinearMap.zero_apply,
        hb_eq, TauCeti.MatlisDual.smul_algebra_apply, mul_comm u.1 b]
      exact LinearMap.mem_ker.mp (hb u.1 u.2)
    · rw [LinearMap.mem_ker]
      have hbu : TauCeti.MatlisDual.equivLinearMap A E B (eB 1) (b * u) =
          TauCeti.MatlisDual.equivLinearMap A E B (eB b) u := by
        rw [hb_eq, TauCeti.MatlisDual.smul_algebra_apply, mul_comm u b]
      rw [hbu]
      have h0u := congrArg (fun g ↦ TauCeti.MatlisDual.equivLinearMap A E U g ⟨u, hu⟩) h0
      simpa only [TauCeti.MatlisDual.map_apply, Submodule.coe_subtype, map_zero,
        LinearMap.zero_apply] using h0u
  have hlen_perp (U : Submodule A B) :
      Module.length A ↥(matlisPerp K U) = Module.length A (B ⧸ U) := by
    let eA : B ≃ₗ[A] TauCeti.MatlisDual A E B := eB.restrictScalars A
    let mapSub : TauCeti.MatlisDual A E B →ₗ[A] TauCeti.MatlisDual A E U :=
      (TauCeti.MatlisDual.map (R := A) (E := E) U.subtype).restrictScalars A
    let mapMkQ : TauCeti.MatlisDual A E (B ⧸ U) →ₗ[A] TauCeti.MatlisDual A E B :=
      (TauCeti.MatlisDual.map (R := A) (E := E) U.mkQ).restrictScalars A
    have hexact : LinearMap.ker mapSub = LinearMap.range mapMkQ :=
      LinearMap.exact_iff.mp
        (TauCeti.MatlisDual.map_exact_of_exact hE.baer (LinearMap.exact_subtype_mkQ U))
    have hmap : (matlisPerp K U).map eA.toLinearMap = LinearMap.range mapMkQ := by
      rw [← hexact]; ext ψ
      refine ⟨fun ⟨b, hb, hψ⟩ ↦ hψ ▸ (heB_perp U b).mp hb,
        fun hψ ↦ ⟨eA.symm ψ, (heB_perp U (eA.symm ψ)).mpr (by simpa [eA, mapSub] using hψ),
          eA.apply_symm_apply ψ⟩⟩
    have h1 : Module.length A ↥(matlisPerp K U) = Module.length A ↥(LinearMap.range mapMkQ) :=
      ((eA.submoduleMap (matlisPerp K U)).trans (LinearEquiv.ofEq _ _ hmap)).length_eq
    have hinj_mkQ : Function.Injective mapMkQ :=
      TauCeti.MatlisDual.map_injective_of_surjective (Submodule.mkQ_surjective U)
    have h2 : Module.length A (TauCeti.MatlisDual A E (B ⧸ U)) =
        Module.length A ↥(LinearMap.range mapMkQ) :=
      (LinearEquiv.ofInjective mapMkQ hinj_mkQ).length_eq
    have : Module.Finite A (B ⧸ U) := Module.Finite.of_surjective U.mkQ (Submodule.mkQ_surjective U)
    rw [h1, ← h2, hE.length_matlisDual_eq]
  have hlen_sub (P Q : Submodule A B) (hPQ : P ≤ Q) :
      Module.length A (↥Q ⧸ P.comap Q.subtype) + Module.length A ↥P = Module.length A ↥Q := by
    have hexact : Function.Exact (P.inclusion hPQ) (P.comap Q.subtype).mkQ := by
      rw [LinearMap.exact_iff, Submodule.ker_mkQ]; ext ⟨x, hx⟩
      refine ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨⟨y, hy⟩, hyeq⟩ ↦ ?_⟩
      have hyx : y = x := Subtype.ext_iff.mp hyeq; subst hyx; exact hy
    rw [Module.length_eq_add_of_exact _ _ (Submodule.inclusion_injective hPQ)
      (Submodule.mkQ_surjective _) hexact, add_comm]
  have hlen_quot_B (U : Submodule A B) :
      Module.length A (B ⧸ U) + Module.length A ↥U = Module.length A B := by
    rw [Module.length_eq_add_of_exact U.subtype U.mkQ (Submodule.subtype_injective U)
      (Submodule.mkQ_surjective U) (LinearMap.exact_subtype_mkQ U), add_comm]
  have hUm_fin : Module.length A ↥Um ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (TauCeti.isFiniteLength_of_finite A ↥Um)
  have hBU1_fin : Module.length A (B ⧸ U1) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr <|
      have : Module.Finite A (B ⧸ U1) :=
        Module.Finite.of_surjective U1.mkQ (Submodule.mkQ_surjective U1)
      TauCeti.isFiniteLength_of_finite A (B ⧸ U1)
  have hsum1 : (Module.length A
        (↥(matlisPerp K Um) ⧸ (matlisPerp K U1).comap (matlisPerp K Um).subtype) +
        Module.length A (B ⧸ U1)) + Module.length A ↥Um = Module.length A B := by
    rw [← hlen_perp U1, hlen_sub _ _ hperp_le, hlen_perp Um, hlen_quot_B Um]
  have hsum2 : (Module.length A (↥U1 ⧸ Um.comap U1.subtype) + Module.length A (B ⧸ U1)) +
      Module.length A ↥Um = Module.length A B := by
    calc (Module.length A (↥U1 ⧸ Um.comap U1.subtype) + Module.length A (B ⧸ U1)) +
          Module.length A ↥Um
        = Module.length A (B ⧸ U1) +
            (Module.length A (↥U1 ⧸ Um.comap U1.subtype) + Module.length A ↥Um) := by ac_rfl
      _ = Module.length A (B ⧸ U1) + Module.length A ↥U1 := by rw [hlen_sub _ _ hUm_le_U1]
      _ = Module.length A B := hlen_quot_B U1
  exact WithTop.add_right_cancel hBU1_fin
    (WithTop.add_right_cancel hUm_fin (hsum1.trans hsum2.symm))

private lemma quot_colon_maximalIdeal_equiv_matlisPerp
    {R Q ST A B : Type*} [CommRing R] [IsLocalRing R]
    [CommRing Q] [Algebra R Q] [IsFractionRing R Q]
    [CommRing ST] [Algebra R ST]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra ST B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower R ST B]
    (hmkA_surj : Function.Surjective (algebraMap R A))
    (hmkB_surj : Function.Surjective (algebraMap ST B))
    (valS : ST →ₐ[R] Q) (hvalS_inj : Function.Injective valS)
    (c : R) (hc_reg : c ∈ R⁰)
    (hmkB_ker : RingHom.ker (algebraMap ST B) = Ideal.span {algebraMap R ST c})
    (hcS_le_m : ∀ s : ST, ∃ m ∈ maximalIdeal R,
      algebraMap R Q m = algebraMap R Q c * valS s)
    (K : Submodule A B) (hmem_K_iff_all : ∀ b : B, (∀ x : B, b * x ∈ K) ↔ b = 0)
    (ω : FractionalIdeal R⁰ Q)
    (hω_range : ∀ y ∈ (ω : Submodule R Q), y ∈ Set.range valS)
    (hω_valS_iff : ∀ s : ST, valS s ∈ (ω : Submodule R Q) ↔ algebraMap ST B s ∈ K)
    (hM_reg : PaperLib.FractionalIdeal.IsRegular (maximalIdeal R : FractionalIdeal R⁰ Q)) :
    let U1 : Submodule A B := LinearMap.range (Algebra.linearMap A B)
    let Um : Submodule A B :=
      Submodule.map (Algebra.linearMap A B) (Ideal.map (algebraMap R A) (maximalIdeal R))
    let ωm : Submodule R Q :=
      (PaperLib.FractionalIdeal.colon ω (maximalIdeal R : FractionalIdeal R⁰ Q) hM_reg :
        Submodule R Q)
    Nonempty ((↥ωm ⧸ (ω : Submodule R Q).comap ωm.subtype) ≃ₗ[R]
      (↥(matlisPerp K Um) ⧸ (matlisPerp K U1).comap (matlisPerp K Um).subtype)) := by
  intro U1 Um ωm
  have hcolon_S : ∀ y : Q, (∀ s : ST, y * valS s ∈ (ω : Submodule R Q)) →
      ∃ s₀ : ST, y = algebraMap R Q c * valS s₀ := by
    intro y hy
    obtain ⟨sy, rfl⟩ := hω_range y (by simpa using hy 1)
    have hmk0 : algebraMap ST B sy = 0 := (hmem_K_iff_all _).mp fun x ↦ by
      obtain ⟨s, rfl⟩ := hmkB_surj x
      rw [← map_mul, ← hω_valS_iff, map_mul]; exact hy s
    have hsy_mem : sy ∈ Ideal.span {algebraMap R ST c} := hmkB_ker ▸ RingHom.mem_ker.mpr hmk0
    obtain ⟨s₀, hs₀⟩ := Ideal.mem_span_singleton'.mp hsy_mem
    exact ⟨s₀, by rw [← hs₀, map_mul, valS.commutes, mul_comm]⟩
  have hωm_range : ∀ y ∈ ωm, ∃ s : ST, valS s = y := by
    intro y hy
    have hyc : ∀ s : ST, (algebraMap R Q c * y) * valS s ∈ (ω : Submodule R Q) := fun s ↦ by
      obtain ⟨m, hm, hm_eq⟩ := hcS_le_m s
      rw [show (algebraMap R Q c * y) * valS s = y * algebraMap R Q m by rw [hm_eq]; ring]
      exact (PaperLib.FractionalIdeal.mem_colon_iff.mp hy) _
        (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hm)
    obtain ⟨s₀, hs₀⟩ := hcolon_S (algebraMap R Q c * y) hyc
    exact ⟨s₀, ((IsLocalization.map_units Q ⟨c, hc_reg⟩).mul_left_cancel hs₀).symm⟩
  have hU1_perp : matlisPerp K U1 = K := by
    ext b
    refine ⟨fun h ↦ by simpa using h 1 ⟨1, by rw [Algebra.linearMap_apply, map_one]⟩,
      fun hb u ⟨a, ha⟩ ↦ ?_⟩
    subst ha
    rw [show b * Algebra.linearMap A B a = a • b by
      rw [Algebra.linearMap_apply, Algebra.smul_def, mul_comm]]
    exact K.smul_mem a hb
  have hω_iff (s : ST) : valS s ∈ (ω : Submodule R Q) ↔ algebraMap ST B s ∈ matlisPerp K U1 := by
    rw [hU1_perp, hω_valS_iff]
  have hωm_iff (s : ST) : valS s ∈ ωm ↔ algebraMap ST B s ∈ matlisPerp K Um := by
    refine ⟨fun hs u hu ↦ ?_,
      fun h ↦ PaperLib.FractionalIdeal.mem_colon_iff.mpr fun z hz ↦ ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hu
      obtain ⟨m, hm, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hmkA_surj).mp hq
      have hsm : valS (s * algebraMap R ST m) ∈ (ω : Submodule R Q) := by
        rw [map_mul, valS.commutes]
        exact (PaperLib.FractionalIdeal.mem_colon_iff.mp hs) _
          (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hm)
      have heq : algebraMap ST B s * Algebra.linearMap A B (algebraMap R A m) =
          algebraMap ST B (s * algebraMap R ST m) := by
        rw [map_mul, Algebra.linearMap_apply, ← IsScalarTower.algebraMap_apply R A B,
          ← IsScalarTower.algebraMap_apply R ST B]
      exact heq ▸ (hω_valS_iff _).mp hsm
    · obtain ⟨m, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hz
      change valS s * algebraMap R Q m ∈ (ω : Submodule R Q)
      rw [← valS.commutes m, ← map_mul, hω_valS_iff]
      have heq : algebraMap ST B (s * algebraMap R ST m) =
          algebraMap ST B s * Algebra.linearMap A B (algebraMap R A m) := by
        rw [map_mul, Algebra.linearMap_apply, ← IsScalarTower.algebraMap_apply R A B,
          ← IsScalarTower.algebraMap_apply R ST B]
      exact heq ▸ h _ ⟨algebraMap R A m, Ideal.mem_map_of_mem _ hm, rfl⟩
  let qPerp := (matlisPerp K U1).comap (matlisPerp K Um).subtype
  let liftS (y : ↥ωm) : ST := (hωm_range y.1 y.2).choose
  have hliftS (y : ↥ωm) : valS (liftS y) = y.1 := (hωm_range y.1 y.2).choose_spec
  let Φ0 : ↥ωm →ₗ[R] ↥(matlisPerp K Um) :=
    { toFun := fun y ↦
        ⟨algebraMap ST B (liftS y), (hωm_iff (liftS y)).mp (by rw [hliftS]; exact y.2)⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        change algebraMap ST B (liftS (y₁ + y₂)) =
          algebraMap ST B (liftS y₁) + algebraMap ST B (liftS y₂)
        have heq : liftS (y₁ + y₂) = liftS y₁ + liftS y₂ := hvalS_inj <| by
          rw [map_add, hliftS, hliftS, hliftS]; rfl
        rw [heq, map_add]
      map_smul' := fun r y ↦ Subtype.ext <| by
        have heq : liftS (r • y) = r • liftS y := hvalS_inj <| by
          rw [map_smul, hliftS, hliftS]; rfl
        change algebraMap ST B (liftS (r • y)) = r • algebraMap ST B (liftS y)
        rw [heq, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R ST B,
          Algebra.smul_def] }
  let Φ : ↥ωm →ₗ[R] ↥(matlisPerp K Um) ⧸ qPerp := qPerp.mkQ.restrictScalars R ∘ₗ Φ0
  have hΦ_surj : Function.Surjective Φ := by
    intro q
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨s, rfl⟩ := hmkB_surj b
    have hs_mem : valS s ∈ ωm := (hωm_iff s).mpr hb
    refine ⟨⟨valS s, hs_mem⟩, congrArg (Submodule.Quotient.mk (p := qPerp)) (Subtype.ext ?_)⟩
    have heq : liftS ⟨valS s, hs_mem⟩ = s := hvalS_inj (hliftS ⟨valS s, hs_mem⟩)
    change algebraMap ST B (liftS ⟨valS s, hs_mem⟩) = algebraMap ST B s
    rw [heq]
  have hΦ_ker : LinearMap.ker Φ = (ω : Submodule R Q).comap ωm.subtype := by
    ext y
    change (Submodule.Quotient.mk (Φ0 y) : ↥(matlisPerp K Um) ⧸ qPerp) = 0 ↔
      y.1 ∈ (ω : Submodule R Q)
    rw [Submodule.Quotient.mk_eq_zero]
    change algebraMap ST B (liftS y) ∈ matlisPerp K U1 ↔ y.1 ∈ (ω : Submodule R Q)
    rw [← hω_iff (liftS y), hliftS]
  exact ⟨Submodule.quotEquivOfEq _ _ hΦ_ker.symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective Φ hΦ_surj⟩

private lemma exists_isCanonical_of_artinian_bridge
    {R Q ST : Type*} [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]
    (hdim : ringKrullDim R = 1)
    [CommRing Q] [Algebra R Q] [IsFractionRing R Q]
    [CommRing ST] [Algebra R ST] [IsPrincipalIdealRing ST] [Module.Finite R ST]
    (valS : ST →ₐ[R] Q) (hvalS_inj : Function.Injective valS)
    (Sfrac : FractionalIdeal R⁰ Q)
    (hSfrac_mem : ∀ x : Q, x ∈ Sfrac ↔ x ∈ Set.range valS)
    (hST_res : ∀ P : MaximalSpectrum ST,
      Function.Surjective ((Ideal.Quotient.mk P.asIdeal).comp (algebraMap R ST)))
    (c : R) (hc_reg : c ∈ R⁰)
    (hcS_le_m : ∀ s : ST, ∃ m ∈ maximalIdeal R,
      algebraMap R Q m = algebraMap R Q c * valS s) :
    ∃ ω : FractionalIdeal R⁰ Q, PaperLib.FractionalIdeal.IsCanonical ω ∧ ω ≤ Sfrac := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  let Ic : Ideal R := (Ideal.span {algebraMap R ST c}).comap (algebraMap R ST)
  have hc_mem_Ic : c ∈ Ic := Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _)
  have hIc_le_max : Ic ≤ maximalIdeal R := by
    intro r hr
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hr)
    obtain ⟨m, hm, hm_eq⟩ := hcS_le_m s
    have hrm : r = m := IsFractionRing.injective R Q <| by
      rw [hm_eq, mul_comm, ← valS.commutes c, ← map_mul, hs, valS.commutes]
    exact hrm ▸ hm
  let A := R ⧸ Ic
  have _ : IsLocalRing A := by
    have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      (maximalIdeal.isMaximal R).ne_top (top_unique (htop ▸ hIc_le_max))
    exact IsLocalRing.of_surjective' (Ideal.Quotient.mk Ic) Ideal.Quotient.mk_surjective
  have _ : IsArtinianRing A := by
    have hfin : IsFiniteLength R (R ⧸ Ic) :=
      TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator
        (by
          rw [Module.mem_annihilator]; intro q; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
            Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right r Ic hc_mem_Ic) hc_reg
    exact isArtinian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
  let B := ST ⧸ Ideal.span {algebraMap R ST c}
  let φAB : A →+* B := Ideal.Quotient.lift Ic
    ((Ideal.Quotient.mk (Ideal.span {algebraMap R ST c})).comp (algebraMap R ST))
    (fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp hr))
  let _ : Algebra A B := φAB.toAlgebra
  have _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hφAB_inj : Function.Injective φAB := by
    rw [injective_iff_map_eq_zero]; intro q hq; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hq))
  have _ : Module.Finite R B :=
    have : Module.Finite ST B := Module.Finite.of_surjective
      (Algebra.linearMap ST B) Ideal.Quotient.mk_surjective
    Module.Finite.trans ST B
  have _ : Module.Finite A B := Module.Finite.of_restrictScalars_finite R A B
  have _ : IsArtinianRing B := IsArtinianRing.of_finite A B
  have _ : IsPrincipalIdealRing B :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hB_res : ∀ M : MaximalSpectrum B,
      Function.Surjective ((Ideal.Quotient.mk M.asIdeal).comp (algebraMap A B)) := by
    intro M q; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    have : M.asIdeal.IsMaximal := M.isMaximal
    let P : Ideal ST := M.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap R ST c}))
    have hP_max : P.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨r, hr⟩ := hST_res ⟨P, hP_max⟩ (Ideal.Quotient.mk P s)
    refine ⟨Ideal.Quotient.mk Ic r, ?_⟩
    change Ideal.Quotient.mk M.asIdeal (Ideal.Quotient.mk _ (algebraMap R ST r)) =
      Ideal.Quotient.mk M.asIdeal (Ideal.Quotient.mk _ s)
    rw [Ideal.Quotient.eq, ← map_sub]; exact Ideal.Quotient.eq.mp hr
  obtain ⟨E, _, _, hE⟩ := IsLocalRing.exists_isCanonicalModule A
  obtain ⟨eB⟩ := nonempty_linearEquiv_self_matlisDual_of_pir hE hB_res
  let K : Submodule A B := LinearMap.ker (TauCeti.MatlisDual.equivLinearMap A E B (eB 1))
  have hmem_K_iff_all (b : B) : (∀ x : B, b * x ∈ K) ↔ b = 0 := by
    refine ⟨fun h ↦ ?_, fun hb x ↦ by rw [hb, zero_mul]; exact K.zero_mem⟩
    have hbφ : b • eB 1 = 0 := TauCeti.MatlisDual.ext fun x ↦ by
      rw [TauCeti.MatlisDual.smul_algebra_apply, mul_comm x b, map_zero, LinearMap.zero_apply]
      exact LinearMap.mem_ker.mp (h x)
    have heB : eB b = 0 := by simpa only [smul_eq_mul, mul_one, hbφ] using eB.map_smul b 1
    exact eB.injective (heB.trans (map_zero eB).symm)
  let mkB : ST →ₗ[R] B := (Ideal.Quotient.mkₐ R (Ideal.span {algebraMap R ST c})).toLinearMap
  let Wsub : Submodule R Q := ((K.restrictScalars R).comap mkB).map valS.toLinearMap
  have hW_valS_iff (s : ST) : valS s ∈ Wsub ↔ algebraMap ST B s ∈ K :=
    ⟨fun ⟨s', hs', hs_eq⟩ ↦ hvalS_inj hs_eq ▸ hs', fun hs ↦ ⟨s, hs, rfl⟩⟩
  have hW_le_S : Wsub ≤ Sfrac := fun _ ⟨s, _, hs⟩ ↦ hs ▸ (hSfrac_mem (valS s)).mpr ⟨s, rfl⟩
  let ω : FractionalIdeal R⁰ Q := ⟨Wsub, FractionalIdeal.isFractional_of_le hW_le_S⟩
  have hω_reg : PaperLib.FractionalIdeal.IsRegular ω := by
    have hc1 : algebraMap R Q c ∈ (ω : Submodule R Q) := by
      change algebraMap R Q c ∈ Wsub
      rw [← valS.commutes c, hW_valS_iff]
      change Ideal.Quotient.mk (Ideal.span {algebraMap R ST c}) (algebraMap R ST c) ∈ K
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]; exact K.zero_mem
    exact ⟨algebraMap R Q c, hc1,
      IsLocalRing.unit_mem_nonZeroDivisors (IsLocalization.map_units Q ⟨c, hc_reg⟩).unit⟩
  have hM_reg : PaperLib.FractionalIdeal.IsRegular (maximalIdeal R : FractionalIdeal R⁰ Q) :=
    PaperLib.FractionalIdeal.isRegular_maximalIdeal_of_isCohenMacaulay hdim
  refine ⟨ω, ?_, hW_le_S⟩
  rw [PaperLib.FractionalIdeal.isCanonical_iff_length_colon_maximalIdeal_eq_one
    hdim hω_reg hM_reg]
  let U1 : Submodule A B := LinearMap.range (Algebra.linearMap A B)
  let mA : Ideal A := Ideal.map (algebraMap R A) (maximalIdeal R)
  let Um : Submodule A B := Submodule.map (Algebra.linearMap A B) mA
  have hUm_le_U1 : Um ≤ U1 := fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  obtain ⟨eQuotR⟩ := quot_colon_maximalIdeal_equiv_matlisPerp Ideal.Quotient.mk_surjective
    Ideal.Quotient.mk_surjective valS hvalS_inj c hc_reg Ideal.mk_ker hcS_le_m K hmem_K_iff_all ω
    (fun y hy ↦ (hSfrac_mem y).mp (hW_le_S hy)) hW_valS_iff hM_reg
  have hlen_eq_U := length_matlisPerp_quot_eq hE eB hUm_le_U1
  let eAU1 : A ≃ₗ[A] ↥U1 := LinearEquiv.ofInjective (Algebra.linearMap A B) hφAB_inj
  have hU1_quot_len : Module.length A (↥U1 ⧸ Um.comap U1.subtype) = 1 := by
    let eQ : (A ⧸ mA) ≃ₗ[A] (↥U1 ⧸ Um.comap U1.subtype) :=
      Submodule.Quotient.equiv mA (Um.comap U1.subtype) eAU1 (by
        ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Um]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, Subtype.ext_iff.mp hyx⟩,
          fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, Subtype.ext hyx⟩⟩)
    have hmA_max : mA = IsLocalRing.maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hIc_le_max))
    rw [← eQ.length_eq, hmA_max, Ideal.length_quotient_eq_one]
  have : RingHomSurjective (algebraMap R A) := ⟨Ideal.Quotient.mk_surjective⟩
  let idSemilin : (↥(matlisPerp K Um) ⧸ (matlisPerp K U1).comap (matlisPerp K Um).subtype) →ₛₗ[
      algebraMap R A] (↥(matlisPerp K Um) ⧸ (matlisPerp K U1).comap (matlisPerp K Um).subtype) :=
    { toFun := id, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ (IsScalarTower.algebraMap_smul A r x).symm }
  rw [eQuotR.length_eq, LinearMap.length_eq_of_bijective idSemilin Function.bijective_id,
    hlen_eq_U, hU1_quot_len]

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsAdmissibleRing R]

/-- **Existence of canonical fractional ideals inside the normalization**: every admissible
one-dimensional local ring `R` admits a canonical fractional ideal
`ω : FractionalIdeal R⁰ (FractionRing R)` contained in `integralClosureFractionalIdeal R`. -/
theorem exists_isCanonical_le_integralClosure :
    ∃ ω : FractionalIdeal R⁰ (FractionRing R),
      PaperLib.FractionalIdeal.IsCanonical ω ∧ ω ≤ integralClosureFractionalIdeal R := by
  have : IsPrincipalIdealRing ↥(integralClosure R (FractionRing R)) :=
    isPrincipalIdealRing_integralClosure R
  have : Module.Finite R ↥(integralClosure R (FractionRing R)) := finite_integralClosure R
  obtain ⟨m₀, hm₀_max, hm₀_reg⟩ :=
    PaperLib.FractionalIdeal.exists_mem_maximalIdeal_nonZeroDivisors_of_isCohenMacaulay
      (IsAdmissibleRing.ringKrullDim_eq_one (R := R))
  obtain ⟨d₀, hd₀_reg, hd₀_frac⟩ := isFractional_integralClosure R
  refine exists_isCanonical_of_artinian_bridge
    (IsAdmissibleRing.ringKrullDim_eq_one (R := R))
    (integralClosure R (FractionRing R)).val Subtype.val_injective
    (integralClosureFractionalIdeal R)
    (fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ s.2⟩)
    (isResiduallyRational_def.mp (IsAdmissibleRing.isResiduallyRational (R := R)))
    (m₀ * d₀) (mul_mem hm₀_reg hd₀_reg) fun s ↦ ?_
  obtain ⟨r, hr⟩ := hd₀_frac s.1 s.2
  refine ⟨m₀ * r, (maximalIdeal R).mul_mem_right r hm₀_max, ?_⟩
  change algebraMap R (FractionRing R) (m₀ * r) =
    algebraMap R (FractionRing R) (m₀ * d₀) * s.1
  rw [map_mul, hr, Algebra.smul_def, map_mul, mul_assoc]

/-- **Existence of canonical fractional ideals**: every admissible one-dimensional local ring `R`
admits a canonical fractional ideal `ω : FractionalIdeal R⁰ (FractionRing R)`. -/
theorem exists_isCanonical :
    ∃ ω : FractionalIdeal R⁰ (FractionRing R), PaperLib.FractionalIdeal.IsCanonical ω :=
  let ⟨ω, hω, _⟩ := exists_isCanonical_le_integralClosure R
  ⟨ω, hω⟩

end IsLocalRing.IsAdmissibleRing

/-! ### 3. Full (including non-regular) biduality of canonical fractional ideals -/

section NonRegularBiduality

private lemma isFractional_integralClosure_of_finite
    {R : Type*} [CommRing R] (hfin : Module.Finite R ↥(integralClosure R (FractionRing R))) :
    IsFractional R⁰ ((integralClosure R (FractionRing R)).toSubmodule :
      Submodule R (FractionRing R)) := by
  classical
  let Q := FractionRing R
  let S := integralClosure R Q
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := ↥S)
  have hden : ∀ g : ↥S, ∃ d : R⁰, d.1 • g.1 ∈ Set.range (algebraMap R Q) := fun g ↦ by
    obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj R⁰ g.1
    exact ⟨d, a, by rw [Algebra.smul_def, mul_comm, had]⟩
  choose d hd using hden
  let D : R⁰ := ∏ g ∈ s, d g
  refine ⟨D.1, D.2, fun b hb ↦ ?_⟩
  have hmem : (⟨b, hb⟩ : ↥S) ∈ Submodule.span R (s : Set ↥S) := by rw [hs]; trivial
  refine Submodule.span_induction (p := fun x _ ↦
      ∃ a : R, algebraMap R Q a = D.1 • x.1) ?_ ?_ ?_ ?_ hmem
  · intro x hx
    obtain ⟨a, ha⟩ := hd x
    let rest : R := ∏ g ∈ s.erase x, (d g).1
    have hD : D.1 = rest * (d x).1 := by
      change (Submonoid.subtype R⁰) (∏ g ∈ s, d g) = rest * (d x).1
      rw [map_prod, ← Finset.mul_prod_erase s _ hx, mul_comm]; rfl
    refine ⟨rest * a, ?_⟩
    rw [map_mul, ha, hD, mul_smul]
    exact (Algebra.smul_def rest ((d x).1 • x.1)).symm
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨ax, hax⟩ ⟨ay, hay⟩
    exact ⟨ax + ay, by rw [map_add, hax, hay, Subalgebra.coe_add, smul_add]⟩
  · rintro r x _ ⟨ax, hax⟩
    refine ⟨r * ax, ?_⟩
    rw [map_mul, hax, SetLike.val_smul, smul_comm]
    exact (Algebra.smul_def r (D.1 • x.1)).symm

private lemma exists_integral_complement_reg
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsReduced R]
    (I : FractionalIdeal R⁰ (FractionRing R)) :
    ∃ eZ ∈ integralClosure R (FractionRing R),
      ∃ y_pos ∈ (I : Submodule R (FractionRing R)),
        ∀ r ∈ R⁰, IsUnit (y_pos + algebraMap R (FractionRing R) r * eZ) := by
  classical
  let Q := FractionRing R
  let e := FractionRing.equivPiMinimalPrimes R
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  let _ : Fintype (minimalPrimes R) := Fintype.ofFinite _
  have hsep_ex (p : minimalPrimes R) :
      ∃ t : R, t ∉ p.1 ∧ ∀ q : minimalPrimes R, q ≠ p → t ∈ q.1 := by
    have hpair (q : minimalPrimes R) (hqp : q ≠ p) : ∃ a : R, a ∈ q.1 ∧ a ∉ p.1 := by
      by_contra hle; push Not at hle
      exact hqp (Subtype.ext (le_antisymm hle (p.2.2 ⟨q.2.1.1, bot_le⟩ hle)))
    choose a ha using fun q : {q : minimalPrimes R // q ≠ p} ↦ hpair q.1 q.2
    let t : R := ∏ q ∈ (Finset.univ.erase p).attach, a ⟨q.1, (Finset.mem_erase.mp q.2).1⟩
    refine ⟨t, fun ht ↦ ?_, fun q hqp ↦ ?_⟩
    · obtain ⟨q, _, hq⟩ := p.2.1.1.prod_mem_iff.mp ht
      exact (ha ⟨q.1, (Finset.mem_erase.mp q.2).1⟩).2 hq
    · have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
      have hsplit := Finset.mul_prod_erase (Finset.univ.erase p).attach
        (fun r ↦ a ⟨r.1, (Finset.mem_erase.mp r.2).1⟩) (Finset.mem_attach _ ⟨q, hq_mem⟩)
      dsimp only [t]; rw [← hsplit]
      exact q.1.mul_mem_right _ (ha ⟨q, hqp⟩).1
  choose t ht_not ht_mem using hsep_ex
  let Z : Set (minimalPrimes R) := {p : minimalPrimes R | ∀ y ∈ I, e y p = 0}
  let eZ : Q := e.symm (fun p ↦ if p ∈ Z then 1 else 0)
  have heZ_apply (p : minimalPrimes R) : e eZ p = if p ∈ Z then 1 else 0 :=
    congrFun (e.apply_symm_apply _) p
  have heZ_sq : eZ * eZ = eZ := e.injective <| funext fun p ↦ by
    rw [map_mul, Pi.mul_apply, heZ_apply]; by_cases hp : p ∈ Z <;> simp [hp]
  have heZ_mem_S : eZ ∈ integralClosure R Q := by
    refine ⟨(Polynomial.X : Polynomial R) ^ 2 - Polynomial.X, ?_, by simp [sq, heZ_sq]⟩
    exact Polynomial.monic_X_pow_sub
      (lt_of_le_of_lt Polynomial.degree_X_le (by decide : (1 : WithBot ℕ) < 2))
  have hy_p_ex (p : minimalPrimes R) :
      ∃ y : Q, y ∈ I ∧ (p ∉ Z → e y p ≠ 0) ∧ ∀ q : minimalPrimes R, q ≠ p → e y q = 0 := by
    by_cases hpZ : p ∈ Z
    · exact ⟨0, (I : Submodule R Q).zero_mem, fun h ↦ absurd hpZ h, fun _ _ ↦ by simp⟩
    · have hex : ∃ w ∈ I, e w p ≠ 0 := by
        by_contra hall; push Not at hall; exact hpZ hall
      obtain ⟨w, hwI, hwp⟩ := hex
      refine ⟨t p • w, (I : Submodule R Q).smul_mem (t p) hwI, fun _ ↦ ?_, fun q hqp ↦ ?_⟩
      · rw [Algebra.smul_def, map_mul, Pi.mul_apply, FractionRing.equivPiMinimalPrimes_algebraMap]
        have : p.1.IsPrime := p.2.1.1
        have htp_ne : algebraMap R (FractionRing (R ⧸ p.1)) (t p) ≠ 0 := by
          rw [IsScalarTower.algebraMap_apply R (R ⧸ p.1) (FractionRing (R ⧸ p.1))]
          intro h0
          have hmk0 := IsFractionRing.injective (R ⧸ p.1) (FractionRing (R ⧸ p.1))
            (h0.trans (map_zero _).symm)
          exact ht_not p (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
        exact mul_ne_zero htp_ne hwp
      · rw [Algebra.smul_def, map_mul, Pi.mul_apply, FractionRing.equivPiMinimalPrimes_algebraMap,
          IsScalarTower.algebraMap_apply R (R ⧸ q.1) (FractionRing (R ⧸ q.1))]
        have hmk0 : algebraMap R (R ⧸ q.1) (t p) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (ht_mem p q hqp)
        rw [hmk0, map_zero, zero_mul]
  choose yp hyp_mem hyp_ne hyp_zero using hy_p_ex
  let y_pos : Q := ∑ p : minimalPrimes R, yp p
  have hy_pos_mem : y_pos ∈ (I : Submodule R Q) :=
    (I : Submodule R Q).sum_mem fun p _ ↦ hyp_mem p
  have hy_pos_coord (p : minimalPrimes R) : e y_pos p = e (yp p) p := by
    dsimp [y_pos]; rw [map_sum, Finset.sum_apply, Finset.sum_eq_single p]
    · intro q _ hqp; exact hyp_zero q p hqp.symm
    · intro hp; exact absurd (Finset.mem_univ p) hp
  refine ⟨eZ, heZ_mem_S, y_pos, hy_pos_mem, fun r hr ↦ ?_⟩
  have he_unit : IsUnit (e (y_pos + algebraMap R Q r * eZ)) := by
    rw [Pi.isUnit_iff]; intro p
    have : p.1.IsPrime := p.2.1.1
    let _ : Field (FractionRing (R ⧸ p.1)) := IsFractionRing.toField (R ⧸ p.1)
    rw [isUnit_iff_ne_zero]
    change (e (y_pos + algebraMap R Q r * eZ)) p ≠ 0
    rw [map_add, map_mul, Pi.add_apply, Pi.mul_apply, hy_pos_coord, heZ_apply,
      FractionRing.equivPiMinimalPrimes_algebraMap]
    by_cases hpZ : p ∈ Z
    · have hyp0 : e (yp p) p = 0 := hpZ (yp p) (hyp_mem p)
      simp only [hpZ, ↓reduceIte, mul_one, hyp0, zero_add]
      have hdisj : Disjoint (R⁰ : Set R) (p.1 : Set R) :=
        ((Ideal.mem_minimalPrimes_iff_disjoint_nonZeroDivisors
          (minimalPrimes.finite_of_isNoetherianRing R)).mp p.2).symm
      have hmk_ne : Ideal.Quotient.mk p.1 r ≠ 0 :=
        mt Ideal.Quotient.eq_zero_iff_mem.mp (Set.disjoint_left.mp hdisj hr)
      rw [IsScalarTower.algebraMap_apply R (R ⧸ p.1) (FractionRing (R ⧸ p.1))]
      exact mt (fun h0 ↦ IsFractionRing.injective (R ⧸ p.1) (FractionRing (R ⧸ p.1))
        (h0.trans (map_zero _).symm)) hmk_ne
    · simp only [hpZ, ↓reduceIte, mul_zero, add_zero]; exact hyp_ne p hpZ
  simpa only [AlgEquiv.symm_apply_apply] using he_unit.map e.symm

/-- **Full biduality for arbitrary fractional ideals**: over any reduced Noetherian local ring `R`
of Krull dimension `1` whose normalization `integralClosure R (FractionRing R)` is module-finite
over `R`, a canonical fractional ideal `J : FractionalIdeal R⁰ (FractionRing R)` satisfies
`(J :_Q (J :_Q I)) = I` for **every** fractional ideal `I : FractionalIdeal R⁰ (FractionRing R)`
(without assuming `I.IsRegular`). -/
theorem FractionalIdeal.IsCanonical.colonSubmodule_colonSubmodule_eq
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsReduced R]
    (hdim : ringKrullDim R = 1)
    (hfin : Module.Finite R ↥(integralClosure R (FractionRing R)))
    {J : FractionalIdeal R⁰ (FractionRing R)} (hJ : PaperLib.FractionalIdeal.IsCanonical J)
    (I : FractionalIdeal R⁰ (FractionRing R)) :
    PaperLib.FractionalIdeal.colonSubmodule (J : Submodule R (FractionRing R))
      (PaperLib.FractionalIdeal.colonSubmodule (J : Submodule R (FractionRing R))
        (I : Submodule R (FractionRing R))) =
      (I : Submodule R (FractionRing R)) := by
  classical
  let Q := FractionRing R
  let S := integralClosure R Q
  have hCM : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_of_isReduced_of_ringKrullDim_eq_one hdim
  have hS_frac := isFractional_integralClosure_of_finite hfin
  obtain ⟨eZ, heZ_mem_S, y_pos, hy_pos_mem, hy_reg⟩ := exists_integral_complement_reg I
  obtain ⟨m₀, hm₀_max, hm₀_reg⟩ :=
    PaperLib.FractionalIdeal.exists_mem_maximalIdeal_nonZeroDivisors_of_isCohenMacaulay hdim
  let Ksub : Submodule R Q := (S.toSubmodule : Submodule R Q).map (LinearMap.mulLeft R eZ)
  have hK_le_S : Ksub ≤ (⟨S.toSubmodule, hS_frac⟩ : FractionalIdeal R⁰ Q) :=
    fun _ ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ S.mul_mem heZ_mem_S hs
  let Kfrac : FractionalIdeal R⁰ Q := ⟨Ksub, FractionalIdeal.isFractional_of_le hK_le_S⟩
  let I0 : FractionalIdeal R⁰ Q := I ⊔ Kfrac
  let In (n : ℕ) : FractionalIdeal R⁰ Q :=
    I ⊔ FractionalIdeal.spanSingleton R⁰ (algebraMap R Q (m₀ ^ n)) * Kfrac
  have hI_le_In (n : ℕ) : I ≤ In n := le_sup_left
  have hIn_le_I0 (n : ℕ) : In n ≤ I0 := by
    refine sup_le le_sup_left (le_trans ?_ le_sup_right)
    intro x hx
    change x ∈ ((FractionalIdeal.spanSingleton R⁰ (algebraMap R Q (m₀ ^ n)) * Kfrac :
      FractionalIdeal R⁰ Q) : Submodule R Q) at hx
    rw [FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_spanSingleton,
      Submodule.span_singleton_mul,
      Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    change algebraMap R Q (m₀ ^ n) * z ∈ Ksub
    rw [← Algebra.smul_def]; exact Ksub.smul_mem (m₀ ^ n) hz
  have hIn_reg (n : ℕ) : PaperLib.FractionalIdeal.IsRegular (In n) := by
    let zn : Q := y_pos + algebraMap R Q (m₀ ^ n) * eZ
    have hzn_mem : zn ∈ (In n : Submodule R Q) := Submodule.add_mem_sup hy_pos_mem <|
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
        ⟨1, S.one_mem, mul_one eZ⟩
    exact ⟨zn, hzn_mem, IsLocalRing.unit_mem_nonZeroDivisors
      (hy_reg (m₀ ^ n) (Submonoid.pow_mem R⁰ hm₀_reg n)).unit⟩
  refine le_antisymm ?_ (fun y hy z hz ↦ by rw [mul_comm]; exact hz y hy)
  intro x hx
  have hx_In (n : ℕ) : x ∈ (In n : Submodule R Q) := by
    have hsub1 : PaperLib.FractionalIdeal.colonSubmodule (J : Submodule R Q)
          (In n : Submodule R Q) ≤
        PaperLib.FractionalIdeal.colonSubmodule (J : Submodule R Q) (I : Submodule R Q) :=
      fun z hz y hyI ↦ hz y (hI_le_In n hyI)
    have hsub2 : PaperLib.FractionalIdeal.colonSubmodule (J : Submodule R Q)
          (PaperLib.FractionalIdeal.colonSubmodule (J : Submodule R Q) (I : Submodule R Q)) ≤
        PaperLib.FractionalIdeal.colonSubmodule (J : Submodule R Q)
          (PaperLib.FractionalIdeal.colonSubmodule (J : Submodule R Q)
            (In n : Submodule R Q)) :=
      fun w hw z hz ↦ hw z (hsub1 hz)
    simpa only [hJ.2 (In n) (hIn_reg n)] using hsub2 hx
  let pI : Submodule R ↥(I0 : Submodule R Q) :=
    (I : Submodule R Q).comap (I0 : Submodule R Q).subtype
  let M := ↥(I0 : Submodule R Q) ⧸ pI
  have : FaithfulSMul R Q :=
    ⟨fun h ↦ IsFractionRing.injective R Q (by simpa [Algebra.smul_def] using h 1)⟩
  have : Module.Finite R I0.num := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I0.num)
  have : Module.Finite R ↥(I0 : Submodule R Q) :=
    Module.Finite.equiv (FractionalIdeal.equivNumOfIsLocalization I0).symm
  have : Module.Finite R M := Module.Finite.of_surjective pI.mkQ (Submodule.mkQ_surjective pI)
  let x0 : ↥(I0 : Submodule R Q) := ⟨x, hIn_le_I0 0 (hx_In 0)⟩
  have hmk_mem : pI.mkQ x0 ∈ ⨅ n : ℕ, (Ideal.span ({m₀} : Set R) ^ n) • (⊤ : Submodule R M) := by
    rw [Submodule.mem_iInf]; intro n
    have hxn := hx_In n
    change x ∈ (I : Submodule R Q) ⊔
      ((FractionalIdeal.spanSingleton R⁰ (algebraMap R Q (m₀ ^ n)) * Kfrac :
        FractionalIdeal R⁰ Q) : Submodule R Q) at hxn
    obtain ⟨yi, hyi, zk, hzk, rfl⟩ := Submodule.mem_sup.mp hxn
    rw [FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_spanSingleton,
      Submodule.span_singleton_mul,
      Submodule.mem_smul_pointwise_iff_exists] at hzk
    obtain ⟨k, hk, rfl⟩ := hzk
    have hk0 : k ∈ (I0 : Submodule R Q) :=
      (le_sup_right : (Kfrac : Submodule R Q) ≤ (I0 : Submodule R Q)) hk
    have hyi0 : yi ∈ (I0 : Submodule R Q) :=
      (le_sup_left : (I : Submodule R Q) ≤ (I0 : Submodule R Q)) hyi
    have hx0_eq : x0 = ⟨yi, hyi0⟩ + m₀ ^ n • ⟨k, hk0⟩ :=
      Subtype.ext (by simp [x0, Algebra.smul_def])
    have hyi_zero : pI.mkQ ⟨yi, hyi0⟩ = 0 := (Submodule.Quotient.mk_eq_zero pI).mpr hyi
    rw [hx0_eq, map_add, map_smul, hyi_zero, zero_add, Ideal.span_singleton_pow]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (m₀ ^ n)) Submodule.mem_top
  have hspan_ne_top : Ideal.span ({m₀} : Set R) ≠ ⊤ := fun htop ↦
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (top_unique (htop ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm₀_max)))
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ hspan_ne_top, Submodule.mem_bot] at hmk_mem
  exact (Submodule.Quotient.mk_eq_zero pI).mp hmk_mem

/-- **Full biduality in admissible local rings**: for any canonical fractional ideal `J` of an
admissible one-dimensional local ring `R` and any fractional ideal `I` (regular or non-regular),
`(J :_Q (J :_Q I)) = I`. -/
theorem IsLocalRing.IsAdmissibleRing.colonSubmodule_colonSubmodule_eq
    (R : Type*) [CommRing R] [IsLocalRing R] [IsLocalRing.IsAdmissibleRing R]
    {J : FractionalIdeal R⁰ (FractionRing R)} (hJ : PaperLib.FractionalIdeal.IsCanonical J)
    (I : FractionalIdeal R⁰ (FractionRing R)) :
    PaperLib.FractionalIdeal.colonSubmodule (J : Submodule R (FractionRing R))
      (PaperLib.FractionalIdeal.colonSubmodule (J : Submodule R (FractionRing R))
        (I : Submodule R (FractionRing R))) =
      (I : Submodule R (FractionRing R)) :=
  have : IsReduced R := IsLocalRing.IsAdmissibleRing.isReduced R
  FractionalIdeal.IsCanonical.colonSubmodule_colonSubmodule_eq
    (IsLocalRing.IsAdmissibleRing.ringKrullDim_eq_one (R := R))
    (IsLocalRing.IsAdmissibleRing.finite_integralClosure R) hJ I

/-- Concrete `[Nontrivial]` non-regular fractional ideal (`0`) over the admissible ring
`PowerSeries ℚ` witnessing `FractionalIdeal.IsCanonical.colonSubmodule_colonSubmodule_eq`. -/
theorem IsLocalRing.exists_not_isRegular_and_colonSubmodule_colonSubmodule_eq_powerSeries_rat :
    ∃ I : FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ)),
      ¬ PaperLib.FractionalIdeal.IsRegular I ∧
        PaperLib.FractionalIdeal.colonSubmodule
          ((1 : FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ))) :
            Submodule (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)))
          (PaperLib.FractionalIdeal.colonSubmodule
            ((1 : FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ))) :
              Submodule (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)))
            (I : Submodule (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)))) =
          (I : Submodule (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))) := by
  have : IsLocalRing.IsAdmissibleRing (PowerSeries ℚ) := isAdmissibleRing_powerSeries_rat.2
  refine ⟨0, ?_, IsAdmissibleRing.colonSubmodule_colonSubmodule_eq (PowerSeries ℚ)
    PaperLib.FractionalIdeal.isCanonical_one_powerSeries_rat 0⟩
  rintro ⟨x, hx0, hxreg⟩
  have hx : x = 0 := by simpa using hx0
  exact nonZeroDivisors.ne_zero hxreg hx

end NonRegularBiduality
