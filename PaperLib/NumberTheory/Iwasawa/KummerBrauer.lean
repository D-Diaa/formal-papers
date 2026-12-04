module

public import PaperLib.NumberTheory.Iwasawa.OutsideBrauer

import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.UnitsLayer
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.LocalField.GaloisAction
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CoeffMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Prescribed Kummer Local Invariants and Degree-Three Kummer Vanishing

For a number field $E$, an odd prime $\ell \ne 2$, and a set $T$ of height-one prime ideals of
$\mathcal{O}_E$ containing $S_{E, \ell}$, this module proves unconditionally from standard Lean
axioms that balanced families of $\ell^n$-torsion local Brauer invariants on $T$ lift to
$S$-ramified $\ell^n$-Kummer cohomology and that $H^3_{\mathrm{cont}}(G_{E, T}, \mu_\ell(E_T)) = 0$
over totally complex number fields $E$.

## Main declarations

* `Iwasawa.exists_sRamifiedMuCohomology_of_sum_inv_eq_zero`: realization of balanced families of
  $\ell^n$-torsion local Brauer invariants on $T$ in
  $H^2_{\mathrm{cont}}(G_{E, T}, \mu_{\ell^n}(E_T))$.
* `Iwasawa.subsingleton_h3_modEll_of_totallyComplex`: vanishing of
  $H^3_{\mathrm{cont}}(G_{E, T}, \mu_\ell(E_T))$ over totally complex fields $E$.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
  TauCeti.ClassFieldTheory TauCeti.ContCohomology
open TauCeti.ContinuousCohomology hiding map_zero map_add map_smul
open scoped NumberField Pointwise Topology AdicCompletionExtension

namespace PaperLib.NumberTheory.Iwasawa

/-! ### 1. Local Invariant Vanishing Outside $T$ and Prescribed Kummer Cohomology -/

section KummerLocalization

private def ringOfIntegersEquivOfAlgEquiv {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] (e : K ≃ₐ[F] L) : 𝓞 K ≃+* 𝓞 L where
  toFun r := ⟨e r.1, r.2.map e.toRingEquiv.toRingHom.toIntAlgHom⟩
  invFun s := ⟨e.symm s.1, s.2.map e.symm.toRingEquiv.toRingHom.toIntAlgHom⟩
  left_inv r := RingOfIntegers.ext (e.symm_apply_apply r.1)
  right_inv s := RingOfIntegers.ext (e.apply_symm_apply s.1)
  map_mul' r₁ r₂ := RingOfIntegers.ext (e.map_mul r₁.1 r₂.1)
  map_add' r₁ r₂ := RingOfIntegers.ext (e.map_add r₁.1 r₂.1)

private def comapPlaceOfAlgEquiv {F K L : Type*} [Field F] [Field K]
    [Field L] [Algebra F K] [Algebra F L] (e : K ≃ₐ[F] L)
    (w : HeightOneSpectrum (𝓞 L)) :
    HeightOneSpectrum (𝓞 K) where
  asIdeal := w.asIdeal.comap (ringOfIntegersEquivOfAlgEquiv e).toRingHom
  isPrime := w.isPrime.comap _
  ne_bot := fun hbot ↦ w.ne_bot <| Ideal.ext fun s ↦ by
    refine ⟨fun hs ↦ ?_, fun hs ↦ (Ideal.mem_bot.mp hs).symm ▸ w.asIdeal.zero_mem⟩
    have hpre : (ringOfIntegersEquivOfAlgEquiv e).symm s ∈ (⊥ : Ideal (𝓞 K)) := by
      rw [← hbot, Ideal.mem_comap]
      change (ringOfIntegersEquivOfAlgEquiv e)
        ((ringOfIntegersEquivOfAlgEquiv e).symm s) ∈ w.asIdeal
      rwa [(ringOfIntegersEquivOfAlgEquiv e).apply_symm_apply]
    have h0 := Ideal.mem_bot.mp hpre
    calc s = (ringOfIntegersEquivOfAlgEquiv e) ((ringOfIntegersEquivOfAlgEquiv e).symm s) :=
          ((ringOfIntegersEquivOfAlgEquiv e).apply_symm_apply s).symm
      _ = 0 := by rw [h0, map_zero]

private theorem comapPlaceOfAlgEquiv_under {E K L : Type*} [Field E]
    [Field K] [Field L] [Algebra E K] [Algebra E L]
    (e : K ≃ₐ[E] L) (w : HeightOneSpectrum (𝓞 L)) :
    (comapPlaceOfAlgEquiv e w).under (𝓞 E) = w.under (𝓞 E) := by
  apply HeightOneSpectrum.ext
  ext r
  change (ringOfIntegersEquivOfAlgEquiv e) (algebraMap (𝓞 E) (𝓞 K) r) ∈ w.asIdeal ↔
    algebraMap (𝓞 E) (𝓞 L) r ∈ w.asIdeal
  have heq : (ringOfIntegersEquivOfAlgEquiv e) (algebraMap (𝓞 E) (𝓞 K) r) =
      algebraMap (𝓞 E) (𝓞 L) r := by
    apply RingOfIntegers.ext
    change e (algebraMap E K (algebraMap (𝓞 E) E r)) = algebraMap E L (algebraMap (𝓞 E) E r)
    exact e.commutes _
  rw [heq]

private theorem valuationOfNeZero_comapPlaceOfAlgEquiv {F K L : Type*} [Field F]
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra F K] [Algebra F L]
    (e : K ≃ₐ[F] L) (w : HeightOneSpectrum (𝓞 L)) (u : Kˣ) :
    (comapPlaceOfAlgEquiv e w).valuationOfNeZero u =
      w.valuationOfNeZero (Units.map e.toRingHom.toMonoidHom u) := by
  let eInt := ringOfIntegersEquivOfAlgEquiv e
  have hring : (IsFractionRing.ringEquivOfRingEquiv eInt : K ≃+* L) = e.toRingEquiv := by
    apply RingEquiv.toRingHom_injective
    refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) (S := K) (RingHom.ext fun r ↦ ?_)
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap eInt r
  have hmap : w.asIdeal = Ideal.map eInt (comapPlaceOfAlgEquiv e w).asIdeal := by
    ext s
    rw [Ideal.mem_map_iff_of_surjective eInt eInt.surjective]
    refine ⟨fun hs ↦ ⟨eInt.symm s, ?_, eInt.apply_symm_apply s⟩, ?_⟩
    · change eInt (eInt.symm s) ∈ w.asIdeal
      rwa [eInt.apply_symm_apply]
    · rintro ⟨r, hr, rfl⟩
      exact hr
  have hval := valuation_ringEquivOfRingEquiv (K := K) (K' := L) eInt hmap (u : K)
  rw [hring] at hval
  apply WithZero.coe_injective
  rw [(comapPlaceOfAlgEquiv e w).valuationOfNeZero_eq u, hval.symm]
  exact (w.valuationOfNeZero_eq (Units.map e.toRingHom.toMonoidHom u)).symm

private theorem exists_local_ord_coboundary_of_finiteInvAt_eq_zero
    {E M : Type} [Field E] [NumberField E] [Field M] [NumberField M] [Algebra E M]
    [FiniteDimensional E M] [IsGalois E M] (jM : M →ₐ[E] SeparableClosure E)
    (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 M)) [w.asIdeal.LiesOver v.asIdeal]
    (cGal : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(M/E) Mˣ))
    (hinv : finiteInvAt E v (relBrInfl E M jM (groupCohomology.H2π _ cGal)) = 0) :
    ∃ fLoc : Gal(w.adicCompletion M/v.adicCompletion E) → ℤ,
      ∀ g h : Gal(w.adicCompletion M/v.adicCompletion E),
        fLoc h - fLoc (g * h) + fLoc g =
          -Multiplicative.toAdd (w.valuationOfNeZero (Additive.toMul (Rep.toAdditive (cGal
            (((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom E)) g,
              ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom E)) h))))) := by
  have h_inst1 : IsGalois (v.adicCompletion E) (w.adicCompletion M) :=
    HeightOneSpectrum.isGalois_adicCompletion v w
  have hbc_zero :
      brBaseChange E (v.adicCompletion E) (relBrInfl E M jM (groupCohomology.H2π _ cGal)) = 0 :=
    (finiteInvAt_eq_zero_iff E v _).mp hinv
  rw [brBaseChange_relBrInfl E (v.adicCompletion E) M (w.adicCompletion M) jM IsSepClosed.lift,
    groupCohomology.H2π_comp_map_apply,
    map_eq_zero_iff _ (relBrInfl_injective (v.adicCompletion E) (w.adicCompletion M) _),
    groupCohomology.H2π_eq_zero_iff] at hbc_zero
  obtain ⟨bLoc, hbLoc⟩ := groupCohomology.isMulCoboundary₂_of_mem_coboundaries₂ _ hbc_zero
  let ordMw (u : (w.adicCompletion M)ˣ) : ℤ :=
    Multiplicative.toAdd (TauCeti.normalizedValuation (w.adicCompletion M) u)
  refine ⟨fun g ↦ ordMw (bLoc g), fun g h ↦ ?_⟩
  have h1 := congrArg ordMw ((hbLoc g h).trans
    (toMul_mapCocycles₂_unitsBaseChangeHom E M (v.adicCompletion E) (w.adicCompletion M) cGal g h))
  dsimp only [ordMw] at h1 ⊢
  rw [div_eq_mul_inv, map_mul (TauCeti.normalizedValuation _),
    map_mul (TauCeti.normalizedValuation _), map_inv (TauCeti.normalizedValuation _), toAdd_mul,
    toAdd_mul, toAdd_inv, AlgEquiv.smul_units_def, AlgEquiv.normalizedValuation_unitsMap] at h1
  have halg : ∀ x : Mˣ,
      Multiplicative.toAdd (TauCeti.normalizedValuation (w.adicCompletion M)
        (Units.map (algebraMap M (w.adicCompletion M) : M →* w.adicCompletion M) x)) =
        -Multiplicative.toAdd (w.valuationOfNeZero x) := fun x ↦ by
    have hv := w.coe_normalizedValuation_unitsMap_algebraMap x
    rw [← w.valuationOfNeZero_eq x, ← WithZero.coe_inv] at hv
    rw [WithZero.coe_injective hv, toAdd_inv]
  rw [halg] at h1
  linarith

private theorem exists_sepSubfield_equiv {E : Type} [Field E] [CharZero E]
    (M_bar : IntermediateField E (AlgebraicClosure E)) :
    ∃ M : IntermediateField E (SeparableClosure E),
      ∃ eM : M ≃ₐ[E] M_bar,
        ∀ x : M, ((eM x : M_bar) : AlgebraicClosure E) = ((x.1 : SeparableClosure E) :
          AlgebraicClosure E) :=
  ⟨M_bar.comap (sepEquivAlgClosure E).toAlgHom,
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, Algebra.IsSeparable.isSeparable E x.1⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl },
    fun _ ↦ rfl⟩

private theorem exists_decomp_localGal_hom {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))}
    {M_bar : IntermediateField E (AlgebraicClosure E)}
    [FiniteDimensional E M_bar] [IsGalois E M_bar]
    (hM_le : M_bar ≤ unramifiedOutsideMaximalField E T)
    {M : Type} [Field M] [Algebra E M]
    [IsGalois E M] [NumberField M]
    (eM : M ≃ₐ[E] M_bar) (v : HeightOneSpectrum (𝓞 E))
    (w : HeightOneSpectrum (𝓞 M)) (hw : w = comapPlaceOfAlgEquiv eM (contractedPlace v hM_le))
    [w.asIdeal.LiesOver v.asIdeal] :
    ∃ resM : unramifiedOutsideGaloisGroup E T →* Gal(M/E),
      (∀ (g : unramifiedOutsideGaloisGroup E T) (x : M),
        ((eM (resM g x) : M_bar) : AlgebraicClosure E) =
          (g ⟨(eM x).1, hM_le (eM x).2⟩ : ↥(unramifiedOutsideMaximalField E T))) ∧
      ∃ φD : outsideDecompSubgroup E T v →* Gal(w.adicCompletion M/v.adicCompletion E),
        IsOpen (φD.ker : Set (outsideDecompSubgroup E T v)) ∧
        ∀ d : outsideDecompSubgroup E T v,
          ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom E)) (φD d) =
            resM d.1 := by
  subst hw
  let G := unramifiedOutsideGaloisGroup E T
  let D := outsideDecompSubgroup E T v
  let w_bar := contractedPlace v hM_le
  let resMBar (g : G) : M_bar ≃ₐ[E] M_bar :=
    AlgEquiv.restrictNormalHom M_bar
      (galAut (Classical.choose (surjective_unramifiedOutsideMk E T g)))
  have hresMBar_comm : ∀ (g : G) (x : M_bar),
      ((resMBar g x : M_bar) : AlgebraicClosure E) =
        (g ⟨x.1, hM_le x.2⟩ : ↥(unramifiedOutsideMaximalField E T)) := fun g x ↦ by
    set σ := Classical.choose (surjective_unramifiedOutsideMk E T g)
    have hσ := Classical.choose_spec (surjective_unramifiedOutsideMk E T g)
    have h1 : ((resMBar g x : M_bar) : AlgebraicClosure E) = (galAut σ) x.1 :=
      (galAut σ).restrictNormal_commutes M_bar x
    have h2 :
        ((g ⟨x.1, hM_le x.2⟩ : ↥(unramifiedOutsideMaximalField E T)) : AlgebraicClosure E) =
            (galAut σ) x.1 := by
      rw [← hσ, unramifiedOutsideMk_apply]
      exact (galAut σ).restrictNormal_commutes (unramifiedOutsideMaximalField E T)
        ⟨x.1, hM_le x.2⟩
    exact h1.trans h2.symm
  let resM : G →* Gal(M/E) :=
    { toFun := fun g ↦ eM.trans ((resMBar g).trans eM.symm)
      map_one' := AlgEquiv.ext fun x ↦ eM.injective <| by
        rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
          AlgEquiv.one_apply]
        exact Subtype.ext (hresMBar_comm 1 (eM x))
      map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun x ↦ eM.injective <| by
        simp only [AlgEquiv.trans_apply, AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply]
        apply Subtype.ext
        have h12 := hresMBar_comm (g₁ * g₂) (eM x)
        have h2 := hresMBar_comm g₂ (eM x)
        have h1 := hresMBar_comm g₁ (resMBar g₂ (eM x))
        have h1' : (⟨(resMBar g₂ (eM x)).1, hM_le (resMBar g₂ (eM x)).2⟩ :
            ↥(unramifiedOutsideMaximalField E T)) = g₂ ⟨(eM x).1, hM_le (eM x).2⟩ := Subtype.ext h2
        rw [h1'] at h1
        exact h12.trans h1.symm }
  have hresM_comm : ∀ (g : G) (x : M),
      ((eM (resM g x) : M_bar) : AlgebraicClosure E) =
        (g ⟨(eM x).1, hM_le (eM x).2⟩ : ↥(unramifiedOutsideMaximalField E T)) := fun g x ↦ by
    have happ : eM (resM g x) = resMBar g (eM x) := eM.apply_symm_apply _
    exact (congrArg Subtype.val happ).trans (hresMBar_comm g (eM x))
  have hresM_stab : ∀ d : D, resM d.1 ∈
      MulAction.stabilizer Gal(M/E) (comapPlaceOfAlgEquiv eM w_bar).asIdeal := fun d ↦ by
    rw [MulAction.mem_stabilizer_iff]
    have hcom_bar : (resMBar d.1)⁻¹ • w_bar.asIdeal = w_bar.asIdeal := by
      refine (contractedPlace_smul_asIdeal v hM_le d.1).trans ?_
      rw [D.inv_mem d.2]
      rfl
    have hfix_bar : resMBar d.1 • w_bar.asIdeal = w_bar.asIdeal := by
      calc resMBar d.1 • w_bar.asIdeal
          = resMBar d.1 • ((resMBar d.1)⁻¹ • w_bar.asIdeal) := by rw [hcom_bar]
        _ = w_bar.asIdeal := smul_inv_smul _ _
    ext r
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    change ringOfIntegersEquivOfAlgEquiv eM ((resM d.1)⁻¹ • r) ∈ w_bar.asIdeal ↔
      ringOfIntegersEquivOfAlgEquiv eM r ∈ w_bar.asIdeal
    have hcomm_r : ringOfIntegersEquivOfAlgEquiv eM ((resM d.1)⁻¹ • r) =
        (resMBar d.1)⁻¹ • ringOfIntegersEquivOfAlgEquiv eM r := by
      apply RingOfIntegers.ext
      have hinv_res : (resM d.1)⁻¹ = resM d.1⁻¹ := (map_inv resM d.1).symm
      have hinv_bar : (resMBar d.1)⁻¹ = resMBar d.1⁻¹ := AlgEquiv.ext fun y ↦
        (resMBar d.1).injective <| by
          change (resMBar d.1) ((resMBar d.1).symm y) = (resMBar d.1) ((resMBar d.1⁻¹) y)
          rw [AlgEquiv.apply_symm_apply]
          apply Subtype.ext
          have h1 := hresMBar_comm d.1 (resMBar d.1⁻¹ y)
          rw [show (⟨(resMBar d.1⁻¹ y).1, hM_le (resMBar d.1⁻¹ y).2⟩ :
              ↥(unramifiedOutsideMaximalField E T)) =
            d.1⁻¹ ⟨y.1, hM_le y.2⟩ from Subtype.ext (hresMBar_comm d.1⁻¹ y)] at h1
          change _ = ((d.1 ((d.1).symm ⟨y.1, hM_le y.2⟩) : ↥(unramifiedOutsideMaximalField E T)) :
              AlgebraicClosure E)
            at h1
          rw [AlgEquiv.apply_symm_apply] at h1
          exact h1.symm
      rw [hinv_res, hinv_bar]
      exact eM.apply_symm_apply (resMBar d.1⁻¹ (eM r.1))
    rw [hcomm_r, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hfix_bar]
  let φD : D →* Gal((comapPlaceOfAlgEquiv eM w_bar).adicCompletion M/v.adicCompletion E) :=
    (decompositionHom v (comapPlaceOfAlgEquiv eM w_bar)).comp
      (resM.comp D.subtype |>.codRestrict _ hresM_stab)
  let H_M : Subgroup G := (M_bar.comap (unramifiedOutsideMaximalField E T).val).fixingSubgroup
  have hopen_H : IsOpen (H_M.subgroupOf D : Set D) :=
    ((M_bar.comap (unramifiedOutsideMaximalField E T).val).fixingSubgroup_isOpen).preimage
      continuous_subtype_val
  have hker_le : H_M.subgroupOf D ≤ φD.ker := fun d hd ↦ by
    rw [MonoidHom.mem_ker]
    have hres1 : resM d.1 = 1 := AlgEquiv.ext fun x ↦ eM.injective (Subtype.ext <| by
      have h1 := hresM_comm d.1 x
      have h2 : d.1 ⟨(eM x).1, hM_le (eM x).2⟩ = ⟨(eM x).1, hM_le (eM x).2⟩ :=
        hd ⟨⟨(eM x).1, hM_le (eM x).2⟩, (eM x).2⟩
      exact h1.trans (congrArg Subtype.val h2))
    have hsub1 : (⟨resM d.1, hresM_stab d⟩ :
        MulAction.stabilizer Gal(M/E) (comapPlaceOfAlgEquiv eM w_bar).asIdeal) = 1 :=
      Subtype.ext hres1
    change decompositionHom v _ ⟨resM d.1, hresM_stab d⟩ = 1
    rw [hsub1, map_one]
  refine ⟨resM, hresM_comm, φD, Subgroup.isOpen_mono hker_le hopen_H, fun d ↦ ?_⟩
  exact restrictNormalHom_restrictScalarsHom_decompositionHom ⟨resM d.1, hresM_stab d⟩

private theorem continuous_comp_of_open_ker {D Q A : Type*} [Group D] [TopologicalSpace D]
    [ContinuousMul D] [Group Q] [TopologicalSpace A]
    (φ : D →* Q) (hopen : IsOpen (φ.ker : Set D)) (f : Q → A) :
    Continuous (fun d : D ↦ f (φ d)) := by
  rw [continuous_def]
  intro U _
  rw [isOpen_iff_mem_nhds]
  intro d₀ hd₀
  have hmem : (fun d : D ↦ d₀⁻¹ * d) ⁻¹' (φ.ker : Set D) ∈ nhds d₀ :=
    (hopen.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  refine Filter.mem_of_superset hmem fun d hd ↦ ?_
  have hk : φ (d₀⁻¹ * d) = 1 := hd
  rw [map_mul, map_inv, inv_mul_eq_one] at hk
  rw [Set.mem_preimage, ← hk]
  exact hd₀

private theorem exists_relBrCocycle_of_uGal {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (c : Z2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T))
    (M : IntermediateField E (SeparableClosure E))
    [FiniteDimensional E M] [IsGalois E M]
    (resM : unramifiedOutsideGaloisGroup E T →* Gal(M/E))
    (hres_abs : ∀ g : AbsoluteGaloisGroup E,
      M.val.restrictNormalHom g = resM (absToOutsideHom E T g))
    (unitInM : unramifiedOutsideGaloisGroup E T → unramifiedOutsideGaloisGroup E T → Mˣ)
    (hunitInM_coe : ∀ g₁ g₂ : unramifiedOutsideGaloisGroup E T,
      (((unitInM g₁ g₂ : M) : SeparableClosure E) : AlgebraicClosure E) =
        (((c.1 (g₁, g₂)).toMul : ↥(unramifiedOutsideMaximalField E T)) : AlgebraicClosure E))
    (uGal : Gal(M/E) × Gal(M/E) → Mˣ)
    (huGal_resM : ∀ g₁ g₂ : unramifiedOutsideGaloisGroup E T,
      uGal (resM g₁, resM g₂) = unitInM g₁ g₂) :
    ∃ cGal : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(M/E) Mˣ),
      relBrInfl E M M.val (groupCohomology.H2π _ cGal) = sClosureToBr E T (c : H2 _ _) ∧
      ∀ g₁ g₂ : unramifiedOutsideGaloisGroup E T,
        Additive.toMul (Rep.toAdditive (cGal (resM g₁, resM g₂))) = unitInM g₁ g₂ := by
  let G := unramifiedOutsideGaloisGroup E T
  let FT := SClosureFieldUnitsAdd E T
  have hemb_unit : ∀ (x : Mˣ) (u : FT),
      (((x : M) : SeparableClosure E) : AlgebraicClosure E) =
        ((u.toMul : ↥(unramifiedOutsideMaximalField E T)) : AlgebraicClosure E) →
      sClosureUnitsCoeffHom E T u =
        (embeddedUnitsEquivInvariants E M M.val (.ofMul x) : UnitsCoeff E) := fun x u hx ↦ by
    rw [embeddedUnitsEquivInvariants_apply]
    apply Additive.toMul.injective
    rw [toMul_coe_embeddedUnitsInvariants]
    exact Units.ext (Subtype.ext hx.symm)
  obtain ⟨cGal, hcGal_u, hcGal_eq⟩ := exists_relBrCocycle_eq E M M.val
    (cocyclesMap2 G FT (AbsoluteGaloisGroup E) (UnitsCoeff E) (absToOutsideHom E T)
      (sClosureUnitsCoeffHom E T) continuous_of_discreteTopology (sClosureUnitsCoeffHom_smul E T) c)
    uGal fun a b ↦ by
      have hz := cocyclesMap2_apply G FT (AbsoluteGaloisGroup E) (UnitsCoeff E)
        (absToOutsideHom E T) (sClosureUnitsCoeffHom E T) continuous_of_discreteTopology
        (sClosureUnitsCoeffHom_smul E T) c a b
      have hu_ab : uGal (M.val.restrictNormalHom a, M.val.restrictNormalHom b) =
          unitInM (absToOutsideHom E T a) (absToOutsideHom E T b) :=
        (congrArg uGal (Prod.ext (hres_abs a) (hres_abs b))).trans
          (huGal_resM (absToOutsideHom E T a) (absToOutsideHom E T b))
      exact hz.trans ((hemb_unit _ _ (hunitInM_coe _ _)).trans (congrArg
        (fun x : Mˣ ↦ (embeddedUnitsEquivInvariants E M M.val (.ofMul x) : UnitsCoeff E))
        hu_ab.symm))
  refine ⟨cGal, ?_, fun g₁ g₂ ↦ (hcGal_u (resM g₁, resM g₂)).trans (huGal_resM g₁ g₂)⟩
  rw [relBrInfl_H2π, hcGal_eq, sClosureToBr_apply, explicitMap2_mk]

private theorem exists_relBrCocycle_of_galois {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (c : Z2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T))
    (U_c : OpenNormalSubgroup (unramifiedOutsideGaloisGroup E T))
    (c_desc : Z2 (unramifiedOutsideGaloisGroup E T ⧸ U_c.toSubgroup)
      (FixedPoints.addSubgroup U_c.toSubgroup (SClosureFieldUnitsAdd E T)))
    (hc_desc : ∀ g₁ g₂, ((c_desc.1 (QuotientGroup.mk g₁, QuotientGroup.mk g₂)).1) = c.1 (g₁, g₂))
    (M_bar : IntermediateField E (AlgebraicClosure E))
    (hM_le : M_bar ≤ unramifiedOutsideMaximalField E T)
    (hfix_le : (M_bar.comap (unramifiedOutsideMaximalField E T).val).fixingSubgroup ≤
      U_c.toSubgroup)
    (M : IntermediateField E (SeparableClosure E))
    [FiniteDimensional E M] [IsGalois E M]
    (eM : M ≃ₐ[E] M_bar)
    (heM_coe : ∀ x : M,
      ((eM x : M_bar) : AlgebraicClosure E) = ((x.1 : SeparableClosure E) : AlgebraicClosure E))
    (resM : unramifiedOutsideGaloisGroup E T →* Gal(M/E))
    (hresM_comm : ∀ (g : unramifiedOutsideGaloisGroup E T) (x : M),
      ((eM (resM g x) : M_bar) : AlgebraicClosure E) =
        (g ⟨(eM x).1, hM_le (eM x).2⟩ : ↥(unramifiedOutsideMaximalField E T))) :
    ∃ cGal : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(M/E) Mˣ),
      relBrInfl E M M.val (groupCohomology.H2π _ cGal) = sClosureToBr E T (c : H2 _ _) ∧
      ∀ g₁ g₂ : unramifiedOutsideGaloisGroup E T,
        ((Units.map eM.toRingHom.toMonoidHom
          (Additive.toMul (Rep.toAdditive (cGal (resM g₁, resM g₂)))) : M_bar) :
            AlgebraicClosure E) = ((c.1 (g₁, g₂)).toMul : ↥(unramifiedOutsideMaximalField E T)) :=
                by
  let G := unramifiedOutsideGaloisGroup E T
  let FT := SClosureFieldUnitsAdd E T
  have hval_mem_M : ∀ p : G × G, (((c : G × G → FT) p).toMul : AlgebraicClosure E) ∈ M_bar :=
    fun ⟨g₁, g₂⟩ ↦ by
      have hfix_u : ∀ τ ∈ (M_bar.comap (unramifiedOutsideMaximalField E T).val).fixingSubgroup,
          τ • (((c : G × G → FT) (g₁, g₂)).toMul : ↥(unramifiedOutsideMaximalField E T)) =
            ((c : G × G → FT) (g₁, g₂)).toMul := fun τ hτ ↦ by
        have hst := (FixedPoints.mem_addSubgroup _ _ _).mp
          (c_desc.1 (QuotientGroup.mk g₁, QuotientGroup.mk g₂)).2 ⟨τ, hfix_le hτ⟩
        rw [hc_desc g₁ g₂] at hst
        exact congrArg (fun w : FT ↦ (w.toMul : ↥(unramifiedOutsideMaximalField E T))) hst
      have hmem_ff : (((c : G × G → FT) (g₁, g₂)).toMul : ↥(unramifiedOutsideMaximalField E T)) ∈
          IntermediateField.fixedField
            (M_bar.comap (unramifiedOutsideMaximalField E T).val).fixingSubgroup :=
        (IntermediateField.mem_fixedField_iff _ _).mpr hfix_u
      rwa [InfiniteGalois.fixedField_fixingSubgroup] at hmem_ff
  let unitInMBar (u : FT) (hu : ((u.toMul : ↥(unramifiedOutsideMaximalField E T)) :
      AlgebraicClosure E) ∈ M_bar) :
      M_barˣ :=
    Units.mk0 ⟨((u.toMul : ↥(unramifiedOutsideMaximalField E T)) : AlgebraicClosure E), hu⟩
      (fun h0 ↦ u.toMul.ne_zero
        (Subtype.ext (congrArg (Subtype.val : M_bar → AlgebraicClosure E) h0)))
  let unitInM (g₁ g₂ : G) : Mˣ :=
    Units.map eM.symm.toRingHom.toMonoidHom (unitInMBar (c.1 (g₁, g₂)) (hval_mem_M (g₁, g₂)))
  have hunitInM_coe : ∀ g₁ g₂ : G,
      (((unitInM g₁ g₂ : M) : SeparableClosure E) : AlgebraicClosure E) =
        (((c.1 (g₁, g₂)).toMul : ↥(unramifiedOutsideMaximalField E T)) : AlgebraicClosure E) :=
            fun g₁ g₂ ↦
    (heM_coe (unitInM g₁ g₂)).symm.trans
      (congrArg (Subtype.val : M_bar → AlgebraicClosure E)
        (eM.apply_symm_apply (unitInMBar (c.1 (g₁, g₂)) (hval_mem_M (g₁, g₂)))))
  have hunitInM_eq : ∀ {a₁ a₂ b₁ b₂ : G}, c.1 (a₁, a₂) = c.1 (b₁, b₂) →
      unitInM a₁ a₂ = unitInM b₁ b₂ := fun {a₁ a₂ b₁ b₂} hc_eq ↦
    Units.ext <| Subtype.ext <| (sepEquivAlgClosure E).injective <|
      (hunitInM_coe a₁ a₂).trans
        ((congrArg (fun u : FT ↦
          ((u.toMul : ↥(unramifiedOutsideMaximalField E T)) : AlgebraicClosure E)) hc_eq).trans
          (hunitInM_coe b₁ b₂).symm)
  have hres_abs : ∀ g : AbsoluteGaloisGroup E,
      M.val.restrictNormalHom g = resM (absToOutsideHom E T g) :=
    fun g ↦ AlgEquiv.ext fun x ↦ Subtype.ext <| (sepEquivAlgClosure E).injective <| by
      have h1 : (sepEquivAlgClosure E) ((M.val.restrictNormalHom g x).1) =
          (galAut ((absoluteGaloisGroupRestrictEquiv E).symm g)) (eM x).1 :=
        (congrArg (sepEquivAlgClosure E) (M.val.restrictNormalHom_commutes g x)).trans
          ((absoluteGaloisGroupRestrictEquiv_symm_apply_coe E g x.1).symm.trans
            (congrArg (galAut ((absoluteGaloisGroupRestrictEquiv E).symm g)) (heM_coe x).symm))
      have h2 : ((resM (absToOutsideHom E T g) x : M) : AlgebraicClosure E) =
          ((absToOutsideHom E T g ⟨(eM x).1, hM_le (eM x).2⟩ :
              ↥(unramifiedOutsideMaximalField E T)) :
            AlgebraicClosure E) :=
        (heM_coe (resM (absToOutsideHom E T g) x)).symm.trans
          (hresM_comm (absToOutsideHom E T g) x)
      have h3 : ((absToOutsideHom E T g ⟨(eM x).1, hM_le (eM x).2⟩ :
          ↥(unramifiedOutsideMaximalField E T)) :
          AlgebraicClosure E) =
          (galAut ((absoluteGaloisGroupRestrictEquiv E).symm g)) (eM x).1 := by
        change ((unramifiedOutsideMk E T _ _) : AlgebraicClosure E) = _
        rw [unramifiedOutsideMk_apply]
        exact (galAut ((absoluteGaloisGroupRestrictEquiv E).symm g)).restrictNormal_commutes
          (unramifiedOutsideMaximalField E T) ⟨(eM x).1, hM_le (eM x).2⟩
      exact h1.trans (h2.trans h3).symm
  have hker_resM : ∀ g : G, resM g = 1 →
      g ∈ (M_bar.comap (unramifiedOutsideMaximalField E T).val).fixingSubgroup := fun g hg y ↦ by
    let x : M := eM.symm ⟨(y.1 : AlgebraicClosure E), y.2⟩
    have hx_bar : eM x = ⟨(y.1 : AlgebraicClosure E), y.2⟩ := eM.apply_symm_apply _
    have hcomm := hresM_comm g x
    rw [hg, AlgEquiv.one_apply, hx_bar] at hcomm
    exact Subtype.ext hcomm.symm
  let secM (q : Gal(M/E)) : G :=
    absToOutsideHom E T (Classical.choose (M.val.restrictNormalHom_surjective q))
  have hsecM : ∀ q : Gal(M/E), resM (secM q) = q := fun q ↦
    (hres_abs _).symm.trans (Classical.choose_spec (M.val.restrictNormalHom_surjective q))
  let uGal (p : Gal(M/E) × Gal(M/E)) : Mˣ := unitInM (secM p.1) (secM p.2)
  have huGal_resM : ∀ g₁ g₂ : G, uGal (resM g₁, resM g₂) = unitInM g₁ g₂ := fun g₁ g₂ ↦ by
    have hq1 : (QuotientGroup.mk (secM (resM g₁)) : G ⧸ U_c.toSubgroup) = QuotientGroup.mk g₁ :=
      (QuotientGroup.eq.mpr <| hfix_le <| hker_resM _ <| by
        rw [map_mul, map_inv, hsecM, inv_mul_cancel]).symm
    have hq2 : (QuotientGroup.mk (secM (resM g₂)) : G ⧸ U_c.toSubgroup) = QuotientGroup.mk g₂ :=
      (QuotientGroup.eq.mpr <| hfix_le <| hker_resM _ <| by
        rw [map_mul, map_inv, hsecM, inv_mul_cancel]).symm
    have hc_eq : c.1 (secM (resM g₁), secM (resM g₂)) = c.1 (g₁, g₂) := by
      rw [← hc_desc, ← hc_desc, hq1, hq2]
    exact hunitInM_eq hc_eq
  obtain ⟨cGal, hrel_eq, hcGal_unit⟩ :=
    exists_relBrCocycle_of_uGal c M resM hres_abs unitInM hunitInM_coe uGal huGal_resM
  refine ⟨cGal, hrel_eq, fun g₁ g₂ ↦ ?_⟩
  exact (congrArg (fun x : Mˣ ↦ ((Units.map eM.toRingHom.toMonoidHom x : M_bar) :
    AlgebraicClosure E)) (hcGal_unit g₁ g₂)).trans
      (congrArg (Subtype.val : M_bar → AlgebraicClosure E)
        (eM.apply_symm_apply (unitInMBar (c.1 (g₁, g₂)) (hval_mem_M (g₁, g₂)))))

private theorem exists_decomp_ord_coboundary_of_galois {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (c : Z2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T))
    (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T})
    (hinv : finiteInvAt E v.1 (sClosureToBr E T (c : H2 _ _)) = 0)
    (U_c : OpenNormalSubgroup (unramifiedOutsideGaloisGroup E T))
    (c_desc : Z2 (unramifiedOutsideGaloisGroup E T ⧸ U_c.toSubgroup)
      (FixedPoints.addSubgroup U_c.toSubgroup (SClosureFieldUnitsAdd E T)))
    (hc_desc : ∀ g₁ g₂, ((c_desc.1 (QuotientGroup.mk g₁, QuotientGroup.mk g₂)).1) = c.1 (g₁, g₂))
    (M_bar : IntermediateField E (AlgebraicClosure E))
    [FiniteDimensional E M_bar] [IsGalois E M_bar] [NumberField M_bar]
    (hurM : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ T → Algebra.IsUnramifiedIn (𝓞 M_bar) w.asIdeal)
    (hM_le : M_bar ≤ unramifiedOutsideMaximalField E T)
    (hfix_le : (M_bar.comap (unramifiedOutsideMaximalField E T).val).fixingSubgroup ≤
      U_c.toSubgroup)
    (M : IntermediateField E (SeparableClosure E))
    [FiniteDimensional E M] [IsGalois E M] [NumberField M]
    (eM : M ≃ₐ[E] M_bar)
    (heM_coe : ∀ x : M,
      ((eM x : M_bar) : AlgebraicClosure E) = ((x.1 : SeparableClosure E) : AlgebraicClosure E)) :
    ∃ b : outsideDecompSubgroup E T v.1 → TrivialInt (outsideDecompSubgroup E T v.1),
      Continuous b ∧
      ∀ d₁ d₂ : outsideDecompSubgroup E T v.1,
        (b d₂).val - (b (d₁ * d₂)).val + (b d₁).val =
          outsideOrdAt v.1 v.2 ((c.1 (d₁.1, d₂.1)).toMul) := by
  let w_bar := contractedPlace v.1 hM_le
  let w := comapPlaceOfAlgEquiv eM w_bar
  have hw_under : w.under (𝓞 E) = v.1 :=
    (comapPlaceOfAlgEquiv_under eM w_bar).trans (contractedPlace_under v.1 hM_le)
  have h_inst2 : w.asIdeal.LiesOver v.1.asIdeal :=
      ⟨congrArg HeightOneSpectrum.asIdeal hw_under.symm⟩
  let D := outsideDecompSubgroup E T v.1
  obtain ⟨resM, hresM_comm, φD, hopen_ker, hφD_res⟩ :=
    exists_decomp_localGal_hom hM_le eM v.1 w rfl
  obtain ⟨cGal, hrel_eq, hcGal_coe⟩ :=
    exists_relBrCocycle_of_galois c U_c c_desc hc_desc M_bar hM_le hfix_le M eM heM_coe
      resM hresM_comm
  obtain ⟨fLoc, hfLoc⟩ :=
    exists_local_ord_coboundary_of_finiteInvAt_eq_zero (E := E) (M := M) M.val v.1 w cGal
      ((congrArg (finiteInvAt E v.1) hrel_eq).trans hinv)
  have hφD_cont : Continuous (fun d : D ↦ (⟨fLoc (φD d)⟩ : TrivialInt D)) :=
    continuous_comp_of_open_ker φD hopen_ker (fun σ ↦ (⟨fLoc σ⟩ : TrivialInt D))
  refine ⟨fun d ↦ ⟨fLoc (φD d)⟩, hφD_cont, fun d₁ d₂ ↦ ?_⟩
  have hcob := hfLoc (φD d₁) (φD d₂)
  rw [← map_mul φD] at hcob
  refine hcob.trans ?_
  rw [hφD_res d₁, hφD_res d₂, valuationOfNeZero_comapPlaceOfAlgEquiv eM w_bar]
  exact (outsideOrdAt_eq_of_mem v.1 v.2 hurM hM_le
    (Units.map eM.toRingHom.toMonoidHom
      (Additive.toMul (Rep.toAdditive (cGal (resM d₁.1, resM d₂.1)))))
    ((c.1 (d₁.1, d₂.1)).toMul) (hcGal_coe d₁.1 d₂.1)).symm

private theorem outsideDivisorCoord_eq_zero_of_finiteInvAt_eq_zero {E : Type} [Field E]
    [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (z : H2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T))
    (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T})
    (hinv : finiteInvAt E v.1 (sClosureToBr E T z) = 0) :
    outsideDivisorH2Equiv E T
      (explicitCoeff2 (unramifiedOutsideGaloisGroup E T) (sClosureQuotient E T)
        (sClosureToDivisorHom E T) continuous_of_discreteTopology
        (explicitCoeff2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T)
          (sClosureQuotientShortExact E T).projDistribMulActionHom
          continuous_of_discreteTopology z)) v = 0 := by
  let G := unramifiedOutsideGaloisGroup E T
  let FT := SClosureFieldUnitsAdd E T
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    obtain ⟨U_c, c_desc, hc_desc⟩ := exists_openNormalSubgroup_descendZ2 c
    obtain ⟨M_bar, ⟨hfinM, hgalM, hurM⟩, hM_le, hfix_le⟩ :=
      exists_galois_unramifiedOutside_fixing_le U_c.isOpen
    have h_inst3 : FiniteDimensional E M_bar := hfinM
    have h_inst4 : IsGalois E M_bar := hgalM
    have h_inst5 : NumberField M_bar := NumberField.of_module_finite E M_bar
    obtain ⟨M, eM, heM_coe⟩ := exists_sepSubfield_equiv M_bar
    have h_inst6 : FiniteDimensional E M := eM.symm.toLinearEquiv.finiteDimensional
    have h_inst7 : IsGalois E M := IsGalois.of_algEquiv eM.symm
    have h_inst8 : NumberField M := NumberField.of_module_finite E M
    obtain ⟨b, hb_cont, hb_eq⟩ := exists_decomp_ord_coboundary_of_galois c v hinv U_c c_desc
      hc_desc M_bar hurM hM_le hfix_le M eM heM_coe
    let cQuot := cocyclesMap2 G FT G (sClosureQuotient E T) (ContinuousMonoidHom.id G)
      (sClosureQuotientShortExact E T).projDistribMulActionHom.toAddMonoidHom
      continuous_of_discreteTopology
      (fun g' m' ↦ (sClosureQuotientShortExact E T).projDistribMulActionHom.map_smul g' m') c
    rw [explicitCoeff2_mk, explicitCoeff2_mk, outsideDivisorH2Equiv_mk_apply]
    refine H2pi_eq_zero_iff.mpr (mem_B2_iff.mpr
      ⟨b, hb_cont, funext fun ⟨d₁, d₂⟩ ↦ TrivialInt.ext ?_⟩)
    rw [d1_apply]
    simp only [TrivialInt.val_add, TrivialInt.val_sub, TrivialInt.smul_eq_self]
    refine (hb_eq d₁ d₂).trans ?_
    have hdiv1 := cocyclesMap2_apply G (sClosureQuotient E T) G (outsideDivisorModule E T)
      (ContinuousMonoidHom.id G) (sClosureToDivisorHom E T).toAddMonoidHom
      continuous_of_discreteTopology (fun g' m' ↦ (sClosureToDivisorHom E T).map_smul g' m') cQuot
      d₁.1 d₂.1
    have hdiv2 : cQuot.1 (d₁.1, d₂.1) =
        (sClosureQuotientShortExact E T).proj (c.1 (d₁.1, d₂.1)) :=
      (cocyclesMap2_apply G FT G (sClosureQuotient E T) (ContinuousMonoidHom.id G)
        (sClosureQuotientShortExact E T).projDistribMulActionHom.toAddMonoidHom
        continuous_of_discreteTopology
        (fun g' m' ↦ (sClosureQuotientShortExact E T).projDistribMulActionHom.map_smul g' m') c
        d₁.1 d₂.1).trans ((sClosureQuotientShortExact E T).projDistribMulActionHom_apply _)
    have h := congrArg (fun m : outsideDivisorModule E T ↦ (m.toDFinsupp v 1).val)
      (hdiv1.trans (congrArg (sClosureToDivisorHom E T) hdiv2))
    refine (Eq.trans ?_ h.symm)
    change _ = (((sClosureToDivisorHom E T
      ⟨QuotientGroup.mk (c.1 (d₁.1, d₂.1)).toMul⟩).toDFinsupp v) 1).val
    rw [sClosureToDivisorHom_mk, sClosureUnitsToDivisorRaw_apply, one_smul]

private theorem exists_sClosureUnitsH2_of_outside_finiteInvAt_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (hTℓ : primesAboveSet E ℓ ⊆ T) {k : ℕ} {β : Br E} (hβ_tors : (ℓ ^ k) • β = 0)
    (hout : ∀ v ∉ T, finiteInvAt E v β = 0) :
    ∃ u : H2 (unramifiedOutsideGaloisGroup E T) (SClosureUnitsAdd E T),
      (ℓ ^ k) • u = 0 ∧
      sClosureToBr E T
        (explicitCoeff2 (unramifiedOutsideGaloisGroup E T) (SClosureUnitsAdd E T)
          (sClosureUnitsInclHom E T) continuous_of_discreteTopology u) = β := by
  let G := unramifiedOutsideGaloisGroup E T
  let ses := sClosureQuotientShortExact E T
  obtain ⟨z, hz_tors, hz_br⟩ := exists_sClosureToBr_eq_of_pow_nsmul_eq_zero hTℓ β hβ_tors
  let q := explicitCoeff2 G (SClosureFieldUnitsAdd E T) ses.projDistribMulActionHom
    continuous_of_discreteTopology z
  have hq_tors : (ℓ ^ k) • q = 0 := by
    dsimp only [q]
    rw [← map_nsmul, hz_tors, map_zero]
  have hq0 : q = 0 := sClosureQuotientH2_to_outsideDivisor_injective_on_pPrimary hTℓ hq_tors <|
    (outsideDivisorH2Equiv E T).injective <| by
      rw [(outsideDivisorH2Equiv E T).map_zero]
      exact DFinsupp.ext fun v ↦
        outsideDivisorCoord_eq_zero_of_finiteInvAt_eq_zero z v (hz_br ▸ hout v.1 v.2)
  have hz_ker : z ∈ (explicitCoeff2 G (SClosureFieldUnitsAdd E T) ses.projDistribMulActionHom
      continuous_of_discreteTopology).ker := hq0
  rw [← ses.explicitLongExact_H2B] at hz_ker
  obtain ⟨u₀, hu₀⟩ := hz_ker
  have hu₀_ker : (ℓ ^ k) • u₀ ∈ (explicitCoeff2 G (SClosureUnitsAdd E T)
      ses.inclDistribMulActionHom continuous_of_discreteTopology).ker := by
    change explicitCoeff2 G _ ses.inclDistribMulActionHom _ ((ℓ ^ k) • u₀) = 0
    rw [map_nsmul, hu₀, hz_tors]
  rw [← ses.explicitLongExact_H2A] at hu₀_ker
  obtain ⟨y₁, hy₁⟩ := hu₀_ker
  let sesC := sClosureClassCokerShortExact E T
  have h_inst9 : Subsingleton (H1 G (outsideDivisorModule E T)) :=
    subsingleton_h1_outsideDivisorModule E T
  have hy₁_ker : y₁ ∈ (explicitCoeff1 G (sClosureQuotient E T) sesC.inclDistribMulActionHom
      continuous_of_discreteTopology).ker := Subsingleton.elim _ 0
  rw [← sesC.explicitLongExact_H1A] at hy₁_ker
  obtain ⟨c₀, rfl⟩ := hy₁_ker
  obtain ⟨m, _, hcop, hmc_val⟩ := exists_coprime_nsmul_sClosureClassCoker_eq_zero hTℓ c₀.1
  have hmy₁ : m • sesC.explicitDelta0 c₀ = 0 := by
    rw [← map_nsmul, show m • c₀ = 0 from Subtype.ext hmc_val, map_zero]
  obtain ⟨a, b, hab⟩ := (hcop.pow_left k).isCoprime
  let y₀ : H1 G (sClosureQuotient E T) := a • sesC.explicitDelta0 c₀
  have hy₀_mul : (ℓ ^ k) • y₀ = sesC.explicitDelta0 c₀ := by
    calc (ℓ ^ k) • (a • sesC.explicitDelta0 c₀)
        = (1 - b * (m : ℤ)) • sesC.explicitDelta0 c₀ := by
          rw [← natCast_zsmul, smul_smul]
          exact congrArg (· • _) (by linarith)
      _ = sesC.explicitDelta0 c₀ := by
          rw [sub_smul, one_smul, mul_smul, natCast_zsmul, hmy₁, smul_zero, sub_zero]
  refine ⟨u₀ - ses.explicitDelta1 y₀, ?_, ?_⟩
  · rw [smul_sub, ← map_nsmul, hy₀_mul, hy₁, sub_self]
  · have hd0 : explicitCoeff2 G _ ses.inclDistribMulActionHom continuous_of_discreteTopology
        (ses.explicitDelta1 y₀) = 0 := by
      have hm : ses.explicitDelta1 y₀ ∈ ses.explicitDelta1.range := ⟨y₀, rfl⟩
      rwa [ses.explicitLongExact_H2A] at hm
    change sClosureToBr E T (explicitCoeff2 G _ ses.inclDistribMulActionHom _ _) = β
    rw [map_sub, hu₀, hd0, sub_zero, hz_br]

private theorem exists_outside_br_of_sum_eq_zero {ℓ : ℕ} {E : Type} [Field E] [NumberField E]
    (S : Finset (HeightOneSpectrum (𝓞 E))) (n : ℕ)
    (f : HeightOneSpectrum (𝓞 E) → AddCircle (1 : ℚ)) (hf_supp : ∀ v ∉ S, f v = 0)
    (hf_tors : ∀ v, (ℓ ^ n) • f v = 0) (hf_sum : ∑ v ∈ S, f v = 0) :
    ∃ β : Br E, (ℓ ^ n) • β = 0 ∧ ∀ v : HeightOneSpectrum (𝓞 E), finiteInvAt E v β = f v := by
  obtain ⟨β, hfin, hinf⟩ := exists_br_of_sum_eq_zero E S f hf_supp (fun _ ↦ 0)
    (fun _ _ ↦ (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2).zero_mem) (fun _ _ ↦ rfl)
    (by simp [hf_sum])
  refine ⟨β, ?_, hfin⟩
  apply brLocalization_injective E
  rw [map_nsmul, map_zero]
  refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
  · apply (invMap (v.adicCompletion E)).injective
    rw [Prod.smul_fst, Prod.fst_zero, DFinsupp.nsmul_apply, map_nsmul, DFinsupp.zero_apply,
      map_zero, brLocalization_fst_apply, ← finiteInvAt_apply, hfin v, hf_tors v]
  · rw [Prod.smul_snd, Prod.snd_zero, Pi.smul_apply, Pi.zero_apply, brLocalization_snd_apply,
      (infiniteInvAt_eq_zero_iff E w β).mp (hinf w), smul_zero]

/-- **Prescribed local invariants on $S$-ramified Kummer cohomology**: for a prime $\ell$, a number
field $E$, a finite set $T$ of primes of $\mathcal{O}_E$ containing $S_{E, \ell}$, and any family
$(\alpha_v)_{v \in T}$ of $\ell^n$-torsion elements in $\mathbb{Q} / \mathbb{Z}$ with
$\sum_{v \in T} \alpha_v = 0$, there exists
$w \in H^2_{\mathrm{cont}}(G_{E, T}, \mu_{\ell^n}(E_T))$ whose local Brauer invariant at every
$v \in T$ equals $\alpha_v$. -/
theorem exists_sRamifiedMuCohomology_of_sum_inv_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] (T : Finset (HeightOneSpectrum (𝓞 E)))
    (hTℓ : primesAboveSet E ℓ ⊆ (T : Set (HeightOneSpectrum (𝓞 E)))) (n : ℕ)
    (α : T → AddCircle (1 : ℚ)) (hα_tors : ∀ v : T, (ℓ ^ n) • α v = 0)
    (hα_sum : ∑ v : T, α v = 0) :
    ∃ w : H2 (unramifiedOutsideGaloisGroup E ↑T) (SClosureRootsAdd E ↑T (ℓ ^ n)),
      ∀ v : T, finiteInvAt E v.1 (sRamifiedMuToBr E ↑T (pow_pos hℓ.out.pos n) w) = α v := by
  classical
  let f : HeightOneSpectrum (𝓞 E) → AddCircle (1 : ℚ) := fun v ↦
    if hv : v ∈ T then α ⟨v, hv⟩ else 0
  have hf_supp : ∀ v ∉ T, f v = 0 := fun v hv ↦ by simp [f, hv]
  have hf_tors : ∀ v, (ℓ ^ n) • f v = 0 := fun v ↦ by
    by_cases hv : v ∈ T
    · simp only [f, hv, ↓reduceDIte]
      exact hα_tors ⟨v, hv⟩
    · simp [f, hv]
  have hf_sum : ∑ v ∈ T, f v = 0 := by
    have heq : ∑ v ∈ T, f v = ∑ v : T, α v :=
      (Finset.sum_attach T f).symm.trans
        (Finset.sum_congr rfl fun v _ ↦ by simp [f, v.2])
    exact heq.trans hα_sum
  obtain ⟨β, hβ_tors, hβ_inv⟩ := exists_outside_br_of_sum_eq_zero T n f hf_supp hf_tors hf_sum
  obtain ⟨u, hu_tors, hu_br⟩ := exists_sClosureUnitsH2_of_outside_finiteInvAt_eq_zero hTℓ hβ_tors
    fun v hv ↦ (hβ_inv v).trans (hf_supp v hv)
  let sesK := sClosureKummerShortExact E ↑T hTℓ n
  have hproj_eq : explicitCoeff2 (unramifiedOutsideGaloisGroup E ↑T) (SClosureUnitsAdd E ↑T)
      sesK.projDistribMulActionHom continuous_of_discreteTopology u = (ℓ ^ n) • u :=
    explicitCoeff2_eq_nsmul (unramifiedOutsideGaloisGroup E ↑T) (SClosureUnitsAdd E ↑T)
      sesK.projDistribMulActionHom continuous_of_discreteTopology
      (fun x ↦ by
        rw [sesK.projDistribMulActionHom_apply]
        rfl) u
  have hu_ker : u ∈ (explicitCoeff2 (unramifiedOutsideGaloisGroup E ↑T) (SClosureUnitsAdd E ↑T)
      sesK.projDistribMulActionHom continuous_of_discreteTopology).ker :=
    hproj_eq.trans hu_tors
  rw [← sesK.explicitLongExact_H2B] at hu_ker
  obtain ⟨w, hw⟩ := hu_ker
  have hincl_eq : sesK.inclDistribMulActionHom =
      sClosureRootsInclHom E ↑T (pow_pos hℓ.out.pos n) :=
    DistribMulActionHom.ext fun x ↦ by
      rw [sesK.inclDistribMulActionHom_apply]
      rfl
  rw [hincl_eq] at hw
  refine ⟨w, fun v ↦ ?_⟩
  rw [sRamifiedMuToBr_apply, hw, hu_br, hβ_inv v.1]
  simp [f, v.2]

end KummerLocalization

/-! ### 2. Decomposition Torsion Bound and Vanishing of $H^3_{\mathrm{cont}}(G_{E, T}, \mu_\ell)$ -/

section DegreeThreeKummer

private theorem val_nsmul_z2_trivialInt {D : Type*} [Group D] [TopologicalSpace D]
    (n : ℕ) (c : Z2 D (TrivialInt D)) (g h : D) :
    (((n • c : Z2 D (TrivialInt D)) : D × D → TrivialInt D) (g, h)).val =
      (n : ℤ) * (c.1 (g, h)).val := by
  induction n with
  | zero =>
    rw [zero_nsmul, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    rw [succ_nsmul]
    change ((((n • c : Z2 D (TrivialInt D)) : D × D → TrivialInt D) (g, h)) +
      c.1 (g, h)).val = _
    rw [TrivialInt.val_add, ih, Nat.cast_succ]
    ring

private theorem nsmul_out_mem_B2 {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    {n : ℕ} (x : {x : H2 D (TrivialInt D) // n • x = 0}) :
    ((n • (Quotient.out x.1 : Z2 D (TrivialInt D)) : Z2 D (TrivialInt D)) :
      D × D → TrivialInt D) ∈ B2 D (TrivialInt D) := by
  have hc : H2pi D (TrivialInt D) (Quotient.out x.1) = x.1 := Quotient.out_eq' x.1
  rw [← H2pi_eq_zero_iff]
  change H2pi D (TrivialInt D) (n • Quotient.out x.1) = 0
  rw [map_nsmul, hc, x.2]

private def decompTorsionChar {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    {n : ℕ} (hn : 0 < n)
    (x : {x : H2 D (TrivialInt D) // n • x = 0}) :
    D →* Multiplicative (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ)) := by
  set c : Z2 D (TrivialInt D) := Quotient.out x.1
  set b : D → TrivialInt D := Classical.choose (mem_B2_iff.mp (nsmul_out_mem_B2 x))
  have hb_spec : d1 D (TrivialInt D) b =
      ((n • c : Z2 D (TrivialInt D)) : D × D → TrivialInt D) :=
    (Classical.choose_spec (mem_B2_iff.mp (nsmul_out_mem_B2 x))).2
  let toCirc (g : D) : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ) :=
    ⟨(((b g).val : ℚ) / (n : ℚ) : AddCircle (1 : ℚ)),
      AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← natCast_zsmul]
        exact AddCircle.zsmul_coe_eq_zero (c := (b g).val) (by
          push_cast
          exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'))⟩
  have hb1 : (b 1).val = (n : ℤ) * (c.1 (1, 1)).val := by
    have h := congrArg TrivialInt.val (congrFun hb_spec (1, 1))
    rw [d1_apply, val_nsmul_z2_trivialInt] at h
    simp only [TrivialInt.val_add, TrivialInt.val_sub, TrivialInt.smul_eq_self, mul_one] at h
    linarith
  exact
    { toFun := fun g ↦ Multiplicative.ofAdd (toCirc g)
      map_one' := by
        rw [ofAdd_eq_one]
        refine Subtype.ext ?_
        change (((b 1).val : ℚ) / (n : ℚ) : AddCircle (1 : ℚ)) = 0
        rw [hb1]
        push_cast
        rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
        exact (AddCircle.coe_eq_zero_iff_mem_one _).mpr (Submodule.mem_one.mpr ⟨_, rfl⟩)
      map_mul' := fun g h ↦ by
        rw [← ofAdd_add]
        refine congrArg Multiplicative.ofAdd (Subtype.ext ?_)
        change (((b (g * h)).val : ℚ) / (n : ℚ) : AddCircle (1 : ℚ)) =
          (((b g).val : ℚ) / (n : ℚ)) + (((b h).val : ℚ) / (n : ℚ))
        have hd := congrArg TrivialInt.val (congrFun hb_spec (g, h))
        rw [d1_apply, val_nsmul_z2_trivialInt] at hd
        simp only [TrivialInt.val_add, TrivialInt.val_sub, TrivialInt.smul_eq_self] at hd
        have hq : (((b (g * h)).val : ℚ) / (n : ℚ)) =
            (((b g).val : ℚ) / (n : ℚ) + ((b h).val : ℚ) / (n : ℚ)) +
              ((-(c.1 (g, h)).val : ℤ) : ℚ) := by
          have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp [hn_ne]
          push_cast
          exact_mod_cast (by linarith : (b (g * h)).val = (b g).val + (b h).val +
            (n : ℤ) * -(c.1 (g, h)).val)
        rw [hq, AddCircle.coe_add_intCast, AddCircle.coe_add] }

private theorem isOpen_ker_decompTorsionChar {D : Type*} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {n : ℕ} (hn : 0 < n)
    (x : {x : H2 D (TrivialInt D) // n • x = 0}) :
    IsOpen ((decompTorsionChar hn x).ker : Set D) := by
  have hmem_B2 := nsmul_out_mem_B2 x
  have hb_cont := (Classical.choose_spec (mem_B2_iff.mp hmem_B2)).1
  have hker_eq : ((decompTorsionChar hn x).ker : Set D) =
      (Classical.choose (mem_B2_iff.mp hmem_B2)) ⁻¹' {z : TrivialInt D | (n : ℤ) ∣ z.val} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, decompTorsionChar, MonoidHom.coe_mk,
      OneHom.coe_mk, ofAdd_eq_one, Subtype.ext_iff, AddSubgroup.coe_zero, Set.mem_preimage]
    change (((Classical.choose (mem_B2_iff.mp hmem_B2) g).val : ℚ) / (n : ℚ) :
      AddCircle (1 : ℚ)) = 0 ↔ (n : ℤ) ∣ (Classical.choose (mem_B2_iff.mp hmem_B2) g).val
    rw [AddCircle.coe_eq_zero_iff_mem_one, Submodule.mem_one]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
    · have hmul := congrArg (· * (n : ℚ)) hk
      rw [eq_intCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at hmul
      exact Int.cast_injective (hmul.symm.trans ((mul_comm (k : ℚ) (n : ℚ)).trans
        (by rw [Int.cast_mul, Int.cast_natCast])))
    · rw [hk]
      push_cast
      rw [mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
      exact eq_intCast (algebraMap ℤ ℚ) k
  rw [hker_eq]
  exact (isOpen_discrete _).preimage hb_cont

private theorem decompTorsionChar_injective {D : Type*} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {n : ℕ} (hn : 0 < n) :
    Function.Injective (decompTorsionChar (D := D) hn) := by
  intro x₁ x₂ hchar
  set c₁ : Z2 D (TrivialInt D) := Quotient.out x₁.1
  set c₂ : Z2 D (TrivialInt D) := Quotient.out x₂.1
  set b₁ := Classical.choose (mem_B2_iff.mp (nsmul_out_mem_B2 x₁))
  set b₂ := Classical.choose (mem_B2_iff.mp (nsmul_out_mem_B2 x₂))
  have hb₁_cont : Continuous b₁ := (Classical.choose_spec (mem_B2_iff.mp (nsmul_out_mem_B2 x₁))).1
  have hb₁_d1 : d1 D (TrivialInt D) b₁ =
      ((n • c₁ : Z2 D (TrivialInt D)) : D × D → TrivialInt D) :=
    (Classical.choose_spec (mem_B2_iff.mp (nsmul_out_mem_B2 x₁))).2
  have hb₂_cont : Continuous b₂ := (Classical.choose_spec (mem_B2_iff.mp (nsmul_out_mem_B2 x₂))).1
  have hb₂_d1 : d1 D (TrivialInt D) b₂ =
      ((n • c₂ : Z2 D (TrivialInt D)) : D × D → TrivialInt D) :=
    (Classical.choose_spec (mem_B2_iff.mp (nsmul_out_mem_B2 x₂))).2
  have hdvd : ∀ g : D, ∃ u : ℤ, (b₁ g).val - (b₂ g).val = (n : ℤ) * u := fun g ↦ by
    have hg := congrArg
      (fun m : Multiplicative (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ)) ↦
        (Multiplicative.toAdd m).1)
      (DFunLike.congr_fun hchar g)
    dsimp only [decompTorsionChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hg
    have hsub : ((((b₁ g).val - (b₂ g).val : ℤ) : ℚ) / (n : ℚ) : AddCircle (1 : ℚ)) = 0 := by
      rw [Int.cast_sub, sub_div, AddCircle.coe_sub, hg, sub_self]
    obtain ⟨k, hk⟩ := Submodule.mem_one.mp ((AddCircle.coe_eq_zero_iff_mem_one _).mp hsub)
    have hmul := congrArg ((n : ℚ) * ·) hk
    rw [eq_intCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at hmul
    exact ⟨k, (Int.cast_injective (by simpa using hmul :
      (((n : ℤ) * k : ℤ) : ℚ) = (((b₁ g).val - (b₂ g).val : ℤ) : ℚ))).symm⟩
  let uFun : D → TrivialInt D := fun g ↦ ⟨((b₁ g).val - (b₂ g).val) / (n : ℤ)⟩
  have hu_spec : ∀ g : D, (n : ℤ) * (uFun g).val = (b₁ g).val - (b₂ g).val := fun g ↦ by
    obtain ⟨k, hk⟩ := hdvd g
    dsimp only [uFun]
    rw [hk, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hu_cont : Continuous uFun :=
    (continuous_of_discreteTopology (f := fun z : TrivialInt D ↦
      (⟨z.val / (n : ℤ)⟩ : TrivialInt D))).comp (hb₁_cont.sub hb₂_cont)
  have hc₁ : H2pi D (TrivialInt D) c₁ = x₁.1 := Quotient.out_eq' x₁.1
  have hc₂ : H2pi D (TrivialInt D) c₂ = x₂.1 := Quotient.out_eq' x₂.1
  refine Subtype.ext ?_
  rw [← hc₁, ← hc₂]
  change (c₁ : H2 D (TrivialInt D)) = (c₂ : H2 D (TrivialInt D))
  rw [H2pi_eq_iff, mem_B2_iff]
  refine ⟨uFun, hu_cont, funext fun ⟨g, h⟩ ↦ TrivialInt.ext ?_⟩
  have hd1 := congrArg TrivialInt.val (congrFun hb₁_d1 (g, h))
  have hd2 := congrArg TrivialInt.val (congrFun hb₂_d1 (g, h))
  rw [d1_apply, val_nsmul_z2_trivialInt] at hd1
  rw [d1_apply, val_nsmul_z2_trivialInt] at hd2
  rw [d1_apply]
  have hdiff_c : (((c₁ : D × D → TrivialInt D) - c₂) (g, h)).val =
      (c₁.1 (g, h)).val - (c₂.1 (g, h)).val := rfl
  rw [hdiff_c]
  simp only [TrivialInt.val_add, TrivialInt.val_sub, TrivialInt.smul_eq_self] at hd1 hd2 ⊢
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℤ) ≠ 0)
  simp only [mul_add, mul_sub]
  have h_inst10 := hu_spec g
  have h_inst11 := hu_spec h
  have h_inst12 := hu_spec (g * h)
  linarith

private theorem isCyclic_stabilizer_aux (E L : Type) [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] [IsGalois E L] (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥)
    [Algebra.IsUnramifiedAt (𝓞 E) Q] : IsCyclic (MulAction.stabilizer Gal(L/E) Q) :=
  Ideal.isCyclic_stabilizer_of_isUnramifiedAt (K := E) Q hQ

private theorem finite_and_card_le_torsionBy_decomp_h2 {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T})
    {n : ℕ} (hn : 0 < n) :
    Finite {x : H2 (outsideDecompSubgroup E T v.1)
      (TrivialInt (outsideDecompSubgroup E T v.1)) // n • x = 0} ∧
    Nat.card {x : H2 (outsideDecompSubgroup E T v.1)
      (TrivialInt (outsideDecompSubgroup E T v.1)) // n • x = 0} ≤ n := by
  classical
  let G := unramifiedOutsideGaloisGroup E T
  let D := outsideDecompSubgroup E T v.1
  have h_inst13 : CompactSpace D :=
    isCompact_iff_compactSpace.mp (isClosed_outsideDecompSubgroup E T v.1).isCompact
  let Tor := {x : H2 D (TrivialInt D) // n • x = 0}
  let CircTor := AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ)
  have hcard_circ : Nat.card CircTor = n := AddCircle.natCard_torsionBy (1 : ℚ)
  have h_inst14 : Finite CircTor := Nat.finite_of_card_ne_zero (hcard_circ ▸ hn.ne')
  have hbound : ∀ Fsub : Finset Tor, Fsub.card ≤ n := fun Fsub ↦ by
    let K_D : Subgroup D := ⨅ x : Fsub, (decompTorsionChar hn x.1).ker
    have hopen_KD : IsOpen (K_D : Set D) := by
      rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite fun x ↦ isOpen_ker_decompTorsionChar hn x.1
    obtain ⟨U_G, hUG_open, hUG_pre⟩ := isOpen_induced_iff.mp hopen_KD
    have hnhds_G : U_G ∈ nhds (1 : G) := hUG_open.mem_nhds <| by
      have h1 : (1 : D) ∈ Subtype.val ⁻¹' U_G := hUG_pre.symm ▸ K_D.one_mem
      exact h1
    obtain ⟨E_sub, hfinE, hH_sub⟩ :=
      (krullTopology_mem_nhds_one_iff E (↥(unramifiedOutsideMaximalField E T)) U_G).mp hnhds_G
    have h_inst15 : FiniteDimensional E E_sub := hfinE
    obtain ⟨M, ⟨hfinM, hgalM, hurM⟩, hM_le, hfix_le⟩ :=
      exists_galois_unramifiedOutside_fixing_le E_sub.fixingSubgroup_isOpen
    have h_inst16 : FiniteDimensional E M := hfinM
    have h_inst17 : IsGalois E M := hgalM
    have h_inst18 : NumberField M := NumberField.of_module_finite E M
    let w₀ := contractedPlace v.1 hM_le
    have h_inst19 : w₀.asIdeal.LiesOver v.1.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal (contractedPlace_under v.1 hM_le)).symm⟩
    have h_inst20 : Algebra.IsUnramifiedAt (𝓞 E) w₀.asIdeal :=
        hurM v.1 v.2 w₀.asIdeal w₀.isPrime ‹_›
    have h_inst21 : IsCyclic (MulAction.stabilizer Gal(M/E) w₀.asIdeal) :=
      isCyclic_stabilizer_aux E M w₀.asIdeal w₀.ne_bot
    let resGalFun (g : G) : Gal(M/E) :=
      AlgEquiv.restrictNormalHom M
        (galAut (Classical.choose (surjective_unramifiedOutsideMk E T g)))
    have hresGal_comm : ∀ (g : G) (x : M),
        ((resGalFun g x : M) : AlgebraicClosure E) =
          (g ⟨x.1, hM_le x.2⟩ : ↥(unramifiedOutsideMaximalField E T)) := fun g x ↦ by
      set σ := Classical.choose (surjective_unramifiedOutsideMk E T g)
      refine ((galAut σ).restrictNormal_commutes M x).trans ?_
      rw [← Classical.choose_spec (surjective_unramifiedOutsideMk E T g), unramifiedOutsideMk_apply]
      exact ((galAut σ).restrictNormal_commutes (unramifiedOutsideMaximalField E T)
        ⟨x.1, hM_le x.2⟩).symm
    let resGal : G →* Gal(M/E) :=
      { toFun := resGalFun
        map_one' := AlgEquiv.ext fun x ↦ Subtype.ext (hresGal_comm 1 x)
        map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun x ↦ Subtype.ext <| by
          have h1 := hresGal_comm g₁ (resGalFun g₂ x)
          rw [show (⟨(resGalFun g₂ x).1, hM_le (resGalFun g₂ x).2⟩ :
              ↥(unramifiedOutsideMaximalField E T)) =
            g₂ ⟨x.1, hM_le x.2⟩ from Subtype.ext (hresGal_comm g₂ x)] at h1
          exact (hresGal_comm (g₁ * g₂) x).trans h1.symm }
    have hres_stab : ∀ d : D, resGal d.1 ∈ MulAction.stabilizer Gal(M/E) w₀.asIdeal := fun d ↦ by
      rw [MulAction.mem_stabilizer_iff]
      have hcom : (resGal d.1)⁻¹ • w₀.asIdeal = w₀.asIdeal := by
        refine (contractedPlace_smul_asIdeal v.1 hM_le d.1).trans ?_
        rw [D.inv_mem d.2]
        rfl
      calc resGal d.1 • w₀.asIdeal
          = resGal d.1 • ((resGal d.1)⁻¹ • w₀.asIdeal) := by rw [hcom]
        _ = w₀.asIdeal := smul_inv_smul _ _
    let toStab : D →* MulAction.stabilizer Gal(M/E) w₀.asIdeal :=
      (resGal.comp D.subtype).codRestrict _ hres_stab
    have hker_toStab : toStab.ker ≤ K_D := fun d hd ↦ by
      have hfixM : d.1 ∈ (M.comap (unramifiedOutsideMaximalField E T).val).fixingSubgroup :=
        fun y ↦ Subtype.ext <| by
          have h1 := (hresGal_comm d.1 ⟨y.1.1, y.2⟩).symm
          rwa [show resGalFun d.1 = 1 from congrArg Subtype.val hd] at h1
      have hd_pre : d ∈ Subtype.val ⁻¹' U_G := hH_sub (hfix_le hfixM)
      rwa [hUG_pre] at hd_pre
    let Q_D := D ⧸ toStab.ker
    have h_inst22 : Finite Q_D := Finite.of_injective _ (QuotientGroup.kerLift_injective toStab)
    have h_inst23 : IsCyclic toStab.range := Subgroup.isCyclic toStab.range
    let eRange : Q_D ≃* toStab.range := QuotientGroup.quotientKerEquivRange toStab
    have h_inst24 : IsCyclic Q_D := isCyclic_of_surjective eRange.symm eRange.symm.surjective
    obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := Q_D)
    let descHom (x : Fsub) : Q_D →* Multiplicative CircTor :=
      QuotientGroup.lift toStab.ker (decompTorsionChar hn x.1) fun d hd ↦
        (Subgroup.mem_iInf.mp (hker_toStab hd)) x
    have hdesc_inj : Function.Injective (fun x : Fsub ↦ descHom x gen) := fun x₁ x₂ hgen_eq ↦
      Subtype.ext <| decompTorsionChar_injective hn <| MonoidHom.ext fun d ↦ by
        obtain ⟨m, hm⟩ := hgen (QuotientGroup.mk d)
        dsimp only at hgen_eq hm
        change descHom x₁ (QuotientGroup.mk d) = descHom x₂ (QuotientGroup.mk d)
        rw [← hm, map_zpow, map_zpow, hgen_eq]
    have h_inst25 : Fintype (Multiplicative CircTor) := Fintype.ofFinite _
    have hle := Fintype.card_le_of_injective (fun x : Fsub ↦ descHom x gen) hdesc_inj
    rwa [Fintype.card_coe, ← Nat.card_eq_fintype_card,
      show Nat.card (Multiplicative CircTor) = n from hcard_circ] at hle
  have hfin_tor : Finite Tor := by
    by_contra hinf
    have h_inst26 : Infinite Tor := not_finite_iff_infinite.mp hinf
    obtain ⟨Fsub, _⟩ := Infinite.exists_subset_card_eq Tor (n + 1)
    exact absurd (hbound Fsub) (by omega)
  have h_inst27 : Fintype Tor := Fintype.ofFinite Tor
  exact ⟨hfin_tor, (Nat.card_eq_fintype_card (α := Tor)).trans_le (hbound Finset.univ)⟩

private theorem exists_pair_br_of_torsion {ℓ : ℕ} {E : Type} [Field E] [NumberField E]
    {v₀ v₁ : HeightOneSpectrum (𝓞 E)} (hne : v₁ ≠ v₀) (k : ℕ)
    (a : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((ℓ ^ k : ℕ) : ℤ)) :
    ∃ β : Br E, (ℓ ^ k) • β = 0 ∧ finiteInvAt E v₁ β = a.1 ∧
      ∀ v : HeightOneSpectrum (𝓞 E), v ≠ v₁ → v ≠ v₀ → finiteInvAt E v β = 0 := by
  classical
  let S_pair : Finset (HeightOneSpectrum (𝓞 E)) := {v₀, v₁}
  let f : HeightOneSpectrum (𝓞 E) → AddCircle (1 : ℚ) := fun v ↦
    if v = v₁ then a.1 else if v = v₀ then -a.1 else 0
  have hf_supp : ∀ v ∉ S_pair, f v = 0 := fun v hv ↦ by
    simp only [S_pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [f, hv.1, hv.2]
  have ha_tors : (ℓ ^ k) • a.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp a.2
  have hf_tors : ∀ v, (ℓ ^ k) • f v = 0 := fun v ↦ by
    by_cases h1 : v = v₁
    · simp [f, h1, ha_tors]
    · by_cases h0 : v = v₀
      · simp [f, h0, ha_tors]
      · simp [f, h1, h0]
  have hf_sum : ∑ v ∈ S_pair, f v = 0 := by
    rw [Finset.sum_pair hne.symm]
    simp [f, hne.symm]
  obtain ⟨β, hβ_tors, hβ_inv⟩ := exists_outside_br_of_sum_eq_zero S_pair k f hf_supp hf_tors hf_sum
  exact ⟨β, hβ_tors, (hβ_inv v₁).trans (by simp [f]),
    fun v hn1 hn0 ↦ (hβ_inv v).trans (by simp [f, hn1, hn0])⟩

private def unitOutsideCoordH2 (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T}) :
    H2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T) →+
      H2 (outsideDecompSubgroup E T v.1) (TrivialInt (outsideDecompSubgroup E T v.1)) :=
  (outsideDivisorCoordH2 E T v).comp
    ((explicitCoeff2 (unramifiedOutsideGaloisGroup E T) (sClosureQuotient E T)
      (sClosureToDivisorHom E T) continuous_of_discreteTopology).comp
      (explicitCoeff2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T)
        (sClosureQuotientShortExact E T).projDistribMulActionHom
        continuous_of_discreteTopology))

private theorem unitOutsideCoordH2_eq_zero_of_finiteInvAt_eq_zero {E : Type} [Field E]
    [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (z : H2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T))
    (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T})
    (hinv : finiteInvAt E v.1 (sClosureToBr E T z) = 0) :
    unitOutsideCoordH2 E T v z = 0 :=
  (outsideDivisorH2Equiv_apply _ v).symm.trans
    (outsideDivisorCoord_eq_zero_of_finiteInvAt_eq_zero z v hinv)

private theorem eq_of_decompCoord_eq {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (hTℓ : primesAboveSet E ℓ ⊆ T) (v₁ : {v : HeightOneSpectrum (𝓞 E) // v ∉ T}) (k : ℕ)
    {z₁ z₂ : H2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T)}
    (hz₁_tors : (ℓ ^ k) • z₁ = 0) (hz₂_tors : (ℓ ^ k) • z₂ = 0)
    (hother₁ : ∀ v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T},
      v ≠ v₁ → unitOutsideCoordH2 E T v z₁ = 0)
    (hother₂ : ∀ v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T},
      v ≠ v₁ → unitOutsideCoordH2 E T v z₂ = 0)
    (hv₁_eq : unitOutsideCoordH2 E T v₁ z₁ = unitOutsideCoordH2 E T v₁ z₂) :
    finiteInvAt E v₁.1 (sClosureToBr E T z₁) = finiteInvAt E v₁.1 (sClosureToBr E T z₂) := by
  let G := unramifiedOutsideGaloisGroup E T
  have hdiff_tors : (ℓ ^ k) • (z₁ - z₂) = 0 := by
    rw [smul_sub, hz₁_tors, hz₂_tors, sub_self]
  have hdiff_div : explicitCoeff2 G (sClosureQuotient E T) (sClosureToDivisorHom E T)
      continuous_of_discreteTopology
      (explicitCoeff2 G (SClosureFieldUnitsAdd E T)
        (sClosureQuotientShortExact E T).projDistribMulActionHom
        continuous_of_discreteTopology (z₁ - z₂)) = 0 := by
    apply (outsideDivisorH2Equiv E T).injective
    rw [(outsideDivisorH2Equiv E T).map_zero]
    refine DFinsupp.ext fun v ↦ (outsideDivisorH2Equiv_apply _ v).trans ?_
    change unitOutsideCoordH2 E T v (z₁ - z₂) = 0
    rw [(unitOutsideCoordH2 E T v).map_sub]
    by_cases hv : v = v₁
    · exact sub_eq_zero.mpr (hv ▸ hv₁_eq)
    · exact sub_eq_zero.mpr ((hother₁ v hv).trans (hother₂ v hv).symm)
  have hproj_tors : (ℓ ^ k) • explicitCoeff2 G (SClosureFieldUnitsAdd E T)
      (sClosureQuotientShortExact E T).projDistribMulActionHom
      continuous_of_discreteTopology (z₁ - z₂) = 0 := by
    let projH2 := explicitCoeff2 G (SClosureFieldUnitsAdd E T)
      (sClosureQuotientShortExact E T).projDistribMulActionHom continuous_of_discreteTopology
    exact (map_nsmul projH2 (ℓ ^ k) (z₁ - z₂)).symm.trans
      ((congrArg projH2 hdiff_tors).trans projH2.map_zero)
  have hmem_ker : z₁ - z₂ ∈ (explicitCoeff2 G (SClosureFieldUnitsAdd E T)
      (sClosureQuotientShortExact E T).projDistribMulActionHom
      continuous_of_discreteTopology).ker :=
    sClosureQuotientH2_to_outsideDivisor_injective_on_pPrimary hTℓ hproj_tors hdiff_div
  rw [← (sClosureQuotientShortExact E T).explicitLongExact_H2B] at hmem_ker
  obtain ⟨u, hu⟩ := hmem_ker
  have hinv0 : finiteInvAt E v₁.1 (sClosureToBr E T (z₁ - z₂)) = 0 := by
    rw [← hu]
    exact finiteInvAt_sClosureToBr_eq_zero_of_units u v₁.2
  rw [map_sub, map_sub, sub_eq_zero] at hinv0
  exact hinv0

private theorem surjective_of_injective_of_natCard_le {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hf : Function.Injective f) (hle : Nat.card β ≤ Nat.card α) :
    Function.Surjective f := by
  have heq : Nat.card α = Nat.card β := le_antisymm (Nat.card_le_card_of_injective f hf) hle
  let eα := Finite.equivFin α
  let eβ := (Finite.equivFin β).trans (finCongr heq.symm)
  have hg_surj := Finite.surjective_of_injective
    (eβ.injective.comp (hf.comp eα.symm.injective) : Function.Injective (eβ ∘ f ∘ eα.symm))
  intro b
  obtain ⟨i, hi⟩ := hg_surj (eβ b)
  exact ⟨eα.symm i, eβ.injective hi⟩

private theorem surjective_decompCoord_on_pPrimary {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (hTℓ : primesAboveSet E ℓ ⊆ T) (v₁ : {v : HeightOneSpectrum (𝓞 E) // v ∉ T}) (k : ℕ)
    (y : {x : H2 (outsideDecompSubgroup E T v₁.1)
      (TrivialInt (outsideDecompSubgroup E T v₁.1)) // (ℓ ^ k) • x = 0}) :
    ∃ z : H2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T),
      (ℓ ^ k) • z = 0 ∧
      (∀ v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T},
        v ≠ v₁ → unitOutsideCoordH2 E T v z = 0) ∧
      unitOutsideCoordH2 E T v₁ z = y.1 := by
  let D := outsideDecompSubgroup E T v₁.1
  have hlk_pos : 0 < ℓ ^ k := pow_pos hℓ.out.pos k
  obtain ⟨v₀, hv₀_mem⟩ := nonempty_primesAboveSet (ℓ := ℓ) E
  have hv₀_T : v₀ ∈ T := hTℓ hv₀_mem
  have hv₁_ne_v₀ : v₁.1 ≠ v₀ := fun heq ↦ v₁.2 (heq ▸ hv₀_T)
  let CircTor := AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((ℓ ^ k : ℕ) : ℤ)
  let DecompTor := {x : H2 D (TrivialInt D) // (ℓ ^ k) • x = 0}
  choose pairBr hpairBr_tors hpairBr_v1 hpairBr_other using fun a : CircTor ↦
    exists_pair_br_of_torsion hv₁_ne_v₀ k a
  choose liftZ hliftZ_tors hliftZ_br using fun a : CircTor ↦
    exists_sClosureToBr_eq_of_pow_nsmul_eq_zero hTℓ (pairBr a) (hpairBr_tors a)
  have hother : ∀ (a : CircTor) (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T}),
      v ≠ v₁ → unitOutsideCoordH2 E T v (liftZ a) = 0 := fun a v hv_ne ↦
    unitOutsideCoordH2_eq_zero_of_finiteInvAt_eq_zero (liftZ a) v
      ((congrArg (finiteInvAt E v.1) (hliftZ_br a)).trans
        (hpairBr_other a v.1 (fun heq ↦ hv_ne (Subtype.ext heq)) (fun heq ↦ v.2 (heq ▸ hv₀_T))))
  let mapTor : CircTor → DecompTor := fun a ↦
    ⟨unitOutsideCoordH2 E T v₁ (liftZ a), by
      rw [← map_nsmul (unitOutsideCoordH2 E T v₁), hliftZ_tors a, map_zero]⟩
  have hmapTor_inj : Function.Injective mapTor := fun a₁ a₂ hmap ↦ by
    have hinv_eq := eq_of_decompCoord_eq hTℓ v₁ k (hliftZ_tors a₁) (hliftZ_tors a₂)
      (hother a₁) (hother a₂) (congrArg Subtype.val hmap)
    rw [hliftZ_br a₁, hliftZ_br a₂, hpairBr_v1 a₁, hpairBr_v1 a₂] at hinv_eq
    exact Subtype.ext hinv_eq
  obtain ⟨hfin_D, hle_D⟩ := finite_and_card_le_torsionBy_decomp_h2 v₁ hlk_pos
  have hcard_C : Nat.card CircTor = ℓ ^ k := AddCircle.natCard_torsionBy (1 : ℚ)
  have h_inst28 : Finite CircTor := Nat.finite_of_card_ne_zero (hcard_C.trans_ne hlk_pos.ne')
  obtain ⟨a, ha⟩ := @surjective_of_injective_of_natCard_le _ _ inferInstance hfin_D
    mapTor hmapTor_inj (hcard_C.symm ▸ hle_D) y
  exact ⟨liftZ a, hliftZ_tors a, hother a, congrArg Subtype.val ha⟩

private theorem locallyCompact_unramifiedOutside (E : Type*) [Field E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    LocallyCompactSpace (unramifiedOutsideGaloisGroup E T) := by
  have h_inst29 : R1Space (unramifiedOutsideGaloisGroup E T) :=
      @T2Space.r1Space _ _ krullTopology_t2
  have h_inst30 : WeaklyLocallyCompactSpace (unramifiedOutsideGaloisGroup E T) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

private theorem pow_nsmul_h3_sClosureUnitsAdd_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTℓ : primesAboveSet E ℓ ⊆ T) {k : ℕ}
    {x : continuousCohomology 3
      (ofDiscreteModule ℤ (unramifiedOutsideGaloisGroup E T) (SClosureUnitsAdd E T))}
    (hx : (ℓ ^ k) • x = 0) : x = 0 := by
  classical
  let G := unramifiedOutsideGaloisGroup E T
  have h_inst31 : LocallyCompactSpace G := locallyCompact_unramifiedOutside E T
  let ses := sClosureQuotientShortExact E T
  have himg_tors : (ℓ ^ k) • (coeffMap
      (ofDiscreteModuleMap ses.incl.toIntLinearMap ses.incl_equivariant) 3 x) = 0 := by
    rw [← map_nsmul, hx, map_zero]
  obtain ⟨c_raw, hc_raw⟩ := (ses.longExact_exact₁ 2 x).1
    (pow_nsmul_h3_closureUnits_eq_zero hℓ2 hTℓ himg_tors)
  obtain ⟨c_cont, ⟨b, hb⟩, hc_delta⟩ := exists_mem_primaryComponent_apply_eq
    (ses.delta 2).hom hℓ.out (isAddTorsion_continuousCohomology (k := ℤ) 1 c_raw)
    ⟨k, hc_raw ▸ hx⟩
  rw [hc_raw] at hc_delta
  let q₂ : H2 G (sClosureQuotient E T) :=
    (explicitH2AddEquivContinuousCohomology G (sClosureQuotient E T)).symm c_cont
  have hq₂_tors : (ℓ ^ b) • q₂ = 0 := by
    dsimp only [q₂]
    rw [← map_nsmul, hb, map_zero]
  let qCoord (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T}) :
      H2 G (sClosureQuotient E T) →+
        H2 (outsideDecompSubgroup E T v.1) (TrivialInt (outsideDecompSubgroup E T v.1)) :=
    (outsideDivisorCoordH2 E T v).comp
      (explicitCoeff2 G (sClosureQuotient E T) (sClosureToDivisorHom E T)
        continuous_of_discreteTopology)
  have hfin_supp : {v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T} | qCoord v q₂ ≠ 0}.Finite :=
    hasFiniteSupport_outsideDivisorCoordH2 E T _
  let S_supp := hfin_supp.toFinset
  have hf_tors : ∀ v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T},
      (ℓ ^ b) • qCoord v q₂ = 0 := fun v ↦ by
    rw [← map_nsmul (qCoord v), hq₂_tors, map_zero]
  choose zLift hz_tors hz_other hz_self using fun v : {v : HeightOneSpectrum (𝓞 E) // v ∉ T} ↦
    surjective_decompCoord_on_pPrimary hTℓ v b ⟨qCoord v q₂, hf_tors v⟩
  let zSum : H2 G (SClosureFieldUnitsAdd E T) := ∑ v ∈ S_supp, zLift v
  let qSum : H2 G (sClosureQuotient E T) :=
    explicitCoeff2 G (SClosureFieldUnitsAdd E T) ses.projDistribMulActionHom
      continuous_of_discreteTopology zSum
  have hzSum_tors : (ℓ ^ b) • zSum = 0 := by
    dsimp only [zSum]
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun v _ ↦ hz_tors v
  have hdiff_tors : (ℓ ^ b) • (qSum - q₂) = 0 := by
    dsimp only [qSum]
    rw [smul_sub, ← map_nsmul, hzSum_tors, map_zero, hq₂_tors, sub_self]
  have hdiff_div : explicitCoeff2 G (sClosureQuotient E T) (sClosureToDivisorHom E T)
      continuous_of_discreteTopology (qSum - q₂) = 0 := by
    apply (outsideDivisorH2Equiv E T).injective
    rw [(outsideDivisorH2Equiv E T).map_zero]
    refine DFinsupp.ext fun v ↦ (outsideDivisorH2Equiv_apply _ v).trans ?_
    change qCoord v (qSum - q₂) = 0
    rw [(qCoord v).map_sub, sub_eq_zero]
    have hsum_v : qCoord v qSum = ∑ w ∈ S_supp, unitOutsideCoordH2 E T v (zLift w) := by
      dsimp only [qSum, zSum]
      rw [map_sum, map_sum]
      rfl
    rw [hsum_v]
    by_cases hv : v ∈ S_supp
    · refine (Finset.sum_eq_single v ?_ (fun hnot ↦ absurd hv hnot)).trans (hz_self v)
      intro w _ hwv
      exact hz_other w v hwv.symm
    · have hv0 : qCoord v q₂ = 0 := by
        by_contra hne
        exact hv (hfin_supp.mem_toFinset.mpr hne)
      refine (Finset.sum_eq_zero fun w hw ↦ ?_).trans hv0.symm
      exact hz_other w v (fun hvw ↦ hv (hvw ▸ hw))
  have hqSum_eq : qSum = q₂ :=
    sub_eq_zero.mp (sClosureQuotientH2_to_outsideDivisor_injective_on_pPrimary hTℓ hdiff_tors
      hdiff_div)
  let z_cont := explicitH2AddEquivContinuousCohomology G (SClosureFieldUnitsAdd E T) zSum
  have hc_cont_eq : coeffMap
      (ofDiscreteModuleMap ses.proj.toIntLinearMap ses.proj_equivariant) 2 z_cont = c_cont := by
    rw [← ses.ofDiscreteModuleMap_projDistribMulActionHom,
      explicitH2AddEquivContinuousCohomology_coeffMap]
    change explicitH2AddEquivContinuousCohomology G _ qSum = c_cont
    rw [hqSum_eq,
      (explicitH2AddEquivContinuousCohomology G (sClosureQuotient E T)).apply_symm_apply]
  rw [← hc_delta, ← hc_cont_eq]
  exact (ses.longExact_exact₃ 2).apply_apply_eq_zero z_cont

private theorem surjective_ell_nsmul_sClosureUnitsH2_pPrimary {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTℓ : primesAboveSet E ℓ ⊆ T) {k : ℕ}
    {u : H2 (unramifiedOutsideGaloisGroup E T) (SClosureUnitsAdd E T)}
    (hu_tors : (ℓ ^ k) • u = 0) :
    ∃ u' : H2 (unramifiedOutsideGaloisGroup E T) (SClosureUnitsAdd E T),
      (ℓ ^ (k + 1)) • u' = 0 ∧ ℓ • u' = u := by
  classical
  let G := unramifiedOutsideGaloisGroup E T
  let ses := sClosureQuotientShortExact E T
  let β := sClosureToBr E T (explicitCoeff2 G (SClosureUnitsAdd E T) (sClosureUnitsInclHom E T)
    continuous_of_discreteTopology u)
  have hβ_tors : (ℓ ^ k) • β = 0 := by
    dsimp only [β]
    rw [← map_nsmul, ← map_nsmul, hu_tors, map_zero, map_zero]
  obtain ⟨v₀, hv₀_mem⟩ := nonempty_primesAboveSet (ℓ := ℓ) E
  have hv₀_T : v₀ ∈ T := hTℓ hv₀_mem
  let S_fin : Finset (HeightOneSpectrum (𝓞 E)) := insert v₀ (brauerSupport E β)
  have hdiv_circ : ∀ x : AddCircle (1 : ℚ), (ℓ ^ k) • x = 0 →
      ∃ y : AddCircle (1 : ℚ), ℓ • y = x ∧ (ℓ ^ (k + 1)) • y = 0 := fun x hx ↦ by
    obtain ⟨m, hm⟩ := AddCircle.exists_zsmul_eq_of_mem_torsionBy (1 : ℚ)
      (Nat.cast_ne_zero.mpr (pow_pos hℓ.out.pos k).ne') hx
    let y : AddCircle (1 : ℚ) := ((m : ℚ) / ((ℓ ^ (k + 1) : ℕ) : ℚ) : AddCircle (1 : ℚ))
    refine ⟨y, ?_, ?_⟩
    · dsimp only [y]
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      have hrat : (ℓ : ℚ) * ((m : ℚ) / ((ℓ ^ (k + 1) : ℕ) : ℚ)) =
          (m : ℚ) * (1 / ((ℓ ^ k : ℕ) : ℚ)) := by
        have hl_ne : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
        have hlk_ne : ((ℓ ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hℓ.out.pos k).ne'
        rw [pow_succ', Nat.cast_mul]
        field_simp [hl_ne, hlk_ne]
      rw [hrat]
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul] at hm
      exact hm
    · dsimp only [y]
      rw [← natCast_zsmul]
      exact AddCircle.zsmul_coe_eq_zero (c := m) (by
        have hl_ne : (((ℓ ^ (k + 1) : ℕ) : ℚ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_pos hℓ.out.pos (k + 1)).ne'
        exact mul_div_cancel₀ (m : ℚ) hl_ne)
  choose halfInv hhalf_mul hhalf_tors using fun v : HeightOneSpectrum (𝓞 E) ↦
    hdiv_circ (finiteInvAt E v β) (by rw [← map_nsmul, hβ_tors, map_zero])
  let f : HeightOneSpectrum (𝓞 E) → AddCircle (1 : ℚ) := fun v ↦
    if v = v₀ then -∑ w ∈ S_fin.erase v₀, halfInv w
    else if v ∈ S_fin then halfInv v else 0
  have hf_supp : ∀ v ∉ S_fin, f v = 0 := fun v hv ↦ by
    have hv0 : v ≠ v₀ := fun heq ↦ hv (heq ▸ Finset.mem_insert_self v₀ _)
    simp [f, hv0, hv]
  have hf_tors : ∀ v, (ℓ ^ (k + 1)) • f v = 0 := fun v ↦ by
    by_cases hv0 : v = v₀
    · simp only [f, hv0, ↓reduceIte, smul_neg, neg_eq_zero, Finset.smul_sum]
      exact Finset.sum_eq_zero fun w _ ↦ hhalf_tors w
    · by_cases hvS : v ∈ S_fin
      · simp [f, hv0, hvS, hhalf_tors v]
      · simp [f, hv0, hvS]
  have hf_sum : ∑ v ∈ S_fin, f v = 0 := by
    rw [← Finset.add_sum_erase S_fin f (Finset.mem_insert_self v₀ _)]
    have herase : ∑ w ∈ S_fin.erase v₀, f w = ∑ w ∈ S_fin.erase v₀, halfInv w :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [Finset.mem_erase] at hw
        simp [f, hw.1, hw.2]
    simp [f, herase]
  obtain ⟨β', hβ'_tors, hβ'_inv⟩ := exists_outside_br_of_sum_eq_zero S_fin (k + 1) f hf_supp
    hf_tors hf_sum
  have hβ'_mul : ℓ • β' = β := by
    apply brLocalization_injective E
    rw [map_nsmul]
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · apply (invMap (v.adicCompletion E)).injective
      rw [Prod.smul_fst, DFinsupp.nsmul_apply, map_nsmul, brLocalization_fst_apply,
        brLocalization_fst_apply, ← finiteInvAt_apply, ← finiteInvAt_apply, hβ'_inv v]
      by_cases hv0 : v = v₀
      · rw [hv0]
        have hrec := (sumLocalInv_brLocalization E β
          (Finset.subset_insert v₀ (brauerSupport E β))).symm.trans
          (sumLocalInv_brLocalization_eq_zero E β)
        have hinf0 : (∑ w : InfinitePlace E, infiniteInvAt E w β) = 0 :=
          Finset.sum_eq_zero fun w _ ↦
            infiniteInvAt_eq_zero_of_isComplex E w (IsTotallyComplex.isComplex w) β
        rw [hinf0, add_zero, ← Finset.add_sum_erase S_fin _ (Finset.mem_insert_self v₀ _)] at hrec
        simp only [f, ↓reduceIte, smul_neg, Finset.smul_sum]
        have hsum_mul : ∑ w ∈ S_fin.erase v₀, ℓ • halfInv w =
            ∑ w ∈ S_fin.erase v₀, finiteInvAt E w β :=
          Finset.sum_congr rfl fun w _ ↦ hhalf_mul w
        rw [hsum_mul, eq_neg_of_add_eq_zero_left hrec]
      · by_cases hvS : v ∈ S_fin
        · simp [f, hv0, hvS, hhalf_mul v]
        · have hnot : v ∉ brauerSupport E β := fun hm ↦ hvS (Finset.mem_insert_of_mem hm)
          simp [f, hv0, hvS, finiteInvAt_eq_zero_of_notMem_brauerSupport E hnot]
    · rw [Prod.smul_snd, Pi.smul_apply, brLocalization_snd_apply, brLocalization_snd_apply,
        (infiniteInvAt_eq_zero_iff E w β').mp
          (infiniteInvAt_eq_zero_of_isComplex E w (IsTotallyComplex.isComplex w) β'),
        (infiniteInvAt_eq_zero_iff E w β).mp
          (infiniteInvAt_eq_zero_of_isComplex E w (IsTotallyComplex.isComplex w) β), smul_zero]
  have hout' : ∀ v ∉ T, finiteInvAt E v β' = 0 := fun v hv ↦ by
    rw [hβ'_inv v]
    have hv0 : v ≠ v₀ := fun heq ↦ hv (heq ▸ hv₀_T)
    have hv_not_supp : v ∉ brauerSupport E β :=
      fun hm ↦ (mem_brauerSupport E).mp hm (finiteInvAt_sClosureToBr_eq_zero_of_units u hv)
    have hv_not_S : v ∉ S_fin := by simp [S_fin, hv0, hv_not_supp]
    simp [f, hv0, hv_not_S]
  obtain ⟨u', hu'_tors, hu'_br⟩ := exists_sClosureUnitsH2_of_outside_finiteInvAt_eq_zero hTℓ
    hβ'_tors hout'
  refine ⟨u', hu'_tors, ?_⟩
  have hdiff_br : sClosureToBr E T (explicitCoeff2 G (SClosureUnitsAdd E T)
      (sClosureUnitsInclHom E T) continuous_of_discreteTopology (ℓ • u' - u)) = 0 := by
    rw [map_sub, map_nsmul, map_sub, map_nsmul, hu'_br, hβ'_mul,
      sub_self]
  have hdiff_ker : ℓ • u' - u ∈ (explicitCoeff2 G (SClosureUnitsAdd E T)
      ses.inclDistribMulActionHom continuous_of_discreteTopology).ker :=
    sClosureToBr_injective E T (hdiff_br.trans (map_zero _).symm)
  rw [← ses.explicitLongExact_H2A] at hdiff_ker
  obtain ⟨q₁, hq₁⟩ := hdiff_ker
  let sesC := sClosureClassCokerShortExact E T
  have h_inst32 : Subsingleton (H1 G (outsideDivisorModule E T)) :=
    subsingleton_h1_outsideDivisorModule E T
  have hq₁_ker : q₁ ∈ (explicitCoeff1 G (sClosureQuotient E T) sesC.inclDistribMulActionHom
      continuous_of_discreteTopology).ker := Subsingleton.elim _ 0
  rw [← sesC.explicitLongExact_H1A] at hq₁_ker
  obtain ⟨c₀, rfl⟩ := hq₁_ker
  obtain ⟨m, _, hcop, hmc_val⟩ := exists_coprime_nsmul_sClosureClassCoker_eq_zero hTℓ c₀.1
  have hm_diff : m • (ℓ • u' - u) = 0 := by
    rw [← hq₁, ← map_nsmul, ← map_nsmul, show m • c₀ = 0 from Subtype.ext hmc_val,
      map_zero, map_zero]
  have hlk_diff : (ℓ ^ k) • (ℓ • u' - u) = 0 := by
    rw [smul_sub, ← mul_nsmul', ← pow_succ, hu'_tors, hu_tors, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_coprime_nsmul_eq_zero (hcop.pow_left k) hlk_diff hm_diff)

/-- Every class in $H^2_{\mathrm{cont}}(G_{E, T}, \mu_m(E_T))$ is $m$-torsion. -/
@[scoped simp]
theorem nsmul_h2_sClosureRootsAdd_eq_zero (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) (m : ℕ)
    (w : H2 (unramifiedOutsideGaloisGroup E T) (SClosureRootsAdd E T m)) :
    m • w = 0 :=
  nsmul_H2_eq_zero SClosureRootsAdd.nsmul_self_eq_zero w

/-- **Vanishing of $H^3_{\mathrm{cont}}(G_{E, T}, \mu_\ell(E_T))$ over totally complex fields**:
for an odd prime $\ell \ne 2$, a totally complex number field $E$, and $T \supseteq S_{E, \ell}$,
$H^3_{\mathrm{cont}}(G_{E, T}, \mu_\ell(E_T)) = 0$. -/
theorem subsingleton_h3_modEll_of_totallyComplex {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTℓ : primesAboveSet E ℓ ⊆ T) :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (unramifiedOutsideGaloisGroup E T) (SClosureRootsAdd E T (ℓ ^ 1)))) := by
  let G := unramifiedOutsideGaloisGroup E T
  have h_inst33 : LocallyCompactSpace G := locallyCompact_unramifiedOutside E T
  let sesK := sClosureKummerShortExact E T hTℓ 1
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have ha : (ℓ ^ 1) • x = 0 :=
    nsmul_continuousCohomology_eq_zero (X := ofDiscreteModule ℤ G
      (SClosureRootsAdd E T (ℓ ^ 1))) SClosureRootsAdd.nsmul_self_eq_zero 3 x
  have himg_tors : (ℓ ^ 1) • coeffMap
      (ofDiscreteModuleMap sesK.incl.toIntLinearMap sesK.incl_equivariant) 3 x = 0 := by
    rw [← map_nsmul, ha, map_zero]
  obtain ⟨c_raw, hc_raw⟩ := (sesK.longExact_exact₁ 2 x).1
    (pow_nsmul_h3_sClosureUnitsAdd_eq_zero hℓ2 hTℓ himg_tors)
  obtain ⟨c_cont, ⟨b, hb⟩, hc_delta⟩ := exists_mem_primaryComponent_apply_eq
    (sesK.delta 2).hom hℓ.out (isAddTorsion_continuousCohomology (k := ℤ) 1 c_raw)
    ⟨1, hc_raw ▸ ha⟩
  rw [hc_raw] at hc_delta
  let u := (explicitH2AddEquivContinuousCohomology G (SClosureUnitsAdd E T)).symm c_cont
  have hu_tors : (ℓ ^ b) • u = 0 := by
    dsimp only [u]
    rw [← map_nsmul, hb, map_zero]
  obtain ⟨u', _, hu'_mul⟩ := surjective_ell_nsmul_sClosureUnitsH2_pPrimary hTℓ hu_tors
  let u'_cont := explicitH2AddEquivContinuousCohomology G (SClosureUnitsAdd E T) u'
  have hc_cont_eq : coeffMap
      (ofDiscreteModuleMap sesK.proj.toIntLinearMap sesK.proj_equivariant) 2 u'_cont = c_cont := by
    rw [← sesK.ofDiscreteModuleMap_projDistribMulActionHom,
      explicitH2AddEquivContinuousCohomology_coeffMap,
      explicitCoeff2_eq_nsmul G (SClosureUnitsAdd E T) sesK.projDistribMulActionHom
        continuous_of_discreteTopology
        (fun y ↦ by
          rw [sesK.projDistribMulActionHom_apply]
          rfl),
      pow_one, hu'_mul,
      (explicitH2AddEquivContinuousCohomology G (SClosureUnitsAdd E T)).apply_symm_apply]
  rw [← hc_delta, ← hc_cont_eq]
  exact (sesK.longExact_exact₃ 2).apply_apply_eq_zero u'_cont

end DegreeThreeKummer

end PaperLib.NumberTheory.Iwasawa

end
