/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.FontaineIwasawa.FontainePeriodRings
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character

/-!
# Fontaine's Full Crystalline Period Ring $B_{\mathrm{cris}}$

Under standard Lean axioms, this module lifts the crystalline Frobenius endomorphism and
group actions on integral perfectoid rings functorially through Berthelot's divided-power
envelope, $(p)$-adic completion, and $p$-inversion to $B_{\mathrm{cris}}^+(R)$, constructs the
cyclotomic-period localization $B_{\mathrm{cris}}(R, \chi)$ equipped with its $\mathbb{Q}_p$-algebra
structure, crystalline Frobenius endomorphism, and $\mathbb{Q}_p$-linear $G$-action, extends
isometric $G_{\mathbb{Q}_p}$-automorphisms continuously to the valuation ring
$\mathcal{O}_{\mathbb{C}_p}$, and specializes to Fontaine's full crystalline period ring
$B_{\mathrm{cris}} = B_{\mathrm{cris}}^+(\mathcal{O}_{\mathbb{C}_p})[1 / t]$.

## Main declarations

* **Functorial Frobenius and group action on $B_{\mathrm{cris}}^+(R)$**:
  `Iwasawa.bcrisPlusFrob`, `Iwasawa.bcrisPlusGal`, `Iwasawa.bcrisPlusGal_one`,
  `Iwasawa.bcrisPlusGal_mul`, `Iwasawa.bcrisPlusFrob_comm_gal`, `Iwasawa.BcrisPlusCarrier`,
  `Iwasawa.instCommRingBcrisPlusCarrier`, `Iwasawa.bcrisPlusCarrierRingEquiv`,
  `Iwasawa.instAlgebraPadicIntBcrisPlusCarrier`.
* **Cyclotomic period localization and Fontaine's $B_{\mathrm{cris}}$**:
  `Iwasawa.bcrisCyclotomicSubmonoid`, `Iwasawa.bcrisCyclotomicSubmonoid_le_nonZeroDivisors`,
  `Iwasawa.BcrisOf`, `Iwasawa.instCommRingBcrisOf`, `Iwasawa.bcrisLocalizationRingEquiv`,
  `Iwasawa.padicToBcris`, `Iwasawa.instAlgebraPadicBcrisOf`, `Iwasawa.bcrisFrob`,
  `Iwasawa.bcrisGalHom`, `Iwasawa.instMulSemiringActionBcrisOf`,
  `Iwasawa.instSMulCommClassPadicBcrisOf`, `Iwasawa.bcrisFrob_padicToBcris`,
  `Iwasawa.bcrisFrob_smul`, `Iwasawa.padicComplexPowerBoundedGalHom`,
  `Iwasawa.instMulSemiringActionGaloisPowerBounded`, `Iwasawa.Bcris`.

## Implementation notes

None.
-/

public section

noncomputable section

open DividedPowers PadicHodge TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped nonZeroDivisors

namespace Iwasawa

section FontaineBcris

private def dpEnvelopeMapEnd {A B : Type*} [CommRing A] {I : Ideal A} (hI : DividedPowers I)
    [CommRing B] [Algebra A B] {J : Ideal B} (hIJ : I.map (algebraMap A B) ≤ J)
    (f : B →ₐ[A] B) (hf : J.map f.toRingHom ≤ J) :
    DPEnvelope hI J →ₐ[A] DPEnvelope hI J :=
  DPEnvelope.lift (DPEnvelope.dividedPowers hI J) (DPEnvelope.isDPMorphism_algebraMap_A hIJ)
    ((IsScalarTower.toAlgHom A B (DPEnvelope hI J)).comp f)
    (by
      change Ideal.map ((IsScalarTower.toAlgHom A B (DPEnvelope hI J)).toRingHom.comp
        f.toRingHom) J ≤ _
      rw [← Ideal.map_map]
      exact (Ideal.map_mono hf).trans (DPEnvelope.map_algebraMap_le_dpIdeal hI J))

private lemma dpEnvelopeMapEnd_id {A B : Type*} [CommRing A] {I : Ideal A} (hI : DividedPowers I)
    [CommRing B] [Algebra A B] {J : Ideal B} (hIJ : I.map (algebraMap A B) ≤ J)
    (hid : J.map (AlgHom.id A B).toRingHom ≤ J) :
    dpEnvelopeMapEnd hI hIJ (AlgHom.id A B) hid = AlgHom.id A (DPEnvelope hI J) :=
  (DPEnvelope.lift_unique _ (DPEnvelope.isDPMorphism_algebraMap_A hIJ) _ _
    (f := AlgHom.id A (DPEnvelope hI J)) ⟨(Ideal.map_id _).le, fun _ _ ↦ rfl⟩ fun _ ↦ rfl).symm

private lemma dpEnvelopeMapEnd_comp {A B : Type*} [CommRing A] {I : Ideal A} (hI : DividedPowers I)
    [CommRing B] [Algebra A B] {J : Ideal B} (hIJ : I.map (algebraMap A B) ≤ J)
    (f g : B →ₐ[A] B) (hf : J.map f.toRingHom ≤ J) (hg : J.map g.toRingHom ≤ J)
    (hfg : J.map (f.comp g).toRingHom ≤ J) :
    dpEnvelopeMapEnd hI hIJ (f.comp g) hfg =
      (dpEnvelopeMapEnd hI hIJ f hf).comp (dpEnvelopeMapEnd hI hIJ g hg) :=
  (DPEnvelope.lift_unique _ (DPEnvelope.isDPMorphism_algebraMap_A hIJ) _ _
    (f := (dpEnvelopeMapEnd hI hIJ f hf).comp (dpEnvelopeMapEnd hI hIJ g hg))
    ((DPEnvelope.isDPMorphism_lift _ (DPEnvelope.isDPMorphism_algebraMap_A hIJ) _ _).comp _
      (DPEnvelope.isDPMorphism_lift _ (DPEnvelope.isDPMorphism_algebraMap_A hIJ) _ _))
    fun b ↦ by
      simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, dpEnvelopeMapEnd,
        DPEnvelope.lift_algebraMap]).symm

private def adicCompletionNatMapAlgHom {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (n₀ : ℕ) (φ : S →ₐ[R] S) :
    AdicCompletion (Ideal.span {(n₀ : S)}) S →ₐ[R] AdicCompletion (Ideal.span {(n₀ : S)}) S := by
  let Ip : Ideal S := Ideal.span {(n₀ : S)}
  let qn : ∀ n : ℕ, S ⧸ Ip ^ n →ₐ[R] S ⧸ Ip ^ n := fun n ↦
    Ideal.Quotient.liftₐ (Ip ^ n) ((Ideal.Quotient.mkₐ R (Ip ^ n)).comp φ) fun x hx ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [Ideal.span_singleton_pow] at hx ⊢
      rcases Ideal.mem_span_singleton.mp hx with ⟨c, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨φ c, by simp⟩
  exact AdicCompletion.liftAlgHom Ip
    (fun n ↦ (qn n).comp ((AdicCompletion.evalₐ Ip n).restrictScalars R))
    fun {m n} hle ↦ by
      ext z
      apply AdicCompletion.induction_on Ip S z
      intro a
      change Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hle)
          (qn n (AdicCompletion.evalₐ Ip n (AdicCompletion.mk Ip S a))) =
        qn m (AdicCompletion.evalₐ Ip m (AdicCompletion.mk Ip S a))
      rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk,
        ← AdicCompletion.Ideal.mk_eq_mk Ip hle a]
      rfl

private lemma adicCompletionNatMapAlgHom_id {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (n₀ : ℕ) :
    adicCompletionNatMapAlgHom n₀ (AlgHom.id R S) =
      AlgHom.id R (AdicCompletion (Ideal.span {(n₀ : S)}) S) :=
  AlgHom.ext fun z ↦ AdicCompletion.ext_evalₐ (R := S) fun n ↦ by
    apply AdicCompletion.induction_on (Ideal.span {(n₀ : S)}) S z
    intro a
    simp only [adicCompletionNatMapAlgHom, AlgHom.id_apply]
    rfl

private lemma adicCompletionNatMapAlgHom_comp {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (n₀ : ℕ) (φ ψ : S →ₐ[R] S) :
    adicCompletionNatMapAlgHom n₀ (φ.comp ψ) =
      (adicCompletionNatMapAlgHom n₀ φ).comp (adicCompletionNatMapAlgHom n₀ ψ) :=
  AlgHom.ext fun z ↦ AdicCompletion.ext_evalₐ (R := S) fun n ↦ by
    apply AdicCompletion.induction_on (Ideal.span {(n₀ : S)}) S z
    intro a
    simp only [adicCompletionNatMapAlgHom, AlgHom.comp_apply]
    rfl

private lemma mem_powers_natCast_comap {A : Type*} [CommRing A] (n₀ : ℕ) (f : A →+* A) :
    Submonoid.powers (n₀ : A) ≤ (Submonoid.powers (n₀ : A)).comap f :=
  Submonoid.powers_le.mpr (by
    rw [Submonoid.mem_comap, map_natCast]
    exact Submonoid.mem_powers (n₀ : A))

private def localizationAwayNatMapAlgHom {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (n₀ : ℕ) (φ : A →ₐ[R] A) :
    Localization.Away (n₀ : A) →ₐ[R] Localization.Away (n₀ : A) :=
  { IsLocalization.map (M := Submonoid.powers (n₀ : A)) (T := Submonoid.powers (n₀ : A))
      (Localization.Away (n₀ : A)) φ.toRingHom (mem_powers_natCast_comap n₀ φ.toRingHom) with
    commutes' := fun r ↦ by
      change IsLocalization.map (Localization.Away (n₀ : A)) φ.toRingHom _
          (algebraMap R (Localization.Away (n₀ : A)) r) =
        algebraMap R (Localization.Away (n₀ : A)) r
      rw [IsScalarTower.algebraMap_apply R A (Localization.Away (n₀ : A)),
        IsLocalization.map_eq]
      exact congrArg (algebraMap A (Localization.Away (n₀ : A))) (φ.commutes r) }

private lemma localizationAwayNatMapAlgHom_id {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (n₀ : ℕ) :
    localizationAwayNatMapAlgHom n₀ (AlgHom.id R A) = AlgHom.id R (Localization.Away (n₀ : A)) :=
  AlgHom.ext fun z ↦ DFunLike.congr_fun
    (IsLocalization.map_unique (M := Submonoid.powers (n₀ : A))
      (T := Submonoid.powers (n₀ : A)) (Q := Localization.Away (n₀ : A))
      (mem_powers_natCast_comap n₀ (AlgHom.id R A).toRingHom)
      (RingHom.id (Localization.Away (n₀ : A))) fun _ ↦ rfl) z

private lemma localizationAwayNatMapAlgHom_comp {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (n₀ : ℕ) (φ ψ : A →ₐ[R] A) :
    localizationAwayNatMapAlgHom n₀ (φ.comp ψ) =
      (localizationAwayNatMapAlgHom n₀ φ).comp (localizationAwayNatMapAlgHom n₀ ψ) :=
  AlgHom.ext fun z ↦ (IsLocalization.map_map (M := Submonoid.powers (n₀ : A))
    (T := Submonoid.powers (n₀ : A)) (U := Submonoid.powers (n₀ : A))
    (S := Localization.Away (n₀ : A)) (Q := Localization.Away (n₀ : A))
    (W := Localization.Away (n₀ : A))
    (mem_powers_natCast_comap n₀ ψ.toRingHom)
    (mem_powers_natCast_comap n₀ φ.toRingHom) z).symm

private def liftCompletionAway {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (n₀ : ℕ) (φ : S →ₐ[R] S) :
    Localization.Away (n₀ : AdicCompletion (Ideal.span {(n₀ : S)}) S) →ₐ[R]
      Localization.Away (n₀ : AdicCompletion (Ideal.span {(n₀ : S)}) S) :=
  localizationAwayNatMapAlgHom n₀ (adicCompletionNatMapAlgHom n₀ φ)

private lemma liftCompletionAway_id {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (n₀ : ℕ) :
    liftCompletionAway n₀ (AlgHom.id R S) =
      AlgHom.id R (Localization.Away (n₀ : AdicCompletion (Ideal.span {(n₀ : S)}) S)) := by
  unfold liftCompletionAway
  rw [adicCompletionNatMapAlgHom_id, localizationAwayNatMapAlgHom_id]

private lemma liftCompletionAway_comp {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (n₀ : ℕ) (φ ψ : S →ₐ[R] S) :
    liftCompletionAway n₀ (φ.comp ψ) =
      (liftCompletionAway n₀ φ).comp (liftCompletionAway n₀ ψ) := by
  unfold liftCompletionAway
  rw [adicCompletionNatMapAlgHom_comp, localizationAwayNatMapAlgHom_comp]

section GeneralPerfectoidBcris

universe u

variable (p : ℕ) [hp : Fact p.Prime]

private lemma ainfEnd_commutes_padicInt (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)]
    (f : Ainf p R →+* Ainf p R)
    (hf : ∃ ψ : PeriodTilt p R →+* PeriodTilt p R, f = WittVector.map ψ)
    (z : ℤ_[p]) :
    f (algebraMap ℤ_[p] (Ainf p R) z) = algebraMap ℤ_[p] (Ainf p R) z := by
  rcases hf with ⟨ψ, rfl⟩
  change WittVector.map ψ
      (WittVector.map (ZMod.castHom dvd_rfl (PeriodTilt p R))
        (WittVector.fromPadicInt p z)) =
    WittVector.map (ZMod.castHom dvd_rfl (PeriodTilt p R)) (WittVector.fromPadicInt p z)
  have hcomp : (WittVector.map (p := p) ψ).comp
      (WittVector.map (ZMod.castHom dvd_rfl (PeriodTilt p R))) =
      WittVector.map (ψ.comp (ZMod.castHom dvd_rfl (PeriodTilt p R))) :=
    RingHom.ext fun _ ↦ WittVector.ext fun _ ↦ by simp
  have hzmod : ψ.comp (ZMod.castHom dvd_rfl (PeriodTilt p R)) =
      ZMod.castHom dvd_rfl (PeriodTilt p R) := Subsingleton.elim _ _
  exact RingHom.congr_fun (hcomp.trans (congrArg WittVector.map hzmod)) _

private def ainfFrobAlgHom (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)] :
    Ainf p R →ₐ[ℤ_[p]] Ainf p R :=
  { (ainfFrobeniusEquiv p R).toRingHom with
    commutes' := ainfEnd_commutes_padicInt p R _
      ⟨(frobeniusEquiv (PeriodTilt p R) p).toRingHom, ainfFrobeniusEquiv_def p R⟩ }

private def ainfGalAlgHom (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)]
    {G : Type*} [Group G] [MulSemiringAction G R] (g : G) :
    Ainf p R →ₐ[ℤ_[p]] Ainf p R :=
  { (ainfGaloisEquiv p G R g : Ainf p R →+* Ainf p R) with
    commutes' := ainfEnd_commutes_padicInt p R _
      ⟨periodTiltMap p (MulSemiringAction.toRingHom G R g), rfl⟩ }

variable (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]

private lemma map_ainfThetaPlusPIdeal_frob [IsIntegralPerfectoid p R] :
    (ainfThetaPlusPIdeal p R).map (ainfFrobAlgHom p R).toRingHom ≤
      ainfThetaPlusPIdeal p R := by
  change (RingHom.ker (WittVector.fontaineTheta R p) ⊔
      Ideal.span {(p : Ainf p R)}).map (ainfFrobAlgHom p R).toRingHom ≤
    RingHom.ker (WittVector.fontaineTheta R p) ⊔
      Ideal.span {(p : Ainf p R)}
  rw [Ideal.map_sup]
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) ?_
  · rw [Ideal.mem_comap]
    have hx0 : WittVector.fontaineTheta R p x = 0 := hx
    have hmod0 : Ideal.Quotient.mk (Ideal.span {(p : R)})
        (WittVector.fontaineTheta R p (ainfFrobeniusEquiv p R x)) = 0 := by
      rw [WittVector.mk_fontaineTheta, coeff_ainfFrobeniusEquiv, map_pow,
        ← WittVector.mk_fontaineTheta, hx0, map_zero, zero_pow hp.out.ne_zero]
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmod0) with ⟨r, hr⟩
    obtain ⟨y, rfl⟩ := IsIntegralPerfectoid.surjective_fontaineTheta (p := p) (A := R) r
    have hker : ainfFrobeniusEquiv p R x - (p : Ainf p R) * y ∈
        RingHom.ker (WittVector.fontaineTheta R p) := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hr, sub_self]
    have hp_mem : (p : Ainf p R) * y ∈ Ideal.span {(p : Ainf p R)} :=
      Ideal.mem_span_singleton.mpr ⟨y, rfl⟩
    have hsum := Ideal.add_mem _ (Ideal.mem_sup_left hker) (Ideal.mem_sup_right hp_mem)
    simpa [ainfFrobAlgHom, sub_add_cancel] using hsum
  · rw [Ideal.map_span, Set.image_singleton]
    exact le_trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simp))) le_sup_right

private lemma map_ainfThetaPlusPIdeal_gal {G : Type*} [Group G] [MulSemiringAction G R] (g : G) :
    (ainfThetaPlusPIdeal p R).map (ainfGalAlgHom p R g).toRingHom ≤
      ainfThetaPlusPIdeal p R := by
  change (RingHom.ker (WittVector.fontaineTheta R p) ⊔
      Ideal.span {(p : Ainf p R)}).map (ainfGalAlgHom p R g).toRingHom ≤
    RingHom.ker (WittVector.fontaineTheta R p) ⊔
      Ideal.span {(p : Ainf p R)}
  rw [Ideal.map_sup]
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) ?_
  · rw [Ideal.mem_comap]
    refine Ideal.mem_sup_left ?_
    rw [RingHom.mem_ker]
    change WittVector.fontaineTheta R p (ainfGaloisEquiv p G R g x) = 0
    rw [fontaineTheta_ainfGaloisEquiv, RingHom.mem_ker.mp hx, smul_zero]
  · rw [Ideal.map_span, Set.image_singleton]
    exact le_trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simp))) le_sup_right

private lemma map_span_p_le_ainfThetaPlusPIdeal :
    (Ideal.span {(p : ℤ_[p])}).map (algebraMap ℤ_[p] (Ainf p R)) ≤
      ainfThetaPlusPIdeal p R := by
  change Ideal.map (algebraMap ℤ_[p] (Ainf p R)) (Ideal.span {(p : ℤ_[p])}) ≤
    RingHom.ker (WittVector.fontaineTheta R p) ⊔ Ideal.span {(p : Ainf p R)}
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact le_sup_right

private def liftAinfToAcrisAlg (f : Ainf p R →ₐ[ℤ_[p]] Ainf p R)
    (hf : (ainfThetaPlusPIdeal p R).map f.toRingHom ≤ ainfThetaPlusPIdeal p R) :
    AcrisAlg p R →ₐ[ℤ_[p]] AcrisAlg p R :=
  let φ := dpEnvelopeMapEnd (PadicInt.dividedPowers p) (map_span_p_le_ainfThetaPlusPIdeal p R) f hf
  { φ.toRingHom with commutes' := φ.commutes }

private lemma liftAinfToAcrisAlg_id :
    liftAinfToAcrisAlg p R (AlgHom.id ℤ_[p] (Ainf p R)) (Ideal.map_id _).le =
      AlgHom.id ℤ_[p] (AcrisAlg p R) := by
  have hid := dpEnvelopeMapEnd_id (PadicInt.dividedPowers p)
    (map_span_p_le_ainfThetaPlusPIdeal p R) (Ideal.map_id _).le
  exact AlgHom.ext fun x ↦ AlgHom.congr_fun hid x

private lemma liftAinfToAcrisAlg_comp (f g : Ainf p R →ₐ[ℤ_[p]] Ainf p R)
    (hf : (ainfThetaPlusPIdeal p R).map f.toRingHom ≤ ainfThetaPlusPIdeal p R)
    (hg : (ainfThetaPlusPIdeal p R).map g.toRingHom ≤ ainfThetaPlusPIdeal p R)
    (hfg : (ainfThetaPlusPIdeal p R).map (f.comp g).toRingHom ≤
      ainfThetaPlusPIdeal p R) :
    liftAinfToAcrisAlg p R (f.comp g) hfg =
      (liftAinfToAcrisAlg p R f hf).comp (liftAinfToAcrisAlg p R g hg) := by
  have hcomp := dpEnvelopeMapEnd_comp (PadicInt.dividedPowers p)
    (map_span_p_le_ainfThetaPlusPIdeal p R) f g hf hg hfg
  exact AlgHom.ext fun x ↦ AlgHom.congr_fun hcomp x

/-- Crystalline Frobenius endomorphism $\varphi : B_{\mathrm{cris}}^+(R) \to_{\mathbb{Z}_p}
B_{\mathrm{cris}}^+(R)$ over an integral perfectoid ring $R$. -/
def bcrisPlusFrob [IsIntegralPerfectoid p R] :
    BcrisPlus p R →ₐ[ℤ_[p]] BcrisPlus p R :=
  liftCompletionAway p
    (liftAinfToAcrisAlg p R (ainfFrobAlgHom p R) (map_ainfThetaPlusPIdeal_frob p R))

/-- Functorial $\mathbb{Z}_p$-algebra endomorphism of $B_{\mathrm{cris}}^+(R)$ induced by an
element $g \in G$ acting by semiring endomorphisms on $R$. -/
def bcrisPlusGal {G : Type*} [Group G] [MulSemiringAction G R] (g : G) :
    BcrisPlus p R →ₐ[ℤ_[p]] BcrisPlus p R :=
  liftCompletionAway p
    (liftAinfToAcrisAlg p R (ainfGalAlgHom p R g) (map_ainfThetaPlusPIdeal_gal p R g))

/-- The identity element of $G$ acts as the identity $\mathbb{Z}_p$-algebra endomorphism on
$B_{\mathrm{cris}}^+(R)$. -/
@[simp]
theorem bcrisPlusGal_one (G : Type*) [Group G] [MulSemiringAction G R] :
    bcrisPlusGal p R (1 : G) = AlgHom.id ℤ_[p] (BcrisPlus p R) := by
  have h1 : ainfGalAlgHom p R (1 : G) = AlgHom.id ℤ_[p] (Ainf p R) :=
    AlgHom.ext fun x ↦ RingEquiv.congr_fun (ainfGaloisEquiv_one p G R) x
  have h2 : liftAinfToAcrisAlg p R (ainfGalAlgHom p R (1 : G))
        (map_ainfThetaPlusPIdeal_gal p R (1 : G)) =
      AlgHom.id ℤ_[p] (AcrisAlg p R) :=
    (show liftAinfToAcrisAlg p R (ainfGalAlgHom p R (1 : G))
          (map_ainfThetaPlusPIdeal_gal p R (1 : G)) =
        liftAinfToAcrisAlg p R (AlgHom.id ℤ_[p] (Ainf p R)) (Ideal.map_id _).le by
      congr 1).trans (liftAinfToAcrisAlg_id p R)
  exact (congrArg (liftCompletionAway p) h2).trans (liftCompletionAway_id p)

/-- Multiplicativity of the functorial $G$-action on $B_{\mathrm{cris}}^+(R)$. -/
theorem bcrisPlusGal_mul {G : Type*} [Group G] [MulSemiringAction G R] (g h : G) :
    bcrisPlusGal p R (g * h) = (bcrisPlusGal p R g).comp (bcrisPlusGal p R h) := by
  have hm : ainfGalAlgHom p R (g * h) = (ainfGalAlgHom p R g).comp (ainfGalAlgHom p R h) :=
    AlgHom.ext fun x ↦ ainfGaloisEquiv_mul p g h x
  have h2 : liftAinfToAcrisAlg p R (ainfGalAlgHom p R (g * h))
        (map_ainfThetaPlusPIdeal_gal p R (g * h)) =
      (liftAinfToAcrisAlg p R (ainfGalAlgHom p R g) (map_ainfThetaPlusPIdeal_gal p R g)).comp
        (liftAinfToAcrisAlg p R (ainfGalAlgHom p R h) (map_ainfThetaPlusPIdeal_gal p R h)) :=
    (show liftAinfToAcrisAlg p R (ainfGalAlgHom p R (g * h))
          (map_ainfThetaPlusPIdeal_gal p R (g * h)) =
        liftAinfToAcrisAlg p R ((ainfGalAlgHom p R g).comp (ainfGalAlgHom p R h))
          (hm ▸ map_ainfThetaPlusPIdeal_gal p R (g * h)) by
      congr 1).trans (liftAinfToAcrisAlg_comp p R _ _ _ _ _)
  exact (congrArg (liftCompletionAway p) h2).trans (liftCompletionAway_comp p _ _)

/-- The crystalline Frobenius endomorphism on $B_{\mathrm{cris}}^+(R)$ commutes with every
$g \in G$. -/
theorem bcrisPlusFrob_comm_gal [IsIntegralPerfectoid p R] {G : Type*} [Group G]
    [MulSemiringAction G R] (g : G) :
    (bcrisPlusFrob p R).comp (bcrisPlusGal p R g) =
      (bcrisPlusGal p R g).comp (bcrisPlusFrob p R) := by
  have hc : (ainfFrobAlgHom p R).comp (ainfGalAlgHom p R g) =
      (ainfGalAlgHom p R g).comp (ainfFrobAlgHom p R) :=
    AlgHom.ext fun x ↦ ainfFrobeniusEquiv_ainfMap p (MulSemiringAction.toRingHom G R g) x
  have hfg1 : (ainfThetaPlusPIdeal p R).map
      ((ainfFrobAlgHom p R).comp (ainfGalAlgHom p R g)).toRingHom ≤
      ainfThetaPlusPIdeal p R := by
    change Ideal.map ((ainfFrobAlgHom p R).toRingHom.comp (ainfGalAlgHom p R g).toRingHom) _ ≤ _
    rw [← Ideal.map_map]
    exact (Ideal.map_mono (map_ainfThetaPlusPIdeal_gal p R g)).trans
      (map_ainfThetaPlusPIdeal_frob p R)
  have h2 : (liftAinfToAcrisAlg p R (ainfFrobAlgHom p R) (map_ainfThetaPlusPIdeal_frob p R)).comp
        (liftAinfToAcrisAlg p R (ainfGalAlgHom p R g) (map_ainfThetaPlusPIdeal_gal p R g)) =
      (liftAinfToAcrisAlg p R (ainfGalAlgHom p R g) (map_ainfThetaPlusPIdeal_gal p R g)).comp
        (liftAinfToAcrisAlg p R (ainfFrobAlgHom p R) (map_ainfThetaPlusPIdeal_frob p R)) := by
    rw [← liftAinfToAcrisAlg_comp p R _ _ _ _ hfg1,
      ← liftAinfToAcrisAlg_comp p R _ _ _ _ (hc ▸ hfg1)]
    congr 1
  exact (liftCompletionAway_comp p _ _).symm.trans
    ((congrArg (liftCompletionAway p) h2).trans (liftCompletionAway_comp p _ _))

/-- One-field structure carrier for Fontaine's positive crystalline period ring
$B_{\mathrm{cris}}^+(R)$. -/
@[ext]
structure BcrisPlusCarrier : Type u where
  /-- Underlying element of `PadicHodge.BcrisPlus p R`. -/
  val : BcrisPlus p R

/-- Commutative ring structure on `Iwasawa.BcrisPlusCarrier p R`. -/
instance instCommRingBcrisPlusCarrier : CommRing (BcrisPlusCarrier p R) :=
  Equiv.commRing ⟨BcrisPlusCarrier.val, BcrisPlusCarrier.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Tautological ring isomorphism between `Iwasawa.BcrisPlusCarrier p R` and
`PadicHodge.BcrisPlus p R`. -/
def bcrisPlusCarrierRingEquiv : BcrisPlusCarrier p R ≃+* BcrisPlus p R where
  toFun := BcrisPlusCarrier.val
  invFun := BcrisPlusCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Canonical $\mathbb{Z}_p$-algebra structure on `Iwasawa.BcrisPlusCarrier p R`. -/
instance instAlgebraPadicIntBcrisPlusCarrier : Algebra ℤ_[p] (BcrisPlusCarrier p R) :=
  ((bcrisPlusCarrierRingEquiv p R).symm.toRingHom.comp
    (algebraMap ℤ_[p] (BcrisPlus p R))).toAlgebra

private def bcrisPlusCarrierAlgEquiv : BcrisPlusCarrier p R ≃ₐ[ℤ_[p]] BcrisPlus p R :=
  { bcrisPlusCarrierRingEquiv p R with commutes' := fun _ ↦ rfl }

private def bcrisPlusCarrierFrob [IsIntegralPerfectoid p R] :
    BcrisPlusCarrier p R →ₐ[ℤ_[p]] BcrisPlusCarrier p R :=
  ((bcrisPlusCarrierAlgEquiv p R).symm.toAlgHom.comp (bcrisPlusFrob p R)).comp
    (bcrisPlusCarrierAlgEquiv p R).toAlgHom

private def bcrisPlusCarrierGal {G : Type*} [Group G] [MulSemiringAction G R] (g : G) :
    BcrisPlusCarrier p R →ₐ[ℤ_[p]] BcrisPlusCarrier p R :=
  ((bcrisPlusCarrierAlgEquiv p R).symm.toAlgHom.comp (bcrisPlusGal p R g)).comp
    (bcrisPlusCarrierAlgEquiv p R).toAlgHom

private lemma bcrisPlusCarrierGal_one (G : Type*) [Group G] [MulSemiringAction G R] :
    bcrisPlusCarrierGal p R (1 : G) = AlgHom.id ℤ_[p] (BcrisPlusCarrier p R) :=
  AlgHom.ext fun x ↦ BcrisPlusCarrier.ext (AlgHom.congr_fun (bcrisPlusGal_one p R G) x.val)

private lemma bcrisPlusCarrierGal_mul {G : Type*} [Group G] [MulSemiringAction G R] (g h : G) :
    bcrisPlusCarrierGal p R (g * h) =
      (bcrisPlusCarrierGal p R g).comp (bcrisPlusCarrierGal p R h) :=
  AlgHom.ext fun x ↦ BcrisPlusCarrier.ext (AlgHom.congr_fun (bcrisPlusGal_mul p R g h) x.val)

private lemma bcrisPlusCarrierFrob_comm_gal [IsIntegralPerfectoid p R] {G : Type*} [Group G]
    [MulSemiringAction G R] (g : G) :
    (bcrisPlusCarrierFrob p R).comp (bcrisPlusCarrierGal p R g) =
      (bcrisPlusCarrierGal p R g).comp (bcrisPlusCarrierFrob p R) :=
  AlgHom.ext fun x ↦ BcrisPlusCarrier.ext (AlgHom.congr_fun (bcrisPlusFrob_comm_gal p R g) x.val)

private lemma isUnit_padicInt_in_bcrisPlusCarrier {z : ℤ_[p]} (hz : z ≠ 0) :
    IsUnit (algebraMap ℤ_[p] (BcrisPlusCarrier p R) z) := by
  have hu : ∀ {A : Type u} [CommRing A] [Algebra ℤ_[p] A],
      IsUnit (algebraMap ℤ_[p] (Localization.Away (p : A)) z) := fun {A} _ _ ↦ by
    rw [PadicInt.unitCoeff_spec hz, map_mul, map_pow, map_natCast]
    refine IsUnit.mul ((PadicInt.unitCoeff hz).isUnit.map _) (IsUnit.pow _ ?_)
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : A)) (p : A)
  exact (hu (A := Acris p R)).map (bcrisPlusCarrierRingEquiv p R).symm.toRingHom

variable [IsIntegralPerfectoid p R] {G : Type*} [Group G] [MulSemiringAction G R] (χ : G →* ℤ_[p]ˣ)

/-- The multiplicative submonoid of $B_{\mathrm{cris}}^+(R)$ generated by regular period elements
$t \in (B_{\mathrm{cris}}^+(R))^0$ satisfying $\varphi(t) = p t$ and $g(t) = \chi(g) t$ for all
$g \in G$. -/
def bcrisCyclotomicSubmonoid : Submonoid (BcrisPlusCarrier p R) :=
  Submonoid.closure {t : BcrisPlusCarrier p R |
    t ∈ (BcrisPlusCarrier p R)⁰ ∧
    bcrisPlusCarrierFrob p R t = (p : BcrisPlusCarrier p R) * t ∧
    ∀ g : G, bcrisPlusCarrierGal p R g t = ((χ g : ℤ_[p]ˣ) : ℤ_[p]) • t}

/-- Every element of `bcrisCyclotomicSubmonoid p R χ` is a non-zero-divisor in
`BcrisPlusCarrier p R`. -/
theorem bcrisCyclotomicSubmonoid_le_nonZeroDivisors :
    bcrisCyclotomicSubmonoid p R χ ≤ (BcrisPlusCarrier p R)⁰ :=
  Submonoid.closure_le.mpr fun _ ht ↦ ht.1

/-- **Fontaine's crystalline period ring** $B_{\mathrm{cris}}(R, \chi) :=
B_{\mathrm{cris}}^+(R)[1 / t]$ attached to an integral perfectoid ring $R$ and character
$\chi : G \to \mathbb{Z}_p^\times$, constructed as the localization of `BcrisPlusCarrier p R` at
`Iwasawa.bcrisCyclotomicSubmonoid p R χ`. -/
@[ext]
structure BcrisOf : Type u where
  /-- Underlying fraction in `Localization (bcrisCyclotomicSubmonoid p R χ)`. -/
  val : Localization (bcrisCyclotomicSubmonoid p R χ)

/-- Commutative ring structure on `Iwasawa.BcrisOf p R χ`. -/
instance instCommRingBcrisOf : CommRing (BcrisOf p R χ) :=
  Equiv.commRing ⟨BcrisOf.val, BcrisOf.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Tautological ring isomorphism between `Iwasawa.BcrisOf p R χ` and
`Localization (bcrisCyclotomicSubmonoid p R χ)`. -/
def bcrisLocalizationRingEquiv :
    BcrisOf p R χ ≃+* Localization (bcrisCyclotomicSubmonoid p R χ) where
  toFun := BcrisOf.val
  invFun := BcrisOf.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Canonical ring homomorphism $\mathbb{Q}_p \to+* B_{\mathrm{cris}}(R, \chi)$ extending the
$\mathbb{Z}_p$-algebra structure on $B_{\mathrm{cris}}^+(R)$. -/
def padicToBcris : ℚ_[p] →+* BcrisOf p R χ :=
  (bcrisLocalizationRingEquiv p R χ).symm.toRingHom.comp
    (IsLocalization.lift (M := ℤ_[p]⁰)
      (g := (algebraMap (BcrisPlusCarrier p R)
        (Localization (bcrisCyclotomicSubmonoid p R χ))).comp
          (algebraMap ℤ_[p] (BcrisPlusCarrier p R)))
      (fun z ↦ (isUnit_padicInt_in_bcrisPlusCarrier p R (nonZeroDivisors.ne_zero z.2)).map
        (algebraMap (BcrisPlusCarrier p R) (Localization (bcrisCyclotomicSubmonoid p R χ)))))

/-- Canonical $\mathbb{Q}_p$-algebra structure on `Iwasawa.BcrisOf p R χ`. -/
instance instAlgebraPadicBcrisOf : Algebra ℚ_[p] (BcrisOf p R χ) :=
  (padicToBcris p R χ).toAlgebra

private lemma bcrisPlusCarrierGal_mem_cyclotomicSubmonoid
    (h : G) {s : BcrisPlusCarrier p R} (hs : s ∈ bcrisCyclotomicSubmonoid p R χ) :
    bcrisPlusCarrierGal p R h s ∈ bcrisCyclotomicSubmonoid p R χ := by
  refine Submonoid.closure_induction (fun t ht ↦ Submonoid.subset_closure ?_)
    (by
      rw [map_one]
      exact Submonoid.one_mem _)
    (fun x y _ _ hx hy ↦ by
      rw [map_mul]
      exact Submonoid.mul_mem _ hx hy) hs
  rcases ht with ⟨ht_reg, ht_frob, ht_gal⟩
  refine ⟨mem_nonZeroDivisors_iff.mpr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, ?_, fun g ↦ ?_⟩
  · have hinv : bcrisPlusCarrierGal p R h⁻¹ (bcrisPlusCarrierGal p R h t * u) = 0 := by
      rw [hu, map_zero]
    rw [map_mul, ← AlgHom.comp_apply, ← bcrisPlusCarrierGal_mul, inv_mul_cancel,
      bcrisPlusCarrierGal_one, AlgHom.id_apply] at hinv
    have hu0 := (mem_nonZeroDivisors_iff.mp ht_reg).1 _ hinv
    have hinv_u := congrArg (bcrisPlusCarrierGal p R h) hu0
    rwa [← AlgHom.comp_apply, ← bcrisPlusCarrierGal_mul, mul_inv_cancel,
      bcrisPlusCarrierGal_one, AlgHom.id_apply, map_zero] at hinv_u
  · have hinv : bcrisPlusCarrierGal p R h⁻¹ (u * bcrisPlusCarrierGal p R h t) = 0 := by
      rw [hu, map_zero]
    rw [map_mul, ← AlgHom.comp_apply, ← bcrisPlusCarrierGal_mul, inv_mul_cancel,
      bcrisPlusCarrierGal_one, AlgHom.id_apply] at hinv
    have hu0 := (mem_nonZeroDivisors_iff.mp ht_reg).2 _ hinv
    have hinv_u := congrArg (bcrisPlusCarrierGal p R h) hu0
    rwa [← AlgHom.comp_apply, ← bcrisPlusCarrierGal_mul, mul_inv_cancel,
      bcrisPlusCarrierGal_one, AlgHom.id_apply, map_zero] at hinv_u
  · have hcomm := AlgHom.congr_fun (bcrisPlusCarrierFrob_comm_gal p R h) t
    simp only [AlgHom.comp_apply] at hcomm
    rw [hcomm, ht_frob, map_mul, map_natCast]
  · rw [← AlgHom.comp_apply, ← bcrisPlusCarrierGal_mul, ht_gal (g * h), ht_gal h, map_mul,
      Units.val_mul, mul_smul, smul_comm]

private lemma bcrisPlusCarrierGal_comap_cyclotomicSubmonoid (h : G) :
    bcrisCyclotomicSubmonoid p R χ ≤
      (bcrisCyclotomicSubmonoid p R χ).comap
        (bcrisPlusCarrierGal p R h : BcrisPlusCarrier p R →+* BcrisPlusCarrier p R) :=
  fun _ hs ↦ bcrisPlusCarrierGal_mem_cyclotomicSubmonoid p R χ h hs

private lemma isUnit_algebraMap_bcrisPlusCarrierFrob
    (s : bcrisCyclotomicSubmonoid p R χ) :
    IsUnit (((algebraMap (BcrisPlusCarrier p R)
      (Localization (bcrisCyclotomicSubmonoid p R χ))).comp
        (bcrisPlusCarrierFrob p R : BcrisPlusCarrier p R →+* BcrisPlusCarrier p R)) s) := by
  refine Submonoid.closure_induction
    (motive := fun x _ ↦
      IsUnit (((algebraMap (BcrisPlusCarrier p R)
        (Localization (bcrisCyclotomicSubmonoid p R χ))).comp
          (bcrisPlusCarrierFrob p R : BcrisPlusCarrier p R →+* BcrisPlusCarrier p R)) x))
    (fun t ht ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by
      rw [map_mul]
      exact hx.mul hy) s.2
  simp only [RingHom.comp_apply, AlgHom.coe_toRingHom]
  rw [ht.2.1, map_mul, map_natCast]
  have hp_unit : IsUnit ((p : Localization (bcrisCyclotomicSubmonoid p R χ))) := by
    simpa using (isUnit_padicInt_in_bcrisPlusCarrier p R
      (Nat.cast_ne_zero.mpr hp.out.ne_zero)).map
        (algebraMap (BcrisPlusCarrier p R) (Localization (bcrisCyclotomicSubmonoid p R χ)))
  have ht_mem : t ∈ bcrisCyclotomicSubmonoid p R χ := Submonoid.subset_closure ht
  exact hp_unit.mul (IsLocalization.map_units
    (Localization (bcrisCyclotomicSubmonoid p R χ))
    (⟨t, ht_mem⟩ : bcrisCyclotomicSubmonoid p R χ))

/-- Crystalline Frobenius endomorphism
$\varphi : B_{\mathrm{cris}}(R, \chi) \to+* B_{\mathrm{cris}}(R, \chi)$. -/
def bcrisFrob : BcrisOf p R χ →+* BcrisOf p R χ :=
  ((bcrisLocalizationRingEquiv p R χ).symm.toRingHom.comp
    (IsLocalization.lift (M := bcrisCyclotomicSubmonoid p R χ)
      (g := (algebraMap (BcrisPlusCarrier p R)
        (Localization (bcrisCyclotomicSubmonoid p R χ))).comp
          (bcrisPlusCarrierFrob p R : BcrisPlusCarrier p R →+* BcrisPlusCarrier p R))
      (isUnit_algebraMap_bcrisPlusCarrierFrob p R χ))).comp
    (bcrisLocalizationRingEquiv p R χ).toRingHom

/-- Action of $g \in G$ as a ring endomorphism of `Iwasawa.BcrisOf p R χ`. -/
def bcrisGalHom (g : G) : BcrisOf p R χ →+* BcrisOf p R χ :=
  ((bcrisLocalizationRingEquiv p R χ).symm.toRingHom.comp
    (IsLocalization.map (M := bcrisCyclotomicSubmonoid p R χ)
      (T := bcrisCyclotomicSubmonoid p R χ)
      (Localization (bcrisCyclotomicSubmonoid p R χ))
      (bcrisPlusCarrierGal p R g : BcrisPlusCarrier p R →+* BcrisPlusCarrier p R)
      (bcrisPlusCarrierGal_comap_cyclotomicSubmonoid p R χ g))).comp
    (bcrisLocalizationRingEquiv p R χ).toRingHom

private lemma bcrisGalHom_one : bcrisGalHom p R χ 1 = RingHom.id (BcrisOf p R χ) := by
  have hloc : IsLocalization.map (M := bcrisCyclotomicSubmonoid p R χ)
      (T := bcrisCyclotomicSubmonoid p R χ)
      (Localization (bcrisCyclotomicSubmonoid p R χ))
      (bcrisPlusCarrierGal p R (1 : G) : BcrisPlusCarrier p R →+* BcrisPlusCarrier p R)
      (bcrisPlusCarrierGal_comap_cyclotomicSubmonoid p R χ 1) =
      RingHom.id (Localization (bcrisCyclotomicSubmonoid p R χ)) :=
    IsLocalization.map_unique (M := bcrisCyclotomicSubmonoid p R χ)
      (T := bcrisCyclotomicSubmonoid p R χ)
      (S := Localization (bcrisCyclotomicSubmonoid p R χ))
      (Q := Localization (bcrisCyclotomicSubmonoid p R χ)) _ (RingHom.id _) fun r ↦ by
      have h1 := AlgHom.congr_fun (bcrisPlusCarrierGal_one p R G) r
      rw [RingHom.id_apply, AlgHom.coe_toRingHom, h1, AlgHom.id_apply]
  refine RingHom.ext fun x ↦ ?_
  change (bcrisLocalizationRingEquiv p R χ).symm
      (IsLocalization.map _ _ _ ((bcrisLocalizationRingEquiv p R χ) x)) = x
  rw [hloc, RingHom.id_apply, RingEquiv.symm_apply_apply]

private lemma bcrisGalHom_mul (g h : G) :
    bcrisGalHom p R χ (g * h) = (bcrisGalHom p R χ g).comp (bcrisGalHom p R χ h) := by
  have hloc : IsLocalization.map (M := bcrisCyclotomicSubmonoid p R χ)
      (T := bcrisCyclotomicSubmonoid p R χ)
      (Localization (bcrisCyclotomicSubmonoid p R χ))
      (bcrisPlusCarrierGal p R (g * h) : BcrisPlusCarrier p R →+* BcrisPlusCarrier p R)
      (bcrisPlusCarrierGal_comap_cyclotomicSubmonoid p R χ (g * h)) =
      (IsLocalization.map (M := bcrisCyclotomicSubmonoid p R χ)
        (T := bcrisCyclotomicSubmonoid p R χ)
        (Localization (bcrisCyclotomicSubmonoid p R χ))
        (bcrisPlusCarrierGal p R g : BcrisPlusCarrier p R →+* BcrisPlusCarrier p R)
        (bcrisPlusCarrierGal_comap_cyclotomicSubmonoid p R χ g)).comp
      (IsLocalization.map (M := bcrisCyclotomicSubmonoid p R χ)
        (T := bcrisCyclotomicSubmonoid p R χ)
        (Localization (bcrisCyclotomicSubmonoid p R χ))
        (bcrisPlusCarrierGal p R h : BcrisPlusCarrier p R →+* BcrisPlusCarrier p R)
        (bcrisPlusCarrierGal_comap_cyclotomicSubmonoid p R χ h)) :=
    IsLocalization.map_unique (M := bcrisCyclotomicSubmonoid p R χ)
      (T := bcrisCyclotomicSubmonoid p R χ)
      (S := Localization (bcrisCyclotomicSubmonoid p R χ))
      (Q := Localization (bcrisCyclotomicSubmonoid p R χ)) _ _ fun r ↦ by
      have hm := AlgHom.congr_fun (bcrisPlusCarrierGal_mul p R g h) r
      rw [RingHom.comp_apply, IsLocalization.map_eq, IsLocalization.map_eq]
      exact congrArg
        (algebraMap (BcrisPlusCarrier p R) (Localization (bcrisCyclotomicSubmonoid p R χ)))
        hm.symm
  refine RingHom.ext fun x ↦ ?_
  change (bcrisLocalizationRingEquiv p R χ).symm
      (IsLocalization.map _ _ _ ((bcrisLocalizationRingEquiv p R χ) x)) =
    (bcrisLocalizationRingEquiv p R χ).symm (IsLocalization.map _ _ _
      ((bcrisLocalizationRingEquiv p R χ) ((bcrisLocalizationRingEquiv p R χ).symm
        (IsLocalization.map _ _ _ ((bcrisLocalizationRingEquiv p R χ) x)))))
  rw [RingEquiv.apply_symm_apply, hloc, RingHom.comp_apply]

/-- Canonical semiring action of `G` on `Iwasawa.BcrisOf p R χ`. -/
instance instMulSemiringActionBcrisOf : MulSemiringAction G (BcrisOf p R χ) where
  smul g x := bcrisGalHom p R χ g x
  one_smul x := by exact RingHom.congr_fun (bcrisGalHom_one p R χ) x
  mul_smul g h x := by exact RingHom.congr_fun (bcrisGalHom_mul p R χ g h) x
  smul_zero g := by exact map_zero (bcrisGalHom p R χ g)
  smul_add g x y := by exact map_add (bcrisGalHom p R χ g) x y
  smul_one g := by exact map_one (bcrisGalHom p R χ g)
  smul_mul g x y := by exact map_mul (bcrisGalHom p R χ g) x y

/-- The `G`-action on `BcrisOf p R χ` fixes $\mathbb{Q}_p$-scalars. -/
instance instSMulCommClassPadicBcrisOf : SMulCommClass G ℚ_[p] (BcrisOf p R χ) where
  smul_comm g q x := by
    change bcrisGalHom p R χ g (padicToBcris p R χ q * x) =
      padicToBcris p R χ q * bcrisGalHom p R χ g x
    rw [map_mul]
    congr 1
    have hcomp : (bcrisGalHom p R χ g).comp (padicToBcris p R χ) = padicToBcris p R χ := by
      suffices hloc :
          ((bcrisLocalizationRingEquiv p R χ).toRingHom.comp
            ((bcrisGalHom p R χ g).comp (padicToBcris p R χ))) =
          (bcrisLocalizationRingEquiv p R χ).toRingHom.comp (padicToBcris p R χ) by
        exact RingHom.ext fun y ↦
          (bcrisLocalizationRingEquiv p R χ).injective (RingHom.congr_fun hloc y)
      refine (IsLocalization.lift_unique (M := ℤ_[p]⁰) (S := ℚ_[p])
        (fun z ↦ (isUnit_padicInt_in_bcrisPlusCarrier p R
          (nonZeroDivisors.ne_zero z.2)).map
            (algebraMap (BcrisPlusCarrier p R) (Localization (bcrisCyclotomicSubmonoid p R χ))))
        fun z ↦ ?_).symm
      change (bcrisLocalizationRingEquiv p R χ)
        (bcrisGalHom p R χ g (padicToBcris p R χ (algebraMap ℤ_[p] ℚ_[p] z))) = _
      simp only [padicToBcris, bcrisGalHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, RingEquiv.apply_symm_apply, IsLocalization.lift_eq]
      rw [IsLocalization.map_eq]
      exact congrArg
        (algebraMap (BcrisPlusCarrier p R) (Localization (bcrisCyclotomicSubmonoid p R χ)))
        ((bcrisPlusCarrierGal p R g).commutes z)
    exact RingHom.congr_fun hcomp q

/-- The crystalline Frobenius endomorphism on `BcrisOf p R χ` fixes $\mathbb{Q}_p$-scalars. -/
@[simp]
theorem bcrisFrob_padicToBcris (q : ℚ_[p]) :
    bcrisFrob p R χ (padicToBcris p R χ q) = padicToBcris p R χ q := by
  have hcomp : (bcrisFrob p R χ).comp (padicToBcris p R χ) = padicToBcris p R χ := by
    suffices hloc :
        ((bcrisLocalizationRingEquiv p R χ).toRingHom.comp
          ((bcrisFrob p R χ).comp (padicToBcris p R χ))) =
        (bcrisLocalizationRingEquiv p R χ).toRingHom.comp (padicToBcris p R χ) by
      exact RingHom.ext fun y ↦
        (bcrisLocalizationRingEquiv p R χ).injective (RingHom.congr_fun hloc y)
    refine (IsLocalization.lift_unique (M := ℤ_[p]⁰) (S := ℚ_[p])
      (fun z ↦ (isUnit_padicInt_in_bcrisPlusCarrier p R
        (nonZeroDivisors.ne_zero z.2)).map
          (algebraMap (BcrisPlusCarrier p R) (Localization (bcrisCyclotomicSubmonoid p R χ))))
      fun z ↦ ?_).symm
    change (bcrisLocalizationRingEquiv p R χ)
      (bcrisFrob p R χ (padicToBcris p R χ (algebraMap ℤ_[p] ℚ_[p] z))) = _
    simp only [padicToBcris, bcrisFrob, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, RingEquiv.apply_symm_apply, IsLocalization.lift_eq]
    exact congrArg
      (algebraMap (BcrisPlusCarrier p R) (Localization (bcrisCyclotomicSubmonoid p R χ)))
      ((bcrisPlusCarrierFrob p R).commutes z)
  exact RingHom.congr_fun hcomp q

/-- The crystalline Frobenius endomorphism on `BcrisOf p R χ` is `G`-equivariant. -/
theorem bcrisFrob_smul (g : G) (x : BcrisOf p R χ) :
    bcrisFrob p R χ (g • x) = g • bcrisFrob p R χ x := by
  let φLoc : Localization (bcrisCyclotomicSubmonoid p R χ) →+*
      Localization (bcrisCyclotomicSubmonoid p R χ) :=
    IsLocalization.lift (M := bcrisCyclotomicSubmonoid p R χ)
      (g := (algebraMap (BcrisPlusCarrier p R)
        (Localization (bcrisCyclotomicSubmonoid p R χ))).comp
          (bcrisPlusCarrierFrob p R : BcrisPlusCarrier p R →+* BcrisPlusCarrier p R))
      (isUnit_algebraMap_bcrisPlusCarrierFrob p R χ)
  let gLoc : Localization (bcrisCyclotomicSubmonoid p R χ) →+*
      Localization (bcrisCyclotomicSubmonoid p R χ) :=
    IsLocalization.map (M := bcrisCyclotomicSubmonoid p R χ)
      (T := bcrisCyclotomicSubmonoid p R χ)
      (Localization (bcrisCyclotomicSubmonoid p R χ))
      (bcrisPlusCarrierGal p R g : BcrisPlusCarrier p R →+* BcrisPlusCarrier p R)
      (bcrisPlusCarrierGal_comap_cyclotomicSubmonoid p R χ g)
  have hloc : φLoc.comp gLoc = gLoc.comp φLoc := by
    refine IsLocalization.ringHom_ext (bcrisCyclotomicSubmonoid p R χ) ?_
    ext r
    simp only [φLoc, gLoc, RingHom.comp_apply]
    rw [IsLocalization.map_eq, IsLocalization.lift_eq, IsLocalization.lift_eq]
    dsimp only [RingHom.comp_apply, AlgHom.coe_toRingHom]
    rw [IsLocalization.map_eq]
    exact congrArg
      (algebraMap (BcrisPlusCarrier p R) (Localization (bcrisCyclotomicSubmonoid p R χ)))
      (AlgHom.congr_fun (bcrisPlusCarrierFrob_comm_gal p R g) r)
  change (bcrisLocalizationRingEquiv p R χ).symm
      (φLoc ((bcrisLocalizationRingEquiv p R χ)
        ((bcrisLocalizationRingEquiv p R χ).symm
          (gLoc ((bcrisLocalizationRingEquiv p R χ) x))))) =
    (bcrisLocalizationRingEquiv p R χ).symm
      (gLoc ((bcrisLocalizationRingEquiv p R χ)
        ((bcrisLocalizationRingEquiv p R χ).symm
          (φLoc ((bcrisLocalizationRingEquiv p R χ) x)))))
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  exact congrArg (bcrisLocalizationRingEquiv p R χ).symm
    (RingHom.congr_fun hloc ((bcrisLocalizationRingEquiv p R χ) x))

attribute [irreducible] instCommRingBcrisOf instAlgebraPadicBcrisOf
  instMulSemiringActionBcrisOf

end GeneralPerfectoidBcris

variable (p : ℕ) [Fact p.Prime]

private lemma padicAlgCl_norm_apply
    (σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) (x : AlgebraicClosure ℚ_[p]) :
    ‖σ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv σ x).symm

private lemma continuous_padicAlgCl_gal (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    Continuous (σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])).toRingEquiv.toRingHom :=
  (AddMonoidHomClass.isometry_of_norm _
    (padicAlgCl_norm_apply p (σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])))).continuous

private def padicComplexGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) : ℂ_[p] →+* ℂ_[p] :=
  UniformSpace.Completion.mapRingHom
    (σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])).toRingEquiv.toRingHom
    (continuous_padicAlgCl_gal p σ)

private lemma padicComplexGalHom_coe (σ : Field.absoluteGaloisGroup ℚ_[p]) (x : PadicAlgCl p) :
    padicComplexGalHom p σ (x : ℂ_[p]) = ((σ.toRingEquiv x : PadicAlgCl p) : ℂ_[p]) :=
  UniformSpace.Completion.mapRingHom_coe (continuous_padicAlgCl_gal p σ) x

private lemma norm_padicComplexGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) (x : ℂ_[p]) :
    ‖padicComplexGalHom p σ x‖ = ‖x‖ := by
  let σG : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]) := σ
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_map) continuous_norm)
    fun a ↦ ?_
  rw [padicComplexGalHom_coe, PadicComplex.norm_extends, PadicComplex.norm_extends]
  exact padicAlgCl_norm_apply p σG a

private lemma padicComplexGalHom_one (x : ℂ_[p]) :
    padicComplexGalHom p 1 x = x := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq UniformSpace.Completion.continuous_map continuous_id) fun a ↦ ?_
  rw [padicComplexGalHom_coe]
  rfl

private lemma padicComplexGalHom_mul (σ τ : Field.absoluteGaloisGroup ℚ_[p]) (x : ℂ_[p]) :
    padicComplexGalHom p (σ * τ) x = padicComplexGalHom p σ (padicComplexGalHom p τ x) := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq UniformSpace.Completion.continuous_map
      (UniformSpace.Completion.continuous_map.comp UniformSpace.Completion.continuous_map))
    fun a ↦ ?_
  rw [padicComplexGalHom_coe, padicComplexGalHom_coe, padicComplexGalHom_coe]
  rfl

/-- Isometric ring endomorphism of `powerBoundedSubring ℂ_[p]` induced by `σ ∈ G_{ℚ_p}`. -/
def padicComplexPowerBoundedGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    powerBoundedSubring ℂ_[p] →+* powerBoundedSubring ℂ_[p] :=
  ((padicComplexGalHom p σ).comp (powerBoundedSubring ℂ_[p]).subtype).codRestrict _ fun x ↦ by
    rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one]
    change ‖padicComplexGalHom p σ (x : ℂ_[p])‖ ≤ 1
    rw [norm_padicComplexGalHom]
    exact isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp x.2)

/-- Isometric semiring action of `Field.absoluteGaloisGroup ℚ_[p]` on
`powerBoundedSubring ℂ_[p]`. -/
instance instMulSemiringActionGaloisPowerBounded :
    @MulSemiringAction (Field.absoluteGaloisGroup ℚ_[p]) (powerBoundedSubring ℂ_[p])
      inferInstance
      (inferInstance : CommRing (powerBoundedSubring ℂ_[p])).toCommSemiring.toSemiring where
  smul σ x := padicComplexPowerBoundedGalHom p σ x
  one_smul x := by exact Subtype.ext (padicComplexGalHom_one p x.1)
  mul_smul σ τ x := by exact Subtype.ext (padicComplexGalHom_mul p σ τ x.1)
  smul_zero σ := by exact Subtype.ext (map_zero (padicComplexGalHom p σ))
  smul_add σ x y := by exact Subtype.ext (map_add (padicComplexGalHom p σ) x.1 y.1)
  smul_one σ := by exact Subtype.ext (map_one (padicComplexGalHom p σ))
  smul_mul σ x y := by exact Subtype.ext (map_mul (padicComplexGalHom p σ) x.1 y.1)

private instance instIsAdicCompletePowerBoundedPadicComplex :
    IsAdicComplete (Ideal.span {(p : powerBoundedSubring ℂ_[p])}) (powerBoundedSubring ℂ_[p]) :=
  inferInstance

private instance instIsIntegralPerfectoidPowerBoundedPadicComplex :
    IsIntegralPerfectoid p (powerBoundedSubring ℂ_[p]) :=
  inferInstance

/-- **Fontaine's classical crystalline period ring**
$B_{\mathrm{cris}} := B_{\mathrm{cris}}^+(\mathcal{O}_{\mathbb{C}_p})[1 / t]$ at a prime $p$,
equipped with its canonical commutative ring structure, $\mathbb{Q}_p$-algebra structure,
crystalline Frobenius endomorphism, and $\mathbb{Q}_p$-linear semiring action of
`Field.absoluteGaloisGroup ℚ_[p]`. -/
abbrev Bcris : Type :=
  BcrisOf p (powerBoundedSubring ℂ_[p]) (localCyclotomicCharacter p ℚ_[p])

end FontaineBcris

end Iwasawa
