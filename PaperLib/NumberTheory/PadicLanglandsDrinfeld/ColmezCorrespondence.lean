/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.PadicLanglandsDrinfeld.ColmezCorrespondence.BanachPredicates
public import PaperLib.NumberTheory.PadicLanglandsDrinfeld.ColmezCorrespondence.BorelInduction
public import PaperLib.NumberTheory.PadicLanglandsDrinfeld.PhiNModule
public import PaperLib.RepresentationTheory.LocallyAnalytic.Steinberg
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.WittVector.Compare
public import TauCeti.RingTheory.Perfectoid.Complete
public import TauCeti.RingTheory.Perfectoid.Padic

/-!
# Colmez's $p$-Adic Local Langlands Correspondence for $\mathrm{GL}_2(\mathbb{Q}_p)$

Canonical `PaperLib` megatheorems for Colmez's $p$-adic local Langlands correspondence for
$\mathrm{GL}_2(\mathbb{Q}_p)$ (including compatibility with Fontaine's de Rham and Hodge--Tate
period rings and locally algebraic vectors) and Breuil--Colmez unitary Banach completions of
locally algebraic Steinberg representations at even weight $2m$ ($m \ge 1$), together with standard
`@[megatheorem_corollary]` consequences, base-case witnesses, and hypothesis-sharpness
counterexamples.

Foundations (under standard Lean axioms) are modularized across two re-exported submodules:
* `PaperLib.NumberTheory.PadicLanglandsDrinfeld.ColmezCorrespondence.BorelInduction`:
  geometric local reciprocity, $2$-dimensional Galois representations,
  $\mathrm{GL}_2(\mathbb{Z}_p)$, Iwasawa decomposition, and continuous Borel parabolic induction.
* `PaperLib.NumberTheory.PadicLanglandsDrinfeld.ColmezCorrespondence.BanachPredicates`:
  topological irreducibility, Schur endomorphisms, central characters, determinant twists,
  non-ordinarity, and continuous Banach equivalence invariance.

## Main declarations

* **Fontaine period rings and $p$-adic Hodge predicates**: `FontaineAinf`, `fontaineThetaInt`,
  `FontaineBinfPlus`, `fontaineThetaQp`, `FontaineBdRPlus`, `FontaineBdR`, `fontaineDdR`,
  `IsFontaineDeRham`, `fontaineHTGraded`, `HasFontaineHodgeTateWeights`,
  `HasFontaineHodgeTateWeights.eq_of_le`.
* **Locally algebraic representations of $\mathrm{GL}_2(\mathbb{Q}_p)$**:
  `locAlgSteinbergEvenCarrier`, `padicUnramifiedPowChar`, `locAlgSteinbergEvenRep`,
  `gl2AlgWeightCarrier`, `gl2AlgWeightRep`, `IsSmoothGL2Rep`, `IsSmoothAdmissibleGL2Rep`,
  `gl2LocAlgSubmodule`, `gl2LocAlgRep`, `IsSpecialLocAlgGL2`, `IsSupercuspidalSmoothGL2`,
  `IsSupercuspidalLocAlgGL2`, `IsDiscreteSeriesLocAlgGL2`.
* **Canonical megatheorems**: `colmez_padic_local_langlands`,
  `breuil_colmez_steinberg_unitary_completions`.
* **Standard corollaries (`@[megatheorem_corollary]`)**:
  `colmez_exists_unique_galois_class_of_nonOrdinary_banach`,
  `colmez_centralChar_eq_of_isContBanachEquiv`,
  `colmez_twist_centralChar_and_nonOrdinary_equiv`,
  `breuil_colmez_exists_infinitely_many_absIrred_galois`,
  `breuil_colmez_exists_infinitely_many_steinberg_completions`,
  `breuil_colmez_nonempty_absIrredPadicGaloisRep`.
* **Base-case (under standard Lean axioms) & sharpness witnesses**: `detCharBanachRep`,
  `continuous_action_detCharBanachRep`, `isBanachNormUnitary_detCharBanachRep_one`,
  `isAdmissibleBanach_detCharBanachRep_one`, `isTopIrreducibleBanach_detCharBanachRep_one`,
  `hasScalarContinuousEnd_detCharBanachRep_one`, `hasGL2CentralChar_detCharBanachRep_one`,
  `not_isAdmissibleUnitaryAbsIrredBanach_trivialGL2Banach`,
  `isOrdinaryBanach_detCharBanachRep_one`, `isOrdinaryBanach_contBorelParabolicInd`,
  `not_finiteDimensional_contBorelIndCarrier_one`,
  `not_isNonOrdinaryAdmissibleBanach_contBorelParabolicInd_one`,
  `not_isAbsIrreducible_trivialPadicGaloisRep`, `not_isBanachNormUnitary_detMulBanachRep`,
  `locAlgSteinbergEvenRep_central_apply`, `nontrivial_locAlgSteinbergEvenCarrier`,
  `locAlgSteinbergEvenRep_zero_central_trivial`,
  `locAlgSteinbergEvenRep_zero_equiv_smoothSteinberg`.
-/

public section

open scoped Topology MatrixGroups Matrix TensorProduct

namespace PadicLanglands

section SteinbergDefs
variable (p : ℕ) [hp : Fact p.Prime]

/-- Carrier of the locally algebraic Steinberg representation of `GL₂(ℚ_[p])` at weight `2m`. -/
abbrev locAlgSteinbergEvenCarrier (L : Type) [NormedField L] (m : ℕ) : Type :=
  (L ⊗[L] Representation.gl2SmoothSteinbergCarrier ℚ_[p] L) ⊗[L]
    Representation.algWeightSubmodule L (({()} : Finset Unit) : Set Unit)
      (fun _ ↦ (2 * m : ℤ), fun _ ↦ 0)

section PadicChars
variable (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]

/-- Unramified $p$-adic power character `x ↦ p ^ (e * v_p(x))` valued in `Lˣ`. -/
noncomputable def padicUnramifiedPowChar (e : ℤ) : ℚ_[p]ˣ →* Lˣ where
  toFun x := (Units.mk0 (p : L) (by
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero)) ^ (e * Padic.valuation (x : ℚ_[p]))
  map_one' := by simp [Padic.valuation_one]
  map_mul' x y := by
    rw [Units.val_mul, Padic.valuation_mul (Units.ne_zero x) (Units.ne_zero y), mul_add, zpow_add]
/-- Evaluation of `padicUnramifiedPowChar p L e` at `x : ℚ_[p]ˣ` as `p ^ (e * v_p(x))`. -/
@[simp, grind =] theorem padicUnramifiedPowChar_apply (e : ℤ) (x : ℚ_[p]ˣ) :
    ((padicUnramifiedPowChar p L e x : Lˣ) : L) = (p : L) ^ (e * Padic.valuation (x : ℚ_[p])) := by
  rw [padicUnramifiedPowChar]; simp

/-- The locally algebraic Steinberg representation `St(unr(p^{-m})) ⊗ Sym^{2m}` of `GL₂(ℚ_[p])`. -/
noncomputable def locAlgSteinbergEvenRep (m : ℕ) :
    Representation L (GL (Fin 2) ℚ_[p]) (locAlgSteinbergEvenCarrier p L m) :=
  Representation.locallyAnalyticSteinbergRep (fun _ : Unit ↦ algebraMap ℚ_[p] L) {()}
    (padicUnramifiedPowChar p L (-(m : ℤ))) (fun _ ↦ (2 * m : ℤ), fun _ ↦ 0)

/-- Definitional unfolding of `locAlgSteinbergEvenRep` in terms of `locallyAnalyticSteinbergRep`. -/
theorem locAlgSteinbergEvenRep_def (m : ℕ) : locAlgSteinbergEvenRep p L m =
    Representation.locallyAnalyticSteinbergRep (fun _ : Unit ↦ algebraMap ℚ_[p] L) {()}
      (padicUnramifiedPowChar p L (-(m : ℤ))) (fun _ ↦ (2 * m : ℤ), fun _ ↦ 0) := by
  rw [locAlgSteinbergEvenRep]
end PadicChars
end SteinbergDefs

/-! ### 2. Fontaine's Period Rings `A_inf`, `B_inf⁺`, `B_dR⁺`, `B_dR` and `p`-Adic Hodge Weights -/

section FontainePeriodRings
open TauCeti.Huber
variable (p : ℕ) [hp : Fact p.Prime]

private lemma wittMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : S →+* T) (g : R →+* S) (w : WittVector p R) :
    WittVector.map f (WittVector.map g w) = WittVector.map (f.comp g) w := by
  ext k; simp

private lemma map_wittGhostComponent {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) (w : WittVector p R) :
    f (WittVector.ghostComponent n w) = WittVector.ghostComponent n (WittVector.map f w) := by
  rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply, MvPolynomial.map_aeval,
    MvPolynomial.aeval_def, RingHom.ext_int (f.comp (algebraMap ℤ R)) (algebraMap ℤ S)]
  exact congrArg (fun g ↦ MvPolynomial.eval₂ (algebraMap ℤ S) g _) (funext fun k ↦ by simp)

private lemma norm_padicAlgCl_gal (σ : Field.absoluteGaloisGroup ℚ_[p]) (x : PadicAlgCl p) :
    ‖σ.toAlgHom x‖ = ‖x‖ := by
  let e : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := σ
  change spectralNorm ℚ_[p] (PadicAlgCl p) (e x) = spectralNorm ℚ_[p] (PadicAlgCl p) x
  unfold spectralNorm; rw [minpoly.algEquiv_eq e x]

private lemma continuous_padicAlgCl_gal (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    Continuous σ.toRingEquiv.toRingHom :=
  (AddMonoidHomClass.isometry_of_norm _ (norm_padicAlgCl_gal p σ)).continuous

/-- Isometric ring endomorphism of `ℂ_[p]` extending `σ ∈ G_{ℚ_p}` from `ℚ̄_p`. -/
noncomputable def padicComplexGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) : ℂ_[p] →+* ℂ_[p] :=
  UniformSpace.Completion.mapRingHom σ.toRingEquiv.toRingHom (continuous_padicAlgCl_gal p σ)

private lemma padicComplexGalHom_coe (σ : Field.absoluteGaloisGroup ℚ_[p]) (x : PadicAlgCl p) :
    padicComplexGalHom p σ (x : ℂ_[p]) = ((σ.toAlgHom x : PadicAlgCl p) : ℂ_[p]) :=
  UniformSpace.Completion.mapRingHom_coe (continuous_padicAlgCl_gal p σ) x

/-- `ℚ_[p]`-algebra endomorphism of `ℂ_[p]` extending `σ ∈ G_{ℚ_p}`. -/
noncomputable def padicComplexGalAlgHom (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p] :=
  { padicComplexGalHom p σ with
    commutes' a := by
      change padicComplexGalHom p σ (algebraMap ℚ_[p] ℂ_[p] a) = algebraMap ℚ_[p] ℂ_[p] a
      rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], ← PadicComplex.coe_eq,
        padicComplexGalHom_coe, AlgHom.commutes] }

private lemma norm_padicComplexGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) (x : ℂ_[p]) :
    ‖padicComplexGalHom p σ x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_map) continuous_norm)
    fun a ↦ ?_
  rw [padicComplexGalHom_coe, PadicComplex.norm_extends, PadicComplex.norm_extends,
    norm_padicAlgCl_gal]

/-- Induced `G_{ℚ_p}`-endomorphism of `𝓞_{ℂ_p} = powerBoundedSubring ℂ_[p]`. -/
noncomputable def padicComplexIntGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    powerBoundedSubring ℂ_[p] →+* powerBoundedSubring ℂ_[p] :=
  ((padicComplexGalHom p σ).comp (powerBoundedSubring ℂ_[p]).subtype).codRestrict _ fun x ↦ by
    rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one]
    change ‖padicComplexGalHom p σ (x : ℂ_[p])‖ ≤ 1
    rw [norm_padicComplexGalHom]
    exact isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp x.2)

/-- Non-invertibility of `p` in `𝓞_{ℂ_p} = powerBoundedSubring ℂ_[p]`. -/
instance factNotIsUnitNatCastPowerBounded :
    Fact ¬ IsUnit (p : powerBoundedSubring ℂ_[p]) :=
  ⟨IsAdicComplete.not_isUnit_of_mem
    (I := Ideal.span {(p : powerBoundedSubring ℂ_[p])}) (Ideal.mem_span_singleton_self _)⟩

/-- Fontaine's integral period ring `A_inf = W(𝓞_{ℂ_p}♭)`. -/
abbrev FontaineAinf : Type := WittVector p (PreTilt (powerBoundedSubring ℂ_[p]) p)

/-- Fontaine's surjective ring homomorphism `θ : A_inf →+* 𝓞_{ℂ_p}`. -/
noncomputable def fontaineThetaInt : FontaineAinf p →+* powerBoundedSubring ℂ_[p] :=
  WittVector.fontaineTheta (powerBoundedSubring ℂ_[p]) p

/-- Induced `G_{ℚ_p}`-endomorphism of `ModP 𝓞_{ℂ_p} p = 𝓞_{ℂ_p} ⧸ (p)`. -/
noncomputable def padicComplexModPGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    ModP (powerBoundedSubring ℂ_[p]) p →+* ModP (powerBoundedSubring ℂ_[p]) p :=
  Ideal.quotientMap _ (padicComplexIntGalHom p σ) fun x hx ↦ by
    rcases Ideal.mem_span_singleton.mp hx with ⟨y, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨padicComplexIntGalHom p σ y, by simp⟩

/-- Induced `G_{ℚ_p}`-endomorphism of the tilt `𝓞_{ℂ_p}♭ = PreTilt 𝓞_{ℂ_p} p`. -/
noncomputable def padicComplexTiltGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    PreTilt (powerBoundedSubring ℂ_[p]) p →+* PreTilt (powerBoundedSubring ℂ_[p]) p :=
  Perfection.map p (padicComplexModPGalHom p σ)

/-- Induced `G_{ℚ_p}`-endomorphism of `A_inf = W(𝓞_{ℂ_p}♭)`. -/
noncomputable def fontaineAinfGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    FontaineAinf p →+* FontaineAinf p :=
  WittVector.map (padicComplexTiltGalHom p σ)

/-- Galois equivariance `θ (σ x) = σ (θ x)` of Fontaine's map `θ : A_inf →+* 𝓞_{ℂ_p}`. -/
theorem fontaineThetaInt_gal (σ : Field.absoluteGaloisGroup ℚ_[p]) (x : FontaineAinf p) :
    fontaineThetaInt p (fontaineAinfGalHom p σ x) =
      padicComplexIntGalHom p σ (fontaineThetaInt p x) := by
  let I : Ideal (powerBoundedSubring ℂ_[p]) := Ideal.span {(p : powerBoundedSubring ℂ_[p])}
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := I) (M := powerBoundedSubring ℂ_[p]) _ fun n ↦ ?_)
  cases n with
  | zero => simp [SModEq.zero]
  | succ n =>
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
    let φn : (powerBoundedSubring ℂ_[p] ⧸ I ^ (n + 1)) →+*
        (powerBoundedSubring ℂ_[p] ⧸ I ^ (n + 1)) :=
      Ideal.quotientMap _ (padicComplexIntGalHom p σ) fun a ha ↦ by
        rw [Ideal.span_singleton_pow] at ha ⊢
        rcases Ideal.mem_span_singleton.mp ha with ⟨b, rfl⟩
        exact Ideal.mem_span_singleton.mpr ⟨padicComplexIntGalHom p σ b, by simp⟩
    change Ideal.Quotient.mk (I ^ (n + 1)) (fontaineThetaInt p (fontaineAinfGalHom p σ x)) =
      φn (Ideal.Quotient.mk (I ^ (n + 1)) (fontaineThetaInt p x))
    rw [fontaineThetaInt, WittVector.mk_pow_fontaineTheta, WittVector.mk_pow_fontaineTheta]
    have hghost : ∀ w : WittVector p (powerBoundedSubring ℂ_[p] ⧸ I),
        WittVector.ghostComponentModPPow n (WittVector.map (padicComplexModPGalHom p σ) w) =
          φn (WittVector.ghostComponentModPPow n w) := fun w ↦ by
      obtain ⟨w0, rfl⟩ := WittVector.map_surjective _ Ideal.Quotient.mk_surjective w
      have hmap : WittVector.map (padicComplexModPGalHom p σ)
          (WittVector.map (Ideal.Quotient.mk I) w0) =
          WittVector.map (Ideal.Quotient.mk I)
            (WittVector.map (padicComplexIntGalHom p σ) w0) := by
        rw [wittMap_comp, wittMap_comp]; rfl
      rw [hmap, WittVector.ghostComponentModPPow_map_mk, WittVector.ghostComponentModPPow_map_mk]
      exact (congrArg (Ideal.Quotient.mk (I ^ (n + 1)))
        (map_wittGhostComponent p (padicComplexIntGalHom p σ) n w0)).symm
    let eF := frobeniusEquiv (PreTilt (powerBoundedSubring ℂ_[p]) p) p
    have hfrob : ∀ z : PreTilt (powerBoundedSubring ℂ_[p]) p,
        eF.symm (padicComplexTiltGalHom p σ z) = padicComplexTiltGalHom p σ (eF.symm z) :=
      fun z ↦ eF.injective (by
        rw [RingEquiv.apply_symm_apply]
        change padicComplexTiltGalHom p σ z = (padicComplexTiltGalHom p σ (eF.symm z)) ^ p
        rw [← map_pow]; exact congrArg (padicComplexTiltGalHom p σ) (eF.apply_symm_apply z).symm)
    have hfrobIter : ∀ (k : ℕ) (z : PreTilt (powerBoundedSubring ℂ_[p]) p),
        eF.symm^[k] (padicComplexTiltGalHom p σ z) =
          padicComplexTiltGalHom p σ (eF.symm^[k] z) := by
      intro k; induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hfrob]
    dsimp [WittVector.fontaineThetaModPPow, fontaineAinfGalHom]
    rw [← hghost, wittMap_comp, wittMap_comp, wittMap_comp, wittMap_comp]
    refine congrArg (fun f : PreTilt (powerBoundedSubring ℂ_[p]) p →+*
        ModP (powerBoundedSubring ℂ_[p]) p ↦ WittVector.ghostComponentModPPow n
          (WittVector.map f x)) (RingHom.ext fun z ↦ ?_)
    change PreTilt.coeff 0 (eF.symm^[n] (padicComplexTiltGalHom p σ z)) =
      padicComplexModPGalHom p σ (PreTilt.coeff 0 (eF.symm^[n] z))
    rw [hfrobIter]; rfl

/-- Fontaine's ring `B_inf⁺ = A_inf[1/p]`. -/
abbrev FontaineBinfPlus : Type := Localization.Away (p : FontaineAinf p)

private lemma isUnit_p_in_padicComplex :
    IsUnit (((powerBoundedSubring ℂ_[p]).subtype.comp (fontaineThetaInt p))
      (p : FontaineAinf p)) := by
  rw [map_natCast]; exact IsUnit.mk0 (p : ℂ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)

/-- Fontaine's surjective ring homomorphism `θ_{ℚ_p} : B_inf⁺ = A_inf[1/p] →+* ℂ_[p]`. -/
noncomputable def fontaineThetaQp : FontaineBinfPlus p →+* ℂ_[p] :=
  IsLocalization.Away.lift (p : FontaineAinf p) (isUnit_p_in_padicComplex p)

private lemma isUnit_p_gal_binfPlus (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    IsUnit (((algebraMap (FontaineAinf p) (FontaineBinfPlus p)).comp (fontaineAinfGalHom p σ))
      (p : FontaineAinf p)) := by
  simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (p : FontaineAinf p)

/-- Induced `G_{ℚ_p}`-endomorphism of `B_inf⁺ = A_inf[1/p]`. -/
noncomputable def fontaineBinfPlusGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    FontaineBinfPlus p →+* FontaineBinfPlus p :=
  IsLocalization.Away.lift (p : FontaineAinf p) (isUnit_p_gal_binfPlus p σ)

private lemma fontaineBinfPlusGalHom_comp (σ τ : Field.absoluteGaloisGroup ℚ_[p]) :
    (fontaineBinfPlusGalHom p σ).comp (fontaineBinfPlusGalHom p τ) =
      fontaineBinfPlusGalHom p (σ * τ) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : FontaineAinf p))
  ext x : 1
  simp only [RingHom.comp_apply, fontaineBinfPlusGalHom, IsLocalization.Away.lift_eq]
  congr 1; rw [fontaineAinfGalHom, fontaineAinfGalHom, wittMap_comp, fontaineAinfGalHom]
  refine congrArg (fun f ↦ WittVector.map f x) (RingHom.ext fun z ↦ Perfection.ext fun n ↦ ?_)
  change padicComplexModPGalHom p σ (padicComplexModPGalHom p τ (Perfection.coeff _ p n z)) =
    padicComplexModPGalHom p (σ * τ) (Perfection.coeff _ p n z)
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff _ p n z)
  rw [← hu]
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  change padicComplexGalHom p σ (padicComplexGalHom p τ (u : ℂ_[p])) =
    padicComplexGalHom p (σ * τ) (u : ℂ_[p])
  refine UniformSpace.Completion.induction_on (u : ℂ_[p])
    (isClosed_eq (UniformSpace.Completion.continuous_map.comp
      UniformSpace.Completion.continuous_map) UniformSpace.Completion.continuous_map) fun a ↦ ?_
  rw [padicComplexGalHom_coe, padicComplexGalHom_coe, padicComplexGalHom_coe]; rfl

private lemma fontaineBinfPlusGalHom_one :
    fontaineBinfPlusGalHom p 1 = RingHom.id (FontaineBinfPlus p) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : FontaineAinf p))
  ext x : 1
  simp only [RingHom.comp_apply, RingHom.id_apply, fontaineBinfPlusGalHom,
    IsLocalization.Away.lift_eq]
  congr 1
  have h1 : padicComplexTiltGalHom p 1 = RingHom.id _ :=
    RingHom.ext fun z ↦ Perfection.ext fun n ↦ by
      change padicComplexModPGalHom p 1 (Perfection.coeff _ p n z) = Perfection.coeff _ p n z
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff _ p n z)
      rw [← hu]; change Ideal.Quotient.mk _ (padicComplexIntGalHom p 1 u) = Ideal.Quotient.mk _ u
      congr 1; apply Subtype.ext
      change padicComplexGalHom p 1 (u : ℂ_[p]) = (u : ℂ_[p])
      refine UniformSpace.Completion.induction_on (u : ℂ_[p])
        (isClosed_eq UniformSpace.Completion.continuous_map continuous_id) fun a ↦ ?_
      rw [padicComplexGalHom_coe]; rfl
  rw [fontaineAinfGalHom, h1]; simp

private lemma fontaineThetaQp_gal (σ : Field.absoluteGaloisGroup ℚ_[p]) (x : FontaineBinfPlus p) :
    fontaineThetaQp p (fontaineBinfPlusGalHom p σ x) =
      padicComplexGalHom p σ (fontaineThetaQp p x) := by
  have hEq : (fontaineThetaQp p).comp (fontaineBinfPlusGalHom p σ) =
      (padicComplexGalHom p σ).comp (fontaineThetaQp p) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : FontaineAinf p))
    ext a : 1
    simp only [RingHom.comp_apply, fontaineBinfPlusGalHom, fontaineThetaQp,
      IsLocalization.Away.lift_eq, fontaineThetaInt_gal]
    rfl
  exact DFunLike.congr_fun hEq x

/-- Kernel ideal `ker(θ_{ℚ_p}) ◁ B_inf⁺`. -/
noncomputable def fontaineThetaKer : Ideal (FontaineBinfPlus p) :=
  RingHom.ker (fontaineThetaQp p)

/-- Fontaine's complete discrete valuation ring `B_dR⁺ = lim_← B_inf⁺ / (ker θ_{ℚ_p})ⁿ`. -/
def FontaineBdRPlus : Type := AdicCompletion (fontaineThetaKer p) (FontaineBinfPlus p)

/-- Commutative ring structure on Fontaine's ring `B_dR⁺`. -/
noncomputable instance instCommRingFontaineBdRPlus : CommRing (FontaineBdRPlus p) :=
  inferInstanceAs (CommRing (AdicCompletion (fontaineThetaKer p) (FontaineBinfPlus p)))

private lemma mem_ker_pow_smul_top_gal (σ : Field.absoluteGaloisGroup ℚ_[p]) (n : ℕ) :
    (fontaineThetaKer p ^ n • ⊤ : Ideal (FontaineBinfPlus p)) ≤
      (fontaineThetaKer p ^ n • ⊤ : Ideal (FontaineBinfPlus p)).comap
        (fontaineBinfPlusGalHom p σ) := by
  simp only [smul_eq_mul, Ideal.mul_top]
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) n
  rw [Ideal.mem_comap, fontaineThetaKer, RingHom.mem_ker, fontaineThetaQp_gal,
    RingHom.mem_ker.mp hx, map_zero]

private noncomputable def fontaineBdRPlusLevelGal (σ : Field.absoluteGaloisGroup ℚ_[p]) (n : ℕ) :
    (FontaineBinfPlus p ⧸ (fontaineThetaKer p ^ n • ⊤ : Ideal (FontaineBinfPlus p))) →+*
      (FontaineBinfPlus p ⧸ (fontaineThetaKer p ^ n • ⊤ : Ideal (FontaineBinfPlus p))) :=
  Ideal.quotientMap _ (fontaineBinfPlusGalHom p σ) (mem_ker_pow_smul_top_gal p σ n)

/-- Induced `G_{ℚ_p}`-endomorphism of Fontaine's ring `B_dR⁺`. -/
noncomputable def fontaineBdRPlusGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    FontaineBdRPlus p →+* FontaineBdRPlus p where
  toFun x := ⟨fun n ↦ fontaineBdRPlusLevelGal p σ n (x.val n),
    fun {m n} hle ↦ by
      have hcomm : ∀ q,
          AdicCompletion.transitionMap (fontaineThetaKer p) (FontaineBinfPlus p) hle
            (fontaineBdRPlusLevelGal p σ n q) =
          fontaineBdRPlusLevelGal p σ m
            (AdicCompletion.transitionMap (fontaineThetaKer p) (FontaineBinfPlus p) hle q) :=
        fun q ↦ by
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective
            (fontaineThetaKer p ^ n • ⊤ : Submodule (FontaineBinfPlus p) (FontaineBinfPlus p)) q
          rfl
      simpa [x.property hle] using hcomm (x.val n)⟩
  map_one' := Subtype.ext (funext fun n ↦ map_one (fontaineBdRPlusLevelGal p σ n))
  map_mul' x y := Subtype.ext (funext fun n ↦
    map_mul (fontaineBdRPlusLevelGal p σ n) (x.val n) (y.val n))
  map_zero' := Subtype.ext (funext fun n ↦ map_zero (fontaineBdRPlusLevelGal p σ n))
  map_add' x y := Subtype.ext (funext fun n ↦
    map_add (fontaineBdRPlusLevelGal p σ n) (x.val n) (y.val n))

private lemma fontaineBdRPlusGalHom_comp (σ τ : Field.absoluteGaloisGroup ℚ_[p]) :
    (fontaineBdRPlusGalHom p σ).comp (fontaineBdRPlusGalHom p τ) =
      fontaineBdRPlusGalHom p (σ * τ) := by
  have hbinf := fontaineBinfPlusGalHom_comp p σ τ
  refine RingHom.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change fontaineBdRPlusLevelGal p σ n (fontaineBdRPlusLevelGal p τ n (x.val n)) =
    fontaineBdRPlusLevelGal p (σ * τ) n (x.val n)
  rw [← hb]; exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun hbinf b)

private lemma fontaineBdRPlusGalHom_one :
    fontaineBdRPlusGalHom p 1 = RingHom.id (FontaineBdRPlus p) := by
  have hbinf := fontaineBinfPlusGalHom_one p
  refine RingHom.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change fontaineBdRPlusLevelGal p 1 n (x.val n) = x.val n
  rw [← hb]; exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun hbinf b)

/-- Induced `G_{ℚ_p}`-automorphism of Fontaine's ring `B_dR⁺`. -/
noncomputable def fontaineBdRPlusGalEquiv (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    FontaineBdRPlus p ≃+* FontaineBdRPlus p :=
  RingEquiv.ofRingHom (fontaineBdRPlusGalHom p σ) (fontaineBdRPlusGalHom p σ⁻¹)
    ((fontaineBdRPlusGalHom_comp p σ σ⁻¹).trans
      (by rw [mul_inv_cancel, fontaineBdRPlusGalHom_one]))
    ((fontaineBdRPlusGalHom_comp p σ⁻¹ σ).trans
      (by rw [inv_mul_cancel, fontaineBdRPlusGalHom_one]))

/-- Fontaine's de Rham period ring `B_dR = Frac(B_dR⁺)`. -/
def FontaineBdR : Type := Localization (nonZeroDivisors (FontaineBdRPlus p))

/-- Commutative ring structure on Fontaine's period ring `B_dR`. -/
noncomputable instance instCommRingFontaineBdR : CommRing (FontaineBdR p) :=
  inferInstanceAs (CommRing (Localization (nonZeroDivisors (FontaineBdRPlus p))))

private lemma map_mem_nonZeroDivisors_fontaineBdRPlus (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    nonZeroDivisors (FontaineBdRPlus p) ≤
      (nonZeroDivisors (FontaineBdRPlus p)).comap (fontaineBdRPlusGalEquiv p σ).toRingHom := by
  intro a ha
  change fontaineBdRPlusGalEquiv p σ a ∈ nonZeroDivisors (FontaineBdRPlus p)
  refine mem_nonZeroDivisors_iff_right.mpr fun b hb ↦ ?_
  obtain ⟨c, rfl⟩ := (fontaineBdRPlusGalEquiv p σ).surjective b
  have h0 : c * a = 0 := (fontaineBdRPlusGalEquiv p σ).injective (by simpa [← map_mul] using hb)
  simp [mem_nonZeroDivisors_iff_right.mp ha c h0]

/-- Induced `G_{ℚ_p}`-endomorphism of Fontaine's period ring `B_dR = Frac(B_dR⁺)`. -/
noncomputable def fontaineBdRGalHom (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    FontaineBdR p →+* FontaineBdR p :=
  IsLocalization.map (S := Localization (nonZeroDivisors (FontaineBdRPlus p)))
    (Localization (nonZeroDivisors (FontaineBdRPlus p)))
    (fontaineBdRPlusGalEquiv p σ).toRingHom
    (map_mem_nonZeroDivisors_fontaineBdRPlus p σ)

/-- Canonical `ℤ_[p]`-embedding into `A_inf = W(𝓞_{ℂ_p}♭)` via `ℤ_[p] ≃ W(𝔽_p)`. -/
noncomputable def padicIntToFontaineAinf : ℤ_[p] →+* FontaineAinf p :=
  (WittVector.map (ZMod.castHom dvd_rfl (PreTilt (powerBoundedSubring ℂ_[p]) p))).comp
    (WittVector.fromPadicInt p)

private lemma isUnit_padicInt_ne_zero_in_binfPlus (z : nonZeroDivisors ℤ_[p]) :
    IsUnit (((algebraMap (FontaineAinf p) (FontaineBinfPlus p)).comp
      (padicIntToFontaineAinf p)) (z : ℤ_[p])) := by
  have hzne : (z : ℤ_[p]) ≠ 0 := nonZeroDivisors.ne_zero z.2
  have hspec : (z : ℤ_[p]) = (PadicInt.unitCoeff hzne : ℤ_[p]) * (p : ℤ_[p]) ^ z.1.valuation :=
    PadicInt.unitCoeff_spec hzne
  have hpunit : IsUnit ((p : FontaineBinfPlus p) ^ z.1.valuation) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (p : FontaineAinf p)).pow z.1.valuation
  rw [hspec, map_mul, map_pow, map_natCast]
  exact ((PadicInt.unitCoeff hzne).isUnit.map _).mul hpunit

/-- Canonical `ℚ_[p]`-embedding into `B_inf⁺ = A_inf[1/p]`. -/
noncomputable def padicToFontaineBinfPlus : ℚ_[p] →+* FontaineBinfPlus p :=
  IsLocalization.lift (S := ℚ_[p]) (M := nonZeroDivisors ℤ_[p])
    (isUnit_padicInt_ne_zero_in_binfPlus p)

private noncomputable def binfPlusToBdR : FontaineBinfPlus p →+* FontaineBdR p :=
  (algebraMap (FontaineBdRPlus p) (Localization (nonZeroDivisors (FontaineBdRPlus p)))).comp
    (algebraMap (FontaineBinfPlus p) (AdicCompletion (fontaineThetaKer p) (FontaineBinfPlus p)))

/-- Canonical `ℚ_[p]`-algebra map into Fontaine's period ring `B_dR`. -/
noncomputable def padicToFontaineBdR : ℚ_[p] →+* FontaineBdR p :=
  (binfPlusToBdR p).comp (padicToFontaineBinfPlus p)

/-- Canonical `ℚ_[p]`-algebra structure on Fontaine's period ring `B_dR`. -/
noncomputable instance instAlgebraPadicFontaineBdR : Algebra ℚ_[p] (FontaineBdR p) :=
  (padicToFontaineBdR p).toAlgebra

private lemma fontaineBdRGalHom_algebraMap (σ : Field.absoluteGaloisGroup ℚ_[p]) (a : ℚ_[p]) :
    fontaineBdRGalHom p σ (algebraMap ℚ_[p] (FontaineBdR p) a) =
      algebraMap ℚ_[p] (FontaineBdR p) a := by
  have hbinf : (fontaineBinfPlusGalHom p σ).comp (padicToFontaineBinfPlus p) =
      padicToFontaineBinfPlus p := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
    ext z : 1
    simp only [RingHom.comp_apply, padicToFontaineBinfPlus, IsLocalization.lift_eq,
      fontaineBinfPlusGalHom, IsLocalization.Away.lift_eq]
    congr 1
    change WittVector.map (padicComplexTiltGalHom p σ)
        (WittVector.map (ZMod.castHom dvd_rfl _) (WittVector.fromPadicInt p z)) =
      WittVector.map (ZMod.castHom dvd_rfl _) (WittVector.fromPadicInt p z)
    rw [wittMap_comp]; congr 2; exact RingHom.ext_zmod _ _
  have hplus : fontaineBdRPlusGalHom p σ
      (algebraMap (FontaineBinfPlus p)
        (AdicCompletion (fontaineThetaKer p) (FontaineBinfPlus p))
        (padicToFontaineBinfPlus p a)) =
      algebraMap (FontaineBinfPlus p)
        (AdicCompletion (fontaineThetaKer p) (FontaineBinfPlus p))
        (padicToFontaineBinfPlus p a) :=
    Subtype.ext (funext fun n ↦
      congrArg (Ideal.Quotient.mk (fontaineThetaKer p ^ n • ⊤ : Ideal (FontaineBinfPlus p)))
        (DFunLike.congr_fun hbinf a))
  change IsLocalization.map (S := Localization (nonZeroDivisors (FontaineBdRPlus p)))
      (Localization (nonZeroDivisors (FontaineBdRPlus p)))
      (fontaineBdRPlusGalEquiv p σ).toRingHom _
      (algebraMap (FontaineBdRPlus p) (Localization (nonZeroDivisors (FontaineBdRPlus p))) _) = _
  rw [IsLocalization.map_eq]
  exact congrArg
    (algebraMap (FontaineBdRPlus p) (Localization (nonZeroDivisors (FontaineBdRPlus p)))) hplus

/-- `ℚ_[p]`-algebra endomorphism of Fontaine's period ring `B_dR` induced by `σ ∈ G_{ℚ_p}`. -/
noncomputable def fontaineBdRGalAlgHom (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    FontaineBdR p →ₐ[ℚ_[p]] FontaineBdR p :=
  { fontaineBdRGalHom p σ with commutes' := fontaineBdRGalHom_algebraMap p σ }

/-- `L`-linear diagonal action of `σ ∈ G_{ℚ_p}` on `V_ρ ⊗_{ℚ_p} B_dR`. -/
noncomputable def fontaineDdRAction (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L)
    (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    ((Fin 2 → L) ⊗[ℚ_[p]] FontaineBdR p) →ₗ[L] ((Fin 2 → L) ⊗[ℚ_[p]] FontaineBdR p) where
  toAddHom := (TensorProduct.map ((galoisRepToRep ρ σ).restrictScalars ℚ_[p])
    (fontaineBdRGalAlgHom p σ).toLinearMap).toAddHom
  map_smul' c x := TensorProduct.inductionOn x
    (fun v b ↦ by
      change galoisRepToRep ρ σ (c • v) ⊗ₜ[ℚ_[p]] fontaineBdRGalAlgHom p σ b =
        c • (galoisRepToRep ρ σ v ⊗ₜ[ℚ_[p]] fontaineBdRGalAlgHom p σ b)
      rw [map_smul]; rfl)
    (fun x y hx hy ↦ by
      change (TensorProduct.map _ _) (c • (x + y)) = c • (TensorProduct.map _ _) (x + y)
      rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hx hy)

/-- Fontaine's `D_dR(ρ) = (V_ρ ⊗_{ℚ_p} B_dR)^{G_{ℚ_p}}` as an `L`-submodule. -/
noncomputable def fontaineDdR (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L) :
    Submodule L ((Fin 2 → L) ⊗[ℚ_[p]] FontaineBdR p) :=
  ⨅ σ : Field.absoluteGaloisGroup ℚ_[p],
    LinearMap.ker (fontaineDdRAction p L ρ σ - LinearMap.id)

/-- Fontaine's de Rham predicate on `ρ : G_{ℚ_p} →ₜ* GL (Fin 2) L`:
`dim_L (V_ρ ⊗_{ℚ_p} B_dR)^{G_{ℚ_p}} = 2` (equivalently `dim_{ℚ_p} D_dR(ρ) = dim_{ℚ_p} V_ρ`). -/
@[expose] def IsFontaineDeRham (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L) : Prop :=
  Module.Finite L (fontaineDdR p L ρ) ∧ Module.finrank L (fontaineDdR p L ρ) = 2

/-- Tate-twisted `ℚ_[p]`-linear `G_{ℚ_p}`-action `c ↦ χ_cyc(σ)^(-i) · σ(c)` on `ℂ_[p](-i)`. -/
noncomputable def padicComplexTateLin (i : ℤ) (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    ℂ_[p] →ₗ[ℚ_[p]] ℂ_[p] :=
  ((algebraMap ℚ_[p] ℂ_[p]
    ((TauCeti.localCyclotomicCharacter p ℚ_[p] σ : ℤ_[p]ˣ) : ℚ_[p])) ^ (-i)) •
    (padicComplexGalAlgHom p σ).toLinearMap

/-- `L`-linear diagonal action of `σ ∈ G_{ℚ_p}` on `V_ρ ⊗_{ℚ_p} ℂ_[p](-i)`. -/
noncomputable def fontaineHTAction (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L) (i : ℤ)
    (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    ((Fin 2 → L) ⊗[ℚ_[p]] ℂ_[p]) →ₗ[L] ((Fin 2 → L) ⊗[ℚ_[p]] ℂ_[p]) where
  toAddHom := (TensorProduct.map ((galoisRepToRep ρ σ).restrictScalars ℚ_[p])
    (padicComplexTateLin p i σ)).toAddHom
  map_smul' c x := TensorProduct.inductionOn x
    (fun v b ↦ by
      change galoisRepToRep ρ σ (c • v) ⊗ₜ[ℚ_[p]] padicComplexTateLin p i σ b =
        c • (galoisRepToRep ρ σ v ⊗ₜ[ℚ_[p]] padicComplexTateLin p i σ b)
      rw [map_smul]; rfl)
    (fun x y hx hy ↦ by
      change (TensorProduct.map _ _) (c • (x + y)) = c • (TensorProduct.map _ _) (x + y)
      rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hx hy)

/-- Fontaine's `i`-th Hodge--Tate space `D_HT^i(ρ) = (V_ρ ⊗_{ℚ_p} ℂ_[p](-i))^{G_{ℚ_p}}`. -/
noncomputable def fontaineHTGraded (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L) (i : ℤ) :
    Submodule L ((Fin 2 → L) ⊗[ℚ_[p]] ℂ_[p]) :=
  ⨅ σ : Field.absoluteGaloisGroup ℚ_[p],
    LinearMap.ker (fontaineHTAction p L ρ i σ - LinearMap.id)

/-- Fontaine's Hodge--Tate weights predicate: `ρ` is Hodge--Tate with weight pair `lam = (wt1, wt2)`
(normalized so the `p`-adic cyclotomic character `χ_cyc` has Hodge--Tate weight `+1`). -/
@[expose] def HasFontaineHodgeTateWeights (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L) (lam : HodgeTateWeight) : Prop :=
  ∀ i : ℤ, Module.Finite L (fontaineHTGraded p L ρ i) ∧
    Module.finrank L (fontaineHTGraded p L ρ i) =
      (if i = lam.wt1 then 1 else 0) + (if i = lam.wt2 then 1 else 0)

/-- Ordered Hodge--Tate weight pairs are uniquely determined by `HasFontaineHodgeTateWeights`. -/
theorem HasFontaineHodgeTateWeights.eq_of_le {L : Type} [NormedField L] [NormedAlgebra ℚ_[p] L]
    {ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L} {lam₁ lam₂ : HodgeTateWeight}
    (h₁ : HasFontaineHodgeTateWeights p L ρ lam₁) (h₂ : HasFontaineHodgeTateWeights p L ρ lam₂)
    (hle₁ : lam₁.wt2 ≤ lam₁.wt1) (hle₂ : lam₂.wt2 ≤ lam₂.wt1) : lam₁ = lam₂ := by
  have hdim : ∀ i : ℤ, (if i = lam₁.wt1 then 1 else 0) + (if i = lam₁.wt2 then 1 else 0) =
      (if i = lam₂.wt1 then 1 else 0) + (if i = lam₂.wt2 then 1 else 0) :=
    fun i ↦ (h₁ i).2.symm.trans (h₂ i).2
  have ha := hdim lam₁.wt1
  have hb := hdim lam₁.wt2
  have pos_of {x a b : ℤ} (h : 1 ≤ (if x = a then 1 else 0) + (if x = b then 1 else 0)) :
      x = a ∨ x = b := by
    by_contra hc; push Not at hc; simp [hc.1, hc.2] at h
  by_cases h1 : lam₁.wt1 = lam₁.wt2
  · have h2 : (if lam₁.wt1 = lam₂.wt1 then 1 else 0) +
        (if lam₁.wt1 = lam₂.wt2 then 1 else 0) = 2 := by simpa [h1] using ha.symm
    have h2a : lam₁.wt1 = lam₂.wt1 := by
      by_contra hc; simp only [hc, ↓reduceIte, zero_add] at h2
      by_cases hd : lam₁.wt1 = lam₂.wt2 <;> simp [hd] at h2
    have h2b : lam₁.wt1 = lam₂.wt2 := by
      by_contra hc; simp only [hc, ↓reduceIte, add_zero] at h2
      by_cases hd : lam₁.wt1 = lam₂.wt1 <;> simp [hd] at h2
    exact HodgeTateWeight.ext h2a (h1.symm.trans h2b)
  · have h1a : lam₁.wt1 = lam₂.wt1 ∨ lam₁.wt1 = lam₂.wt2 :=
      pos_of (by simpa [h1] using ha.le)
    have h1b : lam₁.wt2 = lam₂.wt1 ∨ lam₁.wt2 = lam₂.wt2 :=
      pos_of (by simpa [Ne.symm h1] using hb.le)
    exact HodgeTateWeight.ext (by omega) (by omega)

end FontainePeriodRings

/-! ### 3. Locally Algebraic and Discrete-Series Representations of `GL₂(ℚ_[p])` -/

section LocallyAlgebraicGL2

/-- Carrier `Sym^{wt1 - wt2 - 1}(L²) ⊗ det^{wt2}` of the irreducible algebraic representation
associated to a regular dominant Hodge--Tate weight pair `lam = (wt1, wt2)`. -/
abbrev gl2AlgWeightCarrier (L : Type) [Field L] (lam : HodgeTateWeight) : Type :=
  Representation.algWeightSubmodule L (({()} : Finset Unit) : Set Unit)
    (fun _ ↦ lam.wt1 - 1, fun _ ↦ lam.wt2)

/-- Linear equivalence identifying `gl2AlgWeightCarrier L lam` (for `lam.IsRegularDominant`) with
`Fin (lam.wt1 - lam.wt2).toNat → L` via the homogeneous bivariate monomial basis. -/
noncomputable def gl2AlgWeightCarrierEquiv {L : Type} [Field L] {lam : HodgeTateWeight}
    (hlam : lam.IsRegularDominant) :
    gl2AlgWeightCarrier L lam ≃ₗ[L] (Fin (lam.wt1 - lam.wt2).toNat → L) := by
  have hgt : lam.wt2 < lam.wt1 := (HodgeTateWeight.isRegularDominant_iff lam).mp hlam
  have h01 : (((), (0 : Fin 2)) : Unit × Fin 2) ≠ ((), 1) := by decide
  let mon (i : Fin (lam.wt1 - lam.wt2).toNat) : Unit × Fin 2 →₀ ℕ :=
    Finsupp.single ((), 0) i.1 + Finsupp.single ((), 1) ((lam.wt1 - lam.wt2).toNat - 1 - i.1)
  have hmon0 (i : Fin (lam.wt1 - lam.wt2).toNat) : mon i ((), 0) = i.1 := by
    change Finsupp.single ((), (0 : Fin 2)) i.1 ((), 0) +
      Finsupp.single ((), (1 : Fin 2)) _ ((), 0) = i.1
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01, add_zero]
  have hmon1 (i : Fin (lam.wt1 - lam.wt2).toNat) :
      mon i ((), 1) = (lam.wt1 - lam.wt2).toNat - 1 - i.1 := by
    change Finsupp.single ((), (0 : Fin 2)) i.1 ((), 1) +
      Finsupp.single ((), (1 : Fin 2)) _ ((), 1) = _
    rw [Finsupp.single_eq_of_ne h01.symm, Finsupp.single_eq_same, zero_add]
  have hmon_mem (i : Fin (lam.wt1 - lam.wt2).toNat) :
      MvPolynomial.monomial (mon i) (1 : L) ∈
        Representation.algWeightSubmodule L (({()} : Finset Unit) : Set Unit)
          (fun _ ↦ lam.wt1 - 1, fun _ ↦ lam.wt2) :=
    Representation.monomial_mem_algWeightSubmodule
      (S := (({()} : Finset Unit) : Set Unit)) (h := (fun _ ↦ lam.wt1 - 1, fun _ ↦ lam.wt2))
      (fun u _ ↦ by
        cases u; have hi := i.2
        change mon i ((), 0) + mon i ((), 1) = (lam.wt1 - 1 - lam.wt2).toNat
        rw [hmon0, hmon1]; omega)
      (fun u hσ ↦ (hσ (by cases u; simp)).elim) 1
  have hmon_inj : ∀ i j : Fin (lam.wt1 - lam.wt2).toNat, mon i = mon j → i = j := fun i j h ↦
    Fin.ext <| by have h0 := DFunLike.congr_fun h ((), 0); rwa [hmon0, hmon0] at h0
  have hlcoeff (a b : Unit × Fin 2 →₀ ℕ) :
      MvPolynomial.lcoeff L a (MvPolynomial.monomial b (1 : L)) = if b = a then 1 else 0 := by
    rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
  refine LinearEquiv.ofLinearMap
    (LinearMap.pi fun i ↦ (MvPolynomial.lcoeff L (mon i)).comp (Submodule.subtype _))
    { toFun f := ∑ i, f i • ⟨MvPolynomial.monomial (mon i) 1, hmon_mem i⟩
      map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.smul_sum, smul_smul] }
    (LinearMap.ext fun f ↦ funext fun i ↦ by
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        LinearMap.pi_apply, Submodule.coe_subtype, LinearMap.id_apply,
        Submodule.coe_sum, SetLike.val_smul]
      rw [map_sum, Finset.sum_eq_single i
        (fun j _ hji ↦ by
          rw [map_smul, hlcoeff]; have hne : mon j ≠ mon i := fun h ↦ hji (hmon_inj j i h)
          simp [hne])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim), map_smul, hlcoeff]; simp)
    (LinearMap.ext fun P ↦ Subtype.ext <| MvPolynomial.ext _ _ fun e ↦ by
      rw [← MvPolynomial.lcoeff_apply, ← MvPolynomial.lcoeff_apply]
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        LinearMap.pi_apply, Submodule.coe_subtype, LinearMap.id_apply,
        Submodule.coe_sum, SetLike.val_smul]
      rw [map_sum]
      by_cases he : MvPolynomial.lcoeff L e P.1 = 0
      · rw [he, Finset.sum_eq_zero fun j _ ↦ ?_]
        rw [map_smul, hlcoeff]
        by_cases h : mon j = e
        · simp [h, he]
        · simp [h]
      · have hdeg := Representation.degree_eq_of_mem_algWeightSubmodule_of_mem P.2
          (by rwa [MvPolynomial.lcoeff_apply] at he)
          (Finset.mem_coe.mpr (Finset.mem_singleton_self ()))
        dsimp only at hdeg
        let i₀ : Fin (lam.wt1 - lam.wt2).toNat := ⟨e ((), 0), by omega⟩
        have hei : mon i₀ = e := by
          ext ⟨u, j⟩; cases u
          fin_cases j
          · exact hmon0 i₀
          · change mon i₀ ((), 1) = e ((), 1); rw [hmon1]; dsimp [i₀]; omega
        rw [Finset.sum_eq_single i₀
          (fun j _ hji ↦ by
            rw [map_smul, hlcoeff]
            have hne : mon j ≠ e := fun h ↦ hji (hmon_inj j i₀ (h.trans hei.symm))
            simp [hne])
          (fun hi ↦ (hi (Finset.mem_univ i₀)).elim), map_smul, hlcoeff]; simp [hei])

/-- `gl2AlgWeightCarrier L lam` is finite-dimensional of exact `L`-dimension
`(lam.wt1 - lam.wt2).toNat` for every regular dominant Hodge--Tate weight pair `lam`. -/
theorem finrank_gl2AlgWeightCarrier {L : Type} [Field L] {lam : HodgeTateWeight}
    (hlam : lam.IsRegularDominant) :
    Module.Finite L (gl2AlgWeightCarrier L lam) ∧
      Module.finrank L (gl2AlgWeightCarrier L lam) = (lam.wt1 - lam.wt2).toNat := by
  let e := gl2AlgWeightCarrierEquiv (L := L) hlam
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (Module.finrank_fin_fun L)⟩

/-- Irreducible algebraic `GL₂(L)`-representation `Sym^{wt1 - wt2 - 1}(L²) ⊗ det^{wt2}`. -/
noncomputable def gl2AlgWeightRepOverL {L : Type} [Field L] (lam : HodgeTateWeight) :
    Representation L (GL (Fin 2) L) (gl2AlgWeightCarrier L lam) :=
  Representation.algWeightRep (fun _ : Unit ↦ RingHom.id L) {()}
    (fun _ ↦ lam.wt1 - 1, fun _ ↦ lam.wt2)

variable (p : ℕ) [Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]

/-- Irreducible algebraic `GL₂(ℚ_[p])`-representation `Sym^{wt1 - wt2 - 1}(L²) ⊗ det^{wt2}`. -/
noncomputable def gl2AlgWeightRep (lam : HodgeTateWeight) :
    Representation L (GL (Fin 2) ℚ_[p]) (gl2AlgWeightCarrier L lam) :=
  Representation.algWeightRep (fun _ : Unit ↦ algebraMap ℚ_[p] L) {()}
    (fun _ ↦ lam.wt1 - 1, fun _ ↦ lam.wt2)

/-- A representation of `GL₂(ℚ_[p])` is smooth if every vector has open stabilizer. -/
def IsSmoothGL2Rep {V : Type*} [AddCommGroup V] [Module L V]
    (σ : Representation L (GL (Fin 2) ℚ_[p]) V) : Prop :=
  ∀ v : V, IsOpen {g : GL (Fin 2) ℚ_[p] | σ g v = v}

/-- A representation of `GL₂(ℚ_[p])` over `L` is smooth admissible if it is smooth and has
finite-dimensional fixed vectors under every open subgroup `U ≤ GL₂(ℚ_[p])`. -/
def IsSmoothAdmissibleGL2Rep {V : Type*} [AddCommGroup V] [Module L V]
    (σ : Representation L (GL (Fin 2) ℚ_[p]) V) : Prop :=
  IsSmoothGL2Rep p L σ ∧
    ∀ U : OpenSubgroup (GL (Fin 2) ℚ_[p]),
      Module.Finite L (⨅ k : U, LinearMap.ker (σ k.1 - LinearMap.id) : Submodule L V)

/-- The canonical subspace `B^{GL₂-alg}` of `GL₂(ℚ_[p])`-locally algebraic vectors of `π`, spanned
by the images of all `GL₂(ℚ_[p])`-equivariant maps `σ ⊗_L W_lam → B` with `lam` regular dominant
and `σ` a smooth `L`-representation of `GL₂(ℚ_[p])`. -/
noncomputable def gl2LocAlgSubmodule {B : Type*} [AddCommGroup B] [Module L B]
    (π : Representation L (GL (Fin 2) ℚ_[p]) B) : Submodule L B :=
  sSup {W : Submodule L B | ∃ (lam : HodgeTateWeight) (_ : lam.IsRegularDominant)
    (V : Type) (_ : AddCommGroup V) (_ : Module L V)
    (σ : Representation L (GL (Fin 2) ℚ_[p]) V) (_ : IsSmoothGL2Rep p L σ)
    (f : (V ⊗[L] gl2AlgWeightCarrier L lam) →ₗ[L] B),
      Representation.IsIntertwiningMap (σ.tprod (gl2AlgWeightRep p L lam)) π f ∧
      W = LinearMap.range f}

private lemma gl2LocAlgSubmodule_invariant {B : Type*} [AddCommGroup B] [Module L B]
    (π : Representation L (GL (Fin 2) ℚ_[p]) B) (g : GL (Fin 2) ℚ_[p]) :
    gl2LocAlgSubmodule p L π ≤ (gl2LocAlgSubmodule p L π).comap (π g) :=
  sSup_le fun _ ⟨lam, hlam, V, hA, hM, σ, hσ, f, hf, hW⟩ ↦ hW ▸ by
    rintro _ ⟨x, rfl⟩
    have hle : LinearMap.range f ≤ gl2LocAlgSubmodule p L π :=
      le_sSup ⟨lam, hlam, V, hA, hM, σ, hσ, f, hf, rfl⟩
    exact Submodule.mem_comap.mpr <| hle
      ⟨(σ.tprod (gl2AlgWeightRep p L lam)) g x, hf.isIntertwining g x⟩

/-- Restricted `GL₂(ℚ_[p])`-representation on `gl2LocAlgSubmodule p L π`. -/
noncomputable def gl2LocAlgRep {B : Type*} [AddCommGroup B] [Module L B]
    (π : Representation L (GL (Fin 2) ℚ_[p]) B) :
    Representation L (GL (Fin 2) ℚ_[p]) (gl2LocAlgSubmodule p L π) :=
  π.subrepresentation (gl2LocAlgSubmodule p L π) (gl2LocAlgSubmodule_invariant p L π)

/-- `π` has special (twisted Steinberg) locally algebraic vectors `St(χ) ⊗_L W_lam` of weight `lam`
and locally constant character `χ : ℚ_[p]ˣ →* Lˣ`. -/
@[expose] def IsSpecialLocAlgGL2 {B : Type*} [AddCommGroup B] [Module L B]
    (π : Representation L (GL (Fin 2) ℚ_[p]) B) (lam : HodgeTateWeight)
    (χ : ℚ_[p]ˣ →* Lˣ) : Prop :=
  IsOpen (MonoidHom.ker χ : Set ℚ_[p]ˣ) ∧
    Nonempty (((Representation.twistedSmoothSteinbergRep χ).tprod
      (gl2AlgWeightRep p L lam)).Equiv (gl2LocAlgRep p L π))

/-- A smooth representation `σ` of `GL₂(ℚ_[p])` over `L` is supercuspidal if it is smooth
admissible, irreducible, and has vanishing unipotent Jacquet module `V_{N⁻} = 0`. -/
@[expose] def IsSupercuspidalSmoothGL2 {V : Type*} [AddCommGroup V] [Module L V]
    (σ : Representation L (GL (Fin 2) ℚ_[p]) V) : Prop :=
  IsSmoothAdmissibleGL2Rep p L σ ∧ σ.IsIrreducible ∧
    Submodule.span L {z : V | ∃ (x : ℚ_[p]) (w : V), z = σ (lowerUnipGL2 p x) w - w} = ⊤

/-- `π` has supercuspidal locally algebraic vectors `σ ⊗_L W_lam` of weight `lam`. -/
@[expose] def IsSupercuspidalLocAlgGL2 {B : Type*} [AddCommGroup B] [Module L B]
    (π : Representation L (GL (Fin 2) ℚ_[p]) B) (lam : HodgeTateWeight) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module L V)
    (σ : Representation L (GL (Fin 2) ℚ_[p]) V),
    IsSupercuspidalSmoothGL2 p L σ ∧
      Nonempty ((σ.tprod (gl2AlgWeightRep p L lam)).Equiv (gl2LocAlgRep p L π))

/-- `π` has discrete-series locally algebraic vectors of weight `lam` (either special Steinberg
`St(χ) ⊗_L W_lam` or supercuspidal `σ ⊗_L W_lam`). -/
@[expose] def IsDiscreteSeriesLocAlgGL2 {B : Type*} [AddCommGroup B] [Module L B]
    (π : Representation L (GL (Fin 2) ℚ_[p]) B) (lam : HodgeTateWeight) : Prop :=
  (∃ χ : ℚ_[p]ˣ →* Lˣ, IsSpecialLocAlgGL2 p L π lam χ) ∨ IsSupercuspidalLocAlgGL2 p L π lam

end LocallyAlgebraicGL2

/-! ### 4. Canonical Megatheorems -/

/-! ### 5. Standard Megatheorem Corollaries -/

section Corollaries
variable (p : ℕ) [Fact p.Prime] (L : Type) [NormedField L] [CompleteSpace L]
  [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]

end Corollaries

/-! ### 6. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section BaseCaseAndSharpness
variable (p : ℕ) [hp : Fact p.Prime]

private lemma scalar_units_comm {R : Type*} [CommRing R] (u : Rˣ) (g : GL (Fin 2) R) :
    Units.map (Matrix.scalar (Fin 2)).toMonoidHom u * g =
      g * Units.map (Matrix.scalar (Fin 2)).toMonoidHom u := by
  ext i j; exact congrFun (congrFun (Matrix.scalar_commute (u : R) (fun _ ↦ Commute.all _ _)
    (g : Matrix (Fin 2) (Fin 2) R)) i) j

private lemma det_scalar_units {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (Units.map (Matrix.scalar (Fin 2)).toMonoidHom u) = u ^ 2 := by
  ext; change (Matrix.scalar (Fin 2) (u : R)).det = (u : R) ^ 2
  rw [Matrix.scalar_apply, Matrix.det_diagonal]; simp [sq]

private lemma bottom_row_ne_zero (g : GL (Fin 2) ℚ_[p]) :
    (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 ≠ 0 ∨ (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0 := by
  by_contra h; push Not at h
  exact Units.ne_zero (Matrix.GeneralLinearGroup.det g)
    (by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h.1, h.2]; ring)

private lemma gl2Borel_mul_row1 (b : TauCeti.GL2Borel ℚ_[p]) (g : GL (Fin 2) ℚ_[p]) (j : Fin 2) :
    ((b.1 * g : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 j =
      (b.1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 j := by
  change ((b.1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) * (g : Matrix (Fin 2) (Fin 2) ℚ_[p])) 1 j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.GL2Borel.apply_one_zero b, zero_mul, zero_add]

private lemma isOpen_preimage_div_open {X : Type*} [TopologicalSpace X] {f₁ f₂ : X → ℚ_[p]}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) {U : Set ℚ_[p]} (hU : IsOpen U) :
    IsOpen {x | f₂ x ≠ 0 ∧ f₁ x / f₂ x ∈ U} := by
  rw [isOpen_iff_mem_nhds]; intro x ⟨hx2, hxU⟩
  filter_upwards [(isOpen_ne.preimage hf₂).mem_nhds hx2,
    (hf₁.continuousAt.div hf₂.continuousAt hx2).preimage_mem_nhds (hU.mem_nhds hxU)]
    with y hy1 hy2 using ⟨hy1, hy2⟩

/-- The $1$-dimensional continuous Banach representation `χ ∘ det` of `GL (Fin 2) ℚ_[p]` on `L`. -/
noncomputable def detCharBanachRep {L : Type*} [NormedField L] (χ : ℚ_[p]ˣ →ₜ* Lˣ) :
    ContRepresentation L (GL (Fin 2) ℚ_[p]) L :=
  .ofMonoidHom { toFun g := (χ (Matrix.GeneralLinearGroup.det g) : L) • ContinuousLinearMap.id L L
                 map_one' := by ext; simp, map_mul' g h := by ext; simp [mul_comm] }
/-- Evaluation of `detCharBanachRep p χ g x` as `(χ (det g) : L) * x`. -/
@[simp, grind =] theorem detCharBanachRep_apply {L : Type*} [NormedField L] (χ : ℚ_[p]ˣ →ₜ* Lˣ)
    (g : GL (Fin 2) ℚ_[p]) (x : L) :
    detCharBanachRep p χ g x = (χ (Matrix.GeneralLinearGroup.det g) : L) * x := by
  rw [detCharBanachRep]; exact smul_eq_mul _ _

/-- Joint continuity of `detCharBanachRep p χ`. -/
theorem continuous_action_detCharBanachRep {L : Type*} [NormedField L] (χ : ℚ_[p]ˣ →ₜ* Lˣ) :
    Continuous (fun q : GL (Fin 2) ℚ_[p] × L ↦ detCharBanachRep p χ q.1 q.2) :=
  ((Units.continuous_val.comp (χ.continuous.comp
    ((gl2DetHom ℚ_[p]).continuous.comp continuous_fst))).mul continuous_snd).congr
      fun q ↦ by simp

/-- **Base-case witness**: `detCharBanachRep p 1` on `ℚ_[p]` is Banach norm-unitary. -/
theorem isBanachNormUnitary_detCharBanachRep_one :
    (detCharBanachRep p (1 : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ)).IsBanachNormUnitary :=
  ⟨inferInstance, continuous_action_detCharBanachRep p 1, fun _ _ ↦ by simp⟩

/-- **Base-case witness**: `detCharBanachRep p 1` on `ℚ_[p]` is admissible Banach. -/
theorem isAdmissibleBanach_detCharBanachRep_one :
    (detCharBanachRep p (1 : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ)).IsAdmissibleBanach :=
  isAdmissibleBanach_of_padicInt_isometry p (continuous_action_detCharBanachRep p 1)
    ⟨⟨fun x _ ↦ ContinuousMap.const _ x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (fun x ↦ le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ ↦
      (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ ↦ le_rfl)
      (((ContinuousMap.const _ x).norm_coe_le_norm (1 : gl2PadicIntOpenSubgroup p)).trans
        (norm_le_pi_norm (fun _ : Fin 1 ↦ ContinuousMap.const _ x) 0)))
    (fun _ x _ _ ↦ by change detCharBanachRep p (1 : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ) _ x = x; simp)

/-- **Base-case witness**: `detCharBanachRep p 1` on `ℚ_[p]` is topologically irreducible. -/
theorem isTopIrreducibleBanach_detCharBanachRep_one :
    IsTopIrreducibleBanach (detCharBanachRep p (1 : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ)) :=
  ⟨inferInstance, fun W _ _ ↦ (em (W = ⊥)).imp_right fun hbot ↦ by
    obtain ⟨x, hxW, hx0⟩ : ∃ x ∈ W, x ≠ (0 : ℚ_[p]) := by
      by_contra hall; push Not at hall; exact hbot <| (Submodule.eq_bot_iff W).mpr hall
    exact Submodule.eq_top_iff'.mpr fun y ↦ by
      simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0] using W.smul_mem (y * x⁻¹) hxW⟩

/-- **Base-case witness**: `detCharBanachRep p 1` on `ℚ_[p]` has scalar continuous endomorphisms. -/
theorem hasScalarContinuousEnd_detCharBanachRep_one :
    HasScalarContinuousEnd (detCharBanachRep p (1 : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ)) := fun f _ ↦
  ⟨f 1, ContinuousLinearMap.ext fun x ↦ by
    simpa [smul_eq_mul, mul_comm] using (by simpa using f.map_smul x (1 : ℚ_[p]) : f x = x • f 1)⟩

/-- **Base-case witness**: `detCharBanachRep p 1` on `ℚ_[p]` has trivial central character. -/
theorem hasGL2CentralChar_detCharBanachRep_one :
    HasGL2CentralChar p (detCharBanachRep p (1 : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ)) 1 := fun _ _ ↦ by simp

/-- **Sharpness 1 (infinite-dimensionality)**: `detCharBanachRep p 1` fails
`IsAdmissibleUnitaryAbsIrredBanach` solely because `FiniteDimensional ℚ_[p] ℚ_[p]`. -/
theorem not_isAdmissibleUnitaryAbsIrredBanach_trivialGL2Banach :
    ¬ IsAdmissibleUnitaryAbsIrredBanach p (detCharBanachRep p (1 : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ)) :=
  fun h ↦ h.1 inferInstance

/-- **Sharpness 2 (ordinarity of trivial rep)**: `detCharBanachRep p 1` IS ordinary, realized
as the constant-function closed `GL₂(ℚ_[p])`-invariant line in `ContBorelIndCarrier p ℚ_[p] 1 1`. -/
theorem isOrdinaryBanach_detCharBanachRep_one :
    IsOrdinaryBanach p (detCharBanachRep p (1 : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ)) := by
  have h1 : ∀ x : ℚ_[p]ˣ, ‖((1 : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ) x : ℚ_[p])‖ = 1 := fun _ ↦ by simp
  let W : Submodule ℚ_[p] (ContBorelIndCarrier p ℚ_[p] 1 1) :=
    { carrier := {f | ∀ k, f.1 k = f.1 1}, zero_mem' _ := rfl
      add_mem' {f g} hf hg k := by change f.1 k + g.1 k = f.1 1 + g.1 1; rw [hf k, hg k]
      smul_mem' c {f} hf k := by change c * f.1 k = c * f.1 1; rw [hf k] }
  have hWclosed : IsClosed (W : Set (ContBorelIndCarrier p ℚ_[p] 1 1)) := by
    rw [show (W : Set (ContBorelIndCarrier p ℚ_[p] 1 1)) =
        ⋂ k : gl2PadicIntOpenSubgroup p, {f | f.1 k = f.1 1} from by ext f; simp [W]]
    exact isClosed_iInter fun k ↦ isClosed_eq ((continuous_eval_const k).comp
      continuous_subtype_val) ((continuous_eval_const 1).comp continuous_subtype_val)
  let ev : W →L[ℚ_[p]] ℚ_[p] :=
    ({ toFun w := w.1.1 1, map_add' _ _ := rfl, map_smul' _ _ := rfl } :
      W →ₗ[ℚ_[p]] ℚ_[p]).mkContinuous 1 fun w ↦ by rw [one_mul]; exact w.1.1.norm_coe_le_norm 1
  refine ⟨1, 1, h1, h1, W, hWclosed, fun g v hv k ↦ by
    change (contBorelParabolicInd p ℚ_[p] 1 1 h1 h1 g v).1 k =
      (contBorelParabolicInd p ℚ_[p] 1 1 h1 h1 g v).1 1
    simp [hv _],
    ev, fun c ↦ ⟨⟨⟨ContinuousMap.const _ c, fun _ _ _ ↦ by simp⟩, fun _ ↦ rfl⟩, rfl⟩, fun g w ↦ ?_⟩
  rw [detCharBanachRep_apply]
  change (contBorelParabolicInd p ℚ_[p] 1 1 h1 h1 g w.1).1 1 = 1 * w.1.1 1
  simp [w.2 _]

/-- **Sharpness 3 (ordinarity of Borel induction)**: every `contBorelParabolicInd` is ordinary. -/
theorem isOrdinaryBanach_contBorelParabolicInd {L : Type} [NormedField L]
    (χ₁ χ₂ : ℚ_[p]ˣ →ₜ* Lˣ) (hχ₁ : ∀ x, ‖(χ₁ x : L)‖ = 1) (hχ₂ : ∀ x, ‖(χ₂ x : L)‖ = 1) :
    IsOrdinaryBanach p (contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂) :=
  ⟨χ₁, χ₂, hχ₁, hχ₂, ⊤, isClosed_univ, fun _ _ _ ↦ Submodule.mem_top,
    (⊤ : Submodule L (ContBorelIndCarrier p L χ₁ χ₂)).subtypeL,
    fun v ↦ ⟨⟨v, Submodule.mem_top⟩, rfl⟩, fun _ _ ↦ rfl⟩

/-- **Sharpness 4 (infinite-dimensionality of ordinary Borel induction)**:
`ContBorelIndCarrier p ℚ_[p] 1 1` is infinite-dimensional over `ℚ_[p]`, witnessed by the clopen
`B`-left-invariant indicator functions `1_{‖k₁₀‖ = p^{-n} ‖k₁₁‖}` on `GL₂(ℤ_[p])`. -/
theorem not_finiteDimensional_contBorelIndCarrier_one :
    ¬ FiniteDimensional ℚ_[p] (ContBorelIndCarrier p ℚ_[p] 1 1) := by
  let S : ℕ → Set (gl2PadicIntOpenSubgroup p) := fun n ↦
    {k | ‖(k.1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ =
      (p : ℝ) ^ (-(n : ℤ)) * ‖(k.1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖}
  have hc : ∀ j : Fin 2, Continuous fun k : gl2PadicIntOpenSubgroup p ↦
      (k.1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 j := fun j ↦
    (continuous_id.matrix_elem 1 j).comp (Units.continuous_val.comp continuous_subtype_val)
  have hclopen : ∀ n : ℕ, IsClopen (S n) := fun n ↦ ⟨isClosed_eq (continuous_norm.comp (hc 0))
      (continuous_const.mul (continuous_norm.comp (hc 1))), by
    rw [show S n = {k | (k.1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0 ∧
        (k.1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 / (k.1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ∈
          Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ)))} from by
      ext k; refine ⟨fun h ↦ ?_, fun ⟨hd, h⟩ ↦ ?_⟩
      · have hd : (k.1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0 := fun hd0 ↦
          (bottom_row_ne_zero p k.1).elim
            (fun hc ↦ hc (norm_eq_zero.mp (by simpa [S, hd0] using h))) (· hd0)
        exact ⟨hd, by rw [Metric.mem_sphere, dist_zero_right, norm_div]
                      exact (div_eq_iff (norm_pos_iff.mpr hd).ne').mpr h⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_div] at h
        exact (div_eq_iff (norm_pos_iff.mpr hd).ne').mp h]
    exact isOpen_preimage_div_open p (hc 0) (hc 1)
      (IsUltrametricDist.isOpen_sphere 0 (zpow_pos (Nat.cast_pos.mpr hp.out.pos) _).ne')⟩
  let f : ℕ → ContBorelIndCarrier p ℚ_[p] 1 1 := fun n ↦
    ⟨⟨Set.indicator (S n) 1, (hclopen n).continuous_indicator continuous_const⟩, fun b k hk ↦ by
      have hmem : (⟨b.1 * k.1, hk⟩ : gl2PadicIntOpenSubgroup p) ∈ S n ↔ k ∈ S n := by
        simp only [S, Set.mem_ofPred_eq, gl2Borel_mul_row1, norm_mul]; rw [mul_left_comm]
        exact mul_right_inj'
          (norm_pos_iff.mpr (TauCeti.GL2Borel.diag_snd_val b ▸ Units.ne_zero _)).ne'
      change Set.indicator (S n) (1 : gl2PadicIntOpenSubgroup p → ℚ_[p]) ⟨b.1 * k.1, hk⟩ =
        1 * 1 * Set.indicator (S n) 1 k
      rw [one_mul, one_mul]; by_cases hkS : k ∈ S n
      · rw [Set.indicator_of_mem (hmem.mpr hkS), Set.indicator_of_mem hkS]; rfl
      · rw [Set.indicator_of_notMem (mt hmem.mp hkS), Set.indicator_of_notMem hkS]⟩
  let km : ℕ → gl2PadicIntOpenSubgroup p := fun m ↦ ⟨lowerUnipGL2 p ((p : ℚ_[p]) ^ m),
    lowerUnipGL2_mem_padicInt p <| by
      rw [norm_pow, Padic.norm_p]; exact pow_le_one₀ (inv_nonneg.mpr (Nat.cast_nonneg p))
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp.out.one_lt.le))⟩
  have hkm : ∀ n m : ℕ, km m ∈ S n ↔ m = n := fun n m ↦ by
    simp only [S, km, Set.mem_ofPred_eq, lowerUnipGL2_val, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [norm_one, mul_one, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact ⟨fun hEq ↦ by
      have := zpow_right_injective₀ (Nat.cast_pos.mpr hp.out.pos)
        (Nat.one_lt_cast.mpr hp.out.one_lt).ne' hEq; omega, fun hEq ↦ by rw [hEq]⟩
  have hli : LinearIndependent ℚ_[p] f := linearIndependent_iff'.mpr fun s c hsum i hi ↦ by
    have heval : (∑ j ∈ s, c j • f j).1 (km i) = 0 := by rw [hsum]; rfl
    rw [Submodule.coe_sum, ContinuousMap.coe_sum, Finset.sum_apply] at heval
    refine (Finset.sum_eq_single i (fun j _ hji ↦ by
      simp [f, Set.indicator_of_notMem (mt (hkm j i).mp hji.symm)])
      (fun hi' ↦ False.elim (hi' hi)) |>.trans (by
      simp [f, Set.indicator_of_mem ((hkm i i).mpr rfl)])).symm.trans heval
  intro _; have := hli.finite; exact not_finite ℕ

/-- **Sharpness 5 (non-ordinarity is independent of infinite-dimensionality, unitarity, and
admissibility)**: `contBorelParabolicInd p ℚ_[p] 1 1` is infinite-dimensional, Banach
norm-unitary, and admissible, yet fails `IsNonOrdinaryAdmissibleBanach`. -/
theorem not_isNonOrdinaryAdmissibleBanach_contBorelParabolicInd_one :
    ¬ IsNonOrdinaryAdmissibleBanach p
      (contBorelParabolicInd p ℚ_[p] 1 1 (fun _ ↦ by simp) (fun _ ↦ by simp)) :=
  fun h ↦ h.2 (isOrdinaryBanach_contBorelParabolicInd p 1 1 (fun _ ↦ by simp) (fun _ ↦ by simp))

/-- **Sharpness 6 (absolute irreducibility)**: the trivial continuous $2$-dimensional Galois rep
`1 : G_{ℚ_p} →ₜ* GL (Fin 2) ℚ_[p]` fails `IsAbsIrreducibleOnSubgroup ⊤`. -/
theorem not_isAbsIrreducible_trivialPadicGaloisRep :
    ¬ Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤
      (1 : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) ℚ_[p]).toMonoidHom := fun hirr ↦
  let v₀ : Fin 2 → ℚ_[p] := Pi.single 0 1
  hirr ℚ_[p] (Submodule.span ℚ_[p] {v₀})
    (finrank_span_singleton fun h0 ↦ by simpa [v₀] using congrFun h0 0)
    fun _ _ v hv ↦ by simpa using hv

/-- **Sharpness 7 (norm-unitarity)**: `detCharBanachRep p (ContinuousMonoidHom.id ℚ_[p]ˣ)` fails
`IsBanachNormUnitary` at `p I₂`, since `‖p² · 1‖ = p⁻² ≠ 1`. -/
theorem not_isBanachNormUnitary_detMulBanachRep :
    ¬ (detCharBanachRep p (ContinuousMonoidHom.id ℚ_[p]ˣ)).IsBanachNormUnitary := fun hunit ↦ by
  let u : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hnorm := hunit.norm_map (Units.map (Matrix.scalar (Fin 2)).toMonoidHom u) (1 : ℚ_[p])
  rw [detCharBanachRep_apply] at hnorm
  change ‖(Matrix.GeneralLinearGroup.det (Units.map (Matrix.scalar (Fin 2)).toMonoidHom u) :
    ℚ_[p]) * 1‖ = ‖(1 : ℚ_[p])‖ at hnorm
  rw [det_scalar_units, Units.val_pow_eq_pow_val, mul_one, norm_pow, norm_one] at hnorm
  change (‖(p : ℚ_[p])‖) ^ 2 = 1 at hnorm; rw [Padic.norm_p] at hnorm
  exact ((sq_lt_one_iff₀ (inv_nonneg.mpr (Nat.cast_nonneg p))).mpr
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt))).ne hnorm

/-- **Base-case witness (central character of `locAlgSteinbergEvenRep`)**: the central matrix
`z · I₂` acts on `locAlgSteinbergEvenRep p L m` by `(χ_cyc (recGeom p z)) ^ (2 * m)`. -/
theorem locAlgSteinbergEvenRep_central_apply (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    (m : ℕ) (z : ℚ_[p]ˣ) (v : locAlgSteinbergEvenCarrier p L m) :
    locAlgSteinbergEvenRep p L m (Units.map (Matrix.scalar (Fin 2)).toMonoidHom z) v =
      ((galoisCharToLocal p (padicCyclotomicChar p L) z : L) ^ (2 * m)) • v := by
  let s : GL (Fin 2) ℚ_[p] := Units.map (Matrix.scalar (Fin 2)).toMonoidHom z
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpL0 : (p : L) ≠ 0 := by
    simpa [map_natCast] using (map_ne_zero (algebraMap ℚ_[p] L)).mpr hp0
  set k : ℤ := Padic.valuation (z : ℚ_[p])
  have hy : ‖(p : ℚ_[p]) ^ (-k) * (z : ℚ_[p])‖ = 1 := by
    rw [norm_mul, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation z.ne_zero, inv_zpow,
      zpow_neg, inv_inv, mul_inv_cancel₀ (zpow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))]
  let u : ℤ_[p]ˣ := (PadicInt.isUnit_iff.mpr
    (show ‖(⟨(p : ℚ_[p]) ^ (-k) * (z : ℚ_[p]), hy.le⟩ : ℤ_[p])‖ = 1 from hy)).unit
  have hz_eq : (z : ℚ_[p]) = (p : ℚ_[p]) ^ k * (u : ℤ_[p]) := by
    change _ = (p : ℚ_[p]) ^ k * ((p : ℚ_[p]) ^ (-k) * (z : ℚ_[p]))
    rw [← mul_assoc, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul]
  have hcyc : ((galoisCharToLocal p (padicCyclotomicChar p L) z : Lˣ) : L) =
      algebraMap ℚ_[p] L ((u : ℤ_[p]) : ℚ_[p]) := by
    have hcont := (continuous_algebraMap ℚ_[p] L).comp PadicInt.isOpenEmbedding_coe.continuous
    let emb : ℤ_[p]ˣ →ₜ* Lˣ := ⟨Units.map ((algebraMap ℚ_[p] L).toMonoidHom.comp
      (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom),
      Units.continuous_iff.mpr
        ⟨hcont.comp Units.continuous_val, hcont.comp Units.continuous_coe_inv⟩⟩
    have hlift := (TopologicalAbelianization.lift_unique (padicCyclotomicChar p L)
      (emb.comp (TauCeti.abelianizedLocalCyclotomicCharacter p ℚ_[p])) fun σ ↦ Units.ext <| by
        change algebraMap ℚ_[p] L ((TauCeti.abelianizedLocalCyclotomicCharacter p ℚ_[p]
          (QuotientGroup.mk σ) : ℤ_[p]ˣ) : ℚ_[p]) = _
        rw [TauCeti.abelianizedLocalCyclotomicCharacter_mk, padicCyclotomicChar_apply]).symm
    rw [galoisCharToLocal_apply, hlift, ContinuousMonoidHom.coe_comp, Function.comp_apply,
      abelianizedLocalCyclotomicCharacter_recGeom_padic p hz_eq]; rfl
  have hst : ∀ x, Representation.gl2SmoothSteinbergRep ℚ_[p] L s x = x := fun x ↦
    Submodule.Quotient.induction_on _ x fun f ↦ by
      rw [Representation.gl2SmoothSteinbergRep_mk]; congr 1; apply Subtype.ext; funext g
      rw [Representation.coe_gl2BorelLocConstInd_apply, ← scalar_units_comm z g]
      simpa [s] using (Representation.mem_locConstParabolicIndSubmodule_iff.mp f.2).1 ⟨s,
        TauCeti.GL2Borel.mem_iff.mpr (by
          change (Matrix.scalar (Fin 2) (z : ℚ_[p])) 1 0 = 0; simp [Matrix.scalar_apply])⟩ g
  have halg : ∀ P : Representation.algWeightSubmodule L (({()} : Finset Unit) : Set Unit)
        (fun _ ↦ (2 * m : ℤ), fun _ ↦ 0),
      Representation.algWeightRep (fun _ : Unit ↦ algebraMap ℚ_[p] L) {()}
        (fun _ ↦ (2 * m : ℤ), fun _ ↦ 0) s P = (algebraMap ℚ_[p] L (z : ℚ_[p]) ^ (2 * m)) • P := by
    intro P; apply Subtype.ext; rw [Representation.algWeightRep_apply_coe]
    change (Representation.algDetChar (fun _ ↦ algebraMap ℚ_[p] L) {()} 0 s : L) •
      Representation.gl2MvPolyAlgHom (fun _ : Unit ↦ algebraMap ℚ_[p] L) s P.1 = _
    rw [Representation.algDetChar_zero, MonoidHom.one_apply, Units.val_one, one_smul]
    have hX : ∀ x : Unit × Fin 2, Representation.gl2MvPolyAlgHom (fun _ : Unit ↦ algebraMap ℚ_[p] L)
        s (MvPolynomial.X x) = MvPolynomial.C (algebraMap ℚ_[p] L (z : ℚ_[p])) * MvPolynomial.X x :=
      fun ⟨_, i⟩ ↦ by rw [Representation.gl2MvPolyAlgHom_X, ← MvPolynomial.smul_eq_C_mul]
                      fin_cases i <;> simp [s, Fin.sum_univ_two, Matrix.scalar_apply]
    rw [Submodule.coe_smul_of_tower, P.1.as_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hsum : (∑ x ∈ d.support, d x) = 2 * m := by
      have hdeg := Representation.degree_eq_of_mem_algWeightSubmodule_of_mem P.2
        (MvPolynomial.mem_support_iff.mp hd) (Finset.mem_coe.mpr (Finset.mem_singleton_self ()))
      rw [Finset.sum_subset (fun ⟨_, i⟩ _ ↦ by fin_cases i <;> simp :
          d.support ⊆ {((), 0), ((), 1)}) (fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx),
        Finset.sum_pair (by decide : (((), (0 : Fin 2)) : Unit × Fin 2) ≠ ((), 1))]
      dsimp only at hdeg; omega
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod, MvPolynomial.smul_eq_C_mul]
    simp_rw [map_pow, hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum,
      ← map_pow, mul_left_comm]
  have hscal : ((padicUnramifiedPowChar p L (-(m : ℤ)) (Matrix.GeneralLinearGroup.det s) : Lˣ) : L)
      * algebraMap ℚ_[p] L (z : ℚ_[p]) ^ (2 * m) =
        ((galoisCharToLocal p (padicCyclotomicChar p L) z : Lˣ) : L) ^ (2 * m) := by
    rw [hcyc, det_scalar_units, padicUnramifiedPowChar_apply, Units.val_pow_eq_pow_val, sq,
      Padic.valuation_mul z.ne_zero z.ne_zero, show (z : ℚ_[p]).valuation = k from rfl, hz_eq,
      map_mul, map_zpow₀, map_natCast, mul_pow, ← mul_assoc, ← zpow_natCast ((p : L) ^ k),
      ← zpow_mul, ← zpow_add₀ hpL0, show -(m : ℤ) * (k + k) + k * (2 * m : ℕ) = 0 by
        push_cast; ring, zpow_zero, one_mul]
  refine TensorProduct.inductionOn v (fun u P ↦ TensorProduct.inductionOn u (fun c x ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [TensorProduct.add_tmul, map_add, smul_add, h₁, h₂]))
    (fun _ _ h₁ h₂ ↦ by rw [map_add, smul_add, h₁, h₂])
  rw [locAlgSteinbergEvenRep_def, Representation.locallyAnalyticSteinbergRep_tmul,
    Representation.twistedSmoothSteinbergRep_tmul, hst, halg, ← hscal]
  change ((_ : L) • c ⊗ₜ[L] x) ⊗ₜ[L] (_ • P) = _
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]; congr 1; exact mul_comm _ _

/-- **Base-case witness (non-vacuity of `locAlgSteinbergEvenCarrier`)**: the locally algebraic
Steinberg carrier `locAlgSteinbergEvenCarrier p L m` is nontrivial for every `m : ℕ`. -/
theorem nontrivial_locAlgSteinbergEvenCarrier (L : Type) [NormedField L] (m : ℕ) :
    Nontrivial (locAlgSteinbergEvenCarrier p L m) := by
  let U : Set (GL (Fin 2) ℚ_[p]) :=
    {g | ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖}
  have hU : IsClopen U := ⟨isClosed_le (continuous_norm.comp
    ((continuous_id.matrix_elem 1 0).comp Units.continuous_val)) (continuous_norm.comp
    ((continuous_id.matrix_elem 1 1).comp Units.continuous_val)), isOpen_norm10_le_norm11 p⟩
  let f₀ : Representation.locConstParabolicIndSubmodule (TauCeti.GL2Borel ℚ_[p])
      TauCeti.GL2Borel.diag (1 : ℚ_[p]ˣ × ℚ_[p]ˣ →* Lˣ) :=
    ⟨Set.indicator U 1, Representation.mem_locConstParabolicIndSubmodule_iff.mpr ⟨fun b g ↦ by
      have hmem : b.1 * g ∈ U ↔ g ∈ U := by
        simp only [U, Set.mem_ofPred_eq, gl2Borel_mul_row1, norm_mul]
        exact mul_le_mul_iff_right₀
          (norm_pos_iff.mpr (TauCeti.GL2Borel.diag_snd_val b ▸ Units.ne_zero _))
      simp only [MonoidHom.one_apply, Units.val_one, one_mul]; by_cases hg : g ∈ U
      · rw [Set.indicator_of_mem (hmem.mpr hg), Set.indicator_of_mem hg]; rfl
      · rw [Set.indicator_of_notMem (mt hmem.mp hg), Set.indicator_of_notMem hg], fun s ↦ by
        by_cases h1 : (1 : L) ∈ s <;> by_cases h0 : (0 : L) ∈ s <;>
          [convert isOpen_univ; convert hU.isOpen; convert hU.isClosed.isOpen_compl;
            convert isOpen_empty] <;> (ext g; by_cases hg : g ∈ U <;> simp [hg, h1, h0])⟩⟩
  let ev : Representation.gl2SmoothSteinbergCarrier ℚ_[p] L →ₗ[L] L := Submodule.liftQ _
    { toFun f := f.1 1 - f.1 (weylLowerGL2 p 0)
      map_add' f g := by change (f.1 1 + g.1 1) - (f.1 _ + g.1 _) = _; ring
      map_smul' c f := by change c * f.1 1 - c * f.1 _ = c * _; ring } fun f hf ↦ by
      obtain ⟨c, hc⟩ := (Representation.mem_locConstParabolicConstSubmodule_iff L).mp hf
      change f.1 1 - f.1 (weylLowerGL2 p 0) = 0; rw [hc 1, hc _, sub_self]
  let d₀ : Unit × Fin 2 →₀ ℕ := Finsupp.single ((), 0) (2 * m)
  let P₀ : Representation.algWeightSubmodule L (({()} : Finset Unit) : Set Unit)
      (fun _ ↦ (2 * m : ℤ), fun _ ↦ 0) :=
    ⟨MvPolynomial.monomial d₀ 1, Representation.monomial_mem_algWeightSubmodule
      (S := (({()} : Finset Unit) : Set Unit)) (h := (fun _ ↦ (2 * m : ℤ), fun _ ↦ 0))
      (fun _ _ ↦ by simp [d₀]; omega)
      (fun _ hσ ↦ (hσ (Finset.mem_coe.mpr (Finset.mem_singleton_self ()))).elim) 1⟩
  let φ : locAlgSteinbergEvenCarrier p L m →ₗ[L] L := (LinearMap.mul' L L).comp <|
    TensorProduct.map (ev.comp (TensorProduct.lid L _).toLinearMap)
      ((MvPolynomial.lcoeff L d₀).comp (Submodule.subtype _))
  refine ⟨⟨((1 : L) ⊗ₜ[L] Submodule.Quotient.mk f₀) ⊗ₜ[L] P₀, 0, fun h0 ↦ ?_⟩⟩
  have h1 : (1 : GL (Fin 2) ℚ_[p]) ∈ U := by change ‖(0 : ℚ_[p])‖ ≤ ‖(1 : ℚ_[p])‖; simp
  have hw : weylLowerGL2 p 0 ∉ U := by simp [U]
  have hφ : φ (((1 : L) ⊗ₜ[L] Submodule.Quotient.mk f₀) ⊗ₜ[L] P₀) = 0 := by rw [h0, map_zero]
  simp [φ, ev, f₀, P₀, Set.indicator_of_mem h1, Set.indicator_of_notMem hw] at hφ

/-- **Sharpness witness (`m = 0` central character)**: at `m = 0`, `locAlgSteinbergEvenRep p L 0`
has trivial central character. -/
theorem locAlgSteinbergEvenRep_zero_central_trivial (L : Type) [NormedField L]
    [NormedAlgebra ℚ_[p] L] (z : ℚ_[p]ˣ) (v : locAlgSteinbergEvenCarrier p L 0) :
    locAlgSteinbergEvenRep p L 0 (Units.map (Matrix.scalar (Fin 2)).toMonoidHom z) v = v := by
  simpa using locAlgSteinbergEvenRep_central_apply p L 0 z v

/-- **Sharpness witness (`m = 0` collapses to smooth Steinberg)**: at `m = 0`,
`locAlgSteinbergEvenRep p L 0` is equivalent to `gl2SmoothSteinbergRep ℚ_[p] L`. -/
theorem locAlgSteinbergEvenRep_zero_equiv_smoothSteinberg (L : Type) [NormedField L]
    [NormedAlgebra ℚ_[p] L] : Nonempty
      ((locAlgSteinbergEvenRep p L 0).Equiv (Representation.gl2SmoothSteinbergRep ℚ_[p] L)) := by
  let eAlg := Representation.algWeightZeroEquiv (fun _ : Unit ↦ algebraMap ℚ_[p] L) {()}
  refine ⟨Representation.Equiv.mk ((TensorProduct.congr (TensorProduct.lid L _)
    eAlg.toLinearEquiv).trans (TensorProduct.rid L _)) fun g ↦ LinearMap.ext fun v ↦ ?_⟩
  refine TensorProduct.inductionOn v (fun u P ↦ TensorProduct.inductionOn u (fun c x ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.add_tmul, map_add, h₁, h₂]))
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  change ((TensorProduct.congr (TensorProduct.lid L _) eAlg.toLinearEquiv).trans
      (TensorProduct.rid L _)) (locAlgSteinbergEvenRep p L 0 g ((c ⊗ₜ[L] x) ⊗ₜ[L] P)) = _
  rw [locAlgSteinbergEvenRep_def, Representation.locallyAnalyticSteinbergRep_tmul,
    Representation.twistedSmoothSteinbergRep_tmul, padicUnramifiedPowChar_apply]
  simp only [Nat.cast_zero, neg_zero, zero_mul, zpow_zero, one_mul]
  change eAlg (Representation.algWeightRep (fun _ : Unit ↦ algebraMap ℚ_[p] L) {()} 0 g P) •
      (c • Representation.gl2SmoothSteinbergRep ℚ_[p] L g x) =
    Representation.gl2SmoothSteinbergRep ℚ_[p] L g (eAlg P • (c • x))
  rw [show eAlg _ = eAlg P from LinearMap.congr_fun (eAlg.isIntertwining' g) P, map_smul, map_smul]

end BaseCaseAndSharpness

end PadicLanglands
