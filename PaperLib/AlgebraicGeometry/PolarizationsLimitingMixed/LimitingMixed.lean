module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.Defs

/-!
# Pure Specialization, Twisted Lefschetz Polarizations, and Graded Semisimplicity

Pure specialization (`N = 0`) and twisted Lefschetz graded polarization / semisimplicity for
polarized limiting mixed Hodge structures (`IsPolarizedLimitingMHS`, `PolarizedLimitingMHS`).

## Main declarations

* `TauCeti.Hodge.HodgeStructureOn.IsMorphism.symm`,
  `TauCeti.Hodge.isMorphism_rationalMapToComplex_symm`,
  `TauCeti.Hodge.weightGradedRatEquivOfEqBotOfEqTop`
* `TauCeti.Hodge.IsPolarizedLimitingMHS.WQ_eq_concentratedWeightFiltration`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.toPureHodgeStructure`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isRatPolarization_of_zero`,
  `TauCeti.Hodge.IsRatPolarization.isPolarizedLimitingMHS_ofPure`,
  `TauCeti.Hodge.PolarizedLimitingMHS.ofRatPolarization`,
  `TauCeti.Hodge.isPolarizedLimitingMHS_ofPure_zero_iff`
* `TauCeti.Hodge.IsPolarizedLimitingMHS.primitiveLefschetzEquiv`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isMorphism_primitiveLefschetzEquiv`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isMorphism_primitiveLefschetzEquiv_symm`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.lefschetzForm_comp_primitiveLefschetzEquiv`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isRatPolarization_lefschetzRationalSubstructure`
* `TauCeti.Hodge.IsPolarizedLimitingMHS.lefschetzAlternatingForm`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isGradedRatPolarization_lefschetzAlternatingForm`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.lefschetzGradedEquiv`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isMorphism_lefschetzGradedEquiv`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isMorphism_lefschetzGradedEquiv_symm`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isGradedRatPolarization_sub_nat`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isGradedRatPolarizable`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.exists_finset_isAtom_sup_eq_top_gradedHodgeStructure`
-/

public section
open scoped ComplexOrder DirectSum TensorProduct

namespace TauCeti.Hodge

/-! ### 1. General inverse-morphism and graded-concentration helpers -/

section Helpers
universe u v w u' v' w'

/-- If a linear equivalence `e` between pure Hodge structures of the same weight is a morphism of
Hodge structures, then its inverse `e.symm` is also a morphism of Hodge structures. -/
theorem HodgeStructureOn.IsMorphism.symm
    {W₁ : Type u} {W₂ : Type v} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {ω₁ : Conjugation W₁} {ω₂ : Conjugation W₂} {n : ℤ}
    {hs₁ : HodgeStructureOn W₁ ω₁ n} {hs₂ : HodgeStructureOn W₂ ω₂ n}
    (e : W₁ ≃ₗ[ℂ] W₂) (he : HodgeStructureOn.IsMorphism hs₁ hs₂ e.toLinearMap) :
    HodgeStructureOn.IsMorphism hs₂ hs₁ e.symm.toLinearMap where
  commutes_conj y := e.injective <| by
    simpa only [LinearEquiv.coe_coe, e.apply_symm_apply] using (he.commutes_conj (e.symm y)).symm
  map_F_le p := by
    have hstrict := he.range_inf_F p
    rw [LinearMap.range_eq_top.2 e.surjective, top_inf_eq] at hstrict
    rintro _ ⟨y, hy, rfl⟩; rw [SetLike.mem_coe, hstrict] at hy; obtain ⟨x, hx, rfl⟩ := hy
    simpa only [LinearEquiv.coe_coe, e.symm_apply_apply, SetLike.mem_coe] using hx

section RationalEquiv
variable {V₁ℤ : Type u} {V₁ℚ : Type v} {V₁ℂ : Type w}
  {V₂ℤ : Type u'} {V₂ℚ : Type v'} {V₂ℂ : Type w'}
  [AddCommGroup V₁ℤ] [AddCommGroup V₁ℚ] [Module ℚ V₁ℚ] [AddCommGroup V₁ℂ] [Module ℂ V₁ℂ]
  [AddCommGroup V₂ℤ] [AddCommGroup V₂ℚ] [Module ℚ V₂ℚ] [AddCommGroup V₂ℂ] [Module ℂ V₂ℂ]
  {ι₁ℚ : V₁ℤ →ₗ[ℤ] V₁ℚ} {ι₁ℂ : V₁ℤ →ₗ[ℤ] V₁ℂ} {ι₂ℚ : V₂ℤ →ₗ[ℤ] V₂ℚ} {ι₂ℂ : V₂ℤ →ₗ[ℤ] V₂ℂ}

private lemma rationalMapToComplex_comp_id
    (h₁ℚ : IsBaseChange ℚ ι₁ℚ) (h₁ℂ : IsBaseChange ℂ ι₁ℂ)
    (h₂ℚ : IsBaseChange ℚ ι₂ℚ) (h₂ℂ : IsBaseChange ℂ ι₂ℂ) (e : V₁ℚ ≃ₗ[ℚ] V₂ℚ) :
    rationalMapToComplex h₂ℚ h₂ℂ h₁ℚ h₁ℂ e.symm.toLinearMap ∘ₗ
        rationalMapToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ e.toLinearMap = LinearMap.id := by
  rw [← rationalMapToComplex_comp h₁ℚ h₁ℂ h₂ℚ h₂ℂ h₁ℚ h₁ℂ e.toLinearMap e.symm.toLinearMap,
    show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id from LinearMap.ext e.symm_apply_apply,
    rationalMapToComplex_id]

private noncomputable def rationalEquivToComplex
    (h₁ℚ : IsBaseChange ℚ ι₁ℚ) (h₁ℂ : IsBaseChange ℂ ι₁ℂ)
    (h₂ℚ : IsBaseChange ℚ ι₂ℚ) (h₂ℂ : IsBaseChange ℂ ι₂ℂ) (e : V₁ℚ ≃ₗ[ℚ] V₂ℚ) : V₁ℂ ≃ₗ[ℂ] V₂ℂ :=
  LinearEquiv.ofLinearMap (rationalMapToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ e.toLinearMap)
    (rationalMapToComplex h₂ℚ h₂ℂ h₁ℚ h₁ℂ e.symm.toLinearMap)
    (rationalMapToComplex_comp_id h₂ℚ h₂ℂ h₁ℚ h₁ℂ e.symm)
    (rationalMapToComplex_comp_id h₁ℚ h₁ℂ h₂ℚ h₂ℂ e)

/-- If the complexification of a `ℚ`-linear equivalence `e` is a morphism of pure Hodge structures,
then the complexification of `e.symm` is also a morphism of pure Hodge structures. -/
theorem isMorphism_rationalMapToComplex_symm
    {h₁ℚ : IsBaseChange ℚ ι₁ℚ} {h₁ℂ : IsBaseChange ℂ ι₁ℂ}
    {h₂ℚ : IsBaseChange ℚ ι₂ℚ} {h₂ℂ : IsBaseChange ℂ ι₂ℂ}
    {n : ℤ} {hs₁ : HodgeStructure h₁ℂ n} {hs₂ : HodgeStructure h₂ℂ n} (e : V₁ℚ ≃ₗ[ℚ] V₂ℚ)
    (he : HodgeStructureOn.IsMorphism hs₁ hs₂
      (rationalMapToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ e.toLinearMap)) :
    HodgeStructureOn.IsMorphism hs₂ hs₁
      (rationalMapToComplex h₂ℚ h₂ℂ h₁ℚ h₁ℂ e.symm.toLinearMap) :=
  HodgeStructureOn.IsMorphism.symm (rationalEquivToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ e) he
end RationalEquiv

/-- Rational linear equivalence `Vℚ ≃ₗ[ℚ] weightGradedRat WQ k` across a step where `WQ (k - 1) = ⊥`
and `WQ k = ⊤`. -/
noncomputable def weightGradedRatEquivOfEqBotOfEqTop {Vℚ : Type v} [AddCommGroup Vℚ] [Module ℚ Vℚ]
    (WQ : ℤ → Submodule ℚ Vℚ) {k : ℤ} (hbot : WQ (k - 1) = ⊥) (htop : WQ k = ⊤) :
    Vℚ ≃ₗ[ℚ] weightGradedRat WQ k :=
  Submodule.topEquiv.symm.trans ((LinearEquiv.ofEq ⊤ (WQ k) htop.symm).trans
    (Submodule.quotEquivOfEqBot _ (by rw [hbot]; simp [Submodule.submoduleOf])).symm)

/-- Definitional unfolding of `weightGradedRatEquivOfEqBotOfEqTop`. -/
theorem weightGradedRatEquivOfEqBotOfEqTop_def {Vℚ : Type v} [AddCommGroup Vℚ] [Module ℚ Vℚ]
    (WQ : ℤ → Submodule ℚ Vℚ) {k : ℤ} (hbot : WQ (k - 1) = ⊥) (htop : WQ k = ⊤) :
    weightGradedRatEquivOfEqBotOfEqTop WQ hbot htop =
      Submodule.topEquiv.symm.trans ((LinearEquiv.ofEq ⊤ (WQ k) htop.symm).trans
        (Submodule.quotEquivOfEqBot _ (by rw [hbot]; simp [Submodule.submoduleOf])).symm) := by
  rw [weightGradedRatEquivOfEqBotOfEqTop]

/-- Evaluating `weightGradedRatEquivOfEqBotOfEqTop` sends `x : Vℚ` to its coset in
`weightGradedRat WQ k`. -/
@[simp] theorem weightGradedRatEquivOfEqBotOfEqTop_apply
    {Vℚ : Type v} [AddCommGroup Vℚ] [Module ℚ Vℚ]
    (WQ : ℤ → Submodule ℚ Vℚ) {k : ℤ} (hbot : WQ (k - 1) = ⊥) (htop : WQ k = ⊤) (x : Vℚ) :
    weightGradedRatEquivOfEqBotOfEqTop WQ hbot htop x =
      Submodule.Quotient.mk ⟨x, htop ▸ Submodule.mem_top⟩ := by
  simp only [weightGradedRatEquivOfEqBotOfEqTop, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEqBot_symm_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext rfl)

/-- The inverse of `weightGradedRatEquivOfEqBotOfEqTop` sends a coset `Submodule.Quotient.mk x`
back to `(x : Vℚ)`. -/
@[simp] theorem weightGradedRatEquivOfEqBotOfEqTop_symm_mk
    {Vℚ : Type v} [AddCommGroup Vℚ] [Module ℚ Vℚ]
    (WQ : ℤ → Submodule ℚ Vℚ) {k : ℤ} (hbot : WQ (k - 1) = ⊥) (htop : WQ k = ⊤) (x : WQ k) :
    (weightGradedRatEquivOfEqBotOfEqTop WQ hbot htop).symm (Submodule.Quotient.mk x) = (x : Vℚ) :=
  (weightGradedRatEquivOfEqBotOfEqTop WQ hbot htop).injective <| by
    rw [LinearEquiv.apply_symm_apply, weightGradedRatEquivOfEqBotOfEqTop_apply]

section GradedEquivBridge
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
  [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

private lemma rationalMapToComplex_weightGradedRatEquivOfEqBotOfEqTop
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (WQ : ℤ → Submodule ℚ Vℚ) (hWQ : Monotone WQ) {k : ℤ}
    (hbot : WQ (k - 1) = ⊥) (htop : WQ k = ⊤) :
    rationalMapToComplex hℚ hℂ (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (weightGradedRatEquivOfEqBotOfEqTop WQ hbot htop).toLinearMap =
      (gradedEquivOfEqBotOfEqTop hℚ hℂ WQ hWQ hbot htop).symm.toLinearMap := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨t, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective z
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c x =>
      apply (gradedEquivOfEqBotOfEqTop hℚ hℂ WQ hWQ hbot htop).injective
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
        rationalToComplexLinearEquiv_ratTensorMap_tmul, LinearEquiv.coe_coe,
        weightGradedRatEquivOfEqBotOfEqTop_apply, gradedEquivOfEqBotOfEqTop_tmul_mk]

private lemma rationalMapToComplex_weightGradedRatEquivOfEqBotOfEqTop_symm
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (WQ : ℤ → Submodule ℚ Vℚ) (hWQ : Monotone WQ) {k : ℤ}
    (hbot : WQ (k - 1) = ⊥) (htop : WQ k = ⊤) :
    rationalMapToComplex (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _) hℚ hℂ
        (weightGradedRatEquivOfEqBotOfEqTop WQ hbot htop).symm.toLinearMap =
      (gradedEquivOfEqBotOfEqTop hℚ hℂ WQ hWQ hbot htop).toLinearMap := by
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c q =>
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← rationalToComplexLinearEquiv_ratTensorMap_tmul _ c (Submodule.Quotient.mk x),
        rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
        rationalToComplexLinearEquiv_ratTensorMap_tmul, LinearEquiv.coe_coe,
        weightGradedRatEquivOfEqBotOfEqTop_symm_mk, LinearEquiv.coe_coe,
        gradedEquivOfEqBotOfEqTop_tmul_mk]
end GradedEquivBridge
end Helpers
/-! ### 2. Pure specialization when `N = 0` -/

section PureSpecialization
universe u v t
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type t}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-- When `WQ (w - 1) = ⊥` and `WQ w = ⊤`, a mixed Hodge structure induces a pure weight-`w` Hodge
structure on `Vℂ` with the same Hodge filtration `mhs.F`, transported from
`mhs.gradedHodgeStructure w` via `gradedEquivOfEqBotOfEqTop`. -/
noncomputable def MixedHodgeStructure.toPureHodgeStructureOfEqBotOfEqTop
    (mhs : MixedHodgeStructure hℚ hℂ) {w : ℤ} (hbot : mhs.WQ (w - 1) = ⊥) (htop : mhs.WQ w = ⊤) :
    HodgeStructure hℂ w where
  F := mhs.F
  F_antitone := mhs.F_antitone
  F_top := mhs.F_top
  opposed p := by
    let e := gradedEquivOfEqBotOfEqTop hℚ hℂ mhs.WQ mhs.WQ_monotone hbot htop
    have hconj (z : Vℂ) : e.symm ((latticeConjugation hℂ).toEquiv z) =
        (latticeConjugation (isBaseChange_ratTensorMap ℂ (weightGradedRat mhs.WQ w))).toEquiv
          (e.symm z) := e.injective <| by
      rw [e.apply_symm_apply, latticeConjugation_toEquiv_apply, latticeConjugation_toEquiv_apply]
      exact (congrArg (latticeConj hℂ) (e.apply_symm_apply z)).symm.trans
        (gradedEquivOfEqBotOfEqTop_latticeConj hℚ hℂ mhs.WQ mhs.WQ_monotone hbot htop
          (e.symm z)).symm
    let hs' : HodgeStructure hℂ w := (mhs.gradedHodgeStructure w).comap e.symm hconj
    have hF_eq (q : ℤ) : hs'.F q = mhs.F q := by
      rw [HodgeStructureOn.comap_F, mhs.gradedHodgeStructure_F,
        gradedF_eq_comap hℚ hℂ mhs.WQ mhs.WQ_monotone hbot htop mhs.F q, ← Submodule.comap_comp]
      rw [show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id from
        LinearMap.ext e.apply_symm_apply, Submodule.comap_id]
    simpa only [hF_eq] using hs'.opposed p

/-- The Hodge filtration of `mhs.toPureHodgeStructureOfEqBotOfEqTop hbot htop` equals `mhs.F`. -/
@[simp] theorem MixedHodgeStructure.toPureHodgeStructureOfEqBotOfEqTop_F
    (mhs : MixedHodgeStructure hℚ hℂ) {w : ℤ} (hbot : mhs.WQ (w - 1) = ⊥) (htop : mhs.WQ w = ⊤) :
    (mhs.toPureHodgeStructureOfEqBotOfEqTop hbot htop).F = mhs.F := by
  rw [toPureHodgeStructureOfEqBotOfEqTop]

namespace IsPolarizedLimitingMHS
variable {w : ℤ} {mhs : MixedHodgeStructure hℚ hℂ} {Q : LinearMap.BilinForm ℚ Vℚ}

/-- When `N = 0`, the weight filtration of a polarized limiting mixed Hodge structure of weight `w`
is concentrated in degree `w`: `mhs.WQ = concentratedWeightFiltration Vℚ w`. -/
theorem WQ_eq_concentratedWeightFiltration (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q 0) :
    mhs.WQ = concentratedWeightFiltration Vℚ w := by
  rw [hL.WQ_eq, monodromyWeightFiltration_zero_rat]

/-- When `N = 0`, the `(w - 1)`-st rational weight filtration step `mhs.WQ (w - 1)` vanishes. -/
theorem WQ_sub_one_eq_bot_of_zero (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q 0) :
    mhs.WQ (w - 1) = ⊥ := by
  rw [hL.WQ_eq_concentratedWeightFiltration, concentratedWeightFiltration_of_lt (by omega)]

/-- When `N = 0`, the `w`-th rational weight filtration step `mhs.WQ w` is all of `Vℚ`. -/
theorem WQ_eq_top_of_zero (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q 0) :
    mhs.WQ w = ⊤ := by
  rw [hL.WQ_eq_concentratedWeightFiltration, concentratedWeightFiltration_of_le le_rfl]

/-- The pure weight-`w` Hodge structure on `Vℂ` canonically induced by a polarized limiting mixed
Hodge structure with zero monodromy (`N = 0`), having Hodge filtration `mhs.F`. -/
noncomputable def toPureHodgeStructure (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q 0) :
    HodgeStructure hℂ w :=
  mhs.toPureHodgeStructureOfEqBotOfEqTop hL.WQ_sub_one_eq_bot_of_zero hL.WQ_eq_top_of_zero

/-- Definitional unfolding of `IsPolarizedLimitingMHS.toPureHodgeStructure`. -/
theorem toPureHodgeStructure_def (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q 0) :
    hL.toPureHodgeStructure =
      mhs.toPureHodgeStructureOfEqBotOfEqTop hL.WQ_sub_one_eq_bot_of_zero hL.WQ_eq_top_of_zero := by
  rw [toPureHodgeStructure]

/-- The Hodge filtration of `hL.toPureHodgeStructure` coincides with `mhs.F`. -/
@[simp] theorem toPureHodgeStructure_F (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q 0) :
    hL.toPureHodgeStructure.F = mhs.F := by
  rw [toPureHodgeStructure_def, MixedHodgeStructure.toPureHodgeStructureOfEqBotOfEqTop_F]

/-- Recovering `mhs` as `MixedHodgeStructure.ofPure` of `hL.toPureHodgeStructure` when `N = 0`. -/
theorem ofPure_toPureHodgeStructure (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q 0) :
    MixedHodgeStructure.ofPure hℚ hℂ hL.toPureHodgeStructure = mhs := by
  ext <;> simp [hL.WQ_eq_concentratedWeightFiltration]

/-- When `N = 0`, the primitive subspace `P_w(0, W)` at central weight `w` is all of `Gr^W_w Vℚ`. -/
theorem primitiveRationalSubstructure_zero_WQ (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q 0) :
    let hW_N : ∀ k, (mhs.WQ k).map (0 : Module.End ℚ Vℚ) ≤ mhs.WQ (k - 2) :=
      hL.WQ_eq ▸ (0 : Module.End ℚ Vℚ).map_monodromyWeightFiltration_le w
    (mhs.primitiveRationalSubstructure 0 hW_N hL.map_F_le w 0).WQ = ⊤ := by
  intro hW_N; rw [MixedHodgeStructure.primitiveRationalSubstructure_WQ, eq_top_iff]
  intro u _; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [Module.End.mk_mem_primitiveGradedPos_iff, zero_pow (Nat.succ_ne_zero 0), LinearMap.zero_apply]
  exact zero_mem _

/-- **Pure specialization forward direction**: when `N = 0`, `Q` is a rational polarization of the
induced pure weight-`w` Hodge structure `hL.toPureHodgeStructure`. -/
theorem isRatPolarization_of_zero (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q 0) :
    IsRatPolarization hℚ hℂ hL.toPureHodgeStructure Q := by
  let hW_N : ∀ k, (mhs.WQ k).map (0 : Module.End ℚ Vℚ) ≤ mhs.WQ (k - 2) :=
    hL.WQ_eq ▸ (0 : Module.End ℚ Vℚ).map_monodromyWeightFiltration_le w
  let hOrth : Q.IsWeightOrthogonal mhs.WQ w :=
    hL.WQ_eq ▸ hL.infinitesimal_isometry.isWeightOrthogonal_monodromyWeightFiltration w
  let P := mhs.primitiveRationalSubstructure 0 hW_N hL.map_F_le w 0
  have hbot0 : mhs.WQ (w + ((0 : ℕ) : ℤ) - 1) = ⊥ := by simpa using hL.WQ_sub_one_eq_bot_of_zero
  have htop0 : mhs.WQ (w + ((0 : ℕ) : ℤ)) = ⊤ := by simpa using hL.WQ_eq_top_of_zero
  let π := weightGradedRatEquivOfEqBotOfEqTop mhs.WQ hbot0 htop0
  let f : Vℚ →ₗ[ℚ] P.WQ := LinearMap.codRestrict P.WQ π.toLinearMap
    fun _ ↦ hL.primitiveRationalSubstructure_zero_WQ ▸ Submodule.mem_top
  have hf_comp : P.WQ.subtype ∘ₗ f = π.toLinearMap := LinearMap.ext fun _ ↦ rfl
  have hf_inj : Function.Injective f := Function.Injective.of_comp (f := P.WQ.subtype)
    (by rw [← LinearMap.coe_comp, hf_comp]; exact π.injective)
  have hπ_mor : HodgeStructureOn.IsMorphism
      (hL.toPureHodgeStructure.tateTwistOfEq 0 (w + ((0 : ℕ) : ℤ)) (by omega))
      (mhs.gradedHodgeStructure (w + ((0 : ℕ) : ℤ)))
      (rationalMapToComplex hℚ hℂ (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        π.toLinearMap) := by
    rw [rationalMapToComplex_weightGradedRatEquivOfEqBotOfEqTop hℚ hℂ mhs.WQ mhs.WQ_monotone
      hbot0 htop0]
    let e := gradedEquivOfEqBotOfEqTop hℚ hℂ mhs.WQ mhs.WQ_monotone hbot0 htop0
    refine ⟨fun z ↦ e.injective ?_, fun p ↦ ?_⟩
    · rw [LinearEquiv.coe_coe, e.apply_symm_apply, latticeConjugation_toEquiv_apply,
        latticeConjugation_toEquiv_apply]
      exact (congrArg (latticeConj hℂ) (e.apply_symm_apply z)).symm.trans
        (gradedEquivOfEqBotOfEqTop_latticeConj hℚ hℂ mhs.WQ mhs.WQ_monotone hbot0 htop0
          (e.symm z)).symm
    · rintro _ ⟨z, hz, rfl⟩
      rw [HodgeStructureOn.tateTwistOfEq_F, add_zero, hL.toPureHodgeStructure_F] at hz
      rw [mhs.gradedHodgeStructure_F,
        gradedF_eq_comap hℚ hℂ mhs.WQ mhs.WQ_monotone hbot0 htop0 mhs.F p,
        Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.apply_symm_apply]
      exact hz
  have hf_mor : HodgeStructureOn.IsMorphism
      (hL.toPureHodgeStructure.tateTwistOfEq 0 (w + ((0 : ℕ) : ℤ)) (by omega)) P.hodgeStructure
      (rationalMapToComplex hℚ hℂ
        (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ)
        (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) P.WQ) f) := by
    let hPQ := isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ
    let hPC := isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
      (isBaseChange_ratTensorMap ℂ _) P.WQ
    let subℂ := rationalToComplexSubmodule (isBaseChange_ratId _)
      (isBaseChange_ratTensorMap ℂ _) P.WQ
    have hcompℂ : subℂ.subtype ∘ₗ rationalMapToComplex hℚ hℂ hPQ hPC f =
        rationalMapToComplex hℚ hℂ (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
          π.toLinearMap := by
      rw [← rationalMapToComplex_subtype (isBaseChange_ratId _)
        (isBaseChange_ratTensorMap ℂ _) P.WQ,
        ← rationalMapToComplex_comp hℚ hℂ hPQ hPC (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) f P.WQ.subtype, hf_comp]
    refine ⟨fun _ ↦ ?_, fun p ↦ ?_⟩
    · simp only [latticeConjugation_toEquiv_apply, rationalMapToComplex_commutes_conj]
    · rintro _ ⟨z, hz, rfl⟩
      rw [P.hodgeStructure_F, Submodule.mem_comap]
      change (subℂ.subtype ∘ₗ rationalMapToComplex hℚ hℂ _ _ f) z ∈ _
      rw [hcompℂ]; exact hπ_mor.map_F_le p ⟨z, hz, rfl⟩
  have hQ_eq : ((Q.gradedWeilForm 0 mhs.WQ hW_N hOrth 0).restrict P.WQ).comp f f = Q := by
    ext x y; change Q.gradedWeilForm 0 mhs.WQ hW_N hOrth 0 (π x) (π y) = Q x y
    rw [weightGradedRatEquivOfEqBotOfEqTop_apply, weightGradedRatEquivOfEqBotOfEqTop_apply,
      LinearMap.BilinForm.gradedWeilForm_mk_mk, pow_zero, Module.End.one_eq_id, LinearMap.id_apply]
  have hpol0 := (hL.primitive_ratPolarization 0).comp hf_inj hf_mor
  rw [hQ_eq] at hpol0; exact hpol0.of_F_eq_F_add 0 (by omega) fun p ↦ by simp

end IsPolarizedLimitingMHS

/-- **Pure specialization converse**: every pure weight-`w` Hodge structure `hs` rationally
polarized by `Q` yields a polarized limiting mixed Hodge structure
`MixedHodgeStructure.ofPure hℚ hℂ hs` of central weight `w` with `N = 0`. -/
theorem IsRatPolarization.isPolarizedLimitingMHS_ofPure {w : ℤ} {hs : HodgeStructure hℂ w}
    {Q : LinearMap.BilinForm ℚ Vℚ} (hQ : IsRatPolarization hℚ hℂ hs Q) :
    IsPolarizedLimitingMHS hℚ hℂ w (MixedHodgeStructure.ofPure hℚ hℂ hs) Q 0 where
  isNilpotent_N := IsNilpotent.zero
  WQ_eq := by rw [MixedHodgeStructure.ofPure_WQ, monodromyWeightFiltration_zero_rat]
  map_F_le _ := by rw [rationalMapToComplex_zero, Submodule.map_zero]; exact bot_le
  symm_weight := hQ.symm_weight
  nondegenerate := hQ.nondegenerate
  infinitesimal_isometry := LinearMap.BilinForm.IsInfinitesimalIsometry.zero Q
  orthogonal_F p x hx y hy := by
    rw [MixedHodgeStructure.ofPure_F] at hx hy; exact hQ.orthogonal p x hx y hy
  primitive_ratPolarization r := by
    let mhs := MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs
    have hmhsF : mhs.F = hs.F := MixedHodgeStructure.ofPure_F hℚ hℂ hs
    have hWQ : mhs.WQ = (0 : Module.End ℚ Vℚ).monodromyWeightFiltration w := by
      rw [MixedHodgeStructure.ofPure_WQ, monodromyWeightFiltration_zero_rat]
    let hW_N : ∀ k, (mhs.WQ k).map (0 : Module.End ℚ Vℚ) ≤ mhs.WQ (k - 2) :=
      hWQ ▸ (0 : Module.End ℚ Vℚ).map_monodromyWeightFiltration_le w
    let hF0 : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ (0 : Module.End ℚ Vℚ)) ≤
        mhs.F (p - 1) := fun _ ↦ by rw [rationalMapToComplex_zero, Submodule.map_zero]; exact bot_le
    let hOrth : Q.IsWeightOrthogonal mhs.WQ w :=
      hWQ ▸ (LinearMap.BilinForm.IsInfinitesimalIsometry.zero Q
        |>.isWeightOrthogonal_monodromyWeightFiltration w)
    let P := mhs.primitiveRationalSubstructure 0 hW_N hF0 w r
    rcases r with _ | r
    · have hbot0 : mhs.WQ (w + ((0 : ℕ) : ℤ) - 1) = ⊥ := by simp [mhs]
      have htop0 : mhs.WQ (w + ((0 : ℕ) : ℤ)) = ⊤ := by simp [mhs]
      let π := weightGradedRatEquivOfEqBotOfEqTop mhs.WQ hbot0 htop0
      have hπ_symm_mor : HodgeStructureOn.IsMorphism
          (mhs.gradedHodgeStructure (w + ((0 : ℕ) : ℤ)))
          (hs.tateTwistOfEq 0 (w + ((0 : ℕ) : ℤ)) (by omega))
          (rationalMapToComplex (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _) hℚ hℂ
            π.symm.toLinearMap) := by
        rw [rationalMapToComplex_weightGradedRatEquivOfEqBotOfEqTop_symm hℚ hℂ mhs.WQ
          mhs.WQ_monotone hbot0 htop0]
        refine ⟨fun t ↦ ?_, fun p ↦ ?_⟩
        · simpa only [latticeConjugation_toEquiv_apply, LinearEquiv.coe_coe] using
            gradedEquivOfEqBotOfEqTop_latticeConj hℚ hℂ mhs.WQ mhs.WQ_monotone hbot0 htop0 t
        · rw [mhs.gradedHodgeStructure_F, HodgeStructureOn.tateTwistOfEq_F, add_zero, hmhsF,
            gradedF_eq_comap hℚ hℂ mhs.WQ mhs.WQ_monotone hbot0 htop0 hs.F p]
          exact Submodule.map_comap_le _ _
      have hQ0_eq : Q.comp π.symm.toLinearMap π.symm.toLinearMap =
          Q.gradedWeilForm 0 mhs.WQ hW_N hOrth 0 := LinearMap.BilinForm.ext fun u v ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe,
          weightGradedRatEquivOfEqBotOfEqTop_symm_mk, weightGradedRatEquivOfEqBotOfEqTop_symm_mk,
          LinearMap.BilinForm.gradedWeilForm_mk_mk, pow_zero, Module.End.one_eq_id,
          LinearMap.id_apply]
      have hQ_grad : IsGradedRatPolarization (mhs.gradedHodgeStructure (w + ((0 : ℕ) : ℤ)))
          (Q.gradedWeilForm 0 mhs.WQ hW_N hOrth 0) := by
        rw [← hQ0_eq]
        exact (hQ.tateTwistOfEq 0 (w + ((0 : ℕ) : ℤ)) (by omega)).comp π.symm.injective hπ_symm_mor
      exact hQ_grad.restrictSubstructure P
    · have hsub : Subsingleton (weightGradedRat mhs.WQ (w + ↑(r + 1))) := by
        refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.2 ?_)
        rw [MixedHodgeStructure.ofPure_WQ]
        exact concentratedWeightFiltration_le_pred (by push_cast; omega)
      have hsubQ : Subsingleton P.WQ := inferInstance
      have hsubC : Subsingleton (rationalToComplexSubmodule (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) P.WQ) := by
        have hbot_sub : rationalToComplexSubmodule (isBaseChange_ratId _)
            (isBaseChange_ratTensorMap ℂ _) P.WQ = ⊥ := by
          rw [rationalToComplexSubmodule_eq_bot_iff, eq_bot_iff]
          intro u _; rw [hsub.elim u 0]; exact zero_mem _
        rw [hbot_sub]; infer_instance
      exact {
        symm_weight := fun x _ ↦ by have hx0 : x = 0 := hsubQ.elim x 0; simp [hx0]
        nondegenerate := ⟨fun x _ ↦ hsubQ.elim x 0, fun y _ ↦ hsubQ.elim y 0⟩
        orthogonal := fun _ x _ _ _ ↦ by rw [hsubC.elim x 0, map_zero, LinearMap.zero_apply]
        positive := fun _ x _ hx0 ↦ absurd (hsubC.elim x 0) hx0 }

/-- **Pure specialization equivalence**: a pure weight-`w` Hodge structure `hs` viewed as a mixed
Hodge structure via `MixedHodgeStructure.ofPure` forms a polarized limiting mixed Hodge structure
with `Q` and `N = 0` if and only if `Q` rationally polarizes `hs`. -/
@[simp, grind =]
theorem isPolarizedLimitingMHS_ofPure_zero_iff {w : ℤ} {hs : HodgeStructure hℂ w}
    {Q : LinearMap.BilinForm ℚ Vℚ} :
    IsPolarizedLimitingMHS hℚ hℂ w (MixedHodgeStructure.ofPure hℚ hℂ hs) Q 0 ↔
      IsRatPolarization hℚ hℂ hs Q := by
  refine ⟨fun hL ↦ ?_, fun hQ ↦ hQ.isPolarizedLimitingMHS_ofPure⟩
  have hpol := hL.isRatPolarization_of_zero
  have hhs : hL.toPureHodgeStructure = hs := HodgeStructureOn.ext (by simp)
  rwa [hhs] at hpol

namespace PolarizedLimitingMHS

/-- Bundled pure weight-`w` Hodge structure of `L : PolarizedLimitingMHS` when `L.N = 0`. -/
noncomputable def toPureHodgeStructure {w : ℤ} (L : PolarizedLimitingMHS hℚ hℂ w) (hN : L.N = 0) :
    HodgeStructure hℂ w :=
  (hN ▸ L.isPolarizedLimitingMHS : IsPolarizedLimitingMHS hℚ hℂ w L.mhs L.Q 0).toPureHodgeStructure

/-- The Hodge filtration of `L.toPureHodgeStructure hN` coincides with `L.mhs.F`. -/
@[simp] theorem toPureHodgeStructure_F {w : ℤ} (L : PolarizedLimitingMHS hℚ hℂ w) (hN : L.N = 0) :
    (L.toPureHodgeStructure hN).F = L.mhs.F := by
  rw [toPureHodgeStructure, IsPolarizedLimitingMHS.toPureHodgeStructure_F]

/-- Bundled rational polarization of `L.toPureHodgeStructure hN` when `L.N = 0`. -/
theorem isRatPolarization_of_N_eq_zero {w : ℤ} (L : PolarizedLimitingMHS hℚ hℂ w) (hN : L.N = 0) :
    IsRatPolarization hℚ hℂ (L.toPureHodgeStructure hN) L.Q := by
  rcases L with ⟨mhs, Q, N, hL⟩; dsimp only at hN; subst hN
  rw [show ({ mhs := mhs, Q := Q, N := 0, isPolarizedLimitingMHS := hL } :
      PolarizedLimitingMHS hℚ hℂ w).toPureHodgeStructure rfl = hL.toPureHodgeStructure by
    rw [toPureHodgeStructure]]
  exact hL.isRatPolarization_of_zero

/-- Bundled construction of a `PolarizedLimitingMHS` with `N = 0` from a pure weight-`w` Hodge
structure `hs` and a rational polarization `hQ : IsRatPolarization hℚ hℂ hs Q`. -/
noncomputable def ofRatPolarization {w : ℤ} (hs : HodgeStructure hℂ w)
    (Q : LinearMap.BilinForm ℚ Vℚ) (hQ : IsRatPolarization hℚ hℂ hs Q) :
    PolarizedLimitingMHS hℚ hℂ w where
  mhs := MixedHodgeStructure.ofPure hℚ hℂ hs
  Q := Q
  N := 0
  isPolarizedLimitingMHS := hQ.isPolarizedLimitingMHS_ofPure

/-- The underlying mixed Hodge structure of `ofRatPolarization hs Q hQ` is
`MixedHodgeStructure.ofPure hℚ hℂ hs`. -/
@[simp] theorem ofRatPolarization_mhs {w : ℤ} (hs : HodgeStructure hℂ w)
    (Q : LinearMap.BilinForm ℚ Vℚ) (hQ : IsRatPolarization hℚ hℂ hs Q) :
    (ofRatPolarization hs Q hQ).mhs = MixedHodgeStructure.ofPure hℚ hℂ hs := by
  rw [ofRatPolarization]

/-- The rational bilinear form of `ofRatPolarization hs Q hQ` is `Q`. -/
@[simp] theorem ofRatPolarization_Q {w : ℤ} (hs : HodgeStructure hℂ w)
    (Q : LinearMap.BilinForm ℚ Vℚ) (hQ : IsRatPolarization hℚ hℂ hs Q) :
    (ofRatPolarization hs Q hQ).Q = Q := by rw [ofRatPolarization]

/-- The monodromy logarithm of `ofRatPolarization hs Q hQ` is `0`. -/
@[simp] theorem ofRatPolarization_N {w : ℤ} (hs : HodgeStructure hℂ w)
    (Q : LinearMap.BilinForm ℚ Vℚ) (hQ : IsRatPolarization hℚ hℂ hs Q) :
    (ofRatPolarization hs Q hQ).N = 0 := by rw [ofRatPolarization]

end PolarizedLimitingMHS
end PureSpecialization

/-! ### 3. Twisted Lefschetz polarization & graded semisimplicity -/

section LefschetzGradedPolarization
universe u v t
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type t}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

namespace IsPolarizedLimitingMHS
variable {w : ℤ} {mhs : MixedHodgeStructure hℚ hℂ} {Q : LinearMap.BilinForm ℚ Vℚ}
variable {N : Module.End ℚ Vℚ}

/-- `N` shifts `mhs.WQ` downward by `2`: `(mhs.WQ k).map N ≤ mhs.WQ (k - 2)`. -/
theorem map_WQ_le (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (k : ℤ) :
    (mhs.WQ k).map N ≤ mhs.WQ (k - 2) :=
  hL.WQ_eq ▸ N.map_monodromyWeightFiltration_le w k

/-- `Q` is weight-orthogonal of central weight `w` with respect to `mhs.WQ`. -/
theorem isWeightOrthogonal (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) :
    Q.IsWeightOrthogonal mhs.WQ w :=
  hL.WQ_eq ▸ hL.infinitesimal_isometry.isWeightOrthogonal_monodromyWeightFiltration w

/-- The monodromy-twisted graded Weil form `Q_r` on `weightGradedRat mhs.WQ (w + r)`. -/
def gradedWeilForm (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    LinearMap.BilinForm ℚ (weightGradedRat mhs.WQ (w + r)) :=
  Q.gradedWeilForm N mhs.WQ hL.map_WQ_le hL.isWeightOrthogonal r

/-- Definitional unfolding of `IsPolarizedLimitingMHS.gradedWeilForm`. -/
theorem gradedWeilForm_def (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    hL.gradedWeilForm r = Q.gradedWeilForm N mhs.WQ hL.map_WQ_le hL.isWeightOrthogonal r := by
  rw [gradedWeilForm]

/-- On cosets of `x, y : mhs.WQ (w + r)`, `hL.gradedWeilForm r` evaluates to `Q x ((N ^ r) y)`. -/
@[simp, grind =] theorem gradedWeilForm_mk_mk (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (r : ℕ) (x y : mhs.WQ (w + r)) :
    hL.gradedWeilForm r (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = Q x ((N ^ r) y) := by
  rw [gradedWeilForm_def, LinearMap.BilinForm.gradedWeilForm_mk_mk]

/-- Primitive rational Hodge substructure `P_{w + r}(N, W)` inside `Gr^W_{w + r} V`. -/
noncomputable abbrev primitiveSubstructure (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    RationalHodgeSubstructure (isBaseChange_ratId _) (mhs.gradedHodgeStructure (w + r)) :=
  mhs.primitiveRationalSubstructure N hL.map_WQ_le hL.map_F_le w r

/-- `j`-th Lefschetz rational Hodge substructure `N^j(P_{w + r + 2j}(N, W))` in `Gr^W_{w + r} V`. -/
noncomputable abbrev lefschetzSubstructure (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (r j : ℕ) :
    RationalHodgeSubstructure (isBaseChange_ratId _) (mhs.gradedHodgeStructure (w + r)) :=
  mhs.lefschetzRationalSubstructure N hL.map_WQ_le hL.map_F_le w r j

/-- `mhs.WQ` satisfies `LinearMap.IsMonodromyWeightFiltration N w`. -/
theorem isMonodromyWeightFiltration (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) :
    LinearMap.IsMonodromyWeightFiltration N w mhs.WQ :=
  hL.WQ_eq ▸ Module.End.isMonodromyWeightFiltration_monodromyWeightFiltration hL.isNilpotent_N w

/-- **Twisted Lefschetz linear equivalence**
`Φ_{r,j} : P_{w + r + 2j}(N, W) ≃ₗ[ℚ] N^j(P_{w + r + 2j}(N, W))` induced by
`Gr^W_{w + r + 2j}(N ^ j)`. -/
noncomputable def primitiveLefschetzEquiv (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (r j : ℕ) :
    (mhs.primitiveRationalSubstructure N hL.map_WQ_le hL.map_F_le w (r + 2 * j)).WQ ≃ₗ[ℚ]
      (mhs.lefschetzRationalSubstructure N hL.map_WQ_le hL.map_F_le w r j).WQ :=
  (LinearEquiv.ofEq _ _
      (mhs.primitiveRationalSubstructure_WQ N hL.map_WQ_le hL.map_F_le w (r + 2 * j))).trans
    ((hL.isMonodromyWeightFiltration.primitiveGradedPosEquivLefschetzSummandPos r j).trans
      (LinearEquiv.ofEq _ _
        (mhs.lefschetzRationalSubstructure_WQ N hL.map_WQ_le hL.map_F_le w r j).symm))

/-- Definitional unfolding of `IsPolarizedLimitingMHS.primitiveLefschetzEquiv`. -/
theorem primitiveLefschetzEquiv_def (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r j : ℕ) :
    hL.primitiveLefschetzEquiv r j =
      (LinearEquiv.ofEq _ _
          (mhs.primitiveRationalSubstructure_WQ N hL.map_WQ_le hL.map_F_le w (r + 2 * j))).trans
        ((hL.isMonodromyWeightFiltration.primitiveGradedPosEquivLefschetzSummandPos r j).trans
          (LinearEquiv.ofEq _ _
            (mhs.lefschetzRationalSubstructure_WQ N hL.map_WQ_le hL.map_F_le w r j).symm)) := by
  rw [primitiveLefschetzEquiv]

/-- Coerced into `weightGradedRat mhs.WQ (w + r)`, `hL.primitiveLefschetzEquiv r j u` agrees with
the graded shift map `Module.End.weightFiltrationGradedMap N mhs.WQ j (w + (r + 2 * j)) (w + r)`. -/
theorem coe_primitiveLefschetzEquiv_apply (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (r j : ℕ)
    (u : (mhs.primitiveRationalSubstructure N hL.map_WQ_le hL.map_F_le w (r + 2 * j)).WQ) :
    ((hL.primitiveLefschetzEquiv r j u : weightGradedRat mhs.WQ (w + r))) =
      Module.End.weightFiltrationGradedMap N mhs.WQ j (w + ↑(r + 2 * j)) (w + r)
        (Module.End.map_pow_le_of_map_sub_two_le hL.map_WQ_le j (by push_cast; omega))
        (Module.End.map_pow_le_of_map_sub_two_le hL.map_WQ_le j (by push_cast; omega)) u := by
  rw [primitiveLefschetzEquiv_def, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply,
    LinearMap.IsMonodromyWeightFiltration.coe_primitiveGradedPosEquivLefschetzSummandPos_apply,
    LinearEquiv.coe_ofEq_apply]

/-- **Forward Hodge morphism property of `Φ_{r,j}`**: `primitiveLefschetzEquiv` induces a morphism
of pure weight-`(w + r)` Hodge structures `P_{w + r + 2j}(N, W)(j) → N^j(P_{w + r + 2j}(N, W))`. -/
theorem isMorphism_primitiveLefschetzEquiv (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (r j : ℕ) :
    let P := hL.primitiveSubstructure (r + 2 * j)
    let L_sub := hL.lefschetzSubstructure r j
    HodgeStructureOn.IsMorphism
      (P.hodgeStructure.tateTwistOfEq (j : ℤ) (w + r) (by push_cast; omega)) L_sub.hodgeStructure
      (rationalMapToComplex
        (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ)
        (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) P.WQ)
        (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) L_sub.WQ)
        (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) L_sub.WQ)
        (hL.primitiveLefschetzEquiv r j).toLinearMap) := by
  intro P L_sub
  let φ := Module.End.weightFiltrationGradedMap N mhs.WQ j (w + ↑(r + 2 * j)) (w + r)
    (Module.End.map_pow_le_of_map_sub_two_le hL.map_WQ_le j (by push_cast; omega))
    (Module.End.map_pow_le_of_map_sub_two_le hL.map_WQ_le j (by push_cast; omega))
  have hcomp_rat : L_sub.WQ.subtype ∘ₗ (hL.primitiveLefschetzEquiv r j).toLinearMap =
      φ ∘ₗ P.WQ.subtype := LinearMap.ext fun u ↦ hL.coe_primitiveLefschetzEquiv_apply r j u
  let hPQ := isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ
  let hPC := isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
    (isBaseChange_ratTensorMap ℂ _) P.WQ
  let hLQ := isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) L_sub.WQ
  let hLC := isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
    (isBaseChange_ratTensorMap ℂ _) L_sub.WQ
  let Lℂ := rationalToComplexSubmodule (isBaseChange_ratId _)
    (isBaseChange_ratTensorMap ℂ _) L_sub.WQ
  have hcomp_C : Lℂ.subtype ∘ₗ rationalMapToComplex hPQ hPC hLQ hLC
        (hL.primitiveLefschetzEquiv r j).toLinearMap =
      rationalMapToComplex (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _) φ ∘ₗ
        (rationalToComplexSubmodule (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) P.WQ).subtype := by
    rw [← rationalMapToComplex_subtype (isBaseChange_ratId _)
      (isBaseChange_ratTensorMap ℂ _) L_sub.WQ,
      ← rationalMapToComplex_comp hPQ hPC hLQ hLC (isBaseChange_ratId _)
        (isBaseChange_ratTensorMap ℂ _) (hL.primitiveLefschetzEquiv r j).toLinearMap
        L_sub.WQ.subtype,
      hcomp_rat,
      rationalMapToComplex_comp hPQ hPC (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _) P.WQ.subtype φ,
      rationalMapToComplex_subtype (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _) P.WQ]
  have hφ_sub : HodgeStructureOn.IsMorphism
      (P.hodgeStructure.tateTwistOfEq (j : ℤ) (w + r) (by push_cast; omega))
      (mhs.gradedHodgeStructure (w + r))
      (rationalMapToComplex (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _) φ ∘ₗ
        (rationalToComplexSubmodule (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) P.WQ).subtype) :=
    (mhs.isMorphism_weightFiltrationGradedMap_sourceTwist N hL.map_F_le j
      (k := w + ↑(r + 2 * j)) (l := w + r) (by push_cast; omega) _ _).comp
      { commutes_conj := fun x ↦ P.isMorphism_subtype.commutes_conj x
        map_F_le := fun p ↦ by
          simp only [HodgeStructureOn.tateTwistOfEq_F]
          exact P.isMorphism_subtype.map_F_le (p + j) }
  refine ⟨fun _ ↦ ?_, fun p ↦ ?_⟩
  · simp only [latticeConjugation_toEquiv_apply, rationalMapToComplex_commutes_conj]
  · rintro _ ⟨z, hz, rfl⟩; rw [L_sub.hodgeStructure_F, Submodule.mem_comap]
    change (Lℂ.subtype ∘ₗ rationalMapToComplex _ _ _ _ (hL.primitiveLefschetzEquiv r j).toLinearMap)
      z ∈ _
    rw [hcomp_C]; exact hφ_sub.map_F_le p ⟨z, hz, rfl⟩

/-- **Inverse Hodge morphism property of `Φ_{r,j}.symm`**: by strictness
(`HodgeStructureOn.IsMorphism.range_inf_F`), `(hL.primitiveLefschetzEquiv r j).symm` induces a
pure weight-`(w + r)` Hodge morphism `N^j(P_{w + r + 2j}(N, W)) → P_{w + r + 2j}(N, W)(j)`. -/
theorem isMorphism_primitiveLefschetzEquiv_symm (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (r j : ℕ) :
    let P := hL.primitiveSubstructure (r + 2 * j)
    let L_sub := hL.lefschetzSubstructure r j
    HodgeStructureOn.IsMorphism L_sub.hodgeStructure
      (P.hodgeStructure.tateTwistOfEq (j : ℤ) (w + r) (by push_cast; omega))
      (rationalMapToComplex
        (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) L_sub.WQ)
        (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) L_sub.WQ)
        (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ)
        (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) P.WQ)
        (hL.primitiveLefschetzEquiv r j).symm.toLinearMap) :=
  isMorphism_rationalMapToComplex_symm (hL.primitiveLefschetzEquiv r j)
    (hL.isMorphism_primitiveLefschetzEquiv r j)

/-- **Pullback of `(-1)^j Q_r` along `Φ_{r,j}`**: pulling `((-1 : ℚ) ^ j • Q_r).restrict L_sub.WQ`
back along `hL.primitiveLefschetzEquiv r j` recovers `Q_{r + 2 * j}.restrict P.WQ`. -/
theorem lefschetzForm_comp_primitiveLefschetzEquiv (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (r j : ℕ) :
    let P := mhs.primitiveRationalSubstructure N hL.map_WQ_le hL.map_F_le w (r + 2 * j)
    let L_sub := mhs.lefschetzRationalSubstructure N hL.map_WQ_le hL.map_F_le w r j
    (((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict L_sub.WQ).comp
        (hL.primitiveLefschetzEquiv r j).toLinearMap
        (hL.primitiveLefschetzEquiv r j).toLinearMap =
      (hL.gradedWeilForm (r + 2 * j)).restrict P.WQ := by
  intro P L_sub; refine LinearMap.BilinForm.ext fun a b ↦ ?_
  rw [LinearMap.BilinForm.comp_apply, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, LinearEquiv.coe_coe,
    hL.coe_primitiveLefschetzEquiv_apply r j a, hL.coe_primitiveLefschetzEquiv_apply r j b,
    hL.gradedWeilForm_def, hL.gradedWeilForm_def]
  have hmap_eq : ∀ u : weightGradedRat mhs.WQ (w + ↑(r + 2 * j)),
      Module.End.weightFiltrationGradedMap N mhs.WQ j (w + ↑(r + 2 * j)) (w + r)
        (Module.End.map_pow_le_of_map_sub_two_le hL.map_WQ_le j (by push_cast; omega))
        (Module.End.map_pow_le_of_map_sub_two_le hL.map_WQ_le j (by push_cast; omega)) u =
      LinearMap.BilinForm.gradedShiftPowMap N mhs.WQ hL.map_WQ_le j (by push_cast; ring) u := by
    intro u; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    rw [Module.End.weightFiltrationGradedMap_mk, LinearMap.BilinForm.gradedShiftPowMap_mk]
  rw [hmap_eq a.1, hmap_eq b.1,
    Q.gradedWeilForm_pow_shift N mhs.WQ hL.map_WQ_le hL.isWeightOrthogonal
      hL.infinitesimal_isometry r j a.1 b.1,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **Twisted Lefschetz summand polarization**: for every `r, j : ℕ`,
`((-1 : ℚ) ^ j • Q_r).restrict L_sub.WQ` is a rational polarization of the Lefschetz rational Hodge
substructure `L_sub = N^j(P_{w + r + 2j}(N, W))`. -/
theorem isRatPolarization_lefschetzRationalSubstructure
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r j : ℕ) :
    let L_sub := hL.lefschetzSubstructure r j
    IsRatPolarization
      (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) L_sub.WQ)
      (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
        (isBaseChange_ratTensorMap ℂ _) L_sub.WQ)
      L_sub.hodgeStructure (((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict L_sub.WQ) := by
  intro L_sub
  let P := hL.primitiveSubstructure (r + 2 * j)
  let Φ := hL.primitiveLefschetzEquiv r j
  have hP_pol : IsRatPolarization
      (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ)
      (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
        (isBaseChange_ratTensorMap ℂ _) P.WQ)
      (P.hodgeStructure.tateTwistOfEq (j : ℤ) (w + r) (by push_cast; omega))
      ((hL.gradedWeilForm (r + 2 * j)).restrict P.WQ) := by
    rw [hL.gradedWeilForm_def]
    exact (hL.primitive_ratPolarization (r + 2 * j)).tateTwistOfEq (j : ℤ) (w + r)
      (by push_cast; omega)
  have hpull := hP_pol.comp Φ.symm.injective (hL.isMorphism_primitiveLefschetzEquiv_symm r j)
  have hform_eq : ((hL.gradedWeilForm (r + 2 * j)).restrict P.WQ).comp
      Φ.symm.toLinearMap Φ.symm.toLinearMap =
      ((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict L_sub.WQ := by
    rw [← hL.lefschetzForm_comp_primitiveLefschetzEquiv r j]
    refine LinearMap.BilinForm.ext fun u v ↦ ?_
    simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    rw [(hL.primitiveLefschetzEquiv r j).apply_symm_apply u,
      (hL.primitiveLefschetzEquiv r j).apply_symm_apply v]
  rwa [hform_eq] at hpull

/-- Internal direct-sum decomposition of `Gr^W_{w + r} Vℚ` into Lefschetz substructures. -/
theorem isInternal_lefschetzRationalSubstructure_WQ
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    DirectSum.IsInternal fun j : ℕ ↦ (hL.lefschetzSubstructure r j).WQ := by
  have hfun : (fun j : ℕ ↦ (hL.lefschetzSubstructure r j).WQ) =
      N.lefschetzSummandPos mhs.WQ hL.isMonodromyWeightFiltration.map_le w r :=
    funext fun j ↦ mhs.lefschetzRationalSubstructure_WQ N hL.map_WQ_le hL.map_F_le w r j
  rw [hfun]; exact hL.isMonodromyWeightFiltration.isInternal_lefschetzSummandPos r

/-- **Alternating-sign Lefschetz graded form `Q̃_r`**: assembled on
`weightGradedRat mhs.WQ (w + r) = ⨁_{j ≥ 0} N^j(P_{w + r + 2j}(N, W))` via
`LinearMap.BilinForm.ofIsInternal` with `j`-th block `((-1 : ℚ) ^ j • Q_r).restrict L_sub.WQ`. -/
noncomputable def lefschetzAlternatingForm
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    LinearMap.BilinForm ℚ (weightGradedRat mhs.WQ (w + r)) :=
  LinearMap.BilinForm.ofIsInternal (hL.isInternal_lefschetzRationalSubstructure_WQ r)
    fun j ↦ ((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict (hL.lefschetzSubstructure r j).WQ

/-- Definitional unfolding of `IsPolarizedLimitingMHS.lefschetzAlternatingForm`. -/
theorem lefschetzAlternatingForm_def (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    hL.lefschetzAlternatingForm r =
      LinearMap.BilinForm.ofIsInternal (hL.isInternal_lefschetzRationalSubstructure_WQ r)
        fun j ↦
          ((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict (hL.lefschetzSubstructure r j).WQ := by
  rw [lefschetzAlternatingForm]

/-- On the `j`-th Lefschetz summand `N^j(P_{w + r + 2j}(N, W))`, `lefschetzAlternatingForm`
evaluates as `(-1 : ℚ) ^ j * Q_r u v`. -/
theorem lefschetzAlternatingForm_apply_of_mem_same
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) {r j : ℕ}
    {u v : weightGradedRat mhs.WQ (w + r)}
    (hu : u ∈ (hL.lefschetzSubstructure r j).WQ) (hv : v ∈ (hL.lefschetzSubstructure r j).WQ) :
    hL.lefschetzAlternatingForm r u v = (-1 : ℚ) ^ j * hL.gradedWeilForm r u v := by
  rw [hL.lefschetzAlternatingForm_def,
    LinearMap.BilinForm.ofIsInternal_apply_of_mem_same
      (hL.isInternal_lefschetzRationalSubstructure_WQ r) _ hu hv,
    LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Distinct Lefschetz summands `N^j(P_{w + r + 2j})` and `N^{j'}(P_{w + r + 2j'})` (`j ≠ j'`) are
orthogonal under `lefschetzAlternatingForm`. -/
theorem lefschetzAlternatingForm_apply_of_mem_ne
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) {r j j' : ℕ} (hjj' : j ≠ j')
    {u v : weightGradedRat mhs.WQ (w + r)}
    (hu : u ∈ (hL.lefschetzSubstructure r j).WQ) (hv : v ∈ (hL.lefschetzSubstructure r j').WQ) :
    hL.lefschetzAlternatingForm r u v = 0 :=
  hL.lefschetzAlternatingForm_def r ▸
    LinearMap.BilinForm.ofIsInternal_apply_of_mem_ne
      (hL.isInternal_lefschetzRationalSubstructure_WQ r) _ hjj' hu hv

/-- Restricting `hL.lefschetzAlternatingForm r` to the `j`-th Lefschetz summand recovers
`((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict (hL.lefschetzSubstructure r j).WQ`. -/
@[simp] theorem lefschetzAlternatingForm_restrict
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r j : ℕ) :
    (hL.lefschetzAlternatingForm r).restrict (hL.lefschetzSubstructure r j).WQ =
      ((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict (hL.lefschetzSubstructure r j).WQ := by
  rw [hL.lefschetzAlternatingForm_def, LinearMap.BilinForm.ofIsInternal_restrict]

/-- **Explicit graded polarization above central weight**: for every `r : ℕ`,
`hL.lefschetzAlternatingForm r` is a rational polarization of `mhs.gradedHodgeStructure (w + r)`. -/
theorem isGradedRatPolarization_lefschetzAlternatingForm
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    IsGradedRatPolarization (mhs.gradedHodgeStructure (w + r))
      (hL.lefschetzAlternatingForm r) := by
  rw [hL.lefschetzAlternatingForm_def]
  exact IsRatPolarization.ofIsInternal (hL.isInternal_lefschetzRationalSubstructure_WQ r)
    fun j ↦ hL.isRatPolarization_lefschetzRationalSubstructure r j

/-- **Hard Lefschetz graded linear equivalence**
`Ψ_r : weightGradedRat mhs.WQ (w + r) ≃ₗ[ℚ] weightGradedRat mhs.WQ (w - r)` induced by `N ^ r`. -/
noncomputable def lefschetzGradedEquiv (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    weightGradedRat mhs.WQ (w + r) ≃ₗ[ℚ] weightGradedRat mhs.WQ (w - r) :=
  hL.isMonodromyWeightFiltration.monodromyGradedEquiv r

/-- Definitional unfolding of `IsPolarizedLimitingMHS.lefschetzGradedEquiv`. -/
theorem lefschetzGradedEquiv_def (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    hL.lefschetzGradedEquiv r = hL.isMonodromyWeightFiltration.monodromyGradedEquiv r := by
  rw [lefschetzGradedEquiv]

/-- Applying `hL.lefschetzGradedEquiv r` agrees with `Module.End.lefschetzGradedMap`. -/
@[simp] theorem lefschetzGradedEquiv_apply (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ)
    (u : weightGradedRat mhs.WQ (w + r)) :
    hL.lefschetzGradedEquiv r u =
      Module.End.lefschetzGradedMap N mhs.WQ hL.map_WQ_le w r u := by
  rw [lefschetzGradedEquiv_def, LinearMap.IsMonodromyWeightFiltration.monodromyGradedEquiv_apply,
    Module.End.lefschetzGradedMap_eq_monodromyGradedMap]

/-- On a coset of `x : mhs.WQ (w + r)`, `hL.lefschetzGradedEquiv r` sends `Submodule.Quotient.mk x`
to the coset of `(N ^ r) x` in `weightGradedRat mhs.WQ (w - r)`. -/
theorem lefschetzGradedEquiv_mk (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ)
    (x : mhs.WQ (w + r)) :
    hL.lefschetzGradedEquiv r (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(N ^ r) x, Submodule.map_le_iff_le_comap.1
        (Module.End.map_pow_le_of_map_sub_two_le hL.map_WQ_le r (by omega)) x.2⟩ := by
  rw [lefschetzGradedEquiv_apply, Module.End.lefschetzGradedMap_mk]

/-- **Forward Hard Lefschetz Hodge morphism**: for every `r : ℕ`, `Ψ_r` induces a pure
weight-`(w - r)` Hodge morphism from `(mhs.gradedHodgeStructure (w + r)).tateTwistOfEq r (w - r) _`
to `mhs.gradedHodgeStructure (w - r)`. -/
theorem isMorphism_lefschetzGradedEquiv (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    HodgeStructureOn.IsMorphism
      ((mhs.gradedHodgeStructure (w + r)).tateTwistOfEq (r : ℤ) (w - r) (by omega))
      (mhs.gradedHodgeStructure (w - r))
      (rationalMapToComplex (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (hL.lefschetzGradedEquiv r).toLinearMap) := by
  have heq : (hL.lefschetzGradedEquiv r).toLinearMap =
      Module.End.weightFiltrationGradedMap N mhs.WQ r (w + r) (w - r)
        (Module.End.map_pow_le_of_map_sub_two_le hL.map_WQ_le r (by omega))
        (Module.End.map_pow_le_of_map_sub_two_le hL.map_WQ_le r (by omega)) :=
    LinearMap.ext fun u ↦ by
      rw [LinearEquiv.coe_coe, hL.lefschetzGradedEquiv_apply, Module.End.lefschetzGradedMap_def]
  rw [heq]
  exact mhs.isMorphism_weightFiltrationGradedMap_sourceTwist N hL.map_F_le r (by omega) _ _

/-- **Inverse Hard Lefschetz Hodge morphism**: for every `r : ℕ`, `Ψ_r.symm` induces a pure
weight-`(w - r)` Hodge morphism from `mhs.gradedHodgeStructure (w - r)` to
`(mhs.gradedHodgeStructure (w + r)).tateTwistOfEq r (w - r) _`. -/
theorem isMorphism_lefschetzGradedEquiv_symm
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    HodgeStructureOn.IsMorphism (mhs.gradedHodgeStructure (w - r))
      ((mhs.gradedHodgeStructure (w + r)).tateTwistOfEq (r : ℤ) (w - r) (by omega))
      (rationalMapToComplex (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (hL.lefschetzGradedEquiv r).symm.toLinearMap) :=
  isMorphism_rationalMapToComplex_symm (hL.lefschetzGradedEquiv r)
    (hL.isMorphism_lefschetzGradedEquiv r)

/-- **Transported graded polarization below central weight**: pulling
`hL.lefschetzAlternatingForm r` back along `(hL.lefschetzGradedEquiv r).symm` yields a rational
polarization of `mhs.gradedHodgeStructure (w - r)`. -/
theorem isGradedRatPolarization_sub_nat
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) :
    IsGradedRatPolarization (mhs.gradedHodgeStructure (w - r))
      ((hL.lefschetzAlternatingForm r).comp
        (hL.lefschetzGradedEquiv r).symm.toLinearMap
        (hL.lefschetzGradedEquiv r).symm.toLinearMap) :=
  ((hL.isGradedRatPolarization_lefschetzAlternatingForm r).tateTwistOfEq (r : ℤ) (w - r)
    (by omega)).comp (hL.lefschetzGradedEquiv r).symm.injective
    (hL.isMorphism_lefschetzGradedEquiv_symm r)

/-- **Graded rational polarizability in all weights**: for every `k : ℤ`, the pure weight-`k` Hodge
structure `mhs.gradedHodgeStructure k` of a polarized limiting mixed Hodge structure is rationally
polarizable. -/
theorem isGradedRatPolarizable (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (k : ℤ) :
    IsGradedRatPolarizable (mhs.gradedHodgeStructure k) := by
  rcases le_or_gt w k with hwk | hkw
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = w + r := ⟨(k - w).toNat, by omega⟩
    exact isRatPolarizable_iff.2
      ⟨hL.lefschetzAlternatingForm r, hL.isGradedRatPolarization_lefschetzAlternatingForm r⟩
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = w - r := ⟨(w - k).toNat, by omega⟩
    exact isRatPolarizable_iff.2 ⟨_, hL.isGradedRatPolarization_sub_nat r⟩

section FiniteDimensional
variable [FiniteDimensional ℚ Vℚ]

/-- **Semisimplicity of every weight-graded piece**: for every `k : ℤ`,
`mhs.gradedHodgeStructure k` decomposes as the supremum of a finite independent family of simple
(atomic) rational Hodge substructures. -/
theorem exists_finset_isAtom_sup_eq_top_gradedHodgeStructure
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (k : ℤ) :
    ∃ s : Finset (RationalHodgeSubstructure (isBaseChange_ratId _) (mhs.gradedHodgeStructure k)),
      (∀ U ∈ s, IsAtom U) ∧ s.SupIndep id ∧ s.sup id = ⊤ :=
  exists_finset_isAtom_sup_eq_top_of_isRatPolarizable (hL.isGradedRatPolarizable k)

end FiniteDimensional
end IsPolarizedLimitingMHS

/-! ### 4. Bundled `PolarizedLimitingMHS` API -/

namespace PolarizedLimitingMHS
variable {w : ℤ}

/-- Bundled primitive rational Hodge substructure `P_{w + r}(L.N, L.mhs.WQ)`. -/
noncomputable abbrev primitiveSubstructure (L : PolarizedLimitingMHS hℚ hℂ w) (r : ℕ) :
    RationalHodgeSubstructure (isBaseChange_ratId _) (L.mhs.gradedHodgeStructure (w + r)) :=
  L.isPolarizedLimitingMHS.primitiveSubstructure r

/-- Bundled Lefschetz rational Hodge substructure `L.N ^ j (P_{w + r + 2j})`. -/
noncomputable abbrev lefschetzSubstructure (L : PolarizedLimitingMHS hℚ hℂ w) (r j : ℕ) :
    RationalHodgeSubstructure (isBaseChange_ratId _) (L.mhs.gradedHodgeStructure (w + r)) :=
  L.isPolarizedLimitingMHS.lefschetzSubstructure r j

/-- Bundled linear equivalence `Φ_{r,j} : P_{w + r + 2j} ≃ₗ[ℚ] N^j(P_{w + r + 2j})`. -/
noncomputable def primitiveLefschetzEquiv (L : PolarizedLimitingMHS hℚ hℂ w) (r j : ℕ) :
    (L.primitiveSubstructure (r + 2 * j)).WQ ≃ₗ[ℚ] (L.lefschetzSubstructure r j).WQ :=
  L.isPolarizedLimitingMHS.primitiveLefschetzEquiv r j

/-- Definitional unfolding of `PolarizedLimitingMHS.primitiveLefschetzEquiv`. -/
theorem primitiveLefschetzEquiv_def (L : PolarizedLimitingMHS hℚ hℂ w) (r j : ℕ) :
    L.primitiveLefschetzEquiv r j = L.isPolarizedLimitingMHS.primitiveLefschetzEquiv r j := by
  rw [primitiveLefschetzEquiv]

/-- Coerced into `weightGradedRat L.mhs.WQ (w + r)`, `L.primitiveLefschetzEquiv r j u` agrees with
the graded shift map `Module.End.weightFiltrationGradedMap L.N L.mhs.WQ j (w + (r + 2 * j))`
`(w + r)`. -/
theorem coe_primitiveLefschetzEquiv_apply (L : PolarizedLimitingMHS hℚ hℂ w) (r j : ℕ)
    (u : (L.primitiveSubstructure (r + 2 * j)).WQ) :
    ((L.primitiveLefschetzEquiv r j u : weightGradedRat L.mhs.WQ (w + r))) =
      Module.End.weightFiltrationGradedMap L.N L.mhs.WQ j (w + ↑(r + 2 * j)) (w + r)
        (Module.End.map_pow_le_of_map_sub_two_le L.isPolarizedLimitingMHS.map_WQ_le j
          (by push_cast; omega))
        (Module.End.map_pow_le_of_map_sub_two_le L.isPolarizedLimitingMHS.map_WQ_le j
          (by push_cast; omega)) u := by
  rw [primitiveLefschetzEquiv_def, IsPolarizedLimitingMHS.coe_primitiveLefschetzEquiv_apply]

/-- Bundled rational polarization of `L.lefschetzSubstructure r j` by `(-1)^j Q_r`. -/
theorem isRatPolarization_lefschetzSubstructure (L : PolarizedLimitingMHS hℚ hℂ w) (r j : ℕ) :
    IsRatPolarization
      (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _)
        (L.lefschetzSubstructure r j).WQ)
      (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
        (isBaseChange_ratTensorMap ℂ _) (L.lefschetzSubstructure r j).WQ)
      (L.lefschetzSubstructure r j).hodgeStructure
      (((-1 : ℚ) ^ j • L.isPolarizedLimitingMHS.gradedWeilForm r).restrict
        (L.lefschetzSubstructure r j).WQ) :=
  L.isPolarizedLimitingMHS.isRatPolarization_lefschetzRationalSubstructure r j

/-- Bundled alternating-sign Lefschetz graded bilinear form `Q̃_r` on `Gr^W_{w + r} Vℚ`. -/
noncomputable def lefschetzAlternatingForm (L : PolarizedLimitingMHS hℚ hℂ w) (r : ℕ) :
    LinearMap.BilinForm ℚ (weightGradedRat L.mhs.WQ (w + r)) :=
  L.isPolarizedLimitingMHS.lefschetzAlternatingForm r

/-- Definitional unfolding of `PolarizedLimitingMHS.lefschetzAlternatingForm`. -/
theorem lefschetzAlternatingForm_def (L : PolarizedLimitingMHS hℚ hℂ w) (r : ℕ) :
    L.lefschetzAlternatingForm r = L.isPolarizedLimitingMHS.lefschetzAlternatingForm r := by
  rw [lefschetzAlternatingForm]

/-- On the `j`-th Lefschetz summand, `L.lefschetzAlternatingForm r` evaluates as
`(-1 : ℚ) ^ j * L.isPolarizedLimitingMHS.gradedWeilForm r u v`. -/
theorem lefschetzAlternatingForm_apply_of_mem_same
    (L : PolarizedLimitingMHS hℚ hℂ w) {r j : ℕ} {u v : weightGradedRat L.mhs.WQ (w + r)}
    (hu : u ∈ (L.lefschetzSubstructure r j).WQ) (hv : v ∈ (L.lefschetzSubstructure r j).WQ) :
    L.lefschetzAlternatingForm r u v =
      (-1 : ℚ) ^ j * L.isPolarizedLimitingMHS.gradedWeilForm r u v := by
  rw [lefschetzAlternatingForm_def]
  exact L.isPolarizedLimitingMHS.lefschetzAlternatingForm_apply_of_mem_same hu hv

/-- Distinct Lefschetz summands (`j ≠ j'`) are orthogonal under `L.lefschetzAlternatingForm r`. -/
theorem lefschetzAlternatingForm_apply_of_mem_ne
    (L : PolarizedLimitingMHS hℚ hℂ w) {r j j' : ℕ} (hjj' : j ≠ j')
    {u v : weightGradedRat L.mhs.WQ (w + r)}
    (hu : u ∈ (L.lefschetzSubstructure r j).WQ) (hv : v ∈ (L.lefschetzSubstructure r j').WQ) :
    L.lefschetzAlternatingForm r u v = 0 := by
  rw [lefschetzAlternatingForm_def]
  exact L.isPolarizedLimitingMHS.lefschetzAlternatingForm_apply_of_mem_ne hjj' hu hv

/-- Bundled graded polarization of `Gr^W_{w + r}` by `L.lefschetzAlternatingForm r`. -/
theorem isGradedRatPolarization_lefschetzAlternatingForm (L : PolarizedLimitingMHS hℚ hℂ w)
    (r : ℕ) :
    IsGradedRatPolarization (L.mhs.gradedHodgeStructure (w + r))
      (L.lefschetzAlternatingForm r) := by
  rw [lefschetzAlternatingForm_def]
  exact L.isPolarizedLimitingMHS.isGradedRatPolarization_lefschetzAlternatingForm r

/-- Bundled Hard Lefschetz graded linear equivalence `Gr^W_{w + r} Vℚ ≃ₗ[ℚ] Gr^W_{w - r} Vℚ`. -/
noncomputable def lefschetzGradedEquiv (L : PolarizedLimitingMHS hℚ hℂ w) (r : ℕ) :
    weightGradedRat L.mhs.WQ (w + r) ≃ₗ[ℚ] weightGradedRat L.mhs.WQ (w - r) :=
  L.isPolarizedLimitingMHS.lefschetzGradedEquiv r

/-- Definitional unfolding of `PolarizedLimitingMHS.lefschetzGradedEquiv`. -/
theorem lefschetzGradedEquiv_def (L : PolarizedLimitingMHS hℚ hℂ w) (r : ℕ) :
    L.lefschetzGradedEquiv r = L.isPolarizedLimitingMHS.lefschetzGradedEquiv r := by
  rw [lefschetzGradedEquiv]

/-- Applying `L.lefschetzGradedEquiv r` agrees with `Module.End.lefschetzGradedMap`. -/
@[simp] theorem lefschetzGradedEquiv_apply (L : PolarizedLimitingMHS hℚ hℂ w) (r : ℕ)
    (u : weightGradedRat L.mhs.WQ (w + r)) :
    L.lefschetzGradedEquiv r u =
      Module.End.lefschetzGradedMap L.N L.mhs.WQ L.isPolarizedLimitingMHS.map_WQ_le w r u := by
  rw [lefschetzGradedEquiv_def, IsPolarizedLimitingMHS.lefschetzGradedEquiv_apply]

/-- Bundled graded polarization of `L.mhs.gradedHodgeStructure (w - r)`. -/
theorem isGradedRatPolarization_sub_nat (L : PolarizedLimitingMHS hℚ hℂ w) (r : ℕ) :
    IsGradedRatPolarization (L.mhs.gradedHodgeStructure (w - r))
      ((L.lefschetzAlternatingForm r).comp
        (L.lefschetzGradedEquiv r).symm.toLinearMap
        (L.lefschetzGradedEquiv r).symm.toLinearMap) := by
  rw [lefschetzAlternatingForm_def, lefschetzGradedEquiv_def]
  exact L.isPolarizedLimitingMHS.isGradedRatPolarization_sub_nat r

/-- Bundled rational polarizability of `L.mhs.gradedHodgeStructure k` for every `k : ℤ`. -/
theorem isGradedRatPolarizable (L : PolarizedLimitingMHS hℚ hℂ w) (k : ℤ) :
    IsGradedRatPolarizable (L.mhs.gradedHodgeStructure k) :=
  L.isPolarizedLimitingMHS.isGradedRatPolarizable k

/-- Bundled semisimplicity of `L.mhs.gradedHodgeStructure k` for every `k : ℤ`. -/
theorem exists_finset_isAtom_sup_eq_top_gradedHodgeStructure [FiniteDimensional ℚ Vℚ]
    (L : PolarizedLimitingMHS hℚ hℂ w) (k : ℤ) :
    ∃ s : Finset (RationalHodgeSubstructure (isBaseChange_ratId _) (L.mhs.gradedHodgeStructure k)),
      (∀ U ∈ s, IsAtom U) ∧ s.SupIndep id ∧ s.sup id = ⊤ :=
  L.isPolarizedLimitingMHS.exists_finset_isAtom_sup_eq_top_gradedHodgeStructure k

end PolarizedLimitingMHS
end LefschetzGradedPolarization

/-! ### 5. Non-vacuity and non-tautology witnesses on `[Nontrivial]` Tate carriers -/

/-- Positive `[Nontrivial]` witness of `IsPolarizedLimitingMHS` on `(ℤ, ℚ, ℂ)`: the pure Tate
structure `tate m` (`m : ℤ`) with `LinearMap.mul ℚ ℚ` and `N = 0` is a polarized limiting mixed
Hodge structure of central weight `-2 * m`. -/
theorem isPolarizedLimitingMHS_tateMixed (m : ℤ) :
    IsPolarizedLimitingMHS (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (-2 * m)
      (MixedHodgeStructure.ofPure (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate m))
      (LinearMap.mul ℚ ℚ) 0 :=
  (isRatPolarization_tate m).isPolarizedLimitingMHS_ofPure

/-- Negative `[Nontrivial]` witness of `IsPolarizedLimitingMHS` on `(ℤ, ℚ, ℂ)`: replacing
`LinearMap.mul ℚ ℚ` by `-LinearMap.mul ℚ ℚ` violates Hodge–Riemann positivity on `tate m`. -/
theorem not_isPolarizedLimitingMHS_tateMixed_neg_mul (m : ℤ) :
    ¬ IsPolarizedLimitingMHS (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (-2 * m)
      (MixedHodgeStructure.ofPure (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate m))
      (-LinearMap.mul ℚ ℚ) 0 := by
  rw [isPolarizedLimitingMHS_ofPure_zero_iff]
  exact not_isRatPolarization_tate_neg_mul m

end TauCeti.Hodge
