module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P2.CanonicalAddChar
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P2.IdeleClassMellin
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P2.LocalPrincipalValue

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Number-Field Local Principal Values, Weil Principal Values, and Global Discriminant Sums

This module connects Tate's canonical local additive characters $\alpha_{v,0}$
(`TauCeti.GlobalNumberFields.localCanonicalAddChar`) and local different exponents $d_v$
(`TauCeti.GlobalNumberFields.localDifferentExponent`) from `CanonicalAddChar` with the local
regularized multiplicative integrals and Weil principal values from `LocalRegularized` and
`LocalPrincipalValue`, and globalizes over smooth compactly supported test functions
$\varphi : C_F \to \mathbb{C}$ (`TauCeti.GlobalNumberFields.IsIdeleClassTestFun`) from
`IdeleClassMellin`.

## Main declarations

* `TauCeti.GlobalNumberFields.addCharConductor_localCanonicalAddChar`: exact conductor
  $c(\alpha_{v,0}) = -d_v$.
* `TauCeti.GlobalNumberFields.regularizedMulIntegral_localCanonicalAddChar_twistAddChar` and
  `TauCeti.GlobalNumberFields.localPrincipalValue_localCanonicalAddChar_twistAddChar`:
  character-twist cocycles for `localCanonicalAddChar F v`.
*  `TauCeti.GlobalNumberFields.localPrincipalValue_localCanonicalAddChar_eq_weilPrincipalValue` and
  `localPrincipalValue_localCanonicalAddChar_indicator_unitFiltration_zero`:
  number-field Lemma B.4.4.5 and its evaluation on $\mathbf{1}_{\mathcal{O}_{F_v}^\times}$.
* `TauCeti.GlobalNumberFields.hasFiniteSupport_ideleClassLocalPrincipalValue`,
  `TauCeti.GlobalNumberFields.hasFiniteSupport_ideleClassWeilPrincipalValue`, and
  `TauCeti.GlobalNumberFields.tsum_ideleClassLocalPrincipalValue_eq_tsum_weilPrincipalValue`:
  finiteness of non-archimedean local sums for idele-class test functions $\varphi$ and the global
  comparison
  $$\sum_{v \nmid \infty} \frac{\log N(v)}{\mu_v(\mathcal{O}_{F_v}^\times)}
      \int'_{F_v^\times, \alpha_{v,0}} \varphi_v \, d\mu_v
    = \sum_{v \nmid \infty} \mathrm{PF}_0(\varphi_v) - \varphi(1)\,\log |D_F|.$$
* `tsum_ideleClassLocalPrincipalValue_eq_tsum_weilPrincipalValue_of_natAbs_discr_eq_one`
  and `ideleClassLocalPrincipalValue_radialTentTestFun_of_exp_one_lt`:
  non-vacuity witnesses for $|D_F| = 1$ (including $\mathbb{Q}$) and `radialTentTestFun F`.

## Source correspondence

Formalizes Lemma B.4.4.4, Lemma B.4.4.5, Remark B.4.4.6, and the global non-archimedean sum
identity preparing Theorem B.4.4.7 over any number field $F$.
-/

@[expose] public section

open Filter IsDedekindDomain MeasureTheory Measure NumberField Set Topology ValuativeRel
open scoped ENNReal NNReal NNRat Pointwise

namespace TauCeti.GlobalNumberFields

section NumberFieldLocalPrincipalValue

variable (F : Type*) [Field F] [NumberField F]

/-- The exact valuation-ball conductor of Tate's canonical local additive character
$\alpha_{v,0} : F_v \to \mathbb{C}^\times$ is $-d_v$, where $d_v$ is the local different exponent
of $F/\mathbb{Q}$ at $v$. -/
theorem addCharConductor_localCanonicalAddChar (v : HeightOneSpectrum (𝓞 F)) :
    TauCeti.addCharConductor (localCanonicalAddChar F v)
        (isSmoothUnitaryAddChar_localCanonicalAddChar F v) =
      -(localDifferentExponent F v : ℤ) :=
  (TauCeti.addCharConductor_eq_iff (localCanonicalAddChar F v)
      (isSmoothUnitaryAddChar_localCanonicalAddChar F v) _).mpr
    ⟨localCanonicalAddChar_trivial_on_invDifferent F v,
      localCanonicalAddChar_nontrivial_on_invMaximal_invDifferent F v⟩

variable [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
variable [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
variable [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)ˣ]

/-- **Character-twist cocycle for `regularizedMulIntegral` at `localCanonicalAddChar F v`:**
twisting $\alpha_{v,0}$ by $x_v \in F_v^\times$ adds
$f(0)\,\mu_v(\mathcal{O}_{F_v}^\times)\,\log |x_v|_v / \log N(v)$ to the regularized
multiplicative integral. -/
theorem regularizedMulIntegral_localCanonicalAddChar_twistAddChar
    (v : HeightOneSpectrum (𝓞 F)) (x : (v.adicCompletion F)ˣ)
    (μv : Measure (v.adicCompletion F)ˣ) {f : v.adicCompletion F → ℂ}
    (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion F)) :
    TauCeti.regularizedMulIntegral (TauCeti.twistAddChar (localCanonicalAddChar F v) (x : _))
        (TauCeti.isSmoothUnitaryAddChar_twistAddChar
          (isSmoothUnitaryAddChar_localCanonicalAddChar F v) x) μv f =
      TauCeti.regularizedMulIntegral (localCanonicalAddChar F v)
          (isSmoothUnitaryAddChar_localCanonicalAddChar F v) μv f +
        f 0 * (μv.real (TauCeti.unitFiltration (v.adicCompletion F) 0 :
          Set (v.adicCompletion F)ˣ) : ℂ) *
          ((Real.log (TauCeti.normalizedAbsoluteValue (v.adicCompletion F) (x : _) : ℝ) /
            Real.log (v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) := by
  have hq : Nat.card 𝓀[v.adicCompletion F] = v.asIdeal.absNorm :=
    v.natCard_residueField_adicCompletion_eq_absNorm (K := F)
  simpa only [hq] using
    TauCeti.regularizedMulIntegral_twistAddChar (localCanonicalAddChar F v)
      (isSmoothUnitaryAddChar_localCanonicalAddChar F v) x μv hf

/-- **Character-twist cocycle for `localPrincipalValue` at `localCanonicalAddChar F v`:**
twisting $\alpha_{v,0}$ by $x_v \in F_v^\times$ adds
$f(1)\,\mu_v(\mathcal{O}_{F_v}^\times)\,\log |x_v|_v / \log N(v)$ to the local principal value on
$C_c^\infty(F_v^\times)$. -/
theorem localPrincipalValue_localCanonicalAddChar_twistAddChar
    (v : HeightOneSpectrum (𝓞 F)) (x : (v.adicCompletion F)ˣ)
    (μv : Measure (v.adicCompletion F)ˣ) {f : (v.adicCompletion F)ˣ → ℂ}
    (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion F)ˣ) :
    TauCeti.localPrincipalValue (TauCeti.twistAddChar (localCanonicalAddChar F v) (x : _))
        (TauCeti.isSmoothUnitaryAddChar_twistAddChar
          (isSmoothUnitaryAddChar_localCanonicalAddChar F v) x) μv f =
      TauCeti.localPrincipalValue (localCanonicalAddChar F v)
          (isSmoothUnitaryAddChar_localCanonicalAddChar F v) μv f +
        f 1 * (μv.real (TauCeti.unitFiltration (v.adicCompletion F) 0 :
          Set (v.adicCompletion F)ˣ) : ℂ) *
          ((Real.log (TauCeti.normalizedAbsoluteValue (v.adicCompletion F) (x : _) : ℝ) /
            Real.log (v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) := by
  have hq : Nat.card 𝓀[v.adicCompletion F] = v.asIdeal.absNorm :=
    v.natCard_residueField_adicCompletion_eq_absNorm (K := F)
  simpa only [hq] using
    TauCeti.localPrincipalValue_twistAddChar (localCanonicalAddChar F v)
      (isSmoothUnitaryAddChar_localCanonicalAddChar F v) x μv hf

/-- Exact evaluation of the local principal value attached to $\alpha_{v,0}$ on
$\mathbf{1}_{\mathcal{O}_{F_v}^\times}$:
$$\int'_{F_v^\times, \alpha_{v,0}} \mathbf{1}_{\mathcal{O}_{F_v}^\times}\,d\mu_v
  = -d_v\,\mu_v(\mathcal{O}_{F_v}^\times).$$ -/
theorem localPrincipalValue_localCanonicalAddChar_indicator_unitFiltration_zero
    (v : HeightOneSpectrum (𝓞 F)) (μv : Measure (v.adicCompletion F)ˣ) :
    TauCeti.localPrincipalValue (localCanonicalAddChar F v)
        (isSmoothUnitaryAddChar_localCanonicalAddChar F v) μv
        ((TauCeti.unitFiltration (v.adicCompletion F) 0 : Set (v.adicCompletion F)ˣ).indicator
          fun _ ↦ (1 : ℂ)) =
      -(localDifferentExponent F v : ℂ) *
        (μv.real (TauCeti.unitFiltration (v.adicCompletion F) 0 :
          Set (v.adicCompletion F)ˣ) : ℂ) := by
  rw [TauCeti.localPrincipalValue_indicator_unitFiltration_zero,
    addCharConductor_localCanonicalAddChar F v]
  simp

/-- **Weil's principal value comparison at non-archimedean places of a number field:**
for any finite place $v$ of $F$, any multiplicative Haar measure $\mu_v$ on $F_v^\times$, and any
$f \in C_c^\infty(F_v^\times)$,
$$\frac{\log N(v)}{\mu_v(\mathcal{O}_{F_v}^\times)}
    \int'_{F_v^\times, \alpha_{v,0}} f\,d\mu_v
  = \mathrm{PF}_0 \int_{F_v^\times} \frac{f(x)|x|_v^{1/2}}{|1 - x|_v}\,d\mu_{\mathrm{can},v}(x)
    - d_v \log N(v)\,f(1).$$ -/
theorem localPrincipalValue_localCanonicalAddChar_eq_weilPrincipalValue
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)ˣ]
    (v : HeightOneSpectrum (𝓞 F)) (μv : Measure (v.adicCompletion F)ˣ) [μv.IsHaarMeasure]
    {f : (v.adicCompletion F)ˣ → ℂ}
    (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion F)ˣ) :
    ((Real.log (v.asIdeal.absNorm : ℝ) /
        μv.real (TauCeti.unitFiltration (v.adicCompletion F) 0 :
          Set (v.adicCompletion F)ˣ) : ℝ) : ℂ) *
        TauCeti.localPrincipalValue (localCanonicalAddChar F v)
          (isSmoothUnitaryAddChar_localCanonicalAddChar F v) μv f =
      TauCeti.weilPrincipalValue f -
        (localDifferentExponent F v : ℂ) * (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) * f 1 := by
  have hq : Nat.card 𝓀[v.adicCompletion F] = v.asIdeal.absNorm :=
    v.natCard_residueField_adicCompletion_eq_absNorm (K := F)
  have h := TauCeti.localPrincipalValue_eq_weilPrincipalValue (localCanonicalAddChar F v)
    (isSmoothUnitaryAddChar_localCanonicalAddChar F v) μv hf
  rw [addCharConductor_localCanonicalAddChar F v, hq] at h
  rw [h]
  push_cast
  ring

end NumberFieldLocalPrincipalValue

section GlobalNonArchimedeanSum

variable {F : Type*} [Field F] [NumberField F]

/-- Weil's principal value of the pullback of $\varphi$ to $F_v^\times$. -/
noncomputable def ideleClassWeilPrincipalValue
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)ˣ]
    (φ : IdeleClassGroup (𝓞 F) F → ℂ) (v : HeightOneSpectrum (𝓞 F)) : ℂ :=
  TauCeti.weilPrincipalValue
    (fun u : (v.adicCompletion F)ˣ ↦ φ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u))

/-- Definitional formula for `ideleClassWeilPrincipalValue`. -/
theorem ideleClassWeilPrincipalValue_def
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)ˣ]
    (φ : IdeleClassGroup (𝓞 F) F → ℂ) (v : HeightOneSpectrum (𝓞 F)) :
    ideleClassWeilPrincipalValue φ v =
      TauCeti.weilPrincipalValue
        (fun u : (v.adicCompletion F)ˣ ↦ φ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)) :=
  rfl

variable [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
variable [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
variable [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)ˣ]
variable [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)ˣ]

/-- Local normalized principal value of an idele-class test function $\varphi$ at a finite place
$v$, computed with respect to $\alpha_{v,0}$ and `TauCeti.localMulHaar`. -/
noncomputable def ideleClassLocalPrincipalValue (φ : IdeleClassGroup (𝓞 F) F → ℂ)
    (v : HeightOneSpectrum (𝓞 F)) : ℂ :=
  (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) *
    TauCeti.localPrincipalValue (localCanonicalAddChar F v)
      (isSmoothUnitaryAddChar_localCanonicalAddChar F v)
      (TauCeti.localMulHaar (v.adicCompletion F))
      (fun u : (v.adicCompletion F)ˣ ↦ φ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u))

/-- Definitional formula for `ideleClassLocalPrincipalValue`. -/
theorem ideleClassLocalPrincipalValue_def (φ : IdeleClassGroup (𝓞 F) F → ℂ)
    (v : HeightOneSpectrum (𝓞 F)) :
    ideleClassLocalPrincipalValue φ v =
      (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) *
        TauCeti.localPrincipalValue (localCanonicalAddChar F v)
          (isSmoothUnitaryAddChar_localCanonicalAddChar F v)
          (TauCeti.localMulHaar (v.adicCompletion F))
          (fun u : (v.adicCompletion F)ˣ ↦ φ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)) :=
  rfl

/-- Independence of `ideleClassLocalPrincipalValue` from the choice of local multiplicative Haar
measure $\mu_v$ once normalized by $\log N(v) / \mu_v(\mathcal{O}_{F_v}^\times)$. -/
theorem ideleClassLocalPrincipalValue_eq_haar {φ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) (v : HeightOneSpectrum (𝓞 F))
    (μv : Measure (v.adicCompletion F)ˣ) [μv.IsHaarMeasure] :
    ((Real.log (v.asIdeal.absNorm : ℝ) /
        μv.real (TauCeti.unitFiltration (v.adicCompletion F) 0 :
          Set (v.adicCompletion F)ˣ) : ℝ) : ℂ) *
        TauCeti.localPrincipalValue (localCanonicalAddChar F v)
          (isSmoothUnitaryAddChar_localCanonicalAddChar F v) μv
          (fun u : (v.adicCompletion F)ˣ ↦ φ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)) =
      ideleClassLocalPrincipalValue φ v := by
  have hμv := localPrincipalValue_localCanonicalAddChar_eq_weilPrincipalValue F v μv
    (hφ.comp_ofAdicCompletion_mem_localSchwartz v)
  have hcan := localPrincipalValue_localCanonicalAddChar_eq_weilPrincipalValue F v
    (TauCeti.localMulHaar (v.adicCompletion F))
    (hφ.comp_ofAdicCompletion_mem_localSchwartz v)
  rw [Measure.real, TauCeti.localMulHaar_unitFiltration_zero_raw, ENNReal.toReal_one, div_one]
    at hcan
  rw [ideleClassLocalPrincipalValue_def, hμv, hcan]

/-- At every finite place $v$, the normalized local principal value of $\varphi$ differs from
Weil's principal value by $-d_v \log N(v) \varphi(1)$. -/
theorem ideleClassLocalPrincipalValue_eq_weilPrincipalValue {φ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) (v : HeightOneSpectrum (𝓞 F)) :
    ideleClassLocalPrincipalValue φ v =
      ideleClassWeilPrincipalValue φ v -
        (localDifferentExponent F v : ℂ) * (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) * φ 1 := by
  have hcan := localPrincipalValue_localCanonicalAddChar_eq_weilPrincipalValue F v
    (TauCeti.localMulHaar (v.adicCompletion F))
    (hφ.comp_ofAdicCompletion_mem_localSchwartz v)
  rw [Measure.real, TauCeti.localMulHaar_unitFiltration_zero_raw, ENNReal.toReal_one, div_one]
    at hcan
  simpa [ideleClassLocalPrincipalValue_def, ideleClassWeilPrincipalValue_def] using hcan

omit [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
  [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)] in
/-- For an idele-class test function $\varphi$, Weil's local principal values
`ideleClassWeilPrincipalValue φ v` vanish for all but finitely many finite places $v$. -/
theorem hasFiniteSupport_ideleClassWeilPrincipalValue {φ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) :
    Function.HasFiniteSupport (ideleClassWeilPrincipalValue φ) := by
  have hev := hφ.eventually_comp_ofAdicCompletion_eq_indicator
  rw [Filter.eventually_cofinite] at hev
  refine hev.subset fun v hv ↦ ?_
  intro heq
  apply hv
  rw [ideleClassWeilPrincipalValue_def, heq]
  have hind :
      ((TauCeti.unitFiltration (v.adicCompletion F) 0 : Set (v.adicCompletion F)ˣ).indicator
          fun _ ↦ φ 1) =
        φ 1 • ((TauCeti.unitFiltration (v.adicCompletion F) 0 :
          Set (v.adicCompletion F)ˣ).indicator fun _ ↦ (1 : ℂ)) := by
    ext u
    by_cases hu : u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0
    · rw [Set.indicator_of_mem hu, Pi.smul_apply, Set.indicator_of_mem hu, smul_eq_mul, mul_one]
    · rw [Set.indicator_of_notMem hu, Pi.smul_apply, Set.indicator_of_notMem hu, smul_eq_mul,
        mul_zero]
  rw [hind, TauCeti.weilPrincipalValue_smul,
    TauCeti.weilPrincipalValue_indicator_unitFiltration_zero, mul_zero]

/-- For an idele-class test function $\varphi$, the canonical local principal values
`ideleClassLocalPrincipalValue φ v` vanish for all but finitely many finite places $v$. -/
theorem hasFiniteSupport_ideleClassLocalPrincipalValue {φ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) :
    Function.HasFiniteSupport (ideleClassLocalPrincipalValue φ) := by
  have hfinW : (Function.support (ideleClassWeilPrincipalValue φ)).Finite :=
    hasFiniteSupport_ideleClassWeilPrincipalValue hφ
  have hfinD : (Function.support (localDifferentExponent F)).Finite :=
    hasFiniteSupport_localDifferentExponent F
  refine (hfinW.union hfinD).subset fun v hv ↦ ?_
  rw [Set.mem_union, Function.mem_support, Function.mem_support]
  by_contra hnot
  push Not at hnot
  apply hv
  rw [ideleClassLocalPrincipalValue_eq_weilPrincipalValue hφ v, hnot.1, hnot.2]
  simp

/-- **Global non-archimedean principal value sum identity:** for any number field $F$ and any
idele-class test function $\varphi : C_F \to \mathbb{C}$,
$$\sum_{v \nmid \infty} \mathrm{ideleClassLocalPrincipalValue}(\varphi, v)
  = \sum_{v \nmid \infty} \mathrm{ideleClassWeilPrincipalValue}(\varphi, v)
    - \varphi(1)\,\log |D_F|.$$ -/
theorem tsum_ideleClassLocalPrincipalValue_eq_tsum_weilPrincipalValue
    {φ : IdeleClassGroup (𝓞 F) F → ℂ} (hφ : IsIdeleClassTestFun F φ) :
    ∑' v : HeightOneSpectrum (𝓞 F), ideleClassLocalPrincipalValue φ v =
      (∑' v : HeightOneSpectrum (𝓞 F), ideleClassWeilPrincipalValue φ v) -
        φ 1 * (Real.log ((NumberField.discr F).natAbs : ℝ) : ℂ) := by
  have hfinW := hasFiniteSupport_ideleClassWeilPrincipalValue hφ
  have hsumW : Summable (ideleClassWeilPrincipalValue φ) :=
    summable_of_ne_finset_zero (s := hfinW.toFinset) fun v hv ↦ by
      by_contra hne
      exact hv (hfinW.mem_toFinset.mpr hne)
  have hfinD : (Function.support (localDifferentExponent F)).Finite :=
    hasFiniteSupport_localDifferentExponent F
  let dterm : HeightOneSpectrum (𝓞 F) → ℂ := fun v ↦
    (localDifferentExponent F v : ℂ) * (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) * φ 1
  have hfinDterm : (Function.support dterm).Finite := by
    refine hfinD.subset fun v hv ↦ ?_
    rw [Function.mem_support] at hv ⊢
    intro h0
    apply hv
    simp [dterm, h0]
  have hsumD : Summable dterm :=
    summable_of_ne_finset_zero (s := hfinDterm.toFinset) fun v hv ↦ by
      by_contra hne
      exact hv (hfinDterm.mem_toFinset.mpr hne)
  have hpt : ideleClassLocalPrincipalValue φ =
      fun v ↦ ideleClassWeilPrincipalValue φ v - dterm v :=
    funext fun v ↦ ideleClassLocalPrincipalValue_eq_weilPrincipalValue hφ v
  rw [hpt, hsumW.tsum_sub hsumD]
  congr 1
  have hcoe : (fun v : HeightOneSpectrum (𝓞 F) ↦ dterm v) =
      fun v ↦ (((localDifferentExponent F v : ℝ) * Real.log (v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) *
        φ 1 := by
    ext v
    dsimp only [dterm]
    push_cast
    ring
  rw [hcoe, tsum_mul_right, ← Complex.ofReal_tsum,
    tsum_localDifferentExponent_mul_log_absNorm F, mul_comm]

/-- When $|D_F| = 1$ (in particular over $\mathbb{Q}$), the canonical local principal value equals
Weil's principal value at every finite place and their global sums agree identically. -/
theorem tsum_ideleClassLocalPrincipalValue_eq_tsum_weilPrincipalValue_of_natAbs_discr_eq_one
    (hD : (NumberField.discr F).natAbs = 1) {φ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) :
    ∑' v : HeightOneSpectrum (𝓞 F), ideleClassLocalPrincipalValue φ v =
      ∑' v : HeightOneSpectrum (𝓞 F), ideleClassWeilPrincipalValue φ v := by
  rw [tsum_ideleClassLocalPrincipalValue_eq_tsum_weilPrincipalValue hφ, hD, Nat.cast_one,
    Real.log_one, Complex.ofReal_zero, mul_zero, sub_zero]

/-- Non-vacuity witness on `radialTentTestFun F`: at all finite places with $e < N(v)$, both
`ideleClassWeilPrincipalValue` and `ideleClassLocalPrincipalValue` reduce purely to the
discriminant-exponent term $-d_v \log N(v)$. -/
theorem ideleClassLocalPrincipalValue_radialTentTestFun_of_exp_one_lt
    (v : HeightOneSpectrum (𝓞 F)) (hv : Real.exp 1 < (v.asIdeal.absNorm : ℝ)) :
    ideleClassWeilPrincipalValue (radialTentTestFun F) v = 0 ∧
      ideleClassLocalPrincipalValue (radialTentTestFun F) v =
        -(localDifferentExponent F v : ℂ) * (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) := by
  have hweil : ideleClassWeilPrincipalValue (radialTentTestFun F) v = 0 := by
    rw [ideleClassWeilPrincipalValue_def,
      radialTentTestFun_comp_ofAdicCompletion_eq_indicator_of_lt v hv,
      TauCeti.weilPrincipalValue_indicator_unitFiltration_zero]
  refine ⟨hweil, ?_⟩
  rw [ideleClassLocalPrincipalValue_eq_weilPrincipalValue
      isIdeleClassTestFun_radialTentTestFun v, hweil, radialTentTestFun_one]
  ring

/-- For $|D_F| = 1$ (e.g. $F = \mathbb{Q}$) and any finite place with $N(v) \ge 3$ (e.g. any odd
prime), `ideleClassLocalPrincipalValue (radialTentTestFun F) v` vanishes if $d_v = 0$. -/
theorem ideleClassLocalPrincipalValue_radialTentTestFun_eq_zero_of_three_le
    (v : HeightOneSpectrum (𝓞 F)) (hv : 3 ≤ v.asIdeal.absNorm)
    (hd : localDifferentExponent F v = 0) :
    ideleClassLocalPrincipalValue (radialTentTestFun F) v = 0 := by
  have hexp : Real.exp 1 < (v.asIdeal.absNorm : ℝ) := by
    have h3 : (3 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by exact_mod_cast hv
    exact Real.exp_one_lt_d9.trans_le ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans h3)
  have h := (ideleClassLocalPrincipalValue_radialTentTestFun_of_exp_one_lt v hexp).2
  rw [hd] at h
  simpa using h

end GlobalNonArchimedeanSum

/-! ### Concrete Non-Vacuity Witnesses over $\mathbb{Q}$ -/

section RatWitnesses

/-- Unconditional concrete non-vacuity witness over $\mathbb{Q}$ with Borel measurable structures on
every completion $\mathbb{Q}_v$ and $\mathbb{Q}_v^\times$: the global local-principal-value sum of
`radialTentTestFun ℚ` agrees with the Weil principal value sum, and all odd-prime terms vanish. -/
theorem exists_rat_radialTentTestFun_principalValue_witness :
    let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ) :=
      fun v ↦ borel (v.adicCompletion ℚ)
    let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), BorelSpace (v.adicCompletion ℚ) :=
      fun _ ↦ ⟨rfl⟩
    let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ)ˣ :=
      fun v ↦ borel (v.adicCompletion ℚ)ˣ
    let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), BorelSpace (v.adicCompletion ℚ)ˣ :=
      fun _ ↦ ⟨rfl⟩
    (∑' v : HeightOneSpectrum (𝓞 ℚ), ideleClassLocalPrincipalValue (radialTentTestFun ℚ) v =
        ∑' v : HeightOneSpectrum (𝓞 ℚ), ideleClassWeilPrincipalValue (radialTentTestFun ℚ) v) ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), 3 ≤ v.asIdeal.absNorm →
        ideleClassLocalPrincipalValue (radialTentTestFun ℚ) v = 0) := by
  let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ) :=
    fun v ↦ borel (v.adicCompletion ℚ)
  let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), BorelSpace (v.adicCompletion ℚ) :=
    fun _ ↦ ⟨rfl⟩
  let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ)ˣ :=
    fun v ↦ borel (v.adicCompletion ℚ)ˣ
  let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), BorelSpace (v.adicCompletion ℚ)ˣ :=
    fun _ ↦ ⟨rfl⟩
  refine ⟨?_, fun v hv ↦ ?_⟩
  · exact tsum_ideleClassLocalPrincipalValue_eq_tsum_weilPrincipalValue_of_natAbs_discr_eq_one
      (by simp) isIdeleClassTestFun_radialTentTestFun
  · exact ideleClassLocalPrincipalValue_radialTentTestFun_eq_zero_of_three_le v hv
      (localDifferentExponent_rat_eq_zero v)

end RatWitnesses

end TauCeti.GlobalNumberFields
