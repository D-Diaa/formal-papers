module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P2.SLocalIdeles
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P2.SchwartzTensor
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType

/-!
# The $S$-Local $\rho_S$-Factor, Vertical Asymptotics, and Hecke-Character Bridge

For a number field $F$ and a finite set $S_f$ of finite places of $F$ (so $S = S_\infty \cup S_f$
contains all archimedean places of $F$), this module defines and studies the $S$-local Tate
correcting factor `sLocalRho` on top of
`PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P2.SLocalIdeles` and
`PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P2.SchwartzTensor` under standard Lean axioms:

1. **The $S$-local correcting factor `sLocalRho`**: product over real, complex, and $S_f$-finite
   places of the local Tate $\rho$-factors (`localRhoReal`, `localRhoComplex`, `localRhoNonarch`);
   functional-equation duality (`sLocalRho_mul_dual`, `sLocalRho_twist_mul_dual`), unconditional
   conjugation law (`star_sLocalRho`), critical-line unitarity and nonvanishing
   (`norm_sLocalRho_half_add_mul_I`, `sLocalRho_half_add_mul_I_ne_zero`), holomorphy on
   $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 0\}$ for all iterated derivatives
   (`analyticOnNhd_sLocalRho_twist`, `analyticAt_sLocalRho_half_add_mul_I`,
   `analyticOnNhd_iteratedDeriv_sLocalRho_twist`), sharp vertical-line higher-derivative upper
   bounds $O_\sigma(\lvert\tau\rvert^{[F : \mathbb{Q}](\sigma - 1/2)} (\log \lvert\tau\rvert)^k)$
   and specializations (`exists_iteratedDeriv_sLocalRho_twist_bound`,
   `exists_iteratedDeriv_sLocalRho_rat_twist_bound`,
   `exists_iteratedDeriv_sLocalRho_twist_bound_of_le_half`), matching vertical-line lower bounds
   (`exists_norm_sLocalRho_twist_lower_bound`, `exists_norm_sLocalRho_twist_lower_bound_of_lt_one`),
   and sharpness of the degree factor $[F : \mathbb{Q}]$
   (`not_exists_sLocalRho_bound_sub_half_of_finrank_gt_one`).
2. **Bridge to `TauCeti.GlobalNumberFields.HeckeCharacter` and concrete witnesses**: restriction
   `sLocalCharOfHecke` of a global Hecke character to `SLocalIdeles F S_f`, compatibility with real,
   complex, and finite local components and conductor exponents, preservation of unitarity,
   evaluation at `negOneSLocalIdele` for characters unramified outside $S_f$, closed-form
   evaluation on $\mathbb{Q}$ at $S_f = \{2\}$, and degree-$2$ upper and sharpness bounds on
   $\mathbb{Q}(\zeta_4)$.

## Main declarations

* `NumberField.IdelicZeta.sLocalRho`, `NumberField.IdelicZeta.sLocalRho_def`,
  `NumberField.IdelicZeta.sLocalRho_mul_dual`, `NumberField.IdelicZeta.sLocalRho_twist_mul_dual`,
  `NumberField.IdelicZeta.star_sLocalRho`, `NumberField.IdelicZeta.norm_sLocalRho_half_add_mul_I`,
  `NumberField.IdelicZeta.sLocalRho_half_add_mul_I_ne_zero`: the $S$-local $\rho_S$-factor,
  functional equation, conjugation law, and critical-line unitarity.
* `NumberField.IdelicZeta.analyticOnNhd_sLocalRho_twist`,
  `NumberField.IdelicZeta.analyticAt_sLocalRho_half_add_mul_I`,
  `NumberField.IdelicZeta.analyticOnNhd_iteratedDeriv_sLocalRho_twist`,
  `NumberField.IdelicZeta.exists_iteratedDeriv_sLocalRho_twist_bound`,
  `NumberField.IdelicZeta.exists_iteratedDeriv_sLocalRho_rat_twist_bound`,
  `NumberField.IdelicZeta.exists_iteratedDeriv_sLocalRho_twist_bound_of_le_half`,
  `NumberField.IdelicZeta.exists_norm_sLocalRho_twist_lower_bound`,
  `NumberField.IdelicZeta.exists_norm_sLocalRho_twist_lower_bound_of_lt_one`,
  `NumberField.IdelicZeta.not_exists_sLocalRho_bound_sub_half_of_finrank_gt_one`: holomorphy and
  sharp vertical-line higher-derivative asymptotics.
* `NumberField.IdelicZeta.sLocalCharOfHecke`,
  `NumberField.IdelicZeta.sLocalRealComp_sLocalCharOfHecke`,
  `NumberField.IdelicZeta.sLocalComplexComp_sLocalCharOfHecke`,
  `NumberField.IdelicZeta.sLocalFiniteComp_sLocalCharOfHecke`,
  `NumberField.IdelicZeta.localCharConductor_finiteComponent`,
  `NumberField.IdelicZeta.isUnitarySLocalChar_sLocalCharOfHecke_of_shift_eq_zero`,
  `NumberField.IdelicZeta.isUnitarySLocalChar_sLocalCharOfHecke_unitaryPart`,
  `NumberField.IdelicZeta.sLocalCharOfHecke_negOne_of_forall_notMem`: bridge from global Hecke
  characters to `SLocalIdeles F S_f`.
* `NumberField.IdelicZeta.sLocalRho_rat_primeTwo_twist_one`,
  `NumberField.IdelicZeta.finrank_cyclotomicFour_eq_two`,
  `NumberField.IdelicZeta.exists_iteratedDeriv_sLocalRho_cyclotomicFour_bound`,
  `NumberField.IdelicZeta.not_exists_sLocalRho_cyclotomicFour_bound_sub_half`: concrete witnesses on
  $\mathbb{Q}$ and $\mathbb{Q}(\zeta_4)$.
-/

public section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion Set TauCeti TauCeti.GlobalNumberFields Topology ValuativeRel
open scoped BigOperators NNReal NumberField

namespace NumberField.IdelicZeta

attribute [local instance] Classical.propDecidable

/-! ### Part 1: The $S$-Local $\rho_S$-Factor: Functional Equation, Unitarity, and Asymptotics -/

section SLocalRho

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

private local instance instFiniteQuotientSLocalRho (v : HeightOneSpectrum (𝓞 F)) :
    Finite (𝓞 F ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot

/-- The $S$-local Tate correcting factor
$\rho_S(c) = \prod_{w \text{ real}} \rho_w(c_w) \cdot \prod_{w \text{ complex}} \rho_w(c_w)
\cdot \prod_{v \in S_f} \rho_v(c_v, \psi_v)$ for `c : SLocalIdeles F S_f →ₜ* ℂˣ`. -/
noncomputable def sLocalRho (c : SLocalIdeles F S_f →ₜ* ℂˣ) : ℂ :=
  (∏ᶠ w : {w : InfinitePlace F // w.IsReal}, localRhoReal (sLocalRealComp c w)) *
    (∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, localRhoComplex (sLocalComplexComp c w)) *
    ∏ v : S_f, localRhoNonarch (canonicalLocalAddChar F v.1)
      (isSmoothUnitaryAddChar_canonicalLocalAddChar F v.1) (sLocalFiniteComp c v)

/-- Defining formula for `sLocalRho`. -/
theorem sLocalRho_def (c : SLocalIdeles F S_f →ₜ* ℂˣ) :
    sLocalRho c =
      (∏ᶠ w : {w : InfinitePlace F // w.IsReal}, localRhoReal (sLocalRealComp c w)) *
        (∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, localRhoComplex (sLocalComplexComp c w)) *
        ∏ v : S_f, localRhoNonarch (canonicalLocalAddChar F v.1)
          (isSmoothUnitaryAddChar_canonicalLocalAddChar F v.1) (sLocalFiniteComp c v) := by rfl

/-- **Functional-equation duality identity for `sLocalRho`**: away from local poles,
$\rho_S(c)\,\rho_S(\hat{c}) = c(-1)$. -/
theorem sLocalRho_mul_dual (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hreal₁ : ∀ w : {w : InfinitePlace F // w.IsReal},
      let p := Multiplicative.toAdd (realUnitsCharacterEquiv.symm (sLocalRealComp c w))
      Gammaℝ (p.1 + p.2.val) ≠ 0)
    (hreal₂ : ∀ w : {w : InfinitePlace F // w.IsReal},
      let p := Multiplicative.toAdd (realUnitsCharacterEquiv.symm (sLocalRealComp c w))
      Gammaℝ (1 - p.1 + p.2.val) ≠ 0)
    (hcplx₁ : ∀ w : {w : InfinitePlace F // w.IsComplex},
      let p := Multiplicative.toAdd (complexUnitsCharacterEquiv.symm (sLocalComplexComp c w))
      Gammaℂ (p.1 / 2 + (p.2.natAbs : ℂ) / 2) ≠ 0)
    (hcplx₂ : ∀ w : {w : InfinitePlace F // w.IsComplex},
      let p := Multiplicative.toAdd (complexUnitsCharacterEquiv.symm (sLocalComplexComp c w))
      Gammaℂ (1 - p.1 / 2 + (p.2.natAbs : ℂ) / 2) ≠ 0)
    (hfin : ∀ v : S_f, ∃ ϖ : (v.1.adicCompletion F)ˣ,
      IsUniformizer (v.1.adicCompletion F) ϖ ∧
        (localCharConductor (sLocalFiniteComp c v) = 0 →
          ((sLocalFiniteComp c v ϖ : ℂˣ) : ℂ) ≠ 1) ∧
        (localCharConductor (sLocalFiniteComp c v) = 0 →
          ((sLocalFiniteComp c v ϖ : ℂˣ) : ℂ) ≠ (Nat.card 𝓀[v.1.adicCompletion F] : ℂ)⁻¹)) :
    sLocalRho c * sLocalRho (dualSLocalChar c) = (c (negOneSLocalIdele F S_f) : ℂ) := by
  rw [sLocalRho_def, sLocalRho_def, apply_negOneSLocalIdele]
  simp only [finprod_eq_prod_of_fintype, sLocalRealComp_dualSLocalChar,
    sLocalComplexComp_dualSLocalChar, sLocalFiniteComp_dualSLocalChar]
  have hr : (∏ w : {w : InfinitePlace F // w.IsReal}, localRhoReal (sLocalRealComp c w)) *
      (∏ w : {w : InfinitePlace F // w.IsReal},
        localRhoReal (dualRealChar (sLocalRealComp c w))) =
      ∏ w : {w : InfinitePlace F // w.IsReal}, (sLocalRealComp c w (-1) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ localRhoReal_mul_dual _ (hreal₁ w) (hreal₂ w)
  have hc : (∏ w : {w : InfinitePlace F // w.IsComplex}, localRhoComplex (sLocalComplexComp c w)) *
      (∏ w : {w : InfinitePlace F // w.IsComplex},
        localRhoComplex (dualComplexChar (sLocalComplexComp c w))) =
      ∏ w : {w : InfinitePlace F // w.IsComplex}, (sLocalComplexComp c w (-1) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ localRhoComplex_mul_dual _ (hcplx₁ w) (hcplx₂ w)
  have hf : (∏ v : S_f, localRhoNonarch (canonicalLocalAddChar F v.1)
        (isSmoothUnitaryAddChar_canonicalLocalAddChar F v.1) (sLocalFiniteComp c v)) *
      (∏ v : S_f, localRhoNonarch (canonicalLocalAddChar F v.1)
        (isSmoothUnitaryAddChar_canonicalLocalAddChar F v.1)
        (dualNonarchChar (sLocalFiniteComp c v))) =
      ∏ v : S_f, (sLocalFiniteComp c v (-1) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    obtain ⟨ϖ, hϖ, h1, h2⟩ := hfin v
    exact localRhoNonarch_mul_dual _ _ _ hϖ h1 h2
  calc _ = ((∏ w, localRhoReal (sLocalRealComp c w)) *
              ∏ w, localRhoReal (dualRealChar (sLocalRealComp c w))) *
            ((∏ w, localRhoComplex (sLocalComplexComp c w)) *
              ∏ w, localRhoComplex (dualComplexChar (sLocalComplexComp c w))) *
            ((∏ v : S_f, localRhoNonarch _ _ (sLocalFiniteComp c v)) *
              ∏ v : S_f, localRhoNonarch _ _ (dualNonarchChar (sLocalFiniteComp c v))) := by ring
    _ = _ := by rw [hr, hc, hf]

/-- **Critical-strip functional-equation duality identity**: for any unitary $S$-local character
`χ` and any $s \in \mathbb{C}$ with $0 < \mathrm{Re}(s) < 1$,
$\rho_S(\chi \lvert\cdot\rvert_{F,S}^s)\,\rho_S(\widehat{\chi \lvert\cdot\rvert_{F,S}^s}) =
(\chi \lvert\cdot\rvert_{F,S}^s)(-1) = \chi(-1)$. -/
theorem sLocalRho_twist_mul_dual {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    sLocalRho (twistSLocalChar χ s) * sLocalRho (dualSLocalChar (twistSLocalChar χ s)) =
      (twistSLocalChar χ s (negOneSLocalIdele F S_f) : ℂ) := by
  rw [sLocalRho_def, sLocalRho_def, apply_negOneSLocalIdele]
  simp only [finprod_eq_prod_of_fintype, sLocalRealComp_dualSLocalChar,
    sLocalComplexComp_dualSLocalChar, sLocalFiniteComp_dualSLocalChar,
    sLocalRealComp_twistSLocalChar, sLocalComplexComp_twistSLocalChar,
    sLocalFiniteComp_twistSLocalChar]
  have hr : (∏ w : {w : InfinitePlace F // w.IsReal},
        localRhoReal (twistRealChar (sLocalRealComp χ w) s)) *
      (∏ w : {w : InfinitePlace F // w.IsReal},
        localRhoReal (dualRealChar (twistRealChar (sLocalRealComp χ w) s))) =
      ∏ w : {w : InfinitePlace F // w.IsReal},
        (twistRealChar (sLocalRealComp χ w) s (-1) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦
      localRhoReal_twist_mul_dual (hχ.norm_realComp w) hs0 hs1
  have hc : (∏ w : {w : InfinitePlace F // w.IsComplex},
        localRhoComplex (twistComplexChar (sLocalComplexComp χ w) s)) *
      (∏ w : {w : InfinitePlace F // w.IsComplex},
        localRhoComplex (dualComplexChar (twistComplexChar (sLocalComplexComp χ w) s))) =
      ∏ w : {w : InfinitePlace F // w.IsComplex},
        (twistComplexChar (sLocalComplexComp χ w) s (-1) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦
      localRhoComplex_twist_mul_dual (hχ.norm_complexComp w) hs0 hs1
  have hf : (∏ v : S_f, localRhoNonarch (canonicalLocalAddChar F v.1)
        (isSmoothUnitaryAddChar_canonicalLocalAddChar F v.1)
        (twistNonarchChar (sLocalFiniteComp χ v) s)) *
      (∏ v : S_f, localRhoNonarch (canonicalLocalAddChar F v.1)
        (isSmoothUnitaryAddChar_canonicalLocalAddChar F v.1)
        (dualNonarchChar (twistNonarchChar (sLocalFiniteComp χ v) s))) =
      ∏ v : S_f, (twistNonarchChar (sLocalFiniteComp χ v) s (-1) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hu : (-1 : (v.1.adicCompletion F)ˣ) ∈ unitFiltration (v.1.adicCompletion F) 0 := by
      rw [mem_unitFiltration_zero, Units.val_neg, Units.val_one, Valuation.map_neg, map_one]
    rw [twistNonarchChar_apply, nonarchNormCpow_apply_of_mem_unitFiltration_zero s hu, mul_one]
    exact localRhoNonarch_twist_mul_dual _ _ _ (hχ.norm_finiteComp v) hs0 hs1
  calc _ = ((∏ w, localRhoReal (twistRealChar (sLocalRealComp χ w) s)) *
              ∏ w, localRhoReal (dualRealChar (twistRealChar (sLocalRealComp χ w) s))) *
            ((∏ w, localRhoComplex (twistComplexChar (sLocalComplexComp χ w) s)) *
              ∏ w, localRhoComplex (dualComplexChar (twistComplexChar (sLocalComplexComp χ w) s))) *
            ((∏ v : S_f, localRhoNonarch _ _ (twistNonarchChar (sLocalFiniteComp χ v) s)) *
              ∏ v : S_f, localRhoNonarch _ _
                (dualNonarchChar (twistNonarchChar (sLocalFiniteComp χ v) s))) := by ring
    _ = _ := by rw [hr, hc, hf]

/-- **Unconditional conjugation law for `sLocalRho`**:
$\overline{\rho_S(c)} = c(-1)\,\rho_S(\bar{c})$ for every `c : SLocalIdeles F S_f →ₜ* ℂˣ`. -/
theorem star_sLocalRho (c : SLocalIdeles F S_f →ₜ* ℂˣ) :
    star (sLocalRho c) = (c (negOneSLocalIdele F S_f) : ℂ) * sLocalRho (conjSLocalChar c) := by
  rw [sLocalRho_def, sLocalRho_def, apply_negOneSLocalIdele]
  simp only [finprod_eq_prod_of_fintype, star_mul', star_prod, sLocalRealComp_conjSLocalChar,
    sLocalComplexComp_conjSLocalChar, sLocalFiniteComp_conjSLocalChar]
  simp_rw [star_localRhoReal, star_localRhoComplex, star_localRhoNonarch, Finset.prod_mul_distrib]
  ring

/-- **Critical-line unitarity of `sLocalRho`**: for any unitary $S$-local character `χ` and any
$t \in \mathbb{R}$, $\lVert \rho_S(\chi \lvert\cdot\rvert_{F,S}^{1/2 + it}) \rVert = 1$. -/
theorem norm_sLocalRho_half_add_mul_I {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) (t : ℝ) :
    ‖sLocalRho (twistSLocalChar χ (1 / 2 + (t : ℂ) * I))‖ = 1 := by
  rw [sLocalRho_def]
  simp only [finprod_eq_prod_of_fintype, norm_mul, norm_prod, sLocalRealComp_twistSLocalChar,
    sLocalComplexComp_twistSLocalChar, sLocalFiniteComp_twistSLocalChar]
  rw [Finset.prod_eq_one (fun w _ ↦ norm_localRhoReal_half_add_mul_I (hχ.norm_realComp w) t),
    Finset.prod_eq_one (fun w _ ↦ norm_localRhoComplex_half_add_mul_I (hχ.norm_complexComp w) t),
    Finset.prod_eq_one (fun v _ ↦
      norm_localRhoNonarch_half_add_mul_I _ _ _ (hχ.norm_finiteComp v) t),
    mul_one, mul_one]

/-- On the critical line $\mathrm{Re}(s) = 1/2$, `sLocalRho (twistSLocalChar χ s)` never vanishes
for unitary `χ`. -/
theorem sLocalRho_half_add_mul_I_ne_zero {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) (t : ℝ) :
    sLocalRho (twistSLocalChar χ (1 / 2 + (t : ℂ) * I)) ≠ 0 :=
  norm_ne_zero_iff.mp <| by rw [norm_sLocalRho_half_add_mul_I hχ t]; exact one_ne_zero

/-- **Holomorphy of `s ↦ sLocalRho (twistSLocalChar χ s)` on $\mathrm{Re}(s) > 0$** for any
unitary $S$-local character `χ`. -/
theorem analyticOnNhd_sLocalRho_twist {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) :
    AnalyticOnNhd ℂ (fun s ↦ sLocalRho (twistSLocalChar χ s)) {s : ℂ | 0 < s.re} := by
  have heq : (fun s ↦ sLocalRho (twistSLocalChar χ s)) = fun s ↦
      (∏ w : {w : InfinitePlace F // w.IsReal},
        localRhoReal (twistRealChar (sLocalRealComp χ w) s)) *
      (∏ w : {w : InfinitePlace F // w.IsComplex},
        localRhoComplex (twistComplexChar (sLocalComplexComp χ w) s)) *
      (∏ v : S_f, localRhoNonarch (canonicalLocalAddChar F v.1)
        (isSmoothUnitaryAddChar_canonicalLocalAddChar F v.1)
        (twistNonarchChar (sLocalFiniteComp χ v) s)) := funext fun s ↦ by
    simp [sLocalRho_def, finprod_eq_prod_of_fintype]
  rw [heq]
  exact ((Finset.analyticOnNhd_fun_prod _ fun w _ ↦
      analyticOnNhd_localRhoReal_twist (hχ.norm_realComp w)).mul
    (Finset.analyticOnNhd_fun_prod _ fun w _ ↦
      analyticOnNhd_localRhoComplex_twist (hχ.norm_complexComp w))).mul
    (Finset.analyticOnNhd_fun_prod _ fun v _ ↦
      analyticOnNhd_localRhoNonarch_twist _ _ _ (hχ.norm_finiteComp v))

/-- **Regularity on the critical line $\mathrm{Re}(s) = 1/2$**:
`s ↦ sLocalRho (twistSLocalChar χ s)` is complex analytic at $1/2 + it$ for unitary `χ`. -/
theorem analyticAt_sLocalRho_half_add_mul_I {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) (t : ℝ) :
    AnalyticAt ℂ (fun s ↦ sLocalRho (twistSLocalChar χ s)) (1 / 2 + (t : ℂ) * I) :=
  analyticOnNhd_sLocalRho_twist hχ _ (by simp)

/-- **Holomorphy of all $k$-th derivatives on $\mathrm{Re}(s) > 0$** for unitary `χ`. -/
theorem analyticOnNhd_iteratedDeriv_sLocalRho_twist {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) (k : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv k fun s ↦ sLocalRho (twistSLocalChar χ s))
      {s : ℂ | 0 < s.re} := by
  rw [iteratedDeriv_eq_iterate]
  exact (analyticOnNhd_sLocalRho_twist hχ).iterated_deriv k

/-- **Vertical-line higher-derivative asymptotic bound for `sLocalRho`**: for any number field $F$,
finite place set $S_f$, unitary character $\chi \in \widehat{J_{F,S}}$, real $\sigma > 0$, and
$k \in \mathbb{N}$, the $k$-th derivative at $s = \sigma + i\tau$ is bounded by
$C\,\lvert\tau\rvert^{[F : \mathbb{Q}](\sigma - 1/2)}\,(\log \lvert\tau\rvert)^k$ for
$\lvert\tau\rvert \ge 2$. -/
theorem exists_iteratedDeriv_sLocalRho_twist_bound {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun s ↦ sLocalRho (twistSLocalChar χ s)) (σ + τ * I)‖ ≤
        C * |τ| ^ ((Module.finrank ℚ F : ℝ) * (σ - 1 / 2)) * (Real.log |τ|) ^ k := by
  let fReal : ℂ → ℂ := fun s ↦ ∏ w : {w : InfinitePlace F // w.IsReal},
    localRhoReal (twistRealChar (sLocalRealComp χ w) s)
  let fCplx : ℂ → ℂ := fun s ↦ ∏ w : {w : InfinitePlace F // w.IsComplex},
    localRhoComplex (twistComplexChar (sLocalComplexComp χ w) s)
  let fFin : ℂ → ℂ := fun s ↦ ∏ v : S_f, localRhoNonarch (canonicalLocalAddChar F v.1)
    (isSmoothUnitaryAddChar_canonicalLocalAddChar F v.1)
    (twistNonarchChar (sLocalFiniteComp χ v) s)
  have hfReal_an : AnalyticOnNhd ℂ fReal {s : ℂ | 0 < s.re} :=
    Finset.analyticOnNhd_fun_prod _ fun w _ ↦ analyticOnNhd_localRhoReal_twist (hχ.norm_realComp w)
  have hfCplx_an : AnalyticOnNhd ℂ fCplx {s : ℂ | 0 < s.re} :=
    Finset.analyticOnNhd_fun_prod _ fun w _ ↦
      analyticOnNhd_localRhoComplex_twist (hχ.norm_complexComp w)
  have hfFin_an : AnalyticOnNhd ℂ fFin {s : ℂ | 0 < s.re} :=
    Finset.analyticOnNhd_fun_prod _ fun v _ ↦
      analyticOnNhd_localRhoNonarch_twist _ _ _ (hχ.norm_finiteComp v)
  have hfReal_bd (j : ℕ) : ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j fReal (σ + τ * I)‖ ≤
        C * |τ| ^ ((nrRealPlaces F : ℝ) * (σ - 1 / 2)) * (Real.log |τ|) ^ j := by
    obtain ⟨C, hC, hbd⟩ := exists_iteratedDeriv_finset_prod_vertical_bound
      (Finset.univ : Finset {w : InfinitePlace F // w.IsReal})
      (fun w s ↦ localRhoReal (twistRealChar (sLocalRealComp χ w) s))
      (fun _ ↦ σ - 1 / 2) hσ
      (fun w _ ↦ analyticOnNhd_localRhoReal_twist (hχ.norm_realComp w))
      (fun w _ m ↦ exists_iteratedDeriv_localRhoReal_twist_bound (hχ.norm_realComp w) hσ m) j
    have hexp : (∑ _w : {w : InfinitePlace F // w.IsReal}, (σ - 1 / 2)) =
        (nrRealPlaces F : ℝ) * (σ - 1 / 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nrRealPlaces]
    exact ⟨C, hC, fun τ hτ ↦ hexp ▸ hbd τ hτ⟩
  have hfCplx_bd (j : ℕ) : ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j fCplx (σ + τ * I)‖ ≤
        C * |τ| ^ ((2 * nrComplexPlaces F : ℝ) * (σ - 1 / 2)) * (Real.log |τ|) ^ j := by
    obtain ⟨C, hC, hbd⟩ := exists_iteratedDeriv_finset_prod_vertical_bound
      (Finset.univ : Finset {w : InfinitePlace F // w.IsComplex})
      (fun w s ↦ localRhoComplex (twistComplexChar (sLocalComplexComp χ w) s))
      (fun _ ↦ 2 * (σ - 1 / 2)) hσ
      (fun w _ ↦ analyticOnNhd_localRhoComplex_twist (hχ.norm_complexComp w))
      (fun w _ m ↦ exists_iteratedDeriv_localRhoComplex_twist_bound (hχ.norm_complexComp w) hσ m) j
    have hexp : (∑ _w : {w : InfinitePlace F // w.IsComplex}, 2 * (σ - 1 / 2)) =
        (2 * nrComplexPlaces F : ℝ) * (σ - 1 / 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nrComplexPlaces]; ring
    exact ⟨C, hC, fun τ hτ ↦ hexp ▸ hbd τ hτ⟩
  have hfFin_bd (j : ℕ) : ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j fFin (σ + τ * I)‖ ≤ C * |τ| ^ (0 : ℝ) * (Real.log |τ|) ^ j := by
    obtain ⟨C, hC, hbd⟩ := exists_iteratedDeriv_finset_prod_vertical_bound
      (Finset.univ : Finset S_f)
      (fun v s ↦ localRhoNonarch (canonicalLocalAddChar F v.1)
        (isSmoothUnitaryAddChar_canonicalLocalAddChar F v.1)
        (twistNonarchChar (sLocalFiniteComp χ v) s))
      (fun _ ↦ (0 : ℝ)) hσ
      (fun v _ ↦ analyticOnNhd_localRhoNonarch_twist _ _ _ (hχ.norm_finiteComp v))
      (fun v _ m ↦ by
        obtain ⟨D, hD, h⟩ :=
          exists_iteratedDeriv_localRhoNonarch_twist_log_bound _ _ _ (hχ.norm_finiteComp v) hσ m
        exact ⟨D, hD, fun τ hτ ↦ by simpa using h τ hτ⟩) j
    have hexp : (∑ _v : S_f, (0 : ℝ)) = 0 := by simp
    exact ⟨C, hC, fun τ hτ ↦ hexp ▸ hbd τ hτ⟩
  let F3 : Fin 3 → ℂ → ℂ := ![fReal, fCplx, fFin]
  let E3 : Fin 3 → ℝ :=
    ![(nrRealPlaces F : ℝ) * (σ - 1 / 2), (2 * nrComplexPlaces F : ℝ) * (σ - 1 / 2), 0]
  obtain ⟨C, hC, hbd⟩ := exists_iteratedDeriv_finset_prod_vertical_bound
    (Finset.univ : Finset (Fin 3)) F3 E3 hσ
    (fun i _ ↦ by fin_cases i <;> assumption)
    (fun i _ j ↦ by fin_cases i; exacts [hfReal_bd j, hfCplx_bd j, hfFin_bd j]) k
  have hfn : (fun s ↦ ∏ i : Fin 3, F3 i s) = fun s ↦ sLocalRho (twistSLocalChar χ s) :=
    funext fun s ↦ by
      rw [Fin.prod_univ_three]
      simp only [F3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sLocalRho_def, finprod_eq_prod_of_fintype, sLocalRealComp_twistSLocalChar,
        sLocalComplexComp_twistSLocalChar, sLocalFiniteComp_twistSLocalChar, fReal, fCplx, fFin]
  have hexp : (∑ i : Fin 3, E3 i) = (Module.finrank ℚ F : ℝ) * (σ - 1 / 2) := by
    have hdeg : (nrRealPlaces F : ℝ) + 2 * (nrComplexPlaces F : ℝ) = (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast card_add_two_mul_card_eq_rank F
    rw [Fin.sum_univ_three]
    simp only [E3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (σ - 1 / 2) * hdeg
  rw [hfn, hexp] at hbd
  exact ⟨C, hC, hbd⟩

/-- **Specialization to $F = \mathbb{Q}$**: since $[\mathbb{Q} : \mathbb{Q}] = 1$, for every
unitary character $\chi$ of $J_{\mathbb{Q},S}$, $\sigma > 0$, and $k \in \mathbb{N}$,
$\partial_s^k \rho_S(\chi \lvert\cdot\rvert_{\mathbb{Q},S}^s)\big|_{s = \sigma + i\tau} =
O_\sigma(\lvert\tau\rvert^{\sigma - 1/2} (\log \lvert\tau\rvert)^k)$. -/
theorem exists_iteratedDeriv_sLocalRho_rat_twist_bound
    {S_f : Finset (HeightOneSpectrum (𝓞 ℚ))} {χ : SLocalIdeles ℚ S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun s ↦ sLocalRho (twistSLocalChar χ s)) (σ + τ * I)‖ ≤
        C * |τ| ^ (σ - 1 / 2) * (Real.log |τ|) ^ k := by
  simpa [Module.finrank_self] using exists_iteratedDeriv_sLocalRho_twist_bound hχ hσ k

/-- For $0 < \sigma \le 1/2$, $[F : \mathbb{Q}] \ge 1$ makes
$\lvert\tau\rvert^{[F : \mathbb{Q}](\sigma - 1/2)} \le \lvert\tau\rvert^{\sigma - 1/2}$, so the
exponent $\sigma - 1/2$ holds over every number field $F$ in the left half of the critical strip. -/
theorem exists_iteratedDeriv_sLocalRho_twist_bound_of_le_half {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) {σ : ℝ} (hσ : 0 < σ) (hσ_half : σ ≤ 1 / 2) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun s ↦ sLocalRho (twistSLocalChar χ s)) (σ + τ * I)‖ ≤
        C * |τ| ^ (σ - 1 / 2) * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC, hbd⟩ := exists_iteratedDeriv_sLocalRho_twist_bound hχ hσ k
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  refine ⟨C, hC, fun τ hτ ↦ (hbd τ hτ).trans ?_⟩
  have hrpow : |τ| ^ ((Module.finrank ℚ F : ℝ) * (σ - 1 / 2)) ≤ |τ| ^ (σ - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have hlog : 0 ≤ (Real.log |τ|) ^ k := pow_nonneg (Real.log_nonneg (by linarith)) k
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hC.le) hlog

private lemma finset_prod_lower_bound {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (e : ι → ℝ)
    (h : ∀ i ∈ s, ∃ T ≥ (2 : ℝ), ∃ c > 0, ∀ τ : ℝ, T ≤ |τ| → c * |τ| ^ (e i) ≤ g i τ) :
    ∃ T ≥ (2 : ℝ), ∃ c > 0, ∀ τ : ℝ, T ≤ |τ| →
      c * |τ| ^ (∑ i ∈ s, e i) ≤ ∏ i ∈ s, g i τ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨2, le_rfl, 1, one_pos, fun τ _ ↦ by simp⟩
  | insert a s ha ih =>
    obtain ⟨T₁, hT₁, c₁, hc₁, h1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨T₂, hT₂, c₂, hc₂, h2⟩ := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), c₁ * c₂, mul_pos hc₁ hc₂, fun τ hτ ↦ ?_⟩
    have hτ2 : (2 : ℝ) ≤ |τ| := hT₁.trans ((le_max_left T₁ T₂).trans hτ)
    have hb1 := h1 τ ((le_max_left T₁ T₂).trans hτ)
    have hb2 := h2 τ ((le_max_right T₁ T₂).trans hτ)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Real.rpow_add (by linarith)]
    calc c₁ * c₂ * (|τ| ^ e a * |τ| ^ (∑ i ∈ s, e i))
        = (c₁ * |τ| ^ e a) * (c₂ * |τ| ^ (∑ i ∈ s, e i)) := by ring
      _ ≤ g a τ * ∏ i ∈ s, g i τ :=
          mul_le_mul hb1 hb2 (mul_nonneg hc₂.le (Real.rpow_nonneg (abs_nonneg τ) _))
            ((mul_pos hc₁ (Real.rpow_pos_of_pos (by linarith) _)).le.trans hb1)

/-- **Asymptotic vertical-line lower bound for `sLocalRho`**: for any unitary `χ` and any
$\sigma > 0$ with $\sigma \ne 1$, the norm at $s = \sigma + i\tau$ is bounded below by
$c\,\lvert\tau\rvert^{[F : \mathbb{Q}](\sigma - 1/2)}$ for all sufficiently large
$\lvert\tau\rvert$. -/
theorem exists_norm_sLocalRho_twist_lower_bound {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    ∃ T ≥ (2 : ℝ), ∃ c > 0, ∀ τ : ℝ, T ≤ |τ| →
      c * |τ| ^ ((Module.finrank ℚ F : ℝ) * (σ - 1 / 2)) ≤
        ‖sLocalRho (twistSLocalChar χ (σ + τ * I))‖ := by
  obtain ⟨T₁, hT₁, c₁, hc₁, hb1⟩ := finset_prod_lower_bound
    (Finset.univ : Finset {w : InfinitePlace F // w.IsReal})
    (fun w τ ↦ ‖localRhoReal (twistRealChar (sLocalRealComp χ w) (σ + τ * I))‖)
    (fun _ ↦ σ - 1 / 2)
    (fun w _ ↦ exists_norm_localRhoReal_twist_lower_bound (hχ.norm_realComp w) σ)
  obtain ⟨T₂, hT₂, c₂, hc₂, hb2⟩ := finset_prod_lower_bound
    (Finset.univ : Finset {w : InfinitePlace F // w.IsComplex})
    (fun w τ ↦ ‖localRhoComplex (twistComplexChar (sLocalComplexComp χ w) (σ + τ * I))‖)
    (fun _ ↦ 2 * (σ - 1 / 2))
    (fun w _ ↦ exists_norm_localRhoComplex_twist_lower_bound (hχ.norm_complexComp w) σ)
  obtain ⟨T₃, hT₃, c₃, hc₃, hb3⟩ := finset_prod_lower_bound
    (Finset.univ : Finset S_f)
    (fun v τ ↦ ‖localRhoNonarch (canonicalLocalAddChar F v.1)
      (isSmoothUnitaryAddChar_canonicalLocalAddChar F v.1)
      (twistNonarchChar (sLocalFiniteComp χ v) (σ + τ * I))‖)
    (fun _ ↦ (0 : ℝ))
    (fun v _ ↦ by
      obtain ⟨c₀, hc₀, h⟩ :=
        exists_lower_bound_localRhoNonarch_twist _ _ _ (hχ.norm_finiteComp v) hσ hσ1
      exact ⟨2, le_rfl, c₀, hc₀, fun τ _ ↦ by simpa using h τ⟩)
  set T := max (max T₁ T₂) T₃
  refine ⟨T, hT₁.trans ((le_max_left T₁ T₂).trans (le_max_left _ _)),
    c₁ * c₂ * c₃, mul_pos (mul_pos hc₁ hc₂) hc₃, fun τ hτ ↦ ?_⟩
  have hτ2 : (2 : ℝ) ≤ |τ| := hT₁.trans (((le_max_left T₁ T₂).trans (le_max_left _ _)).trans hτ)
  have h1 := hb1 τ (((le_max_left T₁ T₂).trans (le_max_left _ _)).trans hτ)
  have h2 := hb2 τ (((le_max_right T₁ T₂).trans (le_max_left _ _)).trans hτ)
  have h3 := hb3 τ ((le_max_right _ _).trans hτ)
  have hdeg : (nrRealPlaces F : ℝ) + 2 * (nrComplexPlaces F : ℝ) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast card_add_two_mul_card_eq_rank F
  have hexp1 : (∑ _w : {w : InfinitePlace F // w.IsReal}, (σ - 1 / 2)) =
      (nrRealPlaces F : ℝ) * (σ - 1 / 2) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nrRealPlaces]
  have hexp2 : (∑ _w : {w : InfinitePlace F // w.IsComplex}, 2 * (σ - 1 / 2)) =
      2 * (nrComplexPlaces F : ℝ) * (σ - 1 / 2) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nrComplexPlaces]; ring
  have hexp3 : (∑ _v : S_f, (0 : ℝ)) = 0 := by simp
  rw [hexp1] at h1; rw [hexp2] at h2; rw [hexp3, Real.rpow_zero, mul_one] at h3
  rw [sLocalRho_def]
  simp only [finprod_eq_prod_of_fintype, norm_mul, norm_prod, sLocalRealComp_twistSLocalChar,
    sLocalComplexComp_twistSLocalChar, sLocalFiniteComp_twistSLocalChar]
  have hrp1 : 0 ≤ c₁ * |τ| ^ ((nrRealPlaces F : ℝ) * (σ - 1 / 2)) :=
    mul_nonneg hc₁.le (Real.rpow_nonneg (abs_nonneg τ) _)
  have hrp2 : 0 ≤ c₂ * |τ| ^ (2 * (nrComplexPlaces F : ℝ) * (σ - 1 / 2)) :=
    mul_nonneg hc₂.le (Real.rpow_nonneg (abs_nonneg τ) _)
  calc c₁ * c₂ * c₃ * |τ| ^ ((Module.finrank ℚ F : ℝ) * (σ - 1 / 2))
      = (c₁ * |τ| ^ ((nrRealPlaces F : ℝ) * (σ - 1 / 2))) *
          (c₂ * |τ| ^ (2 * (nrComplexPlaces F : ℝ) * (σ - 1 / 2))) * c₃ := by
        rw [show (Module.finrank ℚ F : ℝ) * (σ - 1 / 2) =
            (nrRealPlaces F : ℝ) * (σ - 1 / 2) + 2 * (nrComplexPlaces F : ℝ) * (σ - 1 / 2) by
          linear_combination -(σ - 1 / 2) * hdeg, Real.rpow_add (by linarith)]
        ring
    _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 hrp2 (hrp1.trans h1)) h3 hc₃.le
          (mul_nonneg (hrp1.trans h1) (hrp2.trans h2))

/-- **Full vertical-line lower bound inside the critical strip** ($0 < \sigma < 1$, all
$\lvert\tau\rvert \ge 2$). -/
theorem exists_norm_sLocalRho_twist_lower_bound_of_lt_one {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ c > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      c * |τ| ^ ((Module.finrank ℚ F : ℝ) * (σ - 1 / 2)) ≤
        ‖sLocalRho (twistSLocalChar χ (σ + τ * I))‖ := by
  obtain ⟨T, hT2, c₀, hc₀, htail⟩ := exists_norm_sLocalRho_twist_lower_bound hχ hσ hσ1.ne
  set e : ℝ := (Module.finrank ℚ F : ℝ) * (σ - 1 / 2)
  let g : ℝ → ℝ := fun τ ↦ ‖sLocalRho (twistSLocalChar χ (σ + τ * I))‖ / |τ| ^ e
  have hg_cont : ContinuousOn g (Icc (-T) (-2) ∪ Icc 2 T) := by
    refine (ContinuousOn.norm ?_).div
      (continuous_abs.continuousOn.rpow_const fun τ hτ ↦
        Or.inl (abs_pos.mpr (by rcases hτ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)).ne')
      fun τ hτ ↦ (Real.rpow_pos_of_pos
        (abs_pos.mpr (by rcases hτ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)) _).ne'
    exact (analyticOnNhd_sLocalRho_twist hχ).continuousOn.comp
      (f := fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) (by fun_prop : Continuous _).continuousOn
      fun t _ ↦ by simpa using hσ
  have hg_pos : ∀ τ ∈ Icc (-T) (-2) ∪ Icc 2 T, 0 < g τ := fun τ hτ ↦ by
    have hτ0 : τ ≠ 0 := by rcases hτ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hfe := sLocalRho_twist_mul_dual hχ (s := (σ : ℂ) + (τ : ℂ) * I)
      (by simpa using hσ) (by simpa using hσ1)
    have hnz : sLocalRho (twistSLocalChar χ ((σ : ℂ) + (τ : ℂ) * I)) ≠ 0 :=
      left_ne_zero_of_mul (hfe.symm ▸ (twistSLocalChar χ _ _).ne_zero)
    exact div_pos (norm_pos_iff.mpr hnz) (Real.rpow_pos_of_pos (abs_pos.mpr hτ0) _)
  obtain ⟨τ₀, hτ₀, hmin⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMinOn
    ⟨2, Or.inr ⟨le_rfl, hT2⟩⟩ hg_cont
  refine ⟨min c₀ (g τ₀), lt_min hc₀ (hg_pos τ₀ hτ₀), fun τ hτ2 ↦ ?_⟩
  have hpow : 0 < |τ| ^ e := Real.rpow_pos_of_pos (by linarith) _
  rcases le_total |τ| T with hleT | hgeT
  · have hmem : τ ∈ Icc (-T) (-2) ∪ Icc 2 T := (le_total 0 τ).elim
      (fun h ↦ Or.inr ⟨by rwa [abs_of_nonneg h] at hτ2, by rwa [abs_of_nonneg h] at hleT⟩)
      (fun h ↦ Or.inl ⟨by linarith [abs_of_nonpos h], by linarith [abs_of_nonpos h]⟩)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow.le).trans
      ((le_div_iff₀ hpow).mp (hmin hmem))
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow.le).trans (htail τ hgeT)

/-- **Sharpness of the degree factor $[F : \mathbb{Q}]$**: for any number field $F$ with
$[F : \mathbb{Q}] > 1$, any unitary character $\chi \in \widehat{J_{F,S}}$, and any $\sigma > 1/2$
with $\sigma \ne 1$, `sLocalRho (twistSLocalChar χ (σ + iτ))` is *not*
$O(\lvert\tau\rvert^{\sigma - 1/2})$. -/
theorem not_exists_sLocalRho_bound_sub_half_of_finrank_gt_one
    (hd : 1 < Module.finrank ℚ F) {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) {σ : ℝ} (hσ_half : 1 / 2 < σ) (hσ1 : σ ≠ 1) :
    ¬ ∃ C : ℝ, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖sLocalRho (twistSLocalChar χ (σ + τ * I))‖ ≤ C * |τ| ^ (σ - 1 / 2) := by
  rintro ⟨C, hC⟩
  obtain ⟨T, hT2, c, hc, hlo⟩ := exists_norm_sLocalRho_twist_lower_bound hχ (by linarith) hσ1
  set δ : ℝ := ((Module.finrank ℚ F : ℝ) - 1) * (σ - 1 / 2)
  have hd_ge : (2 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by exact_mod_cast hd
  have hδ : 0 < δ := mul_pos (by linarith) (by linarith)
  set M : ℝ := (max C 0 + 1) / c
  have hM : 0 < M := div_pos (by positivity) hc
  set τ : ℝ := max T ((M + 1) ^ (1 / δ))
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by linarith) (hT2.trans (le_max_left _ _))
  have hlo_τ := hlo τ (by rw [abs_of_pos hτ_pos]; exact le_max_left _ _)
  have hhi_τ := hC τ (by rw [abs_of_pos hτ_pos]; exact hT2.trans (le_max_left _ _))
  rw [abs_of_pos hτ_pos] at hlo_τ hhi_τ
  have hcomb : c * τ ^ ((Module.finrank ℚ F : ℝ) * (σ - 1 / 2)) ≤
      max C 0 * τ ^ (σ - 1 / 2) :=
    hlo_τ.trans (hhi_τ.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg hτ_pos.le _)))
  have hsplit : τ ^ ((Module.finrank ℚ F : ℝ) * (σ - 1 / 2)) = τ ^ δ * τ ^ (σ - 1 / 2) := by
    rw [← Real.rpow_add hτ_pos]; congr 1; dsimp [δ]; ring
  rw [hsplit, ← mul_assoc] at hcomb
  have hdiv : c * τ ^ δ ≤ max C 0 :=
    le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hτ_pos _)
  have hle_M : τ ^ δ < M := by rw [lt_div_iff₀ hc, mul_comm]; linarith
  have hge_M : M + 1 ≤ τ ^ δ := by
    have h2 := Real.rpow_le_rpow (by positivity) (le_max_right T ((M + 1) ^ (1 / δ))) hδ.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h2
  linarith

end SLocalRho

/-! ### Part 2: Bridge to `HeckeCharacter` and Concrete Intended-Domain Instantiations -/

section HeckeBridgeAndWitnesses

variable {F : Type*} [Field F] [NumberField F]

private local instance instFiniteQuotientHeckeBridge (v : HeightOneSpectrum (𝓞 F)) :
    Finite (𝓞 F ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot

/-- Restriction of a global Hecke character `χ : HeckeCharacter F` to `SLocalIdeles F S_f` via
`IdeleClassGroup` quotient projection and `sLocalToIdeleGroup F S_f`. -/
noncomputable def sLocalCharOfHecke (S_f : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : HeckeCharacter F) : SLocalIdeles F S_f →ₜ* ℂˣ :=
  χ.comp ⟨(QuotientGroup.mk' _).comp (sLocalToIdeleGroup F S_f).toMonoidHom,
    continuous_quot_mk.comp (sLocalToIdeleGroup F S_f).continuous⟩

@[simp]
theorem sLocalRealComp_sLocalCharOfHecke (S_f : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : HeckeCharacter F) (w : {w : InfinitePlace F // w.IsReal}) :
    sLocalRealComp (sLocalCharOfHecke S_f χ) w = χ.realComponent w :=
  ContinuousMonoidHom.ext fun x ↦ by
    rw [sLocalRealComp_apply]
    change χ (QuotientGroup.mk (sLocalToIdeleGroup F S_f (inlReal w x))) = _
    rw [sLocalToIdeleGroup_inlReal, HeckeCharacter.realComponent_apply,
      HeckeCharacter.infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply]

@[simp]
theorem sLocalComplexComp_sLocalCharOfHecke (S_f : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : HeckeCharacter F) (w : {w : InfinitePlace F // w.IsComplex}) :
    sLocalComplexComp (sLocalCharOfHecke S_f χ) w = χ.complexComponent w :=
  ContinuousMonoidHom.ext fun z ↦ by
    rw [sLocalComplexComp_apply]
    change χ (QuotientGroup.mk (sLocalToIdeleGroup F S_f (inlComplex w z))) = _
    rw [sLocalToIdeleGroup_inlComplex, HeckeCharacter.complexComponent_apply,
      HeckeCharacter.infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply]

@[simp]
theorem sLocalFiniteComp_sLocalCharOfHecke (S_f : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : HeckeCharacter F) (v : S_f) :
    sLocalFiniteComp (sLocalCharOfHecke S_f χ) v = χ.finiteComponent v.1 :=
  ContinuousMonoidHom.ext fun u ↦ by
    rw [sLocalFiniteComp_apply]
    change χ (QuotientGroup.mk (sLocalToIdeleGroup F S_f (inrFinite v u))) = _
    rw [sLocalToIdeleGroup_inrFinite, HeckeCharacter.finiteComponent_apply,
      IdeleClassGroup.ofAdicCompletion_apply]

/-- Compatibility between `localCharConductor` and `HeckeCharacter.conductorExponent` on finite
components of a Hecke character. -/
@[simp]
theorem localCharConductor_finiteComponent (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F)) :
    localCharConductor (χ.finiteComponent v) = χ.conductorExponent v :=
  le_antisymm
    ((localCharConductor_le_iff _ _).mpr ((χ.conductorExponent_le_iff v _).mp le_rfl))
    ((χ.conductorExponent_le_iff v _).mpr fun _ hu ↦
      apply_eq_one_of_mem_unitFiltration_conductor (χ.finiteComponent v) hu)

/-- Restricting a shift-zero (unitary) global Hecke character `χ` yields a unitary $S$-local
character `IsUnitarySLocalChar (sLocalCharOfHecke S_f χ)`. -/
theorem isUnitarySLocalChar_sLocalCharOfHecke_of_shift_eq_zero
    (S_f : Finset (HeightOneSpectrum (𝓞 F))) {χ : HeckeCharacter F} (hχ : χ.shift = 0) :
    IsUnitarySLocalChar (sLocalCharOfHecke S_f χ) :=
  isUnitarySLocalChar_iff.mpr fun _ ↦ (HeckeCharacter.shift_eq_zero_iff χ).mp hχ _

/-- Restricting `χ.unitaryPart` of any global Hecke character `χ` yields a unitary $S$-local
character. -/
theorem isUnitarySLocalChar_sLocalCharOfHecke_unitaryPart
    (S_f : Finset (HeightOneSpectrum (𝓞 F))) (χ : HeckeCharacter F) :
    IsUnitarySLocalChar (sLocalCharOfHecke S_f χ.unitaryPart) :=
  isUnitarySLocalChar_sLocalCharOfHecke_of_shift_eq_zero S_f χ.shift_unitaryPart

/-- When `χ.finiteComponent v (-1) = 1` for every finite place `v ∉ S_f` (in particular whenever
`χ` is unramified outside `S_f`), principal-idele invariance of `χ` on `-1 ∈ Fˣ` gives
`sLocalCharOfHecke S_f χ (negOneSLocalIdele F S_f) = 1`. -/
theorem sLocalCharOfHecke_negOne_of_forall_notMem (S_f : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : HeckeCharacter F) (hunram : ∀ v ∉ S_f, χ.finiteComponent v (-1) = 1) :
    sLocalCharOfHecke S_f χ (negOneSLocalIdele F S_f) = 1 := by
  obtain ⟨𝔪, h𝔪⟩ := χ.exists_modulus_finitePart_eq_one
  set T : Finset (HeightOneSpectrum (𝓞 F)) := 𝔪.support \ S_f
  set zS : IdeleGroup (𝓞 F) F := sLocalToIdeleGroup F S_f (negOneSLocalIdele F S_f)
  set zP : IdeleGroup (𝓞 F) F := IdeleGroup.unitEmbedding (𝓞 F) F (-1)
  set pT : IdeleGroup (𝓞 F) F := ∏ v ∈ T, IdeleGroup.ofAdicCompletion (𝓞 F) F v (-1)
  set w : IdeleGroup (𝓞 F) F := zS * pT * zP⁻¹
  have hw_inf (u : InfinitePlace F) : u.ideleInfiniteCoord w = 1 := by
    simp only [w, zS, zP, pT, map_mul, map_inv, map_prod, ideleInfiniteCoord_ofAdicCompletion,
      Finset.prod_const_one, mul_one, ideleInfiniteCoord_sLocalToIdeleGroup]
    have heq : Units.map (Pi.evalMonoidHom _ u) (negOneSLocalIdele F S_f).1 =
        u.ideleInfiniteCoord (IdeleGroup.unitEmbedding (𝓞 F) F (-1)) := by
      rw [negOneSLocalIdele_def]
      exact ideleInfiniteCoord_eq_fst_ideleGroupToSLocal (IdeleGroup.unitEmbedding (𝓞 F) F (-1)) u
    rw [heq, mul_inv_cancel]
  have hw_fin (v : HeightOneSpectrum (𝓞 F)) :
      v.ideleFiniteCoord w =
        if v ∈ S_f ∪ T then 1 else (-1 : (v.adicCompletion F)ˣ) := by
    simp only [w, zS, zP, pT, map_mul, map_inv, v.ideleFiniteCoord_prod_ofAdicCompletion]
    have hzP : v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 F) F (-1)) = -1 := by
      rw [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding]; exact Units.ext (by simp)
    rw [hzP, inv_neg, inv_one]
    by_cases hvS : v ∈ S_f
    · have hvT : v ∉ T := fun h ↦ (Finset.mem_sdiff.mp h).2 hvS
      have hzS : v.ideleFiniteCoord (sLocalToIdeleGroup F S_f (negOneSLocalIdele F S_f)) = -1 := by
        rw [ideleFiniteCoord_sLocalToIdeleGroup_mem _ ⟨v, hvS⟩, negOneSLocalIdele_def,
          ideleGroupToSLocal_snd]
        exact hzP
      simp [hvS, hvT, hzS]
    · rw [ideleFiniteCoord_sLocalToIdeleGroup_of_notMem _ hvS, one_mul]
      by_cases hvT : v ∈ T <;> simp [hvS, hvT]
  have hw_eq : IdeleGroup.ofFiniteIdele (𝓞 F) F (IdeleGroup.toFiniteIdele (𝓞 F) F w) = w := by
    refine IdeleGroup.ext (fun u ↦ ?_) (fun v ↦ ?_)
    · rw [u.ideleInfiniteCoord_ofFiniteIdele, hw_inf u]
    · exact Units.ext (by
        simp only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
          IdeleGroup.coe_toFiniteIdele])
  have hw_cong : w ∈ ideleCongruenceSubgroup 𝔪 := by
    refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun v _ ↦ ?_, fun v hv ↦ ?_, fun u _ ↦ ?_⟩
    · rw [hw_fin v]; split_ifs <;> simp
    · have hvST : v ∈ S_f ∪ T := by
        by_cases hvS : v ∈ S_f
        · exact Finset.mem_union_left _ hvS
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨(Modulus.mem_support_iff 𝔪 v).mpr hv, hvS⟩)
      rw [hw_fin v, ite_eq_left hvST]; simp
    · rw [hw_inf u.1]; simp
  have hχw : χ (QuotientGroup.mk w) = 1 := by
    have h1 := h𝔪 w hw_cong; rwa [hw_eq] at h1
  have hχpT : χ (QuotientGroup.mk pT) = 1 := by
    simp only [pT, QuotientGroup.mk_prod, map_prod]
    exact Finset.prod_eq_one fun v hvT ↦ by
      have h := hunram v (Finset.mem_sdiff.mp hvT).2
      rwa [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply] at h
  have hχzP : χ (QuotientGroup.mk zP) = 1 := by
    have hmem : zP ∈ IdeleGroup.principalSubgroup (𝓞 F) F := ⟨-1, rfl⟩
    rw [(QuotientGroup.eq_one_iff zP).mpr hmem, map_one]
  change χ (QuotientGroup.mk zS) = 1
  have hdecomp : χ (QuotientGroup.mk w) =
      χ (QuotientGroup.mk zS) * χ (QuotientGroup.mk pT) * (χ (QuotientGroup.mk zP))⁻¹ := by
    simp only [w, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv]
  rw [hχw, hχpT, hχzP, mul_one, inv_one, mul_one] at hdecomp
  exact hdecomp.symm

/-! #### Concrete instantiation 1: $F = \mathbb{Q}$, $S_f = \{2\}$, trivial character -/

/-- Explicit closed-form evaluation of `sLocalRho` on $\mathbb{Q}$ at $S_f = \{2\}$ for the norm
twist $\lvert\cdot\rvert_{\mathbb{Q},\{\infty,2\}}^s$ of the trivial unitary character:
$\rho_{\{\infty,2\}}(\lvert\cdot\rvert^s) = \frac{\Gamma_{\mathbb{R}}(s)}{\Gamma_{\mathbb{R}}(1-s)}
\cdot \frac{1 - 2^{s-1}}{1 - 2^{-s}}$. -/
theorem sLocalRho_rat_primeTwo_twist_one (s : ℂ) :
    sLocalRho (twistSLocalChar (1 : SLocalIdeles ℚ {ratPrimeTwo} →ₜ* ℂˣ) s) =
      (Gammaℝ s / Gammaℝ (1 - s)) *
        ((1 - (2 : ℂ)⁻¹ * ((2 : ℂ) ^ (-s))⁻¹) / (1 - (2 : ℂ) ^ (-s))) := by
  have : IsEmpty {w : InfinitePlace ℚ // w.IsComplex} := ⟨fun ⟨w, hw⟩ ↦
    (InfinitePlace.not_isReal_iff_isComplex.mpr hw)
      (InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim _ _)))⟩
  have huniq : Unique {w : InfinitePlace ℚ // w.IsReal} :=
    { default := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
      uniq := fun ⟨w, _⟩ ↦ Subtype.ext (Subsingleton.elim w Rat.infinitePlace) }
  rw [sLocalRho_def]
  simp only [finprod_eq_prod_of_fintype, sLocalRealComp_twistSLocalChar, sLocalRealComp_one,
    sLocalComplexComp_twistSLocalChar, sLocalComplexComp_one,
    sLocalFiniteComp_twistSLocalChar, sLocalFiniteComp_one,
    Finset.univ_unique (α := {w : InfinitePlace ℚ // w.IsReal}), Finset.prod_singleton,
    Finset.univ_eq_empty (α := {w : InfinitePlace ℚ // w.IsComplex}), Finset.prod_empty, mul_one,
    Finset.univ_unique (α := ({ratPrimeTwo} : Finset _)), Finset.prod_singleton]
  have hreal : localRhoReal (twistRealChar 1 s) = Gammaℝ s / Gammaℝ (1 - s) := by
    have h1 : (1 : ℝˣ →ₜ* ℂˣ) = realUnitsCharacter 0 0 := by
      rw [realUnitsCharacter_zero_right, normCpowCharacter_zero]
    rw [h1, twistRealChar_realUnitsCharacter, zero_add, localRhoReal_realUnitsCharacter]
    simp
  have hfin : localRhoNonarch (canonicalLocalAddChar ℚ ratPrimeTwo)
      (isSmoothUnitaryAddChar_canonicalLocalAddChar ℚ ratPrimeTwo)
      (twistNonarchChar 1 s) =
      (1 - (2 : ℂ)⁻¹ * ((2 : ℂ) ^ (-s))⁻¹) / (1 - (2 : ℂ) ^ (-s)) := by
    obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (ratPrimeTwo.adicCompletion ℚ)
    have hm :
        localCharConductor (twistNonarchChar (K := ratPrimeTwo.adicCompletion ℚ) 1 s) = 0 := by
      rw [localCharConductor_twist]
      exact Nat.eq_zero_of_le_zero ((localCharConductor_le_iff _ 0).mpr fun _ _ ↦ rfl)
    have hc :
        addCharConductor (isSmoothUnitaryAddChar_canonicalLocalAddChar ℚ ratPrimeTwo) = 0 := by
      have hpsi := canonicalLocalAddChar_rat_eq ratPrimeTwo
      have hcond0 := addCharConductor_ratLocalAddChar ratPrimeTwo
      exact (eq_addCharConductor (isSmoothUnitaryAddChar_canonicalLocalAddChar ℚ ratPrimeTwo)
        (fun z hz ↦ by
          rw [hpsi]
          exact apply_eq_one_of_mem_valuationBall_conductor
            (isSmoothUnitaryAddChar_ratLocalAddChar ratPrimeTwo) (hcond0.symm ▸ hz))
        (by
          obtain ⟨x₀, hx₀, hne⟩ := exists_mem_valuationBall_pred_ne_one
            (isSmoothUnitaryAddChar_ratLocalAddChar ratPrimeTwo)
          exact ⟨x₀, hcond0 ▸ hx₀, by rwa [hpsi]⟩)).symm
    have hcard : Nat.card 𝓀[ratPrimeTwo.adicCompletion ℚ] = 2 := natCard_residueField_ratPrimeTwo
    have h1ϖ : (twistNonarchChar (K := ratPrimeTwo.adicCompletion ℚ) 1 s ϖ : ℂ) =
        (2 : ℂ) ^ (-s) := by
      rw [twistNonarchChar_apply]
      change ((1 * nonarchNormCpow (ratPrimeTwo.adicCompletion ℚ) s ϖ : ℂˣ) : ℂ) = _
      rw [one_mul, coe_nonarchNormCpow_of_isUniformizer s hϖ, hcard]
      norm_cast
    rw [localRhoNonarch_eq_of_isUniformizer _ _ _ hϖ, ite_eq_left hm, hc, hcard, h1ϖ]
    simp
  have hdef : ((default : ({ratPrimeTwo} : Finset _)) : HeightOneSpectrum (𝓞 ℚ)) = ratPrimeTwo :=
    Finset.mem_singleton.mp (default : ({ratPrimeTwo} : Finset _)).2
  rw [hreal, hdef, hfin]

/-! #### Concrete instantiation 2: $F = \mathbb{Q}(\zeta_4)$ (`CyclotomicField 4 ℚ`) -/

/-- The 4th cyclotomic field $\mathbb{Q}(\zeta_4) \simeq \mathbb{Q}(i)$ has degree $2$ over
$\mathbb{Q}$. -/
theorem finrank_cyclotomicFour_eq_two : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 4))]
  decide

/-- Concrete instantiation of the degree-$2$ vertical-line derivative bound on
$\mathbb{Q}(\zeta_4)$: all $k$-th derivatives of $\rho_\infty(\lvert\cdot\rvert^s)$ on
$\mathrm{Re}(s) = \sigma > 0$ are
$O_\sigma(\lvert\tau\rvert^{2(\sigma - 1/2)} (\log \lvert\tau\rvert)^k)$. -/
theorem exists_iteratedDeriv_sLocalRho_cyclotomicFour_bound {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun s ↦ sLocalRho
        (twistSLocalChar (1 : SLocalIdeles (CyclotomicField 4 ℚ) ∅ →ₜ* ℂˣ) s)) (σ + τ * I)‖ ≤
        C * |τ| ^ (2 * (σ - 1 / 2)) * (Real.log |τ|) ^ k := by
  simpa [finrank_cyclotomicFour_eq_two] using
    exists_iteratedDeriv_sLocalRho_twist_bound
      (isUnitarySLocalChar_one (F := CyclotomicField 4 ℚ) (S_f := ∅)) hσ k

/-- Concrete sharpness witness on $\mathbb{Q}(\zeta_4)$ at $\sigma = 3/4$: the degree-independent
exponent $\sigma - 1/2 = 1/4$ fails for $\rho_\infty(\lvert\cdot\rvert^s)$, confirming that the
factor $[F : \mathbb{Q}] = 2$ in `exists_iteratedDeriv_sLocalRho_twist_bound` is sharp. -/
theorem not_exists_sLocalRho_cyclotomicFour_bound_sub_half :
    ¬ ∃ C : ℝ, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖sLocalRho (twistSLocalChar (1 : SLocalIdeles (CyclotomicField 4 ℚ) ∅ →ₜ* ℂˣ)
        ((3 / 4 : ℝ) + τ * I))‖ ≤ C * |τ| ^ ((3 / 4 : ℝ) - 1 / 2) :=
  not_exists_sLocalRho_bound_sub_half_of_finrank_gt_one
    (by rw [finrank_cyclotomicFour_eq_two]; decide)
    isUnitarySLocalChar_one (by norm_num) (by norm_num)

end HeckeBridgeAndWitnesses

end NumberField.IdelicZeta
