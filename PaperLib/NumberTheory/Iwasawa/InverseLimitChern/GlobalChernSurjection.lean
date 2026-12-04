module

public import PaperLib.Algebra.KTheory.MatsumotoPresentation
public import PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol.SymbolSynthesis
public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.BrauerTorsionKernel
public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.CoprimeGaloisDescent
public import PaperLib.NumberTheory.Iwasawa.InverseLimitChern.PadicInflationInjective
public import TauCeti.FieldTheory.Kummer.Cyclic
public import TauCeti.FieldTheory.Kummer.Extension
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
public import TauCeti.NumberTheory.ClassFieldTheory.Local.CyclicClass
public import TauCeti.NumberTheory.Cyclotomic.Adjoin
public import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
public import TauCeti.NumberTheory.RamificationInertia.NumberField
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex

/-!
# Cyclotomic Kummer Surjectivity, Prime-Power Galois Symbols, and $\ell$-Adic Chern Descent

Following J. Tate (*Invent. Math.* **36** (1976), 257–274, §§2–3 and Theorems 3.1–3.2) and
C. Soulé (*Invent. Math.* **55** (1979), 251–295, §§II–III), this module establishes:

* **Cyclotomic Kummer single-symbol surjectivity at odd exponent $m$**: over any number field $E$
  containing a primitive $m$-th root of unity $\zeta \in E$ for odd $m \ge 1$, every
  $x \in \mathrm{Br}(E)[m]$ equals a single Kummer Brauer class $(a, b)_\zeta$ and every class in
  $H^2(G_E, \mu_m^{\otimes 2})$ is hit by a single Milnor symbol under `tateGaloisSymbolMod`.
* **Unconditional prime-power Galois symbol surjectivity over arbitrary number fields**: over any
  number field $F$ and odd prime $\ell \ne 2$, simultaneous base-field uniformizer selection and
  Tate's projection formula yield single-symbol surjectivity at level $1$, and discrete $2$-cocycle
  Bockstein induction promotes surjectivity unconditionally to all prime powers $\ell^n$.
* **$\ell$-Adic inflation pullback Chern descent & Nakayama surjectivity**: unconditional
  injectivity of $H^2(G_{F, S}, \mathbb{Z}_\ell(2)) \hookrightarrow H^2(G_F, \mathbb{Z}_\ell(2))$
  uniquely descends any global Chern homomorphism landing in the inflation image, and automatic
  $\ell^a$-torsion on finite $\mathbb{Z}_\ell$-modules upgrades mod-$\ell$ generation to full
  surjectivity onto $H^2(G_{F, S_\ell}, \mathbb{Z}_\ell(2))$.
* **Concrete rational producers & $\ell = 2$ sharpness**: prime-power surjectivity over $\mathbb{Q}$
  at $\ell = 3, 5$, cubic single-symbol realization over $\mathbb{Q}(\mu_3)$, and dyadic archimedean
  sharpness over $\mathbb{Q}$.

## Main declarations

* `cyclotomicUntwistH2Equiv`, `sBrauerKummerToBr_cyclotomicUntwistH2Equiv_tateGaloisSymbolMod`,
  `exists_left_unit_kummerBrauerClass_eq_of_odd`, `exists_kummerBrauerClass_of_isPrimitiveRoot_odd`,
  `exists_milnorSymbMod_tateGaloisSymbolMod_of_isPrimitiveRoot_odd`,
  `surjective_tateGaloisSymbolMod_of_isPrimitiveRoot_odd`,
  `surjective_cyclotomic_tateGaloisSymbolMod_prime_pow`.
* `muTensorTwoH2Cor_muTensorTwoH2Res`, `exists_milnorSymb_tateGaloisSymbol_prime_of_ne_two`,
  `exists_explicitCoeff2_eq_of_discrete_shortExact`, `muTensorTwoPrimeBocksteinIncl`,
  `muTensorTwoPrimeBocksteinIncl_transition`,
  `explicitCoeff2_muTensorTwoPrimeBocksteinIncl_tateGaloisSymbol`,
  `surjective_tateGaloisSymbol_prime_pow`, `surjective_tateGaloisSymbolMod_prime_pow`,
  `algebraicK2TateSymbol`, `algebraicK2TateSymbol_milnorSym`,
  `surjective_algebraicK2TateSymbol_prime_pow`.
* `injectiveInflationPullbackHom`, `inf_injectiveInflationPullbackHom`,
  `injectiveInflationPullbackHom_unique`, `sRamifiedChernPullback`,
  `sRamifiedPadicInflation_sRamifiedChernPullback`, `unramifiedOutsideChernPullback`,
  `padicTateTwistInflation_unramifiedOutsideChernPullback`, `padicTateTwistScaleHom`,
  `padicTateTwistH2Scale`, `padicTateTwistH2Module`,
  `exists_pow_nsmul_eq_zero_of_finite_padicModule`,
  `surjective_of_finite_padicModule_of_mod_prime`,
  `surjective_padicTateTwistH2_of_finite_of_mod_prime`,
  `surjective_injectiveInflationPullbackHom_of_finite_of_mod_prime`,
  `surjective_sRamifiedChern_primesAbove_of_padicInflation`,
  `surjective_etaleChern_primesAbove_of_padicInflation`,
  `rat_prime_pow_galoisSymbol_and_cubic_symbol`,
  `rat_dyadic_archimedean_sharpness_and_nakayama`.
-/

public section

open PaperLib.Algebra.KTheory
noncomputable section

open PaperLib.Algebra.KTheory PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol
open PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity IsDedekindDomain IntermediateField
open NumberField Polynomial TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open scoped AdicCompletionExtension PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol
open scoped IntermediateField NumberField Topology WithZero

namespace PaperLib.NumberTheory.Iwasawa.InverseLimitChern

universe u

private theorem exists_isPrimitiveRoot_separableClosure_of_isUnit
    {F : Type*} [Field F] {m : ℕ} (hm : IsUnit (m : F)) :
    ∃ ζ : SeparableClosure F, IsPrimitiveRoot ζ m := by
  let e := TauCeti.kummerCoeffAddEquivZMod hm
  let u : KummerCoeff F m := e.symm 1
  let ζ : SeparableClosure F := ((u.toMul : (SeparableClosure F)ˣ) : SeparableClosure F)
  refine ⟨ζ, ⟨?_, fun k hk ↦ ?_⟩⟩
  · simpa [ζ] using congrArg Units.val ((mem_rootsOfUnity m _).mp u.toMul.2)
  · have hu_k : k • u = 0 := by
      refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
      rw [toMul_nsmul, toMul_zero, Subgroup.coe_pow, Subgroup.coe_one, Units.val_pow_eq_pow_val]
      exact hk
    have hzk : (k : ZMod m) = 0 := by
      have h1 := congrArg e hu_k
      rw [map_nsmul, e.apply_symm_apply, nsmul_one, map_zero] at h1
      exact h1
    exact (ZMod.natCast_eq_zero_iff k m).mp hzk

private theorem isPrimitiveRoot_pow_div_of_dvd {R : Type*} [CommRing R]
    {ζ : R} {d m : ℕ} (hd_pos : 0 < d) (hm_pos : 0 < m) (hdvd : d ∣ m)
    (hζ : IsPrimitiveRoot ζ m) :
    IsPrimitiveRoot (ζ ^ (m / d)) d := by
  have hdiv_ne : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) hd_pos).ne'
  have hdiv_dvd : m / d ∣ m := Nat.div_dvd_of_dvd hdvd
  have hprim := hζ.pow_of_dvd hdiv_ne hdiv_dvd
  have hdiv_div : m / (m / d) = d := by
    calc
      m / (m / d) = ((m / d) * d) / (m / d) :=
        congrArg (· / (m / d)) (Nat.div_mul_cancel hdvd).symm
      _ = d := Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hdiv_ne)
  rwa [hdiv_div] at hprim

/-! ### 1. Cyclotomic Kummer Cup-Product & Brauer Single-Symbol Surjectivity -/

section CyclotomicKummerSurjectivity

private theorem muTensorTwoZetaEquiv_pairing_eq_kummerCoeffPairing
    {E : Type} [Field E] {m : ℕ} [NeZero m] {ζ : E} (hζ : IsPrimitiveRoot ζ m)
    (x y : KummerCoeff E m) :
    muTensorTwoZetaEquiv E m (hζ.map_of_injective (algebraMap E (SeparableClosure E)).injective)
        (muTensorTwoPairing E m x y) =
      kummerCoeffPairing (kummerCupPairing ζ hζ) x y := by
  let hζs := hζ.map_of_injective (algebraMap E (SeparableClosure E)).injective
  let k : ℕ := kummerLog hζ x
  have hpow : ((x.toMul : (SeparableClosure E)ˣ) : SeparableClosure E) =
      algebraMap E (SeparableClosure E) ζ ^ (k : ℤ) := by
    rw [zpow_natCast]
    exact coe_toMul_eq_pow_kummerLog hζ x
  have hx_nsmul : x = k • muTensorTwoZetaCoeff E m hζs := by
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    rw [toMul_nsmul, Subgroup.coe_pow, Units.val_pow_eq_pow_val, coe_toMul_muTensorTwoZetaCoeff]
    exact coe_toMul_eq_pow_kummerLog hζ x
  have hlhs :
      muTensorTwoZetaEquiv E m hζs (muTensorTwoPairing E m x y) = k • y := by
    conv_lhs => rw [hx_nsmul]
    rw [map_nsmul, AddMonoidHom.nsmul_apply, map_nsmul, muTensorTwoZetaEquiv_zeta_pairing_left]
  have hrhs : kummerCoeffPairing (kummerCupPairing ζ hζ) x y = k • y := by
    rw [kummerCoeffPairing_kummerCupPairing_of_eq_pow ζ hζ hpow, natCast_zsmul]
  exact hlhs.trans hrhs.symm

/-- Cohomological untwisting equivalence $H^2(G_E, \mu_m^{\otimes 2}) \simeq_+ H^2(G_E, \mu_m)$
induced by `muTensorTwoZetaEquiv` for a primitive $m$-th root of unity $\zeta \in E$
(`\label{lem:ilc-gcs-kummer-brauer-comparison}`). -/
@[expose]
def cyclotomicUntwistH2Equiv (E : Type u) [Field E] (m : ℕ) [NeZero m] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) :
    H2 (AbsoluteGaloisGroup E) (MuTensorTwo E m) ≃+
      H2 (AbsoluteGaloisGroup E) (KummerCoeff E m) :=
  explicitCoeff2Equiv (AbsoluteGaloisGroup E) (MuTensorTwo E m)
    (muTensorTwoZetaEquiv E m
      (hζ.map_of_injective (algebraMap E (SeparableClosure E)).injective))
    continuous_of_discreteTopology continuous_of_discreteTopology
    (muTensorTwoZetaEquiv_smul_of_isPrimitiveRoot hζ)

/-- **Comparison between Tate's untwisted Galois symbol and `kummerBrauerClass`**: over any field
$E$ containing a primitive $m$-th root of unity $\zeta \in E$ with $(m : E)$ invertible, untwisting
`tateGaloisSymbolMod E m hm (milnorSymbMod E m a b)` via `cyclotomicUntwistH2Equiv` and mapping into
$\mathrm{Br}(E)$ via `sBrauerKummerToBr E m` recovers `kummerBrauerClass ζ hζ a b`
(`\label{lem:ilc-gcs-kummer-brauer-comparison}`). -/
theorem sBrauerKummerToBr_cyclotomicUntwistH2Equiv_tateGaloisSymbolMod
    {E : Type} [Field E] {m : ℕ} [NeZero m] (hm : IsUnit (m : E)) {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) (a b : Eˣ) :
    sBrauerKummerToBr E m
        (cyclotomicUntwistH2Equiv E m hζ (tateGaloisSymbolMod E m hm (milnorSymbMod E m a b))) =
      kummerBrauerClass ζ hζ a b := by
  have instLC : LocallyCompactSpace (AbsoluteGaloisGroup E) :=
    have hr1 : R1Space (AbsoluteGaloisGroup E) := @T2Space.r1Space _ _ krullTopology_t2
    have hwlc : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup E) :=
      ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
    WeaklyLocallyCompactSpace.locallyCompactSpace
  have hhm : hζ.neZero'.out.isUnit = hm := Subsingleton.elim _ _
  have huntwist :
      cyclotomicUntwistH2Equiv E m hζ (tateGaloisSymbolMod E m hm (milnorSymbMod E m a b)) =
        kummerCupSymb E m hm (KummerCoeff E m) (kummerCoeffPairing (kummerCupPairing ζ hζ))
          (kummerCoeffPairing_smul (kummerCupPairing ζ hζ)) a b := by
    rw [tateGaloisSymbolMod_milnorSymbMod]
    exact explicitCoeff2Equiv_kummerCupSymb E m hm (MuTensorTwo E m) (KummerCoeff E m)
      (muTensorTwoPairing E m) muTensorTwoPairing_smul
      (kummerCoeffPairing (kummerCupPairing ζ hζ))
      (kummerCoeffPairing_smul (kummerCupPairing ζ hζ))
      (muTensorTwoZetaEquiv E m
        (hζ.map_of_injective (algebraMap E (SeparableClosure E)).injective))
      (muTensorTwoZetaEquiv_smul_of_isPrimitiveRoot hζ)
      (muTensorTwoZetaEquiv_pairing_eq_kummerCoeffPairing hζ) a b
  have hcup :
      muNRepH2Equiv m E
          (kummerCupSymb E m hm (KummerCoeff E m) (kummerCoeffPairing (kummerCupPairing ζ hζ))
            (kummerCoeffPairing_smul (kummerCupPairing ζ hζ)) a b) =
        (kummerCupPairing ζ hζ).cup 1 1
          (kummerClass E hζ.neZero'.out.isUnit a) (kummerClass E hζ.neZero'.out.isUnit b) := by
    rw [hhm, kummerClass_eq_muNRepH1Equiv_kummerMap, kummerClass_eq_muNRepH1Equiv_kummerMap,
      cup_muNRepH1Equiv, kummerCupSymb_eq_explicitCup11]
  refine (sBrauerKummerToBr_eq_h2MuToBr E m _).trans ?_
  refine (congrArg (h2MuToBr m E) ((congrArg (muNRepH2Equiv m E) huntwist).trans hcup)).trans ?_
  exact (kummerBrauerClass_def ζ hζ a b).symm

private theorem adjoin_self_eq_top (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    (x : K) :
    F⟮(⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ :
      ↥(IntermediateField.adjoin F {x}))⟯ = ⊤ := by
  let L : IntermediateField F K := IntermediateField.adjoin F {x}
  let s : ↥L := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  change F⟮s⟯ = ⊤
  rw [eq_top_iff]
  intro z _
  have hle : L ≤ (F⟮s⟯).map L.val := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨s, IntermediateField.mem_adjoin_simple_self F s, rfl⟩
  obtain ⟨u, hu, huz⟩ := hle z.2
  exact (Subtype.ext huz : u = z) ▸ hu

private theorem brBaseChange_adicCompletion_under
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (w.under (𝓞 E)).asIdeal] (x : Br E) :
    brBaseChange L (w.adicCompletion L) (brBaseChange E L x) =
      brBaseChange ((w.under (𝓞 E)).adicCompletion E) (w.adicCompletion L)
        (brBaseChange E ((w.under (𝓞 E)).adicCompletion E) x) := by
  let v : HeightOneSpectrum (𝓞 E) := w.under (𝓞 E)
  have instLies : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let instAlgEL : Algebra E (w.adicCompletion L) :=
    ((algebraMap L (w.adicCompletion L)).comp (algebraMap E L)).toAlgebra
  have instTowerL : IsScalarTower E L (w.adicCompletion L) := IsScalarTower.of_algebraMap_eq' rfl
  have instTowerV : IsScalarTower E (v.adicCompletion E) (w.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change (algebraMap L (w.adicCompletion L)) (algebraMap E L c) =
        (algebraMap (v.adicCompletion E) (w.adicCompletion L))
          (algebraMap E (v.adicCompletion E) c)
      rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
      exact (HeightOneSpectrum.adicCompletionExtension_coe E L v w c).symm
  exact (brBaseChange_brBaseChange E L (w.adicCompletion L) x).trans
    (brBaseChange_brBaseChange E (v.adicCompletion E) (w.adicCompletion L) x).symm

private theorem brBaseChange_adicCompletion_eq_zero_of_gcd_ord_eq_one
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    {m : ℕ} {x : Br E} (hx : m • x = 0) {b : E} {s : L} (hs : s ^ m = algebraMap E L b)
    (w : HeightOneSpectrum (𝓞 L))
    (hgcd : Int.gcd m (((w.under (𝓞 E)).valuation E).ord b) = 1) :
    brBaseChange L (w.adicCompletion L) (brBaseChange E L x) = 0 := by
  let v : HeightOneSpectrum (𝓞 E) := w.under (𝓞 E)
  have instLies : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let Ev := v.adicCompletion E
  let Lw := w.adicCompletion L
  let sw : Lw := algebraMap L Lw s
  let Kloc : IntermediateField Ev Lw := IntermediateField.adjoin Ev {sw}
  let yloc : Kloc := ⟨sw, IntermediateField.mem_adjoin_simple_self Ev sw⟩
  have htop : Ev⟮yloc⟯ = ⊤ := adjoin_self_eq_top Ev sw
  have hy_pow : yloc ^ m = algebraMap Ev Kloc (b : Ev) := by
    apply Subtype.ext
    change sw ^ m = algebraMap Ev Lw (b : Ev)
    have hsw : sw ^ m = (algebraMap E L b : Lw) := by
      change (algebraMap L Lw s) ^ m = algebraMap L Lw (algebraMap E L b)
      rw [← map_pow, hs]
    rw [hsw, HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra,
      HeightOneSpectrum.adicCompletionExtension_coe]
  have hord_eq : (Valued.v : Valuation Ev ℤᵐ⁰).ord (b : Ev) = (v.valuation E).ord b := by
    rw [Valuation.ord_def, Valuation.ord_def, v.valuedAdicCompletion_eq_valuation' b]
  have hgcd_loc : Int.gcd m ((Valued.v : Valuation Ev ℤᵐ⁰).ord (b : Ev)) = 1 := by
    rwa [hord_eq]
  have hfin_Kloc : Module.finrank Ev Kloc = m :=
    Valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one (Valued.v : Valuation Ev ℤᵐ⁰) htop hy_pow
      hgcd_loc
  have instFinLw : FiniteDimensional Ev Lw := TauCeti.finite_of_valuativeExtension Ev Lw
  have instSepLw : Algebra.IsSeparable Ev Lw := Algebra.IsSeparable.of_integral Ev Lw
  have hdvd : m ∣ Module.finrank Ev Lw := by
    rw [← hfin_Kloc, ← Module.finrank_mul_finrank Ev Kloc Lw]
    exact dvd_mul_right _ _
  rw [brBaseChange_adicCompletion_under w x]
  exact brBaseChange_eq_zero_of_dvd_finrank Ev Lw hdvd (brBaseChange E Ev x)
    (by rw [← (brBaseChange E Ev).map_nsmul, hx, (brBaseChange E Ev).map_zero])

/-- **Prescribed-Right-Factor Cyclotomic Kummer Brauer Splitting**: let $E$ be a number field,
$m \ge 1$ an odd integer, $\zeta \in E$ a primitive $m$-th root of unity, and $x \in \mathrm{Br}(E)$
an $m$-torsion Brauer class. For any unit $b \in E^\times$ whose $v$-adic valuation order is
coprime to $m$ at every $v \in \mathrm{brauerSupport}(E, x)$, there exists $a \in E^\times$ such
that `kummerBrauerClass ζ hζ a b = x` (`\label{thm:ilc-gcs-cyclotomic-kummer-surj}`). -/
theorem exists_left_unit_kummerBrauerClass_eq_of_odd
    {E : Type} [Field E] [NumberField E] {m : ℕ} [NeZero m] (hodd : Odd m)
    {ζ : E} (hζ : IsPrimitiveRoot ζ m) {x : Br E} (hx : m • x = 0) (b : Eˣ)
    (hb : ∀ v ∈ brauerSupport E x, Int.gcd m ((v.valuation E).ord (b : E)) = 1) :
    ∃ a : Eˣ, kummerBrauerClass ζ hζ a b = x := by
  have hmU : IsUnit (m : E) := (Nat.cast_ne_zero.mpr hodd.pos.ne').isUnit
  obtain ⟨β, hβ⟩ := TauCeti.exists_pow_eq_units_map hmU b
  let L : IntermediateField E (SeparableClosure E) :=
    IntermediateField.adjoin E {(β : SeparableClosure E)}
  let s : L := ⟨(β : SeparableClosure E), IntermediateField.mem_adjoin_simple_self E _⟩
  have hgen : E⟮s⟯ = ⊤ := adjoin_self_eq_top E (β : SeparableClosure E)
  have hs : s ^ m = algebraMap E L (b : E) := by
    apply Subtype.ext
    simpa using congrArg Units.val hβ
  have instSplitL : IsSplittingField E L (X ^ m - C (b : E)) :=
    TauCeti.isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ hs hgen
  have instFinL : FiniteDimensional E L := IsSplittingField.finiteDimensional L (X ^ m - C (b : E))
  have instGalL : IsGalois E L := TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ hs hgen
  have instNumL : NumberField L := NumberField.of_module_finite E L
  have hxL : brBaseChange E L x = 0 := by
    apply brLocalization_injective L
    rw [(brLocalization L).map_zero]
    refine Prod.ext (DFinsupp.ext fun w ↦ ?_) (funext fun winf ↦ ?_)
    · rw [brLocalization_fst_apply, Prod.fst_zero, DFinsupp.coe_zero, Pi.zero_apply]
      let v : HeightOneSpectrum (𝓞 E) := w.under (𝓞 E)
      by_cases hv : v ∈ brauerSupport E x
      · exact brBaseChange_adicCompletion_eq_zero_of_gcd_ord_eq_one hx hs w (hb v hv)
      · have hv0 : brBaseChange E (v.adicCompletion E) x = 0 :=
          (finiteInvAt_eq_zero_iff E v x).mp (finiteInvAt_eq_zero_of_notMem_brauerSupport E hv)
        have instLies : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
        rw [brBaseChange_adicCompletion_under w x, hv0, (brBaseChange _ _).map_zero]
    · rw [brLocalization_snd_apply, Prod.snd_zero, Pi.zero_apply]
      have hmxL : m • brBaseChange E L x = 0 := by
        rw [← (brBaseChange E L).map_nsmul, hx, (brBaseChange E L).map_zero]
      exact brBaseChange_infinitePlace_eq_zero_of_odd_torsion L winf hodd hmxL
  obtain ⟨y, hy⟩ := (mem_range_relBrInfl_iff_brBaseChange_eq_zero E L L.val x).mpr hxL
  obtain ⟨g, hg, hd, hgs⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hζ hs hgen
  obtain ⟨a_add, ha_add⟩ := TauCeti.cyclicClass_surjective hg (-y)
  let a : Eˣ := Additive.toMul a_add
  have ha : TauCeti.cyclicClass hg (Additive.ofMul a) = -y := by
    simpa [a] using ha_add
  refine ⟨a, ?_⟩
  rw [kummerBrauerClass_eq_neg_relBrInfl_cyclicClass hζ a b hs hg hd hgs L.val, ha,
    (relBrInfl E L L.val).map_neg, neg_neg, hy]

/-- **Tate's Cyclotomic Kummer Brauer Single-Symbol Theorem**: over any number field $E$ containing
a primitive $m$-th root of unity $\zeta \in E$ for odd $m \ge 1$, every $m$-torsion Brauer class
$x \in \mathrm{Br}(E)[m]$ equals `kummerBrauerClass ζ hζ a b` for a single pair of units
$a, b \in E^\times$ (`\label{thm:ilc-gcs-cyclotomic-kummer-surj}`). -/
theorem exists_kummerBrauerClass_of_isPrimitiveRoot_odd
    {E : Type} [Field E] [NumberField E] {m : ℕ} [NeZero m] (hodd : Odd m)
    {ζ : E} (hζ : IsPrimitiveRoot ζ m) {x : Br E} (hx : m • x = 0) :
    ∃ a b : Eˣ, kummerBrauerClass ζ hζ a b = x := by
  obtain ⟨b, hb, -⟩ := TauCeti.GlobalNumberFields.exists_fieldUnit_valuation_eq_and_signHom_eq
    (K := E) (brauerSupport E x) (fun _ ↦ (-1 : ℤ)) (fun _ ↦ 1)
  have hbord : ∀ v ∈ brauerSupport E x, Int.gcd m ((v.valuation E).ord (b : E)) = 1 := by
    intro v hv
    have hval : v.valuation E (b : E) = WithZero.exp (-1 : ℤ) := hb v hv
    have hne : v.valuation E (b : E) ≠ 0 := hval ▸ WithZero.exp_ne_zero
    have hord1 : (v.valuation E).ord (b : E) = 1 :=
      (Valuation.ord_eq_iff_valuation_eq_exp_neg (v.valuation E) hne).mpr hval
    rw [hord1, Int.gcd_one]
  obtain ⟨a, ha⟩ := exists_left_unit_kummerBrauerClass_eq_of_odd hodd hζ hx b hbord
  exact ⟨a, b, ha⟩

/-- **Cyclotomic Single-Symbol Surjectivity of `tateGaloisSymbolMod`**: over any number field $E$
containing a primitive $m$-th root of unity $\zeta \in E$ for odd $m \ge 1$, every class in
$H^2(G_E, \mu_m^{\otimes 2})$ is hit by a single pure Milnor symbol `milnorSymbMod E m a b`
(`\label{thm:ilc-gcs-cyclotomic-kummer-surj}`). -/
theorem exists_milnorSymbMod_tateGaloisSymbolMod_of_isPrimitiveRoot_odd
    {E : Type} [Field E] [NumberField E] {m : ℕ} (hodd : Odd m) (hm : IsUnit (m : E))
    {ζ : E} (hζ : IsPrimitiveRoot ζ m)
    (y : H2 (AbsoluteGaloisGroup E) (MuTensorTwo E m)) :
    ∃ a b : Eˣ, tateGaloisSymbolMod E m hm (milnorSymbMod E m a b) = y := by
  have instNeZeroM : NeZero m := ⟨hodd.pos.ne'⟩
  let x : Br E := sBrauerKummerToBr E m (cyclotomicUntwistH2Equiv E m hζ y)
  have hx : m • x = 0 := (exists_sBrauerKummerToBr_eq_iff hm x).mp ⟨_, rfl⟩
  obtain ⟨a, b, hab⟩ := exists_kummerBrauerClass_of_isPrimitiveRoot_odd hodd hζ hx
  refine ⟨a, b, ?_⟩
  apply (cyclotomicUntwistH2Equiv E m hζ).injective
  apply sBrauerKummerToBr_injective hm
  exact (sBrauerKummerToBr_cyclotomicUntwistH2Equiv_tateGaloisSymbolMod hm hζ a b).trans hab

/-- Surjectivity of `tateGaloisSymbolMod E m hm` over any number field $E$ containing a primitive
$m$-th root of unity for odd $m \ge 1$ (`\label{thm:ilc-gcs-cyclotomic-kummer-surj}`). -/
theorem surjective_tateGaloisSymbolMod_of_isPrimitiveRoot_odd
    {E : Type} [Field E] [NumberField E] {m : ℕ} (hodd : Odd m) (hm : IsUnit (m : E))
    {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    Function.Surjective (tateGaloisSymbolMod E m hm) := fun y ↦ by
  obtain ⟨a, b, hab⟩ := exists_milnorSymbMod_tateGaloisSymbolMod_of_isPrimitiveRoot_odd hodd hm hζ y
  exact ⟨milnorSymbMod E m a b, hab⟩

/-- **Cyclotomic Level $F(\mu_{\ell^n})$ Kummer Surjectivity**: for every odd prime $\ell \ne 2$,
level $n \in \mathbb{N}$, and number field $E$ containing a primitive $\ell^n$-th root of unity,
`tateGaloisSymbolMod E (ℓ ^ n) hm` is unconditionally surjective
(`\label{cor:ilc-gcs-cyclotomic-prime-pow}`). -/
theorem surjective_cyclotomic_tateGaloisSymbolMod_prime_pow
    {E : Type} [Field E] [NumberField E] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ)
    (hm : IsUnit ((ℓ ^ n : ℕ) : E)) {ζ : E} (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) :
    Function.Surjective (tateGaloisSymbolMod E (ℓ ^ n) hm) :=
  surjective_tateGaloisSymbolMod_of_isPrimitiveRoot_odd
    ((hℓ.out.odd_of_ne_two hℓ2).pow) hm hζ

end CyclotomicKummerSurjectivity

/-! ### 2. Base-Field Prime-Power Galois Symbol Surjectivity via Projection & Bockstein -/

section BaseFieldPrimePowerSurjectivity

private theorem muTensorTwoCorCoeff_muTensorTwoResCoeff
    {F E : Type*} [Field F] [Field E] [Algebra F E] (m : ℕ)
    (σ : E →ₐ[F] SeparableClosure F) (z : MuTensorTwo F m) :
    muTensorTwoCorCoeff F E m σ (muTensorTwoResCoeff F E m σ z) = z := by
  refine MuTensorTwo.inductionOn
    (motive := fun w ↦ muTensorTwoCorCoeff F E m σ (muTensorTwoResCoeff F E m σ w) = w) z
    (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by
      rw [map_add, map_add, hz₁, hz₂]
  rw [muTensorTwoResCoeff_pairing, muTensorTwoCorCoeff_pairing,
    TauCeti.kummerCoeffMapSymm_kummerCoeffMap, TauCeti.kummerCoeffMapSymm_kummerCoeffMap]

/-- **Restriction–Corestriction Degree Identity on `MuTensorTwo`**: for any finite separable
extension $E / F$ embedded in $F^{\mathrm{sep}}$ via $\sigma$, composing `muTensorTwoH2Res` with
`muTensorTwoH2Cor` multiplies by $[E : F]$ (`\label{lem:ilc-gcs-cor-res-mu-tensor}`). -/
theorem muTensorTwoH2Cor_muTensorTwoH2Res
    (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (m : ℕ) (σ : E →ₐ[F] SeparableClosure F)
    (y : H2 (AbsoluteGaloisGroup F) (MuTensorTwo F m)) :
    muTensorTwoH2Cor F E m σ (muTensorTwoH2Res F E m σ y) = Module.finrank F E • y := by
  have instSepRange : Algebra.IsSeparable F σ.fieldRange :=
    Algebra.isSeparable_tower_bot_of_isSeparable F σ.fieldRange (SeparableClosure F)
  have instSepFE : Algebra.IsSeparable F E := AlgEquiv.Algebra.isSeparable σ.equivFieldRange.symm
  let U := σ.fieldRange.fixingSubgroup
  let φ := absoluteGaloisGroupEquivFixingSubgroup F E σ
  have hcancel : ∀ w : H2 (↥U) (MuTensorTwo F m),
      explicitMap2 (AbsoluteGaloisGroup E) (MuTensorTwo E m) (↥U) (MuTensorTwo F m)
          (φ.symm : ↥U →ₜ* AbsoluteGaloisGroup E) (muTensorTwoCorCoeff F E m σ)
          continuous_of_discreteTopology (muTensorTwoCorCoeff_smul F E m σ)
          (explicitMap2 (↥U) (MuTensorTwo F m) (AbsoluteGaloisGroup E) (MuTensorTwo E m)
            (φ : AbsoluteGaloisGroup E →ₜ* ↥U) (muTensorTwoResCoeff F E m σ)
            continuous_of_discreteTopology (muTensorTwoResCoeff_smul F E m σ) w) = w := by
    intro w
    induction w using QuotientAddGroup.induction_on with
    | _ c =>
      rw [explicitMap2_mk, explicitMap2_mk]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨u₁, u₂⟩ ↦ ?_))
      refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ u₁ u₂).trans ?_
      refine (congrArg (muTensorTwoCorCoeff F E m σ)
        (cocyclesMap2_apply _ _ _ _ _ _ _ _ c _ _)).trans ?_
      rw [muTensorTwoCorCoeff_muTensorTwoResCoeff]
      change c.1 (φ (φ.symm u₁), φ (φ.symm u₂)) = c.1 (u₁, u₂)
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
  change explicitCor2 (AbsoluteGaloisGroup F) (MuTensorTwo F m) U
      (isOpen_fixingSubgroup_fieldRange F E σ)
      (explicitMap2 (AbsoluteGaloisGroup E) (MuTensorTwo E m) (↥U) (MuTensorTwo F m)
        (φ.symm : ↥U →ₜ* AbsoluteGaloisGroup E) (muTensorTwoCorCoeff F E m σ)
        continuous_of_discreteTopology (muTensorTwoCorCoeff_smul F E m σ)
        (explicitMap2 (↥U) (MuTensorTwo F m) (AbsoluteGaloisGroup E) (MuTensorTwo E m)
          (φ : AbsoluteGaloisGroup E →ₜ* ↥U) (muTensorTwoResCoeff F E m σ)
          continuous_of_discreteTopology (muTensorTwoResCoeff_smul F E m σ)
          (explicitRes2 (AbsoluteGaloisGroup F) (MuTensorTwo F m) U y))) =
    Module.finrank F E • y
  rw [hcancel, explicitCor2_explicitRes2_eq_index_nsmul]
  exact congrArg (· • y) ((congrArg Subgroup.index
    (galoisSubgroup_toSubgroup F E σ).symm).trans (galoisSubgroup_index F E σ))

/-- **Base-Field Odd-Prime Single-Symbol Theorem** (Tate 1976, Theorem 3.2): over *every* number
field $F$ and every odd prime $\ell \ne 2$, every cohomology class in
$H^2(G_F, \mu_\ell^{\otimes 2})$ is the image under `tateGaloisSymbol F ℓ hℓF` of a **single pure
Milnor symbol** `{a, b} ∈ MilnorK2 F` (`\label{thm:ilc-gcs-base-prime-single-symbol}`). -/
theorem exists_milnorSymb_tateGaloisSymbol_prime_of_ne_two
    {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hℓF : IsUnit (ℓ : F))
    (y : H2 (AbsoluteGaloisGroup F) (MuTensorTwo F ℓ)) :
    ∃ a b : Fˣ, tateGaloisSymbol F ℓ hℓF (milnorSymb F a b) = y := by
  have instNeZeroEll : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have h1_lt : 1 < ℓ := hℓ.out.one_lt
  have hodd : Odd ℓ := hℓ.out.odd_of_ne_two hℓ2
  obtain ⟨ζs, hζs⟩ := exists_isPrimitiveRoot_separableClosure_of_isUnit hℓF
  let E : IntermediateField F (SeparableClosure F) :=
    IntermediateField.adjoin F {b : SeparableClosure F | b ^ ℓ = 1}
  have instCycE : IsCyclotomicExtension {ℓ} F E := hζs.isCyclotomicExtension_adjoin_nth_roots
  have instFinE : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  have instNumE : NumberField E := NumberField.of_module_finite F E
  let ζE : E := ⟨ζs, IntermediateField.subset_adjoin F _ hζs.pow_eq_one⟩
  have hζE : IsPrimitiveRoot ζE ℓ :=
    (IsPrimitiveRoot.map_iff_of_injective E.val.injective).mp hζs
  have hℓE : IsUnit (ℓ : E) := isUnit_natCast_map E hℓF
  let d : ℕ := Module.finrank F E
  have hd_dvd : d ∣ ℓ - 1 := cyclotomic_finrank_dvd_sub_one F E hℓ.out
  have hd_cop : Nat.Coprime d ℓ := by
    simpa using cyclotomic_finrank_coprime_pow F E hℓ.out 1
  have hd_lt : d < ℓ := by
    have hle : d ≤ ℓ - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1_lt) hd_dvd
    omega
  classical
  let yE := muTensorTwoH2Res F E ℓ E.val y
  let xE : Br E := sBrauerKummerToBr E ℓ (cyclotomicUntwistH2Equiv E ℓ hζE yE)
  have hxE : ℓ • xE = 0 := (exists_sBrauerKummerToBr_eq_iff hℓE xE).mp ⟨_, rfl⟩
  let suppF : Finset (HeightOneSpectrum (𝓞 F)) := (brauerSupport E xE).image (·.under (𝓞 F))
  obtain ⟨b₀, hb₀, -⟩ := TauCeti.GlobalNumberFields.exists_fieldUnit_valuation_eq_and_signHom_eq
    (K := F) suppF (fun _ ↦ (-1 : ℤ)) (fun _ ↦ 1)
  let bE : Eˣ := Units.map (algebraMap F E).toMonoidHom b₀
  have hbE_ord : ∀ w ∈ brauerSupport E xE, Int.gcd ℓ ((w.valuation E).ord bE.val) = 1 := by
    intro w hw
    let v₀ : HeightOneSpectrum (𝓞 F) := w.under (𝓞 F)
    have instLies : w.asIdeal.LiesOver v₀.asIdeal := ⟨rfl⟩
    have hv₀_mem : v₀ ∈ suppF := Finset.mem_image_of_mem _ hw
    have hv₀_val : v₀.valuation F (b₀ : F) = WithZero.exp (-1 : ℤ) := hb₀ v₀ hv₀_mem
    have he_eq_ram : v₀.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (𝓞 F) :=
      Ideal.ramificationIdx'_eq_ramificationIdx v₀.asIdeal w.asIdeal v₀.ne_bot
    have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 F) := by
      rw [← HeightOneSpectrum.ramificationIndex_adicCompletion (K := F) (L := E) v₀ w]
      exact TauCeti.ramificationIndex_pos
    have he_le : w.asIdeal.ramificationIdx (𝓞 F) ≤ d :=
      Ideal.ramificationIdx_le_finrank_of_numberField (K := F) (F := E) w.asIdeal
    have he_lt : w.asIdeal.ramificationIdx (𝓞 F) < ℓ := lt_of_le_of_lt he_le hd_lt
    have hw_val : w.valuation E bE.val =
        WithZero.exp (-(w.asIdeal.ramificationIdx (𝓞 F) : ℤ)) := by
      rw [← w.valuedAdicCompletion_eq_valuation' bE.val]
      have hbE_coe : (bE.val : w.adicCompletion E) =
          HeightOneSpectrum.adicCompletionExtension F E v₀ w ((b₀ : F) : v₀.adicCompletion F) :=
        (HeightOneSpectrum.adicCompletionExtension_coe F E v₀ w (b₀ : F)).symm
      rw [hbE_coe, HeightOneSpectrum.valued_adicCompletionExtension,
        v₀.valuedAdicCompletion_eq_valuation' (b₀ : F), hv₀_val, he_eq_ram,
        ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
    have hw_ne : w.valuation E bE.val ≠ 0 := hw_val ▸ WithZero.exp_ne_zero
    have hw_ord : (w.valuation E).ord bE.val = (w.asIdeal.ramificationIdx (𝓞 F) : ℤ) :=
      (Valuation.ord_eq_iff_valuation_eq_exp_neg (w.valuation E) hw_ne).mpr hw_val
    rw [hw_ord]
    change Nat.gcd ℓ (w.asIdeal.ramificationIdx (𝓞 F)) = 1
    exact (hℓ.out.coprime_iff_not_dvd).mpr fun hdvd ↦
      not_le_of_gt he_lt (Nat.le_of_dvd he_pos hdvd)
  obtain ⟨aE, haE⟩ := exists_left_unit_kummerBrauerClass_eq_of_odd hodd hζE hxE bE hbE_ord
  have hyE_symb : tateGaloisSymbol E ℓ hℓE (milnorSymb E aE bE) = yE := by
    apply (cyclotomicUntwistH2Equiv E ℓ hζE).injective
    apply sBrauerKummerToBr_injective hℓE
    have hmod : tateGaloisSymbol E ℓ hℓE (milnorSymb E aE bE) =
        tateGaloisSymbolMod E ℓ hℓE (milnorSymbMod E ℓ aE bE) :=
      (congrArg (tateGaloisSymbolMod E ℓ hℓE) (milnorK2ToMod_milnorSymb E ℓ aE bE)).symm.trans
        (tateGaloisSymbolMod_milnorK2ToMod E ℓ hℓE (milnorSymb E aE bE))
    exact (congrArg (fun z ↦ sBrauerKummerToBr E ℓ (cyclotomicUntwistH2Equiv E ℓ hζE z))
      hmod).trans
      ((sBrauerKummerToBr_cyclotomicUntwistH2Equiv_tateGaloisSymbolMod hℓE hζE aE bE).trans haE)
  have hswap : milnorSymb E aE bE = milnorSymb E bE (aE⁻¹) := by
    rw [milnorSymb_inv_right, milnorSymb_swap]
  have hyE_swap : tateGaloisSymbol E ℓ hℓE (milnorSymb E bE (aE⁻¹)) = yE :=
    (congrArg (tateGaloisSymbol E ℓ hℓE) hswap.symm).trans hyE_symb
  have hcor_eq : d • y =
      tateGaloisSymbol F ℓ hℓF (milnorSymb F b₀ (TauCeti.Algebra.normUnits F (aE⁻¹))) :=
    (muTensorTwoH2Cor_muTensorTwoH2Res F E ℓ E.val y).symm.trans
      ((congrArg (muTensorTwoH2Cor F E ℓ E.val) hyE_swap.symm).trans
        (muTensorTwoH2Cor_tateGaloisSymbol F E ℓ hℓF E.val b₀ (aE⁻¹)))
  let invD : ℕ := coprimeModularInverse d ℓ hd_cop
  have hcancel : invD • (d • y) = y :=
    coprimeModularInverse_nsmul_cancel (nsmul_H2_muTensorTwo_eq_zero F ℓ) hd_cop y
  refine ⟨b₀, (TauCeti.Algebra.normUnits F (aE⁻¹)) ^ invD, ?_⟩
  exact (congrArg (tateGaloisSymbol F ℓ hℓF) (milnorSymb_pow_right F b₀ _ invD)).trans
    (((tateGaloisSymbol F ℓ hℓF).map_nsmul invD _).trans
      ((congrArg (invD • ·) hcor_eq.symm).trans hcancel))

/-- **Discrete Degree-Two Short-Exact Cocycle Lifting Lemma**: for any topological group $G$ and
exact sequence $0 \to A \xrightarrow{\iota} B \xrightarrow{\pi} C \to 0$ of discrete continuous
$G$-modules ($\iota$ injective, $\pi$ surjective, $\ker \pi = \mathrm{im}\,\iota$), every class in
$\ker(\pi_* : H^2(G, B) \to H^2(G, C))$ lifts along $\iota_* : H^2(G, A) \to H^2(G, B)$
(`\label{lem:ilc-gcs-discrete-bockstein-h2}`). -/
theorem exists_explicitCoeff2_eq_of_discrete_shortExact
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {A B C : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
    (ι : A →+[G] B) (π : B →+[G] C)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π)
    (hexact : ∀ b : B, π b = 0 ↔ ∃ a : A, ι a = b)
    {y : H2 G B} (hy : explicitCoeff2 G B π continuous_of_discreteTopology y = 0) :
    ∃ x : H2 G A, explicitCoeff2 G A ι continuous_of_discreteTopology x = y := by
  induction y using QuotientAddGroup.induction_on with
  | _ w =>
    rw [explicitCoeff2_mk, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨βC, hβC_cont, hβC⟩ := mem_B2_iff'.mp hy
    let sec : C → B := Function.surjInv hπ_surj
    let βB : G → B := fun g ↦ sec (βC g)
    have hsec_cont : Continuous sec := continuous_of_discreteTopology
    have hβB_cont : Continuous βB := hsec_cont.comp hβC_cont
    have hd1_mem : d1 G B βB ∈ Z2 G B :=
      mem_Z2_iff.mpr ⟨continuous_d1_apply hβB_cont, d2_apply_eq_zero_iff.mp (d2_comp_d1_apply βB)⟩
    let w' : Z2 G B := w - ⟨d1 G B βB, hd1_mem⟩
    have hw'_class : (w' : H2 G B) = (w : H2 G B) := by
      change ((w - ⟨d1 G B βB, hd1_mem⟩ : Z2 G B) : H2 G B) = (w : H2 G B)
      rw [QuotientAddGroup.mk_sub, sub_eq_self, QuotientAddGroup.eq_zero_iff]
      exact mem_B2_iff.mpr ⟨βB, hβB_cont, rfl⟩
    have hw'_ker : ∀ g h : G, π (w'.1 (g, h)) = 0 := by
      intro g h
      have hs : ∀ k : G, π (βB k) = βC k := fun k ↦ Function.surjInv_eq hπ_surj (βC k)
      have hd1_eq : π (d1 G B βB (g, h)) = g • βC h - βC (g * h) + βC g := by
        rw [d1_apply, map_add, map_sub, map_smul π g (βB h), hs h, hs (g * h), hs g]
      have hw_eq : π (w.1 (g, h)) = g • βC h - βC (g * h) + βC g := by
        have hc := cocyclesMap2_apply G B G C (ContinuousMonoidHom.id G) π
          continuous_of_discreteTopology (fun k b ↦ map_smul π k b) w g h
        exact hc.symm.trans (hβC g h).symm
      change π (w.1 (g, h) - d1 G B βB (g, h)) = 0
      rw [map_sub, hw_eq, hd1_eq, sub_self]
    let uFn : G × G → A := fun p ↦ Classical.choose ((hexact (w'.1 p)).mp (hw'_ker p.1 p.2))
    have hu_spec : ∀ p : G × G, ι (uFn p) = w'.1 p :=
      fun p ↦ Classical.choose_spec ((hexact (w'.1 p)).mp (hw'_ker p.1 p.2))
    have hu_cont : Continuous uFn := by
      rw [continuous_def]
      intro U _
      have hpre : uFn ⁻¹' U = w'.1 ⁻¹' (ι '' U) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hp ↦ ⟨uFn p, hp, hu_spec p⟩,
          fun ⟨a, ha, ha_eq⟩ ↦ hι_inj (ha_eq.trans (hu_spec p).symm) ▸ ha⟩
      rw [hpre]
      exact (isOpen_discrete (ι '' U)).preimage (mem_Z2_iff.mp w'.2).1
    have hu_Z2 : uFn ∈ Z2 G A := by
      rw [mem_Z2_iff]
      refine ⟨hu_cont, fun g h k ↦ hι_inj ?_⟩
      rw [map_add, map_add, map_smul ι, hu_spec, hu_spec, hu_spec, hu_spec]
      exact (mem_Z2_iff.mp w'.2).2 g h k
    refine ⟨(⟨uFn, hu_Z2⟩ : Z2 G A), ?_⟩
    rw [explicitCoeff2_mk, ← hw'_class]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦ ?_))
    exact (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ p.1 p.2).trans (hu_spec p)

private theorem nsmul_pow_eq_zero_of_transition_prime_eq_zero
    {F : Type*} [Field F] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F))
    {w : MuTensorTwo F (ℓ ^ (n + 1))}
    (hw : muTensorTwoTransition F (dvd_pow_self ℓ (Nat.succ_ne_zero n)) w = 0) :
    (ℓ ^ n) • w = 0 := by
  have hpos1 : 0 < ℓ ^ (n + 1) := pow_pos hℓ.out.pos (n + 1)
  have instNeZeroEll : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have instNeZeroPow : NeZero (ℓ ^ (n + 1)) := ⟨hpos1.ne'⟩
  obtain ⟨ζ, hζ⟩ :=
    exists_isPrimitiveRoot_separableClosure_of_isUnit (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
  have hdvd : ℓ ∣ ℓ ^ (n + 1) := dvd_pow_self ℓ (Nat.succ_ne_zero n)
  have hdiv : ℓ ^ (n + 1) / ℓ = ℓ ^ n := by rw [pow_succ, Nat.mul_div_cancel _ hℓ.out.pos]
  have hζ₁ : IsPrimitiveRoot (ζ ^ (ℓ ^ (n + 1) / ℓ)) ℓ :=
    isPrimitiveRoot_pow_div_of_dvd hℓ.out.pos hpos1 hdvd hζ
  have htrans := muTensorTwoZetaEquiv_transition hdvd hζ hζ₁ w
  rw [hw, map_zero] at htrans
  let u := muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ w
  have hu_pow : (u.toMul : (SeparableClosure F)ˣ) ^ (ℓ ^ n) = 1 := by
    have h0 : kummerCoeffPow F hdvd u = 0 := htrans.symm
    have hmul := congrArg (fun x : KummerCoeff F ℓ ↦ (x.toMul : (SeparableClosure F)ˣ)) h0
    simpa [coe_toMul_kummerCoeffPow, hdiv] using hmul
  have hu_nsmul : (ℓ ^ n) • u = 0 := by
    refine Additive.toMul.injective (Subtype.ext ?_)
    rw [toMul_nsmul, toMul_zero, Subgroup.coe_pow, hu_pow, Subgroup.coe_one]
  apply (muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ).injective
  rw [map_nsmul, map_zero]
  exact hu_nsmul

private theorem muTensorTwoTransition_surjInv_nsmul_eq
    (F : Type*) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F))
    (w : MuTensorTwo F (ℓ ^ (n + 1))) :
    let hτ_surj := muTensorTwoTransition_surjective
      (F := F) (dvd_pow_self ℓ (Nat.succ_ne_zero n)) (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
    (ℓ ^ n) • Function.surjInv hτ_surj
        (muTensorTwoTransition F (dvd_pow_self ℓ (Nat.succ_ne_zero n)) w) =
      (ℓ ^ n) • w := by
  intro hτ_surj
  let τ := muTensorTwoTransition F (dvd_pow_self ℓ (Nat.succ_ne_zero n))
  have h1 : τ (Function.surjInv hτ_surj (τ w) - w) = 0 := by
    rw [map_sub, Function.surjInv_eq hτ_surj (τ w), sub_self]
  exact sub_eq_zero.mp (by
    rw [← smul_sub]
    exact nsmul_pow_eq_zero_of_transition_prime_eq_zero n hℓF h1)

/-- **Bockstein Inclusion $\mu_\ell^{\otimes 2} \hookrightarrow \mu_{\ell^{n+1}}^{\otimes 2}$**:
canonical $G_F$-equivariant monomorphism sending $\tau_{1, n+1}(w)$ to $\ell^n \cdot w$ for every
$w \in \mu_{\ell^{n+1}}^{\otimes 2}$ (`\label{lem:ilc-gcs-mu-tensor-bockstein}`). -/
@[expose]
def muTensorTwoPrimeBocksteinIncl (F : Type*) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (hℓF : IsUnit (ℓ : F)) :
    MuTensorTwo F ℓ →+[AbsoluteGaloisGroup F] MuTensorTwo F (ℓ ^ (n + 1)) :=
  let τ : MuTensorTwo F (ℓ ^ (n + 1)) →+ MuTensorTwo F ℓ :=
    muTensorTwoTransition F (dvd_pow_self ℓ (Nat.succ_ne_zero n))
  have hτ_surj : Function.Surjective τ :=
    muTensorTwoTransition_surjective (dvd_pow_self ℓ (Nat.succ_ne_zero n))
      (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
  let sec : MuTensorTwo F ℓ → MuTensorTwo F (ℓ ^ (n + 1)) := Function.surjInv hτ_surj
  have hsec_eval : ∀ w : MuTensorTwo F (ℓ ^ (n + 1)), (ℓ ^ n) • sec (τ w) = (ℓ ^ n) • w := by
    exact muTensorTwoTransition_surjInv_nsmul_eq F ℓ n hℓF
  { toFun := fun z ↦ (ℓ ^ n) • sec z
    map_zero' := by rw [← map_zero τ, hsec_eval 0, smul_zero]
    map_add' := fun z₁ z₂ ↦ by
      obtain ⟨w₁, rfl⟩ := hτ_surj z₁
      obtain ⟨w₂, rfl⟩ := hτ_surj z₂
      rw [← map_add τ, hsec_eval (w₁ + w₂), hsec_eval w₁, hsec_eval w₂, smul_add]
    map_smul' := fun g z ↦ by
      obtain ⟨w, rfl⟩ := hτ_surj z
      have hgw : g • τ w = τ (g • w) :=
        (muTensorTwoTransition_smul F (dvd_pow_self ℓ (Nat.succ_ne_zero n)) g w).symm
      change (ℓ ^ n) • sec (g • τ w) = g • ((ℓ ^ n) • sec (τ w))
      rw [hgw, hsec_eval (g • w), hsec_eval w, smul_comm] }

/-- Characteristic evaluation `muTensorTwoPrimeBocksteinIncl (τ w) = (ℓ ^ n) • w`
(`\label{lem:ilc-gcs-mu-tensor-bockstein}`). -/
theorem muTensorTwoPrimeBocksteinIncl_transition
    (F : Type*) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F))
    (w : MuTensorTwo F (ℓ ^ (n + 1))) :
    muTensorTwoPrimeBocksteinIncl F ℓ n hℓF
        (muTensorTwoTransition F (dvd_pow_self ℓ (Nat.succ_ne_zero n)) w) =
      (ℓ ^ n) • w :=
  muTensorTwoTransition_surjInv_nsmul_eq F ℓ n hℓF w

private theorem injective_muTensorTwoPrimeBocksteinIncl
    (F : Type*) [Field F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F)) :
    Function.Injective (muTensorTwoPrimeBocksteinIncl F ℓ n hℓF) := by
  have hpos1 : 0 < ℓ ^ (n + 1) := pow_pos hℓ.out.pos (n + 1)
  have instNeZeroEll : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have instNeZeroPow : NeZero (ℓ ^ (n + 1)) := ⟨hpos1.ne'⟩
  have hdvd : ℓ ∣ ℓ ^ (n + 1) := dvd_pow_self ℓ (Nat.succ_ne_zero n)
  have hsurj := muTensorTwoTransition_surjective hdvd (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  obtain ⟨w, rfl⟩ := hsurj z
  rw [muTensorTwoPrimeBocksteinIncl_transition] at hz
  obtain ⟨ζ, hζ⟩ :=
    exists_isPrimitiveRoot_separableClosure_of_isUnit (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
  have hζ₁ : IsPrimitiveRoot (ζ ^ (ℓ ^ (n + 1) / ℓ)) ℓ :=
    isPrimitiveRoot_pow_div_of_dvd hℓ.out.pos hpos1 hdvd hζ
  apply (muTensorTwoZetaEquiv F ℓ hζ₁).injective
  rw [map_zero, muTensorTwoZetaEquiv_transition hdvd hζ hζ₁]
  let u := muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ w
  have hu0 : (ℓ ^ n) • u = 0 := by
    change (ℓ ^ n) • muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ w = 0
    rw [← map_nsmul, hz, map_zero]
  have hdiv : ℓ ^ (n + 1) / ℓ = ℓ ^ n := by rw [pow_succ, Nat.mul_div_cancel _ hℓ.out.pos]
  refine Additive.toMul.injective (Subtype.ext ?_)
  rw [coe_toMul_kummerCoeffPow, hdiv, toMul_zero, Subgroup.coe_one]
  have hmul := congrArg (fun x : KummerCoeff F (ℓ ^ (n + 1)) ↦
    (x.toMul : (SeparableClosure F)ˣ)) hu0
  simpa [toMul_nsmul] using hmul

private theorem exact_muTensorTwoPrimeBockstein
    (F : Type*) [Field F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F))
    (b : MuTensorTwo F (ℓ ^ (n + 1))) :
    muTensorTwoPrimePowStepHom F ℓ n b = 0 ↔
      ∃ a : MuTensorTwo F ℓ, muTensorTwoPrimeBocksteinIncl F ℓ n hℓF a = b := by
  by_cases hn : n = 0
  · subst hn
    have hsub : Subsingleton (MuTensorTwo F (ℓ ^ 0)) := ⟨fun x y ↦ by
      have hx : 1 • x = 0 := nsmul_muTensorTwo_eq_zero (ℓ ^ 0) x
      have hy : 1 • y = 0 := nsmul_muTensorTwo_eq_zero (ℓ ^ 0) y
      rw [one_nsmul] at hx hy
      rw [hx, hy]⟩
    refine ⟨fun _ ↦ ?_, fun _ ↦ hsub.elim _ _⟩
    have htr := muTensorTwoPrimeBocksteinIncl_transition F ℓ 0 hℓF b
    rw [pow_zero, one_nsmul] at htr
    exact ⟨_, htr⟩
  · have hpos_n : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
    have hpos_s : 0 < ℓ ^ (n + 1) := pow_pos hℓ.out.pos (n + 1)
    have instNeZeroEll : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
    have instNeZeroLn : NeZero (ℓ ^ n) := ⟨hpos_n.ne'⟩
    have instNeZeroLs : NeZero (ℓ ^ (n + 1)) := ⟨hpos_s.ne'⟩
    obtain ⟨ζ, hζ⟩ :=
      exists_isPrimitiveRoot_separableClosure_of_isUnit (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
    have hdvd_step : ℓ ^ n ∣ ℓ ^ (n + 1) := Nat.pow_dvd_pow ℓ n.le_succ
    have hdvd_one : ℓ ∣ ℓ ^ (n + 1) := dvd_pow_self ℓ (Nat.succ_ne_zero n)
    have hdiv_step : ℓ ^ (n + 1) / ℓ ^ n = ℓ := by
      rw [pow_succ, Nat.mul_div_cancel_left _ hpos_n]
    have hζn : IsPrimitiveRoot (ζ ^ (ℓ ^ (n + 1) / ℓ ^ n)) (ℓ ^ n) :=
      isPrimitiveRoot_pow_div_of_dvd hpos_n hpos_s hdvd_step hζ
    let eZ : MuTensorTwo F (ℓ ^ (n + 1)) ≃+ ZMod (ℓ ^ (n + 1)) :=
      (muTensorTwoZetaZModLinearEquiv F (ℓ ^ (n + 1)) hζ).toAddEquiv
    constructor
    · intro hb
      have htr := muTensorTwoZetaEquiv_transition hdvd_step hζ hζn b
      have hb' : muTensorTwoTransition F hdvd_step b = 0 := hb
      rw [hb', map_zero] at htr
      let ub := muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ b
      have hub_ell : ℓ • ub = 0 := by
        refine Additive.toMul.injective (Subtype.ext ?_)
        rw [toMul_nsmul, toMul_zero, Subgroup.coe_pow, Subgroup.coe_one]
        have hmul := congrArg (fun x : KummerCoeff F (ℓ ^ n) ↦
          (x.toMul : (SeparableClosure F)ˣ)) htr.symm
        simpa [coe_toMul_kummerCoeffPow, hdiv_step] using hmul
      have hzb : ℓ • eZ b = 0 := by
        have hb_ell : ℓ • b = 0 :=
          (muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ).injective
            (by rw [map_nsmul, map_zero, hub_ell])
        rw [← map_nsmul, hb_ell, map_zero]
      have hdvd_val : ℓ ^ (n + 1) ∣ ℓ * (eZ b).val := by
        have hcast : (((ℓ * (eZ b).val : ℕ) : ZMod (ℓ ^ (n + 1)))) = 0 := by
          simpa [nsmul_eq_mul] using hzb
        exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hdvd_pow : ℓ ^ n ∣ (eZ b).val := by
        have hdvd2 : (ℓ * ℓ ^ n) ∣ ℓ * (eZ b).val := (pow_succ' ℓ n) ▸ hdvd_val
        exact (Nat.mul_dvd_mul_iff_left hℓ.out.pos).mp hdvd2
      obtain ⟨q, hq⟩ := hdvd_pow
      let w := eZ.symm (q : ZMod (ℓ ^ (n + 1)))
      have hw_pow : (ℓ ^ n) • w = b := by
        apply eZ.injective
        rw [map_nsmul, eZ.apply_symm_apply, nsmul_eq_mul, ← Nat.cast_mul, ← hq,
          ZMod.natCast_zmod_val]
      refine ⟨muTensorTwoTransition F hdvd_one w, ?_⟩
      rw [muTensorTwoPrimeBocksteinIncl_transition, hw_pow]
    · rintro ⟨a, rfl⟩
      obtain ⟨w, rfl⟩ := muTensorTwoTransition_surjective hdvd_one
        (isUnit_natCast_pow_of_isUnit hℓF (n + 1)) a
      rw [muTensorTwoPrimeBocksteinIncl_transition]
      apply (muTensorTwoZetaEquiv F (ℓ ^ n) hζn).injective
      rw [map_zero]
      change muTensorTwoZetaEquiv F (ℓ ^ n) hζn
        (muTensorTwoTransition F hdvd_step ((ℓ ^ n) • w)) = 0
      rw [muTensorTwoZetaEquiv_transition hdvd_step hζ hζn, map_nsmul, map_nsmul]
      exact nsmul_kummerCoeff_eq_zero F (ℓ ^ n) _

/-- Pushing `tateGaloisSymbol F ℓ hℓF z` along `muTensorTwoPrimeBocksteinIncl` yields
`tateGaloisSymbol F (ℓ ^ (n + 1)) _ ((ℓ ^ n) • z)`
(`\label{lem:ilc-gcs-mu-tensor-bockstein}`). -/
theorem explicitCoeff2_muTensorTwoPrimeBocksteinIncl_tateGaloisSymbol
    (F : Type*) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F))
    (z : MilnorK2 F) :
    explicitCoeff2 (AbsoluteGaloisGroup F) (MuTensorTwo F ℓ)
        (muTensorTwoPrimeBocksteinIncl F ℓ n hℓF) continuous_of_discreteTopology
        (tateGaloisSymbol F ℓ hℓF z) =
      tateGaloisSymbol F (ℓ ^ (n + 1)) (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
        ((ℓ ^ n) • z) := by
  have hdvd : ℓ ∣ ℓ ^ (n + 1) := dvd_pow_self ℓ (Nat.succ_ne_zero n)
  let hℓs : IsUnit ((ℓ ^ (n + 1) : ℕ) : F) := isUnit_natCast_pow_of_isUnit hℓF (n + 1)
  rw [← explicitCoeff2_tateGaloisSymbol_of_dvd F hdvd hℓs hℓF z,
    (tateGaloisSymbol F (ℓ ^ (n + 1)) (isUnit_natCast_pow_of_isUnit hℓF (n + 1))).map_nsmul]
  generalize tateGaloisSymbol F (ℓ ^ (n + 1)) (isUnit_natCast_pow_of_isUnit hℓF (n + 1)) z = y
  induction y using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitCoeff2_mk, explicitCoeff2_mk, ← QuotientAddGroup.mk_nsmul]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦ ?_))
    refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ p.1 p.2).trans ?_
    refine (congrArg (muTensorTwoPrimeBocksteinIncl F ℓ n hℓF)
      (cocyclesMap2_apply _ _ _ _ _ _ _ _ c p.1 p.2)).trans ?_
    exact muTensorTwoPrimeBocksteinIncl_transition F ℓ n hℓF (c.1 p)

/-- **Unconditional All-Prime-Power Galois Symbol Surjectivity on `MilnorK2 F`**
(Tate 1976, Theorem 3.2): for every number field $F$, odd prime $\ell \ne 2$, and exponent
$n \in \mathbb{N}$, `tateGaloisSymbol F (ℓ ^ n) hm` is unconditionally surjective
(`\label{thm:ilc-gcs-prime-pow-surj}`). -/
theorem surjective_tateGaloisSymbol_prime_pow
    {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ)
    (hm : IsUnit ((ℓ ^ n : ℕ) : F)) :
    Function.Surjective (tateGaloisSymbol F (ℓ ^ n) hm) := by
  have hℓF : IsUnit (ℓ : F) := (Nat.cast_ne_zero.mpr hℓ.out.ne_zero).isUnit
  have hhm : hm = isUnit_natCast_pow_of_isUnit hℓF n := Subsingleton.elim _ _
  subst hhm
  induction n with
  | zero =>
    intro y
    refine ⟨0, ?_⟩
    rw [(tateGaloisSymbol F (ℓ ^ 0) _).map_zero]
    have hy0 : 1 • y = 0 := nsmul_H2_muTensorTwo_eq_zero F (ℓ ^ 0) y
    rw [one_nsmul] at hy0
    exact hy0.symm
  | succ n ih =>
    intro y
    let π := muTensorTwoPrimePowStepHom F ℓ n
    have hπ_surj : Function.Surjective π :=
      muTensorTwoPrimePowTransition_surjective n.le_succ hℓF
    obtain ⟨z₀, hz₀⟩ := ih (explicitCoeff2 (AbsoluteGaloisGroup F)
      (MuTensorTwo F (ℓ ^ (n + 1))) π continuous_of_discreteTopology y)
    let y_diff := y - tateGaloisSymbol F (ℓ ^ (n + 1))
      (isUnit_natCast_pow_of_isUnit hℓF (n + 1)) z₀
    have hy_diff_ker : explicitCoeff2 (AbsoluteGaloisGroup F)
        (MuTensorTwo F (ℓ ^ (n + 1))) π continuous_of_discreteTopology y_diff = 0 := by
      have hstep : explicitCoeff2 (AbsoluteGaloisGroup F) (MuTensorTwo F (ℓ ^ (n + 1))) π
          continuous_of_discreteTopology
          (tateGaloisSymbol F (ℓ ^ (n + 1)) (isUnit_natCast_pow_of_isUnit hℓF (n + 1)) z₀) =
          tateGaloisSymbol F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓF n) z₀ :=
        explicitCoeff2_tateGaloisSymbol_of_dvd F (Nat.pow_dvd_pow ℓ n.le_succ)
          (isUnit_natCast_pow_of_isUnit hℓF (n + 1)) (isUnit_natCast_pow_of_isUnit hℓF n) z₀
      rw [AddMonoidHom.map_sub, hstep, hz₀, sub_self]
    obtain ⟨y₁, hy₁⟩ := exists_explicitCoeff2_eq_of_discrete_shortExact
      (muTensorTwoPrimeBocksteinIncl F ℓ n hℓF) π
      (injective_muTensorTwoPrimeBocksteinIncl F ℓ n hℓF) hπ_surj
      (exact_muTensorTwoPrimeBockstein F ℓ n hℓF) hy_diff_ker
    obtain ⟨a₁, b₁, hab₁⟩ := exists_milnorSymb_tateGaloisSymbol_prime_of_ne_two hℓ2 hℓF y₁
    refine ⟨z₀ + (ℓ ^ n) • milnorSymb F a₁ b₁, ?_⟩
    rw [(tateGaloisSymbol F (ℓ ^ (n + 1)) _).map_add,
      ← explicitCoeff2_muTensorTwoPrimeBocksteinIncl_tateGaloisSymbol F ℓ n hℓF,
      hab₁, hy₁, add_sub_cancel]

/-- **Unconditional Mod-$\ell^n$ Galois Symbol Surjectivity (`tateGaloisSymbolMod`)**: for every
number field $F$, odd prime $\ell \ne 2$, and $n \in \mathbb{N}$, `tateGaloisSymbolMod F (ℓ ^ n) hm`
is surjective (`\label{thm:ilc-gcs-prime-pow-surj}`). -/
theorem surjective_tateGaloisSymbolMod_prime_pow
    {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ)
    (hm : IsUnit ((ℓ ^ n : ℕ) : F)) :
    Function.Surjective (tateGaloisSymbolMod F (ℓ ^ n) hm) := fun y ↦ by
  obtain ⟨z, rfl⟩ := surjective_tateGaloisSymbol_prime_pow hℓ2 n hm y
  exact ⟨milnorK2ToMod F (ℓ ^ n) z, tateGaloisSymbolMod_milnorK2ToMod F (ℓ ^ n) hm z⟩

private theorem isSteinbergSymbol_tateGaloisSymbol {F : Type*} [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) :
    PaperLib.Algebra.KTheory.IsSteinbergSymbol (fun a b : Fˣ ↦
      Multiplicative.ofAdd (tateGaloisSymbol F m hm (milnorSymb F a b))) where
  map_mul_left a₁ a₂ b := by rw [milnorSymb_mul_left, map_add, ofAdd_add]
  map_mul_right a b₁ b₂ := by rw [milnorSymb_mul_right, map_add, ofAdd_add]
  steinberg u hu := by
    have hsum : (u : F) + (Units.mk0 (1 - (u : F)) hu : F) = 1 := add_sub_cancel (u : F) 1
    rw [milnorSymb_eq_zero_of_add_eq_one hsum, map_zero, ofAdd_zero]

/-- **Quillen–Milnor Algebraic $K_2$ Continuous Galois Symbol**
$\mathrm{Additive}(K_2(F)) \to_+ H^2(G_F, \mu_m^{\otimes 2})$, obtained by descending
`tateGaloisSymbol F m hm` along Matsumoto's isomorphism `PaperLib.Algebra.KTheory.k2SymbolLift`
(`\label{thm:ilc-gcs-prime-pow-surj}`). -/
@[expose]
def algebraicK2TateSymbol (F : Type*) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+
      H2 (AbsoluteGaloisGroup F) (MuTensorTwo F m) :=
  have hSt : PaperLib.Algebra.KTheory.IsSteinbergSymbol (fun a b : Fˣ ↦
      Multiplicative.ofAdd (tateGaloisSymbol F m hm (milnorSymb F a b))) := by
    exact isSteinbergSymbol_tateGaloisSymbol m hm
  { toFun := fun x ↦ Multiplicative.toAdd (PaperLib.Algebra.KTheory.k2SymbolLift hSt x.toMul)
    map_zero' := by rw [toMul_zero, map_one, toAdd_one]
    map_add' := fun x y ↦ by rw [toMul_add, map_mul, toAdd_mul] }

/-- Evaluation of `algebraicK2TateSymbol` on `PaperLib.Algebra.KTheory.milnorSym a b`
(`\label{thm:ilc-gcs-prime-pow-surj}`). -/
@[scoped simp]
theorem algebraicK2TateSymbol_milnorSym (F : Type*) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b : Fˣ) :
    algebraicK2TateSymbol F m hm (Additive.ofMul (PaperLib.Algebra.KTheory.milnorSym a b)) =
      tateGaloisSymbol F m hm (milnorSymb F a b) := by
  change Multiplicative.toAdd (PaperLib.Algebra.KTheory.k2SymbolLift
    (isSteinbergSymbol_tateGaloisSymbol m hm)
    (Additive.toMul (Additive.ofMul (PaperLib.Algebra.KTheory.milnorSym a b)))) = _
  rw [toMul_ofMul, PaperLib.Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd]

/-- **Unconditional Prime-Power Surjectivity of `algebraicK2TateSymbol`**: for every number field
$F$, odd prime $\ell \ne 2$, and $n \in \mathbb{N}$,
$\mathrm{Additive}(K_2(F)) \to_+ H^2(G_F, \mu_{\ell^n}^{\otimes 2})$ is surjective
(`\label{thm:ilc-gcs-prime-pow-surj}`). -/
theorem surjective_algebraicK2TateSymbol_prime_pow
    {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ)
    (hm : IsUnit ((ℓ ^ n : ℕ) : F)) :
    Function.Surjective (algebraicK2TateSymbol F (ℓ ^ n) hm) := by
  have hcomp : ∀ z : MilnorK2 F, ∃ w : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F),
      algebraicK2TateSymbol F (ℓ ^ n) hm w = tateGaloisSymbol F (ℓ ^ n) hm z := fun z ↦
    MilnorK2.induction_on
      (P := fun q ↦ ∃ w : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F),
        algebraicK2TateSymbol F (ℓ ^ n) hm w = tateGaloisSymbol F (ℓ ^ n) hm q) z
      (fun a b ↦ ⟨Additive.ofMul (PaperLib.Algebra.KTheory.milnorSym a b),
        algebraicK2TateSymbol_milnorSym F (ℓ ^ n) hm a b⟩)
      (fun z₁ z₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
        ⟨w₁ + w₂, by rw [(algebraicK2TateSymbol F (ℓ ^ n) hm).map_add,
          (tateGaloisSymbol F (ℓ ^ n) hm).map_add, hw₁, hw₂]⟩)
  intro y
  obtain ⟨z, rfl⟩ := surjective_tateGaloisSymbol_prime_pow hℓ2 n hm y
  exact hcomp z

end BaseFieldPrimePowerSurjectivity

/-! ### 3. $\ell$-Adic Inflation Pullback Descent & Finite $\mathbb{Z}_\ell$-Module Nakayama -/

section PadicInflationDescentAndNakayama

/-- Abstract injective-inflation pullback homomorphism: given an injective additive homomorphism
$\mathrm{inf} : H_S \to_+ H$ and $\Phi : K \to_+ H$ landing in $\mathrm{im}(\mathrm{inf})$,
constructs $\mathrm{ch}_S : K \to_+ H_S$ satisfying $\mathrm{inf} \circ \mathrm{ch}_S = \Phi$
(`\label{thm:ilc-gcs-inflation-pullback}`). -/
@[expose]
def injectiveInflationPullbackHom {K H_S H : Type*} [AddCommGroup K] [AddCommGroup H_S]
    [AddCommGroup H] (inf : H_S →+ H) (hinf : Function.Injective inf)
    (Φ : K →+ H) (hrange : ∀ x : K, ∃ y : H_S, inf y = Φ x) :
    K →+ H_S where
  toFun x := Classical.choose (hrange x)
  map_zero' := hinf (by
    have h0 := Classical.choose_spec (hrange 0)
    rw [h0, Φ.map_zero, inf.map_zero])
  map_add' x₁ x₂ := hinf (by
    have h12 := Classical.choose_spec (hrange (x₁ + x₂))
    have h1 := Classical.choose_spec (hrange x₁)
    have h2 := Classical.choose_spec (hrange x₂)
    rw [inf.map_add, h12, h1, h2, Φ.map_add])

/-- Defining factorization `inf (injectiveInflationPullbackHom inf hinf Φ hrange x) = Φ x`
(`\label{thm:ilc-gcs-inflation-pullback}`). -/
@[scoped simp]
theorem inf_injectiveInflationPullbackHom {K H_S H : Type*} [AddCommGroup K] [AddCommGroup H_S]
    [AddCommGroup H] (inf : H_S →+ H) (hinf : Function.Injective inf)
    (Φ : K →+ H) (hrange : ∀ x : K, ∃ y : H_S, inf y = Φ x) (x : K) :
    inf (injectiveInflationPullbackHom inf hinf Φ hrange x) = Φ x :=
  Classical.choose_spec (hrange x)

/-- Uniqueness of `injectiveInflationPullbackHom` (`\label{thm:ilc-gcs-inflation-pullback}`). -/
theorem injectiveInflationPullbackHom_unique {K H_S H : Type*} [AddCommGroup K] [AddCommGroup H_S]
    [AddCommGroup H] (inf : H_S →+ H) (hinf : Function.Injective inf)
    (Φ : K →+ H) (hrange : ∀ x : K, ∃ y : H_S, inf y = Φ x)
    (ψ : K →+ H_S) (hψ : ∀ x : K, inf (ψ x) = Φ x) :
    ψ = injectiveInflationPullbackHom inf hinf Φ hrange :=
  AddMonoidHom.ext fun x ↦
    hinf ((hψ x).trans (inf_injectiveInflationPullbackHom inf hinf Φ hrange x).symm)

/-- **Unconditional $\ell$-Adic Inflation Pullback Chern Homomorphism** into
`H2 (sRamifiedGaloisGroup F S) (PadicTateTwist ... 2)`, descending any global homomorphism
$\Phi : K \to_+ H^2(G_F, \mathbb{Z}_\ell(2))$ whose image lies in the $\ell$-adic inflation image,
without any finite-level inflation injectivity assumption
(`\label{thm:ilc-gcs-inflation-pullback}`). -/
@[expose]
def sRamifiedChernPullback (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    {K : Type*} [AddCommGroup K]
    (Φ : K →+ H2 (Field.absoluteGaloisGroup F)
      (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2))
    (hrange : ∀ x : K, ∃ y, sRamifiedPadicInflation ℓ F S hSℓ 2 y = Φ x) :
    K →+ H2 (sRamifiedGaloisGroup F S)
      (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 2) :=
  injectiveInflationPullbackHom (sRamifiedPadicInflation ℓ F S hSℓ 2)
    (injective_sRamifiedPadicInflation_two ℓ F S hSℓ) Φ hrange

/-- Factorization `sRamifiedPadicInflation ∘ sRamifiedChernPullback = Φ`
(`\label{thm:ilc-gcs-inflation-pullback}`). -/
@[scoped simp]
theorem sRamifiedPadicInflation_sRamifiedChernPullback (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    {K : Type*} [AddCommGroup K]
    (Φ : K →+ H2 (Field.absoluteGaloisGroup F)
      (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2))
    (hrange : ∀ x : K, ∃ y, sRamifiedPadicInflation ℓ F S hSℓ 2 y = Φ x) (x : K) :
    sRamifiedPadicInflation ℓ F S hSℓ 2 (sRamifiedChernPullback ℓ S hSℓ Φ hrange x) = Φ x :=
  inf_injectiveInflationPullbackHom _ _ Φ hrange x

/-- Counterpart $\ell$-adic inflation pullback Chern homomorphism on `SouleEtaleChern`'s
`unramifiedOutsideGaloisGroup F S` quotient (`\label{thm:ilc-gcs-inflation-pullback}`). -/
@[expose]
def unramifiedOutsideChernPullback (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    (hM : Iwasawa.unramifiedOutsideMaximalField F S = sSup (sRamifiedFieldSet F S))
    {K : Type*} [AddCommGroup K]
    (Φ : K →+ H2 (Field.absoluteGaloisGroup F)
      (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2))
    (hrange : ∀ x : K, ∃ y, padicTateTwistInflationOfEqSSup ℓ F S hSℓ 2 y = Φ x) :
    K →+ H2 (Iwasawa.unramifiedOutsideGaloisGroup F S)
      (Iwasawa.PadicTateTwist (Iwasawa.unramifiedOutsideCyclotomicChar ℓ F S hSℓ) 2) :=
  injectiveInflationPullbackHom (padicTateTwistInflationOfEqSSup ℓ F S hSℓ 2)
    (injective_padicTateTwistInflation_two_of_eq_sSup ℓ F S hSℓ hM) Φ hrange

/-- Factorization `padicTateTwistInflationOfEqSSup ∘ unramifiedOutsideChernPullback = Φ`
(`\label{thm:ilc-gcs-inflation-pullback}`). -/
@[scoped simp]
theorem padicTateTwistInflation_unramifiedOutsideChernPullback (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    (hM : Iwasawa.unramifiedOutsideMaximalField F S = sSup (sRamifiedFieldSet F S))
    {K : Type*} [AddCommGroup K]
    (Φ : K →+ H2 (Field.absoluteGaloisGroup F)
      (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2))
    (hrange : ∀ x : K, ∃ y, padicTateTwistInflationOfEqSSup ℓ F S hSℓ 2 y = Φ x) (x : K) :
    padicTateTwistInflationOfEqSSup ℓ F S hSℓ 2
        (unramifiedOutsideChernPullback ℓ S hSℓ hM Φ hrange x) = Φ x :=
  inf_injectiveInflationPullbackHom _ _ Φ hrange x

/-- $G$-equivariant $\mathbb{Z}_\ell$-scalar endomorphism on `Iwasawa.PadicTateTwist χ i`
(`\label{thm:ilc-gcs-padic-nakayama}`). -/
@[expose]
def padicTateTwistScaleHom {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (c : ℤ_[ℓ]) :
    Iwasawa.PadicTateTwist χ i →+[G] Iwasawa.PadicTateTwist χ i where
  toFun x := ⟨c * x.val⟩
  map_zero' := Iwasawa.PadicTateTwist.ext (mul_zero c)
  map_add' x y := Iwasawa.PadicTateTwist.ext (mul_add c x.val y.val)
  map_smul' g x := Iwasawa.PadicTateTwist.ext <| by
    change c * (((χ g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val) =
      ((χ g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (c * x.val)
    ring

private theorem continuous_padicTateTwistScaleHom {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (c : ℤ_[ℓ]) :
    Continuous (padicTateTwistScaleHom χ i c) :=
  (Iwasawa.PadicTateTwist.isInducing_val χ i).continuous_iff.mpr <|
    continuous_const.mul (Iwasawa.PadicTateTwist.isInducing_val χ i).continuous

/-- Continuous $\mathbb{Z}_\ell$-scalar endomorphism of $H^2(G, \mathbb{Z}_\ell(i))$ induced by
multiplication by $c \in \mathbb{Z}_\ell$ on `Iwasawa.PadicTateTwist χ i`
(`\label{thm:ilc-gcs-padic-nakayama}`). -/
@[expose]
def padicTateTwistH2Scale {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (c : ℤ_[ℓ]) :
    H2 G (Iwasawa.PadicTateTwist χ i) →+ H2 G (Iwasawa.PadicTateTwist χ i) :=
  explicitCoeff2 G (Iwasawa.PadicTateTwist χ i) (padicTateTwistScaleHom χ i c)
    (by exact continuous_padicTateTwistScaleHom χ i c)

private abbrev padicScaleCocycle {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (c : ℤ_[ℓ])
    (z : Z2 G (Iwasawa.PadicTateTwist χ i)) : Z2 G (Iwasawa.PadicTateTwist χ i) :=
  cocyclesMap2 G (Iwasawa.PadicTateTwist χ i) G (Iwasawa.PadicTateTwist χ i)
    (ContinuousMonoidHom.id G) (padicTateTwistScaleHom χ i c)
    (continuous_padicTateTwistScaleHom χ i c)
    (fun g x ↦ map_smul (padicTateTwistScaleHom χ i c) g x) z

private theorem padicScaleCocycle_apply {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (c : ℤ_[ℓ])
    (z : Z2 G (Iwasawa.PadicTateTwist χ i)) (p : G × G) :
    (padicScaleCocycle χ i c z).1 p = ⟨c * (z.1 p).val⟩ :=
  cocyclesMap2_apply G (Iwasawa.PadicTateTwist χ i) G (Iwasawa.PadicTateTwist χ i)
    (ContinuousMonoidHom.id G) (padicTateTwistScaleHom χ i c)
    (continuous_padicTateTwistScaleHom χ i c)
    (fun g x ↦ map_smul (padicTateTwistScaleHom χ i c) g x) z p.1 p.2

private theorem padicTateTwistH2Scale_one {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (y : H2 G (Iwasawa.PadicTateTwist χ i)) :
    padicTateTwistH2Scale χ i 1 y = y :=
  QuotientAddGroup.induction_on y fun z ↦ by
    unfold padicTateTwistH2Scale
    rw [explicitCoeff2_mk]
    exact congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦
      (padicScaleCocycle_apply χ i 1 z p).trans (Iwasawa.PadicTateTwist.ext (one_mul (z.1 p).val))))

private theorem padicTateTwistH2Scale_mul {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (a b : ℤ_[ℓ]) (y : H2 G (Iwasawa.PadicTateTwist χ i)) :
    padicTateTwistH2Scale χ i (a * b) y =
      padicTateTwistH2Scale χ i a (padicTateTwistH2Scale χ i b y) :=
  QuotientAddGroup.induction_on y fun z ↦ by
    unfold padicTateTwistH2Scale
    rw [explicitCoeff2_mk, explicitCoeff2_mk, explicitCoeff2_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦ ?_))
    rw [padicScaleCocycle_apply, padicScaleCocycle_apply, padicScaleCocycle_apply]
    exact Iwasawa.PadicTateTwist.ext (mul_assoc a b (z.1 p).val)

private theorem padicTateTwistH2Scale_add {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (a b : ℤ_[ℓ]) (y : H2 G (Iwasawa.PadicTateTwist χ i)) :
    padicTateTwistH2Scale χ i (a + b) y =
      padicTateTwistH2Scale χ i a y + padicTateTwistH2Scale χ i b y :=
  QuotientAddGroup.induction_on y fun z ↦ by
    unfold padicTateTwistH2Scale
    rw [explicitCoeff2_mk, explicitCoeff2_mk, explicitCoeff2_mk, ← QuotientAddGroup.mk_add]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦ ?_))
    apply Iwasawa.PadicTateTwist.ext
    rw [AddSubgroup.coe_add, Pi.add_apply, Iwasawa.PadicTateTwist.val_add,
      padicScaleCocycle_apply, padicScaleCocycle_apply, padicScaleCocycle_apply]
    exact add_mul a b (z.1 p).val

private theorem padicTateTwistH2Scale_zero {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (y : H2 G (Iwasawa.PadicTateTwist χ i)) :
    padicTateTwistH2Scale χ i 0 y = 0 :=
  QuotientAddGroup.induction_on y fun z ↦ by
    unfold padicTateTwistH2Scale
    rw [explicitCoeff2_mk, ← QuotientAddGroup.mk_zero]
    exact congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦
      (padicScaleCocycle_apply χ i 0 z p).trans
        (Iwasawa.PadicTateTwist.ext (zero_mul (z.1 p).val))))

/-- Canonical $\mathbb{Z}_\ell$-module structure on $H^2(G, \mathbb{Z}_\ell(i))$ induced by
`padicTateTwistH2Scale` (`\label{thm:ilc-gcs-padic-nakayama}`). -/
@[instance_reducible, expose]
def padicTateTwistH2Module {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) :
    Module ℤ_[ℓ] (H2 G (Iwasawa.PadicTateTwist χ i)) where
  smul c y := padicTateTwistH2Scale χ i c y
  one_smul := by exact padicTateTwistH2Scale_one χ i
  mul_smul := by exact padicTateTwistH2Scale_mul χ i
  smul_zero c := map_zero (padicTateTwistH2Scale χ i c)
  smul_add c := map_add (padicTateTwistH2Scale χ i c)
  add_smul := by exact padicTateTwistH2Scale_add χ i
  zero_smul := by exact padicTateTwistH2Scale_zero χ i

/-- **Finite $\mathbb{Z}_\ell$-Modules Are Automatically $\ell$-Power Torsion**: for any prime
$\ell$ and any finite $\mathbb{Z}_\ell$-module $M$, there exists $a \in \mathbb{N}$ such that
$(\ell^a) \cdot m = 0$ for every $m \in M$ (`\label{thm:ilc-gcs-padic-nakayama}`). -/
theorem exists_pow_nsmul_eq_zero_of_finite_padicModule (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M] [Finite M] :
    ∃ a : ℕ, ∀ m : M, (ℓ ^ a) • m = 0 := by
  let N : ℕ := Nat.card M
  have hN_pos : 0 < N := Nat.card_pos
  let a : ℕ := N.factorization ℓ
  let d : ℕ := N / ℓ ^ a
  have hN_eq : ℓ ^ a * d = N := Nat.ordProj_mul_ordCompl_eq_self N ℓ
  have hd_cop : Nat.Coprime ℓ d := Nat.coprime_ordCompl hℓ.out hN_pos.ne'
  obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_of_coprime hd_cop
  refine ⟨a, fun m ↦ ?_⟩
  let instFinM : Fintype M := Fintype.ofFinite M
  have hcard_zero : N • m = 0 := by
    rw [show N = Fintype.card M from Nat.card_eq_fintype_card]
    exact card_nsmul_eq_zero
  have hd_zero : (d : ℤ_[ℓ]) • ((ℓ ^ a) • m) = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← mul_nsmul, hN_eq]
    exact hcard_zero
  calc
    (ℓ ^ a) • m = ((↑u⁻¹ : ℤ_[ℓ]) * (u : ℤ_[ℓ])) • ((ℓ ^ a) • m) := by
      rw [Units.inv_mul, one_smul]
    _ = (↑u⁻¹ : ℤ_[ℓ]) • ((d : ℤ_[ℓ]) • ((ℓ ^ a) • m)) := by
      rw [mul_smul, hu]
    _ = 0 := by rw [hd_zero, smul_zero]

/-- **Nakayama Surjectivity for Additive Homomorphisms into Finite $\mathbb{Z}_\ell$-Modules**:
if $M$ is a finite $\mathbb{Z}_\ell$-module and $f : K \to_+ M$ satisfies $M = f(K) + \ell M$, then
$f$ is surjective (`\label{thm:ilc-gcs-padic-nakayama}`). -/
theorem surjective_of_finite_padicModule_of_mod_prime (ℓ : ℕ) [Fact ℓ.Prime]
    {K M : Type*} [AddCommGroup K] [AddCommGroup M] [Module ℤ_[ℓ] M] [Finite M]
    (f : K →+ M) (hmod : ∀ m : M, ∃ (x : K) (m' : M), m = f x + ℓ • m') :
    Function.Surjective f := by
  obtain ⟨a, ha⟩ := exists_pow_nsmul_eq_zero_of_finite_padicModule ℓ M
  have hpow : ∀ (k : ℕ) (m : M), ∃ (x : K) (m' : M), m = f x + (ℓ ^ k) • m' := by
    intro k
    induction k with
    | zero =>
      intro m
      exact ⟨0, m, by rw [f.map_zero, zero_add, pow_zero, one_nsmul]⟩
    | succ k ih =>
      intro m
      obtain ⟨x₁, m₁, hm₁⟩ := ih m
      obtain ⟨x₂, m₂, hm₂⟩ := hmod m₁
      refine ⟨x₁ + (ℓ ^ k) • x₂, m₂, ?_⟩
      rw [hm₁, hm₂, smul_add, f.map_add, f.map_nsmul, ← mul_nsmul, ← pow_succ', add_assoc]
  intro m
  obtain ⟨x, m', hm⟩ := hpow a m
  refine ⟨x, ?_⟩
  rw [hm, ha m', add_zero]

/-- **Nakayama Surjectivity on Finite $H^2(G, \mathbb{Z}_\ell(i))$**: when
$H^2(G, \mathbb{Z}_\ell(i))$ is finite and every class lies in
$\mathrm{im}(f) + \ell \cdot H^2(G, \mathbb{Z}_\ell(i))$, $f : K \to_+ H^2(G, \mathbb{Z}_\ell(i))$
is surjective (`\label{thm:ilc-gcs-padic-nakayama}`). -/
theorem surjective_padicTateTwistH2_of_finite_of_mod_prime {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {i : ℤ} [Finite (H2 G (Iwasawa.PadicTateTwist χ i))]
    {K : Type*} [AddCommGroup K] (f : K →+ H2 G (Iwasawa.PadicTateTwist χ i))
    (hmod : ∀ y : H2 G (Iwasawa.PadicTateTwist χ i),
      ∃ (x : K) (y' : H2 G (Iwasawa.PadicTateTwist χ i)), y = f x + ℓ • y') :
    Function.Surjective f := by
  let instModH2 : Module ℤ_[ℓ] (H2 G (Iwasawa.PadicTateTwist χ i)) := padicTateTwistH2Module χ i
  exact surjective_of_finite_padicModule_of_mod_prime ℓ f hmod

/-- **Nakayama Descent of Surjectivity Across Any Injective Inflation Homomorphism**: if
$\mathrm{inf} : M_S \to_+ M$ is injective, $M_S$ is a finite $\mathbb{Z}_\ell$-module, and
$\Phi : K \to_+ M$ lands in $\mathrm{im}(\mathrm{inf})$ and spans $\mathrm{im}(\mathrm{inf})$ modulo
$\ell$, then `injectiveInflationPullbackHom inf hinf Φ hrange` is surjective
(`\label{thm:ilc-gcs-etale-chern-descent}`). -/
theorem surjective_injectiveInflationPullbackHom_of_finite_of_mod_prime
    (ℓ : ℕ) [Fact ℓ.Prime] {K M_S M : Type*} [AddCommGroup K] [AddCommGroup M_S]
    [Module ℤ_[ℓ] M_S] [Finite M_S] [AddCommGroup M]
    (inf : M_S →+ M) (hinf : Function.Injective inf) (Φ : K →+ M)
    (hrange : ∀ x : K, ∃ y : M_S, inf y = Φ x)
    (hmod : ∀ y : M_S, ∃ (x : K) (y' : M_S), inf y = Φ x + ℓ • inf y') :
    Function.Surjective (injectiveInflationPullbackHom inf hinf Φ hrange) := by
  let ch := injectiveInflationPullbackHom inf hinf Φ hrange
  refine surjective_of_finite_padicModule_of_mod_prime ℓ ch fun y ↦ ?_
  obtain ⟨x, y', hglob⟩ := hmod y
  refine ⟨x, y', hinf ?_⟩
  have hrhs : inf (ch x + ℓ • y') = Φ x + ℓ • inf y' := by
    rw [inf.map_add, inf.map_nsmul]
    exact congrArg (· + ℓ • inf y') (inf_injectiveInflationPullbackHom inf hinf Φ hrange x)
  exact hglob.trans hrhs.symm

/-- Unconditional descent of étale Chern surjectivity onto `sRamifiedGaloisGroup F Sℓ`
(`\label{thm:ilc-gcs-etale-chern-descent}`). -/
theorem surjective_sRamifiedChern_primesAbove_of_padicInflation
    (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    [Finite (H2 (sRamifiedGaloisGroup F (Iwasawa.primesAboveSet F ℓ))
      (Iwasawa.PadicTateTwist
        (sRamifiedCyclotomicChar ℓ F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl) 2))]
    (Φ : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)) →+
      H2 (Field.absoluteGaloisGroup F)
        (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2))
    (hrange : ∀ x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)),
      ∃ y, sRamifiedPadicInflation ℓ F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl 2 y = Φ x)
    (hmod_global : ∀ y : H2 (sRamifiedGaloisGroup F (Iwasawa.primesAboveSet F ℓ))
        (Iwasawa.PadicTateTwist
          (sRamifiedCyclotomicChar ℓ F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl) 2),
      ∃ x y',
        sRamifiedPadicInflation ℓ F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl 2 y =
          Φ x + ℓ •
            sRamifiedPadicInflation ℓ F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl 2 y') :
    Function.Surjective
      (sRamifiedChernPullback ℓ (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl Φ hrange) := by
  let instModS := padicTateTwistH2Module
    (sRamifiedCyclotomicChar ℓ F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl) 2
  exact surjective_injectiveInflationPullbackHom_of_finite_of_mod_prime ℓ _ _ Φ hrange hmod_global

/-- **Descent of Étale Chern Surjectivity onto $H^2(G_{F, S_\ell}, \mathbb{Z}_\ell(2))$**
(Soulé 1979, Theorem 1 / §III.1): let $F$ be a number field and $\ell$ a prime such that
$H^2(G_{F, S_\ell}, \mathbb{Z}_\ell(2))$ is finite. Given a global Chern homomorphism
$\Phi : \mathrm{Additive}(K_2(\mathcal{O}_F)) \to_+ H^2(G_F, \mathbb{Z}_\ell(2))$ landing in the
image of $\ell$-adic inflation `padicTateTwistInflationOfEqSSup` and spanning that inflation image
modulo $\ell$, $\Phi$ descends uniquely via unconditional $\ell$-adic inflation injectivity to a
**surjective** étale Chern homomorphism
$\mathrm{Additive}(K_2(\mathcal{O}_F)) \twoheadrightarrow H^2(G_{F, S_\ell}, \mathbb{Z}_\ell(2))$
(`\label{thm:ilc-gcs-etale-chern-descent}`). -/
theorem surjective_etaleChern_primesAbove_of_padicInflation
    (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    (hM : Iwasawa.unramifiedOutsideMaximalField F (Iwasawa.primesAboveSet F ℓ) =
      sSup (sRamifiedFieldSet F (Iwasawa.primesAboveSet F ℓ)))
    [Finite (H2 (Iwasawa.unramifiedOutsideGaloisGroup F (Iwasawa.primesAboveSet F ℓ))
      (Iwasawa.PadicTateTwist
        (Iwasawa.unramifiedOutsideCyclotomicChar ℓ F (Iwasawa.primesAboveSet F ℓ)
          Set.Subset.rfl) 2))]
    (Φ : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)) →+
      H2 (Field.absoluteGaloisGroup F)
        (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2))
    (hrange : ∀ x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)),
      ∃ y, padicTateTwistInflationOfEqSSup ℓ F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl 2 y =
        Φ x)
    (hmod_global : ∀ y : H2 (Iwasawa.unramifiedOutsideGaloisGroup F (Iwasawa.primesAboveSet F ℓ))
        (Iwasawa.PadicTateTwist
          (Iwasawa.unramifiedOutsideCyclotomicChar ℓ F (Iwasawa.primesAboveSet F ℓ)
            Set.Subset.rfl) 2),
      ∃ x y',
        padicTateTwistInflationOfEqSSup ℓ F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl 2 y =
          Φ x + ℓ •
            padicTateTwistInflationOfEqSSup ℓ F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl 2 y') :
    Function.Surjective
      (unramifiedOutsideChernPullback ℓ (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl hM
        Φ hrange) := by
  let instModU := padicTateTwistH2Module
    (Iwasawa.unramifiedOutsideCyclotomicChar ℓ F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl) 2
  exact surjective_injectiveInflationPullbackHom_of_finite_of_mod_prime ℓ _ _ Φ hrange hmod_global

end PadicInflationDescentAndNakayama

/-! ### 4. Concrete Rational Producers and $\ell = 2$ Archimedean Sharpness -/

section ConcreteExamplesAndSharpness

private theorem exists_nonzero_sBrauerTorsion_of_natCard
    {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))} {m n : ℕ}
    (hm : m ≠ 0) (hcard : Nat.card (sBrauerTorsion K S m) = n) (hn : 1 < n) :
    ∃ x : sBrauerTorsion K S m, x ≠ 0 := by
  have instFinSBr : Finite (sBrauerTorsion K S m) := finite_sBrauerTorsion K S hm
  have hlt : 1 < Nat.card (sBrauerTorsion K S m) := hcard ▸ hn
  have instNT : Nontrivial (sBrauerTorsion K S m) := Finite.one_lt_card_iff_nontrivial.mp hlt
  exact exists_ne 0

private theorem exists_nonzero_archimedean_of_not_subsingleton_singleton_sBrauerTorsion
    {K : Type} [Field K] [NumberField K] {v₀ : HeightOneSpectrum (𝓞 K)} {m : ℕ}
    (h : ¬ Subsingleton (sBrauerTorsion K {v₀} m)) :
    ∃ x : Br K, m • x = 0 ∧ x ≠ 0 ∧ ∃ w : InfinitePlace K, infiniteInvAt K w x ≠ 0 := by
  have instNontriv : Nontrivial (sBrauerTorsion K {v₀} m) := not_subsingleton_iff_nontrivial.mp h
  obtain ⟨qSub, hqSub_ne⟩ := exists_ne (0 : sBrauerTorsion K {v₀} m)
  obtain ⟨hqS, hqm⟩ := (mem_sBrauerTorsion_iff K).mp qSub.2
  have hq_ne : (qSub : Br K) ≠ 0 := fun h0 ↦ hqSub_ne (Subtype.ext h0)
  refine ⟨(qSub : Br K), hqm, hq_ne, ?_⟩
  by_contra h_none
  have h_all : ∀ w : InfinitePlace K, infiniteInvAt K w (qSub : Br K) = 0 :=
    fun w ↦ Classical.not_not.mp fun hw ↦ h_none ⟨w, hw⟩
  have hsum := sum_finiteInvAt_add_sum_infiniteInvAt_eq_zero K hqS
  have hinf_zero : ∑ w : InfinitePlace K, infiniteInvAt K w (qSub : Br K) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ h_all w
  rw [hinf_zero, add_zero, Finset.sum_singleton] at hsum
  have hloc0 : ∀ v : HeightOneSpectrum (𝓞 K), finiteInvAt K v (qSub : Br K) = 0 := fun v ↦ by
    by_cases hv : v = v₀
    · rwa [hv]
    · exact hqS v (Finset.notMem_singleton.mpr hv)
  have hbr0 : (qSub : Br K) = 0 := by
    apply brLocalization_injective K
    rw [(brLocalization K).map_zero]
    exact Prod.ext
      (DFinsupp.ext fun v ↦ by
        rw [brLocalization_fst_apply, Prod.fst_zero, DFinsupp.coe_zero, Pi.zero_apply]
        exact (finiteInvAt_eq_zero_iff K v _).mp (hloc0 v))
      (funext fun w ↦ by
        rw [brLocalization_snd_apply, Prod.snd_zero, Pi.zero_apply]
        exact (infiniteInvAt_eq_zero_iff K w _).mp (h_all w))
  exact hq_ne hbr0

/-- **Concrete Producer 1 ($\mathbb{Q}$ at all prime powers $3^n, 5^n$ & $\mathbb{Q}(\mu_3)$ cubic
single-symbol realization)**: unconditional surjectivity of `tateGaloisSymbolMod ℚ (3 ^ n)`,
`tateGaloisSymbolMod ℚ (5 ^ n)`, and `algebraicK2TateSymbol ℚ (3 ^ n)` for all $n \in \mathbb{N}$,
together with explicit single-symbol realization of a non-zero $\{3, 5\}$-supported cubic Brauer
class over $\mathbb{Q}(\mu_3)$ by a non-vanishing pure Milnor symbol
(`\label{thm:ilc-gcs-rational-sharpness}`). -/
theorem rat_prime_pow_galoisSymbol_and_cubic_symbol :
    (∀ n : ℕ, Function.Surjective (tateGaloisSymbolMod ℚ (3 ^ n)
      (isUnit_natCast_pow_of_isUnit (by norm_num : IsUnit (3 : ℚ)) n))) ∧
      (∀ n : ℕ, Function.Surjective (tateGaloisSymbolMod ℚ (5 ^ n)
        (isUnit_natCast_pow_of_isUnit (by norm_num : IsUnit (5 : ℚ)) n))) ∧
      (∀ n : ℕ, Function.Surjective (algebraicK2TateSymbol ℚ (3 ^ n)
        (isUnit_natCast_pow_of_isUnit (by norm_num : IsUnit (3 : ℚ)) n))) ∧
      (∃ (E : Type) (hFE : Field E), NumberField E ∧ ∃ (h3E : IsUnit (3 : E)) (a b : Eˣ),
        tateGaloisSymbolMod E 3 h3E (milnorSymbMod E 3 a b) ≠ 0) := by
  let hPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let hPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h3_ne : (3 : ℕ) ≠ 2 := by decide
  have h5_ne : (5 : ℕ) ≠ 2 := by decide
  refine ⟨fun n ↦ surjective_tateGaloisSymbolMod_prime_pow h3_ne n _,
    fun n ↦ surjective_tateGaloisSymbolMod_prime_pow h5_ne n _,
    fun n ↦ surjective_algebraicK2TateSymbol_prime_pow h3_ne n _, ?_⟩
  have instNeZero3 : NeZero 3 := ⟨by decide⟩
  have h3Q : IsUnit (3 : ℚ) := by norm_num
  obtain ⟨ζs, hζs⟩ := exists_isPrimitiveRoot_separableClosure_of_isUnit h3Q
  let E₃ : IntermediateField ℚ (SeparableClosure ℚ) :=
    IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ 3 = 1}
  have instCycE₃ : IsCyclotomicExtension {3} ℚ E₃ := hζs.isCyclotomicExtension_adjoin_nth_roots
  have instFinE₃ : FiniteDimensional ℚ E₃ := IsCyclotomicExtension.finiteDimensional {3} ℚ E₃
  have instNumE₃ : NumberField E₃ := NumberField.of_module_finite ℚ E₃
  let ζ₃ : E₃ := ⟨ζs, IntermediateField.subset_adjoin ℚ _ hζs.pow_eq_one⟩
  have hζ₃ : IsPrimitiveRoot ζ₃ 3 :=
    (IsPrimitiveRoot.map_iff_of_injective E₃.val.injective).mp hζs
  have h3E₃ : IsUnit (3 : E₃) := (Nat.cast_ne_zero.mpr (by decide : 3 ≠ 0)).isUnit
  obtain ⟨xSub, hxSub_ne⟩ := exists_nonzero_sBrauerTorsion_of_natCard (by decide)
    natCard_sBrauerTorsion_rat_three_five (by decide)
  let xQ : Br ℚ := xSub.1
  have hxQ_ne : xQ ≠ 0 := fun h0 ↦ hxSub_ne (Subtype.ext h0)
  have hxQ_tor : 3 • xQ = 0 := ((mem_sBrauerTorsion_iff ℚ).mp xSub.2).2
  let xE₃ : Br E₃ := brBaseChange ℚ E₃ xQ
  have hxE₃_ne : xE₃ ≠ 0 := by
    intro h0
    have hres0 : brRes ℚ E₃ E₃.val xQ = 0 := by
      rw [← brBaseChange_eq_brRes ℚ E₃ E₃.val]
      exact h0
    have hd_zero : Module.finrank ℚ E₃ • xQ = 0 := by
      rw [← brCor_brRes ℚ E₃ E₃.val xQ, hres0, (brCor ℚ E₃ E₃.val).map_zero]
    have hd_cop : Nat.Coprime (Module.finrank ℚ E₃) 3 := by
      simpa using cyclotomic_finrank_coprime_pow ℚ E₃ (by decide : Nat.Prime 3) 1
    have hxQ_eq0 : xQ = 0 := by
      have htor_all : ∀ z : AddSubgroup.torsionBy (Br ℚ) (3 : ℤ), 3 • z = 0 := fun z ↦
        Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp z.2)
      let tSub : AddSubgroup.torsionBy (Br ℚ) (3 : ℤ) :=
        ⟨xQ, AddSubgroup.torsionBy.nsmul_iff.mpr hxQ_tor⟩
      have hsub_d : Module.finrank ℚ E₃ • tSub = 0 := Subtype.ext hd_zero
      have hcancel := coprimeModularInverse_nsmul_cancel htor_all hd_cop tSub
      rw [hsub_d, smul_zero] at hcancel
      exact congrArg Subtype.val hcancel.symm
    exact hxQ_ne hxQ_eq0
  have hxE₃_tor : 3 • xE₃ = 0 := by
    rw [← (brBaseChange ℚ E₃).map_nsmul, hxQ_tor, (brBaseChange ℚ E₃).map_zero]
  obtain ⟨yKum, hyKum⟩ := (exists_sBrauerKummerToBr_eq_iff h3E₃ xE₃).mpr hxE₃_tor
  let yTen := (cyclotomicUntwistH2Equiv E₃ 3 hζ₃).symm yKum
  obtain ⟨a, b, hab⟩ := exists_milnorSymbMod_tateGaloisSymbolMod_of_isPrimitiveRoot_odd
    (by decide : Odd 3) h3E₃ hζ₃ yTen
  refine ⟨E₃, inferInstance, inferInstance, ⟨h3E₃, a, b, fun h0 ↦ ?_⟩⟩
  have hyTen0 : yTen = 0 := hab.symm.trans h0
  have hyKum0 : yKum = 0 :=
    (cyclotomicUntwistH2Equiv E₃ 3 hζ₃).symm.injective
      (hyTen0.trans (cyclotomicUntwistH2Equiv E₃ 3 hζ₃).symm.map_zero.symm)
  exact hxE₃_ne (hyKum.symm.trans
    ((congrArg (sBrauerKummerToBr E₃ 3) hyKum0).trans (sBrauerKummerToBr E₃ 3).map_zero))

/-- **Concrete Producer 2 ($\ell = 2$ Archimedean Sharpness & $3$-Adic Mod-$9$ Nakayama)**:
at $\ell = 2$, single-place dyadic Brauer $2$-torsion over $\mathbb{Q}$ is non-trivial (in contrast
to odd-torsion single-place vanishing) and carries a non-zero archimedean invariant at an infinite
place of $\mathbb{Q}$, while at $\ell = 3$, `surjective_of_finite_padicModule_of_mod_prime`
promotes mod-$3$ generation of `ℤ →+ ZMod (3 ^ 2)` to full surjectivity
(`\label{thm:ilc-gcs-rational-sharpness}`). -/
theorem rat_dyadic_archimedean_sharpness_and_nakayama :
    (∃ x₂ : Br ℚ, 2 • x₂ = 0 ∧ x₂ ≠ 0 ∧ ∃ w : InfinitePlace ℚ, infiniteInvAt ℚ w x₂ ≠ 0) ∧
      Function.Surjective (Int.castAddHom (ZMod (3 ^ 2))) := by
  let hPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨exists_nonzero_archimedean_of_not_subsingleton_singleton_sBrauerTorsion
    not_subsingleton_sBrauerTorsion_rat_two, ?_⟩
  let modRing : ℤ_[3] →+* ZMod (3 ^ 2) := PadicInt.toZModPow 2
  let instModZ9 : Module ℤ_[3] (ZMod (3 ^ 2)) := Module.compHom (ZMod (3 ^ 2)) modRing
  refine surjective_of_finite_padicModule_of_mod_prime 3
    (Int.castAddHom (ZMod (3 ^ 2))) fun m ↦ ?_
  let r : ℕ := m.val % 3
  let q : ℕ := m.val / 3
  refine ⟨(r : ℤ), (q : ZMod (3 ^ 2)), ?_⟩
  have hdiv : r + 3 * q = m.val := Nat.mod_add_div m.val 3
  have hval : (m : ZMod (3 ^ 2)) = ((m.val : ℕ) : ZMod (3 ^ 2)) :=
    (ZMod.natCast_zmod_val m).symm
  calc
    m = ((m.val : ℕ) : ZMod (3 ^ 2)) := hval
    _ = (((r + 3 * q : ℕ)) : ZMod (3 ^ 2)) := by rw [hdiv]
    _ = Int.castAddHom (ZMod (3 ^ 2)) (r : ℤ) + 3 • (q : ZMod (3 ^ 2)) := by
        change ((r + 3 * q : ℕ) : ZMod (3 ^ 2)) =
          ((r : ℤ) : ZMod (3 ^ 2)) + 3 • (q : ZMod (3 ^ 2))
        rw [Int.cast_natCast, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

end ConcreteExamplesAndSharpness

end PaperLib.NumberTheory.Iwasawa.InverseLimitChern
