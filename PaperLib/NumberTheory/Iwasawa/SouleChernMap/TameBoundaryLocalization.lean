module

public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.RationalTameKernel
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.Algebra.Module.Torsion.Snake

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.SetTheory.Cardinal.Finite

/-!
# $S$-Integral Tame Kernels, Localization Sequences, and Tate's Theorem

Under standard Lean axioms, this module develops classical $S$-integral tame boundary localization
for degree-$2$ Milnor $K$-theory over Dedekind domains and combines it with Milnor's Euclidean
filtration (`Iwasawa.RationalTameKernel`) to compute
$K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, S)$ and its odd-prime $p$-adic completions (Milnor
1971, *Introduction to Algebraic K-Theory*, §11, Theorem 11.6; Tate 1976, *Invent. Math.* 36, §6;
Soulé 1979, *Invent. Math.* 55, §II–III):

1. **Dedekind-domain $S$-tame kernels and relative localization exact sequences**:
   surjective local tame residue homomorphisms $\partial_v : K_2^{\mathrm{M}}(F) \to
   \mathrm{Additive}((R / \mathfrak{p}_v)^\times)$, the $S$-integral tame kernel
   $K_2^{\mathrm{tame}}(R, F, S) = \ker(\partial_{\notin S})$, monotonicity, $S$-unit symbol
   inclusion, relative localization left-exactness for disjoint $S, T$, the mod-$p^n$ snake exact
   sequence, and multiplicative unit torsion/cokernel identifications.
2. **Tate's $S$-integral exact sequence and surjective relative localization over $\mathbb{Q}$**:
   compatibility of $\partial_{\mathfrak{p}_\ell}$ with `RationalTameKernel.ratTameHom`,
   identification $K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \emptyset) = L_2 =
   \mathbb{Z} \cdot \{-1, -1\} \simeq_{\mathbb{Z}} \mathbb{Z}/2\mathbb{Z}$ of cardinality $2$,
   Tate's $S$-integral short exact sequence for $K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, S)$,
   and surjectivity of $\partial_T$ for finite sets of places $T \subseteq \Sigma(\mathbb{Z})$.
3. **Odd-prime $p$-adic completion vanishing and $\ell \equiv 1 \pmod p$ sharpness**:
   for every odd prime $p \ge 3$, exact order $2(p - 1)$ and vanishing of the $p^n$-torsion,
   mod-$p^n$ quotient, and $\mathbb{Z}_p$-tensor completion at $S = \{\mathfrak{p}_p\}$ (and any
   prime-avoidance set $S$), contrasted with the order-$p$ quotient when $p \mid (\ell - 1)$
   (order $3$ for $(p, \ell) = (3, 7)$).

## Main declarations

* `Iwasawa.TameBoundaryLocalization.placeResidueField`,
  `Iwasawa.TameBoundaryLocalization.isDVRValSubring`,
  `Iwasawa.TameBoundaryLocalization.placeTameHom`,
  `Iwasawa.TameBoundaryLocalization.tameBoundaryOutside`,
  `Iwasawa.TameBoundaryLocalization.tameKernel`,
  `Iwasawa.TameBoundaryLocalization.tameKernelInclusion`,
  `Iwasawa.TameBoundaryLocalization.relTameBoundary`,
  `Iwasawa.TameBoundaryLocalization.placeTameHom_surjective`,
  `Iwasawa.TameBoundaryLocalization.symbol₂_sUnit_mem_tameKernel`,
  `Iwasawa.TameBoundaryLocalization.exact_tameKernelInclusion_relTameBoundary`,
  `Iwasawa.TameBoundaryLocalization.relTameConnectingHom`,
  `Iwasawa.TameBoundaryLocalization.additiveUnitsTorsionEquiv`,
  `Iwasawa.TameBoundaryLocalization.additiveUnitsQuotEquiv`.
* `Iwasawa.TameBoundaryLocalization.ratResidueUnitsAddEquiv`,
  `Iwasawa.TameBoundaryLocalization.ratTameHom_eq_ratResidueUnitsAddEquiv_placeTameHom`,
  `Iwasawa.TameBoundaryLocalization.tameKernel_rat_empty_eq_span_neg_one`,
  `Iwasawa.TameBoundaryLocalization.tameKernelRatEmptyEquivZMod2`,
  `Iwasawa.TameBoundaryLocalization.card_tameKernel_rat_empty`,
  `Iwasawa.TameBoundaryLocalization.ratTameBoundaryOnS`,
  `Iwasawa.TameBoundaryLocalization.ratTameBoundaryOnS_surjective`,
  `Iwasawa.TameBoundaryLocalization.exact_tameKernel_empty_ratTameBoundaryOnS`,
  `Iwasawa.TameBoundaryLocalization.surjective_relTameBoundary_rat`.
* `Iwasawa.TameBoundaryLocalization.card_tameKernel_rat_singleton`,
  `Iwasawa.TameBoundaryLocalization.subsingleton_torsionBy_tameKernel_rat_singleton`,
  `Iwasawa.TameBoundaryLocalization.subsingleton_quotSMulTop_tameKernel_rat_singleton`,
  `Iwasawa.TameBoundaryLocalization.subsingleton_padicTensor_tameKernel_rat_singleton`,
  `Iwasawa.TameBoundaryLocalization.subsingleton_tameKernel_rat_singleton_padicTensor`,
  `Iwasawa.TameBoundaryLocalization.tameKernelPairModEquivUnitsMod`,
  `Iwasawa.TameBoundaryLocalization.exists_cyclic_generator_units_zmod`,
  `Iwasawa.TameBoundaryLocalization.tameKernelPairModEquivZMod`,
  `Iwasawa.TameBoundaryLocalization.tameKernelRatThreeSevenModThreeEquiv`.
-/

public section

open Function IsDedekindDomain PaperLib.NumberTheory.Iwasawa.RationalTameKernel MilnorKTheory
  Submodule
open scoped DirectSum Pointwise TensorProduct WithZero

namespace PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization

/-! ### 1. Dedekind-Domain Tame Symbols and $S$-Integral Localization Sequences -/

section DedekindTame

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

/-- The residue field $k(v) = R / \mathfrak{p}_v$ at a height-one prime $v \in \Sigma(R)$. -/
abbrev placeResidueField (v : HeightOneSpectrum R) : Type _ := R ⧸ v.asIdeal

/-- Canonical unit in $(R / \mathfrak{p}_v)^\times$ represented by
$r \in R \setminus \mathfrak{p}_v$. -/
@[expose]
noncomputable def placeResidueUnit (v : HeightOneSpectrum R) {r : R} (hr : r ∉ v.asIdeal) :
    (placeResidueField R v)ˣ := by
  let _ : Field (placeResidueField R v) := Ideal.Quotient.field v.asIdeal
  exact Units.mk0 (Ideal.Quotient.mk v.asIdeal r) (mt Ideal.Quotient.eq_zero_iff_mem.mp hr)

/-- Coercion of `placeResidueUnit R v hr` to $R / \mathfrak{p}_v$. -/
@[simp] theorem val_placeResidueUnit (v : HeightOneSpectrum R) {r : R} (hr : r ∉ v.asIdeal) :
    (placeResidueUnit R v hr : placeResidueField R v) = Ideal.Quotient.mk v.asIdeal r := by
  let _ : Field (placeResidueField R v) := Ideal.Quotient.field v.asIdeal
  rfl

/-- `v.valuationSubringAtPrime F` is a localization of $R$ at $\mathfrak{p}_v$. -/
theorem isLocalizationAtPrimeValSubring (v : HeightOneSpectrum R) :
    IsLocalization.AtPrime (v.valuationSubringAtPrime F) v.asIdeal :=
  inferInstanceAs (IsLocalization v.asIdeal.primeCompl (v.valuationSubringAtPrime F))

attribute [local instance] isLocalizationAtPrimeValSubring

/-- `v.valuationSubringAtPrime F` is a discrete valuation ring for every $v \in \Sigma(R)$. -/
theorem isDVRValSubring (v : HeightOneSpectrum R) :
    IsDiscreteValuationRing (v.valuationSubringAtPrime F) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot
    (v.valuationSubringAtPrime F)

attribute [local instance] isDVRValSubring

/-- Canonical ring homomorphism $R / \mathfrak{p}_v \to
\mathrm{ResidueField}(R_{\mathfrak{p}_v})$. -/
@[expose]
noncomputable def placeResidueToDVRResidue (v : HeightOneSpectrum R) :
    placeResidueField R v →+* IsLocalRing.ResidueField (v.valuationSubringAtPrime F) :=
  Ideal.Quotient.lift v.asIdeal
    ((IsLocalRing.residue (v.valuationSubringAtPrime F)).comp
      (algebraMap R (v.valuationSubringAtPrime F)))
    fun r hr ↦ by
      simp only [RingHom.coe_comp, comp_apply, IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
        (v.valuationSubringAtPrime F) v.asIdeal r).mpr hr

/-- Bijectivity of `placeResidueToDVRResidue R F v`. -/
theorem bijective_placeResidueToDVRResidue (v : HeightOneSpectrum R) :
    Bijective (placeResidueToDVRResidue R F v) := by
  let _ : Field (placeResidueField R v) := Ideal.Quotient.field v.asIdeal
  refine ⟨RingHom.injective _, fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := v.valuationSubringAtPrime F) z
  obtain ⟨⟨r, s⟩, hxs⟩ := IsLocalization.surj v.asIdeal.primeCompl x
  have hs0 : (Ideal.Quotient.mk v.asIdeal (s : R) : placeResidueField R v) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact s.2
  refine ⟨Ideal.Quotient.mk v.asIdeal r * (Ideal.Quotient.mk v.asIdeal (s : R))⁻¹, ?_⟩
  have hmap_s : placeResidueToDVRResidue R F v (Ideal.Quotient.mk v.asIdeal (s : R)) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr hs0
  have hmul : placeResidueToDVRResidue R F v (Ideal.Quotient.mk v.asIdeal r) =
      IsLocalRing.residue (v.valuationSubringAtPrime F) x *
        placeResidueToDVRResidue R F v (Ideal.Quotient.mk v.asIdeal (s : R)) := by
    change IsLocalRing.residue (v.valuationSubringAtPrime F)
      (algebraMap R (v.valuationSubringAtPrime F) r) =
      IsLocalRing.residue (v.valuationSubringAtPrime F) x *
        IsLocalRing.residue (v.valuationSubringAtPrime F)
          (algebraMap R (v.valuationSubringAtPrime F) s)
    rw [← map_mul, hxs]
  rw [map_mul, map_inv₀, hmul, mul_inv_cancel_right₀ hmap_s]

/-- Canonical ring isomorphism $R / \mathfrak{p}_v \simeq+*
\mathrm{ResidueField}(R_{\mathfrak{p}_v})$ at a height-one prime $v \in \Sigma(R)$. -/
@[expose]
noncomputable def placeResidueEquiv (v : HeightOneSpectrum R) :
    placeResidueField R v ≃+* IsLocalRing.ResidueField (v.valuationSubringAtPrime F) :=
  RingEquiv.ofBijective (placeResidueToDVRResidue R F v)
    (bijective_placeResidueToDVRResidue R F v)

/-- Evaluation of `(placeResidueEquiv R F v).symm` on the residue of `algebraMap R _ r`. -/
@[simp] theorem placeResidueEquiv_symm_residue_algebraMap (v : HeightOneSpectrum R) (r : R) :
    (placeResidueEquiv R F v).symm
      (IsLocalRing.residue (v.valuationSubringAtPrime F)
        (algebraMap R (v.valuationSubringAtPrime F) r)) = Ideal.Quotient.mk v.asIdeal r := by
  apply (placeResidueEquiv R F v).injective
  rw [RingEquiv.apply_symm_apply]; rfl

/-- Multiplicative local tame residue homomorphism at $v \in \Sigma(R)$. -/
@[expose]
noncomputable def placeTameMulHom (v : HeightOneSpectrum R) :
    Multiplicative (MilnorKGroup F 2) →* (placeResidueField R v)ˣ :=
  (Units.mapEquiv (placeResidueEquiv R F v).symm.toMulEquiv).toMonoidHom.comp
    (MilnorKTheory.tameHom (v.valuationSubringAtPrime F) F)

/-- The $\mathbb{Z}$-linear local tame residue homomorphism
$\partial_v : K_2^{\mathrm{M}}(F) \to_{\mathbb{Z}}
\mathrm{Additive}((R / \mathfrak{p}_v)^\times)$. -/
@[expose]
noncomputable def placeTameHom (v : HeightOneSpectrum R) :
    MilnorKGroup F 2 →ₗ[ℤ] Additive (placeResidueField R v)ˣ where
  toFun z := Additive.ofMul (placeTameMulHom R F v (Multiplicative.ofAdd z))
  map_add' x y := by rw [ofAdd_add, map_mul, ofMul_mul]
  map_smul' n x := by
    change Additive.ofMul (placeTameMulHom R F v (Multiplicative.ofAdd (n • x))) =
      n • Additive.ofMul (placeTameMulHom R F v (Multiplicative.ofAdd x))
    cases n with
    | ofNat k =>
      have hk : (Int.ofNat k : ℤ) • x = k • x := natCast_zsmul x k
      rw [hk, ofAdd_nsmul, map_pow, ofMul_pow, Int.ofNat_eq_natCast, natCast_zsmul]
    | negSucc k =>
      have hk : Int.negSucc k • x = -((k + 1) • x) := negSucc_zsmul x k
      rw [hk, ofAdd_neg, ofAdd_nsmul, map_inv, map_pow, ofMul_inv, ofMul_pow, negSucc_zsmul]

@[simp] theorem toMul_placeTameHom_apply (v : HeightOneSpectrum R) (z : MilnorKGroup F 2) :
    Additive.toMul (placeTameHom R F v z) = placeTameMulHom R F v (Multiplicative.ofAdd z) := rfl

/-- The outside-$S$ tame boundary homomorphism $\partial_{\notin S}$. -/
@[expose]
noncomputable def tameBoundaryOutside (S : Set (HeightOneSpectrum R)) :
    MilnorKGroup F 2 →ₗ[ℤ]
      ∀ v : {v : HeightOneSpectrum R // v ∉ S}, Additive (placeResidueField R v.1)ˣ :=
  LinearMap.pi fun v ↦ placeTameHom R F v.1

@[simp] theorem tameBoundaryOutside_apply (S : Set (HeightOneSpectrum R)) (z : MilnorKGroup F 2)
    (v : {v : HeightOneSpectrum R // v ∉ S}) :
    tameBoundaryOutside R F S z v = placeTameHom R F v.1 z := rfl

/-- The **$S$-integral tame kernel**
$K_2^{\mathrm{tame}}(R, F, S) = \ker(\partial_{\notin S}) \le K_2^{\mathrm{M}}(F)$. -/
@[expose]
noncomputable def tameKernel (S : Set (HeightOneSpectrum R)) : Submodule ℤ (MilnorKGroup F 2) :=
  LinearMap.ker (tameBoundaryOutside R F S)

variable {R F} in
/-- Membership characterization for `tameKernel R F S`. -/
theorem mem_tameKernel_iff {S : Set (HeightOneSpectrum R)} {z : MilnorKGroup F 2} :
    z ∈ tameKernel R F S ↔ ∀ v : HeightOneSpectrum R, v ∉ S → placeTameHom R F v z = 0 := by
  simp [tameKernel, LinearMap.mem_ker, funext_iff]

/-- **Monotonicity of the $S$-integral tame kernel**: $S_1 \subseteq S_2$ implies
$K_2^{\mathrm{tame}}(R, F, S_1) \le K_2^{\mathrm{tame}}(R, F, S_2)$. -/
theorem tameKernel_mono {S₁ S₂ : Set (HeightOneSpectrum R)} (hS : S₁ ≤ S₂) :
    tameKernel R F S₁ ≤ tameKernel R F S₂ := fun _ hz ↦
  mem_tameKernel_iff.mpr fun v hv ↦ mem_tameKernel_iff.mp hz v (fun h1 ↦ hv (hS h1))

/-- Canonical $\mathbb{Z}$-linear inclusion for $S_1 \subseteq S_2$. -/
@[expose]
noncomputable def tameKernelInclusion {S₁ S₂ : Set (HeightOneSpectrum R)} (hS : S₁ ≤ S₂) :
    tameKernel R F S₁ →ₗ[ℤ] tameKernel R F S₂ :=
  Submodule.inclusion (tameKernel_mono R F hS)

@[simp] theorem coe_tameKernelInclusion {S₁ S₂ : Set (HeightOneSpectrum R)} (hS : S₁ ≤ S₂)
    (z : tameKernel R F S₁) : (tameKernelInclusion R F hS z : MilnorKGroup F 2) = z := rfl

/-- Injectivity of `tameKernelInclusion`. -/
theorem injective_tameKernelInclusion {S₁ S₂ : Set (HeightOneSpectrum R)} (hS : S₁ ≤ S₂) :
    Injective (tameKernelInclusion R F hS) :=
  Submodule.inclusion_injective (tameKernel_mono R F hS)

/-- The relative $T$-tame boundary homomorphism $\partial_T$. -/
@[expose]
noncomputable def relTameBoundary (S T : Set (HeightOneSpectrum R)) :
    tameKernel R F (S ∪ T) →ₗ[ℤ] ∀ v : T, Additive (placeResidueField R v.1)ˣ :=
  (LinearMap.pi fun v : T ↦ placeTameHom R F v.1).comp (tameKernel R F (S ∪ T)).subtype

@[simp] theorem relTameBoundary_apply (S T : Set (HeightOneSpectrum R))
    (z : tameKernel R F (S ∪ T)) (v : T) :
    relTameBoundary R F S T z v = placeTameHom R F v.1 z.1 := rfl

/-- **Surjectivity of $\partial_v$** at every height-one prime $v \in \Sigma(R)$. -/
theorem placeTameHom_surjective (v : HeightOneSpectrum R) : Surjective (placeTameHom R F v) :=
  fun y ↦ by
    obtain ⟨z, hz⟩ := MilnorKTheory.tameHom_surjective (v.valuationSubringAtPrime F) F
      (Units.mapEquiv (placeResidueEquiv R F v).toMulEquiv (Additive.toMul y))
    refine ⟨Multiplicative.toAdd z, Additive.toMul.injective ?_⟩
    rw [toMul_placeTameHom_apply, ofAdd_toAdd, placeTameMulHom, MonoidHom.coe_comp, comp_apply, hz,
      MulEquiv.coe_toMonoidHom]
    exact Units.ext ((placeResidueEquiv R F v).symm_apply_apply _)

private def liftValSubringUnit (v : HeightOneSpectrum R) {a : Fˣ} (ha : v.valuation F a = 1) :
    (v.valuationSubringAtPrime F)ˣ where
  val := ⟨(a : F), by rw [v.valuationSubringAtPrime_eq_valuationSubring]; exact ha.le⟩
  inv := ⟨(a⁻¹ : Fˣ), by
    rw [v.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
      Units.val_inv_eq_inv_val, map_inv₀, ha, inv_one]⟩
  val_inv := Subtype.ext a.val_inv
  inv_val := Subtype.ext a.inv_val

/-- If $a, b \in F^\times$ both have $v$-adic valuation $1$, then $\partial_v(\{a, b\}) = 0$. -/
theorem placeTameHom_symbol₂_of_valuation_eq_one (v : HeightOneSpectrum R) {a b : Fˣ}
    (ha : v.valuation F a = 1) (hb : v.valuation F b = 1) :
    placeTameHom R F v (symbol₂ a b) = 0 := by
  apply Additive.toMul.injective
  have ha' : Units.map (algebraMap (v.valuationSubringAtPrime F) F :
      v.valuationSubringAtPrime F →* F) (liftValSubringUnit R F v ha) = a := Units.ext rfl
  have hb' : Units.map (algebraMap (v.valuationSubringAtPrime F) F :
      v.valuationSubringAtPrime F →* F) (liftValSubringUnit R F v hb) = b := Units.ext rfl
  rw [toMul_placeTameHom_apply, toMul_zero, placeTameMulHom, MonoidHom.coe_comp, comp_apply,
    ← ha', ← hb', MilnorKTheory.tameHom_units_map, map_one]

private lemma irreducible_algebraMap_of_intValuation_exp_neg_one (v : HeightOneSpectrum R)
    {ϖ : R} (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ)) :
    Irreducible (algebraMap R (v.valuationSubringAtPrime F) ϖ) := by
  let Av := v.valuationSubringAtPrime F
  have hϖ0 : ϖ ≠ 0 := fun h0 ↦
    WithZero.coe_ne_zero ((Valuation.map_zero v.intValuation ▸ h0 ▸ hϖ).symm)
  have hϖF0 : algebraMap R F ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hϖ0
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  apply le_antisymm
  · intro x hx
    obtain ⟨⟨r, s⟩, hxs⟩ := IsLocalization.surj v.asIdeal.primeCompl x
    have hr_mem : r ∈ v.asIdeal := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal, ← hxs]
      exact Ideal.mul_mem_right _ _ hx
    rw [Ideal.mem_span_singleton]
    obtain ⟨us, hus⟩ : IsUnit (algebraMap R Av s) := IsLocalization.map_units Av s
    by_cases hr0 : r = 0
    · subst hr0
      have hx0 : x * (us : Av) = 0 := by rw [hus]; simpa using hxs
      exact ⟨0, by simpa using congrArg (· * (↑us⁻¹ : Av)) hx0⟩
    · have hr_le : v.intValuation r ≤ v.intValuation ϖ :=
        hϖ ▸ (v.intValuation_le_pow_iff_mem r 1).mpr (by simpa using hr_mem)
      let qF : F := algebraMap R F r / algebraMap R F ϖ
      have hq_mem : qF ∈ v.valuationSubringAtPrime F := by
        rw [v.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
          map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]
        exact div_le_one_of_le₀ hr_le zero_le
      let q : Av := ⟨qF, hq_mem⟩
      have hr_eq : algebraMap R Av r = algebraMap R Av ϖ * q :=
        Subtype.ext (mul_div_cancel₀ (algebraMap R F r) hϖF0).symm
      refine ⟨q * ↑us⁻¹, mul_right_cancel₀ us.ne_zero ?_⟩
      rw [hus, hxs, hr_eq, mul_assoc, mul_assoc, ← hus]
      change algebraMap R Av ϖ * q = algebraMap R Av ϖ * (q * ((↑us⁻¹ : Av) * ↑us))
      rw [Units.inv_mul, mul_one]
  · rw [Ideal.span_singleton_le_iff_mem, IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal,
      ← v.intValuation_lt_one_iff_mem, hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega

/-- **Uniformizer evaluation of $\partial_v$**: for $r \in R \setminus \mathfrak{p}_v$ and a
$v$-uniformizer $\varpi \in R$ satisfying $v(\varpi) = \exp(-1)$, one has
$\partial_v(\{r, \varpi\}) = \bar{r}$, $\partial_v(\{\varpi, r\}) = -\bar{r}$, and
$\partial_v(\{\varpi, \varpi\}) = \overline{-1}$. -/
theorem placeTameHom_unit_uniformizer (v : HeightOneSpectrum R) {r ϖ : R}
    (hr : r ∉ v.asIdeal) (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ)) :
    have hr0 : algebraMap R F r ≠ 0 :=
      (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
        (fun h0 ↦ hr (h0 ▸ v.asIdeal.zero_mem))
    have hϖ0 : algebraMap R F ϖ ≠ 0 :=
      (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
        (fun h0 ↦ WithZero.coe_ne_zero ((Valuation.map_zero v.intValuation ▸ h0 ▸ hϖ).symm))
    placeTameHom R F v (symbol₂ (Units.mk0 (algebraMap R F r) hr0)
        (Units.mk0 (algebraMap R F ϖ) hϖ0)) =
      Additive.ofMul (placeResidueUnit R v hr) ∧
    placeTameHom R F v (symbol₂ (Units.mk0 (algebraMap R F ϖ) hϖ0)
        (Units.mk0 (algebraMap R F r) hr0)) =
      -Additive.ofMul (placeResidueUnit R v hr) ∧
    placeTameHom R F v (symbol₂ (Units.mk0 (algebraMap R F ϖ) hϖ0)
        (Units.mk0 (algebraMap R F ϖ) hϖ0)) =
      Additive.ofMul (-1 : (placeResidueField R v)ˣ) := by
  intro hr0 hϖ0
  let Av := v.valuationSubringAtPrime F
  have hirr : Irreducible (algebraMap R Av ϖ) :=
    irreducible_algebraMap_of_intValuation_exp_neg_one R F v hϖ
  have hπF : algebraMap Av F (algebraMap R Av ϖ) ≠ 0 := hϖ0
  obtain ⟨ur, hur⟩ : IsUnit (algebraMap R Av r) :=
    IsLocalization.map_units Av (⟨r, hr⟩ : v.asIdeal.primeCompl)
  have hur_F : Units.map (algebraMap Av F : Av →* F) ur = Units.mk0 (algebraMap R F r) hr0 :=
    Units.ext (congrArg (algebraMap Av F) hur)
  have hπ_eq : Units.mk0 (algebraMap R F ϖ) hϖ0 =
      Units.mk0 (algebraMap Av F (algebraMap R Av ϖ)) hπF := Units.ext rfl
  have heval1 : placeTameHom R F v (symbol₂ (Units.mk0 (algebraMap R F r) hr0)
      (Units.mk0 (algebraMap R F ϖ) hϖ0)) = Additive.ofMul (placeResidueUnit R v hr) := by
    apply Additive.toMul.injective
    rw [toMul_placeTameHom_apply, toMul_ofMul, placeTameMulHom, MonoidHom.coe_comp, comp_apply,
      ← hur_F, hπ_eq, MilnorKTheory.tameHom_unit_irreducible Av F ur hirr hπF]
    ext
    change (placeResidueEquiv R F v).symm (IsLocalRing.residue Av (ur : Av)) = _
    rw [hur, placeResidueEquiv_symm_residue_algebraMap, val_placeResidueUnit]
  refine ⟨heval1, by rw [MilnorKTheory.symbol₂_symm, map_neg, heval1], ?_⟩
  rw [MilnorKTheory.symbol₂_self_eq_neg_one, MilnorKTheory.symbol₂_symm, map_neg]
  let u_neg1 : Avˣ := -1
  have hu_neg1_F : Units.map (algebraMap Av F : Av →* F) u_neg1 = (-1 : Fˣ) :=
    Units.ext (by simp [u_neg1])
  apply Additive.toMul.injective
  rw [toMul_neg, toMul_placeTameHom_apply, toMul_ofMul, placeTameMulHom, MonoidHom.coe_comp,
    comp_apply, ← hu_neg1_F, hπ_eq, MilnorKTheory.tameHom_unit_irreducible Av F u_neg1 hirr hπF,
    ← map_inv]
  ext; simp [u_neg1]

/-- **Inclusion of $S$-unit symbols in $K_2^{\mathrm{tame}}(R, F, S)$**. -/
theorem symbol₂_sUnit_mem_tameKernel (S : Set (HeightOneSpectrum R)) (u w : S.unit F) :
    symbol₂ (u : Fˣ) (w : Fˣ) ∈ tameKernel R F S :=
  mem_tameKernel_iff.mpr fun v hv ↦
    placeTameHom_symbol₂_of_valuation_eq_one R F v (S.unit_valuation_eq_one F u hv)
      (S.unit_valuation_eq_one F w hv)

/-- Every symbol of global $R$-units lies in $K_2^{\mathrm{tame}}(R, F, \emptyset)$. -/
theorem symbol₂_units_mem_tameKernel_empty (u w : Rˣ) :
    symbol₂ (Units.map (algebraMap R F : R →* F) u)
      (Units.map (algebraMap R F : R →* F) w) ∈ tameKernel R F ∅ := by
  have hval (x : Rˣ) (v : HeightOneSpectrum R) : v.valuation F (algebraMap R F (x : R)) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr fun hm ↦
      v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm x.isUnit)
  exact symbol₂_sUnit_mem_tameKernel R F ∅ ⟨_, fun v _ ↦ hval u v⟩ ⟨_, fun v _ ↦ hval w v⟩

/-- **Relative localization exactness** for disjoint sets of places $S, T \subseteq \Sigma(R)$. -/
theorem exact_tameKernelInclusion_relTameBoundary {S T : Set (HeightOneSpectrum R)}
    (hST : Disjoint S T) :
    Exact (tameKernelInclusion R F (Set.subset_union_left (s := S) (t := T)))
      (relTameBoundary R F S T) := by
  intro z
  refine ⟨fun hz ↦ ⟨⟨z.1, mem_tameKernel_iff.mpr fun v hvS ↦ ?_⟩, rfl⟩, ?_⟩
  · by_cases hvT : v ∈ T
    · exact congrFun hz ⟨v, hvT⟩
    · exact mem_tameKernel_iff.mp z.2 v (fun h ↦ h.elim hvS hvT)
  · rintro ⟨w, rfl⟩
    exact funext fun ⟨v, hvT⟩ ↦ mem_tameKernel_iff.mp w.2 v (Set.disjoint_right.mp hST hvT)

/-- **Left-exactness on $m$-torsion** for the relative tame localization sequence. -/
theorem exact_torsionBy_tameLocalization {S T : Set (HeightOneSpectrum R)} (hST : Disjoint S T)
    (m : ℤ) :
    Exact
      (TauCeti.torsionByMap m
        (tameKernelInclusion R F (Set.subset_union_left (s := S) (t := T))))
      (TauCeti.torsionByMap m (relTameBoundary R F S T)) :=
  TauCeti.exact_torsionByMap (exact_tameKernelInclusion_relTameBoundary R F hST)
    (injective_tameKernelInclusion R F _)

/-- **Mod-$p^n$ snake-lemma connecting homomorphism** when $\partial_T$ is surjective. -/
@[expose]
noncomputable def relTameConnectingHom {S T : Set (HeightOneSpectrum R)} (hST : Disjoint S T)
    (hsurj : Surjective (relTameBoundary R F S T)) (p n : ℕ) :
    torsionBy ℤ (∀ v : T, Additive (placeResidueField R v.1)ˣ) (p ^ n : ℤ) →ₗ[ℤ]
      QuotSMulTop (p ^ n : ℤ) (tameKernel R F S) :=
  TauCeti.torsionByδ (p ^ n : ℤ) (exact_tameKernelInclusion_relTameBoundary R F hST)
    (injective_tameKernelInclusion R F _) hsurj

/-- Exactness at $(\prod_{v \in T} \mathrm{Additive}(k(v)^\times))[p^n]$ in the snake sequence. -/
theorem exact_tameLocalization_snake_torsion_δ {S T : Set (HeightOneSpectrum R)}
    (hST : Disjoint S T) (hsurj : Surjective (relTameBoundary R F S T)) (p n : ℕ) :
    Exact (TauCeti.torsionByMap (p ^ n : ℤ) (relTameBoundary R F S T))
      (relTameConnectingHom R F hST hsurj p n) :=
  TauCeti.exact_torsionByMap_torsionByδ (exact_tameKernelInclusion_relTameBoundary R F hST)
    (injective_tameKernelInclusion R F _) hsurj

/-- Exactness at $K_2^{\mathrm{tame}}(R, F, S) / p^n$ in the mod-$p^n$ snake sequence. -/
theorem exact_tameLocalization_snake_δ_quot {S T : Set (HeightOneSpectrum R)}
    (hST : Disjoint S T) (hsurj : Surjective (relTameBoundary R F S T)) (p n : ℕ) :
    Exact (relTameConnectingHom R F hST hsurj p n)
      (QuotSMulTop.map (p ^ n : ℤ)
        (tameKernelInclusion R F (Set.subset_union_left (s := S) (t := T)))) :=
  TauCeti.exact_torsionByδ_quotSMulTop_map (exact_tameKernelInclusion_relTameBoundary R F hST)
    (injective_tameKernelInclusion R F _) hsurj

/-- Exactness at $K_2^{\mathrm{tame}}(R, F, S \cup T) / p^n$ in the mod-$p^n$ snake sequence. -/
theorem exact_tameLocalization_snake_quot {S T : Set (HeightOneSpectrum R)} (hST : Disjoint S T)
    (hsurj : Surjective (relTameBoundary R F S T)) (p n : ℕ) :
    Exact
      (QuotSMulTop.map (p ^ n : ℤ)
        (tameKernelInclusion R F (Set.subset_union_left (s := S) (t := T))))
      (QuotSMulTop.map (p ^ n : ℤ) (relTameBoundary R F S T)) :=
  QuotSMulTop.map_exact (p ^ n : ℤ) (exact_tameKernelInclusion_relTameBoundary R F hST) hsurj

/-- Surjectivity onto $(\prod_{v \in T} \mathrm{Additive}(k(v)^\times)) / p^n$. -/
theorem surjective_tameLocalization_snake_quot {S T : Set (HeightOneSpectrum R)}
    (hsurj : Surjective (relTameBoundary R F S T)) (p n : ℕ) :
    Surjective (QuotSMulTop.map (p ^ n : ℤ) (relTameBoundary R F S T)) :=
  QuotSMulTop.map_surjective (p ^ n : ℤ) hsurj

end DedekindTame

/-- Canonical additive equivalence $\mathrm{Additive}(G)[N] \simeq_+
\mathrm{Additive}(\{\zeta \in G \mid \zeta^N = 1\})$. -/
@[expose]
def additiveUnitsTorsionEquiv (G : Type*) [CommGroup G] (N : ℕ) :
    torsionBy ℤ (Additive G) (N : ℤ) ≃+ Additive (MonoidHom.mker (powMonoidHom N : G →* G)) where
  toFun x := Additive.ofMul ⟨Additive.toMul x.1, by
    have hx : (N : ℤ) • x.1 = 0 := (mem_torsionBy_iff _ _).mp x.2
    rw [MonoidHom.mem_mker, powMonoidHom_apply, ← toMul_nsmul, ← natCast_zsmul]
    simpa only [toMul_zero] using congrArg Additive.toMul hx⟩
  invFun y := ⟨Additive.ofMul (Additive.toMul y).1, by
    rw [mem_torsionBy_iff, natCast_zsmul]
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_ofMul, toMul_zero]; exact (Additive.toMul y).2⟩
  left_inv x := by ext; simp
  right_inv y := by apply Additive.toMul.injective; ext; simp
  map_add' x₁ x₂ := by apply Additive.toMul.injective; ext; simp [toMul_add]

/-- Canonical additive equivalence
$\mathrm{Additive}(G) / N \simeq_+ \mathrm{Additive}(G / G^N)$. -/
@[expose]
noncomputable def additiveUnitsQuotEquiv (G : Type*) [CommGroup G] (N : ℕ) :
    QuotSMulTop (N : ℤ) (Additive G) ≃+
      Additive (G ⧸ MonoidHom.range (powMonoidHom N : G →* G)) where
  toFun := Submodule.liftQ ((N : ℤ) • (⊤ : Submodule ℤ (Additive G)))
    (QuotientGroup.mk' (MonoidHom.range (powMonoidHom N : G →* G))).toAdditive.toIntLinearMap
    fun x hx ↦ by
      rw [Submodule.mem_smul_pointwise_iff_exists] at hx
      obtain ⟨y, -, rfl⟩ := hx
      change Additive.ofMul (QuotientGroup.mk' _ (Additive.toMul ((N : ℤ) • y))) = 0
      rw [natCast_zsmul, toMul_nsmul, QuotientGroup.mk'_apply, ← ofMul_one]
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr ⟨Additive.toMul y, rfl⟩)
  invFun q := Quotient.liftOn' (Additive.toMul q)
    (fun g ↦ Submodule.Quotient.mk (Additive.ofMul g)) fun g₁ g₂ hrel ↦ by
      rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
      rw [QuotientGroup.leftRel_apply] at hrel
      obtain ⟨w, hw⟩ := hrel
      refine ⟨Additive.ofMul w⁻¹, Submodule.mem_top, ?_⟩
      rw [natCast_zsmul]
      apply Additive.toMul.injective
      rw [toMul_nsmul, toMul_ofMul, toMul_sub, toMul_ofMul, toMul_ofMul, inv_pow]
      rw [powMonoidHom_apply] at hw
      rw [hw, mul_inv_rev, inv_inv, mul_comm, ← div_eq_mul_inv]
  left_inv q := by induction q using Submodule.Quotient.induction_on with | H x => rfl
  right_inv q := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq : q = Additive.ofMul (QuotientGroup.mk g) := Additive.toMul.injective hg.symm
    rw [hq]; rfl
  map_add' q₁ q₂ := map_add _ q₁ q₂

/-! ### 2. Tate's $S$-Integral Exact Sequence and Surjective Rational Localization -/

attribute [local instance] factPrimeOddPrimes isLocAtPrimeRatPlace isDVRRatPlace

private theorem subsingletonUnitsZModTwo : Subsingleton (ZMod 2)ˣ :=
  ⟨fun u v ↦ Units.ext (by
    have hu := u.ne_zero; have hv := v.ne_zero; revert u v hu hv; decide)⟩

attribute [local instance] subsingletonUnitsZModTwo

/-- Canonical $\mathbb{Z}$-linear equivalence identifying
$\mathrm{Additive}((\mathbb{Z} / (\ell))^\times)$ with
$\mathrm{Additive}((\mathbb{Z}/\ell\mathbb{Z})^\times)$. -/
@[expose]
noncomputable def ratResidueUnitsAddEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    Additive (placeResidueField ℤ (ratPlace ℓ))ˣ ≃ₗ[ℤ] Additive (ZMod ℓ)ˣ :=
  (MulEquiv.toAdditive
    (Units.mapEquiv (Int.quotientSpanNatEquivZMod ℓ).toMulEquiv)).toIntLinearEquiv

/-- Compatibility of `RationalTameKernel.ratTameHom ℓ` with the Dedekind-domain local tame
homomorphism `placeTameHom ℤ ℚ (ratPlace ℓ)`. -/
theorem ratTameHom_eq_ratResidueUnitsAddEquiv_placeTameHom (ℓ : ℕ) [Fact ℓ.Prime]
    (z : MilnorKGroup ℚ 2) :
    ratTameHom ℓ z = ratResidueUnitsAddEquiv ℓ (placeTameHom ℤ ℚ (ratPlace ℓ) z) := by
  apply Additive.toMul.injective
  let u := MilnorKTheory.tameHom ((ratPlace ℓ).valuationSubringAtPrime ℚ) ℚ
    (Multiplicative.ofAdd z)
  apply Units.ext
  change (zmodRatDVRResidueEquiv ℓ).symm
      (u : IsLocalRing.ResidueField ((ratPlace ℓ).valuationSubringAtPrime ℚ)) =
    Int.quotientSpanNatEquivZMod ℓ ((placeResidueEquiv ℤ ℚ (ratPlace ℓ)).symm u)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((placeResidueEquiv ℤ ℚ (ratPlace ℓ)).symm u)
  rw [← hr]
  have hcast : Int.quotientSpanNatEquivZMod ℓ (Ideal.Quotient.mk (ratPlace ℓ).asIdeal r) =
      (r : ZMod ℓ) := map_intCast (Int.quotientSpanNatEquivZMod ℓ) r
  rw [hcast]
  have hu : (u : IsLocalRing.ResidueField ((ratPlace ℓ).valuationSubringAtPrime ℚ)) =
      IsLocalRing.residue ((ratPlace ℓ).valuationSubringAtPrime ℚ)
        (algebraMap ℤ ((ratPlace ℓ).valuationSubringAtPrime ℚ) r) := by
    have h1 := congrArg (placeResidueEquiv ℤ ℚ (ratPlace ℓ)) hr
    rw [RingEquiv.apply_symm_apply] at h1
    exact h1.symm
  rw [hu, zmodRatDVRResidueEquiv_symm_residue_int]

@[simp] theorem ratTameHom_eq_zero_iff_placeTameHom (ℓ : ℕ) [Fact ℓ.Prime]
    (z : MilnorKGroup ℚ 2) :
    ratTameHom ℓ z = 0 ↔ placeTameHom ℤ ℚ (ratPlace ℓ) z = 0 := by
  rw [ratTameHom_eq_ratResidueUnitsAddEquiv_placeTameHom]
  exact (ratResidueUnitsAddEquiv ℓ).map_eq_zero_iff

/-- $\ker(\partial_{\mathrm{odd}}) = K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \emptyset)$. -/
theorem ker_oddTameBoundary_eq_tameKernel_empty :
    LinearMap.ker oddTameBoundary = tameKernel ℤ ℚ ∅ := by
  ext z
  rw [LinearMap.mem_ker, mem_tameKernel_iff]
  refine ⟨fun hodd v _ ↦ ?_, fun hall ↦ DFinsupp.ext fun ℓ ↦ ?_⟩
  · obtain ⟨ℓ, hℓ, rfl⟩ := exists_ratPlace_eq v
    rw [← ratTameHom_eq_zero_iff_placeTameHom]
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2; rw [ratTameHom_two_eq_zero, LinearMap.zero_apply]
    · have h := DFunLike.congr_fun hodd ⟨ℓ, hℓ.out, hℓ2⟩
      rwa [oddTameBoundary_apply, DFinsupp.zero_apply] at h
  · rw [oddTameBoundary_apply, DFinsupp.zero_apply, ratTameHom_eq_zero_iff_placeTameHom]
    exact hall (ratPlace ℓ.1) (Set.notMem_empty _)

/-- **Tate's global tame kernel theorem**:
$K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \emptyset) = L_2 = \mathbb{Z} \cdot \{-1, -1\}$. -/
theorem tameKernel_rat_empty_eq_span_neg_one :
    tameKernel ℤ ℚ ∅ = milnorFiltration 2 ∧
    tameKernel ℤ ℚ ∅ = Submodule.span ℤ {symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)} := by
  rw [← ker_oddTameBoundary_eq_tameKernel_empty]
  exact ker_oddTameBoundary_eq_milnorFiltration_two

/-- Canonical $\mathbb{Z}$-linear isomorphism $\mathbb{Z}/2\mathbb{Z} \simeq_{\mathbb{Z}}
K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \emptyset)$. -/
@[expose]
noncomputable def tameKernelRatEmptyEquivZMod2 : ZMod 2 ≃ₗ[ℤ] tameKernel ℤ ℚ ∅ :=
  milnorFiltrationTwoEquivZMod2.trans
    (LinearEquiv.ofEq _ _ tameKernel_rat_empty_eq_span_neg_one.1.symm)

/-- Exact cardinality $\lvert K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \emptyset) \rvert = 2$. -/
theorem card_tameKernel_rat_empty : Nat.card ↥(tameKernel ℤ ℚ ∅) = 2 := by
  rw [Nat.card_congr tameKernelRatEmptyEquivZMod2.toEquiv.symm, Nat.card_zmod]

/-- Restricted odd-prime tame boundary on $K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, S)$. -/
@[expose]
noncomputable def ratTameBoundaryOnS (S : Set (HeightOneSpectrum ℤ)) :
    tameKernel ℤ ℚ S →ₗ[ℤ]
      ⨁ ℓ : {ℓ : OddPrimes // ratPlace ℓ.1 ∈ S}, Additive (ZMod ℓ.1.1)ˣ where
  toFun z :=
    (DirectSum.toModule ℤ OddPrimes _ fun ℓ ↦ by
      classical
      exact if hS : ratPlace ℓ.1 ∈ S then
        DirectSum.lof ℤ {q : OddPrimes // ratPlace q.1 ∈ S}
          (fun q ↦ Additive (ZMod q.1.1)ˣ) ⟨ℓ, hS⟩
      else 0) (oddTameBoundary z.1)
  map_add' x y := by simp only [Submodule.coe_add, map_add]
  map_smul' n x := by simp only [SetLike.val_smul, map_smul, RingHom.id_apply]

@[simp] theorem ratTameBoundaryOnS_apply (S : Set (HeightOneSpectrum ℤ))
    (z : tameKernel ℤ ℚ S) (ℓ : {ℓ : OddPrimes // ratPlace ℓ.1 ∈ S}) :
    ratTameBoundaryOnS S z ℓ = ratTameHom ℓ.1.1 z.1 := by
  classical
  let proj : (⨁ q : OddPrimes, Additive (ZMod q.1)ˣ) →ₗ[ℤ]
      ⨁ q : {q : OddPrimes // ratPlace q.1 ∈ S}, Additive (ZMod q.1.1)ˣ :=
    DirectSum.toModule ℤ OddPrimes _ fun q ↦
      if hS : ratPlace q.1 ∈ S then
        DirectSum.lof ℤ {r : OddPrimes // ratPlace r.1 ∈ S}
          (fun r ↦ Additive (ZMod r.1.1)ˣ) ⟨q, hS⟩
      else 0
  have hval : ∀ y : ⨁ q : OddPrimes, Additive (ZMod q.1)ˣ, proj y ℓ = y ℓ.1 := fun y ↦ by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of q α =>
      rw [← DirectSum.lof_eq_of ℤ]
      simp only [proj, DirectSum.toModule_lof]
      by_cases hS : ratPlace q.1 ∈ S
      · simp only [hS, ↓reduceDIte, DirectSum.lof_eq_of]
        by_cases hq : q = ℓ.1
        · subst hq; simp
        · have hne : ℓ ≠ (⟨q, hS⟩ : {r : OddPrimes // ratPlace r.1 ∈ S}) :=
            fun h ↦ hq (congrArg Subtype.val h.symm)
          have hne' : ℓ.1 ≠ q := Ne.symm hq
          rw [DirectSum.of_eq_of_ne
                (β := fun r : {r : OddPrimes // ratPlace r.1 ∈ S} ↦ Additive (ZMod r.1.1)ˣ)
                ⟨q, hS⟩ ℓ α hne,
              DirectSum.of_eq_of_ne (β := fun r : OddPrimes ↦ Additive (ZMod r.1)ˣ) q ℓ.1 α hne']
      · simp only [hS, ↓reduceDIte, LinearMap.zero_apply, DFinsupp.zero_apply, DirectSum.lof_eq_of]
        have hne' : ℓ.1 ≠ q := fun h ↦ hS (h ▸ ℓ.2)
        rw [DirectSum.of_eq_of_ne (β := fun r : OddPrimes ↦ Additive (ZMod r.1)ˣ) q ℓ.1 α hne']
    | add _ _ iha ihb => simp [iha, ihb]
  change proj (oddTameBoundary z.1) ℓ = ratTameHom ℓ.1.1 z.1
  rw [hval, oddTameBoundary_apply]

/-- **Surjectivity of `ratTameBoundaryOnS`** for every set of rational places $S$. -/
theorem ratTameBoundaryOnS_surjective (S : Set (HeightOneSpectrum ℤ)) :
    Surjective (ratTameBoundaryOnS S) := fun y ↦ by
  classical
  let incl : (⨁ q : {q : OddPrimes // ratPlace q.1 ∈ S}, Additive (ZMod q.1.1)ˣ) →ₗ[ℤ]
      ⨁ q : OddPrimes, Additive (ZMod q.1)ˣ :=
    DirectSum.toModule ℤ _ _ fun q ↦
      DirectSum.lof ℤ OddPrimes (fun r ↦ Additive (ZMod r.1)ˣ) q.1
  have hincl_apply : ∀ (w : ⨁ q : {q : OddPrimes // ratPlace q.1 ∈ S}, Additive (ZMod q.1.1)ˣ)
      (r : OddPrimes), incl w r = if hS : ratPlace r.1 ∈ S then w ⟨r, hS⟩ else 0 := by
    intro w r
    induction w using DirectSum.induction_on with
    | zero => simp
    | of q α =>
      rw [← DirectSum.lof_eq_of ℤ]
      simp only [incl, DirectSum.toModule_lof]
      rw [DirectSum.lof_eq_of]
      by_cases hS : ratPlace r.1 ∈ S
      · simp only [hS, ↓reduceDIte]
        by_cases hr : r = q.1
        · subst hr; simp
        · have hne : (⟨r, hS⟩ : {t : OddPrimes // ratPlace t.1 ∈ S}) ≠ q :=
            fun h ↦ hr (congrArg Subtype.val h)
          rw [DirectSum.of_eq_of_ne (β := fun t : OddPrimes ↦ Additive (ZMod t.1)ˣ) q.1 r α hr,
            DirectSum.lof_eq_of,
            DirectSum.of_eq_of_ne
              (β := fun t : {t : OddPrimes // ratPlace t.1 ∈ S} ↦ Additive (ZMod t.1.1)ˣ)
              q ⟨r, hS⟩ α hne]
      · simp only [hS, ↓reduceDIte]
        have hr : r ≠ q.1 := fun h ↦ hS (h ▸ q.2)
        exact DirectSum.of_eq_of_ne (β := fun t : OddPrimes ↦ Additive (ZMod t.1)ˣ) q.1 r α hr
    | add a b iha ihb =>
      rw [map_add, DFinsupp.add_apply, iha, ihb]
      by_cases hS : ratPlace r.1 ∈ S
      · simp [hS]
      · simp [hS]
  obtain ⟨z, hz⟩ := oddTameBoundary_surjective (incl y)
  have hzS : z ∈ tameKernel ℤ ℚ S := mem_tameKernel_iff.mpr fun v hvS ↦ by
    obtain ⟨ℓ, hℓ, rfl⟩ := exists_ratPlace_eq v
    rw [← ratTameHom_eq_zero_iff_placeTameHom]
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2; rw [ratTameHom_two_eq_zero, LinearMap.zero_apply]
    · have happ := DFunLike.congr_fun hz ⟨ℓ, hℓ.out, hℓ2⟩
      rw [oddTameBoundary_apply, hincl_apply] at happ
      simpa only [hvS, ↓reduceDIte] using happ
  refine ⟨⟨z, hzS⟩, DFinsupp.ext fun q ↦ ?_⟩
  rw [ratTameBoundaryOnS_apply]
  have happ := DFunLike.congr_fun hz q.1
  rw [oddTameBoundary_apply, hincl_apply] at happ
  simpa only [q.2, ↓reduceDIte] using happ

/-- **Tate's $S$-integral short exact sequence** for
$K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, S)$. -/
theorem exact_tameKernel_empty_ratTameBoundaryOnS (S : Set (HeightOneSpectrum ℤ)) :
    Exact (tameKernelInclusion ℤ ℚ (Set.empty_subset S)) (ratTameBoundaryOnS S) := by
  intro z
  refine ⟨fun hz ↦ ⟨⟨z.1, ?_⟩, rfl⟩, ?_⟩
  · rw [← ker_oddTameBoundary_eq_tameKernel_empty, LinearMap.mem_ker]
    refine DFinsupp.ext fun r ↦ ?_
    rw [oddTameBoundary_apply, DFinsupp.zero_apply]
    by_cases hrS : ratPlace r.1 ∈ S
    · have h := DFunLike.congr_fun hz ⟨r, hrS⟩
      rwa [ratTameBoundaryOnS_apply, DFinsupp.zero_apply] at h
    · exact (ratTameHom_eq_zero_iff_placeTameHom r.1 z.1).mpr
        (mem_tameKernel_iff.mp z.2 (ratPlace r.1) hrS)
  · rintro ⟨w, rfl⟩
    refine DFinsupp.ext fun q ↦ ?_
    rw [ratTameBoundaryOnS_apply, DFinsupp.zero_apply, ratTameHom_eq_zero_iff_placeTameHom]
    exact mem_tameKernel_iff.mp w.2 (ratPlace q.1.1) (Set.notMem_empty _)

/-- **Unconditional surjectivity of rational relative tame localization** for finite $T$. -/
theorem surjective_relTameBoundary_rat (S : Set (HeightOneSpectrum ℤ))
    {T : Set (HeightOneSpectrum ℤ)} (hT : T.Finite) :
    Surjective (relTameBoundary ℤ ℚ S T) := fun β ↦ by
  classical
  have hex : ∀ U : Finset (HeightOneSpectrum ℤ), (↑U : Set (HeightOneSpectrum ℤ)) ⊆ T →
      ∃ z : tameKernel ℤ ℚ (S ∪ T),
        ∀ v : T, placeTameHom ℤ ℚ v.1 z.1 = if v.1 ∈ U then β v else 0 := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, fun v ↦ by simp⟩
    | insert w U hwU ihU =>
      intro hUT
      obtain ⟨zU, hzU⟩ := ihU (fun _ hx ↦ hUT (Finset.mem_insert_of_mem hx))
      have hwT : w ∈ T := hUT (Finset.mem_insert_self w U)
      obtain ⟨ℓ, hℓ, rfl⟩ := exists_ratPlace_eq w
      by_cases hℓ2 : ℓ = 2
      · subst hℓ2
        refine ⟨zU, fun v ↦ ?_⟩
        rw [hzU v]
        by_cases hvw : v.1 = ratPlace 2
        · have hv_eq : v = ⟨ratPlace 2, hwT⟩ := Subtype.ext hvw
          subst hv_eq
          simp only [Finset.mem_insert_self, hwU, ↓reduceIte]
          symm
          apply (ratResidueUnitsAddEquiv 2).injective; rw [map_zero]
          have : Subsingleton (Additive (ZMod 2)ˣ) := inferInstanceAs (Subsingleton (ZMod 2)ˣ)
          exact Subsingleton.elim _ _
        · by_cases hvU : v.1 ∈ U
          · simp only [Finset.mem_insert, hvw, hvU, or_true, ↓reduceIte]
          · simp only [Finset.mem_insert, hvw, hvU, or_self, ↓reduceIte]
      · let qOdd : {q : OddPrimes // ratPlace q.1 ∈ S ∪ T} :=
          ⟨⟨ℓ, hℓ.out, hℓ2⟩, Set.mem_union_right S hwT⟩
        let αw : Additive (ZMod qOdd.1.1)ˣ := ratResidueUnitsAddEquiv ℓ (β ⟨ratPlace ℓ, hwT⟩)
        obtain ⟨zw, hzw⟩ := ratTameBoundaryOnS_surjective (S ∪ T)
          (DirectSum.lof ℤ _ (fun q ↦ Additive (ZMod q.1.1)ˣ) qOdd αw)
        refine ⟨zw + zU, fun v ↦ ?_⟩
        rw [Submodule.coe_add, map_add, hzU v]
        by_cases hvw : v.1 = ratPlace ℓ
        · have hv_eq : v = ⟨ratPlace ℓ, hwT⟩ := Subtype.ext hvw
          subst hv_eq
          simp only [Finset.mem_insert_self, hwU, ↓reduceIte, add_zero]
          apply (ratResidueUnitsAddEquiv ℓ).injective
          rw [← ratTameHom_eq_ratResidueUnitsAddEquiv_placeTameHom]
          have happ := DFunLike.congr_fun hzw qOdd
          rwa [ratTameBoundaryOnS_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same] at happ
        · have hzw0 : placeTameHom ℤ ℚ v.1 zw.1 = 0 := by
            obtain ⟨r, hr, hv_r⟩ := exists_ratPlace_eq v.1
            rw [hv_r, ← ratTameHom_eq_zero_iff_placeTameHom]
            by_cases hr2 : r = 2
            · subst hr2; rw [ratTameHom_two_eq_zero, LinearMap.zero_apply]
            · let rQ : {q : OddPrimes // ratPlace q.1 ∈ S ∪ T} :=
                ⟨⟨r, hr.out, hr2⟩, Set.mem_union_right S (hv_r ▸ v.2)⟩
              have hne : rQ ≠ qOdd := fun h ↦ hvw (hv_r.trans (congrArg (ratPlace ·.1.1) h))
              have happ := DFunLike.congr_fun hzw rQ
              rwa [ratTameBoundaryOnS_apply, DirectSum.lof_eq_of,
                DirectSum.of_eq_of_ne
                  (β := fun q : {q : OddPrimes // ratPlace q.1 ∈ S ∪ T} ↦ Additive (ZMod q.1.1)ˣ)
                  qOdd rQ αw hne] at happ
          rw [hzw0, zero_add]
          by_cases hvU : v.1 ∈ U
          · simp only [Finset.mem_insert, hvw, hvU, or_true, ↓reduceIte]
          · simp only [Finset.mem_insert, hvw, hvU, or_self, ↓reduceIte]
  obtain ⟨z, hz⟩ := hex hT.toFinset (by simp)
  exact ⟨z, funext fun v ↦ by
    rw [relTameBoundary_apply, hz v,
      ite_eq_left_iff.mpr (fun h ↦ absurd (hT.mem_toFinset.mpr v.2) h)]⟩

/-! ### 3. Odd-Prime $p$-Adic Completion Vanishing and $\ell \equiv 1 \pmod p$ Sharpness -/

private lemma padicInt_isUnit_natCast_of_coprime (p m : ℕ) [Fact p.Prime] (hcop : m.Coprime p) :
    IsUnit (m : ℤ_[p]) := by
  have hdvd_not : ¬ ((p : ℤ) ∣ (m : ℤ)) :=
    mt Int.natCast_dvd_natCast.mp ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hcop.symm)
  have hnorm_not_lt : ¬ (‖((m : ℤ) : ℤ_[p])‖ < 1) := by rwa [PadicInt.norm_int_lt_one_iff_dvd]
  have hcast : ((m : ℤ) : ℤ_[p]) = (m : ℤ_[p]) := Int.cast_natCast m
  rw [hcast] at hnorm_not_lt
  exact PadicInt.isUnit_iff.mpr
    (le_antisymm (PadicInt.norm_le_one (m : ℤ_[p])) (not_lt.mp hnorm_not_lt))

private lemma subsingleton_torsion_quot_padicTensor_of_coprime_ann {M : Type*} [AddCommGroup M]
    (p : ℕ) [Fact p.Prime] (hann : ∀ x : M, ∃ m : ℕ, m.Coprime p ∧ m • x = 0) :
    (∀ n : ℕ, Subsingleton (torsionBy ℤ M (p ^ n : ℤ))) ∧
    (∀ n : ℕ, Subsingleton (QuotSMulTop (p ^ n : ℤ) M)) ∧
    Subsingleton (ℤ_[p] ⊗[ℤ] M) := by
  have hdiv : ∀ (n : ℕ) (x : M),
      x = (p ^ n : ℤ) • (Nat.gcdB (hann x).choose (p ^ n) • x) := fun n x ↦ by
    let m := (hann x).choose
    obtain ⟨hcop, hm0⟩ := (hann x).choose_spec
    have hcopn : m.Coprime (p ^ n) := hcop.pow_right n
    have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m (p ^ n) + (p ^ n : ℤ) * Nat.gcdB m (p ^ n) := by
      have hg := Nat.gcd_eq_gcd_ab m (p ^ n)
      rwa [hcopn.gcd_eq_one, Nat.cast_one] at hg
    have hm_z : (m : ℤ) • x = 0 := by rw [natCast_zsmul, hm0]
    calc x = ((m : ℤ) * Nat.gcdA m (p ^ n) + (p ^ n : ℤ) * Nat.gcdB m (p ^ n)) • x := by
          rw [← hbez, one_smul]
      _ = Nat.gcdA m (p ^ n) • ((m : ℤ) • x) + (p ^ n : ℤ) • (Nat.gcdB m (p ^ n) • x) := by
          rw [add_smul, mul_comm (m : ℤ), mul_smul, mul_smul]
      _ = (p ^ n : ℤ) • (Nat.gcdB m (p ^ n) • x) := by rw [hm_z, smul_zero, zero_add]
  refine ⟨fun n ↦ ⟨fun x y ↦ Subtype.ext ?_⟩, fun n ↦ ⟨fun q₁ q₂ ↦ ?_⟩, ⟨fun t₁ t₂ ↦ ?_⟩⟩
  · have hx0 : x.1 = 0 := by rw [hdiv n x.1, smul_comm, (mem_torsionBy_iff _ _).mp x.2, smul_zero]
    have hy0 : y.1 = 0 := by rw [hdiv n y.1, smul_comm, (mem_torsionBy_iff _ _).mp y.2, smul_zero]
    exact hx0.trans hy0.symm
  · have hq0 : ∀ q : QuotSMulTop (p ^ n : ℤ) M, q = 0 := fun q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        rw [hdiv n x, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨_, Submodule.mem_top, rfl⟩
    exact (hq0 q₁).trans (hq0 q₂).symm
  · have ht0 : ∀ t : ℤ_[p] ⊗[ℤ] M, t = 0 := fun t ↦
      TensorProduct.inductionOn t
        (fun c x ↦ by
          let m := (hann x).choose
          obtain ⟨hcop, hm0⟩ := (hann x).choose_spec
          obtain ⟨u, hu⟩ := padicInt_isUnit_natCast_of_coprime p m hcop
          have hc_eq : c = (m : ℤ) • (c * ↑u⁻¹) := by
            change c = (m : ℤ_[p]) * (c * ↑u⁻¹)
            rw [← hu, mul_comm c, ← mul_assoc, Units.mul_inv, one_mul]
          have hm_z : (m : ℤ) • x = 0 := by rw [natCast_zsmul, hm0]
          rw [hc_eq, TensorProduct.smul_tmul, hm_z, TensorProduct.tmul_zero])
        (fun _ _ iha ihb ↦ by rw [iha, ihb, add_zero])
    exact (ht0 t₁).trans (ht0 t₂).symm

private lemma two_nsmul_tameKernel_rat_empty (y : tameKernel ℤ ℚ ∅) : 2 • y = 0 := by
  have hy : y.1 ∈ Submodule.span ℤ {symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)} := by
    rw [← tameKernel_rat_empty_eq_span_neg_one.2]; exact y.2
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hy
  apply Subtype.ext
  change 2 • y.1 = 0
  rw [← hk, smul_comm, MilnorKTheory.two_nsmul_symbol₂_self (-1 : ℚˣ), smul_zero]

/-- Short exactness of $0 \to K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \emptyset) \to
K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_p\}) \to
\mathrm{Additive}((\mathbb{Z}/p\mathbb{Z})^\times) \to 0$ for an odd prime $p$. -/
theorem exact_and_surjective_tameKernel_rat_singleton (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    let f : tameKernel ℤ ℚ {ratPlace p} →ₗ[ℤ] Additive (ZMod p)ˣ :=
      (ratTameHom p).comp (tameKernel ℤ ℚ {ratPlace p}).subtype
    Exact (tameKernelInclusion ℤ ℚ (Set.empty_subset {ratPlace p})) f ∧ Surjective f := by
  intro f
  let pQ : {q : OddPrimes // ratPlace q.1 ∈ ({ratPlace p} : Set (HeightOneSpectrum ℤ))} :=
    ⟨⟨p, Fact.out, hp⟩, Set.mem_singleton _⟩
  have huniq : Subsingleton {q : OddPrimes //
      ratPlace q.1 ∈ ({ratPlace p} : Set (HeightOneSpectrum ℤ))} :=
    ⟨fun q₁ q₂ ↦ Subtype.ext (Subtype.ext (ratPlace_eq_iff.mp
      ((Set.mem_singleton_iff.mp q₁.2).trans (Set.mem_singleton_iff.mp q₂.2).symm)))⟩
  have hf_eq : ∀ z, f z = ratTameBoundaryOnS {ratPlace p} z pQ := fun z ↦
    (ratTameBoundaryOnS_apply {ratPlace p} z pQ).symm
  refine ⟨fun z ↦ ?_, fun y ↦ ?_⟩
  · rw [← (exact_tameKernel_empty_ratTameBoundaryOnS {ratPlace p}) z]
    refine ⟨fun h ↦ DFinsupp.ext fun q ↦ ?_, fun h ↦ ?_⟩
    · rw [DFinsupp.zero_apply, Subsingleton.elim q pQ, ← hf_eq z, h]
    · have hpQ := DFunLike.congr_fun h pQ
      rwa [DFinsupp.zero_apply, ← hf_eq z] at hpQ
  · obtain ⟨z, hz⟩ := ratTameBoundaryOnS_surjective {ratPlace p}
      (DirectSum.lof ℤ _ (fun q ↦ Additive (ZMod q.1.1)ˣ) pQ y)
    exact ⟨z, by rw [hf_eq, hz, DirectSum.lof_eq_of, DirectSum.of_eq_same]⟩

/-- **Exact cardinality
$\lvert K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_p\}) \rvert = 2(p - 1)$**
for every odd prime $p$. -/
theorem card_tameKernel_rat_singleton (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card ↥(tameKernel ℤ ℚ {ratPlace p}) = 2 * (p - 1) := by
  let f : tameKernel ℤ ℚ {ratPlace p} →ₗ[ℤ] Additive (ZMod p)ˣ :=
    (ratTameHom p).comp (tameKernel ℤ ℚ {ratPlace p}).subtype
  obtain ⟨hex, hsurj⟩ := exact_and_surjective_tameKernel_rat_singleton p hp
  have hker_eq := LinearMap.exact_iff.mp hex
  have hquot_equiv := f.quotKerEquivOfSurjective hsurj
  have hker_equiv : tameKernel ℤ ℚ ∅ ≃ₗ[ℤ] LinearMap.ker f :=
    (LinearEquiv.ofInjective _ (injective_tameKernelInclusion ℤ ℚ _)).trans
      (LinearEquiv.ofEq _ _ hker_eq.symm)
  have hcard_ker : Nat.card ↥(LinearMap.ker f) = 2 := by
    rw [Nat.card_congr hker_equiv.toEquiv.symm, card_tameKernel_rat_empty]
  have hcard_quot : Nat.card (tameKernel ℤ ℚ {ratPlace p} ⧸ LinearMap.ker f) = p - 1 := by
    rw [Nat.card_congr hquot_equiv.toEquiv]
    change Nat.card (ZMod p)ˣ = p - 1
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime)]
  have hprod := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (LinearMap.ker f).toAddSubgroup
  change Nat.card ↥(tameKernel ℤ ℚ {ratPlace p}) =
    Nat.card (tameKernel ℤ ℚ {ratPlace p} ⧸ LinearMap.ker f) * Nat.card ↥(LinearMap.ker f) at hprod
  rw [hprod, hcard_quot, hcard_ker, mul_comm]

/-- Every element of $K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_p\})$ ($p$ odd
prime) is annihilated by $2(p - 1)$. -/
theorem two_mul_pred_nsmul_tameKernel_rat_singleton (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (x : tameKernel ℤ ℚ {ratPlace p}) : (2 * (p - 1)) • x = 0 := by
  let f : tameKernel ℤ ℚ {ratPlace p} →ₗ[ℤ] Additive (ZMod p)ˣ :=
    (ratTameHom p).comp (tameKernel ℤ ℚ {ratPlace p}).subtype
  obtain ⟨hex, -⟩ := exact_and_surjective_tameKernel_rat_singleton p hp
  have hpm1 : f ((p - 1) • x) = 0 := by
    rw [map_nsmul]; apply Additive.toMul.injective; rw [toMul_nsmul, toMul_zero]
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
    rw [← hcard, pow_card_eq_one]
  obtain ⟨y, hy⟩ := (hex ((p - 1) • x)).mp hpm1
  rw [mul_nsmul', ← hy, ← map_nsmul, two_nsmul_tameKernel_rat_empty y, map_zero]

private lemma coprime_ann_of_forall_not_dvd (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {S : Set (HeightOneSpectrum ℤ)}
    (hS : ∀ ℓ : OddPrimes, ratPlace ℓ.1 ∈ S → ¬ (p ∣ (ℓ.1 - 1))) (x : tameKernel ℤ ℚ S) :
    ∃ m : ℕ, m.Coprime p ∧ m • x = 0 := by
  classical
  let y := ratTameBoundaryOnS S x
  let P : ℕ := ∏ q ∈ y.support, (q.1.1 - 1)
  have hP_cop : P.Coprime p := Nat.Coprime.prod_left fun q _ ↦
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (hS q.1 q.2)).symm
  have hPy : P • y = 0 := DFinsupp.ext fun q ↦ by
    rw [DFinsupp.smul_apply, DFinsupp.zero_apply]
    by_cases hq : q ∈ y.support
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem
        (fun r : {r : OddPrimes // ratPlace r.1 ∈ S} ↦ r.1.1 - 1) hq
      dsimp only [P]
      rw [hk, mul_comm, mul_nsmul']
      have hcard : Fintype.card (ZMod q.1.1)ˣ = q.1.1 - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime q.1.2.1]
      have h0 : (q.1.1 - 1) • y q = 0 := Additive.toMul.injective
        (by rw [toMul_nsmul, toMul_zero, ← hcard, pow_card_eq_one])
      rw [h0, nsmul_zero]
    · rw [not_not.mp ((DFinsupp.mem_support_toFun y q).not.mp hq), smul_zero]
  obtain ⟨z, hz⟩ := (exact_tameKernel_empty_ratTameBoundaryOnS S (P • x)).mp
    (by rw [map_nsmul]; exact hPy)
  have h2_cop : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 hdvd with h1 | h2
    · omega
    · exact hp h2.symm
  exact ⟨2 * P, h2_cop.mul_left hP_cop,
    by rw [mul_nsmul', ← hz, ← map_nsmul, two_nsmul_tameKernel_rat_empty z, map_zero]⟩

/-- **General prime-avoidance vanishing** for $K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, S)$ when
$p \nmid (\ell - 1)$ for all odd primes $\ell \in S$. -/
theorem subsingleton_padicTensor_tameKernel_rat_of_forall_not_dvd (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) {S : Set (HeightOneSpectrum ℤ)}
    (hS : ∀ ℓ : OddPrimes, ratPlace ℓ.1 ∈ S → ¬ (p ∣ (ℓ.1 - 1))) :
    (∀ n : ℕ, Subsingleton (torsionBy ℤ (tameKernel ℤ ℚ S) (p ^ n : ℤ))) ∧
    (∀ n : ℕ, Subsingleton (QuotSMulTop (p ^ n : ℤ) (tameKernel ℤ ℚ S))) ∧
    Subsingleton (ℤ_[p] ⊗[ℤ] tameKernel ℤ ℚ S) :=
  subsingleton_torsion_quot_padicTensor_of_coprime_ann p (coprime_ann_of_forall_not_dvd p hp hS)

private lemma not_dvd_pred_singleton_self (p : ℕ) [Fact p.Prime] :
    ∀ ℓ : OddPrimes, ratPlace ℓ.1 ∈ ({ratPlace p} : Set (HeightOneSpectrum ℤ)) →
      ¬ (p ∣ (ℓ.1 - 1)) := fun ℓ hmem hdvd ↦ by
  have hℓp : ℓ.1 = p := ratPlace_eq_iff.mp (Set.mem_singleton_iff.mp hmem)
  rw [hℓp] at hdvd
  have hp2 := (Fact.out : p.Prime).two_le
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **$p^n$-torsion vanishing of $K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_p\})$**
for every odd prime $p \ge 3$. -/
theorem subsingleton_torsionBy_tameKernel_rat_singleton (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (n : ℕ) : Subsingleton (torsionBy ℤ (tameKernel ℤ ℚ {ratPlace p}) (p ^ n : ℤ)) :=
  (subsingleton_padicTensor_tameKernel_rat_of_forall_not_dvd p hp
    (not_dvd_pred_singleton_self p)).1 n

/-- **Mod-$p^n$ vanishing**
$K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_p\}) / p^n = 0$ for odd primes $p$. -/
theorem subsingleton_quotSMulTop_tameKernel_rat_singleton (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (n : ℕ) : Subsingleton (QuotSMulTop (p ^ n : ℤ) (tameKernel ℤ ℚ {ratPlace p})) :=
  (subsingleton_padicTensor_tameKernel_rat_of_forall_not_dvd p hp
    (not_dvd_pred_singleton_self p)).2.1 n

/-- **Exact $p$-adic completion vanishing**
$\mathbb{Z}_p \otimes_{\mathbb{Z}} K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_p\})
= 0$ for every odd prime $p \ge 3$. -/
theorem subsingleton_padicTensor_tameKernel_rat_singleton (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Subsingleton (ℤ_[p] ⊗[ℤ] tameKernel ℤ ℚ {ratPlace p}) :=
  (subsingleton_padicTensor_tameKernel_rat_of_forall_not_dvd p hp
    (not_dvd_pred_singleton_self p)).2.2

/-- Symmetric tensor-order vanishing for every odd prime $p \ge 3$. -/
theorem subsingleton_tameKernel_rat_singleton_padicTensor (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Subsingleton (tameKernel ℤ ℚ {ratPlace p} ⊗[ℤ] ℤ_[p]) :=
  have : Subsingleton (ℤ_[p] ⊗[ℤ] tameKernel ℤ ℚ {ratPlace p}) :=
    subsingleton_padicTensor_tameKernel_rat_singleton p hp
  (TensorProduct.comm ℤ ℤ_[p] (tameKernel ℤ ℚ {ratPlace p})).symm.toEquiv.subsingleton

/-! #### Sharpness when $p \mid (\ell - 1)$ and the $(p, \ell) = (3, 7)$ Counterexample -/

/-- Mod-$p$ homomorphism
$K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_p, \mathfrak{p}_\ell\}) / p
\to_{\mathbb{Z}} \mathrm{Additive}((\mathbb{Z}/\ell\mathbb{Z})^\times) / p$ induced by
$\partial_\ell$. -/
@[expose]
noncomputable def tameKernelPairModMap (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] :
    QuotSMulTop (p : ℤ) (tameKernel ℤ ℚ {ratPlace p, ratPlace ℓ}) →ₗ[ℤ]
      QuotSMulTop (p : ℤ) (Additive (ZMod ℓ)ˣ) :=
  QuotSMulTop.map (p : ℤ)
    ((ratTameHom ℓ).comp (tameKernel ℤ ℚ {ratPlace p, ratPlace ℓ}).subtype)

/-- Bijectivity of `tameKernelPairModMap p ℓ` for an odd prime $p$ and any prime $\ell \neq p$. -/
theorem bijective_tameKernelPairModMap (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hp : p ≠ 2) (hpℓ : p ≠ ℓ) : Bijective (tameKernelPairModMap p ℓ) := by
  let f : tameKernel ℤ ℚ {ratPlace p, ratPlace ℓ} →ₗ[ℤ] Additive (ZMod ℓ)ˣ :=
    (ratTameHom ℓ).comp (tameKernel ℤ ℚ {ratPlace p, ratPlace ℓ}).subtype
  have hsub_set : ({ratPlace p} : Set (HeightOneSpectrum ℤ)) ≤ {ratPlace p, ratPlace ℓ} :=
    fun _ hv ↦ Or.inl (Set.mem_singleton_iff.mp hv)
  have hex_f : Exact (tameKernelInclusion ℤ ℚ hsub_set) f := by
    intro z
    refine ⟨fun hz ↦ ⟨⟨z.1, mem_tameKernel_iff.mpr fun v hv ↦ ?_⟩, rfl⟩, ?_⟩
    · by_cases hvℓ : v = ratPlace ℓ
      · subst hvℓ; exact (ratTameHom_eq_zero_iff_placeTameHom ℓ z.1).mp hz
      · exact mem_tameKernel_iff.mp z.2 v fun hmem ↦
          hmem.elim (fun hvp ↦ hv (Set.mem_singleton_iff.mpr hvp)) hvℓ
    · rintro ⟨w, rfl⟩
      have hne_place : ratPlace ℓ ∉ ({ratPlace p} : Set (HeightOneSpectrum ℤ)) :=
        fun hm ↦ hpℓ (ratPlace_eq_iff.mp (Set.mem_singleton_iff.mp hm)).symm
      exact (ratTameHom_eq_zero_iff_placeTameHom ℓ w.1).mpr
        (mem_tameKernel_iff.mp w.2 (ratPlace ℓ) hne_place)
  have hsurj_f : Surjective f := fun y ↦ by
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      refine ⟨0, ?_⟩
      have : Subsingleton (Additive (ZMod 2)ˣ) := inferInstanceAs (Subsingleton (ZMod 2)ˣ)
      exact Subsingleton.elim _ _
    · let qOdd : {q : OddPrimes //
          ratPlace q.1 ∈ ({ratPlace p, ratPlace ℓ} : Set (HeightOneSpectrum ℤ))} :=
        ⟨⟨ℓ, Fact.out, hℓ2⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
      obtain ⟨z, hz⟩ := ratTameBoundaryOnS_surjective {ratPlace p, ratPlace ℓ}
        (DirectSum.lof ℤ _ (fun q ↦ Additive (ZMod q.1.1)ˣ) qOdd y)
      refine ⟨z, ?_⟩
      have happ := DFunLike.congr_fun hz qOdd
      rwa [ratTameBoundaryOnS_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same] at happ
  have hex_q := QuotSMulTop.map_exact (p : ℤ) hex_f hsurj_f
  have hsurj_q := QuotSMulTop.map_surjective (p : ℤ) hsurj_f
  have : Subsingleton (QuotSMulTop (p : ℤ) (tameKernel ℤ ℚ {ratPlace p})) := by
    have h := subsingleton_quotSMulTop_tameKernel_rat_singleton p hp 1
    rwa [pow_one] at h
  refine ⟨(LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun x hx ↦ ?_), hsurj_q⟩
  obtain ⟨y, rfl⟩ := (hex_q x).mp hx
  rw [Subsingleton.elim y 0, map_zero]
  exact Submodule.zero_mem ⊥

/-- **Sharpness isomorphism (part 1)**: for an odd prime $p$ and any prime $\ell \neq p$,
$\partial_\ell$ induces a $\mathbb{Z}$-linear isomorphism
$K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_p, \mathfrak{p}_\ell\}) / p
\simeq_{\mathbb{Z}} \mathrm{Additive}((\mathbb{Z}/\ell\mathbb{Z})^\times) / p$. -/
@[expose]
noncomputable def tameKernelPairModEquivUnitsMod (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hp : p ≠ 2) (hpℓ : p ≠ ℓ) :
    QuotSMulTop (p : ℤ) (tameKernel ℤ ℚ {ratPlace p, ratPlace ℓ}) ≃ₗ[ℤ]
      QuotSMulTop (p : ℤ) (Additive (ZMod ℓ)ˣ) :=
  LinearEquiv.ofBijective (tameKernelPairModMap p ℓ) (bijective_tameKernelPairModMap p ℓ hp hpℓ)

/-- Canonical $\mathbb{Z}$-linear map $\mathbb{Z}/p\mathbb{Z} \to_{\mathbb{Z}}
\mathrm{Additive}((\mathbb{Z}/\ell\mathbb{Z})^\times) / p$ sending $1 \mapsto [g]$. -/
@[expose]
noncomputable def zmodToUnitsModMap (p ℓ : ℕ) (g : (ZMod ℓ)ˣ) :
    ZMod p →ₗ[ℤ] QuotSMulTop (p : ℤ) (Additive (ZMod ℓ)ˣ) :=
  let qg : QuotSMulTop (p : ℤ) (Additive (ZMod ℓ)ˣ) := Submodule.Quotient.mk (Additive.ofMul g)
  (Submodule.liftQ (Ideal.span {(p : ℤ)})
    (LinearMap.toSpanSingleton ℤ (QuotSMulTop (p : ℤ) (Additive (ZMod ℓ)ˣ)) qg)
    fun k hk ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hk
      change ((p : ℤ) * c) • qg = 0
      have hp0 : (p : ℤ) • qg = 0 := by
        change Submodule.Quotient.mk ((p : ℤ) • Additive.ofMul g) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul (Additive.ofMul g) (p : ℤ)
          (⊤ : Submodule ℤ (Additive (ZMod ℓ)ˣ)) trivial
      rw [mul_comm, mul_smul, hp0, smul_zero]).comp
    (Int.quotientSpanNatEquivZMod p).symm.toIntLinearEquiv.toLinearMap

/-- Cyclicity of $(\mathbb{Z}/\ell\mathbb{Z})^\times$ for a prime $\ell$. -/
theorem exists_cyclic_generator_units_zmod (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ g : (ZMod ℓ)ˣ, ∀ u : (ZMod ℓ)ˣ, u ∈ Subgroup.zpowers g :=
  IsCyclic.exists_generator

/-- Bijectivity of `zmodToUnitsModMap p ℓ g` when $g$ generates $(\mathbb{Z}/\ell\mathbb{Z})^\times$
and $p \mid (\ell - 1)$. -/
theorem bijective_zmodToUnitsModMap (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hdvd : p ∣ ℓ - 1) (g : (ZMod ℓ)ˣ) (hg : ∀ u : (ZMod ℓ)ˣ, u ∈ Subgroup.zpowers g) :
    Bijective (zmodToUnitsModMap p ℓ g) := by
  have hord : orderOf g = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : ℓ.Prime)]
  refine ⟨(LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun x hx ↦ ?_), fun q ↦ ?_⟩
  · obtain ⟨q₀, rfl⟩ := (Int.quotientSpanNatEquivZMod p).surjective x
    obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    have hq : (Int.quotientSpanNatEquivZMod p).symm.toIntLinearEquiv.toLinearMap
        (Int.quotientSpanNatEquivZMod p (Submodule.Quotient.mk (p := Ideal.span {(p : ℤ)}) k)) =
        Submodule.Quotient.mk (p := Ideal.span {(p : ℤ)}) k :=
      RingEquiv.symm_apply_apply _ _
    have hmk : k • Submodule.Quotient.mk (Additive.ofMul g) =
        (0 : QuotSMulTop (p : ℤ) (Additive (ZMod ℓ)ˣ)) := by
      change zmodToUnitsModMap p ℓ g _ = 0 at hx
      rwa [zmodToUnitsModMap, LinearMap.comp_apply, hq, Submodule.liftQ_apply,
        LinearMap.toSpanSingleton_apply] at hx
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists] at hmk
    obtain ⟨w, -, hw⟩ := hmk
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Additive.toMul w))
    have hw' : w = m • Additive.ofMul g :=
      Additive.toMul.injective (by rw [toMul_zsmul, toMul_ofMul, hm])
    have hdiff : (k - (p : ℤ) * m) • Additive.ofMul g = 0 := by
      rw [sub_smul, ← hw, mul_smul, ← hw']; abel
    have hzpow : g ^ (k - (p : ℤ) * m) = 1 := by
      simpa only [toMul_zsmul, toMul_ofMul, toMul_zero] using congrArg Additive.toMul hdiff
    have hdvd_ord : ((orderOf g : ℕ) : ℤ) ∣ (k - (p : ℤ) * m) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hzpow
    rw [hord] at hdvd_ord
    have hp_dvd : (p : ℤ) ∣ k := sub_add_cancel k ((p : ℤ) * m) ▸
      dvd_add ((Int.natCast_dvd_natCast.mpr hdvd).trans hdvd_ord) (dvd_mul_right (p : ℤ) m)
    rw [Submodule.mem_bot]
    exact (RingEquiv.map_eq_zero_iff _).mpr
      ((Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr hp_dvd))
  · induction q using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Additive.toMul x))
      refine ⟨(k : ZMod p), ?_⟩
      have hq : (Int.quotientSpanNatEquivZMod p).symm.toIntLinearEquiv.toLinearMap (k : ZMod p) =
          Submodule.Quotient.mk (p := Ideal.span {(p : ℤ)}) k :=
        (Int.quotientSpanNatEquivZMod p).injective
          ((RingEquiv.apply_symm_apply _ _).trans (map_intCast _ k).symm)
      rw [zmodToUnitsModMap, LinearMap.comp_apply, hq, Submodule.liftQ_apply,
        LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul]
      exact congrArg Submodule.Quotient.mk
        (Additive.toMul.injective (by rw [toMul_zsmul, toMul_ofMul, hk]))

/-- **Sharpness isomorphism (part 2)**: for an odd prime $p$ and a prime $\ell$ with
$p \mid (\ell - 1)$,
$K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_p, \mathfrak{p}_\ell\}) / p
\simeq_{\mathbb{Z}} \mathrm{ZMod}\,p$. -/
@[expose]
noncomputable def tameKernelPairModEquivZMod (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hp : p ≠ 2) (hdvd : p ∣ ℓ - 1) :
    QuotSMulTop (p : ℤ) (tameKernel ℤ ℚ {ratPlace p, ratPlace ℓ}) ≃ₗ[ℤ] ZMod p :=
  have hpℓ : p ≠ ℓ := fun h ↦ by
    subst h
    have := (Fact.out : p.Prime).two_le; have := Nat.le_of_dvd (by omega) hdvd; omega
  let g : (ZMod ℓ)ˣ := (exists_cyclic_generator_units_zmod ℓ).choose
  have hg : ∀ u : (ZMod ℓ)ˣ, u ∈ Subgroup.zpowers g :=
    (exists_cyclic_generator_units_zmod ℓ).choose_spec
  (tameKernelPairModEquivUnitsMod p ℓ hp hpℓ).trans
    (LinearEquiv.ofBijective (zmodToUnitsModMap p ℓ g)
      (bijective_zmodToUnitsModMap p ℓ hdvd g hg)).symm

/-- Exact cardinality $\lvert K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q},
\{\mathfrak{p}_p, \mathfrak{p}_\ell\}) / p \rvert = p$ when $p$ is odd and $p \mid (\ell - 1)$. -/
theorem card_tameKernel_rat_pair_mod (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hp : p ≠ 2) (hdvd : p ∣ ℓ - 1) :
    Nat.card (QuotSMulTop (p : ℤ) (tameKernel ℤ ℚ {ratPlace p, ratPlace ℓ})) = p := by
  rw [Nat.card_congr (tameKernelPairModEquivZMod p ℓ hp hdvd).toEquiv, Nat.card_zmod]

/-- **Sharpness for $p$-adic completions**: when $p$ is odd and $p \mid (\ell - 1)$,
$\mathbb{Z}_p \otimes_{\mathbb{Z}} K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q},
\{\mathfrak{p}_p, \mathfrak{p}_\ell\})$ is nontrivial. -/
theorem nontrivial_padicTensor_tameKernel_rat_pair (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hp : p ≠ 2) (hdvd : p ∣ ℓ - 1) :
    Nontrivial (ℤ_[p] ⊗[ℤ] tameKernel ℤ ℚ {ratPlace p, ratPlace ℓ}) := by
  let e := tameKernelPairModEquivZMod p ℓ hp hdvd
  let π : tameKernel ℤ ℚ {ratPlace p, ratPlace ℓ} →ₗ[ℤ] ZMod p :=
    e.toLinearMap.comp ((p : ℤ) • (⊤ : Submodule ℤ _)).mkQ
  let bil : ℤ_[p] →ₗ[ℤ] tameKernel ℤ ℚ {ratPlace p, ratPlace ℓ} →ₗ[ℤ] ZMod p :=
    { toFun := fun c ↦
        { toFun := fun x ↦ PadicInt.toZMod c * π x
          map_add' := fun x y ↦ by rw [map_add, mul_add]
          map_smul' := fun n x ↦ by
            rw [map_smul, RingHom.id_apply, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm] }
      map_add' := fun c₁ c₂ ↦ by ext x; simp [add_mul]
      map_smul' := fun n c ↦ by
        ext x
        change PadicInt.toZMod ((n : ℤ_[p]) * c) * π x = n • (PadicInt.toZMod c * π x)
        rw [map_mul, map_intCast, zsmul_eq_mul, mul_assoc] }
  obtain ⟨q₁, hq₁⟩ := e.surjective (1 : ZMod p)
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  refine ⟨⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x₁, 0, fun h0 ↦ ?_⟩⟩
  have h1 : TensorProduct.lift bil ((1 : ℤ_[p]) ⊗ₜ[ℤ] x₁) = 1 := by
    change PadicInt.toZMod (1 : ℤ_[p]) * e (Submodule.Quotient.mk x₁) = 1
    rw [map_one, hq₁, mul_one]
  rw [h0, map_zero] at h1
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  exact zero_ne_one h1

/-- The primitive root $\overline{3} \in (\mathbb{Z}/7\mathbb{Z})^\times$ of order $6$. -/
@[expose]
def mod7PrimitiveRoot : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

/-- Generation of $(\mathbb{Z}/7\mathbb{Z})^\times$ by `mod7PrimitiveRoot`. -/
theorem mem_zpowers_mod7PrimitiveRoot (u : (ZMod 7)ˣ) :
    u ∈ Subgroup.zpowers mod7PrimitiveRoot := by
  have hpow : ∀ v : (ZMod 7)ˣ, ∃ k : Fin 6, mod7PrimitiveRoot ^ (k : ℕ) = v := by decide
  obtain ⟨k, hk⟩ := hpow u
  exact ⟨(k : ℕ), by simpa using hk⟩

/-- Explicit $\mathbb{Z}$-linear isomorphism
$K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_3, \mathfrak{p}_7\}) / 3
\simeq_{\mathbb{Z}} \mathrm{ZMod}\,3$ normalized on
$\overline{3} \in (\mathbb{Z}/7\mathbb{Z})^\times$. -/
@[expose]
noncomputable def tameKernelRatThreeSevenModThreeEquiv :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    QuotSMulTop (3 : ℤ) (tameKernel ℤ ℚ {ratPlace 3, ratPlace 7}) ≃ₗ[ℤ] ZMod 3 :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  (tameKernelPairModEquivUnitsMod 3 7 (by omega) (by omega)).trans
    (LinearEquiv.ofBijective (zmodToUnitsModMap 3 7 mod7PrimitiveRoot)
      (bijective_zmodToUnitsModMap 3 7 (by omega) mod7PrimitiveRoot
        mem_zpowers_mod7PrimitiveRoot)).symm

/-- Exact cardinality
$\lvert K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_3, \mathfrak{p}_7\}) / 3 \rvert
= 3$. -/
theorem card_tameKernel_rat_three_seven_mod_three :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    Nat.card (QuotSMulTop (3 : ℤ) (tameKernel ℤ ℚ {ratPlace 3, ratPlace 7})) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact card_tameKernel_rat_pair_mod 3 7 (by omega) (by omega)

/-- Non-vanishing of
$K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_3, \mathfrak{p}_7\}) / 3$. -/
theorem nontrivial_tameKernel_rat_three_seven_mod_three :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    Nontrivial (QuotSMulTop (3 : ℤ) (tameKernel ℤ ℚ {ratPlace 3, ratPlace 7})) := by
  have : Fact (1 < 3) := ⟨by omega⟩
  exact tameKernelRatThreeSevenModThreeEquiv.toEquiv.nontrivial

/-- Non-vanishing of $\mathbb{Z}_3 \otimes_{\mathbb{Z}}
K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_3, \mathfrak{p}_7\})$. -/
theorem nontrivial_padicTensor_tameKernel_rat_three_seven :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    Nontrivial (ℤ_[3] ⊗[ℤ] tameKernel ℤ ℚ {ratPlace 3, ratPlace 7}) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact nontrivial_padicTensor_tameKernel_rat_pair 3 7 (by omega) (by omega)

end PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization
