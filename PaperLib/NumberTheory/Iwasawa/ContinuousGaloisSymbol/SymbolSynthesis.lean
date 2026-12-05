/-
Tate's continuous Galois symbol on Milnor K_2(F) and K_2(F)/m, divisibility and ℓ-power tower
coherence, the ℓ-adic Tate Chern character on K_2(F) ⊗ ℤ_ℓ, primitive-root Brauer untwisting,
restriction compatibility, Tate's corestriction projection formula, the exact mod-2 isomorphism
over ℝ, unconditional rational non-vanishing, and base-field and odd-exponent sharpness.
References:
  J. Tate (1976), Relations between K_2 and Galois cohomology, Invent. Math. 36, 257-274, §§2-3.
  C. Soulé (1979), K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale,
    Invent. Math. 55, 251-295, §II.1.
-/
module

public import PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol.KummerCupPairing
public import PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol.MilnorSymbol
public import PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol.ProjectiveSymbolTower
public import PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol.RootsTensorTwist
public import TauCeti.Algebra.CrossedProduct.Comparison
public import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion

import TauCeti.Algebra.BrauerGroup.Real

/-!
# Tate's Continuous Galois Symbol and the $\ell$-Adic Chern Character on $K_2$

Let $F$ be a field with separable closure $F^{\mathrm{sep}}$ and absolute Galois group
$G_F = \mathrm{Gal}(F^{\mathrm{sep}}/F)$. Synthesizing the Matsumoto presentation of $K_2(F)$ and
its mod-$m$ quotients $K_2(F)/m$, the discrete twisted roots-of-unity tensor square
$\mu_m^{\otimes 2} = \mu_m(F^{\mathrm{sep}}) \otimes_{\mathbb{Z}/m\mathbb{Z}}
\mu_m(F^{\mathrm{sep}})$, the degree-$(1, 1)$ continuous Kummer cup-product Steinberg calculus, and
the $\ell$-adic projective cohomology tower, this module develops **Tate's continuous Galois
symbol**
$$h_{F, m} : K_2(F)/m \longrightarrow H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2})$$
for every exponent $m \in \mathbb{N}$ invertible in $F$, together with its coherent $\ell$-adic
projective tower and $\mathbb{Z}_\ell$-linear Chern character
$$h_{F, \ell^\infty} : K_2(F) \otimes_{\mathbb{Z}} \mathbb{Z}_\ell \longrightarrow
  \varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{\ell^n}^{\otimes 2}),$$
following J. Tate (1976), *Relations between $K_2$ and Galois cohomology*, Invent. Math. 36,
257--274, §§2--3, and C. Soulé (1979), *$K$-théorie des anneaux d'entiers de corps de nombres et
cohomologie étale*, Invent. Math. 55, 251--295, §II.1.

## Main declarations

- `tateGaloisSymbol`, `tateGaloisSymbol_milnorSymb`, `tateGaloisSymbol_nsmul_self`,
  `tateGaloisSymbolMod`, `tateGaloisSymbolMod_milnorSymbMod`,
  `tateGaloisSymbolMod_comp_milnorK2ToMod`, `tateGaloisSymbolModLinear`,
  `tateGaloisSymbolPrimePow`, `tateGaloisSymbol_normUnits_eq_zero`,
  `tateGaloisSymbolMod_unique`: Tate's integral, mod-$m$, $(\mathbb{Z}/m\mathbb{Z})$-linear, and
  $\ell^n$-level continuous Galois symbols, norm annihilation, and uniqueness.
- `explicitCoeff2_tateGaloisSymbol_of_dvd`, `explicitCoeff2_tateGaloisSymbolMod_of_dvd`,
  `muTensorTwoPrimePowStepHom`, `MuTensorTwoH2Tower`, `padicTateChernHom`,
  `eval_padicTateChernHom`, `padicTateChernLinear`, `padicTateChernLinear_tmul`: exact
  inverse-system coherence along $d \mid m$ and $\ell^{n+1} \to \ell^n$, and the $\ell$-adic Tate
  Chern character on $K_2(F) \otimes_{\mathbb{Z}} \mathbb{Z}_\ell$.
- `muTensorTwoZetaH2Equiv`, `tateUntwistedKummerSymbolMod`, `tateUntwistedBrauerSymbolMod`,
  `nsmul_tateUntwistedBrauerSymbolMod_eq_zero`, `tateUntwistedBrauerSymbolMod_eq_zero_iff`:
  primitive-root untwisting into $H^2(G_F, \mu_m)$ and the $m$-torsion of $\mathrm{Br}(F)$ with
  Hilbert-90 kernel conservation.
- `muTensorTwoH2Res`, `muTensorTwoH2Res_tateGaloisSymbolMod`, `muTensorTwoH2Cor`,
  `muTensorTwoH2Cor_tateGaloisSymbol`, `muTensorTwoTowerResLinear`,
  `muTensorTwoTowerCorLinear_padicTateChernHom`: base-change restriction compatibility and Tate's
  corestriction projection formula at finite level and in the $\ell$-adic tower.
- `tateGaloisSymbolMod_two_milnorSymbMod_eq_zero_iff_quaternionClass`,
  `tateGaloisSymbolMod_real_two_injective`, `tateGaloisSymbolMod_real_two_bijective`,
  `tateGaloisSymbolModRealTwoEquiv`, `tateGaloisSymbolMod_rat_two_neg_one_ne_zero`,
  `padicTateChernHom_rat_two_neg_one_ne_zero`, `padicTateChernLinear_rat_two_neg_one_ne_zero`:
  mod-$2$ quaternion criterion, the exact isomorphism
  $K_2(\mathbb{R})/2 \xrightarrow{\sim} H^2(G_{\mathbb{R}}, \mu_2^{\otimes 2})$, and unconditional
  non-vanishing over $\mathbb{Q}$ and $\mathbb{Q} \otimes \mathbb{Z}_2$.
- `tateGaloisSymbolMod_eq_zero_of_isAlgClosed`, `tateGaloisSymbolMod_complex_eq_zero`,
  `sharpness_tateGaloisSymbolMod_complex_vs_real_and_rat`,
  `tateGaloisSymbolMod_rat_three_neg_one_eq_zero`, `tateGaloisSymbol_rat_three_not_injective`,
  `sharpness_tateGaloisSymbol_rat_three_vs_integral`: algebraically closed collapse and
  odd-exponent $2$-torsion annihilation obstructing injectivity on integral $K_2(\mathbb{Q})$.
-/

public section
noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol

open scoped PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol TensorProduct

universe u v w

/-! ### 1. Tate's Integral, Mod-$m$, and $\ell^n$-Level Continuous Galois Symbols -/

section IntegralAndModSymbol

/-- **Tate's integral continuous Galois symbol**
$K_2(F) \to H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2})$ for an exponent $m \in \mathbb{N}$
invertible in $F$, obtained by descending the Kummer cup-product pairing along `MilnorK2.liftSymb`
using the Steinberg vanishing theorem `kummerCupSymb_eq_zero_of_add_eq_one` (Tate 1976, §2.1). -/
@[expose]
def tateGaloisSymbol (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    MilnorK2 F →+ TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m) :=
  MilnorK2.liftSymb
    (kummerCupSymbHom F m hm (MuTensorTwo F m) (muTensorTwoPairing F m) muTensorTwoPairing_smul)
    fun _ _ hab ↦ kummerCupSymb_eq_zero_of_add_eq_one F m hm (MuTensorTwo F m)
      (muTensorTwoPairing F m) muTensorTwoPairing_smul hab

/-- On `{a, b}`, `tateGaloisSymbol` evaluates to `(a, b)_{F, m}` in `H²(G_F, μ_m^{⊗2})`. -/
@[simp] theorem tateGaloisSymbol_milnorSymb (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b : Fˣ) :
    tateGaloisSymbol F m hm (milnorSymb F a b) =
      kummerCupSymb F m hm (MuTensorTwo F m) (muTensorTwoPairing F m) muTensorTwoPairing_smul
        a b := rfl

/-- Explicit `(1, 1)` cup-product evaluation of `tateGaloisSymbol` on `milnorSymb F a b`. -/
theorem tateGaloisSymbol_milnorSymb_eq_explicitCup11 (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (a b : Fˣ) :
    tateGaloisSymbol F m hm (milnorSymb F a b) =
      TauCeti.ContCohomology.explicitCup11 (TauCeti.AbsoluteGaloisGroup F)
        (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) (MuTensorTwo F m)
        (muTensorTwoPairing F m) continuous_of_discreteTopology muTensorTwoPairing_smul
        (TauCeti.kummerMap F m hm a).toAdd (TauCeti.kummerMap F m hm b).toAdd :=
  kummerCupSymb_eq_explicitCup11 F m hm (MuTensorTwo F m) (muTensorTwoPairing F m)
    muTensorTwoPairing_smul a b

/-- Every cohomology class in `H²(G_F, μ_m^{⊗2})` is annihilated by `m`. -/
@[simp] theorem nsmul_H2_muTensorTwo_eq_zero (F : Type u) [Field F] (m : ℕ)
    (c : TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m)) :
    m • c = 0 :=
  TauCeti.ContCohomology.nsmul_H2_eq_zero (nsmul_muTensorTwo_eq_zero m) c

/-- Scoped `ZMod m`-module structure on `H²(G_F, μ_m^{⊗2})` induced by `m`-torsion annihilation. -/
scoped instance instModuleZModH2MuTensorTwo (F : Type u) [Field F] (m : ℕ) :
    Module (ZMod m)
      (TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m)) :=
  AddCommGroup.zmodModule (nsmul_H2_muTensorTwo_eq_zero F m)

/-- **Vanishing on $m$-multiples in $K_2(F)$**: `tateGaloisSymbol F m hm (m • z) = 0` for every
`z : MilnorK2 F`, proved on generating symbols via `nsmul_self_kummerCupSymb`. -/
theorem tateGaloisSymbol_nsmul_self (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (z : MilnorK2 F) : tateGaloisSymbol F m hm (m • z) = 0 := by
  refine MilnorK2.induction_on (P := fun w ↦ tateGaloisSymbol F m hm (m • w) = 0) z ?_ ?_
  · intro a b
    rw [map_nsmul, tateGaloisSymbol_milnorSymb,
      nsmul_self_kummerCupSymb F m hm (MuTensorTwo F m) (muTensorTwoPairing F m)
        muTensorTwoPairing_smul a b]
  · intro x y hx hy
    rw [smul_add, map_add, hx, hy, add_zero]

/-- Left `m`-th power annihilation of `tateGaloisSymbol`: `{a ^ m, b}` maps to `0`. -/
theorem tateGaloisSymbol_pow_self_left (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b : Fˣ) : tateGaloisSymbol F m hm (milnorSymb F (a ^ m) b) = 0 := by
  rw [milnorSymb_pow_left, tateGaloisSymbol_nsmul_self]

/-- Right `m`-th power annihilation of `tateGaloisSymbol`: `{a, b ^ m}` maps to `0`. -/
theorem tateGaloisSymbol_pow_self_right (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b : Fˣ) : tateGaloisSymbol F m hm (milnorSymb F a (b ^ m)) = 0 := by
  rw [milnorSymb_pow_right, tateGaloisSymbol_nsmul_self]

/-- **Tate's mod-$m$ continuous Galois symbol**
$h_{F, m} : K_2(F)/m \to H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2})$ for $m$ invertible in $F$,
constructed via `MilnorK2Mod.liftSymb` (Tate 1976, §2.1). -/
@[expose]
def tateGaloisSymbolMod (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    MilnorK2Mod F m →+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m) :=
  MilnorK2Mod.liftSymb
    (kummerCupSymbHom F m hm (MuTensorTwo F m) (muTensorTwoPairing F m) muTensorTwoPairing_smul)
    (fun _ _ hab ↦ kummerCupSymb_eq_zero_of_add_eq_one F m hm (MuTensorTwo F m)
      (muTensorTwoPairing F m) muTensorTwoPairing_smul hab)
    (nsmul_H2_muTensorTwo_eq_zero F m)

/-- On `{a, b}_m`, `tateGaloisSymbolMod F m hm` evaluates to `(a, b)_{F, m}`. -/
@[simp] theorem tateGaloisSymbolMod_milnorSymbMod (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (a b : Fˣ) :
    tateGaloisSymbolMod F m hm (milnorSymbMod F m a b) =
      kummerCupSymb F m hm (MuTensorTwo F m) (muTensorTwoPairing F m) muTensorTwoPairing_smul
        a b := rfl

/-- Pointwise factorization of `tateGaloisSymbol` through `milnorK2ToMod F m`. -/
@[simp] theorem tateGaloisSymbolMod_milnorK2ToMod (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (z : MilnorK2 F) :
    tateGaloisSymbolMod F m hm (milnorK2ToMod F m z) = tateGaloisSymbol F m hm z := rfl

/-- **Factorization of Tate's symbol**: `tateGaloisSymbolMod ∘ milnorK2ToMod = tateGaloisSymbol`. -/
theorem tateGaloisSymbolMod_comp_milnorK2ToMod (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) :
    (tateGaloisSymbolMod F m hm).comp (milnorK2ToMod F m) = tateGaloisSymbol F m hm :=
  MilnorK2.hom_ext.mpr fun _ _ ↦ rfl

/-- Uniqueness of `tateGaloisSymbol` from its values on Milnor symbols `{a, b}`. -/
theorem tateGaloisSymbol_unique {F : Type u} [Field F] {m : ℕ} (hm : IsUnit (m : F))
    (f : MilnorK2 F →+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m))
    (hf : ∀ a b : Fˣ, f (milnorSymb F a b) =
      kummerCupSymb F m hm (MuTensorTwo F m) (muTensorTwoPairing F m) muTensorTwoPairing_smul
        a b) :
    f = tateGaloisSymbol F m hm :=
  MilnorK2.hom_ext.mpr fun a b ↦ by rw [hf a b, tateGaloisSymbol_milnorSymb]

/-- **Uniqueness of `tateGaloisSymbolMod`**: `h_{F, m}` is the unique additive homomorphism out of
`MilnorK2Mod F m` sending every mod-$m$ symbol `{a, b}_m` to `(a, b)_{F, m}`. -/
theorem tateGaloisSymbolMod_unique {F : Type u} [Field F] {m : ℕ} (hm : IsUnit (m : F))
    (f : MilnorK2Mod F m →+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m))
    (hf : ∀ a b : Fˣ, f (milnorSymbMod F m a b) =
      kummerCupSymb F m hm (MuTensorTwo F m) (muTensorTwoPairing F m) muTensorTwoPairing_smul
        a b) :
    f = tateGaloisSymbolMod F m hm :=
  MilnorK2Mod.hom_ext.mpr fun a b ↦ by rw [hf a b, tateGaloisSymbolMod_milnorSymbMod]

/-- **`ZMod m`-linear upgrade of Tate's mod-$m$ Galois symbol**
$h_{F, m} : K_2(F)/m \to_{\mathbb{Z}/m\mathbb{Z}} H^2(G_F, \mu_m^{\otimes 2})$. -/
@[expose]
def tateGaloisSymbolModLinear (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    MilnorK2Mod F m →ₗ[ZMod m]
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m) :=
  (tateGaloisSymbolMod F m hm).toZModLinearMap m

@[simp] theorem tateGaloisSymbolModLinear_apply (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (x : MilnorK2Mod F m) :
    tateGaloisSymbolModLinear F m hm x = tateGaloisSymbolMod F m hm x := rfl

/-- Evaluation of `tateGaloisSymbolModLinear` on `milnorSymbMod F m a b`. -/
theorem tateGaloisSymbolModLinear_milnorSymbMod (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (a b : Fˣ) :
    tateGaloisSymbolModLinear F m hm (milnorSymbMod F m a b) =
      kummerCupSymb F m hm (MuTensorTwo F m) (muTensorTwoPairing F m) muTensorTwoPairing_smul
        a b := rfl

/-- **Tate's $\ell^n$-level continuous Galois symbol**
$h_{F, \ell^n} : K_2(F)/\ell^n \to H^2_{\mathrm{cont}}(G_F, \mu_{\ell^n}^{\otimes 2})$ for any
exponent base $\ell$ invertible in $F$ and level $n \in \mathbb{N}$ (Tate 1976, §2.2). -/
@[expose]
def tateGaloisSymbolPrimePow (F : Type u) [Field F] (ℓ n : ℕ) (hℓ : IsUnit (ℓ : F)) :
    MilnorK2Mod F (ℓ ^ n) →+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F (ℓ ^ n)) :=
  tateGaloisSymbolMod F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n)

/-- **`ZMod (ℓ ^ n)`-linear presentation of `tateGaloisSymbolPrimePow`**. -/
@[expose]
def tateGaloisSymbolPrimePowLinear (F : Type u) [Field F] (ℓ n : ℕ) (hℓ : IsUnit (ℓ : F)) :
    MilnorK2Mod F (ℓ ^ n) →ₗ[ZMod (ℓ ^ n)]
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F (ℓ ^ n)) :=
  tateGaloisSymbolModLinear F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n)

@[simp] theorem tateGaloisSymbolPrimePow_milnorK2ToMod (F : Type u) [Field F] (ℓ n : ℕ)
    (hℓ : IsUnit (ℓ : F)) (z : MilnorK2 F) :
    tateGaloisSymbolPrimePow F ℓ n hℓ (milnorK2ToMod F (ℓ ^ n) z) =
      tateGaloisSymbol F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n) z := rfl

@[simp] theorem tateGaloisSymbolPrimePow_milnorSymbMod (F : Type u) [Field F] (ℓ n : ℕ)
    (hℓ : IsUnit (ℓ : F)) (a b : Fˣ) :
    tateGaloisSymbolPrimePow F ℓ n hℓ (milnorSymbMod F (ℓ ^ n) a b) =
      kummerCupSymb F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n) (MuTensorTwo F (ℓ ^ n))
        (muTensorTwoPairing F (ℓ ^ n)) muTensorTwoPairing_smul a b := rfl

/-- At level `n = 0` (`ℓ ^ 0 = 1`), `tateGaloisSymbolPrimePow F ℓ 0 hℓ` vanishes identically. -/
theorem tateGaloisSymbolPrimePow_zero (F : Type u) [Field F] (ℓ : ℕ) (hℓ : IsUnit (ℓ : F))
    (x : MilnorK2Mod F (ℓ ^ 0)) : tateGaloisSymbolPrimePow F ℓ 0 hℓ x = 0 := by
  have h1 : (1 : ℕ) • tateGaloisSymbolPrimePow F ℓ 0 hℓ x = 0 := by
    simpa only [pow_zero] using
      nsmul_H2_muTensorTwo_eq_zero F (ℓ ^ 0) (tateGaloisSymbolPrimePow F ℓ 0 hℓ x)
  rwa [one_nsmul] at h1

/-- **Norm-symbol annihilation on the right**: if `a ∈ Fˣ` becomes an `m`-th power `β ^ m = a` in a
finite separable extension `L/F` (`σ : L →ₐ[F] Fˢ`), then `tateGaloisSymbol F m hm` annihilates
`{a, N_{L/F}(c)}` for every `c ∈ Lˣ`. -/
theorem tateGaloisSymbol_normUnits_eq_zero {F : Type u} [Field F] (m : ℕ) (hm : IsUnit (m : F))
    {L : Type w} [Field L] [Algebra F L] [FiniteDimensional F L]
    (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ m = Units.map (algebraMap F L).toMonoidHom a) (c : Lˣ) :
    tateGaloisSymbol F m hm (milnorSymb F a (TauCeti.Algebra.normUnits F c)) = 0 := by
  rw [tateGaloisSymbol_milnorSymb]
  exact kummerCupSymb_normUnits_eq_zero F m hm (MuTensorTwo F m) (muTensorTwoPairing F m)
    muTensorTwoPairing_smul σ hβ c

/-- **Norm-symbol annihilation on the left** for `tateGaloisSymbol`. -/
theorem tateGaloisSymbol_normUnits_left_eq_zero {F : Type u} [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) {L : Type w} [Field L] [Algebra F L] [FiniteDimensional F L]
    (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ m = Units.map (algebraMap F L).toMonoidHom a) (c : Lˣ) :
    tateGaloisSymbol F m hm (milnorSymb F (TauCeti.Algebra.normUnits F c) a) = 0 := by
  rw [milnorSymb_swap, map_neg, tateGaloisSymbol_normUnits_eq_zero m hm σ hβ c, neg_zero]

/-- **Norm-symbol annihilation in `MilnorK2Mod F m`**: `h_{F, m}({a, N_{L/F}(c)}_m) = 0` whenever
`a` becomes an `m`-th power in `L/F`. -/
theorem tateGaloisSymbolMod_normUnits_eq_zero {F : Type u} [Field F] (m : ℕ) (hm : IsUnit (m : F))
    {L : Type w} [Field L] [Algebra F L] [FiniteDimensional F L]
    (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ m = Units.map (algebraMap F L).toMonoidHom a) (c : Lˣ) :
    tateGaloisSymbolMod F m hm (milnorSymbMod F m a (TauCeti.Algebra.normUnits F c)) = 0 := by
  rw [← milnorK2ToMod_milnorSymb, tateGaloisSymbolMod_milnorK2ToMod]
  exact tateGaloisSymbol_normUnits_eq_zero m hm σ hβ c

/-- At odd exponents `m`, `tateGaloisSymbol F m hm` annihilates every diagonal symbol `{a, a}`. -/
theorem tateGaloisSymbol_self_eq_zero_of_odd {F : Type u} [Field F] {m : ℕ} (hm : IsUnit (m : F))
    (hodd : Odd m) (a : Fˣ) : tateGaloisSymbol F m hm (milnorSymb F a a) = 0 := by
  rw [tateGaloisSymbol_milnorSymb]
  exact kummerCupSymb_self_eq_zero_of_odd F m hm (MuTensorTwo F m) (muTensorTwoPairing F m)
    muTensorTwoPairing_smul hodd a

/-- At odd exponents `m`, `tateGaloisSymbolMod F m hm` annihilates every diagonal `{a, a}_m`. -/
theorem tateGaloisSymbolMod_self_eq_zero_of_odd {F : Type u} [Field F] {m : ℕ}
    (hm : IsUnit (m : F)) (hodd : Odd m) (a : Fˣ) :
    tateGaloisSymbolMod F m hm (milnorSymbMod F m a a) = 0 := by
  rw [← milnorK2ToMod_milnorSymb, tateGaloisSymbolMod_milnorK2ToMod]
  exact tateGaloisSymbol_self_eq_zero_of_odd hm hodd a

end IntegralAndModSymbol

/-! ### 2. Divisibility & $\ell$-Power Tower Coherence + $\ell$-Adic Tate Chern Character -/

section TowerCoherenceAndPadicChern
/-- If `d ∣ m` in `ℕ` and `(m : F)` is a unit in `F`, then `(d : F)` is also a unit in `F`. -/
theorem isUnit_of_dvd_natCast {F : Type u} [Field F] {d m : ℕ} (h : d ∣ m) (hm : IsUnit (m : F)) :
    IsUnit (d : F) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hm

private theorem cgs_kummerCupSymb_eq_towerLevel (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F))
    (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]
    (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ (g • x) (g • y) = g • μ x y) (a b : Fˣ) :
    kummerCupSymb F m hm P μ hμ a b =
      kummerCupTowerLevelHom F m hm P μ hμ (Additive.ofMul a) (Additive.ofMul b) := by
  rw [kummerCupSymb_eq_explicitCup11, kummerCupTowerLevelHom_apply, toMul_ofMul, toMul_ofMul]

/-- **Divisibility coherence on `MilnorK2 F`**: for `h : d ∣ m` with `IsUnit (m : F)`, pushing
`tateGaloisSymbol F m hm z` along `muTensorTwoTransitionHom F h` recovers
`tateGaloisSymbol F d hd z`. -/
theorem explicitCoeff2_tateGaloisSymbol_of_dvd (F : Type u) [Field F] {d m : ℕ} (h : d ∣ m)
    (hm : IsUnit (m : F)) (hd : IsUnit (d : F)) (z : MilnorK2 F) :
    TauCeti.ContCohomology.explicitCoeff2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m)
        (muTensorTwoTransitionHom F h) continuous_of_discreteTopology
        (tateGaloisSymbol F m hm z) =
      tateGaloisSymbol F d hd z := by
  have hhd : hd = isUnit_of_dvd_natCast h hm := Subsingleton.elim _ _
  subst hhd
  let lhsHom :=
    (TauCeti.ContCohomology.explicitCoeff2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m)
      (muTensorTwoTransitionHom F h) continuous_of_discreteTopology).comp
      (tateGaloisSymbol F m hm)
  change lhsHom z = tateGaloisSymbol F d (isUnit_of_dvd_natCast h hm) z
  refine DFunLike.congr_fun (MilnorK2.hom_ext.mpr fun a b ↦ ?_) z
  change TauCeti.ContCohomology.explicitCoeff2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m)
      (muTensorTwoTransitionHom F h) continuous_of_discreteTopology
      (tateGaloisSymbol F m hm (milnorSymb F a b)) =
    tateGaloisSymbol F d (isUnit_of_dvd_natCast h hm) (milnorSymb F a b)
  rw [tateGaloisSymbol_milnorSymb, tateGaloisSymbol_milnorSymb, cgs_kummerCupSymb_eq_towerLevel,
    cgs_kummerCupSymb_eq_towerLevel]
  exact explicitCoeff2_kummerCupTowerLevelHom_of_dvd h hm (MuTensorTwo F m) (MuTensorTwo F d)
    (muTensorTwoPairing F m) muTensorTwoPairing_smul
    (muTensorTwoPairing F d) muTensorTwoPairing_smul
    (muTensorTwoTransitionHom F h) (muTensorTwoTransition_pairing F h)
    (Additive.ofMul a) (Additive.ofMul b)

/-- **Exact inverse-system commutativity of `tateGaloisSymbolMod` for `d ∣ m`** (Tate 1976, §2.2):
the transition map `muTensorTwoTransitionHom F h` on $H^2(G_F, \mu_m^{\otimes 2})$ intertwines
$h_{F, m}$ and $h_{F, d}$ with `milnorK2ModTransition F h : K_2(F)/m → K_2(F)/d`. -/
theorem explicitCoeff2_tateGaloisSymbolMod_of_dvd (F : Type u) [Field F] {d m : ℕ} (h : d ∣ m)
    (hm : IsUnit (m : F)) (hd : IsUnit (d : F))
    (x : MilnorK2Mod F m) :
    TauCeti.ContCohomology.explicitCoeff2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m)
        (muTensorTwoTransitionHom F h) continuous_of_discreteTopology
        (tateGaloisSymbolMod F m hm x) =
      tateGaloisSymbolMod F d hd (milnorK2ModTransition F h x) := by
  obtain ⟨z, rfl⟩ := milnorK2ToMod_surjective F m x
  rw [tateGaloisSymbolMod_milnorK2ToMod, milnorK2ModTransition_milnorK2ToMod,
    tateGaloisSymbolMod_milnorK2ToMod]
  exact explicitCoeff2_tateGaloisSymbol_of_dvd F h hm hd z

/-- Bundled `G_F`-equivariant single-step transition
$\mu_{\ell^{n+1}}^{\otimes 2} \to \mu_{\ell^n}^{\otimes 2}$ in the $\ell$-power tower. -/
@[expose]
def muTensorTwoPrimePowStepHom (F : Type u) [Field F] (ℓ n : ℕ) :
    MuTensorTwo F (ℓ ^ (n + 1)) →+[TauCeti.AbsoluteGaloisGroup F] MuTensorTwo F (ℓ ^ n) :=
  muTensorTwoTransitionHom F (Nat.pow_dvd_pow ℓ n.le_succ)

@[simp] theorem muTensorTwoPrimePowStepHom_apply (F : Type u) [Field F] (ℓ n : ℕ)
    (z : MuTensorTwo F (ℓ ^ (n + 1))) :
    muTensorTwoPrimePowStepHom F ℓ n z = muTensorTwoPrimePowTransition F ℓ n.le_succ z := rfl

/-- **Single-step coherence of `tateGaloisSymbolPrimePow`** from level `n + 1` to level `n`. -/
theorem explicitCoeff2_tateGaloisSymbolPrimePow_succ (F : Type u) [Field F] (ℓ n : ℕ)
    (hℓ : IsUnit (ℓ : F)) (x : MilnorK2Mod F (ℓ ^ (n + 1))) :
    TauCeti.ContCohomology.explicitCoeff2 (TauCeti.AbsoluteGaloisGroup F)
        (MuTensorTwo F (ℓ ^ (n + 1))) (muTensorTwoPrimePowStepHom F ℓ n)
        continuous_of_discreteTopology (tateGaloisSymbolPrimePow F ℓ (n + 1) hℓ x) =
      tateGaloisSymbolPrimePow F ℓ n hℓ
        (milnorK2ModTransition F (Nat.pow_dvd_pow ℓ n.le_succ) x) :=
  explicitCoeff2_tateGaloisSymbolMod_of_dvd F (Nat.pow_dvd_pow ℓ n.le_succ)
    (isUnit_natCast_pow_of_isUnit hℓ (n + 1)) (isUnit_natCast_pow_of_isUnit hℓ n) x

/-- **The $\ell$-adic continuous cohomology tower**
$\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{\ell^n}^{\otimes 2})$ built on `MuTensorTwo F (ℓ ^ n)`
along `muTensorTwoPrimePowStepHom F ℓ n`, carrying a $\mathbb{Z}_\ell$-module structure when
`[Fact (Nat.Prime ℓ)]`. -/
abbrev MuTensorTwoH2Tower (F : Type u) [Field F] (ℓ : ℕ) : Type u :=
  ProjectiveH2Tower (TauCeti.AbsoluteGaloisGroup F) ℓ (fun n ↦ MuTensorTwo F (ℓ ^ n))
    (fun n ↦ muTensorTwoPrimePowStepHom F ℓ n)

/-- **Tate's integral $\ell$-adic Chern character**
$K_2(F) \to \varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{\ell^n}^{\otimes 2})$ assembling the
level-$n$ Galois symbols `tateGaloisSymbol F (ℓ ^ n) ... z` across all $n \in \mathbb{N}$
(Tate 1976, §2.2, and Soulé 1979, §II.1). -/
@[expose]
def padicTateChernHom (F : Type u) [Field F] (ℓ : ℕ) (hℓ : IsUnit (ℓ : F)) :
    MilnorK2 F →+ MuTensorTwoH2Tower F ℓ where
  toFun z :=
    ⟨fun n ↦ tateGaloisSymbol F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n) z,
      fun n ↦ explicitCoeff2_tateGaloisSymbol_of_dvd F (Nat.pow_dvd_pow ℓ n.le_succ)
        (isUnit_natCast_pow_of_isUnit hℓ (n + 1)) (isUnit_natCast_pow_of_isUnit hℓ n) z⟩
  map_zero' := ProjectiveH2Tower.ext_eval fun n ↦
    map_zero (tateGaloisSymbol F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n))
  map_add' y z := ProjectiveH2Tower.ext_eval fun n ↦
    map_add (tateGaloisSymbol F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n)) y z

/-- Level-`n` evaluation of `padicTateChernHom` recovers `tateGaloisSymbol` at `ℓ ^ n`. -/
theorem eval_padicTateChernHom_eq_tateGaloisSymbol (F : Type u) [Field F] (ℓ : ℕ)
    (hℓ : IsUnit (ℓ : F)) (n : ℕ) (z : MilnorK2 F) :
    ProjectiveH2Tower.eval n (padicTateChernHom F ℓ hℓ z) =
      tateGaloisSymbol F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n) z := rfl

/-- **Level-$n$ evaluation of `padicTateChernHom`**: projecting to level $n$ equals
`tateGaloisSymbolPrimePow F ℓ n hℓ (milnorK2ToMod F (ℓ ^ n) z)`. -/
@[simp] theorem eval_padicTateChernHom (F : Type u) [Field F] (ℓ : ℕ) (hℓ : IsUnit (ℓ : F))
    (n : ℕ) (z : MilnorK2 F) :
    ProjectiveH2Tower.eval n (padicTateChernHom F ℓ hℓ z) =
      tateGaloisSymbolPrimePow F ℓ n hℓ (milnorK2ToMod F (ℓ ^ n) z) := rfl

/-- Level-$n$ evaluation of `padicTateChernHom` on a Milnor symbol `{a, b}`. -/
@[simp] theorem eval_padicTateChernHom_milnorSymb (F : Type u) [Field F] (ℓ : ℕ)
    (hℓ : IsUnit (ℓ : F)) (n : ℕ) (a b : Fˣ) :
    ProjectiveH2Tower.eval n (padicTateChernHom F ℓ hℓ (milnorSymb F a b)) =
      kummerCupSymb F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n) (MuTensorTwo F (ℓ ^ n))
        (muTensorTwoPairing F (ℓ ^ n)) muTensorTwoPairing_smul a b := rfl

/-- Uniqueness of `padicTateChernHom` from its level-$n$ projections on Milnor symbols. -/
theorem padicTateChernHom_unique {F : Type u} [Field F] {ℓ : ℕ} (hℓ : IsUnit (ℓ : F))
    (f : MilnorK2 F →+ MuTensorTwoH2Tower F ℓ)
    (hf : ∀ (n : ℕ) (a b : Fˣ),
      ProjectiveH2Tower.eval n (f (milnorSymb F a b)) =
        tateGaloisSymbolPrimePow F ℓ n hℓ (milnorSymbMod F (ℓ ^ n) a b)) :
    f = padicTateChernHom F ℓ hℓ :=
  MilnorK2.hom_ext.mpr fun a b ↦ ProjectiveH2Tower.ext_eval fun n ↦ by
    rw [hf n a b, eval_padicTateChernHom, milnorK2ToMod_milnorSymb]

/-- Right $\mathbb{Z}_\ell$-scalar action on `MilnorK2 F ⊗[ℤ] ℤ_[ℓ]`, transported along
`TensorProduct.comm ℤ (MilnorK2 F) ℤ_[ℓ]` so `a • (z ⊗ₜ c) = z ⊗ₜ (a * c)`. -/
scoped instance instSMulPadicIntTensorMilnorK2 (F : Type u) [Field F] (ℓ : ℕ)
    [Fact (Nat.Prime ℓ)] : SMul ℤ_[ℓ] (TensorProduct ℤ (MilnorK2 F) ℤ_[ℓ]) where
  smul a x :=
    (TensorProduct.comm ℤ (MilnorK2 F) ℤ_[ℓ]).symm
      (a • TensorProduct.comm ℤ (MilnorK2 F) ℤ_[ℓ] x)

/-- Scoped right $\mathbb{Z}_\ell$-module structure on `MilnorK2 F ⊗[ℤ] ℤ_[ℓ]`. -/
scoped instance instModulePadicIntTensorMilnorK2 (F : Type u) [Field F] (ℓ : ℕ)
    [Fact (Nat.Prime ℓ)] : Module ℤ_[ℓ] (TensorProduct ℤ (MilnorK2 F) ℤ_[ℓ]) :=
  Function.Injective.module ℤ_[ℓ] (TensorProduct.comm ℤ (MilnorK2 F) ℤ_[ℓ]).toAddMonoidHom
    (TensorProduct.comm ℤ (MilnorK2 F) ℤ_[ℓ]).injective fun a x ↦ by
      change TensorProduct.comm ℤ (MilnorK2 F) ℤ_[ℓ]
        ((TensorProduct.comm ℤ (MilnorK2 F) ℤ_[ℓ]).symm
          (a • TensorProduct.comm ℤ (MilnorK2 F) ℤ_[ℓ] x)) = _
      exact (TensorProduct.comm ℤ (MilnorK2 F) ℤ_[ℓ]).apply_symm_apply _

/-- Explicit right $\mathbb{Z}_\ell$-scalar action on pure tensors in `MilnorK2 F ⊗[ℤ] ℤ_[ℓ]`:
`a • (z ⊗ₜ[ℤ] c) = z ⊗ₜ[ℤ] (a * c)`. -/
@[simp] theorem padicInt_smul_tmul_milnorK2 (F : Type u) [Field F] (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (a c : ℤ_[ℓ]) (z : MilnorK2 F) : a • (z ⊗ₜ[ℤ] c) = z ⊗ₜ[ℤ] (a * c) := by
  change (TensorProduct.comm ℤ (MilnorK2 F) ℤ_[ℓ]).symm
    (a • TensorProduct.comm ℤ (MilnorK2 F) ℤ_[ℓ] (z ⊗ₜ[ℤ] c)) = z ⊗ₜ[ℤ] (a * c)
  rw [TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul,
    TensorProduct.comm_symm_tmul]

/-- **Tate's $\mathbb{Z}_\ell$-linear $\ell$-adic Chern character**
$h_{F, \ell^\infty} : K_2(F) \otimes_{\mathbb{Z}} \mathbb{Z}_\ell \to_{\mathbb{Z}_\ell}
\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{\ell^n}^{\otimes 2})$ sending $z \otimes c \mapsto
c \cdot h_{F, \ell^\infty}(z)$ (Tate 1976, §2.2, and Soulé 1979, §II.1). -/
@[expose]
def padicTateChernLinear (F : Type u) [Field F] (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (hℓ : IsUnit (ℓ : F)) :
    TensorProduct ℤ (MilnorK2 F) ℤ_[ℓ] →ₗ[ℤ_[ℓ]] MuTensorTwoH2Tower F ℓ :=
  let bil : MilnorK2 F →ₗ[ℤ] ℤ_[ℓ] →ₗ[ℤ] MuTensorTwoH2Tower F ℓ :=
    { toFun := fun z ↦
        { toFun := fun c ↦ c • padicTateChernHom F ℓ hℓ z
          map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ _
          map_smul' := fun r c ↦ by
            rw [RingHom.id_apply, zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul] }
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun c ↦ by
        change c • padicTateChernHom F ℓ hℓ (z₁ + z₂) =
          c • padicTateChernHom F ℓ hℓ z₁ + c • padicTateChernHom F ℓ hℓ z₂
        rw [map_add, smul_add]
      map_smul' := fun r z ↦ LinearMap.ext fun c ↦ by
        change c • padicTateChernHom F ℓ hℓ (r • z) = r • (c • padicTateChernHom F ℓ hℓ z)
        rw [map_zsmul, smul_comm] }
  { toFun := TensorProduct.lift bil
    map_add' := map_add (TensorProduct.lift bil)
    map_smul' := fun a t ↦ by
      refine TensorProduct.inductionOn (motive := fun w ↦
          TensorProduct.lift bil (a • w) = a • TensorProduct.lift bil w) t ?_
        fun x y hx hy ↦ by rw [smul_add, map_add, map_add, smul_add, hx, hy]
      intro z c
      rw [padicInt_smul_tmul_milnorK2, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact mul_smul a c (padicTateChernHom F ℓ hℓ z) }

/-- On `z ⊗ₜ[ℤ] c`, `padicTateChernLinear` evaluates to `c • padicTateChernHom F ℓ hℓ z`. -/
@[simp] theorem padicTateChernLinear_tmul (F : Type u) [Field F] (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (hℓ : IsUnit (ℓ : F)) (z : MilnorK2 F) (c : ℤ_[ℓ]) :
    padicTateChernLinear F ℓ hℓ (z ⊗ₜ[ℤ] c) = c • padicTateChernHom F ℓ hℓ z := rfl

/-- Level-`n` evaluation of `padicTateChernLinear` on `z ⊗ₜ[ℤ] c`. -/
theorem eval_padicTateChernLinear_tmul (F : Type u) [Field F] (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (hℓ : IsUnit (ℓ : F)) (n : ℕ) (z : MilnorK2 F) (c : ℤ_[ℓ]) :
    ProjectiveH2Tower.eval n (padicTateChernLinear F ℓ hℓ (z ⊗ₜ[ℤ] c)) =
      (PadicInt.toZModPow n c).val •
        tateGaloisSymbolPrimePow F ℓ n hℓ (milnorK2ToMod F (ℓ ^ n) z) := by
  rw [padicTateChernLinear_tmul, ProjectiveH2Tower.eval_smul, eval_padicTateChernHom]

/-- Uniqueness of `padicTateChernLinear` from its values on `z ⊗ₜ[ℤ] 1`. -/
theorem padicTateChernLinear_unique {F : Type u} [Field F] {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hℓ : IsUnit (ℓ : F))
    (L : TensorProduct ℤ (MilnorK2 F) ℤ_[ℓ] →ₗ[ℤ_[ℓ]] MuTensorTwoH2Tower F ℓ)
    (hL : ∀ z : MilnorK2 F, L (z ⊗ₜ[ℤ] (1 : ℤ_[ℓ])) = padicTateChernHom F ℓ hℓ z) :
    L = padicTateChernLinear F ℓ hℓ := by
  refine LinearMap.ext fun t ↦ TensorProduct.inductionOn (motive := fun w ↦
    L w = padicTateChernLinear F ℓ hℓ w) t ?_ fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]
  intro z c
  have hzc : z ⊗ₜ[ℤ] c = c • (z ⊗ₜ[ℤ] (1 : ℤ_[ℓ])) := by
    rw [padicInt_smul_tmul_milnorK2, mul_one]
  rw [hzc, L.map_smul, (padicTateChernLinear F ℓ hℓ).map_smul, hL z, padicTateChernLinear_tmul,
    one_smul]

end TowerCoherenceAndPadicChern

/-! ### 3. Primitive-Root Brauer Untwisting and Hilbert-90 Kernel Conservation -/

section BrauerUntwisting

local instance instCgsLocallyCompactAbsoluteGaloisGroup (F : Type u) [Field F] :
    LocallyCompactSpace (TauCeti.AbsoluteGaloisGroup F) :=
  have _hr1 : R1Space (TauCeti.AbsoluteGaloisGroup F) := @T2Space.r1Space _ _ krullTopology_t2
  have _hwlc : WeaklyLocallyCompactSpace (TauCeti.AbsoluteGaloisGroup F) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- Any natural number `m` invertible in a field `F` satisfies `NeZero m`. -/
theorem neZero_of_isUnit_natCast {F : Type u} [Field F] {m : ℕ} (hm : IsUnit (m : F)) :
    NeZero m := by
  have _hneF : NeZero (m : F) := ⟨hm.ne_zero⟩
  exact NeZero.of_neZero_natCast F

/-- **Cohomological untwisting isomorphism**
$H^2(G_F, \mu_m^{\otimes 2}) \xrightarrow{\sim} H^2(G_F, \mu_m)$ associated to a primitive $m$-th
root of unity $\zeta \in F^{\mathrm{sep}}$ fixed by $G_F$ (Tate 1976, §2.3). -/
@[expose]
def muTensorTwoZetaH2EquivOfFixed (F : Type u) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m)
    (hfix : ∀ g : TauCeti.AbsoluteGaloisGroup F,
      g • muTensorTwoZetaCoeff F m hζ = muTensorTwoZetaCoeff F m hζ) :
    TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m) ≃+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
  TauCeti.ContCohomology.explicitCoeff2Equiv (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m)
    (muTensorTwoZetaEquiv F m hζ) continuous_of_discreteTopology continuous_of_discreteTopology
    (muTensorTwoZetaEquiv_smul_of_zeta_fixed hζ hfix)

/-- **Cohomological untwisting isomorphism**
$H^2(G_F, \mu_m^{\otimes 2}) \xrightarrow{\sim} H^2(G_F, \mu_m)$ induced by a primitive $m$-th root
of unity $\zeta_0 \in F$. -/
@[expose]
def muTensorTwoZetaH2Equiv (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m) :
    TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m) ≃+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
  let _hne : NeZero m := neZero_of_isUnit_natCast hm
  muTensorTwoZetaH2EquivOfFixed F m
    (hζ₀.map_of_injective (algebraMap F (SeparableClosure F)).injective)
    (fun g ↦ TauCeti.smul_kummerCoeff_eq_self hζ₀ g _)

/-- **Tate's untwisted Kummer Galois symbol**
$K_2(F)/m \to H^2_{\mathrm{cont}}(G_F, \mu_m)$ when $F$ contains a primitive $m$-th root of unity
$\zeta_0 \in F$, obtained by composing `tateGaloisSymbolMod F m hm` with `muTensorTwoZetaH2Equiv`
(Tate 1976, §2.3). -/
@[expose]
def tateUntwistedKummerSymbolMod (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m) :
    MilnorK2Mod F m →+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
  (muTensorTwoZetaH2Equiv F m hm hζ₀).toAddMonoidHom.comp (tateGaloisSymbolMod F m hm)

@[simp] theorem tateUntwistedKummerSymbolMod_apply (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m) (x : MilnorK2Mod F m) :
    tateUntwistedKummerSymbolMod F m hm hζ₀ x =
      muTensorTwoZetaH2Equiv F m hm hζ₀ (tateGaloisSymbolMod F m hm x) := rfl

/-- Kernel agreement between `tateUntwistedKummerSymbolMod` and `tateGaloisSymbolMod`. -/
theorem tateUntwistedKummerSymbolMod_eq_zero_iff (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m) (x : MilnorK2Mod F m) :
    tateUntwistedKummerSymbolMod F m hm hζ₀ x = 0 ↔ tateGaloisSymbolMod F m hm x = 0 :=
  (muTensorTwoZetaH2Equiv F m hm hζ₀).map_eq_zero_iff

/-- Explicit Kummer-to-Brauer embedding `H²(G_F, μ_m) →+ Additive (BrauerGroup F)` induced by
`TauCeti.h2KummerToUnits F m` and `(TauCeti.brauerCohomologyEquiv F).symm`. -/
@[expose]
def kummerH2ToBrauerHom (F : Type u) [Field F] (m : ℕ) :
    TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) →+
      Additive (BrauerGroup.{u, u} F) :=
  (TauCeti.brauerCohomologyEquiv F).symm.toAddMonoidHom.comp
    ((TauCeti.h2KummerToUnits F m).hom.toAddMonoidHom.comp
      (TauCeti.ContCohomology.explicitH2AddEquivContinuousCohomology
        (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)).toAddMonoidHom)

/-- `kummerH2ToBrauerHom F m` is injective whenever `m` is invertible in `F` (by Hilbert 90). -/
theorem kummerH2ToBrauerHom_injective (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    Function.Injective (kummerH2ToBrauerHom F m) :=
  (TauCeti.brauerCohomologyEquiv F).symm.injective.comp
    ((TauCeti.h2KummerToUnits_injective hm).comp
      (TauCeti.ContCohomology.explicitH2AddEquivContinuousCohomology
        (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)).injective)

/-- Every image of `kummerH2ToBrauerHom F m` when `IsUnit (m : F)` lies in the `m`-torsion of
`Additive (BrauerGroup F)` (`m • b = 0`), by `TauCeti.h2KummerToUnits_range`. -/
theorem nsmul_kummerH2ToBrauerHom_eq_zero (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (c : TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) :
    m • kummerH2ToBrauerHom F m c = 0 := by
  let y := TauCeti.ContCohomology.explicitH2AddEquivContinuousCohomology
    (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) c
  have htor : m • (TauCeti.h2KummerToUnits F m).hom y = 0 :=
    (TauCeti.h2KummerToUnits_range hm ((TauCeti.h2KummerToUnits F m).hom y)).mp ⟨y, rfl⟩
  have hdef : kummerH2ToBrauerHom F m c =
      (TauCeti.brauerCohomologyEquiv F).symm ((TauCeti.h2KummerToUnits F m).hom y) := rfl
  rw [hdef, ← map_nsmul, htor, map_zero]

/-- **Tate's untwisted Brauer Galois symbol**
$K_2(F)/m \to \mathrm{Br}(F)$ (written additively in `Additive (BrauerGroup F)`) when $F$ contains
a primitive $m$-th root of unity $\zeta_0 \in F$, constructed by composing
`tateUntwistedKummerSymbolMod` with `TauCeti.h2KummerToUnits` and `TauCeti.brauerCohomologyEquiv`
(Tate 1976, §2.3). -/
@[expose]
def tateUntwistedBrauerSymbolMod (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m) :
    MilnorK2Mod F m →+ Additive (BrauerGroup.{u, u} F) :=
  (kummerH2ToBrauerHom F m).comp (tateUntwistedKummerSymbolMod F m hm hζ₀)

@[simp] theorem tateUntwistedBrauerSymbolMod_apply (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m) (x : MilnorK2Mod F m) :
    tateUntwistedBrauerSymbolMod F m hm hζ₀ x =
      kummerH2ToBrauerHom F m (tateUntwistedKummerSymbolMod F m hm hζ₀ x) := rfl

/-- **`m`-torsion image in `Br(F)`**: `tateUntwistedBrauerSymbolMod` lands inside the $m$-torsion
subgroup `m • b = 0` of `Additive (BrauerGroup F)`. -/
theorem nsmul_tateUntwistedBrauerSymbolMod_eq_zero (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m) (x : MilnorK2Mod F m) :
    m • tateUntwistedBrauerSymbolMod F m hm hζ₀ x = 0 :=
  nsmul_kummerH2ToBrauerHom_eq_zero F m hm (tateUntwistedKummerSymbolMod F m hm hζ₀ x)

/-- Multiplicative Brauer $m$-torsion form: `(tateUntwistedBrauerSymbolMod F m hm hζ₀ x).toMul ^ m`
is the trivial Brauer class `1` in `BrauerGroup F`. -/
theorem toMul_tateUntwistedBrauerSymbolMod_pow (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m) (x : MilnorK2Mod F m) :
    (tateUntwistedBrauerSymbolMod F m hm hζ₀ x).toMul ^ m = 1 := by
  rw [← toMul_nsmul, nsmul_tateUntwistedBrauerSymbolMod_eq_zero, toMul_zero]

/-- **Hilbert-90 kernel conservation**: `tateUntwistedBrauerSymbolMod` vanishes on `x` if and only
if Tate's twisted Galois symbol `tateGaloisSymbolMod` vanishes on `x`. -/
theorem tateUntwistedBrauerSymbolMod_eq_zero_iff (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m) (x : MilnorK2Mod F m) :
    tateUntwistedBrauerSymbolMod F m hm hζ₀ x = 0 ↔ tateGaloisSymbolMod F m hm x = 0 := by
  rw [tateUntwistedBrauerSymbolMod_apply,
    map_eq_zero_iff (kummerH2ToBrauerHom F m) (kummerH2ToBrauerHom_injective F m hm),
    tateUntwistedKummerSymbolMod_eq_zero_iff]

/-- Injectivity equivalence between `tateUntwistedBrauerSymbolMod` and `tateGaloisSymbolMod`. -/
theorem tateUntwistedBrauerSymbolMod_injective_iff (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m) :
    Function.Injective (tateUntwistedBrauerSymbolMod F m hm hζ₀) ↔
      Function.Injective (tateGaloisSymbolMod F m hm) := by
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  exact forall_congr' fun x ↦ by rw [tateUntwistedBrauerSymbolMod_eq_zero_iff]

end BrauerUntwisting

/-! ### 4. Base-Change Restriction Compatibility and Tate's Corestriction Projection Formula -/

section FunctorialityAndProjectionFormula
/-- Tensor-square functoriality `MuTensorTwo F m →+ MuTensorTwo E m` induced on both factors by an
additive Kummer coefficient map `f : KummerCoeff F m →+ KummerCoeff E m`. -/
@[expose]
def muTensorTwoMapFromKummer {F : Type u} [Field F] {E : Type v} [Field E] (m : ℕ)
    (f : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff E m) :
    MuTensorTwo F m →+ MuTensorTwo E m :=
  (muTensorTwoLift
    (LinearMap.mk₂ (ZMod m) (fun x y ↦ muTensorTwoPairing E m (f x) (f y))
      (fun x₁ x₂ y ↦ by rw [map_add, map_add, AddMonoidHom.add_apply])
      (fun c x y ↦ by rw [ZMod.map_smul f c x, muTensorTwoPairing_zmod_smul_left])
      (fun x y₁ y₂ ↦ by rw [map_add, map_add])
      (fun c x y ↦ by rw [ZMod.map_smul f c y, muTensorTwoPairing_zmod_smul_right]))
    ).toAddMonoidHom

@[simp] theorem muTensorTwoMapFromKummer_pairing {F : Type u} [Field F] {E : Type v} [Field E]
    (m : ℕ) (f : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff E m)
    (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoMapFromKummer m f (muTensorTwoPairing F m x y) =
      muTensorTwoPairing E m (f x) (f y) := rfl

/-- Coefficient transport `MuTensorTwo F m →+ MuTensorTwo E m` for Galois restriction along an
$F$-embedding `σ : E →ₐ[F] SeparableClosure F`. -/
@[expose]
def muTensorTwoResCoeff (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E] (m : ℕ)
    (σ : E →ₐ[F] SeparableClosure F) : MuTensorTwo F m →+ MuTensorTwo E m :=
  muTensorTwoMapFromKummer m (TauCeti.kummerCoeffMap F m E σ)

@[simp] theorem muTensorTwoResCoeff_pairing (F : Type u) [Field F] (E : Type v) [Field E]
    [Algebra F E] (m : ℕ) (σ : E →ₐ[F] SeparableClosure F) (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoResCoeff F E m σ (muTensorTwoPairing F m x y) =
      muTensorTwoPairing E m (TauCeti.kummerCoeffMap F m E σ x)
        (TauCeti.kummerCoeffMap F m E σ y) := rfl

@[elab_as_elim]
private theorem cgs_muTensor_elim {F : Type*} [Field F] {m : ℕ}
    {motive : MuTensorTwo F m → Prop} (z : MuTensorTwo F m)
    (pairing : ∀ x y : TauCeti.KummerCoeff F m, motive (muTensorTwoPairing F m x y))
    (add : ∀ z₁ z₂ : MuTensorTwo F m, motive z₁ → motive z₂ → motive (z₁ + z₂)) :
    motive z :=
  MuTensorTwo.inductionOn z pairing add

/-- Equivariance of `muTensorTwoResCoeff` along `absoluteGaloisGroupEquivFixingSubgroup F E σ`. -/
theorem muTensorTwoResCoeff_smul (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E]
    (m : ℕ) (σ : E →ₐ[F] SeparableClosure F) (g : TauCeti.AbsoluteGaloisGroup E)
    (z : MuTensorTwo F m) :
    muTensorTwoResCoeff F E m σ
        ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F E σ :
          TauCeti.AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup) g • z) =
      g • muTensorTwoResCoeff F E m σ z := by
  refine cgs_muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by
    rw [smul_add, map_add, map_add, smul_add, hz₁, hz₂]
  let gF : TauCeti.AbsoluteGaloisGroup F :=
    (TauCeti.absoluteGaloisGroupEquivFixingSubgroup F E σ g : TauCeti.AbsoluteGaloisGroup F)
  change muTensorTwoResCoeff F E m σ (gF • muTensorTwoPairing F m x y) = _
  rw [← muTensorTwoPairing_smul, muTensorTwoResCoeff_pairing, muTensorTwoResCoeff_pairing,
    ← muTensorTwoPairing_smul]
  exact congrArg₂ (fun u v ↦ muTensorTwoPairing E m u v)
    (TauCeti.kummerCoeffMap_smul F m E σ g x) (TauCeti.kummerCoeffMap_smul F m E σ g y)

/-- `muTensorTwoResCoeff` commutes with divisibility transitions `muTensorTwoTransition`. -/
theorem muTensorTwoTransition_muTensorTwoResCoeff (F : Type u) [Field F] (E : Type v) [Field E]
    [Algebra F E] {d m : ℕ} (h : d ∣ m) (σ : E →ₐ[F] SeparableClosure F) (z : MuTensorTwo F m) :
    muTensorTwoTransition E h (muTensorTwoResCoeff F E m σ z) =
      muTensorTwoResCoeff F E d σ (muTensorTwoTransition F h z) := by
  refine cgs_muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by
    rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  have hpow : ∀ u : TauCeti.KummerCoeff F m,
      TauCeti.kummerCoeffPow E h (TauCeti.kummerCoeffMap F m E σ u) =
        TauCeti.kummerCoeffMap F d E σ (TauCeti.kummerCoeffPow F h u) := fun u ↦
    Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
      simp [TauCeti.coe_toMul_kummerCoeffPow, ← map_pow]
  rw [muTensorTwoResCoeff_pairing, muTensorTwoTransition_pairing, muTensorTwoTransition_pairing,
    muTensorTwoResCoeff_pairing, hpow x, hpow y]

/-- **Degree-two Galois restriction on `MuTensorTwo`**
$H^2(G_F, \mu_m^{\otimes 2}) \to H^2(G_E, \mu_m^{\otimes 2})$ along `σ : E →ₐ[F] Fˢ`. -/
@[expose]
def muTensorTwoH2Res (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E] (m : ℕ)
    (σ : E →ₐ[F] SeparableClosure F) :
    TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m) →+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup E) (MuTensorTwo E m) :=
  galoisH2Res F E σ (MuTensorTwo F m) (MuTensorTwo E m) (muTensorTwoResCoeff F E m σ)
    (muTensorTwoResCoeff_smul F E m σ)

/-- **Restriction compatibility of `tateGaloisSymbol` on all of `MilnorK2 F`**:
$\mathrm{res}_{E/F}(h_{F, m}(z)) = h_{E, m}(i_*(z))$ for every $z \in K_2(F)$. -/
theorem muTensorTwoH2Res_tateGaloisSymbol (F : Type u) [Field F] (E : Type v) [Field E]
    [Algebra F E] (m : ℕ) (hm : IsUnit (m : F)) (σ : E →ₐ[F] SeparableClosure F)
    (z : MilnorK2 F) :
    muTensorTwoH2Res F E m σ (tateGaloisSymbol F m hm z) =
      tateGaloisSymbol E m (isUnit_natCast_map E hm) (MilnorK2.map (algebraMap F E) z) := by
  let lhs := (muTensorTwoH2Res F E m σ).comp (tateGaloisSymbol F m hm)
  let rhs := (tateGaloisSymbol E m (isUnit_natCast_map E hm)).comp (MilnorK2.map (algebraMap F E))
  change lhs z = rhs z
  refine DFunLike.congr_fun (MilnorK2.hom_ext.mpr fun a b ↦ ?_) z
  change muTensorTwoH2Res F E m σ (tateGaloisSymbol F m hm (milnorSymb F a b)) =
    tateGaloisSymbol E m (isUnit_natCast_map E hm)
      (MilnorK2.map (algebraMap F E) (milnorSymb F a b))
  rw [MilnorK2.map_milnorSymb, tateGaloisSymbol_milnorSymb, tateGaloisSymbol_milnorSymb,
    cgs_kummerCupSymb_eq_towerLevel, cgs_kummerCupSymb_eq_towerLevel]
  exact galoisH2Res_kummerCupTowerLevelHom F E σ (MuTensorTwo F m) (MuTensorTwo E m) hm
    (muTensorTwoPairing F m) muTensorTwoPairing_smul
    (muTensorTwoPairing E m) muTensorTwoPairing_smul
    (muTensorTwoResCoeff F E m σ) (muTensorTwoResCoeff_smul F E m σ)
    (muTensorTwoResCoeff_pairing F E m σ) a b

/-- **Restriction compatibility of `tateGaloisSymbolMod` on all of `MilnorK2Mod F m`**:
$\mathrm{res}_{E/F}(h_{F, m}(x)) = h_{E, m}(i_{*, m}(x))$ for every $x \in K_2(F)/m$. -/
theorem muTensorTwoH2Res_tateGaloisSymbolMod (F : Type u) [Field F] (E : Type v) [Field E]
    [Algebra F E] (m : ℕ) (hm : IsUnit (m : F)) (σ : E →ₐ[F] SeparableClosure F)
    (x : MilnorK2Mod F m) :
    muTensorTwoH2Res F E m σ (tateGaloisSymbolMod F m hm x) =
      tateGaloisSymbolMod E m (isUnit_natCast_map E hm) (MilnorK2Mod.map (algebraMap F E) m x) := by
  obtain ⟨z, rfl⟩ := milnorK2ToMod_surjective F m x
  rw [tateGaloisSymbolMod_milnorK2ToMod, MilnorK2Mod.map_milnorK2ToMod,
    tateGaloisSymbolMod_milnorK2ToMod]
  exact muTensorTwoH2Res_tateGaloisSymbol F E m hm σ z

/-- Coefficient transport `MuTensorTwo E m →+ MuTensorTwo F m` for Galois corestriction along
`σ : E →ₐ[F] SeparableClosure F`. -/
@[expose]
def muTensorTwoCorCoeff (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E] (m : ℕ)
    (σ : E →ₐ[F] SeparableClosure F) : MuTensorTwo E m →+ MuTensorTwo F m :=
  muTensorTwoMapFromKummer m (TauCeti.kummerCoeffMapSymm F m E σ)

@[simp] theorem muTensorTwoCorCoeff_pairing (F : Type u) [Field F] (E : Type v) [Field E]
    [Algebra F E] (m : ℕ) (σ : E →ₐ[F] SeparableClosure F) (x y : TauCeti.KummerCoeff E m) :
    muTensorTwoCorCoeff F E m σ (muTensorTwoPairing E m x y) =
      muTensorTwoPairing F m (TauCeti.kummerCoeffMapSymm F m E σ x)
        (TauCeti.kummerCoeffMapSymm F m E σ y) := rfl

/-- Equivariance of `muTensorTwoCorCoeff` along
`(absoluteGaloisGroupEquivFixingSubgroup F E σ).symm`. -/
theorem muTensorTwoCorCoeff_smul (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E]
    (m : ℕ) (σ : E →ₐ[F] SeparableClosure F) (h : ↥σ.fieldRange.fixingSubgroup)
    (z : MuTensorTwo E m) :
    muTensorTwoCorCoeff F E m σ
        (((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F E σ).symm :
          ↥σ.fieldRange.fixingSubgroup →ₜ* TauCeti.AbsoluteGaloisGroup E) h • z) =
      h • muTensorTwoCorCoeff F E m σ z := by
  refine cgs_muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by
    rw [smul_add, map_add, map_add, smul_add, hz₁, hz₂]
  let gE : TauCeti.AbsoluteGaloisGroup E :=
    (TauCeti.absoluteGaloisGroupEquivFixingSubgroup F E σ).symm h
  change muTensorTwoCorCoeff F E m σ (gE • muTensorTwoPairing E m x y) = _
  rw [← muTensorTwoPairing_smul, muTensorTwoCorCoeff_pairing, muTensorTwoCorCoeff_pairing]
  change _ = (h : TauCeti.AbsoluteGaloisGroup F) • muTensorTwoPairing F m _ _
  rw [← muTensorTwoPairing_smul]
  exact congrArg₂ (fun u v ↦ muTensorTwoPairing F m u v)
    (TauCeti.kummerCoeffMapSymm_smul F m E σ h x) (TauCeti.kummerCoeffMapSymm_smul F m E σ h y)

/-- `muTensorTwoCorCoeff` commutes with divisibility transitions `muTensorTwoTransition`. -/
theorem muTensorTwoTransition_muTensorTwoCorCoeff (F : Type u) [Field F] (E : Type v) [Field E]
    [Algebra F E] {d m : ℕ} (h : d ∣ m) (σ : E →ₐ[F] SeparableClosure F) (z : MuTensorTwo E m) :
    muTensorTwoTransition F h (muTensorTwoCorCoeff F E m σ z) =
      muTensorTwoCorCoeff F E d σ (muTensorTwoTransition E h z) := by
  refine cgs_muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by
    rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  have hpow : ∀ u : TauCeti.KummerCoeff E m,
      TauCeti.kummerCoeffPow F h (TauCeti.kummerCoeffMapSymm F m E σ u) =
        TauCeti.kummerCoeffMapSymm F d E σ (TauCeti.kummerCoeffPow E h u) := fun u ↦
    Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
      simp [TauCeti.coe_toMul_kummerCoeffPow, ← map_pow]
  rw [muTensorTwoCorCoeff_pairing, muTensorTwoTransition_pairing, muTensorTwoTransition_pairing,
    muTensorTwoCorCoeff_pairing, hpow x, hpow y]

/-- **Degree-two Galois corestriction on `MuTensorTwo`**
$H^2(G_E, \mu_m^{\otimes 2}) \to H^2(G_F, \mu_m^{\otimes 2})$ for a finite separable extension
`E/F` equipped with `σ : E →ₐ[F] Fˢ`. -/
@[expose]
def muTensorTwoH2Cor (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E]
    [FiniteDimensional F E] (m : ℕ) (σ : E →ₐ[F] SeparableClosure F) :
    TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup E) (MuTensorTwo E m) →+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m) :=
  galoisH2Cor F E σ (MuTensorTwo E m) (MuTensorTwo F m) (muTensorTwoCorCoeff F E m σ)
    (muTensorTwoCorCoeff_smul F E m σ)

/-- **Tate's Corestriction Projection Formula on `tateGaloisSymbol`** (Tate 1976, §2.1):
for a finite separable extension `E/F` (`σ : E →ₐ[F] Fˢ`), `a ∈ Fˣ`, and `c ∈ Eˣ`,
$\mathrm{cor}_{E/F}(h_{E, m}(\{i(a), c\})) = h_{F, m}(\{a, N_{E/F}(c)\})$. -/
theorem muTensorTwoH2Cor_tateGaloisSymbol (F : Type u) [Field F] (E : Type v) [Field E]
    [Algebra F E] [FiniteDimensional F E] (m : ℕ) (hm : IsUnit (m : F))
    (σ : E →ₐ[F] SeparableClosure F) (a : Fˣ) (c : Eˣ) :
    muTensorTwoH2Cor F E m σ
        (tateGaloisSymbol E m (isUnit_natCast_map E hm)
          (milnorSymb E (Units.map (algebraMap F E).toMonoidHom a) c)) =
      tateGaloisSymbol F m hm (milnorSymb F a (TauCeti.Algebra.normUnits F c)) := by
  rw [tateGaloisSymbol_milnorSymb, tateGaloisSymbol_milnorSymb, cgs_kummerCupSymb_eq_towerLevel,
    cgs_kummerCupSymb_eq_towerLevel]
  exact galoisH2Cor_kummerCupTowerLevelHom F E σ (MuTensorTwo E m) (MuTensorTwo F m) hm
    (muTensorTwoPairing E m) muTensorTwoPairing_smul
    (muTensorTwoPairing F m) muTensorTwoPairing_smul
    (muTensorTwoCorCoeff F E m σ) (muTensorTwoCorCoeff_smul F E m σ)
    (muTensorTwoCorCoeff_pairing F E m σ) a c

/-- **Tate's Corestriction Projection Formula on `tateGaloisSymbolMod`**:
$\mathrm{cor}_{E/F}(h_{E, m}(\{i(a), c\}_m)) = h_{F, m}(\{a, N_{E/F}(c)\}_m)$. -/
theorem muTensorTwoH2Cor_tateGaloisSymbolMod (F : Type u) [Field F] (E : Type v) [Field E]
    [Algebra F E] [FiniteDimensional F E] (m : ℕ) (hm : IsUnit (m : F))
    (σ : E →ₐ[F] SeparableClosure F) (a : Fˣ) (c : Eˣ) :
    muTensorTwoH2Cor F E m σ
        (tateGaloisSymbolMod E m (isUnit_natCast_map E hm)
          (milnorSymbMod E m (Units.map (algebraMap F E).toMonoidHom a) c)) =
      tateGaloisSymbolMod F m hm (milnorSymbMod F m a (TauCeti.Algebra.normUnits F c)) :=
  muTensorTwoH2Cor_tateGaloisSymbol F E m hm σ a c

/-- **$\mathbb{Z}_\ell$-linear Galois restriction on `MuTensorTwoH2Tower`** along
`σ : E →ₐ[F] SeparableClosure F`. -/
@[expose]
def muTensorTwoTowerResLinear (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E]
    (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (σ : E →ₐ[F] SeparableClosure F) :
    MuTensorTwoH2Tower F ℓ →ₗ[ℤ_[ℓ]] MuTensorTwoH2Tower E ℓ :=
  galoisResLinearMap F E σ (fun n ↦ MuTensorTwo F (ℓ ^ n))
    (fun n ↦ muTensorTwoPrimePowStepHom F ℓ n) (fun n ↦ MuTensorTwo E (ℓ ^ n))
    (fun n ↦ muTensorTwoPrimePowStepHom E ℓ n)
    (fun n ↦ muTensorTwoResCoeff F E (ℓ ^ n) σ)
    (fun n ↦ muTensorTwoResCoeff_smul F E (ℓ ^ n) σ)
    (fun n z ↦ muTensorTwoTransition_muTensorTwoResCoeff F E (Nat.pow_dvd_pow ℓ n.le_succ) σ z)

/-- **$\ell$-adic restriction compatibility of `padicTateChernHom`**:
$\mathrm{res}_{E/F}(h_{F, \ell^\infty}(z)) = h_{E, \ell^\infty}(i_*(z))$ for all $z \in K_2(F)$. -/
theorem muTensorTwoTowerResLinear_padicTateChernHom (F : Type u) [Field F] (E : Type v) [Field E]
    [Algebra F E] (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (hℓ : IsUnit (ℓ : F))
    (σ : E →ₐ[F] SeparableClosure F) (z : MilnorK2 F) :
    muTensorTwoTowerResLinear F E ℓ σ (padicTateChernHom F ℓ hℓ z) =
      padicTateChernHom E ℓ (isUnit_natCast_map E hℓ) (MilnorK2.map (algebraMap F E) z) :=
  ProjectiveH2Tower.ext_eval fun n ↦
    muTensorTwoH2Res_tateGaloisSymbol F E (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n) σ z

/-- **$\ell$-adic restriction compatibility of `padicTateChernLinear`** on pure tensors
`z ⊗ₜ[ℤ] c`. -/
theorem muTensorTwoTowerResLinear_padicTateChernLinear_tmul (F : Type u) [Field F] (E : Type v)
    [Field E] [Algebra F E] (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (hℓ : IsUnit (ℓ : F))
    (σ : E →ₐ[F] SeparableClosure F) (z : MilnorK2 F) (c : ℤ_[ℓ]) :
    muTensorTwoTowerResLinear F E ℓ σ (padicTateChernLinear F ℓ hℓ (z ⊗ₜ[ℤ] c)) =
      padicTateChernLinear E ℓ (isUnit_natCast_map E hℓ)
        (MilnorK2.map (algebraMap F E) z ⊗ₜ[ℤ] c) := by
  rw [padicTateChernLinear_tmul, map_smul, muTensorTwoTowerResLinear_padicTateChernHom,
    padicTateChernLinear_tmul]

/-- **$\mathbb{Z}_\ell$-linear Galois corestriction on `MuTensorTwoH2Tower`** for a finite
separable extension `E/F` equipped with `σ : E →ₐ[F] SeparableClosure F`. -/
@[expose]
def muTensorTwoTowerCorLinear (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E]
    [FiniteDimensional F E] (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (σ : E →ₐ[F] SeparableClosure F) :
    MuTensorTwoH2Tower E ℓ →ₗ[ℤ_[ℓ]] MuTensorTwoH2Tower F ℓ :=
  galoisCorLinearMap F E σ (fun n ↦ MuTensorTwo F (ℓ ^ n))
    (fun n ↦ muTensorTwoPrimePowStepHom F ℓ n) (fun n ↦ MuTensorTwo E (ℓ ^ n))
    (fun n ↦ muTensorTwoPrimePowStepHom E ℓ n)
    (fun n ↦ muTensorTwoCorCoeff F E (ℓ ^ n) σ)
    (fun n ↦ muTensorTwoCorCoeff_smul F E (ℓ ^ n) σ)
    (fun n z ↦ muTensorTwoTransition_muTensorTwoCorCoeff F E (Nat.pow_dvd_pow ℓ n.le_succ) σ z)

/-- **Tate's $\ell$-adic Corestriction Projection Formula on `padicTateChernHom`**
(Tate 1976, §2.2, and Soulé 1979, §II.1):
$\mathrm{cor}_{E/F}(h_{E, \ell^\infty}(\{i(a), c\})) = h_{F, \ell^\infty}(\{a, N_{E/F}(c)\})$. -/
theorem muTensorTwoTowerCorLinear_padicTateChernHom (F : Type u) [Field F] (E : Type v) [Field E]
    [Algebra F E] [FiniteDimensional F E] (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (hℓ : IsUnit (ℓ : F))
    (σ : E →ₐ[F] SeparableClosure F) (a : Fˣ) (c : Eˣ) :
    muTensorTwoTowerCorLinear F E ℓ σ
        (padicTateChernHom E ℓ (isUnit_natCast_map E hℓ)
          (milnorSymb E (Units.map (algebraMap F E).toMonoidHom a) c)) =
      padicTateChernHom F ℓ hℓ (milnorSymb F a (TauCeti.Algebra.normUnits F c)) :=
  ProjectiveH2Tower.ext_eval fun n ↦
    muTensorTwoH2Cor_tateGaloisSymbol F E (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n) σ a c

/-- Coefficient base-change `MuTensorTwo F m →+ MuTensorTwo L m` along an arbitrary extension of
separable closures `τ : SeparableClosure F →ₐ[F] SeparableClosure L`. -/
@[expose]
def muTensorTwoBaseChangeCoeff {F : Type u} [Field F] {L : Type w} [Field L] [Algebra F L]
    (m : ℕ) (τ : SeparableClosure F →ₐ[F] SeparableClosure L) :
    MuTensorTwo F m →+ MuTensorTwo L m :=
  muTensorTwoMapFromKummer m (TauCeti.kummerCoeffBaseChange m τ)

@[simp] theorem muTensorTwoBaseChangeCoeff_pairing {F : Type u} [Field F] {L : Type w} [Field L]
    [Algebra F L] (m : ℕ) (τ : SeparableClosure F →ₐ[F] SeparableClosure L)
    (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoBaseChangeCoeff m τ (muTensorTwoPairing F m x y) =
      muTensorTwoPairing L m (TauCeti.kummerCoeffBaseChange m τ x)
        (TauCeti.kummerCoeffBaseChange m τ y) := rfl

/-- Equivariance of `muTensorTwoBaseChangeCoeff` along `TauCeti.absoluteGaloisGroupMap τ`. -/
theorem muTensorTwoBaseChangeCoeff_smul {F : Type u} [Field F] {L : Type w} [Field L] [Algebra F L]
    (m : ℕ) (τ : SeparableClosure F →ₐ[F] SeparableClosure L) (g : TauCeti.AbsoluteGaloisGroup L)
    (z : MuTensorTwo F m) :
    muTensorTwoBaseChangeCoeff m τ (TauCeti.absoluteGaloisGroupMap τ g • z) =
      g • muTensorTwoBaseChangeCoeff m τ z := by
  refine cgs_muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by
    rw [smul_add, map_add, map_add, smul_add, hz₁, hz₂]
  rw [← muTensorTwoPairing_smul, muTensorTwoBaseChangeCoeff_pairing,
    muTensorTwoBaseChangeCoeff_pairing, ← muTensorTwoPairing_smul]
  exact congrArg₂ (fun u v ↦ muTensorTwoPairing L m u v)
    (TauCeti.kummerCoeffBaseChange_smul m τ g x) (TauCeti.kummerCoeffBaseChange_smul m τ g y)

/-- **Arbitrary field-extension functoriality of `tateGaloisSymbolMod`** along
`τ : SeparableClosure F →ₐ[F] SeparableClosure L`. -/
theorem explicitMap2_tateGaloisSymbolMod_baseChange {F : Type u} [Field F] {L : Type w} [Field L]
    [Algebra F L] (m : ℕ) (hm : IsUnit (m : F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure L) (x : MilnorK2Mod F m) :
    TauCeti.ContCohomology.explicitMap2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m)
        (TauCeti.AbsoluteGaloisGroup L) (MuTensorTwo L m) (TauCeti.absoluteGaloisGroupMap τ)
        (muTensorTwoBaseChangeCoeff m τ) continuous_of_discreteTopology
        (muTensorTwoBaseChangeCoeff_smul m τ) (tateGaloisSymbolMod F m hm x) =
      tateGaloisSymbolMod L m (isUnit_natCast_map L hm)
        (MilnorK2Mod.map (algebraMap F L) m x) := by
  let lhs := (TauCeti.ContCohomology.explicitMap2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m)
    (TauCeti.AbsoluteGaloisGroup L) (MuTensorTwo L m) (TauCeti.absoluteGaloisGroupMap τ)
    (muTensorTwoBaseChangeCoeff m τ) continuous_of_discreteTopology
    (muTensorTwoBaseChangeCoeff_smul m τ)).comp (tateGaloisSymbolMod F m hm)
  let rhs :=
    (tateGaloisSymbolMod L m (isUnit_natCast_map L hm)).comp (MilnorK2Mod.map (algebraMap F L) m)
  change lhs x = rhs x
  refine DFunLike.congr_fun (MilnorK2Mod.hom_ext.mpr fun a b ↦ ?_) x
  change TauCeti.ContCohomology.explicitMap2 _ _ _ _ _ _ _ _
      (tateGaloisSymbolMod F m hm (milnorSymbMod F m a b)) =
    tateGaloisSymbolMod L m (isUnit_natCast_map L hm)
      (MilnorK2Mod.map (algebraMap F L) m (milnorSymbMod F m a b))
  rw [MilnorK2Mod.map_milnorSymbMod, tateGaloisSymbolMod_milnorSymbMod,
    tateGaloisSymbolMod_milnorSymbMod]
  exact explicitMap2_kummerCupSymb_baseChange F m hm (MuTensorTwo F m) τ (MuTensorTwo L m)
    (muTensorTwoPairing F m) muTensorTwoPairing_smul
    (muTensorTwoPairing L m) muTensorTwoPairing_smul
    (muTensorTwoBaseChangeCoeff m τ) (muTensorTwoBaseChangeCoeff_smul m τ)
    (muTensorTwoBaseChangeCoeff_pairing m τ) a b

end FunctorialityAndProjectionFormula

/-! ### 5. Mod-$2$ Quaternion Criterion, Real Mod-$2$ Isomorphism, and Non-Vanishing over `ℚ` -/

section RealModTwoIsomorphismAndRationalWitnesses
/-- Over any field `F` in which `2` is invertible, `-1 : F` is a primitive `2`-nd root of unity. -/
theorem isPrimitiveRoot_neg_one_two (F : Type u) [Field F] [Invertible (2 : F)] :
    IsPrimitiveRoot (-1 : F) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd l with heven | hodd
  · exact heven.two_dvd
  · rw [hodd.neg_one_pow] at hl
    have h2 : (2 : F) = 0 := by linear_combination -hl
    exact absurd h2 (isUnit_of_invertible (2 : F)).ne_zero

private theorem cgs_muTensorTwoZetaCoeff_two_eq_mu2NegOne (F : Type u) [Field F]
    [Invertible (2 : F)] :
    muTensorTwoZetaCoeff F 2
        ((isPrimitiveRoot_neg_one_two F).map_of_injective
          (algebraMap F (SeparableClosure F)).injective) =
      TauCeti.mu2NegOne := by
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  rw [coe_toMul_muTensorTwoZetaCoeff, TauCeti.toMul_mu2NegOne, Units.val_neg, Units.val_one,
    map_neg, map_one]

private theorem cgs_muTensorTwoZetaEquiv_two_pairing (F : Type u) [Field F] [Invertible (2 : F)]
    (x y : TauCeti.KummerCoeff F 2) :
    muTensorTwoZetaEquiv F 2
        ((isPrimitiveRoot_neg_one_two F).map_of_injective
          (algebraMap F (SeparableClosure F)).injective)
        (muTensorTwoPairing F 2 x y) =
      mu2MulPairing F x y := by
  let hζ := (isPrimitiveRoot_neg_one_two F).map_of_injective
    (algebraMap F (SeparableClosure F)).injective
  change muTensorTwoZetaEquiv F 2 hζ (muTensorTwoPairing F 2 x y) = mu2MulPairing F x y
  rcases TauCeti.eq_zero_or_eq_mu2NegOne x with rfl | rfl
  · rw [map_zero, AddMonoidHom.zero_apply, map_zero, map_zero, AddMonoidHom.zero_apply]
  · rcases TauCeti.eq_zero_or_eq_mu2NegOne y with rfl | rfl
    · rw [map_zero, map_zero, map_zero]
    · rw [← cgs_muTensorTwoZetaCoeff_two_eq_mu2NegOne F, muTensorTwoZetaEquiv_zeta_pairing_left,
        cgs_muTensorTwoZetaCoeff_two_eq_mu2NegOne F, mu2MulPairing_mu2NegOne_mu2NegOne]

/-- Canonical mod-$2$ cohomology untwisting
$H^2(G_F, \mu_2^{\otimes 2}) \xrightarrow{\sim} H^2(G_F, \mu_2)$ at $\zeta_0 = -1$. -/
@[expose]
def muTensorTwoTwoH2Equiv (F : Type u) [Field F] [Invertible (2 : F)] :
    TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F 2) ≃+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F 2) :=
  muTensorTwoZetaH2Equiv F 2 (isUnit_of_invertible (2 : F)) (isPrimitiveRoot_neg_one_two F)

/-- `muTensorTwoTwoH2Equiv F` transports `tateGaloisSymbolMod F 2 hm {a, b}_2` directly to
`kummerCupSymb F 2 hm (KummerCoeff F 2) (mu2MulPairing F) (mu2MulPairing_smul F) a b`. -/
theorem muTensorTwoTwoH2Equiv_tateGaloisSymbolMod (F : Type u) [Field F] [Invertible (2 : F)]
    (hm : IsUnit ((2 : ℕ) : F)) (a b : Fˣ) :
    muTensorTwoTwoH2Equiv F (tateGaloisSymbolMod F 2 hm (milnorSymbMod F 2 a b)) =
      kummerCupSymb F 2 hm (TauCeti.KummerCoeff F 2) (mu2MulPairing F) (mu2MulPairing_smul F)
        a b := by
  rw [tateGaloisSymbolMod_milnorSymbMod]
  exact explicitCoeff2Equiv_kummerCupSymb F 2 hm (MuTensorTwo F 2) (TauCeti.KummerCoeff F 2)
    (muTensorTwoPairing F 2) muTensorTwoPairing_smul (mu2MulPairing F) (mu2MulPairing_smul F)
    (muTensorTwoZetaEquiv F 2
      ((isPrimitiveRoot_neg_one_two F).map_of_injective
        (algebraMap F (SeparableClosure F)).injective))
    (muTensorTwoZetaEquiv_smul_of_isPrimitiveRoot (isPrimitiveRoot_neg_one_two F))
    (cgs_muTensorTwoZetaEquiv_two_pairing F) a b

/-- **Mod-$2$ Quaternion Criterion for `tateGaloisSymbolMod`**: when `2` is invertible in `F`,
`h_{F, 2}({a, b}_2) = 0` iff the quaternion algebra class `[(a, b)]` is trivial in `Br(F)`. -/
theorem tateGaloisSymbolMod_two_milnorSymbMod_eq_zero_iff_quaternionClass (F : Type u) [Field F]
    [Invertible (2 : F)] (hm : IsUnit ((2 : ℕ) : F)) (a b : Fˣ) :
    tateGaloisSymbolMod F 2 hm (milnorSymbMod F 2 a b) = 0 ↔
      TauCeti.BrauerGroup.quaternionClass a b = 1 := by
  rw [← (muTensorTwoTwoH2Equiv F).map_eq_zero_iff, muTensorTwoTwoH2Equiv_tateGaloisSymbolMod,
    kummerCupSymb_two_eq_zero_iff_quaternionClass_eq_one]

/-- **Mod-$2$ Norm-Equation Criterion for `tateGaloisSymbolMod`**: `h_{F, 2}({a, b}_2) = 0` iff
`b = x ^ 2 - a * y ^ 2` is solvable in `F`. -/
theorem tateGaloisSymbolMod_two_milnorSymbMod_eq_zero_iff_exists_sq_sub_mul_sq (F : Type u)
    [Field F] [Invertible (2 : F)] (hm : IsUnit ((2 : ℕ) : F)) (a b : Fˣ) :
    tateGaloisSymbolMod F 2 hm (milnorSymbMod F 2 a b) = 0 ↔
      ∃ x y : F, (b : F) = x ^ 2 - (a : F) * y ^ 2 := by
  rw [← (muTensorTwoTwoH2Equiv F).map_eq_zero_iff, muTensorTwoTwoH2Equiv_tateGaloisSymbolMod,
    kummerCupSymb_two_eq_zero_iff_exists_sq_sub_mul_sq]

/-- **Unconditional non-vanishing over `ℝ`**: `h_{ℝ, 2}({-1, -1}_2) ≠ 0` in
`H²(G_ℝ, μ₂^{⊗2})`. -/
theorem tateGaloisSymbolMod_real_two_neg_one_ne_zero
    (hm : IsUnit ((2 : ℕ) : ℝ) := two_ne_zero.isUnit) :
    tateGaloisSymbolMod ℝ 2 hm (milnorSymbMod ℝ 2 (-1) (-1)) ≠ 0 := by
  let _inv2 : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rw [Ne, ← (muTensorTwoTwoH2Equiv ℝ).map_eq_zero_iff, muTensorTwoTwoH2Equiv_tateGaloisSymbolMod]
  exact kummerCupSymb_real_two_neg_one_neg_one_ne_zero hm

/-- **Injectivity of Tate's mod-$2$ Galois symbol over `ℝ`**:
`tateGaloisSymbolMod ℝ 2 hm : K_2(ℝ)/2 →+ H²(G_ℝ, μ₂^{⊗2})` is injective. -/
theorem tateGaloisSymbolMod_real_two_injective
    (hm : IsUnit ((2 : ℕ) : ℝ) := two_ne_zero.isUnit) :
    Function.Injective (tateGaloisSymbolMod ℝ 2 hm) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hclass : x = 0 ∨ x = milnorSymbMod ℝ 2 (-1) (-1) := by
    obtain ⟨r, hr⟩ : ∃ r : ZMod 2, realHilbertSignMod2Equiv x = r := ⟨_, rfl⟩
    fin_cases r
    · exact Or.inl
        (realHilbertSignMod2Equiv.injective (hr.trans realHilbertSignMod2Equiv.map_zero.symm))
    · refine Or.inr (realHilbertSignMod2Equiv.injective ?_)
      rw [hr, realHilbertSignMod2Equiv_apply, realHilbertSignMod2_neg_one_neg_one]
      rfl
  rcases hclass with rfl | rfl
  · rfl
  · exact absurd hx (tateGaloisSymbolMod_real_two_neg_one_ne_zero hm)

private theorem cgs_real_mem_twoTorsion (b : BrauerGroup.{0, 0} ℝ) :
    b ∈ TauCeti.BrauerGroup.twoTorsion ℝ := by
  rw [TauCeti.BrauerGroup.mem_twoTorsion]
  rcases TauCeti.Quaternion.eq_one_or_eq_mk b with rfl | rfl
  · exact one_pow 2
  · rw [← orderOf_dvd_iff_pow_eq_one, TauCeti.Quaternion.orderOf_mk_eq_two]

private def cgs_h2RealMuTensorTwoEquivZMod2 :
    TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup ℝ) (MuTensorTwo ℝ 2) ≃+ ZMod 2 := by
  let _inv2 : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let eTwoTorsion : TauCeti.BrauerGroup.twoTorsion ℝ ≃* BrauerGroup.{0, 0} ℝ :=
    { toFun := Subtype.val
      invFun := fun b ↦ ⟨b, cgs_real_mem_twoTorsion b⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact (muTensorTwoTwoH2Equiv ℝ).trans
    ((mu2H2EquivCohomF2 ℝ).trans
      ((TauCeti.brauer2EquivH2 ℝ).symm.trans
        ((MulEquiv.toAdditive (eTwoTorsion.trans TauCeti.Quaternion.brauerGroupMulEquiv)).trans
          (AddEquiv.additiveMultiplicative (ZMod 2)))))

/-- **Exact cardinality of `H²(G_ℝ, μ₂^{⊗2})`**: the target cohomology group over `ℝ` at `m = 2`
has exact cardinality `2`, matching `BrauerGroup ℝ ≃ ℤ/2ℤ` via Frobenius' theorem. -/
theorem natCard_H2_real_muTensorTwo_two :
    Nat.card (TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup ℝ) (MuTensorTwo ℝ 2)) = 2 :=
  (Nat.card_congr cgs_h2RealMuTensorTwoEquivZMod2.toEquiv).trans (Nat.card_zmod 2)

/-- **Surjectivity of Tate's mod-$2$ Galois symbol over `ℝ`**. -/
theorem tateGaloisSymbolMod_real_two_surjective
    (hm : IsUnit ((2 : ℕ) : ℝ) := two_ne_zero.isUnit) :
    Function.Surjective (tateGaloisSymbolMod ℝ 2 hm) := by
  intro y
  obtain ⟨r, hr⟩ : ∃ r : ZMod 2, cgs_h2RealMuTensorTwoEquivZMod2 y = r := ⟨_, rfl⟩
  fin_cases r
  · refine ⟨0, cgs_h2RealMuTensorTwoEquivZMod2.injective ?_⟩
    rw [(tateGaloisSymbolMod ℝ 2 hm).map_zero, cgs_h2RealMuTensorTwoEquivZMod2.map_zero, hr]
    rfl
  · refine ⟨milnorSymbMod ℝ 2 (-1) (-1), ?_⟩
    set y₁ := tateGaloisSymbolMod ℝ 2 hm (milnorSymbMod ℝ 2 (-1) (-1))
    have hy₁ : cgs_h2RealMuTensorTwoEquivZMod2 y₁ ≠ 0 := by
      rw [Ne, cgs_h2RealMuTensorTwoEquivZMod2.map_eq_zero_iff]
      exact tateGaloisSymbolMod_real_two_neg_one_ne_zero hm
    obtain ⟨s, hs⟩ : ∃ s : ZMod 2, cgs_h2RealMuTensorTwoEquivZMod2 y₁ = s := ⟨_, rfl⟩
    fin_cases s
    · exact absurd hs hy₁
    · exact cgs_h2RealMuTensorTwoEquivZMod2.injective (hs.trans hr.symm)

/-- **Bijectivity of Tate's mod-$2$ Galois symbol over `ℝ`** (Merkurjev–Suslin / Tate over `ℝ`):
`tateGaloisSymbolMod ℝ 2 hm : K_2(ℝ)/2 →+ H²(G_ℝ, μ₂^{⊗2})` is a bijection. -/
theorem tateGaloisSymbolMod_real_two_bijective
    (hm : IsUnit ((2 : ℕ) : ℝ) := two_ne_zero.isUnit) :
    Function.Bijective (tateGaloisSymbolMod ℝ 2 hm) :=
  ⟨tateGaloisSymbolMod_real_two_injective hm, tateGaloisSymbolMod_real_two_surjective hm⟩

/-- **The Real Mod-$2$ Tate Galois Symbol Isomorphism**:
$$h_{\mathbb{R}, 2} : K_2(\mathbb{R})/2 \xrightarrow{\sim}
  H^2_{\mathrm{cont}}(G_{\mathbb{R}}, \mu_2^{\otimes 2}).$$ -/
@[expose]
def tateGaloisSymbolModRealTwoEquiv (hm : IsUnit ((2 : ℕ) : ℝ) := two_ne_zero.isUnit) :
    MilnorK2Mod ℝ 2 ≃+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup ℝ) (MuTensorTwo ℝ 2) :=
  AddEquiv.ofBijective (tateGaloisSymbolMod ℝ 2 hm) (tateGaloisSymbolMod_real_two_bijective hm)

@[simp] theorem tateGaloisSymbolModRealTwoEquiv_apply (hm : IsUnit ((2 : ℕ) : ℝ))
    (x : MilnorK2Mod ℝ 2) :
    tateGaloisSymbolModRealTwoEquiv hm x = tateGaloisSymbolMod ℝ 2 hm x := rfl

/-- Exact agreement of the kernels of `realHilbertSignMod2` and `tateGaloisSymbolMod ℝ 2`. -/
theorem realHilbertSignMod2_eq_zero_iff_tateGaloisSymbolMod_eq_zero
    (hm : IsUnit ((2 : ℕ) : ℝ) := two_ne_zero.isUnit) (x : MilnorK2Mod ℝ 2) :
    realHilbertSignMod2 x = 0 ↔ tateGaloisSymbolMod ℝ 2 hm x = 0 := by
  rw [← realHilbertSignMod2Equiv_apply, realHilbertSignMod2Equiv.map_eq_zero_iff,
    ← tateGaloisSymbolModRealTwoEquiv_apply hm,
    (tateGaloisSymbolModRealTwoEquiv hm).map_eq_zero_iff]

/-- **Unconditional non-vanishing over `ℚ` at `m = 2`**:
`tateGaloisSymbolMod ℚ 2 hm (milnorSymbMod ℚ 2 (-1) (-1)) ≠ 0` in `H²(G_ℚ, μ₂^{⊗2})`. -/
theorem tateGaloisSymbolMod_rat_two_neg_one_ne_zero
    (hm : IsUnit ((2 : ℕ) : ℚ) := two_ne_zero.isUnit) :
    tateGaloisSymbolMod ℚ 2 hm (milnorSymbMod ℚ 2 (-1) (-1)) ≠ 0 := by
  let _inv2 : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  rw [Ne, ← (muTensorTwoTwoH2Equiv ℚ).map_eq_zero_iff, muTensorTwoTwoH2Equiv_tateGaloisSymbolMod]
  exact kummerCupSymb_rat_two_neg_one_neg_one_ne_zero hm

/-- Integral non-vanishing over `ℚ` at `m = 2`:
`tateGaloisSymbol ℚ 2 hm (milnorSymb ℚ (-1) (-1)) ≠ 0`. -/
theorem tateGaloisSymbol_rat_two_neg_one_ne_zero
    (hm : IsUnit ((2 : ℕ) : ℚ) := two_ne_zero.isUnit) :
    tateGaloisSymbol ℚ 2 hm (milnorSymb ℚ (-1) (-1)) ≠ 0 :=
  tateGaloisSymbolMod_rat_two_neg_one_ne_zero hm

private theorem cgs_tateGaloisSymbol_eq_zero_congr {F : Type u} [Field F] {m₁ m₂ : ℕ}
    (h : m₁ = m₂) (hm₁ : IsUnit (m₁ : F)) (z : MilnorK2 F) :
    tateGaloisSymbol F m₁ hm₁ z = 0 ↔ tateGaloisSymbol F m₂ (h ▸ hm₁) z = 0 := by
  subst h
  rfl

/-- **Unconditional non-vanishing of the $2$-adic Tate Chern character over `ℚ`**:
`padicTateChernHom ℚ 2 h2 (milnorSymb ℚ (-1) (-1)) ≠ 0` in `MuTensorTwoH2Tower ℚ 2`. -/
theorem padicTateChernHom_rat_two_neg_one_ne_zero
    (h2 : IsUnit ((2 : ℕ) : ℚ) := two_ne_zero.isUnit) :
    padicTateChernHom ℚ 2 h2 (milnorSymb ℚ (-1) (-1)) ≠ 0 := by
  intro hz
  have hev := congrArg (ProjectiveH2Tower.eval 1) hz
  rw [map_zero, eval_padicTateChernHom_eq_tateGaloisSymbol,
    cgs_tateGaloisSymbol_eq_zero_congr (pow_one 2)] at hev
  exact tateGaloisSymbol_rat_two_neg_one_ne_zero _ hev

/-- **Unconditional non-vanishing of the $\mathbb{Z}_2$-linear Tate Chern character over `ℚ`**:
`padicTateChernLinear ℚ 2 h2 (milnorSymb ℚ (-1) (-1) ⊗ₜ[ℤ] 1) ≠ 0`. -/
theorem padicTateChernLinear_rat_two_neg_one_ne_zero
    (h2 : IsUnit ((2 : ℕ) : ℚ) := two_ne_zero.isUnit) :
    padicTateChernLinear ℚ 2 h2 (milnorSymb ℚ (-1) (-1) ⊗ₜ[ℤ] (1 : ℤ_[2])) ≠ 0 := by
  rw [padicTateChernLinear_tmul, one_smul]
  exact padicTateChernHom_rat_two_neg_one_ne_zero h2

end RealModTwoIsomorphismAndRationalWitnesses

/-! ### 6. Sharpness Suite: Algebraically Closed Collapse and Odd-Exponent Torsion Annihilation -/

section SharpnessSuite

/-- **Sharpness 1a (Algebraically closed fields)**: over any algebraically closed field `F` with
`IsUnit (m : F)`, `tateGaloisSymbolMod F m hm` vanishes identically (`MilnorK2Mod F m` is a
`Subsingleton`). -/
@[simp] theorem tateGaloisSymbolMod_eq_zero_of_isAlgClosed (F : Type u) [Field F] [IsAlgClosed F]
    (m : ℕ) (hm : IsUnit (m : F)) (x : MilnorK2Mod F m) :
    tateGaloisSymbolMod F m hm x = 0 := by
  have _hne : NeZero m := neZero_of_isUnit_natCast hm
  have hsub : Subsingleton (MilnorK2Mod F m) := subsingleton_milnorK2Mod_of_isAlgClosed F m
  rw [hsub.elim x 0, map_zero]

/-- Integral vanishing of `tateGaloisSymbol` over any algebraically closed field `F`. -/
@[simp] theorem tateGaloisSymbol_eq_zero_of_isAlgClosed (F : Type u) [Field F] [IsAlgClosed F]
    (m : ℕ) (hm : IsUnit (m : F)) (z : MilnorK2 F) : tateGaloisSymbol F m hm z = 0 := by
  rw [← tateGaloisSymbolMod_milnorK2ToMod]
  exact tateGaloisSymbolMod_eq_zero_of_isAlgClosed F m hm (milnorK2ToMod F m z)

/-- Identical vanishing of `padicTateChernHom` over any algebraically closed field `F`. -/
@[simp] theorem padicTateChernHom_eq_zero_of_isAlgClosed (F : Type u) [Field F] [IsAlgClosed F]
    (ℓ : ℕ) (hℓ : IsUnit (ℓ : F)) (z : MilnorK2 F) : padicTateChernHom F ℓ hℓ z = 0 :=
  ProjectiveH2Tower.eq_zero_iff_forall_eval_eq_zero.2 fun n ↦
    tateGaloisSymbol_eq_zero_of_isAlgClosed F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n) z

/-- **Identical vanishing over `ℂ`**: `tateGaloisSymbolMod ℂ m hm` vanishes identically on
`MilnorK2Mod ℂ m` for every `m` invertible in `ℂ`. -/
theorem tateGaloisSymbolMod_complex_eq_zero (m : ℕ) (hm : IsUnit (m : ℂ)) (x : MilnorK2Mod ℂ m) :
    tateGaloisSymbolMod ℂ m hm x = 0 :=
  tateGaloisSymbolMod_eq_zero_of_isAlgClosed ℂ m hm x

/-- **Sharpness 1b (Base-field contrast `ℂ` vs `ℝ` and `ℚ` at `m = 2`)**: `MilnorK2Mod ℂ 2` is a
`Subsingleton` and `tateGaloisSymbolMod ℂ 2` vanishes identically, whereas `tateGaloisSymbolMod ℝ 2`
is bijective with `h_{ℝ, 2}({-1, -1}_2) ≠ 0` and `h_{ℚ, 2}({-1, -1}_2) ≠ 0`. -/
theorem sharpness_tateGaloisSymbolMod_complex_vs_real_and_rat
    (hmC : IsUnit ((2 : ℕ) : ℂ) := two_ne_zero.isUnit)
    (hmR : IsUnit ((2 : ℕ) : ℝ) := two_ne_zero.isUnit)
    (hmQ : IsUnit ((2 : ℕ) : ℚ) := two_ne_zero.isUnit) :
    Subsingleton (MilnorK2Mod ℂ 2) ∧
      (∀ x : MilnorK2Mod ℂ 2, tateGaloisSymbolMod ℂ 2 hmC x = 0) ∧
      Function.Bijective (tateGaloisSymbolMod ℝ 2 hmR) ∧
      tateGaloisSymbolMod ℝ 2 hmR (milnorSymbMod ℝ 2 (-1) (-1)) ≠ 0 ∧
      tateGaloisSymbolMod ℚ 2 hmQ (milnorSymbMod ℚ 2 (-1) (-1)) ≠ 0 :=
  ⟨subsingleton_milnorK2Mod_of_isAlgClosed ℂ 2,
    tateGaloisSymbolMod_complex_eq_zero 2 hmC,
    tateGaloisSymbolMod_real_two_bijective hmR,
    tateGaloisSymbolMod_real_two_neg_one_ne_zero hmR,
    tateGaloisSymbolMod_rat_two_neg_one_ne_zero hmQ⟩

/-- **Sharpness 2a (Odd-exponent annihilation of `{-1, -1}`)**: for any odd `m` invertible in `F`,
`tateGaloisSymbolMod F m hm (milnorSymbMod F m (-1) (-1)) = 0`. -/
theorem tateGaloisSymbolMod_odd_neg_one_eq_zero (F : Type u) [Field F] {m : ℕ}
    (hm : IsUnit (m : F)) (hodd : Odd m) :
    tateGaloisSymbolMod F m hm (milnorSymbMod F m (-1) (-1)) = 0 :=
  tateGaloisSymbolMod_self_eq_zero_of_odd hm hodd (-1)

/-- Concrete odd-exponent vanishing at `m = 3` over `ℚ`:
`tateGaloisSymbolMod ℚ 3 hm3 (milnorSymbMod ℚ 3 (-1) (-1)) = 0`. -/
theorem tateGaloisSymbolMod_rat_three_neg_one_eq_zero
    (hm3 : IsUnit ((3 : ℕ) : ℚ) := by norm_num) :
    tateGaloisSymbolMod ℚ 3 hm3 (milnorSymbMod ℚ 3 (-1) (-1)) = 0 :=
  tateGaloisSymbolMod_odd_neg_one_eq_zero ℚ hm3 (by decide)

/-- **Non-injectivity of `tateGaloisSymbol ℚ m` on integral `MilnorK2 ℚ` for odd `m`**:
`milnorSymb ℚ (-1) (-1) ≠ 0` in `MilnorK2 ℚ`, yet `tateGaloisSymbol ℚ m hm` kills it whenever `m`
is odd, proving that passing modulo `m` is indispensable for Merkurjev–Suslin / Tate injectivity. -/
theorem tateGaloisSymbol_rat_odd_not_injective {m : ℕ} (hm : IsUnit (m : ℚ)) (hodd : Odd m) :
    ¬Function.Injective (tateGaloisSymbol ℚ m hm) := by
  intro hinj
  apply milnorSymb_rat_neg_one_ne_zero
  apply hinj
  rw [map_zero]
  exact tateGaloisSymbol_self_eq_zero_of_odd hm hodd (-1)

/-- **Concrete non-injectivity of `tateGaloisSymbol ℚ 3` on integral `MilnorK2 ℚ`**. -/
theorem tateGaloisSymbol_rat_three_not_injective
    (hm3 : IsUnit ((3 : ℕ) : ℚ) := by norm_num) :
    ¬Function.Injective (tateGaloisSymbol ℚ 3 hm3) :=
  tateGaloisSymbol_rat_odd_not_injective hm3 (by decide)

/-- **Non-injectivity of the $3$-adic Chern character `padicTateChernHom ℚ 3` on integral
`MilnorK2 ℚ`**: `3 ^ n` is odd for every `n`, so `padicTateChernHom ℚ 3 h3` kills the nonzero
$2$-torsion element `milnorSymb ℚ (-1) (-1) ≠ 0`. -/
theorem padicTateChernHom_rat_three_not_injective
    (h3 : IsUnit ((3 : ℕ) : ℚ) := by norm_num) :
    ¬Function.Injective (padicTateChernHom ℚ 3 h3) := by
  intro hinj
  apply milnorSymb_rat_neg_one_ne_zero
  apply hinj
  rw [map_zero]
  refine ProjectiveH2Tower.eq_zero_iff_forall_eval_eq_zero.2 fun n ↦ ?_
  rw [eval_padicTateChernHom_eq_tateGaloisSymbol]
  have hodd3 : Odd (3 ^ n) := Odd.pow (by decide : Odd 3)
  exact tateGaloisSymbol_self_eq_zero_of_odd (isUnit_natCast_pow_of_isUnit h3 n) hodd3 (-1)

/-- **Sharpness 2b (Exponent-parity & integral vs mod-$m$ contrast over `ℚ`)**: at `m = 3`,
`h_{ℚ, 3}({-1, -1}_3) = 0` whereas `{-1, -1} ≠ 0` in integral `MilnorK2 ℚ`, so neither
`tateGaloisSymbol ℚ 3` nor `padicTateChernHom ℚ 3` is injective on integral `MilnorK2 ℚ`. -/
theorem sharpness_tateGaloisSymbol_rat_three_vs_integral
    (hm3 : IsUnit ((3 : ℕ) : ℚ) := by norm_num) :
    tateGaloisSymbolMod ℚ 3 hm3 (milnorSymbMod ℚ 3 (-1) (-1)) = 0 ∧
      milnorSymb ℚ (-1) (-1) ≠ 0 ∧
      ¬Function.Injective (tateGaloisSymbol ℚ 3 hm3) ∧
      ¬Function.Injective (padicTateChernHom ℚ 3 hm3) :=
  ⟨tateGaloisSymbolMod_rat_three_neg_one_eq_zero hm3,
    milnorSymb_rat_neg_one_ne_zero,
    tateGaloisSymbol_rat_three_not_injective hm3,
    padicTateChernHom_rat_three_not_injective hm3⟩

end SharpnessSuite

end PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol
