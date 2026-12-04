module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime

import Mathlib.RingTheory.DedekindDomain.PID

/-!
# Height-One Prime Tame Residue Symbols over Dedekind Domains

Let $R$ be a Dedekind domain with fraction field $K$ and let
`v : IsDedekindDomain.HeightOneSpectrum R` be a height-one prime ideal ($0 \neq \mathfrak{p}
\trianglelefteq R$). Following Milnor (1971, §§11–12) and Bass–Tate (1973, Chapters I–II), the
localization `Localization.AtPrime v.asIdeal` inside $K$ is a discrete valuation ring whose residue
field `IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)` is canonically isomorphic to the
quotient field $R / \mathfrak{p}$ (`Algebra.KTheory.DedekindTame.primeResidueRingEquiv`).

Transporting Milnor's discrete-valuation tame symbol across the induced unit-group isomorphism
(`Algebra.KTheory.DedekindTame.primeResidueUnitsEquiv`) produces the multiplicative prime tame
symbol `Algebra.KTheory.DedekindTame.primeTameSymbol : Kˣ → Kˣ → (R ⧸ v.asIdeal)ˣ` and its
descending additive Milnor $K_2$ boundary homomorphism
`Algebra.KTheory.DedekindTame.primeTameHom : MilnorKTheory.MilnorKGroup K 2 →+
Additive (R ⧸ v.asIdeal)ˣ`. We prove the Steinberg symbol axioms, surjectivity onto
`Additive (R ⧸ v.asIdeal)ˣ` at every height-one prime, local unramified unit vanishing, closed
uniformizer and prime-element evaluation formulas, skew-symmetry and self-symbol laws, exact
vanishing on the integral image of $K_2^{\mathrm{M}}(R) \to K_2^{\mathrm{M}}(K)$, and explicit
evaluations over $(\mathbb{Z}, \mathbb{Q})$ at the primes $p = 2, 3, 5, 7$.

## Main declarations

- `Algebra.KTheory.DedekindTame.primeResidueRingEquiv`,
  `Algebra.KTheory.DedekindTame.primeResidueUnitsEquiv`,
  `Algebra.KTheory.DedekindTame.residueUnitOfNotMem`,
  `Algebra.KTheory.DedekindTame.primeAddVal`: canonical localization-to-quotient residue field
  ring isomorphism, unit-group isomorphism, residue-unit lift for $r \notin \mathfrak{p}$, and
  normalized $\mathfrak{p}$-adic additive order on $K^\times$.
- `Algebra.KTheory.DedekindTame.primeTameSymbol`,
  `Algebra.KTheory.DedekindTame.isSteinbergSymbol_primeTameSymbol`,
  `Algebra.KTheory.DedekindTame.primeTameHom`,
  `Algebra.KTheory.DedekindTame.primeTameHom_surjective`: multiplicative prime tame symbol,
  height-one prime tame residue homomorphism on $K_2^{\mathrm{M}}(K)$, and surjectivity at every
  height-one prime.
- `Algebra.KTheory.DedekindTame.primeTameHom_symbol₂_eq_zero_of_valuation_eq_one`,
  `Algebra.KTheory.DedekindTame.primeTameHom_symbol₂_of_intValuation_eq_one`,
  `Algebra.KTheory.DedekindTame.primeTameHom_symbol₂_uniformizer_unit`,
  `Algebra.KTheory.DedekindTame.primeTameHom_comp_map_eq_zero`: unramified vanishing, uniformizer
  evaluation formulas, and vanishing on integral $K_2^{\mathrm{M}}(R)$.
- `Algebra.KTheory.DedekindTame.intHeightOnePrime`,
  `Algebra.KTheory.DedekindTame.intPrimeResidueUnitsEquivZMod`,
  `Algebra.KTheory.DedekindTame.primeTameHom_rat_two_three_at_three_ne_zero`,
  `Algebra.KTheory.DedekindTame.primeTameHom_rat_neg_one_three_at_three_ne_zero`,
  `Algebra.KTheory.DedekindTame.primeTameHom_rat_five_seven_at_three_eq_zero`: concrete height-one
  primes of $\mathbb{Z}$ and explicit rational tame evaluations at $p = 2, 3, 5, 7$.

## Source clarifications

None.
-/

public section

open scoped WithZero

namespace PaperLib.Algebra.KTheory.DedekindTame

/-! ### Localization Residue Field Isomorphism and Normalized $\mathfrak{p}$-Adic Order -/

section ResidueAndValuation

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- Canonical ring isomorphism $\theta_{\mathfrak{p}} :
R_{\mathfrak{p}} / \mathfrak{m}_{\mathfrak{p}} \xrightarrow{\sim} R / \mathfrak{p}$ between the
residue field of the height-one localization `Localization.AtPrime v.asIdeal` and the prime
quotient $R / \mathfrak{p}$. -/
noncomputable def primeResidueRingEquiv (v : IsDedekindDomain.HeightOneSpectrum R) :
    IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal) ≃+* (R ⧸ v.asIdeal) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
    (Localization.AtPrime v.asIdeal)).symm.toRingEquiv

/-- Explicit unfolding of `primeResidueRingEquiv`. -/
theorem primeResidueRingEquiv_def (v : IsDedekindDomain.HeightOneSpectrum R) :
    primeResidueRingEquiv R v =
      (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
        (Localization.AtPrime v.asIdeal)).symm.toRingEquiv := by rfl

/-- Inverse evaluation of `primeResidueRingEquiv` on a quotient class $r + \mathfrak{p}$ recovers
the local residue of $\iota_{\mathfrak{p}}(r) \in R_{\mathfrak{p}}$. -/
@[simp] theorem primeResidueRingEquiv_symm_mk (v : IsDedekindDomain.HeightOneSpectrum R) (r : R) :
    (primeResidueRingEquiv R v).symm (Ideal.Quotient.mk v.asIdeal r) =
      IsLocalRing.residue (Localization.AtPrime v.asIdeal)
        (algebraMap R (Localization.AtPrime v.asIdeal) r) := by rfl

/-- Evaluation of `primeResidueRingEquiv` on the local residue of $\iota_{\mathfrak{p}}(r)$ yields
the prime quotient class $r + \mathfrak{p} \in R / \mathfrak{p}$. -/
@[simp] theorem primeResidueRingEquiv_residue_algebraMap
    (v : IsDedekindDomain.HeightOneSpectrum R) (r : R) :
    primeResidueRingEquiv R v
      (IsLocalRing.residue (Localization.AtPrime v.asIdeal)
        (algebraMap R (Localization.AtPrime v.asIdeal) r)) =
      Ideal.Quotient.mk v.asIdeal r := by
  rw [← primeResidueRingEquiv_symm_mk R v r, RingEquiv.apply_symm_apply]

/-- Canonical multiplicative isomorphism $\theta_{\mathfrak{p}}^\times :
(R_{\mathfrak{p}} / \mathfrak{m}_{\mathfrak{p}})^\times \xrightarrow{\sim}
(R / \mathfrak{p})^\times$ on residue unit groups induced by `primeResidueRingEquiv`. -/
noncomputable def primeResidueUnitsEquiv (v : IsDedekindDomain.HeightOneSpectrum R) :
    (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ ≃* (R ⧸ v.asIdeal)ˣ :=
  Units.mapEquiv (primeResidueRingEquiv R v).toMulEquiv

/-- Explicit unfolding of `primeResidueUnitsEquiv`. -/
theorem primeResidueUnitsEquiv_def (v : IsDedekindDomain.HeightOneSpectrum R) :
    primeResidueUnitsEquiv R v =
      Units.mapEquiv (primeResidueRingEquiv R v).toMulEquiv := by rfl

/-- Coercion of `primeResidueUnitsEquiv R v u` to $R / \mathfrak{p}$ agrees with
`primeResidueRingEquiv R v` applied to the underlying element of $u$. -/
@[simp] theorem coe_primeResidueUnitsEquiv (v : IsDedekindDomain.HeightOneSpectrum R)
    (u : (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) :
    (primeResidueUnitsEquiv R v u : R ⧸ v.asIdeal) =
      primeResidueRingEquiv R v (u : _) := by rfl

/-- Coercion of `(primeResidueUnitsEquiv R v).symm u` to the localization residue field agrees with
`(primeResidueRingEquiv R v).symm` applied to $(u : R / \mathfrak{p})$. -/
@[simp] theorem coe_primeResidueUnitsEquiv_symm (v : IsDedekindDomain.HeightOneSpectrum R)
    (u : (R ⧸ v.asIdeal)ˣ) :
    ((primeResidueUnitsEquiv R v).symm u :
      IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) =
      (primeResidueRingEquiv R v).symm (u : R ⧸ v.asIdeal) := by rfl

/-- The canonical residue unit $[\bar{r}]_{\mathfrak{p}} \in (R / \mathfrak{p})^\times$ attached to
an element $r \in R \setminus \mathfrak{p}$, obtained by inverting $\iota_{\mathfrak{p}}(r)$ in
$R_{\mathfrak{p}}^\times$ and passing to residue units. -/
noncomputable def residueUnitOfNotMem (v : IsDedekindDomain.HeightOneSpectrum R) {r : R}
    (hr : r ∉ v.asIdeal) : (R ⧸ v.asIdeal)ˣ :=
  primeResidueUnitsEquiv R v
    (Units.map (IsLocalRing.residue (Localization.AtPrime v.asIdeal) :
      Localization.AtPrime v.asIdeal →*
        IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))
      (IsLocalization.map_units (Localization.AtPrime v.asIdeal)
        (⟨r, hr⟩ : v.asIdeal.primeCompl)).unit)

/-- Explicit unfolding of `residueUnitOfNotMem`. -/
theorem residueUnitOfNotMem_def (v : IsDedekindDomain.HeightOneSpectrum R) {r : R}
    (hr : r ∉ v.asIdeal) :
    residueUnitOfNotMem R v hr =
      primeResidueUnitsEquiv R v
        (Units.map (IsLocalRing.residue (Localization.AtPrime v.asIdeal) :
          Localization.AtPrime v.asIdeal →*
            IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))
          (IsLocalization.map_units (Localization.AtPrime v.asIdeal)
            (⟨r, hr⟩ : v.asIdeal.primeCompl)).unit) := by rfl

/-- The underlying residue class of `residueUnitOfNotMem R v hr` in $R / \mathfrak{p}$ is
`Ideal.Quotient.mk v.asIdeal r`. -/
@[simp] theorem coe_residueUnitOfNotMem (v : IsDedekindDomain.HeightOneSpectrum R) {r : R}
    (hr : r ∉ v.asIdeal) :
    (residueUnitOfNotMem R v hr : R ⧸ v.asIdeal) = Ideal.Quotient.mk v.asIdeal r := by
  rw [residueUnitOfNotMem_def, coe_primeResidueUnitsEquiv, Units.coe_map, MonoidHom.coe_ofClass,
    IsUnit.unit_spec, primeResidueRingEquiv_residue_algebraMap]

/-- Equality characterization for `residueUnitOfNotMem` against any unit of $R / \mathfrak{p}$. -/
theorem residueUnitOfNotMem_eq_iff (v : IsDedekindDomain.HeightOneSpectrum R) {r : R}
    (hr : r ∉ v.asIdeal) (u : (R ⧸ v.asIdeal)ˣ) :
    residueUnitOfNotMem R v hr = u ↔ Ideal.Quotient.mk v.asIdeal r = (u : R ⧸ v.asIdeal) := by
  rw [Units.ext_iff, coe_residueUnitOfNotMem]

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Normalized $\mathfrak{p}$-adic additive order $\mathrm{ord}_{\mathfrak{p}} : K^\times \to
\mathbb{Z}$ at a height-one prime `v`, defined as `TauCeti.dvrAddVal` on the discrete valuation
ring `Localization.AtPrime v.asIdeal` inside $K$. -/
noncomputable def primeAddVal (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) : ℤ :=
  TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) a

/-- Explicit unfolding of `primeAddVal`. -/
theorem primeAddVal_def (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    primeAddVal R v a = TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) a := by rfl

/-- Compatibility of `primeAddVal R v` with the $\mathfrak{p}$-adic valuation `v.valuation K`:
$\mathrm{ord}_{\mathfrak{p}}(a) = -\log v_{\mathfrak{p}}(a)$. -/
theorem primeAddVal_eq_neg_log_valuation (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    primeAddVal R v a = -WithZero.log (v.valuation K (a : K)) := by
  rw [primeAddVal_def, TauCeti.dvrAddVal_def, WithZero.toAdd_unzero_eq_log,
    v.valuation_maximalIdeal_localizationAtPrime]

/-- `primeAddVal R v` sends $1 \in K^\times$ to $0$. -/
@[simp] theorem primeAddVal_one (v : IsDedekindDomain.HeightOneSpectrum R) :
    primeAddVal R v (1 : Kˣ) = 0 := by
  rw [primeAddVal_def, TauCeti.dvrAddVal_one]

/-- Additivity of `primeAddVal R v` on products in $K^\times$. -/
@[simp] theorem primeAddVal_mul (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    primeAddVal R v (a * b) = primeAddVal R v a + primeAddVal R v b := by
  rw [primeAddVal_def, primeAddVal_def, primeAddVal_def, TauCeti.dvrAddVal_mul]

/-- Inversion law for `primeAddVal R v`: $\mathrm{ord}_{\mathfrak{p}}(a^{-1}) =
-\mathrm{ord}_{\mathfrak{p}}(a)$. -/
@[simp] theorem primeAddVal_inv (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    primeAddVal R v a⁻¹ = -primeAddVal R v a := by
  rw [primeAddVal_def, primeAddVal_def, TauCeti.dvrAddVal_inv]

/-- Integer-power law for `primeAddVal R v`: $\mathrm{ord}_{\mathfrak{p}}(a^n) =
n \cdot \mathrm{ord}_{\mathfrak{p}}(a)$. -/
@[simp] theorem primeAddVal_zpow (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) (n : ℤ) :
    primeAddVal R v (a ^ n) = n * primeAddVal R v a := by
  rw [primeAddVal_def, primeAddVal_def, TauCeti.dvrAddVal_zpow]

/-- `primeAddVal R v` vanishes at $-1 \in K^\times$. -/
theorem primeAddVal_neg_one (v : IsDedekindDomain.HeightOneSpectrum R) :
    primeAddVal R v (-1 : Kˣ) = 0 := by
  rw [primeAddVal_def, TauCeti.dvrAddVal_neg_one]

/-- Negation preserves `primeAddVal R v`. -/
@[simp] theorem primeAddVal_neg (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    primeAddVal R v (-a) = primeAddVal R v a := by
  rw [primeAddVal_def, primeAddVal_def, TauCeti.dvrAddVal_neg]

/-- Surjectivity of `primeAddVal R v : K^\times \to \mathbb{Z}` at every height-one prime `v`. -/
theorem primeAddVal_surjective (v : IsDedekindDomain.HeightOneSpectrum R) :
    Function.Surjective (primeAddVal R v (K := K)) :=
  TauCeti.dvrAddVal_surjective (Localization.AtPrime v.asIdeal)

/-- For $a \in K^\times$, $\mathrm{ord}_{\mathfrak{p}}(a) = 0$ if and only if
$v_{\mathfrak{p}}(a) = 1$. -/
theorem primeAddVal_eq_zero_iff_valuation_eq_one (v : IsDedekindDomain.HeightOneSpectrum R)
    (a : Kˣ) :
    primeAddVal R v a = 0 ↔ v.valuation K (a : K) = 1 := by
  have hva : v.valuation K (a : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero
  rw [primeAddVal_eq_neg_log_valuation, neg_eq_zero]
  refine ⟨fun hlog ↦ ?_, fun hv1 ↦ by rw [hv1, WithZero.log_one]⟩
  rw [← WithZero.exp_log hva, hlog, WithZero.exp_zero]

omit [IsDedekindDomain R] in
private lemma notMem_of_isUnit (v : IsDedekindDomain.HeightOneSpectrum R) (u : Rˣ) :
    (u : R) ∉ v.asIdeal := by
  intro hu
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr
    (by simpa using v.asIdeal.mul_mem_right (↑u⁻¹ : R) hu))

omit [IsDedekindDomain R] in
private lemma algebraMap_ne_zero_of_notMem (v : IsDedekindDomain.HeightOneSpectrum R) {r : R}
    (hr : r ∉ v.asIdeal) : algebraMap R K r ≠ 0 := by
  intro h0
  have hr0 : r = 0 := (map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mp h0
  exact hr (hr0 ▸ v.asIdeal.zero_mem)

/-- Every global unit $u \in R^\times$ has $\mathrm{ord}_{\mathfrak{p}}(\iota^\times(u)) = 0$. -/
@[simp]
theorem primeAddVal_units_map (v : IsDedekindDomain.HeightOneSpectrum R) (u : Rˣ) :
    primeAddVal R v (Units.map (algebraMap R K : R →* K) u) = 0 := by
  rw [primeAddVal_eq_zero_iff_valuation_eq_one, Units.coe_map, MonoidHom.coe_ofClass,
    v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
  exact notMem_of_isUnit R v u

/-- Any element $r \in R \setminus \mathfrak{p}$ has $\mathrm{ord}_{\mathfrak{p}}(\iota(r)) = 0$ in
$K^\times$. -/
theorem primeAddVal_of_notMem (v : IsDedekindDomain.HeightOneSpectrum R) {r : R}
    (hr : r ∉ v.asIdeal) (hrK : algebraMap R K r ≠ 0) :
    primeAddVal R v (Units.mk0 (algebraMap R K r) hrK) = 0 := by
  rw [primeAddVal_eq_zero_iff_valuation_eq_one, Units.val_mk0, v.valuation_of_algebraMap,
    v.intValuation_eq_one_iff]
  exact hr

/-- Any element $r \in R$ with $v_{\mathfrak{p}}(r) = 1$ has
$\mathrm{ord}_{\mathfrak{p}}(\iota(r)) = 0$ in $K^\times$. -/
theorem primeAddVal_of_intValuation_eq_one (v : IsDedekindDomain.HeightOneSpectrum R) {r : R}
    (hr : v.intValuation r = 1) (hrK : algebraMap R K r ≠ 0) :
    primeAddVal R v (Units.mk0 (algebraMap R K r) hrK) = 0 :=
  primeAddVal_of_notMem R v (v.intValuation_eq_one_iff.mp hr) hrK

/-- Every $\mathfrak{p}$-adic uniformizer $\varpi \in R$ ($v_{\mathfrak{p}}(\varpi) = \exp(-1)$) has
$\mathrm{ord}_{\mathfrak{p}}(\iota(\varpi)) = 1$. -/
theorem primeAddVal_uniformizer (v : IsDedekindDomain.HeightOneSpectrum R) {ϖ : R}
    (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ)) (hπ : algebraMap R K ϖ ≠ 0) :
    primeAddVal R v (Units.mk0 (algebraMap R K ϖ) hπ) = 1 := by
  rw [primeAddVal_eq_neg_log_valuation, Units.val_mk0, v.valuation_of_algebraMap, hϖ,
    WithZero.log_exp, neg_neg]

/-- Every prime element $\varpi \in R$ lying in $\mathfrak{p}$ has
$\mathrm{ord}_{\mathfrak{p}}(\iota(\varpi)) = 1$. -/
theorem primeAddVal_of_prime_mem (v : IsDedekindDomain.HeightOneSpectrum R) {ϖ : R}
    (hϖ : Prime ϖ) (hv : ϖ ∈ v.asIdeal) (hπ : algebraMap R K ϖ ≠ 0) :
    primeAddVal R v (Units.mk0 (algebraMap R K ϖ) hπ) = 1 := by
  have hirr : Irreducible (algebraMap R (Localization.AtPrime v.asIdeal) ϖ) :=
    v.irreducible_algebraMap_localizationAtPrime_of_prime hϖ hv
  have hπ_loc :
      algebraMap (Localization.AtPrime v.asIdeal) K
        (algebraMap R (Localization.AtPrime v.asIdeal) ϖ) ≠ 0 := by
    rwa [← IsScalarTower.algebraMap_apply]
  have hmk :
      Units.mk0 (algebraMap R K ϖ) hπ =
        Units.mk0 (algebraMap (Localization.AtPrime v.asIdeal) K
          (algebraMap R (Localization.AtPrime v.asIdeal) ϖ)) hπ_loc := by
    ext
    simp only [Units.val_mk0]
    exact IsScalarTower.algebraMap_apply R (Localization.AtPrime v.asIdeal) K ϖ
  rw [primeAddVal_def, hmk, TauCeti.dvrAddVal_irreducible (Localization.AtPrime v.asIdeal) hirr]

end ResidueAndValuation

/-! ### Multiplicative Prime Tame Symbol and Height-One Boundary Homomorphism -/

section PrimeTameHom

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Multiplicative prime tame symbol** $\partial_{\mathfrak{p}}^\times : K^\times \times K^\times
\to (R / \mathfrak{p})^\times$ at a height-one prime `v`, transporting
`TauCeti.tameSymbol (Localization.AtPrime v.asIdeal) K` along `primeResidueUnitsEquiv R v`. -/
noncomputable def primeTameSymbol (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    (R ⧸ v.asIdeal)ˣ :=
  primeResidueUnitsEquiv R v (TauCeti.tameSymbol (Localization.AtPrime v.asIdeal) K a b)

/-- Explicit unfolding of `primeTameSymbol`. -/
theorem primeTameSymbol_def (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    primeTameSymbol R K v a b =
      primeResidueUnitsEquiv R v (TauCeti.tameSymbol (Localization.AtPrime v.asIdeal) K a b) := by
  rfl

/-- `primeTameSymbol R K v` is a Steinberg symbol into $(R / \mathfrak{p})^\times$. -/
theorem isSteinbergSymbol_primeTameSymbol (v : IsDedekindDomain.HeightOneSpectrum R) :
    TauCeti.IsSteinbergSymbol (primeTameSymbol R K v) := by
  have hs := TauCeti.isSteinbergSymbol_tameSymbol (Localization.AtPrime v.asIdeal) K
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a h ↦ ?_⟩
  · rw [primeTameSymbol_def, primeTameSymbol_def, primeTameSymbol_def, hs.map_mul_left, map_mul]
  · rw [primeTameSymbol_def, primeTameSymbol_def, primeTameSymbol_def, hs.map_mul_right, map_mul]
  · rw [primeTameSymbol_def, hs.map_steinberg a h, map_one]

/-- **Height-one prime tame residue homomorphism** $\partial_{\mathfrak{p}} : K_2^{\mathrm{M}}(K)
\to_+ \mathrm{Additive}((R / \mathfrak{p})^\times)$ descending `primeTameSymbol R K v` on Milnor
$K_2$ via `MilnorKTheory.tameHom (Localization.AtPrime v.asIdeal) K`. -/
noncomputable def primeTameHom (v : IsDedekindDomain.HeightOneSpectrum R) :
    MilnorKTheory.MilnorKGroup K 2 →+ Additive (R ⧸ v.asIdeal)ˣ where
  toFun ξ := Additive.ofMul (primeResidueUnitsEquiv R v
    (MilnorKTheory.tameHom (Localization.AtPrime v.asIdeal) K (Multiplicative.ofAdd ξ)))
  map_zero' := by
    rw [ofAdd_zero, map_one, map_one, ofMul_one]
  map_add' ξ₁ ξ₂ := by
    rw [ofAdd_add, map_mul, map_mul, ofMul_mul]

/-- Pointwise unfolding of `primeTameHom`. -/
theorem primeTameHom_def (v : IsDedekindDomain.HeightOneSpectrum R)
    (ξ : MilnorKTheory.MilnorKGroup K 2) :
    primeTameHom R K v ξ =
      Additive.ofMul (primeResidueUnitsEquiv R v
        (MilnorKTheory.tameHom (Localization.AtPrime v.asIdeal) K (Multiplicative.ofAdd ξ))) := by
  rfl

/-- Evaluation of `primeTameHom R K v` on a degree-$2$ Milnor symbol $\{a, b\}$ recovers
`Additive.ofMul (primeTameSymbol R K v a b)`. -/
@[simp] theorem primeTameHom_symbol₂ (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    primeTameHom R K v (MilnorKTheory.symbol₂ a b) =
      Additive.ofMul (primeTameSymbol R K v a b) := by
  rw [primeTameHom_def, MilnorKTheory.tameHom_ofAdd_symbol₂, primeTameSymbol_def]

/-- Multiplicative projection of `primeTameHom R K v (symbol₂ a b)` equals
`primeTameSymbol R K v a b`. -/
theorem toMul_primeTameHom_symbol₂ (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    Additive.toMul (primeTameHom R K v (MilnorKTheory.symbol₂ a b)) =
      primeTameSymbol R K v a b := by
  rw [primeTameHom_symbol₂, toMul_ofMul]

/-- Left multiplicativity of `primeTameSymbol R K v`. -/
@[simp] theorem primeTameSymbol_mul_left (v : IsDedekindDomain.HeightOneSpectrum R)
    (a₁ a₂ b : Kˣ) :
    primeTameSymbol R K v (a₁ * a₂) b =
      primeTameSymbol R K v a₁ b * primeTameSymbol R K v a₂ b :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_mul_left a₁ a₂ b

/-- Right multiplicativity of `primeTameSymbol R K v`. -/
@[simp] theorem primeTameSymbol_mul_right (v : IsDedekindDomain.HeightOneSpectrum R)
    (a b₁ b₂ : Kˣ) :
    primeTameSymbol R K v a (b₁ * b₂) =
      primeTameSymbol R K v a b₁ * primeTameSymbol R K v a b₂ :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_mul_right a b₁ b₂

/-- Left identity law for `primeTameSymbol R K v`. -/
@[simp] theorem primeTameSymbol_one_left (v : IsDedekindDomain.HeightOneSpectrum R) (b : Kˣ) :
    primeTameSymbol R K v 1 b = 1 :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_one_left b

/-- Right identity law for `primeTameSymbol R K v`. -/
@[simp] theorem primeTameSymbol_one_right (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    primeTameSymbol R K v a 1 = 1 :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_one_right a

/-- Left inversion law for `primeTameSymbol R K v`. -/
@[simp] theorem primeTameSymbol_inv_left (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    primeTameSymbol R K v a⁻¹ b = (primeTameSymbol R K v a b)⁻¹ :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_inv_left a b

/-- Right inversion law for `primeTameSymbol R K v`. -/
@[simp] theorem primeTameSymbol_inv_right (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    primeTameSymbol R K v a b⁻¹ = (primeTameSymbol R K v a b)⁻¹ :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_inv_right a b

/-- Left integer-power law for `primeTameSymbol R K v`. -/
@[simp] theorem primeTameSymbol_zpow_left (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ)
    (n : ℤ) :
    primeTameSymbol R K v (a ^ n) b = primeTameSymbol R K v a b ^ n :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_zpow_left a b n

/-- Right integer-power law for `primeTameSymbol R K v`. -/
@[simp] theorem primeTameSymbol_zpow_right (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ)
    (n : ℤ) :
    primeTameSymbol R K v a (b ^ n) = primeTameSymbol R K v a b ^ n :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_zpow_right a b n

/-- Steinberg relation $\partial_{\mathfrak{p}}^\times(a, 1 - a) = 1$ for $1 - a \neq 0$. -/
theorem primeTameSymbol_steinberg (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ)
    (h : (1 : K) - a ≠ 0) :
    primeTameSymbol R K v a (Units.mk0 (1 - a) h) = 1 :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_steinberg a h

/-- Anti-diagonal identity $\partial_{\mathfrak{p}}^\times(a, -a) = 1$. -/
@[simp] theorem primeTameSymbol_neg_self (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    primeTameSymbol R K v a (-a) = 1 :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_neg_self a

/-- Skew-symmetry $\partial_{\mathfrak{p}}^\times(b, a) =
\partial_{\mathfrak{p}}^\times(a, b)^{-1}$. -/
theorem primeTameSymbol_symm (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    primeTameSymbol R K v b a = (primeTameSymbol R K v a b)⁻¹ :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_symm a b

/-- Diagonal law $\partial_{\mathfrak{p}}^\times(a, a) =
\partial_{\mathfrak{p}}^\times(a, -1)$. -/
theorem primeTameSymbol_self (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    primeTameSymbol R K v a a = primeTameSymbol R K v a (-1) :=
  (isSteinbergSymbol_primeTameSymbol R K v).map_self a

/-- Explicit evaluation of $\partial_{\mathfrak{p}}^\times(-1, a)$:
$\partial_{\mathfrak{p}}^\times(-1, a) = (-1)^{\mathrm{ord}_{\mathfrak{p}}(a)}$. -/
theorem primeTameSymbol_neg_one_left (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    primeTameSymbol R K v (-1) a = (-1 : (R ⧸ v.asIdeal)ˣ) ^ primeAddVal R v a := by
  let Rᵥ := Localization.AtPrime v.asIdeal
  have hneg1_K :
      Units.map (algebraMap Rᵥ K : Rᵥ →* K) ((-1 : Rᵥˣ) ^ primeAddVal R v a) =
        (-1 : Kˣ) ^ (TauCeti.dvrAddVal Rᵥ (-1 : Kˣ) * TauCeti.dvrAddVal Rᵥ a) *
          (-1 : Kˣ) ^ TauCeti.dvrAddVal Rᵥ a * a ^ (-TauCeti.dvrAddVal Rᵥ (-1 : Kˣ)) := by
    rw [TauCeti.dvrAddVal_neg_one, zero_mul, zpow_zero, one_mul, neg_zero, zpow_zero, mul_one,
      map_zpow, ← primeAddVal_def]
    congr 1
    ext
    simp
  have htame := TauCeti.tameSymbol_eq_of_units_map Rᵥ K hneg1_K
  rw [primeTameSymbol_def, htame, map_zpow, map_zpow]
  congr 1
  ext
  simp

/-- Explicit evaluation of $\partial_{\mathfrak{p}}^\times(a, -1)$:
$\partial_{\mathfrak{p}}^\times(a, -1) = (-1)^{\mathrm{ord}_{\mathfrak{p}}(a)}$. -/
theorem primeTameSymbol_neg_one_right (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    primeTameSymbol R K v a (-1) = (-1 : (R ⧸ v.asIdeal)ˣ) ^ primeAddVal R v a := by
  rw [primeTameSymbol_symm, primeTameSymbol_neg_one_left, ← zpow_neg]
  have hsq : (-1 : (R ⧸ v.asIdeal)ˣ) ^ (2 : ℤ) = 1 := by
    ext
    simp
  rcases Int.even_or_odd (primeAddVal R v a) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show -(k + k) = 2 * (-k) by ring, show k + k = 2 * k by ring, zpow_mul, zpow_mul,
      hsq, one_zpow, one_zpow]
  · rw [hk, show -(2 * k + 1) = 2 * (-k - 1) + 1 by ring, zpow_add, zpow_add, zpow_mul, zpow_mul,
      hsq, one_zpow, one_zpow]

/-- Skew-symmetry of `primeTameHom R K v` on Milnor symbols:
$\partial_{\mathfrak{p}}(\{b, a\}) = -\partial_{\mathfrak{p}}(\{a, b\})$. -/
theorem primeTameHom_symbol₂_symm (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    primeTameHom R K v (MilnorKTheory.symbol₂ b a) =
      -primeTameHom R K v (MilnorKTheory.symbol₂ a b) := by
  rw [MilnorKTheory.symbol₂_symm b a, map_neg]

/-- Self-symbol law $\partial_{\mathfrak{p}}(\{a, a\}) = \partial_{\mathfrak{p}}(\{a, -1\})$. -/
theorem primeTameHom_symbol₂_self_eq_neg_one (v : IsDedekindDomain.HeightOneSpectrum R)
    (a : Kˣ) :
    primeTameHom R K v (MilnorKTheory.symbol₂ a a) =
      primeTameHom R K v (MilnorKTheory.symbol₂ a (-1)) := by
  rw [MilnorKTheory.symbol₂_self_eq_neg_one]

/-- Evaluation of `primeTameHom R K v` on $\{-1, a\}$:
$\partial_{\mathfrak{p}}(\{-1, a\}) = \mathrm{ord}_{\mathfrak{p}}(a) \cdot \log(-1)$. -/
theorem primeTameHom_symbol₂_neg_one_left (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    primeTameHom R K v (MilnorKTheory.symbol₂ (-1) a) =
      primeAddVal R v a • Additive.ofMul (-1 : (R ⧸ v.asIdeal)ˣ) := by
  rw [primeTameHom_symbol₂, primeTameSymbol_neg_one_left, ofMul_zpow]

/-! ### Local Unit Vanishing, Uniformizer Evaluations, Surjectivity, and Integral Complex -/

/-- **Local unramified vanishing (multiplicative form)**: if $v_{\mathfrak{p}}(a) = 1$ and
$v_{\mathfrak{p}}(b) = 1$, then $\partial_{\mathfrak{p}}^\times(a, b) = 1$. -/
theorem primeTameSymbol_eq_one_of_valuation_eq_one (v : IsDedekindDomain.HeightOneSpectrum R)
    {a b : Kˣ} (ha : v.valuation K (a : K) = 1) (hb : v.valuation K (b : K) = 1) :
    primeTameSymbol R K v a b = 1 := by
  have ha0 : TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) a = 0 := by
    rw [← primeAddVal_def, primeAddVal_eq_zero_iff_valuation_eq_one]
    exact ha
  have hb0 : TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) b = 0 := by
    rw [← primeAddVal_def, primeAddVal_eq_zero_iff_valuation_eq_one]
    exact hb
  obtain ⟨ua, rfl⟩ :=
    (TauCeti.dvrAddVal_eq_zero_iff_mem_range_units_map (Localization.AtPrime v.asIdeal) a).mp ha0
  obtain ⟨ub, rfl⟩ :=
    (TauCeti.dvrAddVal_eq_zero_iff_mem_range_units_map (Localization.AtPrime v.asIdeal) b).mp hb0
  rw [primeTameSymbol_def, TauCeti.tameSymbol_units_map, map_one]

/-- **Local unramified vanishing (Milnor $K_2$ form)**: if $v_{\mathfrak{p}}(a) = 1$ and
$v_{\mathfrak{p}}(b) = 1$, then $\partial_{\mathfrak{p}}(\{a, b\}) = 0$. -/
theorem primeTameHom_symbol₂_eq_zero_of_valuation_eq_one
    (v : IsDedekindDomain.HeightOneSpectrum R) {a b : Kˣ}
    (ha : v.valuation K (a : K) = 1) (hb : v.valuation K (b : K) = 1) :
    primeTameHom R K v (MilnorKTheory.symbol₂ a b) = 0 := by
  rw [primeTameHom_symbol₂, primeTameSymbol_eq_one_of_valuation_eq_one R K v ha hb, ofMul_one]

/-- Any two elements $r, s \in R \setminus \mathfrak{p}$ have trivial multiplicative prime tame
symbol at `v`. -/
theorem primeTameSymbol_of_notMem (v : IsDedekindDomain.HeightOneSpectrum R) {r s : R}
    (hr : r ∉ v.asIdeal) (hs : s ∉ v.asIdeal)
    (hrK : algebraMap R K r ≠ 0) (hsK : algebraMap R K s ≠ 0) :
    primeTameSymbol R K v (Units.mk0 (algebraMap R K r) hrK)
      (Units.mk0 (algebraMap R K s) hsK) = 1 := by
  apply primeTameSymbol_eq_one_of_valuation_eq_one R K v
  · rw [Units.val_mk0, v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
    exact hr
  · rw [Units.val_mk0, v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
    exact hs

/-- Any two elements $r, s \in R \setminus \mathfrak{p}$ have trivial additive prime tame residue
at `v`. -/
theorem primeTameHom_symbol₂_of_notMem (v : IsDedekindDomain.HeightOneSpectrum R) {r s : R}
    (hr : r ∉ v.asIdeal) (hs : s ∉ v.asIdeal)
    (hrK : algebraMap R K r ≠ 0) (hsK : algebraMap R K s ≠ 0) :
    primeTameHom R K v
      (MilnorKTheory.symbol₂ (Units.mk0 (algebraMap R K r) hrK)
        (Units.mk0 (algebraMap R K s) hsK)) = 0 := by
  rw [primeTameHom_symbol₂, primeTameSymbol_of_notMem R K v hr hs hrK hsK, ofMul_one]

/-- Global units $u, w \in R^\times$ have trivial multiplicative prime tame symbol at every
height-one prime `v`. -/
@[simp]
theorem primeTameSymbol_units_map (v : IsDedekindDomain.HeightOneSpectrum R) (u w : Rˣ) :
    primeTameSymbol R K v (Units.map (algebraMap R K : R →* K) u)
      (Units.map (algebraMap R K : R →* K) w) = 1 := by
  apply primeTameSymbol_eq_one_of_valuation_eq_one R K v
  · rw [Units.coe_map, MonoidHom.coe_ofClass, v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
    exact notMem_of_isUnit R v u
  · rw [Units.coe_map, MonoidHom.coe_ofClass, v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
    exact notMem_of_isUnit R v w

/-- Global units $u, w \in R^\times$ have trivial additive prime tame residue at every height-one
prime `v`. -/
theorem primeTameHom_symbol₂_units_map (v : IsDedekindDomain.HeightOneSpectrum R) (u w : Rˣ) :
    primeTameHom R K v
      (MilnorKTheory.symbol₂ (Units.map (algebraMap R K : R →* K) u)
        (Units.map (algebraMap R K : R →* K) w)) = 0 := by
  rw [primeTameHom_symbol₂, primeTameSymbol_units_map, ofMul_one]

/-- **Complex vanishing on integral $K_2^{\mathrm{M}}(R)$**: for every height-one prime `v` of $R$,
the composite $K_2^{\mathrm{M}}(R) \to K_2^{\mathrm{M}}(K) \xrightarrow{\partial_{\mathfrak{p}}}
\mathrm{Additive}((R / \mathfrak{p})^\times)$ is zero. -/
@[simp]
theorem primeTameHom_comp_map_eq_zero (v : IsDedekindDomain.HeightOneSpectrum R) :
    (primeTameHom R K v).comp (MilnorKTheory.MilnorKGroup.map 2 (algebraMap R K)) = 0 := by
  refine MilnorKTheory.hom_ext_symbol₂ fun u w ↦ ?_
  rw [AddMonoidHom.comp_apply, MilnorKTheory.MilnorKGroup.map_symbol₂,
    primeTameHom_symbol₂_units_map, AddMonoidHom.zero_apply]

/-- Pointwise vanishing of `primeTameHom R K v` on every element in the image of
`MilnorKGroup.map 2 (algebraMap R K)`. -/
@[simp]
theorem primeTameHom_map_eq_zero (v : IsDedekindDomain.HeightOneSpectrum R)
    (x : MilnorKTheory.MilnorKGroup R 2) :
    primeTameHom R K v (MilnorKTheory.MilnorKGroup.map 2 (algebraMap R K) x) = 0 :=
  DFunLike.congr_fun (primeTameHom_comp_map_eq_zero R K v) x

private lemma units_map_localization_eq_mk0 (v : IsDedekindDomain.HeightOneSpectrum R) {r : R}
    (hr : r ∉ v.asIdeal) (hrK : algebraMap R K r ≠ 0) :
    Units.map (algebraMap (Localization.AtPrime v.asIdeal) K :
      Localization.AtPrime v.asIdeal →* K)
      (IsLocalization.map_units (Localization.AtPrime v.asIdeal)
        (⟨r, hr⟩ : v.asIdeal.primeCompl)).unit =
      Units.mk0 (algebraMap R K r) hrK := by
  ext
  rw [Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec, Units.val_mk0,
    ← IsScalarTower.algebraMap_apply]

private lemma algebraMap_loc_ne_zero (v : IsDedekindDomain.HeightOneSpectrum R) {ϖ : R}
    (hπK : algebraMap R K ϖ ≠ 0) :
    algebraMap (Localization.AtPrime v.asIdeal) K
      (algebraMap R (Localization.AtPrime v.asIdeal) ϖ) ≠ 0 := by
  rwa [← IsScalarTower.algebraMap_apply]

private lemma units_mk0_eq_mk0_loc (v : IsDedekindDomain.HeightOneSpectrum R) {ϖ : R}
    (hπK : algebraMap R K ϖ ≠ 0) :
    Units.mk0 (algebraMap R K ϖ) hπK =
      Units.mk0 (algebraMap (Localization.AtPrime v.asIdeal) K
        (algebraMap R (Localization.AtPrime v.asIdeal) ϖ))
        (algebraMap_loc_ne_zero R K v hπK) := by
  ext
  simp only [Units.val_mk0]
  exact IsScalarTower.algebraMap_apply R (Localization.AtPrime v.asIdeal) K ϖ

/-- **Uniformizer evaluation (right uniformizer)**: for $r \in R \setminus \mathfrak{p}$ and any
$\mathfrak{p}$-adic uniformizer $\varpi \in R$ ($v_{\mathfrak{p}}(\varpi) = \exp(-1)$),
$\partial_{\mathfrak{p}}^\times(\iota(r), \iota(\varpi)) = [\bar{r}]_{\mathfrak{p}}$. -/
theorem primeTameSymbol_notMem_uniformizer (v : IsDedekindDomain.HeightOneSpectrum R)
    {r ϖ : R} (hr : r ∉ v.asIdeal) (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ))
    (hrK : algebraMap R K r ≠ 0) (hπK : algebraMap R K ϖ ≠ 0) :
    primeTameSymbol R K v (Units.mk0 (algebraMap R K r) hrK)
      (Units.mk0 (algebraMap R K ϖ) hπK) = residueUnitOfNotMem R v hr := by
  have hirr : Irreducible (algebraMap R (Localization.AtPrime v.asIdeal) ϖ) :=
    v.irreducible_algebraMap_localizationAtPrime hϖ
  rw [primeTameSymbol_def, ← units_map_localization_eq_mk0 R K v hr hrK,
    units_mk0_eq_mk0_loc R K v hπK,
    TauCeti.tameSymbol_unit_irreducible (Localization.AtPrime v.asIdeal) K _ hirr
      (algebraMap_loc_ne_zero R K v hπK),
    residueUnitOfNotMem_def]

/-- **Uniformizer evaluation (left uniformizer)**: for a $\mathfrak{p}$-adic uniformizer
$\varpi \in R$ and $r \in R \setminus \mathfrak{p}$,
$\partial_{\mathfrak{p}}^\times(\iota(\varpi), \iota(r)) = [\bar{r}]_{\mathfrak{p}}^{-1}$. -/
theorem primeTameSymbol_uniformizer_notMem (v : IsDedekindDomain.HeightOneSpectrum R)
    {ϖ r : R} (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ)) (hr : r ∉ v.asIdeal)
    (hπK : algebraMap R K ϖ ≠ 0) (hrK : algebraMap R K r ≠ 0) :
    primeTameSymbol R K v (Units.mk0 (algebraMap R K ϖ) hπK)
      (Units.mk0 (algebraMap R K r) hrK) = (residueUnitOfNotMem R v hr)⁻¹ := by
  rw [primeTameSymbol_symm, primeTameSymbol_notMem_uniformizer R K v hr hϖ hrK hπK]

/-- **Uniformizer self-symbol**: for a $\mathfrak{p}$-adic uniformizer $\varpi \in R$,
$\partial_{\mathfrak{p}}^\times(\iota(\varpi), \iota(\varpi)) = -1$. -/
theorem primeTameSymbol_uniformizer_self (v : IsDedekindDomain.HeightOneSpectrum R)
    {ϖ : R} (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ)) (hπK : algebraMap R K ϖ ≠ 0) :
    primeTameSymbol R K v (Units.mk0 (algebraMap R K ϖ) hπK)
      (Units.mk0 (algebraMap R K ϖ) hπK) = -1 := by
  have hirr : Irreducible (algebraMap R (Localization.AtPrime v.asIdeal) ϖ) :=
    v.irreducible_algebraMap_localizationAtPrime hϖ
  rw [primeTameSymbol_def, units_mk0_eq_mk0_loc R K v hπK,
    TauCeti.tameSymbol_irreducible_self (Localization.AtPrime v.asIdeal) K hirr
      (algebraMap_loc_ne_zero R K v hπK)]
  ext
  simp

/-- Additive Milnor $K_2$ evaluation for $r \in R$ with $v_{\mathfrak{p}}(r) = 1$ and
$\mathfrak{p}$-adic uniformizer $\varpi \in R$. -/
theorem primeTameHom_symbol₂_of_intValuation_eq_one (v : IsDedekindDomain.HeightOneSpectrum R)
    {r ϖ : R} (hr : v.intValuation r = 1) (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ))
    (hrK : algebraMap R K r ≠ 0) (hπK : algebraMap R K ϖ ≠ 0) :
    primeTameHom R K v
      (MilnorKTheory.symbol₂ (Units.mk0 (algebraMap R K r) hrK)
        (Units.mk0 (algebraMap R K ϖ) hπK)) =
      Additive.ofMul (residueUnitOfNotMem R v (v.intValuation_eq_one_iff.mp hr)) := by
  rw [primeTameHom_symbol₂,
    primeTameSymbol_notMem_uniformizer R K v (v.intValuation_eq_one_iff.mp hr) hϖ hrK hπK]

/-- Additive Milnor $K_2$ evaluation on $\{\iota^\times(u), \iota(\varpi)\}$ for a global unit
$u \in R^\times$ and $\mathfrak{p}$-adic uniformizer $\varpi \in R$. -/
theorem primeTameHom_symbol₂_unit_uniformizer (v : IsDedekindDomain.HeightOneSpectrum R)
    (u : Rˣ) {ϖ : R} (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ))
    (hπK : algebraMap R K ϖ ≠ 0) :
    primeTameHom R K v
      (MilnorKTheory.symbol₂ (Units.map (algebraMap R K : R →* K) u)
        (Units.mk0 (algebraMap R K ϖ) hπK)) =
      Additive.ofMul (Units.map (Ideal.Quotient.mk v.asIdeal : R →* R ⧸ v.asIdeal) u) := by
  have hu_notMem : (u : R) ∉ v.asIdeal := notMem_of_isUnit R v u
  have huK : algebraMap R K (u : R) ≠ 0 := algebraMap_ne_zero_of_notMem R v hu_notMem
  have humk : Units.map (algebraMap R K : R →* K) u = Units.mk0 (algebraMap R K (u : R)) huK := by
    ext
    rfl
  rw [humk, primeTameHom_symbol₂, primeTameSymbol_notMem_uniformizer R K v hu_notMem hϖ huK hπK]
  congr 1
  ext
  rw [coe_residueUnitOfNotMem, Units.coe_map, MonoidHom.coe_ofClass]

/-- Additive Milnor $K_2$ evaluation on $\{\iota(\varpi), \iota^\times(u)\}$ for a
$\mathfrak{p}$-adic uniformizer $\varpi \in R$ and global unit $u \in R^\times$. -/
theorem primeTameHom_symbol₂_uniformizer_unit (v : IsDedekindDomain.HeightOneSpectrum R)
    {ϖ : R} (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ)) (hπK : algebraMap R K ϖ ≠ 0)
    (u : Rˣ) :
    primeTameHom R K v
      (MilnorKTheory.symbol₂ (Units.mk0 (algebraMap R K ϖ) hπK)
        (Units.map (algebraMap R K : R →* K) u)) =
      -Additive.ofMul (Units.map (Ideal.Quotient.mk v.asIdeal : R →* R ⧸ v.asIdeal) u) := by
  rw [primeTameHom_symbol₂_symm, primeTameHom_symbol₂_unit_uniformizer R K v u hϖ hπK]

/-- **Prime-element evaluation**: for $r \in R \setminus \mathfrak{p}$ and any prime element
$\varpi \in \mathfrak{p}$, $\partial_{\mathfrak{p}}^\times(\iota(r), \iota(\varpi)) =
[\bar{r}]_{\mathfrak{p}}$. -/
theorem primeTameSymbol_notMem_prime (v : IsDedekindDomain.HeightOneSpectrum R)
    {r ϖ : R} (hr : r ∉ v.asIdeal) (hϖ : Prime ϖ) (hv : ϖ ∈ v.asIdeal)
    (hrK : algebraMap R K r ≠ 0) (hπK : algebraMap R K ϖ ≠ 0) :
    primeTameSymbol R K v (Units.mk0 (algebraMap R K r) hrK)
      (Units.mk0 (algebraMap R K ϖ) hπK) = residueUnitOfNotMem R v hr := by
  have hirr : Irreducible (algebraMap R (Localization.AtPrime v.asIdeal) ϖ) :=
    v.irreducible_algebraMap_localizationAtPrime_of_prime hϖ hv
  rw [primeTameSymbol_def, ← units_map_localization_eq_mk0 R K v hr hrK,
    units_mk0_eq_mk0_loc R K v hπK,
    TauCeti.tameSymbol_unit_irreducible (Localization.AtPrime v.asIdeal) K _ hirr
      (algebraMap_loc_ne_zero R K v hπK),
    residueUnitOfNotMem_def]

/-- **Global unit paired with prime element**: for $u \in R^\times$ and any prime element
$\varpi \in \mathfrak{p}$, $\partial_{\mathfrak{p}}^\times(\iota^\times(u), \iota(\varpi))$ reduces
to $u \bmod \mathfrak{p}$. -/
theorem primeTameSymbol_unit_prime (v : IsDedekindDomain.HeightOneSpectrum R)
    (u : Rˣ) {ϖ : R} (hϖ : Prime ϖ) (hv : ϖ ∈ v.asIdeal) (hπK : algebraMap R K ϖ ≠ 0) :
    primeTameSymbol R K v (Units.map (algebraMap R K : R →* K) u)
      (Units.mk0 (algebraMap R K ϖ) hπK) =
      Units.map (Ideal.Quotient.mk v.asIdeal : R →* R ⧸ v.asIdeal) u := by
  have hu_notMem : (u : R) ∉ v.asIdeal := notMem_of_isUnit R v u
  have huK : algebraMap R K (u : R) ≠ 0 := algebraMap_ne_zero_of_notMem R v hu_notMem
  have humk : Units.map (algebraMap R K : R →* K) u = Units.mk0 (algebraMap R K (u : R)) huK := by
    ext
    rfl
  rw [humk, primeTameSymbol_notMem_prime R K v hu_notMem hϖ hv huK hπK]
  ext
  rw [coe_residueUnitOfNotMem, Units.coe_map, MonoidHom.coe_ofClass]

/-- Surjectivity of `primeTameSymbol R K v` paired against a uniformizer onto
$(R / \mathfrak{p})^\times$. -/
theorem primeTameSymbol_surjective_left (v : IsDedekindDomain.HeightOneSpectrum R) :
    ∃ b : Kˣ, Function.Surjective (fun a : Kˣ ↦ primeTameSymbol R K v a b) := by
  obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hπK : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ0
  refine ⟨Units.mk0 (algebraMap R K ϖ) hπK, fun ξ ↦ ?_⟩
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ξ : R ⧸ v.asIdeal)
  have hr_notMem : r ∉ v.asIdeal := by
    intro hmem
    have h0 : (ξ : R ⧸ v.asIdeal) = 0 := by
      rw [← hr, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    exact ξ.ne_zero h0
  have hrK : algebraMap R K r ≠ 0 := algebraMap_ne_zero_of_notMem R v hr_notMem
  refine ⟨Units.mk0 (algebraMap R K r) hrK, ?_⟩
  dsimp only
  rw [primeTameSymbol_notMem_uniformizer R K v hr_notMem hϖ hrK hπK, residueUnitOfNotMem_eq_iff]
  exact hr

/-- **Surjectivity of `primeTameHom` at every height-one prime**: for any Dedekind domain $R$ with
fraction field $K$ and any height-one prime `v`, $\partial_{\mathfrak{p}} : K_2^{\mathrm{M}}(K)
\to \mathrm{Additive}((R / \mathfrak{p})^\times)$ is surjective. -/
theorem primeTameHom_surjective (v : IsDedekindDomain.HeightOneSpectrum R) :
    Function.Surjective (primeTameHom R K v) := by
  intro y
  obtain ⟨m, hm⟩ :=
    MilnorKTheory.tameHom_surjective (Localization.AtPrime v.asIdeal) K
      ((primeResidueUnitsEquiv R v).symm (Additive.toMul y))
  refine ⟨Multiplicative.toAdd m, ?_⟩
  rw [primeTameHom_def, ofAdd_toAdd, hm, MulEquiv.apply_symm_apply, ofMul_toMul]

end PrimeTameHom

/-! ### Rational Prime Specializations and Concrete Non-Vacuity Evaluations ($p = 2, 3, 5, 7$) -/

section RationalExamples

/-- The height-one prime ideal $(p) \in \mathrm{Spec}^1(\mathbb{Z})$ attached to a prime natural
number $p$. -/
def intHeightOnePrime (p : ℕ) (hp : Nat.Prime p) : IsDedekindDomain.HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  ne_bot := mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hp.ne_zero)

/-- The underlying ideal of `intHeightOnePrime p hp` is `Ideal.span {(p : ℤ)}`. -/
@[simp]
theorem intHeightOnePrime_asIdeal (p : ℕ) (hp : Nat.Prime p) :
    (intHeightOnePrime p hp).asIdeal = Ideal.span {(p : ℤ)} := by
  rfl

/-- Canonical ring isomorphism $(\mathbb{Z} / (p)) \simeq_{+\ast} \mathrm{ZMod}\ p$ for
`intHeightOnePrime p hp`. -/
def intPrimeResidueEquivZMod (p : ℕ) (hp : Nat.Prime p) :
    (ℤ ⧸ (intHeightOnePrime p hp).asIdeal) ≃+* ZMod p :=
  Int.quotientSpanNatEquivZMod p

/-- Canonical unit-group isomorphism
$(\mathbb{Z} / (p))^\times \simeq_\ast (\mathrm{ZMod}\ p)^\times$ for `intHeightOnePrime p hp`. -/
def intPrimeResidueUnitsEquivZMod (p : ℕ) (hp : Nat.Prime p) :
    (ℤ ⧸ (intHeightOnePrime p hp).asIdeal)ˣ ≃* (ZMod p)ˣ :=
  Units.mapEquiv (intPrimeResidueEquivZMod p hp).toMulEquiv

/-- Action of `intPrimeResidueEquivZMod p hp` on an integer quotient class $a + (p)$. -/
theorem intPrimeResidueEquivZMod_mk (p : ℕ) (hp : Nat.Prime p) (a : ℤ) :
    intPrimeResidueEquivZMod p hp (Ideal.Quotient.mk (intHeightOnePrime p hp).asIdeal a) =
      (a : ZMod p) :=
  RingHom.congr_fun (Int.quotientSpanNatEquivZMod_comp_Quotient_mk p) a

/-- Coercion of `intPrimeResidueUnitsEquivZMod p hp u` to `ZMod p`. -/
@[simp]
theorem coe_intPrimeResidueUnitsEquivZMod (p : ℕ) (hp : Nat.Prime p)
    (u : (ℤ ⧸ (intHeightOnePrime p hp).asIdeal)ˣ) :
    (intPrimeResidueUnitsEquivZMod p hp u : ZMod p) =
      intPrimeResidueEquivZMod p hp (u : ℤ ⧸ (intHeightOnePrime p hp).asIdeal) := by
  rfl

/-- Concrete evaluation of `primeResidueRingEquiv` on $\mathbb{Z}$ at $(3)$: the local residue of
$2$ maps to a non-identity residue class in $\mathbb{Z} / (3)$. -/
theorem primeResidueRingEquiv_int_three_two_ne_one :
    primeResidueRingEquiv ℤ (intHeightOnePrime 3 Nat.prime_three)
      (IsLocalRing.residue (Localization.AtPrime (intHeightOnePrime 3 Nat.prime_three).asIdeal)
        (algebraMap ℤ (Localization.AtPrime (intHeightOnePrime 3 Nat.prime_three).asIdeal) 2)) ≠
      1 := by
  rw [primeResidueRingEquiv_residue_algebraMap]
  intro h
  have h1 := congrArg (intPrimeResidueEquivZMod 3 Nat.prime_three) h
  rw [intPrimeResidueEquivZMod_mk, map_one] at h1
  revert h1
  decide

/-- Concrete evaluation of `primeResidueRingEquiv` on $\mathbb{Z}$ at $(5)$: the local residue of
$2$ maps to a non-identity residue class in $\mathbb{Z} / (5)$. -/
theorem primeResidueRingEquiv_int_five_two_ne_one :
    primeResidueRingEquiv ℤ (intHeightOnePrime 5 (by decide))
      (IsLocalRing.residue (Localization.AtPrime (intHeightOnePrime 5 (by decide)).asIdeal)
        (algebraMap ℤ (Localization.AtPrime (intHeightOnePrime 5 (by decide)).asIdeal) 2)) ≠
      1 := by
  rw [primeResidueRingEquiv_residue_algebraMap]
  intro h
  have h1 := congrArg (intPrimeResidueEquivZMod 5 (by decide)) h
  rw [intPrimeResidueEquivZMod_mk, map_one] at h1
  revert h1
  decide

/-- Concrete evaluation of `primeResidueUnitsEquiv` on $\mathbb{Z}$ at $(3)$: $-1$ is a nontrivial
residue unit. -/
theorem primeResidueUnitsEquiv_int_three_neg_one_ne_one :
    primeResidueUnitsEquiv ℤ (intHeightOnePrime 3 Nat.prime_three) (-1) ≠ 1 := by
  intro h
  have hval := congrArg (fun u : (ℤ ⧸ (intHeightOnePrime 3 Nat.prime_three).asIdeal)ˣ ↦
    intPrimeResidueEquivZMod 3 Nat.prime_three (u : _)) h
  rw [coe_primeResidueUnitsEquiv, Units.val_neg, Units.val_one, map_neg, map_one, map_neg,
    map_one] at hval
  revert hval
  decide

/-- Concrete evaluation of `primeResidueUnitsEquiv` on $\mathbb{Z}$ at $(5)$: $-1$ is a nontrivial
residue unit. -/
theorem primeResidueUnitsEquiv_int_five_neg_one_ne_one :
    primeResidueUnitsEquiv ℤ (intHeightOnePrime 5 (by decide)) (-1) ≠ 1 := by
  intro h
  have hval := congrArg (fun u : (ℤ ⧸ (intHeightOnePrime 5 (by decide)).asIdeal)ˣ ↦
    intPrimeResidueEquivZMod 5 (by decide) (u : _)) h
  rw [coe_primeResidueUnitsEquiv, Units.val_neg, Units.val_one, map_neg, map_one, map_neg,
    map_one] at hval
  revert hval
  decide

/-- An integer $a \in \mathbb{Z}$ lies outside `intHeightOnePrime p hp` iff $p \nmid a$. -/
theorem int_notMem_intHeightOnePrime_iff (p : ℕ) (hp : Nat.Prime p) (a : ℤ) :
    a ∉ (intHeightOnePrime p hp).asIdeal ↔ ¬ ((p : ℤ) ∣ a) := by
  rw [intHeightOnePrime_asIdeal, Ideal.mem_span_singleton]

/-- Concrete evaluation of `residueUnitOfNotMem` on $\mathbb{Z}$ at $(3)$ for $r = 2$. -/
theorem residueUnitOfNotMem_int_three_two_ne_one :
    residueUnitOfNotMem ℤ (intHeightOnePrime 3 Nat.prime_three)
      ((int_notMem_intHeightOnePrime_iff 3 Nat.prime_three 2).mpr (by omega)) ≠ 1 := by
  intro h
  have hval := congrArg (fun u : (ℤ ⧸ (intHeightOnePrime 3 Nat.prime_three).asIdeal)ˣ ↦
    intPrimeResidueEquivZMod 3 Nat.prime_three (u : _)) h
  rw [coe_residueUnitOfNotMem, intPrimeResidueEquivZMod_mk, Units.val_one, map_one] at hval
  revert hval
  decide

/-- Concrete evaluation of `residueUnitOfNotMem` on $\mathbb{Z}$ at $(5)$ for $r = 2$. -/
theorem residueUnitOfNotMem_int_five_two_ne_one :
    residueUnitOfNotMem ℤ (intHeightOnePrime 5 (by decide))
      ((int_notMem_intHeightOnePrime_iff 5 (by decide) 2).mpr (by omega)) ≠ 1 := by
  intro h
  have hval := congrArg (fun u : (ℤ ⧸ (intHeightOnePrime 5 (by decide)).asIdeal)ˣ ↦
    intPrimeResidueEquivZMod 5 (by decide) (u : _)) h
  rw [coe_residueUnitOfNotMem, intPrimeResidueEquivZMod_mk, Units.val_one, map_one] at hval
  revert hval
  decide

/-- Normalized $p$-adic order of $(p : \mathbb{Q}^\times)$ at `intHeightOnePrime p hp` is $1$. -/
@[simp]
theorem primeAddVal_rat_prime_self (p : ℕ) (hp : Nat.Prime p) :
    primeAddVal ℤ (intHeightOnePrime p hp)
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) = 1 := by
  have hpQ : algebraMap ℤ ℚ (p : ℤ) ≠ 0 := by
    rw [eq_intCast, Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hmk :
      Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) =
        Units.mk0 (algebraMap ℤ ℚ (p : ℤ)) hpQ := by
    ext
    simp
  have hmem : (p : ℤ) ∈ (intHeightOnePrime p hp).asIdeal :=
    Ideal.subset_span (Set.mem_singleton (p : ℤ))
  rw [hmk]
  exact primeAddVal_of_prime_mem ℤ (intHeightOnePrime p hp)
    (Nat.prime_iff_prime_int.mp hp) hmem hpQ

/-- Normalized $p$-adic order of any nonzero integer $a \in \mathbb{Z}$ not divisible by $p$
equals $0$. -/
theorem primeAddVal_rat_of_not_dvd (p : ℕ) (hp : Nat.Prime p) {a : ℤ}
    (ha0 : (a : ℚ) ≠ 0) (hdvd : ¬ ((p : ℤ) ∣ a)) :
    primeAddVal ℤ (intHeightOnePrime p hp) (Units.mk0 (a : ℚ) ha0) = 0 := by
  have haQ : algebraMap ℤ ℚ a ≠ 0 := by
    rwa [eq_intCast]
  have hmk : Units.mk0 (a : ℚ) ha0 = Units.mk0 (algebraMap ℤ ℚ a) haQ := by
    ext
    simp
  rw [hmk]
  exact primeAddVal_of_notMem ℤ (intHeightOnePrime p hp)
    ((int_notMem_intHeightOnePrime_iff p hp a).mpr hdvd) haQ

/-- Closed ZMod formula for the rational prime tame symbol $\partial_{(p)}^\times(a, p)$ when
$p \nmid a$: its image in `ZMod p` equals `(a : ZMod p)`. -/
theorem primeTameSymbol_rat_int_prime (p : ℕ) (hp : Nat.Prime p) {a : ℤ}
    (ha0 : (a : ℚ) ≠ 0) (hdvd : ¬ ((p : ℤ) ∣ a)) :
    (intPrimeResidueUnitsEquivZMod p hp
      (primeTameSymbol ℤ ℚ (intHeightOnePrime p hp) (Units.mk0 (a : ℚ) ha0)
        (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))) : ZMod p) =
      (a : ZMod p) := by
  have ha_notMem : a ∉ (intHeightOnePrime p hp).asIdeal :=
    (int_notMem_intHeightOnePrime_iff p hp a).mpr hdvd
  have haQ : algebraMap ℤ ℚ a ≠ 0 := by
    rwa [eq_intCast]
  have hpQ : algebraMap ℤ ℚ (p : ℤ) ≠ 0 := by
    rw [eq_intCast, Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hmka : Units.mk0 (a : ℚ) ha0 = Units.mk0 (algebraMap ℤ ℚ a) haQ := by
    ext
    simp
  have hmkp :
      Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) =
        Units.mk0 (algebraMap ℤ ℚ (p : ℤ)) hpQ := by
    ext
    simp
  have hp_mem : (p : ℤ) ∈ (intHeightOnePrime p hp).asIdeal :=
    Ideal.subset_span (Set.mem_singleton (p : ℤ))
  rw [hmka, hmkp, primeTameSymbol_notMem_prime ℤ ℚ (intHeightOnePrime p hp) ha_notMem
      (Nat.prime_iff_prime_int.mp hp) hp_mem haQ hpQ,
    coe_intPrimeResidueUnitsEquivZMod, coe_residueUnitOfNotMem, intPrimeResidueEquivZMod_mk]

private lemma primeTameHom_rat_int_prime_ne_zero_of_zmod_ne_one (p : ℕ) (hp : Nat.Prime p)
    {a : ℤ} (ha0 : (a : ℚ) ≠ 0) (hdvd : ¬ ((p : ℤ) ∣ a)) (hne1 : (a : ZMod p) ≠ 1) :
    primeTameHom ℤ ℚ (intHeightOnePrime p hp)
      (MilnorKTheory.symbol₂ (Units.mk0 (a : ℚ) ha0)
        (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))) ≠ 0 := by
  rw [primeTameHom_symbol₂]
  intro h0
  have h1 : primeTameSymbol ℤ ℚ (intHeightOnePrime p hp) (Units.mk0 (a : ℚ) ha0)
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) = 1 :=
    Additive.ofMul.injective h0
  have hz := primeTameSymbol_rat_int_prime p hp ha0 hdvd
  rw [h1, map_one, Units.val_one] at hz
  exact hne1 hz.symm

private lemma primeTameSymbol_rat_unramified_eq_one (p : ℕ) (hp : Nat.Prime p) {a b : ℤ}
    (ha0 : (a : ℚ) ≠ 0) (hb0 : (b : ℚ) ≠ 0)
    (hda : ¬ ((p : ℤ) ∣ a)) (hdb : ¬ ((p : ℤ) ∣ b)) :
    primeTameSymbol ℤ ℚ (intHeightOnePrime p hp)
      (Units.mk0 (a : ℚ) ha0) (Units.mk0 (b : ℚ) hb0) = 1 := by
  have haQ : algebraMap ℤ ℚ a ≠ 0 := by
    rwa [eq_intCast]
  have hbQ : algebraMap ℤ ℚ b ≠ 0 := by
    rwa [eq_intCast]
  have hmka : Units.mk0 (a : ℚ) ha0 = Units.mk0 (algebraMap ℤ ℚ a) haQ := by
    ext
    simp
  have hmkb : Units.mk0 (b : ℚ) hb0 = Units.mk0 (algebraMap ℤ ℚ b) hbQ := by
    ext
    simp
  rw [hmka, hmkb]
  exact primeTameSymbol_of_notMem ℤ ℚ (intHeightOnePrime p hp)
    ((int_notMem_intHeightOnePrime_iff p hp a).mpr hda)
    ((int_notMem_intHeightOnePrime_iff p hp b).mpr hdb) haQ hbQ

/-- At $p = 3$, $\partial_{(3)}^\times(2, 3)$ reduces to $2 \in \mathrm{ZMod}\ 3$. -/
theorem primeTameSymbol_rat_two_three_at_three_val :
    (intPrimeResidueUnitsEquivZMod 3 Nat.prime_three
      (primeTameSymbol ℤ ℚ (intHeightOnePrime 3 Nat.prime_three)
        (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num))) : ZMod 3) = 2 := by
  have h := primeTameSymbol_rat_int_prime 3 Nat.prime_three (a := 2) (by norm_num) (by omega)
  norm_num at h ⊢
  exact h

/-- At $p = 3$, $\partial_{(3)}^\times(2, 3) \neq 1$ in $(\mathbb{Z} / (3))^\times$. -/
theorem primeTameSymbol_rat_two_three_at_three_ne_one :
    primeTameSymbol ℤ ℚ (intHeightOnePrime 3 Nat.prime_three)
      (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num)) ≠ 1 := by
  intro h1
  have hz := primeTameSymbol_rat_two_three_at_three_val
  rw [h1, map_one, Units.val_one] at hz
  revert hz
  decide

/-- At $p = 3$, $\partial_{(3)}(\{2, 3\}) \neq 0$ in
$\mathrm{Additive}((\mathbb{Z} / (3))^\times)$. -/
theorem primeTameHom_rat_two_three_at_three_ne_zero :
    primeTameHom ℤ ℚ (intHeightOnePrime 3 Nat.prime_three)
      (MilnorKTheory.symbol₂ (Units.mk0 (2 : ℚ) (by norm_num))
        (Units.mk0 (3 : ℚ) (by norm_num))) ≠ 0 := by
  have h := primeTameHom_rat_int_prime_ne_zero_of_zmod_ne_one 3 Nat.prime_three (a := 2)
    (by norm_num) (by omega) (by decide)
  norm_num at h ⊢
  exact h

/-- At $p = 3$, $\partial_{(3)}^\times(-1, 3) = -1$ in $(\mathbb{Z} / (3))^\times$. -/
theorem primeTameSymbol_rat_neg_one_three_at_three :
    primeTameSymbol ℤ ℚ (intHeightOnePrime 3 Nat.prime_three)
      (-1 : ℚˣ) (Units.mk0 (3 : ℚ) (by norm_num)) = -1 := by
  have hord :
      primeAddVal ℤ (intHeightOnePrime 3 Nat.prime_three)
        (Units.mk0 (3 : ℚ) (by norm_num)) = 1 := by
    have h3 := primeAddVal_rat_prime_self 3 Nat.prime_three
    norm_num at h3 ⊢
    exact h3
  rw [primeTameSymbol_neg_one_left, hord, zpow_one]

/-- At $p = 3$, $\partial_{(3)}^\times(-1, 3) \neq 1$ in $(\mathbb{Z} / (3))^\times$. -/
theorem primeTameSymbol_rat_neg_one_three_at_three_ne_one :
    primeTameSymbol ℤ ℚ (intHeightOnePrime 3 Nat.prime_three)
      (-1 : ℚˣ) (Units.mk0 (3 : ℚ) (by norm_num)) ≠ 1 := by
  rw [primeTameSymbol_rat_neg_one_three_at_three]
  intro h
  have hval := congrArg (fun u : (ℤ ⧸ (intHeightOnePrime 3 Nat.prime_three).asIdeal)ˣ ↦
    intPrimeResidueEquivZMod 3 Nat.prime_three (u : _)) h
  rw [Units.val_neg, Units.val_one, map_neg, map_one] at hval
  revert hval
  decide

/-- At $p = 3$, $\partial_{(3)}(\{-1, 3\}) \neq 0$. -/
theorem primeTameHom_rat_neg_one_three_at_three_ne_zero :
    primeTameHom ℤ ℚ (intHeightOnePrime 3 Nat.prime_three)
      (MilnorKTheory.symbol₂ (-1 : ℚˣ) (Units.mk0 (3 : ℚ) (by norm_num))) ≠ 0 := by
  rw [primeTameHom_symbol₂]
  intro h0
  exact primeTameSymbol_rat_neg_one_three_at_three_ne_one (Additive.ofMul.injective h0)

/-- At $p = 3$, $\partial_{(3)}^\times(5, 7) = 1$ since $5, 7 \notin (3)$. -/
theorem primeTameSymbol_rat_five_seven_at_three :
    primeTameSymbol ℤ ℚ (intHeightOnePrime 3 Nat.prime_three)
      (Units.mk0 (5 : ℚ) (by norm_num)) (Units.mk0 (7 : ℚ) (by norm_num)) = 1 := by
  have h := primeTameSymbol_rat_unramified_eq_one 3 Nat.prime_three (a := 5) (b := 7)
    (by norm_num) (by norm_num) (by omega) (by omega)
  norm_num at h ⊢
  exact h

/-- At $p = 3$, $\partial_{(3)}(\{5, 7\}) = 0$. -/
theorem primeTameHom_rat_five_seven_at_three_eq_zero :
    primeTameHom ℤ ℚ (intHeightOnePrime 3 Nat.prime_three)
      (MilnorKTheory.symbol₂ (Units.mk0 (5 : ℚ) (by norm_num))
        (Units.mk0 (7 : ℚ) (by norm_num))) = 0 := by
  rw [primeTameHom_symbol₂, primeTameSymbol_rat_five_seven_at_three, ofMul_one]

/-- At $p = 5$, $\partial_{(5)}(\{2, 5\}) \neq 0$ since $2 \not\equiv 1 \pmod 5$. -/
theorem primeTameHom_rat_two_five_at_five_ne_zero :
    primeTameHom ℤ ℚ (intHeightOnePrime 5 (by decide))
      (MilnorKTheory.symbol₂ (Units.mk0 (2 : ℚ) (by norm_num))
        (Units.mk0 (5 : ℚ) (by norm_num))) ≠ 0 := by
  have h := primeTameHom_rat_int_prime_ne_zero_of_zmod_ne_one 5 (by decide) (a := 2)
    (by norm_num) (by omega) (by decide)
  norm_num at h ⊢
  exact h

/-- At $p = 7$, $\partial_{(7)}(\{3, 7\}) \neq 0$ since $3 \not\equiv 1 \pmod 7$. -/
theorem primeTameHom_rat_three_seven_at_seven_ne_zero :
    primeTameHom ℤ ℚ (intHeightOnePrime 7 (by decide))
      (MilnorKTheory.symbol₂ (Units.mk0 (3 : ℚ) (by norm_num))
        (Units.mk0 (7 : ℚ) (by norm_num))) ≠ 0 := by
  have h := primeTameHom_rat_int_prime_ne_zero_of_zmod_ne_one 7 (by decide) (a := 3)
    (by norm_num) (by omega) (by decide)
  norm_num at h ⊢
  exact h

/-- At $p = 2$, $\partial_{(2)}(\{3, 5\}) = 0$ since $3, 5 \notin (2)$ are $2$-adic units. -/
theorem primeTameHom_rat_three_five_at_two_eq_zero :
    primeTameHom ℤ ℚ (intHeightOnePrime 2 Nat.prime_two)
      (MilnorKTheory.symbol₂ (Units.mk0 (3 : ℚ) (by norm_num))
        (Units.mk0 (5 : ℚ) (by norm_num))) = 0 := by
  have h := primeTameSymbol_rat_unramified_eq_one 2 Nat.prime_two (a := 3) (b := 5)
    (by norm_num) (by norm_num) (by omega) (by omega)
  norm_num at h
  rw [primeTameHom_symbol₂, h, ofMul_one]

/-- At $p = 2$, $\partial_{(2)}(\{-1, 2\}) = 0$ because $(-1 : \mathbb{Q}) + 2 = 1$ gives the
Steinberg identity $\{-1, 2\} = 0$ in $K_2^{\mathrm{M}}(\mathbb{Q})$. -/
theorem primeTameHom_rat_neg_one_two_at_two_eq_zero :
    primeTameHom ℤ ℚ (intHeightOnePrime 2 Nat.prime_two)
      (MilnorKTheory.symbol₂ (-1 : ℚˣ) (Units.mk0 (2 : ℚ) (by norm_num))) = 0 := by
  have hst : MilnorKTheory.symbol₂ (-1 : ℚˣ) (Units.mk0 (2 : ℚ) (by norm_num)) = 0 :=
    MilnorKTheory.symbol₂_eq_zero_of_add_eq_one (by norm_num)
  rw [hst, map_zero]

end RationalExamples

end PaperLib.Algebra.KTheory.DedekindTame
