module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.ColemanNormBasis
public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.FormalGroupTower
public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.FormalTranslation

import Mathlib.Algebra.BigOperators.Field
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Coleman Multiplicative Norm and Additive Trace Operators on Power Series Rings

Over a finite unramified extension `K / K₀` of nonarchimedean local fields and a Frobenius series
`f ∈ 𝒪[K₀]⟦T⟧` for a uniformizer `π : 𝒪[K₀]` (`CharP 𝓀[K₀] p`, `Nat.card 𝓀[K₀] = p ^ r`), this
module constructs under standard Lean axioms:

1. **Unramified Frobenius on power series (`frobeniusPowerSeries`, `frobeniusPowerSeriesUnits`)**:
   coefficientwise arithmetic Frobenius `g ↦ g^φ` on `𝒪[K]⟦T⟧` and `𝒪[K]⟦T⟧ˣ`.
2. **Coleman multiplicative norm and trace operators (`colemanNorm`, `colemanNormUnits`,
   `colemanTrace`)**: the norm `N_f : 𝒪[K]⟦T⟧ →* 𝒪[K]⟦T⟧` (restricting to `𝒪[K]⟦T⟧ˣ`), trace
   `Tr_f : 𝒪[K]⟦T⟧ →ₗ[𝒪[K]] 𝒪[K]⟦T⟧`, Frobenius commutation, and `N_f g ≡ g^φ (mod π)`.
3. **Product and sum formulas over `Λ_π`**:
   `(N_f g)(f(T)) = ∏_{ω ∈ Λ_π} g(T +_F ω)` and `(Tr_f h)(f(T)) = ∑_{ω ∈ Λ_π} h(T +_F ω)`
   over `𝒪[K₁]`, proved via Galois theory of the fraction-field extension.

## Main definitions

* `PaperLib.LubinTate.frobeniusPowerSeries` and `PaperLib.LubinTate.frobeniusPowerSeriesUnits`:
  coefficientwise arithmetic Frobenius `g ↦ g^φ` on `𝒪[K]⟦T⟧` and `𝒪[K]⟦T⟧ˣ`.
* `PaperLib.LubinTate.colemanNorm` and `PaperLib.LubinTate.colemanNormUnits`: Coleman's
  multiplicative norm operator `N_f` on `𝒪[K]⟦T⟧` and `𝒪[K]⟦T⟧ˣ`.
* `PaperLib.LubinTate.colemanTrace`: Coleman's `𝒪[K]`-linear additive trace `Tr_f` on `𝒪[K]⟦T⟧`.

## Main results

* `PaperLib.LubinTate.map_algebraMap_f_constantCoeff` and
  `PaperLib.LubinTate.map_residue_map_algebraMap_f`: constant-coefficient vanishing and residue
  reduction of base-changed Frobenius series.
* `PaperLib.LubinTate.frobeniusPowerSeries_map_algebraMap`,
  `PaperLib.LubinTate.frobeniusPowerSeries_subst`, and
  `PaperLib.LubinTate.frobeniusPowerSeries_map_residue`: base-change invariance, substitution
  compatibility, and residue reduction of `frobeniusPowerSeries`.
* `PaperLib.LubinTate.colemanNorm_subst`, `PaperLib.LubinTate.colemanTrace_subst`,
  `PaperLib.LubinTate.colemanNorm_subst_f`, `PaperLib.LubinTate.colemanNorm_C`, and
  `PaperLib.LubinTate.colemanTrace_subst_f`: defining substitution identities and base-ring laws.
* `PaperLib.LubinTate.colemanNorm_map_residue`, `PaperLib.LubinTate.isUnit_colemanNorm_iff`,
  `PaperLib.LubinTate.colemanTrace_map_residue`,
  `PaperLib.LubinTate.colemanNorm_sub_frobeniusPowerSeries_mem`, and
  `PaperLib.LubinTate.colemanNormUnits_div_frobenius_mod`: residue reductions, unit
  characterization, and `N_f(g) ≡ g^φ (mod π)`.
* `PaperLib.LubinTate.colemanNorm_frobeniusPowerSeries` and
  `PaperLib.LubinTate.colemanTrace_frobeniusPowerSeries`: commutation of `colemanNorm` and
  `colemanTrace` with arithmetic Frobenius.
* `PaperLib.LubinTate.colemanNorm_subst_f_eq_prod_translateSeries` and
  `PaperLib.LubinTate.colemanTrace_subst_f_eq_sum_translateSeries`: product and sum formulas over
  `Λ_π` in `𝒪[divisionField K T 1]⟦T⟧`.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Filter Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped BigOperators IntermediateField PowerSeries.WithPiTopology Topology

namespace PaperLib.LubinTate

/-! ### 1. Residue characteristic, unramified Frobenius, and `colemanNorm` / `colemanTrace` -/

section NormAndTraceDefs

private lemma charP_residueField_of_isUnramified {K₀ K : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p : ℕ} [Fact p.Prime]
    (hchar : CharP 𝓀[K₀] p) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K] :
    CharP 𝓀[K] p := by
  have hp_mem₀ : (p : 𝒪[K₀]) ∈ 𝓂[K₀] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hp_val₀ : valuation K₀ ((p : 𝒪[K₀]) : K₀) < 1 :=
    (valuation K₀).mem_maximalIdeal_iff.1 hp_mem₀
  have hp_val : valuation K (algebraMap 𝒪[K₀] 𝒪[K] (p : 𝒪[K₀]) : K) < 1 := by
    change valuation K (algebraMap K₀ K ((p : 𝒪[K₀]) : K₀)) < 1
    exact (ValuativeExtension.valuation_algebraMap_lt_one_iff (A := K₀) (B := K) _).2 hp_val₀
  have hp_mem : (p : 𝒪[K]) ∈ 𝓂[K] :=
    (valuation K).mem_maximalIdeal_iff.2 (by simpa using hp_val)
  have hp0 : (p : 𝓀[K]) = 0 := by
    simpa using (IsLocalRing.residue_eq_zero_iff (p : 𝒪[K])).2 hp_mem
  refine ⟨fun n ↦ ?_⟩
  constructor
  · intro hn
    by_contra hndvd
    have hcop : IsCoprime (p : ℤ) (n : ℤ) :=
      Int.isCoprime_iff_nat_coprime.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hndvd)
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : ((a * (p : ℤ) + b * (n : ℤ) : ℤ) : 𝓀[K]) = (1 : 𝓀[K]) := by
      rw [hab, Int.cast_one]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hp0, hn, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  · rintro ⟨k, rfl⟩
    simp [hp0]

private lemma pos_of_natCard_eq_pow {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    (hcard : Nat.card 𝓀[K₀] = p ^ r) : 0 < r := by
  have _ : Finite 𝓀[K₀] := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact (pow_pos (Fact.out : p.Prime).pos r).ne')
  let _ : Fintype 𝓀[K₀] := Fintype.ofFinite _
  have h1 : 1 < p ^ r := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at h1

private lemma two_le_pow_of_natCard {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    (hcard : Nat.card 𝓀[K₀] = p ^ r) : 2 ≤ p ^ r := by
  have hr := pos_of_natCard_eq_pow hcard
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact hp2.trans (Nat.le_self_pow hr.ne' p)

/-- Base-changing a Frobenius series `f ∈ 𝒪[K₀]⟦T⟧` to `𝒪[L]⟦T⟧` preserves zero constant
coefficient. -/
theorem map_algebraMap_f_constantCoeff {K₀ L : Type*} [Field K₀] [ValuativeRel K₀]
    {p r : ℕ} {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [Field L] [ValuativeRel L]
    [Algebra K₀ L] [ValuativeExtension K₀ L] :
    (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[L])).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, f.zero_constantCoeff, map_zero]

/-- Base-changing a Frobenius series `f ∈ 𝒪[K₀]⟦T⟧` to `𝒪[L]⟦T⟧` reduces to `T ^ (p ^ r)` modulo
the maximal ideal `𝓂[L]`. -/
theorem map_residue_map_algebraMap_f {K₀ L : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    (hπ : Irreducible π) (f : FrobeniusSeries p r π) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K₀ L]
    [ValuativeExtension K₀ L] :
    (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[L])).map (IsLocalRing.residue 𝒪[L]) =
      PowerSeries.X ^ (p ^ r) := by
  have hpi_mem : algebraMap 𝒪[K₀] 𝒪[L] π ∈ 𝓂[L] := by
    refine (valuation L).mem_maximalIdeal_iff.2 ?_
    change valuation L (algebraMap K₀ L (π : K₀)) < 1
    rw [ValuativeExtension.valuation_algebraMap_lt_one_iff]
    exact (valuation K₀).mem_maximalIdeal_iff.1
      ((IsLocalRing.mem_maximalIdeal π).2 (mem_nonunits_iff.2 hπ.not_isUnit))
  ext k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  obtain ⟨c, hc⟩ := f.dvd_coeff_sub_X_pow k
  have hc' : PowerSeries.coeff k f.toPowerSeries -
      PowerSeries.coeff k (PowerSeries.X ^ (p ^ r) : PowerSeries 𝒪[K₀]) = π * c := by
    simpa [map_sub] using hc
  have hsub := congrArg (algebraMap 𝒪[K₀] 𝒪[L]) hc'
  rw [map_sub, map_mul] at hsub
  have hmem : algebraMap 𝒪[K₀] 𝒪[L] (PowerSeries.coeff k f.toPowerSeries) -
      algebraMap 𝒪[K₀] 𝒪[L] (PowerSeries.coeff k (PowerSeries.X ^ (p ^ r))) ∈ 𝓂[L] := by
    rw [hsub]
    exact Ideal.mul_mem_right _ _ hpi_mem
  have h0 := (IsLocalRing.residue_eq_zero_iff _).2 hmem
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

/-- The arithmetic Frobenius automorphism on `𝒪[K]⟦T⟧` induced coefficientwise by
`unramifiedFrobenius K₀ K` for a finite unramified extension `K / K₀`. -/
@[expose] noncomputable def frobeniusPowerSeries (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    PowerSeries 𝒪[K] ≃ₐ[𝒪[K₀]] PowerSeries 𝒪[K] where
  toFun := PowerSeries.map (unramifiedFrobenius K₀ K).toRingHom
  invFun := PowerSeries.map (unramifiedFrobenius K₀ K).symm.toRingHom
  left_inv g := by
    ext n
    simp [PowerSeries.coeff_map]
  right_inv g := by
    ext n
    simp [PowerSeries.coeff_map]
  map_mul' g₁ g₂ := map_mul (PowerSeries.map (unramifiedFrobenius K₀ K).toRingHom) g₁ g₂
  map_add' g₁ g₂ := map_add (PowerSeries.map (unramifiedFrobenius K₀ K).toRingHom) g₁ g₂
  commutes' a := by
    ext n
    rw [PowerSeries.coeff_map, IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[K] (PowerSeries 𝒪[K])]
    have halg : algebraMap 𝒪[K] (PowerSeries 𝒪[K]) (algebraMap 𝒪[K₀] 𝒪[K] a) =
        PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] a) := rfl
    rw [halg, PowerSeries.coeff_C]
    split_ifs <;> simp

/-- Evaluation formula for `frobeniusPowerSeries` as `PowerSeries.map` of
`unramifiedFrobenius K₀ K`. -/
theorem frobeniusPowerSeries_apply (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g : PowerSeries 𝒪[K]) :
    frobeniusPowerSeries K₀ K g = PowerSeries.map (unramifiedFrobenius K₀ K).toRingHom g := rfl

/-- Evaluation formula for `(frobeniusPowerSeries K₀ K).symm` as `PowerSeries.map` of
`(unramifiedFrobenius K₀ K).symm`. -/
theorem frobeniusPowerSeries_symm_apply (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g : PowerSeries 𝒪[K]) :
    (frobeniusPowerSeries K₀ K).symm g =
      PowerSeries.map (unramifiedFrobenius K₀ K).symm.toRingHom g := rfl

/-- Coefficients of `frobeniusPowerSeries K₀ K g` are obtained by applying
`unramifiedFrobenius K₀ K` to the coefficients of `g`. -/
@[simp]
theorem coeff_frobeniusPowerSeries (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g : PowerSeries 𝒪[K]) (n : ℕ) :
    PowerSeries.coeff n (frobeniusPowerSeries K₀ K g) =
      unramifiedFrobenius K₀ K (PowerSeries.coeff n g) := by
  simp [frobeniusPowerSeries_apply, PowerSeries.coeff_map]

/-- Coefficients of `(frobeniusPowerSeries K₀ K).symm g` are obtained by applying
`(unramifiedFrobenius K₀ K).symm` to the coefficients of `g`. -/
@[simp]
theorem coeff_frobeniusPowerSeries_symm (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g : PowerSeries 𝒪[K]) (n : ℕ) :
    PowerSeries.coeff n ((frobeniusPowerSeries K₀ K).symm g) =
      (unramifiedFrobenius K₀ K).symm (PowerSeries.coeff n g) := by
  simp [frobeniusPowerSeries_symm_apply, PowerSeries.coeff_map]

/-- `frobeniusPowerSeries K₀ K` sends constant series `C a` to `C (unramifiedFrobenius K₀ K a)`. -/
theorem frobeniusPowerSeries_C (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (a : 𝒪[K]) :
    frobeniusPowerSeries K₀ K (PowerSeries.C a) =
      PowerSeries.C (unramifiedFrobenius K₀ K a) := by
  simp [frobeniusPowerSeries_apply, PowerSeries.map_C]

/-- `frobeniusPowerSeries K₀ K` fixes the indeterminate `PowerSeries.X`. -/
theorem frobeniusPowerSeries_X (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    frobeniusPowerSeries K₀ K PowerSeries.X = PowerSeries.X := by
  simp [frobeniusPowerSeries_apply, PowerSeries.map_X]

/-- `frobeniusPowerSeries K₀ K` fixes power series with coefficients in `𝒪[K₀]`. -/
theorem frobeniusPowerSeries_map_algebraMap (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g : PowerSeries 𝒪[K₀]) :
    frobeniusPowerSeries K₀ K (g.map (algebraMap 𝒪[K₀] 𝒪[K])) =
      g.map (algebraMap 𝒪[K₀] 𝒪[K]) := by
  ext n
  simp [PowerSeries.coeff_map]

/-- `(frobeniusPowerSeries K₀ K).symm` fixes power series with coefficients in `𝒪[K₀]`. -/
theorem frobeniusPowerSeries_symm_map_algebraMap (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g : PowerSeries 𝒪[K₀]) :
    (frobeniusPowerSeries K₀ K).symm (g.map (algebraMap 𝒪[K₀] 𝒪[K])) =
      g.map (algebraMap 𝒪[K₀] 𝒪[K]) := by
  apply (frobeniusPowerSeries K₀ K).injective
  rw [AlgEquiv.apply_symm_apply, frobeniusPowerSeries_map_algebraMap]

/-- `frobeniusPowerSeries K₀ K` commutes with formal power series substitution. -/
theorem frobeniusPowerSeries_subst (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g : PowerSeries 𝒪[K]) {h : PowerSeries 𝒪[K]} (hh : h.constantCoeff = 0) :
    frobeniusPowerSeries K₀ K (g.subst h) =
      (frobeniusPowerSeries K₀ K g).subst (frobeniusPowerSeries K₀ K h) := by
  change (MvPowerSeries.map (unramifiedFrobenius K₀ K).toRingHom) (g.subst h) = _
  exact PowerSeries.map_subst (.of_constantCoeff_zero hh) g

/-- `(frobeniusPowerSeries K₀ K).symm` commutes with formal power series substitution. -/
theorem frobeniusPowerSeries_symm_subst (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g : PowerSeries 𝒪[K]) {h : PowerSeries 𝒪[K]} (hh : h.constantCoeff = 0) :
    (frobeniusPowerSeries K₀ K).symm (g.subst h) =
      ((frobeniusPowerSeries K₀ K).symm g).subst ((frobeniusPowerSeries K₀ K).symm h) := by
  change (MvPowerSeries.map (unramifiedFrobenius K₀ K).symm.toRingHom) (g.subst h) = _
  exact PowerSeries.map_subst (.of_constantCoeff_zero hh) g

/-- Reducing `frobeniusPowerSeries K₀ K g` modulo `𝓂[K]` raises each residue coefficient to the
`p ^ r`-th power. -/
theorem frobeniusPowerSeries_map_residue (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ}
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (g : PowerSeries 𝒪[K]) :
    (frobeniusPowerSeries K₀ K g).map (IsLocalRing.residue 𝒪[K]) =
      PowerSeries.mk fun n ↦ (IsLocalRing.residue 𝒪[K] (PowerSeries.coeff n g)) ^ (p ^ r) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_frobeniusPowerSeries, PowerSeries.coeff_mk]
  have hmem := unramifiedFrobenius_sub_pow_mem K₀ K (PowerSeries.coeff n g)
  rw [hcard] at hmem
  have h0 := (IsLocalRing.residue_eq_zero_iff _).2 hmem
  rw [map_sub, map_pow, sub_eq_zero] at h0
  exact h0

/-- The group automorphism `g ↦ g^φ` on `𝒪[K]⟦T⟧ˣ`. -/
@[expose] noncomputable def frobeniusPowerSeriesUnits (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    (PowerSeries 𝒪[K])ˣ ≃* (PowerSeries 𝒪[K])ˣ :=
  Units.mapEquiv (frobeniusPowerSeries K₀ K).toRingEquiv.toMulEquiv

/-- Underlying power series of `frobeniusPowerSeriesUnits K₀ K u`. -/
@[simp]
theorem coe_frobeniusPowerSeriesUnits (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (u : (PowerSeries 𝒪[K])ˣ) :
    ((frobeniusPowerSeriesUnits K₀ K u : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]) =
      frobeniusPowerSeries K₀ K (u : PowerSeries 𝒪[K]) := rfl

/-- Underlying power series of `(frobeniusPowerSeriesUnits K₀ K).symm u`. -/
@[simp]
theorem coe_frobeniusPowerSeriesUnits_symm (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (u : (PowerSeries 𝒪[K])ˣ) :
    (((frobeniusPowerSeriesUnits K₀ K).symm u : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]) =
      (frobeniusPowerSeries K₀ K).symm (u : PowerSeries 𝒪[K]) := rfl

/-- Coleman's multiplicative norm operator `N_f : 𝒪[K]⟦T⟧ →* 𝒪[K]⟦T⟧` associated to a Frobenius
series `f ∈ 𝒪[K₀]⟦T⟧` over a nonarchimedean local field `K / K₀`. -/
noncomputable def colemanNorm {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (_hchar : CharP 𝓀[K₀] p)
    (_hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] :
    PowerSeries 𝒪[K] →* PowerSeries 𝒪[K] :=
  let _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  substNorm (pow_pos (Fact.out : p.Prime).pos r) (map_algebraMap_f_constantCoeff f)
    (map_residue_map_algebraMap_f hπ f)

/-- Coleman's multiplicative norm operator on the unit group `N_f : 𝒪[K]⟦T⟧ˣ →* 𝒪[K]⟦T⟧ˣ`. -/
noncomputable def colemanNormUnits {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] :
    (PowerSeries 𝒪[K])ˣ →* (PowerSeries 𝒪[K])ˣ :=
  Units.map (colemanNorm hπ hchar hcard f K)

/-- Coleman's additive trace operator `Tr_f : 𝒪[K]⟦T⟧ →ₗ[𝒪[K]] 𝒪[K]⟦T⟧` satisfying
`(Tr_f g)(f(T)) = Tr_{𝒪[K]⟦T⟧ / 𝒪[K]⟦f(T)⟧}(g)`. -/
noncomputable def colemanTrace {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (_hchar : CharP 𝓀[K₀] p)
    (_hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] :
    PowerSeries 𝒪[K] →ₗ[𝒪[K]] PowerSeries 𝒪[K] :=
  let h := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
  let hh0 := map_algebraMap_f_constantCoeff (L := K) f
  let hhmod := map_residue_map_algebraMap_f (L := K) hπ f
  let hq := pow_pos (Fact.out : p.Prime).pos r
  let eqv := (substSubalgebraEquiv hq hh0 hhmod).symm.toLinearEquiv
  let tr := (Algebra.trace (substSubalgebra h hh0) (PowerSeries 𝒪[K])).restrictScalars 𝒪[K]
  eqv.toLinearMap.comp tr

private lemma colemanNorm_eq {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] (g : PowerSeries 𝒪[K]) :
    colemanNorm hπ hchar hcard f K g =
      let _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
      substNorm (pow_pos (Fact.out : p.Prime).pos r) (map_algebraMap_f_constantCoeff f)
        (map_residue_map_algebraMap_f hπ f) g := rfl

private lemma colemanTrace_eq {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] (g : PowerSeries 𝒪[K]) :
    colemanTrace hπ hchar hcard f K g =
      (substSubalgebraEquiv (pow_pos (Fact.out : p.Prime).pos r)
        (map_algebraMap_f_constantCoeff (L := K) f)
        (map_residue_map_algebraMap_f (L := K) hπ f)).symm
        (Algebra.trace (substSubalgebra (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))
          (map_algebraMap_f_constantCoeff (L := K) f)) (PowerSeries 𝒪[K]) g) := rfl

/-- Evaluating `colemanNorm ... g` at `f_K(T)` computes the algebra norm of `g` over
`𝒪[K]⟦f_K(T)⟧`. -/
theorem colemanNorm_subst {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] (g : PowerSeries 𝒪[K]) :
    (colemanNorm hπ hchar hcard f K g).subst
        (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) =
      (Algebra.norm (substSubalgebra (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))
        (map_algebraMap_f_constantCoeff f)) g : PowerSeries 𝒪[K]) := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  rw [colemanNorm_eq]
  exact substNorm_subst _ (map_algebraMap_f_constantCoeff f)
    (map_residue_map_algebraMap_f hπ f) g

/-- Evaluating `colemanTrace ... g` at `f_K(T)` computes the algebra trace of `g` over
`𝒪[K]⟦f_K(T)⟧`. -/
theorem colemanTrace_subst {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] (g : PowerSeries 𝒪[K]) :
    (colemanTrace hπ hchar hcard f K g).subst
        (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) =
      (Algebra.trace (substSubalgebra (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))
        (map_algebraMap_f_constantCoeff f)) (PowerSeries 𝒪[K]) g : PowerSeries 𝒪[K]) := by
  let h := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
  let hh0 := map_algebraMap_f_constantCoeff (L := K) f
  let hhmod := map_residue_map_algebraMap_f (L := K) hπ f
  let hq := pow_pos (Fact.out : p.Prime).pos r
  change ((substSubalgebraEquiv hq hh0 hhmod).symm
      (Algebra.trace (substSubalgebra h hh0) (PowerSeries 𝒪[K]) g)).subst h = _
  rw [← substSubalgebraEquiv_apply hq hh0 hhmod]
  exact congrArg Subtype.val ((substSubalgebraEquiv hq hh0 hhmod).apply_symm_apply _)

/-- On elements `a.subst f_K` of the substitution subalgebra, `colemanNorm` raises to the
`p ^ r`-th power. -/
@[simp]
theorem colemanNorm_subst_f {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] (a : PowerSeries 𝒪[K]) :
    colemanNorm hπ hchar hcard f K
        (a.subst (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))) =
      a ^ (p ^ r) := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  rw [colemanNorm_eq]
  exact substNorm_subst_apply _ (map_algebraMap_f_constantCoeff f)
    (map_residue_map_algebraMap_f hπ f) a

/-- On a constant series `PowerSeries.C a`, `colemanNorm` equals `PowerSeries.C (a ^ (p ^ r))`. -/
@[simp]
theorem colemanNorm_C {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] (a : 𝒪[K]) :
    colemanNorm hπ hchar hcard f K (PowerSeries.C a) = PowerSeries.C (a ^ (p ^ r)) := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  rw [colemanNorm_eq]
  exact substNorm_C _ (map_algebraMap_f_constantCoeff f)
    (map_residue_map_algebraMap_f hπ f) a

/-- On elements `a.subst f_K` of the substitution subalgebra, `colemanTrace` multiplies by
`p ^ r`. -/
@[simp]
theorem colemanTrace_subst_f {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] (a : PowerSeries 𝒪[K]) :
    colemanTrace hπ hchar hcard f K
        (a.subst (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))) =
      (p ^ r : ℕ) • a := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  let h := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
  let hh0 := map_algebraMap_f_constantCoeff (L := K) f
  let hhmod := map_residue_map_algebraMap_f (L := K) hπ f
  let hq := pow_pos (Fact.out : p.Prime).pos r
  let b := substBasis hq hh0 hhmod
  have halg : a.subst h = algebraMap (substSubalgebra h hh0) (PowerSeries 𝒪[K])
      (substSubalgebraEquiv hq hh0 hhmod a) :=
    (substSubalgebraEquiv_apply hq hh0 hhmod a).symm
  change (substSubalgebraEquiv hq hh0 hhmod).symm
      (Algebra.trace (substSubalgebra h hh0) (PowerSeries 𝒪[K]) (a.subst h)) = _
  rw [halg, Algebra.trace_algebraMap_of_basis b, Fintype.card_fin, map_nsmul,
    AlgEquiv.symm_apply_apply]

/-- Modulo `𝓂[K]`, `colemanNorm ... g` raises each residue coefficient of `g` to the
`p ^ r`-th power. -/
theorem colemanNorm_map_residue {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] (g : PowerSeries 𝒪[K]) :
    (colemanNorm hπ hchar hcard f K g).map (IsLocalRing.residue 𝒪[K]) =
      PowerSeries.mk fun n ↦
        (PowerSeries.coeff n (g.map (IsLocalRing.residue 𝒪[K]))) ^ (p ^ r) := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  have _ : CharP 𝓀[K] p := charP_residueField_of_isUnramified hchar
  rw [colemanNorm_eq]
  exact substNorm_map_residue ‹CharP 𝓀[K] p› (map_algebraMap_f_constantCoeff f)
    (map_residue_map_algebraMap_f hπ f) g

/-- `colemanNorm ... g` is a unit in `𝒪[K]⟦T⟧` if and only if `g` is a unit. -/
theorem isUnit_colemanNorm_iff {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] (g : PowerSeries 𝒪[K]) :
    IsUnit (colemanNorm hπ hchar hcard f K g) ↔ IsUnit g := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
    ← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.notMem_maximalIdeal,
    ← IsLocalRing.residue_eq_zero_iff, ← IsLocalRing.residue_eq_zero_iff]
  have hres := congrArg PowerSeries.constantCoeff (colemanNorm_map_residue hπ hchar hcard f K g)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] at hres
  rw [hres]
  exact not_congr (pow_eq_zero_iff (pow_pos (Fact.out : p.Prime).pos r).ne')

/-- Modulo `𝓂[K]`, `colemanTrace ... g` vanishes identically. -/
theorem colemanTrace_map_residue {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] (g : PowerSeries 𝒪[K]) :
    (colemanTrace hπ hchar hcard f K g).map (IsLocalRing.residue 𝒪[K]) = 0 := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  have _ : CharP 𝓀[K] p := charP_residueField_of_isUnramified hchar
  exact trace_substBasis_map_residue Fact.out ‹CharP 𝓀[K] p›
    (pow_pos (Fact.out : p.Prime).pos r) (dvd_pow_self p (pos_of_natCard_eq_pow hcard).ne')
    (map_algebraMap_f_constantCoeff f) (map_residue_map_algebraMap_f hπ f) g

/-- Fundamental Coleman congruence: `π ∣ N_f(g) - g^φ` in `𝒪[K]⟦T⟧`. -/
theorem colemanNorm_sub_frobeniusPowerSeries_mem {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] [FiniteDimensional K₀ K]
    [TauCeti.IsUnramified K₀ K] (g : PowerSeries 𝒪[K]) :
    PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π) ∣
      colemanNorm hπ hchar hcard f K g - frobeniusPowerSeries K₀ K g := by
  rw [PowerSeries.C_dvd_iff_dvd_coeff]
  intro n
  have hpi_irr : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) :=
    TauCeti.IsUnramified.irreducible_algebraMap hπ
  rw [← Ideal.mem_span_singleton, ← hpi_irr.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff,
    map_sub, map_sub, ← PowerSeries.coeff_map, ← PowerSeries.coeff_map,
    colemanNorm_map_residue hπ hchar hcard f K g, frobeniusPowerSeries_map_residue K₀ K hcard g]
  simp [PowerSeries.coeff_mk, PowerSeries.coeff_map]

/-- Multiplicative congruence for units: `π ∣ N_f(g) * (g^φ)⁻¹ - 1` in `𝒪[K]⟦T⟧`. -/
theorem colemanNormUnits_div_frobenius_mod {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] [FiniteDimensional K₀ K]
    [TauCeti.IsUnramified K₀ K] (g : (PowerSeries 𝒪[K])ˣ) :
    PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π) ∣
      ((colemanNormUnits hπ hchar hcard f K g *
        (frobeniusPowerSeriesUnits K₀ K g)⁻¹ : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]) - 1 := by
  have hd := colemanNorm_sub_frobeniusPowerSeries_mem hπ hchar hcard f K (g : PowerSeries 𝒪[K])
  have heq : ((colemanNormUnits hπ hchar hcard f K g *
        (frobeniusPowerSeriesUnits K₀ K g)⁻¹ : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]) - 1 =
      (colemanNorm hπ hchar hcard f K (g : PowerSeries 𝒪[K]) -
        frobeniusPowerSeries K₀ K (g : PowerSeries 𝒪[K])) *
        (((frobeniusPowerSeriesUnits K₀ K g)⁻¹ : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]) := by
    have h1 : (1 : PowerSeries 𝒪[K]) =
        ((frobeniusPowerSeriesUnits K₀ K g : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]) *
          (((frobeniusPowerSeriesUnits K₀ K g)⁻¹ : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]) :=
      (Units.mul_inv (frobeniusPowerSeriesUnits K₀ K g)).symm
    rw [Units.val_mul, h1, coe_frobeniusPowerSeriesUnits, sub_mul]
    rfl
  rw [heq]
  exact dvd_mul_of_dvd_left hd _

private theorem leftMulMatrix_map_substBasis {A B : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B] (ι : A →+* B)
    {q : ℕ} (hq : 0 < q) {h : PowerSeries A} (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    {hB : PowerSeries B} (hhB0 : hB.constantCoeff = 0)
    (hhBmod : PowerSeries.map (IsLocalRing.residue B) hB = PowerSeries.X ^ q)
    (hh_eq : h.map ι = hB) (g : PowerSeries A) :
    let ψ : substSubalgebra h hh0 →+* substSubalgebra hB hhB0 :=
      (substSubalgebraEquiv hq hhB0 hhBmod).toRingHom.comp
        ((PowerSeries.map ι).comp (substSubalgebraEquiv hq hh0 hhmod).symm.toRingHom)
    Algebra.leftMulMatrix (substBasis hq hhB0 hhBmod) (g.map ι) =
      ψ.mapMatrix (Algebra.leftMulMatrix (substBasis hq hh0 hhmod) g) := by
  intro ψ
  let b := substBasis hq hh0 hhmod
  let bB := substBasis hq hhB0 hhBmod
  have hψ_coe : ∀ x : substSubalgebra h hh0,
      ((ψ x : substSubalgebra hB hhB0) : PowerSeries B) =
        PowerSeries.map ι (x : PowerSeries A) := by
    intro x
    let y := (substSubalgebraEquiv hq hh0 hhmod).symm x
    have hy : (x : PowerSeries A) = y.subst h := by
      rw [← substSubalgebraEquiv_apply hq hh0 hhmod]
      exact congrArg Subtype.val ((substSubalgebraEquiv hq hh0 hhmod).apply_symm_apply x).symm
    change ((substSubalgebraEquiv hq hhB0 hhBmod (PowerSeries.map ι y) :
      substSubalgebra hB hhB0) : PowerSeries B) = _
    rw [substSubalgebraEquiv_apply hq hhB0 hhBmod, hy]
    change _ = (MvPowerSeries.map ι) (y.subst h)
    rw [PowerSeries.map_subst (.of_constantCoeff_zero hh0)]
    have hmap : (MvPowerSeries.map ι) h = hB := hh_eq
    rw [hmap]
  refine Matrix.ext fun i j ↦ ?_
  have hj_rep : g * (PowerSeries.X ^ (j : ℕ) : PowerSeries A) =
      ∑ r : Fin q, ((Algebra.leftMulMatrix b g r j : substSubalgebra h hh0) : PowerSeries A) *
        PowerSeries.X ^ (r : ℕ) := by
    have hsum : g * b j = ∑ r : Fin q,
        ((Algebra.leftMulMatrix b g r j : substSubalgebra h hh0) : PowerSeries A) * b r := by
      conv_lhs => rw [← b.sum_repr (g * b j)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcoeff : (b.repr (g * b j)) r = Algebra.leftMulMatrix b g r j := by
        rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
        rfl
      rw [← hcoeff]
      rfl
    simpa only [b, substBasis_apply] using hsum
  have hbar := congrArg (PowerSeries.map ι) hj_rep
  simp only [map_mul, map_pow, PowerSeries.map_X, map_sum] at hbar
  have hbar_sum : PowerSeries.map ι g * bB j =
      ∑ r : Fin q, ψ (Algebra.leftMulMatrix b g r j) • bB r := by
    rw [substBasis_apply, hbar]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change PowerSeries.map ι ((Algebra.leftMulMatrix b g r j : substSubalgebra h hh0) :
        PowerSeries A) * PowerSeries.X ^ (r : ℕ) =
      ((ψ (Algebra.leftMulMatrix b g r j) : substSubalgebra hB hhB0) : PowerSeries B) * bB r
    rw [substBasis_apply, hψ_coe]
  have hlhs : Algebra.leftMulMatrix bB (PowerSeries.map ι g) i j =
      (bB.repr (PowerSeries.map ι g * bB j)) i := by
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  rw [hlhs, hbar_sum, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private theorem substNorm_map_of_ringHom {A B : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B] (ι : A →+* B)
    {q : ℕ} (hq : 0 < q) {h : PowerSeries A} (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    {hB : PowerSeries B} (hhB0 : hB.constantCoeff = 0)
    (hhBmod : PowerSeries.map (IsLocalRing.residue B) hB = PowerSeries.X ^ q)
    (hh_eq : h.map ι = hB) (g : PowerSeries A) :
    (substNorm hq hh0 hhmod g).map ι = substNorm hq hhB0 hhBmod (g.map ι) := by
  let b := substBasis hq hh0 hhmod
  let bB := substBasis hq hhB0 hhBmod
  let ψ : substSubalgebra h hh0 →+* substSubalgebra hB hhB0 :=
    (substSubalgebraEquiv hq hhB0 hhBmod).toRingHom.comp
      ((PowerSeries.map ι).comp (substSubalgebraEquiv hq hh0 hhmod).symm.toRingHom)
  have hnorm_det : Algebra.norm (substSubalgebra h hh0) g =
      (Algebra.leftMulMatrix b g).det := by
    rw [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix, Algebra.norm_apply]
  have hnormB_det : Algebra.norm (substSubalgebra hB hhB0) (g.map ι) =
      (Algebra.leftMulMatrix bB (g.map ι)).det := by
    rw [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix, Algebra.norm_apply]
  have hψ_norm : ψ (Algebra.norm (substSubalgebra h hh0) g) =
      Algebra.norm (substSubalgebra hB hhB0) (g.map ι) := by
    rw [hnorm_det, RingHom.map_det,
      ← leftMulMatrix_map_substBasis ι hq hh0 hhmod hhB0 hhBmod hh_eq g,
      ← hnormB_det]
  change ((substSubalgebraEquiv hq hh0 hhmod).symm
      (Algebra.norm (substSubalgebra h hh0) g)).map ι =
    (substSubalgebraEquiv hq hhB0 hhBmod).symm (Algebra.norm (substSubalgebra hB hhB0) (g.map ι))
  rw [← hψ_norm]
  change (PowerSeries.map ι) ((substSubalgebraEquiv hq hh0 hhmod).symm
      (Algebra.norm (substSubalgebra h hh0) g)) =
    (substSubalgebraEquiv hq hhB0 hhBmod).symm
      ((substSubalgebraEquiv hq hhB0 hhBmod) ((PowerSeries.map ι)
        ((substSubalgebraEquiv hq hh0 hhmod).symm (Algebra.norm (substSubalgebra h hh0) g))))
  rw [AlgEquiv.symm_apply_apply]

/-- `colemanNorm` commutes with the arithmetic Frobenius `frobeniusPowerSeries K₀ K`. -/
theorem colemanNorm_frobeniusPowerSeries {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] [FiniteDimensional K₀ K]
    [TauCeti.IsUnramified K₀ K] (g : PowerSeries 𝒪[K]) :
    colemanNorm hπ hchar hcard f K (frobeniusPowerSeries K₀ K g) =
      frobeniusPowerSeries K₀ K (colemanNorm hπ hchar hcard f K g) := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  have hf_fix : (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])).map
      (unramifiedFrobenius K₀ K).toRingHom =
      f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]) := by
    rw [← frobeniusPowerSeries_apply]
    exact frobeniusPowerSeries_map_algebraMap K₀ K f.toPowerSeries
  rw [colemanNorm_eq, colemanNorm_eq, frobeniusPowerSeries_apply, frobeniusPowerSeries_apply]
  exact (substNorm_map_of_ringHom (unramifiedFrobenius K₀ K).toRingHom
    (pow_pos (Fact.out : p.Prime).pos r) (map_algebraMap_f_constantCoeff f)
    (map_residue_map_algebraMap_f hπ f) (map_algebraMap_f_constantCoeff f)
    (map_residue_map_algebraMap_f hπ f) hf_fix g).symm

/-- `colemanNorm` commutes with `(frobeniusPowerSeries K₀ K).symm`. -/
theorem colemanNorm_frobeniusPowerSeries_symm {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] [FiniteDimensional K₀ K]
    [TauCeti.IsUnramified K₀ K] (g : PowerSeries 𝒪[K]) :
    colemanNorm hπ hchar hcard f K ((frobeniusPowerSeries K₀ K).symm g) =
      (frobeniusPowerSeries K₀ K).symm (colemanNorm hπ hchar hcard f K g) := by
  apply (frobeniusPowerSeries K₀ K).injective
  rw [AlgEquiv.apply_symm_apply, ← colemanNorm_frobeniusPowerSeries,
    AlgEquiv.apply_symm_apply]

private theorem substTrace_map_of_ringHom {A B : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B] (ι : A →+* B)
    {q : ℕ} (hq : 0 < q) {h : PowerSeries A} (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    {hB : PowerSeries B} (hhB0 : hB.constantCoeff = 0)
    (hhBmod : PowerSeries.map (IsLocalRing.residue B) hB = PowerSeries.X ^ q)
    (hh_eq : h.map ι = hB) (g : PowerSeries A) :
    ((substSubalgebraEquiv hq hh0 hhmod).symm
        (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) g)).map ι =
      (substSubalgebraEquiv hq hhB0 hhBmod).symm
        (Algebra.trace (substSubalgebra hB hhB0) (PowerSeries B) (g.map ι)) := by
  let b := substBasis hq hh0 hhmod
  let bB := substBasis hq hhB0 hhBmod
  let ψ : substSubalgebra h hh0 →+* substSubalgebra hB hhB0 :=
    (substSubalgebraEquiv hq hhB0 hhBmod).toRingHom.comp
      ((PowerSeries.map ι).comp (substSubalgebraEquiv hq hh0 hhmod).symm.toRingHom)
  have htr : ψ (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) g) =
      Algebra.trace (substSubalgebra hB hhB0) (PowerSeries B) (g.map ι) := by
    rw [Algebra.trace_eq_matrix_trace b g, Algebra.trace_eq_matrix_trace bB (g.map ι),
      leftMulMatrix_map_substBasis ι hq hh0 hhmod hhB0 hhBmod hh_eq g]
    change ψ (∑ i : Fin q, Algebra.leftMulMatrix b g i i) =
      ∑ i : Fin q, ψ (Algebra.leftMulMatrix b g i i)
    exact map_sum ψ _ _
  rw [← htr]
  change (PowerSeries.map ι) ((substSubalgebraEquiv hq hh0 hhmod).symm
      (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) g)) =
    (substSubalgebraEquiv hq hhB0 hhBmod).symm
      ((substSubalgebraEquiv hq hhB0 hhBmod) ((PowerSeries.map ι)
        ((substSubalgebraEquiv hq hh0 hhmod).symm
          (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) g))))
  rw [AlgEquiv.symm_apply_apply]

/-- `colemanTrace` commutes with the arithmetic Frobenius `frobeniusPowerSeries K₀ K`. -/
theorem colemanTrace_frobeniusPowerSeries {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] [FiniteDimensional K₀ K]
    [TauCeti.IsUnramified K₀ K] (g : PowerSeries 𝒪[K]) :
    colemanTrace hπ hchar hcard f K (frobeniusPowerSeries K₀ K g) =
      frobeniusPowerSeries K₀ K (colemanTrace hπ hchar hcard f K g) := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  have hf_fix : (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])).map
      (unramifiedFrobenius K₀ K).toRingHom =
      f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]) := by
    rw [← frobeniusPowerSeries_apply]
    exact frobeniusPowerSeries_map_algebraMap K₀ K f.toPowerSeries
  rw [colemanTrace_eq, colemanTrace_eq, frobeniusPowerSeries_apply, frobeniusPowerSeries_apply]
  exact (substTrace_map_of_ringHom (unramifiedFrobenius K₀ K).toRingHom
    (pow_pos (Fact.out : p.Prime).pos r) (map_algebraMap_f_constantCoeff f)
    (map_residue_map_algebraMap_f hπ f) (map_algebraMap_f_constantCoeff f)
    (map_residue_map_algebraMap_f hπ f) hf_fix g).symm

/-- `colemanTrace` commutes with `(frobeniusPowerSeries K₀ K).symm`. -/
theorem colemanTrace_frobeniusPowerSeries_symm {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] [FiniteDimensional K₀ K]
    [TauCeti.IsUnramified K₀ K] (g : PowerSeries 𝒪[K]) :
    colemanTrace hπ hchar hcard f K ((frobeniusPowerSeries K₀ K).symm g) =
      (frobeniusPowerSeries K₀ K).symm (colemanTrace hπ hchar hcard f K g) := by
  apply (frobeniusPowerSeries K₀ K).injective
  rw [AlgEquiv.apply_symm_apply, ← colemanTrace_frobeniusPowerSeries,
    AlgEquiv.apply_symm_apply]

end NormAndTraceDefs

/-! ### 2. Product and sum formulas over `Λ_π` and division-tower norm/trace laws -/

section ProductAndSumFormulas

private lemma substMemMaximalIdeal_of_constantCoeff_eq_zero {L : Type*} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {h : PowerSeries 𝒪[L]} (hh : h.constantCoeff = 0) (g : PowerSeries 𝒪[L]) :
    substMemMaximalIdeal (R := 𝒪[L]) (L := L)
        (show h.constantCoeff ∈ 𝓂[L] by rw [hh]; exact Ideal.zero_mem 𝓂[L]) g =
      g.subst h := by
  refine eq_of_forall_evalAtHom_eq fun {z} hz ↦ ?_
  rw [evalAtHom_substMemMaximalIdeal hz, evalAtHom_subst hz hh]

/-- Compatible scalar towers for the valuation rings of `K₀`, `K`, and `divisionField K T n`. -/
theorem isScalarTower_K_divisionField_int {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] (K : Type*) [Field K] [ValuativeRel K]
    [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    (T : LubinTateTower f Ω) (n : ℕ) [ValuativeRel (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] :
    IsScalarTower 𝒪[K₀] 𝒪[K] 𝒪[divisionField K T n] ∧
      IsScalarTower 𝒪[K₀] 𝒪[divisionField K T n] (divisionField K T n) ∧
      IsScalarTower 𝒪[K] 𝒪[divisionField K T n] (divisionField K T n) := by
  refine ⟨?_, ?_, ?_⟩
  · refine IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext ?_
    change algebraMap K₀ (divisionField K T n) (x : K₀) =
      algebraMap K (divisionField K T n) (algebraMap K₀ K (x : K₀))
    exact IsScalarTower.algebraMap_apply K₀ K (divisionField K T n) (x : K₀)
  · refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    exact IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ (divisionField K T n) x
  · refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    exact IsScalarTower.algebraMap_apply 𝒪[K] K (divisionField K T n) x

private noncomputable def translateAlgEquiv {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω)
    [ValuativeRel (divisionField K T 1)] [TopologicalSpace (divisionField K T 1)]
    [IsNonarchimedeanLocalField (divisionField K T 1)]
    [ValuativeExtension K (divisionField K T 1)] [ValuativeExtension K₀ (divisionField K T 1)]
    (a : 𝒪[K₀] ⧸ Ideal.span {π}) :
    let L₁ := divisionField K T 1
    let h₁ := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[L₁])
    let hh₁ : h₁.constantCoeff = 0 := map_algebraMap_f_constantCoeff (L := L₁) f
    PowerSeries 𝒪[L₁] ≃ₐ[substSubalgebra h₁ hh₁] PowerSeries 𝒪[L₁] := by
  intro L₁ h₁ hh₁
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
  let ω : 𝒪[L₁] := torsionPoint f K T 1 a.out
  let ω_neg : 𝒪[L₁] := torsionPoint f K T 1 (-a).out
  have hω : ω ∈ 𝓂[L₁] := torsionPoint_mem_maximalIdeal f K T 1 a.out
  have hω_neg : ω_neg ∈ 𝓂[L₁] := torsionPoint_mem_maximalIdeal f K T 1 (-a).out
  have hτ : (translateSeries f.formalGroup hω).constantCoeff ∈ 𝓂[L₁] :=
    mem_maximalIdeal_translateSeries f.formalGroup hω
  have hτ_neg : (translateSeries f.formalGroup hω_neg).constantCoeff ∈ 𝓂[L₁] :=
    mem_maximalIdeal_translateSeries f.formalGroup hω_neg
  have hadd_zero : formalGroupAdd f.formalGroup hω hω_neg = 0 := by
    rw [formalGroupAdd_torsionPoint, ← torsionPoint_zero f K T 1, torsionPoint_eq_iff hπ f K T 1,
      sub_zero, pow_one, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_add,
      Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, add_neg_cancel]
  have hadd_zero' : formalGroupAdd f.formalGroup hω_neg hω = 0 := by
    rw [formalGroupAdd_comm, hadd_zero]
  have hleft : ∀ g : PowerSeries 𝒪[L₁],
      substMemMaximalIdeal (R := 𝒪[L₁]) (L := L₁) hτ_neg
        (substMemMaximalIdeal (R := 𝒪[L₁]) (L := L₁) hτ g) = g := by
    intro g
    rw [substMemMaximalIdeal_comp]
    have hs : substMemMaximalIdeal (R := 𝒪[L₁]) (L := L₁) hτ_neg
        (translateSeries f.formalGroup hω) = PowerSeries.X := by
      rw [substMemMaximalIdeal_translateSeries_add f.formalGroup hω_neg hω,
        translateSeries_congr f.formalGroup _ (Ideal.zero_mem 𝓂[L₁]) hadd_zero',
        translateSeries_zero]
    rw [substMemMaximalIdeal_congr _ (by simp) hs, substMemMaximalIdeal_X_eq_map,
      Algebra.algebraMap_self, PowerSeries.map_id]
    rfl
  have hright : ∀ g : PowerSeries 𝒪[L₁],
      substMemMaximalIdeal (R := 𝒪[L₁]) (L := L₁) hτ
        (substMemMaximalIdeal (R := 𝒪[L₁]) (L := L₁) hτ_neg g) = g := by
    intro g
    rw [substMemMaximalIdeal_comp]
    have hs : substMemMaximalIdeal (R := 𝒪[L₁]) (L := L₁) hτ
        (translateSeries f.formalGroup hω_neg) = PowerSeries.X := by
      rw [substMemMaximalIdeal_translateSeries_add f.formalGroup hω hω_neg,
        translateSeries_congr f.formalGroup _ (Ideal.zero_mem 𝓂[L₁]) hadd_zero,
        translateSeries_zero]
    rw [substMemMaximalIdeal_congr _ (by simp) hs, substMemMaximalIdeal_X_eq_map,
      Algebra.algebraMap_self, PowerSeries.map_id]
    rfl
  have hω_root : evalAtHom (R := 𝒪[K₀]) (L := L₁) hω f.toPowerSeries = 0 := by
    rw [← f.intertwineHom_pi]
    change evalAtHom (R := 𝒪[K₀]) (L := L₁) (torsionPoint_mem_maximalIdeal f K T 1 a.out)
      (f.intertwineHom f π).toPowerSeries = 0
    rw [evalAtHom_intertwineHom_torsionPoint, torsionPoint_eq_zero_iff hπ f K T 1, pow_one]
    exact dvd_mul_right π a.out
  have hf_fix : substMemMaximalIdeal (R := 𝒪[L₁]) (L := L₁) hτ h₁ = h₁ := by
    dsimp only [h₁]
    rw [substMemMaximalIdeal_map_algebraMap]
    exact substMemMaximalIdeal_f_translateSeries_of_evalAtHom_eq_zero f hω hω_root
  let φ := substMemMaximalIdeal (R := 𝒪[L₁]) (L := L₁) hτ
  let ψ := substMemMaximalIdeal (R := 𝒪[L₁]) (L := L₁) hτ_neg
  refine
    { toFun := φ
      invFun := ψ
      left_inv := hleft
      right_inv := hright
      map_mul' := map_mul φ
      map_add' := map_add φ
      commutes' := fun s ↦ ?_ }
  obtain ⟨c, hc⟩ := s.2
  have hs_eq : (s : PowerSeries 𝒪[L₁]) = c.subst h₁ := by
    simpa [PowerSeries.coe_substAlgHom] using hc.symm
  change φ (s : PowerSeries 𝒪[L₁]) = (s : PowerSeries 𝒪[L₁])
  rw [hs_eq]
  dsimp only [φ]
  rw [substMemMaximalIdeal_subst (R := 𝒪[L₁]) (S := 𝒪[L₁]) (L := L₁) hτ hh₁ c,
    substMemMaximalIdeal_congr _ (by rw [hh₁]; exact Ideal.zero_mem 𝓂[L₁]) hf_fix,
    substMemMaximalIdeal_of_constantCoeff_eq_zero hh₁]

private lemma translateAlgEquiv_apply {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω)
    [ValuativeRel (divisionField K T 1)] [TopologicalSpace (divisionField K T 1)]
    [IsNonarchimedeanLocalField (divisionField K T 1)]
    [ValuativeExtension K (divisionField K T 1)] [ValuativeExtension K₀ (divisionField K T 1)]
    (a : 𝒪[K₀] ⧸ Ideal.span {π}) (g : PowerSeries 𝒪[divisionField K T 1]) :
    have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
    translateAlgEquiv hπ f K T a g =
      substMemMaximalIdeal (R := 𝒪[divisionField K T 1]) (L := divisionField K T 1)
        (mem_maximalIdeal_translateSeries f.formalGroup
          (torsionPoint_mem_maximalIdeal f K T 1 a.out)) g := rfl

private noncomputable def translateAlgEquivHom {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω)
    [ValuativeRel (divisionField K T 1)] [TopologicalSpace (divisionField K T 1)]
    [IsNonarchimedeanLocalField (divisionField K T 1)]
    [ValuativeExtension K (divisionField K T 1)] [ValuativeExtension K₀ (divisionField K T 1)] :
    let L₁ := divisionField K T 1
    let h₁ := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[L₁])
    let hh₁ : h₁.constantCoeff = 0 := map_algebraMap_f_constantCoeff (L := L₁) f
    Multiplicative (𝒪[K₀] ⧸ Ideal.span {π}) →*
      (PowerSeries 𝒪[L₁] ≃ₐ[substSubalgebra h₁ hh₁] PowerSeries 𝒪[L₁]) := by
  intro L₁ h₁ hh₁
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
  refine
    { toFun := fun a ↦ translateAlgEquiv hπ f K T a.toAdd
      map_one' := ?_
      map_mul' := fun a b ↦ ?_ }
  · ext1 g
    rw [AlgEquiv.one_apply, translateAlgEquiv_apply]
    have hω0 : torsionPoint f K T 1 (0 : 𝒪[K₀] ⧸ Ideal.span {π}).out = 0 := by
      rw [← torsionPoint_zero f K T 1, torsionPoint_eq_iff hπ f K T 1, sub_zero, pow_one,
        ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.mk_out]
    have htr : translateSeries f.formalGroup
        (torsionPoint_mem_maximalIdeal f K T 1 (0 : 𝒪[K₀] ⧸ Ideal.span {π}).out) =
        PowerSeries.X := by
      rw [translateSeries_congr f.formalGroup _ (Ideal.zero_mem 𝓂[L₁]) hω0, translateSeries_zero]
    rw [substMemMaximalIdeal_congr _ (by simp) htr, substMemMaximalIdeal_X_eq_map,
      Algebra.algebraMap_self, PowerSeries.map_id]
    rfl
  · ext1 g
    rw [AlgEquiv.mul_apply, translateAlgEquiv_apply, translateAlgEquiv_apply,
      translateAlgEquiv_apply]
    have hcomp : (translateSeries f.formalGroup
        (torsionPoint_mem_maximalIdeal f K T 1 (a.toAdd + b.toAdd).out)) =
        substMemMaximalIdeal (R := 𝒪[L₁]) (L := L₁)
          (mem_maximalIdeal_translateSeries f.formalGroup
            (torsionPoint_mem_maximalIdeal f K T 1 a.toAdd.out))
          (translateSeries f.formalGroup
            (torsionPoint_mem_maximalIdeal f K T 1 b.toAdd.out)) := by
      rw [substMemMaximalIdeal_translateSeries_add]
      refine translateSeries_congr f.formalGroup _ _ ?_
      rw [formalGroupAdd_torsionPoint, torsionPoint_eq_iff hπ f K T 1, pow_one,
        ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_add, Ideal.Quotient.mk_out,
        Ideal.Quotient.mk_out, Ideal.Quotient.mk_out]
    rw [substMemMaximalIdeal_comp, substMemMaximalIdeal_congr _ _ hcomp.symm]

private lemma translateAlgEquivHom_injective {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω)
    [ValuativeRel (divisionField K T 1)] [TopologicalSpace (divisionField K T 1)]
    [IsNonarchimedeanLocalField (divisionField K T 1)]
    [ValuativeExtension K (divisionField K T 1)] [ValuativeExtension K₀ (divisionField K T 1)] :
    Function.Injective (translateAlgEquivHom hπ f K T) := by
  intro a b hab
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
  have hX := congrArg (fun σ ↦ PowerSeries.constantCoeff (σ PowerSeries.X)) hab
  change PowerSeries.constantCoeff (translateAlgEquiv hπ f K T a.toAdd PowerSeries.X) =
    PowerSeries.constantCoeff (translateAlgEquiv hπ f K T b.toAdd PowerSeries.X) at hX
  rw [translateAlgEquiv_apply, translateAlgEquiv_apply, substMemMaximalIdeal_X,
    substMemMaximalIdeal_X, constantCoeff_translateSeries, constantCoeff_translateSeries,
    torsionPoint_eq_iff hπ f K T 1, pow_one, ← Ideal.mem_span_singleton,
    ← Ideal.Quotient.eq, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] at hX
  exact hX

private lemma fractionRing_basis_of_basis {S R F E : Type*} [CommRing S] [IsDomain S]
    [CommRing R] [IsDomain R] [Algebra S R] [FaithfulSMul S R] [Field F] [Field E]
    [Algebra S F] [Algebra R E] [IsFractionRing S F] [IsFractionRing R E]
    [Algebra S E] [IsScalarTower S R E] [Algebra F E] [IsScalarTower S F E]
    {q : ℕ} (hq : 0 < q) (b : Module.Basis (Fin q) S R) (hb0 : b ⟨0, hq⟩ = 1) :
    ∃ bE : Module.Basis (Fin q) F E, ∀ j : Fin q, bE j = algebraMap R E (b j) := by
  classical
  have _ : FaithfulSMul S E := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq S R E]
    exact (IsFractionRing.injective R E).comp (FaithfulSMul.algebraMap_injective S R)
  let vE : Fin q → E := fun i ↦ algebraMap R E (b i)
  have hli : LinearIndependent F vE := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc_frac : ∀ j : Fin q, ∃ n d : S, d ≠ 0 ∧ c j = algebraMap S F n / algebraMap S F d :=
      fun j ↦ by
        obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := S) (c j)
        exact ⟨n, d, nonZeroDivisors.ne_zero hd, hnd.symm⟩
    choose n d hd_ne hcd using hc_frac
    let D : S := ∏ j : Fin q, d j
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ hd_ne j
    have hD_dvd : ∀ j : Fin q, d j ∣ D := fun j ↦ Finset.dvd_prod_of_mem d (Finset.mem_univ j)
    choose m hm using hD_dvd
    have hcD : ∀ j : Fin q, algebraMap S F D * c j = algebraMap S F (n j * m j) := by
      intro j
      have hd0 : algebraMap S F (d j) ≠ 0 :=
        (IsFractionRing.to_map_eq_zero_iff (R := S) (K := F)).not.2 (hd_ne j)
      rw [hcd j, hm j]
      field_simp [hd0]
      rw [← map_mul, ← map_mul]
      congr 1
      ring
    have hsum0 : algebraMap R E (∑ j : Fin q, (n j * m j) • b j) = algebraMap R E 0 := by
      rw [map_zero, map_sum]
      have hterm : ∀ j : Fin q, algebraMap R E ((n j * m j) • b j) =
          (algebraMap S F D) • (c j • vE j) := by
        intro j
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply S R E,
          IsScalarTower.algebraMap_apply S F E, ← hcD j, map_mul, mul_assoc,
          ← Algebra.smul_def, ← Algebra.smul_def]
      simp_rw [hterm, ← Finset.smul_sum, hc, smul_zero]
    have hsumR0 : ∑ j : Fin q, (n j * m j) • b j = 0 := IsFractionRing.injective R E hsum0
    have hnm0 : n i * m i = 0 := Fintype.linearIndependent_iff.1 b.linearIndependent _ hsumR0 i
    have hm_ne : m i ≠ 0 := by
      intro hmi0
      have hmi := hm i
      rw [hmi0, mul_zero] at hmi
      exact hD_ne hmi
    have hn0 : n i = 0 := (mul_eq_zero.1 hnm0).resolve_right hm_ne
    rw [hcd i, hn0, map_zero, zero_div]
  have hsp : Submodule.span F (Set.range vE) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hy0 : (y : R) ≠ 0 := nonZeroDivisors.ne_zero hy
    have hN_ne : Algebra.norm S (y : R) ≠ 0 := (Algebra.norm_ne_zero_iff_of_basis b).2 hy0
    have hN_eq : Algebra.norm S (y : R) = (Algebra.leftMulMatrix b (y : R)).det := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix, Algebra.norm_apply]
    let M := Algebra.leftMulMatrix b (y : R)
    let ystar : R := ∑ j : Fin q, (Matrix.adjugate M j ⟨0, hq⟩) • b j
    have hy_mul : (y : R) * ystar = algebraMap S R (Algebra.norm S (y : R)) := by
      have hy_b : ∀ j : Fin q, (y : R) * b j = ∑ i : Fin q, M i j • b i := by
        intro j
        conv_lhs => rw [← b.sum_repr ((y : R) * b j)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hij : b.repr ((y : R) * b j) i = M i j := by
          change b.repr ((y : R) * b j) i = Algebra.leftMulMatrix b (y : R) i j
          rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
          rfl
        rw [hij]
      calc (y : R) * ystar
          = ∑ j : Fin q, (Matrix.adjugate M j ⟨0, hq⟩) • ((y : R) * b j) := by
            simp only [ystar, Finset.mul_sum, Algebra.mul_smul_comm]
        _ = ∑ j : Fin q, ∑ i : Fin q,
            (M i j * Matrix.adjugate M j ⟨0, hq⟩) • b i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hy_b j, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, mul_comm]
        _ = ∑ i : Fin q, (∑ j : Fin q, M i j * Matrix.adjugate M j ⟨0, hq⟩) • b i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_smul]
        _ = ∑ i : Fin q, ((M * Matrix.adjugate M) i ⟨0, hq⟩) • b i := rfl
        _ = ∑ i : Fin q, (if i = ⟨0, hq⟩ then M.det else 0) • b i := by
            rw [Matrix.mul_adjugate]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.smul_apply, Matrix.one_apply]
        _ = M.det • b ⟨0, hq⟩ := by
            simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = algebraMap S R (Algebra.norm S (y : R)) := by
            rw [hb0, hN_eq, Algebra.algebraMap_eq_smul_one]
    let xy := x * ystar
    have hxy_rep : xy = ∑ j : Fin q, (b.repr xy j) • b j := (b.sum_repr xy).symm
    have hz_eq : algebraMap R E x / algebraMap R E (y : R) =
        ∑ j : Fin q, (algebraMap S F (b.repr xy j) / algebraMap S F (Algebra.norm S (y : R))) •
          vE j := by
      have hystar_E : algebraMap R E ystar ≠ 0 := by
        intro h0
        have hm := congrArg (algebraMap R E) hy_mul
        rw [map_mul, h0, mul_zero, ← IsScalarTower.algebraMap_apply S R E,
          IsScalarTower.algebraMap_apply S F E] at hm
        have hNE : algebraMap F E (algebraMap S F (Algebra.norm S (y : R))) = 0 := hm.symm
        rw [map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective,
          IsFractionRing.to_map_eq_zero_iff] at hNE
        exact hN_ne hNE
      rw [← mul_div_mul_right _ _ hystar_E, ← map_mul, ← map_mul, hy_mul,
        ← IsScalarTower.algebraMap_apply S R E]
      conv_lhs => rw [show x * ystar = xy from rfl, hxy_rep, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply S R E, IsScalarTower.algebraMap_apply S F E,
        IsScalarTower.algebraMap_apply S F E, mul_div_right_comm,
        ← map_div₀ (algebraMap F E)]
    rw [hz_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨Module.Basis.mk hli (le_of_eq hsp.symm), fun j ↦ by simp [vE]⟩

private lemma fractionRing_galois_norm_trace {S R F E : Type*} [CommRing S]
    [CommRing R] [Algebra S R] [Field F] [Field E]
    [Algebra S F] [Algebra R E] [IsFractionRing S F] [IsFractionRing R E]
    [Algebra S E] [IsScalarTower S R E] [Algebra F E] [IsScalarTower S F E]
    {q : ℕ} (b : Module.Basis (Fin q) S R) (bE : Module.Basis (Fin q) F E)
    (hbE : ∀ j : Fin q, bE j = algebraMap R E (b j))
    {G : Type*} [Group G] [Fintype G] (φ : G →* (R ≃ₐ[S] R))
    (hφ : Function.Injective φ) (hcardG : Nat.card G = q) (g : R) :
    (algebraMap S R (Algebra.norm S g) = ∏ σ : G, φ σ g) ∧
      (algebraMap S R (Algebra.trace S R g) = ∑ σ : G, φ σ g) := by
  classical
  have _ : FiniteDimensional F E := Module.Finite.of_basis bE
  have hfin : Module.finrank F E = q := by rw [Module.finrank_eq_card_basis bE, Fintype.card_fin]
  let Φ : G →* (E ≃ₐ[F] E) :=
    (IsFractionRing.fieldEquivOfAlgEquivHom F E).comp φ
  have hΦ_inj : Function.Injective Φ := by
    intro σ τ hστ
    apply hφ
    ext1 g'
    apply IsFractionRing.injective R E
    have hg' := AlgEquiv.congr_fun hστ (algebraMap R E g')
    change IsFractionRing.fieldEquivOfAlgEquiv F E E (φ σ) (algebraMap R E g') =
      IsFractionRing.fieldEquivOfAlgEquiv F E E (φ τ) (algebraMap R E g') at hg'
    rwa [IsFractionRing.fieldEquivOfAlgEquiv_algebraMap F E E,
      IsFractionRing.fieldEquivOfAlgEquiv_algebraMap F E E] at hg'
  have hcard_le : Fintype.card G ≤ Fintype.card (E ≃ₐ[F] E) :=
    Fintype.card_le_of_injective Φ hΦ_inj
  have hcard_aut_le : Fintype.card (E ≃ₐ[F] E) ≤ Module.finrank F E := AlgEquiv.card_le
  have hcard_aut_eq : Nat.card (E ≃ₐ[F] E) = Module.finrank F E := by
    rw [Nat.card_eq_fintype_card]
    have hG_eq : Fintype.card G = q := by rw [← Nat.card_eq_fintype_card, hcardG]
    omega
  have _ : IsGalois F E := IsGalois.of_card_aut_eq_finrank F E hcard_aut_eq
  have hΦ_bij : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hΦ_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, hcardG, ← Nat.card_eq_fintype_card, hcard_aut_eq, hfin]
  have hmat : Algebra.leftMulMatrix bE (algebraMap R E g) =
      (algebraMap S F).mapMatrix (Algebra.leftMulMatrix b g) := by
    refine Matrix.ext fun i j ↦ ?_
    have hj_rep : g * b j = ∑ r : Fin q, (Algebra.leftMulMatrix b g r j) • b r := by
      conv_lhs => rw [← b.sum_repr (g * b j)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcoeff : b.repr (g * b j) r = Algebra.leftMulMatrix b g r j := by
        rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
        rfl
      rw [← hcoeff]
    have hjE := congrArg (algebraMap R E) hj_rep
    rw [map_mul, map_sum] at hjE
    have hjE' : algebraMap R E g * bE j =
        ∑ r : Fin q, (algebraMap S F (Algebra.leftMulMatrix b g r j)) • bE r := by
      rw [hbE j, hjE]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hbE r,
        ← IsScalarTower.algebraMap_apply S R E, IsScalarTower.algebraMap_apply S F E]
    have hlhs : Algebra.leftMulMatrix bE (algebraMap R E g) i j =
        bE.repr (algebraMap R E g * bE j) i := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    have hsum_apply : ∀ r : Fin q,
        (bE.repr ((algebraMap S F (Algebra.leftMulMatrix b g r j)) • bE r)) i =
          if r = i then algebraMap S F (Algebra.leftMulMatrix b g r j) else 0 := by
      intro r
      rw [bE.repr.map_smul, bE.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [hlhs, hjE', map_sum bE.repr, Finsupp.finsetSum_apply]
    simp_rw [hsum_apply]
    rw [Finset.sum_ite_eq' Finset.univ i (fun r ↦ algebraMap S F (Algebra.leftMulMatrix b g r j))]
    simp [Finset.mem_univ]
  have hnorm_S : algebraMap S F (Algebra.norm S g) = Algebra.norm F (algebraMap R E g) := by
    rw [Algebra.norm_apply, Algebra.norm_apply, ← LinearMap.det_toMatrix b,
      ← LinearMap.det_toMatrix bE, ← Algebra.leftMulMatrix_apply, ← Algebra.leftMulMatrix_apply,
      hmat, RingHom.map_det]
  have htr_S : algebraMap S F (Algebra.trace S R g) =
      Algebra.trace F E (algebraMap R E g) := by
    rw [Algebra.trace_eq_matrix_trace b g, Algebra.trace_eq_matrix_trace bE (algebraMap R E g),
      hmat]
    change algebraMap S F (∑ i : Fin q, Algebra.leftMulMatrix b g i i) =
      ∑ i : Fin q, algebraMap S F (Algebra.leftMulMatrix b g i i)
    exact map_sum (algebraMap S F) _ _
  have hnorm_E : algebraMap R E (algebraMap S R (Algebra.norm S g)) =
      ∏ σ : G, algebraMap R E (φ σ g) := by
    rw [← IsScalarTower.algebraMap_apply S R E,
      IsScalarTower.algebraMap_apply S F E, hnorm_S, Algebra.norm_eq_prod_automorphisms]
    refine Finset.prod_bij (fun τ _ ↦ (Equiv.ofBijective Φ hΦ_bij).symm τ)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun τ₁ _ τ₂ _ h ↦ (Equiv.ofBijective Φ hΦ_bij).symm.injective h)
      (fun σ _ ↦ ⟨Φ σ, Finset.mem_univ _, (Equiv.ofBijective Φ hΦ_bij).symm_apply_apply σ⟩)
      fun τ _ ↦ ?_
    have hτ : Φ ((Equiv.ofBijective Φ hΦ_bij).symm τ) = τ :=
      (Equiv.ofBijective Φ hΦ_bij).apply_symm_apply τ
    conv_lhs => rw [← hτ]
    change IsFractionRing.fieldEquivOfAlgEquiv F E E (φ _) (algebraMap R E g) = _
    rw [IsFractionRing.fieldEquivOfAlgEquiv_algebraMap F E E]
  have htr_E : algebraMap R E (algebraMap S R (Algebra.trace S R g)) =
      ∑ σ : G, algebraMap R E (φ σ g) := by
    rw [← IsScalarTower.algebraMap_apply S R E,
      IsScalarTower.algebraMap_apply S F E, htr_S, _root_.trace_eq_sum_automorphisms]
    refine Finset.sum_bij (fun τ _ ↦ (Equiv.ofBijective Φ hΦ_bij).symm τ)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun τ₁ _ τ₂ _ h ↦ (Equiv.ofBijective Φ hΦ_bij).symm.injective h)
      (fun σ _ ↦ ⟨Φ σ, Finset.mem_univ _, (Equiv.ofBijective Φ hΦ_bij).symm_apply_apply σ⟩)
      fun τ _ ↦ ?_
    have hτ : Φ ((Equiv.ofBijective Φ hΦ_bij).symm τ) = τ :=
      (Equiv.ofBijective Φ hΦ_bij).apply_symm_apply τ
    conv_lhs => rw [← hτ]
    change IsFractionRing.fieldEquivOfAlgEquiv F E E (φ _) (algebraMap R E g) = _
    rw [IsFractionRing.fieldEquivOfAlgEquiv_algebraMap F E E]
  rw [← map_prod (algebraMap R E)] at hnorm_E
  rw [← map_sum (algebraMap R E)] at htr_E
  exact ⟨IsFractionRing.injective R E hnorm_E, IsFractionRing.injective R E htr_E⟩

private theorem substNorm_and_trace_fractionField_eq {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {q : ℕ} (hq : 0 < q) (_hq2 : 2 ≤ q)
    {h : PowerSeries A} (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    {G : Type*} [Group G] [Fintype G]
      (φ : G →* (PowerSeries A ≃ₐ[substSubalgebra h hh0] PowerSeries A))
    (hφ : Function.Injective φ) (hcardG : Nat.card G = q) (g : PowerSeries A) :
    ((substNorm hq hh0 hhmod g).subst h = ∏ σ : G, φ σ g) ∧
      ((substSubalgebraEquiv hq hh0 hhmod).symm
        (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) g)).subst h =
        ∑ σ : G, φ σ g := by
  let S := substSubalgebra h hh0
  let R := PowerSeries A
  let F := FractionRing S
  let E := FractionRing R
  have _ : FaithfulSMul S R := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact Subtype.coe_injective
  let _ : Algebra F E := FractionRing.liftAlgebra S E
  have _ : IsScalarTower S F E := FractionRing.isScalarTower_liftAlgebra S E
  let b := substBasis hq hh0 hhmod
  have hb0 : b ⟨0, hq⟩ = 1 := by simp [b]
  obtain ⟨bE, hbE⟩ := fractionRing_basis_of_basis (S := S) (R := R) (F := F) (E := E) hq b hb0
  have ⟨hnorm, htr⟩ := fractionRing_galois_norm_trace b bE hbE φ hφ hcardG g
  refine ⟨?_, ?_⟩
  · rw [substNorm_subst]
    exact hnorm
  · have hsub : ((substSubalgebraEquiv hq hh0 hhmod).symm (Algebra.trace S R g)).subst h =
        (Algebra.trace S R g : R) := by
      rw [← substSubalgebraEquiv_apply hq hh0 hhmod]
      exact congrArg Subtype.val ((substSubalgebraEquiv hq hh0 hhmod).apply_symm_apply _)
    rw [hsub]
    exact htr

/-- Product formula over `Λ_π`: `(N_f g)(f(T)) = ∏_{ω ∈ Λ_π} g(T +_F ω)` inside
`𝒪[divisionField K T 1]⟦T⟧`. -/
theorem colemanNorm_subst_f_eq_prod_translateSeries {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) [ValuativeRel (divisionField K T 1)]
    [TopologicalSpace (divisionField K T 1)] [IsNonarchimedeanLocalField (divisionField K T 1)]
    [ValuativeExtension K (divisionField K T 1)]
    [ValuativeExtension K₀ (divisionField K T 1)]
    [Fintype (𝒪[K₀] ⧸ Ideal.span {π})] (g : PowerSeries 𝒪[K]) :
    have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
    ((colemanNorm hπ hchar hcard f K g).subst
        (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))).map
        (algebraMap 𝒪[K] 𝒪[divisionField K T 1]) =
      ∏ a : 𝒪[K₀] ⧸ Ideal.span {π},
        substMemMaximalIdeal (R := 𝒪[K]) (L := divisionField K T 1)
          (mem_maximalIdeal_translateSeries f.formalGroup
            (torsionPoint_mem_maximalIdeal f K T 1 a.out)) g := by
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
  let L₁ := divisionField K T 1
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  have _ : IsAdicComplete 𝓂[L₁] 𝒪[L₁] := isAdicComplete_maximalIdeal_integerRing
  let ι := algebraMap 𝒪[K] 𝒪[L₁]
  let h := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
  let h₁ := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[L₁])
  have hh_eq : h.map ι = h₁ := by
    ext k
    simp [h, h₁, ι, PowerSeries.coeff_map, ← IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[K] 𝒪[L₁]]
  have hnorm_map := substNorm_map_of_ringHom ι (pow_pos (Fact.out : p.Prime).pos r)
    (map_algebraMap_f_constantCoeff f) (map_residue_map_algebraMap_f hπ f)
    (map_algebraMap_f_constantCoeff f) (map_residue_map_algebraMap_f hπ f) hh_eq g
  have hLHS : ((colemanNorm hπ hchar hcard f K g).subst h).map ι =
      (substNorm (pow_pos (Fact.out : p.Prime).pos r)
        (map_algebraMap_f_constantCoeff (L := L₁) f)
        (map_residue_map_algebraMap_f (L := L₁) hπ f) (g.map ι)).subst h₁ := by
    rw [PowerSeries.map_subst (.of_constantCoeff_zero (map_algebraMap_f_constantCoeff f))]
    have hmap : (MvPowerSeries.map ι) h = h₁ := hh_eq
    rw [hmap]
    change ((colemanNorm hπ hchar hcard f K g).map ι).subst h₁ = _
    rw [colemanNorm_eq, hnorm_map]
  have _ : Finite (𝒪[K₀] ⧸ Ideal.span {π}) := by
    simpa using finite_quotient_span_pow hπ hcard 1
  have hcardG : Nat.card (Multiplicative (𝒪[K₀] ⧸ Ideal.span {π})) = p ^ r := by
    simpa using natCard_quotient_span_pow hπ hcard 1
  have hprod := (substNorm_and_trace_fractionField_eq (pow_pos (Fact.out : p.Prime).pos r)
    (two_le_pow_of_natCard hcard) (map_algebraMap_f_constantCoeff (L := L₁) f)
    (map_residue_map_algebraMap_f (L := L₁) hπ f) (translateAlgEquivHom hπ f K T)
    (translateAlgEquivHom_injective hπ f K T) hcardG (g.map ι)).1
  rw [hLHS, hprod]
  refine Finset.prod_bij (fun (a : Multiplicative (𝒪[K₀] ⧸ Ideal.span {π})) _ ↦ a.toAdd)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ h) (fun a _ ↦ ⟨Multiplicative.ofAdd a,
      Finset.mem_univ _, rfl⟩) fun a _ ↦ ?_
  change translateAlgEquiv hπ f K T a.toAdd (g.map ι) = _
  rw [translateAlgEquiv_apply, substMemMaximalIdeal_map_algebraMap]

/-- Sum formula over `Λ_π`: `(Tr_f g)(f(T)) = ∑_{ω ∈ Λ_π} g(T +_F ω)` inside
`𝒪[divisionField K T 1]⟦T⟧`. -/
theorem colemanTrace_subst_f_eq_sum_translateSeries {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) [ValuativeRel (divisionField K T 1)]
    [TopologicalSpace (divisionField K T 1)] [IsNonarchimedeanLocalField (divisionField K T 1)]
    [ValuativeExtension K (divisionField K T 1)]
    [ValuativeExtension K₀ (divisionField K T 1)]
    [Fintype (𝒪[K₀] ⧸ Ideal.span {π})] (g : PowerSeries 𝒪[K]) :
    have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
    ((colemanTrace hπ hchar hcard f K g).subst
        (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))).map
        (algebraMap 𝒪[K] 𝒪[divisionField K T 1]) =
      ∑ a : 𝒪[K₀] ⧸ Ideal.span {π},
        substMemMaximalIdeal (R := 𝒪[K]) (L := divisionField K T 1)
          (mem_maximalIdeal_translateSeries f.formalGroup
            (torsionPoint_mem_maximalIdeal f K T 1 a.out)) g := by
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
  let L₁ := divisionField K T 1
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  have _ : IsAdicComplete 𝓂[L₁] 𝒪[L₁] := isAdicComplete_maximalIdeal_integerRing
  let ι := algebraMap 𝒪[K] 𝒪[L₁]
  let h := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
  let h₁ := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[L₁])
  have hh_eq : h.map ι = h₁ := by
    ext k
    simp [h, h₁, ι, PowerSeries.coeff_map, ← IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[K] 𝒪[L₁]]
  let hq := pow_pos (Fact.out : p.Prime).pos r
  have htr_map := substTrace_map_of_ringHom ι hq
    (map_algebraMap_f_constantCoeff (L := K) f) (map_residue_map_algebraMap_f (L := K) hπ f)
    (map_algebraMap_f_constantCoeff (L := L₁) f) (map_residue_map_algebraMap_f (L := L₁) hπ f)
    hh_eq g
  have hLHS : ((colemanTrace hπ hchar hcard f K g).subst h).map ι =
      ((substSubalgebraEquiv hq (map_algebraMap_f_constantCoeff (L := L₁) f)
        (map_residue_map_algebraMap_f (L := L₁) hπ f)).symm
        (Algebra.trace (substSubalgebra h₁ (map_algebraMap_f_constantCoeff (L := L₁) f))
          (PowerSeries 𝒪[L₁]) (g.map ι))).subst h₁ := by
    rw [PowerSeries.map_subst (.of_constantCoeff_zero (map_algebraMap_f_constantCoeff f))]
    have hmap : (MvPowerSeries.map ι) h = h₁ := hh_eq
    rw [hmap]
    change ((colemanTrace hπ hchar hcard f K g).map ι).subst h₁ = _
    rw [colemanTrace_eq, htr_map]
  have _ : Finite (𝒪[K₀] ⧸ Ideal.span {π}) := by
    simpa using finite_quotient_span_pow hπ hcard 1
  have hcardG : Nat.card (Multiplicative (𝒪[K₀] ⧸ Ideal.span {π})) = p ^ r := by
    simpa using natCard_quotient_span_pow hπ hcard 1
  have hsum := (substNorm_and_trace_fractionField_eq (pow_pos (Fact.out : p.Prime).pos r)
    (two_le_pow_of_natCard hcard) (map_algebraMap_f_constantCoeff (L := L₁) f)
    (map_residue_map_algebraMap_f (L := L₁) hπ f) (translateAlgEquivHom hπ f K T)
    (translateAlgEquivHom_injective hπ f K T) hcardG (g.map ι)).2
  rw [hLHS, hsum]
  refine Finset.sum_bij (fun (a : Multiplicative (𝒪[K₀] ⧸ Ideal.span {π})) _ ↦ a.toAdd)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ h) (fun a _ ↦ ⟨Multiplicative.ofAdd a,
      Finset.mem_univ _, rfl⟩) fun a _ ↦ ?_
  change translateAlgEquiv hπ f K T a.toAdd (g.map ι) = _
  rw [translateAlgEquiv_apply, substMemMaximalIdeal_map_algebraMap]

end ProductAndSumFormulas

end PaperLib.LubinTate
