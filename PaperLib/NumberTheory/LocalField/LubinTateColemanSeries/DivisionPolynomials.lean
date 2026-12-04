module

public import PaperLib.Algebra.Module.FormalGroupsModules.LubinTate
public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.EvaluationBridge
public import TauCeti.NumberTheory.LocalField.Unramified.Basic

/-!
# Lubin--Tate Iterated Series and Eisenstein Division Polynomials

Over the integer ring `𝒪[K₀]` of a nonarchimedean local field `K₀`, building on the iterated
Frobenius series `PaperLib.FrobeniusSeries.iterSeries` (`f^{[n]}(T) = [π ^ n]_f(T)`), this
module defines and proves under standard Lean axioms:

1. The primitive division series `primitiveSeries f (n + 1) = f^{[n+1]}(T) / f^{[n]}(T)` and the
   multiplicative factorization `iterSeries_mul_primitiveSeries` (`f^{[n+1]} = f^{[n]} · Φ_{n+1}`).
2. Their Weierstrass distinguished polynomial factors `divisionPoly` (degree `(p ^ r) ^ n`) and
   `primitiveDivisionPoly` (Eisenstein at `𝓂[K₀]` and over unramified extensions `𝒪[K]`, degree
   `(p ^ r) ^ (n - 1) * (p ^ r - 1)`).

## Main definitions

* `PaperLib.LubinTate.primitiveSeries`: the primitive division series `Φ_n(T)` satisfying
  `f^{[n+1]}(T) = f^{[n]}(T) · Φ_{n+1}(T)`.
* `PaperLib.LubinTate.divisionPoly`: the full `n`-th Lubin--Tate division polynomial obtained as
  the Weierstrass distinguished polynomial factor of `f^{[n]}(T)`.
* `PaperLib.LubinTate.primitiveDivisionPoly`: the `n`-th primitive Lubin--Tate division
  polynomial obtained as the Weierstrass distinguished polynomial factor of `Φ_n(T)`.

## Main results

* `PaperLib.LubinTate.iterSeries_constantCoeff`,
  `PaperLib.LubinTate.iterSeries_mul_primitiveSeries`, and
  `PaperLib.LubinTate.constantCoeff_primitiveSeries_succ`: constant coefficients and the
  multiplicative factorization relating iterated and primitive division series.
* `PaperLib.LubinTate.map_residue_iterSeries` and
  `PaperLib.LubinTate.map_residue_primitiveSeries_succ`: residue-field reductions modulo `𝓂[K₀]`.
* `PaperLib.LubinTate.isWeierstrassFactorization_divisionPoly`,
  `PaperLib.LubinTate.isWeierstrassFactorization_primitiveDivisionPoly_succ`,
  `PaperLib.LubinTate.isDistinguishedAt_divisionPoly`, and
  `PaperLib.LubinTate.isDistinguishedAt_primitiveDivisionPoly`: Weierstrass factorizations and
  distinguishedness at `𝓂[K₀]`.
* `PaperLib.LubinTate.natDegree_divisionPoly`,
  `PaperLib.LubinTate.natDegree_primitiveDivisionPoly_succ`, and
  `PaperLib.LubinTate.divisionPoly_succ`: degree formulas and the factorization
  `divisionPoly ... (n + 1) = divisionPoly ... n * primitiveDivisionPoly ... (n + 1)`.
* `PaperLib.LubinTate.isEisensteinAt_primitiveDivisionPoly_succ` and
  `PaperLib.LubinTate.isEisensteinAt_map_primitiveDivisionPoly_succ`: Eisenstein criterion for
  primitive division polynomials over `𝒪[K₀]` and over unramified local extensions `𝒪[K]`.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Filter Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace PaperLib.LubinTate

/-! ### 1. Primitive division series and iterated Frobenius series properties -/

section DivisionPolynomials

/-- The primitive division series `Φ_n(T)`: `Φ_0(T) = T`, and `Φ_{n+1}(T) = g(f^{[n]}(T))` where
`f(T) = T · g(T)`. Thus `f^{[n+1]}(T) = f^{[n]}(T) · Φ_{n+1}(T)` for all `n`. -/
@[expose] noncomputable def primitiveSeries {A : Type*} [CommRing A] {p r : ℕ} {π : A}
    (f : FrobeniusSeries p r π) : ℕ → PowerSeries A
  | 0 => PowerSeries.X
  | n + 1 => (shiftQuot f.toPowerSeries).subst (FrobeniusSeries.iterSeries f n)

/-- The zeroth primitive division series `primitiveSeries f 0` is `PowerSeries.X`. -/
@[simp] theorem primitiveSeries_zero {A : Type*} [CommRing A] {p r : ℕ} {π : A}
    (f : FrobeniusSeries p r π) : primitiveSeries f 0 = PowerSeries.X := rfl

/-- The `(n + 1)`-st primitive division series substitutes `FrobeniusSeries.iterSeries f n` into
the shifted quotient `shiftQuot f.toPowerSeries`. -/
@[simp] theorem primitiveSeries_succ {A : Type*} [CommRing A] {p r : ℕ} {π : A}
    (f : FrobeniusSeries p r π) (n : ℕ) :
    primitiveSeries f (n + 1) =
      (shiftQuot f.toPowerSeries).subst (FrobeniusSeries.iterSeries f n) := rfl

/-- Every iterate `FrobeniusSeries.iterSeries f n` has zero constant coefficient. -/
theorem iterSeries_constantCoeff {A : Type*} [CommRing A] {p r : ℕ} {π : A}
    (f : FrobeniusSeries p r π) :
    ∀ n : ℕ, (FrobeniusSeries.iterSeries f n).constantCoeff = 0
  | 0 => by simp
  | n + 1 => by
    rw [FrobeniusSeries.iterSeries_succ]
    exact PowerSeries.constantCoeff_subst_eq_zero (iterSeries_constantCoeff f n)
      f.toPowerSeries f.zero_constantCoeff

/-- Multiplicative factorization `f^{[n+1]}(T) = f^{[n]}(T) · Φ_{n+1}(T)`. -/
theorem iterSeries_mul_primitiveSeries {A : Type*} [CommRing A] {p r : ℕ} {π : A}
    (f : FrobeniusSeries p r π) (n : ℕ) :
    FrobeniusSeries.iterSeries f (n + 1) =
      FrobeniusSeries.iterSeries f n * primitiveSeries f (n + 1) := by
  have hsub : PowerSeries.HasSubst (FrobeniusSeries.iterSeries f n) :=
    .of_constantCoeff_zero' (iterSeries_constantCoeff f n)
  rw [FrobeniusSeries.iterSeries_succ, primitiveSeries_succ]
  conv_lhs => rw [← X_mul_shiftQuot f.zero_constantCoeff]
  rw [← PowerSeries.coe_substAlgHom hsub, map_mul, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hsub]

/-- The constant coefficient of `primitiveSeries f (n + 1)` equals the uniformizer `π`. -/
theorem constantCoeff_primitiveSeries_succ {A : Type*} [CommRing A] {p r : ℕ} {π : A}
    (f : FrobeniusSeries p r π) (n : ℕ) :
    (primitiveSeries f (n + 1)).constantCoeff = π := by
  rw [primitiveSeries_succ, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_subst_eq_sum_range (shiftQuot f.toPowerSeries)
      (iterSeries_constantCoeff f n) 0,
    Finset.sum_range_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftQuot, f.coeff_one]

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀]

private lemma map_residue_shiftQuot {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) :
    (shiftQuot f.toPowerSeries).map (residue 𝒪[K₀]) =
      PowerSeries.X ^ (p ^ r - 1) := by
  have : IsLubinTateUniformizer p r π :=
    isLubinTateUniformizer_of_irreducible hπ hchar hcard
  have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p (Fact.out : p.Prime).pos
  have hres_mul : PowerSeries.X * (shiftQuot f.toPowerSeries).map (residue 𝒪[K₀]) =
      PowerSeries.X * PowerSeries.X ^ (p ^ r - 1) := by
    conv_lhs =>
      rw [← PowerSeries.map_X (residue 𝒪[K₀]), ← map_mul, X_mul_shiftQuot f.zero_constantCoeff]
    rw [← pow_succ', Nat.sub_add_cancel h1]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_X_pow]
    obtain ⟨c, hc⟩ := f.dvd_coeff_sub_X_pow n
    have hmem : PowerSeries.coeff n (f.toPowerSeries - PowerSeries.X ^ p ^ r) ∈ 𝓂[K₀] := by
      rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]; exact ⟨c, hc⟩
    have h0 := (residue_eq_zero_iff _).2 hmem
    rw [map_sub, map_sub, PowerSeries.coeff_X_pow, sub_eq_zero] at h0
    simpa [PowerSeries.coeff_X_pow] using h0
  exact mul_left_cancel₀ PowerSeries.X_ne_zero hres_mul

/-- Modulo `𝓂[K₀]`, the `n`-th iterate `FrobeniusSeries.iterSeries f n` reduces to
`PowerSeries.X ^ ((p ^ r) ^ n)`. -/
theorem map_residue_iterSeries {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) :
    ∀ n : ℕ, (FrobeniusSeries.iterSeries f n).map (residue 𝒪[K₀]) =
      PowerSeries.X ^ ((p ^ r) ^ n)
  | 0 => by simp
  | n + 1 => by
    have hsub : PowerSeries.HasSubst (FrobeniusSeries.iterSeries f n) :=
      .of_constantCoeff_zero' (iterSeries_constantCoeff f n)
    have hfres : f.toPowerSeries.map (residue 𝒪[K₀]) = PowerSeries.X ^ p ^ r := by
      ext k
      rw [PowerSeries.coeff_map]
      obtain ⟨c, hc⟩ := f.dvd_coeff_sub_X_pow k
      have hmem : PowerSeries.coeff k (f.toPowerSeries - PowerSeries.X ^ p ^ r) ∈ 𝓂[K₀] := by
        rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]; exact ⟨c, hc⟩
      have h0 := (residue_eq_zero_iff _).2 hmem
      rw [map_sub, map_sub, PowerSeries.coeff_X_pow, sub_eq_zero] at h0
      simpa [PowerSeries.coeff_X_pow] using h0
    have hsub_res :
        PowerSeries.HasSubst ((FrobeniusSeries.iterSeries f n).map (residue 𝒪[K₀])) :=
      .of_constantCoeff_zero' (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff, iterSeries_constantCoeff, map_zero])
    have hm := PowerSeries.map_subst (h := residue 𝒪[K₀]) hsub f.toPowerSeries
    rw [FrobeniusSeries.iterSeries_succ]
    change MvPowerSeries.map (residue 𝒪[K₀])
      (f.toPowerSeries.subst (FrobeniusSeries.iterSeries f n)) =
      PowerSeries.X ^ ((p ^ r) ^ (n + 1))
    rw [hm, show (f.toPowerSeries.map (residue 𝒪[K₀])) = PowerSeries.X ^ p ^ r from hfres]
    change PowerSeries.subst (PowerSeries.map (residue 𝒪[K₀]) (FrobeniusSeries.iterSeries f n))
      (PowerSeries.X ^ p ^ r) = PowerSeries.X ^ ((p ^ r) ^ (n + 1))
    rw [← PowerSeries.coe_substAlgHom hsub_res, map_pow,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsub_res,
      map_residue_iterSeries hπ hchar hcard f n, ← pow_mul, ← pow_succ]

/-- Modulo `𝓂[K₀]`, the primitive division series `primitiveSeries f (n + 1)` reduces to
`PowerSeries.X ^ ((p ^ r) ^ n * (p ^ r - 1))`. -/
theorem map_residue_primitiveSeries_succ {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (n : ℕ) :
    (primitiveSeries f (n + 1)).map (residue 𝒪[K₀]) =
      PowerSeries.X ^ ((p ^ r) ^ n * (p ^ r - 1)) := by
  have hsub : PowerSeries.HasSubst (FrobeniusSeries.iterSeries f n) :=
    .of_constantCoeff_zero' (iterSeries_constantCoeff f n)
  have hsub_res :
      PowerSeries.HasSubst ((FrobeniusSeries.iterSeries f n).map (residue 𝒪[K₀])) :=
    .of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, iterSeries_constantCoeff, map_zero])
  have hm := PowerSeries.map_subst (h := residue 𝒪[K₀]) hsub (shiftQuot f.toPowerSeries)
  rw [primitiveSeries_succ]
  change MvPowerSeries.map (residue 𝒪[K₀])
    ((shiftQuot f.toPowerSeries).subst (FrobeniusSeries.iterSeries f n)) = _
  rw [hm]
  change ((shiftQuot f.toPowerSeries).map (residue 𝒪[K₀])).subst
      ((FrobeniusSeries.iterSeries f n).map (residue 𝒪[K₀])) = _
  rw [map_residue_shiftQuot hπ hchar hcard f,
    ← PowerSeries.coe_substAlgHom hsub_res, map_pow,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsub_res,
    map_residue_iterSeries hπ hchar hcard f n, ← pow_mul]

/-- The reduction of `FrobeniusSeries.iterSeries f n` modulo `𝓂[K₀]` is nonzero. -/
theorem map_residue_iterSeries_ne_zero {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) (n : ℕ) :
    (FrobeniusSeries.iterSeries f n).map (residue 𝒪[K₀]) ≠ 0 := by
  rw [map_residue_iterSeries hπ hchar hcard f n]
  exact pow_ne_zero _ PowerSeries.X_ne_zero

/-- The reduction of `primitiveSeries f (n + 1)` modulo `𝓂[K₀]` is nonzero. -/
theorem map_residue_primitiveSeries_succ_ne_zero {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (n : ℕ) :
    (primitiveSeries f (n + 1)).map (residue 𝒪[K₀]) ≠ 0 := by
  rw [map_residue_primitiveSeries_succ hπ hchar hcard f n]
  exact pow_ne_zero _ PowerSeries.X_ne_zero

/-- The full `n`-th Lubin--Tate division polynomial `divisionPoly` obtained via Weierstrass
factorization of `f^{[n]}(T)`: a distinguished monic polynomial of degree `(p ^ r) ^ n` whose
associated series in `𝒪[K₀]⟦T⟧` equals `f^{[n]}(T)` up to a power-series unit. -/
@[expose] noncomputable def divisionPoly {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) (n : ℕ) : Polynomial 𝒪[K₀] :=
  let _ : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing
  (FrobeniusSeries.iterSeries f n).weierstrassDistinguished
    (map_residue_iterSeries_ne_zero hπ hchar hcard f n)

/-- The `n`-th primitive Lubin--Tate division polynomial (`n ≥ 1`): the Weierstrass distinguished
polynomial factor of `Φ_n(T)` (`f^{[n]}(T) / f^{[n-1]}(T)`), Eisenstein at `𝓂[K₀]` of degree
`(p ^ r) ^ (n - 1) * (p ^ r - 1)`. For `n = 0`, returns `Polynomial.X`. -/
@[expose] noncomputable def primitiveDivisionPoly {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) : ℕ → Polynomial 𝒪[K₀]
  | 0 => Polynomial.X
  | n + 1 =>
      let _ : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing
      (primitiveSeries f (n + 1)).weierstrassDistinguished
        (map_residue_primitiveSeries_succ_ne_zero hπ hchar hcard f n)

/-- At `n = 0`, `primitiveDivisionPoly` is `Polynomial.X`. -/
@[simp] theorem primitiveDivisionPoly_zero {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) :
    primitiveDivisionPoly hπ hchar hcard f 0 = Polynomial.X := rfl

/-- `divisionPoly` and `weierstrassUnit` give a Weierstrass factorization of
`FrobeniusSeries.iterSeries f n`. -/
theorem isWeierstrassFactorization_divisionPoly {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) (n : ℕ) :
    let _ : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing
    (FrobeniusSeries.iterSeries f n).IsWeierstrassFactorization (divisionPoly hπ hchar hcard f n)
      ((FrobeniusSeries.iterSeries f n).weierstrassUnit
        (map_residue_iterSeries_ne_zero hπ hchar hcard f n)) := by
  have : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing
  exact PowerSeries.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit _

/-- `primitiveDivisionPoly ... (n + 1)` and `weierstrassUnit` give a Weierstrass factorization
of `primitiveSeries f (n + 1)`. -/
theorem isWeierstrassFactorization_primitiveDivisionPoly_succ {p r : ℕ} [Fact p.Prime]
    {π : 𝒪[K₀]} (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (n : ℕ) :
    let _ : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing
    (primitiveSeries f (n + 1)).IsWeierstrassFactorization
      (primitiveDivisionPoly hπ hchar hcard f (n + 1))
      ((primitiveSeries f (n + 1)).weierstrassUnit
        (map_residue_primitiveSeries_succ_ne_zero hπ hchar hcard f n)) := by
  have : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing
  exact PowerSeries.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit _

/-- The `n`-th division polynomial `divisionPoly` is distinguished at `𝓂[K₀]`. -/
theorem isDistinguishedAt_divisionPoly {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) (n : ℕ) :
    (divisionPoly hπ hchar hcard f n).IsDistinguishedAt 𝓂[K₀] := by
  have : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing
  exact PowerSeries.isDistinguishedAt_weierstrassDistinguished
    (map_residue_iterSeries_ne_zero hπ hchar hcard f n)

/-- Every primitive division polynomial `primitiveDivisionPoly ... n` is distinguished at
`𝓂[K₀]`. -/
theorem isDistinguishedAt_primitiveDivisionPoly {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) (n : ℕ) :
    (primitiveDivisionPoly hπ hchar hcard f n).IsDistinguishedAt 𝓂[K₀] := by
  cases n with
  | zero =>
    refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X⟩
    simp only [primitiveDivisionPoly, Polynomial.natDegree_X] at hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [primitiveDivisionPoly]
  | succ n =>
    have : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing
    exact PowerSeries.isDistinguishedAt_weierstrassDistinguished
      (map_residue_primitiveSeries_succ_ne_zero hπ hchar hcard f n)

/-- The degree of `divisionPoly ... n` equals `(p ^ r) ^ n`. -/
theorem natDegree_divisionPoly {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) (n : ℕ) :
    (divisionPoly hπ hchar hcard f n).natDegree = (p ^ r) ^ n := by
  have hwf := isWeierstrassFactorization_divisionPoly hπ hchar hcard f n
  rw [hwf.natDegree_eq_toNat_order_map, map_residue_iterSeries hπ hchar hcard f n,
    PowerSeries.order_X_pow, ENat.toNat_natCast]

/-- The degree of `primitiveDivisionPoly ... (n + 1)` equals `(p ^ r) ^ n * (p ^ r - 1)`. -/
theorem natDegree_primitiveDivisionPoly_succ {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (n : ℕ) :
    (primitiveDivisionPoly hπ hchar hcard f (n + 1)).natDegree =
      (p ^ r) ^ n * (p ^ r - 1) := by
  have hwf := isWeierstrassFactorization_primitiveDivisionPoly_succ hπ hchar hcard f n
  rw [hwf.natDegree_eq_toNat_order_map,
    map_residue_primitiveSeries_succ hπ hchar hcard f n, PowerSeries.order_X_pow,
    ENat.toNat_natCast]

/-- Successive division polynomials satisfy `D_{n+1} = D_n * P_{n+1}`. -/
theorem divisionPoly_succ {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (n : ℕ) :
    divisionPoly hπ hchar hcard f (n + 1) =
      divisionPoly hπ hchar hcard f n * primitiveDivisionPoly hπ hchar hcard f (n + 1) := by
  have : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing
  have hmul : FrobeniusSeries.iterSeries f (n + 1) =
      FrobeniusSeries.iterSeries f n * primitiveSeries f (n + 1) :=
    iterSeries_mul_primitiveSeries f n
  have hne :
      (FrobeniusSeries.iterSeries f n * primitiveSeries f (n + 1)).map (residue 𝒪[K₀]) ≠ 0 := by
    rw [← hmul]
    exact map_residue_iterSeries_ne_zero hπ hchar hcard f (n + 1)
  have hwd := PowerSeries.weierstrassDistinguished_mul (g := FrobeniusSeries.iterSeries f n)
    (g' := primitiveSeries f (n + 1)) hne
  simpa only [divisionPoly, primitiveDivisionPoly, hmul] using hwd

/-- Every primitive division polynomial `primitiveDivisionPoly ... (n + 1)` is Eisenstein at
`𝓂[K₀]`. -/
theorem isEisensteinAt_primitiveDivisionPoly_succ {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (n : ℕ) :
    (primitiveDivisionPoly hπ hchar hcard f (n + 1)).IsEisensteinAt 𝓂[K₀] := by
  have : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing
  have hd := isDistinguishedAt_primitiveDivisionPoly hπ hchar hcard f (n + 1)
  refine hd.monic.isEisensteinAt_of_mem_of_notMem (Ideal.IsMaximal.ne_top inferInstance)
    (fun hk ↦ hd.mem hk) ?_
  have heq := PowerSeries.eq_weierstrassDistinguished_mul_weierstrassUnit
    (map_residue_primitiveSeries_succ_ne_zero hπ hchar hcard f n)
  have hu : IsUnit ((primitiveSeries f (n + 1)).weierstrassUnit
      (map_residue_primitiveSeries_succ_ne_zero hπ hchar hcard f n)) :=
    PowerSeries.isUnit_weierstrassUnit _
  have hu0 : IsUnit (PowerSeries.constantCoeff ((primitiveSeries f (n + 1)).weierstrassUnit
      (map_residue_primitiveSeries_succ_ne_zero hπ hchar hcard f n))) :=
    PowerSeries.isUnit_iff_constantCoeff.1 hu
  have hconst := congrArg PowerSeries.constantCoeff heq
  rw [map_mul, constantCoeff_primitiveSeries_succ, ← PowerSeries.coeff_zero_eq_constantCoeff,
    Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff] at hconst
  intro hsq
  have hpi : π ∈ 𝓂[K₀] ^ 2 := by
    rw [hconst]
    exact Ideal.mul_mem_right _ _ hsq
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hpi
  obtain ⟨c, hc⟩ := hpi
  have hmul : 1 = π * c := mul_left_cancel₀ hπ.ne_zero (by linear_combination hc)
  exact hπ.not_isUnit (IsUnit.of_mul_eq_one c hmul.symm)

/-- Over any unramified local extension `K / K₀`, the base change of
`primitiveDivisionPoly ... (n + 1)` to `𝒪[K]` remains Eisenstein at `𝓂[K]`. -/
theorem isEisensteinAt_map_primitiveDivisionPoly_succ {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hr : 0 < r) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (n : ℕ)
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K]
    [TauCeti.IsUnramified K₀ K] :
    ((primitiveDivisionPoly hπ hchar hcard f (n + 1)).map
      (algebraMap 𝒪[K₀] 𝒪[K])).IsEisensteinAt 𝓂[K] := by
  have heis := isEisensteinAt_primitiveDivisionPoly_succ hπ hchar hcard f n
  have hmon : ((primitiveDivisionPoly hπ hchar hcard f (n + 1)).map
      (algebraMap 𝒪[K₀] 𝒪[K])).Monic :=
    (isDistinguishedAt_primitiveDivisionPoly hπ hchar hcard f (n + 1)).monic.map _
  refine hmon.isEisensteinAt_of_mem_of_notMem (Ideal.IsMaximal.ne_top inferInstance) ?_ ?_
  · intro k hk
    rw [Polynomial.coeff_map]
    rw [(isDistinguishedAt_primitiveDivisionPoly hπ hchar hcard f (n + 1)).monic.natDegree_map]
      at hk
    have hmem : algebraMap 𝒪[K₀] 𝒪[K]
        ((primitiveDivisionPoly hπ hchar hcard f (n + 1)).coeff k) ∈
        𝓂[K₀].map (algebraMap 𝒪[K₀] 𝒪[K]) := Ideal.mem_map_of_mem _ (heis.mem hk)
    rwa [TauCeti.IsUnramified.map_maximalIdeal] at hmem
  · rw [Polynomial.coeff_map]
    set c₀ := (primitiveDivisionPoly hπ hchar hcard f (n + 1)).coeff 0
    have hπ_unr : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) :=
      TauCeti.IsUnramified.irreducible_algebraMap hπ
    have hmem0 : c₀ ∈ 𝓂[K₀] := by
      have hpos : 0 < (primitiveDivisionPoly hπ hchar hcard f (n + 1)).natDegree := by
        rw [natDegree_primitiveDivisionPoly_succ]
        exact mul_pos (pow_pos (pow_pos (Fact.out : p.Prime).pos r) n)
          (Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hr.ne'))
      exact heis.mem hpos
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem0
    obtain ⟨u, hu⟩ := hmem0
    have hu_unit : IsUnit u := by
      by_contra hnu
      have hum : u ∈ 𝓂[K₀] := (IsLocalRing.mem_maximalIdeal _).2 hnu
      have hsq : c₀ ∈ 𝓂[K₀] ^ 2 := by
        rw [hu, pow_two]
        exact Ideal.mul_mem_mul (hπ.maximalIdeal_eq ▸ Ideal.subset_span rfl) hum
      exact heis.notMem hsq
    intro hsqK
    change algebraMap 𝒪[K₀] 𝒪[K] c₀ ∈ 𝓂[K] ^ 2 at hsqK
    rw [hu, map_mul, hπ_unr.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hsqK
    obtain ⟨d, hd⟩ := hsqK
    have hpi_sq : (algebraMap 𝒪[K₀] 𝒪[K] π) ^ 2 =
        algebraMap 𝒪[K₀] 𝒪[K] π * algebraMap 𝒪[K₀] 𝒪[K] π := by ring
    rw [hpi_sq, mul_assoc] at hd
    have heq : algebraMap 𝒪[K₀] 𝒪[K] u = algebraMap 𝒪[K₀] 𝒪[K] π * d :=
      mul_left_cancel₀ hπ_unr.ne_zero (by linear_combination hd)
    have hunitK : IsUnit (algebraMap 𝒪[K₀] 𝒪[K] π * d) := heq ▸ hu_unit.map _
    exact hπ_unr.not_isUnit (isUnit_of_mul_isUnit_left hunitK)

end DivisionPolynomials

end PaperLib.LubinTate
