module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.ColemanContraction

import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.DivisionNormTrace
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Coleman Approximation and Surjectivity for Norm-Compatible Towers

Over a finite unramified extension `K / K₀` of nonarchimedean local fields, a uniformizer
`π : 𝒪[K₀]` (`CharP 𝓀[K₀] p`, `Nat.card 𝓀[K₀] = p ^ r`), a Frobenius series `f ∈ 𝒪[K₀]⟦T⟧`,
and a Lubin--Tate division tower `T : LubinTateTower f Ω`, this module builds the integral
evaluation bridge `evalDivisionFieldInt`, Frobenius iteration identities, and the explicit
adic approximation `colemanApproxSeries` realizing any `u : NormCompatibleIntTower f K T`:

1. **Frobenius iteration and division-field evaluation**:
   Commutation of `colemanNorm` with `frobeniusPowerSeries` iterates, basic linearity and
   substitution identities for `(frobeniusPowerSeries K₀ K).symm^[m]`, and the division-tower
   evaluation `evalDivisionFieldInt` together with its norm-compatibility identity
   `evalDivisionFieldInt_norm_succ`.
2. **Adic approximation and existence (`colemanApproxSeries`)**:
   Lifting `u_n` to `h_n ∈ 𝒪[K]⟦T⟧`, shifting by `φ^{n+1}`, and passing to Coleman fixed
   points `H_n = lim_{m → ∞} Ψ^m(φ^{n+1} h_n)` yields a `(π, T)`-Cauchy sequence whose
   limit `colemanApproxSeries` satisfies `N_f(g) = g^φ` (`colemanNorm_colemanApproxSeries`)
   and `(φ^{-(k+1)} g)(v_{k+1}) = u_k` (`evalDivisionFieldInt_colemanApproxSeries`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LubinTate.evalDivisionFieldInt`: evaluation of `g ∈ 𝒪[K]⟦T⟧` at `v_{n+1}` in
  `divisionField K T (n + 1)` without explicit local-field instance threading across `n`.
* `PaperLib.LubinTate.colemanApproxSeries`: explicit `(π, T)`-adic limit power series in
  `𝒪[K]⟦T⟧` realizing an integral norm-compatible tower `u : NormCompatibleIntTower f K T`.

## Main results

* `PaperLib.LubinTate.withDivisionFieldInstances`: helper supplying local-field and
  valuative-extension instances on `divisionField K T n`.
* `PaperLib.LubinTate.colemanNorm_iterate_frobenius`,
  `PaperLib.LubinTate.colemanNorm_iterate_frobenius_symm`, and
  `PaperLib.LubinTate.colemanStep_iterate_frobenius_add`: commutation of `colemanNorm` and
  `colemanStep` with iterates of `frobeniusPowerSeries` and its inverse.
* `PaperLib.LubinTate.frobeniusPowerSeries_symm_iterate_iterate`,
  `PaperLib.LubinTate.frobeniusPowerSeries_iterate_one`,
  `PaperLib.LubinTate.frobeniusPowerSeries_iterate_mul`,
  `PaperLib.LubinTate.frobeniusPowerSeries_iterate_sub`,
  `PaperLib.LubinTate.frobeniusPowerSeries_iterate_C_algebraMap`, and
  `PaperLib.LubinTate.frobeniusPowerSeries_iterate_subst`: algebraic and substitution
  identities for iterates of `(frobeniusPowerSeries K₀ K).symm`.
* `PaperLib.LubinTate.evalDivisionFieldInt_eq`,
  `PaperLib.LubinTate.evalDivisionFieldInt_mem_integerRing`,
  `PaperLib.LubinTate.evalDivisionFieldInt_one`,
  `PaperLib.LubinTate.evalDivisionFieldInt_mul`, and
  `PaperLib.LubinTate.evalDivisionFieldInt_norm_succ`: evaluation, integrality,
  multiplicativity, and division-tower norm compatibility for `evalDivisionFieldInt`.
* `PaperLib.LubinTate.colemanNorm_colemanApproxSeries` and
  `PaperLib.LubinTate.evalDivisionFieldInt_colemanApproxSeries`: `colemanApproxSeries`
  satisfies `N_f(g) = g^φ` and evaluates along `φ^{-(k+1)}` at `v_{k+1}` to `u_k`.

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

/-! ### 1. Frobenius iteration identities and division-field integer evaluation -/

section EvaluationAndFrobenius

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}

omit [Fact p.Prime] in
/-- Helper introducing local-field and valuative-extension instances for `divisionField K T n`. -/
theorem withDivisionFieldInstances {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) {P : Prop}
    (h : ∀ [ValuativeRel ↥(divisionField K T n)] [TopologicalSpace ↥(divisionField K T n)]
      [IsNonarchimedeanLocalField ↥(divisionField K T n)]
      [ValuativeExtension K ↥(divisionField K T n)]
      [ValuativeExtension K₀ ↥(divisionField K T n)]
      [ValuativeExtension ↥(divisionField K T n) Ω], P) : P := by
  have _ : Module.Finite K (divisionField K T n) := finite_divisionField K T n
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω (divisionField K T n)
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω (divisionField K T n)
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω (divisionField K T n)
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω (divisionField K T n)
  have _ : ValuativeExtension K₀ (divisionField K T n) :=
    ValuativeExtension.trans K₀ K (divisionField K T n)
  have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) (divisionField K T n)
  exact h

/-- `colemanNorm` commutes with iterates of `frobeniusPowerSeries`. -/
theorem colemanNorm_iterate_frobenius (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (m : ℕ) (g : PowerSeries 𝒪[K]) :
    colemanNorm hπ hchar hcard f K ((frobeniusPowerSeries K₀ K)^[m] g) =
      (frobeniusPowerSeries K₀ K)^[m] (colemanNorm hπ hchar hcard f K g) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      colemanNorm_frobeniusPowerSeries, ih]

/-- `colemanNorm` commutes with iterates of `(frobeniusPowerSeries).symm`. -/
theorem colemanNorm_iterate_frobenius_symm (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (m : ℕ) (g : PowerSeries 𝒪[K]) :
    colemanNorm hπ hchar hcard f K ((frobeniusPowerSeries K₀ K).symm^[m] g) =
      (frobeniusPowerSeries K₀ K).symm^[m] (colemanNorm hπ hchar hcard f K g) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      colemanNorm_frobeniusPowerSeries_symm, ih]

omit [Fact p.Prime] in
/-- Iterating `φ⁻¹` cancels iterating `φ` on `𝒪[K]⟦T⟧`. -/
theorem frobeniusPowerSeries_symm_iterate_iterate (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (m : ℕ) (g : PowerSeries 𝒪[K]) :
    (frobeniusPowerSeries K₀ K).symm^[m] ((frobeniusPowerSeries K₀ K)^[m] g) = g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply (frobeniusPowerSeries K₀ K).symm,
      Function.iterate_succ_apply' (frobeniusPowerSeries K₀ K), AlgEquiv.symm_apply_apply, ih]

/-- Action of `colemanStep` on `φ^{m+1}(g)`. -/
theorem colemanStep_iterate_frobenius_add (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (m : ℕ) (g : PowerSeries 𝒪[K]) :
    colemanStep hπ hchar hcard f K ((frobeniusPowerSeries K₀ K)^[m + 1] g) =
      (frobeniusPowerSeries K₀ K)^[m] (colemanNorm hπ hchar hcard f K g) := by
  rw [colemanStep_apply, colemanNorm_iterate_frobenius, Function.iterate_succ_apply',
    AlgEquiv.symm_apply_apply]

omit [Fact p.Prime] in
/-- Iterating `(frobeniusPowerSeries K₀ K).symm` preserves `1 : PowerSeries 𝒪[K]`. -/
theorem frobeniusPowerSeries_iterate_one (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (m : ℕ) :
    (frobeniusPowerSeries K₀ K).symm^[m] (1 : PowerSeries 𝒪[K]) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_one]

omit [Fact p.Prime] in
/-- Iterating `(frobeniusPowerSeries K₀ K).symm` preserves multiplication in `𝒪[K]⟦T⟧`. -/
theorem frobeniusPowerSeries_iterate_mul (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (m : ℕ) (a b : PowerSeries 𝒪[K]) :
    (frobeniusPowerSeries K₀ K).symm^[m] (a * b) =
      (frobeniusPowerSeries K₀ K).symm^[m] a * (frobeniusPowerSeries K₀ K).symm^[m] b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_mul,
      ← Function.iterate_succ_apply' (frobeniusPowerSeries K₀ K).symm,
      ← Function.iterate_succ_apply' (frobeniusPowerSeries K₀ K).symm]

omit [Fact p.Prime] in
/-- Iterating `(frobeniusPowerSeries K₀ K).symm` preserves subtraction in `𝒪[K]⟦T⟧`. -/
theorem frobeniusPowerSeries_iterate_sub (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (m : ℕ) (a b : PowerSeries 𝒪[K]) :
    (frobeniusPowerSeries K₀ K).symm^[m] (a - b) =
      (frobeniusPowerSeries K₀ K).symm^[m] a - (frobeniusPowerSeries K₀ K).symm^[m] b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sub,
      ← Function.iterate_succ_apply' (frobeniusPowerSeries K₀ K).symm,
      ← Function.iterate_succ_apply' (frobeniusPowerSeries K₀ K).symm]

omit [Fact p.Prime] in
/-- Iterating `(frobeniusPowerSeries K₀ K).symm` fixes constants from `𝒪[K₀]`. -/
theorem frobeniusPowerSeries_iterate_C_algebraMap (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (m : ℕ) (c : 𝒪[K₀]) :
    (frobeniusPowerSeries K₀ K).symm^[m] (PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] c)) =
      PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ← PowerSeries.map_C]
    exact frobeniusPowerSeries_symm_map_algebraMap K₀ K (PowerSeries.C c)

omit [Fact p.Prime] in
/-- Iterating `(frobeniusPowerSeries K₀ K).symm` commutes with substitution by `𝒪[K₀]`-series. -/
theorem frobeniusPowerSeries_iterate_subst (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (m : ℕ) (g : PowerSeries 𝒪[K])
    {h₀ : PowerSeries 𝒪[K₀]} (hh₀ : h₀.constantCoeff = 0) :
    (frobeniusPowerSeries K₀ K).symm^[m] (g.subst (h₀.map (algebraMap 𝒪[K₀] 𝒪[K]))) =
      ((frobeniusPowerSeries K₀ K).symm^[m] g).subst (h₀.map (algebraMap 𝒪[K₀] 𝒪[K])) := by
  have hhK : (h₀.map (algebraMap 𝒪[K₀] 𝒪[K])).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hh₀, map_zero]
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, frobeniusPowerSeries_symm_subst K₀ K _ hhK,
      frobeniusPowerSeries_symm_map_algebraMap,
      ← Function.iterate_succ_apply' (frobeniusPowerSeries K₀ K).symm]

omit [Fact p.Prime] in
private lemma hasSum_evalAtHom_divisionField_Omega {f : FrobeniusSeries p r π} {Ω : Type*}
    [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) (g : PowerSeries 𝒪[K])
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))] :
    HasSum (fun k : ℕ ↦ algebraMap K Ω ((PowerSeries.coeff k g : 𝒪[K]) : K) *
        (T.gen (n + 1) : Ω) ^ k)
      ((evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1)) g :
        𝒪[divisionField K T (n + 1)]) : Ω) := by
  let L := divisionField K T (n + 1)
  have _ : Module.Finite K L := finite_divisionField K T (n + 1)
  have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have _ : IsScalarTower K₀ L Ω := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K₀ K L, IsScalarTower.algebraMap_apply K₀ K Ω,
      ← IsScalarTower.algebraMap_apply K L Ω]
  have _ : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := K₀) L
  have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T (n + 1)
  have _ : IsScalarTower 𝒪[K] L Ω := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply 𝒪[K] K L, ← IsScalarTower.algebraMap_apply K L Ω,
      ← IsScalarTower.algebraMap_apply 𝒪[K] K Ω]
  have hcont : Continuous (algebraMap L Ω) :=
    TauCeti.continuous_algebraMap_of_valuativeExtension L Ω
  have hs := (hasSum_evalAtHom (R := 𝒪[K]) (L := L)
    (divisionFieldGen_mem_maximalIdeal K T (n + 1)) g).map (algebraMap L Ω).toAddMonoidHom hcont
  refine hs.congr_fun fun k ↦ ?_
  symm
  change algebraMap L Ω ((PowerSeries.coeff k g : 𝒪[K]) •
      ((divisionFieldGen K T (n + 1) : 𝒪[L]) : L) ^ k) =
    algebraMap K Ω ((PowerSeries.coeff k g : 𝒪[K]) : K) * (T.gen (n + 1) : Ω) ^ k
  rw [Algebra.smul_def, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply 𝒪[K] L Ω, IsScalarTower.algebraMap_apply 𝒪[K] K Ω]
  have hgen : algebraMap L Ω ((divisionFieldGen K T (n + 1) : 𝒪[L]) : L) = (T.gen (n + 1) : Ω) :=
    coe_coe_divisionFieldGen K T (n + 1)
  rw [hgen]
  rfl

omit [Fact p.Prime] in
/-- Evaluation of `g ∈ 𝒪[K]⟦T⟧` at `v_{n+1}` viewed inside `K_{n+1}`, avoiding explicit
local-field instance threading across `n`. -/
noncomputable def evalDivisionFieldInt {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) (g : PowerSeries 𝒪[K]) :
    divisionField K T (n + 1) :=
  let _ : Module.Finite K (divisionField K T (n + 1)) := finite_divisionField K T (n + 1)
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω (divisionField K T (n + 1))
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω (divisionField K T (n + 1))
  let _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω (divisionField K T (n + 1))
  let _ :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω (divisionField K T (n + 1))
  let _ : ValuativeExtension K₀ (divisionField K T (n + 1)) :=
    ValuativeExtension.trans K₀ K (divisionField K T (n + 1))
  (evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
    (divisionFieldGen_mem_maximalIdeal K T (n + 1)) g : 𝒪[divisionField K T (n + 1)])

omit [Fact p.Prime] in
private lemma hasSum_evalDivisionFieldInt {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) (g : PowerSeries 𝒪[K]) :
    HasSum (fun k : ℕ ↦ algebraMap K Ω ((PowerSeries.coeff k g : 𝒪[K]) : K) *
        (T.gen (n + 1) : Ω) ^ k)
      ((evalDivisionFieldInt K T n g : divisionField K T (n + 1)) : Ω) := by
  let _ : Module.Finite K (divisionField K T (n + 1)) := finite_divisionField K T (n + 1)
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω (divisionField K T (n + 1))
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω (divisionField K T (n + 1))
  let _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω (divisionField K T (n + 1))
  let _ :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω (divisionField K T (n + 1))
  let _ : ValuativeExtension K₀ (divisionField K T (n + 1)) :=
    ValuativeExtension.trans K₀ K (divisionField K T (n + 1))
  exact hasSum_evalAtHom_divisionField_Omega K T n g

omit [Fact p.Prime] in
/-- Agreement of `evalDivisionFieldInt` with `evalAtHom` under arbitrary compatible local-field
instances on `divisionField K T (n + 1)`. -/
theorem evalDivisionFieldInt_eq {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) (g : PowerSeries 𝒪[K])
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))] :
    evalDivisionFieldInt K T n g =
      ((evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1)) g :
        𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1)) := by
  apply Subtype.ext
  exact (hasSum_evalDivisionFieldInt K T n g).unique (hasSum_evalAtHom_divisionField_Omega K T n g)

omit [Fact p.Prime] in
/-- The value `evalDivisionFieldInt K T n g` lies in `𝒪[Ω]`. -/
theorem evalDivisionFieldInt_mem_integerRing {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) (g : PowerSeries 𝒪[K]) :
    ((evalDivisionFieldInt K T n g : divisionField K T (n + 1)) : Ω) ∈ 𝒪[Ω] := by
  refine withDivisionFieldInstances K T (n + 1) fun [ValuativeRel _] [TopologicalSpace _]
      [IsNonarchimedeanLocalField _] [ValuativeExtension K _] [ValuativeExtension K₀ _]
      [ValuativeExtension _ Ω] ↦ ?_
  rw [evalDivisionFieldInt_eq K T n g]
  change valuation Ω (algebraMap (divisionField K T (n + 1)) Ω _) ≤ 1
  rw [ValuativeExtension.valuation_algebraMap_le_one_iff]
  exact (evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
    (divisionFieldGen_mem_maximalIdeal K T (n + 1)) g).2

omit [Fact p.Prime] in
/-- Evaluating `1 : PowerSeries 𝒪[K]` via `evalDivisionFieldInt` yields `1`. -/
@[simp]
theorem evalDivisionFieldInt_one (K : Type*) {f : FrobeniusSeries p r π} {Ω : Type*}
    [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) :
    evalDivisionFieldInt K T n 1 = 1 := by
  refine withDivisionFieldInstances K T (n + 1) fun [ValuativeRel _] [TopologicalSpace _]
      [IsNonarchimedeanLocalField _] [ValuativeExtension K _] [ValuativeExtension K₀ _] _ ↦ ?_
  rw [evalDivisionFieldInt_eq K T n 1, map_one, OneMemClass.coe_one]

omit [Fact p.Prime] in
/-- `evalDivisionFieldInt` is multiplicative in the power series argument. -/
theorem evalDivisionFieldInt_mul (K : Type*) {f : FrobeniusSeries p r π} {Ω : Type*}
    [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) (a b : PowerSeries 𝒪[K]) :
    evalDivisionFieldInt K T n (a * b) =
      evalDivisionFieldInt K T n a * evalDivisionFieldInt K T n b := by
  refine withDivisionFieldInstances K T (n + 1) fun [ValuativeRel _] [TopologicalSpace _]
      [IsNonarchimedeanLocalField _] [ValuativeExtension K _] [ValuativeExtension K₀ _] _ ↦ ?_
  rw [evalDivisionFieldInt_eq, evalDivisionFieldInt_eq, evalDivisionFieldInt_eq, map_mul,
    MulMemClass.coe_mul]

/-- Norm compatibility for `evalDivisionFieldInt`:
`N_{K_{n+2}/K_{n+1}}(g(v_{n+2})) = (N_f g)(v_{n+1})`. -/
theorem evalDivisionFieldInt_norm_succ (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    (g : PowerSeries 𝒪[K]) :
    let _ : Algebra (divisionField K T (n + 1)) (divisionField K T (n + 2)) :=
      (divisionFieldIncl K T (Nat.le_succ (n + 1))).toRingHom.toAlgebra
    Algebra.norm (divisionField K T (n + 1)) (evalDivisionFieldInt K T (n + 1) g) =
      evalDivisionFieldInt K T n (colemanNorm hπ hchar hcard f K g) := by
  intro _
  let L₁ := divisionField K T (n + 1)
  let L₂ := divisionField K T (n + 2)
  have _ : Module.Finite K L₁ := finite_divisionField K T (n + 1)
  have _ : Module.Finite K L₂ := finite_divisionField K T (n + 2)
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω L₁
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω L₁
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω L₁
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω L₁
  have _ : ValuativeExtension K₀ L₁ := ValuativeExtension.trans K₀ K L₁
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω L₂
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω L₂
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω L₂
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω L₂
  have _ : ValuativeExtension K₀ L₂ := ValuativeExtension.trans K₀ K L₂
  have _ : IsScalarTower K L₁ L₂ := isScalarTower_divisionField K T (Nat.le_succ (n + 1))
  have _ : IsScalarTower L₁ L₂ Ω := isScalarTower_divisionField_Omega K T (Nat.le_succ (n + 1))
  have _ : ValuativeExtension L₁ L₂ := by
    have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L₁
    have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L₂
    refine ⟨fun {a b} ↦ ?_⟩
    rw [← ValuativeExtension.vle_iff_vle (A := L₂) (B := Ω),
      ← ValuativeExtension.vle_iff_vle (A := L₁) (B := Ω),
      ← IsScalarTower.algebraMap_apply L₁ L₂ Ω, ← IsScalarTower.algebraMap_apply L₁ L₂ Ω]
  have _ : IsLubinTateUniformizer p r π := isLubinTateUniformizer_of_irreducible hπ hchar hcard
  rw [evalDivisionFieldInt_eq K T (n + 1) g, evalDivisionFieldInt_eq K T n _,
    ← TauCeti.coe_norm_integerRing, norm_evalAtHom_divisionFieldGen_succ hπ hchar hcard f K T n g]

end EvaluationAndFrobenius

/-! ### 2. Adic approximation and realization of norm-compatible towers -/

section Approximation

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}

private lemma pos_of_natCard_eq_pow_app (hcard : Nat.card 𝓀[K₀] = p ^ r) : 0 < r := by
  have _ : Finite 𝓀[K₀] := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact (pow_pos (Fact.out : p.Prime).pos r).ne')
  let _ : Fintype 𝓀[K₀] := Fintype.ofFinite _
  have h1 : 1 < p ^ r := by rw [← hcard, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at h1

private lemma two_le_pow_of_natCard_app (hcard : Nat.card 𝓀[K₀] = p ^ r) : 2 ≤ p ^ r :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (pos_of_natCard_eq_pow_app hcard).ne' p)

private lemma exists_liftPoly_evalDivisionFieldInt (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    (y : divisionField K T (n + 1)) (hy : (y : Ω) ∈ 𝒪[Ω]) :
    ∃ h : PowerSeries 𝒪[K], evalDivisionFieldInt K T n h = y := by
  refine withDivisionFieldInstances K T (n + 1) fun [ValuativeRel _] [TopologicalSpace _]
      [IsNonarchimedeanLocalField _] [ValuativeExtension K _] [ValuativeExtension K₀ _]
      [ValuativeExtension _ Ω] ↦ ?_
  let Ln := divisionField K T (n + 1)
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T (n + 1)
  have _ : Module.Finite K Ln := finite_divisionField K T (n + 1)
  have hr := pos_of_natCard_eq_pow_app hcard
  have heis := isEisensteinAt_map_primitiveDivisionPoly_succ hπ hr hchar hcard f n (K := K)
  have hroot :
      (((primitiveDivisionPoly hπ hchar hcard f (n + 1)).map (algebraMap 𝒪[K₀] 𝒪[K])).map
        (algebraMap 𝒪[K] 𝒪[Ln])).IsRoot (divisionFieldGen K T (n + 1)) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact isRoot_primitiveDivisionPoly_divisionFieldGen hπ hchar hcard f K T (n + 1)
  have hadj : K⟮(divisionFieldGen K T (n + 1) : Ln)⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : K⟮(T.gen (n + 1) : Ω)⟯ ≤
        (K⟮(divisionFieldGen K T (n + 1) : Ln)⟯).map Ln.val := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨(divisionFieldGen K T (n + 1) : Ln),
        IntermediateField.mem_adjoin_simple_self K _, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hle z.2
    exact (Subtype.ext hwz : w = z) ▸ hw
  have htop := TauCeti.algebra_adjoin_eq_top_of_eisenstein_adjoin_eq_top heis hroot hadj
  have hy_val : valuation Ln y ≤ 1 :=
    (ValuativeExtension.valuation_algebraMap_le_one_iff (A := Ln) (B := Ω) y).1 hy
  let yO : 𝒪[Ln] := ⟨y, hy_val⟩
  have hy_mem : yO ∈ Algebra.adjoin 𝒪[K] {divisionFieldGen K T (n + 1)} := by
    rw [htop]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy_mem
  obtain ⟨P, hP⟩ := hy_mem
  refine ⟨(P : PowerSeries 𝒪[K]), ?_⟩
  rw [evalDivisionFieldInt_eq]
  change ((evalAtHom (R := 𝒪[K]) (L := Ln)
    (divisionFieldGen_mem_maximalIdeal K T (n + 1)) (P : PowerSeries 𝒪[K]) : 𝒪[Ln]) : Ln) =
    (yO : Ln)
  refine congrArg (fun z : 𝒪[Ln] ↦ (z : Ln)) ?_
  rw [evalAtHom_coe_polynomial]
  have haev : Polynomial.aeval (divisionFieldGen K T (n + 1)) (P.map (algebraMap 𝒪[K] 𝒪[Ln])) =
      Polynomial.aeval (divisionFieldGen K T (n + 1)) P := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
      Algebra.algebraMap_self, RingHom.id_comp]
  exact haev.trans hP

private noncomputable def colemanLiftH (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω)
    (u : NormCompatibleIntTower f K T) (n : ℕ) : PowerSeries 𝒪[K] :=
  (exists_liftPoly_evalDivisionFieldInt hπ hchar hcard f K T n (u.val n)
    (u.mem_integerRing n)).choose

private lemma evalDivisionFieldInt_colemanLiftH (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω)
    (u : NormCompatibleIntTower f K T) (n : ℕ) :
    evalDivisionFieldInt K T n (colemanLiftH hπ hchar hcard f K T u n) = u.val n :=
  (exists_liftPoly_evalDivisionFieldInt hπ hchar hcard f K T n (u.val n)
    (u.mem_integerRing n)).choose_spec

private noncomputable def colemanApproxG (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) (n : ℕ) : PowerSeries 𝒪[K] :=
  (frobeniusPowerSeries K₀ K)^[n + 1] (colemanLiftH hπ hchar hcard f K T u n)

private noncomputable def colemanApproxH (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) (n : ℕ) : PowerSeries 𝒪[K] :=
  colemanFixedPoint hπ hchar hcard f K (colemanApproxG hπ hchar hcard f K T u n)

private lemma evalDivisionFieldInt_colemanStep_iterate_approxG
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    [ValuativeExtension K₀ K] [ValuativeExtension K Ω] [FiniteDimensional K₀ K]
    [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) :
    ∀ s k : ℕ,
      evalDivisionFieldInt K T k
        ((frobeniusPowerSeries K₀ K).symm^[k + 1]
          ((colemanStep hπ hchar hcard f K)^[s] (colemanApproxG hπ hchar hcard f K T u (k + s)))) =
        u.val k
  | 0, k => by
    have h0 : (colemanStep hπ hchar hcard f K)^[0] (colemanApproxG hπ hchar hcard f K T u (k + 0)) =
        (frobeniusPowerSeries K₀ K)^[k + 1] (colemanLiftH hπ hchar hcard f K T u k) := by
      simp only [Function.iterate_zero, id_eq, Nat.add_zero, colemanApproxG]
    rw [h0, frobeniusPowerSeries_symm_iterate_iterate, evalDivisionFieldInt_colemanLiftH]
  | s + 1, k => by
    have ih := evalDivisionFieldInt_colemanStep_iterate_approxG hπ hchar hcard f K T u s (k + 1)
    rw [Nat.add_right_comm k 1 s] at ih
    rw [show k + (s + 1) = k + s + 1 by omega,
      Function.iterate_succ_apply' (colemanStep hπ hchar hcard f K), colemanStep_apply,
      ← Function.iterate_succ_apply (frobeniusPowerSeries K₀ K).symm (k + 1),
      ← colemanNorm_iterate_frobenius_symm]
    let _ : Algebra (divisionField K T (k + 1)) (divisionField K T (k + 2)) :=
      (divisionFieldIncl K T (Nat.le_succ (k + 1))).toRingHom.toAlgebra
    rw [← evalDivisionFieldInt_norm_succ hπ hchar hcard f K T k, ih, u.norm_succ k]

end Approximation

section FrobeniusIterateIdeal

private lemma frobeniusPowerSeries_iterate_mem_ideal_span (K₀ K : Type*) [Field K₀]
    [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    {π : 𝒪[K₀]} {M D : ℕ} (m : ℕ) {x : PowerSeries 𝒪[K]}
    (hx : x ∈ Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D}) :
    (frobeniusPowerSeries K₀ K)^[m] x ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D} := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact frobeniusPowerSeries_mem_ideal_span K₀ K ih

private lemma frobeniusPowerSeries_symm_iterate_mem_ideal_span (K₀ K : Type*) [Field K₀]
    [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    {π : 𝒪[K₀]} {M D : ℕ} (m : ℕ) {x : PowerSeries 𝒪[K]}
    (hx : x ∈ Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D}) :
    (frobeniusPowerSeries K₀ K).symm^[m] x ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D} := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact frobeniusPowerSeries_symm_mem_ideal_span K₀ K ih

end FrobeniusIterateIdeal

section ApproximationStep

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}

private lemma colemanStep_approxG_succ_sub_mem (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) (n : ℕ) :
    colemanStep hπ hchar hcard f K (colemanApproxG hπ hchar hcard f K T u (n + 1)) -
        colemanApproxG hπ hchar hcard f K T u n ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π),
        PowerSeries.X ^ ((p ^ r) ^ n * (p ^ r - 1))} := by
  rw [colemanApproxG, colemanApproxG, colemanStep_iterate_frobenius_add]
  have hiter_sub : ∀ (m : ℕ) (a b : PowerSeries 𝒪[K]),
      (frobeniusPowerSeries K₀ K)^[m] a - (frobeniusPowerSeries K₀ K)^[m] b =
        (frobeniusPowerSeries K₀ K)^[m] (a - b) := by
    intro m a b
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply' (frobeniusPowerSeries K₀ K) m a,
        Function.iterate_succ_apply' (frobeniusPowerSeries K₀ K) m b, ← map_sub, ih,
        ← Function.iterate_succ_apply' (frobeniusPowerSeries K₀ K)]
  rw [hiter_sub, ← pow_one (algebraMap 𝒪[K₀] 𝒪[K] π)]
  refine frobeniusPowerSeries_iterate_mem_ideal_span K₀ K (n + 1) ?_
  rw [pow_one]
  refine withDivisionFieldInstances K T (n + 1) fun [ValuativeRel _] [TopologicalSpace _]
      [IsNonarchimedeanLocalField _] [ValuativeExtension K _] [ValuativeExtension K₀ _] _ ↦ ?_
  refine mem_ideal_span_C_X_pow_divisionFieldGen_of_evalAtHom_eq_zero hπ hchar hcard f K T n ?_
  rw [map_sub, sub_eq_zero]
  apply Subtype.ext
  rw [← evalDivisionFieldInt_eq, ← evalDivisionFieldInt_eq]
  let _ : Algebra (divisionField K T (n + 1)) (divisionField K T (n + 2)) :=
    (divisionFieldIncl K T (Nat.le_succ (n + 1))).toRingHom.toAlgebra
  rw [← evalDivisionFieldInt_norm_succ hπ hchar hcard f K T n,
    evalDivisionFieldInt_colemanLiftH, evalDivisionFieldInt_colemanLiftH, u.norm_succ n]

private lemma colemanApproxH_succ_sub_mem (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) (s D j : ℕ)
    (hj : s + D + 2 * s + 2 ≤ j) :
    colemanApproxH hπ hchar hcard f K T u (j + 1) - colemanApproxH hπ hchar hcard f K T u j ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (s + 1)), PowerSeries.X ^ D} := by
  have hq := two_le_pow_of_natCard_app hcard
  have hbound : colemanStepReq (p ^ r) s 1 D ≤ (p ^ r) ^ j * (p ^ r - 1) := by
    have hb := colemanStepReq_bound hq s 1 D
    have hpow2 : D + 2 * (1 + s) ≤ 2 ^ (j - s) :=
      (show D + 2 * (1 + s) < 2 ^ (D + 2 * (1 + s)) from Nat.lt_pow_self one_lt_two).le.trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have hpowq : (p ^ r) ^ s * (D + 2 * (1 + s)) ≤ (p ^ r) ^ j := by
      calc (p ^ r) ^ s * (D + 2 * (1 + s))
          ≤ (p ^ r) ^ s * 2 ^ (j - s) := Nat.mul_le_mul_left _ hpow2
        _ ≤ (p ^ r) ^ s * (p ^ r) ^ (j - s) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)
        _ = (p ^ r) ^ (s + (j - s)) := (pow_add _ _ _).symm
        _ = (p ^ r) ^ j := by rw [Nat.add_sub_cancel' (by omega)]
    have hle1 : 1 ≤ p ^ r - 1 := by omega
    calc colemanStepReq (p ^ r) s 1 D
        ≤ (p ^ r) ^ s * (D + 2 * (1 + s)) := by omega
      _ ≤ (p ^ r) ^ j := hpowq
      _ = (p ^ r) ^ j * 1 := (mul_one _).symm
      _ ≤ (p ^ r) ^ j * (p ^ r - 1) := Nat.mul_le_mul_left _ hle1
  have hbase : colemanStep hπ hchar hcard f K (colemanApproxG hπ hchar hcard f K T u (j + 1)) -
      colemanApproxG hπ hchar hcard f K T u j ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ 1),
        PowerSeries.X ^ colemanStepReq (p ^ r) s 1 D} := by
    have hraw := colemanStep_approxG_succ_sub_mem hπ hchar hcard f K T u j
    rw [← pow_one (algebraMap 𝒪[K₀] 𝒪[K] π)] at hraw
    exact ideal_span_C_pow_X_pow_mono le_rfl hbound hraw
  have hmid := colemanStep_iterate_sub_mem_ideal hπ hchar hcard f K s 1 D le_rfl hbase
  rw [← Function.iterate_succ_apply (colemanStep hπ hchar hcard f K) s, add_comm 1 s] at hmid
  have htoIdeal : ∀ {m : ℕ} {x y : PowerSeries 𝒪[K]},
      PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ m) ∣ x - y → s + 1 ≤ m →
      x - y ∈ Ideal.span
        {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (s + 1)), PowerSeries.X ^ D} := by
    intro m x y ⟨q, hq⟩ hm
    refine ideal_span_C_pow_X_pow_mono (c := algebraMap 𝒪[K₀] 𝒪[K] π) hm le_rfl ?_
    rw [hq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
  have hd1 := htoIdeal (dvd_colemanFixedPoint_sub_iterate hπ hchar hcard f K (s + 1)
    (colemanApproxG hπ hchar hcard f K T u (j + 1))) (by omega)
  have hd2 := htoIdeal (dvd_colemanFixedPoint_sub_iterate hπ hchar hcard f K s
    (colemanApproxG hπ hchar hcard f K T u j)) le_rfl
  have h12 := Ideal.add_mem _ hd1 hmid
  rw [sub_add_sub_cancel] at h12
  have hdiff := Ideal.sub_mem _ h12 hd2
  change colemanApproxH hπ hchar hcard f K T u (j + 1) - colemanApproxH hπ hchar hcard f K T u j ∈ _
  rwa [sub_sub_sub_cancel_right] at hdiff

private lemma colemanApproxH_sub_mem_of_le (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) (s D j₁ j₂ : ℕ)
    (h₁ : s + D + 2 * s + 2 ≤ j₁) (h₁₂ : j₁ ≤ j₂) :
    colemanApproxH hπ hchar hcard f K T u j₂ - colemanApproxH hπ hchar hcard f K T u j₁ ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (s + 1)), PowerSeries.X ^ D} := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h₁₂
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := colemanApproxH_succ_sub_mem hπ hchar hcard f K T u s D (j₁ + t) (by omega)
    have hadd := Ideal.add_mem _ hstep (ih (Nat.le_add_right _ _))
    rw [sub_add_sub_cancel] at hadd
    rwa [show j₁ + (t + 1) = j₁ + t + 1 by omega]

private lemma exists_colemanApproxSeries_coeff (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) (d : ℕ) :
    ∃ L : 𝒪[K], ∀ M : ℕ,
      PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u (M + (d + 1) + 2 * M + 2)) ≡ L
        [SMOD (𝓂[K] ^ M • ⊤ : Submodule 𝒪[K] 𝒪[K])] := by
  have hcomp : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  have hπK : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) :=
    TauCeti.IsUnramified.irreducible_algebraMap hπ
  let J : ℕ → ℕ := fun M ↦ M + (d + 1) + 2 * M + 2
  refine isPrecomplete_iff.1 hcomp.toIsPrecomplete
    (fun M ↦ PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u (J M))) fun {m n} hmn ↦ ?_
  have hdiff := colemanApproxH_sub_mem_of_le hπ hchar hcard f K T u m (d + 1) (J m) (J n)
    le_rfl (by dsimp [J]; omega)
  rw [mem_ideal_span_C_pow_X_pow_iff] at hdiff
  obtain ⟨c, hc⟩ := dvd_trans (pow_dvd_pow _ (Nat.le_succ m))
    (hdiff d (Nat.lt_succ_self d))
  rw [map_sub] at hc
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, hπK.maximalIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨-c, by linear_combination -hc⟩

/-- Explicit adic-limit power series `colemanApproxSeries` in `𝒪[K]⟦T⟧` constructed from an
integral norm-compatible tower `u : NormCompatibleIntTower f K T`. -/
noncomputable def colemanApproxSeries (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) : PowerSeries 𝒪[K] :=
  PowerSeries.mk fun d ↦
    (exists_colemanApproxSeries_coeff hπ hchar hcard f K T u d).choose

private lemma colemanApproxSeries_sub_approxH_mem (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) (M D j : ℕ)
    (hj : M + D + 2 * M + 2 ≤ j) :
    colemanApproxSeries hπ hchar hcard f K T u - colemanApproxH hπ hchar hcard f K T u j ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D} := by
  have hπK : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) :=
    TauCeti.IsUnramified.irreducible_algebraMap hπ
  rw [mem_ideal_span_C_pow_X_pow_iff]
  intro d hd
  let J1 := M + (d + 1) + 2 * M + 2
  let Kmax := max j J1
  have h1 : algebraMap 𝒪[K₀] 𝒪[K] π ^ M ∣
      PowerSeries.coeff d (colemanApproxSeries hπ hchar hcard f K T u) -
        PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u J1) := by
    have hspec := (exists_colemanApproxSeries_coeff hπ hchar hcard f K T u d).choose_spec M
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at hspec
    have hmem : PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u J1) -
        (exists_colemanApproxSeries_coeff hπ hchar hcard f K T u d).choose ∈
        Ideal.span {algebraMap 𝒪[K₀] 𝒪[K] π} ^ M := by
      rwa [← hπK.maximalIdeal_eq]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    rw [colemanApproxSeries, PowerSeries.coeff_mk, dvd_sub_comm]
    exact hmem
  have h2 : algebraMap 𝒪[K₀] 𝒪[K] π ^ M ∣
      PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u J1) -
        PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u Kmax) := by
    have hdiff := colemanApproxH_sub_mem_of_le hπ hchar hcard f K T u M (d + 1) J1 Kmax
      le_rfl (le_max_right _ _)
    rw [mem_ideal_span_C_pow_X_pow_iff] at hdiff
    obtain ⟨c, hc⟩ := dvd_trans (pow_dvd_pow _ (Nat.le_succ M)) (hdiff d (Nat.lt_succ_self d))
    rw [map_sub] at hc
    exact ⟨-c, by linear_combination -hc⟩
  have h3 : algebraMap 𝒪[K₀] 𝒪[K] π ^ M ∣
      PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u Kmax) -
        PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u j) := by
    have hdiff := colemanApproxH_sub_mem_of_le hπ hchar hcard f K T u M D j Kmax
      hj (le_max_left _ _)
    rw [mem_ideal_span_C_pow_X_pow_iff] at hdiff
    obtain ⟨c, hc⟩ := dvd_trans (pow_dvd_pow _ (Nat.le_succ M)) (hdiff d hd)
    rw [map_sub] at hc
    exact ⟨c, hc⟩
  rw [map_sub]
  have hid : PowerSeries.coeff d (colemanApproxSeries hπ hchar hcard f K T u) -
      PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u j) =
      (PowerSeries.coeff d (colemanApproxSeries hπ hchar hcard f K T u) -
        PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u J1)) +
      (PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u J1) -
        PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u Kmax)) +
      (PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u Kmax) -
        PowerSeries.coeff d (colemanApproxH hπ hchar hcard f K T u j)) := by ring
  rw [hid]
  exact dvd_add (dvd_add h1 h2) h3

/-- The adic approximation series `colemanApproxSeries` is Frobenius-norm invariant:
`N_f(g) = g^φ`. -/
theorem colemanNorm_colemanApproxSeries (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) :
    colemanNorm hπ hchar hcard f K (colemanApproxSeries hπ hchar hcard f K T u) =
      frobeniusPowerSeries K₀ K (colemanApproxSeries hπ hchar hcard f K T u) := by
  have hcomp : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  let _ := hcomp.toIsHausdorff
  have hπK : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) :=
    TauCeti.IsUnramified.irreducible_algebraMap hπ
  refine PowerSeries.ext fun d ↦ sub_eq_zero.1 ?_
  refine IsHausdorff.haus' (I := 𝓂[K]) (M := 𝒪[K]) _ fun M ↦ ?_
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top]
  change _ ∈ (𝓂[K] ^ M : Ideal 𝒪[K])
  rw [hπK.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  let M' := M + 1
  let D' := p ^ r * (M' + (d + 1))
  let j := M' + D' + 2 * M' + 2
  have hdiff := colemanApproxSeries_sub_approxH_mem hπ hchar hcard f K T u M' D' j le_rfl
  have hnorm_diff := colemanNorm_sub_mem_ideal_succ_of_mem_ideal hπ hchar hcard f K
    (show 1 ≤ M' by omega) hdiff
  have hfrob_diff : frobeniusPowerSeries K₀ K (colemanApproxSeries hπ hchar hcard f K T u) -
      frobeniusPowerSeries K₀ K (colemanApproxH hπ hchar hcard f K T u j) ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M'), PowerSeries.X ^ (d + 1)} := by
    rw [← map_sub]
    refine frobeniusPowerSeries_mem_ideal_span K₀ K ?_
    exact ideal_span_C_pow_X_pow_mono le_rfl
      (by have hq : 1 ≤ p ^ r := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
          dsimp [D']; nlinarith) hdiff
  have hfix : colemanNorm hπ hchar hcard f K (colemanApproxH hπ hchar hcard f K T u j) =
      frobeniusPowerSeries K₀ K (colemanApproxH hπ hchar hcard f K T u j) :=
    colemanNorm_colemanFixedPoint hπ hchar hcard f K _
  have h1 := ideal_span_C_pow_X_pow_mono (show M ≤ M' + 1 by omega) le_rfl hnorm_diff
  have h2 := ideal_span_C_pow_X_pow_mono (show M ≤ M' by omega) le_rfl hfrob_diff
  have hsub := Ideal.sub_mem _ h1 h2
  rw [hfix, sub_sub_sub_cancel_right] at hsub
  have hdvd := mem_ideal_span_C_pow_X_pow_iff.1 hsub d (Nat.lt_succ_self d)
  rwa [map_sub] at hdvd

/-- At every division level `k`, `(φ^{-(k+1)} colemanApproxSeries)(v_{k+1}) = u_k`. -/
theorem evalDivisionFieldInt_colemanApproxSeries (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) (k : ℕ) :
    evalDivisionFieldInt K T k
        ((frobeniusPowerSeries K₀ K).symm^[k + 1]
          (colemanApproxSeries hπ hchar hcard f K T u)) =
      u.val k := by
  refine withDivisionFieldInstances K T (k + 1) fun [ValuativeRel _] [TopologicalSpace _]
      [IsNonarchimedeanLocalField _] [ValuativeExtension K _] [ValuativeExtension K₀ _]
      [ValuativeExtension _ Ω] ↦ ?_
  let L := divisionField K T (k + 1)
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T (k + 1)
  have hcomp : IsAdicComplete 𝓂[L] 𝒪[L] := isAdicComplete_maximalIdeal_integerRing
  let _ := hcomp.toIsHausdorff
  have huL_mem : u.val k ∈ 𝒪[L] :=
    (ValuativeExtension.valuation_algebraMap_le_one_iff (A := L) (B := Ω) (u.val k)).1
      (u.mem_integerRing k)
  let uO : 𝒪[L] := ⟨u.val k, huL_mem⟩
  suffices hO : evalAtHom (R := 𝒪[K]) (L := L) (divisionFieldGen_mem_maximalIdeal K T (k + 1))
      ((frobeniusPowerSeries K₀ K).symm^[k + 1]
        (colemanApproxSeries hπ hchar hcard f K T u)) = uO by
    rw [evalDivisionFieldInt_eq]
    exact congrArg (fun z : 𝒪[L] ↦ (z : L)) hO
  refine IsHausdorff.eq_iff_smodEq (I := 𝓂[L]) |>.2 fun N ↦ ?_
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  let M := max N 1
  let j := max (k + M) (M + M + 2 * M + 2)
  have hpi_mem : algebraMap 𝒪[K₀] 𝒪[L] π ∈ 𝓂[L] := by
    refine (valuation L).mem_maximalIdeal_iff.2 ?_
    change valuation L (algebraMap K₀ L (π : K₀)) < 1
    rw [ValuativeExtension.valuation_algebraMap_lt_one_iff]
    exact (valuation K₀).mem_maximalIdeal_iff.1
      ((IsLocalRing.mem_maximalIdeal π).2 (mem_nonunits_iff.2 hπ.not_isUnit))
  have hj1 : colemanApproxSeries hπ hchar hcard f K T u -
      colemanApproxH hπ hchar hcard f K T u j ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ M} :=
    colemanApproxSeries_sub_approxH_mem hπ hchar hcard f K T u M M j (le_max_right _ _)
  have hj1_symm : (frobeniusPowerSeries K₀ K).symm^[k + 1]
      (colemanApproxSeries hπ hchar hcard f K T u - colemanApproxH hπ hchar hcard f K T u j) ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ M} :=
    frobeniusPowerSeries_symm_iterate_mem_ideal_span K₀ K (k + 1) hj1
  have hev_j1 : evalAtHom (R := 𝒪[K]) (L := L) (divisionFieldGen_mem_maximalIdeal K T (k + 1))
      ((frobeniusPowerSeries K₀ K).symm^[k + 1]
        (colemanApproxSeries hπ hchar hcard f K T u - colemanApproxH hπ hchar hcard f K T u j)) ∈
      𝓂[L] ^ N := by
    have hpow : 𝓂[L] ^ M ≤ 𝓂[L] ^ N := Ideal.pow_le_pow_right (le_max_left _ _)
    refine hpow ?_
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hj1_symm
    rw [← hab, map_add, map_mul, map_mul, PowerSeries.C_eq_algebraMap, AlgHom.commutes, map_pow,
      map_pow, evalAtHom_X, ← IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[K] 𝒪[L]]
    have hpiM : (algebraMap 𝒪[K₀] 𝒪[L] π) ^ M ∈ 𝓂[L] ^ M :=
      Ideal.pow_mem_pow hpi_mem M
    have hvM : (divisionFieldGen K T (k + 1)) ^ M ∈ 𝓂[L] ^ M :=
      Ideal.pow_mem_pow (divisionFieldGen_mem_maximalIdeal K T (k + 1)) M
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hpiM) (Ideal.mul_mem_left _ _ hvM)
  have hd_fix := dvd_colemanFixedPoint_sub_iterate hπ hchar hcard f K (j - k)
    (colemanApproxG hπ hchar hcard f K T u j)
  have hev_fix : evalAtHom (R := 𝒪[K]) (L := L) (divisionFieldGen_mem_maximalIdeal K T (k + 1))
      ((frobeniusPowerSeries K₀ K).symm^[k + 1] (colemanApproxH hπ hchar hcard f K T u j)) -
      uO ∈ 𝓂[L] ^ N := by
    obtain ⟨q, hq⟩ := hd_fix
    have hq' : (frobeniusPowerSeries K₀ K).symm^[k + 1]
        (colemanApproxH hπ hchar hcard f K T u j) -
        (frobeniusPowerSeries K₀ K).symm^[k + 1]
          ((colemanStep hπ hchar hcard f K)^[j - k]
            (colemanApproxG hπ hchar hcard f K T u j)) =
        PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (j - k + 1)) *
          ((frobeniusPowerSeries K₀ K).symm^[k + 1] q) := by
      have hact := congrArg ((frobeniusPowerSeries K₀ K).symm^[k + 1]) hq
      dsimp only [colemanApproxH]
      rw [frobeniusPowerSeries_iterate_sub, frobeniusPowerSeries_iterate_mul,
        ← map_pow (algebraMap 𝒪[K₀] 𝒪[K]), frobeniusPowerSeries_iterate_C_algebraMap,
        map_pow] at hact
      exact hact
    have hev_step : evalAtHom (R := 𝒪[K]) (L := L)
        (divisionFieldGen_mem_maximalIdeal K T (k + 1))
        ((frobeniusPowerSeries K₀ K).symm^[k + 1]
          ((colemanStep hπ hchar hcard f K)^[j - k]
            (colemanApproxG hπ hchar hcard f K T u j))) = uO := by
      apply Subtype.ext
      rw [← evalDivisionFieldInt_eq K T k]
      have hjk : k + (j - k) = j := Nat.add_sub_of_le (by omega)
      have hevG := evalDivisionFieldInt_colemanStep_iterate_approxG hπ hchar hcard f K T u (j - k) k
      simpa [hjk] using hevG
    have hev_eq := congrArg
      (evalAtHom (R := 𝒪[K]) (L := L) (divisionFieldGen_mem_maximalIdeal K T (k + 1))) hq'
    rw [map_sub, map_mul, hev_step, PowerSeries.C_eq_algebraMap, AlgHom.commutes,
      ← map_pow (algebraMap 𝒪[K₀] 𝒪[K]), ← IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[K] 𝒪[L],
      map_pow] at hev_eq
    rw [hev_eq]
    have hpowN : 𝓂[L] ^ (j - k + 1) ≤ 𝓂[L] ^ N := Ideal.pow_le_pow_right (by omega)
    exact hpowN (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpi_mem (j - k + 1)))
  have hsum := Ideal.add_mem _ hev_j1 hev_fix
  rw [frobeniusPowerSeries_iterate_sub, map_sub] at hsum
  simpa [sub_add_sub_cancel] using hsum

end ApproximationStep

end PaperLib.LubinTate
