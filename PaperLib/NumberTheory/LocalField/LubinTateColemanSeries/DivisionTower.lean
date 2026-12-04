module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.DivisionPolynomials
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField

import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Lubin--Tate Division Towers and Division Polynomial Splitting

Over a nonarchimedean local field `K₀` with integer ring `𝒪[K₀]` and uniformizer `π`, this
module establishes under standard Lean axioms:

1. Lubin--Tate division towers `LubinTateTower`, division fields `divisionField K T n`,
   totally ramified extensions (`isTotallyRamified_divisionField_succ`), and degrees
   (`finrank_divisionField_succ`).
2. `π ^ n`-torsion points `torsionPoint f K T n a`, kernel/equality characterizations
   (`torsionPoint_eq_zero_iff`, `torsionPoint_eq_iff`), and the full splitting of `divisionPoly`
   into linear factors (`divisionPoly_map_eq_prod`).

## Main definitions

* `PaperLib.LubinTate.LubinTateTower`: a Lubin--Tate division tower `(v_n)_{n ≥ 0}` in an
  algebraic valued extension `Ω / K₀`.
* `PaperLib.LubinTate.divisionField`: the `n`-th division field `K(v_n) ⊆ Ω` over a local
  extension `K / K₀`.
* `PaperLib.LubinTate.divisionFieldGen`: the canonical generator `v_n` viewed in
  `𝒪[divisionField K T n]`.
* `PaperLib.LubinTate.torsionPoint`: the `𝒪[K₀]`-torsion point `[a]_f(v_n)` in
  `𝒪[divisionField K T n]`.

## Main results

* `PaperLib.LubinTate.divisionField_le_succ` and
  `PaperLib.LubinTate.evalAtHom_iterSeries_divisionFieldGen`: monotonicity of division fields and
  iterated evaluation `f^{[k]}(v_n) = v_{n - k}`.
* `PaperLib.LubinTate.isTotallyRamified_divisionField_succ`,
  `PaperLib.LubinTate.irreducible_divisionFieldGen_succ`, and
  `PaperLib.LubinTate.finrank_divisionField_succ`: over an unramified extension `K / K₀`, each
  `K(v_{n+1}) / K` is totally ramified of degree `(p ^ r) ^ n * (p ^ r - 1)` with uniformizer
  `v_{n+1}`.
* `PaperLib.LubinTate.mvPowerSeries_subst_sub_subst_dvd`: bivariate formal power series
  divisibility `(h₀ - h₁) ∣ G(h₀, h₂) - G(h₁, h₂)`.
* `PaperLib.LubinTate.torsionPoint_eq_zero_iff`, `PaperLib.LubinTate.torsionPoint_eq_iff`,
  `PaperLib.LubinTate.isRoot_divisionPoly_torsionPoint`, and
  `PaperLib.LubinTate.divisionPoly_map_eq_prod`: kernel and congruence characterizations of
  `π ^ n`-torsion points and the complete linear splitting of `divisionPoly` over
  `𝒪[divisionField K T n]`.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Filter Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped IntermediateField PowerSeries.WithPiTopology Topology

namespace PaperLib.LubinTate

/-! ### 1. Division towers, Galois characters, and norm compatibility -/

section DivisionTower

/-- A Lubin--Tate division tower for a Frobenius series `f : FrobeniusSeries p r π` in an
algebraic valued extension `Ω` of `K₀`: a sequence `v_n = gen n ∈ 𝒪[Ω]` with `v_0 = 0`, `v_1 ≠ 0`,
`valuation Ω v_n < 1`, `v_n` algebraic over `K₀`, and `f(v_{n+1}) = v_n` as a convergent series in
`Ω`. -/
@[ext]
structure LubinTateTower {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} (f : FrobeniusSeries p r π)
    (Ω : Type*) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] where
  /-- The `n`-th division tower generator `v_n ∈ 𝒪[Ω]`. -/
  gen : ℕ → 𝒪[Ω]
  /-- The zeroth division tower generator vanishes. -/
  gen_zero : gen 0 = 0
  /-- The first division tower generator is nonzero. -/
  gen_one_ne_zero : gen 1 ≠ 0
  /-- Every generator `gen n` lies strictly inside the open unit disk of `Ω`. -/
  valuation_gen_lt_one : ∀ n : ℕ, valuation Ω (gen n : Ω) < 1
  /-- Every generator `gen n` is algebraic over `K₀`. -/
  isAlgebraic_gen : ∀ n : ℕ, IsAlgebraic K₀ (gen n : Ω)
  /-- Evaluating `f` at `gen (n + 1)` as a convergent series in `Ω` gives `gen n`. -/
  hasSum_eval_succ : ∀ n : ℕ,
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k f.toPowerSeries • (gen (n + 1) : Ω) ^ k) (gen n : Ω)

attribute [simp] LubinTateTower.gen_zero

/-- The `n`-th division field `K(v_n) ⊆ Ω` generated over `K` by `T.gen n`. -/
@[expose] noncomputable def divisionField {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [Algebra K Ω] (T : LubinTateTower f Ω) (n : ℕ) :
    IntermediateField K Ω :=
  K⟮(T.gen n : Ω)⟯

/-- Every division field `divisionField K T n` is finite-dimensional over `K`. -/
theorem finite_divisionField {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} {f : FrobeniusSeries p r π}
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    (T : LubinTateTower f Ω) (n : ℕ) :
    Module.Finite K (divisionField K T n) := by
  have halg : IsAlgebraic K (T.gen n : Ω) := (T.isAlgebraic_gen n).tower_top K
  exact IntermediateField.adjoin.finiteDimensional (IsAlgebraic.isIntegral halg)

/-- `T.gen n` viewed inside `𝒪[divisionField K T n]`. -/
@[expose] noncomputable def divisionFieldGen {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [ValuativeExtension K (divisionField K T n)] :
    𝒪[divisionField K T n] :=
  have hmem : (T.gen n : Ω) ∈ divisionField K T n :=
    IntermediateField.mem_adjoin_simple_self K (T.gen n : Ω)
  ⟨⟨(T.gen n : Ω), hmem⟩, by
    have _ : Module.Finite K (divisionField K T n) := finite_divisionField K T n
    have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) (divisionField K T n)
    change valuation (divisionField K T n) (⟨(T.gen n : Ω), hmem⟩ : divisionField K T n) ≤ 1
    rw [← map_one (valuation (divisionField K T n)), ← (valuation (divisionField K T n)).vle_iff_le]
    have hv := (ValuativeExtension.vle_iff_vle (A := divisionField K T n) (B := Ω)
      (a := (⟨(T.gen n : Ω), hmem⟩ : divisionField K T n)) (b := 1)).symm
    rw [map_one] at hv
    change (⟨(T.gen n : Ω), hmem⟩ : divisionField K T n) ≤ᵥ (1 : divisionField K T n)
    rw [hv, (valuation Ω).vle_iff_le, map_one]
    exact (T.gen n).2⟩

/-- Coercing `divisionFieldGen K T n` to `Ω` yields `(T.gen n : Ω)`. -/
@[simp] theorem coe_coe_divisionFieldGen {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [ValuativeExtension K (divisionField K T n)] :
    ((divisionFieldGen K T n : 𝒪[divisionField K T n]) : Ω) = (T.gen n : Ω) := rfl

/-- The canonical generator `divisionFieldGen K T n` lies in `𝓂[divisionField K T n]`. -/
theorem divisionFieldGen_mem_maximalIdeal {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)] :
    divisionFieldGen K T n ∈ 𝓂[divisionField K T n] := by
  have _ : Module.Finite K (divisionField K T n) := finite_divisionField K T n
  have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) (divisionField K T n)
  refine (valuation (divisionField K T n)).mem_maximalIdeal_iff.2 ?_
  rw [← not_le, ← map_one (valuation (divisionField K T n)),
    ← (valuation (divisionField K T n)).vle_iff_le]
  have hv := (ValuativeExtension.vle_iff_vle (A := divisionField K T n) (B := Ω)
    (a := 1) (b := (divisionFieldGen K T n : divisionField K T n))).symm
  rw [map_one] at hv
  change ¬ (1 : divisionField K T n) ≤ᵥ (divisionFieldGen K T n : divisionField K T n)
  rw [hv, (valuation Ω).vle_iff_le, map_one]
  exact not_le_of_gt (T.valuation_gen_lt_one n)

/-- Evaluating `f` at `divisionFieldGen K T (n + 1)` via `evalAtHom` yields `T.gen n` in `Ω`. -/
theorem evalAtHom_f_divisionFieldGen_succ {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T (n + 1))] [TopologicalSpace (divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField (divisionField K T (n + 1))]
    [ValuativeExtension K (divisionField K T (n + 1))]
    [Algebra.IsAlgebraic (divisionField K T (n + 1)) Ω]
    [ValuativeExtension K₀ (divisionField K T (n + 1))] :
    ((evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (n + 1))
      (divisionFieldGen_mem_maximalIdeal K T (n + 1)) f.toPowerSeries :
      𝒪[divisionField K T (n + 1)]) : Ω) = (T.gen n : Ω) := by
  have _ : Module.Finite K (divisionField K T (n + 1)) := finite_divisionField K T (n + 1)
  have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) (divisionField K T (n + 1))
  have _ : IsScalarTower K₀ (divisionField K T (n + 1)) Ω :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply K₀ K (divisionField K T (n + 1)),
        IsScalarTower.algebraMap_apply K₀ K Ω,
        ← IsScalarTower.algebraMap_apply K (divisionField K T (n + 1)) Ω]
  have _ : IsScalarTower 𝒪[K₀] (divisionField K T (n + 1)) Ω :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ Ω,
        IsScalarTower.algebraMap_apply K₀ (divisionField K T (n + 1)) Ω,
        ← IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ (divisionField K T (n + 1))]
  have hcont : Continuous (algebraMap (divisionField K T (n + 1)) Ω) :=
    TauCeti.continuous_algebraMap_of_valuativeExtension (divisionField K T (n + 1)) Ω
  have hsum1 := (hasSum_evalAtHom (R := 𝒪[K₀]) (divisionFieldGen_mem_maximalIdeal K T (n + 1))
    f.toPowerSeries).map (algebraMap (divisionField K T (n + 1)) Ω).toAddMonoidHom hcont
  have hsum2 := T.hasSum_eval_succ n
  change HasSum (fun k : ℕ ↦ algebraMap (divisionField K T (n + 1)) Ω
      (PowerSeries.coeff k f.toPowerSeries •
        (divisionFieldGen K T (n + 1) : divisionField K T (n + 1)) ^ k))
    (algebraMap (divisionField K T (n + 1)) Ω
      ((evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1)) f.toPowerSeries :
        𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1))) at hsum1
  have hfun : (fun k : ℕ ↦ algebraMap (divisionField K T (n + 1)) Ω
      (PowerSeries.coeff k f.toPowerSeries •
        (divisionFieldGen K T (n + 1) : divisionField K T (n + 1)) ^ k)) =
      fun k : ℕ ↦ PowerSeries.coeff k f.toPowerSeries • (T.gen (n + 1) : Ω) ^ k := by
    ext k
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow,
      IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ (divisionField K T (n + 1)),
      IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ Ω,
      IsScalarTower.algebraMap_apply K₀ (divisionField K T (n + 1)) Ω]
    rfl
  rw [hfun] at hsum1
  exact hsum1.unique hsum2

/-- Division fields form an ascending chain `divisionField K T n ≤ divisionField K T (n + 1)`. -/
theorem divisionField_le_succ {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} {f : FrobeniusSeries p r π}
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) :
    divisionField K T n ≤ divisionField K T (n + 1) := by
  rw [divisionField, IntermediateField.adjoin_simple_le_iff]
  have _ : Module.Finite K (divisionField K T (n + 1)) := finite_divisionField K T (n + 1)
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω (divisionField K T (n + 1))
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω (divisionField K T (n + 1))
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω (divisionField K T (n + 1))
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω
    (divisionField K T (n + 1))
  have _ : ValuativeExtension K₀ (divisionField K T (n + 1)) :=
    ValuativeExtension.trans K₀ K (divisionField K T (n + 1))
  have _ : IsScalarTower K₀ (divisionField K T (n + 1)) Ω :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply K₀ K (divisionField K T (n + 1)),
        IsScalarTower.algebraMap_apply K₀ K Ω,
        ← IsScalarTower.algebraMap_apply K (divisionField K T (n + 1)) Ω]
  have _ : Algebra.IsAlgebraic (divisionField K T (n + 1)) Ω :=
    Algebra.IsAlgebraic.tower_top (K := K₀) (divisionField K T (n + 1))
  have hmem := evalAtHom_f_divisionFieldGen_succ K T n
  rw [← hmem]
  exact SetLike.coe_mem _

private lemma iterSeries_succ_eq_subst {A : Type*} [CommRing A] {p r : ℕ} {π : A}
    (f : FrobeniusSeries p r π) (k : ℕ) :
    FrobeniusSeries.iterSeries f (k + 1) =
      (FrobeniusSeries.iterSeries f k).subst f.toPowerSeries := by
  induction k with
  | zero =>
    rw [FrobeniusSeries.iterSeries_one, FrobeniusSeries.iterSeries_zero,
      PowerSeries.subst_X f.hasSubst]
  | succ j hj =>
    conv_lhs => rw [FrobeniusSeries.iterSeries_succ, hj]
    conv_rhs => rw [FrobeniusSeries.iterSeries_succ]
    exact (PowerSeries.subst_comp_subst_apply
      (.of_constantCoeff_zero' (iterSeries_constantCoeff f j)) f.hasSubst f.toPowerSeries).symm

/-- Evaluating `FrobeniusSeries.iterSeries f k` at `divisionFieldGen K T n` (`k ≤ n`) yields
`T.gen (n - k)` in `Ω`. -/
theorem evalAtHom_iterSeries_divisionFieldGen {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (k : ℕ) :
    ∀ n : ℕ, k ≤ n →
      ∀ [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
        [IsNonarchimedeanLocalField (divisionField K T n)]
        [ValuativeExtension K (divisionField K T n)]
        [ValuativeExtension K₀ (divisionField K T n)],
      ((evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
        (divisionFieldGen_mem_maximalIdeal K T n) (FrobeniusSeries.iterSeries f k) :
        𝒪[divisionField K T n]) : Ω) = (T.gen (n - k) : Ω) := by
  induction k with
  | zero =>
    intro n _ _ _ _ _ _
    rw [FrobeniusSeries.iterSeries_zero, evalAtHom_X, coe_coe_divisionFieldGen, Nat.sub_zero]
  | succ k ih =>
    intro n hle _ _ _ _ _
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hkm : k ≤ m := Nat.le_of_succ_le_succ hle
    have _ : Module.Finite K (divisionField K T (m + 1)) := finite_divisionField K T (m + 1)
    have _ : IsScalarTower K₀ (divisionField K T (m + 1)) Ω :=
      IsScalarTower.of_algebraMap_eq fun x ↦ by
        rw [IsScalarTower.algebraMap_apply K₀ K (divisionField K T (m + 1)),
          IsScalarTower.algebraMap_apply K₀ K Ω,
          ← IsScalarTower.algebraMap_apply K (divisionField K T (m + 1)) Ω]
    have _ : Algebra.IsAlgebraic (divisionField K T (m + 1)) Ω :=
      Algebra.IsAlgebraic.tower_top (K := K₀) (divisionField K T (m + 1))
    have _ : Module.Finite K (divisionField K T m) := finite_divisionField K T m
    let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω (divisionField K T m)
    let _ := TauCeti.finiteIntermediateFieldTopology K Ω (divisionField K T m)
    have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω (divisionField K T m)
    have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω (divisionField K T m)
    have _ : ValuativeExtension K₀ (divisionField K T m) :=
      ValuativeExtension.trans K₀ K (divisionField K T m)
    have _ : IsScalarTower K₀ (divisionField K T m) Ω :=
      IsScalarTower.of_algebraMap_eq fun x ↦ by
        rw [IsScalarTower.algebraMap_apply K₀ K (divisionField K T m),
          IsScalarTower.algebraMap_apply K₀ K Ω,
          ← IsScalarTower.algebraMap_apply K (divisionField K T m) Ω]
    have _ : Algebra.IsAlgebraic (divisionField K T m) Ω :=
      Algebra.IsAlgebraic.tower_top (K := K₀) (divisionField K T m)
    have hle_field : divisionField K T m ≤ divisionField K T (m + 1) :=
      divisionField_le_succ K T m
    let _ : Algebra (divisionField K T m) (divisionField K T (m + 1)) :=
      (IntermediateField.inclusion hle_field).toRingHom.toAlgebra
    have hincl : ∀ a : divisionField K T m,
        ((algebraMap (divisionField K T m) (divisionField K T (m + 1)) a :
          divisionField K T (m + 1)) : Ω) = (a : Ω) := by
      intro a
      rw [RingHom.algebraMap_toAlgebra]
      rfl
    have _ : IsScalarTower K (divisionField K T m) (divisionField K T (m + 1)) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ by
        apply Subtype.ext
        rw [hincl]
        rfl
    have _ : IsScalarTower 𝒪[K₀] (divisionField K T m) (divisionField K T (m + 1)) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ by
        apply Subtype.ext
        rw [hincl, IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ (divisionField K T (m + 1)),
          IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ (divisionField K T m),
          IsScalarTower.algebraMap_apply K₀ K (divisionField K T (m + 1)),
          IsScalarTower.algebraMap_apply K₀ K (divisionField K T m)]
        rfl
    have _ : ValuativeExtension (divisionField K T m) (divisionField K T (m + 1)) := by
      have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) (divisionField K T m)
      have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω)
        (divisionField K T (m + 1))
      refine ⟨fun {a b} ↦ ?_⟩
      rw [← (ValuativeExtension.vle_iff_vle (A := divisionField K T (m + 1)) (B := Ω)),
        ← (ValuativeExtension.vle_iff_vle (A := divisionField K T m) (B := Ω))]
      change ((algebraMap (divisionField K T m) (divisionField K T (m + 1)) a :
          divisionField K T (m + 1)) : Ω) ≤ᵥ
        ((algebraMap (divisionField K T m) (divisionField K T (m + 1)) b :
          divisionField K T (m + 1)) : Ω) ↔ (a : Ω) ≤ᵥ (b : Ω)
      rw [hincl a, hincl b]
    have _ : IsScalarTower 𝒪[K₀] 𝒪[divisionField K T m] 𝒪[divisionField K T (m + 1)] :=
      IsScalarTower.of_algebraMap_eq fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        change ((algebraMap 𝒪[K₀] (divisionField K T (m + 1)) x :
            divisionField K T (m + 1)) : Ω) =
          ((algebraMap (divisionField K T m) (divisionField K T (m + 1))
            (algebraMap 𝒪[K₀] (divisionField K T m) x) : divisionField K T (m + 1)) : Ω)
        rw [hincl, IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ (divisionField K T (m + 1)),
          IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ (divisionField K T m),
          IsScalarTower.algebraMap_apply K₀ K (divisionField K T (m + 1)),
          IsScalarTower.algebraMap_apply K₀ K (divisionField K T m)]
        rfl
    have _ : Algebra.IsAlgebraic (divisionField K T m) (divisionField K T (m + 1)) :=
      Algebra.IsAlgebraic.tower_top (K := K) (divisionField K T m)
    have hx_n1 : evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (m + 1))
        (divisionFieldGen_mem_maximalIdeal K T (m + 1)) f.toPowerSeries =
        algebraMap 𝒪[divisionField K T m] 𝒪[divisionField K T (m + 1)]
          (divisionFieldGen K T m) := by
      apply Subtype.ext
      apply Subtype.ext
      change ((evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (m + 1))
        (divisionFieldGen_mem_maximalIdeal K T (m + 1)) f.toPowerSeries :
        𝒪[divisionField K T (m + 1)]) : Ω) =
        ((algebraMap (divisionField K T m) (divisionField K T (m + 1))
          (divisionFieldGen K T m : divisionField K T m) : divisionField K T (m + 1)) : Ω)
      rw [evalAtHom_f_divisionFieldGen_succ K T m, hincl]
      rfl
    have hmem_n1 : algebraMap 𝒪[divisionField K T m] 𝒪[divisionField K T (m + 1)]
        (divisionFieldGen K T m) ∈ 𝓂[divisionField K T (m + 1)] := by
      rw [← hx_n1]
      exact evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero _ f.zero_constantCoeff
    rw [iterSeries_succ_eq_subst, evalAtHom_subst (R := 𝒪[K₀]) (S := 𝒪[K₀])
      (divisionFieldGen_mem_maximalIdeal K T (m + 1)) f.zero_constantCoeff
      (FrobeniusSeries.iterSeries f k)]
    have hcongr : ∀ {x₁ x₂ : 𝒪[divisionField K T (m + 1)]}
        (hx₁ : x₁ ∈ 𝓂[divisionField K T (m + 1)])
        (hx₂ : x₂ ∈ 𝓂[divisionField K T (m + 1)]), x₁ = x₂ →
        evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (m + 1)) hx₁
            (FrobeniusSeries.iterSeries f k) =
          evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (m + 1)) hx₂
            (FrobeniusSeries.iterSeries f k) := by
      intro x₁ x₂ hx₁ hx₂ heq; subst heq; rfl
    rw [hcongr _ hmem_n1 hx_n1]
    rw [← algebraMap_evalAtHom (R := 𝒪[K₀]) (divisionFieldGen_mem_maximalIdeal K T m) hmem_n1]
    have hih := ih m hkm
    rw [Nat.succ_sub_succ]
    change ((algebraMap (divisionField K T m) (divisionField K T (m + 1))
      ((evalAtHom (R := 𝒪[K₀]) (L := divisionField K T m)
        (divisionFieldGen_mem_maximalIdeal K T m) (FrobeniusSeries.iterSeries f k) :
        𝒪[divisionField K T m]) : divisionField K T m) : divisionField K T (m + 1)) : Ω) =
      (T.gen (m - k) : Ω)
    rw [hincl]
    exact hih

private lemma lubinTateTower_gen_ne_zero {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [T2Space Ω] (T : LubinTateTower f Ω) :
    ∀ n : ℕ, n ≠ 0 → T.gen n ≠ 0
  | 0, h => (h rfl).elim
  | 1, _ => T.gen_one_ne_zero
  | n + 2, _ => by
    intro h0
    have hsum := T.hasSum_eval_succ (n + 1)
    have hzero : (fun k : ℕ ↦ PowerSeries.coeff k f.toPowerSeries • (T.gen (n + 2) : Ω) ^ k) =
        fun _ ↦ (0 : Ω) := by
      ext k
      cases k with
      | zero =>
        rw [pow_zero, PowerSeries.coeff_zero_eq_constantCoeff, f.zero_constantCoeff, zero_smul]
      | succ k =>
        rw [h0, Subring.coe_zero, zero_pow (Nat.succ_ne_zero k), smul_zero]
    rw [hzero] at hsum
    have heq : (T.gen (n + 1) : Ω) = 0 := (hasSum_zero.unique hsum).symm
    exact lubinTateTower_gen_ne_zero T (n + 1) (Nat.succ_ne_zero n) (Subtype.ext heq)

/-- The zeroth division field generator `divisionFieldGen K T 0` equals `0`. -/
theorem divisionFieldGen_zero {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} {f : FrobeniusSeries p r π}
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω)
    [ValuativeRel (divisionField K T 0)] [ValuativeExtension K (divisionField K T 0)] :
    divisionFieldGen K T 0 = 0 := by
  apply Subtype.ext; apply Subtype.ext
  rw [coe_coe_divisionFieldGen, T.gen_zero]
  rfl

/-- For `n ≠ 0`, the division field generator `divisionFieldGen K T n` is nonzero. -/
theorem divisionFieldGen_ne_zero {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} {f : FrobeniusSeries p r π}
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [T2Space Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) {n : ℕ} (hn : n ≠ 0)
    [ValuativeRel (divisionField K T n)] [ValuativeExtension K (divisionField K T n)] :
    divisionFieldGen K T n ≠ 0 := by
  intro h0
  apply lubinTateTower_gen_ne_zero T n hn
  apply Subtype.ext
  rw [← coe_coe_divisionFieldGen K T n, h0]
  rfl

private lemma adjoin_divisionFieldGen_eq_top {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [ValuativeExtension K (divisionField K T n)] :
    K⟮(divisionFieldGen K T n : divisionField K T n)⟯ = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hle : K⟮(T.gen n : Ω)⟯ ≤
      (K⟮(divisionFieldGen K T n : divisionField K T n)⟯).map (divisionField K T n).val := by
    rw [IntermediateField.adjoin_simple_le_iff]
    refine ⟨(divisionFieldGen K T n : divisionField K T n),
      IntermediateField.mem_adjoin_simple_self K _, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hle y.2
  have hzeq : z = y := Subtype.ext hzy
  rwa [← hzeq]

private lemma isScalarTower_K0_divisionField_Omega {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    (T : LubinTateTower f Ω) (n : ℕ) :
    IsScalarTower K₀ (divisionField K T n) Ω :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K₀ K (divisionField K T n),
      IsScalarTower.algebraMap_apply K₀ K Ω,
      ← IsScalarTower.algebraMap_apply K (divisionField K T n) Ω]

private lemma isScalarTower_int_divisionField {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] :
    IsScalarTower 𝒪[K₀] 𝒪[K] 𝒪[divisionField K T n] :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    apply Subtype.ext
    change algebraMap 𝒪[divisionField K T n] (divisionField K T n)
        (algebraMap 𝒪[K₀] 𝒪[divisionField K T n] x) =
      algebraMap 𝒪[divisionField K T n] (divisionField K T n)
        (algebraMap 𝒪[K] 𝒪[divisionField K T n] (algebraMap 𝒪[K₀] 𝒪[K] x))
    rw [← IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[divisionField K T n] (divisionField K T n),
      ← IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[divisionField K T n] (divisionField K T n),
      IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ (divisionField K T n),
      IsScalarTower.algebraMap_apply 𝒪[K] K (divisionField K T n),
      IsScalarTower.algebraMap_apply K₀ K (divisionField K T n),
      ← IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ K,
      ← IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[K] K]

/-- The generator `divisionFieldGen K T n` is a root of `divisionPoly ... n`. -/
theorem isRoot_divisionPoly_divisionFieldGen {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] :
    ((divisionPoly hπ hchar hcard f n).map (algebraMap 𝒪[K₀] 𝒪[divisionField K T n])).IsRoot
      (divisionFieldGen K T n) := by
  have _ : IsScalarTower K₀ (divisionField K T n) Ω :=
    isScalarTower_K0_divisionField_Omega K T n
  have hev0 : evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
      (divisionFieldGen_mem_maximalIdeal K T n) (FrobeniusSeries.iterSeries f n) = 0 := by
    apply Subtype.ext; apply Subtype.ext
    rw [evalAtHom_iterSeries_divisionFieldGen K T n n le_rfl, Nat.sub_self, T.gen_zero]
    rfl
  exact (evalAtHom_eq_zero_iff_isRoot_of_isWeierstrassFactorization
    (isWeierstrassFactorization_divisionPoly hπ hchar hcard f n)
    (divisionFieldGen_mem_maximalIdeal K T n)).1 hev0

/-- The generator `divisionFieldGen K T n` is a root of `primitiveDivisionPoly ... n`. -/
theorem isRoot_primitiveDivisionPoly_divisionFieldGen {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] :
    ((primitiveDivisionPoly hπ hchar hcard f n).map
      (algebraMap 𝒪[K₀] 𝒪[divisionField K T n])).IsRoot (divisionFieldGen K T n) := by
  cases n with
  | zero =>
    rw [primitiveDivisionPoly_zero, divisionFieldGen_zero K T, Polynomial.map_X,
      Polynomial.IsRoot, Polynomial.eval_X]
  | succ n =>
    have _ : IsScalarTower K₀ (divisionField K T (n + 1)) Ω :=
      isScalarTower_K0_divisionField_Omega K T (n + 1)
    have hmul : evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1)) (FrobeniusSeries.iterSeries f n) *
        evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (n + 1))
          (divisionFieldGen_mem_maximalIdeal K T (n + 1)) (primitiveSeries f (n + 1)) = 0 := by
      rw [← map_mul, ← iterSeries_mul_primitiveSeries f n]
      apply Subtype.ext; apply Subtype.ext
      rw [evalAtHom_iterSeries_divisionFieldGen K T (n + 1) (n + 1) le_rfl,
        Nat.sub_self, T.gen_zero]
      rfl
    have hne : evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1)) (FrobeniusSeries.iterSeries f n) ≠ 0 := by
      intro h0
      have hcoe := congrArg
        (fun z : 𝒪[divisionField K T (n + 1)] ↦ ((z : divisionField K T (n + 1)) : Ω)) h0
      rw [evalAtHom_iterSeries_divisionFieldGen K T n (n + 1) (Nat.le_succ n),
        Nat.add_sub_cancel_left] at hcoe
      exact T.gen_one_ne_zero (Subtype.ext hcoe)
    have hprim0 := (mul_eq_zero.1 hmul).resolve_left hne
    exact (evalAtHom_eq_zero_iff_isRoot_of_isWeierstrassFactorization
      (isWeierstrassFactorization_primitiveDivisionPoly_succ hπ hchar hcard f n)
      (divisionFieldGen_mem_maximalIdeal K T (n + 1))).1 hprim0

private lemma isEisensteinAt_and_isRoot_divisionFieldGen {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hr : 0 < r) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T (n + 1))] [TopologicalSpace (divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField (divisionField K T (n + 1))]
    [ValuativeExtension K (divisionField K T (n + 1))] :
    let _ : ValuativeExtension K₀ (divisionField K T (n + 1)) :=
      ValuativeExtension.trans K₀ K (divisionField K T (n + 1))
    let _ : IsScalarTower 𝒪[K₀] 𝒪[K] 𝒪[divisionField K T (n + 1)] :=
      isScalarTower_int_divisionField K T (n + 1)
    ((primitiveDivisionPoly hπ hchar hcard f (n + 1)).map
      (algebraMap 𝒪[K₀] 𝒪[K])).IsEisensteinAt 𝓂[K] ∧
    (((primitiveDivisionPoly hπ hchar hcard f (n + 1)).map (algebraMap 𝒪[K₀] 𝒪[K])).map
      (algebraMap 𝒪[K] 𝒪[divisionField K T (n + 1)])).IsRoot
      (divisionFieldGen K T (n + 1)) := by
  have _ : ValuativeExtension K₀ (divisionField K T (n + 1)) :=
    ValuativeExtension.trans K₀ K (divisionField K T (n + 1))
  have _ : IsScalarTower 𝒪[K₀] 𝒪[K] 𝒪[divisionField K T (n + 1)] :=
    isScalarTower_int_divisionField K T (n + 1)
  refine ⟨isEisensteinAt_map_primitiveDivisionPoly_succ hπ hr hchar hcard f n (K := K), ?_⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  exact isRoot_primitiveDivisionPoly_divisionFieldGen hπ hchar hcard f K T (n + 1)

/-- Over an unramified local extension `K / K₀`, `divisionField K T (n + 1)` is totally ramified
over `K`. -/
theorem isTotallyRamified_divisionField_succ {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hr : 0 < r) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T (n + 1))] [TopologicalSpace (divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField (divisionField K T (n + 1))]
    [ValuativeExtension K (divisionField K T (n + 1))] :
    TauCeti.IsTotallyRamified K (divisionField K T (n + 1)) := by
  have _ : Module.Finite K (divisionField K T (n + 1)) := finite_divisionField K T (n + 1)
  have _ : ValuativeExtension K₀ (divisionField K T (n + 1)) :=
    ValuativeExtension.trans K₀ K (divisionField K T (n + 1))
  have _ : IsScalarTower 𝒪[K₀] 𝒪[K] 𝒪[divisionField K T (n + 1)] :=
    isScalarTower_int_divisionField K T (n + 1)
  obtain ⟨heis, hroot⟩ := isEisensteinAt_and_isRoot_divisionFieldGen hπ hr hchar hcard f K T n
  exact TauCeti.isTotallyRamified_of_eisenstein_adjoin_eq_top heis hroot
    (adjoin_divisionFieldGen_eq_top K T (n + 1))

/-- Over an unramified local extension `K / K₀`, `divisionFieldGen K T (n + 1)` is a uniformizer
of `𝒪[divisionField K T (n + 1)]`. -/
theorem irreducible_divisionFieldGen_succ {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hr : 0 < r) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T (n + 1))] [TopologicalSpace (divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField (divisionField K T (n + 1))]
    [ValuativeExtension K (divisionField K T (n + 1))] :
    Irreducible (divisionFieldGen K T (n + 1)) := by
  have _ : Module.Finite K (divisionField K T (n + 1)) := finite_divisionField K T (n + 1)
  have _ : ValuativeExtension K₀ (divisionField K T (n + 1)) :=
    ValuativeExtension.trans K₀ K (divisionField K T (n + 1))
  have _ : IsScalarTower 𝒪[K₀] 𝒪[K] 𝒪[divisionField K T (n + 1)] :=
    isScalarTower_int_divisionField K T (n + 1)
  obtain ⟨heis, hroot⟩ := isEisensteinAt_and_isRoot_divisionFieldGen hπ hr hchar hcard f K T n
  exact TauCeti.irreducible_of_eisenstein_adjoin_eq_top _ heis (divisionFieldGen K T (n + 1)) hroot
    (adjoin_divisionFieldGen_eq_top K T (n + 1))

/-- The zeroth division field `divisionField K T 0` equals `⊥`. -/
theorem divisionField_zero_eq_bot {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} {f : FrobeniusSeries p r π}
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] (K : Type*) [Field K] [Algebra K Ω] (T : LubinTateTower f Ω) :
    divisionField K T 0 = ⊥ := by
  rw [divisionField, T.gen_zero, Subring.coe_zero, IntermediateField.adjoin_zero]

/-- The degree of `divisionField K T 0` over `K` is `1`. -/
theorem finrank_divisionField_zero {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} {f : FrobeniusSeries p r π}
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] (K : Type*) [Field K] [Algebra K Ω] (T : LubinTateTower f Ω) :
    Module.finrank K (divisionField K T 0) = 1 := by
  rw [divisionField_zero_eq_bot]
  exact IntermediateField.finrank_bot

/-- Over an unramified local extension `K / K₀` with `0 < r`, the degree of
`divisionField K T (n + 1)` over `K` equals `(p ^ r) ^ n * (p ^ r - 1)`. -/
theorem finrank_divisionField_succ {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hr : 0 < r) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ) :
    Module.finrank K (divisionField K T (n + 1)) = (p ^ r) ^ n * (p ^ r - 1) := by
  have _ : Module.Finite K (divisionField K T (n + 1)) := finite_divisionField K T (n + 1)
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω (divisionField K T (n + 1))
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω (divisionField K T (n + 1))
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω (divisionField K T (n + 1))
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω
    (divisionField K T (n + 1))
  have _ : ValuativeExtension K₀ (divisionField K T (n + 1)) :=
    ValuativeExtension.trans K₀ K (divisionField K T (n + 1))
  have _ : IsScalarTower 𝒪[K₀] 𝒪[K] 𝒪[divisionField K T (n + 1)] :=
    isScalarTower_int_divisionField K T (n + 1)
  have htot := isTotallyRamified_divisionField_succ hπ hr hchar hcard f K T n
  obtain ⟨heis, hroot⟩ := isEisensteinAt_and_isRoot_divisionFieldGen hπ hr hchar hcard f K T n
  have hram := TauCeti.ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top _ heis
    (divisionFieldGen K T (n + 1)) hroot (adjoin_divisionFieldGen_eq_top K T (n + 1))
  have hm := TauCeti.ramificationIndex_mul_inertiaDegree K (divisionField K T (n + 1))
  rw [htot.inertiaDegree_eq_one, mul_one, hram,
    (isDistinguishedAt_primitiveDivisionPoly hπ hchar hcard f (n + 1)).monic.natDegree_map,
    natDegree_primitiveDivisionPoly_succ] at hm
  exact hm.symm

/-- Bivariate formal power series divisibility `(h₀ - h₁) ∣ G(h₀, h₂) - G(h₁, h₂)` whenever
`h₀`, `h₁`, and `h₂` have zero constant coefficient. -/
theorem mvPowerSeries_subst_sub_subst_dvd {A : Type*} [CommRing A] (G : MvPowerSeries (Fin 2) A)
    {h₀ h₁ h₂ : PowerSeries A} (hh₀ : h₀.constantCoeff = 0)
    (hh₁ : h₁.constantCoeff = 0) (hh₂ : h₂.constantCoeff = 0) :
    h₀ - h₁ ∣ ((G.subst ![h₀, h₂] : PowerSeries A) - (G.subst ![h₁, h₂] : PowerSeries A)) := by
  have hsub0 : MvPowerSeries.HasSubst ![h₀, h₂] :=
    MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero' hh₀) (.of_constantCoeff_zero' hh₂)
  have hsub1 : MvPowerSeries.HasSubst ![h₁, h₂] :=
    MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero' hh₁) (.of_constantCoeff_zero' hh₂)
  let Qtrunc : ℕ → PowerSeries A := fun N ↦
    ∑ d ∈ (G.truncTotal (N + 2)).support,
      PowerSeries.C (G.coeff d) *
        ((∑ i ∈ Finset.range (d 0), h₀ ^ i * h₁ ^ (d 0 - 1 - i)) * h₂ ^ (d 1))
  let Q : PowerSeries A := PowerSeries.mk fun k ↦ PowerSeries.coeff k (Qtrunc k)
  refine ⟨Q, ?_⟩
  have hcoeff_Q_stable : ∀ (k N : ℕ), k ≤ N →
      PowerSeries.coeff k (Qtrunc k) = PowerSeries.coeff k (Qtrunc N) := by
    intro k N hkN
    simp only [Qtrunc, map_sum]
    have hsub_supp : (G.truncTotal (k + 2)).support ⊆ (G.truncTotal (N + 2)).support := by
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_truncTotal_eq_ite] at hd ⊢
      split_ifs at hd with hdk
      · split_ifs with hdN
        · exact hd
        · exact absurd (hdk.trans_le (Nat.add_le_add_right hkN 2)) hdN
      · exact (hd rfl).elim
    suffices hsum :
        (∑ d ∈ (G.truncTotal (k + 2)).support,
          PowerSeries.coeff k
            (PowerSeries.C (G.coeff d) *
              ((∑ i ∈ Finset.range (d 0), h₀ ^ i * h₁ ^ (d 0 - 1 - i)) * h₂ ^ (d 1)))) =
        ∑ d ∈ (G.truncTotal (N + 2)).support,
          PowerSeries.coeff k
            (PowerSeries.C (G.coeff d) *
              ((∑ i ∈ Finset.range (d 0), h₀ ^ i * h₁ ^ (d 0 - 1 - i)) * h₂ ^ (d 1))) from
      hsum
    refine Finset.sum_subset hsub_supp fun d hdN hdk ↦ ?_
    rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_truncTotal_eq_ite] at hdN hdk
    have hdeg : k + 2 ≤ d.degree := by
      by_contra hlt
      have hklt : d.degree < k + 2 := Nat.lt_of_not_le hlt
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hklt h)] at hdk
      rw [ite_eq_left_iff.2 (fun h ↦ absurd (hklt.trans_le (Nat.add_le_add_right hkN 2)) h)] at hdN
      exact absurd hdN hdk
    have hd_eq : d.degree = d 0 + d 1 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    rw [PowerSeries.coeff_C_mul]
    suffices h0 : PowerSeries.coeff k
        ((∑ i ∈ Finset.range (d 0), h₀ ^ i * h₁ ^ (d 0 - 1 - i)) * h₂ ^ (d 1)) = 0 by
      rw [h0, mul_zero]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i < d 0 := Finset.mem_range.1 hi
    have hx₀ : h₀ = PowerSeries.X * shiftQuot h₀ := (X_mul_shiftQuot hh₀).symm
    have hx₁ : h₁ = PowerSeries.X * shiftQuot h₁ := (X_mul_shiftQuot hh₁).symm
    have hx₂ : h₂ = PowerSeries.X * shiftQuot h₂ := (X_mul_shiftQuot hh₂).symm
    have hexp : k + 1 ≤ i + (d 0 - 1 - i) + d 1 := by omega
    obtain ⟨m_rem, hm_eq⟩ := Nat.exists_eq_add_of_le hexp
    have hfac : h₀ ^ i * h₁ ^ (d 0 - 1 - i) * h₂ ^ (d 1) = PowerSeries.X ^ (k + 1) *
        (PowerSeries.X ^ m_rem *
          ((shiftQuot h₀) ^ i * (shiftQuot h₁) ^ (d 0 - 1 - i) * (shiftQuot h₂) ^ (d 1))) := by
      calc
        h₀ ^ i * h₁ ^ (d 0 - 1 - i) * h₂ ^ (d 1)
          = (PowerSeries.X ^ i * PowerSeries.X ^ (d 0 - 1 - i) * PowerSeries.X ^ (d 1)) *
              ((shiftQuot h₀) ^ i * (shiftQuot h₁) ^ (d 0 - 1 - i) * (shiftQuot h₂) ^ (d 1)) := by
            conv_lhs => rw [hx₀, hx₁, hx₂, mul_pow, mul_pow, mul_pow]
            ring
        _ = PowerSeries.X ^ (i + (d 0 - 1 - i) + d 1) *
              ((shiftQuot h₀) ^ i * (shiftQuot h₁) ^ (d 0 - 1 - i) * (shiftQuot h₂) ^ (d 1)) := by
            rw [← pow_add, ← pow_add]
        _ = PowerSeries.X ^ (k + 1) * (PowerSeries.X ^ m_rem *
              ((shiftQuot h₀) ^ i * (shiftQuot h₁) ^ (d 0 - 1 - i) * (shiftQuot h₂) ^ (d 1))) := by
            rw [hm_eq, pow_add, mul_assoc]
    rw [hfac, PowerSeries.coeff_X_pow_mul']
    simp
  ext m
  have hL : PowerSeries.coeff m ((h₀ - h₁) * Q) = PowerSeries.coeff m ((h₀ - h₁) * Qtrunc m) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hy : xy.2 ≤ m := (Finset.mem_antidiagonal.1 hxy ▸ Nat.le_add_left _ _)
    rw [PowerSeries.coeff_mk, hcoeff_Q_stable xy.2 m hy]
  have hQ_mul : (h₀ - h₁) * Qtrunc m =
      (((G.truncTotal (m + 2) : MvPolynomial (Fin 2) A) : MvPowerSeries (Fin 2) A).subst ![h₀, h₂] :
        PowerSeries A) -
      (((G.truncTotal (m + 2) : MvPolynomial (Fin 2) A) : MvPowerSeries (Fin 2) A).subst ![h₁, h₂] :
        PowerSeries A) := by
    dsimp only [Qtrunc]
    rw [Finset.mul_sum]
    have hcoe_tr : ((G.truncTotal (m + 2) : MvPolynomial (Fin 2) A) :
        MvPowerSeries (Fin 2) A) =
        ∑ d ∈ (G.truncTotal (m + 2)).support, MvPowerSeries.monomial d (G.coeff d) := by
      conv_lhs => rw [(G.truncTotal (m + 2)).as_sum]
      change (MvPolynomial.coeToMvPowerSeries.ringHom (R := A) (σ := Fin 2))
        (∑ x ∈ (G.truncTotal (m + 2)).support,
          MvPolynomial.monomial x ((G.truncTotal (m + 2)).coeff x)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_truncTotal_eq_ite] at hd
      split_ifs at hd with hdeg
      · change ((MvPolynomial.monomial d ((G.truncTotal (m + 2)).coeff d) :
            MvPolynomial (Fin 2) A) : MvPowerSeries (Fin 2) A) = _
        rw [MvPolynomial.coe_monomial, MvPowerSeries.coeff_truncTotal_eq_ite]
        simp [hdeg]
      · exact (hd rfl).elim
    rw [hcoe_tr]
    have hsubst_sum : ∀ (v : Fin 2 → PowerSeries A) (hv : MvPowerSeries.HasSubst v),
        ((∑ d ∈ (G.truncTotal (m + 2)).support,
          MvPowerSeries.monomial d (G.coeff d)).subst v : PowerSeries A) =
          ∑ d ∈ (G.truncTotal (m + 2)).support,
            PowerSeries.C (G.coeff d) * (v 0 ^ (d 0) * v 1 ^ (d 1)) := by
      intro v hv
      rw [← MvPowerSeries.coe_substAlgHom hv, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_monomial hv]
      have hprod : (d.prod fun s k ↦ v s ^ k) = v 0 ^ (d 0) * v 1 ^ (d 1) := by
        rw [Finsupp.prod_of_support_subset (s := Finset.univ) _ (Finset.subset_univ _),
          Fin.prod_univ_two]
        intro _ _; rw [pow_zero]
      rw [hprod]
      rfl
    rw [hsubst_sum ![h₀, h₂] hsub0, hsubst_sum ![h₁, h₂] hsub1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hpow_diff : ∀ n : ℕ, (h₀ - h₁) * ∑ i ∈ Finset.range n, h₀ ^ i * h₁ ^ (n - 1 - i) =
        h₀ ^ n - h₁ ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, Nat.add_sub_cancel]
        have hsplit : ∑ i ∈ Finset.range n, h₀ ^ i * h₁ ^ (n - i) =
            h₁ * ∑ i ∈ Finset.range n, h₀ ^ i * h₁ ^ (n - 1 - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i < n := Finset.mem_range.1 hi
          rw [show n - i = (n - 1 - i) + 1 by omega, pow_succ']
          ring
        rw [hsplit, ← mul_assoc, mul_comm (h₀ - h₁) h₁, mul_assoc, ih, Nat.sub_self, pow_zero,
          mul_one, pow_succ', pow_succ']
        ring
    calc
      (h₀ - h₁) * (PowerSeries.C (G.coeff d) *
          ((∑ i ∈ Finset.range (d 0), h₀ ^ i * h₁ ^ (d 0 - 1 - i)) * h₂ ^ (d 1)))
        = PowerSeries.C (G.coeff d) *
          (((h₀ - h₁) * ∑ i ∈ Finset.range (d 0), h₀ ^ i * h₁ ^ (d 0 - 1 - i)) * h₂ ^ (d 1)) := by
            ring
      _ = PowerSeries.C (G.coeff d) * (h₀ ^ (d 0) * h₂ ^ (d 1)) -
            PowerSeries.C (G.coeff d) * (h₁ ^ (d 0) * h₂ ^ (d 1)) := by
          rw [hpow_diff (d 0)]; ring
  have htrunc_eq : ∀ (v : Fin 2 → PowerSeries A) (hv : ∀ i, (v i).constantCoeff = 0),
      PowerSeries.coeff m (G.subst v : PowerSeries A) =
        PowerSeries.coeff m
          (((G.truncTotal (m + 2) : MvPolynomial (Fin 2) A) : MvPowerSeries (Fin 2) A).subst v :
            PowerSeries A) := by
    intro v hv
    have htr := MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (k := m + 2)
      (f := G) (a := v) hv
    have hdeg_m : (Finsupp.single () m : Unit →₀ ℕ).degree < m + 2 := by
      rw [Finsupp.degree_single]; omega
    have hcoeff := congrArg (fun p : MvPolynomial Unit A ↦ p.coeff (Finsupp.single () m)) htr
    change (MvPowerSeries.truncTotal (m + 2) (G.subst v)).coeff (Finsupp.single () m) =
      (MvPowerSeries.truncTotal (m + 2)
        (((G.truncTotal (m + 2) : MvPolynomial (Fin 2) A) :
          MvPowerSeries (Fin 2) A).subst v)).coeff (Finsupp.single () m) at hcoeff
    simpa [MvPowerSeries.coeff_truncTotal_eq_ite, hdeg_m] using hcoeff
  rw [hL, hQ_mul, map_sub, map_sub,
    ← htrunc_eq ![h₀, h₂] (fun i ↦ by fin_cases i <;> simp [hh₀, hh₂]),
    ← htrunc_eq ![h₁, h₂] (fun i ↦ by fin_cases i <;> simp [hh₁, hh₂])]

/-- The `𝒪[K₀]`-torsion point `[a]_f(v_n) ∈ 𝒪[divisionField K T n]` generated by acting with the
Lubin--Tate endomorphism `f.intertwineHom f a` on `divisionFieldGen K T n`. -/
@[expose] noncomputable def torsionPoint {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] (a : 𝒪[K₀]) :
    𝒪[divisionField K T n] :=
  evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
    (divisionFieldGen_mem_maximalIdeal K T n) (f.intertwineHom f a).toPowerSeries

/-- The torsion point at `0 : 𝒪[K₀]` vanishes. -/
@[simp] theorem torsionPoint_zero {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] :
    torsionPoint f K T n 0 = 0 := by
  rw [torsionPoint, f.intertwineHom_zero, map_zero]

/-- The torsion point at `1 : 𝒪[K₀]` is `divisionFieldGen K T n`. -/
@[simp] theorem torsionPoint_one {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] :
    torsionPoint f K T n 1 = divisionFieldGen K T n := by
  rw [torsionPoint, f.intertwineHom_self_one, TauCeti.FormalGroupHom.id_toPowerSeries,
    evalAtHom_X]

/-- Every torsion point `torsionPoint f K T n a` lies in `𝓂[divisionField K T n]`. -/
theorem torsionPoint_mem_maximalIdeal {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] (a : 𝒪[K₀]) :
    torsionPoint f K T n a ∈ 𝓂[divisionField K T n] :=
  evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero _ (f.intertwineHom f a).zero_constantCoeff

/-- Evaluating `[a]_f` at `torsionPoint f K T n b` yields `torsionPoint f K T n (a * b)`. -/
theorem evalAtHom_intertwineHom_torsionPoint {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] (a b : 𝒪[K₀]) :
    evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
      (torsionPoint_mem_maximalIdeal f K T n b) (f.intertwineHom f a).toPowerSeries =
      torsionPoint f K T n (a * b) := by
  dsimp only [torsionPoint]
  rw [← evalAtHom_subst _ (f.intertwineHom f b).zero_constantCoeff,
    ← TauCeti.FormalGroupHom.comp_toPowerSeries, f.intertwineHom_comp]

/-- The generator `divisionFieldGen K T n` is annihilated by `[π ^ n]_f`. -/
theorem torsionPoint_pow_pi {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] :
    torsionPoint f K T n (π ^ n) = 0 := by
  have _ : IsScalarTower K₀ (divisionField K T n) Ω :=
    isScalarTower_K0_divisionField_Omega K T n
  rw [torsionPoint, (FrobeniusSeries.intertwineHom_pi_pow_toPowerSeries f n)]
  apply Subtype.ext; apply Subtype.ext
  rw [evalAtHom_iterSeries_divisionFieldGen K T n n le_rfl, Nat.sub_self, T.gen_zero]
  rfl

private lemma evalAtHom_zero_of_constantCoeff_eq_zero {R L : Type*} [CommRing R] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]
    {g : PowerSeries R} (hg : g.constantCoeff = 0) :
    evalAtHom (R := R) (L := L) (Ideal.zero_mem 𝓂[L]) g = 0 := by
  have hmul : PowerSeries.X * shiftQuot g = g := X_mul_shiftQuot hg
  rw [← hmul, map_mul, evalAtHom_X, zero_mul]

private lemma mvPowerSeries_subst_second_dvd {A : Type*} [CommRing A]
    (G : MvPowerSeries (Fin 2) A) {h₀ h₁ h₂ : PowerSeries A} (hh₀ : h₀.constantCoeff = 0)
    (hh₁ : h₁.constantCoeff = 0) (hh₂ : h₂.constantCoeff = 0) :
    h₀ - h₁ ∣ ((G.subst ![h₂, h₀] : PowerSeries A) - (G.subst ![h₂, h₁] : PowerSeries A)) := by
  let G' : MvPowerSeries (Fin 2) A := G.subst ![MvPowerSeries.X 1, MvPowerSeries.X 0]
  have hswap : ∀ u : PowerSeries A, u.constantCoeff = 0 →
      (G'.subst ![u, h₂] : PowerSeries A) = (G.subst ![h₂, u] : PowerSeries A) := by
    intro u hu
    have hsubX : MvPowerSeries.HasSubst ![MvPowerSeries.X (R := A) (σ := Fin 2) 1,
        MvPowerSeries.X 0] :=
      MvPowerSeries.hasSubst_finTwo (.X 1) (.X 0)
    have hsubU : MvPowerSeries.HasSubst ![u, h₂] :=
      MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero' hu) (.of_constantCoeff_zero' hh₂)
    dsimp only [G']
    rw [MvPowerSeries.subst_comp_subst_apply hsubX hsubU]
    congr 1
    ext i
    fin_cases i
    · simp [MvPowerSeries.subst_X hsubU]
    · simp [MvPowerSeries.subst_X hsubU]
  rw [← hswap h₀ hh₀, ← hswap h₁ hh₁]
  exact mvPowerSeries_subst_sub_subst_dvd G' hh₀ hh₁ hh₂

/-- A torsion point `torsionPoint f K T n c` vanishes if and only if `π ^ n ∣ c`. -/
theorem torsionPoint_eq_zero_iff {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] (c : 𝒪[K₀]) :
    torsionPoint f K T n c = 0 ↔ π ^ n ∣ c := by
  constructor
  · intro h0
    by_cases hc : c = 0
    · subst hc; exact dvd_zero _
    obtain ⟨k, u, hcu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hπ
    by_cases hnk : n ≤ k
    · rw [hcu]
      exact dvd_mul_of_dvd_right (pow_dvd_pow π hnk) (u : 𝒪[K₀])
    have hkn : k < n := Nat.lt_of_not_le hnk
    have _ : IsScalarTower K₀ (divisionField K T n) Ω :=
      isScalarTower_K0_divisionField_Omega K T n
    have hwk : torsionPoint f K T n (π ^ k) =
        evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
          (divisionFieldGen_mem_maximalIdeal K T n) (FrobeniusSeries.iterSeries f k) := by
      rw [torsionPoint, FrobeniusSeries.intertwineHom_pi_pow_toPowerSeries f k]
    have hw_ne : torsionPoint f K T n (π ^ k) ≠ 0 := by
      intro hw0
      have hcoe := congrArg
        (fun z : 𝒪[divisionField K T n] ↦ ((z : divisionField K T n) : Ω)) hw0
      rw [hwk, evalAtHom_iterSeries_divisionFieldGen K T k n hkn.le] at hcoe
      exact lubinTateTower_gen_ne_zero T (n - k) (by omega) (Subtype.ext hcoe)
    have hcw : torsionPoint f K T n c =
        evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
          (torsionPoint_mem_maximalIdeal f K T n (π ^ k))
          (f.intertwineHom f (u : 𝒪[K₀])).toPowerSeries := by
      rw [hcu, evalAtHom_intertwineHom_torsionPoint]
    let g := (f.intertwineHom f (u : 𝒪[K₀])).toPowerSeries
    have hg0 : g.constantCoeff = 0 := (f.intertwineHom f (u : 𝒪[K₀])).zero_constantCoeff
    have hsq0 : (shiftQuot g - PowerSeries.C (u : 𝒪[K₀])).constantCoeff = 0 := by
      rw [map_sub, constantCoeff_shiftQuot, f.coeff_one_intertwineHom, PowerSeries.constantCoeff_C,
        sub_self]
    have hg_eq : g = PowerSeries.X *
        (PowerSeries.C (u : 𝒪[K₀]) +
          PowerSeries.X * shiftQuot (shiftQuot g - PowerSeries.C (u : 𝒪[K₀]))) := by
      have h1 : shiftQuot g = PowerSeries.C (u : 𝒪[K₀]) +
          PowerSeries.X * shiftQuot (shiftQuot g - PowerSeries.C (u : 𝒪[K₀])) := by
        rw [X_mul_shiftQuot hsq0]
        ring
      have h2 := X_mul_shiftQuot hg0
      conv_lhs => rw [← h2, h1]
    have hC : evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
        (torsionPoint_mem_maximalIdeal f K T n (π ^ k)) (PowerSeries.C (u : 𝒪[K₀])) =
        algebraMap 𝒪[K₀] 𝒪[divisionField K T n] (u : 𝒪[K₀]) :=
      (evalAtHom _).commutes (u : 𝒪[K₀])
    have hev_unit : IsUnit (evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
        (torsionPoint_mem_maximalIdeal f K T n (π ^ k))
        (PowerSeries.C (u : 𝒪[K₀]) +
          PowerSeries.X * shiftQuot (shiftQuot g - PowerSeries.C (u : 𝒪[K₀])))) := by
      rw [map_add, map_mul, evalAtHom_X, hC]
      have hres : IsLocalRing.residue 𝒪[divisionField K T n]
          (algebraMap 𝒪[K₀] 𝒪[divisionField K T n] (u : 𝒪[K₀]) +
            torsionPoint f K T n (π ^ k) *
              evalAtHom (torsionPoint_mem_maximalIdeal f K T n (π ^ k))
                (shiftQuot (shiftQuot g - PowerSeries.C (u : 𝒪[K₀])))) ≠ 0 := by
        rw [map_add, map_mul,
          (IsLocalRing.residue_eq_zero_iff _).2 (torsionPoint_mem_maximalIdeal f K T n (π ^ k)),
          zero_mul, add_zero]
        exact ((u.isUnit.map (algebraMap 𝒪[K₀] 𝒪[divisionField K T n])).map
          (IsLocalRing.residue 𝒪[divisionField K T n])).ne_zero
      exact IsLocalRing.notMem_maximalIdeal.1
        (fun hm ↦ hres ((IsLocalRing.residue_eq_zero_iff _).2 hm))
    have hprod0 : torsionPoint f K T n c =
        torsionPoint f K T n (π ^ k) *
          evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
            (torsionPoint_mem_maximalIdeal f K T n (π ^ k))
            (PowerSeries.C (u : 𝒪[K₀]) +
              PowerSeries.X * shiftQuot (shiftQuot g - PowerSeries.C (u : 𝒪[K₀]))) := by
      rw [hcw]
      change evalAtHom _ g = _
      conv_lhs => rw [hg_eq]
      rw [map_mul, evalAtHom_X]
    rw [h0] at hprod0
    have hunit0 : evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
        (torsionPoint_mem_maximalIdeal f K T n (π ^ k))
        (PowerSeries.C (u : 𝒪[K₀]) +
          PowerSeries.X * shiftQuot (shiftQuot g - PowerSeries.C (u : 𝒪[K₀]))) = 0 :=
      (mul_eq_zero.1 hprod0.symm).resolve_left hw_ne
    exact absurd hunit0 hev_unit.ne_zero
  · rintro ⟨q, rfl⟩
    rw [mul_comm, ← evalAtHom_intertwineHom_torsionPoint]
    have hcongr : ∀ {x : 𝒪[divisionField K T n]} (hx : x ∈ 𝓂[divisionField K T n]), x = 0 →
        evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n) hx (f.intertwineHom f q).toPowerSeries =
          evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n) (Ideal.zero_mem 𝓂[divisionField K T n])
            (f.intertwineHom f q).toPowerSeries := by
      intro x hx heq; subst heq; rfl
    rw [hcongr _ (torsionPoint_pow_pi f K T n)]
    exact evalAtHom_zero_of_constantCoeff_eq_zero (f.intertwineHom f q).zero_constantCoeff

/-- Two torsion points `torsionPoint f K T n a` and `torsionPoint f K T n b` coincide if and
only if `π ^ n ∣ a - b`. -/
theorem torsionPoint_eq_iff {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] (a b : 𝒪[K₀]) :
    torsionPoint f K T n a = torsionPoint f K T n b ↔ π ^ n ∣ a - b := by
  have hsub_dvd : (f.intertwineHom f a).toPowerSeries - (f.intertwineHom f b).toPowerSeries ∣
      (f.intertwineHom f (a - b)).toPowerSeries := by
    have hadd1 : (f.intertwineHom f (a - b)).toPowerSeries =
        f.formalGroup.toPowerSeries.subst
          ![(f.intertwineHom f a).toPowerSeries, (f.intertwineHom f (-b)).toPowerSeries] := by
      rw [sub_eq_add_neg, f.intertwineHom_add]
    have hadd2 : (0 : PowerSeries 𝒪[K₀]) =
        f.formalGroup.toPowerSeries.subst
          ![(f.intertwineHom f b).toPowerSeries, (f.intertwineHom f (-b)).toPowerSeries] := by
      rw [← f.intertwineHom_add f b (-b), add_neg_cancel, f.intertwineHom_zero]
    have hdvd := mvPowerSeries_subst_sub_subst_dvd f.formalGroup.toPowerSeries
      (f.intertwineHom f a).zero_constantCoeff
      (f.intertwineHom f b).zero_constantCoeff
      (f.intertwineHom f (-b)).zero_constantCoeff
    rwa [← hadd1, ← hadd2, sub_zero] at hdvd
  have hadd_dvd : (f.intertwineHom f (a - b)).toPowerSeries ∣
      (f.intertwineHom f a).toPowerSeries - (f.intertwineHom f b).toPowerSeries := by
    have ha : a = b + (a - b) := by ring
    have h1 : (f.intertwineHom f a).toPowerSeries =
        f.formalGroup.toPowerSeries.subst
          ![(f.intertwineHom f b).toPowerSeries, (f.intertwineHom f (a - b)).toPowerSeries] := by
      conv_lhs => rw [ha]
      exact f.intertwineHom_add f b (a - b)
    have h2 : (f.intertwineHom f b).toPowerSeries =
        f.formalGroup.toPowerSeries.subst ![(f.intertwineHom f b).toPowerSeries, 0] :=
      (FormalGroup.add_zero (F := f.formalGroup) (f.intertwineHom f b).hasSubst).symm
    have hdvd := mvPowerSeries_subst_second_dvd f.formalGroup.toPowerSeries
      (h₀ := (f.intertwineHom f (a - b)).toPowerSeries) (h₁ := (0 : PowerSeries 𝒪[K₀]))
      (h₂ := (f.intertwineHom f b).toPowerSeries)
      (f.intertwineHom f (a - b)).zero_constantCoeff
      (PowerSeries.constantCoeff_zero)
      (f.intertwineHom f b).zero_constantCoeff
    rwa [sub_zero, ← h1, ← h2] at hdvd
  rw [← torsionPoint_eq_zero_iff hπ f K T n (a - b)]
  let ev := evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
    (divisionFieldGen_mem_maximalIdeal K T n)
  constructor
  · intro heq
    obtain ⟨Q, hQ⟩ := hsub_dvd
    have h0 :
        ev ((f.intertwineHom f a).toPowerSeries - (f.intertwineHom f b).toPowerSeries) = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 heq
    have hmul := congrArg ev hQ
    rw [map_mul, h0, zero_mul] at hmul
    exact hmul
  · intro h0
    obtain ⟨Q, hQ⟩ := hadd_dvd
    have hmul := congrArg ev hQ
    rw [map_mul, show ev (f.intertwineHom f (a - b)).toPowerSeries = 0 from h0,
      zero_mul] at hmul
    rw [map_sub, sub_eq_zero] at hmul
    exact hmul

/-- Every torsion point `torsionPoint f K T n a` is a root of `divisionPoly ... n`. -/
theorem isRoot_divisionPoly_torsionPoint {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] (a : 𝒪[K₀]) :
    let _ : IsLubinTateUniformizer p r π := isLubinTateUniformizer_of_irreducible hπ hchar hcard
    ((divisionPoly hπ hchar hcard f n).map (algebraMap 𝒪[K₀] 𝒪[divisionField K T n])).IsRoot
      (torsionPoint f K T n a) := by
  let _ : IsLubinTateUniformizer p r π := isLubinTateUniformizer_of_irreducible hπ hchar hcard
  refine (evalAtHom_eq_zero_iff_isRoot_of_isWeierstrassFactorization
    (isWeierstrassFactorization_divisionPoly hπ hchar hcard f n)
    (torsionPoint_mem_maximalIdeal f K T n a)).1 ?_
  rw [(FrobeniusSeries.intertwineHom_pi_pow_toPowerSeries f n).symm,
    evalAtHom_intertwineHom_torsionPoint]
  exact (torsionPoint_eq_zero_iff hπ f K T n (π ^ n * a)).2 (dvd_mul_right _ _)

/-- The quotient ring `𝒪[K₀] ⧸ Ideal.span {π ^ n}` has cardinality `(p ^ r) ^ n`. -/
theorem natCard_quotient_span_pow {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} (hπ : Irreducible π)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (n : ℕ) :
    Nat.card (𝒪[K₀] ⧸ Ideal.span {π ^ n}) = (p ^ r) ^ n := by
  rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow, hcard]

/-- The quotient ring `𝒪[K₀] ⧸ Ideal.span {π ^ n}` is finite. -/
theorem finite_quotient_span_pow {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]} (hπ : Irreducible π)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (n : ℕ) :
    Finite (𝒪[K₀] ⧸ Ideal.span {π ^ n}) :=
  Nat.finite_of_card_ne_zero (by
    rw [natCard_quotient_span_pow hπ hcard n]
    exact (pow_pos (pow_pos (Fact.out : p.Prime).pos r) n).ne')

/-- Over `𝒪[divisionField K T n]`, `divisionPoly ... n` splits completely into distinct linear
factors indexed by `𝒪[K₀] ⧸ Ideal.span {π ^ n}`. -/
theorem divisionPoly_map_eq_prod {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)]
    [Fintype (𝒪[K₀] ⧸ Ideal.span {π ^ n})] :
    (divisionPoly hπ hchar hcard f n).map (algebraMap 𝒪[K₀] 𝒪[divisionField K T n]) =
      ∏ q : 𝒪[K₀] ⧸ Ideal.span {π ^ n},
        (Polynomial.X - Polynomial.C (torsionPoint f K T n q.out)) := by
  have hnat := natCard_quotient_span_pow hπ hcard n
  let L := divisionField K T n
  refine Polynomial.map_injective (algebraMap 𝒪[L] L) Subtype.coe_injective ?_
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_prod]
  have hprod_map : (∏ q : 𝒪[K₀] ⧸ Ideal.span {π ^ n},
      (Polynomial.X - Polynomial.C (torsionPoint f K T n q.out)).map (algebraMap 𝒪[L] L)) =
      ∏ q : 𝒪[K₀] ⧸ Ideal.span {π ^ n},
        (Polynomial.X - Polynomial.C ((torsionPoint f K T n q.out : 𝒪[L]) : L)) := by
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [hprod_map]
  have hinj : Function.Injective (fun q : 𝒪[K₀] ⧸ Ideal.span {π ^ n} ↦
      ((torsionPoint f K T n q.out : 𝒪[L]) : L)) := by
    intro q₁ q₂ heq
    have heq' : torsionPoint f K T n q₁.out = torsionPoint f K T n q₂.out :=
      Subtype.ext heq
    rw [torsionPoint_eq_iff hπ f K T n, ← Ideal.mem_span_singleton,
      ← Ideal.Quotient.eq] at heq'
    simpa [Quotient.out_eq] using heq'
  have hdvd : (∏ q : 𝒪[K₀] ⧸ Ideal.span {π ^ n},
      (Polynomial.X - Polynomial.C ((torsionPoint f K T n q.out : 𝒪[L]) : L))) ∣
      (divisionPoly hπ hchar hcard f n).map (algebraMap 𝒪[K₀] L) := by
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C hinj hab)
      fun q _ ↦ Polynomial.dvd_iff_isRoot.2 ?_
    have hr := isRoot_divisionPoly_torsionPoint hπ hchar hcard f K T n q.out
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hr ⊢
    have hcoe := congrArg (algebraMap 𝒪[L] L) hr
    rw [Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq 𝒪[K₀] 𝒪[L] L] at hcoe
    exact hcoe
  have hmonL : (∏ q : 𝒪[K₀] ⧸ Ideal.span {π ^ n},
      (Polynomial.X - Polynomial.C ((torsionPoint f K T n q.out : 𝒪[L]) : L))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun q _ ↦ Polynomial.monic_X_sub_C _
  have hmonR : ((divisionPoly hπ hchar hcard f n).map (algebraMap 𝒪[K₀] L)).Monic :=
    (isDistinguishedAt_divisionPoly hπ hchar hcard f n).monic.map _
  have hdegL : (∏ q : 𝒪[K₀] ⧸ Ideal.span {π ^ n},
      (Polynomial.X - Polynomial.C ((torsionPoint f K T n q.out : 𝒪[L]) : L))).natDegree =
      (p ^ r) ^ n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun q _ ↦ Polynomial.monic_X_sub_C _)]
    rw [Finset.sum_congr rfl (fun q _ ↦ Polynomial.natDegree_X_sub_C _),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_eq_nat_card, hnat]
  have hdegR : ((divisionPoly hπ hchar hcard f n).map (algebraMap 𝒪[K₀] L)).natDegree =
      (p ^ r) ^ n := by
    rw [(isDistinguishedAt_divisionPoly hπ hchar hcard f n).monic.natDegree_map,
      natDegree_divisionPoly]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonL hmonR hdvd
    (by rw [hdegL, hdegR])

end DivisionTower

end PaperLib.LubinTate
