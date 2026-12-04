module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.DivisionTower

import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Lubin--Tate Galois Characters and Norm Compatibility

Over a nonarchimedean local field `K₀` with integer ring `𝒪[K₀]`, uniformizer `π`, and a
Frobenius series `f : FrobeniusSeries p r π`, this module establishes under standard Lean axioms:

1. Splitting of `primitiveDivisionPoly` over `𝒪[divisionField K T (n + 1)]`
   (`primitiveDivisionPoly_succ_map_eq_prod`) and Galoisness of `divisionField K T n` over `K`
   (`isGalois_divisionField`).
2. The Lubin--Tate Galois character `lubinTateCharHom` and (when `TauCeti.IsUnramified K₀ K`)
   the isomorphism `lubinTateChar` between `Gal(divisionField K T n / K)` and
   `(𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ`.
3. Norm compatibility along the Lubin--Tate tower (`norm_evalAt_one_eq_prod_torsion` and
   `norm_evalAt_succ_eq_prod_torsion`).

## Main definitions

* `PaperLib.LubinTate.lubinTateCharHom`: the Lubin--Tate Galois character homomorphism
  `(divisionField K T n ≃ₐ[K] divisionField K T n) →* (𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ`.
* `PaperLib.LubinTate.lubinTateChar`: the Lubin--Tate Galois character isomorphism
  `(divisionField K T n ≃ₐ[K] divisionField K T n) ≃* (𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ` when
  `K / K₀` is unramified.

## Main results

* `PaperLib.LubinTate.coe_evalAtHom_eq_of_coe_eq` and
  `PaperLib.LubinTate.coe_torsionPoint_succ_pi_mul`: ambient-field agreement of `evalAtHom` and
  the tower relation `[π * b]_f(v_{n+1}) = [b]_f(v_n)`.
* `PaperLib.LubinTate.primitiveDivisionPoly_succ_map_eq_prod` and
  `PaperLib.LubinTate.isGalois_divisionField`: splitting of the primitive division polynomial
  over `𝒪[divisionField K T (n + 1)]` and Galoisness of `divisionField K T n / K`.
* `PaperLib.LubinTate.evalAtHom_congr`, `PaperLib.LubinTate.evalAtHom_map`, and
  `PaperLib.LubinTate.evalAtHom_smul_algEquiv`: congruence, base-change, and Galois equivariance
  properties of `evalAtHom`.
* `PaperLib.LubinTate.lubinTateCharHom_spec`,
  `PaperLib.LubinTate.lubinTateCharHom_smul_torsionPoint`,
  `PaperLib.LubinTate.lubinTateCharHom_injective`, `PaperLib.LubinTate.lubinTateChar_apply`,
  `PaperLib.LubinTate.lubinTateChar_smul_divisionFieldGen`, and
  `PaperLib.LubinTate.lubinTateChar_smul_torsionPoint`: defining action, injectivity, and torsion
  action formulas for `lubinTateCharHom` and `lubinTateChar`.
* `PaperLib.LubinTate.norm_evalAt_one_eq_prod_torsion` and
  `PaperLib.LubinTate.norm_evalAt_succ_eq_prod_torsion`: norm compatibility along the Lubin--Tate
  tower from `K₁` to `K` and from `K_{n+2}` to `K_{n+1}`.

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

section GaloisNorm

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

/-- Two power series evaluations `evalAtHom` over subfields `L₁, L₂ ⊆ Ω` at points `x₁, x₂` with
the same image in `Ω` coincide in `Ω`. -/
theorem coe_evalAtHom_eq_of_coe_eq {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra K₀ Ω] [IsValuativeTopology Ω]
    [T2Space Ω] {L₁ L₂ : Type*} [Field L₁] [ValuativeRel L₁] [TopologicalSpace L₁]
    [IsNonarchimedeanLocalField L₁] [Algebra K₀ L₁] [Algebra L₁ Ω] [IsScalarTower K₀ L₁ Ω]
    [ValuativeExtension K₀ L₁] [ValuativeExtension L₁ Ω] [Algebra.IsAlgebraic L₁ Ω]
    [Field L₂] [ValuativeRel L₂] [TopologicalSpace L₂] [IsNonarchimedeanLocalField L₂]
    [Algebra K₀ L₂] [Algebra L₂ Ω] [IsScalarTower K₀ L₂ Ω] [ValuativeExtension K₀ L₂]
    [ValuativeExtension L₂ Ω] [Algebra.IsAlgebraic L₂ Ω]
    {x₁ : 𝒪[L₁]} (hx₁ : x₁ ∈ 𝓂[L₁]) {x₂ : 𝒪[L₂]} (hx₂ : x₂ ∈ 𝓂[L₂])
    (hx : algebraMap L₁ Ω (x₁ : L₁) = algebraMap L₂ Ω (x₂ : L₂)) (g : PowerSeries 𝒪[K₀]) :
    algebraMap L₁ Ω (evalAtHom (R := 𝒪[K₀]) (L := L₁) hx₁ g : 𝒪[L₁]) =
      algebraMap L₂ Ω (evalAtHom (R := 𝒪[K₀]) (L := L₂) hx₂ g : 𝒪[L₂]) := by
  have _ : IsScalarTower 𝒪[K₀] L₁ Ω :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ Ω,
        IsScalarTower.algebraMap_apply K₀ L₁ Ω, ← IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L₁]
  have _ : IsScalarTower 𝒪[K₀] L₂ Ω :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ Ω,
        IsScalarTower.algebraMap_apply K₀ L₂ Ω, ← IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L₂]
  have hcont₁ : Continuous (algebraMap L₁ Ω) :=
    TauCeti.continuous_algebraMap_of_valuativeExtension L₁ Ω
  have hcont₂ : Continuous (algebraMap L₂ Ω) :=
    TauCeti.continuous_algebraMap_of_valuativeExtension L₂ Ω
  have hs₁ := (hasSum_evalAtHom (R := 𝒪[K₀]) (L := L₁) hx₁ g).map
    (algebraMap L₁ Ω).toAddMonoidHom hcont₁
  have hs₂ := (hasSum_evalAtHom (R := 𝒪[K₀]) (L := L₂) hx₂ g).map
    (algebraMap L₂ Ω).toAddMonoidHom hcont₂
  change HasSum (fun k : ℕ ↦ algebraMap L₁ Ω (PowerSeries.coeff k g • (x₁ : L₁) ^ k))
    (algebraMap L₁ Ω (evalAtHom (R := 𝒪[K₀]) (L := L₁) hx₁ g : 𝒪[L₁])) at hs₁
  change HasSum (fun k : ℕ ↦ algebraMap L₂ Ω (PowerSeries.coeff k g • (x₂ : L₂) ^ k))
    (algebraMap L₂ Ω (evalAtHom (R := 𝒪[K₀]) (L := L₂) hx₂ g : 𝒪[L₂])) at hs₂
  have heq : (fun k : ℕ ↦ algebraMap L₁ Ω (PowerSeries.coeff k g • (x₁ : L₁) ^ k)) =
      fun k : ℕ ↦ algebraMap L₂ Ω (PowerSeries.coeff k g • (x₂ : L₂) ^ k) := by
    ext k
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, map_pow,
      ← IsScalarTower.algebraMap_apply 𝒪[K₀] L₁ Ω,
      ← IsScalarTower.algebraMap_apply 𝒪[K₀] L₂ Ω, hx]
  rw [heq] at hs₁
  exact hs₁.unique hs₂

/-- Multiplying by the uniformizer `π` steps down one level in the division tower:
`[π * b]_f(v_{n+1}) = [b]_f(v_n)` inside `Ω`. -/
theorem coe_torsionPoint_succ_pi_mul {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)]
    [ValuativeRel (divisionField K T (n + 1))] [TopologicalSpace (divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField (divisionField K T (n + 1))]
    [ValuativeExtension K (divisionField K T (n + 1))]
    [ValuativeExtension K₀ (divisionField K T (n + 1))] (b : 𝒪[K₀]) :
    ((torsionPoint f K T (n + 1) (π * b) : 𝒪[divisionField K T (n + 1)]) : Ω) =
      ((torsionPoint f K T n b : 𝒪[divisionField K T n]) : Ω) := by
  have _ : Module.Finite K (divisionField K T (n + 1)) := finite_divisionField K T (n + 1)
  have _ : Module.Finite K (divisionField K T n) := finite_divisionField K T n
  have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) (divisionField K T (n + 1))
  have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) (divisionField K T n)
  have _ : IsScalarTower K₀ (divisionField K T (n + 1)) Ω :=
    isScalarTower_K0_divisionField_Omega K T (n + 1)
  have _ : IsScalarTower K₀ (divisionField K T n) Ω :=
    isScalarTower_K0_divisionField_Omega K T n
  have _ : Algebra.IsAlgebraic (divisionField K T (n + 1)) Ω :=
    Algebra.IsAlgebraic.tower_top (K := K₀) (divisionField K T (n + 1))
  have _ : Algebra.IsAlgebraic (divisionField K T n) Ω :=
    Algebra.IsAlgebraic.tower_top (K := K₀) (divisionField K T n)
  have hπ_coe : algebraMap (divisionField K T (n + 1)) Ω
      (torsionPoint f K T (n + 1) π : 𝒪[divisionField K T (n + 1)]) =
      algebraMap (divisionField K T n) Ω (divisionFieldGen K T n : 𝒪[divisionField K T n]) := by
    have hπ_def : torsionPoint f K T (n + 1) π =
        evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (n + 1))
          (divisionFieldGen_mem_maximalIdeal K T (n + 1)) f.toPowerSeries :=
      congrArg (evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1))) f.intertwineHom_pi
    rw [hπ_def]
    change ((evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (n + 1))
      (divisionFieldGen_mem_maximalIdeal K T (n + 1)) f.toPowerSeries :
      𝒪[divisionField K T (n + 1)]) : Ω) =
      ((divisionFieldGen K T n : 𝒪[divisionField K T n]) : Ω)
    rw [evalAtHom_f_divisionFieldGen_succ K T n, coe_coe_divisionFieldGen]
  rw [mul_comm, ← evalAtHom_intertwineHom_torsionPoint]
  exact coe_evalAtHom_eq_of_coe_eq (torsionPoint_mem_maximalIdeal f K T (n + 1) π)
    (divisionFieldGen_mem_maximalIdeal K T n) hπ_coe (f.intertwineHom f b).toPowerSeries

/-- Over `𝒪[divisionField K T (n + 1)]`, the `(n + 1)`-st primitive division polynomial splits
completely into linear factors indexed by `(𝒪[K₀] ⧸ Ideal.span {π ^ (n + 1)})ˣ`. -/
theorem primitiveDivisionPoly_succ_map_eq_prod {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T (n + 1))] [TopologicalSpace (divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField (divisionField K T (n + 1))]
    [ValuativeExtension K (divisionField K T (n + 1))]
    [ValuativeExtension K₀ (divisionField K T (n + 1))]
    [Fintype (𝒪[K₀] ⧸ Ideal.span {π ^ (n + 1)})ˣ] :
    (primitiveDivisionPoly hπ hchar hcard f (n + 1)).map
        (algebraMap 𝒪[K₀] 𝒪[divisionField K T (n + 1)]) =
      ∏ u : (𝒪[K₀] ⧸ Ideal.span {π ^ (n + 1)})ˣ,
        (Polynomial.X - Polynomial.C
          (torsionPoint f K T (n + 1) (u : 𝒪[K₀] ⧸ Ideal.span {π ^ (n + 1)}).out)) := by
  let L₀ := divisionField K T n
  let L₁ := divisionField K T (n + 1)
  have _ : Module.Finite K L₀ := finite_divisionField K T n
  have _ : Module.Finite K L₁ := finite_divisionField K T (n + 1)
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω L₀
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω L₀
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω L₀
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω L₀
  have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L₀
  have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L₁
  have _ : ValuativeExtension K₀ L₀ := ValuativeExtension.trans K₀ K L₀
  have _ : IsScalarTower K₀ L₀ Ω := isScalarTower_K0_divisionField_Omega K T n
  have _ : IsScalarTower K₀ L₁ Ω := isScalarTower_K0_divisionField_Omega K T (n + 1)
  have _ : IsScalarTower 𝒪[K₀] 𝒪[L₁] Ω :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      change algebraMap 𝒪[K₀] Ω a = algebraMap L₁ Ω (algebraMap 𝒪[L₁] L₁ (algebraMap 𝒪[K₀] 𝒪[L₁] a))
      rw [← IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[L₁] L₁,
        IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L₁,
        IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ Ω,
        ← IsScalarTower.algebraMap_apply K₀ L₁ Ω]
  have _ : IsScalarTower 𝒪[K₀] 𝒪[L₀] Ω :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      change algebraMap 𝒪[K₀] Ω a = algebraMap L₀ Ω (algebraMap 𝒪[L₀] L₀ (algebraMap 𝒪[K₀] 𝒪[L₀] a))
      rw [← IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[L₀] L₀,
        IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L₀,
        IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ Ω,
        ← IsScalarTower.algebraMap_apply K₀ L₀ Ω]
  have hinjL₁ : Function.Injective (algebraMap 𝒪[L₁] Ω) :=
    fun x y hxy ↦ Subtype.ext (FaithfulSMul.algebraMap_injective L₁ Ω hxy)
  refine Polynomial.map_injective (algebraMap 𝒪[L₁] Ω) hinjL₁ ?_
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_prod]
  let R₀ := 𝒪[K₀] ⧸ Ideal.span {π ^ n}
  let R₁ := 𝒪[K₀] ⧸ Ideal.span {π ^ (n + 1)}
  have _ : Finite R₀ := finite_quotient_span_pow hπ hcard n
  have _ : Finite R₁ := finite_quotient_span_pow hπ hcard (n + 1)
  let _ : Fintype R₀ := Fintype.ofFinite R₀
  let _ : Fintype R₁ := Fintype.ofFinite R₁
  let _ : DecidablePred (fun q : R₁ ↦ IsUnit q) := Classical.decPred _
  have hdiv1 := congrArg (Polynomial.map (algebraMap 𝒪[L₁] Ω))
    (divisionPoly_map_eq_prod hπ hchar hcard f K T (n + 1))
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_prod,
    divisionPoly_succ hπ hchar hcard f n, Polynomial.map_mul] at hdiv1
  have hsplit : (∏ q : R₁, (Polynomial.map (algebraMap 𝒪[L₁] Ω)
      (Polynomial.X - Polynomial.C (torsionPoint f K T (n + 1) q.out)))) =
      (∏ q ∈ Finset.univ.filter (fun q : R₁ ↦ IsUnit q),
        (Polynomial.X - Polynomial.C ((torsionPoint f K T (n + 1) q.out : 𝒪[L₁]) : Ω))) *
      (∏ q ∈ Finset.univ.filter (fun q : R₁ ↦ ¬ IsUnit q),
        (Polynomial.X - Polynomial.C ((torsionPoint f K T (n + 1) q.out : 𝒪[L₁]) : Ω))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : R₁ ↦ IsUnit q)]
    congr 1 <;> refine Finset.prod_congr rfl fun q _ ↦ ?_
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
  rw [hsplit] at hdiv1
  have hprod_unit : (∏ u : R₁ˣ, Polynomial.map (algebraMap 𝒪[L₁] Ω)
      (Polynomial.X - Polynomial.C (torsionPoint f K T (n + 1) (u : R₁).out))) =
      ∏ q ∈ Finset.univ.filter (fun q : R₁ ↦ IsUnit q),
        (Polynomial.X - Polynomial.C ((torsionPoint f K T (n + 1) q.out : 𝒪[L₁]) : Ω)) := by
    refine Finset.prod_bij (fun u _ ↦ (u : R₁)) (fun u _ ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
      (fun q hq ↦ ?_) (fun u _ ↦ ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u.isUnit⟩
    · exact Units.ext h
    · obtain ⟨u, rfl⟩ := (Finset.mem_filter.1 hq).2
      exact ⟨u, Finset.mem_univ _, rfl⟩
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
  have hprod_nonunit : (divisionPoly hπ hchar hcard f n).map (algebraMap 𝒪[K₀] Ω) =
      ∏ q ∈ Finset.univ.filter (fun q : R₁ ↦ ¬ IsUnit q),
        (Polynomial.X - Polynomial.C ((torsionPoint f K T (n + 1) q.out : 𝒪[L₁]) : Ω)) := by
    have hdiv0 := congrArg (Polynomial.map (algebraMap 𝒪[L₀] Ω))
      (divisionPoly_map_eq_prod hπ hchar hcard f K T n)
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_prod] at hdiv0
    rw [hdiv0]
    refine Finset.prod_bij (fun b _ ↦ Ideal.Quotient.mk (Ideal.span {π ^ (n + 1)}) (π * b.out))
      (fun b _ ↦ ?_) (fun b₁ _ b₂ _ heq ↦ ?_) (fun q hq ↦ ?_) (fun b _ ↦ ?_)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hu ↦ ?_⟩
      obtain ⟨c, hc⟩ := hu
      have hc' : Ideal.Quotient.mk (Ideal.span {π ^ (n + 1)})
          (π * b.out * (c⁻¹ : R₁ˣ).val.out) = 1 := by
        rw [map_mul, Ideal.Quotient.mk_out, ← hc, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hsub : π * b.out * (c⁻¹ : R₁ˣ).val.out - 1 ∈ Ideal.span {π ^ (n + 1)} :=
        Ideal.Quotient.eq.1 (by simpa [Quotient.out_eq] using hc')
      have hdvd1 : π ∣ π * b.out * (c⁻¹ : R₁ˣ).val.out - 1 :=
        dvd_trans (dvd_pow_self π (Nat.succ_ne_zero n)) (Ideal.mem_span_singleton.1 hsub)
      exact hπ.not_isUnit (isUnit_of_dvd_one ((dvd_sub_right (dvd_mul_of_dvd_left
        (dvd_mul_right π b.out) (c⁻¹ : R₁ˣ).val.out)).1 hdvd1))
    · have hsub : π * b₁.out - π * b₂.out ∈ Ideal.span {π ^ (n + 1)} :=
        Ideal.Quotient.eq.1 heq
      rw [← mul_sub, Ideal.mem_span_singleton, pow_succ'] at hsub
      obtain ⟨d, hd⟩ := hsub
      have hd' : b₁.out - b₂.out = π ^ n * d :=
        mul_left_cancel₀ hπ.ne_zero (by linear_combination hd)
      have hq : Ideal.Quotient.mk (Ideal.span {π ^ n}) b₁.out =
          Ideal.Quotient.mk (Ideal.span {π ^ n}) b₂.out :=
        Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨d, hd'⟩)
      simpa [Quotient.out_eq] using hq
    · have hnu : ¬ IsUnit q := (Finset.mem_filter.1 hq).2
      have hpi_dvd : π ∣ q.out := by
        rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq, IsLocalRing.mem_maximalIdeal]
        intro hu
        have huq : IsUnit (Ideal.Quotient.mk (Ideal.span {π ^ (n + 1)}) q.out) :=
          hu.map _
        rw [Ideal.Quotient.mk_out] at huq
        exact hnu huq
      obtain ⟨c, hc⟩ := hpi_dvd
      refine ⟨Ideal.Quotient.mk (Ideal.span {π ^ n}) c, Finset.mem_univ _, ?_⟩
      have hmk : (Ideal.Quotient.mk (Ideal.span {π ^ n}) c).out - c ∈ Ideal.span {π ^ n} :=
        Ideal.Quotient.eq.1 (by rw [Ideal.Quotient.mk_out])
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hmk
      have heq : π * (Ideal.Quotient.mk (Ideal.span {π ^ n}) c).out - q.out ∈
          Ideal.span {π ^ (n + 1)} := by
        rw [Ideal.mem_span_singleton, hc, ← mul_sub, hd, pow_succ']
        exact ⟨d, by ring⟩
      rw [Ideal.Quotient.eq.2 heq, Ideal.Quotient.mk_out]
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      have hmk : (Ideal.Quotient.mk (Ideal.span {π ^ (n + 1)}) (π * b.out)).out - π * b.out ∈
          Ideal.span {π ^ (n + 1)} :=
        Ideal.Quotient.eq.1 (by rw [Ideal.Quotient.mk_out])
      have htp : torsionPoint f K T (n + 1)
          (Ideal.Quotient.mk (Ideal.span {π ^ (n + 1)}) (π * b.out)).out =
          torsionPoint f K T (n + 1) (π * b.out) :=
        (torsionPoint_eq_iff hπ f K T (n + 1) _ _).2 (Ideal.mem_span_singleton.1 hmk)
      change ((torsionPoint f K T n b.out : 𝒪[L₀]) : Ω) =
        ((torsionPoint f K T (n + 1) _ : 𝒪[L₁]) : Ω)
      rw [htp, coe_torsionPoint_succ_pi_mul f K T n b.out]
  rw [← hprod_unit, ← hprod_nonunit] at hdiv1
  have hne : ((divisionPoly hπ hchar hcard f n).map (algebraMap 𝒪[K₀] Ω)) ≠ 0 :=
    ((isDistinguishedAt_divisionPoly hπ hchar hcard f n).monic.map _).ne_zero
  rw [mul_comm] at hdiv1
  exact mul_right_cancel₀ hne hdiv1

private lemma withDivisionField {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} {f : FrobeniusSeries p r π}
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    [ValuativeExtension K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    {P : Prop}
    (h : ∀ [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)],
      [IsNonarchimedeanLocalField (divisionField K T n)] →
      [ValuativeExtension K (divisionField K T n)] →
      [ValuativeExtension K₀ (divisionField K T n)] → P) : P := by
  have _ : Module.Finite K (divisionField K T n) := finite_divisionField K T n
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω (divisionField K T n)
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω (divisionField K T n)
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω (divisionField K T n)
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω (divisionField K T n)
  have _ : ValuativeExtension K₀ (divisionField K T n) :=
    ValuativeExtension.trans K₀ K (divisionField K T n)
  exact h

/-- Every division field `divisionField K T n` is Galois over `K`. -/
theorem isGalois_divisionField {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) :
    IsGalois K (divisionField K T n) := by
  refine withDivisionField K T n fun [ValuativeRel (divisionField K T n)]
    [TopologicalSpace (divisionField K T n)] _ _ _ ↦ ?_
  let L := divisionField K T n
  have _ : Module.Finite K L := finite_divisionField K T n
  have _ : IsScalarTower K₀ L Ω := isScalarTower_K0_divisionField_Omega K T n
  have _ : IsScalarTower 𝒪[K₀] K L :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L, IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ K,
        IsScalarTower.algebraMap_apply K₀ K L]
  have _ : IsScalarTower 𝒪[K₀] K Ω :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ Ω, IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ K,
        IsScalarTower.algebraMap_apply K₀ K Ω]
  let P : K[X] := (divisionPoly hπ hchar hcard f n).map (algebraMap 𝒪[K₀] K)
  let R := 𝒪[K₀] ⧸ Ideal.span {π ^ n}
  have _ : Finite R := finite_quotient_span_pow hπ hcard n
  let _ : Fintype R := Fintype.ofFinite R
  have hP_mapL : P.map (algebraMap K L) = ∏ q : R,
      (Polynomial.X - Polynomial.C ((torsionPoint f K T n q.out : 𝒪[L]) : L)) := by
    have h1 := congrArg (Polynomial.map (algebraMap 𝒪[L] L))
      (divisionPoly_map_eq_prod hπ hchar hcard f K T n)
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_prod] at h1
    dsimp only [P]
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [h1]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hsplitsL : (P.map (algebraMap K L)).Splits := by
    rw [hP_mapL]
    exact Polynomial.Splits.prod fun q _ ↦ Polynomial.Splits.X_sub_C _
  have hinjL : Function.Injective (fun q : R ↦ ((torsionPoint f K T n q.out : 𝒪[L]) : L)) := by
    intro q₁ q₂ heq
    have heq' : torsionPoint f K T n q₁.out = torsionPoint f K T n q₂.out := Subtype.ext heq
    rw [torsionPoint_eq_iff hπ f K T n, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at heq'
    simpa [Quotient.out_eq] using heq'
  have hnodupL : (P.map (algebraMap K L)).roots.Nodup := by
    rw [hP_mapL, Polynomial.roots_prod_X_sub_C_map]
    exact Finset.univ.nodup.map hinjL
  have hneL : P.map (algebraMap K L) ≠ 0 := by
    have hmon : P.Monic := (isDistinguishedAt_divisionPoly hπ hchar hcard f n).monic.map _
    exact (hmon.map (algebraMap K L)).ne_zero
  have hsep : P.Separable := by
    rw [← Polynomial.separable_map (algebraMap K L)]
    exact (Polynomial.nodup_roots_iff_of_splits hneL hsplitsL).1 hnodupL
  have hsplit : P.IsSplittingField K L := by
    rw [IntermediateField.isSplittingField_iff (L := Ω)]
    refine ⟨hsplitsL, ?_⟩
    have hP_mapΩ : P.map (algebraMap K Ω) = ∏ q : R,
        (Polynomial.X - Polynomial.C ((torsionPoint f K T n q.out : 𝒪[L]) : Ω)) := by
      have h2 := congrArg (Polynomial.map (algebraMap L Ω)) hP_mapL
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_prod] at h2
      rw [h2]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    have hPne : P ≠ 0 := ((isDistinguishedAt_divisionPoly hπ hchar hcard f n).monic.map _).ne_zero
    apply le_antisymm
    · refine IntermediateField.adjoin_simple_le_iff.2 ?_
      refine IntermediateField.subset_adjoin K _ ?_
      rw [Polynomial.mem_rootSet_of_ne hPne, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        hP_mapΩ, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (1 : R)) ?_
      have h1 : torsionPoint f K T n (1 : R).out = divisionFieldGen K T n := by
        have hmk : (1 : R).out - 1 ∈ Ideal.span {π ^ n} :=
          Ideal.Quotient.eq.1 (by rw [Ideal.Quotient.mk_out]; rfl)
        rw [← torsionPoint_one f K T n]
        exact (torsionPoint_eq_iff hπ f K T n _ _).2 (Ideal.mem_span_singleton.1 hmk)
      rw [h1, coe_coe_divisionFieldGen, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self]
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Polynomial.mem_rootSet_of_ne hPne, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        hP_mapΩ, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hx
      obtain ⟨q, _, hq⟩ := hx
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq
      rw [hq]
      exact SetLike.coe_mem ((torsionPoint f K T n q.out : 𝒪[L]) : L)
  exact IsGalois.of_separable_splitting_field hsep

/-- Evaluation `evalAtHom` respects equality of evaluation points in `𝓂[L]`. -/
theorem evalAtHom_congr {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x₁ x₂ : 𝒪[L]} (hx₁ : x₁ ∈ 𝓂[L]) (hx₂ : x₂ ∈ 𝓂[L])
    (h : x₁ = x₂) (g : PowerSeries R) :
    evalAtHom (R := R) (L := L) hx₁ g = evalAtHom (R := R) (L := L) hx₂ g := by
  subst h; rfl

/-- Evaluating `g.map (algebraMap R S)` at `x ∈ 𝓂[L]` agrees with evaluating `g` at `x`. -/
theorem evalAtHom_map {R S L : Type*} [CommRing R] [CommRing S] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R S] [Algebra R 𝒪[L]]
    [Algebra R L] [IsScalarTower R 𝒪[L] L] [Algebra S 𝒪[L]] [Algebra S L]
    [IsScalarTower S 𝒪[L] L] [IsScalarTower R S L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L])
    (g : PowerSeries R) :
    evalAtHom (R := S) (L := L) hx (g.map (algebraMap R S)) =
      evalAtHom (R := R) (L := L) hx g := by
  have hs₁ := hasSum_evalAtHom (R := S) (L := L) hx (g.map (algebraMap R S))
  have hs₂ := hasSum_evalAtHom (R := R) (L := L) hx g
  have heq : (fun k : ℕ ↦ PowerSeries.coeff k (g.map (algebraMap R S)) • (x : L) ^ k) =
      fun k : ℕ ↦ PowerSeries.coeff k g • (x : L) ^ k := by
    ext k
    rw [PowerSeries.coeff_map, Algebra.smul_def, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply R S L]
  rw [heq] at hs₁
  exact Subtype.ext (hs₁.unique hs₂)

/-- A `K`-algebra automorphism `σ : L ≃ₐ[K] L` commutes with `evalAtHom` on `PowerSeries R`
whenever `R` maps into `K`. -/
theorem evalAtHom_smul_algEquiv {R K L : Type*} [CommRing R] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [Algebra R K] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R 𝒪[L] L]
    (σ : L ≃ₐ[K] L) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) (g : PowerSeries R) :
    σ • evalAtHom (R := R) (L := L) hx g =
      evalAtHom (R := R) (L := L) (smul_mem_maximalIdeal_of_mem σ hx) g := by
  have hcont : Continuous σ := AlgEquiv.continuous_of_valuativeExtension σ
  have hs₁ := (hasSum_evalAtHom (R := R) (L := L) hx g).map σ.toAddMonoidHom hcont
  have hs₂ := hasSum_evalAtHom (R := R) (L := L) (smul_mem_maximalIdeal_of_mem σ hx) g
  change HasSum (fun k : ℕ ↦ σ (PowerSeries.coeff k g • (x : L) ^ k))
    (σ ((evalAtHom (R := R) (L := L) hx g : 𝒪[L]) : L)) at hs₁
  have heq : (fun k : ℕ ↦ σ (PowerSeries.coeff k g • (x : L) ^ k)) =
      fun k : ℕ ↦ PowerSeries.coeff k g • ((σ • x : 𝒪[L]) : L) ^ k := by
    ext k
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow,
      IsScalarTower.algebraMap_apply R K L, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply R K L, AlgEquiv.coe_smul_integerRing]
  rw [heq] at hs₁
  exact Subtype.ext (by
    rw [AlgEquiv.coe_smul_integerRing]
    exact hs₁.unique hs₂)

private lemma algEquiv_smul_algebraMap_integerRing {K₀ K L : Type*} [Field K₀] [ValuativeRel K₀]
    [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [Algebra K₀ K] [Algebra K L]
    [Algebra K₀ L] [IsScalarTower K₀ K L] [ValuativeExtension K L]
    [ValuativeExtension K₀ L] [Module.Finite K L] (σ : L ≃ₐ[K] L) (a : 𝒪[K₀]) :
    σ • algebraMap 𝒪[K₀] 𝒪[L] a = algebraMap 𝒪[K₀] 𝒪[L] a := by
  apply Subtype.ext
  rw [AlgEquiv.coe_smul_integerRing]
  change σ (algebraMap 𝒪[K₀] L a) = algebraMap 𝒪[K₀] L a
  rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L, IsScalarTower.algebraMap_apply K₀ K L,
    AlgEquiv.commutes]

private lemma existsUnique_torsionPoint_algEquiv {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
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
    (σ : divisionField K T n ≃ₐ[K] divisionField K T n) :
    ∃! q : 𝒪[K₀] ⧸ Ideal.span {π ^ n},
      ((σ (divisionFieldGen K T n : divisionField K T n) : divisionField K T n)) =
        (torsionPoint f K T n q.out : divisionField K T n) := by
  let L := divisionField K T n
  have _ : Module.Finite K L := finite_divisionField K T n
  have _ : Algebra.IsAlgebraic K L := ⟨fun x ↦ IsAlgebraic.of_finite K x⟩
  have _ : Finite (𝒪[K₀] ⧸ Ideal.span {π ^ n}) := finite_quotient_span_pow hπ hcard n
  let _ : Fintype (𝒪[K₀] ⧸ Ideal.span {π ^ n}) := Fintype.ofFinite _
  have hr := isRoot_divisionPoly_divisionFieldGen hπ hchar hcard f K T n
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hr
  have hσ := congrArg (fun z : 𝒪[L] ↦ σ.integerRingEquiv z) hr
  have hev : ((σ.integerRingEquiv : 𝒪[L] →+* 𝒪[L])
      (Polynomial.eval₂ (algebraMap 𝒪[K₀] 𝒪[L]) (divisionFieldGen K T n)
        (divisionPoly hπ hchar hcard f n))) =
      Polynomial.eval₂ (algebraMap 𝒪[K₀] 𝒪[L]) (σ.integerRingEquiv (divisionFieldGen K T n))
        (divisionPoly hπ hchar hcard f n) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun a ↦ by
      change σ.integerRingEquiv (algebraMap 𝒪[K₀] 𝒪[L] a) = algebraMap 𝒪[K₀] 𝒪[L] a
      rw [AlgEquiv.integerRingEquiv_apply]
      exact algEquiv_smul_algebraMap_integerRing σ a
  have hσ' : (σ.integerRingEquiv : 𝒪[L] →+* 𝒪[L])
      (Polynomial.eval₂ (algebraMap 𝒪[K₀] 𝒪[L]) (divisionFieldGen K T n)
        (divisionPoly hπ hchar hcard f n)) = 0 := by
    simpa [map_zero] using hσ
  rw [hev, ← Polynomial.eval_map, divisionPoly_map_eq_prod hπ hchar hcard f K T n,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hσ'
  obtain ⟨q, _, hq⟩ := hσ'
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq
  have hq_field : (σ (divisionFieldGen K T n : L) : L) = (torsionPoint f K T n q.out : L) := by
    have hc := congrArg (fun z : 𝒪[L] ↦ (z : L)) hq
    simpa [AlgEquiv.coe_integerRingEquiv_apply] using hc
  refine ⟨q, hq_field, fun q' hq' ↦ ?_⟩
  have heq : torsionPoint f K T n q'.out = torsionPoint f K T n q.out :=
    Subtype.ext (hq'.symm.trans hq_field)
  rw [torsionPoint_eq_iff hπ f K T n, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at heq
  simpa [Quotient.out_eq] using heq

private lemma pos_of_natCard_residueField_eq {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    (hcard : Nat.card 𝓀[K₀] = p ^ r) : 0 < r := by
  have _ : Finite 𝓀[K₀] := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact (pow_pos (Fact.out : p.Prime).pos r).ne')
  let _ : Fintype 𝓀[K₀] := Fintype.ofFinite _
  have h1 : 1 < p ^ r := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at h1

private lemma smul_torsionPoint_of_smul_divisionFieldGen {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)]
    [Module.Finite K (divisionField K T n)] [IsScalarTower 𝒪[K₀] K (divisionField K T n)]
    (σ : divisionField K T n ≃ₐ[K] divisionField K T n) {a b : 𝒪[K₀]}
    (hgen : σ • divisionFieldGen K T n = torsionPoint f K T n b) :
    σ • torsionPoint f K T n a = torsionPoint f K T n (a * b) := by
  change σ • evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
    (divisionFieldGen_mem_maximalIdeal K T n) (f.intertwineHom f a).toPowerSeries = _
  rw [evalAtHom_smul_algEquiv σ (divisionFieldGen_mem_maximalIdeal K T n),
    evalAtHom_congr _ (torsionPoint_mem_maximalIdeal f K T n b) hgen,
    evalAtHom_intertwineHom_torsionPoint]

private noncomputable def lubinTateCharAuxOf {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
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
    [ValuativeExtension K₀ (divisionField K T n)] :
    (divisionField K T n ≃ₐ[K] divisionField K T n) →* (𝒪[K₀] ⧸ Ideal.span {π ^ n}) where
  toFun σ := (existsUnique_torsionPoint_algEquiv hπ hchar hcard f K T n σ).choose
  map_one' := by
    let L := divisionField K T n
    have hu := existsUnique_torsionPoint_algEquiv hπ hchar hcard f K T n 1
    refine (hu.unique hu.choose_spec.1 ?_).trans rfl
    rw [AlgEquiv.one_apply]
    refine congrArg (fun z : 𝒪[L] ↦ (z : L)) ?_
    rw [← torsionPoint_one f K T n, torsionPoint_eq_iff hπ f K T n,
      ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
    rfl
  map_mul' σ₁ σ₂ := by
    let L := divisionField K T n
    have _ : Module.Finite K L := finite_divisionField K T n
    have _ : IsScalarTower 𝒪[K₀] K L :=
      IsScalarTower.of_algebraMap_eq fun a ↦ by
        rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L, IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ K,
          IsScalarTower.algebraMap_apply K₀ K L]
    have h₁ := existsUnique_torsionPoint_algEquiv hπ hchar hcard f K T n σ₁
    have h₂ := existsUnique_torsionPoint_algEquiv hπ hchar hcard f K T n σ₂
    have h₁₂ := existsUnique_torsionPoint_algEquiv hπ hchar hcard f K T n (σ₁ * σ₂)
    refine h₁₂.unique h₁₂.choose_spec.1 ?_
    have h₁_int : σ₁ • divisionFieldGen K T n = torsionPoint f K T n h₁.choose.out :=
      Subtype.ext (by simpa [AlgEquiv.coe_smul_integerRing] using h₁.choose_spec.1)
    have h₂_int : σ₂ • divisionFieldGen K T n = torsionPoint f K T n h₂.choose.out :=
      Subtype.ext (by simpa [AlgEquiv.coe_smul_integerRing] using h₂.choose_spec.1)
    have hprod : (σ₁ * σ₂) • divisionFieldGen K T n =
        torsionPoint f K T n (h₁.choose * h₂.choose).out := by
      rw [mul_smul, h₂_int, smul_torsionPoint_of_smul_divisionFieldGen f K T n σ₁ h₁_int]
      refine (torsionPoint_eq_iff hπ f K T n _ _).2 ?_
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul, Ideal.Quotient.mk_out,
        Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, mul_comm]
    have hprod_f := congrArg (fun z : 𝒪[L] ↦ (z : L)) hprod
    simpa [AlgEquiv.coe_smul_integerRing] using hprod_f

private noncomputable def lubinTateCharAux {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) :
    (divisionField K T n ≃ₐ[K] divisionField K T n) →* (𝒪[K₀] ⧸ Ideal.span {π ^ n}) :=
  let L := divisionField K T n
  have _ : Module.Finite K L := finite_divisionField K T n
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω L
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω L
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω L
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω L
  have _ : ValuativeExtension K₀ L := ValuativeExtension.trans K₀ K L
  lubinTateCharAuxOf hπ hchar hcard f K T n

/-- The Lubin--Tate Galois character `(divisionField K T n ≃ₐ[K] divisionField K T n) →*
(𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ`, characterized by
`σ (divisionFieldGen K T n : divisionField K T n) = (torsionPoint f K T n ... : L)`. -/
noncomputable def lubinTateCharHom {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) :
    (divisionField K T n ≃ₐ[K] divisionField K T n) →* (𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ :=
  (lubinTateCharAux hπ hchar hcard f K T n).toHomUnits

private lemma hasSum_coe_evalAtHom_divisionFieldGen {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] (g : PowerSeries 𝒪[K₀]) :
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k g • (T.gen n : Ω) ^ k)
      ((evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n)
        (divisionFieldGen_mem_maximalIdeal K T n) g : 𝒪[divisionField K T n]) : Ω) := by
  let L := divisionField K T n
  have _ : Module.Finite K L := finite_divisionField K T n
  have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L
  have _ : IsScalarTower K₀ L Ω := isScalarTower_K0_divisionField_Omega K T n
  have _ : IsScalarTower 𝒪[K₀] L Ω :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ Ω,
        IsScalarTower.algebraMap_apply K₀ L Ω, ← IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L]
  have _ : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := K₀) L
  have hcont : Continuous (algebraMap L Ω) :=
    TauCeti.continuous_algebraMap_of_valuativeExtension L Ω
  have hs := (hasSum_evalAtHom (R := 𝒪[K₀]) (L := L)
    (divisionFieldGen_mem_maximalIdeal K T n) g).map (algebraMap L Ω).toAddMonoidHom hcont
  change HasSum
    (fun k : ℕ ↦ algebraMap L Ω (PowerSeries.coeff k g • (divisionFieldGen K T n : L) ^ k))
    (algebraMap L Ω (evalAtHom (R := 𝒪[K₀]) (L := L)
      (divisionFieldGen_mem_maximalIdeal K T n) g : 𝒪[L])) at hs
  have heq :
      (fun k : ℕ ↦ algebraMap L Ω (PowerSeries.coeff k g • (divisionFieldGen K T n : L) ^ k)) =
      fun k : ℕ ↦ PowerSeries.coeff k g • (T.gen n : Ω) ^ k := by
    ext k
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply 𝒪[K₀] L Ω]
    congr 2
  rw [heq] at hs
  exact hs

private lemma lubinTateCharAux_hasSum_inst {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    (σ : divisionField K T n ≃ₐ[K] divisionField K T n) :
    HasSum
      (fun k : ℕ ↦ PowerSeries.coeff k
        (f.intertwineHom f (lubinTateCharAux hπ hchar hcard f K T n σ).out).toPowerSeries •
          (T.gen n : Ω) ^ k)
      ((σ ⟨(T.gen n : Ω), IntermediateField.mem_adjoin_simple_self K (T.gen n : Ω)⟩ :
        divisionField K T n) : Ω) := by
  let L := divisionField K T n
  have _ : Module.Finite K L := finite_divisionField K T n
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω L
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω L
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω L
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω L
  have _ : ValuativeExtension K₀ L := ValuativeExtension.trans K₀ K L
  have hu := existsUnique_torsionPoint_algEquiv hπ hchar hcard f K T n σ
  have hsp : (σ (divisionFieldGen K T n : L) : L) =
      (torsionPoint f K T n (lubinTateCharAux hπ hchar hcard f K T n σ).out : L) :=
    hu.choose_spec.1
  have hhs := hasSum_coe_evalAtHom_divisionFieldGen K T n
    (f.intertwineHom f (lubinTateCharAux hπ hchar hcard f K T n σ).out).toPowerSeries
  change HasSum _ ((torsionPoint f K T n
    (lubinTateCharAux hπ hchar hcard f K T n σ).out : 𝒪[L]) : Ω) at hhs
  have hspΩ : ((torsionPoint f K T n
      (lubinTateCharAux hπ hchar hcard f K T n σ).out : 𝒪[L]) : Ω) =
      ((σ ⟨(T.gen n : Ω), IntermediateField.mem_adjoin_simple_self K (T.gen n : Ω)⟩ : L) : Ω) :=
    (congrArg (fun z : L ↦ (z : Ω)) hsp).symm
  rwa [hspΩ] at hhs

/-- Defining property of `lubinTateCharHom`: `σ` maps the division field generator
`divisionFieldGen K T n` to `torsionPoint f K T n (lubinTateCharHom ... σ).out`. -/
theorem lubinTateCharHom_spec {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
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
    (σ : divisionField K T n ≃ₐ[K] divisionField K T n) :
    (σ (divisionFieldGen K T n : divisionField K T n) : divisionField K T n) =
      (torsionPoint f K T n
        ((lubinTateCharHom hπ hchar hcard f K T n σ : 𝒪[K₀] ⧸ Ideal.span {π ^ n}).out) :
        divisionField K T n) := by
  let L := divisionField K T n
  have hs₁ := lubinTateCharAux_hasSum_inst hπ hchar hcard f K T n σ
  have hs₂ := hasSum_coe_evalAtHom_divisionFieldGen K T n
    (f.intertwineHom f (lubinTateCharAux hπ hchar hcard f K T n σ).out).toPowerSeries
  apply FaithfulSMul.algebraMap_injective L Ω
  have hcoe : ((lubinTateCharHom hπ hchar hcard f K T n σ : 𝒪[K₀] ⧸ Ideal.span {π ^ n})) =
      lubinTateCharAux hπ hchar hcard f K T n σ := rfl
  rw [hcoe]
  exact hs₁.unique hs₂

/-- Action of `σ : divisionField K T n ≃ₐ[K] divisionField K T n` on any torsion point
`torsionPoint f K T n c` in terms of `lubinTateCharHom`. -/
theorem lubinTateCharHom_smul_torsionPoint {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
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
    (σ : divisionField K T n ≃ₐ[K] divisionField K T n) (c : 𝒪[K₀]) :
    (σ (torsionPoint f K T n c : divisionField K T n) : divisionField K T n) =
      (torsionPoint f K T n
        (c * (lubinTateCharHom hπ hchar hcard f K T n σ : 𝒪[K₀] ⧸ Ideal.span {π ^ n}).out) :
        divisionField K T n) := by
  let L := divisionField K T n
  have _ : Module.Finite K L := finite_divisionField K T n
  have _ : IsScalarTower 𝒪[K₀] K L :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L, IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ K,
        IsScalarTower.algebraMap_apply K₀ K L]
  have hsp : σ • divisionFieldGen K T n =
      torsionPoint f K T n
        ((lubinTateCharHom hπ hchar hcard f K T n σ : 𝒪[K₀] ⧸ Ideal.span {π ^ n}).out) :=
    Subtype.ext (by simpa [AlgEquiv.coe_smul_integerRing] using
      lubinTateCharHom_spec hπ hchar hcard f K T n σ)
  have hsmul : σ • torsionPoint f K T n c = torsionPoint f K T n
      (c * (lubinTateCharHom hπ hchar hcard f K T n σ : 𝒪[K₀] ⧸ Ideal.span {π ^ n}).out) :=
    smul_torsionPoint_of_smul_divisionFieldGen f K T n σ hsp
  have hc := congrArg (fun z : 𝒪[L] ↦ (z : L)) hsmul
  simpa [AlgEquiv.coe_smul_integerRing] using hc

/-- The Lubin--Tate Galois character homomorphism `lubinTateCharHom` is injective. -/
theorem lubinTateCharHom_injective {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ) :
    Function.Injective (lubinTateCharHom hπ hchar hcard f K T n) := by
  refine withDivisionField K T n fun [ValuativeRel (divisionField K T n)]
    [TopologicalSpace (divisionField K T n)] _ _ _ ↦ ?_
  rw [injective_iff_map_eq_one]
  intro σ hσ
  let L := divisionField K T n
  have _ : Module.Finite K L := finite_divisionField K T n
  have hsp := lubinTateCharHom_spec hπ hchar hcard f K T n σ
  have h1 : (lubinTateCharHom hπ hchar hcard f K T n σ : 𝒪[K₀] ⧸ Ideal.span {π ^ n}) = 1 :=
    congrArg Units.val hσ
  rw [h1] at hsp
  have hmk : (1 : 𝒪[K₀] ⧸ Ideal.span {π ^ n}).out - 1 ∈ Ideal.span {π ^ n} :=
    Ideal.Quotient.eq.1 (by rw [Ideal.Quotient.mk_out]; rfl)
  rw [(torsionPoint_eq_iff hπ f K T n _ _).2 (Ideal.mem_span_singleton.1 hmk),
    torsionPoint_one] at hsp
  let E : IntermediateField K L :=
    { carrier := { z : L | σ z = z }
      mul_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [map_mul, hx, hy]
      one_mem' := map_one σ
      add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [map_add, hx, hy]
      zero_mem' := map_zero σ
      algebraMap_mem' := fun c ↦ AlgEquiv.commutes σ c
      inv_mem' := fun {x} hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; rw [map_inv₀, hx] }
  let E' : IntermediateField K Ω := E.map L.val
  have hle : divisionField K T n ≤ E' := by
    refine IntermediateField.adjoin_simple_le_iff.2 ?_
    refine ⟨(divisionFieldGen K T n : L), hsp, ?_⟩
    exact coe_coe_divisionFieldGen K T n
  exact AlgEquiv.ext fun z ↦ by
    obtain ⟨y, hy, hyz⟩ := hle (SetLike.coe_mem z)
    have hy' : y = z := Subtype.ext hyz
    subst hy'
    exact hy

/-- When `K / K₀` is unramified, the Lubin--Tate Galois character is an isomorphism
`(divisionField K T n ≃ₐ[K] divisionField K T n) ≃* (𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ`. -/
@[expose] noncomputable def lubinTateChar {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ) :
    (divisionField K T n ≃ₐ[K] divisionField K T n) ≃* (𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ :=
  MulEquiv.ofBijective (lubinTateCharHom hπ hchar hcard f K T n) (by
    refine withDivisionField K T n fun [ValuativeRel (divisionField K T n)]
      [TopologicalSpace (divisionField K T n)] _ _ _ ↦ ?_
    let L := divisionField K T n
    have _ : Module.Finite K L := finite_divisionField K T n
    have _ : IsGalois K L := isGalois_divisionField hπ hchar hcard f K T n
    have hgal : Nat.card (L ≃ₐ[K] L) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
    have _ : Finite (𝒪[K₀] ⧸ Ideal.span {π ^ n}) := finite_quotient_span_pow hπ hcard n
    have _ : Finite (𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ :=
      Finite.of_injective _ Units.val_injective
    let _ : Fintype (𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ := Fintype.ofFinite _
    have hcard_eq : Nat.card (L ≃ₐ[K] L) = Nat.card (𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ := by
      cases n with
      | zero =>
        have hsub : Subsingleton (𝒪[K₀] ⧸ Ideal.span {π ^ 0}) := by
          rw [pow_zero, Ideal.span_singleton_one]
          infer_instance
        have hsubU : Subsingleton (𝒪[K₀] ⧸ Ideal.span {π ^ 0})ˣ :=
          ⟨fun a b ↦ Units.ext (Subsingleton.elim _ _)⟩
        rw [hgal, finrank_divisionField_zero, Nat.card_unique]
      | succ m =>
        have hr : 0 < r := pos_of_natCard_residueField_eq hcard
        have hdeg := congrArg Polynomial.natDegree
          (primitiveDivisionPoly_succ_map_eq_prod hπ hchar hcard f K T m)
        rw [(isDistinguishedAt_primitiveDivisionPoly hπ hchar hcard f (m + 1)).monic.natDegree_map,
          natDegree_primitiveDivisionPoly_succ,
          Polynomial.natDegree_prod_of_monic _ _ (fun u _ ↦ Polynomial.monic_X_sub_C _)] at hdeg
        rw [Finset.sum_congr rfl (fun u _ ↦ Polynomial.natDegree_X_sub_C _),
          Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
          Fintype.card_eq_nat_card] at hdeg
        rw [hgal, finrank_divisionField_succ hπ hr hchar hcard f K T m, hdeg]
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨lubinTateCharHom_injective hπ hchar hcard f K T n, ?_⟩
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard_eq])

/-- Coercing `lubinTateChar` to a function coincides with `lubinTateCharHom`. -/
theorem lubinTateChar_apply {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    (σ : divisionField K T n ≃ₐ[K] divisionField K T n) :
    lubinTateChar hπ hchar hcard f K T n σ = lubinTateCharHom hπ hchar hcard f K T n σ := rfl

/-- Action of `σ : divisionField K T n ≃ₐ[K] divisionField K T n` on `divisionFieldGen K T n`
in terms of `lubinTateChar`. -/
theorem lubinTateChar_smul_divisionFieldGen {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)]
    (σ : divisionField K T n ≃ₐ[K] divisionField K T n) :
    (σ (divisionFieldGen K T n : divisionField K T n) : divisionField K T n) =
      (torsionPoint f K T n
        ((lubinTateChar hπ hchar hcard f K T n σ : 𝒪[K₀] ⧸ Ideal.span {π ^ n}).out) :
        divisionField K T n) :=
  lubinTateCharHom_spec hπ hchar hcard f K T n σ

/-- Action of `σ : divisionField K T n ≃ₐ[K] divisionField K T n` on `torsionPoint f K T n c`
in terms of `lubinTateChar`. -/
theorem lubinTateChar_smul_torsionPoint {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)]
    (σ : divisionField K T n ≃ₐ[K] divisionField K T n) (c : 𝒪[K₀]) :
    (σ (torsionPoint f K T n c : divisionField K T n) : divisionField K T n) =
      (torsionPoint f K T n
        (c * (lubinTateChar hπ hchar hcard f K T n σ : 𝒪[K₀] ⧸ Ideal.span {π ^ n}).out) :
        divisionField K T n) :=
  lubinTateCharHom_smul_torsionPoint hπ hchar hcard f K T n σ c

/-- Norm formula at level `1`: the norm from `𝒪[divisionField K T 1]` to `𝒪[K]` of `g(v_1)`
equals the product of `g([u]_f(v_1))` over `u ∈ (𝒪[K₀] ⧸ Ideal.span {π})ˣ`. -/
theorem norm_evalAt_one_eq_prod_torsion {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω)
    [ValuativeRel (divisionField K T 1)] [TopologicalSpace (divisionField K T 1)]
    [IsNonarchimedeanLocalField (divisionField K T 1)]
    [ValuativeExtension K (divisionField K T 1)]
    [ValuativeExtension K₀ (divisionField K T 1)]
    [Fintype (𝒪[K₀] ⧸ Ideal.span {π})ˣ] (g : PowerSeries 𝒪[K]) :
    algebraMap 𝒪[K] 𝒪[divisionField K T 1]
        (Algebra.norm 𝒪[K]
          (evalAtHom (R := 𝒪[K]) (L := divisionField K T 1)
            (divisionFieldGen_mem_maximalIdeal K T 1) g)) =
      ∏ u : (𝒪[K₀] ⧸ Ideal.span {π})ˣ,
        evalAtHom (R := 𝒪[K]) (L := divisionField K T 1)
          (torsionPoint_mem_maximalIdeal f K T 1 (u : 𝒪[K₀] ⧸ Ideal.span {π}).out) g := by
  let L₁ := divisionField K T 1
  have _ : Module.Finite K L₁ := finite_divisionField K T 1
  have _ : IsGalois K L₁ := isGalois_divisionField hπ hchar hcard f K T 1
  rw [TauCeti.algebraMap_norm_integerRing_eq_prod_automorphisms]
  let qeq : (𝒪[K₀] ⧸ Ideal.span {π ^ 1})ˣ ≃ (𝒪[K₀] ⧸ Ideal.span {π})ˣ :=
    (Units.mapEquiv (Ideal.quotEquivOfEq (by rw [pow_one])).toMulEquiv).toEquiv
  let e := (lubinTateChar hπ hchar hcard f K T 1).toEquiv.trans qeq
  refine Finset.prod_bij (fun σ _ ↦ e σ) (fun σ _ ↦ Finset.mem_univ _)
    (fun σ₁ _ σ₂ _ h ↦ e.injective h)
    (fun u _ ↦ ⟨e.symm u, Finset.mem_univ _, e.apply_symm_apply u⟩)
    fun σ _ ↦ ?_
  have _ : IsScalarTower 𝒪[K] K L₁ :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      IsScalarTower.algebraMap_apply 𝒪[K] K L₁ a
  rw [evalAtHom_smul_algEquiv σ (divisionFieldGen_mem_maximalIdeal K T 1)]
  refine evalAtHom_congr _ (torsionPoint_mem_maximalIdeal f K T 1 _) ?_ g
  apply Subtype.ext
  rw [AlgEquiv.coe_smul_integerRing]
  rw [lubinTateChar_smul_divisionFieldGen hπ hchar hcard f K T 1 σ]
  exact congrArg (fun z : 𝒪[L₁] ↦ (z : L₁)) (by
    rw [torsionPoint_eq_iff hπ f K T 1, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    have hsp : Ideal.span {π ^ 1} = Ideal.span {π} := by rw [pow_one]
    have he : (e σ : 𝒪[K₀] ⧸ Ideal.span {π}) =
        Ideal.quotEquivOfEq hsp
          (lubinTateChar hπ hchar hcard f K T 1 σ : 𝒪[K₀] ⧸ Ideal.span {π ^ 1}) := rfl
    have hq : Ideal.quotEquivOfEq hsp
        (Ideal.Quotient.mk (Ideal.span {π ^ 1})
          (Quotient.out (lubinTateChar hπ hchar hcard f K T 1 σ : 𝒪[K₀] ⧸ Ideal.span {π ^ 1}))) =
        Ideal.quotEquivOfEq hsp
          (Ideal.Quotient.mk (Ideal.span {π ^ 1})
            (Quotient.out (e σ : 𝒪[K₀] ⧸ Ideal.span {π}))) := by
      rw [Ideal.Quotient.mk_out, Ideal.quotEquivOfEq_mk, Ideal.Quotient.mk_out, he]
    exact (Ideal.quotEquivOfEq hsp).injective hq)

/-- Norm formula along the tower step `K_{n+2} / K_{n+1}`: the norm of `g(v_{n+2})` equals the
product of `g([1 + π ^ (n + 1) * b]_f(v_{n+2}))` over `b ∈ 𝒪[K₀] ⧸ Ideal.span {π}`. -/
theorem norm_evalAt_succ_eq_prod_torsion {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T (n + 1))] [TopologicalSpace (divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField (divisionField K T (n + 1))]
    [ValuativeExtension K (divisionField K T (n + 1))]
    [ValuativeExtension K₀ (divisionField K T (n + 1))]
    [ValuativeRel (divisionField K T (n + 2))] [TopologicalSpace (divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField (divisionField K T (n + 2))]
    [ValuativeExtension K (divisionField K T (n + 2))]
    [ValuativeExtension K₀ (divisionField K T (n + 2))]
    [Algebra (divisionField K T (n + 1)) (divisionField K T (n + 2))]
    [IsScalarTower K (divisionField K T (n + 1)) (divisionField K T (n + 2))]
    [IsScalarTower (divisionField K T (n + 1)) (divisionField K T (n + 2)) Ω]
    [ValuativeExtension (divisionField K T (n + 1)) (divisionField K T (n + 2))]
    [Fintype (𝒪[K₀] ⧸ Ideal.span {π})] (g : PowerSeries 𝒪[K]) :
    algebraMap 𝒪[divisionField K T (n + 1)] 𝒪[divisionField K T (n + 2)]
        (Algebra.norm 𝒪[divisionField K T (n + 1)]
          (evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 2))
            (divisionFieldGen_mem_maximalIdeal K T (n + 2)) g)) =
      ∏ b : 𝒪[K₀] ⧸ Ideal.span {π},
        evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 2))
          (torsionPoint_mem_maximalIdeal f K T (n + 2) (1 + π ^ (n + 1) * b.out)) g := by
  let L₁ := divisionField K T (n + 1)
  let L₂ := divisionField K T (n + 2)
  have hr : 0 < r := pos_of_natCard_residueField_eq hcard
  have _ : Module.Finite K L₁ := finite_divisionField K T (n + 1)
  have _ : Module.Finite K L₂ := finite_divisionField K T (n + 2)
  have _ : Module.Finite L₁ L₂ := Module.Finite.of_restrictScalars_finite K L₁ L₂
  have _ : IsGalois K L₂ := isGalois_divisionField hπ hchar hcard f K T (n + 2)
  have _ : IsGalois L₁ L₂ := IsGalois.tower_top_of_isGalois K L₁ L₂
  have _ : IsScalarTower K₀ L₁ Ω := isScalarTower_K0_divisionField_Omega K T (n + 1)
  have _ : IsScalarTower K₀ L₂ Ω := isScalarTower_K0_divisionField_Omega K T (n + 2)
  have _ : IsScalarTower 𝒪[K] K L₂ :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      IsScalarTower.algebraMap_apply 𝒪[K] K L₂ a
  have _ : IsScalarTower 𝒪[K] L₁ L₂ :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K] K L₁, IsScalarTower.algebraMap_apply 𝒪[K] K L₂,
        ← IsScalarTower.algebraMap_apply K L₁ L₂]
  have hgen1 : ((algebraMap 𝒪[L₁] 𝒪[L₂] (divisionFieldGen K T (n + 1)) : 𝒪[L₂]) : L₂) =
      ((torsionPoint f K T (n + 2) π : 𝒪[L₂]) : L₂) := by
    have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L₁
    have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L₂
    have _ : Algebra.IsAlgebraic L₁ Ω := Algebra.IsAlgebraic.tower_top (K := K₀) L₁
    have _ : Algebra.IsAlgebraic L₂ Ω := Algebra.IsAlgebraic.tower_top (K := K₀) L₂
    apply FaithfulSMul.algebraMap_injective L₂ Ω
    have hcoe := coe_torsionPoint_succ_pi_mul f K T (n + 1) 1
    rw [mul_one, torsionPoint_one] at hcoe
    change algebraMap L₂ Ω
        (algebraMap 𝒪[L₂] L₂ (algebraMap 𝒪[L₁] 𝒪[L₂] (divisionFieldGen K T (n + 1)))) =
      ((torsionPoint f K T (n + 2) π : 𝒪[L₂]) : Ω)
    rw [← IsScalarTower.algebraMap_apply 𝒪[L₁] 𝒪[L₂] L₂,
      IsScalarTower.algebraMap_apply 𝒪[L₁] L₁ L₂,
      ← IsScalarTower.algebraMap_apply L₁ L₂ Ω]
    exact hcoe.symm
  have hgen1_int : algebraMap 𝒪[L₁] 𝒪[L₂] (divisionFieldGen K T (n + 1)) =
      torsionPoint f K T (n + 2) π := Subtype.ext hgen1
  have hχ : ∀ τ : L₂ ≃ₐ[L₁] L₂,
      ∃ b : 𝒪[K₀] ⧸ Ideal.span {π},
        ((lubinTateChar hπ hchar hcard f K T (n + 2) (τ.restrictScalars K) :
          𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out) - (1 + π ^ (n + 1) * b.out) ∈
          Ideal.span {π ^ (n + 2)} := by
    intro τ
    let σ : L₂ ≃ₐ[K] L₂ := τ.restrictScalars K
    have hfix : (σ (torsionPoint f K T (n + 2) π : L₂) : L₂) =
        (torsionPoint f K T (n + 2) π : L₂) := by
      have hc' : (σ ((algebraMap 𝒪[L₁] 𝒪[L₂] (divisionFieldGen K T (n + 1)) : 𝒪[L₂]) : L₂)) =
          ((algebraMap 𝒪[L₁] 𝒪[L₂] (divisionFieldGen K T (n + 1)) : 𝒪[L₂]) : L₂) := by
        simp [σ]
      simpa [hgen1_int] using hc'
    rw [lubinTateChar_smul_torsionPoint hπ hchar hcard f K T (n + 2) σ π] at hfix
    have hfix' : torsionPoint f K T (n + 2)
        (π * (lubinTateChar hπ hchar hcard f K T (n + 2) σ :
          𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out) =
        torsionPoint f K T (n + 2) π := Subtype.ext hfix
    rw [torsionPoint_eq_iff hπ f K T (n + 2)] at hfix'
    rw [show π * (lubinTateChar hπ hchar hcard f K T (n + 2) σ :
          𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out - π =
        π * ((lubinTateChar hπ hchar hcard f K T (n + 2) σ :
          𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out - 1) by ring] at hfix'
    have hfix'' : π * π ^ (n + 1) ∣ π * ((lubinTateChar hπ hchar hcard f K T (n + 2) σ :
          𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out - 1) := by
      simpa [pow_succ'] using hfix'
    obtain ⟨d, hd⟩ := hfix''
    have hd' : (lubinTateChar hπ hchar hcard f K T (n + 2) σ :
        𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out - 1 = π ^ (n + 1) * d :=
      mul_left_cancel₀ hπ.ne_zero (by linear_combination hd)
    let b := Ideal.Quotient.mk (Ideal.span {π}) d
    refine ⟨b, Ideal.mem_span_singleton.2 ?_⟩
    have hb : b.out - d ∈ Ideal.span {π} := Ideal.Quotient.eq.1 (by rw [Ideal.Quotient.mk_out])
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton.1 hb
    refine ⟨-e, ?_⟩
    linear_combination hd' - π ^ (n + 1) * he
  let φ : (L₂ ≃ₐ[L₁] L₂) → (𝒪[K₀] ⧸ Ideal.span {π}) := fun τ ↦ (hχ τ).choose
  have hφ_inj : Function.Injective φ := by
    intro τ₁ τ₂ heq
    have h1 := (hχ τ₁).choose_spec
    have h2 := (hχ τ₂).choose_spec
    change ((lubinTateChar hπ hchar hcard f K T (n + 2) (τ₁.restrictScalars K) :
        𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out) - (1 + π ^ (n + 1) * (φ τ₁).out) ∈
        Ideal.span {π ^ (n + 2)} at h1
    rw [heq] at h1
    have hdiff : ((lubinTateChar hπ hchar hcard f K T (n + 2) (τ₁.restrictScalars K) :
          𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out) -
        ((lubinTateChar hπ hchar hcard f K T (n + 2) (τ₂.restrictScalars K) :
          𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out) ∈ Ideal.span {π ^ (n + 2)} := by
      convert (Ideal.span {π ^ (n + 2)}).sub_mem h1 h2 using 1
      ring
    rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] at hdiff
    have heq' : τ₁.restrictScalars K = τ₂.restrictScalars K :=
      (lubinTateChar hπ hchar hcard f K T (n + 2)).injective (Units.ext hdiff)
    exact AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun heq' x
  have hcard_gal : Fintype.card (L₂ ≃ₐ[L₁] L₂) = Fintype.card (𝒪[K₀] ⧸ Ideal.span {π}) := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank L₁ L₂]
    have hmul := Module.finrank_mul_finrank K L₁ L₂
    rw [finrank_divisionField_succ hπ hr hchar hcard f K T n,
      finrank_divisionField_succ hπ hr hchar hcard f K T (n + 1), pow_succ'] at hmul
    have hne : (p ^ r) ^ n * (p ^ r - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
        (Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hr.ne')).ne'
    have hfin : Module.finrank L₁ L₂ = p ^ r := mul_left_cancel₀ hne (by linear_combination hmul)
    have hnat : Nat.card (𝒪[K₀] ⧸ Ideal.span {π}) = p ^ r := by
      simpa using natCard_quotient_span_pow hπ hcard 1
    rw [hfin, hnat]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, hcard_gal⟩
  rw [TauCeti.algebraMap_norm_integerRing_eq_prod_automorphisms]
  refine Finset.prod_bij (fun τ _ ↦ φ τ) (fun τ _ ↦ Finset.mem_univ _)
    (fun τ₁ _ τ₂ _ h ↦ hφ_inj h) (fun b _ ↦ by
      obtain ⟨τ, rfl⟩ := hφ_bij.2 b
      exact ⟨τ, Finset.mem_univ _, rfl⟩) fun τ _ ↦ ?_
  have hsmul : τ • evalAtHom (R := 𝒪[K]) (L := L₂)
      (divisionFieldGen_mem_maximalIdeal K T (n + 2)) g =
      evalAtHom (R := 𝒪[K]) (L := L₂)
        (smul_mem_maximalIdeal_of_mem τ (divisionFieldGen_mem_maximalIdeal K T (n + 2))) g :=
    evalAtHom_smul_algEquiv τ (divisionFieldGen_mem_maximalIdeal K T (n + 2)) g
  rw [hsmul]
  refine evalAtHom_congr _ (torsionPoint_mem_maximalIdeal f K T (n + 2) _) ?_ g
  apply Subtype.ext
  rw [AlgEquiv.coe_smul_integerRing]
  change (τ.restrictScalars K (divisionFieldGen K T (n + 2) : L₂) : L₂) =
    (torsionPoint f K T (n + 2) (1 + π ^ (n + 1) * (φ τ).out) : L₂)
  rw [lubinTateChar_smul_divisionFieldGen hπ hchar hcard f K T (n + 2) (τ.restrictScalars K)]
  exact congrArg (fun z : 𝒪[L₂] ↦ (z : L₂))
    ((torsionPoint_eq_iff hπ f K T (n + 2) _ _).2 (Ideal.mem_span_singleton.1 (hχ τ).choose_spec))

end GaloisNorm

end PaperLib.LubinTate
