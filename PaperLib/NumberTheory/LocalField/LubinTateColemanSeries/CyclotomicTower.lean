module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.DivisionTower
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Padics.LocalField

import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Existence of Lubin--Tate Towers and Cyclotomic Tower Realization

Over a nonarchimedean local field `K₀` with uniformizer `π : 𝒪[K₀]` and residue cardinality
`p ^ r`, this module establishes under standard Lean axioms the existence of Lubin--Tate
division towers in any algebraically closed algebraic valued extension `Ω / K₀` (and concretely
in `AlgebraicClosure K₀`) via Weierstrass preparation over intermediate finite local fields,
together with the cyclotomic realization over `ℚ_[p]` for `FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p`.

## Main definitions

* None; this module proves existence and cyclotomic realization theorems for
  `PaperLib.LubinTate.LubinTateTower` and `PaperLib.LubinTate.divisionField` using
  `FrobeniusSeries.cyclotomic`.

## Main results

* `PaperLib.LubinTate.exists_lubinTateTower`: existence of a Lubin--Tate division tower in any
  algebraically closed algebraic valued extension `Ω / K₀`.
* `PaperLib.LubinTate.exists_lubinTateTower_algebraicClosure`: canonical existence of a
  Lubin--Tate division tower in `AlgebraicClosure K₀`.
* `PaperLib.LubinTate.one_add_gen_succ_pow_prime`,
  `PaperLib.LubinTate.one_add_gen_pow_prime_pow`, and
  `PaperLib.LubinTate.isPrimitiveRoot_one_add_gen`: for the cyclotomic Frobenius series
  `(1 + X)^p - 1` over `ℤ_[p]`, the shifts `1 + T.gen n` form a compatible system of
  primitive `p ^ n`-th roots of unity.
* `PaperLib.LubinTate.isCyclotomicExtension_divisionField_cyclotomic` and
  `PaperLib.LubinTate.exists_cyclotomic_lubinTateTower`: each cyclotomic division field
  `divisionField ℚ_[p] T n` is a `p ^ n`-th cyclotomic extension of `ℚ_[p]`, and such a
  tower exists in `AlgebraicClosure ℚ_[p]`.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

namespace PaperLib.LubinTate

open IsLocalRing ValuativeRel
open scoped IntermediateField

section TowerExistence

private lemma valuation_sum_lt_of_lt {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    {M : ValueGroupWithZero Ω} (hM : 0 < M) (g : ℕ → Ω) :
    ∀ s : Finset ℕ, (∀ i ∈ s, valuation Ω (g i) < M) →
      valuation Ω (∑ i ∈ s, g i) < M := by
  intro s hs
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Valuation.map_zero] using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_lt : valuation Ω (g a) < M := hs a (Finset.mem_insert_self a s)
    have hs_lt : valuation Ω (∑ i ∈ s, g i) < M :=
      ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha_lt hs_lt)

private lemma valuation_lt_one_of_isRoot_distinguished {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [Algebra E Ω] [ValuativeExtension E Ω] {P : Polynomial 𝒪[E]}
    (hP : P.IsDistinguishedAt 𝓂[E]) {z : Ω}
    (hz : (P.map (algebraMap 𝒪[E] Ω)).IsRoot z) : valuation Ω z < 1 := by
  by_contra hge
  have h1 : (1 : ValueGroupWithZero Ω) ≤ valuation Ω z := le_of_not_gt hge
  have hz_pos : (0 : ValueGroupWithZero Ω) < valuation Ω z := lt_of_lt_of_le zero_lt_one h1
  have hd_pos : (0 : ValueGroupWithZero Ω) < valuation Ω (z ^ P.natDegree) := by
    rw [map_pow]
    exact pow_pos hz_pos _
  let Q : Polynomial Ω := P.map (algebraMap 𝒪[E] Ω)
  have hQ_monic : Q.Monic := hP.monic.map (algebraMap 𝒪[E] Ω)
  have hQ_deg : Q.natDegree = P.natDegree := hP.monic.natDegree_map (algebraMap 𝒪[E] Ω)
  have heval : Q.eval z = z ^ P.natDegree +
      ∑ i ∈ Finset.range P.natDegree, algebraMap 𝒪[E] Ω (P.coeff i) * z ^ i := by
    rw [Polynomial.eval_eq_sum_range, hQ_deg, Finset.sum_range_succ, add_comm]
    congr 1
    · rw [← hQ_deg, Polynomial.coeff_natDegree, hQ_monic.leadingCoeff, one_mul]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_map]
  rw [Polynomial.IsRoot.def, heval] at hz
  have hlt : ∀ i ∈ Finset.range P.natDegree,
      valuation Ω (algebraMap 𝒪[E] Ω (P.coeff i) * z ^ i) < valuation Ω (z ^ P.natDegree) := by
    intro i hi
    have hi_lt : i < P.natDegree := Finset.mem_range.1 hi
    have hc_mem : P.coeff i ∈ 𝓂[E] := hP.mem hi_lt
    have hc_valE : valuation E (P.coeff i : E) < 1 :=
      (valuation E).mem_maximalIdeal_iff.1 hc_mem
    have hc_valΩ : valuation Ω (algebraMap 𝒪[E] Ω (P.coeff i)) < 1 := by
      change valuation Ω (algebraMap E Ω (P.coeff i : E)) < 1
      exact (ValuativeExtension.valuation_algebraMap_lt_one_iff (A := E) (B := Ω) _).2 hc_valE
    rw [map_mul, map_pow, map_pow]
    have hpow : valuation Ω z ^ i ≤ valuation Ω z ^ P.natDegree :=
      pow_le_pow_right' h1 hi_lt.le
    calc valuation Ω (algebraMap 𝒪[E] Ω (P.coeff i)) * valuation Ω z ^ i
        < 1 * valuation Ω z ^ i := mul_lt_mul_of_pos_right hc_valΩ (pow_pos hz_pos i)
      _ = valuation Ω z ^ i := one_mul _
      _ ≤ valuation Ω z ^ P.natDegree := hpow
  have hsum_lt := valuation_sum_lt_of_lt hd_pos
    (fun i ↦ algebraMap 𝒪[E] Ω (P.coeff i) * z ^ i) (Finset.range P.natDegree) hlt
  have hz_eq : z ^ P.natDegree =
      -∑ i ∈ Finset.range P.natDegree, algebraMap 𝒪[E] Ω (P.coeff i) * z ^ i :=
    eq_neg_of_add_eq_zero_left hz
  have hcontr : valuation Ω (z ^ P.natDegree) < valuation Ω (z ^ P.natDegree) := by
    conv_lhs => rw [hz_eq, Valuation.map_neg]
    exact hsum_lt
  exact lt_irrefl _ hcontr

private lemma exists_gen_one {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hr : 0 < r) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω]
    [Algebra.IsAlgebraic K₀ Ω] [IsAlgClosed Ω] :
    ∃ z₁ : 𝒪[Ω], z₁ ≠ 0 ∧ valuation Ω (z₁ : Ω) < 1 ∧
      HasSum (fun k : ℕ ↦ PowerSeries.coeff k f.toPowerSeries • (z₁ : Ω) ^ k) 0 := by
  let P := primitiveDivisionPoly hπ hchar hcard f 1
  have hdist : P.IsDistinguishedAt 𝓂[K₀] :=
    isDistinguishedAt_primitiveDivisionPoly hπ hchar hcard f 1
  have heis : P.IsEisensteinAt 𝓂[K₀] := isEisensteinAt_primitiveDivisionPoly_succ hπ hchar hcard f 0
  have hdeg_eq : P.natDegree = p ^ r - 1 := by
    simpa using natDegree_primitiveDivisionPoly_succ hπ hchar hcard f 0
  have hq : 1 < p ^ r := one_lt_pow₀ (Fact.out : p.Prime).one_lt hr.ne'
  let PΩ : Polynomial Ω := P.map (algebraMap 𝒪[K₀] Ω)
  have hPΩ_deg : 0 < PΩ.natDegree := by
    rw [hdist.monic.natDegree_map]
    omega
  have hPΩ_deg_ne : PΩ.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hdist.monic.map (algebraMap 𝒪[K₀] Ω)).ne_zero]
    exact Nat.cast_ne_zero.2 hPΩ_deg.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root PΩ hPΩ_deg_ne
  have hz_lt : valuation Ω z < 1 := valuation_lt_one_of_isRoot_distinguished hdist hz
  have hz_le : valuation Ω z ≤ 1 := hz_lt.le
  let z₁ : 𝒪[Ω] := ⟨z, hz_le⟩
  have hc0 : P.coeff 0 ≠ 0 := by
    intro h0
    have hnot : P.coeff 0 ∉ 𝓂[K₀] ^ 2 := heis.notMem
    rw [h0] at hnot
    exact hnot (Ideal.zero_mem _)
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [Polynomial.IsRoot.def, hz0, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_map] at hz
    have : (algebraMap 𝒪[K₀] Ω) (P.coeff 0) = 0 := hz
    have hinj : Function.Injective (algebraMap 𝒪[K₀] Ω) :=
      (algebraMap K₀ Ω).injective.comp Subtype.coe_injective
    exact hc0 (hinj (by simpa using this))
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ hz_ne (congrArg Subtype.val h)
  let L : IntermediateField K₀ Ω := K₀⟮z⟯
  have hint : IsIntegral K₀ z := (Algebra.IsAlgebraic.isAlgebraic (R := K₀) z).isIntegral
  have _ : FiniteDimensional K₀ L := IntermediateField.adjoin.finiteDimensional hint
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K₀ Ω L
  let _ := TauCeti.finiteIntermediateFieldTopology K₀ Ω L
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K₀ Ω L
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₀ Ω L
  have _ := IntermediateField.valuativeExtension (K := K₀) (Ω := Ω) L
  have _ : IsScalarTower 𝒪[K₀] L Ω :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ Ω, IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L,
        ← IsScalarTower.algebraMap_apply K₀ L Ω]
  let zL_field : L := ⟨z, IntermediateField.mem_adjoin_simple_self K₀ z⟩
  have hzL_lt : valuation L zL_field < 1 := by
    have hv : zL_field <ᵥ (1 : L) :=
      (ValuativeExtension.vlt_iff_vlt (A := L) (B := Ω)).1
        (by simpa [zL_field] using (Valuation.vlt_iff_lt (valuation Ω)).2 hz_lt)
    exact (Valuation.vlt_iff_lt (valuation L)).1 hv
  let zL : 𝒪[L] := ⟨zL_field, hzL_lt.le⟩
  have hzL_mem : zL ∈ 𝓂[L] := (valuation L).mem_maximalIdeal_iff.2 hzL_lt
  have hwf := isWeierstrassFactorization_primitiveDivisionPoly_succ hπ hchar hcard f 0
  have hrootL : (P.map (algebraMap 𝒪[K₀] 𝒪[L])).IsRoot zL := by
    rw [Polynomial.IsRoot.def]
    have hinj : Function.Injective (algebraMap 𝒪[L] Ω) :=
      L.val.injective.comp Subtype.coe_injective
    apply hinj
    have hmap : algebraMap 𝒪[L] Ω (Polynomial.eval zL (P.map (algebraMap 𝒪[K₀] 𝒪[L]))) =
        PΩ.eval z := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_map,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow]
      congr 1
    rw [hmap, map_zero]
    exact hz
  have hev_prim : evalAtHom (R := 𝒪[K₀]) (L := L) hzL_mem (primitiveSeries f 1) = 0 :=
    (evalAtHom_eq_zero_iff_isRoot_of_isWeierstrassFactorization (L := L) hwf hzL_mem).2 hrootL
  have hf_eq : f.toPowerSeries = PowerSeries.X * primitiveSeries f 1 := by
    rw [primitiveSeries_succ, FrobeniusSeries.iterSeries_zero, PowerSeries.X_subst,
      X_mul_shiftQuot f.zero_constantCoeff]
  have hev_f : evalAtHom (R := 𝒪[K₀]) (L := L) hzL_mem f.toPowerSeries = 0 := by
    rw [hf_eq, map_mul, hev_prim, mul_zero]
  have _ : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := K₀) L
  have hcont : Continuous (algebraMap L Ω) :=
    TauCeti.continuous_algebraMap_of_valuativeExtension L Ω
  have hhs := (hasSum_evalAtHom (R := 𝒪[K₀]) (L := L) hzL_mem f.toPowerSeries).map
    (algebraMap L Ω).toAddMonoidHom hcont
  rw [hev_f, ZeroMemClass.coe_zero, map_zero] at hhs
  change HasSum (fun k : ℕ ↦ algebraMap L Ω (PowerSeries.coeff k f.toPowerSeries • (zL : L) ^ k))
    0 at hhs
  have hfun : (fun k : ℕ ↦ algebraMap L Ω (PowerSeries.coeff k f.toPowerSeries • (zL : L) ^ k)) =
      fun k : ℕ ↦ PowerSeries.coeff k f.toPowerSeries • (z₁ : Ω) ^ k := by
    ext k
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply 𝒪[K₀] L Ω]
    rfl
  rw [hfun] at hhs
  exact ⟨z₁, hz₁_ne, hz_lt, hhs⟩

private lemma exists_root_f_sub_over_base {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra K₀ Ω] [IsValuativeTopology Ω]
    [Algebra.IsAlgebraic K₀ Ω] [IsAlgClosed Ω]
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K₀ E] [Algebra E Ω] [IsScalarTower K₀ E Ω] [ValuativeExtension K₀ E]
    [ValuativeExtension E Ω] [Algebra.IsAlgebraic E Ω]
    (aE : 𝒪[E]) (haE_mem : aE ∈ 𝓂[E]) :
    ∃ b : 𝒪[Ω], valuation Ω (b : Ω) < 1 ∧
      HasSum (fun k : ℕ ↦ PowerSeries.coeff k f.toPowerSeries • (b : Ω) ^ k)
        (algebraMap E Ω (aE : E)) := by
  have _ : IsScalarTower 𝒪[K₀] 𝒪[E] Ω :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap K₀ Ω (c : K₀) = algebraMap E Ω (algebraMap K₀ E (c : K₀))
      exact IsScalarTower.algebraMap_apply K₀ E Ω (c : K₀)
  let g : PowerSeries 𝒪[E] := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[E]) - PowerSeries.C aE
  have hpi_mem_E : algebraMap 𝒪[K₀] 𝒪[E] π ∈ 𝓂[E] := by
    refine (valuation E).mem_maximalIdeal_iff.2 ?_
    change valuation E (algebraMap K₀ E (π : K₀)) < 1
    rw [ValuativeExtension.valuation_algebraMap_lt_one_iff]
    exact (valuation K₀).mem_maximalIdeal_iff.1
      ((IsLocalRing.mem_maximalIdeal π).2 (mem_nonunits_iff.2 hπ.not_isUnit))
  have hcoeff_pr : PowerSeries.coeff (p ^ r) (g.map (residue 𝒪[E])) = 1 := by
    have hpr_ne : p ^ r ≠ 0 := (pow_pos (Fact.out : p.Prime).pos r).ne'
    obtain ⟨c, hc⟩ := f.dvd_coeff_sub_X_pow (p ^ r)
    rw [map_sub, PowerSeries.coeff_X_pow] at hc
    simp only [reduceIte, sub_eq_iff_eq_add] at hc
    rw [PowerSeries.coeff_map]
    dsimp only [g]
    rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_C,
      ite_eq_right_of_eq_false _ _ (eq_false hpr_ne), sub_zero, hc]
    simp only [map_add, map_mul, map_one, (residue_eq_zero_iff _).2 hpi_mem_E, zero_mul, zero_add]
  have hcoeff_lt : ∀ i < p ^ r, PowerSeries.coeff i (g.map (residue 𝒪[E])) = 0 := by
    intro i hi
    rw [PowerSeries.coeff_map]
    dsimp only [g]
    rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_C]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [reduceIte]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, f.zero_constantCoeff, map_zero, zero_sub,
        map_neg, (residue_eq_zero_iff _).2 haE_mem, neg_zero]
    · simp only [hi0, reduceIte, sub_zero]
      obtain ⟨c, hc⟩ := f.dvd_coeff_sub_X_pow i
      rw [map_sub, PowerSeries.coeff_X_pow] at hc
      split_ifs at hc with hpr
      · exact absurd (hpr ▸ hi) (lt_irrefl _)
      · rw [sub_zero] at hc
        rw [hc, map_mul, map_mul, (residue_eq_zero_iff _).2 hpi_mem_E, zero_mul]
  have hg_ne : g.map (residue 𝒪[E]) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff (p ^ r)) h0
    rw [hcoeff_pr, map_zero] at this
    exact one_ne_zero this
  have horder : (g.map (residue 𝒪[E])).order = ((p ^ r : ℕ) : ℕ∞) :=
    PowerSeries.order_eq_nat.2 ⟨by rw [hcoeff_pr]; exact one_ne_zero, hcoeff_lt⟩
  have _ : IsAdicComplete 𝓂[E] 𝒪[E] := isAdicComplete_maximalIdeal_integerRing
  let P := g.weierstrassDistinguished hg_ne
  have hdist : P.IsDistinguishedAt 𝓂[E] := g.isDistinguishedAt_weierstrassDistinguished hg_ne
  have hwf := g.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hg_ne
  have hdeg_eq : P.natDegree = p ^ r := by
    rw [hwf.natDegree_eq_toNat_order_map, horder, ENat.toNat_natCast]
  have hdeg : 1 ≤ P.natDegree := by
    rw [hdeg_eq]
    exact Nat.one_le_pow r p (Fact.out : p.Prime).pos
  let PΩ : Polynomial Ω := P.map (algebraMap 𝒪[E] Ω)
  have hPΩ_deg : 0 < PΩ.natDegree := by
    rw [hdist.monic.natDegree_map]
    omega
  have hPΩ_deg_ne : PΩ.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hdist.monic.map (algebraMap 𝒪[E] Ω)).ne_zero]
    exact Nat.cast_ne_zero.2 hPΩ_deg.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root PΩ hPΩ_deg_ne
  have hz_lt : valuation Ω z < 1 := valuation_lt_one_of_isRoot_distinguished hdist hz
  have hz_le : valuation Ω z ≤ 1 := hz_lt.le
  let b : 𝒪[Ω] := ⟨z, hz_le⟩
  let L : IntermediateField E Ω := E⟮z⟯
  have hint_z : IsIntegral E z :=
    ((Algebra.IsAlgebraic.tower_top (K := K₀) E).isAlgebraic z).isIntegral
  have _ : FiniteDimensional E L := IntermediateField.adjoin.finiteDimensional hint_z
  let _ := TauCeti.finiteIntermediateFieldValuativeRel E Ω L
  let _ := TauCeti.finiteIntermediateFieldTopology E Ω L
  have _ := TauCeti.finiteIntermediateField_valuativeExtension E Ω L
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E Ω L
  have _ := IntermediateField.valuativeExtension (K := E) (Ω := Ω) L
  have _ : IsScalarTower 𝒪[E] L Ω :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[E] E Ω, IsScalarTower.algebraMap_apply 𝒪[E] E L,
        ← IsScalarTower.algebraMap_apply E L Ω]
  let zL_field : L := ⟨z, IntermediateField.mem_adjoin_simple_self E z⟩
  have hzL_lt : valuation L zL_field < 1 := by
    have hv : zL_field <ᵥ (1 : L) :=
      (ValuativeExtension.vlt_iff_vlt (A := L) (B := Ω)).1
        (by simpa [zL_field] using (Valuation.vlt_iff_lt (valuation Ω)).2 hz_lt)
    exact (Valuation.vlt_iff_lt (valuation L)).1 hv
  let zL : 𝒪[L] := ⟨zL_field, hzL_lt.le⟩
  have hzL_mem : zL ∈ 𝓂[L] := (valuation L).mem_maximalIdeal_iff.2 hzL_lt
  have hrootL : (P.map (algebraMap 𝒪[E] 𝒪[L])).IsRoot zL := by
    rw [Polynomial.IsRoot.def]
    have hinj : Function.Injective (algebraMap 𝒪[L] Ω) :=
      L.val.injective.comp Subtype.coe_injective
    apply hinj
    have hmap : algebraMap 𝒪[L] Ω (Polynomial.eval zL (P.map (algebraMap 𝒪[E] 𝒪[L]))) =
        PΩ.eval z := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_map,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow]
      congr 1
    rw [hmap, map_zero]
    exact hz
  have hev_g : evalAtHom (R := 𝒪[E]) (L := L) hzL_mem g = 0 :=
    (evalAtHom_eq_zero_iff_isRoot_of_isWeierstrassFactorization (K₀ := E) (L := L) hwf
      hzL_mem).2 hrootL
  have hev_f : evalAtHom (R := 𝒪[E]) (L := L) hzL_mem
      (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[E])) =
      algebraMap 𝒪[E] 𝒪[L] aE := by
    have hsub : evalAtHom (R := 𝒪[E]) (L := L) hzL_mem
        (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[E]) - PowerSeries.C aE) = 0 := hev_g
    rw [map_sub, PowerSeries.C_eq_algebraMap, AlgHom.commutes] at hsub
    exact sub_eq_zero.1 hsub
  have _ : Algebra.IsAlgebraic L Ω :=
    Algebra.IsAlgebraic.tower_top (K := E) L
  have hcont : Continuous (algebraMap L Ω) :=
    TauCeti.continuous_algebraMap_of_valuativeExtension L Ω
  have hhs := (hasSum_evalAtHom (R := 𝒪[E]) (L := L) hzL_mem
    (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[E]))).map (algebraMap L Ω).toAddMonoidHom hcont
  rw [hev_f] at hhs
  change HasSum (fun k : ℕ ↦ algebraMap L Ω
      (PowerSeries.coeff k (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[E])) • (zL : L) ^ k))
    (algebraMap L Ω ((algebraMap 𝒪[E] 𝒪[L] aE : 𝒪[L]) : L)) at hhs
  have hsum_lim : algebraMap L Ω ((algebraMap 𝒪[E] 𝒪[L] aE : 𝒪[L]) : L) =
      algebraMap E Ω (aE : E) := by
    change algebraMap L Ω (algebraMap E L (aE : E)) = algebraMap E Ω (aE : E)
    exact (IsScalarTower.algebraMap_apply E L Ω (aE : E)).symm
  have hfun : (fun k : ℕ ↦ algebraMap L Ω
        (PowerSeries.coeff k (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[E])) • (zL : L) ^ k)) =
      fun k : ℕ ↦ PowerSeries.coeff k f.toPowerSeries • (b : Ω) ^ k := by
    ext k
    rw [PowerSeries.coeff_map, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply 𝒪[E] L Ω, ← IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[E] Ω]
    rfl
  rw [hfun, hsum_lim] at hhs
  exact ⟨b, hz_lt, hhs⟩

private lemma exists_root_f_sub_of_valuation_lt_one {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω]
    [Algebra.IsAlgebraic K₀ Ω] [IsAlgClosed Ω]
    (a : 𝒪[Ω]) (ha : valuation Ω (a : Ω) < 1) :
    ∃ b : 𝒪[Ω], valuation Ω (b : Ω) < 1 ∧
      HasSum (fun k : ℕ ↦ PowerSeries.coeff k f.toPowerSeries • (b : Ω) ^ k) (a : Ω) := by
  let E : IntermediateField K₀ Ω := K₀⟮(a : Ω)⟯
  have hint_a : IsIntegral K₀ (a : Ω) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := K₀) (a : Ω)).isIntegral
  have _ : FiniteDimensional K₀ E := IntermediateField.adjoin.finiteDimensional hint_a
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K₀ Ω E
  let _ := TauCeti.finiteIntermediateFieldTopology K₀ Ω E
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K₀ Ω E
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₀ Ω E
  have _ := IntermediateField.valuativeExtension (K := K₀) (Ω := Ω) E
  have _ : Algebra.IsAlgebraic K₀ E := ⟨fun x ↦ IsAlgebraic.of_finite K₀ x⟩
  have _ : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.tower_top (K := K₀) E
  let aE_field : E := ⟨(a : Ω), IntermediateField.mem_adjoin_simple_self K₀ (a : Ω)⟩
  have haE_lt : valuation E aE_field < 1 := by
    have hv : aE_field <ᵥ (1 : E) :=
      (ValuativeExtension.vlt_iff_vlt (A := E) (B := Ω)).1
        (by simpa [aE_field] using (Valuation.vlt_iff_lt (valuation Ω)).2 ha)
    exact (Valuation.vlt_iff_lt (valuation E)).1 hv
  let aE : 𝒪[E] := ⟨aE_field, haE_lt.le⟩
  have haE_mem : aE ∈ 𝓂[E] := (valuation E).mem_maximalIdeal_iff.2 haE_lt
  obtain ⟨b, hb_lt, hb_sum⟩ := exists_root_f_sub_over_base hπ f (Ω := Ω) E aE haE_mem
  exact ⟨b, hb_lt, by simpa [aE, aE_field] using hb_sum⟩

/-- A Lubin--Tate division tower exists in any algebraically closed algebraic extension `Ω` of `K₀`
equipped with a compatible valuative topology. -/
theorem exists_lubinTateTower {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω]
    [Algebra.IsAlgebraic K₀ Ω] [IsAlgClosed Ω] :
    Nonempty (LubinTateTower f Ω) := by
  have hr : 0 < r := by
    have _ : Finite 𝓀[K₀] := Nat.finite_of_card_ne_zero (by
      rw [hcard]; exact (pow_pos (Fact.out : p.Prime).pos r).ne')
    let _ : Fintype 𝓀[K₀] := Fintype.ofFinite _
    have h1 : 1 < p ^ r := by
      rw [← hcard, Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    exact Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at h1
  obtain ⟨z₁, hz₁_ne, hz₁_lt, hz₁_sum⟩ :=
    exists_gen_one hπ hr hchar hcard f (Ω := Ω)
  let step : ℕ → { a : 𝒪[Ω] // valuation Ω (a : Ω) < 1 } →
      { a : 𝒪[Ω] // valuation Ω (a : Ω) < 1 } := fun n prev ↦
    if n = 0 then ⟨z₁, hz₁_lt⟩
    else
      let h := exists_root_f_sub_of_valuation_lt_one hπ f prev.1 prev.2
      ⟨h.choose, h.choose_spec.1⟩
  let seq : ℕ → { a : 𝒪[Ω] // valuation Ω (a : Ω) < 1 } :=
    Nat.rec ⟨0, by simp [Valuation.map_zero]⟩ step
  have hseq0 : (seq 0).1 = 0 := rfl
  have hseq1 : (seq 1).1 = z₁ := rfl
  have hseq_sum : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ PowerSeries.coeff k f.toPowerSeries • ((seq (n + 1)).1 : Ω) ^ k)
        ((seq n).1 : Ω) := by
    intro n
    cases n with
    | zero =>
      simpa [hseq0, hseq1] using hz₁_sum
    | succ m =>
      have hsucc : seq (m + 2) = step (m + 1) (seq (m + 1)) := rfl
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      rw [hsucc]
      dsimp only [step]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact (exists_root_f_sub_of_valuation_lt_one hπ f (seq (m + 1)).1
        (seq (m + 1)).2).choose_spec.2
  refine ⟨{
    gen := fun n ↦ (seq n).1
    gen_zero := hseq0
    gen_one_ne_zero := by rwa [hseq1]
    valuation_gen_lt_one := fun n ↦ (seq n).2
    isAlgebraic_gen := fun n ↦ Algebra.IsAlgebraic.isAlgebraic ((seq n).1 : Ω)
    hasSum_eval_succ := hseq_sum }⟩

/-- Canonical existence of a Lubin--Tate division tower in `AlgebraicClosure K₀`. -/
theorem exists_lubinTateTower_algebraicClosure {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) :
    let _ := TauCeti.algebraicExtensionNormedField K₀ (AlgebraicClosure K₀)
    let _ := TauCeti.algebraicExtensionValuativeRel K₀ (AlgebraicClosure K₀)
    let _ := TauCeti.algebraicExtension_valuativeExtension K₀ (AlgebraicClosure K₀)
    Nonempty (LubinTateTower f (AlgebraicClosure K₀)) := by
  intro _ _ _
  have _ := TauCeti.algebraicExtension_isValuativeTopology K₀ (AlgebraicClosure K₀)
  exact exists_lubinTateTower hπ hchar hcard f (Ω := AlgebraicClosure K₀)

end TowerExistence

section CyclotomicTower

private lemma eval_cyclotomic_toPowerSeries {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [Algebra ℚ_[p] Ω] [TopologicalSpace Ω]
    (a : Ω) :
    HasSum (fun k : ℕ ↦
        PowerSeries.coeff k (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p).toPowerSeries • a ^ k)
      ((1 + a) ^ p - 1) := by
  let Q : Polynomial 𝒪[ℚ_[p]] := (Polynomial.X + 1) ^ p - 1
  have hpoly : (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p).toPowerSeries =
      (Q : PowerSeries 𝒪[ℚ_[p]]) := by
    rw [FrobeniusSeries.cyclotomic_toPowerSeries, add_comm (1 : PowerSeries 𝒪[ℚ_[p]])]
    simp [Q]
  rw [hpoly]
  have hfin : HasSum (fun k : ℕ ↦ Q.coeff k • a ^ k) ((1 + a) ^ p - 1) := by
    have hsum : (∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k • a ^ k) = (1 + a) ^ p - 1 := by
      let QΩ : Polynomial Ω := Q.map (algebraMap 𝒪[ℚ_[p]] Ω)
      have hdeg : QΩ.natDegree = Q.natDegree := by
        apply Polynomial.natDegree_map_eq_of_injective
        exact (algebraMap ℚ_[p] Ω).injective.comp Subtype.coe_injective
      have hev := Polynomial.eval_eq_sum_range (p := QΩ) a
      rw [hdeg] at hev
      have hsum_eq : (∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k • a ^ k) = QΩ.eval a := by
        rw [hev]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Algebra.smul_def, Polynomial.coeff_map]
      rw [hsum_eq]
      dsimp only [QΩ, Q]
      simp [add_comm]
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hk_gt : Q.natDegree < k := by
      simpa [Finset.mem_range, not_lt] using hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, zero_smul]
  simpa [Polynomial.coeff_coe] using hfin

/-- For the cyclotomic Frobenius series `(1 + X)^p - 1` over `ℤ_[p]`, successive tower
generators satisfy `(1 + T.gen (n + 1)) ^ p = 1 + T.gen n`. -/
theorem one_add_gen_succ_pow_prime {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω]
    [T2Space Ω] (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) (n : ℕ) :
    (1 + (T.gen (n + 1) : Ω)) ^ p = 1 + (T.gen n : Ω) := by
  have hs₁ := T.hasSum_eval_succ n
  have hs₂ := eval_cyclotomic_toPowerSeries (p := p) (T.gen (n + 1) : Ω)
  have heq : ((1 + (T.gen (n + 1) : Ω)) ^ p - 1) = (T.gen n : Ω) := hs₂.unique hs₁
  exact sub_eq_iff_eq_add'.1 heq

/-- In any cyclotomic Lubin--Tate tower over `ℚ_[p]`, `1 + T.gen n` satisfies
`(1 + T.gen n)^(p^n) = 1`. -/
theorem one_add_gen_pow_prime_pow {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω]
    [T2Space Ω] (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) (n : ℕ) :
    (1 + (T.gen n : Ω)) ^ p ^ n = 1 := by
  induction n with
  | zero => simp [T.gen_zero]
  | succ m ih =>
    rw [pow_succ', pow_mul, one_add_gen_succ_pow_prime, ih]

/-- In any cyclotomic Lubin--Tate tower over `ℚ_[p]`, `1 + T.gen n` is a primitive `p^n`-th root
of unity. -/
theorem isPrimitiveRoot_one_add_gen {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω]
    [T2Space Ω] (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) (n : ℕ) :
    IsPrimitiveRoot (1 + (T.gen n : Ω)) (p ^ n) := by
  cases n with
  | zero =>
    simp [T.gen_zero]
  | succ m =>
    have hpow : ∀ k ≤ m, (1 + (T.gen (m + 1) : Ω)) ^ p ^ k = 1 + (T.gen (m + 1 - k) : Ω) := by
      intro k hk
      induction k with
      | zero => simp
      | succ j ih =>
        have hj : j ≤ m := Nat.le_of_succ_le hk
        rw [pow_succ, pow_mul, ih hj]
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub, one_add_gen_succ_pow_prime, Nat.succ_sub_succ]
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨one_add_gen_pow_prime_pow T (m + 1), fun l hl ↦ ?_⟩
    have hne : (1 + (T.gen (m + 1) : Ω)) ^ p ^ m ≠ 1 := by
      rw [hpow m le_rfl]
      have h1 : m + 1 - m = 1 := by omega
      rw [h1]
      intro hadd
      have hz : (T.gen 1 : Ω) = 0 := by linear_combination hadd
      exact T.gen_one_ne_zero (Subtype.ext hz)
    by_contra hndvd
    have hg := Nat.gcd_dvd_right l (p ^ (m + 1))
    have hlt_exp : Nat.gcd l (p ^ (m + 1)) ∣ p ^ m := by
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Fact.out).1 hg
      rcases eq_or_lt_of_le hk_le with rfl | hk_lt
      · exact (hndvd (hk_eq ▸ Nat.gcd_dvd_left l (p ^ (m + 1)))).elim
      · rw [hk_eq]
        exact pow_dvd_pow p (Nat.lt_succ_iff.1 hk_lt)
    have hpow_gcd : (1 + (T.gen (m + 1) : Ω)) ^ Nat.gcd l (p ^ (m + 1)) = 1 :=
      pow_gcd_eq_one.2 ⟨hl, one_add_gen_pow_prime_pow T (m + 1)⟩
    obtain ⟨d, hd⟩ := hlt_exp
    have hcontr : (1 + (T.gen (m + 1) : Ω)) ^ p ^ m = 1 := by
      rw [hd, pow_mul, hpow_gcd, one_pow]
    exact hne hcontr

/-- Each Lubin--Tate division field `divisionField ℚ_[p] T n` of the cyclotomic Frobenius series
is a `p^n`-th cyclotomic extension of `ℚ_[p]`. -/
theorem isCyclotomicExtension_divisionField_cyclotomic {p : ℕ} [Fact p.Prime] {Ω : Type*}
    [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω]
    [T2Space Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) (n : ℕ) :
    IsCyclotomicExtension {p ^ n} ℚ_[p] (divisionField ℚ_[p] T n) := by
  let L := divisionField ℚ_[p] T n
  have hmem : 1 + (T.gen n : Ω) ∈ L :=
    IntermediateField.add_mem L L.one_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] _)
  let ζ : L := ⟨1 + (T.gen n : Ω), hmem⟩
  have hζ : IsPrimitiveRoot ζ (p ^ n) :=
    (isPrimitiveRoot_one_add_gen T n).of_map_of_injective L.val.injective
  have hL_eq : L = IntermediateField.adjoin ℚ_[p] {(1 + (T.gen n : Ω))} := by
    apply le_antisymm
    · dsimp only [L]
      refine IntermediateField.adjoin_simple_le_iff.2 ?_
      have hgen : (T.gen n : Ω) ∈ ℚ_[p]⟮1 + (T.gen n : Ω)⟯ := by
        convert IntermediateField.sub_mem _
          (IntermediateField.mem_adjoin_simple_self ℚ_[p] (1 + (T.gen n : Ω)))
          (IntermediateField.one_mem _)
        ring
      exact hgen
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact hmem
  have halg_gen : IsAlgebraic ℚ_[p] (T.gen n : Ω) := T.isAlgebraic_gen n
  have halg_zeta : IsAlgebraic ℚ_[p] (1 + (T.gen n : Ω)) := IsAlgebraic.add isAlgebraic_one halg_gen
  rw [IsCyclotomicExtension.iff_singleton]
  refine ⟨⟨ζ, hζ⟩, fun x ↦ ?_⟩
  have hx_mem : (x : Ω) ∈ (IntermediateField.adjoin ℚ_[p] {(1 + (T.gen n : Ω))}).toSubalgebra := by
    rw [← hL_eq]
    exact x.2
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg_zeta,
    Algebra.adjoin_singleton_eq_range_aeval] at hx_mem
  obtain ⟨P, hP⟩ := hx_mem
  have hx_eq : Polynomial.aeval ζ P = x := by
    apply L.val.injective
    have hval : (L.val : L →ₐ[ℚ_[p]] Ω) (Polynomial.aeval ζ P) =
        Polynomial.aeval (1 + (T.gen n : Ω)) P := by
      rw [← Polynomial.aeval_algHom_apply L.val ζ P]
      rfl
    simpa [hval] using hP
  rw [← hx_eq]
  have hmem_alg : Polynomial.aeval ζ P ∈ Algebra.adjoin ℚ_[p] {ζ} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨P, rfl⟩
  exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 hζ.pow_eq_one) hmem_alg

/-- Over `ℚ_[p]`, there exists a cyclotomic Lubin--Tate tower in `AlgebraicClosure ℚ_[p]` whose
division fields `divisionField ℚ_[p] T n` are `p^n`-th cyclotomic extensions. -/
theorem exists_cyclotomic_lubinTateTower (p : ℕ) [Fact p.Prime] :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
    let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p])
    let _ := TauCeti.algebraicExtension_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p])
    ∃ T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) (AlgebraicClosure ℚ_[p]),
      ∀ n : ℕ, IsCyclotomicExtension {p ^ n} ℚ_[p] (divisionField ℚ_[p] T n) := by
  intro _ _ _
  have _ := TauCeti.algebraicExtension_isValuativeTopology ℚ_[p] (AlgebraicClosure ℚ_[p])
  have hpi : Irreducible (p : 𝒪[ℚ_[p]]) := TauCeti.Padic.irreducible_natCast_self p
  have hchar : CharP 𝓀[ℚ_[p]] p := by
    have hp_mem : (p : 𝒪[ℚ_[p]]) ∈ 𝓂[ℚ_[p]] :=
      (IsLocalRing.mem_maximalIdeal (p : 𝒪[ℚ_[p]])).2 (mem_nonunits_iff.2 hpi.not_isUnit)
    have hp0 : (p : 𝓀[ℚ_[p]]) = 0 := by
      simpa using (residue_eq_zero_iff (p : 𝒪[ℚ_[p]])).2 hp_mem
    refine ⟨fun n ↦ ?_⟩
    constructor
    · intro hn
      by_contra hndvd
      have hcop : IsCoprime (p : ℤ) (n : ℤ) :=
        Int.isCoprime_iff_nat_coprime.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hndvd)
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : ((a * (p : ℤ) + b * (n : ℤ) : ℤ) : 𝓀[ℚ_[p]]) = (1 : 𝓀[ℚ_[p]]) := by
        rw [hab, Int.cast_one]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hp0, hn, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    · rintro ⟨k, rfl⟩
      simp [hp0]
  have hcard : Nat.card 𝓀[ℚ_[p]] = p ^ 1 := by
    rw [pow_one]
    exact Padic.natCard_residueField p
  obtain ⟨T⟩ := exists_lubinTateTower_algebraicClosure hpi hchar hcard
    (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p)
  exact ⟨T, fun n ↦ isCyclotomicExtension_divisionField_cyclotomic T n⟩

end CyclotomicTower

end PaperLib.LubinTate
