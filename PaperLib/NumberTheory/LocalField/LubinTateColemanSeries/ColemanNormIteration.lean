module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.ColemanNormOperator

import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Continuity, Contraction Iteration, and Equivariance of Coleman's Norm Operator

Over an extension `K / K₀` of nonarchimedean local fields with a uniformizer `π : 𝒪[K₀]`
(`CharP 𝓀[K₀] p`, `Nat.card 𝓀[K₀] = p ^ r`) and a Frobenius series `f ∈ 𝒪[K₀]⟦T⟧`, this module
establishes (all under standard Lean axioms):

1. **Modulus bounds and `PowerSeries.WithPiTopology` continuity**:
   characterization of the `(π^M, T^D)` ideal in `𝒪[K]⟦T⟧`, continuity of `colemanNorm` and
   `colemanTrace` via `X^{q(M+D)} ∈ (π^M, f_K^D)`, continuity of `frobeniusPowerSeries` (and its
   inverse) when `K / K₀` is finite unramified, and continuity of `evalAtHom` on `𝓂[L]`.
2. **Contraction iteration `colemanStep = φ⁻¹ ∘ N_f` and fixed points**:
   higher `π`-adic contraction `dvd_colemanStep_sub_of_dvd`, Cauchy property of iterates, existence
   of the fixed point `colemanFixedPoint` (and `colemanFixedPointUnits`) via adic precompleteness
   of `𝒪[K]`, convergence in `PowerSeries.WithPiTopology`, fixed-point equation
   `N_f(g_∞) = g_∞^φ`, unit preservation, and uniqueness modulo `π`.
3. **`[c]_f`-equivariance**:
   commutation `N_f(g([c]_f(T))) = (N_f g)([c]_f(T))` for `c ∈ 𝒪[K₀]ˣ`, proved via invariance of
   the norm under the induced `𝒪[K]⟦f(T)⟧`-semilinear basis transport.

## Main definitions

* `PaperLib.LubinTate.colemanStep` and `PaperLib.LubinTate.colemanStepUnits`: the contraction
  step operator `φ⁻¹ ∘ N_f` on `𝒪[K]⟦T⟧` and on its unit group `𝒪[K]⟦T⟧ˣ`.
* `PaperLib.LubinTate.colemanFixedPoint` and `PaperLib.LubinTate.colemanFixedPointUnits`: the
  unique `colemanStep`-fixed point congruent to `g₀ (mod π)` in `𝒪[K]⟦T⟧` and `𝒪[K]⟦T⟧ˣ`.

## Main results

* `PaperLib.LubinTate.mem_ideal_span_C_pow_X_pow_iff`,
  `PaperLib.LubinTate.colemanNorm_sub_mem_ideal_of_mem_ideal`, and
  `PaperLib.LubinTate.colemanTrace_sub_mem_ideal_of_mem_ideal`: characterization of `(π^M, T^D)`
  and modulus bounds for `colemanNorm` and `colemanTrace`.
* `PaperLib.LubinTate.continuous_frobeniusPowerSeries`,
  `PaperLib.LubinTate.continuous_frobeniusPowerSeries_symm`,
  `PaperLib.LubinTate.continuous_evalAtHom`, `PaperLib.LubinTate.continuous_colemanNorm`, and
  `PaperLib.LubinTate.continuous_colemanTrace`: continuity in `PowerSeries.WithPiTopology`.
* `PaperLib.LubinTate.dvd_colemanStep_sub_of_dvd`,
  `PaperLib.LubinTate.colemanStep_iterate_cauchy`,
  `PaperLib.LubinTate.dvd_colemanFixedPoint_sub_iterate`, and
  `PaperLib.LubinTate.tendsto_colemanStep_iterate_colemanFixedPoint`: higher `π`-adic contraction
  and convergence of iterates to `colemanFixedPoint`.
* `PaperLib.LubinTate.colemanNorm_colemanFixedPoint`,
  `PaperLib.LubinTate.isUnit_colemanFixedPoint_iff`, and
  `PaperLib.LubinTate.eq_of_colemanNorm_eq_frobeniusPowerSeries_of_dvd`: fixed-point identity
  `N_f(g_∞) = g_∞^φ`, unit equivalence, and uniqueness modulo `π`.
* `PaperLib.LubinTate.colemanNorm_subst_action_of_isUnit`: `[c]_f`-equivariance of
  `colemanNorm` for `c ∈ 𝒪[K₀]ˣ`.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Filter ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped PowerSeries.WithPiTopology Topology

namespace PaperLib.LubinTate

/-! ### 1. `(π^M, T^D)` modulus and continuity in `PowerSeries.WithPiTopology` -/

section ModulusAndContinuity

private lemma mem_ideal_span_C_X_pow_iff {A : Type*} [CommRing A] {a : A} {D : ℕ}
    {g : PowerSeries A} :
    g ∈ Ideal.span {PowerSeries.C a, PowerSeries.X ^ D} ↔
      ∀ k < D, a ∣ PowerSeries.coeff k g := by
  constructor
  · intro hg k hk
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hg
    rw [← huv, map_add]
    refine dvd_add ?_ ?_
    · rw [PowerSeries.coeff_mul_C]
      exact dvd_mul_left a _
    · rw [mul_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.2 (by omega)]
      exact dvd_zero a
  · intro hg
    let tail : PowerSeries A := PowerSeries.mk fun i ↦ PowerSeries.coeff (i + D) g
    have hsplit : g = tail * PowerSeries.X ^ D + (g.trunc D : PowerSeries A) := by
      rw [mul_comm]
      exact PowerSeries.eq_X_pow_mul_shift_add_trunc D g
    have hdvd : PowerSeries.C a ∣ (g.trunc D : PowerSeries A) := by
      rw [PowerSeries.C_dvd_iff_dvd_coeff]
      intro k
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hk
      · exact hg k hk
      · exact dvd_zero a
    obtain ⟨q, hq⟩ := hdvd
    rw [hsplit, hq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ tail (Ideal.subset_span (Or.inr rfl)))
      (Ideal.mul_mem_right q _ (Ideal.subset_span (Or.inl rfl)))

/-- Membership in the ideal `(π^M, T^D)` of `𝒪[K]⟦T⟧` is equivalent to divisibility of the first
`D` coefficients by `π^M`. -/
theorem mem_ideal_span_C_pow_X_pow_iff {K₀ K : Type*} [Field K₀] [ValuativeRel K₀]
    [Field K] [ValuativeRel K] [Algebra K₀ K] [ValuativeExtension K₀ K]
    {π : 𝒪[K₀]} {M D : ℕ} {g : PowerSeries 𝒪[K]} :
    g ∈ Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D} ↔
      ∀ k < D, algebraMap 𝒪[K₀] 𝒪[K] π ^ M ∣ PowerSeries.coeff k g :=
  mem_ideal_span_C_X_pow_iff

private lemma continuous_powerSeries_iff_coeff {X R : Type*} [TopologicalSpace X]
    [Semiring R] [TopologicalSpace R] {F : X → PowerSeries R} :
    Continuous F ↔ ∀ d : ℕ, Continuous fun x ↦ PowerSeries.coeff d (F x) := by
  refine ⟨fun hF d ↦ (PowerSeries.WithPiTopology.continuous_coeff R d).comp hF, fun hF ↦ ?_⟩
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ (hF d).continuousAt

/-- Coefficientwise arithmetic Frobenius `frobeniusPowerSeries K₀ K` is continuous for
`PowerSeries.WithPiTopology`. -/
theorem continuous_frobeniusPowerSeries (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    Continuous (frobeniusPowerSeries K₀ K) := by
  have huf : Continuous (unramifiedFrobenius K₀ K) := by
    rw [continuous_induced_rng]
    have hcomp : Subtype.val ∘ unramifiedFrobenius K₀ K =
        unramifiedFrobeniusAlg K₀ K ∘ Subtype.val := funext fun x ↦ coe_unramifiedFrobenius K₀ K x
    rw [hcomp]
    exact (AlgEquiv.continuous_of_valuativeExtension (unramifiedFrobeniusAlg K₀ K)).comp
      continuous_subtype_val
  rw [continuous_powerSeries_iff_coeff]
  intro d
  simp_rw [coeff_frobeniusPowerSeries]
  exact huf.comp (PowerSeries.WithPiTopology.continuous_coeff 𝒪[K] d)

/-- Inverse coefficientwise Frobenius `(frobeniusPowerSeries K₀ K).symm` is continuous for
`PowerSeries.WithPiTopology`. -/
theorem continuous_frobeniusPowerSeries_symm (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    Continuous (frobeniusPowerSeries K₀ K).symm := by
  have huf : Continuous (unramifiedFrobenius K₀ K).symm := by
    rw [continuous_induced_rng]
    have hcomp : Subtype.val ∘ (unramifiedFrobenius K₀ K).symm =
        (unramifiedFrobeniusAlg K₀ K).symm ∘ Subtype.val := by
      ext x
      apply (unramifiedFrobeniusAlg K₀ K).injective
      change unramifiedFrobeniusAlg K₀ K (((unramifiedFrobenius K₀ K).symm x : 𝒪[K]) : K) =
        unramifiedFrobeniusAlg K₀ K ((unramifiedFrobeniusAlg K₀ K).symm (x : K))
      rw [← coe_unramifiedFrobenius K₀ K, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rw [hcomp]
    exact (AlgEquiv.continuous_of_valuativeExtension (unramifiedFrobeniusAlg K₀ K).symm).comp
      continuous_subtype_val
  rw [continuous_powerSeries_iff_coeff]
  intro d
  simp_rw [coeff_frobeniusPowerSeries_symm]
  exact huf.comp (PowerSeries.WithPiTopology.continuous_coeff 𝒪[K] d)

private lemma algebraMap_mem_maximalIdeal {K₀ K : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {π : 𝒪[K₀]} (hπ : Irreducible π)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] :
    algebraMap 𝒪[K₀] 𝒪[K] π ∈ 𝓂[K] := by
  refine (valuation K).mem_maximalIdeal_iff.2 ?_
  change valuation K (algebraMap K₀ K (π : K₀)) < 1
  rw [ValuativeExtension.valuation_algebraMap_lt_one_iff]
  exact (valuation K₀).mem_maximalIdeal_iff.1
    ((IsLocalRing.mem_maximalIdeal π).2 (mem_nonunits_iff.2 hπ.not_isUnit))

private lemma exists_pow_valuation_lt_of_mem_maximalIdeal {L : Type*} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) (γ : (ValueGroupWithZero L)ˣ) :
    ∃ M : ℕ, 1 ≤ M ∧ valuation L (x : L) ^ M < (γ : ValueGroupWithZero L) := by
  by_cases hx0 : (x : L) = 0
  · refine ⟨1, le_rfl, ?_⟩
    rw [hx0, pow_one]
    exact Units.zero_lt γ
  · let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt L
    have hvlt : valuation L (x : L) < 1 := (valuation L).mem_maximalIdeal_iff.1 hx
    have hvne : valuation L (x : L) ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1
      (show e (valuation L (x : L)) ≠ 0 by simp [hvne])
    obtain ⟨b, hb⟩ := WithZero.ne_zero_iff_exists.1
      (show e (γ : ValueGroupWithZero L) ≠ 0 by simp)
    have ha_neg : Multiplicative.toAdd a < 0 := by
      have h1 : e (valuation L (x : L)) < e 1 := e.strictMono hvlt
      rw [← ha, map_one] at h1
      exact Multiplicative.toAdd_lt.2 (WithZero.coe_lt_one.1 h1)
    let M : ℕ := (Multiplicative.toAdd b).natAbs + 1
    refine ⟨M, Nat.le_add_left 1 _, ?_⟩
    rw [← e.strictMono.lt_iff_lt, map_pow, ← ha, ← hb, ← WithZero.coe_pow]
    refine WithZero.coe_lt_coe.2 (Multiplicative.toAdd_lt.1 ?_)
    rw [toAdd_pow, nsmul_eq_mul]
    have ha_le : Multiplicative.toAdd a ≤ -1 := by omega
    have hMb : (M : ℤ) + Multiplicative.toAdd b > 0 := by dsimp [M]; omega
    nlinarith

private lemma mem_nhds_zero_dvd_pow {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {c : 𝒪[K]} (hc : c ≠ 0) (M : ℕ) :
    {z : 𝒪[K] | c ^ M ∣ z} ∈ 𝓝 (0 : 𝒪[K]) := by
  have hcM_ne : ((c ^ M : 𝒪[K]) : K) ≠ 0 := pow_ne_zero M (Subtype.coe_ne_coe.2 hc)
  have hv_ne : valuation K ((c ^ M : 𝒪[K]) : K) ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
  let γ : (ValueGroupWithZero K)ˣ := Units.mk0 _ hv_ne
  have hpre : Subtype.val ⁻¹' {y : K | valuation K y < (γ : ValueGroupWithZero K)} ∈
      𝓝 (0 : 𝒪[K]) :=
    continuous_subtype_val.continuousAt (x := (0 : 𝒪[K])) |>.preimage_mem_nhds
      ((IsValuativeTopology.hasBasis_nhds_zero K).mem_of_mem trivial)
  refine Filter.mem_of_superset hpre fun z hz ↦ ?_
  have hdiv : (z : K) / ((c ^ M : 𝒪[K]) : K) ∈ 𝒪[K] := by
    change valuation K ((z : K) / ((c ^ M : 𝒪[K]) : K)) ≤ 1
    rw [map_div₀]
    exact div_le_one_of_le₀ (le_of_lt hz) zero_le
  refine ⟨⟨(z : K) / ((c ^ M : 𝒪[K]) : K), hdiv⟩, Subtype.ext ?_⟩
  change (z : K) = ((c ^ M : 𝒪[K]) : K) * ((z : K) / ((c ^ M : 𝒪[K]) : K))
  rw [mul_div_cancel₀ _ hcM_ne]

/-- Convergent power series evaluation `evalAtHom (R := 𝒪[K]) (L := L) hx` at `x ∈ 𝓂[L]` is
continuous for `PowerSeries.WithPiTopology`. -/
theorem continuous_evalAtHom {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    Continuous (evalAtHom (R := 𝒪[K]) (L := L) hx) := by
  have _ : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  have halg_cont : Continuous (algebraMap 𝒪[K] 𝒪[L]) :=
    TauCeti.continuous_algebraMap_integerRing K L
  refine continuous_of_continuousAt_zero (evalAtHom (R := 𝒪[K]) (L := L) hx).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]
  intro s hs
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨γ, _, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero L).mem_iff.1 ht
  obtain ⟨N, hN_pos, hN⟩ := exists_pow_valuation_lt_of_mem_maximalIdeal hx γ
  have hU : (⋂ k ∈ Finset.range N, {g : PowerSeries 𝒪[K] |
      valuation L ((algebraMap 𝒪[K] 𝒪[L] (PowerSeries.coeff k g) : 𝒪[L]) : L) <
        (γ : ValueGroupWithZero L)}) ∈ 𝓝 (0 : PowerSeries 𝒪[K]) := by
    refine (Filter.biInter_mem (Finset.finite_toSet (Finset.range N))).2 fun k _ ↦ ?_
    have hcont : ContinuousAt (fun g : PowerSeries 𝒪[K] ↦
        algebraMap 𝒪[K] 𝒪[L] (PowerSeries.coeff k g)) 0 :=
      (halg_cont.comp (PowerSeries.WithPiTopology.continuous_coeff 𝒪[K] k)).continuousAt
    have hnhds0 : {y : 𝒪[L] | valuation L (y : L) < (γ : ValueGroupWithZero L)} ∈
        𝓝 (algebraMap 𝒪[K] 𝒪[L] (PowerSeries.coeff k (0 : PowerSeries 𝒪[K]))) := by
      simp only [map_zero]
      exact continuous_subtype_val.continuousAt (x := (0 : 𝒪[L])) |>.preimage_mem_nhds
        ((IsValuativeTopology.hasBasis_nhds_zero L).mem_of_mem trivial)
    simpa only [Set.preimage_ofPred_eq] using hcont.preimage_mem_nhds hnhds0
  refine Filter.mem_of_superset hU fun g hg ↦ hts (hγ ?_)
  let tail : PowerSeries 𝒪[K] := PowerSeries.mk fun i ↦ PowerSeries.coeff (i + N) g
  have hev : evalAtHom (R := 𝒪[K]) (L := L) hx g =
      x ^ N * evalAtHom (R := 𝒪[K]) (L := L) hx tail +
        ∑ k ∈ Finset.range N, algebraMap 𝒪[K] 𝒪[L] (PowerSeries.coeff k g) * x ^ k := by
    conv_lhs => rw [PowerSeries.eq_X_pow_mul_shift_add_trunc N g]
    rw [map_add, map_mul, map_pow, evalAtHom_X, evalAtHom_coe_polynomial,
      Polynomial.aeval_eq_sum_range' (n := N) (by
        refine Polynomial.natDegree_map_le.trans_lt ?_
        by_cases hz : g.trunc N = 0
        · rw [hz, Polynomial.natDegree_zero]; exact hN_pos
        · rw [Polynomial.natDegree_lt_iff_degree_lt hz]; exact PowerSeries.degree_trunc_lt g N)]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Polynomial.coeff_map, PowerSeries.coeff_trunc,
      ite_eq_left (Finset.mem_range.1 hk), Algebra.smul_def, Algebra.algebraMap_self,
      RingHom.id_apply]
  have htail_val : valuation L (((x ^ N * evalAtHom (R := 𝒪[K]) (L := L) hx tail : 𝒪[L]) : L)) <
      (γ : ValueGroupWithZero L) := by
    rw [Subring.coe_mul, map_mul, SubmonoidClass.coe_pow, map_pow]
    exact (mul_le_of_le_one_right zero_le
      (evalAtHom (R := 𝒪[K]) (L := L) hx tail).2).trans_lt hN
  have hsum_val : valuation L (((∑ k ∈ Finset.range N,
      algebraMap 𝒪[K] 𝒪[L] (PowerSeries.coeff k g) * x ^ k : 𝒪[L]) : L)) <
      (γ : ValueGroupWithZero L) := by
    change valuation L ((SubringClass.subtype 𝒪[L]) _) < _
    rw [map_sum]
    refine (valuation L).map_sum_lt (Units.zero_lt γ).ne' fun k hk ↦ ?_
    change valuation L (((algebraMap 𝒪[K] 𝒪[L] (PowerSeries.coeff k g) * x ^ k : 𝒪[L]) : L)) < _
    rw [Subring.coe_mul, map_mul, SubmonoidClass.coe_pow, map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one' x.2 k)).trans_lt
      (by simpa only [Set.mem_ofPred_eq] using Set.mem_iInter₂.1 hg k hk)
  change valuation L ((evalAtHom (R := 𝒪[K]) (L := L) hx g : 𝒪[L]) : L) < _
  rw [hev, Subring.coe_add]
  exact (valuation L).map_add_lt htail_val hsum_val

section LocalFieldContext

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}

omit [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Fact p.Prime] in
private lemma X_pow_mul_add_mem_ideal_span_C_pow_f_pow (f : FrobeniusSeries p r π) (K : Type*)
    [Field K] [ValuativeRel K] [Algebra K₀ K] [ValuativeExtension K₀ K] (M D : ℕ) :
    PowerSeries.X ^ (p ^ r * (M + D)) ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M),
        (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) ^ D} := by
  let πK := algebraMap 𝒪[K₀] 𝒪[K] π
  let h := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
  have hdvd : PowerSeries.C πK ∣ PowerSeries.X ^ (p ^ r) - h := by
    rw [PowerSeries.C_dvd_iff_dvd_coeff]
    intro k
    obtain ⟨c, hc⟩ := f.dvd_coeff_sub_X_pow k
    have hc' : PowerSeries.coeff k f.toPowerSeries -
        PowerSeries.coeff k (PowerSeries.X ^ (p ^ r) : PowerSeries 𝒪[K₀]) = π * c := by
      simpa [map_sub] using hc
    have hmap := congrArg (algebraMap 𝒪[K₀] 𝒪[K]) hc'
    rw [map_sub, map_mul, ← PowerSeries.coeff_map] at hmap
    have hX : algebraMap 𝒪[K₀] 𝒪[K] (PowerSeries.coeff k (PowerSeries.X ^ (p ^ r))) =
        PowerSeries.coeff k (PowerSeries.X ^ (p ^ r) : PowerSeries 𝒪[K]) := by
      rw [PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    rw [hX] at hmap
    refine ⟨-(algebraMap 𝒪[K₀] 𝒪[K] c), ?_⟩
    rw [map_sub, mul_neg, ← hmap]
    ring
  obtain ⟨w, hw⟩ := hdvd
  have hXq : (PowerSeries.X ^ (p ^ r) : PowerSeries 𝒪[K]) = h + PowerSeries.C πK * w :=
    eq_add_of_sub_eq' hw
  rw [pow_mul, hXq, add_pow]
  refine Ideal.sum_mem _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  refine Ideal.mul_mem_right _ _ ?_
  by_cases hDk : D ≤ k
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hDk
    rw [pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl))
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show M ≤ M + D - k by omega)
    rw [ht, pow_add, mul_pow, ← map_pow PowerSeries.C]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_))
    have hπ_mem : PowerSeries.C (πK ^ M) ∈
        Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), h ^ D} := by
      rw [show πK ^ M = algebraMap 𝒪[K₀] 𝒪[K] π ^ M from rfl]
      exact Ideal.subset_span (Or.inl rfl)
    exact hπ_mem

private lemma substSubalgebraEquiv_colemanNorm (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] (g : PowerSeries 𝒪[K]) :
    let _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
    let hq := pow_pos (Fact.out : p.Prime).pos r
    let hh0 := map_algebraMap_f_constantCoeff (L := K) f
    let hhmod := map_residue_map_algebraMap_f (L := K) hπ f
    substSubalgebraEquiv hq hh0 hhmod (colemanNorm hπ hchar hcard f K g) =
      Algebra.norm (substSubalgebra (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) hh0) g := by
  intro _ _ _ _
  apply Subtype.ext
  rw [substSubalgebraEquiv_apply, colemanNorm_subst]

private lemma substSubalgebraEquiv_colemanTrace (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] (g : PowerSeries 𝒪[K]) :
    let _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
    let hq := pow_pos (Fact.out : p.Prime).pos r
    let hh0 := map_algebraMap_f_constantCoeff (L := K) f
    let hhmod := map_residue_map_algebraMap_f (L := K) hπ f
    substSubalgebraEquiv hq hh0 hhmod (colemanTrace hπ hchar hcard f K g) =
      Algebra.trace (substSubalgebra (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) hh0)
        (PowerSeries 𝒪[K]) g := by
  intro _ _ _ _
  apply Subtype.ext
  rw [substSubalgebraEquiv_apply, colemanTrace_subst]

private lemma colemanNorm_eq_substNorm (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] (g : PowerSeries 𝒪[K]) :
    let _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
    colemanNorm hπ hchar hcard f K g =
      substNorm (pow_pos (Fact.out : p.Prime).pos r) (map_algebraMap_f_constantCoeff (L := K) f)
        (map_residue_map_algebraMap_f (L := K) hπ f) g := by
  intro _
  apply (substSubalgebraEquiv (pow_pos (Fact.out : p.Prime).pos r)
    (map_algebraMap_f_constantCoeff (L := K) f)
    (map_residue_map_algebraMap_f (L := K) hπ f)).injective
  rw [substSubalgebraEquiv_colemanNorm]
  apply Subtype.ext
  rw [substSubalgebraEquiv_apply, substNorm_subst]

omit [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Fact p.Prime] in
private lemma coleman_leftMulMatrix_sub_mem (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] {M D : ℕ} {g₁ g₂ : PowerSeries 𝒪[K]}
    (hg : g₁ - g₂ ∈ Ideal.span
      {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ (p ^ r * (M + D))})
    {h : PowerSeries 𝒪[K]} (hh_eq : h = f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue 𝒪[K]) h = PowerSeries.X ^ (p ^ r))
    (hq : 0 < p ^ r) :
    let _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
    let b := substBasis hq hh0 hhmod
    let π_S : substSubalgebra h hh0 :=
      algebraMap 𝒪[K] (substSubalgebra h hh0) (algebraMap 𝒪[K₀] 𝒪[K] π ^ M)
    let h_S : substSubalgebra h hh0 := substSubalgebraEquiv hq hh0 hhmod PowerSeries.X
    ∀ i j : Fin (p ^ r),
      Algebra.leftMulMatrix b g₁ i j - Algebra.leftMulMatrix b g₂ i j ∈
        Ideal.span {π_S, h_S ^ D} := by
  intro _ b π_S h_S i j
  have hle : Ideal.span
      {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ (p ^ r * (M + D))} ≤
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), h ^ D} := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (Or.inl rfl)
    · have hmem := X_pow_mul_add_mem_ideal_span_C_pow_f_pow f K M D
      rw [← hh_eq] at hmem
      exact hmem
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 (hle hg)
  have hπ_coe : (π_S : PowerSeries 𝒪[K]) = PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M) := rfl
  have hh_coe : ((h_S ^ D : substSubalgebra h hh0) : PowerSeries 𝒪[K]) = h ^ D := by
    rw [SubmonoidClass.coe_pow, substSubalgebraEquiv_apply,
      PowerSeries.subst_X (.of_constantCoeff_zero hh0)]
  have hdiff : (g₁ - g₂) * b j = π_S • (u * b j) + h_S ^ D • (v * b j) := by
    rw [← huv, Algebra.smul_def, Algebra.smul_def]
    change (u * PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M) + v * h ^ D) * b j =
      (π_S : PowerSeries 𝒪[K]) * (u * b j) +
        ((h_S ^ D : substSubalgebra h hh0) : PowerSeries 𝒪[K]) * (v * b j)
    rw [hπ_coe, hh_coe]
    ring
  have hmat_sub : Algebra.leftMulMatrix b g₁ i j - Algebra.leftMulMatrix b g₂ i j =
      b.repr ((g₁ - g₂) * b j) i := by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply]
    change b.repr (g₁ * b j) i - b.repr (g₂ * b j) i = b.repr ((g₁ - g₂) * b j) i
    rw [sub_mul, map_sub, Finsupp.coe_sub, Pi.sub_apply]
  rw [hmat_sub, hdiff, map_add, map_smul, map_smul, Finsupp.coe_add, Pi.add_apply,
    Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl)))

private lemma substSubalgebraEquiv_symm_mem_ideal (hπ : Irreducible π) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] {M D : ℕ} :
    let _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
    let h := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
    let hh0 := map_algebraMap_f_constantCoeff (L := K) f
    let hhmod := map_residue_map_algebraMap_f (L := K) hπ f
    let hq := pow_pos (Fact.out : p.Prime).pos r
    let π_S : substSubalgebra h hh0 :=
      algebraMap 𝒪[K] (substSubalgebra h hh0) (algebraMap 𝒪[K₀] 𝒪[K] π ^ M)
    let h_S : substSubalgebra h hh0 := substSubalgebraEquiv hq hh0 hhmod PowerSeries.X
    ∀ x ∈ Ideal.span {π_S, h_S ^ D},
      (substSubalgebraEquiv hq hh0 hhmod).symm x ∈
        Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D} := by
  intro _ h hh0 hhmod hq π_S h_S x hx
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  have hπ_symm : (substSubalgebraEquiv hq hh0 hhmod).symm π_S =
      PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M) := by
    apply (substSubalgebraEquiv hq hh0 hhmod).injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [substSubalgebraEquiv_apply, PowerSeries.subst_C]
    rfl
  have hh_symm : (substSubalgebraEquiv hq hh0 hhmod).symm (h_S ^ D) = PowerSeries.X ^ D := by
    rw [map_pow]
    exact congrArg (· ^ D) ((substSubalgebraEquiv hq hh0 hhmod).symm_apply_apply PowerSeries.X)
  rw [map_add, map_mul, map_mul, hπ_symm, hh_symm]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))

/-- If `g₁ ≡ g₂ (mod (π^M, T^{q(M+D)}))`, then `N_f(g₁) ≡ N_f(g₂) (mod (π^M, T^D))`. -/
theorem colemanNorm_sub_mem_ideal_of_mem_ideal (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] {M D : ℕ} {g₁ g₂ : PowerSeries 𝒪[K]}
    (hg : g₁ - g₂ ∈ Ideal.span
      {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ (p ^ r * (M + D))}) :
    colemanNorm hπ hchar hcard f K g₁ - colemanNorm hπ hchar hcard f K g₂ ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D} := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  let hq := pow_pos (Fact.out : p.Prime).pos r
  let hh0 := map_algebraMap_f_constantCoeff (L := K) f
  let hhmod := map_residue_map_algebraMap_f (L := K) hπ f
  let h := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
  let b := substBasis hq hh0 hhmod
  let I_S : Ideal (substSubalgebra h hh0) :=
    Ideal.span {algebraMap 𝒪[K] (substSubalgebra h hh0) (algebraMap 𝒪[K₀] 𝒪[K] π ^ M),
      (substSubalgebraEquiv hq hh0 hhmod PowerSeries.X) ^ D}
  let qS := Ideal.Quotient.mk I_S
  have hmat := coleman_leftMulMatrix_sub_mem f K hg rfl hh0 hhmod hq
  have hqmat : qS.mapMatrix (Algebra.leftMulMatrix b g₁) =
      qS.mapMatrix (Algebra.leftMulMatrix b g₂) :=
    Matrix.ext fun i j ↦ Ideal.Quotient.eq.2 (hmat i j)
  have hqdet := congrArg Matrix.det hqmat
  rw [← RingHom.map_det, ← RingHom.map_det] at hqdet
  have hdet : Algebra.norm (substSubalgebra h hh0) g₁ -
      Algebra.norm (substSubalgebra h hh0) g₂ ∈ I_S := by
    rw [Algebra.norm_apply, Algebra.norm_apply, ← LinearMap.det_toMatrix b,
      ← LinearMap.det_toMatrix b, ← Algebra.leftMulMatrix_apply, ← Algebra.leftMulMatrix_apply]
    exact Ideal.Quotient.eq.1 hqdet
  have hmem := substSubalgebraEquiv_symm_mem_ideal hπ f K _ hdet
  rwa [map_sub, ← substSubalgebraEquiv_colemanNorm hπ hchar hcard f K g₁,
    ← substSubalgebraEquiv_colemanNorm hπ hchar hcard f K g₂,
    AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hmem

/-- If `g₁ ≡ g₂ (mod (π^M, T^{q(M+D)}))`, then `Tr_f(g₁) ≡ Tr_f(g₂) (mod (π^M, T^D))`. -/
theorem colemanTrace_sub_mem_ideal_of_mem_ideal (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] {M D : ℕ} {g₁ g₂ : PowerSeries 𝒪[K]}
    (hg : g₁ - g₂ ∈ Ideal.span
      {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ (p ^ r * (M + D))}) :
    colemanTrace hπ hchar hcard f K g₁ - colemanTrace hπ hchar hcard f K g₂ ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D} := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  let hh0 := map_algebraMap_f_constantCoeff (L := K) f
  let hhmod := map_residue_map_algebraMap_f (L := K) hπ f
  let hq := pow_pos (Fact.out : p.Prime).pos r
  let h := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
  let b := substBasis hq hh0 hhmod
  have hmat := coleman_leftMulMatrix_sub_mem f K hg rfl hh0 hhmod hq
  have htr : Algebra.trace (substSubalgebra h hh0) (PowerSeries 𝒪[K]) g₁ -
      Algebra.trace (substSubalgebra h hh0) (PowerSeries 𝒪[K]) g₂ ∈
      Ideal.span {algebraMap 𝒪[K] (substSubalgebra h hh0) (algebraMap 𝒪[K₀] 𝒪[K] π ^ M),
        (substSubalgebraEquiv hq hh0 hhmod PowerSeries.X) ^ D} := by
    rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b]
    change (∑ i : Fin (p ^ r), Algebra.leftMulMatrix b g₁ i i) -
        (∑ i : Fin (p ^ r), Algebra.leftMulMatrix b g₂ i i) ∈ _
    rw [← Finset.sum_sub_distrib]
    exact Ideal.sum_mem _ fun i _ ↦ hmat i i
  have hmem := substSubalgebraEquiv_symm_mem_ideal hπ f K _ htr
  rwa [map_sub, ← substSubalgebraEquiv_colemanTrace hπ hchar hcard f K g₁,
    ← substSubalgebraEquiv_colemanTrace hπ hchar hcard f K g₂,
    AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hmem

omit [Fact p.Prime] in
private lemma continuous_of_coleman_modulus (hπ : Irreducible π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] (F : PowerSeries 𝒪[K] → PowerSeries 𝒪[K])
    (hF : ∀ (M D : ℕ) (g₁ g₂ : PowerSeries 𝒪[K]),
      g₁ - g₂ ∈ Ideal.span
        {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ (p ^ r * (M + D))} →
      F g₁ - F g₂ ∈ Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D}) :
    Continuous F := by
  rw [continuous_powerSeries_iff_coeff]
  intro d
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Filter.tendsto_def]
  intro s hs
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨γ, _, hγ⟩ := (IsValuativeTopology.hasBasis_nhds
    ((PowerSeries.coeff d (F g₀) : 𝒪[K]) : K)).mem_iff.1 ht
  let πK : 𝒪[K] := algebraMap 𝒪[K₀] 𝒪[K] π
  have hπK_ne : πK ≠ 0 := fun h0 ↦ hπ.ne_zero
    (FaithfulSMul.algebraMap_injective 𝒪[K₀] 𝒪[K] (by simpa [πK] using h0))
  obtain ⟨M, _, hM⟩ := exists_pow_valuation_lt_of_mem_maximalIdeal
    (algebraMap_mem_maximalIdeal hπ (K := K)) γ
  let N : ℕ := p ^ r * (M + (d + 1))
  have hU : (⋂ k ∈ Finset.range N,
      {g : PowerSeries 𝒪[K] | πK ^ M ∣ PowerSeries.coeff k (g - g₀)}) ∈ 𝓝 g₀ := by
    refine (Filter.biInter_mem (Finset.finite_toSet (Finset.range N))).2 fun k _ ↦ ?_
    have hcont : ContinuousAt (fun g : PowerSeries 𝒪[K] ↦
        PowerSeries.coeff k g - PowerSeries.coeff k g₀) g₀ :=
      ((PowerSeries.WithPiTopology.continuous_coeff 𝒪[K] k).sub continuous_const).continuousAt
    have hnhds0 : {z : 𝒪[K] | πK ^ M ∣ z} ∈
        𝓝 (PowerSeries.coeff k g₀ - PowerSeries.coeff k g₀) := by
      rw [sub_self]
      exact mem_nhds_zero_dvd_pow hπK_ne M
    simpa only [Set.preimage_ofPred_eq, map_sub] using hcont.preimage_mem_nhds hnhds0
  refine Filter.mem_of_superset hU fun g hg ↦ hts (hγ ?_)
  have hg_mem : g - g₀ ∈ Ideal.span {PowerSeries.C (πK ^ M), PowerSeries.X ^ N} :=
    mem_ideal_span_C_pow_X_pow_iff.2 fun k hk ↦ Set.mem_iInter₂.1 hg k (Finset.mem_range.2 hk)
  obtain ⟨c, hc⟩ := mem_ideal_span_C_pow_X_pow_iff.1 (hF M (d + 1) g g₀ hg_mem) d
    (Nat.lt_succ_self d)
  rw [map_sub] at hc
  change valuation K ((PowerSeries.coeff d (F g) - PowerSeries.coeff d (F g₀) : 𝒪[K]) : K) < _
  rw [hc, Subring.coe_mul, map_mul, SubmonoidClass.coe_pow, map_pow]
  exact (mul_le_of_le_one_right zero_le c.2).trans_lt hM

/-- Coleman's norm operator `colemanNorm` is continuous in `PowerSeries.WithPiTopology`. -/
theorem continuous_colemanNorm (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] :
    Continuous (colemanNorm hπ hchar hcard f K) :=
  continuous_of_coleman_modulus hπ K (colemanNorm hπ hchar hcard f K) fun _ _ _ _ hg ↦
    colemanNorm_sub_mem_ideal_of_mem_ideal hπ hchar hcard f K hg

/-- Coleman's trace operator `colemanTrace` is continuous in `PowerSeries.WithPiTopology`. -/
theorem continuous_colemanTrace (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] :
    Continuous (colemanTrace hπ hchar hcard f K) :=
  continuous_of_coleman_modulus hπ K (colemanTrace hπ hchar hcard f K) fun _ _ _ _ hg ↦
    colemanTrace_sub_mem_ideal_of_mem_ideal hπ hchar hcard f K hg

end LocalFieldContext

end ModulusAndContinuity

/-! ### 2. `colemanStep`, `π`-adic contraction, and `colemanFixedPoint` -/

section IterationAndFixedPoint

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}

private lemma charP_residueField_of_isUnramified (hchar : CharP 𝓀[K₀] p) {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] : CharP 𝓀[K] p := by
  have hp_mem₀ : (p : 𝒪[K₀]) ∈ 𝓂[K₀] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hp_val : valuation K (algebraMap 𝒪[K₀] 𝒪[K] (p : 𝒪[K₀]) : K) < 1 := by
    change valuation K (algebraMap K₀ K ((p : 𝒪[K₀]) : K₀)) < 1
    exact (ValuativeExtension.valuation_algebraMap_lt_one_iff (A := K₀) (B := K) _).2
      ((valuation K₀).mem_maximalIdeal_iff.1 hp_mem₀)
  have hp_mem : (p : 𝒪[K]) ∈ 𝓂[K] :=
    (valuation K).mem_maximalIdeal_iff.2 (by simpa using hp_val)
  have hp0 : (p : 𝓀[K]) = 0 := by
    simpa using (IsLocalRing.residue_eq_zero_iff (p : 𝒪[K])).2 hp_mem
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, ?_⟩⟩
  · by_contra hndvd
    have hcop : IsCoprime (p : ℤ) (n : ℤ) :=
      Int.isCoprime_iff_nat_coprime.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hndvd)
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : ((a * (p : ℤ) + b * (n : ℤ) : ℤ) : 𝓀[K]) = (1 : 𝓀[K]) := by rw [hab, Int.cast_one]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hp0, hn, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  · rintro ⟨k, rfl⟩
    simp [hp0]

private lemma pos_of_natCard_eq_pow (hcard : Nat.card 𝓀[K₀] = p ^ r) : 0 < r := by
  have _ : Finite 𝓀[K₀] := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact (pow_pos (Fact.out : p.Prime).pos r).ne')
  let _ : Fintype 𝓀[K₀] := Fintype.ofFinite _
  have h1 : 1 < p ^ r := by rw [← hcard, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at h1

private lemma two_le_pow_of_natCard (hcard : Nat.card 𝓀[K₀] = p ^ r) : 2 ≤ p ^ r :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (pos_of_natCard_eq_pow hcard).ne' p)

/-- The contraction step operator `φ⁻¹ ∘ N_f : 𝒪[K]⟦T⟧ →* 𝒪[K]⟦T⟧`. -/
@[expose] noncomputable def colemanStep (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    PowerSeries 𝒪[K] →* PowerSeries 𝒪[K] :=
  ((frobeniusPowerSeries K₀ K).symm.toRingHom.toMonoidHom).comp
    (colemanNorm hπ hchar hcard f K)

/-- Evaluation formula for `colemanStep` in terms of `frobeniusPowerSeries` and `colemanNorm`. -/
theorem colemanStep_apply (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g : PowerSeries 𝒪[K]) :
    colemanStep hπ hchar hcard f K g =
      (frobeniusPowerSeries K₀ K).symm (colemanNorm hπ hchar hcard f K g) := rfl

/-- The contraction step operator `φ⁻¹ ∘ N_f` on the unit group `𝒪[K]⟦T⟧ˣ →* 𝒪[K]⟦T⟧ˣ`. -/
@[expose] noncomputable def colemanStepUnits (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    (PowerSeries 𝒪[K])ˣ →* (PowerSeries 𝒪[K])ˣ :=
  Units.map (colemanStep hπ hchar hcard f K)

/-- Underlying power series of `colemanStepUnits ... u`. -/
@[simp]
theorem colemanStepUnits_coe (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (u : (PowerSeries 𝒪[K])ˣ) :
    ((colemanStepUnits hπ hchar hcard f K u : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]) =
      colemanStep hπ hchar hcard f K (u : PowerSeries 𝒪[K]) := rfl

/-- Higher `π`-adic contraction: if `π^m ∣ g₁ - g₂` (`1 ≤ m`), then
`π^{m+1} ∣ colemanStep g₁ - colemanStep g₂`. -/
theorem dvd_colemanStep_sub_of_dvd (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    {m : ℕ} (hm : 1 ≤ m) {g₁ g₂ : PowerSeries 𝒪[K]}
    (hg : PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ m) ∣ g₁ - g₂) :
    PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (m + 1)) ∣
      colemanStep hπ hchar hcard f K g₁ - colemanStep hπ hchar hcard f K g₂ := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  have _ : CharP 𝓀[K] p := charP_residueField_of_isUnramified hchar
  have hπK : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) := TauCeti.IsUnramified.irreducible_algebraMap hπ
  have hnorm_dvd : PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (m + 1)) ∣
      colemanNorm hπ hchar hcard f K g₁ - colemanNorm hπ hchar hcard f K g₂ := by
    rw [colemanNorm_eq_substNorm, colemanNorm_eq_substNorm]
    exact substNorm_congr_succ hπK Fact.out ‹CharP 𝓀[K] p› (pow_pos (Fact.out : p.Prime).pos r)
      (two_le_pow_of_natCard hcard) (dvd_pow_self p (pos_of_natCard_eq_pow hcard).ne')
      (map_algebraMap_f_constantCoeff f) (map_residue_map_algebraMap_f hπ f) hm hg
  obtain ⟨q, hq⟩ := hnorm_dvd
  refine ⟨(frobeniusPowerSeries K₀ K).symm q, ?_⟩
  rw [colemanStep_apply, colemanStep_apply, ← map_sub, hq, map_mul]
  have hC : (frobeniusPowerSeries K₀ K).symm (PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (m + 1))) =
      PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (m + 1)) := by
    rw [← map_pow (algebraMap 𝒪[K₀] 𝒪[K]), ← PowerSeries.map_C]
    exact frobeniusPowerSeries_symm_map_algebraMap K₀ K (PowerSeries.C (π ^ (m + 1)))
  rw [hC]

/-- Successive iterates of `colemanStep` satisfy `π^{n+1} ∣ T^[n+1] g₀ - T^[n] g₀`. -/
theorem colemanStep_iterate_cauchy (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (n : ℕ) (g₀ : PowerSeries 𝒪[K]) :
    PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (n + 1)) ∣
      (colemanStep hπ hchar hcard f K)^[n + 1] g₀ -
        (colemanStep hπ hchar hcard f K)^[n] g₀ := by
  induction n with
  | zero =>
    rw [Function.iterate_one, Function.iterate_zero, id_eq, pow_one]
    obtain ⟨q, hq⟩ := colemanNorm_sub_frobeniusPowerSeries_mem hπ hchar hcard f K g₀
    refine ⟨(frobeniusPowerSeries K₀ K).symm q, ?_⟩
    have hsub : colemanStep hπ hchar hcard f K g₀ - g₀ =
        (frobeniusPowerSeries K₀ K).symm
          (colemanNorm hπ hchar hcard f K g₀ - frobeniusPowerSeries K₀ K g₀) := by
      rw [map_sub, AlgEquiv.symm_apply_apply, colemanStep_apply]
    rw [hsub, hq, map_mul]
    have hC : (frobeniusPowerSeries K₀ K).symm (PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π)) =
        PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π) := by
      rw [← PowerSeries.map_C]
      exact frobeniusPowerSeries_symm_map_algebraMap K₀ K (PowerSeries.C π)
    rw [hC]
  | succ n ih =>
    simpa only [← Function.iterate_succ_apply'] using
      dvd_colemanStep_sub_of_dvd hπ hchar hcard f K (Nat.le_add_left 1 n) ih

private lemma colemanStep_iterate_sub_dvd (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g₀ : PowerSeries 𝒪[K]) {m n : ℕ} (hmn : m ≤ n) :
    PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ m) ∣
      (colemanStep hπ hchar hcard f K)^[n] g₀ - (colemanStep hπ hchar hcard f K)^[m] g₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : (colemanStep hπ hchar hcard f K)^[m + (k + 1)] g₀ -
        (colemanStep hπ hchar hcard f K)^[m] g₀ =
        ((colemanStep hπ hchar hcard f K)^[m + k + 1] g₀ -
          (colemanStep hπ hchar hcard f K)^[m + k] g₀) +
        ((colemanStep hπ hchar hcard f K)^[m + k] g₀ -
          (colemanStep hπ hchar hcard f K)^[m] g₀) := by
      rw [Nat.add_assoc]; ring
    rw [heq]
    refine dvd_add ?_ ih
    have hpow : PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ m) ∣
        PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (m + k + 1)) := by
      rw [map_pow, map_pow]
      exact pow_dvd_pow _ (by omega)
    exact dvd_trans hpow (colemanStep_iterate_cauchy hπ hchar hcard f K (m + k) g₀)

private lemma exists_colemanFixedPoint_coeff (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g₀ : PowerSeries 𝒪[K]) (d : ℕ) :
    ∃ L : 𝒪[K], ∀ n : ℕ,
      PowerSeries.coeff d ((colemanStep hπ hchar hcard f K)^[n] g₀) ≡ L
        [SMOD (𝓂[K] ^ n • ⊤ : Submodule 𝒪[K] 𝒪[K])] := by
  have hcomp : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  refine isPrecomplete_iff.1 hcomp.toIsPrecomplete
    (fun n ↦ PowerSeries.coeff d ((colemanStep hπ hchar hcard f K)^[n] g₀)) fun {m n} hmn ↦ ?_
  have hπK : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) := TauCeti.IsUnramified.irreducible_algebraMap hπ
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, hπK.maximalIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hdvd := (PowerSeries.C_dvd_iff_dvd_coeff _ _).1
    (colemanStep_iterate_sub_dvd hπ hchar hcard f K g₀ hmn) d
  rw [map_sub] at hdvd
  simpa [dvd_sub_comm] using hdvd

/-- The unique `colemanStep`-fixed point congruent to `g₀ (mod π)`, constructed coefficientwise
from `IsAdicComplete 𝓂[K] 𝒪[K]`. -/
noncomputable def colemanFixedPoint (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g₀ : PowerSeries 𝒪[K]) :
    PowerSeries 𝒪[K] :=
  PowerSeries.mk fun d ↦
    Classical.choose (exists_colemanFixedPoint_coeff hπ hchar hcard f K g₀ d)

/-- Each iterate `T^[n] g₀` approximates `colemanFixedPoint g₀` modulo `π^{n+1}`. -/
theorem dvd_colemanFixedPoint_sub_iterate (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (n : ℕ) (g₀ : PowerSeries 𝒪[K]) :
    PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (n + 1)) ∣
      colemanFixedPoint hπ hchar hcard f K g₀ -
        (colemanStep hπ hchar hcard f K)^[n] g₀ := by
  have hπK : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) := TauCeti.IsUnramified.irreducible_algebraMap hπ
  have hsucc : PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (n + 1)) ∣
      colemanFixedPoint hπ hchar hcard f K g₀ -
        (colemanStep hπ hchar hcard f K)^[n + 1] g₀ := by
    rw [PowerSeries.C_dvd_iff_dvd_coeff]
    intro d
    have hspec := Classical.choose_spec
      (exists_colemanFixedPoint_coeff hπ hchar hcard f K g₀ d) (n + 1)
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at hspec
    rw [map_sub, colemanFixedPoint, PowerSeries.coeff_mk, dvd_sub_comm,
      ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hπK.maximalIdeal_eq]
    exact hspec
  have hsum := dvd_add hsucc (colemanStep_iterate_cauchy hπ hchar hcard f K n g₀)
  rwa [sub_add_sub_cancel] at hsum

/-- The iterates `(colemanStep)^[n] g₀` converge to `colemanFixedPoint g₀` in
`PowerSeries.WithPiTopology`. -/
theorem tendsto_colemanStep_iterate_colemanFixedPoint (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g₀ : PowerSeries 𝒪[K]) :
    Filter.Tendsto (fun n : ℕ ↦ (colemanStep hπ hchar hcard f K)^[n] g₀) Filter.atTop
      (𝓝 (colemanFixedPoint hπ hchar hcard f K g₀)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d s hs
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨γ, _, hγ⟩ := (IsValuativeTopology.hasBasis_nhds
    ((PowerSeries.coeff d (colemanFixedPoint hπ hchar hcard f K g₀) : 𝒪[K]) : K)).mem_iff.1 ht
  let πK : 𝒪[K] := algebraMap 𝒪[K₀] 𝒪[K] π
  obtain ⟨M, _, hM⟩ := exists_pow_valuation_lt_of_mem_maximalIdeal
    (algebraMap_mem_maximalIdeal hπ (K := K)) γ
  refine Filter.eventually_atTop.2 ⟨M, fun n hn ↦ hts (hγ ?_)⟩
  have hdvd := (PowerSeries.C_dvd_iff_dvd_coeff _ _).1
    (dvd_colemanFixedPoint_sub_iterate hπ hchar hcard f K n g₀) d
  obtain ⟨c, hc⟩ := dvd_trans (pow_dvd_pow πK (show M ≤ n + 1 by omega)) hdvd
  rw [map_sub] at hc
  dsimp only [Set.mem_ofPred_eq]
  have heq : ((PowerSeries.coeff d ((colemanStep hπ hchar hcard f K)^[n] g₀) : 𝒪[K]) : K) -
      ((PowerSeries.coeff d (colemanFixedPoint hπ hchar hcard f K g₀) : 𝒪[K]) : K) =
      -((πK ^ M * c : 𝒪[K]) : K) := by
    rw [← hc]
    simp
  rw [heq, Valuation.map_neg, Subring.coe_mul, map_mul, SubmonoidClass.coe_pow, map_pow]
  exact (mul_le_of_le_one_right zero_le c.2).trans_lt hM

omit [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Fact p.Prime] in
private lemma eq_of_forall_pow_dvd (hπ : Irreducible π) {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K]
    [TauCeti.IsUnramified K₀ K] {g₁ g₂ : PowerSeries 𝒪[K]}
    (h : ∀ n : ℕ, PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ n) ∣ g₁ - g₂) :
    g₁ = g₂ := by
  have hcomp : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  let _ := hcomp.toIsHausdorff
  have hπK : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) := TauCeti.IsUnramified.irreducible_algebraMap hπ
  refine PowerSeries.ext fun d ↦ sub_eq_zero.1 ?_
  refine IsHausdorff.haus' (I := 𝓂[K]) (M := 𝒪[K]) _ fun n ↦ ?_
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top]
  change _ ∈ (𝓂[K] ^ n : Ideal 𝒪[K])
  rw [hπK.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hd := (PowerSeries.C_dvd_iff_dvd_coeff _ _).1 (h n) d
  rwa [map_sub] at hd

/-- `colemanFixedPoint g₀` satisfies the Coleman fixed-point equation
`N_f(g_∞) = g_∞^φ`. -/
theorem colemanNorm_colemanFixedPoint (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g₀ : PowerSeries 𝒪[K]) :
    colemanNorm hπ hchar hcard f K (colemanFixedPoint hπ hchar hcard f K g₀) =
      frobeniusPowerSeries K₀ K (colemanFixedPoint hπ hchar hcard f K g₀) := by
  have hstep : colemanStep hπ hchar hcard f K (colemanFixedPoint hπ hchar hcard f K g₀) =
      colemanFixedPoint hπ hchar hcard f K g₀ := by
    refine eq_of_forall_pow_dvd hπ fun n ↦ ?_
    have hd1 := dvd_colemanStep_sub_of_dvd hπ hchar hcard f K (Nat.le_add_left 1 n)
      (dvd_colemanFixedPoint_sub_iterate hπ hchar hcard f K n g₀)
    rw [← Function.iterate_succ_apply' (colemanStep hπ hchar hcard f K) n g₀] at hd1
    have hd2 := dvd_colemanFixedPoint_sub_iterate hπ hchar hcard f K (n + 1) g₀
    have hdiff := dvd_sub hd1 hd2
    rw [sub_sub_sub_cancel_right] at hdiff
    exact dvd_trans (by rw [map_pow, map_pow]; exact pow_dvd_pow _ (by omega)) hdiff
  have h := congrArg (frobeniusPowerSeries K₀ K) hstep
  rwa [colemanStep_apply, AlgEquiv.apply_symm_apply] at h

/-- `colemanFixedPoint g₀` is a unit in `𝒪[K]⟦T⟧` if and only if `g₀` is a unit. -/
theorem isUnit_colemanFixedPoint_iff (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g₀ : PowerSeries 𝒪[K]) :
    IsUnit (colemanFixedPoint hπ hchar hcard f K g₀) ↔ IsUnit g₀ := by
  have hd0 := dvd_colemanFixedPoint_sub_iterate hπ hchar hcard f K 0 g₀
  rw [pow_one, Function.iterate_zero, id_eq] at hd0
  obtain ⟨q, hq⟩ := hd0
  have hπK : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) := TauCeti.IsUnramified.irreducible_algebraMap hπ
  have hres : IsLocalRing.residue 𝒪[K] (colemanFixedPoint hπ hchar hcard f K g₀).constantCoeff =
      IsLocalRing.residue 𝒪[K] g₀.constantCoeff := by
    have hc := congrArg PowerSeries.constantCoeff hq
    rw [map_sub, map_mul, PowerSeries.constantCoeff_C] at hc
    have hmem : (colemanFixedPoint hπ hchar hcard f K g₀).constantCoeff - g₀.constantCoeff ∈
        𝓂[K] := by
      rw [hc, hπK.maximalIdeal_eq, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    have hz := (IsLocalRing.residue_eq_zero_iff _).2 hmem
    rwa [map_sub, sub_eq_zero] at hz
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
    ← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.notMem_maximalIdeal,
    ← IsLocalRing.residue_eq_zero_iff, ← IsLocalRing.residue_eq_zero_iff, hres]

/-- The `colemanStep`-fixed point in the unit group `𝒪[K]⟦T⟧ˣ` congruent to `g₀ (mod π)`. -/
noncomputable def colemanFixedPointUnits (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g₀ : (PowerSeries 𝒪[K])ˣ) :
    (PowerSeries 𝒪[K])ˣ :=
  ((isUnit_colemanFixedPoint_iff hπ hchar hcard f K (g₀ : PowerSeries 𝒪[K])).2 g₀.isUnit).unit

/-- Underlying power series of `colemanFixedPointUnits ... g₀`. -/
@[simp]
theorem coe_colemanFixedPointUnits (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g₀ : (PowerSeries 𝒪[K])ˣ) :
    ((colemanFixedPointUnits hπ hchar hcard f K g₀ : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]) =
      colemanFixedPoint hπ hchar hcard f K (g₀ : PowerSeries 𝒪[K]) :=
  IsUnit.unit_spec _

/-- Uniqueness of solutions to `N_f(g) = g^φ` within a residue class modulo `π`. -/
theorem eq_of_colemanNorm_eq_frobeniusPowerSeries_of_dvd (hπ : Irreducible π)
    (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    {g₁ g₂ : PowerSeries 𝒪[K]}
    (hg₁ : colemanNorm hπ hchar hcard f K g₁ = frobeniusPowerSeries K₀ K g₁)
    (hg₂ : colemanNorm hπ hchar hcard f K g₂ = frobeniusPowerSeries K₀ K g₂)
    (hdvd : PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π) ∣ g₁ - g₂) :
    g₁ = g₂ := by
  have hstep₁ : colemanStep hπ hchar hcard f K g₁ = g₁ := by
    rw [colemanStep_apply, hg₁, AlgEquiv.symm_apply_apply]
  have hstep₂ : colemanStep hπ hchar hcard f K g₂ = g₂ := by
    rw [colemanStep_apply, hg₂, AlgEquiv.symm_apply_apply]
  have hall : ∀ n : ℕ, PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (n + 1)) ∣ g₁ - g₂ := by
    intro n
    induction n with
    | zero => simpa only [zero_add, pow_one] using hdvd
    | succ n ih =>
      have hc := dvd_colemanStep_sub_of_dvd hπ hchar hcard f K (Nat.le_add_left 1 n) ih
      rwa [hstep₁, hstep₂] at hc
  refine eq_of_forall_pow_dvd hπ fun n ↦ ?_
  exact dvd_trans (by rw [map_pow, map_pow]; exact pow_dvd_pow _ (Nat.le_succ n)) (hall n)

end IterationAndFixedPoint

/-! ### 3. `[c]_f`-equivariance of Coleman's norm operator -/

section Equivariance

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}

omit [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] in
private lemma constantCoeff_intertwineHom_map [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) {K : Type*} [Field K] [ValuativeRel K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] (a : 𝒪[K₀]) :
    ((f.intertwineHom f a).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, (f.intertwineHom f a).zero_constantCoeff, map_zero]

omit [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] in
private lemma subst_intertwineHom_map_mul [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) {K : Type*} [Field K] [ValuativeRel K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] (a b : 𝒪[K₀]) :
    ((f.intertwineHom f a).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])).subst
        ((f.intertwineHom f b).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) =
      (f.intertwineHom f (a * b)).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]) := by
  have hms : PowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
      ((f.intertwineHom f a).toPowerSeries.subst (f.intertwineHom f b).toPowerSeries) =
      ((f.intertwineHom f a).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])).subst
        ((f.intertwineHom f b).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) :=
    PowerSeries.map_subst (h := algebraMap 𝒪[K₀] 𝒪[K])
      (f.intertwineHom f b).hasSubst (f.intertwineHom f a).toPowerSeries
  rw [← hms]
  congr 1
  rw [← TauCeti.FormalGroupHom.comp_toPowerSeries, f.intertwineHom_comp]

omit [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] in
private noncomputable def intertwineAlgEquiv [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) (K : Type*) [Field K] [ValuativeRel K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] (c : 𝒪[K₀]ˣ) :
    PowerSeries 𝒪[K] ≃ₐ[𝒪[K]] PowerSeries 𝒪[K] :=
  let h : 𝒪[K₀] → PowerSeries 𝒪[K] := fun a ↦
    (f.intertwineHom f a).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
  let hhas : ∀ a, PowerSeries.HasSubst (h a) := fun a ↦
    .of_constantCoeff_zero' (constantCoeff_intertwineHom_map f a)
  have h1 : h 1 = PowerSeries.X := by
    dsimp [h]
    rw [f.intertwineHom_self_one, TauCeti.FormalGroupHom.id_toPowerSeries, PowerSeries.map_X]
  AlgEquiv.ofAlgHom (PowerSeries.substAlgHom (hhas c))
    (PowerSeries.substAlgHom (hhas ((c⁻¹ : 𝒪[K₀]ˣ) : 𝒪[K₀])))
    (by
      ext1 x
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
        PowerSeries.coe_substAlgHom]
      rw [PowerSeries.subst_comp_subst_apply (hhas ((c⁻¹ : 𝒪[K₀]ˣ) : 𝒪[K₀])) (hhas c),
        subst_intertwineHom_map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      change x.subst (h 1) = x
      rw [h1, PowerSeries.X_subst])
    (by
      ext1 x
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
        PowerSeries.coe_substAlgHom]
      rw [PowerSeries.subst_comp_subst_apply (hhas c) (hhas ((c⁻¹ : 𝒪[K₀]ˣ) : 𝒪[K₀])),
        subst_intertwineHom_map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      change x.subst (h 1) = x
      rw [h1, PowerSeries.X_subst])

omit [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] in
private lemma intertwineAlgEquiv_apply [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) (K : Type*) [Field K] [ValuativeRel K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] (c : 𝒪[K₀]ˣ) (x : PowerSeries 𝒪[K]) :
    intertwineAlgEquiv f K c x =
      x.subst ((f.intertwineHom f (c : 𝒪[K₀])).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) := by
  change PowerSeries.substAlgHom
    (.of_constantCoeff_zero' (constantCoeff_intertwineHom_map f (c : 𝒪[K₀]))) x = _
  rw [PowerSeries.coe_substAlgHom]

/-- For every unit `c : 𝒪[K₀]ˣ`, `colemanNorm` commutes with substitution by `[c]_f`. -/
theorem colemanNorm_subst_action_of_isUnit (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K]
    (c : 𝒪[K₀]ˣ) (g : PowerSeries 𝒪[K]) :
    colemanNorm hπ hchar hcard f K
        (g.subst ((f.intertwineHom f (c : 𝒪[K₀])).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))) =
      (colemanNorm hπ hchar hcard f K g).subst
        ((f.intertwineHom f (c : 𝒪[K₀])).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  let ι := algebraMap 𝒪[K₀] 𝒪[K]
  let h := (f.intertwineHom f (c : 𝒪[K₀])).toPowerSeries.map ι
  have hhas : PowerSeries.HasSubst h :=
    .of_constantCoeff_zero' (constantCoeff_intertwineHom_map f (c : 𝒪[K₀]))
  let σ := intertwineAlgEquiv f K c
  have hσ_apply : ∀ x : PowerSeries 𝒪[K], σ x = x.subst h := intertwineAlgEquiv_apply f K c
  let fK := f.toPowerSeries.map ι
  have hfK0 : fK.constantCoeff = 0 := map_algebraMap_f_constantCoeff f
  have hfKmod : PowerSeries.map (IsLocalRing.residue 𝒪[K]) fK = PowerSeries.X ^ (p ^ r) :=
    map_residue_map_algebraMap_f hπ f
  have hfK_comm : fK.subst h = h.subst fK := by
    have hm := congrArg (PowerSeries.map ι) (f.subst_intertwineHom f (c : 𝒪[K₀]))
    have hL := (PowerSeries.map_subst (h := ι)
      (f.intertwineHom f (c : 𝒪[K₀])).hasSubst f.toPowerSeries).symm
    have hR := (PowerSeries.map_subst (h := ι) f.hasSubst
      (f.intertwineHom f (c : 𝒪[K₀])).toPowerSeries).symm
    exact hL.trans (hm.trans hR.symm)
  let q := p ^ r
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos r
  let S := substSubalgebra fK hfK0
  let e : PowerSeries 𝒪[K] ≃ₐ[𝒪[K]] S := substSubalgebraEquiv hq hfK0 hfKmod
  let τ : S ≃ₐ[𝒪[K]] S := (e.symm.trans σ).trans e
  have hτ_coe : ∀ s : S, (τ s : PowerSeries 𝒪[K]) = σ (s : PowerSeries 𝒪[K]) := by
    intro s
    let a := e.symm s
    have ha : (s : PowerSeries 𝒪[K]) = a.subst fK := by
      rw [← substSubalgebraEquiv_apply hq hfK0 hfKmod]
      exact congrArg Subtype.val (e.apply_symm_apply s).symm
    change ((e (σ a) : S) : PowerSeries 𝒪[K]) = _
    rw [substSubalgebraEquiv_apply, ha, hσ_apply, hσ_apply,
      PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero hfK0) hhas, hfK_comm,
      ← PowerSeries.subst_comp_subst_apply hhas (.of_constantCoeff_zero hfK0)]
  have hτ_smul : ∀ (s : S) (x : PowerSeries 𝒪[K]), σ (s • x) = τ s • σ x := by
    intro s x
    change σ ((s : PowerSeries 𝒪[K]) * x) = (τ s : PowerSeries 𝒪[K]) * σ x
    rw [map_mul, hτ_coe]
  let b := substBasis hq hfK0 hfKmod
  have hli : LinearIndependent S (fun j : Fin q ↦ σ (b j)) := by
    rw [Fintype.linearIndependent_iff]
    intro k hk i
    have hsum : σ (∑ j : Fin q, τ.symm (k j) • b j) = 0 := by
      rw [map_sum]
      simpa only [hτ_smul, AlgEquiv.apply_symm_apply] using hk
    have hi0 := Fintype.linearIndependent_iff.1 b.linearIndependent _
      (σ.injective (by simpa only [map_zero] using hsum)) i
    simpa using congrArg τ hi0
  have hsp : ⊤ ≤ Submodule.span S (Set.range fun j : Fin q ↦ σ (b j)) := by
    intro y _
    have hsy := congrArg σ (b.sum_repr (σ.symm y)).symm
    rw [AlgEquiv.apply_symm_apply, map_sum] at hsy
    rw [hsy]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [hτ_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b' : Module.Basis (Fin q) S (PowerSeries 𝒪[K]) := Module.Basis.mk hli hsp
  have hb' : ∀ j : Fin q, b' j = σ (b j) := fun j ↦ by simp [b']
  have hmat : Algebra.leftMulMatrix b' (σ g) =
      τ.toRingHom.mapMatrix (Algebra.leftMulMatrix b g) := by
    refine Matrix.ext fun i j ↦ ?_
    have hj_rep : g * b j = ∑ r : Fin q, Algebra.leftMulMatrix b g r j • b r := by
      conv_lhs => rw [← b.sum_repr (g * b j)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    have hjσ := congrArg σ hj_rep
    rw [map_mul, ← hb' j, map_sum] at hjσ
    have hjσ' : σ g * b' j = ∑ r : Fin q, τ (Algebra.leftMulMatrix b g r j) • b' r := by
      rw [hjσ]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hτ_smul, hb' r]
    have hlhs : Algebra.leftMulMatrix b' (σ g) i j = b'.repr (σ g * b' j) i := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    rw [hlhs, hjσ', map_sum]
    have hsum_apply : ∀ (s : Finset (Fin q)) (fn : Fin q → (Fin q →₀ S)),
        (∑ x ∈ s, fn x) i = ∑ x ∈ s, fn x i := by
      intro s fn
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih,
          Finset.sum_insert ha]
    rw [hsum_apply]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hnorm : Algebra.norm S (σ g) = τ (Algebra.norm S g) := by
    rw [Algebra.norm_apply, Algebra.norm_apply, ← LinearMap.det_toMatrix b',
      ← LinearMap.det_toMatrix b, ← Algebra.leftMulMatrix_apply, ← Algebra.leftMulMatrix_apply,
      hmat]
    exact (RingHom.map_det τ.toRingHom (Algebra.leftMulMatrix b g)).symm
  have hcoleman : colemanNorm hπ hchar hcard f K (σ g) = e.symm (Algebra.norm S (σ g)) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact substSubalgebraEquiv_colemanNorm hπ hchar hcard f K (σ g)
  have hcoleman_g : colemanNorm hπ hchar hcard f K g = e.symm (Algebra.norm S g) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact substSubalgebraEquiv_colemanNorm hπ hchar hcard f K g
  rw [← hσ_apply g, ← hσ_apply (colemanNorm hπ hchar hcard f K g), hcoleman, hnorm, hcoleman_g]
  change e.symm (e (σ (e.symm (Algebra.norm S g)))) = σ (e.symm (Algebra.norm S g))
  rw [e.symm_apply_apply]

end Equivariance

end PaperLib.LubinTate
