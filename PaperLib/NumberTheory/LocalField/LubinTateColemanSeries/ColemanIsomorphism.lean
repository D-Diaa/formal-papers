module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.ColemanApproximation

/-!
# Coleman's Multiplicative Isomorphism for Lubin--Tate Division Towers

Over a finite unramified extension `K / K₀` of nonarchimedean local fields, a uniformizer
`π : 𝒪[K₀]` (`CharP 𝓀[K₀] p`, `Nat.card 𝓀[K₀] = p ^ r`), a Frobenius series `f ∈ 𝒪[K₀]⟦T⟧`,
and a Lubin--Tate division tower `T : LubinTateTower f Ω`, this module establishes Coleman's
fundamental isomorphism between Frobenius-norm-invariant power series and norm-compatible towers:

1. **Coleman submonoid, unit subgroup, and forward evaluation**:
   `colemanIntSubmonoid` and `colemanUnitSubgroup` are the canonical multiplicative submonoid and
   unit subgroup `{g // N_f g = g^φ}`, equipped with `colemanEvalIntHom`, `colemanEvalHom`,
   and the valuation-one characterization `isUnit_colemanIntSubmonoid_iff`.
2. **Isomorphisms and inverse Coleman series**:
   `colemanIsoInt` and `colemanIso` upgrade evaluation to multiplicative isomorphisms onto
   `NormCompatibleIntTower f K T` and `NormCompatibleTower f K T`, with inverses
   `colemanSeriesInt` and `colemanSeries` satisfying `(φ^{-(n+1)} Col_u)(v_{n+1}) = u_n`.
3. **Galois equivariance**:
   `colemanSeries_galoisAction` proves `Col_{σ • u} = Col_u ∘ [χ_{LT}(σ)]_f` for all
   `σ : Ω ≃ₐ[K] Ω`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LubinTate.colemanIntSubmonoid` and `PaperLib.LubinTate.colemanUnitSubgroup`: the
  multiplicative submonoid of `𝒪[K]⟦T⟧` and subgroup of `𝒪[K]⟦T⟧ˣ` consisting of power series
  `g` satisfying `N_f(g) = g^φ`.
* `PaperLib.LubinTate.colemanEvalIntHom` and `PaperLib.LubinTate.colemanEvalHom`: the forward
  Coleman evaluation homomorphisms sending `g` to `((φ^{-(n+1)} g)(v_{n+1}))_{n ≥ 0}` in
  `NormCompatibleIntTower f K T` and `NormCompatibleTower f K T`.
* `PaperLib.LubinTate.colemanIsoInt` and `PaperLib.LubinTate.colemanIso`: Coleman's
  multiplicative isomorphisms from `colemanIntSubmonoid` to `NormCompatibleIntTower f K T` and
  from `colemanUnitSubgroup` to `NormCompatibleTower f K T`.
* `PaperLib.LubinTate.colemanSeriesInt` and `PaperLib.LubinTate.colemanSeries`: the inverse
  Coleman series homomorphisms producing `Col_u` in `𝒪[K]⟦T⟧` and `𝒪[K]⟦T⟧ˣ`.

## Main results

* `PaperLib.LubinTate.isUnit_colemanIntSubmonoid_iff`: a series in `colemanIntSubmonoid` is a
  unit if and only if every evaluation `(φ^{-(n+1)} g)(v_{n+1})` has valuation `1`.
* `PaperLib.LubinTate.colemanEvalIntHom_injective`,
  `PaperLib.LubinTate.colemanEvalIntHom_surjective`,
  `PaperLib.LubinTate.colemanEvalHom_injective`, and
  `PaperLib.LubinTate.colemanEvalHom_surjective`: bijectivity of the forward evaluation
  homomorphisms.
* `PaperLib.LubinTate.colemanNorm_colemanSeriesInt`,
  `PaperLib.LubinTate.evalAtHom_colemanSeriesInt`,
  `PaperLib.LubinTate.eq_colemanSeriesInt_of_colemanNorm_eq`,
  `PaperLib.LubinTate.colemanNorm_colemanSeries`,
  `PaperLib.LubinTate.evalAtHom_colemanSeries`, and
  `PaperLib.LubinTate.eq_colemanSeries_coe_of_colemanNorm_eq`: norm-invariance, division-tower
  evaluation, and uniqueness characterizations of `colemanSeriesInt` and `colemanSeries`.
* `PaperLib.LubinTate.colemanSeries_galoisAction`: Galois equivariance
  `Col_{σ • u} = Col_u ∘ [χ_{LT}(σ)]_f` for every `σ : Ω ≃ₐ[K] Ω`.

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

/-! ### 1. Coleman submonoid, unit subgroup, and forward evaluation homomorphisms -/

section SubgroupsAndEvaluation

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}

/-- The multiplicative submonoid of power series `g ∈ 𝒪[K]⟦T⟧` satisfying `N_f(g) = g^φ`. -/
def colemanIntSubmonoid (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    Submonoid (PowerSeries 𝒪[K]) where
  carrier := {g | colemanNorm hπ hchar hcard f K g = frobeniusPowerSeries K₀ K g}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]

/-- Membership characterization for `colemanIntSubmonoid`. -/
@[simp]
theorem mem_colemanIntSubmonoid (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (g : PowerSeries 𝒪[K]) :
    g ∈ colemanIntSubmonoid hπ hchar hcard f K ↔
      colemanNorm hπ hchar hcard f K g = frobeniusPowerSeries K₀ K g := Iff.rfl

/-- The multiplicative subgroup of unit power series `u ∈ 𝒪[K]⟦T⟧ˣ` satisfying `N_f(u) = u^φ`. -/
def colemanUnitSubgroup (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    Subgroup (PowerSeries 𝒪[K])ˣ where
  carrier := {u | colemanNorm hπ hchar hcard f K (u : PowerSeries 𝒪[K]) =
    frobeniusPowerSeries K₀ K (u : PowerSeries 𝒪[K])}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at ha hb ⊢
    rw [ha, hb]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h1 : colemanNorm hπ hchar hcard f K (a : PowerSeries 𝒪[K]) *
        colemanNorm hπ hchar hcard f K ((a⁻¹ : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h2 : frobeniusPowerSeries K₀ K (a : PowerSeries 𝒪[K]) *
        frobeniusPowerSeries K₀ K ((a⁻¹ : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hu : IsUnit (frobeniusPowerSeries K₀ K (a : PowerSeries 𝒪[K])) :=
      a.isUnit.map (frobeniusPowerSeries K₀ K).toRingHom.toMonoidHom
    refine hu.mul_left_cancel ?_
    rw [h2, ← ha]
    exact h1

/-- Membership characterization for `colemanUnitSubgroup`. -/
@[simp]
theorem mem_colemanUnitSubgroup (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (u : (PowerSeries 𝒪[K])ˣ) :
    u ∈ colemanUnitSubgroup hπ hchar hcard f K ↔
      colemanNorm hπ hchar hcard f K (u : PowerSeries 𝒪[K]) =
        frobeniusPowerSeries K₀ K (u : PowerSeries 𝒪[K]) := Iff.rfl

/-- The forward Coleman evaluation homomorphism `colemanIntSubmonoid →* NormCompatibleIntTower`,
sending `g` to `((φ^{-(n+1)} g)(v_{n+1}))_{n ≥ 0}`. -/
noncomputable def colemanEvalIntHom (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) :
    colemanIntSubmonoid hπ hchar hcard f K →* NormCompatibleIntTower f K T where
  toFun g :=
    { val := fun n ↦
        evalDivisionFieldInt K T n ((frobeniusPowerSeries K₀ K).symm^[n + 1] (g : PowerSeries 𝒪[K]))
      mem_integerRing := fun n ↦ evalDivisionFieldInt_mem_integerRing K T n _
      norm_succ := fun n ↦ by
        intro _
        have hcol : colemanNorm hπ hchar hcard f K
            ((frobeniusPowerSeries K₀ K).symm^[n + 2] (g : PowerSeries 𝒪[K])) =
            (frobeniusPowerSeries K₀ K).symm^[n + 1] (g : PowerSeries 𝒪[K]) := by
          rw [colemanNorm_iterate_frobenius_symm, (mem_colemanIntSubmonoid _ _ _ _ _ _).1 g.2,
            Function.iterate_succ_apply (frobeniusPowerSeries K₀ K).symm,
            AlgEquiv.symm_apply_apply]
        rw [evalDivisionFieldInt_norm_succ hπ hchar hcard f K T n _, hcol] }
  map_one' := by
    apply NormCompatibleIntTower.ext
    funext n
    simp
  map_mul' a b := by
    apply NormCompatibleIntTower.ext
    funext n
    simp only [NormCompatibleIntTower.mul_val, Submonoid.coe_mul]
    rw [frobeniusPowerSeries_iterate_mul, evalDivisionFieldInt_mul]

/-- Explicit expression for the `n`-th component of `colemanEvalIntHom` via `evalAtHom`. -/
theorem colemanEvalIntHom_val_eq (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (g : colemanIntSubmonoid hπ hchar hcard f K) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))] :
    (colemanEvalIntHom hπ hchar hcard f K T g).val n =
      ((evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1))
        ((frobeniusPowerSeries K₀ K).symm^[n + 1] (g : PowerSeries 𝒪[K])) :
        𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1)) :=
  evalDivisionFieldInt_eq K T n _

/-- A Frobenius-invariant power series `g ∈ colemanIntSubmonoid` is a unit if and only if every
evaluation `(φ^{-(n+1)} g)(v_{n+1})` has valuation `1`. -/
theorem isUnit_colemanIntSubmonoid_iff (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (g : colemanIntSubmonoid hπ hchar hcard f K) :
    IsUnit (g : PowerSeries 𝒪[K]) ↔
      ∀ n : ℕ, valuation Ω (((colemanEvalIntHom hπ hchar hcard f K T g).val n :
        divisionField K T (n + 1)) : Ω) = 1 := by
  constructor
  · intro hg n
    refine withDivisionFieldInstances K T (n + 1) fun [ValuativeRel _] [TopologicalSpace _]
        [IsNonarchimedeanLocalField _] [ValuativeExtension K _] [ValuativeExtension K₀ _]
        [ValuativeExtension _ Ω] ↦ ?_
    rw [colemanEvalIntHom_val_eq]
    have hpow : IsUnit ((frobeniusPowerSeries K₀ K).symm^[n + 1] (g : PowerSeries 𝒪[K])) := by
      induction (n + 1) with
      | zero => exact hg
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact ih.map (frobeniusPowerSeries K₀ K).symm
    have hunit : IsUnit (evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1))
        ((frobeniusPowerSeries K₀ K).symm^[n + 1] (g : PowerSeries 𝒪[K]))) :=
      hpow.map _
    have hval1 : valuation (divisionField K T (n + 1))
        ((evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
          (divisionFieldGen_mem_maximalIdeal K T (n + 1))
          ((frobeniusPowerSeries K₀ K).symm^[n + 1] (g : PowerSeries 𝒪[K])) :
          𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1)) = 1 :=
      (Valuation.integer.integers (valuation (divisionField K T (n + 1)))).valuation_unit
        hunit.unit
    have hle : valuation Ω
        (algebraMap (divisionField K T (n + 1)) Ω
          ((evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
            (divisionFieldGen_mem_maximalIdeal K T (n + 1))
            ((frobeniusPowerSeries K₀ K).symm^[n + 1] (g : PowerSeries 𝒪[K])) :
            𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1))) ≤ 1 :=
      (ValuativeExtension.valuation_algebraMap_le_one_iff
        (A := divisionField K T (n + 1)) (B := Ω) _).2 hval1.le
    have hge : 1 ≤ valuation Ω
        (algebraMap (divisionField K T (n + 1)) Ω
          ((evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
            (divisionFieldGen_mem_maximalIdeal K T (n + 1))
            ((frobeniusPowerSeries K₀ K).symm^[n + 1] (g : PowerSeries 𝒪[K])) :
            𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1))) := by
      rw [← map_one (valuation Ω), ← (valuation Ω).vle_iff_le]
      change algebraMap (divisionField K T (n + 1)) Ω 1 ≤ᵥ _
      rw [ValuativeExtension.vle_iff_vle (A := divisionField K T (n + 1)) (B := Ω),
        (valuation (divisionField K T (n + 1))).vle_iff_le, map_one, hval1]
    exact le_antisymm hle hge
  · intro hval
    have h0 := hval 0
    refine withDivisionFieldInstances K T 1 fun [ValuativeRel _] [TopologicalSpace _]
        [IsNonarchimedeanLocalField _] [ValuativeExtension K _] [ValuativeExtension K₀ _]
        [ValuativeExtension _ Ω] ↦ ?_
    rw [colemanEvalIntHom_val_eq] at h0
    let L₁ := divisionField K T 1
    let g1 := (frobeniusPowerSeries K₀ K).symm (g : PowerSeries 𝒪[K])
    have hev_unit : IsUnit (evalAtHom (R := 𝒪[K]) (L := L₁)
        (divisionFieldGen_mem_maximalIdeal K T 1) g1) := by
      have hge : 1 ≤ valuation L₁ ((evalAtHom (R := 𝒪[K]) (L := L₁)
          (divisionFieldGen_mem_maximalIdeal K T 1) g1 : 𝒪[L₁]) : L₁) := by
        rw [← map_one (valuation L₁), ← (valuation L₁).vle_iff_le]
        have hv := (ValuativeExtension.vle_iff_vle (A := L₁) (B := Ω)
          (a := (1 : L₁)) (b := ((evalAtHom (R := 𝒪[K]) (L := L₁)
            (divisionFieldGen_mem_maximalIdeal K T 1) g1 : 𝒪[L₁]) : L₁))).symm
        rw [map_one] at hv
        change (1 : L₁) ≤ᵥ _
        rw [hv, (valuation Ω).vle_iff_le, map_one]
        exact le_of_eq h0.symm
      have hle : valuation L₁ ((evalAtHom (R := 𝒪[K]) (L := L₁)
          (divisionFieldGen_mem_maximalIdeal K T 1) g1 : 𝒪[L₁]) : L₁) ≤ 1 :=
        (evalAtHom (R := 𝒪[K]) (L := L₁) (divisionFieldGen_mem_maximalIdeal K T 1) g1).2
      exact (Valuation.integer.integers (valuation L₁)).isUnit_iff_valuation_eq_one.2
        (le_antisymm hle hge)
    have hconst : evalAtHom (R := 𝒪[K]) (L := L₁) (divisionFieldGen_mem_maximalIdeal K T 1) g1 -
        algebraMap 𝒪[K] 𝒪[L₁] g1.constantCoeff ∈ 𝓂[L₁] := by
      have hg1 : g1 = PowerSeries.C g1.constantCoeff + PowerSeries.X * shiftQuot g1 :=
        eq_add_of_sub_eq' (PowerSeries.sub_const_eq_X_mul_shift g1)
      have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
      have hg1' := congrArg (evalAtHom (R := 𝒪[K]) (L := L₁)
        (divisionFieldGen_mem_maximalIdeal K T 1)) hg1
      rw [map_add, map_mul, evalAtHom_X, PowerSeries.C_eq_algebraMap, AlgHom.commutes] at hg1'
      rw [hg1', add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (divisionFieldGen_mem_maximalIdeal K T 1)
    have hnotmem : algebraMap 𝒪[K] 𝒪[L₁] g1.constantCoeff ∉ 𝓂[L₁] := by
      intro hm
      have hmem := Ideal.add_mem 𝓂[L₁] hconst hm
      rw [sub_add_cancel] at hmem
      exact IsLocalRing.notMem_maximalIdeal.2 hev_unit hmem
    have hunit1 : IsUnit g1.constantCoeff := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmK
      apply hnotmem
      refine (valuation L₁).mem_maximalIdeal_iff.2 ?_
      have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
      change valuation L₁ (algebraMap K L₁ (g1.constantCoeff : K)) < 1
      rw [ValuativeExtension.valuation_algebraMap_lt_one_iff]
      exact (valuation K).mem_maximalIdeal_iff.1 hmK
    have hc_eq : g1.constantCoeff =
        (unramifiedFrobenius K₀ K).symm (g : PowerSeries 𝒪[K]).constantCoeff := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_frobeniusPowerSeries_symm,
        PowerSeries.coeff_zero_eq_constantCoeff]
    rw [hc_eq] at hunit1
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hunit0 := hunit1.map (unramifiedFrobenius K₀ K).toRingHom
    simpa using hunit0

end SubgroupsAndEvaluation

/-! ### 2. Coleman isomorphisms, inverse series, and Galois equivariance -/

section ColemanIsomorphismMain

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}

/-- Injectivity of `colemanEvalIntHom`. -/
theorem colemanEvalIntHom_injective (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) :
    Function.Injective (colemanEvalIntHom hπ hchar hcard f K T) := by
  intro a b hab
  apply Subtype.ext
  refine eq_of_forall_evalAtHom_frobenius_eq hπ hchar hcard f K T fun n ↦ ?_
  intro _ _ _ _ _
  apply Subtype.ext
  have hn := congrArg (fun z : NormCompatibleIntTower f K T ↦ z.val n) hab
  rw [colemanEvalIntHom_val_eq, colemanEvalIntHom_val_eq] at hn
  exact hn

/-- Surjectivity of `colemanEvalIntHom`. -/
theorem colemanEvalIntHom_surjective (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) :
    Function.Surjective (colemanEvalIntHom hπ hchar hcard f K T) := by
  intro u
  refine ⟨⟨colemanApproxSeries hπ hchar hcard f K T u,
    colemanNorm_colemanApproxSeries hπ hchar hcard f K T u⟩, ?_⟩
  apply NormCompatibleIntTower.ext
  funext n
  exact evalDivisionFieldInt_colemanApproxSeries hπ hchar hcard f K T u n

/-- Coleman's multiplicative isomorphism `colemanIntSubmonoid ≃* NormCompatibleIntTower` on
integral Frobenius-invariant power series. -/
noncomputable def colemanIsoInt (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) :
    colemanIntSubmonoid hπ hchar hcard f K ≃* NormCompatibleIntTower f K T :=
  MulEquiv.ofBijective (colemanEvalIntHom hπ hchar hcard f K T)
    ⟨colemanEvalIntHom_injective hπ hchar hcard f K T,
     colemanEvalIntHom_surjective hπ hchar hcard f K T⟩

/-- The inverse Coleman series homomorphism `NormCompatibleIntTower →* 𝒪[K]⟦T⟧`. -/
noncomputable def colemanSeriesInt (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) :
    NormCompatibleIntTower f K T →* PowerSeries 𝒪[K] :=
  (colemanIntSubmonoid hπ hchar hcard f K).subtype.comp
    (colemanIsoInt hπ hchar hcard f K T).symm.toMonoidHom

/-- The inverse integral Coleman series `colemanSeriesInt u` satisfies `N_f(Col_u) = Col_u^φ`. -/
theorem colemanNorm_colemanSeriesInt (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) :
    colemanNorm hπ hchar hcard f K (colemanSeriesInt hπ hchar hcard f K T u) =
      frobeniusPowerSeries K₀ K (colemanSeriesInt hπ hchar hcard f K T u) :=
  ((colemanIsoInt hπ hchar hcard f K T).symm u).2

/-- Evaluating `φ^{-(n+1)}(colemanSeriesInt u)` at `v_{n+1}` recovers `u.val n`. -/
theorem evalAtHom_colemanSeriesInt (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleIntTower f K T) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))] :
    ((evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
      (divisionFieldGen_mem_maximalIdeal K T (n + 1))
      ((frobeniusPowerSeries K₀ K).symm^[n + 1]
        (colemanSeriesInt hπ hchar hcard f K T u)) :
      𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1)) = u.val n := by
  have heq : colemanEvalIntHom hπ hchar hcard f K T
      ((colemanIsoInt hπ hchar hcard f K T).symm u) = u :=
    (colemanIsoInt hπ hchar hcard f K T).apply_symm_apply u
  have hn := congrArg (fun z : NormCompatibleIntTower f K T ↦ z.val n) heq
  rw [colemanEvalIntHom_val_eq] at hn
  exact hn

/-- Uniqueness of `colemanSeriesInt u` among Frobenius-norm-invariant series evaluating to `u`. -/
theorem eq_colemanSeriesInt_of_colemanNorm_eq (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) {u : NormCompatibleIntTower f K T} {g : PowerSeries 𝒪[K]}
    (hg : colemanNorm hπ hchar hcard f K g = frobeniusPowerSeries K₀ K g)
    (hev : ∀ n : ℕ,
      ∀ [ValuativeRel ↥(divisionField K T (n + 1))]
        [TopologicalSpace ↥(divisionField K T (n + 1))]
        [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
        [ValuativeExtension K ↥(divisionField K T (n + 1))]
        [ValuativeExtension K₀ ↥(divisionField K T (n + 1))],
      ((evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1))
        ((frobeniusPowerSeries K₀ K).symm^[n + 1] g) :
        𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1)) = u.val n) :
    g = colemanSeriesInt hπ hchar hcard f K T u := by
  have heq : colemanEvalIntHom hπ hchar hcard f K T ⟨g, hg⟩ = u := by
    apply NormCompatibleIntTower.ext
    funext n
    refine withDivisionFieldInstances K T (n + 1) fun [ValuativeRel _] [TopologicalSpace _]
        [IsNonarchimedeanLocalField _] [ValuativeExtension K _] [ValuativeExtension K₀ _] _ ↦ ?_
    rw [colemanEvalIntHom_val_eq]
    exact hev n
  have hinj := (colemanIsoInt hπ hchar hcard f K T).injective
    (heq.trans ((colemanIsoInt hπ hchar hcard f K T).apply_symm_apply u).symm)
  exact congrArg Subtype.val hinj

/-- The forward unit Coleman evaluation homomorphism `colemanUnitSubgroup →* NormCompatibleTower`,
sending a unit series `g` to `((φ^{-(n+1)} g)(v_{n+1}))_{n ≥ 0}`. -/
noncomputable def colemanEvalHom (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) :
    colemanUnitSubgroup hπ hchar hcard f K →* NormCompatibleTower f K T where
  toFun g :=
    let gInt : colemanIntSubmonoid hπ hchar hcard f K :=
      ⟨((g : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]), g.2⟩
    have hval := (isUnit_colemanIntSubmonoid_iff hπ hchar hcard f K T gInt).1
      (g : (PowerSeries 𝒪[K])ˣ).isUnit
    { val := fun n ↦ Units.mk0 ((colemanEvalIntHom hπ hchar hcard f K T gInt).val n) fun h0 ↦ by
        have hv := hval n
        rw [h0, ZeroMemClass.coe_zero, map_zero] at hv
        exact zero_ne_one hv
      valuation_eq_one := fun n ↦ hval n
      norm_succ := fun n ↦ by
        intro _
        exact (colemanEvalIntHom hπ hchar hcard f K T gInt).norm_succ n }
  map_one' := by
    apply NormCompatibleTower.ext
    funext n
    apply Units.ext
    have h1 := congrArg (fun z : NormCompatibleIntTower f K T ↦ z.val n)
      (colemanEvalIntHom hπ hchar hcard f K T).map_one
    exact h1
  map_mul' a b := by
    apply NormCompatibleTower.ext
    funext n
    apply Units.ext
    have hm := congrArg (fun z : NormCompatibleIntTower f K T ↦ z.val n)
      ((colemanEvalIntHom hπ hchar hcard f K T).map_mul
        ⟨((a : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]), a.2⟩
        ⟨((b : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]), b.2⟩)
    exact hm

/-- Compatibility of `colemanEvalHom` and `colemanEvalIntHom` under `toIntTower`. -/
@[simp]
theorem toIntTower_colemanEvalHom (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (g : colemanUnitSubgroup hπ hchar hcard f K) :
    (colemanEvalHom hπ hchar hcard f K T g).toIntTower =
      colemanEvalIntHom hπ hchar hcard f K T
        ⟨((g : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]),
          (mem_colemanIntSubmonoid hπ hchar hcard f K _).2
            ((mem_colemanUnitSubgroup hπ hchar hcard f K _).1 g.2)⟩ := by
  apply NormCompatibleIntTower.ext
  rfl

/-- Explicit expression for the `n`-th component of `colemanEvalHom` via `evalAtHom`. -/
theorem colemanEvalHom_val_coe (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (g : colemanUnitSubgroup hπ hchar hcard f K) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))] :
    ((colemanEvalHom hπ hchar hcard f K T g).val n : divisionField K T (n + 1)) =
      ((evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1))
        ((frobeniusPowerSeries K₀ K).symm^[n + 1]
          ((g : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K])) :
        𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1)) :=
  colemanEvalIntHom_val_eq hπ hchar hcard f K T
    ⟨((g : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]),
      (mem_colemanIntSubmonoid hπ hchar hcard f K _).2
        ((mem_colemanUnitSubgroup hπ hchar hcard f K _).1 g.2)⟩ n

/-- Injectivity of `colemanEvalHom`. -/
theorem colemanEvalHom_injective (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) :
    Function.Injective (colemanEvalHom hπ hchar hcard f K T) := by
  intro a b hab
  have hint := congrArg NormCompatibleTower.toIntTower hab
  rw [toIntTower_colemanEvalHom, toIntTower_colemanEvalHom] at hint
  have hsub := colemanEvalIntHom_injective hπ hchar hcard f K T hint
  exact Subtype.ext (Units.ext (congrArg Subtype.val hsub))

/-- Surjectivity of `colemanEvalHom`. -/
theorem colemanEvalHom_surjective (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) :
    Function.Surjective (colemanEvalHom hπ hchar hcard f K T) := by
  intro u
  let gInt := (colemanIsoInt hπ hchar hcard f K T).symm u.toIntTower
  have hInt : colemanEvalIntHom hπ hchar hcard f K T gInt = u.toIntTower :=
    (colemanIsoInt hπ hchar hcard f K T).apply_symm_apply u.toIntTower
  have hunit : IsUnit (gInt : PowerSeries 𝒪[K]) := by
    rw [isUnit_colemanIntSubmonoid_iff hπ hchar hcard f K T gInt]
    intro n
    have hn := congrArg (fun z : NormCompatibleIntTower f K T ↦ z.val n) hInt
    rw [hn]
    exact u.valuation_eq_one n
  let gUnit : colemanUnitSubgroup hπ hchar hcard f K :=
    ⟨hunit.unit, (mem_colemanUnitSubgroup hπ hchar hcard f K _).2 <| by
      simpa only [IsUnit.unit_spec] using (mem_colemanIntSubmonoid hπ hchar hcard f K _).1 gInt.2⟩
  have hg_eq : (⟨((gUnit : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]),
      (mem_colemanIntSubmonoid hπ hchar hcard f K _).2
        ((mem_colemanUnitSubgroup hπ hchar hcard f K _).1 gUnit.2)⟩ :
      colemanIntSubmonoid hπ hchar hcard f K) = gInt :=
    Subtype.ext hunit.unit_spec
  refine ⟨gUnit, ?_⟩
  apply NormCompatibleTower.ext
  funext n
  apply Units.ext
  have h1 : ((colemanEvalHom hπ hchar hcard f K T gUnit).val n : divisionField K T (n + 1)) =
      (colemanEvalIntHom hπ hchar hcard f K T gInt).val n := by
    change (colemanEvalIntHom hπ hchar hcard f K T
      ⟨((gUnit : (PowerSeries 𝒪[K])ˣ) : PowerSeries 𝒪[K]), _⟩).val n = _
    rw [hg_eq]
  exact h1.trans (congrArg (fun z : NormCompatibleIntTower f K T ↦ z.val n) hInt)

/-- Coleman's multiplicative isomorphism `colemanUnitSubgroup ≃* NormCompatibleTower` on unit
Frobenius-invariant power series. -/
noncomputable def colemanIso (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) :
    colemanUnitSubgroup hπ hchar hcard f K ≃* NormCompatibleTower f K T :=
  MulEquiv.ofBijective (colemanEvalHom hπ hchar hcard f K T)
    ⟨colemanEvalHom_injective hπ hchar hcard f K T,
     colemanEvalHom_surjective hπ hchar hcard f K T⟩

/-- The inverse Coleman series homomorphism `NormCompatibleTower →* 𝒪[K]⟦T⟧ˣ`. -/
noncomputable def colemanSeries (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) :
    NormCompatibleTower f K T →* (PowerSeries 𝒪[K])ˣ :=
  (colemanUnitSubgroup hπ hchar hcard f K).subtype.comp
    (colemanIso hπ hchar hcard f K T).symm.toMonoidHom

/-- The inverse unit Coleman series `colemanSeries u` satisfies `N_f(Col_u) = Col_u^φ`. -/
theorem colemanNorm_colemanSeries (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleTower f K T) :
    colemanNorm hπ hchar hcard f K (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]) =
      frobeniusPowerSeries K₀ K (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]) :=
  ((colemanIso hπ hchar hcard f K T).symm u).2

/-- Evaluating `φ^{-(n+1)}(colemanSeries u)` at `v_{n+1}` recovers `u.val n`. -/
theorem evalAtHom_colemanSeries (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleTower f K T) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))] :
    ((evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
      (divisionFieldGen_mem_maximalIdeal K T (n + 1))
      ((frobeniusPowerSeries K₀ K).symm^[n + 1]
        (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K])) :
      𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1)) =
      (u.val n : divisionField K T (n + 1)) := by
  have heq : colemanEvalHom hπ hchar hcard f K T
      ((colemanIso hπ hchar hcard f K T).symm u) = u :=
    (colemanIso hπ hchar hcard f K T).apply_symm_apply u
  have hn := congrArg (fun z : NormCompatibleTower f K T ↦ (z.val n : divisionField K T (n + 1)))
    heq
  rw [colemanEvalHom_val_coe] at hn
  exact hn

/-- Coercing `colemanSeries u` to `𝒪[K]⟦T⟧` agrees with `colemanSeriesInt u.toIntTower`. -/
theorem coe_colemanSeries_eq_colemanSeriesInt (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) (u : NormCompatibleTower f K T) :
    (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]) =
      colemanSeriesInt hπ hchar hcard f K T u.toIntTower := by
  refine eq_colemanSeriesInt_of_colemanNorm_eq hπ hchar hcard f K T (u := u.toIntTower)
    (colemanNorm_colemanSeries hπ hchar hcard f K T u) fun n ↦ ?_
  intro _ _ _ _ _
  exact evalAtHom_colemanSeries hπ hchar hcard f K T u n

/-- Uniqueness of `colemanSeries u` among Frobenius-norm-invariant series evaluating to `u`. -/
theorem eq_colemanSeries_coe_of_colemanNorm_eq (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) {u : NormCompatibleTower f K T} {g : PowerSeries 𝒪[K]}
    (hg : colemanNorm hπ hchar hcard f K g = frobeniusPowerSeries K₀ K g)
    (hev : ∀ n : ℕ,
      ∀ [ValuativeRel ↥(divisionField K T (n + 1))]
        [TopologicalSpace ↥(divisionField K T (n + 1))]
        [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
        [ValuativeExtension K ↥(divisionField K T (n + 1))]
        [ValuativeExtension K₀ ↥(divisionField K T (n + 1))],
      ((evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1))
        ((frobeniusPowerSeries K₀ K).symm^[n + 1] g) :
        𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1)) =
        (u.val n : divisionField K T (n + 1))) :
    g = (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]) := by
  rw [coe_colemanSeries_eq_colemanSeriesInt]
  exact eq_colemanSeriesInt_of_colemanNorm_eq hπ hchar hcard f K T hg hev

/-- Galois equivariance of the Coleman series: for every `σ : Ω ≃ₐ[K] Ω` and
`u : NormCompatibleTower f K T`, `Col_{σ • u} = Col_u ∘ [χ_{LT}(σ)]_f`. -/
theorem colemanSeries_galoisAction (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω]
    [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω)
    (σ : Ω ≃ₐ[K] Ω) (u : NormCompatibleTower f K T) :
    (colemanSeries hπ hchar hcard f K T
        (NormCompatibleTower.galoisAction hπ hchar hcard σ u) : PowerSeries 𝒪[K]) =
      PowerSeries.subst
        (((FormalGroupLubinTate.ofFrobeniusSeries f).action
          (lubinTateTowerChar K T hπ hchar hcard σ : 𝒪[K₀])).toPowerSeries.map
            (algebraMap 𝒪[K₀] 𝒪[K]))
        (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]) := by
  let a : 𝒪[K₀]ˣ := lubinTateTowerChar K T hπ hchar hcard σ
  let act₀ : PowerSeries 𝒪[K₀] :=
    ((FormalGroupLubinTate.ofFrobeniusSeries f).action (a : 𝒪[K₀])).toPowerSeries
  let act : PowerSeries 𝒪[K] := act₀.map (algebraMap 𝒪[K₀] 𝒪[K])
  have hact0 : act₀.constantCoeff = 0 :=
    ((FormalGroupLubinTate.ofFrobeniusSeries f).action (a : 𝒪[K₀])).zero_constantCoeff
  have hact : act.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hact0, map_zero]
  let g : PowerSeries 𝒪[K] := (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K])
  refine (eq_colemanSeries_coe_of_colemanNorm_eq hπ hchar hcard f K T ?_ fun n ↦ ?_).symm
  · change colemanNorm hπ hchar hcard f K (g.subst act) =
      frobeniusPowerSeries K₀ K (g.subst act)
    have hact_eq : act₀ = (f.intertwineHom f (a : 𝒪[K₀])).toPowerSeries := rfl
    rw [show act = (f.intertwineHom f (a : 𝒪[K₀])).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
        from congrArg (PowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) hact_eq,
      colemanNorm_subst_action_of_isUnit hπ hchar hcard f K a g,
      colemanNorm_colemanSeries hπ hchar hcard f K T u]
    rw [← show act = (f.intertwineHom f (a : 𝒪[K₀])).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
        from congrArg (PowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) hact_eq,
      frobeniusPowerSeries_subst K₀ K g hact, frobeniusPowerSeries_map_algebraMap K₀ K act₀]
  · intro _ _ _ _ _
    let L := divisionField K T (n + 1)
    have _ : Module.Finite K L := finite_divisionField K T (n + 1)
    have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T (n + 1)
    have _ : ValuativeExtension L Ω := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L
    have _ : IsScalarTower 𝒪[K₀] 𝒪[K] L := IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[L] L,
        IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[K] 𝒪[L],
        ← IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L]
    have _ : Normal K L := (isGalois_divisionField hπ hchar hcard f K T (n + 1)).to_normal
    let σn : L ≃ₐ[K] L := σ.restrictNormal L
    let hv := divisionFieldGen_mem_maximalIdeal K T (n + 1)
    have hev_act : evalAtHom (R := 𝒪[K]) (L := L) hv act =
        σn • divisionFieldGen K T (n + 1) := by
      have hm : evalAtHom (R := 𝒪[K]) (L := L) hv act =
          evalAtHom (R := 𝒪[K₀]) (L := L) hv act₀ :=
        evalAtHom_map hv act₀
      have htor : evalAtHom (R := 𝒪[K₀]) (L := L) hv act₀ =
          torsionPoint f K T (n + 1) (a : 𝒪[K₀]) := rfl
      rw [hm, htor]
      apply Subtype.ext
      apply Subtype.val_injective
      rw [AlgEquiv.coe_smul_integerRing]
      change _ = algebraMap L Ω (σn (divisionFieldGen K T (n + 1) : L))
      rw [AlgEquiv.restrictNormal_commutes σ L]
      change _ = σ ((divisionFieldGen K T (n + 1) : L) : Ω)
      rw [lubinTateTowerChar_smul_divisionFieldGen K T hπ hchar hcard σ (n + 1)]
    have hsubst_eval : evalAtHom (R := 𝒪[K]) (L := L) hv
        ((frobeniusPowerSeries K₀ K).symm^[n + 1] (g.subst act)) =
        σn • evalAtHom (R := 𝒪[K]) (L := L) hv
          ((frobeniusPowerSeries K₀ K).symm^[n + 1] g) := by
      rw [frobeniusPowerSeries_iterate_subst K (n + 1) g hact0,
        evalAtHom_subst hv hact,
        evalAtHom_congr _ (smul_mem_maximalIdeal_of_mem σn hv) hev_act,
        ← evalAtHom_smul_algEquiv σn hv]
    apply Subtype.val_injective
    have h_lhs : (((evalAtHom (R := 𝒪[K]) (L := L) hv
        ((frobeniusPowerSeries K₀ K).symm^[n + 1] (g.subst act)) : 𝒪[L]) : L) : Ω) =
        σ ((u.val n : L) : Ω) := by
      rw [congrArg (fun z : 𝒪[L] ↦ ((z : L) : Ω)) hsubst_eval,
        AlgEquiv.coe_smul_integerRing]
      change algebraMap L Ω (σn ((evalAtHom (R := 𝒪[K]) (L := L) hv
          ((frobeniusPowerSeries K₀ K).symm^[n + 1] g) : 𝒪[L]) : L)) = _
      rw [AlgEquiv.restrictNormal_commutes σ L]
      change σ (((evalAtHom (R := 𝒪[K]) (L := L) hv
          ((frobeniusPowerSeries K₀ K).symm^[n + 1] g) : 𝒪[L]) : L) : Ω) = _
      rw [evalAtHom_colemanSeries hπ hchar hcard f K T u n]
    change (((evalAtHom (R := 𝒪[K]) (L := L) hv
        ((frobeniusPowerSeries K₀ K).symm^[n + 1] (g.subst act)) : 𝒪[L]) : L) : Ω) = _
    exact h_lhs.trans (NormCompatibleTower.coe_galoisAction_val hπ hchar hcard σ u n).symm

end ColemanIsomorphismMain

end PaperLib.LubinTate
