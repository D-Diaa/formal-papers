module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.EvaluationBridge

import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.GaloisNorm
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Convergent Substitution and Evaluation on Local Field Power Series

Over a nonarchimedean local field `L` with valuation ring `𝒪[L]` and maximal ideal `𝓂[L]`, this
module constructs convergent bivariate specialization, two-variable evaluation, and univariate
substitution of series with maximal-ideal constant coefficient, proved unconditionally under
standard Lean axioms:

1. **Second-variable evaluation `mvEvalSecond` and two-variable evaluation `mvEvalAt`**:
   evaluating `H(T, Y) ∈ R⟦T, Y⟧` at `Y = x ∈ 𝓂[L]` as an `R`-algebra homomorphism
   `R⟦T, Y⟧ →ₐ[R] 𝒪[L]⟦T⟧`, and at `(x, y) ∈ 𝓂[L] × 𝓂[L]` as an `R`-algebra homomorphism
   `R⟦T, Y⟧ →ₐ[R] 𝒪[L]` compatible with bivariate and univariate substitution.
2. **Convergent power series substitution `substMemMaximalIdeal`**: substituting any series
   `s ∈ 𝒪[L]⟦T⟧` with `s(0) ∈ 𝓂[L]` into `g ∈ R⟦T⟧` as an `R`-algebra homomorphism
   `R⟦T⟧ →ₐ[R] 𝒪[L]⟦T⟧`, compatible with `PowerSeries.subst`, `evalAtHom`, composition, and
   `PowerSeries.map`, together with the Weierstrass identity principle
   `eq_of_forall_evalAtHom_eq`.

## Main definitions

* `PaperLib.LubinTate.mvEvalSecond`: second-variable specialization `R⟦X 0, X 1⟧ →ₐ[R] 𝒪[L]⟦T⟧`
  at `x ∈ 𝓂[L]`.
* `PaperLib.LubinTate.mvEvalAt`: simultaneous two-variable evaluation `R⟦X 0, X 1⟧ →ₐ[R] 𝒪[L]` at
  `(x, y) ∈ 𝓂[L] × 𝓂[L]`.
* `PaperLib.LubinTate.substMemMaximalIdeal`: convergent substitution `R⟦T⟧ →ₐ[R] 𝒪[L]⟦T⟧` of a
  power series `s ∈ 𝒪[L]⟦T⟧` with `s(0) ∈ 𝓂[L]`.

## Main results

* `PaperLib.LubinTate.evalAtHom_mem_maximalIdeal_of_constantCoeff_mem`,
  `PaperLib.LubinTate.mvEvalAt_mem_maximalIdeal`, and
  `PaperLib.LubinTate.mvEvalAt_mem_maximalIdeal_pow`: maximal-ideal membership and high-degree
  power bounds for convergent evaluation.
* `PaperLib.LubinTate.mvEvalAt_subst`, `PaperLib.LubinTate.mvEvalAt_powerSeries_subst`, and
  `PaperLib.LubinTate.evalAtHom_mvSubst`: compatibility of evaluation with formal bivariate and
  univariate substitution.
* `PaperLib.LubinTate.pow_dvd_coeff_pow_of_constantCoeff`,
  `PaperLib.LubinTate.hasSum_coeff_substMemMaximalIdeal`, and
  `PaperLib.LubinTate.evalAtHom_substMemMaximalIdeal`: coefficient divisibility, convergent
  coefficient series, and evaluation compatibility for `substMemMaximalIdeal`.
* `PaperLib.LubinTate.eq_of_forall_evalAtHom_eq`: Weierstrass identity principle on `𝒪[L]⟦T⟧`.
* `PaperLib.LubinTate.substMemMaximalIdeal_subst`,
  `PaperLib.LubinTate.substMemMaximalIdeal_comp`, and
  `PaperLib.LubinTate.map_substMemMaximalIdeal`: associativity with formal substitution and
  composition, and base-change compatibility across local field extensions.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Filter Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped PowerSeries.WithPiTopology Topology

namespace PaperLib.LubinTate

/-! ### 1. Second-variable and bivariate evaluation on formal power series -/

section MvEvalSecond

private lemma single_eq_single_zero_add_single_one {k : Fin 2} {d i j : ℕ} :
    Finsupp.single k d = Finsupp.single 0 i + Finsupp.single 1 j ↔
      match k with | 0 => d = i ∧ j = 0 | 1 => i = 0 ∧ d = j := by
  rw [Finsupp.ext_iff]
  fin_cases k <;> simp [Fin.forall_fin_two, eq_comm]

private noncomputable def mvRow {R : Type*} [CommSemiring R] (H : MvPowerSeries (Fin 2) R)
    (i : ℕ) : PowerSeries R :=
  PowerSeries.mk fun j ↦ MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) H

private lemma coeff_mvRow {R : Type*} [CommSemiring R] (H : MvPowerSeries (Fin 2) R) (i j : ℕ) :
    PowerSeries.coeff j (mvRow H i) =
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) H :=
  PowerSeries.coeff_mk j _

private lemma mvRow_add {R : Type*} [CommSemiring R] (H₁ H₂ : MvPowerSeries (Fin 2) R) (i : ℕ) :
    mvRow (H₁ + H₂) i = mvRow H₁ i + mvRow H₂ i := by
  ext j; simp [coeff_mvRow]

private lemma mvRow_C {R : Type*} [CommSemiring R] (r : R) (i : ℕ) :
    mvRow (MvPowerSeries.C r) i = if i = 0 then PowerSeries.C r else 0 := by
  ext j
  rw [coeff_mvRow, MvPowerSeries.coeff_C]
  have heq : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = 0) ↔ i = 0 ∧ j = 0 := by
    rw [← Finsupp.single_zero (0 : Fin 2), eq_comm, single_eq_single_zero_add_single_one]
    simp [eq_comm]
  by_cases hi : i = 0
  · subst hi; simp [PowerSeries.coeff_C]
  · simp [hi, heq]

private lemma mvRow_mul {R : Type*} [CommRing R] (H₁ H₂ : MvPowerSeries (Fin 2) R) (i : ℕ) :
    mvRow (H₁ * H₂) i = ∑ a ∈ Finset.antidiagonal i, mvRow H₁ a.1 * mvRow H₂ a.2 := by
  ext j
  rw [coeff_mvRow, MvPowerSeries.coeff_mul, map_sum]
  simp_rw [PowerSeries.coeff_mul, coeff_mvRow]
  have hsum_eq :
      ∑ x ∈ Finset.antidiagonal (Finsupp.single 0 i + Finsupp.single 1 j),
        MvPowerSeries.coeff x.1 H₁ * MvPowerSeries.coeff x.2 H₂ =
      ∑ q ∈ Finset.antidiagonal i ×ˢ Finset.antidiagonal j,
        MvPowerSeries.coeff (Finsupp.single 0 q.1.1 + Finsupp.single 1 q.2.1) H₁ *
          MvPowerSeries.coeff (Finsupp.single 0 q.1.2 + Finsupp.single 1 q.2.2) H₂ := by
    refine Finset.sum_bij' (fun p _ ↦ ((p.1 0, p.2 0), (p.1 1, p.2 1)))
      (fun q _ ↦ (Finsupp.single 0 q.1.1 + Finsupp.single 1 q.2.1,
        Finsupp.single 0 q.1.2 + Finsupp.single 1 q.2.2))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_) (fun q _ ↦ ?_) (fun p _ ↦ ?_)
    · rw [Finset.mem_antidiagonal] at hp
      rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hp
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hp
      simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1
      exact ⟨by simpa using h0, by simpa using h1⟩
    · rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hq
      rw [Finset.mem_antidiagonal]
      ext k; fin_cases k <;> simp [hq.1, hq.2]
    · ext k <;> fin_cases k <;> simp
    · ext <;> simp
    · have hp1 : p.1 = Finsupp.single 0 (p.1 0) + Finsupp.single 1 (p.1 1) := by
        ext k; fin_cases k <;> simp
      have hp2 : p.2 = Finsupp.single 0 (p.2 0) + Finsupp.single 1 (p.2 1) := by
        ext k; fin_cases k <;> simp
      conv_lhs => rw [hp1, hp2]
  rw [hsum_eq, Finset.sum_product]

section LNorm

variable {L : Type*} [Field L] [ValuativeRel L] [t : TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

private noncomputable def lnorm (x : L) : ℝ :=
  @norm L (TauCeti.normalizedNormedField L).toNorm x

private lemma lnorm_nonneg (x : L) : 0 ≤ lnorm x :=
  let _ := TauCeti.normalizedNormedField L; norm_nonneg x

private lemma lnorm_zero : lnorm (0 : L) = 0 :=
  let _ := TauCeti.normalizedNormedField L; norm_zero

private lemma lnorm_neg (x : L) : lnorm (-x) = lnorm x :=
  let _ := TauCeti.normalizedNormedField L; norm_neg x

private lemma lnorm_eq_zero {x : L} : lnorm x = 0 ↔ x = 0 :=
  let _ := TauCeti.normalizedNormedField L; norm_eq_zero

private lemma lnorm_mul (x y : L) : lnorm (x * y) = lnorm x * lnorm y :=
  let _ := TauCeti.normalizedNormedField L; norm_mul x y

private lemma lnorm_pow (x : L) (n : ℕ) : lnorm (x ^ n) = lnorm x ^ n :=
  let _ := TauCeti.normalizedNormedField L; norm_pow x n

private lemma lnorm_add_le (x y : L) : lnorm (x + y) ≤ max (lnorm x) (lnorm y) :=
  have hul := TauCeti.normalizedNormedField_isUltrametricDist L
  let _ := TauCeti.normalizedNormedField L; hul.isNonarchimedean_norm x y

private lemma lnorm_sub_le (x y : L) : lnorm (x - y) ≤ max (lnorm x) (lnorm y) := by
  rw [sub_eq_add_neg, ← lnorm_neg y]; exact lnorm_add_le x (-y)

private lemma lnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → L) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, lnorm (f i) ≤ C) : lnorm (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [lnorm_zero] using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (lnorm_add_le _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma summable_of_summable_lnorm {f : ℕ → L} (hf : Summable fun k ↦ lnorm (f k)) :
    Summable f := by
  have _ := TauCeti.normalizedNormedField_completeSpace L
  have htop : (TauCeti.normalizedNormedField L).toUniformSpace.toTopologicalSpace = t :=
    TauCeti.normalizedNormedField_topology_eq L
  have hsum : @Summable L ℕ _
      (TauCeti.normalizedNormedField L).toUniformSpace.toTopologicalSpace f
      (SummationFilter.unconditional ℕ) :=
    let _ := TauCeti.normalizedNormedField L; hf.of_norm
  exact htop ▸ hsum

private lemma lnorm_tsum_le (f : ℕ → L) : lnorm (∑' k : ℕ, f k) ≤ ⨆ k : ℕ, lnorm (f k) := by
  have _ := TauCeti.normalizedNormedField_isUltrametricDist L
  have htop : (TauCeti.normalizedNormedField L).toUniformSpace.toTopologicalSpace = t :=
    TauCeti.normalizedNormedField_topology_eq L
  have hle : lnorm (@tsum L ℕ _
      (TauCeti.normalizedNormedField L).toUniformSpace.toTopologicalSpace f
      (SummationFilter.unconditional ℕ)) ≤ ⨆ k : ℕ, lnorm (f k) :=
    let _ := TauCeti.normalizedNormedField L; IsUltrametricDist.norm_tsum_le f
  have htr : ∀ (t₁ t₂ : TopologicalSpace L), t₁ = t₂ →
      @tsum L ℕ _ t₁ f (SummationFilter.unconditional ℕ) =
      @tsum L ℕ _ t₂ f (SummationFilter.unconditional ℕ) := by
    rintro t₁ _ rfl; rfl
  rwa [htr _ t htop] at hle

private lemma lnorm_integerRing_le_one (u : 𝒪[L]) : lnorm (u : L) ≤ 1 := by
  rw [lnorm, @TauCeti.normalizedNormedField_norm_def L _ _ _ _ (u : L), NNRat.cast_le_one,
    ← TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
  exact u.2

private lemma lnorm_lt_one_of_mem_maximalIdeal {u : 𝒪[L]} (hu : u ∈ 𝓂[L]) :
    lnorm (u : L) < 1 := by
  rw [lnorm, @TauCeti.normalizedNormedField_norm_def L _ _ _ _ (u : L), NNRat.cast_lt_one,
    TauCeti.normalizedAbsoluteValue_lt_one_iff]
  exact (valuation L).mem_maximalIdeal_iff.1 hu

private lemma mem_integerRing_of_lnorm_le_one {z : L} (hz : lnorm z ≤ 1) : z ∈ 𝒪[L] := by
  rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
  rwa [lnorm, @TauCeti.normalizedNormedField_norm_def L _ _ _ _ z, NNRat.cast_le_one] at hz

private lemma eq_of_forall_lnorm_sub_le_pow {x y : L} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hx : ∀ M : ℕ, lnorm (x - y) ≤ ρ ^ M) : x = y := by
  have htend : Tendsto (fun M : ℕ ↦ ρ ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  exact sub_eq_zero.1 (lnorm_eq_zero.1 (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hx) (lnorm_nonneg _)))

end LNorm

/-- Evaluate the second variable `X 1` of a bivariate power series `H ∈ R⟦X 0, X 1⟧` at
`x ∈ 𝓂[L]`, producing an `R`-algebra homomorphism `MvPowerSeries (Fin 2) R →ₐ[R] PowerSeries 𝒪[L]`.
-/
noncomputable def mvEvalSecond {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    MvPowerSeries (Fin 2) R →ₐ[R] PowerSeries 𝒪[L] where
  toFun H := PowerSeries.mk fun i ↦ evalAtHom (R := R) (L := L) hx (mvRow H i)
  map_one' := by
    refine PowerSeries.ext fun i ↦ ?_
    have h1 : (1 : MvPowerSeries (Fin 2) R) = MvPowerSeries.C 1 := (map_one _).symm
    rw [PowerSeries.coeff_mk, h1, mvRow_C, PowerSeries.coeff_one]
    by_cases hi : i = 0 <;> simp [hi]
  map_mul' H₁ H₂ := by
    refine PowerSeries.ext fun i ↦ ?_
    rw [PowerSeries.coeff_mk, mvRow_mul, map_sum, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_zero' := by
    refine PowerSeries.ext fun i ↦ ?_
    have hz : mvRow (0 : MvPowerSeries (Fin 2) R) i = 0 := by ext j; simp [coeff_mvRow]
    rw [PowerSeries.coeff_mk, hz, map_zero, map_zero]
  map_add' H₁ H₂ := by
    refine PowerSeries.ext fun i ↦ ?_
    simp [mvRow_add, map_add]
  commutes' r := by
    refine PowerSeries.ext fun i ↦ ?_
    have hrow : mvRow (algebraMap R (MvPowerSeries (Fin 2) R) r) i =
        if i = 0 then PowerSeries.C r else 0 := mvRow_C r i
    rw [PowerSeries.coeff_mk, hrow, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    by_cases hi : i = 0
    · subst hi; simp [PowerSeries.C_eq_algebraMap, AlgHom.commutes]
    · simp [hi]

/-- The `i`-th coefficient of `mvEvalSecond hx H` is `evalAtHom hx` applied to the `i`-th row
series of `H`. -/
@[simp]
theorem coeff_mvEvalSecond {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L])
    (H : MvPowerSeries (Fin 2) R) (i : ℕ) :
    PowerSeries.coeff i (mvEvalSecond (R := R) (L := L) hx H) =
      evalAtHom (R := R) (L := L) hx
        (PowerSeries.mk fun j ↦
          MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) H) := by
  change PowerSeries.coeff i
    (PowerSeries.mk fun i ↦ evalAtHom (R := R) (L := L) hx (mvRow H i)) = _
  rw [PowerSeries.coeff_mk]
  rfl

/-- Second-variable evaluation at `x ∈ 𝓂[L]` maps `MvPowerSeries.X 0` to `PowerSeries.X`. -/
@[simp]
theorem mvEvalSecond_X_zero {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    mvEvalSecond (R := R) (L := L) hx (MvPowerSeries.X (0 : Fin 2)) = PowerSeries.X := by
  refine PowerSeries.ext fun i ↦ Subtype.ext ?_
  rw [coeff_mvEvalSecond, PowerSeries.coeff_X]
  have heq : ∀ j : ℕ,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = Finsupp.single 0 1) ↔
        i = 1 ∧ j = 0 := fun j ↦ by
    rw [eq_comm, single_eq_single_zero_add_single_one]
    simp [eq_comm]
  by_cases hi : i = 1
  · subst hi
    have h1 : (PowerSeries.mk fun j ↦
        MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 j)
          (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R)) = 1 := by
      ext j; rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_X, PowerSeries.coeff_one]; simp [heq]
    simp [h1]
  · have h0 : (PowerSeries.mk fun j ↦
        MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
          (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R)) = 0 := by
      ext j; rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_X]; simp [heq, hi]
    simp [h0, hi]

/-- Second-variable evaluation at `x ∈ 𝓂[L]` maps `MvPowerSeries.X 1` to `PowerSeries.C x`. -/
@[simp]
theorem mvEvalSecond_X_one {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    mvEvalSecond (R := R) (L := L) hx (MvPowerSeries.X (1 : Fin 2)) = PowerSeries.C x := by
  refine PowerSeries.ext fun i ↦ Subtype.ext ?_
  rw [coeff_mvEvalSecond, PowerSeries.coeff_C]
  have heq : ∀ j : ℕ,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = Finsupp.single 1 1) ↔
        i = 0 ∧ j = 1 := fun j ↦ by
    rw [eq_comm, single_eq_single_zero_add_single_one]
    simp [eq_comm]
  by_cases hi : i = 0
  · subst hi
    have hX : (PowerSeries.mk fun j ↦
        MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) j)
          (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R)) = PowerSeries.X := by
      ext j
      rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_X, PowerSeries.coeff_X]
      by_cases hj : j = 1
      · subst hj; simp
      · simp only [hj, ↓reduceIte, ite_eq_right_iff]
        exact fun h ↦ (hj (Finsupp.single_injective 1 h)).elim
    simp [hX]
  · have h0 : (PowerSeries.mk fun j ↦
        MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
          (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R)) = 0 := by
      ext j; rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_X]; simp [heq, hi]
    simp [h0, hi]

/-- Second-variable evaluation at `0 ∈ 𝓂[L]` recovers base change of the `X 0`-marginal series.
-/
@[simp]
theorem mvEvalSecond_zero_right {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] (H : MvPowerSeries (Fin 2) R) :
    mvEvalSecond (R := R) (L := L) (Ideal.zero_mem 𝓂[L]) H =
      PowerSeries.map (algebraMap R 𝒪[L])
        (PowerSeries.mk fun i ↦ MvPowerSeries.coeff (Finsupp.single 0 i) H) := by
  refine PowerSeries.ext fun i ↦ Subtype.ext ?_
  rw [coeff_mvEvalSecond, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  change ((evalAtHom (R := R) (L := L) (Ideal.zero_mem 𝓂[L])
      (PowerSeries.mk fun j ↦ MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) H) :
      𝒪[L]) : L) = ((algebraMap R 𝒪[L] (MvPowerSeries.coeff (Finsupp.single 0 i) H) : 𝒪[L]) : L)
  rw [coe_evalAtHom_apply, Subring.coe_zero, PowerSeries.evalAt_at_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, Finsupp.single_zero, add_zero,
    IsScalarTower.algebraMap_apply R 𝒪[L] L]
  rfl

/-- Second-variable evaluation commutes with scalar extension `R → S` on bivariate series. -/
theorem mvEvalSecond_map {R S L : Type*} [CommRing R] [CommRing S] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R S] [Algebra R 𝒪[L]]
    [Algebra R L] [IsScalarTower R 𝒪[L] L] [Algebra S 𝒪[L]] [Algebra S L]
    [IsScalarTower S 𝒪[L] L] [IsScalarTower R S L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L])
    (H : MvPowerSeries (Fin 2) R) :
    mvEvalSecond (R := S) (L := L) hx (H.map (algebraMap R S)) =
      mvEvalSecond (R := R) (L := L) hx H := by
  refine PowerSeries.ext fun i ↦ Subtype.ext ?_
  rw [coeff_mvEvalSecond, coeff_mvEvalSecond]
  have hrow : (PowerSeries.mk fun j ↦
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (H.map (algebraMap R S))) =
      (PowerSeries.mk fun j ↦
        MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) H).map (algebraMap R S) := by
    ext j; simp [MvPowerSeries.coeff_map]
  rw [hrow]
  exact congrArg Subtype.val (evalAtHom_map (R := R) (S := S) (L := L) hx _)

private lemma coeff_toMvPowerSeries_finTwo {R : Type*} [CommRing R] (k : Fin 2)
    (g : PowerSeries R) (i j : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
      (PowerSeries.toMvPowerSeries k g) =
      match k with
      | 0 => if j = 0 then PowerSeries.coeff i g else 0
      | 1 => if i = 0 then PowerSeries.coeff j g else 0 := by
  rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.coeff_subst (.X k)]
  have hmon : ∀ (e : Fin 2 →₀ ℕ) (k' : Fin 2) (d : ℕ),
      MvPowerSeries.coeff e ((MvPowerSeries.X k' : MvPowerSeries (Fin 2) R) ^ d) =
      if Finsupp.single k' d = e then 1 else 0 := by
    intro e k' d
    have hX' : (MvPowerSeries.X k' : MvPowerSeries (Fin 2) R) =
        MvPowerSeries.monomial (Finsupp.single k' 1) 1 := by
      ext e'; rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_monomial, eq_comm]
    rw [hX', MvPowerSeries.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
      mul_one, MvPowerSeries.coeff_monomial]
    simp only [eq_comm]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> dsimp only
  · by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, Finsupp.single_zero, add_zero]
      rw [finsum_eq_single _ i fun d hd ↦ by
        rw [hmon, ite_eq_right_iff.2 (fun h ↦ (hd (Finsupp.single_injective 0 h)).elim),
          smul_eq_mul, mul_zero]]
      rw [hmon, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), smul_eq_mul, mul_one]
    · simp only [hj, ↓reduceIte]
      refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
      have hne : Finsupp.single (0 : Fin 2) d ≠ Finsupp.single 0 i + Finsupp.single 1 j := by
        rw [ne_eq, single_eq_single_zero_add_single_one]; simp [hj]
      rw [hmon, ite_eq_right_iff.2 (fun h ↦ (hne h).elim), smul_eq_mul, mul_zero]
  · by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, Finsupp.single_zero, zero_add]
      rw [finsum_eq_single _ j fun d hd ↦ by
        rw [hmon, ite_eq_right_iff.2 (fun h ↦ (hd (Finsupp.single_injective 1 h)).elim),
          smul_eq_mul, mul_zero]]
      rw [hmon, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), smul_eq_mul, mul_one]
    · simp only [hi, ↓reduceIte]
      refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
      have hne : Finsupp.single (1 : Fin 2) d ≠ Finsupp.single 0 i + Finsupp.single 1 j := by
        rw [ne_eq, single_eq_single_zero_add_single_one]; simp [hi]
      rw [hmon, ite_eq_right_iff.2 (fun h ↦ (hne h).elim), smul_eq_mul, mul_zero]

/-- Second-variable evaluation maps a univariate series in the first variable `0` to its base
change in `𝒪[L]⟦T⟧`. -/
@[simp]
theorem mvEvalSecond_toMvPowerSeries_zero {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) (g : PowerSeries R) :
    mvEvalSecond (R := R) (L := L) hx (g.toMvPowerSeries (0 : Fin 2)) =
      g.map (algebraMap R 𝒪[L]) := by
  refine PowerSeries.ext fun i ↦ Subtype.ext ?_
  rw [coeff_mvEvalSecond, PowerSeries.coeff_map]
  have hrow : (PowerSeries.mk fun j ↦
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
        (g.toMvPowerSeries (0 : Fin 2))) = PowerSeries.C (PowerSeries.coeff i g) := by
    ext j; rw [PowerSeries.coeff_mk, coeff_toMvPowerSeries_finTwo, PowerSeries.coeff_C]
  rw [hrow, PowerSeries.C_eq_algebraMap, AlgHom.commutes]

/-- Second-variable evaluation maps a univariate series in the second variable `1` to
`PowerSeries.C (evalAtHom hx g)`. -/
@[simp]
theorem mvEvalSecond_toMvPowerSeries_one {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) (g : PowerSeries R) :
    mvEvalSecond (R := R) (L := L) hx (g.toMvPowerSeries (1 : Fin 2)) =
      PowerSeries.C (evalAtHom (R := R) (L := L) hx g) := by
  refine PowerSeries.ext fun i ↦ Subtype.ext ?_
  rw [coeff_mvEvalSecond, PowerSeries.coeff_C]
  by_cases hi : i = 0
  · subst hi
    have hrow : (PowerSeries.mk fun j ↦
        MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) j)
          (g.toMvPowerSeries (1 : Fin 2))) = g := by
      ext j
      have h0 : Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 j = Finsupp.single 1 j := by simp
      rw [PowerSeries.coeff_mk, ← h0, coeff_toMvPowerSeries_finTwo]
      simp
    simp [hrow]
  · have hrow : (PowerSeries.mk fun j ↦
        MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
          (g.toMvPowerSeries (1 : Fin 2))) = 0 := by
      ext j; rw [PowerSeries.coeff_mk, coeff_toMvPowerSeries_finTwo]; simp [hi]
    simp [hrow, hi]

/-- If the image of `s.constantCoeff` in `𝒪[L]` lies in `𝓂[L]`, then `evalAtHom hx s ∈ 𝓂[L]`.
-/
theorem evalAtHom_mem_maximalIdeal_of_constantCoeff_mem {R L : Type*} [CommRing R] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]]
    [Algebra R L] [IsScalarTower R 𝒪[L] L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) {s : PowerSeries R}
    (hs : algebraMap R 𝒪[L] s.constantCoeff ∈ 𝓂[L]) :
    evalAtHom (R := R) (L := L) hx s ∈ 𝓂[L] := by
  have h1 : s = PowerSeries.C s.constantCoeff +
      PowerSeries.X * PowerSeries.mk fun p ↦ PowerSeries.coeff (p + 1) s :=
    eq_add_of_sub_eq' (PowerSeries.sub_const_eq_X_mul_shift s)
  rw [h1, map_add, map_mul, evalAtHom_X, PowerSeries.C_eq_algebraMap, AlgHom.commutes]
  exact add_mem hs (Ideal.mul_mem_right _ _ hx)

/-- Simultaneous two-variable evaluation `R⟦X 0, X 1⟧ →ₐ[R] 𝒪[L]` at `(x, y) ∈ 𝓂[L] × 𝓂[L]`. -/
noncomputable def mvEvalAt {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L]) :
    MvPowerSeries (Fin 2) R →ₐ[R] 𝒪[L] :=
  ((evalAtHom (R := 𝒪[L]) (L := L) hx).restrictScalars R).comp
    (mvEvalSecond (R := R) (L := L) hy)

/-- Two-variable evaluation `mvEvalAt hx hy H` equals `evalAtHom hx (mvEvalSecond hy H)`. -/
theorem mvEvalAt_apply {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L])
    (H : MvPowerSeries (Fin 2) R) :
    mvEvalAt (R := R) (L := L) hx hy H =
      evalAtHom (R := 𝒪[L]) (L := L) hx (mvEvalSecond (R := R) (L := L) hy H) := by
  rw [mvEvalAt, AlgHom.comp_apply, AlgHom.coe_restrictScalars']

/-- Two-variable evaluation at `(x, y)` maps `MvPowerSeries.X 0` to `x`. -/
@[simp]
theorem mvEvalAt_X_zero {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L]) :
    mvEvalAt (R := R) (L := L) hx hy (MvPowerSeries.X (0 : Fin 2)) = x := by
  rw [mvEvalAt_apply, mvEvalSecond_X_zero, evalAtHom_X]

/-- Two-variable evaluation at `(x, y)` maps `MvPowerSeries.X 1` to `y`. -/
@[simp]
theorem mvEvalAt_X_one {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L]) :
    mvEvalAt (R := R) (L := L) hx hy (MvPowerSeries.X (1 : Fin 2)) = y := by
  rw [mvEvalAt_apply, mvEvalSecond_X_one, PowerSeries.C_eq_algebraMap, AlgHom.commutes,
    Algebra.algebraMap_self_apply]

/-- Two-variable evaluation at `(x, y)` sends `g.toMvPowerSeries 0` to `evalAtHom hx g`. -/
@[simp]
theorem mvEvalAt_toMvPowerSeries_zero {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L])
    (g : PowerSeries R) :
    mvEvalAt (R := R) (L := L) hx hy (g.toMvPowerSeries (0 : Fin 2)) =
      evalAtHom (R := R) (L := L) hx g := by
  rw [mvEvalAt_apply, mvEvalSecond_toMvPowerSeries_zero, evalAtHom_map]

/-- Two-variable evaluation at `(x, y)` sends `g.toMvPowerSeries 1` to `evalAtHom hy g`. -/
@[simp]
theorem mvEvalAt_toMvPowerSeries_one {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L])
    (g : PowerSeries R) :
    mvEvalAt (R := R) (L := L) hx hy (g.toMvPowerSeries (1 : Fin 2)) =
      evalAtHom (R := R) (L := L) hy g := by
  rw [mvEvalAt_apply, mvEvalSecond_toMvPowerSeries_one, PowerSeries.C_eq_algebraMap,
    AlgHom.commutes, Algebra.algebraMap_self_apply]

/-- Two-variable evaluation commutes with scalar extension `R → S` on bivariate series. -/
theorem mvEvalAt_map {R S L : Type*} [CommRing R] [CommRing S] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R S] [Algebra R 𝒪[L]]
    [Algebra R L] [IsScalarTower R 𝒪[L] L] [Algebra S 𝒪[L]] [Algebra S L]
    [IsScalarTower S 𝒪[L] L] [IsScalarTower R S L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L])
    (H : MvPowerSeries (Fin 2) R) :
    mvEvalAt (R := S) (L := L) hx hy (H.map (algebraMap R S)) =
      mvEvalAt (R := R) (L := L) hx hy H := by
  rw [mvEvalAt_apply, mvEvalAt_apply, mvEvalSecond_map]

/-- Two-variable evaluation maps any bivariate power series with zero constant term into `𝓂[L]`.
-/
theorem mvEvalAt_mem_maximalIdeal {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L])
    {a : MvPowerSeries (Fin 2) R} (ha : a.constantCoeff = 0) :
    mvEvalAt (R := R) (L := L) hx hy a ∈ 𝓂[L] := by
  have ha0 : (mvEvalSecond (R := R) (L := L) hy a).constantCoeff ∈ 𝓂[L] := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_mvEvalSecond]
    exact evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero hy (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, Finsupp.single_zero,
        Finsupp.single_zero, zero_add, MvPowerSeries.coeff_zero_eq_constantCoeff, ha])
  rw [mvEvalAt, AlgHom.comp_apply]
  exact evalAtHom_mem_maximalIdeal_of_constantCoeff_mem hx ha0

private lemma coeff_mvEvalSecond_eq_pow_mul {R L : Type*} [CommRing R] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]]
    [Algebra R L] [IsScalarTower R 𝒪[L] L] {y : 𝒪[L]} (hy : y ∈ 𝓂[L])
    (H : MvPowerSeries (Fin 2) R) {N i : ℕ} (hi : i ≤ N)
    (hH : ∀ d : Fin 2 →₀ ℕ, d.degree < N → MvPowerSeries.coeff d H = 0) :
    ∃ z : 𝒪[L], PowerSeries.coeff i (mvEvalSecond (R := R) (L := L) hy H) = y ^ (N - i) * z := by
  rw [coeff_mvEvalSecond]
  let row := PowerSeries.mk fun j ↦ MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) H
  let shift : PowerSeries R := PowerSeries.mk fun j ↦ PowerSeries.coeff (j + (N - i)) row
  refine ⟨evalAtHom (R := R) (L := L) hy shift, ?_⟩
  have hrow_eq : row = PowerSeries.X ^ (N - i) * shift := by
    ext j
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hji : N - i ≤ j
    · simp [shift, hji, Nat.sub_add_cancel hji]
    · simp only [hji, ↓reduceIte]
      rw [PowerSeries.coeff_mk]
      exact hH _ (by rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega)
  change evalAtHom (R := R) (L := L) hy row = _
  rw [hrow_eq, map_mul, map_pow, evalAtHom_X]

private lemma lnorm_evalAtHom_le_of_coeff_lt {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L])
    (u : PowerSeries 𝒪[L]) (M : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hxρ : lnorm (x : L) ≤ ρ)
    (hu : ∀ i < M, lnorm ((PowerSeries.coeff i u : 𝒪[L]) : L) ≤ ρ ^ M) :
    lnorm ((evalAtHom (R := 𝒪[L]) (L := L) hx u : 𝒪[L]) : L) ≤ ρ ^ M := by
  have hu_eq : u = PowerSeries.X ^ M * (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + M) u) +
      (u.trunc M : PowerSeries 𝒪[L]) := PowerSeries.eq_X_pow_mul_shift_add_trunc M u
  rw [hu_eq, map_add, map_mul, map_pow, evalAtHom_X, Subring.coe_add, Subring.coe_mul,
    SubmonoidClass.coe_pow]
  refine (lnorm_add_le _ _).trans (max_le ?_ ?_)
  · rw [lnorm_mul, lnorm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (lnorm_nonneg _) _)
      (lnorm_integerRing_le_one _)).trans (pow_le_pow_left₀ (lnorm_nonneg _) hxρ M)
  · rw [evalAtHom_coe_polynomial, Algebra.algebraMap_self, Polynomial.map_id,
      Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    change lnorm ((SubringClass.subtype 𝒪[L]) _) ≤ _
    rw [map_sum]
    refine lnorm_sum_le _ _ (pow_nonneg hρ0 M) fun i _ ↦ ?_
    rw [PowerSeries.coeff_trunc]
    by_cases him : i < M
    · simp only [him, ↓reduceIte, Algebra.algebraMap_self_apply]
      change lnorm (((PowerSeries.coeff i u : 𝒪[L]) : L) * (x : L) ^ i) ≤ ρ ^ M
      rw [lnorm_mul, lnorm_pow]
      exact (mul_le_of_le_one_right (lnorm_nonneg _)
        (pow_le_one₀ (lnorm_nonneg _) (lnorm_integerRing_le_one x))).trans (hu i him)
    · simp [him, lnorm_zero, pow_nonneg hρ0 M]

private lemma lnorm_mvEvalAt_le_of_degree_ge {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L])
    (H : MvPowerSeries (Fin 2) R) (M : ℕ)
    (hH : ∀ d : Fin 2 →₀ ℕ, d.degree < 2 * M → MvPowerSeries.coeff d H = 0) :
    lnorm (((mvEvalAt (R := R) (L := L) hx hy H : 𝒪[L]) : L)) ≤
      (max (lnorm (x : L)) (lnorm (y : L))) ^ M := by
  let ρ := max (lnorm (x : L)) (lnorm (y : L))
  have hρ0 : 0 ≤ ρ := le_max_of_le_left (lnorm_nonneg _)
  have hρ1 : ρ ≤ 1 := max_le (lnorm_integerRing_le_one x) (lnorm_integerRing_le_one y)
  rw [mvEvalAt_apply]
  refine lnorm_evalAtHom_le_of_coeff_lt hx _ M hρ0 (le_max_left _ _) fun i him ↦ ?_
  obtain ⟨z, hz⟩ := coeff_mvEvalSecond_eq_pow_mul hy H (N := 2 * M) (i := i) (by omega) hH
  rw [hz, MulMemClass.coe_mul, SubmonoidClass.coe_pow, lnorm_mul, lnorm_pow]
  refine (mul_le_of_le_one_right (pow_nonneg (lnorm_nonneg _) _)
    (lnorm_integerRing_le_one z)).trans ?_
  exact (pow_le_pow_left₀ (lnorm_nonneg _) (le_max_right _ _) (2 * M - i)).trans
    (pow_le_pow_of_le_one hρ0 hρ1 (by omega))

/-- If every coefficient of `H` of total degree `< 2 * M` vanishes, then
`mvEvalAt hx hy H ∈ 𝓂[L] ^ M`. -/
theorem mvEvalAt_mem_maximalIdeal_pow {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L])
    (H : MvPowerSeries (Fin 2) R) (M : ℕ)
    (hH : ∀ d : Fin 2 →₀ ℕ, d.degree < 2 * M → MvPowerSeries.coeff d H = 0) :
    mvEvalAt (R := R) (L := L) hx hy H ∈ 𝓂[L] ^ M := by
  let s := mvEvalSecond (R := R) (L := L) hy H
  have hs_tail : s = PowerSeries.X ^ M * (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + M) s) +
      (s.trunc M : PowerSeries 𝒪[L]) := PowerSeries.eq_X_pow_mul_shift_add_trunc M s
  change evalAtHom (R := 𝒪[L]) (L := L) hx s ∈ 𝓂[L] ^ M
  rw [hs_tail, map_add, map_mul, map_pow, evalAtHom_X]
  refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx M)) ?_
  rw [evalAtHom_coe_polynomial, Algebra.algebraMap_self, Polynomial.map_id,
    Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  rw [PowerSeries.coeff_trunc]
  by_cases him : i < M
  · simp only [him, ↓reduceIte]
    refine Ideal.mul_mem_right _ _ ?_
    obtain ⟨z, hz⟩ := coeff_mvEvalSecond_eq_pow_mul hy H (N := 2 * M) (i := i) (by omega) hH
    change algebraMap 𝒪[L] 𝒪[L] (PowerSeries.coeff i (mvEvalSecond (R := R) (L := L) hy H)) ∈
      𝓂[L] ^ M
    rw [Algebra.algebraMap_self_apply, hz]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hy (2 * M - i)))
  · simp [him]

/-- Two-variable evaluation commutes with formal bivariate substitution of power series with zero
constant term. -/
theorem mvEvalAt_subst {R S L : Type*} [CommRing R] [CommRing S] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R S] [Algebra R 𝒪[L]]
    [Algebra R L] [IsScalarTower R 𝒪[L] L] [Algebra S 𝒪[L]] [Algebra S L]
    [IsScalarTower S 𝒪[L] L] [IsScalarTower R S L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L])
    (G : MvPowerSeries (Fin 2) R) {a₀ a₁ : MvPowerSeries (Fin 2) S}
    (ha₀ : a₀.constantCoeff = 0) (ha₁ : a₁.constantCoeff = 0) :
    mvEvalAt (R := S) (L := L) hx hy (G.subst ![a₀, a₁]) =
      mvEvalAt (R := R) (L := L)
        (mvEvalAt_mem_maximalIdeal hx hy ha₀)
        (mvEvalAt_mem_maximalIdeal hx hy ha₁) G := by
  let hx₀ := mvEvalAt_mem_maximalIdeal hx hy ha₀
  let hy₁ := mvEvalAt_mem_maximalIdeal hx hy ha₁
  let z₀ := mvEvalAt (R := S) (L := L) hx hy a₀
  let z₁ := mvEvalAt (R := S) (L := L) hx hy a₁
  let ρ := max (max (lnorm (x : L)) (lnorm (y : L))) (max (lnorm (z₀ : L)) (lnorm (z₁ : L)))
  have hρ0 : 0 ≤ ρ := le_max_of_le_left (le_max_of_le_left (lnorm_nonneg _))
  have hρ1 : ρ < 1 := max_lt
    (max_lt (lnorm_lt_one_of_mem_maximalIdeal hx) (lnorm_lt_one_of_mem_maximalIdeal hy))
    (max_lt (lnorm_lt_one_of_mem_maximalIdeal hx₀) (lnorm_lt_one_of_mem_maximalIdeal hy₁))
  have hsub : MvPowerSeries.HasSubst ![a₀, a₁] :=
    MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero ha₀) (.of_constantCoeff_zero ha₁)
  have hpoly : ∀ (P : MvPolynomial (Fin 2) R),
      mvEvalAt (R := S) (L := L) hx hy ((P : MvPowerSeries (Fin 2) R).subst ![a₀, a₁]) =
        mvEvalAt (R := R) (L := L) hx₀ hy₁ (P : MvPowerSeries (Fin 2) R) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      have hC : ((MvPolynomial.C c : MvPolynomial (Fin 2) R) : MvPowerSeries (Fin 2) R) =
          algebraMap R (MvPowerSeries (Fin 2) R) c := MvPolynomial.coe_C c
      rw [hC, ← MvPowerSeries.coe_substAlgHom hsub, AlgHom.commutes,
        IsScalarTower.algebraMap_apply R S (MvPowerSeries (Fin 2) S), AlgHom.commutes,
        AlgHom.commutes]
      refine Subtype.ext ?_
      change algebraMap 𝒪[L] L (algebraMap S 𝒪[L] (algebraMap R S c)) =
        algebraMap 𝒪[L] L (algebraMap R 𝒪[L] c)
      rw [← IsScalarTower.algebraMap_apply S 𝒪[L] L, ← IsScalarTower.algebraMap_apply R S L,
        IsScalarTower.algebraMap_apply R 𝒪[L] L]
    | add P Q hP hQ =>
      rw [MvPolynomial.coe_add, ← MvPowerSeries.coe_substAlgHom hsub, map_add,
        MvPowerSeries.coe_substAlgHom, map_add, map_add, hP, hQ]
    | mul_X P i hP =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, ← MvPowerSeries.coe_substAlgHom hsub, map_mul,
        MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X hsub, map_mul, map_mul, hP]
      congr 1; fin_cases i <;> simp
  refine Subtype.ext (eq_of_forall_lnorm_sub_le_pow hρ0 hρ1 fun M ↦ ?_)
  let P := G.truncTotal (2 * M)
  let tail := G - (P : MvPowerSeries (Fin 2) R)
  have hG_eq : G = (P : MvPowerSeries (Fin 2) R) + tail := (add_sub_cancel _ _).symm
  have htail_deg : ∀ d : Fin 2 →₀ ℕ, d.degree < 2 * M → MvPowerSeries.coeff d tail = 0 :=
    fun d hd ↦ by simp [tail, P, MvPowerSeries.coeff_truncTotal_eq_ite, hd]
  have hsubst_deg : ∀ d : Fin 2 →₀ ℕ, d.degree < 2 * M →
      MvPowerSeries.coeff d (tail.subst ![a₀, a₁]) = 0 := by
    intro d hd
    have htr := MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (k := 2 * M)
      (f := tail) (a := ![a₀, a₁]) (fun t ↦ by fin_cases t <;> simp [ha₀, ha₁])
    have htr_d := congrArg (fun p : MvPolynomial (Fin 2) S ↦ p.coeff d) htr
    have hP0 : tail.truncTotal (2 * M) = 0 := by
      ext e
      rw [MvPowerSeries.coeff_truncTotal_eq_ite, AddMonoidAlgebra.coeff_zero]
      by_cases he : e.degree < 2 * M <;> simp [he, htail_deg]
    have hsub0 : MvPowerSeries.subst ![a₀, a₁] (0 : MvPowerSeries (Fin 2) R) = 0 := by
      rw [← MvPowerSeries.coe_substAlgHom hsub, map_zero]
    rw [hP0, MvPolynomial.coe_zero, hsub0, map_zero, AddMonoidAlgebra.coeff_zero,
      MvPowerSeries.coeff_truncTotal_eq_ite] at htr_d
    simpa [hd] using htr_d
  have hLHS_tail :
      lnorm (((mvEvalAt (R := S) (L := L) hx hy (tail.subst ![a₀, a₁]) : 𝒪[L]) : L)) ≤ ρ ^ M :=
    (lnorm_mvEvalAt_le_of_degree_ge hx hy (tail.subst ![a₀, a₁]) M hsubst_deg).trans
      (pow_le_pow_left₀ (le_max_of_le_left (lnorm_nonneg _)) (le_max_left _ _) M)
  have hRHS_tail :
      lnorm (((mvEvalAt (R := R) (L := L) hx₀ hy₁ tail : 𝒪[L]) : L)) ≤ ρ ^ M :=
    (lnorm_mvEvalAt_le_of_degree_ge hx₀ hy₁ tail M htail_deg).trans
      (pow_le_pow_left₀ (le_max_of_le_left (lnorm_nonneg _)) (le_max_right _ _) M)
  have hdiff : ((mvEvalAt (R := S) (L := L) hx hy (G.subst ![a₀, a₁]) : 𝒪[L]) : L) -
      ((mvEvalAt (R := R) (L := L) hx₀ hy₁ G : 𝒪[L]) : L) =
      ((mvEvalAt (R := S) (L := L) hx hy (tail.subst ![a₀, a₁]) : 𝒪[L]) : L) -
        ((mvEvalAt (R := R) (L := L) hx₀ hy₁ tail : 𝒪[L]) : L) := by
    conv_lhs =>
      rw [hG_eq, ← MvPowerSeries.coe_substAlgHom hsub, map_add, MvPowerSeries.coe_substAlgHom,
        map_add, map_add, hpoly P]
    simp [Subring.coe_add]
  rw [hdiff]
  exact (lnorm_sub_le _ _).trans (max_le hLHS_tail hRHS_tail)

/-- Two-variable evaluation commutes with univariate substitution `PowerSeries.subst a g`. -/
theorem mvEvalAt_powerSeries_subst {R S L : Type*} [CommRing R] [CommRing S] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R S]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L] [Algebra S 𝒪[L]] [Algebra S L]
    [IsScalarTower S 𝒪[L] L] [IsScalarTower R S L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L])
    (g : PowerSeries R) {a : MvPowerSeries (Fin 2) S} (ha : a.constantCoeff = 0) :
    mvEvalAt (R := S) (L := L) hx hy (PowerSeries.subst a g) =
      evalAtHom (R := R) (L := L) (mvEvalAt_mem_maximalIdeal hx hy ha) g := by
  have hsub : PowerSeries.subst a g =
      MvPowerSeries.subst ![a, a] ((g.map (algebraMap R S)).toMvPowerSeries (0 : Fin 2)) := by
    have hmap : PowerSeries.subst a g = PowerSeries.subst a (g.map (algebraMap R S)) := by
      ext e
      rw [PowerSeries.coeff_subst (.of_constantCoeff_zero ha),
        PowerSeries.coeff_subst (.of_constantCoeff_zero ha)]
      refine finsum_congr fun d ↦ ?_
      rw [PowerSeries.coeff_map, algebraMap_smul]
    have hfun : (fun _ : Fin 2 ↦ a) = ![a, a] := by ext i; fin_cases i <;> rfl
    have hconst : MvPowerSeries.HasSubst (fun _ : Fin 2 ↦ a) := by
      rw [hfun]
      exact MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero ha) (.of_constantCoeff_zero ha)
    have hst := PowerSeries.subst_toMvPowerSeries (i := (0 : Fin 2))
      (f := g.map (algebraMap R S)) hconst
    rw [hmap, ← hst, hfun]
  rw [hsub, mvEvalAt_subst hx hy ((g.map (algebraMap R S)).toMvPowerSeries (0 : Fin 2)) ha ha,
    mvEvalAt_toMvPowerSeries_zero, evalAtHom_map]

/-- Second-variable evaluation `mvEvalSecond` depends only on the value of the point in `𝓂[L]`.
-/
theorem mvEvalSecond_congr {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x₁ x₂ : 𝒪[L]} (hx₁ : x₁ ∈ 𝓂[L]) (hx₂ : x₂ ∈ 𝓂[L])
    (hx : x₁ = x₂) (H : MvPowerSeries (Fin 2) R) :
    mvEvalSecond (R := R) (L := L) hx₁ H = mvEvalSecond (R := R) (L := L) hx₂ H := by
  subst hx; rfl

/-- Two-variable evaluation `mvEvalAt` depends only on the values of the points in `𝓂[L]`. -/
theorem mvEvalAt_congr {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x₁ x₂ y₁ y₂ : 𝒪[L]} (hx₁ : x₁ ∈ 𝓂[L]) (hx₂ : x₂ ∈ 𝓂[L])
    (hy₁ : y₁ ∈ 𝓂[L]) (hy₂ : y₂ ∈ 𝓂[L]) (hx : x₁ = x₂) (hy : y₁ = y₂)
    (H : MvPowerSeries (Fin 2) R) :
    mvEvalAt (R := R) (L := L) hx₁ hy₁ H = mvEvalAt (R := R) (L := L) hx₂ hy₂ H := by
  subst hx; subst hy; rfl

/-- Univariate evaluation of a bivariate substitution `G.subst ![s₀, s₁]` equals `mvEvalAt` at
`(evalAtHom hz s₀, evalAtHom hz s₁)`. -/
theorem evalAtHom_mvSubst {R S L : Type*} [CommRing R] [CommRing S] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R S] [Algebra R 𝒪[L]]
    [Algebra R L] [IsScalarTower R 𝒪[L] L] [Algebra S 𝒪[L]] [Algebra S L]
    [IsScalarTower S 𝒪[L] L] [IsScalarTower R S L] {z : 𝒪[L]} (hz : z ∈ 𝓂[L])
    (G : MvPowerSeries (Fin 2) R) {s₀ s₁ : PowerSeries S} (hs₀ : s₀.constantCoeff = 0)
    (hs₁ : s₁.constantCoeff = 0) :
    evalAtHom (R := S) (L := L) hz (G.subst ![s₀, s₁]) =
      mvEvalAt (R := R) (L := L)
        (evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero hz hs₀)
        (evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero hz hs₁) G := by
  have hsub_s : PowerSeries.toMvPowerSeries (0 : Fin 2) (G.subst ![s₀, s₁]) =
      (G.map (algebraMap R S)).subst
        ![s₀.toMvPowerSeries (0 : Fin 2), s₁.toMvPowerSeries (0 : Fin 2)] := by
    have hmap : G.subst ![s₀, s₁] = (G.map (algebraMap R S)).subst ![s₀, s₁] := by
      refine MvPowerSeries.ext fun e ↦ ?_
      rw [MvPowerSeries.coeff_subst
          (MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero' hs₀)
            (.of_constantCoeff_zero' hs₁)),
        MvPowerSeries.coeff_subst
          (MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero' hs₀)
            (.of_constantCoeff_zero' hs₁))]
      refine finsum_congr fun d ↦ ?_
      rw [MvPowerSeries.coeff_map, algebraMap_smul]
    rw [hmap, PowerSeries.toMvPowerSeries_eq_subst]
    change MvPowerSeries.subst (fun _ : Unit ↦ MvPowerSeries.X (0 : Fin 2))
        (MvPowerSeries.subst ![s₀, s₁] (G.map (algebraMap R S))) = _
    have hb : MvPowerSeries.HasSubst (fun _ : Unit ↦ (MvPowerSeries.X (0 : Fin 2) :
        MvPowerSeries (Fin 2) S)) :=
      MvPowerSeries.HasSubst.mk (fun _ ↦ by simp) (fun _ ↦ Set.toFinite _)
    rw [MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero' hs₀) (.of_constantCoeff_zero' hs₁))
      hb]
    congr 1
    funext i
    change PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) (![s₀, s₁] i) =
      ![s₀.toMvPowerSeries (0 : Fin 2), s₁.toMvPowerSeries (0 : Fin 2)] i
    rw [← PowerSeries.toMvPowerSeries_eq_subst]
    fin_cases i <;> rfl
  have hs0' : (s₀.toMvPowerSeries (0 : Fin 2)).constantCoeff = 0 := by
    rw [PowerSeries.toMvPowerSeries_eq_subst]
    exact PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 0) _ hs₀
  have hs1' : (s₁.toMvPowerSeries (0 : Fin 2)).constantCoeff = 0 := by
    rw [PowerSeries.toMvPowerSeries_eq_subst]
    exact PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 0) _ hs₁
  rw [← mvEvalAt_toMvPowerSeries_zero hz (Ideal.zero_mem 𝓂[L]), hsub_s,
    mvEvalAt_subst hz (Ideal.zero_mem 𝓂[L]) (G.map (algebraMap R S)) hs0' hs1', mvEvalAt_map]
  exact mvEvalAt_congr _ _ _ _
    (mvEvalAt_toMvPowerSeries_zero hz (Ideal.zero_mem 𝓂[L]) s₀)
    (mvEvalAt_toMvPowerSeries_zero hz (Ideal.zero_mem 𝓂[L]) s₁) G

end MvEvalSecond

/-! ### 2. Convergent power series substitution and Weierstrass separation -/

section SubstMemMaximalIdeal

/-- For any power series `s` over a commutative ring `B` and `i ≤ k`, `s(0) ^ (k - i)` divides
the `i`-th coefficient of `s ^ k`. -/
theorem pow_dvd_coeff_pow_of_constantCoeff {B : Type*} [CommRing B] (s : PowerSeries B) :
    ∀ {i k : ℕ}, i ≤ k → s.constantCoeff ^ (k - i) ∣ PowerSeries.coeff i (s ^ k) := by
  intro i k hik
  have hs : s = PowerSeries.C s.constantCoeff + PowerSeries.X * shiftQuot s :=
    eq_add_of_sub_eq' (PowerSeries.sub_const_eq_X_mul_shift s)
  conv_rhs => rw [hs, (Commute.all _ _).add_pow k]
  rw [map_sum]
  refine Finset.dvd_sum fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  by_cases hkm : k - m ≤ i
  · have hpow_dvd : s.constantCoeff ^ (k - i) ∣ s.constantCoeff ^ m :=
      pow_dvd_pow s.constantCoeff (by omega)
    rw [← map_pow PowerSeries.C, mul_assoc, PowerSeries.coeff_C_mul]
    exact dvd_mul_of_dvd_left hpow_dvd _
  · have hikm : i < k - m := Nat.lt_of_not_le hkm
    rw [mul_assoc, ← map_pow PowerSeries.C, PowerSeries.coeff_C_mul, mul_pow, mul_assoc,
      PowerSeries.coeff_X_pow_mul']
    simp [hikm.not_ge]

private lemma lnorm_coeff_mul_le {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {A B : PowerSeries 𝒪[L]} {i : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ j ≤ i, lnorm ((PowerSeries.coeff j A : 𝒪[L]) : L) ≤ C) :
    lnorm ((PowerSeries.coeff i (A * B) : 𝒪[L]) : L) ≤ C := by
  rw [PowerSeries.coeff_mul,
    show ((∑ p ∈ Finset.antidiagonal i, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B :
      𝒪[L]) : L) = ∑ p ∈ Finset.antidiagonal i,
        ((PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B : 𝒪[L]) : L) from
      map_sum (SubringClass.subtype 𝒪[L]) _ _]
  refine lnorm_sum_le _ _ hC fun ab hab ↦ ?_
  have hab1 : ab.1 ≤ i := Finset.mem_antidiagonal.1 hab ▸ Nat.le_add_right _ _
  rw [MulMemClass.coe_mul, lnorm_mul]
  exact (mul_le_of_le_one_right (lnorm_nonneg _) (lnorm_integerRing_le_one _)).trans (hA ab.1 hab1)

section PrivateSubstHelpers

variable {R L : Type*} [CommRing R] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]

private lemma summable_lnorm_substMemMaximalIdeal {s : PowerSeries 𝒪[L]}
    (hs : s.constantCoeff ∈ 𝓂[L]) (g : PowerSeries R) (i : ℕ) :
    Summable fun k : ℕ ↦
      lnorm (PowerSeries.coeff k g • ((PowerSeries.coeff i (s ^ k) : 𝒪[L]) : L)) := by
  let c : L := (s.constantCoeff : L)
  have hc_lt : lnorm c < 1 := lnorm_lt_one_of_mem_maximalIdeal hs
  have hbound : ∀ k : ℕ,
      lnorm (PowerSeries.coeff k g • ((PowerSeries.coeff i (s ^ k) : 𝒪[L]) : L)) ≤
        (lnorm c) ^ (k - i) := by
    intro k
    rw [Algebra.smul_def, lnorm_mul, IsScalarTower.algebraMap_apply R 𝒪[L] L]
    refine (mul_le_of_le_one_left (lnorm_nonneg _) (lnorm_integerRing_le_one _)).trans ?_
    by_cases hik : i ≤ k
    · obtain ⟨q, hq⟩ := pow_dvd_coeff_pow_of_constantCoeff s hik
      have hqL : ((PowerSeries.coeff i (s ^ k) : 𝒪[L]) : L) = c ^ (k - i) * (q : L) := by
        simpa [c] using congrArg (fun z : 𝒪[L] ↦ (z : L)) hq
      rw [hqL, lnorm_mul, lnorm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (lnorm_nonneg _) _) (lnorm_integerRing_le_one q)
    · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
      exact lnorm_integerRing_le_one _
  have hsum_tail : Summable fun k : ℕ ↦ (lnorm c) ^ (k - i) := by
    rw [← summable_nat_add_iff i]
    simpa [Nat.add_sub_cancel_left] using summable_geometric_of_lt_one (lnorm_nonneg _) hc_lt
  exact Summable.of_nonneg_of_le (fun _ ↦ lnorm_nonneg _) hbound hsum_tail

private noncomputable def substMemMaximalIdealCoeff (s : PowerSeries 𝒪[L]) (g : PowerSeries R)
    (i : ℕ) : 𝒪[L] :=
  ⟨∑' k : ℕ, PowerSeries.coeff k g • ((PowerSeries.coeff i (s ^ k) : 𝒪[L]) : L), by
    refine mem_integerRing_of_lnorm_le_one ((lnorm_tsum_le _).trans (ciSup_le fun k ↦ ?_))
    rw [Algebra.smul_def, lnorm_mul, IsScalarTower.algebraMap_apply R 𝒪[L] L]
    exact (mul_le_of_le_one_left (lnorm_nonneg _) (lnorm_integerRing_le_one _)).trans
      (lnorm_integerRing_le_one _)⟩

private lemma lnorm_substMemMaximalIdealCoeff_le {s : PowerSeries 𝒪[L]}
    (hs : s.constantCoeff ∈ 𝓂[L]) {g : PowerSeries R} {N i : ℕ} (hi : i ≤ N)
    (hg : ∀ k : ℕ, k < N → PowerSeries.coeff k g = 0) :
    lnorm ((substMemMaximalIdealCoeff (R := R) (L := L) s g i : 𝒪[L]) : L) ≤
      (lnorm (s.constantCoeff : L)) ^ (N - i) := by
  have hc_lt : lnorm (s.constantCoeff : L) < 1 := lnorm_lt_one_of_mem_maximalIdeal hs
  refine (lnorm_tsum_le _).trans (ciSup_le fun k ↦ ?_)
  by_cases hk : k < N
  · simp [hg k hk, lnorm_zero, pow_nonneg (lnorm_nonneg _)]
  · obtain ⟨q, hq⟩ := pow_dvd_coeff_pow_of_constantCoeff s (hi.trans (Nat.le_of_not_lt hk))
    have hqL : ((PowerSeries.coeff i (s ^ k) : 𝒪[L]) : L) =
        (s.constantCoeff : L) ^ (k - i) * (q : L) := by
      simpa using congrArg (fun z : 𝒪[L] ↦ (z : L)) hq
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R 𝒪[L] L, hqL, lnorm_mul, lnorm_mul,
      lnorm_pow]
    refine (mul_le_of_le_one_left (mul_nonneg (pow_nonneg (lnorm_nonneg _) _) (lnorm_nonneg _))
      (lnorm_integerRing_le_one _)).trans ?_
    exact (mul_le_of_le_one_right (pow_nonneg (lnorm_nonneg _) _)
      (lnorm_integerRing_le_one _)).trans
        (pow_le_pow_of_le_one (lnorm_nonneg _) hc_lt.le (by omega))

private noncomputable def substMemMaximalIdealFun (s : PowerSeries 𝒪[L]) (g : PowerSeries R) :
    PowerSeries 𝒪[L] :=
  PowerSeries.mk (substMemMaximalIdealCoeff (R := R) (L := L) s g)

private lemma substMemMaximalIdealFun_add {s : PowerSeries 𝒪[L]}
    (hs : s.constantCoeff ∈ 𝓂[L]) (g₁ g₂ : PowerSeries R) :
    substMemMaximalIdealFun (R := R) (L := L) s (g₁ + g₂) =
      substMemMaximalIdealFun (R := R) (L := L) s g₁ +
        substMemMaximalIdealFun (R := R) (L := L) s g₂ := by
  refine PowerSeries.ext fun i ↦ Subtype.ext ?_
  rw [map_add (PowerSeries.coeff i), Subring.coe_add]
  simp only [substMemMaximalIdealFun, PowerSeries.coeff_mk]
  change (∑' k : ℕ, PowerSeries.coeff k (g₁ + g₂) • ((PowerSeries.coeff i (s ^ k) : 𝒪[L]) : L)) =
    (∑' k : ℕ, PowerSeries.coeff k g₁ • ((PowerSeries.coeff i (s ^ k) : 𝒪[L]) : L)) +
      (∑' k : ℕ, PowerSeries.coeff k g₂ • ((PowerSeries.coeff i (s ^ k) : 𝒪[L]) : L))
  have h1 := summable_of_summable_lnorm (summable_lnorm_substMemMaximalIdeal hs g₁ i)
  have h2 := summable_of_summable_lnorm (summable_lnorm_substMemMaximalIdeal hs g₂ i)
  simp_rw [map_add, add_smul]
  exact h1.tsum_add h2

private lemma substMemMaximalIdealFun_monomial (s : PowerSeries 𝒪[L]) (n : ℕ) (r : R) :
    substMemMaximalIdealFun (R := R) (L := L) s (PowerSeries.monomial n r) =
      PowerSeries.C (algebraMap R 𝒪[L] r) * s ^ n := by
  refine PowerSeries.ext fun i ↦ Subtype.ext ?_
  rw [substMemMaximalIdealFun, PowerSeries.coeff_mk]
  change (∑' k : ℕ, PowerSeries.coeff k (PowerSeries.monomial n r) •
      ((PowerSeries.coeff i (s ^ k) : 𝒪[L]) : L)) =
    ((PowerSeries.coeff i (PowerSeries.C (algebraMap R 𝒪[L] r) * s ^ n) : 𝒪[L]) : L)
  have hsingle : (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.monomial n r) •
      ((PowerSeries.coeff i (s ^ k) : 𝒪[L]) : L)) =
      fun k : ℕ ↦ if k = n then r • ((PowerSeries.coeff i (s ^ n) : 𝒪[L]) : L) else 0 := by
    ext k
    rw [PowerSeries.coeff_monomial]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn]
  rw [hsingle, tsum_ite_eq, PowerSeries.coeff_C_mul, MulMemClass.coe_mul, Algebra.smul_def,
    IsScalarTower.algebraMap_apply R 𝒪[L] L]
  rfl

private lemma substMemMaximalIdealFun_coe_polynomial {s : PowerSeries 𝒪[L]}
    (hs : s.constantCoeff ∈ 𝓂[L]) (P : Polynomial R) :
    substMemMaximalIdealFun (R := R) (L := L) s (P : PowerSeries R) =
      Polynomial.aeval s (P.map (algebraMap R 𝒪[L])) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coe_add, substMemMaximalIdealFun_add hs, hp, hq, Polynomial.map_add, map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]
    have hmon : PowerSeries.C a * (PowerSeries.X : PowerSeries R) ^ n =
        PowerSeries.monomial n a := by
      ext k
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_monomial]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn]
    rw [hmon, substMemMaximalIdealFun_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X]
    rfl

private lemma substMemMaximalIdealFun_mul {s : PowerSeries 𝒪[L]}
    (hs : s.constantCoeff ∈ 𝓂[L]) (g₁ g₂ : PowerSeries R) :
    substMemMaximalIdealFun (R := R) (L := L) s (g₁ * g₂) =
      substMemMaximalIdealFun (R := R) (L := L) s g₁ *
        substMemMaximalIdealFun (R := R) (L := L) s g₂ := by
  have hc_lt : lnorm (s.constantCoeff : L) < 1 := lnorm_lt_one_of_mem_maximalIdeal hs
  refine PowerSeries.ext fun i ↦ Subtype.ext (eq_of_forall_lnorm_sub_le_pow (lnorm_nonneg _)
    hc_lt fun M ↦ ?_)
  let N := i + M
  let P₁ := g₁.trunc N
  let P₂ := g₂.trunc N
  let t₁ : PowerSeries R := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + N) g₁
  let t₂ : PowerSeries R := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + N) g₂
  have hg₁ : g₁ = (P₁ : PowerSeries R) + PowerSeries.X ^ N * t₁ := by
    rw [add_comm]; exact PowerSeries.eq_X_pow_mul_shift_add_trunc N g₁
  have hg₂ : g₂ = (P₂ : PowerSeries R) + PowerSeries.X ^ N * t₂ := by
    rw [add_comm]; exact PowerSeries.eq_X_pow_mul_shift_add_trunc N g₂
  have hmul : g₁ * g₂ = ((P₁ * P₂ : Polynomial R) : PowerSeries R) +
      PowerSeries.X ^ N * (t₁ * g₂ + (P₁ : PowerSeries R) * t₂) := by
    conv_lhs => rw [hg₁]
    rw [add_mul, Polynomial.coe_mul]
    conv_lhs => arg 1; arg 2; rw [hg₂]
    ring
  have hLHS_decomp :
      substMemMaximalIdealFun (R := R) (L := L) s (g₁ * g₂) =
        substMemMaximalIdealFun (R := R) (L := L) s ((P₁ * P₂ : Polynomial R) : PowerSeries R) +
          substMemMaximalIdealFun (R := R) (L := L) s
            (PowerSeries.X ^ N * (t₁ * g₂ + (P₁ : PowerSeries R) * t₂)) := by
    rw [hmul, substMemMaximalIdealFun_add hs]
  have hRHS_decomp :
      substMemMaximalIdealFun (R := R) (L := L) s g₁ *
          substMemMaximalIdealFun (R := R) (L := L) s g₂ =
        substMemMaximalIdealFun (R := R) (L := L) s (P₁ : PowerSeries R) *
          substMemMaximalIdealFun (R := R) (L := L) s (P₂ : PowerSeries R) +
          (substMemMaximalIdealFun (R := R) (L := L) s (PowerSeries.X ^ N * t₁) *
            substMemMaximalIdealFun (R := R) (L := L) s g₂ +
            substMemMaximalIdealFun (R := R) (L := L) s (P₁ : PowerSeries R) *
              substMemMaximalIdealFun (R := R) (L := L) s (PowerSeries.X ^ N * t₂)) := by
    have hLHS1 := congrArg (substMemMaximalIdealFun (R := R) (L := L) s) hg₁
    have hLHS2 := congrArg (substMemMaximalIdealFun (R := R) (L := L) s) hg₂
    rw [substMemMaximalIdealFun_add hs] at hLHS1 hLHS2
    rw [hLHS1, add_mul]
    conv_lhs => arg 1; arg 2; rw [hLHS2]
    ring
  have hpoly :
      substMemMaximalIdealFun (R := R) (L := L) s ((P₁ * P₂ : Polynomial R) : PowerSeries R) =
        substMemMaximalIdealFun (R := R) (L := L) s (P₁ : PowerSeries R) *
          substMemMaximalIdealFun (R := R) (L := L) s (P₂ : PowerSeries R) := by
    rw [substMemMaximalIdealFun_coe_polynomial hs, substMemMaximalIdealFun_coe_polynomial hs,
      substMemMaximalIdealFun_coe_polynomial hs, Polynomial.map_mul, map_mul]
  have hX_norm : ∀ (u : PowerSeries R) (j : ℕ), j ≤ i →
      lnorm ((PowerSeries.coeff j (substMemMaximalIdealFun (R := R) (L := L) s
          (PowerSeries.X ^ N * u)) : 𝒪[L]) : L) ≤ (lnorm (s.constantCoeff : L)) ^ M := by
    intro u j hj
    rw [substMemMaximalIdealFun, PowerSeries.coeff_mk]
    have hle := lnorm_substMemMaximalIdealCoeff_le hs (R := R) (L := L)
      (g := PowerSeries.X ^ N * u) (N := N) (i := j)
      (hj.trans (Nat.le_add_right i M)) fun k hk ↦ by
        rw [PowerSeries.coeff_X_pow_mul']; simp [hk.not_ge]
    exact hle.trans (pow_le_pow_of_le_one (lnorm_nonneg _) hc_lt.le (by omega))
  have h1 := hX_norm (t₁ * g₂ + (P₁ : PowerSeries R) * t₂) i le_rfl
  have h2 := lnorm_coeff_mul_le (B := substMemMaximalIdealFun (R := R) (L := L) s g₂)
    (pow_nonneg (lnorm_nonneg _) M) (hX_norm t₁)
  have h3 : lnorm ((PowerSeries.coeff i (substMemMaximalIdealFun (R := R) (L := L) s
      (P₁ : PowerSeries R) * substMemMaximalIdealFun (R := R) (L := L) s
        (PowerSeries.X ^ N * t₂)) : 𝒪[L]) : L) ≤ (lnorm (s.constantCoeff : L)) ^ M := by
    rw [mul_comm]
    exact lnorm_coeff_mul_le (pow_nonneg (lnorm_nonneg _) M) (hX_norm t₂)
  rw [hLHS_decomp, hRHS_decomp, hpoly, map_add (PowerSeries.coeff i),
    map_add (PowerSeries.coeff i), map_add (PowerSeries.coeff i), Subring.coe_add,
    Subring.coe_add, Subring.coe_add, add_sub_add_left_eq_sub]
  exact (lnorm_sub_le _ _).trans (max_le h1 ((lnorm_add_le _ _).trans (max_le h2 h3)))

end PrivateSubstHelpers

/-- Convergent substitution of a power series `s ∈ 𝒪[L]⟦T⟧` with `s(0) ∈ 𝓂[L]` into
`PowerSeries R` as an `R`-algebra homomorphism `PowerSeries R →ₐ[R] PowerSeries 𝒪[L]`. -/
noncomputable def substMemMaximalIdeal {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {s : PowerSeries 𝒪[L]} (hs : s.constantCoeff ∈ 𝓂[L]) :
    PowerSeries R →ₐ[R] PowerSeries 𝒪[L] where
  toFun := substMemMaximalIdealFun (R := R) (L := L) s
  map_one' := by
    have h1 : (1 : PowerSeries R) = PowerSeries.monomial 0 1 := by
      ext k; simp [PowerSeries.coeff_one]
    rw [h1, substMemMaximalIdealFun_monomial, map_one, map_one, pow_zero, mul_one]
  map_mul' := substMemMaximalIdealFun_mul hs
  map_zero' := by
    have h0 : (0 : PowerSeries R) = PowerSeries.monomial 0 0 := by simp
    rw [h0, substMemMaximalIdealFun_monomial, map_zero, map_zero, zero_mul]
  map_add' := substMemMaximalIdealFun_add hs
  commutes' r := by
    simp only [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
      ← PowerSeries.monomial_zero_eq_C, substMemMaximalIdealFun_monomial, pow_zero, mul_one]

/-- Convergent substitution `substMemMaximalIdeal hs` sends `PowerSeries.X` to `s`. -/
@[simp]
theorem substMemMaximalIdeal_X {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {s : PowerSeries 𝒪[L]} (hs : s.constantCoeff ∈ 𝓂[L]) :
    substMemMaximalIdeal (R := R) (L := L) hs PowerSeries.X = s := by
  change substMemMaximalIdealFun (R := R) (L := L) s (PowerSeries.monomial 1 1) = s
  rw [substMemMaximalIdealFun_monomial, map_one, map_one, one_mul, pow_one]

/-- On a polynomial `P : Polynomial R`, `substMemMaximalIdeal hs` agrees with
`Polynomial.aeval s (P.map (algebraMap R 𝒪[L]))`. -/
theorem substMemMaximalIdeal_coe_polynomial {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {s : PowerSeries 𝒪[L]} (hs : s.constantCoeff ∈ 𝓂[L])
    (P : Polynomial R) :
    substMemMaximalIdeal (R := R) (L := L) hs (P : PowerSeries R) =
      Polynomial.aeval s (P.map (algebraMap R 𝒪[L])) :=
  substMemMaximalIdealFun_coe_polynomial hs P

/-- For every `i`, the `i`-th coefficient of `substMemMaximalIdeal hs g` is the unconditional
sum `∑' k, PowerSeries.coeff k g • (PowerSeries.coeff i (s ^ k) : L)` in `L`. -/
theorem hasSum_coeff_substMemMaximalIdeal {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {s : PowerSeries 𝒪[L]} (hs : s.constantCoeff ∈ 𝓂[L])
    (g : PowerSeries R) (i : ℕ) :
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k g • ((PowerSeries.coeff i (s ^ k) : 𝒪[L]) : L))
      ((PowerSeries.coeff i (substMemMaximalIdeal (R := R) (L := L) hs g) : 𝒪[L]) : L) := by
  change HasSum _ ((PowerSeries.coeff i (substMemMaximalIdealFun (R := R) (L := L) s g) : 𝒪[L]) : L)
  rw [substMemMaximalIdealFun, PowerSeries.coeff_mk]
  exact (summable_of_summable_lnorm (summable_lnorm_substMemMaximalIdeal hs g i)).hasSum

/-- Evaluating `substMemMaximalIdeal hs g` at `z ∈ 𝓂[L]` equals evaluating `g` at
`evalAtHom hz s`. -/
theorem evalAtHom_substMemMaximalIdeal {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {z : 𝒪[L]} (hz : z ∈ 𝓂[L]) {s : PowerSeries 𝒪[L]}
    (hs : s.constantCoeff ∈ 𝓂[L]) (g : PowerSeries R) :
    evalAtHom (R := 𝒪[L]) (L := L) hz (substMemMaximalIdeal (R := R) (L := L) hs g) =
      evalAtHom (R := R) (L := L)
        (evalAtHom_mem_maximalIdeal_of_constantCoeff_mem (R := 𝒪[L]) (L := L) (s := s) hz
          (by rw [Algebra.algebraMap_self_apply]; exact hs)) g := by
  let hz_s := evalAtHom_mem_maximalIdeal_of_constantCoeff_mem (R := 𝒪[L]) (L := L) (s := s) hz
    (by rw [Algebra.algebraMap_self_apply]; exact hs)
  let ρ := max (lnorm (z : L)) (lnorm (s.constantCoeff : L))
  have hρ0 : 0 ≤ ρ := le_max_of_le_left (lnorm_nonneg _)
  have hρ1 : ρ < 1 :=
    max_lt (lnorm_lt_one_of_mem_maximalIdeal hz) (lnorm_lt_one_of_mem_maximalIdeal hs)
  refine Subtype.ext (eq_of_forall_lnorm_sub_le_pow hρ0 hρ1 fun M ↦ ?_)
  let P := g.trunc (2 * M)
  let tail := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 2 * M) g
  have hg : g = PowerSeries.X ^ (2 * M) * tail + (P : PowerSeries R) :=
    PowerSeries.eq_X_pow_mul_shift_add_trunc (2 * M) g
  have hpoly : evalAtHom hz (substMemMaximalIdeal hs (P : PowerSeries R)) =
      evalAtHom hz_s (P : PowerSeries R) := by
    rw [substMemMaximalIdeal_coe_polynomial, evalAtHom_coe_polynomial]
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        map_mul, AlgHom.commutes, map_pow]
  have htail_val :
      lnorm (((evalAtHom hz (substMemMaximalIdeal hs (PowerSeries.X ^ (2 * M) * tail)) :
        𝒪[L]) : L)) ≤ ρ ^ M := by
    refine lnorm_evalAtHom_le_of_coeff_lt hz _ M hρ0 (le_max_left _ _) fun i him ↦ ?_
    have hu_coeff : PowerSeries.coeff i
        (substMemMaximalIdeal hs (PowerSeries.X ^ (2 * M) * tail)) =
        substMemMaximalIdealCoeff (R := R) (L := L) s (PowerSeries.X ^ (2 * M) * tail) i := by
      change PowerSeries.coeff i
        (substMemMaximalIdealFun (R := R) (L := L) s (PowerSeries.X ^ (2 * M) * tail)) = _
      rw [substMemMaximalIdealFun, PowerSeries.coeff_mk]
    rw [hu_coeff]
    have hu_norm := lnorm_substMemMaximalIdealCoeff_le hs (R := R) (L := L)
      (g := PowerSeries.X ^ (2 * M) * tail) (N := 2 * M) (i := i) (by omega) fun k hk ↦ by
        rw [PowerSeries.coeff_X_pow_mul']; simp [hk.not_ge]
    exact hu_norm.trans ((pow_le_pow_left₀ (lnorm_nonneg _)
      (le_max_right _ _) (2 * M - i)).trans (pow_le_pow_of_le_one hρ0 hρ1.le (by omega)))
  have hRHS_val :
      lnorm (((evalAtHom hz_s (PowerSeries.X ^ (2 * M) * tail) : 𝒪[L]) : L)) ≤ ρ ^ M := by
    rw [map_mul, map_pow, evalAtHom_X, Subring.coe_mul, SubmonoidClass.coe_pow, lnorm_mul,
      lnorm_pow]
    refine (mul_le_of_le_one_right (pow_nonneg (lnorm_nonneg _) _)
      (lnorm_integerRing_le_one _)).trans ?_
    have hz_s_norm : lnorm (evalAtHom hz s : L) ≤ ρ := by
      have hs_eq : s = PowerSeries.C s.constantCoeff + PowerSeries.X * shiftQuot s :=
        eq_add_of_sub_eq' (PowerSeries.sub_const_eq_X_mul_shift s)
      rw [hs_eq, map_add, map_mul, evalAtHom_X, PowerSeries.C_eq_algebraMap, AlgHom.commutes,
        Algebra.algebraMap_self_apply, Subring.coe_add, Subring.coe_mul]
      refine (lnorm_add_le _ _).trans (max_le (le_max_right _ _) ?_)
      rw [lnorm_mul]
      exact (mul_le_of_le_one_right (lnorm_nonneg _) (lnorm_integerRing_le_one _)).trans
        (le_max_left _ _)
    exact (pow_le_pow_left₀ (lnorm_nonneg _) hz_s_norm (2 * M)).trans
      (pow_le_pow_of_le_one hρ0 hρ1.le (by omega))
  have hdiff : ((evalAtHom hz (substMemMaximalIdeal hs g) : 𝒪[L]) : L) -
      ((evalAtHom hz_s g : 𝒪[L]) : L) =
      ((evalAtHom hz (substMemMaximalIdeal hs (PowerSeries.X ^ (2 * M) * tail)) : 𝒪[L]) : L) -
        ((evalAtHom hz_s (PowerSeries.X ^ (2 * M) * tail) : 𝒪[L]) : L) := by
    conv_lhs => rw [hg, map_add, map_add, map_add, hpoly]
    simp [Subring.coe_add]
  rw [hdiff]
  exact (lnorm_sub_le _ _).trans (max_le htail_val hRHS_val)

/-- Two power series over `𝒪[L]` that agree at every evaluation point in `𝓂[L]` are equal. -/
theorem eq_of_forall_evalAtHom_eq {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {g₁ g₂ : PowerSeries 𝒪[L]}
    (h : ∀ {z : 𝒪[L]} (hz : z ∈ 𝓂[L]), evalAtHom (R := 𝒪[L]) (L := L) hz g₁ =
      evalAtHom (R := 𝒪[L]) (L := L) hz g₂) : g₁ = g₂ := by
  classical
  by_contra hne
  let d := g₁ - g₂
  have hd : d ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have _ : IsAdicComplete 𝓂[L] 𝒪[L] := isAdicComplete_maximalIdeal_integerRing
  obtain ⟨m, P, u, _, _, hPdist, hd_eq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit hπ hd
  have hP_ne : P.map (algebraMap 𝒪[L] L) ≠ 0 := (hPdist.monic.map (algebraMap 𝒪[L] L)).ne_zero
  have hpi_mem : π ∈ 𝓂[L] := (IsLocalRing.mem_maximalIdeal π).2 (mem_nonunits_iff.2 hπ.not_isUnit)
  have hroot : ∀ k : ℕ, (P.map (algebraMap 𝒪[L] L)).IsRoot ((π ^ (k + 1) : 𝒪[L]) : L) := by
    intro k
    have hpow_mem : π ^ (k + 1) ∈ 𝓂[L] := Ideal.pow_mem_of_mem _ hpi_mem _ (Nat.succ_pos k)
    have h0 : evalAtHom (R := 𝒪[L]) (L := L) hpow_mem d = 0 := by simp [d, h hpow_mem]
    rw [hd_eq, map_mul, map_mul, PowerSeries.C_eq_algebraMap, AlgHom.commutes,
      Algebra.algebraMap_self_apply, evalAtHom_coe_polynomial, Algebra.algebraMap_self,
      Polynomial.map_id] at h0
    have hu_unit : IsUnit (evalAtHom (R := 𝒪[L]) (L := L) hpow_mem (u : PowerSeries 𝒪[L])) :=
      u.isUnit.map (evalAtHom (R := 𝒪[L]) (L := L) hpow_mem)
    have hup0 : evalAtHom hpow_mem u * Polynomial.aeval (π ^ (k + 1)) P = 0 :=
      (mul_eq_zero.1 (by simpa [mul_assoc] using h0)).resolve_left (pow_ne_zero m hπ.ne_zero)
    have hp0 : Polynomial.aeval (π ^ (k + 1)) P = 0 := hu_unit.mul_right_eq_zero.1 hup0
    have hpL := congrArg (algebraMap 𝒪[L] L) hp0
    rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, map_zero] at hpL
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    have hhom := Polynomial.hom_eval₂ P (RingHom.id 𝒪[L]) (algebraMap 𝒪[L] L) (π ^ (k + 1))
    rw [RingHom.comp_id, Polynomial.eval₂_id] at hhom
    exact hhom.symm.trans hpL
  let S := Finset.image (fun k : ℕ ↦ ((π ^ (k + 1) : 𝒪[L]) : L))
    (Finset.range ((P.map (algebraMap 𝒪[L] L)).natDegree + 1))
  have hinj : Function.Injective (fun k : ℕ ↦ ((π ^ (k + 1) : 𝒪[L]) : L)) := by
    intro a b hab
    have hnorm_lt : lnorm (π : L) < 1 := lnorm_lt_one_of_mem_maximalIdeal hpi_mem
    have hnorm_pos : 0 < lnorm (π : L) :=
      (lnorm_nonneg _).lt_of_ne' (fun h0 ↦ Subtype.coe_ne_coe.2 hπ.ne_zero (lnorm_eq_zero.1 h0))
    have hpow : lnorm (π : L) ^ (a + 1) = lnorm (π : L) ^ (b + 1) := by
      simpa [SubmonoidClass.coe_pow, lnorm_pow] using congrArg lnorm hab
    have heq := (pow_right_strictAnti₀ hnorm_pos hnorm_lt).injective hpow
    omega
  have hS_sub : S.val ⊆ (P.map (algebraMap 𝒪[L] L)).roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact (Polynomial.mem_roots hP_ne).2 (hroot k)
  have hcard_le := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.2 hS_sub)
  have hS_card : S.card = (P.map (algebraMap 𝒪[L] L)).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hroots_le := Polynomial.card_roots' (P.map (algebraMap 𝒪[L] L))
  change S.card ≤ (P.map (algebraMap 𝒪[L] L)).roots.card at hcard_le
  omega

/-- Convergent substitution at `PowerSeries.X` equals coefficientwise base change
`g.map (algebraMap R 𝒪[L])`. -/
@[simp]
theorem substMemMaximalIdeal_X_eq_map {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] (g : PowerSeries R) :
    substMemMaximalIdeal (R := R) (L := L) (s := PowerSeries.X)
      (by simp) g = g.map (algebraMap R 𝒪[L]) := by
  refine eq_of_forall_evalAtHom_eq fun {z} hz ↦ ?_
  rw [evalAtHom_substMemMaximalIdeal hz _ g, evalAtHom_map hz g]
  exact evalAtHom_congr _ hz (by simp) g

/-- Convergent substitution at a constant series `PowerSeries.C x` (`x ∈ 𝓂[L]`) returns
`PowerSeries.C (evalAtHom hx g)`. -/
@[simp]
theorem substMemMaximalIdeal_C_eq {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) (g : PowerSeries R) :
    substMemMaximalIdeal (R := R) (L := L) (s := PowerSeries.C x)
      (by simpa using hx) g = PowerSeries.C (evalAtHom (R := R) (L := L) hx g) := by
  refine eq_of_forall_evalAtHom_eq fun {z} hz ↦ ?_
  rw [evalAtHom_substMemMaximalIdeal hz _ g]
  trans evalAtHom (R := R) (L := L) hx g
  · refine evalAtHom_congr _ hx ?_ g
    rw [PowerSeries.C_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self_apply]
  · rw [PowerSeries.C_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self_apply]

/-- The constant coefficient of `substMemMaximalIdeal hs g` equals `evalAtHom hs g`. -/
@[simp]
theorem constantCoeff_substMemMaximalIdeal {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {s : PowerSeries 𝒪[L]} (hs : s.constantCoeff ∈ 𝓂[L])
    (g : PowerSeries R) :
    (substMemMaximalIdeal (R := R) (L := L) hs g).constantCoeff =
      evalAtHom (R := R) (L := L) hs g := by
  have hev := evalAtHom_substMemMaximalIdeal (R := R) (L := L) (Ideal.zero_mem 𝓂[L]) hs g
  have h0 : evalAtHom (R := 𝒪[L]) (L := L) (Ideal.zero_mem 𝓂[L])
      (substMemMaximalIdeal (R := R) (L := L) hs g) =
      (substMemMaximalIdeal (R := R) (L := L) hs g).constantCoeff :=
    Subtype.ext (by rw [coe_evalAtHom_apply, Subring.coe_zero, PowerSeries.evalAt_at_zero]; rfl)
  rw [← h0, hev]
  refine evalAtHom_congr _ hs ?_ g
  exact Subtype.ext (by rw [coe_evalAtHom_apply, Subring.coe_zero, PowerSeries.evalAt_at_zero]; rfl)

/-- Convergent substitution `substMemMaximalIdeal hs` commutes with formal substitution
`g.subst h` when `h.constantCoeff = 0`. -/
theorem substMemMaximalIdeal_subst {R S L : Type*} [CommRing R] [CommRing S] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R S]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L] [Algebra S 𝒪[L]] [Algebra S L]
    [IsScalarTower S 𝒪[L] L] [IsScalarTower R S L] {s : PowerSeries 𝒪[L]}
    (hs : s.constantCoeff ∈ 𝓂[L]) {h : PowerSeries S} (hh : h.constantCoeff = 0)
    (g : PowerSeries R) :
    substMemMaximalIdeal (R := S) (L := L) hs (g.subst h) =
      substMemMaximalIdeal (R := R) (L := L)
        (show (substMemMaximalIdeal (R := S) (L := L) hs h).constantCoeff ∈ 𝓂[L] by
          rw [constantCoeff_substMemMaximalIdeal]
          exact evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero hs hh) g := by
  refine eq_of_forall_evalAtHom_eq fun {z} hz ↦ ?_
  rw [evalAtHom_substMemMaximalIdeal hz _ (g.subst h),
    evalAtHom_substMemMaximalIdeal hz _ g, evalAtHom_subst _ hh]
  refine evalAtHom_congr _ _ ?_ g
  rw [evalAtHom_substMemMaximalIdeal hz hs h]

/-- Composition of two convergent substitutions
`substMemMaximalIdeal hs₂ ∘ substMemMaximalIdeal hs₁` equals convergent substitution at
`substMemMaximalIdeal hs₂ s₁`. -/
theorem substMemMaximalIdeal_comp {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {s₁ s₂ : PowerSeries 𝒪[L]} (hs₁ : s₁.constantCoeff ∈ 𝓂[L])
    (hs₂ : s₂.constantCoeff ∈ 𝓂[L]) (g : PowerSeries R) :
    substMemMaximalIdeal (R := 𝒪[L]) (L := L) hs₂
        (substMemMaximalIdeal (R := R) (L := L) hs₁ g) =
      substMemMaximalIdeal (R := R) (L := L)
        (show (substMemMaximalIdeal (R := 𝒪[L]) (L := L) hs₂ s₁).constantCoeff ∈ 𝓂[L] by
          rw [constantCoeff_substMemMaximalIdeal]
          exact evalAtHom_mem_maximalIdeal_of_constantCoeff_mem hs₂ (by simpa using hs₁)) g := by
  refine eq_of_forall_evalAtHom_eq fun {z} hz ↦ ?_
  rw [evalAtHom_substMemMaximalIdeal hz hs₂, evalAtHom_substMemMaximalIdeal _ hs₁,
    evalAtHom_substMemMaximalIdeal hz _ g]
  refine evalAtHom_congr _ _ ?_ g
  rw [evalAtHom_substMemMaximalIdeal hz hs₂ s₁]

/-- Convergent substitution `substMemMaximalIdeal` depends only on the value of `s`. -/
theorem substMemMaximalIdeal_congr {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {s₁ s₂ : PowerSeries 𝒪[L]} (hs₁ : s₁.constantCoeff ∈ 𝓂[L])
    (hs₂ : s₂.constantCoeff ∈ 𝓂[L]) (hs : s₁ = s₂) (g : PowerSeries R) :
    substMemMaximalIdeal (R := R) (L := L) hs₁ g =
      substMemMaximalIdeal (R := R) (L := L) hs₂ g := by
  subst hs; rfl

/-- Convergent substitution commutes with scalar extension `R → S` on `PowerSeries R`. -/
theorem substMemMaximalIdeal_map_algebraMap {R S L : Type*} [CommRing R] [CommRing S] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R S]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L] [Algebra S 𝒪[L]] [Algebra S L]
    [IsScalarTower S 𝒪[L] L] [IsScalarTower R S L] {s : PowerSeries 𝒪[L]}
    (hs : s.constantCoeff ∈ 𝓂[L]) (g : PowerSeries R) :
    substMemMaximalIdeal (R := S) (L := L) hs (g.map (algebraMap R S)) =
      substMemMaximalIdeal (R := R) (L := L) hs g := by
  refine eq_of_forall_evalAtHom_eq fun {z} hz ↦ ?_
  rw [evalAtHom_substMemMaximalIdeal hz hs, evalAtHom_substMemMaximalIdeal hz hs, evalAtHom_map]

/-- Base change along an algebraic extension of nonarchimedean local fields `L / E` commutes with
`substMemMaximalIdeal`. -/
theorem map_substMemMaximalIdeal {R E L : Type*} [CommRing R] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[E]] [Algebra R E]
    [IsScalarTower R 𝒪[E] E] [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]
    [Algebra E L] [IsScalarTower R E L] [ValuativeExtension E L] [Algebra.IsAlgebraic E L]
    {s : PowerSeries 𝒪[E]} (hs : s.constantCoeff ∈ 𝓂[E])
    (hsL : algebraMap 𝒪[E] 𝒪[L] s.constantCoeff ∈ 𝓂[L]) (g : PowerSeries R) :
    (substMemMaximalIdeal (R := R) (L := E) hs g).map (algebraMap 𝒪[E] 𝒪[L]) =
      substMemMaximalIdeal (R := R) (L := L) (s := s.map (algebraMap 𝒪[E] 𝒪[L]))
        (by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
            PowerSeries.coeff_zero_eq_constantCoeff]
          exact hsL) g := by
  refine PowerSeries.ext fun i ↦ Subtype.ext ?_
  rw [PowerSeries.coeff_map]
  change algebraMap E L ((PowerSeries.coeff i (substMemMaximalIdeal hs g) : 𝒪[E]) : E) =
    ((PowerSeries.coeff i (substMemMaximalIdeal (s := s.map (algebraMap 𝒪[E] 𝒪[L])) _ g) :
      𝒪[L]) : L)
  have hcont : Continuous (algebraMap E L) :=
    TauCeti.continuous_algebraMap_of_valuativeExtension E L
  have hsE := (hasSum_coeff_substMemMaximalIdeal hs g i).map (algebraMap E L).toAddMonoidHom hcont
  have hsE' : HasSum (fun k : ℕ ↦ algebraMap E L
      (PowerSeries.coeff k g • ((PowerSeries.coeff i (s ^ k) : 𝒪[E]) : E)))
      (algebraMap E L ((PowerSeries.coeff i (substMemMaximalIdeal hs g) : 𝒪[E]) : E)) := hsE
  have hsL' := hasSum_coeff_substMemMaximalIdeal (R := R) (L := L)
    (s := s.map (algebraMap 𝒪[E] 𝒪[L]))
    (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff]
      exact hsL) g i
  have heq : (fun k : ℕ ↦ algebraMap E L
      (PowerSeries.coeff k g • ((PowerSeries.coeff i (s ^ k) : 𝒪[E]) : E))) =
      fun k : ℕ ↦ PowerSeries.coeff k g •
        ((PowerSeries.coeff i ((s.map (algebraMap 𝒪[E] 𝒪[L])) ^ k) : 𝒪[L]) : L) := by
    ext k
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply R E L,
      ← map_pow (PowerSeries.map (algebraMap 𝒪[E] 𝒪[L])), PowerSeries.coeff_map]
    rfl
  rw [heq] at hsE'
  exact hsE'.unique hsL'

end SubstMemMaximalIdeal

end PaperLib.LubinTate
