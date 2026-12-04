module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.ColemanNormIteration

import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

/-!
# Higher Contraction Estimates and Weierstrass Uniqueness for Coleman's Operator

Over a finite unramified extension `K / K₀` of nonarchimedean local fields, a uniformizer
`π : 𝒪[K₀]` (`CharP 𝓀[K₀] p`, `Nat.card 𝓀[K₀] = p ^ r`), a Frobenius series `f ∈ 𝒪[K₀]⟦T⟧`,
and a Lubin--Tate division tower `T : LubinTateTower f Ω`, this module establishes the higher
modulus contraction estimates and Weierstrass uniqueness results needed for Coleman's isomorphism:

1. **Contraction in `(π^M, T^D)`**:
   `colemanNorm_sub_mem_ideal_succ_of_mem_ideal` and
   `colemanStep_sub_mem_ideal_succ_of_mem_ideal` refine congruences from `(π^M, T^{q(M+D)})`
   to `(π^{M+1}, T^D)` for `M ≥ 1`, iterating via `colemanStepReq` and
   `colemanStep_iterate_sub_mem_ideal`, together with `continuous_colemanStep`.
2. **Weierstrass degree bounds and uniqueness**:
   `mem_ideal_span_C_X_pow_divisionFieldGen_of_evalAtHom_eq_zero` proves that any series vanishing
   at `v_{n+1}` lies in `(π, T^{q^n (q - 1)})`, and `eq_of_forall_evalAtHom_frobenius_eq`
   establishes uniqueness of power series determined by `(φ^{-(n+1)} g)(v_{n+1})`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LubinTate.colemanStepReq`: recursive initial `T`-degree threshold ensuring `s`
  iterates of `colemanStep` refine `(π^M, T^D)`-congruences to `(π^{M+s}, T^D)`.

## Main results

* `PaperLib.LubinTate.colemanNorm_sub_mem_ideal_succ_of_mem_ideal` and
  `PaperLib.LubinTate.colemanStep_sub_mem_ideal_succ_of_mem_ideal`: higher `(π^M, T^D)`
  contraction estimates for `colemanNorm` and `colemanStep`.
* `PaperLib.LubinTate.frobeniusPowerSeries_mem_ideal_span`,
  `PaperLib.LubinTate.frobeniusPowerSeries_symm_mem_ideal_span`,
  `PaperLib.LubinTate.continuous_colemanStep`, and
  `PaperLib.LubinTate.ideal_span_C_pow_X_pow_mono`: ideal invariance under Frobenius,
  continuity of `colemanStep`, and ideal monotonicity.
* `PaperLib.LubinTate.colemanStepReq_bound` and
  `PaperLib.LubinTate.colemanStep_iterate_sub_mem_ideal`: explicit exponential degree bound and
  iterated contraction along `colemanStep`.
* `PaperLib.LubinTate.mem_ideal_span_C_X_pow_divisionFieldGen_of_evalAtHom_eq_zero` and
  `PaperLib.LubinTate.eq_of_forall_evalAtHom_frobenius_eq`: Weierstrass degree-bound ideal
  membership and division-tower uniqueness for `𝒪[K]⟦T⟧`.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped PowerSeries.WithPiTopology

namespace PaperLib.LubinTate

/-! ### 1. Contraction estimates in `(π^M, T^D)` -/

section Contraction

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

private lemma pos_of_natCard_eq_pow_ext (hcard : Nat.card 𝓀[K₀] = p ^ r) : 0 < r := by
  have _ : Finite 𝓀[K₀] := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact (pow_pos (Fact.out : p.Prime).pos r).ne')
  let _ : Fintype 𝓀[K₀] := Fintype.ofFinite _
  have h1 : 1 < p ^ r := by rw [← hcard, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at h1

private lemma two_le_pow_of_natCard_ext (hcard : Nat.card 𝓀[K₀] = p ^ r) : 2 ≤ p ^ r :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (pos_of_natCard_eq_pow_ext hcard).ne' p)

private lemma substSubalgebraEquiv_symm_mem_ideal_cc (hπ : Irreducible π)
    (f : FrobeniusSeries p r π) (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [ValuativeExtension K₀ K] {M D : ℕ} :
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

private lemma colemanNorm_sub_mem_ideal_of_sub_eq_mul_f_pow (hπ : Irreducible π)
    (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] (M D : ℕ) {g₁ g₂ ρ : PowerSeries 𝒪[K]}
    (hg : g₁ - g₂ = ρ * (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) ^ D) :
    colemanNorm hπ hchar hcard f K g₁ - colemanNorm hπ hchar hcard f K g₂ ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D} := by
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  let h := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
  let hh0 := map_algebraMap_f_constantCoeff (L := K) f
  let hhmod := map_residue_map_algebraMap_f (L := K) hπ f
  let hq := pow_pos (Fact.out : p.Prime).pos r
  let b := substBasis hq hh0 hhmod
  let π_S : substSubalgebra h hh0 :=
    algebraMap 𝒪[K] (substSubalgebra h hh0) (algebraMap 𝒪[K₀] 𝒪[K] π ^ M)
  let h_S : substSubalgebra h hh0 := substSubalgebraEquiv hq hh0 hhmod PowerSeries.X
  let I_S : Ideal (substSubalgebra h hh0) := Ideal.span {π_S, h_S ^ D}
  let qS := Ideal.Quotient.mk I_S
  have hh_coe : ((h_S ^ D : substSubalgebra h hh0) : PowerSeries 𝒪[K]) = h ^ D := by
    rw [SubmonoidClass.coe_pow, substSubalgebraEquiv_apply,
      PowerSeries.subst_X (.of_constantCoeff_zero hh0)]
  have hmat : ∀ i j : Fin (p ^ r),
      Algebra.leftMulMatrix b g₁ i j - Algebra.leftMulMatrix b g₂ i j ∈ I_S := by
    intro i j
    have hdiff : (g₁ - g₂) * b j = h_S ^ D • (ρ * b j) := by
      rw [hg, Algebra.smul_def]
      change ρ * h ^ D * b j = ((h_S ^ D : substSubalgebra h hh0) : PowerSeries 𝒪[K]) * (ρ * b j)
      rw [hh_coe]
      ring
    have hmat_sub : Algebra.leftMulMatrix b g₁ i j - Algebra.leftMulMatrix b g₂ i j =
        b.repr ((g₁ - g₂) * b j) i := by
      rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply,
        LinearMap.toMatrix_apply]
      change b.repr (g₁ * b j) i - b.repr (g₂ * b j) i = b.repr ((g₁ - g₂) * b j) i
      rw [sub_mul, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    rw [hmat_sub, hdiff, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl))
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
  have hnorm_symm : ∀ s : PowerSeries 𝒪[K],
      (substSubalgebraEquiv hq hh0 hhmod).symm (Algebra.norm (substSubalgebra h hh0) s) =
        colemanNorm hπ hchar hcard f K s := by
    intro s
    apply (substSubalgebraEquiv hq hh0 hhmod).injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [substSubalgebraEquiv_apply, colemanNorm_subst]
  have hmem := substSubalgebraEquiv_symm_mem_ideal_cc hπ f K (M := M) (D := D) _ hdet
  rwa [map_sub, hnorm_symm g₁, hnorm_symm g₂] at hmem

private lemma colemanNorm_sub_mem_ideal_of_dvd (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    {M D : ℕ} (hM : 1 ≤ M) {g₁ g₂ : PowerSeries 𝒪[K]}
    (hg : PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M) ∣ g₁ - g₂) :
    colemanNorm hπ hchar hcard f K g₁ - colemanNorm hπ hchar hcard f K g₂ ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (M + 1)), PowerSeries.X ^ D} := by
  obtain ⟨q', hq'⟩ := dvd_colemanStep_sub_of_dvd hπ hchar hcard f K hM hg
  have hnorm : colemanNorm hπ hchar hcard f K g₁ - colemanNorm hπ hchar hcard f K g₂ =
      PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (M + 1)) * frobeniusPowerSeries K₀ K q' := by
    have hact := congrArg (frobeniusPowerSeries K₀ K) hq'
    rw [map_sub, colemanStep_apply, colemanStep_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, map_mul, ← map_pow (algebraMap 𝒪[K₀] 𝒪[K]),
      ← PowerSeries.map_C, frobeniusPowerSeries_map_algebraMap, PowerSeries.map_C,
      map_pow] at hact
    exact hact
  rw [hnorm]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))

/-- Higher contraction for `colemanNorm`: if `1 ≤ M` and `g₁ - g₂ ∈ (π^M, T^{q(M+D)})`, then
`colemanNorm g₁ - colemanNorm g₂ ∈ (π^{M+1}, T^D)`. -/
theorem colemanNorm_sub_mem_ideal_succ_of_mem_ideal (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    {M D : ℕ} (hM : 1 ≤ M) {g₁ g₂ : PowerSeries 𝒪[K]}
    (hg : g₁ - g₂ ∈ Ideal.span
      {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ (p ^ r * (M + D))}) :
    colemanNorm hπ hchar hcard f K g₁ - colemanNorm hπ hchar hcard f K g₂ ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (M + 1)), PowerSeries.X ^ D} := by
  let h := f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])
  have hle : Ideal.span
      {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ (p ^ r * (M + D))} ≤
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), h ^ D} := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (Or.inl rfl)
    · exact X_pow_mul_add_mem_ideal_span_C_pow_f_pow f K M D
  obtain ⟨δ, ρ, hδρ⟩ := Ideal.mem_span_pair.1 (hle hg)
  let gmid : PowerSeries 𝒪[K] := g₂ + δ * PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M)
  have hg₁_mid : g₁ - gmid = ρ * h ^ D := by
    have h1 : g₁ - g₂ = δ * PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M) + ρ * h ^ D := hδρ.symm
    linear_combination h1
  have hg_mid₂ : PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M) ∣ gmid - g₂ :=
    ⟨δ, by simp only [gmid]; ring⟩
  have hstep1 := colemanNorm_sub_mem_ideal_of_sub_eq_mul_f_pow hπ hchar hcard f K (M + 1) D hg₁_mid
  have hstep2 := colemanNorm_sub_mem_ideal_of_dvd hπ hchar hcard f K hM (D := D) hg_mid₂
  have hsum := Ideal.add_mem _ hstep1 hstep2
  rwa [sub_add_sub_cancel] at hsum

end Contraction

section FrobeniusIdealInvariance

/-- The Frobenius automorphism `frobeniusPowerSeries` preserves ideals `(π^M, T^D)`. -/
theorem frobeniusPowerSeries_mem_ideal_span (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    {π : 𝒪[K₀]} {M D : ℕ} {x : PowerSeries 𝒪[K]}
    (hx : x ∈ Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D}) :
    frobeniusPowerSeries K₀ K x ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D} := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  have hC : frobeniusPowerSeries K₀ K (PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M)) =
      PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M) := by
    rw [← map_pow (algebraMap 𝒪[K₀] 𝒪[K]), ← PowerSeries.map_C]
    exact frobeniusPowerSeries_map_algebraMap K₀ K (PowerSeries.C (π ^ M))
  have hX : frobeniusPowerSeries K₀ K (PowerSeries.X ^ D : PowerSeries 𝒪[K]) =
      PowerSeries.X ^ D := by
    rw [map_pow, frobeniusPowerSeries_X]
  rw [map_add, map_mul, map_mul, hC, hX]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))

/-- The inverse Frobenius automorphism `(frobeniusPowerSeries).symm` preserves ideals
`(π^M, T^D)`. -/
theorem frobeniusPowerSeries_symm_mem_ideal_span (K₀ K : Type*) [Field K₀]
    [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    {π : 𝒪[K₀]} {M D : ℕ} {x : PowerSeries 𝒪[K]}
    (hx : x ∈ Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D}) :
    (frobeniusPowerSeries K₀ K).symm x ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ D} := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  have hC : (frobeniusPowerSeries K₀ K).symm (PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M)) =
      PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M) := by
    rw [← map_pow (algebraMap 𝒪[K₀] 𝒪[K]), ← PowerSeries.map_C]
    exact frobeniusPowerSeries_symm_map_algebraMap K₀ K (PowerSeries.C (π ^ M))
  have hX : (frobeniusPowerSeries K₀ K).symm (PowerSeries.X ^ D : PowerSeries 𝒪[K]) =
      PowerSeries.X ^ D := by
    rw [map_pow, frobeniusPowerSeries_symm_apply, PowerSeries.map_X]
  rw [map_add, map_mul, map_mul, hC, hX]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))

private lemma iterate_frobeniusPowerSeries_symm_eq_map (K₀ K : Type*) [Field K₀]
    [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (n : ℕ) (g : PowerSeries 𝒪[K]) :
    (frobeniusPowerSeries K₀ K).symm^[n] g =
      g.map (((unramifiedFrobenius K₀ K).symm ^ n : 𝒪[K] ≃ₐ[𝒪[K₀]] 𝒪[K]).toRingHom) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, id_eq, pow_zero]
    ext k
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, frobeniusPowerSeries_symm_apply, pow_succ']
    ext k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    rfl

end FrobeniusIdealInvariance

section ContractionStep

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}

/-- Higher contraction for `colemanStep`: if `1 ≤ M` and `g₁ - g₂ ∈ (π^M, T^{q(M+D)})`, then
`colemanStep g₁ - colemanStep g₂ ∈ (π^{M+1}, T^D)`. -/
theorem colemanStep_sub_mem_ideal_succ_of_mem_ideal (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    {M D : ℕ} (hM : 1 ≤ M) {g₁ g₂ : PowerSeries 𝒪[K]}
    (hg : g₁ - g₂ ∈ Ideal.span
      {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M), PowerSeries.X ^ (p ^ r * (M + D))}) :
    colemanStep hπ hchar hcard f K g₁ - colemanStep hπ hchar hcard f K g₂ ∈
      Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (M + 1)), PowerSeries.X ^ D} := by
  rw [colemanStep_apply, colemanStep_apply, ← map_sub]
  exact frobeniusPowerSeries_symm_mem_ideal_span K₀ K
    (colemanNorm_sub_mem_ideal_succ_of_mem_ideal hπ hchar hcard f K hM hg)

/-- `colemanStep` is continuous in `PowerSeries.WithPiTopology`. -/
@[fun_prop]
theorem continuous_colemanStep (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    Continuous (colemanStep hπ hchar hcard f K) :=
  (continuous_frobeniusPowerSeries_symm K₀ K).comp (continuous_colemanNorm hπ hchar hcard f K)

/-- Required initial `T`-degree threshold `colemanStepReq q s M D` ensuring that `s` iterates
of `colemanStep` refine `(π^M, T^{colemanStepReq q s M D})` to `(π^{M+s}, T^D)`. -/
@[expose] def colemanStepReq (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, D => D
  | s + 1, M, D => q * (M + colemanStepReq q s (M + 1) D)

/-- Zero-step degree threshold `colemanStepReq q 0 M D` equals `D`. -/
@[simp]
theorem colemanStepReq_zero (q M D : ℕ) : colemanStepReq q 0 M D = D := rfl

/-- One-step recursion for the degree threshold `colemanStepReq q (s + 1) M D`. -/
@[simp]
theorem colemanStepReq_succ (q s M D : ℕ) :
    colemanStepReq q (s + 1) M D = q * (M + colemanStepReq q s (M + 1) D) := rfl

/-- Explicit exponential upper bound `colemanStepReq q s M D + 2M ≤ q^s (D + 2(M + s))`
for `2 ≤ q`. -/
theorem colemanStepReq_bound {q : ℕ} (hq : 2 ≤ q) :
    ∀ (s M D : ℕ), colemanStepReq q s M D + 2 * M ≤ q ^ s * (D + 2 * (M + s))
  | 0, M, D => by simp
  | s + 1, M, D => by
    have ih := colemanStepReq_bound hq s (M + 1) D
    have hrw : q * (q ^ s * (D + 2 * (M + 1 + s))) = q ^ (s + 1) * (D + 2 * (M + (s + 1))) := by
      rw [pow_succ', mul_assoc, show M + 1 + s = M + (s + 1) by omega]
    have hmul : q * colemanStepReq q s (M + 1) D + 2 * q * (M + 1) ≤
        q ^ (s + 1) * (D + 2 * (M + (s + 1))) := by
      rw [← hrw]
      linarith [Nat.mul_le_mul_left q ih]
    have hM : q * M + 2 * M ≤ 2 * q * (M + 1) := by nlinarith
    have hexp : colemanStepReq q (s + 1) M D = q * M + q * colemanStepReq q s (M + 1) D := by
      rw [colemanStepReq_succ, mul_add]
    omega

/-- Iterated contraction: if `1 ≤ M` and `g₁ - g₂ ∈ (π^M, T^{colemanStepReq q s M D})`, then
`(colemanStep^[s] g₁) - (colemanStep^[s] g₂) ∈ (π^{M+s}, T^D)`. -/
theorem colemanStep_iterate_sub_mem_ideal (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    ∀ (s M D : ℕ) (_hM : 1 ≤ M) {g₁ g₂ : PowerSeries 𝒪[K]},
      g₁ - g₂ ∈ Ideal.span
        {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ M),
          PowerSeries.X ^ (colemanStepReq (p ^ r) s M D)} →
      (colemanStep hπ hchar hcard f K)^[s] g₁ - (colemanStep hπ hchar hcard f K)^[s] g₂ ∈
        Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ (M + s)), PowerSeries.X ^ D}
  | 0, M, D, _, g₁, g₂, hg => by simpa using hg
  | s + 1, M, D, hM, g₁, g₂, hg => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 := colemanStep_sub_mem_ideal_succ_of_mem_ideal hπ hchar hcard f K hM hg
    have h2 := colemanStep_iterate_sub_mem_ideal hπ hchar hcard f K s (M + 1) D
      (by omega) h1
    rwa [show M + 1 + s = M + (s + 1) by omega] at h2

/-- Monotonicity of ideals `(c^M, T^D)` under increasing exponents `M` and `D`. -/
theorem ideal_span_C_pow_X_pow_mono {A : Type*} [CommRing A] {c : A} {M₁ M₂ D₁ D₂ : ℕ}
    (hM : M₁ ≤ M₂) (hD : D₁ ≤ D₂) :
    Ideal.span {PowerSeries.C (c ^ M₂), PowerSeries.X ^ D₂} ≤
      Ideal.span {PowerSeries.C (c ^ M₁), PowerSeries.X ^ D₁} := by
  rw [Ideal.span_le]
  rintro x (rfl | rfl)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
    rw [pow_add, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
    rw [pow_add]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl))

end ContractionStep

/-! ### 2. Weierstrass degree bounds and division-tower uniqueness -/

section Uniqueness

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}

private lemma minpoly_divisionFieldGen_natDegree
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))] :
    (minpoly K (divisionFieldGen K T (n + 1) : divisionField K T (n + 1))).natDegree =
      (p ^ r) ^ n * (p ^ r - 1) := by
  have hr := pos_of_natCard_eq_pow_ext hcard
  have hint : IsIntegral K (T.gen (n + 1) : Ω) :=
    ((T.isAlgebraic_gen (n + 1)).tower_top K).isIntegral
  have hfin_adj : Module.finrank K (divisionField K T (n + 1)) =
      (minpoly K (T.gen (n + 1) : Ω)).natDegree :=
    IntermediateField.adjoin.finrank hint
  rw [finrank_divisionField_succ hπ hr hchar hcard f K T n] at hfin_adj
  have hmp : minpoly K (T.gen (n + 1) : Ω) =
      minpoly K (divisionFieldGen K T (n + 1) : divisionField K T (n + 1)) := by
    have heq := minpoly.algHom_eq (divisionField K T (n + 1)).val Subtype.val_injective
      (divisionFieldGen K T (n + 1) : divisionField K T (n + 1))
    rw [← heq]
    rfl
  rw [← hmp, ← hfin_adj]

private lemma isRoot_map_of_evalAtHom_coe_polynomial_eq_zero {K L : Type*} [Field K]
    [ValuativeRel K] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) {P : Polynomial 𝒪[K]}
    (hP : evalAtHom (R := 𝒪[K]) (L := L) hx (P : PowerSeries 𝒪[K]) = 0) :
    Polynomial.aeval (x : L) (P.map (algebraMap 𝒪[K] K)) = 0 := by
  rw [evalAtHom_coe_polynomial] at hP
  have hL := congrArg (algebraMap 𝒪[L] L) hP
  rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂] at hL
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  convert hL using 2
  · ext c
    change algebraMap K L (algebraMap 𝒪[K] K c) =
      algebraMap 𝒪[L] L (algebraMap 𝒪[L] 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] c))
    rw [Algebra.algebraMap_self, RingHom.id_apply, ← IsScalarTower.algebraMap_apply 𝒪[K] K L,
      ← IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L]
  · rfl

/-- Uniqueness in `𝒪[K]⟦T⟧`: if `evalAtHom v_{n+1} (φ^{-(n+1)} g₁) = evalAtHom v_{n+1}
(φ^{-(n+1)} g₂)` for all `n : ℕ`, then `g₁ = g₂`. -/
theorem eq_of_forall_evalAtHom_frobenius_eq (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (T : LubinTateTower f Ω) {g₁ g₂ : PowerSeries 𝒪[K]}
    (h : ∀ n : ℕ,
      ∀ [ValuativeRel ↥(divisionField K T (n + 1))]
        [TopologicalSpace ↥(divisionField K T (n + 1))]
        [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
        [ValuativeExtension K ↥(divisionField K T (n + 1))]
        [ValuativeExtension K₀ ↥(divisionField K T (n + 1))],
      evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
          (divisionFieldGen_mem_maximalIdeal K T (n + 1))
          ((frobeniusPowerSeries K₀ K).symm^[n + 1] g₁) =
        evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
          (divisionFieldGen_mem_maximalIdeal K T (n + 1))
          ((frobeniusPowerSeries K₀ K).symm^[n + 1] g₂)) :
    g₁ = g₂ := by
  classical
  by_contra hne
  let Δ := g₁ - g₂
  have hΔ : Δ ≠ 0 := sub_ne_zero.2 hne
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  have hπK : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) :=
    TauCeti.IsUnramified.irreducible_algebraMap hπ
  obtain ⟨m, P, u, _, _, hPdist, hΔ_eq⟩ := PowerSeries.exists_pow_mul_distinguished_mul_unit hπK hΔ
  let n := P.natDegree + 1
  have _ : Module.Finite K (divisionField K T (n + 1)) := finite_divisionField K T (n + 1)
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω (divisionField K T (n + 1))
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω (divisionField K T (n + 1))
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω (divisionField K T (n + 1))
  have _ :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω (divisionField K T (n + 1))
  have _ : ValuativeExtension K₀ (divisionField K T (n + 1)) :=
    ValuativeExtension.trans K₀ K (divisionField K T (n + 1))
  let σ : 𝒪[K] ≃ₐ[𝒪[K₀]] 𝒪[K] := (unramifiedFrobenius K₀ K).symm ^ (n + 1)
  have hev0 : evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
      (divisionFieldGen_mem_maximalIdeal K T (n + 1)) (Δ.map σ.toRingHom) = 0 := by
    change evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
      (divisionFieldGen_mem_maximalIdeal K T (n + 1)) ((g₁ - g₂).map σ.toRingHom) = 0
    rw [map_sub (PowerSeries.map σ.toRingHom), map_sub,
      ← iterate_frobeniusPowerSeries_symm_eq_map K₀ K (n + 1) g₁,
      ← iterate_frobeniusPowerSeries_symm_eq_map K₀ K (n + 1) g₂]
    exact sub_eq_zero.2 (h n)
  have hmap_Δ : Δ.map σ.toRingHom =
      PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ m) *
        ((u.map (PowerSeries.map σ.toRingHom).toMonoidHom : (PowerSeries 𝒪[K])ˣ) :
          PowerSeries 𝒪[K]) *
        ((P.map σ.toRingHom : Polynomial 𝒪[K]) : PowerSeries 𝒪[K]) := by
    have hP_map : (P : PowerSeries 𝒪[K]).map σ.toRingHom =
        ((P.map σ.toRingHom : Polynomial 𝒪[K]) : PowerSeries 𝒪[K]) := by
      ext k; simp
    rw [hΔ_eq, map_mul, map_mul, PowerSeries.map_C, ← map_pow (algebraMap 𝒪[K₀] 𝒪[K]), hP_map]
    change PowerSeries.C (σ (algebraMap 𝒪[K₀] 𝒪[K] (π ^ m))) * _ * _ = _
    rw [AlgEquiv.commutes, map_pow]
    rfl
  rw [hmap_Δ, map_mul, map_mul, mul_right_comm] at hev0
  have hπm_ne : evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
      (divisionFieldGen_mem_maximalIdeal K T (n + 1))
      (PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π ^ m)) ≠ 0 := by
    rw [PowerSeries.C_eq_algebraMap, AlgHom.commutes]
    intro h0
    have hinj : Function.Injective (algebraMap 𝒪[K] 𝒪[divisionField K T (n + 1)]) :=
      fun a b hab ↦ Subtype.ext ((algebraMap K (divisionField K T (n + 1))).injective
        (congrArg (fun z : 𝒪[divisionField K T (n + 1)] ↦ (z : divisionField K T (n + 1))) hab))
    have hπ0 : algebraMap 𝒪[K₀] 𝒪[K] π ^ m = 0 := hinj (by simpa using h0)
    exact pow_ne_zero m hπK.ne_zero hπ0
  have hu_unit : IsUnit (evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
      (divisionFieldGen_mem_maximalIdeal K T (n + 1))
      ((u.map (PowerSeries.map σ.toRingHom).toMonoidHom : (PowerSeries 𝒪[K])ˣ) :
        PowerSeries 𝒪[K])) :=
    (u.map (PowerSeries.map σ.toRingHom).toMonoidHom).isUnit.map _
  have hP0 : evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
      (divisionFieldGen_mem_maximalIdeal K T (n + 1))
      ((P.map σ.toRingHom : Polynomial 𝒪[K]) : PowerSeries 𝒪[K]) = 0 :=
    (mul_eq_zero.1 (hu_unit.mul_left_eq_zero.1 hev0)).resolve_left hπm_ne
  have hroot := isRoot_map_of_evalAtHom_coe_polynomial_eq_zero
    (divisionFieldGen_mem_maximalIdeal K T (n + 1)) hP0
  have hmon : ((P.map σ.toRingHom).map (algebraMap 𝒪[K] K)).Monic :=
    (hPdist.monic.map σ.toRingHom).map (algebraMap 𝒪[K] K)
  have hdvd := minpoly.dvd K (divisionFieldGen K T (n + 1) : divisionField K T (n + 1)) hroot
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hmon.ne_zero
  rw [minpoly_divisionFieldGen_natDegree hπ hchar hcard f K T n] at hdeg_le
  have hP_deg : ((P.map σ.toRingHom).map (algebraMap 𝒪[K] K)).natDegree = P.natDegree := by
    rw [(hPdist.monic.map σ.toRingHom).natDegree_map, hPdist.monic.natDegree_map]
  rw [hP_deg] at hdeg_le
  have hq2 := two_le_pow_of_natCard_ext hcard
  have hpow_ge : n < (p ^ r) ^ n := by
    have h2n : n < 2 ^ n := Nat.lt_pow_self (by omega)
    exact h2n.trans_le (Nat.pow_le_pow_left hq2 n)
  have hq1 : 1 ≤ p ^ r - 1 := by omega
  have hlt : P.natDegree < (p ^ r) ^ n * (p ^ r - 1) := by
    calc P.natDegree < n := Nat.lt_succ_self _
      _ < (p ^ r) ^ n := hpow_ge
      _ = (p ^ r) ^ n * 1 := (mul_one _).symm
      _ ≤ (p ^ r) ^ n * (p ^ r - 1) := Nat.mul_le_mul_left _ hq1
  omega

/-- If `Δ ∈ 𝒪[K]⟦T⟧` vanishes at `divisionFieldGen K T (n + 1)`, then `Δ` lies in the ideal
`(π, T^{(p^r)^n (p^r - 1)})`. -/
theorem mem_ideal_span_C_X_pow_divisionFieldGen_of_evalAtHom_eq_zero
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    {Δ : PowerSeries 𝒪[K]}
    (hΔ : evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
      (divisionFieldGen_mem_maximalIdeal K T (n + 1)) Δ = 0) :
    Δ ∈ Ideal.span {PowerSeries.C (algebraMap 𝒪[K₀] 𝒪[K] π),
      PowerSeries.X ^ ((p ^ r) ^ n * (p ^ r - 1))} := by
  classical
  by_cases hΔ0 : Δ = 0
  · subst hΔ0; exact Ideal.zero_mem _
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  have hπK : Irreducible (algebraMap 𝒪[K₀] 𝒪[K] π) :=
    TauCeti.IsUnramified.irreducible_algebraMap hπ
  obtain ⟨m, P, u, hm, hlam, hPdist, hΔ_eq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit hπK hΔ0
  rcases m with _ | m
  · have hP_eq : Δ = (u : PowerSeries 𝒪[K]) * (P : PowerSeries 𝒪[K]) := by
      simpa using hΔ_eq
    have hu_unit : IsUnit (evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1)) (u : PowerSeries 𝒪[K])) :=
      u.isUnit.map _
    have hP0 : evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1)) (P : PowerSeries 𝒪[K]) = 0 := by
      rw [hP_eq, map_mul] at hΔ
      exact hu_unit.mul_right_eq_zero.1 hΔ
    have hroot := isRoot_map_of_evalAtHom_coe_polynomial_eq_zero
      (divisionFieldGen_mem_maximalIdeal K T (n + 1)) hP0
    have hmon : (P.map (algebraMap 𝒪[K] K)).Monic := hPdist.monic.map (algebraMap 𝒪[K] K)
    have hdvd := minpoly.dvd K (divisionFieldGen K T (n + 1) : divisionField K T (n + 1)) hroot
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hmon.ne_zero
    rw [minpoly_divisionFieldGen_natDegree hπ hchar hcard f K T n,
      hPdist.monic.natDegree_map, hlam] at hdeg_le
    rw [← pow_one (algebraMap 𝒪[K₀] 𝒪[K] π), mem_ideal_span_C_pow_X_pow_iff]
    intro k hk
    have hlt_lam : k < Δ.lambdaInvariant := hk.trans_le hdeg_le
    have hadd_pos : (0 : ℕ∞) < IsDiscreteValuationRing.addVal 𝒪[K] (PowerSeries.coeff k Δ) := by
      have hm0 : Δ.muInvariant = 0 := by simpa using hm
      rw [← hm0]
      exact PowerSeries.muInvariant_lt_addVal_coeff hlt_lam
    have hle_mu : (1 : ℕ∞) ≤ (PowerSeries.C (PowerSeries.coeff k Δ)).muInvariant := by
      rw [PowerSeries.muInvariant_C]
      exact Order.succ_le_of_lt hadd_pos
    obtain ⟨q, hq⟩ := (PowerSeries.C_pow_dvd_iff_le_muInvariant hπK).2 hle_mu
    refine ⟨q.constantCoeff, ?_⟩
    simpa [pow_one] using congrArg PowerSeries.constantCoeff hq
  · rw [hΔ_eq, pow_succ', mul_assoc, map_mul, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))

end Uniqueness

end PaperLib.LubinTate
