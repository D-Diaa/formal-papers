module

public import PaperLib.NumberTheory.Iwasawa.Involution.Contragredient
public import PaperLib.NumberTheory.Iwasawa.Involution.Reciprocal
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant

/-!
# Iwasawa Invariants under Involution and Contragredient Twisting

Over a discrete valuation ring `O`, the formal power-series invariants `muInvariant` and
`lambdaInvariant` are preserved by `Iwasawa.involution O`. For any `O⟦X⟧`-module `M`, contragredient
twisting `Iwasawa.Contragredient O M` preserves `TauCeti.Iwasawa.muInvariant O M`; when `O` is
complete, it maps `TauCeti.Iwasawa.charPoly O M` to `Iwasawa.iwasawaReciprocal (charPoly O M)` and
preserves `TauCeti.Iwasawa.lambdaInvariant O M`. The module closes with explicit witnesses over
`ℤ_[p]⟦X⟧` illustrating non-self-reciprocity for `X - p` and the contragredient invariants of
`ℤ_[p]⟦X⟧ ⧸ (X - p)`.

## Main declarations

* `Iwasawa.muInvariant_involution`, `Iwasawa.lambdaInvariant_involution`: invariance of
  power-series `μ`- and `λ`-invariants under `Iwasawa.involution O` over a DVR `O`.
* `Iwasawa.muInvariant_contragredient`, `Iwasawa.charPoly_contragredient`,
  `Iwasawa.lambdaInvariant_contragredient`: transformation of module Iwasawa invariants under
  contragredient twisting.
* `Iwasawa.isDistinguishedAt_X_sub_C_padicInt`, `Iwasawa.not_isDistinguishedAt_one_add_X_padicInt`,
  `Iwasawa.irreducible_X_sub_C_padicInt`, `Iwasawa.iwasawaReciprocal_X_sub_C_padicInt`,
  `Iwasawa.iwasawaReciprocal_X_sub_C_padicInt_ne`, `Iwasawa.nontrivial_quotient_X_sub_C_padicInt`,
  `Iwasawa.contragredient_quotient_X_sub_C_padicInt_invariants`: explicit witnesses over `ℤ_[p]`.
-/

public section

open Polynomial
open scoped PowerSeries

namespace Iwasawa

section DVRSeriesInvariants

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Over a discrete valuation ring `O`, the formal power-series `μ`-invariant is invariant under
`Iwasawa.involution O`. -/
@[simp, grind =]
theorem muInvariant_involution (f : O⟦X⟧) : (involution O f).muInvariant = f.muInvariant := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hdvd (k : ℕ) :
      (k : ℕ∞) ≤ (involution O f).muInvariant ↔ (k : ℕ∞) ≤ f.muInvariant := by
    rw [← PowerSeries.C_pow_dvd_iff_le_muInvariant hπ,
      ← PowerSeries.C_pow_dvd_iff_le_muInvariant hπ]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨involution O q, by simpa using congrArg (involution O) hq⟩,
      fun ⟨q, hq⟩ ↦ ⟨involution O q, by simpa using congrArg (involution O) hq⟩⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hif : involution O f ≠ 0 := fun h0 ↦ hf (by simpa using congrArg (involution O) h0)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.muInvariant_eq_top_iff.not.mpr hf)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.muInvariant_eq_top_iff.not.mpr hif)
    have hnm : (n : ℕ∞) ≤ m := hm ▸ (hdvd n).mp hn.le
    have hmn : (m : ℕ∞) ≤ n := hn ▸ (hdvd m).mpr hm.le
    rw [← hn, ← hm]
    exact le_antisymm hnm hmn

/-- Over a discrete valuation ring `O`, the formal power-series `λ`-invariant is invariant under
`Iwasawa.involution O`. -/
@[simp, grind =]
theorem lambdaInvariant_involution (f : O⟦X⟧) :
    (involution O f).lambdaInvariant = f.lambdaInvariant := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, g, -, hg, rfl⟩ := PowerSeries.exists_eq_C_pow_mul hπ hf
  have hπm : π ^ m ≠ 0 := pow_ne_zero m hπ.ne_zero
  have hig : (involution O g).muInvariant = 0 := by rw [muInvariant_involution, hg]
  rw [map_mul, involution_C, PowerSeries.lambdaInvariant_C_mul hπm,
    PowerSeries.lambdaInvariant_C_mul hπm]
  have hord : ((involution O g).lambdaInvariant : ℕ∞) = (g.lambdaInvariant : ℕ∞) := by
    rw [← PowerSeries.order_map_residue_eq_lambdaInvariant hig,
      ← PowerSeries.order_map_residue_eq_lambdaInvariant hg,
      map_involution, involution_def,
      PowerSeries.order_subst (constantCoeff_involutionParam (IsLocalRing.ResidueField O)),
      order_involutionParam, one_mul]
  exact Nat.cast_inj.mp hord

end DVRSeriesInvariants

section ContragredientInvariants

private noncomputable def torsionContragredientSemilinearEquiv (R : Type*) [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M] :
    Submodule.torsion R⟦X⟧ (Contragredient R M) ≃ₛₗ[(involution R : R⟦X⟧ →+* R⟦X⟧)]
      Submodule.torsion R⟦X⟧ M where
  toFun x := ⟨x.1.ofContragredient, by
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x.1).mp x.2
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨involution R a,
      involution_mem_nonZeroDivisors R ha⟩, ?_⟩
    simpa [Submonoid.smul_def] using congrArg Contragredient.ofContragredient hax⟩
  invFun y := ⟨toContragredient R y.1, by
    obtain ⟨⟨a, ha⟩, hay⟩ := (Submodule.mem_torsion_iff y.1).mp y.2
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨involution R a,
      involution_mem_nonZeroDivisors R ha⟩, Contragredient.ext ?_⟩
    simpa [Submonoid.smul_def, involution_involution] using hay⟩
  left_inv x := Subtype.ext (toContragredient_ofContragredient R x.1)
  right_inv y := Subtype.ext (ofContragredient_toContragredient R y.1)
  map_add' x y := Subtype.ext (by
    simpa using (ofContragredientSemilinearEquiv R M).map_add x.1 y.1)
  map_smul' f x := Subtype.ext (ofContragredient_smul f x.1)

private theorem charDivisor_torsion_contragredient_comap (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R⟦X⟧ M] (𝔮 : PrimeSpectrum R⟦X⟧) :
    TauCeti.Iwasawa.charDivisor R⟦X⟧ (Submodule.torsion R⟦X⟧ (Contragredient R M))
        (PrimeSpectrum.comap (involution R : R⟦X⟧ →+* R⟦X⟧) 𝔮) =
      TauCeti.Iwasawa.charDivisor R⟦X⟧ (Submodule.torsion R⟦X⟧ M) 𝔮 :=
  (torsionContragredientSemilinearEquiv R M).charDivisor_apply_comap 𝔮

private theorem comap_involution_span_C {O : Type*} [CommRing O] (a : O) :
    (Ideal.span {(PowerSeries.C a : O⟦X⟧)}).comap (involution O : O⟦X⟧ →+* O⟦X⟧) =
      Ideal.span {PowerSeries.C a} := by
  ext f
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨involution O q, by simpa using congrArg (involution O) hq⟩,
    fun ⟨q, hq⟩ ↦ ⟨involution O q, by simpa using congrArg (involution O) hq⟩⟩

section DVR

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Over a discrete valuation ring `O`, the module `μ`-invariant of `Contragredient O M` equals
that of `M` for every `O⟦X⟧`-module `M`. -/
@[simp, grind =]
theorem muInvariant_contragredient (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.muInvariant O (Contragredient O M) = TauCeti.Iwasawa.muInvariant O M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hvert : PrimeSpectrum.comap (involution O : O⟦X⟧ →+* O⟦X⟧)
      (TauCeti.Iwasawa.verticalPrime O) = TauCeti.Iwasawa.verticalPrime O := by
    refine PrimeSpectrum.ext ?_
    rw [PrimeSpectrum.comap_asIdeal, TauCeti.Iwasawa.verticalPrime_asIdeal_eq_span hϖ,
      comap_involution_span_C]
  rw [TauCeti.Iwasawa.muInvariant_def, TauCeti.Iwasawa.muInvariant_def]
  nth_rw 1 [← hvert]
  exact charDivisor_torsion_contragredient_comap O M _

section CompleteDVR

variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

/-- **Characteristic polynomial of the contragredient module.** Over a complete discrete valuation
ring `O`, the characteristic polynomial of `Contragredient O M` equals
`iwasawaReciprocal (charPoly O M)`. -/
@[simp, grind =]
theorem charPoly_contragredient (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.charPoly O (Contragredient O M) =
      iwasawaReciprocal (TauCeti.Iwasawa.charPoly O M) := by
  classical
  let σ : O⟦X⟧ →+* O⟦X⟧ := (involution O : O⟦X⟧ →+* O⟦X⟧)
  let E : PrimeSpectrum O⟦X⟧ ≃ PrimeSpectrum O⟦X⟧ :=
    { toFun := PrimeSpectrum.comap σ
      invFun := PrimeSpectrum.comap σ
      left_inv 𝔭 := PrimeSpectrum.ext (by ext f; simp [σ])
      right_inv 𝔭 := PrimeSpectrum.ext (by ext f; simp [σ]) }
  set d := TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ M)
  have hd : TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ (Contragredient O M)) =
      d.equivMapDomain E := by
    ext 𝔭
    rw [Finsupp.equivMapDomain_apply]
    have hinv : PrimeSpectrum.comap σ (PrimeSpectrum.comap σ 𝔭) = 𝔭 :=
      PrimeSpectrum.ext (by ext f; simp [σ])
    nth_rw 1 [← hinv]
    exact charDivisor_torsion_contragredient_comap O M (PrimeSpectrum.comap σ 𝔭)
  rw [TauCeti.Iwasawa.charPoly_def, TauCeti.Iwasawa.charPoly_def, hd, Finsupp.prod_equivMapDomain,
    Finsupp.prod, Finsupp.prod, iwasawaReciprocal_prod _ _ fun 𝔮 _ ↦
      𝔮.isDistinguishedAt_distinguishedGenerator.pow (d 𝔮)]
  refine Finset.prod_congr rfl fun 𝔮 h𝔮 ↦ ?_
  rw [iwasawaReciprocal_pow 𝔮.isDistinguishedAt_distinguishedGenerator]
  congr 1
  have hht : 𝔮.asIdeal.height = 1 := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp h𝔮 (TauCeti.Iwasawa.charDivisor_apply_of_height_ne_one hne)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  by_cases hv : 𝔮.asIdeal = Ideal.span {PowerSeries.C ϖ}
  · have hE : (E 𝔮).asIdeal = Ideal.span {PowerSeries.C ϖ} := by
      change 𝔮.asIdeal.comap σ = Ideal.span {PowerSeries.C ϖ}
      rw [hv, comap_involution_span_C]
    rw [PrimeSpectrum.distinguishedGenerator_eq_one_of_asIdeal_eq_span_C hv,
      PrimeSpectrum.distinguishedGenerator_eq_one_of_asIdeal_eq_span_C hE,
      iwasawaReciprocal_one]
  · have hspan := PrimeSpectrum.span_distinguishedGenerator hϖ hht hv
    set F := 𝔮.distinguishedGenerator
    have hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O) :=
      𝔮.isDistinguishedAt_distinguishedGenerator
    have hEspan : (E 𝔮).asIdeal = Ideal.span {(iwasawaReciprocal F : O⟦X⟧)} := by
      ext f
      change involution O f ∈ 𝔮.asIdeal ↔ f ∈ Ideal.span {(iwasawaReciprocal F : O⟦X⟧)}
      rw [← hspan, ← span_involution_coe hF, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨involution O q, by simpa using congrArg (involution O) hq⟩,
        fun ⟨q, hq⟩ ↦ ⟨involution O q, by simpa using congrArg (involution O) hq⟩⟩
    exact PrimeSpectrum.distinguishedGenerator_eq (isDistinguishedAt_iwasawaReciprocal hF) hEspan

/-- **Invariance of the module `λ`-invariant under contragredient twisting.** -/
@[simp, grind =]
theorem lambdaInvariant_contragredient (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.lambdaInvariant O (Contragredient O M) =
      TauCeti.Iwasawa.lambdaInvariant O M := by
  rw [TauCeti.Iwasawa.lambdaInvariant_def, TauCeti.Iwasawa.lambdaInvariant_def,
    charPoly_contragredient,
    natDegree_iwasawaReciprocal TauCeti.Iwasawa.isDistinguishedAt_charPoly]

end CompleteDVR

end DVR

end ContragredientInvariants

section Witnesses

variable (p : ℕ) [Fact p.Prime]

/-- Over `ℤ_[p]`, the linear polynomial `X - C p` is distinguished at `maximalIdeal ℤ_[p]`. -/
theorem isDistinguishedAt_X_sub_C_padicInt :
    (Polynomial.X - Polynomial.C (p : ℤ_[p])).IsDistinguishedAt
      (IsLocalRing.maximalIdeal ℤ_[p]) := by
  refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C (p : ℤ_[p])⟩
  rw [Polynomial.natDegree_X_sub_C] at hk
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
    Ideal.neg_mem_iff, PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self (p : ℤ_[p])

/-- Negative witness: `1 + X ∈ ℤ_[p][X]` is not distinguished at `maximalIdeal ℤ_[p]`. -/
theorem not_isDistinguishedAt_one_add_X_padicInt :
    ¬ (1 + Polynomial.X : ℤ_[p][X]).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  intro hD
  have hc1 : (1 + Polynomial.X : ℤ_[p][X]).coeff 1 ≠ 0 := by simp [Polynomial.coeff_one]
  have hdeg : 0 < (1 + Polynomial.X : ℤ_[p][X]).natDegree :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Polynomial.le_natDegree_of_ne_zero hc1)
  have hmem := hD.1.mem hdeg
  rw [Polynomial.coeff_add, (AddMonoidAlgebra.coeff_one_zero (M :=
    ℕ)), Polynomial.coeff_X_zero, add_zero] at hmem
  exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top ((Ideal.eq_top_iff_one _).mpr hmem)

/-- Over `ℤ_[p]`, the monic linear polynomial `X - C p` is irreducible in `ℤ_[p][X]`. -/
theorem irreducible_X_sub_C_padicInt :
    Irreducible (Polynomial.X - Polynomial.C (p : ℤ_[p])) := by
  set F : ℤ_[p][X] := Polynomial.X - Polynomial.C (p : ℤ_[p])
  have hmon : F.Monic := Polynomial.monic_X_sub_C (p : ℤ_[p])
  have hdeg : F.natDegree = 1 := Polynomial.natDegree_X_sub_C (p : ℤ_[p])
  refine ⟨fun hu ↦ by have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun ha ↦ hmon.ne_zero (by rw [hab, ha, zero_mul])
  have hb0 : b ≠ 0 := fun hb ↦ hmon.ne_zero (by rw [hab, hb, mul_zero])
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
  have hdab : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  rcases Nat.eq_zero_or_pos a.natDegree with ha_deg | ha_pos
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, show a.coeff 0 = a.leadingCoeff by
      rw [Polynomial.leadingCoeff, ha_deg]]
    exact (isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩).map Polynomial.C
  · right
    have hb_deg : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, show b.coeff 0 = b.leadingCoeff by
      rw [Polynomial.leadingCoeff, hb_deg]]
    exact (isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, mul_comm b.leadingCoeff _ ▸ hlc⟩).map
      Polynomial.C

/-- Explicit Iwasawa reciprocal `(X - p)^* = X + p * (1 + p)⁻¹` in `ℤ_[p][X]`. -/
theorem iwasawaReciprocal_X_sub_C_padicInt :
    iwasawaReciprocal (Polynomial.X - Polynomial.C (p : ℤ_[p])) =
      Polynomial.X + Polynomial.C ((p : ℤ_[p]) * Ring.inverse (1 + (p : ℤ_[p]))) := by
  set F : ℤ_[p][X] := Polynomial.X - Polynomial.C (p : ℤ_[p])
  have hF := isDistinguishedAt_X_sub_C_padicInt p
  have hdeg : F.natDegree = 1 := Polynomial.natDegree_X_sub_C (p : ℤ_[p])
  have huF : (-1 : ℤ_[p]) ^ F.natDegree * F.eval (-1) = 1 + (p : ℤ_[p]) := by
    rw [hdeg, pow_one]
    simp [F]
    ring
  have hu : IsUnit (1 + (p : ℤ_[p])) := huF ▸ isUnit_neg_one_pow_mul_eval_neg_one hF
  rw [iwasawaReciprocal_def, huF, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  have hc0 : F.coeff 0 = -(p : ℤ_[p]) := by simp [F]
  have hc1 : F.coeff 1 = 1 := by simp [F]
  rw [hc0, hc1]
  ext k
  rcases k with _ | _ | k
  · simp [mul_comm]
  · simp only [Nat.sub_zero, pow_one, neg_one_mul, neg_neg, pow_zero, mul_one, zero_add,
      Nat.sub_self, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X_one, Polynomial.coeff_C, ite_eq_right Nat.one_ne_zero, add_zero]
    rw [show (p : ℤ_[p]) + 1 = 1 + (p : ℤ_[p]) by ring, Ring.inverse_mul_cancel _ hu]
  · simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- Non-self-reciprocity witness over `ℤ_[p]`: `(X - p)^* ≠ X - p` for every prime `p`. -/
theorem iwasawaReciprocal_X_sub_C_padicInt_ne :
    iwasawaReciprocal (Polynomial.X - Polynomial.C (p : ℤ_[p])) ≠
      Polynomial.X - Polynomial.C (p : ℤ_[p]) := by
  intro heq
  rw [iwasawaReciprocal_X_sub_C_padicInt] at heq
  have hc0 := congrArg (fun P : ℤ_[p][X] ↦ P.coeff 0) heq
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
    Polynomial.coeff_C_zero, zero_add, zero_sub] at hc0
  have huF : (-1 : ℤ_[p]) ^ (Polynomial.X - Polynomial.C (p : ℤ_[p])).natDegree *
      (Polynomial.X - Polynomial.C (p : ℤ_[p])).eval (-1) = 1 + (p : ℤ_[p]) := by
    rw [Polynomial.natDegree_X_sub_C]
    simp
    ring
  have hu : IsUnit (1 + (p : ℤ_[p])) :=
    huF ▸ isUnit_neg_one_pow_mul_eval_neg_one (isDistinguishedAt_X_sub_C_padicInt p)
  have hmul := congrArg (· * (1 + (p : ℤ_[p]))) hc0
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one] at hmul
  have hprod : (p : ℤ_[p]) * ((2 + p : ℕ) : ℤ_[p]) = 0 := by
    push_cast
    linear_combination hmul
  rcases mul_eq_zero.mp hprod with hp0 | h2p0
  · exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.mp hp0)
  · exact (by positivity : 2 + p ≠ 0) (Nat.cast_eq_zero.mp h2p0)

/-- The cyclic horizontal quotient `ℤ_[p]⟦X⟧ ⧸ (X - p)` is nontrivial. -/
theorem nontrivial_quotient_X_sub_C_padicInt :
    Nontrivial (ℤ_[p]⟦X⟧ ⧸
      Ideal.span {((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, PowerSeries.isUnit_iff_constantCoeff,
    Polynomial.constantCoeff_coe, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
    Polynomial.coeff_C_zero, zero_sub]
  exact fun h ↦ PadicInt.irreducible_p.not_isUnit (by simpa using h.neg)

/-- **Concrete contragredient witness over `ℤ_[p]⟦X⟧`.** For `M = ℤ_[p]⟦X⟧ ⧸ (X - p)`, both
`M` and `Contragredient ℤ_[p] M` are nontrivial with `μ = 0` and `λ = 1`, while their
characteristic polynomials `X - p` and `X + p * (1 + p)⁻¹` are distinct. -/
theorem contragredient_quotient_X_sub_C_padicInt_invariants :
    let F : ℤ_[p][X] := Polynomial.X - Polynomial.C (p : ℤ_[p])
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[p]⟦X⟧)}
    Nontrivial M ∧
      Nontrivial (Contragredient ℤ_[p] M) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (Contragredient ℤ_[p] M) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (Contragredient ℤ_[p] M) = 1 ∧
      TauCeti.Iwasawa.charPoly ℤ_[p] M = F ∧
      TauCeti.Iwasawa.charPoly ℤ_[p] (Contragredient ℤ_[p] M) = iwasawaReciprocal F ∧
      TauCeti.Iwasawa.charPoly ℤ_[p] (Contragredient ℤ_[p] M) ≠
        TauCeti.Iwasawa.charPoly ℤ_[p] M := by
  intro F M
  have hnt : Nontrivial M := nontrivial_quotient_X_sub_C_padicInt p
  have hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) :=
    isDistinguishedAt_X_sub_C_padicInt p
  have hirr : Irreducible F := irreducible_X_sub_C_padicInt p
  have hμ : TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 :=
    TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun hle ↦
      TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hF.monic
        (hle (Ideal.mem_span_singleton_self _))
  have hchar : TauCeti.Iwasawa.charPoly ℤ_[p] M = F := by
    have h1 := TauCeti.Iwasawa.charPoly_quotient_span_pow hF hirr 1
    rwa [pow_one] at h1
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 1 := by
    rw [TauCeti.Iwasawa.lambdaInvariant_def, hchar, Polynomial.natDegree_X_sub_C]
  refine ⟨hnt, inferInstance, hμ, ?_, hlam, ?_, hchar, ?_, ?_⟩
  · rw [muInvariant_contragredient, hμ]
  · rw [lambdaInvariant_contragredient, hlam]
  · rw [charPoly_contragredient, hchar]
  · rw [charPoly_contragredient, hchar]
    exact iwasawaReciprocal_X_sub_C_padicInt_ne p

end Witnesses

end Iwasawa
