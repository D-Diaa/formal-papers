module

public import PaperLib.RingTheory.Iwasawa.PowerSeriesInvariants
public import TauCeti.NumberTheory.Padics.BinomialSeries
public import TauCeti.RingTheory.PowerSeries.SubstInv

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.Measure.Dilation

/-!
# Coordinate Automorphisms, Binomial Group Actions, and Invariance of Iwasawa Invariants

Formal coordinate-automorphism and $p$-adic binomial-substitution invariance of power-series
Iwasawa $\mu$- and $\lambda$-invariants following S. Lang (1990), *Cyclotomic Fields I and II*,
GTM 121, Ch. 4 §2 and Ch. 5 §1–§2, and W. Sinnott (1984), *Invent. Math.* 75, 273–282, §1:
(1) DVR $(\mu, \lambda)$-invariance under `substAlgEquiv` (`quotientSpanSubstAlgEquiv`,
`quotientSpanSubstLinearEquiv`), (2) binomial coordinates `binomCoord O a := binomialSeries O a - 1`
and `(binomCoord O b).subst (binomCoord O a) = binomCoord O (a * b)` over any commutative
$\mathbb{Z}_p$-algebra $O$, unit automorphism `binomCoordAlgEquiv`, unit $(\mu, \lambda)$-invariance
and Frobenius $\mu$-invariance / $\lambda$-scaling at $a = p$, and (3) concrete witnesses and
sharpness.

## Main declarations

- `Iwasawa.CoordInvariance.substAlgEquiv`, `Iwasawa.CoordInvariance.quotientSpanSubstAlgEquiv`,
  `Iwasawa.CoordInvariance.quotientSpanSubstLinearEquiv`,
  `Iwasawa.CoordInvariance.muInvariant_subst_of_isUnit`,
  `Iwasawa.CoordInvariance.seriesMu_subst_of_isUnit`,
  `Iwasawa.CoordInvariance.lambdaInvariant_subst_of_isUnit`,
  `Iwasawa.CoordInvariance.seriesLambda_subst_of_isUnit`.
- `Iwasawa.CoordInvariance.binomCoord`, `Iwasawa.CoordInvariance.subst_binomCoord`,
  `Iwasawa.CoordInvariance.subst_subst_binomCoord`, `Iwasawa.CoordInvariance.binomCoordAlgEquiv`,
  `Iwasawa.CoordInvariance.seriesMu_subst_binomCoord_unit`,
  `Iwasawa.CoordInvariance.seriesLambda_subst_binomCoord_unit`,
  `Iwasawa.CoordInvariance.seriesMu_subst_one_add_X_pow_sub_one`,
  `Iwasawa.CoordInvariance.seriesMu_subst_binomCoord_prime_padic`.
- `Iwasawa.CoordInvariance.binomCoord_neg_one_witness`,
  `Iwasawa.CoordInvariance.binomCoord_neg_one_padic2_witness`,
  `Iwasawa.CoordInvariance.binomCoord_neg_one_padic3_witness`,
  `Iwasawa.CoordInvariance.seriesMu_subst_binomCoord_zero_ne`,
  `Iwasawa.CoordInvariance.seriesMu_subst_C_p_mul_X_ne`.
-/

@[expose] public section

open IsDiscreteValuationRing IsLocalRing PowerSeries
open scoped Polynomial PowerSeries

namespace Iwasawa.CoordInvariance

/-! ### 1. Power-Series Substitution Automorphisms and DVR $(\mu, \lambda)$-Invariance -/

section SubstAutomorphism
variable {R : Type*} [CommRing R]

/-- The $R$-algebra automorphism of $R\llbracket X \rrbracket$ sending $F \mapsto F(g)$ for
$g \in R\llbracket X \rrbracket$ with `g.constantCoeff = 0` and `IsUnit (g.coeff 1)`, with
inverse $F \mapsto F(g^{\langle -1 \rangle})$ via `PowerSeries.substInvOfIsUnit`. -/
noncomputable def substAlgEquiv {g : R⟦X⟧} (hg0 : g.constantCoeff = 0)
    (hg1 : IsUnit (g.coeff 1)) : R⟦X⟧ ≃ₐ[R] R⟦X⟧ := by
  let hg : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  let hgInv : HasSubst (g.substInvOfIsUnit hg1) := HasSubst.substInvOfIsUnit g hg1
  let σ : R⟦X⟧ →ₐ[R] R⟦X⟧ := PowerSeries.substAlgHom hg
  let τ : R⟦X⟧ →ₐ[R] R⟦X⟧ := PowerSeries.substAlgHom hgInv
  have hσ := PowerSeries.coe_substAlgHom (R := R) (S := R) hg
  have hτ := PowerSeries.coe_substAlgHom (R := R) (S := R) hgInv
  refine AlgEquiv.ofAlgHom σ τ (AlgHom.ext fun F ↦ ?_) (AlgHom.ext fun F ↦ ?_)
  · rw [AlgHom.comp_apply, AlgHom.id_apply, show ⇑σ = PowerSeries.subst g from hσ,
      show ⇑τ = PowerSeries.subst (g.substInvOfIsUnit hg1) from hτ,
      PowerSeries.subst_comp_subst_apply hgInv hg, g.subst_substInvOfIsUnit_left hg0 hg1,
      PowerSeries.X_subst]
  · rw [AlgHom.comp_apply, AlgHom.id_apply, show ⇑σ = PowerSeries.subst g from hσ,
      show ⇑τ = PowerSeries.subst (g.substInvOfIsUnit hg1) from hτ,
      PowerSeries.subst_comp_subst_apply hg hgInv, g.subst_substInvOfIsUnit_right hg0 hg1,
      PowerSeries.X_subst]

@[simp]
theorem substAlgEquiv_apply {g : R⟦X⟧} (hg0 : g.constantCoeff = 0) (hg1 : IsUnit (g.coeff 1))
    (F : R⟦X⟧) : substAlgEquiv hg0 hg1 F = F.subst g :=
  congrFun (PowerSeries.coe_substAlgHom (R := R) (S := R) (HasSubst.of_constantCoeff_zero' hg0)) F

@[simp]
theorem substAlgEquiv_symm_apply {g : R⟦X⟧} (hg0 : g.constantCoeff = 0) (hg1 : IsUnit (g.coeff 1))
    (F : R⟦X⟧) : (substAlgEquiv hg0 hg1).symm F = F.subst (g.substInvOfIsUnit hg1) :=
  congrFun (PowerSeries.coe_substAlgHom (R := R) (S := R) (HasSubst.substInvOfIsUnit g hg1)) F

theorem subst_ne_zero_iff_of_isUnit {g : R⟦X⟧} (hg0 : g.constantCoeff = 0)
    (hg1 : IsUnit (g.coeff 1)) {F : R⟦X⟧} : (F.subst g : R⟦X⟧) ≠ 0 ↔ F ≠ 0 := by
  rw [← substAlgEquiv_apply hg0 hg1]
  exact map_ne_zero_iff (substAlgEquiv hg0 hg1) (substAlgEquiv hg0 hg1).injective

theorem isUnit_subst_iff_of_isUnit {g : R⟦X⟧} (hg0 : g.constantCoeff = 0)
    (hg1 : IsUnit (g.coeff 1)) {F : R⟦X⟧} : IsUnit (F.subst g : R⟦X⟧) ↔ IsUnit F := by
  let e := substAlgEquiv hg0 hg1
  rw [← substAlgEquiv_apply hg0 hg1]
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.map e.toRingHom⟩
  have h : IsUnit (e.symm (e F)) := hu.map e.symm.toRingHom
  rwa [e.symm_apply_apply] at h

theorem C_pow_dvd_subst_iff_of_isUnit {g : R⟦X⟧} (hg0 : g.constantCoeff = 0)
    (hg1 : IsUnit (g.coeff 1)) (r : R) (k : ℕ) {F : R⟦X⟧} :
    (C r : R⟦X⟧) ^ k ∣ (F.subst g : R⟦X⟧) ↔ (C r : R⟦X⟧) ^ k ∣ F := by
  let e := substAlgEquiv hg0 hg1
  have heC : e ((C r : R⟦X⟧) ^ k) = (C r : R⟦X⟧) ^ k := by
    rw [map_pow, ← PowerSeries.algebraMap_eq, e.commutes]
  have heCsym : e.symm ((C r : R⟦X⟧) ^ k) = (C r : R⟦X⟧) ^ k := by
    rw [map_pow, ← PowerSeries.algebraMap_eq, e.symm.commutes]
  rw [← substAlgEquiv_apply hg0 hg1]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨e.symm q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨e q, ?_⟩⟩
  · have h := congrArg e.symm hq
    rwa [e.symm_apply_apply, map_mul, heCsym] at h
  · have h := congrArg e hq
    rwa [map_mul, heC] at h

theorem span_subst_comap_eq {g : R⟦X⟧} (hg0 : g.constantCoeff = 0) (hg1 : IsUnit (g.coeff 1))
    (F : R⟦X⟧) :
    (Ideal.span {(F.subst g : R⟦X⟧)}).comap (substAlgEquiv hg0 hg1).toRingHom = Ideal.span {F} := by
  let e := substAlgEquiv hg0 hg1
  ext H
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  change (F.subst g : R⟦X⟧) ∣ e H ↔ F ∣ H
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨e.symm q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨e q, ?_⟩⟩
  · have h := congrArg e.symm hq
    rwa [e.symm_apply_apply, map_mul, ← substAlgEquiv_apply hg0 hg1, e.symm_apply_apply] at h
  · rw [hq, map_mul, substAlgEquiv_apply]

/-- The $R$-algebra isomorphism `(R⟦X⟧ ⧸ Ideal.span {F}) ≃ₐ[R] (R⟦X⟧ ⧸ Ideal.span {F.subst g})`
induced by `substAlgEquiv hg0 hg1`. -/
noncomputable def quotientSpanSubstAlgEquiv {g : R⟦X⟧} (hg0 : g.constantCoeff = 0)
    (hg1 : IsUnit (g.coeff 1)) (F : R⟦X⟧) :
    (R⟦X⟧ ⧸ Ideal.span {F}) ≃ₐ[R] (R⟦X⟧ ⧸ Ideal.span {(F.subst g : R⟦X⟧)}) := by
  let e := substAlgEquiv hg0 hg1
  let mk₁ : R⟦X⟧ →ₐ[R] R⟦X⟧ ⧸ Ideal.span {F} := Ideal.Quotient.mkₐ R (Ideal.span {F})
  let mk₂ : R⟦X⟧ →ₐ[R] R⟦X⟧ ⧸ Ideal.span {(F.subst g : R⟦X⟧)} :=
    Ideal.Quotient.mkₐ R (Ideal.span {(F.subst g : R⟦X⟧)})
  have h₁ : ∀ x ∈ Ideal.span {F}, (mk₂.comp e.toAlgHom) x = 0 := fun x hx ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
    change Ideal.Quotient.mk (Ideal.span {(F.subst g : R⟦X⟧)}) (e (F * q)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul, substAlgEquiv_apply]
    exact Ideal.mem_span_singleton.mpr ⟨e q, rfl⟩
  have h₂ : ∀ y ∈ Ideal.span {(F.subst g : R⟦X⟧)}, (mk₁.comp e.symm.toAlgHom) y = 0 := fun y hy ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hy
    change Ideal.Quotient.mk (Ideal.span {F}) (e.symm ((F.subst g : R⟦X⟧) * q)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul, ← substAlgEquiv_apply hg0 hg1, e.symm_apply_apply]
    exact Ideal.mem_span_singleton.mpr ⟨e.symm q, rfl⟩
  refine AlgEquiv.ofAlgHom (Ideal.Quotient.liftₐ (Ideal.span {F}) (mk₂.comp e.toAlgHom) h₁)
    (Ideal.Quotient.liftₐ (Ideal.span {(F.subst g : R⟦X⟧)}) (mk₁.comp e.symm.toAlgHom) h₂) ?_ ?_
  · refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun x ↦ ?_)
    change mk₂ (e (e.symm x)) = mk₂ x
    rw [e.apply_symm_apply]
  · refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun x ↦ ?_)
    change mk₁ (e.symm (e x)) = mk₁ x
    rw [e.symm_apply_apply]

/-- The $R$-linear equivalence `(R⟦X⟧ ⧸ Ideal.span {F}) ≃ₗ[R] (R⟦X⟧ ⧸ Ideal.span {F.subst g})`. -/
noncomputable def quotientSpanSubstLinearEquiv {g : R⟦X⟧} (hg0 : g.constantCoeff = 0)
    (hg1 : IsUnit (g.coeff 1)) (F : R⟦X⟧) :
    (R⟦X⟧ ⧸ Ideal.span {F}) ≃ₗ[R] (R⟦X⟧ ⧸ Ideal.span {(F.subst g : R⟦X⟧)}) :=
  (quotientSpanSubstAlgEquiv hg0 hg1 F).toLinearEquiv

end SubstAutomorphism

section DVRSubstInvariance
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem muInvariant_subst_of_isUnit {g : O⟦X⟧} (hg0 : g.constantCoeff = 0)
    (hg1 : IsUnit (g.coeff 1)) (F : O⟦X⟧) :
    PowerSeries.muInvariant (F.subst g) = F.muInvariant := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  have hdvd (k : ℕ) :
      (k : ℕ∞) ≤ PowerSeries.muInvariant (F.subst g) ↔ (k : ℕ∞) ≤ F.muInvariant := by
    rw [← PowerSeries.C_pow_dvd_iff_le_muInvariant hϖ,
      ← PowerSeries.C_pow_dvd_iff_le_muInvariant hϖ, map_pow]
    exact C_pow_dvd_subst_iff_of_isUnit hg0 hg1 ϖ k
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  · have hFg : (F.subst g : O⟦X⟧) ≠ 0 := (subst_ne_zero_iff_of_isUnit hg0 hg1).mpr hF
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.muInvariant_eq_top_iff.not.mpr hF)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.muInvariant_eq_top_iff.not.mpr hFg)
    rw [← hn, ← hm]
    exact le_antisymm (hm ▸ (hdvd n).mp hn.le) (hn ▸ (hdvd m).mpr hm.le)

theorem seriesMu_subst_of_isUnit {g : O⟦X⟧} (hg0 : g.constantCoeff = 0)
    (hg1 : IsUnit (g.coeff 1)) (F : O⟦X⟧) :
    TauCeti.Iwasawa.seriesMu O (F.subst g) = TauCeti.Iwasawa.seriesMu O F := by
  rw [TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant,
    TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant, muInvariant_subst_of_isUnit hg0 hg1]

private lemma order_map_residue_eq_one {g : O⟦X⟧} (hg0 : g.constantCoeff = 0)
    (hg1 : IsUnit (g.coeff 1)) : (g.map (residue O)).order = 1 := by
  refine (PowerSeries.order_eq_nat (n := 1)).mpr ⟨?_, fun i hi ↦ ?_⟩
  · rw [PowerSeries.coeff_map]
    exact (hg1.map (residue O)).ne_zero
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, map_zero]

theorem lambdaInvariant_subst_of_isUnit {g : O⟦X⟧} (hg0 : g.constantCoeff = 0)
    (hg1 : IsUnit (g.coeff 1)) (F : O⟦X⟧) :
    PowerSeries.lambdaInvariant (F.subst g) = F.lambdaInvariant := by
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  obtain ⟨m, F₀, -, hF₀, rfl⟩ := PowerSeries.exists_eq_C_pow_mul hϖ hF
  have hϖm : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ.ne_zero
  have hg_sub : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  have hF₀g : PowerSeries.muInvariant (F₀.subst g) = 0 := by
    rw [muInvariant_subst_of_isUnit hg0 hg1, hF₀]
  have hmul : ((C (ϖ ^ m) * F₀).subst g : O⟦X⟧) = C (ϖ ^ m) * (F₀.subst g : O⟦X⟧) := by
    rw [PowerSeries.subst_mul hg_sub, PowerSeries.subst_C]
    rfl
  rw [hmul, PowerSeries.lambdaInvariant_C_mul hϖm, PowerSeries.lambdaInvariant_C_mul hϖm]
  have hmap : PowerSeries.map (residue O) (F₀.subst g : O⟦X⟧) =
      (PowerSeries.map (residue O) F₀).subst (PowerSeries.map (residue O) g) :=
    PowerSeries.map_subst (h := residue O) hg_sub F₀
  have hord_zero : (PowerSeries.map (residue O) g).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, map_zero]
  have hord : (PowerSeries.lambdaInvariant (F₀.subst g) : ℕ∞) = (F₀.lambdaInvariant : ℕ∞) := by
    rw [← PowerSeries.order_map_residue_eq_lambdaInvariant hF₀g,
      ← PowerSeries.order_map_residue_eq_lambdaInvariant hF₀, hmap,
      PowerSeries.order_subst hord_zero, order_map_residue_eq_one hg0 hg1, one_mul]
  exact Nat.cast_inj.mp hord

theorem seriesLambda_subst_of_isUnit [IsAdicComplete (maximalIdeal O) O] {g : O⟦X⟧}
    (hg0 : g.constantCoeff = 0) (hg1 : IsUnit (g.coeff 1)) (F : O⟦X⟧) :
    TauCeti.Iwasawa.seriesLambda O (F.subst g) = TauCeti.Iwasawa.seriesLambda O F := by
  rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
    TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
    lambdaInvariant_subst_of_isUnit hg0 hg1]

end DVRSubstInvariance

/-! ### 2. Binomial Coordinates, Unit Group Action, and Frobenius Invariance -/

section BinomialCoordinate
variable {p : ℕ} [Fact p.Prime]

/-- The $p$-adic binomial coordinate series $(1 + X)^a - 1 \in O\llbracket X \rrbracket$. -/
noncomputable def binomCoord (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (a : ℤ_[p]) : O⟦X⟧ :=
  PowerSeries.binomialSeries O a - 1

theorem binomCoord_def (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (a : ℤ_[p]) :
    binomCoord O a = PowerSeries.binomialSeries O a - 1 := (rfl)

@[simp]
theorem one_add_binomCoord (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (a : ℤ_[p]) :
    1 + binomCoord O a = PowerSeries.binomialSeries O a := add_sub_cancel 1 _

@[simp]
theorem constantCoeff_binomCoord (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (a : ℤ_[p]) :
    (binomCoord O a).constantCoeff = 0 := by simp [binomCoord]

@[simp]
theorem hasSubst_binomCoord (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (a : ℤ_[p]) :
    HasSubst (binomCoord O a) := HasSubst.of_constantCoeff_zero' (constantCoeff_binomCoord O a)

@[simp]
theorem coeff_one_binomCoord (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (a : ℤ_[p]) :
    (binomCoord O a).coeff 1 = algebraMap ℤ_[p] O a := by
  rw [binomCoord, map_sub, PowerSeries.binomialSeries_coeff, Ring.choose_one_right,
    Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_one, ite_eq_right one_ne_zero, sub_zero]

@[simp]
theorem binomCoord_natCast (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (m : ℕ) :
    binomCoord O (m : ℤ_[p]) = (1 + PowerSeries.X) ^ m - 1 := by
  rw [binomCoord, PowerSeries.binomialSeries_nat]

@[simp]
theorem binomCoord_zero (O : Type*) [CommRing O] [Algebra ℤ_[p] O] :
    binomCoord O (0 : ℤ_[p]) = 0 := by simpa using binomCoord_natCast O (p := p) 0

@[simp]
theorem binomCoord_one (O : Type*) [CommRing O] [Algebra ℤ_[p] O] :
    binomCoord O (1 : ℤ_[p]) = PowerSeries.X := by
  rw [← Nat.cast_one, binomCoord_natCast, pow_one, add_sub_cancel_left]

@[scoped simp]
theorem map_binomialSeries_padic (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (a : ℤ_[p]) :
    (PowerSeries.binomialSeries ℤ_[p] a).map (algebraMap ℤ_[p] O) =
      PowerSeries.binomialSeries O a := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, PowerSeries.binomialSeries_coeff,
    smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem map_binomCoord (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (a : ℤ_[p]) :
    (binomCoord ℤ_[p] a).map (algebraMap ℤ_[p] O) = binomCoord O a := by
  rw [binomCoord, binomCoord, map_sub, map_one, map_binomialSeries_padic]

theorem subst_binomialSeries_binomCoord_padic (a b : ℤ_[p]) :
    ((PowerSeries.binomialSeries ℤ_[p] b).subst (binomCoord ℤ_[p] a) : ℤ_[p]⟦X⟧) =
      PowerSeries.binomialSeries ℤ_[p] (a * b) := by
  have h := AbstractMeasure.amiceTransform_map_mulLeft (AbstractMeasure.dirac ℤ_[p] b) a
  simpa only [AbstractMeasure.map_dirac, ContinuousMap.coe_mulLeft,
    AbstractMeasure.amiceTransform_dirac, binomCoord] using h.symm

theorem subst_binomialSeries_binomCoord (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (a b : ℤ_[p]) :
    ((PowerSeries.binomialSeries O b).subst (binomCoord O a) : O⟦X⟧) =
      PowerSeries.binomialSeries O (a * b) := by
  have hm := PowerSeries.map_subst (h := algebraMap ℤ_[p] O) (hasSubst_binomCoord ℤ_[p] a)
    (PowerSeries.binomialSeries ℤ_[p] b)
  change PowerSeries.map (algebraMap ℤ_[p] O)
      ((PowerSeries.binomialSeries ℤ_[p] b).subst (binomCoord ℤ_[p] a) : ℤ_[p]⟦X⟧) =
      ((PowerSeries.binomialSeries ℤ_[p] b).map (algebraMap ℤ_[p] O)).subst
        ((binomCoord ℤ_[p] a).map (algebraMap ℤ_[p] O)) at hm
  rw [← map_binomialSeries_padic O b, ← map_binomCoord O a, ← hm,
    subst_binomialSeries_binomCoord_padic, map_binomialSeries_padic]

@[simp]
theorem subst_binomCoord (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (a b : ℤ_[p]) :
    ((binomCoord O b).subst (binomCoord O a) : O⟦X⟧) = binomCoord O (a * b) := by
  rw [binomCoord_def O b, PowerSeries.subst_sub (hasSubst_binomCoord O a), PowerSeries.subst_one,
    subst_binomialSeries_binomCoord, binomCoord_def]

theorem subst_subst_binomCoord (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (a b : ℤ_[p])
    (F : O⟦X⟧) :
    PowerSeries.subst (binomCoord O a) (F.subst (binomCoord O b)) =
      F.subst (binomCoord O (a * b)) := by
  rw [PowerSeries.subst_comp_subst_apply (hasSubst_binomCoord O b) (hasSubst_binomCoord O a),
    subst_binomCoord]

theorem isUnit_coeff_one_binomCoord_unit (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (c : ℤ_[p]ˣ) :
    IsUnit ((binomCoord O (c : ℤ_[p])).coeff 1) := by
  rw [coeff_one_binomCoord]
  exact c.isUnit.map (algebraMap ℤ_[p] O)

/-- The $O$-algebra automorphism of $O\llbracket X \rrbracket$ attached to $c \in
\mathbb{Z}_p^\times$, sending $F \mapsto F((1 + X)^c - 1)$ with inverse
`binomCoordAlgEquiv O c⁻¹`. -/
noncomputable def binomCoordAlgEquiv (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
    (c : ℤ_[p]ˣ) : O⟦X⟧ ≃ₐ[O] O⟦X⟧ := by
  let hc := hasSubst_binomCoord O (c : ℤ_[p])
  let hcinv := hasSubst_binomCoord O ((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  let σ : O⟦X⟧ →ₐ[O] O⟦X⟧ := PowerSeries.substAlgHom hc
  let τ : O⟦X⟧ →ₐ[O] O⟦X⟧ := PowerSeries.substAlgHom hcinv
  have hσ := PowerSeries.coe_substAlgHom (R := O) (S := O) hc
  have hτ := PowerSeries.coe_substAlgHom (R := O) (S := O) hcinv
  refine AlgEquiv.ofAlgHom σ τ (AlgHom.ext fun F ↦ ?_) (AlgHom.ext fun F ↦ ?_)
  · rw [AlgHom.comp_apply, AlgHom.id_apply,
      show ⇑σ = PowerSeries.subst (R := O) (S := O) (binomCoord O (c : ℤ_[p])) from hσ,
      show ⇑τ = PowerSeries.subst (R := O) (S := O) (binomCoord O (↑c⁻¹ : ℤ_[p])) from hτ,
      subst_subst_binomCoord, ← Units.val_mul, mul_inv_cancel, Units.val_one, binomCoord_one,
      PowerSeries.X_subst]
  · rw [AlgHom.comp_apply, AlgHom.id_apply,
      show ⇑σ = PowerSeries.subst (R := O) (S := O) (binomCoord O (c : ℤ_[p])) from hσ,
      show ⇑τ = PowerSeries.subst (R := O) (S := O) (binomCoord O (↑c⁻¹ : ℤ_[p])) from hτ,
      subst_subst_binomCoord, ← Units.val_mul, inv_mul_cancel, Units.val_one, binomCoord_one,
      PowerSeries.X_subst]

@[simp]
theorem binomCoordAlgEquiv_apply (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (c : ℤ_[p]ˣ)
    (F : O⟦X⟧) : binomCoordAlgEquiv O c F = F.subst (binomCoord O (c : ℤ_[p])) :=
  congrFun (PowerSeries.coe_substAlgHom (R := O) (S := O) (hasSubst_binomCoord O (c : ℤ_[p]))) F

@[simp]
theorem binomCoordAlgEquiv_symm (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (c : ℤ_[p]ˣ) :
    (binomCoordAlgEquiv O c).symm = binomCoordAlgEquiv O c⁻¹ := AlgEquiv.ext fun _ ↦ rfl

theorem binomCoordAlgEquiv_symm_apply (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (c : ℤ_[p]ˣ)
    (F : O⟦X⟧) :
    (binomCoordAlgEquiv O c).symm F = F.subst (binomCoord O ((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
  rw [binomCoordAlgEquiv_symm, binomCoordAlgEquiv_apply]

theorem binomCoordAlgEquiv_eq_substAlgEquiv (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
    (c : ℤ_[p]ˣ) :
    binomCoordAlgEquiv O c =
      substAlgEquiv (constantCoeff_binomCoord O (c : ℤ_[p]))
        (isUnit_coeff_one_binomCoord_unit O c) := by
  ext F : 1
  rw [binomCoordAlgEquiv_apply, substAlgEquiv_apply]

@[simp]
theorem binomCoordAlgEquiv_one (O : Type*) [CommRing O] [Algebra ℤ_[p] O] :
    binomCoordAlgEquiv O (1 : ℤ_[p]ˣ) = AlgEquiv.refl := by
  ext F : 1
  rw [binomCoordAlgEquiv_apply, Units.val_one, binomCoord_one, PowerSeries.X_subst]
  rfl

theorem binomCoordAlgEquiv_mul (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (c₁ c₂ : ℤ_[p]ˣ) :
    binomCoordAlgEquiv O (c₁ * c₂) =
      (binomCoordAlgEquiv O c₂).trans (binomCoordAlgEquiv O c₁) := by
  ext F : 1
  rw [binomCoordAlgEquiv_apply, AlgEquiv.trans_apply, binomCoordAlgEquiv_apply,
    binomCoordAlgEquiv_apply, subst_subst_binomCoord, Units.val_mul]

end BinomialCoordinate

section BinomialUnitInvariance
variable {p : ℕ} [Fact p.Prime]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]

@[simp]
theorem muInvariant_subst_binomCoord_unit (c : ℤ_[p]ˣ) (F : O⟦X⟧) :
    PowerSeries.muInvariant (F.subst (binomCoord O (c : ℤ_[p]))) = F.muInvariant :=
  muInvariant_subst_of_isUnit (constantCoeff_binomCoord O (c : ℤ_[p]))
    (isUnit_coeff_one_binomCoord_unit O c) F

@[simp]
theorem seriesMu_subst_binomCoord_unit (c : ℤ_[p]ˣ) (F : O⟦X⟧) :
    TauCeti.Iwasawa.seriesMu O (F.subst (binomCoord O (c : ℤ_[p]))) =
      TauCeti.Iwasawa.seriesMu O F :=
  seriesMu_subst_of_isUnit (constantCoeff_binomCoord O (c : ℤ_[p]))
    (isUnit_coeff_one_binomCoord_unit O c) F

@[simp]
theorem lambdaInvariant_subst_binomCoord_unit (c : ℤ_[p]ˣ) (F : O⟦X⟧) :
    PowerSeries.lambdaInvariant (F.subst (binomCoord O (c : ℤ_[p]))) = F.lambdaInvariant :=
  lambdaInvariant_subst_of_isUnit (constantCoeff_binomCoord O (c : ℤ_[p]))
    (isUnit_coeff_one_binomCoord_unit O c) F

@[simp]
theorem seriesLambda_subst_binomCoord_unit [IsAdicComplete (maximalIdeal O) O] (c : ℤ_[p]ˣ)
    (F : O⟦X⟧) :
    TauCeti.Iwasawa.seriesLambda O (F.subst (binomCoord O (c : ℤ_[p]))) =
      TauCeti.Iwasawa.seriesLambda O F :=
  seriesLambda_subst_of_isUnit (constantCoeff_binomCoord O (c : ℤ_[p]))
    (isUnit_coeff_one_binomCoord_unit O c) F

end BinomialUnitInvariance

section FrobeniusMuInvariance
variable {p : ℕ} [Fact p.Prime]

section GeneralDVR
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [CharP (ResidueField O) p]

theorem map_residue_one_add_X_pow_sub_one :
    (((1 + PowerSeries.X : O⟦X⟧) ^ p - 1).map (residue O)) =
      (PowerSeries.X : (ResidueField O)⟦X⟧) ^ p := by
  have : CharP (ResidueField O)⟦X⟧ p := charP_of_injective_ringHom PowerSeries.C_injective p
  rw [map_sub, map_pow, map_add, map_one, PowerSeries.map_X,
    add_pow_char (1 : (ResidueField O)⟦X⟧) PowerSeries.X, one_pow, add_sub_cancel_left]

private lemma map_residue_subst_frob (F₀ : O⟦X⟧) :
    PowerSeries.map (residue O) (F₀.subst ((1 + PowerSeries.X : O⟦X⟧) ^ p - 1) : O⟦X⟧) =
      (PowerSeries.map (residue O) F₀).subst ((PowerSeries.X : (ResidueField O)⟦X⟧) ^ p) := by
  have hφ : HasSubst ((1 + PowerSeries.X : O⟦X⟧) ^ p - 1) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hm := PowerSeries.map_subst (h := residue O) hφ F₀
  change PowerSeries.map (residue O) (F₀.subst _ : O⟦X⟧) =
    (PowerSeries.map (residue O) F₀).subst (PowerSeries.map (residue O) _) at hm
  rwa [map_residue_one_add_X_pow_sub_one (p := p)] at hm

theorem muInvariant_subst_one_add_X_pow_sub_one (F : O⟦X⟧) :
    PowerSeries.muInvariant (F.subst ((1 + PowerSeries.X : O⟦X⟧) ^ p - 1)) = F.muInvariant := by
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  obtain ⟨m, F₀, -, hF₀, rfl⟩ := PowerSeries.exists_eq_C_pow_mul hϖ hF
  let φ : O⟦X⟧ := (1 + PowerSeries.X) ^ p - 1
  have hφ : HasSubst φ := HasSubst.of_constantCoeff_zero' (by simp [φ])
  have hmul : ((C (ϖ ^ m) * F₀).subst φ : O⟦X⟧) = C (ϖ ^ m) * (F₀.subst φ : O⟦X⟧) := by
    rw [PowerSeries.subst_mul hφ, PowerSeries.subst_C]
    rfl
  have hXp0 : ((PowerSeries.X : (ResidueField O)⟦X⟧) ^ p).constantCoeff = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (Fact.out : p.Prime).ne_zero]
  have hXp_ne : ((PowerSeries.X : (ResidueField O)⟦X⟧) ^ p) ≠ 0 :=
    pow_ne_zero p PowerSeries.X_ne_zero
  have hF₀φ_mu : PowerSeries.muInvariant (F₀.subst φ) = 0 := by
    rw [PowerSeries.muInvariant_eq_zero_iff, map_residue_subst_frob (p := p)]
    exact (PowerSeries.subst_eq_zero_iff hXp0 hXp_ne).not.mpr
      (PowerSeries.muInvariant_eq_zero_iff.mp hF₀)
  rw [hmul, PowerSeries.muInvariant_C_mul, PowerSeries.muInvariant_C_mul, hF₀φ_mu, hF₀]

theorem C_pow_dvd_subst_one_add_X_pow_sub_one_iff {ϖ : O} (hϖ : Irreducible ϖ) (k : ℕ) (F : O⟦X⟧) :
    (C ϖ : O⟦X⟧) ^ k ∣ (F.subst ((1 + PowerSeries.X : O⟦X⟧) ^ p - 1) : O⟦X⟧) ↔
      (C ϖ : O⟦X⟧) ^ k ∣ F := by
  rw [← map_pow, PowerSeries.C_pow_dvd_iff_le_muInvariant hϖ,
    PowerSeries.C_pow_dvd_iff_le_muInvariant hϖ, muInvariant_subst_one_add_X_pow_sub_one (p := p)]

theorem seriesMu_subst_one_add_X_pow_sub_one (F : O⟦X⟧) :
    TauCeti.Iwasawa.seriesMu O (F.subst ((1 + PowerSeries.X : O⟦X⟧) ^ p - 1)) =
      TauCeti.Iwasawa.seriesMu O F := by
  rw [TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant,
    TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant,
    muInvariant_subst_one_add_X_pow_sub_one (p := p)]

theorem lambdaInvariant_subst_one_add_X_pow_sub_one (F : O⟦X⟧) :
    PowerSeries.lambdaInvariant (F.subst ((1 + PowerSeries.X : O⟦X⟧) ^ p - 1)) =
      p * F.lambdaInvariant := by
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  obtain ⟨m, F₀, -, hF₀, rfl⟩ := PowerSeries.exists_eq_C_pow_mul hϖ hF
  have hϖm : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ.ne_zero
  let φ : O⟦X⟧ := (1 + PowerSeries.X) ^ p - 1
  have hφ : HasSubst φ := HasSubst.of_constantCoeff_zero' (by simp [φ])
  have hmul : ((C (ϖ ^ m) * F₀).subst φ : O⟦X⟧) = C (ϖ ^ m) * (F₀.subst φ : O⟦X⟧) := by
    rw [PowerSeries.subst_mul hφ, PowerSeries.subst_C]
    rfl
  have hF₀φ : PowerSeries.muInvariant (F₀.subst φ) = 0 := by
    rw [muInvariant_subst_one_add_X_pow_sub_one (p := p), hF₀]
  rw [hmul, PowerSeries.lambdaInvariant_C_mul hϖm, PowerSeries.lambdaInvariant_C_mul hϖm]
  have hXp0 : ((PowerSeries.X : (ResidueField O)⟦X⟧) ^ p).constantCoeff = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (Fact.out : p.Prime).ne_zero]
  have hXp_ord : ((PowerSeries.X : (ResidueField O)⟦X⟧) ^ p).order = p := by
    rw [PowerSeries.order_pow, PowerSeries.order_X, nsmul_one]
  have hord : (PowerSeries.lambdaInvariant (F₀.subst φ) : ℕ∞) = ↑(p * F₀.lambdaInvariant) := by
    rw [← PowerSeries.order_map_residue_eq_lambdaInvariant hF₀φ, map_residue_subst_frob (p := p),
      PowerSeries.order_subst hXp0, hXp_ord,
      PowerSeries.order_map_residue_eq_lambdaInvariant hF₀, Nat.cast_mul]
  exact Nat.cast_inj.mp hord

theorem seriesLambda_subst_one_add_X_pow_sub_one [IsAdicComplete (maximalIdeal O) O] (F : O⟦X⟧) :
    TauCeti.Iwasawa.seriesLambda O (F.subst ((1 + PowerSeries.X : O⟦X⟧) ^ p - 1)) =
      p * TauCeti.Iwasawa.seriesLambda O F := by
  rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
    TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
    lambdaInvariant_subst_one_add_X_pow_sub_one (p := p)]

end GeneralDVR

section PadicFrobenius

private lemma charP_residueField_padicInt : CharP (ResidueField ℤ_[p]) p :=
  charP_of_injective_ringHom (PadicInt.residueField (p := p)).symm.toRingHom.injective p

theorem C_pow_dvd_subst_one_add_X_pow_sub_one_padic_iff (k : ℕ) (F : ℤ_[p]⟦X⟧) :
    (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ k ∣
      (F.subst ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p - 1) : ℤ_[p]⟦X⟧) ↔
      (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ k ∣ F := by
  have : CharP (ResidueField ℤ_[p]) p := charP_residueField_padicInt
  exact C_pow_dvd_subst_one_add_X_pow_sub_one_iff (p := p) PadicInt.irreducible_p k F

theorem seriesMu_subst_one_add_X_pow_sub_one_padic (F : ℤ_[p]⟦X⟧) :
    TauCeti.Iwasawa.seriesMu ℤ_[p] (F.subst ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p - 1)) =
      TauCeti.Iwasawa.seriesMu ℤ_[p] F := by
  have : CharP (ResidueField ℤ_[p]) p := charP_residueField_padicInt
  exact seriesMu_subst_one_add_X_pow_sub_one (p := p) F

theorem seriesMu_subst_binomCoord_prime_padic (F : ℤ_[p]⟦X⟧) :
    TauCeti.Iwasawa.seriesMu ℤ_[p] (F.subst (binomCoord ℤ_[p] (p : ℤ_[p]))) =
      TauCeti.Iwasawa.seriesMu ℤ_[p] F := by
  rw [binomCoord_natCast]
  exact seriesMu_subst_one_add_X_pow_sub_one_padic F

theorem seriesLambda_subst_binomCoord_prime_padic (F : ℤ_[p]⟦X⟧) :
    TauCeti.Iwasawa.seriesLambda ℤ_[p] (F.subst (binomCoord ℤ_[p] (p : ℤ_[p]))) =
      p * TauCeti.Iwasawa.seriesLambda ℤ_[p] F := by
  have : CharP (ResidueField ℤ_[p]) p := charP_residueField_padicInt
  rw [binomCoord_natCast]
  exact seriesLambda_subst_one_add_X_pow_sub_one (p := p) F

end PadicFrobenius
end FrobeniusMuInvariance

/-! ### 3. Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section WitnessesAndSharpness

private lemma isDistinguished_X_sq_add_C_p (p : ℕ) [Fact p.Prime] :
    (Polynomial.X ^ 2 + Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]).IsDistinguishedAt
      (maximalIdeal ℤ_[p]) := by
  refine ⟨⟨fun {i} hi ↦ ?_⟩, Polynomial.monic_X_pow_add_C (p : ℤ_[p]) (by decide : 2 ≠ 0)⟩
  rw [Polynomial.natDegree_X_pow_add_C] at hi
  rcases i with _ | _ | i
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by decide : 0 ≠ 2),
      Polynomial.coeff_C_zero, zero_add, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self (p : ℤ_[p])
  · simp
  · omega

private lemma one_add_X_mul_binomCoord_neg_one (p : ℕ) [Fact p.Prime] :
    (1 + PowerSeries.X : ℤ_[p]⟦X⟧) * binomCoord ℤ_[p] (-1 : ℤ_[p]) = -PowerSeries.X := by
  have h1 : (1 + PowerSeries.X : ℤ_[p]⟦X⟧) = PowerSeries.binomialSeries ℤ_[p] (1 : ℤ_[p]) := by
    simpa using (PowerSeries.binomialSeries_nat (A := ℤ_[p]) (R := ℤ_[p]) 1).symm
  have hmul : (1 + PowerSeries.X : ℤ_[p]⟦X⟧) * (1 + binomCoord ℤ_[p] (-1 : ℤ_[p])) = 1 := by
    rw [h1, one_add_binomCoord, ← PowerSeries.binomialSeries_add, add_neg_cancel,
      PowerSeries.binomialSeries_zero]
  linear_combination hmul

private lemma C_p_add_X_sq_invariants (p : ℕ) [Fact p.Prime] :
    TauCeti.Iwasawa.seriesMu ℤ_[p] (C (p : ℤ_[p]) + PowerSeries.X ^ 2) = 0 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[p] (C (p : ℤ_[p]) + PowerSeries.X ^ 2) = 2 := by
  let P : ℤ_[p][X] := Polynomial.X ^ 2 + Polynomial.C (p : ℤ_[p])
  have H : PowerSeries.IsWeierstrassFactorization ((P : ℤ_[p]⟦X⟧) * 1) P 1 :=
    ⟨isDistinguished_X_sq_add_C_p p, isUnit_one, rfl⟩
  have hcoe : (P : ℤ_[p]⟦X⟧) = C (p : ℤ_[p]) + PowerSeries.X ^ 2 := by
    dsimp [P]
    rw [Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, add_comm]
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant]
    have hmu0 : (C (p : ℤ_[p]) + PowerSeries.X ^ 2 : ℤ_[p]⟦X⟧).muInvariant = 0 := by
      simpa only [hcoe, mul_one] using H.muInvariant_eq_zero
    rw [hmu0, ENat.toNat_zero]
  · rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant]
    have hlam2 : (C (p : ℤ_[p]) + PowerSeries.X ^ 2 : ℤ_[p]⟦X⟧).lambdaInvariant = P.natDegree := by
      simpa only [hcoe, mul_one] using H.natDegree_eq_lambdaInvariant.symm
    exact hlam2.trans Polynomial.natDegree_X_pow_add_C

theorem binomCoord_neg_one_witness (p : ℕ) [Fact p.Prime] :
    let F : ℤ_[p]⟦X⟧ := C (p : ℤ_[p]) + PowerSeries.X ^ 2
    let c : ℤ_[p]ˣ := -1
    F ≠ 0 ∧ (F.subst (binomCoord ℤ_[p] (c : ℤ_[p])) : ℤ_[p]⟦X⟧) ≠ F ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] F = 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] (F.subst (binomCoord ℤ_[p] (c : ℤ_[p]))) = 0 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[p] F = 2 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[p] (F.subst (binomCoord ℤ_[p] (c : ℤ_[p]))) = 2 := by
  intro F c
  have hf0 : F ≠ 0 := fun h0 ↦ by
    have hc2 : PowerSeries.coeff 2 F = 0 := by rw [h0, map_zero]
    dsimp [F] at hc2
    rw [map_add, PowerSeries.coeff_C, ite_eq_right (by decide : 2 ≠ 0), zero_add,
      PowerSeries.coeff_X_pow_self] at hc2
    exact one_ne_zero hc2
  have hne : (F.subst (binomCoord ℤ_[p] (c : ℤ_[p])) : ℤ_[p]⟦X⟧) ≠ F := fun heq ↦ by
    have hb : HasSubst (binomCoord ℤ_[p] (-1 : ℤ_[p])) := hasSubst_binomCoord ℤ_[p] (-1)
    have hsub : (F.subst (binomCoord ℤ_[p] (c : ℤ_[p])) : ℤ_[p]⟦X⟧) =
        C (p : ℤ_[p]) + (binomCoord ℤ_[p] (-1 : ℤ_[p])) ^ 2 := by
      change ((C (p : ℤ_[p]) + PowerSeries.X ^ 2).subst (binomCoord ℤ_[p] (-1 : ℤ_[p])) :
        ℤ_[p]⟦X⟧) = _
      rw [PowerSeries.subst_add hb, PowerSeries.subst_C, PowerSeries.subst_pow hb,
        PowerSeries.subst_X hb]
      rfl
    have hsq : (binomCoord ℤ_[p] (-1 : ℤ_[p])) ^ 2 = PowerSeries.X ^ 2 :=
      add_left_cancel (hsub ▸ heq)
    have hrel := congrArg (fun S : ℤ_[p]⟦X⟧ ↦ S ^ 2) (one_add_X_mul_binomCoord_neg_one p)
    change ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) * binomCoord ℤ_[p] (-1 : ℤ_[p])) ^ 2 =
      (-PowerSeries.X : ℤ_[p]⟦X⟧) ^ 2 at hrel
    rw [mul_pow, hsq, neg_sq] at hrel
    have h4 := congrArg (PowerSeries.coeff 4) hrel
    have hexp : (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ 2 * PowerSeries.X ^ 2 =
        PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by ring
    rw [hexp] at h4
    simp [PowerSeries.coeff_X_pow] at h4
  obtain ⟨hmu, hlam⟩ := C_p_add_X_sq_invariants p
  refine ⟨hf0, hne, hmu, ?_, hlam, ?_⟩
  · rw [seriesMu_subst_binomCoord_unit, hmu]
  · rw [seriesLambda_subst_binomCoord_unit, hlam]

theorem binomCoord_neg_one_padic2_witness :
    let F : ℤ_[2]⟦X⟧ := C (2 : ℤ_[2]) + PowerSeries.X ^ 2
    let c : ℤ_[2]ˣ := -1
    (F.subst (binomCoord ℤ_[2] (c : ℤ_[2])) : ℤ_[2]⟦X⟧) ≠ F ∧
      TauCeti.Iwasawa.seriesMu ℤ_[2] (F.subst (binomCoord ℤ_[2] (c : ℤ_[2]))) = 0 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[2] (F.subst (binomCoord ℤ_[2] (c : ℤ_[2]))) = 2 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[2] (F.subst ((1 + PowerSeries.X) ^ 2 - 1)) = 0 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[2] (F.subst ((1 + PowerSeries.X) ^ 2 - 1)) = 4 := by
  intro F c
  obtain ⟨-, hne, hmu, hmu_c, hlam, hlam_c⟩ := binomCoord_neg_one_witness 2
  have hF_eq : F = C ((2 : ℕ) : ℤ_[2]) + PowerSeries.X ^ 2 := by simp [F]
  have hmu_frob : TauCeti.Iwasawa.seriesMu ℤ_[2] (F.subst ((1 + PowerSeries.X) ^ 2 - 1)) = 0 := by
    rw [seriesMu_subst_one_add_X_pow_sub_one_padic, hF_eq, hmu]
  have hlam_frob :
      TauCeti.Iwasawa.seriesLambda ℤ_[2] (F.subst ((1 + PowerSeries.X) ^ 2 - 1)) = 4 := by
    have h := seriesLambda_subst_binomCoord_prime_padic (p := 2) F
    rwa [binomCoord_natCast, hF_eq, hlam] at h
  exact ⟨by simpa [hF_eq, c] using hne, by simpa [hF_eq, c] using hmu_c,
    by simpa [hF_eq, c] using hlam_c, hmu_frob, hlam_frob⟩

theorem binomCoord_neg_one_padic3_witness :
    let F : ℤ_[3]⟦X⟧ := C (3 : ℤ_[3]) + PowerSeries.X ^ 2
    let c : ℤ_[3]ˣ := -1
    (F.subst (binomCoord ℤ_[3] (c : ℤ_[3])) : ℤ_[3]⟦X⟧) ≠ F ∧
      TauCeti.Iwasawa.seriesMu ℤ_[3] (F.subst (binomCoord ℤ_[3] (c : ℤ_[3]))) = 0 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[3] (F.subst (binomCoord ℤ_[3] (c : ℤ_[3]))) = 2 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[3] (F.subst ((1 + PowerSeries.X) ^ 3 - 1)) = 0 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[3] (F.subst ((1 + PowerSeries.X) ^ 3 - 1)) = 6 := by
  intro F c
  obtain ⟨-, hne, hmu, hmu_c, hlam, hlam_c⟩ := binomCoord_neg_one_witness 3
  have hF_eq : F = C ((3 : ℕ) : ℤ_[3]) + PowerSeries.X ^ 2 := by simp [F]
  have hmu_frob : TauCeti.Iwasawa.seriesMu ℤ_[3] (F.subst ((1 + PowerSeries.X) ^ 3 - 1)) = 0 := by
    rw [seriesMu_subst_one_add_X_pow_sub_one_padic, hF_eq, hmu]
  have hlam_frob :
      TauCeti.Iwasawa.seriesLambda ℤ_[3] (F.subst ((1 + PowerSeries.X) ^ 3 - 1)) = 6 := by
    have h := seriesLambda_subst_binomCoord_prime_padic (p := 3) F
    rwa [binomCoord_natCast, hF_eq, hlam] at h
  exact ⟨by simpa [hF_eq, c] using hne, by simpa [hF_eq, c] using hmu_c,
    by simpa [hF_eq, c] using hlam_c, hmu_frob, hlam_frob⟩

theorem seriesMu_subst_binomCoord_zero_ne (p : ℕ) [Fact p.Prime] :
    let F : ℤ_[p]⟦X⟧ := C (p : ℤ_[p]) + PowerSeries.X
    ¬ IsUnit (0 : ℤ_[p]) ∧ TauCeti.Iwasawa.seriesMu ℤ_[p] F = 0 ∧
      (F.subst (binomCoord ℤ_[p] (0 : ℤ_[p])) : ℤ_[p]⟦X⟧) = C (p : ℤ_[p]) ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] (F.subst (binomCoord ℤ_[p] (0 : ℤ_[p]))) = 1 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] (F.subst (binomCoord ℤ_[p] (0 : ℤ_[p]))) ≠
        TauCeti.Iwasawa.seriesMu ℤ_[p] F := by
  intro F
  have hmuF : TauCeti.Iwasawa.seriesMu ℤ_[p] F = 0 := by
    have hw := (TauCeti.Iwasawa.seriesMu_and_seriesLambda_padic_witness p).2.2.2.1
    rwa [add_comm] at hw
  have hsub : (F.subst (binomCoord ℤ_[p] (0 : ℤ_[p])) : ℤ_[p]⟦X⟧) = C (p : ℤ_[p]) := by
    have hz : HasSubst (0 : ℤ_[p]⟦X⟧) := HasSubst.zero
    rw [binomCoord_zero]
    change ((C (p : ℤ_[p]) + PowerSeries.X).subst (0 : ℤ_[p]⟦X⟧) : ℤ_[p]⟦X⟧) = C (p : ℤ_[p])
    rw [PowerSeries.subst_add hz, PowerSeries.subst_C, PowerSeries.subst_X hz, add_zero]
    rfl
  have hmuCp : TauCeti.Iwasawa.seriesMu ℤ_[p] (C (p : ℤ_[p])) = 1 := by
    simpa only [pow_one] using TauCeti.Iwasawa.seriesMu_C_pow PadicInt.irreducible_p 1
  have hmu_sub : TauCeti.Iwasawa.seriesMu ℤ_[p] (F.subst (binomCoord ℤ_[p] (0 : ℤ_[p]))) = 1 := by
    rw [hsub, hmuCp]
  have hne : TauCeti.Iwasawa.seriesMu ℤ_[p] (F.subst (binomCoord ℤ_[p] (0 : ℤ_[p]))) ≠
      TauCeti.Iwasawa.seriesMu ℤ_[p] F := by
    rw [hmu_sub, hmuF]
    exact Nat.one_ne_zero
  exact ⟨not_isUnit_zero, hmuF, hsub, hmu_sub, hne⟩

theorem seriesMu_subst_C_p_mul_X_ne (p : ℕ) [Fact p.Prime] :
    let g : ℤ_[p]⟦X⟧ := C (p : ℤ_[p]) * PowerSeries.X
    g.constantCoeff = 0 ∧ ¬ IsUnit (g.coeff 1) ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] (PowerSeries.X : ℤ_[p]⟦X⟧) = 0 ∧
      ((PowerSeries.X : ℤ_[p]⟦X⟧).subst g : ℤ_[p]⟦X⟧) = g ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] ((PowerSeries.X : ℤ_[p]⟦X⟧).subst g) = 1 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] ((PowerSeries.X : ℤ_[p]⟦X⟧).subst g) ≠
        TauCeti.Iwasawa.seriesMu ℤ_[p] (PowerSeries.X : ℤ_[p]⟦X⟧) := by
  intro g
  have hg0 : g.constantCoeff = 0 := by simp [g]
  have hg1 : ¬ IsUnit (g.coeff 1) := by
    have hc1 : g.coeff 1 = (p : ℤ_[p]) := by simp [g]
    rw [hc1]
    exact PadicInt.irreducible_p.not_isUnit
  have hmuX : TauCeti.Iwasawa.seriesMu ℤ_[p] (PowerSeries.X : ℤ_[p]⟦X⟧) = 0 := by
    rw [TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant]
    have hX0 : (PowerSeries.X : ℤ_[p]⟦X⟧).muInvariant = 0 := by
      rw [PowerSeries.muInvariant_eq_zero_iff, PowerSeries.map_X]
      exact PowerSeries.X_ne_zero
    rw [hX0, ENat.toNat_zero]
  have hsub : ((PowerSeries.X : ℤ_[p]⟦X⟧).subst g : ℤ_[p]⟦X⟧) = g :=
    PowerSeries.subst_X (HasSubst.of_constantCoeff_zero' hg0)
  have hmu_sub : TauCeti.Iwasawa.seriesMu ℤ_[p] ((PowerSeries.X : ℤ_[p]⟦X⟧).subst g) = 1 := by
    rw [hsub]
    exact (TauCeti.Iwasawa.seriesMu_and_seriesLambda_padic_witness p).2.1
  have hne : TauCeti.Iwasawa.seriesMu ℤ_[p] ((PowerSeries.X : ℤ_[p]⟦X⟧).subst g) ≠
      TauCeti.Iwasawa.seriesMu ℤ_[p] (PowerSeries.X : ℤ_[p]⟦X⟧) := by
    rw [hmu_sub, hmuX]
    exact Nat.one_ne_zero
  exact ⟨hg0, hg1, hmuX, hsub, hmu_sub, hne⟩

end WitnessesAndSharpness
end Iwasawa.CoordInvariance
