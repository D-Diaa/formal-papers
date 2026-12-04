module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic

/-!
# Pseudo-Isomorphisms and Elementary Iwasawa Torsion Modules

Concrete Iwasawa structure theory over `ℤ_[p]⟦X⟧` and `ℤ_[p][X]` for a prime `p`:
Weierstrass preparation `g = p ^ μ * P * u`, quotient isomorphism `ℤ_[p]⟦X⟧ ⧸ (P) ≃ₐ[ℤ_[p]]
ℤ_[p][X] ⧸ (P)`, pseudo-nullity and pseudo-isomorphisms with finite-layer defect bounds and
non-symmetry sharpness at `p = 3`, additive `(μ, λ)` invariants, height-one elementary structure
homomorphism (Washington, GTM 83, Theorem 13.12), and invariance of `(μ, λ)` under
pseudo-isomorphism.
-/

@[expose] public section

open scoped Polynomial PowerSeries BigOperators

namespace NumberTheory.IwasawaTheory.PseudoIsoElementary
/-- Scoped primality witness for `3`, supporting ground realizations over `ℤ_[3]⟦X⟧`. -/
scoped instance instPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
/-- Scoped primality witness for `5`, supporting ground realizations over `ℤ_[5]⟦X⟧`. -/
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
/-! ### Part 1: Weierstrass Preparation and Quotient Bridge over `ℤ_[p]⟦X⟧` -/
/-- Iwasawa Weierstrass factorization `g = p ^ μ * P * u` with `P` distinguished and `u` a unit. -/
def IsIwasawaFactorization (p : ℕ) [Fact p.Prime] (g : ℤ_[p]⟦X⟧) (μ : ℕ)
    (P : ℤ_[p][X]) (u : ℤ_[p]⟦X⟧) : Prop :=
  P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ IsUnit u ∧
    g = (p : ℤ_[p]⟦X⟧) ^ μ * Polynomial.toPowerSeries P * u
private theorem p_pow_natCast_eq_C (p μ : ℕ) [Fact p.Prime] :
    ((p : ℤ_[p]⟦X⟧) ^ μ) = PowerSeries.C ((p : ℤ_[p]) ^ μ) := by
  rw [← map_natCast PowerSeries.C p, ← map_pow]
private theorem coeff_p_pow_mul (p μ : ℕ) [Fact p.Prime] (f : ℤ_[p]⟦X⟧) (i : ℕ) :
    PowerSeries.coeff i ((p : ℤ_[p]⟦X⟧) ^ μ * f) = (p : ℤ_[p]) ^ μ * PowerSeries.coeff i f := by
  rw [p_pow_natCast_eq_C, PowerSeries.coeff_C_mul]
/-- Every nonzero `g : ℤ_[p]⟦X⟧` factors as `p ^ μ * g₀` with nonzero reduction modulo `p`. -/
theorem exists_p_pow_mul_residue_ne_zero (p : ℕ) [Fact p.Prime] {g : ℤ_[p]⟦X⟧} (hg : g ≠ 0) :
    ∃ (μ : ℕ) (g₀ : ℤ_[p]⟦X⟧), g = (p : ℤ_[p]⟦X⟧) ^ μ * g₀ ∧
      g₀.map (IsLocalRing.residue ℤ_[p]) ≠ 0 ∧ g₀.map PadicInt.toZMod ≠ 0 := by
  classical
  have hmin : ∃ n i : ℕ, PowerSeries.coeff i g ≠ 0 ∧ (PowerSeries.coeff i g).valuation = n := by
    by_contra h
    push Not at h
    exact hg (PowerSeries.ext fun i ↦ by
      by_contra hne
      exact h (PowerSeries.coeff i g).valuation i hne rfl)
  let μ : ℕ := Nat.find hmin
  have hdvd : ∀ i : ℕ, (p : ℤ_[p]) ^ μ ∣ PowerSeries.coeff i g := fun i ↦ by
    by_cases hi : PowerSeries.coeff i g = 0
    · exact hi ▸ dvd_zero _
    · rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hi]
      exact Nat.find_min' hmin ⟨i, hi, rfl⟩
  let g₀ : ℤ_[p]⟦X⟧ := PowerSeries.mk fun i ↦ Classical.choose (hdvd i)
  have hmul : g = (p : ℤ_[p]⟦X⟧) ^ μ * g₀ := PowerSeries.ext fun i ↦ by
    rw [coeff_p_pow_mul, PowerSeries.coeff_mk]
    exact Classical.choose_spec (hdvd i)
  have hres : g₀.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
    obtain ⟨i₀, hi₀, hval₀⟩ := Nat.find_spec hmin
    have hcoeff₀ : PowerSeries.coeff i₀ g = (p : ℤ_[p]) ^ μ * PowerSeries.coeff i₀ g₀ := by
      rw [← coeff_p_pow_mul, ← hmul]
    have hc₀ : PowerSeries.coeff i₀ g₀ ≠ 0 := fun hz ↦ hi₀ (by rw [hcoeff₀, hz, mul_zero])
    have hv₀ : (PowerSeries.coeff i₀ g₀).valuation = 0 := by
      have hvsum := PadicInt.valuation_p_pow_mul μ (PowerSeries.coeff i₀ g₀) hc₀
      rw [← hcoeff₀, hval₀] at hvsum
      omega
    intro hmap
    have hcm : PowerSeries.coeff i₀ (g₀.map (IsLocalRing.residue ℤ_[p])) = 0 := by
      rw [hmap, map_zero]
    rw [PowerSeries.coeff_map, IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p,
      ← pow_one (p : ℤ_[p]), PadicInt.mem_span_pow_iff_le_valuation _ hc₀ 1, hv₀] at hcm
    omega
  refine ⟨μ, g₀, hmul, hres, fun htoz ↦ hres (PowerSeries.ext fun i ↦ ?_)⟩
  rw [PowerSeries.coeff_map, map_zero]
  have hi : PowerSeries.coeff i (g₀.map PadicInt.toZMod) = 0 := by rw [htoz, map_zero]
  rwa [PowerSeries.coeff_map, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    ← IsLocalRing.residue_eq_zero_iff] at hi
/-- Every nonzero `g : ℤ_[p]⟦X⟧` admits an Iwasawa Weierstrass factorization `g = p ^ μ * P * u`. -/
theorem exists_isIwasawaFactorization (p : ℕ) [Fact p.Prime] {g : ℤ_[p]⟦X⟧} (hg : g ≠ 0) :
    ∃ (μ : ℕ) (P : ℤ_[p][X]) (u : ℤ_[p]⟦X⟧), IsIwasawaFactorization p g μ P u := by
  obtain ⟨μ, g₀, hmul, hres, -⟩ := exists_p_pow_mul_residue_ne_zero p hg
  refine ⟨μ, g₀.weierstrassDistinguished hres, g₀.weierstrassUnit hres,
    g₀.isDistinguishedAt_weierstrassDistinguished hres, g₀.isUnit_weierstrassUnit hres, ?_⟩
  rw [mul_assoc]
  change g = (p : ℤ_[p]⟦X⟧) ^ μ * (↑(g₀.weierstrassDistinguished hres) * g₀.weierstrassUnit hres)
  rwa [← g₀.eq_weierstrassDistinguished_mul_weierstrassUnit hres]
/-- The `p`-adic `μ`-order of `g : ℤ_[p]⟦X⟧`, equal to `0` when `g = 0`. -/
noncomputable def seriesMuOrder (p : ℕ) [Fact p.Prime] (g : ℤ_[p]⟦X⟧) : ℕ := by
  classical exact if hg : g = 0 then 0 else (exists_isIwasawaFactorization p hg).choose
/-- The canonical distinguished polynomial factor of `g : ℤ_[p]⟦X⟧`, equal to `1` when `g = 0`. -/
noncomputable def seriesDistinguished (p : ℕ) [Fact p.Prime] (g : ℤ_[p]⟦X⟧) : ℤ_[p][X] := by
  classical exact if hg : g = 0 then 1 else (exists_isIwasawaFactorization p hg).choose_spec.choose
/-- The canonical unit power series factor of `g : ℤ_[p]⟦X⟧`, equal to `1` when `g = 0`. -/
noncomputable def seriesUnit (p : ℕ) [Fact p.Prime] (g : ℤ_[p]⟦X⟧) : ℤ_[p]⟦X⟧ := by
  classical
  exact if hg : g = 0 then 1
    else (exists_isIwasawaFactorization p hg).choose_spec.choose_spec.choose
/-- Simp normalization `seriesMuOrder p 0 = 0`. -/
@[scoped simp]
theorem seriesMuOrder_zero (p : ℕ) [Fact p.Prime] : seriesMuOrder p 0 = 0 := by simp [seriesMuOrder]
/-- Canonical Iwasawa Weierstrass factorization of a nonzero power series `g : ℤ_[p]⟦X⟧`. -/
theorem isIwasawaFactorization_series (p : ℕ) [Fact p.Prime] {g : ℤ_[p]⟦X⟧} (hg : g ≠ 0) :
    IsIwasawaFactorization p g (seriesMuOrder p g) (seriesDistinguished p g) (seriesUnit p g) := by
  simp only [seriesMuOrder, seriesDistinguished, seriesUnit, hg, dite_false]
  exact (exists_isIwasawaFactorization p hg).choose_spec.choose_spec.choose_spec
private theorem p_pow_cancel_powerSeries {p : ℕ} [Fact p.Prime] (μ : ℕ) {f₁ f₂ : ℤ_[p]⟦X⟧}
    (h : (p : ℤ_[p]⟦X⟧) ^ μ * f₁ = (p : ℤ_[p]⟦X⟧) ^ μ * f₂) : f₁ = f₂ :=
  PowerSeries.ext fun i ↦ by
    have hi := congrArg (PowerSeries.coeff i) h
    rw [coeff_p_pow_mul, coeff_p_pow_mul] at hi
    exact mul_left_cancel₀ (pow_ne_zero μ (NeZero.ne (p : ℤ_[p]))) hi
private theorem not_p_dvd_all_of_weierstrass {p : ℕ} [Fact p.Prime] {P : ℤ_[p][X]} {u : ℤ_[p]⟦X⟧}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (hu : IsUnit u)
    {k : ℕ} (hk : 1 ≤ k) (q : ℤ_[p]⟦X⟧) :
    Polynomial.toPowerSeries P * u ≠ (p : ℤ_[p]⟦X⟧) ^ k * q := by
  intro heq
  have hwf : (Polynomial.toPowerSeries P * u).IsWeierstrassFactorization P u := ⟨hP, hu, rfl⟩
  refine hwf.map_ne_zero (PowerSeries.ext fun i ↦ ?_)
  rw [PowerSeries.coeff_map, map_zero, heq, coeff_p_pow_mul, IsLocalRing.residue_eq_zero_iff,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_one, mul_assoc]
  exact dvd_mul_right (p : ℤ_[p]) _
private theorem mu_le_of_iwasawa {p : ℕ} [Fact p.Prime] {g : ℤ_[p]⟦X⟧}
    {μ₁ μ₂ : ℕ} {P₁ P₂ : ℤ_[p][X]} {u₁ u₂ : ℤ_[p]⟦X⟧}
    (h₁ : IsIwasawaFactorization p g μ₁ P₁ u₁) (h₂ : IsIwasawaFactorization p g μ₂ P₂ u₂) :
    μ₁ ≤ μ₂ := by
  by_contra hlt
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_ge hlt)
  have hk' : (p : ℤ_[p]⟦X⟧) ^ μ₁ = (p : ℤ_[p]⟦X⟧) ^ μ₂ * (p : ℤ_[p]⟦X⟧) ^ (k + 1) := by
    rw [hk, Nat.add_assoc, pow_add]
  have hcomb : (p : ℤ_[p]⟦X⟧) ^ μ₂ * (Polynomial.toPowerSeries P₂ * u₂) =
      (p : ℤ_[p]⟦X⟧) ^ μ₂ * ((p : ℤ_[p]⟦X⟧) ^ (k + 1) * (Polynomial.toPowerSeries P₁ * u₁)) := by
    linear_combination h₁.2.2 - h₂.2.2 + hk' * Polynomial.toPowerSeries P₁ * u₁
  exact not_p_dvd_all_of_weierstrass h₂.1 h₂.2.1 (Nat.le_add_left 1 k) _
    (p_pow_cancel_powerSeries μ₂ hcomb)

/-- Uniqueness of the Iwasawa Weierstrass factorization `(μ, P, u)` over `ℤ_[p]⟦X⟧`. -/
theorem isIwasawaFactorization_unique {p : ℕ} [Fact p.Prime] {g : ℤ_[p]⟦X⟧}
    {μ₁ μ₂ : ℕ} {P₁ P₂ : ℤ_[p][X]} {u₁ u₂ : ℤ_[p]⟦X⟧}
    (h₁ : IsIwasawaFactorization p g μ₁ P₁ u₁) (h₂ : IsIwasawaFactorization p g μ₂ P₂ u₂) :
    μ₁ = μ₂ ∧ P₁ = P₂ ∧ u₁ = u₂ := by
  have hmu : μ₁ = μ₂ := le_antisymm (mu_le_of_iwasawa h₁ h₂) (mu_le_of_iwasawa h₂ h₁)
  subst hmu
  have hcomb : (p : ℤ_[p]⟦X⟧) ^ μ₁ * (Polynomial.toPowerSeries P₁ * u₁) =
      (p : ℤ_[p]⟦X⟧) ^ μ₁ * (Polynomial.toPowerSeries P₂ * u₂) := by
    linear_combination h₂.2.2 - h₁.2.2
  have hwf₁ : (Polynomial.toPowerSeries P₁ * u₁).IsWeierstrassFactorization P₁ u₁ :=
    ⟨h₁.1, h₁.2.1, rfl⟩
  obtain ⟨hPeq, hueq⟩ := hwf₁.elim ⟨h₂.1, h₂.2.1, p_pow_cancel_powerSeries μ₁ hcomb⟩
  exact ⟨rfl, hPeq, hueq⟩

/-- Any Iwasawa factorization `(μ, P, u)` of `g` agrees with canonical projections. -/
theorem isIwasawaFactorization_eq_series {p : ℕ} [Fact p.Prime] {g : ℤ_[p]⟦X⟧}
    {μ : ℕ} {P : ℤ_[p][X]} {u : ℤ_[p]⟦X⟧} (h : IsIwasawaFactorization p g μ P u) :
    μ = seriesMuOrder p g ∧ P = seriesDistinguished p g ∧ u = seriesUnit p g := by
  have hg : g ≠ 0 := fun hzero ↦ by
    obtain ⟨hP, hu, heq⟩ := h
    have hz : (p : ℤ_[p]⟦X⟧) ^ μ * (Polynomial.toPowerSeries P * u) = (p : ℤ_[p]⟦X⟧) ^ μ * 0 := by
      rw [mul_zero, ← mul_assoc, ← heq, hzero]
    have hwf : (Polynomial.toPowerSeries P * u).IsWeierstrassFactorization P u := ⟨hP, hu, rfl⟩
    exact hwf.map_ne_zero (by rw [p_pow_cancel_powerSeries μ hz, map_zero])
  exact isIwasawaFactorization_unique h (isIwasawaFactorization_series p hg)

/-- Canonical `ℤ_[p]`-algebra isomorphism `(ℤ_[p]⟦X⟧ ⧸ (P)) ≃ₐ[ℤ_[p]] (ℤ_[p][X] ⧸ (P))`. -/
noncomputable def distinguishedQuotEquiv {p : ℕ} [Fact p.Prime] {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    (ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries P}) ≃ₐ[ℤ_[p]] (ℤ_[p][X] ⧸ Ideal.span {P}) :=
  hP.algEquivQuotient.symm
/-- Canonical `ℤ_[p]`-power basis on `ℤ_[p]⟦X⟧ ⧸ (P)` for a distinguished polynomial `P`. -/
noncomputable def distinguishedPowerBasis {p : ℕ} [Fact p.Prime] {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    PowerBasis ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries P}) :=
  (AdjoinRoot.powerBasis' hP.monic).map hP.algEquivQuotient
/-- Simp dimension formula `(distinguishedPowerBasis hP).dim = P.natDegree`. -/
@[scoped simp]
theorem distinguishedPowerBasis_dim {p : ℕ} [Fact p.Prime] {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    (distinguishedPowerBasis hP).dim = P.natDegree := by
  change ((AdjoinRoot.powerBasis' hP.monic).map hP.algEquivQuotient).dim = P.natDegree
  exact (PowerBasis.map_dim (AdjoinRoot.powerBasis' hP.monic) hP.algEquivQuotient).trans
    (AdjoinRoot.powerBasis'_dim hP.monic)
/-- For distinguished `P`, `ℤ_[p]⟦X⟧ ⧸ (P)` is free over `ℤ_[p]` of rank `P.natDegree`. -/
theorem finrank_quotient_distinguished {p : ℕ} [Fact p.Prime] {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    Module.Free ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries P}) ∧
      Module.Finite ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries P}) ∧
      Module.finrank ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries P}) = P.natDegree :=
  ⟨Module.Free.of_basis (distinguishedPowerBasis hP).basis, (distinguishedPowerBasis hP).finite,
    by rw [(distinguishedPowerBasis hP).finrank, distinguishedPowerBasis_dim]⟩
private theorem p_pow_torsionFree_quotient_distinguished {p : ℕ} [Fact p.Prime] {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (k : ℕ) {y : ℤ_[p]⟦X⟧}
    (hdvd : Polynomial.toPowerSeries P ∣ (p : ℤ_[p]⟦X⟧) ^ k * y) :
    Polynomial.toPowerSeries P ∣ y := by
  let pb := distinguishedPowerBasis hP
  let q : ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries P} := Ideal.Quotient.mk _ y
  have hq0 : ((p : ℤ_[p]) ^ k) • q = 0 := by
    change Ideal.Quotient.mk (Ideal.span {Polynomial.toPowerSeries P}) (((p : ℤ_[p]) ^ k) • y) = 0
    rw [Algebra.smul_def, map_pow, map_natCast, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr hdvd
  have hy0 : q = 0 := pb.basis.repr.injective (Finsupp.ext fun j ↦ by
    have hj := congrArg (fun z ↦ pb.basis.repr z j) hq0
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hj
    rw [map_zero, Finsupp.zero_apply]
    exact (mul_eq_zero.mp hj).resolve_left (pow_ne_zero k (NeZero.ne (p : ℤ_[p]))))
  rwa [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
private theorem nonempty_quotPairEquiv {p : ℕ} [Fact p.Prime] (m : ℕ) {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    Nonempty ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m, Polynomial.toPowerSeries P}) ≃+
      (Fin (distinguishedPowerBasis hP).dim → ZMod (p ^ m))) := by
  let pb := distinguishedPowerBasis hP
  let mkP : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries P}) :=
    Submodule.mkQ (Ideal.span {Polynomial.toPowerSeries P})
  let φ : ℤ_[p]⟦X⟧ →+ (Fin pb.dim → ZMod (p ^ m)) :=
    { toFun := fun f j ↦ PadicInt.toZModPow m (pb.basis.repr (mkP f) j)
      map_zero' := funext fun _ ↦ by simp
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [Pi.add_apply] }
  have hsurj : Function.Surjective φ := fun w ↦ by
    have hzm := ZMod.ringHom_surjective (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m))
    let c : Fin pb.dim → ℤ_[p] := fun j ↦ Classical.choose (hzm (w j))
    obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _
      (pb.basis.repr.symm (Finsupp.equivFunOnFinite.symm c))
    refine ⟨f, funext fun j ↦ ?_⟩
    change PadicInt.toZModPow m (pb.basis.repr (mkP f) j) = w j
    have hmk : mkP f = pb.basis.repr.symm (Finsupp.equivFunOnFinite.symm c) := hf
    rw [hmk, LinearEquiv.apply_symm_apply]
    exact Classical.choose_spec (hzm (w j))
  have hker : φ.ker =
      (Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m, Polynomial.toPowerSeries P}).toAddSubgroup := by
    ext f
    rw [AddMonoidHom.mem_ker]
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
    · have hdvd : ∀ j : Fin pb.dim, (p : ℤ_[p]) ^ m ∣ pb.basis.repr (mkP f) j := fun j ↦ by
        rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow m, RingHom.mem_ker]
        exact congrFun hf j
      let a : Fin pb.dim → ℤ_[p] := fun j ↦ Classical.choose (hdvd j)
      obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _
        (pb.basis.repr.symm (Finsupp.equivFunOnFinite.symm a))
      have hmk_eq : mkP f = mkP ((p : ℤ_[p]⟦X⟧) ^ m * g) := pb.basis.repr.injective
        (Finsupp.ext fun j ↦ by
          rw [show (p : ℤ_[p]⟦X⟧) ^ m * g = ((p : ℤ_[p]) ^ m) • g by
            rw [Algebra.smul_def, map_pow, map_natCast], map_smul, map_smul, Finsupp.smul_apply,
            smul_eq_mul]
          have hg' : mkP g = pb.basis.repr.symm (Finsupp.equivFunOnFinite.symm a) := hg
          rw [hg', LinearEquiv.apply_symm_apply]
          exact Classical.choose_spec (hdvd j))
      have hsub : f - (p : ℤ_[p]⟦X⟧) ^ m * g ∈ Ideal.span {Polynomial.toPowerSeries P} := by
        rw [← Submodule.Quotient.mk_eq_zero]
        exact sub_eq_zero.mpr hmk_eq
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hsub
      exact Ideal.mem_span_pair.mpr ⟨g, r, by linear_combination -hr⟩
    · obtain ⟨g, r, hgr⟩ := Ideal.mem_span_pair.mp hf
      have hf_eq : f = ((p : ℤ_[p]) ^ m) • g + Polynomial.toPowerSeries P * r := by
        rw [Algebra.smul_def, map_pow, map_natCast]
        linear_combination -hgr
      refine funext fun j ↦ ?_
      change PadicInt.toZModPow m (pb.basis.repr (mkP f) j) = 0
      have hmkP : mkP (Polynomial.toPowerSeries P * r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
      have hpz : PadicInt.toZModPow m ((p : ℤ_[p]) ^ m) = 0 := by
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      rw [hf_eq, map_add, hmkP, add_zero, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
        map_mul, hpz, zero_mul]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

/-- For every `m : ℕ` and distinguished `P : ℤ_[p][X]`, `ℤ_[p]⟦X⟧ ⧸ (p ^ m, P)` is finite. -/
theorem finite_quotient_p_pow_distinguished {p : ℕ} [Fact p.Prime] (m : ℕ) {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    Finite (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m, Polynomial.toPowerSeries P}) := by
  obtain ⟨e⟩ := nonempty_quotPairEquiv m hP
  exact Finite.of_equiv _ e.symm.toEquiv

/-- For distinguished `P`, `Nat.card (ℤ_[p]⟦X⟧ ⧸ (p ^ m, P)) = p ^ (m * P.natDegree)`. -/
theorem natCard_quotient_p_pow_distinguished {p : ℕ} [Fact p.Prime] (m : ℕ) {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    [Finite (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m, Polynomial.toPowerSeries P})] :
    Nat.card (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m, Polynomial.toPowerSeries P}) =
      p ^ (m * P.natDegree) := by
  cases nonempty_fintype (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m, Polynomial.toPowerSeries P})
  obtain ⟨e⟩ := nonempty_quotPairEquiv m hP
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e.toEquiv, ← Nat.card_eq_fintype_card,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin, distinguishedPowerBasis_dim hP, ← pow_mul]
/-- Every Eisenstein binomial `X ^ d + p` (`1 ≤ d`) over `ℤ_[p]` is distinguished of degree `d`. -/
theorem isDistinguished_X_pow_add_p (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    (Polynomial.X ^ d + Polynomial.C (p : ℤ_[p])).IsDistinguishedAt
      (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      (Polynomial.X ^ d + Polynomial.C (p : ℤ_[p])).natDegree = d := by
  have hdeg : (Polynomial.X ^ d + Polynomial.C (p : ℤ_[p])).natDegree = d :=
    Polynomial.natDegree_X_pow_add_C (n := d) (r := (p : ℤ_[p]))
  refine ⟨⟨⟨fun {n} hn ↦ ?_⟩, Polynomial.monic_X_pow_add_C (p : ℤ_[p]) (by omega)⟩, hdeg⟩
  rw [hdeg] at hn
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hn.ne, zero_add,
    Polynomial.coeff_C]
  split_ifs with h0
  · rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  · exact Ideal.zero_mem _
/-! ### Part 2: Pseudo-Nullity and Pseudo-Isomorphisms over `ℤ_[p]⟦X⟧` -/
/-- Over `ℤ_[p]⟦X⟧`, a module `M` is pseudo-null when its top submodule `(⊤ : Submodule _ M)` is
finite. -/
def IsPseudoNull (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] : Prop :=
  Finite (⊤ : Submodule ℤ_[p]⟦X⟧ M)
private theorem isPseudoNull_iff_finite {p : ℕ} [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] : IsPseudoNull p M ↔ Finite M :=
  ⟨fun h ↦ @Finite.of_equiv _ _ h Submodule.topEquiv.toEquiv,
    fun h ↦ @Finite.of_equiv _ _ h Submodule.topEquiv.symm.toEquiv⟩
/-- A `ℤ_[p]⟦X⟧`-linear map `φ` is a pseudo-isomorphism when its kernel and cokernel are finite. -/
def IsPseudoIsomorphism {p : ℕ} [Fact p.Prime] {M N : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N]
    (φ : M →ₗ[ℤ_[p]⟦X⟧] N) : Prop :=
  Finite (LinearMap.ker φ) ∧ Finite (N ⧸ LinearMap.range φ)
private theorem nonempty_quotProdEquiv {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) : Nonempty (M ≃ (M ⧸ S) × S) := by
  classical
  let sec : (M ⧸ S) → M := fun q ↦ Classical.choose (Submodule.Quotient.mk_surjective S q)
  have hsec : ∀ q, Submodule.Quotient.mk (sec q) = q :=
    fun q ↦ Classical.choose_spec (Submodule.Quotient.mk_surjective S q)
  have hsub : ∀ x : M, x - sec (Submodule.Quotient.mk x) ∈ S := fun x ↦ by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hsec, sub_self]
  exact ⟨{ toFun := fun x ↦ (Submodule.Quotient.mk x, ⟨x - sec (Submodule.Quotient.mk x), hsub x⟩)
           invFun := fun qs ↦ sec qs.1 + qs.2.1
           left_inv := fun x ↦ by simp
           right_inv := fun ⟨q, s, hs⟩ ↦ by
             have hmk : Submodule.Quotient.mk (sec q + s) = q := by
               rw [Submodule.Quotient.mk_add, hsec, (Submodule.Quotient.mk_eq_zero S).mpr hs,
                 add_zero]
             exact Prod.ext hmk (Subtype.ext (by simp [hmk])) }⟩
private theorem finite_of_submodule_quot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (hS : Finite S) (hQ : Finite (M ⧸ S)) : Finite M := by
  obtain ⟨e⟩ := nonempty_quotProdEquiv S
  exact Finite.of_equiv _ e.symm
/-- Any `ℤ_[p]⟦X⟧`-submodule of a pseudo-null module is pseudo-null. -/
theorem isPseudoNull_submodule {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] (hM : IsPseudoNull p M) (S : Submodule ℤ_[p]⟦X⟧ M) :
    IsPseudoNull p S := by
  rw [isPseudoNull_iff_finite] at hM ⊢
  exact @Finite.of_injective _ _ hM S.subtype Subtype.val_injective
/-- Any quotient of a pseudo-null `ℤ_[p]⟦X⟧`-module is pseudo-null. -/
theorem isPseudoNull_quotient {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] (hM : IsPseudoNull p M) (S : Submodule ℤ_[p]⟦X⟧ M) :
    IsPseudoNull p (M ⧸ S) := by
  rw [isPseudoNull_iff_finite] at hM ⊢
  exact @Finite.of_surjective _ _ hM _ (Submodule.Quotient.mk_surjective S)
/-- Pseudo-nullity over `ℤ_[p]⟦X⟧` is closed under short-exact-sequence extensions. -/
theorem isPseudoNull_extension {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] (S : Submodule ℤ_[p]⟦X⟧ M)
    (hS : IsPseudoNull p S) (hQ : IsPseudoNull p (M ⧸ S)) : IsPseudoNull p M := by
  rw [isPseudoNull_iff_finite] at hS hQ ⊢
  exact finite_of_submodule_quot S hS hQ
private theorem isDistinguishedAt_X_pow (p s : ℕ) [Fact p.Prime] :
    (Polynomial.X ^ s : ℤ_[p][X]).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  refine ⟨⟨fun {n} hn ↦ ?_⟩, Polynomial.monic_X_pow s⟩
  rw [Polynomial.natDegree_X_pow] at hn
  rw [Polynomial.coeff_X_pow, ite_eq_right hn.ne]
  exact Ideal.zero_mem _
private theorem exists_p_pow_annihilator (p : ℕ) [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Finite M] :
    ∃ r : ℕ, ∀ x : M, ((p : ℤ_[p]⟦X⟧) ^ r) • x = 0 := by
  classical
  cases nonempty_fintype M
  let n : ℕ := Fintype.card M
  have hn_ne : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let r : ℕ := (n : ℤ_[p]).valuation
  let u : ℤ_[p]ˣ := PadicInt.unitCoeff hn_ne
  refine ⟨r, fun x ↦ ?_⟩
  have hnsmul : (n : ℤ_[p]⟦X⟧) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact card_nsmul_eq_zero
  have hu_eq : (n : ℤ_[p]⟦X⟧) = PowerSeries.C (u : ℤ_[p]) * (p : ℤ_[p]⟦X⟧) ^ r := by
    rw [← map_natCast PowerSeries.C n, p_pow_natCast_eq_C, ← map_mul]
    exact congrArg PowerSeries.C (PadicInt.unitCoeff_spec hn_ne)
  have hinv := congrArg (PowerSeries.C (↑u⁻¹ : ℤ_[p]) • ·) hnsmul
  rwa [hu_eq, smul_zero, ← mul_smul, ← mul_assoc, ← map_mul, Units.inv_mul, map_one,
    one_mul] at hinv
private theorem X_pow_card_smul_eq_zero (p : ℕ) [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Finite M] (x : M) :
    (PowerSeries.X ^ Nat.card M : ℤ_[p]⟦X⟧) • x = 0 := by
  classical
  cases nonempty_fintype M
  let n := Fintype.card M
  rw [Nat.card_eq_fintype_card]
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n + 1) ↦ (PowerSeries.X ^ k.1 : ℤ_[p]⟦X⟧) • x) (by simp [n])
  have hkill : ∀ a b : ℕ, a < b → b ≤ n →
      (PowerSeries.X ^ a : ℤ_[p]⟦X⟧) • x = (PowerSeries.X ^ b : ℤ_[p]⟦X⟧) • x →
      (PowerSeries.X ^ n : ℤ_[p]⟦X⟧) • x = 0 := fun a b hab hbn hab_eq ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    have hdiff : ((1 - PowerSeries.X ^ (d + 1) : ℤ_[p]⟦X⟧) * PowerSeries.X ^ a) • x = 0 := by
      rw [sub_mul, one_mul, ← pow_add, add_comm (d + 1) a, ← Nat.add_assoc, ← hd, sub_smul,
        hab_eq, sub_self]
    have hunit : IsUnit (1 - PowerSeries.X ^ (d + 1) : ℤ_[p]⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero d), sub_zero]
      exact isUnit_one
    obtain ⟨u, hu⟩ := hunit
    have hxa := congrArg ((↑u⁻¹ : ℤ_[p]⟦X⟧) • ·) hdiff
    rw [← hu, smul_zero, ← mul_smul, ← mul_assoc, Units.inv_mul, one_mul] at hxa
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (le_trans (le_of_lt hab) hbn)
    rw [hc, add_comm a c, pow_add, mul_smul, hxa, smul_zero]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hji
  · exact hkill i.1 j.1 hij (Nat.lt_succ_iff.mp j.2) heq
  · exact hkill j.1 i.1 hji (Nat.lt_succ_iff.mp i.2) heq.symm
/-- A finitely generated `ℤ_[p]⟦X⟧`-module is pseudo-null iff annihilated by `p ^ r` and `X ^ s`. -/
theorem isPseudoNull_iff_annihilated {p : ℕ} [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] :
    IsPseudoNull p M ↔ ∃ r s : ℕ, (∀ x : M, ((p : ℤ_[p]⟦X⟧) ^ r) • x = 0) ∧
      (∀ x : M, (PowerSeries.X ^ s : ℤ_[p]⟦X⟧) • x = 0) := by
  rw [isPseudoNull_iff_finite]
  refine ⟨fun hM ↦ ?_, fun ⟨r, s, hr, hs⟩ ↦ ?_⟩
  · have : Finite M := hM
    obtain ⟨r, hr⟩ := exists_p_pow_annihilator p M
    exact ⟨r, Nat.card M, hr, fun x ↦ X_pow_card_smul_eq_zero p x⟩
  · let J := Ideal.span {(p : ℤ_[p]⟦X⟧) ^ r, Polynomial.toPowerSeries (Polynomial.X ^ s : ℤ_[p][X])}
    have : Finite (ℤ_[p]⟦X⟧ ⧸ J) :=
      finite_quotient_p_pow_distinguished r (isDistinguishedAt_X_pow p s)
    obtain ⟨k, gen, hgen⟩ := Module.Finite.exists_fin (R := ℤ_[p]⟦X⟧) (M := M)
    have hJ_kill : ∀ (f : ℤ_[p]⟦X⟧) (x : M), f ∈ J → f • x = 0 := fun f x hf ↦ by
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hf
      have hxs : Polynomial.toPowerSeries (Polynomial.X ^ s : ℤ_[p][X]) = PowerSeries.X ^ s := by
        simp
      rw [← hab, add_smul, mul_smul, hr x, smul_zero, zero_add, hxs, mul_smul, hs x, smul_zero]
    let liftCoord : (j : Fin k) → (ℤ_[p]⟦X⟧ ⧸ J) → M := fun j q ↦
      Quotient.liftOn q (fun f ↦ f • gen j) fun a b hab ↦ by
        rw [← sub_eq_zero, ← sub_smul]
        exact hJ_kill (a - b) (gen j) ((Submodule.quotientRel_def J).mp hab)
    refine Finite.of_surjective (fun w : Fin k → (ℤ_[p]⟦X⟧ ⧸ J) ↦ ∑ j : Fin k, liftCoord j (w j))
      fun x ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.mp (hgen ▸ Submodule.mem_top)
    exact ⟨fun j ↦ Submodule.Quotient.mk (c j), hc⟩
/-- The identity map on any `ℤ_[p]⟦X⟧`-module is a pseudo-isomorphism. -/
theorem isPseudoIsomorphism_id {p : ℕ} [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] :
    IsPseudoIsomorphism (LinearMap.id : M →ₗ[ℤ_[p]⟦X⟧] M) := by
  refine ⟨?_, ?_⟩
  · rw [LinearMap.ker_id]
    infer_instance
  · rw [LinearMap.range_id]
    infer_instance
/-- Every `ℤ_[p]⟦X⟧`-linear equivalence defines a pseudo-isomorphism. -/
theorem isPseudoIsomorphism_linearEquiv {p : ℕ} [Fact p.Prime] {M N : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N]
    (e : M ≃ₗ[ℤ_[p]⟦X⟧] N) : IsPseudoIsomorphism e.toLinearMap := by
  refine ⟨?_, ?_⟩
  · rw [LinearEquiv.ker e]
    infer_instance
  · rw [LinearEquiv.range e]
    infer_instance
/-- Composition of two `ℤ_[p]⟦X⟧`-linear pseudo-isomorphisms is a pseudo-isomorphism. -/
theorem isPseudoIsomorphism_comp {p : ℕ} [Fact p.Prime] {M N P : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N]
    [AddCommGroup P] [Module ℤ_[p]⟦X⟧ P] {φ : M →ₗ[ℤ_[p]⟦X⟧] N} {ψ : N →ₗ[ℤ_[p]⟦X⟧] P}
    (hφ : IsPseudoIsomorphism φ) (hψ : IsPseudoIsomorphism ψ) :
    IsPseudoIsomorphism (ψ.comp φ) := by
  obtain ⟨hkerφ, hcokφ⟩ := hφ
  obtain ⟨hkerψ, hcokψ⟩ := hψ
  refine ⟨?_, ?_⟩
  · let res : LinearMap.ker (ψ.comp φ) →ₗ[ℤ_[p]⟦X⟧] LinearMap.ker ψ :=
      { toFun := fun x ↦ ⟨φ x.1, x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul φ r x.1) }
    have hker_res : Finite (LinearMap.ker res) :=
      Finite.of_injective (fun x : LinearMap.ker res ↦ (⟨x.1.1, congrArg Subtype.val x.2⟩ :
        LinearMap.ker φ)) fun _ _ hxy ↦
          Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker φ ↦ z.1) hxy))
    exact finite_of_submodule_quot (LinearMap.ker res) hker_res
      (Finite.of_injective res.quotKerEquivRange.toEquiv res.quotKerEquivRange.injective)
  · have hle : LinearMap.range (ψ.comp φ) ≤ LinearMap.range ψ := LinearMap.range_comp_le_range φ ψ
    let fac := Submodule.factor hle
    let mapRange := Submodule.mapQ (LinearMap.range φ) (LinearMap.range (ψ.comp φ)) ψ
      (fun _ ⟨m, hm⟩ ↦ ⟨m, hm ▸ rfl⟩)
    have hfin_ker : Finite (LinearMap.ker fac) := Finite.of_surjective
      (fun q : N ⧸ LinearMap.range φ ↦ (⟨mapRange q, by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩⟩ : LinearMap.ker fac))
      fun ⟨z, hz⟩ ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range ψ)).mp hz
        exact ⟨Submodule.Quotient.mk y, Subtype.ext rfl⟩
    exact finite_of_submodule_quot (LinearMap.ker fac) hfin_ker
      (Finite.of_equiv _
        (LinearMap.quotKerEquivOfSurjective fac (Submodule.factor_surjective hle)).symm.toEquiv)

/-- Coordinatewise product of finitely many `ℤ_[p]⟦X⟧`-linear pseudo-isomorphisms is a
pseudo-isomorphism. -/
theorem isPseudoIsomorphism_piMap {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    {M N : ι → Type*} [(i : ι) → AddCommGroup (M i)] [(i : ι) → Module ℤ_[p]⟦X⟧ (M i)]
    [(i : ι) → AddCommGroup (N i)] [(i : ι) → Module ℤ_[p]⟦X⟧ (N i)]
    {φ : (i : ι) → M i →ₗ[ℤ_[p]⟦X⟧] N i} (hφ : ∀ i : ι, IsPseudoIsomorphism (φ i)) :
    IsPseudoIsomorphism (LinearMap.pi fun i ↦ (φ i).comp (LinearMap.proj i)) := by
  have hk : ∀ i : ι, Finite (LinearMap.ker (φ i)) := fun i ↦ (hφ i).1
  have hc : ∀ i : ι, Finite (N i ⧸ LinearMap.range (φ i)) := fun i ↦ (hφ i).2
  let Φ := LinearMap.pi fun i ↦ (φ i).comp (LinearMap.proj i)
  refine ⟨Finite.of_injective (fun (x : LinearMap.ker Φ) (i : ι) ↦
      (⟨x.1 i, congrFun x.2 i⟩ : LinearMap.ker (φ i))) fun _ _ hxy ↦
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun hxy i)), ?_⟩
  classical
  refine Finite.of_surjective (fun q : (i : ι) → (N i ⧸ LinearMap.range (φ i)) ↦
    (Submodule.Quotient.mk fun i ↦ Classical.choose (Submodule.Quotient.mk_surjective _ (q i)) :
      ((i : ι) → N i) ⧸ LinearMap.range Φ)) fun z ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hmem : ∀ i : ι,
      Classical.choose (Submodule.Quotient.mk_surjective (LinearMap.range (φ i))
        (Submodule.Quotient.mk (v i))) - v i ∈ LinearMap.range (φ i) := fun i ↦
    (Submodule.Quotient.eq _).mp (Classical.choose_spec
      (Submodule.Quotient.mk_surjective (LinearMap.range (φ i)) (Submodule.Quotient.mk (v i))))
  exact ⟨fun i ↦ Submodule.Quotient.mk (v i), (Submodule.Quotient.eq _).mpr
    ⟨fun i ↦ Classical.choose (hmem i), funext fun i ↦ Classical.choose_spec (hmem i)⟩⟩

private theorem exists_scalar_quasiInv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (a b : R)
    (ha : ∀ x : LinearMap.ker φ, a • x = 0) (hb : ∀ q : N ⧸ LinearMap.range φ, b • q = 0) :
    ∃ θ : N →ₗ[R] M, (∀ x : M, θ (φ x) = (a * b) • x) ∧ (∀ y : N, φ (θ y) = (a * b) • y) := by
  classical
  have hmem : ∀ y : N, ∃ x : M, φ x = b • y := fun y ↦ by
    rw [← LinearMap.mem_range, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact hb (Submodule.Quotient.mk y)
  have hspec : ∀ (y : N) (x : M), φ x = b • y →
      a • Classical.choose (hmem y) = a • x := fun y x hx ↦ by
    have hker : Classical.choose (hmem y) - x ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, Classical.choose_spec (hmem y), hx, sub_self]
    have hval : a • (Classical.choose (hmem y) - x) = 0 := congrArg Subtype.val (ha ⟨_, hker⟩)
    rwa [smul_sub, sub_eq_zero] at hval
  refine ⟨{ toFun := fun y ↦ a • Classical.choose (hmem y)
            map_add' := fun y₁ y₂ ↦ by
              rw [hspec (y₁ + y₂) (Classical.choose (hmem y₁) + Classical.choose (hmem y₂))
                (by rw [map_add, Classical.choose_spec (hmem y₁), Classical.choose_spec (hmem y₂),
                  smul_add]), smul_add]
            map_smul' := fun r y ↦ by
              rw [hspec (r • y) (r • Classical.choose (hmem y))
                (by rw [map_smul, Classical.choose_spec (hmem y), smul_comm]), RingHom.id_apply,
                smul_comm] },
    fun x ↦ ?_, fun y ↦ ?_⟩
  · change a • Classical.choose (hmem (φ x)) = (a * b) • x
    rw [hspec (φ x) (b • x) (map_smul φ b x), ← mul_smul]
  · change φ (a • Classical.choose (hmem y)) = (a * b) • y
    rw [map_smul, Classical.choose_spec (hmem y), ← mul_smul]
private theorem exists_quasiInverses {p : ℕ} [Fact p.Prime] {M N : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N]
    {φ : M →ₗ[ℤ_[p]⟦X⟧] N} (hφ : IsPseudoIsomorphism φ) :
    (∃ (r : ℕ) (θ : N →ₗ[ℤ_[p]⟦X⟧] M),
      (∀ x : M, θ (φ x) = ((p : ℤ_[p]⟦X⟧) ^ r) • x) ∧
        (∀ y : N, φ (θ y) = ((p : ℤ_[p]⟦X⟧) ^ r) • y)) ∧
    (∃ (s : ℕ) (ψ : N →ₗ[ℤ_[p]⟦X⟧] M),
      (∀ x : M, ψ (φ x) = (PowerSeries.X ^ s : ℤ_[p]⟦X⟧) • x) ∧
        (∀ y : N, φ (ψ y) = (PowerSeries.X ^ s : ℤ_[p]⟦X⟧) • y)) := by
  have : Finite (LinearMap.ker φ) := hφ.1
  have : Finite (N ⧸ LinearMap.range φ) := hφ.2
  obtain ⟨r₁, hr₁⟩ := exists_p_pow_annihilator p (LinearMap.ker φ)
  obtain ⟨r₂, hr₂⟩ := exists_p_pow_annihilator p (N ⧸ LinearMap.range φ)
  obtain ⟨θ, h₁, h₂⟩ := exists_scalar_quasiInv φ ((p : ℤ_[p]⟦X⟧) ^ r₁) ((p : ℤ_[p]⟦X⟧) ^ r₂) hr₁ hr₂
  obtain ⟨ψ, k₁, k₂⟩ := exists_scalar_quasiInv φ
    (PowerSeries.X ^ Nat.card (LinearMap.ker φ)) (PowerSeries.X ^ Nat.card (N ⧸ LinearMap.range φ))
    (fun x ↦ X_pow_card_smul_eq_zero p x) (fun q ↦ X_pow_card_smul_eq_zero p q)
  exact ⟨⟨r₁ + r₂, θ, fun x ↦ by rw [pow_add, ← h₁ x], fun y ↦ by rw [pow_add, ← h₂ y]⟩,
    ⟨Nat.card (LinearMap.ker φ) + Nat.card (N ⧸ LinearMap.range φ), ψ,
      fun x ↦ by rw [pow_add, ← k₁ x], fun y ↦ by rw [pow_add, ← k₂ y]⟩⟩
private theorem padicValNat_mul_eq_add {p a b : ℕ} [hp : Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  have h_eq : p ^ (padicValNat p a + padicValNat p b) * (a.divMaxPow p * b.divMaxPow p) =
      a * b := by
    calc
      p ^ (padicValNat p a + padicValNat p b) * (a.divMaxPow p * b.divMaxPow p) =
          (a.divMaxPow p * p ^ padicValNat p a) * (b.divMaxPow p * p ^ padicValNat p b) := by
        rw [pow_add]
        ring
      _ = a * b := by rw [Nat.divMaxPow_mul_pow_padicValNat, Nat.divMaxPow_mul_pow_padicValNat]
  have hndvd : ¬ p ∣ a.divMaxPow p * b.divMaxPow p := fun hdvd ↦
    (hp.out.dvd_mul.mp hdvd).elim (Nat.not_dvd_divMaxPow hp.out.one_lt ha)
      (Nat.not_dvd_divMaxPow hp.out.one_lt hb)
  exact congrArg Prod.fst (Nat.maxPowDvdDiv_of_pow_mul_eq (Nat.mul_ne_zero ha hb) h_eq hndvd)

/-- Explicit finite-layer `p`-adic cardinality defect bound for any `ℤ_[p]⟦X⟧`-linear map. -/
theorem padicValNat_card_defect_le {p : ℕ} [Fact p.Prime] {A B : Type*}
    [AddCommGroup A] [Module ℤ_[p]⟦X⟧ A] [AddCommGroup B] [Module ℤ_[p]⟦X⟧ B]
    [Finite A] [Finite B] (f : A →ₗ[ℤ_[p]⟦X⟧] B)
    [Finite (LinearMap.ker f)] [Finite (B ⧸ LinearMap.range f)]
    (hA : Nat.card A ≠ 0) (hB : Nat.card B ≠ 0)
    (hK : Nat.card (LinearMap.ker f) ≠ 0) (hC : Nat.card (B ⧸ LinearMap.range f) ≠ 0) :
    |(padicValNat p (Nat.card A) : ℤ) - (padicValNat p (Nat.card B) : ℤ)| ≤
      (padicValNat p (Nat.card (LinearMap.ker f)) : ℤ) +
        (padicValNat p (Nat.card (B ⧸ LinearMap.range f)) : ℤ) := by
  have : Finite (LinearMap.range f) :=
    Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  cases nonempty_fintype A
  cases nonempty_fintype B
  cases nonempty_fintype (LinearMap.ker f)
  cases nonempty_fintype (B ⧸ LinearMap.range f)
  cases nonempty_fintype (LinearMap.range f)
  obtain ⟨eK⟩ := nonempty_quotProdEquiv (LinearMap.ker f)
  obtain ⟨eR⟩ := nonempty_quotProdEquiv (LinearMap.range f)
  have hA_eq : Nat.card A = Nat.card (LinearMap.range f) * Nat.card (LinearMap.ker f) := by
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_congr eK, Fintype.card_prod, Fintype.card_congr f.quotKerEquivRange.toEquiv]
  have hB_eq : Nat.card B = Nat.card (B ⧸ LinearMap.range f) * Nat.card (LinearMap.range f) := by
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_congr eR, Fintype.card_prod]
  have hv_eq : padicValNat p (Nat.card A) + padicValNat p (Nat.card (B ⧸ LinearMap.range f)) =
      padicValNat p (Nat.card B) + padicValNat p (Nat.card (LinearMap.ker f)) := by
    rw [← padicValNat_mul_eq_add hA hC, ← padicValNat_mul_eq_add hB hK, hA_eq, hB_eq]
    exact congrArg (padicValNat p) (by ring)
  rw [abs_le]
  exact ⟨by omega, by omega⟩
/-- Canonical `ℤ_[p]⟦X⟧`-linear inclusion of the maximal ideal `(p, X)` into `ℤ_[p]⟦X⟧`. -/
noncomputable def maxIdealIncl (p : ℕ) [Fact p.Prime] :
    Ideal.span {(p : ℤ_[p]⟦X⟧), PowerSeries.X} →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ :=
  Submodule.subtype (Ideal.span {(p : ℤ_[p]⟦X⟧), PowerSeries.X})
/-- Inclusion of the maximal ideal `(p, X) ↪ ℤ_[p]⟦X⟧` is a pseudo-isomorphism. -/
theorem isPseudoIsomorphism_maxIdealIncl (p : ℕ) [Fact p.Prime] :
    IsPseudoIsomorphism (maxIdealIncl p) := by
  refine ⟨?_, ?_⟩
  · dsimp [maxIdealIncl]
    rw [Submodule.ker_subtype]
    infer_instance
  · dsimp [maxIdealIncl]
    rw [Submodule.range_subtype]
    simpa using finite_quotient_p_pow_distinguished 1 (isDistinguishedAt_X_pow p 1)
/-- The cokernel of `(p, X) ↪ ℤ_[p]⟦X⟧` has exact cardinality `p`. -/
theorem natCard_coker_maxIdealIncl (p : ℕ) [Fact p.Prime]
    [Finite (ℤ_[p]⟦X⟧ ⧸ LinearMap.range (maxIdealIncl p))] :
    Nat.card (ℤ_[p]⟦X⟧ ⧸ LinearMap.range (maxIdealIncl p)) = p := by
  cases nonempty_fintype (ℤ_[p]⟦X⟧ ⧸ LinearMap.range (maxIdealIncl p))
  have hrng : LinearMap.range (maxIdealIncl p) =
      Ideal.span {(p : ℤ_[p]⟦X⟧) ^ 1, Polynomial.toPowerSeries (Polynomial.X : ℤ_[p][X])} := by
    dsimp [maxIdealIncl]
    simp [Submodule.range_subtype]
  have hX : (Polynomial.X : ℤ_[p][X]).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
    simpa using isDistinguishedAt_X_pow p 1
  have : Finite (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ 1,
      Polynomial.toPowerSeries (Polynomial.X : ℤ_[p][X])}) :=
    finite_quotient_p_pow_distinguished 1 hX
  cases nonempty_fintype (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ 1,
    Polynomial.toPowerSeries (Polynomial.X : ℤ_[p][X])})
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (Submodule.quotEquivOfEq _ _ hrng).toEquiv,
    ← Nat.card_eq_fintype_card, natCard_quotient_p_pow_distinguished 1 hX, Polynomial.natDegree_X,
    mul_one, pow_one]

private theorem not_finite_quotient_mem_maxIdeal (p : ℕ) [Fact p.Prime] {g : ℤ_[p]⟦X⟧}
    (hg_mem : g ∈ Ideal.span {(p : ℤ_[p]⟦X⟧), PowerSeries.X}) :
    ¬ Finite (ℤ_[p]⟦X⟧ ⧸ Ideal.span {g}) := by
  intro hfin
  let s := Nat.card (ℤ_[p]⟦X⟧ ⧸ Ideal.span {g})
  have hxs := X_pow_card_smul_eq_zero p (Submodule.Quotient.mk 1 : ℤ_[p]⟦X⟧ ⧸ Ideal.span {g})
  change (PowerSeries.X ^ s : ℤ_[p]⟦X⟧) • _ = 0 at hxs
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton] at hxs
  obtain ⟨b, hb⟩ := hxs
  have hres : g.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := fun hz ↦ by
    have hc := congrArg (fun f ↦ PowerSeries.coeff s (f.map (IsLocalRing.residue ℤ_[p]))) hb
    rw [map_mul, hz, zero_mul, map_pow, PowerSeries.map_X, PowerSeries.coeff_X_pow_self,
      map_zero] at hc
    exact one_ne_zero hc
  have hP := g.isDistinguishedAt_weierstrassDistinguished hres
  have hg_eq := g.eq_weierstrassDistinguished_mul_weierstrassUnit hres
  obtain ⟨r, hr⟩ := exists_p_pow_annihilator p (ℤ_[p]⟦X⟧ ⧸ Ideal.span {g})
  have hpr := hr (Submodule.Quotient.mk 1)
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton] at hpr
  obtain ⟨a, ha⟩ := hpr
  have hdvd1 : Polynomial.toPowerSeries (g.weierstrassDistinguished hres) ∣
      (p : ℤ_[p]⟦X⟧) ^ r * 1 := ⟨g.weierstrassUnit hres * a, by linear_combination ha + hg_eq * a⟩
  have hug : IsUnit g := hg_eq ▸ (isUnit_of_dvd_one
    (p_pow_torsionFree_quotient_distinguished hP r hdvd1)).mul (g.isUnit_weierstrassUnit hres)
  have h1 : (1 : ℤ_[p]⟦X⟧) ∈ Ideal.span {(p : ℤ_[p]⟦X⟧), PowerSeries.X} :=
    (Ideal.eq_top_of_isUnit_mem _ hg_mem hug).symm ▸ Submodule.mem_top
  obtain ⟨u₁, u₂, hu12⟩ := Ideal.mem_span_pair.mp h1
  have hc := congrArg PowerSeries.constantCoeff hu12
  rw [map_add, map_mul, map_natCast, map_mul, PowerSeries.constantCoeff_X, mul_zero,
    add_zero, map_one, mul_comm] at hc
  exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one _ hc)

/-- Non-symmetry sharpness over `ℤ_[3]⟦X⟧`: every linear map `ℤ_[3]⟦X⟧ → (3, X)` has infinite
cokernel. -/
theorem not_isPseudoIso_reverse_maxIdeal
    (ψ : ℤ_[3]⟦X⟧ →ₗ[ℤ_[3]⟦X⟧] Ideal.span {(3 : ℤ_[3]⟦X⟧), PowerSeries.X}) :
    ¬ Finite (Ideal.span {(3 : ℤ_[3]⟦X⟧), PowerSeries.X} ⧸ LinearMap.range ψ) ∧
      ¬ IsPseudoIsomorphism ψ := by
  have hnot_fin : ¬ Finite (Ideal.span {(3 : ℤ_[3]⟦X⟧), PowerSeries.X} ⧸ LinearMap.range ψ) := by
    intro hfin_cok
    let η := (maxIdealIncl 3).comp ψ
    let g : ℤ_[3]⟦X⟧ := η 1
    have hrng : LinearMap.range η = Ideal.span {g} := by
      ext f
      rw [LinearMap.mem_range, Ideal.mem_span_singleton]
      have hη : ∀ h : ℤ_[3]⟦X⟧, η h = g * h := fun h ↦ by
        calc
          η h = η (h • 1) := by rw [smul_eq_mul, mul_one]
          _ = g * h := by rw [map_smul, smul_eq_mul, mul_comm]
      exact ⟨fun ⟨h, hf⟩ ↦ ⟨h, hf.symm.trans (hη h)⟩, fun ⟨h, hf⟩ ↦ ⟨h, (hη h).trans hf.symm⟩⟩
    have hle : Ideal.span {g} ≤ Ideal.span {(3 : ℤ_[3]⟦X⟧), PowerSeries.X} :=
      Ideal.span_singleton_le_iff_mem _ |>.mpr (ψ 1).2
    let fac := Submodule.factor hle
    have : Finite (ℤ_[3]⟦X⟧ ⧸ Ideal.span {(3 : ℤ_[3]⟦X⟧), PowerSeries.X}) := by
      simpa [maxIdealIncl, Submodule.range_subtype] using (isPseudoIsomorphism_maxIdealIncl 3).2
    have hfin_ker : Finite (LinearMap.ker fac) := Finite.of_surjective
      (fun q : Ideal.span {(3 : ℤ_[3]⟦X⟧), PowerSeries.X} ⧸ LinearMap.range ψ ↦
        Quotient.liftOn q
          (fun m ↦ (⟨Ideal.Quotient.mk (Ideal.span {g}) m.1,
            Ideal.Quotient.eq_zero_iff_mem.mpr m.2⟩ : LinearMap.ker fac))
          fun a b hab ↦ by
            obtain ⟨f, hf⟩ := (Submodule.quotientRel_def _).mp hab
            exact Subtype.ext (Ideal.Quotient.eq.mpr (hrng ▸ ⟨f, congrArg Subtype.val hf⟩)))
      fun ⟨q, hq⟩ ↦ by
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨Submodule.Quotient.mk ⟨f, Ideal.Quotient.eq_zero_iff_mem.mp hq⟩, rfl⟩
    exact not_finite_quotient_mem_maxIdeal 3 (ψ 1).2 (finite_of_submodule_quot (LinearMap.ker fac)
      hfin_ker (Finite.of_equiv _
        (LinearMap.quotKerEquivOfSurjective fac (Submodule.factor_surjective hle)).symm.toEquiv))
  exact ⟨hnot_fin, fun h ↦ hnot_fin h.2⟩

/-- Reverse pseudo-isomorphism fails on
`(ℤ_[3]⟦X⟧ × (ℤ_[3]⟦X⟧ ⧸ (3))) → ((3, X) × (ℤ_[3]⟦X⟧ ⧸ (3)))`. -/
theorem not_isPseudoIso_reverse_mixed
    (ψ : (ℤ_[3]⟦X⟧ × (ℤ_[3]⟦X⟧ ⧸ Ideal.span {(3 : ℤ_[3]⟦X⟧)})) →ₗ[ℤ_[3]⟦X⟧]
      (Ideal.span {(3 : ℤ_[3]⟦X⟧), PowerSeries.X} × (ℤ_[3]⟦X⟧ ⧸ Ideal.span {(3 : ℤ_[3]⟦X⟧)}))) :
    ¬ IsPseudoIsomorphism ψ := by
  intro hψ
  have hcok := hψ.2
  have hzero_tors : ∀ t : ℤ_[3]⟦X⟧ ⧸ Ideal.span {(3 : ℤ_[3]⟦X⟧)}, (ψ (0, t)).1 = 0 := fun t ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    have ht3 : (3 : ℤ_[3]⟦X⟧) • (Submodule.Quotient.mk f :
        ℤ_[3]⟦X⟧ ⧸ Ideal.span {(3 : ℤ_[3]⟦X⟧)}) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    have hsm : (3 : ℤ_[3]⟦X⟧) • ψ (0, Submodule.Quotient.mk f) = 0 := by
      rw [← map_smul, Prod.smul_mk, smul_zero, ht3]
      exact map_zero ψ
    have hfst : (3 : ℤ_[3]⟦X⟧) ^ 1 * ((ψ (0, Submodule.Quotient.mk f)).1 : ℤ_[3]⟦X⟧) =
        (3 : ℤ_[3]⟦X⟧) ^ 1 * 0 := by
      rw [pow_one, mul_zero]
      exact congrArg (fun z ↦ (z.1 : ℤ_[3]⟦X⟧)) hsm
    exact Subtype.ext (p_pow_cancel_powerSeries 1 hfst)
  let ψ₁ := (LinearMap.fst _ _ _).comp (ψ.comp (LinearMap.inl _ _ _))
  refine (not_isPseudoIso_reverse_maxIdeal ψ₁).1 (Finite.of_surjective
    (fun q : (Ideal.span {(3 : ℤ_[3]⟦X⟧), PowerSeries.X} ×
        (ℤ_[3]⟦X⟧ ⧸ Ideal.span {(3 : ℤ_[3]⟦X⟧)})) ⧸ LinearMap.range ψ ↦
      Quotient.liftOn q (fun mt ↦ (Submodule.Quotient.mk mt.1 : _ ⧸ LinearMap.range ψ₁))
        fun a b hab ↦ by
          obtain ⟨⟨f, t⟩, hft⟩ := (Submodule.quotientRel_def _).mp hab
          refine (Submodule.Quotient.eq _).mpr ⟨f, ?_⟩
          have hdecomp : (f, t) = (f, 0) + (0, t) := Prod.ext (add_zero f).symm (zero_add t).symm
          calc
            ψ₁ f = (ψ (f, 0)).1 + 0 := (add_zero _).symm
            _ = (ψ (f, t)).1 := by rw [← hzero_tors t, ← Prod.fst_add, ← map_add, ← hdecomp]
            _ = a.1 - b.1 := congrArg Prod.fst hft)
    fun q ↦ ?_)
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨Submodule.Quotient.mk (m, 0), rfl⟩

/-- Disjoint height-one support sharpness: every `ℤ_[3]⟦X⟧`-linear map from `ℤ_[3]⟦X⟧ ⧸ (X)` to
`ℤ_[3]⟦X⟧ ⧸ (X + 3)` is identically zero and has infinite cokernel. -/
theorem infinite_coker_disjoint_support
    (ψ : (ℤ_[3]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[3]⟦X⟧)}) →ₗ[ℤ_[3]⟦X⟧]
      (ℤ_[3]⟦X⟧ ⧸ Ideal.span {PowerSeries.X + (3 : ℤ_[3]⟦X⟧)})) :
    ψ = 0 ∧
      ¬ Finite ((ℤ_[3]⟦X⟧ ⧸ Ideal.span {PowerSeries.X + (3 : ℤ_[3]⟦X⟧)}) ⧸ LinearMap.range ψ) ∧
      ¬ IsPseudoIsomorphism ψ := by
  let P₃ : ℤ_[3][X] := Polynomial.X ^ 1 + Polynomial.C ((3 : ℕ) : ℤ_[3])
  have hP := (isDistinguished_X_pow_add_p 3 (le_refl 1)).1
  have hcoe : Polynomial.toPowerSeries P₃ = PowerSeries.X + (3 : ℤ_[3]⟦X⟧) := by
    change ((Polynomial.X ^ 1 + Polynomial.C ((3 : ℕ) : ℤ_[3]) : ℤ_[3][X]) : ℤ_[3]⟦X⟧) = _
    rw [pow_one, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, map_natCast]
    rfl
  have h1_zero : ψ (Submodule.Quotient.mk 1) = 0 := by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (ψ (Submodule.Quotient.mk 1))
    have hX_zero : (PowerSeries.X : ℤ_[3]⟦X⟧) •
        (Submodule.Quotient.mk 1 : ℤ_[3]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[3]⟦X⟧)}) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[3]⟦X⟧)}) (PowerSeries.X * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hX_ψ : (PowerSeries.X : ℤ_[3]⟦X⟧) • ψ (Submodule.Quotient.mk 1) = 0 := by
      rw [← map_smul, hX_zero, map_zero]
    have hX3_ψ : (PowerSeries.X + (3 : ℤ_[3]⟦X⟧)) • ψ (Submodule.Quotient.mk 1) = 0 := by
      rw [← hy]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    have h3_ps : (((3 : ℕ) : ℤ_[3]⟦X⟧) ^ 1) • ψ (Submodule.Quotient.mk 1) = 0 := by
      rw [pow_one, Nat.cast_ofNat]
      have hadd := add_smul (PowerSeries.X : ℤ_[3]⟦X⟧) (3 : ℤ_[3]⟦X⟧) (ψ (Submodule.Quotient.mk 1))
      rwa [hX3_ψ, hX_ψ, zero_add, eq_comm] at hadd
    rw [← hy, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero, ← hcoe,
      Ideal.mem_span_singleton] at h3_ps
    rw [← hy, Submodule.Quotient.mk_eq_zero, ← hcoe, Ideal.mem_span_singleton]
    exact p_pow_torsionFree_quotient_distinguished hP 1 h3_ps
  have hψ0 : ψ = 0 := LinearMap.ext fun q ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hq1 : (Submodule.Quotient.mk f : ℤ_[3]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[3]⟦X⟧)}) =
        f • Submodule.Quotient.mk 1 := by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hq1, map_smul, h1_zero, smul_zero, LinearMap.zero_apply]
  have hnot_fin : ¬ Finite
      ((ℤ_[3]⟦X⟧ ⧸ Ideal.span {PowerSeries.X + (3 : ℤ_[3]⟦X⟧)}) ⧸ LinearMap.range ψ) := by
    intro hfin
    have hrng0 : LinearMap.range ψ = ⊥ := by rw [hψ0, LinearMap.range_zero]
    refine not_finite_quotient_mem_maxIdeal 3 (Ideal.mem_span_pair.mpr ⟨1, 1, by ring⟩)
      (Finite.of_injective (Submodule.mkQ (LinearMap.range ψ)) fun a b hab ↦ ?_)
    rwa [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hrng0,
      Submodule.mem_bot, sub_eq_zero] at hab
  exact ⟨hψ0, hnot_fin, fun h ↦ hnot_fin h.2⟩

/-! ### Part 3: Elementary Torsion Modules, Invariants, and Structure Homomorphism -/
/-- Admissibility predicate for elementary torsion block parameters `(m, P, e)` when `3 ≤ p`. -/
def IsElementaryAdmissible (p : ℕ) [Fact p.Prime] {s t : ℕ}
    (m : Fin s → ℕ) (P : Fin t → ℤ_[p][X]) (e : Fin t → ℕ) : Prop :=
  3 ≤ p ∧ (∀ a : Fin s, 1 ≤ m a) ∧ (∀ b : Fin t, 1 ≤ e b * (P b).natDegree) ∧
    (∀ b : Fin t, (P b).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
/-- Additive Iwasawa `μ`-invariant `∑ a, m a` of a `p`-primary exponent tuple. -/
def muInvariant {s : ℕ} (m : Fin s → ℕ) : ℕ := ∑ a : Fin s, m a
/-- Additive Iwasawa `λ`-invariant `∑ b, e b * (P b).natDegree` of a polynomial-primary tuple. -/
noncomputable def lambdaInvariant {p : ℕ} [Fact p.Prime] {t : ℕ}
    (P : Fin t → ℤ_[p][X]) (e : Fin t → ℕ) : ℕ := ∑ b : Fin t, e b * (P b).natDegree
/-- Characteristic polynomial `∏ b, (P b) ^ (e b)` of distinguished polynomial blocks. -/
noncomputable def characteristicPoly {p : ℕ} [Fact p.Prime] {t : ℕ}
    (P : Fin t → ℤ_[p][X]) (e : Fin t → ℕ) : ℤ_[p][X] := ∏ b : Fin t, P b ^ e b
/-- Additivity of `muInvariant` under direct-sum block concatenation `Fin.append`. -/
@[scoped simp]
theorem muInvariant_append {s₁ s₂ : ℕ} (m₁ : Fin s₁ → ℕ) (m₂ : Fin s₂ → ℕ) :
    muInvariant (Fin.append m₁ m₂) = muInvariant m₁ + muInvariant m₂ := by
  simp [muInvariant, Fin.sum_univ_add]
/-- Additivity of `lambdaInvariant` under direct-sum block concatenation `Fin.append`. -/
@[scoped simp]
theorem lambdaInvariant_append {p : ℕ} [Fact p.Prime] {t₁ t₂ : ℕ}
    (P₁ : Fin t₁ → ℤ_[p][X]) (e₁ : Fin t₁ → ℕ) (P₂ : Fin t₂ → ℤ_[p][X]) (e₂ : Fin t₂ → ℕ) :
    lambdaInvariant (Fin.append P₁ P₂) (Fin.append e₁ e₂) =
      lambdaInvariant P₁ e₁ + lambdaInvariant P₂ e₂ := by
  simp [lambdaInvariant, Fin.sum_univ_add]
private theorem isDistinguishedAt_pow {p : ℕ} [Fact p.Prime] {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (k : ℕ) :
    (P ^ k).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact isDistinguishedAt_X_pow p 0
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hP
/-- When every `P b` is distinguished, `characteristicPoly P e` is distinguished of degree
`lambdaInvariant P e`. -/
theorem isDistinguished_characteristicPoly {p : ℕ} [Fact p.Prime] {t : ℕ}
    (P : Fin t → ℤ_[p][X]) (e : Fin t → ℕ)
    (hP : ∀ b : Fin t, (P b).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    (characteristicPoly P e).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      (characteristicPoly P e).natDegree = lambdaInvariant P e := by
  refine ⟨Finset.prod_induction (fun b ↦ P b ^ e b)
    (fun f ↦ f.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (fun _ _ hf hg ↦ hf.mul hg) (isDistinguishedAt_X_pow p 0)
    (fun b _ ↦ isDistinguishedAt_pow (hP b) (e b)), ?_⟩
  dsimp [characteristicPoly, lambdaInvariant]
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun b _ ↦ ((hP b).monic).pow (e b))]
  exact Finset.sum_congr rfl fun b _ ↦ ((hP b).monic).natDegree_pow (e b)
/-- Block concatenation via `Fin.append` preserves `IsElementaryAdmissible`. -/
theorem isAdmissible_append {p : ℕ} [Fact p.Prime] {s₁ t₁ s₂ t₂ : ℕ}
    {m₁ : Fin s₁ → ℕ} {P₁ : Fin t₁ → ℤ_[p][X]} {e₁ : Fin t₁ → ℕ}
    {m₂ : Fin s₂ → ℕ} {P₂ : Fin t₂ → ℤ_[p][X]} {e₂ : Fin t₂ → ℕ}
    (h₁ : IsElementaryAdmissible p m₁ P₁ e₁) (h₂ : IsElementaryAdmissible p m₂ P₂ e₂) :
    IsElementaryAdmissible p (Fin.append m₁ m₂) (Fin.append P₁ P₂) (Fin.append e₁ e₂) :=
  ⟨h₁.1,
    fun a ↦ Fin.addCases (fun i ↦ by simpa using h₁.2.1 i) (fun j ↦ by simpa using h₂.2.1 j) a,
    fun b ↦ Fin.addCases (fun i ↦ by simpa using h₁.2.2.1 i) (fun j ↦ by simpa using h₂.2.2.1 j) b,
    fun b ↦ Fin.addCases (fun i ↦ by simpa using h₁.2.2.2 i) (fun j ↦ by simpa using h₂.2.2.2 j) b⟩
/-- Canonical cyclic Weierstrass structure homomorphism on `ℤ_[p]⟦X⟧ ⧸ (g)`. -/
noncomputable def cyclicStructureHom {p : ℕ} [Fact p.Prime] (g : ℤ_[p]⟦X⟧) :
    (ℤ_[p]⟦X⟧ ⧸ Ideal.span {g}) →ₗ[ℤ_[p]⟦X⟧]
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ seriesMuOrder p g}) ×
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries (seriesDistinguished p g)}) :=
  LinearMap.prod
    (Submodule.factor (by
      by_cases hg : g = 0
      · subst hg
        simp [Ideal.span_singleton_one]
      · obtain ⟨_, _, heq⟩ := isIwasawaFactorization_series p hg
        exact Ideal.span_singleton_le_span_singleton.mpr
          ⟨Polynomial.toPowerSeries (seriesDistinguished p g) * seriesUnit p g, by
            linear_combination heq⟩))
    (Submodule.factor (by
      by_cases hg : g = 0
      · subst hg
        simp [seriesDistinguished, Ideal.span_singleton_one]
      · obtain ⟨_, _, heq⟩ := isIwasawaFactorization_series p hg
        exact Ideal.span_singleton_le_span_singleton.mpr
          ⟨(p : ℤ_[p]⟦X⟧) ^ seriesMuOrder p g * seriesUnit p g, by linear_combination heq⟩))

private theorem nonempty_cokerDiagEquiv {R : Type*} [CommRing R] {I J K : Ideal R}
    (hIK : K ≤ I) (hJK : K ≤ J) :
    Nonempty ((((R ⧸ I) × (R ⧸ J)) ⧸ LinearMap.range
      (LinearMap.prod (Submodule.factor hIK) (Submodule.factor hJK))) ≃ₗ[R] (R ⧸ (I ⊔ J))) := by
  let D := LinearMap.prod (Submodule.factor hIK) (Submodule.factor hJK)
  let diffHom : ((R ⧸ I) × (R ⧸ J)) →ₗ[R] (R ⧸ (I ⊔ J)) :=
    (Submodule.factor (le_sup_left : I ≤ I ⊔ J)).coprod
      (-Submodule.factor (le_sup_right : J ≤ I ⊔ J))
  have hsurj : Function.Surjective diffHom := fun q ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨(Submodule.Quotient.mk r, 0), by simp [diffHom]⟩
  have hker : LinearMap.ker diffHom = LinearMap.range D := by
    ext ⟨x₁, x₂⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I x₁
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective J x₂
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (I ⊔ J) a + -(Ideal.Quotient.mk (I ⊔ J) b) = 0 ↔ _
    rw [← sub_eq_add_neg, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
    refine ⟨fun ⟨i, hi, j, hj, hij⟩ ↦ ⟨Submodule.Quotient.mk (a - i), Prod.ext
        ((Submodule.Quotient.eq I).mpr (by simpa using neg_mem hi))
        ((Submodule.Quotient.eq J).mpr (by
          change a - i - b ∈ J
          rwa [show a - i - b = j by linear_combination -hij]))⟩,
      fun ⟨q, hq⟩ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K q
    exact ⟨-(r - a), neg_mem ((Submodule.Quotient.eq I).mp (congrArg Prod.fst hq)),
      r - b, (Submodule.Quotient.eq J).mp (congrArg Prod.snd hq), by ring⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (diffHom.quotKerEquivOfSurjective hsurj)⟩

/-- For every nonzero `g : ℤ_[p]⟦X⟧`, `cyclicStructureHom g` is injective and a
pseudo-isomorphism. -/
theorem isPseudoIso_cyclicStructureHom {p : ℕ} [Fact p.Prime] {g : ℤ_[p]⟦X⟧} (hg : g ≠ 0) :
    LinearMap.ker (cyclicStructureHom g) = ⊥ ∧ IsPseudoIsomorphism (cyclicStructureHom g) := by
  obtain ⟨hP, hu, heq⟩ := isIwasawaFactorization_series p hg
  let μ := seriesMuOrder p g
  let P := seriesDistinguished p g
  have hspan : Ideal.span {g} = Ideal.span {(p : ℤ_[p]⟦X⟧) ^ μ * Polynomial.toPowerSeries P} := by
    rw [heq, Ideal.span_singleton_mul_right_unit hu]
  have hker : LinearMap.ker (cyclicStructureHom g) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hq))
    obtain ⟨z, rfl⟩ := p_pow_torsionFree_quotient_distinguished hP μ
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hq)))
    change Ideal.Quotient.mk (Ideal.span {g}) _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hspan, Ideal.mem_span_singleton]
    exact ⟨z, (mul_assoc _ _ _).symm⟩
  have hIK : Ideal.span {g} ≤ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ μ} :=
    hspan ▸ Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right _ _)
  have hJK : Ideal.span {g} ≤ Ideal.span {Polynomial.toPowerSeries P} :=
    hspan ▸ Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left _ _)
  have hsup : Ideal.span {(p : ℤ_[p]⟦X⟧) ^ μ} ⊔ Ideal.span {Polynomial.toPowerSeries P} =
      Ideal.span {(p : ℤ_[p]⟦X⟧) ^ μ, Polynomial.toPowerSeries P} := by
    rw [← Ideal.span_union, Set.singleton_union]
  have hcok : Finite (((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ μ}) ×
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries P})) ⧸
        LinearMap.range (cyclicStructureHom g)) := by
    change Finite (_ ⧸ LinearMap.range (LinearMap.prod (Submodule.factor hIK)
      (Submodule.factor hJK)))
    have : Finite (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ μ, Polynomial.toPowerSeries P}) :=
      finite_quotient_p_pow_distinguished μ hP
    obtain ⟨eD⟩ := nonempty_cokerDiagEquiv hIK hJK
    exact Finite.of_equiv _ (eD.trans (Submodule.quotEquivOfEq _ _ hsup)).symm.toEquiv
  refine ⟨hker, ?_, hcok⟩
  rw [hker]
  infer_instance

private theorem sum_pos_subtype {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (e : Fin (Fintype.card { i : ι // 1 ≤ w i }) ≃ { i : ι // 1 ≤ w i }) :
    (∑ a : Fin (Fintype.card { i : ι // 1 ≤ w i }), w (e a).1) = ∑ i : ι, w i := by
  classical
  rw [Equiv.sum_comp e fun x : { i : ι // 1 ≤ w i } ↦ w x.1]
  have hmap := Finset.sum_map Finset.univ (Function.Embedding.subtype fun i : ι ↦ 1 ≤ w i) w
  dsimp only [Function.Embedding.coe_subtype] at hmap
  rw [← hmap]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coe_subtype, true_and,
    Subtype.exists, exists_prop, exists_eq_right] at hi
  omega

/-- Height-one direct-sum elementary structure homomorphism theorem over `ℤ_[p]⟦X⟧` (`3 ≤ p`). -/
theorem directSum_elementary_structure {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {ι : Type*} [Fintype ι] {g : ι → ℤ_[p]⟦X⟧} (hg : ∀ i : ι, g i ≠ 0) :
    ∃ (s t : ℕ) (m : Fin s → ℕ) (P : Fin t → ℤ_[p][X]) (e : Fin t → ℕ)
      (ψ : ((i : ι) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {g i})) →ₗ[ℤ_[p]⟦X⟧]
        (((a : Fin s) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((p : ℤ_[p]⟦X⟧) ^ m a)})) ×
          ((b : Fin t) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P b)) ^ e b})))),
      IsElementaryAdmissible p m P e ∧ IsPseudoIsomorphism ψ ∧
        muInvariant m = ∑ i : ι, seriesMuOrder p (g i) ∧
        lambdaInvariant P e = ∑ i : ι, (seriesDistinguished p (g i)).natDegree := by
  classical
  let S_mu := { i : ι // 1 ≤ seriesMuOrder p (g i) }
  let S_lam := { i : ι // 1 ≤ (seriesDistinguished p (g i)).natDegree }
  let e_mu := (Fintype.equivFin S_mu).symm
  let e_lam := (Fintype.equivFin S_lam).symm
  let m : Fin (Fintype.card S_mu) → ℕ := fun a ↦ seriesMuOrder p (g (e_mu a).1)
  let P : Fin (Fintype.card S_lam) → ℤ_[p][X] := fun b ↦ seriesDistinguished p (g (e_lam b).1)
  let e : Fin (Fintype.card S_lam) → ℕ := fun _ ↦ 1
  have hadm : IsElementaryAdmissible p m P e :=
    ⟨hp3, fun a ↦ (e_mu a).2, fun b ↦ by simpa [P, e] using (e_lam b).2,
      fun b ↦ (isIwasawaFactorization_series p (hg (e_lam b).1)).1⟩
  let castPow : (b : Fin (Fintype.card S_lam)) →
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries (seriesDistinguished p (g (e_lam b).1))})
      ≃ₗ[ℤ_[p]⟦X⟧] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries (P b) ^ e b}) :=
    fun b ↦ Submodule.quotEquivOfEq _ _ (by simp [P, e])
  let toElem :
      ((i : ι) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ seriesMuOrder p (g i)}) ×
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {Polynomial.toPowerSeries (seriesDistinguished p (g i))}))
      →ₗ[ℤ_[p]⟦X⟧]
      (((a : Fin (Fintype.card S_mu)) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m a})) ×
        ((b : Fin (Fintype.card S_lam)) →
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P b)) ^ e b}))) :=
    { toFun := fun w ↦ (fun a ↦ (w (e_mu a).1).1, fun b ↦ castPow b (w (e_lam b).1).2)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun b ↦ (castPow b).map_add _ _)
      map_smul' := fun r _ ↦ Prod.ext rfl (funext fun b ↦ (castPow b).map_smul r _) }
  have hinj_elem : Function.Injective toElem := fun w₁ w₂ hw ↦ by
    have hmu_eq : ∀ s : S_mu, (w₁ s.1).1 = (w₂ s.1).1 := fun s ↦ by
      obtain ⟨a, rfl⟩ := e_mu.surjective s
      exact congrFun (congrArg Prod.fst hw) a
    have hlam_eq : ∀ s : S_lam, (w₁ s.1).2 = (w₂ s.1).2 := fun s ↦ by
      obtain ⟨b, rfl⟩ := e_lam.surjective s
      exact (castPow b).injective (congrFun (congrArg Prod.snd hw) b)
    refine funext fun i ↦ Prod.ext ?_ ?_
    · by_cases hi : 1 ≤ seriesMuOrder p (g i)
      · exact hmu_eq ⟨i, hi⟩
      · have htop : Ideal.span {(p : ℤ_[p]⟦X⟧) ^ seriesMuOrder p (g i)} = ⊤ := by
          rw [show seriesMuOrder p (g i) = 0 by omega, pow_zero, Ideal.span_singleton_one]
        have := (Submodule.quotEquivOfEq _ _ htop).toEquiv.subsingleton
        exact Subsingleton.elim _ _
    · by_cases hd : 1 ≤ (seriesDistinguished p (g i)).natDegree
      · exact hlam_eq ⟨i, hd⟩
      · have hP1 := Polynomial.eq_one_of_monic_natDegree_zero
          (isIwasawaFactorization_series p (hg i)).1.monic (by omega)
        have htop : Ideal.span {Polynomial.toPowerSeries (seriesDistinguished p (g i))} = ⊤ := by
          rw [hP1, Polynomial.coe_one, Ideal.span_singleton_one]
        have := (Submodule.quotEquivOfEq _ _ htop).toEquiv.subsingleton
        exact Subsingleton.elim _ _
  have hsurj_elem : Function.Surjective toElem := fun uv ↦ by
    let fa := fun a ↦ Classical.choose (Submodule.Quotient.mk_surjective _ (uv.1 a))
    let fb := fun b ↦
      Classical.choose (Submodule.Quotient.mk_surjective _ ((castPow b).symm (uv.2 b)))
    refine ⟨fun i ↦
      ((if hi : 1 ≤ seriesMuOrder p (g i) then Submodule.Quotient.mk (fa (e_mu.symm ⟨i, hi⟩))
        else 0),
       (if hd : 1 ≤ (seriesDistinguished p (g i)).natDegree then
          Submodule.Quotient.mk (fb (e_lam.symm ⟨i, hd⟩)) else 0)),
      Prod.ext (funext fun a ↦ ?_) (funext fun b ↦ ?_)⟩
    · change (if hi : 1 ≤ seriesMuOrder p (g (e_mu a).1) then
          Submodule.Quotient.mk (fa (e_mu.symm ⟨(e_mu a).1, hi⟩)) else 0) = uv.1 a
      rw [dite_eq_left (e_mu a).2, e_mu.symm_apply_apply]
      exact Classical.choose_spec (Submodule.Quotient.mk_surjective _ (uv.1 a))
    · change castPow b (if hd : 1 ≤ (seriesDistinguished p (g (e_lam b).1)).natDegree then
          Submodule.Quotient.mk (fb (e_lam.symm ⟨(e_lam b).1, hd⟩)) else 0) = uv.2 b
      rw [dite_eq_left (e_lam b).2, e_lam.symm_apply_apply,
        Classical.choose_spec (Submodule.Quotient.mk_surjective _ ((castPow b).symm (uv.2 b))),
        LinearEquiv.apply_symm_apply]
  let trimEquiv := LinearEquiv.ofBijective toElem ⟨hinj_elem, hsurj_elem⟩
  let piCyclic := LinearMap.pi fun i : ι ↦ (cyclicStructureHom (g i)).comp (LinearMap.proj i)
  refine ⟨_, _, m, P, e, trimEquiv.toLinearMap.comp piCyclic, hadm,
    isPseudoIsomorphism_comp
      (isPseudoIsomorphism_piMap fun i ↦ (isPseudoIso_cyclicStructureHom (hg i)).2)
      (isPseudoIsomorphism_linearEquiv trimEquiv),
    sum_pos_subtype (fun i ↦ seriesMuOrder p (g i)) e_mu, ?_⟩
  dsimp [lambdaInvariant, P, e]
  simp only [one_mul]
  exact sum_pos_subtype (fun i ↦ (seriesDistinguished p (g i)).natDegree) e_lam

/-- **Height-One Elementary Structure Homomorphism Theorem** (Washington, GTM 83, Theorem 13.12):
for `3 ≤ p` and any `ℤ_[p]⟦X⟧`-module `M` admitting a height-one pseudo-isomorphism into
`⊕_i ℤ_[p]⟦X⟧ ⧸ (g_i)` (`g_i ≠ 0`), there exist admissible elementary parameters `(m, P, e)` and a
`ℤ_[p]⟦X⟧`-linear pseudo-isomorphism into the elementary module. -/
theorem torsion_elementary_structure {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    {ι : Type*} [Finite ι] {g : ι → ℤ_[p]⟦X⟧} (hg : ∀ i : ι, g i ≠ 0)
    {φ : M →ₗ[ℤ_[p]⟦X⟧] ((i : ι) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {g i}))}
    (hφ : IsPseudoIsomorphism φ) :
    ∃ (s t : ℕ) (m : Fin s → ℕ) (P : Fin t → ℤ_[p][X]) (e : Fin t → ℕ)
      (θ : M →ₗ[ℤ_[p]⟦X⟧]
        (((a : Fin s) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((p : ℤ_[p]⟦X⟧) ^ m a)})) ×
          ((b : Fin t) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P b)) ^ e b})))),
      IsElementaryAdmissible p m P e ∧ IsPseudoIsomorphism θ := by
  cases nonempty_fintype ι
  obtain ⟨s, t, m, P, e, ψ, hadm, hpisoψ, -, -⟩ := directSum_elementary_structure hp3 hg
  exact ⟨s, t, m, P, e, ψ.comp φ, hadm, isPseudoIsomorphism_comp hφ hpisoψ⟩

private theorem le_of_linear_growth {a b c d : ℕ} (h : ∀ n : ℕ, n * a ≤ (n + c) * b + d) :
    a ≤ b := by
  by_contra hgt
  have h1 : b + 1 ≤ a := by omega
  let n := c * b + d + 1
  have hle := le_trans (Nat.mul_le_mul_left n h1) (h n)
  have heq : n * (b + 1) = (n + c) * b + d + 1 := by
    dsimp [n]
    ring
  omega
private theorem card_le_of_ker_le {R X D T : Type*} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup D] [Module R D] [AddCommGroup T] [Module R T] [Finite D] [Finite T]
    (π : X →ₗ[R] D) (hπ : Function.Surjective π) (Φ : X →ₗ[R] T)
    (hker : ∀ x : X, Φ x = 0 → π x = 0) : Nat.card D ≤ Nat.card T := by
  classical
  cases nonempty_fintype D
  cases nonempty_fintype T
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective (fun d : D ↦ Φ (Classical.choose (hπ d))) fun d₁ d₂ hd ↦ by
    have h0 : π (Classical.choose (hπ d₁) - Classical.choose (hπ d₂)) = 0 :=
      hker _ (by
        rw [map_sub, sub_eq_zero]
        exact hd)
    rwa [map_sub, sub_eq_zero, Classical.choose_spec (hπ d₁), Classical.choose_spec (hπ d₂)] at h0
private theorem span_le_pair_left {R : Type*} [CommRing R] (a b : R) :
    Ideal.span {a} ≤ Ideal.span {a, b} :=
  Ideal.span_singleton_le_iff_mem _ |>.mpr (Ideal.subset_span (Set.mem_insert _ _))
private theorem span_pow_le_pair_right {p : ℕ} [Fact p.Prime] (a : ℤ_[p]⟦X⟧) (P : ℤ_[p][X])
    (e : ℕ) :
    Ideal.span {(Polynomial.toPowerSeries P) ^ e} ≤
      Ideal.span {a, Polynomial.toPowerSeries (P ^ e)} := by
  rw [← Polynomial.coe_pow, Ideal.span_singleton_le_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
private theorem exists_smul_of_factor_zero {R : Type*} [CommRing R] {I : Ideal R} {a b c : R}
    (hbc : b = c) (hI : I = Ideal.span {a, c}) (hle : Ideal.span {b} ≤ I)
    (q : R ⧸ Ideal.span {b}) (hz : Submodule.factor hle q = 0) :
    ∃ u : R ⧸ Ideal.span {b}, q = a • u := by
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hmem : h ∈ Ideal.span {a, c} := hI ▸ Ideal.Quotient.eq_zero_iff_mem.mp hz
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hmem
  change u * a + v * c = h at huv
  refine ⟨Submodule.Quotient.mk u, ?_⟩
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.eq, Ideal.mem_span_singleton,
    hbc]
  exact ⟨v, by linear_combination -huv⟩
private theorem kill_p_pow_block {p s : ℕ} [Fact p.Prime] (m : Fin s → ℕ) {K : ℕ}
    (hK : muInvariant m ≤ K)
    (v : (a : Fin s) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((p : ℤ_[p]⟦X⟧) ^ m a)})) :
    ((p : ℤ_[p]⟦X⟧) ^ K) • v = 0 := funext fun a ↦ by
  obtain ⟨h, hh⟩ := Submodule.Quotient.mk_surjective _ (v a)
  rw [Pi.smul_apply, Pi.zero_apply, ← hh, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  have hle : m a ≤ K := le_trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)) hK
  exact (pow_dvd_pow _ hle).trans (dvd_mul_right _ _)
private theorem natCard_pi_quot_distinguished {p k : ℕ} [Fact p.Prime]
    (m : Fin k → ℕ) (Q : Fin k → ℤ_[p][X])
    (hQ : ∀ i : Fin k, (Q i).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    [∀ i : Fin k, Finite (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m i,
      Polynomial.toPowerSeries (Q i)})] :
    Nat.card ((i : Fin k) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m i,
      Polynomial.toPowerSeries (Q i)})) = p ^ ∑ i : Fin k, m i * (Q i).natDegree := by
  rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ natCard_quotient_p_pow_distinguished (m i) (hQ i)
private theorem lambdaInvariant_le_of_sandwich {p : ℕ} [hp : Fact p.Prime] {t₁ t₂ : ℕ}
    {P₁ : Fin t₁ → ℤ_[p][X]} {e₁ : Fin t₁ → ℕ} {P₂ : Fin t₂ → ℤ_[p][X]} {e₂ : Fin t₂ → ℕ}
    (hP₁ : ∀ b : Fin t₁, (P₁ b).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hP₂ : ∀ b : Fin t₂, (P₂ b).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (fB : ((b : Fin t₁) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P₁ b)) ^ e₁ b}))
      →ₗ[ℤ_[p]⟦X⟧]
      ((b : Fin t₂) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P₂ b)) ^ e₂ b})))
    (gB : ((b : Fin t₂) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P₂ b)) ^ e₂ b}))
      →ₗ[ℤ_[p]⟦X⟧]
      ((b : Fin t₁) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P₁ b)) ^ e₁ b})))
    (L : ℕ) (hgf : ∀ x, gB (fB x) = ((p : ℤ_[p]⟦X⟧) ^ L) • x) :
    lambdaInvariant P₁ e₁ ≤ lambdaInvariant P₂ e₂ := by
  have hQ₁ := fun b : Fin t₁ ↦ isDistinguishedAt_pow (hP₁ b) (e₁ b)
  have hQ₂ := fun b : Fin t₂ ↦ isDistinguishedAt_pow (hP₂ b) (e₂ b)
  refine le_of_linear_growth (c := L) (d := 0) fun M ↦ ?_
  rw [add_zero]
  let N := M + L
  have := fun b : Fin t₁ ↦ finite_quotient_p_pow_distinguished M (hQ₁ b)
  have := fun b : Fin t₂ ↦ finite_quotient_p_pow_distinguished N (hQ₂ b)
  let π₁ := LinearMap.pi fun b : Fin t₁ ↦
    (Submodule.factor (span_pow_le_pair_right ((p : ℤ_[p]⟦X⟧) ^ M) (P₁ b) (e₁ b))).comp
      (LinearMap.proj b)
  let facT := LinearMap.pi fun b : Fin t₂ ↦
    (Submodule.factor (span_pow_le_pair_right ((p : ℤ_[p]⟦X⟧) ^ N) (P₂ b) (e₂ b))).comp
      (LinearMap.proj b)
  have hπ₁_surj : Function.Surjective π₁ := fun d ↦ by
    classical
    exact ⟨fun b ↦ Submodule.Quotient.mk (Classical.choose (Submodule.Quotient.mk_surjective _
      (d b))), funext fun b ↦ Classical.choose_spec (Submodule.Quotient.mk_surjective _ (d b))⟩
  have hle_card := card_le_of_ker_le π₁ hπ₁_surj (facT.comp fB) fun x hx ↦ by
    have hdiff : ∀ b : Fin t₂,
        ∃ q : ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P₂ b)) ^ e₂ b},
          fB x b = ((p : ℤ_[p]⟦X⟧) ^ N) • q := fun b ↦
      exists_smul_of_factor_zero (Polynomial.coe_pow (e₂ b)).symm rfl
        (span_pow_le_pair_right ((p : ℤ_[p]⟦X⟧) ^ N) (P₂ b) (e₂ b)) (fB x b) (congrFun hx b)
    choose qVec hqVec using hdiff
    have hsnd_eq : ((p : ℤ_[p]⟦X⟧) ^ L) • x = ((p : ℤ_[p]⟦X⟧) ^ N) • gB qVec := by
      rw [← hgf x, show fB x = ((p : ℤ_[p]⟦X⟧) ^ N) • qVec from funext hqVec, map_smul]
    refine funext fun b ↦ ?_
    rw [Pi.zero_apply]
    obtain ⟨hx₀, hhx⟩ := Submodule.Quotient.mk_surjective _ (x b)
    obtain ⟨hy, hhy⟩ := Submodule.Quotient.mk_surjective _ (gB qVec b)
    have hb_eq := congrFun hsnd_eq b
    rw [Pi.smul_apply, Pi.smul_apply, ← hhx, ← hhy, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul, Submodule.Quotient.eq,
      ← Polynomial.coe_pow, Ideal.mem_span_singleton] at hb_eq
    obtain ⟨z₀, hz₀⟩ := hb_eq
    have hNL : (p : ℤ_[p]⟦X⟧) ^ N = (p : ℤ_[p]⟦X⟧) ^ L * (p : ℤ_[p]⟦X⟧) ^ M := by
      dsimp [N]
      rw [add_comm M L, pow_add]
    have hdvd_L : Polynomial.toPowerSeries (P₁ b ^ e₁ b) ∣
        (p : ℤ_[p]⟦X⟧) ^ L * (hx₀ - (p : ℤ_[p]⟦X⟧) ^ M * hy) :=
      ⟨z₀, by linear_combination hz₀ + hNL * hy⟩
    obtain ⟨z, hz⟩ := p_pow_torsionFree_quotient_distinguished (hQ₁ b) L hdvd_L
    change Submodule.factor (span_pow_le_pair_right ((p : ℤ_[p]⟦X⟧) ^ M) (P₁ b) (e₁ b)) (x b) = 0
    rw [← hhx]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_pair.mpr ⟨hy, z, by linear_combination -hz⟩)
  rw [natCard_pi_quot_distinguished (fun _ ↦ M) _ hQ₁,
    natCard_pi_quot_distinguished (fun _ ↦ N) _ hQ₂] at hle_card
  simp only [((hP₁ _).monic).natDegree_pow, ((hP₂ _).monic).natDegree_pow, ← Finset.mul_sum]
    at hle_card
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle_card
private theorem muInvariant_le_of_sandwich {p : ℕ} [hp : Fact p.Prime] {s₁ s₂ t₂ : ℕ}
    {B₁ : Type*} [AddCommGroup B₁] [Module ℤ_[p]⟦X⟧ B₁]
    {m₁ : Fin s₁ → ℕ} {m₂ : Fin s₂ → ℕ} {P₂ : Fin t₂ → ℤ_[p][X]} {e₂ : Fin t₂ → ℕ}
    (hP₂ : ∀ b : Fin t₂, (P₂ b).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (f : (((a : Fin s₁) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((p : ℤ_[p]⟦X⟧) ^ m₁ a)})) × B₁) →ₗ[ℤ_[p]⟦X⟧]
         (((a : Fin s₂) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((p : ℤ_[p]⟦X⟧) ^ m₂ a)})) ×
          ((b : Fin t₂) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P₂ b)) ^ e₂ b}))))
    (g : (((a : Fin s₂) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((p : ℤ_[p]⟦X⟧) ^ m₂ a)})) ×
          ((b : Fin t₂) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P₂ b)) ^ e₂ b})))
          →ₗ[ℤ_[p]⟦X⟧]
         (((a : Fin s₁) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((p : ℤ_[p]⟦X⟧) ^ m₁ a)})) × B₁))
    (s : ℕ) (hgf : ∀ x, g (f x) = (PowerSeries.X ^ s : ℤ_[p]⟦X⟧) • x) :
    muInvariant m₁ ≤ muInvariant m₂ := by
  classical
  let K := muInvariant m₁ + muInvariant m₂ + 1
  have hQ₂ := fun b : Fin t₂ ↦ isDistinguishedAt_pow (hP₂ b) (e₂ b)
  refine le_of_linear_growth (c := s) (d := K * lambdaInvariant P₂ e₂) fun N ↦ ?_
  let M := N + s
  have := fun a : Fin s₁ ↦ finite_quotient_p_pow_distinguished (m₁ a) (isDistinguishedAt_X_pow p N)
  have := fun a : Fin s₂ ↦ finite_quotient_p_pow_distinguished (m₂ a) (isDistinguishedAt_X_pow p M)
  have := fun b : Fin t₂ ↦ finite_quotient_p_pow_distinguished K (hQ₂ b)
  let π₁ := LinearMap.pi fun a : Fin s₁ ↦
    (Submodule.factor (span_le_pair_left ((p : ℤ_[p]⟦X⟧) ^ m₁ a)
      (Polynomial.toPowerSeries (Polynomial.X ^ N : ℤ_[p][X])))).comp (LinearMap.proj a)
  let facA := LinearMap.pi fun a : Fin s₂ ↦
    (Submodule.factor (span_le_pair_left ((p : ℤ_[p]⟦X⟧) ^ m₂ a)
      (Polynomial.toPowerSeries (Polynomial.X ^ M : ℤ_[p][X])))).comp (LinearMap.proj a)
  let facB := LinearMap.pi fun b : Fin t₂ ↦
    (Submodule.factor (span_pow_le_pair_right ((p : ℤ_[p]⟦X⟧) ^ K) (P₂ b) (e₂ b))).comp
      (LinearMap.proj b)
  have hπ₁_surj : Function.Surjective π₁ := fun d ↦
    ⟨fun a ↦ Submodule.Quotient.mk (Classical.choose (Submodule.Quotient.mk_surjective _ (d a))),
      funext fun a ↦ Classical.choose_spec (Submodule.Quotient.mk_surjective _ (d a))⟩
  let Φ := (LinearMap.prodMap facA facB).comp (f.comp (LinearMap.inl _ _ _))
  have hle_card := card_le_of_ker_le π₁ hπ₁_surj Φ fun x hΦx ↦ by
    have hA_mem : ∀ a : Fin s₂,
        ∃ qA : ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m₂ a},
          (f (x, 0)).1 a = (PowerSeries.X ^ M : ℤ_[p]⟦X⟧) • qA := fun a ↦
      exists_smul_of_factor_zero rfl (by simp [Set.pair_comm])
        (span_le_pair_left ((p : ℤ_[p]⟦X⟧) ^ m₂ a)
          (Polynomial.toPowerSeries (Polynomial.X ^ M : ℤ_[p][X])))
        ((f (x, 0)).1 a) (congrFun (congrArg Prod.fst hΦx) a)
    have hB_mem : ∀ b : Fin t₂,
        ∃ qB : ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P₂ b)) ^ e₂ b},
          (f (x, 0)).2 b = ((p : ℤ_[p]⟦X⟧) ^ K) • qB := fun b ↦
      exists_smul_of_factor_zero (Polynomial.coe_pow (e₂ b)).symm rfl
        (span_pow_le_pair_right ((p : ℤ_[p]⟦X⟧) ^ K) (P₂ b) (e₂ b))
        ((f (x, 0)).2 b) (congrFun (congrArg Prod.snd hΦx) b)
    choose qA hqA using hA_mem
    choose qB hqB using hB_mem
    have hf_decomp : f (x, 0) =
        (PowerSeries.X ^ M : ℤ_[p]⟦X⟧) • (qA, 0) + ((p : ℤ_[p]⟦X⟧) ^ K) • (0, qB) :=
      Prod.ext (funext fun a ↦ by simp [hqA a]) (funext fun b ↦ by simp [hqB b])
    have hg_eq : (PowerSeries.X ^ s : ℤ_[p]⟦X⟧) • x =
        (g ((PowerSeries.X ^ M : ℤ_[p]⟦X⟧) • (qA, 0) + ((p : ℤ_[p]⟦X⟧) ^ K) • (0, qB))).1 := by
      have h := congrArg Prod.fst (hgf (x, 0))
      rw [Prod.smul_mk] at h
      dsimp only at h
      rw [← h, hf_decomp]
    refine funext fun a ↦ ?_
    rw [Pi.zero_apply]
    have ha_eq := congrFun hg_eq a
    have hK_le : muInvariant m₁ ≤ K := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
    rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_mk, Prod.smul_mk] at ha_eq
    dsimp only at ha_eq
    rw [Pi.add_apply, kill_p_pow_block m₁ hK_le, Pi.zero_apply, add_zero] at ha_eq
    obtain ⟨hx, hhx⟩ := Submodule.Quotient.mk_surjective _ (x a)
    obtain ⟨hy, hhy⟩ := Submodule.Quotient.mk_surjective _ ((g (qA, 0)).1 a)
    rw [Pi.smul_apply, Pi.smul_apply, ← hhx, ← hhy, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul, Submodule.Quotient.eq,
      Ideal.mem_span_singleton] at ha_eq
    obtain ⟨u_rem, hu_rem⟩ := ha_eq
    let tail : ℤ_[p]⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + N) hx
    have hdvd_k : ∀ k : ℕ, (p : ℤ_[p]) ^ m₁ a ∣
        PowerSeries.coeff k (hx - PowerSeries.X ^ N * tail) := fun k ↦ by
      rw [map_sub, mul_comm (PowerSeries.X ^ N) tail, PowerSeries.coeff_mul_X_pow']
      by_cases hkN : N ≤ k
      · rw [ite_eq_left hkN, PowerSeries.coeff_mk, Nat.sub_add_cancel hkN, sub_self]
        exact dvd_zero _
      · rw [ite_eq_right hkN, sub_zero]
        have hc := congrArg (PowerSeries.coeff (k + s)) hu_rem
        have hrem0 : PowerSeries.coeff (k + s) (PowerSeries.X ^ M * hy) = 0 := by
          rw [mul_comm, PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega : ¬ M ≤ k + s)]
        have hxs : PowerSeries.coeff (k + s) (PowerSeries.X ^ s * hx) = PowerSeries.coeff k hx := by
          rw [mul_comm, PowerSeries.coeff_mul_X_pow', ite_eq_left (Nat.le_add_left s k),
            Nat.add_sub_cancel]
        rw [map_sub, hxs, hrem0, sub_zero, coeff_p_pow_mul] at hc
        exact ⟨PowerSeries.coeff (k + s) u_rem, hc⟩
    let q_head : ℤ_[p]⟦X⟧ := PowerSeries.mk fun k ↦ Classical.choose (hdvd_k k)
    have hhead_eq : hx - PowerSeries.X ^ N * tail =
        (p : ℤ_[p]⟦X⟧) ^ m₁ a * q_head := PowerSeries.ext fun k ↦ by
      rw [coeff_p_pow_mul, PowerSeries.coeff_mk]
      exact Classical.choose_spec (hdvd_k k)
    change Submodule.factor (span_le_pair_left ((p : ℤ_[p]⟦X⟧) ^ m₁ a)
      (Polynomial.toPowerSeries (Polynomial.X ^ N : ℤ_[p][X]))) (x a) = 0
    rw [← hhx]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_pair.mpr
      ⟨q_head, tail, by
        rw [show Polynomial.toPowerSeries (Polynomial.X ^ N : ℤ_[p][X]) = PowerSeries.X ^ N by simp]
        linear_combination -hhead_eq⟩)
  rw [Nat.card_prod,
    natCard_pi_quot_distinguished m₁ _ (fun _ ↦ isDistinguishedAt_X_pow p N),
    natCard_pi_quot_distinguished m₂ _ (fun _ ↦ isDistinguishedAt_X_pow p M),
    natCard_pi_quot_distinguished (fun _ ↦ K) _ hQ₂, ← pow_add] at hle_card
  simp only [Polynomial.natDegree_X_pow, ((hP₂ _).monic).natDegree_pow, mul_comm _ N,
    mul_comm _ M, ← Finset.mul_sum, M] at hle_card
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle_card

/-- Joint invariance of `(muInvariant, lambdaInvariant)` across pseudo-isomorphic elementary
`ℤ_[p]⟦X⟧`-modules with distinguished polynomial blocks. -/
theorem invariants_eq_of_pseudoIso {p : ℕ} [Fact p.Prime] {s₁ t₁ s₂ t₂ : ℕ}
    {m₁ : Fin s₁ → ℕ} {P₁ : Fin t₁ → ℤ_[p][X]} {e₁ : Fin t₁ → ℕ}
    {m₂ : Fin s₂ → ℕ} {P₂ : Fin t₂ → ℤ_[p][X]} {e₂ : Fin t₂ → ℕ}
    (hP₁ : ∀ b : Fin t₁, (P₁ b).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hP₂ : ∀ b : Fin t₂, (P₂ b).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    {φ : (((a : Fin s₁) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((p : ℤ_[p]⟦X⟧) ^ m₁ a)})) ×
          ((b : Fin t₁) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P₁ b)) ^ e₁ b})))
          →ₗ[ℤ_[p]⟦X⟧]
         (((a : Fin s₂) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((p : ℤ_[p]⟦X⟧) ^ m₂ a)})) ×
          ((b : Fin t₂) → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Polynomial.toPowerSeries (P₂ b)) ^ e₂ b})))}
    (hφ : IsPseudoIsomorphism φ) :
    muInvariant m₁ = muInvariant m₂ ∧ lambdaInvariant P₁ e₁ = lambdaInvariant P₂ e₂ := by
  obtain ⟨⟨r, θ, hθφ, hφθ⟩, ⟨s, ψ, hψφ, hφψ⟩⟩ := exists_quasiInverses hφ
  refine ⟨le_antisymm (muInvariant_le_of_sandwich hP₂ φ ψ s hψφ)
      (muInvariant_le_of_sandwich hP₁ ψ φ s hφψ),
    le_antisymm
      (lambdaInvariant_le_of_sandwich hP₁ hP₂
        (((p : ℤ_[p]⟦X⟧) ^ muInvariant m₂) •
          (LinearMap.snd _ _ _).comp (φ.comp (LinearMap.inr _ _ _)))
        ((LinearMap.snd _ _ _).comp (θ.comp (LinearMap.inr _ _ _)))
        (muInvariant m₂ + r) fun x ↦ ?_)
      (lambdaInvariant_le_of_sandwich hP₂ hP₁
        (((p : ℤ_[p]⟦X⟧) ^ muInvariant m₁) •
          (LinearMap.snd _ _ _).comp (θ.comp (LinearMap.inr _ _ _)))
        ((LinearMap.snd _ _ _).comp (φ.comp (LinearMap.inr _ _ _)))
        (muInvariant m₁ + r) fun y ↦ ?_)⟩
  · have hkill : (0, (((p : ℤ_[p]⟦X⟧) ^ muInvariant m₂) • φ (0, x)).2) =
        ((p : ℤ_[p]⟦X⟧) ^ muInvariant m₂) • φ (0, x) :=
      Prod.ext (by rw [Prod.smul_mk, kill_p_pow_block m₂ (le_refl _)]) rfl
    change (θ (0, (((p : ℤ_[p]⟦X⟧) ^ muInvariant m₂) • φ (0, x)).2)).2 = _
    rw [hkill, map_smul, hθφ, ← mul_smul, ← pow_add, Prod.smul_mk]
  · have hkill : (0, (((p : ℤ_[p]⟦X⟧) ^ muInvariant m₁) • θ (0, y)).2) =
        ((p : ℤ_[p]⟦X⟧) ^ muInvariant m₁) • θ (0, y) :=
      Prod.ext (by rw [Prod.smul_mk, kill_p_pow_block m₁ (le_refl _)]) rfl
    change (φ (0, (((p : ℤ_[p]⟦X⟧) ^ muInvariant m₁) • θ (0, y)).2)).2 = _
    rw [hkill, map_smul, hφθ, ← mul_smul, ← pow_add, Prod.smul_mk]

/-! ### Ground Realizations at `p = 3` and `p = 5` (`s = 2, t = 2`) -/

/-- Concrete formal power series `3 ^ 2 * (X ^ 2 + 3) * (1 + X)` over `ℤ_[3]⟦X⟧`. -/
noncomputable def sampleSeriesThree : ℤ_[3]⟦X⟧ :=
  ((3 : ℕ) : ℤ_[3]⟦X⟧) ^ 2 *
    Polynomial.toPowerSeries (Polynomial.X ^ 2 + Polynomial.C ((3 : ℕ) : ℤ_[3])) *
    (1 + PowerSeries.X)
/-- Pure admissibility witness at `p = 3` with `s = 2, t = 2`. -/
theorem isAdmissible_sample_three :
    IsElementaryAdmissible 3 ![1, 2]
      ![Polynomial.X ^ 2 + Polynomial.C ((3 : ℕ) : ℤ_[3]),
        Polynomial.X ^ 1 + Polynomial.C ((3 : ℕ) : ℤ_[3])] ![1, 2] :=
  ⟨by decide, Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
    Fin.forall_fin_two.mpr ⟨by simp, by simp⟩,
    Fin.forall_fin_two.mpr ⟨(isDistinguished_X_pow_add_p 3 (by decide : 1 ≤ 2)).1,
      (isDistinguished_X_pow_add_p 3 (le_refl 1)).1⟩⟩
/-- Pure admissibility witness at `p = 5` with `s = 2, t = 2`. -/
theorem isAdmissible_sample_five :
    IsElementaryAdmissible 5 ![2, 3]
      ![Polynomial.X ^ 2 + Polynomial.C ((5 : ℕ) : ℤ_[5]),
        Polynomial.X ^ 1 + Polynomial.C ((5 : ℕ) : ℤ_[5])] ![2, 1] :=
  ⟨by decide, Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
    Fin.forall_fin_two.mpr ⟨by simp, by simp⟩,
    Fin.forall_fin_two.mpr ⟨(isDistinguished_X_pow_add_p 5 (by decide : 1 ≤ 2)).1,
      (isDistinguished_X_pow_add_p 5 (le_refl 1)).1⟩⟩
/-- Pure Iwasawa Weierstrass factorization witness for `sampleSeriesThree` at `p = 3`. -/
theorem isIwasawaFactorization_three :
    IsIwasawaFactorization 3 sampleSeriesThree 2
      (Polynomial.X ^ 2 + Polynomial.C ((3 : ℕ) : ℤ_[3])) (1 + PowerSeries.X) := by
  refine ⟨(isDistinguished_X_pow_add_p 3 (by decide : 1 ≤ 2)).1, ?_, rfl⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
  exact isUnit_one
/-- Pure pseudo-nullity witness on `ℤ_[3]⟦X⟧ ⧸ (3, X)`. -/
theorem isPseudoNull_quot_three :
    IsPseudoNull 3 (ℤ_[3]⟦X⟧ ⧸ Ideal.span {((3 : ℕ) : ℤ_[3]⟦X⟧), PowerSeries.X}) := by
  rw [isPseudoNull_iff_finite]
  simpa using finite_quotient_p_pow_distinguished 1 (isDistinguishedAt_X_pow 3 1)
/-- Pure pseudo-nullity witness on `ℤ_[5]⟦X⟧ ⧸ (5, X)`. -/
theorem isPseudoNull_quot_five :
    IsPseudoNull 5 (ℤ_[5]⟦X⟧ ⧸ Ideal.span {((5 : ℕ) : ℤ_[5]⟦X⟧), PowerSeries.X}) := by
  rw [isPseudoNull_iff_finite]
  simpa using finite_quotient_p_pow_distinguished 1 (isDistinguishedAt_X_pow 5 1)
/-- Explicit ground evaluation of `seriesMuOrder`, `seriesDistinguished`, and `seriesUnit`. -/
theorem series_factors_three_eq :
    seriesMuOrder 3 sampleSeriesThree = 2 ∧
      seriesDistinguished 3 sampleSeriesThree =
        Polynomial.X ^ 2 + Polynomial.C ((3 : ℕ) : ℤ_[3]) ∧
      seriesUnit 3 sampleSeriesThree = 1 + PowerSeries.X := by
  obtain ⟨h1, h2, h3⟩ := isIwasawaFactorization_eq_series isIwasawaFactorization_three
  exact ⟨h1.symm, h2.symm, h3.symm⟩
/-- Explicit ground evaluation of `muInvariant`, `lambdaInvariant`, and `characteristicPoly`. -/
theorem sample_invariants_eq :
    muInvariant (![1, 2] : Fin 2 → ℕ) = 3 ∧
      lambdaInvariant
        ![Polynomial.X ^ 2 + Polynomial.C ((3 : ℕ) : ℤ_[3]),
          Polynomial.X ^ 1 + Polynomial.C ((3 : ℕ) : ℤ_[3])] ![1, 2] = 4 ∧
      muInvariant (![2, 3] : Fin 2 → ℕ) = 5 ∧
      (characteristicPoly
        ![Polynomial.X ^ 2 + Polynomial.C ((3 : ℕ) : ℤ_[3]),
          Polynomial.X ^ 1 + Polynomial.C ((3 : ℕ) : ℤ_[3])] ![1, 2]).natDegree = 4 := by
  have hlam3 : lambdaInvariant
      ![Polynomial.X ^ 2 + Polynomial.C ((3 : ℕ) : ℤ_[3]),
        Polynomial.X ^ 1 + Polynomial.C ((3 : ℕ) : ℤ_[3])] ![1, 2] = 4 := by
    simp [lambdaInvariant, Fin.sum_univ_two]
  exact ⟨by decide, hlam3, by decide,
    (isDistinguished_characteristicPoly _ _ isAdmissible_sample_three.2.2.2).2.trans hlam3⟩
/-- Ground evaluation of `distinguishedQuotEquiv` and `distinguishedPowerBasis` at `p = 3`. -/
theorem distinguished_quotient_three_eq :
    distinguishedQuotEquiv (isDistinguished_X_pow_add_p 3 (by decide : 1 ≤ 2)).1 1 = 1 ∧
      (distinguishedPowerBasis (isDistinguished_X_pow_add_p 3 (by decide : 1 ≤ 2)).1).dim = 2 :=
  ⟨map_one _, (distinguishedPowerBasis_dim _).trans
    (isDistinguished_X_pow_add_p 3 (by decide : 1 ≤ 2)).2⟩
/-- Pure ground pseudo-isomorphism witness via `cyclicStructureHom` at `p = 3`. -/
theorem isPseudoIso_cyclic_three :
    IsPseudoIsomorphism (cyclicStructureHom sampleSeriesThree) := by
  have hne : sampleSeriesThree ≠ 0 := fun hz ↦ by
    have h := series_factors_three_eq.1
    rw [hz, seriesMuOrder_zero] at h
    omega
  exact (isPseudoIso_cyclicStructureHom hne).2
/-- Pure ground pseudo-isomorphism witness for `maxIdealIncl 5`. -/
theorem isPseudoIso_maxIdeal_five : IsPseudoIsomorphism (maxIdealIncl 5) :=
  isPseudoIsomorphism_maxIdealIncl 5

end NumberTheory.IwasawaTheory.PseudoIsoElementary
