module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Dwork–Katz Unit-Root Hodge Splitting

This module constructs Katz's canonical Frobenius unit-root splitting
`H¹_dR = ω_E ⊕ U` over any `p`-adically complete and Hausdorff commutative base ring `R`
equipped with a Frobenius lift `σ : R →+* R` fixing `p`.

## Main definitions

* `PaperLib.PadicModularTheta.adicFixedPoint`: unique fixed point of a `p`-adic contraction on an
  `IsAdicComplete (Ideal.span {p}) R` ring.
* `PaperLib.PadicModularTheta.OrdinaryHodgeCrystal`: rank-2 ordinary Frobenius Hodge crystal
  `(H, ω, F)` with `F(ω) ⊆ p • H` and invertible induced Frobenius on `H / ω`.
* `PaperLib.PadicModularTheta.OrdinaryHodgeCrystal.unitRootSlopeParam`: the unique `λ* ∈ R`
  solving the Dwork–Katz fixed-point equation `λ = (c + p σ(λ) a) / (u + p σ(λ) b)`.
* `PaperLib.PadicModularTheta.OrdinaryHodgeCrystal.unitRootSubbundle`: the unique `F`-stable
  complement `U ≤ H` to the Hodge line `ω`.
* `PaperLib.PadicModularTheta.OrdinaryHodgeCrystal.unitRootProjection`: the canonical `R`-linear
  projection `π_unit : H →ₗ[R] ω` with kernel `U` splitting the Hodge filtration.

## Main results

* `PaperLib.PadicModularTheta.isAdicComplete_powerSeries_span_C`: `PowerSeries R` is
  `(C p)`-adically complete whenever `R` is `(p)`-adically complete.
* `PaperLib.PadicModularTheta.OrdinaryHodgeCrystal.isCompl_hodge_unitRootSubbundle`: `H = ω ⊕ U`.
* `PaperLib.PadicModularTheta.OrdinaryHodgeCrystal.unitRootSubbundle_unique`: uniqueness of the
  `F`-stable complement to `ω`.
* `PaperLib.PadicModularTheta.OrdinaryHodgeCrystal.unitRootProjection_unique`: canonicality and
  basis independence of `π_unit`.
* `PaperLib.PadicModularTheta.OrdinaryHodgeCrystal.unitRootProjection_frobenius_iterate_dvd`:
  Dwork slope separation `π_unit (F^[n] x) ∈ p^n • ω`.
* Non-degenerate instantiated witnesses over `ℤ_[p]` (`twistedPadicCrystal`) and over
  `PowerSeries ℤ_[p]` with Frobenius `q ↦ q^p` (`tateCurveCrystal`, `twistedTateCrystal`).

## References

* N. M. Katz, *p-adic L-functions for CM fields*, Invent. Math. 49 (1978), 199–297, Ch. II.
* F. Q. Gouvêa, *Arithmetic of p-adic Modular Forms*, LNM 1304, Springer (1988), Ch. I.4.
* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer (2004), Ch. 5.2.
-/

public section

namespace PaperLib.PadicModularTheta

open scoped PowerSeries

universe u v

/-! ### `p`-Adic Completeness Utilities & Contraction Fixed Point -/

section AdicContraction

variable {R : Type u} [CommRing R] {p : R}

/-- Membership in `Ideal.span {p} ^ n` is divisibility by `p ^ n`. -/
private theorem mem_span_pow_iff_dvd (n : ℕ) (x : R) :
    x ∈ (Ideal.span {p} : Ideal R) ^ n ↔ p ^ n ∣ x := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- Module congruence modulo `(Ideal.span {p})^n • ⊤` on `R` is divisibility by `p ^ n`. -/
private theorem smodEq_span_pow_iff_dvd (n : ℕ) (x y : R) :
    x ≡ y [SMOD ((Ideal.span {p} : Ideal R) ^ n • (⊤ : Submodule R R))] ↔ p ^ n ∣ x - y := by
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
  simp [mem_span_pow_iff_dvd]

/-- Over a `(p)`-adically complete ring, adding a multiple of `p` to a unit remains a unit. -/
theorem isUnit_add_mul_of_isAdicComplete [IsAdicComplete (Ideal.span {p}) R]
    {u : R} (hu : IsUnit u) (b : R) : IsUnit (u + p * b) := by
  have hp_jac : p ∈ Ring.jacobson R :=
    IsAdicComplete.le_jacobson (I := Ideal.span {p}) (Ideal.subset_span rfl)
  obtain ⟨u', rfl⟩ := hu
  have h1 : IsUnit (1 + p * (b * (u'⁻¹).val)) := by
    have hmem : p * (b * (u'⁻¹).val) ∈ Ring.jacobson R :=
      Ideal.mul_mem_right _ _ hp_jac
    have := (Ring.mem_jacobson_iff.mp hmem) (1 : R)
    simpa [mul_comm, mul_left_comm, mul_assoc, add_comm] using this
  have hmul : IsUnit ((u' : R) * (1 + p * (b * (u'⁻¹).val))) := u'.isUnit.mul h1
  have heq : (u' : R) * (1 + p * (b * (u'⁻¹).val)) = (u' : R) + p * b := by
    calc (u' : R) * (1 + p * (b * (u'⁻¹).val))
        = (u' : R) + p * b * ((u' : R) * (u'⁻¹).val) := by ring
      _ = (u' : R) + p * b := by rw [Units.mul_inv, mul_one]
  rwa [heq] at hmul

/-- A contractive self-map on a `(p)`-adically complete ring has a unique fixed point. -/
theorem existsUnique_fixedPoint_of_adicContraction [IsAdicComplete (Ideal.span {p}) R]
    (Φ : R → R) (hΦ : ∀ (n : ℕ) (x y : R), p ^ n ∣ x - y → p ^ (n + 1) ∣ Φ x - Φ y) :
    ∃! x : R, Φ x = x := by
  have hiter : ∀ n : ℕ, p ^ n ∣ Φ^[n] 0 - Φ^[n + 1] 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using hΦ n (Φ^[n] 0) (Φ^[n + 1] 0) ih
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      Φ^[m] 0 ≡ Φ^[n] 0 [SMOD ((Ideal.span {p} : Ideal R) ^ m • (⊤ : Submodule R R))] := by
    intro m n hmn
    rw [smodEq_span_pow_iff_dvd]
    induction hmn with
    | refl => simp
    | @step k hmk ih =>
      have hstep : p ^ m ∣ Φ^[k] 0 - Φ^[k + 1] 0 :=
        dvd_trans (pow_dvd_pow p hmk) (hiter k)
      have hsum : (Φ^[m] 0 - Φ^[k] 0) + (Φ^[k] 0 - Φ^[k + 1] 0) = Φ^[m] 0 - Φ^[k + 1] 0 := by
        ring
      rw [← hsum]
      exact dvd_add ih hstep
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (Ideal.span {p}) R) hcauchy
  have hFL : Φ L = L := by
    apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {p}) (M := R)).mpr
    intro n
    rw [smodEq_span_pow_iff_dvd]
    cases n with
    | zero => simp
    | succ n =>
      have hLn : p ^ n ∣ Φ^[n] 0 - L := (smodEq_span_pow_iff_dvd n _ _).mp (hL n)
      have hLn1 : p ^ (n + 1) ∣ Φ^[n + 1] 0 - L :=
        (smodEq_span_pow_iff_dvd (n + 1) _ _).mp (hL (n + 1))
      have hΦLn : p ^ (n + 1) ∣ Φ (Φ^[n] 0) - Φ L := hΦ n (Φ^[n] 0) L hLn
      have hrew : Φ L - L = (Φ^[n + 1] 0 - L) - (Φ (Φ^[n] 0) - Φ L) := by
        simp only [Function.iterate_succ_apply']
        ring
      rw [hrew]
      exact dvd_sub hLn1 hΦLn
  refine ⟨L, hFL, ?_⟩
  intro y hy
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {p}) (M := R)).mpr
  intro n
  rw [smodEq_span_pow_iff_dvd]
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := hΦ n y L ih
    rwa [hy, hFL] at hstep

/-- The canonical fixed point of a `(p)`-adic contraction. -/
noncomputable def adicFixedPoint [IsAdicComplete (Ideal.span {p}) R]
    (Φ : R → R) (hΦ : ∀ (n : ℕ) (x y : R), p ^ n ∣ x - y → p ^ (n + 1) ∣ Φ x - Φ y) : R :=
  (existsUnique_fixedPoint_of_adicContraction Φ hΦ).choose

/-- Defining equation of `adicFixedPoint`. -/
theorem adicFixedPoint_def [IsAdicComplete (Ideal.span {p}) R]
    (Φ : R → R) (hΦ : ∀ (n : ℕ) (x y : R), p ^ n ∣ x - y → p ^ (n + 1) ∣ Φ x - Φ y) :
    adicFixedPoint Φ hΦ = (existsUnique_fixedPoint_of_adicContraction Φ hΦ).choose := by
  unfold adicFixedPoint
  rfl

/-- `adicFixedPoint` is a fixed point of `Φ`. -/
theorem adicFixedPoint_spec [IsAdicComplete (Ideal.span {p}) R]
    (Φ : R → R) (hΦ : ∀ (n : ℕ) (x y : R), p ^ n ∣ x - y → p ^ (n + 1) ∣ Φ x - Φ y) :
    Φ (adicFixedPoint Φ hΦ) = adicFixedPoint Φ hΦ :=
  (existsUnique_fixedPoint_of_adicContraction Φ hΦ).choose_spec.1

/-- Uniqueness of the fixed point of `Φ`. -/
theorem adicFixedPoint_unique [IsAdicComplete (Ideal.span {p}) R]
    (Φ : R → R) (hΦ : ∀ (n : ℕ) (x y : R), p ^ n ∣ x - y → p ^ (n + 1) ∣ Φ x - Φ y)
    {x : R} (hx : Φ x = x) : x = adicFixedPoint Φ hΦ :=
  (existsUnique_fixedPoint_of_adicContraction Φ hΦ).choose_spec.2 x hx

/-- First-order congruence: `adicFixedPoint Φ hΦ ≡ Φ 0 [MOD p]`. -/
theorem adicFixedPoint_sub_apply_zero_dvd [IsAdicComplete (Ideal.span {p}) R]
    (Φ : R → R) (hΦ : ∀ (n : ℕ) (x y : R), p ^ n ∣ x - y → p ^ (n + 1) ∣ Φ x - Φ y) :
    p ∣ adicFixedPoint Φ hΦ - Φ 0 := by
  have h := hΦ 0 (adicFixedPoint Φ hΦ) 0 (by simp)
  simpa only [zero_add, pow_one, adicFixedPoint_spec] using h

/-- Functoriality of `adicFixedPoint` under ring homomorphisms intertwining contractions. -/
theorem map_adicFixedPoint {S : Type*} [CommRing S] {q : S}
    [IsAdicComplete (Ideal.span {p}) R] [IsAdicComplete (Ideal.span {q}) S]
    (ψ : R →+* S) (Φ : R → R) (Ψ : S → S)
    (hΦ : ∀ (n : ℕ) (x y : R), p ^ n ∣ x - y → p ^ (n + 1) ∣ Φ x - Φ y)
    (hΨ : ∀ (n : ℕ) (x y : S), q ^ n ∣ x - y → q ^ (n + 1) ∣ Ψ x - Ψ y)
    (hcomm : ∀ x, ψ (Φ x) = Ψ (ψ x)) :
    ψ (adicFixedPoint Φ hΦ) = adicFixedPoint Ψ hΨ := by
  apply adicFixedPoint_unique Ψ hΨ
  rw [← hcomm, adicFixedPoint_spec Φ hΦ]

/-- If `R` is `(p)`-adically complete, then `R⟦X⟧` is `(PowerSeries.C p)`-adically complete. -/
theorem isAdicComplete_powerSeries_span_C [IsAdicComplete (Ideal.span {p}) R] :
    IsAdicComplete (Ideal.span {PowerSeries.C p}) R⟦X⟧ := by
  have hdvd_coeff : ∀ (n : ℕ) (f : R⟦X⟧),
      (PowerSeries.C p) ^ n ∣ f ↔ ∀ k : ℕ, p ^ n ∣ f.coeff k := by
    intro n f
    constructor
    · rintro ⟨g, rfl⟩ k
      rw [← map_pow, PowerSeries.coeff_C_mul]
      exact dvd_mul_right _ _
    · intro h
      choose g hg using h
      refine ⟨PowerSeries.mk g, ?_⟩
      ext k
      rw [← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hg k]
  have hHaus : IsHausdorff (Ideal.span {PowerSeries.C p}) R⟦X⟧ := ⟨by
    intro f hf
    ext k
    apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {p}) (M := R)).mpr
    intro n
    rw [smodEq_span_pow_iff_dvd, map_zero, sub_zero]
    have hfn : (PowerSeries.C p) ^ n ∣ f := by
      have := (smodEq_span_pow_iff_dvd (p := PowerSeries.C p) n f 0).mp (hf n)
      simpa using this
    exact (hdvd_coeff n f).mp hfn k⟩
  have hPrec : IsPrecomplete (Ideal.span {PowerSeries.C p}) R⟦X⟧ := ⟨by
    intro f hf
    have hcoeff : ∀ k : ℕ, ∃ L : R, ∀ n : ℕ,
        (f n).coeff k ≡ L [SMOD ((Ideal.span {p} : Ideal R) ^ n • (⊤ : Submodule R R))] := by
      intro k
      apply IsPrecomplete.prec (inferInstance : IsPrecomplete (Ideal.span {p}) R)
      intro m n hmn
      rw [smodEq_span_pow_iff_dvd]
      have hmn' : (PowerSeries.C p) ^ m ∣ f m - f n :=
        (smodEq_span_pow_iff_dvd (p := PowerSeries.C p) m (f m) (f n)).mp (hf hmn)
      simpa [map_sub] using (hdvd_coeff m (f m - f n)).mp hmn' k
    choose L hL using hcoeff
    refine ⟨PowerSeries.mk L, ?_⟩
    intro n
    rw [smodEq_span_pow_iff_dvd, hdvd_coeff]
    intro k
    have hk := (smodEq_span_pow_iff_dvd n ((f n).coeff k) (L k)).mp (hL k n)
    simpa [map_sub, PowerSeries.coeff_mk] using hk⟩
  exact ⟨⟩

/-- `ℤ_[p]` is `(p)`-adically complete as an `IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p]`. -/
theorem isAdicComplete_padicInt_span_p (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance

scoped instance instIsAdicCompletePowerSeriesSpanC [IsAdicComplete (Ideal.span {p}) R] :
    IsAdicComplete (Ideal.span {PowerSeries.C p}) R⟦X⟧ :=
  isAdicComplete_powerSeries_span_C

scoped instance instIsAdicCompletePadicIntSpanP (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] :=
  isAdicComplete_padicInt_span_p p

end AdicContraction

/-! ### Ordinary Frobenius Hodge Crystals and Dwork–Katz Unit-Root Splitting -/

/-- A rank-2 ordinary Frobenius Hodge crystal `(H, ω, F)` over a base ring `R` with parameter `p`
and Frobenius lift `σ : R →+* R`. The adapted basis `(basis 0, basis 1)` spans the Hodge line
`ω = R · basis 0` and a complementary line; Frobenius satisfies Mazur–Katz slope separation
`F(basis 0) ∈ p • H` and is a unit modulo `ω` on `basis 1`. -/
structure OrdinaryHodgeCrystal {R : Type u} [CommRing R] (p : R) (σ : R →+* R)
    (H : Type v) [AddCommGroup H] [Module R H] where
  /-- The Hodge submodule `ω_E ≤ H¹_dR`. -/
  hodge : Submodule R H
  /-- The `σ`-semilinear Frobenius endomorphism `F : H¹_dR → H¹_dR`. -/
  frobenius : H →ₛₗ[σ] H
  /-- Adapted basis `(ω₀, η₀)` of `H¹_dR`. -/
  basis : Module.Basis (Fin 2) R H
  /-- First basis vector lies in the Hodge line. -/
  basis_zero_mem_hodge : basis 0 ∈ hodge
  /-- The Hodge line is spanned by `basis 0`. -/
  hodge_eq_span : hodge = Submodule.span R {basis 0}
  /-- Frobenius on the Hodge line is divisible by `p`. -/
  frobenius_hodge_dvd : ∃ x : H, frobenius (basis 0) = p • x
  /-- Induced Frobenius on `H / ω` is a unit (ordinarity / invertible Hasse invariant). -/
  isUnit_frobenius_quot : IsUnit (basis.repr (frobenius (basis 1)) 1)
  /-- The Frobenius lift fixes the uniformizing parameter `p`. -/
  map_p : σ p = p

namespace OrdinaryHodgeCrystal

variable {R : Type u} [CommRing R] {p : R} {σ : R →+* R}
variable {H : Type v} [AddCommGroup H] [Module R H]

/-- A chosen `p`-divided image of `F(basis 0)` satisfying `F(basis 0) = p • frobeniusHodgeDiv`. -/
noncomputable def frobeniusHodgeDiv (C : OrdinaryHodgeCrystal p σ H) : H :=
  C.frobenius_hodge_dvd.choose

/-- Defining specification of `frobeniusHodgeDiv`. -/
theorem frobenius_basis_zero_eq (C : OrdinaryHodgeCrystal p σ H) :
    C.frobenius (C.basis 0) = p • C.frobeniusHodgeDiv :=
  C.frobenius_hodge_dvd.choose_spec

/-- The `(0, 0)` divided Frobenius matrix entry `a` where `F(ω₀) = p(a ω₀ + b η₀)`. -/
noncomputable def coeffA (C : OrdinaryHodgeCrystal p σ H) : R :=
  C.basis.repr C.frobeniusHodgeDiv 0

/-- The `(1, 0)` divided Frobenius matrix entry `b` where `F(ω₀) = p(a ω₀ + b η₀)`. -/
noncomputable def coeffB (C : OrdinaryHodgeCrystal p σ H) : R :=
  C.basis.repr C.frobeniusHodgeDiv 1

/-- The `(0, 1)` Frobenius matrix entry `c` where `F(η₀) = c ω₀ + u η₀`. -/
noncomputable def coeffC (C : OrdinaryHodgeCrystal p σ H) : R :=
  C.basis.repr (C.frobenius (C.basis 1)) 0

/-- The `(1, 1)` Frobenius matrix entry `u ∈ Rˣ` where `F(η₀) = c ω₀ + u η₀`. -/
noncomputable def coeffU (C : OrdinaryHodgeCrystal p σ H) : R :=
  C.basis.repr (C.frobenius (C.basis 1)) 1

/-- `coeffU` is a unit in `R`. -/
theorem isUnit_coeffU (C : OrdinaryHodgeCrystal p σ H) : IsUnit C.coeffU :=
  C.isUnit_frobenius_quot

private theorem basis_expand_two (C : OrdinaryHodgeCrystal p σ H) (x : H) :
    x = C.basis.repr x 0 • C.basis 0 + C.basis.repr x 1 • C.basis 1 := by
  have h := (C.basis.sum_repr x).symm
  rw [Fin.sum_univ_two] at h
  exact h

/-- Coordinate expansion of `F(basis 0)` in the adapted basis. -/
theorem frobenius_basis_zero_expand (C : OrdinaryHodgeCrystal p σ H) :
    C.frobenius (C.basis 0) =
      (p * C.coeffA) • C.basis 0 + (p * C.coeffB) • C.basis 1 := by
  have hsum : C.frobeniusHodgeDiv =
      C.coeffA • C.basis 0 + C.coeffB • C.basis 1 := C.basis_expand_two C.frobeniusHodgeDiv
  rw [C.frobenius_basis_zero_eq, hsum, smul_add, smul_smul, smul_smul]

/-- Coordinate expansion of `F(basis 1)` in the adapted basis. -/
theorem frobenius_basis_one_expand (C : OrdinaryHodgeCrystal p σ H) :
    C.frobenius (C.basis 1) = C.coeffC • C.basis 0 + C.coeffU • C.basis 1 :=
  C.basis_expand_two (C.frobenius (C.basis 1))

/-- Coordinate expansion of `F(η₀ + λ ω₀)`. -/
theorem frobenius_add_smul_basis_zero (C : OrdinaryHodgeCrystal p σ H) (lam : R) :
    C.frobenius (C.basis 1 + lam • C.basis 0) =
      (C.coeffC + p * σ lam * C.coeffA) • C.basis 0 +
        (C.coeffU + p * σ lam * C.coeffB) • C.basis 1 := by
  rw [map_add, map_smulₛₗ, C.frobenius_basis_one_expand, C.frobenius_basis_zero_expand]
  rw [smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
  congr 2 <;> ring

/-- Every element of the Hodge submodule `ω` has Frobenius image divisible by `p`. -/
theorem frobenius_mem_hodge_dvd (C : OrdinaryHodgeCrystal p σ H) {w : H} (hw : w ∈ C.hodge) :
    ∃ y : H, C.frobenius w = p • y := by
  rw [C.hodge_eq_span, Submodule.mem_span_singleton] at hw
  obtain ⟨r, rfl⟩ := hw
  refine ⟨σ r • C.frobeniusHodgeDiv, ?_⟩
  rw [map_smulₛₗ, C.frobenius_basis_zero_eq, smul_comm]

section CompleteBase

variable [IsAdicComplete (Ideal.span {p}) R]

/-- The denominator `u + p σ(λ) b` is a unit in `R` for every `λ ∈ R`. -/
theorem isUnit_dworkDenom (C : OrdinaryHodgeCrystal p σ H) (lam : R) :
    IsUnit (C.coeffU + p * (σ lam * C.coeffB)) :=
  isUnit_add_mul_of_isAdicComplete C.isUnit_coeffU (σ lam * C.coeffB)

/-- The Dwork–Katz contraction operator `Φ(λ) = (c + p σ(λ) a) * (u + p σ(λ) b)⁻¹` on `R`. -/
noncomputable def dworkOperator (C : OrdinaryHodgeCrystal p σ H) (lam : R) : R :=
  (C.coeffC + p * (σ lam * C.coeffA)) * ((C.isUnit_dworkDenom lam).unit⁻¹).val

/-- Defining formula for `dworkOperator`. -/
theorem dworkOperator_def (C : OrdinaryHodgeCrystal p σ H) (lam : R) :
    C.dworkOperator lam =
      (C.coeffC + p * (σ lam * C.coeffA)) * ((C.isUnit_dworkDenom lam).unit⁻¹).val := by
  unfold dworkOperator
  rfl

/-- Clearing the denominator in `dworkOperator`. -/
theorem dworkOperator_mul_denom (C : OrdinaryHodgeCrystal p σ H) (lam : R) :
    C.dworkOperator lam * (C.coeffU + p * (σ lam * C.coeffB)) =
      C.coeffC + p * (σ lam * C.coeffA) := by
  rw [dworkOperator_def, mul_assoc]
  have hinv : ((C.isUnit_dworkDenom lam).unit⁻¹).val * (C.coeffU + p * (σ lam * C.coeffB)) = 1 :=
    (C.isUnit_dworkDenom lam).val_inv_mul
  rw [hinv, mul_one]

/-- `dworkOperator` is a `(p)`-adic contraction: `p^n ∣ x - y → p^(n+1) ∣ Φ(x) - Φ(y)`. -/
theorem dworkOperator_contraction (C : OrdinaryHodgeCrystal p σ H) :
    ∀ (n : ℕ) (x y : R), p ^ n ∣ x - y → p ^ (n + 1) ∣ C.dworkOperator x - C.dworkOperator y := by
  intro n x y hxy
  obtain ⟨k, hk⟩ := hxy
  have hσ : σ x - σ y = p ^ n * σ k := by
    rw [← map_sub, hk, map_mul, map_pow, C.map_p]
  set dx : R := C.coeffU + p * (σ x * C.coeffB)
  set dy : R := C.coeffU + p * (σ y * C.coeffB)
  set ix : R := ((C.isUnit_dworkDenom x).unit⁻¹).val
  set iy : R := ((C.isUnit_dworkDenom y).unit⁻¹).val
  have hix : dx * ix = 1 := (C.isUnit_dworkDenom x).mul_val_inv
  have hiy : dy * iy = 1 := (C.isUnit_dworkDenom y).mul_val_inv
  have hdiff : C.dworkOperator x - C.dworkOperator y =
      p * (σ x - σ y) * (C.coeffA * C.coeffU - C.coeffB * C.coeffC) * (ix * iy) := by
    have h1 : C.dworkOperator x * dx = C.coeffC + p * (σ x * C.coeffA) :=
      C.dworkOperator_mul_denom x
    have h2 : C.dworkOperator y * dy = C.coeffC + p * (σ y * C.coeffA) :=
      C.dworkOperator_mul_denom y
    have hnum : (C.dworkOperator x - C.dworkOperator y) * (dx * dy) =
        p * (σ x - σ y) * (C.coeffA * C.coeffU - C.coeffB * C.coeffC) := by
      calc (C.dworkOperator x - C.dworkOperator y) * (dx * dy)
          = (C.dworkOperator x * dx) * dy - (C.dworkOperator y * dy) * dx := by ring
        _ = (C.coeffC + p * (σ x * C.coeffA)) * dy - (C.coeffC + p * (σ y * C.coeffA)) * dx := by
            rw [h1, h2]
        _ = p * (σ x - σ y) * (C.coeffA * C.coeffU - C.coeffB * C.coeffC) := by
            dsimp only [dx, dy]; ring
    calc C.dworkOperator x - C.dworkOperator y
        = (C.dworkOperator x - C.dworkOperator y) * (dx * dy) * (ix * iy) := by
            calc C.dworkOperator x - C.dworkOperator y
                = (C.dworkOperator x - C.dworkOperator y) * ((dx * ix) * (dy * iy)) := by
                    rw [hix, hiy, mul_one, mul_one]
              _ = (C.dworkOperator x - C.dworkOperator y) * (dx * dy) * (ix * iy) := by ring
      _ = p * (σ x - σ y) * (C.coeffA * C.coeffU - C.coeffB * C.coeffC) * (ix * iy) := by
            rw [hnum]
  rw [hdiff, hσ]
  refine ⟨σ k * (C.coeffA * C.coeffU - C.coeffB * C.coeffC) * (ix * iy), ?_⟩
  rw [pow_succ]
  ring

/-- The unique Dwork–Katz unit-root slope parameter `λ* ∈ R`. -/
noncomputable def unitRootSlopeParam (C : OrdinaryHodgeCrystal p σ H) : R :=
  adicFixedPoint C.dworkOperator C.dworkOperator_contraction

/-- Defining equation of `unitRootSlopeParam`. -/
theorem unitRootSlopeParam_def (C : OrdinaryHodgeCrystal p σ H) :
    C.unitRootSlopeParam = adicFixedPoint C.dworkOperator C.dworkOperator_contraction := by
  unfold unitRootSlopeParam
  rfl

/-- Fixed-point equation satisfied by `unitRootSlopeParam`. -/
@[simp]
theorem dworkOperator_unitRootSlopeParam (C : OrdinaryHodgeCrystal p σ H) :
    C.dworkOperator C.unitRootSlopeParam = C.unitRootSlopeParam :=
  adicFixedPoint_spec C.dworkOperator C.dworkOperator_contraction

/-- Polynomial form of the unit-root fixed-point equation. -/
theorem unitRootSlopeParam_mul_denom (C : OrdinaryHodgeCrystal p σ H) :
    C.unitRootSlopeParam * (C.coeffU + p * (σ C.unitRootSlopeParam * C.coeffB)) =
      C.coeffC + p * (σ C.unitRootSlopeParam * C.coeffA) := by
  have h := C.dworkOperator_mul_denom C.unitRootSlopeParam
  rwa [C.dworkOperator_unitRootSlopeParam] at h

/-- First-order congruence `λ* ≡ c * u⁻¹ [MOD p]`. -/
theorem unitRootSlopeParam_mod_p (C : OrdinaryHodgeCrystal p σ H) :
    p ∣ C.unitRootSlopeParam - C.coeffC * ((C.isUnit_coeffU).unit⁻¹).val := by
  have h0 := adicFixedPoint_sub_apply_zero_dvd C.dworkOperator C.dworkOperator_contraction
  have hzero : C.dworkOperator 0 = C.coeffC * ((C.isUnit_coeffU).unit⁻¹).val := by
    have hu_eq : (C.isUnit_dworkDenom 0).unit = (C.isUnit_coeffU).unit := by
      ext
      simp
    rw [dworkOperator_def, hu_eq]
    simp
  simpa only [unitRootSlopeParam_def, hzero] using h0

/-- The canonical unit-root basis generator `u₀ = η₀ + λ* ω₀ ∈ H`. -/
noncomputable def unitRootGenerator (C : OrdinaryHodgeCrystal p σ H) : H :=
  C.basis 1 + C.unitRootSlopeParam • C.basis 0

/-- Defining formula for `unitRootGenerator`. -/
theorem unitRootGenerator_def (C : OrdinaryHodgeCrystal p σ H) :
    C.unitRootGenerator = C.basis 1 + C.unitRootSlopeParam • C.basis 0 := by
  unfold unitRootGenerator
  rfl

/-- The unit-root Frobenius eigenvalue `u_unit = u + p σ(λ*) b ∈ Rˣ`. -/
noncomputable def unitRootEigenvalue (C : OrdinaryHodgeCrystal p σ H) : Rˣ :=
  (C.isUnit_dworkDenom C.unitRootSlopeParam).unit

/-- Coercion of `unitRootEigenvalue` to `R`. -/
@[simp]
theorem coe_unitRootEigenvalue (C : OrdinaryHodgeCrystal p σ H) :
    (C.unitRootEigenvalue : R) = C.coeffU + p * (σ C.unitRootSlopeParam * C.coeffB) :=
  (C.isUnit_dworkDenom C.unitRootSlopeParam).unit_spec

/-- `unitRootGenerator` is a Frobenius eigenvector with unit eigenvalue `unitRootEigenvalue`. -/
@[simp]
theorem frobenius_unitRootGenerator (C : OrdinaryHodgeCrystal p σ H) :
    C.frobenius C.unitRootGenerator = (C.unitRootEigenvalue : R) • C.unitRootGenerator := by
  rw [unitRootGenerator_def, C.frobenius_add_smul_basis_zero, coe_unitRootEigenvalue]
  rw [smul_add, smul_smul, add_comm]
  congr 1
  · congr 1
    ring
  · congr 1
    have h := C.unitRootSlopeParam_mul_denom
    calc C.coeffC + p * σ C.unitRootSlopeParam * C.coeffA
        = C.coeffC + p * (σ C.unitRootSlopeParam * C.coeffA) := by ring
      _ = C.unitRootSlopeParam * (C.coeffU + p * (σ C.unitRootSlopeParam * C.coeffB)) := h.symm
      _ = (C.coeffU + p * (σ C.unitRootSlopeParam * C.coeffB)) * C.unitRootSlopeParam := by ring

/-- The canonical Dwork–Katz unit-root subbundle `U = R · u₀ ≤ H`. -/
noncomputable def unitRootSubbundle (C : OrdinaryHodgeCrystal p σ H) : Submodule R H :=
  Submodule.span R {C.unitRootGenerator}

/-- Defining formula for `unitRootSubbundle`. -/
theorem unitRootSubbundle_def (C : OrdinaryHodgeCrystal p σ H) :
    C.unitRootSubbundle = Submodule.span R {C.unitRootGenerator} := by
  unfold unitRootSubbundle
  rfl

/-- `unitRootGenerator` belongs to `unitRootSubbundle`. -/
theorem unitRootGenerator_mem_unitRootSubbundle (C : OrdinaryHodgeCrystal p σ H) :
    C.unitRootGenerator ∈ C.unitRootSubbundle :=
  Submodule.subset_span (Set.mem_singleton _)

/-- `unitRootSubbundle` is `F`-stable. -/
theorem frobenius_mem_unitRootSubbundle (C : OrdinaryHodgeCrystal p σ H)
    {x : H} (hx : x ∈ C.unitRootSubbundle) : C.frobenius x ∈ C.unitRootSubbundle := by
  rw [unitRootSubbundle_def, Submodule.mem_span_singleton] at hx ⊢
  obtain ⟨r, rfl⟩ := hx
  refine ⟨σ r * (C.unitRootEigenvalue : R), ?_⟩
  rw [map_smulₛₗ, C.frobenius_unitRootGenerator, smul_smul]

/-- The restriction of `F` to the unit-root subbundle `U` as a `σ`-semilinear endomorphism. -/
noncomputable def frobeniusOnUnitRoot (C : OrdinaryHodgeCrystal p σ H) :
    C.unitRootSubbundle →ₛₗ[σ] C.unitRootSubbundle :=
  C.frobenius.restrict (fun _ hx => C.frobenius_mem_unitRootSubbundle hx)

/-- Evaluation of `frobeniusOnUnitRoot` on coercions to `H`. -/
@[simp]
theorem coe_frobeniusOnUnitRoot (C : OrdinaryHodgeCrystal p σ H) (x : C.unitRootSubbundle) :
    (C.frobeniusOnUnitRoot x : H) = C.frobenius x.1 := by
  unfold frobeniusOnUnitRoot
  rfl

/-- When `σ` is bijective, Frobenius acts invertibly (bijectively) on the unit-root subbundle `U`
(slope `0`), contrasting with divisibility by `p` on the Hodge line `ω`. -/
theorem bijective_frobeniusOnUnitRoot (C : OrdinaryHodgeCrystal p σ H)
    (hσ : Function.Bijective σ) : Function.Bijective C.frobeniusOnUnitRoot := by
  have hgen_inj : ∀ r₁ r₂ : R, r₁ • C.unitRootGenerator = r₂ • C.unitRootGenerator → r₁ = r₂ := by
    intro r₁ r₂ h
    have h1 := congr_arg (fun v => C.basis.repr v 1) h
    simpa [unitRootGenerator_def, map_smul, map_add, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.single_apply] using h1
  constructor
  · rintro ⟨xv, hx⟩ ⟨yv, hy⟩ hxy
    rw [unitRootSubbundle_def, Submodule.mem_span_singleton] at hx hy
    obtain ⟨rx, rfl⟩ := hx
    obtain ⟨ry, rfl⟩ := hy
    have hval : C.frobenius (rx • C.unitRootGenerator) =
        C.frobenius (ry • C.unitRootGenerator) := by
      simpa only [coe_frobeniusOnUnitRoot] using congr_arg Subtype.val hxy
    rw [map_smulₛₗ, map_smulₛₗ, C.frobenius_unitRootGenerator, smul_smul, smul_smul] at hval
    have hmul : σ rx * (C.unitRootEigenvalue : R) = σ ry * (C.unitRootEigenvalue : R) :=
      hgen_inj _ _ hval
    have hσeq : σ rx = σ ry := by
      calc σ rx = σ rx * (C.unitRootEigenvalue : R) * (C.unitRootEigenvalue⁻¹ : Rˣ).val := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = σ ry * (C.unitRootEigenvalue : R) * (C.unitRootEigenvalue⁻¹ : Rˣ).val := by
            rw [hmul]
        _ = σ ry := by
            rw [mul_assoc, Units.mul_inv, mul_one]
    apply Subtype.ext
    dsimp only
    rw [hσ.1 hσeq]
  · rintro ⟨yv, hy⟩
    rw [unitRootSubbundle_def, Submodule.mem_span_singleton] at hy
    obtain ⟨ry, rfl⟩ := hy
    obtain ⟨rx, hrx⟩ := hσ.2 (ry * (C.unitRootEigenvalue⁻¹ : Rˣ).val)
    refine ⟨⟨rx • C.unitRootGenerator,
      Submodule.smul_mem _ _ C.unitRootGenerator_mem_unitRootSubbundle⟩, ?_⟩
    apply Subtype.ext
    rw [coe_frobeniusOnUnitRoot, map_smulₛₗ, C.frobenius_unitRootGenerator, smul_smul, hrx,
      mul_assoc, Units.inv_mul, mul_one]

private theorem decomp_unitRoot (C : OrdinaryHodgeCrystal p σ H) (x : H) :
    x = (C.basis.repr x 0 - C.basis.repr x 1 * C.unitRootSlopeParam) • C.basis 0 +
      C.basis.repr x 1 • C.unitRootGenerator := by
  have hsum := C.basis_expand_two x
  rw [unitRootGenerator_def, smul_add, smul_smul, ← add_assoc, add_right_comm, ← add_smul]
  simp only [sub_add_cancel]
  exact hsum

/-- The Hodge line `ω` and the unit-root subbundle `U` are complementary: `H = ω ⊕ U`. -/
theorem isCompl_hodge_unitRootSubbundle (C : OrdinaryHodgeCrystal p σ H) :
    IsCompl C.hodge C.unitRootSubbundle := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x hx
    have hxω : x ∈ C.hodge := hx.1
    have hxU : x ∈ C.unitRootSubbundle := hx.2
    rw [C.hodge_eq_span, Submodule.mem_span_singleton] at hxω
    rw [unitRootSubbundle_def, Submodule.mem_span_singleton] at hxU
    obtain ⟨r, rfl⟩ := hxω
    obtain ⟨s, hs⟩ := hxU
    have h1 := congr_arg (fun v => C.basis.repr v 1) hs
    simp only [unitRootGenerator_def, map_smul, map_add, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul,
      Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte, mul_zero,
      mul_one, add_zero] at h1
    rw [h1, zero_smul] at hs
    exact hs.symm
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [C.decomp_unitRoot x]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [C.hodge_eq_span]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · exact Submodule.smul_mem _ _ C.unitRootGenerator_mem_unitRootSubbundle

/-- **Uniqueness of the unit-root subbundle**: `unitRootSubbundle` is the unique `F`-stable
submodule complementary to the Hodge line `ω`. -/
theorem unitRootSubbundle_unique (C : OrdinaryHodgeCrystal p σ H)
    {U' : Submodule R H} (hcompl : IsCompl C.hodge U')
    (hF : ∀ x ∈ U', C.frobenius x ∈ U') : U' = C.unitRootSubbundle := by
  have htop : C.basis 1 ∈ C.hodge ⊔ U' := by
    rw [hcompl.sup_eq_top]; trivial
  obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp htop
  rw [C.hodge_eq_span, Submodule.mem_span_singleton] at hw
  obtain ⟨r, rfl⟩ := hw
  have hu_eq : u = C.basis 1 + (-r) • C.basis 0 := by
    rw [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm]
    exact hwu
  set lam : R := -r
  have hlam_mem : C.basis 1 + lam • C.basis 0 ∈ U' := hu_eq ▸ hu
  have hFlam : C.frobenius (C.basis 1 + lam • C.basis 0) ∈ U' := hF _ hlam_mem
  have hdiff_mem :
      ((C.coeffC + p * σ lam * C.coeffA) -
        (C.coeffU + p * σ lam * C.coeffB) * lam) • C.basis 0 ∈ U' := by
    have hsub := U'.sub_mem hFlam (U'.smul_mem (C.coeffU + p * σ lam * C.coeffB) hlam_mem)
    have hcalc : C.frobenius (C.basis 1 + lam • C.basis 0) -
        (C.coeffU + p * σ lam * C.coeffB) • (C.basis 1 + lam • C.basis 0) =
        ((C.coeffC + p * σ lam * C.coeffA) -
          (C.coeffU + p * σ lam * C.coeffB) * lam) • C.basis 0 := by
      rw [C.frobenius_add_smul_basis_zero, smul_add, smul_smul, sub_smul]
      abel
    rwa [hcalc] at hsub
  have hdiff_hodge :
      ((C.coeffC + p * σ lam * C.coeffA) -
        (C.coeffU + p * σ lam * C.coeffB) * lam) • C.basis 0 ∈ C.hodge := by
    rw [C.hodge_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hzero :
      ((C.coeffC + p * σ lam * C.coeffA) -
        (C.coeffU + p * σ lam * C.coeffB) * lam) • C.basis 0 = 0 := by
    have hmem : ((C.coeffC + p * σ lam * C.coeffA) -
        (C.coeffU + p * σ lam * C.coeffB) * lam) • C.basis 0 ∈ C.hodge ⊓ U' :=
      ⟨hdiff_hodge, hdiff_mem⟩
    rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
  have hcoeff_zero : (C.coeffC + p * σ lam * C.coeffA) -
      (C.coeffU + p * σ lam * C.coeffB) * lam = 0 := by
    have := congr_arg (fun v => C.basis.repr v 0) hzero
    simpa only [map_smul, map_zero, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, Finsupp.zero_apply] using this
  have hfix : C.dworkOperator lam = lam := by
    have heq : C.coeffC + p * (σ lam * C.coeffA) =
        lam * (C.coeffU + p * (σ lam * C.coeffB)) := by
      have h := sub_eq_zero.mp hcoeff_zero
      calc C.coeffC + p * (σ lam * C.coeffA)
          = C.coeffC + p * σ lam * C.coeffA := by ring
        _ = (C.coeffU + p * σ lam * C.coeffB) * lam := h
        _ = lam * (C.coeffU + p * (σ lam * C.coeffB)) := by ring
    rw [dworkOperator_def, heq, mul_assoc]
    have hinv : (C.coeffU + p * (σ lam * C.coeffB)) *
        ((C.isUnit_dworkDenom lam).unit⁻¹).val = 1 :=
      (C.isUnit_dworkDenom lam).mul_val_inv
    rw [hinv, mul_one]
  have hlam_eq : lam = C.unitRootSlopeParam :=
    adicFixedPoint_unique C.dworkOperator C.dworkOperator_contraction hfix
  have hsub : C.unitRootSubbundle ≤ U' := by
    rw [unitRootSubbundle_def, Submodule.span_singleton_le_iff_mem,
      unitRootGenerator_def, ← hlam_eq]
    exact hlam_mem
  apply le_antisymm _ hsub
  intro y hy
  have hy' : y ∈ C.hodge ⊔ C.unitRootSubbundle := by
    rw [C.isCompl_hodge_unitRootSubbundle.sup_eq_top]; trivial
  obtain ⟨w', hw', u', hu', hwu'⟩ := Submodule.mem_sup.mp hy'
  have hw'_mem : w' ∈ U' := by
    have : w' = y - u' := by rw [← hwu']; abel
    rw [this]
    exact U'.sub_mem hy (hsub hu')
  have hw'_zero : w' = 0 := by
    have : w' ∈ C.hodge ⊓ U' := ⟨hw', hw'_mem⟩
    rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at this
  rw [← hwu', hw'_zero, zero_add]
  exact hu'

/-- The canonical Dwork–Katz unit-root projection `π_unit : H →ₗ[R] ω` along `U`. -/
noncomputable def unitRootProjection (C : OrdinaryHodgeCrystal p σ H) : H →ₗ[R] C.hodge :=
  Submodule.projectionOnto C.hodge C.unitRootSubbundle C.isCompl_hodge_unitRootSubbundle

/-- Defining formula for `unitRootProjection`. -/
theorem unitRootProjection_def (C : OrdinaryHodgeCrystal p σ H) :
    C.unitRootProjection =
      Submodule.projectionOnto C.hodge C.unitRootSubbundle
        C.isCompl_hodge_unitRootSubbundle := by
  unfold unitRootProjection
  rfl

/-- `π_unit` splits the Hodge inclusion `ω ↪ H`. -/
@[simp]
theorem unitRootProjection_apply_of_mem (C : OrdinaryHodgeCrystal p σ H)
    {w : H} (hw : w ∈ C.hodge) : C.unitRootProjection w = ⟨w, hw⟩ :=
  Submodule.projectionOnto_apply_left C.isCompl_hodge_unitRootSubbundle ⟨w, hw⟩

/-- `π_unit ∘ ι_ω = id_ω`. -/
@[simp]
theorem unitRootProjection_comp_subtype (C : OrdinaryHodgeCrystal p σ H) :
    C.unitRootProjection.comp C.hodge.subtype = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨w, hw⟩
  exact C.unitRootProjection_apply_of_mem hw

/-- `π_unit` vanishes on the unit-root subbundle `U`. -/
@[simp]
theorem unitRootProjection_apply_of_mem_unitRoot (C : OrdinaryHodgeCrystal p σ H)
    {u : H} (hu : u ∈ C.unitRootSubbundle) : C.unitRootProjection u = 0 :=
  Submodule.projectionOnto_apply_right C.isCompl_hodge_unitRootSubbundle ⟨u, hu⟩

/-- `π_unit` vanishes on `unitRootGenerator`. -/
@[simp]
theorem unitRootProjection_unitRootGenerator (C : OrdinaryHodgeCrystal p σ H) :
    C.unitRootProjection C.unitRootGenerator = 0 :=
  C.unitRootProjection_apply_of_mem_unitRoot C.unitRootGenerator_mem_unitRootSubbundle

/-- Explicit coordinate formula for `π_unit` in the adapted basis. -/
theorem coe_unitRootProjection_apply (C : OrdinaryHodgeCrystal p σ H) (x : H) :
    (C.unitRootProjection x : H) =
      (C.basis.repr x 0 - C.basis.repr x 1 * C.unitRootSlopeParam) • C.basis 0 := by
  have hw : (C.basis.repr x 0 - C.basis.repr x 1 * C.unitRootSlopeParam) • C.basis 0 ∈ C.hodge := by
    rw [C.hodge_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hu : C.basis.repr x 1 • C.unitRootGenerator ∈ C.unitRootSubbundle :=
    Submodule.smul_mem _ _ C.unitRootGenerator_mem_unitRootSubbundle
  conv_lhs => rw [C.decomp_unitRoot x]
  rw [map_add, C.unitRootProjection_apply_of_mem hw,
    C.unitRootProjection_apply_of_mem_unitRoot hu, add_zero]

/-- The kernel of `π_unit` is precisely `unitRootSubbundle`. -/
@[simp]
theorem ker_unitRootProjection (C : OrdinaryHodgeCrystal p σ H) :
    LinearMap.ker C.unitRootProjection = C.unitRootSubbundle := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    have hval : (C.unitRootProjection x : H) = 0 := congr_arg Subtype.val hx
    rw [C.coe_unitRootProjection_apply] at hval
    rw [C.decomp_unitRoot x, hval, zero_add]
    exact Submodule.smul_mem _ _ C.unitRootGenerator_mem_unitRootSubbundle
  · intro hx
    exact C.unitRootProjection_apply_of_mem_unitRoot hx

/-- **Canonicality of `π_unit`**: any `R`-linear retraction `π : H →ₗ[R] ω` whose kernel is
`F`-stable coincides with `unitRootProjection`. In particular, `π_unit` is independent of the
choice of adapted basis. -/
theorem unitRootProjection_unique (C : OrdinaryHodgeCrystal p σ H)
    {π : H →ₗ[R] C.hodge} (hsplit : π.comp C.hodge.subtype = LinearMap.id)
    (hFker : ∀ x ∈ LinearMap.ker π, C.frobenius x ∈ LinearMap.ker π) :
    π = C.unitRootProjection := by
  have hcompl : IsCompl C.hodge (LinearMap.ker π) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x hx
      have hxω : x ∈ C.hodge := hx.1
      have hxker : x ∈ LinearMap.ker π := hx.2
      have h1 : π x = ⟨x, hxω⟩ := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hsplit ⟨x, hxω⟩
      rw [LinearMap.mem_ker.mp hxker] at h1
      exact congr_arg Subtype.val h1.symm
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hdecomp : x = (π x : H) + (x - (π x : H)) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup (π x).2 ?_
      rw [LinearMap.mem_ker, map_sub]
      have h1 : π (π x : H) = π x := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hsplit (π x)
      rw [h1, sub_self]
  have hker_eq : LinearMap.ker π = C.unitRootSubbundle :=
    C.unitRootSubbundle_unique hcompl hFker
  ext x
  have hx : x ∈ C.hodge ⊔ C.unitRootSubbundle := by
    rw [C.isCompl_hodge_unitRootSubbundle.sup_eq_top]; trivial
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
  have hwπ : π w = ⟨w, hw⟩ := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hsplit ⟨w, hw⟩
  have huπ : π u = 0 := LinearMap.mem_ker.mp (hker_eq.symm ▸ hu)
  rw [map_add, map_add, hwπ, huπ, C.unitRootProjection_apply_of_mem hw,
    C.unitRootProjection_apply_of_mem_unitRoot hu]

/-- Complementary projection onto the unit-root subbundle `π_U : H →ₗ[R] U`. -/
noncomputable def unitRootComplementaryProj (C : OrdinaryHodgeCrystal p σ H) :
    H →ₗ[R] C.unitRootSubbundle :=
  Submodule.projectionOnto C.unitRootSubbundle C.hodge
    C.isCompl_hodge_unitRootSubbundle.symm

/-- Direct sum decomposition `x = π_unit(x) + π_U(x)`. -/
theorem add_unitRootProjection_complementaryProj (C : OrdinaryHodgeCrystal p σ H) (x : H) :
    (C.unitRootProjection x : H) + (C.unitRootComplementaryProj x : H) = x := by
  have hx : x ∈ C.hodge ⊔ C.unitRootSubbundle := by
    rw [C.isCompl_hodge_unitRootSubbundle.sup_eq_top]; trivial
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
  have h1 : (C.unitRootProjection (w + u) : H) = w := by
    rw [map_add, C.unitRootProjection_apply_of_mem hw,
      C.unitRootProjection_apply_of_mem_unitRoot hu, add_zero]
  have h2 : (C.unitRootComplementaryProj (w + u) : H) = u := by
    rw [unitRootComplementaryProj, map_add,
      Submodule.projectionOnto_apply_right C.isCompl_hodge_unitRootSubbundle.symm ⟨w, hw⟩,
      Submodule.projectionOnto_apply_left C.isCompl_hodge_unitRootSubbundle.symm ⟨u, hu⟩, zero_add]
  rw [h1, h2]

/-- **Dwork slope separation**: iterating Frobenius `n` times sends `H` into
`U + (Ideal.span {p})^n • H`. -/
theorem frobenius_iterate_mem_unitRoot_add_pow (C : OrdinaryHodgeCrystal p σ H)
    (n : ℕ) (x : H) :
    (C.frobenius^[n]) x ∈
      C.unitRootSubbundle ⊔ ((Ideal.span {p} : Ideal R) ^ n • (⊤ : Submodule R H)) := by
  induction n generalizing x with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hxn := ih x
    obtain ⟨u, hu, v, hv, hEq⟩ := Submodule.mem_sup.mp hxn
    rw [← hEq, map_add]
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hv
    obtain ⟨y, _, rfl⟩ := hv
    rw [map_smulₛₗ, map_pow, C.map_p]
    have hy : y = (C.unitRootProjection y : H) + (C.unitRootComplementaryProj y : H) :=
      (C.add_unitRootProjection_complementaryProj y).symm
    rw [hy, map_add, smul_add]
    obtain ⟨z, hz⟩ := C.frobenius_mem_hodge_dvd (C.unitRootProjection y).2
    rw [hz, smul_smul, ← pow_succ]
    have hreassoc :
        C.frobenius u +
          (p ^ (n + 1) • z + p ^ n • C.frobenius (C.unitRootComplementaryProj y : H)) =
        (C.frobenius u + p ^ n • C.frobenius (C.unitRootComplementaryProj y : H)) +
          p ^ (n + 1) • z := by abel
    rw [hreassoc]
    refine Submodule.add_mem_sup
      (C.unitRootSubbundle.add_mem (C.frobenius_mem_unitRootSubbundle hu)
        (C.unitRootSubbundle.smul_mem _
          (C.frobenius_mem_unitRootSubbundle (C.unitRootComplementaryProj y).2)))
      ?_
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mem_pointwise_smul z (p ^ (n + 1)) ⊤ trivial

/-- **Dwork divisibility on `π_unit`**: `π_unit (F^[n] x)` is divisible by `p^n` in `ω`. -/
theorem unitRootProjection_frobenius_iterate_dvd (C : OrdinaryHodgeCrystal p σ H)
    (n : ℕ) (x : H) :
    ∃ w : C.hodge, C.unitRootProjection ((C.frobenius^[n]) x) = p ^ n • w := by
  have hmem := C.frobenius_iterate_mem_unitRoot_add_pow n x
  obtain ⟨u, hu, v, hv, hEq⟩ := Submodule.mem_sup.mp hmem
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hv
  obtain ⟨y, _, rfl⟩ := hv
  refine ⟨C.unitRootProjection y, ?_⟩
  rw [← hEq, map_add, C.unitRootProjection_apply_of_mem_unitRoot hu, zero_add, map_smul]

/-- The adapted unit-root basis `(basis 0, unitRootGenerator)` of `H`. -/
noncomputable def unitRootBasis (C : OrdinaryHodgeCrystal p σ H) : Module.Basis (Fin 2) R H :=
  Module.Basis.mk (v := ![C.basis 0, C.unitRootGenerator])
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : (g 0 + g 1 * C.unitRootSlopeParam) • C.basis 0 + g 1 • C.basis 1 = 0 := by
        rw [Fin.sum_univ_two] at hg
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          unitRootGenerator_def] at hg
        rw [smul_add, smul_smul] at hg
        rw [add_smul]
        calc g 0 • C.basis 0 + (g 1 * C.unitRootSlopeParam) • C.basis 0 + g 1 • C.basis 1
            = g 0 • C.basis 0 + (g 1 • C.basis 1 + (g 1 * C.unitRootSlopeParam) • C.basis 0) := by
              abel
          _ = 0 := hg
      have hg1 : g 1 = 0 := by
        have := congr_arg (fun v => C.basis.repr v 1) h0
        simpa [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
          using this
      have hg0 : g 0 = 0 := by
        have := congr_arg (fun v => C.basis.repr v 0) h0
        simp only [map_add, map_smul, map_zero, Module.Basis.repr_self, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
          add_zero, Finsupp.zero_apply, hg1, zero_mul] at this
        exact this
      intro i
      fin_cases i <;> assumption)
    (by
      intro x _
      rw [C.decomp_unitRoot x]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩)

/-- First vector of `unitRootBasis` is `basis 0`. -/
@[simp]
theorem unitRootBasis_zero (C : OrdinaryHodgeCrystal p σ H) :
    C.unitRootBasis 0 = C.basis 0 := by
  simp [unitRootBasis]

/-- Second vector of `unitRootBasis` is `unitRootGenerator`. -/
@[simp]
theorem unitRootBasis_one (C : OrdinaryHodgeCrystal p σ H) :
    C.unitRootBasis 1 = C.unitRootGenerator := by
  simp [unitRootBasis]

end CompleteBase

end OrdinaryHodgeCrystal

/-! ### Instantiated Non-Degenerate Witnesses -/

section Witnesses

/-- Non-diagonal ordinary Frobenius Hodge crystal over `ℤ_[p]` with Frobenius matrix
`[[p, 1], [p, 1]]` in the standard basis `(e₀, e₁)`. -/
noncomputable def twistedPadicCrystal (p : ℕ) [Fact p.Prime] :
    OrdinaryHodgeCrystal (p : ℤ_[p]) (RingHom.id ℤ_[p]) (Fin 2 → ℤ_[p]) where
  hodge := Submodule.span ℤ_[p] {Pi.single 0 (1 : ℤ_[p])}
  frobenius :=
    { toFun := fun v i =>
        match i with
        | 0 => (p : ℤ_[p]) * v 0 + v 1
        | 1 => (p : ℤ_[p]) * v 0 + v 1
      map_add' := fun x y => by
        funext i; fin_cases i <;> dsimp only <;> simp only [Pi.add_apply] <;> ring
      map_smul' := fun r x => by
        funext i; fin_cases i <;> dsimp only <;>
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
  basis := Pi.basisFun ℤ_[p] (Fin 2)
  basis_zero_mem_hodge := by
    apply Submodule.subset_span
    simp
  hodge_eq_span := by
    simp
  frobenius_hodge_dvd := by
    refine ⟨fun _ => (1 : ℤ_[p]), ?_⟩
    funext i
    fin_cases i <;> simp
  isUnit_frobenius_quot := by
    simp
  map_p := rfl

/-- The twisted `ℤ_[p]` crystal has non-vanishing unit-root slope parameter `λ* ≡ 1 [MOD p]`,
demonstrating a genuinely nontrivial unit-root splitting `U ≠ ℤ_[p] · e₁`. -/
theorem twistedPadicCrystal_unitRootSlopeParam_ne_zero (p : ℕ) [Fact p.Prime] :
    (twistedPadicCrystal p).unitRootSlopeParam ≠ 0 := by
  intro hzero
  have hmod := (twistedPadicCrystal p).unitRootSlopeParam_mod_p
  have hc : (twistedPadicCrystal p).coeffC = 1 := by
    simp [OrdinaryHodgeCrystal.coeffC, twistedPadicCrystal]
  have hu : (twistedPadicCrystal p).coeffU = 1 := by
    simp [OrdinaryHodgeCrystal.coeffU, twistedPadicCrystal]
  have huinv : (((twistedPadicCrystal p).isUnit_coeffU).unit⁻¹).val = 1 := by
    have hval : (((twistedPadicCrystal p).isUnit_coeffU).unit : ℤ_[p]) = 1 := by
      rw [((twistedPadicCrystal p).isUnit_coeffU).unit_spec, hu]
    have hmul : (((twistedPadicCrystal p).isUnit_coeffU).unit : ℤ_[p]) *
        (((twistedPadicCrystal p).isUnit_coeffU).unit⁻¹).val = 1 :=
      Units.mul_inv _
    rw [hval, one_mul] at hmul
    exact hmul
  rw [hzero, hc, huinv, mul_one, zero_sub, dvd_neg] at hmod
  exact PadicInt.p_nonunit (isUnit_of_dvd_one hmod)

/-- The canonical Tate-curve Frobenius endomorphism `q ↦ q^p` on `ℤ_[p]⟦X⟧`. -/
noncomputable def tateFrobeniusLift (p : ℕ) [Fact p.Prime] : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧ :=
  (PowerSeries.expand (R := ℤ_[p]) p (Fact.out : p.Prime).ne_zero).toRingHom

/-- `tateFrobeniusLift` fixes the constant series `C p`. -/
@[simp]
theorem tateFrobeniusLift_C (p : ℕ) [Fact p.Prime] (r : ℤ_[p]) :
    tateFrobeniusLift p (PowerSeries.C r) = PowerSeries.C r := by
  change PowerSeries.expand (R := ℤ_[p]) p (Fact.out : p.Prime).ne_zero (PowerSeries.C r) =
    PowerSeries.C r
  simpa only [← PowerSeries.algebraMap_eq] using AlgHom.commutes _ r

/-- The canonical ordinary Hodge crystal of the Tate curve over `ℤ_[p]⟦q⟧` with Frobenius lift
`q ↦ q^p`, where `F(ω_can) = p ω_can` and `F(η_can) = η_can`. -/
noncomputable def tateCurveCrystal (p : ℕ) [Fact p.Prime] :
    OrdinaryHodgeCrystal (PowerSeries.C (p : ℤ_[p])) (tateFrobeniusLift p)
      (Fin 2 → ℤ_[p]⟦X⟧) where
  hodge := Submodule.span ℤ_[p]⟦X⟧ {Pi.single 0 (1 : ℤ_[p]⟦X⟧)}
  frobenius :=
    { toFun := fun v i =>
        match i with
        | 0 => PowerSeries.C (p : ℤ_[p]) * tateFrobeniusLift p (v 0)
        | 1 => tateFrobeniusLift p (v 1)
      map_add' := fun x y => by
        funext i; fin_cases i
        · simp [mul_add]
        · simp
      map_smul' := fun r x => by
        funext i; fin_cases i
        · simp [mul_left_comm]
        · simp }
  basis := Pi.basisFun ℤ_[p]⟦X⟧ (Fin 2)
  basis_zero_mem_hodge := by
    apply Submodule.subset_span
    simp
  hodge_eq_span := by
    simp
  frobenius_hodge_dvd := by
    refine ⟨Pi.single 0 (1 : ℤ_[p]⟦X⟧), ?_⟩
    funext i
    fin_cases i <;> simp
  isUnit_frobenius_quot := by
    simp
  map_p := tateFrobeniusLift_C p (p : ℤ_[p])

/-- The adapted basis of `tateCurveCrystal` is the standard basis of `Fin 2 → ℤ_[p]⟦X⟧`. -/
@[simp]
theorem tateCurveCrystal_basis (p : ℕ) [Fact p.Prime] :
    (tateCurveCrystal p).basis = Pi.basisFun ℤ_[p]⟦X⟧ (Fin 2) := by
  unfold tateCurveCrystal
  rfl

/-- The Hodge line of `tateCurveCrystal` is spanned by `Pi.single 0 1`. -/
@[simp]
theorem tateCurveCrystal_hodge (p : ℕ) [Fact p.Prime] :
    (tateCurveCrystal p).hodge = Submodule.span ℤ_[p]⟦X⟧ {Pi.single 0 (1 : ℤ_[p]⟦X⟧)} := by
  unfold tateCurveCrystal
  rfl

/-- On the canonical Tate curve crystal, the unit-root slope parameter vanishes identically
(`λ* = 0`), confirming that `η_can` is already the canonical unit-root generator. -/
theorem tateCurveCrystal_unitRootSlopeParam (p : ℕ) [Fact p.Prime] :
    (tateCurveCrystal p).unitRootSlopeParam = 0 := by
  symm
  apply adicFixedPoint_unique
  have hnum : (tateCurveCrystal p).coeffC +
      PowerSeries.C (p : ℤ_[p]) * (tateFrobeniusLift p 0 * (tateCurveCrystal p).coeffA) = 0 := by
    have hc : (tateCurveCrystal p).coeffC = 0 := by
      simp [OrdinaryHodgeCrystal.coeffC, tateCurveCrystal]
    simp [hc]
  rw [OrdinaryHodgeCrystal.dworkOperator_def, hnum, zero_mul]

/-- A nontrivial `q`-adic deformation of the Tate-curve Hodge crystal over `ℤ_[p]⟦q⟧` where
`F(η₀) = q ω₀ + (1 + p q) η₀`, demonstrating a non-constant `q`-series unit-root splitting. -/
noncomputable def twistedTateCrystal (p : ℕ) [Fact p.Prime] :
    OrdinaryHodgeCrystal (PowerSeries.C (p : ℤ_[p])) (tateFrobeniusLift p)
      (Fin 2 → ℤ_[p]⟦X⟧) where
  hodge := Submodule.span ℤ_[p]⟦X⟧ {Pi.single 0 (1 : ℤ_[p]⟦X⟧)}
  frobenius :=
    { toFun := fun v i =>
        match i with
        | 0 => PowerSeries.C (p : ℤ_[p]) * tateFrobeniusLift p (v 0) +
            PowerSeries.X * tateFrobeniusLift p (v 1)
        | 1 => (PowerSeries.C (p : ℤ_[p]) * PowerSeries.X) * tateFrobeniusLift p (v 0) +
            (1 + PowerSeries.C (p : ℤ_[p]) * PowerSeries.X) * tateFrobeniusLift p (v 1)
      map_add' := fun x y => by
        funext i; fin_cases i <;> dsimp only <;>
          simp only [Pi.add_apply, map_add] <;> ring
      map_smul' := fun r x => by
        funext i; fin_cases i <;> dsimp only <;>
          simp only [Pi.smul_apply, smul_eq_mul, map_mul] <;> ring }
  basis := Pi.basisFun ℤ_[p]⟦X⟧ (Fin 2)
  basis_zero_mem_hodge := by
    apply Submodule.subset_span
    simp
  hodge_eq_span := by
    simp
  frobenius_hodge_dvd := by
    refine ⟨fun i => if i = 0 then (1 : ℤ_[p]⟦X⟧) else PowerSeries.X, ?_⟩
    funext i
    fin_cases i <;> simp
  isUnit_frobenius_quot := by
    simpa using isUnit_add_mul_of_isAdicComplete (p := PowerSeries.C (p : ℤ_[p]))
      (isUnit_one (M := ℤ_[p]⟦X⟧)) PowerSeries.X
  map_p := tateFrobeniusLift_C p (p : ℤ_[p])

/-- The twisted Tate crystal has non-vanishing unit-root slope parameter `λ* ∈ ℤ_[p]⟦q⟧`
(in particular its `q¹`-coefficient is not divisible by `p`). -/
theorem twistedTateCrystal_unitRootSlopeParam_ne_zero (p : ℕ) [Fact p.Prime] :
    (twistedTateCrystal p).unitRootSlopeParam ≠ 0 := by
  intro hzero
  have hfix := (twistedTateCrystal p).unitRootSlopeParam_mul_denom
  rw [hzero, zero_mul, map_zero, zero_mul, mul_zero, add_zero] at hfix
  have hc : (twistedTateCrystal p).coeffC = PowerSeries.X := by
    simp [OrdinaryHodgeCrystal.coeffC, twistedTateCrystal]
  rw [hc] at hfix
  exact PowerSeries.X_ne_zero hfix.symm

end Witnesses

end PaperLib.PadicModularTheta
