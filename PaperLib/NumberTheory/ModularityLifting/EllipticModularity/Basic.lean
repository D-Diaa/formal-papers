module

public import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.Fields

import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform

/-!
# Modularity Predicate, Bridges, Base Cases, and Sharpness for Elliptic Curves over $\mathbb{Q}$

This module defines the modularity predicate `WeierstrassCurve.IsModular` for Weierstrass curves
over $\mathbb{Q}$ on Mathlib's `WeierstrassCurve ℚ` / `WeierstrassCurve.LFunction` and TauCeti's
`HeckeRing.GL2.Newform N 2`, and proves (under standard Lean axioms) its strong-multiplicity-one
uniqueness and coefficient-field bridges, smooth elliptic curve base-case witnesses, and
hypothesis-sharpness counterexamples.

## Main declarations

- **Modularity predicate (`WeierstrassCurve`)**:
  `WeierstrassCurve.IsModular`, `WeierstrassCurve.isModular_iff`.
- **Uniqueness and coefficient-field bridges under standard Lean axioms (`WeierstrassCurve`)**:
  `WeierstrassCurve.newform_level_eq_and_coe_eq_of_qExpansion_coeff_eq_LFunction`,
  `WeierstrassCurve.coefficientField_eq_bot_of_qExpansion_coeff_eq_LFunction`.
- **Base-case witnesses under standard Lean axioms (`WeierstrassCurve` / `HeckeRing.GL2`)**:
  `WeierstrassCurve.LFunction_one`,
  `HeckeRing.GL2.isEmpty_newform_one_two`, `WeierstrassCurve.isElliptic_ofJ0_rat`,
  `WeierstrassCurve.isElliptic_ofJ1728_rat`, `WeierstrassCurve.conductor11`,
  `WeierstrassCurve.conductor11_def`, `WeierstrassCurve.conductor11_Δ`,
  `WeierstrassCurve.conductor11_c₄`, `WeierstrassCurve.isElliptic_conductor11`,
  `HeckeRing.GL2.nonempty_eigenform_one_twelve`.
- **Sharpness and hypothesis-necessity counterexamples under standard Lean axioms**:
  `WeierstrassCurve.cuspidalCubic`, `WeierstrassCurve.cuspidalCubic_def`,
  `WeierstrassCurve.cuspidalCubic_Δ`, `WeierstrassCurve.cuspidalCubic_c₄`,
  `WeierstrassCurve.not_isElliptic_cuspidalCubic`, `WeierstrassCurve.LFunction_cuspidalCubic`,
  `WeierstrassCurve.not_exists_eigenform_qExpansion_coeff_eq_LFunction_cuspidalCubic`,
  `WeierstrassCurve.not_isModular_cuspidalCubic`,
  `WeierstrassCurve.not_exists_newform_level_one_weight_two`,
  `HeckeRing.GL2.ne_one_char_of_odd_weight`.
-/

public section

open UpperHalfPlane

/-! ### Modular Form Obstructions and Base Cases (Under Standard Lean Axioms) -/

namespace HeckeRing.GL2

/-- There are no weight-`2` newforms of level `1`, since `S₂(SL₂(ℤ)) = 0`. -/
theorem isEmpty_newform_one_two : IsEmpty (HeckeRing.GL2.Newform 1 2) := by
  refine ⟨fun f ↦ f.ne_zero ?_⟩
  have := TauCeti.subsingleton_cuspForm_levelOne (k := 2) (Or.inr (by norm_num))
  exact (TauCeti.cuspFormGamma1OneEquiv 2).injective (Subsingleton.elim _ _)

/-- Level-`1`, weight-`12` full Hecke eigenforms exist, witnessed by the modular discriminant
`Δ`. -/
theorem nonempty_eigenform_one_twelve : Nonempty (HeckeRing.GL2.Eigenform 1 12) :=
  ⟨TauCeti.discriminantEigenform⟩

/-- No odd-weight newform can have trivial nebentypus: by the parity lemma `χ(-1) = (-1)^k = -1`,
whereas the trivial character satisfies `1(-1) = 1`. -/
theorem ne_one_char_of_odd_weight {N : ℕ} [NeZero N] {k : ℤ} (hk : Odd k)
    (f : HeckeRing.GL2.Newform N k) : f.χ ≠ 1 := by
  intro hχ
  have h := TauCeti.char_neg_one_of_mem_cuspFormCharSpace f.mem_charSpace f.ne_zero
  rw [hχ, MonoidHom.one_apply, Units.val_one, hk.neg_one_zpow] at h
  norm_num at h

end HeckeRing.GL2

/-! ### Modularity Predicate and Bridges for Elliptic Curves over `ℚ` (Under Standard Lean Axioms)
-/

namespace WeierstrassCurve

/-- A Weierstrass curve `E` over `ℚ` is *modular* if there exist a positive level `N` and a
weight-`2` newform `f` of level `N` with trivial nebentypus whose `q`-expansion coefficients
match `E.LFunction n` for every `n : ℕ`. -/
def IsModular (E : WeierstrassCurve ℚ) : Prop :=
  ∃ (N : ℕ) (_ : NeZero N) (f : HeckeRing.GL2.Newform N 2),
    f.χ = 1 ∧ ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)

/-- Unfolding characterization of `WeierstrassCurve.IsModular`. -/
@[simp, grind =]
theorem isModular_iff (E : WeierstrassCurve ℚ) :
    E.IsModular ↔
      ∃ (N : ℕ) (_ : NeZero N) (f : HeckeRing.GL2.Newform N 2),
        f.χ = 1 ∧ ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ) :=
  Iff.rfl

/-- **Strong multiplicity one for modular elliptic curves (under standard Lean axioms)**: if two
weight-`2` trivial-nebentypus newforms `f` and `g` of levels `N` and `M` both have Fourier
coefficients matching `E.LFunction`, then they have the same level `N = M` and the same underlying
cusp form on `ℍ`. -/
theorem newform_level_eq_and_coe_eq_of_qExpansion_coeff_eq_LFunction
    {E : WeierstrassCurve ℚ} {N M : ℕ} [NeZero N] [NeZero M]
    {f : HeckeRing.GL2.Newform N 2} {g : HeckeRing.GL2.Newform M 2}
    (hfχ : f.χ = 1) (hgχ : g.χ = 1)
    (hf : ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ))
    (hg : ∀ n : ℕ, (qExpansion 1 g.toCuspForm).coeff n = (E.LFunction n : ℂ)) :
    N = M ∧ (f.toCuspForm : ℍ → ℂ) = g.toCuspForm := by
  refine HeckeRing.GL2.Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq f g
    (S := ∅) ?_ fun p hp hpN hpM _ ↦ ?_
  · rw [hfχ, hgχ]
    rfl
  · rw [← f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN,
      ← g.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpM]
    exact (hf p).trans (hg p).symm

/-- **Rationality of the coefficient field (under standard Lean axioms)**: any weight-`2` newform
whose Fourier coefficients match `E.LFunction` has coefficient field equal to `ℚ` (`⊥`). -/
theorem coefficientField_eq_bot_of_qExpansion_coeff_eq_LFunction
    {E : WeierstrassCurve ℚ} {N : ℕ} [NeZero N] {f : HeckeRing.GL2.Newform N 2}
    (hf : ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)) :
    TauCeti.CoefficientField f = ⊥ := by
  refine eq_bot_iff.mpr ((TauCeti.CoefficientField_le_iff f ⊥).mpr fun n ↦ ?_)
  rw [hf (n : ℕ)]
  exact intCast_mem (⊥ : IntermediateField ℚ ℂ) (E.LFunction (n : ℕ))

/-! ### Base-Case Witnesses (Under Standard Lean Axioms) -/

/-- The first Dirichlet coefficient of `E.LFunction` is `1` for every Weierstrass curve `E`
over `ℚ`. -/
theorem LFunction_one (E : WeierstrassCurve ℚ) : E.LFunction 1 = 1 :=
  E.isMultiplicative_LFunction.1

/-- The curve `Y² + Y = X³` (`j = 0`) is an elliptic curve over `ℚ`. -/
theorem isElliptic_ofJ0_rat : (WeierstrassCurve.ofJ0 ℚ).IsElliptic := by
  rw [isElliptic_iff, ofJ0_Δ]
  norm_num

/-- The curve `Y² = X³ + X` (`j = 1728`) is an elliptic curve over `ℚ`. -/
theorem isElliptic_ofJ1728_rat : (WeierstrassCurve.ofJ1728 ℚ).IsElliptic := by
  rw [isElliptic_iff, ofJ1728_Δ]
  norm_num

/-- The modular elliptic curve `X₀(11)` of minimal conductor `11`, given by the Weierstrass model
`Y² + Y = X³ - X² - 10X - 20`. -/
def conductor11 : WeierstrassCurve ℚ :=
  ⟨0, -1, 1, -10, -20⟩

/-- Unfolding definition of `WeierstrassCurve.conductor11`. -/
theorem conductor11_def : conductor11 = ⟨0, -1, 1, -10, -20⟩ := by rfl

/-- The discriminant of `WeierstrassCurve.conductor11` is `-161051 = -11⁵`. -/
@[simp]
theorem conductor11_Δ : conductor11.Δ = -161051 := by
  rw [conductor11, Δ, b₂, b₄, b₆, b₈]
  norm_num

/-- The invariant `c₄` of `WeierstrassCurve.conductor11` is `496`. -/
@[simp]
theorem conductor11_c₄ : conductor11.c₄ = 496 := by
  rw [conductor11, c₄, b₂, b₄]
  norm_num

/-- `WeierstrassCurve.conductor11` is an elliptic curve over `ℚ`. -/
theorem isElliptic_conductor11 : conductor11.IsElliptic := by
  rw [isElliptic_iff, conductor11_Δ]
  norm_num

/-! ### Sharpness and Hypothesis-Necessity Counterexamples (Under Standard Lean Axioms) -/

/-- The singular cuspidal cubic `Y² = X³` over `ℚ`, demonstrating that `[E.IsElliptic]` is
essential in `WeierstrassCurve.isModular`. -/
def cuspidalCubic : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, 0, 0⟩

/-- Unfolding definition of `WeierstrassCurve.cuspidalCubic`. -/
theorem cuspidalCubic_def : cuspidalCubic = ⟨0, 0, 0, 0, 0⟩ := by rfl

/-- The discriminant of `WeierstrassCurve.cuspidalCubic` is `0`. -/
@[simp]
theorem cuspidalCubic_Δ : cuspidalCubic.Δ = 0 := by
  rw [cuspidalCubic, Δ, b₂, b₄, b₆, b₈]
  norm_num

/-- The invariant `c₄` of `WeierstrassCurve.cuspidalCubic` is `0`. -/
@[simp]
theorem cuspidalCubic_c₄ : cuspidalCubic.c₄ = 0 := by
  rw [cuspidalCubic, c₄, b₂, b₄]
  norm_num

/-- The cuspidal cubic `Y² = X³` is not an elliptic curve over `ℚ`. -/
theorem not_isElliptic_cuspidalCubic : ¬ cuspidalCubic.IsElliptic := by
  rw [isElliptic_iff, cuspidalCubic_Δ]
  exact not_isUnit_zero

private lemma localEulerFactor_cuspidalCubic_eq_one
    (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    (cuspidalCubic.baseChange (p.adicCompletion ℚ)).localEulerFactor
      (p.adicCompletionIntegers ℚ) = 1 := by
  set K := p.adicCompletion ℚ
  set R := p.adicCompletionIntegers ℚ
  set W := cuspidalCubic.baseChange K
  set W' := W.minimal R
  have hWΔ : W.Δ = 0 := by
    simp [W, baseChange]
  have hWc₄ : W.c₄ = 0 := by
    simp [W, baseChange]
  have hW'Δ : W'.Δ = 0 := by
    rw [show W' = (W.exists_isMinimal R).choose • W from rfl, variableChange_Δ, hWΔ, mul_zero]
  have hW'c₄ : W'.c₄ = 0 := by
    rw [show W' = (W.exists_isMinimal R).choose • W from rfl, variableChange_c₄, hWc₄, mul_zero]
  have hnotGood : ¬ W'.HasGoodReduction R := fun h ↦ by
    have hval := h.goodReduction
    rw [hW'Δ, map_zero] at hval
    exact zero_ne_one hval
  have hnotMul : ¬ W'.HasMultiplicativeReduction R := fun h ↦ by
    have hval := h.multiplicativeReduction
    rw [hW'c₄, map_zero] at hval
    exact zero_ne_one hval
  have hnotSplit : ¬ W'.HasSplitMultiplicativeReduction R := fun h ↦
    hnotMul h.toHasMultiplicativeReduction
  have hpoly : W.localPolynomial R = 1 := by
    simp [localPolynomial, W', hnotGood, hnotSplit, hnotMul]
  have hps : W.localPowerSeries R = 1 := by
    rw [localPowerSeries, hpoly, Polynomial.coe_one]
    have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit 1 1 = 1 :=
      PowerSeries.mul_invOfUnit 1 1 (by simp)
    simpa using hmul
  rw [localEulerFactor, hps, map_one]

/-- Every local Euler factor of `cuspidalCubic` is trivial (`1`), so its global `L`-function is
the identity arithmetic function `1`. -/
@[simp]
theorem LFunction_cuspidalCubic : cuspidalCubic.LFunction = 1 := by
  have hfac :
      (fun p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) ↦
        (cuspidalCubic.baseChange (p.adicCompletion ℚ)).localEulerFactor
          (p.adicCompletionIntegers ℚ)) = fun _ ↦ 1 :=
    funext localEulerFactor_cuspidalCubic_eq_one
  rw [LFunction, hfac]
  ext n
  have ht := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo
    (ι := IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (R := ℤ) (fun _ ↦ 1) (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl) n
  have ht' : ∀ᶠ (_ : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)))
      in Filter.atTop,
      (1 : ArithmeticFunction ℤ) n =
        ArithmeticFunction.eulerProduct
          (fun _ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) ↦
            (1 : ArithmeticFunction ℤ)) n := by
    simpa using ht
  exact (Filter.eventually_const.mp ht').symm

/-- No normalized Hecke eigenform of any positive level `N` and integer weight `k` has Fourier
coefficients matching `cuspidalCubic.LFunction`: at any prime `p > N`, the Hecke recurrence gives
`a_{p^2} = a_p^2 - χ(p) p^{k-1}`, contradicting `cuspidalCubic.LFunction = 1` since
`χ(p) p^{k-1} ≠ 0`. -/
theorem not_exists_eigenform_qExpansion_coeff_eq_LFunction_cuspidalCubic
    {N : ℕ} [NeZero N] {k : ℤ} (f : HeckeRing.GL2.Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) :
    ¬ ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (cuspidalCubic.LFunction n : ℂ) := by
  intro hf
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have hpN : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr fun h ↦ by
    have hle : p ≤ N := Nat.le_of_dvd (NeZero.pos N) h
    omega
  have hrec := f.toEigenformAwayFromLevel.qExpansion_coeff_prime_pow_add_two (by simpa using h₁)
    (p := ⟨p, hp.pos⟩) hp hpN 0
  have hp_ne_one : p ≠ 1 := hp.ne_one
  have hp2_ne_one : p ^ 2 ≠ 1 := by
    have : 2 ≤ p := hp.two_le
    nlinarith
  have hap : (qExpansion 1 f.toCuspForm).coeff p = 0 := by
    rw [hf p, LFunction_cuspidalCubic, ArithmeticFunction.one_apply_ne hp_ne_one]
    simp
  have hap2 : (qExpansion 1 f.toCuspForm).coeff (p ^ 2) = 0 := by
    rw [hf (p ^ 2), LFunction_cuspidalCubic, ArithmeticFunction.one_apply_ne hp2_ne_one]
    simp
  simp only [HeckeRing.GL2.Eigenform.toEigenformAwayFromLevel_toCuspForm,
    HeckeRing.GL2.Eigenform.toEigenformAwayFromLevel_χ, PNat.mk_coe, zero_add, pow_one, pow_zero,
    h₁, mul_one, hap, hap2, zero_mul, zero_sub] at hrec
  have hχ : ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hpz : (p : ℂ) ^ (k - 1) ≠ 0 := zpow_ne_zero (k - 1) (Nat.cast_ne_zero.mpr hp.ne_zero)
  exact mul_ne_zero hχ hpz (neg_eq_zero.mp hrec.symm)

/-- The singular cuspidal cubic `Y² = X³` is not modular: by
`WeierstrassCurve.not_exists_eigenform_qExpansion_coeff_eq_LFunction_cuspidalCubic`, no normalized
Hecke eigenform of any level or weight can match `cuspidalCubic.LFunction`. -/
theorem not_isModular_cuspidalCubic : ¬ cuspidalCubic.IsModular := by
  rintro ⟨N, hN, f, -, hf⟩
  exact not_exists_eigenform_qExpansion_coeff_eq_LFunction_cuspidalCubic f.toEigenform
    (by rw [f.toEigenform_toCuspForm]; exact f.isNorm) (by simpa using hf)

/-- No Weierstrass curve over `ℚ` can match a level-`1`, weight-`2` newform, showing that the
lower bound `2 ≤ N` on the modular level is sharp. -/
theorem not_exists_newform_level_one_weight_two (E : WeierstrassCurve ℚ) :
    ¬ ∃ f : HeckeRing.GL2.Newform 1 2,
        f.χ = 1 ∧ ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ) :=
  fun ⟨f, _⟩ ↦ HeckeRing.GL2.isEmpty_newform_one_two.false f

end WeierstrassCurve
