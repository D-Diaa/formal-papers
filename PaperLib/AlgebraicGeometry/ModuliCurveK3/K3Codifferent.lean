module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.RingTheory.Regular.LinearMap
public import TauCeti.RingTheory.RegularLocalRing.DimensionTwo

import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Trace Codifferent and Rank-One Freeness in Regular Local Rings of Dimension ≤ 2

Pure commutative algebra backing the relative dualizing invertible sheaf `ω_{S/Y}` for a finite
morphism of regular integral surfaces in characteristic zero.

## Main declarations

- `AlgebraicGeometry.K3Projective.codiffSubmodule`: the trace codifferent `{f ∈ E | ∀ b ∈ B,
  Tr_{E/F}(b f) ∈ R}` as a `B`-submodule of `E = Frac(B)`.
- `AlgebraicGeometry.K3Projective.codiffEquivDual`: canonical `R`-linear isomorphism
  `codiff(B, R) ≃ₗ[R] (B →ₗ[R] R)`.
- `AlgebraicGeometry.K3Projective.mem_codiff_localization_iff`: compatibility of the trace
  codifferent with localization at a submonoid of `R`.
- `AlgebraicGeometry.K3Projective.exists_basis_fin_one_of_submodule_fractionRing`: rank-one
  freeness criterion over a regular local ring of Krull dimension at most `2`.
- `AlgebraicGeometry.K3Projective.nonempty_basis_fin_one_codiff_atPrime`: local freeness of rank
  `1` of the localized trace codifferent at any prime `p` of `B` over a regular local ring of
  Krull dimension at most `2`.
-/

@[expose] public section

open TauCeti

universe u

namespace AlgebraicGeometry.K3Projective

noncomputable section

/-! ### 1. Pure Algebra of the Trace Codifferent -/

/-- The trace codifferent `codiff(B, R) = {f ∈ E | ∀ b ∈ B, Tr_{E/F}(b f) ∈ R}` as a
`B`-submodule of `E`. -/
def codiffSubmodule (R B F E : Type u) [CommRing R] [CommRing B] [Field F] [Field E]
    [Algebra R F] [Algebra B E] [Algebra F E] : Submodule B E where
  carrier := {f : E | ∀ b : B, Algebra.trace F E (algebraMap B E b * f) ∈ (algebraMap R F).range}
  zero_mem' b := by
    rw [mul_zero, map_zero]
    exact ⟨0, map_zero _⟩
  add_mem' {f g} hf hg b := by
    rw [mul_add, map_add]
    obtain ⟨r₁, hr₁⟩ := hf b
    obtain ⟨r₂, hr₂⟩ := hg b
    exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂]⟩
  smul_mem' c {f} hf b := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
    exact hf (b * c)

@[simp]
lemma mem_codiffSubmodule {R B F E : Type u} [CommRing R] [CommRing B] [Field F] [Field E]
    [Algebra R F] [Algebra B E] [Algebra F E] {f : E} :
    f ∈ codiffSubmodule R B F E ↔
      ∀ b : B, Algebra.trace F E (algebraMap B E b * f) ∈ (algebraMap R F).range :=
  Iff.rfl

section CodifferentAlgebra

variable {R B F E : Type u} [CommRing R] [CommRing B] [IsDomain R] [IsDomain B]
  [Field F] [Field E] [Algebra R B] [Algebra R F] [Algebra B E] [Algebra R E] [Algebra F E]
  [IsScalarTower R F E] [IsScalarTower R B E]
  [IsFractionRing R F] [IsFractionRing B E]

/-- In a finite extension of integral domains `R ↪ B`, every nonzero element `s ∈ B` divides a
nonzero element of `R`. -/
theorem exists_mul_mem_range_of_isIntegral
    {s : B} (hs : IsIntegral R s) (hs0 : s ≠ 0) :
    ∃ (t : B) (r : R), r ≠ 0 ∧ s * t = algebraMap R B r := by
  classical
  obtain ⟨p, hpmonic, hpeval⟩ := hs
  have hp0 : p ≠ 0 := hpmonic.ne_zero
  let k : ℕ := p.natTrailingDegree
  have hpk : p = Polynomial.X ^ k * (Polynomial.divX^[k] p) := by
    have haux : ∀ n : ℕ, ∀ f : Polynomial R, n ≤ f.natTrailingDegree →
        f = Polynomial.X ^ n * (Polynomial.divX^[n] f) := by
      intro n
      induction n with
      | zero => intro f _; simp
      | succ n ih =>
        intro f hn
        have hf0 : f.coeff 0 = 0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
        have hdiv : f = Polynomial.X * f.divX := by
          have := Polynomial.X_mul_divX_add f
          rw [hf0, map_zero, add_zero] at this
          exact this.symm
        have htd : n ≤ f.divX.natTrailingDegree := by
          by_cases hfd : f.divX = 0
          · rw [hfd, mul_zero] at hdiv
            rw [hdiv] at hn
            simp at hn
          · have h1 : f.natTrailingDegree = f.divX.natTrailingDegree + 1 := by
              conv_lhs => rw [hdiv]
              rw [Polynomial.natTrailingDegree_mul Polynomial.X_ne_zero hfd,
                Polynomial.natTrailingDegree_X, add_comm]
            omega
        have hstep := ih f.divX htd
        rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ← hstep]
        exact hdiv
    exact haux k p le_rfl
  let q' : Polynomial R := Polynomial.divX^[k] p
  have hq0 : q'.coeff 0 ≠ 0 := by
    intro h0
    have hpk0 : p.coeff k = 0 := by
      have h1 : p.coeff k = (Polynomial.X ^ k * q').coeff (0 + k) := by
        rw [zero_add]
        exact congrArg (fun f ↦ f.coeff k) hpk
      rw [h1, Polynomial.coeff_X_pow_mul]
      exact h0
    exact Polynomial.trailingCoeff_ne_zero.mpr hp0 hpk0
  have hqeval : Polynomial.aeval s q' = 0 := by
    have h := congrArg (Polynomial.aeval s) hpk
    rw [Polynomial.aeval_def, hpeval, map_mul, map_pow, Polynomial.aeval_X] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero k hs0)
  have hqsplit : q' = Polynomial.X * q'.divX + Polynomial.C (q'.coeff 0) :=
    (Polynomial.X_mul_divX_add q').symm
  have hrel := congrArg (Polynomial.aeval s) hqsplit
  rw [hqeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hrel
  refine ⟨-Polynomial.aeval s q'.divX, q'.coeff 0, hq0, ?_⟩
  rw [mul_neg]
  have h := eq_neg_of_add_eq_zero_left hrel.symm
  rwa [← neg_eq_iff_eq_neg] at h

/-- If `B` is finite over `R` (with `R ↪ B` integral domains), every element of `Frac(B)` is a
ratio `b / r` with `b ∈ B` and `r ∈ R \ {0}`. -/
theorem exists_eq_div_algebraMap_of_finite [Module.Finite R B]
    (hinj : Function.Injective (algebraMap R B)) (x : E) :
    ∃ (b : B) (r : R), r ≠ 0 ∧ x = algebraMap B E b / algebraMap R E r := by
  obtain ⟨⟨a, s⟩, hsx⟩ := IsLocalization.surj (nonZeroDivisors B) x
  have hs0 : (s : B) ≠ 0 := nonZeroDivisors.ne_zero s.2
  obtain ⟨t, r, hr0, hst⟩ := exists_mul_mem_range_of_isIntegral (R := R)
    (Algebra.IsIntegral.isIntegral (R := R) (s : B)) hs0
  refine ⟨a * t, r, hr0, ?_⟩
  have hrE : algebraMap R E r ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R B E]
    exact (map_ne_zero_iff (algebraMap B E) (IsFractionRing.injective B E)).mpr
      ((map_ne_zero_iff (algebraMap R B) hinj).mpr hr0)
  rw [eq_div_iff hrE]
  have hstE : algebraMap B E (s : B) * algebraMap B E t = algebraMap R E r := by
    rw [← map_mul, hst, IsScalarTower.algebraMap_apply R B E]
  rw [← hstE, ← mul_assoc, hsx, map_mul]

omit [IsFractionRing R F] in
/-- The fraction-field extension `Frac(B) / Frac(R)` of a finite extension of integral domains
`R ↪ B` is finite-dimensional. -/
theorem finiteDimensional_fractionRing_of_finite [Module.Finite R B]
    (hinj : Function.Injective (algebraMap R B)) : FiniteDimensional F E := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := B)
  refine Module.Finite.of_fg_top ?_
  refine ⟨S.image (algebraMap B E), top_unique fun x hx ↦ ?_⟩
  clear hx
  obtain ⟨b, r, hr0, rfl⟩ := exists_eq_div_algebraMap_of_finite (R := R) (B := B) hinj x
  have hb : b ∈ Submodule.span R (S : Set B) := by rw [hS]; trivial
  have hbE : algebraMap B E b ∈
      Submodule.span F ((S.image (algebraMap B E) : Finset E) : Set E) := by
    induction hb using Submodule.span_induction with
    | mem y hy =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ ihy ihz => rw [map_add]; exact Submodule.add_mem _ ihy ihz
    | smul c y _ ihy =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R B E,
        IsScalarTower.algebraMap_apply R F E, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ihy
  have hdiv : algebraMap B E b / algebraMap R E r =
      (algebraMap R F r)⁻¹ • algebraMap B E b := by
    rw [Algebra.smul_def, map_inv₀, ← IsScalarTower.algebraMap_apply R F E, div_eq_inv_mul]
  rw [hdiv]
  exact Submodule.smul_mem _ _ hbE

/-- Underlying `R`-linear functional `B →ₗ[R] R` attached to an element of `codiff(B, R)`. -/
def codiffDualFun (f : codiffSubmodule R B F E) : B →ₗ[R] R where
  toFun b := Classical.choose (f.2 b)
  map_add' b₁ b₂ := IsFractionRing.injective R F <| by
    have h12 : algebraMap R F (Classical.choose (f.2 (b₁ + b₂))) =
        Algebra.trace F E (algebraMap B E (b₁ + b₂) * f.1) :=
      Classical.choose_spec (f.2 (b₁ + b₂))
    have h1 : algebraMap R F (Classical.choose (f.2 b₁)) =
        Algebra.trace F E (algebraMap B E b₁ * f.1) := Classical.choose_spec (f.2 b₁)
    have h2 : algebraMap R F (Classical.choose (f.2 b₂)) =
        Algebra.trace F E (algebraMap B E b₂ * f.1) := Classical.choose_spec (f.2 b₂)
    rw [RingHom.map_add (algebraMap R F), h12, h1, h2, RingHom.map_add (algebraMap B E),
      add_mul, map_add]
  map_smul' r b := IsFractionRing.injective R F <| by
    have hrb : algebraMap R F (Classical.choose (f.2 (r • b))) =
        Algebra.trace F E (algebraMap B E (r • b) * f.1) :=
      Classical.choose_spec (f.2 (r • b))
    have hb : algebraMap R F (Classical.choose (f.2 b)) =
        Algebra.trace F E (algebraMap B E b * f.1) := Classical.choose_spec (f.2 b)
    simp only [RingHom.id_apply, smul_eq_mul, RingHom.map_mul (algebraMap R F)]
    rw [hrb, hb, Algebra.smul_def, RingHom.map_mul (algebraMap B E), mul_assoc,
      ← IsScalarTower.algebraMap_apply R B E, IsScalarTower.algebraMap_apply R F E,
      ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Canonical `R`-linear map `codiff(B, R) →ₗ[R] (B →ₗ[R] R)` sending `f` to `b ↦ Tr_{E/F}(b · f)`
(pulled back along the injective embedding `R ↪ F`). -/
def codiffToDual : codiffSubmodule R B F E →ₗ[R] (B →ₗ[R] R) where
  toFun := codiffDualFun (R := R) (B := B) (F := F) (E := E)
  map_add' f₁ f₂ := LinearMap.ext fun b ↦ IsFractionRing.injective R F <| by
    have h12 : algebraMap R F (codiffDualFun (R := R) (B := B) (F := F) (E := E) (f₁ + f₂) b) =
        Algebra.trace F E (algebraMap B E b * (f₁ + f₂).1) :=
      Classical.choose_spec ((f₁ + f₂).2 b)
    have h1 : algebraMap R F (codiffDualFun (R := R) (B := B) (F := F) (E := E) f₁ b) =
        Algebra.trace F E (algebraMap B E b * f₁.1) := Classical.choose_spec (f₁.2 b)
    have h2 : algebraMap R F (codiffDualFun (R := R) (B := B) (F := F) (E := E) f₂ b) =
        Algebra.trace F E (algebraMap B E b * f₂.1) := Classical.choose_spec (f₂.2 b)
    rw [LinearMap.add_apply, RingHom.map_add (algebraMap R F), h12, h1, h2, Submodule.coe_add,
      mul_add, map_add]
  map_smul' r f := LinearMap.ext fun b ↦ IsFractionRing.injective R F <| by
    have hrf : algebraMap R F (codiffDualFun (R := R) (B := B) (F := F) (E := E) (r • f) b) =
        Algebra.trace F E (algebraMap B E b * (r • f).1) :=
      Classical.choose_spec ((r • f).2 b)
    have hf : algebraMap R F (codiffDualFun (R := R) (B := B) (F := F) (E := E) f b) =
        Algebra.trace F E (algebraMap B E b * f.1) := Classical.choose_spec (f.2 b)
    rw [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, RingHom.map_mul (algebraMap R F),
      hrf, hf]
    have hcoe : (r • f).1 = algebraMap R F r • f.1 := by
      rw [Submodule.coe_smul_of_tower, Algebra.smul_def, Algebra.smul_def,
        IsScalarTower.algebraMap_apply R F E]
    rw [hcoe, mul_smul_comm, map_smul, smul_eq_mul]

omit [IsDomain R] [IsDomain B] [IsFractionRing B E] in
@[simp]
lemma codiffToDual_apply_algebraMap (f : codiffSubmodule R B F E) (b : B) :
    algebraMap R F (codiffToDual (R := R) (B := B) (F := F) (E := E) f b) =
      Algebra.trace F E (algebraMap B E b * f.1) :=
  Classical.choose_spec (f.2 b)

/-- Canonical `R`-linear equivalence `codiff(B, R) ≃ₗ[R] (B →ₗ[R] R)` induced by the
nondegenerate trace pairing `Tr_{E/F}` (for finite separable fraction-field extensions). -/
def codiffEquivDual [Module.Finite R B] [Algebra.IsSeparable F E]
    (hinj : Function.Injective (algebraMap R B)) :
    codiffSubmodule R B F E ≃ₗ[R] (B →ₗ[R] R) :=
  LinearEquiv.ofBijective (codiffToDual (R := R) (B := B) (F := F) (E := E)) <| by
    have _ : FiniteDimensional F E :=
      finiteDimensional_fractionRing_of_finite (R := R) (B := B) hinj
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ hEq
      apply Subtype.ext
      have htr : ∀ x : E, Algebra.traceForm F E x (f₁.1 - f₂.1) = 0 := by
        intro x
        obtain ⟨b, r, _, rfl⟩ := exists_eq_div_algebraMap_of_finite (R := R) (B := B) hinj x
        have hdiv : algebraMap B E b / algebraMap R E r =
            (algebraMap R F r)⁻¹ • algebraMap B E b := by
          rw [Algebra.smul_def, map_inv₀, ← IsScalarTower.algebraMap_apply R F E, div_eq_inv_mul]
        rw [hdiv, Algebra.traceForm_apply, smul_mul_assoc, map_smul, mul_sub, map_sub]
        have hfb := congrArg (fun g : B →ₗ[R] R ↦ algebraMap R F (g b)) hEq
        rw [codiffToDual_apply_algebraMap, codiffToDual_apply_algebraMap] at hfb
        rw [hfb, sub_self, smul_zero]
      have hnd := traceForm_nondegenerate F E
      exact sub_eq_zero.mp (hnd.2 (f₁.1 - f₂.1) htr)
    · intro φ
      let φE_fun (x : E) : F :=
        let h := exists_eq_div_algebraMap_of_finite (R := R) (B := B) hinj x
        algebraMap R F (φ h.choose) / algebraMap R F h.choose_spec.choose
      have hφE_eq : ∀ (b : B) (r : R) (hr : r ≠ 0),
          φE_fun (algebraMap B E b / algebraMap R E r) =
            algebraMap R F (φ b) / algebraMap R F r := by
        intro b r hr
        dsimp only [φE_fun]
        set h := exists_eq_div_algebraMap_of_finite (R := R) (B := B) hinj
          (algebraMap B E b / algebraMap R E r)
        set b' := h.choose
        set r' := h.choose_spec.choose
        have hr' : r' ≠ 0 := h.choose_spec.choose_spec.1
        have heq : algebraMap B E b / algebraMap R E r = algebraMap B E b' / algebraMap R E r' :=
          h.choose_spec.choose_spec.2
        have hrE : algebraMap R E r ≠ 0 := by
          rw [IsScalarTower.algebraMap_apply R B E]
          exact (map_ne_zero_iff (algebraMap B E) (IsFractionRing.injective B E)).mpr
            ((map_ne_zero_iff (algebraMap R B) hinj).mpr hr)
        have hr'E : algebraMap R E r' ≠ 0 := by
          rw [IsScalarTower.algebraMap_apply R B E]
          exact (map_ne_zero_iff (algebraMap B E) (IsFractionRing.injective B E)).mpr
            ((map_ne_zero_iff (algebraMap R B) hinj).mpr hr')
        have hcrossE : algebraMap B E b * algebraMap R E r' =
            algebraMap B E b' * algebraMap R E r := (div_eq_div_iff hrE hr'E).mp heq
        have hcrossB : r' • b = r • b' := IsFractionRing.injective B E <| by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
            ← IsScalarTower.algebraMap_apply R B E, ← IsScalarTower.algebraMap_apply R B E,
            mul_comm (algebraMap R E r'), mul_comm (algebraMap R E r)]
          exact hcrossE
        have hφcross : r' * φ b = r * φ b' := by
          have := congrArg φ hcrossB
          simpa [map_smul, smul_eq_mul] using this
        have hrF : algebraMap R F r ≠ 0 :=
          (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hr
        have hr'F : algebraMap R F r' ≠ 0 :=
          (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hr'
        rw [div_eq_div_iff hr'F hrF]
        calc algebraMap R F (φ b') * algebraMap R F r
            = algebraMap R F (r * φ b') := by rw [map_mul, mul_comm]
          _ = algebraMap R F (r' * φ b) := by rw [hφcross]
          _ = algebraMap R F (φ b) * algebraMap R F r' := by rw [map_mul, mul_comm]
      let φE : Module.Dual F E :=
        { toFun := φE_fun
          map_add' := fun x y ↦ by
            obtain ⟨b₁, r₁, hr₁, rfl⟩ :=
              exists_eq_div_algebraMap_of_finite (R := R) (B := B) hinj x
            obtain ⟨b₂, r₂, hr₂, rfl⟩ :=
              exists_eq_div_algebraMap_of_finite (R := R) (B := B) hinj y
            have hr₁E : algebraMap R E r₁ ≠ 0 := by
              rw [IsScalarTower.algebraMap_apply R B E]
              exact (map_ne_zero_iff (algebraMap B E) (IsFractionRing.injective B E)).mpr
                ((map_ne_zero_iff (algebraMap R B) hinj).mpr hr₁)
            have hr₂E : algebraMap R E r₂ ≠ 0 := by
              rw [IsScalarTower.algebraMap_apply R B E]
              exact (map_ne_zero_iff (algebraMap B E) (IsFractionRing.injective B E)).mpr
                ((map_ne_zero_iff (algebraMap R B) hinj).mpr hr₂)
            have hsum : algebraMap B E b₁ / algebraMap R E r₁ +
                algebraMap B E b₂ / algebraMap R E r₂ =
                algebraMap B E (r₂ • b₁ + r₁ • b₂) / algebraMap R E (r₁ * r₂) := by
              rw [div_add_div _ _ hr₁E hr₂E, map_add, Algebra.smul_def, Algebra.smul_def,
                map_mul, map_mul, map_mul, ← IsScalarTower.algebraMap_apply R B E,
                ← IsScalarTower.algebraMap_apply R B E]
              ring
            rw [hsum, hφE_eq _ _ (mul_ne_zero hr₁ hr₂), hφE_eq b₁ r₁ hr₁, hφE_eq b₂ r₂ hr₂]
            have hr₁F : algebraMap R F r₁ ≠ 0 :=
              (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hr₁
            have hr₂F : algebraMap R F r₂ ≠ 0 :=
              (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hr₂
            rw [div_add_div _ _ hr₁F hr₂F, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
              map_add, map_mul, map_mul, map_mul]
            ring
          map_smul' := fun c x ↦ by
            obtain ⟨⟨r₁, r₂⟩, hc⟩ := IsLocalization.surj (nonZeroDivisors R) c
            have hr₂0 : (r₂ : R) ≠ 0 := nonZeroDivisors.ne_zero r₂.2
            have hr₂F : algebraMap R F r₂ ≠ 0 :=
              (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hr₂0
            have hceq : c = algebraMap R F r₁ / algebraMap R F r₂ := (eq_div_iff hr₂F).mpr hc
            obtain ⟨b, r, hr, rfl⟩ :=
              exists_eq_div_algebraMap_of_finite (R := R) (B := B) hinj x
            have hprod : c • (algebraMap B E b / algebraMap R E r) =
                algebraMap B E (r₁ • b) / algebraMap R E (r₂ * r) := by
              rw [Algebra.smul_def, hceq, map_div₀, ← IsScalarTower.algebraMap_apply R F E,
                ← IsScalarTower.algebraMap_apply R F E, div_mul_div_comm, Algebra.smul_def, map_mul,
                ← IsScalarTower.algebraMap_apply R B E, map_mul]
            rw [RingHom.id_apply, hprod, hφE_eq _ _ (mul_ne_zero hr₂0 hr), hφE_eq b r hr, hceq,
              map_smul, smul_eq_mul, map_mul, map_mul, smul_eq_mul, div_mul_div_comm] }
      have hbij : Function.Bijective (Algebra.traceForm F E).flip := by
        have hinj' : Function.Injective (Algebra.traceForm F E).flip := by
          rw [injective_iff_map_eq_zero]
          intro f hf
          refine (traceForm_nondegenerate F E).2 f fun x ↦ ?_
          exact congrArg (fun g : Module.Dual F E ↦ g x) hf
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (Subspace.dual_finrank_eq.symm)).mp hinj' |> fun hsurj ↦ ⟨hinj', hsurj⟩
      obtain ⟨f, hf⟩ := hbij.2 φE
      have hfb : ∀ b : B, Algebra.trace F E (algebraMap B E b * f) = algebraMap R F (φ b) := by
        intro b
        have h1 := congrArg (fun g : Module.Dual F E ↦ g (algebraMap B E b)) hf
        have h2 : φE (algebraMap B E b) = algebraMap R F (φ b) := by
          have hb1 : algebraMap B E b = algebraMap B E b / algebraMap R E (1 : R) := by simp
          change φE_fun (algebraMap B E b) = _
          rw [hb1, hφE_eq b 1 one_ne_zero, map_one, div_one]
        exact h1.trans h2
      refine ⟨⟨f, fun b ↦ ⟨φ b, (hfb b).symm⟩⟩,
        LinearMap.ext fun b ↦ IsFractionRing.injective R F ?_⟩
      exact (codiffToDual_apply_algebraMap (R := R) (B := B) (F := F) (E := E) ⟨f, _⟩ b).trans
        (hfb b)

lemma codiffEquivDual_apply_algebraMap [Module.Finite R B] [Algebra.IsSeparable F E]
    (hinj : Function.Injective (algebraMap R B))
    (f : codiffSubmodule R B F E) (b : B) :
    algebraMap R F (codiffEquivDual hinj f b) = Algebra.trace F E (algebraMap B E b * f.1) :=
  codiffToDual_apply_algebraMap f b

lemma codiffEquivDual_smul [Module.Finite R B] [Algebra.IsSeparable F E]
    (hinj : Function.Injective (algebraMap R B))
    (c : B) (f : codiffSubmodule R B F E) (b : B) :
    codiffEquivDual hinj (c • f) b = codiffEquivDual hinj f (b * c) :=
  IsFractionRing.injective R F <| by
    rw [codiffEquivDual_apply_algebraMap, codiffEquivDual_apply_algebraMap,
      Submodule.coe_smul, Algebra.smul_def, ← mul_assoc, ← map_mul]

/-- The codifferent `codiff(B, R)` is a finite `R`-module (hence finite `B`-module) when `R` is
Noetherian and `B` is finite over `R`. -/
theorem codiff_finite [IsNoetherianRing R] [Module.Finite R B] [Algebra.IsSeparable F E]
    (hinj : Function.Injective (algebraMap R B)) :
    Module.Finite R (codiffSubmodule R B F E) ∧ Module.Finite B (codiffSubmodule R B F E) := by
  have hfinR : Module.Finite R (codiffSubmodule R B F E) :=
    Module.Finite.equiv (codiffEquivDual (R := R) (B := B) (F := F) (E := E) hinj).symm
  exact ⟨hfinR, Module.Finite.of_restrictScalars_finite R B (codiffSubmodule R B F E)⟩

/-- The codifferent `codiff(B, R)` is nonzero. -/
theorem exists_ne_zero_mem_codiff [Module.Finite R B] [Algebra.IsSeparable F E]
    (hinj : Function.Injective (algebraMap R B)) :
    ∃ f ∈ codiffSubmodule R B F E, f ≠ 0 := by
  have _ : FiniteDimensional F E := finiteDimensional_fractionRing_of_finite (R := R) (B := B) hinj
  have hnd := traceForm_nondegenerate F E
  obtain ⟨y, hy⟩ : ∃ y : E, Algebra.trace F E y ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : (1 : E) = 0 := hnd.1 1 fun x ↦ by
      rw [Algebra.traceForm_apply, one_mul]; exact h x
    exact one_ne_zero h1
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := B)
  have hden : ∀ b ∈ S, ∃ r : R, r ≠ 0 ∧
      algebraMap R F r * Algebra.trace F E (algebraMap B E b * y) ∈ (algebraMap R F).range := by
    intro b _
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R)
      (Algebra.trace F E (algebraMap B E b * y))
    exact ⟨s.1, nonZeroDivisors.ne_zero s.2, a, by rw [mul_comm, hs]⟩
  choose r hr0 hrmem using hden
  let d : R := ∏ b ∈ S.attach, r b.1 b.2
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ hr0 b.1 b.2
  have hdE : algebraMap R E d ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R B E]
    exact (map_ne_zero_iff (algebraMap B E) (IsFractionRing.injective B E)).mpr
      ((map_ne_zero_iff (algebraMap R B) hinj).mpr hd0)
  have hy0 : y ≠ 0 := fun h0 ↦ hy (by rw [h0, map_zero])
  refine ⟨algebraMap R E d * y, fun b ↦ ?_, mul_ne_zero hdE hy0⟩
  have hb : b ∈ Submodule.span R (S : Set B) := by rw [hS]; trivial
  induction hb using Submodule.span_induction with
  | mem u hu =>
    have hdvd : r u hu ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_attach S ⟨u, hu⟩)
    obtain ⟨q, hq⟩ := hdvd
    obtain ⟨a, ha⟩ := hrmem u hu
    refine ⟨q * a, ?_⟩
    calc algebraMap R F (q * a)
        = algebraMap R F q * (algebraMap R F (r u hu) *
            Algebra.trace F E (algebraMap B E u * y)) := by rw [map_mul, ha]
      _ = algebraMap R F d * Algebra.trace F E (algebraMap B E u * y) := by
            rw [← mul_assoc, ← map_mul, mul_comm q (r u hu), ← hq]
      _ = Algebra.trace F E (algebraMap R F d • (algebraMap B E u * y)) := by
            rw [map_smul, smul_eq_mul]
      _ = Algebra.trace F E (algebraMap B E u * (algebraMap R E d * y)) := by
            rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply R F E]; ring_nf
  | zero => rw [map_zero, zero_mul, map_zero]; exact ⟨0, map_zero _⟩
  | add u v _ _ ihu ihv =>
    rw [map_add, add_mul, map_add]
    obtain ⟨a₁, ha₁⟩ := ihu
    obtain ⟨a₂, ha₂⟩ := ihv
    exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]⟩
  | smul c u _ ihu =>
    obtain ⟨a, ha⟩ := ihu
    refine ⟨c * a, ?_⟩
    calc algebraMap R F (c * a)
        = algebraMap R F c * Algebra.trace F E (algebraMap B E u * (algebraMap R E d * y)) := by
            rw [map_mul, ha]
      _ = Algebra.trace F E (algebraMap R F c • (algebraMap B E u * (algebraMap R E d * y))) := by
            rw [map_smul, smul_eq_mul]
      _ = Algebra.trace F E (algebraMap B E (c • u) * (algebraMap R E d * y)) := by
            rw [Algebra.smul_def, Algebra.smul_def, RingHom.map_mul (algebraMap B E),
              ← IsScalarTower.algebraMap_apply R B E, ← IsScalarTower.algebraMap_apply R F E c,
              mul_assoc]

omit [IsDomain R] [IsDomain B] [IsFractionRing R F] [IsFractionRing B E] in
/-- **Localization of the trace codifferent**: if `R' = S₀⁻¹ R` and `B' = S₀⁻¹ B` inside `F, E`,
then `f ∈ codiff(B', R')` iff `s * f ∈ codiff(B, R)` for some `s ∈ S₀`. -/
theorem mem_codiff_localization_iff {R' B' : Type u} [CommRing R'] [CommRing B']
    [Algebra R R'] [Algebra B B'] [Algebra R' F] [Algebra B' E]
    [IsScalarTower R R' F] [IsScalarTower B B' E] [Module.Finite R B]
    (S₀ : Submonoid R) [IsLocalization S₀ R']
    [IsLocalization (S₀.map (algebraMap R B)) B'] (f : E) :
    f ∈ codiffSubmodule R' B' F E ↔
      ∃ s ∈ S₀, algebraMap R E s * f ∈ codiffSubmodule R B F E := by
  constructor
  · intro hf
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := B)
    have hden : ∀ b ∈ T, ∃ s ∈ S₀,
        algebraMap R F s * Algebra.trace F E (algebraMap B E b * f) ∈ (algebraMap R F).range := by
      intro b _
      obtain ⟨r', hr'⟩ := hf (algebraMap B B' b)
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S₀ r'
      refine ⟨s.1, s.2, a, ?_⟩
      rw [IsScalarTower.algebraMap_apply R R' F a, ← hs, map_mul, mul_comm (algebraMap R' F r'),
        hr', ← IsScalarTower.algebraMap_apply B B' E, ← IsScalarTower.algebraMap_apply R R' F]
    choose s hsS hsmem using hden
    let d : R := ∏ b ∈ T.attach, s b.1 b.2
    have hdS : d ∈ S₀ := S₀.prod_mem fun b _ ↦ hsS b.1 b.2
    refine ⟨d, hdS, fun b ↦ ?_⟩
    have hb : b ∈ Submodule.span R (T : Set B) := by rw [hT]; trivial
    induction hb using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun b : {x // x ∈ T} ↦ s b.1 b.2)
        (Finset.mem_attach T ⟨u, hu⟩)
      obtain ⟨a, ha⟩ := hsmem u hu
      refine ⟨q * a, ?_⟩
      calc algebraMap R F (q * a)
          = algebraMap R F q * (algebraMap R F (s u hu) *
              Algebra.trace F E (algebraMap B E u * f)) := by rw [map_mul, ha]
        _ = algebraMap R F d * Algebra.trace F E (algebraMap B E u * f) := by
              rw [← mul_assoc, ← map_mul, mul_comm q (s u hu), ← hq]
        _ = Algebra.trace F E (algebraMap R F d • (algebraMap B E u * f)) := by
              rw [map_smul, smul_eq_mul]
        _ = Algebra.trace F E (algebraMap B E u * (algebraMap R E d * f)) := by
              rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply R F E]; ring_nf
    | zero => rw [map_zero, zero_mul, map_zero]; exact ⟨0, map_zero _⟩
    | add u v _ _ ihu ihv =>
      rw [map_add, add_mul, map_add]
      obtain ⟨a₁, ha₁⟩ := ihu
      obtain ⟨a₂, ha₂⟩ := ihv
      exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]⟩
    | smul c u _ ihu =>
      obtain ⟨a, ha⟩ := ihu
      refine ⟨c * a, ?_⟩
      calc algebraMap R F (c * a)
          = algebraMap R F c * Algebra.trace F E (algebraMap B E u * (algebraMap R E d * f)) := by
              rw [map_mul, ha]
        _ = Algebra.trace F E (algebraMap R F c • (algebraMap B E u * (algebraMap R E d * f))) := by
              rw [map_smul, smul_eq_mul]
        _ = Algebra.trace F E (algebraMap B E (c • u) * (algebraMap R E d * f)) := by
              rw [Algebra.smul_def, Algebra.smul_def, RingHom.map_mul (algebraMap B E),
                ← IsScalarTower.algebraMap_apply R B E, ← IsScalarTower.algebraMap_apply R F E c,
                mul_assoc]
  · rintro ⟨s, hsS, hsf⟩ b'
    obtain ⟨⟨b, ⟨t_b, t, htS, rfl⟩⟩, htb⟩ := IsLocalization.surj (S₀.map (algebraMap R B)) b'
    obtain ⟨a, ha⟩ := hsf b
    have hs_u : IsUnit (algebraMap R R' s) := IsLocalization.map_units R' ⟨s, hsS⟩
    have ht_u : IsUnit (algebraMap R R' t) := IsLocalization.map_units R' ⟨t, htS⟩
    have hsF0 : algebraMap R F s ≠ 0 := by
      have : IsUnit (algebraMap R F s) := by
        rw [IsScalarTower.algebraMap_apply R R' F]; exact hs_u.map _
      exact this.ne_zero
    have htF0 : algebraMap R F t ≠ 0 := by
      have : IsUnit (algebraMap R F t) := by
        rw [IsScalarTower.algebraMap_apply R R' F]; exact ht_u.map _
      exact this.ne_zero
    obtain ⟨us, hus⟩ := hs_u
    obtain ⟨ut, hut⟩ := ht_u
    refine ⟨(us⁻¹ : R'ˣ).1 * (ut⁻¹ : R'ˣ).1 * algebraMap R R' a, ?_⟩
    have htbE : algebraMap B' E b' * algebraMap R E t = algebraMap B E b := by
      have h := congrArg (algebraMap B' E) htb
      simpa only [map_mul, ← IsScalarTower.algebraMap_apply B B' E,
        ← IsScalarTower.algebraMap_apply R B E] using h
    apply mul_left_cancel₀ (mul_ne_zero hsF0 htF0)
    have hlhs : algebraMap R F s * algebraMap R F t *
        algebraMap R' F ((us⁻¹ : R'ˣ).1 * (ut⁻¹ : R'ˣ).1 * algebraMap R R' a) =
        algebraMap R F a := by
      rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply R R' F a,
        IsScalarTower.algebraMap_apply R R' F s, IsScalarTower.algebraMap_apply R R' F t,
        ← hus, ← hut]
      calc algebraMap R' F us.1 * algebraMap R' F ut.1 *
            (algebraMap R' F (us⁻¹ : R'ˣ).1 * algebraMap R' F (ut⁻¹ : R'ˣ).1 * algebraMap R F a)
          = algebraMap R' F (us.1 * (us⁻¹ : R'ˣ).1) *
            algebraMap R' F (ut.1 * (ut⁻¹ : R'ˣ).1) * algebraMap R F a := by
              rw [map_mul, map_mul]; ring
        _ = algebraMap R F a := by simp
    rw [hlhs, ha]
    have hrhs : algebraMap R F s * algebraMap R F t *
        Algebra.trace F E (algebraMap B' E b' * f) =
        Algebra.trace F E (algebraMap B E b * (algebraMap R E s * f)) := by
      rw [mul_assoc, ← smul_eq_mul (algebraMap R F t), ← smul_eq_mul (algebraMap R F s),
        ← map_smul, ← map_smul, Algebra.smul_def, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply R F E s, ← IsScalarTower.algebraMap_apply R F E t]
      congr 1
      calc algebraMap R E s * (algebraMap R E t * (algebraMap B' E b' * f))
          = (algebraMap B' E b' * algebraMap R E t) * (algebraMap R E s * f) := by ring
        _ = algebraMap B E b * (algebraMap R E s * f) := by rw [htbE]
    exact hrhs.symm

end CodifferentAlgebra

/-! ### 2. Weakly Regular Pairs and Rank-One Freeness in Regular Local Rings of Dimension ≤ 2 -/

section StalkInvertibilityAlgebra

open RingTheory.Sequence
open scoped Pointwise

private lemma isSMulRegular_quotSMulTop_iff {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {x y : A} :
    IsSMulRegular (QuotSMulTop x M) y ↔
      ∀ m c : M, y • m = x • c → m ∈ x • (⊤ : Submodule A M) := by
  constructor
  · intro h m c hmc
    have hq : y • (Submodule.Quotient.mk m : QuotSMulTop x M) = y • 0 := by
      rw [smul_zero, ← Submodule.Quotient.mk_smul, hmc, Submodule.Quotient.mk_eq_zero]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨c, Submodule.mem_top, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp (h hq)
  · intro h q₁ q₂ hq
    obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    have hsub : Submodule.Quotient.mk (p := x • (⊤ : Submodule A M)) (y • (m₁ - m₂)) = 0 := by
      rw [smul_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_smul]
      exact sub_eq_zero.mpr hq
    obtain ⟨c, -, hc⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hsub)
    exact (Submodule.Quotient.eq _).mpr (h (m₁ - m₂) c hc.symm)

/-- If `[x, y]` is weakly regular on `M`, then `[x ^ k, y ^ l]` is weakly regular on `M` for all
`k, l : ℕ`. -/
theorem isWeaklyRegular_pair_pow {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {x y : A} (hxy : IsWeaklyRegular M [x, y]) (k l : ℕ) :
    IsWeaklyRegular M [x ^ k, y ^ l] := by
  obtain ⟨hx, hy'⟩ := (isWeaklyRegular_cons_iff M x [y]).mp hxy
  have hy : IsSMulRegular (QuotSMulTop x M) y := (isWeaklyRegular_singleton_iff _ _).mp hy'
  have hyk : ∀ n : ℕ, IsSMulRegular (QuotSMulTop (x ^ n) M) y := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      intro a b _
      have htop : (1 : A) • (⊤ : Submodule A M) = ⊤ := by simp
      have _ : Subsingleton (QuotSMulTop (1 : A) M) :=
        Submodule.Quotient.subsingleton_iff.mpr htop
      exact Subsingleton.elim a b
    | succ n ih =>
      rw [isSMulRegular_quotSMulTop_iff]
      intro m c hc
      rw [pow_succ', mul_smul] at hc
      have hm1 : m ∈ x • (⊤ : Submodule A M) :=
        (isSMulRegular_quotSMulTop_iff.mp hy) m (x ^ n • c) hc
      obtain ⟨m', -, hm'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm1
      have hcancel : y • m' = x ^ n • c := hx (by
        change x • (y • m') = x • (x ^ n • c)
        rw [smul_comm, hm', hc])
      have hm'n : m' ∈ x ^ n • (⊤ : Submodule A M) :=
        (isSMulRegular_quotSMulTop_iff.mp ih) m' c hcancel
      obtain ⟨m'', -, hm''⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm'n
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨m'', Submodule.mem_top, by rw [pow_succ', mul_smul, hm'', hm']⟩
  exact (isWeaklyRegular_cons_iff M (x ^ k) [y ^ l]).mpr
    ⟨hx.pow k, (isWeaklyRegular_singleton_iff _ _).mpr ((hyk k).pow l)⟩

/-- Localization of a module preserves weak regularity of a pair `[x, y]`. -/
theorem isWeaklyRegular_pair_of_isLocalizedModule {B A M M' : Type*}
    [CommRing B] [CommRing A] [Algebra B A]
    [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B M'] [Module A M']
    [IsScalarTower B A M'] (S : Submonoid B) [IsLocalization S A]
    (f : M →ₗ[B] M') [IsLocalizedModule S f] {x y : B} (hxy : IsWeaklyRegular M [x, y]) :
    IsWeaklyRegular M' [algebraMap B A x, algebraMap B A y] := by
  obtain ⟨hx, hy'⟩ := (isWeaklyRegular_cons_iff M x [y]).mp hxy
  have hy : IsSMulRegular (QuotSMulTop x M) y := (isWeaklyRegular_singleton_iff _ _).mp hy'
  refine (isWeaklyRegular_cons_iff M' (algebraMap B A x) [algebraMap B A y]).mpr ⟨?_, ?_⟩
  · intro m₁ m₂ heq
    change algebraMap B A x • m₁ = algebraMap B A x • m₂ at heq
    obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalizedModule.surj S f m₁
    obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalizedModule.surj S f m₂
    change s₁.1 • m₁ = f a₁ at h₁
    change s₂.1 • m₂ = f a₂ at h₂
    rw [← algebraMap_smul A s₁.1 m₁] at h₁
    rw [← algebraMap_smul A s₂.1 m₂] at h₂
    have hf : f (x • (s₂.1 • a₁)) = f (x • (s₁.1 • a₂)) := by
      rw [map_smul, map_smul, map_smul, map_smul,
        ← algebraMap_smul A x, ← algebraMap_smul A x,
        ← algebraMap_smul A s₂.1, ← algebraMap_smul A s₁.1, ← h₁, ← h₂]
      calc algebraMap B A x • algebraMap B A s₂.1 • (algebraMap B A s₁.1 • m₁)
          = algebraMap B A s₁.1 • algebraMap B A s₂.1 • (algebraMap B A x • m₁) := by
              rw [smul_comm (algebraMap B A x), smul_comm (algebraMap B A x),
                smul_comm (algebraMap B A s₂.1)]
        _ = algebraMap B A s₁.1 • algebraMap B A s₂.1 • (algebraMap B A x • m₂) := by rw [heq]
        _ = algebraMap B A x • algebraMap B A s₁.1 • (algebraMap B A s₂.1 • m₂) := by
              rw [smul_comm (algebraMap B A x), smul_comm (algebraMap B A x)]
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := f) hf
    change t.1 • (x • (s₂.1 • a₁)) = t.1 • (x • (s₁.1 • a₂)) at ht
    have hxt : t.1 • (s₂.1 • a₁) = t.1 • (s₁.1 • a₂) := hx (by
      change x • (t.1 • (s₂.1 • a₁)) = x • (t.1 • (s₁.1 • a₂))
      rw [smul_comm x t.1, smul_comm x t.1]; exact ht)
    have hfm : algebraMap B A (t.1 * s₁.1 * s₂.1) • m₁ =
        algebraMap B A (t.1 * s₁.1 * s₂.1) • m₂ := by
      have h' := congrArg f hxt
      rw [map_smul, map_smul, map_smul, map_smul,
        ← algebraMap_smul A t.1, ← algebraMap_smul A t.1,
        ← algebraMap_smul A s₂.1, ← algebraMap_smul A s₁.1] at h'
      calc algebraMap B A (t.1 * s₁.1 * s₂.1) • m₁
          = algebraMap B A t.1 • algebraMap B A s₂.1 • (algebraMap B A s₁.1 • m₁) := by
              rw [map_mul, map_mul, mul_smul, mul_smul, smul_comm (algebraMap B A s₁.1)]
        _ = algebraMap B A t.1 • algebraMap B A s₂.1 • f a₁ := by rw [h₁]
        _ = algebraMap B A t.1 • algebraMap B A s₁.1 • f a₂ := h'
        _ = algebraMap B A t.1 • algebraMap B A s₁.1 • (algebraMap B A s₂.1 • m₂) := by rw [h₂]
        _ = algebraMap B A (t.1 * s₁.1 * s₂.1) • m₂ := by
              rw [map_mul, map_mul, mul_smul, mul_smul]
    exact (IsLocalization.map_units A (t * s₁ * s₂)).isSMulRegular M' hfm
  · refine (isWeaklyRegular_singleton_iff _ _).mpr (isSMulRegular_quotSMulTop_iff.mpr ?_)
    intro m c hmc
    obtain ⟨⟨a, s₁⟩, h₁⟩ := IsLocalizedModule.surj S f m
    obtain ⟨⟨b, s₂⟩, h₂⟩ := IsLocalizedModule.surj S f c
    change s₁.1 • m = f a at h₁
    change s₂.1 • c = f b at h₂
    rw [← algebraMap_smul A s₁.1 m] at h₁
    rw [← algebraMap_smul A s₂.1 c] at h₂
    have hf : f (y • (s₂.1 • a)) = f (x • (s₁.1 • b)) := by
      rw [map_smul, map_smul, map_smul, map_smul, ← algebraMap_smul A y, ← algebraMap_smul A x,
        ← algebraMap_smul A s₂.1, ← algebraMap_smul A s₁.1]
      calc algebraMap B A y • algebraMap B A s₂.1 • f a
          = algebraMap B A s₂.1 • algebraMap B A y • (algebraMap B A s₁.1 • m) := by
              rw [h₁, smul_comm (algebraMap B A y)]
        _ = algebraMap B A s₁.1 • algebraMap B A s₂.1 • (algebraMap B A y • m) := by
              rw [smul_comm (algebraMap B A y), smul_comm (algebraMap B A s₂.1)]
        _ = algebraMap B A s₁.1 • algebraMap B A s₂.1 • (algebraMap B A x • c) := by rw [hmc]
        _ = algebraMap B A x • algebraMap B A s₁.1 • (algebraMap B A s₂.1 • c) := by
              rw [smul_comm (algebraMap B A s₂.1) (algebraMap B A x),
                smul_comm (algebraMap B A s₁.1) (algebraMap B A x)]
        _ = algebraMap B A x • algebraMap B A s₁.1 • f b := by rw [h₂]
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := f) hf
    change t.1 • (y • (s₂.1 • a)) = t.1 • (x • (s₁.1 • b)) at ht
    have hy_mem : t.1 • (s₂.1 • a) ∈ x • (⊤ : Submodule B M) :=
      (isSMulRegular_quotSMulTop_iff.mp hy) (t.1 • (s₂.1 • a)) (t.1 • (s₁.1 • b)) (by
        rw [smul_comm y t.1, smul_comm x t.1]; exact ht)
    obtain ⟨d, -, hd⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy_mem
    obtain ⟨u, hu⟩ := IsLocalization.map_units A (t * s₁ * s₂)
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨(u⁻¹ : Aˣ).1 • f d, Submodule.mem_top, ?_⟩
    apply (IsLocalization.map_units A (t * s₁ * s₂)).isSMulRegular M'
    have hfd : algebraMap B A x • f d = algebraMap B A (t.1 * s₁.1 * s₂.1) • m := by
      rw [algebraMap_smul, ← map_smul, hd, map_smul, map_smul, ← algebraMap_smul A t.1,
        ← algebraMap_smul A s₂.1, ← h₁, map_mul, map_mul, mul_smul, mul_smul,
        smul_comm (algebraMap B A s₁.1)]
    have hu' : (u : A) = algebraMap B A (t.1 * s₁.1 * s₂.1) := hu
    change algebraMap B A (t.1 * s₁.1 * s₂.1) • (algebraMap B A x • ((u⁻¹ : Aˣ).1 • f d)) =
      algebraMap B A (t.1 * s₁.1 * s₂.1) • m
    rw [smul_comm (algebraMap B A (t.1 * s₁.1 * s₂.1)) (algebraMap B A x),
      ← hu', ← mul_smul (u : A) (u⁻¹ : Aˣ).1, Units.mul_inv, one_smul, hu', hfd]

/-- **Rank-one freeness criterion in dimension ≤ 2**: over a regular local ring `A` of Krull
dimension at most `2` with fraction field `E`, any nonzero finitely generated `A`-submodule
`M ⊆ E` that admits a weakly regular pair `[a, b]` with `a ≠ 0` and `a, b ∈ 𝔪_A` when
`ringKrullDim A = 2` is free of rank `1`. -/
theorem exists_basis_fin_one_of_submodule_fractionRing {A E : Type u}
    [CommRing A] [IsRegularLocalRing A] [Field E] [Algebra A E] [IsFractionRing A E]
    (hdim : ringKrullDim A ≤ 2) (M : Submodule A E) [Module.Finite A M]
    (hne : ∃ m ∈ M, m ≠ 0)
    (hreg : ringKrullDim A = 2 →
      ∃ a b : A, a ≠ 0 ∧ a ∈ IsLocalRing.maximalIdeal A ∧ b ∈ IsLocalRing.maximalIdeal A ∧
        IsWeaklyRegular M [a, b]) :
    Nonempty (Module.Basis (Fin 1) A M) := by
  classical
  -- Clear denominators of a finite generating set of `M` to embed `M` as a nonzero ideal `I ≤ A`.
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := M)
  have hden : ∀ x ∈ S, ∃ d : A, d ≠ 0 ∧ algebraMap A E d * x.1 ∈ (algebraMap A E).range := by
    intro x _
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) x.1
    exact ⟨s.1, nonZeroDivisors.ne_zero s.2, a, by rw [mul_comm, hs]⟩
  choose d hd0 hdmem using hden
  let D : A := ∏ x ∈ S.attach, d x.1 x.2
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hd0 x.1 x.2
  have hDE0 : algebraMap A E D ≠ 0 :=
    (map_ne_zero_iff (algebraMap A E) (IsFractionRing.injective A E)).mpr hD0
  have hDM : ∀ x : M, algebraMap A E D * x.1 ∈ (algebraMap A E).range := by
    intro x
    have hx : x ∈ Submodule.span A (S : Set M) := by rw [hS]; trivial
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun y : {z // z ∈ S} ↦ d y.1 y.2)
        (Finset.mem_attach S ⟨u, hu⟩)
      obtain ⟨a, ha⟩ := hdmem u hu
      exact ⟨q * a, by rw [map_mul, ha, ← mul_assoc, ← map_mul, mul_comm q, ← hq]⟩
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ ihu ihv =>
      obtain ⟨a₁, ha₁⟩ := ihu
      obtain ⟨a₂, ha₂⟩ := ihv
      exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, Submodule.coe_add]; ring⟩
    | smul c u _ ihu =>
      obtain ⟨a, ha⟩ := ihu
      refine ⟨c * a, ?_⟩
      rw [map_mul, ha, Submodule.coe_smul, Algebra.smul_def]
      ring
  let I : Ideal A :=
    { carrier := {a : A | ∃ x : M, algebraMap A E D * x.1 = algebraMap A E a}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, by rw [Submodule.coe_add, mul_add, hx, hy, map_add]⟩
      smul_mem' := by
        rintro c _ ⟨x, hx⟩
        exact ⟨c • x, by
          rw [Submodule.coe_smul, Algebra.smul_def, ← mul_assoc, mul_comm (algebraMap A E D),
            mul_assoc, hx, ← map_mul]; rfl⟩ }
  let fMI : M →ₗ[A] I :=
    { toFun := fun x ↦ ⟨Classical.choose (hDM x), ⟨x, (Classical.choose_spec (hDM x)).symm⟩⟩
      map_add' := fun x y ↦ Subtype.ext <| IsFractionRing.injective A E <| by
        have h1 := Classical.choose_spec (hDM (x + y))
        have h2 := Classical.choose_spec (hDM x)
        have h3 := Classical.choose_spec (hDM y)
        change algebraMap A E (Classical.choose (hDM (x + y))) =
          algebraMap A E (Classical.choose (hDM x) + Classical.choose (hDM y))
        rw [map_add, h1, h2, h3, Submodule.coe_add, mul_add]
      map_smul' := fun c x ↦ Subtype.ext <| IsFractionRing.injective A E <| by
        have h1 := Classical.choose_spec (hDM (c • x))
        have h2 := Classical.choose_spec (hDM x)
        change algebraMap A E (Classical.choose (hDM (c • x))) =
          algebraMap A E (c * Classical.choose (hDM x))
        rw [map_mul, h1, h2, Submodule.coe_smul, Algebra.smul_def]
        ring }
  let eMI : M ≃ₗ[A] I :=
    LinearEquiv.ofBijective fMI
      ⟨fun x y hxy ↦ Subtype.ext <| mul_left_cancel₀ hDE0 <| by
          have h1 := Classical.choose_spec (hDM x)
          have h2 := Classical.choose_spec (hDM y)
          rw [← h1, ← h2]
          exact congrArg (algebraMap A E ∘ Subtype.val) hxy,
       fun ⟨a, x, hx⟩ ↦ ⟨x, Subtype.ext <| IsFractionRing.injective A E <|
          (Classical.choose_spec (hDM x)).trans hx⟩⟩
  have hI_ne : ∃ a ∈ I, a ≠ 0 := by
    obtain ⟨m, hmM, hm0⟩ := hne
    let a := eMI ⟨m, hmM⟩
    refine ⟨a.1, a.2, fun ha0 ↦ hm0 ?_⟩
    have h0 : (⟨m, hmM⟩ : M) = 0 :=
      eMI.injective (Subtype.ext (ha0.trans (congrArg Subtype.val (map_zero eMI)).symm))
    exact congrArg Subtype.val h0
  suffices hprin : I.IsPrincipal by
    obtain ⟨g, hg⟩ := hprin.principal
    have hg0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨a, haI, ha0⟩ := hI_ne
      rw [hg, Ideal.submodule_span_eq, Ideal.span_singleton_zero, Ideal.mem_bot] at haI
      exact ha0 haI
    let fAI : A →ₗ[A] I :=
      { toFun := fun c ↦ ⟨c * g, by rw [hg]; exact Ideal.mul_mem_left _ c (Ideal.subset_span rfl)⟩
        map_add' := fun c₁ c₂ ↦ Subtype.ext (add_mul c₁ c₂ g)
        map_smul' := fun c₁ c₂ ↦ Subtype.ext (mul_assoc c₁ c₂ g) }
    let eAI : A ≃ₗ[A] I :=
      LinearEquiv.ofBijective fAI
        ⟨fun c₁ c₂ hc ↦ mul_right_cancel₀ hg0 (congrArg Subtype.val hc), fun ⟨a, ha⟩ ↦ by
          rw [hg] at ha
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
          exact ⟨c, rfl⟩⟩
    exact ⟨(Module.Basis.singleton (Fin 1) A).map (eAI.trans eMI.symm)⟩
  rcases hdim.lt_or_eq with hlt | hdim2
  · have := TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one
      (Order.le_of_lt_succ hlt)
    exact IsPrincipalIdealRing.principal I
  · obtain ⟨a, b, ha0, haM, hbM, hregM⟩ := hreg hdim2
    have hregI : IsWeaklyRegular I [a, b] :=
      (eMI.isWeaklyRegular_congr [a, b]).mp hregM
    have : UniqueFactorizationMonoid A :=
      TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two hdim
    let _ : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
    let _ : NormalizedGCDMonoid A := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
    obtain ⟨T, hT⟩ := (IsNoetherian.noetherian I : I.FG)
    let g : A := T.gcd id
    have hg_dvd : ∀ x ∈ I, g ∣ x := by
      intro x hx
      rw [← hT] at hx
      induction hx using Submodule.span_induction with
      | mem u hu => exact Finset.gcd_dvd hu
      | zero => exact dvd_zero g
      | add u v _ _ ihu ihv => exact dvd_add ihu ihv
      | smul c u _ ihu => exact dvd_mul_of_dvd_right ihu c
    have hg0 : g ≠ 0 := by
      intro hg0
      rw [hg0] at hg_dvd
      obtain ⟨x, hxI, hx0⟩ := hI_ne
      exact hx0 (zero_dvd_iff.mp (hg_dvd x hxI))
    let J : Ideal A :=
      { carrier := {c : A | g * c ∈ I}
        zero_mem' := by simp
        add_mem' := fun {c₁ c₂} h₁ h₂ ↦ by
          change g * (c₁ + c₂) ∈ I
          rw [mul_add]; exact I.add_mem h₁ h₂
        smul_mem' := fun r {c} hc ↦ by
          change g * (r * c) ∈ I
          rw [mul_left_comm]
          exact I.mul_mem_left r hc }
    let fJI : J →ₗ[A] I :=
      { toFun := fun c ↦ ⟨g * c.1, c.2⟩
        map_add' := fun c₁ c₂ ↦ Subtype.ext (mul_add g c₁.1 c₂.1)
        map_smul' := fun r c ↦ Subtype.ext (by
          change g * (r * c.1) = r * (g * c.1)
          exact mul_left_comm g r c.1) }
    let eJI : J ≃ₗ[A] I :=
      LinearEquiv.ofBijective fJI
        ⟨fun c₁ c₂ hc ↦ Subtype.ext (mul_left_cancel₀ hg0 (congrArg Subtype.val hc)),
         fun ⟨x, hx⟩ ↦ by
           obtain ⟨c, rfl⟩ := hg_dvd x hx
           exact ⟨⟨c, hx⟩, rfl⟩⟩
    have hregJ : IsWeaklyRegular J [a, b] := (eJI.symm.isWeaklyRegular_congr [a, b]).mp hregI
    have hJtop : J = ⊤ := by
      by_contra hJne
      have hrad : J.radical = IsLocalRing.maximalIdeal A := by
        rw [Ideal.radical_eq_sInf]
        refine le_antisymm ?_ ?_
        · obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal J hJne
          have hPeq : P = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal hPmax
          exact sInf_le ⟨hPeq ▸ hJP, hPeq ▸ hPmax.isPrime⟩
        · refine le_sInf fun P ⟨hJP, hPprime⟩ ↦ ?_
          by_cases hPm : P = IsLocalRing.maximalIdeal A
          · exact hPm.ge
          · exfalso
            obtain ⟨π, hπ⟩ :=
              (TauCeti.IsRegularLocalRing.isPrincipal_of_ne_maximalIdeal hdim hPm).principal
            have hπ_not_unit : ¬ IsUnit π := fun hu ↦
              hPprime.ne_top (by rw [hπ]; exact Ideal.span_singleton_eq_top.mpr hu)
            have hπ_dvd_T : ∀ u ∈ T, g * π ∣ u := by
              intro u hu
              have huI : u ∈ I := by rw [← hT]; exact Ideal.subset_span hu
              obtain ⟨c, hc⟩ := hg_dvd u huI
              have hcJ : c ∈ J := by change g * c ∈ I; rw [← hc]; exact huI
              have hcP : c ∈ P := hJP hcJ
              rw [hπ] at hcP
              obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hcP
              exact ⟨q, by rw [hc, hq, mul_assoc]⟩
            have hdvdg : g * π ∣ g := Finset.dvd_gcd hπ_dvd_T
            obtain ⟨q, hq⟩ := hdvdg
            have hπq : π * q = 1 := mul_left_cancel₀ hg0 (by rw [← mul_assoc, ← hq, mul_one])
            exact hπ_not_unit (isUnit_iff_exists_inv.mpr ⟨q, hπq⟩)
      have ha_rad : a ∈ J.radical := hrad.symm ▸ haM
      have hb_rad : b ∈ J.radical := hrad.symm ▸ hbM
      obtain ⟨k, hak⟩ := ha_rad
      obtain ⟨l, hbl⟩ := hb_rad
      have hkl := isWeaklyRegular_pair_pow hregJ k l
      have hreg2 : IsSMulRegular (QuotSMulTop (a ^ k) J) (b ^ l) :=
        (isWeaklyRegular_singleton_iff _ _).mp
          ((isWeaklyRegular_cons_iff J (a ^ k) [b ^ l]).mp hkl).2
      have hmem : (⟨a ^ k, hak⟩ : J) ∈ a ^ k • (⊤ : Submodule A J) :=
        (isSMulRegular_quotSMulTop_iff.mp hreg2) ⟨a ^ k, hak⟩ ⟨b ^ l, hbl⟩
          (Subtype.ext (mul_comm (b ^ l) (a ^ k)))
      obtain ⟨⟨c, hcJ⟩, -, hc_eq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
      have hc1 : c = 1 := mul_left_cancel₀ (pow_ne_zero k ha0)
        ((congrArg Subtype.val hc_eq).trans (mul_one (a ^ k)).symm)
      exact hJne (Ideal.eq_top_of_isUnit_mem J (hc1 ▸ hcJ) isUnit_one)
    refine ⟨⟨g, le_antisymm ?_ ?_⟩⟩
    · intro x hx
      obtain ⟨c, rfl⟩ := hg_dvd x hx
      exact Ideal.mem_span_singleton.mpr ⟨c, rfl⟩
    · rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
      have h1J : (1 : A) ∈ J := hJtop.symm ▸ trivial
      simpa [J] using h1J

end StalkInvertibilityAlgebra

/-! ### 3. Localization and Rank-One Freeness of the Trace Codifferent at a Prime -/

section LocalizedCodifferentFreeness

open RingTheory.Sequence

/-- A localization of an integral domain at a submonoid of non-zero-divisors has the same fraction
field. -/
theorem isFractionRing_of_isLocalization_of_isDomain {B A E : Type u}
    [CommRing B] [IsDomain B] [Field E] [Algebra B E] [IsFractionRing B E]
    (S : Submonoid B) (hS : S ≤ nonZeroDivisors B)
    [CommRing A] [IsDomain A] [Algebra B A] [IsLocalization S A]
    [Algebra A E] [IsScalarTower B A E] :
    IsFractionRing A E := by
  have hBA : Function.Injective (algebraMap B A) := IsLocalization.injective A hS
  have hAE : Function.Injective (algebraMap A E) := by
    intro a₁ a₂ ha
    obtain ⟨⟨b₁, s₁⟩, h₁⟩ := IsLocalization.surj S a₁
    obtain ⟨⟨b₂, s₂⟩, h₂⟩ := IsLocalization.surj S a₂
    have hb : b₁ * s₂.1 = b₂ * s₁.1 := IsFractionRing.injective B E <| by
      rw [map_mul, map_mul, IsScalarTower.algebraMap_apply B A E b₁,
        IsScalarTower.algebraMap_apply B A E b₂, ← h₁, ← h₂, map_mul, map_mul,
        ← IsScalarTower.algebraMap_apply B A E s₁.1,
        ← IsScalarTower.algebraMap_apply B A E s₂.1, ha]
      ring
    have hA : a₁ * algebraMap B A (s₁.1 * s₂.1) = a₂ * algebraMap B A (s₁.1 * s₂.1) := by
      calc a₁ * algebraMap B A (s₁.1 * s₂.1)
          = (a₁ * algebraMap B A s₁.1) * algebraMap B A s₂.1 := by rw [map_mul]; ring
        _ = algebraMap B A (b₁ * s₂.1) := by rw [h₁, map_mul]
        _ = algebraMap B A (b₂ * s₁.1) := by rw [hb]
        _ = (a₂ * algebraMap B A s₂.1) * algebraMap B A s₁.1 := by rw [h₂, map_mul]
        _ = a₂ * algebraMap B A (s₁.1 * s₂.1) := by rw [map_mul]; ring
    exact mul_right_cancel₀ (IsLocalization.map_units A (s₁ * s₂)).ne_zero hA
  refine ⟨fun s ↦ isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff (algebraMap A E) hAE).mpr (nonZeroDivisors.ne_zero s.2)), fun x ↦ ?_,
    fun {a b} h ↦ ⟨1, by simp [hAE h]⟩⟩
  obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj (nonZeroDivisors B) x
  refine ⟨⟨algebraMap B A b, ⟨algebraMap B A t.1,
    mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff (algebraMap B A) hBA).mpr (nonZeroDivisors.ne_zero t.2))⟩⟩, ?_⟩
  rw [← IsScalarTower.algebraMap_apply B A E, ← IsScalarTower.algebraMap_apply B A E]
  exact ht

/-- Canonical `B`-linear map from `codiff(B, R)` into its `A`-span inside `E`. -/
def codiffToSpan (R B F E A : Type u) [CommRing R] [CommRing B] [Field F] [Field E]
    [CommRing A] [Algebra R F] [Algebra B E] [Algebra F E]
    [Algebra B A] [Algebra A E] [IsScalarTower B A E] :
    codiffSubmodule R B F E →ₗ[B] Submodule.span A (codiffSubmodule R B F E : Set E) where
  toFun h := ⟨h.1, Submodule.subset_span h.2⟩
  map_add' _ _ := rfl
  map_smul' b h := Subtype.ext (by
    rw [RingHom.id_apply, Submodule.coe_smul, Submodule.coe_smul_of_tower])

@[simp]
lemma codiffToSpan_apply (R B F E A : Type u) [CommRing R] [CommRing B] [Field F] [Field E]
    [CommRing A] [Algebra R F] [Algebra B E] [Algebra F E]
    [Algebra B A] [Algebra A E] [IsScalarTower B A E] (h : codiffSubmodule R B F E) :
    (codiffToSpan R B F E A h).1 = h.1 := rfl

/-- Membership in the `A`-span of `codiff(B, R)` inside `E` when `A = B_p`. -/
theorem mem_span_codiff_iff {R B F E A : Type u}
    [CommRing R] [CommRing B] [Field F] [Field E]
    [Algebra R F] [Algebra B E] [Algebra F E] [IsFractionRing B E]
    (p : Ideal B) [p.IsPrime] [CommRing A] [Algebra B A] [IsLocalization.AtPrime A p]
    [Algebra A E] [IsScalarTower B A E] (f : E) :
    f ∈ Submodule.span A (codiffSubmodule R B F E : Set E) ↔
      ∃ (h : codiffSubmodule R B F E) (s : p.primeCompl), algebraMap B E s.1 * f = h.1 := by
  let M_cod := codiffSubmodule R B F E
  let M_loc : Submodule A E := Submodule.span A (M_cod : Set E)
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem u hu => exact ⟨⟨u, hu⟩, 1, by simp⟩
    | zero => exact ⟨0, 1, by simp⟩
    | add u v _ _ ihu ihv =>
      obtain ⟨h₁, s₁, heq₁⟩ := ihu
      obtain ⟨h₂, s₂, heq₂⟩ := ihv
      refine ⟨s₂.1 • h₁ + s₁.1 • h₂, s₁ * s₂, ?_⟩
      rw [Submonoid.coe_mul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
        Algebra.smul_def, Algebra.smul_def, map_mul, mul_add]
      calc algebraMap B E s₁.1 * algebraMap B E s₂.1 * u +
            algebraMap B E s₁.1 * algebraMap B E s₂.1 * v
          = algebraMap B E s₂.1 * (algebraMap B E s₁.1 * u) +
            algebraMap B E s₁.1 * (algebraMap B E s₂.1 * v) := by ring
        _ = _ := by rw [heq₁, heq₂]
    | smul a u _ ihu =>
      obtain ⟨h, s, heq⟩ := ihu
      obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj p.primeCompl a
      refine ⟨b • h, t * s, ?_⟩
      have ha_ff : algebraMap B E t.1 * algebraMap A E a = algebraMap B E b := by
        have h1 := congrArg (algebraMap A E) ht
        rw [map_mul, ← IsScalarTower.algebraMap_apply B A E,
          ← IsScalarTower.algebraMap_apply B A E, mul_comm] at h1
        exact h1
      rw [Submonoid.coe_mul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def, map_mul]
      calc algebraMap B E t.1 * algebraMap B E s.1 * (algebraMap A E a * u)
          = (algebraMap B E t.1 * algebraMap A E a) * (algebraMap B E s.1 * u) := by ring
        _ = algebraMap B E b * h.1 := by rw [ha_ff, heq]
  · rintro ⟨h, s, heq⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units A s
    have hs0 : s.1 ≠ 0 := fun h0 ↦ s.2 (h0 ▸ p.zero_mem)
    have hfu : f = (u⁻¹ : Aˣ).1 • h.1 := by
      apply mul_left_cancel₀
        ((map_ne_zero_iff (algebraMap B E) (IsFractionRing.injective B E)).mpr hs0)
      rw [heq, Algebra.smul_def, ← mul_assoc, IsScalarTower.algebraMap_apply B A E,
        ← map_mul, ← hu, Units.mul_inv, map_one, one_mul]
    rw [hfu]
    exact M_loc.smul_mem _ (Submodule.subset_span h.2)

/-- The `A`-span of `codiff(B, R)` inside `E` is the localization of `codiff(B, R)` at `p`. -/
theorem isLocalizedModule_span_codiff {R B F E A : Type u}
    [CommRing R] [CommRing B] [Field F] [Field E]
    [Algebra R F] [Algebra B E] [Algebra F E] [IsFractionRing B E]
    (p : Ideal B) [p.IsPrime] [CommRing A] [Algebra B A] [IsLocalization.AtPrime A p]
    [Algebra A E] [IsScalarTower B A E] :
    IsLocalizedModule p.primeCompl (codiffToSpan R B F E A) := by
  let M_loc : Submodule A E := Submodule.span A (codiffSubmodule R B F E : Set E)
  refine ⟨fun s ↦ ?_, fun m ↦ ?_, fun {h₁ h₂} heq ↦ ?_⟩
  · obtain ⟨u, hu⟩ := IsLocalization.map_units A s
    refine isUnit_iff_exists.mpr ⟨{
      toFun := fun m ↦ (u⁻¹ : Aˣ).1 • m
      map_add' := fun m₁ m₂ ↦ smul_add _ _ _
      map_smul' := fun b m ↦ by
        simp only [RingHom.id_apply, ← algebraMap_smul A b]
        rw [smul_comm] }, LinearMap.ext fun m ↦ ?_, LinearMap.ext fun m ↦ ?_⟩
    · change s.1 • ((u⁻¹ : Aˣ).1 • m) = m
      rw [← algebraMap_smul A s.1, ← hu, ← mul_smul, Units.mul_inv, one_smul]
    · change (u⁻¹ : Aˣ).1 • (s.1 • m) = m
      rw [← algebraMap_smul A s.1, ← hu, ← mul_smul, Units.inv_mul, one_smul]
  · obtain ⟨h, s, heq⟩ := (mem_span_codiff_iff (R := R) (B := B) (F := F) p m.1).mp m.2
    refine ⟨⟨h, s⟩, Subtype.ext ?_⟩
    change (s.1 • m).1 = (codiffToSpan R B F E A h).1
    rw [Submodule.coe_smul_of_tower, codiffToSpan_apply, Algebra.smul_def]
    exact heq
  · exact ⟨1, Subtype.ext (by simpa using congrArg Subtype.val heq)⟩

/-- **Local rank-one freeness of the trace codifferent**: for a finite injective extension `R ↪ B`
of integral domains with `R` Noetherian, separable fraction-field extension `E / F`, prime `p ⊂ B`
lying over `q ⊂ R`, and regular local localizations `Rq = R_q` and `A = B_p` with `dim R_q ≤ 2`,
the localized codifferent `codiff(B, R)_p = A · codiff(B, R) ⊆ E` is a free `A`-module of rank
`1`. -/
theorem nonempty_basis_fin_one_codiff_atPrime
    {R B F E Rq A : Type u}
    [CommRing R] [CommRing B] [IsDomain R] [IsDomain B]
    [Algebra R B] [IsNoetherianRing R] [Module.Finite R B]
    [Field F] [Field E] [Algebra R F] [Algebra B E] [Algebra R E] [Algebra F E]
    [IsScalarTower R F E] [IsScalarTower R B E]
    [IsFractionRing R F] [IsFractionRing B E] [Algebra.IsSeparable F E]
    (hinj : Function.Injective (algebraMap R B))
    (p : Ideal B) [p.IsPrime]
    (q : Ideal R) [q.IsPrime] (hcomap : p.comap (algebraMap R B) = q)
    [CommRing Rq] [IsRegularLocalRing Rq] [Algebra R Rq] [IsLocalization.AtPrime Rq q]
    [CommRing A] [IsRegularLocalRing A] [Algebra B A] [IsLocalization.AtPrime A p]
    [Algebra A E] [IsScalarTower B A E]
    (hdimRq : ringKrullDim Rq ≤ 2) :
    Nonempty (Module.Basis (Fin 1) A
      (Submodule.span A (codiffSubmodule R B F E : Set E))) := by
  classical
  let M_cod := codiffSubmodule R B F E
  let M_loc : Submodule A E := Submodule.span A (M_cod : Set E)
  have hp_nzd : p.primeCompl ≤ nonZeroDivisors B := fun s hs ↦
    mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ hs (h0 ▸ p.zero_mem))
  have hBA_inj : Function.Injective (algebraMap B A) := IsLocalization.injective A hp_nzd
  have _ : IsFractionRing A E := isFractionRing_of_isLocalization_of_isDomain p.primeCompl hp_nzd
  have _ : IsLocalizedModule p.primeCompl (codiffToSpan R B F E A) :=
    isLocalizedModule_span_codiff (R := R) (B := B) (F := F) p
  have _ : Module.Finite B M_cod := (codiff_finite (R := R) (B := B) (F := F) (E := E) hinj).2
  have _ : Module.Finite A M_loc := by
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := B) (M := M_cod)
    refine Module.Finite.of_fg_top ⟨T.image (codiffToSpan R B F E A), top_unique fun x hx ↦ ?_⟩
    clear hx
    obtain ⟨h, s, heq⟩ := (mem_span_codiff_iff (R := R) (B := B) (F := F) p x.1).mp x.2
    obtain ⟨u, hu⟩ := IsLocalization.map_units A s
    have hx_eq : x = (u⁻¹ : Aˣ).1 • codiffToSpan R B F E A h := Subtype.ext <| by
      rw [Submodule.coe_smul, codiffToSpan_apply, Algebra.smul_def]
      have hs0 : s.1 ≠ 0 := fun h0 ↦ s.2 (h0 ▸ p.zero_mem)
      apply mul_left_cancel₀
        ((map_ne_zero_iff (algebraMap B E) (IsFractionRing.injective B E)).mpr hs0)
      rw [heq, ← mul_assoc, IsScalarTower.algebraMap_apply B A E, ← map_mul, ← hu,
        Units.mul_inv, map_one, one_mul]
    rw [hx_eq]
    refine Submodule.smul_mem _ _ ?_
    have hh : h ∈ Submodule.span B (T : Set M_cod) := by rw [hT]; trivial
    clear heq hx_eq
    induction hh using Submodule.span_induction with
    | mem y hy =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ ihy ihz => rw [map_add]; exact Submodule.add_mem _ ihy ihz
    | smul c y _ ihy =>
      rw [map_smul, ← algebraMap_smul A c]
      exact Submodule.smul_mem _ _ ihy
  have hne_loc : ∃ m ∈ M_loc, m ≠ 0 := by
    obtain ⟨f, hf, hf0⟩ := exists_ne_zero_mem_codiff (R := R) (B := B) (F := F) (E := E) hinj
    exact ⟨f, Submodule.subset_span hf, hf0⟩
  -- Localize `B` at `Sq := q.primeCompl`.
  let Sq : Submonoid R := q.primeCompl
  let SqB : Submonoid B := Sq.map (algebraMap R B)
  let Bq := Localization SqB
  have hSq_nzd : Sq ≤ nonZeroDivisors R := fun s hs ↦
    mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ hs (h0 ▸ q.zero_mem))
  have hSqB_nzd : SqB ≤ nonZeroDivisors B := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff (algebraMap R B) hinj).mpr (fun h0 ↦ hs (h0 ▸ q.zero_mem)))
  have _ : IsDomain Bq := IsLocalization.isDomain_of_le_nonZeroDivisors Bq hSqB_nzd
  have hBBq_inj : Function.Injective (algebraMap B Bq) := IsLocalization.injective Bq hSqB_nzd
  have hSq_le : Sq ≤ SqB.comap (algebraMap R B) := fun s hs ↦ ⟨s, hs, rfl⟩
  let _ : Algebra Rq Bq :=
    (IsLocalization.map (M := Sq) (T := SqB) Bq (algebraMap R B) hSq_le : Rq →+* Bq).toAlgebra
  have _ : IsScalarTower R Rq Bq :=
    .of_algebraMap_eq fun r ↦ (IsLocalization.map_eq (T := SqB) hSq_le r).symm
  have _ : IsScalarTower R B Bq :=
    .of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R Rq Bq]
      exact IsLocalization.map_eq (T := SqB) hSq_le r
  have hRq_inj : Function.Injective (algebraMap Rq Bq) := by
    intro a₁ a₂ ha
    obtain ⟨⟨r₁, s₁⟩, h₁⟩ := IsLocalization.surj Sq a₁
    obtain ⟨⟨r₂, s₂⟩, h₂⟩ := IsLocalization.surj Sq a₂
    dsimp only at h₁ h₂
    have h1 : algebraMap R B (r₁ * s₂.1) = algebraMap R B (r₂ * s₁.1) := by
      apply hBBq_inj
      rw [← IsScalarTower.algebraMap_apply R B Bq, ← IsScalarTower.algebraMap_apply R B Bq,
        IsScalarTower.algebraMap_apply R Rq Bq, IsScalarTower.algebraMap_apply R Rq Bq,
        map_mul (algebraMap R Rq), map_mul (algebraMap R Rq), ← h₁, ← h₂,
        map_mul, map_mul, map_mul, map_mul, ha]
      ring
    have h2 : r₁ * s₂.1 = r₂ * s₁.1 := hinj h1
    have h3 : a₁ * algebraMap R Rq (s₁.1 * s₂.1) = a₂ * algebraMap R Rq (s₁.1 * s₂.1) := by
      calc a₁ * algebraMap R Rq (s₁.1 * s₂.1)
          = (a₁ * algebraMap R Rq s₁.1) * algebraMap R Rq s₂.1 := by rw [map_mul]; ring
        _ = algebraMap R Rq (r₁ * s₂.1) := by rw [h₁, map_mul]
        _ = algebraMap R Rq (r₂ * s₁.1) := by rw [h2]
        _ = (a₂ * algebraMap R Rq s₂.1) * algebraMap R Rq s₁.1 := by rw [h₂, map_mul]
        _ = a₂ * algebraMap R Rq (s₁.1 * s₂.1) := by rw [map_mul]; ring
    exact mul_right_cancel₀ (IsLocalization.map_units Rq (s₁ * s₂)).ne_zero h3
  have _ : FaithfulSMul Rq Bq := ⟨fun h ↦ hRq_inj (by simpa [Algebra.smul_def] using h 1)⟩
  have _ : Module.Finite Rq Bq := by
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := B)
    refine Module.Finite.of_fg_top ⟨T.image (algebraMap B Bq), eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨⟨b, ⟨_, s, hs, rfl⟩⟩, hbs⟩ := IsLocalization.surj SqB x
    obtain ⟨u, hu⟩ := IsLocalization.map_units Rq ⟨s, hs⟩
    have hx : x = (u⁻¹ : Rqˣ).1 • algebraMap B Bq b := by
      rw [Algebra.smul_def]
      apply mul_left_cancel₀ ((map_ne_zero_iff (algebraMap Rq Bq) hRq_inj).mpr u.ne_zero)
      rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, hu,
        ← IsScalarTower.algebraMap_apply R Rq Bq, IsScalarTower.algebraMap_apply R B Bq,
        mul_comm, hbs]
    rw [hx]
    refine Submodule.smul_mem _ _ ?_
    have hb : b ∈ Submodule.span R (T : Set B) := by rw [hT]; trivial
    clear hbs hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ ihy ihz => rw [map_add]; exact Submodule.add_mem _ ihy ihz
    | smul c y _ ihy =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R B Bq,
        IsScalarTower.algebraMap_apply R Rq Bq, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ihy
  have _ : Algebra.IsIntegral Rq Bq := Algebra.IsIntegral.of_finite Rq Bq
  have hdimBq_eq : ringKrullDim Bq = ringKrullDim Rq :=
    TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
  -- Identify `A` as the localization of `Bq` at `pBq := p Bq`.
  have hSqB_le_p : SqB ≤ p.primeCompl := by
    rintro _ ⟨s, hs, rfl⟩ hmem
    exact hs (hcomap ▸ hmem)
  let _ : Algebra Bq A :=
    (IsLocalization.lift (M := SqB) (g := algebraMap B A)
      (fun ⟨y, hy⟩ ↦ IsLocalization.map_units A ⟨y, hSqB_le_p hy⟩)).toAlgebra
  have _ : IsScalarTower B Bq A :=
    .of_algebraMap_eq fun b ↦ (IsLocalization.lift_eq _ b).symm
  let _ : Algebra Rq A := ((algebraMap Bq A).comp (algebraMap Rq Bq)).toAlgebra
  have _ : IsScalarTower Rq Bq A := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra R A := ((algebraMap B A).comp (algebraMap R B)).toAlgebra
  have _ : IsScalarTower R B A := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R Rq A :=
    .of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply Rq Bq A, ← IsScalarTower.algebraMap_apply R Rq Bq,
        IsScalarTower.algebraMap_apply R B Bq, ← IsScalarTower.algebraMap_apply B Bq A,
        IsScalarTower.algebraMap_apply R B A]
  have hBqA_inj : Function.Injective (algebraMap Bq A) := by
    intro x₁ x₂ hx
    obtain ⟨⟨b₁, t₁⟩, h₁⟩ := IsLocalization.surj SqB x₁
    obtain ⟨⟨b₂, t₂⟩, h₂⟩ := IsLocalization.surj SqB x₂
    dsimp only at h₁ h₂
    have hb : b₁ * t₂.1 = b₂ * t₁.1 := hBA_inj <| by
      rw [map_mul, map_mul, IsScalarTower.algebraMap_apply B Bq A b₁,
        IsScalarTower.algebraMap_apply B Bq A b₂, ← h₁, ← h₂, map_mul, map_mul,
        ← IsScalarTower.algebraMap_apply B Bq A t₁.1,
        ← IsScalarTower.algebraMap_apply B Bq A t₂.1, hx]
      ring
    have hBq : x₁ * algebraMap B Bq (t₁.1 * t₂.1) = x₂ * algebraMap B Bq (t₁.1 * t₂.1) := by
      calc x₁ * algebraMap B Bq (t₁.1 * t₂.1)
          = (x₁ * algebraMap B Bq t₁.1) * algebraMap B Bq t₂.1 := by rw [map_mul]; ring
        _ = algebraMap B Bq (b₁ * t₂.1) := by rw [h₁, map_mul]
        _ = algebraMap B Bq (b₂ * t₁.1) := by rw [hb]
        _ = (x₂ * algebraMap B Bq t₂.1) * algebraMap B Bq t₁.1 := by rw [h₂, map_mul]
        _ = x₂ * algebraMap B Bq (t₁.1 * t₂.1) := by rw [map_mul]; ring
    exact mul_right_cancel₀ (IsLocalization.map_units Bq (t₁ * t₂)).ne_zero hBq
  let pBq : Ideal Bq := p.map (algebraMap B Bq)
  have hdisj : Disjoint (SqB : Set B) (p : Set B) := Set.disjoint_left.mpr fun _ hx ↦ hSqB_le_p hx
  have _ : pBq.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint SqB Bq p inferInstance hdisj
  have hcomap_pBq : pBq.comap (algebraMap B Bq) = p := by
    refine le_antisymm (fun b hb ↦ ?_) Ideal.le_comap_map
    rw [Ideal.mem_comap, IsLocalization.mem_map_algebraMap_iff SqB Bq] at hb
    obtain ⟨⟨c, s⟩, hcs⟩ := hb
    dsimp only at hcs
    have hsb : b * s.1 = c.1 := hBBq_inj (by rw [map_mul, hcs])
    have hmem : b * s.1 ∈ p := hsb ▸ c.2
    exact (‹p.IsPrime›.mem_or_mem hmem).resolve_right (hSqB_le_p s.2)
  have _ : IsLocalization.AtPrime A pBq := by
    refine ⟨fun s ↦ ?_, fun a ↦ ?_, fun {x y} hxy ↦ ⟨1, by simp [hBqA_inj hxy]⟩⟩
    · obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj SqB s.1
      dsimp only at ht
      have hbp : b ∉ p := fun hbp ↦ by
        have h1 : s.1 * algebraMap B Bq t.1 ∈ pBq := ht.symm ▸ Ideal.mem_map_of_mem _ hbp
        obtain ⟨ut, hut⟩ := IsLocalization.map_units Bq t
        have h2 : s.1 * (ut : Bq) * (ut⁻¹ : Bqˣ).1 ∈ pBq :=
          pBq.mul_mem_right _ (hut.symm ▸ h1)
        rw [mul_assoc, Units.mul_inv, mul_one] at h2
        exact s.2 h2
      have hub : IsUnit (algebraMap B A b) :=
        IsLocalization.map_units A (⟨b, hbp⟩ : p.primeCompl)
      have hut : IsUnit (algebraMap B A t.1) :=
        IsLocalization.map_units A (⟨t.1, hSqB_le_p t.2⟩ : p.primeCompl)
      have heq : algebraMap Bq A s.1 * algebraMap B A t.1 = algebraMap B A b := by
        rw [IsScalarTower.algebraMap_apply B Bq A t.1, ← map_mul, ht,
          ← IsScalarTower.algebraMap_apply B Bq A]
      exact isUnit_of_mul_isUnit_left (heq.symm ▸ hub)
    · obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj p.primeCompl a
      dsimp only at hs
      have hsBq : algebraMap B Bq s.1 ∈ pBq.primeCompl := fun hmem ↦ by
        have hmem' : s.1 ∈ pBq.comap (algebraMap B Bq) := hmem
        rw [hcomap_pBq] at hmem'
        exact s.2 hmem'
      refine ⟨⟨algebraMap B Bq b, ⟨algebraMap B Bq s.1, hsBq⟩⟩, ?_⟩
      rw [← IsScalarTower.algebraMap_apply B Bq A, ← IsScalarTower.algebraMap_apply B Bq A]
      exact hs
  have hdimA_le_Bq : ringKrullDim A ≤ ringKrullDim Bq := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height pBq A]
    exact Ideal.height_le_ringKrullDim_of_isPrime
  have hdimA_le : ringKrullDim A ≤ 2 := hdimA_le_Bq.trans (hdimBq_eq.le.trans hdimRq)
  refine exists_basis_fin_one_of_submodule_fractionRing hdimA_le M_loc hne_loc fun hdimA2 ↦ ?_
  have hdimRq2 : ringKrullDim Rq = 2 :=
    le_antisymm hdimRq (hdimA2 ▸ hdimBq_eq ▸ hdimA_le_Bq)
  -- Pick a regular system of parameters `[u, v]` of `Rq`.
  obtain ⟨u, v, huv⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdimRq2
  have hofList : Ideal.ofList [u, v] = IsLocalRing.maximalIdeal Rq := by
    simpa [Ideal.ofList_cons, Ideal.ofList_singleton, ← Ideal.span_insert] using huv
  have hregRq : IsRegular Rq [u, v] :=
    TauCeti.IsRegularLocalRing.isRegular_of_ofList_eq_maximalIdeal hofList
      (by simp [TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_eq_two hdimRq2])
  have hregDual : IsWeaklyRegular (Bq →ₗ[Rq] Rq) [u, v] :=
    hregRq.toIsWeaklyRegular.linearMap (by simp)
  -- Embed `Rq ↪ F` and `Bq ↪ E` as fraction rings.
  let _ : Algebra Rq F :=
    (IsLocalization.lift (M := Sq) (g := algebraMap R F)
      (fun ⟨s, hs⟩ ↦ IsLocalization.map_units F ⟨s, hSq_nzd hs⟩)).toAlgebra
  have _ : IsScalarTower R Rq F :=
    .of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq _ r).symm
  have _ : IsFractionRing Rq F := isFractionRing_of_isLocalization_of_isDomain Sq hSq_nzd
  let _ : Algebra Bq E :=
    (IsLocalization.lift (M := SqB) (g := algebraMap B E)
      (fun ⟨s, hs⟩ ↦ IsLocalization.map_units E ⟨s, hSqB_nzd hs⟩)).toAlgebra
  have _ : IsScalarTower B Bq E :=
    .of_algebraMap_eq fun b ↦ (IsLocalization.lift_eq _ b).symm
  have _ : IsFractionRing Bq E := isFractionRing_of_isLocalization_of_isDomain SqB hSqB_nzd
  let _ : Algebra Rq E := ((algebraMap F E).comp (algebraMap Rq F)).toAlgebra
  have _ : IsScalarTower Rq F E := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Rq Bq E := .of_algebraMap_eq fun r ↦ by
    obtain ⟨⟨r₀, s₀⟩, hrs⟩ := IsLocalization.surj Sq r
    dsimp only at hrs
    have hsF : algebraMap R E s₀.1 ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply R B E]
      exact (map_ne_zero_iff (algebraMap B E) (IsFractionRing.injective B E)).mpr
        ((map_ne_zero_iff (algebraMap R B) hinj).mpr (nonZeroDivisors.ne_zero (hSq_nzd s₀.2)))
    apply mul_right_cancel₀ hsF
    have h1 : algebraMap Rq E r * algebraMap R E s₀.1 = algebraMap R E r₀ := by
      change algebraMap F E (algebraMap Rq F r) * algebraMap R E s₀.1 = algebraMap R E r₀
      rw [IsScalarTower.algebraMap_apply R F E s₀.1, IsScalarTower.algebraMap_apply R Rq F s₀.1,
        ← map_mul, ← map_mul, hrs, ← IsScalarTower.algebraMap_apply R Rq F,
        ← IsScalarTower.algebraMap_apply R F E]
    have h2 : algebraMap Bq E (algebraMap Rq Bq r) * algebraMap R E s₀.1 = algebraMap R E r₀ := by
      rw [IsScalarTower.algebraMap_apply R B E s₀.1, IsScalarTower.algebraMap_apply B Bq E,
        ← IsScalarTower.algebraMap_apply R B Bq, IsScalarTower.algebraMap_apply R Rq Bq,
        ← map_mul, ← map_mul, hrs, ← IsScalarTower.algebraMap_apply R Rq Bq,
        IsScalarTower.algebraMap_apply R B Bq, ← IsScalarTower.algebraMap_apply B Bq E,
        ← IsScalarTower.algebraMap_apply R B E]
    exact h1.trans h2.symm
  have _ : IsScalarTower Bq A E := .of_algebraMap_eq fun b' ↦ by
    obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj SqB b'
    dsimp only at hbt
    have htE : algebraMap B E t.1 ≠ 0 :=
      (map_ne_zero_iff (algebraMap B E) (IsFractionRing.injective B E)).mpr
        (nonZeroDivisors.ne_zero (hSqB_nzd t.2))
    apply mul_right_cancel₀ htE
    have h1 : algebraMap Bq E b' * algebraMap B E t.1 = algebraMap B E b := by
      rw [IsScalarTower.algebraMap_apply B Bq E t.1, ← map_mul, hbt,
        ← IsScalarTower.algebraMap_apply B Bq E]
    have h2 : algebraMap A E (algebraMap Bq A b') * algebraMap B E t.1 = algebraMap B E b := by
      rw [IsScalarTower.algebraMap_apply B A E t.1, IsScalarTower.algebraMap_apply B Bq A t.1,
        ← map_mul, ← map_mul, hbt, ← IsScalarTower.algebraMap_apply B Bq A,
        ← IsScalarTower.algebraMap_apply B A E]
    exact h1.trans h2.symm
  -- Transport weak regularity of `[u, v]` from `Hom_{Rq}(Bq, Rq)` to `codiff(Bq, Rq)` to `M_loc`.
  let M_cod_q := codiffSubmodule Rq Bq F E
  let e_cod : M_cod_q ≃ₗ[Rq] (Bq →ₗ[Rq] Rq) :=
    codiffEquivDual (R := Rq) (B := Bq) (F := F) (E := E) hRq_inj
  have hreg_cod_Rq : IsWeaklyRegular M_cod_q [u, v] :=
    (e_cod.isWeaklyRegular_congr [u, v]).mpr hregDual
  have hreg_cod_Bq : IsWeaklyRegular M_cod_q [algebraMap Rq Bq u, algebraMap Rq Bq v] := by
    have h := (isWeaklyRegular_map_algebraMap_iff Bq M_cod_q [u, v]).mpr hreg_cod_Rq
    simpa using h
  have hcod_q_le : ∀ f ∈ M_cod_q, f ∈ M_loc := by
    intro f hf
    obtain ⟨s, hs, hsf⟩ := (mem_codiff_localization_iff (R := R) (B := B) (F := F) (E := E)
      (R' := Rq) (B' := Bq) Sq f).mp hf
    refine (mem_span_codiff_iff (R := R) (B := B) (F := F) p f).mpr
      ⟨⟨algebraMap R E s * f, hsf⟩, ⟨algebraMap R B s, hSqB_le_p ⟨s, hs, rfl⟩⟩, ?_⟩
    rw [← IsScalarTower.algebraMap_apply R B E]
  let incl_q : M_cod_q →ₗ[Bq] M_loc :=
    { toFun := fun h ↦ ⟨h.1, hcod_q_le h.1 h.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun b' h ↦ Subtype.ext (by
        rw [RingHom.id_apply, Submodule.coe_smul, Submodule.coe_smul_of_tower]) }
  have hloc_q : IsLocalizedModule pBq.primeCompl incl_q := by
    refine ⟨fun s ↦ ?_, fun m ↦ ?_, fun {h₁ h₂} heq ↦
      ⟨1, by rw [one_smul, one_smul]; exact Subtype.ext (congrArg (Subtype.val : M_loc → E) heq)⟩⟩
    · obtain ⟨u, hu⟩ := IsLocalization.map_units A s
      refine isUnit_iff_exists.mpr ⟨{
        toFun := fun m ↦ (u⁻¹ : Aˣ).1 • m
        map_add' := fun m₁ m₂ ↦ smul_add _ _ _
        map_smul' := fun b m ↦ by
          simp only [RingHom.id_apply, ← algebraMap_smul A b]
          rw [smul_comm] }, LinearMap.ext fun m ↦ ?_,
        LinearMap.ext fun m ↦ ?_⟩
      · change s.1 • ((u⁻¹ : Aˣ).1 • m) = m
        rw [← algebraMap_smul A s.1, ← hu, ← mul_smul, Units.mul_inv, one_smul]
      · change (u⁻¹ : Aˣ).1 • (s.1 • m) = m
        rw [← algebraMap_smul A s.1, ← hu, ← mul_smul, Units.inv_mul, one_smul]
    · obtain ⟨h, s, heq⟩ := (mem_span_codiff_iff (R := R) (B := B) (F := F) p m.1).mp m.2
      have h_in_q : h.1 ∈ M_cod_q :=
        (mem_codiff_localization_iff (R := R) (B := B) (F := F) (E := E)
          (R' := Rq) (B' := Bq) Sq h.1).mpr ⟨1, Sq.one_mem, by simp [h.2]⟩
      have hs_pBq : algebraMap B Bq s.1 ∈ pBq.primeCompl := fun hmem ↦ by
        have hmem' : s.1 ∈ pBq.comap (algebraMap B Bq) := hmem
        rw [hcomap_pBq] at hmem'
        exact s.2 hmem'
      refine ⟨⟨⟨h.1, h_in_q⟩, ⟨algebraMap B Bq s.1, hs_pBq⟩⟩, Subtype.ext ?_⟩
      change ((algebraMap B Bq s.1 : Bq) • m).1 = h.1
      rw [Submodule.coe_smul_of_tower, Algebra.smul_def, ← IsScalarTower.algebraMap_apply B Bq E]
      exact heq
  have hreg_Mloc : IsWeaklyRegular M_loc [algebraMap Rq A u, algebraMap Rq A v] := by
    have h := isWeaklyRegular_pair_of_isLocalizedModule (B := Bq) (A := A) pBq.primeCompl
      incl_q hreg_cod_Bq
    simpa only [← IsScalarTower.algebraMap_apply Rq Bq A] using h
  have hmap_max : ∀ r ∈ IsLocalRing.maximalIdeal Rq,
      algebraMap Rq A r ∈ IsLocalRing.maximalIdeal A := by
    intro r hr
    obtain ⟨⟨r₀, s₀⟩, hrs⟩ := IsLocalization.surj Sq r
    dsimp only at hrs
    have hr0q : r₀ ∈ q := by
      have hmem : algebraMap R Rq r₀ ∈ IsLocalRing.maximalIdeal Rq := by
        rw [← hrs]; exact Ideal.mul_mem_right _ _ hr
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Rq q r₀).mp hmem
    have hr0A : algebraMap R A r₀ ∈ IsLocalRing.maximalIdeal A := by
      rw [IsScalarTower.algebraMap_apply R B A]
      have hr0p : algebraMap R B r₀ ∈ p := by
        change r₀ ∈ p.comap (algebraMap R B)
        rw [hcomap]
        exact hr0q
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A p _).mpr hr0p
    obtain ⟨us, hus⟩ := IsLocalization.map_units A
      (⟨algebraMap R B s₀.1, hSqB_le_p ⟨s₀.1, s₀.2, rfl⟩⟩ : p.primeCompl)
    have hus' : (us : A) = algebraMap R A s₀.1 := by
      rw [IsScalarTower.algebraMap_apply R B A]; exact hus
    have heq : algebraMap Rq A r * (us : A) = algebraMap R A r₀ := by
      rw [hus', IsScalarTower.algebraMap_apply R Rq A s₀.1, ← map_mul, hrs,
        ← IsScalarTower.algebraMap_apply R Rq A]
    have hmem : algebraMap Rq A r * (us : A) * (us⁻¹ : Aˣ).1 ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.maximalIdeal A).mul_mem_right _ (heq.symm ▸ hr0A)
    rwa [mul_assoc, Units.mul_inv, mul_one] at hmem
  have hu0 : u ≠ 0 := by
    have hreg_u : IsSMulRegular Rq u :=
      ((isWeaklyRegular_cons_iff Rq u [v]).mp hregRq.toIsWeaklyRegular).1
    intro h0
    have := hreg_u (by simp [h0] : u • (1 : Rq) = u • 0)
    exact one_ne_zero this
  have huM : u ∈ IsLocalRing.maximalIdeal Rq := huv ▸ Ideal.subset_span (by simp)
  have hvM : v ∈ IsLocalRing.maximalIdeal Rq := huv ▸ Ideal.subset_span (by simp)
  exact ⟨algebraMap Rq A u, algebraMap Rq A v,
    (map_ne_zero_iff (algebraMap Rq A) (hBqA_inj.comp hRq_inj)).mpr hu0,
    hmap_max u huM, hmap_max v hvM, hreg_Mloc⟩

end LocalizedCodifferentFreeness

end

end AlgebraicGeometry.K3Projective
