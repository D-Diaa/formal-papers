/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.ShahidiPlancherelIdentity
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.AdeleRing

import PaperLib.NumberTheory.AdelicTheta.AdelicCharacter
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Global Eisenstein Whittaker Coefficients and Unit-Line Rankin–Selberg Nonvanishing

Global adelic and complex-analytic theory of generic Whittaker Fourier coefficients of
maximal-parabolic Eisenstein series on $\mathrm{GL}_{n+m}(\mathbb{A}_F)$ over an arbitrary number
field $F$ and for arbitrary ranks $n, m \in \mathbb{N}$ under standard Lean axioms, following
Shahidi (1981, Theorems 4.1 and 5.1) and Shahidi (1990, Section 3):

1. **Adelic maximal Levi subgroups, rational radicals, and continuous automorphic characters over
   `[NumberField F]`**: block-diagonal Levi and upper radical embeddings over
   `NumberField.AdeleRing (RingOfIntegers F) F`, rational diagonal compatibility, existence of
   height-one prime ideals of `RingOfIntegers F`, continuous non-degenerate automorphic additive
   characters $\psi_F : \mathbb{A}_F \to \mathbb{C}^\times$ (realized canonically via Tate's
   global trace character `NumberField.AdelicTheta.Global.adelicChar`), and the induced continuous
   interface character `adelicInterfaceChar` and linear unipotent action `interfaceCharAction`.
2. **Right-half-plane horizontal boundary continuation**: convergence of $\varepsilon + i t \to i t$
   as $\varepsilon \to 0^+$ in $(0, \infty)$ and the Hausdorff boundary cancellation identity
   $E(i t) L(1 + i t) = W(i t)$ from $E(s) = W(s) / L(1 + s)$ on $\mathrm{Re}(s) > 0$.
3. **Global maximal-parabolic Eisenstein–Whittaker interface and unit-line nonvanishing**:
   formulation of the axiomatic interface `EisensteinWhittakerSeries` tying the continuous
   automorphic character $\psi$ and `adelicInterfaceChar` to `whittakerFourier` via an adelic
   unipotent radical action on sections, without assuming boundary nonvanishing; derivation of
   rational unipotent invariance, nontriviality of the unipotent eigencharacter on the boundary,
   the crude global functional equation $L^S(s) = C_{\mathrm{tot}}(s) L^{S,\vee}(1 - s)$
   (the cancellation step of Shahidi 1981, Theorem 4.1), and strict unit-line nonvanishing
   $L^S(1 + i t) \ne 0$, $L(1 + i t) \ne 0$, and $\Lambda(1 + i t) \ne 0$ along the regular
   imaginary locus (the boundary continuation step of Shahidi 1981, Theorem 5.1).
4. **All-rank twisted-Dirichlet and self-dual zeta realizations and sharpness counterexamples**:
   everywhere-regular twisted $\chi_4$ isobaric families on $\mathrm{GL}_n \times \mathrm{GL}_m$,
   pole-bearing self-dual $\zeta(w)^{n^2}$ families on $\mathrm{GL}_n \times \mathrm{GL}_n$ regular
   on $\mathbb{R} \setminus \{0\}$ with an order-$n^2$ pole at $s = 0$, closed ground producers on
   $(\mathbb{Q}, 2, 3)$ and $(\mathbb{Q}, 2, 2)$, and degeneracy and pole-cancellation sharpness
   counterexamples.

## Main declarations

- `adelicMaximalLeviHom`, `adelicUpperRadicalHom`, `rationalUpperRadicalHom`, `rationalLeviHom`,
  `IsAutomorphicAddChar`, `canonicalAutomorphicAddChar`, `adelicInterfaceChar`,
  `interfaceCharAction`
- `tendsto_posReal_add_mul_I`, `boundary_mul_eq_of_rightHalfPlane_div`,
  `boundary_ne_zero_of_rightHalfPlane_div`
- `EisensteinWhittakerSeries`, `EisensteinWhittakerSeries.whittakerFourier_rational_invariant`,
  `EisensteinWhittakerSeries.exists_unipotent_whittakerFourier_ne`,
  `EisensteinWhittakerSeries.partialL_one_add_mul_I_ne_zero`,
  `EisensteinWhittakerSeries.fullL_one_add_mul_I_ne_zero`,
  `EisensteinWhittakerSeries.completedL_one_add_mul_I_ne_zero`,
  `EisensteinWhittakerSeries.partialL_crude_functional_eq`
- `twistedDirichletEisensteinWhittaker`, `selfDualZetaEisensteinWhittaker`,
  `ratGl2Gl3TwistedEisenstein`, `ratGl2Gl2SelfDualEisenstein`,
  `degenerate_whittaker_allows_unitLine_zero`, `pole_cancellation_allows_unitLine_zero`
-/

public section

open Automorphic Complex Filter Finset IsDedekindDomain Matrix NumberField
open scoped Topology

namespace PaperLib.Automorphic.GenericFourier

/-! ### 1. Adelic Maximal Levi Subgroups, Rational Radicals, and Automorphic Characters -/

/-- Adelic maximal Levi embedding `GL_n(𝔸_F) × GL_m(𝔸_F) →* GL_{Fin n ⊕ Fin m}(𝔸_F)`. -/
@[expose] noncomputable def adelicMaximalLeviHom (n m : ℕ) (F : Type*) [Field F] [NumberField F] :
    Matrix.GeneralLinearGroup (Fin n) (AdeleRing (RingOfIntegers F) F) ×
        Matrix.GeneralLinearGroup (Fin m) (AdeleRing (RingOfIntegers F) F) →*
      Matrix.GeneralLinearGroup (Fin n ⊕ Fin m) (AdeleRing (RingOfIntegers F) F) :=
  ShahidiPlancherel.maximalLeviHom n m (AdeleRing (RingOfIntegers F) F)

/-- Adelic upper parabolic unipotent radical embedding `M_{n × m}(𝔸_F) →* GL_{Fin n ⊕ Fin m}(𝔸_F)`.
-/
@[expose] noncomputable def adelicUpperRadicalHom (n m : ℕ) (F : Type*) [Field F] [NumberField F] :
    Multiplicative (Matrix (Fin n) (Fin m) (AdeleRing (RingOfIntegers F) F)) →*
      Matrix.GeneralLinearGroup (Fin n ⊕ Fin m) (AdeleRing (RingOfIntegers F) F) :=
  ShahidiPlancherel.upperRadicalHom n m (AdeleRing (RingOfIntegers F) F)

/-- Injectivity of `adelicMaximalLeviHom` for all ranks `n, m : ℕ` and number fields `F`. -/
theorem adelicMaximalLeviHom_injective (n m : ℕ) (F : Type*) [Field F] [NumberField F] :
    Function.Injective (adelicMaximalLeviHom n m F) :=
  ShahidiPlancherel.maximalLeviHom_injective n m (AdeleRing (RingOfIntegers F) F)

/-- Idele-valued determinant multiplicativity for `adelicMaximalLeviHom`. -/
theorem det_adelicMaximalLeviHom (n m : ℕ) {F : Type*} [Field F] [NumberField F]
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (RingOfIntegers F) F) ×
      Matrix.GeneralLinearGroup (Fin m) (AdeleRing (RingOfIntegers F) F)) :
    Matrix.GeneralLinearGroup.det (adelicMaximalLeviHom n m F g) =
      Matrix.GeneralLinearGroup.det g.1 * Matrix.GeneralLinearGroup.det g.2 :=
  ShahidiPlancherel.det_maximalLeviHom n m g

/-- Injectivity of `adelicUpperRadicalHom` for all ranks `n, m : ℕ` and number fields `F`. -/
theorem adelicUpperRadicalHom_injective (n m : ℕ) (F : Type*) [Field F] [NumberField F] :
    Function.Injective (adelicUpperRadicalHom n m F) :=
  ShahidiPlancherel.upperRadicalHom_injective n m (AdeleRing (RingOfIntegers F) F)

/-- Entrywise principal-adele additive embedding `M_{n × m}(F) →+ M_{n × m}(𝔸_F)`. -/
@[expose] noncomputable def rationalMatrixToAdelic (n m : ℕ) (F : Type*) [Field F] [NumberField F] :
    Matrix (Fin n) (Fin m) F →+ Matrix (Fin n) (Fin m) (AdeleRing (RingOfIntegers F) F) where
  toFun X := X.map (algebraMap F (AdeleRing (RingOfIntegers F) F))
  map_zero' := Matrix.ext fun _ _ => by simp
  map_add' _ _ := Matrix.ext fun _ _ => by simp

/-- Entrywise principal-adele matrix embedding `rationalMatrixToAdelic` is injective. -/
theorem rationalMatrixToAdelic_injective (n m : ℕ) (F : Type*) [Field F] [NumberField F] :
    Function.Injective (rationalMatrixToAdelic n m F) := fun _ _ h =>
  Matrix.ext fun i j =>
    AdeleRing.algebraMap_injective (RingOfIntegers F) F (congr_fun (congr_fun h i) j)

/-- Diagonal rational unipotent radical homomorphism `M_{n × m}(F) →* GL_{Fin n ⊕ Fin m}(𝔸_F)`. -/
@[expose] noncomputable def rationalUpperRadicalHom (n m : ℕ) (F : Type*) [Field F]
    [NumberField F] :
    Multiplicative (Matrix (Fin n) (Fin m) F) →*
      Matrix.GeneralLinearGroup (Fin n ⊕ Fin m) (AdeleRing (RingOfIntegers F) F) :=
  (adelicUpperRadicalHom n m F).comp (AddMonoidHom.toMultiplicative (rationalMatrixToAdelic n m F))

/-- Injectivity of `rationalUpperRadicalHom` for all ranks `n, m : ℕ` and number fields `F`. -/
theorem rationalUpperRadicalHom_injective (n m : ℕ) (F : Type*) [Field F] [NumberField F] :
    Function.Injective (rationalUpperRadicalHom n m F) := by
  intro X₁ X₂ h
  apply Multiplicative.toAdd.injective
  exact rationalMatrixToAdelic_injective n m F (adelicUpperRadicalHom_injective n m F h |>
    Multiplicative.ofAdd.injective)

/-- Diagonal rational Levi homomorphism `GL_n(F) × GL_m(F) →* GL_{Fin n ⊕ Fin m}(𝔸_F)`. -/
@[expose] noncomputable def rationalLeviHom (n m : ℕ) (F : Type*) [Field F] [NumberField F] :
    Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin m) F →*
      Matrix.GeneralLinearGroup (Fin n ⊕ Fin m) (AdeleRing (RingOfIntegers F) F) :=
  (adelicMaximalLeviHom n m F).comp (MonoidHom.prodMap
    (Matrix.GeneralLinearGroup.map (algebraMap F (AdeleRing (RingOfIntegers F) F)))
    (Matrix.GeneralLinearGroup.map (algebraMap F (AdeleRing (RingOfIntegers F) F))))

/-- Injectivity of `rationalLeviHom` for all ranks `n, m : ℕ` and number fields `F`. -/
theorem rationalLeviHom_injective (n m : ℕ) (F : Type*) [Field F] [NumberField F] :
    Function.Injective (rationalLeviHom n m F) := by
  intro γ₁ γ₂ h
  have hp := adelicMaximalLeviHom_injective n m F h
  refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
  · exact AdeleRing.algebraMap_injective (RingOfIntegers F) F (congr_fun (congr_fun (congr_arg
      (fun g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (RingOfIntegers F) F) =>
        (g : Matrix (Fin n) (Fin n) (AdeleRing (RingOfIntegers F) F)))
      (congr_arg Prod.fst hp)) i) j)
  · exact AdeleRing.algebraMap_injective (RingOfIntegers F) F (congr_fun (congr_fun (congr_arg
      (fun g : Matrix.GeneralLinearGroup (Fin m) (AdeleRing (RingOfIntegers F) F) =>
        (g : Matrix (Fin m) (Fin m) (AdeleRing (RingOfIntegers F) F)))
      (congr_arg Prod.snd hp)) i) j)

/-- Adelic-rational Levi conjugation equivariance in `GL_{Fin n ⊕ Fin m}(𝔸_F)`:
`ι^F(γ₁, γ₂) * u^F(X) * ι^F(γ₁, γ₂)⁻¹ = u^F(γ₁ * X * γ₂⁻¹)`. -/
theorem rationalLeviHom_conj_rationalUpperRadicalHom (n m : ℕ) {F : Type*} [Field F] [NumberField F]
    (γ : Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin m) F)
    (X : Multiplicative (Matrix (Fin n) (Fin m) F)) :
    rationalLeviHom n m F γ * rationalUpperRadicalHom n m F X * (rationalLeviHom n m F γ)⁻¹ =
      rationalUpperRadicalHom n m F
        (Multiplicative.ofAdd (γ.1.1 * Multiplicative.toAdd X * (γ.2⁻¹).1)) := by
  let φ : F →+* AdeleRing (RingOfIntegers F) F := algebraMap F (AdeleRing (RingOfIntegers F) F)
  change adelicMaximalLeviHom n m F
      (Matrix.GeneralLinearGroup.map φ γ.1, Matrix.GeneralLinearGroup.map φ γ.2) *
    adelicUpperRadicalHom n m F (Multiplicative.ofAdd ((Multiplicative.toAdd X).map φ)) *
    (adelicMaximalLeviHom n m F
      (Matrix.GeneralLinearGroup.map φ γ.1, Matrix.GeneralLinearGroup.map φ γ.2))⁻¹ =
    adelicUpperRadicalHom n m F
      (Multiplicative.ofAdd ((γ.1.1 * Multiplicative.toAdd X * (γ.2⁻¹).1).map φ))
  rw [adelicMaximalLeviHom, adelicUpperRadicalHom,
    ShahidiPlancherel.maximalLeviHom_conj_upperRadicalHom]
  congr 1
  apply Multiplicative.toAdd.injective
  have h1 : (Matrix.GeneralLinearGroup.map φ γ.1).1 = γ.1.1.map φ := Matrix.ext fun _ _ => rfl
  have h2 : ((Matrix.GeneralLinearGroup.map φ γ.2)⁻¹).1 = (γ.2⁻¹).1.map φ := by
    rw [← map_inv]
    exact Matrix.ext fun _ _ => rfl
  change (Matrix.GeneralLinearGroup.map φ γ.1).1 * (Multiplicative.toAdd X).map φ *
      ((Matrix.GeneralLinearGroup.map φ γ.2)⁻¹).1 =
    (γ.1.1 * Multiplicative.toAdd X * (γ.2⁻¹).1).map φ
  rw [h1, h2, ← Matrix.map_mul, ← Matrix.map_mul]

/-- Automorphic continuity and invariance condition on `ψ : 𝔸_F → ℂˣ`: `ψ` is continuous on the
adele ring `𝔸_F` and trivial on all principal adeles `F`. -/
@[expose] def IsAutomorphicAddChar (F : Type*) [Field F] [NumberField F]
    (ψ : Multiplicative (AdeleRing (RingOfIntegers F) F) →* ℂˣ) : Prop :=
  Continuous (ψ ∘ Multiplicative.ofAdd) ∧
    ∀ x : F, ψ (Multiplicative.ofAdd (algebraMap F (AdeleRing (RingOfIntegers F) F) x)) = 1

/-- Adelic `(n, m)`-interface radical character `U ↦ ψ(U_{n - 1, 0})` for `n, m ≥ 1`. -/
@[expose] def adelicInterfaceChar (n m : ℕ) [NeZero n] [NeZero m]
    {F : Type*} [Field F] [NumberField F]
    (ψ : Multiplicative (AdeleRing (RingOfIntegers F) F) →* ℂˣ) :
    Multiplicative (Matrix (Fin n) (Fin m) (AdeleRing (RingOfIntegers F) F)) →* ℂˣ where
  toFun U := ψ (Multiplicative.ofAdd
    ((Multiplicative.toAdd U)
      ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero NeZero.out) Nat.one_pos⟩
      ⟨0, Nat.pos_of_ne_zero NeZero.out⟩))
  map_one' := by simp
  map_mul' U₁ U₂ := by
    change ψ (Multiplicative.ofAdd ((Multiplicative.toAdd U₁ + Multiplicative.toAdd U₂) _ _)) = _
    rw [Matrix.add_apply, ofAdd_add, map_mul]

/-- Evaluation formula for `adelicInterfaceChar`. -/
@[scoped simp] lemma adelicInterfaceChar_apply (n m : ℕ) [NeZero n] [NeZero m]
    {F : Type*} [Field F] [NumberField F]
    (ψ : Multiplicative (AdeleRing (RingOfIntegers F) F) →* ℂˣ)
    (U : Multiplicative (Matrix (Fin n) (Fin m) (AdeleRing (RingOfIntegers F) F))) :
    adelicInterfaceChar n m ψ U = ψ (Multiplicative.ofAdd
      ((Multiplicative.toAdd U)
        ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero NeZero.out) Nat.one_pos⟩
        ⟨0, Nat.pos_of_ne_zero NeZero.out⟩)) := rfl

/-- Continuity of `adelicInterfaceChar n m ψ` on `M_{n × m}(𝔸_F)` whenever `ψ` is continuous on
`𝔸_F`. -/
theorem continuous_adelicInterfaceChar (n m : ℕ) [NeZero n] [NeZero m]
    {F : Type*} [Field F] [NumberField F]
    {ψ : Multiplicative (AdeleRing (RingOfIntegers F) F) →* ℂˣ}
    (hψ : Continuous (ψ ∘ Multiplicative.ofAdd)) :
    Continuous (adelicInterfaceChar n m ψ ∘ Multiplicative.ofAdd) := by
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero NeZero.out) Nat.one_pos⟩
  let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero NeZero.out⟩
  exact hψ.comp ((continuous_apply j₀).comp (continuous_apply i₀))

/-- When `ψ` is automorphic, `adelicInterfaceChar n m ψ` vanishes on `M_{n × m}(F)`. -/
theorem adelicInterfaceChar_rational_eq_one (n m : ℕ) [NeZero n] [NeZero m]
    {F : Type*} [Field F] [NumberField F]
    {ψ : Multiplicative (AdeleRing (RingOfIntegers F) F) →* ℂˣ}
    (hψ : IsAutomorphicAddChar F ψ) (X : Matrix (Fin n) (Fin m) F) :
    adelicInterfaceChar n m ψ (Multiplicative.ofAdd (rationalMatrixToAdelic n m F X)) = 1 :=
  hψ.2 _

/-- Left rational translation invariance of `adelicInterfaceChar n m ψ` under `M_{n × m}(F)`. -/
theorem adelicInterfaceChar_translate_rational (n m : ℕ) [NeZero n] [NeZero m]
    {F : Type*} [Field F] [NumberField F]
    {ψ : Multiplicative (AdeleRing (RingOfIntegers F) F) →* ℂˣ}
    (hψ : IsAutomorphicAddChar F ψ) (X : Matrix (Fin n) (Fin m) F)
    (U : Matrix (Fin n) (Fin m) (AdeleRing (RingOfIntegers F) F)) :
    adelicInterfaceChar n m ψ (Multiplicative.ofAdd (rationalMatrixToAdelic n m F X + U)) =
      adelicInterfaceChar n m ψ (Multiplicative.ofAdd U) := by
  rw [ofAdd_add, map_mul, adelicInterfaceChar_rational_eq_one n m hψ X, one_mul]

/-- For all `n, m ≥ 1`, `adelicInterfaceChar n m ψ ≠ 1` if and only if `ψ ≠ 1`. -/
theorem adelicInterfaceChar_nontrivial_iff (n m : ℕ) [NeZero n] [NeZero m]
    {F : Type*} [Field F] [NumberField F]
    (ψ : Multiplicative (AdeleRing (RingOfIntegers F) F) →* ℂˣ) :
    adelicInterfaceChar n m ψ ≠ 1 ↔ ψ ≠ 1 := by
  refine ⟨fun h hψ => h (MonoidHom.ext fun U => by simp [hψ]),
    fun hψ h => hψ ?_⟩
  apply MonoidHom.ext
  intro a
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero NeZero.out) Nat.one_pos⟩
  let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero NeZero.out⟩
  let U : Matrix (Fin n) (Fin m) (AdeleRing (RingOfIntegers F) F) :=
    Matrix.single i₀ j₀ (Multiplicative.toAdd a)
  have hu : adelicInterfaceChar n m ψ (Multiplicative.ofAdd U) = 1 := by
    rw [h]
    rfl
  rw [adelicInterfaceChar_apply] at hu
  simpa [U, i₀, j₀] using hu

/-- Scalar action of the adelic unipotent radical `M_{n × m}(𝔸_F)` on a complex vector space `V`
by the interface character `adelicInterfaceChar n m ψ`. -/
@[expose] def interfaceCharAction (n m : ℕ) [NeZero n] [NeZero m]
    {F : Type*} [Field F] [NumberField F]
    (ψ : Multiplicative (AdeleRing (RingOfIntegers F) F) →* ℂˣ)
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Multiplicative (Matrix (Fin n) (Fin m) (AdeleRing (RingOfIntegers F) F)) →* (V →ₗ[ℂ] V) where
  toFun u := (adelicInterfaceChar n m ψ u : ℂ) • LinearMap.id
  map_one' := by
    ext v
    simp
  map_mul' u₁ u₂ := by
    ext v
    change (adelicInterfaceChar n m ψ (u₁ * u₂) : ℂ) • v =
      (adelicInterfaceChar n m ψ u₁ : ℂ) • ((adelicInterfaceChar n m ψ u₂ : ℂ) • v)
    simp [map_mul, mul_smul]

/-- Every number field `F` has a nonempty spectrum of height-one prime ideals of `𝓞 F`. -/
theorem nonempty_heightOneSpectrum_ringOfIntegers (F : Type*) [Field F] [NumberField F] :
    Nonempty (HeightOneSpectrum (RingOfIntegers F)) := by
  have hnf : ¬ IsField (RingOfIntegers F) := NumberField.RingOfIntegers.not_isField F
  rw [Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top] at hnf
  obtain ⟨I, hbot, htop⟩ := hnf
  obtain ⟨M, hmax, hIM⟩ := Ideal.exists_le_maximal I htop.ne
  exact ⟨⟨M, hmax.isPrime, (lt_of_lt_of_le hbot hIM).ne'⟩⟩

/-- Canonical continuous unitary non-degenerate automorphic additive character `ψ_F : 𝔸_F →* ℂˣ`
for any number field `F`, defined from Tate's global adelic trace character
`NumberField.AdelicTheta.Global.adelicChar`. -/
noncomputable def canonicalAutomorphicAddChar (F : Type*) [Field F] [NumberField F] :
    Multiplicative (AdeleRing (RingOfIntegers F) F) →* ℂˣ where
  toFun a :=
    Units.mk0 (NumberField.AdelicTheta.Global.adelicChar F (Multiplicative.toAdd a))
      (norm_pos_iff.mp (by rw [NumberField.AdelicTheta.Global.norm_adelicChar]; exact zero_lt_one))
  map_one' := Units.ext (NumberField.AdelicTheta.Global.adelicChar_zero F)
  map_mul' a₁ a₂ := Units.ext (NumberField.AdelicTheta.Global.adelicChar_add F _ _)

/-- Every value of `canonicalAutomorphicAddChar F` lies on the unit circle (`‖ψ_F(a)‖ = 1`). -/
theorem norm_canonicalAutomorphicAddChar (F : Type*) [Field F] [NumberField F]
    (a : Multiplicative (AdeleRing (RingOfIntegers F) F)) :
    ‖(canonicalAutomorphicAddChar F a : ℂ)‖ = 1 :=
  NumberField.AdelicTheta.Global.norm_adelicChar F (Multiplicative.toAdd a)

/-- `canonicalAutomorphicAddChar F` is continuous on the adele ring `𝔸_F`. -/
theorem continuous_canonicalAutomorphicAddChar (F : Type*) [Field F] [NumberField F] :
    Continuous (canonicalAutomorphicAddChar F ∘ Multiplicative.ofAdd) := by
  rw [Units.continuous_iff]
  refine ⟨NumberField.AdelicTheta.Global.continuous_adelicChar F, ?_⟩
  have hne : ∀ a : AdeleRing (RingOfIntegers F) F,
      NumberField.AdelicTheta.Global.adelicChar F a ≠ 0 := fun a =>
    norm_pos_iff.mp (by rw [NumberField.AdelicTheta.Global.norm_adelicChar]; exact zero_lt_one)
  simp only [Function.comp_apply, Units.val_inv_eq_inv_val]
  exact (NumberField.AdelicTheta.Global.continuous_adelicChar F).inv₀ hne

/-- `canonicalAutomorphicAddChar F` is a continuous automorphic additive character trivial on every
principal adele `x ∈ F`. -/
theorem isAutomorphicAddChar_canonical (F : Type*) [Field F] [NumberField F] :
    IsAutomorphicAddChar F (canonicalAutomorphicAddChar F) :=
  ⟨continuous_canonicalAutomorphicAddChar F, fun x =>
    Units.ext (NumberField.AdelicTheta.Global.adelicChar_algebraMap F x)⟩

/-- `canonicalAutomorphicAddChar F` is strictly non-degenerate (`≠ 1`) for every number field `F`.
-/
theorem canonicalAutomorphicAddChar_ne_one (F : Type*) [Field F] [NumberField F] :
    canonicalAutomorphicAddChar F ≠ 1 := by
  intro h
  have hd_pos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hd_ne : (Module.finrank ℚ F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let r : ℚ := (2 * (Module.finrank ℚ F : ℚ))⁻¹
  let q : F := algebraMap ℚ F r
  let a₀ : Multiplicative (AdeleRing (RingOfIntegers F) F) :=
    Multiplicative.ofAdd ((algebraMap F (InfiniteAdeleRing F) q, 0))
  have ha₀ : canonicalAutomorphicAddChar F a₀ = 1 := by
    rw [h]
    rfl
  have hval : (canonicalAutomorphicAddChar F a₀ : ℂ) = 1 := congr_arg Units.val ha₀
  change NumberField.AdelicTheta.Global.infAdeleChar F
      (algebraMap F (InfiniteAdeleRing F) q) *
    NumberField.AdelicTheta.Global.finAdeleChar F 0 = 1 at hval
  rw [NumberField.AdelicTheta.Global.finAdeleChar_zero, mul_one,
    NumberField.AdelicTheta.Global.infAdeleChar_algebraMap] at hval
  have htr : Algebra.trace ℚ F q = (1 / 2 : ℚ) := by
    have hq : q = r • (1 : F) := by simp [q, Algebra.smul_def]
    have htr1 : Algebra.trace ℚ F (1 : F) = (Module.finrank ℚ F : ℚ) := by
      rw [Algebra.trace_apply, map_one]
      exact LinearMap.trace_id ℚ F
    rw [hq, map_smul, smul_eq_mul, htr1]
    dsimp [r]
    field_simp [hd_ne]
  rw [htr] at hval
  have harg : (((1 / 2 : ℚ) : ℝ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [harg, Real.fourierChar_apply] at hval
  have hmul : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    push_cast
    ring
  rw [hmul, Complex.exp_pi_mul_I] at hval
  norm_num at hval

/-! ### 2. Right-Half-Plane Horizontal Ray Convergence and Boundary Cancellation -/

/-- Horizontal right-hand approach `ε + I * t → I * t` in `ℂ` as `ε → 0⁺` in `(0, ∞)`. -/
theorem tendsto_posReal_add_mul_I (t : ℝ) :
    Filter.Tendsto (fun ε : ℝ => (ε : ℂ) + Complex.I * (t : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.I * (t : ℂ))) := by
  have hcont : Continuous (fun ε : ℝ => (ε : ℂ) + Complex.I * (t : ℂ)) :=
    Complex.continuous_ofReal.add continuous_const
  have htend : Filter.Tendsto (fun ε : ℝ => (ε : ℂ) + Complex.I * (t : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((0 : ℝ) : ℂ) + Complex.I * (t : ℂ))) :=
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  simpa using htend

/-- Boundary multiplicative continuation: if `L(1 + s) ≠ 0` and `E(s) = W(s) / L(1 + s)` on
`0 < s.re`, and `E`, `s ↦ L(1 + s)`, and `W` are continuous at `I * t`, then
`E(I * t) * L(1 + I * t) = W(I * t)`. -/
theorem boundary_mul_eq_of_rightHalfPlane_div {E L W : ℂ → ℂ} {t : ℝ}
    (hL : ∀ s : ℂ, 0 < s.re → L (1 + s) ≠ 0)
    (hdiv : ∀ s : ℂ, 0 < s.re → E s = W s / L (1 + s))
    (hE_cont : ContinuousAt E (Complex.I * (t : ℂ)))
    (hL_cont : ContinuousAt (fun s : ℂ => L (1 + s)) (Complex.I * (t : ℂ)))
    (hW_cont : ContinuousAt W (Complex.I * (t : ℂ))) :
    E (Complex.I * (t : ℂ)) * L (1 + Complex.I * (t : ℂ)) = W (Complex.I * (t : ℂ)) := by
  let ray : ℝ → ℂ := fun ε => (ε : ℂ) + Complex.I * (t : ℂ)
  have hray := tendsto_posReal_add_mul_I t
  have hprod_lim : Filter.Tendsto (fun ε : ℝ => E (ray ε) * L (1 + ray ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (E (Complex.I * (t : ℂ)) * L (1 + Complex.I * (t : ℂ)))) :=
    (hE_cont.mul hL_cont).tendsto.comp hray
  have hW_lim : Filter.Tendsto (fun ε : ℝ => W (ray ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (W (Complex.I * (t : ℂ)))) :=
    hW_cont.tendsto.comp hray
  have hev : (fun ε : ℝ => E (ray ε) * L (1 + ray ε)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ => W (ray ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hre : 0 < (ray ε).re := by simpa [ray] using hε
    rw [hdiv (ray ε) hre, div_mul_cancel₀ _ (hL (ray ε) hre)]
  exact tendsto_nhds_unique hprod_lim (hW_lim.congr' hev.symm)

/-- Strict boundary nonvanishing consequence when `W(I * t) ≠ 0`: `L(1 + I * t) ≠ 0`,
`E(I * t) ≠ 0`, and `E(I * t) = W(I * t) / L(1 + I * t)`. -/
theorem boundary_ne_zero_of_rightHalfPlane_div {E L W : ℂ → ℂ} {t : ℝ}
    (hL : ∀ s : ℂ, 0 < s.re → L (1 + s) ≠ 0)
    (hdiv : ∀ s : ℂ, 0 < s.re → E s = W s / L (1 + s))
    (hE_cont : ContinuousAt E (Complex.I * (t : ℂ)))
    (hL_cont : ContinuousAt (fun s : ℂ => L (1 + s)) (Complex.I * (t : ℂ)))
    (hW_cont : ContinuousAt W (Complex.I * (t : ℂ)))
    (hW_ne : W (Complex.I * (t : ℂ)) ≠ 0) :
    L (1 + Complex.I * (t : ℂ)) ≠ 0 ∧ E (Complex.I * (t : ℂ)) ≠ 0 ∧
      E (Complex.I * (t : ℂ)) = W (Complex.I * (t : ℂ)) / L (1 + Complex.I * (t : ℂ)) := by
  have hmul := boundary_mul_eq_of_rightHalfPlane_div hL hdiv hE_cont hL_cont hW_cont
  have hL_ne : L (1 + Complex.I * (t : ℂ)) ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hW_ne)
  have hE_ne : E (Complex.I * (t : ℂ)) ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ hW_ne)
  exact ⟨hL_ne, hE_ne, eq_div_of_mul_eq hL_ne hmul⟩

/-! ### 3. Global Maximal-Parabolic Eisenstein–Whittaker Interface and Unit-Line Nonvanishing -/

/-- Axiomatic global maximal-parabolic Eisenstein–Whittaker interface over a number field `F`,
positive ranks `(n, m)`, finite ramified prime set `S`, and global section space `Sec`,
bundling a continuous nontrivial automorphic additive character `ψ`, an adelic unipotent radical
action on `Sec`, a `ψ_{n,m}`-equivariant global Whittaker Fourier coefficient `E_ψ(s)`, local
Whittaker functionals, partial Rankin–Selberg $L$-functions, and the Casselman–Shalika and
local-global intertwining identities of Shahidi (1981, §4; 1990, §3) without assuming unit-line
$L$-function nonvanishing. -/
structure EisensteinWhittakerSeries (F : Type*) [Field F] [NumberField F]
    (n m : ℕ) [NeZero n] [NeZero m] (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (Sec : Type*) [AddCommGroup Sec] [Module ℂ Sec] where
  /-- Non-degenerate continuous global automorphic additive character `ψ : 𝔸_F →* ℂˣ`. -/
  psi : Multiplicative (AdeleRing (RingOfIntegers F) F) →* ℂˣ
  /-- Continuity and automorphic triviality of `psi` on `F`. -/
  automorphic_psi : IsAutomorphicAddChar F psi
  /-- Non-degeneracy `psi ≠ 1`. -/
  nontrivial_psi : psi ≠ 1
  /-- Adelic upper unipotent radical action `M_{n × m}(𝔸_F) →* End_ℂ(Sec)` on global sections. -/
  unipotentAction :
    Multiplicative (Matrix (Fin n) (Fin m) (AdeleRing (RingOfIntegers F) F)) →* (Sec →ₗ[ℂ] Sec)
  /-- Global intertwining operator family `M(s) : Sec →ₗ[ℂ] Sec`. -/
  globalIntertwiner : ℂ → (Sec →ₗ[ℂ] Sec)
  /-- Global generic `ψ`-Whittaker Fourier coefficient `E_ψ(s) : Sec →ₗ[ℂ] ℂ`. -/
  whittakerFourier : ℂ → (Sec →ₗ[ℂ] ℂ)
  /-- `adelicInterfaceChar n m psi`-equivariance of `whittakerFourier s` under `unipotentAction`. -/
  whittakerFourier_unipotent :
    ∀ (s : ℂ) (u : Multiplicative (Matrix (Fin n) (Fin m) (AdeleRing (RingOfIntegers F) F)))
      (f : Sec),
      whittakerFourier s (unipotentAction u f) =
        (adelicInterfaceChar n m psi u : ℂ) * whittakerFourier s f
  /-- Archimedean local Whittaker functional `W_∞(s) : Sec →ₗ[ℂ] ℂ`. -/
  archWhittaker : ℂ → (Sec →ₗ[ℂ] ℂ)
  /-- Ramified non-archimedean local Whittaker functionals `W_v(s) : Sec →ₗ[ℂ] ℂ` for `v ∈ S`. -/
  ramifiedWhittaker : ∀ v ∈ S, ℂ → (Sec →ₗ[ℂ] ℂ)
  /-- Partial Rankin–Selberg $L$-function `L^S(w, π₁ × π₂^∨)`. -/
  partialL : ℂ → ℂ
  /-- Contragredient partial Rankin–Selberg $L$-function `L^S(w, π₁^∨ × π₂)`. -/
  dualPartialL : ℂ → ℂ
  /-- Archimedean Shahidi local coefficient `C_∞(s)`. -/
  archShahidiCoeff : ℂ → ℂ
  /-- Ramified local Shahidi coefficients `C_v(s)` for `v ∈ S`. -/
  localShahidiCoeff : ∀ v ∈ S, ℂ → ℂ
  /-- Residue field cardinalities `q_v > 1` at `v ∈ S`. -/
  localBase : ∀ v ∈ S, ℝ
  /-- Positivity `1 < q_v` at each `v ∈ S`. -/
  one_lt_localBase : ∀ v (hv : v ∈ S), 1 < localBase v hv
  /-- Left rank-`n` local Satake parameters at `v ∈ S`. -/
  localSatakeLeft : ∀ v ∈ S, Fin n → ℂ
  /-- Right rank-`m` local Satake parameters at `v ∈ S`. -/
  localSatakeRight : ∀ v ∈ S, Fin m → ℂ
  /-- Left archimedean continuous parameter `μ : Fin n → ℂ`. -/
  archShiftLeft : Fin n → ℂ
  /-- Right archimedean continuous parameter `ν : Fin m → ℂ`. -/
  archShiftRight : Fin m → ℂ
  /-- Left archimedean angular weight `k₁ : Fin n → ℤ`. -/
  archWeightLeft : Fin n → ℤ
  /-- Right archimedean angular weight `k₂ : Fin m → ℤ`. -/
  archWeightRight : Fin m → ℤ
  /-- Regular imaginary-axis ordinate locus `t ∈ regularAxis`. -/
  regularAxis : Set ℝ
  /-- Holomorphic domain for the global intertwining operator and local Shahidi coefficients. -/
  feSet : Set ℂ
  /-- Euler product convergence nonvanishing of `partialL` strictly in `1 < w.re`. -/
  partialL_ne_zero_of_one_lt_re : ∀ w : ℂ, 1 < w.re → partialL w ≠ 0
  /-- Casselman–Shalika unramified Fourier expansion in `0 < s.re`. -/
  casselman_shalika :
    ∀ (s : ℂ) (f : Sec), 0 < s.re →
      whittakerFourier s f =
        (archWhittaker s f * ∏ v ∈ S.attach, ramifiedWhittaker v.1 v.2 s f) / partialL (1 + s)
  /-- Global Eisenstein Whittaker functional equation `E_ψ(-s, M(s) f) = E_ψ(s, f)` on `feSet`. -/
  whittaker_functional_eq :
    ∀ s ∈ feSet, ∀ f : Sec, whittakerFourier (-s) (globalIntertwiner s f) = whittakerFourier s f
  /-- Local-global intertwining relation on `s ∈ feSet`. -/
  crude_intertwining_eq :
    ∀ s ∈ feSet, ∀ f : Sec,
      partialL (1 + s) * dualPartialL (1 - s) *
          ((archShahidiCoeff s * ∏ v ∈ S.attach, localShahidiCoeff v.1 v.2 s) *
            whittakerFourier (-s) (globalIntertwiner s f)) =
        partialL s * (archWhittaker s f * ∏ v ∈ S.attach, ramifiedWhittaker v.1 v.2 s f)
  /-- Continuity of `s ↦ whittakerFourier s f` at `I * t` for `t ∈ regularAxis`. -/
  continuousAt_whittakerFourier :
    ∀ t ∈ regularAxis, ∀ f : Sec, ContinuousAt (fun s => whittakerFourier s f) (Complex.I * (t : ℂ))
  /-- Continuity of `s ↦ partialL (1 + s)` at `I * t` for `t ∈ regularAxis`. -/
  continuousAt_partialL_shift :
    ∀ t ∈ regularAxis, ContinuousAt (fun s => partialL (1 + s)) (Complex.I * (t : ℂ))
  /-- Continuity of `s ↦ archWhittaker s f` at `I * t` for `t ∈ regularAxis`. -/
  continuousAt_archWhittaker :
    ∀ t ∈ regularAxis, ∀ f : Sec, ContinuousAt (fun s => archWhittaker s f) (Complex.I * (t : ℂ))
  /-- Continuity of `s ↦ ramifiedWhittaker v hv s f` at `I * t` for `t ∈ regularAxis`. -/
  continuousAt_ramifiedWhittaker :
    ∀ t ∈ regularAxis, ∀ (v : HeightOneSpectrum (RingOfIntegers F)) (hv : v ∈ S) (f : Sec),
      ContinuousAt (fun s => ramifiedWhittaker v hv s f) (Complex.I * (t : ℂ))
  /-- Local Kirillov–Whittaker non-degeneracy at `I * t` for every `t ∈ regularAxis`. -/
  exists_nonvanishing_section :
    ∀ t ∈ regularAxis, ∃ f : Sec,
      archWhittaker (Complex.I * (t : ℂ)) f ≠ 0 ∧
        ∀ (v : HeightOneSpectrum (RingOfIntegers F)) (hv : v ∈ S),
          ramifiedWhittaker v hv (Complex.I * (t : ℂ)) f ≠ 0

section EisensteinTheorems
variable {F : Type*} [Field F] [NumberField F] {n m : ℕ} [NeZero n] [NeZero m]
  {S : Finset (HeightOneSpectrum (RingOfIntegers F))}
  {Sec : Type*} [AddCommGroup Sec] [Module ℂ Sec]

/-- Combined archimedean and finite-`S` local Whittaker product `W_tot(s, f)`. -/
@[expose] noncomputable def EisensteinWhittakerSeries.ramifiedTotal
    (E : EisensteinWhittakerSeries F n m S Sec) (s : ℂ) (f : Sec) : ℂ :=
  E.archWhittaker s f * ∏ v ∈ S.attach, E.ramifiedWhittaker v.1 v.2 s f

/-- Combined archimedean and finite-`S` Shahidi local coefficient product `C_tot(s)`. -/
@[expose] noncomputable def EisensteinWhittakerSeries.shahidiTotalCoeff
    (E : EisensteinWhittakerSeries F n m S Sec) (s : ℂ) : ℂ :=
  E.archShahidiCoeff s * ∏ v ∈ S.attach, E.localShahidiCoeff v.1 v.2 s

/-- Full finite Rankin–Selberg $L$-function `L(w) = L^S(w) * ∏_{v ∈ S} L_{q_v}(α_v, β_v; w)`. -/
@[expose] noncomputable def EisensteinWhittakerSeries.fullL
    (E : EisensteinWhittakerSeries F n m S Sec) (w : ℂ) : ℂ :=
  E.partialL w * ∏ v ∈ S.attach,
    ShahidiPlancherel.localLFactor (E.localBase v.1 v.2)
      (E.localSatakeLeft v.1 v.2) (E.localSatakeRight v.1 v.2) w

/-- Archimedean Gamma factor `L_∞(w)` attached to `E`. -/
@[expose] noncomputable def EisensteinWhittakerSeries.archFactor
    (E : EisensteinWhittakerSeries F n m S Sec) (w : ℂ) : ℂ :=
  ShahidiPlancherel.archimedeanComplexLFactor
    E.archShiftLeft E.archShiftRight E.archWeightLeft E.archWeightRight w

/-- Completed global Rankin–Selberg $L$-function `Λ(w) = L_∞(w) * L(w)`. -/
@[expose] noncomputable def EisensteinWhittakerSeries.completedL
    (E : EisensteinWhittakerSeries F n m S Sec) (w : ℂ) : ℂ :=
  E.archFactor w * E.fullL w

/-- Invariance of the global Whittaker Fourier coefficient `E.whittakerFourier s` under the
rational unipotent radical `M_{n × m}(F)`, deduced from `E.automorphic_psi` and
`E.whittakerFourier_unipotent`. -/
theorem EisensteinWhittakerSeries.whittakerFourier_rational_invariant
    (E : EisensteinWhittakerSeries F n m S Sec) (s : ℂ) (X : Matrix (Fin n) (Fin m) F)
    (f : Sec) :
    E.whittakerFourier s
        (E.unipotentAction (Multiplicative.ofAdd (rationalMatrixToAdelic n m F X)) f) =
      E.whittakerFourier s f := by
  rw [E.whittakerFourier_unipotent, adelicInterfaceChar_rational_eq_one n m E.automorphic_psi X,
    Units.val_one, one_mul]

/-- Left rational unipotent translation invariance of `E.whittakerFourier s` under
`U ↦ j_{n,m}(X) + U`. -/
theorem EisensteinWhittakerSeries.whittakerFourier_translate_rational
    (E : EisensteinWhittakerSeries F n m S Sec) (s : ℂ) (X : Matrix (Fin n) (Fin m) F)
    (U : Matrix (Fin n) (Fin m) (AdeleRing (RingOfIntegers F) F)) (f : Sec) :
    E.whittakerFourier s
        (E.unipotentAction (Multiplicative.ofAdd (rationalMatrixToAdelic n m F X + U)) f) =
      E.whittakerFourier s (E.unipotentAction (Multiplicative.ofAdd U) f) := by
  rw [E.whittakerFourier_unipotent, E.whittakerFourier_unipotent,
    adelicInterfaceChar_translate_rational n m E.automorphic_psi X U]

private lemma continuousAt_finset_prod {ι : Type*} (u : Finset ι)
    {g : ι → ℂ → ℂ} {z : ℂ} (hg : ∀ i ∈ u, ContinuousAt (g i) z) :
    ContinuousAt (fun w => ∏ i ∈ u, g i w) z := by
  induction u using Finset.cons_induction with
  | empty => exact continuousAt_const
  | cons a r har ih =>
    have hmul := (hg a (Finset.mem_cons_self a r)).mul
      (ih (fun i hi => hg i (Finset.mem_cons_of_mem hi)))
    have heq : (fun w => ∏ i ∈ Finset.cons a r har, g i w) =
        fun w => g a w * ∏ i ∈ r, g i w := funext fun _ => Finset.prod_cons har
    exact heq ▸ hmul

private lemma differentiableAt_finset_prod_gf {ι : Type*} (u : Finset ι)
    {g : ι → ℂ → ℂ} {z : ℂ} (hg : ∀ i ∈ u, DifferentiableAt ℂ (g i) z) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ u, g i w) z := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons a r har ih =>
    have hmul := (hg a (Finset.mem_cons_self a r)).mul
      (ih (fun i hi => hg i (Finset.mem_cons_of_mem hi)))
    have heq : (fun w => ∏ i ∈ Finset.cons a r har, g i w) =
        fun w => g a w * ∏ i ∈ r, g i w := funext fun _ => Finset.prod_cons har
    exact heq ▸ hmul

/-- Continuity of `s ↦ E.ramifiedTotal s f` at `I * t` for every `t ∈ E.regularAxis`. -/
theorem EisensteinWhittakerSeries.continuousAt_ramifiedTotal
    (E : EisensteinWhittakerSeries F n m S Sec) {t : ℝ} (ht : t ∈ E.regularAxis) (f : Sec) :
    ContinuousAt (fun s => E.ramifiedTotal s f) (Complex.I * (t : ℂ)) :=
  (E.continuousAt_archWhittaker t ht f).mul
    (continuousAt_finset_prod S.attach fun v _ => E.continuousAt_ramifiedWhittaker t ht v.1 v.2 f)

/-- At every `t ∈ E.regularAxis`, some section `f : Sec` satisfies `E.ramifiedTotal (I * t) f ≠ 0`.
-/
theorem EisensteinWhittakerSeries.exists_ramifiedTotal_ne_zero
    (E : EisensteinWhittakerSeries F n m S Sec) {t : ℝ} (ht : t ∈ E.regularAxis) :
    ∃ f : Sec, E.ramifiedTotal (Complex.I * (t : ℂ)) f ≠ 0 := by
  obtain ⟨f, harch, hram⟩ := E.exists_nonvanishing_section t ht
  refine ⟨f, mul_ne_zero harch ?_⟩
  rw [Finset.prod_ne_zero_iff]
  exact fun v _ => hram v.1 v.2

/-- Exact boundary Fourier product identity `E_ψ(I * t, f) * L^S(1 + I * t) = W_tot(I * t, f)`. -/
theorem EisensteinWhittakerSeries.boundary_product_eq
    (E : EisensteinWhittakerSeries F n m S Sec) {t : ℝ} (ht : t ∈ E.regularAxis) (f : Sec) :
    E.whittakerFourier (Complex.I * (t : ℂ)) f * E.partialL (1 + Complex.I * (t : ℂ)) =
      E.ramifiedTotal (Complex.I * (t : ℂ)) f := by
  apply boundary_mul_eq_of_rightHalfPlane_div
    (E := fun s => E.whittakerFourier s f) (L := E.partialL) (W := fun s => E.ramifiedTotal s f)
  · intro s hs
    apply E.partialL_ne_zero_of_one_lt_re
    simp only [Complex.add_re, Complex.one_re]
    linarith
  · exact fun s hs => E.casselman_shalika s f hs
  · exact E.continuousAt_whittakerFourier t ht f
  · exact E.continuousAt_partialL_shift t ht
  · exact E.continuousAt_ramifiedTotal ht f

/-- Partial-$L$ unit-line nonvanishing (the boundary continuation deduction of Shahidi 1981,
Theorem 5.1): at every regular ordinate `t ∈ E.regularAxis`, `E.partialL (1 + I * t) ≠ 0`. -/
theorem EisensteinWhittakerSeries.partialL_one_add_mul_I_ne_zero
    (E : EisensteinWhittakerSeries F n m S Sec) {t : ℝ} (ht : t ∈ E.regularAxis) :
    E.partialL (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨f, hf⟩ := E.exists_ramifiedTotal_ne_zero ht
  exact right_ne_zero_of_mul ((E.boundary_product_eq ht f).symm ▸ hf)

/-- Generic Eisenstein Whittaker nonvanishing along the unitary axis: for every `t ∈ E.regularAxis`,
some global section `f : Sec` satisfies `E.whittakerFourier (I * t) f ≠ 0`. -/
theorem EisensteinWhittakerSeries.exists_whittakerFourier_imaginary_ne_zero
    (E : EisensteinWhittakerSeries F n m S Sec) {t : ℝ} (ht : t ∈ E.regularAxis) :
    ∃ f : Sec, E.whittakerFourier (Complex.I * (t : ℂ)) f ≠ 0 := by
  obtain ⟨f, hf⟩ := E.exists_ramifiedTotal_ne_zero ht
  exact ⟨f, left_ne_zero_of_mul ((E.boundary_product_eq ht f).symm ▸ hf)⟩

/-- Nontriviality of the adelic unipotent action on boundary Whittaker coefficients: for every
`t ∈ E.regularAxis`, `E.nontrivial_psi` and boundary nonvanishing yield an adelic radical element
`u` and section `f` with `E_ψ(I * t, u · f) ≠ E_ψ(I * t, f)`. -/
theorem EisensteinWhittakerSeries.exists_unipotent_whittakerFourier_ne
    (E : EisensteinWhittakerSeries F n m S Sec) {t : ℝ} (ht : t ∈ E.regularAxis) :
    ∃ (u : Multiplicative (Matrix (Fin n) (Fin m) (AdeleRing (RingOfIntegers F) F))) (f : Sec),
      E.whittakerFourier (Complex.I * (t : ℂ)) (E.unipotentAction u f) ≠
        E.whittakerFourier (Complex.I * (t : ℂ)) f := by
  have hchar : adelicInterfaceChar n m E.psi ≠ 1 :=
    (adelicInterfaceChar_nontrivial_iff n m E.psi).mpr E.nontrivial_psi
  obtain ⟨u, hu⟩ : ∃ u, adelicInterfaceChar n m E.psi u ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hchar (MonoidHom.ext hall)
  obtain ⟨f, hf⟩ := E.exists_whittakerFourier_imaginary_ne_zero ht
  refine ⟨u, f, ?_⟩
  rw [E.whittakerFourier_unipotent]
  intro heq
  have h1 : ((adelicInterfaceChar n m E.psi u : ℂ) - 1) *
      E.whittakerFourier (Complex.I * (t : ℂ)) f = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp h1 with hsub | h0
  · exact hu (Units.ext (sub_eq_zero.mp hsub))
  · exact hf h0

/-- Boundary Casselman–Shalika quotient formula along `t ∈ E.regularAxis`. -/
theorem EisensteinWhittakerSeries.whittakerFourier_imaginary_eq_div
    (E : EisensteinWhittakerSeries F n m S Sec) {t : ℝ} (ht : t ∈ E.regularAxis) (f : Sec) :
    E.whittakerFourier (Complex.I * (t : ℂ)) f =
      E.ramifiedTotal (Complex.I * (t : ℂ)) f / E.partialL (1 + Complex.I * (t : ℂ)) :=
  eq_div_of_mul_eq (E.partialL_one_add_mul_I_ne_zero ht) (E.boundary_product_eq ht f)

/-- Full finite Rankin–Selberg $L$-function unit-line nonvanishing under Jacquet–Shalika bounds
`‖α_{v,i} * β_{v,j}‖ < q_v` at `v ∈ S`. -/
theorem EisensteinWhittakerSeries.fullL_one_add_mul_I_ne_zero
    (E : EisensteinWhittakerSeries F n m S Sec)
    (hjs : ∀ (v : HeightOneSpectrum (RingOfIntegers F)) (hv : v ∈ S) (i : Fin n) (j : Fin m),
      ‖E.localSatakeLeft v hv i * E.localSatakeRight v hv j‖ < E.localBase v hv)
    {t : ℝ} (ht : t ∈ E.regularAxis) :
    E.fullL (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  refine mul_ne_zero (E.partialL_one_add_mul_I_ne_zero ht) ?_
  rw [Finset.prod_ne_zero_iff]
  exact fun v _ => ShahidiPlancherel.localLFactor_one_add_mul_I_ne_zero
    (E.one_lt_localBase v.1 v.2) (hjs v.1 v.2) t

/-- Completed global Rankin–Selberg $L$-function unit-line nonvanishing across all `t ∈
E.regularAxis`. -/
theorem EisensteinWhittakerSeries.completedL_one_add_mul_I_ne_zero
    (E : EisensteinWhittakerSeries F n m S Sec)
    (hjs : ∀ (v : HeightOneSpectrum (RingOfIntegers F)) (hv : v ∈ S) (i : Fin n) (j : Fin m),
      ‖E.localSatakeLeft v hv i * E.localSatakeRight v hv j‖ < E.localBase v hv)
    (harch : ∀ (i : Fin n) (j : Fin m),
      -1 < (E.archShiftLeft i - E.archShiftRight j).re +
        ((|E.archWeightLeft i - E.archWeightRight j| : ℤ) : ℝ) / 2)
    {t : ℝ} (ht : t ∈ E.regularAxis) :
    E.completedL (1 + Complex.I * (t : ℂ)) ≠ 0 :=
  mul_ne_zero
    (ShahidiPlancherel.archimedeanComplexLFactor_ne_zero_one_add_mul_I harch t)
    (E.fullL_one_add_mul_I_ne_zero hjs ht)

/-- Complex differentiability of `E.completedL` at `1 + I * t` when `E.partialL` is differentiable
at `1 + I * t`. -/
theorem EisensteinWhittakerSeries.differentiableAt_completedL_one_add_mul_I
    (E : EisensteinWhittakerSeries F n m S Sec)
    (hjs : ∀ (v : HeightOneSpectrum (RingOfIntegers F)) (hv : v ∈ S) (i : Fin n) (j : Fin m),
      ‖E.localSatakeLeft v hv i * E.localSatakeRight v hv j‖ < E.localBase v hv)
    (harch : ∀ (i : Fin n) (j : Fin m),
      -1 < (E.archShiftLeft i - E.archShiftRight j).re +
        ((|E.archWeightLeft i - E.archWeightRight j| : ℤ) : ℝ) / 2)
    {t : ℝ} (hp : DifferentiableAt ℂ E.partialL (1 + Complex.I * (t : ℂ))) :
    DifferentiableAt ℂ E.completedL (1 + Complex.I * (t : ℂ)) := by
  have hS : DifferentiableAt ℂ
      (fun w => ∏ v ∈ S.attach, ShahidiPlancherel.localLFactor (E.localBase v.1 v.2)
        (E.localSatakeLeft v.1 v.2) (E.localSatakeRight v.1 v.2) w)
      (1 + Complex.I * (t : ℂ)) :=
    differentiableAt_finset_prod_gf S.attach fun v _ =>
      ShahidiPlancherel.differentiableAt_localLFactor_one_add_mul_I
        (E.one_lt_localBase v.1 v.2) (hjs v.1 v.2) t
  exact (ShahidiPlancherel.differentiableAt_archimedeanComplexLFactor_one_add_mul_I harch t).mul
    (hp.mul hS)

/-- Crude global functional equation (the cancellation step of Shahidi 1981, Theorem 4.1): for
`s ∈ E.feSet` with `0 < s.re` and `E.ramifiedTotal s f ≠ 0`,
`E.partialL s = E.shahidiTotalCoeff s * E.dualPartialL (1 - s)`. -/
theorem EisensteinWhittakerSeries.partialL_crude_functional_eq
    (E : EisensteinWhittakerSeries F n m S Sec) {s : ℂ} (hfe : s ∈ E.feSet) (hs : 0 < s.re)
    {f : Sec} (hf : E.ramifiedTotal s f ≠ 0) :
    E.partialL s = E.shahidiTotalCoeff s * E.dualPartialL (1 - s) := by
  have hL1 : E.partialL (1 + s) ≠ 0 := by
    apply E.partialL_ne_zero_of_one_lt_re
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hcrude := E.crude_intertwining_eq s hfe f
  rw [E.whittaker_functional_eq s hfe f, E.casselman_shalika s f hs] at hcrude
  change E.partialL (1 + s) * E.dualPartialL (1 - s) *
      (E.shahidiTotalCoeff s * (E.ramifiedTotal s f / E.partialL (1 + s))) =
    E.partialL s * E.ramifiedTotal s f at hcrude
  have hlhs : E.partialL (1 + s) * E.dualPartialL (1 - s) *
      (E.shahidiTotalCoeff s * (E.ramifiedTotal s f / E.partialL (1 + s))) =
    (E.shahidiTotalCoeff s * E.dualPartialL (1 - s)) * E.ramifiedTotal s f := by
    calc
      E.partialL (1 + s) * E.dualPartialL (1 - s) *
          (E.shahidiTotalCoeff s * (E.ramifiedTotal s f / E.partialL (1 + s)))
        = (E.shahidiTotalCoeff s * E.dualPartialL (1 - s)) *
            ((E.ramifiedTotal s f / E.partialL (1 + s)) * E.partialL (1 + s)) := by ring
      _ = (E.shahidiTotalCoeff s * E.dualPartialL (1 - s)) * E.ramifiedTotal s f := by
          rw [div_mul_cancel₀ _ hL1]
  rw [hlhs] at hcrude
  exact (mul_right_cancel₀ hf hcrude).symm

end EisensteinTheorems

/-! ### 4. All-Rank Twisted-Dirichlet and Self-Dual Zeta Producers and Sharpness -/

/-- Sign homomorphism `(ZMod 4)ˣ →* ℤˣ` sending `-1 ↦ -1` and `1 ↦ 1`. -/
def modFourSignHom : (ZMod 4)ˣ →* ℤˣ where
  toFun u := if u = -1 then -1 else 1
  map_one' := by decide
  map_mul' := by decide

/-- Explicit primitive quadratic Dirichlet character `χ₄ : DirichletCharacter ℂ 4` modulo `4`. -/
noncomputable def modFourQuadChar : DirichletCharacter ℂ 4 :=
  MulChar.ofUnitHom ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp modFourSignHom)

/-- `modFourQuadChar` is nontrivial (`χ₄ ≠ 1`). -/
theorem modFourQuadChar_ne_one : modFourQuadChar ≠ 1 := by
  intro h
  have hu : modFourQuadChar ((-1 : (ZMod 4)ˣ) : ZMod 4) =
      (1 : DirichletCharacter ℂ 4) ((-1 : (ZMod 4)ˣ) : ZMod 4) :=
    congr_arg (fun χ : DirichletCharacter ℂ 4 => χ ((-1 : (ZMod 4)ˣ) : ZMod 4)) h
  rw [modFourQuadChar, MulChar.ofUnitHom_coe, MulChar.one_apply_coe] at hu
  change ((-1 : ℤ) : ℂ) = 1 at hu
  norm_num at hu

/-- Rank-`(n, m)` twisted Dirichlet Rankin–Selberg $L$-function
`∏ i, ∏ j, L(χ₄, w + I * (τ₁ i - τ₂ j))`. -/
@[expose] noncomputable def twistedRankinSelbergL {n m : ℕ}
    (τ₁ : Fin n → ℝ) (τ₂ : Fin m → ℝ) (w : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m,
    DirichletCharacter.LFunction modFourQuadChar (w + Complex.I * ((τ₁ i - τ₂ j : ℝ) : ℂ))

/-- `twistedRankinSelbergL τ₁ τ₂` is entire on all of `ℂ`. -/
theorem differentiable_twistedRankinSelbergL {n m : ℕ} (τ₁ : Fin n → ℝ) (τ₂ : Fin m → ℝ) :
    Differentiable ℂ (twistedRankinSelbergL τ₁ τ₂) := by
  intro w
  unfold twistedRankinSelbergL
  apply differentiableAt_finset_prod_gf Finset.univ
  intro i _
  apply differentiableAt_finset_prod_gf Finset.univ
  intro j _
  have hL : Differentiable ℂ (DirichletCharacter.LFunction modFourQuadChar) :=
    DirichletCharacter.differentiable_LFunction modFourQuadChar_ne_one
  exact (hL.differentiableAt (x := w + Complex.I * ((τ₁ i - τ₂ j : ℝ) : ℂ))).comp w
    (differentiableAt_id.add (differentiableAt_const _))

/-- `twistedRankinSelbergL τ₁ τ₂ w ≠ 0` on the entire closed half-plane `1 ≤ w.re`. -/
theorem twistedRankinSelbergL_ne_zero_of_one_le_re {n m : ℕ}
    (τ₁ : Fin n → ℝ) (τ₂ : Fin m → ℝ) {w : ℂ} (hw : 1 ≤ w.re) :
    twistedRankinSelbergL τ₁ τ₂ w ≠ 0 := by
  unfold twistedRankinSelbergL
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j _
  apply DirichletCharacter.LFunction_ne_zero_of_one_le_re modFourQuadChar
    (Or.inl modFourQuadChar_ne_one)
  simpa using hw

private lemma coordWhittaker_flip_eq (n m : ℕ) (f : Fin (n + m) → ℂ) :
    ShahidiPlancherel.coordWhittaker n m (ShahidiPlancherel.blockFlipLinearMap n m f) =
      ShahidiPlancherel.coordWhittaker n m f :=
  Fintype.sum_equiv Fin.revPerm (fun r => f r.rev) f (fun _ => rfl)

private lemma coordWhittaker_ones_ne_zero (n m : ℕ) [NeZero n] :
    ShahidiPlancherel.coordWhittaker n m (fun _ => 1) ≠ 0 := by
  have hpos : 0 < n + m := Nat.add_pos_left (Nat.pos_of_ne_zero NeZero.out) m
  have hsum : ShahidiPlancherel.coordWhittaker n m (fun _ => 1) = ((n + m : ℕ) : ℂ) := by
    rw [ShahidiPlancherel.coordWhittaker_apply]
    simp
  exact hsum ▸ Nat.cast_ne_zero.mpr hpos.ne'

/-- All-rank everywhere-regular twisted-Dirichlet `EisensteinWhittakerSeries` over an arbitrary
number field `F` and positive ranks `(n, m)`. -/
noncomputable def twistedDirichletEisensteinWhittaker
    (F : Type*) [Field F] [NumberField F] (n m : ℕ) [NeZero n] [NeZero m]
    (τ₁ : Fin n → ℝ) (τ₂ : Fin m → ℝ) :
    EisensteinWhittakerSeries F n m ∅ (Fin (n + m) → ℂ) where
  psi := canonicalAutomorphicAddChar F
  automorphic_psi := isAutomorphicAddChar_canonical F
  nontrivial_psi := canonicalAutomorphicAddChar_ne_one F
  unipotentAction := interfaceCharAction n m (canonicalAutomorphicAddChar F) (Fin (n + m) → ℂ)
  globalIntertwiner s :=
    (twistedRankinSelbergL τ₁ τ₂ (1 - s) / twistedRankinSelbergL τ₁ τ₂ (1 + s)) •
      ShahidiPlancherel.blockFlipLinearMap n m
  whittakerFourier s :=
    (twistedRankinSelbergL τ₁ τ₂ (1 + s))⁻¹ • ShahidiPlancherel.coordWhittaker n m
  whittakerFourier_unipotent s u f := by
    simp [interfaceCharAction]
  archWhittaker _ := ShahidiPlancherel.coordWhittaker n m
  ramifiedWhittaker _ hv := False.elim (by simp at hv)
  partialL := twistedRankinSelbergL τ₁ τ₂
  dualPartialL := twistedRankinSelbergL (-τ₁) (-τ₂)
  archShahidiCoeff s :=
    twistedRankinSelbergL τ₁ τ₂ s / twistedRankinSelbergL (-τ₁) (-τ₂) (1 - s)
  localShahidiCoeff _ hv := False.elim (by simp at hv)
  localBase _ hv := False.elim (by simp at hv)
  one_lt_localBase _ hv := by simp at hv
  localSatakeLeft _ hv := False.elim (by simp at hv)
  localSatakeRight _ hv := False.elim (by simp at hv)
  archShiftLeft i := Complex.I * (τ₁ i : ℂ)
  archShiftRight j := Complex.I * (τ₂ j : ℂ)
  archWeightLeft _ := 0
  archWeightRight _ := 0
  regularAxis := Set.univ
  feSet := {s : ℂ | 0 < s.re ∧ twistedRankinSelbergL τ₁ τ₂ (1 - s) ≠ 0 ∧
    twistedRankinSelbergL (-τ₁) (-τ₂) (1 - s) ≠ 0}
  partialL_ne_zero_of_one_lt_re _ hw := twistedRankinSelbergL_ne_zero_of_one_le_re τ₁ τ₂ hw.le
  casselman_shalika s f _ := by
    simp [div_eq_inv_mul]
  whittaker_functional_eq s hs f := by
    have h1ms : 1 + -s = 1 - s := by ring
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, h1ms, coordWhittaker_flip_eq]
    field_simp [hs.2.1]
  crude_intertwining_eq s hs f := by
    have h1ms : 1 + -s = 1 - s := by ring
    have h1ps : twistedRankinSelbergL τ₁ τ₂ (1 + s) ≠ 0 := by
      apply twistedRankinSelbergL_ne_zero_of_one_le_re
      simp only [Complex.add_re, Complex.one_re]
      linarith [hs.1]
    simp only [Finset.attach_empty, Finset.prod_empty, mul_one, LinearMap.smul_apply, map_smul,
      smul_eq_mul, h1ms, coordWhittaker_flip_eq]
    field_simp [hs.2.1, hs.2.2, h1ps]
  continuousAt_whittakerFourier t _ f := by
    have hcontL : ContinuousAt (fun s : ℂ => twistedRankinSelbergL τ₁ τ₂ (1 + s))
        (Complex.I * (t : ℂ)) :=
      ((differentiable_twistedRankinSelbergL τ₁ τ₂ _).comp (Complex.I * (t : ℂ))
        ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)).continuousAt
    have hne : twistedRankinSelbergL τ₁ τ₂ (1 + Complex.I * (t : ℂ)) ≠ 0 :=
      twistedRankinSelbergL_ne_zero_of_one_le_re τ₁ τ₂ (by simp)
    exact (hcontL.inv₀ hne).mul continuousAt_const
  continuousAt_partialL_shift t _ :=
    ((differentiable_twistedRankinSelbergL τ₁ τ₂ _).comp (Complex.I * (t : ℂ))
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)).continuousAt
  continuousAt_archWhittaker _ _ _ := continuousAt_const
  continuousAt_ramifiedWhittaker _ _ _ hv := by simp at hv
  exists_nonvanishing_section _ _ := by
    exact ⟨fun _ => 1, coordWhittaker_ones_ne_zero n m, fun _ hv => by simp at hv⟩

/-- `twistedDirichletEisensteinWhittaker` is regular across the entire real line `Set.univ`. -/
lemma twistedDirichlet_regularAxis_eq_univ
    (F : Type*) [Field F] [NumberField F] (n m : ℕ) [NeZero n] [NeZero m]
    (τ₁ : Fin n → ℝ) (τ₂ : Fin m → ℝ) :
    (twistedDirichletEisensteinWhittaker F n m τ₁ τ₂).regularAxis = Set.univ := by
  rfl

/-- Completed unit-line nonvanishing across all `t : ℝ` (including `t = 0`) for
`twistedDirichletEisensteinWhittaker`. -/
theorem twistedDirichlet_completedL_unitLine_ne_zero
    (F : Type*) [Field F] [NumberField F] (n m : ℕ) [NeZero n] [NeZero m]
    (τ₁ : Fin n → ℝ) (τ₂ : Fin m → ℝ) (t : ℝ) :
    (twistedDirichletEisensteinWhittaker F n m τ₁ τ₂).completedL (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  apply (twistedDirichletEisensteinWhittaker F n m τ₁ τ₂).completedL_one_add_mul_I_ne_zero
  · intro _ hv
    simp at hv
  · intro i j
    change -1 < (Complex.I * (τ₁ i : ℂ) - Complex.I * (τ₂ j : ℂ)).re +
      ((|(0 : ℤ) - 0| : ℤ) : ℝ) / 2
    simp
  · trivial

/-- Diagonal self-dual rank-`(n, n)` Riemann-zeta product `ζ(w) ^ (n ^ 2)`. -/
@[expose] noncomputable def selfDualZetaRankinSelbergL (n : ℕ) (w : ℂ) : ℂ :=
  riemannZeta w ^ (n * n)

/-- `selfDualZetaRankinSelbergL n` is complex-differentiable at every `w ≠ 1`. -/
theorem differentiableAt_selfDualZetaL_of_ne_one (n : ℕ) {w : ℂ} (hw : w ≠ 1) :
    DifferentiableAt ℂ (selfDualZetaRankinSelbergL n) w :=
  (differentiableAt_riemannZeta hw).pow (n * n)

/-- `selfDualZetaRankinSelbergL n w ≠ 0` on `1 < w.re`. -/
theorem selfDualZetaL_ne_zero_of_one_lt_re (n : ℕ) {w : ℂ} (hw : 1 < w.re) :
    selfDualZetaRankinSelbergL n w ≠ 0 :=
  pow_ne_zero (n * n) (riemannZeta_ne_zero_of_one_lt_re hw)

/-- All-rank pole-bearing self-dual `EisensteinWhittakerSeries` on `GL_n × GL_n` over `[NumberField
F]`, regular on `{t : ℝ | t ≠ 0}` with a pole of order `n ^ 2` at `s = 0`. -/
noncomputable def selfDualZetaEisensteinWhittaker
    (F : Type*) [Field F] [NumberField F] (n : ℕ) [NeZero n] :
    EisensteinWhittakerSeries F n n ∅ (Fin (n + n) → ℂ) where
  psi := canonicalAutomorphicAddChar F
  automorphic_psi := isAutomorphicAddChar_canonical F
  nontrivial_psi := canonicalAutomorphicAddChar_ne_one F
  unipotentAction := interfaceCharAction n n (canonicalAutomorphicAddChar F) (Fin (n + n) → ℂ)
  globalIntertwiner s :=
    (selfDualZetaRankinSelbergL n (1 - s) / selfDualZetaRankinSelbergL n (1 + s)) •
      ShahidiPlancherel.blockFlipLinearMap n n
  whittakerFourier s :=
    (selfDualZetaRankinSelbergL n (1 + s))⁻¹ • ShahidiPlancherel.coordWhittaker n n
  whittakerFourier_unipotent s u f := by
    simp [interfaceCharAction]
  archWhittaker _ := ShahidiPlancherel.coordWhittaker n n
  ramifiedWhittaker _ hv := False.elim (by simp at hv)
  partialL := selfDualZetaRankinSelbergL n
  dualPartialL := selfDualZetaRankinSelbergL n
  archShahidiCoeff s :=
    selfDualZetaRankinSelbergL n s / selfDualZetaRankinSelbergL n (1 - s)
  localShahidiCoeff _ hv := False.elim (by simp at hv)
  localBase _ hv := False.elim (by simp at hv)
  one_lt_localBase _ hv := by simp at hv
  localSatakeLeft _ hv := False.elim (by simp at hv)
  localSatakeRight _ hv := False.elim (by simp at hv)
  archShiftLeft _ := 0
  archShiftRight _ := 0
  archWeightLeft _ := 0
  archWeightRight _ := 0
  regularAxis := {t : ℝ | t ≠ 0}
  feSet := {s : ℂ | 0 < s.re ∧ selfDualZetaRankinSelbergL n (1 - s) ≠ 0}
  partialL_ne_zero_of_one_lt_re _ hw := selfDualZetaL_ne_zero_of_one_lt_re n hw
  casselman_shalika s f _ := by
    simp [div_eq_inv_mul]
  whittaker_functional_eq s hs f := by
    have h1ms : 1 + -s = 1 - s := by ring
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, h1ms, coordWhittaker_flip_eq]
    field_simp [hs.2]
  crude_intertwining_eq s hs f := by
    have h1ms : 1 + -s = 1 - s := by ring
    have h1ps : selfDualZetaRankinSelbergL n (1 + s) ≠ 0 := by
      apply selfDualZetaL_ne_zero_of_one_lt_re
      simp only [Complex.add_re, Complex.one_re]
      linarith [hs.1]
    simp only [Finset.attach_empty, Finset.prod_empty, mul_one, LinearMap.smul_apply, map_smul,
      smul_eq_mul, h1ms, coordWhittaker_flip_eq]
    field_simp [hs.2, h1ps]
  continuousAt_whittakerFourier t ht f := by
    have hne1 : 1 + Complex.I * (t : ℂ) ≠ 1 := by
      intro heq
      exact ht (by simpa using congr_arg Complex.im heq)
    have hcontL : ContinuousAt (fun s : ℂ => selfDualZetaRankinSelbergL n (1 + s))
        (Complex.I * (t : ℂ)) :=
      ((differentiableAt_selfDualZetaL_of_ne_one n hne1).comp (Complex.I * (t : ℂ))
        ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)).continuousAt
    have hne0 : selfDualZetaRankinSelbergL n (1 + Complex.I * (t : ℂ)) ≠ 0 :=
      pow_ne_zero (n * n) (riemannZeta_ne_zero_of_one_le_re (by simp))
    exact (hcontL.inv₀ hne0).mul continuousAt_const
  continuousAt_partialL_shift t ht := by
    have hne1 : 1 + Complex.I * (t : ℂ) ≠ 1 := by
      intro heq
      exact ht (by simpa using congr_arg Complex.im heq)
    exact ((differentiableAt_selfDualZetaL_of_ne_one n hne1).comp (Complex.I * (t : ℂ))
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)).continuousAt
  continuousAt_archWhittaker _ _ _ := continuousAt_const
  continuousAt_ramifiedWhittaker _ _ _ hv := by simp at hv
  exists_nonvanishing_section _ _ := by
    exact ⟨fun _ => 1, coordWhittaker_ones_ne_zero n n, fun _ hv => by simp at hv⟩

/-- Every nonzero real ordinate `t ≠ 0` belongs to the regular locus of
`selfDualZetaEisensteinWhittaker`. -/
lemma selfDualZeta_mem_regularAxis_of_ne_zero
    (F : Type*) [Field F] [NumberField F] (n : ℕ) [NeZero n] {t : ℝ} (ht : t ≠ 0) :
    t ∈ (selfDualZetaEisensteinWhittaker F n).regularAxis := ht

/-- Completed unit-line nonvanishing for every `t ≠ 0` on `selfDualZetaEisensteinWhittaker`. -/
theorem selfDualZeta_completedL_unitLine_ne_zero
    (F : Type*) [Field F] [NumberField F] (n : ℕ) [NeZero n] {t : ℝ} (ht : t ≠ 0) :
    (selfDualZetaEisensteinWhittaker F n).completedL (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  apply (selfDualZetaEisensteinWhittaker F n).completedL_one_add_mul_I_ne_zero
  · intro _ hv
    simp at hv
  · intro _ _
    change -1 < ((0 : ℂ) - 0).re + ((|(0 : ℤ) - 0| : ℤ) : ℝ) / 2
    simp
  · exact ht

/-- Exact order-`n ^ 2` pole of `selfDualZetaEisensteinWhittaker.partialL (1 + ε)` as `ε → 0⁺`:
`(ε ^ (n ^ 2)) * L_ζ(1 + ε; n) → 1`. -/
theorem selfDualZeta_pole_at_origin (n : ℕ) :
    Filter.Tendsto
      (fun ε : ℝ => ((ε : ℂ) ^ (n * n)) * selfDualZetaRankinSelbergL n (1 + (ε : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hmap : Filter.Tendsto (fun ε : ℝ => (1 : ℂ) + (ε : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 ({1}ᶜ : Set ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ => (1 : ℂ) + (ε : ℂ)) :=
        continuous_const.add Complex.continuous_ofReal
      have htend : Filter.Tendsto (fun ε : ℝ => (1 : ℂ) + (ε : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 : ℂ) + ((0 : ℝ) : ℂ))) :=
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using htend
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have h0 : (ε : ℂ) = 0 := add_left_cancel (heq.trans (add_zero 1).symm)
      exact hε.ne' (Complex.ofReal_eq_zero.mp h0)
  have hsingle : Filter.Tendsto (fun ε : ℝ => (ε : ℂ) * riemannZeta (1 + (ε : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcomp := riemannZeta_residue_one.comp hmap
    refine hcomp.congr fun ε => ?_
    dsimp
    ring
  have hpow : Filter.Tendsto (fun ε : ℝ => ((ε : ℂ) * riemannZeta (1 + (ε : ℂ))) ^ (n * n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 : ℂ) ^ (n * n))) :=
    hsingle.pow (n * n)
  rw [one_pow] at hpow
  refine hpow.congr fun ε => ?_
  unfold selfDualZetaRankinSelbergL
  exact mul_pow (ε : ℂ) (riemannZeta (1 + (ε : ℂ))) (n * n)

/-- Closed `0`-axiom higher-rank ground producer on `(ℚ, 2, 3)` (`GL_2 × GL_3`, twisted family). -/
noncomputable def ratGl2Gl3TwistedEisenstein :
    EisensteinWhittakerSeries ℚ 2 3 ∅ (Fin 5 → ℂ) :=
  twistedDirichletEisensteinWhittaker ℚ 2 3 ![0, 1] ![2, 3, 4]

/-- Closed `0`-axiom higher-rank ground producer on `(ℚ, 2, 2)` (`GL_2 × GL_2`, self-dual family).
-/
noncomputable def ratGl2Gl2SelfDualEisenstein :
    EisensteinWhittakerSeries ℚ 2 2 ∅ (Fin 4 → ℂ) :=
  selfDualZetaEisensteinWhittaker ℚ 2

/-- Strict unit-line nonvanishing across all `t : ℝ` for `ratGl2Gl3TwistedEisenstein`. -/
theorem ratGl2Gl3Twisted_unitLine_ne_zero (t : ℝ) :
    ratGl2Gl3TwistedEisenstein.completedL (1 + Complex.I * (t : ℂ)) ≠ 0 :=
  twistedDirichlet_completedL_unitLine_ne_zero ℚ 2 3 ![0, 1] ![2, 3, 4] t

/-- Strict unit-line nonvanishing across all `t ≠ 0` for `ratGl2Gl2SelfDualEisenstein`. -/
theorem ratGl2Gl2SelfDual_unitLine_ne_zero {t : ℝ} (ht : t ≠ 0) :
    ratGl2Gl2SelfDualEisenstein.completedL (1 + Complex.I * (t : ℂ)) ≠ 0 :=
  selfDualZeta_completedL_unitLine_ne_zero ℚ 2 ht

/-- Sharpness of Whittaker genericity: when `W ≡ 0` and `E ≡ 0` vanish identically, the linear
factor `L_bad(w) = w - 1` satisfies `L_bad(w) ≠ 0` on `1 < w.re`, `E(s) = W(s) / L_bad(1 + s)` on
`0 < s.re`, and continuity at `0`, yet `L_bad(1 + I * 0) = 0`. -/
theorem degenerate_whittaker_allows_unitLine_zero :
    ∃ E L W : ℂ → ℂ,
      (∀ w : ℂ, 1 < w.re → L w ≠ 0) ∧
      (∀ s : ℂ, 0 < s.re → E s = W s / L (1 + s)) ∧
      Continuous E ∧ Continuous L ∧ Continuous W ∧
      (∀ s : ℂ, W s = 0) ∧ L (1 + Complex.I * (0 : ℂ)) = 0 := by
  refine ⟨fun _ => 0, fun w => w - 1, fun _ => 0, ?_, ?_, continuous_const,
    continuous_id.sub continuous_const, continuous_const, fun _ => rfl, by simp⟩
  · intro w hw h0
    have hre : w.re = 1 := by
      have heq : w = 1 := sub_eq_zero.mp h0
      simp [heq]
    linarith
  · intro _ _
    simp

/-- Sharpness of Eisenstein holomorphy at `s = I * t`: with non-degenerate `W ≡ 1` and
`L_bad(w) = w - 1`, the pole-bearing function `E_pole(s) = 1 / s` satisfies
`E_pole(s) = W(s) / L_bad(1 + s)` on `0 < s.re` and `W(0) = 1 ≠ 0`, yet `E_pole` is discontinuous
at `0` and `L_bad(1 + I * 0) = 0`. -/
theorem pole_cancellation_allows_unitLine_zero :
    ∃ E L W : ℂ → ℂ,
      (∀ w : ℂ, 1 < w.re → L w ≠ 0) ∧
      (∀ s : ℂ, 0 < s.re → E s = W s / L (1 + s)) ∧
      Continuous L ∧ Continuous W ∧ W (Complex.I * (0 : ℂ)) ≠ 0 ∧
      ¬ ContinuousAt E (Complex.I * (0 : ℂ)) ∧ L (1 + Complex.I * (0 : ℂ)) = 0 := by
  refine ⟨fun s => 1 / s, fun w => w - 1, fun _ => 1, ?_, ?_,
    continuous_id.sub continuous_const, continuous_const, by simp, ?_, by simp⟩
  · intro w hw h0
    have heq : w = 1 := sub_eq_zero.mp h0
    rw [heq] at hw
    simp at hw
  · intro s _
    congr 1
    ring
  · simp only [mul_zero]
    intro hc
    have hray : Filter.Tendsto (fun ε : ℝ => (ε : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hmul0 : Filter.Tendsto (fun ε : ℝ => (ε : ℂ) * (1 / (ε : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℂ) * (1 / 0))) :=
      hray.mul (hc.tendsto.comp hray)
    have hmul1 : Filter.Tendsto (fun ε : ℝ => (ε : ℂ) * (1 / (ε : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hε.ne')).symm)
    have h01 : (0 : ℂ) * (1 / 0) = 1 := tendsto_nhds_unique hmul0 hmul1
    norm_num at h01

end PaperLib.Automorphic.GenericFourier
