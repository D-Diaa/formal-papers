module

public import TauCeti.RepresentationTheory.Continuous.Character
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.RepresentationTheory.Continuous.InvariantComplement
public import TauCeti.RepresentationTheory.Continuous.LinHom
public import TauCeti.RepresentationTheory.Semisimple
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.ZMod

/-!
# Dense Frobenius Rigidity, Polarized Trace Extension, and Semisimple Cutouts

In the arithmetic theory of Galois representations attached to automorphic forms and Shimura
varieties, one compares continuous representations `π₁, π₂` of a topological monoid or group `G`
over a complete nontrivially normed field `E` of characteristic zero (`ℚ_[p]`, finite extensions,
or `ℂ`) via trace values on a dense Frobenius subset `D ⊆ G`. This module develops:

1. **Topological Frobenius-density rigidity**: continuity of `π.character hπ` and power-trace maps
   `powerCharacter π hπ j` (`g ↦ π.character hπ (g ^ j)`) without continuity of multiplication on
   `G`, global character determination from dense `D ⊆ G`, dimension equality `finrank E V₁ =
   finrank E V₂` in characteristic zero, global equality of characteristic polynomials and
   determinants at **every** `g : G` via Newton's identities, and topological semisimple
   Brauer–Nesbitt uniqueness (`ContRepresentation.Equiv` and `Representation.Equiv`).
2. **Polarized conjugate-self-dual trace extension**: dense extension of
   `π.character hπ (cAuto σ) = μ σ * π.character hπ σ⁻¹` to all `g : G`, global equality of power
   traces and characteristic polynomials of `π (cAuto g)`, `(χ g : E) • π g⁻¹`, and
   `(χ g : E) • π.toRepresentation.dual g` for continuous `χ : G →* Eˣ`, and continuous equivalence
   with `twistedDual π χ` on `V →L[E] E` under semisimplicity.
3. **Complex ground producers and Ribet's non-semisimple shear counterexample**: unitary diagonal
   representations on `EuclideanSpace ℂ (Fin 2)` for `Multiplicative (ZMod n)`, `Multiplicative ℤ`,
   and `Multiplicative ℝ` (with dense `irrationalMulSet` omitting `1`), a genuinely
   non-self-conjugate polarized representation `torusPolarizedRep` on `Circle × Circle`, and
   Ribet's unipotent shear representation `ribetShearRep` vs `ribetTrivRep` on `Fin 2 → ℂ`, proving
   `IsSemisimpleRepresentation` strictly indispensable for Brauer–Nesbitt equivalence.

## Main definitions

* `DenseFrobeniusSatake.powerCharacter`, `DenseFrobeniusSatake.conjAutoCharacter`,
  `DenseFrobeniusSatake.polarizedInvCharacter`: continuous power-trace, conjugate-automorphism
  trace, and multiplier-twisted inverse trace maps in `C(G, E)`.
* `DenseFrobeniusSatake.scalarContRep`, `DenseFrobeniusSatake.twistedDual`: continuous character
  line on `E` and topological twisted contragredient `ContRepresentation E G (V →L[E] E)`.
* `DenseFrobeniusSatake.diagTwoCLM`, `DenseFrobeniusSatake.unitaryDiagTwo`,
  `DenseFrobeniusSatake.zmodUnitaryDiagTwo`, `DenseFrobeniusSatake.intUnitaryDiagTwo`,
  `DenseFrobeniusSatake.realOscillatorDiag`, `DenseFrobeniusSatake.irrationalMulSet`: unitary
  diagonal operators and continuous representations on `EuclideanSpace ℂ (Fin 2)`.
* `DenseFrobeniusSatake.torusPolarizedRep`, `DenseFrobeniusSatake.torusConjAuto`,
  `DenseFrobeniusSatake.torusPolarizerChar`: polarized conjugate-self-dual representation on
  `Circle × Circle`.
* `DenseFrobeniusSatake.shearMatrix`, `DenseFrobeniusSatake.ribetShearRep`,
  `DenseFrobeniusSatake.ribetTrivRep`: Ribet's `2 × 2` unipotent shear and trivial comparison
  representations of `Multiplicative ℤ` on `Fin 2 → ℂ`.

## Main statements

* `DenseFrobeniusSatake.character_eq_iff_eqOn_dense`,
  `DenseFrobeniusSatake.finrank_eq_of_character_eqOn_dense`,
  `DenseFrobeniusSatake.charpoly_eq_of_character_eqOn_dense`,
  `DenseFrobeniusSatake.charpoly_eq_forall_iff_character_eqOn_dense`,
  `DenseFrobeniusSatake.det_eq_of_character_eqOn_dense`.
* `DenseFrobeniusSatake.character_eqOn_dense_iff_nonempty_toRepresentation_equiv`,
  `DenseFrobeniusSatake.character_eqOn_dense_iff_nonempty_equiv`,
  `DenseFrobeniusSatake.unitary_character_eqOn_dense_iff_nonempty_equiv`.
* `DenseFrobeniusSatake.character_conjAuto_eq_mul_inv_iff_eqOn_dense`,
  `DenseFrobeniusSatake.charpoly_conjAuto_eq_smul_inv_of_eqOn_dense`,
  `DenseFrobeniusSatake.charpoly_conjAuto_eq_twisted_dual_of_eqOn_dense`,
  `DenseFrobeniusSatake.nonempty_equiv_restrict_conjAuto_twistedDual_of_eqOn_dense`.
* `DenseFrobeniusSatake.isEmpty_ribetShearRep_toRepresentation_equiv_ribetTrivRep`,
  `DenseFrobeniusSatake.not_isSemisimpleRepresentation_ribetShearRep`,
  `DenseFrobeniusSatake.exists_contRepresentation_character_eq_charpoly_eq_and_isEmpty_equiv`.

## Source correspondence

* Literature: J.-P. Serre (1968), *Abelian ℓ-adic Representations and Elliptic Curves*, Ch. I §2;
  K. A. Ribet (1976), Invent. Math. 34, 151–162; R. Taylor (1991), Duke Math. J. 63, 281–332;
  S. W. Shin (2011), Ann. of Math. (2) 173, 1645–1741, Theorem 1.2 and Section 6.3.
-/

@[expose] public section

open Polynomial TauCeti
open scoped InnerProductSpace

namespace DenseFrobeniusSatake

/-! ### Section 1: Continuous Power-Trace Maps and Topological Frobenius-Density Rigidity -/

section MonoidDensity

variable {E G V V₁ V₂ : Type*} [NontriviallyNormedField E] [CompleteSpace E]
  [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace E V] [FiniteDimensional E V]
  [NormedAddCommGroup V₁] [NormedSpace E V₁] [FiniteDimensional E V₁]
  [NormedAddCommGroup V₂] [NormedSpace E V₂] [FiniteDimensional E V₂]

/-- Evaluating the continuous character of `π` at a `j`-th monoid power `g ^ j` computes the trace
of the `j`-th endomorphism power `(π g : V →ₗ[E] V) ^ j`. -/
theorem character_pow_eq_trace_pow (π : ContRepresentation E G V) (hπ : Continuous π)
    (g : G) (j : ℕ) :
    π.character hπ (g ^ j) = LinearMap.trace E V (((π g : V →ₗ[E] V) ^ j)) := by
  rw [ContRepresentation.character_apply, map_pow, ContinuousLinearMap.toLinearMap_pow]

/-- The map `g ↦ π.character hπ (g ^ j)` is continuous on `G` for every `j : ℕ`, without assuming
that multiplication on `G` is continuous, because `π (g ^ j) = (π g) ^ j` inside the normed algebra
`V →L[E] V`. -/
theorem continuous_character_pow (π : ContRepresentation E G V) (hπ : Continuous π) (j : ℕ) :
    Continuous fun g : G ↦ π.character hπ (g ^ j) := by
  have hfun : (fun g : G ↦ π.character hπ (g ^ j)) = fun g ↦ traceCLM E V ((π g) ^ j) := by
    funext g
    rw [ContRepresentation.character_apply, traceCLM_apply, map_pow]
  rw [hfun]
  exact (traceCLM E V).continuous.comp ((continuous_pow j).comp hπ)

/-- **The `j`-th continuous power-trace map** `g ↦ π.character hπ (g ^ j)` of an operator-norm
continuous representation, bundled as an element of `C(G, E)`. -/
noncomputable def powerCharacter (π : ContRepresentation E G V) (hπ : Continuous π)
    (j : ℕ) : C(G, E) where
  toFun g := π.character hπ (g ^ j)
  continuous_toFun := continuous_character_pow π hπ j

/-- Pointwise evaluation of `powerCharacter`. -/
@[scoped simp]
theorem powerCharacter_apply (π : ContRepresentation E G V) (hπ : Continuous π)
    (j : ℕ) (g : G) :
    powerCharacter π hπ j g = π.character hπ (g ^ j) := rfl

/-- At exponent `0`, `powerCharacter` is the constant continuous function equal to `finrank E V`. -/
theorem powerCharacter_zero (π : ContRepresentation E G V) (hπ : Continuous π) :
    powerCharacter π hπ 0 = ContinuousMap.const G (Module.finrank E V : E) := by
  ext g
  rw [powerCharacter_apply, pow_zero, ContRepresentation.character_one, ContinuousMap.const_apply]

/-- At exponent `1`, `powerCharacter` recovers `π.character hπ`. -/
theorem powerCharacter_one (π : ContRepresentation E G V) (hπ : Continuous π) :
    powerCharacter π hπ 1 = π.character hπ := by
  ext g
  rw [powerCharacter_apply, pow_one]

/-- Pointwise expression of `powerCharacter` as the trace of the `j`-th operator power. -/
theorem powerCharacter_eq_trace_pow (π : ContRepresentation E G V) (hπ : Continuous π)
    (j : ℕ) (g : G) :
    powerCharacter π hπ j g = LinearMap.trace E V (((π g : V →ₗ[E] V) ^ j)) :=
  character_pow_eq_trace_pow π hπ g j

/-- If the continuous characters of `π₁` and `π₂` agree on a dense subset `D ⊆ G`, then they agree
as elements of `C(G, E)`. -/
theorem character_eq_of_eqOn_dense {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D) :
    π₁.character hπ₁ = π₂.character hπ₂ := by
  have hfun : (⇑(π₁.character hπ₁) : G → E) = ⇑(π₂.character hπ₂) :=
    Continuous.ext_on hD (π₁.character hπ₁).continuous (π₂.character hπ₂).continuous heq
  exact DFunLike.coe_injective hfun

/-- **Topological Frobenius-density character rigidity.** The continuous characters of two
operator-norm continuous representations agree globally in `C(G, E)` if and only if they agree on
a dense subset `D ⊆ G`. -/
theorem character_eq_iff_eqOn_dense {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D) :
    π₁.character hπ₁ = π₂.character hπ₂ ↔
      Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D := by
  constructor
  · intro h σ _
    exact congr($h σ)
  · exact character_eq_of_eqOn_dense hπ₁ hπ₂ hD

/-- Pointwise form of dense character rigidity: agreement of traces on a dense subset `D ⊆ G`
forces equality of traces at every `g : G` (including elements `g ∉ D`). -/
theorem character_apply_eq_of_eqOn_dense {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D) (g : G) :
    π₁.character hπ₁ g = π₂.character hπ₂ g :=
  congr($(character_eq_of_eqOn_dense hπ₁ hπ₂ hD heq) g)

/-- Agreement of continuous characters on a dense subset `D ⊆ G` is equivalent to equality of the
underlying algebraic `Representation.character` functions on `G`. -/
theorem toRepresentation_character_eq_iff_eqOn_dense
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D) :
    π₁.toRepresentation.character = π₂.toRepresentation.character ↔
      Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D := by
  rw [← character_eq_iff_eqOn_dense hπ₁ hπ₂ hD]
  constructor
  · intro h
    rw [← ContRepresentation.coe_character π₁ hπ₁,
      ← ContRepresentation.coe_character π₂ hπ₂] at h
    exact DFunLike.coe_injective h
  · intro h
    rw [← ContRepresentation.coe_character π₁ hπ₁,
      ← ContRepresentation.coe_character π₂ hπ₂]
    exact congrArg DFunLike.coe h

/-- If the traces of `π₁` and `π₂` agree on a dense subset `D ⊆ G`, then their bundled `j`-th
power-trace functions `powerCharacter` coincide globally for every `j : ℕ`. -/
theorem powerCharacter_eq_of_character_eqOn_dense
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D) (j : ℕ) :
    powerCharacter π₁ hπ₁ j = powerCharacter π₂ hπ₂ j := by
  ext g
  rw [powerCharacter_apply, powerCharacter_apply]
  exact character_apply_eq_of_eqOn_dense hπ₁ hπ₂ hD heq (g ^ j)

/-- Agreement of traces on a dense subset `D ⊆ G` forces equality of all operator power traces
`trace ((π₁ g)^j) = trace ((π₂ g)^j)` at every `g : G` and every `j : ℕ`. -/
theorem trace_pow_eq_of_character_eqOn_dense
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D) (g : G) (j : ℕ) :
    LinearMap.trace E V₁ (((π₁ g : V₁ →ₗ[E] V₁) ^ j)) =
      LinearMap.trace E V₂ (((π₂ g : V₂ →ₗ[E] V₂) ^ j)) := by
  rw [← character_pow_eq_trace_pow π₁ hπ₁ g j, ← character_pow_eq_trace_pow π₂ hπ₂ g j]
  exact character_apply_eq_of_eqOn_dense hπ₁ hπ₂ hD heq (g ^ j)

/-- **Dimension rigidity from dense Frobenius traces.** Over a complete nontrivially normed field
`E` of characteristic zero, if the characters of `π₁` and `π₂` agree on a dense subset `D ⊆ G`,
then `Module.finrank E V₁ = Module.finrank E V₂`, even when `1 ∉ D`. -/
theorem finrank_eq_of_character_eqOn_dense [CharZero E]
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D) :
    Module.finrank E V₁ = Module.finrank E V₂ := by
  have hone : π₁.character hπ₁ 1 = π₂.character hπ₂ 1 :=
    character_apply_eq_of_eqOn_dense hπ₁ hπ₂ hD heq 1
  rw [ContRepresentation.character_one, ContRepresentation.character_one] at hone
  exact Nat.cast_injective hone

end MonoidDensity

/-! ### Section 2: Characteristic-Polynomial Rigidity and Semisimple Brauer–Nesbitt Uniqueness -/

section CharpolyAndBrauerNesbitt

variable {E G V₁ V₂ : Type*} [NontriviallyNormedField E] [CompleteSpace E] [CharZero E]
  [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V₁] [NormedSpace E V₁] [FiniteDimensional E V₁]
  [NormedAddCommGroup V₂] [NormedSpace E V₂] [FiniteDimensional E V₂]

/-- **Global characteristic-polynomial rigidity from dense traces.** Over a complete nontrivially
normed field `E` of characteristic zero, if the characters of two continuous representations `π₁`
and `π₂` agree on a dense subset `D ⊆ G`, then for **every** `g : G` (including elements `g ∉ D`),
the characteristic polynomials of `π₁ g` and `π₂ g` coincide in `E[X]`. -/
theorem charpoly_eq_of_character_eqOn_dense
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D) (g : G) :
    (π₁ g : V₁ →ₗ[E] V₁).charpoly = (π₂ g : V₂ →ₗ[E] V₂).charpoly := by
  have hdim : Module.finrank E V₁ = Module.finrank E V₂ :=
    finrank_eq_of_character_eqOn_dense hπ₁ hπ₂ hD heq
  refine LinearMap.charpoly_eq_of_trace_pow_eq hdim fun j _ _ ↦ ?_
  exact trace_pow_eq_of_character_eqOn_dense hπ₁ hπ₂ hD heq g j

omit [CompleteSpace E] [CharZero E] in
/-- Two endomorphisms of finite-dimensional spaces over `E` with identical characteristic
polynomials act on spaces of equal dimension and have equal traces. -/
theorem finrank_and_trace_eq_of_charpoly_eq
    (f₁ : V₁ →ₗ[E] V₁) (f₂ : V₂ →ₗ[E] V₂) (hcp : f₁.charpoly = f₂.charpoly) :
    Module.finrank E V₁ = Module.finrank E V₂ ∧
      LinearMap.trace E V₁ f₁ = LinearMap.trace E V₂ f₂ := by
  let b₁ := Module.Free.chooseBasis E V₁
  let b₂ := Module.Free.chooseBasis E V₂
  let A := LinearMap.toMatrix b₁ b₁ f₁
  let B := LinearMap.toMatrix b₂ b₂ f₂
  have hdim : Module.finrank E V₁ = Module.finrank E V₂ := by
    rw [← LinearMap.charpoly_natDegree f₁, ← LinearMap.charpoly_natDegree f₂, hcp]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex E V₁) =
      Fintype.card (Module.Free.ChooseBasisIndex E V₂) := by
    simpa only [Module.finrank_eq_card_chooseBasisIndex] using hdim
  have hmatcp : A.charpoly = B.charpoly := by
    simpa only [LinearMap.charpoly_def] using hcp
  have hrev : A.charpolyRev = B.charpolyRev :=
    (Matrix.charpolyRev_eq_charpolyRev_iff hcard).mpr hmatcp
  have htrmat : (A ^ 1).trace = (B ^ 1).trace :=
    Matrix.trace_pow_eq_of_charpolyRev_eq hrev Nat.one_pos
  rw [pow_one, pow_one] at htrmat
  refine ⟨hdim, ?_⟩
  rw [LinearMap.trace_eq_matrix_trace E b₁ f₁, LinearMap.trace_eq_matrix_trace E b₂ f₂]
  exact htrmat

omit [CharZero E] in
/-- If the characteristic polynomials of `π₁ σ` and `π₂ σ` agree at every `σ ∈ D`, then the
characters of `π₁` and `π₂` agree on `D`. -/
theorem character_eqOn_of_charpoly_eqOn
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂) {D : Set G}
    (hcp : ∀ σ ∈ D, (π₁ σ : V₁ →ₗ[E] V₁).charpoly = (π₂ σ : V₂ →ₗ[E] V₂).charpoly) :
    Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D := by
  intro σ hσ
  rw [ContRepresentation.character_apply, ContRepresentation.character_apply]
  exact (finrank_and_trace_eq_of_charpoly_eq _ _ (hcp σ hσ)).2

/-- **Global characteristic-polynomial rigidity biconditional.** Characteristic polynomials of
`π₁ g` and `π₂ g` agree for every `g : G` if and only if the continuous characters of `π₁` and `π₂`
agree on a dense subset `D ⊆ G`. -/
theorem charpoly_eq_forall_iff_character_eqOn_dense
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D) :
    (∀ g : G, (π₁ g : V₁ →ₗ[E] V₁).charpoly = (π₂ g : V₂ →ₗ[E] V₂).charpoly) ↔
      Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D := by
  constructor
  · intro hall
    exact character_eqOn_of_charpoly_eqOn hπ₁ hπ₂ fun σ _ ↦ hall σ
  · intro heq g
    exact charpoly_eq_of_character_eqOn_dense hπ₁ hπ₂ hD heq g

/-- **Global determinant rigidity from dense Frobenius traces.** If the traces of `π₁` and `π₂`
agree on a dense subset `D ⊆ G`, then `LinearMap.det (π₁ g) = LinearMap.det (π₂ g)` for every
`g : G`. -/
theorem det_eq_of_character_eqOn_dense
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D) (g : G) :
    LinearMap.det (π₁ g : V₁ →ₗ[E] V₁) = LinearMap.det (π₂ g : V₂ →ₗ[E] V₂) := by
  let b₁ := Module.Free.chooseBasis E V₁
  let b₂ := Module.Free.chooseBasis E V₂
  have hdim := finrank_eq_of_character_eqOn_dense hπ₁ hπ₂ hD heq
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex E V₁) =
      Fintype.card (Module.Free.ChooseBasisIndex E V₂) := by
    simpa only [Module.finrank_eq_card_chooseBasisIndex] using hdim
  have hcp : (LinearMap.toMatrix b₁ b₁ (π₁ g : V₁ →ₗ[E] V₁)).charpoly =
      (LinearMap.toMatrix b₂ b₂ (π₂ g : V₂ →ₗ[E] V₂)).charpoly := by
    simpa only [LinearMap.charpoly_def] using
      charpoly_eq_of_character_eqOn_dense hπ₁ hπ₂ hD heq g
  rw [← LinearMap.det_toMatrix b₁ (π₁ g : V₁ →ₗ[E] V₁),
    ← LinearMap.det_toMatrix b₂ (π₂ g : V₂ →ₗ[E] V₂),
    Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, hcard, hcp]

omit [CharZero E] in
/-- Any algebraic `G`-equivariant linear isomorphism between `π₁.toRepresentation` and
`π₂.toRepresentation` forces equality of their continuous characters in `C(G, E)`. -/
theorem character_eq_of_toRepresentation_equiv
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂)
    (φ : π₁.toRepresentation.Equiv π₂.toRepresentation) :
    π₁.character hπ₁ = π₂.character hπ₂ := by
  have h := Representation.char_iso φ
  rw [← ContRepresentation.coe_character π₁ hπ₁,
    ← ContRepresentation.coe_character π₂ hπ₂] at h
  exact DFunLike.coe_injective h

omit [CharZero E] in
/-- Any continuous `G`-equivariant isomorphism between `π₁` and `π₂` forces equality of their
continuous characters in `C(G, E)`. -/
theorem character_eq_of_equiv
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂)
    (φ : ContRepresentation.Equiv π₁ π₂) :
    π₁.character hπ₁ = π₂.character hπ₂ := by
  obtain ⟨ψ⟩ := ContRepresentation.nonempty_equiv_iff.mp ⟨φ⟩
  exact character_eq_of_toRepresentation_equiv hπ₁ hπ₂ ψ

/-- **Topological semisimple Brauer–Nesbitt uniqueness (algebraic intertwiner form).** Over a
complete nontrivially normed field `E` of characteristic zero, if `π₁` and `π₂` are operator-norm
continuous representations with semisimple underlying `E[G]`-representations and `D ⊆ G` is dense,
then their characters agree on `D` if and only if `π₁.toRepresentation` and `π₂.toRepresentation`
are isomorphic as `E`-linear representations of `G`. -/
theorem character_eqOn_dense_iff_nonempty_toRepresentation_equiv
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂)
    [π₁.toRepresentation.IsSemisimpleRepresentation]
    [π₂.toRepresentation.IsSemisimpleRepresentation]
    {D : Set G} (hD : Dense D) :
    Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D ↔
      Nonempty (π₁.toRepresentation.Equiv π₂.toRepresentation) := by
  constructor
  · intro heq
    have hchar : π₁.toRepresentation.character = π₂.toRepresentation.character :=
      (toRepresentation_character_eq_iff_eqOn_dense hπ₁ hπ₂ hD).mpr heq
    exact Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation
      π₁.toRepresentation π₂.toRepresentation hchar
  · rintro ⟨φ⟩
    exact (character_eq_iff_eqOn_dense hπ₁ hπ₂ hD).mp
      (character_eq_of_toRepresentation_equiv hπ₁ hπ₂ φ)

/-- **Topological semisimple Brauer–Nesbitt uniqueness (continuous intertwiner form).** Under
semisimplicity in characteristic zero, dense character agreement on `D ⊆ G` is equivalent to
continuous representation isomorphism `Nonempty (ContRepresentation.Equiv π₁ π₂)`. -/
theorem character_eqOn_dense_iff_nonempty_equiv
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂)
    [π₁.toRepresentation.IsSemisimpleRepresentation]
    [π₂.toRepresentation.IsSemisimpleRepresentation]
    {D : Set G} (hD : Dense D) :
    Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D ↔
      Nonempty (ContRepresentation.Equiv π₁ π₂) := by
  rw [ContRepresentation.nonempty_equiv_iff]
  exact character_eqOn_dense_iff_nonempty_toRepresentation_equiv hπ₁ hπ₂ hD

/-- Under semisimplicity in characteristic zero, agreement of characteristic polynomials at every
`σ ∈ D` on a dense subset `D ⊆ G` is equivalent to continuous representation isomorphism. -/
theorem charpoly_eqOn_dense_iff_nonempty_equiv
    {π₁ : ContRepresentation E G V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation E G V₂} (hπ₂ : Continuous π₂)
    [π₁.toRepresentation.IsSemisimpleRepresentation]
    [π₂.toRepresentation.IsSemisimpleRepresentation]
    {D : Set G} (hD : Dense D) :
    (∀ σ ∈ D, (π₁ σ : V₁ →ₗ[E] V₁).charpoly = (π₂ σ : V₂ →ₗ[E] V₂).charpoly) ↔
      Nonempty (ContRepresentation.Equiv π₁ π₂) := by
  constructor
  · intro hcp
    exact (character_eqOn_dense_iff_nonempty_equiv hπ₁ hπ₂ hD).mp
      (character_eqOn_of_charpoly_eqOn hπ₁ hπ₂ hcp)
  · intro hequiv σ _
    have heq : Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D :=
      (character_eqOn_dense_iff_nonempty_equiv hπ₁ hπ₂ hD).mpr hequiv
    exact charpoly_eq_of_character_eqOn_dense hπ₁ hπ₂ hD heq σ

end CharpolyAndBrauerNesbitt

section UnitaryBrauerNesbitt

variable {𝕜 H W₁ W₂ : Type*} [RCLike 𝕜] [Group H] [TopologicalSpace H]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [FiniteDimensional 𝕜 W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace 𝕜 W₂] [FiniteDimensional 𝕜 W₂]

/-- **Unitary topological Brauer–Nesbitt uniqueness.** For unitary continuous group representations
on finite-dimensional inner product spaces over `ℝ` or `ℂ`, orthogonal complementation supplies
semisimplicity automatically, so dense trace equality on `D ⊆ H` is unconditionally equivalent to
continuous representation isomorphism. -/
theorem unitary_character_eqOn_dense_iff_nonempty_equiv
    {π₁ : ContRepresentation 𝕜 H W₁} (hπ₁ : Continuous π₁) (hu₁ : π₁.IsUnitary)
    {π₂ : ContRepresentation 𝕜 H W₂} (hπ₂ : Continuous π₂) (hu₂ : π₂.IsUnitary)
    {D : Set H} (hD : Dense D) :
    Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D ↔
      Nonempty (ContRepresentation.Equiv π₁ π₂) := by
  have _ : π₁.toRepresentation.IsSemisimpleRepresentation := hu₁.isSemisimpleRepresentation
  have _ : π₂.toRepresentation.IsSemisimpleRepresentation := hu₂.isSemisimpleRepresentation
  exact character_eqOn_dense_iff_nonempty_equiv hπ₁ hπ₂ hD

end UnitaryBrauerNesbitt

/-! ### Section 3: Polarized / Conjugate-Self-Dual Continuous Trace Extension (Shin 2011) -/

section ConjAutoCharacter

variable {E G V : Type*} [NontriviallyNormedField E] [CompleteSpace E]
  [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace E V] [FiniteDimensional E V]

/-- Precomposing the continuous character `π.character hπ` with a continuous multiplicative
automorphism `cAuto : G ≃* G` yields a continuous map `G → E`. -/
theorem continuous_character_comp_conjAuto (π : ContRepresentation E G V) (hπ : Continuous π)
    (cAuto : G ≃* G) (hcAuto : Continuous cAuto) :
    Continuous fun g : G ↦ π.character hπ (cAuto g) :=
  (π.character hπ).continuous.comp hcAuto

/-- **Conjugate-automorphism character** `g ↦ π.character hπ (cAuto g)`, bundled in `C(G, E)`. -/
noncomputable def conjAutoCharacter (π : ContRepresentation E G V) (hπ : Continuous π)
    (cAuto : G ≃* G) (hcAuto : Continuous cAuto) : C(G, E) where
  toFun g := π.character hπ (cAuto g)
  continuous_toFun := continuous_character_comp_conjAuto π hπ cAuto hcAuto

/-- Pointwise evaluation of `conjAutoCharacter`. -/
@[scoped simp]
theorem conjAutoCharacter_apply (π : ContRepresentation E G V) (hπ : Continuous π)
    (cAuto : G ≃* G) (hcAuto : Continuous cAuto) (g : G) :
    conjAutoCharacter π hπ cAuto hcAuto g = π.character hπ (cAuto g) := rfl

/-- Identification of `conjAutoCharacter` with the character of `π.restrict cAuto.toMonoidHom`. -/
theorem conjAutoCharacter_eq_character_restrict (π : ContRepresentation E G V) (hπ : Continuous π)
    (cAuto : G ≃* G) (hcAuto : Continuous cAuto) :
    conjAutoCharacter π hπ cAuto hcAuto =
      (π.restrict cAuto.toMonoidHom).character (hπ.comp hcAuto) := by
  ext g
  rw [conjAutoCharacter_apply, ContRepresentation.character_apply,
    ContRepresentation.character_apply, ContRepresentation.restrict_apply,
    MulEquiv.coe_toMonoidHom]

end ConjAutoCharacter

section PolarizedTraceExtension

variable {E G V : Type*} [NontriviallyNormedField E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace E V] [FiniteDimensional E V]

/-- Multiplying the inverse-evaluated character `g ↦ π.character hπ g⁻¹` by a continuous scalar
multiplier `μ : C(G, E)` yields a continuous map `G → E`. -/
theorem continuous_mul_character_inv (π : ContRepresentation E G V) (hπ : Continuous π)
    (μ : C(G, E)) :
    Continuous fun g : G ↦ μ g * π.character hπ g⁻¹ :=
  μ.continuous.mul ((π.character hπ).continuous.comp continuous_inv)

/-- **Polarized twisted-inverse character** `g ↦ μ g * π.character hπ g⁻¹`, bundled in `C(G, E)`. -/
noncomputable def polarizedInvCharacter (π : ContRepresentation E G V) (hπ : Continuous π)
    (μ : C(G, E)) : C(G, E) where
  toFun g := μ g * π.character hπ g⁻¹
  continuous_toFun := continuous_mul_character_inv π hπ μ

/-- Pointwise evaluation of `polarizedInvCharacter`. -/
@[scoped simp]
theorem polarizedInvCharacter_apply (π : ContRepresentation E G V) (hπ : Continuous π)
    (μ : C(G, E)) (g : G) :
    polarizedInvCharacter π hπ μ g = μ g * π.character hπ g⁻¹ := rfl

/-- **Dense Frobenius extension of polarized conjugate-self-dual traces.** If
`π.character hπ (cAuto σ) = μ σ * π.character hπ σ⁻¹` holds for every `σ` in a dense subset
`D ⊆ G`, then it holds for **every** `g : G`. -/
theorem character_conjAuto_eq_mul_inv_of_eqOn_dense
    (π : ContRepresentation E G V) (hπ : Continuous π)
    (cAuto : G ≃* G) (hcAuto : Continuous cAuto) (μ : C(G, E))
    {D : Set G} (hD : Dense D)
    (hpol : ∀ σ ∈ D, π.character hπ (cAuto σ) = μ σ * π.character hπ σ⁻¹) (g : G) :
    π.character hπ (cAuto g) = μ g * π.character hπ g⁻¹ := by
  have heq : Set.EqOn (conjAutoCharacter π hπ cAuto hcAuto) (polarizedInvCharacter π hπ μ) D :=
    fun σ hσ ↦ hpol σ hσ
  have hfun := Continuous.ext_on hD
    (conjAutoCharacter π hπ cAuto hcAuto).continuous
    (polarizedInvCharacter π hπ μ).continuous heq
  exact congrFun hfun g

/-- Biconditional form of dense polarized trace extension: the global conjugate-self-dual trace
law holds at every `g : G` if and only if it holds on a dense subset `D ⊆ G`. -/
theorem character_conjAuto_eq_mul_inv_iff_eqOn_dense
    (π : ContRepresentation E G V) (hπ : Continuous π)
    (cAuto : G ≃* G) (hcAuto : Continuous cAuto) (μ : C(G, E))
    {D : Set G} (hD : Dense D) :
    (∀ g : G, π.character hπ (cAuto g) = μ g * π.character hπ g⁻¹) ↔
      (∀ σ ∈ D, π.character hπ (cAuto σ) = μ σ * π.character hπ σ⁻¹) := by
  constructor
  · intro hall σ _
    exact hall σ
  · intro hpol g
    exact character_conjAuto_eq_mul_inv_of_eqOn_dense π hπ cAuto hcAuto μ hD hpol g

/-- When the polarized multiplier comes from a continuous multiplicative character `χ : G →* Eˣ`,
polarized trace equality on a dense subset `D ⊆ G` forces `(π (cAuto g) : V →ₗ[E] V)` and
`(χ g : E) • (π g⁻¹ : V →ₗ[E] V)` to have identical traces on all powers `j : ℕ` (and in particular
all `j ≥ 1`) at every `g : G`. -/
theorem trace_pow_conjAuto_eq_smul_inv_of_eqOn_dense
    (π : ContRepresentation E G V) (hπ : Continuous π)
    (cAuto : G ≃* G) (hcAuto : Continuous cAuto)
    (χ : G →* Eˣ) (hχ : Continuous fun g : G ↦ (χ g : E))
    {D : Set G} (hD : Dense D)
    (hpol : ∀ σ ∈ D, π.character hπ (cAuto σ) = (χ σ : E) * π.character hπ σ⁻¹)
    (g : G) (j : ℕ) :
    LinearMap.trace E V (((π (cAuto g) : V →ₗ[E] V) ^ j)) =
      LinearMap.trace E V ((((χ g : E) • (π g⁻¹ : V →ₗ[E] V)) ^ j)) := by
  let μ : C(G, E) := ⟨fun x ↦ (χ x : E), hχ⟩
  have hglob : π.character hπ (cAuto (g ^ j)) = (χ (g ^ j) : E) * π.character hπ (g ^ j)⁻¹ :=
    character_conjAuto_eq_mul_inv_of_eqOn_dense π hπ cAuto hcAuto μ hD hpol (g ^ j)
  have hlhs : LinearMap.trace E V (((π (cAuto g) : V →ₗ[E] V) ^ j)) =
      π.character hπ (cAuto (g ^ j)) := by
    rw [← character_pow_eq_trace_pow π hπ (cAuto g) j, ← map_pow cAuto g j]
  have hrhs : LinearMap.trace E V ((((χ g : E) • (π g⁻¹ : V →ₗ[E] V)) ^ j)) =
      (χ (g ^ j) : E) * π.character hπ (g ^ j)⁻¹ := by
    rw [smul_pow, map_smul, smul_eq_mul, ← character_pow_eq_trace_pow π hπ g⁻¹ j, inv_pow,
      map_pow χ g j, Units.val_pow_eq_pow_val]
  rw [hlhs, hrhs]
  exact hglob

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Equivalence with the algebraic twisted dual `π.toRepresentation.dual` on `Module.Dual E V`:
for every `g : G` and `j : ℕ`, the `j`-th power trace of `(χ g : E) • π.toRepresentation.dual g`
equals that of `(χ g : E) • (π g⁻¹ : V →ₗ[E] V)`. -/
theorem trace_pow_twisted_dual_eq_smul_inv
    (π : ContRepresentation E G V) (χ : G →* Eˣ) (g : G) (j : ℕ) :
    LinearMap.trace E (Module.Dual E V) ((((χ g : E) • π.toRepresentation.dual g) ^ j)) =
      LinearMap.trace E V ((((χ g : E) • (π g⁻¹ : V →ₗ[E] V)) ^ j)) := by
  rw [smul_pow, smul_pow, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  have hpow : (π.toRepresentation.dual g) ^ j =
      Module.Dual.transpose (((π g⁻¹ : V →ₗ[E] V) ^ j)) := by
    rw [← map_pow π.toRepresentation.dual g j, Representation.dual_apply, ← inv_pow,
      map_pow π.toRepresentation g⁻¹ j]
    rfl
  rw [hpow, LinearMap.trace_transpose']

/-- **Global polarized characteristic-polynomial rigidity (scaled inverse form).** Over a complete
nontrivially normed field `E` of characteristic zero, if `π.character hπ (cAuto σ) =
(χ σ : E) * π.character hπ σ⁻¹` holds on a dense subset `D ⊆ G` for a continuous character
`χ : G →* Eˣ`, then at **every** `g : G`, `(π (cAuto g) : V →ₗ[E] V)` and
`(χ g : E) • (π g⁻¹ : V →ₗ[E] V)` have identical characteristic polynomials. -/
theorem charpoly_conjAuto_eq_smul_inv_of_eqOn_dense [CharZero E]
    (π : ContRepresentation E G V) (hπ : Continuous π)
    (cAuto : G ≃* G) (hcAuto : Continuous cAuto)
    (χ : G →* Eˣ) (hχ : Continuous fun g : G ↦ (χ g : E))
    {D : Set G} (hD : Dense D)
    (hpol : ∀ σ ∈ D, π.character hπ (cAuto σ) = (χ σ : E) * π.character hπ σ⁻¹) (g : G) :
    (π (cAuto g) : V →ₗ[E] V).charpoly = ((χ g : E) • (π g⁻¹ : V →ₗ[E] V)).charpoly := by
  refine LinearMap.charpoly_eq_of_trace_pow_eq rfl fun j _ _ ↦ ?_
  exact trace_pow_conjAuto_eq_smul_inv_of_eqOn_dense π hπ cAuto hcAuto χ hχ hD hpol g j

/-- **Global polarized characteristic-polynomial rigidity (algebraic twisted-dual form).** Under
the hypotheses of `charpoly_conjAuto_eq_smul_inv_of_eqOn_dense`, `(π (cAuto g) : V →ₗ[E] V)` and
`(χ g : E) • π.toRepresentation.dual g` on `Module.Dual E V` have identical characteristic
polynomials at **every** `g : G`. -/
theorem charpoly_conjAuto_eq_twisted_dual_of_eqOn_dense [CharZero E]
    (π : ContRepresentation E G V) (hπ : Continuous π)
    (cAuto : G ≃* G) (hcAuto : Continuous cAuto)
    (χ : G →* Eˣ) (hχ : Continuous fun g : G ↦ (χ g : E))
    {D : Set G} (hD : Dense D)
    (hpol : ∀ σ ∈ D, π.character hπ (cAuto σ) = (χ σ : E) * π.character hπ σ⁻¹) (g : G) :
    (π (cAuto g) : V →ₗ[E] V).charpoly = ((χ g : E) • π.toRepresentation.dual g).charpoly := by
  have hdim : Module.finrank E V = Module.finrank E (Module.Dual E V) :=
    Subspace.dual_finrank_eq.symm
  refine LinearMap.charpoly_eq_of_trace_pow_eq hdim fun j _ _ ↦ ?_
  rw [trace_pow_twisted_dual_eq_smul_inv π χ g j]
  exact trace_pow_conjAuto_eq_smul_inv_of_eqOn_dense π hπ cAuto hcAuto χ hχ hD hpol g j

end PolarizedTraceExtension

section TwistedContragredient

variable {E G V : Type*} [NontriviallyNormedField E] [Group G]
  [NormedAddCommGroup V] [NormedSpace E V]

/-- The one-dimensional continuous representation of `G` on `E` through a multiplicative character
`χ : G →* Eˣ`, sending `g` to `(χ g : E) • ContinuousLinearMap.id E E`. -/
noncomputable def scalarContRep (χ : G →* Eˣ) : ContRepresentation E G E :=
  ContRepresentation.ofMonoidHom
    { toFun g := (χ g : E) • ContinuousLinearMap.id E E
      map_one' := by
        rw [map_one, Units.val_one, one_smul]
        rfl
      map_mul' g h := by
        ext
        simp [mul_comm] }

/-- Pointwise action of `scalarContRep χ`. -/
@[scoped simp]
theorem scalarContRep_apply (χ : G →* Eˣ) (g : G) (x : E) :
    scalarContRep χ g x = (χ g : E) * x := rfl

/-- Operator-norm continuity of `scalarContRep χ` from scalar continuity of `χ`. -/
theorem continuous_scalarContRep [TopologicalSpace G]
    (χ : G →* Eˣ) (hχ : Continuous fun g : G ↦ (χ g : E)) :
    Continuous (scalarContRep χ) := hχ.smul continuous_const

/-- The character of `scalarContRep χ` at `g` is `(χ g : E)`. -/
theorem character_scalarContRep [CompleteSpace E] [TopologicalSpace G]
    (χ : G →* Eˣ) (hχ : Continuous fun g : G ↦ (χ g : E)) (g : G) :
    (scalarContRep χ).character (continuous_scalarContRep χ hχ) g = (χ g : E) := by
  rw [ContRepresentation.character_apply]
  have hlin : ((scalarContRep χ g : E →L[E] E) : E →ₗ[E] E) = (χ g : E) • LinearMap.id := by
    apply LinearMap.ext_ring
    simp
  rw [hlin, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- **Continuous twisted contragredient representation** `π^\vee ⊗ χ` on the topological dual space
`V →L[E] E`, realized as `ContRepresentation.linHom π (scalarContRep χ)` so `g` sends `ℓ` to
`v ↦ (χ g : E) * ℓ (π g⁻¹ v)`. -/
noncomputable def twistedDual (π : ContRepresentation E G V) (χ : G →* Eˣ) :
    ContRepresentation E G (V →L[E] E) :=
  ContRepresentation.linHom π (scalarContRep χ)

/-- Evaluation of `twistedDual π χ` on a functional `ℓ : V →L[E] E` and a vector `v : V`. -/
@[scoped simp]
theorem twistedDual_apply_apply (π : ContRepresentation E G V) (χ : G →* Eˣ)
    (g : G) (ℓ : V →L[E] E) (v : V) :
    twistedDual π χ g ℓ v = (χ g : E) * ℓ (π g⁻¹ v) := by
  rw [twistedDual, ContRepresentation.linHom_apply_apply, scalarContRep_apply]

/-- Operator-norm continuity of `twistedDual π χ`. -/
theorem continuous_twistedDual [TopologicalSpace G] [IsTopologicalGroup G]
    (π : ContRepresentation E G V) (hπ : Continuous π)
    (χ : G →* Eˣ) (hχ : Continuous fun g : G ↦ (χ g : E)) :
    Continuous (twistedDual π χ) :=
  ContRepresentation.continuous_linHom π (scalarContRep χ) hπ (continuous_scalarContRep χ hχ)

/-- The continuous character of `twistedDual π χ` is `g ↦ (χ g : E) * π.character hπ g⁻¹`. -/
theorem character_twistedDual [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G]
    [FiniteDimensional E V]
    (π : ContRepresentation E G V) (hπ : Continuous π)
    (χ : G →* Eˣ) (hχ : Continuous fun g : G ↦ (χ g : E)) (g : G) :
    (twistedDual π χ).character (continuous_twistedDual π hπ χ hχ) g =
      (χ g : E) * π.character hπ g⁻¹ := by
  have hlin := ContRepresentation.character_linHom π (scalarContRep χ) hπ
    (continuous_scalarContRep χ hχ) g
  change (twistedDual π χ).character (continuous_twistedDual π hπ χ hχ) g =
    π.character hπ g⁻¹ * (scalarContRep χ).character (continuous_scalarContRep χ hχ) g at hlin
  rw [hlin, character_scalarContRep χ hχ g, mul_comm]

/-- **Polarized semisimple Brauer–Nesbitt equivalence (Shin 2011, Theorem 1.2(ii)).** Over a
characteristic-zero complete nontrivially normed field `E`, if `π.restrict cAuto.toMonoidHom` and
`twistedDual π χ` have semisimple underlying representations, then the polarized trace identity on
a dense subset `D ⊆ G` is equivalent to a continuous equivalence
`ContRepresentation.Equiv (π.restrict cAuto.toMonoidHom) (twistedDual π χ)`. -/
theorem nonempty_equiv_restrict_conjAuto_twistedDual_iff_eqOn_dense
    [CompleteSpace E] [CharZero E] [TopologicalSpace G] [IsTopologicalGroup G]
    [FiniteDimensional E V]
    (π : ContRepresentation E G V) (hπ : Continuous π)
    (cAuto : G ≃* G) (hcAuto : Continuous cAuto)
    (χ : G →* Eˣ) (hχ : Continuous fun g : G ↦ (χ g : E))
    [(π.restrict cAuto.toMonoidHom).toRepresentation.IsSemisimpleRepresentation]
    [(twistedDual π χ).toRepresentation.IsSemisimpleRepresentation]
    {D : Set G} (hD : Dense D) :
    (∀ σ ∈ D, π.character hπ (cAuto σ) = (χ σ : E) * π.character hπ σ⁻¹) ↔
      Nonempty (ContRepresentation.Equiv (π.restrict cAuto.toMonoidHom) (twistedDual π χ)) := by
  have hcont₁ : Continuous (π.restrict cAuto.toMonoidHom) := hπ.comp hcAuto
  rw [← character_eqOn_dense_iff_nonempty_equiv hcont₁
    (continuous_twistedDual π hπ χ hχ) hD]
  refine forall₂_congr fun σ _ ↦ ?_
  rw [ContRepresentation.character_apply (π.restrict cAuto.toMonoidHom) hcont₁,
    ContRepresentation.restrict_apply, MulEquiv.coe_toMonoidHom,
    ← ContRepresentation.character_apply π hπ, character_twistedDual π hπ χ hχ σ]

/-- Forward implication of `nonempty_equiv_restrict_conjAuto_twistedDual_iff_eqOn_dense`. -/
theorem nonempty_equiv_restrict_conjAuto_twistedDual_of_eqOn_dense
    [CompleteSpace E] [CharZero E] [TopologicalSpace G] [IsTopologicalGroup G]
    [FiniteDimensional E V]
    (π : ContRepresentation E G V) (hπ : Continuous π)
    (cAuto : G ≃* G) (hcAuto : Continuous cAuto)
    (χ : G →* Eˣ) (hχ : Continuous fun g : G ↦ (χ g : E))
    [(π.restrict cAuto.toMonoidHom).toRepresentation.IsSemisimpleRepresentation]
    [(twistedDual π χ).toRepresentation.IsSemisimpleRepresentation]
    {D : Set G} (hD : Dense D)
    (hpol : ∀ σ ∈ D, π.character hπ (cAuto σ) = (χ σ : E) * π.character hπ σ⁻¹) :
    Nonempty (ContRepresentation.Equiv (π.restrict cAuto.toMonoidHom) (twistedDual π χ)) :=
  (nonempty_equiv_restrict_conjAuto_twistedDual_iff_eqOn_dense π hπ cAuto hcAuto χ hχ hD).mp hpol

end TwistedContragredient

/-! ### Section 4: Unitary Diagonal Ground Producers on `ℂ²` (`ZMod n`, `ℤ`, and `ℝ`) -/

section UnitaryDiagonalGroundProducers

/-- Continuous `2 × 2` diagonal operator on `EuclideanSpace ℂ (Fin 2)` scaling coordinate `0` by
`c₀` and coordinate `1` by `c₁`. -/
noncomputable def diagTwoCLM (c₀ c₁ : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal ![c₀, c₁]))

/-- Underlying linear map of `diagTwoCLM c₀ c₁`. -/
@[scoped simp]
theorem coe_diagTwoCLM (c₀ c₁ : ℂ) :
    (diagTwoCLM c₀ c₁ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) =
      Matrix.toEuclideanLin (Matrix.diagonal ![c₀, c₁]) := rfl

/-- Coordinatewise action of `diagTwoCLM c₀ c₁` on `v : EuclideanSpace ℂ (Fin 2)`. -/
@[scoped simp]
theorem diagTwoCLM_apply (c₀ c₁ : ℂ) (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (diagTwoCLM c₀ c₁ v) i = (![c₀, c₁] i) * v i := by
  change (Matrix.toLpLin 2 2 (Matrix.diagonal ![c₀, c₁]) v) i = (![c₀, c₁] i) * v i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- `diagTwoCLM 1 1` is the identity continuous linear operator. -/
theorem diagTwoCLM_one_one : diagTwoCLM 1 1 = 1 := by
  ext v i
  fin_cases i
  · simp
  · simp

/-- `diagTwoCLM` multiplies entrywise. -/
theorem diagTwoCLM_mul (a₀ a₁ b₀ b₁ : ℂ) :
    diagTwoCLM (a₀ * b₀) (a₁ * b₁) = diagTwoCLM a₀ a₁ * diagTwoCLM b₀ b₁ := by
  ext v i
  fin_cases i
  · simp [mul_assoc]
  · simp [mul_assoc]

/-- Decomposition of `diagTwoCLM c₀ c₁` into a `ℂ`-linear combination of two fixed projectors,
rendering continuity in `(c₀, c₁)` immediate. -/
theorem diagTwoCLM_eq_smul_add_smul (c₀ c₁ : ℂ) :
    diagTwoCLM c₀ c₁ = c₀ • diagTwoCLM 1 0 + c₁ • diagTwoCLM 0 1 := by
  ext v i
  fin_cases i
  · simp
  · simp

/-- Continuity of `g ↦ diagTwoCLM (f₀ g) (f₁ g)` from continuity of its two diagonal entries. -/
theorem continuous_diagTwoCLM {X : Type*} [TopologicalSpace X] {f₀ f₁ : X → ℂ}
    (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) :
    Continuous fun x ↦ diagTwoCLM (f₀ x) (f₁ x) := by
  have hdecomp : (fun x ↦ diagTwoCLM (f₀ x) (f₁ x)) =
      fun x ↦ f₀ x • diagTwoCLM 1 0 + f₁ x • diagTwoCLM 0 1 := by
    funext x
    exact diagTwoCLM_eq_smul_add_smul (f₀ x) (f₁ x)
  rw [hdecomp]
  exact (hf₀.smul continuous_const).add (hf₁.smul continuous_const)

/-- Algebraic trace of `diagTwoCLM c₀ c₁`. -/
theorem trace_diagTwoCLM (c₀ c₁ : ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2)) (diagTwoCLM c₀ c₁) = c₀ + c₁ := by
  rw [coe_diagTwoCLM, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq,
    Matrix.trace_fin_two]
  simp

/-- Characteristic polynomial of `diagTwoCLM c₀ c₁`. -/
theorem charpoly_diagTwoCLM (c₀ c₁ : ℂ) :
    (diagTwoCLM c₀ c₁ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).charpoly =
      (X - C c₀) * (X - C c₁) := by
  rw [coe_diagTwoCLM, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin,
    Matrix.charpoly_diagonal]
  simp [Fin.prod_univ_two]

/-- **Unitary `2 × 2` diagonal continuous representation** on `EuclideanSpace ℂ (Fin 2)` attached
to any pair of unit-circle characters `α β : G →* Circle`. -/
noncomputable def unitaryDiagTwo {G : Type*} [Monoid G] (α β : G →* Circle) :
    ContRepresentation ℂ G (EuclideanSpace ℂ (Fin 2)) :=
  ContRepresentation.ofMonoidHom
    { toFun g := diagTwoCLM (α g : ℂ) (β g : ℂ)
      map_one' := by simp [diagTwoCLM_one_one]
      map_mul' g h := by simp [diagTwoCLM_mul] }

/-- Operator evaluation of `unitaryDiagTwo α β`. -/
@[scoped simp]
theorem unitaryDiagTwo_apply {G : Type*} [Monoid G] (α β : G →* Circle) (g : G) :
    unitaryDiagTwo α β g = diagTwoCLM (α g : ℂ) (β g : ℂ) := rfl

/-- Operator-norm continuity of `unitaryDiagTwo α β` from continuity of `α` and `β`. -/
theorem continuous_unitaryDiagTwo {G : Type*} [Monoid G] [TopologicalSpace G]
    {α β : G →* Circle} (hα : Continuous α) (hβ : Continuous β) :
    Continuous (unitaryDiagTwo α β) :=
  continuous_diagTwoCLM (continuous_subtype_val.comp hα) (continuous_subtype_val.comp hβ)

/-- `unitaryDiagTwo α β` preserves the Hermitian inner product on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isUnitary_unitaryDiagTwo {G : Type*} [Monoid G] (α β : G →* Circle) :
    (unitaryDiagTwo α β).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g v
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  fin_cases i
  · simp
  · simp

/-- When `G` is a group, `unitaryDiagTwo α β` is automatically semisimple over `ℂ[G]`. -/
theorem isSemisimpleRepresentation_unitaryDiagTwo {G : Type*} [Group G] (α β : G →* Circle) :
    (unitaryDiagTwo α β).toRepresentation.IsSemisimpleRepresentation :=
  (isUnitary_unitaryDiagTwo α β).isSemisimpleRepresentation

/-- Explicit character formula `(α g : ℂ) + (β g : ℂ)` for `unitaryDiagTwo α β`. -/
theorem character_unitaryDiagTwo {G : Type*} [Monoid G] [TopologicalSpace G]
    {α β : G →* Circle} (hα : Continuous α) (hβ : Continuous β) (g : G) :
    (unitaryDiagTwo α β).character (continuous_unitaryDiagTwo hα hβ) g =
      (α g : ℂ) + (β g : ℂ) := by
  rw [ContRepresentation.character_apply, unitaryDiagTwo_apply, trace_diagTwoCLM]

/-- Explicit characteristic polynomial `(X - C (α g)) * (X - C (β g))` for `unitaryDiagTwo α β`. -/
theorem charpoly_unitaryDiagTwo {G : Type*} [Monoid G] (α β : G →* Circle) (g : G) :
    (unitaryDiagTwo α β g : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).charpoly =
      (X - C (α g : ℂ)) * (X - C (β g : ℂ)) := by
  rw [unitaryDiagTwo_apply, charpoly_diagTwoCLM]

/-- Permuting the diagonal characters `(α, β) ↦ (β, α)` preserves traces globally, producing
continuously isomorphic representations via `unitary_character_eqOn_dense_iff_nonempty_equiv`. -/
theorem nonempty_equiv_unitaryDiagTwo_swap {G : Type*} [Group G] [TopologicalSpace G]
    {α β : G →* Circle} (hα : Continuous α) (hβ : Continuous β) :
    Nonempty (ContRepresentation.Equiv (unitaryDiagTwo α β) (unitaryDiagTwo β α)) := by
  refine (unitary_character_eqOn_dense_iff_nonempty_equiv
    (continuous_unitaryDiagTwo hα hβ) (isUnitary_unitaryDiagTwo α β)
    (continuous_unitaryDiagTwo hβ hα) (isUnitary_unitaryDiagTwo β α) dense_univ).mp ?_
  intro g _
  rw [character_unitaryDiagTwo hα hβ g, character_unitaryDiagTwo hβ hα g, add_comm]

/-- Multiplicative unit-circle character of `Multiplicative (ZMod n)` with integer frequency `k`. -/
noncomputable def zmodCircleChar (n : ℕ) [NeZero n] (k : ℤ) :
    Multiplicative (ZMod n) →* Circle :=
  (zpowGroupHom k).comp (ZMod.toCircle (N := n)).toMonoidHom

/-- **Ground producer 1A (`ZMod n`).** Unitary diagonal continuous representation of the finite
cyclic group `Multiplicative (ZMod n)` (with discrete topology) on `EuclideanSpace ℂ (Fin 2)` with
integer frequencies `(a, b)`. -/
noncomputable def zmodUnitaryDiagTwo (n : ℕ) [NeZero n] (a b : ℤ) :
    ContRepresentation ℂ (Multiplicative (ZMod n)) (EuclideanSpace ℂ (Fin 2)) :=
  unitaryDiagTwo (zmodCircleChar n a) (zmodCircleChar n b)

/-- Continuity of `zmodUnitaryDiagTwo n a b` for the discrete topology on
`Multiplicative (ZMod n)`. -/
theorem continuous_zmodUnitaryDiagTwo (n : ℕ) [NeZero n] (a b : ℤ) :
    Continuous (zmodUnitaryDiagTwo n a b) :=
  continuous_unitaryDiagTwo continuous_of_discreteTopology continuous_of_discreteTopology

/-- Unitarity of `zmodUnitaryDiagTwo n a b`. -/
theorem isUnitary_zmodUnitaryDiagTwo (n : ℕ) [NeZero n] (a b : ℤ) :
    (zmodUnitaryDiagTwo n a b).IsUnitary := isUnitary_unitaryDiagTwo _ _

/-- Semisimplicity of `zmodUnitaryDiagTwo n a b`. -/
theorem isSemisimpleRepresentation_zmodUnitaryDiagTwo (n : ℕ) [NeZero n] (a b : ℤ) :
    (zmodUnitaryDiagTwo n a b).toRepresentation.IsSemisimpleRepresentation :=
  isSemisimpleRepresentation_unitaryDiagTwo _ _

/-- Explicit character formula for `zmodUnitaryDiagTwo n a b` at `Multiplicative.ofAdd x`. -/
theorem character_zmodUnitaryDiagTwo (n : ℕ) [NeZero n] (a b : ℤ) (x : ZMod n) :
    (zmodUnitaryDiagTwo n a b).character (continuous_zmodUnitaryDiagTwo n a b)
      (Multiplicative.ofAdd x) =
      (ZMod.stdAddChar x) ^ a + (ZMod.stdAddChar x) ^ b := by
  rw [ContRepresentation.character_apply, zmodUnitaryDiagTwo, unitaryDiagTwo_apply,
    trace_diagTwoCLM]
  simp [zmodCircleChar, zpowGroupHom, ZMod.stdAddChar_apply]

/-- Multiplicative unit-circle character of `Multiplicative ℤ` sending `ofAdd m ↦ u ^ m`. -/
noncomputable def intCircleChar (u : Circle) : Multiplicative ℤ →* Circle where
  toFun g := u ^ Multiplicative.toAdd g
  map_one' := by simp
  map_mul' g h := by rw [toAdd_mul, zpow_add]

/-- **Ground producer 1B (`Multiplicative ℤ`).** Unitary diagonal continuous representation of
`Multiplicative ℤ` (with discrete topology) on `EuclideanSpace ℂ (Fin 2)` attached to eigenvalues
`u₁, u₂ : Circle`. -/
noncomputable def intUnitaryDiagTwo (u₁ u₂ : Circle) :
    ContRepresentation ℂ (Multiplicative ℤ) (EuclideanSpace ℂ (Fin 2)) :=
  unitaryDiagTwo (intCircleChar u₁) (intCircleChar u₂)

/-- Continuity of `intUnitaryDiagTwo u₁ u₂`. -/
theorem continuous_intUnitaryDiagTwo (u₁ u₂ : Circle) : Continuous (intUnitaryDiagTwo u₁ u₂) :=
  continuous_unitaryDiagTwo continuous_of_discreteTopology continuous_of_discreteTopology

/-- Unitarity of `intUnitaryDiagTwo u₁ u₂`. -/
theorem isUnitary_intUnitaryDiagTwo (u₁ u₂ : Circle) : (intUnitaryDiagTwo u₁ u₂).IsUnitary :=
  isUnitary_unitaryDiagTwo _ _

/-- Semisimplicity of `intUnitaryDiagTwo u₁ u₂`. -/
theorem isSemisimpleRepresentation_intUnitaryDiagTwo (u₁ u₂ : Circle) :
    (intUnitaryDiagTwo u₁ u₂).toRepresentation.IsSemisimpleRepresentation :=
  isSemisimpleRepresentation_unitaryDiagTwo _ _

/-- Explicit character `(u₁ : ℂ) ^ m + (u₂ : ℂ) ^ m` of `intUnitaryDiagTwo u₁ u₂` at `ofAdd m`. -/
theorem character_intUnitaryDiagTwo (u₁ u₂ : Circle) (m : ℤ) :
    (intUnitaryDiagTwo u₁ u₂).character (continuous_intUnitaryDiagTwo u₁ u₂)
      (Multiplicative.ofAdd m) =
      (u₁ : ℂ) ^ m + (u₂ : ℂ) ^ m := by
  rw [ContRepresentation.character_apply, intUnitaryDiagTwo, unitaryDiagTwo_apply,
    trace_diagTwoCLM]
  simp [intCircleChar]

/-- Explicit characteristic polynomial `(X - C (u₁ ^ m)) * (X - C (u₂ ^ m))` of
`intUnitaryDiagTwo u₁ u₂` at `ofAdd m`. -/
theorem charpoly_intUnitaryDiagTwo (u₁ u₂ : Circle) (m : ℤ) :
    (intUnitaryDiagTwo u₁ u₂ (Multiplicative.ofAdd m) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).charpoly =
      (X - C ((u₁ : ℂ) ^ m)) * (X - C ((u₂ : ℂ) ^ m)) := by
  rw [intUnitaryDiagTwo, charpoly_unitaryDiagTwo]
  simp [intCircleChar]

/-- Continuous unit-circle character of `Multiplicative ℝ` with angular frequency `ω : ℝ`. -/
noncomputable def realOscillatorChar (ω : ℝ) : Multiplicative ℝ →* Circle where
  toFun g := Circle.exp (ω * Multiplicative.toAdd g)
  map_one' := by simp
  map_mul' g h := by rw [toAdd_mul, mul_add, Circle.exp_add]

/-- Continuity of `realOscillatorChar ω` on `Multiplicative ℝ`. -/
theorem continuous_realOscillatorChar (ω : ℝ) : Continuous (realOscillatorChar ω) :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_toAdd)

/-- **Ground producer 1C (non-discrete `Multiplicative ℝ` with proper dense subset).** Continuous
unitary diagonal oscillator representation on `EuclideanSpace ℂ (Fin 2)` with frequencies
`ω₁, ω₂ : ℝ`. -/
noncomputable def realOscillatorDiag (ω₁ ω₂ : ℝ) :
    ContRepresentation ℂ (Multiplicative ℝ) (EuclideanSpace ℂ (Fin 2)) :=
  unitaryDiagTwo (realOscillatorChar ω₁) (realOscillatorChar ω₂)

/-- Operator-norm continuity of `realOscillatorDiag ω₁ ω₂`. -/
theorem continuous_realOscillatorDiag (ω₁ ω₂ : ℝ) : Continuous (realOscillatorDiag ω₁ ω₂) :=
  continuous_unitaryDiagTwo (continuous_realOscillatorChar ω₁) (continuous_realOscillatorChar ω₂)

/-- The Frobenius-like dense subset `ofAdd '' {x : ℝ | Irrational x}` of `Multiplicative ℝ`, which
is topologically dense yet omits the identity element `1 = ofAdd 0` and all rational translates. -/
def irrationalMulSet : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' {x : ℝ | Irrational x}

/-- `irrationalMulSet` is topologically dense in `Multiplicative ℝ`, yet `1 ∉ irrationalMulSet`. -/
theorem dense_irrationalMulSet_and_one_notMem :
    Dense irrationalMulSet ∧ (1 : Multiplicative ℝ) ∉ irrationalMulSet := by
  refine ⟨?_, ?_⟩
  · exact Multiplicative.ofAdd.surjective.denseRange.dense_image continuous_ofAdd dense_irrational
  · rintro ⟨x, hx, h0⟩
    have hx0 : x = 0 := Multiplicative.ofAdd.injective h0
    rw [hx0] at hx
    exact not_irrational_zero hx

/-- Concrete instantiation of `charpoly_eq_of_character_eqOn_dense` on `irrationalMulSet` (where
`1 ∉ irrationalMulSet`): agreement of two oscillator characters at irrational times forces identical
characteristic polynomials at **all** `g : Multiplicative ℝ` (including rational times and `1`). -/
theorem realOscillatorDiag_charpoly_eq_of_eqOn_irrational {ω₁ ω₂ ν₁ ν₂ : ℝ}
    (heq : Set.EqOn
      ((realOscillatorDiag ω₁ ω₂).character (continuous_realOscillatorDiag ω₁ ω₂))
      ((realOscillatorDiag ν₁ ν₂).character (continuous_realOscillatorDiag ν₁ ν₂))
      irrationalMulSet)
    (g : Multiplicative ℝ) :
    (realOscillatorDiag ω₁ ω₂ g :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).charpoly =
      (realOscillatorDiag ν₁ ν₂ g :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).charpoly :=
  charpoly_eq_of_character_eqOn_dense
    (continuous_realOscillatorDiag ω₁ ω₂)
    (continuous_realOscillatorDiag ν₁ ν₂)
    dense_irrationalMulSet_and_one_notMem.1 heq g

end UnitaryDiagonalGroundProducers

/-! ### Section 5: Polarized Conjugate-Self-Dual Ground Producer on `Circle × Circle` -/

section PolarizedTorusGroundProducer

/-- First diagonal character `(z₁, z₂) ↦ z₁ ^ 2` on `Circle × Circle`. -/
noncomputable def torusCharFstSq : Circle × Circle →* Circle where
  toFun p := p.1 ^ 2
  map_one' := by simp
  map_mul' p q := by simp [mul_pow]

/-- Second diagonal character `(z₁, z₂) ↦ z₁ * z₂` on `Circle × Circle`. -/
noncomputable def torusCharMul : Circle × Circle →* Circle where
  toFun p := p.1 * p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul]
    ac_rfl

/-- Continuous involutive outer automorphism `(z₁, z₂) ↦ (z₂, z₁)` of `Circle × Circle`. -/
noncomputable def torusConjAuto : (Circle × Circle) ≃* (Circle × Circle) := MulEquiv.prodComm

/-- Continuity of `torusConjAuto`. -/
theorem continuous_torusConjAuto : Continuous torusConjAuto := continuous_swap

/-- Polarizing multiplier character `(z₁, z₂) ↦ ((z₁ * z₂) ^ 2 : ℂˣ)` on `Circle × Circle`. -/
noncomputable def torusPolarizerChar : Circle × Circle →* ℂˣ where
  toFun p := Units.mk0 (((p.1 : ℂ) * (p.2 : ℂ)) ^ 2)
    (pow_ne_zero 2 (mul_ne_zero (Circle.coe_ne_zero p.1) (Circle.coe_ne_zero p.2)))
  map_one' := by
    ext
    simp
  map_mul' p q := by
    ext
    simp only [Units.val_mul, Units.val_mk0, Prod.fst_mul, Prod.snd_mul, Circle.coe_mul]
    ring

/-- Evaluation of `torusPolarizerChar` in `ℂ`. -/
@[scoped simp]
theorem coe_torusPolarizerChar (p : Circle × Circle) :
    (torusPolarizerChar p : ℂ) = ((p.1 : ℂ) * (p.2 : ℂ)) ^ 2 := rfl

/-- Continuity of `p ↦ (torusPolarizerChar p : ℂ)`. -/
theorem continuous_coe_torusPolarizerChar :
    Continuous fun p : Circle × Circle ↦ (torusPolarizerChar p : ℂ) := by
  have hfun : (fun p : Circle × Circle ↦ (torusPolarizerChar p : ℂ)) =
      fun p ↦ ((p.1 : ℂ) * (p.2 : ℂ)) ^ 2 := by
    funext p
    exact coe_torusPolarizerChar p
  rw [hfun]
  exact (continuous_pow 2).comp
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))

/-- **Ground producer 2 (polarized conjugate-self-dual representation on `ℂ²`).** Unitary
continuous representation `(z₁, z₂) ↦ diag(z₁ ^ 2, z₁ * z₂)` of `Circle × Circle`. -/
noncomputable def torusPolarizedRep :
    ContRepresentation ℂ (Circle × Circle) (EuclideanSpace ℂ (Fin 2)) :=
  unitaryDiagTwo torusCharFstSq torusCharMul

/-- Operator-norm continuity of `torusPolarizedRep`. -/
theorem continuous_torusPolarizedRep : Continuous torusPolarizedRep :=
  continuous_unitaryDiagTwo ((continuous_pow 2).comp continuous_fst)
    (continuous_fst.mul continuous_snd)

/-- Unitarity of `torusPolarizedRep`. -/
theorem isUnitary_torusPolarizedRep : torusPolarizedRep.IsUnitary :=
  isUnitary_unitaryDiagTwo _ _

/-- Explicit character `(z₁ : ℂ) ^ 2 + (z₁ : ℂ) * (z₂ : ℂ)` of `torusPolarizedRep`. -/
theorem character_torusPolarizedRep (p : Circle × Circle) :
    torusPolarizedRep.character continuous_torusPolarizedRep p =
      (p.1 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ) := by
  rw [ContRepresentation.character_apply, torusPolarizedRep, unitaryDiagTwo_apply,
    trace_diagTwoCLM]
  simp [torusCharFstSq, torusCharMul]

/-- `torusPolarizedRep` is **genuinely non-self-conjugate**: its `torusConjAuto`-twist does not
have the same character as `torusPolarizedRep` itself (witnessed at `(i, 1)`, where
`-1 + i ≠ 1 + i`). -/
theorem torusPolarizedRep_conjAuto_character_ne_self :
    conjAutoCharacter torusPolarizedRep continuous_torusPolarizedRep
        torusConjAuto continuous_torusConjAuto ≠
      torusPolarizedRep.character continuous_torusPolarizedRep := by
  intro heq
  let iCircle : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hval := congr($heq (iCircle, 1))
  rw [conjAutoCharacter_apply, character_torusPolarizedRep, character_torusPolarizedRep] at hval
  have hc : torusConjAuto (iCircle, 1) = (1, iCircle) := rfl
  rw [hc] at hval
  change (1 : ℂ) ^ 2 + 1 * Complex.I = Complex.I ^ 2 + Complex.I * 1 at hval
  have hre := congrArg Complex.re hval
  norm_num at hre

/-- Exact polarized `torusConjAuto` dual trace law satisfied by `torusPolarizedRep` at every
`p : Circle × Circle`. -/
theorem torusPolarizedRep_polarized_trace (p : Circle × Circle) :
    torusPolarizedRep.character continuous_torusPolarizedRep (torusConjAuto p) =
      (torusPolarizerChar p : ℂ) *
        torusPolarizedRep.character continuous_torusPolarizedRep p⁻¹ := by
  rw [character_torusPolarizedRep, character_torusPolarizedRep, coe_torusPolarizerChar]
  have hz₁ : (p.1 : ℂ) ≠ 0 := Circle.coe_ne_zero p.1
  have hz₂ : (p.2 : ℂ) ≠ 0 := Circle.coe_ne_zero p.2
  have hinv₁ : ((p⁻¹.1 : Circle) : ℂ) = (p.1 : ℂ)⁻¹ := by simp
  have hinv₂ : ((p⁻¹.2 : Circle) : ℂ) = (p.2 : ℂ)⁻¹ := by simp
  rw [hinv₁, hinv₂]
  change (p.2 : ℂ) ^ 2 + (p.2 : ℂ) * (p.1 : ℂ) =
    ((p.1 : ℂ) * (p.2 : ℂ)) ^ 2 * (((p.1 : ℂ)⁻¹) ^ 2 + (p.1 : ℂ)⁻¹ * (p.2 : ℂ)⁻¹)
  field_simp [hz₁, hz₂]

/-- Global polarized characteristic-polynomial identity for `torusPolarizedRep`, deduced directly
from `charpoly_conjAuto_eq_smul_inv_of_eqOn_dense`. -/
theorem torusPolarizedRep_polarized_charpoly (p : Circle × Circle) :
    (torusPolarizedRep (torusConjAuto p) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).charpoly =
      ((torusPolarizerChar p : ℂ) •
        (torusPolarizedRep p⁻¹ :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))).charpoly :=
  charpoly_conjAuto_eq_smul_inv_of_eqOn_dense
    torusPolarizedRep continuous_torusPolarizedRep
    torusConjAuto continuous_torusConjAuto
    torusPolarizerChar continuous_coe_torusPolarizerChar
    dense_univ (fun σ _ ↦ torusPolarizedRep_polarized_trace σ) p

end PolarizedTorusGroundProducer

/-! ### Section 6: Ribet's Unipotent Shear Counterexample and Indispensability of Semisimplicity -/

section RibetShearCounterexample

/-- Upper-triangular `2 × 2` unipotent shear matrix `Matrix.of ![![1, m], ![0, 1]]` over `ℂ`. -/
def shearMatrix (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, (m : ℂ)], ![0, 1]]

/-- At `m = 0`, `shearMatrix 0` is the `2 × 2` identity matrix. -/
@[scoped simp]
theorem shearMatrix_zero : shearMatrix 0 = 1 := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [shearMatrix]
    · simp [shearMatrix]
  · fin_cases j
    · simp [shearMatrix]
    · simp [shearMatrix]

/-- Unipotent shear matrices multiply additively in the upper-right entry:
`shearMatrix (m + n) = shearMatrix m * shearMatrix n`. -/
theorem shearMatrix_add (m n : ℤ) :
    shearMatrix (m + n) = shearMatrix m * shearMatrix n := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · fin_cases j
    · simp [shearMatrix]
    · simp [shearMatrix]
      ring
  · fin_cases j
    · simp [shearMatrix]
    · simp [shearMatrix]

/-- Trace of `shearMatrix m` is identically `2`. -/
theorem trace_shearMatrix (m : ℤ) : (shearMatrix m).trace = 2 := by
  rw [Matrix.trace_fin_two]
  simp [shearMatrix]
  norm_num

/-- Determinant of `shearMatrix m` is identically `1`. -/
theorem det_shearMatrix (m : ℤ) : (shearMatrix m).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [shearMatrix]

/-- Characteristic polynomial of `shearMatrix m` is identically `(X - 1) ^ 2`. -/
theorem charpoly_shearMatrix (m : ℤ) : (shearMatrix m).charpoly = (X - 1) ^ 2 := by
  rw [Matrix.charpoly_fin_two, trace_shearMatrix, det_shearMatrix]
  simp only [map_ofNat, map_one]
  ring

/-- **Ribet's non-semisimple unipotent shear representation** of `Multiplicative ℤ` on `Fin 2 → ℂ`,
sending `Multiplicative.ofAdd m` to the continuous linear operator of `shearMatrix m`. -/
noncomputable def ribetShearRep : ContRepresentation ℂ (Multiplicative ℤ) (Fin 2 → ℂ) :=
  ContRepresentation.ofMonoidHom
    { toFun g :=
        LinearMap.toContinuousLinearMap (Matrix.toLin' (shearMatrix (Multiplicative.toAdd g)))
      map_one' := by
        ext v i
        simp [Matrix.toLin'_one]
      map_mul' g h := by
        ext v i
        simp [toAdd_mul, shearMatrix_add, Matrix.toLin'_mul] }

/-- **Trivial `2`-dimensional comparison representation** of `Multiplicative ℤ` on `Fin 2 → ℂ`,
sending every `Multiplicative.ofAdd m` to `1` (`Matrix.of ![![1, 0], ![0, 1]]`). -/
noncomputable def ribetTrivRep : ContRepresentation ℂ (Multiplicative ℤ) (Fin 2 → ℂ) :=
  ContRepresentation.trivial ℂ (Multiplicative ℤ) (Fin 2 → ℂ)

/-- Underlying linear map of `ribetShearRep (Multiplicative.ofAdd m)` is
`Matrix.toLin' (Matrix.of ![![1, m], ![0, 1]])`. -/
@[scoped simp]
theorem coe_ribetShearRep_ofAdd (m : ℤ) :
    (ribetShearRep (Multiplicative.ofAdd m) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) =
      Matrix.toLin' (Matrix.of ![![1, (m : ℂ)], ![0, 1]]) := rfl

/-- Underlying linear map of `ribetTrivRep (Multiplicative.ofAdd m)` is
`Matrix.toLin' (Matrix.of ![![1, 0], ![0, 1]])`. -/
theorem coe_ribetTrivRep_ofAdd (m : ℤ) :
    (ribetTrivRep (Multiplicative.ofAdd m) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) =
      Matrix.toLin' (Matrix.of ![![1, (0 : ℂ)], ![0, 1]]) := by
  have hzero : Matrix.of ![![1, (0 : ℂ)], ![0, 1]] = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa [shearMatrix] using shearMatrix_zero
  rw [hzero, Matrix.toLin'_one]
  rfl

/-- Operator-norm continuity of `ribetShearRep` on `Multiplicative ℤ`. -/
theorem continuous_ribetShearRep : Continuous ribetShearRep := continuous_of_discreteTopology

/-- Operator-norm continuity of `ribetTrivRep` on `Multiplicative ℤ`. -/
theorem continuous_ribetTrivRep : Continuous ribetTrivRep := continuous_const

/-- `ribetShearRep` has constant character `2` at every element of `Multiplicative ℤ`. -/
theorem character_ribetShearRep_apply (g : Multiplicative ℤ) :
    ribetShearRep.character continuous_ribetShearRep g = 2 := by
  let m : ℤ := Multiplicative.toAdd g
  have hg : g = Multiplicative.ofAdd m := rfl
  rw [hg, ContRepresentation.character_apply, coe_ribetShearRep_ofAdd, Matrix.trace_toLin'_eq]
  exact trace_shearMatrix m

/-- `ribetTrivRep` has constant character `2` at every element of `Multiplicative ℤ`. -/
theorem character_ribetTrivRep_apply (g : Multiplicative ℤ) :
    ribetTrivRep.character continuous_ribetTrivRep g = 2 := by
  rw [ContRepresentation.character_apply]
  have hid : (ribetTrivRep g : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) = LinearMap.id := rfl
  rw [hid, LinearMap.trace_id, Module.finrank_fin_fun]
  norm_num

/-- **Global character equality (`ribetShearRep` vs `ribetTrivRep`).** The continuous characters of
`ribetShearRep` and `ribetTrivRep` are equal as elements of `C(Multiplicative ℤ, ℂ)`. -/
theorem ribetShearRep_character_eq_ribetTrivRep_character :
    ribetShearRep.character continuous_ribetShearRep =
      ribetTrivRep.character continuous_ribetTrivRep := by
  ext g
  rw [character_ribetShearRep_apply, character_ribetTrivRep_apply]

/-- Characteristic polynomial of `ribetShearRep g` is `(X - 1) ^ 2` for every `g`. -/
theorem charpoly_ribetShearRep (g : Multiplicative ℤ) :
    (ribetShearRep g : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).charpoly = (X - 1) ^ 2 := by
  let m : ℤ := Multiplicative.toAdd g
  have hg : g = Multiplicative.ofAdd m := rfl
  rw [hg, coe_ribetShearRep_ofAdd, Matrix.charpoly_toLin']
  exact charpoly_shearMatrix m

/-- Characteristic polynomial of `ribetTrivRep g` is `(X - 1) ^ 2` for every `g`. -/
theorem charpoly_ribetTrivRep (g : Multiplicative ℤ) :
    (ribetTrivRep g : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).charpoly = (X - 1) ^ 2 := by
  let m : ℤ := Multiplicative.toAdd g
  have hg : g = Multiplicative.ofAdd m := rfl
  rw [hg, coe_ribetTrivRep_ofAdd, Matrix.charpoly_toLin']
  simpa [shearMatrix] using charpoly_shearMatrix 0

/-- **Global characteristic-polynomial equality (`ribetShearRep` vs `ribetTrivRep`).** At every
`g : Multiplicative ℤ`, `ribetShearRep g` and `ribetTrivRep g` have the exact same characteristic
polynomial `(X - 1) ^ 2`. -/
theorem ribetShearRep_charpoly_eq_ribetTrivRep_charpoly (g : Multiplicative ℤ) :
    (ribetShearRep g : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).charpoly =
      (ribetTrivRep g : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).charpoly := by
  rw [charpoly_ribetShearRep, charpoly_ribetTrivRep]

/-- At the generator `Multiplicative.ofAdd 1`, `ribetTrivRep` acts as the identity `1`. -/
theorem ribetTrivRep_ofAdd_one_eq_one : ribetTrivRep (Multiplicative.ofAdd 1) = 1 := rfl

/-- At the generator `Multiplicative.ofAdd 1`, `ribetShearRep` is **not** the identity operator:
it sends `![0, 1]` to `![1, 1] ≠ ![0, 1]`. -/
theorem ribetShearRep_ofAdd_one_ne_one : ribetShearRep (Multiplicative.ofAdd 1) ≠ 1 := by
  intro hone
  have hvec : ribetShearRep (Multiplicative.ofAdd 1) ![0, 1] 0 =
      (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ![0, 1] 0 :=
    congr(($hone ![0, 1]) 0)
  have hlhs : ribetShearRep (Multiplicative.ofAdd 1) ![0, 1] 0 = 1 := by
    change (Matrix.toLin' (shearMatrix 1) ![0, 1]) 0 = 1
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [shearMatrix]
  rw [hlhs] at hvec
  simp at hvec

/-- **Ribet's non-isomorphism theorem (algebraic form).** Despite having identical characters `2`
and identical characteristic polynomials `(X - 1) ^ 2` on all of `Multiplicative ℤ`, `ribetShearRep`
and `ribetTrivRep` admit **no** `Multiplicative ℤ`-equivariant `ℂ`-linear isomorphism. -/
theorem isEmpty_ribetShearRep_toRepresentation_equiv_ribetTrivRep :
    IsEmpty (ribetShearRep.toRepresentation.Equiv ribetTrivRep.toRepresentation) := by
  refine ⟨fun φ ↦ ribetShearRep_ofAdd_one_ne_one ?_⟩
  ext v i
  have hinter : φ (ribetShearRep (Multiplicative.ofAdd 1) v) =
      ribetTrivRep (Multiplicative.ofAdd 1) (φ v) :=
    congr($(φ.isIntertwining' (Multiplicative.ofAdd 1)) v)
  have htriv : ribetTrivRep (Multiplicative.ofAdd 1) (φ v) = φ v := rfl
  rw [htriv] at hinter
  have hv : ribetShearRep (Multiplicative.ofAdd 1) v = v := φ.injective hinter
  exact congrFun hv i

/-- **Ribet's non-isomorphism theorem (continuous form).** There exists no continuous intertwining
equivalence between `ribetShearRep` and `ribetTrivRep`. -/
theorem isEmpty_ribetShearRep_equiv_ribetTrivRep :
    IsEmpty (ContRepresentation.Equiv ribetShearRep ribetTrivRep) := by
  refine ⟨fun φ ↦ ?_⟩
  have hne : Nonempty (ribetShearRep.toRepresentation.Equiv ribetTrivRep.toRepresentation) :=
    ContRepresentation.nonempty_equiv_iff.mp ⟨φ⟩
  exact isEmpty_iff.mp isEmpty_ribetShearRep_toRepresentation_equiv_ribetTrivRep hne.some

/-- `ribetTrivRep.toRepresentation` is semisimple over `ℂ[Multiplicative ℤ]`: every `ℂ`-linear
subspace of `Fin 2 → ℂ` is invariant under the trivial action and admits a `ℂ`-linear complement. -/
theorem isSemisimpleRepresentation_ribetTrivRep :
    ribetTrivRep.toRepresentation.IsSemisimpleRepresentation := by
  refine ⟨fun σ ↦ ?_⟩
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl σ.toSubmodule
  let τ : Subrepresentation ribetTrivRep.toRepresentation :=
    { toSubmodule := W
      apply_mem_toSubmodule := fun _ _ hv ↦ hv }
  exact ⟨τ, Subrepresentation.isCompl_toSubmodule.mp hW⟩

/-- **`ribetShearRep` is not semisimple.** Applying
`character_eqOn_dense_iff_nonempty_toRepresentation_equiv` together with
`isSemisimpleRepresentation_ribetTrivRep` and
`isEmpty_ribetShearRep_toRepresentation_equiv_ribetTrivRep` certifies that `ribetShearRep` fails
`IsSemisimpleRepresentation`. -/
theorem not_isSemisimpleRepresentation_ribetShearRep :
    ¬ ribetShearRep.toRepresentation.IsSemisimpleRepresentation := by
  intro hss
  have _ : ribetTrivRep.toRepresentation.IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_ribetTrivRep
  have heqOn : Set.EqOn
      (ribetShearRep.character continuous_ribetShearRep)
      (ribetTrivRep.character continuous_ribetTrivRep) Set.univ := by
    rw [ribetShearRep_character_eq_ribetTrivRep_character]
    exact fun _ _ ↦ rfl
  obtain ⟨φ⟩ := (character_eqOn_dense_iff_nonempty_toRepresentation_equiv
    continuous_ribetShearRep continuous_ribetTrivRep dense_univ).mp heqOn
  exact isEmpty_ribetShearRep_toRepresentation_equiv_ribetTrivRep.false φ

/-- **Sharpness of `IsSemisimpleRepresentation` in topological Brauer–Nesbitt uniqueness.** Over `ℂ`
on `Fin 2 → ℂ`, there exist two operator-norm continuous representations of `Multiplicative ℤ`
whose characters and characteristic polynomials agree at every group element, one of which is
semisimple, yet whose algebraic and continuous equivariant isomorphism types are both empty. -/
theorem exists_contRepresentation_character_eq_charpoly_eq_and_isEmpty_equiv :
    ∃ (π₁ π₂ : ContRepresentation ℂ (Multiplicative ℤ) (Fin 2 → ℂ))
      (hπ₁ : Continuous π₁) (hπ₂ : Continuous π₂),
      π₁.character hπ₁ = π₂.character hπ₂ ∧
      (∀ g : Multiplicative ℤ,
        (π₁ g : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).charpoly =
          (π₂ g : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).charpoly) ∧
      π₂.toRepresentation.IsSemisimpleRepresentation ∧
      ¬ π₁.toRepresentation.IsSemisimpleRepresentation ∧
      IsEmpty (π₁.toRepresentation.Equiv π₂.toRepresentation) ∧
      IsEmpty (ContRepresentation.Equiv π₁ π₂) :=
  ⟨ribetShearRep, ribetTrivRep, continuous_ribetShearRep, continuous_ribetTrivRep,
    ribetShearRep_character_eq_ribetTrivRep_character,
    ribetShearRep_charpoly_eq_ribetTrivRep_charpoly,
    isSemisimpleRepresentation_ribetTrivRep,
    not_isSemisimpleRepresentation_ribetShearRep,
    isEmpty_ribetShearRep_toRepresentation_equiv_ribetTrivRep,
    isEmpty_ribetShearRep_equiv_ribetTrivRep⟩

end RibetShearCounterexample

end DenseFrobeniusSatake
