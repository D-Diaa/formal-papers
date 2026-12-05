module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Octonion.Basic

import PaperLib.Algebra.Octonion.Basic
import TauCeti.Algebra.Octonion.Derivation

/-!
# Infinitesimal Triality, Polarized Moufang Triples, and Global Autotopies

The three Moufang identities of Zorn's split octonion algebra `TauCeti.Octonion R` bind left
multiplications, right multiplications, and bi-multiplications into compatible triples acting
simultaneously on the three factors of the octonion product `x * y`. At the Lie algebra level over
an arbitrary commutative ring `R`, this produces the infinitesimal triality Lie algebra
`trialityLieAlgebra R` ($\mathfrak{tri}(\mathbb{O}(R))$) of norm-skew endomorphism triples
`(D₁, D₂, D₃)` satisfying `D₃ (x * y) = D₁ x * y + x * D₂ y`, containing `derivationLieAlgebra R
(Octonion R)` diagonally and the three polarized Moufang families `(Lₐ, Rₐ, Lₐ + Rₐ)`,
`(Lₐ + Rₐ, -Lₐ, Lₐ)`, and `(-Rₐ, Lₐ + Rₐ, Rₐ)` for `a ∈ imaginary R`. At the group level,
multiplicative autotopies `(g₁, g₂, g₃) ∈ GL_R(𝕆(R))³` obeying `g₃ (x * y) = g₁ x * g₂ y` form a
subgroup `autotopySubgroup R`, populated for every unit-norm octonion `norm u = 1` by the three
global Moufang loop triples `(Lᵤ, Rᵤ, Bᵤ)`, `(Bᵤ, L_{ū}, Lᵤ)`, and `(R_{ū}, Bᵤ, Rᵤ)`.

## Main declarations

- `TauCeti.Octonion.mem_skewAdjointLieSubalgebra_polarBilin_iff`: characterization of membership in
  $\mathfrak{so}(N)$ (`skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R))`)
  by `polar N (D x) y + polar N x (D y) = 0`.
- `TauCeti.Octonion.IsTrialityTriple`, `TauCeti.Octonion.trialityLieAlgebra`: predicate and bundled
  `R`-Lie subalgebra $\mathfrak{tri}(\mathbb{O}(R)) \subseteq \mathrm{End}_R(\mathbb{O}(R))^3$ of
  infinitesimal triality triples `(D₁, D₂, D₃)`.
- `TauCeti.Octonion.isTrialityTriple_diag_iff`, `TauCeti.Octonion.derivationToTrialityLieAlgebra`,
  `TauCeti.Octonion.derivationToTrialityLieAlgebra_injective`: diagonal triples `(D, D, D)` lie in
  $\mathfrak{tri}(\mathbb{O}(R))$ iff `D ∈ Der 𝕆`, inducing an injective Lie algebra homomorphism
  `Der 𝕆 →ₗ⁅R⁆ trialityLieAlgebra R` whose range is `{t | t.fst 1 = 0 ∧ t.snd 1 = 0}`.
- `TauCeti.Octonion.IsTrialityTriple.apply_one`, `TauCeti.Octonion.IsTrialityTriple.fst_apply`,
  `TauCeti.Octonion.IsTrialityTriple.snd_apply`, `TauCeti.Octonion.conjEnd`,
  `TauCeti.Octonion.IsTrialityTriple.conjSwap`, `TauCeti.Octonion.trialityConjSwapEquiv`: unit
  evaluation laws, pairwise determination of any component from the other two, and the involutive
  conjugation-transposition Lie automorphism `(D₁, D₂, D₃) ↦ (conjEnd D₂, conjEnd D₁, conjEnd D₃)`.
- `TauCeti.Octonion.mulLeft_mem_skewAdjointLieSubalgebra`,
  `TauCeti.Octonion.mulRight_mem_skewAdjointLieSubalgebra`,
  `TauCeti.Octonion.moufangTrialityMid`, `TauCeti.Octonion.moufangTrialityLeft`,
  `TauCeti.Octonion.moufangTrialityRight`: polarized Moufang identities and the three imaginary-
  parameter families in `trialityLieAlgebra R`, with `[Nontrivial R]` non-diagonal witness
  `exists_mem_trialityLieAlgebra_not_diagonal`.
- `TauCeti.Octonion.IsAutotopy`, `TauCeti.Octonion.autotopySubgroup`,
  `TauCeti.Octonion.mulLeftLinearEquiv`, `TauCeti.Octonion.mulRightLinearEquiv`,
  `TauCeti.Octonion.bimulLinearEquiv`, `TauCeti.Octonion.moufangAutotopyMid`,
  `TauCeti.Octonion.moufangAutotopyLeft`, `TauCeti.Octonion.moufangAutotopyRight`: global
  multiplicative autotopy subgroup of `GL_R(𝕆(R))³`, unit-norm multiplication automorphisms, and
  global Moufang triality triples with `[Nontrivial R]` non-diagonal witness.
-/

public section

namespace TauCeti.Octonion

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Skew-adjointness for the polarized octonion norm form -/

section SkewAdjointNorm

variable {R : Type*} [CommRing R]

/-- Membership of `D : Module.End R (Octonion R)` in the orthogonal Lie algebra $\mathfrak{so}(N)$
(`skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R))`) is equivalent to
vanishing of `polar N (D x) y + polar N x (D y)` for all `x, y : Octonion R`. -/
theorem mem_skewAdjointLieSubalgebra_polarBilin_iff {D : Module.End R (Octonion R)} :
    D ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) ↔
      ∀ x y : Octonion R,
        QuadraticMap.polar (normQuadraticForm R) (D x) y +
          QuadraticMap.polar (normQuadraticForm R) x (D y) = 0 := by
  change D ∈ (QuadraticMap.polarBilin (normQuadraticForm R)).skewAdjointSubmodule ↔ _
  rw [LinearMap.mem_skewAdjointSubmodule]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy : QuadraticMap.polar (normQuadraticForm R) (D x) y =
        -QuadraticMap.polar (normQuadraticForm R) x (D y) := by
      simpa using h x y
    rw [hxy, neg_add_cancel]
  · change QuadraticMap.polarBilin (normQuadraticForm R) (D x) y =
      QuadraticMap.polarBilin (normQuadraticForm R) x ((-D) y)
    simpa only [QuadraticMap.polarBilin_apply_apply, LinearMap.neg_apply,
      QuadraticMap.polar_neg_right] using eq_neg_of_add_eq_zero_left (h x y)

/-- Left multiplication `LinearMap.mulLeft R a` by an imaginary octonion `a ∈ imaginary R` is
skew-adjoint for the polarized norm form: $L_a \in \mathfrak{so}(N)$. -/
theorem mulLeft_mem_skewAdjointLieSubalgebra {a : Octonion R} (ha : a ∈ imaginary R) :
    LinearMap.mulLeft R a ∈
      skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) := by
  rw [mem_skewAdjointLieSubalgebra_polarBilin_iff]
  intro x y
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, polar_normQuadraticForm_mul_left,
    mem_imaginary_iff_conj_eq_neg.mp ha, neg_mul, QuadraticMap.polar_neg_right, neg_add_cancel]

/-- Right multiplication `LinearMap.mulRight R a` by an imaginary octonion `a ∈ imaginary R` is
skew-adjoint for the polarized norm form: $R_a \in \mathfrak{so}(N)$. -/
theorem mulRight_mem_skewAdjointLieSubalgebra {a : Octonion R} (ha : a ∈ imaginary R) :
    LinearMap.mulRight R a ∈
      skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) := by
  rw [mem_skewAdjointLieSubalgebra_polarBilin_iff]
  intro x y
  rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply, polar_normQuadraticForm_mul_right,
    mem_imaginary_iff_conj_eq_neg.mp ha, mul_neg, QuadraticMap.polar_neg_right, neg_add_cancel]

end SkewAdjointNorm

/-! ### 2. Infinitesimal triality triples and the Lie algebra $\mathfrak{tri}(\mathbb{O}(R))$ -/

section InfinitesimalTriality

variable {R : Type*} [CommRing R]

/-- A triple of `R`-linear endomorphisms `(D₁, D₂, D₃)` of `Octonion R` is an *infinitesimal
triality triple* (`IsTrialityTriple D₁ D₂ D₃`) if each `Dᵢ` lies in $\mathfrak{so}(N)$ and
`D₃ (x * y) = D₁ x * y + x * D₂ y` for all `x, y : Octonion R`. -/
def IsTrialityTriple (D₁ D₂ D₃ : Module.End R (Octonion R)) : Prop :=
  D₁ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) ∧
    D₂ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) ∧
    D₃ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) ∧
    ∀ x y : Octonion R, D₃ (x * y) = D₁ x * y + x * D₂ y

/-- Definitional unfolding of `TauCeti.Octonion.IsTrialityTriple`. -/
theorem isTrialityTriple_def (D₁ D₂ D₃ : Module.End R (Octonion R)) :
    IsTrialityTriple D₁ D₂ D₃ =
      (D₁ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) ∧
        D₂ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) ∧
        D₃ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) ∧
        ∀ x y : Octonion R, D₃ (x * y) = D₁ x * y + x * D₂ y) := (rfl)

/-- Logical equivalence unfolding `IsTrialityTriple D₁ D₂ D₃`. -/
@[simp, grind =] theorem isTrialityTriple_iff {D₁ D₂ D₃ : Module.End R (Octonion R)} :
    IsTrialityTriple D₁ D₂ D₃ ↔
      D₁ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) ∧
        D₂ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) ∧
        D₃ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) ∧
        ∀ x y : Octonion R, D₃ (x * y) = D₁ x * y + x * D₂ y :=
  Iff.rfl

/-- First norm-skewness projection of an infinitesimal triality triple. -/
theorem IsTrialityTriple.fst_mem {D₁ D₂ D₃ : Module.End R (Octonion R)}
    (h : IsTrialityTriple D₁ D₂ D₃) :
    D₁ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) :=
  h.1

/-- Second norm-skewness projection of an infinitesimal triality triple. -/
theorem IsTrialityTriple.snd_mem {D₁ D₂ D₃ : Module.End R (Octonion R)}
    (h : IsTrialityTriple D₁ D₂ D₃) :
    D₂ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) :=
  h.2.1

/-- Third norm-skewness projection of an infinitesimal triality triple. -/
theorem IsTrialityTriple.trd_mem {D₁ D₂ D₃ : Module.End R (Octonion R)}
    (h : IsTrialityTriple D₁ D₂ D₃) :
    D₃ ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) :=
  h.2.2.1

/-- Twisted Leibniz product law `D₃ (x * y) = D₁ x * y + x * D₂ y` of a triality triple. -/
theorem IsTrialityTriple.map_mul {D₁ D₂ D₃ : Module.End R (Octonion R)}
    (h : IsTrialityTriple D₁ D₂ D₃) (x y : Octonion R) :
    D₃ (x * y) = D₁ x * y + x * D₂ y :=
  h.2.2.2 x y

/-- Zero endomorphisms form an infinitesimal triality triple. -/
theorem isTrialityTriple_zero :
    IsTrialityTriple (0 : Module.End R (Octonion R)) 0 0 :=
  ⟨zero_mem _, zero_mem _, zero_mem _, fun x y ↦ by simp⟩

/-- Componentwise addition preserves `IsTrialityTriple`. -/
theorem IsTrialityTriple.add {D₁ D₂ D₃ E₁ E₂ E₃ : Module.End R (Octonion R)}
    (hD : IsTrialityTriple D₁ D₂ D₃) (hE : IsTrialityTriple E₁ E₂ E₃) :
    IsTrialityTriple (D₁ + E₁) (D₂ + E₂) (D₃ + E₃) := by
  refine ⟨add_mem hD.fst_mem hE.fst_mem, add_mem hD.snd_mem hE.snd_mem,
    add_mem hD.trd_mem hE.trd_mem, fun x y ↦ ?_⟩
  simp only [LinearMap.add_apply, hD.map_mul x y, hE.map_mul x y, add_mul, mul_add]
  abel

/-- Componentwise negation preserves `IsTrialityTriple`. -/
theorem IsTrialityTriple.neg {D₁ D₂ D₃ : Module.End R (Octonion R)}
    (hD : IsTrialityTriple D₁ D₂ D₃) :
    IsTrialityTriple (-D₁) (-D₂) (-D₃) := by
  refine ⟨neg_mem hD.fst_mem, neg_mem hD.snd_mem, neg_mem hD.trd_mem, fun x y ↦ ?_⟩
  simp only [LinearMap.neg_apply, hD.map_mul x y, neg_mul, mul_neg, neg_add_rev]
  abel

/-- Componentwise scalar multiplication preserves `IsTrialityTriple`. -/
theorem IsTrialityTriple.smul (r : R) {D₁ D₂ D₃ : Module.End R (Octonion R)}
    (hD : IsTrialityTriple D₁ D₂ D₃) :
    IsTrialityTriple (r • D₁) (r • D₂) (r • D₃) := by
  refine ⟨Submodule.smul_mem _ r hD.fst_mem, Submodule.smul_mem _ r hD.snd_mem,
    Submodule.smul_mem _ r hD.trd_mem, fun x y ↦ ?_⟩
  simp only [LinearMap.smul_apply, hD.map_mul x y, smul_add, smul_mul_assoc, mul_smul_comm]

/-- Componentwise commutator Lie bracket preserves `IsTrialityTriple`. -/
theorem IsTrialityTriple.lie {D₁ D₂ D₃ E₁ E₂ E₃ : Module.End R (Octonion R)}
    (hD : IsTrialityTriple D₁ D₂ D₃) (hE : IsTrialityTriple E₁ E₂ E₃) :
    IsTrialityTriple ⁅D₁, E₁⁆ ⁅D₂, E₂⁆ ⁅D₃, E₃⁆ := by
  refine ⟨(skewAdjointLieSubalgebra _).lie_mem hD.fst_mem hE.fst_mem,
    (skewAdjointLieSubalgebra _).lie_mem hD.snd_mem hE.snd_mem,
    (skewAdjointLieSubalgebra _).lie_mem hD.trd_mem hE.trd_mem, fun x y ↦ ?_⟩
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    hE.map_mul x y, hD.map_mul x y, map_add,
    hD.map_mul (E₁ x) y, hD.map_mul x (E₂ y),
    hE.map_mul (D₁ x) y, hE.map_mul x (D₂ y), sub_mul, mul_sub]
  abel

variable (R) in
/-- **The infinitesimal triality Lie algebra** $\mathfrak{tri}(\mathbb{O}(R))$ of Zorn's split
octonions over a commutative ring `R`, realized as the `R`-Lie subalgebra of
`Module.End R (Octonion R) × Module.End R (Octonion R) × Module.End R (Octonion R)` consisting of
all triples `(D₁, D₂, D₃)` satisfying `IsTrialityTriple D₁ D₂ D₃`. -/
def trialityLieAlgebra :
    LieSubalgebra R (Module.End R (Octonion R) × Module.End R (Octonion R) ×
      Module.End R (Octonion R)) where
  carrier := {t | IsTrialityTriple t.1 t.2.1 t.2.2}
  add_mem' ha hb := ha.add hb
  zero_mem' := isTrialityTriple_zero
  smul_mem' r _ ha := ha.smul r
  lie_mem' {a b} ha hb := by
    change IsTrialityTriple ⁅a, b⁆.1 ⁅a, b⁆.2.1 ⁅a, b⁆.2.2
    simpa only [Ring.lie_def, Prod.fst_sub, Prod.fst_mul, Prod.snd_sub, Prod.snd_mul] using
      ha.lie hb

variable (R) in
/-- Carrier characterization of `trialityLieAlgebra R`. -/
theorem trialityLieAlgebra_def :
    (trialityLieAlgebra R : Set
      (Module.End R (Octonion R) × Module.End R (Octonion R) × Module.End R (Octonion R))) =
      {t | IsTrialityTriple t.1 t.2.1 t.2.2} := (rfl)

/-- Membership in `trialityLieAlgebra R` unfolds to `IsTrialityTriple t.1 t.2.1 t.2.2`. -/
@[simp, grind =] theorem mem_trialityLieAlgebra_iff
    {t : Module.End R (Octonion R) × Module.End R (Octonion R) × Module.End R (Octonion R)} :
    t ∈ trialityLieAlgebra R ↔ IsTrialityTriple t.1 t.2.1 t.2.2 :=
  Iff.rfl

/-- Componentwise extensionality for elements of `trialityLieAlgebra R`. -/
@[ext]
theorem trialityLieAlgebra.ext {t₁ t₂ : trialityLieAlgebra R}
    (h₁ : t₁.1.1 = t₂.1.1) (h₂ : t₁.1.2.1 = t₂.1.2.1) (h₃ : t₁.1.2.2 = t₂.1.2.2) :
    t₁ = t₂ :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))

/-- Every `t : trialityLieAlgebra R` satisfies `IsTrialityTriple t.1.1 t.1.2.1 t.1.2.2`. -/
theorem trialityLieAlgebra.isTrialityTriple (t : trialityLieAlgebra R) :
    IsTrialityTriple t.1.1 t.1.2.1 t.1.2.2 :=
  t.2

/-! #### Diagonal derivations, unit evaluation, and component uniqueness -/

/-- **Diagonal triality characterization**: for any `D : Module.End R (Octonion R)`, the diagonal
triple `(D, D, D)` is an infinitesimal triality triple if and only if `D` is an `R`-derivation of
`Octonion R`. -/
@[grind =] theorem isTrialityTriple_diag_iff {D : Module.End R (Octonion R)} :
    IsTrialityTriple D D D ↔ D ∈ derivationLieAlgebra R (Octonion R) := by
  refine ⟨fun h ↦ mem_derivationLieAlgebra.mpr h.map_mul, fun hD ↦ ?_⟩
  have hskew := derivationLieAlgebra_le_skewAdjointLieSubalgebra R hD
  exact ⟨hskew, hskew, hskew, mem_derivationLieAlgebra.mp hD⟩

variable (R) in
/-- **Diagonal embedding of `Der 𝕆` into $\mathfrak{tri}(\mathbb{O}(R))$**: the `R`-Lie algebra
homomorphism sending a derivation `D` to `(D, D, D)`. -/
def derivationToTrialityLieAlgebra :
    derivationLieAlgebra R (Octonion R) →ₗ⁅R⁆ trialityLieAlgebra R where
  toFun D := ⟨((D : Module.End R (Octonion R)),
      (D : Module.End R (Octonion R)),
      (D : Module.End R (Octonion R))),
    isTrialityTriple_diag_iff.mpr D.2⟩
  map_add' D E := trialityLieAlgebra.ext rfl rfl rfl
  map_smul' r D := trialityLieAlgebra.ext rfl rfl rfl
  map_lie' {D E} := by
    refine trialityLieAlgebra.ext ?_ ?_ ?_ <;>
      simp [LieSubalgebra.coe_bracket, Ring.lie_def]

/-- Definitional formula for `derivationToTrialityLieAlgebra R D`. -/
theorem derivationToTrialityLieAlgebra_def (D : derivationLieAlgebra R (Octonion R)) :
    (derivationToTrialityLieAlgebra R D :
      Module.End R (Octonion R) × Module.End R (Octonion R) × Module.End R (Octonion R)) =
      ((D : Module.End R (Octonion R)),
        (D : Module.End R (Octonion R)),
        (D : Module.End R (Octonion R))) := (rfl)

/-- First component of `derivationToTrialityLieAlgebra R D`. -/
@[simp, grind =]
theorem derivationToTrialityLieAlgebra_fst (D : derivationLieAlgebra R (Octonion R)) :
    (derivationToTrialityLieAlgebra R D).1.1 = (D : Module.End R (Octonion R)) := (rfl)

/-- Second component of `derivationToTrialityLieAlgebra R D`. -/
@[simp, grind =]
theorem derivationToTrialityLieAlgebra_snd (D : derivationLieAlgebra R (Octonion R)) :
    (derivationToTrialityLieAlgebra R D).1.2.1 = (D : Module.End R (Octonion R)) := (rfl)

/-- Third component of `derivationToTrialityLieAlgebra R D`. -/
@[simp, grind =]
theorem derivationToTrialityLieAlgebra_trd (D : derivationLieAlgebra R (Octonion R)) :
    (derivationToTrialityLieAlgebra R D).1.2.2 = (D : Module.End R (Octonion R)) := (rfl)

/-- The diagonal Lie algebra homomorphism `derivationToTrialityLieAlgebra R` is injective. -/
theorem derivationToTrialityLieAlgebra_injective :
    Function.Injective (derivationToTrialityLieAlgebra R) := by
  intro D E h
  exact Subtype.ext (congrArg (fun t : trialityLieAlgebra R ↦ t.1.1) h)

/-- Over any nontrivial commutative ring `R`, `trialityLieAlgebra R` is nontrivial. -/
instance instNontrivialTrialityLieAlgebra [Nontrivial R] :
    Nontrivial (trialityLieAlgebra R) :=
  (derivationToTrialityLieAlgebra_injective (R := R)).nontrivial

/-- **Evaluation at the identity**: for any infinitesimal triality triple `(D₁, D₂, D₃)`,
`D₃ 1 = D₁ 1 + D₂ 1`. -/
theorem IsTrialityTriple.apply_one {D₁ D₂ D₃ : Module.End R (Octonion R)}
    (h : IsTrialityTriple D₁ D₂ D₃) :
    D₃ 1 = D₁ 1 + D₂ 1 := by
  simpa only [mul_one, one_mul] using h.map_mul 1 1

/-- **Recovery of `D₁` from `D₃` and `D₂ 1`**: `D₁ x = D₃ x - x * D₂ 1`. -/
theorem IsTrialityTriple.fst_apply {D₁ D₂ D₃ : Module.End R (Octonion R)}
    (h : IsTrialityTriple D₁ D₂ D₃) (x : Octonion R) :
    D₁ x = D₃ x - x * D₂ 1 := by
  have hx := h.map_mul x 1
  rw [mul_one, mul_one] at hx
  exact eq_sub_of_add_eq hx.symm

/-- **Recovery of `D₂` from `D₃` and `D₁ 1`**: `D₂ y = D₃ y - D₁ 1 * y`. -/
theorem IsTrialityTriple.snd_apply {D₁ D₂ D₃ : Module.End R (Octonion R)}
    (h : IsTrialityTriple D₁ D₂ D₃) (y : Octonion R) :
    D₂ y = D₃ y - D₁ 1 * y := by
  have hy := h.map_mul 1 y
  rw [one_mul, one_mul] at hy
  exact eq_sub_of_add_eq' hy.symm

/-- Any two triality triples sharing `(D₁, D₂)` have equal third component `D₃`. -/
theorem IsTrialityTriple.eq_of_fst_eq_of_snd_eq {D₁ D₂ D₃ E₃ : Module.End R (Octonion R)}
    (hD : IsTrialityTriple D₁ D₂ D₃) (hE : IsTrialityTriple D₁ D₂ E₃) :
    D₃ = E₃ := by
  ext x : 1
  calc
    D₃ x = D₃ (x * 1) := by rw [mul_one]
    _ = D₁ x * 1 + x * D₂ 1 := hD.map_mul x 1
    _ = E₃ (x * 1) := (hE.map_mul x 1).symm
    _ = E₃ x := by rw [mul_one]

/-- Any two triality triples sharing `(D₁, D₃)` have equal second component `D₂`. -/
theorem IsTrialityTriple.eq_of_fst_eq_of_trd_eq {D₁ D₂ E₂ D₃ : Module.End R (Octonion R)}
    (hD : IsTrialityTriple D₁ D₂ D₃) (hE : IsTrialityTriple D₁ E₂ D₃) :
    D₂ = E₂ := by
  ext y : 1; rw [hD.snd_apply y, hE.snd_apply y]

/-- Any two triality triples sharing `(D₂, D₃)` have equal first component `D₁`. -/
theorem IsTrialityTriple.eq_of_snd_eq_of_trd_eq {D₁ E₁ D₂ D₃ : Module.End R (Octonion R)}
    (hD : IsTrialityTriple D₁ D₂ D₃) (hE : IsTrialityTriple E₁ D₂ D₃) :
    D₁ = E₁ := by
  ext x : 1; rw [hD.fst_apply x, hE.fst_apply x]

/-- **Derivation criterion via vanishing at `1`**: if `(D₁, D₂, D₃)` is an infinitesimal triality
triple with `D₁ 1 = 0` and `D₂ 1 = 0`, then `D₁ = D₃`, `D₂ = D₃`, and `D₃ ∈ Der 𝕆`. -/
theorem IsTrialityTriple.eq_of_apply_one_eq_zero {D₁ D₂ D₃ : Module.End R (Octonion R)}
    (h : IsTrialityTriple D₁ D₂ D₃) (h₁ : D₁ 1 = 0) (h₂ : D₂ 1 = 0) :
    D₁ = D₃ ∧ D₂ = D₃ ∧ D₃ ∈ derivationLieAlgebra R (Octonion R) := by
  have hd₁ : D₁ = D₃ := by
    ext x : 1; rw [h.fst_apply x, h₂, mul_zero, sub_zero]
  have hd₂ : D₂ = D₃ := by
    ext y : 1; rw [h.snd_apply y, h₁, zero_mul, sub_zero]
  subst hd₁ hd₂
  exact ⟨rfl, rfl, isTrialityTriple_diag_iff.mp h⟩

/-- An element `t : trialityLieAlgebra R` lies in the range of `derivationToTrialityLieAlgebra R`
if and only if `t.1.1 1 = 0` and `t.1.2.1 1 = 0`. -/
theorem mem_range_derivationToTrialityLieAlgebra_iff {t : trialityLieAlgebra R} :
    t ∈ Set.range (derivationToTrialityLieAlgebra R) ↔ t.1.1 1 = 0 ∧ t.1.2.1 1 = 0 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro ⟨D, rfl⟩
    exact ⟨derivationLieAlgebra.apply_one_eq_zero D, derivationLieAlgebra.apply_one_eq_zero D⟩
  · obtain ⟨hd₁, hd₂, hder⟩ := t.2.eq_of_apply_one_eq_zero h₁ h₂
    exact ⟨⟨t.1.2.2, hder⟩, trialityLieAlgebra.ext hd₁.symm hd₂.symm rfl⟩

/-! #### Conjugation transposition symmetry on $\mathfrak{tri}(\mathbb{O}(R))$ -/

/-- Conjugation twist $\widetilde{D}(x) = \overline{D(\bar{x})}$ of an `R`-linear endomorphism `D`
of `Octonion R`. -/
def conjEnd (D : Module.End R (Octonion R)) : Module.End R (Octonion R) :=
  conj.comp (D.comp conj)

/-- Definitional formula for `TauCeti.Octonion.conjEnd`. -/
theorem conjEnd_def (D : Module.End R (Octonion R)) :
    conjEnd D = conj.comp (D.comp conj) := (rfl)

/-- Pointwise evaluation `conjEnd D x = conj (D (conj x))`. -/
@[simp, grind =] theorem conjEnd_apply (D : Module.End R (Octonion R)) (x : Octonion R) :
    conjEnd D x = conj (D (conj x)) := (rfl)

/-- `conjEnd` is an involution on `Module.End R (Octonion R)`. -/
@[simp, grind =] theorem conjEnd_conjEnd (D : Module.End R (Octonion R)) :
    conjEnd (conjEnd D) = D := by
  ext x : 1; simp

/-- `conjEnd` preserves `0`. -/
@[simp, grind =] theorem conjEnd_zero : conjEnd (0 : Module.End R (Octonion R)) = 0 := by
  ext x : 1; simp

/-- `conjEnd` distributes over addition. -/
@[simp, grind =] theorem conjEnd_add (D E : Module.End R (Octonion R)) :
    conjEnd (D + E) = conjEnd D + conjEnd E := by
  ext x : 1; simp

/-- `conjEnd` commutes with scalar multiplication. -/
@[simp, grind =] theorem conjEnd_smul (r : R) (D : Module.End R (Octonion R)) :
    conjEnd (r • D) = r • conjEnd D := by
  ext x : 1; simp

/-- `conjEnd` preserves composition (multiplication) in `Module.End R (Octonion R)`. -/
@[simp, grind =] theorem conjEnd_mul (D E : Module.End R (Octonion R)) :
    conjEnd (D * E) = conjEnd D * conjEnd E := by
  ext x : 1; simp [_root_.mul_apply_eq_comp]

/-- `conjEnd` preserves the commutator Lie bracket on `Module.End R (Octonion R)`. -/
theorem conjEnd_lie (D E : Module.End R (Octonion R)) :
    conjEnd ⁅D, E⁆ = ⁅conjEnd D, conjEnd E⁆ := by
  ext x : 1; simp [Ring.lie_def, _root_.mul_apply_eq_comp]

/-- `conjEnd` preserves $\mathfrak{so}(N)$: if `D` is skew-adjoint for the polarized norm form, so
is `conjEnd D`. -/
theorem conjEnd_mem_skewAdjointLieSubalgebra {D : Module.End R (Octonion R)}
    (hD : D ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R))) :
    conjEnd D ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin (normQuadraticForm R)) := by
  rw [mem_skewAdjointLieSubalgebra_polarBilin_iff] at hD ⊢
  intro x y
  rw [conjEnd_apply, conjEnd_apply, ← polar_normQuadraticForm_conj (conj (D (conj x))) y,
    ← polar_normQuadraticForm_conj x (conj (D (conj y))), conj_conj, conj_conj]
  exact hD (conj x) (conj y)

/-- **Conjugation transposition symmetry**: if `(D₁, D₂, D₃)` is an infinitesimal triality triple,
then `(conjEnd D₂, conjEnd D₁, conjEnd D₃)` is also an infinitesimal triality triple. -/
theorem IsTrialityTriple.conjSwap {D₁ D₂ D₃ : Module.End R (Octonion R)}
    (h : IsTrialityTriple D₁ D₂ D₃) :
    IsTrialityTriple (conjEnd D₂) (conjEnd D₁) (conjEnd D₃) := by
  refine ⟨conjEnd_mem_skewAdjointLieSubalgebra h.snd_mem,
    conjEnd_mem_skewAdjointLieSubalgebra h.fst_mem,
    conjEnd_mem_skewAdjointLieSubalgebra h.trd_mem, fun x y ↦ ?_⟩
  rw [conjEnd_apply, conj_mul, h.map_mul (conj y) (conj x), map_add, conj_mul, conj_mul,
    conj_conj, conj_conj, add_comm, conjEnd_apply, conjEnd_apply]

variable (R) in
/-- **Involutive conjugation-swap Lie algebra automorphism** of `trialityLieAlgebra R` sending
`(D₁, D₂, D₃) ↦ (conjEnd D₂, conjEnd D₁, conjEnd D₃)`. -/
def trialityConjSwapEquiv : trialityLieAlgebra R ≃ₗ⁅R⁆ trialityLieAlgebra R where
  toFun t := ⟨(conjEnd t.1.2.1, conjEnd t.1.1, conjEnd t.1.2.2), t.2.conjSwap⟩
  invFun t := ⟨(conjEnd t.1.2.1, conjEnd t.1.1, conjEnd t.1.2.2), t.2.conjSwap⟩
  left_inv t := trialityLieAlgebra.ext
    (conjEnd_conjEnd t.1.1) (conjEnd_conjEnd t.1.2.1) (conjEnd_conjEnd t.1.2.2)
  right_inv t := trialityLieAlgebra.ext
    (conjEnd_conjEnd t.1.1) (conjEnd_conjEnd t.1.2.1) (conjEnd_conjEnd t.1.2.2)
  map_add' t₁ t₂ := trialityLieAlgebra.ext
    (conjEnd_add t₁.1.2.1 t₂.1.2.1) (conjEnd_add t₁.1.1 t₂.1.1) (conjEnd_add t₁.1.2.2 t₂.1.2.2)
  map_smul' r t := trialityLieAlgebra.ext
    (conjEnd_smul r t.1.2.1) (conjEnd_smul r t.1.1) (conjEnd_smul r t.1.2.2)
  map_lie' {t₁ t₂} := trialityLieAlgebra.ext
    (conjEnd_lie t₁.1.2.1 t₂.1.2.1) (conjEnd_lie t₁.1.1 t₂.1.1) (conjEnd_lie t₁.1.2.2 t₂.1.2.2)

/-- Underlying triple of `trialityConjSwapEquiv R t`. -/
@[simp, grind =] theorem coe_trialityConjSwapEquiv (t : trialityLieAlgebra R) :
    (trialityConjSwapEquiv R t :
      Module.End R (Octonion R) × Module.End R (Octonion R) × Module.End R (Octonion R)) =
      (conjEnd t.1.2.1, conjEnd t.1.1, conjEnd t.1.2.2) := (rfl)

/-- `trialityConjSwapEquiv R` is its own inverse. -/
@[simp, grind =] theorem trialityConjSwapEquiv_symm :
    (trialityConjSwapEquiv R).symm = trialityConjSwapEquiv R := (rfl)

/-- Applying `trialityConjSwapEquiv R` twice is the identity. -/
@[simp, grind =] theorem trialityConjSwapEquiv_apply_apply (t : trialityLieAlgebra R) :
    trialityConjSwapEquiv R (trialityConjSwapEquiv R t) = t :=
  (trialityConjSwapEquiv R).left_inv t

/-! ### 3. Polarized Moufang identities and Moufang triality families -/

/-- **Middle polarized Moufang identity**: in `Octonion R`,
`a * (x * y) + (x * y) * a = (a * x) * y + x * (y * a)` for all `a, x, y`. -/
theorem mulLeft_add_mulRight_mul (a x y : Octonion R) :
    a * (x * y) + x * y * a = a * x * y + x * (y * a) := by
  have h : associator x y a - associator a x y = 0 := by
    rw [associator_cycle_left a x y, sub_self]
  have hsub : a * (x * y) + x * y * a - (a * x * y + x * (y * a)) =
      associator x y a - associator a x y := by
    simp only [associator_apply]
    abel
  exact sub_eq_zero.mp (hsub.trans h)

/-- **Left polarized Moufang identity**: in `Octonion R`,
`a * (x * y) = (a * x + x * a) * y - x * (a * y)` for all `a, x, y`. -/
theorem mulLeft_mul_eq_add_sub (a x y : Octonion R) :
    a * (x * y) = (a * x + x * a) * y - x * (a * y) := by
  have h : associator a x y + associator x a y = 0 := by
    rw [associator_swap_left a x y, add_neg_cancel]
  have hsub : (a * x + x * a) * y - x * (a * y) - a * (x * y) =
      associator a x y + associator x a y := by
    simp only [associator_apply, add_mul]
    abel
  exact (sub_eq_zero.mp (hsub.trans h)).symm

/-- **Right polarized Moufang identity**: in `Octonion R`,
`(x * y) * a = -(x * a) * y + x * (a * y + y * a)` for all `a, x, y`. -/
theorem mulRight_mul_eq_neg_add (a x y : Octonion R) :
    x * y * a = -(x * a) * y + x * (a * y + y * a) := by
  have h : associator x y a + associator x a y = 0 := by
    rw [associator_swap_right x y a, add_neg_cancel]
  have hsub : x * y * a - (-(x * a) * y + x * (a * y + y * a)) =
      associator x y a + associator x a y := by
    simp only [associator_apply, neg_mul, mul_add]
    abel
  exact sub_eq_zero.mp (hsub.trans h)

/-- For every imaginary octonion `a ∈ imaginary R`, `(Lₐ, Rₐ, Lₐ + Rₐ)` is an infinitesimal
triality triple. -/
theorem isTrialityTriple_mulLeft_mulRight {a : Octonion R} (ha : a ∈ imaginary R) :
    IsTrialityTriple (LinearMap.mulLeft R a) (LinearMap.mulRight R a)
      (LinearMap.mulLeft R a + LinearMap.mulRight R a) := by
  have hL := mulLeft_mem_skewAdjointLieSubalgebra ha
  have hR := mulRight_mem_skewAdjointLieSubalgebra ha
  refine ⟨hL, hR, add_mem hL hR, fun x y ↦ ?_⟩
  simpa only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using
    mulLeft_add_mulRight_mul a x y

/-- For every imaginary octonion `a ∈ imaginary R`, `(Lₐ + Rₐ, -Lₐ, Lₐ)` is an infinitesimal
triality triple. -/
theorem isTrialityTriple_add_neg_mulLeft {a : Octonion R} (ha : a ∈ imaginary R) :
    IsTrialityTriple (LinearMap.mulLeft R a + LinearMap.mulRight R a)
      (-LinearMap.mulLeft R a) (LinearMap.mulLeft R a) := by
  have hL := mulLeft_mem_skewAdjointLieSubalgebra ha
  have hR := mulRight_mem_skewAdjointLieSubalgebra ha
  refine ⟨add_mem hL hR, neg_mem hL, hL, fun x y ↦ ?_⟩
  simpa only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, mul_neg, ← sub_eq_add_neg] using mulLeft_mul_eq_add_sub a x y

/-- For every imaginary octonion `a ∈ imaginary R`, `(-Rₐ, Lₐ + Rₐ, Rₐ)` is an infinitesimal
triality triple. -/
theorem isTrialityTriple_neg_mulRight_add {a : Octonion R} (ha : a ∈ imaginary R) :
    IsTrialityTriple (-LinearMap.mulRight R a)
      (LinearMap.mulLeft R a + LinearMap.mulRight R a) (LinearMap.mulRight R a) := by
  have hL := mulLeft_mem_skewAdjointLieSubalgebra ha
  have hR := mulRight_mem_skewAdjointLieSubalgebra ha
  refine ⟨neg_mem hR, add_mem hL hR, hR, fun x y ↦ ?_⟩
  simpa only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] using mulRight_mul_eq_neg_add a x y

/-- **Middle polarized Moufang triality element** `(Lₐ, Rₐ, Lₐ + Rₐ)` in `trialityLieAlgebra R`
attached to `a ∈ imaginary R`. -/
def moufangTrialityMid (a : Octonion R) (ha : a ∈ imaginary R) : trialityLieAlgebra R :=
  ⟨(LinearMap.mulLeft R a, LinearMap.mulRight R a,
    LinearMap.mulLeft R a + LinearMap.mulRight R a), isTrialityTriple_mulLeft_mulRight ha⟩

/-- Underlying endomorphism triple of `moufangTrialityMid a ha`. -/
theorem moufangTrialityMid_def (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityMid a ha :
      Module.End R (Octonion R) × Module.End R (Octonion R) × Module.End R (Octonion R)) =
      (LinearMap.mulLeft R a, LinearMap.mulRight R a,
        LinearMap.mulLeft R a + LinearMap.mulRight R a) := (rfl)

/-- First slot of `moufangTrialityMid a ha` is `LinearMap.mulLeft R a`. -/
@[simp, grind =] theorem moufangTrialityMid_fst (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityMid a ha).1.1 = LinearMap.mulLeft R a := (rfl)

/-- Second slot of `moufangTrialityMid a ha` is `LinearMap.mulRight R a`. -/
@[simp, grind =] theorem moufangTrialityMid_snd (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityMid a ha).1.2.1 = LinearMap.mulRight R a := (rfl)

/-- Third slot of `moufangTrialityMid a ha` is `LinearMap.mulLeft R a + LinearMap.mulRight R a`. -/
@[simp, grind =] theorem moufangTrialityMid_trd (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityMid a ha).1.2.2 = LinearMap.mulLeft R a + LinearMap.mulRight R a := (rfl)

/-- **Left polarized Moufang triality element** `(Lₐ + Rₐ, -Lₐ, Lₐ)` in `trialityLieAlgebra R`
attached to `a ∈ imaginary R`. -/
def moufangTrialityLeft (a : Octonion R) (ha : a ∈ imaginary R) : trialityLieAlgebra R :=
  ⟨(LinearMap.mulLeft R a + LinearMap.mulRight R a, -LinearMap.mulLeft R a,
    LinearMap.mulLeft R a), isTrialityTriple_add_neg_mulLeft ha⟩

/-- Underlying endomorphism triple of `moufangTrialityLeft a ha`. -/
theorem moufangTrialityLeft_def (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityLeft a ha :
      Module.End R (Octonion R) × Module.End R (Octonion R) × Module.End R (Octonion R)) =
      (LinearMap.mulLeft R a + LinearMap.mulRight R a, -LinearMap.mulLeft R a,
        LinearMap.mulLeft R a) := (rfl)

/-- First slot of `moufangTrialityLeft a ha`. -/
@[simp, grind =] theorem moufangTrialityLeft_fst (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityLeft a ha).1.1 = LinearMap.mulLeft R a + LinearMap.mulRight R a := (rfl)

/-- Second slot of `moufangTrialityLeft a ha`. -/
@[simp, grind =] theorem moufangTrialityLeft_snd (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityLeft a ha).1.2.1 = -LinearMap.mulLeft R a := (rfl)

/-- Third slot of `moufangTrialityLeft a ha`. -/
@[simp, grind =] theorem moufangTrialityLeft_trd (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityLeft a ha).1.2.2 = LinearMap.mulLeft R a := (rfl)

/-- **Right polarized Moufang triality element** `(-Rₐ, Lₐ + Rₐ, Rₐ)` in `trialityLieAlgebra R`
attached to `a ∈ imaginary R`. -/
def moufangTrialityRight (a : Octonion R) (ha : a ∈ imaginary R) : trialityLieAlgebra R :=
  ⟨(-LinearMap.mulRight R a, LinearMap.mulLeft R a + LinearMap.mulRight R a,
    LinearMap.mulRight R a), isTrialityTriple_neg_mulRight_add ha⟩

/-- Underlying endomorphism triple of `moufangTrialityRight a ha`. -/
theorem moufangTrialityRight_def (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityRight a ha :
      Module.End R (Octonion R) × Module.End R (Octonion R) × Module.End R (Octonion R)) =
      (-LinearMap.mulRight R a, LinearMap.mulLeft R a + LinearMap.mulRight R a,
        LinearMap.mulRight R a) := (rfl)

/-- First slot of `moufangTrialityRight a ha`. -/
@[simp, grind =] theorem moufangTrialityRight_fst (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityRight a ha).1.1 = -LinearMap.mulRight R a := (rfl)

/-- Second slot of `moufangTrialityRight a ha`. -/
@[simp, grind =] theorem moufangTrialityRight_snd (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityRight a ha).1.2.1 = LinearMap.mulLeft R a + LinearMap.mulRight R a := (rfl)

/-- Third slot of `moufangTrialityRight a ha`. -/
@[simp, grind =] theorem moufangTrialityRight_trd (a : Octonion R) (ha : a ∈ imaginary R) :
    (moufangTrialityRight a ha).1.2.2 = LinearMap.mulRight R a := (rfl)

/-- **Non-diagonal triality witness**: over every nontrivial commutative ring `R`,
`moufangTrialityMid (upperVec R ![1, 0, 0])` is an element of `trialityLieAlgebra R` whose first
and second components are distinct (so $\mathfrak{tri}(\mathbb{O}(R))$ strictly contains the
diagonal derivation image). -/
theorem exists_mem_trialityLieAlgebra_not_diagonal [Nontrivial R] :
    ∃ t : trialityLieAlgebra R, t.1.1 ≠ t.1.2.1 ∧
      t ∉ Set.range (derivationToTrialityLieAlgebra R) := by
  let a : Octonion R := upperVec R ![1, 0, 0]
  have ha : a ∈ imaginary R := upperVec_mem_imaginary ![1, 0, 0]
  refine ⟨moufangTrialityMid a ha, fun h ↦ ?_, ?_⟩
  · have he := LinearMap.congr_fun h (diagIdempotentTwo R)
    simp only [moufangTrialityMid_fst, moufangTrialityMid_snd, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, a, upperVec_mul_diagIdempotentTwo,
      diagIdempotentTwo_mul_upperVec, upperVec_eq_zero] at he
    have h0 : (1 : R) = 0 := by simpa using congrFun he 0
    exact one_ne_zero h0
  · rw [mem_range_derivationToTrialityLieAlgebra_iff]
    rintro ⟨h1, -⟩
    simp only [moufangTrialityMid_fst, LinearMap.mulLeft_apply, mul_one, a,
      upperVec_eq_zero] at h1
    have h0 : (1 : R) = 0 := by simpa using congrFun h1 0
    exact one_ne_zero h0

/-- Negative non-tautology witness for `IsTrialityTriple` over any nontrivial commutative ring `R`:
the identity triple `(id, id, id)` is not an infinitesimal triality triple. -/
theorem exists_not_isTrialityTriple [Nontrivial R] :
    ∃ D₁ D₂ D₃ : Module.End R (Octonion R), ¬ IsTrialityTriple D₁ D₂ D₃ := by
  refine ⟨LinearMap.id, LinearMap.id, LinearMap.id, fun h ↦ ?_⟩
  have hone := h.apply_one
  simp only [LinearMap.id_apply] at hone
  have ha : (1 : R) + 0 = 1 + 1 := by simpa using congrArg Octonion.a hone
  exact one_ne_zero (add_left_cancel ha).symm

end InfinitesimalTriality

/-! ### 4. Global multiplicative autotopies and Moufang loop triality -/

section GlobalAutotopy

variable {R : Type*} [CommRing R]

/-- A triple `(g₁, g₂, g₃)` of `R`-linear automorphisms of `Octonion R` is a *multiplicative
autotopy* (`IsAutotopy g₁ g₂ g₃`) if `g₃ (x * y) = g₁ x * g₂ y` for all `x, y : Octonion R`. -/
def IsAutotopy (g₁ g₂ g₃ : Octonion R ≃ₗ[R] Octonion R) : Prop :=
  ∀ x y : Octonion R, g₃ (x * y) = g₁ x * g₂ y

/-- Definitional unfolding of `TauCeti.Octonion.IsAutotopy`. -/
theorem isAutotopy_def (g₁ g₂ g₃ : Octonion R ≃ₗ[R] Octonion R) :
    IsAutotopy g₁ g₂ g₃ = ∀ x y : Octonion R, g₃ (x * y) = g₁ x * g₂ y := (rfl)

/-- Logical equivalence unfolding `IsAutotopy g₁ g₂ g₃`. -/
@[simp, grind =] theorem isAutotopy_iff {g₁ g₂ g₃ : Octonion R ≃ₗ[R] Octonion R} :
    IsAutotopy g₁ g₂ g₃ ↔ ∀ x y : Octonion R, g₃ (x * y) = g₁ x * g₂ y :=
  Iff.rfl

/-- The identity triple `(1, 1, 1)` is a multiplicative autotopy. -/
theorem isAutotopy_one :
    IsAutotopy (1 : Octonion R ≃ₗ[R] Octonion R) 1 1 :=
  fun _ _ ↦ rfl

/-- Componentwise composition preserves `IsAutotopy`. -/
theorem IsAutotopy.mul {g₁ g₂ g₃ h₁ h₂ h₃ : Octonion R ≃ₗ[R] Octonion R}
    (hg : IsAutotopy g₁ g₂ g₃) (hh : IsAutotopy h₁ h₂ h₃) :
    IsAutotopy (g₁ * h₁) (g₂ * h₂) (g₃ * h₃) := by
  intro x y
  simp only [_root_.mul_apply_eq_comp, hh x y, hg (h₁ x) (h₂ y)]

/-- Componentwise inversion preserves `IsAutotopy`. -/
theorem IsAutotopy.inv {g₁ g₂ g₃ : Octonion R ≃ₗ[R] Octonion R}
    (hg : IsAutotopy g₁ g₂ g₃) :
    IsAutotopy g₁⁻¹ g₂⁻¹ g₃⁻¹ := by
  intro x y
  apply g₃.injective
  have hxy := hg (g₁.symm x) (g₂.symm y)
  rw [g₁.apply_symm_apply, g₂.apply_symm_apply] at hxy
  exact (g₃.apply_symm_apply (x * y)).trans hxy.symm

variable (R) in
/-- **The multiplicative autotopy group** $\mathrm{Autotopy}_R(\mathbb{O}(R))$, realized as a
`Subgroup` of `(Octonion R ≃ₗ[R] Octonion R) × (Octonion R ≃ₗ[R] Octonion R) ×
(Octonion R ≃ₗ[R] Octonion R)` under componentwise composition. -/
def autotopySubgroup :
    Subgroup ((Octonion R ≃ₗ[R] Octonion R) × (Octonion R ≃ₗ[R] Octonion R) ×
      (Octonion R ≃ₗ[R] Octonion R)) where
  carrier := {g | IsAutotopy g.1 g.2.1 g.2.2}
  mul_mem' hg hh := hg.mul hh
  one_mem' := isAutotopy_one
  inv_mem' hg := hg.inv

variable (R) in
/-- Carrier characterization of `autotopySubgroup R`. -/
theorem autotopySubgroup_def :
    (autotopySubgroup R : Set
      ((Octonion R ≃ₗ[R] Octonion R) ×
        (Octonion R ≃ₗ[R] Octonion R) ×
        (Octonion R ≃ₗ[R] Octonion R))) =
      {g | IsAutotopy g.1 g.2.1 g.2.2} := (rfl)

/-- Membership in `autotopySubgroup R` unfolds to `IsAutotopy g.1 g.2.1 g.2.2`. -/
@[simp, grind =] theorem mem_autotopySubgroup_iff
    {g : (Octonion R ≃ₗ[R] Octonion R) ×
      (Octonion R ≃ₗ[R] Octonion R) ×
      (Octonion R ≃ₗ[R] Octonion R)} :
    g ∈ autotopySubgroup R ↔ IsAutotopy g.1 g.2.1 g.2.2 :=
  Iff.rfl

/-- Componentwise extensionality for elements of `autotopySubgroup R`. -/
@[ext]
theorem autotopySubgroup.ext {g h : autotopySubgroup R}
    (h₁ : g.1.1 = h.1.1) (h₂ : g.1.2.1 = h.1.2.1) (h₃ : g.1.2.2 = h.1.2.2) :
    g = h :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))

/-! #### Unit-norm multiplication automorphisms and global Moufang autotopies -/

/-- Left multiplication `x ↦ u * x` by a unit-norm octonion `u` (`norm u = 1`) as an `R`-linear
automorphism of `Octonion R` with explicit inverse `x ↦ conj u * x`. -/
def mulLeftLinearEquiv (u : Octonion R) (hu : norm u = 1) : Octonion R ≃ₗ[R] Octonion R where
  __ := LinearMap.mulLeft R u
  invFun x := conj u * x
  left_inv x := by simp [hu]
  right_inv x := by simp [hu]

/-- Evaluation of `mulLeftLinearEquiv u hu` at `x` is `u * x`. -/
@[simp, grind =]
theorem mulLeftLinearEquiv_apply (u : Octonion R) (hu : norm u = 1) (x : Octonion R) :
    mulLeftLinearEquiv u hu x = u * x := (rfl)

/-- Evaluation of `(mulLeftLinearEquiv u hu).symm` at `x` is `conj u * x`. -/
@[simp, grind =]
theorem mulLeftLinearEquiv_symm_apply (u : Octonion R) (hu : norm u = 1) (x : Octonion R) :
    (mulLeftLinearEquiv u hu).symm x = conj u * x := (rfl)

/-- Group inverse of `mulLeftLinearEquiv u hu` equals `mulLeftLinearEquiv (conj u)`. -/
@[simp, grind =] theorem mulLeftLinearEquiv_inv (u : Octonion R) (hu : norm u = 1) :
    (mulLeftLinearEquiv u hu)⁻¹ =
      mulLeftLinearEquiv (conj u) ((norm_conj u).trans hu) := by
  ext x : 1; rfl

/-- `mulLeftLinearEquiv u hu` preserves the quadratic norm `norm`. -/
@[grind =] theorem norm_mulLeftLinearEquiv (u : Octonion R) (hu : norm u = 1) (x : Octonion R) :
    norm (mulLeftLinearEquiv u hu x) = norm x := by
  rw [mulLeftLinearEquiv_apply, norm_mul, hu, one_mul]

/-- Right multiplication `x ↦ x * u` by a unit-norm octonion `u` (`norm u = 1`) as an `R`-linear
automorphism of `Octonion R` with explicit inverse `x ↦ x * conj u`. -/
def mulRightLinearEquiv (u : Octonion R) (hu : norm u = 1) : Octonion R ≃ₗ[R] Octonion R where
  __ := LinearMap.mulRight R u
  invFun x := x * conj u
  left_inv x := by simp [hu]
  right_inv x := by simp [hu]

/-- Evaluation of `mulRightLinearEquiv u hu` at `x` is `x * u`. -/
@[simp, grind =]
theorem mulRightLinearEquiv_apply (u : Octonion R) (hu : norm u = 1) (x : Octonion R) :
    mulRightLinearEquiv u hu x = x * u := (rfl)

/-- Evaluation of `(mulRightLinearEquiv u hu).symm` at `x` is `x * conj u`. -/
@[simp, grind =]
theorem mulRightLinearEquiv_symm_apply (u : Octonion R) (hu : norm u = 1) (x : Octonion R) :
    (mulRightLinearEquiv u hu).symm x = x * conj u := (rfl)

/-- Group inverse of `mulRightLinearEquiv u hu` equals `mulRightLinearEquiv (conj u)`. -/
@[simp, grind =] theorem mulRightLinearEquiv_inv (u : Octonion R) (hu : norm u = 1) :
    (mulRightLinearEquiv u hu)⁻¹ =
      mulRightLinearEquiv (conj u) ((norm_conj u).trans hu) := by
  ext x : 1; rfl

/-- `mulRightLinearEquiv u hu` preserves the quadratic norm `norm`. -/
@[grind =] theorem norm_mulRightLinearEquiv (u : Octonion R) (hu : norm u = 1) (x : Octonion R) :
    norm (mulRightLinearEquiv u hu x) = norm x := by
  rw [mulRightLinearEquiv_apply, norm_mul, hu, mul_one]

/-- Two-sided bi-multiplication `B_u(x) = u * x * u` by a unit-norm octonion `u` (`norm u = 1`) as
an `R`-linear automorphism of `Octonion R` with explicit inverse `x ↦ conj u * x * conj u`. -/
def bimulLinearEquiv (u : Octonion R) (hu : norm u = 1) : Octonion R ≃ₗ[R] Octonion R :=
  mulRightLinearEquiv u hu * mulLeftLinearEquiv u hu

/-- Definitional factorization `bimulLinearEquiv u hu = mulRightLinearEquiv u hu *
mulLeftLinearEquiv u hu`. -/
theorem bimulLinearEquiv_def (u : Octonion R) (hu : norm u = 1) :
    bimulLinearEquiv u hu = mulRightLinearEquiv u hu * mulLeftLinearEquiv u hu := (rfl)

/-- By flexibility `(u * x) * u = u * (x * u)`, `mulLeftLinearEquiv u hu` and
`mulRightLinearEquiv u hu` commute in `Octonion R ≃ₗ[R] Octonion R`. -/
theorem mulLeftLinearEquiv_mul_mulRightLinearEquiv (u : Octonion R) (hu : norm u = 1) :
    mulLeftLinearEquiv u hu * mulRightLinearEquiv u hu = bimulLinearEquiv u hu := by
  ext x : 1; exact (flexible u x).symm

/-- Evaluation of `bimulLinearEquiv u hu` at `x` is `(u * x) * u`. -/
@[simp, grind =]
theorem bimulLinearEquiv_apply (u : Octonion R) (hu : norm u = 1) (x : Octonion R) :
    bimulLinearEquiv u hu x = u * x * u := (rfl)

/-- Evaluation of `(bimulLinearEquiv u hu).symm` at `x` is `(conj u * x) * conj u`. -/
@[simp, grind =]
theorem bimulLinearEquiv_symm_apply (u : Octonion R) (hu : norm u = 1) (x : Octonion R) :
    (bimulLinearEquiv u hu).symm x = conj u * x * conj u := by
  change ((mulRightLinearEquiv u hu * mulLeftLinearEquiv u hu)⁻¹) x = _
  rw [mul_inv_rev, _root_.mul_apply_eq_comp, mulLeftLinearEquiv_inv, mulRightLinearEquiv_inv,
    mulRightLinearEquiv_apply, mulLeftLinearEquiv_apply, ← flexible (conj u) x]

/-- Group inverse of `bimulLinearEquiv u hu` equals `bimulLinearEquiv (conj u)`. -/
@[simp, grind =] theorem bimulLinearEquiv_inv (u : Octonion R) (hu : norm u = 1) :
    (bimulLinearEquiv u hu)⁻¹ = bimulLinearEquiv (conj u) ((norm_conj u).trans hu) := by
  ext x : 1; exact bimulLinearEquiv_symm_apply u hu x

/-- `bimulLinearEquiv u hu` preserves the quadratic norm `norm`. -/
@[grind =] theorem norm_bimulLinearEquiv (u : Octonion R) (hu : norm u = 1) (x : Octonion R) :
    norm (bimulLinearEquiv u hu x) = norm x := by
  rw [bimulLinearEquiv_apply, norm_mul, norm_mul, hu, one_mul, mul_one]

/-- **Middle global Moufang autotopy**: for `norm u = 1`, `(Lᵤ, Rᵤ, Bᵤ)` is a multiplicative
autotopy of `Octonion R`. -/
theorem isAutotopy_mulLeft_mulRight_bimul (u : Octonion R) (hu : norm u = 1) :
    IsAutotopy (mulLeftLinearEquiv u hu) (mulRightLinearEquiv u hu) (bimulLinearEquiv u hu) :=
  fun x y ↦ (moufang_middle x y u).symm

/-- **Left global Moufang autotopy**: for `norm u = 1`, `(Bᵤ, L_{ū}, Lᵤ)` is a multiplicative
autotopy of `Octonion R`. -/
theorem isAutotopy_bimul_mulLeftConj_mulLeft (u : Octonion R) (hu : norm u = 1) :
    IsAutotopy (bimulLinearEquiv u hu)
      (mulLeftLinearEquiv (conj u) ((norm_conj u).trans hu))
      (mulLeftLinearEquiv u hu) := by
  intro x y
  simp only [mulLeftLinearEquiv_apply, bimulLinearEquiv_apply]
  rw [moufang_left x (conj u * y) u, mul_conj_mul, hu, one_smul]

/-- **Right global Moufang autotopy**: for `norm u = 1`, `(R_{ū}, Bᵤ, Rᵤ)` is a multiplicative
autotopy of `Octonion R`. -/
theorem isAutotopy_mulRightConj_bimul_mulRight (u : Octonion R) (hu : norm u = 1) :
    IsAutotopy (mulRightLinearEquiv (conj u) ((norm_conj u).trans hu))
      (bimulLinearEquiv u hu)
      (mulRightLinearEquiv u hu) := by
  intro x y
  simp only [mulRightLinearEquiv_apply, bimulLinearEquiv_apply]
  rw [moufang_right (x * conj u) y u, mul_conj_mul_right, hu, one_smul]

/-- **Middle Moufang autotopy element** $\tau_{\mathrm{mid}}(u) = (L_u, R_u, B_u)$ in
`autotopySubgroup R` for `norm u = 1`. -/
def moufangAutotopyMid (u : Octonion R) (hu : norm u = 1) : autotopySubgroup R :=
  ⟨(mulLeftLinearEquiv u hu, mulRightLinearEquiv u hu, bimulLinearEquiv u hu),
    isAutotopy_mulLeft_mulRight_bimul u hu⟩

/-- Underlying triple of `moufangAutotopyMid u hu`. -/
theorem moufangAutotopyMid_def (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyMid u hu :
      (Octonion R ≃ₗ[R] Octonion R) × (Octonion R ≃ₗ[R] Octonion R) ×
        (Octonion R ≃ₗ[R] Octonion R)) =
      (mulLeftLinearEquiv u hu, mulRightLinearEquiv u hu, bimulLinearEquiv u hu) := (rfl)

/-- First slot of `moufangAutotopyMid u hu`. -/
@[simp, grind =] theorem moufangAutotopyMid_fst (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyMid u hu).1.1 = mulLeftLinearEquiv u hu := (rfl)

/-- Second slot of `moufangAutotopyMid u hu`. -/
@[simp, grind =] theorem moufangAutotopyMid_snd (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyMid u hu).1.2.1 = mulRightLinearEquiv u hu := (rfl)

/-- Third slot of `moufangAutotopyMid u hu`. -/
@[simp, grind =] theorem moufangAutotopyMid_trd (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyMid u hu).1.2.2 = bimulLinearEquiv u hu := (rfl)

/-- **Left Moufang autotopy element** $\tau_{\mathrm{left}}(u) = (B_u, L_{\bar{u}}, L_u)$ in
`autotopySubgroup R` for `norm u = 1`. -/
def moufangAutotopyLeft (u : Octonion R) (hu : norm u = 1) : autotopySubgroup R :=
  ⟨(bimulLinearEquiv u hu,
    mulLeftLinearEquiv (conj u) ((norm_conj u).trans hu),
    mulLeftLinearEquiv u hu), isAutotopy_bimul_mulLeftConj_mulLeft u hu⟩

/-- Underlying triple of `moufangAutotopyLeft u hu`. -/
theorem moufangAutotopyLeft_def (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyLeft u hu :
      (Octonion R ≃ₗ[R] Octonion R) × (Octonion R ≃ₗ[R] Octonion R) ×
        (Octonion R ≃ₗ[R] Octonion R)) =
      (bimulLinearEquiv u hu,
        mulLeftLinearEquiv (conj u) ((norm_conj u).trans hu),
        mulLeftLinearEquiv u hu) := (rfl)

/-- First slot of `moufangAutotopyLeft u hu`. -/
@[simp, grind =] theorem moufangAutotopyLeft_fst (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyLeft u hu).1.1 = bimulLinearEquiv u hu := (rfl)

/-- Second slot of `moufangAutotopyLeft u hu`. -/
@[simp, grind =] theorem moufangAutotopyLeft_snd (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyLeft u hu).1.2.1 =
      mulLeftLinearEquiv (conj u) ((norm_conj u).trans hu) := (rfl)

/-- Third slot of `moufangAutotopyLeft u hu`. -/
@[simp, grind =] theorem moufangAutotopyLeft_trd (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyLeft u hu).1.2.2 = mulLeftLinearEquiv u hu := (rfl)

/-- **Right Moufang autotopy element** $\tau_{\mathrm{right}}(u) = (R_{\bar{u}}, B_u, R_u)$ in
`autotopySubgroup R` for `norm u = 1`. -/
def moufangAutotopyRight (u : Octonion R) (hu : norm u = 1) : autotopySubgroup R :=
  ⟨(mulRightLinearEquiv (conj u) ((norm_conj u).trans hu),
    bimulLinearEquiv u hu,
    mulRightLinearEquiv u hu), isAutotopy_mulRightConj_bimul_mulRight u hu⟩

/-- Underlying triple of `moufangAutotopyRight u hu`. -/
theorem moufangAutotopyRight_def (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyRight u hu :
      (Octonion R ≃ₗ[R] Octonion R) × (Octonion R ≃ₗ[R] Octonion R) ×
        (Octonion R ≃ₗ[R] Octonion R)) =
      (mulRightLinearEquiv (conj u) ((norm_conj u).trans hu),
        bimulLinearEquiv u hu,
        mulRightLinearEquiv u hu) := (rfl)

/-- First slot of `moufangAutotopyRight u hu`. -/
@[simp, grind =] theorem moufangAutotopyRight_fst (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyRight u hu).1.1 =
      mulRightLinearEquiv (conj u) ((norm_conj u).trans hu) := (rfl)

/-- Second slot of `moufangAutotopyRight u hu`. -/
@[simp, grind =] theorem moufangAutotopyRight_snd (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyRight u hu).1.2.1 = bimulLinearEquiv u hu := (rfl)

/-- Third slot of `moufangAutotopyRight u hu`. -/
@[simp, grind =] theorem moufangAutotopyRight_trd (u : Octonion R) (hu : norm u = 1) :
    (moufangAutotopyRight u hu).1.2.2 = mulRightLinearEquiv u hu := (rfl)

/-- **Non-diagonal global autotopy witness**: over every nontrivial commutative ring `R`, the
unipotent octonion `u = 1 + upperVec R ![1, 0, 0]` has `norm u = 1` and induces a Moufang autotopy
`moufangAutotopyMid u hu` with `g₁ ≠ g₂` (hence `autotopySubgroup R` is nontrivial and strictly
larger than diagonal automorphisms). -/
theorem exists_mem_autotopySubgroup_not_diagonal [Nontrivial R] :
    ∃ g : autotopySubgroup R, g.1.1 ≠ g.1.2.1 := by
  let u : Octonion R := 1 + upperVec R ![1, 0, 0]
  have hu : norm u = 1 := by
    simp [u, norm_def]
  refine ⟨moufangAutotopyMid u hu, fun h ↦ ?_⟩
  have he := LinearEquiv.congr_fun h (diagIdempotentTwo R)
  simp only [moufangAutotopyMid_fst, moufangAutotopyMid_snd, mulLeftLinearEquiv_apply,
    mulRightLinearEquiv_apply, u, add_mul, mul_add, one_mul, mul_one,
    upperVec_mul_diagIdempotentTwo, diagIdempotentTwo_mul_upperVec, add_zero,
    add_eq_left, upperVec_eq_zero] at he
  have h0 : (1 : R) = 0 := by simpa using congrFun he 0
  exact one_ne_zero h0

/-- Over any nontrivial commutative ring `R`, `autotopySubgroup R` is nontrivial. -/
instance instNontrivialAutotopySubgroup [Nontrivial R] :
    Nontrivial (autotopySubgroup R) := by
  obtain ⟨g, hg⟩ := exists_mem_autotopySubgroup_not_diagonal (R := R)
  exact ⟨⟨g, 1, fun h ↦ hg (by rw [h]; rfl)⟩⟩

/-- Negative non-tautology witness for `IsAutotopy` over any nontrivial commutative ring `R`:
`(mulLeftLinearEquiv u hu, 1, 1)` for `u = 1 + upperVec R ![1, 0, 0]` is not a multiplicative
autotopy. -/
theorem exists_not_isAutotopy [Nontrivial R] :
    ∃ g₁ g₂ g₃ : Octonion R ≃ₗ[R] Octonion R, ¬ IsAutotopy g₁ g₂ g₃ := by
  let u : Octonion R := 1 + upperVec R ![1, 0, 0]
  have hu : norm u = 1 := by simp [u, norm_def]
  refine ⟨mulLeftLinearEquiv u hu, 1, 1, fun h ↦ ?_⟩
  have h1 : (1 : Octonion R) * 1 = mulLeftLinearEquiv u hu 1 * 1 := h 1 1
  simp only [mulLeftLinearEquiv_apply, mul_one, u] at h1
  have hv : (0 : Fin 3 → R) = ![1, 0, 0] := by simpa using congrArg Octonion.v h1
  have h0 : (0 : R) = 1 := by simpa using congrFun hv 0
  exact one_ne_zero h0.symm

end GlobalAutotopy

end TauCeti.Octonion

end
