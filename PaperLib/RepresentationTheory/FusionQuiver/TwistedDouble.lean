module

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.CrossedCocycle
public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Defs
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

import Mathlib.Tactic.Group

/-!
# Dijkgraaf--Pasquier--Roche Twisted Quantum Double Representations

For a field `k`, a finite group `G`, and a normalized 3-cocycle `ω : NormalizedThreeCocycle G k`
governing the associator of `PointedGradedVec k G ω` (`Vec_G^ω`), this module develops the
transgressed 2-cochain `θ_g(x, y)`, the comultiplication 2-cochain `γ_x(a, b)`, and the braided
$k$-linear monoidal category `TwistedDoubleRep k G ω` of finite-dimensional representations of the
Dijkgraaf--Pasquier--Roche twisted quantum double $D^\omega(G)$ under standard Lean axioms.

## Main declarations

* `CategoryTheory.MonoidalCategory.NormalizedThreeCocycle.transgressedTwoCochain`,
  `transgressedTwoCochain_twisted_cocycle`, `centralizerTwoCochain`,
  `isNormalizedTwoCocycle_centralizerTwoCocycle`, `isFactorSet_centralizerTwoCocycle`,
  `comulTwoCochain`: the transgressed 2-cochain $\theta_g(x, y)$, the twisted conjugation
  2-cocycle law, the centralizer cocycle $\theta_g|_{C_G(g)^2} \in Z^2(C_G(g), k^\times)$,
  and the comultiplication 2-cochain $\gamma_x(a, b)$.
* `CategoryTheory.MonoidalCategory.TwistedDoubleRep`: finite-dimensional representations of
  $D^\omega(G)$ with `Category`, `Preadditive`, `Linear k`, `FiniteDimensional` morphism spaces,
  `MonoidalCategory`, `MonoidalPreadditive`, `MonoidalLinear k`, and `BraidedCategory` matching
  the Drinfeld center braiding of `PointedGradedVec k G ω`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory
open scoped TensorProduct BigOperators

universe u v

namespace CategoryTheory.MonoidalCategory

/-! ### Transgressed 2-Cochain, Comultiplication 2-Cochain, and Centralizer 2-Cocycle Law -/

namespace NormalizedThreeCocycle

section Transgression

variable {G : Type v} [Group G] {k : Type u} [CommMonoid k]

private lemma commGroup_frac_eq {M : Type*} [CommGroup M] {a b c d : M}
    (h : a * d = c * b) : a * b⁻¹ = c * d⁻¹ :=
  mul_inv_eq_iff_eq_mul.mpr <| by
    rw [mul_assoc, mul_comm d⁻¹, ← mul_assoc, ← h, mul_assoc, mul_inv_cancel, mul_one]

/-- The transgressed 2-cochain $\theta_g(x, y) \in k^\times$ associated to a normalized 3-cocycle
$\omega$, matching the associator convention of `PointedGradedVec k G ω`:
$$\theta_g(x, y) = \omega(x, x^{-1} g x, y)\,\omega(g, x, y)^{-1}\,
  \omega(x, y, (xy)^{-1} g (xy))^{-1}.$$ -/
def transgressedTwoCochain (ω : NormalizedThreeCocycle G k) (g x y : G) : kˣ :=
  ω.ω x (x⁻¹ * g * x) y * (ω.ω g x y)⁻¹ * (ω.ω x y ((x * y)⁻¹ * g * (x * y)))⁻¹

/-- Definitional expansion of `transgressedTwoCochain`. -/
theorem transgressedTwoCochain_def (ω : NormalizedThreeCocycle G k) (g x y : G) :
    ω.transgressedTwoCochain g x y =
      ω.ω x (x⁻¹ * g * x) y * (ω.ω g x y)⁻¹ * (ω.ω x y ((x * y)⁻¹ * g * (x * y)))⁻¹ := rfl

@[simp, grind =] theorem transgressedTwoCochain_one_left (ω : NormalizedThreeCocycle G k)
    (g y : G) : ω.transgressedTwoCochain g 1 y = 1 := by simp [transgressedTwoCochain]

@[simp, grind =] theorem transgressedTwoCochain_one_right (ω : NormalizedThreeCocycle G k)
    (g x : G) : ω.transgressedTwoCochain g x 1 = 1 := by simp [transgressedTwoCochain]

@[simp, grind =] theorem transgressedTwoCochain_one_grade (ω : NormalizedThreeCocycle G k)
    (x y : G) : ω.transgressedTwoCochain 1 x y = 1 := by simp [transgressedTwoCochain]

@[simp, grind =] theorem transgressedTwoCochain_trivial (g x y : G) :
    (trivial G k).transgressedTwoCochain g x y = 1 := by simp [transgressedTwoCochain]

/-- Twisted conjugation 2-cocycle law for `transgressedTwoCochain`:
$\theta_g(x, y)\,\theta_g(x y, z) = \theta_g(x, y z)\,\theta_{x^{-1} g x}(y, z)$. -/
theorem transgressedTwoCochain_twisted_cocycle (ω : NormalizedThreeCocycle G k) (g x y z : G) :
    ω.transgressedTwoCochain g x y * ω.transgressedTwoCochain g (x * y) z =
      ω.transgressedTwoCochain g x (y * z) * ω.transgressedTwoCochain (x⁻¹ * g * x) y z := by
  set g₁ : G := x⁻¹ * g * x; set g₂ : G := (x * y)⁻¹ * g * (x * y)
  set g₃ : G := (x * y * z)⁻¹ * g * (x * y * z)
  have h1 : x * g₁ = g * x := by simp [g₁, mul_assoc]
  have h2 : y⁻¹ * g₁ * y = g₂ := by simp [g₁, g₂]; group
  have h3 : g₁ * y = y * g₂ := by simp [g₁, g₂]; group
  have h4 : (y * z)⁻¹ * g₁ * (y * z) = g₃ := by simp [g₁, g₃]; group
  have h5 : (x * (y * z))⁻¹ * g * (x * (y * z)) = g₃ := by simp [g₃]; group
  have h6 : g₂ * z = z * g₃ := by simp [g₂, g₃]; group
  have hp1 := ω.pentagon g x y z; have hp2 := ω.pentagon x y g₂ z
  have hp3 := ω.pentagon x g₁ y z; have hp4 := ω.pentagon x y z g₃
  rw [h1, h3] at hp3; rw [h6] at hp2
  simp only [transgressedTwoCochain_def]
  change (ω.ω x g₁ y * (ω.ω g x y)⁻¹ * (ω.ω x y g₂)⁻¹) *
      (ω.ω (x * y) g₂ z * (ω.ω g (x * y) z)⁻¹ * (ω.ω (x * y) z g₃)⁻¹) =
    (ω.ω x g₁ (y * z) * (ω.ω g x (y * z))⁻¹ * (ω.ω x (y * z) ((x * (y * z))⁻¹ * g *
        (x * (y * z))))⁻¹) *
      (ω.ω y (y⁻¹ * g₁ * y) z * (ω.ω g₁ y z)⁻¹ * (ω.ω y z ((y * z)⁻¹ * g₁ * (y * z)))⁻¹)
  rw [h2, h4, h5]
  rw [show (ω.ω x g₁ y * (ω.ω g x y)⁻¹ * (ω.ω x y g₂)⁻¹) *
      (ω.ω (x * y) g₂ z * (ω.ω g (x * y) z)⁻¹ * (ω.ω (x * y) z g₃)⁻¹) =
      (ω.ω x g₁ y * ω.ω (x * y) g₂ z) *
        (ω.ω g x y * ω.ω x y g₂ * ω.ω g (x * y) z * ω.ω (x * y) z g₃)⁻¹ by
        simp only [mul_inv]; ac_rfl,
    show (ω.ω x g₁ (y * z) * (ω.ω g x (y * z))⁻¹ * (ω.ω x (y * z) g₃)⁻¹) *
      (ω.ω y g₂ z * (ω.ω g₁ y z)⁻¹ * (ω.ω y z g₃)⁻¹) =
      (ω.ω x g₁ (y * z) * ω.ω y g₂ z) *
        (ω.ω g x (y * z) * ω.ω x (y * z) g₃ * ω.ω g₁ y z * ω.ω y z g₃)⁻¹ by
        simp only [mul_inv]; ac_rfl]
  refine commGroup_frac_eq (mul_left_cancel
    (a := ω.ω x (y * g₂) z * ω.ω x y z * ω.ω (g * x) y z * ω.ω x y (z * g₃)) ?_)
  calc _ = (ω.ω x g₁ y * ω.ω x (y * g₂) z * ω.ω g₁ y z) *
          (ω.ω x y z * ω.ω x (y * z) g₃ * ω.ω y z g₃) *
          (ω.ω (g * x) y z * ω.ω g x (y * z)) *
          (ω.ω (x * y) g₂ z * ω.ω x y (z * g₃)) := by ac_rfl
    _ = (ω.ω (g * x) y z * ω.ω x g₁ (y * z)) *
          (ω.ω (x * y) z g₃ * ω.ω x y (z * g₃)) *
          (ω.ω g x y * ω.ω g (x * y) z * ω.ω x y z) *
          (ω.ω x y g₂ * ω.ω x (y * g₂) z * ω.ω y g₂ z) := by rw [hp3, hp4, ← hp1, ← hp2]
    _ = _ := by ac_rfl

/-- Conjugated `transgressedTwoCochain_twisted_cocycle` at `g = x * y * z * h * (x * y * z)⁻¹`. -/
theorem transgressedTwoCochain_twisted_cocycle_conj (ω : NormalizedThreeCocycle G k)
    (x y z h : G) :
    ω.transgressedTwoCochain (x * y * z * h * (x * y * z)⁻¹) x y *
        ω.transgressedTwoCochain (x * y * z * h * (x * y * z)⁻¹) (x * y) z =
      ω.transgressedTwoCochain (x * y * z * h * (x * y * z)⁻¹) x (y * z) *
        ω.transgressedTwoCochain (y * z * h * (y * z)⁻¹) y z := by
  have hlaw := ω.transgressedTwoCochain_twisted_cocycle (x * y * z * h * (x * y * z)⁻¹) x y z
  have hconj : x⁻¹ * (x * y * z * h * (x * y * z)⁻¹) * x = y * z * h * (y * z)⁻¹ := by group
  rwa [hconj] at hlaw

/-- Inverse-pair symmetry: $\theta_{x g x^{-1}}(x, x^{-1}) = \theta_g(x^{-1}, x)$. -/
theorem transgressedTwoCochain_inv_right_eq_inv_left (ω : NormalizedThreeCocycle G k) (g x : G) :
    ω.transgressedTwoCochain (x * g * x⁻¹) x x⁻¹ = ω.transgressedTwoCochain g x⁻¹ x := by
  have hlaw := ω.transgressedTwoCochain_twisted_cocycle (x * g * x⁻¹) x x⁻¹ x
  have hconj : x⁻¹ * (x * g * x⁻¹) * x = g := by group
  simpa [hconj] using hlaw

/-- Restriction of the transgressed 2-cochain $\theta_g$ to the centralizer $C_G(g)$. -/
def centralizerTwoCochain (ω : NormalizedThreeCocycle G k) (g : G)
    (x y : Subgroup.centralizer ({g} : Set G)) : kˣ :=
  ω.transgressedTwoCochain g x.1 y.1

@[simp, grind =]
theorem centralizerTwoCochain_apply (ω : NormalizedThreeCocycle G k) (g : G)
    (x y : Subgroup.centralizer ({g} : Set G)) :
    ω.centralizerTwoCochain g x y = ω.transgressedTwoCochain g x.1 y.1 := rfl

/-- Restricting $\theta_g$ to the centralizer $C_G(g)$ defines a normalized multiplicative
2-cocycle (`PaperLib.groupCohomology.IsNormalizedTwoCocycle`). -/
theorem isNormalizedTwoCocycle_centralizerTwoCochain (ω : NormalizedThreeCocycle G k) (g : G) :
    PaperLib.groupCohomology.IsNormalizedTwoCocycle (ω.centralizerTwoCochain g) where
  one_left x := by simp [centralizerTwoCochain]
  one_right x := by simp [centralizerTwoCochain]
  mul_cocycle x y z := by
    have hcomm : g * x.1 = x.1 * g := x.2 g (Set.mem_singleton g)
    have hconj : x.1⁻¹ * g * x.1 = g := by rw [mul_assoc, hcomm, inv_mul_cancel_left]
    have hlaw := ω.transgressedTwoCochain_twisted_cocycle g x.1 y.1 z.1
    rw [hconj, mul_comm (ω.transgressedTwoCochain g x.1 (y.1 * z.1))] at hlaw
    exact hlaw

/-- Restricting $\theta_g$ to $C_G(g)$ lies in
`PaperLib.groupCohomology.normalizedTwoCocycleSubgroup`. -/
theorem centralizerTwoCochain_mem_normalizedTwoCocycleSubgroup (ω : NormalizedThreeCocycle G k)
    (g : G) :
    ω.centralizerTwoCochain g ∈
      PaperLib.groupCohomology.normalizedTwoCocycleSubgroup
        (Subgroup.centralizer ({g} : Set G)) kˣ :=
  ω.isNormalizedTwoCocycle_centralizerTwoCochain g

/-- Restricting $\theta_g$ to $C_G(g)$ is a normalized factor set (`TauCeti.IsFactorSet`). -/
theorem isFactorSet_centralizerTwoCochain {k : Type u} [CommSemiring k]
    (ω : NormalizedThreeCocycle G k) (g : G) :
    TauCeti.IsFactorSet (ω.centralizerTwoCochain g) :=
  (PaperLib.groupCohomology.isNormalizedTwoCocycle_iff_isFactorSet _).mp
    (ω.isNormalizedTwoCocycle_centralizerTwoCochain g)

/-- The comultiplication 2-cochain $\gamma_x(a, b) \in k^\times$ governing the twisted tensor
product action of $D^\omega(G)$:
$$\gamma_x(a, b) = \omega(x a x^{-1}, x, b)\,\omega(x, a, b)^{-1}\,
  \omega(x a x^{-1}, x b x^{-1}, x)^{-1}.$$ -/
def comulTwoCochain (ω : NormalizedThreeCocycle G k) (x a b : G) : kˣ :=
  ω.ω (x * a * x⁻¹) x b * (ω.ω x a b)⁻¹ * (ω.ω (x * a * x⁻¹) (x * b * x⁻¹) x)⁻¹

/-- Definitional expansion of `comulTwoCochain`. -/
theorem comulTwoCochain_def (ω : NormalizedThreeCocycle G k) (x a b : G) :
    ω.comulTwoCochain x a b =
      ω.ω (x * a * x⁻¹) x b * (ω.ω x a b)⁻¹ * (ω.ω (x * a * x⁻¹) (x * b * x⁻¹) x)⁻¹ := rfl

@[simp, grind =] theorem comulTwoCochain_one_left (ω : NormalizedThreeCocycle G k) (a b : G) :
    ω.comulTwoCochain 1 a b = 1 := by simp [comulTwoCochain]

@[simp, grind =] theorem comulTwoCochain_one_mid (ω : NormalizedThreeCocycle G k) (x b : G) :
    ω.comulTwoCochain x 1 b = 1 := by simp [comulTwoCochain]

@[simp, grind =] theorem comulTwoCochain_one_right (ω : NormalizedThreeCocycle G k) (x a : G) :
    ω.comulTwoCochain x a 1 = 1 := by simp [comulTwoCochain]

@[simp, grind =] theorem comulTwoCochain_trivial (x a b : G) :
    (trivial G k).comulTwoCochain x a b = 1 := by simp [comulTwoCochain]

/-- Quasi-coassociativity identity relating `comulTwoCochain` and the associator `ω`. -/
theorem comulTwoCochain_quasi_coassoc (ω : NormalizedThreeCocycle G k) (x a b c : G) :
    ω.comulTwoCochain x a b * ω.comulTwoCochain x (a * b) c *
        ω.ω (x * a * x⁻¹) (x * b * x⁻¹) (x * c * x⁻¹) =
      ω.ω a b c * ω.comulTwoCochain x b c * ω.comulTwoCochain x a (b * c) := by
  set a' : G := x * a * x⁻¹; set b' : G := x * b * x⁻¹; set c' : G := x * c * x⁻¹
  have hab : x * (a * b) * x⁻¹ = a' * b' := by simp [a', b', mul_assoc]
  have hbc : x * (b * c) * x⁻¹ = b' * c' := by simp [b', c', mul_assoc]
  have hp1 := ω.pentagon a' b' c' x; have hp2 := ω.pentagon a' b' x c
  have hp3 := ω.pentagon a' x b c; have hp4 := ω.pentagon x a b c
  rw [show c' * x = x * c by simp [c']] at hp1
  rw [show b' * x = x * b by simp [b']] at hp2
  rw [show a' * x = x * a by simp [a']] at hp3
  simp only [comulTwoCochain_def]
  change (ω.ω a' x b * (ω.ω x a b)⁻¹ * (ω.ω a' b' x)⁻¹) *
      (ω.ω (x * (a * b) * x⁻¹) x c * (ω.ω x (a * b) c)⁻¹ *
        (ω.ω (x * (a * b) * x⁻¹) c' x)⁻¹) * ω.ω a' b' c' =
    ω.ω a b c * (ω.ω b' x c * (ω.ω x b c)⁻¹ * (ω.ω b' c' x)⁻¹) *
      (ω.ω a' x (b * c) * (ω.ω x a (b * c))⁻¹ * (ω.ω a' (x * (b * c) * x⁻¹) x)⁻¹)
  rw [hab, hbc]
  rw [show (ω.ω a' x b * (ω.ω x a b)⁻¹ * (ω.ω a' b' x)⁻¹) *
      (ω.ω (a' * b') x c * (ω.ω x (a * b) c)⁻¹ * (ω.ω (a' * b') c' x)⁻¹) * ω.ω a' b' c' =
      (ω.ω a' x b * ω.ω (a' * b') x c * ω.ω a' b' c') *
        (ω.ω x a b * ω.ω a' b' x * ω.ω x (a * b) c * ω.ω (a' * b') c' x)⁻¹ by
        simp only [mul_inv]; ac_rfl,
    show ω.ω a b c * (ω.ω b' x c * (ω.ω x b c)⁻¹ * (ω.ω b' c' x)⁻¹) *
      (ω.ω a' x (b * c) * (ω.ω x a (b * c))⁻¹ * (ω.ω a' (b' * c') x)⁻¹) =
      (ω.ω a b c * ω.ω b' x c * ω.ω a' x (b * c)) *
        (ω.ω x b c * ω.ω b' c' x * ω.ω x a (b * c) * ω.ω a' (b' * c') x)⁻¹ by
        simp only [mul_inv]; ac_rfl]
  refine commGroup_frac_eq (mul_left_cancel
    (a := ω.ω a' b' (x * c) * ω.ω a' (x * b) c * ω.ω (x * a) b c) ?_)
  calc _ = (ω.ω a' b' c' * ω.ω a' (b' * c') x * ω.ω b' c' x) *
          (ω.ω (a' * b') x c * ω.ω a' b' (x * c)) *
          (ω.ω a' x b * ω.ω a' (x * b) c * ω.ω x b c) *
          (ω.ω (x * a) b c * ω.ω x a (b * c)) := by ac_rfl
    _ = (ω.ω (a' * b') c' x * ω.ω a' b' (x * c)) *
          (ω.ω a' b' x * ω.ω a' (x * b) c * ω.ω b' x c) *
          (ω.ω (x * a) b c * ω.ω a' x (b * c)) *
          (ω.ω x a b * ω.ω x (a * b) c * ω.ω a b c) := by rw [hp1, ← hp2, hp3, ← hp4]
    _ = _ := by ac_rfl

/-- Compatibility of `comulTwoCochain` with `transgressedTwoCochain`, ensuring the tensor product
action satisfies the projective multiplication law of $D^\omega(G)$. -/
theorem comulTwoCochain_mul (ω : NormalizedThreeCocycle G k) (x y a b : G) :
    ω.comulTwoCochain y a b * ω.comulTwoCochain x (y * a * y⁻¹) (y * b * y⁻¹) *
        ω.transgressedTwoCochain (x * y * a * (x * y)⁻¹) x y *
        ω.transgressedTwoCochain (x * y * b * (x * y)⁻¹) x y =
      ω.transgressedTwoCochain (x * y * (a * b) * (x * y)⁻¹) x y *
        ω.comulTwoCochain (x * y) a b := by
  set a₁ : G := y * a * y⁻¹; set b₁ : G := y * b * y⁻¹
  set a₂ : G := x * a₁ * x⁻¹; set b₂ : G := x * b₁ * x⁻¹
  have ha₂ : x * y * a * (x * y)⁻¹ = a₂ := by simp [a₁, a₂]; group
  have hb₂ : x * y * b * (x * y)⁻¹ = b₂ := by simp [b₁, b₂]; group
  have hab₂ : x * y * (a * b) * (x * y)⁻¹ = a₂ * b₂ := by simp [a₁, b₁, a₂, b₂]; group
  have hxa₂ : x⁻¹ * a₂ * x = a₁ := by simp [a₂]; group
  have hxb₂ : x⁻¹ * b₂ * x = b₁ := by simp [b₂]; group
  have hxab₂ : x⁻¹ * (a₂ * b₂) * x = a₁ * b₁ := by simp [a₂, b₂]; group
  have hxya₂ : (x * y)⁻¹ * a₂ * (x * y) = a := by simp [a₁, a₂]; group
  have hxyb₂ : (x * y)⁻¹ * b₂ * (x * y) = b := by simp [b₁, b₂]; group
  have hxyab₂ : (x * y)⁻¹ * (a₂ * b₂) * (x * y) = a * b := by simp [a₁, b₁, a₂, b₂]; group
  have hp1 := ω.pentagon a₂ b₂ x y; have hp2 := ω.pentagon a₂ x b₁ y
  have hp3 := ω.pentagon x a₁ b₁ y; have hp4 := ω.pentagon a₂ x y b
  have hp5 := ω.pentagon x a₁ y b; have hp6 := ω.pentagon x y a b
  rw [show b₂ * x = x * b₁ by simp [b₂]] at hp1
  rw [show a₂ * x = x * a₁ by simp [a₂], show b₁ * y = y * b by simp [b₁]] at hp2
  rw [show b₁ * y = y * b by simp [b₁]] at hp3
  rw [show a₂ * x = x * a₁ by simp [a₂]] at hp4
  rw [show a₁ * y = y * a by simp [a₁]] at hp5
  rw [ha₂, hb₂, hab₂]
  simp only [comulTwoCochain_def, transgressedTwoCochain_def]
  change (ω.ω a₁ y b * (ω.ω y a b)⁻¹ * (ω.ω a₁ b₁ y)⁻¹) *
      (ω.ω a₂ x b₁ * (ω.ω x a₁ b₁)⁻¹ * (ω.ω a₂ b₂ x)⁻¹) *
      (ω.ω x (x⁻¹ * a₂ * x) y * (ω.ω a₂ x y)⁻¹ * (ω.ω x y ((x * y)⁻¹ * a₂ * (x * y)))⁻¹) *
      (ω.ω x (x⁻¹ * b₂ * x) y * (ω.ω b₂ x y)⁻¹ * (ω.ω x y ((x * y)⁻¹ * b₂ * (x * y)))⁻¹) =
    (ω.ω x (x⁻¹ * (a₂ * b₂) * x) y * (ω.ω (a₂ * b₂) x y)⁻¹ *
      (ω.ω x y ((x * y)⁻¹ * (a₂ * b₂) * (x * y)))⁻¹) *
      (ω.ω (x * y * a * (x * y)⁻¹) (x * y) b * (ω.ω (x * y) a b)⁻¹ *
        (ω.ω (x * y * a * (x * y)⁻¹) (x * y * b * (x * y)⁻¹) (x * y))⁻¹)
  rw [hxa₂, hxb₂, hxab₂, hxya₂, hxyb₂, hxyab₂, ha₂, hb₂]
  rw [show (ω.ω a₁ y b * (ω.ω y a b)⁻¹ * (ω.ω a₁ b₁ y)⁻¹) *
      (ω.ω a₂ x b₁ * (ω.ω x a₁ b₁)⁻¹ * (ω.ω a₂ b₂ x)⁻¹) *
      (ω.ω x a₁ y * (ω.ω a₂ x y)⁻¹ * (ω.ω x y a)⁻¹) *
      (ω.ω x b₁ y * (ω.ω b₂ x y)⁻¹ * (ω.ω x y b)⁻¹) =
      (ω.ω a₁ y b * ω.ω a₂ x b₁ * ω.ω x a₁ y * ω.ω x b₁ y) *
        (ω.ω y a b * ω.ω a₁ b₁ y * ω.ω x a₁ b₁ * ω.ω a₂ b₂ x *
          ω.ω a₂ x y * ω.ω x y a * ω.ω b₂ x y * ω.ω x y b)⁻¹ by
        simp only [mul_inv]; ac_rfl,
    show (ω.ω x (a₁ * b₁) y * (ω.ω (a₂ * b₂) x y)⁻¹ * (ω.ω x y (a * b))⁻¹) *
      (ω.ω a₂ (x * y) b * (ω.ω (x * y) a b)⁻¹ * (ω.ω a₂ b₂ (x * y))⁻¹) =
      (ω.ω x (a₁ * b₁) y * ω.ω a₂ (x * y) b) *
        (ω.ω (a₂ * b₂) x y * ω.ω x y (a * b) * ω.ω (x * y) a b * ω.ω a₂ b₂ (x * y))⁻¹ by
        simp only [mul_inv]; ac_rfl]
  refine commGroup_frac_eq (mul_left_cancel
    (a := ω.ω a₂ (x * b₁) y * ω.ω (x * a₁) b₁ y * ω.ω a₂ x (y * b) *
      ω.ω (x * a₁) y b * ω.ω x a₁ (y * b) * ω.ω x (y * a) b) ?_)
  calc _ = (ω.ω (a₂ * b₂) x y * ω.ω a₂ b₂ (x * y)) *
          (ω.ω a₂ x b₁ * ω.ω a₂ (x * b₁) y * ω.ω x b₁ y) *
          (ω.ω (x * a₁) b₁ y * ω.ω x a₁ (y * b)) *
          (ω.ω (x * a₁) y b * ω.ω a₂ x (y * b)) *
          (ω.ω x a₁ y * ω.ω x (y * a) b * ω.ω a₁ y b) *
          (ω.ω (x * y) a b * ω.ω x y (a * b)) := by ac_rfl
    _ = (ω.ω a₂ b₂ x * ω.ω a₂ (x * b₁) y * ω.ω b₂ x y) *
          (ω.ω (x * a₁) b₁ y * ω.ω a₂ x (y * b)) *
          (ω.ω x a₁ b₁ * ω.ω x (a₁ * b₁) y * ω.ω a₁ b₁ y) *
          (ω.ω a₂ x y * ω.ω a₂ (x * y) b * ω.ω x y b) *
          (ω.ω (x * a₁) y b * ω.ω x a₁ (y * b)) *
          (ω.ω x y a * ω.ω x (y * a) b * ω.ω y a b) := by
            rw [← hp1, hp2, ← hp3, ← hp4, hp5, ← hp6]
    _ = _ := by ac_rfl

/-- Braiding equivariance cancellation relating `comulTwoCochain` and `transgressedTwoCochain`. -/
theorem comulTwoCochain_mul_transgressedTwoCochain_conj (ω : NormalizedThreeCocycle G k)
    (x a b : G) :
    ω.comulTwoCochain x b a *
        ω.transgressedTwoCochain (x * b * a * (x * b)⁻¹) (x * b * x⁻¹) x =
      ω.comulTwoCochain x (b * a * b⁻¹) b *
        ω.transgressedTwoCochain (x * b * a * (x * b)⁻¹) x b := by
  set b' : G := x * b * x⁻¹; set a' : G := x * a * x⁻¹
  set a₁ : G := b * a * b⁻¹; set a₂ : G := x * b * a * (x * b)⁻¹
  have h1 : b'⁻¹ * a₂ * b' = a' := by simp [b', a', a₂]; group
  have h2 : (b' * x)⁻¹ * a₂ * (b' * x) = a := by simp [b', a₂]; group
  have h4 : x * a₁ * x⁻¹ = a₂ := by simp [a₁, a₂]; group
  have h5 : x⁻¹ * a₂ * x = a₁ := by simp [a₁, a₂]; group
  have h6 : (x * b)⁻¹ * a₂ * (x * b) = a := by simp [a₂]; group
  simp only [comulTwoCochain_def, transgressedTwoCochain_def]
  change (ω.ω b' x a * (ω.ω x b a)⁻¹ * (ω.ω b' a' x)⁻¹) *
      (ω.ω b' (b'⁻¹ * a₂ * b') x * (ω.ω a₂ b' x)⁻¹ * (ω.ω b' x ((b' * x)⁻¹ * a₂ * (b' * x)))⁻¹) =
    (ω.ω (x * a₁ * x⁻¹) x b * (ω.ω x a₁ b)⁻¹ * (ω.ω (x * a₁ * x⁻¹) b' x)⁻¹) *
      (ω.ω x (x⁻¹ * a₂ * x) b * (ω.ω a₂ x b)⁻¹ * (ω.ω x b ((x * b)⁻¹ * a₂ * (x * b)))⁻¹)
  rw [h1, h2, h4, h5, h6]
  rw [show (ω.ω b' x a * (ω.ω x b a)⁻¹ * (ω.ω b' a' x)⁻¹) *
      (ω.ω b' a' x * (ω.ω a₂ b' x)⁻¹ * (ω.ω b' x a)⁻¹) =
      (ω.ω b' x a * ω.ω b' a' x) *
        (ω.ω x b a * ω.ω b' a' x * ω.ω a₂ b' x * ω.ω b' x a)⁻¹ by simp only [mul_inv]; ac_rfl,
    show (ω.ω a₂ x b * (ω.ω x a₁ b)⁻¹ * (ω.ω a₂ b' x)⁻¹) *
      (ω.ω x a₁ b * (ω.ω a₂ x b)⁻¹ * (ω.ω x b a)⁻¹) =
      (ω.ω a₂ x b * ω.ω x a₁ b) *
        (ω.ω x a₁ b * ω.ω a₂ b' x * ω.ω a₂ x b * ω.ω x b a)⁻¹ by simp only [mul_inv]; ac_rfl]
  exact commGroup_frac_eq (by ac_rfl)

end Transgression

end NormalizedThreeCocycle

/-! ### Category `TwistedDoubleRep k G ω` of Representations of $D^\omega(G)$ -/

section Defs

variable (k : Type u) [Field k] (G : Type v) [Group G] [Fintype G]
  (ω : NormalizedThreeCocycle G k)

/-- A finite-dimensional representation of the Dijkgraaf--Pasquier--Roche twisted quantum double
$D^\omega(G)$ over a field $k$: a finite-dimensional $k$-vector space `V` equipped with pairwise
orthogonal degree projection idempotents `proj g` summing to `id` and linear endomorphisms `ρ x`
satisfying $\rho(1) = \mathrm{id}$, $\rho(x) \circ p_h = p_{x h x^{-1}} \circ \rho(x)$, and the
$\theta$-projective action law
$$\rho(x)(\rho(y)(v)) = \theta_{x y h (xy)^{-1}}(x, y)\,\rho(xy)(v) \qquad (v \in V_h).$$ -/
structure TwistedDoubleRep where
  /-- The underlying finite-dimensional $k$-vector space. -/
  V : FGModuleCat.{max u v} k
  /-- The degree-$g$ projection idempotent onto the homogeneous component $V_g$. -/
  proj : G → ((V : Type (max u v)) →ₗ[k] (V : Type (max u v)))
  /-- Each degree projection is idempotent: $p_g \circ p_g = p_g$. -/
  proj_comp_self : ∀ g : G, proj g ∘ₗ proj g = proj g
  /-- Distinct degree projections are orthogonal: $p_g \circ p_h = 0$ for $g \ne h$. -/
  proj_comp_of_ne : ∀ ⦃g h : G⦄, g ≠ h → proj g ∘ₗ proj h = 0
  /-- The degree projections form a partition of unity: $\sum_g p_g = \mathrm{id}$. -/
  sum_proj : ∑ g : G, proj g = LinearMap.id
  /-- The twisted $G$-action endomorphisms $\rho(x) \in \mathrm{End}_k(V)$. -/
  ρ : G → ((V : Type (max u v)) →ₗ[k] (V : Type (max u v)))
  /-- Identity normalization: $\rho(1) = \mathrm{id}_V$. -/
  ρ_one : ρ 1 = LinearMap.id
  /-- Conjugation compatibility: $\rho(x) \circ p_h = p_{x h x^{-1}} \circ \rho(x)$. -/
  proj_conj : ∀ x h : G, ρ x ∘ₗ proj h = proj (x * h * x⁻¹) ∘ₗ ρ x
  /-- Projective multiplication law on degree-$h$ vectors via `ω.transgressedTwoCochain`. -/
  ρ_mul_proj : ∀ x y h : G,
    ρ x ∘ₗ ρ y ∘ₗ proj h =
      (ω.transgressedTwoCochain (x * y * h * (x * y)⁻¹) x y : k) • (ρ (x * y) ∘ₗ proj h)

namespace TwistedDoubleRep

variable {k G ω}

instance instCoeSort : CoeSort (TwistedDoubleRep k G ω) (Type (max u v)) :=
  ⟨fun X ↦ (X.V : Type (max u v))⟩

/-- The degree-$g$ homogeneous subspace $V_g = \mathrm{im}(p_g) \le V$. -/
def gradeSubmodule (X : TwistedDoubleRep k G ω) (g : G) : Submodule k X :=
  LinearMap.range (X.proj g)

/-- Definitional unfolding of `gradeSubmodule`. -/
theorem gradeSubmodule_def (X : TwistedDoubleRep k G ω) (g : G) :
    X.gradeSubmodule g = LinearMap.range (X.proj g) := rfl

@[simp, grind =] theorem proj_proj_apply (X : TwistedDoubleRep k G ω) (g : G) (v : X) :
    X.proj g (X.proj g v) = X.proj g v := LinearMap.congr_fun (X.proj_comp_self g) v

@[simp, grind =] theorem proj_proj_apply_of_ne (X : TwistedDoubleRep k G ω) {g h : G}
    (hgh : g ≠ h) (v : X) : X.proj g (X.proj h v) = 0 :=
  LinearMap.congr_fun (X.proj_comp_of_ne hgh) v

@[simp] theorem sum_proj_apply (X : TwistedDoubleRep k G ω) (v : X) :
    ∑ g : G, X.proj g v = v := by
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using LinearMap.congr_fun X.sum_proj v

@[simp, grind =] theorem ρ_one_apply (X : TwistedDoubleRep k G ω) (v : X) :
    X.ρ 1 v = v := LinearMap.congr_fun X.ρ_one v

@[simp, grind =] theorem ρ_proj_apply (X : TwistedDoubleRep k G ω) (x h : G) (v : X) :
    X.ρ x (X.proj h v) = X.proj (x * h * x⁻¹) (X.ρ x v) :=
  LinearMap.congr_fun (X.proj_conj x h) v

/-- A vector lies in the homogeneous component $V_g$ if and only if $p_g(v) = v$. -/
@[simp, grind =] theorem mem_gradeSubmodule_iff (X : TwistedDoubleRep k G ω) (g : G) (v : X) :
    v ∈ X.gradeSubmodule g ↔ X.proj g v = v :=
  ⟨fun ⟨w, hw⟩ ↦ hw ▸ X.proj_proj_apply g w, fun hv ↦ ⟨v, hv⟩⟩

/-- A homogeneous vector $v \in V_g$ is annihilated by $p_h$ for every $h \ne g$. -/
theorem proj_apply_eq_zero_of_mem_gradeSubmodule (X : TwistedDoubleRep k G ω) {g h : G}
    (hgh : h ≠ g) {v : X} (hv : v ∈ X.gradeSubmodule g) : X.proj h v = 0 := by
  rw [← (X.mem_gradeSubmodule_iff g v).mp hv]; exact X.proj_proj_apply_of_ne hgh v

/-- Every projection `X.proj g v` lies in the homogeneous component $V_g$. -/
theorem proj_mem_gradeSubmodule (X : TwistedDoubleRep k G ω) (g : G) (v : X) :
    X.proj g v ∈ X.gradeSubmodule g := ⟨v, rfl⟩

/-- Conjugation stability of homogeneous components: $\rho(x)(V_h) \subseteq V_{x h x^{-1}}$. -/
theorem ρ_mem_gradeSubmodule (X : TwistedDoubleRep k G ω) (x h : G) {v : X}
    (hv : v ∈ X.gradeSubmodule h) : X.ρ x v ∈ X.gradeSubmodule (x * h * x⁻¹) := by
  rw [mem_gradeSubmodule_iff] at hv ⊢; rw [← X.ρ_proj_apply, hv]

/-- Projective multiplication law evaluated on a homogeneous vector $v \in V_h$:
$\rho(x)(\rho(y)(v)) = \theta_{x y h (xy)^{-1}}(x, y)\,\rho(xy)(v)$. -/
theorem ρ_mul_apply_of_mem (X : TwistedDoubleRep k G ω) (x y h : G) {v : X}
    (hv : v ∈ X.gradeSubmodule h) :
    X.ρ x (X.ρ y v) =
      (ω.transgressedTwoCochain (x * y * h * (x * y)⁻¹) x y : k) • X.ρ (x * y) v := by
  have hmul := LinearMap.congr_fun (X.ρ_mul_proj x y h) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, (X.mem_gradeSubmodule_iff h v).mp hv]
    at hmul
  exact hmul

/-- The explicit inverse linear endomorphism $\rho(x)^{-1} : V \to V$, sending $v \in V_h$ to
$\theta_h(x, x^{-1})^{-1}\,\rho(x^{-1})(v) \in V_{x^{-1} h x}$. -/
def ρInv (X : TwistedDoubleRep k G ω) (x : G) : X →ₗ[k] X :=
  ∑ h : G, (((ω.transgressedTwoCochain h x x⁻¹)⁻¹ : kˣ) : k) • (X.ρ x⁻¹ ∘ₗ X.proj h)

/-- Evaluation of `ρInv` on a homogeneous vector $v \in V_h$. -/
theorem ρInv_apply_of_mem (X : TwistedDoubleRep k G ω) (x h : G) {v : X}
    (hv : v ∈ X.gradeSubmodule h) :
    X.ρInv x v = (((ω.transgressedTwoCochain h x x⁻¹)⁻¹ : kˣ) : k) • X.ρ x⁻¹ v := by
  rw [ρInv, LinearMap.sum_apply, Finset.sum_eq_single h]
  · simp [(X.mem_gradeSubmodule_iff h v).mp hv]
  · intro g _ hgh; simp [X.proj_apply_eq_zero_of_mem_gradeSubmodule hgh hv]
  · exact fun hh ↦ absurd (Finset.mem_univ h) hh

/-- Homogeneous degree shift of `ρInv`: $\rho(x)^{-1}(V_h) \subseteq V_{x^{-1} h x}$. -/
theorem ρInv_mem_gradeSubmodule (X : TwistedDoubleRep k G ω) (x h : G) {v : X}
    (hv : v ∈ X.gradeSubmodule h) : X.ρInv x v ∈ X.gradeSubmodule (x⁻¹ * h * x) := by
  rw [X.ρInv_apply_of_mem x h hv]
  have hmem := X.ρ_mem_gradeSubmodule x⁻¹ h hv
  rw [inv_inv] at hmem; exact Submodule.smul_mem _ _ hmem

/-- Extensionality for linear maps out of a `TwistedDoubleRep` via homogeneous vectors. -/
theorem hom_ext_of_mem {X : TwistedDoubleRep k G ω} {T : Type*} [AddCommMonoid T] [Module k T]
    {L₁ L₂ : X →ₗ[k] T} (H : ∀ (h : G) (v : X), v ∈ X.gradeSubmodule h → L₁ v = L₂ v) :
    L₁ = L₂ :=
  LinearMap.ext fun v ↦ by
    rw [← X.sum_proj_apply v, map_sum, map_sum]
    exact Finset.sum_congr rfl fun h _ ↦ H h _ (X.proj_mem_gradeSubmodule h v)

/-- Extensionality for linear maps out of `X ⊗_k Y` via homogeneous pure tensors. -/
theorem tensor_ext_of_mem {X Y : TwistedDoubleRep k G ω} {T : Type*}
    [AddCommMonoid T] [Module k T] {L₁ L₂ : (X ⊗[k] Y) →ₗ[k] T}
    (H : ∀ (a b : G) (v : X) (w : Y),
      v ∈ X.gradeSubmodule a → w ∈ Y.gradeSubmodule b → L₁ (v ⊗ₜ[k] w) = L₂ (v ⊗ₜ[k] w)) :
    L₁ = L₂ :=
  TensorProduct.ext' fun v w ↦ by
    rw [← X.sum_proj_apply v, ← Y.sum_proj_apply w, TensorProduct.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦
      H a b _ _ (X.proj_mem_gradeSubmodule a v) (Y.proj_mem_gradeSubmodule b w)

/-- Extensionality for linear maps out of `(U ⊗_k V) ⊗_k W` via homogeneous pure tensors. -/
theorem triple_left_ext_of_mem {U V W : TwistedDoubleRep k G ω} {T : Type*}
    [AddCommMonoid T] [Module k T] {L₁ L₂ : ((U ⊗[k] V) ⊗[k] W) →ₗ[k] T}
    (H : ∀ (a b c : G) (u : U) (v : V) (w : W),
      u ∈ U.gradeSubmodule a → v ∈ V.gradeSubmodule b → w ∈ W.gradeSubmodule c →
      L₁ ((u ⊗ₜ[k] v) ⊗ₜ[k] w) = L₂ ((u ⊗ₜ[k] v) ⊗ₜ[k] w)) : L₁ = L₂ :=
  TensorProduct.ext' fun uv w ↦ LinearMap.congr_fun
    (tensor_ext_of_mem (X := U) (Y := V)
      (L₁ := L₁.comp ((TensorProduct.mk k (U ⊗[k] V) W).flip w))
      (L₂ := L₂.comp ((TensorProduct.mk k (U ⊗[k] V) W).flip w))
      fun a b u v hu hv ↦ by
        change L₁ ((u ⊗ₜ[k] v) ⊗ₜ[k] w) = L₂ ((u ⊗ₜ[k] v) ⊗ₜ[k] w)
        rw [← W.sum_proj_apply w, TensorProduct.tmul_sum, map_sum, map_sum]
        exact Finset.sum_congr rfl fun c _ ↦
          H a b c u v _ hu hv (W.proj_mem_gradeSubmodule c w)) uv

/-- Extensionality for linear maps out of `U ⊗_k (V ⊗_k W)` via homogeneous pure tensors. -/
theorem triple_right_ext_of_mem {U V W : TwistedDoubleRep k G ω} {T : Type*}
    [AddCommMonoid T] [Module k T] {L₁ L₂ : (U ⊗[k] (V ⊗[k] W)) →ₗ[k] T}
    (H : ∀ (a b c : G) (u : U) (v : V) (w : W),
      u ∈ U.gradeSubmodule a → v ∈ V.gradeSubmodule b → w ∈ W.gradeSubmodule c →
      L₁ (u ⊗ₜ[k] (v ⊗ₜ[k] w)) = L₂ (u ⊗ₜ[k] (v ⊗ₜ[k] w))) : L₁ = L₂ :=
  TensorProduct.ext' fun u vw ↦ LinearMap.congr_fun
    (tensor_ext_of_mem (X := V) (Y := W)
      (L₁ := L₁.comp (TensorProduct.mk k U (V ⊗[k] W) u))
      (L₂ := L₂.comp (TensorProduct.mk k U (V ⊗[k] W) u))
      fun b c v w hv hw ↦ by
        change L₁ (u ⊗ₜ[k] (v ⊗ₜ[k] w)) = L₂ (u ⊗ₜ[k] (v ⊗ₜ[k] w))
        rw [← U.sum_proj_apply u, TensorProduct.sum_tmul, map_sum, map_sum]
        exact Finset.sum_congr rfl fun a _ ↦
          H a b c _ v w (U.proj_mem_gradeSubmodule a u) hv hw) vw

/-- Extensionality for linear maps out of `((W ⊗_k X) ⊗_k Y) ⊗_k Z` on pure tensors. -/
theorem quad_left_ext_of_mem {W X Y Z : TwistedDoubleRep k G ω} {T : Type*}
    [AddCommMonoid T] [Module k T] {L₁ L₂ : (((W ⊗[k] X) ⊗[k] Y) ⊗[k] Z) →ₗ[k] T}
    (H : ∀ (a b c d : G) (w : W) (x : X) (y : Y) (z : Z),
      w ∈ W.gradeSubmodule a → x ∈ X.gradeSubmodule b →
      y ∈ Y.gradeSubmodule c → z ∈ Z.gradeSubmodule d →
      L₁ (((w ⊗ₜ[k] x) ⊗ₜ[k] y) ⊗ₜ[k] z) = L₂ (((w ⊗ₜ[k] x) ⊗ₜ[k] y) ⊗ₜ[k] z)) : L₁ = L₂ :=
  TensorProduct.ext' fun wxy z ↦ LinearMap.congr_fun
    (triple_left_ext_of_mem (U := W) (V := X) (W := Y)
      (L₁ := L₁.comp ((TensorProduct.mk k ((W ⊗[k] X) ⊗[k] Y) Z).flip z))
      (L₂ := L₂.comp ((TensorProduct.mk k ((W ⊗[k] X) ⊗[k] Y) Z).flip z))
      fun a b c w x y hw hx hy ↦ by
        change L₁ (((w ⊗ₜ[k] x) ⊗ₜ[k] y) ⊗ₜ[k] z) = L₂ (((w ⊗ₜ[k] x) ⊗ₜ[k] y) ⊗ₜ[k] z)
        rw [← Z.sum_proj_apply z, TensorProduct.tmul_sum, map_sum, map_sum]
        exact Finset.sum_congr rfl fun d _ ↦
          H a b c d w x y _ hw hx hy (Z.proj_mem_gradeSubmodule d z)) wxy

@[simp, grind =] theorem ρ_ρInv_apply (X : TwistedDoubleRep k G ω) (x : G) (v : X) :
    X.ρ x (X.ρInv x v) = v :=
  LinearMap.congr_fun (hom_ext_of_mem (X := X) (L₁ := X.ρ x ∘ₗ X.ρInv x) (L₂ := LinearMap.id)
    fun h u hu ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [X.ρInv_apply_of_mem x h hu, map_smul, X.ρ_mul_apply_of_mem x x⁻¹ h hu, mul_inv_cancel,
        inv_one, one_mul, mul_one, X.ρ_one_apply, smul_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_smul]) v

@[simp, grind =] theorem ρInv_ρ_apply (X : TwistedDoubleRep k G ω) (x : G) (v : X) :
    X.ρInv x (X.ρ x v) = v :=
  LinearMap.congr_fun (hom_ext_of_mem (X := X) (L₁ := X.ρInv x ∘ₗ X.ρ x) (L₂ := LinearMap.id)
    fun h u hu ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [X.ρInv_apply_of_mem x (x * h * x⁻¹) (X.ρ_mem_gradeSubmodule x h hu),
        X.ρ_mul_apply_of_mem x⁻¹ x h hu, inv_mul_cancel, inv_one, one_mul, mul_one, X.ρ_one_apply,
        smul_smul, ← Units.val_mul, ω.transgressedTwoCochain_inv_right_eq_inv_left h x,
        inv_mul_cancel, Units.val_one, one_smul]) v

/-! ### Morphisms, Category, Preadditive, and $k$-Linear Structure -/

/-- A morphism in `TwistedDoubleRep k G ω`: a $k$-linear map commuting with every degree
projection `proj g` and every twisted action operator `ρ x`. -/
@[ext]
structure Hom (X Y : TwistedDoubleRep k G ω) where
  /-- The underlying $k$-linear morphism in `FGModuleCat k`. -/
  hom : X.V ⟶ Y.V
  /-- Compatibility with all degree projections. -/
  comm_proj : ∀ g : G, hom.hom.hom ∘ₗ X.proj g = Y.proj g ∘ₗ hom.hom.hom
  /-- Compatibility with all twisted action operators. -/
  comm_ρ : ∀ x : G, hom.hom.hom ∘ₗ X.ρ x = Y.ρ x ∘ₗ hom.hom.hom

instance instCategory : Category.{max u v} (TwistedDoubleRep k G ω) where
  Hom := Hom
  id X := { hom := 𝟙 X.V, comm_proj := fun _ ↦ rfl, comm_ρ := fun _ ↦ rfl }
  comp {X Y Z} φ ψ :=
    { hom := φ.hom ≫ ψ.hom
      comm_proj := fun g ↦ by
        rw [FGModuleCat.hom_hom_comp, LinearMap.comp_assoc, φ.comm_proj g,
          ← LinearMap.comp_assoc, ψ.comm_proj g, LinearMap.comp_assoc]
      comm_ρ := fun x ↦ by
        rw [FGModuleCat.hom_hom_comp, LinearMap.comp_assoc, φ.comm_ρ x,
          ← LinearMap.comp_assoc, ψ.comm_ρ x, LinearMap.comp_assoc] }

@[ext] theorem hom_ext {X Y : TwistedDoubleRep k G ω} {φ ψ : X ⟶ Y} (h : φ.hom = ψ.hom) :
    φ = ψ := Hom.ext h

theorem hom_ext_apply {X Y : TwistedDoubleRep k G ω} {φ ψ : X ⟶ Y}
    (h : ∀ v : X, φ.hom.hom.hom v = ψ.hom.hom.hom v) : φ = ψ :=
  hom_ext (FGModuleCat.hom_ext (LinearMap.ext h))

@[simp] theorem id_hom (X : TwistedDoubleRep k G ω) : (𝟙 X : X ⟶ X).hom = 𝟙 X.V := rfl

@[simp] theorem comp_hom {X Y Z : TwistedDoubleRep k G ω} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).hom = φ.hom ≫ ψ.hom := rfl

@[simp, grind =] theorem Hom.comm_proj_apply {X Y : TwistedDoubleRep k G ω} (φ : X ⟶ Y) (g : G)
    (v : X) : φ.hom.hom.hom (X.proj g v) = Y.proj g (φ.hom.hom.hom v) :=
  LinearMap.congr_fun (φ.comm_proj g) v

@[simp, grind =] theorem Hom.comm_ρ_apply {X Y : TwistedDoubleRep k G ω} (φ : X ⟶ Y) (x : G)
    (v : X) : φ.hom.hom.hom (X.ρ x v) = Y.ρ x (φ.hom.hom.hom v) :=
  LinearMap.congr_fun (φ.comm_ρ x) v

@[simp, grind =] theorem Hom.comm_ρInv_apply {X Y : TwistedDoubleRep k G ω} (φ : X ⟶ Y) (x : G)
    (v : X) : φ.hom.hom.hom (X.ρInv x v) = Y.ρInv x (φ.hom.hom.hom v) := by
  simp only [ρInv, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum,
    map_smul, φ.comm_ρ_apply, φ.comm_proj_apply]

/-- Every morphism maps homogeneous components into corresponding homogeneous components. -/
theorem Hom.map_mem_gradeSubmodule {X Y : TwistedDoubleRep k G ω} (φ : X ⟶ Y) (g : G) {v : X}
    (hv : v ∈ X.gradeSubmodule g) : φ.hom.hom.hom v ∈ Y.gradeSubmodule g := by
  rw [mem_gradeSubmodule_iff] at hv ⊢; rw [← φ.comm_proj_apply, hv]

/-- Construct a morphism in `TwistedDoubleRep k G ω` directly from a compatible $k$-linear map. -/
def homMk {X Y : TwistedDoubleRep k G ω} (L : X →ₗ[k] Y)
    (hproj : ∀ (g : G) (v : X), L (X.proj g v) = Y.proj g (L v))
    (hρ : ∀ (x : G) (v : X), L (X.ρ x v) = Y.ρ x (L v)) : X ⟶ Y where
  hom := PointedGradedVec.fgHom L
  comm_proj g := LinearMap.ext (hproj g)
  comm_ρ x := LinearMap.ext (hρ x)

@[simp, grind =] theorem homMk_apply {X Y : TwistedDoubleRep k G ω} (L : X →ₗ[k] Y) (hproj hρ)
    (v : X) : (homMk L hproj hρ).hom.hom.hom v = L v := rfl

/-- Construct an isomorphism in `TwistedDoubleRep k G ω` from a compatible linear equivalence. -/
def isoMkOfLinearEquiv {X Y : TwistedDoubleRep k G ω} (e : X ≃ₗ[k] Y)
    (hproj : ∀ (g : G) (v : X), e (X.proj g v) = Y.proj g (e v))
    (hρ : ∀ (x : G) (v : X), e (X.ρ x v) = Y.ρ x (e v)) : X ≅ Y where
  hom := homMk e.toLinearMap hproj hρ
  inv := homMk e.symm.toLinearMap
    (fun g w ↦ e.injective (by simp [hproj g (e.symm w)]))
    (fun x w ↦ e.injective (by simp [hρ x (e.symm w)]))
  hom_inv_id := hom_ext_apply fun v ↦ by simp
  inv_hom_id := hom_ext_apply fun w ↦ by simp

@[simp, grind =] theorem isoMkOfLinearEquiv_hom_apply {X Y : TwistedDoubleRep k G ω}
    (e : X ≃ₗ[k] Y) (hproj hρ) (v : X) :
    (isoMkOfLinearEquiv e hproj hρ).hom.hom.hom.hom v = e v := rfl

@[simp, grind =] theorem isoMkOfLinearEquiv_inv_apply {X Y : TwistedDoubleRep k G ω}
    (e : X ≃ₗ[k] Y) (hproj hρ) (w : Y) :
    (isoMkOfLinearEquiv e hproj hρ).inv.hom.hom.hom w = e.symm w := rfl

variable (k G ω) in
/-- Forgetful functor `TwistedDoubleRep k G ω ⥤ FGModuleCat k`. -/
def forget : TwistedDoubleRep k G ω ⥤ FGModuleCat.{max u v} k where
  obj X := X.V
  map φ := φ.hom
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =] theorem forget_obj (X : TwistedDoubleRep k G ω) :
    (forget k G ω).obj X = X.V := rfl

@[simp, grind =] theorem forget_map {X Y : TwistedDoubleRep k G ω} (φ : X ⟶ Y) :
    (forget k G ω).map φ = φ.hom := rfl

instance instFaithfulForget : (forget k G ω).Faithful where
  map_injective h := hom_ext h

/-- The $k$-submodule of `X.V ⟶ Y.V` consisting of twisted-double morphisms. -/
def homSubmodule (X Y : TwistedDoubleRep k G ω) : Submodule k (X.V ⟶ Y.V) where
  carrier := {f | (∀ g, f.hom.hom ∘ₗ X.proj g = Y.proj g ∘ₗ f.hom.hom) ∧
    ∀ x, f.hom.hom ∘ₗ X.ρ x = Y.ρ x ∘ₗ f.hom.hom}
  zero_mem' := ⟨fun _ ↦ by ext v; simp, fun _ ↦ by ext v; simp⟩
  add_mem' {f₁ f₂} h₁ h₂ :=
    ⟨fun g ↦ LinearMap.ext fun v ↦ by
        have p1 := LinearMap.congr_fun (h₁.1 g) v; have p2 := LinearMap.congr_fun (h₂.1 g) v
        simp only [LinearMap.comp_apply] at p1 p2
        change f₁.hom.hom (X.proj g v) + f₂.hom.hom (X.proj g v) =
          Y.proj g (f₁.hom.hom v + f₂.hom.hom v)
        rw [map_add, p1, p2],
     fun x ↦ LinearMap.ext fun v ↦ by
        have p1 := LinearMap.congr_fun (h₁.2 x) v; have p2 := LinearMap.congr_fun (h₂.2 x) v
        simp only [LinearMap.comp_apply] at p1 p2
        change f₁.hom.hom (X.ρ x v) + f₂.hom.hom (X.ρ x v) = Y.ρ x (f₁.hom.hom v + f₂.hom.hom v)
        rw [map_add, p1, p2]⟩
  smul_mem' c {f} hf :=
    ⟨fun g ↦ LinearMap.ext fun v ↦ by
        have p1 := LinearMap.congr_fun (hf.1 g) v; simp only [LinearMap.comp_apply] at p1
        change c • f.hom.hom (X.proj g v) = Y.proj g (c • f.hom.hom v); rw [map_smul, p1],
     fun x ↦ LinearMap.ext fun v ↦ by
        have p1 := LinearMap.congr_fun (hf.2 x) v; simp only [LinearMap.comp_apply] at p1
        change c • f.hom.hom (X.ρ x v) = Y.ρ x (c • f.hom.hom v); rw [map_smul, p1]⟩

/-- Equivalence identifying `X ⟶ Y` with `homSubmodule X Y`. -/
def homEquivSubmodule (X Y : TwistedDoubleRep k G ω) : (X ⟶ Y) ≃ homSubmodule X Y where
  toFun φ := ⟨φ.hom, φ.comm_proj, φ.comm_ρ⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroupHom (X Y : TwistedDoubleRep k G ω) : AddCommGroup (X ⟶ Y) :=
  (homEquivSubmodule X Y).addCommGroup

instance instModuleHom (X Y : TwistedDoubleRep k G ω) : Module k (X ⟶ Y) where
  smul c φ := (homEquivSubmodule X Y).symm (c • homEquivSubmodule X Y φ)
  one_smul _ := hom_ext (one_smul _ _); mul_smul _ _ _ := hom_ext (mul_smul _ _ _)
  smul_zero _ := hom_ext (smul_zero _); smul_add _ _ _ := hom_ext (smul_add _ _ _)
  add_smul _ _ _ := hom_ext (add_smul _ _ _); zero_smul _ := hom_ext (zero_smul _ _)

@[simp] theorem zero_hom {X Y : TwistedDoubleRep k G ω} : (0 : X ⟶ Y).hom = 0 := rfl

@[simp] theorem add_hom {X Y : TwistedDoubleRep k G ω} (φ ψ : X ⟶ Y) :
    (φ + ψ).hom = φ.hom + ψ.hom := rfl

@[simp] theorem neg_hom {X Y : TwistedDoubleRep k G ω} (φ : X ⟶ Y) : (-φ).hom = -φ.hom := rfl

@[simp] theorem sub_hom {X Y : TwistedDoubleRep k G ω} (φ ψ : X ⟶ Y) :
    (φ - ψ).hom = φ.hom - ψ.hom := rfl

@[simp] theorem smul_hom {X Y : TwistedDoubleRep k G ω} (c : k) (φ : X ⟶ Y) :
    (c • φ).hom = c • φ.hom := rfl

instance instPreadditive : Preadditive (TwistedDoubleRep k G ω) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

instance instAdditiveForget : (forget k G ω).Additive where

instance instLinear : Linear k (TwistedDoubleRep k G ω) where
  homModule := instModuleHom
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul _ _ _ _ _ _)

instance instLinearForget : (forget k G ω).Linear k where

/-- Every morphism space in `TwistedDoubleRep k G ω` is finite-dimensional over $k$. -/
instance instFiniteDimensionalHom (X Y : TwistedDoubleRep k G ω) :
    FiniteDimensional k (X ⟶ Y) :=
  FiniteDimensional.of_injective ((forget k G ω).mapLinearMap k) (forget k G ω).map_injective

/-! ### Monoidal, Monoidal-Linear, and Braided Structure on `TwistedDoubleRep k G ω` -/

section MonoidalBraided

/-- Degree-$g$ projection on $X \otimes_k Y$: $\sum_a p_a^X \otimes p_{a^{-1} g}^Y$. -/
def tensorProj (X Y : TwistedDoubleRep k G ω) (g : G) : (X ⊗[k] Y) →ₗ[k] (X ⊗[k] Y) :=
  ∑ a : G, TensorProduct.map (X.proj a) (Y.proj (a⁻¹ * g))

theorem tensorProj_tmul_of_mem (X Y : TwistedDoubleRep k G ω) (g a b : G) {v : X} {w : Y}
    (hv : v ∈ X.gradeSubmodule a) (hw : w ∈ Y.gradeSubmodule b) :
    tensorProj X Y g (v ⊗ₜ[k] w) =
      let _ := Classical.dec (a * b = g)
      if a * b = g then v ⊗ₜ[k] w else 0 := by
  classical
  rw [tensorProj, LinearMap.sum_apply, Finset.sum_eq_single a]
  · simp only [TensorProduct.map_tmul, (X.mem_gradeSubmodule_iff a v).mp hv]
    split_ifs with h
    · subst h; rw [inv_mul_cancel_left, (Y.mem_gradeSubmodule_iff b w).mp hw]
    · have hne : a⁻¹ * g ≠ b := fun heq ↦ h (by rw [← heq, mul_inv_cancel_left])
      rw [Y.proj_apply_eq_zero_of_mem_gradeSubmodule hne hw, TensorProduct.tmul_zero]
  · intro c _ hca
    simp [TensorProduct.map_tmul, X.proj_apply_eq_zero_of_mem_gradeSubmodule hca hv]
  · exact fun ha ↦ absurd (Finset.mem_univ a) ha

/-- Twisted tensor-product action $\rho_{X \otimes Y}(x)$ weighted by `ω.comulTwoCochain`. -/
def tensorRho (X Y : TwistedDoubleRep k G ω) (x : G) : (X ⊗[k] Y) →ₗ[k] (X ⊗[k] Y) :=
  ∑ a : G, ∑ b : G, (ω.comulTwoCochain x a b : k) •
    TensorProduct.map (X.ρ x ∘ₗ X.proj a) (Y.ρ x ∘ₗ Y.proj b)

theorem tensorRho_tmul_of_mem (X Y : TwistedDoubleRep k G ω) (x a b : G) {v : X} {w : Y}
    (hv : v ∈ X.gradeSubmodule a) (hw : w ∈ Y.gradeSubmodule b) :
    tensorRho X Y x (v ⊗ₜ[k] w) =
      (ω.comulTwoCochain x a b : k) • (X.ρ x v ⊗ₜ[k] Y.ρ x w) := by
  rw [tensorRho, LinearMap.sum_apply, Finset.sum_eq_single a]
  · rw [LinearMap.sum_apply, Finset.sum_eq_single b]
    · simp [(X.mem_gradeSubmodule_iff a v).mp hv, (Y.mem_gradeSubmodule_iff b w).mp hw]
    · intro c _ hcb
      simp [Y.proj_apply_eq_zero_of_mem_gradeSubmodule hcb hw]
    · exact fun hb ↦ absurd (Finset.mem_univ b) hb
  · intro c _ hca
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun d _ ↦ by
      simp [X.proj_apply_eq_zero_of_mem_gradeSubmodule hca hv]
  · exact fun ha ↦ absurd (Finset.mem_univ a) ha

private lemma tensorProj_comp_self (X Y : TwistedDoubleRep k G ω) (g : G) :
    tensorProj X Y g ∘ₗ tensorProj X Y g = tensorProj X Y g :=
  tensor_ext_of_mem fun a b v w hv hw ↦ by
    classical
    simp only [LinearMap.comp_apply, tensorProj_tmul_of_mem X Y g a b hv hw]
    split_ifs with h
    · rw [tensorProj_tmul_of_mem X Y g a b hv hw]; simp [h]
    · exact map_zero _

private lemma tensorProj_comp_of_ne (X Y : TwistedDoubleRep k G ω) {g h : G} (hgh : g ≠ h) :
    tensorProj X Y g ∘ₗ tensorProj X Y h = 0 :=
  tensor_ext_of_mem fun a b v w hv hw ↦ by
    classical
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, tensorProj_tmul_of_mem X Y h a b hv hw]
    split_ifs with hab
    · have hne : a * b ≠ g := fun heq ↦ hgh (heq.symm.trans hab)
      rw [tensorProj_tmul_of_mem X Y g a b hv hw]; simp [hne]
    · exact map_zero _

private lemma tensorProj_sum (X Y : TwistedDoubleRep k G ω) :
    ∑ g : G, tensorProj X Y g = LinearMap.id :=
  tensor_ext_of_mem fun a b v w hv hw ↦ by
    classical
    rw [LinearMap.sum_apply, LinearMap.id_apply, Finset.sum_eq_single (a * b)]
    · rw [tensorProj_tmul_of_mem X Y (a * b) a b hv hw]; simp
    · intro g _ hg; rw [tensorProj_tmul_of_mem X Y g a b hv hw]; simp [hg.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma tensorRho_one (X Y : TwistedDoubleRep k G ω) : tensorRho X Y 1 = LinearMap.id :=
  tensor_ext_of_mem fun a b v w hv hw ↦ by simp [tensorRho_tmul_of_mem X Y 1 a b hv hw]

private lemma tensorProj_conj (X Y : TwistedDoubleRep k G ω) (x h : G) :
    tensorRho X Y x ∘ₗ tensorProj X Y h = tensorProj X Y (x * h * x⁻¹) ∘ₗ tensorRho X Y x :=
  tensor_ext_of_mem fun a b v w hv hw ↦ by
    classical
    simp only [LinearMap.comp_apply, tensorProj_tmul_of_mem X Y h a b hv hw,
      tensorRho_tmul_of_mem X Y x a b hv hw, map_smul]
    split_ifs with hab
    · rw [tensorRho_tmul_of_mem X Y x a b hv hw,
        tensorProj_tmul_of_mem X Y (x * h * x⁻¹) (x * a * x⁻¹) (x * b * x⁻¹)
          (X.ρ_mem_gradeSubmodule x a hv) (Y.ρ_mem_gradeSubmodule x b hw)]
      simp [hab]
    · rw [map_zero,
        tensorProj_tmul_of_mem X Y (x * h * x⁻¹) (x * a * x⁻¹) (x * b * x⁻¹)
          (X.ρ_mem_gradeSubmodule x a hv) (Y.ρ_mem_gradeSubmodule x b hw)]
      simp [hab]

private lemma tensorRho_mul_proj (X Y : TwistedDoubleRep k G ω) (x y h : G) :
    tensorRho X Y x ∘ₗ tensorRho X Y y ∘ₗ tensorProj X Y h =
      (ω.transgressedTwoCochain (x * y * h * (x * y)⁻¹) x y : k) •
        (tensorRho X Y (x * y) ∘ₗ tensorProj X Y h) :=
  tensor_ext_of_mem fun a b v w hv hw ↦ by
    classical
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, tensorProj_tmul_of_mem X Y h a b hv hw]
    split_ifs with hab
    · subst hab
      rw [tensorRho_tmul_of_mem X Y y a b hv hw, map_smul,
        tensorRho_tmul_of_mem X Y x (y * a * y⁻¹) (y * b * y⁻¹)
          (X.ρ_mem_gradeSubmodule y a hv) (Y.ρ_mem_gradeSubmodule y b hw),
        X.ρ_mul_apply_of_mem x y a hv, Y.ρ_mul_apply_of_mem x y b hw,
        tensorRho_tmul_of_mem X Y (x * y) a b hv hw]
      simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
      congr 2
      have hcoc := congrArg Units.val (ω.comulTwoCochain_mul x y a b)
      simp only [Units.val_mul] at hcoc
      calc _ = ((ω.comulTwoCochain y a b : k) *
              (ω.comulTwoCochain x (y * a * y⁻¹) (y * b * y⁻¹) : k) *
              (ω.transgressedTwoCochain (x * y * a * (x * y)⁻¹) x y : k) *
              (ω.transgressedTwoCochain (x * y * b * (x * y)⁻¹) x y : k)) := by ring
        _ = (ω.transgressedTwoCochain (x * y * (a * b) * (x * y)⁻¹) x y : k) *
              (ω.comulTwoCochain (x * y) a b : k) := hcoc
    · simp

/-- Tensor product $X \otimes Y$ in `TwistedDoubleRep k G ω`. -/
abbrev tensorObj (X Y : TwistedDoubleRep k G ω) : TwistedDoubleRep k G ω where
  V := FGModuleCat.of k (X ⊗[k] Y)
  proj := tensorProj X Y
  proj_comp_self := private tensorProj_comp_self X Y
  proj_comp_of_ne := private fun ⦃_ _⦄ hgh ↦ tensorProj_comp_of_ne X Y hgh
  sum_proj := private tensorProj_sum X Y
  ρ := tensorRho X Y
  ρ_one := private tensorRho_one X Y
  proj_conj := private tensorProj_conj X Y
  ρ_mul_proj := private tensorRho_mul_proj X Y

theorem tensorObj_tmul_mem {X Y : TwistedDoubleRep k G ω} {a b : G} {v : X} {w : Y}
    (hv : v ∈ X.gradeSubmodule a) (hw : w ∈ Y.gradeSubmodule b) :
    (v ⊗ₜ[k] w : tensorObj X Y) ∈ (tensorObj X Y).gradeSubmodule (a * b) := by
  classical
  refine ⟨v ⊗ₜ[k] w, ?_⟩
  change tensorProj X Y (a * b) (v ⊗ₜ[k] w) = v ⊗ₜ[k] w
  rw [tensorProj_tmul_of_mem X Y (a * b) a b hv hw]; simp

omit [Fintype G] in
private lemma unitProj_comp_self (g : G) :
    (let _ := Classical.dec (g = 1); if g = 1 then (LinearMap.id : ULift.{v} k →ₗ[k] ULift.{v} k)
        else 0) ∘ₗ
      (let _ := Classical.dec (g = 1); if g = 1 then LinearMap.id else 0) =
      (let _ := Classical.dec (g = 1); if g = 1 then LinearMap.id else 0) := by
  classical dsimp only; split_ifs <;> simp

omit [Fintype G] in
private lemma unitProj_comp_of_ne ⦃g h : G⦄ (hgh : g ≠ h) :
    (let _ := Classical.dec (g = 1); if g = 1 then (LinearMap.id : ULift.{v} k →ₗ[k] ULift.{v} k)
        else 0) ∘ₗ
      (let _ := Classical.dec (h = 1); if h = 1 then LinearMap.id else 0) = 0 := by
  classical dsimp only; split_ifs with hg hh
  · exact absurd (hg.trans hh.symm) hgh
  all_goals simp

private lemma unitProj_sum :
    ∑ g : G, (let _ := Classical.dec (g = 1);
      if g = 1 then (LinearMap.id : ULift.{v} k →ₗ[k] ULift.{v} k) else 0) = LinearMap.id := by
  classical simp

omit [Fintype G] in
private lemma unitProj_conj (x h : G) :
    (LinearMap.id : ULift.{v} k →ₗ[k] ULift.{v} k) ∘ₗ
      (let _ := Classical.dec (h = 1); if h = 1 then LinearMap.id else 0) =
      (let _ := Classical.dec (x * h * x⁻¹ = 1);
        if x * h * x⁻¹ = 1 then LinearMap.id else 0) ∘ₗ LinearMap.id := by
  classical
  have hiff : x * h * x⁻¹ = 1 ↔ h = 1 :=
    ⟨fun hx ↦ by simpa [mul_assoc] using congrArg (fun y ↦ x⁻¹ * y * x) hx,
     fun hx ↦ by simp [hx]⟩
  dsimp only; simp [hiff]

omit [Fintype G] in
private lemma unitRho_mul_proj (x y h : G) :
    (LinearMap.id : ULift.{v} k →ₗ[k] ULift.{v} k) ∘ₗ LinearMap.id ∘ₗ
      (let _ := Classical.dec (h = 1); if h = 1 then LinearMap.id else 0) =
      (ω.transgressedTwoCochain (x * y * h * (x * y)⁻¹) x y : k) •
        (LinearMap.id ∘ₗ
          (let _ := Classical.dec (h = 1); if h = 1 then LinearMap.id else 0)) := by
  classical dsimp only; split_ifs with hh <;> [subst hh; skip] <;> simp

/-- The monoidal unit of `TwistedDoubleRep k G ω`: `ULift k` concentrated in degree `1`. -/
abbrev tensorUnit : TwistedDoubleRep k G ω where
  V := FGModuleCat.of k (ULift.{v} k)
  proj g := let _ := Classical.dec (g = 1); if g = 1 then LinearMap.id else 0
  proj_comp_self := private unitProj_comp_self (k := k) (G := G)
  proj_comp_of_ne := private unitProj_comp_of_ne (k := k) (G := G)
  sum_proj := private unitProj_sum (k := k) (G := G)
  ρ _ := LinearMap.id
  ρ_one := rfl
  proj_conj := private unitProj_conj (k := k) (G := G)
  ρ_mul_proj := private unitRho_mul_proj (ω := ω)

theorem mem_gradeSubmodule_tensorUnit_one (c : tensorUnit (k := k) (G := G) (ω := ω)) :
    c ∈ (tensorUnit (k := k) (G := G) (ω := ω)).gradeSubmodule 1 := by
  classical
  refine ⟨c, ?_⟩
  change (if (1 : G) = 1 then LinearMap.id else 0) c = c
  simp [LinearMap.id_apply]

theorem eq_zero_of_mem_gradeSubmodule_tensorUnit_ne {a : G} (ha : a ≠ 1)
    {c : tensorUnit (k := k) (G := G) (ω := ω)}
    (hc : c ∈ (tensorUnit (k := k) (G := G) (ω := ω)).gradeSubmodule a) : c = 0 := by
  classical
  have h := (mem_gradeSubmodule_iff _ a c).mp hc
  change (if a = 1 then LinearMap.id else 0) c = c at h
  simp [ha] at h
  exact h.symm

/-- Left whiskering in `TwistedDoubleRep k G ω`. -/
def whiskerLeft (X : TwistedDoubleRep k G ω) {Y₁ Y₂ : TwistedDoubleRep k G ω} (φ : Y₁ ⟶ Y₂) :
    tensorObj X Y₁ ⟶ tensorObj X Y₂ where
  hom := PointedGradedVec.fgHom (LinearMap.lTensor X φ.hom.hom.hom)
  comm_proj g := tensor_ext_of_mem (X := X) (Y := Y₁) fun a b v w hv hw ↦ by
    classical
    simp only [LinearMap.comp_apply]
    change LinearMap.lTensor X φ.hom.hom.hom (tensorProj X Y₁ g (v ⊗ₜ[k] w)) =
      tensorProj X Y₂ g (v ⊗ₜ[k] φ.hom.hom.hom w)
    rw [tensorProj_tmul_of_mem X Y₁ g a b hv hw,
      tensorProj_tmul_of_mem X Y₂ g a b hv (φ.map_mem_gradeSubmodule b hw)]
    split_ifs <;> simp
  comm_ρ x := tensor_ext_of_mem (X := X) (Y := Y₁) fun a b v w hv hw ↦ by
    simp only [PointedGradedVec.fgHom_hom_hom, LinearMap.comp_apply]
    change LinearMap.lTensor X φ.hom.hom.hom (tensorRho X Y₁ x (v ⊗ₜ[k] w)) =
      tensorRho X Y₂ x (v ⊗ₜ[k] φ.hom.hom.hom w)
    rw [tensorRho_tmul_of_mem X Y₁ x a b hv hw,
      tensorRho_tmul_of_mem X Y₂ x a b hv (φ.map_mem_gradeSubmodule b hw), map_smul]; simp

/-- Right whiskering in `TwistedDoubleRep k G ω`. -/
def whiskerRight {X₁ X₂ : TwistedDoubleRep k G ω} (φ : X₁ ⟶ X₂) (Y : TwistedDoubleRep k G ω) :
    tensorObj X₁ Y ⟶ tensorObj X₂ Y where
  hom := PointedGradedVec.fgHom (LinearMap.rTensor Y φ.hom.hom.hom)
  comm_proj g := tensor_ext_of_mem (X := X₁) (Y := Y) fun a b v w hv hw ↦ by
    classical
    simp only [LinearMap.comp_apply]
    change LinearMap.rTensor Y φ.hom.hom.hom (tensorProj X₁ Y g (v ⊗ₜ[k] w)) =
      tensorProj X₂ Y g (φ.hom.hom.hom v ⊗ₜ[k] w)
    rw [tensorProj_tmul_of_mem X₁ Y g a b hv hw,
      tensorProj_tmul_of_mem X₂ Y g a b (φ.map_mem_gradeSubmodule a hv) hw]
    split_ifs <;> simp
  comm_ρ x := tensor_ext_of_mem (X := X₁) (Y := Y) fun a b v w hv hw ↦ by
    simp only [PointedGradedVec.fgHom_hom_hom, LinearMap.comp_apply]
    change LinearMap.rTensor Y φ.hom.hom.hom (tensorRho X₁ Y x (v ⊗ₜ[k] w)) =
      tensorRho X₂ Y x (φ.hom.hom.hom v ⊗ₜ[k] w)
    rw [tensorRho_tmul_of_mem X₁ Y x a b hv hw,
      tensorRho_tmul_of_mem X₂ Y x a b (φ.map_mem_gradeSubmodule a hv) hw, map_smul]; simp

/-- Forward $\omega$-weighted associator linear map `(U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)`. -/
def assocHomLinear (U V W : TwistedDoubleRep k G ω) :
    ((U ⊗[k] V) ⊗[k] W) →ₗ[k] (U ⊗[k] (V ⊗[k] W)) :=
  ∑ a : G, ∑ b : G, ∑ c : G, (ω.ω a b c : k) •
    ((TensorProduct.assoc k U V W).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.map (U.proj a) (V.proj b)) (W.proj c))

/-- Inverse $\omega^{-1}$-weighted associator linear map `U ⊗ (V ⊗ W) → (U ⊗ V) ⊗ W`. -/
def assocInvLinear (U V W : TwistedDoubleRep k G ω) :
    (U ⊗[k] (V ⊗[k] W)) →ₗ[k] ((U ⊗[k] V) ⊗[k] W) :=
  ∑ a : G, ∑ b : G, ∑ c : G, (((ω.ω a b c)⁻¹ : kˣ) : k) •
    ((TensorProduct.assoc k U V W).symm.toLinearMap ∘ₗ
      TensorProduct.map (U.proj a) (TensorProduct.map (V.proj b) (W.proj c)))

theorem assocHomLinear_tmul_of_mem (U V W : TwistedDoubleRep k G ω) {a b c : G}
    {u : U} {v : V} {w : W} (hu : u ∈ U.gradeSubmodule a) (hv : v ∈ V.gradeSubmodule b)
    (hw : w ∈ W.gradeSubmodule c) :
    assocHomLinear U V W ((u ⊗ₜ[k] v) ⊗ₜ[k] w) = (ω.ω a b c : k) • (u ⊗ₜ[k] (v ⊗ₜ[k] w)) := by
  rw [assocHomLinear, LinearMap.sum_apply, Finset.sum_eq_single a]
  · rw [LinearMap.sum_apply, Finset.sum_eq_single b]
    · rw [LinearMap.sum_apply, Finset.sum_eq_single c]
      · simp [(U.mem_gradeSubmodule_iff a u).mp hu, (V.mem_gradeSubmodule_iff b v).mp hv,
          (W.mem_gradeSubmodule_iff c w).mp hw]
      · intro c' _ hc'; simp [W.proj_apply_eq_zero_of_mem_gradeSubmodule hc' hw]
      · exact fun h ↦ absurd (Finset.mem_univ c) h
    · intro b' _ hb'; rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [V.proj_apply_eq_zero_of_mem_gradeSubmodule hb' hv]
    · exact fun h ↦ absurd (Finset.mem_univ b) h
  · intro a' _ ha'; rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [U.proj_apply_eq_zero_of_mem_gradeSubmodule ha' hu]
  · exact fun h ↦ absurd (Finset.mem_univ a) h

theorem assocInvLinear_tmul_of_mem (U V W : TwistedDoubleRep k G ω) {a b c : G}
    {u : U} {v : V} {w : W} (hu : u ∈ U.gradeSubmodule a) (hv : v ∈ V.gradeSubmodule b)
    (hw : w ∈ W.gradeSubmodule c) :
    assocInvLinear U V W (u ⊗ₜ[k] (v ⊗ₜ[k] w)) =
      (((ω.ω a b c)⁻¹ : kˣ) : k) • ((u ⊗ₜ[k] v) ⊗ₜ[k] w) := by
  rw [assocInvLinear, LinearMap.sum_apply, Finset.sum_eq_single a]
  · rw [LinearMap.sum_apply, Finset.sum_eq_single b]
    · rw [LinearMap.sum_apply, Finset.sum_eq_single c]
      · simp [(U.mem_gradeSubmodule_iff a u).mp hu, (V.mem_gradeSubmodule_iff b v).mp hv,
          (W.mem_gradeSubmodule_iff c w).mp hw]
      · intro c' _ hc'; simp [W.proj_apply_eq_zero_of_mem_gradeSubmodule hc' hw]
      · exact fun h ↦ absurd (Finset.mem_univ c) h
    · intro b' _ hb'; rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [V.proj_apply_eq_zero_of_mem_gradeSubmodule hb' hv]
    · exact fun h ↦ absurd (Finset.mem_univ b) h
  · intro a' _ ha'; rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [U.proj_apply_eq_zero_of_mem_gradeSubmodule ha' hu]
  · exact fun h ↦ absurd (Finset.mem_univ a) h

/-- The underlying linear equivalence of the $\omega$-twisted associator. -/
def assocLinearEquiv (U V W : TwistedDoubleRep k G ω) :
    ((U ⊗[k] V) ⊗[k] W) ≃ₗ[k] (U ⊗[k] (V ⊗[k] W)) :=
  LinearEquiv.ofLinearMap (assocHomLinear U V W) (assocInvLinear U V W)
    (triple_right_ext_of_mem fun a b c u v w hu hv hw ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        assocInvLinear_tmul_of_mem U V W hu hv hw, map_smul,
        assocHomLinear_tmul_of_mem U V W hu hv hw, smul_smul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul])
    (triple_left_ext_of_mem fun a b c u v w hu hv hw ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        assocHomLinear_tmul_of_mem U V W hu hv hw, map_smul,
        assocInvLinear_tmul_of_mem U V W hu hv hw, smul_smul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_smul])

/-- Construct an isomorphism in `TwistedDoubleRep k G ω` from a linear equivalence via linear-map
composition compatibilities. -/
def isoMkOfLinearEquivComp {X Y : TwistedDoubleRep k G ω} (e : X ≃ₗ[k] Y)
    (hproj : ∀ g : G, e.toLinearMap ∘ₗ X.proj g = Y.proj g ∘ₗ e.toLinearMap)
    (hρ : ∀ x : G, e.toLinearMap ∘ₗ X.ρ x = Y.ρ x ∘ₗ e.toLinearMap) : X ≅ Y :=
  isoMkOfLinearEquiv e (fun g v ↦ LinearMap.congr_fun (hproj g) v)
    (fun x v ↦ LinearMap.congr_fun (hρ x) v)

/-- The $\omega$-twisted associator isomorphism `(U ⊗ V) ⊗ W ≅ U ⊗ (V ⊗ W)`. -/
def associator (U V W : TwistedDoubleRep k G ω) :
    tensorObj (tensorObj U V) W ≅ tensorObj U (tensorObj V W) :=
  isoMkOfLinearEquivComp (assocLinearEquiv U V W)
    (fun g ↦ triple_left_ext_of_mem fun a b c u v w hu hv hw ↦ by
      classical
      change assocHomLinear U V W (tensorProj (tensorObj U V) W g ((u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
        tensorProj U (tensorObj V W) g (assocHomLinear U V W ((u ⊗ₜ[k] v) ⊗ₜ[k] w))
      rw [tensorProj_tmul_of_mem (tensorObj U V) W g (a * b) c (tensorObj_tmul_mem hu hv) hw,
        assocHomLinear_tmul_of_mem U V W hu hv hw, map_smul,
        tensorProj_tmul_of_mem U (tensorObj V W) g a (b * c) hu (tensorObj_tmul_mem hv hw),
        mul_assoc]
      split_ifs with h
      · exact assocHomLinear_tmul_of_mem U V W hu hv hw
      · simp)
    (fun x ↦ triple_left_ext_of_mem fun a b c u v w hu hv hw ↦ by
      change assocHomLinear U V W (tensorRho (tensorObj U V) W x ((u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
        tensorRho U (tensorObj V W) x (assocHomLinear U V W ((u ⊗ₜ[k] v) ⊗ₜ[k] w))
      rw [tensorRho_tmul_of_mem (tensorObj U V) W x (a * b) c (tensorObj_tmul_mem hu hv) hw,
        show (tensorObj U V).ρ x (u ⊗ₜ[k] v) = tensorRho U V x (u ⊗ₜ[k] v) from rfl,
        tensorRho_tmul_of_mem U V x a b hu hv, ← TensorProduct.smul_tmul', map_smul, map_smul,
        assocHomLinear_tmul_of_mem U V W (U.ρ_mem_gradeSubmodule x a hu)
          (V.ρ_mem_gradeSubmodule x b hv) (W.ρ_mem_gradeSubmodule x c hw),
        assocHomLinear_tmul_of_mem U V W hu hv hw, map_smul,
        tensorRho_tmul_of_mem U (tensorObj V W) x a (b * c) hu (tensorObj_tmul_mem hv hw),
        show (tensorObj V W).ρ x (v ⊗ₜ[k] w) = tensorRho V W x (v ⊗ₜ[k] w) from rfl,
        tensorRho_tmul_of_mem V W x b c hv hw, TensorProduct.tmul_smul,
        smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hcoc := congrArg Units.val (ω.comulTwoCochain_quasi_coassoc x a b c)
      simp only [Units.val_mul] at hcoc
      calc _ = (ω.comulTwoCochain x a b : k) * (ω.comulTwoCochain x (a * b) c : k) *
              (ω.ω (x * a * x⁻¹) (x * b * x⁻¹) (x * c * x⁻¹) : k) := by ring
        _ = (ω.ω a b c : k) * (ω.comulTwoCochain x b c : k) *
              (ω.comulTwoCochain x a (b * c) : k) := hcoc
        _ = _ := by ring)

/-- Underlying linear equivalence of the left unitor `ULift k ⊗_k X ≃ₗ[k] X`. -/
def leftUnitorLinearEquiv (X : TwistedDoubleRep k G ω) :
    (tensorUnit (k := k) (G := G) (ω := ω) ⊗[k] X) ≃ₗ[k] X :=
  (TensorProduct.congr ULift.moduleEquiv (LinearEquiv.refl k X)).trans (TensorProduct.lid k X)

/-- Left unitor `𝟙_ ⊗ X ≅ X` in `TwistedDoubleRep k G ω`. -/
def leftUnitor (X : TwistedDoubleRep k G ω) :
    tensorObj (tensorUnit (k := k) (G := G) (ω := ω)) X ≅ X :=
  isoMkOfLinearEquivComp (leftUnitorLinearEquiv X)
    (fun g ↦ tensor_ext_of_mem (X := tensorUnit) (Y := X) fun a b c v hc hv ↦ by
      classical
      by_cases ha : a = 1
      · subst ha
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          tensorProj_tmul_of_mem tensorUnit X g 1 b hc hv, one_mul, leftUnitorLinearEquiv,
          LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          TensorProduct.lid_tmul, map_smul]
        split_ifs with hbg
        · subst hbg; simp [(X.mem_gradeSubmodule_iff b v).mp hv]
        · simp [X.proj_apply_eq_zero_of_mem_gradeSubmodule (Ne.symm hbg) hv]
      · have hc0 := eq_zero_of_mem_gradeSubmodule_tensorUnit_ne ha hc; subst hc0; simp)
    (fun x ↦ tensor_ext_of_mem (X := tensorUnit) (Y := X) fun a b c v hc hv ↦ by
      by_cases ha : a = 1
      · subst ha
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          tensorRho_tmul_of_mem tensorUnit X x 1 b hc hv, ω.comulTwoCochain_one_mid,
          Units.val_one, one_smul, leftUnitorLinearEquiv, LinearEquiv.trans_apply,
          TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.lid_tmul, map_smul]
        rfl
      · have hc0 := eq_zero_of_mem_gradeSubmodule_tensorUnit_ne ha hc; subst hc0; simp)

/-- Underlying linear equivalence of the right unitor `X ⊗_k ULift k ≃ₗ[k] X`. -/
def rightUnitorLinearEquiv (X : TwistedDoubleRep k G ω) :
    (X ⊗[k] tensorUnit (k := k) (G := G) (ω := ω)) ≃ₗ[k] X :=
  (TensorProduct.congr (LinearEquiv.refl k X) ULift.moduleEquiv).trans (TensorProduct.rid k X)

/-- Right unitor `X ⊗ 𝟙_ ≅ X` in `TwistedDoubleRep k G ω`. -/
def rightUnitor (X : TwistedDoubleRep k G ω) :
    tensorObj X (tensorUnit (k := k) (G := G) (ω := ω)) ≅ X :=
  isoMkOfLinearEquivComp (rightUnitorLinearEquiv X)
    (fun g ↦ tensor_ext_of_mem (X := X) (Y := tensorUnit) fun a b v c hv hc ↦ by
      classical
      by_cases hb : b = 1
      · subst hb
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          tensorProj_tmul_of_mem X tensorUnit g a 1 hv hc, mul_one, rightUnitorLinearEquiv,
          LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          TensorProduct.rid_tmul, map_smul]
        split_ifs with hag
        · subst hag; simp [(X.mem_gradeSubmodule_iff a v).mp hv]
        · simp [X.proj_apply_eq_zero_of_mem_gradeSubmodule (Ne.symm hag) hv]
      · have hc0 := eq_zero_of_mem_gradeSubmodule_tensorUnit_ne hb hc; subst hc0; simp)
    (fun x ↦ tensor_ext_of_mem (X := X) (Y := tensorUnit) fun a b v c hv hc ↦ by
      by_cases hb : b = 1
      · subst hb
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          tensorRho_tmul_of_mem X tensorUnit x a 1 hv hc, ω.comulTwoCochain_one_right,
          Units.val_one, one_smul, rightUnitorLinearEquiv, LinearEquiv.trans_apply,
          TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul, map_smul]; rfl
      · have hc0 := eq_zero_of_mem_gradeSubmodule_tensorUnit_ne hb hc; subst hc0; simp)

private lemma associator_naturality_aux {X₁ X₂ X₃ Y₁ Y₂ Y₃ : TwistedDoubleRep k G ω}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    TwistedDoubleRep.whiskerRight
        (TwistedDoubleRep.whiskerRight f₁ X₂ ≫ TwistedDoubleRep.whiskerLeft Y₁ f₂) X₃ ≫
        TwistedDoubleRep.whiskerLeft (tensorObj Y₁ Y₂) f₃ ≫
        (TwistedDoubleRep.associator Y₁ Y₂ Y₃).hom =
      (TwistedDoubleRep.associator X₁ X₂ X₃).hom ≫
        TwistedDoubleRep.whiskerRight f₁ (tensorObj X₂ X₃) ≫
        TwistedDoubleRep.whiskerLeft Y₁
          (TwistedDoubleRep.whiskerRight f₂ X₃ ≫ TwistedDoubleRep.whiskerLeft Y₂ f₃) :=
  hom_ext <| FGModuleCat.hom_ext <| triple_left_ext_of_mem (U := X₁) (V := X₂) (W := X₃)
    fun a b c u v w hu hv hw ↦ by
      simp only [comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      change assocHomLinear Y₁ Y₂ Y₃
          ((f₁.hom.hom.hom u ⊗ₜ[k] f₂.hom.hom.hom v) ⊗ₜ[k] f₃.hom.hom.hom w) =
        (LinearMap.lTensor Y₁ (LinearMap.lTensor Y₂ f₃.hom.hom.hom ∘ₗ
          LinearMap.rTensor X₃ f₂.hom.hom.hom))
          (LinearMap.rTensor (X₂ ⊗[k] X₃) f₁.hom.hom.hom
            (assocHomLinear X₁ X₂ X₃ ((u ⊗ₜ[k] v) ⊗ₜ[k] w)))
      rw [assocHomLinear_tmul_of_mem Y₁ Y₂ Y₃ (f₁.map_mem_gradeSubmodule a hu)
          (f₂.map_mem_gradeSubmodule b hv) (f₃.map_mem_gradeSubmodule c hw),
        assocHomLinear_tmul_of_mem X₁ X₂ X₃ hu hv hw, map_smul, map_smul]; rfl

private lemma pentagon_aux (W X Y Z : TwistedDoubleRep k G ω) :
    TwistedDoubleRep.whiskerRight (TwistedDoubleRep.associator W X Y).hom Z ≫
        (TwistedDoubleRep.associator W (tensorObj X Y) Z).hom ≫
        TwistedDoubleRep.whiskerLeft W (TwistedDoubleRep.associator X Y Z).hom =
      (TwistedDoubleRep.associator (tensorObj W X) Y Z).hom ≫
        (TwistedDoubleRep.associator W X (tensorObj Y Z)).hom :=
  hom_ext <| FGModuleCat.hom_ext <| quad_left_ext_of_mem (W := W) (X := X) (Y := Y) (Z := Z)
    fun a b c d w x y z hw hx hy hz ↦ by
      simp only [comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      change LinearMap.lTensor W (assocHomLinear X Y Z)
          (assocHomLinear W (tensorObj X Y) Z
            (assocHomLinear W X Y ((w ⊗ₜ[k] x) ⊗ₜ[k] y) ⊗ₜ[k] z)) =
        assocHomLinear W X (tensorObj Y Z)
          (assocHomLinear (tensorObj W X) Y Z (((w ⊗ₜ[k] x) ⊗ₜ[k] y) ⊗ₜ[k] z))
      rw [assocHomLinear_tmul_of_mem W X Y hw hx hy, ← TensorProduct.smul_tmul', map_smul,
        map_smul, assocHomLinear_tmul_of_mem W (tensorObj X Y) Z hw (tensorObj_tmul_mem hx hy) hz,
        map_smul, LinearMap.lTensor_tmul, assocHomLinear_tmul_of_mem X Y Z hx hy hz,
        TensorProduct.tmul_smul, smul_smul, smul_smul,
        assocHomLinear_tmul_of_mem (tensorObj W X) Y Z (tensorObj_tmul_mem hw hx) hy hz,
        map_smul, assocHomLinear_tmul_of_mem W X (tensorObj Y Z) hw hx (tensorObj_tmul_mem hy hz),
        smul_smul]
      congr 1
      have hp := congrArg Units.val (ω.pentagon a b c d)
      simp only [Units.val_mul] at hp
      calc _ = (ω.ω a b c : k) * (ω.ω a (b * c) d : k) * (ω.ω b c d : k) := by ring
        _ = (ω.ω (a * b) c d : k) * (ω.ω a b (c * d) : k) := hp

private lemma triangle_aux (X Y : TwistedDoubleRep k G ω) :
    (TwistedDoubleRep.associator X (tensorUnit (k := k) (G := G) (ω := ω)) Y).hom ≫
        TwistedDoubleRep.whiskerLeft X (TwistedDoubleRep.leftUnitor Y).hom =
      TwistedDoubleRep.whiskerRight (TwistedDoubleRep.rightUnitor X).hom Y :=
  hom_ext <| FGModuleCat.hom_ext <| triple_left_ext_of_mem
    (U := X) (V := tensorUnit (k := k) (G := G) (ω := ω)) (W := Y)
    fun a b c v u w hv hu hw ↦ by
      by_cases hb : b = 1
      · subst hb
        simp only [comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
        change LinearMap.lTensor X (leftUnitorLinearEquiv Y).toLinearMap
            (assocHomLinear X tensorUnit Y ((v ⊗ₜ[k] u) ⊗ₜ[k] w)) =
          LinearMap.rTensor Y (rightUnitorLinearEquiv X).toLinearMap ((v ⊗ₜ[k] u) ⊗ₜ[k] w)
        rw [assocHomLinear_tmul_of_mem X tensorUnit Y hv hu hw, ω.one_mid, Units.val_one,
          one_smul]
        simp [leftUnitorLinearEquiv, rightUnitorLinearEquiv, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
      · have hu0 := eq_zero_of_mem_gradeSubmodule_tensorUnit_ne hb hu; subst hu0; simp

instance instMonoidalCategory : MonoidalCategory (TwistedDoubleRep k G ω) where
  tensorObj := tensorObj
  whiskerLeft X _ _ φ := TwistedDoubleRep.whiskerLeft X φ
  whiskerRight φ Y := TwistedDoubleRep.whiskerRight φ Y
  tensorHom f g := TwistedDoubleRep.whiskerRight f _ ≫ TwistedDoubleRep.whiskerLeft _ g
  tensorUnit := tensorUnit
  associator := TwistedDoubleRep.associator
  leftUnitor := TwistedDoubleRep.leftUnitor
  rightUnitor := TwistedDoubleRep.rightUnitor
  id_tensorHom_id _ _ := hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  tensorHom_comp_tensorHom _ _ _ _ :=
    hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  whiskerLeft_id _ _ := hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  id_whiskerRight _ _ := hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  associator_naturality := private fun f₁ f₂ f₃ ↦ by
    simpa [Category.assoc] using associator_naturality_aux f₁ f₂ f₃
  leftUnitor_naturality f := hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun c v ↦ by
    change c.down • f.hom.hom.hom v = f.hom.hom.hom (c.down • v)
    exact (map_smul f.hom.hom.hom c.down v).symm
  rightUnitor_naturality f := hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun v c ↦ by
    change c.down • f.hom.hom.hom v = f.hom.hom.hom (c.down • v)
    exact (map_smul f.hom.hom.hom c.down v).symm
  pentagon := private pentagon_aux
  triangle := private triangle_aux

instance instMonoidalPreadditive : MonoidalPreadditive (TwistedDoubleRep k G ω) where
  whiskerLeft_zero := hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ by
    change _ ⊗ₜ[k] (0 : _) = 0; simp
  zero_whiskerRight := hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ by
    change (0 : _) ⊗ₜ[k] _ = 0; simp
  whiskerLeft_add {X Y Z} f g := hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun v w ↦ by
    change v ⊗ₜ[k] (f.hom.hom.hom w + g.hom.hom.hom w) =
      (v ⊗ₜ[k] f.hom.hom.hom w) + (v ⊗ₜ[k] g.hom.hom.hom w)
    exact TensorProduct.tmul_add v _ _
  add_whiskerRight {X Y Z} f g :=
    hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun v w ↦ by
    change (f.hom.hom.hom v + g.hom.hom.hom v) ⊗ₜ[k] w =
      (f.hom.hom.hom v ⊗ₜ[k] w) + (g.hom.hom.hom v ⊗ₜ[k] w)
    exact TensorProduct.add_tmul _ _ w

instance instMonoidalLinear : MonoidalLinear k (TwistedDoubleRep k G ω) where
  whiskerLeft_smul X Y Z c f := hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun v w ↦ by
    change v ⊗ₜ[k] (c • f.hom.hom.hom w) = c • (v ⊗ₜ[k] f.hom.hom.hom w)
    exact TensorProduct.tmul_smul c v _
  smul_whiskerRight c X Y f Z := hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun v w ↦ by
    change (c • f.hom.hom.hom v) ⊗ₜ[k] w = c • (f.hom.hom.hom v ⊗ₜ[k] w)
    exact (TensorProduct.smul_tmul' c _ w).symm

@[simp] theorem tensor_proj (X Y : TwistedDoubleRep k G ω) (g : G) :
    (X ⊗ Y).proj g = tensorProj X Y g := rfl

@[simp] theorem tensor_ρ (X Y : TwistedDoubleRep k G ω) (x : G) :
    (X ⊗ Y).ρ x = tensorRho X Y x := rfl

@[simp] theorem whiskerLeft_hom_tmul (X : TwistedDoubleRep k G ω) {Y₁ Y₂ : TwistedDoubleRep k G ω}
    (φ : Y₁ ⟶ Y₂) (v : X) (w : Y₁) :
    (X ◁ φ).hom.hom.hom (v ⊗ₜ[k] w) = v ⊗ₜ[k] φ.hom.hom.hom w := rfl

@[simp] theorem whiskerRight_hom_tmul {X₁ X₂ : TwistedDoubleRep k G ω} (φ : X₁ ⟶ X₂)
    (Y : TwistedDoubleRep k G ω) (v : X₁) (w : Y) :
    (φ ▷ Y).hom.hom.hom (v ⊗ₜ[k] w) = φ.hom.hom.hom v ⊗ₜ[k] w := rfl

theorem associator_hom_tmul_of_mem (U V W : TwistedDoubleRep k G ω) {a b c : G}
    {u : U} {v : V} {w : W} (hu : u ∈ U.gradeSubmodule a) (hv : v ∈ V.gradeSubmodule b)
    (hw : w ∈ W.gradeSubmodule c) :
    (α_ U V W).hom.hom.hom.hom ((u ⊗ₜ[k] v) ⊗ₜ[k] w) =
      (ω.ω a b c : k) • (u ⊗ₜ[k] (v ⊗ₜ[k] w)) :=
  assocHomLinear_tmul_of_mem U V W hu hv hw

theorem associator_inv_tmul_of_mem (U V W : TwistedDoubleRep k G ω) {a b c : G}
    {u : U} {v : V} {w : W} (hu : u ∈ U.gradeSubmodule a) (hv : v ∈ V.gradeSubmodule b)
    (hw : w ∈ W.gradeSubmodule c) :
    (α_ U V W).inv.hom.hom.hom (u ⊗ₜ[k] (v ⊗ₜ[k] w)) =
      (((ω.ω a b c)⁻¹ : kˣ) : k) • ((u ⊗ₜ[k] v) ⊗ₜ[k] w) :=
  assocInvLinear_tmul_of_mem U V W hu hv hw

@[simp] theorem leftUnitor_hom_tmul (X : TwistedDoubleRep k G ω) (c : ULift.{v} k) (v : X) :
    (λ_ X).hom.hom.hom.hom (c ⊗ₜ[k] v) = c.down • v := rfl

@[simp] theorem rightUnitor_hom_tmul (X : TwistedDoubleRep k G ω) (v : X) (c : ULift.{v} k) :
    (ρ_ X).hom.hom.hom.hom (v ⊗ₜ[k] c) = c.down • v := rfl

/-- Forward braiding linear map `(X ⊗ Y) → (Y ⊗ X)` matching `Center (PointedGradedVec k G ω)`:
$v \otimes w \mapsto w \otimes \rho_X(b)^{-1}(v)$ for $w \in Y_b$. -/
def braidingHomLinear (X Y : TwistedDoubleRep k G ω) : (X ⊗[k] Y) →ₗ[k] (Y ⊗[k] X) :=
  ∑ b : G, (TensorProduct.comm k X Y).toLinearMap ∘ₗ TensorProduct.map (X.ρInv b) (Y.proj b)

/-- Inverse braiding linear map `(Y ⊗ X) → (X ⊗ Y)`:
$w \otimes v \mapsto \rho_X(b)(v) \otimes w$ for $w \in Y_b$. -/
def braidingInvLinear (X Y : TwistedDoubleRep k G ω) : (Y ⊗[k] X) →ₗ[k] (X ⊗[k] Y) :=
  ∑ b : G, (TensorProduct.comm k Y X).toLinearMap ∘ₗ TensorProduct.map (Y.proj b) (X.ρ b)

theorem braidingHomLinear_tmul_of_mem (X Y : TwistedDoubleRep k G ω) {b : G} (v : X) {w : Y}
    (hw : w ∈ Y.gradeSubmodule b) :
    braidingHomLinear X Y (v ⊗ₜ[k] w) = w ⊗ₜ[k] X.ρInv b v := by
  rw [braidingHomLinear, LinearMap.sum_apply, Finset.sum_eq_single b]
  · simp [(Y.mem_gradeSubmodule_iff b w).mp hw]
  · intro c _ hcb; simp [Y.proj_apply_eq_zero_of_mem_gradeSubmodule hcb hw]
  · exact fun h ↦ absurd (Finset.mem_univ b) h

theorem braidingInvLinear_tmul_of_mem (X Y : TwistedDoubleRep k G ω) {b : G} {w : Y}
    (hw : w ∈ Y.gradeSubmodule b) (v : X) :
    braidingInvLinear X Y (w ⊗ₜ[k] v) = X.ρ b v ⊗ₜ[k] w := by
  rw [braidingInvLinear, LinearMap.sum_apply, Finset.sum_eq_single b]
  · simp [(Y.mem_gradeSubmodule_iff b w).mp hw]
  · intro c _ hcb; simp [Y.proj_apply_eq_zero_of_mem_gradeSubmodule hcb hw]
  · exact fun h ↦ absurd (Finset.mem_univ b) h

/-- Underlying linear equivalence `Y ⊗_k X ≃ₗ[k] X ⊗_k Y` of the inverse braiding. -/
def braidingInvLinearEquiv (X Y : TwistedDoubleRep k G ω) : (Y ⊗[k] X) ≃ₗ[k] (X ⊗[k] Y) :=
  LinearEquiv.ofLinearMap (braidingInvLinear X Y) (braidingHomLinear X Y)
    (tensor_ext_of_mem fun _ b v w _ hw ↦ by
      simp [braidingHomLinear_tmul_of_mem X Y v hw, braidingInvLinear_tmul_of_mem X Y hw])
    (tensor_ext_of_mem fun b _ w v hw _ ↦ by
      simp [braidingInvLinear_tmul_of_mem X Y hw v, braidingHomLinear_tmul_of_mem X Y _ hw])

/-- The Drinfeld-center braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` in `TwistedDoubleRep k G ω`. -/
def braidingIso (X Y : TwistedDoubleRep k G ω) : X ⊗ Y ≅ Y ⊗ X :=
  (isoMkOfLinearEquivComp (X := Y ⊗ X) (Y := X ⊗ Y) (braidingInvLinearEquiv X Y)
    (fun g ↦ tensor_ext_of_mem (X := Y) (Y := X) fun b a w v hw hv ↦ by
      classical
      change braidingInvLinear X Y (tensorProj Y X g (w ⊗ₜ[k] v)) =
        tensorProj X Y g (braidingInvLinear X Y (w ⊗ₜ[k] v))
      rw [tensorProj_tmul_of_mem Y X g b a hw hv, braidingInvLinear_tmul_of_mem X Y hw v,
        tensorProj_tmul_of_mem X Y g (b * a * b⁻¹) b (X.ρ_mem_gradeSubmodule b a hv) hw,
        show (b * a * b⁻¹) * b = b * a by group]
      split_ifs with h
      · exact braidingInvLinear_tmul_of_mem X Y hw v
      · simp)
    (fun x ↦ tensor_ext_of_mem (X := Y) (Y := X) fun b a w v hw hv ↦ by
      change braidingInvLinear X Y (tensorRho Y X x (w ⊗ₜ[k] v)) =
        tensorRho X Y x (braidingInvLinear X Y (w ⊗ₜ[k] v))
      rw [tensorRho_tmul_of_mem Y X x b a hw hv, map_smul,
        braidingInvLinear_tmul_of_mem X Y (Y.ρ_mem_gradeSubmodule x b hw) (X.ρ x v),
        X.ρ_mul_apply_of_mem (x * b * x⁻¹) x a hv, braidingInvLinear_tmul_of_mem X Y hw v,
        tensorRho_tmul_of_mem X Y x (b * a * b⁻¹) b (X.ρ_mem_gradeSubmodule b a hv) hw,
        X.ρ_mul_apply_of_mem x b a hv, show (x * b * x⁻¹) * x = x * b by group]
      simp only [TensorProduct.smul_tmul', smul_smul]; congr 2
      have hcoc := congrArg Units.val (ω.comulTwoCochain_mul_transgressedTwoCochain_conj x a b)
      simpa only [Units.val_mul] using hcoc)).symm

theorem braidingIso_hom_tmul_of_mem (X Y : TwistedDoubleRep k G ω) {b : G} (v : X) {w : Y}
    (hw : w ∈ Y.gradeSubmodule b) :
    (braidingIso X Y).hom.hom.hom.hom (v ⊗ₜ[k] w) = w ⊗ₜ[k] X.ρInv b v :=
  braidingHomLinear_tmul_of_mem X Y v hw

theorem braidingIso_inv_tmul_of_mem (X Y : TwistedDoubleRep k G ω) {b : G} {w : Y}
    (hw : w ∈ Y.gradeSubmodule b) (v : X) :
    (braidingIso X Y).inv.hom.hom.hom (w ⊗ₜ[k] v) = X.ρ b v ⊗ₜ[k] w :=
  braidingInvLinear_tmul_of_mem X Y hw v

private lemma hexagon_forward_aux (U V W : TwistedDoubleRep k G ω) :
    (α_ U V W).hom ≫ (braidingIso U (V ⊗ W)).hom ≫ (α_ V W U).hom =
      (braidingIso U V).hom ▷ W ≫ (α_ V U W).hom ≫ V ◁ (braidingIso U W).hom := by
  let eL : (U ⊗ V) ⊗ W ≅ V ⊗ (W ⊗ U) := α_ U V W ≪≫ braidingIso U (V ⊗ W) ≪≫ α_ V W U
  let eR : (U ⊗ V) ⊗ W ≅ V ⊗ (W ⊗ U) :=
    whiskerRightIso (braidingIso U V) W ≪≫ α_ V U W ≪≫ whiskerLeftIso V (braidingIso U W)
  suffices hinv : eL.inv = eR.inv by
    have hs : eL.symm = eR.symm := Iso.ext hinv
    simpa only [eL, eR, Iso.symm_inv, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc] using congrArg Iso.inv hs
  refine hom_ext <| FGModuleCat.hom_ext <| triple_right_ext_of_mem (U := V) (V := W) (W := U)
    fun b c a v w u hv hw hu ↦ by
      simp only [eL, eR, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
        comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      rw [associator_inv_tmul_of_mem V W U hv hw hu, map_smul, map_smul,
        braidingIso_inv_tmul_of_mem U (V ⊗ W) (tensorObj_tmul_mem hv hw) u,
        associator_inv_tmul_of_mem U V W (U.ρ_mem_gradeSubmodule (b * c) a hu) hv hw,
        whiskerLeft_hom_tmul, braidingIso_inv_tmul_of_mem U W hw u,
        associator_inv_tmul_of_mem V U W hv (U.ρ_mem_gradeSubmodule c a hu) hw, map_smul,
        whiskerRight_hom_tmul, braidingIso_inv_tmul_of_mem U V hv, U.ρ_mul_apply_of_mem b c a hu]
      simp only [← TensorProduct.smul_tmul', smul_smul]; congr 1
      have h1 : b⁻¹ * (b * c * a * (b * c)⁻¹) * b = c * a * c⁻¹ := by group
      have h2 : (b * c)⁻¹ * (b * c * a * (b * c)⁻¹) * (b * c) = a := by group
      rw [NormalizedThreeCocycle.transgressedTwoCochain_def, h1, h2]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ω.ω b (c * a * c⁻¹) c).ne_zero, one_mul,
        mul_comm]

private lemma hexagon_reverse_aux (U V W : TwistedDoubleRep k G ω) :
    (α_ U V W).inv ≫ (braidingIso (U ⊗ V) W).hom ≫ (α_ W U V).inv =
      U ◁ (braidingIso V W).hom ≫ (α_ U W V).inv ≫ (braidingIso U W).hom ▷ V := by
  let eL : U ⊗ (V ⊗ W) ≅ (W ⊗ U) ⊗ V :=
    (α_ U V W).symm ≪≫ braidingIso (U ⊗ V) W ≪≫ (α_ W U V).symm
  let eR : U ⊗ (V ⊗ W) ≅ (W ⊗ U) ⊗ V :=
    whiskerLeftIso U (braidingIso V W) ≪≫ (α_ U W V).symm ≪≫ whiskerRightIso (braidingIso U W) V
  suffices hinv : eL.inv = eR.inv by
    have hs : eL.symm = eR.symm := Iso.ext hinv
    simpa only [eL, eR, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Category.assoc] using congrArg Iso.inv hs
  refine hom_ext <| FGModuleCat.hom_ext <| triple_left_ext_of_mem (U := W) (V := U) (W := V)
    fun c a b w u v hw hu hv ↦ by
      simp only [eL, eR, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
        Category.assoc, comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      rw [associator_hom_tmul_of_mem W U V hw hu hv, map_smul, map_smul,
        braidingIso_inv_tmul_of_mem (U ⊗ V) W hw (u ⊗ₜ[k] v), tensor_ρ,
        tensorRho_tmul_of_mem U V c a b hu hv, ← TensorProduct.smul_tmul', map_smul,
        associator_hom_tmul_of_mem U V W (U.ρ_mem_gradeSubmodule c a hu)
          (V.ρ_mem_gradeSubmodule c b hv) hw, whiskerRight_hom_tmul,
        braidingIso_inv_tmul_of_mem U W hw u,
        associator_hom_tmul_of_mem U W V (U.ρ_mem_gradeSubmodule c a hu) hw hv, map_smul,
        whiskerLeft_hom_tmul, braidingIso_inv_tmul_of_mem V W hw v, smul_smul, smul_smul]
      congr 1; rw [NormalizedThreeCocycle.comulTwoCochain_def]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      calc _ = (ω.ω (c * a * c⁻¹) c b : k) * ((ω.ω c a b : k) * (ω.ω c a b : k)⁻¹) *
              ((ω.ω (c * a * c⁻¹) (c * b * c⁻¹) c : k)⁻¹ *
                (ω.ω (c * a * c⁻¹) (c * b * c⁻¹) c : k)) := by ring
        _ = (ω.ω (c * a * c⁻¹) c b : k) := by
          rw [mul_inv_cancel₀ (ω.ω _ _ _).ne_zero, inv_mul_cancel₀ (ω.ω _ _ _).ne_zero,
            mul_one, mul_one]

instance instBraidedCategory : BraidedCategory (TwistedDoubleRep k G ω) where
  braiding := braidingIso
  braiding_naturality_right X Y₁ Y₂ φ :=
    hom_ext <| FGModuleCat.hom_ext <| tensor_ext_of_mem (X := X) (Y := Y₁) fun _ b v w _ hw ↦ by
      simp only [comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      rw [whiskerLeft_hom_tmul,
        braidingIso_hom_tmul_of_mem X Y₂ v (φ.map_mem_gradeSubmodule b hw),
        braidingIso_hom_tmul_of_mem X Y₁ v hw, whiskerRight_hom_tmul]
  braiding_naturality_left {X₁ X₂} φ Y :=
    hom_ext <| FGModuleCat.hom_ext <| tensor_ext_of_mem (X := X₁) (Y := Y) fun _ b v w _ hw ↦ by
      simp only [comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      rw [whiskerRight_hom_tmul, braidingIso_hom_tmul_of_mem X₂ Y _ hw,
        braidingIso_hom_tmul_of_mem X₁ Y v hw, whiskerLeft_hom_tmul, φ.comm_ρInv_apply]
  hexagon_forward := private hexagon_forward_aux
  hexagon_reverse := private hexagon_reverse_aux

theorem braiding_hom_tmul_of_mem (X Y : TwistedDoubleRep k G ω) {b : G} (v : X) {w : Y}
    (hw : w ∈ Y.gradeSubmodule b) :
    (β_ X Y).hom.hom.hom.hom (v ⊗ₜ[k] w) = w ⊗ₜ[k] X.ρInv b v :=
  braidingIso_hom_tmul_of_mem X Y v hw

theorem braiding_inv_tmul_of_mem (X Y : TwistedDoubleRep k G ω) {b : G} {w : Y}
    (hw : w ∈ Y.gradeSubmodule b) (v : X) :
    (β_ X Y).inv.hom.hom.hom (w ⊗ₜ[k] v) = X.ρ b v ⊗ₜ[k] w :=
  braidingIso_inv_tmul_of_mem X Y hw v

end MonoidalBraided

end TwistedDoubleRep

end Defs

end CategoryTheory.MonoidalCategory
