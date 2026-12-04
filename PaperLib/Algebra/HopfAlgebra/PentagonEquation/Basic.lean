module

public import PaperLib.Algebra.YangBaxter.Pentagon
public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import Mathlib.LinearAlgebra.TensorProduct.Associator

import Mathlib.Data.ZMod.Basic

/-!
# Set-Theoretic and Linear Solutions of the Pentagon Equation

This module extends the canonical set-theoretic and linear pentagon framework of
`PaperLib.Algebra.YangBaxter.Pentagon` (`YangBaxter.IsPentagonSolution`,
`YangBaxter.pentagonMap`, `YangBaxter.IsPentagonTheta`, `YangBaxter.IsPentagonThetaIso`,
`YangBaxter.SolEquiv`, `YangBaxter.tensorLeg12`, `YangBaxter.tensorLeg23`,
`YangBaxter.tensorLeg13`, `YangBaxter.IsLinearPentagon`, `YangBaxter.funProdTensorEquiv`,
`YangBaxter.funTensorEquiv`, and `YangBaxter.kashaevSergeevOp`) with component-level API,
existential isomorphism relations, constructive solution families, the threefold finite-set
function-space tensor equivalence $\Phi_3$ with its three leg-intertwining laws, and concrete
separation witnesses:

1. **Component operations and semigroup decomposition**: extraction of the first-coordinate binary
   operation $a \cdot_s b = s(a, b)_1$ (`pentagonMul`), second-coordinate map family
   $\theta_a(b) = s(a, b)_2$ (`pentagonTheta`), inverse assembly `ofMulTheta`, the characterization
   `isPentagonSolution_ofMulTheta_iff`, and identification of
   `YangBaxter.IsPentagonSolution.toSemigroup` multiplication with `pentagonMul`.
2. **Isomorphisms and constructive families**: existential isomorphism relations
   `ArePentagonIsomorphic` and `AreSemigroupPentagonIsomorphic`, reflexivity and transitivity for
   `YangBaxter.IsPentagonThetaIso`, Militaru's commuting-idempotents family
   `commutingIdempotents`, the idempotent-endomorphism family `ofIdempotentEnd`, and the constant
   identity family `idTheta`.
3. **Threefold tensor isomorphism $\Phi_3$ and Kashaev--Sergeev leg-intertwining laws**: the
   canonical $R$-linear equivalence `funTensorThreeEquiv` from
   $((R^X \otimes_R R^X) \otimes_R R^X)$ to $R^{X \times X \times X}$ over any commutative semiring
   $R$ for finite $X$, together with the three leg-intertwining identities relating
   `YangBaxter.tensorLeg12`, `YangBaxter.tensorLeg23`, and `YangBaxter.tensorLeg13` on
   `YangBaxter.kashaevSergeevOp R s` to pullbacks along `YangBaxter.map12 s`, `YangBaxter.map23 s`,
   and `YangBaxter.map13 s`.
4. **Nontrivial separation witnesses**: finite nontrivial witnesses separating pentagon solutions,
   non-solutions, commutativity, and cocommutativity.

## Main definitions

- `PaperLib.PentagonEquation.pentagonMul`, `PaperLib.PentagonEquation.pentagonTheta`,
  `PaperLib.PentagonEquation.ofMulTheta`: coordinate operations and assembly for maps on
  $X \times X$.
- `PaperLib.PentagonEquation.ArePentagonIsomorphic`,
  `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic`: existential isomorphism relations on
  set-theoretic pentagon maps and multiplicative pentagon pairs.
- `PaperLib.PentagonEquation.commutingIdempotents`,
  `PaperLib.PentagonEquation.ofIdempotentEnd`, `PaperLib.PentagonEquation.idTheta`: constructive
  families of pentagon solutions.
- `PaperLib.PentagonEquation.funTensorThreeEquiv`: canonical threefold $R$-linear equivalence
  $((X \to R) \otimes_R (X \to R)) \otimes_R (X \to R) \simeq_R (X \times X \times X \to R)$
  over a commutative semiring $R$.

## Main results

- `PaperLib.PentagonEquation.isPentagonSolution_ofMulTheta_iff`,
  `PaperLib.PentagonEquation.toSemigroup_mul`: component characterization of pentagon solutions and
  compatibility with `YangBaxter.IsPentagonSolution.toSemigroup`.
- `PaperLib.PentagonEquation.ArePentagonIsomorphic.isPentagonSolution_iff`,
  `PaperLib.PentagonEquation.ArePentagonIsomorphic.isCommutative_iff`,
  `PaperLib.PentagonEquation.ArePentagonIsomorphic.isCocommutative_iff`,
  `PaperLib.PentagonEquation.isPentagonThetaIso_refl`,
  `PaperLib.PentagonEquation.IsPentagonThetaIso.trans`,
  `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic.isPentagonTheta_iff`,
  `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic.isNondegenerateTheta_iff`,
  `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic.isCommutative_pentagonMap_iff`,
  `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic.isCocommutative_pentagonMap_iff`:
  isomorphism equivalence relations and structural transport.
- `PaperLib.PentagonEquation.isPentagonSolution_commutingIdempotents`,
  `PaperLib.PentagonEquation.isPentagonSolution_commutingIdempotents_iff`,
  `PaperLib.PentagonEquation.isPentagonTheta_ofIdempotentEnd`,
  `PaperLib.PentagonEquation.isPentagonTheta_idTheta`,
  `PaperLib.PentagonEquation.isCocommutative_pentagonMap_idTheta`: constructive solution families.
- `PaperLib.PentagonEquation.funTensorThreeEquiv_tmul`,
  `PaperLib.PentagonEquation.funTensorThreeEquiv_tmul_left`,
  `PaperLib.PentagonEquation.funTensorThreeEquiv_tmul_right`,
  `PaperLib.PentagonEquation.funTensorThreeEquiv_comp_tensorLeg12`,
  `PaperLib.PentagonEquation.funTensorThreeEquiv_comp_tensorLeg23`,
  `PaperLib.PentagonEquation.funTensorThreeEquiv_comp_tensorLeg13`: threefold tensor isomorphism
  and Kashaev--Sergeev leg-intertwining laws over commutative semirings.
- `PaperLib.PentagonEquation.exists_nontrivial_not_isPentagonSolution`,
  `PaperLib.PentagonEquation.exists_nontrivial_isPentagonSolution`,
  `PaperLib.PentagonEquation.exists_nontrivial_cocommutative_not_commutative_pentagon`,
  `PaperLib.PentagonEquation.exists_nontrivial_commutative_not_cocommutative_pentagon`: concrete
  nontrivial separation witnesses.

## References

- Saad Baaj and Georges Skandalis, *Unitaires multiplicatifs et dualité pour les produits croisés
  de C\*-algèbres*, Annales scientifiques de l'École normale supérieure, 1993,
  doi:10.24033/asens.1677.
- Alfons Van Daele and S. Van Keer, *The Yang-Baxter and pentagon equation*, Compositio
  Mathematica, 1994.
- R. M. Kashaev and S. M. Sergeev, *On Pentagon, Ten-Term, and Tetrahedron Relations*,
  Communications in Mathematical Physics, 1998, doi:10.1007/s002200050391.
- G. Militaru, *Heisenberg double, pentagon equation, structure and classification of
  finite-dimensional Hopf algebras*, Journal of the London Mathematical Society, 2004,
  doi:10.1112/s0024610703004897.
- F. Catino, M. Mazzotta, and M. M. Miccoli, *Set-theoretical solutions of the pentagon equation
  on groups*, Communications in Algebra, 2019/2020, doi:10.1080/00927872.2019.1632331.
-/

namespace PaperLib.PentagonEquation

open scoped TensorProduct

public section

/-! ### Section 1: Component Operations and Semigroup Decomposition -/

section Components
variable {X : Type*}

/-- The first-coordinate binary operation $a \cdot_s b = (s(a, b))_1$ associated to a map
$s : X \times X \to X \times X$. -/
def pentagonMul (s : X × X → X × X) (a b : X) : X := (s (a, b)).1

@[simp, grind =]
lemma pentagonMul_apply (s : X × X → X × X) (a b : X) :
    pentagonMul s a b = (s (a, b)).1 := by rfl

/-- The second-coordinate map family $\theta_a(b) = (s(a, b))_2$ associated to a map
$s : X \times X \to X \times X$. -/
def pentagonTheta (s : X × X → X × X) (a b : X) : X := (s (a, b)).2

@[simp, grind =]
lemma pentagonTheta_apply (s : X × X → X × X) (a b : X) :
    pentagonTheta s a b = (s (a, b)).2 := by rfl

/-- Assemble a binary operation $m : X \to X \to X$ and a map family $\theta : X \to X \to X$
into $(a, b) \mapsto (m(a, b), \theta_a(b))$. -/
def ofMulTheta (m : X → X → X) (θ : X → X → X) : X × X → X × X := fun p ↦ (m p.1 p.2, θ p.1 p.2)

@[simp, grind =]
lemma ofMulTheta_apply (m : X → X → X) (θ : X → X → X) (a b : X) :
    ofMulTheta m θ (a, b) = (m a b, θ a b) := by rfl

@[simp, grind =]
lemma pentagonMul_ofMulTheta (m : X → X → X) (θ : X → X → X) :
    pentagonMul (ofMulTheta m θ) = m := by rfl

@[simp, grind =]
lemma pentagonTheta_ofMulTheta (m : X → X → X) (θ : X → X → X) :
    pentagonTheta (ofMulTheta m θ) = θ := by rfl

@[simp, grind =]
lemma ofMulTheta_pentagonMul_pentagonTheta (s : X × X → X × X) :
    ofMulTheta (pentagonMul s) (pentagonTheta s) = s :=
  funext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl

/-- Characterization of `YangBaxter.IsPentagonSolution` on `ofMulTheta m θ`. -/
theorem isPentagonSolution_ofMulTheta_iff (m : X → X → X) (θ : X → X → X) :
    YangBaxter.IsPentagonSolution (ofMulTheta m θ) ↔
      (∀ a b c : X, m (m a b) c = m a (m b c)) ∧
      (∀ a b c : X, m (θ a b) (θ (m a b) c) = θ a (m b c)) ∧
      (∀ a b c : X, θ (θ a b) (θ (m a b) c) = θ b c) :=
  YangBaxter.isPentagonSolution_iff_assoc_and_theta (ofMulTheta m θ)

/-- Multiplication in `hs.toSemigroup` agrees with `pentagonMul s`. -/
lemma toSemigroup_mul {s : X × X → X × X} (hs : YangBaxter.IsPentagonSolution s) (a b : X) :
    hs.toSemigroup.mul a b = pentagonMul s a b := by rfl

end Components

/-! ### Section 2: Isomorphisms and Constructive Families -/

section Isomorphisms
variable {X Y Z : Type*}

/-- Two set-theoretic maps $(X, s)$ and $(Y, t)$ are pentagon-isomorphic if there exists a
`YangBaxter.SolEquiv` between them. -/
def ArePentagonIsomorphic (s : X × X → X × X) (t : Y × Y → Y × Y) : Prop :=
  Nonempty (YangBaxter.SolEquiv s t)

lemma arePentagonIsomorphic_def (s : X × X → X × X) (t : Y × Y → Y × Y) :
    ArePentagonIsomorphic s t = Nonempty (YangBaxter.SolEquiv s t) := by rfl

@[grind =]
lemma arePentagonIsomorphic_iff (s : X × X → X × X) (t : Y × Y → Y × Y) :
    ArePentagonIsomorphic s t ↔ Nonempty (YangBaxter.SolEquiv s t) := Iff.rfl

/-- Reflexivity of `PaperLib.PentagonEquation.ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.refl (s : X × X → X × X) : ArePentagonIsomorphic s s :=
  ⟨YangBaxter.SolEquiv.refl s⟩

/-- Symmetry of `PaperLib.PentagonEquation.ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.symm {s : X × X → X × X} {t : Y × Y → Y × Y}
    (h : ArePentagonIsomorphic s t) : ArePentagonIsomorphic t s :=
  let ⟨e⟩ := h; ⟨YangBaxter.SolEquiv.symm e⟩

/-- Transitivity of `PaperLib.PentagonEquation.ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.trans {s : X × X → X × X} {t : Y × Y → Y × Y} {u : Z × Z → Z × Z}
    (h₁ : ArePentagonIsomorphic s t) (h₂ : ArePentagonIsomorphic t u) :
    ArePentagonIsomorphic s u :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Transport of `YangBaxter.IsPentagonSolution` along `ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.isPentagonSolution_iff {s : X × X → X × X} {t : Y × Y → Y × Y}
    (h : ArePentagonIsomorphic s t) :
    YangBaxter.IsPentagonSolution s ↔ YangBaxter.IsPentagonSolution t :=
  let ⟨e⟩ := h; e.isPentagonSolution_iff

/-- Transport of `YangBaxter.IsCommutative` along `ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.isCommutative_iff {s : X × X → X × X} {t : Y × Y → Y × Y}
    (h : ArePentagonIsomorphic s t) :
    YangBaxter.IsCommutative s ↔ YangBaxter.IsCommutative t :=
  let ⟨e⟩ := h; e.isCommutative_iff

/-- Transport of `YangBaxter.IsCocommutative` along `ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.isCocommutative_iff {s : X × X → X × X} {t : Y × Y → Y × Y}
    (h : ArePentagonIsomorphic s t) :
    YangBaxter.IsCocommutative s ↔ YangBaxter.IsCocommutative t :=
  let ⟨e⟩ := h; e.isCocommutative_iff

end Isomorphisms

section SemigroupIsomorphisms
variable {S T U : Type*} [Mul S] [Mul T] [Mul U]

/-- Reflexivity of `YangBaxter.IsPentagonThetaIso`. -/
theorem isPentagonThetaIso_refl (θ : S → S → S) :
    YangBaxter.IsPentagonThetaIso θ θ (MulEquiv.refl S) :=
  fun _ _ ↦ rfl

/-- Transitivity of `YangBaxter.IsPentagonThetaIso`. -/
theorem IsPentagonThetaIso.trans {θ : S → S → S} {η : T → T → T} {ζ : U → U → U}
    {ψ : S ≃* T} {φ : T ≃* U} (hψ : YangBaxter.IsPentagonThetaIso θ η ψ)
    (hφ : YangBaxter.IsPentagonThetaIso η ζ φ) :
    YangBaxter.IsPentagonThetaIso θ ζ (ψ.trans φ) := fun a b ↦ by
  simp only [MulEquiv.trans_apply]
  rw [hψ a b, hφ (ψ a) (ψ b)]

/-- Two multiplicative map families $(S, \theta)$ and $(T, \eta)$ are isomorphic if there exists a
multiplicative equivalence $\psi : S \simeq_* T$ satisfying
`YangBaxter.IsPentagonThetaIso θ η ψ`. -/
def AreSemigroupPentagonIsomorphic (θ : S → S → S) (η : T → T → T) : Prop :=
  ∃ ψ : S ≃* T, YangBaxter.IsPentagonThetaIso θ η ψ

lemma areSemigroupPentagonIsomorphic_def (θ : S → S → S) (η : T → T → T) :
    AreSemigroupPentagonIsomorphic θ η = ∃ ψ : S ≃* T, YangBaxter.IsPentagonThetaIso θ η ψ := by
  rfl

@[grind =]
lemma areSemigroupPentagonIsomorphic_iff (θ : S → S → S) (η : T → T → T) :
    AreSemigroupPentagonIsomorphic θ η ↔ ∃ ψ : S ≃* T, YangBaxter.IsPentagonThetaIso θ η ψ :=
  Iff.rfl

/-- Reflexivity of `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.refl (θ : S → S → S) :
    AreSemigroupPentagonIsomorphic θ θ :=
  ⟨MulEquiv.refl S, isPentagonThetaIso_refl θ⟩

/-- Symmetry of `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.symm {θ : S → S → S} {η : T → T → T}
    (h : AreSemigroupPentagonIsomorphic θ η) :
    AreSemigroupPentagonIsomorphic η θ :=
  let ⟨ψ, hψ⟩ := h; ⟨ψ.symm, hψ.symm⟩

/-- Transitivity of `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.trans {θ : S → S → S} {η : T → T → T} {ζ : U → U → U}
    (h₁ : AreSemigroupPentagonIsomorphic θ η) (h₂ : AreSemigroupPentagonIsomorphic η ζ) :
    AreSemigroupPentagonIsomorphic θ ζ :=
  let ⟨ψ, hψ⟩ := h₁; let ⟨φ, hφ⟩ := h₂; ⟨ψ.trans φ, IsPentagonThetaIso.trans hψ hφ⟩

/-- Every semigroup pentagon isomorphism induces an isomorphism of the associated set-theoretic
maps. -/
theorem AreSemigroupPentagonIsomorphic.arePentagonIsomorphic {θ : S → S → S} {η : T → T → T}
    (h : AreSemigroupPentagonIsomorphic θ η) :
    ArePentagonIsomorphic (YangBaxter.pentagonMap θ) (YangBaxter.pentagonMap η) :=
  let ⟨_, hψ⟩ := h; ⟨hψ.toSolEquiv⟩

/-- Transport of `YangBaxter.IsPentagonTheta` along `AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.isPentagonTheta_iff {θ : S → S → S} {η : T → T → T}
    (h : AreSemigroupPentagonIsomorphic θ η) :
    YangBaxter.IsPentagonTheta θ ↔ YangBaxter.IsPentagonTheta η :=
  let ⟨_, hψ⟩ := h; hψ.isPentagonTheta_iff

/-- Transport of `YangBaxter.IsNondegenerateTheta` along `AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.isNondegenerateTheta_iff {θ : S → S → S} {η : T → T → T}
    (h : AreSemigroupPentagonIsomorphic θ η) :
    YangBaxter.IsNondegenerateTheta θ ↔ YangBaxter.IsNondegenerateTheta η :=
  let ⟨_, hψ⟩ := h; hψ.isNondegenerateTheta_iff

/-- Transport of commutativity of `YangBaxter.pentagonMap` along
`AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.isCommutative_pentagonMap_iff {θ : S → S → S}
    {η : T → T → T} (h : AreSemigroupPentagonIsomorphic θ η) :
    YangBaxter.IsCommutative (YangBaxter.pentagonMap θ) ↔
      YangBaxter.IsCommutative (YangBaxter.pentagonMap η) :=
  let ⟨_, hψ⟩ := h; hψ.isCommutative_pentagonMap_iff

/-- Transport of cocommutativity of `YangBaxter.pentagonMap` along
`AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.isCocommutative_pentagonMap_iff {θ : S → S → S}
    {η : T → T → T} (h : AreSemigroupPentagonIsomorphic θ η) :
    YangBaxter.IsCocommutative (YangBaxter.pentagonMap θ) ↔
      YangBaxter.IsCocommutative (YangBaxter.pentagonMap η) :=
  let ⟨_, hψ⟩ := h; hψ.isCocommutative_pentagonMap_iff

end SemigroupIsomorphisms

section Families
variable {X : Type*}

/-- Militaru's Cartesian-component family $(a, b) \mapsto (f(a), g(b))$ for $f, g : X \to X$. -/
def commutingIdempotents (f g : X → X) : X × X → X × X := fun p ↦ (f p.1, g p.2)

@[simp, grind =]
lemma commutingIdempotents_apply (f g : X → X) (a b : X) :
    commutingIdempotents f g (a, b) = (f a, g b) := by rfl

/-- For any self-maps $f, g : X \to X$, `commutingIdempotents f g` is commutative. -/
theorem isCommutative_commutingIdempotents (f g : X → X) :
    YangBaxter.IsCommutative (commutingIdempotents f g) := by
  rw [YangBaxter.isCommutative_iff]; exact funext fun ⟨_, _, _⟩ ↦ rfl

/-- For any self-maps $f, g : X \to X$, `commutingIdempotents f g` is cocommutative. -/
theorem isCocommutative_commutingIdempotents (f g : X → X) :
    YangBaxter.IsCocommutative (commutingIdempotents f g) := by
  rw [YangBaxter.isCocommutative_iff]; exact funext fun ⟨_, _, _⟩ ↦ rfl

/-- Militaru's commuting-idempotents theorem: if $f, g : X \to X$ are commuting idempotent maps,
then $(a, b) \mapsto (f(a), g(b))$ is a set-theoretic solution of the pentagon equation. -/
theorem isPentagonSolution_commutingIdempotents {f g : X → X}
    (hf : ∀ x : X, f (f x) = f x) (hg : ∀ x : X, g (g x) = g x)
    (hfg : ∀ x : X, f (g x) = g (f x)) :
    YangBaxter.IsPentagonSolution (commutingIdempotents f g) := by
  rw [YangBaxter.isPentagonSolution_iff_forall]
  intro a b c
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
    commutingIdempotents_apply, hf, hg, hfg]

/-- On a nonempty type $X$, `commutingIdempotents f g` is a pentagon solution if and only if
$f$ and $g$ are commuting idempotent self-maps. -/
theorem isPentagonSolution_commutingIdempotents_iff [Nonempty X] (f g : X → X) :
    YangBaxter.IsPentagonSolution (commutingIdempotents f g) ↔
      (∀ x : X, f (f x) = f x) ∧ (∀ x : X, g (g x) = g x) ∧ (∀ x : X, f (g x) = g (f x)) := by
  refine ⟨fun hs ↦ ?_, fun ⟨hf, hg, hfg⟩ ↦ isPentagonSolution_commutingIdempotents hf hg hfg⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h := (YangBaxter.isPentagonSolution_iff_forall _).mp hs
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
    commutingIdempotents_apply, Prod.mk.injEq] at h
  exact ⟨fun x ↦ (h x x₀ x₀).1, fun x ↦ (h x₀ x₀ x).2.2, fun x ↦ (h x₀ x x₀).2.1⟩

/-- Semigroup map family $\theta_a(b) = \gamma(b)$ induced by a multiplicative endomorphism
$\gamma : S \to_{\mathrm{n}*} S$. -/
def ofIdempotentEnd {S : Type*} [Mul S] (γ : S →ₙ* S) : S → S → S := fun _ b ↦ γ b

@[simp, grind =]
lemma ofIdempotentEnd_apply {S : Type*} [Mul S] (γ : S →ₙ* S) (a b : S) :
    ofIdempotentEnd γ a b = γ b := by rfl

/-- Every idempotent multiplicative endomorphism $\gamma : S \to_{\mathrm{n}*} S$ satisfies
`YangBaxter.IsPentagonTheta` via `ofIdempotentEnd γ`. -/
theorem isPentagonTheta_ofIdempotentEnd {S : Type*} [Mul S] {γ : S →ₙ* S}
    (hγ : ∀ b : S, γ (γ b) = γ b) :
    YangBaxter.IsPentagonTheta (ofIdempotentEnd γ) :=
  ⟨fun _ b c ↦ (map_mul γ b c).symm, fun _ _ c ↦ hγ c⟩

/-- The constant-identity family $\theta_a(b) = b$ on $S$. -/
def idTheta (S : Type*) : S → S → S := fun _ b ↦ b

@[simp, grind =]
lemma idTheta_apply (a b : X) : idTheta X a b = b := by rfl

/-- On any semigroup $S$, `idTheta S` ($\theta_a(b) = b$) satisfies `YangBaxter.IsPentagonTheta`. -/
theorem isPentagonTheta_idTheta {S : Type*} [Semigroup S] :
    YangBaxter.IsPentagonTheta (idTheta S) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- On any semigroup $S$, the canonical solution `YangBaxter.pentagonMap (idTheta S)`
($s(a, b) = (a b, b)$) is cocommutative. -/
theorem isCocommutative_pentagonMap_idTheta {S : Type*} [Semigroup S] :
    YangBaxter.IsCocommutative (YangBaxter.pentagonMap (idTheta S)) :=
  (YangBaxter.isCocommutative_pentagonMap_iff (idTheta S)).mpr ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end Families

/-! ### Section 3: Three-Fold Tensor Isomorphism $\Phi_3$ and Leg-Intertwining Laws -/

section ThreeFoldIntertwining

private lemma tensorThree_ext {R U V W Z : Type*} [CommSemiring R]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid Z]
    [Module R U] [Module R V] [Module R W] [Module R Z]
    {φ ψ : ((U ⊗[R] V) ⊗[R] W) →ₗ[R] Z}
    (h : ∀ u v w, φ ((u ⊗ₜ[R] v) ⊗ₜ[R] w) = ψ ((u ⊗ₜ[R] v) ⊗ₜ[R] w)) :
    φ = ψ :=
  TensorProduct.ext (TensorProduct.ext (LinearMap.ext fun u ↦
    LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ h u v w))

/-- Canonical threefold $R$-linear equivalence
$((X \to R) \otimes_R (X \to R)) \otimes_R (X \to R) \simeq_R (X \times X \times X \to R)$
for a finite type $X$ over a commutative semiring $R$, sending $(f \otimes g) \otimes h$ to
$(a, b, c) \mapsto f(a)\, g(b)\, h(c)$. -/
def funTensorThreeEquiv (R X : Type*) [CommSemiring R] [Fintype X] [DecidableEq X] :
    (((X → R) ⊗[R] (X → R)) ⊗[R] (X → R)) ≃ₗ[R] (X × X × X → R) :=
  TensorProduct.congr (YangBaxter.funTensorEquiv R X) (LinearEquiv.refl R (X → R)) ≪≫ₗ
    YangBaxter.funProdTensorEquiv R (X × X) X ≪≫ₗ
    LinearEquiv.funCongrLeft R R (Equiv.prodAssoc X X X).symm

/-- Evaluation of `funTensorThreeEquiv` on a left-factored pure tensor `t ⊗ₜ[R] h`. -/
theorem funTensorThreeEquiv_tmul_left (R : Type*) [CommSemiring R] {X : Type*} [Fintype X]
    [DecidableEq X] (t : (X → R) ⊗[R] (X → R)) (h : X → R) (a b c : X) :
    funTensorThreeEquiv R X (t ⊗ₜ[R] h) (a, b, c) =
      YangBaxter.funTensorEquiv R X t (a, b) * h c := by
  simp only [funTensorThreeEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, YangBaxter.funProdTensorEquiv_tmul, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Equiv.prodAssoc_symm_apply]

/-- Value of `funTensorThreeEquiv` on a pure tensor `(f ⊗ₜ[R] g) ⊗ₜ[R] h`. -/
@[simp, grind =]
theorem funTensorThreeEquiv_tmul (R : Type*) [CommSemiring R] {X : Type*} [Fintype X]
    [DecidableEq X] (f g h : X → R) (a b c : X) :
    funTensorThreeEquiv R X ((f ⊗ₜ[R] g) ⊗ₜ[R] h) (a, b, c) = f a * g b * h c := by
  rw [funTensorThreeEquiv_tmul_left, YangBaxter.funTensorEquiv_tmul]

/-- Evaluation of `funTensorThreeEquiv` on an associated right-factored tensor
`α⁻¹ (f ⊗ₜ[R] t)`. -/
theorem funTensorThreeEquiv_tmul_right (R : Type*) [CommSemiring R] {X : Type*} [Fintype X]
    [DecidableEq X] (f : X → R) (t : (X → R) ⊗[R] (X → R)) (a b c : X) :
    funTensorThreeEquiv R X
        ((TensorProduct.assoc R (X → R) (X → R) (X → R)).symm (f ⊗ₜ[R] t)) (a, b, c) =
      f a * YangBaxter.funTensorEquiv R X t (b, c) := by
  induction t using TensorProduct.inductionOn with
  | tmul g h =>
    simp only [TensorProduct.assoc_symm_tmul, funTensorThreeEquiv_tmul,
      YangBaxter.funTensorEquiv_tmul, mul_assoc]
  | add t₁ t₂ ht₁ ht₂ =>
    simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, mul_add, ht₁, ht₂]

/-- Intertwining of `YangBaxter.tensorLeg12` on `YangBaxter.kashaevSergeevOp R s` with the
contravariant pullback along `YangBaxter.map12 s` across `funTensorThreeEquiv R X`. -/
theorem funTensorThreeEquiv_comp_tensorLeg12 (R : Type*) [CommSemiring R] {X : Type*}
    [Fintype X] [DecidableEq X] (s : X × X → X × X) :
    (funTensorThreeEquiv R X).toLinearMap ∘ₗ
        YangBaxter.tensorLeg12 (YangBaxter.kashaevSergeevOp R s) =
      LinearMap.funLeft R R (YangBaxter.map12 s) ∘ₗ (funTensorThreeEquiv R X).toLinearMap := by
  refine tensorThree_ext fun f g h ↦ funext fun ⟨a, b, c⟩ ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    YangBaxter.tensorLeg12_tmul, funTensorThreeEquiv_tmul_left,
    YangBaxter.funTensorEquiv_kashaevSergeevOp, YangBaxter.pullbackMap_apply,
    YangBaxter.funTensorEquiv_tmul, LinearMap.funLeft_apply, YangBaxter.map12_apply]

/-- Intertwining of `YangBaxter.tensorLeg23` on `YangBaxter.kashaevSergeevOp R s` with the
contravariant pullback along `YangBaxter.map23 s` across `funTensorThreeEquiv R X`. -/
theorem funTensorThreeEquiv_comp_tensorLeg23 (R : Type*) [CommSemiring R] {X : Type*}
    [Fintype X] [DecidableEq X] (s : X × X → X × X) :
    (funTensorThreeEquiv R X).toLinearMap ∘ₗ
        YangBaxter.tensorLeg23 (YangBaxter.kashaevSergeevOp R s) =
      LinearMap.funLeft R R (YangBaxter.map23 s) ∘ₗ (funTensorThreeEquiv R X).toLinearMap := by
  refine tensorThree_ext fun f g h ↦ funext fun ⟨a, b, c⟩ ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    YangBaxter.tensorLeg23_tmul, funTensorThreeEquiv_tmul_right,
    YangBaxter.funTensorEquiv_kashaevSergeevOp, YangBaxter.pullbackMap_apply,
    YangBaxter.funTensorEquiv_tmul, LinearMap.funLeft_apply, funTensorThreeEquiv_tmul,
    YangBaxter.map23_apply, mul_assoc]

private lemma funTensorThreeEquiv_comp_tensorSwap23 (R X : Type*) [CommSemiring R] [Fintype X]
    [DecidableEq X] :
    (funTensorThreeEquiv R X).toLinearMap ∘ₗ (YangBaxter.tensorSwap23 R (X → R)).toLinearMap =
      LinearMap.funLeft R R (Prod.map id Prod.swap) ∘ₗ (funTensorThreeEquiv R X).toLinearMap := by
  refine tensorThree_ext fun f g h ↦ funext fun ⟨a, b, c⟩ ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    YangBaxter.tensorSwap23_tmul, funTensorThreeEquiv_tmul, LinearMap.funLeft_apply,
    Prod.map_apply, id_eq, Prod.swap_prod_mk, mul_right_comm]

/-- Intertwining of `YangBaxter.tensorLeg13` on `YangBaxter.kashaevSergeevOp R s` with the
contravariant pullback along `YangBaxter.map13 s` across `funTensorThreeEquiv R X`. -/
theorem funTensorThreeEquiv_comp_tensorLeg13 (R : Type*) [CommSemiring R] {X : Type*}
    [Fintype X] [DecidableEq X] (s : X × X → X × X) :
    (funTensorThreeEquiv R X).toLinearMap ∘ₗ
        YangBaxter.tensorLeg13 (YangBaxter.kashaevSergeevOp R s) =
      LinearMap.funLeft R R (YangBaxter.map13 s) ∘ₗ (funTensorThreeEquiv R X).toLinearMap := by
  let Φ := (funTensorThreeEquiv R X).toLinearMap
  let σ := (YangBaxter.tensorSwap23 R (X → R)).toLinearMap
  calc Φ ∘ₗ YangBaxter.tensorLeg13 (YangBaxter.kashaevSergeevOp R s)
      = ((Φ ∘ₗ σ) ∘ₗ YangBaxter.tensorLeg12 (YangBaxter.kashaevSergeevOp R s)) ∘ₗ σ := by
          rw [YangBaxter.tensorLeg13_def]; rfl
    _ = (LinearMap.funLeft R R (Prod.map id Prod.swap) ∘ₗ
          (Φ ∘ₗ YangBaxter.tensorLeg12 (YangBaxter.kashaevSergeevOp R s))) ∘ₗ σ := by
          rw [funTensorThreeEquiv_comp_tensorSwap23 R X]; rfl
    _ = LinearMap.funLeft R R (Prod.map id Prod.swap) ∘ₗ
          LinearMap.funLeft R R (YangBaxter.map12 s) ∘ₗ (Φ ∘ₗ σ) := by
          rw [funTensorThreeEquiv_comp_tensorLeg12 R s]; rfl
    _ = (LinearMap.funLeft R R (Prod.map id Prod.swap) ∘ₗ
          LinearMap.funLeft R R (YangBaxter.map12 s) ∘ₗ
          LinearMap.funLeft R R (Prod.map id Prod.swap)) ∘ₗ Φ := by
          rw [funTensorThreeEquiv_comp_tensorSwap23 R X]; rfl
    _ = LinearMap.funLeft R R (YangBaxter.map13 s) ∘ₗ Φ := by
          rw [← LinearMap.funLeft_comp, ← LinearMap.funLeft_comp, Function.comp_assoc,
            ← YangBaxter.map13_eq_swap_comp]

end ThreeFoldIntertwining

/-! ### Section 4: Concrete Nontrivial Separation Witnesses -/

section Witnesses

/-- Explicit nontrivial witness (`Bool`) of a map that is not a pentagon solution. -/
theorem exists_nontrivial_not_isPentagonSolution :
    ∃ (X : Type) (_ : Nontrivial X) (s : X × X → X × X), ¬ YangBaxter.IsPentagonSolution s :=
  ⟨Bool, inferInstance, Prod.swap, YangBaxter.not_isPentagonSolution_swap⟩

/-- Explicit nontrivial witness (`Fin 3`) of a non-identity pentagon solution that is both
commutative and cocommutative. -/
theorem exists_nontrivial_isPentagonSolution :
    ∃ (X : Type) (_ : Nontrivial X) (s : X × X → X × X),
      YangBaxter.IsPentagonSolution s ∧ s ≠ id ∧
        YangBaxter.IsCommutative s ∧ YangBaxter.IsCocommutative s := by
  refine ⟨Fin 3, inferInstance, commutingIdempotents id (fun _ ↦ 0),
    isPentagonSolution_commutingIdempotents (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), ?_,
    isCommutative_commutingIdempotents _ _, isCocommutative_commutingIdempotents _ _⟩
  intro hid
  have h01 := congr_arg Prod.snd (congr_fun hid (0, 1))
  simp only [commutingIdempotents_apply, id_eq] at h01
  exact Fin.zero_ne_one h01

/-- Explicit nontrivial semigroup witness (`Equiv.Perm (Fin 3)`) of a cocommutative pentagon
solution that is not commutative. -/
theorem exists_nontrivial_cocommutative_not_commutative_pentagon :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S) (θ : S → S → S),
      YangBaxter.IsPentagonTheta θ ∧ YangBaxter.IsCocommutative (YangBaxter.pentagonMap θ) ∧
        ¬ YangBaxter.IsCommutative (YangBaxter.pentagonMap θ) := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, idTheta (Equiv.Perm (Fin 3)),
    isPentagonTheta_idTheta, isCocommutative_pentagonMap_idTheta, ?_⟩
  rw [YangBaxter.isCommutative_pentagonMap_iff]
  rintro ⟨h1, _⟩
  have hc := h1 1 (Equiv.swap 0 1) (Equiv.swap 1 2)
  have h0 : ((1 * Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) 0 = 2 := by
    simp only [one_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    decide
  have h2 : ((1 * Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) 0 = 1 := by
    simp only [one_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    decide
  have heq : (2 : Fin 3) = 1 := h0.symm.trans ((Equiv.congr_fun hc 0).trans h2)
  exact absurd heq (by decide)

/-- Explicit nontrivial semigroup witness (`Multiplicative (ZMod 3)`) of a commutative pentagon
solution that is not cocommutative. -/
theorem exists_nontrivial_commutative_not_cocommutative_pentagon :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S) (θ : S → S → S),
      YangBaxter.IsPentagonTheta θ ∧ YangBaxter.IsCommutative (YangBaxter.pentagonMap θ) ∧
        ¬ YangBaxter.IsCocommutative (YangBaxter.pentagonMap θ) := by
  let S := Multiplicative (ZMod 3)
  let γ : S →ₙ* S := ⟨fun _ ↦ 1, fun _ _ ↦ (mul_one 1).symm⟩
  have hnt : Nontrivial S :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by
      have h' : (0 : ZMod 3) = 1 := Multiplicative.ofAdd.injective h
      exact absurd h' (by decide)⟩⟩
  refine ⟨S, inferInstance, hnt, ofIdempotentEnd γ,
    isPentagonTheta_ofIdempotentEnd (fun _ ↦ rfl), ?_, ?_⟩
  · rw [YangBaxter.isCommutative_pentagonMap_iff]
    exact ⟨fun a b c ↦ mul_right_comm a c b, fun _ _ ↦ rfl⟩
  · rw [YangBaxter.isCocommutative_pentagonMap_iff]
    rintro ⟨h1, _⟩
    have hc := h1 1 1 (Multiplicative.ofAdd 1)
    simp only [ofIdempotentEnd_apply, γ, MulHom.coe_mk, one_mul] at hc
    have h01 : (0 : ZMod 3) = 1 := Multiplicative.ofAdd.injective hc
    exact absurd h01 (by decide)

end Witnesses

end

end PaperLib.PentagonEquation
