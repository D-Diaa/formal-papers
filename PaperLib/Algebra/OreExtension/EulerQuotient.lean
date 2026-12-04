module

public import PaperLib.Algebra.OreExtension.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

import PaperLib.Algebra.OreExtension.SigmaDerivation

/-!
# Euler Quotients and Restriction of Scalars for Differential Ore Extensions

This module develops the theory of Euler-type monic degree-`1` elements, adjoint-invariant left
ideals, induced left Ore-module actions, and the exact forgetting-`X` quotient isomorphism for a
differential Ore extension `OreExtension (AlgHom.id k R) δ` (`R[X; δ]`) over an associative
`k`-algebra `R` (`[CommSemiring k] [Ring R] [Algebra k R]`):

1. **Euler-type monic degree-`1` elements (`eulerElem`, `eulerElem_mul_C_sub_C_mul_eulerElem`)**:
   for `e₀ : R`, `eulerElem δ e₀ := X + C e₀` is monic of degree `1` (over nontrivial `R`) and
   satisfies the exact commutator identity
   `eulerElem δ e₀ * C a - C a * eulerElem δ e₀ = C (δ a + e₀ * a - a * e₀)` as well as
   `X * C a = C a * eulerElem δ e₀ + C (δ a - a * e₀)`.
2. **Adjoint-invariant left ideals (`IsAdInvariantLeftIdeal`,
   `isAdInvariantLeftIdeal_iff_commutator`, `isAdInvariantLeftIdeal_span_iff_commutator`)**:
   a left ideal `I : Submodule R R` is adjoint-invariant with respect to `(δ, e₀)` if
   `∀ a ∈ I, δ a - a * e₀ ∈ I` (equivalently `∀ a ∈ I, δ a + e₀ * a - a * e₀ ∈ I`). Adjoint
   invariance is closed under `⊥`, `⊤`, `⊓`, `⊔`, `sInf`, and `sSup`, and can be checked on any
   left-ideal generating set `S`.
3. **Induced left `OreExtension`-module structure on `R ⧸ I` (`eulerAction`,
   `eulerActionAlgHom`)**:
   when `hI : IsAdInvariantLeftIdeal δ e₀ I`, the `k`-linear operator
   `eulerAction hI : (R ⧸ I) →ₗ[k] (R ⧸ I)` sending `I.mkQ r ↦ I.mkQ (δ r - r * e₀)` satisfies the
   Ore Leibniz law `eulerAction hI (a • m) = a • eulerAction hI m + δ a • m`. By
   `TauCeti.OreExtension.liftAlgHom`, it lifts to a canonical `k`-algebra homomorphism
   `eulerActionAlgHom hI : OreExtension (AlgHom.id k R) δ →ₐ[k] Module.End k (R ⧸ I)` extending
   left `R`-multiplication via `C` and annihilating `I.mkQ 1` under `eulerElem δ e₀`.
4. **Exact forgetting-`X` quotient isomorphism (`extendedIdeal`, `quotientMapToExtended`,
   `forQuotientEquiv`, `quotientMapToExtended_injective_iff`)**:
   letting `extendedIdeal δ e₀ I` be the left ideal of `OreExtension (AlgHom.id k R) δ` generated
   by `(C '' (I : Set R)) ∪ {eulerElem δ e₀}`, the constant map `C` induces a surjective left
   `R`-linear map `quotientMapToExtended δ e₀ I : (R ⧸ I) →ₗ[R] (OreExtension (AlgHom.id k R) δ ⧸
   extendedIdeal δ e₀ I)` for every left ideal `I`. Moreover, `C (δ a - a * e₀) ∈ extendedIdeal δ
   e₀ I` for every `a ∈ I`, so `quotientMapToExtended δ e₀ I` is injective (and hence bijective) if
   and only if `IsAdInvariantLeftIdeal δ e₀ I`. Under this condition, `forQuotientEquiv hI` gives
   the explicit `R`-linear isomorphism whose inverse sends `C r ↦ I.mkQ r`, `X ↦ I.mkQ (-e₀)`,
   `C r * X ↦ I.mkQ (-r * e₀)`, and `eulerElem δ e₀ ↦ 0`.
5. **Nontrivial positive and negative witnesses
   (`exists_isAdInvariantLeftIdeal_and_nontrivial_quotient_rat_poly`,
   `exists_not_isAdInvariantLeftIdeal_rat_poly`)**:
   on `Polynomial ℚ` with `I = Submodule.span (Polynomial ℚ) {Polynomial.X}`, the Euler derivation
   `X * d/dX` satisfies adjoint invariance for every `e₀` and yields a nontrivial quotient
   isomorphism, whereas standard differentiation `d/dX` with `e₀ = 0` fails adjoint invariance and
   collapses `extendedIdeal` to `⊤`.

## Main declarations

- `TauCeti.OreExtension.instIsScalarTowerCoeff`: left scalar tower
  `IsScalarTower R (OreExtension σ δ) (OreExtension σ δ)` compatible with `a • p = C a * p`.
- `TauCeti.OreExtension.eulerElem`, `TauCeti.OreExtension.eulerElem_mul_C_sub_C_mul_eulerElem`:
  the monic degree-`1` Euler element `X + C e₀` and its commutator formula with constants.
- `TauCeti.OreExtension.IsAdInvariantLeftIdeal`,
  `TauCeti.OreExtension.isAdInvariantLeftIdeal_iff_commutator`,
  `TauCeti.OreExtension.isAdInvariantLeftIdeal_span_iff_commutator`,
  `TauCeti.OreExtension.isAdInvariantLeftIdeal_of_eq_span`:
  adjoint invariance for left ideals, lattice closure, and generator criterion.
- `TauCeti.OreExtension.eulerAction`, `TauCeti.OreExtension.eulerAction_smul`,
  `TauCeti.OreExtension.eulerActionAlgHom`,
  `TauCeti.OreExtension.eulerActionAlgHom_eulerElem_mkQ_one`:
  the induced `k`-linear Ore action and `k`-algebra representation on `R ⧸ I`.
- `TauCeti.OreExtension.extendedIdeal`, `TauCeti.OreExtension.quotientMapToExtended`,
  `TauCeti.OreExtension.quotientMapToExtended_surjective`,
  `TauCeti.OreExtension.forQuotientEquiv`, `TauCeti.OreExtension.C_sub_mul_mem_extendedIdeal`,
  `TauCeti.OreExtension.quotientMapToExtended_injective_iff`,
  `TauCeti.OreExtension.quotientMapToExtended_bijective_iff`:
  the extended left ideal, forgetting-`X` `R`-linear isomorphism, and exact injectivity criterion.
- `TauCeti.OreExtension.exists_isAdInvariantLeftIdeal_and_nontrivial_quotient_rat_poly`,
  `TauCeti.OreExtension.exists_not_isAdInvariantLeftIdeal_rat_poly`:
  nontrivial positive and negative witnesses on `Polynomial ℚ`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.OreExtension

/-! ### 1. Scalar tower for restricted coefficient actions -/

section ScalarTower

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Left multiplication by constants `a • p = C a * p` is associative with multiplication in
`OreExtension σ δ`, providing the scalar tower needed to restrict scalars from `OreExtension σ δ`
to `R` on quotients by left ideals. -/
instance instIsScalarTowerCoeff :
    IsScalarTower R (OreExtension σ δ) (OreExtension σ δ) where
  smul_assoc a p q := by
    change (a • p) * q = a • (p * q)
    rw [smul_eq_C_mul, smul_eq_C_mul, mul_assoc]

end ScalarTower

/-! ### 2. Euler-type monic degree-1 elements -/

section EulerElemSemiring

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]

/-- The Euler-type monic degree-`1` element `X + C e₀` in the differential Ore extension
`OreExtension (AlgHom.id k R) δ`. -/
def eulerElem (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) :
    OreExtension (AlgHom.id k R) δ :=
  X + C e₀

/-- Definitional unfolding of `eulerElem`. -/
theorem eulerElem_def (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) :
    eulerElem δ e₀ = X + C e₀ :=
  rfl

@[simp, grind =]
theorem eulerElem_zero (δ : SigmaDerivation (AlgHom.id k R)) :
    eulerElem δ (0 : R) = X := by
  rw [eulerElem_def, map_zero, add_zero]

@[simp, grind =]
theorem coeff_eulerElem_zero (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) :
    coeff (eulerElem δ e₀) 0 = e₀ := by
  simp [eulerElem_def]

@[simp, grind =]
theorem coeff_eulerElem_one (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) :
    coeff (eulerElem δ e₀) 1 = 1 := by
  simp [eulerElem_def]

@[simp, grind =]
theorem coeff_eulerElem_add_two (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) (n : ℕ) :
    coeff (eulerElem δ e₀) (n + 2) = 0 := by
  simp [eulerElem_def]

@[simp, grind =]
theorem natDegree_eulerElem [Nontrivial R] (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) :
    natDegree (eulerElem δ e₀) = 1 := by
  apply le_antisymm
  · refine natDegree_le_iff.mpr fun i hi ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    exact coeff_eulerElem_add_two δ e₀ m
  · exact le_natDegree_of_ne_zero (by simp)

@[simp, grind =]
theorem leadingCoeff_eulerElem (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) :
    leadingCoeff (eulerElem δ e₀) = 1 := by
  by_cases h : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h.symm
    exact Subsingleton.elim _ _
  · have : Nontrivial R := ⟨1, 0, h⟩
    rw [leadingCoeff_def, natDegree_eulerElem, coeff_eulerElem_one]

/-- Over a nontrivial coefficient semiring, every Euler element `X + C e₀` is nonzero. -/
theorem eulerElem_ne_zero [Nontrivial R] (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) :
    eulerElem δ e₀ ≠ 0 := by
  intro h
  have h1 : coeff (eulerElem δ e₀) 1 = coeff (0 : OreExtension (AlgHom.id k R) δ) 1 :=
    congrArg (fun p ↦ coeff p 1) h
  simp at h1

@[simp, grind =]
theorem eval₂_eulerElem {S : Type*} [Semiring S] (f : R →+* S) (x : S)
    (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) :
    eval₂ (σ := AlgHom.id k R) (δ := δ) f x (eulerElem δ e₀) = x + f e₀ := by
  rw [eulerElem_def, map_add, X_eq_monomial, ← monomial_zero_left, eval₂_monomial, eval₂_monomial,
    map_one, one_mul, pow_one, pow_zero, mul_one]

@[simp, grind =]
theorem lift_eulerElem {S : Type*} [Semiring S] (f : R →+* S) (x : S)
    {δ : SigmaDerivation (AlgHom.id k R)}
    (h : ∀ a, x * f a = f ((AlgHom.id k R) a) * x + f (δ a)) (e₀ : R) :
    lift f x h (eulerElem δ e₀) = x + f e₀ := by
  rw [eulerElem_def, map_add, lift_X, lift_C]

@[simp, grind =]
theorem liftAlgHom_eulerElem {S : Type*} [Semiring S] [Algebra k S] (f : R →ₐ[k] S) (x : S)
    {δ : SigmaDerivation (AlgHom.id k R)}
    (h : ∀ a, x * f a = f ((AlgHom.id k R) a) * x + f (δ a)) (e₀ : R) :
    liftAlgHom f x h (eulerElem δ e₀) = x + f e₀ := by
  rw [eulerElem_def, map_add, liftAlgHom_X, liftAlgHom_C]

/-- Right multiplication of `eulerElem δ e₀` by a constant `C a` over a semiring. -/
theorem eulerElem_mul_C (δ : SigmaDerivation (AlgHom.id k R)) (e₀ a : R) :
    eulerElem δ e₀ * C a = C a * X + C (δ a + e₀ * a) := by
  rw [eulerElem_def, add_mul, X_mul_C_id, ← C_mul, add_assoc, ← map_add]

end EulerElemSemiring

section EulerElemRing

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- **Commutator formula for an Euler element**:
`eulerElem δ e₀ * C a - C a * eulerElem δ e₀ = C (δ a + e₀ * a - a * e₀)`. -/
theorem eulerElem_mul_C_sub_C_mul_eulerElem (δ : SigmaDerivation (AlgHom.id k R)) (e₀ a : R) :
    eulerElem δ e₀ * C a - C a * eulerElem δ e₀ = C (δ a + e₀ * a - a * e₀) := by
  rw [eulerElem_mul_C, eulerElem_def, mul_add, ← C_mul, add_sub_add_left_eq_sub, ← map_sub]

/-- Commutation of `eulerElem δ e₀` past a constant `C a`:
`eulerElem δ e₀ * C a = C a * eulerElem δ e₀ + C (δ a + e₀ * a - a * e₀)`. -/
theorem eulerElem_mul_C_eq_C_mul_eulerElem_add (δ : SigmaDerivation (AlgHom.id k R)) (e₀ a : R) :
    eulerElem δ e₀ * C a = C a * eulerElem δ e₀ + C (δ a + e₀ * a - a * e₀) := by
  rw [← eulerElem_mul_C_sub_C_mul_eulerElem, add_sub_cancel]

/-- Expressing `X * C a` in terms of `C a * eulerElem δ e₀`:
`X * C a = C a * eulerElem δ e₀ + C (δ a - a * e₀)`. -/
theorem X_mul_C_eq_C_mul_eulerElem_add (δ : SigmaDerivation (AlgHom.id k R)) (e₀ a : R) :
    (X : OreExtension (AlgHom.id k R) δ) * C a = C a * eulerElem δ e₀ + C (δ a - a * e₀) := by
  rw [eulerElem_def, mul_add, ← C_mul, add_assoc, ← map_add, add_sub_cancel, X_mul_C_id]

end EulerElemRing

/-! ### 3. Adjoint-invariant left ideals -/

section AdInvariantLeftIdeal

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- A left ideal `I : Submodule R R` is adjoint-invariant with respect to `(δ, e₀)` when
`δ a - a * e₀ ∈ I` for every `a ∈ I`. -/
def IsAdInvariantLeftIdeal (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    (I : Submodule R R) : Prop :=
  ∀ a ∈ I, δ a - a * e₀ ∈ I

/-- Definitional characterization of `IsAdInvariantLeftIdeal`. -/
theorem isAdInvariantLeftIdeal_def (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    (I : Submodule R R) :
    IsAdInvariantLeftIdeal δ e₀ I ↔ ∀ a ∈ I, δ a - a * e₀ ∈ I :=
  Iff.rfl

/-- Since `I` is a left ideal (`e₀ * a ∈ I` whenever `a ∈ I`), adjoint invariance is equivalent to
invariance under the commutator operator `a ↦ δ a + e₀ * a - a * e₀`. -/
theorem isAdInvariantLeftIdeal_iff_commutator (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    (I : Submodule R R) :
    IsAdInvariantLeftIdeal δ e₀ I ↔ ∀ a ∈ I, δ a + e₀ * a - a * e₀ ∈ I := by
  constructor
  · intro hI a ha
    have h1 : δ a - a * e₀ ∈ I := hI a ha
    have h2 : e₀ * a ∈ I := I.smul_mem e₀ ha
    have hsum : (δ a - a * e₀) + e₀ * a = δ a + e₀ * a - a * e₀ := by abel
    rw [← hsum]
    exact I.add_mem h1 h2
  · intro hI a ha
    have h1 : δ a + e₀ * a - a * e₀ ∈ I := hI a ha
    have h2 : e₀ * a ∈ I := I.smul_mem e₀ ha
    have hdiff : (δ a + e₀ * a - a * e₀) - e₀ * a = δ a - a * e₀ := by abel
    rw [← hdiff]
    exact I.sub_mem h1 h2

/-- When `e₀ = 0`, adjoint invariance reduces to `δ`-invariance of the left ideal `I`. -/
theorem isAdInvariantLeftIdeal_zero_iff (δ : SigmaDerivation (AlgHom.id k R))
    (I : Submodule R R) :
    IsAdInvariantLeftIdeal δ 0 I ↔ ∀ a ∈ I, δ a ∈ I := by
  simp [isAdInvariantLeftIdeal_def]

/-- When `δ = 0`, adjoint invariance reduces to stability of `I` under right multiplication by
`e₀`. -/
theorem isAdInvariantLeftIdeal_zero_deriv_iff (e₀ : R) (I : Submodule R R) :
    IsAdInvariantLeftIdeal (0 : SigmaDerivation (AlgHom.id k R)) e₀ I ↔
      ∀ a ∈ I, a * e₀ ∈ I := by
  simp only [isAdInvariantLeftIdeal_def, SigmaDerivation.zero_apply, zero_sub, neg_mem_iff]

@[simp]
theorem isAdInvariantLeftIdeal_bot (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) :
    IsAdInvariantLeftIdeal δ e₀ (⊥ : Submodule R R) := by
  intro a ha
  rw [Submodule.mem_bot] at ha ⊢
  simp [ha]

@[simp]
theorem isAdInvariantLeftIdeal_top (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) :
    IsAdInvariantLeftIdeal δ e₀ (⊤ : Submodule R R) :=
  fun _ _ ↦ Submodule.mem_top

/-- The intersection of two adjoint-invariant left ideals is adjoint-invariant. -/
theorem IsAdInvariantLeftIdeal.inf {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I J : Submodule R R}
    (hI : IsAdInvariantLeftIdeal δ e₀ I) (hJ : IsAdInvariantLeftIdeal δ e₀ J) :
    IsAdInvariantLeftIdeal δ e₀ (I ⊓ J) :=
  fun a ⟨haI, haJ⟩ ↦ ⟨hI a haI, hJ a haJ⟩

/-- The sum of two adjoint-invariant left ideals is adjoint-invariant. -/
theorem IsAdInvariantLeftIdeal.sup {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I J : Submodule R R}
    (hI : IsAdInvariantLeftIdeal δ e₀ I) (hJ : IsAdInvariantLeftIdeal δ e₀ J) :
    IsAdInvariantLeftIdeal δ e₀ (I ⊔ J) := by
  intro c hc
  rcases Submodule.mem_sup.mp hc with ⟨a, ha, b, hb, rfl⟩
  have hrew : δ (a + b) - (a + b) * e₀ = (δ a - a * e₀) + (δ b - b * e₀) := by
    rw [map_add, add_mul]
    abel
  rw [hrew]
  exact Submodule.add_mem_sup (hI a ha) (hJ b hb)

/-- An arbitrary intersection of adjoint-invariant left ideals is adjoint-invariant. -/
theorem isAdInvariantLeftIdeal_sInf {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {S : Set (Submodule R R)} (hS : ∀ I ∈ S, IsAdInvariantLeftIdeal δ e₀ I) :
    IsAdInvariantLeftIdeal δ e₀ (sInf S) := by
  intro a ha
  rw [Submodule.mem_sInf] at ha ⊢
  exact fun I hI ↦ hS I hI a (ha I hI)

/-- **Generator criterion for adjoint invariance**: the left ideal `Submodule.span R S` is
adjoint-invariant with respect to `(δ, e₀)` if and only if `δ s - s * e₀ ∈ Submodule.span R S` for
every generator `s ∈ S`. -/
theorem isAdInvariantLeftIdeal_span_iff (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    (S : Set R) :
    IsAdInvariantLeftIdeal δ e₀ (Submodule.span R S) ↔
      ∀ s ∈ S, δ s - s * e₀ ∈ Submodule.span R S := by
  constructor
  · intro h s hs
    exact h s (Submodule.subset_span hs)
  · intro h a ha
    refine Submodule.span_induction (p := fun x _ ↦ δ x - x * e₀ ∈ Submodule.span R S)
      (fun s hs ↦ h s hs) ?_ ?_ ?_ ha
    · simp
    · intro x y _ _ ihx ihy
      have hrew : δ (x + y) - (x + y) * e₀ = (δ x - x * e₀) + (δ y - y * e₀) := by
        rw [map_add, add_mul]
        abel
      rw [hrew]
      exact Submodule.add_mem _ ihx ihy
    · intro r x hx ihx
      have hrew : δ (r • x) - (r • x) * e₀ = r • (δ x - x * e₀) + (δ r) • x := by
        simp only [smul_eq_mul, δ.leibniz, AlgHom.id_apply, mul_sub, mul_assoc]
        abel
      rw [hrew]
      exact Submodule.add_mem _ (Submodule.smul_mem _ r ihx) (Submodule.smul_mem _ (δ r) hx)

/-- **Commutator generator criterion for adjoint invariance**: `Submodule.span R S` is
adjoint-invariant if and only if `δ s + e₀ * s - s * e₀ ∈ Submodule.span R S` for every `s ∈ S`. -/
theorem isAdInvariantLeftIdeal_span_iff_commutator (δ : SigmaDerivation (AlgHom.id k R))
    (e₀ : R) (S : Set R) :
    IsAdInvariantLeftIdeal δ e₀ (Submodule.span R S) ↔
      ∀ s ∈ S, δ s + e₀ * s - s * e₀ ∈ Submodule.span R S := by
  rw [isAdInvariantLeftIdeal_span_iff]
  refine forall₂_congr fun s hs ↦ ?_
  have hmem : e₀ * s ∈ Submodule.span R S := Submodule.smul_mem _ e₀ (Submodule.subset_span hs)
  constructor
  · intro h
    have hsum : (δ s - s * e₀) + e₀ * s = δ s + e₀ * s - s * e₀ := by abel
    rw [← hsum]
    exact Submodule.add_mem _ h hmem
  · intro h
    have hdiff : (δ s + e₀ * s - s * e₀) - e₀ * s = δ s - s * e₀ := by abel
    rw [← hdiff]
    exact Submodule.sub_mem _ h hmem

/-- If `I = Submodule.span R S` and every generator `s ∈ S` satisfies
`δ s + e₀ * s - s * e₀ ∈ I`, then `I` is adjoint-invariant with respect to `(δ, e₀)`. -/
theorem isAdInvariantLeftIdeal_of_eq_span {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} {S : Set R} (hI : I = Submodule.span R S)
    (hS : ∀ s ∈ S, δ s + e₀ * s - s * e₀ ∈ I) :
    IsAdInvariantLeftIdeal δ e₀ I := by
  subst hI
  exact (isAdInvariantLeftIdeal_span_iff_commutator δ e₀ S).mpr hS

/-- An arbitrary supremum of adjoint-invariant left ideals is adjoint-invariant. -/
theorem isAdInvariantLeftIdeal_sSup {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {S : Set (Submodule R R)} (hS : ∀ I ∈ S, IsAdInvariantLeftIdeal δ e₀ I) :
    IsAdInvariantLeftIdeal δ e₀ (sSup S) := by
  have hspan : sSup S = Submodule.span R (⋃ I ∈ S, (I : Set R)) := by
    rw [Submodule.span_biUnion, sSup_eq_iSup]
  rw [hspan, isAdInvariantLeftIdeal_span_iff]
  intro s hs
  rcases Set.mem_iUnion₂.mp hs with ⟨I, hIS, hsI⟩
  exact Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨I, hIS, hS I hIS s hsI⟩)

end AdInvariantLeftIdeal

/-! ### 4. Induced left `OreExtension`-module structure on `R ⧸ I` -/

section EulerAction

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R} {I : Submodule R R}

/-- The `k`-linear operator on `R ⧸ I` induced by `r ↦ δ r - r * e₀` whenever `I` is
adjoint-invariant with respect to `(δ, e₀)`. -/
def eulerAction (hI : IsAdInvariantLeftIdeal δ e₀ I) : (R ⧸ I) →ₗ[k] (R ⧸ I) where
  toFun x := Quotient.liftOn' x (fun r ↦ Submodule.Quotient.mk (δ r - r * e₀)) fun r₁ r₂ h ↦ by
    have hmem : r₁ - r₂ ∈ I := I.quotientRel_def.mp h
    rw [Submodule.Quotient.eq]
    have hsub : (δ r₁ - r₁ * e₀) - (δ r₂ - r₂ * e₀) = δ (r₁ - r₂) - (r₁ - r₂) * e₀ := by
      rw [map_sub, sub_mul]
      abel
    rw [hsub]
    exact hI (r₁ - r₂) hmem
  map_add' x y := by
    induction x using Submodule.Quotient.induction_on with | _ r₁ =>
    induction y using Submodule.Quotient.induction_on with | _ r₂ =>
    change Submodule.Quotient.mk (δ (r₁ + r₂) - (r₁ + r₂) * e₀) =
      Submodule.Quotient.mk (δ r₁ - r₁ * e₀) + Submodule.Quotient.mk (δ r₂ - r₂ * e₀)
    rw [← Submodule.Quotient.mk_add, map_add, add_mul]
    congr 1
    abel
  map_smul' c x := by
    induction x using Submodule.Quotient.induction_on with | _ r =>
    change Submodule.Quotient.mk (δ (c • r) - (c • r) * e₀) =
      c • Submodule.Quotient.mk (δ r - r * e₀)
    rw [map_smul, smul_mul_assoc, ← smul_sub, Submodule.Quotient.mk_smul]

@[simp, grind =]
theorem eulerAction_mk (hI : IsAdInvariantLeftIdeal δ e₀ I) (r : R) :
    eulerAction hI (Submodule.Quotient.mk r) = Submodule.Quotient.mk (δ r - r * e₀) :=
  rfl

/-- Evaluation of `eulerAction hI` on a quotient class `I.mkQ r`. -/
theorem eulerAction_mkQ (hI : IsAdInvariantLeftIdeal δ e₀ I) (r : R) :
    eulerAction hI (I.mkQ r) = I.mkQ (δ r - r * e₀) :=
  rfl

/-- **Ore Leibniz law** for `eulerAction hI`:
`eulerAction hI (a • m) = a • eulerAction hI m + δ a • m`. -/
theorem eulerAction_smul (hI : IsAdInvariantLeftIdeal δ e₀ I) (a : R) (m : R ⧸ I) :
    eulerAction hI (a • m) = a • eulerAction hI m + δ a • m := by
  induction m using Submodule.Quotient.induction_on with | _ r =>
  rw [← Submodule.Quotient.mk_smul, eulerAction_mk, eulerAction_mk,
    ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
  congr 1
  simp only [smul_eq_mul, δ.leibniz, AlgHom.id_apply, mul_sub, mul_assoc]
  abel

/-- The canonical `k`-algebra homomorphism `OreExtension (AlgHom.id k R) δ →ₐ[k] Module.End k
(R ⧸ I)` extending left `R`-multiplication via `C` and acting by `eulerAction hI` on `X`. -/
def eulerActionAlgHom (hI : IsAdInvariantLeftIdeal δ e₀ I) :
    OreExtension (AlgHom.id k R) δ →ₐ[k] Module.End k (R ⧸ I) :=
  liftAlgHom (Algebra.lsmul k k (R ⧸ I)) (eulerAction hI) fun a ↦ by
    ext m
    exact eulerAction_smul hI a m

/-- Definitional characterization of `eulerActionAlgHom` via `OreExtension.liftAlgHom`. -/
theorem eulerActionAlgHom_def (hI : IsAdInvariantLeftIdeal δ e₀ I) :
    eulerActionAlgHom hI =
      liftAlgHom (Algebra.lsmul k k (R ⧸ I)) (eulerAction hI) (fun a ↦ by
        ext m
        exact eulerAction_smul hI a m) :=
  rfl

@[simp, grind =]
theorem eulerActionAlgHom_C (hI : IsAdInvariantLeftIdeal δ e₀ I) (a : R) (m : R ⧸ I) :
    eulerActionAlgHom hI (C a) m = a • m := by
  rw [eulerActionAlgHom_def, liftAlgHom_C, Algebra.lsmul_apply]

@[simp, grind =]
theorem eulerActionAlgHom_X (hI : IsAdInvariantLeftIdeal δ e₀ I) (m : R ⧸ I) :
    eulerActionAlgHom hI X m = eulerAction hI m := by
  rw [eulerActionAlgHom_def, liftAlgHom_X]

@[simp, grind =]
theorem eulerActionAlgHom_eulerElem_mk_one (hI : IsAdInvariantLeftIdeal δ e₀ I) :
    eulerActionAlgHom hI (eulerElem δ e₀) (Submodule.Quotient.mk (1 : R)) = 0 := by
  rw [eulerElem_def, map_add, LinearMap.add_apply, eulerActionAlgHom_X, eulerActionAlgHom_C,
    eulerAction_mk, δ.map_one, one_mul, zero_sub, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    mul_one, ← Submodule.Quotient.mk_add, neg_add_cancel, Submodule.Quotient.mk_zero]

/-- In the induced Ore-module structure on `R ⧸ I`, the Euler element `eulerElem δ e₀` annihilates
the cyclic generator `I.mkQ 1`. -/
theorem eulerActionAlgHom_eulerElem_mkQ_one (hI : IsAdInvariantLeftIdeal δ e₀ I) :
    eulerActionAlgHom hI (eulerElem δ e₀) (I.mkQ (1 : R)) = 0 :=
  eulerActionAlgHom_eulerElem_mk_one hI

/-- Every constant `C a` with `a ∈ I` annihilates `Submodule.Quotient.mk 1` in the induced
Ore-module structure on `R ⧸ I`. -/
theorem eulerActionAlgHom_C_mem_mk_one (hI : IsAdInvariantLeftIdeal δ e₀ I)
    {a : R} (ha : a ∈ I) :
    eulerActionAlgHom hI (C a) (Submodule.Quotient.mk (1 : R)) = 0 := by
  rw [eulerActionAlgHom_C, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero]
  exact ha

end EulerAction

/-! ### 5. Exact forgetting-`X` quotient isomorphism and sharpness -/

section ForQuotientEquiv

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- The left ideal of `OreExtension (AlgHom.id k R) δ` generated by the image of `I` under `C`
together with the Euler element `eulerElem δ e₀`. -/
def extendedIdeal (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) (I : Submodule R R) :
    Submodule (OreExtension (AlgHom.id k R) δ) (OreExtension (AlgHom.id k R) δ) :=
  Submodule.span (OreExtension (AlgHom.id k R) δ) ((C '' (I : Set R)) ∪ {eulerElem δ e₀})

/-- Definitional characterization of `extendedIdeal`. -/
theorem extendedIdeal_def (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) (I : Submodule R R) :
    extendedIdeal δ e₀ I =
      Submodule.span (OreExtension (AlgHom.id k R) δ) ((C '' (I : Set R)) ∪ {eulerElem δ e₀}) :=
  rfl

/-- Every constant `C a` with `a ∈ I` lies in `extendedIdeal δ e₀ I`. -/
theorem C_mem_extendedIdeal (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    {I : Submodule R R} {a : R} (ha : a ∈ I) :
    C (σ := AlgHom.id k R) (δ := δ) a ∈ extendedIdeal δ e₀ I :=
  Submodule.subset_span (Or.inl ⟨a, ha, rfl⟩)

/-- The Euler element `eulerElem δ e₀` lies in `extendedIdeal δ e₀ I`. -/
theorem eulerElem_mem_extendedIdeal (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    (I : Submodule R R) :
    eulerElem δ e₀ ∈ extendedIdeal δ e₀ I :=
  Submodule.subset_span (Or.inr rfl)

/-- **Sharpness inclusion**: for every `a ∈ I`, the constant `C (δ a - a * e₀)` already lies in
`extendedIdeal δ e₀ I`, via `C (δ a - a * e₀) = X * C a - C a * eulerElem δ e₀`. -/
theorem C_sub_mul_mem_extendedIdeal (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    {I : Submodule R R} {a : R} (ha : a ∈ I) :
    C (σ := AlgHom.id k R) (δ := δ) (δ a - a * e₀) ∈ extendedIdeal δ e₀ I := by
  have heq : (C (σ := AlgHom.id k R) (δ := δ) (δ a - a * e₀)) =
      X * C a - C a * eulerElem δ e₀ := by
    rw [X_mul_C_eq_C_mul_eulerElem_add δ e₀ a, add_sub_cancel_left]
  rw [heq]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ X (C_mem_extendedIdeal δ e₀ ha))
    (Submodule.smul_mem _ (C a) (eulerElem_mem_extendedIdeal δ e₀ I))

/-- The canonical left `R`-linear map `R ⧸ I →ₗ[R] OreExtension (AlgHom.id k R) δ ⧸
extendedIdeal δ e₀ I` induced by the constant inclusion `C`. -/
def quotientMapToExtended (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) (I : Submodule R R) :
    (R ⧸ I) →ₗ[R] (OreExtension (AlgHom.id k R) δ ⧸ extendedIdeal δ e₀ I) :=
  I.liftQ
    { toFun := fun r ↦ Submodule.Quotient.mk (C (σ := AlgHom.id k R) (δ := δ) r)
      map_add' := fun a b ↦ by rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun a b ↦ by
        simp only [smul_eq_mul, RingHom.id_apply, C_mul, ← smul_eq_C_mul,
          Submodule.Quotient.mk_smul] }
    fun a ha ↦ by
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (C_mem_extendedIdeal δ e₀ ha)

@[simp, grind =]
theorem quotientMapToExtended_mk (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    (I : Submodule R R) (r : R) :
    quotientMapToExtended δ e₀ I (Submodule.Quotient.mk r) =
      Submodule.Quotient.mk (C (σ := AlgHom.id k R) (δ := δ) r) :=
  rfl

/-- Action of `quotientMapToExtended` on `I.mkQ r`. -/
theorem quotientMapToExtended_mkQ (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    (I : Submodule R R) (r : R) :
    quotientMapToExtended δ e₀ I (I.mkQ r) =
      (extendedIdeal δ e₀ I).mkQ (C (σ := AlgHom.id k R) (δ := δ) r) :=
  rfl

private theorem exists_sub_C_mem_extendedIdeal_of_natDegree_le
    (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R) (I : Submodule R R) :
    ∀ n : ℕ, ∀ p : OreExtension (AlgHom.id k R) δ,
      p.natDegree ≤ n → ∃ r : R, p - C r ∈ extendedIdeal δ e₀ I := by
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨coeff p 0, ?_⟩
    have hpC : p = C (coeff p 0) := by
      ext i
      cases i with
      | zero => simp
      | succ j =>
        rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero j h).elim)]
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (Nat.succ_pos j))
    rw [show p - C (coeff p 0) = 0 from sub_eq_zero.mpr hpC]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro p hp
    let a : R := coeff p (n + 1)
    let q : OreExtension (AlgHom.id k R) δ := p - monomial (n + 1) a
    let p' : OreExtension (AlgHom.id k R) δ := q - monomial n a * C e₀
    have hq_deg : q.natDegree ≤ n := by
      refine natDegree_le_iff.mpr fun i hi ↦ ?_
      change coeff (p - monomial (n + 1) a) i = 0
      rw [coeff_sub, coeff_monomial]
      by_cases h : n + 1 = i
      · subst h
        simp [a]
      · have hgt : p.natDegree < i := lt_of_le_of_lt hp (by omega)
        rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim), coeff_eq_zero_of_natDegree_lt hgt,
          sub_zero]
    have hmul_deg : (monomial (σ := AlgHom.id k R) (δ := δ) n a * C e₀).natDegree ≤ n :=
      (natDegree_mul_le _ _).trans (by
        simpa only [natDegree_C, add_zero] using natDegree_monomial_le (σ := AlgHom.id k R)
          (δ := δ) n a)
    have hp'_deg : p'.natDegree ≤ n := by
      refine natDegree_le_iff.mpr fun i hi ↦ ?_
      change coeff (q - monomial n a * C e₀) i = 0
      rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg hi),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hmul_deg hi), sub_zero]
    rcases ih p' hp'_deg with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hmon : monomial (σ := AlgHom.id k R) (δ := δ) (n + 1) a =
        monomial n a * eulerElem δ e₀ - monomial n a * C e₀ := by
      rw [eulerElem_def, mul_add, add_sub_cancel_right, ← C_mul_X_pow_eq_monomial,
        ← C_mul_X_pow_eq_monomial, pow_succ, mul_assoc]
    have hsplit : p - C r = (p' - C r) + monomial n a * eulerElem δ e₀ := by
      change p - C r = (p - monomial (n + 1) a - monomial n a * C e₀ - C r) +
        monomial n a * eulerElem δ e₀
      rw [hmon]
      abel
    rw [hsplit]
    exact Submodule.add_mem _ hr
      (Submodule.smul_mem _ (monomial n a) (eulerElem_mem_extendedIdeal δ e₀ I))

/-- For every left ideal `I` of `R` and every `e₀ : R`, the canonical `R`-linear map
`quotientMapToExtended δ e₀ I` is surjective. -/
theorem quotientMapToExtended_surjective (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    (I : Submodule R R) :
    Function.Surjective (quotientMapToExtended δ e₀ I) := by
  intro y
  induction y using Submodule.Quotient.induction_on with | _ p =>
  rcases exists_sub_C_mem_extendedIdeal_of_natDegree_le δ e₀ I p.natDegree p le_rfl with ⟨r, hr⟩
  refine ⟨Submodule.Quotient.mk r, ?_⟩
  rw [quotientMapToExtended_mk, eq_comm, Submodule.Quotient.eq]
  exact hr

private theorem eulerActionAlgHom_apply_one_eq_zero_of_mem_extendedIdeal
    {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R} {I : Submodule R R}
    (hI : IsAdInvariantLeftIdeal δ e₀ I) {p : OreExtension (AlgHom.id k R) δ}
    (hp : p ∈ extendedIdeal δ e₀ I) :
    eulerActionAlgHom hI p (Submodule.Quotient.mk (1 : R)) = 0 := by
  refine Submodule.span_induction
    (p := fun x _ ↦ eulerActionAlgHom hI x (Submodule.Quotient.mk (1 : R)) = 0) ?_ ?_ ?_ ?_ hp
  · rintro x (⟨a, ha, rfl⟩ | rfl)
    · exact eulerActionAlgHom_C_mem_mk_one hI ha
    · exact eulerActionAlgHom_eulerElem_mk_one hI
  · simp
  · intro x y _ _ ihx ihy
    rw [map_add, LinearMap.add_apply, ihx, ihy, add_zero]
  · intro q x _ ihx
    change eulerActionAlgHom hI (q * x) (Submodule.Quotient.mk (1 : R)) = 0
    rw [map_mul, mul_apply_eq_comp, ihx, map_zero]

/-- **Exact Forgetting-`X` Quotient Isomorphism**: when `I` is an adjoint-invariant left ideal of
`R` with respect to `(δ, e₀)`, the constant inclusion `C` induces an `R`-linear isomorphism
`(R ⧸ I) ≃ₗ[R] (OreExtension (AlgHom.id k R) δ ⧸ extendedIdeal δ e₀ I)`, with explicit inverse
given by evaluating `eulerActionAlgHom hI` on `I.mkQ 1`. -/
def forQuotientEquiv {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R} {I : Submodule R R}
    (hI : IsAdInvariantLeftIdeal δ e₀ I) :
    (R ⧸ I) ≃ₗ[R] (OreExtension (AlgHom.id k R) δ ⧸ extendedIdeal δ e₀ I) where
  toFun := quotientMapToExtended δ e₀ I
  map_add' := map_add (quotientMapToExtended δ e₀ I)
  map_smul' := map_smul (quotientMapToExtended δ e₀ I)
  invFun y := Quotient.liftOn' y
    (fun p ↦ eulerActionAlgHom hI p (Submodule.Quotient.mk (1 : R))) fun p₁ p₂ h ↦ by
      have hmem : p₁ - p₂ ∈ extendedIdeal δ e₀ I := (extendedIdeal δ e₀ I).quotientRel_def.mp h
      have hsub := eulerActionAlgHom_apply_one_eq_zero_of_mem_extendedIdeal hI hmem
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hsub
      exact hsub
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with | _ r =>
    change eulerActionAlgHom hI (C r) (Submodule.Quotient.mk (1 : R)) = Submodule.Quotient.mk r
    rw [eulerActionAlgHom_C, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  right_inv y := by
    induction y using Submodule.Quotient.induction_on with | _ p =>
    rcases exists_sub_C_mem_extendedIdeal_of_natDegree_le δ e₀ I p.natDegree p le_rfl with ⟨r, hr⟩
    have hmk : (Submodule.Quotient.mk p :
        OreExtension (AlgHom.id k R) δ ⧸ extendedIdeal δ e₀ I) =
        Submodule.Quotient.mk (C r) :=
      (Submodule.Quotient.eq _).mpr hr
    rw [hmk]
    change quotientMapToExtended δ e₀ I
      (eulerActionAlgHom hI (C r) (Submodule.Quotient.mk (1 : R))) =
      Submodule.Quotient.mk (C r)
    rw [eulerActionAlgHom_C, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      quotientMapToExtended_mk]

@[simp, grind =]
theorem forQuotientEquiv_toLinearMap {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} (hI : IsAdInvariantLeftIdeal δ e₀ I) :
    (forQuotientEquiv hI).toLinearMap = quotientMapToExtended δ e₀ I :=
  rfl

@[simp, grind =]
theorem forQuotientEquiv_mk {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R} {I : Submodule R R}
    (hI : IsAdInvariantLeftIdeal δ e₀ I) (r : R) :
    forQuotientEquiv hI (Submodule.Quotient.mk r) =
      Submodule.Quotient.mk (C (σ := AlgHom.id k R) (δ := δ) r) :=
  rfl

/-- Forward action of `forQuotientEquiv hI` on `I.mkQ r`. -/
theorem forQuotientEquiv_mkQ {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R} {I : Submodule R R}
    (hI : IsAdInvariantLeftIdeal δ e₀ I) (r : R) :
    forQuotientEquiv hI (I.mkQ r) =
      (extendedIdeal δ e₀ I).mkQ (C (σ := AlgHom.id k R) (δ := δ) r) :=
  rfl

/-- Explicit inverse formula for `forQuotientEquiv hI` on any Ore polynomial class. -/
theorem forQuotientEquiv_symm_mk {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} (hI : IsAdInvariantLeftIdeal δ e₀ I)
    (p : OreExtension (AlgHom.id k R) δ) :
    (forQuotientEquiv hI).symm (Submodule.Quotient.mk p) =
      eulerActionAlgHom hI p (Submodule.Quotient.mk (1 : R)) :=
  rfl

@[simp, grind =]
theorem forQuotientEquiv_symm_mk_C {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} (hI : IsAdInvariantLeftIdeal δ e₀ I) (r : R) :
    (forQuotientEquiv hI).symm (Submodule.Quotient.mk (C (σ := AlgHom.id k R) (δ := δ) r)) =
      Submodule.Quotient.mk r := by
  rw [forQuotientEquiv_symm_mk, eulerActionAlgHom_C, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    mul_one]

/-- Inverse action of `forQuotientEquiv hI` on `(extendedIdeal δ e₀ I).mkQ (C r)`. -/
theorem forQuotientEquiv_symm_mkQ_C {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} (hI : IsAdInvariantLeftIdeal δ e₀ I) (r : R) :
    (forQuotientEquiv hI).symm
        ((extendedIdeal δ e₀ I).mkQ (C (σ := AlgHom.id k R) (δ := δ) r)) =
      I.mkQ r :=
  forQuotientEquiv_symm_mk_C hI r

@[simp, grind =]
theorem forQuotientEquiv_symm_mk_X {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} (hI : IsAdInvariantLeftIdeal δ e₀ I) :
    (forQuotientEquiv hI).symm (Submodule.Quotient.mk (X : OreExtension (AlgHom.id k R) δ)) =
      Submodule.Quotient.mk (-e₀) := by
  rw [forQuotientEquiv_symm_mk, eulerActionAlgHom_X, eulerAction_mk, δ.map_one, one_mul, zero_sub]

/-- Inverse action of `forQuotientEquiv hI` on `(extendedIdeal δ e₀ I).mkQ X`. -/
theorem forQuotientEquiv_symm_mkQ_X {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} (hI : IsAdInvariantLeftIdeal δ e₀ I) :
    (forQuotientEquiv hI).symm ((extendedIdeal δ e₀ I).mkQ (X : OreExtension (AlgHom.id k R) δ)) =
      I.mkQ (-e₀) :=
  forQuotientEquiv_symm_mk_X hI

@[simp, grind =]
theorem forQuotientEquiv_symm_mk_C_mul_X {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} (hI : IsAdInvariantLeftIdeal δ e₀ I) (r : R) :
    (forQuotientEquiv hI).symm
        (Submodule.Quotient.mk (C (σ := AlgHom.id k R) (δ := δ) r * X)) =
      Submodule.Quotient.mk (-r * e₀) := by
  rw [forQuotientEquiv_symm_mk, map_mul, mul_apply_eq_comp, eulerActionAlgHom_X,
    eulerActionAlgHom_C, eulerAction_mk, δ.map_one, one_mul, zero_sub,
    ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_neg, neg_mul]

/-- Inverse action of `forQuotientEquiv hI` on `(extendedIdeal δ e₀ I).mkQ (C r * X)`. -/
theorem forQuotientEquiv_symm_mkQ_C_mul_X {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} (hI : IsAdInvariantLeftIdeal δ e₀ I) (r : R) :
    (forQuotientEquiv hI).symm
        ((extendedIdeal δ e₀ I).mkQ (C (σ := AlgHom.id k R) (δ := δ) r * X)) =
      I.mkQ (-r * e₀) :=
  forQuotientEquiv_symm_mk_C_mul_X hI r

@[simp, grind =]
theorem forQuotientEquiv_symm_mk_eulerElem {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} (hI : IsAdInvariantLeftIdeal δ e₀ I) :
    (forQuotientEquiv hI).symm (Submodule.Quotient.mk (eulerElem δ e₀)) = 0 :=
  eulerActionAlgHom_eulerElem_mk_one hI

/-- Inverse action of `forQuotientEquiv hI` on `(extendedIdeal δ e₀ I).mkQ (eulerElem δ e₀)`. -/
theorem forQuotientEquiv_symm_mkQ_eulerElem {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} (hI : IsAdInvariantLeftIdeal δ e₀ I) :
    (forQuotientEquiv hI).symm ((extendedIdeal δ e₀ I).mkQ (eulerElem δ e₀)) = 0 :=
  eulerActionAlgHom_eulerElem_mk_one hI

/-- **Contraction property**: when `I` is adjoint-invariant, a constant `C r` lies in
`extendedIdeal δ e₀ I` if and only if `r ∈ I`. -/
theorem C_mem_extendedIdeal_iff {δ : SigmaDerivation (AlgHom.id k R)} {e₀ : R}
    {I : Submodule R R} (hI : IsAdInvariantLeftIdeal δ e₀ I) (r : R) :
    C (σ := AlgHom.id k R) (δ := δ) r ∈ extendedIdeal δ e₀ I ↔ r ∈ I := by
  constructor
  · intro hr
    have h0 : (Submodule.Quotient.mk (C (σ := AlgHom.id k R) (δ := δ) r) :
        OreExtension (AlgHom.id k R) δ ⧸ extendedIdeal δ e₀ I) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hr
    have h1 : (forQuotientEquiv hI).symm (Submodule.Quotient.mk
        (C (σ := AlgHom.id k R) (δ := δ) r)) = 0 := by
      rw [h0, map_zero]
    rw [forQuotientEquiv_symm_mk_C, Submodule.Quotient.mk_eq_zero] at h1
    exact h1
  · exact C_mem_extendedIdeal δ e₀

/-- **Sharpness of adjoint invariance (injectivity)**: `quotientMapToExtended δ e₀ I` is injective
if and only if `IsAdInvariantLeftIdeal δ e₀ I`. -/
theorem quotientMapToExtended_injective_iff (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    (I : Submodule R R) :
    Function.Injective (quotientMapToExtended δ e₀ I) ↔ IsAdInvariantLeftIdeal δ e₀ I := by
  constructor
  · intro hinj a ha
    have hmem : C (σ := AlgHom.id k R) (δ := δ) (δ a - a * e₀) ∈ extendedIdeal δ e₀ I :=
      C_sub_mul_mem_extendedIdeal δ e₀ ha
    have h0 : quotientMapToExtended δ e₀ I (Submodule.Quotient.mk (δ a - a * e₀)) =
        quotientMapToExtended δ e₀ I 0 := by
      rw [map_zero, quotientMapToExtended_mk, Submodule.Quotient.mk_eq_zero]
      exact hmem
    have hmk : (Submodule.Quotient.mk (δ a - a * e₀) : R ⧸ I) = 0 := hinj h0
    exact (Submodule.Quotient.mk_eq_zero _).mp hmk
  · intro hI
    exact (forQuotientEquiv hI).injective

/-- **Sharpness of adjoint invariance (bijectivity)**: `quotientMapToExtended δ e₀ I` is bijective
if and only if `IsAdInvariantLeftIdeal δ e₀ I`. -/
theorem quotientMapToExtended_bijective_iff (δ : SigmaDerivation (AlgHom.id k R)) (e₀ : R)
    (I : Submodule R R) :
    Function.Bijective (quotientMapToExtended δ e₀ I) ↔ IsAdInvariantLeftIdeal δ e₀ I :=
  ⟨fun h ↦ (quotientMapToExtended_injective_iff δ e₀ I).mp h.1,
    fun h ↦ (forQuotientEquiv h).bijective⟩

end ForQuotientEquiv

/-! ### 6. Concrete nontrivial positive and negative witnesses on `Polynomial ℚ` -/

section Witnesses

private theorem one_not_mem_span_X_rat :
    (1 : Polynomial ℚ) ∉ Submodule.span (Polynomial ℚ) {(Polynomial.X : Polynomial ℚ)} := by
  intro h
  have hev : ∀ p ∈ Submodule.span (Polynomial ℚ) {(Polynomial.X : Polynomial ℚ)},
      Polynomial.eval 0 p = 0 := by
    intro p hp
    refine Submodule.span_induction
      (p := fun f _ ↦ Polynomial.eval 0 f = 0) ?_ ?_ ?_ ?_ hp
    · rintro f rfl
      simp
    · simp
    · intro f g _ _ ihf ihg
      simp [ihf, ihg]
    · intro r f _ ihf
      simp [ihf]
  have h1 := hev 1 h
  simp at h1

private theorem nontrivial_quotient_span_X_rat :
    Nontrivial (Polynomial ℚ ⧸ Submodule.span (Polynomial ℚ) {(Polynomial.X : Polynomial ℚ)}) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro htop
  exact one_not_mem_span_X_rat (htop ▸ Submodule.mem_top)

/-- **Positive witness on `Polynomial ℚ`**: for the Euler derivation `δ = X * d/dX` on
`Polynomial ℚ`, the proper nonzero ideal `I = (X)` is adjoint-invariant for every `e₀` (in
particular `e₀ = 0`), yielding a nontrivial `Polynomial ℚ`-linear quotient isomorphism via
`forQuotientEquiv`. -/
theorem exists_isAdInvariantLeftIdeal_and_nontrivial_quotient_rat_poly :
    ∃ (δ : SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ))) (e₀ : Polynomial ℚ)
      (I : Submodule (Polynomial ℚ) (Polynomial ℚ)),
      δ ≠ 0 ∧ I ≠ ⊥ ∧ IsAdInvariantLeftIdeal δ e₀ I ∧
        Nontrivial (Polynomial ℚ ⧸ I) ∧
        Nontrivial (OreExtension (AlgHom.id ℚ (Polynomial ℚ)) δ ⧸ extendedIdeal δ e₀ I) := by
  let δ : SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ)) :=
    Derivation.toSigmaDerivation ((Polynomial.X : Polynomial ℚ) • Polynomial.derivative' (R := ℚ))
  let I : Submodule (Polynomial ℚ) (Polynomial ℚ) :=
    Submodule.span (Polynomial ℚ) {(Polynomial.X : Polynomial ℚ)}
  have hδ : δ ≠ 0 := by
    intro h
    have hX : δ Polynomial.X = (0 : SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ))) Polynomial.X := by
      rw [h]
    simp [δ] at hX
  have hIbot : I ≠ ⊥ := by
    intro h
    have hX : (Polynomial.X : Polynomial ℚ) ∈ I := Submodule.subset_span rfl
    rw [h, Submodule.mem_bot] at hX
    exact Polynomial.X_ne_zero hX
  have hI : IsAdInvariantLeftIdeal δ 0 I := by
    rw [isAdInvariantLeftIdeal_span_iff]
    rintro s rfl
    have hval : δ Polynomial.X - Polynomial.X * 0 = Polynomial.X := by
      simp [δ]
    rw [hval]
    exact Submodule.subset_span rfl
  have hnt : Nontrivial (Polynomial ℚ ⧸ I) := nontrivial_quotient_span_X_rat
  have hnt' : Nontrivial
      (OreExtension (AlgHom.id ℚ (Polynomial ℚ)) δ ⧸ extendedIdeal δ 0 I) :=
    (forQuotientEquiv hI).symm.nontrivial
  exact ⟨δ, 0, I, hδ, hIbot, hI, hnt, hnt'⟩

/-- **Negative witness on `Polynomial ℚ`**: for ordinary differentiation `δ = d/dX` on
`Polynomial ℚ` with `e₀ = 0` and `I = (X)`, we have `δ X = 1 ∉ I`, so `I` fails adjoint invariance,
`quotientMapToExtended δ 0 I` is not injective, and `extendedIdeal δ 0 I` collapses to `⊤` while
`Polynomial ℚ ⧸ I` remains nontrivial. -/
theorem exists_not_isAdInvariantLeftIdeal_rat_poly :
    ∃ (δ : SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ))) (e₀ : Polynomial ℚ)
      (I : Submodule (Polynomial ℚ) (Polynomial ℚ)),
      Nontrivial (Polynomial ℚ ⧸ I) ∧
        ¬ IsAdInvariantLeftIdeal δ e₀ I ∧
        ¬ Function.Injective (quotientMapToExtended δ e₀ I) ∧
        extendedIdeal δ e₀ I = ⊤ := by
  let δ : SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ)) :=
    Derivation.toSigmaDerivation (Polynomial.derivative' (R := ℚ))
  let I : Submodule (Polynomial ℚ) (Polynomial ℚ) :=
    Submodule.span (Polynomial ℚ) {(Polynomial.X : Polynomial ℚ)}
  have hnot : ¬ IsAdInvariantLeftIdeal δ 0 I := by
    intro h
    have h1 : (1 : Polynomial ℚ) ∈ I := by
      simpa [δ] using h Polynomial.X (Submodule.subset_span rfl)
    exact one_not_mem_span_X_rat h1
  have hnotInj : ¬ Function.Injective (quotientMapToExtended δ 0 I) := by
    rw [quotientMapToExtended_injective_iff]
    exact hnot
  have htop : extendedIdeal δ 0 I = ⊤ := by
    rw [Submodule.eq_top_iff']
    have h1mem : (1 : OreExtension (AlgHom.id ℚ (Polynomial ℚ)) δ) ∈ extendedIdeal δ 0 I := by
      have h := C_sub_mul_mem_extendedIdeal δ 0 (Submodule.subset_span (R := Polynomial ℚ)
        (s := {(Polynomial.X : Polynomial ℚ)}) rfl)
      simpa [δ] using h
    intro p
    simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem _ p h1mem
  exact ⟨δ, 0, I, nontrivial_quotient_span_X_rat, hnot, hnotInj, htop⟩

end Witnesses

end TauCeti.OreExtension
