module

public import PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.EichlerStrongApprox
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic

/-!
# Locally Free Modules over Orders and Swan's Reduced-Norm Surjectivity

This module develops `R`-orders and `Λ`-lattices in finite-dimensional `K`-algebras,
locally free modules of finite rank, the locally free class group `Cl(Λ)`, Milnor patching
over Cartesian squares of rings, and Swan's reduced-norm characterization under the Eichler
condition.

## Main Definitions
- `IsOrder`: an `R`-order `Λ` in a `K`-algebra `A`.
- `IsLattice`: a `Λ`-lattice in an `A`-module `V`.
- `IsLocallyFreeOfRank`: locally free `Λ`-modules of rank `r` over a commutative base ring `R`.
- `StablyIso`: stable isomorphism of `Λ`-modules.
- `LocallyFreeClassGroup`: the locally free class group `Cl(Λ)` as an `AddCommGroup`.
- `MilnorSquare` and `MilnorModule`: Milnor patching of modules over a pullback square of rings.

## Main Theorems
- `isOrder_matrixOrder`: `M_n(R)` is an `R`-order in `M_n(K)`.
- `projective_of_isLocallyFreeOfRank`: every locally free `Λ`-module of rank `r` is projective.
- `LocallyFreeClassGroup.of_eq_iff_stablyIso`: equality in `Cl(Λ)` characterizes stable
  isomorphism for locally free modules of equal rank over torsion-free algebras with the
  strong rank condition.
- `milnorModule_prod_equiv`: Whitehead stabilization `M(u) × M(v) ≃ₗ[Λ] M(u * v) × Λ`.
- `swan_reducedNorm_quotient_bijective` and `swan_reducedNorm_semisimple_quotient_bijective`:
  Swan's reduced-norm isomorphism on unit quotients modulo `I = ∏ p^{e(p)}`.
- `swan_milnorModule_iso_of_reducedNorm`: Swan's theorem characterizing isomorphism of
  Milnor-patched modules via the reduced norm.
-/

@[expose] public section

namespace PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.SwanLocallyFree

open PaperLib.RingTheory.Noncommutative.StrongApproximation
open Matrix

universe u

/-! ### Section 1: `R`-Orders and `Λ`-Lattices -/

/-- An `R`-subalgebra `Λ` of a `K`-algebra `A` is an `R`-order in `A` if it is finitely
generated as an `R`-module and spans `A` over `K`. -/
structure IsOrder (R K A : Type*) [CommRing R] [Field K] [Algebra R K]
    [Ring A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    (Λ : Subalgebra R A) : Prop where
  /-- `Λ` is finitely generated as an `R`-module. -/
  finite : Module.Finite R Λ
  /-- `Λ` spans `A` over `K`. -/
  spans : Submodule.span K (Λ : Set A) = ⊤

/-- The canonical `R`-subalgebra of `M_n(K)` consisting of matrices with entries in the
image of `R → K`. -/
def matrixOrder (R K : Type*) [CommRing R] [Field K] [Algebra R K] (n : ℕ) :
    Subalgebra R (Matrix (Fin n) (Fin n) K) where
  carrier := {M | ∀ i j, M i j ∈ Set.range (algebraMap R K)}
  mul_mem' {A B} hA hB i j := by
    simp only [Matrix.mul_apply]
    choose a ha using hA
    choose b hb using hB
    refine ⟨∑ k, a i k * b k j, ?_⟩
    simp [map_sum, map_mul, ha, hb]
  one_mem' i j := by
    by_cases h : i = j
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Matrix.one_apply_ne h]⟩
  add_mem' {A B} hA hB i j := by
    rcases hA i j with ⟨a, ha⟩
    rcases hB i j with ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' i j := ⟨0, by simp⟩
  algebraMap_mem' r i j := by
    by_cases h : i = j
    · subst h; exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    · exact ⟨0, by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne h]⟩

/-- `matrixOrder R K n` is an `R`-order in `M_n(K)`. -/
theorem isOrder_matrixOrder (R K : Type*) [CommRing R] [Field K] [Algebra R K] (n : ℕ) :
    IsOrder R K (Matrix (Fin n) (Fin n) K) (matrixOrder R K n) := by
  refine ⟨?_, ?_⟩
  · let f : Matrix (Fin n) (Fin n) R →ₗ[R] matrixOrder R K n :=
      { toFun := fun M => ⟨M.map (algebraMap R K), fun i j => ⟨M i j, rfl⟩⟩
        map_add' := fun A B => by ext i j; simp
        map_smul' := fun r A => by
          ext i j
          simp only [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
              SetLike.val_smul]
          rw [Algebra.smul_def] }
    have hf : Function.Surjective f := by
      rintro ⟨M, hM⟩
      have hM' := hM
      choose a ha using hM'
      refine ⟨a, ?_⟩
      ext i j
      exact ha i j
    exact Module.Finite.of_surjective f hf
  · rw [eq_top_iff]
    intro M _
    have hM : M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : K) := by
      ext a b
      simp [Matrix.sum_apply, Matrix.single, ite_and]
    rw [hM]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    intro a b
    by_cases h : i = a ∧ j = b
    · exact ⟨1, by simp [Matrix.single, h]⟩
    · exact ⟨0, by simp [Matrix.single, h]⟩

/-- Given an `R`-subalgebra `Λ` of `A` and a left `A`-module `V`, a `Λ`-submodule `M` of `V`
is a `Λ`-lattice in `V` if `M` is finitely generated over `R` and spans `V` over `K`. -/
structure IsLattice {R K A : Type*} [CommRing R] [Field K] [Algebra R K]
    [Ring A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    (Λ : Subalgebra R A) {V : Type*} [AddCommGroup V] [Module R V] [Module K V]
    [Module A V] [IsScalarTower R K V] [IsScalarTower R A V] [IsScalarTower K A V]
    (M : Submodule Λ V) : Prop where
  /-- `M` is finitely generated as an `R`-module. -/
  finite : Module.Finite R M
  /-- `M` spans `V` over `K`. -/
  spans : Submodule.span K (M : Set V) = ⊤

/-- Every `R`-order `Λ` in `A` is a `Λ`-lattice in `A`. -/
theorem isLattice_self {R K A : Type*} [CommRing R] [Field K] [Algebra R K]
    [Ring A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    (Λ : Subalgebra R A) (hΛ : IsOrder R K A Λ) :
    IsLattice (R := R) (K := K) Λ (Submodule.span Λ {(1 : A)}) := by
  have hmem : ∀ x : A, x ∈ Submodule.span Λ {(1 : A)} ↔ x ∈ Λ := by
    intro x
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      simp [Subalgebra.smul_def]
    · intro hx
      exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩
  have hset : ((Submodule.span Λ {(1 : A)} : Submodule Λ A) : Set A) = (Λ : Set A) :=
    Set.ext hmem
  have : Module.Finite R Λ := hΛ.finite
  refine ⟨?_, ?_⟩
  · let e : Λ ≃ₗ[R] Submodule.span Λ {(1 : A)} :=
      { toFun := fun a => ⟨a.1, (hmem a.1).2 a.2⟩
        invFun := fun x => ⟨x.1, (hmem x.1).1 x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r a => by ext; simp }
    exact Module.Finite.equiv e
  · rw [hset]
    exact hΛ.spans

/-! ### Section 2: Locally Free Modules over `R`-Algebras -/

/-- A `Λ`-module `M` is locally free of rank `r` over a commutative base ring `R` if for every
prime ideal `p` of `R`, there exist `s ∉ p` and `Λ`-linear maps `f : M →ₗ[Λ] (Fin r → Λ)` and
`g : (Fin r → Λ) →ₗ[Λ] M` with `g ∘ f = s • id` and `f ∘ g = s • id`. -/
def IsLocallyFreeOfRank (R Λ M : Type*) [CommRing R] [Ring Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] (r : ℕ) : Prop :=
  ∀ (p : Ideal R), p.IsPrime →
    ∃ (s : R) (_ : s ∉ p) (f : M →ₗ[Λ] (Fin r → Λ)) (g : (Fin r → Λ) →ₗ[Λ] M),
      (∀ x : M, g (f x) = algebraMap R Λ s • x) ∧
      (∀ y : Fin r → Λ, f (g y) = algebraMap R Λ s • y)

/-- The free `Λ`-module `Fin r → Λ` is locally free of rank `r`. -/
lemma isLocallyFreeOfRank_free (R Λ : Type*) [CommRing R] [Ring Λ] [Algebra R Λ] (r : ℕ) :
    IsLocallyFreeOfRank R Λ (Fin r → Λ) r := by
  intro p hp
  exact ⟨1, hp.one_notMem, LinearMap.id, LinearMap.id,
    fun x => by simp, fun y => by simp⟩

/-- Local freeness of rank `r` is preserved under `Λ`-linear equivalences. -/
lemma isLocallyFreeOfRank_of_linearEquiv {R Λ M N : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {r : ℕ}
    (e : M ≃ₗ[Λ] N) (hM : IsLocallyFreeOfRank R Λ M r) :
    IsLocallyFreeOfRank R Λ N r := by
  intro p hp
  rcases hM p hp with ⟨s, hs, f, g, hgf, hfg⟩
  exact ⟨s, hs, f.comp e.symm.toLinearMap, e.toLinearMap.comp g,
    fun x => by simp [hgf], fun y => by simp [hfg]⟩

/-- The direct sum `M × N` of locally free modules of ranks `r` and `s` is locally free of
rank `r + s`. -/
lemma isLocallyFreeOfRank_prod {R Λ M N : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {r s : ℕ}
    (hM : IsLocallyFreeOfRank R Λ M r) (hN : IsLocallyFreeOfRank R Λ N s) :
    IsLocallyFreeOfRank R Λ (M × N) (r + s) := by
  intro p hp
  rcases hM p hp with ⟨s₁, hs₁, f₁, g₁, hgf₁, hfg₁⟩
  rcases hN p hp with ⟨s₂, hs₂, f₂, g₂, hgf₂, hfg₂⟩
  refine ⟨s₁ * s₂, fun h => (hp.mem_or_mem h).elim hs₁ hs₂, ?_, ?_, ?_, ?_⟩
  · exact
      { toFun := fun x i =>
          match finSumFinEquiv.symm i with
          | Sum.inl j => algebraMap R Λ s₂ * f₁ x.1 j
          | Sum.inr k => algebraMap R Λ s₁ * f₂ x.2 k
        map_add' := fun x y => by
          ext i
          dsimp only [Pi.add_apply]
          cases finSumFinEquiv.symm i with
          | inl j =>
            change algebraMap R Λ s₂ * f₁ (x.1 + y.1) j =
              algebraMap R Λ s₂ * f₁ x.1 j + algebraMap R Λ s₂ * f₁ y.1 j
            rw [map_add, Pi.add_apply, mul_add]
          | inr k =>
            change algebraMap R Λ s₁ * f₂ (x.2 + y.2) k =
              algebraMap R Λ s₁ * f₂ x.2 k + algebraMap R Λ s₁ * f₂ y.2 k
            rw [map_add, Pi.add_apply, mul_add]
        map_smul' := fun a x => by
          ext i
          dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          cases finSumFinEquiv.symm i with
          | inl j =>
            change algebraMap R Λ s₂ * f₁ (a • x.1) j = a * (algebraMap R Λ s₂ * f₁ x.1 j)
            rw [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Algebra.commutes, mul_assoc]
          | inr k =>
            change algebraMap R Λ s₁ * f₂ (a • x.2) k = a * (algebraMap R Λ s₁ * f₂ x.2 k)
            rw [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Algebra.commutes, mul_assoc] }
  · exact
      { toFun := fun y =>
          (g₁ (fun j => y (finSumFinEquiv (Sum.inl j))),
           g₂ (fun k => y (finSumFinEquiv (Sum.inr k))))
        map_add' := fun y₁ y₂ => by
          ext
          · exact map_add g₁ _ _
          · exact map_add g₂ _ _
        map_smul' := fun a y => by
          ext
          · exact map_smul g₁ a _
          · exact map_smul g₂ a _ }
  · intro x
    ext
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
      change g₁ (algebraMap R Λ s₂ • f₁ x.1) = algebraMap R Λ (s₁ * s₂) • x.1
      rw [map_smul, hgf₁, smul_smul, ← map_mul, mul_comm s₂ s₁]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
      change g₂ (algebraMap R Λ s₁ • f₂ x.2) = algebraMap R Λ (s₁ * s₂) • x.2
      rw [map_smul, hgf₂, smul_smul, ← map_mul]
  · intro y
    ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rcases h : finSumFinEquiv.symm i with j | k
    · have hi : finSumFinEquiv (Sum.inl j) = i := by
        rw [← h, Equiv.apply_symm_apply]
      rw [hfg₁]
      simp only [Pi.smul_apply, smul_eq_mul, hi, ← mul_assoc, ← map_mul, mul_comm s₂ s₁]
    · have hi : finSumFinEquiv (Sum.inr k) = i := by
        rw [← h, Equiv.apply_symm_apply]
      rw [hfg₂]
      simp only [Pi.smul_apply, smul_eq_mul, hi, ← mul_assoc, ← map_mul]

/-- Every locally free `Λ`-module of rank `r` is a direct summand of a finitely generated free
`Λ`-module `Fin k → Λ`. -/
lemma exists_retract_of_isLocallyFreeOfRank {R Λ M : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] {r : ℕ} (hM : IsLocallyFreeOfRank R Λ M r) :
    ∃ (k : ℕ) (ι : M →ₗ[Λ] (Fin k → Λ)) (π : (Fin k → Λ) →ₗ[Λ] M),
      Function.LeftInverse π ι := by
  classical
  let S : Set R :=
    {s : R | ∃ (f : M →ₗ[Λ] (Fin r → Λ)) (g : (Fin r → Λ) →ₗ[Λ] M),
      ∀ x : M, g (f x) = algebraMap R Λ s • x}
  have htop : Ideal.span S = ⊤ := by
    by_contra hne
    rcases Ideal.exists_le_maximal (Ideal.span S) hne with ⟨m, hm, hle⟩
    rcases hM m hm.isPrime with ⟨s, hs, f, g, hgf, _⟩
    exact hs (hle (Ideal.subset_span ⟨f, g, hgf⟩))
  have h1 : (1 : R) ∈ Submodule.span R S := by
    change (1 : R) ∈ Ideal.span S
    rw [htop]
    trivial
  rcases Submodule.mem_span_set.mp h1 with ⟨c, hc_supp, hc_sum⟩
  have hfg : ∀ s : c.support,
      ∃ (f : M →ₗ[Λ] (Fin r → Λ)) (g : (Fin r → Λ) →ₗ[Λ] M),
        ∀ x : M, g (f x) = algebraMap R Λ s.1 • x :=
    fun s => hc_supp s.2
  choose f g hgf using hfg
  let e : c.support × Fin r ≃ Fin (Fintype.card (c.support × Fin r)) :=
    Fintype.equivFin (c.support × Fin r)
  refine ⟨Fintype.card (c.support × Fin r),
    { toFun := fun x i => f (e.symm i).1 x (e.symm i).2
      map_add' := fun x y => by ext i; simp
      map_smul' := fun a x => by ext i; simp },
    { toFun := fun y =>
        ∑ s : c.support, algebraMap R Λ (c s.1) • g s (fun j => y (e (s, j)))
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply]
        have h : ∀ s : c.support,
            (fun j => y₁ (e (s, j)) + y₂ (e (s, j))) =
              (fun j => y₁ (e (s, j))) + (fun j => y₂ (e (s, j))) := fun _ => rfl
        simp_rw [h, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun a y => by
        simp only [Pi.smul_apply, RingHom.id_apply]
        have h : ∀ s : c.support,
            (fun j => a • y (e (s, j))) = a • (fun j => y (e (s, j))) := fun _ => rfl
        simp_rw [h, map_smul, smul_smul, Algebra.commutes, ← smul_smul, ← Finset.smul_sum] },
    ?_⟩
  intro x
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  have hstep : ∀ s : c.support,
      algebraMap R Λ (c s.1) • g s (f s x) = algebraMap R Λ (c s.1 * s.1) • x := by
    intro s
    rw [hgf s x, smul_smul, ← map_mul]
  simp_rw [hstep, ← Finset.sum_smul, ← map_sum]
  have hsum : (∑ s : c.support, c s.1 * s.1) = 1 := by
    rw [Finset.sum_coe_sort c.support (fun s => c s * s)]
    simpa [Finsupp.sum, smul_eq_mul] using hc_sum
  rw [hsum, map_one, one_smul]

/-- Every locally free `Λ`-module of rank `r` is projective over `Λ`. -/
theorem projective_of_isLocallyFreeOfRank {R Λ M : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] {r : ℕ} (hM : IsLocallyFreeOfRank R Λ M r) :
    Module.Projective Λ M := by
  rcases exists_retract_of_isLocallyFreeOfRank hM with ⟨k, ι, π, h⟩
  exact Module.Projective.of_split ι π (LinearMap.ext h)

/-- Every locally free `Λ`-module of rank `r` is finitely generated over `Λ`. -/
theorem finite_of_isLocallyFreeOfRank {R Λ M : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] {r : ℕ} (hM : IsLocallyFreeOfRank R Λ M r) :
    Module.Finite Λ M := by
  rcases exists_retract_of_isLocallyFreeOfRank hM with ⟨k, ι, π, h⟩
  exact Module.Finite.of_surjective π h.surjective

/-! ### Section 3: Stable Isomorphism and the Locally Free Class Group `Cl(Λ)` -/

/-- Two `Λ`-modules `M` and `N` are stably isomorphic if `M × (Fin k → Λ) ≃ₗ[Λ] N × (Fin k → Λ)`
for some `k : ℕ`. -/
def StablyIso (Λ : Type*) [Ring Λ] {M N : Type*} [AddCommGroup M] [Module Λ M]
    [AddCommGroup N] [Module Λ N] : Prop :=
  ∃ k : ℕ, Nonempty ((M × (Fin k → Λ)) ≃ₗ[Λ] (N × (Fin k → Λ)))

lemma StablyIso.refl (Λ : Type*) [Ring Λ] (M : Type*) [AddCommGroup M] [Module Λ M] :
    StablyIso Λ (M := M) (N := M) :=
  ⟨0, ⟨LinearEquiv.refl Λ _⟩⟩

lemma StablyIso.symm {Λ M N : Type*} [Ring Λ] [AddCommGroup M] [Module Λ M]
    [AddCommGroup N] [Module Λ N] (h : StablyIso Λ (M := M) (N := N)) :
    StablyIso Λ (M := N) (N := M) :=
  let ⟨k, ⟨e⟩⟩ := h
  ⟨k, ⟨e.symm⟩⟩

lemma StablyIso.trans {Λ M N P : Type*} [Ring Λ] [AddCommGroup M] [Module Λ M]
    [AddCommGroup N] [Module Λ N] [AddCommGroup P] [Module Λ P]
    (h₁ : StablyIso Λ (M := M) (N := N)) (h₂ : StablyIso Λ (M := N) (N := P)) :
    StablyIso Λ (M := M) (N := P) := by
  rcases h₁ with ⟨k₁, ⟨e₁⟩⟩
  rcases h₂ with ⟨k₂, ⟨e₂⟩⟩
  let split : (Fin (k₁ + k₂) → Λ) ≃ₗ[Λ] (Fin k₁ → Λ) × (Fin k₂ → Λ) :=
    { toFun := fun f => (fun i => f (Fin.castAdd k₂ i), fun j => f (Fin.natAdd k₁ j))
      invFun := fun p => Fin.addCases p.1 p.2
      left_inv := fun f => by
        ext i
        induction i using Fin.addCases <;> simp
      right_inv := fun ⟨f, g⟩ => by
        ext i <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨k₁ + k₂, ⟨?_⟩⟩
  exact ((((((((((LinearEquiv.refl Λ M).prodCongr split).trans
    (LinearEquiv.prodAssoc Λ M (Fin k₁ → Λ) (Fin k₂ → Λ)).symm).trans
    (e₁.prodCongr (LinearEquiv.refl Λ (Fin k₂ → Λ)))).trans
    (LinearEquiv.prodAssoc Λ N (Fin k₁ → Λ) (Fin k₂ → Λ))).trans
    ((LinearEquiv.refl Λ N).prodCongr (LinearEquiv.prodComm Λ (Fin k₁ → Λ) (Fin k₂ → Λ)))).trans
    (LinearEquiv.prodAssoc Λ N (Fin k₂ → Λ) (Fin k₁ → Λ)).symm).trans
    (e₂.prodCongr (LinearEquiv.refl Λ (Fin k₁ → Λ)))).trans
    (LinearEquiv.prodAssoc Λ P (Fin k₂ → Λ) (Fin k₁ → Λ))).trans
    ((LinearEquiv.refl Λ P).prodCongr (LinearEquiv.prodComm Λ (Fin k₂ → Λ) (Fin k₁ → Λ)))).trans
    ((LinearEquiv.refl Λ P).prodCongr split.symm)

lemma StablyIso.prod {Λ M₁ M₂ N₁ N₂ : Type*} [Ring Λ]
    [AddCommGroup M₁] [Module Λ M₁] [AddCommGroup M₂] [Module Λ M₂]
    [AddCommGroup N₁] [Module Λ N₁] [AddCommGroup N₂] [Module Λ N₂]
    (h₁ : StablyIso Λ (M := M₁) (N := N₁)) (h₂ : StablyIso Λ (M := M₂) (N := N₂)) :
    StablyIso Λ (M := M₁ × M₂) (N := N₁ × N₂) := by
  rcases h₁ with ⟨k₁, ⟨e₁⟩⟩
  rcases h₂ with ⟨k₂, ⟨e₂⟩⟩
  let f : (Fin (k₁ + k₂) → Λ) ≃ₗ[Λ] ((Fin k₁ → Λ) × (Fin k₂ → Λ)) :=
    { toFun := fun v => (fun i => v (Fin.castAdd k₂ i), fun j => v (Fin.natAdd k₁ j))
      invFun := fun p => Fin.addCases p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp
      right_inv := fun p => by
        ext i <;> simp }
  let rearr₁ : ((M₁ × M₂) × ((Fin k₁ → Λ) × (Fin k₂ → Λ))) ≃ₗ[Λ]
      ((M₁ × (Fin k₁ → Λ)) × (M₂ × (Fin k₂ → Λ))) :=
    { toFun := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
      invFun := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let rearr₂ : ((N₁ × (Fin k₁ → Λ)) × (N₂ × (Fin k₂ → Λ))) ≃ₗ[Λ]
      ((N₁ × N₂) × ((Fin k₁ → Λ) × (Fin k₂ → Λ))) :=
    { toFun := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
      invFun := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨k₁ + k₂, ⟨?_⟩⟩
  exact (((LinearEquiv.refl Λ (M₁ × M₂)).prodCongr f).trans rearr₁).trans
    ((e₁.prodCongr e₂).trans (rearr₂.trans ((LinearEquiv.refl Λ (N₁ × N₂)).prodCongr f.symm)))

/-- A bundled locally free `Λ`-module of finite rank in universe `u`. -/
structure LocallyFreeMod (R : Type*) (Λ : Type u) [CommRing R] [Ring Λ] [Algebra R Λ] where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The additive group structure on `carrier`. -/
  addCommGroup : AddCommGroup carrier
  /-- The `Λ`-module structure on `carrier`. -/
  module : Module Λ carrier
  /-- The local rank of the module. -/
  rank : ℕ
  /-- Proof that `carrier` is locally free of rank `rank`. -/
  isLocallyFree : IsLocallyFreeOfRank R Λ carrier rank

attribute [instance] LocallyFreeMod.addCommGroup LocallyFreeMod.module

namespace LocallyFreeMod

/-- The free `Λ`-module of rank `r` as a `LocallyFreeMod`. -/
def free (R : Type*) (Λ : Type u) [CommRing R] [Ring Λ] [Algebra R Λ] (r : ℕ) :
    LocallyFreeMod R Λ where
  carrier := Fin r → Λ
  addCommGroup := inferInstance
  module := inferInstance
  rank := r
  isLocallyFree := isLocallyFreeOfRank_free R Λ r

/-- The direct sum of two `LocallyFreeMod`s. -/
def prod {R : Type*} {Λ : Type u} [CommRing R] [Ring Λ] [Algebra R Λ]
    (P Q : LocallyFreeMod R Λ) : LocallyFreeMod R Λ where
  carrier := P.carrier × Q.carrier
  addCommGroup := inferInstance
  module := inferInstance
  rank := P.rank + Q.rank
  isLocallyFree := isLocallyFreeOfRank_prod P.isLocallyFree Q.isLocallyFree

end LocallyFreeMod

/-- Equivalence relation on formal differences `(P, Q)` of locally free `Λ`-modules defining
the locally free class group `Cl(Λ)`. -/
def ClRel (R : Type*) (Λ : Type u) [CommRing R] [Ring Λ] [Algebra R Λ]
    (x y : LocallyFreeMod R Λ × LocallyFreeMod R Λ) : Prop :=
  ∃ m n : ℕ,
    Nonempty ((x.1.carrier × y.2.carrier × (Fin m → Λ)) ≃ₗ[Λ]
      (y.1.carrier × x.2.carrier × (Fin n → Λ)))

lemma clRel_equivalence (R : Type*) (Λ : Type u) [CommRing R] [Ring Λ] [Algebra R Λ] :
    Equivalence (ClRel R Λ) := by
  have splitEquiv : ∀ {M : Type u} [AddCommGroup M] [Module Λ M] {k : ℕ}
      (ι : M →ₗ[Λ] (Fin k → Λ)) (π : (Fin k → Λ) →ₗ[Λ] M),
      Function.LeftInverse π ι →
      (M × LinearMap.ker π) ≃ₗ[Λ] (Fin k → Λ) := fun ι π hπ =>
    { toFun := fun p => ι p.1 + p.2.1
      invFun := fun v => (π v, ⟨v - ι (π v), by
        rw [LinearMap.mem_ker, map_sub, hπ (π v), sub_self]⟩)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul, smul_add,
          RingHom.id_apply]
      left_inv := fun ⟨m, ⟨v, hv⟩⟩ => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · simp [LinearMap.mem_ker.mp hv, hπ m]
        · simp [LinearMap.mem_ker.mp hv, hπ m]
      right_inv := fun v => by simp }
  have prodFin : ∀ (a b : ℕ),
      ((Fin a → Λ) × (Fin b → Λ)) ≃ₗ[Λ] (Fin (a + b) → Λ) := fun a b =>
    { toFun := fun p => Fin.addCases p.1 p.2
      invFun := fun f => (fun i => f (Fin.castAdd b i), fun j => f (Fin.natAdd a j))
      map_add' := fun p q => by
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
      map_smul' := fun r p => by
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
      left_inv := fun p => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;> simp
      right_inv := fun f => by
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp }
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact ⟨0, 0, ⟨LinearEquiv.refl Λ _⟩⟩
  · intro x y ⟨m, n, ⟨e⟩⟩
    exact ⟨n, m, ⟨e.symm⟩⟩
  · intro x y z ⟨m₁, n₁, ⟨e₁⟩⟩ ⟨m₂, n₂, ⟨e₂⟩⟩
    rcases exists_retract_of_isLocallyFreeOfRank y.1.isLocallyFree with ⟨k₁, ι₁, π₁, hπ₁⟩
    rcases exists_retract_of_isLocallyFreeOfRank y.2.isLocallyFree with ⟨k₂, ι₂, π₂, hπ₂⟩
    let s₁ := splitEquiv ι₁ π₁ hπ₁
    let s₂ := splitEquiv ι₂ π₂ hπ₂
    let dL := (prodFin (m₁ + m₂) (k₁ + k₂)).symm.trans
      ((prodFin m₁ m₂).symm.prodCongr (prodFin k₁ k₂).symm)
    let dR := ((prodFin n₁ n₂).prodCongr (prodFin k₁ k₂)).trans
      (prodFin (n₁ + n₂) (k₁ + k₂))
    let step1 := (LinearEquiv.refl Λ x.1.carrier).prodCongr
      ((LinearEquiv.refl Λ z.2.carrier).prodCongr
        (dL.trans ((LinearEquiv.refl Λ _).prodCongr (s₁.symm.prodCongr s₂.symm))))
    let rL : (x.1.carrier × z.2.carrier ×
        (((Fin m₁ → Λ) × (Fin m₂ → Λ)) ×
          ((y.1.carrier × LinearMap.ker π₁) × (y.2.carrier × LinearMap.ker π₂)))) ≃ₗ[Λ]
        ((x.1.carrier × y.2.carrier × (Fin m₁ → Λ)) ×
          (y.1.carrier × z.2.carrier × (Fin m₂ → Λ)) ×
          (LinearMap.ker π₁ × LinearMap.ker π₂)) :=
      { toFun := fun ⟨x₁, z₂, ⟨⟨fm₁, fm₂⟩, ⟨⟨y₁, c₁⟩, ⟨y₂, c₂⟩⟩⟩⟩ =>
          ⟨⟨x₁, y₂, fm₁⟩, ⟨y₁, z₂, fm₂⟩, ⟨c₁, c₂⟩⟩
        invFun := fun ⟨⟨x₁, y₂, fm₁⟩, ⟨y₁, z₂, fm₂⟩, ⟨c₁, c₂⟩⟩ =>
          ⟨x₁, z₂, ⟨⟨fm₁, fm₂⟩, ⟨⟨y₁, c₁⟩, ⟨y₂, c₂⟩⟩⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let mid := e₁.prodCongr
      (e₂.prodCongr (LinearEquiv.refl Λ (LinearMap.ker π₁ × LinearMap.ker π₂)))
    let rR : ((y.1.carrier × x.2.carrier × (Fin n₁ → Λ)) ×
        (z.1.carrier × y.2.carrier × (Fin n₂ → Λ)) ×
        (LinearMap.ker π₁ × LinearMap.ker π₂)) ≃ₗ[Λ]
        (z.1.carrier × x.2.carrier ×
          (((Fin n₁ → Λ) × (Fin n₂ → Λ)) ×
            ((y.1.carrier × LinearMap.ker π₁) × (y.2.carrier × LinearMap.ker π₂)))) :=
      { toFun := fun ⟨⟨y₁, x₂, fn₁⟩, ⟨z₁, y₂, fn₂⟩, ⟨c₁, c₂⟩⟩ =>
          ⟨z₁, x₂, ⟨⟨fn₁, fn₂⟩, ⟨⟨y₁, c₁⟩, ⟨y₂, c₂⟩⟩⟩⟩
        invFun := fun ⟨z₁, x₂, ⟨⟨fn₁, fn₂⟩, ⟨⟨y₁, c₁⟩, ⟨y₂, c₂⟩⟩⟩⟩ =>
          ⟨⟨y₁, x₂, fn₁⟩, ⟨z₁, y₂, fn₂⟩, ⟨c₁, c₂⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let step5 := (LinearEquiv.refl Λ z.1.carrier).prodCongr
      ((LinearEquiv.refl Λ x.2.carrier).prodCongr
        (((LinearEquiv.refl Λ _).prodCongr (s₁.prodCongr s₂)).trans dR))
    exact ⟨m₁ + m₂ + (k₁ + k₂), n₁ + n₂ + (k₁ + k₂),
      ⟨step1.trans (rL.trans (mid.trans (rR.trans step5)))⟩⟩

/-- The setoid defining the locally free class group `Cl(Λ)`. -/
def clSetoid (R : Type*) (Λ : Type u) [CommRing R] [Ring Λ] [Algebra R Λ] :
    Setoid (LocallyFreeMod R Λ × LocallyFreeMod R Λ) :=
  ⟨ClRel R Λ, clRel_equivalence R Λ⟩

/-- The locally free class group `Cl(Λ)` of an `R`-algebra `Λ`, defined as the Grothendieck
group of locally free `Λ`-modules modulo free modules. -/
def LocallyFreeClassGroup (R : Type*) (Λ : Type u) [CommRing R] [Ring Λ] [Algebra R Λ] :
    Type (u + 1) :=
  Quotient (clSetoid R Λ)

namespace LocallyFreeClassGroup

variable {R : Type*} {Λ : Type u} [CommRing R] [Ring Λ] [Algebra R Λ]

/-- The class `[P] ∈ Cl(Λ)` of a locally free `Λ`-module `P`. -/
def of (P : LocallyFreeMod R Λ) : LocallyFreeClassGroup R Λ :=
  Quotient.mk (clSetoid R Λ) (P, LocallyFreeMod.free R Λ 0)

lemma add_wd {x₁ x₂ y₁ y₂ : LocallyFreeMod R Λ × LocallyFreeMod R Λ}
    (hx : ClRel R Λ x₁ x₂) (hy : ClRel R Λ y₁ y₂) :
    ClRel R Λ (x₁.1.prod y₁.1, x₁.2.prod y₁.2) (x₂.1.prod y₂.1, x₂.2.prod y₂.2) := by
  rcases hx with ⟨m₁, n₁, ⟨e₁⟩⟩
  rcases hy with ⟨m₂, n₂, ⟨e₂⟩⟩
  let splitFin (a b : ℕ) : (Fin (a + b) → Λ) ≃ₗ[Λ] (Fin a → Λ) × (Fin b → Λ) :=
    { toFun := fun f => (fun i => f (Fin.castAdd b i), fun j => f (Fin.natAdd a j))
      invFun := fun p => Fin.addCases p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
      right_inv := fun p => by
        ext i <;> simp }
  let rearrange (A₁ B₁ A₂ B₂ : Type u) [AddCommGroup A₁] [Module Λ A₁]
      [AddCommGroup B₁] [Module Λ B₁] [AddCommGroup A₂] [Module Λ A₂]
      [AddCommGroup B₂] [Module Λ B₂] (a b : ℕ) :
      ((A₁ × B₁) × (A₂ × B₂) × (Fin (a + b) → Λ)) ≃ₗ[Λ]
        (A₁ × A₂ × (Fin a → Λ)) × (B₁ × B₂ × (Fin b → Λ)) :=
    { toFun := fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, f⟩ =>
        ((a₁, a₂, (splitFin a b f).1), (b₁, b₂, (splitFin a b f).2))
      invFun := fun ⟨⟨a₁, a₂, f₁⟩, ⟨b₁, b₂, f₂⟩⟩ =>
        ((a₁, b₁), (a₂, b₂), (splitFin a b).symm (f₁, f₂))
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      left_inv := fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, f⟩ => by simp
      right_inv := fun ⟨⟨a₁, a₂, f₁⟩, ⟨b₁, b₂, f₂⟩⟩ => by simp }
  exact ⟨m₁ + m₂, n₁ + n₂,
    ⟨((rearrange x₁.1.carrier y₁.1.carrier x₂.2.carrier y₂.2.carrier m₁ m₂).trans
      (e₁.prodCongr e₂)).trans
      (rearrange x₂.1.carrier y₂.1.carrier x₁.2.carrier y₁.2.carrier n₁ n₂).symm⟩⟩

instance : Zero (LocallyFreeClassGroup R Λ) :=
  ⟨Quotient.mk (clSetoid R Λ) (LocallyFreeMod.free R Λ 0, LocallyFreeMod.free R Λ 0)⟩

instance : Add (LocallyFreeClassGroup R Λ) :=
  ⟨Quotient.lift₂
    (fun (x y : LocallyFreeMod R Λ × LocallyFreeMod R Λ) =>
      Quotient.mk (clSetoid R Λ) (x.1.prod y.1, x.2.prod y.2))
    (fun _ _ _ _ hx hy => Quotient.sound (add_wd hx hy))⟩

instance : Neg (LocallyFreeClassGroup R Λ) :=
  ⟨Quotient.lift
    (fun (x : LocallyFreeMod R Λ × LocallyFreeMod R Λ) =>
      Quotient.mk (clSetoid R Λ) (x.2, x.1))
    (fun x y h => Quotient.sound <| by
      rcases h with ⟨m, n, ⟨e⟩⟩
      exact ⟨n, m, ⟨{
        toFun := fun ⟨q, p, f⟩ =>
          let r := e.symm ⟨p, q, f⟩
          ⟨r.2.1, r.1, r.2.2⟩
        invFun := fun ⟨q, p, f⟩ =>
          let r := e ⟨p, q, f⟩
          ⟨r.2.1, r.1, r.2.2⟩
        map_add' := fun a b => by
          have hab : (a.2.1 + b.2.1, a.1 + b.1, a.2.2 + b.2.2) =
              (a.2.1, a.1, a.2.2) + (b.2.1, b.1, b.2.2) := rfl
          change _ = _
          simp only [Prod.fst_add, Prod.snd_add, hab, map_add]; rfl
        map_smul' := fun c a => by
          have hca : (c • a.2.1, c • a.1, c • a.2.2) = c • (a.2.1, a.1, a.2.2) := rfl
          change _ = _
          simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, hca, map_smul]; rfl
        left_inv := fun ⟨q, p, f⟩ => by simp
        right_inv := fun ⟨q, p, f⟩ => by simp }⟩⟩)⟩

instance : AddCommGroup (LocallyFreeClassGroup R Λ) where
  add_assoc a b c := by
    induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
    induction c using Quotient.inductionOn with | h z =>
    exact Quotient.sound ⟨0, 0, ⟨{
      toFun := fun ⟨⟨⟨p₁, p₂⟩, p₃⟩, ⟨q₁, ⟨q₂, q₃⟩⟩, f⟩ => ⟨⟨p₁, ⟨p₂, p₃⟩⟩, ⟨⟨q₁, q₂⟩, q₃⟩, f⟩
      invFun := fun ⟨⟨p₁, ⟨p₂, p₃⟩⟩, ⟨⟨q₁, q₂⟩, q₃⟩, f⟩ => ⟨⟨⟨p₁, p₂⟩, p₃⟩, ⟨q₁, ⟨q₂, q₃⟩⟩, f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩⟩
  zero_add a := by
    induction a using Quotient.inductionOn with | h x =>
    exact Quotient.sound ⟨0, 0, ⟨{
      toFun := fun ⟨⟨z, p⟩, q, f⟩ => ⟨p, ⟨z, q⟩, f⟩
      invFun := fun ⟨p, ⟨z, q⟩, f⟩ => ⟨⟨z, p⟩, q, f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩⟩
  add_zero a := by
    induction a using Quotient.inductionOn with | h x =>
    exact Quotient.sound ⟨0, 0, ⟨{
      toFun := fun ⟨⟨p, z⟩, q, f⟩ => ⟨p, ⟨q, z⟩, f⟩
      invFun := fun ⟨p, ⟨q, z⟩, f⟩ => ⟨⟨p, z⟩, q, f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩⟩
  add_comm a b := by
    induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
    exact Quotient.sound ⟨0, 0, ⟨{
      toFun := fun ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩, f⟩ => ⟨⟨p₂, p₁⟩, ⟨q₂, q₁⟩, f⟩
      invFun := fun ⟨⟨p₂, p₁⟩, ⟨q₂, q₁⟩, f⟩ => ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩, f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩⟩
  neg_add_cancel a := by
    induction a using Quotient.inductionOn with | h x =>
    exact Quotient.sound ⟨0, 0, ⟨{
      toFun := fun ⟨⟨q, p⟩, z, f⟩ => ⟨z, ⟨p, q⟩, f⟩
      invFun := fun ⟨z, ⟨p, q⟩, f⟩ => ⟨⟨q, p⟩, z, f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩⟩
  sub := fun a b => a + -b
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Every free module represents `0` in `Cl(Λ)`. -/
lemma of_free (r : ℕ) : of (LocallyFreeMod.free R Λ r) = 0 :=
  Quotient.sound ⟨0, r, ⟨{
    toFun := fun ⟨v, z₁, z₂⟩ => ⟨z₁, z₂, v⟩
    invFun := fun ⟨z₁, z₂, v⟩ => ⟨v, z₁, z₂⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }⟩⟩

/-- The class map `of` sends direct sums to sums in `Cl(Λ)`. -/
lemma of_prod (P Q : LocallyFreeMod R Λ) : of (P.prod Q) = of P + of Q :=
  Quotient.sound ⟨0, 0, ⟨{
    toFun := fun ⟨pq, ⟨_, _⟩, f⟩ => ⟨pq, f, f⟩
    invFun := fun ⟨pq, z, f⟩ => ⟨pq, ⟨z, z⟩, f⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun ⟨_pq, ⟨_z₁, _z₂⟩, _f⟩ =>
      Prod.ext rfl (Prod.ext (Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)) rfl)
    right_inv := fun ⟨_pq, _z, _f⟩ =>
      Prod.ext rfl (Prod.ext (funext fun i => i.elim0) rfl) }⟩⟩

/-- Two locally free modules have the same class in `Cl(Λ)` if and only if they become
isomorphic after adding finitely generated free modules. -/
theorem of_eq_iff_exists_free (P Q : LocallyFreeMod R Λ) :
    of P = of Q ↔
      ∃ m n : ℕ, Nonempty ((P.carrier × (Fin m → Λ)) ≃ₗ[Λ] (Q.carrier × (Fin n → Λ))) := by
  let drop (M : Type u) [AddCommGroup M] [Module Λ M] (k : ℕ) :
      (M × (Fin 0 → Λ) × (Fin k → Λ)) ≃ₗ[Λ] (M × (Fin k → Λ)) :=
    { toFun := fun ⟨m, _, f⟩ => ⟨m, f⟩
      invFun := fun ⟨m, f⟩ => ⟨m, fun i => i.elim0, f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨_, _, _⟩ =>
        Prod.ext rfl (Prod.ext (funext fun i => i.elim0) rfl)
      right_inv := fun ⟨_, _⟩ => rfl }
  constructor
  · intro h
    rcases Quotient.exact h with ⟨m, n, ⟨e⟩⟩
    exact ⟨m, n, ⟨((drop P.carrier m).symm.trans e).trans (drop Q.carrier n)⟩⟩
  · rintro ⟨m, n, ⟨e⟩⟩
    exact Quotient.sound ⟨m, n, ⟨((drop P.carrier m).trans e).trans (drop Q.carrier n).symm⟩⟩

/-- Over a torsion-free algebra with `StrongRankCondition` over an integral domain `R`,
two locally free modules of the same rank have the same class in `Cl(Λ)` if and only if
they are stably isomorphic. -/
theorem of_eq_iff_stablyIso [IsDomain R] [Module.IsTorsionFree R Λ] [StrongRankCondition Λ]
    (P Q : LocallyFreeMod R Λ) (hrk : P.rank = Q.rank) :
    of P = of Q ↔ StablyIso Λ (M := P.carrier) (N := Q.carrier) := by
  rw [of_eq_iff_exists_free]
  constructor
  · rintro ⟨m, n, ⟨e⟩⟩
    have hbot : (⊥ : Ideal R).IsPrime := by
      refine ⟨?_, fun {x y} hxy => ?_⟩
      · rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_bot]
        exact one_ne_zero
      · simp only [Ideal.mem_bot] at hxy ⊢
        exact mul_eq_zero.mp hxy
    have rank_add_le : ∀ (A B : LocallyFreeMod R Λ) (a b : ℕ),
        ((A.carrier × (Fin a → Λ)) ≃ₗ[Λ] (B.carrier × (Fin b → Λ))) →
        A.rank + a ≤ B.rank + b := by
      intro A B a b eAB
      rcases A.isLocallyFree ⊥ hbot with ⟨s₁, hs₁, f₁, g₁, _, hfg₁⟩
      rcases B.isLocallyFree ⊥ hbot with ⟨s₂, hs₂, f₂, g₂, hgf₂, _⟩
      have hs₁' : s₁ ≠ 0 := by simpa [Ideal.mem_bot] using hs₁
      have hs₂' : s₂ ≠ 0 := by simpa [Ideal.mem_bot] using hs₂
      let ψ : ((Fin A.rank → Λ) × (Fin a → Λ)) →ₗ[Λ] ((Fin B.rank → Λ) × (Fin b → Λ)) :=
        (f₂.prodMap LinearMap.id).comp (eAB.toLinearMap.comp (g₁.prodMap LinearMap.id))
      have hψ : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have h1 : f₂ (eAB (g₁ x.1, x.2)).1 = 0 := congrArg Prod.fst hx
        have h2 : (eAB (g₁ x.1, x.2)).2 = 0 := congrArg Prod.snd hx
        have hy : algebraMap R Λ s₂ • eAB (g₁ x.1, x.2) = 0 := by
          apply Prod.ext
          · change algebraMap R Λ s₂ • (eAB (g₁ x.1, x.2)).1 = 0
            rw [← hgf₂, h1, map_zero]
          · change algebraMap R Λ s₂ • (eAB (g₁ x.1, x.2)).2 = 0
            rw [h2, smul_zero]
        have hx' : algebraMap R Λ s₂ • (g₁ x.1, x.2) = 0 := by
          apply eAB.injective
          rw [map_smul, hy, map_zero]
        have hx1 : algebraMap R Λ s₂ • g₁ x.1 = 0 := congrArg Prod.fst hx'
        have hx2 : algebraMap R Λ s₂ • x.2 = 0 := congrArg Prod.snd hx'
        apply Prod.ext
        · funext i
          have hfx1 : algebraMap R Λ s₂ • (algebraMap R Λ s₁ • x.1) = 0 := by
            rw [← hfg₁, ← map_smul, hx1, map_zero]
          have hi : (s₂ * s₁) • x.1 i = 0 := by
            have := congrFun hfx1 i
            simpa [Algebra.smul_def, mul_assoc] using this
          exact (smul_eq_zero.mp hi).resolve_left (mul_ne_zero hs₂' hs₁')
        · funext j
          have hj : s₂ • x.2 j = 0 := by
            have := congrFun hx2 j
            simpa [Algebra.smul_def] using this
          exact (smul_eq_zero.mp hj).resolve_left hs₂'
      let mkEquiv : ∀ p q : ℕ, (Fin (p + q) → Λ) ≃ₗ[Λ] ((Fin p → Λ) × (Fin q → Λ)) :=
        fun p q => {
          toFun := fun v => (fun i => v (finSumFinEquiv (Sum.inl i)),
            fun j => v (finSumFinEquiv (Sum.inr j)))
          invFun := fun u k => Sum.elim u.1 u.2 (finSumFinEquiv.symm k)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun v => funext fun k => by
            dsimp only
            rcases h : finSumFinEquiv.symm k with i | j <;>
            · simp only [Sum.elim_inl, Sum.elim_inr]
              rw [← h, Equiv.apply_symm_apply]
          right_inv := fun u => Prod.ext
            (funext fun i => by simp)
            (funext fun j => by simp) }
      let φ : (Fin (A.rank + a) → Λ) →ₗ[Λ] (Fin (B.rank + b) → Λ) :=
        (mkEquiv B.rank b).symm.toLinearMap.comp (ψ.comp (mkEquiv A.rank a).toLinearMap)
      have hφ : Function.Injective φ :=
        (mkEquiv B.rank b).symm.injective.comp (hψ.comp (mkEquiv A.rank a).injective)
      exact le_of_fin_injective Λ φ hφ
    have hle₁ := rank_add_le P Q m n e
    have hle₂ := rank_add_le Q P n m e.symm
    have hmn : m = n := by omega
    subst hmn
    exact ⟨m, ⟨e⟩⟩
  · rintro ⟨k, ⟨e⟩⟩
    exact ⟨k, k, ⟨e⟩⟩

end LocallyFreeClassGroup

/-! ### Section 4: Milnor Patching for Pullback Squares of Rings -/

/-- A Milnor square of rings is a Cartesian (pullback) square `Λ → Λ₁`, `Λ → Λ₂`,
`j₁ : Λ₁ → Λbar`, `j₂ : Λ₂ → Λbar` with `j₁` surjective. -/
structure MilnorSquare (Λ Λ₁ Λ₂ Λbar : Type*) [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar] where
  /-- The map `Λ →+* Λ₁`. -/
  i₁ : Λ →+* Λ₁
  /-- The map `Λ →+* Λ₂`. -/
  i₂ : Λ →+* Λ₂
  /-- The surjective map `Λ₁ →+* Λbar`. -/
  j₁ : Λ₁ →+* Λbar
  /-- The map `Λ₂ →+* Λbar`. -/
  j₂ : Λ₂ →+* Λbar
  /-- Commutativity of the square. -/
  comm : j₁.comp i₁ = j₂.comp i₂
  /-- Surjectivity of `j₁`. -/
  j₁_surjective : Function.Surjective j₁
  /-- Uniqueness in the pullback property: `(i₁, i₂)` is jointly injective. -/
  inj : ∀ a b : Λ, i₁ a = i₁ b → i₂ a = i₂ b → a = b
  /-- Existence in the pullback property: any compatible pair lifts to `Λ`. -/
  pullback : ∀ (x₁ : Λ₁) (x₂ : Λ₂), j₁ x₁ = j₂ x₂ → ∃ a : Λ, i₁ a = x₁ ∧ i₂ a = x₂

/-- The Milnor-patched left `Λ`-module
`M(u) = {(x₁, x₂) ∈ Λ₁ × Λ₂ | j₁(x₁) = j₂(x₂) * u}` associated to a unit `u ∈ Λbarˣ`. -/
structure MilnorModule {Λ Λ₁ Λ₂ Λbar : Type*} [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) (u : Λbarˣ) where
  /-- First component in `Λ₁`. -/
  fst : Λ₁
  /-- Second component in `Λ₂`. -/
  snd : Λ₂
  /-- Compatibility condition `j₁(fst) = j₂(snd) * u`. -/
  compat : S.j₁ fst = S.j₂ snd * (u : Λbar)

namespace MilnorModule

variable {Λ Λ₁ Λ₂ Λbar : Type*} [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
variable {S : MilnorSquare Λ Λ₁ Λ₂ Λbar} {u : Λbarˣ}

@[ext]
lemma ext {x y : MilnorModule S u} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

instance : Zero (MilnorModule S u) := ⟨⟨0, 0, by simp⟩⟩

instance : Add (MilnorModule S u) :=
  ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd, by
    rw [map_add, map_add, x.compat, y.compat, add_mul]⟩⟩

instance : Neg (MilnorModule S u) :=
  ⟨fun x => ⟨-x.fst, -x.snd, by rw [map_neg, map_neg, x.compat, neg_mul]⟩⟩

instance : AddCommGroup (MilnorModule S u) where
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  add_comm x y := by ext <;> exact add_comm _ _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  sub := fun x y => x + -y
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul Λ (MilnorModule S u) :=
  ⟨fun c x => ⟨S.i₁ c * x.fst, S.i₂ c * x.snd, by
    have hcomm : S.j₁ (S.i₁ c) = S.j₂ (S.i₂ c) := RingHom.congr_fun S.comm c
    rw [map_mul, map_mul, x.compat, hcomm, mul_assoc]⟩⟩

instance : Module Λ (MilnorModule S u) where
  one_smul x := by
    ext
    · change S.i₁ 1 * x.fst = x.fst; simp
    · change S.i₂ 1 * x.snd = x.snd; simp
  mul_smul a b x := by
    ext
    · change S.i₁ (a * b) * x.fst = S.i₁ a * (S.i₁ b * x.fst); simp [mul_assoc]
    · change S.i₂ (a * b) * x.snd = S.i₂ a * (S.i₂ b * x.snd); simp [mul_assoc]
  smul_zero a := by
    ext
    · change S.i₁ a * 0 = 0; simp
    · change S.i₂ a * 0 = 0; simp
  smul_add a x y := by
    ext
    · change S.i₁ a * (x.fst + y.fst) = S.i₁ a * x.fst + S.i₁ a * y.fst; rw [mul_add]
    · change S.i₂ a * (x.snd + y.snd) = S.i₂ a * x.snd + S.i₂ a * y.snd; rw [mul_add]
  add_smul a b x := by
    ext
    · change S.i₁ (a + b) * x.fst = S.i₁ a * x.fst + S.i₁ b * x.fst; rw [map_add, add_mul]
    · change S.i₂ (a + b) * x.snd = S.i₂ a * x.snd + S.i₂ b * x.snd; rw [map_add, add_mul]
  zero_smul x := by
    ext
    · change S.i₁ 0 * x.fst = 0; simp
    · change S.i₂ 0 * x.snd = 0; simp

end MilnorModule

/-- For `u = 1`, the Milnor-patched module `MilnorModule S 1` is free of rank `1` over `Λ`. -/
lemma milnorModule_one_equiv {Λ Λ₁ Λ₂ Λbar : Type*} [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) :
    Nonempty (MilnorModule S 1 ≃ₗ[Λ] Λ) := by
  let f : Λ →ₗ[Λ] MilnorModule S 1 :=
    { toFun := fun a => ⟨S.i₁ a, S.i₂ a, by simpa using RingHom.congr_fun S.comm a⟩
      map_add' := fun a b => by ext <;> exact map_add _ a b
      map_smul' := fun c a => by ext <;> exact map_mul _ c a }
  have hbij : Function.Bijective f :=
    ⟨fun a b h => S.inj a b (congrArg MilnorModule.fst h) (congrArg MilnorModule.snd h),
     fun x => by
       rcases S.pullback x.fst x.snd (by simpa using x.compat) with ⟨a, h₁, h₂⟩
       exact ⟨a, MilnorModule.ext h₁ h₂⟩⟩
  exact ⟨(LinearEquiv.ofBijective f hbij).symm⟩

/-- Double-coset invariance: if `u = j₂(g₂) * v * j₁(g₁)` with `g₁ ∈ Λ₁ˣ` and `g₂ ∈ Λ₂ˣ`,
then `MilnorModule S u ≃ₗ[Λ] MilnorModule S v`. -/
lemma milnorModule_equiv_of_doubleCoset {Λ Λ₁ Λ₂ Λbar : Type*}
    [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) {u v : Λbarˣ} (g₁ : Λ₁ˣ) (g₂ : Λ₂ˣ)
    (h : u = Units.map S.j₂.toMonoidHom g₂ * v * Units.map S.j₁.toMonoidHom g₁) :
    Nonempty (MilnorModule S u ≃ₗ[Λ] MilnorModule S v) := by
  have hu : (u : Λbar) = S.j₂ (g₂ : Λ₂) * (v : Λbar) * S.j₁ (g₁ : Λ₁) := by
    rw [h]
    simp
  refine ⟨{
    toFun := fun x => ⟨x.fst * (g₁⁻¹ : Λ₁ˣ), x.snd * (g₂ : Λ₂ˣ), by
      rw [map_mul, x.compat, hu, map_mul]
      calc
        S.j₂ x.snd * (S.j₂ (g₂ : Λ₂) * (v : Λbar) * S.j₁ (g₁ : Λ₁)) * S.j₁ (g₁⁻¹ : Λ₁ˣ)
            = S.j₂ x.snd * S.j₂ (g₂ : Λ₂) * (v : Λbar) * (S.j₁ (g₁ : Λ₁) * S.j₁ (g₁⁻¹ : Λ₁ˣ)) := by
              simp only [mul_assoc]
        _ = S.j₂ x.snd * S.j₂ (g₂ : Λ₂) * (v : Λbar) * S.j₁ ((g₁ : Λ₁) * (g₁⁻¹ : Λ₁ˣ)) := by
              rw [← map_mul S.j₁]
        _ = S.j₂ x.snd * S.j₂ (g₂ : Λ₂) * (v : Λbar) := by
              simp⟩
    invFun := fun y => ⟨y.fst * (g₁ : Λ₁ˣ), y.snd * (g₂⁻¹ : Λ₂ˣ), by
      rw [map_mul, y.compat, map_mul, hu]
      calc
        S.j₂ y.snd * (v : Λbar) * S.j₁ (g₁ : Λ₁)
            = S.j₂ y.snd * S.j₂ ((g₂⁻¹ : Λ₂ˣ) * (g₂ : Λ₂)) * (v : Λbar) * S.j₁ (g₁ : Λ₁) := by
              simp
        _ = S.j₂ y.snd * (S.j₂ (g₂⁻¹ : Λ₂ˣ) * S.j₂ (g₂ : Λ₂)) * (v : Λbar) * S.j₁ (g₁ : Λ₁) := by
              rw [map_mul]
        _ = S.j₂ y.snd * S.j₂ (g₂⁻¹ : Λ₂ˣ) * (S.j₂ (g₂ : Λ₂) * (v : Λbar) * S.j₁ (g₁ : Λ₁)) := by
              simp only [mul_assoc]⟩
    map_add' := fun x y => by
      ext
      · exact add_mul x.fst y.fst (g₁⁻¹ : Λ₁ˣ)
      · exact add_mul x.snd y.snd (g₂ : Λ₂ˣ)
    map_smul' := fun c x => by
      ext
      · exact mul_assoc (S.i₁ c) x.fst (g₁⁻¹ : Λ₁ˣ)
      · exact mul_assoc (S.i₂ c) x.snd (g₂ : Λ₂ˣ)
    left_inv := fun x => by
      ext
      · simp [mul_assoc]
      · simp [mul_assoc]
    right_inv := fun y => by
      ext
      · simp [mul_assoc]
      · simp [mul_assoc] }⟩

/-- Whitehead stabilization for Milnor-patched modules:
`MilnorModule S u × MilnorModule S v ≃ₗ[Λ] MilnorModule S (u * v) × Λ`. -/
theorem milnorModule_prod_equiv {Λ Λ₁ Λ₂ Λbar : Type*}
    [Ring Λ] [Ring Λ₁] [Ring Λ₂] [Ring Λbar]
    (S : MilnorSquare Λ Λ₁ Λ₂ Λbar) (u v : Λbarˣ) :
    Nonempty ((MilnorModule S u × MilnorModule S v) ≃ₗ[Λ]
      (MilnorModule S (u * v) × Λ)) := by
  obtain ⟨e1⟩ := milnorModule_one_equiv S
  obtain ⟨a, ha⟩ := S.j₁_surjective (v : Λbar)
  obtain ⟨b, hb⟩ := S.j₁_surjective ((v⁻¹ : Λbarˣ) : Λbar)
  let e12 : Λ₁ → (Λ₁ × Λ₁) → (Λ₁ × Λ₁) := fun t p => (p.1, p.1 * t + p.2)
  let e21 : Λ₁ → (Λ₁ × Λ₁) → (Λ₁ × Λ₁) := fun t p => (p.1 + p.2 * t, p.2)
  let f : Λ₁ × Λ₁ → Λ₁ × Λ₁ :=
    fun p => e12 (-1) (e21 1 (e12 (-1) (e12 a (e21 (-b) (e12 a p)))))
  let g : Λ₁ × Λ₁ → Λ₁ × Λ₁ :=
    fun p => e12 (-a) (e21 b (e12 (-a) (e12 1 (e21 (-1) (e12 1 p)))))
  have he12_inv : ∀ t p, e12 (-t) (e12 t p) = p := fun t p => by
    ext <;> simp [e12, mul_neg, neg_add_cancel_left]
  have he21_inv : ∀ t p, e21 (-t) (e21 t p) = p := fun t p => by
    ext <;> simp [e21, mul_neg, add_neg_cancel_right]
  have he12_inv' : ∀ t p, e12 t (e12 (-t) p) = p := fun t p => by
    simpa [neg_neg] using he12_inv (-t) p
  have he21_inv' : ∀ t p, e21 t (e21 (-t) p) = p := fun t p => by
    simpa [neg_neg] using he21_inv (-t) p
  have hgf : ∀ p, g (f p) = p := fun p => by
    simp only [f, g, he12_inv', he21_inv, he12_inv, he21_inv']
  have hfg : ∀ p, f (g p) = p := fun p => by
    simp only [f, g, he12_inv, he21_inv', he12_inv', he21_inv]
  have he12_add : ∀ t p q, e12 t (p + q) = e12 t p + e12 t q := fun t p q => by
    ext
    · rfl
    · simp only [e12, Prod.fst_add, Prod.snd_add, add_mul]; abel
  have he21_add : ∀ t p q, e21 t (p + q) = e21 t p + e21 t q := fun t p q => by
    ext
    · simp only [e21, Prod.fst_add, Prod.snd_add, add_mul]; abel
    · rfl
  have hf_add : ∀ p q, f (p + q) = f p + f q := fun p q => by
    simp only [f, he12_add, he21_add]
  have he12_smul : ∀ (t : Λ₁) (c : Λ) (p : Λ₁ × Λ₁),
      e12 t (S.i₁ c * p.1, S.i₁ c * p.2) = (S.i₁ c * (e12 t p).1, S.i₁ c * (e12 t p).2) :=
    fun t c p => by
      ext
      · rfl
      · simp only [e12, mul_assoc, mul_add]
  have he21_smul : ∀ (t : Λ₁) (c : Λ) (p : Λ₁ × Λ₁),
      e21 t (S.i₁ c * p.1, S.i₁ c * p.2) = (S.i₁ c * (e21 t p).1, S.i₁ c * (e21 t p).2) :=
    fun t c p => by
      ext
      · simp only [e21, mul_assoc, mul_add]
      · rfl
  have hf_smul : ∀ (c : Λ) (p : Λ₁ × Λ₁),
      f (S.i₁ c * p.1, S.i₁ c * p.2) = (S.i₁ c * (f p).1, S.i₁ c * (f p).2) := fun c p => by
    simp only [f, he12_smul, he21_smul]
  have hf_j₁ : ∀ p : Λ₁ × Λ₁,
      S.j₁ (f p).1 = S.j₁ p.1 * (v : Λbar) ∧
      S.j₁ (f p).2 = S.j₁ p.2 * ((v⁻¹ : Λbarˣ) : Λbar) := fun p => by
    have hv1 : (v : Λbar) * ((v⁻¹ : Λbarˣ) : Λbar) = 1 := Units.mul_inv v
    have hv2 : ((v⁻¹ : Λbarˣ) : Λbar) * (v : Λbar) = 1 := Units.inv_mul v
    constructor
    · simp only [f, e12, e21, map_add, map_mul, map_neg, ha, hb,
        add_mul, mul_neg, mul_one, neg_mul, mul_assoc, hv1, hv2]
      abel
    · simp only [f, e12, e21, map_add, map_mul, map_neg, ha, hb,
        add_mul, mul_neg, mul_one, neg_mul, mul_assoc, hv1, hv2]
      abel
  have hg_j₁ : ∀ q : Λ₁ × Λ₁,
      S.j₁ (g q).1 = S.j₁ q.1 * ((v⁻¹ : Λbarˣ) : Λbar) ∧
      S.j₁ (g q).2 = S.j₁ q.2 * (v : Λbar) := fun q => by
    have h := hf_j₁ (g q)
    rw [hfg q] at h
    constructor
    · calc S.j₁ (g q).1 = S.j₁ (g q).1 * ((v : Λbar) * ((v⁻¹ : Λbarˣ) : Λbar)) := by
            rw [Units.mul_inv, mul_one]
        _ = (S.j₁ (g q).1 * (v : Λbar)) * ((v⁻¹ : Λbarˣ) : Λbar) := by rw [mul_assoc]
        _ = S.j₁ q.1 * ((v⁻¹ : Λbarˣ) : Λbar) := by rw [← h.1]
    · calc S.j₁ (g q).2 = S.j₁ (g q).2 * (((v⁻¹ : Λbarˣ) : Λbar) * (v : Λbar)) := by
            rw [Units.inv_mul, mul_one]
        _ = (S.j₁ (g q).2 * ((v⁻¹ : Λbarˣ) : Λbar)) * (v : Λbar) := by rw [mul_assoc]
        _ = S.j₁ q.2 * (v : Λbar) := by rw [← h.2]
  let euv : (MilnorModule S u × MilnorModule S v) ≃ₗ[Λ]
      (MilnorModule S (u * v) × MilnorModule S 1) :=
    { toFun := fun xy =>
        (⟨(f (xy.1.fst, xy.2.fst)).1, xy.1.snd, by
            rw [(hf_j₁ _).1, xy.1.compat, mul_assoc, Units.val_mul]⟩,
         ⟨(f (xy.1.fst, xy.2.fst)).2, xy.2.snd, by
            rw [(hf_j₁ _).2, xy.2.compat, mul_assoc, Units.mul_inv, Units.val_one]⟩)
      invFun := fun xy =>
        (⟨(g (xy.1.fst, xy.2.fst)).1, xy.1.snd, by
            rw [(hg_j₁ _).1, xy.1.compat, Units.val_mul, mul_assoc, mul_assoc,
              Units.mul_inv, mul_one]⟩,
         ⟨(g (xy.1.fst, xy.2.fst)).2, xy.2.snd, by
            rw [(hg_j₁ _).2, xy.2.compat, Units.val_one, mul_one]⟩)
      map_add' := fun x y => by
        have hadd := hf_add (x.1.fst, x.2.fst) (y.1.fst, y.2.fst)
        ext
        · exact congrArg Prod.fst hadd
        · rfl
        · exact congrArg Prod.snd hadd
        · rfl
      map_smul' := fun c x => by
        have hsmul := hf_smul c (x.1.fst, x.2.fst)
        ext
        · exact congrArg Prod.fst hsmul
        · rfl
        · exact congrArg Prod.snd hsmul
        · rfl
      left_inv := fun xy => by
        have h := hgf (xy.1.fst, xy.2.fst)
        ext
        · exact congrArg Prod.fst h
        · rfl
        · exact congrArg Prod.snd h
        · rfl
      right_inv := fun xy => by
        have h := hfg (xy.1.fst, xy.2.fst)
        ext
        · exact congrArg Prod.fst h
        · rfl
        · exact congrArg Prod.snd h
        · rfl }
  exact ⟨euv.trans (LinearEquiv.prodCongr (LinearEquiv.refl Λ _) e1)⟩

/-! ### Section 5: Swan's Reduced-Norm Surjectivity and Characterization -/

/-- The diagonal matrix in `GL_n(R)` with `u : Rˣ` in the `(0, 0)` entry and `1` on the
remaining diagonal entries. -/
def diagUnitGL {R : Type*} [CommRing R] (n : ℕ) [NeZero n] (u : Rˣ) : GL (Fin n) R where
  val := Matrix.diagonal (fun i : Fin n => if i = 0 then (u : R) else 1)
  inv := Matrix.diagonal (fun i : Fin n => if i = 0 then (↑u⁻¹ : R) else 1)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    split_ifs <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    split_ifs <;> simp

lemma det_diagUnitGL {R : Type*} [CommRing R] (n : ℕ) [NeZero n] (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (diagUnitGL n u) = u := by
  ext
  simp [diagUnitGL, Matrix.GeneralLinearGroup.det, Matrix.det_diagonal]

/-- Lifting local matrices in `GL_n(R / p^{e(p)})` with a common global unit determinant to
`GL_n(R)`, deduced from Eichler's strong approximation `eichler_strongApprox_SL`. -/
theorem exists_lift_GL_of_det_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    (n : ℕ) [NeZero n]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (g : ∀ p ∈ S, GL (Fin n) (R ⧸ (p.asIdeal ^ e p)))
    (u : Rˣ)
    (hdet : ∀ (p : IsDedekindDomain.HeightOneSpectrum R) (hp : p ∈ S),
      Matrix.GeneralLinearGroup.det (g p hp) =
        Units.map (Ideal.Quotient.mk (p.asIdeal ^ e p)).toMonoidHom u) :
    ∃ γ : GL (Fin n) R, ∀ (p : IsDedekindDomain.HeightOneSpectrum R) (hp : p ∈ S),
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (p.asIdeal ^ e p)) γ = g p hp := by
  let g' : ∀ p ∈ S, Matrix.SpecialLinearGroup (Fin n) (R ⧸ (p.asIdeal ^ e p)) := fun p hp =>
    ⟨(g p hp * diagUnitGL n
        (Units.map (Ideal.Quotient.mk (p.asIdeal ^ e p)).toMonoidHom u⁻¹)).val, by
      have h1 : Matrix.GeneralLinearGroup.det
          (g p hp * diagUnitGL n
            (Units.map (Ideal.Quotient.mk (p.asIdeal ^ e p)).toMonoidHom u⁻¹)) = 1 := by
        rw [map_mul, hdet p hp, det_diagUnitGL, ← map_mul, mul_inv_cancel, map_one]
      exact congrArg Units.val h1⟩
  obtain ⟨γ₀, hγ₀⟩ := eichler_strongApprox_SL n S e g'
  refine ⟨Matrix.SpecialLinearGroup.toGL γ₀ * diagUnitGL n u, fun p hp => ?_⟩
  rw [map_mul]
  have h1 : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (p.asIdeal ^ e p))
      (Matrix.SpecialLinearGroup.toGL γ₀) =
      g p hp * diagUnitGL n
        (Units.map (Ideal.Quotient.mk (p.asIdeal ^ e p)).toMonoidHom u⁻¹) := by
    apply Units.ext
    have h := congrArg Subtype.val (hγ₀ p hp)
    simpa [g', Matrix.GeneralLinearGroup.map, Matrix.SpecialLinearGroup.map,
      Matrix.SpecialLinearGroup.toGL] using h
  have h2 : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (p.asIdeal ^ e p))
      (diagUnitGL n u) =
      diagUnitGL n (Units.map (Ideal.Quotient.mk (p.asIdeal ^ e p)).toMonoidHom u) := by
    apply Units.ext
    ext i j
    simp [diagUnitGL, Matrix.GeneralLinearGroup.map, Matrix.diagonal]
    split_ifs <;> simp
  rw [h1, h2, mul_assoc]
  have h3 : diagUnitGL n (Units.map (Ideal.Quotient.mk (p.asIdeal ^ e p)).toMonoidHom u⁻¹) *
      diagUnitGL n (Units.map (Ideal.Quotient.mk (p.asIdeal ^ e p)).toMonoidHom u) = 1 := by
    apply Units.ext
    change _ * _ = (1 : Matrix (Fin n) (Fin n) _)
    simp only [diagUnitGL, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    split_ifs
    · rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    · simp
  rw [h3, mul_one]

/-- Lifting a matrix in `GL_n(R / I)` (for `I = ∏ p ∈ S, p^{e(p)}`) whose determinant lies in
the image of `Rˣ` to `GL_n(R)`, deduced from `strongApprox_SL_quotient`. -/
theorem exists_lift_GL_quotient_of_det_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    (n : ℕ) [NeZero n]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (he : ∀ p ∈ S, 0 < e p)
    (g : GL (Fin n) (R ⧸ (∏ p ∈ S, p.asIdeal ^ e p)))
    (u : Rˣ)
    (hdet : Matrix.GeneralLinearGroup.det g =
      Units.map (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p)).toMonoidHom u) :
    ∃ γ : GL (Fin n) R,
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p)) γ = g := by
  let I : Ideal R := ∏ p ∈ S, p.asIdeal ^ e p
  let f : R →+* R ⧸ I := Ideal.Quotient.mk I
  let ubar : (R ⧸ I)ˣ := Units.map f.toMonoidHom u
  let g₁ : GL (Fin n) (R ⧸ I) := g * diagUnitGL n ubar⁻¹
  have hg₁_det : (g₁ : Matrix (Fin n) (Fin n) (R ⧸ I)).det = 1 := by
    have h : Matrix.GeneralLinearGroup.det g₁ = 1 := by
      simp [g₁, map_mul, hdet, det_diagUnitGL, ubar, f, I]
    exact congrArg Units.val h
  let s : Matrix.SpecialLinearGroup (Fin n) (R ⧸ I) := ⟨g₁.val, hg₁_det⟩
  obtain ⟨γ₁, hγ₁⟩ := strongApprox_SL_quotient (R := R) (n := n) (S := S) (e := e) he s
  refine ⟨γ₁.toGL * diagUnitGL n u, ?_⟩
  have hdiag : Matrix.GeneralLinearGroup.map f (diagUnitGL n u) = diagUnitGL n ubar := by
    apply Units.ext
    ext i j
    simp only [Matrix.GeneralLinearGroup.map, diagUnitGL, Units.coe_map, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = 0
      · simp [hi, ubar]
      · simp [hi]
    · simp [hij]
  have hdiag_inv : diagUnitGL n ubar⁻¹ * diagUnitGL n ubar = 1 := by
    apply Units.ext
    change Matrix.diagonal _ * Matrix.diagonal _ = 1
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    split_ifs <;> simp
  have htoGL : Matrix.GeneralLinearGroup.map f γ₁.toGL = g₁ := by
    apply Units.ext
    simpa [Matrix.GeneralLinearGroup.map, Matrix.SpecialLinearGroup.toGL, s] using
      congrArg Subtype.val hγ₁
  change Matrix.GeneralLinearGroup.map f (γ₁.toGL * diagUnitGL n u) = g
  rw [map_mul, htoGL, hdiag]
  simp only [g₁, mul_assoc, hdiag_inv, mul_one]

/-- Under `strongApprox_SL_quotient`, the image of `GL_n(R) → GL_n(R / I)` is precisely the
preimage under `det` of the image of `Rˣ → (R / I)ˣ`. -/
lemma range_GL_map_quotient_eq_comap_det {R : Type*} [CommRing R] [IsDedekindDomain R]
    (n : ℕ) [NeZero n]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    (Matrix.GeneralLinearGroup.map (n := Fin n)
        (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p))).range =
      (Units.map (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p)).toMonoidHom).range.comap
        Matrix.GeneralLinearGroup.det := by
  ext g
  simp only [MonoidHom.mem_range, Subgroup.mem_comap]
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨Matrix.GeneralLinearGroup.det γ, ?_⟩
    ext
    simp [Matrix.GeneralLinearGroup.det, Matrix.GeneralLinearGroup.map, RingHom.map_det]
  · rintro ⟨u, hu⟩
    exact exists_lift_GL_quotient_of_det_eq n S e he g u hu.symm

/-- Normality of the image of `GL_n(R)` inside `GL_n(R / I)`. -/
lemma normal_range_GL_map_quotient {R : Type*} [CommRing R] [IsDedekindDomain R]
    (n : ℕ) [NeZero n]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p)) :
      GL (Fin n) R →* GL (Fin n) (R ⧸ (∏ p ∈ S, p.asIdeal ^ e p))).range.Normal := by
  rw [range_GL_map_quotient_eq_comap_det n S e he]
  infer_instance

/-- The reduced-norm homomorphism on unit quotients
`GL_n(R / I) / im(GL_n(R)) →* (R / I)ˣ / im(Rˣ)`. -/
def reducedNormQuotientHom {R : Type*} [CommRing R] [IsDedekindDomain R]
    (n : ℕ) [NeZero n]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    let I := ∏ p ∈ S, p.asIdeal ^ e p
    have := normal_range_GL_map_quotient n S e he
    (GL (Fin n) (R ⧸ I) ⧸
      (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) :
        GL (Fin n) R →* GL (Fin n) (R ⧸ I)).range) →*
    ((R ⧸ I)ˣ ⧸
      (Units.map (Ideal.Quotient.mk I).toMonoidHom : Rˣ →* (R ⧸ I)ˣ).range) :=
  let I := ∏ p ∈ S, p.asIdeal ^ e p
  have := normal_range_GL_map_quotient n S e he
  QuotientGroup.map _ _ Matrix.GeneralLinearGroup.det
    (by rw [range_GL_map_quotient_eq_comap_det n S e he])

/-- Swan's reduced-norm theorem for `GL_n`: the induced homomorphism
`GL_n(R / I) / im(GL_n(R)) →* (R / I)ˣ / im(Rˣ)` is bijective. -/
theorem swan_reducedNorm_quotient_bijective {R : Type*} [CommRing R] [IsDedekindDomain R]
    (n : ℕ) [NeZero n]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    Function.Bijective (reducedNormQuotientHom n S e he) := by
  have := normal_range_GL_map_quotient n S e he
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    refine QuotientGroup.induction_on x (fun g hg => ?_) hx
    simp only [reducedNormQuotientHom, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hg ⊢
    rw [range_GL_map_quotient_eq_comap_det n S e he]
    exact hg
  · intro y
    refine QuotientGroup.induction_on y (fun u => ?_)
    refine ⟨QuotientGroup.mk (diagUnitGL n u), ?_⟩
    simp only [reducedNormQuotientHom, QuotientGroup.map_mk, det_diagUnitGL]

/-- The componentwise reduction homomorphism on a semisimple product `∏ i, GL_{d i}(R)`. -/
def semisimpleGLMap {R : Type*} [CommRing R] {ι : Type*} (d : ι → ℕ) (I : Ideal R) :
    (∀ i, GL (Fin (d i)) R) →* (∀ i, GL (Fin (d i)) (R ⧸ I)) :=
  MonoidHom.pi fun i =>
    (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).comp (Pi.evalMonoidHom _ i)

/-- The componentwise reduction homomorphism on unit products `∏ i, Rˣ`. -/
def semisimpleUnitsMap {R : Type*} [CommRing R] (ι : Type*) (I : Ideal R) :
    (ι → Rˣ) →* (ι → (R ⧸ I)ˣ) :=
  MonoidHom.pi fun i =>
    (Units.map (Ideal.Quotient.mk I).toMonoidHom).comp (Pi.evalMonoidHom _ i)

/-- The componentwise reduced norm `∏ i, GL_{d i}(R / I) →* ∏ i, (R / I)ˣ`. -/
def semisimpleDetHom {R : Type*} [CommRing R] {ι : Type*} (d : ι → ℕ) (I : Ideal R) :
    (∀ i, GL (Fin (d i)) (R ⧸ I)) →* (ι → (R ⧸ I)ˣ) :=
  MonoidHom.pi fun i =>
    Matrix.GeneralLinearGroup.det.comp (Pi.evalMonoidHom _ i)

/-- On a semisimple product of matrix rings, the image of `∏ i, GL_{d i}(R)` modulo `I` is the
preimage under the componentwise reduced norm of the image of `∏ i, Rˣ`. -/
lemma range_semisimpleGLMap_eq_comap_det {R : Type*} [CommRing R] [IsDedekindDomain R]
    {ι : Type*} (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    (semisimpleGLMap d (∏ p ∈ S, p.asIdeal ^ e p)).range =
      (semisimpleUnitsMap ι (∏ p ∈ S, p.asIdeal ^ e p)).range.comap
        (semisimpleDetHom d (∏ p ∈ S, p.asIdeal ^ e p)) := by
  ext g
  simp only [MonoidHom.mem_range, Subgroup.mem_comap]
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨fun i => Matrix.GeneralLinearGroup.det (γ i), ?_⟩
    funext i
    ext
    simp [semisimpleUnitsMap, semisimpleDetHom, semisimpleGLMap,
      Matrix.GeneralLinearGroup.det, Matrix.GeneralLinearGroup.map, RingHom.map_det]
  · rintro ⟨u, hu⟩
    have h : ∀ i, ∃ γ : GL (Fin (d i)) R,
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p)) γ = g i := by
      intro i
      have hi : g i ∈ (Matrix.GeneralLinearGroup.map (n := Fin (d i))
          (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p))).range := by
        rw [range_GL_map_quotient_eq_comap_det (d i) S e he]
        refine ⟨u i, ?_⟩
        simpa [semisimpleUnitsMap, semisimpleDetHom] using congrFun hu i
      exact hi
    choose γ hγ using h
    refine ⟨γ, ?_⟩
    funext i
    simpa [semisimpleGLMap] using hγ i

/-- Normality of the image of `∏ i, GL_{d i}(R)` inside `∏ i, GL_{d i}(R / I)`. -/
lemma normal_range_semisimpleGLMap {R : Type*} [CommRing R] [IsDedekindDomain R]
    {ι : Type*} (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    (semisimpleGLMap d (∏ p ∈ S, p.asIdeal ^ e p)).range.Normal := by
  rw [range_semisimpleGLMap_eq_comap_det d S e he]
  infer_instance

/-- The componentwise reduced-norm homomorphism on unit quotients
`(∏ i, GL_{d i}(R / I)) / im(∏ i, GL_{d i}(R)) →* (∏ i, (R / I)ˣ) / im(∏ i, Rˣ)`. -/
def semisimpleReducedNormQuotientHom {R : Type*} [CommRing R] [IsDedekindDomain R]
    {ι : Type*} (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    let I := ∏ p ∈ S, p.asIdeal ^ e p
    have := normal_range_semisimpleGLMap d S e he
    ((∀ i, GL (Fin (d i)) (R ⧸ I)) ⧸ (semisimpleGLMap d I).range) →*
    ((ι → (R ⧸ I)ˣ) ⧸ (semisimpleUnitsMap ι I).range) :=
  let I := ∏ p ∈ S, p.asIdeal ^ e p
  have := normal_range_semisimpleGLMap d S e he
  QuotientGroup.map (semisimpleGLMap d I).range (semisimpleUnitsMap ι I).range
    (semisimpleDetHom d I)
    (by rw [range_semisimpleGLMap_eq_comap_det d S e he])

/-- Swan's reduced-norm theorem for a split semisimple order `∏ i, M_{d i}(R)`:
the componentwise reduced norm induces a bijection on unit quotients modulo `I = ∏ p^{e(p)}`. -/
theorem swan_reducedNorm_semisimple_quotient_bijective
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {ι : Type*} (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    Function.Bijective (semisimpleReducedNormQuotientHom d S e he) := by
  let := normal_range_semisimpleGLMap d S e he
  constructor
  · intro x y hxy
    rcases QuotientGroup.mk_surjective x with ⟨g₁, rfl⟩
    rcases QuotientGroup.mk_surjective y with ⟨g₂, rfl⟩
    simp only [semisimpleReducedNormQuotientHom, QuotientGroup.map_mk, QuotientGroup.eq] at hxy ⊢
    rw [← map_inv, ← map_mul] at hxy
    rw [range_semisimpleGLMap_eq_comap_det d S e he]
    exact hxy
  · intro y
    rcases QuotientGroup.mk_surjective y with ⟨u, rfl⟩
    refine ⟨QuotientGroup.mk (fun i => diagUnitGL (d i) (u i)), ?_⟩
    simp only [semisimpleReducedNormQuotientHom, QuotientGroup.map_mk]
    congr 1
    funext i
    simp [semisimpleDetHom, det_diagUnitGL]

/-- Swan's theorem for Milnor-patched modules over orders in split matrix algebras:
if the reduced norms (determinants) of `u, v ∈ GL_n(R / I)` agree modulo
`det(j₂(Λ₂ˣ))` and `im(Rˣ)`, then `MilnorModule MS u ≃ₗ[Λ] MilnorModule MS v`. -/
theorem swan_milnorModule_iso_of_reducedNorm
    {R Λ Λ₂ : Type*} [CommRing R] [IsDedekindDomain R] [Ring Λ] [Ring Λ₂]
    (n : ℕ) [NeZero n]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (he : ∀ p ∈ S, 0 < e p)
    (MS : MilnorSquare Λ (Matrix (Fin n) (Fin n) R) Λ₂
      (Matrix (Fin n) (Fin n) (R ⧸ (∏ p ∈ S, p.asIdeal ^ e p))))
    (hj₁ : MS.j₁ = (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p)).mapMatrix)
    (u v : GL (Fin n) (R ⧸ (∏ p ∈ S, p.asIdeal ^ e p)))
    (r : Rˣ) (g₂ : Λ₂ˣ)
    (hdet : Matrix.GeneralLinearGroup.det u =
      Matrix.GeneralLinearGroup.det (Units.map MS.j₂.toMonoidHom g₂) *
        Matrix.GeneralLinearGroup.det v *
        Units.map (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p)).toMonoidHom r) :
    Nonempty (MilnorModule MS u ≃ₗ[Λ] MilnorModule MS v) := by
  let w : GL (Fin n) (R ⧸ (∏ p ∈ S, p.asIdeal ^ e p)) :=
    (Units.map MS.j₂.toMonoidHom g₂ * v)⁻¹ * u
  have hw : Matrix.GeneralLinearGroup.det w =
      Units.map (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p)).toMonoidHom r := by
    simp [w, map_mul, map_inv, hdet, mul_assoc]
  obtain ⟨γ, hγ⟩ := exists_lift_GL_quotient_of_det_eq n S e he w r hw
  have hu : u = Units.map MS.j₂.toMonoidHom g₂ * v * Units.map MS.j₁.toMonoidHom γ := by
    have hγ' : Units.map MS.j₁.toMonoidHom γ = w := by
      rw [hj₁]
      exact hγ
    rw [hγ']
    simp [w, mul_assoc]
  exact milnorModule_equiv_of_doubleCoset MS γ g₂ hu

end PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.SwanLocallyFree
