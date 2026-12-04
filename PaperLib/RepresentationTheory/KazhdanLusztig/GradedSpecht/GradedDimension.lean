module

public import Mathlib.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Homology.EulerCharacteristic.GradedDimension
public import TauCeti.LinearAlgebra.Graded.Shift

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Graded Module Shifts, Finite Grading Support, and Guarded $q$-Dimensions

This module develops algebraic degree shifts, finite grading support, guarded $q$-dimensions
bridged to `TauCeti.gradedDimension`, and homogeneous linear-map witnesses for $\mathbb{Z}$-graded
modules directly on canonical `Mathlib` and `TauCeti` carriers:
- **Algebraic degree shifts (`TauCeti.Graded.degShift`)**: reindexing $(M\langle k\rangle)_m :=
  M_{m - k}$ via `TauCeti.Graded.shift`, with zero-shift and additive shift composition laws.
- **Finite grading support and $q$-dimensions (`TauCeti.Graded.HasFiniteGradingSupport`,
  `TauCeti.Graded.qdimOn`, `TauCeti.Graded.qdim`)**: finitely supported componentwise finitely
  generated free $\mathbb{Z}$-gradings, Laurent coefficient evaluations over `StrongRankCondition`
  semirings, shift equivariance $\dim_q(M\langle k\rangle) = q^k \dim_q M$, and induced weight
  submodule gradings `TauCeti.Graded.weightSubmodule`.
- **Division-ring bridge (`TauCeti.Graded.qdim_eq_gradedDimension`)**: identification of
  `TauCeti.Graded.qdim` with `TauCeti.gradedDimension` over a `DivisionRing`.
- **Product grading and homogeneous shift witnesses (`TauCeti.Graded.prodGrading`,
  `TauCeti.Graded.prodShiftMap`)**: internal direct sum decomposition, finite grading support,
  degree-`1` homogeneity via `TauCeti.LinearMap.IsHomogeneous` and
  `TauCeti.LinearMap.homogeneousSubmodule`, and `[Nontrivial]` non-tautology witnesses.

## Main declarations

- `TauCeti.Graded.degShift`, `TauCeti.Graded.degShift_zero`, `TauCeti.Graded.degShift_degShift`:
  algebraic degree shifts and composition laws.
- `TauCeti.Graded.HasFiniteGradingSupport`, `TauCeti.Graded.finrank_eq_zero_iff`,
  `TauCeti.Graded.hasFiniteGradingSupport_iff_finrank`, `TauCeti.Graded.qdimOn`,
  `TauCeti.Graded.qdim`, `TauCeti.Graded.qdim_degShift`, `TauCeti.Graded.weightSubmodule`: finite
  grading support, guarded $q$-dimensions, shift equivariance, and weight submodule gradings.
- `TauCeti.Graded.HasFiniteGradingSupport.hasFiniteLaurentSupport`,
  `TauCeti.Graded.qdim_eq_gradedDimension`: division-ring bridge to `TauCeti.gradedDimension`.
- `TauCeti.Graded.prodGrading`, `TauCeti.Graded.prodShiftMap`,
  `TauCeti.Graded.isInternal_prodGrading`, `TauCeti.Graded.isHomogeneous_prodShiftMap`:
  nontrivial internal direct sum and homogeneous linear map witnesses.
-/

@[expose] public section

private theorem coeff_sum_smul_T (s : Finset ℤ) (c : ℤ → ℤ) (d : ℤ) :
    (∑ m ∈ s, c m • (LaurentPolynomial.T m : LaurentPolynomial ℤ)).coeff d =
      if d ∈ s then c d else 0 := by
  classical
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, LaurentPolynomial.T_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']

namespace TauCeti.Graded

section DegShift

variable {σM : Type*}

/-- Algebraic degree shift `(M⟨k⟩)_m := M_{m - k}` of a `ℤ`-graded family `𝒜`, defined via
`TauCeti.Graded.shift 𝒜 (-k)`. -/
def degShift (𝒜 : ℤ → σM) (k : ℤ) : ℤ → σM :=
  TauCeti.Graded.shift 𝒜 (-k)

/-- Evaluation of `degShift 𝒜 k` at degree `m`. -/
@[simp, grind =]
theorem degShift_apply (𝒜 : ℤ → σM) (k m : ℤ) :
    degShift 𝒜 k m = 𝒜 (m - k) := by
  rw [degShift, TauCeti.Graded.shift_apply, ← sub_eq_add_neg]

/-- Shifting a `ℤ`-graded family by `0` is the identity. -/
@[simp]
theorem degShift_zero (𝒜 : ℤ → σM) : degShift 𝒜 0 = 𝒜 := by
  rw [degShift, neg_zero, TauCeti.Graded.shift_zero]

/-- Iterated algebraic degree shifts add their shift degrees. -/
@[simp]
theorem degShift_degShift (𝒜 : ℤ → σM) (k l : ℤ) :
    degShift (degShift 𝒜 k) l = degShift 𝒜 (k + l) := by
  rw [degShift, degShift, degShift, TauCeti.Graded.shift_shift, neg_add_rev, add_comm]

end DegShift

section GradedDimension

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Predicate asserting that only finitely many homogeneous submodule pieces `𝒜 m` are non-zero. -/
def HasFiniteGradingSupport (𝒜 : ℤ → Submodule R M) : Prop :=
  {m : ℤ | 𝒜 m ≠ ⊥}.Finite

/-- Definitional characterization of `HasFiniteGradingSupport 𝒜`. -/
@[simp, grind =]
theorem hasFiniteGradingSupport_iff (𝒜 : ℤ → Submodule R M) :
    HasFiniteGradingSupport 𝒜 ↔ {m : ℤ | 𝒜 m ≠ ⊥}.Finite := Iff.rfl

/-- Cochain reindexing `TauCeti.Graded.shift` preserves finite grading support. -/
theorem HasFiniteGradingSupport.shift {𝒜 : ℤ → Submodule R M} (h𝒜 : HasFiniteGradingSupport 𝒜)
    (c : ℤ) : HasFiniteGradingSupport (TauCeti.Graded.shift 𝒜 c) := by
  rw [hasFiniteGradingSupport_iff] at h𝒜 ⊢
  have hsub : {m : ℤ | TauCeti.Graded.shift 𝒜 c m ≠ ⊥} =
      (fun m ↦ m - c) '' {m : ℤ | 𝒜 m ≠ ⊥} := by
    ext m
    simp only [Set.mem_ofPred_eq, TauCeti.Graded.shift_apply, Set.mem_image]
    exact ⟨fun hm ↦ ⟨m + c, hm, add_sub_cancel_right m c⟩,
      fun ⟨m₀, hm₀, hm⟩ ↦ by subst hm; rwa [sub_add_cancel]⟩
  rw [hsub]
  exact h𝒜.image _

/-- Algebraic degree shifting `TauCeti.Graded.degShift` preserves finite grading support. -/
theorem HasFiniteGradingSupport.degShift {𝒜 : ℤ → Submodule R M} (h𝒜 : HasFiniteGradingSupport 𝒜)
    (k : ℤ) : HasFiniteGradingSupport (degShift 𝒜 k) :=
  h𝒜.shift (-k)

/-- Reindexing a componentwise free `ℤ`-grading by `TauCeti.Graded.shift` preserves freeness. -/
instance instModuleFreeShift (𝒜 : ℤ → Submodule R M) [hF : ∀ m, Module.Free R ↥(𝒜 m)] (c m : ℤ) :
    Module.Free R ↥(TauCeti.Graded.shift 𝒜 c m) :=
  TauCeti.Graded.shift_apply 𝒜 c m ▸ hF (m + c)

/-- Reindexing a componentwise finite `ℤ`-grading by `TauCeti.Graded.shift` preserves finiteness. -/
instance instModuleFiniteShift (𝒜 : ℤ → Submodule R M) [hF : ∀ m, Module.Finite R ↥(𝒜 m)]
    (c m : ℤ) : Module.Finite R ↥(TauCeti.Graded.shift 𝒜 c m) :=
  TauCeti.Graded.shift_apply 𝒜 c m ▸ hF (m + c)

/-- Shifting a componentwise free `ℤ`-grading by `degShift` preserves freeness. -/
instance instModuleFreeDegShift (𝒜 : ℤ → Submodule R M) [∀ m, Module.Free R ↥(𝒜 m)] (k m : ℤ) :
    Module.Free R ↥(degShift 𝒜 k m) :=
  instModuleFreeShift 𝒜 (-k) m

/-- Shifting a componentwise finite `ℤ`-grading by `degShift` preserves finiteness. -/
instance instModuleFiniteDegShift (𝒜 : ℤ → Submodule R M) [∀ m, Module.Finite R ↥(𝒜 m)]
    (k m : ℤ) : Module.Finite R ↥(degShift 𝒜 k m) :=
  instModuleFiniteShift 𝒜 (-k) m

/-- Component rank of `degShift 𝒜 k` in degree `m` equals the component rank of `𝒜` at `m - k`. -/
theorem finrank_degShift (𝒜 : ℤ → Submodule R M) (k m : ℤ) :
    Module.finrank R ↥(degShift 𝒜 k m) = Module.finrank R ↥(𝒜 (m - k)) :=
  congrArg (fun S : Submodule R M ↦ Module.finrank R S) (degShift_apply 𝒜 k m)

/-- Over a semiring satisfying `StrongRankCondition`, the rank of a finitely generated free
homogeneous component `𝒜 m` vanishes if and only if `𝒜 m = ⊥`. -/
theorem finrank_eq_zero_iff (𝒜 : ℤ → Submodule R M) [StrongRankCondition R] (m : ℤ)
    [Module.Free R (𝒜 m)] [Module.Finite R (𝒜 m)] :
    Module.finrank R (𝒜 m) = 0 ↔ 𝒜 m = ⊥ := by
  rw [Module.finrank_eq_zero_iff_of_free, Submodule.subsingleton_iff_eq_bot]

/-- When every homogeneous component `𝒜 m` is free of finite rank over a semiring satisfying
`StrongRankCondition`, finite grading support is equivalent to finiteness of the set of degrees
with non-zero component rank. -/
theorem hasFiniteGradingSupport_iff_finrank (𝒜 : ℤ → Submodule R M) [StrongRankCondition R]
    [∀ m, Module.Free R (𝒜 m)] [∀ m, Module.Finite R (𝒜 m)] :
    HasFiniteGradingSupport 𝒜 ↔ {m : ℤ | Module.finrank R (𝒜 m) ≠ 0}.Finite := by
  simp only [hasFiniteGradingSupport_iff, ne_eq, finrank_eq_zero_iff]

/-- Partial graded dimension of `𝒜` summed over an explicit finite degree subset `supp`, guarded
by componentwise freeness and finiteness. -/
@[nolint unusedArguments]
noncomputable def qdimOn (𝒜 : ℤ → Submodule R M) [∀ m, Module.Free R (𝒜 m)]
    [∀ m, Module.Finite R (𝒜 m)] (supp : Finset ℤ) : LaurentPolynomial ℤ :=
  ∑ m ∈ supp, (Module.finrank R (𝒜 m) : ℤ) • LaurentPolynomial.T m

/-- Definitional expansion of `qdimOn 𝒜 supp`. -/
theorem qdimOn_def (𝒜 : ℤ → Submodule R M) [∀ m, Module.Free R (𝒜 m)]
    [∀ m, Module.Finite R (𝒜 m)] (supp : Finset ℤ) :
    qdimOn 𝒜 supp = ∑ m ∈ supp, (Module.finrank R (𝒜 m) : ℤ) • LaurentPolynomial.T m := rfl

/-- Partial graded dimension over the empty support `∅` vanishes. -/
@[simp]
theorem qdimOn_empty (𝒜 : ℤ → Submodule R M) [∀ m, Module.Free R (𝒜 m)]
    [∀ m, Module.Finite R (𝒜 m)] : qdimOn 𝒜 ∅ = 0 := rfl

/-- Partial graded dimension over a singleton `{m}` equals `(Module.finrank R (𝒜 m) : ℤ) • q^m`. -/
@[simp]
theorem qdimOn_singleton (𝒜 : ℤ → Submodule R M) [∀ m, Module.Free R (𝒜 m)]
    [∀ m, Module.Finite R (𝒜 m)] (m : ℤ) :
    qdimOn 𝒜 {m} = (Module.finrank R (𝒜 m) : ℤ) • LaurentPolynomial.T m := by
  simp [qdimOn_def]

/-- Degree-`d` Laurent coefficient of the partial graded dimension `qdimOn 𝒜 supp`. -/
@[simp, grind =]
theorem coeff_qdimOn (𝒜 : ℤ → Submodule R M) [∀ m, Module.Free R (𝒜 m)]
    [∀ m, Module.Finite R (𝒜 m)] (supp : Finset ℤ) (d : ℤ) :
    (qdimOn 𝒜 supp).coeff d = if d ∈ supp then (Module.finrank R (𝒜 d) : ℤ) else 0 :=
  coeff_sum_smul_T supp (fun m ↦ (Module.finrank R (𝒜 m) : ℤ)) d

/-- Graded dimension $\dim_q M \in \mathbb{Z}[q, q^{-1}]$ of a $\mathbb{Z}$-grading `𝒜` with
finitely generated free components and finite grading support `h𝒜`. -/
noncomputable def qdim (𝒜 : ℤ → Submodule R M) [∀ m, Module.Free R (𝒜 m)]
    [∀ m, Module.Finite R (𝒜 m)] (h𝒜 : HasFiniteGradingSupport 𝒜) :
    LaurentPolynomial ℤ :=
  by classical exact qdimOn 𝒜 (Set.Finite.toFinset h𝒜)

/-- Over a semiring satisfying `StrongRankCondition`, the `d`-th Laurent coefficient of
`qdim 𝒜 h𝒜` equals `(Module.finrank R (𝒜 d) : ℤ)` for finitely generated free components. -/
@[simp, grind =]
theorem coeff_qdim (𝒜 : ℤ → Submodule R M) [StrongRankCondition R]
    [∀ m, Module.Free R (𝒜 m)] [∀ m, Module.Finite R (𝒜 m)]
    (h𝒜 : HasFiniteGradingSupport 𝒜) (d : ℤ) :
    (qdim 𝒜 h𝒜).coeff d = Module.finrank R (𝒜 d) := by
  classical
  change (qdimOn 𝒜 (Set.Finite.toFinset h𝒜)).coeff d = Module.finrank R (𝒜 d)
  rw [coeff_qdimOn]
  split_ifs with hd
  · rfl
  · have hbot : 𝒜 d = ⊥ := by
      by_contra hne
      exact hd ((Set.Finite.mem_toFinset h𝒜).mpr hne)
    rw [(finrank_eq_zero_iff 𝒜 d).mpr hbot, Nat.cast_zero]

/-- The identically zero `ℤ`-grading has finite grading support. -/
theorem hasFiniteGradingSupport_bot :
    HasFiniteGradingSupport (fun _ : ℤ ↦ (⊥ : Submodule R M)) := by
  simp [HasFiniteGradingSupport]

/-- The graded dimension of the identically zero `ℤ`-grading vanishes. -/
@[simp]
theorem qdim_bot (hbot : HasFiniteGradingSupport (fun _ : ℤ ↦ (⊥ : Submodule R M))) :
    qdim (fun _ : ℤ ↦ (⊥ : Submodule R M)) hbot = 0 := by
  classical
  have hempty : Set.Finite.toFinset hbot = ∅ := by
    ext m
    simp
  change qdimOn (fun _ : ℤ ↦ (⊥ : Submodule R M)) (Set.Finite.toFinset hbot) = 0
  rw [hempty, qdimOn_empty]

/-- When all non-zero components of `𝒜` lie inside a finite degree set `supp`, `qdim 𝒜 h𝒜` agrees
with the finite sum `qdimOn 𝒜 supp`. -/
theorem qdim_eq_qdimOn_of_support_subset (𝒜 : ℤ → Submodule R M) [StrongRankCondition R]
    [∀ m, Module.Free R (𝒜 m)] [∀ m, Module.Finite R (𝒜 m)] (h𝒜 : HasFiniteGradingSupport 𝒜)
    (supp : Finset ℤ) (hsupp : ∀ m : ℤ, m ∉ supp → 𝒜 m = ⊥) :
    qdim 𝒜 h𝒜 = qdimOn 𝒜 supp := by
  ext d
  rw [coeff_qdim, coeff_qdimOn]
  split_ifs with hd
  · rfl
  · rw [(finrank_eq_zero_iff 𝒜 d).mpr (hsupp d hd), Nat.cast_zero]

/-- Shifting a finitely supported free finite-rank `ℤ`-grading by `k ∈ ℤ` multiplies its graded
dimension by `LaurentPolynomial.T k` ($q^k$). -/
theorem qdim_degShift (𝒜 : ℤ → Submodule R M) [StrongRankCondition R]
    [∀ m, Module.Free R (𝒜 m)] [∀ m, Module.Finite R (𝒜 m)]
    (h𝒜 : HasFiniteGradingSupport 𝒜) (k : ℤ) :
    qdim (degShift 𝒜 k) (h𝒜.degShift k) = LaurentPolynomial.T k * qdim 𝒜 h𝒜 := by
  ext d
  rw [coeff_qdim, LaurentPolynomial.coeff_T_mul, coeff_qdim, finrank_degShift]

/-- Induced `ℤ`-grading on `p(M)` with `m`-th homogeneous component `(𝒜 m).map p`. -/
def weightSubmodule (𝒜 : ℤ → Submodule R M) (p : M →ₗ[R] M) : ℤ → Submodule R M :=
  fun m ↦ (𝒜 m).map p

/-- Evaluation of `weightSubmodule 𝒜 p` at degree `m`. -/
@[simp, grind =]
theorem weightSubmodule_apply (𝒜 : ℤ → Submodule R M) (p : M →ₗ[R] M) (m : ℤ) :
    weightSubmodule 𝒜 p m = (𝒜 m).map p := rfl

/-- Algebraic degree shifting commutes with passing to the image grading `weightSubmodule 𝒜 p`. -/
@[simp, grind =]
theorem weightSubmodule_degShift (𝒜 : ℤ → Submodule R M) (p : M →ₗ[R] M) (k : ℤ) :
    weightSubmodule (degShift 𝒜 k) p = degShift (weightSubmodule 𝒜 p) k := by
  ext m x
  simp

/-- Shifting `𝒜` by `degShift` preserves componentwise freeness of `weightSubmodule 𝒜 p`. -/
instance instModuleFreeWeightSubmoduleDegShift (𝒜 : ℤ → Submodule R M) (p : M →ₗ[R] M)
    [∀ m, Module.Free R ↥(weightSubmodule 𝒜 p m)] (k m : ℤ) :
    Module.Free R ↥(weightSubmodule (degShift 𝒜 k) p m) :=
  (congrFun (weightSubmodule_degShift 𝒜 p k) m).symm ▸
    instModuleFreeDegShift (weightSubmodule 𝒜 p) k m

/-- Shifting `𝒜` by `degShift` preserves componentwise finiteness of `weightSubmodule 𝒜 p`. -/
instance instModuleFiniteWeightSubmoduleDegShift (𝒜 : ℤ → Submodule R M) (p : M →ₗ[R] M)
    [∀ m, Module.Finite R ↥(weightSubmodule 𝒜 p m)] (k m : ℤ) :
    Module.Finite R ↥(weightSubmodule (degShift 𝒜 k) p m) :=
  (congrFun (weightSubmodule_degShift 𝒜 p k) m).symm ▸
    instModuleFiniteDegShift (weightSubmodule 𝒜 p) k m

end GradedDimension

section DivisionRingBridge

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Over a division ring `K`, finite grading support with finite-dimensional pieces yields
`TauCeti.HasFiniteLaurentSupport`. -/
theorem HasFiniteGradingSupport.hasFiniteLaurentSupport {𝒜 : ℤ → Submodule K V}
    [hfin : ∀ m, FiniteDimensional K (𝒜 m)] (h𝒜 : HasFiniteGradingSupport 𝒜) :
    TauCeti.HasFiniteLaurentSupport K (fun m ↦ 𝒜 m) := by
  classical
  refine TauCeti.HasFiniteLaurentSupport.of_finset hfin (Set.Finite.toFinset h𝒜) fun m hm ↦ ?_
  have hbot : 𝒜 m = ⊥ := by
    by_contra hne
    exact hm ((Set.Finite.mem_toFinset h𝒜).mpr hne)
  rw [hbot]
  infer_instance

/-- Over a division ring `K`, `TauCeti.Graded.qdim` coincides with `TauCeti.gradedDimension`. -/
theorem qdim_eq_gradedDimension (𝒜 : ℤ → Submodule K V) [∀ m, FiniteDimensional K (𝒜 m)]
    (h𝒜 : HasFiniteGradingSupport 𝒜) :
    qdim 𝒜 h𝒜 = TauCeti.gradedDimension K (fun m ↦ 𝒜 m) h𝒜.hasFiniteLaurentSupport := by
  ext d
  rw [coeff_qdim, TauCeti.coeff_gradedDimension]

end DivisionRingBridge

section ProdGradingWitnesses

/-- Two-degree `ℤ`-grading on `M × N` placing `M × {0}` in degree `0`, `{0} × N` in degree `1`,
and `⊥` in all other degrees. -/
def prodGrading (R M N : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] : ℤ → Submodule R (M × N) := fun m ↦
  if m = 0 then LinearMap.range (LinearMap.inl R M N)
  else if m = 1 then LinearMap.range (LinearMap.inr R M N)
  else ⊥

/-- Definitional expansion of `prodGrading R M N` at degree `m`. -/
theorem prodGrading_def (R M N : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (m : ℤ) :
    prodGrading R M N m =
      if m = 0 then LinearMap.range (LinearMap.inl R M N)
      else if m = 1 then LinearMap.range (LinearMap.inr R M N)
      else ⊥ := rfl

/-- The degree-`0` piece of `prodGrading R M N` is the range of `LinearMap.inl`. -/
@[simp, grind =]
theorem prodGrading_zero (R M N : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] :
    prodGrading R M N 0 = LinearMap.range (LinearMap.inl R M N) := rfl

/-- The degree-`1` piece of `prodGrading R M N` is the range of `LinearMap.inr`. -/
@[simp, grind =]
theorem prodGrading_one (R M N : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] :
    prodGrading R M N 1 = LinearMap.range (LinearMap.inr R M N) := rfl

/-- For `m ∉ {0, 1}`, the degree-`m` piece of `prodGrading R M N` is `⊥`. -/
theorem prodGrading_of_ne (R M N : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {m : ℤ} (h0 : m ≠ 0) (h1 : m ≠ 1) :
    prodGrading R M N m = ⊥ := by
  simp [prodGrading_def, h0, h1]

/-- Non-identity degree-`1` linear map `(x, y) ↦ (0, x)` on `M × M`. -/
def prodShiftMap (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    (M × M) →ₗ[R] (M × M) :=
  (LinearMap.inr R M M).comp (LinearMap.fst R M M)

/-- Evaluation of `prodShiftMap R M` on `(x, y)`. -/
@[simp, grind =]
theorem prodShiftMap_apply (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] (x y : M) :
    prodShiftMap R M (x, y) = (0, x) := rfl

/-- `prodGrading R M N` forms an internal direct sum decomposition of `M × N`. -/
theorem isInternal_prodGrading (R M N : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] : DirectSum.IsInternal (prodGrading R M N) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i ↦ ?_, eq_top_iff.mpr fun ⟨x, y⟩ _ ↦ ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hvi hvj
    by_cases hi0 : i = 0
    · subst hi0
      rcases LinearMap.mem_range.mp hvi with ⟨x, rfl⟩
      have hle : (⨆ (j : ℤ) (_ : j ≠ 0), prodGrading R M N j) ≤
          LinearMap.range (LinearMap.inr R M N) := iSup₂_le fun j hj0 ↦ by
        by_cases hj1 : j = 1
        · subst hj1; exact le_rfl
        · rw [prodGrading_of_ne R M N hj0 hj1]; exact bot_le
      rcases LinearMap.mem_range.mp (hle hvj) with ⟨y, hy⟩
      have hx0 : x = 0 := (congrArg Prod.fst hy).symm
      subst hx0; rfl
    · by_cases hi1 : i = 1
      · subst hi1
        rcases LinearMap.mem_range.mp hvi with ⟨y, rfl⟩
        have hle : (⨆ (j : ℤ) (_ : j ≠ 1), prodGrading R M N j) ≤
            LinearMap.range (LinearMap.inl R M N) := iSup₂_le fun j hj1 ↦ by
          by_cases hj0 : j = 0
          · subst hj0; exact le_rfl
          · rw [prodGrading_of_ne R M N hj0 hj1]; exact bot_le
        rcases LinearMap.mem_range.mp (hle hvj) with ⟨x, hx⟩
        have hy0 : y = 0 := (congrArg Prod.snd hx).symm
        subst hy0; rfl
      · rw [prodGrading_of_ne R M N hi0 hi1, Submodule.mem_bot] at hvi
        exact hvi
  · have hx : (x, (0 : N)) ∈ ⨆ m : ℤ, prodGrading R M N m :=
      Submodule.mem_iSup_of_mem (0 : ℤ) (by simp)
    have hy : ((0 : M), y) ∈ ⨆ m : ℤ, prodGrading R M N m :=
      Submodule.mem_iSup_of_mem (1 : ℤ) (by simp)
    simpa using Submodule.add_mem _ hx hy

/-- Non-tautology witness: on a nontrivial module `M`, the identically `⊥` family is not an
internal direct sum decomposition. -/
theorem not_isInternal_bot (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [Nontrivial M] : ¬ DirectSum.IsInternal (fun _ : ℤ ↦ (⊥ : Submodule R M)) := by
  intro h
  have htop := h.submodule_iSup_eq_top
  rw [iSup_const] at htop
  exact bot_ne_top htop

/-- `prodGrading R M N` has finite grading support contained in `{0, 1}`. -/
theorem hasFiniteGradingSupport_prodGrading (R M N : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] :
    HasFiniteGradingSupport (prodGrading R M N) := by
  refine (Set.toFinite ({0, 1} : Set ℤ)).subset fun m hm ↦ ?_
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  exact hm (prodGrading_of_ne R M N hnot.1 hnot.2)

/-- Non-tautology witness: on a nontrivial module `M`, the constant `⊤` family does not have finite
grading support. -/
theorem not_hasFiniteGradingSupport_const_top (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [Nontrivial M] :
    ¬ HasFiniteGradingSupport (fun _ : ℤ ↦ (⊤ : Submodule R M)) := by
  rw [hasFiniteGradingSupport_iff]
  have huniv : {m : ℤ | (⊤ : Submodule R M) ≠ ⊥} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ top_ne_bot
  rw [huniv]
  exact Set.infinite_univ

/-- `prodShiftMap R M` is homogeneous of degree `1` with respect to `prodGrading R M M` via
`TauCeti.LinearMap.IsHomogeneous`. -/
theorem isHomogeneous_prodShiftMap (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    TauCeti.LinearMap.IsHomogeneous (prodShiftMap R M)
      (prodGrading R M M) (prodGrading R M M) 1 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro k v hv
  by_cases hk0 : k = 0
  · subst hk0
    rcases LinearMap.mem_range.mp hv with ⟨x, rfl⟩
    simp
  · by_cases hk1 : k = 1
    · subst hk1
      rcases LinearMap.mem_range.mp hv with ⟨y, rfl⟩
      simp [prodGrading_of_ne R M M (by decide : (2 : ℤ) ≠ 0) (by decide : (2 : ℤ) ≠ 1)]
    · rw [prodGrading_of_ne R M M hk0 hk1, Submodule.mem_bot] at hv
      subst hv
      exact Submodule.zero_mem _

/-- Over a commutative semiring `R`, `prodShiftMap R M` belongs to
`TauCeti.LinearMap.homogeneousSubmodule` in degree `1`. -/
theorem prodShiftMap_mem_homogeneousSubmodule (R M : Type*) [CommSemiring R] [AddCommMonoid M]
    [Module R M] :
    prodShiftMap R M ∈
      TauCeti.LinearMap.homogeneousSubmodule (S := R)
        (prodGrading R M M) (prodGrading R M M) 1 := by
  rw [TauCeti.LinearMap.mem_homogeneousSubmodule]
  exact isHomogeneous_prodShiftMap R M

/-- Non-tautology witness: on a nontrivial module `M`, `prodShiftMap R M` is not homogeneous of
degree `0` with respect to `prodGrading R M M`. -/
theorem not_isHomogeneous_prodShiftMap_zero (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [Nontrivial M] :
    ¬ TauCeti.LinearMap.IsHomogeneous (prodShiftMap R M)
      (prodGrading R M M) (prodGrading R M M) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  intro h
  have hmem := h 0 (x, 0) (by simp)
  simp only [add_zero, prodGrading_zero, LinearMap.mem_range, prodShiftMap_apply] at hmem
  rcases hmem with ⟨z, hz⟩
  exact hx (congrArg Prod.snd hz).symm

end ProdGradingWitnesses

end TauCeti.Graded
