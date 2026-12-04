module

public import PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare
public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import PaperLib.AlgebraicTopology.Duality.ThomIsomorphism
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Topology.VectorBundle.SphereBundle.Stiefel

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Gysin Half-Dimension Theorems and Graded Indecomposables

This module establishes the abstract linear-algebraic and topological Gysin dimension-doubling
theorems, ring-level Gysin kernel characterizations on deleted total spaces and unit sphere bundles,
and the graded decomposable/indecomposable quotient API for $\mathbb{N}$-graded algebras.

## Main declarations

- `LinearMap.finiteDimensional_of_exact_triangle`,
  `LinearMap.finrank_eq_two_mul_finrank_range_of_exact_triangle`: finite-dimensionality and
  $\dim_K W = 2 \cdot \dim_K(\mathrm{im}\,p)$ for 3-term exact triangles over any division ring.
- `DirectSum.gysinTotalMul`, `DirectSum.gysinTotalPush`,
  `DirectSum.range_gysinTotalMul_eq_ker_lmap`, `DirectSum.range_lmap_eq_ker_gysinTotalPush`,
  `DirectSum.range_gysinTotalPush_eq_ker_gysinTotalMul`,
  `DirectSum.finiteDimensional_of_graded_gysin`,
  `DirectSum.finrank_eq_two_mul_finrank_range_of_graded_gysin`: graded Gysin assembly and
  half-dimension theorem.
- `TauCeti.sphereBundleProjGysinDimension`, `TauCeti.ker_gysinSlitPullback_eq_bot_of_lt`,
  `TauCeti.range_gysinSlitPullback_eq_top_of_lt`, `TauCeti.ker_singularCohomologyRingMap_slitProj`,
  `TauCeti.ker_modTwoCohomologyRingMap_slitProj`,
  `TauCeti.ker_modTwoCohomologyRingMap_sphereBundleProj`,
  `TauCeti.ker_modTwoCohomologyRingMap_of_homotopyEquiv_zeroSectionCompl`,
  `TauCeti.finiteDimensional_singularCohomologyRing_zeroSectionCompl`,
  `TauCeti.finrank_singularCohomologyRing_zeroSectionCompl_eq_two_mul_finrank_range`,
  `TauCeti.finrank_modTwoCohomologyRing_zeroSectionCompl_eq_two_mul_finrank_range`,
  `TauCeti.finiteDimensional_singularCohomologyRing_sphereBundle`,
  `TauCeti.finrank_singularCohomologyRing_sphereBundle_eq_two_mul_finrank_range`,
  `TauCeti.finrank_modTwoCohomologyRing_sphereBundle_eq_two_mul_finrank_range`,
  `TauCeti.finrank_singularCohomologyRing_eq_two_mul_of_homotopyEquiv_zeroSectionCompl`,
  `TauCeti.finrank_modTwoCohomologyRing_eq_two_mul_of_homotopyEquiv_zeroSectionCompl`:
  topological Gysin kernel and half-dimension theorems on $E^\times$, $S(E)$, and
  homotopy-equivalent sphere bundles.
- `GradedAlgebra.decomposables`, `GradedAlgebra.indecomposables`,
  `GradedAlgebra.adjoin_eq_top_of_indecomposables_surj`,
  `GradedAlgebra.adjoin_eq_top_of_connected_indecomposables_surj`,
  `GradedAlgebra.map_graded_eq_inf_range`,
  `GradedAlgebra.exists_mem_graded_mul_of_mem_ideal_span_singleton`,
  `GradedAlgebra.eq_zero_of_mem_graded_of_mem_ideal_span_singleton_of_lt`,
  `GradedAlgebra.pieceMapToImage`, `GradedAlgebra.indecomposablesMapToImage`,
  `GradedAlgebra.bijective_indecomposablesMapToImage_of_ker_eq_span_singleton`,
  `GradedAlgebra.indecomposablesEquivOfKerEqSpanSingleton`: graded decomposables, generation
  criterion, and principal-kernel indecomposable isomorphism theorem.
- `LinearMap.exists_exact_triangle_finrank_eq_two_mul`,
  `LinearMap.exists_not_finrank_eq_two_mul_of_missing_exactness`,
  `Polynomial.X_not_mem_decomposables_monomialSubmodule`,
  `Polynomial.X_sq_mem_decomposables_monomialSubmodule`,
  `Polynomial.nontrivial_indecomposables_monomialSubmodule_one`,
  `Polynomial.subsingleton_indecomposables_monomialSubmodule_two`: witnesses.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Set
open scoped DirectSum ContinuousMap

universe w u v

/-! ### Exact-triangle and graded Gysin half-dimension theorems -/

namespace LinearMap

section ExactTriangle

variable {K : Type*} [DivisionRing K]
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- If `V →[p] W →[φ] V` is exact at `W` over a division ring `K` and `V` is finite-dimensional,
then `W` is finite-dimensional. -/
theorem finiteDimensional_of_exact_triangle [Module.Finite K V]
    (p : V →ₗ[K] W) (φ : W →ₗ[K] V) (hp : LinearMap.range p = LinearMap.ker φ) :
    Module.Finite K W := by
  have hker : Module.Finite K (LinearMap.ker φ) := by rw [← hp]; infer_instance
  have hquot : Module.Finite K (W ⧸ LinearMap.ker φ) :=
    Module.Finite.equiv φ.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker φ)

/-- **Exact-triangle half-dimension theorem.** For any 3-term exact triangle
`V →[e] V →[p] W →[φ] V` over a division ring `K` with `V` finite-dimensional,
`Module.finrank K W = 2 * Module.finrank K (LinearMap.range p)`. -/
theorem finrank_eq_two_mul_finrank_range_of_exact_triangle [Module.Finite K V]
    (e : V →ₗ[K] V) (p : V →ₗ[K] W) (φ : W →ₗ[K] V)
    (he : LinearMap.range e = LinearMap.ker p)
    (hp : LinearMap.range p = LinearMap.ker φ)
    (hφ : LinearMap.range φ = LinearMap.ker e) :
    Module.finrank K W = 2 * Module.finrank K (LinearMap.range p) := by
  have hfinW : Module.Finite K W := finiteDimensional_of_exact_triangle p φ hp
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := LinearMap.finrank_range_add_finrank_ker e
  have h3 := LinearMap.finrank_range_add_finrank_ker p
  rw [hφ, ← hp] at h1
  rw [he] at h2
  omega

end ExactTriangle

/-- Positive witness for the exact-triangle half-dimension theorem on `V = W = K × K`. -/
theorem exists_exact_triangle_finrank_eq_two_mul (K : Type*) [DivisionRing K] :
    ∃ (e p φ : (K × K) →ₗ[K] (K × K)),
      LinearMap.range e = LinearMap.ker p ∧
      LinearMap.range p = LinearMap.ker φ ∧
      LinearMap.range φ = LinearMap.ker e ∧
      Module.finrank K (K × K) = 2 ∧
      Module.finrank K (LinearMap.range p) = 1 ∧
      Module.finrank K (K × K) = 2 * Module.finrank K (LinearMap.range p) := by
  let e : (K × K) →ₗ[K] (K × K) := (LinearMap.inr K K K).comp (LinearMap.fst K K K)
  let p : (K × K) →ₗ[K] (K × K) := (LinearMap.inl K K K).comp (LinearMap.fst K K K)
  let φ : (K × K) →ₗ[K] (K × K) := (LinearMap.inr K K K).comp (LinearMap.snd K K K)
  have he : LinearMap.range e = LinearMap.ker p := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.inr_apply, LinearMap.inl_apply, Prod.mk.injEq, Prod.mk_eq_zero, and_true, e, p]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx.symm, fun hx ↦ ⟨⟨y, 0⟩, hx.symm, rfl⟩⟩
  have hp : LinearMap.range p = LinearMap.ker φ := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk.injEq, Prod.mk_eq_zero,
      true_and, p, φ]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨⟨x, 0⟩, rfl, hy.symm⟩⟩
  have hφ : LinearMap.range φ = LinearMap.ker e := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.inr_apply, Prod.mk.injEq, Prod.mk_eq_zero, true_and, e, φ]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx.symm, fun hx ↦ ⟨⟨0, y⟩, hx.symm, rfl⟩⟩
  have hdim : Module.finrank K (K × K) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  have hEq := finrank_eq_two_mul_finrank_range_of_exact_triangle e p φ he hp hφ
  exact ⟨e, p, φ, he, hp, hφ, hdim, by omega, hEq⟩

/-- Sharpness counterexample: dropping `range φ = ker e` while retaining `range e = ker p` and
`range p = ker φ` breaks the factor-of-`2` dimension identity on `V = W = K`. -/
theorem exists_not_finrank_eq_two_mul_of_missing_exactness (K : Type*) [DivisionRing K] :
    ∃ (e p φ : K →ₗ[K] K),
      LinearMap.range e = LinearMap.ker p ∧
      LinearMap.range p = LinearMap.ker φ ∧
      LinearMap.range φ ≠ LinearMap.ker e ∧
      Module.finrank K K ≠ 2 * Module.finrank K (LinearMap.range p) := by
  refine ⟨0, LinearMap.id, 0, by simp, by simp, ?_, ?_⟩
  · intro h
    have h1 : (1 : K) ∈ LinearMap.ker (0 : K →ₗ[K] K) := by simp
    rw [← h, LinearMap.range_zero] at h1
    exact one_ne_zero h1
  · rw [LinearMap.range_id, finrank_top, Module.finrank_self]
    omega

end LinearMap

namespace DirectSum

section GradedGysin

variable {K : Type*} [Ring K]
  {B E : ℕ → Type*} [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
  [∀ n, AddCommGroup (E n)] [∀ n, Module K (E n)]

/-- Total degree-`+r` linear endomorphism of `⨁ n, B n` assembled from a degree-wise family
`e : ∀ m, B m →ₗ[K] B (m + r)`. -/
def gysinTotalMul {r : ℕ} (e : ∀ m : ℕ, B m →ₗ[K] B (m + r)) :
    (⨁ n : ℕ, B n) →ₗ[K] (⨁ n : ℕ, B n) :=
  DirectSum.toModule K ℕ (⨁ n : ℕ, B n) fun m ↦ (DirectSum.lof K ℕ B (m + r)).comp (e m)

theorem gysinTotalMul_def {r : ℕ} (e : ∀ m : ℕ, B m →ₗ[K] B (m + r)) :
    gysinTotalMul e =
      DirectSum.toModule K ℕ (⨁ n : ℕ, B n) fun m ↦ (DirectSum.lof K ℕ B (m + r)).comp (e m) :=
  rfl

@[simp, grind =]
theorem gysinTotalMul_of {r : ℕ} (e : ∀ m : ℕ, B m →ₗ[K] B (m + r)) (m : ℕ) (x : B m) :
    gysinTotalMul e (DirectSum.of B m x) = DirectSum.of B (m + r) (e m x) := by
  rw [gysinTotalMul_def, ← DirectSum.lof_eq_of K, DirectSum.toModule_lof, LinearMap.comp_apply,
    DirectSum.lof_eq_of]

/-- Coordinates of `gysinTotalMul e x` vanish in degrees strictly below `r`. -/
theorem gysinTotalMul_apply_of_lt {r : ℕ} (e : ∀ m : ℕ, B m →ₗ[K] B (m + r))
    (x : ⨁ n : ℕ, B n) {n : ℕ} (hn : n < r) : gysinTotalMul e x n = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m a => rw [gysinTotalMul_of]; exact DirectSum.of_eq_of_ne (m + r) n (e m a) (by omega)
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, add_zero]

@[simp, grind =]
theorem gysinTotalMul_apply_add {r : ℕ} (e : ∀ m : ℕ, B m →ₗ[K] B (m + r))
    (x : ⨁ n : ℕ, B n) (m : ℕ) : gysinTotalMul e x (m + r) = e m (x m) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k a =>
    rw [gysinTotalMul_of]
    by_cases hkm : k = m
    · subst hkm; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne (k + r) (m + r) (e k a) (by omega),
        DirectSum.of_eq_of_ne k m a (Ne.symm hkm), map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]

/-- Total degree-`-(r - 1)` connecting homomorphism `(⨁ n, E n) →ₗ[K] (⨁ m, B m)` assembled from
`φ : ∀ m, E (m + (r - 1)) →ₗ[K] B m`, vanishing on degrees `< r - 1`. -/
def gysinTotalPush {r : ℕ} (φ : ∀ m : ℕ, E (m + (r - 1)) →ₗ[K] B m) :
    (⨁ n : ℕ, E n) →ₗ[K] (⨁ m : ℕ, B m) :=
  DirectSum.toModule K ℕ (⨁ m : ℕ, B m) fun n ↦
    if h : r - 1 ≤ n then
      (DirectSum.lof K ℕ B (n - (r - 1))).comp
        ((φ (n - (r - 1))).comp
          (Eq.ndrec (motive := fun k ↦ E n →ₗ[K] E k) LinearMap.id (Nat.sub_add_cancel h).symm))
    else 0

theorem gysinTotalPush_def {r : ℕ} (φ : ∀ m : ℕ, E (m + (r - 1)) →ₗ[K] B m) :
    gysinTotalPush φ =
      DirectSum.toModule K ℕ (⨁ m : ℕ, B m) fun n ↦
        if h : r - 1 ≤ n then
          (DirectSum.lof K ℕ B (n - (r - 1))).comp
            ((φ (n - (r - 1))).comp
              (Eq.ndrec (motive := fun k ↦ E n →ₗ[K] E k) LinearMap.id
                (Nat.sub_add_cancel h).symm))
        else 0 :=
  rfl

/-- Evaluating `gysinTotalPush φ` on a homogeneous generator in degree `< r - 1` gives `0`. -/
theorem gysinTotalPush_of_lt {r : ℕ} (φ : ∀ m : ℕ, E (m + (r - 1)) →ₗ[K] B m)
    {n : ℕ} (hn : n < r - 1) (y : E n) : gysinTotalPush φ (DirectSum.of E n y) = 0 := by
  rw [gysinTotalPush_def, ← DirectSum.lof_eq_of K, DirectSum.toModule_lof,
    dite_eq_right_of_eq_false (eq_false (by omega))]
  rfl

@[simp, grind =]
theorem gysinTotalPush_of_add {r : ℕ} (φ : ∀ m : ℕ, E (m + (r - 1)) →ₗ[K] B m)
    (m : ℕ) (y : E (m + (r - 1))) :
    gysinTotalPush φ (DirectSum.of E (m + (r - 1)) y) = DirectSum.of B m (φ m y) := by
  have hle : r - 1 ≤ m + (r - 1) := Nat.le_add_left _ _
  rw [gysinTotalPush_def, ← DirectSum.lof_eq_of K, DirectSum.toModule_lof,
    dite_eq_left_of_eq_true (eq_true hle)]
  have hsub : m + (r - 1) - (r - 1) = m := Nat.add_sub_cancel m (r - 1)
  generalize hpf : (Nat.sub_add_cancel hle).symm = hEq
  clear hpf; revert hEq; rw [hsub]; intro hEq; rfl

@[simp, grind =]
theorem gysinTotalPush_apply {r : ℕ} (φ : ∀ m : ℕ, E (m + (r - 1)) →ₗ[K] B m)
    (z : ⨁ n : ℕ, E n) (m : ℕ) : gysinTotalPush φ z m = φ m (z (m + (r - 1))) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    by_cases hn : n < r - 1
    · rw [gysinTotalPush_of_lt φ hn y, DirectSum.zero_apply,
        DirectSum.of_eq_of_ne n (m + (r - 1)) y (by omega), map_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + (r - 1) := ⟨n - (r - 1), (Nat.sub_add_cancel (by omega)).symm⟩
      rw [gysinTotalPush_of_add]
      by_cases hkm : k = m
      · subst hkm; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne k m (φ k y) (Ne.symm hkm),
          DirectSum.of_eq_of_ne (k + (r - 1)) (m + (r - 1)) y (by omega), map_zero]
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hz₁, hz₂]

/-- Exactness at `⨁ n, B n`: `range (gysinTotalMul e) = ker (DirectSum.lmap p)`. -/
theorem range_gysinTotalMul_eq_ker_lmap {r : ℕ}
    (e : ∀ m : ℕ, B m →ₗ[K] B (m + r)) (p : ∀ n : ℕ, B n →ₗ[K] E n)
    (hker_lt : ∀ n < r, LinearMap.ker (p n) = ⊥)
    (hker_add : ∀ m : ℕ, LinearMap.range (e m) = LinearMap.ker (p (m + r))) :
    LinearMap.range (gysinTotalMul e) = LinearMap.ker (DirectSum.lmap p) := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    rw [LinearMap.mem_ker]; refine DirectSum.ext fun n ↦ ?_
    rw [DirectSum.lmap_apply, DirectSum.zero_apply]
    by_cases hn : n < r
    · rw [gysinTotalMul_apply_of_lt e x hn, map_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [gysinTotalMul_apply_add]
      exact LinearMap.mem_ker.mp (hker_add m ▸ ⟨x m, rfl⟩)
  · intro hy; rw [LinearMap.mem_ker] at hy; classical
    rw [← DirectSum.sum_support_of y]; refine Submodule.sum_mem _ fun n _ ↦ ?_
    have hpn : p n (y n) = 0 := by
      simpa only [DirectSum.lmap_apply, DirectSum.zero_apply] using
        congrArg (fun f : ⨁ k, E k ↦ f n) hy
    by_cases hn : n < r
    · have hyn : y n = 0 := by
        have hmem : y n ∈ LinearMap.ker (p n) := LinearMap.mem_ker.mpr hpn
        rw [hker_lt n hn] at hmem; exact hmem
      rw [hyn, map_zero]; exact Submodule.zero_mem _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, (Nat.sub_add_cancel (by omega)).symm⟩
      obtain ⟨a, ha⟩ : y (m + r) ∈ LinearMap.range (e m) := by
        rw [hker_add m, LinearMap.mem_ker]; exact hpn
      exact ⟨DirectSum.of B m a, by rw [gysinTotalMul_of, ha]⟩

/-- Exactness at `⨁ n, E n`: `range (DirectSum.lmap p) = ker (gysinTotalPush φ)`. -/
theorem range_lmap_eq_ker_gysinTotalPush {r : ℕ}
    (p : ∀ n : ℕ, B n →ₗ[K] E n) (φ : ∀ m : ℕ, E (m + (r - 1)) →ₗ[K] B m)
    (hrange_lt : ∀ n < r - 1, LinearMap.range (p n) = ⊤)
    (hrange_add : ∀ m : ℕ, LinearMap.range (p (m + (r - 1))) = LinearMap.ker (φ m)) :
    LinearMap.range (DirectSum.lmap p) = LinearMap.ker (gysinTotalPush φ) := by
  ext z; constructor
  · rintro ⟨x, rfl⟩
    rw [LinearMap.mem_ker]; refine DirectSum.ext fun m ↦ ?_
    rw [gysinTotalPush_apply, DirectSum.lmap_apply, DirectSum.zero_apply]
    exact LinearMap.mem_ker.mp (hrange_add m ▸ ⟨x (m + (r - 1)), rfl⟩)
  · intro hz; rw [LinearMap.mem_ker] at hz; classical
    rw [← DirectSum.sum_support_of z]; refine Submodule.sum_mem _ fun n _ ↦ ?_
    by_cases hn : n < r - 1
    · obtain ⟨b, hb⟩ : z n ∈ LinearMap.range (p n) := by rw [hrange_lt n hn]; trivial
      exact ⟨DirectSum.of B n b, by rw [DirectSum.lmap_of, hb]⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + (r - 1) := ⟨n - (r - 1), (Nat.sub_add_cancel (by omega)).symm⟩
      have hcoord : φ m (z (m + (r - 1))) = 0 := by
        simpa only [gysinTotalPush_apply, DirectSum.zero_apply] using
          congrArg (fun f : ⨁ k, B k ↦ f m) hz
      obtain ⟨b, hb⟩ : z (m + (r - 1)) ∈ LinearMap.range (p (m + (r - 1))) := by
        rw [hrange_add m, LinearMap.mem_ker]; exact hcoord
      exact ⟨DirectSum.of B (m + (r - 1)) b, by rw [DirectSum.lmap_of, hb]⟩

/-- Exactness at the connecting position: `range (gysinTotalPush φ) = ker (gysinTotalMul e)`. -/
theorem range_gysinTotalPush_eq_ker_gysinTotalMul {r : ℕ}
    (e : ∀ m : ℕ, B m →ₗ[K] B (m + r)) (φ : ∀ m : ℕ, E (m + (r - 1)) →ₗ[K] B m)
    (hrange_φ : ∀ m : ℕ, LinearMap.range (φ m) = LinearMap.ker (e m)) :
    LinearMap.range (gysinTotalPush φ) = LinearMap.ker (gysinTotalMul e) := by
  ext x; constructor
  · rintro ⟨z, rfl⟩
    rw [LinearMap.mem_ker]; refine DirectSum.ext fun n ↦ ?_
    rw [DirectSum.zero_apply]
    by_cases hn : n < r
    · exact gysinTotalMul_apply_of_lt e (gysinTotalPush φ z) hn
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [gysinTotalMul_apply_add, gysinTotalPush_apply]
      exact LinearMap.mem_ker.mp (hrange_φ m ▸ ⟨z (m + (r - 1)), rfl⟩)
  · intro hx; rw [LinearMap.mem_ker] at hx; classical
    rw [← DirectSum.sum_support_of x]; refine Submodule.sum_mem _ fun m _ ↦ ?_
    have hem : e m (x m) = 0 := by
      simpa only [gysinTotalMul_apply_add, DirectSum.zero_apply] using
        congrArg (fun f : ⨁ k, B k ↦ f (m + r)) hx
    obtain ⟨y, hy⟩ : x m ∈ LinearMap.range (φ m) := by rw [hrange_φ m, LinearMap.mem_ker]; exact hem
    exact ⟨DirectSum.of E (m + (r - 1)) y, by rw [gysinTotalPush_of_add, hy]⟩

end GradedGysin

section GradedGysinDim

variable {K : Type*} [DivisionRing K]
  {B E : ℕ → Type*} [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
  [∀ n, AddCommGroup (E n)] [∀ n, Module K (E n)]

/-- In a degree-wise exact graded Gysin sequence over a division ring `K`, finite-dimensionality
of `⨁ n, B n` implies finite-dimensionality of `⨁ n, E n`. -/
theorem finiteDimensional_of_graded_gysin [Module.Finite K (⨁ n : ℕ, B n)] {r : ℕ}
    (p : ∀ n : ℕ, B n →ₗ[K] E n) (φ : ∀ m : ℕ, E (m + (r - 1)) →ₗ[K] B m)
    (hrange_lt : ∀ n < r - 1, LinearMap.range (p n) = ⊤)
    (hrange_add : ∀ m : ℕ, LinearMap.range (p (m + (r - 1))) = LinearMap.ker (φ m)) :
    Module.Finite K (⨁ n : ℕ, E n) :=
  LinearMap.finiteDimensional_of_exact_triangle (DirectSum.lmap p) (gysinTotalPush φ)
    (range_lmap_eq_ker_gysinTotalPush p φ hrange_lt hrange_add)

/-- **Graded Gysin half-dimension theorem.** For any degree-wise exact graded Gysin sequence over a
division ring `K` with `⨁ n, B n` finite-dimensional,
`Module.finrank K (⨁ n, E n) = 2 * Module.finrank K (LinearMap.range (DirectSum.lmap p))`. -/
theorem finrank_eq_two_mul_finrank_range_of_graded_gysin [Module.Finite K (⨁ n : ℕ, B n)] {r : ℕ}
    (e : ∀ m : ℕ, B m →ₗ[K] B (m + r)) (p : ∀ n : ℕ, B n →ₗ[K] E n)
    (φ : ∀ m : ℕ, E (m + (r - 1)) →ₗ[K] B m)
    (hker_lt : ∀ n < r, LinearMap.ker (p n) = ⊥)
    (hker_add : ∀ m : ℕ, LinearMap.range (e m) = LinearMap.ker (p (m + r)))
    (hrange_lt : ∀ n < r - 1, LinearMap.range (p n) = ⊤)
    (hrange_add : ∀ m : ℕ, LinearMap.range (p (m + (r - 1))) = LinearMap.ker (φ m))
    (hrange_φ : ∀ m : ℕ, LinearMap.range (φ m) = LinearMap.ker (e m)) :
    Module.finrank K (⨁ n : ℕ, E n) = 2 * Module.finrank K (LinearMap.range (DirectSum.lmap p)) :=
  LinearMap.finrank_eq_two_mul_finrank_range_of_exact_triangle
    (gysinTotalMul e) (DirectSum.lmap p) (gysinTotalPush φ)
    (range_gysinTotalMul_eq_ker_lmap e p hker_lt hker_add)
    (range_lmap_eq_ker_gysinTotalPush p φ hrange_lt hrange_add)
    (range_gysinTotalPush_eq_ker_gysinTotalMul e φ hrange_φ)

end GradedGysinDim

end DirectSum

/-! ### Topological instantiation on Thom pairs, deleted total spaces, and sphere bundles -/

namespace TauCeti

private lemma range_eq_ker_of_shortComplex_exact {K : Type w} [CommRing K]
    {X Y Z : ModuleCat.{w} K} {f : X ⟶ Y} {g : Y ⟶ Z} {h0 : f ≫ g = 0}
    (hex : (ShortComplex.mk f g h0).Exact) :
    LinearMap.range f.hom = LinearMap.ker g.hom := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using
      ConcreteCategory.congr_hom h0 x
  · intro hy
    exact (ShortComplex.moduleCat_exact_iff _).1 hex y (LinearMap.mem_ker.mp hy)

section SphereBundleProj

variable {B : Type w} [TopologicalSpace B] (F : Type*) [TopologicalSpace F]
  (E : B → Type w) [∀ b, NormedAddCommGroup (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E]

/-- The projection `S(E) ⟶ B` of the unit sphere bundle onto the base space, factoring through
the inclusion `S(E) ↪ E^\times` and the bundle projection `E ⟶ B`. -/
def sphereBundleProjGysinDimension : TopCat.of (sphereBundle F E) ⟶ TopCat.of B :=
  TopCat.ofHom (ContinuousMap.inclusion fun _ hv ↦
      mem_zeroSectionCompl.2 (norm_ne_zero_iff.1 ((mem_sphereBundle.1 hv).trans_ne one_ne_zero))) ≫
    (thomPair F E).map ≫ thomPairProj F E

theorem sphereBundleProj_def :
    sphereBundleProjGysinDimension F E =
      TopCat.ofHom (ContinuousMap.inclusion fun _ hv ↦
          mem_zeroSectionCompl.2
            (norm_ne_zero_iff.1 ((mem_sphereBundle.1 hv).trans_ne one_ne_zero))) ≫
        (thomPair F E).map ≫ thomPairProj F E :=
  rfl

@[simp, grind =]
theorem sphereBundleProj_apply_gysin_dimension (v : sphereBundle F E) :
    sphereBundleProjGysinDimension F E v = v.1.proj :=
  thomPairProj_apply F E v.1

end SphereBundleProj

section SphereBundleProjHomotopy

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Factorization of `sphereBundleProjGysinDimension F E` through
`gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm)`. -/
theorem sphereBundleProj_eq_homotopyEquiv_comp
    (hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.2‖) :
    sphereBundleProjGysinDimension F E =
      TopCat.ofHom (gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm)).toFun ≫
        (thomPair F E).map ≫ thomPairProj F E := by
  ext v
  have hval : (TopCat.ofHom (gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm)).toFun ≫
      (thomPair F E).map ≫ thomPairProj F E) v =
      thomPairProj F E (gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm) v).1 := rfl
  exact (sphereBundleProj_apply_gysin_dimension F E v).trans
    ((congrArg TotalSpace.proj
      (coe_gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm) v)).symm.trans
      ((thomPairProj_apply F E _).symm.trans hval.symm))

end SphereBundleProjHomotopy

section FiberBundlePullbackMap

variable {B : Type w} [TopologicalSpace B] (F : Type*) [TopologicalSpace F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type w} [CommRing K]

/-- On `(TopCat.of B).SingularCohomologyRing K`, `DirectSum.lmap (gysinSlitPullback ...)` equals
the linear map of `TopCat.singularCohomologyRingMap K ((thomPair F E).map ≫ thomPairProj F E)`. -/
theorem lmap_gysinSlitPullback_eq_singularCohomologyRingMap :
    DirectSum.lmap (fun n : ℕ ↦ (gysinSlitPullback F E (ModuleCat.of K K) n).hom) =
      (TopCat.singularCohomologyRingMap K
        ((thomPair F E).map ≫ thomPairProj F E)).toLinearMap := by
  apply DirectSum.linearMap_ext; intro n; apply LinearMap.ext; intro a
  change DirectSum.lmap (fun k : ℕ ↦ (gysinSlitPullback F E (ModuleCat.of K K) k).hom)
      (DirectSum.of _ n a) =
    TopCat.singularCohomologyRingMap K ((thomPair F E).map ≫ thomPairProj F E)
      (DirectSum.of _ n a)
  rw [DirectSum.lmap_of, TopCat.singularCohomologyRingMap_of]; rfl

end FiberBundlePullbackMap

section LowDegreeAndKernel

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type w} [CommRing K]

/-- When `Hⁿ(E, E^\times; M) = 0`, `gysinSlitPullback F E M n` has trivial kernel. -/
theorem ker_gysinSlitPullback_eq_bot_of_lt (M : ModuleCat.{w} K) {r n : ℕ} (hn : n < r)
    (hlow : ∀ k < r, Subsingleton ((thomPair F E).singularCohomology (ModuleCat.of K K) K M k)) :
    LinearMap.ker (gysinSlitPullback F E M n).hom = ⊥ := by
  rw [eq_bot_iff]; intro b hb
  change gysinSlitPullback F E M n b = 0 at hb; rw [gysinSlitPullback_apply] at hb
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((thomPair F E).singularCohomology_exact_space (ModuleCat.of K K) K M n)
    (TopCat.singularCohomologyMap (thomPairProj F E) n b) hb
  have hsub := hlow n hn
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact (thomPairProjCohomologyEquiv F E (ModuleCat.of K K) K M n).injective
    (hy.symm.trans (map_zero _).symm)

/-- When `H^{n+1}(E, E^\times; M) = 0` (`n < r - 1`), `gysinSlitPullback F E M n` is surjective. -/
theorem range_gysinSlitPullback_eq_top_of_lt (M : ModuleCat.{w} K) {r n : ℕ} (hn : n < r - 1)
    (hlow : ∀ k < r, Subsingleton ((thomPair F E).singularCohomology (ModuleCat.of K K) K M k)) :
    LinearMap.range (gysinSlitPullback F E M n).hom = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hsub := hlow (n + 1) (by omega)
  have hδ : (thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M n (n + 1) rfl x = 0 :=
    Subsingleton.elim _ 0
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((thomPair F E).singularCohomology_exact_subspace (ModuleCat.of K K) K M n (n + 1) rfl) x hδ
  refine ⟨TopCat.singularCohomologyMap (zeroSectionHom F E) n z, ?_⟩
  change gysinSlitPullback F E M n (TopCat.singularCohomologyMap (zeroSectionHom F E) n z) = x
  rw [gysinSlitPullback_apply]
  have hz' : TopCat.singularCohomologyMap (thomPairProj F E) n
      (TopCat.singularCohomologyMap (zeroSectionHom F E) n z) = z :=
    (thomPairProjCohomologyEquiv F E (ModuleCat.of K K) K M n).apply_symm_apply z
  rw [hz']; exact hz

/-- On `(TopCat.of B).SingularCohomologyRing K`, the assembled Gysin Euler-cup map equals right
multiplication by the homogeneous Euler class `DirectSum.of _ r (eulerClass ... r u)`. -/
theorem gysinTotalMul_gysinCupEuler_eq_mulRight {r : ℕ}
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) :
    DirectSum.gysinTotalMul
        (fun m : ℕ ↦ (gysinCupEuler F E (ModuleCat.of K K) m (m + r) rfl u).hom) =
      LinearMap.mulRight K
        (DirectSum.of (fun n : ℕ ↦
          ((TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type w)) r
          (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E r u)) := by
  apply DirectSum.linearMap_ext; intro m; apply LinearMap.ext; intro a
  change DirectSum.gysinTotalMul
      (fun k : ℕ ↦ (gysinCupEuler F E (ModuleCat.of K K) k (k + r) rfl u).hom)
      (DirectSum.of _ m a) =
    DirectSum.of _ m a * DirectSum.of _ r
      (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E r u)
  rw [DirectSum.gysinTotalMul_of, TopCat.singularCohomologyRing_of_mul_of]
  congr 1
  rw [gysinCupEuler_apply, TopCat.singularCup_rightUnitor_eq_leftUnitor]

/-- **Ring-level Gysin kernel theorem (deleted total space, arbitrary commutative ring `K`).**
The kernel of `π₀^* : H^*(B; K) →ₐ[K] H^*(E^\times; K)` equals the image of right cup
multiplication by the Euler class `e(u)`. -/
theorem ker_singularCohomologyRingMap_slitProj {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E (ModuleCat.of K K) u)
    (hlow : ∀ n < r, Subsingleton
      ((thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)) :
    LinearMap.ker (TopCat.singularCohomologyRingMap K
        ((thomPair F E).map ≫ thomPairProj F E)).toLinearMap =
      LinearMap.range (LinearMap.mulRight K
        (DirectSum.of (fun n : ℕ ↦
          ((TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type w)) r
          (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E r u))) := by
  rw [← gysinTotalMul_gysinCupEuler_eq_mulRight F E u,
    ← lmap_gysinSlitPullback_eq_singularCohomologyRingMap F E]
  exact (DirectSum.range_gysinTotalMul_eq_ker_lmap
    (fun m : ℕ ↦ (gysinCupEuler F E (ModuleCat.of K K) m (m + r) rfl u).hom)
    (fun n : ℕ ↦ (gysinSlitPullback F E (ModuleCat.of K K) n).hom)
    (fun n hn ↦ ker_gysinSlitPullback_eq_bot_of_lt F E (ModuleCat.of K K) hn hlow)
    (fun m ↦ range_eq_ker_of_shortComplex_exact
      (gysin_exact_base F E (ModuleCat.of K K) (rfl : m + r = m + r) hu))).symm

end LowDegreeAndKernel

section TopologicalHalfDimension

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type w} [Field K] [Module.Finite K ((TopCat.of B).SingularCohomologyRing K)]
  {r : ℕ} (hr : 1 ≤ r)
  {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
  (hu : IsThomIsoClass F E (ModuleCat.of K K) u)
  (hlow : ∀ n < r, Subsingleton
    ((thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n))

include hr hu hlow

/-- Over a field `K`, finite-dimensionality of `H^*(B; K)` implies finite-dimensionality of
`H^*(E^\times; K)` for a degree-`r` (`r ≥ 1`) Thom isomorphism class with low-degree vanishing. -/
theorem finiteDimensional_singularCohomologyRing_zeroSectionCompl :
    Module.Finite K ((TopCat.of (zeroSectionCompl F E)).SingularCohomologyRing K) :=
  DirectSum.finiteDimensional_of_graded_gysin
    (fun n : ℕ ↦ (gysinSlitPullback F E (ModuleCat.of K K) n).hom)
    (fun m : ℕ ↦ (gysinConnecting F E (ModuleCat.of K K) (m + (r - 1)) m (by omega) hu).hom)
    (fun n hn ↦ range_gysinSlitPullback_eq_top_of_lt F E (ModuleCat.of K K) hn hlow)
    (fun m ↦ range_eq_ker_of_shortComplex_exact
      (gysin_exact_slit F E (ModuleCat.of K K) (n := m + (r - 1)) (q := m) (by omega) hu))

/-- **Topological Gysin half-dimension theorem (deleted total space, arbitrary field `K`).** -/
theorem finrank_singularCohomologyRing_zeroSectionCompl_eq_two_mul_finrank_range :
    Module.finrank K ((TopCat.of (zeroSectionCompl F E)).SingularCohomologyRing K) =
      2 * Module.finrank K (LinearMap.range
        (TopCat.singularCohomologyRingMap K
          ((thomPair F E).map ≫ thomPairProj F E)).toLinearMap) := by
  rw [← lmap_gysinSlitPullback_eq_singularCohomologyRingMap F E]
  exact DirectSum.finrank_eq_two_mul_finrank_range_of_graded_gysin
    (fun m : ℕ ↦ (gysinCupEuler F E (ModuleCat.of K K) m (m + r) rfl u).hom)
    (fun n : ℕ ↦ (gysinSlitPullback F E (ModuleCat.of K K) n).hom)
    (fun m : ℕ ↦ (gysinConnecting F E (ModuleCat.of K K) (m + (r - 1)) m (by omega) hu).hom)
    (fun n hn ↦ ker_gysinSlitPullback_eq_bot_of_lt F E (ModuleCat.of K K) hn hlow)
    (fun m ↦ range_eq_ker_of_shortComplex_exact
      (gysin_exact_base F E (ModuleCat.of K K) (rfl : m + r = m + r) hu))
    (fun n hn ↦ range_gysinSlitPullback_eq_top_of_lt F E (ModuleCat.of K K) hn hlow)
    (fun m ↦ range_eq_ker_of_shortComplex_exact
      (gysin_exact_slit F E (ModuleCat.of K K) (n := m + (r - 1)) (q := m) (by omega) hu))
    (fun m ↦ range_eq_ker_of_shortComplex_exact
      (gysin_exact_connecting F E (ModuleCat.of K K) (n := m + (r - 1)) (q := m) (m := m + r)
        (by omega) rfl hu))

/-- **Homotopy-transferred topological Gysin half-dimension theorem (arbitrary field `K`).** -/
theorem finrank_singularCohomologyRing_eq_two_mul_of_homotopyEquiv_zeroSectionCompl
    {S : Type w} [TopologicalSpace S] (p : TopCat.of S ⟶ TopCat.of B)
    (e : S ≃ₕ zeroSectionCompl F E)
    (hp : ContinuousMap.Homotopy
      (TopCat.ofHom e.toFun ≫ (thomPair F E).map ≫ thomPairProj F E).hom p.hom) :
    Module.finrank K ((TopCat.of S).SingularCohomologyRing K) =
      2 * Module.finrank K
        (LinearMap.range (TopCat.singularCohomologyRingMap K p).toLinearMap) := by
  let eAlg := TopCat.singularCohomologyRingEquivOfHomotopyEquiv K e
  let f₀ : (TopCat.of B).SingularCohomologyRing K →ₗ[K]
      (TopCat.of (zeroSectionCompl F E)).SingularCohomologyRing K :=
    (TopCat.singularCohomologyRingMap K ((thomPair F E).map ≫ thomPairProj F E)).toLinearMap
  have hfin : Module.Finite K ((TopCat.of (zeroSectionCompl F E)).SingularCohomologyRing K) :=
    finiteDimensional_singularCohomologyRing_zeroSectionCompl F E hr hu hlow
  have hdim_eq : Module.finrank K ((TopCat.of S).SingularCohomologyRing K) =
      Module.finrank K ((TopCat.of (zeroSectionCompl F E)).SingularCohomologyRing K) :=
    eAlg.toLinearEquiv.finrank_eq.symm
  have hcomp : (TopCat.singularCohomologyRingMap K p).toLinearMap =
      eAlg.toLinearEquiv.toLinearMap.comp f₀ := by
    rw [← TopCat.singularCohomologyRingMap_eq_of_homotopy K hp,
      TopCat.singularCohomologyRingMap_comp]; rfl
  have hrange_eq : Module.finrank K
      (LinearMap.range (TopCat.singularCohomologyRingMap K p).toLinearMap) =
      Module.finrank K (LinearMap.range f₀) := by
    rw [hcomp, LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq eAlg.toLinearEquiv (LinearMap.range f₀)
  rw [hdim_eq, hrange_eq]
  exact finrank_singularCohomologyRing_zeroSectionCompl_eq_two_mul_finrank_range F E hr hu hlow

end TopologicalHalfDimension

section SphereBundleHalfDimension

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type w} [Field K] [Module.Finite K ((TopCat.of B).SingularCohomologyRing K)]
  (hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.2‖) {r : ℕ} (hr : 1 ≤ r)
  {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
  (hu : IsThomIsoClass F E (ModuleCat.of K K) u)
  (hlow : ∀ n < r, Subsingleton
    ((thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n))

include hnorm hr hu hlow

/-- Finite-dimensionality of `H^*(B; K)` implies finite-dimensionality of `H^*(S(E); K)`. -/
theorem finiteDimensional_singularCohomologyRing_sphereBundle :
    Module.Finite K ((TopCat.of (sphereBundle F E)).SingularCohomologyRing K) := by
  have hfin : Module.Finite K ((TopCat.of (zeroSectionCompl F E)).SingularCohomologyRing K) :=
    finiteDimensional_singularCohomologyRing_zeroSectionCompl F E hr hu hlow
  exact Module.Finite.equiv
    (TopCat.singularCohomologyRingEquivOfHomotopyEquiv K
      (gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm))).toLinearEquiv

/-- **Topological Gysin half-dimension theorem (unit sphere bundle `S(E)`, arbitrary field `K`).**
-/
theorem finrank_singularCohomologyRing_sphereBundle_eq_two_mul_finrank_range :
    Module.finrank K ((TopCat.of (sphereBundle F E)).SingularCohomologyRing K) =
      2 * Module.finrank K (LinearMap.range
        (TopCat.singularCohomologyRingMap K (sphereBundleProjGysinDimension F E)).toLinearMap) := by
  refine finrank_singularCohomologyRing_eq_two_mul_of_homotopyEquiv_zeroSectionCompl F E hr hu hlow
    (sphereBundleProjGysinDimension F E)
    (gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm)) ?_
  erw [← sphereBundleProj_eq_homotopyEquiv_comp F E hnorm]
  exact ContinuousMap.Homotopy.refl _

end SphereBundleHalfDimension

section ModTwoGysin

variable {B : Type} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {r : ℕ}
  {u : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) r}
  (hu : IsThomIsoClass F E (ModuleCat.of (ZMod 2) (ZMod 2)) u)
  (hlow : ∀ n < r, Subsingleton
    ((thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) n))

include hu hlow

/-- **Mod-`2` principal-ideal Gysin kernel theorem (deleted total space).** Over `ZMod 2`, the
kernel of `π₀^*` is the principal ideal generated by the mod-`2` Euler class `e(u)`. -/
theorem ker_modTwoCohomologyRingMap_slitProj :
    RingHom.ker (TopCat.modTwoCohomologyRingMap
        ((thomPair F E).map ≫ thomPairProj F E)).toRingHom =
      Ideal.span {(DirectSum.of (TopCat.of B).modTwoCohomology r
        (eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
          (ModuleCat.of (ZMod 2) (ZMod 2)) F E r u))} := by
  have hker := ker_singularCohomologyRingMap_slitProj (K := ZMod 2) F E hu hlow
  ext x; rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  have hx : x ∈ LinearMap.ker (TopCat.singularCohomologyRingMap (ZMod 2)
      ((thomPair F E).map ≫ thomPairProj F E)).toLinearMap ↔
      x ∈ LinearMap.range (LinearMap.mulRight (ZMod 2)
        (DirectSum.of (TopCat.of B).modTwoCohomology r
          (eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
            (ModuleCat.of (ZMod 2) (ZMod 2)) F E r u))) := by rw [hker]
  simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, LinearMap.mem_range,
    LinearMap.mulRight_apply] at hx
  change TopCat.singularCohomologyRingMap (ZMod 2) ((thomPair F E).map ≫ thomPairProj F E) x = 0 ↔ _
  rw [hx]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm.trans (mul_comm _ _)⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, (mul_comm _ _).trans hc.symm⟩⟩

/-- **Homotopy-transferred mod-`2` principal-ideal Gysin kernel theorem.** -/
theorem ker_modTwoCohomologyRingMap_of_homotopyEquiv_zeroSectionCompl
    {S : Type} [TopologicalSpace S] (p : TopCat.of S ⟶ TopCat.of B)
    (e : S ≃ₕ zeroSectionCompl F E)
    (hp : ContinuousMap.Homotopy
      (TopCat.ofHom e.toFun ≫ (thomPair F E).map ≫ thomPairProj F E).hom p.hom) :
    RingHom.ker (TopCat.modTwoCohomologyRingMap p).toRingHom =
      Ideal.span {(DirectSum.of (TopCat.of B).modTwoCohomology r
        (eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
          (ModuleCat.of (ZMod 2) (ZMod 2)) F E r u))} := by
  rw [← TopCat.modTwoCohomologyRingMap_eq_of_homotopy hp, TopCat.modTwoCohomologyRingMap_comp,
    ← ker_modTwoCohomologyRingMap_slitProj F E hu hlow]
  ext x
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply]
  exact map_eq_zero_iff (TopCat.modTwoCohomologyRingEquivOfHomotopyEquiv e)
    (AlgEquiv.injective _)

/-- **Mod-`2` Gysin half-dimension theorem (deleted total space `E^\times`).** -/
theorem finrank_modTwoCohomologyRing_zeroSectionCompl_eq_two_mul_finrank_range
    [Module.Finite (ZMod 2) (TopCat.of B).ModTwoCohomologyRing] (hr : 1 ≤ r) :
    Module.finrank (ZMod 2) (TopCat.of (zeroSectionCompl F E)).ModTwoCohomologyRing =
      2 * Module.finrank (ZMod 2) (LinearMap.range
        (TopCat.modTwoCohomologyRingMap ((thomPair F E).map ≫ thomPairProj F E)).toLinearMap) :=
  finrank_singularCohomologyRing_zeroSectionCompl_eq_two_mul_finrank_range (K := ZMod 2)
    F E hr hu hlow

/-- **Homotopy-transferred mod-`2` Gysin half-dimension theorem.** -/
theorem finrank_modTwoCohomologyRing_eq_two_mul_of_homotopyEquiv_zeroSectionCompl
    [Module.Finite (ZMod 2) (TopCat.of B).ModTwoCohomologyRing] (hr : 1 ≤ r)
    {S : Type} [TopologicalSpace S] (p : TopCat.of S ⟶ TopCat.of B)
    (e : S ≃ₕ zeroSectionCompl F E)
    (hp : ContinuousMap.Homotopy
      (TopCat.ofHom e.toFun ≫ (thomPair F E).map ≫ thomPairProj F E).hom p.hom) :
    Module.finrank (ZMod 2) (TopCat.of S).ModTwoCohomologyRing =
      2 * Module.finrank (ZMod 2) (LinearMap.range
        (TopCat.modTwoCohomologyRingMap p).toLinearMap) :=
  finrank_singularCohomologyRing_eq_two_mul_of_homotopyEquiv_zeroSectionCompl (K := ZMod 2)
    F E hr hu hlow p e hp

end ModTwoGysin

section ModTwoSphereBundleGysin

variable {B : Type} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.2‖) {r : ℕ}
  {u : (thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) r}
  (hu : IsThomIsoClass F E (ModuleCat.of (ZMod 2) (ZMod 2)) u)
  (hlow : ∀ n < r, Subsingleton
    ((thomPair F E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) n))

include hnorm hu hlow

/-- **Mod-`2` principal-ideal Gysin kernel theorem (unit sphere bundle `S(E)`).** -/
theorem ker_modTwoCohomologyRingMap_sphereBundleProj :
    RingHom.ker (TopCat.modTwoCohomologyRingMap (sphereBundleProjGysinDimension F E)).toRingHom =
      Ideal.span {(DirectSum.of (TopCat.of B).modTwoCohomology r
        (eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
          (ModuleCat.of (ZMod 2) (ZMod 2)) F E r u))} := by
  refine ker_modTwoCohomologyRingMap_of_homotopyEquiv_zeroSectionCompl F E hu hlow
    (sphereBundleProjGysinDimension F E)
    (gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm)) ?_
  erw [← sphereBundleProj_eq_homotopyEquiv_comp F E hnorm]
  exact ContinuousMap.Homotopy.refl _

/-- **Mod-`2` Gysin half-dimension theorem (unit sphere bundle `S(E)`).** -/
theorem finrank_modTwoCohomologyRing_sphereBundle_eq_two_mul_finrank_range
    [Module.Finite (ZMod 2) (TopCat.of B).ModTwoCohomologyRing] (hr : 1 ≤ r) :
    Module.finrank (ZMod 2) (TopCat.of (sphereBundle F E)).ModTwoCohomologyRing =
      2 * Module.finrank (ZMod 2) (LinearMap.range
        (TopCat.modTwoCohomologyRingMap (sphereBundleProjGysinDimension F E)).toLinearMap) :=
  finrank_singularCohomologyRing_sphereBundle_eq_two_mul_finrank_range (K := ZMod 2)
    F E hnorm hr hu hlow

end ModTwoSphereBundleGysin

end TauCeti

/-! ### Graded decomposables and indecomposables API -/

namespace GradedAlgebra

section Decomposables

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

private lemma coe_decompose_sum (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    {ι : Type*} (s : Finset ι) (f : ι → A) (r : ℕ) :
    (DirectSum.decompose 𝒜 (∑ k ∈ s, f k) r : A) =
      ∑ k ∈ s, (DirectSum.decompose 𝒜 (f k) r : A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, DirectSum.decompose_add,
      DirectSum.add_apply, Submodule.coe_add, ih]

/-- The `K`-submodule `D(𝒜 r) ≤ 𝒜 r` of degree-`r` decomposable elements of an `ℕ`-graded family
`𝒜 : ℕ → Submodule K A`, spanned by all products `x * y` with `x ∈ 𝒜 i`, `y ∈ 𝒜 j`, `0 < i`,
`0 < j`, and `i + j = r`. -/
def decomposables (𝒜 : ℕ → Submodule K A) (r : ℕ) : Submodule K (𝒜 r) :=
  Submodule.span K
    { z : 𝒜 r | ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = r ∧
        ∃ x ∈ 𝒜 i, ∃ y ∈ 𝒜 j, (z : A) = x * y }

/-- Definitional unfolding of `GradedAlgebra.decomposables`. -/
theorem decomposables_def (𝒜 : ℕ → Submodule K A) (r : ℕ) :
    decomposables 𝒜 r =
      Submodule.span K
        { z : 𝒜 r | ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = r ∧
            ∃ x ∈ 𝒜 i, ∃ y ∈ 𝒜 j, (z : A) = x * y } :=
  rfl

/-- The degree-`r` module of indecomposables `Q(𝒜 r) = 𝒜 r ⧸ D(𝒜 r)`. -/
abbrev indecomposables (𝒜 : ℕ → Submodule K A) (r : ℕ) : Type _ :=
  𝒜 r ⧸ decomposables 𝒜 r

/-- Any homogeneous element `z : 𝒜 r` equal to a product `x * y` of positive-degree elements
`x ∈ 𝒜 i`, `y ∈ 𝒜 j` (`i + j = r`) belongs to `decomposables 𝒜 r`. -/
theorem mem_decomposables_of_eq_mul {𝒜 : ℕ → Submodule K A} {r i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hij : i + j = r) {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j)
    (z : 𝒜 r) (hz : (z : A) = x * y) : z ∈ decomposables 𝒜 r :=
  Submodule.subset_span ⟨i, j, hi, hj, hij, x, hx, y, hy, hz⟩

/-- In a multiplicatively graded family `[SetLike.GradedMonoid 𝒜]`, the product of two
positive-degree homogeneous elements belongs to `decomposables 𝒜 r`. -/
theorem mem_decomposables_of_mul {𝒜 : ℕ → Submodule K A} [SetLike.GradedMonoid 𝒜] {r i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hij : i + j = r) {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    (⟨x * y, hij ▸ SetLike.GradedMul.mul_mem hx hy⟩ : 𝒜 r) ∈ decomposables 𝒜 r :=
  mem_decomposables_of_eq_mul hi hj hij hx hy _ rfl

/-- Degree-`0` decomposables are trivial (`⊥`). -/
@[simp]
theorem decomposables_zero_eq_bot (𝒜 : ℕ → Submodule K A) : decomposables 𝒜 0 = ⊥ := by
  rw [decomposables_def, eq_bot_iff, Submodule.span_le]
  rintro z ⟨i, j, hi, hj, hij, -⟩; omega

/-- Degree-`1` decomposables are trivial (`⊥`). -/
@[simp]
theorem decomposables_one_eq_bot (𝒜 : ℕ → Submodule K A) : decomposables 𝒜 1 = ⊥ := by
  rw [decomposables_def, eq_bot_iff, Submodule.span_le]
  rintro z ⟨i, j, hi, hj, hij, -⟩; omega

/-- **Graded algebra generation criterion.** If `𝒜 0 ⊆ Algebra.adjoin K S` and for every `r ≥ 1`
every indecomposable class in `𝒜 r ⧸ D(𝒜 r)` is represented by an element of
`𝒜 r ∩ Algebra.adjoin K S`, then `Algebra.adjoin K S = ⊤`. -/
theorem adjoin_eq_top_of_indecomposables_surj (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    (S : Set A)
    (h0 : ∀ x ∈ 𝒜 0, x ∈ Algebra.adjoin K S)
    (hpos : ∀ r : ℕ, 1 ≤ r → ∀ u : indecomposables 𝒜 r,
      ∃ y : 𝒜 r, (y : A) ∈ Algebra.adjoin K S ∧ (decomposables 𝒜 r).mkQ y = u) :
    Algebra.adjoin K S = ⊤ := by
  have hdeg : ∀ r : ℕ, ∀ x ∈ 𝒜 r, x ∈ Algebra.adjoin K S := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro x hx
      cases r with
      | zero => exact h0 x hx
      | succ r =>
        have hdecomp_mem : ∀ d ∈ decomposables 𝒜 (r + 1), (d : A) ∈ Algebra.adjoin K S := by
          intro d hd
          refine Submodule.span_induction ?_ (Subalgebra.zero_mem _)
            (fun _ _ _ _ h₁ h₂ ↦ Subalgebra.add_mem _ h₁ h₂)
            (fun c _ _ h₁ ↦ Subalgebra.smul_mem _ h₁ c) hd
          rintro z ⟨i, j, hi, hj, hij, a, ha, b, hb, hz⟩
          rw [hz]
          exact Subalgebra.mul_mem _ (ih i (by omega) a ha) (ih j (by omega) b hb)
        obtain ⟨y, hy_adj, hy_q⟩ := hpos (r + 1) (Nat.succ_pos r)
          ((decomposables 𝒜 (r + 1)).mkQ ⟨x, hx⟩)
        have hsub : (⟨x, hx⟩ : 𝒜 (r + 1)) - y ∈ decomposables 𝒜 (r + 1) := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
          exact hy_q.symm
        have hdiff : x - (y : A) ∈ Algebra.adjoin K S := hdecomp_mem _ hsub
        simpa only [sub_add_cancel] using Subalgebra.add_mem _ hdiff hy_adj
  rw [eq_top_iff]; intro a _; classical
  rw [← DirectSum.sum_support_decompose 𝒜 a]
  exact Subalgebra.sum_mem _ fun n _ ↦ hdeg n _ (DirectSum.decompose 𝒜 a n).2

/-- Graded algebra generation criterion for connected graded `K`-algebras (`𝒜 0 = K · 1`). -/
theorem adjoin_eq_top_of_connected_indecomposables_surj (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    (hconn : ∀ x ∈ 𝒜 0, ∃ c : K, algebraMap K A c = x) (S : Set A)
    (hpos : ∀ r : ℕ, 1 ≤ r → ∀ u : indecomposables 𝒜 r,
      ∃ y : 𝒜 r, (y : A) ∈ Algebra.adjoin K S ∧ (decomposables 𝒜 r).mkQ y = u) :
    Algebra.adjoin K S = ⊤ :=
  adjoin_eq_top_of_indecomposables_surj 𝒜 S
    (fun x hx ↦ by obtain ⟨c, rfl⟩ := hconn x hx; exact Subalgebra.algebraMap_mem _ c) hpos

end Decomposables

section GradedMaps

variable {K A B : Type*} [CommRing K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]

/-- For a degree-preserving `K`-algebra homomorphism `f : A →ₐ[K] B` between `ℕ`-graded algebras,
the degree-`r` image `(𝒜 r).map f` coincides with `ℬ r ⊓ f.range`. -/
theorem map_graded_eq_inf_range (𝒜 : ℕ → Submodule K A) (ℬ : ℕ → Submodule K B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (f : A →ₐ[K] B)
    (hf : ∀ r : ℕ, ∀ x ∈ 𝒜 r, f x ∈ ℬ r) (r : ℕ) :
    (𝒜 r).map f.toLinearMap = ℬ r ⊓ f.range.toSubmodule := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hf r x hx, ⟨x, rfl⟩⟩
  · rintro ⟨hyB, ⟨a, rfl⟩⟩; classical
    change f a ∈ ℬ r at hyB
    refine ⟨(DirectSum.decompose 𝒜 a r : A), (DirectSum.decompose 𝒜 a r).2, ?_⟩
    have hfa : f a = ∑ k ∈ (DirectSum.decompose 𝒜 a).support,
        f (DirectSum.decompose 𝒜 a k : A) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
      exact map_sum f _ _
    have hcomp := congrArg (fun z : B ↦ (DirectSum.decompose ℬ z r : B)) hfa
    rw [DirectSum.decompose_of_mem_same ℬ hyB, coe_decompose_sum ℬ] at hcomp
    have hterm : ∀ k : ℕ,
        (DirectSum.decompose ℬ (f (DirectSum.decompose 𝒜 a k : A)) r : B) =
          if k = r then f (DirectSum.decompose 𝒜 a r : A) else 0 := by
      intro k
      by_cases hkr : k = r
      · subst hkr
        simp only [ite_true]
        exact DirectSum.decompose_of_mem_same ℬ (hf k _ (DirectSum.decompose 𝒜 a k).2)
      · simp only [hkr, ite_false]
        exact DirectSum.decompose_of_mem_ne ℬ (hf k _ (DirectSum.decompose 𝒜 a k).2) hkr
    simp_rw [hterm, Finset.sum_ite_eq'] at hcomp
    by_cases hsupp : r ∈ (DirectSum.decompose 𝒜 a).support
    · simp only [hsupp, ite_true] at hcomp; exact hcomp.symm
    · simp only [hsupp, ite_false] at hcomp
      have hr0 : DirectSum.decompose 𝒜 a r = 0 := by simpa [DFinsupp.mem_support_iff] using hsupp
      change f (DirectSum.decompose 𝒜 a r : A) = f a
      rw [hr0, ZeroMemClass.coe_zero, map_zero, hcomp]

/-- Restriction of `f : A →ₐ[K] B` to a surjective `K`-linear map from `𝒜 r` onto
`(𝒜 r).map f.toLinearMap`. -/
def pieceMapToImage (f : A →ₐ[K] B) (𝒜 : ℕ → Submodule K A) (r : ℕ) :
    𝒜 r →ₗ[K] (𝒜 r).map f.toLinearMap :=
  (f.toLinearMap.comp (𝒜 r).subtype).codRestrict ((𝒜 r).map f.toLinearMap)
    fun x ↦ ⟨x.1, x.2, rfl⟩

theorem pieceMapToImage_def (f : A →ₐ[K] B) (𝒜 : ℕ → Submodule K A) (r : ℕ) :
    pieceMapToImage f 𝒜 r =
      (f.toLinearMap.comp (𝒜 r).subtype).codRestrict ((𝒜 r).map f.toLinearMap)
        fun x ↦ ⟨x.1, x.2, rfl⟩ :=
  rfl

@[simp, grind =]
theorem coe_pieceMapToImage (f : A →ₐ[K] B) (𝒜 : ℕ → Submodule K A) (r : ℕ) (x : 𝒜 r) :
    ((pieceMapToImage f 𝒜 r x : (𝒜 r).map f.toLinearMap) : B) = f x :=
  rfl

/-- `pieceMapToImage f 𝒜 r` is surjective onto `(𝒜 r).map f.toLinearMap`. -/
theorem surjective_pieceMapToImage (f : A →ₐ[K] B) (𝒜 : ℕ → Submodule K A) (r : ℕ) :
    Function.Surjective (pieceMapToImage f 𝒜 r) := by
  rintro ⟨y, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

/-- `pieceMapToImage f 𝒜 r` maps `decomposables 𝒜 r` onto the decomposables of the image family. -/
theorem map_decomposables_eq (f : A →ₐ[K] B) (𝒜 : ℕ → Submodule K A) [SetLike.GradedMonoid 𝒜]
    (r : ℕ) :
    (decomposables 𝒜 r).map (pieceMapToImage f 𝒜 r) =
      decomposables (fun n ↦ (𝒜 n).map f.toLinearMap) r := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, decomposables_def, Submodule.span_le]
    rintro z ⟨i, j, hi, hj, hij, x, hx, y, hy, hz⟩
    refine mem_decomposables_of_eq_mul (𝒜 := fun n ↦ (𝒜 n).map f.toLinearMap) hi hj hij
      (⟨x, hx, rfl⟩ : f x ∈ (𝒜 i).map f.toLinearMap)
      (⟨y, hy, rfl⟩ : f y ∈ (𝒜 j).map f.toLinearMap) (pieceMapToImage f 𝒜 r z) ?_
    rw [coe_pieceMapToImage, hz, map_mul]
  · rw [decomposables_def, Submodule.span_le]
    rintro u ⟨i, j, hi, hj, hij, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hu⟩
    refine ⟨⟨x * y, hij ▸ SetLike.GradedMul.mul_mem hx hy⟩,
      mem_decomposables_of_mul hi hj hij hx hy, Subtype.ext ?_⟩
    rw [coe_pieceMapToImage, map_mul]; exact hu.symm

/-- Induced surjective `K`-linear map on degree-`r` indecomposables from `𝒜 r ⧸ D(𝒜 r)` to
`f(𝒜 r) ⧸ D(f(𝒜 r))`. -/
def indecomposablesMapToImage (f : A →ₐ[K] B) (𝒜 : ℕ → Submodule K A) [SetLike.GradedMonoid 𝒜]
    (r : ℕ) :
    indecomposables 𝒜 r →ₗ[K] indecomposables (fun n ↦ (𝒜 n).map f.toLinearMap) r :=
  Submodule.mapQ (decomposables 𝒜 r) (decomposables (fun n ↦ (𝒜 n).map f.toLinearMap) r)
    (pieceMapToImage f 𝒜 r) (by rw [← Submodule.map_le_iff_le_comap, map_decomposables_eq])

theorem indecomposablesMapToImage_def (f : A →ₐ[K] B) (𝒜 : ℕ → Submodule K A)
    [SetLike.GradedMonoid 𝒜] (r : ℕ) :
    indecomposablesMapToImage f 𝒜 r =
      Submodule.mapQ (decomposables 𝒜 r) (decomposables (fun n ↦ (𝒜 n).map f.toLinearMap) r)
        (pieceMapToImage f 𝒜 r) (by rw [← Submodule.map_le_iff_le_comap, map_decomposables_eq]) :=
  rfl

@[simp, grind =]
theorem indecomposablesMapToImage_mk (f : A →ₐ[K] B) (𝒜 : ℕ → Submodule K A)
    [SetLike.GradedMonoid 𝒜] (r : ℕ) (x : 𝒜 r) :
    indecomposablesMapToImage f 𝒜 r (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (pieceMapToImage f 𝒜 r x) :=
  rfl

/-- `indecomposablesMapToImage f 𝒜 r` is always surjective. -/
theorem surjective_indecomposablesMapToImage (f : A →ₐ[K] B) (𝒜 : ℕ → Submodule K A)
    [SetLike.GradedMonoid 𝒜] (r : ℕ) :
    Function.Surjective (indecomposablesMapToImage f 𝒜 r) := by
  intro u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨x, rfl⟩ := surjective_pieceMapToImage f 𝒜 r y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

end GradedMaps

section PrincipalKernelIndecomposables

variable {K A B : Type*} [CommRing K] [CommRing A] [Algebra K A] [Ring B] [Algebra K B]

private lemma coe_decompose_mul_eq_sum (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    [∀ (i : ℕ) (x : 𝒜 i), Decidable (x ≠ 0)] (e w : A) (r : ℕ) :
    (DirectSum.decompose 𝒜 (e * w) r : A) =
      ∑ k ∈ (DirectSum.decompose 𝒜 w).support,
        (DirectSum.decompose 𝒜 (e * (DirectSum.decompose 𝒜 w k : A)) r : A) := by
  have hmul : e * w = ∑ k ∈ (DirectSum.decompose 𝒜 w).support,
      e * (DirectSum.decompose 𝒜 w k : A) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 w]
    rw [Finset.mul_sum]
  rw [hmul, coe_decompose_sum 𝒜]

/-- **Homogeneous principal-ideal factorization.** If `e ∈ 𝒜 d` and `a ∈ 𝒜 r` lies in
`Ideal.span {e}` with `d ≤ r`, then `a = e * z` for some homogeneous element `z ∈ 𝒜 (r - d)`. -/
theorem exists_mem_graded_mul_of_mem_ideal_span_singleton (𝒜 : ℕ → Submodule K A)
    [GradedAlgebra 𝒜] {d r : ℕ} {e a : A} (he : e ∈ 𝒜 d) (hdr : d ≤ r)
    (ha : a ∈ 𝒜 r) (hspan : a ∈ Ideal.span {e}) :
    ∃ z ∈ 𝒜 (r - d), a = e * z := by
  classical
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hspan
  refine ⟨(DirectSum.decompose 𝒜 w (r - d) : A), (DirectSum.decompose 𝒜 w (r - d)).2, ?_⟩
  have hcomp : e * w = ∑ k ∈ (DirectSum.decompose 𝒜 w).support,
      (DirectSum.decompose 𝒜 (e * (DirectSum.decompose 𝒜 w k : A)) r : A) := by
    rw [← DirectSum.decompose_of_mem_same 𝒜 ha]
    exact coe_decompose_mul_eq_sum 𝒜 e w r
  have hterm : ∀ k : ℕ,
      (DirectSum.decompose 𝒜 (e * (DirectSum.decompose 𝒜 w k : A)) r : A) =
        if k = r - d then e * (DirectSum.decompose 𝒜 w (r - d) : A) else 0 := by
    intro k
    have hmem : e * (DirectSum.decompose 𝒜 w k : A) ∈ 𝒜 (d + k) :=
      SetLike.GradedMul.mul_mem he (DirectSum.decompose 𝒜 w k).2
    by_cases hkr : k = r - d
    · subst hkr
      have hmem' : e * (DirectSum.decompose 𝒜 w (r - d) : A) ∈ 𝒜 r := by
        simpa only [Nat.add_sub_of_le hdr] using hmem
      simp only [ite_true]
      exact DirectSum.decompose_of_mem_same 𝒜 hmem'
    · simp only [hkr, ite_false]
      exact DirectSum.decompose_of_mem_ne 𝒜 hmem (by omega)
  simp_rw [hterm, Finset.sum_ite_eq'] at hcomp
  by_cases hsupp : r - d ∈ (DirectSum.decompose 𝒜 w).support
  · simp only [hsupp, ite_true] at hcomp; exact hcomp
  · simp only [hsupp, ite_false] at hcomp
    have hr0 : DirectSum.decompose 𝒜 w (r - d) = 0 := by
      simpa [DFinsupp.mem_support_iff] using hsupp
    rw [hr0, ZeroMemClass.coe_zero, mul_zero]; exact hcomp

/-- No nonzero homogeneous element of degree `r < d` belongs to `Ideal.span {e}` for `e ∈ 𝒜 d`. -/
theorem eq_zero_of_mem_graded_of_mem_ideal_span_singleton_of_lt (𝒜 : ℕ → Submodule K A)
    [GradedAlgebra 𝒜] {d r : ℕ} {e a : A} (he : e ∈ 𝒜 d) (hrd : r < d)
    (ha : a ∈ 𝒜 r) (hspan : a ∈ Ideal.span {e}) : a = 0 := by
  classical
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hspan
  rw [← DirectSum.decompose_of_mem_same 𝒜 ha, coe_decompose_mul_eq_sum 𝒜 e w r]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  exact DirectSum.decompose_of_mem_ne 𝒜
    (SetLike.GradedMul.mul_mem he (DirectSum.decompose 𝒜 w k).2) (by omega)

/-- **Indecomposable isomorphism theorem under homogeneous principal kernel.** For a `K`-algebra
homomorphism `f : A →ₐ[K] B` with kernel `Ideal.span {e}` (`e ∈ 𝒜 d`, `d > 0`), the induced map
`indecomposablesMapToImage f 𝒜 r : 𝒜 r ⧸ D(𝒜 r) →ₗ[K] f(𝒜 r) ⧸ D(f(𝒜 r))` is bijective for every
`r > d`. -/
theorem bijective_indecomposablesMapToImage_of_ker_eq_span_singleton (𝒜 : ℕ → Submodule K A)
    [GradedAlgebra 𝒜] (f : A →ₐ[K] B) {d r : ℕ} {e : A} (he : e ∈ 𝒜 d) (hd : 0 < d) (hdr : d < r)
    (hker : RingHom.ker f.toRingHom = Ideal.span {e}) :
    Function.Bijective (indecomposablesMapToImage f 𝒜 r) := by
  refine ⟨?_, surjective_indecomposablesMapToImage f 𝒜 r⟩
  rw [injective_iff_map_eq_zero]; intro u hu
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [indecomposablesMapToImage_mk, Submodule.Quotient.mk_eq_zero, ← map_decomposables_eq] at hu
  obtain ⟨y, hy, hyx⟩ := hu
  have hsub_ker : ((x - y : 𝒜 r) : A) ∈ RingHom.ker f.toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AddSubgroupClass.coe_sub, map_sub, sub_eq_zero]
    exact (congrArg Subtype.val hyx).symm
  rw [hker] at hsub_ker
  obtain ⟨z, hz, hxz⟩ :=
    exists_mem_graded_mul_of_mem_ideal_span_singleton 𝒜 he hdr.le (x - y).2 hsub_ker
  have hsub_dec : x - y ∈ decomposables 𝒜 r :=
    mem_decomposables_of_eq_mul hd (by omega) (Nat.add_sub_of_le hdr.le) he hz (x - y) hxz
  have hx_dec : x ∈ decomposables 𝒜 r := by
    simpa only [sub_add_cancel] using Submodule.add_mem _ hsub_dec hy
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx_dec

/-- Bundled `K`-linear equivalence on degree-`r` indecomposables induced by `f : A →ₐ[K] B` with
homogeneous principal kernel `Ideal.span {e}` (`e ∈ 𝒜 d`, `0 < d < r`). -/
def indecomposablesEquivOfKerEqSpanSingleton (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    (f : A →ₐ[K] B) {d r : ℕ} {e : A} (he : e ∈ 𝒜 d) (hd : 0 < d) (hdr : d < r)
    (hker : RingHom.ker f.toRingHom = Ideal.span {e}) :
    indecomposables 𝒜 r ≃ₗ[K] indecomposables (fun n ↦ (𝒜 n).map f.toLinearMap) r :=
  LinearEquiv.ofBijective (indecomposablesMapToImage f 𝒜 r)
    (bijective_indecomposablesMapToImage_of_ker_eq_span_singleton 𝒜 f he hd hdr hker)

theorem indecomposablesEquivOfKerEqSpanSingleton_def (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    (f : A →ₐ[K] B) {d r : ℕ} {e : A} (he : e ∈ 𝒜 d) (hd : 0 < d) (hdr : d < r)
    (hker : RingHom.ker f.toRingHom = Ideal.span {e}) :
    indecomposablesEquivOfKerEqSpanSingleton 𝒜 f he hd hdr hker =
      LinearEquiv.ofBijective (indecomposablesMapToImage f 𝒜 r)
        (bijective_indecomposablesMapToImage_of_ker_eq_span_singleton 𝒜 f he hd hdr hker) :=
  rfl

@[simp, grind =]
theorem indecomposablesEquivOfKerEqSpanSingleton_mk (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    (f : A →ₐ[K] B) {d r : ℕ} {e : A} (he : e ∈ 𝒜 d) (hd : 0 < d) (hdr : d < r)
    (hker : RingHom.ker f.toRingHom = Ideal.span {e}) (x : 𝒜 r) :
    indecomposablesEquivOfKerEqSpanSingleton 𝒜 f he hd hdr hker (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (pieceMapToImage f 𝒜 r x) :=
  rfl

end PrincipalKernelIndecomposables

end GradedAlgebra

/-! ### Polynomial decomposable and indecomposable witnesses -/

namespace Polynomial

/-- Non-vacuity witness: `X` does not lie in degree-`1` decomposables of
`Polynomial.monomialSubmodule (ZMod 2)`. -/
theorem X_not_mem_decomposables_monomialSubmodule :
    (⟨X, X_mem_monomialSubmodule (ZMod 2)⟩ : monomialSubmodule (ZMod 2) 1) ∉
      GradedAlgebra.decomposables (monomialSubmodule (ZMod 2)) 1 := by
  rw [GradedAlgebra.decomposables_one_eq_bot, Submodule.mem_bot]
  intro h
  exact X_ne_zero (congrArg (fun z : monomialSubmodule (ZMod 2) 1 ↦ (z : (ZMod 2)[X])) h)

/-- Positive decomposability witness: `X ^ 2` lies in degree-`2` decomposables of
`Polynomial.monomialSubmodule (ZMod 2)`. -/
theorem X_sq_mem_decomposables_monomialSubmodule :
    (⟨X ^ 2, X_pow_mem_monomialSubmodule (ZMod 2) 2⟩ : monomialSubmodule (ZMod 2) 2) ∈
      GradedAlgebra.decomposables (monomialSubmodule (ZMod 2)) 2 :=
  GradedAlgebra.mem_decomposables_of_eq_mul (i := 1) (j := 1) (by omega) (by omega) rfl
    (X_mem_monomialSubmodule (ZMod 2)) (X_mem_monomialSubmodule (ZMod 2)) _ (sq X)

/-- Degree-`1` indecomposables of `Polynomial.monomialSubmodule (ZMod 2)` are nontrivial. -/
theorem nontrivial_indecomposables_monomialSubmodule_one :
    Nontrivial (GradedAlgebra.indecomposables (monomialSubmodule (ZMod 2)) 1) := by
  refine nontrivial_of_ne
    (Submodule.Quotient.mk (⟨X, X_mem_monomialSubmodule (ZMod 2)⟩ : monomialSubmodule (ZMod 2) 1))
    0 ?_
  intro h
  exact X_not_mem_decomposables_monomialSubmodule ((Submodule.Quotient.mk_eq_zero _).mp h)

/-- Degree-`2` indecomposables of `Polynomial.monomialSubmodule (ZMod 2)` are trivial. -/
theorem subsingleton_indecomposables_monomialSubmodule_two :
    Subsingleton (GradedAlgebra.indecomposables (monomialSubmodule (ZMod 2)) 2) := by
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨⟨p, hp⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨⟨q, hq⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have hmem : ∀ (r : (ZMod 2)[X]) (hr : r ∈ monomialSubmodule (ZMod 2) 2),
      (⟨r, hr⟩ : monomialSubmodule (ZMod 2) 2) ∈
        GradedAlgebra.decomposables (monomialSubmodule (ZMod 2)) 2 := by
    intro r hr
    obtain ⟨c, rfl⟩ := mem_monomialSubmodule_iff.mp hr
    have heq : (⟨monomial 2 c, hr⟩ : monomialSubmodule (ZMod 2) 2) =
        c • (⟨X ^ 2, X_pow_mem_monomialSubmodule (ZMod 2) 2⟩ : monomialSubmodule (ZMod 2) 2) := by
      apply Subtype.ext
      change monomial 2 c = c • X ^ 2
      rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    rw [heq]
    exact Submodule.smul_mem _ c X_sq_mem_decomposables_monomialSubmodule
  rw [(Submodule.Quotient.mk_eq_zero _).mpr (hmem p hp),
    (Submodule.Quotient.mk_eq_zero _).mpr (hmem q hq)]

end Polynomial
