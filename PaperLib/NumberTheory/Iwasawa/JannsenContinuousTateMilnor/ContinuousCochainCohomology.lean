/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Continuous Inhomogeneous Cochain Cohomology

This module constructs the continuous inhomogeneous cochain complex `C^•_cont(G, M)` and its
cohomology `H^k_cont(G, M)` for a topological group `G` and continuous `G`-module `M` over a ring
`R`, establishes functoriality (pullback, coefficient maps, restriction, and inflation), and proves
natural low-degree comparison isomorphisms against `TauCeti.ContCohomology.{H0,H1,H2}` and
`continuousCohomology`, all under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.JannsenCohomology.ContCochain`, `mulFace`, `contCoboundary`,
  `contCochainComplex`, `contCohomology`: the continuous inhomogeneous cochain complex
  `C^•_cont(G, M)` and its cohomology `H^k_cont(G, M)`.
* `PaperLib.NumberTheory.JannsenCohomology.contCochainMap`, `contCochainComplexMap`,
  `contCohomologyMap`, `contCochainComplexCoeffMap`, `contCohomologyCoeffMap`,
  `contCohomologyRes`, `contCohomologyInfl`: functorial pullback, coefficient, restriction, and
  inflation maps.

## Main results

* `PaperLib.NumberTheory.JannsenCohomology.contCoboundary_comp_contCoboundary`: `d^{k+1} ∘ d^k = 0`.
* `PaperLib.NumberTheory.JannsenCohomology.contCohomologyZeroEquiv`, `contCohomologyOneEquiv`,
  `contCohomologyTwoEquiv`: natural comparison isomorphisms in degrees `0`, `1`, and `2` with
  `TauCeti.ContCohomology.{H0,H1,H2}`.
* `PaperLib.NumberTheory.JannsenCohomology.contCohomologyOneEquivContinuousCohomology`,
  `contCohomologyTwoEquivContinuousCohomology`: comparison with homogeneous continuous cohomology
  for discrete coefficients.

## References

* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257–274.
* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Chapter II.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.JannsenCohomology

open CategoryTheory Opposite TauCeti

universe u v w

/-! ## Section 1: Continuous Inhomogeneous Cochain Complex `C^•_cont(G, M)` -/

section ContCochainComplex

/-- The module of continuous inhomogeneous `k`-cochains `C(Fin k → G, M)`. -/
abbrev ContCochain (G : Type v) [TopologicalSpace G] (M : Type w) [TopologicalSpace M]
    (k : ℕ) : Type max v w :=
  C(Fin k → G, M)

/-- The `j`-th multiplicative face map `G^(k+1) → G^k` contracting `(g j, g (j+1))` to
`g j * g (j+1)` while keeping indices `< j` unchanged and shifting indices `> j` down by `1`. -/
def mulFace {G : Type v} [Mul G] {k : ℕ} (j : Fin k) (g : Fin (k + 1) → G) : Fin k → G :=
  Fin.contractNth j.castSucc (· * ·) g

private theorem mulFace_def {G : Type v} [Mul G] {k : ℕ} (j : Fin k) (g : Fin (k + 1) → G) :
    mulFace j g = Fin.contractNth j.castSucc (· * ·) g := by
  rfl

@[simp]
theorem mulFace_apply_of_lt {G : Type v} [Mul G] {k : ℕ} (j : Fin k) (g : Fin (k + 1) → G)
    (i : Fin k) (h : (i : ℕ) < j) : mulFace j g i = g i.castSucc :=
  Fin.contractNth_apply_of_lt j.castSucc (· * ·) g i h

@[simp]
theorem mulFace_apply_of_eq {G : Type v} [Mul G] {k : ℕ} (j : Fin k) (g : Fin (k + 1) → G)
    (i : Fin k) (h : (i : ℕ) = j) : mulFace j g i = g i.castSucc * g i.succ :=
  Fin.contractNth_apply_of_eq j.castSucc (· * ·) g i h

@[simp]
theorem mulFace_apply_of_gt {G : Type v} [Mul G] {k : ℕ} (j : Fin k) (g : Fin (k + 1) → G)
    (i : Fin k) (h : (j : ℕ) < i) : mulFace j g i = g i.succ :=
  Fin.contractNth_apply_of_gt j.castSucc (· * ·) g i h

private theorem continuous_contractNth_mul {G : Type v} [Mul G] [TopologicalSpace G]
    [ContinuousMul G] {k : ℕ} (j : Fin (k + 1)) :
    Continuous fun g : Fin (k + 1) → G ↦ Fin.contractNth j (· * ·) g := by
  refine continuous_pi fun i ↦ ?_
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · simpa only [Fin.contractNth_apply_of_lt j (· * ·) _ i hlt] using continuous_apply i.castSucc
  · have hmul : Continuous fun g : Fin (k + 1) → G ↦ g i.castSucc * g i.succ :=
      (continuous_apply i.castSucc).mul (continuous_apply i.succ)
    simpa only [Fin.contractNth_apply_of_eq j (· * ·) _ i heq] using hmul
  · simpa only [Fin.contractNth_apply_of_gt j (· * ·) _ i hgt] using continuous_apply i.succ

/-- Continuity of `mulFace j : (Fin (k + 1) → G) → (Fin k → G)`. -/
@[fun_prop]
theorem continuous_mulFace {G : Type v} [Mul G] [TopologicalSpace G] [ContinuousMul G]
    {k : ℕ} (j : Fin k) : Continuous (mulFace (G := G) j) :=
  continuous_contractNth_mul j.castSucc

variable (R : Type u) [Ring R] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M] [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M]

/-- The standard inhomogeneous coboundary operator
`d^k : C^k_cont(G, M) →ₗ[R] C^(k+1)_cont(G, M)`. -/
def contCoboundary (k : ℕ) : ContCochain G M k →ₗ[R] ContCochain G M (k + 1) where
  toFun f :=
    { toFun := fun g ↦
        g 0 • f (fun i ↦ g i.succ) +
          (∑ j : Fin k, (-1 : ℤ) ^ (j.val + 1) • f (mulFace j g)) +
          (-1 : ℤ) ^ (k + 1) • f (fun i ↦ g i.castSucc)
      continuous_toFun := by
        have h0 : Continuous fun g : Fin (k + 1) → G ↦ g 0 • f (fun i ↦ g i.succ) :=
          (continuous_apply 0).smul
            (f.continuous.comp (continuous_pi fun i ↦ continuous_apply i.succ))
        have hmid : Continuous fun g : Fin (k + 1) → G ↦
            ∑ j : Fin k, (-1 : ℤ) ^ (j.val + 1) • f (mulFace j g) := by
          classical
          refine Finset.induction_on (Finset.univ : Finset (Fin k))
            (by simpa using continuous_const) fun a s ha ih ↦ ?_
          have ha' : Continuous fun g : Fin (k + 1) → G ↦
              (-1 : ℤ) ^ (a.val + 1) • f (mulFace a g) :=
            (continuous_const_smul ((-1 : ℤ) ^ (a.val + 1))).comp
              (f.continuous.comp (continuous_mulFace a))
          have hadd : Continuous fun g : Fin (k + 1) → G ↦
              (-1 : ℤ) ^ (a.val + 1) • f (mulFace a g) +
                ∑ j ∈ s, (-1 : ℤ) ^ (j.val + 1) • f (mulFace j g) :=
            ha'.add ih
          simpa only [Finset.sum_insert ha] using hadd
        have hlast : Continuous fun g : Fin (k + 1) → G ↦
            (-1 : ℤ) ^ (k + 1) • f (fun i ↦ g i.castSucc) :=
          (continuous_const_smul ((-1 : ℤ) ^ (k + 1))).comp
            (f.continuous.comp (continuous_pi fun i ↦ continuous_apply i.castSucc))
        exact (h0.add hmid).add hlast }
  map_add' f₁ f₂ := by
    ext g
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r f := by
    ext g
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply, smul_add,
      Finset.smul_sum, smul_comm (g 0) r, smul_comm ((-1 : ℤ) ^ _) r]

/-- Pointwise alternating-sum evaluation formula for `contCoboundary`. -/
theorem contCoboundary_apply (k : ℕ) (f : ContCochain G M k) (g : Fin (k + 1) → G) :
    contCoboundary R G M k f g =
      g 0 • f (fun i ↦ g i.succ) +
        (∑ j : Fin k, (-1 : ℤ) ^ (j.val + 1) • f (mulFace j g)) +
        (-1 : ℤ) ^ (k + 1) • f (fun i ↦ g i.castSucc) := by
  rfl

private theorem contCoboundary_apply_eq_sum_contractNth (k : ℕ) (f : ContCochain G M k)
    (g : Fin (k + 1) → G) :
    contCoboundary R G M k f g =
      g 0 • f (fun i ↦ g i.succ) +
        ∑ j : Fin (k + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g) := by
  rw [contCoboundary_apply, add_assoc, Fin.sum_univ_castSucc]
  congr 1
  simp only [Fin.val_castSucc, mulFace_def, Fin.val_last, Fin.contractNth_last]
  rfl

/-- The inhomogeneous coboundary squares to zero: `d^{k+1} ∘ d^k = 0`. -/
theorem contCoboundary_comp_contCoboundary (k : ℕ) :
    contCoboundary R G M (k + 1) ∘ₗ contCoboundary R G M k = 0 := by
  let G' := ULift.{w} G
  let M' := ULift.{v} M
  let k' := ULift.{max v w} ℤ
  have : SMulCommClass G' k' M' := ⟨fun g r m ↦ ULift.ext (smul_comm g.down r.down m.down)⟩
  let A : Rep.{max v w} k' G' := Rep.ofDistribMulAction k' G' M'
  let downHom : A →+ M := { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  ext f g
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, ContinuousMap.zero_apply]
  let f' : (Fin k → G') → A := fun x ↦ ULift.up (f (fun i ↦ (x i).down))
  have hconDown : ∀ {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 1) → G'),
      (fun i ↦ (Fin.contractNth j (· * ·) x i).down) =
        Fin.contractNth j (· * ·) (fun i ↦ (x i).down) := fun j x ↦ by
    ext i
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
    · simp [Fin.contractNth_apply_of_lt _ _ _ _ hlt]
    · simp [Fin.contractNth_apply_of_eq _ _ _ _ heq]; rfl
    · simp [Fin.contractNth_apply_of_gt _ _ _ _ hgt]
  have hstep1 : ∀ x : Fin (k + 1) → G',
      ULift.down (inhomogeneousCochains.d A k f' x) =
        contCoboundary R G M k f (fun i ↦ (x i).down) := fun x ↦ by
    rw [inhomogeneousCochains.d_hom_apply, contCoboundary_apply_eq_sum_contractNth]
    change (x 0).down • f (fun i ↦ (x i.succ).down) +
        downHom (∑ j : Fin (k + 1),
          (-1 : k') ^ ((j : ℕ) + 1) • f' (Fin.contractNth j (· * ·) x)) = _
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((-1 : ℤ) ^ ((j : ℕ) + 1)) • f (fun i ↦ (Fin.contractNth j (· * ·) x i).down) = _
    rw [hconDown]
  have hstep2 : ULift.down (inhomogeneousCochains.d A (k + 1) (inhomogeneousCochains.d A k f')
      (fun i ↦ ULift.up (g i))) =
      contCoboundary R G M (k + 1) (contCoboundary R G M k f) g := by
    rw [inhomogeneousCochains.d_hom_apply, contCoboundary_apply_eq_sum_contractNth]
    change g 0 • ULift.down (inhomogeneousCochains.d A k f' (fun i ↦ ULift.up (g i.succ))) +
        downHom (∑ j : Fin (k + 2),
          (-1 : k') ^ ((j : ℕ) + 1) •
            inhomogeneousCochains.d A k f'
              (Fin.contractNth j (· * ·) (fun i ↦ ULift.up (g i)))) = _
    rw [hstep1]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
        ULift.down (inhomogeneousCochains.d A k f'
          (Fin.contractNth j (· * ·) (fun r ↦ ULift.up (g r)))) = _
    rw [hstep1, hconDown]
  rw [← hstep2]
  have hdd := groupCohomology.inhomogeneousCochains.d_comp_d k A
  have h0 : inhomogeneousCochains.d A (k + 1) (inhomogeneousCochains.d A k f') = 0 := by
    simpa [ModuleCat.hom_comp] using congrArg (fun φ ↦ φ f') hdd
  rw [h0]
  rfl

/-- The continuous inhomogeneous cochain complex `C^•_cont(G, M)` in
`CochainComplex (ModuleCat R) ℕ`. -/
@[expose]
def contCochainComplex : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of
    (fun k ↦ ModuleCat.of R (ContCochain G M k))
    (fun k ↦ ModuleCat.ofHom (contCoboundary R G M k))
    fun k ↦ by
      apply ModuleCat.hom_ext
      exact contCoboundary_comp_contCoboundary R G M k

@[simp]
theorem contCochainComplex_X (k : ℕ) :
    (contCochainComplex R G M).X k = ModuleCat.of R (ContCochain G M k) :=
  rfl

@[simp]
theorem contCochainComplex_d (k : ℕ) :
    (contCochainComplex R G M).d k (k + 1) = ModuleCat.ofHom (contCoboundary R G M k) := by
  simp [contCochainComplex]

/-- The underlying `R`-linear map of the `k`-th differential of `contCochainComplex` is
`contCoboundary R G M k`. -/
theorem contCochainComplex_d_hom (k : ℕ) :
    ((contCochainComplex R G M).d k (k + 1)).hom = contCoboundary R G M k := by
  rw [contCochainComplex_d]
  rfl

/-- The `k`-th continuous inhomogeneous cohomology module `H^k_cont(G, M)`. -/
@[expose]
def contCohomology (k : ℕ) : ModuleCat.{max v w} R :=
  (contCochainComplex R G M).homology k

end ContCochainComplex

/-! ### Functoriality: Pullback, Coefficient Maps, Restriction, and Inflation -/

section Functoriality

variable {R : Type u} [Ring R]
  {G : Type v} [Group G] [TopologicalSpace G]
  {H : Type v} [Group H] [TopologicalSpace H]
  {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
  {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul R N]

/-- Degree-`k` pullback map on continuous cochains induced by a continuous group homomorphism
`φ : H →ₜ* G` and a continuous compatible `R`-linear map `f : M →ₗ[R] N`. -/
def contCochainMap (φ : H →ₜ* G) (f : M →ₗ[R] N) (hf : Continuous f) (k : ℕ) :
    ContCochain G M k →ₗ[R] ContCochain H N k where
  toFun c :=
    { toFun := fun h ↦ f (c (fun i ↦ φ (h i)))
      continuous_toFun :=
        hf.comp (c.continuous.comp (continuous_pi fun i ↦ φ.continuous.comp (continuous_apply i))) }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem contCochainMap_apply (φ : H →ₜ* G) (f : M →ₗ[R] N) (hf : Continuous f) (k : ℕ)
    (c : ContCochain G M k) (h : Fin k → H) :
    contCochainMap φ f hf k c h = f (c (fun i ↦ φ (h i))) := by
  rfl

variable (R) [IsTopologicalGroup G] [IsTopologicalGroup H]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M]
  [DistribMulAction H N] [SMulCommClass H R N] [ContinuousSMul H N]

/-- Morphism of continuous inhomogeneous cochain complexes induced by a compatible pair
`(φ : H →ₜ* G, f : M →ₗ[R] N)`. -/
def contCochainComplexMap (φ : H →ₜ* G) (f : M →ₗ[R] N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    contCochainComplex R G M ⟶ contCochainComplex R H N :=
  CochainComplex.ofHom (fun k ↦ ModuleCat.ofHom (contCochainMap φ f hf k)) fun k ↦ by
    rw [contCochainComplex_d, contCochainComplex_d]
    change ModuleCat.ofHom (contCochainMap φ f hf k) ≫ ModuleCat.ofHom (contCoboundary R H N k) =
      ModuleCat.ofHom (contCoboundary R G M k) ≫ ModuleCat.ofHom (contCochainMap φ f hf (k + 1))
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
    congr 1
    ext c h
    simp only [LinearMap.comp_apply, contCoboundary_apply, contCochainMap_apply, map_add,
      map_sum, map_zsmul, hequiv]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hface : (fun i ↦ φ (mulFace j h i)) = mulFace j (fun i ↦ φ (h i)) := by
      ext i
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
      · simp [mulFace_apply_of_lt _ _ _ hlt]
      · simp [mulFace_apply_of_eq _ _ _ heq, map_mul]
      · simp [mulFace_apply_of_gt _ _ _ hgt]
    rw [hface]

@[simp]
theorem contCochainComplexMap_f_hom (φ : H →ₜ* G) (f : M →ₗ[R] N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (k : ℕ) :
    ((contCochainComplexMap R φ f hf hequiv).f k).hom = contCochainMap φ f hf k := by
  rfl

/-- Induced map on continuous cohomology `H^k_cont(G, M) ⟶ H^k_cont(H, N)` for a compatible pair
`(φ : H →ₜ* G, f : M →ₗ[R] N)`. -/
@[expose]
def contCohomologyMap (φ : H →ₜ* G) (f : M →ₗ[R] N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (k : ℕ) :
    contCohomology R G M k ⟶ contCohomology R H N k :=
  HomologicalComplex.homologyMap (contCochainComplexMap R φ f hf hequiv) k

end Functoriality

section SpecialMaps

variable (R : Type u) [Ring R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Coefficient-change morphism `C^•_cont(G, M) ⟶ C^•_cont(G, N)` for a continuous
`G`-equivariant `R`-linear map `f : M →ₗ[R] N`. -/
@[expose]
def contCochainComplexCoeffMap
    {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M]
    {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousConstSMul R N] [DistribMulAction G N] [SMulCommClass G R N] [ContinuousSMul G N]
    (f : M →ₗ[R] N) (hf : Continuous f)
    (hequiv : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    contCochainComplex R G M ⟶ contCochainComplex R G N :=
  contCochainComplexMap R (ContinuousMonoidHom.id G) f hf hequiv

/-- Coefficient-change map on cohomology `H^k_cont(G, M) ⟶ H^k_cont(G, N)`. -/
@[expose]
def contCohomologyCoeffMap
    {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M]
    {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousConstSMul R N] [DistribMulAction G N] [SMulCommClass G R N] [ContinuousSMul G N]
    (f : M →ₗ[R] N) (hf : Continuous f)
    (hequiv : ∀ (g : G) (m : M), f (g • m) = g • f m) (k : ℕ) :
    contCohomology R G M k ⟶ contCohomology R G N k :=
  contCohomologyMap R (ContinuousMonoidHom.id G) f hf hequiv k

/-- Restriction map `H^k_cont(G, M) ⟶ H^k_cont(U, M)` to a subgroup `U ≤ G`. -/
def contCohomologyRes (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [DistribMulAction G M]
    [SMulCommClass G R M] [ContinuousSMul G M] (U : Subgroup G) (k : ℕ) :
    contCohomology R G M k ⟶ contCohomology R U M k :=
  contCohomologyMap R (ContinuousMonoidHom.subgroupSubtype U) (LinearMap.id : M →ₗ[R] M)
    continuous_id (fun _ _ ↦ rfl) k

/-- Inflation map `H^k_cont(G ⧸ N, M^N) ⟶ H^k_cont(G, M)` for a normal subgroup `N ⊴ G`. -/
def contCohomologyInfl (M : Type w) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] (k : ℕ) :
    contCohomology ℤ (G ⧸ N) (FixedPoints.addSubgroup N M) k ⟶ contCohomology ℤ G M k :=
  contCohomologyMap ℤ (Subgroup.quotientMkContinuousMonoidHom N)
    (FixedPoints.addSubgroup N M).subtype.toIntLinearMap
    continuous_subtype_val
    N.fixedPoints_subtype_quotientMk_smul k

end SpecialMaps

/-! ### Low-Degree Comparison Isomorphisms (`H⁰`, `H¹`, `H²`) and Naturality -/

section LowDegreeComparison

private def homologyIsoSc'ModuleCat {R : Type u} [Ring R]
    (K : CochainComplex (ModuleCat.{v} R) ℕ) (i k j : ℕ)
    (hi : (ComplexShape.up ℕ).prev k = i) (hj : (ComplexShape.up ℕ).next k = j) :
    K.homology k ≅ (K.sc' i k j).moduleCatLeftHomologyData.H :=
  (ShortComplex.homologyMapIso (K.isoSc' i k j hi hj)).trans (K.sc' i k j).moduleCatHomologyIso

private theorem homologyIsoSc'ModuleCat_hom_homologyMap_mk {R : Type u} [Ring R]
    {K L : CochainComplex (ModuleCat.{v} R) ℕ} (φ : K ⟶ L) (i k j : ℕ)
    (hi : (ComplexShape.up ℕ).prev k = i) (hj : (ComplexShape.up ℕ).next k = j)
    (z : LinearMap.ker ((K.sc' i k j).g).hom) :
    (homologyIsoSc'ModuleCat L i k j hi hj).hom
        (HomologicalComplex.homologyMap φ k
          ((homologyIsoSc'ModuleCat K i k j hi hj).inv (Submodule.Quotient.mk z))) =
      Submodule.Quotient.mk
        ⟨(φ.f k).hom z.1, by
          rw [LinearMap.mem_ker]
          have hcomm := congrArg (fun ψ ↦ ψ.hom z.1) (φ.comm k j)
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
          change (L.d k j).hom ((φ.f k).hom z.1) = 0
          rw [hcomm, show (K.d k j).hom z.1 = 0 from z.2, map_zero]⟩ := by
  let ψ : K.sc' i k j ⟶ L.sc' i k j := (HomologicalComplex.shortComplexFunctor' _ _ i k j).map φ
  have hnat : (K.isoSc' i k j hi hj).inv ≫ (HomologicalComplex.shortComplexFunctor _ _ k).map φ ≫
      (L.isoSc' i k j hi hj).hom = ψ := by
    ext <;> simp [ψ, HomologicalComplex.isoSc']
  have hhom : (ShortComplex.homologyMapIso (K.isoSc' i k j hi hj)).inv ≫
      HomologicalComplex.homologyMap φ k ≫
      (ShortComplex.homologyMapIso (L.isoSc' i k j hi hj)).hom = ShortComplex.homologyMap ψ := by
    dsimp only [ShortComplex.homologyMapIso, HomologicalComplex.homologyMap]
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hnat]
  have hstep : (homologyIsoSc'ModuleCat L i k j hi hj).hom
        (HomologicalComplex.homologyMap φ k
          ((homologyIsoSc'ModuleCat K i k j hi hj).inv (Submodule.Quotient.mk z))) =
      (L.sc' i k j).moduleCatHomologyIso.hom
        (ShortComplex.homologyMap ψ
          ((K.sc' i k j).moduleCatHomologyIso.inv (Submodule.Quotient.mk z))) := by
    have hcomp := congrArg (fun f ↦ f.hom
        ((K.sc' i k j).moduleCatHomologyIso.inv (Submodule.Quotient.mk z))) hhom
    simpa [homologyIsoSc'ModuleCat] using congrArg (L.sc' i k j).moduleCatHomologyIso.hom hcomp
  rw [hstep, (ShortComplex.moduleCatCyclesIso_inv_π_apply (K.sc' i k j) z).symm]
  have hπ := congrArg (fun f ↦ f.hom ((K.sc' i k j).moduleCatCyclesIso.inv z))
    (ShortComplex.homologyπ_naturality ψ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
  rw [hπ, ShortComplex.π_moduleCatCyclesIso_hom_apply]
  congr 1
  apply Subtype.ext
  have hiL := ShortComplex.moduleCatCyclesIso_hom_i_apply (L.sc' i k j)
    (ShortComplex.cyclesMap ψ ((K.sc' i k j).moduleCatCyclesIso.inv z))
  have hc := congrArg (fun f ↦ f.hom ((K.sc' i k j).moduleCatCyclesIso.inv z))
    (ShortComplex.cyclesMap_i ψ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  exact hiL.trans (hc.trans (congrArg (φ.f k).hom
    (ShortComplex.moduleCatCyclesIso_inv_iCycles_apply (K.sc' i k j) z)))

private def quotientSubmoduleEquiv {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B]
    (S : Submodule ℤ A) (T : AddSubgroup B) (e : A ≃+ B)
    (h : AddSubgroup.map e.toAddMonoidHom S.toAddSubgroup = T) : (A ⧸ S) ≃+ (B ⧸ T) :=
  (QuotientAddGroup.quotientAddEquivOfEq (by rfl)).trans (QuotientAddGroup.congr _ _ e h)

private theorem quotientSubmoduleEquiv_mk {A B : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] (S : Submodule ℤ A) (T : AddSubgroup B) (e : A ≃+ B)
    (h : AddSubgroup.map e.toAddMonoidHom S.toAddSubgroup = T) (a : A) :
    quotientSubmoduleEquiv S T e h (Submodule.Quotient.mk a) = (e a : B ⧸ T) := rfl

private theorem upNat_prev_zero : (ComplexShape.up ℕ).prev 0 = 0 := by
  rw [ComplexShape.prev]; split_ifs with h
  · obtain ⟨j, hj⟩ := h; exact absurd hj (Nat.succ_ne_zero j)
  · rfl

private theorem upNat_next (k : ℕ) : (ComplexShape.up ℕ).next k = k + 1 :=
  (ComplexShape.up ℕ).next_eq' rfl

private theorem upNat_prev_succ (k : ℕ) : (ComplexShape.up ℕ).prev (k + 1) = k :=
  (ComplexShape.up ℕ).prev_eq' rfl

section FixedGM

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type w) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

private def contCochain1Equiv : ContCochain G M 1 ≃+ C(G, M) where
  toFun f := ⟨fun g ↦ f ![g],
    f.continuous.comp (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)⟩
  invFun f := ⟨fun g ↦ f (g 0), f.continuous.comp (continuous_apply 0)⟩
  left_inv f := ContinuousMap.ext fun _ ↦ congrArg f (funext fun i ↦ by fin_cases i; rfl)
  right_inv _ := ContinuousMap.ext fun _ ↦ rfl
  map_add' _ _ := ContinuousMap.ext fun _ ↦ rfl

private def contCochain2Equiv : ContCochain G M 2 ≃+ C(G × G, M) where
  toFun f := ⟨fun p ↦ f ![p.1, p.2], f.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd])⟩
  invFun f := ⟨fun g ↦ f (g 0, g 1),
    f.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩
  left_inv f := ContinuousMap.ext fun _ ↦ congrArg f (funext fun i ↦ by fin_cases i <;> rfl)
  right_inv _ := ContinuousMap.ext fun _ ↦ rfl
  map_add' _ _ := ContinuousMap.ext fun _ ↦ rfl

private theorem contCoboundary_zero_apply_eq (f : ContCochain G M 0) (g : Fin 1 → G) :
    contCoboundary ℤ G M 0 f g = TauCeti.ContCohomology.d0 G M (f Fin.elim0) (g 0) := by
  rw [contCoboundary_apply, TauCeti.ContCohomology.d0_apply,
    show (fun i : Fin 0 ↦ g i.succ) = Fin.elim0 from Subsingleton.elim _ _,
    show (fun i : Fin 0 ↦ g i.castSucc) = Fin.elim0 from Subsingleton.elim _ _]
  simp [sub_eq_add_neg]

private theorem contCoboundary_one_apply_eq (f : ContCochain G M 1) (g : Fin 2 → G) :
    contCoboundary ℤ G M 1 f g = TauCeti.ContCohomology.d1 G M (fun x ↦ f ![x]) (g 0, g 1) := by
  rw [contCoboundary_apply, TauCeti.ContCohomology.d1_apply,
    show (fun i : Fin 1 ↦ g i.succ) = ![g 1] from funext fun i ↦ by fin_cases i; rfl,
    show (fun i : Fin 1 ↦ g i.castSucc) = ![g 0] from funext fun i ↦ by fin_cases i; rfl,
    Fin.sum_univ_one,
    show mulFace (0 : Fin 1) g = ![g 0 * g 1] from funext fun i ↦ by
      fin_cases i; simp [mulFace_apply_of_eq]]
  simp [sub_eq_add_neg]

private theorem contCoboundary_two_apply_eq (f : ContCochain G M 2) (g : Fin 3 → G) :
    contCoboundary ℤ G M 2 f g =
      TauCeti.ContCohomology.d2 G M (fun p ↦ f ![p.1, p.2]) (g 0, g 1, g 2) := by
  rw [contCoboundary_apply, TauCeti.ContCohomology.d2_apply,
    show (fun i : Fin 2 ↦ g i.succ) = ![g 1, g 2] from funext fun i ↦ by fin_cases i <;> rfl,
    show (fun i : Fin 2 ↦ g i.castSucc) = ![g 0, g 1] from funext fun i ↦ by fin_cases i <;> rfl,
    Fin.sum_univ_two,
    show mulFace (0 : Fin 2) g = ![g 0 * g 1, g 2] from funext fun i ↦ by
      fin_cases i <;> simp [mulFace_apply_of_eq, mulFace_apply_of_gt],
    show mulFace (1 : Fin 2) g = ![g 0, g 1 * g 2] from funext fun i ↦ by
      fin_cases i <;> simp [mulFace_apply_of_lt, mulFace_apply_of_eq]]
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_one_zsmul,
    show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl,
    show (-1 : ℤ) ^ 2 = 1 by decide, show (-1 : ℤ) ^ 3 = -1 by decide, one_zsmul]
  abel

private def ker0EquivH0 :
    LinearMap.ker (((contCochainComplex ℤ G M).sc' 0 0 1).g).hom ≃+
      TauCeti.ContCohomology.H0 G M where
  toFun z := let f : ContCochain G M 0 := z.1; ⟨f Fin.elim0, (FixedPoints.mem_addSubgroup _ _ _).2
    fun g ↦ by
      have hmem : contCoboundary ℤ G M 0 f = 0 := by
        have h : ((contCochainComplex ℤ G M).d 0 1).hom f = 0 := z.2
        rwa [contCochainComplex_d_hom] at h
      have hz := congrArg (fun c : ContCochain G M 1 ↦ c ![g]) hmem
      rw [contCoboundary_zero_apply_eq, TauCeti.ContCohomology.d0_apply] at hz
      exact sub_eq_zero.1 hz⟩
  invFun m := ⟨ContinuousMap.const (Fin 0 → G) m.1, by
    change ((contCochainComplex ℤ G M).d 0 1).hom _ = 0
    rw [contCochainComplex_d_hom]
    change contCoboundary ℤ G M 0 (ContinuousMap.const (Fin 0 → G) m.1) = 0
    exact ContinuousMap.ext fun g ↦ by
      rw [contCoboundary_zero_apply_eq, TauCeti.ContCohomology.d0_apply,
        ContinuousMap.const_apply, ContinuousMap.zero_apply]
      exact sub_eq_zero.2 ((FixedPoints.mem_addSubgroup G M m.1).1 m.2 (g 0))⟩
  left_inv z := Subtype.ext <| ContinuousMap.ext fun _ ↦
    congrArg (show ContCochain G M 0 from z.1) (Subsingleton.elim _ _)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private def ker1EquivZ1 :
    LinearMap.ker (((contCochainComplex ℤ G M).sc' 0 1 2).g).hom ≃+
      TauCeti.ContCohomology.Z1 G M where
  toFun z := let f : ContCochain G M 1 := z.1; ⟨fun g ↦ f ![g],
    TauCeti.ContCohomology.mem_Z1_iff.2 ⟨(contCochain1Equiv G M f).continuous,
      TauCeti.ContCohomology.d1_apply_eq_zero_iff.1 <| funext fun p ↦ by
        have hmem : contCoboundary ℤ G M 1 f = 0 := by
          have h : ((contCochainComplex ℤ G M).d 1 2).hom f = 0 := z.2
          rwa [contCochainComplex_d_hom] at h
        have hz := congrArg (fun c : ContCochain G M 2 ↦ c ![p.1, p.2]) hmem
        rwa [contCoboundary_one_apply_eq] at hz⟩⟩
  invFun z := ⟨(contCochain1Equiv G M).symm ⟨z.1, (TauCeti.ContCohomology.mem_Z1_iff.1 z.2).1⟩, by
    change ((contCochainComplex ℤ G M).d 1 2).hom _ = 0
    rw [contCochainComplex_d_hom]; change contCoboundary ℤ G M 1 _ = 0
    exact ContinuousMap.ext fun g ↦ by
      rw [contCoboundary_one_apply_eq]
      have hz := TauCeti.ContCohomology.d1_apply_eq_zero_iff.2
        (TauCeti.ContCohomology.mem_Z1_iff.1 z.2).2
      simpa [contCochain1Equiv] using congrFun hz (g 0, g 1)⟩
  left_inv z := Subtype.ext <| ContinuousMap.ext fun _ ↦
    congrArg (show ContCochain G M 1 from z.1) (funext fun i : Fin 1 ↦ by fin_cases i; rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private def ker2EquivZ2 :
    LinearMap.ker (((contCochainComplex ℤ G M).sc' 1 2 3).g).hom ≃+
      TauCeti.ContCohomology.Z2 G M where
  toFun z := let f : ContCochain G M 2 := z.1; ⟨fun p ↦ f ![p.1, p.2],
    TauCeti.ContCohomology.mem_Z2_iff.2 ⟨(contCochain2Equiv G M f).continuous,
      TauCeti.ContCohomology.d2_apply_eq_zero_iff.1 <| funext fun q ↦ by
        have hmem : contCoboundary ℤ G M 2 f = 0 := by
          have h : ((contCochainComplex ℤ G M).d 2 3).hom f = 0 := z.2
          rwa [contCochainComplex_d_hom] at h
        have hz := congrArg (fun c : ContCochain G M 3 ↦ c ![q.1, q.2.1, q.2.2]) hmem
        rwa [contCoboundary_two_apply_eq] at hz⟩⟩
  invFun z := ⟨(contCochain2Equiv G M).symm ⟨z.1, (TauCeti.ContCohomology.mem_Z2_iff.1 z.2).1⟩, by
    change ((contCochainComplex ℤ G M).d 2 3).hom _ = 0
    rw [contCochainComplex_d_hom]; change contCoboundary ℤ G M 2 _ = 0
    exact ContinuousMap.ext fun g ↦ by
      rw [contCoboundary_two_apply_eq]
      have hz := TauCeti.ContCohomology.d2_apply_eq_zero_iff.2
        (TauCeti.ContCohomology.mem_Z2_iff.1 z.2).2
      simpa [contCochain2Equiv] using congrFun hz (g 0, g 1, g 2)⟩
  left_inv z := Subtype.ext <| ContinuousMap.ext fun _ ↦
    congrArg (show ContCochain G M 2 from z.1) (funext fun i : Fin 2 ↦ by fin_cases i <;> rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private theorem map_ker1EquivZ1_range :
    AddSubgroup.map (ker1EquivZ1 G M).toAddMonoidHom
        (LinearMap.range ((contCochainComplex ℤ G M).sc' 0 1 2).moduleCatToCycles).toAddSubgroup =
      (TauCeti.ContCohomology.B1 G M).addSubgroupOf (TauCeti.ContCohomology.Z1 G M) := by
  ext z
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
    AddSubgroup.mem_addSubgroupOf, TauCeti.ContCohomology.mem_B1_iff,
    groupCohomology.IsCoboundary₁]
  constructor
  · rintro ⟨w, ⟨c, rfl⟩, rfl⟩; let c0 : ContCochain G M 0 := c
    refine ⟨c0 Fin.elim0, fun g ↦ ?_⟩
    have h := congrArg (fun φ : ContCochain G M 0 →ₗ[ℤ] ContCochain G M 1 ↦ φ c0 ![g])
      (contCochainComplex_d_hom ℤ G M 0)
    exact (h.trans (by
      rw [contCoboundary_zero_apply_eq, TauCeti.ContCohomology.d0_apply]; rfl)).symm
  · rintro ⟨m, hm⟩
    refine ⟨((contCochainComplex ℤ G M).sc' 0 1 2).moduleCatToCycles
      (ContinuousMap.const (Fin 0 → G) m), ⟨_, rfl⟩, Subtype.ext <| funext fun g ↦ ?_⟩
    have h := congrArg (fun φ : ContCochain G M 0 →ₗ[ℤ] ContCochain G M 1 ↦
        φ (ContinuousMap.const (Fin 0 → G) m) ![g]) (contCochainComplex_d_hom ℤ G M 0)
    exact (h.trans (by
      rw [contCoboundary_zero_apply_eq, TauCeti.ContCohomology.d0_apply,
        ContinuousMap.const_apply]; rfl)).trans (hm g)

private theorem map_ker2EquivZ2_range :
    AddSubgroup.map (ker2EquivZ2 G M).toAddMonoidHom
        (LinearMap.range ((contCochainComplex ℤ G M).sc' 1 2 3).moduleCatToCycles).toAddSubgroup =
      (TauCeti.ContCohomology.B2 G M).addSubgroupOf (TauCeti.ContCohomology.Z2 G M) := by
  ext z
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
    AddSubgroup.mem_addSubgroupOf, TauCeti.ContCohomology.mem_B2_iff]
  constructor
  · rintro ⟨w, ⟨c, rfl⟩, rfl⟩; let c1 : ContCochain G M 1 := c
    refine ⟨fun x ↦ c1 ![x], (contCochain1Equiv G M c1).continuous, funext fun p ↦ ?_⟩
    have h := congrArg (fun φ : ContCochain G M 1 →ₗ[ℤ] ContCochain G M 2 ↦ φ c1 ![p.1, p.2])
      (contCochainComplex_d_hom ℤ G M 1)
    exact (h.trans (contCoboundary_one_apply_eq G M c1 ![p.1, p.2])).symm
  · rintro ⟨c, hc_cont, hc⟩
    refine ⟨((contCochainComplex ℤ G M).sc' 1 2 3).moduleCatToCycles
      ((contCochain1Equiv G M).symm ⟨c, hc_cont⟩), ⟨_, rfl⟩, Subtype.ext <| funext fun p ↦ ?_⟩
    have h := congrArg (fun φ : ContCochain G M 1 →ₗ[ℤ] ContCochain G M 2 ↦
        φ ((contCochain1Equiv G M).symm ⟨c, hc_cont⟩) ![p.1, p.2])
      (contCochainComplex_d_hom ℤ G M 1)
    exact (h.trans (by rw [contCoboundary_one_apply_eq]; rfl)).trans (congrFun hc p)

private theorem range_sc'0_toCycles_eq_bot :
    LinearMap.range ((contCochainComplex ℤ G M).sc' 0 0 1).moduleCatToCycles = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro _ ⟨x, rfl⟩; apply Subtype.ext
  change ((contCochainComplex ℤ G M).d 0 0).hom x = 0
  rw [(contCochainComplex ℤ G M).shape 0 0 (by simp)]; rfl

/-- Canonical degree-`0` comparison isomorphism
`H⁰_cont(G, M) ≃+ TauCeti.ContCohomology.H0 G M`. -/
def contCohomologyZeroEquiv : contCohomology ℤ G M 0 ≃+ TauCeti.ContCohomology.H0 G M :=
  ((homologyIsoSc'ModuleCat (contCochainComplex ℤ G M) 0 0 1
      upNat_prev_zero (upNat_next 0)).toLinearEquiv.toAddEquiv.trans
    ((Submodule.quotEquivOfEq _ _ (range_sc'0_toCycles_eq_bot G M)).trans
      (Submodule.quotEquivOfEqBot _ rfl)).toAddEquiv).trans (ker0EquivH0 G M)

/-- Canonical degree-`1` comparison isomorphism
`H¹_cont(G, M) ≃+ TauCeti.ContCohomology.H1 G M`. -/
def contCohomologyOneEquiv : contCohomology ℤ G M 1 ≃+ TauCeti.ContCohomology.H1 G M :=
  (homologyIsoSc'ModuleCat (contCochainComplex ℤ G M) 0 1 2
      (upNat_prev_succ 0) (upNat_next 1)).toLinearEquiv.toAddEquiv.trans
    (quotientSubmoduleEquiv _ _ (ker1EquivZ1 G M) (map_ker1EquivZ1_range G M))

/-- Canonical degree-`2` comparison isomorphism
`H²_cont(G, M) ≃+ TauCeti.ContCohomology.H2 G M`. -/
def contCohomologyTwoEquiv : contCohomology ℤ G M 2 ≃+ TauCeti.ContCohomology.H2 G M :=
  (homologyIsoSc'ModuleCat (contCochainComplex ℤ G M) 1 2 3
      (upNat_prev_succ 1) (upNat_next 2)).toLinearEquiv.toAddEquiv.trans
    (quotientSubmoduleEquiv _ _ (ker2EquivZ2 G M) (map_ker2EquivZ2_range G M))

end FixedGM

section Naturality

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type w} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction H N] [ContinuousSMul H N]

/-- Naturality of `contCohomologyZeroEquiv` with respect to any compatible pair. -/
theorem contCohomologyZeroEquiv_map (φ : H →ₜ* G) (f : M →ₗ[ℤ] N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (x : contCohomology ℤ G M 0) :
    (contCohomologyZeroEquiv H N (contCohomologyMap ℤ φ f hf hequiv 0 x) : N) =
      f (contCohomologyZeroEquiv G M x : M) := by
  let isoG := homologyIsoSc'ModuleCat (contCochainComplex ℤ G M) 0 0 1
    upNat_prev_zero (upNat_next 0)
  obtain ⟨y, rfl⟩ := isoG.toLinearEquiv.symm.surjective x
  induction y using Submodule.Quotient.induction_on with
  | H z =>
    have hmap := homologyIsoSc'ModuleCat_hom_homologyMap_mk
      (contCochainComplexMap ℤ φ f hf hequiv) 0 0 1 upNat_prev_zero (upNat_next 0) z
    change (ker0EquivH0 H N (((Submodule.quotEquivOfEq _ _ (range_sc'0_toCycles_eq_bot H N)).trans
          (Submodule.quotEquivOfEqBot _ rfl))
          ((homologyIsoSc'ModuleCat (contCochainComplex ℤ H N) 0 0 1
              upNat_prev_zero (upNat_next 0)).hom
            (HomologicalComplex.homologyMap (contCochainComplexMap ℤ φ f hf hequiv) 0
              (isoG.inv (Submodule.Quotient.mk z))))) : N) =
      f (ker0EquivH0 G M (((Submodule.quotEquivOfEq _ _ (range_sc'0_toCycles_eq_bot G M)).trans
          (Submodule.quotEquivOfEqBot _ rfl)) (isoG.hom (isoG.inv (Submodule.Quotient.mk z)))) : M)
    rw [hmap, Iso.inv_hom_id_apply]
    let z0 : ContCochain G M 0 := z.1
    change f (z0 (fun i ↦ φ (Fin.elim0 i))) = f (z0 Fin.elim0)
    congr 2; exact Subsingleton.elim _ _

/-- Naturality of `contCohomologyOneEquiv` with respect to any compatible pair. -/
theorem contCohomologyOneEquiv_map (φ : H →ₜ* G) (f : M →ₗ[ℤ] N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (x : contCohomology ℤ G M 1) :
    contCohomologyOneEquiv H N (contCohomologyMap ℤ φ f hf hequiv 1 x) =
      TauCeti.ContCohomology.explicitMap1 G M H N φ f.toAddMonoidHom hf hequiv
        (contCohomologyOneEquiv G M x) := by
  let isoG := homologyIsoSc'ModuleCat (contCochainComplex ℤ G M) 0 1 2
    (upNat_prev_succ 0) (upNat_next 1)
  obtain ⟨y, rfl⟩ := isoG.toLinearEquiv.symm.surjective x
  induction y using Submodule.Quotient.induction_on with
  | H z =>
    have hmap := homologyIsoSc'ModuleCat_hom_homologyMap_mk
      (contCochainComplexMap ℤ φ f hf hequiv) 0 1 2 (upNat_prev_succ 0) (upNat_next 1) z
    change quotientSubmoduleEquiv _ _ (ker1EquivZ1 H N) (map_ker1EquivZ1_range H N)
        ((homologyIsoSc'ModuleCat (contCochainComplex ℤ H N) 0 1 2
            (upNat_prev_succ 0) (upNat_next 1)).hom
          (HomologicalComplex.homologyMap (contCochainComplexMap ℤ φ f hf hequiv) 1
            (isoG.inv (Submodule.Quotient.mk z)))) =
      TauCeti.ContCohomology.explicitMap1 G M H N φ f.toAddMonoidHom hf hequiv
        (quotientSubmoduleEquiv _ _ (ker1EquivZ1 G M) (map_ker1EquivZ1_range G M)
          (isoG.hom (isoG.inv (Submodule.Quotient.mk z))))
    rw [hmap, Iso.inv_hom_id_apply, quotientSubmoduleEquiv_mk, quotientSubmoduleEquiv_mk]
    refine Eq.trans ?_ (TauCeti.ContCohomology.explicitMap1_mk G M H N φ f.toAddMonoidHom
      hf hequiv (ker1EquivZ1 G M z)).symm
    refine congrArg (fun w : TauCeti.ContCohomology.Z1 H N ↦ (w : TauCeti.ContCohomology.H1 H N))
      (Subtype.ext <| funext fun h ↦ ?_)
    let z1 : ContCochain G M 1 := z.1
    refine Eq.trans ?_ (TauCeti.ContCohomology.cocyclesMap1_apply G M H N φ f.toAddMonoidHom
      hf hequiv (ker1EquivZ1 G M z) h).symm
    change f (z1 (fun i ↦ φ (![h] i))) = f (z1 ![φ h])
    congr 2; ext i; fin_cases i; rfl

/-- Naturality of `contCohomologyTwoEquiv` with respect to any compatible pair. -/
theorem contCohomologyTwoEquiv_map (φ : H →ₜ* G) (f : M →ₗ[ℤ] N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (x : contCohomology ℤ G M 2) :
    contCohomologyTwoEquiv H N (contCohomologyMap ℤ φ f hf hequiv 2 x) =
      TauCeti.ContCohomology.explicitMap2 G M H N φ f.toAddMonoidHom hf hequiv
        (contCohomologyTwoEquiv G M x) := by
  let isoG := homologyIsoSc'ModuleCat (contCochainComplex ℤ G M) 1 2 3
    (upNat_prev_succ 1) (upNat_next 2)
  obtain ⟨y, rfl⟩ := isoG.toLinearEquiv.symm.surjective x
  induction y using Submodule.Quotient.induction_on with
  | H z =>
    have hmap := homologyIsoSc'ModuleCat_hom_homologyMap_mk
      (contCochainComplexMap ℤ φ f hf hequiv) 1 2 3 (upNat_prev_succ 1) (upNat_next 2) z
    change quotientSubmoduleEquiv _ _ (ker2EquivZ2 H N) (map_ker2EquivZ2_range H N)
        ((homologyIsoSc'ModuleCat (contCochainComplex ℤ H N) 1 2 3
            (upNat_prev_succ 1) (upNat_next 2)).hom
          (HomologicalComplex.homologyMap (contCochainComplexMap ℤ φ f hf hequiv) 2
            (isoG.inv (Submodule.Quotient.mk z)))) =
      TauCeti.ContCohomology.explicitMap2 G M H N φ f.toAddMonoidHom hf hequiv
        (quotientSubmoduleEquiv _ _ (ker2EquivZ2 G M) (map_ker2EquivZ2_range G M)
          (isoG.hom (isoG.inv (Submodule.Quotient.mk z))))
    rw [hmap, Iso.inv_hom_id_apply, quotientSubmoduleEquiv_mk, quotientSubmoduleEquiv_mk]
    refine Eq.trans ?_ (TauCeti.ContCohomology.explicitMap2_mk G M H N φ f.toAddMonoidHom
      hf hequiv (ker2EquivZ2 G M z)).symm
    refine congrArg (fun w : TauCeti.ContCohomology.Z2 H N ↦ (w : TauCeti.ContCohomology.H2 H N))
      (Subtype.ext <| funext fun p ↦ ?_)
    rcases p with ⟨h, k⟩
    let z2 : ContCochain G M 2 := z.1
    refine Eq.trans ?_ (TauCeti.ContCohomology.cocyclesMap2_apply G M H N φ f.toAddMonoidHom
      hf hequiv (ker2EquivZ2 G M z) h k).symm
    change f (z2 (fun i ↦ φ (![h, k] i))) = f (z2 ![φ h, φ k])
    congr 2; ext i; fin_cases i <;> rfl

end Naturality

/-- Naturality of `contCohomologyOneEquiv` for `f : M →+[G] N`. -/
theorem contCohomologyOneEquiv_coeffMap
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {N : Type w} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) (hf : Continuous f) (x : contCohomology ℤ G M 1) :
    contCohomologyOneEquiv G N
        (contCohomologyCoeffMap ℤ G f.toAddMonoidHom.toIntLinearMap hf (map_smul f) 1 x) =
      TauCeti.ContCohomology.explicitCoeff1 G M f hf (contCohomologyOneEquiv G M x) := by
  rw [TauCeti.ContCohomology.explicitCoeff1_eq_explicitMap1]
  exact contCohomologyOneEquiv_map (ContinuousMonoidHom.id G)
    f.toAddMonoidHom.toIntLinearMap hf (map_smul f) x

/-- Naturality of `contCohomologyTwoEquiv` for `f : M →+[G] N`. -/
theorem contCohomologyTwoEquiv_coeffMap
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {N : Type w} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) (hf : Continuous f) (x : contCohomology ℤ G M 2) :
    contCohomologyTwoEquiv G N
        (contCohomologyCoeffMap ℤ G f.toAddMonoidHom.toIntLinearMap hf (map_smul f) 2 x) =
      TauCeti.ContCohomology.explicitCoeff2 G M f hf (contCohomologyTwoEquiv G M x) := by
  rw [TauCeti.ContCohomology.explicitCoeff2_eq_explicitMap2]
  exact contCohomologyTwoEquiv_map (ContinuousMonoidHom.id G)
    f.toAddMonoidHom.toIntLinearMap hf (map_smul f) x

/-- Degree-`1` comparison isomorphism against `continuousCohomology 1` for discrete `M`. -/
def contCohomologyOneEquivContinuousCohomology
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] :
    contCohomology ℤ G M 1 ≃+ continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G M) :=
  (contCohomologyOneEquiv G M).trans
    (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G M)

/-- Degree-`2` comparison isomorphism against `continuousCohomology 2` for discrete `M`. -/
def contCohomologyTwoEquivContinuousCohomology
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] :
    contCohomology ℤ G M 2 ≃+ continuousCohomology 2 (TauCeti.ofDiscreteModule ℤ G M) :=
  (contCohomologyTwoEquiv G M).trans
    (TauCeti.ContCohomology.explicitH2AddEquivContinuousCohomology G M)

end LowDegreeComparison

end PaperLib.NumberTheory.JannsenCohomology
