module

public import PaperLib.NumberTheory.UnitaryShimura.FactorizableBesselSquare.NormalizedPeriodCore

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Partial-to-Completed Euler Products, Ichino-Ikeda S-Invariance, and Normalization Sharpness

Building on `NormalizedPeriodCore`, this module establishes the global Euler-product factorization
and $S$-invariance theory of Ichino and Ikeda (*Geom. Funct. Anal.* 19, 2010, Section 1, Conjecture
1.3 and Remark 1.4) and N. Harris (*Int. Math. Res. Not.* 2014, Section 2.5 and Conjecture 1.3).

When local Euler factors at finitely many ramified or archimedean places $S$ are omitted from the
partial $L$-product $L^S = \prod'_{v \notin S} \mathcal{L}_v^\sharp$, multiplying $L^S$ by the
finite product of raw local periods $\prod_{v \in S} I_v(x_v)$ defines the Ichino-Ikeda $S$-hybrid
global period $\mathcal{P}^S(x)$. We prove:
1. Stepwise transition and multipliability equivalence for $L^S$ under enlarging $S \subseteq S'$.
2. Complete independence of $\mathcal{P}^S(x)$ from the choice of finite superset $S \supseteq S_0$
   once $S_0$ contains all non-spherical and ramified places (`partialL_mul_ramified_eq_of_subset`,
   `hybridGlobalPeriod_independent_of_superset`).
3. Exact global factorization
   $\mathcal{P}^S(x) = \Lambda^\sharp \cdot \prod'_v \alpha_v^\sharp(x_v)$
   whenever $\Lambda^\sharp = \prod'_v \mathcal{L}_v^\sharp$ converges with nonzero local factors
   (`partialL_mul_ramified_eq_completed`), together with global central nonnegativity inheritance.
4. Weierstrass absolute-summability criteria for partial and completed Euler products, explicit
   dyadic and triadic witnesses over $\mathbb{N}$, and the harmonic telescoping sharpness
   counterexample (`not_multipliable_rawPeriod_without_normalization`) proving that normalizing by
   $\mathcal{L}_v^\sharp$ is indispensable for unconditional global convergence.

## Main declarations

* `PlacePeriodFamily.partialL`, `PlacePeriodFamily.completedL`,
  `PlacePeriodFamily.hybridGlobalPeriod`: partial and completed Euler products and the $S$-hybrid
  global period functional $L^S \cdot \prod_{v \in S} I_v(x_v)$.
* `PlacePeriodFamily.partialL_mul_ramified_eq_of_subset`,
  `PlacePeriodFamily.hybridGlobalPeriod_independent_of_superset`,
  `PlacePeriodFamily.partialL_mul_ramified_eq_completed`: Ichino-Ikeda $S$-invariance and
  partial-to-completed central $L$-value factorization.
* `PlacePeriodFamily.hybridGlobalPeriod_re_nonneg_of_completedL`,
  `PlacePeriodFamily.hybridGlobalPeriod_re_pos_iff_of_completedL`: global central nonnegativity and
  strict positivity of $\mathcal{P}^S(x)$ when $\Lambda^\sharp > 0$.
* `PlacePeriodFamily.multipliable_eulerFactorRatio_of_summable_sub_one`,
  `hasProd_inv_one_sub_of_summable`, `completedL_dyadicPlaceFamily_ne_zero`,
  `completedL_triadicPlaceFamily_ne_zero`: analytic Euler convergence and concrete witnesses.
* `harmonicRawPlaceFamily`, `not_multipliable_rawPeriod_without_normalization`,
  `rawPeriod_diverges_while_normalized_converges`: sharpness counterexample demonstrating
  divergence of $\prod_n I_n(x_{n,0})$ alongside convergence of $\prod_n \alpha_n^\sharp(x_{n,0})$.
-/

@[expose] public section

namespace UnitaryShimura.FactorizableBesselSquare.NormalizedPeriod

open scoped PlacePeriodFamily

open Filter Finset
open scoped Topology

universe u v

namespace PlacePeriodFamily

/-! ### Partial L-values, Ichino-Ikeda S-invariance, and completed Euler factorization -/

section PartialAndCompletedL

variable {Place : Type u} {E : Place → Type v}

/-- The partial unramified Euler product $L^S = \prod'_{v \notin S} \mathcal{L}_v^\sharp$ outside a
finite set of places `S : Finset Place`. -/
noncomputable def partialL (P : PlacePeriodFamily Place E) (S : Finset Place) : ℂ :=
  ∏' v : { v : Place // v ∉ S }, P.eulerFactorRatio v.1

/-- Definitional formula for `PlacePeriodFamily.partialL`. -/
theorem partialL_def (P : PlacePeriodFamily Place E) (S : Finset Place) :
    P.partialL S = ∏' v : { v : Place // v ∉ S }, P.eulerFactorRatio v.1 :=
  rfl

/-- Evaluation of `partialL` on an explicit `PlacePeriodFamily.mk` bundle. -/
@[simp]
theorem partialL_mk
    (rawPeriod : ∀ v : Place, E v → ℂ)
    (eulerFactorRatio : Place → ℂ) (sphericalVec : ∀ v : Place, E v) (S : Finset Place) :
    (PlacePeriodFamily.mk rawPeriod eulerFactorRatio sphericalVec).partialL S =
      ∏' v : { v : Place // v ∉ S }, eulerFactorRatio v.1 :=
  rfl

/-- The completed global Euler product
$\Lambda^\sharp = \prod'_{v : \mathrm{Place}} \mathcal{L}_v^\sharp$ across all places. -/
noncomputable def completedL (P : PlacePeriodFamily Place E) : ℂ :=
  ∏' v : Place, P.eulerFactorRatio v

/-- Definitional formula for `PlacePeriodFamily.completedL`. -/
theorem completedL_def (P : PlacePeriodFamily Place E) :
    P.completedL = ∏' v : Place, P.eulerFactorRatio v :=
  rfl

/-- Evaluation of `completedL` on an explicit `PlacePeriodFamily.mk` bundle. -/
@[simp]
theorem completedL_mk
    (rawPeriod : ∀ v : Place, E v → ℂ)
    (eulerFactorRatio : Place → ℂ) (sphericalVec : ∀ v : Place, E v) :
    (PlacePeriodFamily.mk rawPeriod eulerFactorRatio sphericalVec).completedL =
      ∏' v : Place, eulerFactorRatio v :=
  rfl

/-- The Ichino-Ikeda $S$-hybrid global period functional
$\mathcal{P}^S(x) = L^S \cdot \prod_{v \in S} I_v(x_v)$. -/
noncomputable def hybridGlobalPeriod
    (P : PlacePeriodFamily Place E) (S : Finset Place) (x : ∀ v : Place, E v) : ℂ :=
  P.partialL S * ∏ v ∈ S, P.rawPeriod v (x v)

/-- Definitional formula for `PlacePeriodFamily.hybridGlobalPeriod`. -/
theorem hybridGlobalPeriod_def
    (P : PlacePeriodFamily Place E) (S : Finset Place) (x : ∀ v : Place, E v) :
    P.hybridGlobalPeriod S x = P.partialL S * ∏ v ∈ S, P.rawPeriod v (x v) :=
  rfl

/-- At `∅`, `partialL ∅` equals `completedL`. -/
@[simp]
theorem partialL_empty (P : PlacePeriodFamily Place E) :
    P.partialL ∅ = P.completedL := by
  let e : { v : Place // v ∉ (∅ : Finset Place) } ≃ Place :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Finset.notMem_empty v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.tprod_eq P.eulerFactorRatio

/-- At `∅`, `hybridGlobalPeriod ∅ x` coincides with `completedL`. -/
@[simp]
theorem hybridGlobalPeriod_empty
    (P : PlacePeriodFamily Place E) (x : ∀ v : Place, E v) :
    P.hybridGlobalPeriod ∅ x = P.completedL := by
  rw [hybridGlobalPeriod_def, P.partialL_empty, Finset.prod_empty, mul_one]

/-- Enlarging `S ⊆ S'` from the right: `HasProd` outside `S'` implies `HasProd` outside `S` with
value `(∏ v ∈ S' \ S, P.eulerFactorRatio v) * val`. -/
theorem hasProd_partialL_of_superset [DecidableEq Place]
    (P : PlacePeriodFamily Place E) {S S' : Finset Place} {val : ℂ}
    (hsub : S ⊆ S')
    (hS' : HasProd (fun v : { v : Place // v ∉ S' } ↦ P.eulerFactorRatio v.1) val) :
    HasProd (fun v : { v : Place // v ∉ S } ↦ P.eulerFactorRatio v.1)
      ((∏ v ∈ S' \ S, P.eulerFactorRatio v) * val) := by
  let A : Set { v : Place // v ∉ S } := { v | v.1 ∈ S' }
  let T : Finset { v : Place // v ∉ S } := S'.subtype (fun v ↦ v ∉ S)
  have hAT : (T : Set { v : Place // v ∉ S }) = A := by
    ext v
    simp [T, A]
  have hfin : HasProd (fun w : A ↦ P.eulerFactorRatio w.1.1) (∏ v ∈ T, P.eulerFactorRatio v.1) := by
    rw [← hAT]
    exact T.hasProd (fun v : { v : Place // v ∉ S } ↦ P.eulerFactorRatio v.1)
  have hT_eq : ∏ v ∈ T, P.eulerFactorRatio v.1 = ∏ v ∈ S' \ S, P.eulerFactorRatio v := by
    symm
    refine Finset.prod_bij (fun v hv ↦ ⟨v, (Finset.mem_sdiff.mp hv).2⟩) ?_ ?_ ?_ ?_
    · intro v hv
      simp [T, (Finset.mem_sdiff.mp hv).1]
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro w hw
      have hwS' : w.1 ∈ S' := by simpa [T] using hw
      exact ⟨w.1, Finset.mem_sdiff.mpr ⟨hwS', w.2⟩, Subtype.ext rfl⟩
    · intro _ _
      rfl
  rw [hT_eq] at hfin
  let e : (Aᶜ : Set { v : Place // v ∉ S }) ≃ { v : Place // v ∉ S' } :=
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩
      invFun := fun v ↦ ⟨⟨v.1, fun hvS ↦ v.2 (hsub hvS)⟩, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcompl :
      HasProd (fun w : (Aᶜ : Set { v : Place // v ∉ S }) ↦ P.eulerFactorRatio w.1.1) val :=
    e.hasProd_iff.mpr hS'
  exact hfin.mul_compl hcompl

/-- Enlarging `S ⊆ S'` from the left: if the partial Euler product outside `S` has `HasProd`
equal to `val` and $\mathcal{L}_v^\sharp \neq 0$ on `S' \ S`, then the partial Euler product
outside `S'` has `HasProd` equal to `val * ∏ v ∈ S' \ S, (P.eulerFactorRatio v)⁻¹`. -/
theorem hasProd_partialL_superset_of_ne_zero [DecidableEq Place]
    (P : PlacePeriodFamily Place E) {S S' : Finset Place} {val : ℂ}
    (hsub : S ⊆ S')
    (hS : HasProd (fun v : { v : Place // v ∉ S } ↦ P.eulerFactorRatio v.1) val)
    (hne : ∀ v ∈ S' \ S, P.eulerFactorRatio v ≠ 0) :
    HasProd (fun v : { v : Place // v ∉ S' } ↦ P.eulerFactorRatio v.1)
      (val * ∏ v ∈ S' \ S, (P.eulerFactorRatio v)⁻¹) := by
  let T : Finset { v : Place // v ∉ S } := S'.subtype (fun v ↦ v ∉ S)
  let g : { v : Place // v ∉ S } → ℂ :=
    fun v ↦ if v.1 ∈ S' then (P.eulerFactorRatio v.1)⁻¹ else 1
  have hg_one : ∀ v : { v : Place // v ∉ S }, v ∉ T → g v = 1 := by
    intro v hv
    have hvS' : v.1 ∉ S' := by simpa [T] using hv
    simp [g, hvS']
  have hg_prod : HasProd g (∏ v ∈ T, g v) :=
    hasProd_prod_of_ne_finset_one hg_one
  have hT_eq : ∏ v ∈ T, g v = ∏ v ∈ S' \ S, (P.eulerFactorRatio v)⁻¹ := by
    symm
    refine Finset.prod_bij (fun v hv ↦ ⟨v, (Finset.mem_sdiff.mp hv).2⟩) ?_ ?_ ?_ ?_
    · intro v hv
      simp [T, (Finset.mem_sdiff.mp hv).1]
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro w hw
      have hwS' : w.1 ∈ S' := by simpa [T] using hw
      exact ⟨w.1, Finset.mem_sdiff.mpr ⟨hwS', w.2⟩, Subtype.ext rfl⟩
    · intro v hv
      simp [g, (Finset.mem_sdiff.mp hv).1]
  rw [hT_eq] at hg_prod
  have hmul : HasProd (fun v : { v : Place // v ∉ S } ↦ P.eulerFactorRatio v.1 * g v)
      (val * ∏ v ∈ S' \ S, (P.eulerFactorRatio v)⁻¹) :=
    hS.mul hg_prod
  let U : Set { v : Place // v ∉ S } := { v | v.1 ∉ S' }
  have hind :
      (fun v : { v : Place // v ∉ S } ↦ P.eulerFactorRatio v.1 * g v) =
        U.mulIndicator (fun v ↦ P.eulerFactorRatio v.1) := by
    ext v
    by_cases hv : v.1 ∈ S'
    · have hmem : v.1 ∈ S' \ S := Finset.mem_sdiff.mpr ⟨hv, v.2⟩
      simp [g, U, hv, Set.mulIndicator_of_notMem, mul_inv_cancel₀ (hne v.1 hmem)]
    · simp [g, U, hv, Set.mulIndicator_of_mem]
  rw [hind, ← hasProd_subtype_iff_mulIndicator] at hmul
  let e : { w : { v : Place // v ∉ S } // w ∈ U } ≃ { v : Place // v ∉ S' } :=
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩
      invFun := fun v ↦ ⟨⟨v.1, fun hvS ↦ v.2 (hsub hvS)⟩, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.hasProd_iff.mp hmul

/-- Equivalence of `Multipliable` for partial Euler products under enlarging `S ⊆ S'` when all
intermediate Euler factors on `S' \ S` are nonzero. -/
theorem multipliable_partialL_iff_of_subset [DecidableEq Place]
    (P : PlacePeriodFamily Place E) {S S' : Finset Place}
    (hsub : S ⊆ S') (hne : ∀ v ∈ S' \ S, P.eulerFactorRatio v ≠ 0) :
    Multipliable (fun v : { v : Place // v ∉ S } ↦ P.eulerFactorRatio v.1) ↔
      Multipliable (fun v : { v : Place // v ∉ S' } ↦ P.eulerFactorRatio v.1) :=
  ⟨fun hS ↦ (P.hasProd_partialL_superset_of_ne_zero hsub hS.hasProd hne).multipliable,
    fun hS' ↦ (P.hasProd_partialL_of_superset hsub hS'.hasProd).multipliable⟩

/-- Stepwise transition formula
$L^S = L^{S'} \cdot \prod_{v \in S' \setminus S} \mathcal{L}_v^\sharp$ for $S \subseteq S'$. -/
theorem partialL_eq_partialL_superset_mul_prod [DecidableEq Place]
    (P : PlacePeriodFamily Place E) {S S' : Finset Place}
    (hsub : S ⊆ S')
    (hmul : Multipliable (fun v : { v : Place // v ∉ S } ↦ P.eulerFactorRatio v.1))
    (hne : ∀ v ∈ S' \ S, P.eulerFactorRatio v ≠ 0) :
    P.partialL S = P.partialL S' * ∏ v ∈ S' \ S, P.eulerFactorRatio v := by
  have heq : P.partialL S' = P.partialL S * ∏ v ∈ S' \ S, (P.eulerFactorRatio v)⁻¹ :=
    (P.hasProd_partialL_superset_of_ne_zero hsub hmul.hasProd hne).tprod_eq
  rw [heq, mul_assoc, ← Finset.prod_mul_distrib]
  have hprod_one : ∏ v ∈ S' \ S, (P.eulerFactorRatio v)⁻¹ * P.eulerFactorRatio v = 1 :=
    Finset.prod_eq_one fun v hv ↦ inv_mul_cancel₀ (hne v hv)
  rw [hprod_one, mul_one]

/-- Splitting $\Lambda^\sharp = (\prod_{v \in S} \mathcal{L}_v^\sharp) \cdot L^S$ across any
finite set `S` on which local Euler factors are nonzero. -/
theorem completedL_eq_prod_mul_partialL
    (P : PlacePeriodFamily Place E) (S : Finset Place)
    (hmul : Multipliable P.eulerFactorRatio) (hne : ∀ v ∈ S, P.eulerFactorRatio v ≠ 0) :
    P.completedL = (∏ v ∈ S, P.eulerFactorRatio v) * P.partialL S := by
  classical
  let e : { v : Place // v ∉ (∅ : Finset Place) } ≃ Place :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Finset.notMem_empty v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmul0 :
      Multipliable (fun v : { v : Place // v ∉ (∅ : Finset Place) } ↦ P.eulerFactorRatio v.1) :=
    e.multipliable_iff.mpr hmul
  have hstep := P.partialL_eq_partialL_superset_mul_prod (Finset.empty_subset S) hmul0
    (fun v hv ↦ hne v (Finset.mem_sdiff.mp hv).1)
  rw [P.partialL_empty, Finset.sdiff_empty, mul_comm] at hstep
  exact hstep

/-- **Ichino-Ikeda S-Invariance Proposition** (Ichino-Ikeda 2010, Remark 1.4): if $S \subseteq S'$,
the partial $L$-product outside $S$ converges, and every $v \in S' \setminus S$ satisfies
$x_v = x_{v,0}$ and $I_v(x_{v,0}) = \mathcal{L}_v^\sharp \neq 0$, then
$L^S \prod_{v \in S} I_v(x_v) = L^{S'} \prod_{v \in S'} I_v(x_v)$. -/
theorem partialL_mul_ramified_eq_of_subset [DecidableEq Place]
    (P : PlacePeriodFamily Place E) {S S' : Finset Place} (x : ∀ v : Place, E v)
    (hsub : S ⊆ S')
    (hmul : Multipliable (fun v : { v : Place // v ∉ S } ↦ P.eulerFactorRatio v.1))
    (hsph : ∀ v ∈ S' \ S, x v = P.sphericalVec v)
    (hunr : ∀ v ∈ S' \ S, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∈ S' \ S, P.eulerFactorRatio v ≠ 0) :
    P.partialL S * ∏ v ∈ S, P.rawPeriod v (x v) =
      P.partialL S' * ∏ v ∈ S', P.rawPeriod v (x v) := by
  rw [P.partialL_eq_partialL_superset_mul_prod hsub hmul hne]
  have hunion : S' = S' \ S ∪ S := (Finset.sdiff_union_of_subset hsub).symm
  have hsdiff_eq :
      ∏ v ∈ S' \ S, P.rawPeriod v (x v) = ∏ v ∈ S' \ S, P.eulerFactorRatio v := by
    refine Finset.prod_congr rfl ?_
    intro v hv
    rw [hsph v hv, hunr v hv]
  have hraw_split :
      ∏ v ∈ S', P.rawPeriod v (x v) =
        (∏ v ∈ S' \ S, P.eulerFactorRatio v) * ∏ v ∈ S, P.rawPeriod v (x v) := by
    calc
      ∏ v ∈ S', P.rawPeriod v (x v) =
          ∏ v ∈ S' \ S ∪ S, P.rawPeriod v (x v) := by
            rw [← hunion]
      _ = (∏ v ∈ S' \ S, P.rawPeriod v (x v)) * ∏ v ∈ S, P.rawPeriod v (x v) :=
          Finset.prod_union Finset.sdiff_disjoint
      _ = (∏ v ∈ S' \ S, P.eulerFactorRatio v) * ∏ v ∈ S, P.rawPeriod v (x v) := by
            rw [hsdiff_eq]
  rw [hraw_split]
  ring

/-- `hybridGlobalPeriod` formulation of Ichino-Ikeda $S$-invariance for $S \subseteq S'$. -/
theorem hybridGlobalPeriod_eq_of_subset [DecidableEq Place]
    (P : PlacePeriodFamily Place E) {S S' : Finset Place} (x : ∀ v : Place, E v)
    (hsub : S ⊆ S')
    (hmul : Multipliable (fun v : { v : Place // v ∉ S } ↦ P.eulerFactorRatio v.1))
    (hsph : ∀ v ∈ S' \ S, x v = P.sphericalVec v)
    (hunr : ∀ v ∈ S' \ S, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∈ S' \ S, P.eulerFactorRatio v ≠ 0) :
    P.hybridGlobalPeriod S x = P.hybridGlobalPeriod S' x :=
  P.partialL_mul_ramified_eq_of_subset x hsub hmul hsph hunr hne

/-- **Complete Superset Independence of the Hybrid Global Period**: once `S₀` contains
`nonSphericalFinset x` and all ramified places, `P.hybridGlobalPeriod S₁ x.val =
P.hybridGlobalPeriod S₂ x.val` holds for any two finite supersets `S₁, S₂ ⊇ S₀`. -/
theorem hybridGlobalPeriod_independent_of_superset
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ S₁ S₂ : Finset Place}
    (hns : P.nonSphericalFinset x ⊆ S₀) (hS₁ : S₀ ⊆ S₁) (hS₂ : S₀ ⊆ S₂)
    (hmul : Multipliable (fun v : { v : Place // v ∉ S₀ } ↦ P.eulerFactorRatio v.1))
    (hunr : ∀ v ∉ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∉ S₀, P.eulerFactorRatio v ≠ 0) :
    P.hybridGlobalPeriod S₁ x.val = P.hybridGlobalPeriod S₂ x.val := by
  classical
  have hsph₀ : ∀ v ∉ S₀, x.val v = P.sphericalVec v := fun v hvS₀ ↦
    P.eq_sphericalVec_of_notMem_nonSphericalFinset (fun hmem ↦ hvS₀ (hns hmem))
  have h₁ : P.hybridGlobalPeriod S₀ x.val = P.hybridGlobalPeriod S₁ x.val :=
    P.hybridGlobalPeriod_eq_of_subset x.val hS₁ hmul
      (fun v hv ↦ hsph₀ v (Finset.mem_sdiff.mp hv).2)
      (fun v hv ↦ hunr v (Finset.mem_sdiff.mp hv).2)
      (fun v hv ↦ hne v (Finset.mem_sdiff.mp hv).2)
  have h₂ : P.hybridGlobalPeriod S₀ x.val = P.hybridGlobalPeriod S₂ x.val :=
    P.hybridGlobalPeriod_eq_of_subset x.val hS₂ hmul
      (fun v hv ↦ hsph₀ v (Finset.mem_sdiff.mp hv).2)
      (fun v hv ↦ hunr v (Finset.mem_sdiff.mp hv).2)
      (fun v hv ↦ hne v (Finset.mem_sdiff.mp hv).2)
  exact h₁.symm.trans h₂

/-- **Partial-to-Completed Global Period Factorization**: when `P.eulerFactorRatio` is multipliable
with everywhere-nonzero local factors and `S ⊇ nonSphericalFinset x` contains all ramified places,
$L^S \cdot \prod_{v \in S} I_v(x_v) = \Lambda^\sharp \cdot \prod'_v \alpha_v^\sharp(x_v)$. -/
theorem partialL_mul_ramified_eq_completed
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S)
    (hmul : Multipliable P.eulerFactorRatio)
    (hne : ∀ v : Place, P.eulerFactorRatio v ≠ 0)
    (hunr : ∀ v ∉ S, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v) :
    P.partialL S * ∏ v ∈ S, P.rawPeriod v (x.val v) =
      P.completedL * P.globalNormalizedPeriod x.val := by
  rw [P.completedL_eq_prod_mul_partialL S hmul (fun v _ ↦ hne v)]
  rw [P.globalNormalizedPeriod_eq_prod_of_unramified_outside hsub hunr (fun v _ ↦ hne v)]
  have hcombine :
      (∏ v ∈ S, P.eulerFactorRatio v) * ∏ v ∈ S, P.alphaSharp v (x.val v) =
        ∏ v ∈ S, P.rawPeriod v (x.val v) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ ↦ P.eulerFactorRatio_mul_alphaSharp (hne v) (x.val v)
  calc
    P.partialL S * ∏ v ∈ S, P.rawPeriod v (x.val v) =
        P.partialL S * ((∏ v ∈ S, P.eulerFactorRatio v) * ∏ v ∈ S, P.alphaSharp v (x.val v)) := by
          rw [hcombine]
    _ = ((∏ v ∈ S, P.eulerFactorRatio v) * P.partialL S) * ∏ v ∈ S, P.alphaSharp v (x.val v) := by
          ring

/-- `hybridGlobalPeriod` phrasing of `partialL_mul_ramified_eq_completed`. -/
theorem hybridGlobalPeriod_eq_completedL_mul_globalNormalizedPeriod
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S)
    (hmul : Multipliable P.eulerFactorRatio)
    (hne : ∀ v : Place, P.eulerFactorRatio v ≠ 0)
    (hunr : ∀ v ∉ S, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v) :
    P.hybridGlobalPeriod S x.val = P.completedL * P.globalNormalizedPeriod x.val :=
  P.partialL_mul_ramified_eq_completed hsub hmul hne hunr

/-- Global real-valuedness of `hybridGlobalPeriod S x.val` when `completedL` is real and local
factors on `S` are real. -/
theorem hybridGlobalPeriod_im_eq_zero_of_completedL
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S)
    (hmul : Multipliable P.eulerFactorRatio)
    (hne : ∀ v : Place, P.eulerFactorRatio v ≠ 0)
    (hunr : ∀ v ∉ S, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hcomp_im : P.completedL.im = 0)
    (hraw_im : ∀ v ∈ S, (P.rawPeriod v (x.val v)).im = 0)
    (heuler_im : ∀ v ∈ S, (P.eulerFactorRatio v).im = 0) :
    (P.hybridGlobalPeriod S x.val).im = 0 := by
  rw [P.hybridGlobalPeriod_eq_completedL_mul_globalNormalizedPeriod hsub hmul hne hunr]
  have hgnp_im : (P.globalNormalizedPeriod x.val).im = 0 :=
    P.globalNormalizedPeriod_im_eq_zero hsub hunr (fun v _ ↦ hne v) hraw_im heuler_im
  rw [Complex.mul_im, hcomp_im, hgnp_im, mul_zero, zero_mul, add_zero]

/-- **Global Central Nonnegativity of Hybrid Periods**: if $\Lambda^\sharp$ is real nonnegative
and local periods on `S` satisfy nonnegativity with strictly positive $\mathcal{L}_v^\sharp$, then
$\mathrm{Re}(\mathcal{P}^S(x)) \ge 0$. -/
theorem hybridGlobalPeriod_re_nonneg_of_completedL
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S)
    (hmul : Multipliable P.eulerFactorRatio)
    (hne : ∀ v : Place, P.eulerFactorRatio v ≠ 0)
    (hunr : ∀ v ∉ S, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hcomp_im : P.completedL.im = 0)
    (hcomp_nonneg : 0 ≤ P.completedL.re)
    (hraw_im : ∀ v ∈ S, (P.rawPeriod v (x.val v)).im = 0)
    (hraw_nonneg : ∀ v ∈ S, 0 ≤ (P.rawPeriod v (x.val v)).re)
    (heuler_im : ∀ v ∈ S, (P.eulerFactorRatio v).im = 0)
    (heuler_pos : ∀ v ∈ S, 0 < (P.eulerFactorRatio v).re) :
    0 ≤ (P.hybridGlobalPeriod S x.val).re := by
  rw [P.hybridGlobalPeriod_eq_completedL_mul_globalNormalizedPeriod hsub hmul hne hunr]
  have hgnp_im : (P.globalNormalizedPeriod x.val).im = 0 :=
    P.globalNormalizedPeriod_im_eq_zero hsub hunr (fun v _ ↦ hne v) hraw_im heuler_im
  have hgnp_nonneg : 0 ≤ (P.globalNormalizedPeriod x.val).re :=
    P.globalNormalizedPeriod_re_nonneg hsub hunr (fun v _ ↦ hne v)
      hraw_im hraw_nonneg heuler_im heuler_pos
  rw [Complex.mul_re, hcomp_im, hgnp_im, mul_zero, sub_zero]
  exact mul_nonneg hcomp_nonneg hgnp_nonneg

/-- **Strict Positivity Criterion for Hybrid Global Periods**: when $\Lambda^\sharp$ is real
strictly positive, $\mathrm{Re}(\mathcal{P}^S(x)) > 0$ iff $I_v(x_v) \neq 0$ for every $v \in S$. -/
theorem hybridGlobalPeriod_re_pos_iff_of_completedL
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S)
    (hmul : Multipliable P.eulerFactorRatio)
    (hne : ∀ v : Place, P.eulerFactorRatio v ≠ 0)
    (hunr : ∀ v ∉ S, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hcomp_im : P.completedL.im = 0)
    (hcomp_pos : 0 < P.completedL.re)
    (hraw_im : ∀ v ∈ S, (P.rawPeriod v (x.val v)).im = 0)
    (hraw_nonneg : ∀ v ∈ S, 0 ≤ (P.rawPeriod v (x.val v)).re)
    (heuler_im : ∀ v ∈ S, (P.eulerFactorRatio v).im = 0)
    (heuler_pos : ∀ v ∈ S, 0 < (P.eulerFactorRatio v).re) :
    0 < (P.hybridGlobalPeriod S x.val).re ↔
      ∀ v ∈ S, P.rawPeriod v (x.val v) ≠ 0 := by
  rw [P.hybridGlobalPeriod_eq_completedL_mul_globalNormalizedPeriod hsub hmul hne hunr]
  have hgnp_im : (P.globalNormalizedPeriod x.val).im = 0 :=
    P.globalNormalizedPeriod_im_eq_zero hsub hunr (fun v _ ↦ hne v) hraw_im heuler_im
  rw [Complex.mul_re, hcomp_im, hgnp_im, mul_zero, sub_zero, mul_pos_iff_of_pos_left hcomp_pos]
  exact P.globalNormalizedPeriod_re_pos_iff hsub hunr (fun v _ ↦ hne v)
    hraw_im hraw_nonneg heuler_im heuler_pos

/-! ### Analytic absolute-convergence criteria for partial and completed Euler products -/

/-- Absolute summability $\sum_v \|\mathcal{L}_v^\sharp - 1\| < \infty$ implies unconditional
multipliability of `P.eulerFactorRatio`. -/
theorem multipliable_eulerFactorRatio_of_summable_sub_one
    (P : PlacePeriodFamily Place E)
    (hsum : Summable (fun v : Place ↦ ‖P.eulerFactorRatio v - 1‖)) :
    Multipliable P.eulerFactorRatio := by
  have hadd : Multipliable (fun v : Place ↦ 1 + (P.eulerFactorRatio v - 1)) :=
    multipliable_one_add_of_summable hsum
  simpa only [add_sub_cancel] using hadd

/-- Nonvanishing of `completedL` under $\sum_v \|\mathcal{L}_v^\sharp - 1\| < \infty$ and
pointwise nonvanishing $\mathcal{L}_v^\sharp \neq 0$. -/
theorem completedL_ne_zero_of_summable_sub_one
    (P : PlacePeriodFamily Place E)
    (hne : ∀ v : Place, P.eulerFactorRatio v ≠ 0)
    (hsum : Summable (fun v : Place ↦ ‖P.eulerFactorRatio v - 1‖)) :
    P.completedL ≠ 0 := by
  have hadd_ne : ∀ v : Place, 1 + (P.eulerFactorRatio v - 1) ≠ 0 := fun v ↦ by
    simpa only [add_sub_cancel] using hne v
  have htprod_ne : (∏' v : Place, (1 + (P.eulerFactorRatio v - 1))) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable hadd_ne hsum
  simpa only [completedL_def, add_sub_cancel] using htprod_ne

/-- Absolute summability criterion $\sum_{v \notin S} \|\mathcal{L}_v^\sharp - 1\| < \infty$ for
`partialL S`. -/
theorem multipliable_partialL_of_summable_sub_one
    (P : PlacePeriodFamily Place E) (S : Finset Place)
    (hsum : Summable (fun v : { v : Place // v ∉ S } ↦ ‖P.eulerFactorRatio v.1 - 1‖)) :
    Multipliable (fun v : { v : Place // v ∉ S } ↦ P.eulerFactorRatio v.1) := by
  have hadd : Multipliable (fun v : { v : Place // v ∉ S } ↦ 1 + (P.eulerFactorRatio v.1 - 1)) :=
    multipliable_one_add_of_summable hsum
  simpa only [add_sub_cancel] using hadd

/-- Nonvanishing of `partialL S` under $\sum_{v \notin S} \|\mathcal{L}_v^\sharp - 1\| < \infty$
and $\mathcal{L}_v^\sharp \neq 0$ outside `S`. -/
theorem partialL_ne_zero_of_summable_sub_one
    (P : PlacePeriodFamily Place E) (S : Finset Place)
    (hne : ∀ v ∉ S, P.eulerFactorRatio v ≠ 0)
    (hsum : Summable (fun v : { v : Place // v ∉ S } ↦ ‖P.eulerFactorRatio v.1 - 1‖)) :
    P.partialL S ≠ 0 := by
  have hadd_ne : ∀ v : { v : Place // v ∉ S }, 1 + (P.eulerFactorRatio v.1 - 1) ≠ 0 := fun v ↦ by
    simpa only [add_sub_cancel] using hne v.1 v.2
  have htprod_ne : (∏' v : { v : Place // v ∉ S }, (1 + (P.eulerFactorRatio v.1 - 1))) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable hadd_ne hsum
  simpa only [partialL_def, add_sub_cancel] using htprod_ne

end PartialAndCompletedL

end PlacePeriodFamily

/-! ### Euler-factor inversion, prime-power convergence witnesses, and normalization sharpness -/

section AnalyticWitnessesAndSharpness

/-- Continuous inversion for unconditionally convergent complex infinite products with nonzero
limit. -/
theorem hasProd_inv_of_ne_zero {ι : Type*} {f : ι → ℂ} {a : ℂ}
    (hf : HasProd f a) (ha : a ≠ 0) :
    HasProd (fun i : ι ↦ (f i)⁻¹) a⁻¹ := by
  have hcomp : Tendsto (fun s : Finset ι ↦ (∏ i ∈ s, f i)⁻¹) atTop (nhds a⁻¹) :=
    (continuousAt_inv₀ ha).tendsto.comp hf
  simpa only [HasProd, SummationFilter.unconditional_filter, Finset.prod_inv_distrib] using hcomp

/-- Unconditional `HasProd` convergence of inverse degree-1 local Euler factors $(1 - c_i)^{-1}$
whenever $\sum_i \|c_i\| < \infty$ and $c_i \neq 1$ everywhere. -/
theorem hasProd_inv_one_sub_of_summable {ι : Type*} {c : ι → ℂ}
    (hc_ne_one : ∀ i : ι, c i ≠ 1)
    (hsum : Summable (fun i : ι ↦ ‖c i‖)) :
    HasProd (fun i : ι ↦ (1 - c i)⁻¹) (∏' i : ι, (1 - c i))⁻¹ := by
  have hmul_sub : Multipliable (fun i : ι ↦ 1 - c i) :=
    multipliable_one_sub_of_summable hsum
  have hneg_sum : Summable (fun i : ι ↦ ‖-c i‖) := by
    simpa only [norm_neg] using hsum
  have hfac_ne : ∀ i : ι, 1 + (-c i) ≠ 0 := fun i ↦ by
    rw [← sub_eq_add_neg]
    exact sub_ne_zero.mpr (hc_ne_one i).symm
  have htprod_ne : (∏' i : ι, (1 - c i)) ≠ 0 := by
    simpa only [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hfac_ne hneg_sum
  exact hasProd_inv_of_ne_zero hmul_sub.hasProd htprod_ne

/-- Geometric norm summability of `(((q : ℂ) ^ (n + shift))⁻¹)` for any base `q ≥ 2`. -/
theorem summable_norm_inv_natPow {q : ℕ} (hq : 2 ≤ q) (shift : ℕ) :
    Summable (fun n : ℕ ↦ ‖(((q : ℂ) ^ (n + shift))⁻¹)‖) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hq)
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hq)
  have hgeom : Summable (fun n : ℕ ↦ ((q : ℝ) ^ shift)⁻¹ * ((q : ℝ)⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hq_pos.le)
      (inv_lt_one_of_one_lt₀ hq_gt_one)).mul_left (((q : ℝ) ^ shift)⁻¹)
  refine hgeom.congr fun n ↦ ?_
  rw [norm_inv, norm_pow, Complex.norm_natCast, pow_add, mul_inv, inv_pow, mul_comm]

/-- Unconditional `HasProd` convergence of `primePowerEulerFactorRatio q shift` for `2 ≤ q`,
`1 ≤ shift`. -/
theorem hasProd_primePowerEulerFactorRatio {q shift : ℕ} (hq : 2 ≤ q) (hsh : 1 ≤ shift) :
    HasProd (primePowerEulerFactorRatio q shift)
      (∏' n : ℕ, (1 - ((q : ℂ) ^ (n + shift))⁻¹))⁻¹ := by
  refine hasProd_inv_one_sub_of_summable ?_ (summable_norm_inv_natPow hq shift)
  intro n h1
  have hsub0 : (1 : ℂ) - ((q : ℂ) ^ (n + shift))⁻¹ = 0 := by
    rw [h1, sub_self]
  apply primePowerEulerFactorRatio_ne_zero hq hsh n
  rw [primePowerEulerFactorRatio_def, hsub0, inv_zero]

/-- Nonvanishing of `∏' n, primePowerEulerFactorRatio q shift n` for `2 ≤ q` and `1 ≤ shift`. -/
theorem tprod_primePowerEulerFactorRatio_ne_zero {q shift : ℕ} (hq : 2 ≤ q) (hsh : 1 ≤ shift) :
    (∏' n : ℕ, primePowerEulerFactorRatio q shift n) ≠ 0 := by
  rw [(hasProd_primePowerEulerFactorRatio hq hsh).tprod_eq]
  refine inv_ne_zero ?_
  have hneg_sum : Summable (fun n : ℕ ↦ ‖-(((q : ℂ) ^ (n + shift))⁻¹)‖) := by
    simpa only [norm_neg] using summable_norm_inv_natPow hq shift
  have hfac_ne : ∀ n : ℕ, 1 + (-(((q : ℂ) ^ (n + shift))⁻¹)) ≠ 0 := by
    intro n h0
    apply primePowerEulerFactorRatio_ne_zero hq hsh n
    rw [primePowerEulerFactorRatio_def, sub_eq_add_neg, h0, inv_zero]
  simpa only [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hfac_ne hneg_sum

/-- Unconditional `HasProd` convergence of `dyadicEulerFactorRatio`. -/
theorem hasProd_dyadicEulerFactorRatio :
    HasProd dyadicEulerFactorRatio (∏' n : ℕ, (1 - ((2 : ℂ) ^ (n + 2))⁻¹))⁻¹ :=
  hasProd_primePowerEulerFactorRatio (le_refl 2) (by decide : 1 ≤ 2)

/-- Unconditional multipliability of `dyadicEulerFactorRatio`. -/
theorem multipliable_dyadicEulerFactorRatio :
    Multipliable dyadicEulerFactorRatio :=
  hasProd_dyadicEulerFactorRatio.multipliable

/-- The completed Euler product of `dyadicPlaceFamily` is nonzero. -/
theorem completedL_dyadicPlaceFamily_ne_zero :
    dyadicPlaceFamily.completedL ≠ 0 :=
  tprod_primePowerEulerFactorRatio_ne_zero (le_refl 2) (by decide : 1 ≤ 2)

/-- For every finite set `S : Finset ℕ`, `dyadicPlaceFamily.partialL S ≠ 0`. -/
theorem partialL_dyadicPlaceFamily_ne_zero (S : Finset ℕ) :
    dyadicPlaceFamily.partialL S ≠ 0 := by
  intro h0
  apply completedL_dyadicPlaceFamily_ne_zero
  rw [dyadicPlaceFamily.completedL_eq_prod_mul_partialL S multipliable_dyadicEulerFactorRatio
    (fun n _ ↦ dyadicEulerFactorRatio_ne_zero n), h0, mul_zero]

/-- Exact hybrid global period evaluation and $S$-invariance witness on `dyadicRamifiedTensor`. -/
theorem hybridGlobalPeriod_dyadicRamifiedTensor :
    dyadicPlaceFamily.hybridGlobalPeriod {0} dyadicRamifiedTensor.val =
      9 * dyadicPlaceFamily.completedL ∧
    dyadicPlaceFamily.hybridGlobalPeriod {0, 1} dyadicRamifiedTensor.val =
      dyadicPlaceFamily.hybridGlobalPeriod {0} dyadicRamifiedTensor.val := by
  have hunr : ∀ n : ℕ,
      dyadicPlaceFamily.rawPeriod n (dyadicPlaceFamily.sphericalVec n) =
        dyadicPlaceFamily.eulerFactorRatio n := fun n ↦ by simp
  have hsub0 : dyadicPlaceFamily.nonSphericalFinset dyadicRamifiedTensor ⊆ {0} := by
    rw [nonSphericalFinset_dyadicRamifiedTensor]
  have hsub01 : dyadicPlaceFamily.nonSphericalFinset dyadicRamifiedTensor ⊆ {0, 1} := by
    rw [nonSphericalFinset_dyadicRamifiedTensor]
    intro x hx
    simp only [Finset.mem_singleton] at hx
    simp [hx]
  have hfac0 := dyadicPlaceFamily.hybridGlobalPeriod_eq_completedL_mul_globalNormalizedPeriod
    hsub0 multipliable_dyadicEulerFactorRatio dyadicEulerFactorRatio_ne_zero (fun n _ ↦ hunr n)
  have hfac01 := dyadicPlaceFamily.hybridGlobalPeriod_eq_completedL_mul_globalNormalizedPeriod
    hsub01 multipliable_dyadicEulerFactorRatio dyadicEulerFactorRatio_ne_zero (fun n _ ↦ hunr n)
  rw [globalNormalizedPeriod_dyadicRamifiedTensor] at hfac0 hfac01
  exact ⟨by rw [hfac0, mul_comm], by rw [hfac01, hfac0]⟩

/-- Unconditional `HasProd` convergence of `triadicEulerFactorRatio`. -/
theorem hasProd_triadicEulerFactorRatio :
    HasProd triadicEulerFactorRatio (∏' n : ℕ, (1 - ((3 : ℂ) ^ (n + 1))⁻¹))⁻¹ :=
  hasProd_primePowerEulerFactorRatio (by decide : 2 ≤ 3) (le_refl 1)

/-- Unconditional multipliability of `triadicEulerFactorRatio`. -/
theorem multipliable_triadicEulerFactorRatio :
    Multipliable triadicEulerFactorRatio :=
  hasProd_triadicEulerFactorRatio.multipliable

/-- The completed Euler product of `triadicPlaceFamily` is nonzero. -/
theorem completedL_triadicPlaceFamily_ne_zero :
    triadicPlaceFamily.completedL ≠ 0 :=
  tprod_primePowerEulerFactorRatio_ne_zero (by decide : 2 ≤ 3) (le_refl 1)

/-- For every finite set `S : Finset ℕ`, `triadicPlaceFamily.partialL S ≠ 0`. -/
theorem partialL_triadicPlaceFamily_ne_zero (S : Finset ℕ) :
    triadicPlaceFamily.partialL S ≠ 0 := by
  intro h0
  apply completedL_triadicPlaceFamily_ne_zero
  rw [triadicPlaceFamily.completedL_eq_prod_mul_partialL S multipliable_triadicEulerFactorRatio
    (fun n _ ↦ triadicEulerFactorRatio_ne_zero n), h0, mul_zero]

/-- Exact hybrid global period evaluation on `triadicOverrideTensor`. -/
theorem hybridGlobalPeriod_triadicOverrideTensor :
    triadicPlaceFamily.hybridGlobalPeriod {0, 1} triadicOverrideTensor.val =
      16 * triadicPlaceFamily.completedL := by
  have hunr : ∀ n : ℕ,
      triadicPlaceFamily.rawPeriod n (triadicPlaceFamily.sphericalVec n) =
        triadicPlaceFamily.eulerFactorRatio n := fun n ↦ by simp
  have hsub : triadicPlaceFamily.nonSphericalFinset triadicOverrideTensor ⊆ {0, 1} := by
    rw [nonSphericalFinset_triadicOverrideTensor]
  have hfac := triadicPlaceFamily.hybridGlobalPeriod_eq_completedL_mul_globalNormalizedPeriod
    hsub multipliable_triadicEulerFactorRatio triadicEulerFactorRatio_ne_zero (fun n _ ↦ hunr n)
  rw [globalNormalizedPeriod_triadicOverrideTensor, mul_comm] at hfac
  exact hfac

/-- Harmonic local Euler ratio
$\mathcal{L}_n^\sharp = (1 - (n + 2)^{-1})^{-1} = \frac{n + 2}{n + 1}$. -/
noncomputable def harmonicEulerFactorRatio (n : ℕ) : ℂ :=
  (1 - ((n : ℂ) + 2)⁻¹)⁻¹

/-- Definitional unfolding of `harmonicEulerFactorRatio`. -/
@[simp]
theorem harmonicEulerFactorRatio_def (n : ℕ) :
    harmonicEulerFactorRatio n = (1 - ((n : ℂ) + 2)⁻¹)⁻¹ :=
  rfl

/-- Exact rational fraction form $\mathcal{L}_n^\sharp = \frac{n + 2}{n + 1}$. -/
theorem harmonicEulerFactorRatio_eq_div (n : ℕ) :
    harmonicEulerFactorRatio n = ((n : ℂ) + 2) / ((n : ℂ) + 1) := by
  rw [harmonicEulerFactorRatio_def]
  have hn2 : ((n : ℂ) + 2) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (n + 1)
  have hsub : (1 : ℂ) - ((n : ℂ) + 2)⁻¹ = ((n : ℂ) + 1) / ((n : ℂ) + 2) := by
    field_simp [hn2]
    ring
  rw [hsub, inv_div]

/-- Explicit `Complex.ofReal` form of `harmonicEulerFactorRatio`. -/
theorem harmonicEulerFactorRatio_eq_ofReal (n : ℕ) :
    harmonicEulerFactorRatio n = Complex.ofReal (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
  rw [harmonicEulerFactorRatio_eq_div]
  simp

/-- Every `harmonicEulerFactorRatio n` has zero imaginary part. -/
theorem harmonicEulerFactorRatio_im_eq_zero (n : ℕ) :
    (harmonicEulerFactorRatio n).im = 0 := by
  rw [harmonicEulerFactorRatio_eq_ofReal, Complex.ofReal_im]

/-- Every `harmonicEulerFactorRatio n` has real part strictly greater than `1`. -/
theorem harmonicEulerFactorRatio_re_gt_one (n : ℕ) :
    1 < (harmonicEulerFactorRatio n).re := by
  rw [harmonicEulerFactorRatio_eq_ofReal, Complex.ofReal_re]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [one_lt_div hn1_pos]
  linarith

/-- Pointwise nonvanishing of `harmonicEulerFactorRatio`. -/
theorem harmonicEulerFactorRatio_ne_zero (n : ℕ) :
    harmonicEulerFactorRatio n ≠ 0 := by
  intro h0
  have hre : (harmonicEulerFactorRatio n).re = 0 := by rw [h0, Complex.zero_re]
  have hgt := harmonicEulerFactorRatio_re_gt_one n
  linarith

/-- Telescoping finite product identity $\prod_{n = 0}^{N - 1} \frac{n + 2}{n + 1} = N + 1$. -/
theorem prod_range_harmonicEulerFactorRatio (N : ℕ) :
    ∏ n ∈ Finset.range N, harmonicEulerFactorRatio n = (N : ℂ) + 1 := by
  induction N with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, harmonicEulerFactorRatio_eq_div]
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero k
    field_simp [hk1]
    push_cast
    ring

/-- Concrete `PlacePeriodFamily` over `ℕ` satisfying all local Ichino-Ikeda axioms whose
unnormalized global raw period diverges on `sphericalTensor`. -/
noncomputable def harmonicRawPlaceFamily : PlacePeriodFamily ℕ (fun _ ↦ ℂ) where
  rawPeriod n z := harmonicEulerFactorRatio n * (‖z‖ : ℂ) ^ 2
  eulerFactorRatio n := harmonicEulerFactorRatio n
  sphericalVec _ := 1

/-- Raw period formula for `harmonicRawPlaceFamily`. -/
@[simp]
theorem harmonicRawPlaceFamily_rawPeriod (n : ℕ) (z : ℂ) :
    harmonicRawPlaceFamily.rawPeriod n z = harmonicEulerFactorRatio n * (‖z‖ : ℂ) ^ 2 :=
  rfl

/-- Euler ratio projection of `harmonicRawPlaceFamily`. -/
@[simp]
theorem harmonicRawPlaceFamily_eulerFactorRatio (n : ℕ) :
    harmonicRawPlaceFamily.eulerFactorRatio n = harmonicEulerFactorRatio n :=
  rfl

/-- Spherical vector projection of `harmonicRawPlaceFamily`. -/
@[simp]
theorem harmonicRawPlaceFamily_sphericalVec (n : ℕ) :
    harmonicRawPlaceFamily.sphericalVec n = 1 :=
  rfl

/-- `harmonicRawPlaceFamily` satisfies $I_n(x_{n,0}) = \mathcal{L}_n^\sharp$ at every place. -/
theorem harmonicRawPlaceFamily_rawPeriod_spherical (n : ℕ) :
    harmonicRawPlaceFamily.rawPeriod n (harmonicRawPlaceFamily.sphericalVec n) =
      harmonicRawPlaceFamily.eulerFactorRatio n := by
  simp

/-- Normalized local period of `harmonicRawPlaceFamily` equals `(‖z‖ : ℂ) ^ 2`. -/
@[simp]
theorem harmonicRawPlaceFamily_alphaSharp (n : ℕ) (z : ℂ) :
    harmonicRawPlaceFamily.alphaSharp n z = (‖z‖ : ℂ) ^ 2 := by
  rw [PlacePeriodFamily.alphaSharp_def, harmonicRawPlaceFamily_eulerFactorRatio,
    harmonicRawPlaceFamily_rawPeriod]
  rw [← mul_assoc, inv_mul_cancel₀ (harmonicEulerFactorRatio_ne_zero n), one_mul]

/-- **Sharpness Counterexample (Divergence Without Euler Normalization)**: for the global
spherical tensor $x_0 = \bigotimes_n x_{n,0}$ of `harmonicRawPlaceFamily`, the unnormalized
product $\prod_{n \in \mathbb{N}} I_n(x_{n,0})$ fails to be unconditionally multipliable in
$\mathbb{C}$, despite satisfying $I_n(x_{n,0}) = \mathcal{L}_n^\sharp > 1$ everywhere. -/
theorem not_multipliable_rawPeriod_without_normalization :
    ¬ Multipliable (fun n : ℕ ↦
      harmonicRawPlaceFamily.rawPeriod n (harmonicRawPlaceFamily.sphericalTensor.val n)) := by
  have hfun :
      (fun n : ℕ ↦
        harmonicRawPlaceFamily.rawPeriod n (harmonicRawPlaceFamily.sphericalTensor.val n)) =
      harmonicEulerFactorRatio := by
    ext n
    simp
  rw [hfun]
  intro hmul
  have htend :
      Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, harmonicEulerFactorRatio n)
        atTop (nhds (∏' n : ℕ, harmonicEulerFactorRatio n)) :=
    hmul.hasProd.tendsto_prod_nat
  simp only [prod_range_harmonicEulerFactorRatio] at htend
  have hre :
      Tendsto (fun N : ℕ ↦ (((N : ℂ) + 1).re))
        atTop (nhds ((∏' n : ℕ, harmonicEulerFactorRatio n).re)) :=
    (Complex.continuous_re.tendsto _).comp htend
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
  have hlt : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) + 1 < (∏' n : ℕ, harmonicEulerFactorRatio n).re + 1 :=
    hre.eventually (gt_mem_nhds (lt_add_one _))
  rw [Filter.eventually_atTop] at hlt
  obtain ⟨N₀, hN₀⟩ := hlt
  let L : ℝ := (∏' n : ℕ, harmonicEulerFactorRatio n).re
  let M : ℕ := max N₀ (Nat.ceil L + 1)
  have hM_lt : (M : ℝ) + 1 < L + 1 := hN₀ M (le_max_left _ _)
  have hceil : L ≤ (M : ℝ) := by
    have h1 : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have h2 : (Nat.ceil L : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.le_trans (Nat.le_succ _) (le_max_right _ _)
    exact le_trans h1 h2
  linarith

/-- The Ichino-Ikeda normalized spherical product on `harmonicRawPlaceFamily` converges
unconditionally (`HasProd`) to `1`. -/
theorem hasProd_alphaSharp_harmonicRawPlaceFamily_spherical :
    HasProd (fun n : ℕ ↦
      harmonicRawPlaceFamily.alphaSharp n (harmonicRawPlaceFamily.sphericalTensor.val n)) 1 :=
  harmonicRawPlaceFamily.hasProd_alphaSharp_sphericalTensor
    harmonicRawPlaceFamily_rawPeriod_spherical harmonicEulerFactorRatio_ne_zero

/-- For *every* restricted pure tensor `x` of `harmonicRawPlaceFamily`, the global normalized
product $\prod'_n \alpha_n^\sharp(x_n)$ is unconditionally multipliable in $\mathbb{C}$. -/
theorem multipliable_alphaSharp_harmonicRawPlaceFamily
    (x : harmonicRawPlaceFamily.RestrictedTensor) :
    Multipliable (fun n : ℕ ↦ harmonicRawPlaceFamily.alphaSharp n (x.val n)) :=
  (harmonicRawPlaceFamily.hasProd_alphaSharp_nonSphericalFinset x
    harmonicRawPlaceFamily_rawPeriod_spherical harmonicEulerFactorRatio_ne_zero).multipliable

/-- Combined sharpness theorem contrasting divergence of $\prod_n I_n(x_{n,0})$ with
unconditional `HasProd` convergence of $\prod_n \alpha_n^\sharp(x_{n,0}) = 1$ on the spherical
tensor, and convergence of `dyadicPlaceFamily.eulerFactorRatio` vs. calibration failure. -/
theorem rawPeriod_diverges_while_normalized_converges :
    ¬ Multipliable (fun n : ℕ ↦
        harmonicRawPlaceFamily.rawPeriod n (harmonicRawPlaceFamily.sphericalTensor.val n)) ∧
      HasProd (fun n : ℕ ↦
        harmonicRawPlaceFamily.alphaSharp n (harmonicRawPlaceFamily.sphericalTensor.val n)) 1 :=
  ⟨not_multipliable_rawPeriod_without_normalization,
    hasProd_alphaSharp_harmonicRawPlaceFamily_spherical⟩

end AnalyticWitnessesAndSharpness

end UnitaryShimura.FactorizableBesselSquare.NormalizedPeriod
