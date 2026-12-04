module

public import PaperLib.NumberTheory.KTheory.QuillenFiniteGeneration.SteinitzProjectiveClass
public import PaperLib.NumberTheory.KTheory.QuillenFiniteGeneration.SummandFiltration
public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.ApartmentChamber
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Arithmetic `GL_n(R)` Action on Summand Filtrations and Steinitz Orbit Classification

Developed under standard Lean axioms following D. Quillen (1973, §3–4), A. Borel and J.-P. Serre
(1973, §9), and C. A. Weibel (*The K-Book*, Ch. IV.9 & V.8), this module establishes the
equivariant `GL_n(R)` action on rank-filtered projective direct summands of `Fin n → R` and proves
the exact Steinitz–Quillen classification of `GL_n(R)`-orbits via `ClassGroup R`:

1. **Fixed-Rank Direct Summands, `GL_n(R)` Action, and Building Equivariance**:
   * `FixedRankSummand`, `glModuleLinearEquiv`, `glSummandOrderIso`, and left `MulAction` instances
     of `Matrix.GeneralLinearGroup (Fin n) R` on `ProperDirectSummand`, `RankBoundedSummand`, and
     `FixedRankSummand`.
   * `stdScalarLinearMap`, `stdCoordinateLattice`, `tensorFinFunLinearEquiv`,
     `finFunSummandOrderIsoPoset`, `finFunSummandOrderIsoPoset_smul`, and
     `subspaceRank_finFunSummandOrderIsoPoset`: canonical `GL_n(R) → GL_n(F)` equivariant order
     isomorphism `ProperDirectSummand R (Fin n → R) ≃o SolomonTitsBuilding.ProperSubspacePoset F n`
     via `latticeProperDirectSummandOrderIso`.

2. **Steinitz–Quillen `GL_n(R)`-Orbit Classification over Dedekind Domains**:
   * `orbitRel_properDirectSummand_iff` and `orbitRel_fixedRankSummand_iff`: two direct summands
     `M₁, M₂` of `Fin n → R` lie in the same `GL_n(R)`-orbit iff `M₁ ≃ₗ[R] M₂` and
     `(R^n ⧸ M₁) ≃ₗ[R] (R^n ⧸ M₂)`.
   * `fixedRankOrbitToIsoPair` and `fixedRankOrbitToIsoPair_injective`: injective invariant map into
     `RankProjectiveIsoClass R k × RankProjectiveIsoClass R (n - k)`.
   * `steinitzPairToFinFunLinearEquiv`, `realizeFixedRankSummand`, `fixedRankOrbitEquivClassGroup`,
     `properDirectSummandOrbitEquiv`, `rankBoundedSummandOrbitEquiv`, and
     `isPretransitive_gl_fixedRankSummand_of_pid`: exact bijection with `ClassGroup R` for
     `1 ≤ k < n`, and transitivity over principal ideal domains.

3. **Concrete Integral & Quadratic Summand-Orbit Witnesses**:
   * `intPairEquivFinTwo`, `intCoordZeroFixedSummand`, `intCoordOneFixedSummand`,
     `intDiagFixedSummand`, `sqrtNegFiveStdFixedSummand`, `sqrtNegFiveRamifiedFixedSummand`,
     `not_orbitRel_sqrtNegFive_std_ramified`, and
     `not_isPretransitive_gl2_sqrtNegFive_fixedRankOne`.
-/

@[expose] public section

namespace NumberTheory.KTheory.QuillenFiniteGeneration

open CategoryTheory
open scoped NumberField TensorProduct nonZeroDivisors

universe u v w

/-! ### 1. Fixed-Rank Summands, `GL_n(R)` Action, and Building Equivariance -/

/-- Fixed-rank-`k` direct summands `{M : ProperDirectSummand R P // summandRank R F P M = k}`
(`\label{def:qfg-gl-action-fixed-rank}`). -/
def FixedRankSummand (R : Type u) [CommRing R] (F : Type v) [Field F] [Algebra R F]
    (P : Type w) [AddCommGroup P] [Module R P] (k : ℕ) : Type w :=
  {M : ProperDirectSummand R P // summandRank R F P M = k}

namespace FixedRankSummand

/-- Underlying proper direct summand of `M : FixedRankSummand R F P k`. -/
def toSummand {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    (M : FixedRankSummand R F P k) : ProperDirectSummand R P := M.1

@[simp]
theorem toSummand_mk {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    (M : ProperDirectSummand R P) (h : summandRank R F P M = k) :
    toSummand ⟨M, h⟩ = M := rfl

@[simp]
theorem summandRank_eq {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    (M : FixedRankSummand R F P k) : summandRank R F P M.1 = k := M.2

@[ext]
theorem ext {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    {M₁ M₂ : FixedRankSummand R F P k} (h : M₁.1 = M₂.1) : M₁ = M₂ := Subtype.ext h

/-- Forgetful embedding `FixedRankSummand R F P k → RankBoundedSummand R F P k`. -/
def toRankBounded {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    (M : FixedRankSummand R F P k) : RankBoundedSummand R F P k := ⟨M.1, M.2.le⟩

@[simp]
theorem toSummand_toRankBounded {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    (M : FixedRankSummand R F P k) : M.toRankBounded.toSummand = M.toSummand := rfl

/-- Equivalence on `FixedRankSummand` induced by `g : P ≃ₗ[R] P'`
(`\label{def:qfg-gl-action-fixed-rank}`). -/
def mapLinearEquiv {R : Type u} [CommRing R] (F : Type v) [Field F] [Algebra R F]
    {P P' : Type w} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    (g : P ≃ₗ[R] P') (k : ℕ) : FixedRankSummand R F P k ≃ FixedRankSummand R F P' k where
  toFun M := ⟨ProperDirectSummand.mapLinearEquiv g M.1,
    (summandRank_mapLinearEquiv F g M.1).trans M.2⟩
  invFun M' := ⟨ProperDirectSummand.mapLinearEquiv g.symm M'.1,
    (summandRank_mapLinearEquiv F g.symm M'.1).trans M'.2⟩
  left_inv M := ext ((ProperDirectSummand.mapLinearEquiv g).symm_apply_apply M.1)
  right_inv M' := ext ((ProperDirectSummand.mapLinearEquiv g).apply_symm_apply M'.1)

@[simp]
theorem toSummand_mapLinearEquiv {R : Type u} [CommRing R] (F : Type v) [Field F] [Algebra R F]
    {P P' : Type w} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    (g : P ≃ₗ[R] P') (k : ℕ) (M : FixedRankSummand R F P k) :
    (mapLinearEquiv F g k M).toSummand = ProperDirectSummand.mapLinearEquiv g M.toSummand := rfl

end FixedRankSummand

/-- `R`-linear automorphism `(Fin n → R) ≃ₗ[R] (Fin n → R)` attached to `g ∈ GL_n(R)`
(`\label{def:qfg-gl-action-fixed-rank}`). -/
def glModuleLinearEquiv {R : Type u} [CommRing R] (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) R) : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv

@[simp]
theorem glModuleLinearEquiv_apply {R : Type u} [CommRing R] (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    glModuleLinearEquiv n g v = Matrix.mulVecLin g.val v := rfl

@[simp]
theorem glModuleLinearEquiv_one {R : Type u} [CommRing R] (n : ℕ) :
    glModuleLinearEquiv n (1 : Matrix.GeneralLinearGroup (Fin n) R) =
      LinearEquiv.refl R (Fin n → R) := by
  ext v i
  simp

theorem glModuleLinearEquiv_mul {R : Type u} [CommRing R] (n : ℕ)
    (g h : Matrix.GeneralLinearGroup (Fin n) R) :
    glModuleLinearEquiv n (g * h) =
      (glModuleLinearEquiv n h).trans (glModuleLinearEquiv n g) := by
  ext v i
  simp [Matrix.mulVec_mulVec]

/-- Order automorphism of `ProperDirectSummand R (Fin n → R)` induced by `g ∈ GL_n(R)`
(`\label{def:qfg-gl-action-fixed-rank}`). -/
def glSummandOrderIso {R : Type u} [CommRing R] (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    ProperDirectSummand R (Fin n → R) ≃o ProperDirectSummand R (Fin n → R) :=
  ProperDirectSummand.mapLinearEquiv (glModuleLinearEquiv n g)

@[simp]
theorem toSubmodule_glSummandOrderIso {R : Type u} [CommRing R] (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) R) (M : ProperDirectSummand R (Fin n → R)) :
    (glSummandOrderIso n g M).toSubmodule = M.toSubmodule.map (Matrix.mulVecLin g.val) := rfl

@[simp]
theorem glSummandOrderIso_one {R : Type u} [CommRing R] (n : ℕ) :
    glSummandOrderIso n (1 : Matrix.GeneralLinearGroup (Fin n) R) =
      OrderIso.refl (ProperDirectSummand R (Fin n → R)) := by
  ext M x
  change x ∈ M.1.map (Matrix.mulVecLin (1 : Matrix (Fin n) (Fin n) R)) ↔ x ∈ M.1
  simp

theorem glSummandOrderIso_mul {R : Type u} [CommRing R] (n : ℕ)
    (g h : Matrix.GeneralLinearGroup (Fin n) R) :
    glSummandOrderIso n (g * h) = (glSummandOrderIso n h).trans (glSummandOrderIso n g) := by
  ext M x
  change x ∈ M.1.map (Matrix.mulVecLin (g * h).val) ↔
    x ∈ (M.1.map (Matrix.mulVecLin h.val)).map (Matrix.mulVecLin g.val)
  rw [← Submodule.map_comp]
  have hcomp : Matrix.mulVecLin (g * h).val =
      (Matrix.mulVecLin g.val).comp (Matrix.mulVecLin h.val) := by
    ext v i
    simp
  rw [hcomp]

/-- Canonical left action of `GL_n(R)` on `ProperDirectSummand R (Fin n → R)`
(`\label{def:qfg-gl-action-fixed-rank}`). -/
instance instMulActionGLProperDirectSummand {R : Type u} [CommRing R] (n : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin n) R) (ProperDirectSummand R (Fin n → R)) where
  smul g M := glSummandOrderIso n g M
  one_smul M := by
    change glSummandOrderIso n 1 M = M
    rw [glSummandOrderIso_one]
    rfl
  mul_smul g h M := by
    change glSummandOrderIso n (g * h) M = glSummandOrderIso n g (glSummandOrderIso n h M)
    rw [glSummandOrderIso_mul]
    rfl

theorem gl_smul_properDirectSummand_def {R : Type u} [CommRing R] (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) R) (M : ProperDirectSummand R (Fin n → R)) :
    g • M = glSummandOrderIso n g M := rfl

@[simp]
theorem summandRank_gl_smul {R : Type u} [CommRing R] (F : Type v) [Field F] [Algebra R F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (M : ProperDirectSummand R (Fin n → R)) :
    summandRank R F (Fin n → R) (g • M) = summandRank R F (Fin n → R) M :=
  summandRank_mapLinearEquiv F (glModuleLinearEquiv n g) M

/-- Canonical left action of `GL_n(R)` on `RankBoundedSummand R F (Fin n → R) k`
(`\label{def:qfg-gl-action-fixed-rank}`). -/
instance instMulActionGLRankBoundedSummand {R : Type u} [CommRing R]
    {F : Type v} [Field F] [Algebra R F] (n k : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin n) R) (RankBoundedSummand R F (Fin n → R) k) where
  smul g M := RankBoundedSummand.mapLinearEquiv F (glModuleLinearEquiv n g) k M
  one_smul M := RankBoundedSummand.ext (one_smul (Matrix.GeneralLinearGroup (Fin n) R) M.1)
  mul_smul g h M := RankBoundedSummand.ext (mul_smul g h M.1)

@[simp]
theorem toSummand_gl_smul_rankBounded {R : Type u} [CommRing R]
    {F : Type v} [Field F] [Algebra R F] {n k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (M : RankBoundedSummand R F (Fin n → R) k) :
    (g • M).toSummand = g • M.toSummand := rfl

/-- Canonical left action of `GL_n(R)` on `FixedRankSummand R F (Fin n → R) k`
(`\label{def:qfg-gl-action-fixed-rank}`). -/
instance instMulActionGLFixedRankSummand {R : Type u} [CommRing R]
    {F : Type v} [Field F] [Algebra R F] (n k : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin n) R) (FixedRankSummand R F (Fin n → R) k) where
  smul g M := FixedRankSummand.mapLinearEquiv F (glModuleLinearEquiv n g) k M
  one_smul M := FixedRankSummand.ext (one_smul (Matrix.GeneralLinearGroup (Fin n) R) M.1)
  mul_smul g h M := FixedRankSummand.ext (mul_smul g h M.1)

@[simp]
theorem toSummand_gl_smul_fixedRank {R : Type u} [CommRing R]
    {F : Type v} [Field F] [Algebra R F] {n k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (M : FixedRankSummand R F (Fin n → R) k) :
    (g • M).toSummand = g • M.toSummand := rfl

/-- Coordinatewise scalar extension `(Fin n → R) →ₗ[R] (Fin n → F)`
(`\label{def:qfg-gl-action-fixed-rank}`). -/
def stdScalarLinearMap (R : Type u) [CommRing R] (F : Type v) [Field F] [Algebra R F] (n : ℕ) :
    (Fin n → R) →ₗ[R] (Fin n → F) where
  toFun v i := algebraMap R F (v i)
  map_add' v w := funext fun i ↦ map_add (algebraMap R F) (v i) (w i)
  map_smul' r v := funext fun i ↦ by
    change algebraMap R F (r * v i) = r • algebraMap R F (v i)
    rw [map_mul, Algebra.smul_def]

@[simp]
theorem stdScalarLinearMap_apply {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {n : ℕ} (v : Fin n → R) (i : Fin n) :
    stdScalarLinearMap R F n v i = algebraMap R F (v i) := rfl

theorem injective_stdScalarLinearMap (R : Type u) [CommRing R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (n : ℕ) :
    Function.Injective (stdScalarLinearMap R F n) :=
  fun _ _ hvw ↦ funext fun i ↦ IsFractionRing.injective R F (congrFun hvw i)

/-- Standard full `R`-lattice `LinearMap.range (stdScalarLinearMap R F n)` in `Fin n → F`
(`\label{def:qfg-gl-action-fixed-rank}`). -/
def stdCoordinateLattice (R : Type u) [CommRing R] (F : Type v) [Field F] [Algebra R F]
    (n : ℕ) : Submodule R (Fin n → F) :=
  LinearMap.range (stdScalarLinearMap R F n)

scoped instance instIsLatticeStdCoordinateLattice (R : Type u) [CommRing R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (n : ℕ) :
    Submodule.IsFullLattice F (stdCoordinateLattice R F n) where
  toIsLattice := .of_fg F (by
    change (LinearMap.range (stdScalarLinearMap R F n)).FG
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := R) (M := Fin n → R)).map (stdScalarLinearMap R F n))
  span_eq_top := by
    rw [eq_top_iff]
    intro w _
    have hw : w = ∑ i : Fin n, w i • stdScalarLinearMap R F n (Pi.single i 1) := by
      ext j
      rw [Finset.sum_apply]
      have hterm : ∀ i : Fin n,
          (w i • stdScalarLinearMap R F n (Pi.single i 1)) j = if j = i then w i else 0 := by
        intro i
        by_cases hji : j = i
        · subst hji
          simp
        · simp [hji]
      simp [hterm]
    rw [hw]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (w i) (Submodule.subset_span ⟨Pi.single i 1, rfl⟩)

/-- Canonical `F`-linear isomorphism `(F ⊗[R] (Fin n → R)) ≃ₗ[F] (Fin n → F)`
(`\label{thm:qfg-gl-tits-equivariance}`). -/
noncomputable def tensorFinFunLinearEquiv (R : Type u) [CommRing R]
    (F : Type v) [Field F] [Algebra R F] (n : ℕ) :
    (F ⊗[R] (Fin n → R)) ≃ₗ[F] (Fin n → F) :=
  let fwd : (F ⊗[R] (Fin n → R)) →ₗ[F] (Fin n → F) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c ↦
          { toFun := fun v i ↦ c * algebraMap R F (v i)
            map_add' := fun v w ↦ funext fun i ↦ by simp [map_add, mul_add]
            map_smul' := fun r v ↦ funext fun i ↦ by
              change c * algebraMap R F (r * v i) = r • (c * algebraMap R F (v i))
              rw [map_mul, Algebra.smul_def]
              ring }
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ add_mul c₁ c₂ _
        map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ mul_assoc c₁ c₂ _ }
  let bwd : (Fin n → F) →ₗ[F] (F ⊗[R] (Fin n → R)) :=
    { toFun := fun w ↦ ∑ i : Fin n, w i ⊗ₜ[R] Pi.single i (1 : R)
      map_add' := fun _ _ ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.smul_apply, TensorProduct.smul_tmul'] }
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun w ↦ funext fun j ↦ by
      change (fwd (∑ i : Fin n, w i ⊗ₜ[R] Pi.single i (1 : R))) j = w j
      rw [map_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin n,
          fwd (w i ⊗ₜ[R] Pi.single i (1 : R)) j = if j = i then w i else 0 := by
        intro i
        change w i * algebraMap R F ((Pi.single i (1 : R) : Fin n → R) j) = _
        by_cases hji : j = i
        · subst hji
          simp
        · simp [hji]
      simp [hterm])
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c v =>
        change ∑ i : Fin n, (c * algebraMap R F (v i)) ⊗ₜ[R] Pi.single i (1 : R) = c ⊗ₜ[R] v
        have hterm : ∀ i : Fin n,
            (c * algebraMap R F (v i)) ⊗ₜ[R] (Pi.single i (1 : R) : Fin n → R) =
              c ⊗ₜ[R] (v i • Pi.single i (1 : R)) := fun i ↦ by
          rw [mul_comm c, ← Algebra.smul_def, TensorProduct.smul_tmul]
        simp_rw [hterm, ← TensorProduct.tmul_sum]
        congr 1
        ext j
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      | add x y hx hy => rw [map_add, map_add, hx, hy])

@[simp]
theorem tensorFinFunLinearEquiv_tmul {R : Type u} [CommRing R]
    {F : Type v} [Field F] [Algebra R F] {n : ℕ} (c : F) (v : Fin n → R) (i : Fin n) :
    tensorFinFunLinearEquiv R F n (c ⊗ₜ[R] v) i = c * algebraMap R F (v i) := rfl

/-- Canonical order isomorphism `ProperDirectSummand R (Fin n → R) ≃o ProperSubspacePoset F n`
via `latticeProperDirectSummandOrderIso` (`\label{def:qfg-gl-action-fixed-rank}`). -/
noncomputable def finFunSummandOrderIsoPoset
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (n : ℕ) :
    ProperDirectSummand R (Fin n → R) ≃o SolomonTitsBuilding.ProperSubspacePoset F n :=
  (ProperDirectSummand.mapLinearEquiv
    (LinearEquiv.ofInjective (stdScalarLinearMap R F n)
      (injective_stdScalarLinearMap R F n))).trans
    (latticeProperDirectSummandOrderIso R F (Fin n → F) (stdCoordinateLattice R F n))

@[simp]
theorem toSubmodule_finFunSummandOrderIsoPoset
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (M : ProperDirectSummand R (Fin n → R)) :
    (finFunSummandOrderIsoPoset R F n M).toSubmodule =
      Submodule.span F (stdScalarLinearMap R F n '' (M.1 : Set (Fin n → R))) := by
  change (latticeProperDirectSummandOrderIso R F (Fin n → F) (stdCoordinateLattice R F n)
    (ProperDirectSummand.mapLinearEquiv _ M)).toSubmodule = _
  rw [toSubmodule_latticeProperDirectSummandOrderIso]
  congr 1
  ext w
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨stdScalarLinearMap R F n v, ⟨v, rfl⟩⟩, ⟨v, hv, rfl⟩, rfl⟩

@[simp]
theorem toSubmodule_finFunSummandOrderIsoPoset_symm
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (W : SolomonTitsBuilding.ProperSubspacePoset F n) :
    ((finFunSummandOrderIsoPoset R F n).symm W).toSubmodule =
      (W.toSubmodule.restrictScalars R).comap (stdScalarLinearMap R F n) := by
  ext v
  let e := LinearEquiv.ofInjective (stdScalarLinearMap R F n)
    (injective_stdScalarLinearMap R F n)
  change v ∈ Submodule.map e.symm.toLinearMap
    ((W.toSubmodule.restrictScalars R).comap (stdCoordinateLattice R F n).subtype) ↔
    stdScalarLinearMap R F n v ∈ W.toSubmodule
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change stdScalarLinearMap R F n (e.symm y) ∈ W.toSubmodule
    have hy_eq : stdScalarLinearMap R F n (e.symm y) = (y : Fin n → F) :=
      congrArg Subtype.val (e.apply_symm_apply y)
    rw [hy_eq]
    exact hy
  · intro hv
    exact ⟨e v, hv, e.symm_apply_apply v⟩

/-- Compatibility between `finFunSummandOrderIsoPoset` and
`properDirectSummandOrderIsoProperSubspace` (`\label{thm:qfg-gl-tits-equivariance}`). -/
theorem finFunSummandOrderIsoPoset_eq_map_tensor
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (M : ProperDirectSummand R (Fin n → R)) :
    finFunSummandOrderIsoPoset R F n M =
      SolomonTitsBuilding.ProperSubspace.mapLinearEquiv (tensorFinFunLinearEquiv R F n)
        (properDirectSummandOrderIsoProperSubspace R F (Fin n → R) M) := by
  apply SolomonTitsBuilding.ProperSubspace.ext
  change (finFunSummandOrderIsoPoset R F n M).toSubmodule =
    (SolomonTitsBuilding.ProperSubspace.mapLinearEquiv (tensorFinFunLinearEquiv R F n)
      (properDirectSummandOrderIsoProperSubspace R F (Fin n → R) M)).toSubmodule
  rw [toSubmodule_finFunSummandOrderIsoPoset,
    SolomonTitsBuilding.ProperSubspace.toSubmodule_mapLinearEquiv,
    toSubmodule_properDirectSummandOrderIsoProperSubspace,
    Submodule.baseChange_eq_span, LinearMap.map_span]
  congr 1
  ext w
  simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(1 : F) ⊗ₜ[R] v, ⟨v, hv, rfl⟩, ?_⟩
    ext i
    simp
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    ext i
    simp

/-- **`GL_n(R) → GL_n(F)` Equivariance of `finFunSummandOrderIsoPoset`** with
`SolomonTitsBuilding.glPosetOrderIso` (`\label{thm:qfg-gl-tits-equivariance}`). -/
theorem finFunSummandOrderIsoPoset_smul
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (M : ProperDirectSummand R (Fin n → R)) :
    finFunSummandOrderIsoPoset R F n (g • M) =
      SolomonTitsBuilding.glPosetOrderIso n
        (Matrix.GeneralLinearGroup.map (algebraMap R F) g)
        (finFunSummandOrderIsoPoset R F n M) := by
  apply SolomonTitsBuilding.ProperSubspace.ext
  change (finFunSummandOrderIsoPoset R F n (g • M)).toSubmodule =
    (SolomonTitsBuilding.glPosetOrderIso n
      (Matrix.GeneralLinearGroup.map (algebraMap R F) g)
      (finFunSummandOrderIsoPoset R F n M)).toSubmodule
  rw [toSubmodule_finFunSummandOrderIsoPoset, SolomonTitsBuilding.toSubmodule_glPosetOrderIso,
    toSubmodule_finFunSummandOrderIsoPoset, LinearMap.map_span]
  congr 1
  have hmat : ∀ v : Fin n → R,
      stdScalarLinearMap R F n (Matrix.mulVecLin g.val v) =
        Matrix.mulVecLin (Matrix.GeneralLinearGroup.map (algebraMap R F) g).val
          (stdScalarLinearMap R F n v) := fun v ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct]
  ext w
  change w ∈ stdScalarLinearMap R F n '' (M.1.map (Matrix.mulVecLin g.val) : Set (Fin n → R)) ↔
    w ∈ Matrix.mulVecLin (Matrix.GeneralLinearGroup.map (algebraMap R F) g).val ''
      (stdScalarLinearMap R F n '' (M.1 : Set (Fin n → R)))
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨stdScalarLinearMap R F n v, ⟨v, hv, rfl⟩, (hmat v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨Matrix.mulVecLin g.val v, ⟨v, hv, rfl⟩, hmat v⟩

/-- `finFunSummandOrderIsoPoset` preserves rank (`\label{thm:qfg-gl-tits-equivariance}`). -/
theorem subspaceRank_finFunSummandOrderIsoPoset
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (M : ProperDirectSummand R (Fin n → R)) :
    (finFunSummandOrderIsoPoset R F n M).subspaceRank = summandRank R F (Fin n → R) M := by
  rw [finFunSummandOrderIsoPoset_eq_map_tensor,
    SolomonTitsBuilding.ProperSubspace.subspaceRank_mapLinearEquiv,
    summandRank_eq_subspaceRank F]

/-! ### 2. Steinitz–Quillen `GL_n(R)`-Orbit Classification over Dedekind Domains -/

/-- **Algebraic Characterization of `GL_n(R)`-Orbits on `ProperDirectSummand R (Fin n → R)`**:
two proper direct summands `M₁, M₂` of `Fin n → R` lie in the same `GL_n(R)`-orbit iff
`M₁.1 ≃ₗ[R] M₂.1` and `((Fin n → R) ⧸ M₁.1) ≃ₗ[R] ((Fin n → R) ⧸ M₂.1)`
(`\label{thm:qfg-orbit-iff-module-and-quotient-iso}`). -/
theorem orbitRel_properDirectSummand_iff {R : Type u} [CommRing R] {n : ℕ}
    (M₁ M₂ : ProperDirectSummand R (Fin n → R)) :
    MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin n) R)
        (ProperDirectSummand R (Fin n → R)) M₁ M₂ ↔
      Nonempty (M₁.1 ≃ₗ[R] M₂.1) ∧
        Nonempty (((Fin n → R) ⧸ M₁.1) ≃ₗ[R] ((Fin n → R) ⧸ M₂.1)) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    let e := glModuleLinearEquiv n g
    have hmap : M₂.1.map e.toLinearMap = M₁.1 := congrArg Subtype.val hg
    have eSub : M₂.1 ≃ₗ[R] M₁.1 := (e.submoduleMap M₂.1).trans (LinearEquiv.ofEq _ _ hmap)
    rcases M₂.isDirectSummand with ⟨Q₂, hQ₂⟩
    have hQ₁ : IsCompl M₁.1 (Q₂.map e.toLinearMap) :=
      hmap ▸ (Submodule.orderIsoMapComap e).isCompl_iff.mp hQ₂
    have eQuot : ((Fin n → R) ⧸ M₂.1) ≃ₗ[R] ((Fin n → R) ⧸ M₁.1) :=
      (M₂.1.quotientEquivOfIsCompl Q₂ hQ₂).trans
        ((e.submoduleMap Q₂).trans (M₁.1.quotientEquivOfIsCompl _ hQ₁).symm)
    exact ⟨⟨eSub.symm⟩, ⟨eQuot.symm⟩⟩
  · rintro ⟨⟨α⟩, ⟨β⟩⟩
    rcases M₁.isDirectSummand with ⟨Q₁, hQ₁⟩
    rcases M₂.isDirectSummand with ⟨Q₂, hQ₂⟩
    let γ : Q₂ ≃ₗ[R] Q₁ :=
      (M₂.1.quotientEquivOfIsCompl Q₂ hQ₂).symm.trans
        (β.symm.trans (M₁.1.quotientEquivOfIsCompl Q₁ hQ₁))
    let Φ : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
      (Submodule.prodEquivOfIsCompl M₂.1 Q₂ hQ₂).symm.trans
        ((α.symm.prodCongr γ).trans (Submodule.prodEquivOfIsCompl M₁.1 Q₁ hQ₁))
    let g : Matrix.GeneralLinearGroup (Fin n) R :=
      Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv Φ)
    have hg_eq : glModuleLinearEquiv n g = Φ := by
      ext v i
      change (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv v i = Φ v i
      rw [MulEquiv.apply_symm_apply]
      rfl
    refine ⟨g, ProperDirectSummand.ext ?_⟩
    change M₂.1.map (glModuleLinearEquiv n g).toLinearMap = M₁.1
    rw [hg_eq]
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hsymm : (Submodule.prodEquivOfIsCompl M₂.1 Q₂ hQ₂).symm y = (⟨y, hy⟩, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left M₂.1 Q₂ hQ₂ ⟨y, hy⟩
      have hΦy : Φ y = (α.symm ⟨y, hy⟩ : Fin n → R) := by
        change Submodule.prodEquivOfIsCompl M₁.1 Q₁ hQ₁
          ((α.symm.prodCongr γ) ((Submodule.prodEquivOfIsCompl M₂.1 Q₂ hQ₂).symm y)) = _
        rw [hsymm]
        simp [LinearEquiv.prodCongr_apply]
      exact hΦy.symm ▸ (α.symm ⟨y, hy⟩).2
    · intro hx
      let y : M₂.1 := α ⟨x, hx⟩
      refine ⟨y.1, y.2, ?_⟩
      have hsymm : (Submodule.prodEquivOfIsCompl M₂.1 Q₂ hQ₂).symm y.1 = (y, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left M₂.1 Q₂ hQ₂ y
      change Submodule.prodEquivOfIsCompl M₁.1 Q₁ hQ₁
        ((α.symm.prodCongr γ) ((Submodule.prodEquivOfIsCompl M₂.1 Q₂ hQ₂).symm y.1)) = x
      rw [hsymm]
      simp [LinearEquiv.prodCongr_apply, y]

/-- Orbit characterization on `FixedRankSummand R F (Fin n → R) k`
(`\label{thm:qfg-orbit-iff-module-and-quotient-iso}`). -/
theorem orbitRel_fixedRankSummand_iff {R : Type u} [CommRing R]
    {F : Type v} [Field F] [Algebra R F] {n k : ℕ}
    (M₁ M₂ : FixedRankSummand R F (Fin n → R) k) :
    MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin n) R)
        (FixedRankSummand R F (Fin n → R) k) M₁ M₂ ↔
      Nonempty (M₁.1.1 ≃ₗ[R] M₂.1.1) ∧
        Nonempty (((Fin n → R) ⧸ M₁.1.1) ≃ₗ[R] ((Fin n → R) ⧸ M₂.1.1)) := by
  rw [← orbitRel_properDirectSummand_iff M₁.1 M₂.1,
    MulAction.orbitRel_apply, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, congrArg Subtype.val hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨g, FixedRankSummand.ext hg⟩⟩

private noncomputable def tensorIdealFractionEquiv {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (I : (Ideal R)⁰) :
    (F ⊗[R] (I : Ideal R)) ≃ₗ[F] F :=
  let hex := (I : Ideal R).ne_bot_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp I.2)
  let a : R := hex.choose
  have haI : a ∈ (I : Ideal R) := hex.choose_spec.1
  have haF : algebraMap R F a ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hex.choose_spec.2)
  let fwd : (F ⊗[R] (I : Ideal R)) →ₗ[F] F :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c ↦ c • ((Algebra.linearMap R F).comp (I : Ideal R).subtype)
        map_add' := fun _ _ ↦ by
          ext x
          simp [add_smul]
        map_smul' := fun _ _ ↦ by
          ext x
          simp [mul_smul] }
  let bwd : F →ₗ[F] (F ⊗[R] (I : Ideal R)) :=
    { toFun := fun c ↦ (c * (algebraMap R F a)⁻¹) ⊗ₜ[R] ⟨a, haI⟩
      map_add' := fun c₁ c₂ ↦ by rw [add_mul, TensorProduct.add_tmul]
      map_smul' := fun k c ↦ by
        rw [RingHom.id_apply, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_assoc] }
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun c ↦ by
      change (c * (algebraMap R F a)⁻¹) * algebraMap R F a = c
      rw [mul_assoc, inv_mul_cancel₀ haF, mul_one])
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        change (c * algebraMap R F x.1 * (algebraMap R F a)⁻¹) ⊗ₜ[R] (⟨a, haI⟩ : (I : Ideal R)) =
          c ⊗ₜ[R] x
        have hsc : c * algebraMap R F x.1 * (algebraMap R F a)⁻¹ =
            x.1 • (c * (algebraMap R F a)⁻¹) := by
          rw [Algebra.smul_def]
          ring
        have hidl : x.1 • (⟨a, haI⟩ : (I : Ideal R)) = a • x := Subtype.ext (mul_comm x.1 a)
        have hcan : algebraMap R F a * (c * (algebraMap R F a)⁻¹) = c := by
          rw [mul_comm (algebraMap R F a), mul_assoc, inv_mul_cancel₀ haF, mul_one]
        rw [hsc, TensorProduct.smul_tmul, hidl, ← TensorProduct.smul_tmul, Algebra.smul_def, hcan]
      | add u v hu hv => rw [map_add, map_add, hu, hv])

private lemma finrank_tensor_eq_projectiveRank {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    Module.finrank F (F ⊗[R] P) = projectiveRank R P := by
  rcases Nat.eq_zero_or_pos (projectiveRank R P) with h0 | hpos
  · have _ : Subsingleton (FractionRing R ⊗[R] P) :=
      Module.finrank_zero_iff.mp ((projectiveRank_def R P).symm.trans h0)
    have _ : Module.IsTorsionFree R P := isTorsionFree_of_projective R P
    have _ : Subsingleton P :=
      (injective_tensorProduct_mk_of_isTorsionFree R (FractionRing R) P).subsingleton
    have _ : Subsingleton (F ⊗[R] P) := by
      refine ⟨fun x y ↦ ?_⟩
      suffices ∀ z : F ⊗[R] P, z = 0 by rw [this x, this y]
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c p => rw [Subsingleton.elim p 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [h0]
    exact Module.finrank_zero_of_subsingleton
  · let m : ℕ := projectiveRank R P - 1
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (moduleSteinitzClass R P)
    obtain ⟨e⟩ := (nonempty_linearEquiv_iff_rank_and_steinitzClass
      P (steinitzModelObj R m I).obj).mpr
      ⟨by
        rw [projectiveRank_steinitzModelObj]
        omega,
       by rw [moduleSteinitzClass_steinitzModelObj, hI]⟩
    have _ : Module.Finite R (I : Ideal R) := Module.IsNoetherian.finite R (I : Ideal R)
    have _ : FiniteDimensional F (F ⊗[R] (Fin m → R)) :=
      finiteDimensional_tensorProduct_of_finite R F (Fin m → R)
    have _ : FiniteDimensional F (F ⊗[R] (I : Ideal R)) :=
      finiteDimensional_tensorProduct_of_finite R F (I : Ideal R)
    have heq : Module.finrank F (F ⊗[R] P) =
        Module.finrank F ((F ⊗[R] (Fin m → R)) × (F ⊗[R] (I : Ideal R))) :=
      ((baseChangeLinearEquiv F e).trans
        (TensorProduct.prodRight R F F (Fin m → R) (I : Ideal R))).finrank_eq
    rw [heq, Module.finrank_prod, (tensorFinFunLinearEquiv R F m).finrank_eq,
      Module.finrank_fin_fun, (tensorIdealFractionEquiv F I).finrank_eq, Module.finrank_self]
    omega

scoped instance instModuleFinite_properDirectSummand {R : Type u} [CommRing R]
    [IsDedekindDomain R] {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P]
    (M : ProperDirectSummand R P) : Module.Finite R M.1 :=
  Module.IsNoetherian.finite R M.1

scoped instance instModuleProjective_properDirectSummand {R : Type u} [CommRing R]
    [IsDedekindDomain R] {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] (M : ProperDirectSummand R P) : Module.Projective R M.1 := by
  have _ : Module.IsTorsionFree R P := isTorsionFree_of_projective R P
  have _ : Module.IsTorsionFree R M.1 :=
    Function.Injective.moduleIsTorsionFree M.1.subtype M.1.injective_subtype M.1.subtype.map_smul
  exact Module.projective_of_finite_of_isTorsionFree R

scoped instance instModuleFinite_quotient_properDirectSummand {R : Type u} [CommRing R]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P]
    (M : ProperDirectSummand R P) : Module.Finite R (P ⧸ M.1) :=
  Module.Finite.of_surjective M.1.mkQ (Submodule.mkQ_surjective M.1)

scoped instance instModuleProjective_quotient_properDirectSummand {R : Type u} [CommRing R]
    [IsDedekindDomain R] {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] (M : ProperDirectSummand R P) : Module.Projective R (P ⧸ M.1) := by
  have _ : Module.IsTorsionFree R (P ⧸ M.1) :=
    (isDirectSummandSubmodule_iff_isTorsionFree_quotient M.1).mp M.isDirectSummand
  exact Module.projective_of_finite_of_isTorsionFree R

/-- `projectiveRank R M.1 = summandRank R F P M` over any fraction field `F`
(`\label{thm:qfg-orbit-iff-module-and-quotient-iso}`). -/
theorem projectiveRank_eq_summandRank {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (M : ProperDirectSummand R P) : projectiveRank R M.1 = summandRank R F P M :=
  (finrank_tensor_eq_projectiveRank F M.1).symm

/-- Splitting equivalence `(M.1 × (P ⧸ M.1)) ≃ₗ[R] P` for `M : ProperDirectSummand R P`. -/
noncomputable def summandProdQuotientLinearEquiv {R : Type u} [Ring R]
    {P : Type w} [AddCommGroup P] [Module R P] (M : ProperDirectSummand R P) :
    (M.1 × (P ⧸ M.1)) ≃ₗ[R] P :=
  let hQ := Classical.choose_spec M.isDirectSummand
  ((LinearEquiv.refl R M.1).prodCongr (M.1.quotientEquivOfIsCompl _ hQ)).trans
    (Submodule.prodEquivOfIsCompl M.1 _ hQ)

theorem projectiveRank_quotient_fin_fun {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (M : ProperDirectSummand R (Fin n → R)) :
    projectiveRank R ((Fin n → R) ⧸ M.1) = n - summandRank R F (Fin n → R) M := by
  have hsum : projectiveRank R M.1 + projectiveRank R ((Fin n → R) ⧸ M.1) = n := by
    rw [← projectiveRank_prod,
      projectiveRank_congr (summandProdQuotientLinearEquiv M), projectiveRank_fin_fun]
  rw [projectiveRank_eq_summandRank F M] at hsum
  omega

/-- Steinitz class product relation `moduleSteinitzClass M * moduleSteinitzClass (R^n ⧸ M) = 1`
(`\label{thm:qfg-steinitz-orbit-classgroup-bijection}`). -/
theorem moduleSteinitzClass_mul_quotient_eq_one {R : Type u} [CommRing R] [IsDedekindDomain R]
    {n : ℕ} (M : ProperDirectSummand R (Fin n → R)) :
    moduleSteinitzClass R M.1 * moduleSteinitzClass R ((Fin n → R) ⧸ M.1) = 1 := by
  rw [← moduleSteinitzClass_prod,
    moduleSteinitzClass_congr (summandProdQuotientLinearEquiv M),
    moduleSteinitzClass_fin_fun]

theorem moduleSteinitzClass_quotient_eq_inv {R : Type u} [CommRing R] [IsDedekindDomain R]
    {n : ℕ} (M : ProperDirectSummand R (Fin n → R)) :
    moduleSteinitzClass R ((Fin n → R) ⧸ M.1) = (moduleSteinitzClass R M.1)⁻¹ :=
  eq_inv_of_mul_eq_one_right (moduleSteinitzClass_mul_quotient_eq_one M)

/-- Invariant map from the `GL_n(R)`-orbit quotient of `FixedRankSummand R F (Fin n → R) k` into
`RankProjectiveIsoClass R k × RankProjectiveIsoClass R (n - k)`
(`\label{thm:qfg-orbit-iff-module-and-quotient-iso}`). -/
noncomputable def fixedRankOrbitToIsoPair
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (n k : ℕ) :
    MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) R)
        (FixedRankSummand R F (Fin n → R) k) →
      RankProjectiveIsoClass R k × RankProjectiveIsoClass R (n - k) :=
  Quotient.lift
    (fun M ↦
      (Quotient.mk (rankProjectiveSetoid R k)
          ⟨⟨ModuleCat.of R M.1.1,
              TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩,
            (projectiveRank_eq_summandRank F M.1).trans M.2⟩,
        Quotient.mk (rankProjectiveSetoid R (n - k))
          ⟨⟨ModuleCat.of R ((Fin n → R) ⧸ M.1.1),
              TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩,
            (projectiveRank_quotient_fin_fun F M.1).trans (congrArg (n - ·) M.2)⟩))
    (fun M₁ M₂ hrel ↦ by
      obtain ⟨hM, hQ⟩ := (orbitRel_fixedRankSummand_iff M₁ M₂).mp hrel
      exact Prod.ext (Quotient.sound hM) (Quotient.sound hQ))

/-- **Injectivity of `fixedRankOrbitToIsoPair`**
(`\label{thm:qfg-orbit-iff-module-and-quotient-iso}`). -/
theorem fixedRankOrbitToIsoPair_injective
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (n k : ℕ) :
    Function.Injective (fixedRankOrbitToIsoPair R F n k) := by
  intro q₁ q₂ hpair
  induction q₁ using Quotient.inductionOn with
  | h M₁ =>
    induction q₂ using Quotient.inductionOn with
    | h M₂ =>
      exact Quotient.sound ((orbitRel_fixedRankSummand_iff M₁ M₂).mpr
        ⟨Quotient.exact (congrArg Prod.fst hpair), Quotient.exact (congrArg Prod.snd hpair)⟩)

theorem summandRank_bounds_fin_fun {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (M : ProperDirectSummand R (Fin n → R)) :
    1 ≤ summandRank R F (Fin n → R) M ∧ summandRank R F (Fin n → R) M < n := by
  refine ⟨one_le_summandRank F M, ?_⟩
  have hlt := summandRank_lt_finrank F M
  rwa [(tensorFinFunLinearEquiv R F n).finrank_eq, Module.finrank_fin_fun] at hlt

theorem isEmpty_fixedRankSummand_of_out_of_bounds
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F] {n k : ℕ}
    (hout : k = 0 ∨ n ≤ k) : IsEmpty (FixedRankSummand R F (Fin n → R) k) := by
  refine ⟨fun M ↦ ?_⟩
  have hb := summandRank_bounds_fin_fun F M.1
  have heq := M.2
  omega

/-- Splitting isomorphism `((R^{k-1} × I) × (R^{n-k-1} × J)) ≃ₗ[R] (Fin n → R)` realizing
Steinitz class `c` (`\label{thm:qfg-steinitz-orbit-classgroup-bijection}`). -/
noncomputable def steinitzPairToFinFunLinearEquiv
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n) (c : ClassGroup R) :
    ((steinitzModelObj R (k - 1) (Function.surjInv ClassGroup.mk0_surjective c)).obj ×
      (steinitzModelObj R (n - k - 1) (Function.surjInv ClassGroup.mk0_surjective c⁻¹)).obj) ≃ₗ[R]
      (Fin n → R) := by
  let I : (Ideal R)⁰ := Function.surjInv ClassGroup.mk0_surjective c
  let J : (Ideal R)⁰ := Function.surjInv ClassGroup.mk0_surjective c⁻¹
  have hI : ClassGroup.mk0 I = c := Function.surjInv_eq ClassGroup.mk0_surjective c
  have hJ : ClassGroup.mk0 J = c⁻¹ := Function.surjInv_eq ClassGroup.mk0_surjective c⁻¹
  have hrk : projectiveRank R ((steinitzModelObj R (k - 1) I).obj ×
      (steinitzModelObj R (n - k - 1) J).obj) = projectiveRank R (Fin n → R) := by
    rw [projectiveRank_prod, projectiveRank_steinitzModelObj, projectiveRank_steinitzModelObj,
      projectiveRank_fin_fun]
    omega
  have hcls : moduleSteinitzClass R ((steinitzModelObj R (k - 1) I).obj ×
      (steinitzModelObj R (n - k - 1) J).obj) = moduleSteinitzClass R (Fin n → R) := by
    rw [moduleSteinitzClass_prod, moduleSteinitzClass_steinitzModelObj,
      moduleSteinitzClass_steinitzModelObj, hI, hJ, mul_inv_cancel, moduleSteinitzClass_fin_fun]
  exact Classical.choice ((nonempty_linearEquiv_iff_rank_and_steinitzClass _ _).mpr ⟨hrk, hcls⟩)

/-- Explicit realization of a rank-`k` proper direct summand of `Fin n → R` (`1 ≤ k < n`) with
prescribed Steinitz class `c` (`\label{thm:qfg-steinitz-orbit-classgroup-bijection}`). -/
noncomputable def realizeFixedRankSummand
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n) (c : ClassGroup R) :
    FixedRankSummand R F (Fin n → R) k := by
  let I : (Ideal R)⁰ := Function.surjInv ClassGroup.mk0_surjective c
  let J : (Ideal R)⁰ := Function.surjInv ClassGroup.mk0_surjective c⁻¹
  let P₁ := (steinitzModelObj R (k - 1) I).obj
  let P₂ := (steinitzModelObj R (n - k - 1) J).obj
  let e := steinitzPairToFinFunLinearEquiv R hk₁ hk₂ c
  let Msub : Submodule R (Fin n → R) := (LinearMap.range (LinearMap.inl R P₁ P₂)).map e.toLinearMap
  have hds : IsDirectSummandSubmodule Msub :=
    IsDirectSummandSubmodule.map_linearEquiv e
      ⟨LinearMap.range (LinearMap.inr R P₁ P₂), LinearMap.isCompl_range_inl_inr⟩
  let eM : P₁ ≃ₗ[R] Msub :=
    (LinearEquiv.ofInjective (LinearMap.inl R P₁ P₂)
      (fun _ _ hab ↦ congrArg Prod.fst hab)).trans (e.submoduleMap _)
  have hrkM : projectiveRank R Msub = k := by
    rw [← projectiveRank_congr eM, projectiveRank_steinitzModelObj]
    omega
  have hne_bot : Msub ≠ ⊥ := fun hbot ↦ by
    have h0 : projectiveRank R Msub = 0 := by
      have _ : Subsingleton Msub := hbot ▸ inferInstance
      have _ : Subsingleton (FractionRing R ⊗[R] Msub) := by
        refine ⟨fun x y ↦ ?_⟩
        suffices ∀ z : FractionRing R ⊗[R] Msub, z = 0 by rw [this x, this y]
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
        | add u v hu hv => rw [hu, hv, add_zero]
      rw [projectiveRank_def]
      exact Module.finrank_zero_of_subsingleton
    omega
  have hne_top : Msub ≠ ⊤ := fun htop ↦ by
    have hn : projectiveRank R Msub = n := by
      rw [projectiveRank_congr ((LinearEquiv.ofEq Msub ⊤ htop).trans Submodule.topEquiv),
        projectiveRank_fin_fun]
    omega
  exact ⟨⟨Msub, ⟨hds, hne_bot, hne_top⟩⟩,
    (projectiveRank_eq_summandRank F ⟨Msub, ⟨hds, hne_bot, hne_top⟩⟩).symm.trans hrkM⟩

@[simp]
theorem moduleSteinitzClass_realizeFixedRankSummand
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n) (c : ClassGroup R) :
    moduleSteinitzClass R (realizeFixedRankSummand R F hk₁ hk₂ c).1.1 = c := by
  let I : (Ideal R)⁰ := Function.surjInv ClassGroup.mk0_surjective c
  let J : (Ideal R)⁰ := Function.surjInv ClassGroup.mk0_surjective c⁻¹
  let P₁ := (steinitzModelObj R (k - 1) I).obj
  let P₂ := (steinitzModelObj R (n - k - 1) J).obj
  let e := steinitzPairToFinFunLinearEquiv R hk₁ hk₂ c
  let eM : P₁ ≃ₗ[R] (realizeFixedRankSummand R F hk₁ hk₂ c).1.1 :=
    (LinearEquiv.ofInjective (LinearMap.inl R P₁ P₂)
      (fun _ _ hab ↦ congrArg Prod.fst hab)).trans
      (e.submoduleMap (LinearMap.range (LinearMap.inl R P₁ P₂)))
  rw [← moduleSteinitzClass_congr eM, moduleSteinitzClass_steinitzModelObj]
  exact Function.surjInv_eq ClassGroup.mk0_surjective c

/-- Over a Dedekind domain `R`, two rank-`k` direct summands of `Fin n → R` lie in the same
`GL_n(R)`-orbit iff they have the same Steinitz class
(`\label{thm:qfg-steinitz-orbit-classgroup-bijection}`). -/
theorem orbitRel_fixedRankSummand_iff_steinitzClass
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F] {n k : ℕ}
    (M₁ M₂ : FixedRankSummand R F (Fin n → R) k) :
    MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin n) R)
        (FixedRankSummand R F (Fin n → R) k) M₁ M₂ ↔
      moduleSteinitzClass R M₁.1.1 = moduleSteinitzClass R M₂.1.1 := by
  rw [orbitRel_fixedRankSummand_iff,
    nonempty_linearEquiv_iff_rank_and_steinitzClass M₁.1.1 M₂.1.1,
    nonempty_linearEquiv_iff_rank_and_steinitzClass ((Fin n → R) ⧸ M₁.1.1) ((Fin n → R) ⧸ M₂.1.1)]
  refine ⟨fun h ↦ h.1.2, fun hcls ↦ ⟨⟨?_, hcls⟩, ⟨?_, ?_⟩⟩⟩
  · rw [projectiveRank_eq_summandRank F M₁.1, projectiveRank_eq_summandRank F M₂.1, M₁.2, M₂.2]
  · rw [projectiveRank_quotient_fin_fun F M₁.1, projectiveRank_quotient_fin_fun F M₂.1, M₁.2, M₂.2]
  · rw [moduleSteinitzClass_quotient_eq_inv M₁.1, moduleSteinitzClass_quotient_eq_inv M₂.1, hcls]

/-- **Steinitz–Quillen Class-Group Bijection**: for any Dedekind domain `R` with fraction field
`F` and `1 ≤ k < n`, `GL_n(R) \ FixedRankSummand R F (Fin n → R) k ≃ ClassGroup R`
(`\label{thm:qfg-steinitz-orbit-classgroup-bijection}`). -/
noncomputable def fixedRankOrbitEquivClassGroup
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n) :
    MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) R)
        (FixedRankSummand R F (Fin n → R) k) ≃
      ClassGroup R where
  toFun := Quotient.lift (fun M ↦ moduleSteinitzClass R M.1.1) fun M₁ M₂ hrel ↦
    (orbitRel_fixedRankSummand_iff_steinitzClass M₁ M₂).mp hrel
  invFun c := Quotient.mk _ (realizeFixedRankSummand R F hk₁ hk₂ c)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h M =>
      exact Quotient.sound ((orbitRel_fixedRankSummand_iff_steinitzClass _ M).mpr
        (moduleSteinitzClass_realizeFixedRankSummand F hk₁ hk₂ (moduleSteinitzClass R M.1.1)))
  right_inv c := moduleSteinitzClass_realizeFixedRankSummand F hk₁ hk₂ c

@[simp]
theorem fixedRankOrbitEquivClassGroup_mk
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F]
    {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n) (M : FixedRankSummand R F (Fin n → R) k) :
    fixedRankOrbitEquivClassGroup R F hk₁ hk₂ (Quotient.mk _ M) =
      moduleSteinitzClass R M.1.1 := rfl

theorem orbitRel_properDirectSummand_iff_rank_and_steinitzClass
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (M₁ M₂ : ProperDirectSummand R (Fin n → R)) :
    MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin n) R)
        (ProperDirectSummand R (Fin n → R)) M₁ M₂ ↔
      summandRank R F (Fin n → R) M₁ = summandRank R F (Fin n → R) M₂ ∧
        moduleSteinitzClass R M₁.1 = moduleSteinitzClass R M₂.1 := by
  rw [orbitRel_properDirectSummand_iff,
    nonempty_linearEquiv_iff_rank_and_steinitzClass M₁.1 M₂.1,
    nonempty_linearEquiv_iff_rank_and_steinitzClass ((Fin n → R) ⧸ M₁.1) ((Fin n → R) ⧸ M₂.1),
    projectiveRank_eq_summandRank F M₁, projectiveRank_eq_summandRank F M₂,
    projectiveRank_quotient_fin_fun F M₁, projectiveRank_quotient_fin_fun F M₂,
    moduleSteinitzClass_quotient_eq_inv M₁, moduleSteinitzClass_quotient_eq_inv M₂]
  exact ⟨fun h ↦ h.1,
    fun ⟨hrk, hcls⟩ ↦ ⟨⟨hrk, hcls⟩, ⟨congrArg (n - ·) hrk, congrArg Inv.inv hcls⟩⟩⟩

/-- Canonical bijection `GL_n(R) \ ProperDirectSummand R (Fin n → R) ≃ Fin (n - 1) × ClassGroup R`
(`\label{thm:qfg-steinitz-orbit-classgroup-bijection}`). -/
noncomputable def properDirectSummandOrbitEquiv
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (n : ℕ) :
    MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) R)
        (ProperDirectSummand R (Fin n → R)) ≃
      Fin (n - 1) × ClassGroup R where
  toFun := Quotient.lift
    (fun M ↦
      let hb := summandRank_bounds_fin_fun F M
      (⟨summandRank R F (Fin n → R) M - 1, by omega⟩, moduleSteinitzClass R M.1))
    (fun M₁ M₂ hrel ↦ by
      obtain ⟨hrk, hcls⟩ :=
        (orbitRel_properDirectSummand_iff_rank_and_steinitzClass F M₁ M₂).mp hrel
      exact Prod.ext (Fin.ext (congrArg (· - 1) hrk)) hcls)
  invFun jc :=
    Quotient.mk _
      (realizeFixedRankSummand R F (k := jc.1.val + 1) (by omega)
        (by
          have hj := jc.1.isLt
          omega) jc.2).1
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h M =>
      have hb := summandRank_bounds_fin_fun F M
      have hk₁ : 1 ≤ (summandRank R F (Fin n → R) M - 1) + 1 := by omega
      have hk₂ : (summandRank R F (Fin n → R) M - 1) + 1 < n := by omega
      let S := realizeFixedRankSummand R F hk₁ hk₂ (moduleSteinitzClass R M.1)
      exact Quotient.sound ((orbitRel_properDirectSummand_iff_rank_and_steinitzClass F S.1 M).mpr
        ⟨S.2.trans (by omega),
          moduleSteinitzClass_realizeFixedRankSummand F hk₁ hk₂ (moduleSteinitzClass R M.1)⟩)
  right_inv := fun ⟨j, c⟩ ↦ by
    have hj := j.isLt
    have hk₁ : 1 ≤ j.val + 1 := by omega
    have hk₂ : j.val + 1 < n := by omega
    refine Prod.ext (Fin.ext ?_) (moduleSteinitzClass_realizeFixedRankSummand F hk₁ hk₂ c)
    change summandRank R F (Fin n → R) (realizeFixedRankSummand R F hk₁ hk₂ c).1 - 1 = j.val
    rw [(realizeFixedRankSummand R F hk₁ hk₂ c).2]
    omega

/-- Canonical bijection `GL_n(R) \ RankBoundedSummand R F (Fin n → R) k ≃
Fin (min k (n - 1)) × ClassGroup R` (`\label{thm:qfg-steinitz-orbit-classgroup-bijection}`). -/
noncomputable def rankBoundedSummandOrbitEquiv
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (n k : ℕ) :
    MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) R)
        (RankBoundedSummand R F (Fin n → R) k) ≃
      Fin (min k (n - 1)) × ClassGroup R where
  toFun := Quotient.lift
    (fun M ↦
      let hb := summandRank_bounds_fin_fun F M.1
      have hle := M.2
      (⟨summandRank R F (Fin n → R) M.1 - 1, by omega⟩, moduleSteinitzClass R M.1.1))
    (fun M₁ M₂ hrel ↦ by
      have hrel' : MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin n) R)
          (ProperDirectSummand R (Fin n → R)) M₁.1 M₂.1 := by
        rcases hrel with ⟨g, hg⟩
        exact ⟨g, congrArg Subtype.val hg⟩
      obtain ⟨hrk, hcls⟩ :=
        (orbitRel_properDirectSummand_iff_rank_and_steinitzClass F M₁.1 M₂.1).mp hrel'
      exact Prod.ext (Fin.ext (congrArg (· - 1) hrk)) hcls)
  invFun jc :=
    have hj := jc.1.isLt
    have hk₁ : 1 ≤ jc.1.val + 1 := by omega
    have hk₂ : jc.1.val + 1 < n := by omega
    have hkle : jc.1.val + 1 ≤ k := by omega
    let S := realizeFixedRankSummand R F hk₁ hk₂ jc.2
    Quotient.mk _ ⟨S.1, S.2.le.trans hkle⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h M =>
      apply Quotient.sound
      have hb := summandRank_bounds_fin_fun F M.1
      have hk₁ : 1 ≤ (summandRank R F (Fin n → R) M.1 - 1) + 1 := by omega
      have hk₂ : (summandRank R F (Fin n → R) M.1 - 1) + 1 < n := by omega
      let S := realizeFixedRankSummand R F hk₁ hk₂ (moduleSteinitzClass R M.1.1)
      have hrelP : MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin n) R)
          (ProperDirectSummand R (Fin n → R)) S.1 M.1 :=
        (orbitRel_properDirectSummand_iff_rank_and_steinitzClass F S.1 M.1).mpr
          ⟨S.2.trans (by omega),
            moduleSteinitzClass_realizeFixedRankSummand F hk₁ hk₂ (moduleSteinitzClass R M.1.1)⟩
      rcases hrelP with ⟨g, hg⟩
      exact ⟨g, RankBoundedSummand.ext hg⟩
  right_inv := fun ⟨j, c⟩ ↦ by
    have hj := j.isLt
    have hk₁ : 1 ≤ j.val + 1 := by omega
    have hk₂ : j.val + 1 < n := by omega
    refine Prod.ext (Fin.ext ?_) (moduleSteinitzClass_realizeFixedRankSummand F hk₁ hk₂ c)
    change summandRank R F (Fin n → R) (realizeFixedRankSummand R F hk₁ hk₂ c).1 - 1 = j.val
    rw [(realizeFixedRankSummand R F hk₁ hk₂ c).2]
    omega

/-- **Transitivity over Principal Ideal Domains**: over any PID `R`, `GL_n(R)` acts transitively
on `FixedRankSummand R F (Fin n → R) k` (`\label{thm:qfg-steinitz-orbit-classgroup-bijection}`). -/
theorem isPretransitive_gl_fixedRankSummand_of_pid
    (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (n k : ℕ) :
    MulAction.IsPretransitive (Matrix.GeneralLinearGroup (Fin n) R)
      (FixedRankSummand R F (Fin n → R) k) := by
  refine ⟨fun M₁ M₂ ↦ ?_⟩
  have hsub : Subsingleton (ClassGroup R) := by
    refine ⟨fun c₁ c₂ ↦ ?_⟩
    obtain ⟨I₁, rfl⟩ := ClassGroup.mk0_surjective c₁
    obtain ⟨I₂, rfl⟩ := ClassGroup.mk0_surjective c₂
    have h₁ : ClassGroup.mk0 I₁ = 1 := by
      rw [ClassGroup.mk0_eq_one_iff]
      exact IsPrincipalIdealRing.principal (I₁ : Ideal R)
    have h₂ : ClassGroup.mk0 I₂ = 1 := by
      rw [ClassGroup.mk0_eq_one_iff]
      exact IsPrincipalIdealRing.principal (I₂ : Ideal R)
    exact h₁.trans h₂.symm
  exact (orbitRel_fixedRankSummand_iff_steinitzClass M₂ M₁).mpr (Subsingleton.elim _ _)

/-! ### 3. Concrete Integral & Quadratic Summand-Orbit Witnesses -/

/-- Coordinate equivalence `(ℤ × ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)`
(`\label{prop:qfg-steinitz-orbit-witnesses}`). -/
def intPairEquivFinTwo : (ℤ × ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  map_add' _ _ := by
    ext i
    fin_cases i
    · rfl
    · rfl
  map_smul' _ _ := by
    ext i
    fin_cases i
    · rfl
    · rfl
  left_inv _ := rfl
  right_inv _ := by
    ext i
    fin_cases i
    · rfl
    · rfl

/-- First concrete producer in `FixedRankSummand ℤ ℚ (Fin 2 → ℤ) 1`: axis `ℤ e_0`
(`\label{prop:qfg-steinitz-orbit-witnesses}`). -/
def intCoordZeroFixedSummand : FixedRankSummand ℤ ℚ (Fin 2 → ℤ) 1 :=
  ⟨ProperDirectSummand.mapLinearEquiv intPairEquivFinTwo intFstSummand,
    (summandRank_mapLinearEquiv ℚ intPairEquivFinTwo intFstSummand).trans
      summandRank_intFstSummand⟩

/-- Second concrete producer in `FixedRankSummand ℤ ℚ (Fin 2 → ℤ) 1`: axis `ℤ e_1`
(`\label{prop:qfg-steinitz-orbit-witnesses}`). -/
def intCoordOneFixedSummand : FixedRankSummand ℤ ℚ (Fin 2 → ℤ) 1 :=
  ⟨ProperDirectSummand.mapLinearEquiv intPairEquivFinTwo intSndSummand,
    (summandRank_mapLinearEquiv ℚ intPairEquivFinTwo intSndSummand).trans
      summandRank_intSndSummand⟩

/-- Third concrete producer in `FixedRankSummand ℤ ℚ (Fin 2 → ℤ) 1`: diagonal `ℤ(e_0 + e_1)`
(`\label{prop:qfg-steinitz-orbit-witnesses}`). -/
def intDiagFixedSummand : FixedRankSummand ℤ ℚ (Fin 2 → ℤ) 1 :=
  ⟨ProperDirectSummand.mapLinearEquiv intPairEquivFinTwo intDiagSummand, by
    rw [summandRank_mapLinearEquiv]
    let e : ℤ ≃ₗ[ℤ] intDiagSummand.1 :=
      LinearEquiv.ofInjective (LinearMap.prod (LinearMap.id : ℤ →ₗ[ℤ] ℤ) LinearMap.id)
        (fun _ _ hab ↦ congrArg Prod.fst hab)
    rw [summandRank_def, ← (baseChangeLinearEquiv ℚ e).finrank_eq,
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).finrank_eq]
    exact Module.finrank_self ℚ⟩

theorem intCoordZeroFixedSummand_ne_one :
    intCoordZeroFixedSummand ≠ intCoordOneFixedSummand := fun h ↦
  intFstSummand_ne_snd
    ((ProperDirectSummand.mapLinearEquiv intPairEquivFinTwo).injective (congrArg Subtype.val h))

theorem intDiagFixedSummand_ne_coordZero :
    intDiagFixedSummand ≠ intCoordZeroFixedSummand := fun h ↦
  intDiagSummand_ne_fst
    ((ProperDirectSummand.mapLinearEquiv intPairEquivFinTwo).injective (congrArg Subtype.val h))

/-- Free Steinitz-class `1` rank-`1` direct summand of `(𝓞(ℚ(√-5)))^2`
(`\label{prop:qfg-steinitz-orbit-witnesses}`). -/
noncomputable def sqrtNegFiveStdFixedSummand :
    FixedRankSummand (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))
      (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
      (Fin 2 → 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 1 :=
  realizeFixedRankSummand
    (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))
    (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
    (by decide) (by decide) 1

/-- Ramified non-principal rank-`1` direct summand of `(𝓞(ℚ(√-5)))^2` attached to `(2, √-5 - 1)`
(`\label{prop:qfg-steinitz-orbit-witnesses}`). -/
noncomputable def sqrtNegFiveRamifiedFixedSummand :
    FixedRankSummand (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))
      (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
      (Fin 2 → 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 1 :=
  realizeFixedRankSummand
    (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))
    (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
    (by decide) (by decide) (ClassGroup.mk0 sqrtNegFiveRamifiedIdeal)

/-- `sqrtNegFiveStdFixedSummand` and `sqrtNegFiveRamifiedFixedSummand` lie in distinct
`GL_2(𝓞(ℚ(√-5)))`-orbits (`\label{prop:qfg-steinitz-orbit-witnesses}`). -/
theorem not_orbitRel_sqrtNegFive_std_ramified :
    ¬ MulAction.orbitRel
        (Matrix.GeneralLinearGroup (Fin 2) (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)))
        (FixedRankSummand (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))
          (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
          (Fin 2 → 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 1)
        sqrtNegFiveRamifiedFixedSummand sqrtNegFiveStdFixedSummand := by
  rw [orbitRel_fixedRankSummand_iff_steinitzClass, sqrtNegFiveRamifiedFixedSummand,
    sqrtNegFiveStdFixedSummand, moduleSteinitzClass_realizeFixedRankSummand,
    moduleSteinitzClass_realizeFixedRankSummand]
  exact classGroup_mk0_sqrtNegFiveRamifiedIdeal_ne_one

/-- `GL_2(𝓞(ℚ(√-5)))` does NOT act transitively on rank-`1` direct summands of `(𝓞(ℚ(√-5)))^2`
(`\label{prop:qfg-steinitz-orbit-witnesses}`). -/
theorem not_isPretransitive_gl2_sqrtNegFive_fixedRankOne :
    ¬ MulAction.IsPretransitive
        (Matrix.GeneralLinearGroup (Fin 2) (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)))
        (FixedRankSummand (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))
          (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
          (Fin 2 → 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 1) :=
  fun _ ↦ not_orbitRel_sqrtNegFive_std_ramified
    (MulAction.exists_smul_eq _ sqrtNegFiveStdFixedSummand sqrtNegFiveRamifiedFixedSummand)

end NumberTheory.KTheory.QuillenFiniteGeneration
