/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.KostantSlice.DrinfeldSokolov

/-!
# Stationary Drinfeld--Sokolov Gauge Conjugation

This file establishes stationary Drinfeld--Sokolov gauge conjugation over `K` and defines the
canonical coordinate functionals `kostantSliceCoord` on `𝔰 = ker (ad E_pr)` along with the
stationary coordinate functions `stationaryDSCoord` and their polynomial realizations
`stationaryDSCoordPoly` of total degree at most `e_a + 1`.

## Main definitions

* `LieAlgebra.Basis.kostantSliceCoord`: the `K`-linear coordinate functional `L →ₗ[K] K`
  projecting onto `b.kostantSliceDir` along `range (ad F_pr)` and extracting the `a`-th
  coordinate in `b.kostantSliceBasis`.
* `LieAlgebra.Basis.stationaryDSGauge`, `LieAlgebra.Basis.stationaryDSSlice`: the unique
  `(X_0(x), S_0(x)) ∈ n⁺ × 𝔰` conjugating `F_pr - x - ρ^∨` to `F_pr - ρ^∨ + S_0(x)`.
* `LieAlgebra.Basis.stationaryDSCoord`: the scalar coordinate `c_a(x)` of `S_0(x)` along
  `b.kostantSliceBasis a`.
* `LieAlgebra.Basis.stationaryDSCoordPoly`: the multivariate polynomial `P_a ∈ K[x_i : i ∈ ι]`
  satisfying `c_a(∑ i, x_i h_i) = P_a(x)` and `totalDegree P_a ≤ e_a + 1`.
-/

public section

open LieAlgebra MvPolynomial
open scoped TensorProduct

namespace LieAlgebra.Basis

variable {K : Type*} {L : Type*} {ι : Type*}
  [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
  (b : LieAlgebra.Basis ι H)

/-! ### Section 1: Kostant slice coordinate functionals -/

section SliceCoord

/-- Coordinate functional `L →ₗ[K] K` extracting the `a`-th coefficient with respect to
`b.kostantSliceBasis` via the direct sum `L = range (ad F_pr) ⊕ 𝔰`. -/
noncomputable def kostantSliceCoord (a : ι) : L →ₗ[K] K :=
  (b.kostantSliceBasis.coord a).comp
    (Submodule.projectionOnto b.kostantSliceDir (LinearMap.range (ad K L b.principalF))
      b.isCompl_range_ad_principalF_kostantSliceDir.symm)

/-- On `s ∈ 𝔰`, `b.kostantSliceCoord a s` equals `b.kostantSliceBasis.coord a ⟨s, hs⟩`. -/
@[simp]
theorem kostantSliceCoord_of_mem {s : L} (hs : s ∈ b.kostantSliceDir) (a : ι) :
    b.kostantSliceCoord a s = b.kostantSliceBasis.coord a ⟨s, hs⟩ := by
  rw [kostantSliceCoord, LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left _ hs]

/-- On `b.kostantSliceBasis c`, `b.kostantSliceCoord a` evaluates to Kronecker delta. -/
theorem kostantSliceCoord_kostantSliceBasis [DecidableEq ι] (a c : ι) :
    b.kostantSliceCoord a (b.kostantSliceBasis c : L) = if c = a then 1 else 0 := by
  rw [b.kostantSliceCoord_of_mem (b.kostantSliceBasis c).2 a]
  change (b.kostantSliceBasis.repr (b.kostantSliceBasis c)) a = if c = a then 1 else 0
  rw [Module.Basis.repr_self, Finsupp.single_apply]

/-- `b.kostantSliceCoord a` vanishes on `range (ad F_pr)`. -/
@[simp]
theorem kostantSliceCoord_lie_principalF (x : L) (a : ι) :
    b.kostantSliceCoord a ⁅b.principalF, x⁆ = 0 := by
  have hmem : ⁅b.principalF, x⁆ ∈ LinearMap.range (ad K L b.principalF) := ⟨x, rfl⟩
  rw [kostantSliceCoord, LinearMap.comp_apply,
    Submodule.projectionOnto_apply_of_mem_right _ hmem, map_zero]

/-- Reconstructing an element `s ∈ 𝔰` from its `kostantSliceCoord` coordinates. -/
theorem sum_kostantSliceCoord_smul_eq {s : L} (hs : s ∈ b.kostantSliceDir) :
    ∑ a : ι, b.kostantSliceCoord a s • (b.kostantSliceBasis a : L) = s := by
  have hrep := b.kostantSliceBasis.sum_repr ⟨s, hs⟩
  have hval := congrArg (Submodule.subtype b.kostantSliceDir) hrep
  rw [map_sum] at hval
  refine Eq.trans ?_ hval
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [b.kostantSliceCoord_of_mem hs a, Module.Basis.coord_apply]
  rfl

/-- `b.kostantSliceCoord a` vanishes on every principal grade `m ≠ b.kostantExponent a`. -/
theorem kostantSliceCoord_eq_zero_of_mem_principalGrade_ne {a : ι} {m : ℤ}
    (hm : m ≠ (b.kostantExponent a : ℤ)) {u : L} (hu : u ∈ b.principalGrade m) :
    b.kostantSliceCoord a u = 0 := by
  classical
  let hcompl := b.isCompl_range_ad_principalF_kostantSliceDir.symm
  set s : L := b.kostantSliceDir.projection (LinearMap.range (ad K L b.principalF)) hcompl u
  have hs_mem : s ∈ b.kostantSliceDir := Submodule.projection_apply_mem hcompl u
  have hr_mem : u - s ∈ LinearMap.range (ad K L b.principalF) := by
    rw [← Submodule.projection_apply_eq_zero_iff hcompl, map_sub,
      Submodule.projection_apply_of_mem_left hcompl hs_mem]
    exact sub_self s
  have hs_grade : s ∈ b.principalGrade m := by
    obtain ⟨v, hv⟩ := hr_mem
    have hsum : u = ⁅b.principalF, v⁆ + s := by
      have : ⁅b.principalF, v⁆ = u - s := hv
      rw [this]; abel
    have hproj_u : b.gradeProj m u = u := b.gradeProj_of_mem_same hu
    have hr_proj : b.gradeProj m ⁅b.principalF, v⁆ ∈ LinearMap.range (ad K L b.principalF) := by
      rw [← b.sum_gradeProj v, lie_sum, map_sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      by_cases hk : -1 + k = m
      · rw [b.gradeProj_of_mem_same (by
          rw [← hk]
          exact b.lie_mem_principalGrade b.principalF_mem_principalGrade_neg_one
            (b.gradeProj_mem k v))]
        exact ⟨b.gradeProj k v, rfl⟩
      · rw [b.gradeProj_of_mem_ne hk (b.lie_mem_principalGrade
          b.principalF_mem_principalGrade_neg_one (b.gradeProj_mem k v))]
        exact Submodule.zero_mem _
    have hs_proj : b.gradeProj m s ∈ b.kostantSliceDir := by
      by_cases hm1 : 1 ≤ m
      · exact ((b.mem_kostantSliceDir_iff_gradeProj.mp hs_mem).2 m hm1).1
      · rw [(b.mem_kostantSliceDir_iff_gradeProj.mp hs_mem).1 m (by omega)]
        exact Submodule.zero_mem _
    have hdiff : s - b.gradeProj m s ∈ LinearMap.range (ad K L b.principalF) := by
      have heq : b.gradeProj m ⁅b.principalF, v⁆ + b.gradeProj m s = ⁅b.principalF, v⁆ + s := by
        rw [← map_add, ← hsum, hproj_u]
      have : s - b.gradeProj m s = b.gradeProj m ⁅b.principalF, v⁆ - ⁅b.principalF, v⁆ := by
        calc s - b.gradeProj m s
            = (⁅b.principalF, v⁆ + s) - (⁅b.principalF, v⁆ + b.gradeProj m s) := by abel
          _ = (b.gradeProj m ⁅b.principalF, v⁆ + b.gradeProj m s) -
              (⁅b.principalF, v⁆ + b.gradeProj m s) := by rw [← heq]
          _ = b.gradeProj m ⁅b.principalF, v⁆ - ⁅b.principalF, v⁆ := by abel
      rw [this]
      exact Submodule.sub_mem _ hr_proj ⟨v, rfl⟩
    have hzero : s - b.gradeProj m s = 0 :=
      Submodule.disjoint_def.mp b.isCompl_range_ad_principalF_kostantSliceDir.disjoint
        (s - b.gradeProj m s) hdiff (Submodule.sub_mem _ hs_mem hs_proj)
    rw [sub_eq_zero.mp hzero]
    exact b.gradeProj_mem m s
  have hproj : b.gradeProj (b.kostantExponent a : ℤ) s = 0 :=
    b.gradeProj_of_mem_ne hm hs_grade
  have hsum_s : b.gradeProj (b.kostantExponent a : ℤ) s =
      ∑ c : ι, if b.kostantExponent c = b.kostantExponent a then
        b.kostantSliceCoord c s • (b.kostantSliceBasis c : L) else 0 := by
    conv_lhs => rw [← b.sum_kostantSliceCoord_smul_eq hs_mem]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul]
    by_cases hca : b.kostantExponent c = b.kostantExponent a
    · simp only [hca, ↓reduceIte]
      rw [b.gradeProj_of_mem_same (by
        rw [← hca]; exact b.kostantSliceBasis_mem_principalGrade c)]
    · simp only [hca, ↓reduceIte]
      rw [b.gradeProj_of_mem_ne (by omega) (b.kostantSliceBasis_mem_principalGrade c), smul_zero]
  rw [hproj] at hsum_s
  have hval : (∑ c : ι, (if b.kostantExponent c = b.kostantExponent a then
      b.kostantSliceCoord c s else 0) • b.kostantSliceBasis c : b.kostantSliceDir) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
    refine Eq.trans ?_ hsum_s.symm
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  have hcoeff := congrArg (b.kostantSliceBasis.coord a) hval
  rw [map_sum, map_zero] at hcoeff
  have hterm : ∀ c ∈ Finset.univ,
      b.kostantSliceBasis.coord a ((if b.kostantExponent c = b.kostantExponent a then
        b.kostantSliceCoord c s else 0) • b.kostantSliceBasis c) =
      if c = a then b.kostantSliceCoord a s else 0 := by
    intro c _
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
  simp only [Finset.mem_univ, ↓reduceIte] at hcoeff
  have hus : b.kostantSliceCoord a u = b.kostantSliceCoord a s := by
    obtain ⟨v, hv⟩ := hr_mem
    have hv' : ⁅b.principalF, v⁆ = u - s := hv
    have : u = ⁅b.principalF, v⁆ + s := by rw [hv']; abel
    rw [this, map_add, b.kostantSliceCoord_lie_principalF, zero_add]
  rw [hus, hcoeff]

/-- Base-changed `A`-linear slice coordinate map `A ⊗[K] L →ₗ[A] A` extracting the `a`-th
coordinate along `1 ⊗ s_a`. -/
noncomputable def kostantSliceCoordA (A : Type*) [CommRing A] [Algebra K A] (a : ι) :
    A ⊗[K] L →ₗ[A] A :=
  ((Algebra.linearMap K A).comp (b.kostantSliceCoord a)).liftBaseChange A

@[simp]
theorem kostantSliceCoordA_tmul (A : Type*) [CommRing A] [Algebra K A] (a : ι) (r : A) (x : L) :
    b.kostantSliceCoordA A a (r ⊗ₜ[K] x) = b.kostantSliceCoord a x • r := by
  rw [kostantSliceCoordA, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
    Algebra.linearMap_apply, smul_eq_mul, mul_comm, ← Algebra.smul_def]

/-- Reconstructing `S ∈ 𝔰_A` as `∑ a, (kostantSliceCoordA A a S) ⊗ₜ s_a`. -/
theorem sum_kostantSliceCoordA_tmul_eq (A : Type*) [CommRing A] [Algebra K A]
    {S : A ⊗[K] L} (hS : S ∈ b.kostantSliceDirA A) :
    ∑ a : ι, (b.kostantSliceCoordA A a S) ⊗ₜ[K] (b.kostantSliceBasis a : L) = S := by
  rw [b.kostantSliceDirA_def A, Submodule.baseChange_eq_span] at hS
  induction hS using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    change ∑ a : ι, (b.kostantSliceCoordA A a ((1 : A) ⊗ₜ[K] s)) ⊗ₜ[K]
      (b.kostantSliceBasis a : L) = (1 : A) ⊗ₜ[K] s
    have h1 : ∀ a : ι, b.kostantSliceCoordA A a ((1 : A) ⊗ₜ[K] s) ⊗ₜ[K]
        (b.kostantSliceBasis a : L) =
        (1 : A) ⊗ₜ[K] (b.kostantSliceCoord a s • (b.kostantSliceBasis a : L)) := fun a ↦ by
      rw [b.kostantSliceCoordA_tmul, TensorProduct.smul_tmul]
    simp_rw [h1, ← TensorProduct.tmul_sum, b.sum_kostantSliceCoord_smul_eq hs]
  | zero => simp
  | add x y _ _ hx hy =>
    simp_rw [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
  | smul r x _ hx =>
    have hsmul : ∀ a : ι, (b.kostantSliceCoordA A a (r • x)) ⊗ₜ[K] (b.kostantSliceBasis a : L) =
        r • ((b.kostantSliceCoordA A a x) ⊗ₜ[K] (b.kostantSliceBasis a : L)) := fun a ↦ by
      rw [map_smul, TensorProduct.smul_tmul', smul_eq_mul]
    simp_rw [hsmul, ← Finset.smul_sum, hx]

/-- `b.kostantSliceCoordA A a` vanishes on `principalGradeA A m` for `m ≠ e_a`. -/
theorem kostantSliceCoordA_eq_zero_of_mem_principalGradeA_ne (A : Type*) [CommRing A] [Algebra K A]
    {a : ι} {m : ℤ} (hm : m ≠ (b.kostantExponent a : ℤ)) {U : A ⊗[K] L}
    (hU : U ∈ b.principalGradeA A m) :
    b.kostantSliceCoordA A a U = 0 := by
  rw [b.principalGradeA_def A, Submodule.baseChange_eq_span] at hU
  induction hU using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    change b.kostantSliceCoordA A a ((1 : A) ⊗ₜ[K] u) = 0
    rw [b.kostantSliceCoordA_tmul, b.kostantSliceCoord_eq_zero_of_mem_principalGrade_ne hm hu,
      zero_smul]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | smul r _ _ h1 => rw [map_smul, h1, smul_zero]

/-- On `U : A ⊗[K] L`, `kostantSliceCoordA A a U = kostantSliceCoordA A a (gradeProjA A e_a U)`. -/
theorem kostantSliceCoordA_eq_gradeProjA (A : Type*) [CommRing A] [Algebra K A] (a : ι)
    (U : A ⊗[K] L) :
    b.kostantSliceCoordA A a U =
      b.kostantSliceCoordA A a (b.gradeProjA A (b.kostantExponent a : ℤ) U) := by
  conv_lhs => rw [← b.sum_gradeProjA A U]
  rw [map_sum]
  have hmem : (b.kostantExponent a : ℤ) ∈ Finset.Icc (-(b.gradeBound : ℤ)) (b.gradeBound : ℤ) := by
    by_contra hnot
    have hgt : (b.gradeBound : ℤ) < |(b.kostantExponent a : ℤ)| := by
      rw [Finset.mem_Icc] at hnot
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      omega
    have h0 := b.gradeProj_eq_zero_of_gradeBound_lt hgt (b.kostantSliceBasis a : L)
    rw [b.gradeProj_of_mem_same (b.kostantSliceBasis_mem_principalGrade a)] at h0
    exact b.kostantSliceBasis.ne_zero a (Subtype.ext h0)
  rw [Finset.sum_eq_single (b.kostantExponent a : ℤ)]
  · intro m _ hm
    exact b.kostantSliceCoordA_eq_zero_of_mem_principalGradeA_ne A hm (b.gradeProjA_mem A m U)
  · intro hnot; exact absurd hmem hnot

end SliceCoord

/-! ### Section 2: General stationary Drinfeld--Sokolov gauge reduction -/

section StationaryConjugation

/-- Stationary DS auxiliary sequence over `A ⊗[K] L` for `h₀ ∈ H_A` and `y ∈ H_A ⊕ n⁺_A`. -/
noncomputable def stationaryDSPairAuxA (A : Type*) [CommRing A] [Algebra K A]
    (h₀ y : A ⊗[K] L) : ℕ → (A ⊗[K] L) × (A ⊗[K] L)
  | 0 => (b.invAdPrincipalFOne.baseChange A (h₀ - b.gradeProjA A 0 y), 0)
  | m + 1 =>
    let prev := stationaryDSPairAuxA A h₀ y m
    let W := b.gradeProjA A (m + 1 : ℤ)
      (b.expAdA A prev.1 ((1 : A) ⊗ₜ[K] b.principalF + y))
    (prev.1 + (b.dsStepLeft (m + 1 : ℤ) (by omega)).baseChange A W,
     prev.2 + (b.dsStepRight (m + 1 : ℤ) (by omega)).baseChange A W)

@[simp]
theorem stationaryDSPairAuxA_zero (A : Type*) [CommRing A] [Algebra K A] (h₀ y : A ⊗[K] L) :
    b.stationaryDSPairAuxA A h₀ y 0 =
      (b.invAdPrincipalFOne.baseChange A (h₀ - b.gradeProjA A 0 y), 0) := by
  rw [stationaryDSPairAuxA]

@[simp]
theorem stationaryDSPairAuxA_succ (A : Type*) [CommRing A] [Algebra K A] (h₀ y : A ⊗[K] L)
    (m : ℕ) :
    b.stationaryDSPairAuxA A h₀ y (m + 1) =
      let prev := b.stationaryDSPairAuxA A h₀ y m
      let W := b.gradeProjA A (m + 1 : ℤ)
        (b.expAdA A prev.1 ((1 : A) ⊗ₜ[K] b.principalF + y))
      (prev.1 + (b.dsStepLeft (m + 1 : ℤ) (by omega)).baseChange A W,
       prev.2 + (b.dsStepRight (m + 1 : ℤ) (by omega)).baseChange A W) := by
  rw [stationaryDSPairAuxA]

theorem stationaryDSPairAuxA_mem (A : Type*) [CommRing A] [Algebra K A]
    (h₀ y : A ⊗[K] L) (m : ℕ) :
    (b.stationaryDSPairAuxA A h₀ y m).1 ∈ b.posNilradicalA A ∧
      (∀ r : ℤ, (m + 1 : ℤ) < r → b.gradeProjA A r (b.stationaryDSPairAuxA A h₀ y m).1 = 0) ∧
      (b.stationaryDSPairAuxA A h₀ y m).2 ∈ b.kostantSliceDirA A ∧
      (∀ r : ℤ, (m : ℤ) < r → b.gradeProjA A r (b.stationaryDSPairAuxA A h₀ y m).2 = 0) := by
  induction m with
  | zero =>
    rw [stationaryDSPairAuxA_zero]
    have hX1 : b.invAdPrincipalFOne.baseChange A (h₀ - b.gradeProjA A 0 y) ∈
        b.principalGradeA A 1 := b.invAdPrincipalFOne_baseChange_mem A _
    have hle : b.principalGradeA A 1 ≤ b.posNilradicalA A := by
      rw [b.principalGradeA_def A, b.posNilradicalA_def A]
      exact Submodule.baseChange_mono A (b.principalGrade_le_posNilradical le_rfl)
    refine ⟨hle hX1, fun r hr ↦ ?_, Submodule.zero_mem _, fun r _ ↦ map_zero _⟩
    exact b.gradeProjA_of_mem_ne A (by omega) hX1
  | succ m ih =>
    rcases ih with ⟨ihX, ihX_supp, ihS, ihS_supp⟩
    rw [stationaryDSPairAuxA_succ]
    set prev := b.stationaryDSPairAuxA A h₀ y m
    set W := b.gradeProjA A (m + 1 : ℤ) (b.expAdA A prev.1 ((1 : A) ⊗ₜ[K] b.principalF + y))
    set dX := (b.dsStepLeft (m + 1 : ℤ) (by omega)).baseChange A W
    set dS := (b.dsStepRight (m + 1 : ℤ) (by omega)).baseChange A W
    have hdX_mem : dX ∈ b.principalGradeA A ((m + 1 : ℤ) + 1) :=
      b.dsStepLeft_baseChange_mem A (m + 1 : ℤ) (by omega) W
    have hdS_mem : dS ∈ b.kostantSliceDirA A ⊓ b.principalGradeA A (m + 1 : ℤ) :=
      b.dsStepRight_baseChange_mem A (m + 1 : ℤ) (by omega) W
    have hle : b.principalGradeA A ((m + 1 : ℤ) + 1) ≤ b.posNilradicalA A := by
      rw [b.principalGradeA_def A, b.posNilradicalA_def A]
      exact Submodule.baseChange_mono A (b.principalGrade_le_posNilradical (by omega))
    refine ⟨Submodule.add_mem _ ihX (hle hdX_mem), fun r hr ↦ ?_,
      Submodule.add_mem _ ihS hdS_mem.1, fun r hr ↦ ?_⟩
    · rw [map_add, ihX_supp r (by omega), b.gradeProjA_of_mem_ne A (by omega) hdX_mem, add_zero]
    · rw [map_add, ihS_supp r (by omega), b.gradeProjA_of_mem_ne A (by omega) hdS_mem.2, add_zero]

/-- `stationaryDSPairAuxA` at `m = gradeBound` satisfies the stationary conjugation equation. -/
theorem expAdA_stationaryDSPairAuxA (A : Type*) [CommRing A] [Algebra K A] {h₀ y : A ⊗[K] L}
    (hh₀ : h₀ ∈ cartanA (H := H) A)
    (hy : ∀ r : ℤ, r < 0 → b.gradeProjA A r y = 0) :
    b.expAdA A (b.stationaryDSPairAuxA A h₀ y b.gradeBound).1
        ((1 : A) ⊗ₜ[K] b.principalF + y) =
      (1 : A) ⊗ₜ[K] b.principalF + h₀ + (b.stationaryDSPairAuxA A h₀ y b.gradeBound).2 := by
  have hh₀_0 : h₀ ∈ b.principalGradeA A 0 := by rwa [b.principalGradeA_zero_eq A]
  have hF : (1 : A) ⊗ₜ[K] b.principalF ∈ b.principalGradeA A (-1) := by
    rw [b.principalGradeA_def A]
    exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
  have hF_supp : ∀ r : ℤ, r < -1 → b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF) = 0 :=
    fun r hr ↦ b.gradeProjA_of_mem_ne A (by omega) hF
  have h0_below : ∀ (X : A ⊗[K] L), X ∈ b.posNilradicalA A → ∀ (r : ℤ), r < 0 →
      b.gradeProjA A r (b.expAdA A X ((1 : A) ⊗ₜ[K] b.principalF + y)) =
        b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF) := by
    intro X hX r hr
    rw [b.expAdA_def A, map_sum]
    have hrange : ∀ k ∈ Finset.range (2 * b.gradeBound + 1),
        b.gradeProjA A r (((((k.factorial : K)⁻¹) • (1 : A)) •
          ((ad A (A ⊗[K] L) X) ^ k) ((1 : A) ⊗ₜ[K] b.principalF + y))) =
        if k = 0 then b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF) else 0 := by
      intro k _
      by_cases hk : k = 0
      · subst hk
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
          one_apply_eq_self, map_add, hy r hr, add_zero, ↓reduceIte]
      · simp only [hk, ↓reduceIte, map_smul, map_add]
        have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk
        rw [b.gradeProjA_ad_pow_eq_zero_of_le A hX k (-1) r hF_supp (by omega),
          b.gradeProjA_ad_pow_eq_zero_of_le A hX k 0 r hy (by omega), add_zero, smul_zero]
    rw [Finset.sum_congr rfl hrange, Finset.sum_ite_eq']
    simp [Finset.mem_range]
  have hinv : ∀ m : ℕ, ∀ r : ℤ, r ≤ (m : ℤ) →
      b.gradeProjA A r (b.expAdA A (b.stationaryDSPairAuxA A h₀ y m).1
          ((1 : A) ⊗ₜ[K] b.principalF + y)) =
        b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF + h₀ +
          (b.stationaryDSPairAuxA A h₀ y m).2) := by
    intro m
    induction m with
    | zero =>
      intro r hr
      rcases lt_or_eq_of_le hr with hr0 | rfl
      · rw [h0_below _ (b.stationaryDSPairAuxA_mem A h₀ y 0).1 r hr0, stationaryDSPairAuxA_zero,
          add_zero, map_add, b.gradeProjA_of_mem_ne A (by omega) hh₀_0, add_zero]
      · have hX0_mem := (b.stationaryDSPairAuxA_mem A h₀ y 0).1
        have hagree := b.gradeProjA_gaugeTransform_sub_lie_congr A 0 hX0_mem (Submodule.zero_mem _)
          hy 0 le_rfl (fun s hs ↦ by
            rw [stationaryDSPairAuxA_zero]
            exact (b.gradeProjA_of_mem_ne A (by omega)
              (b.invAdPrincipalFOne_baseChange_mem A _)).trans (map_zero _).symm)
        simp only [b.gaugeTransform_zero A] at hagree
        have h0_zero : b.gradeProjA A 0 (b.expAdA A 0 ((1 : A) ⊗ₜ[K] b.principalF + y)) =
            b.gradeProjA A 0 y := by
          rw [b.expAdA_def A]
          have hsum : ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
              ((((k.factorial : K)⁻¹) • (1 : A)) •
                ((ad A (A ⊗[K] L) 0) ^ k) ((1 : A) ⊗ₜ[K] b.principalF + y)) =
              (1 : A) ⊗ₜ[K] b.principalF + y := by
            refine (Finset.sum_eq_single 0 (fun k _ hk ↦ ?_) (fun hnot ↦ ?_)).trans (by simp)
            · rw [map_zero, zero_pow hk, LinearMap.zero_apply, smul_zero]
            · exfalso; exact hnot (Finset.mem_range.mpr (by omega))
          rw [hsum, map_add, b.gradeProjA_of_mem_ne A (by omega) hF, zero_add]
        rw [zero_add, map_zero, zero_lie, sub_zero, h0_zero] at hagree
        have hX0_1 : b.gradeProjA A 1 (b.stationaryDSPairAuxA A h₀ y 0).1 =
            b.invAdPrincipalFOne.baseChange A (h₀ - b.gradeProjA A 0 y) := by
          rw [stationaryDSPairAuxA_zero]
          exact b.gradeProjA_of_mem_same A (b.invAdPrincipalFOne_baseChange_mem A _)
        have hy0_mem : b.gradeProjA A 0 y ∈ cartanA (H := H) A := by
          rw [← b.principalGradeA_zero_eq A]; exact b.gradeProjA_mem A 0 y
        have hbracket : ⁅b.gradeProjA A 1 (b.stationaryDSPairAuxA A h₀ y 0).1,
            (1 : A) ⊗ₜ[K] b.principalF⁆ = h₀ - b.gradeProjA A 0 y := by
          rw [hX0_1,
            b.lie_invAdPrincipalFOne_baseChange_principalF A (Submodule.sub_mem _ hh₀ hy0_mem)]
        have hres := eq_add_of_sub_eq hagree
        rw [hbracket] at hres
        have hres' : b.gradeProjA A 0 (b.expAdA A (b.stationaryDSPairAuxA A h₀ y 0).1
            ((1 : A) ⊗ₜ[K] b.principalF + y)) = h₀ := by
          rw [hres]; abel
        change b.gradeProjA A 0 (b.expAdA A (b.stationaryDSPairAuxA A h₀ y 0).1
            ((1 : A) ⊗ₜ[K] b.principalF + y)) =
          b.gradeProjA A 0 ((1 : A) ⊗ₜ[K] b.principalF + h₀ + (b.stationaryDSPairAuxA A h₀ y 0).2)
        rw [hres', stationaryDSPairAuxA_zero, add_zero, map_add,
          b.gradeProjA_of_mem_ne A (by omega) hF, zero_add, b.gradeProjA_of_mem_same A hh₀_0]
    | succ m ih =>
      intro r hr
      set prev := b.stationaryDSPairAuxA A h₀ y m
      set W := b.gradeProjA A (m + 1 : ℤ) (b.expAdA A prev.1 ((1 : A) ⊗ₜ[K] b.principalF + y))
      set dX := (b.dsStepLeft (m + 1 : ℤ) (by omega)).baseChange A W
      set dS := (b.dsStepRight (m + 1 : ℤ) (by omega)).baseChange A W
      have hdX_mem : dX ∈ b.principalGradeA A ((m + 1 : ℤ) + 1) :=
        b.dsStepLeft_baseChange_mem A (m + 1 : ℤ) (by omega) W
      have hdS_mem : dS ∈ b.kostantSliceDirA A ⊓ b.principalGradeA A (m + 1 : ℤ) :=
        b.dsStepRight_baseChange_mem A (m + 1 : ℤ) (by omega) W
      have hXsucc_mem := (b.stationaryDSPairAuxA_mem A h₀ y (m + 1)).1
      have hXprev_mem := (b.stationaryDSPairAuxA_mem A h₀ y m).1
      have hsucc1 : (b.stationaryDSPairAuxA A h₀ y (m + 1)).1 = prev.1 + dX := by
        rw [stationaryDSPairAuxA_succ]
      have hsucc2 : (b.stationaryDSPairAuxA A h₀ y (m + 1)).2 = prev.2 + dS := by
        rw [stationaryDSPairAuxA_succ]
      have hagree_m : ∀ s : ℤ, s ≤ (m : ℤ) + 1 →
          b.gradeProjA A s (b.stationaryDSPairAuxA A h₀ y (m + 1)).1 = b.gradeProjA A s prev.1 := by
        intro s hs
        rw [hsucc1, map_add, b.gradeProjA_of_mem_ne A (by omega) hdX_mem, add_zero]
      rcases lt_or_eq_of_le hr with hr_lt | rfl
      · have hr_le : r ≤ (m : ℤ) := by omega
        have hdS_r : b.gradeProjA A r dS = 0 :=
          b.gradeProjA_of_mem_ne A (by omega) hdS_mem.2
        have hadd_rhs : b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF + h₀ + (prev.2 + dS)) =
            b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF + h₀ + prev.2) := by
          rw [map_add, map_add (b.gradeProjA A r) prev.2 dS, hdS_r, add_zero, ← map_add]
        rcases lt_or_ge r 0 with hr0 | hr0
        · rw [h0_below _ hXsucc_mem r hr0, hsucc2, hadd_rhs, ← ih r hr_le,
            h0_below _ hXprev_mem r hr0]
        · have hstep := b.gradeProjA_gaugeTransform_sub_lie_congr A 0 hXsucc_mem hXprev_mem
            hy r hr0 (fun s hs ↦ hagree_m s (by omega))
          simp only [b.gaugeTransform_zero A] at hstep
          rw [hagree_m (r + 1) (by omega)] at hstep
          rw [sub_left_inj.mp hstep, ih r hr_le, hsucc2, hadd_rhs]
      · have hm_cast : (((m + 1 : ℕ) : ℤ)) = (m : ℤ) + 1 := Nat.cast_succ m
        have hstep := b.gradeProjA_gaugeTransform_sub_lie_congr A 0 hXsucc_mem hXprev_mem
          hy ((m : ℤ) + 1) (by omega) (fun s hs ↦ hagree_m s hs)
        simp only [b.gaugeTransform_zero A] at hstep
        have hXprev_m2 : b.gradeProjA A ((m + 1 : ℤ) + 1) prev.1 = 0 :=
          (b.stationaryDSPairAuxA_mem A h₀ y m).2.1 _ (by omega)
        have hXsucc_m2 : b.gradeProjA A ((m + 1 : ℤ) + 1)
            (b.stationaryDSPairAuxA A h₀ y (m + 1)).1 = dX := by
          rw [hsucc1, map_add, hXprev_m2, zero_add, b.gradeProjA_of_mem_same A hdX_mem]
        rw [hXsucc_m2, hXprev_m2, zero_lie, sub_zero] at hstep
        have hW_mem : W ∈ b.principalGradeA A (m + 1 : ℤ) := b.gradeProjA_mem A _ _
        have hm1 : (1 : ℤ) ≤ (m + 1 : ℤ) := by omega
        have hds := b.dsStepRight_sub_lie_dsStepLeft_baseChange A hm1 hW_mem
        have hgauge_eq : b.gradeProjA A ((m : ℤ) + 1)
            (b.expAdA A (b.stationaryDSPairAuxA A h₀ y (m + 1)).1
              ((1 : A) ⊗ₜ[K] b.principalF + y)) = dS := by
          have h1 := eq_add_of_sub_eq hstep
          have h2 : dS = W + ⁅dX, (1 : A) ⊗ₜ[K] b.principalF⁆ := eq_add_of_sub_eq hds
          have h3 : W = b.gradeProjA A ((m : ℤ) + 1)
              (b.expAdA A (b.stationaryDSPairAuxA A h₀ y m).1
                ((1 : A) ⊗ₜ[K] b.principalF + y)) := rfl
          rw [h1, h2, h3]
        have hSprev_m1 : b.gradeProjA A ((m : ℤ) + 1) prev.2 = 0 :=
          (b.stationaryDSPairAuxA_mem A h₀ y m).2.2.2 _ (by omega)
        rw [hm_cast, hgauge_eq, hsucc2, map_add, map_add, map_add,
          b.gradeProjA_of_mem_ne A (by omega) hF, b.gradeProjA_of_mem_ne A (by omega) hh₀_0,
          hSprev_m1, zero_add, zero_add, zero_add, b.gradeProjA_of_mem_same A hdS_mem.2]
  apply b.ext_gradeProjA A
  intro r
  by_cases hr : r ≤ (b.gradeBound : ℤ)
  · exact hinv b.gradeBound r hr
  · have hgt : (b.gradeBound : ℤ) < |r| := by
      rw [abs_of_nonneg (by omega)]; omega
    rw [b.gradeProjA_eq_zero_of_gradeBound_lt A hgt,
      b.gradeProjA_eq_zero_of_gradeBound_lt A hgt]

/-- Stationary DS gauge reduction over any commutative `K`-algebra `A`. -/
theorem existsUnique_stationaryDSA (A : Type*) [CommRing A] [Algebra K A] {h₀ y : A ⊗[K] L}
    (hh₀ : h₀ ∈ cartanA (H := H) A)
    (hy : ∀ r : ℤ, r < 0 → b.gradeProjA A r y = 0) :
    ∃! p : (A ⊗[K] L) × (A ⊗[K] L),
      p.1 ∈ b.posNilradicalA A ∧ p.2 ∈ b.kostantSliceDirA A ∧
      b.expAdA A p.1 ((1 : A) ⊗ₜ[K] b.principalF + y) =
        (1 : A) ⊗ₜ[K] b.principalF + h₀ + p.2 := by
  have hh₀_0 : h₀ ∈ b.principalGradeA A 0 := by rwa [b.principalGradeA_zero_eq A]
  have hF : (1 : A) ⊗ₜ[K] b.principalF ∈ b.principalGradeA A (-1) := by
    rw [b.principalGradeA_def A]
    exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
  have heq0 := b.expAdA_stationaryDSPairAuxA A hh₀ hy
  refine ⟨b.stationaryDSPairAuxA A h₀ y b.gradeBound,
    ⟨(b.stationaryDSPairAuxA_mem A h₀ y b.gradeBound).1,
     (b.stationaryDSPairAuxA_mem A h₀ y b.gradeBound).2.2.1, heq0⟩, ?_⟩
  rintro ⟨X, S⟩ ⟨hX, hS, heq⟩
  set X0 := (b.stationaryDSPairAuxA A h₀ y b.gradeBound).1
  set S0 := (b.stationaryDSPairAuxA A h₀ y b.gradeBound).2
  have hX0 : X0 ∈ b.posNilradicalA A := (b.stationaryDSPairAuxA_mem A h₀ y b.gradeBound).1
  have hS0 : S0 ∈ b.kostantSliceDirA A := (b.stationaryDSPairAuxA_mem A h₀ y b.gradeBound).2.2.1
  have hS_supp : ∀ r : ℤ, r ≤ 0 → b.gradeProjA A r S = 0 :=
    (b.mem_posNilradicalA_iff_gradeProjA A).mp (b.kostantSliceDirA_le_posNilradicalA A hS)
  have hS0_supp : ∀ r : ℤ, r ≤ 0 → b.gradeProjA A r S0 = 0 :=
    (b.mem_posNilradicalA_iff_gradeProjA A).mp (b.kostantSliceDirA_le_posNilradicalA A hS0)
  have hind : ∀ n : ℕ, (∀ r : ℤ, r ≤ (n : ℤ) → b.gradeProjA A r X = b.gradeProjA A r X0) ∧
      (∀ r : ℤ, r ≤ (n : ℤ) - 1 → b.gradeProjA A r S = b.gradeProjA A r S0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · rw [(b.mem_posNilradicalA_iff_gradeProjA A).mp hX r hr,
          (b.mem_posNilradicalA_iff_gradeProjA A).mp hX0 r hr]
      · rw [hS_supp r (by omega), hS0_supp r (by omega)]
    | succ n ih =>
      rcases ih with ⟨ihX, ihS⟩
      have hstep := b.gradeProjA_gaugeTransform_sub_lie_congr A 0 hX hX0 hy n
        (Nat.cast_nonneg n) ihX
      simp only [b.gaugeTransform_zero A] at hstep
      dsimp only at heq
      rw [heq, heq0] at hstep
      by_cases hn0 : n = 0
      · subst hn0
        change b.gradeProjA A 0 ((1 : A) ⊗ₜ[K] b.principalF + h₀ + S) -
            ⁅b.gradeProjA A 1 X, (1 : A) ⊗ₜ[K] b.principalF⁆ =
          b.gradeProjA A 0 ((1 : A) ⊗ₜ[K] b.principalF + h₀ + S0) -
            ⁅b.gradeProjA A 1 X0, (1 : A) ⊗ₜ[K] b.principalF⁆ at hstep
        rw [show b.gradeProjA A 0 ((1 : A) ⊗ₜ[K] b.principalF + h₀ + S) =
            b.gradeProjA A 0 ((1 : A) ⊗ₜ[K] b.principalF + h₀) by
              rw [map_add, hS_supp 0 le_rfl, add_zero],
          show b.gradeProjA A 0 ((1 : A) ⊗ₜ[K] b.principalF + h₀ + S0) =
            b.gradeProjA A 0 ((1 : A) ⊗ₜ[K] b.principalF + h₀) by
              rw [map_add, hS0_supp 0 le_rfl, add_zero]] at hstep
        have hX1 : b.gradeProjA A 1 X = b.gradeProjA A 1 X0 := by
          rw [← b.invAdPrincipalFOne_baseChange_lie_principalF A (b.gradeProjA_mem A 1 X),
            sub_right_inj.mp hstep,
            b.invAdPrincipalFOne_baseChange_lie_principalF A (b.gradeProjA_mem A 1 X0)]
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · rcases lt_or_eq_of_le hr with hr0 | rfl
          · exact ihX r (by omega)
          · exact hX1
        · rw [hS_supp r (by omega), hS0_supp r (by omega)]
      · have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
        change b.gradeProjA A (n : ℤ) ((1 : A) ⊗ₜ[K] b.principalF + h₀ + S) -
            ⁅b.gradeProjA A ((n : ℤ) + 1) X, (1 : A) ⊗ₜ[K] b.principalF⁆ =
          b.gradeProjA A (n : ℤ) ((1 : A) ⊗ₜ[K] b.principalF + h₀ + S0) -
            ⁅b.gradeProjA A ((n : ℤ) + 1) X0, (1 : A) ⊗ₜ[K] b.principalF⁆ at hstep
        rw [show b.gradeProjA A (n : ℤ) ((1 : A) ⊗ₜ[K] b.principalF + h₀ + S) =
            b.gradeProjA A (n : ℤ) S by
              rw [map_add, map_add, b.gradeProjA_of_mem_ne A (by omega) hF,
                b.gradeProjA_of_mem_ne A (by omega) hh₀_0, add_zero, zero_add],
          show b.gradeProjA A (n : ℤ) ((1 : A) ⊗ₜ[K] b.principalF + h₀ + S0) =
            b.gradeProjA A (n : ℤ) S0 by
              rw [map_add, map_add, b.gradeProjA_of_mem_ne A (by omega) hF,
                b.gradeProjA_of_mem_ne A (by omega) hh₀_0, add_zero, zero_add]] at hstep
        have hpair1 := b.dsStep_left_right_baseChange_eq A hn1
          (b.gradeProjA_mem A ((n : ℤ) + 1) X) (b.gradeProjA_mem_kostantSliceDirA A hS n hn1)
        have hpair2 := b.dsStep_left_right_baseChange_eq A hn1
          (b.gradeProjA_mem A ((n : ℤ) + 1) X0) (b.gradeProjA_mem_kostantSliceDirA A hS0 n hn1)
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · rcases lt_or_eq_of_le hr with hr_lt | rfl
          · exact ihX r (by omega)
          · simpa using (by rw [← hpair1.1, hstep, hpair2.1] :
              b.gradeProjA A ((n : ℤ) + 1) X = b.gradeProjA A ((n : ℤ) + 1) X0)
        · rcases lt_or_eq_of_le hr with hr_lt | rfl
          · exact ihS r (by omega)
          · simpa using (by rw [← hpair1.2, hstep, hpair2.2] :
              b.gradeProjA A n S = b.gradeProjA A n S0)
  refine Prod.ext (b.ext_gradeProjA A fun r ↦ ?_) (b.ext_gradeProjA A fun r ↦ ?_)
  · by_cases hr : r ≤ (b.gradeBound : ℤ)
    · exact (hind b.gradeBound).1 r hr
    · have hgt : (b.gradeBound : ℤ) < |r| := by rw [abs_of_nonneg (by omega)]; omega
      rw [b.gradeProjA_eq_zero_of_gradeBound_lt A hgt, b.gradeProjA_eq_zero_of_gradeBound_lt A hgt]
  · by_cases hr : r ≤ (b.gradeBound : ℤ)
    · exact (hind (b.gradeBound + 1)).2 r (by omega)
    · have hgt : (b.gradeBound : ℤ) < |r| := by rw [abs_of_nonneg (by omega)]; omega
      rw [b.gradeProjA_eq_zero_of_gradeBound_lt A hgt, b.gradeProjA_eq_zero_of_gradeBound_lt A hgt]

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
private theorem lid_lie_eq (u v : K ⊗[K] L) :
    (TensorProduct.lid K L) ⁅u, v⁆ = ⁅(TensorProduct.lid K L) u, (TensorProduct.lid K L) v⁆ := by
  induction u using TensorProduct.inductionOn with
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul c z =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.lid_tmul,
        smul_lie, lie_smul, smul_smul, mul_comm]
    | add v₁ v₂ h1 h2 => simp only [lie_add, map_add] at h1 h2 ⊢; rw [h1, h2]
  | add u₁ u₂ h1 h2 => simp only [add_lie, map_add] at h1 h2 ⊢; rw [h1, h2]

private theorem lid_expAdA_tmul {x : L} (hx : x ∈ b.posNilradical) (u : L) :
    (TensorProduct.lid K L) (b.expAdA K ((1 : K) ⊗ₜ[K] x) ((1 : K) ⊗ₜ[K] u)) =
      (let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
       TauCeti.expAd (K := K) x
         (b.isNilpotent_ad_of_mem_posNilradical hx).exists_pow_apply_eq_zero u) := by
  let e : K ⊗[K] L ≃ₗ[K] L := TensorProduct.lid K L
  have hpow : ∀ k : ℕ, e (((ad K (K ⊗[K] L) ((1 : K) ⊗ₜ[K] x)) ^ k) ((1 : K) ⊗ₜ[K] u)) =
      ((ad K L x) ^ k) u := by
    intro k
    induction k with
    | zero => simp [e]
    | succ k ih =>
      have hex : e ((1 : K) ⊗ₜ[K] x) = x := by simp [e]
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ad_apply, ad_apply,
        lid_lie_eq, hex, ih]
  let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  have hzero : ((ad K L x) ^ (2 * b.gradeBound + 1)) u = 0 := by
    rw [b.ad_pow_eq_zero_of_mem_posNilradical hx, LinearMap.zero_apply]
  erw [TauCeti.expAd_apply_eq_sum _ hzero]
  rw [b.expAdA_def K, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, hpow]
  set v := ((ad K L x) ^ k) u
  have hkfℚ : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hkfK : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [show (((k.factorial : K)⁻¹ • (1 : K)) • v) = (k.factorial : K)⁻¹ • v by simp]
  have hnsmul : k.factorial • ((k.factorial : K)⁻¹ • v) =
      k.factorial • (((k.factorial : ℚ)⁻¹ : ℚ) • v) := by
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hkfK, one_smul]
    conv_rhs => rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hkfℚ, one_smul]
  have hq : k.factorial • ((k.factorial : K)⁻¹ • v - ((k.factorial : ℚ)⁻¹ : ℚ) • v) = 0 := by
    rw [smul_sub, hnsmul, sub_self]
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hq
  exact sub_eq_zero.mp ((smul_eq_zero.mp hq).resolve_left hkfℚ)

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
private theorem mem_baseChange_K_iff_lid_mem (S : Submodule K L) (u : K ⊗[K] L) :
    u ∈ S.baseChange K ↔ (TensorProduct.lid K L) u ∈ S := by
  let e : K ⊗[K] L ≃ₗ[K] L := TensorProduct.lid K L
  constructor
  · intro hu
    rw [Submodule.baseChange_eq_span] at hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨z, hz, rfl⟩ := hx; simpa [e] using hz
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
  · intro hu
    rw [show u = (1 : K) ⊗ₜ[K] e u from (e.symm_apply_apply u).symm]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hu

/-- Stationary Drinfeld--Sokolov gauge conjugation (`\label{thm:kostant-stationary-ds}(1)`):
for every `h₀ ∈ H` and `y ∈ H ⊕ n⁺`, there exist unique `X ∈ n⁺` and `S ∈ 𝔰` such that
`exp(ad X)(F_pr + y) = F_pr + h₀ + S`. -/
theorem existsUnique_stationaryDS {h₀ y : L} (hh₀ : h₀ ∈ H)
    (hy : y ∈ (H : Submodule K L) ⊔ b.posNilradical) :
    ∃! p : L × L,
      ∃ hX : p.1 ∈ b.posNilradical, p.2 ∈ b.kostantSliceDir ∧
        (let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
         TauCeti.expAd (K := K) p.1
           (b.isNilpotent_ad_of_mem_posNilradical hX).exists_pow_apply_eq_zero
           (b.principalF + y) = b.principalF + h₀ + p.2) := by
  let e : K ⊗[K] L ≃ₗ[K] L := TensorProduct.lid K L
  have hh₀A : (1 : K) ⊗ₜ[K] h₀ ∈ cartanA (H := H) K := by
    rw [cartanA_def]; exact Submodule.tmul_mem_baseChange_of_mem 1 hh₀
  have hyA : ∀ r : ℤ, r < 0 → b.gradeProjA K r ((1 : K) ⊗ₜ[K] y) = 0 := by
    intro r hr
    rw [gradeProjA_tmul]
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hy
    have hy₀_0 : y₀ ∈ b.principalGrade 0 := by rwa [b.principalGrade_zero_eq]
    rw [map_add, b.gradeProj_of_mem_ne (by omega) hy₀_0,
      b.mem_posNilradical_iff_gradeProj.mp hy₁ r (by omega), add_zero, TensorProduct.tmul_zero]
  obtain ⟨⟨XA, SA⟩, ⟨hXA, hSA, heqA⟩, huniqA⟩ := b.existsUnique_stationaryDSA K hh₀A hyA
  have hXe : e XA ∈ b.posNilradical := (mem_baseChange_K_iff_lid_mem _ XA).mp
    (b.posNilradicalA_def K ▸ hXA)
  have hSe : e SA ∈ b.kostantSliceDir := (mem_baseChange_K_iff_lid_mem _ SA).mp
    (b.kostantSliceDirA_def K ▸ hSA)
  have heq_e : (let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
      TauCeti.expAd (K := K) (e XA)
        (b.isNilpotent_ad_of_mem_posNilradical hXe).exists_pow_apply_eq_zero
        (b.principalF + y) = b.principalF + h₀ + e SA) := by
    have h1 := congrArg e heqA
    rw [show XA = (1 : K) ⊗ₜ[K] e XA from (e.symm_apply_apply XA).symm,
      ← TensorProduct.tmul_add, b.lid_expAdA_tmul hXe (b.principalF + y)] at h1
    simpa [e] using h1
  refine ⟨(e XA, e SA), ⟨hXe, hSe, heq_e⟩, ?_⟩
  rintro ⟨X, S⟩ ⟨hX, hS, heq⟩
  have hX' : (1 : K) ⊗ₜ[K] X ∈ b.posNilradicalA K := by
    rw [b.posNilradicalA_def K]; exact Submodule.tmul_mem_baseChange_of_mem 1 hX
  have hS' : (1 : K) ⊗ₜ[K] S ∈ b.kostantSliceDirA K := by
    rw [b.kostantSliceDirA_def K]; exact Submodule.tmul_mem_baseChange_of_mem 1 hS
  have heq' : b.expAdA K ((1 : K) ⊗ₜ[K] X) ((1 : K) ⊗ₜ[K] b.principalF + (1 : K) ⊗ₜ[K] y) =
      (1 : K) ⊗ₜ[K] b.principalF + (1 : K) ⊗ₜ[K] h₀ + (1 : K) ⊗ₜ[K] S := by
    apply e.injective
    rw [← TensorProduct.tmul_add, b.lid_expAdA_tmul hX (b.principalF + y), heq]
    simp [e]
  have hpair := huniqA ((1 : K) ⊗ₜ[K] X, (1 : K) ⊗ₜ[K] S) ⟨hX', hS', heq'⟩
  exact Prod.ext (by simpa [e] using congrArg (fun p ↦ e p.1) hpair)
    (by simpa [e] using congrArg (fun p ↦ e p.2) hpair)

private theorem shifted_y_mem (x : H) :
    -(x : L) - (b.principalCoroot : L) ∈ (H : Submodule K L) ⊔ b.posNilradical :=
  Submodule.mem_sup_left (Submodule.sub_mem _ (Submodule.neg_mem _ x.2) b.principalCoroot.2)

/-- The unique stationary DS gauge element `X_0(x) ∈ n⁺` satisfying
`exp(ad X_0(x))(F_pr - x - ρ^∨) = F_pr - ρ^∨ + S_0(x)`. -/
noncomputable def stationaryDSGauge (x : H) : L :=
  (b.existsUnique_stationaryDS (Submodule.neg_mem _ b.principalCoroot.2)
    (b.shifted_y_mem x)).choose.1

/-- The unique stationary DS slice element `S_0(x) ∈ 𝔰` satisfying
`exp(ad X_0(x))(F_pr - x - ρ^∨) = F_pr - ρ^∨ + S_0(x)`. -/
noncomputable def stationaryDSSlice (x : H) : L :=
  (b.existsUnique_stationaryDS (Submodule.neg_mem _ b.principalCoroot.2)
    (b.shifted_y_mem x)).choose.2

theorem stationaryDSGauge_mem (x : H) : b.stationaryDSGauge x ∈ b.posNilradical :=
  (b.existsUnique_stationaryDS (Submodule.neg_mem _ b.principalCoroot.2)
    (b.shifted_y_mem x)).choose_spec.1.choose

theorem stationaryDSSlice_mem (x : H) : b.stationaryDSSlice x ∈ b.kostantSliceDir :=
  (b.existsUnique_stationaryDS (Submodule.neg_mem _ b.principalCoroot.2)
    (b.shifted_y_mem x)).choose_spec.1.choose_spec.1

/-- Defining conjugation identity for `stationaryDSGauge x` and `stationaryDSSlice x`. -/
theorem expAd_stationaryDSGauge (x : H) :
    let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
    TauCeti.expAd (K := K) (b.stationaryDSGauge x)
      (b.isNilpotent_ad_of_mem_posNilradical (b.stationaryDSGauge_mem x)).exists_pow_apply_eq_zero
      (b.principalF - (x : L) - (b.principalCoroot : L)) =
      b.principalF - (b.principalCoroot : L) + b.stationaryDSSlice x := by
  let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  have h := (b.existsUnique_stationaryDS (Submodule.neg_mem _ b.principalCoroot.2)
    (b.shifted_y_mem x)).choose_spec.1.choose_spec.2
  change TauCeti.expAd (K := K) (b.stationaryDSGauge x) _
    (b.principalF + (-(x : L) - (b.principalCoroot : L))) =
    b.principalF + -(b.principalCoroot : L) + b.stationaryDSSlice x at h
  rw [show b.principalF - (x : L) - (b.principalCoroot : L) =
      b.principalF + (-(x : L) - (b.principalCoroot : L)) by abel,
    show b.principalF - (b.principalCoroot : L) + b.stationaryDSSlice x =
      b.principalF + -(b.principalCoroot : L) + b.stationaryDSSlice x by abel]
  exact h

/-- Stationary Drinfeld--Sokolov coordinates `c_a(x)` (`a : ι`) defined by
`S_0(x) = ∑ a, c_a(x) • s_a` (`\label{thm:kostant-stationary-ds}(2)`). -/
noncomputable def stationaryDSCoord (a : ι) (x : H) : K :=
  b.kostantSliceCoord a (b.stationaryDSSlice x)

/-- Expansion `S_0(x) = ∑ a, c_a(x) • s_a`. -/
theorem sum_stationaryDSCoord_smul (x : H) :
    ∑ a : ι, b.stationaryDSCoord a x • (b.kostantSliceBasis a : L) = b.stationaryDSSlice x :=
  b.sum_kostantSliceCoord_smul_eq (b.stationaryDSSlice_mem x)

/-- Uniqueness of `(stationaryDSGauge x, stationaryDSSlice x)`. -/
theorem eq_stationaryDS_of_expAd_eq (x : H) {X S : L} (hX : X ∈ b.posNilradical)
    (hS : S ∈ b.kostantSliceDir)
    (heq : let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
      TauCeti.expAd (K := K) X
        (b.isNilpotent_ad_of_mem_posNilradical hX).exists_pow_apply_eq_zero
        (b.principalF - (x : L) - (b.principalCoroot : L)) =
        b.principalF - (b.principalCoroot : L) + S) :
    X = b.stationaryDSGauge x ∧ S = b.stationaryDSSlice x := by
  let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  have harg : b.principalF + (-(x : L) - (b.principalCoroot : L)) =
      b.principalF - (x : L) - (b.principalCoroot : L) := by abel
  have hu := (b.existsUnique_stationaryDS (Submodule.neg_mem _ b.principalCoroot.2)
    (b.shifted_y_mem x)).unique
    (y₁ := (X, S)) (y₂ := (b.stationaryDSGauge x, b.stationaryDSSlice x))
    ⟨hX, hS, by rw [harg, show b.principalF + -(b.principalCoroot : L) + S =
      b.principalF - (b.principalCoroot : L) + S by abel]; exact heq⟩
    ⟨b.stationaryDSGauge_mem x, b.stationaryDSSlice_mem x,
      by rw [harg, show b.principalF + -(b.principalCoroot : L) + b.stationaryDSSlice x =
        b.principalF - (b.principalCoroot : L) + b.stationaryDSSlice x by abel]
         exact b.expAd_stationaryDSGauge x⟩
  exact Prod.ext_iff.mp hu

/-- Relation between `stationaryDSPairAuxA K` on `1 ⊗ x` and
`(stationaryDSGauge x, stationaryDSSlice x)`. -/
theorem stationaryDSPairAuxA_K_eq (x : H) :
    b.stationaryDSPairAuxA K
      ((1 : K) ⊗ₜ[K] (-(b.principalCoroot : L)))
      ((1 : K) ⊗ₜ[K] (-(x : L) - (b.principalCoroot : L))) b.gradeBound =
    ((1 : K) ⊗ₜ[K] b.stationaryDSGauge x, (1 : K) ⊗ₜ[K] b.stationaryDSSlice x) := by
  have hh₀ : (1 : K) ⊗ₜ[K] (-(b.principalCoroot : L)) ∈ cartanA (H := H) K := by
    rw [cartanA_def]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.neg_mem _ b.principalCoroot.2)
  have hy0_mem : -(x : L) - (b.principalCoroot : L) ∈ b.principalGrade 0 := by
    rw [b.principalGrade_zero_eq]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ x.2) b.principalCoroot.2
  have hy : ∀ r : ℤ, r < 0 →
      b.gradeProjA K r ((1 : K) ⊗ₜ[K] (-(x : L) - (b.principalCoroot : L))) = 0 := fun r hr ↦ by
    rw [gradeProjA_tmul, b.gradeProj_of_mem_ne (by omega) hy0_mem, TensorProduct.tmul_zero]
  have h1 := b.existsUnique_stationaryDSA K hh₀ hy
  set pA := b.stationaryDSPairAuxA K
    ((1 : K) ⊗ₜ[K] (-(b.principalCoroot : L)))
    ((1 : K) ⊗ₜ[K] (-(x : L) - (b.principalCoroot : L))) b.gradeBound
  have hX' : (1 : K) ⊗ₜ[K] b.stationaryDSGauge x ∈ b.posNilradicalA K := by
    rw [b.posNilradicalA_def K]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (b.stationaryDSGauge_mem x)
  have hS' : (1 : K) ⊗ₜ[K] b.stationaryDSSlice x ∈ b.kostantSliceDirA K := by
    rw [b.kostantSliceDirA_def K]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (b.stationaryDSSlice_mem x)
  have heq' : b.expAdA K ((1 : K) ⊗ₜ[K] b.stationaryDSGauge x)
      ((1 : K) ⊗ₜ[K] b.principalF + (1 : K) ⊗ₜ[K] (-(x : L) - (b.principalCoroot : L))) =
      (1 : K) ⊗ₜ[K] b.principalF + (1 : K) ⊗ₜ[K] (-(b.principalCoroot : L)) +
        (1 : K) ⊗ₜ[K] b.stationaryDSSlice x := by
    apply (TensorProduct.lid K L).injective
    rw [← TensorProduct.tmul_add, b.lid_expAdA_tmul (b.stationaryDSGauge_mem x),
      show b.principalF + (-(x : L) - (b.principalCoroot : L)) =
        b.principalF - (x : L) - (b.principalCoroot : L) by abel,
      b.expAd_stationaryDSGauge x]
    simp only [map_add, TensorProduct.lid_tmul, one_smul]
    abel
  exact h1.unique (y₁ := pA)
    (y₂ := ((1 : K) ⊗ₜ[K] b.stationaryDSGauge x, (1 : K) ⊗ₜ[K] b.stationaryDSSlice x))
    ⟨(b.stationaryDSPairAuxA_mem K _ _ b.gradeBound).1,
     (b.stationaryDSPairAuxA_mem K _ _ b.gradeBound).2.2.1,
     b.expAdA_stationaryDSPairAuxA K hh₀ hy⟩
    ⟨hX', hS', heq'⟩

end StationaryConjugation

/-! ### Section 3: Polynomial realization of stationary DS coordinates -/

section StationaryPoly

/-- Universal Cartan element `∑ i, X i ⊗ₜ h_i` in `MvPolynomial ι K ⊗[K] L`. -/
noncomputable def univCartanElem : MvPolynomial ι K ⊗[K] L :=
  ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι K) ⊗ₜ[K] b.h i

/-- Multivariate polynomial `P_a ∈ K[x_i : i ∈ ι]` realizing the stationary DS coordinate `c_a(x)`
(`x = ∑ i, x_i h_i`) (`\label{thm:kostant-stationary-ds}(2)`). -/
noncomputable def stationaryDSCoordPoly (a : ι) : MvPolynomial ι K :=
  b.kostantSliceCoordA (MvPolynomial ι K) a
    (b.stationaryDSPairAuxA (MvPolynomial ι K)
      ((1 : MvPolynomial ι K) ⊗ₜ[K] (-(b.principalCoroot : L)))
      (-b.univCartanElem - (1 : MvPolynomial ι K) ⊗ₜ[K] (b.principalCoroot : L))
      b.gradeBound).2

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype ι] in
/-- Submodule of `MvPolynomial ι K ⊗[K] L` spanned by `p ⊗ₜ u` with `p.totalDegree ≤ d`. -/
private noncomputable def polyDegSubmodule (d : ℕ) : Submodule K (MvPolynomial ι K ⊗[K] L) :=
  Submodule.span K {z | ∃ (p : MvPolynomial ι K) (u : L), p.totalDegree ≤ d ∧ z = p ⊗ₜ[K] u}

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype ι] in
private theorem tmul_mem_polyDegSubmodule {p : MvPolynomial ι K} {d : ℕ}
    (hp : p.totalDegree ≤ d) (u : L) :
    p ⊗ₜ[K] u ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) d :=
  Submodule.subset_span ⟨p, u, hp, rfl⟩

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype ι] in
private theorem map_baseChange_mem_polyDegSubmodule (f : L →ₗ[K] L) {d : ℕ}
    {Z : MvPolynomial ι K ⊗[K] L}
    (hZ : Z ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) d) :
    f.baseChange (MvPolynomial ι K) Z ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) d := by
  induction hZ using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, u, hp, rfl⟩ := hz
    rw [LinearMap.baseChange_tmul]
    exact tmul_mem_polyDegSubmodule hp (f u)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c w _ h1 =>
    have hc : f.baseChange (MvPolynomial ι K) (c • w) =
        c • f.baseChange (MvPolynomial ι K) w := by
      rw [← algebraMap_smul (MvPolynomial ι K) c, map_smul, algebraMap_smul]
    rw [hc]; exact Submodule.smul_mem _ c h1

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype ι] in
private theorem lie_mem_polyDegSubmodule {d₁ d₂ : ℕ} {U V : MvPolynomial ι K ⊗[K] L}
    (hU : U ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) d₁)
    (hV : V ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) d₂) :
    ⁅U, V⁆ ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) (d₁ + d₂) := by
  induction hU using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨p, x, hp, rfl⟩ := hu
    induction hV using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨q, y, hq, rfl⟩ := hv
      rw [LieAlgebra.ExtendScalars.bracket_tmul]
      exact tmul_mem_polyDegSubmodule
        ((MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)) ⁅x, y⁆
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1 => rw [lie_smul]; exact Submodule.smul_mem _ c h1
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [add_lie]; exact Submodule.add_mem _ h1 h2
  | smul c _ _ h1 => rw [smul_lie]; exact Submodule.smul_mem _ c h1

private theorem kostantSliceCoordA_totalDegree_le (a : ι) {d : ℕ}
    {Z : MvPolynomial ι K ⊗[K] L}
    (hZ : Z ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) d) :
    (b.kostantSliceCoordA (MvPolynomial ι K) a Z).totalDegree ≤ d := by
  let P : MvPolynomial ι K ⊗[K] L → Prop :=
    fun W ↦ (b.kostantSliceCoordA (MvPolynomial ι K) a W).totalDegree ≤ d
  refine Submodule.span_induction (p := fun W _ ↦ P W) ?_ ?_ ?_ ?_ hZ
  · rintro _ ⟨p, u, hp, rfl⟩
    dsimp [P]
    rw [b.kostantSliceCoordA_tmul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    calc (C (b.kostantSliceCoord a u) * p).totalDegree
        ≤ (C (b.kostantSliceCoord a u)).totalDegree + p.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + d := by rw [MvPolynomial.totalDegree_C]; exact Nat.add_le_add_left hp 0
      _ = d := Nat.zero_add d
  · dsimp [P]; simp
  · intro u v _ _ hu hv
    dsimp [P] at hu hv ⊢
    rw [map_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hu hv)
  · intro c u _ hu
    dsimp [P] at hu ⊢
    have hc : b.kostantSliceCoordA (MvPolynomial ι K) a (c • u) =
        C c * b.kostantSliceCoordA (MvPolynomial ι K) a u := by
      rw [← algebraMap_smul (MvPolynomial ι K) c, map_smul, MvPolynomial.algebraMap_eq, smul_eq_mul]
    rw [hc]
    calc (C c * b.kostantSliceCoordA (MvPolynomial ι K) a u).totalDegree
        ≤ (C c).totalDegree + (b.kostantSliceCoordA (MvPolynomial ι K) a u).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + d := by rw [MvPolynomial.totalDegree_C]; exact Nat.add_le_add_left hu 0
      _ = d := Nat.zero_add d

/-- Degree bound for `stationaryDSPairAuxA (MvPolynomial ι K)`: in grade `r ≥ 1`, `X^{(m)}_r` has
polynomial degree `≤ r`, and `S^{(m)}_r` has polynomial degree `≤ r + 1`. -/
private theorem stationaryDSPairAuxA_mvPoly_deg (m : ℕ) :
    (∀ r : ℕ, 1 ≤ r →
      b.gradeProjA (MvPolynomial ι K) (r : ℤ)
        (b.stationaryDSPairAuxA (MvPolynomial ι K)
          ((1 : MvPolynomial ι K) ⊗ₜ[K] (-(b.principalCoroot : L)))
          (-b.univCartanElem - (1 : MvPolynomial ι K) ⊗ₜ[K] (b.principalCoroot : L)) m).1 ∈
        polyDegSubmodule (K := K) (L := L) (ι := ι) r) ∧
    (∀ r : ℕ, 1 ≤ r →
      b.gradeProjA (MvPolynomial ι K) (r : ℤ)
        (b.stationaryDSPairAuxA (MvPolynomial ι K)
          ((1 : MvPolynomial ι K) ⊗ₜ[K] (-(b.principalCoroot : L)))
          (-b.univCartanElem - (1 : MvPolynomial ι K) ⊗ₜ[K] (b.principalCoroot : L)) m).2 ∈
        polyDegSubmodule (K := K) (L := L) (ι := ι) (r + 1)) := by
  set R := MvPolynomial ι K
  set h₀ : R ⊗[K] L := (1 : R) ⊗ₜ[K] (-(b.principalCoroot : L))
  set y : R ⊗[K] L := -b.univCartanElem - (1 : R) ⊗ₜ[K] (b.principalCoroot : L)
  have hy_deg : y ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) 1 := by
    have hu : b.univCartanElem ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) 1 := by
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      exact tmul_mem_polyDegSubmodule (by rw [MvPolynomial.totalDegree_X]) (b.h i)
    have hρ : (1 : R) ⊗ₜ[K] (b.principalCoroot : L) ∈
        polyDegSubmodule (K := K) (L := L) (ι := ι) 1 :=
      tmul_mem_polyDegSubmodule (by simp) (b.principalCoroot : L)
    exact Submodule.sub_mem _ (Submodule.neg_mem _ hu) hρ
  have hh₀_deg : h₀ ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) 1 :=
    tmul_mem_polyDegSubmodule (by simp) (-(b.principalCoroot : L))
  have hF_deg : (1 : R) ⊗ₜ[K] b.principalF ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) 0 :=
    tmul_mem_polyDegSubmodule (by simp) b.principalF
  have hy_grade0 : y ∈ b.principalGradeA R 0 := by
    rw [b.principalGradeA_zero_eq R, cartanA_def]
    have hu : b.univCartanElem ∈ (H : Submodule K L).baseChange R :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.tmul_mem_baseChange_of_mem (X i)
        (b.coe_cartanBasis i ▸ (b.cartanBasis i).2)
    exact Submodule.sub_mem _ (Submodule.neg_mem _ hu)
      (Submodule.tmul_mem_baseChange_of_mem 1 b.principalCoroot.2)
  have hF_grade : (1 : R) ⊗ₜ[K] b.principalF ∈ b.principalGradeA R (-1) := by
    rw [b.principalGradeA_def R]
    exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
  induction m with
  | zero =>
    refine ⟨fun r hr ↦ ?_, fun r _ ↦ ?_⟩
    · rw [stationaryDSPairAuxA_zero]
      by_cases hr1 : r = 1
      · subst hr1
        have hy0_deg : b.gradeProjA R 0 y ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) 1 := by
          rw [b.gradeProjA_def R]
          exact map_baseChange_mem_polyDegSubmodule (b.gradeProj 0) hy_deg
        have hmem_deg : h₀ - b.gradeProjA R 0 y ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) 1 :=
          Submodule.sub_mem _ hh₀_deg hy0_deg
        change b.gradeProjA R 1 (b.invAdPrincipalFOne.baseChange R (h₀ - b.gradeProjA R 0 y)) ∈
          polyDegSubmodule (K := K) (L := L) (ι := ι) 1
        rw [b.gradeProjA_def R]
        exact map_baseChange_mem_polyDegSubmodule (b.gradeProj 1)
          (map_baseChange_mem_polyDegSubmodule b.invAdPrincipalFOne hmem_deg)
      · rw [b.gradeProjA_of_mem_ne R (by omega) (b.invAdPrincipalFOne_baseChange_mem R _)]
        exact Submodule.zero_mem _
    · rw [stationaryDSPairAuxA_zero, map_zero]
      exact Submodule.zero_mem _
  | succ m ih =>
    rcases ih with ⟨ihX, ihS⟩
    set prev := b.stationaryDSPairAuxA R h₀ y m
    have hXprev_pos : prev.1 ∈ b.posNilradicalA R := (b.stationaryDSPairAuxA_mem R h₀ y m).1
    have hpow_deg : ∀ (k : ℕ) (V : R ⊗[K] L) (g₀ : ℤ) (d₀ : ℕ),
        -1 ≤ g₀ → V ∈ b.principalGradeA R g₀ →
        b.gradeProjA R g₀ V ∈ polyDegSubmodule (K := K) (L := L) (ι := ι) d₀ →
        ∀ r : ℤ, g₀ ≤ r →
        b.gradeProjA R r (((ad R (R ⊗[K] L) prev.1) ^ k) V) ∈
          polyDegSubmodule (K := K) (L := L) (ι := ι) ((r - g₀).toNat + d₀) := by
      intro k
      induction k with
      | zero =>
        intro V g₀ d₀ _ hVg hVd r _
        simp only [pow_zero, one_apply_eq_self]
        by_cases hrg : r = g₀
        · subst hrg
          simpa using hVd
        · rw [b.gradeProjA_of_mem_ne R (Ne.symm hrg) hVg]
          exact Submodule.zero_mem _
      | succ k ihk =>
        intro V g₀ d₀ hg₀ hVg hVd r _
        rw [pow_succ', mul_apply_eq_comp, ad_apply]
        set U := ((ad R (R ⊗[K] L) prev.1) ^ k) V
        rw [← b.sum_gradeProjA R prev.1, ← b.sum_gradeProjA R U, sum_lie, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [lie_sum, map_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        by_cases hij : i + j = r
        · by_cases hi : i ≤ 0
          · rw [(b.mem_posNilradicalA_iff_gradeProjA R).mp hXprev_pos i hi, zero_lie, map_zero]
            exact Submodule.zero_mem _
          · by_cases hj : j < g₀ + (k : ℤ)
            · have hVsupp : ∀ t : ℤ, t < g₀ → b.gradeProjA R t V = 0 :=
                fun t ht ↦ b.gradeProjA_of_mem_ne R (by omega) hVg
              rw [b.gradeProjA_ad_pow_eq_zero_of_le R hXprev_pos k g₀ j hVsupp hj,
                lie_zero, map_zero]
              exact Submodule.zero_mem _
            · have hi_nat : 1 ≤ i.toNat := by omega
              have hi_eq : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
              have hXi : b.gradeProjA R i prev.1 ∈
                  polyDegSubmodule (K := K) (L := L) (ι := ι) i.toNat := by
                rw [← hi_eq]; exact ihX i.toNat hi_nat
              have hjg : g₀ ≤ j := by omega
              have hUj := ihk V g₀ d₀ hg₀ hVg hVd j hjg
              have hbr := lie_mem_polyDegSubmodule hXi hUj
              have hmem_r : ⁅b.gradeProjA R i prev.1, b.gradeProjA R j U⁆ ∈
                  b.principalGradeA R r := by
                rw [← hij]
                exact b.lie_mem_principalGradeA R (b.gradeProjA_mem R i prev.1)
                  (b.gradeProjA_mem R j U)
              rw [b.gradeProjA_of_mem_same R hmem_r]
              have hdeg_eq : i.toNat + ((j - g₀).toNat + d₀) = (r - g₀).toNat + d₀ := by omega
              rwa [← hdeg_eq]
        · rw [b.gradeProjA_of_mem_ne R hij (b.lie_mem_principalGradeA R
            (b.gradeProjA_mem R i prev.1) (b.gradeProjA_mem R j U))]
          exact Submodule.zero_mem _
    have hW_deg : b.gradeProjA R (m + 1 : ℤ) (b.expAdA R prev.1 ((1 : R) ⊗ₜ[K] b.principalF + y)) ∈
        polyDegSubmodule (K := K) (L := L) (ι := ι) (m + 2) := by
      rw [b.expAdA_def R, map_sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [smul_assoc, one_smul, ← algebraMap_smul R ((k.factorial : K)⁻¹), map_smul,
        algebraMap_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [map_add, map_add]
      have hF_term := hpow_deg k _ (-1) 0 le_rfl hF_grade
        (by rw [b.gradeProjA_of_mem_same R hF_grade]; exact hF_deg) (m + 1 : ℤ) (by omega)
      have hy_term := hpow_deg k _ 0 1 (by omega) hy_grade0
        (by rw [b.gradeProjA_of_mem_same R hy_grade0]; exact hy_deg) (m + 1 : ℤ) (by omega)
      rw [show (((m + 1 : ℤ) - -1).toNat + 0) = m + 2 by omega] at hF_term
      rw [show (((m + 1 : ℤ) - 0).toNat + 1) = m + 2 by omega] at hy_term
      exact Submodule.add_mem _ hF_term hy_term
    set W := b.gradeProjA R (m + 1 : ℤ) (b.expAdA R prev.1 ((1 : R) ⊗ₜ[K] b.principalF + y))
    set dX := (b.dsStepLeft (m + 1 : ℤ) (by omega)).baseChange R W
    set dS := (b.dsStepRight (m + 1 : ℤ) (by omega)).baseChange R W
    have hdX_mem : dX ∈ b.principalGradeA R ((m + 1 : ℤ) + 1) :=
      b.dsStepLeft_baseChange_mem R (m + 1 : ℤ) (by omega) W
    have hdS_mem : dS ∈ b.kostantSliceDirA R ⊓ b.principalGradeA R (m + 1 : ℤ) :=
      b.dsStepRight_baseChange_mem R (m + 1 : ℤ) (by omega) W
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [stationaryDSPairAuxA_succ, map_add]
      refine Submodule.add_mem _ (ihX r hr) ?_
      by_cases hrm : r = m + 2
      · subst hrm
        have hcast : ((m + 2 : ℕ) : ℤ) = (m + 1 : ℤ) + 1 := by omega
        rw [hcast, b.gradeProjA_of_mem_same R hdX_mem]
        exact map_baseChange_mem_polyDegSubmodule (b.dsStepLeft (m + 1 : ℤ) (by omega)) hW_deg
      · rw [b.gradeProjA_of_mem_ne R (by omega) hdX_mem]
        exact Submodule.zero_mem _
    · rw [stationaryDSPairAuxA_succ, map_add]
      refine Submodule.add_mem _ (ihS r hr) ?_
      by_cases hrm : r = m + 1
      · subst hrm
        have hcast : ((m + 1 : ℕ) : ℤ) = (m + 1 : ℤ) := by omega
        rw [hcast, b.gradeProjA_of_mem_same R hdS_mem.2]
        exact map_baseChange_mem_polyDegSubmodule (b.dsStepRight (m + 1 : ℤ) (by omega)) hW_deg
      · rw [b.gradeProjA_of_mem_ne R (by omega) hdS_mem.2]
        exact Submodule.zero_mem _

/-- Total degree bound `\deg P_a ≤ e_a + 1` (`\label{thm:kostant-stationary-ds}(2)`). -/
theorem totalDegree_stationaryDSCoordPoly_le (a : ι) :
    (b.stationaryDSCoordPoly a).totalDegree ≤ b.kostantExponent a + 1 := by
  rw [stationaryDSCoordPoly, b.kostantSliceCoordA_eq_gradeProjA (MvPolynomial ι K) a]
  exact b.kostantSliceCoordA_totalDegree_le a
    ((b.stationaryDSPairAuxA_mvPoly_deg b.gradeBound).2 (b.kostantExponent a)
      (b.one_le_kostantExponent a))

/-- Evaluating `b.stationaryDSCoordPoly a` on the `b.cartanBasis` coordinates of `x : H` yields
`b.stationaryDSCoord a x` (`\label{thm:kostant-stationary-ds}(2)`). -/
theorem eval_stationaryDSCoordPoly (a : ι) (x : H) :
    MvPolynomial.eval (b.cartanBasis.equivFun x) (b.stationaryDSCoordPoly a) =
      b.stationaryDSCoord a x := by
  set R := MvPolynomial ι K
  let φ : R →ₐ[K] K := MvPolynomial.aeval (b.cartanBasis.equivFun x)
  let f : R ⊗[K] L →ₗ[K] K ⊗[K] L := LinearMap.rTensor L φ.toLinearMap
  have hsmul : ∀ (p : R) (U : R ⊗[K] L), f (p • U) = φ p • f U := by
    intro p U
    induction U using TensorProduct.inductionOn with
    | tmul q u =>
      simp only [f, TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, map_mul]
    | add U₁ U₂ h1 h2 => simp only [smul_add, map_add, h1, h2]
  have hf_mem : ∀ (S : Submodule K L) {U : R ⊗[K] L},
      U ∈ S.baseChange R → f U ∈ S.baseChange K := by
    intro S U hU
    rw [Submodule.baseChange_eq_span] at hU
    induction hU using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, rfl⟩ := hz
      change f ((1 : R) ⊗ₜ[K] u) ∈ S.baseChange K
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
      exact Submodule.tmul_mem_baseChange_of_mem 1 hu
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul p u _ h1 => rw [hsmul p u]; exact Submodule.smul_mem _ (φ p) h1
  set h₀R : R ⊗[K] L := (1 : R) ⊗ₜ[K] (-(b.principalCoroot : L))
  set yR : R ⊗[K] L := -b.univCartanElem - (1 : R) ⊗ₜ[K] (b.principalCoroot : L)
  have hh₀R : h₀R ∈ cartanA (H := H) R := by
    rw [cartanA_def]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.neg_mem _ b.principalCoroot.2)
  have hyR_0 : yR ∈ b.principalGradeA R 0 := by
    rw [b.principalGradeA_zero_eq R, cartanA_def]
    have hu : b.univCartanElem ∈ (H : Submodule K L).baseChange R :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.tmul_mem_baseChange_of_mem (X i)
        (b.coe_cartanBasis i ▸ (b.cartanBasis i).2)
    exact Submodule.sub_mem _ (Submodule.neg_mem _ hu)
      (Submodule.tmul_mem_baseChange_of_mem 1 b.principalCoroot.2)
  have hyR : ∀ r : ℤ, r < 0 → b.gradeProjA R r yR = 0 :=
    fun r hr ↦ b.gradeProjA_of_mem_ne R (by omega) hyR_0
  have heqR := b.expAdA_stationaryDSPairAuxA R hh₀R hyR
  set pR := b.stationaryDSPairAuxA R h₀R yR b.gradeBound
  have heqK := congrArg f heqR
  rw [b.map_expAdA R φ] at heqK
  have hfuniv : f b.univCartanElem = (1 : K) ⊗ₜ[K] (x : L) := by
    rw [univCartanElem, map_sum]
    have hx_sum : ∑ i : ι, b.cartanBasis.equivFun x i • b.h i = (x : L) := by
      have h2 := congrArg (Submodule.subtype (H : Submodule K L)) (b.cartanBasis.sum_equivFun x)
      rw [map_sum] at h2
      exact (Finset.sum_congr rfl fun i _ ↦ by
        change _ = b.cartanBasis.equivFun x i • (b.cartanBasis i : L)
        rw [b.coe_cartanBasis]).trans h2
    conv_rhs => rw [← hx_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change f ((X i : R) ⊗ₜ[K] b.h i) = (1 : K) ⊗ₜ[K] (b.cartanBasis.equivFun x i • b.h i)
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hfy : f yR = (1 : K) ⊗ₜ[K] (-(x : L) - (b.principalCoroot : L)) := by
    simp only [yR, map_sub, map_neg, hfuniv, f, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      map_one]
    rw [← TensorProduct.tmul_neg, ← TensorProduct.tmul_sub]
  rw [map_add, map_add, map_add, show f ((1 : R) ⊗ₜ[K] b.principalF) = (1 : K) ⊗ₜ[K] b.principalF by
      simp [f], hfy, show f h₀R = (1 : K) ⊗ₜ[K] (-(b.principalCoroot : L)) by simp [h₀R, f]] at heqK
  have hfX : f pR.1 ∈ b.posNilradicalA K := by
    rw [b.posNilradicalA_def K]
    exact hf_mem _ (b.posNilradicalA_def R ▸ (b.stationaryDSPairAuxA_mem R h₀R yR b.gradeBound).1)
  have hfS : f pR.2 ∈ b.kostantSliceDirA K := by
    rw [b.kostantSliceDirA_def K]
    exact hf_mem _
      (b.kostantSliceDirA_def R ▸ (b.stationaryDSPairAuxA_mem R h₀R yR b.gradeBound).2.2.1)
  have hh₀K : (1 : K) ⊗ₜ[K] (-(b.principalCoroot : L)) ∈ cartanA (H := H) K := by
    rw [cartanA_def]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.neg_mem _ b.principalCoroot.2)
  have hyK : ∀ r : ℤ, r < 0 →
      b.gradeProjA K r ((1 : K) ⊗ₜ[K] (-(x : L) - (b.principalCoroot : L))) = 0 := fun r hr ↦ by
    rw [gradeProjA_tmul, b.gradeProj_of_mem_ne (by omega : (0 : ℤ) ≠ r)
      (by rw [b.principalGrade_zero_eq]
          exact Submodule.sub_mem _ (Submodule.neg_mem _ x.2) b.principalCoroot.2),
      TensorProduct.tmul_zero]
  have huniq := (b.existsUnique_stationaryDSA K hh₀K hyK).unique
    (y₁ := (f pR.1, f pR.2))
    (y₂ := b.stationaryDSPairAuxA K
      ((1 : K) ⊗ₜ[K] (-(b.principalCoroot : L)))
      ((1 : K) ⊗ₜ[K] (-(x : L) - (b.principalCoroot : L))) b.gradeBound)
    ⟨hfX, hfS, heqK⟩
    ⟨(b.stationaryDSPairAuxA_mem K _ _ b.gradeBound).1,
     (b.stationaryDSPairAuxA_mem K _ _ b.gradeBound).2.2.1,
     b.expAdA_stationaryDSPairAuxA K hh₀K hyK⟩
  rw [b.stationaryDSPairAuxA_K_eq x] at huniq
  have hS_eq : f pR.2 = (1 : K) ⊗ₜ[K] b.stationaryDSSlice x := (Prod.ext_iff.mp huniq).2
  have hcoord : ∀ U : R ⊗[K] L,
      φ (b.kostantSliceCoordA R a U) = b.kostantSliceCoordA K a (f U) := by
    intro U
    induction U using TensorProduct.inductionOn with
    | tmul q u =>
      change φ (b.kostantSliceCoordA R a (q ⊗ₜ[K] u)) = b.kostantSliceCoordA K a (φ q ⊗ₜ[K] u)
      rw [b.kostantSliceCoordA_tmul, b.kostantSliceCoordA_tmul, map_smul]
    | add U₁ U₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
  rw [← MvPolynomial.aeval_eq_eval]
  change φ (b.kostantSliceCoordA R a pR.2) = b.stationaryDSCoord a x
  rw [hcoord, hS_eq, b.kostantSliceCoordA_tmul, smul_eq_mul, mul_one, stationaryDSCoord]

end StationaryPoly

end LieAlgebra.Basis
