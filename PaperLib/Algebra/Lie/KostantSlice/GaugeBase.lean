module

public import PaperLib.Algebra.Lie.KostantSlice.Basic
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Lie.InnerAutomorphism

import Mathlib.Algebra.DirectSum.Module

/-!
# Principal-Grading Projections, Nilpotency, and Gauge Transformation

This module provides the grading-projection, uniform-nilpotency, and Drinfeld--Sokolov gauge
transformation infrastructure on `L` and on base-changed Lie algebras `A ⊗_K L`:

1. **Graded projections and splittings**: `b.gradeProj m : L →ₗ[K] L` onto `b.principalGrade m`,
   finite support bound `b.gradeBound`, and the `K`-linear isomorphisms `b.adPrincipalFOneEquiv`
   (`L_1 ≃ H`) and `b.dsStepEquiv m hm` (`L_{m+1} × (𝔰 ∩ L_m) ≃ L_m` for `1 ≤ m`).
2. **Base-changed grading and uniform nilpotency**: `b.principalGradeA A m`, `b.posNilradicalA A`,
   `b.kostantSliceDirA A`, `b.cartanA A`, `b.gradeProjA A m`, and uniform nilpotency
   `(ad X) ^ (2 * b.gradeBound + 1) = 0` for `X ∈ b.posNilradicalA A` (and `X ∈ b.posNilradical`).
3. **Derivations and the differential gauge transformation**: `derivTensor K L A D`,
   `b.expAdA A X U`, and `b.gaugeTransform A D X U`, with naturality under `K`-algebra maps and
   the graded induction congruence `gradeProjA_gaugeTransform_sub_lie_congr`.
-/

public section

open LieAlgebra LieModule Module TauCeti TensorProduct

namespace LieAlgebra.Basis

universe u v w

variable {K : Type u} {L : Type v} {ι : Type w}
  [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [Fintype ι] (b : LieAlgebra.Basis ι H)

/-! ### Section 1: Principal-grading bound, projections, and splittings -/

section GradingTools

/-- A canonical finite bound `M` such that `b.principalGrade m = ⊥` whenever `|m| > M`. -/
noncomputable def gradeBound : ℕ :=
  Classical.choose b.exists_principalGrade_eq_bot

/-- Every principal grading piece outside `[-b.gradeBound, b.gradeBound]` is `⊥`. -/
theorem principalGrade_eq_bot_of_gradeBound_lt {m : ℤ} (hm : (b.gradeBound : ℤ) < |m|) :
    b.principalGrade m = ⊥ :=
  Classical.choose_spec b.exists_principalGrade_eq_bot m hm

/-- Every principal grading piece above `b.gradeBound` is `⊥`. -/
theorem principalGrade_eq_bot_of_gt_gradeBound {m : ℤ} (hm : (b.gradeBound : ℤ) < m) :
    b.principalGrade m = ⊥ :=
  b.principalGrade_eq_bot_of_gradeBound_lt (lt_of_lt_of_le hm (le_abs_self m))

/-- Every principal grading piece below `-b.gradeBound` is `⊥`. -/
theorem principalGrade_eq_bot_of_lt_neg_gradeBound {m : ℤ} (hm : m < -(b.gradeBound : ℤ)) :
    b.principalGrade m = ⊥ :=
  b.principalGrade_eq_bot_of_gradeBound_lt (by rw [abs_of_neg (by omega)]; omega)

/-- The `K`-linear equivalence `L ≃ ⨁_{m : ℤ} L_m` from the internal principal grading. -/
noncomputable def gradeEquiv : L ≃ₗ[K] DirectSum ℤ fun m : ℤ ↦ ↥(b.principalGrade m) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap b.principalGrade)
    b.isInternal_principalGrade).symm

/-- Projection onto the degree-`m` principal grading piece `L_m ⊆ L`. -/
noncomputable def gradeProj (m : ℤ) : L →ₗ[K] L :=
  (b.principalGrade m).subtype ∘ₗ
    (DirectSum.component K ℤ (fun k ↦ ↥(b.principalGrade k)) m) ∘ₗ
    b.gradeEquiv.toLinearMap

/-- `gradeProj m x` always lies in `b.principalGrade m`. -/
theorem gradeProj_mem (m : ℤ) (x : L) : b.gradeProj m x ∈ b.principalGrade m :=
  (DirectSum.component K ℤ (fun k ↦ ↥(b.principalGrade k)) m (b.gradeEquiv x)).2

/-- `gradeProj m` vanishes outside `[-b.gradeBound, b.gradeBound]`. -/
theorem gradeProj_eq_zero_of_gradeBound_lt {m : ℤ} (hm : (b.gradeBound : ℤ) < |m|) (x : L) :
    b.gradeProj m x = 0 := by
  have hmem := b.gradeProj_mem m x
  rw [b.principalGrade_eq_bot_of_gradeBound_lt hm, Submodule.mem_bot] at hmem
  exact hmem

/-- `gradeProj m` acts as the identity on `L_m` and kills `L_n` for `n ≠ m`. -/
theorem gradeProj_of_mem {m n : ℤ} {x : L} (hx : x ∈ b.principalGrade n) :
    b.gradeProj m x = if n = m then x else 0 := by
  have hdec : b.gradeEquiv x = DirectSum.lof K ℤ (fun k ↦ ↥(b.principalGrade k)) n ⟨x, hx⟩ := by
    apply b.gradeEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change x = DirectSum.coeLinearMap b.principalGrade
      (DirectSum.lof K ℤ (fun k ↦ ↥(b.principalGrade k)) n ⟨x, hx⟩)
    rw [DirectSum.coeLinearMap_lof]
  simp only [gradeProj, LinearMap.comp_apply, LinearEquiv.coe_coe, hdec, Submodule.coe_subtype]
  change ((DirectSum.lof K ℤ (fun k ↦ ↥(b.principalGrade k)) n ⟨x, hx⟩ m :
      b.principalGrade m) : L) = if n = m then x else 0
  rw [DirectSum.lof_eq_of, DirectSum.of_apply]
  by_cases hnm : n = m
  · subst hnm
    simp
  · simp [hnm]

/-- `gradeProj m` is the identity on `b.principalGrade m`. -/
@[simp]
theorem gradeProj_of_mem_same {m : ℤ} {x : L} (hx : x ∈ b.principalGrade m) :
    b.gradeProj m x = x := by
  simp [b.gradeProj_of_mem hx]

/-- `gradeProj m` kills `b.principalGrade n` for `n ≠ m`. -/
theorem gradeProj_of_mem_ne {m n : ℤ} (hnm : n ≠ m) {x : L} (hx : x ∈ b.principalGrade n) :
    b.gradeProj m x = 0 := by
  simp [b.gradeProj_of_mem hx, hnm]

/-- Every `x : L` is the sum of its principal grading components over `[-M, M]`. -/
theorem sum_gradeProj (x : L) :
    ∑ m ∈ Finset.Icc (-(b.gradeBound : ℤ)) (b.gradeBound : ℤ), b.gradeProj m x = x := by
  classical
  have hsum : ∑ m ∈ (b.gradeEquiv x).support, b.gradeProj m x = x := by
    have h1 := DirectSum.coeLinearMap_eq_dfinsuppSum b.principalGrade (b.gradeEquiv x)
    have h2 : DirectSum.coeLinearMap b.principalGrade (b.gradeEquiv x) = x :=
      b.gradeEquiv.symm_apply_apply x
    rw [h2] at h1
    conv_rhs => rw [h1, DFinsupp.sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rfl
  calc ∑ m ∈ Finset.Icc (-(b.gradeBound : ℤ)) (b.gradeBound : ℤ), b.gradeProj m x
      = ∑ m ∈ (b.gradeEquiv x).support, b.gradeProj m x := by
        refine (Finset.sum_subset (f := fun m : ℤ ↦ b.gradeProj m x)
          (fun m hm ↦ ?_) (fun m _ hm ↦ ?_)).symm
        · rw [Finset.mem_Icc]
          by_contra hnot
          have hgt : (b.gradeBound : ℤ) < |m| := by
            rcases le_or_gt 0 m with hm0 | hm0
            · rw [abs_of_nonneg hm0]; omega
            · rw [abs_of_neg hm0]; omega
          have h0 := b.gradeProj_eq_zero_of_gradeBound_lt hgt x
          have hmem : (b.gradeEquiv x) m ≠ 0 := DFinsupp.mem_support_iff.mp hm
          exact hmem (Subtype.ext h0)
        · have h0 : (b.gradeEquiv x) m = 0 := DFinsupp.notMem_support_iff.mp hm
          change (((b.gradeEquiv x) m : b.principalGrade m) : L) = 0
          rw [h0]
          rfl
    _ = x := hsum

/-- Two elements of `L` with the same principal grading projections are equal. -/
theorem ext_gradeProj {x y : L} (h : ∀ m : ℤ, b.gradeProj m x = b.gradeProj m y) : x = y := by
  rw [← b.sum_gradeProj x, ← b.sum_gradeProj y]
  exact Finset.sum_congr rfl fun m _ ↦ h m

/-- Membership in `b.posNilradical` is equivalent to vanishing of all nonpositive projections. -/
theorem mem_posNilradical_iff_gradeProj {x : L} :
    x ∈ b.posNilradical ↔ ∀ m : ℤ, m ≤ 0 → b.gradeProj m x = 0 := by
  rw [← LieSubalgebra.mem_toSubmodule, b.posNilradical_eq_iSup_principalGrade]
  constructor
  · intro hx m hm
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hx
    rcases hx with ⟨f, hf, rfl⟩
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact b.gradeProj_of_mem_ne (by omega) (hf k)
  · intro hx
    rw [← b.sum_gradeProj x]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hm : m ≤ 0
    · rw [hx m hm]; exact Submodule.zero_mem _
    · have hcast : (((m - 1).toNat + 1 : ℕ) : ℤ) = m := by omega
      have hmem : b.gradeProj m x ∈ b.principalGrade (((m - 1).toNat + 1 : ℕ) : ℤ) := by
        rw [hcast]; exact b.gradeProj_mem m x
      exact Submodule.mem_iSup_of_mem (m - 1).toNat hmem

/-- `b.gradeProj (m + 1) ⁅principalE, x⁆ = ⁅principalE, b.gradeProj m x⁆`. -/
theorem gradeProj_lie_principalE (m : ℤ) (x : L) :
    b.gradeProj (m + 1) ⁅b.principalE, x⁆ = ⁅b.principalE, b.gradeProj m x⁆ := by
  conv_lhs => rw [← b.sum_gradeProj x]
  rw [lie_sum, map_sum]
  by_cases hm : m ∈ Finset.Icc (-(b.gradeBound : ℤ)) (b.gradeBound : ℤ)
  · rw [Finset.sum_eq_single m]
    · have hmem : ⁅b.principalE, b.gradeProj m x⁆ ∈ b.principalGrade (1 + m) :=
        b.lie_mem_principalGrade b.principalE_mem_principalGrade_one (b.gradeProj_mem m x)
      rw [add_comm 1 m] at hmem
      exact b.gradeProj_of_mem_same hmem
    · intro k _ hkm
      have hmem : ⁅b.principalE, b.gradeProj k x⁆ ∈ b.principalGrade (1 + k) :=
        b.lie_mem_principalGrade b.principalE_mem_principalGrade_one (b.gradeProj_mem k x)
      exact b.gradeProj_of_mem_ne (by omega) hmem
    · intro hm'; exact absurd hm hm'
  · have hgt : (b.gradeBound : ℤ) < |m| := by
      rw [Finset.mem_Icc] at hm
      rcases le_or_gt 0 m with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg h0]; omega
    rw [b.gradeProj_eq_zero_of_gradeBound_lt hgt x, lie_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k ≠ m := fun heq ↦ hm (heq ▸ hk)
    have hmem : ⁅b.principalE, b.gradeProj k x⁆ ∈ b.principalGrade (1 + k) :=
      b.lie_mem_principalGrade b.principalE_mem_principalGrade_one (b.gradeProj_mem k x)
    exact b.gradeProj_of_mem_ne (by omega) hmem

/-- Membership in `b.kostantSliceDir` is equivalent to every projection lying in `𝔰 ∩ L_m`. -/
theorem mem_kostantSliceDir_iff_gradeProj {x : L} :
    x ∈ b.kostantSliceDir ↔
      (∀ m : ℤ, m ≤ 0 → b.gradeProj m x = 0) ∧
      (∀ m : ℤ, 1 ≤ m → b.gradeProj m x ∈ b.kostantSliceDir ⊓ b.principalGrade m) := by
  constructor
  · intro hx
    have hpos : x ∈ b.posNilradical := b.kostantSliceDir_le_posNilradical hx
    refine ⟨b.mem_posNilradical_iff_gradeProj.mp hpos, fun m _ ↦ ?_⟩
    refine ⟨?_, b.gradeProj_mem m x⟩
    change b.gradeProj m x ∈ b.kostantSliceDir
    rw [b.mem_kostantSliceDir, ← b.gradeProj_lie_principalE m x,
      b.mem_kostantSliceDir.mp hx, map_zero]
  · rintro ⟨h0, h1⟩
    rw [← b.sum_gradeProj x]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hm : m ≤ 0
    · rw [h0 m hm]; exact Submodule.zero_mem _
    · exact (h1 m (by omega)).1

/-- The `K`-linear isomorphism `L_1 ≃ H` given by `x ↦ ⁅x, F_pr⁆`. -/
noncomputable def adPrincipalFOneEquiv : b.principalGrade 1 ≃ₗ[K] H := by
  let f : b.principalGrade 1 →ₗ[K] H :=
    { toFun := fun x ↦ ⟨⁅(x : L), b.principalF⁆, by
        have hmem : ⁅(x : L), b.principalF⁆ ∈ b.principalGrade 0 := by
          simpa using b.lie_mem_principalGrade x.2 b.principalF_mem_principalGrade_neg_one
        rwa [b.principalGrade_zero_eq] at hmem⟩
      map_add' := fun x y ↦ Subtype.ext (add_lie _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (smul_lie _ _ _) }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ⁅b.principalF, (x : L)⁆ = 0 := by
      have h1 : ⁅(x : L), b.principalF⁆ = 0 := congrArg Subtype.val hx
      rw [← lie_skew, h1, neg_zero]
    have hdisj := b.disjoint_ker_ad_principalF_principalGrade (m := 1) le_rfl
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj x.1 h0 x.2)
  have hsurj : Function.Surjective f := by
    intro y
    have hy : (y : L) ∈ (b.principalGrade 1).map (ad K L b.principalF) := by
      rw [b.map_ad_principalF_principalGrade_one, b.principalGrade_zero_eq]
      exact y.2
    obtain ⟨x, hx1, hxF⟩ := Submodule.mem_map.mp hy
    refine ⟨⟨-x, Submodule.neg_mem _ hx1⟩, Subtype.ext ?_⟩
    simpa [f, lie_skew] using hxF
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- Evaluation formula for `adPrincipalFOneEquiv`. -/
@[simp]
theorem coe_adPrincipalFOneEquiv (x : b.principalGrade 1) :
    (b.adPrincipalFOneEquiv x : L) = ⁅(x : L), b.principalF⁆ := by
  dsimp [adPrincipalFOneEquiv]
  rfl

/-- The `K`-linear isomorphism `L_{m+1} × (𝔰 ∩ L_m) ≃ L_m` given by `(u, v) ↦ v - ⁅u, F_pr⁆`
for `1 ≤ m`. -/
noncomputable def dsStepEquiv (m : ℤ) (hm : 1 ≤ m) :
    (b.principalGrade (m + 1) × ↥(b.kostantSliceDir ⊓ b.principalGrade m)) ≃ₗ[K]
      b.principalGrade m := by
  let f : (b.principalGrade (m + 1) × ↥(b.kostantSliceDir ⊓ b.principalGrade m)) →ₗ[K]
      b.principalGrade m :=
    { toFun := fun p ↦ ⟨(p.2 : L) - ⁅(p.1 : L), b.principalF⁆, by
        refine Submodule.sub_mem _ p.2.2.2 ?_
        have h1 := b.lie_mem_principalGrade p.1.2 b.principalF_mem_principalGrade_neg_one
        simpa using h1⟩
      map_add' := fun p q ↦ Subtype.ext (by simp [add_lie]; abel)
      map_smul' := fun c p ↦ Subtype.ext (by simp [smul_lie, smul_sub]) }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ h0
    have heq : (v : L) = ⁅(u : L), b.principalF⁆ := sub_eq_zero.mp (congrArg Subtype.val h0)
    have hv_range : (v : L) ∈ (b.principalGrade (m + 1)).map (ad K L b.principalF) := by
      refine Submodule.mem_map.mpr ⟨-u.1, Submodule.neg_mem _ u.2, ?_⟩
      simp [heq, lie_skew]
    have hv0 : (v : L) = 0 :=
      Submodule.disjoint_def.mp (b.disjoint_map_ad_principalF_kostantSliceDir m)
        v.1 hv_range v.2
    have huF : ⁅b.principalF, (u : L)⁆ = 0 := by
      rw [← lie_skew, ← heq, hv0, neg_zero]
    have hu0 : (u : L) = 0 :=
      Submodule.disjoint_def.mp (b.disjoint_ker_ad_principalF_principalGrade (m := m + 1)
        (by omega)) u.1 huF u.2
    exact Prod.ext (Subtype.ext hu0) (Subtype.ext hv0)
  have hsurj : Function.Surjective f := by
    intro w
    have hw : (w : L) ∈ (b.principalGrade (m + 1)).map (ad K L b.principalF) ⊔
        (b.kostantSliceDir ⊓ b.principalGrade m) := by
      rw [← b.principalGrade_eq_map_ad_principalF_sup_kostantSliceDir m]
      exact w.2
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hw
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy
    refine ⟨(⟨u, hu⟩, ⟨z, hz⟩), Subtype.ext ?_⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, ← hyz, ad_apply]
    rw [← lie_skew, sub_neg_eq_add, add_comm]
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- Evaluation formula for `dsStepEquiv`. -/
@[simp]
theorem coe_dsStepEquiv (m : ℤ) (hm : 1 ≤ m)
    (p : b.principalGrade (m + 1) × ↥(b.kostantSliceDir ⊓ b.principalGrade m)) :
    (b.dsStepEquiv m hm p : L) = (p.2 : L) - ⁅(p.1 : L), b.principalF⁆ := by
  dsimp [dsStepEquiv]
  rfl

end GradingTools

/-! ### Section 2: Base-changed grading, nilpotency, and gauge transformation -/

section BaseChange

variable (A : Type*) [CommRing A] [Algebra K A]

/-- The degree-`m` principal grading piece `A ⊗_K L_m ⊆ A ⊗_K L`. -/
noncomputable def principalGradeA (m : ℤ) : Submodule A (A ⊗[K] L) :=
  (b.principalGrade m).baseChange A

/-- Definitional equality for `principalGradeA`. -/
theorem principalGradeA_def (m : ℤ) :
    b.principalGradeA A m = (b.principalGrade m).baseChange A := by rw [principalGradeA]

/-- The positive nilradical `n⁺_A := A ⊗_K n⁺ ⊆ A ⊗_K L` as an `A`-submodule. -/
noncomputable def posNilradicalA : Submodule A (A ⊗[K] L) :=
  (b.posNilradical : Submodule K L).baseChange A

/-- Definitional equality for `posNilradicalA`. -/
theorem posNilradicalA_def :
    b.posNilradicalA A = (b.posNilradical : Submodule K L).baseChange A := by rw [posNilradicalA]

/-- The Kostant slice direction `𝔰_A := A ⊗_K 𝔰 ⊆ A ⊗_K L` as an `A`-submodule. -/
noncomputable def kostantSliceDirA : Submodule A (A ⊗[K] L) :=
  b.kostantSliceDir.baseChange A

/-- Definitional equality for `kostantSliceDirA`. -/
theorem kostantSliceDirA_def :
    b.kostantSliceDirA A = b.kostantSliceDir.baseChange A := by rw [kostantSliceDirA]

/-- The Cartan subalgebra `H_A := A ⊗_K H ⊆ A ⊗_K L` as an `A`-submodule. -/
noncomputable def cartanA : Submodule A (A ⊗[K] L) :=
  (H : Submodule K L).baseChange A

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
/-- Definitional equality for `cartanA`. -/
theorem cartanA_def :
    cartanA (H := H) A = (H : Submodule K L).baseChange A := by rw [cartanA]

/-- Projection onto the degree-`m` piece of `A ⊗_K L`, obtained by base-changing `b.gradeProj m`. -/
noncomputable def gradeProjA (m : ℤ) : A ⊗[K] L →ₗ[A] A ⊗[K] L :=
  (b.gradeProj m).baseChange A

/-- Definitional equality for `gradeProjA`. -/
theorem gradeProjA_def (m : ℤ) :
    b.gradeProjA A m = (b.gradeProj m).baseChange A := by rw [gradeProjA]

/-- `gradeProjA` on a pure tensor acts on the second factor. -/
@[simp]
theorem gradeProjA_tmul (m : ℤ) (a : A) (x : L) :
    b.gradeProjA A m (a ⊗ₜ[K] x) = a ⊗ₜ[K] b.gradeProj m x := by
  simp [gradeProjA]

/-- `gradeProjA` vanishes outside `[-b.gradeBound, b.gradeBound]`. -/
theorem gradeProjA_eq_zero_of_gradeBound_lt {m : ℤ} (hm : (b.gradeBound : ℤ) < |m|)
    (U : A ⊗[K] L) : b.gradeProjA A m U = 0 := by
  induction U using TensorProduct.inductionOn with
  | tmul a x => rw [gradeProjA_tmul, b.gradeProj_eq_zero_of_gradeBound_lt hm, tmul_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- `gradeProjA m U` always lies in `b.principalGradeA A m`. -/
theorem gradeProjA_mem (m : ℤ) (U : A ⊗[K] L) : b.gradeProjA A m U ∈ b.principalGradeA A m := by
  induction U using TensorProduct.inductionOn with
  | tmul a x => exact Submodule.tmul_mem_baseChange_of_mem a (b.gradeProj_mem m x)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- `gradeProjA m` acts as the identity on `b.principalGradeA A m` and kills `principalGradeA A n`
for `n ≠ m`. -/
theorem gradeProjA_of_mem {m n : ℤ} {U : A ⊗[K] L} (hU : U ∈ b.principalGradeA A n) :
    b.gradeProjA A m U = if n = m then U else 0 := by
  rw [principalGradeA, Submodule.baseChange_eq_span] at hU
  induction hU using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    change b.gradeProjA A m ((1 : A) ⊗ₜ[K] y) = _
    rw [gradeProjA_tmul, b.gradeProj_of_mem hy]
    split_ifs <;> simp
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy]
    split_ifs <;> simp
  | smul a x _ hx =>
    rw [map_smul, hx]
    split_ifs <;> simp

/-- `gradeProjA m` is the identity on `b.principalGradeA A m`. -/
@[simp]
theorem gradeProjA_of_mem_same {m : ℤ} {U : A ⊗[K] L} (hU : U ∈ b.principalGradeA A m) :
    b.gradeProjA A m U = U := by
  simp [b.gradeProjA_of_mem A hU]

/-- `gradeProjA m` kills `b.principalGradeA A n` for `n ≠ m`. -/
theorem gradeProjA_of_mem_ne {m n : ℤ} (hnm : n ≠ m) {U : A ⊗[K] L}
    (hU : U ∈ b.principalGradeA A n) : b.gradeProjA A m U = 0 := by
  simp [b.gradeProjA_of_mem A hU, hnm]

/-- Every element of `A ⊗_K L` is the sum of its principal grading projections over `[-M, M]`. -/
theorem sum_gradeProjA (U : A ⊗[K] L) :
    ∑ m ∈ Finset.Icc (-(b.gradeBound : ℤ)) (b.gradeBound : ℤ), b.gradeProjA A m U = U := by
  induction U using TensorProduct.inductionOn with
  | tmul a x =>
    simp_rw [gradeProjA_tmul, ← TensorProduct.tmul_sum, b.sum_gradeProj]
  | add x y hx hy =>
    simp_rw [map_add, Finset.sum_add_distrib, hx, hy]

/-- Extensionality by principal grading projections on `A ⊗_K L`. -/
theorem ext_gradeProjA {U V : A ⊗[K] L}
    (h : ∀ m : ℤ, b.gradeProjA A m U = b.gradeProjA A m V) : U = V := by
  rw [← b.sum_gradeProjA A U, ← b.sum_gradeProjA A V]
  exact Finset.sum_congr rfl fun m _ ↦ h m

/-- The Lie bracket respects the base-changed principal grading. -/
theorem lie_mem_principalGradeA {m n : ℤ} {U V : A ⊗[K] L}
    (hU : U ∈ b.principalGradeA A m) (hV : V ∈ b.principalGradeA A n) :
    ⁅U, V⁆ ∈ b.principalGradeA A (m + n) := by
  rw [principalGradeA, Submodule.baseChange_eq_span] at hU hV
  induction hU using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    induction hV using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      change ⁅(1 : A) ⊗ₜ[K] u, (1 : A) ⊗ₜ[K] v⁆ ∈ _
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
      exact Submodule.tmul_mem_baseChange_of_mem 1 (b.lie_mem_principalGrade hu hv)
    | zero => simp
    | add y₁ y₂ _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
    | smul a y _ h1 => rw [lie_smul]; exact Submodule.smul_mem _ a h1
  | zero => simp
  | add x₁ x₂ _ _ h1 h2 => rw [add_lie]; exact Submodule.add_mem _ h1 h2
  | smul a x _ h1 => rw [smul_lie]; exact Submodule.smul_mem _ a h1

/-- Membership in `b.posNilradicalA A` is equivalent to vanishing of all nonpositive projections. -/
theorem mem_posNilradicalA_iff_gradeProjA {U : A ⊗[K] L} :
    U ∈ b.posNilradicalA A ↔ ∀ m : ℤ, m ≤ 0 → b.gradeProjA A m U = 0 := by
  constructor
  · intro hU m hm
    rw [posNilradicalA, Submodule.baseChange_eq_span] at hU
    induction hU using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      change b.gradeProjA A m ((1 : A) ⊗ₜ[K] y) = 0
      rw [gradeProjA_tmul, b.mem_posNilradical_iff_gradeProj.mp hy m hm, tmul_zero]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | smul a _ _ h1 => rw [map_smul, h1, smul_zero]
  · intro hU
    rw [← b.sum_gradeProjA A U]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hm : m ≤ 0
    · rw [hU m hm]; exact Submodule.zero_mem _
    · have hle : b.principalGradeA A m ≤ b.posNilradicalA A :=
        Submodule.baseChange_mono A (b.principalGrade_le_posNilradical (by omega))
      exact hle (b.gradeProjA_mem A m U)

/-- `b.posNilradicalA A` is closed under the Lie bracket. -/
theorem lie_mem_posNilradicalA {U V : A ⊗[K] L}
    (hU : U ∈ b.posNilradicalA A) (hV : V ∈ b.posNilradicalA A) :
    ⁅U, V⁆ ∈ b.posNilradicalA A := by
  rw [b.mem_posNilradicalA_iff_gradeProjA]
  intro m hm
  rw [← b.sum_gradeProjA A U, ← b.sum_gradeProjA A V, sum_lie, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [lie_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hi : i ≤ 0
  · rw [(b.mem_posNilradicalA_iff_gradeProjA A).mp hU i hi, zero_lie, map_zero]
  · by_cases hj : j ≤ 0
    · rw [(b.mem_posNilradicalA_iff_gradeProjA A).mp hV j hj, lie_zero, map_zero]
    · exact b.gradeProjA_of_mem_ne A (by omega)
        (b.lie_mem_principalGradeA A (b.gradeProjA_mem A i U) (b.gradeProjA_mem A j V))

/-- `b.kostantSliceDirA A ≤ b.posNilradicalA A`. -/
theorem kostantSliceDirA_le_posNilradicalA :
    b.kostantSliceDirA A ≤ b.posNilradicalA A :=
  Submodule.baseChange_mono A b.kostantSliceDir_le_posNilradical

/-- `b.principalGradeA A 0 = cartanA (H := H) A`. -/
theorem principalGradeA_zero_eq : b.principalGradeA A 0 = cartanA (H := H) A := by
  dsimp [principalGradeA, cartanA]
  rw [b.principalGrade_zero_eq]

/-- Strict-positivity grading shift: if `X ∈ n⁺_A` and `U ∈ ⨁_{r ≥ k} (L_A)_r`, then
`⁅X, U⁆ ∈ ⨁_{r ≥ k + 1} (L_A)_r`. -/
theorem gradeProjA_lie_eq_zero_of_le {X U : A ⊗[K] L} {k m : ℤ}
    (hX : X ∈ b.posNilradicalA A)
    (hU : ∀ r : ℤ, r < k → b.gradeProjA A r U = 0) (hm : m < k + 1) :
    b.gradeProjA A m ⁅X, U⁆ = 0 := by
  rw [← b.sum_gradeProjA A X, ← b.sum_gradeProjA A U, sum_lie, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [lie_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hi : i ≤ 0
  · rw [(b.mem_posNilradicalA_iff_gradeProjA A).mp hX i hi, zero_lie, map_zero]
  · by_cases hj : j < k
    · rw [hU j hj, lie_zero, map_zero]
    · exact b.gradeProjA_of_mem_ne A (by omega)
        (b.lie_mem_principalGradeA A (b.gradeProjA_mem A i X) (b.gradeProjA_mem A j U))

/-- Iterated strict-positivity grading shift for `(ad X)^p U`. -/
theorem gradeProjA_ad_pow_eq_zero_of_le {X U : A ⊗[K] L} (hX : X ∈ b.posNilradicalA A) :
    ∀ (p : ℕ) (k m : ℤ),
      (∀ r : ℤ, r < k → b.gradeProjA A r U = 0) → m < k + (p : ℤ) →
        b.gradeProjA A m (((ad A (A ⊗[K] L) X) ^ p) U) = 0
  | 0, k, m, hU, hm => by simpa using hU m (by omega)
  | p + 1, k, m, hU, hm => by
    rw [pow_succ', mul_apply_eq_comp, ad_apply]
    exact b.gradeProjA_lie_eq_zero_of_le A hX
      (fun r hr ↦ gradeProjA_ad_pow_eq_zero_of_le hX p k r hU hr) (by omega)

/-- **Uniform nilpotency of `ad X` on `A ⊗_K L`**: for every `X ∈ n⁺_A`,
`(ad X) ^ (2 * b.gradeBound + 1) = 0`. -/
theorem ad_pow_eq_zero_of_mem_posNilradicalA {X : A ⊗[K] L} (hX : X ∈ b.posNilradicalA A) :
    (ad A (A ⊗[K] L) X) ^ (2 * b.gradeBound + 1) = 0 := by
  refine LinearMap.ext fun U ↦ ?_
  rw [LinearMap.zero_apply]
  apply b.ext_gradeProjA A
  intro m
  rw [map_zero]
  by_cases hm : (b.gradeBound : ℤ) < |m|
  · exact b.gradeProjA_eq_zero_of_gradeBound_lt A hm _
  · refine b.gradeProjA_ad_pow_eq_zero_of_le A hX (2 * b.gradeBound + 1)
      (-(b.gradeBound : ℤ)) m (fun r hr ↦ b.gradeProjA_eq_zero_of_gradeBound_lt A
        (by rw [abs_of_neg (by omega)]; omega) U) ?_
    have hmle : m ≤ (b.gradeBound : ℤ) := le_trans (le_abs_self m) (not_lt.mp hm)
    omega

/-- `ad X` is nilpotent on `A ⊗_K L` for every `X ∈ n⁺_A`. -/
theorem isNilpotent_ad_of_mem_posNilradicalA {X : A ⊗[K] L} (hX : X ∈ b.posNilradicalA A) :
    IsNilpotent (ad A (A ⊗[K] L) X) :=
  ⟨2 * b.gradeBound + 1, b.ad_pow_eq_zero_of_mem_posNilradicalA A hX⟩

/-- `ad X` is nilpotent on `L` for every `X ∈ n⁺`, with `(ad X) ^ (2 * b.gradeBound + 1) = 0`. -/
theorem ad_pow_eq_zero_of_mem_posNilradical {X : L} (hX : X ∈ b.posNilradical) :
    (ad K L X) ^ (2 * b.gradeBound + 1) = 0 := by
  let e : K ⊗[K] L ≃ₗ⁅K⁆ L :=
    { TensorProduct.lid K L with
      map_lie' := fun {x y} ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul a u =>
          induction y using TensorProduct.inductionOn with
          | tmul c v =>
            simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearEquiv.toFun_eq_coe,
              TensorProduct.lid_tmul, smul_lie, lie_smul, smul_smul, mul_comm]
          | add y₁ y₂ h1 h2 =>
            simp only [LinearEquiv.toFun_eq_coe] at h1 h2 ⊢
            rw [lie_add, map_add, h1, h2, map_add, lie_add]
        | add x₁ x₂ h1 h2 =>
          simp only [LinearEquiv.toFun_eq_coe] at h1 h2 ⊢
          rw [add_lie, map_add, h1, h2, map_add, add_lie] }
  have hX' : (1 : K) ⊗ₜ[K] X ∈ b.posNilradicalA K :=
    Submodule.tmul_mem_baseChange_of_mem 1 hX
  have hpow := b.ad_pow_eq_zero_of_mem_posNilradicalA K hX'
  have he_tmul : ∀ y : L, e ((1 : K) ⊗ₜ[K] y) = y := fun y ↦ by
    change TensorProduct.lid K L ((1 : K) ⊗ₜ[K] y) = y
    simp
  have hcomm : ∀ (p : ℕ) (y : L),
      e (((ad K (K ⊗[K] L) ((1 : K) ⊗ₜ[K] X)) ^ p) ((1 : K) ⊗ₜ[K] y)) =
        ((ad K L X) ^ p) y := by
    intro p y
    induction p with
    | zero => simpa using he_tmul y
    | succ p ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        ad_apply, ad_apply, e.map_lie, he_tmul, ih]
  ext y
  rw [LinearMap.zero_apply, ← hcomm (2 * b.gradeBound + 1) y, hpow,
    LinearMap.zero_apply, map_zero]

/-- `ad X` is nilpotent on `L` for every `X ∈ b.posNilradical`. -/
theorem isNilpotent_ad_of_mem_posNilradical {X : L} (hX : X ∈ b.posNilradical) :
    IsNilpotent (ad K L X) :=
  ⟨2 * b.gradeBound + 1, b.ad_pow_eq_zero_of_mem_posNilradical hX⟩

/-- Every `K`-linear derivation `D : Derivation K A A` extends to a `K`-linear map on `A ⊗_K L`
acting on the first tensor factor. -/
noncomputable def derivTensor (D : Derivation K A A) : A ⊗[K] L →ₗ[K] A ⊗[K] L :=
  D.toLinearMap.rTensor L

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
/-- `derivTensor` on a pure tensor differentiates the first factor. -/
@[simp]
theorem derivTensor_tmul (D : Derivation K A A) (a : A) (x : L) :
    derivTensor (L := L) A D (a ⊗ₜ[K] x) = D a ⊗ₜ[K] x := by
  simp [derivTensor]

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
/-- `derivTensor D` is a `K`-Lie derivation of `A ⊗_K L`. -/
theorem derivTensor_lie (D : Derivation K A A) (U V : A ⊗[K] L) :
    derivTensor (L := L) A D ⁅U, V⁆ =
      ⁅derivTensor (L := L) A D U, V⁆ + ⁅U, derivTensor (L := L) A D V⁆ := by
  induction U using TensorProduct.inductionOn with
  | tmul a x =>
    induction V using TensorProduct.inductionOn with
    | tmul c y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, derivTensor_tmul, D.leibniz,
        smul_eq_mul, add_tmul, mul_comm (D a) c]
      abel
    | add y₁ y₂ h1 h2 =>
      simp only [lie_add, map_add, h1, h2]
      abel
  | add x₁ x₂ h1 h2 =>
    simp only [add_lie, map_add, h1, h2]
    abel

/-- `derivTensor D` bundled as a `K`-Lie derivation of `A ⊗_K L`. -/
noncomputable def lieDerivTensor (D : Derivation K A A) :
    LieDerivation K (A ⊗[K] L) (A ⊗[K] L) where
  toLinearMap := derivTensor (L := L) A D
  leibniz' U V := by
    change derivTensor (L := L) A D ⁅U, V⁆ =
      ⁅U, derivTensor (L := L) A D V⁆ - ⁅V, derivTensor (L := L) A D U⁆
    rw [derivTensor_lie (L := L) A D U V, ← lie_skew V (derivTensor (L := L) A D U),
      sub_neg_eq_add, add_comm]

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
/-- Applying `lieDerivTensor A D` agrees with `derivTensor A D`. -/
@[simp]
theorem lieDerivTensor_apply (D : Derivation K A A) (U : A ⊗[K] L) :
    lieDerivTensor (L := L) A D U = derivTensor (L := L) A D U := by rfl

/-- `derivTensor D` commutes with the principal grading projections `gradeProjA`. -/
theorem gradeProjA_derivTensor (D : Derivation K A A) (m : ℤ) (U : A ⊗[K] L) :
    b.gradeProjA A m (derivTensor (L := L) A D U) =
      derivTensor (L := L) A D (b.gradeProjA A m U) := by
  induction U using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
/-- Leibniz rule for `derivTensor D` on `A`-scalar multiplication. -/
theorem derivTensor_smul (D : Derivation K A A) (a : A) (z : A ⊗[K] L) :
    derivTensor (L := L) A D (a • z) = D a • z + a • derivTensor (L := L) A D z := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    simp only [smul_tmul', derivTensor_tmul, D.leibniz, smul_eq_mul, add_tmul]
    rw [mul_comm c (D a), add_comm]
  | add z₁ z₂ h1 h2 =>
    simp only [smul_add, map_add, h1, h2]
    abel

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
/-- `derivTensor D` preserves every base-changed submodule `S.baseChange A`. -/
theorem derivTensor_mem_baseChange (D : Derivation K A A) {S : Submodule K L} {U : A ⊗[K] L}
    (hU : U ∈ S.baseChange A) : derivTensor (L := L) A D U ∈ S.baseChange A := by
  rw [Submodule.baseChange_eq_span] at hU
  induction hU using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, _, rfl⟩ := hx
    change derivTensor (L := L) A D ((1 : A) ⊗ₜ[K] y) ∈ S.baseChange A
    rw [derivTensor_tmul, D.map_one_eq_zero, zero_tmul]
    exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x hx hDx =>
    rw [derivTensor_smul]
    have hx' : x ∈ S.baseChange A := by rwa [Submodule.baseChange_eq_span]
    exact Submodule.add_mem _ (Submodule.smul_mem _ (D a) hx') (Submodule.smul_mem _ a hDx)

/-- `derivTensor D` preserves `b.posNilradicalA A`. -/
theorem derivTensor_mem_posNilradicalA (D : Derivation K A A) {U : A ⊗[K] L}
    (hU : U ∈ b.posNilradicalA A) : derivTensor (L := L) A D U ∈ b.posNilradicalA A :=
  derivTensor_mem_baseChange A D hU

/-- `derivTensor D` preserves `b.kostantSliceDirA A`. -/
theorem derivTensor_mem_kostantSliceDirA (D : Derivation K A A) {U : A ⊗[K] L}
    (hU : U ∈ b.kostantSliceDirA A) : derivTensor (L := L) A D U ∈ b.kostantSliceDirA A :=
  derivTensor_mem_baseChange A D hU

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
/-- `derivTensor D` kills `1 ⊗ₜ x`. -/
theorem derivTensor_one_tmul (D : Derivation K A A) (x : L) :
    derivTensor (L := L) A D ((1 : A) ⊗ₜ[K] x) = 0 := by
  simp

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
/-- Commuting derivations `D₁, D₂` induce commuting operators on `A ⊗_K L`. -/
theorem derivTensor_comm (D₁ D₂ : Derivation K A A)
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) (U : A ⊗[K] L) :
    derivTensor (L := L) A D₁ (derivTensor (L := L) A D₂ U) =
      derivTensor (L := L) A D₂ (derivTensor (L := L) A D₁ U) := by
  induction U using TensorProduct.inductionOn with
  | tmul a x => simp only [derivTensor_tmul, hcomm a]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The finite exponential series `exp(ad X)(U)` in `A ⊗_K L`, truncated at `2 * b.gradeBound + 1`.
For `X ∈ n⁺_A`, this coincides with `TauCeti.expAd X`. -/
noncomputable def expAdA (X U : A ⊗[K] L) : A ⊗[K] L :=
  ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
    (((k.factorial : K)⁻¹) • (1 : A)) • (((ad A (A ⊗[K] L) X) ^ k) U)

/-- Definitional expansion of `expAdA`. -/
theorem expAdA_def (X U : A ⊗[K] L) :
    b.expAdA A X U =
      ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
        (((k.factorial : K)⁻¹) • (1 : A)) • (((ad A (A ⊗[K] L) X) ^ k) U) := by
  rw [expAdA]

/-- The **differential Drinfeld--Sokolov gauge transformation**
`Gauge_D(X)(U) := exp(ad X)(U) - ∑_{k=0}^{2M} (1/(k+1)!) (ad X)^k (D X)`. -/
noncomputable def gaugeTransform (D : Derivation K A A) (X U : A ⊗[K] L) : A ⊗[K] L :=
  b.expAdA A X U -
    ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
      ((((k + 1).factorial : K)⁻¹) • (1 : A)) •
        (((ad A (A ⊗[K] L) X) ^ k) (derivTensor (L := L) A D X))

/-- Definitional expansion of `gaugeTransform`. -/
theorem gaugeTransform_def (D : Derivation K A A) (X U : A ⊗[K] L) :
    b.gaugeTransform A D X U =
      b.expAdA A X U -
        ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
          ((((k + 1).factorial : K)⁻¹) • (1 : A)) •
            (((ad A (A ⊗[K] L) X) ^ k) (derivTensor (L := L) A D X)) := by
  rw [gaugeTransform]

/-- When `D = 0`, `gaugeTransform 0 X U = expAdA X U`. -/
@[simp]
theorem gaugeTransform_zero (X U : A ⊗[K] L) :
    b.gaugeTransform A 0 X U = b.expAdA A X U := by
  have hD0 : derivTensor (L := L) A (0 : Derivation K A A) X = 0 := by
    induction X using TensorProduct.inductionOn with
    | tmul a x => simp
    | add x y hx hy => simp [hx, hy]
  simp [gaugeTransform_def, hD0]

/-- On `A ⊗_K L`, `expAdA X` agrees with `TauCeti.expAd X` when `X ∈ n⁺_A`. -/
theorem expAdA_eq_expAd {X : A ⊗[K] L} (hX : X ∈ b.posNilradicalA A) (U : A ⊗[K] L) :
    let : LieAlgebra ℚ (A ⊗[K] L) := TauCeti.ratLieAlgebra K (A ⊗[K] L)
    b.expAdA A X U = TauCeti.expAd (K := A) X
      (b.isNilpotent_ad_of_mem_posNilradicalA A hX).exists_pow_apply_eq_zero U := by
  intro instℚ
  have hzero : ((ad A (A ⊗[K] L) X) ^ (2 * b.gradeBound + 1)) U = 0 := by
    rw [b.ad_pow_eq_zero_of_mem_posNilradicalA A hX, LinearMap.zero_apply]
  erw [TauCeti.expAd_apply_eq_sum _ hzero]
  rw [expAdA]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set V := ((ad A (A ⊗[K] L) X) ^ k) U
  have hkfℚ : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hkfK : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hnsmul : k.factorial • (((k.factorial : K)⁻¹ • (1 : A)) • V) =
      k.factorial • (((k.factorial : ℚ)⁻¹ : ℚ) • V) := by
    rw [← Nat.cast_smul_eq_nsmul K, smul_assoc, one_smul, smul_smul, mul_inv_cancel₀ hkfK,
      one_smul]
    conv_rhs => rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hkfℚ, one_smul]
  have hq : k.factorial • (((k.factorial : K)⁻¹ • (1 : A)) • V -
      ((k.factorial : ℚ)⁻¹ : ℚ) • V) = 0 := by
    rw [smul_sub, hnsmul, sub_self]
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hq
  exact sub_eq_zero.mp ((smul_eq_zero.mp hq).resolve_left hkfℚ)

/-- Naturality of `expAdA` under a `K`-algebra map `φ : A →ₐ[K] B`. -/
theorem map_expAdA {B : Type*} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (X U : A ⊗[K] L) :
    LinearMap.rTensor L φ.toLinearMap (b.expAdA A X U) =
      b.expAdA B (LinearMap.rTensor L φ.toLinearMap X) (LinearMap.rTensor L φ.toLinearMap U) := by
  let f : A ⊗[K] L →ₗ[K] B ⊗[K] L := LinearMap.rTensor L φ.toLinearMap
  have hlie : ∀ u v : A ⊗[K] L, f ⁅u, v⁆ = ⁅f u, f v⁆ := by
    intro u v
    induction u using TensorProduct.inductionOn with
    | tmul a x =>
      induction v using TensorProduct.inductionOn with
      | tmul c y =>
        simp [f, LieAlgebra.ExtendScalars.bracket_tmul, map_mul]
      | add v₁ v₂ h1 h2 =>
        simp only [lie_add, map_add] at h1 h2 ⊢
        rw [h1, h2]
    | add u₁ u₂ h1 h2 =>
      simp only [add_lie, map_add] at h1 h2 ⊢
      rw [h1, h2]
  have hpow : ∀ (k : ℕ) (u : A ⊗[K] L),
      f (((ad A (A ⊗[K] L) X) ^ k) u) = ((ad B (B ⊗[K] L) (f X)) ^ k) (f u) := by
    intro k u
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        ad_apply, ad_apply, hlie, ih]
  have hsmul : ∀ (c : K) (u : A ⊗[K] L),
      f ((c • (1 : A)) • u) = (c • (1 : B)) • f u := by
    intro c u
    rw [smul_assoc, one_smul, map_smul, smul_assoc, one_smul]
  simp only [expAdA, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsmul, hpow]

/-- Naturality of `gaugeTransform` under a `K`-algebra map `φ : A →ₐ[K] B` intertwining `D_A` and
`D_B`. -/
theorem map_gaugeTransform {B : Type*} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (D_A : Derivation K A A) (D_B : Derivation K B B)
    (hφ : ∀ a : A, φ (D_A a) = D_B (φ a)) (X U : A ⊗[K] L) :
    LinearMap.rTensor L φ.toLinearMap (b.gaugeTransform A D_A X U) =
      b.gaugeTransform B D_B (LinearMap.rTensor L φ.toLinearMap X)
        (LinearMap.rTensor L φ.toLinearMap U) := by
  let f : A ⊗[K] L →ₗ[K] B ⊗[K] L := LinearMap.rTensor L φ.toLinearMap
  have hlie : ∀ u v : A ⊗[K] L, f ⁅u, v⁆ = ⁅f u, f v⁆ := by
    intro u v
    induction u using TensorProduct.inductionOn with
    | tmul a x =>
      induction v using TensorProduct.inductionOn with
      | tmul c y => simp [f, LieAlgebra.ExtendScalars.bracket_tmul, map_mul]
      | add v₁ v₂ h1 h2 =>
        simp only [lie_add, map_add] at h1 h2 ⊢
        rw [h1, h2]
    | add u₁ u₂ h1 h2 =>
      simp only [add_lie, map_add] at h1 h2 ⊢
      rw [h1, h2]
  have hpow : ∀ (k : ℕ) (u : A ⊗[K] L),
      f (((ad A (A ⊗[K] L) X) ^ k) u) = ((ad B (B ⊗[K] L) (f X)) ^ k) (f u) := by
    intro k u
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        ad_apply, ad_apply, hlie, ih]
  have hD : ∀ u : A ⊗[K] L,
      f (derivTensor (L := L) A D_A u) = derivTensor (L := L) B D_B (f u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [f, derivTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hφ a]
    | add u₁ u₂ h1 h2 => simp only [map_add, h1, h2]
  have hsmul : ∀ (c : K) (u : A ⊗[K] L),
      f ((c • (1 : A)) • u) = (c • (1 : B)) • f u := by
    intro c u
    rw [smul_assoc, one_smul, map_smul, smul_assoc, one_smul]
  rw [gaugeTransform_def, map_sub, b.map_expAdA A φ, map_sum, gaugeTransform_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsmul, hpow, hD]

/-- The graded induction step: for `X, X' ∈ n⁺_A` agreeing in grades `≤ m` and `U` supported in
grades `≥ 0`, the degree-`m` component of `Gauge_D(X)(1 ⊗ F_pr + U) - ⁅X_{m+1}, 1 ⊗ F_pr⁆` depends
only on `X_1, ..., X_m`. -/
theorem gradeProjA_gaugeTransform_sub_lie_congr (D : Derivation K A A)
    {X X' U : A ⊗[K] L} (hX : X ∈ b.posNilradicalA A) (hX' : X' ∈ b.posNilradicalA A)
    (hU : ∀ r : ℤ, r < 0 → b.gradeProjA A r U = 0)
    (m : ℤ) (hm : 0 ≤ m)
    (hagree : ∀ r : ℤ, r ≤ m → b.gradeProjA A r X = b.gradeProjA A r X') :
    b.gradeProjA A m (b.gaugeTransform A D X ((1 : A) ⊗ₜ[K] b.principalF + U)) -
        ⁅b.gradeProjA A (m + 1) X, (1 : A) ⊗ₜ[K] b.principalF⁆ =
      b.gradeProjA A m (b.gaugeTransform A D X' ((1 : A) ⊗ₜ[K] b.principalF + U)) -
        ⁅b.gradeProjA A (m + 1) X', (1 : A) ⊗ₜ[K] b.principalF⁆ := by
  have hpow_congr : ∀ (k : ℕ) (d c : ℤ) (V V' : A ⊗[K] L),
      (∀ r : ℤ, r < d → b.gradeProjA A r V = 0) →
      (∀ r : ℤ, r < d → b.gradeProjA A r V' = 0) →
      (∀ r : ℤ, r ≤ c → b.gradeProjA A r V = b.gradeProjA A r V') →
      ∀ r : ℤ, r ≤ c + (k : ℤ) → (k ≠ 0 → r ≤ m + d + (k : ℤ) - 1) →
        b.gradeProjA A r (((ad A (A ⊗[K] L) X) ^ k) V) =
          b.gradeProjA A r (((ad A (A ⊗[K] L) X') ^ k) V') := by
    intro k
    induction k with
    | zero =>
      intro d c V V' _ _ hVV' r hr _
      simpa using hVV' r (by omega)
    | succ k ih =>
      intro d c V V' hV hV' hVV' r hr hr2
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ad_apply, ad_apply]
      set W := ((ad A (A ⊗[K] L) X) ^ k) V
      set W' := ((ad A (A ⊗[K] L) X') ^ k) V'
      rw [← b.sum_gradeProjA A X, ← b.sum_gradeProjA A X',
        ← b.sum_gradeProjA A W, ← b.sum_gradeProjA A W',
        sum_lie, sum_lie, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lie_sum, lie_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i + j = r
      · by_cases hi : i ≤ 0
        · rw [(b.mem_posNilradicalA_iff_gradeProjA A).mp hX i hi,
            (b.mem_posNilradicalA_iff_gradeProjA A).mp hX' i hi, zero_lie, zero_lie]
        · by_cases hj : j < d + (k : ℤ)
          · rw [b.gradeProjA_ad_pow_eq_zero_of_le A hX k d j hV hj,
              b.gradeProjA_ad_pow_eq_zero_of_le A hX' k d j hV' hj, lie_zero, lie_zero]
          · have hr2' : r ≤ m + d + (k : ℤ) := by
              have := hr2 (Nat.succ_ne_zero k)
              omega
            have hile : i ≤ m := by omega
            have hj1 : j ≤ c + (k : ℤ) := by omega
            have hj2 : k ≠ 0 → j ≤ m + d + (k : ℤ) - 1 := fun _ ↦ by omega
            rw [hagree i hile, ih d c V V' hV hV' hVV' j hj1 hj2]
      · rw [b.gradeProjA_of_mem_ne A hij (b.lie_mem_principalGradeA A
            (b.gradeProjA_mem A i X) (b.gradeProjA_mem A j W)),
          b.gradeProjA_of_mem_ne A hij (b.lie_mem_principalGradeA A
            (b.gradeProjA_mem A i X') (b.gradeProjA_mem A j W'))]
  have hF_supp : ∀ r : ℤ, r < -1 → b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF) = 0 := by
    intro r hr
    rw [gradeProjA_tmul, b.gradeProj_of_mem_ne (by omega) b.principalF_mem_principalGrade_neg_one,
      tmul_zero]
  have hDX_supp : ∀ r : ℤ, r < 1 →
      b.gradeProjA A r (derivTensor (L := L) A D X) = 0 := fun r hr ↦ by
    rw [b.gradeProjA_derivTensor, (b.mem_posNilradicalA_iff_gradeProjA A).mp hX r (by omega),
      map_zero]
  have hDX'_supp : ∀ r : ℤ, r < 1 →
      b.gradeProjA A r (derivTensor (L := L) A D X') = 0 := fun r hr ↦ by
    rw [b.gradeProjA_derivTensor, (b.mem_posNilradicalA_iff_gradeProjA A).mp hX' r (by omega),
      map_zero]
  have hDX_eq : ∀ r : ℤ, r ≤ m →
      b.gradeProjA A r (derivTensor (L := L) A D X) =
        b.gradeProjA A r (derivTensor (L := L) A D X') := by
    intro r hr
    rw [b.gradeProjA_derivTensor, b.gradeProjA_derivTensor, hagree r hr]
  have hsplit (Y : A ⊗[K] L) :
      b.gradeProjA A m (b.expAdA A Y ((1 : A) ⊗ₜ[K] b.principalF + U)) -
        ⁅b.gradeProjA A (m + 1) Y, (1 : A) ⊗ₜ[K] b.principalF⁆ =
      (b.gradeProjA A m ((1 : A) ⊗ₜ[K] b.principalF) +
        ∑ k ∈ Finset.Ico 2 (2 * b.gradeBound + 1),
          (((k.factorial : K)⁻¹) • (1 : A)) •
            b.gradeProjA A m (((ad A (A ⊗[K] L) Y) ^ k) ((1 : A) ⊗ₜ[K] b.principalF))) +
        ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
          (((k.factorial : K)⁻¹) • (1 : A)) •
            b.gradeProjA A m (((ad A (A ⊗[K] L) Y) ^ k) U) := by
    simp only [expAdA, map_sum, map_smul]
    have h1 : ∀ k, b.gradeProjA A m (((ad A (A ⊗[K] L) Y) ^ k) ((1 : A) ⊗ₜ[K] b.principalF + U)) =
        b.gradeProjA A m (((ad A (A ⊗[K] L) Y) ^ k) ((1 : A) ⊗ₜ[K] b.principalF)) +
          b.gradeProjA A m (((ad A (A ⊗[K] L) Y) ^ k) U) := fun k ↦ by
      rw [map_add, map_add]
    simp_rw [h1, smul_add, Finset.sum_add_distrib]
    have hproj1 : b.gradeProjA A m ⁅Y, (1 : A) ⊗ₜ[K] b.principalF⁆ =
        ⁅b.gradeProjA A (m + 1) Y, (1 : A) ⊗ₜ[K] b.principalF⁆ := by
      conv_lhs => rw [← b.sum_gradeProjA A Y]
      rw [sum_lie, map_sum]
      by_cases hm_mem : m + 1 ∈ Finset.Icc (-(b.gradeBound : ℤ)) (b.gradeBound : ℤ)
      · rw [Finset.sum_eq_single (m + 1)]
        · exact b.gradeProjA_of_mem_same A (by
            simpa using b.lie_mem_principalGradeA A (b.gradeProjA_mem A (m + 1) Y)
              (Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one))
        · intro i _ him
          exact b.gradeProjA_of_mem_ne A (by omega) (b.lie_mem_principalGradeA A
            (b.gradeProjA_mem A i Y)
            (Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one))
        · intro hnot; exact absurd hm_mem hnot
      · have hgt : (b.gradeBound : ℤ) < |m + 1| := by
          rw [Finset.mem_Icc] at hm_mem
          rcases le_or_gt 0 (m + 1) with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg h0]; omega
        rw [b.gradeProjA_eq_zero_of_gradeBound_lt A hgt Y, zero_lie]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have him : i ≠ m + 1 := fun heq ↦ hm_mem (heq ▸ hi)
        exact b.gradeProjA_of_mem_ne A (by omega) (b.lie_mem_principalGradeA A
          (b.gradeProjA_mem A i Y)
          (Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one))
    by_cases hM : b.gradeBound = 0
    · have h01 : Finset.range (2 * b.gradeBound + 1) = {0} := by simp [hM]
      have hIco : Finset.Ico 2 (2 * b.gradeBound + 1) = ∅ := by simp [hM]
      have hY1 : b.gradeProjA A (m + 1) Y = 0 :=
        b.gradeProjA_eq_zero_of_gradeBound_lt A (by rw [hM]; simp; omega) Y
      simp [h01, hIco, hY1]
    · have hrange : Finset.range (2 * b.gradeBound + 1) =
          insert 0 (insert 1 (Finset.Ico 2 (2 * b.gradeBound + 1))) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
        pow_zero, pow_one, one_apply_eq_self, ad_apply, hproj1]
      abel
  have hsub (a₁ b₁ c₁ : A ⊗[K] L) : a₁ - b₁ - c₁ = (a₁ - c₁) - b₁ := by abel
  rw [gaugeTransform_def, map_sub, hsub, hsplit X,
    gaugeTransform_def, map_sub, hsub, hsplit X']
  simp only [map_sum, map_smul]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      congr 1
      exact hpow_congr k (-1) m _ _ hF_supp hF_supp (fun _ _ ↦ rfl) m (by omega) (fun _ ↦ by omega)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      exact hpow_congr k 0 m U U hU hU (fun _ _ ↦ rfl) m (by omega) (fun _ ↦ by omega)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact hpow_congr k 1 m _ _ hDX_supp hDX'_supp hDX_eq m (by omega) (fun _ ↦ by omega)

end BaseChange

end LieAlgebra.Basis
