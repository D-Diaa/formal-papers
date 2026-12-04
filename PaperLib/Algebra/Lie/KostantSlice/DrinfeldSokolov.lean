module

public import PaperLib.Algebra.Lie.KostantSlice.GaugeBase
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Lie.SemiDirect.Basic
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Tactic.Abel

/-!
# Differential Drinfeld--Sokolov Gauge Reduction

This module develops the existence, uniqueness, and functoriality of differential Drinfeld--Sokolov
gauge reduction (`\label{thm:kostant-diff-ds}(1)`):

1. **Base-changed step inversions** (`invAdPrincipalFOne`, `dsStepLeft`, `dsStepRight`):
   explicit `K`-linear inversions of `u ↦ ⁅u, F_pr⁆` on `H = L_0` and of the complementary
   decomposition `L_m = [F_pr, L_{m+1}] ⊕ (𝔰 ∩ L_m)` for `m ≥ 1`, compatible with arbitrary
   commutative base change `A ⊗_K L`.
2. **Differential Drinfeld--Sokolov gauge reduction** (`diffDSPairAux`, `existsUnique_diffDS`,
   `diffDSGauge`, `diffDSSlice`, `gaugeTransform_diffDSGauge`, `eq_diffDS_of_gaugeTransform_eq`,
   `map_diffDS`): over any commutative `K`-algebra `A` with `K`-linear derivation
   `D : Derivation K A A`, any Cartan potential `q_H ∈ A ⊗_K H` admits a unique gauge pair
   `(X, S) ∈ n⁺_A × 𝔰_A` satisfying `Gauge_D(X)(1 ⊗ F_pr + q_H) = 1 ⊗ F_pr + S`, functorial in
   `(A, D)`.

Stationary gauge conjugation and polynomial coordinates (`\label{thm:kostant-stationary-ds}`) are
developed in `PaperLib.Algebra.Lie.KostantSlice.StationaryDS`, and universal differential jet
polynomials, zero-curvature holomorphicity, and Fuchsian Laurent evaluation
(`\label{thm:kostant-diff-ds}(2)–(3)`, `\label{thm:kostant-fuchsian-model}`) are developed in
`PaperLib.Algebra.Lie.KostantSlice.FuchsianModel`.
-/

public section

open LieAlgebra LieModule Module TauCeti
open scoped TensorProduct

namespace LieAlgebra.Basis

universe u v w

variable {K : Type u} {L : Type v} {ι : Type w}
  [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [Fintype ι] (b : LieAlgebra.Basis ι H)

/-! ### Section 1: Base-changed DS step inversions -/

section StepMaps

/-- Endomorphism of `L` inverting `u ↦ ⁅u, F_pr⁆` on `H = L_0` (extended by `0` elsewhere). -/
noncomputable def invAdPrincipalFOne : L →ₗ[K] L where
  toFun x :=
    (b.adPrincipalFOneEquiv.symm
      ⟨b.gradeProj 0 x, by
        rw [← LieSubalgebra.mem_toSubmodule, ← b.principalGrade_zero_eq]
        exact b.gradeProj_mem 0 x⟩ : L)
  map_add' x y := by
    have h0 : ∀ z : L, z ∈ H ↔ z ∈ b.principalGrade 0 := fun z ↦ by
      rw [← LieSubalgebra.mem_toSubmodule, ← b.principalGrade_zero_eq]
    have hx : b.gradeProj 0 x ∈ H := (h0 _).mpr (b.gradeProj_mem 0 x)
    have hy : b.gradeProj 0 y ∈ H := (h0 _).mpr (b.gradeProj_mem 0 y)
    have hxy : b.gradeProj 0 (x + y) ∈ H := (h0 _).mpr (b.gradeProj_mem 0 (x + y))
    have h : (⟨b.gradeProj 0 (x + y), hxy⟩ : H) =
        ⟨b.gradeProj 0 x, hx⟩ + ⟨b.gradeProj 0 y, hy⟩ := by
      ext; simp
    change (b.adPrincipalFOneEquiv.symm ⟨b.gradeProj 0 (x + y), hxy⟩ : L) =
      (b.adPrincipalFOneEquiv.symm ⟨b.gradeProj 0 x, hx⟩ : L) +
        (b.adPrincipalFOneEquiv.symm ⟨b.gradeProj 0 y, hy⟩ : L)
    rw [h, map_add, Submodule.coe_add]
  map_smul' c x := by
    have h0 : ∀ z : L, z ∈ H ↔ z ∈ b.principalGrade 0 := fun z ↦ by
      rw [← LieSubalgebra.mem_toSubmodule, ← b.principalGrade_zero_eq]
    have hx : b.gradeProj 0 x ∈ H := (h0 _).mpr (b.gradeProj_mem 0 x)
    have hcx : b.gradeProj 0 (c • x) ∈ H := (h0 _).mpr (b.gradeProj_mem 0 (c • x))
    have h : (⟨b.gradeProj 0 (c • x), hcx⟩ : H) = c • ⟨b.gradeProj 0 x, hx⟩ := by
      ext; simp
    change (b.adPrincipalFOneEquiv.symm ⟨b.gradeProj 0 (c • x), hcx⟩ : L) =
      c • (b.adPrincipalFOneEquiv.symm ⟨b.gradeProj 0 x, hx⟩ : L)
    rw [h, map_smul, Submodule.coe_smul]

theorem invAdPrincipalFOne_mem (x : L) : b.invAdPrincipalFOne x ∈ b.principalGrade 1 :=
  (b.adPrincipalFOneEquiv.symm _).2

theorem lie_invAdPrincipalFOne_principalF {x : L} (hx : x ∈ H) :
    ⁅b.invAdPrincipalFOne x, b.principalF⁆ = x := by
  have hx0 : x ∈ b.principalGrade 0 := by
    rw [b.principalGrade_zero_eq]
    exact hx
  have hproj : b.gradeProj 0 x = x := b.gradeProj_of_mem_same hx0
  have heq : (⟨b.gradeProj 0 x, by
      rw [← LieSubalgebra.mem_toSubmodule, ← b.principalGrade_zero_eq]
      exact b.gradeProj_mem 0 x⟩ : H) = ⟨x, hx⟩ := by
    ext; exact hproj
  change ⁅(b.adPrincipalFOneEquiv.symm _ : L), b.principalF⁆ = x
  rw [heq, ← b.coe_adPrincipalFOneEquiv, LinearEquiv.apply_symm_apply]

theorem invAdPrincipalFOne_lie_principalF {u : L} (hu : u ∈ b.principalGrade 1) :
    b.invAdPrincipalFOne ⁅u, b.principalF⁆ = u := by
  have hu0 : ⁅u, b.principalF⁆ ∈ b.principalGrade 0 := by
    simpa using b.lie_mem_principalGrade hu b.principalF_mem_principalGrade_neg_one
  have hproj : b.gradeProj 0 ⁅u, b.principalF⁆ = ⁅u, b.principalF⁆ :=
    b.gradeProj_of_mem_same hu0
  have heq : (⟨b.gradeProj 0 ⁅u, b.principalF⁆, by
      rw [← LieSubalgebra.mem_toSubmodule, ← b.principalGrade_zero_eq]
      exact b.gradeProj_mem 0 ⁅u, b.principalF⁆⟩ : H) =
      b.adPrincipalFOneEquiv ⟨u, hu⟩ := by
    ext
    dsimp [Subtype.coe_eta]
    rw [hproj, b.coe_adPrincipalFOneEquiv]
  change (b.adPrincipalFOneEquiv.symm _ : L) = u
  rw [heq, LinearEquiv.symm_apply_apply]

/-- Endomorphism of `L` extracting the `L_{m+1}`-component in `L_m ≃ L_{m+1} × (𝔰 ∩ L_m)`. -/
noncomputable def dsStepLeft (m : ℤ) (hm : 1 ≤ m) : L →ₗ[K] L where
  toFun x := ((b.dsStepEquiv m hm).symm ⟨b.gradeProj m x, b.gradeProj_mem m x⟩).1
  map_add' x y := by
    have h : (⟨b.gradeProj m (x + y), b.gradeProj_mem m (x + y)⟩ : b.principalGrade m) =
        ⟨b.gradeProj m x, b.gradeProj_mem m x⟩ +
          ⟨b.gradeProj m y, b.gradeProj_mem m y⟩ := by
      ext; simp
    rw [h, map_add, Prod.fst_add, Submodule.coe_add]
  map_smul' c x := by
    have h : (⟨b.gradeProj m (c • x), b.gradeProj_mem m (c • x)⟩ : b.principalGrade m) =
        c • ⟨b.gradeProj m x, b.gradeProj_mem m x⟩ := by
      ext; simp
    rw [h, map_smul, Prod.smul_fst, Submodule.coe_smul, RingHom.id_apply]

/-- Endomorphism of `L` extracting the `(𝔰 ∩ L_m)`-component in `L_m ≃ L_{m+1} × (𝔰 ∩ L_m)`. -/
noncomputable def dsStepRight (m : ℤ) (hm : 1 ≤ m) : L →ₗ[K] L where
  toFun x := ((b.dsStepEquiv m hm).symm ⟨b.gradeProj m x, b.gradeProj_mem m x⟩).2
  map_add' x y := by
    have h : (⟨b.gradeProj m (x + y), b.gradeProj_mem m (x + y)⟩ : b.principalGrade m) =
        ⟨b.gradeProj m x, b.gradeProj_mem m x⟩ +
          ⟨b.gradeProj m y, b.gradeProj_mem m y⟩ := by
      ext; simp
    rw [h, map_add, Prod.snd_add, Submodule.coe_add]
  map_smul' c x := by
    have h : (⟨b.gradeProj m (c • x), b.gradeProj_mem m (c • x)⟩ : b.principalGrade m) =
        c • ⟨b.gradeProj m x, b.gradeProj_mem m x⟩ := by
      ext; simp
    rw [h, map_smul, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply]

theorem dsStepLeft_mem (m : ℤ) (hm : 1 ≤ m) (x : L) :
    b.dsStepLeft m hm x ∈ b.principalGrade (m + 1) :=
  ((b.dsStepEquiv m hm).symm _).1.2

theorem dsStepRight_mem (m : ℤ) (hm : 1 ≤ m) (x : L) :
    b.dsStepRight m hm x ∈ b.kostantSliceDir ⊓ b.principalGrade m :=
  ((b.dsStepEquiv m hm).symm _).2.2

theorem dsStepRight_sub_lie_dsStepLeft {m : ℤ} (hm : 1 ≤ m) {w : L}
    (hw : w ∈ b.principalGrade m) :
    b.dsStepRight m hm w - ⁅b.dsStepLeft m hm w, b.principalF⁆ = w := by
  have hproj : b.gradeProj m w = w := b.gradeProj_of_mem_same hw
  have heq : (⟨b.gradeProj m w, b.gradeProj_mem m w⟩ : b.principalGrade m) = ⟨w, hw⟩ := by
    ext; exact hproj
  change (((b.dsStepEquiv m hm).symm _).2 : L) -
    ⁅(((b.dsStepEquiv m hm).symm _).1 : L), b.principalF⁆ = w
  rw [heq, ← b.coe_dsStepEquiv m hm, LinearEquiv.apply_symm_apply]

theorem dsStep_left_right_eq {m : ℤ} (hm : 1 ≤ m) {u v : L}
    (hu : u ∈ b.principalGrade (m + 1)) (hv : v ∈ b.kostantSliceDir ⊓ b.principalGrade m) :
    b.dsStepLeft m hm (v - ⁅u, b.principalF⁆) = u ∧
      b.dsStepRight m hm (v - ⁅u, b.principalF⁆) = v := by
  have hw : v - ⁅u, b.principalF⁆ ∈ b.principalGrade m := by
    refine Submodule.sub_mem _ hv.2 ?_
    simpa using b.lie_mem_principalGrade hu b.principalF_mem_principalGrade_neg_one
  have heq : (⟨b.gradeProj m (v - ⁅u, b.principalF⁆),
      b.gradeProj_mem m (v - ⁅u, b.principalF⁆)⟩ : b.principalGrade m) =
      b.dsStepEquiv m hm (⟨u, hu⟩, ⟨v, hv⟩) := by
    ext
    change b.gradeProj m (v - ⁅u, b.principalF⁆) = _
    rw [b.gradeProj_of_mem_same hw, b.coe_dsStepEquiv]
  have hpair : (b.dsStepEquiv m hm).symm
      ⟨b.gradeProj m (v - ⁅u, b.principalF⁆),
        b.gradeProj_mem m (v - ⁅u, b.principalF⁆)⟩ = (⟨u, hu⟩, ⟨v, hv⟩) := by
    rw [heq, LinearEquiv.symm_apply_apply]
  exact ⟨congrArg (fun p ↦ (p.1 : L)) hpair, congrArg (fun p ↦ (p.2 : L)) hpair⟩

section BaseChange

variable (A : Type*) [CommRing A] [Algebra K A]

theorem invAdPrincipalFOne_baseChange_mem (U : A ⊗[K] L) :
    b.invAdPrincipalFOne.baseChange A U ∈ b.principalGradeA A 1 := by
  induction U using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, b.principalGradeA_def A]
    exact Submodule.tmul_mem_baseChange_of_mem a (b.invAdPrincipalFOne_mem x)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem lie_invAdPrincipalFOne_baseChange_principalF {U : A ⊗[K] L}
    (hU : U ∈ cartanA (H := H) A) :
    ⁅b.invAdPrincipalFOne.baseChange A U, (1 : A) ⊗ₜ[K] b.principalF⁆ = U := by
  rw [cartanA_def, Submodule.baseChange_eq_span] at hU
  induction hU using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    change ⁅b.invAdPrincipalFOne.baseChange A ((1 : A) ⊗ₜ[K] y),
      (1 : A) ⊗ₜ[K] b.principalF⁆ = (1 : A) ⊗ₜ[K] y
    rw [LinearMap.baseChange_tmul, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
      b.lie_invAdPrincipalFOne_principalF hy]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_lie, hx, hy]
  | smul a x _ hx => rw [map_smul, smul_lie, hx]

theorem invAdPrincipalFOne_baseChange_lie_principalF {U : A ⊗[K] L}
    (hU : U ∈ b.principalGradeA A 1) :
    b.invAdPrincipalFOne.baseChange A ⁅U, (1 : A) ⊗ₜ[K] b.principalF⁆ = U := by
  rw [b.principalGradeA_def A, Submodule.baseChange_eq_span] at hU
  induction hU using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    change b.invAdPrincipalFOne.baseChange A
      ⁅(1 : A) ⊗ₜ[K] u, (1 : A) ⊗ₜ[K] b.principalF⁆ = (1 : A) ⊗ₜ[K] u
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, LinearMap.baseChange_tmul,
      b.invAdPrincipalFOne_lie_principalF hu]
  | zero => simp
  | add x y _ _ hx hy => rw [add_lie, map_add, hx, hy]
  | smul a x _ hx => rw [smul_lie, map_smul, hx]

theorem dsStepLeft_baseChange_mem (m : ℤ) (hm : 1 ≤ m) (U : A ⊗[K] L) :
    (b.dsStepLeft m hm).baseChange A U ∈ b.principalGradeA A (m + 1) := by
  induction U using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, b.principalGradeA_def A]
    exact Submodule.tmul_mem_baseChange_of_mem a (b.dsStepLeft_mem m hm x)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem dsStepRight_baseChange_mem (m : ℤ) (hm : 1 ≤ m) (U : A ⊗[K] L) :
    (b.dsStepRight m hm).baseChange A U ∈ b.kostantSliceDirA A ⊓ b.principalGradeA A m := by
  induction U using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, b.kostantSliceDirA_def A, b.principalGradeA_def A]
    have hmem := b.dsStepRight_mem m hm x
    exact Submodule.mem_inf.mpr
      ⟨Submodule.tmul_mem_baseChange_of_mem a hmem.1,
        Submodule.tmul_mem_baseChange_of_mem a hmem.2⟩
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem dsStepRight_sub_lie_dsStepLeft_baseChange {m : ℤ} (hm : 1 ≤ m) {W : A ⊗[K] L}
    (hW : W ∈ b.principalGradeA A m) :
    (b.dsStepRight m hm).baseChange A W -
        ⁅(b.dsStepLeft m hm).baseChange A W, (1 : A) ⊗ₜ[K] b.principalF⁆ = W := by
  rw [b.principalGradeA_def A, Submodule.baseChange_eq_span] at hW
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    change (b.dsStepRight m hm).baseChange A ((1 : A) ⊗ₜ[K] w) -
      ⁅(b.dsStepLeft m hm).baseChange A ((1 : A) ⊗ₜ[K] w),
        (1 : A) ⊗ₜ[K] b.principalF⁆ = (1 : A) ⊗ₜ[K] w
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, ← TensorProduct.tmul_sub,
      b.dsStepRight_sub_lie_dsStepLeft hm hw]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, add_lie]
    calc ((b.dsStepRight m hm).baseChange A x + (b.dsStepRight m hm).baseChange A y) -
          (⁅(b.dsStepLeft m hm).baseChange A x, (1 : A) ⊗ₜ[K] b.principalF⁆ +
            ⁅(b.dsStepLeft m hm).baseChange A y, (1 : A) ⊗ₜ[K] b.principalF⁆)
        = ((b.dsStepRight m hm).baseChange A x -
            ⁅(b.dsStepLeft m hm).baseChange A x, (1 : A) ⊗ₜ[K] b.principalF⁆) +
          ((b.dsStepRight m hm).baseChange A y -
            ⁅(b.dsStepLeft m hm).baseChange A y, (1 : A) ⊗ₜ[K] b.principalF⁆) := by abel
      _ = x + y := by rw [hx, hy]
  | smul a x _ hx =>
    rw [map_smul, map_smul, smul_lie, ← smul_sub, hx]

theorem dsStepLeft_baseChange_of_mem_kostantSliceDirA {m : ℤ} (hm : 1 ≤ m) {V : A ⊗[K] L}
    (hV : V ∈ b.kostantSliceDirA A) : (b.dsStepLeft m hm).baseChange A V = 0 := by
  rw [b.kostantSliceDirA_def A, Submodule.baseChange_eq_span] at hV
  induction hV using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    change (b.dsStepLeft m hm).baseChange A ((1 : A) ⊗ₜ[K] v) = 0
    rw [LinearMap.baseChange_tmul]
    have hv_proj : b.gradeProj m v ∈ b.kostantSliceDir ⊓ b.principalGrade m :=
      (b.mem_kostantSliceDir_iff_gradeProj.mp hv).2 m hm
    have h0 := (b.dsStep_left_right_eq hm (Submodule.zero_mem _) hv_proj).1
    have hzero : b.dsStepLeft m hm (b.gradeProj m v) = 0 := by simpa using h0
    have hsame : b.dsStepLeft m hm v = b.dsStepLeft m hm (b.gradeProj m v) := by
      have hidem : b.gradeProj m (b.gradeProj m v) = b.gradeProj m v :=
        b.gradeProj_of_mem_same (b.gradeProj_mem m v)
      simp [dsStepLeft, hidem]
    rw [hsame, hzero, TensorProduct.tmul_zero]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a _ _ hx => rw [map_smul, hx, smul_zero]

theorem dsStepRight_baseChange_of_mem_kostantSliceDirA {m : ℤ} (hm : 1 ≤ m) {V : A ⊗[K] L}
    (hV : V ∈ b.kostantSliceDirA A ⊓ b.principalGradeA A m) :
    (b.dsStepRight m hm).baseChange A V = V := by
  have h1 : (b.dsStepRight m hm).baseChange A V -
      ⁅(b.dsStepLeft m hm).baseChange A V, (1 : A) ⊗ₜ[K] b.principalF⁆ = V :=
    b.dsStepRight_sub_lie_dsStepLeft_baseChange A hm hV.2
  rw [b.dsStepLeft_baseChange_of_mem_kostantSliceDirA A hm hV.1, zero_lie, sub_zero] at h1
  exact h1

theorem dsStepLeft_baseChange_lie_principalF {m : ℤ} (hm : 1 ≤ m) {U : A ⊗[K] L}
    (hU : U ∈ b.principalGradeA A (m + 1)) :
    (b.dsStepLeft m hm).baseChange A (-⁅U, (1 : A) ⊗ₜ[K] b.principalF⁆) = U := by
  rw [b.principalGradeA_def A, Submodule.baseChange_eq_span] at hU
  induction hU using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    change (b.dsStepLeft m hm).baseChange A
      (-⁅(1 : A) ⊗ₜ[K] u, (1 : A) ⊗ₜ[K] b.principalF⁆) = (1 : A) ⊗ₜ[K] u
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, ← TensorProduct.tmul_neg,
      LinearMap.baseChange_tmul]
    have h0 := (b.dsStep_left_right_eq hm hu (Submodule.zero_mem _)).1
    rw [zero_sub] at h0
    rw [h0]
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_lie, neg_add, map_add, hx, hy]
  | smul a _ _ hx => rw [smul_lie, ← smul_neg, map_smul, hx]

theorem dsStepRight_baseChange_lie_principalF {m : ℤ} (hm : 1 ≤ m) {U : A ⊗[K] L}
    (hU : U ∈ b.principalGradeA A (m + 1)) :
    (b.dsStepRight m hm).baseChange A (-⁅U, (1 : A) ⊗ₜ[K] b.principalF⁆) = 0 := by
  rw [b.principalGradeA_def A, Submodule.baseChange_eq_span] at hU
  induction hU using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    change (b.dsStepRight m hm).baseChange A
      (-⁅(1 : A) ⊗ₜ[K] u, (1 : A) ⊗ₜ[K] b.principalF⁆) = 0
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, ← TensorProduct.tmul_neg,
      LinearMap.baseChange_tmul]
    have h0 := (b.dsStep_left_right_eq hm hu (Submodule.zero_mem _)).2
    rw [zero_sub] at h0
    rw [h0, TensorProduct.tmul_zero]
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_lie, neg_add, map_add, hx, hy, add_zero]
  | smul a _ _ hx => rw [smul_lie, ← smul_neg, map_smul, hx, smul_zero]

theorem dsStep_left_right_baseChange_eq {m : ℤ} (hm : 1 ≤ m) {U V : A ⊗[K] L}
    (hU : U ∈ b.principalGradeA A (m + 1))
    (hV : V ∈ b.kostantSliceDirA A ⊓ b.principalGradeA A m) :
    (b.dsStepLeft m hm).baseChange A (V - ⁅U, (1 : A) ⊗ₜ[K] b.principalF⁆) = U ∧
      (b.dsStepRight m hm).baseChange A (V - ⁅U, (1 : A) ⊗ₜ[K] b.principalF⁆) = V := by
  rw [sub_eq_add_neg, map_add, map_add,
    b.dsStepLeft_baseChange_of_mem_kostantSliceDirA A hm hV.1, zero_add,
    b.dsStepLeft_baseChange_lie_principalF A hm hU,
    b.dsStepRight_baseChange_of_mem_kostantSliceDirA A hm hV,
    b.dsStepRight_baseChange_lie_principalF A hm hU, add_zero]
  exact ⟨rfl, rfl⟩

end BaseChange

end StepMaps

/-! ### Section 2: Differential Drinfeld--Sokolov gauge reduction -/

section DiffDSMain

variable (A : Type*) [CommRing A] [Algebra K A]

/-- Auxiliary inductive sequence `(X^{(m)}, S^{(m)})` for differential DS gauge reduction up to
step `m : ℕ`: `X^{(m)}` has components in grades `1..m+1` and `S^{(m)}` has components in
`𝔰_A ∩ L_1..m`. At `m = 0`, `X^{(0)} = invAdPrincipalFOne (-q_H) ∈ L_1` and `S^{(0)} = 0`. -/
noncomputable def diffDSPairAux (D : Derivation K A A) (qH : A ⊗[K] L) :
    ℕ → (A ⊗[K] L) × (A ⊗[K] L)
  | 0 => (-b.invAdPrincipalFOne.baseChange A qH, 0)
  | m + 1 =>
    let prev := diffDSPairAux D qH m
    let W := b.gradeProjA A (m + 1 : ℤ)
      (b.gaugeTransform A D prev.1 ((1 : A) ⊗ₜ[K] b.principalF + qH))
    (prev.1 + (b.dsStepLeft (m + 1 : ℤ) (by omega)).baseChange A W,
     prev.2 + (b.dsStepRight (m + 1 : ℤ) (by omega)).baseChange A W)

@[simp]
theorem diffDSPairAux_zero (D : Derivation K A A) (qH : A ⊗[K] L) :
    b.diffDSPairAux A D qH 0 = (-b.invAdPrincipalFOne.baseChange A qH, 0) := by
  rw [diffDSPairAux]

@[simp]
theorem diffDSPairAux_succ (D : Derivation K A A) (qH : A ⊗[K] L) (m : ℕ) :
    b.diffDSPairAux A D qH (m + 1) =
      let prev := b.diffDSPairAux A D qH m
      let W := b.gradeProjA A (m + 1 : ℤ)
        (b.gaugeTransform A D prev.1 ((1 : A) ⊗ₜ[K] b.principalF + qH))
      (prev.1 + (b.dsStepLeft (m + 1 : ℤ) (by omega)).baseChange A W,
       prev.2 + (b.dsStepRight (m + 1 : ℤ) (by omega)).baseChange A W) := by
  rw [diffDSPairAux]

/-- `diffDSPairAux m` has `X ∈ n⁺_A` supported in grades `1 .. m + 1` and `S ∈ 𝔰_A` supported
in grades `1 .. m`. -/
theorem diffDSPairAux_mem (D : Derivation K A A) (qH : A ⊗[K] L) (m : ℕ) :
    (b.diffDSPairAux A D qH m).1 ∈ b.posNilradicalA A ∧
      (∀ r : ℤ, (m + 1 : ℤ) < r → b.gradeProjA A r (b.diffDSPairAux A D qH m).1 = 0) ∧
      (b.diffDSPairAux A D qH m).2 ∈ b.kostantSliceDirA A ∧
      (∀ r : ℤ, (m : ℤ) < r → b.gradeProjA A r (b.diffDSPairAux A D qH m).2 = 0) := by
  induction m with
  | zero =>
    dsimp [diffDSPairAux]
    have hX1 : b.invAdPrincipalFOne.baseChange A qH ∈ b.principalGradeA A 1 :=
      b.invAdPrincipalFOne_baseChange_mem A qH
    have hXneg : -b.invAdPrincipalFOne.baseChange A qH ∈ b.principalGradeA A 1 :=
      Submodule.neg_mem _ hX1
    have hle : b.principalGradeA A 1 ≤ b.posNilradicalA A := by
      rw [b.principalGradeA_def A, b.posNilradicalA_def A]
      exact Submodule.baseChange_mono A (b.principalGrade_le_posNilradical le_rfl)
    refine ⟨hle hXneg, fun r hr ↦ ?_, Submodule.zero_mem _, fun r _ ↦ map_zero _⟩
    rw [b.gradeProjA_of_mem_ne A (by omega) hXneg]
  | succ m ih =>
    rcases ih with ⟨ihX, ihX_supp, ihS, ihS_supp⟩
    dsimp [diffDSPairAux]
    set prev := b.diffDSPairAux A D qH m
    set W := b.gradeProjA A (m + 1 : ℤ)
      (b.gaugeTransform A D prev.1 ((1 : A) ⊗ₜ[K] b.principalF + qH))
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

/-- Inductive invariant: `Gauge_D(X^{(m)})(1 ⊗ F_pr + q_H) - (1 ⊗ F_pr + S^{(m)})` has zero
component in all grades `r ≤ m`. -/
theorem gradeProjA_diffDSPairAux_eq (D : Derivation K A A) {qH : A ⊗[K] L}
    (hqH : qH ∈ cartanA (H := H) A) (m : ℕ) :
    ∀ r : ℤ, r ≤ (m : ℤ) →
      b.gradeProjA A r (b.gaugeTransform A D (b.diffDSPairAux A D qH m).1
          ((1 : A) ⊗ₜ[K] b.principalF + qH)) =
        b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF + (b.diffDSPairAux A D qH m).2) := by
  have hqH_grade0 : qH ∈ b.principalGradeA A 0 := by rwa [b.principalGradeA_zero_eq A]
  have hqH_supp : ∀ r : ℤ, r < 0 → b.gradeProjA A r qH = 0 := fun r hr ↦
    b.gradeProjA_of_mem_ne A (by omega) hqH_grade0
  have h0_below : ∀ (X : A ⊗[K] L), X ∈ b.posNilradicalA A → ∀ (r : ℤ), r < 0 →
      b.gradeProjA A r (b.gaugeTransform A D X ((1 : A) ⊗ₜ[K] b.principalF + qH)) =
        b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF) := by
    intro X hX r hr
    have hF : (1 : A) ⊗ₜ[K] b.principalF ∈ b.principalGradeA A (-1) := by
      rw [b.principalGradeA_def A]
      exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
    have hF_supp : ∀ s : ℤ, s < -1 →
        b.gradeProjA A s ((1 : A) ⊗ₜ[K] b.principalF) = 0 := fun s hs ↦
      b.gradeProjA_of_mem_ne A (by omega) hF
    have hDX_supp : ∀ s : ℤ, s < 1 →
        b.gradeProjA A s (derivTensor (L := L) A D X) = 0 := fun s hs ↦ by
      rw [b.gradeProjA_derivTensor, (b.mem_posNilradicalA_iff_gradeProjA A).mp hX s (by omega),
        map_zero]
    rw [gaugeTransform_def, map_sub, b.expAdA_def A, map_sum]
    have hkillD : b.gradeProjA A r (∑ k ∈ Finset.range (2 * b.gradeBound + 1),
        ((((k + 1).factorial : K)⁻¹) • (1 : A)) •
          (((ad A (A ⊗[K] L) X) ^ k) (derivTensor (L := L) A D X))) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, b.gradeProjA_ad_pow_eq_zero_of_le A hX k 1 r hDX_supp (by omega), smul_zero]
    rw [hkillD, sub_zero]
    have hrange : ∀ k ∈ Finset.range (2 * b.gradeBound + 1),
        b.gradeProjA A r (((((k.factorial : K)⁻¹) • (1 : A)) •
          ((ad A (A ⊗[K] L) X) ^ k) ((1 : A) ⊗ₜ[K] b.principalF + qH))) =
        if k = 0 then b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF) else 0 := by
      intro k _
      by_cases hk : k = 0
      · subst hk
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
          one_apply_eq_self, map_add, hqH_supp r hr, add_zero, ↓reduceIte]
      · simp only [hk, ↓reduceIte, map_smul, map_add]
        have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk
        rw [b.gradeProjA_ad_pow_eq_zero_of_le A hX k (-1) r hF_supp (by omega),
          b.gradeProjA_ad_pow_eq_zero_of_le A hX k 0 r hqH_supp (by omega), add_zero, smul_zero]
    rw [Finset.sum_congr rfl hrange, Finset.sum_ite_eq']
    simp [Finset.mem_range]
  induction m with
  | zero =>
    intro r hr
    rcases lt_or_eq_of_le hr with hr0 | rfl
    · have := h0_below _ (b.diffDSPairAux_mem A D qH 0).1 r hr0
      change b.gradeProjA A r (b.gaugeTransform A D (b.diffDSPairAux A D qH 0).1
          ((1 : A) ⊗ₜ[K] b.principalF + qH)) =
        b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF + (b.diffDSPairAux A D qH 0).2)
      rw [this]
      dsimp [diffDSPairAux]
      rw [add_zero]
    · have hX0_mem := (b.diffDSPairAux_mem A D qH 0).1
      have hagree := b.gradeProjA_gaugeTransform_sub_lie_congr A D hX0_mem (Submodule.zero_mem _)
        hqH_supp 0 le_rfl (fun s hs ↦ by
          have hzero : b.gradeProjA A s (b.diffDSPairAux A D qH 0).1 = 0 := by
            dsimp [diffDSPairAux]
            rw [map_neg, b.gradeProjA_of_mem_ne A (by omega)
              (b.invAdPrincipalFOne_baseChange_mem A qH), neg_zero]
          rw [hzero, map_zero])
      have h0_zero :
          b.gradeProjA A 0 (b.gaugeTransform A D 0 ((1 : A) ⊗ₜ[K] b.principalF + qH)) = qH := by
        have hF : (1 : A) ⊗ₜ[K] b.principalF ∈ b.principalGradeA A (-1) := by
          rw [b.principalGradeA_def A]
          exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
        have hD0 : derivTensor (L := L) A D (0 : A ⊗[K] L) = 0 := map_zero _
        rw [gaugeTransform_def, hD0]
        have hkill : ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
            ((((k + 1).factorial : K)⁻¹) • (1 : A)) •
              (((ad A (A ⊗[K] L) 0) ^ k) (0 : A ⊗[K] L)) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [map_zero, smul_zero]
        rw [hkill, sub_zero, b.expAdA_def A]
        have hsum : ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
            ((((k.factorial : K)⁻¹) • (1 : A)) •
              ((ad A (A ⊗[K] L) 0) ^ k) ((1 : A) ⊗ₜ[K] b.principalF + qH)) =
            (1 : A) ⊗ₜ[K] b.principalF + qH := by
          refine (Finset.sum_eq_single 0 (fun k _ hk ↦ ?_) (fun hnot ↦ ?_)).trans (by simp)
          · rw [map_zero, zero_pow hk, LinearMap.zero_apply, smul_zero]
          · exfalso; exact hnot (Finset.mem_range.mpr (by omega))
        rw [hsum, map_add, b.gradeProjA_of_mem_ne A (by omega) hF,
          b.gradeProjA_of_mem_same A hqH_grade0, zero_add]
      rw [zero_add, map_zero, zero_lie, sub_zero, h0_zero] at hagree
      have hX0_1 : b.gradeProjA A 1 (b.diffDSPairAux A D qH 0).1 =
          -b.invAdPrincipalFOne.baseChange A qH := by
        dsimp [diffDSPairAux]
        exact b.gradeProjA_of_mem_same A
          (Submodule.neg_mem _ (b.invAdPrincipalFOne_baseChange_mem A qH))
      have hbracket : ⁅b.gradeProjA A 1 (b.diffDSPairAux A D qH 0).1,
          (1 : A) ⊗ₜ[K] b.principalF⁆ = -qH := by
        rw [hX0_1, neg_lie, b.lie_invAdPrincipalFOne_baseChange_principalF A hqH]
      have hres := eq_add_of_sub_eq hagree
      rw [hbracket, add_neg_cancel] at hres
      have hF : (1 : A) ⊗ₜ[K] b.principalF ∈ b.principalGradeA A (-1) := by
        rw [b.principalGradeA_def A]
        exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
      change b.gradeProjA A (0 : ℤ) (b.gaugeTransform A D (b.diffDSPairAux A D qH 0).1
          ((1 : A) ⊗ₜ[K] b.principalF + qH)) =
        b.gradeProjA A (0 : ℤ) ((1 : A) ⊗ₜ[K] b.principalF + (b.diffDSPairAux A D qH 0).2)
      rw [hres, map_add, b.gradeProjA_of_mem_ne A (by omega) hF, zero_add]
      dsimp [diffDSPairAux]
      rw [map_zero]
  | succ m ih =>
    intro r hr
    set prev := b.diffDSPairAux A D qH m
    set W := b.gradeProjA A (m + 1 : ℤ)
      (b.gaugeTransform A D prev.1 ((1 : A) ⊗ₜ[K] b.principalF + qH))
    set dX := (b.dsStepLeft (m + 1 : ℤ) (by omega)).baseChange A W
    set dS := (b.dsStepRight (m + 1 : ℤ) (by omega)).baseChange A W
    have hdX_mem : dX ∈ b.principalGradeA A ((m + 1 : ℤ) + 1) :=
      b.dsStepLeft_baseChange_mem A (m + 1 : ℤ) (by omega) W
    have hdS_mem : dS ∈ b.kostantSliceDirA A ⊓ b.principalGradeA A (m + 1 : ℤ) :=
      b.dsStepRight_baseChange_mem A (m + 1 : ℤ) (by omega) W
    have hXsucc_mem := (b.diffDSPairAux_mem A D qH (m + 1)).1
    have hXprev_mem := (b.diffDSPairAux_mem A D qH m).1
    have hagree_m : ∀ s : ℤ, s ≤ (m : ℤ) + 1 →
        b.gradeProjA A s (b.diffDSPairAux A D qH (m + 1)).1 = b.gradeProjA A s prev.1 := by
      intro s hs
      dsimp [diffDSPairAux]
      rw [map_add, b.gradeProjA_of_mem_ne A (by omega) hdX_mem, add_zero]
    rcases lt_or_eq_of_le hr with hr_lt | rfl
    · have hr_le : r ≤ (m : ℤ) := by omega
      rcases lt_or_ge r 0 with hr0 | hr0
      · rw [h0_below _ hXsucc_mem r hr0]
        change _ = b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF + (prev.2 + dS))
        rw [map_add, map_add, b.gradeProjA_of_mem_ne A (by omega) hdS_mem.2, add_zero,
          ← map_add, ← ih r hr_le, h0_below _ hXprev_mem r hr0]
      · have hstep := b.gradeProjA_gaugeTransform_sub_lie_congr A D hXsucc_mem hXprev_mem
          hqH_supp r hr0 (fun s hs ↦ hagree_m s (by omega))
        have hr1 : b.gradeProjA A (r + 1) (b.diffDSPairAux A D qH (m + 1)).1 =
            b.gradeProjA A (r + 1) prev.1 := hagree_m (r + 1) (by omega)
        rw [hr1] at hstep
        have hgauge_r := sub_left_inj.mp hstep
        rw [hgauge_r, ih r hr_le]
        change b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF + prev.2) =
          b.gradeProjA A r ((1 : A) ⊗ₜ[K] b.principalF + (prev.2 + dS))
        have hadd : b.gradeProjA A r (prev.2 + dS) =
            b.gradeProjA A r prev.2 + b.gradeProjA A r dS := map_add _ _ _
        rw [map_add, map_add, hadd, b.gradeProjA_of_mem_ne A (by omega) hdS_mem.2, add_zero]
    · have hstep := b.gradeProjA_gaugeTransform_sub_lie_congr A D hXsucc_mem hXprev_mem
        hqH_supp (m + 1 : ℤ) (by omega) (fun s hs ↦ hagree_m s (by omega))
      have hXprev_m2 : b.gradeProjA A ((m + 1 : ℤ) + 1) prev.1 = 0 :=
        (b.diffDSPairAux_mem A D qH m).2.1 _ (by omega)
      have hXsucc_m2 : b.gradeProjA A ((m + 1 : ℤ) + 1) (b.diffDSPairAux A D qH (m + 1)).1 =
          dX := by
        dsimp [diffDSPairAux]
        rw [map_add, hXprev_m2, zero_add, b.gradeProjA_of_mem_same A hdX_mem]
      rw [hXsucc_m2, hXprev_m2, zero_lie, sub_zero] at hstep
      have hW_mem : W ∈ b.principalGradeA A (m + 1 : ℤ) := b.gradeProjA_mem A _ _
      have hm1 : (1 : ℤ) ≤ (m + 1 : ℤ) := by omega
      have hds := b.dsStepRight_sub_lie_dsStepLeft_baseChange A hm1 hW_mem
      have hgauge_eq : b.gradeProjA A (m + 1 : ℤ)
          (b.gaugeTransform A D (b.diffDSPairAux A D qH (m + 1)).1
            ((1 : A) ⊗ₜ[K] b.principalF + qH)) = dS := by
        have h1 := eq_add_of_sub_eq hstep
        have h2 : dS = W + ⁅dX, (1 : A) ⊗ₜ[K] b.principalF⁆ := eq_add_of_sub_eq hds
        have h3 : W = b.gradeProjA A (m + 1 : ℤ)
            (b.gaugeTransform A D (b.diffDSPairAux A D qH m).1
              ((1 : A) ⊗ₜ[K] b.principalF + qH)) := rfl
        rw [h1, h2, h3]
      have hF : (1 : A) ⊗ₜ[K] b.principalF ∈ b.principalGradeA A (-1) := by
        rw [b.principalGradeA_def A]
        exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
      have hSprev_m1 : b.gradeProjA A (m + 1 : ℤ) prev.2 = 0 :=
        (b.diffDSPairAux_mem A D qH m).2.2.2 _ (by omega)
      change b.gradeProjA A (m + 1 : ℤ)
          (b.gaugeTransform A D (b.diffDSPairAux A D qH (m + 1)).1
            ((1 : A) ⊗ₜ[K] b.principalF + qH)) =
        b.gradeProjA A (m + 1 : ℤ) ((1 : A) ⊗ₜ[K] b.principalF + (prev.2 + dS))
      rw [hgauge_eq, map_add, map_add, b.gradeProjA_of_mem_ne A (by omega) hF, zero_add,
        hSprev_m1, zero_add, b.gradeProjA_of_mem_same A hdS_mem.2]

private theorem gaugeTransform_diffDSPairAux (D : Derivation K A A) {qH : A ⊗[K] L}
    (hqH : qH ∈ cartanA (H := H) A) :
    b.gaugeTransform A D (b.diffDSPairAux A D qH b.gradeBound).1
        ((1 : A) ⊗ₜ[K] b.principalF + qH) =
      (1 : A) ⊗ₜ[K] b.principalF + (b.diffDSPairAux A D qH b.gradeBound).2 := by
  apply b.ext_gradeProjA A
  intro r
  by_cases hr : (b.gradeBound : ℤ) < r
  · have hF : (1 : A) ⊗ₜ[K] b.principalF ∈ b.principalGradeA A (-1) := by
      rw [b.principalGradeA_def A]
      exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
    rw [b.gradeProjA_eq_zero_of_gradeBound_lt A (lt_of_lt_of_le hr (le_abs_self r)),
      map_add, b.gradeProjA_of_mem_ne A (by omega) hF, zero_add,
      b.gradeProjA_eq_zero_of_gradeBound_lt A (lt_of_lt_of_le hr (le_abs_self r))]
  · exact b.gradeProjA_diffDSPairAux_eq A D hqH b.gradeBound r (not_lt.mp hr)

theorem gradeProjA_mem_kostantSliceDirA {S : A ⊗[K] L}
    (hS : S ∈ b.kostantSliceDirA A) (n : ℤ) (hn : 1 ≤ n) :
    b.gradeProjA A n S ∈ b.kostantSliceDirA A ⊓ b.principalGradeA A n := by
  refine ⟨?_, b.gradeProjA_mem A n S⟩
  rw [b.kostantSliceDirA_def A] at hS ⊢
  rw [Submodule.baseChange_eq_span] at hS
  induction hS using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, rfl⟩ := hy
    change b.gradeProjA A n ((1 : A) ⊗ₜ[K] s) ∈ _
    rw [gradeProjA_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem 1
      ((b.mem_kostantSliceDir_iff_gradeProj.mp hs).2 n hn).1
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul a _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ a h1

/-- **Differential Drinfeld--Sokolov gauge reduction (existence & uniqueness)**
(`\label{thm:kostant-diff-ds}`(1)): for every `q_H ∈ H_A`, there exists a unique pair
`(X, S) ∈ n⁺_A × 𝔰_A` satisfying `Gauge_D(X)(1 ⊗ F_pr + q_H) = 1 ⊗ F_pr + S`. -/
theorem existsUnique_diffDS (D : Derivation K A A) {qH : A ⊗[K] L}
    (hqH : qH ∈ cartanA (H := H) A) :
    ∃! p : (A ⊗[K] L) × (A ⊗[K] L),
      p.1 ∈ b.posNilradicalA A ∧ p.2 ∈ b.kostantSliceDirA A ∧
        b.gaugeTransform A D p.1 ((1 : A) ⊗ₜ[K] b.principalF + qH) =
          (1 : A) ⊗ₜ[K] b.principalF + p.2 := by
  refine ⟨b.diffDSPairAux A D qH b.gradeBound,
    ⟨(b.diffDSPairAux_mem A D qH b.gradeBound).1,
      (b.diffDSPairAux_mem A D qH b.gradeBound).2.2.1,
      b.gaugeTransform_diffDSPairAux A D hqH⟩, ?_⟩
  rintro ⟨X, S⟩ ⟨hX, hS, heq⟩
  set X0 := (b.diffDSPairAux A D qH b.gradeBound).1
  set S0 := (b.diffDSPairAux A D qH b.gradeBound).2
  have hX0 := (b.diffDSPairAux_mem A D qH b.gradeBound).1
  have hS0 := (b.diffDSPairAux_mem A D qH b.gradeBound).2.2.1
  have heq0 := b.gaugeTransform_diffDSPairAux A D hqH
  have hqH_grade0 : qH ∈ b.principalGradeA A 0 := by rwa [b.principalGradeA_zero_eq A]
  have hqH_supp : ∀ r : ℤ, r < 0 → b.gradeProjA A r qH = 0 := fun r hr ↦
    b.gradeProjA_of_mem_ne A (by omega) hqH_grade0
  have hF : (1 : A) ⊗ₜ[K] b.principalF ∈ b.principalGradeA A (-1) := by
    rw [b.principalGradeA_def A]
    exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
  have hS_supp : ∀ r : ℤ, r ≤ 0 → b.gradeProjA A r S = 0 := fun r hr ↦
    (b.mem_posNilradicalA_iff_gradeProjA A).mp (b.kostantSliceDirA_le_posNilradicalA A hS) r hr
  have hS0_supp : ∀ r : ℤ, r ≤ 0 → b.gradeProjA A r S0 = 0 := fun r hr ↦
    (b.mem_posNilradicalA_iff_gradeProjA A).mp (b.kostantSliceDirA_le_posNilradicalA A hS0) r hr
  have hind : ∀ (n : ℕ),
      (∀ r : ℤ, r ≤ (n : ℤ) → b.gradeProjA A r X = b.gradeProjA A r X0) ∧
      (∀ r : ℤ, r ≤ ((n : ℤ) - 1) → b.gradeProjA A r S = b.gradeProjA A r S0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · rw [(b.mem_posNilradicalA_iff_gradeProjA A).mp hX r hr,
          (b.mem_posNilradicalA_iff_gradeProjA A).mp hX0 r hr]
      · rw [hS_supp r (by omega), hS0_supp r (by omega)]
    | succ n ihn =>
      rcases ihn with ⟨ihX, ihS⟩
      have hstep := b.gradeProjA_gaugeTransform_sub_lie_congr A D hX hX0 hqH_supp n
        (Nat.cast_nonneg n) ihX
      dsimp only at heq
      rw [heq, heq0] at hstep
      by_cases hn0 : n = 0
      · subst hn0
        have hS0_0 : b.gradeProjA A 0 S = 0 := hS_supp 0 le_rfl
        have hS00_0 : b.gradeProjA A 0 S0 = 0 := hS0_supp 0 le_rfl
        have hF0 : b.gradeProjA A 0 ((1 : A) ⊗ₜ[K] b.principalF) = 0 :=
          b.gradeProjA_of_mem_ne A (by omega) hF
        change b.gradeProjA A 0 ((1 : A) ⊗ₜ[K] b.principalF + S) -
            ⁅b.gradeProjA A 1 X, (1 : A) ⊗ₜ[K] b.principalF⁆ =
          b.gradeProjA A 0 ((1 : A) ⊗ₜ[K] b.principalF + S0) -
            ⁅b.gradeProjA A 1 X0, (1 : A) ⊗ₜ[K] b.principalF⁆ at hstep
        rw [map_add, map_add, hF0, hS0_0, hS00_0, zero_add,
          zero_sub, zero_sub, neg_inj] at hstep
        have hX1 : b.gradeProjA A 1 X = b.gradeProjA A 1 X0 := by
          have h1 := b.invAdPrincipalFOne_baseChange_lie_principalF A
            (b.gradeProjA_mem A 1 X)
          have h2 := b.invAdPrincipalFOne_baseChange_lie_principalF A
            (b.gradeProjA_mem A 1 X0)
          rw [← h1, hstep, h2]
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · rcases lt_or_eq_of_le hr with hr0 | rfl
          · exact ihX r (by omega)
          · exact hX1
        · rw [hS_supp r (by omega), hS0_supp r (by omega)]
      · have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
        have hS_n := b.gradeProjA_mem_kostantSliceDirA A hS n hn1
        have hS0_n := b.gradeProjA_mem_kostantSliceDirA A hS0 n hn1
        have hFn : b.gradeProjA A (n : ℤ) ((1 : A) ⊗ₜ[K] b.principalF) = 0 :=
          b.gradeProjA_of_mem_ne A (by omega) hF
        change b.gradeProjA A (n : ℤ) ((1 : A) ⊗ₜ[K] b.principalF + S) -
            ⁅b.gradeProjA A ((n : ℤ) + 1) X, (1 : A) ⊗ₜ[K] b.principalF⁆ =
          b.gradeProjA A (n : ℤ) ((1 : A) ⊗ₜ[K] b.principalF + S0) -
            ⁅b.gradeProjA A ((n : ℤ) + 1) X0, (1 : A) ⊗ₜ[K] b.principalF⁆ at hstep
        rw [map_add, map_add, hFn, zero_add, zero_add] at hstep
        have hpair1 := b.dsStep_left_right_baseChange_eq A hn1
          (b.gradeProjA_mem A ((n : ℤ) + 1) X) hS_n
        have hpair2 := b.dsStep_left_right_baseChange_eq A hn1
          (b.gradeProjA_mem A ((n : ℤ) + 1) X0) hS0_n
        have hXn1 : b.gradeProjA A ((n : ℤ) + 1) X = b.gradeProjA A ((n : ℤ) + 1) X0 := by
          rw [← hpair1.1, hstep, hpair2.1]
        have hSn : b.gradeProjA A n S = b.gradeProjA A n S0 := by
          rw [← hpair1.2, hstep, hpair2.2]
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · rcases lt_or_eq_of_le hr with hr0 | rfl
          · exact ihX r (by omega)
          · exact hXn1
        · have hr' : r ≤ (n : ℤ) := by push_cast at hr; omega
          rcases lt_or_eq_of_le hr' with hr0 | rfl
          · exact ihS r (by omega)
          · exact hSn
  have hX_eq : X = X0 := by
    apply b.ext_gradeProjA A
    intro r
    by_cases hr : r ≤ (b.gradeBound : ℤ)
    · exact (hind b.gradeBound).1 r hr
    · rw [b.gradeProjA_eq_zero_of_gradeBound_lt A (lt_of_lt_of_le (not_le.mp hr) (le_abs_self r)),
        b.gradeProjA_eq_zero_of_gradeBound_lt A (lt_of_lt_of_le (not_le.mp hr) (le_abs_self r))]
  have hS_eq : S = S0 := by
    apply b.ext_gradeProjA A
    intro r
    by_cases hr : r ≤ (b.gradeBound : ℤ)
    · exact (hind (b.gradeBound + 1)).2 r (by omega)
    · rw [b.gradeProjA_eq_zero_of_gradeBound_lt A (lt_of_lt_of_le (not_le.mp hr) (le_abs_self r)),
        b.gradeProjA_eq_zero_of_gradeBound_lt A (lt_of_lt_of_le (not_le.mp hr) (le_abs_self r))]
  exact Prod.ext hX_eq hS_eq

/-- The canonical differential Drinfeld--Sokolov gauge element `X ∈ n⁺_A`. -/
noncomputable def diffDSGauge (D : Derivation K A A) (qH : A ⊗[K] L) : A ⊗[K] L :=
  (b.diffDSPairAux A D qH b.gradeBound).1

/-- The canonical differential Drinfeld--Sokolov slice element `S ∈ 𝔰_A`. -/
noncomputable def diffDSSlice (D : Derivation K A A) (qH : A ⊗[K] L) : A ⊗[K] L :=
  (b.diffDSPairAux A D qH b.gradeBound).2

/-- Definitional formula for `diffDSGauge`. -/
theorem diffDSGauge_def (D : Derivation K A A) (qH : A ⊗[K] L) :
    b.diffDSGauge A D qH = (b.diffDSPairAux A D qH b.gradeBound).1 := by rfl

/-- Definitional formula for `diffDSSlice`. -/
theorem diffDSSlice_def (D : Derivation K A A) (qH : A ⊗[K] L) :
    b.diffDSSlice A D qH = (b.diffDSPairAux A D qH b.gradeBound).2 := by rfl

theorem diffDSGauge_mem (D : Derivation K A A) (qH : A ⊗[K] L) :
    b.diffDSGauge A D qH ∈ b.posNilradicalA A :=
  (b.diffDSPairAux_mem A D qH b.gradeBound).1

theorem diffDSSlice_mem (D : Derivation K A A) (qH : A ⊗[K] L) :
    b.diffDSSlice A D qH ∈ b.kostantSliceDirA A :=
  (b.diffDSPairAux_mem A D qH b.gradeBound).2.2.1

theorem gaugeTransform_diffDSGauge (D : Derivation K A A) {qH : A ⊗[K] L}
    (hqH : qH ∈ cartanA (H := H) A) :
    b.gaugeTransform A D (b.diffDSGauge A D qH) ((1 : A) ⊗ₜ[K] b.principalF + qH) =
      (1 : A) ⊗ₜ[K] b.principalF + b.diffDSSlice A D qH :=
  b.gaugeTransform_diffDSPairAux A D hqH

theorem eq_diffDS_of_gaugeTransform_eq (D : Derivation K A A) {qH X S : A ⊗[K] L}
    (hqH : qH ∈ cartanA (H := H) A) (hX : X ∈ b.posNilradicalA A)
    (hS : S ∈ b.kostantSliceDirA A)
    (heq : b.gaugeTransform A D X ((1 : A) ⊗ₜ[K] b.principalF + qH) =
      (1 : A) ⊗ₜ[K] b.principalF + S) :
    X = b.diffDSGauge A D qH ∧ S = b.diffDSSlice A D qH := by
  have h1 := (b.existsUnique_diffDS A D hqH).unique
    (y₁ := (X, S)) (y₂ := (b.diffDSGauge A D qH, b.diffDSSlice A D qH))
    ⟨hX, hS, heq⟩ ⟨b.diffDSGauge_mem A D qH, b.diffDSSlice_mem A D qH,
      b.gaugeTransform_diffDSGauge A D hqH⟩
  exact Prod.ext_iff.mp h1

/-- Functoriality of `diffDSGauge` and `diffDSSlice` under a `K`-algebra morphism `φ : A →ₐ[K] B`
intertwining derivations `D_A` and `D_B`. -/
theorem map_diffDS {B : Type*} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (D_A : Derivation K A A) (D_B : Derivation K B B)
    (hφ : ∀ a : A, φ (D_A a) = D_B (φ a)) {qH : A ⊗[K] L}
    (hqH : qH ∈ cartanA (H := H) A) :
    LinearMap.rTensor L φ.toLinearMap (b.diffDSGauge A D_A qH) =
      b.diffDSGauge B D_B (LinearMap.rTensor L φ.toLinearMap qH) ∧
    LinearMap.rTensor L φ.toLinearMap (b.diffDSSlice A D_A qH) =
      b.diffDSSlice B D_B (LinearMap.rTensor L φ.toLinearMap qH) := by
  let f : A ⊗[K] L →ₗ[K] B ⊗[K] L := LinearMap.rTensor L φ.toLinearMap
  have hsmul : ∀ (a : A) (u : A ⊗[K] L), f (a • u) = φ a • f u := by
    intro a u
    induction u using TensorProduct.inductionOn with
    | tmul c y =>
      simp only [f, TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, map_mul]
    | add u₁ u₂ hu₁ hu₂ => simp only [smul_add, map_add, hu₁, hu₂]
  have hf_mem : ∀ (S : Submodule K L) {U : A ⊗[K] L},
      U ∈ S.baseChange A → f U ∈ S.baseChange B := by
    intro S U hU
    rw [Submodule.baseChange_eq_span] at hU
    induction hU using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      change f ((1 : A) ⊗ₜ[K] y) ∈ S.baseChange B
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
      exact Submodule.tmul_mem_baseChange_of_mem 1 hy
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul a u _ h1 =>
      rw [hsmul a u]
      exact Submodule.smul_mem _ (φ a) h1
  have hqHB : f qH ∈ cartanA (H := H) B := by
    rw [cartanA_def] at hqH ⊢
    exact hf_mem (H : Submodule K L) hqH
  have hXB : f (b.diffDSGauge A D_A qH) ∈ b.posNilradicalA B := by
    rw [b.posNilradicalA_def B]
    exact hf_mem _ (b.posNilradicalA_def A ▸ b.diffDSGauge_mem A D_A qH)
  have hSB : f (b.diffDSSlice A D_A qH) ∈ b.kostantSliceDirA B := by
    rw [b.kostantSliceDirA_def B]
    exact hf_mem _ (b.kostantSliceDirA_def A ▸ b.diffDSSlice_mem A D_A qH)
  have heqA := b.gaugeTransform_diffDSGauge A D_A hqH
  have heqB := congrArg f heqA
  rw [map_add, b.map_gaugeTransform A φ D_A D_B hφ, map_add] at heqB
  have h1F : f ((1 : A) ⊗ₜ[K] b.principalF) = (1 : B) ⊗ₜ[K] b.principalF := by
    simp [f]
  rw [h1F] at heqB
  exact b.eq_diffDS_of_gaugeTransform_eq B D_B hqHB hXB hSB heqB

end DiffDSMain

end LieAlgebra.Basis

