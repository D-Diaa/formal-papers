/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Foliation.SolvableStructure.PfaffianCoframe
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Family
public import TauCeti.Geometry.Manifold.IntegralCurve.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Triangular Exterior Derivatives and Local Exactness of Associated Pfaffian Forms

Triangular exterior derivative equations `dω_m = 0` and `dω_i = ∑_{j > i} θ_j ∧ ω_j`,
local exactness of `ω_m`, pullback closedness and local exactness when higher Pfaffian forms
vanish, constancy of Pfaffian primitives along integral curves tangent to `span {A}`, and
explicit benchmark witnesses on `ℝ²` and `ℝ³`.

Re-exports `PaperLib.Geometry.Foliation.SolvableStructure.PfaffianCoframe`.

## Main declarations

* `SolvableStructure.mextDeriv_solvablePfaffianForm_last`: closedness of the top associated
  Pfaffian `1`-form `ω_{m-1}` on `U`.
* `SolvableStructure.exists_mextDeriv_solvablePfaffianForm_eq_sum_wedge`: triangular exterior
  derivative structure `dω_i = ∑_{j > i} θ_j ∧ ω_j` on `U`.
* `SolvableStructure.exists_contMDiffOn_mextDeriv_solvablePfaffianForm_eq_sum_wedge`: `C^r`
  regularity of the triangular wedge coefficients `θ_j` when `(A, Y, τ)` is `C^(r + 1)`.
* `SolvableStructure.exists_contMDiff_primitive_solvablePfaffianForm_last`,
  `SolvableStructure.exists_primitive_solvablePfaffianForm_last`: local exactness of the top
  Pfaffian form.
* `SolvableStructure.isClosed_mpullback_solvablePfaffianForm`,
  `SolvableStructure.exists_primitive_mpullback_solvablePfaffianForm`: closedness and local
  exactness of pullbacks `ι^* ω_i` annihilating higher Pfaffian forms `ω_j` (`j > i`).
* `SolvableStructure.const_of_tangent_span_solvablePfaffianForm`,
  `SolvableStructure.const_of_isMIntegralCurveOn_exact_pfaffian`: constancy of exact Pfaffian
  primitives along curves tangent to `span {A}` and integral curves of `A`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace SolvableStructure

section DualCoframe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem mem_augmentedDistribution_of_le {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} (i : Fin m) {c : Fin (1 + m)}
    (hc : c < Fin.natAdd 1 i) (x : M) :
    Fin.append (fun _ : Fin 1 ↦ A) Y c x ∈
      augmentedDistribution (fun _ : Fin 1 ↦ A) Y i.castSucc x := by
  have hgen : ∀ (k : Fin (m + 1)) (c : Fin (1 + m)), c.val < 1 + k.val →
      Fin.append (fun _ : Fin 1 ↦ A) Y c x ∈
        augmentedDistribution (fun _ : Fin 1 ↦ A) Y k x := by
    intro k; induction k using Fin.induction with
    | zero =>
      intro c hc0; have hc_eq : c = Fin.castAdd m 0 := Fin.ext (by simp at hc0 ⊢; omega)
      rw [hc_eq, augmentedDistribution_zero]
      exact Submodule.subset_span ⟨0, by simp [Fin.append, Fin.addCases]⟩
    | succ j ih =>
      intro c hcj; rw [augmentedDistribution_succ]
      have hcj' : c.val < (1 + j.val) + 1 := by simpa [Nat.add_assoc] using hcj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hcj') with hlt | heq
      · exact Submodule.mem_sup_left (ih c hlt)
      · have hc_eq : c = Fin.natAdd 1 j := Fin.ext (by simp [heq])
        rw [hc_eq, Fin.append_right]
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  exact hgen i.castSucc c hc

private theorem castDeg_apply' {a b : ℕ} (h : a = b) (φ : RoughForm I M ℝ a) (x : M)
    (u : Fin b → TangentSpace I x) : (h ▸ φ) x u = φ x (u ∘ Fin.cast h) := by subst h; rfl

private noncomputable def dualCoframeFirst {m : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (m + 1)) :
    RoughForm I M ℝ 1 :=
  fun x ↦ ((-1 : ℝ) ^ m * (solvableVolumeFactor A Y τ x)⁻¹) •
    interiorIter (F := ℝ) (d := 1) Y ((add_comm 1 m).symm ▸ τ) x

private theorem dualCoframeFirst_apply {m : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (m + 1))
    (x : M) (v : Fin 1 → TangentSpace I x) :
    dualCoframeFirst A Y τ x v =
      (-1 : ℝ) ^ m * (solvableVolumeFactor A Y τ x)⁻¹ * τ x (Fin.snoc (Y · x) (v 0)) := by
  rw [dualCoframeFirst, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    interiorIter_apply, castDeg_apply']
  refine congrArg (fun u ↦ (-1 : ℝ) ^ m * (solvableVolumeFactor A Y τ x)⁻¹ * τ x u)
    (funext fun j ↦ ?_)
  simp only [comp_apply, Fin.cast_cast, Fin.cast_refl]
  cases j using Fin.lastCases with
  | last =>
    change Fin.append (Y · x) v (Fin.natAdd m (0 : Fin 1)) = _; rw [Fin.append_right, Fin.snoc_last]
  | cast r =>
    change Fin.append (Y · x) v (Fin.castAdd 1 r) = _; rw [Fin.append_left, Fin.snoc_castSucc]

private theorem dualCoframeFirst_apply_self {m : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (m + 1))
    {x : M} (hlam : solvableVolumeFactor A Y τ x ≠ 0) :
    dualCoframeFirst A Y τ x ![A x] = 1 := by
  rw [dualCoframeFirst_apply, Matrix.cons_val_fin_one]
  have hsnoc : Fin.snoc (Y · x) (A x) =
      Fin.insertNth (α := fun _ ↦ TangentSpace I x) (Fin.last m) (A x) (Y · x) := by
    ext j; cases j using Fin.lastCases with
    | last => simp
    | cast r => rw [Fin.snoc_castSucc, ← Fin.succAbove_last (n := m), Fin.insertNth_apply_succAbove]
  have hmap : τ x (Fin.insertNth (α := fun _ ↦ TangentSpace I x) (Fin.last m) (A x) (Y · x)) =
      (-1 : ℝ) ^ m * τ x (Matrix.vecCons (A x) (Y · x)) := by
    simpa [smul_eq_mul] using (τ x).toAlternatingMap.map_insertNth (Fin.last m) (A x) (Y · x)
  rw [hsnoc, hmap]
  have hcons : Matrix.vecCons (A x) (Y · x) = Fin.cons (A x) (Y · x) := rfl
  rw [hcons, ← solvableVolumeFactor_def]
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨m, by omega⟩
  rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ m * (solvableVolumeFactor A Y τ x)⁻¹),
    ← mul_assoc, hsq, one_mul, inv_mul_cancel₀ hlam]

private theorem dualCoframeFirst_apply_symm {m : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (m + 1))
    (j : Fin m) (x : M) : dualCoframeFirst A Y τ x ![Y j x] = 0 := by
  rw [dualCoframeFirst_apply, Matrix.cons_val_fin_one]
  have heq : (Fin.snoc (Y · x) (Y j x) : Fin (m + 1) → TangentSpace I x) j.castSucc =
      (Fin.snoc (Y · x) (Y j x) : Fin (m + 1) → TangentSpace I x) (Fin.last m) := by simp
  rw [(τ x).map_eq_zero_of_eq _ heq (Fin.castSucc_ne_last j), mul_zero]

private noncomputable def dualCoframe {m : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (m + 1)) :
    Fin (1 + m) → RoughForm I M ℝ 1 :=
  Fin.addCases (fun _ ↦ dualCoframeFirst A Y τ)
    (fun i ↦ ((-1 : ℝ) ^ (m - 1 - i.val)) • solvablePfaffianForm A Y τ i)

private theorem dualCoframe_apply_frame [IsManifold I 1 M] [FiniteDimensional ℝ E] {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {U : Set M}
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E) (hτ : ∀ x ∈ U, τ x ≠ 0)
    (a b : Fin (1 + m)) {x : M} (hx : x ∈ U) :
    dualCoframe A Y τ a x ![Fin.append (fun _ : Fin 1 ↦ A) Y b x] = if a = b then 1 else 0 := by
  have hlam := solvableVolumeFactor_ne_zero h hdim hτ hx
  cases a using Fin.addCases with
  | left a₀ =>
    fin_cases a₀; cases b using Fin.addCases with
    | left b₀ => fin_cases b₀; simpa [dualCoframe] using dualCoframeFirst_apply_self A Y τ hlam
    | right bj =>
      have hne : (Fin.castAdd m (0 : Fin 1) : Fin (1 + m)) ≠ Fin.natAdd 1 bj :=
        fun heq ↦ by have hv := congrArg Fin.val heq; simp at hv; omega
      split_ifs with h_eq
      · exact (hne h_eq).elim
      · simpa [dualCoframe] using dualCoframeFirst_apply_symm A Y τ bj x
  | right ai =>
    cases b using Fin.addCases with
    | left b₀ =>
      fin_cases b₀
      have hne : (Fin.natAdd 1 ai : Fin (1 + m)) ≠ Fin.castAdd m 0 :=
        fun heq ↦ by have hv := congrArg Fin.val heq; simp at hv
      split_ifs with h_eq
      · exact (hne h_eq).elim
      · simp [dualCoframe, solvablePfaffianForm_apply_self]
    | right bj =>
      have hBj : Fin.append (fun _ : Fin 1 ↦ A) Y (Fin.natAdd 1 bj) x = Y bj x :=
        congrFun (Fin.append_right _ _ bj) x
      simp only [dualCoframe, Fin.addCases_right, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, Fin.natAdd_inj, hBj,
        solvablePfaffianForm_apply_symm h hdim hτ ai bj hx]
      split_ifs with hij
      · subst hij; rw [← pow_add]; exact Even.neg_one_pow ⟨m - 1 - ai.val, by omega⟩
      · rw [mul_zero]

private theorem twoForm_eq_sum_wedge_dualCoframe [IsManifold I 1 M] [FiniteDimensional ℝ E] {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {U : Set M}
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E) (hτ : ∀ x ∈ U, τ x ≠ 0)
    (Ω : RoughForm I M ℝ 2) {x : M} (hx : x ∈ U) :
    Ω x = ∑ a : Fin (1 + m), ∑ b : Fin (1 + m),
      if a < b then
        (Ω x ![Fin.append (fun _ : Fin 1 ↦ A) Y a x,
          Fin.append (fun _ : Fin 1 ↦ A) Y b x]) •
          ((dualCoframe A Y τ a).wedge (dualCoframe A Y τ b) x)
      else 0 := by
  let B : Fin (1 + m) → Π y : M, TangentSpace I y := Fin.append (fun _ : Fin 1 ↦ A) Y
  let β := dualCoframe A Y τ
  have hexpand : ∀ u : TangentSpace I x, u = ∑ a : Fin (1 + m), (β a x ![u]) • B a x := by
    intro u
    have hu_top : u ∈ Submodule.span ℝ (Set.range (B · x)) := by
      have hB : (B · x) = Fin.append (fun _ : Fin 1 ↦ A x) (Y · x) := by
        ext a; cases a using Fin.addCases with
        | left a₀ => fin_cases a₀; rfl
        | right bi => simp [B, Fin.append_right]
      rw [hB]; exact h.span_eq_top hdim hx ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hu_top
    refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
    have hcoeff : β a x ![∑ b : Fin (1 + m), c b • B b x] =
        ∑ b : Fin (1 + m), c b * β a x ![B b x] := by
      rw [← RoughForm.eval_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [map_smul, RoughForm.eval_apply, smul_eq_mul]
    rw [hcoeff]
    have hdual : ∀ b, β a x ![B b x] =
        dualCoframe A Y τ a x ![Fin.append (fun _ : Fin 1 ↦ A) Y b x] := fun _ ↦ rfl
    simp_rw [hdual, dualCoframe_apply_frame h hdim hτ _ _ hx]; simp
  ext v; have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm; rw [hv]
  have hbilin : ∀ u w : TangentSpace I x,
      Ω x ![u, w] = ∑ a : Fin (1 + m), ∑ b : Fin (1 + m),
        (β a x ![u]) * (β b x ![w]) * Ω x ![B a x, B b x] := by
    intro u w
    let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      MultilinearMap.toBilinMap (Ω x).toMultilinearMap
    have hL : ∀ p q : TangentSpace I x, L p q = Ω x ![p, q] := fun _ _ ↦
      MultilinearMap.toBilinMap_apply _ _ _
    rw [← hL u w]; conv_lhs => rw [hexpand u, hexpand w]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hL,
      Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hbilin (v 0) (v 1)]; simp only [ContinuousAlternatingMap.sum_apply]
  have hsplit : ∀ a b : Fin (1 + m),
      (β a x ![v 0]) * (β b x ![v 1]) * Ω x ![B a x, B b x] =
        (if a < b then Ω x ![B a x, B b x] * (β a x ![v 0] * β b x ![v 1]) else 0) +
        (if b < a then -Ω x ![B b x, B a x] * (β a x ![v 0] * β b x ![v 1]) else 0) := by
    intro a b; rcases lt_trichotomy a b with hab | rfl | hba
    · simp [hab, not_lt_of_gt hab]; ring
    · have hdiag : Ω x ![B a x, B a x] = 0 :=
        (Ω x).map_eq_zero_of_eq ![B a x, B a x] (i := 0) (j := 1) rfl (by decide)
      simp [hdiag]
    · simp only [not_lt_of_gt hba, ↓reduceIte, hba, zero_add]
      have hskew : Ω x ![B a x, B b x] = -Ω x ![B b x, B a x] := by
        have hs := (Ω x).map_swap ![B a x, B b x] (by decide : (0 : Fin 2) ≠ 1)
        have hsw : ![B a x, B b x] ∘ Equiv.swap (0 : Fin 2) 1 = ![B b x, B a x] := by
          ext i; fin_cases i <;> rfl
        rw [hsw] at hs; change Ω x ![B b x, B a x] = -Ω x ![B a x, B b x] at hs; linarith
      rw [hskew]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap_sum :
      (∑ a : Fin (1 + m), ∑ b : Fin (1 + m),
        if b < a then -Ω x ![B b x, B a x] * (β a x ![v 0] * β b x ![v 1]) else 0) =
      ∑ a : Fin (1 + m), ∑ b : Fin (1 + m),
        if a < b then -(Ω x ![B a x, B b x] * (β b x ![v 0] * β a x ![v 1])) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  rw [hswap_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hab
  · rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, RoughForm.wedge_apply_one_one]; ring
  · simp

private theorem mdifferentiableOn_frame [IsManifold I 1 M] {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U) (c : Fin (1 + m)) :
    MDiff[U] (T% (Fin.append (fun _ : Fin 1 ↦ A) Y c)) := by
  have hsol := isSolvableStructureOn_iff.mp h
  cases c using Fin.addCases with
  | left a₀ => fin_cases a₀; exact (hsol.1 0).mdifferentiableOn one_ne_zero
  | right bj =>
    rw [Fin.append_right]
    exact (isDistributionSymmetryOn_iff.mp (hsol.2.2.2 bj)).1.mdifferentiableOn one_ne_zero

private theorem solvablePfaffianForm_apply_mem_augmentedDistribution
    [IsManifold I 1 M] [FiniteDimensional ℝ E] {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {U : Set M}
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E) (hτ : ∀ x ∈ U, τ x ≠ 0)
    (i : Fin m) {x : M} (hx : x ∈ U) {v : TangentSpace I x}
    (hv : v ∈ augmentedDistribution (fun _ : Fin 1 ↦ A) Y i.castSucc x) :
    solvablePfaffianForm A Y τ i x ![v] = 0 := by
  have hgen : ∀ (k : Fin (m + 1)), k.val ≤ i.val →
      ∀ v ∈ augmentedDistribution (fun _ : Fin 1 ↦ A) Y k x,
        solvablePfaffianForm A Y τ i x ![v] = 0 := by
    intro k; induction k using Fin.induction with
    | zero =>
      intro _ v hv0; rw [augmentedDistribution_zero] at hv0
      obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hv0
      rw [Fin.sum_univ_one, ← RoughForm.eval_apply, map_smul, RoughForm.eval_apply,
        solvablePfaffianForm_apply_self, smul_zero]
    | succ j ih =>
      intro hji v hvj; rw [augmentedDistribution_succ, Submodule.mem_sup] at hvj
      obtain ⟨u, hu, w, hw, rfl⟩ := hvj; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hne : i ≠ j := fun heq ↦ by subst heq; simp at hji
      rw [← RoughForm.eval_apply, map_add, map_smul, RoughForm.eval_apply, RoughForm.eval_apply,
        ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self j.val) hji)) u hu,
        solvablePfaffianForm_apply_symm h hdim hτ i j hx]
      simp [hne]
  exact hgen i.castSucc le_rfl v hv

end DualCoframe

section TriangularStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

private theorem contMDiffAt_castDeg' {r : WithTop ℕ∞} {a b : ℕ} (h : a = b)
    {φ : RoughForm I M ℝ a} {x : M}
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin a]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin a]→L[ℝ] ℝ) y (φ y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin b]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin b]→L[ℝ] ℝ) y ((h ▸ φ) y)) x := by subst h; exact hφ

variable [FiniteDimensional ℝ E]

private theorem mextDeriv_solvablePfaffianForm_apply_frame_eq_zero {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {U : Set M} (hU : IsOpen U)
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E)
    (hτ_diff : MDifferentiableOn I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) U)
    (hτ_nz : ∀ x ∈ U, τ x ≠ 0) (i : Fin m) {a b : Fin (1 + m)}
    (ha : a ≤ Fin.natAdd 1 i) (hb : b ≤ Fin.natAdd 1 i) {x : M} (hx : x ∈ U) :
    mextDeriv (solvablePfaffianForm A Y τ i) x
      ![Fin.append (fun _ : Fin 1 ↦ A) Y a x, Fin.append (fun _ : Fin 1 ↦ A) Y b x] = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hsol := isSolvableStructureOn_iff.mp h
  let B : Fin (1 + m) → Π y : M, TangentSpace I y := Fin.append (fun _ : Fin 1 ↦ A) Y
  have hω_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (solvablePfaffianForm A Y τ i y)) x :=
    mdifferentiableAt_solvablePfaffianForm
      (((hsol.1 0).mdifferentiableOn one_ne_zero x hx).mdifferentiableAt (hU.mem_nhds hx))
      (fun j ↦ ((isDistributionSymmetryOn_iff.mp (hsol.2.2.2 j)).1.mdifferentiableOn
        one_ne_zero x hx).mdifferentiableAt (hU.mem_nhds hx))
      ((hτ_diff x hx).mdifferentiableAt (hU.mem_nhds hx))
      (solvableVolumeFactor_ne_zero h hdim hτ_nz hx) i
  have hBa : MDifferentiableAt I I.tangent (fun y ↦ (B a y : TangentBundle I M)) x :=
    (mdifferentiableOn_frame h a x hx).mdifferentiableAt (hU.mem_nhds hx)
  have hBb : MDifferentiableAt I I.tangent (fun y ↦ (B b y : TangentBundle I M)) x :=
    (mdifferentiableOn_frame h b x hx).mdifferentiableAt (hU.mem_nhds hx)
  rw [mextDeriv_apply_one hω_diff hBa hBb]
  have hconst : ∀ c : Fin (1 + m),
      mvfderiv I (fun y ↦ solvablePfaffianForm A Y τ i y ![B c y]) x = 0 := by
    intro c
    have hev : (fun y ↦ solvablePfaffianForm A Y τ i y ![B c y]) =ᶠ[𝓝 x]
        fun _ ↦ solvablePfaffianForm A Y τ i x ![B c x] := by
      filter_upwards [hU.mem_nhds hx] with y hy
      cases c using Fin.addCases with
      | left c₀ => fin_cases c₀; simp [B, solvablePfaffianForm_apply_self]
      | right cj =>
        simp [B, solvablePfaffianForm_apply_symm h hdim hτ_nz i cj hy,
          solvablePfaffianForm_apply_symm h hdim hτ_nz i cj hx]
    rw [hev.mvfderiv_eq, mvfderiv_const]
  rw [hconst b, hconst a, zero_apply, zero_apply, sub_self, zero_sub, neg_eq_zero]
  have hbr_mem : mlieBracket I (B a) (B b) x ∈
      augmentedDistribution (fun _ : Fin 1 ↦ A) Y i.castSucc x := by
    have hinv := h.isInvolutiveDistributionOn_augmented hU i.castSucc
    have hsym := isDistributionSymmetryOn_iff.mp (hsol.2.2.2 i)
    have hBi : B (Fin.natAdd 1 i) = Y i := Fin.append_right _ _ i
    rcases lt_or_eq_of_le ha with ha_lt | rfl <;> rcases lt_or_eq_of_le hb with hb_lt | rfl
    · exact hinv.mlieBracket_mem hU Subset.rfl (mdifferentiableOn_frame h a)
        (mdifferentiableOn_frame h b) (fun y _ ↦ mem_augmentedDistribution_of_le i ha_lt y)
        (fun y _ ↦ mem_augmentedDistribution_of_le i hb_lt y) hx
    · rw [hBi, mlieBracket_swap_apply]
      exact (augmentedDistribution _ Y i.castSucc x).neg_mem
        (hsym.2.2 hU Subset.rfl (mdifferentiableOn_frame h a)
          (fun y _ ↦ mem_augmentedDistribution_of_le i ha_lt y) x hx)
    · rw [hBi]
      exact hsym.2.2 hU Subset.rfl (mdifferentiableOn_frame h b)
        (fun y _ ↦ mem_augmentedDistribution_of_le i hb_lt y) x hx
    · rw [mlieBracket_self]; exact (augmentedDistribution _ Y i.castSucc x).zero_mem
  exact solvablePfaffianForm_apply_mem_augmentedDistribution h hdim hτ_nz i hx hbr_mem

private noncomputable def triangularWedgeForm {m : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (m + 1))
    (i j : Fin m) : RoughForm I M ℝ 1 :=
  fun y ↦ ∑ a : Fin (1 + m),
    if a < Fin.natAdd 1 j then
      ((-1 : ℝ) ^ (m - 1 - j.val) *
        mextDeriv (solvablePfaffianForm A Y τ i) y
          ![Fin.append (fun _ : Fin 1 ↦ A) Y a y, Y j y]) •
        dualCoframe A Y τ a y
    else 0

private theorem mextDeriv_solvablePfaffianForm_eq_sum_wedge_aux {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {U : Set M} (hU : IsOpen U)
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E)
    (hτ_diff : MDifferentiableOn I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) U)
    (hτ_nz : ∀ x ∈ U, τ x ≠ 0) (i : Fin m) {x : M} (hx : x ∈ U) :
    mextDeriv (solvablePfaffianForm A Y τ i) x =
      ∑ j : Fin m, if i < j then
        (triangularWedgeForm A Y τ i j).wedge (solvablePfaffianForm A Y τ j) x
      else 0 := by
  let B : Fin (1 + m) → Π y : M, TangentSpace I y := Fin.append (fun _ : Fin 1 ↦ A) Y
  let β := dualCoframe A Y τ
  let Ω := mextDeriv (solvablePfaffianForm A Y τ i)
  change Ω x = _; rw [twoForm_eq_sum_wedge_dualCoframe h hdim hτ_nz Ω hx]
  have hinner : ∀ a : Fin (1 + m),
      (∑ b : Fin (1 + m), if a < b then Ω x ![B a x, B b x] • (β a).wedge (β b) x else 0) =
      ∑ j : Fin m, if i < j then
        if a < Fin.natAdd 1 j then
          ((-1 : ℝ) ^ (m - 1 - j.val) * Ω x ![B a x, Y j x]) •
            (β a).wedge (solvablePfaffianForm A Y τ j) x
        else 0
      else 0 := by
    intro a; rw [Fin.sum_univ_add, Fin.sum_univ_one]
    have h0 : ¬ (a < (Fin.castAdd m (0 : Fin 1) : Fin (1 + m))) := fun hlt ↦ by
      have hv : a.val < (Fin.castAdd m (0 : Fin 1) : Fin (1 + m)).val := hlt; simp at hv
    simp only [h0, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hBj : B (Fin.natAdd 1 j) x = Y j x := congrFun (Fin.append_right _ _ j) x
    have hβj : β (Fin.natAdd 1 j) =
        ((-1 : ℝ) ^ (m - 1 - j.val)) • solvablePfaffianForm A Y τ j := by
      simp [β, dualCoframe]
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      by_cases haj : a < Fin.natAdd 1 j
      · simp only [haj, ↓reduceIte]
        rw [hBj, hβj, RoughForm.wedge_smul_right, Pi.smul_apply, smul_smul, mul_comm]
      · simp [haj]
    · simp only [hij, ↓reduceIte]
      by_cases haj : a < Fin.natAdd 1 j
      · simp only [haj, ↓reduceIte]
        have hle_j : Fin.natAdd 1 j ≤ Fin.natAdd 1 i :=
          show (Fin.natAdd 1 j).val ≤ (Fin.natAdd 1 i).val by
            simpa using Nat.add_le_add_left (Nat.not_lt.mp hij) 1
        rw [mextDeriv_solvablePfaffianForm_apply_frame_eq_zero hU h hdim hτ_diff hτ_nz i
          ((le_of_lt haj).trans hle_j) hle_j hx, zero_smul]
      · simp only [haj, ↓reduceIte]
  change (∑ a : Fin (1 + m), ∑ b : Fin (1 + m),
    if a < b then Ω x ![B a x, B b x] • (β a).wedge (β b) x else 0) = _
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]; ext v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm; rw [hv]
    have hL : (∑ a : Fin (1 + m), if a < Fin.natAdd 1 j then
        ((-1 : ℝ) ^ (m - 1 - j.val) * Ω x ![B a x, Y j x]) •
          (β a).wedge (solvablePfaffianForm A Y τ j) x else 0) ![v 0, v 1] =
        ∑ a : Fin (1 + m), if a < Fin.natAdd 1 j then
          ((-1 : ℝ) ^ (m - 1 - j.val) * Ω x ![B a x, Y j x]) *
            (β a x ![v 0] * solvablePfaffianForm A Y τ j x ![v 1] -
             β a x ![v 1] * solvablePfaffianForm A Y τ j x ![v 0]) else 0 := by
      rw [ContinuousAlternatingMap.sum_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a < Fin.natAdd 1 j <;> simp [ha, RoughForm.wedge_apply_one_one]
    have hR : ((triangularWedgeForm A Y τ i j).wedge
        (solvablePfaffianForm A Y τ j) x) ![v 0, v 1] =
        ∑ a : Fin (1 + m), if a < Fin.natAdd 1 j then
          ((-1 : ℝ) ^ (m - 1 - j.val) * Ω x ![B a x, Y j x]) *
            (β a x ![v 0] * solvablePfaffianForm A Y τ j x ![v 1] -
             β a x ![v 1] * solvablePfaffianForm A Y τ j x ![v 0]) else 0 := by
      rw [RoughForm.wedge_apply_one_one, triangularWedgeForm,
        ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.sum_apply,
        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a < Fin.natAdd 1 j <;> simp [ha, B, β, Ω]; ring
    exact hL.trans hR.symm
  · simp [hij]

/-- **Closedness of the Top Pfaffian Form.** For a full solvable structure on an open set `U` with
`m = k + 1` and a nowhere-vanishing differentiable `(k + 2)`-form `τ`, the top associated Pfaffian
`1`-form `solvablePfaffianForm A Y τ (Fin.last k)` is closed on `U`. -/
theorem mextDeriv_solvablePfaffianForm_last {k : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin (k + 1) → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (k + 2)}
    {U : Set M} (hU : IsOpen U) (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + (k + 1) = Module.finrank ℝ E)
    (hτ_diff : MDifferentiableOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 2)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 2)]→L[ℝ] ℝ) y (τ y)) U)
    (hτ_nz : ∀ x ∈ U, τ x ≠ 0) {x : M} (hx : x ∈ U) :
    mextDeriv (solvablePfaffianForm A Y τ (Fin.last k)) x = 0 := by
  rw [mextDeriv_solvablePfaffianForm_eq_sum_wedge_aux hU h hdim hτ_diff hτ_nz (Fin.last k) hx]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [Fin.not_lt.mpr (Fin.le_last j)]

/-- **Triangular Exterior Derivative Structure.** For a full solvable structure on an open set `U`
and a nowhere-vanishing differentiable `(m + 1)`-form `τ`, there exist `1`-forms
`θ : Fin m → RoughForm I M ℝ 1` such that `dω_i = ∑_{j > i} θ_j ∧ ω_j` on `U`. -/
theorem exists_mextDeriv_solvablePfaffianForm_eq_sum_wedge {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {U : Set M} (hU : IsOpen U)
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E)
    (hτ_diff : MDifferentiableOn I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) U)
    (hτ_nz : ∀ x ∈ U, τ x ≠ 0) (i : Fin m) :
    ∃ θ : Fin m → RoughForm I M ℝ 1,
      ∀ x ∈ U, mextDeriv (solvablePfaffianForm A Y τ i) x =
        ∑ j : Fin m, if i < j then (θ j).wedge (solvablePfaffianForm A Y τ j) x else 0 :=
  ⟨triangularWedgeForm A Y τ i, fun _ hx ↦
    mextDeriv_solvablePfaffianForm_eq_sum_wedge_aux hU h hdim hτ_diff hτ_nz i hx⟩

/-- **Regularity of Triangular Wedge Coefficients.** When `A`, `Y`, and `τ` are `C^(r + 1)` on an
open set `U` (for `r : ℕ∞`, e.g., `r = 0` continuous, `r = 1` `C^1`, or `r = ∞` smooth), the
triangular exterior derivative coefficients `θ : Fin m → RoughForm I M ℝ 1` are `C^r` on `U`. -/
theorem exists_contMDiffOn_mextDeriv_solvablePfaffianForm_eq_sum_wedge
    {r : ℕ∞} {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {U : Set M} (hU : IsOpen U)
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E)
    (hA : CMDiff[U] ((r : WithTop ℕ∞) + 1) (T% A))
    (hY : ∀ j, CMDiff[U] ((r : WithTop ℕ∞) + 1) (T% (Y j)))
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) ((r : WithTop ℕ∞) + 1)
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) U)
    (hτ_nz : ∀ x ∈ U, τ x ≠ 0) (i : Fin m) :
    ∃ θ : Fin m → RoughForm I M ℝ 1,
      (∀ j, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (θ j y)) U) ∧
      ∀ x ∈ U, mextDeriv (solvablePfaffianForm A Y τ i) x =
        ∑ j : Fin m, if i < j then (θ j).wedge (solvablePfaffianForm A Y τ j) x else 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hτ_diff : MDifferentiableOn I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) U :=
    hτ.mdifferentiableOn (by simp)
  refine ⟨triangularWedgeForm A Y τ i, fun j x hx ↦ ?_, fun _ hx ↦
    mextDeriv_solvablePfaffianForm_eq_sum_wedge_aux hU h hdim hτ_diff hτ_nz i hx⟩
  have hφ_r1 := contMDiffOn_solvablePfaffianForm hU hA hY hτ
    (fun y hy ↦ solvableVolumeFactor_ne_zero h hdim hτ_nz hy) i
  have hmext_within := contMDiffOn_mextDerivWithin (solvablePfaffianForm A Y τ i) hφ_r1
    hU.uniqueMDiffOn (by rw [hU.interior_eq]; exact subset_closure)
  have hmext_at : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y
        (mextDeriv (solvablePfaffianForm A Y τ i) y)) x :=
    ((hmext_within x hx).contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hx] with y hy; rw [mextDerivWithin_of_isOpen hU hy])
  have hle : (r : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) + 1 := le_self_add
  have hAx := ((hA x hx).contMDiffAt (hU.mem_nhds hx)).of_le hle
  have hYx : ∀ l, ContMDiffAt I I.tangent r (T% (Y l)) x :=
    fun l ↦ ((hY l x hx).contMDiffAt (hU.mem_nhds hx)).of_le hle
  have hτx := ((hτ x hx).contMDiffAt (hU.mem_nhds hx)).of_le hle
  have hlam := solvableVolumeFactor_ne_zero h hdim hτ_nz hx
  have hβ : ∀ a : Fin (1 + m), ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (dualCoframe A Y τ a y)) x := by
    intro a; cases a using Fin.addCases with
    | left a₀ =>
      fin_cases a₀
      have hsc : ContMDiffAt I 𝓘(ℝ, ℝ) r
          (fun y ↦ (-1 : ℝ) ^ m * (solvableVolumeFactor A Y τ y)⁻¹) x :=
        (contMDiffAt_const (c := (-1 : ℝ) ^ m)).mul
          ((contMDiffAt_solvableVolumeFactor hAx hYx hτx).inv₀ hlam)
      exact hsc.smul_section (RoughForm.contMDiffAt_interiorIter hYx
        (contMDiffAt_castDeg' (add_comm 1 m).symm hτx))
    | right ai =>
      simp only [dualCoframe, Fin.addCases_right]
      exact (contMDiffAt_const (c := (-1 : ℝ) ^ (m - 1 - ai.val))).smul_section
        (contMDiffAt_solvablePfaffianForm hAx hYx hτx hlam ai)
  have hB : ∀ a : Fin (1 + m), ContMDiffAt I I.tangent r
      (fun y ↦ (Fin.append (fun _ : Fin 1 ↦ A) Y a y : TangentBundle I M)) x := by
    intro a; cases a using Fin.addCases with
    | left a₀ => fin_cases a₀; exact hAx
    | right ai => simp only [Fin.append_right]; exact hYx ai
  refine ContMDiffWithinAt.sum_section fun a _ ↦ ?_
  by_cases ha : a < Fin.natAdd 1 j
  · simp only [ha, ↓reduceIte]
    have hv : ∀ k : Fin 2, ContMDiffAt I I.tangent r
        (fun y ↦ (![Fin.append (fun _ : Fin 1 ↦ A) Y a, Y j] k y : TangentBundle I M)) x :=
      Fin.cases (hB a) (fun k ↦ by fin_cases k; exact hYx j)
    have hev := hmext_at.continuousAlternatingMap_bundle_apply (b := id) hv
    have hfun : ∀ y : M, (fun k : Fin 2 ↦ (![Fin.append (fun _ : Fin 1 ↦ A) Y a, Y j] k y)) =
        ![Fin.append (fun _ : Fin 1 ↦ A) Y a y, Y j y] := fun y ↦ by
      ext k; fin_cases k <;> rfl
    have hev2 : ContMDiffAt I 𝓘(ℝ, ℝ) r
        (fun y ↦ mextDeriv (solvablePfaffianForm A Y τ i) y
          ![Fin.append (fun _ : Fin 1 ↦ A) Y a y, Y j y]) x := by
      have hts := (Bundle.contMDiffAt_totalSpace_iff (IM := I) (IB := I) (n := r)).mp hev |>.2
      simpa only [Bundle.Trivial.eq_trivialization, Trivial.trivialization_apply, hfun] using hts
    exact ((contMDiffAt_const (c := (-1 : ℝ) ^ (m - 1 - j.val))).mul hev2).smul_section
      (hβ a) |>.contMDiffWithinAt
  · simp only [ha, ↓reduceIte]
    exact (contMDiff_zeroSection ℝ
      (fun y ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) x).contMDiffWithinAt

end TriangularStructure

section LocalExactnessAndCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Local Exactness of the Top Pfaffian Form (`C^r` version).** Near any point `x₀ ∈ U`, for
a `C^r` full solvable structure (`1 ≤ r`) on an open set `U` and a nowhere-vanishing `C^r` form
`τ`, there exist an open neighborhood `V ⊆ U` of `x₀` and a `C^r` function `I_top : M → ℝ` with
`d I_top = ω_k` on `V`. -/
theorem exists_contMDiff_primitive_solvablePfaffianForm_last
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} (hr : 1 ≤ r) {k : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin (k + 1) → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (k + 2)}
    {U : Set M} (hU : IsOpen U) (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + (k + 1) = Module.finrank ℝ E)
    (hA : CMDiff[U] r (T% A)) (hY : ∀ j, CMDiff[U] r (T% (Y j)))
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 2)]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 2)]→L[ℝ] ℝ) y (τ y)) U)
    (hτ_nz : ∀ x ∈ U, τ x ≠ 0) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ I_top : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) r I_top ∧
        ∀ y ∈ V, mextDeriv (RoughForm.ofFunction I I_top) y =
          solvablePfaffianForm A Y τ (Fin.last k) y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let φ : RoughForm I M ℝ 1 := solvablePfaffianForm A Y τ (Fin.last k)
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
    (hU.mem_nhds hx₀)
  let φ' : RoughForm I M ℝ 1 := fun y ↦ χ y • φ y
  have hφ_on := contMDiffOn_solvablePfaffianForm hU hA hY hτ
    (fun y hy ↦ solvableVolumeFactor_ne_zero h hdim hτ_nz hy) (Fin.last k)
  have hφ' : IsSmoothForm I r φ' := by
    rw [isSmoothForm_def]; intro y; by_cases hy : y ∈ U
    · exact (χ.contMDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).smul_section
        ((hφ_on y hy).contMDiffAt (hU.mem_nhds hy))
    · have hy_supp : y ∈ (tsupport χ)ᶜ := fun hmem ↦ hy (hχU hmem)
      have hzero_on : ∀ z ∈ (tsupport χ)ᶜ,
          TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
            (E := fun w ↦ TangentSpace I w [⋀^Fin 1]→L[ℝ] ℝ) z (φ' z) =
          TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
            (E := fun w ↦ TangentSpace I w [⋀^Fin 1]→L[ℝ] ℝ) z 0 := fun z hz ↦ by
        have hχz : χ z = 0 := Function.notMem_support.mp (fun hs ↦ hz (subset_tsupport χ hs))
        change (⟨z, χ z • φ z⟩ : TotalSpace (E [⋀^Fin 1]→L[ℝ] ℝ)
          (fun w ↦ TangentSpace I w [⋀^Fin 1]→L[ℝ] ℝ)) = ⟨z, 0⟩
        rw [hχz, zero_smul]
      exact ((contMDiff_zeroSection ℝ (fun z ↦ TangentSpace I z [⋀^Fin 1]→L[ℝ] ℝ) y).of_le
        (WithTop.coe_le_coe.mpr le_top)).congr_of_eventuallyEq
          (eventually_of_mem ((isClosed_tsupport (f := χ)).isOpen_compl.mem_nhds hy_supp) hzero_on)
  have hτ_diff : MDifferentiableOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 2)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 2)]→L[ℝ] ℝ) y (τ y)) U :=
    hτ.mdifferentiableOn (by exact_mod_cast (zero_lt_one.trans_le hr).ne')
  have hclosed : ∀ᶠ y in 𝓝 x₀, mextDeriv φ' y = 0 := by
    obtain ⟨W₀, hW₀_sub, hW₀_open, hx₀W₀⟩ := eventually_nhds_iff.mp χ.eventuallyEq_one
    filter_upwards [hU.mem_nhds hx₀, hW₀_open.mem_nhds hx₀W₀] with y hy hyW₀
    have hevy : ∀ᶠ z in 𝓝 y, φ' z = φ z := by
      filter_upwards [hW₀_open.mem_nhds hyW₀] with z hz; simp [φ', hW₀_sub z hz]
    rw [mextDeriv_congr_of_eventuallyEq hevy]
    exact mextDeriv_solvablePfaffianForm_last hU h hdim hτ_diff hτ_nz hy
  obtain ⟨W, hW, ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_nhds hr hφ' hclosed
  let I_top : M → ℝ := fun y ↦ ψ y 0
  have hψ_eq : ψ = RoughForm.ofFunction I I_top := RoughForm.eq_ofFunction ψ
  refine ⟨U ∩ (interior W ∩ interior {y | χ y = 1}),
    hU.inter (isOpen_interior.inter isOpen_interior),
    ⟨hx₀, mem_interior_iff_mem_nhds.mpr hW, mem_interior_iff_mem_nhds.mpr χ.eventuallyEq_one⟩,
    inter_subset_left, I_top, isSmoothForm_ofFunction_iff.mp (hψ_eq ▸ hψ), fun y hy ↦ ?_⟩
  have hχy : χ y = 1 := interior_subset hy.2.2
  rw [← hψ_eq]
  exact (hdψ y (interior_subset hy.2.1)).trans (by simp [φ', hχy]; rfl)

/-- **Local Exactness of the Top Pfaffian Form.** Near any point `x₀ ∈ U` (with `m = k + 1`),
there exist an open neighborhood `V ⊆ U` of `x₀` and a smooth function `I_top : M → ℝ` such that
`mextDeriv (RoughForm.ofFunction I I_top) y = solvablePfaffianForm A Y τ (Fin.last k) y` on `V`. -/
theorem exists_primitive_solvablePfaffianForm_last
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    {k : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin (k + 1) → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (k + 2)}
    {U : Set M} (hU : IsOpen U) (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + (k + 1) = Module.finrank ℝ E)
    (hA : CMDiff[U] ∞ (T% A)) (hY : ∀ j, CMDiff[U] ∞ (T% (Y j)))
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 2)]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 2)]→L[ℝ] ℝ) y (τ y)) U)
    (hτ_nz : ∀ x ∈ U, τ x ≠ 0) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ I_top : M → ℝ, CMDiff ∞ I_top ∧
        ∀ y ∈ V, mextDeriv (RoughForm.ofFunction I I_top) y =
          solvablePfaffianForm A Y τ (Fin.last k) y :=
  exists_contMDiff_primitive_solvablePfaffianForm_last le_top hU h hdim hA hY hτ hτ_nz hx₀

/-- **Global Exactness of the Top Pfaffian Form on Star-Convex Open Domains.** On an open
star-convex subset `U ⊆ E` of a finite-dimensional real vector space `E`, the top associated
Pfaffian `1`-form `solvablePfaffianForm A Y τ (Fin.last k)` admits a global `C^r` primitive
`I_top : E → ℝ` on `U` vanishing at the star center `x₀`. -/
theorem exists_primitive_solvablePfaffianForm_last_of_starConvex
    [FiniteDimensional ℝ E] {r : ℕ∞} (hr : 1 ≤ r)
    {k : ℕ} {A : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    {Y : Fin (k + 1) → Π x : E, TangentSpace 𝓘(ℝ, E) x}
    {τ : RoughForm 𝓘(ℝ, E) E ℝ (k + 2)} {U : Set E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ U) (hU : IsOpen U)
    (h : IsSolvableStructureOn 𝓘(ℝ, E) (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + (k + 1) = Module.finrank ℝ E)
    (hA : CMDiff[U] r (T% A)) (hY : ∀ j, CMDiff[U] r (T% (Y j)))
    (hτ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin (k + 2)]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 2)]→L[ℝ] ℝ) y (τ y)) U)
    (hτ_nz : ∀ x ∈ U, τ x ≠ 0) :
    ∃ I_top : E → ℝ, ContDiffOn ℝ r I_top U ∧ I_top x₀ = 0 ∧
      ∀ y ∈ U, mextDeriv (RoughForm.ofFunction 𝓘(ℝ, E) I_top) y =
        solvablePfaffianForm A Y τ (Fin.last k) y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let φ : E → E [⋀^Fin 1]→L[ℝ] ℝ := solvablePfaffianForm A Y τ (Fin.last k)
  have hφ_mdiff := contMDiffOn_solvablePfaffianForm hU hA hY hτ
    (fun y hy ↦ solvableVolumeFactor_ne_zero h hdim hτ_nz hy) (Fin.last k)
  have hφ : ContDiffOn ℝ r φ U :=
    fun y hy ↦ RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (hφ_mdiff y hy)
  have hτ_diff : MDifferentiableOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin (k + 2)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 2)]→L[ℝ] ℝ) y (τ y)) U :=
    hτ.mdifferentiableOn (by exact_mod_cast (zero_lt_one.trans_le hr).ne')
  have hclosed : ∀ y ∈ U, extDeriv φ y = 0 := fun y hy ↦ by
    rw [← mextDeriv_eq_extDeriv]
    exact mextDeriv_solvablePfaffianForm_last hU h hdim hτ_diff hτ_nz hy
  obtain ⟨α, hα, hα0, hdα⟩ := hstar.exists_contDiffOn_forall_extDeriv_eq hU hr hφ hclosed
  let I_top : E → ℝ := fun y ↦ α y 0
  have hα_eq : α = RoughForm.ofFunction 𝓘(ℝ, E) I_top := RoughForm.eq_ofFunction α
  have hI_diff : ContDiffOn ℝ r I_top U := fun y hy ↦
    (ContinuousAlternatingMap.apply ℝ E ℝ (0 : Fin 0 → E)).contDiff.contDiffWithinAt.comp y
      (hα y hy) (mapsTo_univ _ _)
  refine ⟨I_top, hI_diff, congrArg (fun β : E [⋀^Fin 0]→L[ℝ] ℝ ↦ β 0) hα0, fun y hy ↦ ?_⟩
  have hmext : mextDeriv (RoughForm.ofFunction 𝓘(ℝ, E) I_top) y =
      extDeriv (E := E) (RoughForm.ofFunction 𝓘(ℝ, E) I_top) y :=
    mextDeriv_eq_extDeriv (RoughForm.ofFunction 𝓘(ℝ, E) I_top) y
  rw [hmext, ← hα_eq]
  exact hdα y hy

/-- **Global Exactness of the Top Pfaffian Form on Convex Open Domains.** On a nonempty convex
open subset `U ⊆ E` of a finite-dimensional real vector space `E`, the top associated Pfaffian
`1`-form `solvablePfaffianForm A Y τ (Fin.last k)` admits a global `C^r` primitive `I_top : E → ℝ`
on `U`. -/
theorem exists_primitive_solvablePfaffianForm_last_of_convex
    [FiniteDimensional ℝ E] {r : ℕ∞} (hr : 1 ≤ r)
    {k : ℕ} {A : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    {Y : Fin (k + 1) → Π x : E, TangentSpace 𝓘(ℝ, E) x}
    {τ : RoughForm 𝓘(ℝ, E) E ℝ (k + 2)} {U : Set E}
    (hconv : Convex ℝ U) (hU : IsOpen U) (hne : U.Nonempty)
    (h : IsSolvableStructureOn 𝓘(ℝ, E) (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + (k + 1) = Module.finrank ℝ E)
    (hA : CMDiff[U] r (T% A)) (hY : ∀ j, CMDiff[U] r (T% (Y j)))
    (hτ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin (k + 2)]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 2)]→L[ℝ] ℝ) y (τ y)) U)
    (hτ_nz : ∀ x ∈ U, τ x ≠ 0) :
    ∃ I_top : E → ℝ, ContDiffOn ℝ r I_top U ∧
      ∀ y ∈ U, mextDeriv (RoughForm.ofFunction 𝓘(ℝ, E) I_top) y =
        solvablePfaffianForm A Y τ (Fin.last k) y := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨I_top, hI, -, hd⟩ := exists_primitive_solvablePfaffianForm_last_of_starConvex hr
    (hconv.starConvex hx₀) hU h hdim hA hY hτ hτ_nz
  exact ⟨I_top, hI, hd⟩

/-- **Closedness of Pullbacks Annihilating Higher Pfaffian Forms.** If `ι : N → M` is a `C^2` map
into `U` such that `ι^* ω_j = 0` for all `j > i`, then `ι^* ω_i` is closed on `N`. -/
theorem isClosed_mpullback_solvablePfaffianForm
    [FiniteDimensional ℝ E] [IsManifold I 2 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 2 N]
    {m : ℕ} {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {U : Set M} (hU : IsOpen U)
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E)
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) U)
    (hτ_nz : ∀ x ∈ U, τ x ≠ 0) {ι : N → M} (hι : ContMDiff I' I 2 ι) (hιU : ∀ z : N, ι z ∈ U)
    (i : Fin m)
    (hkill : ∀ j : Fin m, i < j → ∀ z : N,
      mpullback I' I ι (solvablePfaffianForm A Y τ j) z = 0) :
    ∀ z : N, mextDeriv (mpullback I' I ι (solvablePfaffianForm A Y τ i)) z = 0 := by
  have hsol := isSolvableStructureOn_iff.mp h
  have hτ_diff : MDifferentiableOn I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) U :=
    hτ.mdifferentiableOn one_ne_zero
  obtain ⟨θ, hθ⟩ := exists_mextDeriv_solvablePfaffianForm_eq_sum_wedge hU h hdim hτ_diff hτ_nz i
  intro z
  have hφ_c1 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (solvablePfaffianForm A Y τ i y)) (ι z) :=
    contMDiffAt_solvablePfaffianForm
      ((hsol.1 0 (ι z) (hιU z)).contMDiffAt (hU.mem_nhds (hιU z)))
      (fun j ↦ (isDistributionSymmetryOn_iff.mp (hsol.2.2.2 j)).1 (ι z) (hιU z) |>.contMDiffAt
        (hU.mem_nhds (hιU z)))
      ((hτ (ι z) (hιU z)).contMDiffAt (hU.mem_nhds (hιU z)))
      (solvableVolumeFactor_ne_zero h hdim hτ_nz (hιU z)) i
  rw [← mpullback_mextDeriv_at (hι z) hφ_c1]; ext v
  rw [TauCeti.mpullback_apply, hθ (ι z) (hιU z)]; simp only [ContinuousAlternatingMap.sum_apply]
  change (∑ j : Fin m, _) = 0; refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hij
  · rw [← TauCeti.mpullback_apply, mpullback_wedge]
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, RoughForm.wedge_apply_one_one, hkill j hij z]; simp
  · rfl

/-- **Local Exactness of Pullbacks Annihilating Higher Pfaffian Forms.** Under the hypotheses of
`isClosed_mpullback_solvablePfaffianForm` with `C^r` regularity (`1 ≤ r`) and `C^(r + 1)`
immersion `ι : N → M`, `ι^* ω_i` admits a `C^r` local primitive near every point of `N`. -/
theorem exists_primitive_mpullback_solvablePfaffianForm
    [FiniteDimensional ℝ E] [IsManifold I 2 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold I' ∞ N]
    {r : ℕ∞} (hr : 1 ≤ r) {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (m + 1)}
    {U : Set M} (hU : IsOpen U) (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E)
    (hA : CMDiff[U] r (T% A)) (hY : ∀ j, CMDiff[U] r (T% (Y j)))
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) U)
    (hτ_nz : ∀ x ∈ U, τ x ≠ 0)
    {ι : N → M} (hι : ContMDiff I' I ((r : WithTop ℕ∞) + 1) ι) (hιU : ∀ z : N, ι z ∈ U)
    (i : Fin m)
    (hkill : ∀ j : Fin m, i < j → ∀ z : N,
      mpullback I' I ι (solvablePfaffianForm A Y τ j) z = 0)
    (z₀ : N) :
    ∃ W : Set N, IsOpen W ∧ z₀ ∈ W ∧
      ∃ g : N → ℝ, ContMDiff I' 𝓘(ℝ, ℝ) r g ∧
        ∀ z ∈ W, mextDeriv (RoughForm.ofFunction I' g) z =
          mpullback I' I ι (solvablePfaffianForm A Y τ i) z := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : IsManifold I' 2 N := IsManifold.of_le (n := ∞) (by simp)
  have hφ_r := contMDiffOn_solvablePfaffianForm hU hA hY hτ
    (fun y hy ↦ solvableVolumeFactor_ne_zero h hdim hτ_nz hy) i
  have hpull_r : IsSmoothForm I' r (mpullback I' I ι (solvablePfaffianForm A Y τ i)) := by
    rw [isSmoothForm_def]; intro z
    exact ((hφ_r (ι z) (hιU z)).contMDiffAt (hU.mem_nhds (hιU z))).mpullback_form (hι z) le_rfl
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast hr
  have hclosed := isClosed_mpullback_solvablePfaffianForm hU h hdim (hτ.of_le hr1) hτ_nz
    (hι.of_le (add_le_add hr1 (le_refl (1 : WithTop ℕ∞)))) hιU i hkill
  obtain ⟨W, hW, ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_nhds hr hpull_r (Eventually.of_forall hclosed)
  let g : N → ℝ := fun z ↦ ψ z 0
  have hψ_eq : ψ = RoughForm.ofFunction I' g := RoughForm.eq_ofFunction ψ
  exact ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.mpr hW, g,
    isSmoothForm_ofFunction_iff.mp (hψ_eq ▸ hψ), fun z hz ↦ hψ_eq ▸ hdψ z (interior_subset hz)⟩

/-- **Constancy Along Curves Tangent to `span {A}`.** If a curve `γ : ℝ → M` is tangent to
`span {A}` on a preconnected set `s : Set ℝ` and `solvablePfaffianForm A Y τ i` equals `d I_fun`
along `γ(s)`, then `I_fun ∘ γ` is constant on `s`. -/
theorem const_of_tangent_span_solvablePfaffianForm {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {i : Fin m} {γ : ℝ → M}
    {w : Π t : ℝ, TangentSpace I (γ t)} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasMFDerivWithinAt 𝓘(ℝ) I γ s t ((1 : ℝ →L[ℝ] ℝ).smulRight (w t)))
    (hw : ∀ t ∈ s, w t ∈ Submodule.span ℝ {A (γ t)})
    {I_fun : M → ℝ} (hI_diff : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) I_fun (γ t))
    (hI_eq : ∀ t ∈ s, mextDeriv (RoughForm.ofFunction I I_fun) (γ t) =
      solvablePfaffianForm A Y τ i (γ t)) :
    ∀ t₁ ∈ s, ∀ t₂ ∈ s, I_fun (γ t₁) = I_fun (γ t₂) := by
  have hderiv : ∀ t ∈ s, HasDerivWithinAt (I_fun ∘ γ) 0 s t := by
    intro t ht
    have hc := TauCeti.Manifold.hasDerivWithinAt_comp_curve (hI_diff t ht) (hγ t ht)
    obtain ⟨c, hwc⟩ := Submodule.mem_span_singleton.mp (hw t ht)
    have hval : mvfderiv I I_fun (γ t) (w t) = 0 := by
      have hm := congrArg (fun α : TangentSpace I (γ t) [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![w t])
        (hI_eq t ht)
      simp only [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        Matrix.cons_val_fin_one] at hm
      rw [hm, ← hwc, ← RoughForm.eval_apply, map_smul, RoughForm.eval_apply,
        solvablePfaffianForm_apply_self, smul_zero]
    rwa [hval] at hc
  intro t₁ ht₁ t₂ ht₂
  have hbound : ∀ t ∈ s, ‖(0 : ℝ)‖ ≤ (0 : ℝ) := fun _ _ ↦ by simp
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Real.convex_iff_isPreconnected.mpr hs) ht₂ ht₁
  simpa [sub_eq_zero, eq_comm] using hle

/-- **Constancy Along Integral Curves of `A`.** If `γ : ℝ → M` is an integral curve of `A` on a
preconnected set `s : Set ℝ` and `solvablePfaffianForm A Y τ i` equals `d I_fun` along `γ(s)`,
then `I_fun ∘ γ` is constant on `s`. -/
theorem const_of_isMIntegralCurveOn_exact_pfaffian {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {i : Fin m} {γ : ℝ → M} {s : Set ℝ}
    (hs : IsPreconnected s) (hγ : IsMIntegralCurveOn γ A s)
    {I_fun : M → ℝ} (hI_diff : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) I_fun (γ t))
    (hI_eq : ∀ t ∈ s, mextDeriv (RoughForm.ofFunction I I_fun) (γ t) =
      solvablePfaffianForm A Y τ i (γ t)) :
    ∀ t₁ ∈ s, ∀ t₂ ∈ s, I_fun (γ t₁) = I_fun (γ t₂) :=
  const_of_tangent_span_solvablePfaffianForm hs hγ
    (fun _ _ ↦ Submodule.subset_span (Set.mem_singleton _)) hI_diff hI_eq

end LocalExactnessAndCurves

section Examples

/-- Coordinate `1`-form `dx` on `ℝ²`. -/
def affinePlaneDx : RoughForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 := fun _ ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1) (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Coordinate `1`-form `dy` on `ℝ²`. -/
def affinePlaneDy : RoughForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 := fun _ ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Standard area `2`-form `dx ∧ dy` on `ℝ²`. -/
def affinePlaneAreaForm : RoughForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 2 :=
  affinePlaneDx.wedge affinePlaneDy

private theorem affinePlaneDx_apply (p : ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    affinePlaneDx p ![w] = w.1 :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.fst ℝ ℝ ℝ) ![w]

private theorem affinePlaneDy_apply (p : ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    affinePlaneDy p ![w] = w.2 :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.snd ℝ ℝ ℝ) ![w]

@[simp]
theorem affinePlaneAreaForm_apply (p : ℝ × ℝ) (v : Fin 2 → TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    affinePlaneAreaForm p v = (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 := by
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  conv_lhs => rw [hv, affinePlaneAreaForm, RoughForm.wedge_apply_one_one,
    affinePlaneDx_apply, affinePlaneDx_apply, affinePlaneDy_apply, affinePlaneDy_apply]
  ring

/-- Benchmark verification on `Basic.lean`'s `(affinePlaneA, affinePlaneY)`:
non-vanishing volume factor, coframe duality, kernel spanning `affinePlaneA 0`, and closedness
of the associated Pfaffian `1`-form. -/
theorem affinePlane_coframe_witness (p : ℝ × ℝ) :
    solvableVolumeFactor (affinePlaneA 0) affinePlaneY affinePlaneAreaForm p ≠ 0 ∧
      solvablePfaffianForm (affinePlaneA 0) affinePlaneY affinePlaneAreaForm 0 p
        ![affinePlaneA 0 p] = 0 ∧
      solvablePfaffianForm (affinePlaneA 0) affinePlaneY affinePlaneAreaForm 0 p
        ![affinePlaneY 0 p] = 1 ∧
      (⨅ i : Fin 1, (solvablePfaffianForm (affinePlaneA 0) affinePlaneY
        affinePlaneAreaForm i).ker p) = Submodule.span ℝ {affinePlaneA 0 p} ∧
      mextDeriv (solvablePfaffianForm (affinePlaneA 0) affinePlaneY
        affinePlaneAreaForm 0) p = 0 := by
  have hsol : IsSolvableStructureOn 𝓘(ℝ, ℝ × ℝ) (fun _ : Fin 1 ↦ affinePlaneA 0)
      affinePlaneY univ := by
    have heq : (fun _ : Fin 1 ↦ affinePlaneA 0) = affinePlaneA := by ext i; fin_cases i; rfl
    rw [heq]; exact solvableStructure_affinePlane_witness.1
  have hdim : 1 + 1 = Module.finrank ℝ (ℝ × ℝ) := by simp
  have hτ : ∀ q : ℝ × ℝ, q ∈ (univ : Set (ℝ × ℝ)) → affinePlaneAreaForm q ≠ 0 := fun q _ h0 ↦ by
    have hev := congrArg (fun α : TangentSpace 𝓘(ℝ, ℝ × ℝ) q [⋀^Fin 2]→L[ℝ] ℝ ↦
      α ![((1, 0) : ℝ × ℝ), ((0, 1) : ℝ × ℝ)]) h0
    simp at hev
  have hτ_diff : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' ((ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) y (affinePlaneAreaForm y)) univ :=
    have hdx : IsSmoothForm 𝓘(ℝ, ℝ × ℝ) ∞ affinePlaneDx :=
      isSmoothForm_modelSpace_iff.mpr contDiff_const
    have hdy : IsSmoothForm 𝓘(ℝ, ℝ × ℝ) ∞ affinePlaneDy :=
      isSmoothForm_modelSpace_iff.mpr contDiff_const
    (hdx.wedge hdy).contMDiff.mdifferentiable (by simp) |>.mdifferentiableOn
  refine ⟨solvableVolumeFactor_ne_zero hsol hdim hτ (mem_univ p),
    solvablePfaffianForm_apply_self _ _ _ 0 p, ?_,
    iInf_ker_solvablePfaffianForm_eq_span hsol hdim hτ (mem_univ p),
    mextDeriv_solvablePfaffianForm_last isOpen_univ hsol hdim hτ_diff hτ (mem_univ p)⟩
  simpa using solvablePfaffianForm_apply_symm hsol hdim hτ 0 0 (mem_univ p)

/-- Explicit benchmark on `ℝ²` with `A(x, y) = (0, e^x)` and `Y₀(x, y) = (1, 0)`:
the volume factor is `-exp x`, the Pfaffian `1`-form is `dx = d(Prod.fst)`, and `Prod.fst` is
constant along integral curves of `A`. -/
theorem affinePlane_explicit_pfaffian_witness (p : ℝ × ℝ) :
    let A : Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun q ↦ (0, Real.exp q.1)
    let Y : Fin 1 → Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q := ![fun _ ↦ (1, 0)]
    solvableVolumeFactor A Y affinePlaneAreaForm p = -Real.exp p.1 ∧
      (∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p,
        solvablePfaffianForm A Y affinePlaneAreaForm 0 p ![v] = v.1) ∧
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) Prod.fst) p =
        solvablePfaffianForm A Y affinePlaneAreaForm 0 p ∧
      ∀ t₁ t₂ : ℝ,
        Prod.fst (p.1, p.2 + t₁ * Real.exp p.1) = Prod.fst (p.1, p.2 + t₂ * Real.exp p.1) := by
  intro A Y
  have hvol : ∀ q : ℝ × ℝ, solvableVolumeFactor A Y affinePlaneAreaForm q = -Real.exp q.1 := by
    intro q; rw [solvableVolumeFactor_def, affinePlaneAreaForm_apply]
    change (0 : ℝ) * (0 : ℝ) - Real.exp q.1 * (1 : ℝ) = -Real.exp q.1; ring
  have hpf : ∀ q : ℝ × ℝ, ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q,
      solvablePfaffianForm A Y affinePlaneAreaForm 0 q ![v] = v.1 := by
    intro q v
    rw [solvablePfaffianForm_apply, Matrix.cons_val_fin_one, affinePlaneAreaForm_apply, hvol q]
    change (-Real.exp q.1)⁻¹ * ((0 : ℝ) * v.2 - Real.exp q.1 * v.1) = v.1
    have hexp : Real.exp q.1 ≠ 0 := Real.exp_ne_zero q.1; field_simp; ring
  have hexact : ∀ q : ℝ × ℝ,
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) Prod.fst) q =
        solvablePfaffianForm A Y affinePlaneAreaForm 0 q := by
    intro q; ext v; have hv : v = ![v 0] := (FinVec.etaExpand_eq v).symm
    have hfst : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst q (v 0) = (v 0).1 := by
      rw [(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).hasMFDerivAt.mfderiv]; rfl
    rw [hv, hpf q (v 0), mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      Matrix.cons_val_fin_one, mvfderiv_apply_eq_mfderiv_apply, hfst]
  refine ⟨hvol p, hpf p, hexact p, fun t₁ t₂ ↦ ?_⟩
  let γ : ℝ → ℝ × ℝ := fun t ↦ (p.1, p.2 + t * Real.exp p.1)
  have hγ : IsMIntegralCurveOn γ A univ := by
    intro t _
    have hd2 : HasDerivAt (fun x : ℝ ↦ p.2 + x * Real.exp p.1) (0 + 1 * Real.exp p.1) t :=
      (hasDerivAt_const t p.2).add ((hasDerivAt_id t).mul_const (Real.exp p.1))
    rw [zero_add, one_mul] at hd2
    have hd : HasDerivAt γ ((0, Real.exp p.1) : ℝ × ℝ) t := (hasDerivAt_const t p.1).prodMk hd2
    let f : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) (γ t) :=
      (1 : ℝ →L[ℝ] ℝ).smulRight (A (γ t))
    have hf : f = ContinuousLinearMap.toSpanSingleton ℝ ((0, Real.exp p.1) : ℝ × ℝ) := by
      ext; change ((1 : ℝ →L[ℝ] ℝ).smulRight (A (γ t))) 1 =
        (ContinuousLinearMap.toSpanSingleton ℝ ((0, Real.exp p.1) : ℝ × ℝ)) 1
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply]; rfl
    change HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) γ univ t f
    rw [hasMFDerivWithinAt_univ, hasMFDerivAt_iff_hasFDerivAt, hf]; exact hd.hasFDerivAt
  exact const_of_isMIntegralCurveOn_exact_pfaffian isPreconnected_univ hγ
    (fun t _ ↦ (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := γ t)).hasMFDerivAt.mdifferentiableAt)
    (fun t _ ↦ hexact (γ t)) t₁ (mem_univ t₁) t₂ (mem_univ t₂)

/-- Coordinate `1`-form `dx` on `ℝ³`. -/
def solvable3DDx : RoughForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 := fun _ ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))

/-- Coordinate `1`-form `dy` on `ℝ³`. -/
def solvable3DDy : RoughForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 := fun _ ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- Coordinate `1`-form `dz` on `ℝ³`. -/
def solvable3DDz : RoughForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 := fun _ ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- Standard volume `3`-form `dx ∧ dy ∧ dz` on `ℝ³`. -/
def solvable3DVolumeForm : RoughForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 3 :=
  RoughForm.wedgeFamily ![solvable3DDx, solvable3DDy, solvable3DDz]

private theorem solvable3DDx_apply (p : ℝ × ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    solvable3DDx p ![w] = w.1 :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) ![w]

private theorem solvable3DDy_apply (p : ℝ × ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    solvable3DDy p ![w] = w.2.1 :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) ![w]

private theorem solvable3DDz_apply (p : ℝ × ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    solvable3DDz p ![w] = w.2.2 :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) ![w]

@[simp]
theorem solvable3DVolumeForm_apply (p : ℝ × ℝ × ℝ)
    (v : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    solvable3DVolumeForm p v =
      (v 0).1 * ((v 1).2.1 * (v 2).2.2 - (v 1).2.2 * (v 2).2.1) -
      (v 1).1 * ((v 0).2.1 * (v 2).2.2 - (v 0).2.2 * (v 2).2.1) +
      (v 2).1 * ((v 0).2.1 * (v 1).2.2 - (v 0).2.2 * (v 1).2.1) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ ![solvable3DDx, solvable3DDy, solvable3DDz] i p ![v j]
  have h00 : M 0 0 = (v 0).1 := solvable3DDx_apply p (v 0)
  have h01 : M 0 1 = (v 1).1 := solvable3DDx_apply p (v 1)
  have h02 : M 0 2 = (v 2).1 := solvable3DDx_apply p (v 2)
  have h10 : M 1 0 = (v 0).2.1 := solvable3DDy_apply p (v 0)
  have h11 : M 1 1 = (v 1).2.1 := solvable3DDy_apply p (v 1)
  have h12 : M 1 2 = (v 2).2.1 := solvable3DDy_apply p (v 2)
  have h20 : M 2 0 = (v 0).2.2 := solvable3DDz_apply p (v 0)
  have h21 : M 2 1 = (v 1).2.2 := solvable3DDz_apply p (v 1)
  have h22 : M 2 2 = (v 2).2.2 := solvable3DDz_apply p (v 2)
  rw [solvable3DVolumeForm, RoughForm.wedgeFamily_apply]
  change M.det = _
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]; ring

/-- Non-closed benchmark on `ℝ³` (`m = 2`) with `A = ∂_x`, `Y₀ = ∂_y`, `Y₁ = x ∂_y + ∂_z`, and
`τ = dx ∧ dy ∧ dz`: `λ = 1`, `ω₀ = x dz - dy` satisfies `dω₀ ≠ 0`, and `ω₁ = dz` satisfies
`dω₁ = 0`. -/
theorem solvable3D_pfaffian_witness (p : ℝ × ℝ × ℝ) :
    let A : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := fun _ ↦ (1, 0, 0)
    let Y : Fin 2 → Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q :=
      ![fun _ ↦ (0, 1, 0), fun q ↦ (0, q.1, 1)]
    solvableVolumeFactor A Y solvable3DVolumeForm p = 1 ∧
      (∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p,
        solvablePfaffianForm A Y solvable3DVolumeForm 0 p ![v] = p.1 * v.2.2 - v.2.1) ∧
      (∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p,
        solvablePfaffianForm A Y solvable3DVolumeForm 1 p ![v] = v.2.2) ∧
      mextDeriv (solvablePfaffianForm A Y solvable3DVolumeForm 0) 0
        ![((1, 0, 0) : ℝ × ℝ × ℝ), ((0, 0, 1) : ℝ × ℝ × ℝ)] ≠ 0 ∧
      mextDeriv (solvablePfaffianForm A Y solvable3DVolumeForm 1) p = 0 := by
  intro A Y
  have hvol : ∀ q : ℝ × ℝ × ℝ, solvableVolumeFactor A Y solvable3DVolumeForm q = 1 := by
    intro q; rw [solvableVolumeFactor_def, solvable3DVolumeForm_apply]
    have h0 : @Fin.cons 2 (fun _ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) (A q) (Y · q) 0 =
        ((1, 0, 0) : ℝ × ℝ × ℝ) := rfl
    have h1 : @Fin.cons 2 (fun _ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) (A q) (Y · q) 1 =
        ((0, 1, 0) : ℝ × ℝ × ℝ) := rfl
    have h2 : @Fin.cons 2 (fun _ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) (A q) (Y · q) 2 =
        ((0, q.1, 1) : ℝ × ℝ × ℝ) := rfl
    rw [h0, h1, h2]; ring
  have hpf0 : ∀ q : ℝ × ℝ × ℝ, ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q,
      solvablePfaffianForm A Y solvable3DVolumeForm 0 q ![v] = q.1 * v.2.2 - v.2.1 := by
    intro q v; rw [solvablePfaffianForm_apply, Matrix.cons_val_fin_one,
      solvable3DVolumeForm_apply, hvol q]
    change (1 : ℝ)⁻¹ * ((1 : ℝ) * (q.1 * v.2.2 - (1 : ℝ) * v.2.1) -
      (0 : ℝ) * ((0 : ℝ) * v.2.2 - (0 : ℝ) * v.2.1) +
      v.1 * ((0 : ℝ) * (1 : ℝ) - (0 : ℝ) * q.1)) = q.1 * v.2.2 - v.2.1
    ring
  have hpf1 : ∀ q : ℝ × ℝ × ℝ, ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q,
      solvablePfaffianForm A Y solvable3DVolumeForm 1 q ![v] = v.2.2 := by
    intro q v; rw [solvablePfaffianForm_apply, Matrix.cons_val_fin_one,
      solvable3DVolumeForm_apply, hvol q]
    change (1 : ℝ)⁻¹ * ((1 : ℝ) * ((1 : ℝ) * v.2.2 - (0 : ℝ) * v.2.1) -
      (0 : ℝ) * ((0 : ℝ) * v.2.2 - (0 : ℝ) * v.2.1) +
      v.1 * ((0 : ℝ) * (0 : ℝ) - (0 : ℝ) * (1 : ℝ))) = v.2.2
    ring
  have hconstDiff : ∀ (V : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q)
      (_ : ∀ q, V q = V 0) (q : ℝ × ℝ × ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent (T% V) q := by
    intro V hV q
    have hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent 1 (T% V) univ := by
      rw [contMDiffOn_vectorSpace_iff_contDiffOn]
      have hVeq : (V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = fun _ ↦ V 0 := funext hV
      rw [hVeq]; exact contDiffOn_const
    exact (hc q (mem_univ q)).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt univ_mem
  have hY_diff : ∀ q : ℝ × ℝ × ℝ, ∀ j : Fin 2,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent (T% (Y j)) q := by
    intro q j; fin_cases j
    · exact hconstDiff (Y 0) (fun _ ↦ rfl) q
    · have hY1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent 1 (T% (Y 1)) univ := by
        rw [contMDiffOn_vectorSpace_iff_contDiffOn]
        exact (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)).contDiffOn
      exact (hY1 q (mem_univ q)).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt univ_mem
  have hτ_diff : ∀ q : ℝ × ℝ × ℝ,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ)
        (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' ((ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℝ) y
          (solvable3DVolumeForm y)) q := by
    have hdx : IsSmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ solvable3DDx :=
      isSmoothForm_modelSpace_iff.mpr contDiff_const
    have hdy : IsSmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ solvable3DDy :=
      isSmoothForm_modelSpace_iff.mpr contDiff_const
    have hdz : IsSmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ solvable3DDz :=
      isSmoothForm_modelSpace_iff.mpr contDiff_const
    exact fun q ↦ (IsSmoothForm.wedgeFamily fun i ↦ by
      fin_cases i <;> [exact hdx; exact hdy; exact hdz]).contMDiff.mdifferentiable (by simp) q
  refine ⟨hvol p, hpf0 p, hpf1 p, ?_, ?_⟩
  · let X₁ : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := fun _ ↦ (1, 0, 0)
    let X₃ : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := fun _ ↦ (0, 0, 1)
    have hω₀ := mdifferentiableAt_solvablePfaffianForm (hconstDiff A (fun _ ↦ rfl) 0)
      (hY_diff 0) (hτ_diff 0) (by rw [hvol 0]; exact one_ne_zero) 0
    change mextDeriv (solvablePfaffianForm A Y solvable3DVolumeForm 0) 0 ![X₁ 0, X₃ 0] ≠ 0
    rw [mextDeriv_apply_one hω₀ (hconstDiff X₁ (fun _ ↦ rfl) 0) (hconstDiff X₃ (fun _ ↦ rfl) 0)]
    have hf3 : (fun y ↦ solvablePfaffianForm A Y solvable3DVolumeForm 0 y ![X₃ y]) = Prod.fst := by
      ext y; rw [hpf0 y (X₃ y)]; simp [X₃]
    have hf1 : (fun y ↦ solvablePfaffianForm A Y solvable3DVolumeForm 0 y ![X₁ y]) =
        fun _ ↦ (0 : ℝ) := by ext y; rw [hpf0 y (X₁ y)]; simp [X₁]
    have hd3 : mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) Prod.fst 0 (X₁ 0) = 1 := by
      have hf := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (0 : ℝ × ℝ × ℝ)))
      rw [mvfderiv_apply_eq_mfderiv_apply, hf.hasMFDerivAt.mfderiv]; rfl
    rw [hf3, hf1, hd3, mvfderiv_const, mlieBracket_const_model_space (1, 0, 0) (0, 0, 1) 0,
      zero_apply,
      (solvablePfaffianForm A Y solvable3DVolumeForm 0 0).map_coord_zero (m := ![0]) 0 rfl]
    norm_num
  · ext v; have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm; rw [hv]
    let W₀ : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := fun _ ↦ v 0
    let W₁ : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := fun _ ↦ v 1
    have hω₁ := mdifferentiableAt_solvablePfaffianForm (hconstDiff A (fun _ ↦ rfl) p)
      (hY_diff p) (hτ_diff p) (by rw [hvol p]; exact one_ne_zero) 1
    change mextDeriv (solvablePfaffianForm A Y solvable3DVolumeForm 1) p ![W₀ p, W₁ p] = 0
    rw [mextDeriv_apply_one hω₁ (hconstDiff W₀ (fun _ ↦ rfl) p) (hconstDiff W₁ (fun _ ↦ rfl) p)]
    have hg0 : (fun y ↦ solvablePfaffianForm A Y solvable3DVolumeForm 1 y ![W₀ y]) =
        fun _ ↦ (v 0).2.2 := by ext y; exact hpf1 y (v 0)
    have hg1 : (fun y ↦ solvablePfaffianForm A Y solvable3DVolumeForm 1 y ![W₁ y]) =
        fun _ ↦ (v 1).2.2 := by ext y; exact hpf1 y (v 1)
    rw [hg0, hg1, mvfderiv_const, mvfderiv_const,
      mlieBracket_const_model_space (𝕜 := ℝ) (F := ℝ × ℝ × ℝ) (v 0) (v 1) p,
      zero_apply, zero_apply,
      (solvablePfaffianForm A Y solvable3DVolumeForm 1 p).map_coord_zero (m := ![0]) 0 rfl]
    norm_num

end Examples

end SolvableStructure
