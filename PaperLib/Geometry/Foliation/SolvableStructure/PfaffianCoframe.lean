/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Foliation.SolvableStructure.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior

import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Solvable Structure Volume Factors, Pfaffian Coframes, and Regularity

Definitions, iterated interior-contraction characterizations, pointwise coframe/kernel properties,
and `C^r` / differentiability regularity for volume factors and Pfaffian `1`-forms associated
with solvable structures of rank-`1` distributions on smooth real manifolds.

Given a rank-`1` vector field `A`, symmetry vector fields `Y₁, ..., Y_m`, and an `(m + 1)`-form `τ`
on `M`, the volume factor is `λ(x) = τ_x(A(x), Y₁(x), ..., Y_m(x))` and the `i`-th associated
Pfaffian `1`-form is
`ω_i(x)(v) = λ(x)⁻¹ * τ_x(A(x), Y₁(x), ..., \hat{Y}_i(x), ..., Y_m(x), v)`.

## Main declarations

* `SolvableStructure.interiorIter`: iterated left interior contraction of a rough form with a
  tuple of vector fields.
* `SolvableStructure.solvableVolumeFactor`, `SolvableStructure.solvableVolumeFactor_def`: volume
  factor `λ` associated with `(A, Y, τ)`.
* `SolvableStructure.solvablePfaffianForm`, `SolvableStructure.solvablePfaffianForm_def`,
  `SolvableStructure.solvablePfaffianForm_apply`: associated Pfaffian `1`-forms `ω_i`.
* `SolvableStructure.solvableVolumeFactor_eq_interiorIter`,
  `SolvableStructure.solvablePfaffianForm_eq_interiorIter`: iterated `RoughForm.interior`
  characterizations of `λ` and `ω_i`.
* `SolvableStructure.solvableVolumeFactor_ne_zero`,
  `SolvableStructure.solvablePfaffianForm_apply_self`,
  `SolvableStructure.solvablePfaffianForm_apply_symm`,
  `SolvableStructure.linearIndependent_solvablePfaffianForm`,
  `SolvableStructure.iInf_ker_solvablePfaffianForm_eq_span`: coframe and kernel properties on `U`.
* `SolvableStructure.mdifferentiableAt_solvableVolumeFactor`,
  `SolvableStructure.contMDiffAt_solvableVolumeFactor`,
  `SolvableStructure.mdifferentiableAt_solvablePfaffianForm`,
  `SolvableStructure.contMDiffAt_solvablePfaffianForm`,
  `SolvableStructure.contMDiffOn_solvablePfaffianForm`,
  `SolvableStructure.mdifferentiableOn_solvablePfaffianForm`: pointwise and local
  differentiability and `C^r` regularity.
-/

@[expose] public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace SolvableStructure

section IteratedInterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Iterated left interior contraction `Z_{n-1} ⌟ ... ⌟ Z_0 ⌟ φ` of a rough form `φ` with a
tuple `Z : Fin n → Π x : M, TangentSpace I x` of vector fields. -/
def interiorIter :
    ∀ {d n : ℕ}, (Fin n → Π x : M, TangentSpace I x) →
      RoughForm I M F (d + n) → RoughForm I M F d
  | _, 0, _, φ => φ
  | d, _ + 1, Z, φ => interiorIter (d := d) (Fin.tail Z) (φ.interior (Z 0))

/-- Iterated interior contraction with an empty tuple of vector fields is the identity. -/
@[simp] theorem interiorIter_zero {d : ℕ} (Z : Fin 0 → Π x : M, TangentSpace I x)
    (φ : RoughForm I M F d) : interiorIter Z φ = φ := rfl

/-- Iterated interior contraction with `n + 1` vector fields inserts `Z 0` first and contracts the
remaining `n` fields `Fin.tail Z`. -/
@[simp] theorem interiorIter_succ {d n : ℕ} (Z : Fin (n + 1) → Π x : M, TangentSpace I x)
    (φ : RoughForm I M F (d + (n + 1))) :
    interiorIter Z φ = interiorIter (Fin.tail Z) (φ.interior (Z 0)) := rfl

/-- Iterated interior contraction with `Fin.cons X W` contracts `X` first and then `W`. -/
theorem interiorIter_cons {d n : ℕ} (X : Π x : M, TangentSpace I x)
    (W : Fin n → Π x : M, TangentSpace I x) (φ : RoughForm I M F (d + (n + 1))) :
    interiorIter (Fin.cons X W) φ = interiorIter W (φ.interior X) := rfl

private theorem vecCons_append_tail {α : Type*} {d n : ℕ}
    (z : Fin (n + 1) → α) (v : Fin d → α) :
    Matrix.vecCons (z 0) (Fin.append (Fin.tail z) v ∘ Fin.cast (Nat.add_comm d n)) =
      Fin.append z v ∘ Fin.cast (Nat.add_comm d (n + 1)) := by
  ext j; cases j using Fin.cases with
  | zero =>
    have h0 : Fin.cast (Nat.add_comm d (n + 1)) 0 = Fin.castAdd d (0 : Fin (n + 1)) := Fin.ext rfl
    rw [Matrix.cons_val_zero, comp_apply, h0, Fin.append_left]
  | succ r =>
    rw [Matrix.cons_val_succ, comp_apply, comp_apply]; by_cases hr : r.val < n
    · have h1 : Fin.cast (Nat.add_comm d n) r = Fin.castAdd d ⟨r.val, hr⟩ := Fin.ext rfl
      have h2 : Fin.cast (Nat.add_comm d (n + 1)) r.succ =
          Fin.castAdd d ⟨r.val + 1, Nat.succ_lt_succ hr⟩ := Fin.ext rfl
      rw [h1, h2, Fin.append_left, Fin.append_left]; rfl
    · have h1 : Fin.cast (Nat.add_comm d n) r = Fin.natAdd n ⟨r.val - n, by omega⟩ :=
        Fin.ext (by simp; omega)
      have h2 : Fin.cast (Nat.add_comm d (n + 1)) r.succ =
          Fin.natAdd (n + 1) ⟨r.val - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [h1, h2, Fin.append_right, Fin.append_right]

/-- Evaluation of `interiorIter Z φ` at `x` on `v` inserts `Z 0 x, ..., Z (n-1) x`
followed by `v 0, ..., v (d-1)`. -/
theorem interiorIter_apply {d n : ℕ} (Z : Fin n → Π x : M, TangentSpace I x)
    (φ : RoughForm I M F (d + n)) (x : M) (v : Fin d → TangentSpace I x) :
    interiorIter Z φ x v =
      φ x (Fin.append (Z · x) v ∘ Fin.cast (Nat.add_comm d n)) := by
  induction n generalizing d with
  | zero =>
    rw [interiorIter_zero]; congr 1; ext i
    have hi : Fin.cast (Nat.add_comm d 0) i = Fin.natAdd 0 i := Fin.ext (by simp)
    rw [comp_apply, hi, Fin.append_right]
  | succ n ih =>
    rw [interiorIter_succ, ih, RoughForm.interior_apply]
    exact congrArg (φ x) (vecCons_append_tail (Z · x) v)

end IteratedInterior

section IteratedInteriorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem mdifferentiableAt_castDeg {a b : ℕ} (h : a = b) {φ : RoughForm I M F a} {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin a]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin a]→L[ℝ] F) y (φ y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin b]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin b]→L[ℝ] F) y ((h ▸ φ) y)) x := by subst h; exact hφ

private theorem contMDiffAt_castDeg {r : WithTop ℕ∞} {a b : ℕ} (h : a = b)
    {φ : RoughForm I M F a} {x : M}
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin a]→L[ℝ] F)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin a]→L[ℝ] F) y (φ y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin b]→L[ℝ] F)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin b]→L[ℝ] F) y ((h ▸ φ) y)) x := by subst h; exact hφ

/-- Iterated interior contraction of a differentiable form with differentiable vector fields is
differentiable. -/
theorem RoughForm.mdifferentiableAt_interiorIter {d n : ℕ}
    {Z : Fin n → Π x : M, TangentSpace I x} {φ : RoughForm I M F (d + n)} {x : M}
    (hZ : ∀ i, MDifferentiableAt I I.tangent (fun y ↦ (Z i y : TangentBundle I M)) x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (d + n)]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (d + n)]→L[ℝ] F) y (φ y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin d]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin d]→L[ℝ] F) y (interiorIter Z φ y)) x := by
  induction n generalizing d with
  | zero => exact hφ
  | succ n ih => exact ih (fun i ↦ hZ i.succ) (RoughForm.mdifferentiableAt_interior (hZ 0) hφ)

/-- Iterated interior contraction of a `C^r` form with `C^r` vector fields is `C^r`. -/
theorem RoughForm.contMDiffAt_interiorIter {r : WithTop ℕ∞} {d n : ℕ}
    {Z : Fin n → Π x : M, TangentSpace I x} {φ : RoughForm I M F (d + n)} {x : M}
    (hZ : ∀ i, ContMDiffAt I I.tangent r (fun y ↦ (Z i y : TangentBundle I M)) x)
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin (d + n)]→L[ℝ] F)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (d + n)]→L[ℝ] F) y (φ y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin d]→L[ℝ] F)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin d]→L[ℝ] F) y (interiorIter Z φ y)) x := by
  induction n generalizing d with
  | zero => exact hφ
  | succ n ih => exact ih (fun i ↦ hZ i.succ) (RoughForm.contMDiffAt_interior (hZ 0) hφ)

end IteratedInteriorRegularity

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The volume factor `λ(x) = τ_x(A(x), Y₀(x), ..., Y_{m-1}(x))` associated with a rank-`1`
field `A`, symmetry fields `Y`, and an `(m + 1)`-form `τ`. -/
def solvableVolumeFactor {m : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (m + 1)) (x : M) : ℝ :=
  τ x (Fin.cons (A x) (Y · x))

/-- Unfolding equation for `solvableVolumeFactor`. -/
theorem solvableVolumeFactor_def {m : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (m + 1)) (x : M) :
    solvableVolumeFactor A Y τ x = τ x (Fin.cons (A x) (Y · x)) := rfl

/-- The `i`-th Pfaffian `1`-form `ω_i` associated with `(A, Y, τ)`, defined at `x` by
`ω_i(x)(v) = λ(x)⁻¹ * τ_x(A(x), Y₀(x), ..., \hat{Y}_i(x), ..., Y_{m-1}(x), v)`. -/
def solvablePfaffianForm {m : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (m + 1)) (i : Fin m) :
    RoughForm I M ℝ 1 :=
  match m with
  | 0 => i.elim0
  | k + 1 => fun x ↦ (solvableVolumeFactor A Y τ x)⁻¹ •
      interiorIter (F := ℝ) (d := 1) (Fin.cons A (Fin.removeNth i Y))
        ((add_comm 1 (k + 1)).symm ▸ τ) x

/-- Unfolding equation for `solvablePfaffianForm`. -/
theorem solvablePfaffianForm_def {k : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin (k + 1) → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (k + 2))
    (i : Fin (k + 1)) :
    solvablePfaffianForm A Y τ i = fun x ↦ (solvableVolumeFactor A Y τ x)⁻¹ •
      interiorIter (F := ℝ) (d := 1) (Fin.cons A (Fin.removeNth i Y))
        ((add_comm 1 (k + 1)).symm ▸ τ) x := rfl

private theorem castDeg_apply {a b : ℕ} (h : a = b) (φ : RoughForm I M ℝ a) (x : M)
    (u : Fin b → TangentSpace I x) : (h ▸ φ) x u = φ x (u ∘ Fin.cast h) := by subst h; rfl

/-- Evaluation of `solvablePfaffianForm A Y τ i` at `x` on `v : Fin 1 → TangentSpace I x`. -/
@[simp] theorem solvablePfaffianForm_apply {k : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin (k + 1) → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (k + 2))
    (i : Fin (k + 1)) (x : M) (v : Fin 1 → TangentSpace I x) :
    solvablePfaffianForm A Y τ i x v =
      (solvableVolumeFactor A Y τ x)⁻¹ *
        τ x (Fin.snoc (Fin.cons (A x) (Fin.removeNth i (Y · x))) (v 0)) := by
  rw [solvablePfaffianForm_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    interiorIter_apply, castDeg_apply]
  congr 2; ext j; simp only [comp_apply, Fin.cast_cast, Fin.cast_refl]
  cases j using Fin.cases with
  | zero =>
    change Fin.append (Fin.cons (A x) (Fin.removeNth i (Y · x))) v
      (Fin.castAdd 1 (0 : Fin (k + 1))) = _; rw [Fin.append_left]; rfl
  | succ r =>
    cases r using Fin.lastCases with
    | last =>
      have hlast : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
      change Fin.append (Fin.cons (A x) (Fin.removeNth i (Y · x))) v
        (Fin.natAdd (k + 1) (0 : Fin 1)) = _; rw [Fin.append_right, hlast, Fin.snoc_last]
    | cast q =>
      have hcs : q.castSucc.succ = q.succ.castSucc := Fin.ext rfl
      change Fin.append (Fin.cons (A x) (Fin.removeNth i (Y · x))) v (Fin.castAdd 1 q.succ) = _
      rw [Fin.append_left, hcs, Fin.snoc_castSucc, Fin.cons_succ, Fin.removeNth_apply]

/-- The volume factor `solvableVolumeFactor` equals the iterated interior contraction
`Y_{m-1} ⌟ ... ⌟ Y_0 ⌟ A ⌟ τ`. -/
theorem solvableVolumeFactor_eq_interiorIter {m : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (m + 1)) (x : M) :
    solvableVolumeFactor A Y τ x =
      interiorIter (F := ℝ) (d := 0) Y ((zero_add m).symm ▸ τ.interior A) x ![] := by
  rw [interiorIter_apply, castDeg_apply, RoughForm.interior_apply,
    solvableVolumeFactor_def]
  congr 1; ext j; cases j using Fin.cases with
  | zero => rfl
  | succ r =>
    simp only [Matrix.cons_val_succ, comp_apply, Fin.cast_cast]
    change _ = Fin.append (Y · x) ![] (Fin.castAdd 0 r); rw [Fin.append_left]; rfl

/-- The `i`-th Pfaffian `1`-form equals `(solvableVolumeFactor A Y τ x)⁻¹` times the iterated
interior contraction `Y_k ⌟ ... ⌟ \hat{Y}_i ⌟ ... ⌟ Y_0 ⌟ A ⌟ τ`. -/
theorem solvablePfaffianForm_eq_interiorIter {k : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin (k + 1) → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (k + 2))
    (i : Fin (k + 1)) (x : M) (v : Fin 1 → TangentSpace I x) :
    solvablePfaffianForm A Y τ i x v =
      (solvableVolumeFactor A Y τ x)⁻¹ *
        interiorIter (F := ℝ) (d := 1) (Fin.removeNth i Y)
          ((add_comm 1 k).symm ▸ τ.interior A) x v := by
  rw [solvablePfaffianForm_apply, interiorIter_apply, castDeg_apply,
    RoughForm.interior_apply]
  congr 2; ext j; cases j using Fin.cases with
  | zero => simp
  | succ r =>
    simp only [Matrix.cons_val_succ, comp_apply, Fin.cast_cast, Fin.cast_refl]
    cases r using Fin.lastCases with
    | last =>
      have hlast : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
      change _ = Fin.append (Fin.removeNth i (Y · x)) v (Fin.natAdd k (0 : Fin 1))
      rw [Fin.append_right, hlast, Fin.snoc_last]
    | cast q =>
      have hcs : q.castSucc.succ = q.succ.castSucc := Fin.ext rfl
      change _ = Fin.append (Fin.removeNth i (Y · x)) v (Fin.castAdd 1 q)
      rw [Fin.append_left, hcs, Fin.snoc_castSucc, Fin.cons_succ, Fin.removeNth_apply]

end Definitions

section Coframe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Every associated Pfaffian `1`-form vanishes on `A`. -/
theorem solvablePfaffianForm_apply_self {m : ℕ} (A : Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (τ : RoughForm I M ℝ (m + 1))
    (i : Fin m) (x : M) : solvablePfaffianForm A Y τ i x ![A x] = 0 := by
  rcases m with _ | k
  · exact i.elim0
  rw [solvablePfaffianForm_apply, Matrix.cons_val_fin_one]
  have heq : (Fin.snoc (Fin.cons (A x) (Fin.removeNth i (Y · x))) (A x) :
        Fin (k + 2) → TangentSpace I x) (0 : Fin (k + 1)).castSucc =
      (Fin.snoc (Fin.cons (A x) (Fin.removeNth i (Y · x))) (A x) :
        Fin (k + 2) → TangentSpace I x) (Fin.last (k + 1)) := by simp
  rw [(τ x).map_eq_zero_of_eq _ heq (Fin.castSucc_ne_last 0), mul_zero]

variable [IsManifold I 1 M] [FiniteDimensional ℝ E]

private noncomputable def fullSolvableBasis {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E) {x : M} (hx : x ∈ U) :
    Module.Basis (Fin (m + 1)) ℝ (TangentSpace I x) := by
  let f : Fin (m + 1) → TangentSpace I x := Fin.cons (A x) (Y · x)
  have hli : LinearIndependent ℝ f := by
    have hcomp : f = Fin.append (fun _ : Fin 1 ↦ A x) (Y · x) ∘ Fin.cast (Nat.add_comm m 1) := by
      ext j; cases j using Fin.cases with
      | zero => simp [f, Fin.append, Fin.addCases]
      | succ r =>
        have hval : (Fin.cast (Nat.add_comm m 1) r.succ).val = (Fin.natAdd 1 r).val := by
          simp [Nat.add_comm]
        dsimp only [f]; rw [Fin.cons_succ, comp_apply, Fin.ext hval, Fin.append_right]
    rw [hcomp]; exact (h.linearIndependent hx).comp _ (Fin.cast_injective _)
  have hrange : Set.range f = Set.range (Fin.append (fun _ : Fin 1 ↦ A x) (Y · x)) := by
    ext v; simp only [Set.mem_range]; constructor
    · rintro ⟨j, rfl⟩; cases j using Fin.cases with
      | zero => exact ⟨0, by simp [f, Fin.append, Fin.addCases]⟩
      | succ r => exact ⟨Fin.natAdd 1 r, by rw [Fin.append_right]; rfl⟩
    · rintro ⟨j, rfl⟩; cases j using Fin.addCases with
      | left a => fin_cases a; exact ⟨0, rfl⟩
      | right b => exact ⟨b.succ, by rw [Fin.append_right]; rfl⟩
  have htop : Submodule.span ℝ (Set.range f) = ⊤ := by rw [hrange, h.span_eq_top hdim hx]
  exact Module.Basis.mk hli (le_of_eq htop.symm)

private theorem coe_fullSolvableBasis {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E) {x : M} (hx : x ∈ U) :
    (fullSolvableBasis h hdim hx : Fin (m + 1) → TangentSpace I x) = Fin.cons (A x) (Y · x) := by
  dsimp only [fullSolvableBasis]; exact Module.Basis.coe_mk _ _

/-- For a full solvable structure on `U` and a nowhere-vanishing `(m + 1)`-form `τ`, the volume
factor is nowhere zero on `U`. -/
theorem solvableVolumeFactor_ne_zero {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (m + 1)} {U : Set M}
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E) (hτ : ∀ x ∈ U, τ x ≠ 0)
    {x : M} (hx : x ∈ U) : solvableVolumeFactor A Y τ x ≠ 0 := by
  rw [solvableVolumeFactor_def, ← coe_fullSolvableBasis h hdim hx]
  exact (τ x).map_basis_ne_zero_iff (fullSolvableBasis h hdim hx) |>.mpr (hτ x hx)

private theorem snoc_cons_removeNth_self_eq_insertNth {k : ℕ} {V : Type*}
    (a : V) (y : Fin (k + 1) → V) (i : Fin (k + 1)) :
    Fin.snoc (@Fin.cons k (fun _ ↦ V) a (Fin.removeNth i y)) (y i) =
      Fin.insertNth (α := fun _ ↦ V) (Fin.last (k + 1)) (y i)
        (@Fin.cons k (fun _ ↦ V) a (Fin.removeNth i y)) := by
  ext j; cases j using Fin.lastCases with
  | last => simp
  | cast r =>
    rw [Fin.snoc_castSucc, ← Fin.succAbove_last (n := k + 1), Fin.insertNth_apply_succAbove]

private theorem insertNth_succ_cons_removeNth {k : ℕ} {V : Type*}
    (a : V) (y : Fin (k + 1) → V) (i : Fin (k + 1)) :
    Fin.insertNth (α := fun _ ↦ V) i.succ (y i)
        (@Fin.cons k (fun _ ↦ V) a (Fin.removeNth i y)) =
      @Fin.cons (k + 1) (fun _ ↦ V) a y := by
  rw [Fin.insertNth_eq_iff]; exact ⟨rfl, (Fin.cons_comp_succ_succAbove a y i).symm⟩

/-- Evaluation of `solvablePfaffianForm A Y τ i` on the symmetry field `Y j`: it equals
`(-1) ^ (m - 1 - i.val)` when `i = j` and `0` when `i ≠ j`. -/
theorem solvablePfaffianForm_apply_symm {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (m + 1)} {U : Set M}
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E) (hτ : ∀ x ∈ U, τ x ≠ 0)
    (i j : Fin m) {x : M} (hx : x ∈ U) :
    solvablePfaffianForm A Y τ i x ![Y j x] =
      if i = j then (-1 : ℝ) ^ (m - 1 - i.val) else 0 := by
  rcases m with _ | k
  · exact i.elim0
  rw [solvablePfaffianForm_apply, Matrix.cons_val_fin_one]
  split_ifs with hij
  · subst hij
    let u : Fin (k + 1) → TangentSpace I x :=
      @Fin.cons k (fun _ ↦ TangentSpace I x) (A x) (Fin.removeNth i (Y · x))
    have h1 : τ x (Fin.snoc u (Y i x)) =
        (-1 : ℝ) ^ (k + 1) * τ x (Matrix.vecCons (Y i x) u) := by
      rw [snoc_cons_removeNth_self_eq_insertNth]
      simpa [smul_eq_mul] using (τ x).toAlternatingMap.map_insertNth (Fin.last (k + 1)) (Y i x) u
    have h2 : τ x (Fin.cons (A x) (Y · x)) =
        (-1 : ℝ) ^ (i.val + 1) * τ x (Matrix.vecCons (Y i x) u) := by
      have hmap : τ x (Fin.insertNth (α := fun _ ↦ TangentSpace I x) i.succ (Y i x) u) =
          (-1 : ℝ) ^ (i.val + 1) * τ x (Matrix.vecCons (Y i x) u) := by
        simpa [smul_eq_mul] using (τ x).toAlternatingMap.map_insertNth i.succ (Y i x) u
      exact (congrArg (τ x) (insertNth_succ_cons_removeNth (A x) (Y · x) i)).symm.trans hmap
    have hpow_sq : (-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ (i.val + 1) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨i.val + 1, by omega⟩
    have h3 : τ x (Matrix.vecCons (Y i x) u) =
        (-1 : ℝ) ^ (i.val + 1) * solvableVolumeFactor A Y τ x := by
      rw [solvableVolumeFactor_def, h2, ← mul_assoc, hpow_sq, one_mul]
    have hpow_sub : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (i.val + 1) =
        (-1 : ℝ) ^ (k + 1 - 1 - i.val) := by
      have hik : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
      have hexp : k + 1 + (i.val + 1) = (k + 1 - 1 - i.val) + 2 * (i.val + 1) := by omega
      rw [← pow_add, hexp, pow_add, pow_mul]; norm_num
    have hlam : solvableVolumeFactor A Y τ x ≠ 0 := solvableVolumeFactor_ne_zero h hdim hτ hx
    change (solvableVolumeFactor A Y τ x)⁻¹ * τ x (Fin.snoc u (Y i x)) = _
    rw [h1, h3]
    calc (solvableVolumeFactor A Y τ x)⁻¹ *
          ((-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ (i.val + 1) * solvableVolumeFactor A Y τ x))
        = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (i.val + 1)) *
            ((solvableVolumeFactor A Y τ x)⁻¹ * solvableVolumeFactor A Y τ x) := by ring
      _ = (-1 : ℝ) ^ (k + 1 - 1 - i.val) * 1 := by rw [hpow_sub, inv_mul_cancel₀ hlam]
      _ = (-1 : ℝ) ^ (k + 1 - 1 - i.val) := mul_one _
  · have hex : ∃ r : Fin k, i.succAbove r = j := by
      rcases lt_trichotomy i j with hij_lt | rfl | hji
      · refine ⟨⟨j.val - 1, Nat.sub_lt_left_of_lt_add
          (Nat.lt_of_le_of_lt (Nat.zero_le _) hij_lt)
          (Nat.lt_of_lt_of_eq j.isLt (add_comm k 1))⟩, ?_⟩
        rw [Fin.succAbove_of_le_castSucc _ _
          (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt hij_lt))]
        ext; simp only [Fin.val_succ]; omega
      · exact (hij rfl).elim
      · have hlt : (⟨j.val, Nat.lt_of_lt_of_le hji (Nat.le_of_lt_succ i.isLt)⟩ :
            Fin k).castSucc < i := Fin.lt_def.mpr hji
        exact ⟨⟨j.val, Nat.lt_of_lt_of_le hji (Nat.le_of_lt_succ i.isLt)⟩,
          by rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl⟩
    obtain ⟨r, hr⟩ := hex
    have heq : (Fin.snoc (Fin.cons (A x) (Fin.removeNth i (Y · x))) (Y j x) :
          Fin (k + 2) → TangentSpace I x) r.succ.castSucc =
        (Fin.snoc (Fin.cons (A x) (Fin.removeNth i (Y · x))) (Y j x) :
          Fin (k + 2) → TangentSpace I x) (Fin.last (k + 1)) := by
      rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_succ, Fin.removeNth_apply, hr]
    rw [(τ x).map_eq_zero_of_eq _ heq (Fin.castSucc_ne_last r.succ), mul_zero]

/-- At every point `x ∈ U`, the associated Pfaffian `1`-forms `solvablePfaffianForm A Y τ i x`
(`i : Fin m`) are linearly independent in `T_x^* M`. -/
theorem linearIndependent_solvablePfaffianForm {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (m + 1)} {U : Set M}
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E) (hτ : ∀ x ∈ U, τ x ≠ 0) {x : M} (hx : x ∈ U) :
    LinearIndependent ℝ (fun i : Fin m ↦ solvablePfaffianForm A Y τ i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have heval := congrArg (fun α : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![Y j x]) hc
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul] at heval
  have hsum : ∑ i : Fin m, c i * solvablePfaffianForm A Y τ i x ![Y j x] =
      c j * (-1 : ℝ) ^ (m - 1 - j.val) := by
    rw [Finset.sum_eq_single j]
    · simp [solvablePfaffianForm_apply_symm h hdim hτ j j hx]
    · intro i _ hij; simp [solvablePfaffianForm_apply_symm h hdim hτ i j hx, hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hsum] at heval
  exact mul_eq_zero.mp heval |>.resolve_right (pow_ne_zero _ (by norm_num))

/-- At every point `x ∈ U`, the intersection of the kernels of the associated Pfaffian `1`-forms
equals `span {A x}`. -/
theorem iInf_ker_solvablePfaffianForm_eq_span {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (m + 1)} {U : Set M}
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E) (hτ : ∀ x ∈ U, τ x ≠ 0)
    {x : M} (hx : x ∈ U) :
    (⨅ i : Fin m, (solvablePfaffianForm A Y τ i).ker x) = Submodule.span ℝ {A x} := by
  refine le_antisymm ?_ (le_iInf fun i ↦ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (RoughForm.mem_ker.mpr (solvablePfaffianForm_apply_self A Y τ i x))))
  intro v hv; rw [Submodule.mem_iInf] at hv
  have hv_top : v ∈ Submodule.span ℝ (Set.range (Fin.append (fun _ : Fin 1 ↦ A x) (Y · x))) :=
    h.span_eq_top hdim hx ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hv_top
  have hsum_eq : ∑ a : Fin (1 + m), c a • Fin.append (fun _ : Fin 1 ↦ A x) (Y · x) a =
      c 0 • A x + ∑ j : Fin m, c (Fin.natAdd 1 j) • Y j x := by
    rw [Fin.sum_univ_add, Fin.sum_univ_one]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Fin.append_right]
  rw [hsum_eq]
  have hcj : ∀ j : Fin m, c (Fin.natAdd 1 j) = 0 := by
    intro j; have hj_mem := hv j
    rw [RoughForm.mem_ker, ← RoughForm.eval_apply, hsum_eq, map_add, map_smul, map_sum,
      RoughForm.eval_apply, solvablePfaffianForm_apply_self, smul_zero, zero_add] at hj_mem
    have hdiag : ∑ k : Fin m, c (Fin.natAdd 1 k) • (solvablePfaffianForm A Y τ j).eval x (Y k x) =
        c (Fin.natAdd 1 j) * (-1 : ℝ) ^ (m - 1 - j.val) := by
      rw [Finset.sum_eq_single j]
      · simp [RoughForm.eval_apply, solvablePfaffianForm_apply_symm h hdim hτ j j hx]
      · intro k _ hkj
        simp [RoughForm.eval_apply, solvablePfaffianForm_apply_symm h hdim hτ j k hx, hkj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    simp only [map_smul, hdiag, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero,
      ne_eq, false_and, or_false] at hj_mem
    exact hj_mem
  simp only [hcj, zero_smul, Finset.sum_const_zero, add_zero]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- Pointwise evaluation characterization of `span {A x}` via the associated Pfaffian `1`-forms:
for `x ∈ U`, `v` lies in `span {A x}` if and only if `ω_i x ![v] = 0` for all `i : Fin m`. -/
theorem forall_solvablePfaffianForm_apply_eq_zero_iff {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (m + 1)} {U : Set M}
    (h : IsSolvableStructureOn I (fun _ : Fin 1 ↦ A) Y U)
    (hdim : 1 + m = Module.finrank ℝ E) (hτ : ∀ x ∈ U, τ x ≠ 0)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    (∀ i : Fin m, solvablePfaffianForm A Y τ i x ![v] = 0) ↔ v ∈ Submodule.span ℝ {A x} := by
  rw [← iInf_ker_solvablePfaffianForm_eq_span h hdim hτ hx, Submodule.mem_iInf]
  simp only [RoughForm.mem_ker]

end Coframe

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- If `A`, `Y`, and `τ` are differentiable at `x`, then `solvableVolumeFactor A Y τ` is
differentiable at `x`. -/
theorem mdifferentiableAt_solvableVolumeFactor {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (m + 1)} {x : M}
    (hA : MDifferentiableAt I I.tangent (T% A) x)
    (hY : ∀ j, MDifferentiableAt I I.tangent (T% (Y j)) x)
    (hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (solvableVolumeFactor A Y τ) x := by
  let Z : Fin (m + 1) → Π y : M, TangentSpace I y := Fin.cons A Y
  have h := hτ.continuousAlternatingMap_bundle_apply (b := id) (v := fun j y ↦ Z j y)
    (Fin.cases hA hY)
  rw [mdifferentiableAt_totalSpace] at h
  refine h.2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  rw [solvableVolumeFactor_def]; congr 1; ext j; cases j using Fin.cases <;> rfl

/-- If `A`, `Y`, and `τ` are `C^r` at `x`, then `solvableVolumeFactor A Y τ` is `C^r` at `x`. -/
theorem contMDiffAt_solvableVolumeFactor {r : WithTop ℕ∞} {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {x : M}
    (hA : ContMDiffAt I I.tangent r (T% A) x)
    (hY : ∀ j, ContMDiffAt I I.tangent r (T% (Y j)) x)
    (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) r (solvableVolumeFactor A Y τ) x := by
  let Z : Fin (m + 1) → Π y : M, TangentSpace I y := Fin.cons A Y
  have h := hτ.continuousAlternatingMap_bundle_apply (b := id) (v := fun j y ↦ Z j y)
    (Fin.cases hA hY)
  refine (Bundle.contMDiffAt_totalSpace_iff.mp h).2.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  rw [solvableVolumeFactor_def]; congr 1; ext j; cases j using Fin.cases <;> rfl

/-- If `A`, `Y`, and `τ` are differentiable at `x` and `solvableVolumeFactor A Y τ x ≠ 0`, then
`solvablePfaffianForm A Y τ i` is differentiable at `x`. -/
theorem mdifferentiableAt_solvablePfaffianForm {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (m + 1)} {x : M}
    (hA : MDifferentiableAt I I.tangent (T% A) x)
    (hY : ∀ j, MDifferentiableAt I I.tangent (T% (Y j)) x)
    (hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) x)
    (hlam : solvableVolumeFactor A Y τ x ≠ 0) (i : Fin m) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (solvablePfaffianForm A Y τ i y)) x := by
  rcases m with _ | k
  · exact i.elim0
  have hinv : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ (solvableVolumeFactor A Y τ y)⁻¹) x :=
    ((contMDiffAt_inv₀ hlam (n := 1)).mdifferentiableAt one_ne_zero).comp x
      (mdifferentiableAt_solvableVolumeFactor hA hY hτ)
  let Z : Fin (k + 1) → Π y : M, TangentSpace I y := Fin.cons A (fun r ↦ Y (i.succAbove r))
  exact hinv.smul_section (RoughForm.mdifferentiableAt_interiorIter
    (Fin.cases hA fun r ↦ hY (i.succAbove r))
    (mdifferentiableAt_castDeg (add_comm 1 (k + 1)).symm hτ))

/-- If `A`, `Y`, and `τ` are `C^r` at `x` and `solvableVolumeFactor A Y τ x ≠ 0`, then
`solvablePfaffianForm A Y τ i` is `C^r` at `x`. -/
theorem contMDiffAt_solvablePfaffianForm {r : WithTop ℕ∞} {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {x : M}
    (hA : ContMDiffAt I I.tangent r (T% A) x)
    (hY : ∀ j, ContMDiffAt I I.tangent r (T% (Y j)) x)
    (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) x)
    (hlam : solvableVolumeFactor A Y τ x ≠ 0) (i : Fin m) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (solvablePfaffianForm A Y τ i y)) x := by
  rcases m with _ | k
  · exact i.elim0
  have hinv : ContMDiffAt I 𝓘(ℝ, ℝ) r (fun y ↦ (solvableVolumeFactor A Y τ y)⁻¹) x :=
    (contMDiffAt_solvableVolumeFactor hA hY hτ).inv₀ hlam
  let Z : Fin (k + 1) → Π y : M, TangentSpace I y := Fin.cons A (fun r ↦ Y (i.succAbove r))
  exact hinv.smul_section (RoughForm.contMDiffAt_interiorIter
    (Fin.cases hA fun r ↦ hY (i.succAbove r))
    (contMDiffAt_castDeg (add_comm 1 (k + 1)).symm hτ))

/-- On an open set `U`, `solvablePfaffianForm A Y τ i` is `C^r` whenever `A`, `Y`, and `τ` are
`C^r` on `U` and `solvableVolumeFactor A Y τ` is nowhere zero on `U`. -/
theorem contMDiffOn_solvablePfaffianForm {r : WithTop ℕ∞} {m : ℕ}
    {A : Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {τ : RoughForm I M ℝ (m + 1)} {U : Set M} (hU : IsOpen U)
    (hA : CMDiff[U] r (T% A)) (hY : ∀ j, CMDiff[U] r (T% (Y j)))
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) U)
    (hlam : ∀ x ∈ U, solvableVolumeFactor A Y τ x ≠ 0) (i : Fin m) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (solvablePfaffianForm A Y τ i y)) U :=
  fun x hx ↦ (contMDiffAt_solvablePfaffianForm ((hA x hx).contMDiffAt (hU.mem_nhds hx))
    (fun j ↦ (hY j x hx).contMDiffAt (hU.mem_nhds hx))
    ((hτ x hx).contMDiffAt (hU.mem_nhds hx)) (hlam x hx) i).contMDiffWithinAt

/-- On an open set `U`, `solvablePfaffianForm A Y τ i` is differentiable whenever `A`, `Y`, and
`τ` are differentiable on `U` and `solvableVolumeFactor A Y τ` is nowhere zero on `U`. -/
theorem mdifferentiableOn_solvablePfaffianForm {m : ℕ} {A : Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {τ : RoughForm I M ℝ (m + 1)} {U : Set M}
    (hU : IsOpen U) (hA : MDiff[U] (T% A)) (hY : ∀ j, MDiff[U] (T% (Y j)))
    (hτ : MDifferentiableOn I (I.prod 𝓘(ℝ, E [⋀^Fin (m + 1)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) y (τ y)) U)
    (hlam : ∀ x ∈ U, solvableVolumeFactor A Y τ x ≠ 0) (i : Fin m) :
    MDifferentiableOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (solvablePfaffianForm A Y τ i y)) U :=
  fun x hx ↦ (mdifferentiableAt_solvablePfaffianForm ((hA x hx).mdifferentiableAt (hU.mem_nhds hx))
    (fun j ↦ (hY j x hx).mdifferentiableAt (hU.mem_nhds hx))
    ((hτ x hx).mdifferentiableAt (hU.mem_nhds hx)) (hlam x hx) i).mdifferentiableWithinAt

end Regularity

end SolvableStructure
