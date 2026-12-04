/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.BrauerAlgebra.Basic
public import PaperLib.Algebra.Algebra.BrauerAlgebra.Monoidal
public import PaperLib.Combinatorics.Enumerative.Brauer.PartialTrace
public import TauCeti.Algebra.Algebra.CyclicQuotient
public import TauCeti.RepresentationTheory.ClassicalGroups.BrauerGenerators.Orthogonal.Action

import PaperLib.Combinatorics.Enumerative.Brauer.TemperleyLieb

/-!
# Markov Trace, One-Strand Partial Trace, Tower Bimodularity, and Orthogonal Character

This module establishes cross-compatibility bridges between functorial base change (`mapRingHom`)
and vertical reflection (`flipLinearEquiv`) on `TauCeti.BrauerAlgebra R δ k` and its monoidal,
planar, and Temperley–Lieb structures; constructs the diagrammatic Markov trace
(`PaperLib.BrauerAlgebra.markovTrace`) and one-strand partial trace
(`PaperLib.BrauerAlgebra.partialTraceLinearMap`); proves traciality, generator and quasi-idempotent
evaluations, monoidal multiplicativity, conditional-expectation bimodularity, trace conservation,
planar stability, and Markov generator moves; and identifies the Markov trace at loop parameter
`δ = (n : R)` with the character of the orthogonal tensor-power action `TauCeti.brauerActionOrth`.

## Main declarations

* `PaperLib.BrauerAlgebra.mapRingHom_castAlgEquiv`, `PaperLib.BrauerAlgebra.mapRingHom_inlAlgHom`,
  `PaperLib.BrauerAlgebra.mapRingHom_inrAlgHom`,
  `PaperLib.BrauerAlgebra.mapRingHom_tensorAlgHom_tmul`,
  `PaperLib.BrauerAlgebra.mapRingHom_strandIncl`,
  `PaperLib.BrauerAlgebra.mem_planarSubalgebra_mapRingHom`,
  `PaperLib.BrauerAlgebra.mem_planarSubalgebra_mapRingHom_iff`,
  `PaperLib.BrauerAlgebra.mapRingHom_temperleyLiebToBrauer`: functorial base-change compatibility
  with monoidal structure, planar subalgebras, and `temperleyLiebToBrauer`.
* `PaperLib.BrauerAlgebra.flipLinearEquiv_castAlgEquiv`,
  `PaperLib.BrauerAlgebra.flipLinearEquiv_inlAlgHom`,
  `PaperLib.BrauerAlgebra.flipLinearEquiv_inrAlgHom`,
  `PaperLib.BrauerAlgebra.flipLinearEquiv_tensorAlgHom_tmul`,
  `PaperLib.BrauerAlgebra.flipLinearEquiv_strandIncl`,
  `PaperLib.BrauerAlgebra.flipLinearEquiv_mem_planarSubalgebra_iff`,
  `PaperLib.BrauerAlgebra.flipLinearEquiv_temperleyLiebToBrauer`: vertical-reflection compatibility
  with monoidal structure, planar subalgebras, and Temperley–Lieb word reversal.
* `PaperLib.BrauerAlgebra.markovTrace`, `PaperLib.BrauerAlgebra.markovTrace_mul_comm`,
  `PaperLib.BrauerAlgebra.markovTrace_flipLinearEquiv`, `PaperLib.BrauerAlgebra.markovTrace_one`,
  `PaperLib.BrauerAlgebra.markovTrace_of_permToBrauer`,
  `PaperLib.BrauerAlgebra.markovTrace_of_capCup`,
  `PaperLib.BrauerAlgebra.markovTrace_of_canonical`,
  `PaperLib.BrauerAlgebra.markovTrace_mapRingHom`,
  `PaperLib.BrauerAlgebra.markovTrace_tensorAlgHom_tmul`: diagrammatic Markov trace, cyclic
  symmetry, reflection invariance, explicit evaluations, functoriality, and monoidal
  multiplicativity.
* `PaperLib.BrauerAlgebra.partialTraceLinearMap`, `PaperLib.BrauerAlgebra.condExpectation`,
  `PaperLib.BrauerAlgebra.partialTraceLinearMap_strandIncl_mul`,
  `PaperLib.BrauerAlgebra.partialTraceLinearMap_mul_strandIncl`,
  `PaperLib.BrauerAlgebra.markovTrace_partialTraceLinearMap`,
  `PaperLib.BrauerAlgebra.iteratedPartialTrace`,
  `PaperLib.BrauerAlgebra.partialTraceLinearMap_mem_planarSubalgebra`,
  `PaperLib.BrauerAlgebra.partialTraceLinearMap_of_capCup_last`,
  `PaperLib.BrauerAlgebra.partialTraceLinearMap_of_permToBrauer_swap_last`: one-strand partial
  trace, unit-normalized conditional expectation, two-sided tower bimodularity, trace conservation,
  iterated partial trace, planar preservation, and Markov generator moves.
* `PaperLib.BrauerDiagram.trace_orthogonalActionMatrix`,
  `PaperLib.BrauerAlgebra.trace_brauerActionOrth`: state-sum matrix trace of a Brauer diagram and
  agreement of `markovTrace R (n : R) k` with the character of `TauCeti.brauerActionOrth R n k`.
-/

public section

open scoped Matrix TensorProduct

namespace PaperLib

namespace BrauerAlgebra

open TauCeti TauCeti.BrauerDiagram TauCeti.BrauerAlgebra PaperLib.BrauerDiagram

/-! ### 1. Cross-compatibility between ring change, flip anti-involution, and monoidal structure -/

section MapRingHomMonoidal

variable {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {δ : R}

/-- `mapRingHom f` commutes with boundary transport `castAlgEquiv`. -/
@[simp, grind =]
theorem mapRingHom_castAlgEquiv {k k' : ℕ} (h : k = k') (x : BrauerAlgebra R δ k) :
    mapRingHom f (castAlgEquiv R δ h x) = castAlgEquiv S (f δ) h (mapRingHom f x) :=
  RingHom.congr_fun
    (ringHom_ext (f := (mapRingHom f).comp (castAlgEquiv R δ h).toAlgHom.toRingHom)
      (g := (castAlgEquiv S (f δ) h).toAlgHom.toRingHom.comp (mapRingHom f))
      (fun r ↦ by simp) (fun D ↦ by simp)) x

/-- `mapRingHom f` intertwines left block inclusions `inlAlgHom`. -/
@[simp, grind =]
theorem mapRingHom_inlAlgHom {k₁ k₂ : ℕ} (x : BrauerAlgebra R δ k₁) :
    mapRingHom f (inlAlgHom R δ k₁ k₂ x) = inlAlgHom S (f δ) k₁ k₂ (mapRingHom f x) :=
  RingHom.congr_fun
    (ringHom_ext (f := (mapRingHom f).comp (inlAlgHom R δ k₁ k₂).toRingHom)
      (g := (inlAlgHom S (f δ) k₁ k₂).toRingHom.comp (mapRingHom f))
      (fun r ↦ by simp) (fun D ↦ by simp)) x

/-- `mapRingHom f` intertwines right block inclusions `inrAlgHom`. -/
@[simp, grind =]
theorem mapRingHom_inrAlgHom {k₁ k₂ : ℕ} (y : BrauerAlgebra R δ k₂) :
    mapRingHom f (inrAlgHom R δ k₁ k₂ y) = inrAlgHom S (f δ) k₁ k₂ (mapRingHom f y) :=
  RingHom.congr_fun
    (ringHom_ext (f := (mapRingHom f).comp (inrAlgHom R δ k₁ k₂).toRingHom)
      (g := (inrAlgHom S (f δ) k₁ k₂).toRingHom.comp (mapRingHom f))
      (fun r ↦ by simp) (fun D ↦ by simp)) y

/-- `mapRingHom f` distributes over horizontal tensor products `tensorAlgHom` on pure tensors. -/
@[simp, grind =]
theorem mapRingHom_tensorAlgHom_tmul {k₁ k₂ : ℕ}
    (x : BrauerAlgebra R δ k₁) (y : BrauerAlgebra R δ k₂) :
    mapRingHom f (tensorAlgHom R δ k₁ k₂ (x ⊗ₜ[R] y)) =
      tensorAlgHom S (f δ) k₁ k₂ (mapRingHom f x ⊗ₜ[S] mapRingHom f y) := by
  rw [tensorAlgHom_tmul, map_mul, mapRingHom_inlAlgHom, mapRingHom_inrAlgHom, ← tensorAlgHom_tmul]

/-- `mapRingHom f` intertwines the tower strand-addition homomorphisms `strandIncl`. -/
@[simp, grind =]
theorem mapRingHom_strandIncl {k : ℕ} (x : BrauerAlgebra R δ k) :
    mapRingHom f (strandIncl R δ k x) = strandIncl S (f δ) k (mapRingHom f x) := by
  rw [strandIncl_eq_inlAlgHom, mapRingHom_inlAlgHom, ← strandIncl_eq_inlAlgHom]

/-- `mapRingHom f` maps the planar Brauer subalgebra over `R` into the planar Brauer subalgebra
over `S`. -/
theorem mem_planarSubalgebra_mapRingHom {n : ℕ} {x : BrauerAlgebra R δ n}
    (hx : x ∈ planarSubalgebra R δ n) :
    mapRingHom f x ∈ planarSubalgebra S (f δ) n := by
  rw [mem_planarSubalgebra_iff] at hx ⊢
  intro D hD
  exact hx D (Finsupp.mem_support_iff.mpr fun h0 ↦
    Finsupp.mem_support_iff.mp hD (by rw [coeff_mapRingHom, h0, map_zero]))

/-- When `f : R →+* S` is injective, `mapRingHom f` preserves and reflects membership in
`planarSubalgebra`. -/
@[simp, grind =]
theorem mem_planarSubalgebra_mapRingHom_iff {f : R →+* S} (hf : Function.Injective f) {n : ℕ}
    {x : BrauerAlgebra R δ n} :
    mapRingHom f x ∈ planarSubalgebra S (f δ) n ↔ x ∈ planarSubalgebra R δ n := by
  refine ⟨fun hx ↦ mem_planarSubalgebra_iff.mpr fun D hD ↦ ?_, mem_planarSubalgebra_mapRingHom f⟩
  refine mem_planarSubalgebra_iff.mp hx D (Finsupp.mem_support_iff.mpr fun h0 ↦ ?_)
  exact Finsupp.mem_support_iff.mp hD ((map_eq_zero_iff f hf).mp (coeff_mapRingHom f x D ▸ h0))

/-- `mapRingHom f` intertwines `temperleyLiebToBrauer` with `TemperleyLieb.mapRingHom f`. -/
@[simp, grind =]
theorem mapRingHom_temperleyLiebToBrauer {n : ℕ} (x : TemperleyLieb R δ n) :
    mapRingHom f (temperleyLiebToBrauer R δ n x) =
      temperleyLiebToBrauer S (f δ) n (TemperleyLieb.mapRingHom f x) :=
  RingHom.congr_fun
    (TemperleyLieb.ringHom_ext
      (f := (mapRingHom f).comp (temperleyLiebToBrauer R δ n).toRingHom)
      (g := (temperleyLiebToBrauer S (f δ) n).toRingHom.comp (TemperleyLieb.mapRingHom f))
      (fun r ↦ by simp) (fun i ↦ by simp)) x

end MapRingHomMonoidal

section FlipMonoidal

variable {R : Type*} [CommSemiring R] {δ : R}

/-- Vertical reflection `flipLinearEquiv` commutes with boundary transport `castAlgEquiv`. -/
@[simp, grind =]
theorem flipLinearEquiv_castAlgEquiv {k k' : ℕ} (h : k = k') (x : BrauerAlgebra R δ k) :
    flipLinearEquiv R δ k' (castAlgEquiv R δ h x) =
      castAlgEquiv R δ h (flipLinearEquiv R δ k x) := by
  have hlin : (flipLinearEquiv R δ k').toLinearMap.comp (castAlgEquiv R δ h).toLinearMap =
      (castAlgEquiv R δ h).toLinearMap.comp (flipLinearEquiv R δ k).toLinearMap :=
    (basis R δ k).ext fun D ↦ by simp
  exact DFunLike.congr_fun hlin x

/-- Vertical reflection `flipLinearEquiv` commutes with left block inclusion `inlAlgHom`. -/
@[simp, grind =]
theorem flipLinearEquiv_inlAlgHom {k₁ k₂ : ℕ} (x : BrauerAlgebra R δ k₁) :
    flipLinearEquiv R δ (k₁ + k₂) (inlAlgHom R δ k₁ k₂ x) =
      inlAlgHom R δ k₁ k₂ (flipLinearEquiv R δ k₁ x) := by
  have hlin : (flipLinearEquiv R δ (k₁ + k₂)).toLinearMap.comp (inlAlgHom R δ k₁ k₂).toLinearMap =
      (inlAlgHom R δ k₁ k₂).toLinearMap.comp (flipLinearEquiv R δ k₁).toLinearMap :=
    (basis R δ k₁).ext fun D₁ ↦ by simp
  exact DFunLike.congr_fun hlin x

/-- Vertical reflection `flipLinearEquiv` commutes with right block inclusion `inrAlgHom`. -/
@[simp, grind =]
theorem flipLinearEquiv_inrAlgHom {k₁ k₂ : ℕ} (y : BrauerAlgebra R δ k₂) :
    flipLinearEquiv R δ (k₁ + k₂) (inrAlgHom R δ k₁ k₂ y) =
      inrAlgHom R δ k₁ k₂ (flipLinearEquiv R δ k₂ y) := by
  have hlin : (flipLinearEquiv R δ (k₁ + k₂)).toLinearMap.comp (inrAlgHom R δ k₁ k₂).toLinearMap =
      (inrAlgHom R δ k₁ k₂).toLinearMap.comp (flipLinearEquiv R δ k₂).toLinearMap :=
    (basis R δ k₂).ext fun D₂ ↦ by simp
  exact DFunLike.congr_fun hlin y

/-- Vertical reflection `flipLinearEquiv` distributes over horizontal tensor products
`tensorAlgHom` on pure tensors. -/
@[simp, grind =]
theorem flipLinearEquiv_tensorAlgHom_tmul {k₁ k₂ : ℕ}
    (x : BrauerAlgebra R δ k₁) (y : BrauerAlgebra R δ k₂) :
    flipLinearEquiv R δ (k₁ + k₂) (tensorAlgHom R δ k₁ k₂ (x ⊗ₜ[R] y)) =
      tensorAlgHom R δ k₁ k₂ (flipLinearEquiv R δ k₁ x ⊗ₜ[R] flipLinearEquiv R δ k₂ y) := by
  rw [tensorAlgHom_tmul, flipLinearEquiv_mul, flipLinearEquiv_inlAlgHom, flipLinearEquiv_inrAlgHom,
    (commute_inlAlgHom_inrAlgHom (flipLinearEquiv R δ k₁ x) (flipLinearEquiv R δ k₂ y)).symm.eq,
    ← tensorAlgHom_tmul]

/-- Vertical reflection `flipLinearEquiv` commutes with the tower strand-addition map
`strandIncl`. -/
@[simp, grind =]
theorem flipLinearEquiv_strandIncl {k : ℕ} (x : BrauerAlgebra R δ k) :
    flipLinearEquiv R δ (k + 1) (strandIncl R δ k x) =
      strandIncl R δ k (flipLinearEquiv R δ k x) := by
  rw [strandIncl_eq_inlAlgHom, flipLinearEquiv_inlAlgHom, ← strandIncl_eq_inlAlgHom]

/-- Boundary transport `castAlgEquiv` preserves and reflects membership in `planarSubalgebra`. -/
@[simp, grind =]
theorem castAlgEquiv_mem_planarSubalgebra_iff {n n' : ℕ} (h : n = n') {x : BrauerAlgebra R δ n} :
    castAlgEquiv R δ h x ∈ planarSubalgebra R δ n' ↔ x ∈ planarSubalgebra R δ n := by
  subst h; simp

/-- The planar Brauer subalgebra `planarSubalgebra R δ n` is stable under vertical reflection
`flipLinearEquiv`. -/
@[simp, grind =]
theorem flipLinearEquiv_mem_planarSubalgebra_iff {n : ℕ} {x : BrauerAlgebra R δ n} :
    flipLinearEquiv R δ n x ∈ planarSubalgebra R δ n ↔ x ∈ planarSubalgebra R δ n := by
  have hsub {y : BrauerAlgebra R δ n} (hy : y ∈ planarSubalgebra R δ n) :
      flipLinearEquiv R δ n y ∈ planarSubalgebra R δ n := by
    rw [mem_planarSubalgebra_iff] at hy ⊢
    intro D hD
    rw [← isPlanar_flip D]
    exact hy D.flip (by simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hD)
  exact ⟨fun h ↦ flipLinearEquiv_apply_apply x ▸ hsub h, hsub⟩

/-- `flipLinearEquiv` intertwines `temperleyLiebToBrauer` with word reversal `TemperleyLieb.reverse`
on `TemperleyLieb R δ n`. -/
@[simp, grind =]
theorem flipLinearEquiv_temperleyLiebToBrauer {n : ℕ} (x : TemperleyLieb R δ n) :
    flipLinearEquiv R δ n (temperleyLiebToBrauer R δ n x) =
      temperleyLiebToBrauer R δ n (TemperleyLieb.reverse x) := by
  induction x using TemperleyLieb.induction with
  | e i => simp
  | algebraMap r =>
    rw [AlgHom.commutes, flipLinearEquiv_algebraMap, TemperleyLieb.reverse_algebraMap,
      AlgHom.commutes]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, flipLinearEquiv_mul, TemperleyLieb.reverse_mul, map_mul, hx, hy]

end FlipMonoidal

/-! ### 2. Diagrammatic Markov trace: traciality, evaluations, and monoidal multiplicativity -/

section MarkovTrace

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- **Diagrammatic Markov trace** on `BrauerAlgebra R δ k`: the `R`-linear functional sending each
diagram basis element `of D` to `δ ^ closureLoopCount D`, where `closureLoopCount D` is the number
of connected components obtained by wiring each top vertex `i⁺` back to `i⁻`. -/
noncomputable def markovTrace (δ : R) (k : ℕ) : BrauerAlgebra R δ k →ₗ[R] R :=
  (Finsupp.lsum R fun D : BrauerDiagram k ↦
    LinearMap.smulRight LinearMap.id (δ ^ closureLoopCount D)).comp
    (coeffLinearEquiv R δ k).toLinearMap

variable (R) in
/-- Unfolding formula for `PaperLib.BrauerAlgebra.markovTrace` in terms of `Finsupp.lsum`. -/
theorem markovTrace_def (δ : R) (k : ℕ) :
    markovTrace R δ k =
      (Finsupp.lsum R fun D : BrauerDiagram k ↦
        LinearMap.smulRight LinearMap.id (δ ^ closureLoopCount D)).comp
        (coeffLinearEquiv R δ k).toLinearMap := by rfl

/-- Explicit diagram-basis expansion of `markovTrace R δ k x` as a `Finsupp.sum` against `x.coeff`.
-/
theorem markovTrace_eq_sum {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    markovTrace R δ k x = x.coeff.sum fun D r ↦ r * δ ^ closureLoopCount D := by
  simp [markovTrace_def, Finsupp.lsum]

/-- On a diagram basis element `of D`, `markovTrace R δ k` evaluates to `δ ^ closureLoopCount D`. -/
@[simp, grind =]
theorem markovTrace_of {δ : R} {k : ℕ} (D : BrauerDiagram k) :
    markovTrace R δ k (of D) = δ ^ closureLoopCount D := by
  simp [markovTrace_def]

/-- **Traciality of the Markov trace**: `markovTrace R δ k (x * y) = markovTrace R δ k (y * x)` for
all `x, y : BrauerAlgebra R δ k`, deduced from cyclic symmetry of closure plus middle-loop counts.
-/
theorem markovTrace_mul_comm {δ : R} {k : ℕ} (x y : BrauerAlgebra R δ k) :
    markovTrace R δ k (x * y) = markovTrace R δ k (y * x) :=
  LinearMap.congr_fun₂
    (f := (LinearMap.mul R (BrauerAlgebra R δ k)).compr₂ (markovTrace R δ k))
    (g := (LinearMap.mul R (BrauerAlgebra R δ k)).flip.compr₂ (markovTrace R δ k))
    ((basis R δ k).ext fun D₁ ↦ (basis R δ k).ext fun D₂ ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
        basis_apply, of_mul_of, map_smul, markovTrace_of, smul_eq_mul, ← pow_add]
      rw [add_comm (middleLoopCount D₁ D₂),
        closureLoopCount_composeDiagram_add_middleLoopCount_comm,
        add_comm _ (middleLoopCount D₂ D₁)])
    x y

/-- Vertical reflection `flipLinearEquiv` leaves `markovTrace` invariant. -/
@[simp, grind =]
theorem markovTrace_flipLinearEquiv {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    markovTrace R δ k (flipLinearEquiv R δ k x) = markovTrace R δ k x := by
  have hlin : (markovTrace R δ k).comp (flipLinearEquiv R δ k).toLinearMap = markovTrace R δ k :=
    (basis R δ k).ext fun D ↦ by simp
  exact DFunLike.congr_fun hlin x

/-- Conjugating any `x : BrauerAlgebra R δ k` by a permutation diagram `of (permToBrauer σ)` leaves
`markovTrace` invariant. -/
@[simp, grind =]
theorem markovTrace_permToBrauer_conj {δ : R} {k : ℕ} (σ : Equiv.Perm (Fin k))
    (x : BrauerAlgebra R δ k) :
    markovTrace R δ k (of (permToBrauer σ) * x * of (permToBrauer σ⁻¹)) = markovTrace R δ k x := by
  rw [markovTrace_mul_comm, ← mul_assoc, of_permToBrauer_mul_of_permToBrauer, inv_mul_cancel,
    ← one_def, one_mul]

/-- The Markov trace of the multiplicative identity `1` on `k` strands equals `δ ^ k`. -/
@[simp, grind =]
theorem markovTrace_one {δ : R} {k : ℕ} :
    markovTrace R δ k 1 = δ ^ k := by
  rw [one_def, markovTrace_of, closureLoopCount_permToBrauer_one]

/-- On embedded scalars `algebraMap R (BrauerAlgebra R δ k) r`, the Markov trace evaluates to
`r * δ ^ k`. -/
@[simp, grind =]
theorem markovTrace_algebraMap {δ : R} {k : ℕ} (r : R) :
    markovTrace R δ k (algebraMap R (BrauerAlgebra R δ k) r) = r * δ ^ k := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, markovTrace_one, smul_eq_mul]

/-- On `0` strands, `markovTrace R δ 0` agrees with the inverse of `algEquivOfLeOne`, reading off
the unique scalar coefficient. -/
theorem markovTrace_zero_strand {δ : R} (x : BrauerAlgebra R δ 0) :
    markovTrace R δ 0 x = (algEquivOfLeOne R δ (Nat.zero_le 1)).symm x := by
  conv_lhs => rw [← (algEquivOfLeOne R δ (Nat.zero_le 1)).apply_symm_apply x]
  rw [algEquivOfLeOne_apply, markovTrace_algebraMap, pow_zero, mul_one]

/-- On a permutation diagram `of (permToBrauer σ)`, the Markov trace equals `δ ^ orbitCount σ`,
raising `δ` to the number of disjoint cycles (including fixed points) of `σ` on `Fin k`. -/
@[grind =]
theorem markovTrace_of_permToBrauer {δ : R} {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    markovTrace R δ k (of (permToBrauer σ)) = δ ^ orbitCount σ := by
  rw [markovTrace_of, closureLoopCount_permToBrauer]

/-- Unreduced form of `markovTrace` on `of (permToBrauer σ)` in terms of `closureLoopCount`. -/
theorem markovTrace_of_permToBrauer_eq_pow_closureLoopCount {δ : R} {k : ℕ}
    (σ : Equiv.Perm (Fin k)) :
    markovTrace R δ k (of (permToBrauer σ)) = δ ^ closureLoopCount (permToBrauer σ) :=
  markovTrace_of (permToBrauer σ)

/-- On a cap-cup generator `of (capCup a b)` (`a ≠ b`), the Markov trace equals `δ ^ (k - 1)`. -/
@[grind =]
theorem markovTrace_of_capCup {δ : R} {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    markovTrace R δ k (of (capCup a b)) = δ ^ (k - 1) := by
  rw [markovTrace_of, closureLoopCount_capCup hab]

/-- On the canonical planar quasi-idempotent `of (PaperLib.BrauerDiagram.canonical hm)`
(`2 * m ≤ k`), the Markov trace equals `δ ^ (k - m)`. -/
@[grind =]
theorem markovTrace_of_canonical {δ : R} {k m : ℕ} (hm : 2 * m ≤ k) :
    markovTrace R δ k (of (PaperLib.BrauerDiagram.canonical hm)) = δ ^ (k - m) := by
  rw [markovTrace_of, closureLoopCount_canonical hm]

/-- **Functoriality of the Markov trace under base change**: for every ring homomorphism
`f : R →+* S`, `markovTrace S (f δ) k (mapRingHom f x) = f (markovTrace R δ k x)`. -/
@[simp, grind =]
theorem markovTrace_mapRingHom {S : Type*} [CommSemiring S] (f : R →+* S) {δ : R} {k : ℕ}
    (x : BrauerAlgebra R δ k) :
    markovTrace S (f δ) k (mapRingHom f x) = f (markovTrace R δ k x) := by
  rw [markovTrace_eq_sum, markovTrace_eq_sum, mapRingHom_def, coeff_ofCoeff,
    Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
  refine Finsupp.sum_congr fun D _ ↦ ?_
  rw [map_mul, map_pow]

/-- `congrLoop` preserves the Markov trace. -/
@[simp, grind =]
theorem markovTrace_congrLoop {δ δ' : R} (h : δ = δ') {k : ℕ} (x : BrauerAlgebra R δ k) :
    markovTrace R δ' k (congrLoop h k x) = markovTrace R δ k x := by
  cases h; simp

/-- Boundary transport `castAlgEquiv` preserves the Markov trace. -/
@[simp, grind =]
theorem markovTrace_castAlgEquiv {δ : R} {k k' : ℕ} (h : k = k') (x : BrauerAlgebra R δ k) :
    markovTrace R δ k' (castAlgEquiv R δ h x) = markovTrace R δ k x := by
  have hlin : (markovTrace R δ k').comp (castAlgEquiv R δ h).toLinearMap = markovTrace R δ k :=
    (basis R δ k).ext fun D ↦ by simp
  exact DFunLike.congr_fun hlin x

/-- **Monoidal multiplicativity of the Markov trace**: on horizontal tensor products `tensorAlgHom`,
the Markov trace factors as `markovTrace R δ k₁ x * markovTrace R δ k₂ y`. -/
@[simp, grind =]
theorem markovTrace_tensorAlgHom_tmul {δ : R} {k₁ k₂ : ℕ}
    (x : BrauerAlgebra R δ k₁) (y : BrauerAlgebra R δ k₂) :
    markovTrace R δ (k₁ + k₂) (tensorAlgHom R δ k₁ k₂ (x ⊗ₜ[R] y)) =
      markovTrace R δ k₁ x * markovTrace R δ k₂ y := by
  let L : BrauerAlgebra R δ k₁ →ₗ[R] BrauerAlgebra R δ k₂ →ₗ[R] R :=
    ((TensorProduct.mk R (BrauerAlgebra R δ k₁) (BrauerAlgebra R δ k₂)).compr₂
      (tensorAlgHom R δ k₁ k₂).toLinearMap).compr₂ (markovTrace R δ (k₁ + k₂))
  let M : BrauerAlgebra R δ k₁ →ₗ[R] BrauerAlgebra R δ k₂ →ₗ[R] R :=
    (LinearMap.mul R R).compl₁₂ (markovTrace R δ k₁) (markovTrace R δ k₂)
  exact LinearMap.congr_fun₂ (f := L) (g := M)
    ((basis R δ k₁).ext fun D₁ ↦ (basis R δ k₂).ext fun D₂ ↦ by
      simp [L, M, pow_add]) x y

/-- Left block inclusion `inlAlgHom R δ k₁ k₂` multiplies the Markov trace by `δ ^ k₂`. -/
@[simp, grind =]
theorem markovTrace_inlAlgHom {δ : R} {k₁ k₂ : ℕ} (x : BrauerAlgebra R δ k₁) :
    markovTrace R δ (k₁ + k₂) (inlAlgHom R δ k₁ k₂ x) = markovTrace R δ k₁ x * δ ^ k₂ := by
  rw [← tensorAlgHom_tmul_one, markovTrace_tensorAlgHom_tmul, markovTrace_one]

/-- Right block inclusion `inrAlgHom R δ k₁ k₂` multiplies the Markov trace by `δ ^ k₁`. -/
@[simp, grind =]
theorem markovTrace_inrAlgHom {δ : R} {k₁ k₂ : ℕ} (y : BrauerAlgebra R δ k₂) :
    markovTrace R δ (k₁ + k₂) (inrAlgHom R δ k₁ k₂ y) = δ ^ k₁ * markovTrace R δ k₂ y := by
  rw [← tensorAlgHom_one_tmul, markovTrace_tensorAlgHom_tmul, markovTrace_one]

/-- Adjoining a vertical strand on the right via `strandIncl` multiplies the Markov trace by `δ`. -/
@[simp, grind =]
theorem markovTrace_strandIncl {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    markovTrace R δ (k + 1) (strandIncl R δ k x) = δ * markovTrace R δ k x := by
  rw [strandIncl_eq_inlAlgHom, markovTrace_inlAlgHom, pow_one, mul_comm]

end MarkovTrace

section MarkovTraceCommRing

variable {R : Type*} [CommRing R] {δ : R} {k : ℕ}

/-- Over a commutative ring `R`, `markovTrace R δ k` vanishes on the commutator submodule
`TauCeti.commutatorSubmodule R (BrauerAlgebra R δ k)`. -/
theorem markovTrace_eq_zero_of_mem_commutatorSubmodule {x : BrauerAlgebra R δ k}
    (hx : x ∈ commutatorSubmodule R (BrauerAlgebra R δ k)) :
    markovTrace R δ k x = 0 :=
  (commutatorSubmodule_le_ker_iff (markovTrace R δ k)).mpr markovTrace_mul_comm hx

/-- Over a commutative ring `R`, `markovTrace R δ k` vanishes on every additive commutator
`⁅x, y⁆ = x * y - y * x`. -/
@[simp, grind =]
theorem markovTrace_lie (x y : BrauerAlgebra R δ k) :
    markovTrace R δ k ⁅x, y⁆ = 0 := by
  rw [Ring.lie_def, map_sub, markovTrace_mul_comm, sub_self]

end MarkovTraceCommRing

/-! ### 3. One-strand partial trace, conditional expectation, bimodularity, and Markov moves -/

section PartialTrace

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- **One-strand partial trace** `BrauerAlgebra R δ (k + 1) →ₗ[R] BrauerAlgebra R δ k` closing the
rightmost strand of each diagram basis element:
`of D ↦ δ ^ partialTraceLoop D • of (partialTrace D)`. -/
noncomputable def partialTraceLinearMap (δ : R) (k : ℕ) :
    BrauerAlgebra R δ (k + 1) →ₗ[R] BrauerAlgebra R δ k :=
  (Finsupp.lsum R fun D : BrauerDiagram (k + 1) ↦
    LinearMap.smulRight LinearMap.id (δ ^ partialTraceLoop D • of (partialTrace D))).comp
    (coeffLinearEquiv R δ (k + 1)).toLinearMap

variable (R) in
/-- Unfolding formula for `PaperLib.BrauerAlgebra.partialTraceLinearMap` via `Finsupp.lsum`. -/
theorem partialTraceLinearMap_def (δ : R) (k : ℕ) :
    partialTraceLinearMap R δ k =
      (Finsupp.lsum R fun D : BrauerDiagram (k + 1) ↦
        LinearMap.smulRight LinearMap.id (δ ^ partialTraceLoop D • of (partialTrace D))).comp
        (coeffLinearEquiv R δ (k + 1)).toLinearMap := by rfl

/-- Explicit diagram-basis expansion of `partialTraceLinearMap R δ k x` as a `Finsupp.sum`. -/
theorem partialTraceLinearMap_eq_sum {δ : R} {k : ℕ} (x : BrauerAlgebra R δ (k + 1)) :
    partialTraceLinearMap R δ k x =
      x.coeff.sum fun D r ↦ (r * δ ^ partialTraceLoop D) • of (partialTrace D) := by
  simp [partialTraceLinearMap_def, Finsupp.lsum, mul_smul]

/-- Action of `partialTraceLinearMap R δ k` on a diagram basis element `of D`. -/
@[simp, grind =]
theorem partialTraceLinearMap_of {δ : R} {k : ℕ} (D : BrauerDiagram (k + 1)) :
    partialTraceLinearMap R δ k (of D) = δ ^ partialTraceLoop D • of (partialTrace D) := by
  simp [partialTraceLinearMap_def]

/-- **Tower scaling of the partial trace**: tracing out the rightmost strand of `strandIncl R δ k x`
multiplies `x` by the loop parameter `δ`. -/
@[simp, grind =]
theorem partialTraceLinearMap_strandIncl {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    partialTraceLinearMap R δ k (strandIncl R δ k x) = δ • x := by
  have hlin : (partialTraceLinearMap R δ k).comp (strandIncl R δ k).toLinearMap =
      δ • LinearMap.id :=
    (basis R δ k).ext fun D ↦ by simp
  exact DFunLike.congr_fun hlin x

/-- On `1 : BrauerAlgebra R δ (k + 1)`, `partialTraceLinearMap R δ k` evaluates to `δ • 1`. -/
@[simp, grind =]
theorem partialTraceLinearMap_one {δ : R} {k : ℕ} :
    partialTraceLinearMap R δ k 1 = δ • 1 := by
  rw [← map_one (strandIncl R δ k), partialTraceLinearMap_strandIncl]

/-- On embedded scalars, `partialTraceLinearMap R δ k` multiplies by `δ`. -/
@[simp, grind =]
theorem partialTraceLinearMap_algebraMap {δ : R} {k : ℕ} (r : R) :
    partialTraceLinearMap R δ k (algebraMap R (BrauerAlgebra R δ (k + 1)) r) =
      algebraMap R (BrauerAlgebra R δ k) (δ * r) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, partialTraceLinearMap_one, smul_smul, mul_comm r δ,
    ← Algebra.algebraMap_eq_smul_one]

/-- **Unit-normalized conditional expectation** `B_{k+1}(u) →ₗ[R] B_k(u)` when the loop parameter is
a unit `u : Rˣ`, defined as `(↑u⁻¹ : R) • partialTraceLinearMap R (u : R) k`. -/
noncomputable def condExpectation (u : Rˣ) (k : ℕ) :
    BrauerAlgebra R (u : R) (k + 1) →ₗ[R] BrauerAlgebra R (u : R) k :=
  (↑u⁻¹ : R) • partialTraceLinearMap R (u : R) k

/-- Unfolding formula for `PaperLib.BrauerAlgebra.condExpectation`. -/
theorem condExpectation_def (u : Rˣ) (k : ℕ) :
    condExpectation u k = (↑u⁻¹ : R) • partialTraceLinearMap R (u : R) k := by rfl

/-- Pointwise evaluation of `condExpectation u k` via `partialTraceLinearMap`. -/
theorem condExpectation_apply (u : Rˣ) (k : ℕ) (x : BrauerAlgebra R (u : R) (k + 1)) :
    condExpectation u k x = (↑u⁻¹ : R) • partialTraceLinearMap R (u : R) k x := by rfl

/-- `condExpectation u k` is an `R`-linear left inverse (retraction) to `strandIncl R (u : R) k`. -/
@[simp, grind =]
theorem condExpectation_strandIncl (u : Rˣ) (k : ℕ) (x : BrauerAlgebra R (u : R) k) :
    condExpectation u k (strandIncl R (u : R) k x) = x := by
  rw [condExpectation_apply, partialTraceLinearMap_strandIncl, smul_smul, u.inv_mul, one_smul]

/-- `condExpectation u k` is unital (`condExpectation u k 1 = 1`). -/
@[simp, grind =]
theorem condExpectation_one (u : Rˣ) (k : ℕ) :
    condExpectation u k 1 = 1 := by
  rw [← map_one (strandIncl R (u : R) k), condExpectation_strandIncl]

/-- `condExpectation u k` preserves embedded scalars. -/
@[simp, grind =]
theorem condExpectation_algebraMap (u : Rˣ) (k : ℕ) (r : R) :
    condExpectation u k (algebraMap R (BrauerAlgebra R (u : R) (k + 1)) r) =
      algebraMap R (BrauerAlgebra R (u : R) k) r := by
  rw [← AlgHom.commutes (strandIncl R (u : R) k) r, condExpectation_strandIncl]

/-- When the loop parameter is a unit `u : Rˣ`, `condExpectation u k` is surjective. -/
theorem condExpectation_surjective (u : Rˣ) (k : ℕ) :
    Function.Surjective (condExpectation u k) :=
  Function.RightInverse.surjective (condExpectation_strandIncl u k)

/-- **Left `B_k(δ)`-bimodularity of `partialTraceLinearMap`**:
`partialTraceLinearMap R δ k (strandIncl R δ k a * x) = a * partialTraceLinearMap R δ k x`. -/
@[simp, grind =]
theorem partialTraceLinearMap_strandIncl_mul {δ : R} {k : ℕ}
    (a : BrauerAlgebra R δ k) (x : BrauerAlgebra R δ (k + 1)) :
    partialTraceLinearMap R δ k (strandIncl R δ k a * x) =
      a * partialTraceLinearMap R δ k x :=
  LinearMap.congr_fun₂
    (f := ((LinearMap.mul R (BrauerAlgebra R δ (k + 1))).comp
      (strandIncl R δ k).toLinearMap).compr₂ (partialTraceLinearMap R δ k))
    (g := (LinearMap.mul R (BrauerAlgebra R δ k)).compl₁₂ LinearMap.id
      (partialTraceLinearMap R δ k))
    ((basis R δ k).ext fun A ↦ (basis R δ (k + 1)).ext fun D ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', LinearMap.id_apply, AlgHom.toLinearMap_apply, basis_apply,
        strandIncl_of, of_mul_of, map_smul, partialTraceLinearMap_of, smul_smul, ← pow_add,
        partialTrace_composeDiagram_addStrand_left,
        middleLoopCount_addStrand_left_add_partialTraceLoop,
        add_comm (partialTraceLoop D)])
    a x

/-- **Right `B_k(δ)`-bimodularity of `partialTraceLinearMap`**:
`partialTraceLinearMap R δ k (x * strandIncl R δ k b) = partialTraceLinearMap R δ k x * b`. -/
@[simp, grind =]
theorem partialTraceLinearMap_mul_strandIncl {δ : R} {k : ℕ}
    (x : BrauerAlgebra R δ (k + 1)) (b : BrauerAlgebra R δ k) :
    partialTraceLinearMap R δ k (x * strandIncl R δ k b) =
      partialTraceLinearMap R δ k x * b :=
  LinearMap.congr_fun₂
    (f := ((LinearMap.mul R (BrauerAlgebra R δ (k + 1))).compl₁₂ LinearMap.id
      (strandIncl R δ k).toLinearMap).compr₂ (partialTraceLinearMap R δ k))
    (g := (LinearMap.mul R (BrauerAlgebra R δ k)).comp (partialTraceLinearMap R δ k))
    ((basis R δ (k + 1)).ext fun D ↦ (basis R δ k).ext fun B ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
        LinearMap.mul_apply', LinearMap.id_apply, AlgHom.toLinearMap_apply, basis_apply,
        strandIncl_of, of_mul_of, map_smul, partialTraceLinearMap_of, LinearMap.smul_apply,
        smul_smul, ← pow_add, partialTrace_composeDiagram_addStrand_right,
        middleLoopCount_addStrand_right_add_partialTraceLoop,
        add_comm (partialTraceLoop D)])
    x b

/-- Left `B_k(u)`-bimodularity of the unit-normalized conditional expectation `condExpectation`. -/
@[simp, grind =]
theorem condExpectation_strandIncl_mul (u : Rˣ) (k : ℕ)
    (a : BrauerAlgebra R (u : R) k) (x : BrauerAlgebra R (u : R) (k + 1)) :
    condExpectation u k (strandIncl R (u : R) k a * x) = a * condExpectation u k x := by
  rw [condExpectation_apply, partialTraceLinearMap_strandIncl_mul, ← mul_smul_comm,
    ← condExpectation_apply]

/-- Right `B_k(u)`-bimodularity of the unit-normalized conditional expectation `condExpectation`. -/
@[simp, grind =]
theorem condExpectation_mul_strandIncl (u : Rˣ) (k : ℕ)
    (x : BrauerAlgebra R (u : R) (k + 1)) (b : BrauerAlgebra R (u : R) k) :
    condExpectation u k (x * strandIncl R (u : R) k b) = condExpectation u k x * b := by
  rw [condExpectation_apply, partialTraceLinearMap_mul_strandIncl, ← smul_mul_assoc,
    ← condExpectation_apply]

/-- **Markov trace conservation under one-strand partial trace**: closing the rightmost strand via
`partialTraceLinearMap` and then applying `markovTrace R δ k` recovers `markovTrace R δ (k + 1)`. -/
@[simp, grind =]
theorem markovTrace_partialTraceLinearMap {δ : R} {k : ℕ} (x : BrauerAlgebra R δ (k + 1)) :
    markovTrace R δ k (partialTraceLinearMap R δ k x) = markovTrace R δ (k + 1) x := by
  have hlin : (markovTrace R δ k).comp (partialTraceLinearMap R δ k) = markovTrace R δ (k + 1) :=
    (basis R δ (k + 1)).ext fun D ↦ by
      simp [← pow_add, add_comm (partialTraceLoop D), closureLoopCount_partialTrace_add]
  exact DFunLike.congr_fun hlin x

variable (R) in
/-- **Iterated partial trace** `BrauerAlgebra R δ k →ₗ[R] BrauerAlgebra R δ 0`, obtained by
successively applying `partialTraceLinearMap` from `k` strands down to `0` strands. -/
noncomputable def iteratedPartialTrace (δ : R) :
    ∀ k : ℕ, BrauerAlgebra R δ k →ₗ[R] BrauerAlgebra R δ 0
  | 0 => LinearMap.id
  | k + 1 => (iteratedPartialTrace δ k).comp (partialTraceLinearMap R δ k)

/-- On `0` strands, `iteratedPartialTrace R δ 0` is the identity linear map. -/
@[simp, grind =]
theorem iteratedPartialTrace_zero {δ : R} (x : BrauerAlgebra R δ 0) :
    iteratedPartialTrace R δ 0 x = x := by rfl

/-- Inductive step of `iteratedPartialTrace`: trace out strand `k` first, then iterate from `k` to
`0`. -/
@[simp, grind =]
theorem iteratedPartialTrace_succ {δ : R} (k : ℕ) (x : BrauerAlgebra R δ (k + 1)) :
    iteratedPartialTrace R δ (k + 1) x =
      iteratedPartialTrace R δ k (partialTraceLinearMap R δ k x) := by rfl

/-- The `0`-strand coefficient of `iteratedPartialTrace R δ k x` equals `markovTrace R δ k x`. -/
@[simp, grind =]
theorem coeff_iteratedPartialTrace_permToBrauer_one {δ : R} {k : ℕ}
    (x : BrauerAlgebra R δ k) :
    (iteratedPartialTrace R δ k x).coeff (permToBrauer 1) = markovTrace R δ k x := by
  induction k with
  | zero =>
    rw [iteratedPartialTrace_zero, ← algEquivOfLeOne_symm_apply δ (Nat.zero_le 1),
      ← markovTrace_zero_strand]
  | succ k ih =>
    rw [iteratedPartialTrace_succ, ih, markovTrace_partialTraceLinearMap]

/-- Identifying `BrauerAlgebra R δ 0` with `R` via `(algEquivOfLeOne R δ (Nat.zero_le 1)).symm`
carries `iteratedPartialTrace R δ k` to `markovTrace R δ k`. -/
@[grind =]
theorem algEquivOfLeOne_symm_iteratedPartialTrace {δ : R} {k : ℕ}
    (x : BrauerAlgebra R δ k) :
    (algEquivOfLeOne R δ (Nat.zero_le 1)).symm (iteratedPartialTrace R δ k x) =
      markovTrace R δ k x := by
  rw [algEquivOfLeOne_symm_apply, coeff_iteratedPartialTrace_permToBrauer_one]

/-- `iteratedPartialTrace R δ k x` equals `markovTrace R δ k x` embedded in `BrauerAlgebra R δ 0`.
-/
theorem iteratedPartialTrace_eq_algebraMap_markovTrace {δ : R} {k : ℕ}
    (x : BrauerAlgebra R δ k) :
    iteratedPartialTrace R δ k x = algebraMap R (BrauerAlgebra R δ 0) (markovTrace R δ k x) := by
  rw [← algEquivOfLeOne_apply δ (Nat.zero_le 1),
    ← algEquivOfLeOne_symm_iteratedPartialTrace x,
    AlgEquiv.apply_symm_apply]

/-- Vertical reflection `flipLinearEquiv` commutes with `partialTraceLinearMap`. -/
@[simp, grind =]
theorem flipLinearEquiv_partialTraceLinearMap {δ : R} {k : ℕ}
    (x : BrauerAlgebra R δ (k + 1)) :
    flipLinearEquiv R δ k (partialTraceLinearMap R δ k x) =
      partialTraceLinearMap R δ k (flipLinearEquiv R δ (k + 1) x) := by
  have hlin : (flipLinearEquiv R δ k).toLinearMap.comp (partialTraceLinearMap R δ k) =
      (partialTraceLinearMap R δ k).comp (flipLinearEquiv R δ (k + 1)).toLinearMap :=
    (basis R δ (k + 1)).ext fun D ↦ by simp
  exact DFunLike.congr_fun hlin x

/-- Vertical reflection `flipLinearEquiv` commutes with `condExpectation`. -/
@[simp, grind =]
theorem flipLinearEquiv_condExpectation (u : Rˣ) (k : ℕ)
    (x : BrauerAlgebra R (u : R) (k + 1)) :
    flipLinearEquiv R (u : R) k (condExpectation u k x) =
      condExpectation u k (flipLinearEquiv R (u : R) (k + 1) x) := by
  rw [condExpectation_apply, map_smul, flipLinearEquiv_partialTraceLinearMap,
    ← condExpectation_apply]

/-- Functorial ring change `mapRingHom f` intertwines `partialTraceLinearMap`. -/
@[simp, grind =]
theorem mapRingHom_partialTraceLinearMap {S : Type*} [CommSemiring S] (f : R →+* S) {δ : R}
    {k : ℕ} (x : BrauerAlgebra R δ (k + 1)) :
    mapRingHom f (partialTraceLinearMap R δ k x) =
      partialTraceLinearMap S (f δ) k (mapRingHom f x) := by
  rw [partialTraceLinearMap_eq_sum, partialTraceLinearMap_eq_sum, map_finsuppSum,
    mapRingHom_def f x, coeff_ofCoeff, Finsupp.sum_mapRange_index (by simp)]
  refine Finsupp.sum_congr fun D _ ↦ ?_
  rw [mapRingHom_smul, mapRingHom_of, map_mul, map_pow]

/-- **Planar stability of the one-strand partial trace**: `partialTraceLinearMap R δ n` carries
`planarSubalgebra R δ (n + 1)` into `planarSubalgebra R δ n`. -/
theorem partialTraceLinearMap_mem_planarSubalgebra {δ : R} {n : ℕ}
    {x : BrauerAlgebra R δ (n + 1)} (hx : x ∈ planarSubalgebra R δ (n + 1)) :
    partialTraceLinearMap R δ n x ∈ planarSubalgebra R δ n := by
  rw [partialTraceLinearMap_eq_sum]
  refine (planarSubalgebra R δ n).toSubmodule.sum_mem fun D hD ↦ ?_
  exact Submodule.smul_mem _ _
    (of_mem_planarSubalgebra (IsPlanar.partialTrace (mem_planarSubalgebra_iff.mp hx D hD)))

/-- `condExpectation` carries `planarSubalgebra R (u : R) (n + 1)` into
`planarSubalgebra R (u : R) n`. -/
theorem condExpectation_mem_planarSubalgebra (u : Rˣ) {n : ℕ}
    {x : BrauerAlgebra R (u : R) (n + 1)} (hx : x ∈ planarSubalgebra R (u : R) (n + 1)) :
    condExpectation u n x ∈ planarSubalgebra R (u : R) n := by
  rw [condExpectation_apply]
  exact Subalgebra.smul_mem (planarSubalgebra R (u : R) n)
    (partialTraceLinearMap_mem_planarSubalgebra hx) (↑u⁻¹ : R)

/-- **Markov generator move for cap-cup generators**: on `k + 2` strands, tracing out the rightmost
strand of `of (capCup i.castSucc (Fin.last (k + 1)))` yields `1 : BrauerAlgebra R δ (k + 1)`. -/
@[grind =]
theorem partialTraceLinearMap_of_capCup_last {δ : R} {k : ℕ} (i : Fin (k + 1)) :
    partialTraceLinearMap R δ (k + 1) (of (capCup i.castSucc (Fin.last (k + 1)))) = 1 := by
  rw [partialTraceLinearMap_of, partialTraceLoop_capCup_last, pow_zero, one_smul,
    partialTrace_capCup_last, ← one_def]

/-- Symmetric Markov generator move for `of (capCup (Fin.last (k + 1)) i.castSucc)`. -/
@[grind =]
theorem partialTraceLinearMap_of_capCup_last_left {δ : R} {k : ℕ} (i : Fin (k + 1)) :
    partialTraceLinearMap R δ (k + 1) (of (capCup (Fin.last (k + 1)) i.castSucc)) = 1 := by
  rw [capCup_comm, partialTraceLinearMap_of_capCup_last]

/-- **Markov stabilization move for transposition generators**: on `k + 2` strands, tracing out the
rightmost strand of `of (permToBrauer (Equiv.swap i.castSucc (Fin.last (k + 1))))` yields `1`. -/
@[grind =]
theorem partialTraceLinearMap_of_permToBrauer_swap_last {δ : R} {k : ℕ} (i : Fin (k + 1)) :
    partialTraceLinearMap R δ (k + 1)
        (of (permToBrauer (Equiv.swap i.castSucc (Fin.last (k + 1))))) = 1 := by
  rw [partialTraceLinearMap_of, partialTraceLoop_permToBrauer_swap_last, pow_zero, one_smul,
    partialTrace_permToBrauer_swap_last, ← one_def]

/-- Symmetric Markov stabilization move for
`of (permToBrauer (Equiv.swap (Fin.last (k + 1)) i.castSucc))`. -/
@[grind =]
theorem partialTraceLinearMap_of_permToBrauer_swap_last_left {δ : R} {k : ℕ} (i : Fin (k + 1)) :
    partialTraceLinearMap R δ (k + 1)
        (of (permToBrauer (Equiv.swap (Fin.last (k + 1)) i.castSucc))) = 1 := by
  rw [Equiv.swap_comm, partialTraceLinearMap_of_permToBrauer_swap_last]

/-- Converse failure for `partialTraceLinearMap_mem_planarSubalgebra`: over any nontrivial
commutative semiring `R`, the two-strand crossing `of (permToBrauer (Equiv.swap 0 1))` lies outside
`planarSubalgebra R δ 2`, whereas its partial trace `1` lies in `planarSubalgebra R δ 1`. -/
theorem exists_notMem_planarSubalgebra_partialTraceLinearMap_mem [Nontrivial R] (δ : R) :
    ∃ x : BrauerAlgebra R δ 2,
      x ∉ planarSubalgebra R δ 2 ∧ partialTraceLinearMap R δ 1 x ∈ planarSubalgebra R δ 1 := by
  refine ⟨of (permToBrauer (Equiv.swap 0 1)),
    of_permToBrauer_swap_notMem_planarSubalgebra le_rfl, ?_⟩
  have hswap : Equiv.swap (0 : Fin 2) 1 = Equiv.swap (0 : Fin 1).castSucc (Fin.last 1) := rfl
  rw [hswap, partialTraceLinearMap_of_permToBrauer_swap_last]
  exact (planarSubalgebra R δ 1).one_mem

end PartialTrace

end BrauerAlgebra

/-! ### 4. Agreement of the Markov trace with the orthogonal tensor-power character -/

namespace BrauerDiagram

section
open TauCeti TauCeti.BrauerDiagram

/-- **Matrix trace of a Brauer diagram in the orthogonal tensor-power basis**: for any finite label
type `ι`, the trace of `D.orthogonalActionMatrix R ι` equals `(Fintype.card ι : R) ^ c_cl(D)`. -/
@[simp, grind =]
theorem trace_orthogonalActionMatrix (R : Type*) [CommSemiring R] (ι : Type*) [Fintype ι]
    [DecidableEq ι] {k : ℕ} (D : BrauerDiagram k) :
    Matrix.trace (D.orthogonalActionMatrix R ι) =
      (Fintype.card ι : R) ^ PaperLib.BrauerDiagram.closureLoopCount D := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, orthogonalActionMatrix_apply]
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    PaperLib.BrauerDiagram.natCard_isConstantOnArcs_diag D, Nat.card_eq_fintype_card, Nat.cast_pow]

end

end BrauerDiagram

namespace BrauerAlgebra

open TauCeti TauCeti.BrauerDiagram TauCeti.BrauerAlgebra PaperLib.BrauerDiagram

/-- **Agreement of the Markov trace with the orthogonal tensor-power character**: for every
commutative semiring `R` and all `n, k : ℕ`, the linear-map trace of
`TauCeti.brauerActionOrth R n k` on `(Rⁿ)^{⊗k}` equals `markovTrace R (n : R) k`. -/
@[simp, grind =]
theorem trace_brauerActionOrth (R : Type*) [CommSemiring R] (n k : ℕ)
    (x : BrauerAlgebra R (n : R) k) :
    LinearMap.trace R (⨂[R] _ : Fin k, Fin n → R) (TauCeti.brauerActionOrth R n k x) =
      markovTrace R (n : R) k x := by
  rw [LinearMap.trace_eq_matrix_trace R (tensorPowerBasis R n k), toMatrix_brauerActionOrth,
    Finsupp.linearCombination_apply, markovTrace_eq_sum]
  change (Matrix.traceLinearMap (Fin k → Fin n) R R)
      (x.coeff.sum fun D r ↦ r • D.orthogonalActionMatrix R (Fin n)) =
    x.coeff.sum fun D r ↦ r * (n : R) ^ closureLoopCount D
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun D _ ↦ ?_
  rw [map_smul, Matrix.traceLinearMap_apply,
    PaperLib.BrauerDiagram.trace_orthogonalActionMatrix R (Fin n) D,
    Fintype.card_fin, smul_eq_mul]

end BrauerAlgebra

end PaperLib
