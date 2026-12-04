/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import TauCeti.Algebra.Ring.Semireal
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
public import TauCeti.RingTheory.Trace.IntegralBasis

import PaperLib.RingTheory.Trace.Complementary
import Mathlib.RingTheory.QuadraticAlgebra
import TauCeti.RingTheory.Length.Determinant
import TauCeti.RingTheory.Trace.Length

/-!
# Overorder Discriminant Transitions, Self-Dual Index Symmetry, and Length Additivity

Building on `PaperLib.RingTheory.Trace.Complementary` and `TauCeti.RingTheory.Trace.Length`, this
module establishes the overorder discriminant-index transition, self-dual index symmetry, and
quadratic length-additivity formulas for finite free subalgebras $B \le C \subseteq L$ in a finite
separable field extension $L / K$:

- **Overorder transition and transpose dual matrix**: for $A$-subalgebras $B \le C \subseteq L$
  spanning $L$ over $K$ with finite $A$-bases $b$ and $c$, we establish the submodule chain
  $B \subseteq C \subseteq C^\vee \subseteq B^\vee$
  (`PaperLib.Subalgebra.overorder_traceDual_chain`), the discriminant transition
  $\mathrm{disc}_A(b) = (\det T_{B,C})^2 \, \mathrm{disc}_A(c)$ with $\det T_{B,C} \ne 0$
  (`PaperLib.Subalgebra.discr_eq_det_toMatrix_sq_mul_discr`,
  `PaperLib.Subalgebra.det_toMatrix_inclusion_ne_zero`), and the dual basis matrix identity
  $[C^\vee \hookrightarrow B^\vee]_{c^\vee, b^\vee} = T_{B,C}^T$
  (`PaperLib.Subalgebra.toMatrix_traceDualSubmodule_inclusion`).
- **Index symmetry, quadratic length additivity, and rigidity**: when $A$ is a principal ideal
  domain, both index quotients $C / B$ and $B^\vee / C^\vee$ have finite $A$-module length equal to
  $\mathrm{ord}_A(\det T_{B,C})$ (`PaperLib.Subalgebra.length_overorder_quotient_eq_ord_det`,
  `PaperLib.Subalgebra.length_traceDual_overorder_quotient_eq_ord_det`,
  `PaperLib.Subalgebra.length_overorder_quotient_eq_length_traceDual_quotient`), the
  complementary-module cokernel lengths satisfy
  $\mathrm{length}_A(B^\vee / B) = \mathrm{length}_A(C^\vee / C) + 2\,\mathrm{length}_A(C / B)$
  (`PaperLib.Subalgebra.length_traceDual_quotient_eq_add_two_mul_length`), and $B = C$ holds iff
  $\mathrm{length}_A(C / B) = 0$ and iff
  $\mathrm{ord}_A(\mathrm{disc}_A(b)) = \mathrm{ord}_A(\mathrm{disc}_A(c))$.
- **Concrete non-maximal Gaussian order witness**: inside $L = \mathbb{Q}(i)$
  (`QuadraticAlgebra ℚ (-1) 0`), we construct $C = \mathbb{Z}[i]$
  (`PaperLib.QuadraticAlgebra.gaussianOrder`) and the index-$3$ non-maximal suborder
  $B = \mathbb{Z}[3i]$ (`PaperLib.QuadraticAlgebra.gaussianConductorThreeOrder`) with explicit
  `Fin 2` $\mathbb{Z}$-bases $c = (1, i)$ and $b = (1, 3i)$, verifying $B < C$,
  $\det T_{B,C} = 3$, $\mathrm{disc}_{\mathbb{Z}}(c) = -4$, $\mathrm{disc}_{\mathbb{Z}}(b) = -36$,
  $\mathrm{ord}_{\mathbb{Z}}(-4) = 2$, $\mathrm{ord}_{\mathbb{Z}}(-36) = 4$, and index lengths
  equal to $1$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Subalgebra.traceDualSubmoduleBasis`: induced $A$-basis on the embedded trace-dual
  submodule $(S^\vee) \subseteq L$ of a finite free $A$-subalgebra $S \subseteq L$ spanning $L$ over
  $K$.
- `PaperLib.QuadraticAlgebra.gaussianOrder`, `PaperLib.QuadraticAlgebra.gaussianOrderAlgEquiv`,
  `PaperLib.QuadraticAlgebra.gaussianOrderBasis`: the maximal Gaussian order $\mathbb{Z}[i]
  \subseteq \mathbb{Q}(i)$, its $\mathbb{Z}$-algebra isomorphism from
  `QuadraticAlgebra ℤ (-1) 0`, and its canonical `Fin 2` $\mathbb{Z}$-basis $(1, i)$.
- `PaperLib.QuadraticAlgebra.gaussianConductorThreeOrder`,
  `PaperLib.QuadraticAlgebra.gaussianConductorThreeOrderAlgEquiv`,
  `PaperLib.QuadraticAlgebra.gaussianConductorThreeOrderBasis`: the conductor-$3$ suborder
  $\mathbb{Z}[3i] \subseteq \mathbb{Q}(i)$, its $\mathbb{Z}$-algebra isomorphism from
  `QuadraticAlgebra ℤ (-9) 0`, and its canonical `Fin 2` $\mathbb{Z}$-basis $(1, 3i)$.

## Main results

- `PaperLib.Subalgebra.isLocalization_algebraMapSubmonoid_of_span_eq_top`,
  `PaperLib.Subalgebra.toSubmodule_le_dualSubmodule_traceForm`,
  `PaperLib.Subalgebra.algebraMap_traceDualSubmoduleBasis_repr`,
  `PaperLib.Subalgebra.overorder_traceDual_chain`,
  `PaperLib.Subalgebra.discr_eq_det_toMatrix_sq_mul_discr`,
  `PaperLib.Subalgebra.det_toMatrix_inclusion_ne_zero`,
  `PaperLib.Subalgebra.toMatrix_traceDualSubmodule_inclusion`: localization, submodule chain,
  discriminant transition, and transpose dual transition matrix for $B \le C \subseteq L$.
- `PaperLib.Subalgebra.ord_discr_eq_ord_discr_add_two_mul_ord_det`,
  `PaperLib.Subalgebra.length_overorder_quotient_eq_ord_det`,
  `PaperLib.Subalgebra.length_traceDual_overorder_quotient_eq_ord_det`,
  `PaperLib.Subalgebra.length_overorder_quotient_eq_length_traceDual_quotient`,
  `PaperLib.Subalgebra.length_overorder_quotient_ne_top`,
  `PaperLib.Subalgebra.length_traceDual_overorder_quotient_ne_top`,
  `PaperLib.Subalgebra.length_traceDual_subalgebra_quotient_eq_ord_discr`,
  `PaperLib.Subalgebra.length_traceDual_quotient_eq_add_two_mul_length`,
  `PaperLib.Subalgebra.eq_iff_length_overorder_quotient_eq_zero`,
  `PaperLib.Subalgebra.eq_iff_ord_discr_eq`: index-length symmetry, quadratic length additivity,
  and overorder rigidity over principal ideal domains.
- `PaperLib.QuadraticAlgebra.gaussianConductorThreeOrder_lt_gaussianOrder`,
  `PaperLib.QuadraticAlgebra.toMatrix_gaussianConductorThreeOrder_inclusion`,
  `PaperLib.QuadraticAlgebra.det_toMatrix_gaussianConductorThreeOrder_inclusion`,
  `PaperLib.QuadraticAlgebra.discr_gaussianOrderBasis`,
  `PaperLib.QuadraticAlgebra.discr_gaussianConductorThreeOrderBasis`,
  `PaperLib.QuadraticAlgebra.ord_discr_gaussianOrderBasis`,
  `PaperLib.QuadraticAlgebra.ord_discr_gaussianConductorThreeOrderBasis`,
  `PaperLib.QuadraticAlgebra.length_gaussianOrder_quotient_gaussianConductorThreeOrder`,
  `PaperLib.QuadraticAlgebra.length_traceDual_gaussianConductorThreeOrder_quotient_gaussianOrder`,
  `PaperLib.QuadraticAlgebra.length_traceDual_gaussianOrder_quotient`,
  `PaperLib.QuadraticAlgebra.length_traceDual_gaussianConductorThreeOrder_quotient`: explicit
  $\mathbb{Z}[3i] < \mathbb{Z}[i]$ witness inside $\mathbb{Q}(i)$.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Hermann, Paris No. VIII, Ch. III, §3, MR354618.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. I, §2; Ch. III, §2, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.

## Tags

overorder, complementary module, trace dual, discriminant, module length, quadratic order
-/

public section

open Module QuadraticAlgebra
open scoped Matrix nonZeroDivisors

namespace PaperLib

/-! ### 1. Localization, Trace-Dual Basis, and Discriminant Transition -/

namespace Subalgebra

section OneRestrictScalars

variable {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]

/-- An `A`-subalgebra `B` equals an over-subalgebra `C` (`B ≤ C`) if and only if the quotient
`C / B` has `A`-module length `0`. -/
theorem eq_iff_length_overorder_quotient_eq_zero {B C : Subalgebra A L} (hle : B ≤ C) :
    B = C ↔
      Module.length A
          (C.toSubmodule ⧸
            LinearMap.range
              (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))) =
        0 := by
  rw [Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
  refine ⟨fun h ⟨y, hy⟩ ↦ ⟨⟨y, h.symm ▸ hy⟩, rfl⟩, fun hsurj ↦ le_antisymm hle fun y hy ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
  have hval : (x : L) = y := congrArg Subtype.val hx
  exact hval ▸ x.2

end OneRestrictScalars

section IsLocalization

variable {A K L : Type*} [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- If an `A`-subalgebra `S ⊆ L` spans `L` over the fraction field `K` of `A`, then `L` is the
localization of `S` at the nonzero elements `A⁰` of `A`. -/
theorem isLocalization_algebraMapSubmonoid_of_span_eq_top (S : Subalgebra A L)
    (hspan : Submodule.span K (S : Set L) = ⊤) :
    IsLocalization (Algebra.algebraMapSubmonoid S A⁰) L where
  map_units := by
    -- Step 1: nonzero elements of `A` map to units in the field `L`.
    rintro ⟨_, a, ha, rfl⟩
    have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
    have haK : algebraMap A K a ≠ 0 :=
      (IsFractionRing.injective A K).ne ha0 |>.trans_eq (map_zero _)
    have haL : algebraMap A L a ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply A K L]
      exact (algebraMap K L).injective.ne haK |>.trans_eq (map_zero _)
    exact IsUnit.mk0 _ (by simpa [_root_.Subalgebra.algebraMap_eq] using haL)
  surj x := by
    -- Step 2: clear denominators along `K`-span induction to put `t • x` into `S`.
    have hx : x ∈ Submodule.span K (S : Set L) := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact ⟨⟨⟨y, hy⟩, 1⟩, by simp [_root_.Subalgebra.algebraMap_eq]⟩
    · exact ⟨⟨0, 1⟩, by simp⟩
    · rintro y z - - ⟨⟨y', ⟨_, s, hs, rfl⟩⟩, hy⟩ ⟨⟨z', ⟨_, t, ht, rfl⟩⟩, hz⟩
      refine ⟨⟨t • y' + s • z', ⟨_, s * t, Submonoid.mul_mem _ hs ht, map_mul _ _ _⟩⟩, ?_⟩
      dsimp only at hy hz ⊢
      have hmul :
          (y + z) * (algebraMap S L (algebraMap A S s) * algebraMap S L (algebraMap A S t)) =
          algebraMap S L (t • y' + s • z') := by
        calc
          (y + z) * (algebraMap S L (algebraMap A S s) * algebraMap S L (algebraMap A S t))
            = y * algebraMap S L (algebraMap A S s) * algebraMap S L (algebraMap A S t) +
                z * algebraMap S L (algebraMap A S t) * algebraMap S L (algebraMap A S s) := by ring
          _ = algebraMap S L y' * algebraMap S L (algebraMap A S t) +
                algebraMap S L z' * algebraMap S L (algebraMap A S s) := by rw [hy, hz]
          _ = algebraMap S L (t • y' + s • z') := by
                simp [Algebra.smul_def, mul_comm]
      simpa [map_mul] using hmul
    · rintro c y - ⟨⟨y', ⟨_, s, hs, rfl⟩⟩, hy⟩
      obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective A⁰ c
      refine ⟨⟨r • y', ⟨_, (t : A) * s, Submonoid.mul_mem _ t.2 hs, map_mul _ _ _⟩⟩, ?_⟩
      dsimp only at hy ⊢
      have hmk :
          algebraMap K L (IsLocalization.mk' K r t) * algebraMap A L (t : A) =
            algebraMap A L r := by
        rw [IsScalarTower.algebraMap_apply A K L (t : A), ← map_mul, IsLocalization.mk'_spec,
          ← IsScalarTower.algebraMap_apply A K L]
      calc
        IsLocalization.mk' K r t • y *
            algebraMap S L (algebraMap A S (t : A) * algebraMap A S s)
          = (algebraMap K L (IsLocalization.mk' K r t) * algebraMap A L (t : A)) *
              (y * algebraMap S L (algebraMap A S s)) := by
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A S L]
                ring
        _ = algebraMap A L r * algebraMap S L y' := by rw [hmk, hy]
        _ = algebraMap S L (r • y') := by
              rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply A S L]
  exists_of_eq h := ⟨1, Subtype.ext (by simpa [_root_.Subalgebra.algebraMap_eq] using h)⟩

/-- Every element of a finite-rank `A`-free `A`-subalgebra `S ⊆ L` spanning `L` over `K` has
`(L / K)`-trace in `A`, so `S` lies in its trace-dual `A`-submodule inside `L`. -/
theorem toSubmodule_le_dualSubmodule_traceForm {ι : Type*} [Finite ι]
    (S : Subalgebra A L) (hspan : Submodule.span K (S : Set L) = ⊤) (sBasis : Basis ι A S) :
    S.toSubmodule ≤ (Algebra.traceForm K L).dualSubmodule S.toSubmodule := by
  let _ : IsLocalization (Algebra.algebraMapSubmonoid S A⁰) L :=
    isLocalization_algebraMapSubmonoid_of_span_eq_top S hspan
  have : Module.Free A S := Module.Free.of_basis sBasis
  have : Module.Finite A S := Module.Finite.of_basis sBasis
  intro x hx y hy
  change Algebra.trace K L (x * y) ∈ (1 : Submodule A K)
  have hxy : x * y = algebraMap S L (⟨x, hx⟩ * ⟨y, hy⟩) := rfl
  rw [hxy, Algebra.trace_localization A A⁰]
  exact Submodule.mem_one.mpr ⟨Algebra.trace A S (⟨x, hx⟩ * ⟨y, hy⟩), rfl⟩

/-- Induced `A`-basis on the embedded trace-dual `A`-submodule
`(Algebra.traceForm K L).dualSubmodule S.toSubmodule` inside `L`. -/
noncomputable def traceDualSubmoduleBasis {ι : Type*} [Finite ι] [DecidableEq ι]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (S : Subalgebra A L) (hspan : Submodule.span K (S : Set L) = ⊤) (sBasis : Basis ι A S) :
    Basis ι A ((Algebra.traceForm K L).dualSubmodule S.toSubmodule) :=
  let _ : IsLocalization (Algebra.algebraMapSubmonoid S A⁰) L :=
    isLocalization_algebraMapSubmonoid_of_span_eq_top S hspan
  (sBasis.traceDualIntegralBasis (K := K) (L := L)).map
    (LinearEquiv.ofEq _ _
      (congrArg (Algebra.traceForm K L).dualSubmodule
        (_root_.Subalgebra.restrictScalars_one A L S)))

/-- Explicit unfolding equation for `PaperLib.Subalgebra.traceDualSubmoduleBasis`. -/
theorem traceDualSubmoduleBasis_def {ι : Type*} [Finite ι] [DecidableEq ι]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (S : Subalgebra A L) (hspan : Submodule.span K (S : Set L) = ⊤) (sBasis : Basis ι A S) :
    traceDualSubmoduleBasis S hspan sBasis =
      let _ : IsLocalization (Algebra.algebraMapSubmonoid S A⁰) L :=
        isLocalization_algebraMapSubmonoid_of_span_eq_top S hspan
      (sBasis.traceDualIntegralBasis (K := K) (L := L)).map
        (LinearEquiv.ofEq _ _
          (congrArg (Algebra.traceForm K L).dualSubmodule
            (_root_.Subalgebra.restrictScalars_one A L S))) := by
  rfl

/-- The `i`-th coordinate of `x` in `PaperLib.Subalgebra.traceDualSubmoduleBasis S hspan sBasis`,
mapped into `K`, equals `Algebra.trace K L ((x : L) * (sBasis i : L))`. -/
@[simp, grind =]
theorem algebraMap_traceDualSubmoduleBasis_repr {ι : Type*} [Finite ι] [DecidableEq ι]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (S : Subalgebra A L) (hspan : Submodule.span K (S : Set L) = ⊤) (sBasis : Basis ι A S)
    (x : (Algebra.traceForm K L).dualSubmodule S.toSubmodule) (i : ι) :
    algebraMap A K ((traceDualSubmoduleBasis S hspan sBasis).repr x i) =
      Algebra.trace K L ((x : L) * (sBasis i : L)) := by
  let _ : IsLocalization (Algebra.algebraMapSubmonoid S A⁰) L :=
    isLocalization_algebraMapSubmonoid_of_span_eq_top S hspan
  let e := LinearEquiv.ofEq _ _
    (congrArg (Algebra.traceForm K L).dualSubmodule (_root_.Subalgebra.restrictScalars_one A L S))
  have h := sBasis.algebraMap_traceDualIntegralBasis_repr (K := K) (L := L) (e.symm x) i
  have hcoe : ((e.symm x : _) : L) = (x : L) := rfl
  have hmap : algebraMap S L (sBasis i) = (sBasis i : L) := rfl
  rw [hcoe, hmap] at h
  exact h

/-- **Chain of four `A`-submodules for an overorder inclusion `B ≤ C`.** Inside `L`, one has
`B ≤ C ≤ Cᵛ ≤ Bᵛ`. -/
theorem overorder_traceDual_chain {ι : Type*} [Finite ι]
    {B C : Subalgebra A L} (hle : B ≤ C) (hC : Submodule.span K (C : Set L) = ⊤)
    (c : Basis ι A C) :
    B.toSubmodule ≤ C.toSubmodule ∧
      C.toSubmodule ≤ (Algebra.traceForm K L).dualSubmodule C.toSubmodule ∧
      (Algebra.traceForm K L).dualSubmodule C.toSubmodule ≤
        (Algebra.traceForm K L).dualSubmodule B.toSubmodule :=
  ⟨_root_.Subalgebra.toSubmodule.monotone hle,
    toSubmodule_le_dualSubmodule_traceForm C hC c,
    LinearMap.BilinForm.dualSubmodule_anti (Algebra.traceForm K L)
      (_root_.Subalgebra.toSubmodule.monotone hle)⟩

/-- **Overorder discriminant transition formula.** For `A`-subalgebras `B ≤ C` of `L` spanning `L`
over `K` with `A`-bases `b : Basis ι A B` and `c : Basis ι A C`, the discriminant of `b` equals the
discriminant of `c` multiplied by the square of the transition determinant `det T_{B,C}`. -/
theorem discr_eq_det_toMatrix_sq_mul_discr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B C : Subalgebra A L} (hle : B ≤ C)
    (hB : Submodule.span K (B : Set L) = ⊤) (hC : Submodule.span K (C : Set L) = ⊤)
    (b : Basis ι A B) (c : Basis ι A C) :
    Algebra.discr A b =
      (LinearMap.toMatrix b c
        (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))).det ^ 2 *
        Algebra.discr A c := by
  let _ : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L :=
    isLocalization_algebraMapSubmonoid_of_span_eq_top B hB
  let _ : IsLocalization (Algebra.algebraMapSubmonoid C A⁰) L :=
    isLocalization_algebraMapSubmonoid_of_span_eq_top C hC
  have : Module.Free A B := Module.Free.of_basis b
  have : Module.Finite A B := Module.Finite.of_basis b
  have : Module.Free A C := Module.Free.of_basis c
  have : Module.Finite A C := Module.Finite.of_basis c
  let f := Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle)
  let T : Matrix ι ι A := LinearMap.toMatrix b c f
  have hfb (j : ι) : f (b j) = (⇑c ᵥ* T.map (algebraMap A C)) j := by
    have hrepr := (c.sum_repr (f (b j))).symm
    rw [hrepr, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.map_apply, Algebra.smul_def, mul_comm]
    congr 2
    exact (LinearMap.toMatrix_apply b c f i j).symm
  have hmat : Algebra.traceMatrix A b = Tᵀ * Algebra.traceMatrix A c * T := by
    rw [← Algebra.traceMatrix_of_matrix_vecMul c T]
    ext i j
    apply IsFractionRing.injective A K
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← hfb]
    rw [← Algebra.trace_localization A A⁰ (Rₘ := K) (Sₘ := L),
      ← Algebra.trace_localization A A⁰ (Rₘ := K) (Sₘ := L)]
    rfl
  rw [Algebra.discr_def, Algebra.discr_def, hmat, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  change (T.det * (Algebra.traceMatrix A c).det) * T.det =
    T.det ^ 2 * (Algebra.traceMatrix A c).det
  ring

end IsLocalization

section OverorderSeparable

variable {A K L ι : Type*} [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype ι] [DecidableEq ι]

/-- The transition matrix of `B ↪ C` with respect to `A`-bases `b` and `c` has nonzero determinant
in `A`. -/
theorem det_toMatrix_inclusion_ne_zero {B C : Subalgebra A L} (hle : B ≤ C)
    (hB : Submodule.span K (B : Set L) = ⊤) (hC : Submodule.span K (C : Set L) = ⊤)
    (b : Basis ι A B) (c : Basis ι A C) :
    (LinearMap.toMatrix b c
      (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))).det ≠ 0 := by
  let _ : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L :=
    isLocalization_algebraMapSubmonoid_of_span_eq_top B hB
  have hb0 : Algebra.discr A b ≠ 0 := b.discr_ne_zero_of_isSeparable (K := K) (L := L)
  rw [discr_eq_det_toMatrix_sq_mul_discr hle hB hC b c] at hb0
  exact pow_ne_zero_iff two_ne_zero |>.mp (left_ne_zero_of_mul hb0)

/-- **Dual basis transition matrix.** In the complementary-module `A`-bases `cᵛ` of `Cᵛ` and `bᵛ`
of `Bᵛ`, the matrix of the reverse inclusion `Cᵛ ↪ Bᵛ` is the transpose `T_{B,C}ᵀ` of the primal
transition matrix `T_{B,C}`. -/
theorem toMatrix_traceDualSubmodule_inclusion {B C : Subalgebra A L} (hle : B ≤ C)
    (hB : Submodule.span K (B : Set L) = ⊤) (hC : Submodule.span K (C : Set L) = ⊤)
    (b : Basis ι A B) (c : Basis ι A C) :
    LinearMap.toMatrix
      (traceDualSubmoduleBasis C hC c)
      (traceDualSubmoduleBasis B hB b)
      (Submodule.inclusion
        (LinearMap.BilinForm.dualSubmodule_anti (Algebra.traceForm K L)
          (_root_.Subalgebra.toSubmodule.monotone hle))) =
      (LinearMap.toMatrix b c
        (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle)))ᵀ := by
  ext i j
  apply IsFractionRing.injective A K
  rw [LinearMap.toMatrix_apply, algebraMap_traceDualSubmoduleBasis_repr, Matrix.transpose_apply]
  let f := Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle)
  have hbj : (b i : L) = ∑ k, LinearMap.toMatrix b c f k i • (c k : L) := by
    have hrepr := (c.sum_repr (f (b i))).symm
    have hval := congrArg (Submodule.subtype C.toSubmodule) hrepr
    rw [map_sum] at hval
    refine hval.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [map_smul, Submodule.coe_subtype, ← LinearMap.toMatrix_apply]
  change _ = algebraMap A K (LinearMap.toMatrix b c f j i)
  have hcoe : ((Submodule.inclusion
      (LinearMap.BilinForm.dualSubmodule_anti (Algebra.traceForm K L)
        (_root_.Subalgebra.toSubmodule.monotone hle))
      (traceDualSubmoduleBasis C hC c j) :
        (Algebra.traceForm K L).dualSubmodule B.toSubmodule) : L) =
      (traceDualSubmoduleBasis C hC c j : L) := rfl
  rw [hcoe, hbj, Finset.mul_sum, map_sum]
  have hsum :
      ∑ k, Algebra.trace K L
          ((traceDualSubmoduleBasis C hC c j : L) * (LinearMap.toMatrix b c f k i • (c k : L))) =
        ∑ k, algebraMap A K
          (LinearMap.toMatrix b c f k i *
            (traceDualSubmoduleBasis C hC c).repr (traceDualSubmoduleBasis C hC c j) k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, LinearMap.map_smul_of_tower, Algebra.smul_def, RingHom.map_mul,
      algebraMap_traceDualSubmoduleBasis_repr]
  rw [hsum, ← map_sum]
  congr 1
  simp [Basis.repr_self, Finsupp.single_apply]

/-- Over an integral domain `A` with fraction field `K`, the order of vanishing of `discr_A(b)`
equals the order of vanishing of `discr_A(c)` plus twice the order of vanishing of `det T_{B,C}`. -/
theorem ord_discr_eq_ord_discr_add_two_mul_ord_det {B C : Subalgebra A L} (hle : B ≤ C)
    (hB : Submodule.span K (B : Set L) = ⊤) (hC : Submodule.span K (C : Set L) = ⊤)
    (b : Basis ι A B) (c : Basis ι A C) :
    Ring.ord A (Algebra.discr A b) =
      Ring.ord A (Algebra.discr A c) +
        2 * Ring.ord A
          (LinearMap.toMatrix b c
            (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))).det := by
  let _ : IsLocalization (Algebra.algebraMapSubmonoid C A⁰) L :=
    isLocalization_algebraMapSubmonoid_of_span_eq_top C hC
  have hc0 : Algebra.discr A c ∈ A⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (c.discr_ne_zero_of_isSeparable (K := K) (L := L))
  have hdet0 :
      (LinearMap.toMatrix b c
        (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))).det ∈ A⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (det_toMatrix_inclusion_ne_zero hle hB hC b c)
  rw [discr_eq_det_toMatrix_sq_mul_discr hle hB hC b c, Ring.ord_mul A hc0,
    Ring.ord_pow hdet0 2, nsmul_eq_mul, Nat.cast_ofNat, add_comm]

end OverorderSeparable

/-! ### 2. Overorder Index Symmetry and Length Additivity over PIDs -/

section OverorderLengthMatrix

variable {A K L ι : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype ι] [DecidableEq ι]

private lemma length_quotient_range_eq_ord_det_toMatrix {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    (bM : Basis ι A M) (bN : Basis ι A N) (f : M →ₗ[A] N)
    (hdet : (LinearMap.toMatrix bM bN f).det ≠ 0) :
    Module.length A (N ⧸ LinearMap.range f) =
      Ring.ord A (LinearMap.toMatrix bM bN f).det := by
  have hcomp : bN.equivFun.toLinearMap ∘ₗ f =
      Matrix.mulVecLin (LinearMap.toMatrix bM bN f) ∘ₗ bM.equivFun.toLinearMap := by
    ext x : 1
    exact (LinearMap.toMatrix_mulVec_repr bM bN f x).symm
  have hrange : (LinearMap.range f).map bN.equivFun.toLinearMap =
      LinearMap.range (Matrix.mulVecLin (LinearMap.toMatrix bM bN f)) := by
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [(Submodule.Quotient.equiv _ _ bN.equivFun hrange).length_eq]
  exact Matrix.length_quotient_range_mulVecLin_eq_ord_det _ hdet

/-- Over a principal ideal domain `A`, the `A`-module length of the overorder quotient `C / B`
equals `Ring.ord A (det T_{B,C})`. -/
theorem length_overorder_quotient_eq_ord_det {B C : Subalgebra A L} (hle : B ≤ C)
    (hB : Submodule.span K (B : Set L) = ⊤) (hC : Submodule.span K (C : Set L) = ⊤)
    (b : Basis ι A B) (c : Basis ι A C) :
    Module.length A
        (C.toSubmodule ⧸
          LinearMap.range (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))) =
      Ring.ord A
        (LinearMap.toMatrix b c
          (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))).det :=
  length_quotient_range_eq_ord_det_toMatrix b c
    (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))
    (det_toMatrix_inclusion_ne_zero hle hB hC b c)

/-- Over a principal ideal domain `A`, the `A`-module length of the dual index quotient `Bᵛ / Cᵛ`
equals `Ring.ord A (det T_{B,C})`. -/
theorem length_traceDual_overorder_quotient_eq_ord_det {B C : Subalgebra A L} (hle : B ≤ C)
    (hB : Submodule.span K (B : Set L) = ⊤) (hC : Submodule.span K (C : Set L) = ⊤)
    (b : Basis ι A B) (c : Basis ι A C) :
    Module.length A
        ((Algebra.traceForm K L).dualSubmodule B.toSubmodule ⧸
          LinearMap.range (Submodule.inclusion
            (LinearMap.BilinForm.dualSubmodule_anti (Algebra.traceForm K L)
              (_root_.Subalgebra.toSubmodule.monotone hle)))) =
      Ring.ord A
        (LinearMap.toMatrix b c
          (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))).det := by
  have hmat := toMatrix_traceDualSubmodule_inclusion hle hB hC b c
  have hdet : (LinearMap.toMatrix (traceDualSubmoduleBasis C hC c) (traceDualSubmoduleBasis B hB b)
      (Submodule.inclusion
        (LinearMap.BilinForm.dualSubmodule_anti (Algebra.traceForm K L)
          (_root_.Subalgebra.toSubmodule.monotone hle)))).det ≠ 0 := by
    rw [hmat, Matrix.det_transpose]
    exact det_toMatrix_inclusion_ne_zero hle hB hC b c
  rw [length_quotient_range_eq_ord_det_toMatrix (traceDualSubmoduleBasis C hC c)
    (traceDualSubmoduleBasis B hB b) _ hdet, hmat, Matrix.det_transpose]

/-- For an `A`-subalgebra `S ⊆ L` spanning `L` over `K` with `A`-basis `sBasis`, the length of the
complementary-module quotient `Sᵛ / S` equals `Ring.ord A (Algebra.discr A sBasis)`. -/
theorem length_traceDual_subalgebra_quotient_eq_ord_discr {S : Subalgebra A L}
    (hS : Submodule.span K (S : Set L) = ⊤) (sBasis : Basis ι A S) :
    Module.length A
        ((Algebra.traceForm K L).dualSubmodule S.toSubmodule ⧸
          LinearMap.range
            (Submodule.inclusion (toSubmodule_le_dualSubmodule_traceForm S hS sBasis))) =
      Ring.ord A (Algebra.discr A sBasis) := by
  let _ : IsLocalization (Algebra.algebraMapSubmonoid S A⁰) L :=
    isLocalization_algebraMapSubmonoid_of_span_eq_top S hS
  let e := LinearEquiv.ofEq _ _
    (congrArg (Algebra.traceForm K L).dualSubmodule (_root_.Subalgebra.restrictScalars_one A L S))
  have he (z : S) :
      e (sBasis.algebraToTraceDual (K := K) (L := L) z) =
        Submodule.inclusion (toSubmodule_le_dualSubmodule_traceForm S hS sBasis) z := by
    apply Subtype.ext
    simp [e]
  have hrange :
      (LinearMap.range (sBasis.algebraToTraceDual (K := K) (L := L))).map e.toLinearMap =
        LinearMap.range
          (Submodule.inclusion (toSubmodule_le_dualSubmodule_traceForm S hS sBasis)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, (he z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨sBasis.algebraToTraceDual (K := K) (L := L) z, ⟨z, rfl⟩, he z⟩
  rw [← (Submodule.Quotient.equiv _ _ e hrange).length_eq]
  exact sBasis.length_traceDual_quotient_eq_ord_discr (K := K) (L := L)

/-- **Discriminant-order rigidity.** Over a principal ideal domain `A`, an `A`-subalgebra `B ≤ C`
equals `C` if and only if `Ring.ord A (Algebra.discr A b) = Ring.ord A (Algebra.discr A c)`. -/
theorem eq_iff_ord_discr_eq {B C : Subalgebra A L} (hle : B ≤ C)
    (hB : Submodule.span K (B : Set L) = ⊤) (hC : Submodule.span K (C : Set L) = ⊤)
    (b : Basis ι A B) (c : Basis ι A C) :
    B = C ↔ Ring.ord A (Algebra.discr A b) = Ring.ord A (Algebra.discr A c) := by
  let _ : IsLocalization (Algebra.algebraMapSubmonoid C A⁰) L :=
    isLocalization_algebraMapSubmonoid_of_span_eq_top C hC
  have hc_fin : Ring.ord A (Algebra.discr A c) ≠ ⊤ :=
    Ring.ord_ne_top
      (mem_nonZeroDivisors_iff_ne_zero.mpr (c.discr_ne_zero_of_isSeparable (K := K) (L := L)))
  rw [eq_iff_length_overorder_quotient_eq_zero hle,
    length_overorder_quotient_eq_ord_det hle hB hC b c,
    ord_discr_eq_ord_discr_add_two_mul_ord_det hle hB hC b c]
  generalize hm : Ring.ord A (Algebra.discr A c) = m at hc_fin ⊢
  generalize Ring.ord A
    (LinearMap.toMatrix b c
      (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))).det = k
  cases m with
  | top => exact absurd rfl hc_fin
  | coe m₀ =>
    cases k with
    | top => simp
    | coe k₀ =>
      norm_cast
      omega

end OverorderLengthMatrix

section OverorderLengthFinite

variable {A K L ι : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [Finite ι]

/-- **Self-dual overorder index symmetry.** Over a principal ideal domain `A`, the primal index
quotient `C / B` and the dual index quotient `Bᵛ / Cᵛ` have equal `A`-module lengths. -/
theorem length_overorder_quotient_eq_length_traceDual_quotient {B C : Subalgebra A L}
    (hle : B ≤ C) (hB : Submodule.span K (B : Set L) = ⊤) (hC : Submodule.span K (C : Set L) = ⊤)
    (b : Basis ι A B) (c : Basis ι A C) :
    Module.length A
        (C.toSubmodule ⧸
          LinearMap.range (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))) =
      Module.length A
        ((Algebra.traceForm K L).dualSubmodule B.toSubmodule ⧸
          LinearMap.range (Submodule.inclusion
            (LinearMap.BilinForm.dualSubmodule_anti (Algebra.traceForm K L)
              (_root_.Subalgebra.toSubmodule.monotone hle)))) := by
  classical
  let _ := Fintype.ofFinite ι
  exact (length_overorder_quotient_eq_ord_det hle hB hC b c).trans
    (length_traceDual_overorder_quotient_eq_ord_det hle hB hC b c).symm

/-- Over a principal ideal domain `A`, the overorder quotient `C / B` has finite `A`-module
length (`≠ ⊤`). -/
theorem length_overorder_quotient_ne_top {B C : Subalgebra A L} (hle : B ≤ C)
    (hB : Submodule.span K (B : Set L) = ⊤) (hC : Submodule.span K (C : Set L) = ⊤)
    (b : Basis ι A B) (c : Basis ι A C) :
    Module.length A
        (C.toSubmodule ⧸
          LinearMap.range (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))) ≠
      ⊤ := by
  classical
  let _ := Fintype.ofFinite ι
  rw [length_overorder_quotient_eq_ord_det hle hB hC b c]
  exact Ring.ord_ne_top
    (mem_nonZeroDivisors_iff_ne_zero.mpr (det_toMatrix_inclusion_ne_zero hle hB hC b c))

/-- Over a principal ideal domain `A`, the dual overorder quotient `Bᵛ / Cᵛ` has finite `A`-module
length (`≠ ⊤`). -/
theorem length_traceDual_overorder_quotient_ne_top {B C : Subalgebra A L} (hle : B ≤ C)
    (hB : Submodule.span K (B : Set L) = ⊤) (hC : Submodule.span K (C : Set L) = ⊤)
    (b : Basis ι A B) (c : Basis ι A C) :
    Module.length A
        ((Algebra.traceForm K L).dualSubmodule B.toSubmodule ⧸
          LinearMap.range (Submodule.inclusion
            (LinearMap.BilinForm.dualSubmodule_anti (Algebra.traceForm K L)
              (_root_.Subalgebra.toSubmodule.monotone hle)))) ≠
      ⊤ := by
  rw [← length_overorder_quotient_eq_length_traceDual_quotient hle hB hC b c]
  exact length_overorder_quotient_ne_top hle hB hC b c

/-- **Quadratic length-additivity formula.** Over a principal ideal domain `A`, for finite free
`A`-subalgebras `B ≤ C ⊆ L` spanning `L` over `K`, one has
`length_A(Bᵛ / B) = length_A(Cᵛ / C) + 2 * length_A(C / B)`. -/
theorem length_traceDual_quotient_eq_add_two_mul_length {B C : Subalgebra A L} (hle : B ≤ C)
    (hB : Submodule.span K (B : Set L) = ⊤) (hC : Submodule.span K (C : Set L) = ⊤)
    (b : Basis ι A B) (c : Basis ι A C) :
    Module.length A
        ((Algebra.traceForm K L).dualSubmodule B.toSubmodule ⧸
          LinearMap.range
            (Submodule.inclusion (toSubmodule_le_dualSubmodule_traceForm B hB b))) =
      Module.length A
          ((Algebra.traceForm K L).dualSubmodule C.toSubmodule ⧸
            LinearMap.range
              (Submodule.inclusion (toSubmodule_le_dualSubmodule_traceForm C hC c))) +
        2 * Module.length A
          (C.toSubmodule ⧸
            LinearMap.range
              (Submodule.inclusion (_root_.Subalgebra.toSubmodule.monotone hle))) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [length_traceDual_subalgebra_quotient_eq_ord_discr hB b,
    length_traceDual_subalgebra_quotient_eq_ord_discr hC c,
    length_overorder_quotient_eq_ord_det hle hB hC b c,
    ord_discr_eq_ord_discr_add_two_mul_ord_det hle hB hC b c]

end OverorderLengthFinite

end Subalgebra

/-! ### 3. Concrete Non-Maximal Gaussian Order Witness -/

namespace QuadraticAlgebra

private def gaussianHom : QuadraticAlgebra ℤ (-1) 0 →ₐ[ℤ] QuadraticAlgebra ℚ (-1) 0 :=
  _root_.QuadraticAlgebra.lift ⟨ω, by ext <;> simp⟩

private theorem gaussianHom_injective : Function.Injective gaussianHom := by
  rw [gaussianHom, _root_.QuadraticAlgebra.lift_injective_iff, LinearIndependent.pair_iff]
  intro s t hst
  have hre : (s : ℚ) = 0 := by simpa using congrArg _root_.QuadraticAlgebra.re hst
  have him : (t : ℚ) = 0 := by simpa using congrArg _root_.QuadraticAlgebra.im hst
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

/-- The maximal Gaussian integer order `ℤ[i] ⊆ ℚ(i)` (`QuadraticAlgebra ℚ (-1) 0`), defined as the
`ℤ`-subalgebra generated by `ω`. -/
def gaussianOrder : _root_.Subalgebra ℤ (QuadraticAlgebra ℚ (-1) 0) :=
  Algebra.adjoin ℤ {(ω : QuadraticAlgebra ℚ (-1) 0)}

/-- Explicit unfolding equation for `PaperLib.QuadraticAlgebra.gaussianOrder`. -/
theorem gaussianOrder_def :
    gaussianOrder = Algebra.adjoin ℤ {(ω : QuadraticAlgebra ℚ (-1) 0)} := by
  rfl

private theorem range_gaussianHom : gaussianHom.range = gaussianOrder := by
  rw [gaussianHom, _root_.QuadraticAlgebra.range_lift, gaussianOrder_def]

/-- An element `z` of `ℚ(i)` belongs to `PaperLib.QuadraticAlgebra.gaussianOrder` (`ℤ[i]`) if and
only if both its real and imaginary parts are integers. -/
theorem mem_gaussianOrder_iff {z : QuadraticAlgebra ℚ (-1) 0} :
    z ∈ gaussianOrder ↔ (∃ a : ℤ, (a : ℚ) = z.re) ∧ (∃ b : ℤ, (b : ℚ) = z.im) := by
  rw [← range_gaussianHom, AlgHom.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x.re, by simp [← hx, gaussianHom]⟩,
    ⟨x.im, by simp [← hx, gaussianHom]⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨⟨a, b⟩, ?_⟩⟩
  ext <;> simp [gaussianHom, ha, hb]

/-- The `ℤ`-algebra equivalence `QuadraticAlgebra ℤ (-1) 0 ≃ₐ[ℤ] gaussianOrder` sending `ω` to `i`.
-/
noncomputable def gaussianOrderAlgEquiv : QuadraticAlgebra ℤ (-1) 0 ≃ₐ[ℤ] gaussianOrder :=
  (AlgEquiv.ofInjective gaussianHom gaussianHom_injective).trans
    (_root_.Subalgebra.equivOfEq _ _ range_gaussianHom)

/-- Coercing `gaussianOrderAlgEquiv x` to `ℚ(i)` yields `x.re • 1 + x.im • ω`. -/
@[simp]
theorem coe_gaussianOrderAlgEquiv_apply (x : QuadraticAlgebra ℤ (-1) 0) :
    (gaussianOrderAlgEquiv x : QuadraticAlgebra ℚ (-1) 0) = x.re • 1 + x.im • ω := by
  rfl

/-- The real part of `gaussianOrderAlgEquiv.symm z`, cast to `ℚ`, equals the real part of `z`. -/
@[simp]
theorem re_gaussianOrderAlgEquiv_symm_apply (z : gaussianOrder) :
    ((gaussianOrderAlgEquiv.symm z).re : ℚ) = (z : QuadraticAlgebra ℚ (-1) 0).re := by
  have h : (gaussianOrderAlgEquiv (gaussianOrderAlgEquiv.symm z) :
      QuadraticAlgebra ℚ (-1) 0).re = (z : QuadraticAlgebra ℚ (-1) 0).re :=
    congrArg (fun w : gaussianOrder ↦ (w : QuadraticAlgebra ℚ (-1) 0).re)
      (gaussianOrderAlgEquiv.apply_symm_apply z)
  rw [coe_gaussianOrderAlgEquiv_apply] at h
  simpa using h

/-- The imaginary part of `gaussianOrderAlgEquiv.symm z`, cast to `ℚ`, equals the imaginary part
of `z`. -/
@[simp]
theorem im_gaussianOrderAlgEquiv_symm_apply (z : gaussianOrder) :
    ((gaussianOrderAlgEquiv.symm z).im : ℚ) = (z : QuadraticAlgebra ℚ (-1) 0).im := by
  have h : (gaussianOrderAlgEquiv (gaussianOrderAlgEquiv.symm z) :
      QuadraticAlgebra ℚ (-1) 0).im = (z : QuadraticAlgebra ℚ (-1) 0).im :=
    congrArg (fun w : gaussianOrder ↦ (w : QuadraticAlgebra ℚ (-1) 0).im)
      (gaussianOrderAlgEquiv.apply_symm_apply z)
  rw [coe_gaussianOrderAlgEquiv_apply] at h
  simpa using h

/-- Canonical `Fin 2` `ℤ`-basis `(1, i)` of `PaperLib.QuadraticAlgebra.gaussianOrder` (`ℤ[i]`). -/
noncomputable def gaussianOrderBasis : Basis (Fin 2) ℤ gaussianOrder :=
  (_root_.QuadraticAlgebra.basis (-1 : ℤ) 0).map gaussianOrderAlgEquiv.toLinearEquiv

/-- Explicit unfolding equation for `PaperLib.QuadraticAlgebra.gaussianOrderBasis`. -/
theorem gaussianOrderBasis_def :
    gaussianOrderBasis =
      (_root_.QuadraticAlgebra.basis (-1 : ℤ) 0).map gaussianOrderAlgEquiv.toLinearEquiv := by
  rfl

/-- The zeroth basis vector of `PaperLib.QuadraticAlgebra.gaussianOrderBasis` coerces to `1` in
`ℚ(i)`. -/
@[simp]
theorem coe_gaussianOrderBasis_zero :
    (gaussianOrderBasis 0 : QuadraticAlgebra ℚ (-1) 0) = 1 := by
  change gaussianHom (_root_.QuadraticAlgebra.basis (-1 : ℤ) 0 0) = 1
  simp [gaussianHom]

/-- The first basis vector of `PaperLib.QuadraticAlgebra.gaussianOrderBasis` coerces to `ω` in
`ℚ(i)`. -/
@[simp]
theorem coe_gaussianOrderBasis_one :
    (gaussianOrderBasis 1 : QuadraticAlgebra ℚ (-1) 0) = ω := by
  change gaussianHom (_root_.QuadraticAlgebra.basis (-1 : ℤ) 0 1) = ω
  simp [gaussianHom]

private def gaussianConductorThreeHom :
    QuadraticAlgebra ℤ (-9) 0 →ₐ[ℤ] QuadraticAlgebra ℚ (-1) 0 :=
  _root_.QuadraticAlgebra.lift ⟨(3 : ℚ) • ω, by ext <;> norm_num⟩

private theorem gaussianConductorThreeHom_injective :
    Function.Injective gaussianConductorThreeHom := by
  rw [gaussianConductorThreeHom, _root_.QuadraticAlgebra.lift_injective_iff,
    LinearIndependent.pair_iff]
  intro s t hst
  have hre : (s : ℚ) = 0 := by simpa using congrArg _root_.QuadraticAlgebra.re hst
  have him : (t : ℚ) * 3 = 0 := by simpa using congrArg _root_.QuadraticAlgebra.im hst
  have ht0 : (t : ℚ) = 0 := by linarith
  exact ⟨by exact_mod_cast hre, by exact_mod_cast ht0⟩

/-- The non-maximal suborder `ℤ[3i] = ℤ ⊕ 3ℤ i ⊆ ℚ(i)` of conductor `3` inside `ℤ[i]`. -/
def gaussianConductorThreeOrder : _root_.Subalgebra ℤ (QuadraticAlgebra ℚ (-1) 0) :=
  Algebra.adjoin ℤ {((3 : ℚ) • ω : QuadraticAlgebra ℚ (-1) 0)}

/-- Explicit unfolding equation for `PaperLib.QuadraticAlgebra.gaussianConductorThreeOrder`. -/
theorem gaussianConductorThreeOrder_def :
    gaussianConductorThreeOrder = Algebra.adjoin ℤ {((3 : ℚ) • ω : QuadraticAlgebra ℚ (-1) 0)} := by
  rfl

private theorem range_gaussianConductorThreeHom :
    gaussianConductorThreeHom.range = gaussianConductorThreeOrder := by
  rw [gaussianConductorThreeHom, _root_.QuadraticAlgebra.range_lift,
    gaussianConductorThreeOrder_def]

/-- An element `z` of `ℚ(i)` belongs to `PaperLib.QuadraticAlgebra.gaussianConductorThreeOrder`
(`ℤ[3i]`) if and only if its real part is an integer and its imaginary part is an integer multiple
of `3`. -/
theorem mem_gaussianConductorThreeOrder_iff {z : QuadraticAlgebra ℚ (-1) 0} :
    z ∈ gaussianConductorThreeOrder ↔
      (∃ a : ℤ, (a : ℚ) = z.re) ∧ (∃ b : ℤ, ((3 * b : ℤ) : ℚ) = z.im) := by
  rw [← range_gaussianConductorThreeHom, AlgHom.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x.re, by simp [← hx, gaussianConductorThreeHom]⟩,
    ⟨x.im, by push_cast; simp [← hx, gaussianConductorThreeHom, mul_comm]⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨⟨a, b⟩, ?_⟩⟩
  ext
  · simp [gaussianConductorThreeHom, ha]
  · push_cast at hb
    simp [gaussianConductorThreeHom, ← hb, mul_comm]

/-- The `ℤ`-algebra equivalence `QuadraticAlgebra ℤ (-9) 0 ≃ₐ[ℤ] gaussianConductorThreeOrder`
sending `ω` to `3i`. -/
noncomputable def gaussianConductorThreeOrderAlgEquiv :
    QuadraticAlgebra ℤ (-9) 0 ≃ₐ[ℤ] gaussianConductorThreeOrder :=
  (AlgEquiv.ofInjective gaussianConductorThreeHom gaussianConductorThreeHom_injective).trans
    (_root_.Subalgebra.equivOfEq _ _ range_gaussianConductorThreeHom)

/-- Coercing `gaussianConductorThreeOrderAlgEquiv x` to `ℚ(i)` yields
`x.re • 1 + x.im • ((3 : ℚ) • ω)`. -/
@[simp]
theorem coe_gaussianConductorThreeOrderAlgEquiv_apply (x : QuadraticAlgebra ℤ (-9) 0) :
    (gaussianConductorThreeOrderAlgEquiv x : QuadraticAlgebra ℚ (-1) 0) =
      x.re • 1 + x.im • ((3 : ℚ) • ω) := by
  rfl

/-- The real part of `gaussianConductorThreeOrderAlgEquiv.symm z`, cast to `ℚ`, equals the real
part of `z`. -/
@[simp]
theorem re_gaussianConductorThreeOrderAlgEquiv_symm_apply (z : gaussianConductorThreeOrder) :
    ((gaussianConductorThreeOrderAlgEquiv.symm z).re : ℚ) = (z : QuadraticAlgebra ℚ (-1) 0).re := by
  have h : (gaussianConductorThreeOrderAlgEquiv (gaussianConductorThreeOrderAlgEquiv.symm z) :
      QuadraticAlgebra ℚ (-1) 0).re = (z : QuadraticAlgebra ℚ (-1) 0).re :=
    congrArg (fun w : gaussianConductorThreeOrder ↦ (w : QuadraticAlgebra ℚ (-1) 0).re)
      (gaussianConductorThreeOrderAlgEquiv.apply_symm_apply z)
  rw [coe_gaussianConductorThreeOrderAlgEquiv_apply] at h
  simpa using h

/-- Three times the imaginary part of `gaussianConductorThreeOrderAlgEquiv.symm z`, cast to `ℚ`,
equals the imaginary part of `z`. -/
@[simp]
theorem im_gaussianConductorThreeOrderAlgEquiv_symm_apply (z : gaussianConductorThreeOrder) :
    3 * ((gaussianConductorThreeOrderAlgEquiv.symm z).im : ℚ) =
      (z : QuadraticAlgebra ℚ (-1) 0).im := by
  have h : (gaussianConductorThreeOrderAlgEquiv (gaussianConductorThreeOrderAlgEquiv.symm z) :
      QuadraticAlgebra ℚ (-1) 0).im = (z : QuadraticAlgebra ℚ (-1) 0).im :=
    congrArg (fun w : gaussianConductorThreeOrder ↦ (w : QuadraticAlgebra ℚ (-1) 0).im)
      (gaussianConductorThreeOrderAlgEquiv.apply_symm_apply z)
  rw [coe_gaussianConductorThreeOrderAlgEquiv_apply] at h
  simpa [mul_comm] using h

/-- Canonical `Fin 2` `ℤ`-basis `(1, 3i)` of
`PaperLib.QuadraticAlgebra.gaussianConductorThreeOrder` (`ℤ[3i]`). -/
noncomputable def gaussianConductorThreeOrderBasis :
    Basis (Fin 2) ℤ gaussianConductorThreeOrder :=
  (_root_.QuadraticAlgebra.basis (-9 : ℤ) 0).map
    gaussianConductorThreeOrderAlgEquiv.toLinearEquiv

/-- Explicit unfolding equation for
`PaperLib.QuadraticAlgebra.gaussianConductorThreeOrderBasis`. -/
theorem gaussianConductorThreeOrderBasis_def :
    gaussianConductorThreeOrderBasis =
      (_root_.QuadraticAlgebra.basis (-9 : ℤ) 0).map
        gaussianConductorThreeOrderAlgEquiv.toLinearEquiv := by
  rfl

/-- The zeroth basis vector of `PaperLib.QuadraticAlgebra.gaussianConductorThreeOrderBasis` coerces
to `1` in `ℚ(i)`. -/
@[simp]
theorem coe_gaussianConductorThreeOrderBasis_zero :
    (gaussianConductorThreeOrderBasis 0 : QuadraticAlgebra ℚ (-1) 0) = 1 := by
  change gaussianConductorThreeHom (_root_.QuadraticAlgebra.basis (-9 : ℤ) 0 0) = 1
  simp [gaussianConductorThreeHom]

/-- The first basis vector of `PaperLib.QuadraticAlgebra.gaussianConductorThreeOrderBasis` coerces
to `(3 : ℚ) • ω` in `ℚ(i)`. -/
@[simp]
theorem coe_gaussianConductorThreeOrderBasis_one :
    (gaussianConductorThreeOrderBasis 1 : QuadraticAlgebra ℚ (-1) 0) = (3 : ℚ) • ω := by
  change gaussianConductorThreeHom (_root_.QuadraticAlgebra.basis (-9 : ℤ) 0 1) = (3 : ℚ) • ω
  simp [gaussianConductorThreeHom]

/-- `ℤ[3i]` is contained in `ℤ[i]` as a `ℤ`-subalgebra of `ℚ(i)`. -/
theorem gaussianConductorThreeOrder_le_gaussianOrder :
    gaussianConductorThreeOrder ≤ gaussianOrder := by
  intro z hz
  obtain ⟨ha, ⟨b, hb⟩⟩ := mem_gaussianConductorThreeOrder_iff.mp hz
  exact mem_gaussianOrder_iff.mpr ⟨ha, ⟨3 * b, hb⟩⟩

/-- Strict inclusion `ℤ[3i] < ℤ[i]` inside `ℚ(i)`. -/
theorem gaussianConductorThreeOrder_lt_gaussianOrder :
    gaussianConductorThreeOrder < gaussianOrder := by
  refine lt_of_le_not_ge gaussianConductorThreeOrder_le_gaussianOrder fun hge ↦ ?_
  have hω : (ω : QuadraticAlgebra ℚ (-1) 0) ∈ gaussianConductorThreeOrder :=
    hge (mem_gaussianOrder_iff.mpr ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩)
  obtain ⟨_, ⟨b, hb⟩⟩ := mem_gaussianConductorThreeOrder_iff.mp hω
  rw [im_omega] at hb
  have hb1 : 3 * b = 1 := by exact_mod_cast hb
  omega

/-- The Gaussian integer order `ℤ[i]` spans `ℚ(i)` over `ℚ`. -/
theorem span_gaussianOrder_eq_top :
    Submodule.span ℚ (gaussianOrder : Set (QuadraticAlgebra ℚ (-1) 0)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  rw [← _root_.QuadraticAlgebra.re_smul_add_im_smul z]
  exact add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span (one_mem gaussianOrder)))
    (Submodule.smul_mem _ _ (Submodule.subset_span
      (mem_gaussianOrder_iff.mpr ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩)))

/-- The conductor-`3` suborder `ℤ[3i]` spans `ℚ(i)` over `ℚ`. -/
theorem span_gaussianConductorThreeOrder_eq_top :
    Submodule.span ℚ (gaussianConductorThreeOrder : Set (QuadraticAlgebra ℚ (-1) 0)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : z = z.re • 1 + (z.im / 3) • ((3 : ℚ) • ω) := by
    ext
    · simp
    · simp
  rw [hz]
  exact add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span (one_mem gaussianConductorThreeOrder)))
    (Submodule.smul_mem _ _ (Submodule.subset_span
      (mem_gaussianConductorThreeOrder_iff.mpr ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩)))

/-- In the bases `(1, 3i)` of `ℤ[3i]` and `(1, i)` of `ℤ[i]`, the transition matrix of the
inclusion `ℤ[3i] ↪ ℤ[i]` has diagonal entries `1, 3` and off-diagonal entries `0`. -/
theorem toMatrix_gaussianConductorThreeOrder_inclusion :
    LinearMap.toMatrix gaussianConductorThreeOrderBasis gaussianOrderBasis
      (Submodule.inclusion
        (_root_.Subalgebra.toSubmodule.monotone gaussianConductorThreeOrder_le_gaussianOrder)) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else 3) := by
  let f := Submodule.inclusion
    (_root_.Subalgebra.toSubmodule.monotone gaussianConductorThreeOrder_le_gaussianOrder)
  have hf0 : f (gaussianConductorThreeOrderBasis 0) = gaussianOrderBasis 0 := by
    apply Subtype.ext
    change (gaussianConductorThreeOrderBasis 0 : QuadraticAlgebra ℚ (-1) 0) =
      (gaussianOrderBasis 0 : QuadraticAlgebra ℚ (-1) 0)
    rw [coe_gaussianConductorThreeOrderBasis_zero, coe_gaussianOrderBasis_zero]
  have hf1 : f (gaussianConductorThreeOrderBasis 1) = (3 : ℤ) • gaussianOrderBasis 1 := by
    apply Subtype.ext
    change (gaussianConductorThreeOrderBasis 1 : QuadraticAlgebra ℚ (-1) 0) =
      ((3 : ℤ) • (gaussianOrderBasis 1 : QuadraticAlgebra ℚ (-1) 0))
    rw [coe_gaussianConductorThreeOrderBasis_one, coe_gaussianOrderBasis_one]
    ext <;> simp
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases j
  · change (gaussianOrderBasis.repr (f (gaussianConductorThreeOrderBasis 0))) i =
      Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (1 : ℤ) else 3) i 0
    rw [hf0, Basis.repr_self]
    fin_cases i <;> simp
  · change (gaussianOrderBasis.repr (f (gaussianConductorThreeOrderBasis 1))) i =
      Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (1 : ℤ) else 3) i 1
    rw [hf1, LinearEquiv.map_smul, Basis.repr_self]
    fin_cases i <;> simp

/-- The transition determinant of `ℤ[3i] ↪ ℤ[i]` in the bases `(1, 3i)` and `(1, i)` equals `3`. -/
@[simp]
theorem det_toMatrix_gaussianConductorThreeOrder_inclusion :
    (LinearMap.toMatrix gaussianConductorThreeOrderBasis gaussianOrderBasis
      (Submodule.inclusion
        (_root_.Subalgebra.toSubmodule.monotone
          gaussianConductorThreeOrder_le_gaussianOrder))).det =
      3 := by
  rw [toMatrix_gaussianConductorThreeOrder_inclusion, Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num

/-- The discriminant of the Gaussian integer basis `(1, i)` of `ℤ[i]` over `ℤ` is `-4`. -/
@[simp]
theorem discr_gaussianOrderBasis :
    Algebra.discr ℤ gaussianOrderBasis = -4 := by
  have h : Algebra.discr ℤ gaussianOrderBasis =
      Algebra.discr ℤ (_root_.QuadraticAlgebra.basis (-1 : ℤ) 0) := by
    rw [Algebra.discr_eq_discr_of_algEquiv (_root_.QuadraticAlgebra.basis (-1 : ℤ) 0)
      gaussianOrderAlgEquiv]
    rfl
  rw [h, Algebra.discr_quadraticAlgebra, _root_.QuadraticAlgebra.discr_def]
  norm_num

/-- The discriminant of the basis `(1, 3i)` of `ℤ[3i]` over `ℤ` is `-36`. -/
@[simp]
theorem discr_gaussianConductorThreeOrderBasis :
    Algebra.discr ℤ gaussianConductorThreeOrderBasis = -36 := by
  have h : Algebra.discr ℤ gaussianConductorThreeOrderBasis =
      Algebra.discr ℤ (_root_.QuadraticAlgebra.basis (-9 : ℤ) 0) := by
    rw [Algebra.discr_eq_discr_of_algEquiv (_root_.QuadraticAlgebra.basis (-9 : ℤ) 0)
      gaussianConductorThreeOrderAlgEquiv]
    rfl
  rw [h, Algebra.discr_quadraticAlgebra, _root_.QuadraticAlgebra.discr_def]
  norm_num

/-- Over `ℤ`, the order of vanishing `Ring.ord ℤ (Algebra.discr ℤ gaussianOrderBasis)` equals `2`.
-/
theorem ord_discr_gaussianOrderBasis :
    Ring.ord ℤ (Algebra.discr ℤ gaussianOrderBasis) = 2 := by
  rw [discr_gaussianOrderBasis]
  have h4 : (-4 : ℤ) = -((2 : ℤ) ^ 2) := by norm_num
  have h2 : (2 : ℤ) ∈ ℤ⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr (by decide)
  rw [h4, Ring.ord_neg, Ring.ord_pow h2 2, Ring.ord_of_irreducible Int.prime_two.irreducible]
  rfl

/-- Over `ℤ`, the order of vanishing `Ring.ord ℤ (Algebra.discr ℤ gaussianConductorThreeOrderBasis)`
equals `4`. -/
theorem ord_discr_gaussianConductorThreeOrderBasis :
    Ring.ord ℤ (Algebra.discr ℤ gaussianConductorThreeOrderBasis) = 4 := by
  rw [discr_gaussianConductorThreeOrderBasis]
  have h36 : (-36 : ℤ) = -((2 : ℤ) ^ 2 * (3 : ℤ) ^ 2) := by norm_num
  have h2 : (2 : ℤ) ∈ ℤ⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr (by decide)
  have h3 : (3 : ℤ) ∈ ℤ⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr (by decide)
  have h3sq : (3 : ℤ) ^ 2 ∈ ℤ⁰ := Submonoid.pow_mem _ h3 2
  rw [h36, Ring.ord_neg, Ring.ord_mul ℤ h3sq, Ring.ord_pow h2 2, Ring.ord_pow h3 2,
    Ring.ord_of_irreducible Int.prime_two.irreducible,
    Ring.ord_of_irreducible Int.prime_three.irreducible]
  rfl

/-- The index quotient `ℤ[i] / ℤ[3i]` has `ℤ`-module length `1`. -/
theorem length_gaussianOrder_quotient_gaussianConductorThreeOrder :
    Module.length ℤ
        (gaussianOrder.toSubmodule ⧸
          LinearMap.range
            (Submodule.inclusion
              (_root_.Subalgebra.toSubmodule.monotone
                gaussianConductorThreeOrder_le_gaussianOrder))) =
      1 := by
  rw [Subalgebra.length_overorder_quotient_eq_ord_det
    gaussianConductorThreeOrder_le_gaussianOrder
    span_gaussianConductorThreeOrder_eq_top span_gaussianOrder_eq_top
    gaussianConductorThreeOrderBasis gaussianOrderBasis,
    det_toMatrix_gaussianConductorThreeOrder_inclusion,
    Ring.ord_of_irreducible Int.prime_three.irreducible]

/-- The dual index quotient `ℤ[3i]ᵛ / ℤ[i]ᵛ` inside `ℚ(i)` also has `ℤ`-module length `1`. -/
theorem length_traceDual_gaussianConductorThreeOrder_quotient_gaussianOrder :
    Module.length ℤ
        ((Algebra.traceForm ℚ (QuadraticAlgebra ℚ (-1) 0)).dualSubmodule
            gaussianConductorThreeOrder.toSubmodule ⧸
          LinearMap.range
            (Submodule.inclusion
              (LinearMap.BilinForm.dualSubmodule_anti
                (Algebra.traceForm ℚ (QuadraticAlgebra ℚ (-1) 0))
                (_root_.Subalgebra.toSubmodule.monotone
                  gaussianConductorThreeOrder_le_gaussianOrder)))) =
      1 := by
  rw [← Subalgebra.length_overorder_quotient_eq_length_traceDual_quotient
    gaussianConductorThreeOrder_le_gaussianOrder
    span_gaussianConductorThreeOrder_eq_top span_gaussianOrder_eq_top
    gaussianConductorThreeOrderBasis gaussianOrderBasis,
    length_gaussianOrder_quotient_gaussianConductorThreeOrder]

/-- The complementary-module cokernel `ℤ[i]ᵛ / ℤ[i]` has `ℤ`-module length `2`. -/
theorem length_traceDual_gaussianOrder_quotient :
    Module.length ℤ
        ((Algebra.traceForm ℚ (QuadraticAlgebra ℚ (-1) 0)).dualSubmodule
            gaussianOrder.toSubmodule ⧸
          LinearMap.range
            (Submodule.inclusion
              (Subalgebra.toSubmodule_le_dualSubmodule_traceForm gaussianOrder
                span_gaussianOrder_eq_top gaussianOrderBasis))) =
      2 := by
  rw [Subalgebra.length_traceDual_subalgebra_quotient_eq_ord_discr
    span_gaussianOrder_eq_top gaussianOrderBasis, ord_discr_gaussianOrderBasis]

/-- The complementary-module cokernel `ℤ[3i]ᵛ / ℤ[3i]` has `ℤ`-module length `4 = 2 + 2 * 1`. -/
theorem length_traceDual_gaussianConductorThreeOrder_quotient :
    Module.length ℤ
        ((Algebra.traceForm ℚ (QuadraticAlgebra ℚ (-1) 0)).dualSubmodule
            gaussianConductorThreeOrder.toSubmodule ⧸
          LinearMap.range
            (Submodule.inclusion
              (Subalgebra.toSubmodule_le_dualSubmodule_traceForm gaussianConductorThreeOrder
                span_gaussianConductorThreeOrder_eq_top gaussianConductorThreeOrderBasis))) =
      4 := by
  rw [Subalgebra.length_traceDual_subalgebra_quotient_eq_ord_discr
    span_gaussianConductorThreeOrder_eq_top gaussianConductorThreeOrderBasis,
    ord_discr_gaussianConductorThreeOrderBasis]

end QuadraticAlgebra

end PaperLib
