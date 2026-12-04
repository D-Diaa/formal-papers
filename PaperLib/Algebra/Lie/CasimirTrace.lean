/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Casimir
public import TauCeti.Algebra.Lie.Killing.BaseChange
public import TauCeti.Algebra.Lie.Sl2.Killing

import Mathlib.Algebra.Lie.CartanExists
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Lie.BaseChange.Perfect
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.HighestWeight.Existence
import TauCeti.Algebra.Lie.HighestWeight.Separation
import TauCeti.Algebra.Lie.HighestWeight.Trivial
import TauCeti.Algebra.Lie.Killing.Perfect

/-!
# Bracket Expansion and Trace Positivity of the Quadratic Casimir Element

Let `L` be a finite-dimensional Lie algebra with nondegenerate Killing form
(`[LieAlgebra.IsKilling K L]`) over a field `K`. This module develops three reusable structural
results for the quadratic Casimir element `TauCeti.casimirElement K L` in the universal enveloping
algebra `UniversalEnvelopingAlgebra K L`:

1. **Bracket expansion** (`LieAlgebra.exists_casimirElement_eq_sum_mul_lie`): because `L` is perfect
   (`⁅L, L⁆ = L`), every Killing-dual basis vector is a finite sum of Lie brackets, so
   `casimirElement K L` expands as a finite sum `∑ r, ι K (f₁ r) * ι K ⁅f₂ r, f₃ r⁆`.
2. **Base change compatibility** (`LieAlgebra.killingDualBasis_baseChange`,
   `LieAlgebra.representation_casimirElement_baseChange`,
   `LieAlgebra.trace_representation_casimirElement_baseChange`): along any field extension `K → A`,
   the Casimir operator on `A ⊗[K] M` is the scalar extension of the Casimir operator on `M`, so
   its trace is the image under `algebraMap K A` of the trace on `M`.
3. **Trace positivity and non-vanishing in characteristic zero**
   (`LieAlgebra.casimirScalar_exists_nonneg_rat`,
   `LieAlgebra.exists_nonneg_rat_trace_representation_casimirElement_of_isIrreducible`,
   `LieAlgebra.exists_nonneg_rat_trace_representation_casimirElement`,
   `LieAlgebra.trace_representation_casimirElement_eq_zero_iff`,
   `LieAlgebra.trace_representation_casimirElement_ne_zero_iff`,
   `LieAlgebra.trace_representation_casimirElement_ne_zero_of_not_isTrivial`):
   over any field `K` of characteristic zero and any finite-dimensional `L`-module `M`, the trace
   of the Casimir operator on `M` is the cast of a nonnegative rational number `q : ℚ` which
   vanishes if and only if `LieModule.IsTrivial L M`.

The proof in characteristic zero evaluates the Casimir scalar on each finite-dimensional
irreducible module over an algebraically closed field (where `c(λ) = ⟨λ, λ⟩ + ∑_{α > 0} ⟨λ, α⟩`
is a nonnegative rational vanishing only at `λ = 0`), sums traces across Weyl's decomposition into
irreducible submodules (`TauCeti.exists_isInternal_isIrreducible_of_isKilling`), and descends from
`AlgebraicClosure K` via base change compatibility of both the Casimir trace and triviality of the
Lie action.

## Main declarations

* `LieAlgebra.exists_casimirElement_eq_sum_mul_lie`: bracket expansion of `casimirElement K L`.
* `LieAlgebra.isKilling_baseChange`: field base change preserves `LieAlgebra.IsKilling`.
* `LieAlgebra.killingDualBasis_baseChange`: base change commutes with `killingDualBasis`.
* `LieAlgebra.representation_casimirElement_baseChange`: base change commutes with the Casimir
  operator on any Lie module.
* `LieAlgebra.trace_representation_casimirElement_baseChange`: base change compatibility of the
  trace of the Casimir operator.
* `LieAlgebra.casimirScalar_exists_nonneg_rat`: the Casimir scalar of a dominant integral weight is
  a nonnegative rational vanishing iff the weight is zero.
* `LieAlgebra.exists_nonneg_rat_trace_representation_casimirElement_of_isIrreducible`: trace
  positivity and non-vanishing on finite-dimensional irreducibles over an algebraically closed
  characteristic-zero field.
* `LieAlgebra.trace_representation_casimirElement_eq_sum_of_isInternal`: additivity of the Casimir
  trace across any finite internal direct sum of Lie submodules.
* `LieAlgebra.exists_nonneg_rat_trace_representation_casimirElement`: trace positivity and
  non-vanishing on every finite-dimensional module over any characteristic-zero field.
* `LieAlgebra.trace_representation_casimirElement_eq_zero_iff`,
  `LieAlgebra.trace_representation_casimirElement_ne_zero_iff`,
  `LieAlgebra.trace_representation_casimirElement_ne_zero_of_not_isTrivial`: vanishing and
  non-vanishing characterizations of the Casimir trace.
* `LieAlgebra.trace_representation_casimirElement_slFinTwo_standard`,
  `LieAlgebra.trace_representation_casimirElement_slFinTwo_standard_ne_zero`,
  `LieAlgebra.trace_representation_casimirElement_slFinTwo_trivial`: concrete computations for
  `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ` acting on `Fin 2 → ℚ` (standard and trivial actions).
-/

public section

open scoped TensorProduct

open Finset LieModule Module TauCeti UniversalEnvelopingAlgebra

namespace LieAlgebra

/-! ### Bracket expansion of the Casimir element -/

section BracketExpansion

/-- Every element of a perfect Lie algebra is a finite sum of Lie brackets. -/
private theorem exists_eq_sum_lie_of_derivedSeries_one_eq_top
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (hL : derivedSeries R L 1 = ⊤) (x : L) :
    ∃ (n : ℕ) (a b : Fin n → L), x = ∑ i : Fin n, ⁅a i, b i⁆ := by
  have hx := TauCeti.LieAlgebra.mem_span_lie_of_derivedSeries_one_eq_top hL x
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨y, z, rfl⟩ := hu
    exact ⟨1, fun _ ↦ y, fun _ ↦ z, by simp⟩
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨n₁, a₁, b₁, rfl⟩ := hu
    obtain ⟨n₂, a₂, b₂, rfl⟩ := hv
    refine ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp
  | smul r u _ hu =>
    obtain ⟨n, a, b, rfl⟩ := hu
    refine ⟨n, fun i ↦ r • a i, b, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_lie]

/-- **Bracket expansion of the Casimir element.** Over a field `K`, if `L` is finite-dimensional
with nondegenerate Killing form, then `L` is perfect and `casimirElement K L` can be written as a
finite sum `∑ r, ι K (f₁ r) * ι K ⁅f₂ r, f₃ r⁆`. -/
theorem exists_casimirElement_eq_sum_mul_lie
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsKilling K L] [FiniteDimensional K L] :
    ∃ (m : ℕ) (f₁ f₂ f₃ : Fin m → L),
      casimirElement K L =
        ∑ r : Fin m,
          UniversalEnvelopingAlgebra.ι K (f₁ r) *
            UniversalEnvelopingAlgebra.ι K ⁅f₂ r, f₃ r⁆ := by
  set b := Module.finBasis K L
  rw [casimirElement_eq_sum b]
  let P : UniversalEnvelopingAlgebra K L → Prop := fun z ↦
    ∃ (m : ℕ) (f₁ f₂ f₃ : Fin m → L),
      z = ∑ r : Fin m,
        UniversalEnvelopingAlgebra.ι K (f₁ r) *
          UniversalEnvelopingAlgebra.ι K ⁅f₂ r, f₃ r⁆
  refine Finset.sum_induction (p := P) _ (fun u v hu hv ↦ ?_)
    ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩ (fun i _ ↦ ?_)
  · obtain ⟨m₁, f₁, f₂, f₃, rfl⟩ := hu
    obtain ⟨m₂, g₁, g₂, g₃, rfl⟩ := hv
    refine ⟨m₁ + m₂, Fin.addCases f₁ g₁, Fin.addCases f₂ g₂, Fin.addCases f₃ g₃, ?_⟩
    rw [Fin.sum_univ_add]
    simp
  · obtain ⟨n, a, c, hsum⟩ :=
      exists_eq_sum_lie_of_derivedSeries_one_eq_top
        (derivedSeries_one_eq_top_of_isKilling K L) (killingDualBasis b i)
    refine ⟨n, fun _ ↦ b i, a, c, ?_⟩
    rw [hsum, map_sum, Finset.mul_sum]

end BracketExpansion

/-! ### Base change compatibility of the Casimir element and its trace -/

section BaseChange

variable {K A L M : Type*} [Field K] [Field A] [Algebra K A]
  [LieRing L] [LieAlgebra K L]

/-- Base change of a Lie algebra with nondegenerate Killing form along a field extension has
nondegenerate Killing form. -/
theorem isKilling_baseChange [LieAlgebra.IsKilling K L] :
    LieAlgebra.IsKilling A (A ⊗[K] L) :=
  (isKilling_baseChange_iff K A L).2 inferInstance

local instance instIsKillingBaseChange [LieAlgebra.IsKilling K L] :
    LieAlgebra.IsKilling A (A ⊗[K] L) :=
  isKilling_baseChange

/-- Base change commutes with taking the Killing-dual basis: the Killing-dual basis of
`Algebra.TensorProduct.basis A b` consists of the pure tensors `1 ⊗ₜ[K] killingDualBasis b i`. -/
theorem killingDualBasis_baseChange [LieAlgebra.IsKilling K L]
    {ι : Type*} [DecidableEq ι] [Finite ι] (b : Module.Basis ι K L) (i : ι) :
    killingDualBasis (Algebra.TensorProduct.basis A b) i =
      (1 : A) ⊗ₜ[K] killingDualBasis b i := by
  have := finite_of_isKilling (R := K) (L := L)
  have hndK := LieAlgebra.IsKilling.killingForm_nondegenerate K L
  have hndA := LieAlgebra.IsKilling.killingForm_nondegenerate A (A ⊗[K] L)
  have hform : killingForm A (A ⊗[K] L) = (killingForm K L).baseChange A :=
    LieModule.traceForm_baseChange K L L A
  refine sub_eq_zero.mp (hndA.1 _ fun z ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  refine LinearMap.congr_fun ((Algebra.TensorProduct.basis A b).ext fun j ↦ ?_) z
  have hlhs : killingForm A (A ⊗[K] L) (killingDualBasis (Algebra.TensorProduct.basis A b) i)
      (Algebra.TensorProduct.basis A b j) = if j = i then 1 else 0 :=
    LinearMap.BilinForm.apply_dualBasis_left hndA (Algebra.TensorProduct.basis A b) i j
  have hrhs : killingForm A (A ⊗[K] L) ((1 : A) ⊗ₜ[K] killingDualBasis b i)
      (Algebra.TensorProduct.basis A b j) = if j = i then 1 else 0 := by
    rw [hform, Algebra.TensorProduct.basis_apply, LinearMap.BilinForm.baseChange_tmul,
      LinearMap.BilinForm.apply_dualBasis_left hndK b i j]
    split_ifs <;> simp
  exact hlhs.trans hrhs.symm

/-- **Base change compatibility of the Casimir operator.** Along a field extension `K → A`, the
action of `casimirElement A (A ⊗[K] L)` on `A ⊗[K] M` equals the `A`-linear scalar extension of the
action of `casimirElement K L` on `M`. -/
theorem representation_casimirElement_baseChange
    [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] :
    UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (A ⊗[K] M)
        (casimirElement A (A ⊗[K] L)) =
      (UniversalEnvelopingAlgebra.representation K L M (casimirElement K L)).baseChange A := by
  set b := Module.finBasis K L
  set bA := Algebra.TensorProduct.basis A b
  rw [casimirElement_eq_sum bA, casimirElement_eq_sum b]
  refine LinearMap.restrictScalars_injective K (TensorProduct.ext' fun a m ↦ ?_)
  change (UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (A ⊗[K] M)
      (∑ i, ι A (bA i) * ι A (killingDualBasis bA i))) (a ⊗ₜ[K] m) =
    (UniversalEnvelopingAlgebra.representation K L M
      (∑ i, ι K (b i) * ι K (killingDualBasis b i))).baseChange A (a ⊗ₜ[K] m)
  simp only [map_sum, LinearMap.sum_apply, map_mul, mul_apply_eq_comp,
    UniversalEnvelopingAlgebra.representation_ι, LinearMap.baseChange_tmul,
    TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [killingDualBasis_baseChange b i, Algebra.TensorProduct.basis_apply,
    LieModule.toEnd_baseChange, LieModule.toEnd_baseChange,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]

/-- **Base change compatibility of the Casimir trace.** Along a field extension `K → A`, the trace
of the Casimir operator on `A ⊗[K] M` equals `algebraMap K A` applied to its trace on `M`. -/
theorem trace_representation_casimirElement_baseChange
    [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] :
    LinearMap.trace A (A ⊗[K] M)
        (UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (A ⊗[K] M)
          (casimirElement A (A ⊗[K] L))) =
      algebraMap K A
        (LinearMap.trace K M
          (UniversalEnvelopingAlgebra.representation K L M (casimirElement K L))) := by
  rw [representation_casimirElement_baseChange, LinearMap.trace_baseChange]

/-- Over a faithfully flat scalar extension `R → A`, a Lie module is trivial if and only if its
base change is trivial. -/
private theorem isTrivial_baseChange_iff {R A' L' M' : Type*}
    [CommRing R] [CommRing A'] [Algebra R A'] [Module.FaithfullyFlat R A']
    [LieRing L'] [LieAlgebra R L']
    [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M'] :
    LieModule.IsTrivial (A' ⊗[R] L') (A' ⊗[R] M') ↔ LieModule.IsTrivial L' M' := by
  refine ⟨fun h ↦ ⟨fun {x m} ↦ ?_⟩, fun h ↦ ⟨fun {x m} ↦ ?_⟩⟩
  · have h0 : (1 : A') ⊗ₜ[R] ⁅x, m⁆ = 0 := by
      simpa using h.trivial ((1 : A') ⊗ₜ[R] x) ((1 : A') ⊗ₜ[R] m)
    exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff R M' (A := A') ⁅x, m⁆).mp h0
  · induction x with
    | tmul a y =>
      induction m with
      | tmul b n => simp [h.trivial]
      | add m₁ m₂ hm₁ hm₂ => rw [lie_add, hm₁, hm₂, add_zero]
    | add x₁ x₂ hx₁ hx₂ => rw [add_lie, hx₁, hx₂, add_zero]

end BaseChange

/-! ### Casimir scalar rationality and direct-sum trace decomposition -/

section ScalarAndDecomposition

/-- **The Casimir scalar of a dominant integral weight is a nonnegative rational**, vanishing if
and only if the weight is zero. -/
theorem casimirScalar_exists_nonneg_rat
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    {base : (LieAlgebra.IsKilling.rootSystem H).Base} {lam : Module.Dual K H}
    (hlam : IsDominantIntegral base lam) :
    ∃ q : ℚ, 0 ≤ q ∧ casimirScalar base lam = (q : K) ∧ (q = 0 ↔ lam = 0) := by
  classical
  obtain ⟨q₀, hq₀, hq₀_eq, -⟩ := hlam.isIntegralWeight.exists_nonneg_rat_invForm_self
  choose g hg using fun i : H.root ↦
    hlam.isIntegralWeight.exists_rat_invForm_root (i : Weight K H L)
  have hgnn : ∀ i ∈ posRootsFinset (IsKilling.rootSystem H) base, 0 ≤ g i := by
    intro i hi
    obtain ⟨s, hs0, hs⟩ :=
      hlam.exists_nonneg_rat_invForm_root
        ((mem_posRootsFinset (IsKilling.rootSystem H) base i).mp hi)
    have hgs : (g i : K) = (s : K) := by
      rw [← hg i, ← hs, IsKilling.rootSystem_root_apply]
    rwa [Rat.cast_injective hgs]
  let q : ℚ := q₀ + ∑ i ∈ posRootsFinset (IsKilling.rootSystem H) base, g i
  have hq_nonneg : 0 ≤ q := add_nonneg hq₀ (Finset.sum_nonneg hgnn)
  have hq_eq : casimirScalar base lam = (q : K) := by
    rw [casimirScalar_eq_add_sum, hq₀_eq]
    simp only [q]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [IsKilling.rootSystem_root_apply, hg i]
  refine ⟨q, hq_nonneg, hq_eq, ?_⟩
  rw [← Rat.cast_eq_zero (α := K), ← hq_eq, casimirScalar_eq_zero_iff hlam]

/-- **Additivity of the Casimir trace across an internal direct sum of Lie submodules.** Because
the Casimir operator preserves every Lie submodule, its trace on a finite-dimensional module
equals the sum of its traces on the summands of any finite internal direct sum decomposition into
Lie submodules. -/
theorem trace_representation_casimirElement_eq_sum_of_isInternal
    {K L M ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] [Fintype ι] [DecidableEq ι]
    {N : ι → LieSubmodule K L M}
    (hInt : DirectSum.IsInternal (fun i ↦ (N i).toSubmodule)) :
    LinearMap.trace K M
        (UniversalEnvelopingAlgebra.representation K L M (casimirElement K L)) =
      ∑ i, LinearMap.trace K (N i)
        (UniversalEnvelopingAlgebra.representation K L (N i) (casimirElement K L)) := by
  have hmaps : ∀ i, Set.MapsTo
      (UniversalEnvelopingAlgebra.representation K L M (casimirElement K L))
      ((N i).toSubmodule : Set M) ((N i).toSubmodule : Set M) := by
    intro i m hm
    have hcoe := map_representation_casimirElement (N i).incl (⟨m, hm⟩ : N i)
    simp only [LieSubmodule.incl_apply] at hcoe
    rw [← hcoe]
    exact (UniversalEnvelopingAlgebra.representation K L (N i)
      (casimirElement K L) ⟨m, hm⟩).property
  rw [LinearMap.trace_eq_sum_trace_restrict hInt hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : ((N i).toSubmodule : Submodule K M) ≃ₗ[K] N i :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hconj : e.conj
      ((UniversalEnvelopingAlgebra.representation K L M (casimirElement K L)).restrict (hmaps i)) =
      UniversalEnvelopingAlgebra.representation K L (N i) (casimirElement K L) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    exact (map_representation_casimirElement (N i).incl x).symm
  rw [← hconj, LinearMap.trace_conj']

end ScalarAndDecomposition

/-! ### Trace positivity on irreducibles and arbitrary finite-dimensional modules -/

section TracePositivity

/-- **Trace positivity on finite-dimensional irreducibles over an algebraically closed
characteristic-zero field.** The trace of the Casimir operator on a finite-dimensional irreducible
`L`-module `W` is the cast of a nonnegative rational number `q : ℚ` which vanishes if and only if
`LieModule.IsTrivial L W`. -/
theorem exists_nonneg_rat_trace_representation_casimirElement_of_isIrreducible
    {K L W : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W]
    [FiniteDimensional K W] [LieModule.IsIrreducible K L W] :
    ∃ q : ℚ, 0 ≤ q ∧
      LinearMap.trace K W
        (UniversalEnvelopingAlgebra.representation K L W (casimirElement K L)) = (q : K) ∧
      (q = 0 ↔ LieModule.IsTrivial L W) := by
  obtain ⟨x₀, hx₀⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K L
  have _i : (LieSubalgebra.engel K x₀).IsCartanSubalgebra := hx₀
  obtain ⟨b⟩ := (IsKilling.rootSystem (LieSubalgebra.engel K x₀)).nonempty_base
  obtain ⟨lam, v, hv, hgen⟩ := exists_isHighestWeightVector_and_lieSpan_eq_top (M := W) b
  have hrep : UniversalEnvelopingAlgebra.representation K L W (casimirElement K L) =
      casimirScalar b lam • LinearMap.id := by
    ext w
    simpa using casimir_smul_of_isHighestWeightVector_of_lieSpan_eq_top hv hgen w
  have htrace : LinearMap.trace K W
      (UniversalEnvelopingAlgebra.representation K L W (casimirElement K L)) =
      casimirScalar b lam * (Module.finrank K W : K) := by
    rw [hrep, map_smul, LinearMap.trace_id, smul_eq_mul]
  obtain ⟨c, hc0, hc_eq, hc_zero⟩ := casimirScalar_exists_nonneg_rat hv.isDominantIntegral
  have hnt : Nontrivial W := LieModule.nontrivial_of_isIrreducible K L W
  have hdim_pos : (0 : ℚ) < (Module.finrank K W : ℚ) := by
    exact_mod_cast Module.finrank_pos (R := K) (M := W)
  refine ⟨c * (Module.finrank K W : ℚ), mul_nonneg hc0 hdim_pos.le, ?_, ?_⟩
  · rw [htrace, hc_eq]
    push_cast
    rfl
  · rw [mul_eq_zero, or_iff_left hdim_pos.ne', hc_zero]
    refine ⟨fun hlam ↦ ?_, fun htriv ↦ ?_⟩
    · subst hlam
      exact isTrivial_of_isHighestWeightVector_weight_zero_of_isIrreducible hv
    · ext h
      have h0 : lam h • v = 0 := by
        rw [← hv.lie_eq_smul h]
        exact htriv.trivial (h : L) v
      exact (smul_eq_zero.mp h0).resolve_right hv.ne_zero

/-- The algebraically closed case of `exists_nonneg_rat_trace_representation_casimirElement`,
obtained by summing traces across Weyl's complete reducibility decomposition. -/
private theorem exists_nonneg_rat_trace_representation_casimirElement_of_isAlgClosed
    {K L M : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] :
    ∃ q : ℚ, 0 ≤ q ∧
      LinearMap.trace K M
        (UniversalEnvelopingAlgebra.representation K L M (casimirElement K L)) = (q : K) ∧
      (q = 0 ↔ LieModule.IsTrivial L M) := by
  obtain ⟨k, N, hInt, hIrr⟩ := exists_isInternal_isIrreducible_of_isKilling K L M
  have htrace := trace_representation_casimirElement_eq_sum_of_isInternal hInt
  choose q hq0 hq_eq hq_triv using fun i : Fin k ↦
    have _i := hIrr i
    exists_nonneg_rat_trace_representation_casimirElement_of_isIrreducible
      (K := K) (L := L) (W := N i)
  refine ⟨∑ i : Fin k, q i, Finset.sum_nonneg fun i _ ↦ hq0 i, ?_, ?_⟩
  · rw [htrace]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ hq_eq i
  · rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hq0 i]
    constructor
    · intro hall
      refine ⟨fun {x m} ↦ ?_⟩
      have hm : m ∈ ⨆ i : Fin k, (N i).toSubmodule := by
        rw [hInt.submodule_iSup_eq_top]
        exact Submodule.mem_top
      refine Submodule.iSup_induction (fun i ↦ (N i).toSubmodule)
        (motive := fun m ↦ ⁅x, m⁆ = 0) hm ?_ (lie_zero x) fun y z hy hz ↦ ?_
      · intro i y hy
        have htriv : LieModule.IsTrivial L (N i) := (hq_triv i).mp (hall i (Finset.mem_univ i))
        have hsub := congrArg (Subtype.val : N i → M) (htriv.trivial x ⟨y, hy⟩)
        simpa using hsub
      · rw [lie_add, hy, hz, add_zero]
    · intro htriv i _
      refine (hq_triv i).mpr ⟨fun {x v} ↦ Subtype.ext ?_⟩
      simpa using htriv.trivial x (v : M)

/-- **Trace positivity and non-vanishing of the Casimir operator in characteristic zero.**
For any finite-dimensional Lie algebra `L` with nondegenerate Killing form over a field `K` of
characteristic zero and any finite-dimensional `L`-module `M`, the trace of the Casimir operator
on `M` is the cast of a nonnegative rational number `q : ℚ` which vanishes if and only if
`LieModule.IsTrivial L M`. -/
theorem exists_nonneg_rat_trace_representation_casimirElement
    {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] :
    ∃ q : ℚ, 0 ≤ q ∧
      LinearMap.trace K M
        (UniversalEnvelopingAlgebra.representation K L M (casimirElement K L)) = (q : K) ∧
      (q = 0 ↔ LieModule.IsTrivial L M) := by
  let A := AlgebraicClosure K
  have hcharA : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have _ : LieAlgebra.IsKilling A (A ⊗[K] L) := isKilling_baseChange
  obtain ⟨q, hq0, hq_eq, hq_triv⟩ :=
    exists_nonneg_rat_trace_representation_casimirElement_of_isAlgClosed
      (K := A) (L := A ⊗[K] L) (M := A ⊗[K] M)
  refine ⟨q, hq0, ?_, ?_⟩
  · apply (algebraMap K A).injective
    rw [← trace_representation_casimirElement_baseChange (K := K) (A := A) (L := L) (M := M),
      hq_eq, map_ratCast]
  · rw [hq_triv, isTrivial_baseChange_iff]

/-- **Vanishing criterion for the Casimir trace.** In characteristic zero, the trace of the Casimir
operator on a finite-dimensional module over a Killing Lie algebra vanishes if and only if the Lie
action is trivial. -/
theorem trace_representation_casimirElement_eq_zero_iff
    {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] :
    LinearMap.trace K M
        (UniversalEnvelopingAlgebra.representation K L M (casimirElement K L)) = 0 ↔
      LieModule.IsTrivial L M := by
  obtain ⟨q, -, hq_eq, hq_triv⟩ :=
    exists_nonneg_rat_trace_representation_casimirElement (K := K) (L := L) (M := M)
  rw [hq_eq, Rat.cast_eq_zero, hq_triv]

/-- **Non-vanishing criterion for the Casimir trace.** In characteristic zero, the trace of the
Casimir operator on a finite-dimensional module over a Killing Lie algebra is nonzero if and only
if the Lie action is nontrivial. -/
theorem trace_representation_casimirElement_ne_zero_iff
    {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] :
    LinearMap.trace K M
        (UniversalEnvelopingAlgebra.representation K L M (casimirElement K L)) ≠ 0 ↔
      ¬ LieModule.IsTrivial L M :=
  (trace_representation_casimirElement_eq_zero_iff (K := K) (L := L) (M := M)).not

/-- **Non-vanishing of the Casimir trace on a nontrivial module.** In characteristic zero, the
Casimir operator has nonzero trace on every finite-dimensional module with nontrivial Lie action. -/
theorem trace_representation_casimirElement_ne_zero_of_not_isTrivial
    {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] (h : ¬ LieModule.IsTrivial L M) :
    LinearMap.trace K M
        (UniversalEnvelopingAlgebra.representation K L M (casimirElement K L)) ≠ 0 :=
  (trace_representation_casimirElement_ne_zero_iff (K := K) (L := L) (M := M)).mpr h

end TracePositivity

/-! ### Concrete examples on `sl (Fin 2) ℚ` -/

section Examples

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The standard action of `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ` on `Fin 2 → ℚ` has Casimir
trace `3 / 4`. -/
theorem trace_representation_casimirElement_slFinTwo_standard :
    LinearMap.trace ℚ (Fin 2 → ℚ)
      (UniversalEnvelopingAlgebra.representation ℚ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ)
        (casimirElement ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ))) = 3 / 4 := by
  rw [casimirElement_eq_sum (slFinTwoBasis ℚ), map_sum, map_sum, Fin.sum_univ_three]
  have hdual := killingDualBasis_slFinTwoBasis (K := ℚ)
  have h0 : killingDualBasis (slFinTwoBasis ℚ) 0 = (4 : ℚ)⁻¹ • slFinTwoBasis ℚ 1 :=
    congrFun hdual 0
  have h1 : killingDualBasis (slFinTwoBasis ℚ) 1 = (4 : ℚ)⁻¹ • slFinTwoBasis ℚ 0 :=
    congrFun hdual 1
  have h2 : killingDualBasis (slFinTwoBasis ℚ) 2 = (8 : ℚ)⁻¹ • slFinTwoBasis ℚ 2 :=
    congrFun hdual 2
  rw [h0, h1, h2]
  simp only [map_mul, map_smul, mul_smul_comm, smul_eq_mul,
    UniversalEnvelopingAlgebra.representation_ι]
  have htoEnd : ∀ X : SpecialLinear.sl (Fin 2) ℚ,
      LieModule.toEnd ℚ (SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ) X = Matrix.toLin' X.val := by
    intro X
    ext v i
    rfl
  simp only [htoEnd, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
    slFinTwoBasis_apply]
  norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The standard module `Fin 2 → ℚ` over `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ` is nontrivial,
has nontrivial Lie action, and has nonzero Casimir trace. -/
theorem trace_representation_casimirElement_slFinTwo_standard_ne_zero :
    Nontrivial (Fin 2 → ℚ) ∧
      ¬ LieModule.IsTrivial (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ) ∧
      LinearMap.trace ℚ (Fin 2 → ℚ)
        (UniversalEnvelopingAlgebra.representation ℚ
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ)
          (casimirElement ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ))) ≠ 0 := by
  have hnotTriv : ¬ LieModule.IsTrivial (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ) := by
    intro htriv
    have hval := congrFun (htriv.trivial (slFinTwoBasis ℚ 2) (Pi.single 0 1)) 0
    simp at hval
  exact ⟨inferInstance, hnotTriv,
    trace_representation_casimirElement_ne_zero_of_not_isTrivial hnotTriv⟩

/-- On the nontrivial vector space `Fin 2 → ℚ` equipped with the trivial `sl (Fin 2) ℚ`-action,
the Casimir trace vanishes. -/
theorem trace_representation_casimirElement_slFinTwo_trivial :
    Nontrivial (TrivialLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ)) ∧
      LinearMap.trace ℚ
        (TrivialLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ))
        (UniversalEnvelopingAlgebra.representation ℚ
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)
          (TrivialLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ))
          (casimirElement ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ))) = 0 := by
  let e := TrivialLieModule.equiv ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ)
  have hnt : Nontrivial
      (TrivialLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ)) :=
    e.symm.injective.nontrivial
  have hfd : FiniteDimensional ℚ
      (TrivialLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ)) :=
    Module.Finite.equiv e.symm
  exact ⟨hnt, (trace_representation_casimirElement_eq_zero_iff).mpr inferInstance⟩

end Examples

end LieAlgebra
