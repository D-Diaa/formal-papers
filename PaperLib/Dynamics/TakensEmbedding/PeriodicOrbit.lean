/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TakensEmbedding.LinearAlgebra
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Data.Nat.Find
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Minimal Periodic Orbits and Elementary Periodic Points

This module defines minimal periodic points and `N`-elementary periodic points for $C^2$
diffeomorphisms of a compact Hausdorff boundaryless smooth manifold $M$, together with orbit
invariance, iterate-differential identities, and finiteness of the low-period locus, accompanying
(`\label{sec:takens-periodic-orbit}`).

## Main declarations

* `Dynamics.IsMinimalPeriodicPoint`: predicate asserting that `x` has minimal period `p ≥ 1` under
  a self-map `φ`.
* `Dynamics.mfderivEnd`: the manifold derivative of a self-map `f : M → M` at `x : M`, viewed as a
  continuous linear endomorphism `E →L[ℝ] E` of the model space `E`.
* `Dynamics.HasElementaryPeriodicPoints`: predicate asserting that every minimal periodic point `x`
  of period `1 ≤ p ≤ N` of a $C^2$ diffeomorphism `φ` has `N`-elementary return differential
  `mfderivEnd (φ^[p]) x`.
* `Dynamics.mfderivEnd_iterate_add`, `Dynamics.mfderivEnd_iterate_mul_of_fixed`,
  `Dynamics.bijective_mfderivEnd_iterate`: manifold chain-rule identities for iterates of $C^2$
  diffeomorphisms.
* `Dynamics.finite_setOf_fixed_of_bijective_mfderivEnd_sub_id`: finiteness of the fixed-point set
  of a $C^2$ self-map of a compact manifold whose fixed points are all nondegenerate.
* `Dynamics.HasElementaryPeriodicPoints.finite_periodicPoints`: finiteness of the set of all
  periodic points of period at most `N` for a diffeomorphism with `N`-elementary periodic points.
-/

public section

open Function Set Topology
open scoped Manifold ContDiff

namespace Dynamics

section Combinatorics

variable {M : Type*}

/-- A point `x : M` is a minimal periodic point of period `p` under `φ : M → M` if `1 ≤ p`,
`φ^[p] x = x`, and `φ^[q] x ≠ x` for all `1 ≤ q < p`. -/
def IsMinimalPeriodicPoint (φ : M → M) (p : ℕ) (x : M) : Prop :=
  1 ≤ p ∧ φ^[p] x = x ∧ ∀ q : ℕ, 1 ≤ q → q < p → φ^[q] x ≠ x

/-- Characterization of `Dynamics.IsMinimalPeriodicPoint`. -/
@[simp]
theorem isMinimalPeriodicPoint_def (φ : M → M) (p : ℕ) (x : M) :
    IsMinimalPeriodicPoint φ p x ↔
      1 ≤ p ∧ φ^[p] x = x ∧ ∀ q : ℕ, 1 ≤ q → q < p → φ^[q] x ≠ x :=
  Iff.rfl

/-- Every point fixed by `φ^[k]` with `1 ≤ k` has a minimal period `p` dividing `k`. -/
theorem exists_isMinimalPeriodicPoint_of_iterate_eq {φ : M → M} {k : ℕ} (hk : 1 ≤ k) {x : M}
    (hx : φ^[k] x = x) :
    ∃ p : ℕ, p ∣ k ∧ IsMinimalPeriodicPoint φ p x := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ φ^[n] x = x := ⟨k, hk, hx⟩
  set p := Nat.find hex
  obtain ⟨hp1, hpx⟩ := Nat.find_spec hex
  have hmin : IsMinimalPeriodicPoint φ p x :=
    ⟨hp1, hpx, fun q hq1 hqp hqx ↦ Nat.find_min hex hqp ⟨hq1, hqx⟩⟩
  refine ⟨p, ?_, hmin⟩
  have hmod : φ^[k % p] x = x := by
    have hdiv : φ^[p * (k / p)] x = x := by
      rw [iterate_mul]
      exact Function.IsFixedPt.iterate hpx (k / p)
    have hsum : φ^[k % p + p * (k / p)] x = x := by
      rw [Nat.mod_add_div, hx]
    rw [iterate_add_apply, hdiv] at hsum
    exact hsum
  by_contra hndiv
  have hpos : 1 ≤ k % p := Nat.pos_of_ne_zero (fun h ↦ hndiv (Nat.dvd_of_mod_eq_zero h))
  exact hmin.2.2 (k % p) hpos (Nat.mod_lt k hp1) hmod

/-- Forward iterates of a bijective map preserve minimal periodicity. -/
theorem isMinimalPeriodicPoint_iterate {φ : M → M} (hφ : Function.Bijective φ) {p : ℕ} {x : M}
    (hx : IsMinimalPeriodicPoint φ p x) (r : ℕ) :
    IsMinimalPeriodicPoint φ p (φ^[r] x) := by
  refine ⟨hx.1, ?_, fun q hq1 hqp hq ↦ ?_⟩
  · rw [← iterate_add_apply, add_comm, iterate_add_apply, hx.2.1]
  · rw [← iterate_add_apply, add_comm, iterate_add_apply] at hq
    exact hx.2.2 q hq1 hqp ((hφ.1.iterate r) hq)

/-- If `x` has no period in `{1, ..., m}` under an injective map `φ`, then the first `m + 1`
orbit points `x, φ x, ..., φ^[m] x` are pairwise distinct. -/
theorem pairwise_ne_iterate_of_not_periodic {φ : M → M} (hφ : Function.Injective φ) {m : ℕ}
    {x : M} (hx : ∀ q : ℕ, 1 ≤ q → q ≤ m → φ^[q] x ≠ x) :
    Function.Injective (fun i : Fin (m + 1) ↦ φ^[i.1] x) := by
  intro i j hij
  dsimp only at hij
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exfalso
    have hsub : φ^[j.1 - i.1] x = x := by
      have h1 : φ^[i.1] (φ^[j.1 - i.1] x) = φ^[i.1] x := by
        rw [← iterate_add_apply, Nat.add_sub_of_le hlt.le, hij]
      exact (hφ.iterate i.1) h1
    exact hx (j.1 - i.1) (by omega) (by omega) hsub
  · exact Fin.ext heq
  · exfalso
    have hsub : φ^[i.1 - j.1] x = x := by
      have h1 : φ^[j.1] (φ^[i.1 - j.1] x) = φ^[j.1] x := by
        rw [← iterate_add_apply, Nat.add_sub_of_le hgt.le, hij]
      exact (hφ.iterate j.1) h1
    exact hx (i.1 - j.1) (by omega) (by omega) hsub

end Combinatorics

section ManifoldIterates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The manifold derivative of a self-map `f : M → M` at `x : M`, typed directly as a continuous
linear endomorphism `E →L[ℝ] E` of the model space `E`. -/
@[expose]
noncomputable def mfderivEnd (f : M → M) (x : M) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x

/-- Definitional characterization of `Dynamics.mfderivEnd`. -/
@[simp]
theorem mfderivEnd_apply (f : M → M) (x : M) (v : E) :
    mfderivEnd (E := E) f x v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v :=
  rfl

private theorem mdifferentiable_iterate {φ : M → M} (hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) φ) :
    ∀ k : ℕ, MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) (φ^[k])
  | 0 => mdifferentiable_id
  | k + 1 => by
    rw [iterate_succ']
    exact hφ.comp (mdifferentiable_iterate hφ k)

private theorem contMDiff_iterate_local {k : ℕ∞ω} {φ : M → M}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) k φ) :
    ∀ m : ℕ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) k (φ^[m])
  | 0 => contMDiff_id
  | m + 1 => by
    rw [iterate_succ']
    exact hφ.comp (contMDiff_iterate_local hφ m)

/-- Chain rule for `Dynamics.mfderivEnd` of iterates of an `MDifferentiable` self-map. -/
theorem mfderivEnd_iterate_add {φ : M → M} (hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) φ) (a b : ℕ)
    (x : M) :
    mfderivEnd (E := E) (φ^[a + b]) x =
      (mfderivEnd (E := E) (φ^[a]) (φ^[b] x)).comp (mfderivEnd (E := E) (φ^[b]) x) := by
  have hcomp : φ^[a + b] = φ^[a] ∘ φ^[b] := iterate_add φ a b
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ^[a + b]) x = _
  rw [hcomp]
  exact mfderiv_comp x (mdifferentiable_iterate hφ a (φ^[b] x)) (mdifferentiable_iterate hφ b x)

/-- At a periodic point `φ^[p] x = x`, `mfderivEnd (φ^[p * m]) x` is the `m`-th power of
`mfderivEnd (φ^[p]) x`. -/
theorem mfderivEnd_iterate_mul_of_fixed {φ : M → M} (hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) φ)
    {p : ℕ} {x : M} (hx : φ^[p] x = x) (m : ℕ) :
    mfderivEnd (E := E) (φ^[p * m]) x = (mfderivEnd (E := E) (φ^[p]) x) ^ m := by
  induction m with
  | zero =>
    simp only [mul_zero, iterate_zero, pow_zero]
    exact mfderiv_id
  | succ m ih =>
    have hfix : φ^[p * m] x = x := by
      rw [iterate_mul]
      exact Function.IsFixedPt.iterate hx m
    rw [Nat.mul_succ, add_comm, mfderivEnd_iterate_add hφ p (p * m) x, hfix, ih, pow_succ']
    rfl

/-- `mfderivEnd` of any iterate of a $C^2$ diffeomorphism is a bijection. -/
theorem bijective_mfderivEnd_iterate
    (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (k : ℕ) (x : M) :
    Function.Bijective (mfderivEnd (E := E) (φ^[k]) x) := by
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) φ :=
    φ.contMDiff.mdifferentiable (by decide)
  have hφs : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm :=
    φ.symm.contMDiff.mdifferentiable (by decide)
  have hleft : (mfderivEnd (E := E) (φ.symm^[k]) (φ^[k] x)).comp
      (mfderivEnd (E := E) (φ^[k]) x) = ContinuousLinearMap.id ℝ E := by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) x
      (mdifferentiable_iterate hφs k (φ^[k] x)) (mdifferentiable_iterate hφ k x)
    have hid : (φ.symm^[k]) ∘ (φ^[k]) = id := funext fun z ↦ by
      exact (φ.left_inv.iterate k) z
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm^[k]) (φ^[k] x) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ^[k]) x = _
    rw [← h1, hid]
    exact mfderiv_id
  have hright : (mfderivEnd (E := E) (φ^[k]) x).comp
      (mfderivEnd (E := E) (φ.symm^[k]) (φ^[k] x)) = ContinuousLinearMap.id ℝ E := by
    have hx' : φ.symm^[k] (φ^[k] x) = x := (φ.left_inv.iterate k) x
    have h1 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (φ^[k] x)
      (mdifferentiable_iterate hφ k (φ.symm^[k] (φ^[k] x)))
      (mdifferentiable_iterate hφs k (φ^[k] x))
    have hid : (φ^[k]) ∘ (φ.symm^[k]) = id := funext fun z ↦ by
      exact (φ.right_inv.iterate k) z
    rw [hx'] at h1
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ^[k]) x ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm^[k]) (φ^[k] x) = _
    rw [← h1, hid]
    exact mfderiv_id
  refine ⟨fun u v huv ↦ ?_, fun w ↦
    ⟨mfderivEnd (E := E) (φ.symm^[k]) (φ^[k] x) w, ?_⟩⟩
  · have h := congrArg (mfderivEnd (E := E) (φ.symm^[k]) (φ^[k] x)) huv
    change ((mfderivEnd (E := E) (φ.symm^[k]) (φ^[k] x)).comp
      (mfderivEnd (E := E) (φ^[k]) x)) u =
      ((mfderivEnd (E := E) (φ.symm^[k]) (φ^[k] x)).comp
      (mfderivEnd (E := E) (φ^[k]) x)) v at h
    simpa [hleft] using h
  · change ((mfderivEnd (E := E) (φ^[k]) x).comp
      (mfderivEnd (E := E) (φ.symm^[k]) (φ^[k] x))) w = w
    simp [hright]

/-- A $C^2$ diffeomorphism `φ` has `N`-elementary periodic points if at every minimal periodic point
`x` of period `1 ≤ p ≤ N`, the return differential `mfderivEnd (φ^[p]) x` is `N`-elementary. -/
def HasElementaryPeriodicPoints [FiniteDimensional ℝ E]
    (N : ℕ) (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p ≤ N → ∀ x : M, IsMinimalPeriodicPoint φ p x →
    IsElementaryEnd N (mfderivEnd (E := E) (φ^[p]) x)

/-- Characterization of `Dynamics.HasElementaryPeriodicPoints`. -/
@[simp]
theorem hasElementaryPeriodicPoints_def [FiniteDimensional ℝ E]
    (N : ℕ) (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    HasElementaryPeriodicPoints N φ ↔
      ∀ p : ℕ, 1 ≤ p → p ≤ N → ∀ x : M, IsMinimalPeriodicPoint φ p x →
        IsElementaryEnd N (mfderivEnd (E := E) (φ^[p]) x) :=
  Iff.rfl

/-- Monotonicity of `Dynamics.HasElementaryPeriodicPoints` in the period bound `N`. -/
theorem HasElementaryPeriodicPoints.mono [FiniteDimensional ℝ E]
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hφ : HasElementaryPeriodicPoints N₂ φ) :
    HasElementaryPeriodicPoints N₁ φ := by
  intro p hp1 hpN₁ x hx
  have hel := hφ p hp1 (le_trans hpN₁ hN) x hx
  rw [isElementaryEnd_def] at hel ⊢
  exact ⟨fun m hm1 hmN₁ ↦ hel.1 m hm1 (le_trans hmN₁ hN), hel.2⟩

/-- If `φ` has `N`-elementary periodic points, then at every `x` fixed by `φ^[k]` (`1 ≤ k ≤ N`),
the linear map `mfderivEnd (φ^[k]) x - id` is bijective. -/
theorem HasElementaryPeriodicPoints.bijective_mfderivEnd_iterate_sub_id
    [FiniteDimensional ℝ E]
    {N : ℕ} {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (hφ : HasElementaryPeriodicPoints N φ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {x : M} (hx : φ^[k] x = x) :
    Function.Bijective (mfderivEnd (E := E) (φ^[k]) x - ContinuousLinearMap.id ℝ E) := by
  obtain ⟨p, ⟨m, rfl⟩, hmin⟩ := exists_isMinimalPeriodicPoint_of_iterate_eq hk1 hx
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp at hk1
    · omega
  have hpN : p ≤ N := le_trans (Nat.le_mul_of_pos_right p hm1) hkN
  have hmN : m ≤ N := le_trans (Nat.le_mul_of_pos_left m hmin.1) hkN
  have hmd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) φ := φ.contMDiff.mdifferentiable (by decide)
  rw [mfderivEnd_iterate_mul_of_fixed hmd hmin.2.1 m]
  exact ((isElementaryEnd_def N _).mp (hφ p hmin.1 hpN x hmin)).1 m hm1 hmN

/-- On a compact Hausdorff boundaryless smooth manifold, a $C^2$ self-map whose fixed points are
all nondegenerate has only finitely many fixed points. -/
theorem finite_setOf_fixed_of_bijective_mfderivEnd_sub_id
    [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    {ψ : M → M} (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 2 ψ)
    (hnd : ∀ x : M, ψ x = x →
      Function.Bijective (mfderivEnd (E := E) ψ x - ContinuousLinearMap.id ℝ E)) :
    {x : M | ψ x = x}.Finite := by
  classical
  have hclosed : IsClosed {x : M | ψ x = x} := isClosed_eq hψ.continuous continuous_id
  have hcpt : IsCompact {x : M | ψ x = x} := hclosed.isCompact
  have hisol : ∀ x ∈ {z : M | ψ z = z}, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ z ∈ U, ψ z = z → z = x := by
    intro x hx
    set e := extChartAt 𝓘(ℝ, E) x
    set c := e x
    have hψ_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 ψ x := hψ.contMDiffAt
    have hcd : ContDiffAt ℝ 2 (e ∘ ψ ∘ e.symm) c := by
      have h1 := (contMDiffAt_iff.mp hψ_at).2
      have hx' : ψ x = x := hx
      rw [hx'] at h1
      exact (contDiffWithinAt_univ.mp (by
        simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          Function.comp_id, Function.id_comp, range_id] using h1))
    have hsub_cd : ContDiffAt ℝ 1 (fun u : E ↦ (e ∘ ψ ∘ e.symm) u - u) c :=
      (hcd.of_le (by decide)).sub contDiffAt_id
    have hstrict := hsub_cd.hasStrictFDerivAt_fderiv (by decide)
    have hfd_eq : fderiv ℝ (fun u : E ↦ (e ∘ ψ ∘ e.symm) u - u) c =
        mfderivEnd (E := E) ψ x - ContinuousLinearMap.id ℝ E := by
      have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x := hψ_at.mdifferentiableAt (by decide)
      have hfd1 : HasFDerivAt (e ∘ ψ ∘ e.symm) (mfderivEnd (E := E) ψ x) c := by
        have hd := (hcd.differentiableAt (by decide)).hasFDerivAt
        have heq := hmd.mfderiv_eq_fderiv_extChartAt_conj (y := x) hx
        simpa [mfderivEnd, e, c, heq] using hd
      exact (hfd1.sub (hasFDerivAt_id c)).fderiv
    rw [hfd_eq] at hstrict
    have hbi := hnd x hx
    let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective
      (mfderivEnd (E := E) ψ x - ContinuousLinearMap.id ℝ E)
      (LinearMap.ker_eq_bot.mpr hbi.1) (LinearMap.range_eq_top.mpr hbi.2)
    have hstrictL : HasStrictFDerivAt (fun u : E ↦ (e ∘ ψ ∘ e.symm) u - u) (L : E →L[ℝ] E) c :=
      hstrict
    let Φ := hstrictL.toOpenPartialHomeomorph (fun u : E ↦ (e ∘ ψ ∘ e.symm) u - u)
    let W' : Set E := Φ.source
    have hW'open : IsOpen W' := Φ.open_source
    have hcW' : c ∈ W' := hstrictL.mem_toOpenPartialHomeomorph_source
    let U : Set M := (e.source ∩ e ⁻¹' (e.target ∩ W')) ∩ ψ ⁻¹' e.source
    have hU_open : IsOpen U :=
      ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        ((isOpen_extChartAt_target x).inter hW'open)).inter
        ((isOpen_extChartAt_source x).preimage hψ.continuous)
    have hxU : x ∈ U := ⟨⟨mem_extChartAt_source x, mem_extChartAt_target x, hcW'⟩,
      Set.mem_preimage.mpr (hx.symm ▸ mem_extChartAt_source x)⟩
    refine ⟨U, hU_open, hxU, fun z hzU hzz ↦ ?_⟩
    have hzs : z ∈ e.source := hzU.1.1
    have hzw : e z ∈ Φ.source := hzU.1.2.2
    have hval_z : Φ (e z) = 0 := by
      change (e ∘ ψ ∘ e.symm) (e z) - e z = 0
      rw [Function.comp_apply, Function.comp_apply, e.left_inv hzs, hzz, sub_self]
    have hval_c : Φ c = 0 := by
      change (e ∘ ψ ∘ e.symm) c - c = 0
      rw [Function.comp_apply, Function.comp_apply, e.left_inv (mem_extChartAt_source x), hx,
        sub_self]
    have heq_u : e z = c := Φ.injOn hzw hcW' (hval_z.trans hval_c.symm)
    exact e.injOn hzs (mem_extChartAt_source x) heq_u
  choose U hU_open hxU hU_uniq using fun x : {z : M | ψ z = z} ↦ hisol x.1 x.2
  have hcov : {x : M | ψ x = x} ⊆ ⋃ x : {z : M | ψ z = z}, U x :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover U hU_open hcov
  refine (t.image Subtype.val).finite_toSet.subset fun z hz ↦ ?_
  obtain ⟨x, hx_mem, hzU⟩ := mem_iUnion₂.mp (ht hz)
  have hzx : z = x.1 := hU_uniq x z hzU hz
  rw [hzx]
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx_mem)

/-- A $C^2$ diffeomorphism with `N`-elementary periodic points on a compact Hausdorff boundaryless
smooth manifold has only finitely many periodic points of period at most `N`. -/
theorem HasElementaryPeriodicPoints.finite_periodicPoints
    [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    {N : ℕ} {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (hφ : HasElementaryPeriodicPoints N φ) :
    {x : M | ∃ p : ℕ, 1 ≤ p ∧ p ≤ N ∧ φ^[p] x = x}.Finite := by
  have heq : {x : M | ∃ p : ℕ, 1 ≤ p ∧ p ≤ N ∧ φ^[p] x = x} =
      ⋃ p ∈ Finset.Icc 1 N, {x : M | φ^[p] x = x} := by
    ext x
    simp [Finset.mem_Icc, and_assoc]
  rw [heq]
  refine (Finset.finite_toSet _).biUnion fun p hp ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_Icc] at hp
  exact finite_setOf_fixed_of_bijective_mfderivEnd_sub_id (contMDiff_iterate_local φ.contMDiff p)
    fun x hx ↦ hφ.bijective_mfderivEnd_iterate_sub_id hp.1 hp.2 hx

end ManifoldIterates

end Dynamics
