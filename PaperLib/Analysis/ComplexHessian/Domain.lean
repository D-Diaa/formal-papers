/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.GardingCone
public import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Smooth $m$-Subharmonic Functions, Strongly $m$-Pseudoconvex Domains, and Viscosity Solutions

Foundational notions of complex $m$-Hessian potential theory on `EuclideanSpace ℂ (Fin n)`:

1. **$C^2$ $m$-subharmonic functions**: `Complex.IsSmoothMSubharmonicOn` and
   `Complex.IsStrictSmoothMSubharmonicOn`, their monotonicity and algebraic closure, the inclusion
   of $C^2$ plurisubharmonic functions, and positive/negative squared-norm witnesses.
2. **Strongly $m$-pseudoconvex domains**: `Complex.IsStronglyMPseudoconvexDomain` via a $C^2$
   exhaustion function $\rho$ with nonvanishing boundary differential, strict Hermitian Gårding
   positivity on a neighborhood of $\overline{\Omega}$, and normalized lower bound
   $S_k(\partial\bar\partial\rho) \ge 1$ on $\Omega$, together with Euclidean ball witnesses and
   non-tautology obstructions (`∅` and `Set.univ`).
3. **Complex $m$-Hessian viscosity solutions**: `Complex.IsComplexHessianViscSub`,
   `Complex.IsComplexHessianViscSuper`, and `Complex.IsComplexHessianViscSol`, together with their
   exact $C^2$ equivalences against classical $m$-subharmonic differential inequalities and
   equations via Hermitian Gårding PSD monotonicity.

## Main declarations

* **$C^2$ $m$-subharmonic functions**: `Complex.IsSmoothMSubharmonicOn`,
  `Complex.IsStrictSmoothMSubharmonicOn`, `Complex.IsSmoothMSubharmonicOn.mono_order`,
  `Complex.isSmoothMSubharmonicOn_of_isPlurisubharmonicOn`,
  `Complex.isSmoothMSubharmonicOn_norm_sq`, `Complex.isStrictSmoothMSubharmonicOn_norm_sq`,
  `Complex.isSmoothMSubharmonicOn_add_const`, `Complex.isSmoothMSubharmonicOn_smul`,
  `Complex.not_isSmoothMSubharmonicOn_neg_norm_sq`.
* **Strongly $m$-pseudoconvex domains**: `Complex.IsStronglyMPseudoconvexDomain`,
  `Complex.IsStronglyMPseudoconvexDomain.isOpen`,
  `Complex.IsStronglyMPseudoconvexDomain.isBounded`,
  `Complex.IsStronglyMPseudoconvexDomain.nonempty`,
  `Complex.isStronglyMPseudoconvexDomain_ball`,
  `Complex.not_isStronglyMPseudoconvexDomain_empty`,
  `Complex.not_isStronglyMPseudoconvexDomain_univ`.
* **Viscosity subsolutions, supersolutions, and solutions**: `Complex.IsComplexHessianViscSub`,
  `Complex.IsComplexHessianViscSuper`, `Complex.IsComplexHessianViscSol`,
  `Complex.isComplexHessianViscSub_iff_of_contDiffOn`,
  `Complex.isComplexHessianViscSuper_iff_of_contDiffOn`,
  `Complex.isComplexHessianViscSol_iff_of_contDiffOn`,
  `Complex.isComplexHessianViscSol_norm_sq`,
  `Complex.not_isComplexHessianViscSub_neg_norm_sq`.
-/

public section

open Filter Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Topology

namespace Complex

/-! ### Smooth ($C^2$) $m$-Subharmonic Functions -/

section SmoothMSubharmonic

variable {n : ℕ}

/-- A function `u : ℂ^n → ℝ` is $C^2$ $m$-subharmonic on `Ω` if it is `C²` on `Ω` and its complex
Hessian `Complex.leviMatrix u z` lies in the closed Hermitian Gårding cone $\overline{\Gamma}_m$ at
every `z ∈ Ω`. -/
@[expose]
def IsSmoothMSubharmonicOn (m : ℕ) (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ z ∈ Ω, IsHermitianGarding m (leviMatrix u z)

/-- Explicit unfolding of `Complex.IsSmoothMSubharmonicOn`. -/
theorem isSmoothMSubharmonicOn_def (m : ℕ) (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsSmoothMSubharmonicOn m u Ω =
      (ContDiffOn ℝ 2 u Ω ∧ ∀ z ∈ Ω, IsHermitianGarding m (leviMatrix u z)) := rfl

/-- Characterization of `Complex.IsSmoothMSubharmonicOn`. -/
theorem isSmoothMSubharmonicOn_iff (m : ℕ) (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsSmoothMSubharmonicOn m u Ω ↔
      ContDiffOn ℝ 2 u Ω ∧ ∀ z ∈ Ω, IsHermitianGarding m (leviMatrix u z) := Iff.rfl

/-- A function `u : ℂ^n → ℝ` is strictly $C^2$ $m$-subharmonic on `Ω` if it is `C²` on `Ω` and its
complex Hessian `Complex.leviMatrix u z` lies in the open Hermitian Gårding cone $\Gamma_m$ at
every `z ∈ Ω`. -/
@[expose]
def IsStrictSmoothMSubharmonicOn (m : ℕ) (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ z ∈ Ω, IsStrictHermitianGarding m (leviMatrix u z)

/-- Explicit unfolding of `Complex.IsStrictSmoothMSubharmonicOn`. -/
theorem isStrictSmoothMSubharmonicOn_def (m : ℕ) (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsStrictSmoothMSubharmonicOn m u Ω =
      (ContDiffOn ℝ 2 u Ω ∧ ∀ z ∈ Ω, IsStrictHermitianGarding m (leviMatrix u z)) := rfl

/-- Characterization of `Complex.IsStrictSmoothMSubharmonicOn`. -/
theorem isStrictSmoothMSubharmonicOn_iff (m : ℕ) (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsStrictSmoothMSubharmonicOn m u Ω ↔
      ContDiffOn ℝ 2 u Ω ∧ ∀ z ∈ Ω, IsStrictHermitianGarding m (leviMatrix u z) := Iff.rfl

/-- Every strictly $C^2$ $m$-subharmonic function is $C^2$ $m$-subharmonic. -/
theorem IsStrictSmoothMSubharmonicOn.isSmoothMSubharmonicOn {m : ℕ}
    {u : EuclideanSpace ℂ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hu : IsStrictSmoothMSubharmonicOn m u Ω) : IsSmoothMSubharmonicOn m u Ω :=
  ⟨hu.1, fun z hz ↦ (hu.2 z hz).isHermitianGarding⟩

/-- Restriction of a $C^2$ $m$-subharmonic function to a subset. -/
theorem IsSmoothMSubharmonicOn.mono {m : ℕ} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))} (hu : IsSmoothMSubharmonicOn m u Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) : IsSmoothMSubharmonicOn m u Ω₁ :=
  ⟨hu.1.mono hsub, fun z hz ↦ hu.2 z (hsub hz)⟩

/-- Restriction of a strictly $C^2$ $m$-subharmonic function to a subset. -/
theorem IsStrictSmoothMSubharmonicOn.mono {m : ℕ} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))} (hu : IsStrictSmoothMSubharmonicOn m u Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) : IsStrictSmoothMSubharmonicOn m u Ω₁ :=
  ⟨hu.1.mono hsub, fun z hz ↦ hu.2 z (hsub hz)⟩

/-- Order monotonicity of $C^2$ $m$-subharmonicity: every $C^2$ $m_2$-subharmonic function is
$m_1$-subharmonic for `m₁ ≤ m₂`. -/
theorem IsSmoothMSubharmonicOn.mono_order {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hu : IsSmoothMSubharmonicOn m₂ u Ω) : IsSmoothMSubharmonicOn m₁ u Ω :=
  ⟨hu.1, fun z hz ↦ (hu.2 z hz).mono_order hm⟩

/-- Order monotonicity of strict $C^2$ $m$-subharmonicity. -/
theorem IsStrictSmoothMSubharmonicOn.mono_order {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hu : IsStrictSmoothMSubharmonicOn m₂ u Ω) : IsStrictSmoothMSubharmonicOn m₁ u Ω :=
  ⟨hu.1, fun z hz ↦ (hu.2 z hz).mono_order hm⟩

/-- Every $C^2$ plurisubharmonic function on an open set `Ω` is $C^2$ $m$-subharmonic on `Ω`. -/
theorem isSmoothMSubharmonicOn_of_isPlurisubharmonicOn (m : ℕ)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_c2 : ContDiffOn ℝ 2 u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) :
    IsSmoothMSubharmonicOn m u Ω :=
  ⟨hu_c2, fun _ hz ↦
    isHermitianGarding_of_posSemidef m
      (posSemidef_leviMatrix_of_isPlurisubharmonicOn hΩ hu_c2 hu_psh hz)⟩

/-- Constant functions are $C^2$ $m$-subharmonic on every set. -/
theorem isSmoothMSubharmonicOn_const (m : ℕ) (c : ℝ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsSmoothMSubharmonicOn m (fun _ ↦ c) Ω :=
  ⟨contDiffOn_const, fun _ _ ↦ by rw [leviMatrix_const]; exact isHermitianGarding_zero m⟩

/-- The zero function is $C^2$ $m$-subharmonic on every set. -/
theorem isSmoothMSubharmonicOn_zero (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsSmoothMSubharmonicOn m (0 : EuclideanSpace ℂ (Fin n) → ℝ) Ω :=
  isSmoothMSubharmonicOn_const m 0 Ω

/-- The squared Euclidean norm `z ↦ ‖z‖ ^ 2` is $C^2$ $m$-subharmonic on every set. -/
theorem isSmoothMSubharmonicOn_norm_sq (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsSmoothMSubharmonicOn m (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) Ω :=
  ⟨(contDiff_norm_sq ℂ).contDiffOn, fun z _ ↦ by
    rw [leviMatrix_norm_sq]; exact isHermitianGarding_one_matrix m⟩

/-- The squared Euclidean norm `z ↦ ‖z‖ ^ 2` is strictly $C^2$ $m$-subharmonic on every set
whenever `m ≤ n`. -/
theorem isStrictSmoothMSubharmonicOn_norm_sq {m : ℕ} (hm : m ≤ n)
    (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsStrictSmoothMSubharmonicOn m (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) Ω :=
  ⟨(contDiff_norm_sq ℂ).contDiffOn, fun z _ ↦ by
    rw [leviMatrix_norm_sq]; exact isStrictHermitianGarding_one_matrix hm⟩

/-- Adding a constant preserves $C^2$ $m$-subharmonicity. -/
theorem isSmoothMSubharmonicOn_add_const {m : ℕ} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hu : IsSmoothMSubharmonicOn m u Ω) (c : ℝ) :
    IsSmoothMSubharmonicOn m (fun z ↦ u z + c) Ω :=
  ⟨hu.1.add contDiffOn_const, fun z hz ↦ by rw [leviMatrix_add_const]; exact hu.2 z hz⟩

/-- Nonnegative real scaling preserves $C^2$ $m$-subharmonicity. -/
theorem isSmoothMSubharmonicOn_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hu : IsSmoothMSubharmonicOn m u Ω) :
    IsSmoothMSubharmonicOn m (c • u) Ω :=
  ⟨hu.1.const_smul c, fun z hz ↦ by rw [leviMatrix_smul]; exact (hu.2 z hz).smul hc⟩

/-- Adding a $C^2$ plurisubharmonic function on an open set `Ω` preserves $C^2$
$m$-subharmonicity when `m ≤ n`. -/
theorem isSmoothMSubharmonicOn_add_psh {m : ℕ} (hm : m ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℂ (Fin n) → ℝ} (hu : IsSmoothMSubharmonicOn m u Ω)
    (hv_c2 : ContDiffOn ℝ 2 v Ω)
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω) :
    IsSmoothMSubharmonicOn m (u + v) Ω :=
  ⟨hu.1.add hv_c2, fun z hz ↦ by
    rw [leviMatrix_add (hu.1.contDiffAt (hΩ.mem_nhds hz)) (hv_c2.contDiffAt (hΩ.mem_nhds hz))]
    exact (hu.2 z hz).add_posSemidef hm
      (posSemidef_leviMatrix_of_isPlurisubharmonicOn hΩ hv_c2 hv_psh hz)⟩

/-- Negative witness: `z ↦ -‖z‖ ^ 2` fails to be $C^2$ $m$-subharmonic on any nonempty set
whenever `1 ≤ m` and `1 ≤ n`. -/
theorem not_isSmoothMSubharmonicOn_neg_norm_sq {m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : Ω.Nonempty) :
    ¬ IsSmoothMSubharmonicOn m (fun z : EuclideanSpace ℂ (Fin n) ↦ -‖z‖ ^ 2) Ω := by
  intro hsub
  obtain ⟨z, hz⟩ := hΩ
  have h1 := (hsub.2 z hz).2 1 le_rfl hm
  have hmat : leviMatrix (fun w : EuclideanSpace ℂ (Fin n) ↦ -‖w‖ ^ 2) z =
      ((-1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have hfun : (fun w : EuclideanSpace ℂ (Fin n) ↦ -‖w‖ ^ 2) =
        (-1 : ℝ) • fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 := by
      ext w; simp
    rw [hfun, leviMatrix_smul, leviMatrix_norm_sq]
  rw [hmat, hermitianElemSymm_smul, hermitianElemSymm_one_matrix] at h1
  have hn_pos : (0 : ℝ) < (n.choose 1 : ℝ) := by
    rw [Nat.choose_one_right]; exact Nat.cast_pos.mpr (by omega)
  linarith

end SmoothMSubharmonic

/-! ### Strongly $m$-Pseudoconvex Domains -/

section StronglyMPseudoconvexDomain

variable {n : ℕ}

/-- A bounded nonempty open domain `Ω ⊆ ℂ^n` is **strongly $m$-pseudoconvex** if there exist an
open neighborhood `U ⊇ closure Ω` and a `C²` defining function `ρ : ℂ^n → ℝ` on `U` such that
`Ω = {z ∈ U | ρ z < 0}`, `frontier Ω = {z ∈ U | ρ z = 0}`, `fderiv ℝ ρ z ≠ 0` on `frontier Ω`,
`Complex.leviMatrix ρ z` lies in the open Hermitian Gårding cone $\Gamma_m$ on `U`, and
`1 ≤ hermitianElemSymm k (Complex.leviMatrix ρ z)` for all `z ∈ Ω` and `1 ≤ k ≤ m`. -/
@[expose]
def IsStronglyMPseudoconvexDomain (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∃ (U : Set (EuclideanSpace ℂ (Fin n))) (ρ : EuclideanSpace ℂ (Fin n) → ℝ),
      IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ρ U ∧
      Ω = {z ∈ U | ρ z < 0} ∧ frontier Ω = {z ∈ U | ρ z = 0} ∧
      (∀ z ∈ frontier Ω, fderiv ℝ ρ z ≠ 0) ∧
      (∀ z ∈ U, IsStrictHermitianGarding m (leviMatrix ρ z)) ∧
      (∀ z ∈ Ω, ∀ k, 1 ≤ k → k ≤ m → 1 ≤ hermitianElemSymm k (leviMatrix ρ z))

/-- Explicit unfolding of `Complex.IsStronglyMPseudoconvexDomain`. -/
theorem isStronglyMPseudoconvexDomain_def (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsStronglyMPseudoconvexDomain m Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∃ (U : Set (EuclideanSpace ℂ (Fin n))) (ρ : EuclideanSpace ℂ (Fin n) → ℝ),
          IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ρ U ∧
          Ω = {z ∈ U | ρ z < 0} ∧ frontier Ω = {z ∈ U | ρ z = 0} ∧
          (∀ z ∈ frontier Ω, fderiv ℝ ρ z ≠ 0) ∧
          (∀ z ∈ U, IsStrictHermitianGarding m (leviMatrix ρ z)) ∧
          (∀ z ∈ Ω, ∀ k, 1 ≤ k → k ≤ m → 1 ≤ hermitianElemSymm k (leviMatrix ρ z))) := rfl

/-- Characterization of `Complex.IsStronglyMPseudoconvexDomain`. -/
theorem isStronglyMPseudoconvexDomain_iff (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsStronglyMPseudoconvexDomain m Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∃ (U : Set (EuclideanSpace ℂ (Fin n))) (ρ : EuclideanSpace ℂ (Fin n) → ℝ),
          IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ρ U ∧
          Ω = {z ∈ U | ρ z < 0} ∧ frontier Ω = {z ∈ U | ρ z = 0} ∧
          (∀ z ∈ frontier Ω, fderiv ℝ ρ z ≠ 0) ∧
          (∀ z ∈ U, IsStrictHermitianGarding m (leviMatrix ρ z)) ∧
          (∀ z ∈ Ω, ∀ k, 1 ≤ k → k ≤ m → 1 ≤ hermitianElemSymm k (leviMatrix ρ z)) := Iff.rfl

/-- Every strongly $m$-pseudoconvex domain is open. -/
theorem IsStronglyMPseudoconvexDomain.isOpen {m : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsStronglyMPseudoconvexDomain m Ω) : IsOpen Ω := hΩ.1

/-- Every strongly $m$-pseudoconvex domain is bounded. -/
theorem IsStronglyMPseudoconvexDomain.isBounded {m : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsStronglyMPseudoconvexDomain m Ω) : Bornology.IsBounded Ω := hΩ.2.1

/-- Every strongly $m$-pseudoconvex domain is nonempty. -/
theorem IsStronglyMPseudoconvexDomain.nonempty {m : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsStronglyMPseudoconvexDomain m Ω) : Ω.Nonempty := hΩ.2.2.1

/-- Order monotonicity of strong $m$-pseudoconvexity: every strongly $m_2$-pseudoconvex domain is
strongly $m_1$-pseudoconvex for `m₁ ≤ m₂`. -/
theorem IsStronglyMPseudoconvexDomain.mono_order {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsStronglyMPseudoconvexDomain m₂ Ω) :
    IsStronglyMPseudoconvexDomain m₁ Ω := by
  obtain ⟨hopen, hbdd, hne, U, ρ, hU, hcl, hρ, hsub, hfr, hgrad, hstrict, hge1⟩ := hΩ
  exact ⟨hopen, hbdd, hne, U, ρ, hU, hcl, hρ, hsub, hfr, hgrad,
    fun z hz ↦ (hstrict z hz).mono_order hm,
    fun z hz k hk1 hkm ↦ hge1 z hz k hk1 (hkm.trans hm)⟩

/-- **Euclidean ball witness**: for `1 ≤ m ≤ n` and `0 < R`, every open Euclidean ball
`Metric.ball z₀ R ⊆ ℂ^n` is a strongly $m$-pseudoconvex domain via `ρ z = ‖z - z₀‖ ^ 2 - R ^ 2`.
-/
theorem isStronglyMPseudoconvexDomain_ball {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (z₀ : EuclideanSpace ℂ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsStronglyMPseudoconvexDomain m (Metric.ball z₀ R) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x.ofLp ⟨0, by omega⟩) h
    simp at h0
  let ρ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ‖z - z₀‖ ^ 2 - R ^ 2
  have hρ_levi : ∀ z : EuclideanSpace ℂ (Fin n), leviMatrix ρ z = 1 := fun z ↦ by
    have hfun : ρ = fun w ↦ (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2 - R ^ 2) (w + (-z₀)) := by
      ext w; simp [ρ, sub_eq_add_neg]
    rw [hfun, leviMatrix_comp_add_right (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2 - R ^ 2),
      leviMatrix_norm_sq_sub_const]
  have hρ_c2 : ContDiffOn ℝ 2 ρ Set.univ :=
    ((contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const |>.contDiffOn
  have hball_eq : Metric.ball z₀ R = {z ∈ Set.univ | ρ z < 0} := by
    ext z
    simp only [Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq, Set.mem_univ, true_and, ρ,
      sub_neg]
    exact ⟨fun h ↦ sq_lt_sq' (by linarith [norm_nonneg (z - z₀)]) h,
      fun h ↦ by nlinarith [norm_nonneg (z - z₀)]⟩
  have hfr_eq : frontier (Metric.ball z₀ R) = {z ∈ Set.univ | ρ z = 0} := by
    have hfr_sph : frontier (Metric.ball z₀ R) = Metric.sphere z₀ R := by
      rw [frontier, closure_ball z₀ hR.ne', isOpen_ball.interior_eq, closedBall_sdiff_ball]
    rw [hfr_sph]
    ext z
    simp only [Metric.mem_sphere, dist_eq_norm, Set.mem_ofPred_eq, Set.mem_univ, true_and, ρ,
      sub_eq_zero]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg (z - z₀)]⟩
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, Metric.nonempty_ball.mpr hR, Set.univ, ρ,
    isOpen_univ, Set.subset_univ _, hρ_c2, hball_eq, hfr_eq, ?_, ?_, ?_⟩
  · intro z hz
    have hnorm : ‖z - z₀‖ = R := by
      rw [hfr_eq] at hz
      have hsq : ‖z - z₀‖ ^ 2 = R ^ 2 := sub_eq_zero.mp hz.2
      nlinarith [norm_nonneg (z - z₀)]
    have hd_sub : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ w - z₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n))) z :=
      (hasFDerivAt_id z).sub_const z₀
    have hd_sq : HasFDerivAt ρ ((2 : ℕ) • (innerSL ℝ (z - z₀)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)))) z :=
      (hd_sub.norm_sq).sub_const (R ^ 2)
    intro hzero
    have hval := congrArg (fun L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ ↦ L (z - z₀))
      (hd_sq.fderiv.symm.trans hzero)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply, nsmul_eq_mul,
      Nat.cast_ofNat, hnorm] at hval
    nlinarith
  · intro z _
    rw [hρ_levi z]
    exact isStrictHermitianGarding_one_matrix hmn
  · intro z _ k hk1 hkm
    rw [hρ_levi z, hermitianElemSymm_one_matrix]
    exact Nat.one_le_cast.mpr (Nat.choose_pos (hkm.trans hmn))

/-- Non-tautology witness: the empty set is never a strongly $m$-pseudoconvex domain. -/
theorem not_isStronglyMPseudoconvexDomain_empty (m : ℕ) :
    ¬ IsStronglyMPseudoconvexDomain m (∅ : Set (EuclideanSpace ℂ (Fin n))) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Non-tautology witness: for `1 ≤ n`, the whole space `Set.univ ⊆ ℂ^n` is not strongly
$m$-pseudoconvex because it is unbounded. -/
theorem not_isStronglyMPseudoconvexDomain_univ (m : ℕ) (hn : 1 ≤ n) :
    ¬ IsStronglyMPseudoconvexDomain m (Set.univ : Set (EuclideanSpace ℂ (Fin n))) := by
  intro h
  obtain ⟨C, hC⟩ := h.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  have hmem := hC (Set.mem_univ ((|C| + 1 : ℝ) • e))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), he,
    mul_one] at hmem
  linarith [le_abs_self C]

end StronglyMPseudoconvexDomain

/-! ### Complex $m$-Hessian Viscosity Subsolutions, Supersolutions, and Solutions -/

section ViscositySolutions

variable {n : ℕ}

/-- A function `u : ℂ^n → ℝ` is a **viscosity subsolution** of the complex $m$-Hessian equation
$S_m(\partial\bar\partial u) = F(z, u)$ on `Ω` if `u` is upper semicontinuous on `Ω` and for every
`z₀ ∈ Ω` and every $C^2$ upper test function `q` touching `u` from above at `z₀`,
`Complex.leviMatrix q z₀ ∈ \overline{\Gamma}_m` and `F z₀ (u z₀) ≤ complexHessianOp m q z₀`. -/
@[expose]
def IsComplexHessianViscSub (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ) : Prop :=
  UpperSemicontinuousOn u Ω ∧
    ∀ z₀ ∈ Ω, ∀ q : EuclideanSpace ℂ (Fin n) → ℝ, ContDiffAt ℝ 2 q z₀ →
      (∀ᶠ z in 𝓝 z₀, u z - q z ≤ u z₀ - q z₀) → u z₀ = q z₀ →
      IsHermitianGarding m (leviMatrix q z₀) ∧ F z₀ (u z₀) ≤ complexHessianOp m q z₀

/-- Explicit unfolding of `Complex.IsComplexHessianViscSub`. -/
theorem isComplexHessianViscSub_def (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ) :
    IsComplexHessianViscSub m Ω F u =
      (UpperSemicontinuousOn u Ω ∧
        ∀ z₀ ∈ Ω, ∀ q : EuclideanSpace ℂ (Fin n) → ℝ, ContDiffAt ℝ 2 q z₀ →
          (∀ᶠ z in 𝓝 z₀, u z - q z ≤ u z₀ - q z₀) → u z₀ = q z₀ →
          IsHermitianGarding m (leviMatrix q z₀) ∧ F z₀ (u z₀) ≤ complexHessianOp m q z₀) := rfl

/-- Characterization of `Complex.IsComplexHessianViscSub`. -/
theorem isComplexHessianViscSub_iff (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ) :
    IsComplexHessianViscSub m Ω F u ↔
      UpperSemicontinuousOn u Ω ∧
        ∀ z₀ ∈ Ω, ∀ q : EuclideanSpace ℂ (Fin n) → ℝ, ContDiffAt ℝ 2 q z₀ →
          (∀ᶠ z in 𝓝 z₀, u z - q z ≤ u z₀ - q z₀) → u z₀ = q z₀ →
          IsHermitianGarding m (leviMatrix q z₀) ∧ F z₀ (u z₀) ≤ complexHessianOp m q z₀ := Iff.rfl

/-- A function `u : ℂ^n → ℝ` is a **viscosity supersolution** of the complex $m$-Hessian equation
$S_m(\partial\bar\partial u) = F(z, u)$ on `Ω` if `u` is lower semicontinuous on `Ω` and for every
`z₀ ∈ Ω` and every $C^2$ lower test function `q` touching `u` from below at `z₀` whose complex
Hessian lies in $\overline{\Gamma}_m$, `complexHessianOp m q z₀ ≤ F z₀ (u z₀)`. -/
@[expose]
def IsComplexHessianViscSuper (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ) : Prop :=
  LowerSemicontinuousOn u Ω ∧
    ∀ z₀ ∈ Ω, ∀ q : EuclideanSpace ℂ (Fin n) → ℝ, ContDiffAt ℝ 2 q z₀ →
      (∀ᶠ z in 𝓝 z₀, q z - u z ≤ q z₀ - u z₀) → q z₀ = u z₀ →
      IsHermitianGarding m (leviMatrix q z₀) → complexHessianOp m q z₀ ≤ F z₀ (u z₀)

/-- Explicit unfolding of `Complex.IsComplexHessianViscSuper`. -/
theorem isComplexHessianViscSuper_def (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ) :
    IsComplexHessianViscSuper m Ω F u =
      (LowerSemicontinuousOn u Ω ∧
        ∀ z₀ ∈ Ω, ∀ q : EuclideanSpace ℂ (Fin n) → ℝ, ContDiffAt ℝ 2 q z₀ →
          (∀ᶠ z in 𝓝 z₀, q z - u z ≤ q z₀ - u z₀) → q z₀ = u z₀ →
          IsHermitianGarding m (leviMatrix q z₀) → complexHessianOp m q z₀ ≤ F z₀ (u z₀)) := rfl

/-- Characterization of `Complex.IsComplexHessianViscSuper`. -/
theorem isComplexHessianViscSuper_iff (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ) :
    IsComplexHessianViscSuper m Ω F u ↔
      LowerSemicontinuousOn u Ω ∧
        ∀ z₀ ∈ Ω, ∀ q : EuclideanSpace ℂ (Fin n) → ℝ, ContDiffAt ℝ 2 q z₀ →
          (∀ᶠ z in 𝓝 z₀, q z - u z ≤ q z₀ - u z₀) → q z₀ = u z₀ →
          IsHermitianGarding m (leviMatrix q z₀) → complexHessianOp m q z₀ ≤ F z₀ (u z₀) := Iff.rfl

/-- A function `u : ℂ^n → ℝ` is a **viscosity solution** of the complex $m$-Hessian equation
$S_m(\partial\bar\partial u) = F(z, u)$ on `Ω` if it is simultaneously a viscosity subsolution and
a viscosity supersolution on `Ω`. -/
@[expose]
def IsComplexHessianViscSol (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ) : Prop :=
  IsComplexHessianViscSub m Ω F u ∧ IsComplexHessianViscSuper m Ω F u

/-- Explicit unfolding of `Complex.IsComplexHessianViscSol`. -/
theorem isComplexHessianViscSol_def (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ) :
    IsComplexHessianViscSol m Ω F u =
      (IsComplexHessianViscSub m Ω F u ∧ IsComplexHessianViscSuper m Ω F u) := rfl

/-- Characterization of `Complex.IsComplexHessianViscSol`. -/
theorem isComplexHessianViscSol_iff (m : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ) :
    IsComplexHessianViscSol m Ω F u ↔
      IsComplexHessianViscSub m Ω F u ∧ IsComplexHessianViscSuper m Ω F u := Iff.rfl

/-- Every viscosity solution is a viscosity subsolution. -/
theorem IsComplexHessianViscSol.viscSub {m : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (h : IsComplexHessianViscSol m Ω F u) : IsComplexHessianViscSub m Ω F u := h.1

/-- Every viscosity solution is a viscosity supersolution. -/
theorem IsComplexHessianViscSol.viscSuper {m : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (h : IsComplexHessianViscSol m Ω F u) : IsComplexHessianViscSuper m Ω F u := h.2

/-- If `f - g` attains a local maximum at `z₀` and both `f, g` are `C²` at `z₀`, then
`leviMatrix g z₀ - leviMatrix f z₀` is Hermitian positive semidefinite. -/
private lemma posSemidef_leviMatrix_sub_of_isLocalMax
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} {z₀ : EuclideanSpace ℂ (Fin n)}
    (hf : ContDiffAt ℝ 2 f z₀) (hg : ContDiffAt ℝ 2 g z₀)
    (hmax : ∀ᶠ z in 𝓝 z₀, f z - g z ≤ f z₀ - g z₀) :
    (leviMatrix g z₀ - leviMatrix f z₀).PosSemidef := by
  have hloc : IsLocalMax (f - g) z₀ := hmax
  have hf_neg : ContDiffAt ℝ 2 (-f) z₀ := hf.neg
  have hfg_sub : ContDiffAt ℝ 2 (f - g) z₀ := hf.sub hg
  have hsub_mat : leviMatrix g z₀ - leviMatrix f z₀ = leviMatrix (g - f) z₀ := by
    have hadd := leviMatrix_add hg hf_neg
    have hneg : leviMatrix (-f) z₀ = -leviMatrix f z₀ := by
      ext i j; simp [leviMatrix_apply, TauCeti.leviForm_neg]
    rw [sub_eq_add_neg, ← hneg, ← hadd, ← sub_eq_add_neg]
  rw [hsub_mat, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_leviMatrix (hg.sub hf), fun v ↦ ?_⟩
  rw [Complex.le_def, dotProduct_leviMatrix_mulVec]
  have hgf : g - f = -(f - g) := by ext w; simp
  rw [hgf, TauCeti.leviForm_neg]
  have hre : (TauCeti.leviForm (f - g) z₀ (WithLp.toLp 2 v) (WithLp.toLp 2 v)).re ≤ 0 :=
    TauCeti.re_leviForm_nonpos_of_isLocalMax hfg_sub hloc (WithLp.toLp 2 v)
  have hdiag := TauCeti.leviForm_apply_self hfg_sub (WithLp.toLp 2 v)
  refine ⟨by simpa using neg_nonneg.mpr hre, ?_⟩
  simp only [LinearMap.neg_apply, Complex.neg_im, Complex.zero_im]
  rw [hdiag, Complex.ofReal_im, neg_zero]

/-- **`C²` equivalence for complex $m$-Hessian viscosity subsolutions**: on an open set `Ω`, a
`C²` function `u` is a viscosity subsolution of $S_m(\partial\bar\partial u) = F(z, u)$ if and only
if `u` is $C^2$ $m$-subharmonic on `Ω` and satisfies `F z (u z) ≤ complexHessianOp m u z`
pointwise on `Ω`. -/
theorem isComplexHessianViscSub_iff_of_contDiffOn {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) :
    IsComplexHessianViscSub m Ω F u ↔
      IsSmoothMSubharmonicOn m u Ω ∧ ∀ z ∈ Ω, F z (u z) ≤ complexHessianOp m u z := by
  constructor
  · intro hsub
    refine ⟨⟨hu, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
    · exact (hsub.2 z hz u (hu.contDiffAt (hΩ.mem_nhds hz))
        (Eventually.of_forall fun _ ↦ by simp) rfl).1
    · exact (hsub.2 z hz u (hu.contDiffAt (hΩ.mem_nhds hz))
        (Eventually.of_forall fun _ ↦ by simp) rfl).2
  · rintro ⟨hsm, hF⟩
    refine ⟨hu.continuousOn.upperSemicontinuousOn, fun z₀ hz₀ q hq hmax _ ↦ ?_⟩
    have hu_at : ContDiffAt ℝ 2 u z₀ := hu.contDiffAt (hΩ.mem_nhds hz₀)
    have hpsd : (leviMatrix q z₀ - leviMatrix u z₀).PosSemidef :=
      posSemidef_leviMatrix_sub_of_isLocalMax hu_at hq hmax
    have hsplit : leviMatrix q z₀ = leviMatrix u z₀ + (leviMatrix q z₀ - leviMatrix u z₀) := by
      abel
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      exact (hsm.2 z₀ hz₀).add_posSemidef hmn hpsd
    · calc F z₀ (u z₀)
          ≤ complexHessianOp m u z₀ := hF z₀ hz₀
        _ = hermitianElemSymm m (leviMatrix u z₀) := rfl
        _ ≤ hermitianElemSymm m (leviMatrix u z₀ + (leviMatrix q z₀ - leviMatrix u z₀)) :=
            hermitianElemSymm_le_add_posSemidef hm1 le_rfl hmn (hsm.2 z₀ hz₀) hpsd
        _ = complexHessianOp m q z₀ := by rw [← hsplit, complexHessianOp_def]

/-- **`C²` equivalence for complex $m$-Hessian viscosity supersolutions**: on an open set `Ω`, a
`C²` function `u` is a viscosity supersolution of $S_m(\partial\bar\partial u) = F(z, u)$ if and
only if `complexHessianOp m u z ≤ F z (u z)` at every `z ∈ Ω` where
`Complex.leviMatrix u z ∈ \overline{\Gamma}_m`. -/
theorem isComplexHessianViscSuper_iff_of_contDiffOn {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) :
    IsComplexHessianViscSuper m Ω F u ↔
      ∀ z ∈ Ω, IsHermitianGarding m (leviMatrix u z) → complexHessianOp m u z ≤ F z (u z) := by
  constructor
  · intro hsup z hz hG
    exact hsup.2 z hz u (hu.contDiffAt (hΩ.mem_nhds hz))
      (Eventually.of_forall fun _ ↦ by simp) rfl hG
  · intro himp
    refine ⟨hu.continuousOn.lowerSemicontinuousOn, fun z₀ hz₀ q hq hmax _ hGq ↦ ?_⟩
    have hu_at : ContDiffAt ℝ 2 u z₀ := hu.contDiffAt (hΩ.mem_nhds hz₀)
    have hpsd : (leviMatrix u z₀ - leviMatrix q z₀).PosSemidef :=
      posSemidef_leviMatrix_sub_of_isLocalMax hq hu_at hmax
    have hsplit : leviMatrix u z₀ = leviMatrix q z₀ + (leviMatrix u z₀ - leviMatrix q z₀) := by
      abel
    have hGu : IsHermitianGarding m (leviMatrix u z₀) := by
      rw [hsplit]
      exact hGq.add_posSemidef hmn hpsd
    calc complexHessianOp m q z₀
        = hermitianElemSymm m (leviMatrix q z₀) := rfl
      _ ≤ hermitianElemSymm m (leviMatrix q z₀ + (leviMatrix u z₀ - leviMatrix q z₀)) :=
          hermitianElemSymm_le_add_posSemidef hm1 le_rfl hmn hGq hpsd
      _ = complexHessianOp m u z₀ := by rw [← hsplit, complexHessianOp_def]
      _ ≤ F z₀ (u z₀) := himp z₀ hz₀ hGu

/-- **`C²` equivalence for complex $m$-Hessian viscosity solutions**: on an open set `Ω`, a `C²`
function `u` is a viscosity solution of $S_m(\partial\bar\partial u) = F(z, u)$ if and only if `u`
is $C^2$ $m$-subharmonic on `Ω` and solves `complexHessianOp m u z = F z (u z)` classically on
`Ω`. -/
theorem isComplexHessianViscSol_iff_of_contDiffOn {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) :
    IsComplexHessianViscSol m Ω F u ↔
      IsSmoothMSubharmonicOn m u Ω ∧ ∀ z ∈ Ω, complexHessianOp m u z = F z (u z) := by
  rw [isComplexHessianViscSol_iff, isComplexHessianViscSub_iff_of_contDiffOn hm1 hmn hΩ hu,
    isComplexHessianViscSuper_iff_of_contDiffOn hm1 hmn hΩ hu]
  constructor
  · rintro ⟨⟨hsm, hle⟩, hge⟩
    exact ⟨hsm, fun z hz ↦ le_antisymm (hge z hz (hsm.2 z hz)) (hle z hz)⟩
  · rintro ⟨hsm, heq⟩
    exact ⟨⟨hsm, fun z hz ↦ (heq z hz).ge⟩, fun z hz _ ↦ (heq z hz).le⟩

/-- Positive viscosity-solution witness: `z ↦ ‖z‖ ^ 2` is a viscosity solution of
$S_m(\partial\bar\partial u) = \binom{n}{m}$ on any open set `Ω ⊆ ℂ^n` (`1 ≤ m ≤ n`). -/
theorem isComplexHessianViscSol_norm_sq {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) :
    IsComplexHessianViscSol m Ω (fun _ _ ↦ (n.choose m : ℝ))
      (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) := by
  rw [isComplexHessianViscSol_iff_of_contDiffOn hm1 hmn hΩ (contDiff_norm_sq ℂ).contDiffOn]
  exact ⟨isSmoothMSubharmonicOn_norm_sq m Ω, fun z _ ↦ complexHessianOp_norm_sq m z⟩

/-- Negative viscosity-subsolution witness: `z ↦ -‖z‖ ^ 2` is not a viscosity subsolution for any
right-hand side `F` on a nonempty open set `Ω ⊆ ℂ^n` (`1 ≤ m ≤ n`). -/
theorem not_isComplexHessianViscSub_neg_norm_sq {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ) :
    ¬ IsComplexHessianViscSub m Ω F (fun z : EuclideanSpace ℂ (Fin n) ↦ -‖z‖ ^ 2) := by
  rw [isComplexHessianViscSub_iff_of_contDiffOn hm1 hmn hΩ (contDiff_norm_sq ℂ).neg.contDiffOn]
  exact fun ⟨hsm, _⟩ ↦ not_isSmoothMSubharmonicOn_neg_norm_sq hm1 (hm1.trans hmn) hne hsm

end ViscositySolutions

end Complex
