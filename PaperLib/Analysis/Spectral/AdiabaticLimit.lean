/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.FormPerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.Spectral.CompactCoercive
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Adiabatic Spectral Splitting, Monotonicity, and Variational Convergence

Variational spectral analysis of the adiabatic quadratic-form pencil
`adiabaticForm qTemp qSpat a = (a ^ 2) • qTemp + qSpat` on real vector and Hilbert spaces:

* **Adiabatic pencil, pullback inner-product form, and diagonal null submodule**:
  `LinearMap.BilinForm.adiabaticForm`, `LinearMap.BilinForm.innerBilin`,
  `LinearMap.BilinForm.adiabaticEig`, `LinearMap.BilinForm.spatialEig`,
  `LinearMap.BilinForm.temporalEig`, `LinearMap.BilinForm.limitEig`, quadratic Cauchy–Schwarz
  (`sq_apply_le_mul_self_of_isNonnegOn`), and the diagonal null submodule
  `LinearMap.BilinForm.diagKer` (`{u | q u u = 0} = LinearMap.ker q`) with norm-closedness for
  bounded symmetric nonnegative forms.
* **Domain hierarchy and adiabatic-limit upper bounds**: `adiabaticEig_le_spatialEig`,
  `adiabaticEig_le_temporalEig`, `spatialEig_le_limitEig`, and `adiabaticEig_le_limitEig`, plus
  dimension sufficiency helpers (`courantFischerSet_nonempty_of_le_finrank`,
  `courantFischerSet_nonempty_of_not_finiteDimensional`).
* **Coupling monotonicity**: `monotoneOn_courantFischer_adiabaticForm`,
  `monotoneOn_adiabaticEig`, `monotoneOn_spatialEig`, `monotoneOn_temporalEig`, and negated
  antitone counterparts (`antitoneOn_neg_adiabaticEig`, `antitoneOn_neg_spatialEig`,
  `antitoneOn_neg_temporalEig`).
* **Temporal branch divergence**: `mul_courantFischer_le_temporalEig`,
  `tendsto_temporalEig_atTop`, `tendsto_temporalEig_atTop_of_coercive`, and
  `tendsto_neg_temporalEig_atBot`.
* **Finite-rank variational attainment and exact adiabatic convergence**:
  `exists_b_orthonormal_eigenvecs_eq_courantFischer` (without assuming dense range of `J`),
  weak lower semicontinuity (`le_of_tendsto_toWeakSpace_of_bounded_bilin`), and the convergence
  theorems (under standard Lean axioms)
  convergence theorems `tendsto_adiabaticEig_eq_limitEig`, `tendsto_spatialEig_eq_limitEig`,
  `tendsto_neg_adiabaticEig_eq_neg_limitEig`, and `tendsto_neg_spatialEig_eq_neg_limitEig`.
* **Two-dimensional Euclidean witnesses**: `adiabaticWitnessTempForm`,
  `adiabaticWitnessSpatForm`, `witness_adiabaticLimit_euclidean2` demonstrating strict branch
  crossing, monotonicity, temporal divergence, and exact convergence on
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* Definitions & null submodule: `LinearMap.BilinForm.adiabaticForm`,
  `LinearMap.BilinForm.innerBilin`, `LinearMap.BilinForm.adiabaticEig`,
  `LinearMap.BilinForm.spatialEig`, `LinearMap.BilinForm.temporalEig`,
  `LinearMap.BilinForm.limitEig`, `LinearMap.BilinForm.diagKer`,
  `LinearMap.BilinForm.isPosDefOn_innerBilin_of_injective`,
  `LinearMap.BilinForm.sq_apply_le_mul_self_of_isNonnegOn`,
  `LinearMap.BilinForm.diagKer_eq_ker`, `LinearMap.BilinForm.isClosed_diagKer_of_bound`.
* Hierarchy, monotonicity & temporal divergence:
  `LinearMap.BilinForm.courantFischerSet_nonempty_of_le_finrank`,
  `LinearMap.BilinForm.courantFischerSet_nonempty_of_not_finiteDimensional`,
  `LinearMap.BilinForm.adiabaticEig_le_spatialEig`,
  `LinearMap.BilinForm.adiabaticEig_le_temporalEig`,
  `LinearMap.BilinForm.spatialEig_le_limitEig`, `LinearMap.BilinForm.adiabaticEig_le_limitEig`,
  `LinearMap.BilinForm.monotoneOn_courantFischer_adiabaticForm`,
  `LinearMap.BilinForm.monotoneOn_adiabaticEig`, `LinearMap.BilinForm.monotoneOn_spatialEig`,
  `LinearMap.BilinForm.monotoneOn_temporalEig`,
  `LinearMap.BilinForm.mul_courantFischer_le_temporalEig`,
  `LinearMap.BilinForm.tendsto_temporalEig_atTop`,
  `LinearMap.BilinForm.tendsto_temporalEig_atTop_of_coercive`.
* Variational attainment & adiabatic convergence:
  `LinearMap.BilinForm.exists_b_orthonormal_eigenvecs_eq_courantFischer`,
  `LinearMap.BilinForm.tendsto_adiabaticEig_eq_limitEig`,
  `LinearMap.BilinForm.tendsto_spatialEig_eq_limitEig`,
  `LinearMap.BilinForm.tendsto_neg_adiabaticEig_eq_neg_limitEig`,
  `LinearMap.BilinForm.tendsto_neg_spatialEig_eq_neg_limitEig`.
* Concrete Euclidean witnesses: `LinearMap.BilinForm.adiabaticWitnessTempForm`,
  `LinearMap.BilinForm.adiabaticWitnessSpatForm`,
  `LinearMap.BilinForm.adiabaticWitnessKerSubmodule`,
  `LinearMap.BilinForm.adiabaticWitnessTempSubmodule`,
  `LinearMap.BilinForm.witness_adiabaticLimit_euclidean2`.
-/

@[expose] public section

open Filter Topology
open LinearMap (BilinForm)
open scoped ENNReal InnerProductSpace

namespace LinearMap.BilinForm

/-! ### Adiabatic Bilinear Pencil, Pullback Inner Product, and Eigenvalue Branches -/

section Definitions

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The one-parameter adiabatic bilinear form `(a ^ 2) • qTemp + qSpat`. -/
noncomputable def adiabaticForm (qTemp qSpat : BilinForm ℝ X) (a : ℝ) : BilinForm ℝ X :=
  (a ^ 2) • qTemp + qSpat

lemma adiabaticForm_def (qTemp qSpat : BilinForm ℝ X) (a : ℝ) :
    adiabaticForm qTemp qSpat a = (a ^ 2) • qTemp + qSpat := rfl

@[simp, grind =]
lemma adiabaticForm_apply (qTemp qSpat : BilinForm ℝ X) (a : ℝ) (u v : X) :
    adiabaticForm qTemp qSpat a u v = a ^ 2 * qTemp u v + qSpat u v := by
  simp [adiabaticForm]

@[simp, grind =]
lemma adiabaticForm_zero (qTemp qSpat : BilinForm ℝ X) :
    adiabaticForm qTemp qSpat 0 = qSpat := by
  ext u v; simp

@[simp, grind =]
lemma adiabaticForm_neg (qTemp qSpat : BilinForm ℝ X) (a : ℝ) :
    adiabaticForm qTemp qSpat (-a) = adiabaticForm qTemp qSpat a := by
  ext u v; simp

lemma adiabaticForm_isSymm {qTemp qSpat : BilinForm ℝ X} (hTemp : qTemp.IsSymm)
    (hSpat : qSpat.IsSymm) (a : ℝ) :
    (adiabaticForm qTemp qSpat a).IsSymm :=
  (hTemp.smul (a ^ 2)).add hSpat

lemma adiabaticForm_isNonnegOn {qTemp qSpat : BilinForm ℝ X} {U : Submodule ℝ X}
    (hTemp : qTemp.IsNonnegOn U) (hSpat : qSpat.IsNonnegOn U) (a : ℝ) :
    (adiabaticForm qTemp qSpat a).IsNonnegOn U := fun u hu ↦ by
  rw [adiabaticForm_apply]
  exact add_nonneg (mul_nonneg (sq_nonneg a) (hTemp u hu)) (hSpat u hu)

/-- The `k`-th (0-indexed) ambient adiabatic Courant–Fischer eigenvalue on `⊤`. -/
noncomputable def adiabaticEig (qTemp qSpat b : BilinForm ℝ X) (a : ℝ) (k : ℕ) : ℝ :=
  (adiabaticForm qTemp qSpat a).courantFischer b ⊤ k

lemma adiabaticEig_def (qTemp qSpat b : BilinForm ℝ X) (a : ℝ) (k : ℕ) :
    adiabaticEig qTemp qSpat b a k = (adiabaticForm qTemp qSpat a).courantFischer b ⊤ k := rfl

@[grind =]
lemma adiabaticEig_apply (qTemp qSpat b : BilinForm ℝ X) (a : ℝ) (k : ℕ) :
    adiabaticEig qTemp qSpat b a k = (adiabaticForm qTemp qSpat a).courantFischer b ⊤ k := rfl

/-- The `k`-th (0-indexed) spatial adiabatic Courant–Fischer eigenvalue on `V_spat`. -/
noncomputable def spatialEig (qTemp qSpat b : BilinForm ℝ X) (V_spat : Submodule ℝ X)
    (a : ℝ) (k : ℕ) : ℝ :=
  (adiabaticForm qTemp qSpat a).courantFischer b V_spat k

lemma spatialEig_def (qTemp qSpat b : BilinForm ℝ X) (V_spat : Submodule ℝ X)
    (a : ℝ) (k : ℕ) :
    spatialEig qTemp qSpat b V_spat a k =
      (adiabaticForm qTemp qSpat a).courantFischer b V_spat k := rfl

@[grind =]
lemma spatialEig_apply (qTemp qSpat b : BilinForm ℝ X) (V_spat : Submodule ℝ X)
    (a : ℝ) (k : ℕ) :
    spatialEig qTemp qSpat b V_spat a k =
      (adiabaticForm qTemp qSpat a).courantFischer b V_spat k := rfl

/-- The `k`-th (0-indexed) temporal adiabatic Courant–Fischer eigenvalue on `V_temp`. -/
noncomputable def temporalEig (qTemp qSpat b : BilinForm ℝ X) (V_temp : Submodule ℝ X)
    (a : ℝ) (k : ℕ) : ℝ :=
  (adiabaticForm qTemp qSpat a).courantFischer b V_temp k

lemma temporalEig_def (qTemp qSpat b : BilinForm ℝ X) (V_temp : Submodule ℝ X)
    (a : ℝ) (k : ℕ) :
    temporalEig qTemp qSpat b V_temp a k =
      (adiabaticForm qTemp qSpat a).courantFischer b V_temp k := rfl

@[grind =]
lemma temporalEig_apply (qTemp qSpat b : BilinForm ℝ X) (V_temp : Submodule ℝ X)
    (a : ℝ) (k : ℕ) :
    temporalEig qTemp qSpat b V_temp a k =
      (adiabaticForm qTemp qSpat a).courantFischer b V_temp k := rfl

/-- The `k`-th (0-indexed) reduced adiabatic-limit Courant–Fischer eigenvalue of `qSpat` on
`V_ker`. -/
noncomputable def limitEig (qSpat b : BilinForm ℝ X) (V_ker : Submodule ℝ X) (k : ℕ) : ℝ :=
  qSpat.courantFischer b V_ker k

lemma limitEig_def (qSpat b : BilinForm ℝ X) (V_ker : Submodule ℝ X) (k : ℕ) :
    limitEig qSpat b V_ker k = qSpat.courantFischer b V_ker k := rfl

@[grind =]
lemma limitEig_apply (qSpat b : BilinForm ℝ X) (V_ker : Submodule ℝ X) (k : ℕ) :
    limitEig qSpat b V_ker k = qSpat.courantFischer b V_ker k := rfl

end Definitions

section InnerBilin

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pullback bilinear form `u v ↦ ⟪J u, J v⟫_ℝ` along a continuous linear operator `J : V →L[ℝ] H`.
-/
noncomputable def innerBilin (J : V →L[ℝ] H) : BilinForm ℝ V :=
  (innerSL ℝ (E := H)).toBilinForm.comp J.toLinearMap J.toLinearMap

lemma innerBilin_def (J : V →L[ℝ] H) :
    innerBilin J = (innerSL ℝ (E := H)).toBilinForm.comp J.toLinearMap J.toLinearMap := rfl

@[simp, grind =]
lemma innerBilin_apply (J : V →L[ℝ] H) (u v : V) :
    innerBilin J u v = ⟪J u, J v⟫_ℝ := rfl

lemma innerBilin_self (J : V →L[ℝ] H) (u : V) :
    innerBilin J u u = ‖J u‖ ^ 2 := by
  rw [innerBilin_apply, real_inner_self_eq_norm_sq]

/-- Symmetry of the pullback inner-product bilinear form `innerBilin J`. -/
lemma innerBilin_isSymm (J : V →L[ℝ] H) : (innerBilin J).IsSymm :=
  ⟨fun u v ↦ by rw [innerBilin_apply, innerBilin_apply, real_inner_comm]⟩

/-- Nonnegativity of `innerBilin J` on any submodule `U ≤ V`. -/
lemma innerBilin_isNonnegOn (J : V →L[ℝ] H) (U : Submodule ℝ V) :
    (innerBilin J).IsNonnegOn U := fun u _ ↦ by
  rw [innerBilin_self]; positivity

/-- When `J : V →L[ℝ] H` is injective, `innerBilin J` is strictly positive definite on every
submodule `U ≤ V`. -/
theorem isPosDefOn_innerBilin_of_injective {J : V →L[ℝ] H} (hJ : Function.Injective J)
    (U : Submodule ℝ V) :
    (innerBilin J).IsPosDefOn U := fun u _ hune ↦ by
  rw [innerBilin_self]
  have hJu : J u ≠ 0 := fun h0 ↦ hune (hJ (by rwa [map_zero]))
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hJu)

end InnerBilin

/-! ### Quadratic Cauchy–Schwarz Inequality and Diagonal Null Submodule -/

section DiagKer

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Quadratic Cauchy–Schwarz inequality for a symmetric bilinear form `q` that is nonnegative on
`U`: `(q u v) ^ 2 ≤ q u u * q v v` for all `u, v ∈ U`. -/
theorem sq_apply_le_mul_self_of_isNonnegOn {q : BilinForm ℝ X} {U : Submodule ℝ X}
    (hsymm : q.IsSymm) (hnonneg : q.IsNonnegOn U) {u v : X} (hu : u ∈ U) (hv : v ∈ U) :
    (q u v) ^ 2 ≤ q u u * q v v := by
  have hquad : ∀ t : ℝ, 0 ≤ q u u + 2 * t * q u v + t ^ 2 * q v v := fun t ↦ by
    have h0 := hnonneg (u + t • v) (U.add_mem hu (U.smul_mem t hv))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsymm.eq v u] at h0
    linarith
  rcases eq_or_lt_of_le (hnonneg v hv) with hv0 | hv_pos
  · rw [← hv0, mul_zero]
    have hquv : q u v = 0 := by
      by_contra hne
      have hspec := hquad (-(q u u + 1) / (2 * q u v))
      rw [← hv0, mul_zero, add_zero] at hspec
      have h2 : 2 * q u v ≠ 0 := mul_ne_zero two_ne_zero hne
      have hmul : 2 * (-(q u u + 1) / (2 * q u v)) * q u v = -(q u u + 1) := by field_simp [h2]
      linarith
    simp [hquv]
  · have hspec := hquad (-q u v / q v v)
    have hmul : q v v * (q u u + 2 * (-q u v / q v v) * q u v + (-q u v / q v v) ^ 2 * q v v) =
        q u u * q v v - (q u v) ^ 2 := by field_simp [hv_pos.ne']; ring
    nlinarith [mul_nonneg hv_pos.le hspec]

/-- For a symmetric nonnegative bilinear form `q` on `⊤`, `q u u = 0` iff `q u v = 0` for every
`v : X`. -/
theorem apply_self_eq_zero_iff_forall_eq_zero {q : BilinForm ℝ X}
    (hsymm : q.IsSymm) (hnonneg : q.IsNonnegOn ⊤) (u : X) :
    q u u = 0 ↔ ∀ v : X, q u v = 0 := by
  refine ⟨fun hu0 v ↦ ?_, fun hall ↦ hall u⟩
  have hcs := sq_apply_le_mul_self_of_isNonnegOn hsymm hnonneg (u := u) (v := v) trivial trivial
  rw [hu0, zero_mul] at hcs
  exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))

/-- The diagonal null submodule `{u : X | q u u = 0}` of a symmetric nonnegative bilinear form
`q : BilinForm ℝ X`. -/
def diagKer (q : BilinForm ℝ X) (hsymm : q.IsSymm) (hnonneg : q.IsNonnegOn ⊤) :
    Submodule ℝ X where
  carrier := {u : X | q u u = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    have hu' := (apply_self_eq_zero_iff_forall_eq_zero hsymm hnonneg u).mp hu
    have hv' := (apply_self_eq_zero_iff_forall_eq_zero hsymm hnonneg v).mp hv
    simp [map_add, LinearMap.add_apply, hu', hv']
  smul_mem' c {u} hu := by
    have hu0 : q u u = 0 := hu
    change q (c • u) (c • u) = 0
    rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, hu0, mul_zero, mul_zero]

lemma diagKer_def (q : BilinForm ℝ X) (hsymm : q.IsSymm) (hnonneg : q.IsNonnegOn ⊤) :
    (q.diagKer hsymm hnonneg : Set X) = {u : X | q u u = 0} := rfl

@[simp, grind =]
lemma mem_diagKer_iff (q : BilinForm ℝ X) (hsymm : q.IsSymm) (hnonneg : q.IsNonnegOn ⊤) (u : X) :
    u ∈ q.diagKer hsymm hnonneg ↔ q u u = 0 := Iff.rfl

/-- `q.diagKer hsymm hnonneg` coincides with `LinearMap.ker q`. -/
theorem diagKer_eq_ker (q : BilinForm ℝ X) (hsymm : q.IsSymm) (hnonneg : q.IsNonnegOn ⊤) :
    q.diagKer hsymm hnonneg = LinearMap.ker q := by
  ext u
  rw [mem_diagKer_iff, apply_self_eq_zero_iff_forall_eq_zero hsymm hnonneg, LinearMap.mem_ker,
    LinearMap.ext_iff]
  simp

/-- Closedness of `diagKer` whenever the quadratic functional `u ↦ q u u` is continuous. -/
lemma isClosed_diagKer_of_continuous {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] {q : BilinForm ℝ Y} (hsymm : q.IsSymm) (hnonneg : q.IsNonnegOn ⊤)
    (hcont : Continuous (fun u : Y ↦ q u u)) :
    IsClosed (q.diagKer hsymm hnonneg : Set Y) :=
  isClosed_eq hcont continuous_const

/-- On a seminormed real space, a symmetric nonnegative bilinear form bounded by `C * ‖u‖ * ‖v‖`
has a norm-closed diagonal null submodule `diagKer`. -/
theorem isClosed_diagKer_of_bound {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q : BilinForm ℝ Y} (hsymm : q.IsSymm) (hnonneg : q.IsNonnegOn ⊤) {C : ℝ}
    (hbound : ∀ u v : Y, |q u v| ≤ C * ‖u‖ * ‖v‖) :
    IsClosed (q.diagKer hsymm hnonneg : Set Y) := by
  let qCLM : Y →L[ℝ] Y →L[ℝ] ℝ :=
    LinearMap.mkContinuousOfOneSidedBound q C fun u v ↦ (le_abs_self _).trans (hbound u v)
  exact isClosed_diagKer_of_continuous hsymm hnonneg
    (qCLM.continuous₂.comp (continuous_id.prodMk continuous_id))

end DiagKer

/-! ### Dimension Sufficiency and Part 1: Adiabatic Hierarchy and Limit Upper Bounds -/

section UpperBounds

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- If `U` is finite-dimensional with `k + 1 ≤ Module.finrank ℝ U`, then
`(a.courantFischerSet b U k)` is nonempty. -/
lemma courantFischerSet_nonempty_of_le_finrank (a b : BilinForm ℝ X) (U : Submodule ℝ X)
    [Module.Finite ℝ U] {k : ℕ} (hk : k + 1 ≤ Module.finrank ℝ U) :
    (a.courantFischerSet b U k).Nonempty := by
  obtain ⟨W, hWU, hFin, hDim⟩ := exists_submodule_le_finrank_eq hk
  exact ⟨a.subspaceRayleighSup b W, W, ⟨hWU, hFin, hDim⟩, rfl⟩

/-- If `U` is infinite-dimensional (`¬ Module.Finite ℝ U`), then `(a.courantFischerSet b U k)` is
nonempty for every `k : ℕ`. -/
lemma courantFischerSet_nonempty_of_not_finiteDimensional (a b : BilinForm ℝ X)
    (U : Submodule ℝ X) (hinf : ¬ Module.Finite ℝ U) (k : ℕ) :
    (a.courantFischerSet b U k).Nonempty := by
  have hrank : ((k + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ U := by
    refine Cardinal.natCast_lt_aleph0.le.trans ?_
    by_contra! hlt
    exact hinf (Module.rank_lt_aleph0_iff.mp hlt)
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hrank
  let g : Fin (k + 1) → X := fun i ↦ (f i).1
  have hli : LinearIndependent ℝ g := hf.map' U.subtype U.ker_subtype
  refine ⟨a.subspaceRayleighSup b (Submodule.span ℝ (Set.range g)),
    Submodule.span ℝ (Set.range g),
    ⟨Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (f i).2),
      Module.Finite.span_of_finite ℝ (Set.finite_range g),
      by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, rfl⟩

private lemma courantFischerSet_nonempty_transfer {a₁ b₁ a₂ b₂ : BilinForm ℝ X}
    {U₁ U₂ : Submodule ℝ X} {k : ℕ} (hU : U₁ ≤ U₂)
    (hne : (a₁.courantFischerSet b₁ U₁ k).Nonempty) :
    (a₂.courantFischerSet b₂ U₂ k).Nonempty := by
  obtain ⟨_, W, ⟨hWU₁, hFin, hDim⟩, rfl⟩ := hne
  exact ⟨a₂.subspaceRayleighSup b₂ W, W, ⟨hWU₁.trans hU, hFin, hDim⟩, rfl⟩

/-- Nonnegativity of `adiabaticEig` when `qTemp` and `qSpat` are nonnegative and `b` is strictly
positive definite on `⊤`. -/
lemma adiabaticEig_nonneg {qTemp qSpat b : BilinForm ℝ X}
    (hTemp : qTemp.IsNonnegOn ⊤) (hSpat : qSpat.IsNonnegOn ⊤) (hb : b.IsPosDefOn ⊤)
    (a : ℝ) (k : ℕ) :
    0 ≤ adiabaticEig qTemp qSpat b a k :=
  courantFischer_nonneg (adiabaticForm_isNonnegOn hTemp hSpat a) hb k

/-- Ambient-to-spatial domain monotonicity: `adiabaticEig qTemp qSpat b a k ≤ spatialEig ...`. -/
theorem adiabaticEig_le_spatialEig {qTemp qSpat b : BilinForm ℝ X} {V_spat : Submodule ℝ X}
    {a : ℝ} {k : ℕ} (hTemp : qTemp.IsNonnegOn ⊤) (hSpat : qSpat.IsNonnegOn ⊤)
    (hb : b.IsPosDefOn ⊤)
    (hne : ((adiabaticForm qTemp qSpat a).courantFischerSet b V_spat k).Nonempty) :
    adiabaticEig qTemp qSpat b a k ≤ spatialEig qTemp qSpat b V_spat a k :=
  courantFischer_le_of_le le_top hne
    (bddBelow_courantFischerSet_of_nonneg (adiabaticForm_isNonnegOn hTemp hSpat a) hb k)

/-- Ambient-to-temporal domain monotonicity: `adiabaticEig qTemp qSpat b a k ≤ temporalEig ...`. -/
theorem adiabaticEig_le_temporalEig {qTemp qSpat b : BilinForm ℝ X} {V_temp : Submodule ℝ X}
    {a : ℝ} {k : ℕ} (hTemp : qTemp.IsNonnegOn ⊤) (hSpat : qSpat.IsNonnegOn ⊤)
    (hb : b.IsPosDefOn ⊤)
    (hne : ((adiabaticForm qTemp qSpat a).courantFischerSet b V_temp k).Nonempty) :
    adiabaticEig qTemp qSpat b a k ≤ temporalEig qTemp qSpat b V_temp a k :=
  courantFischer_le_of_le le_top hne
    (bddBelow_courantFischerSet_of_nonneg (adiabaticForm_isNonnegOn hTemp hSpat a) hb k)

/-- **Part 1 (`spatialEig_le_limitEig`)**: if `V_ker ≤ V_spat` and `qTemp u u = 0` on `V_ker`, then
every spatial adiabatic Courant–Fischer eigenvalue is bounded above by the corresponding reduced
limit eigenvalue on `V_ker`. -/
theorem spatialEig_le_limitEig {qTemp qSpat b : BilinForm ℝ X} {V_spat V_ker : Submodule ℝ X}
    {a : ℝ} {k : ℕ} (hker_le : V_ker ≤ V_spat) (hker_zero : ∀ u ∈ V_ker, qTemp u u = 0)
    (hTemp : qTemp.IsNonnegOn V_spat) (hSpat : qSpat.IsNonnegOn V_spat)
    (hb : b.IsPosDefOn V_spat) (hne : (qSpat.courantFischerSet b V_ker k).Nonempty) :
    spatialEig qTemp qSpat b V_spat a k ≤ limitEig qSpat b V_ker k := by
  rw [spatialEig_def, limitEig_def]
  have hbdd := bddBelow_courantFischerSet_of_nonneg (adiabaticForm_isNonnegOn hTemp hSpat a) hb k
  refine le_csInf hne ?_
  rintro _ ⟨W, ⟨hWker, hFin, hDim⟩, rfl⟩
  have hset : (adiabaticForm qTemp qSpat a).subspaceRayleighSet b W =
      qSpat.subspaceRayleighSet b W := by
    ext r
    simp only [mem_subspaceRayleighSet_iff, rayleighQuotient_def, adiabaticForm_apply]
    refine ⟨fun ⟨u, huW, hune, hr⟩ ↦ ⟨u, huW, hune, ?_⟩,
      fun ⟨u, huW, hune, hr⟩ ↦ ⟨u, huW, hune, ?_⟩⟩
    · rw [hker_zero u (hWker huW), mul_zero, zero_add] at hr; exact hr
    · rw [hker_zero u (hWker huW), mul_zero, zero_add]; exact hr
  have hsup : (adiabaticForm qTemp qSpat a).subspaceRayleighSup b W =
      qSpat.subspaceRayleighSup b W := by
    rw [subspaceRayleighSup_def, subspaceRayleighSup_def, hset]
  rw [← hsup]
  exact csInf_le hbdd ⟨W, ⟨hWker.trans hker_le, hFin, hDim⟩, rfl⟩

/-- Ambient adiabatic upper bound: `adiabaticEig qTemp qSpat b a k ≤ limitEig qSpat b V_ker k`. -/
theorem adiabaticEig_le_limitEig {qTemp qSpat b : BilinForm ℝ X} {V_ker : Submodule ℝ X}
    {a : ℝ} {k : ℕ} (hker_zero : ∀ u ∈ V_ker, qTemp u u = 0)
    (hTemp : qTemp.IsNonnegOn ⊤) (hSpat : qSpat.IsNonnegOn ⊤)
    (hb : b.IsPosDefOn ⊤) (hne : (qSpat.courantFischerSet b V_ker k).Nonempty) :
    adiabaticEig qTemp qSpat b a k ≤ limitEig qSpat b V_ker k := by
  have hne_spat : ((adiabaticForm qTemp qSpat a).courantFischerSet b V_ker k).Nonempty :=
    courantFischerSet_nonempty_transfer le_rfl hne
  exact (adiabaticEig_le_spatialEig hTemp hSpat hb hne_spat).trans
    (spatialEig_le_limitEig le_rfl hker_zero (hTemp.mono le_top) (hSpat.mono le_top)
      (hb.mono le_top) hne)

end UpperBounds

/-! ### Part 2: Monotonicity in the Coupling Parameter -/

section Monotonicity

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **Part 2 (general submodule form)**: for any submodule `U ≤ X` on which `qTemp` and `qSpat` are
nonnegative and `b` is strictly positive definite,
`a ↦ (adiabaticForm qTemp qSpat a).courantFischer b U k` is monotone nondecreasing on `Set.Ici 0`
whenever `(qSpat.courantFischerSet b U k)` is nonempty. -/
theorem monotoneOn_courantFischer_adiabaticForm {qTemp qSpat b : BilinForm ℝ X}
    {U : Submodule ℝ X} {k : ℕ}
    (hTemp : qTemp.IsNonnegOn U) (hSpat : qSpat.IsNonnegOn U) (hb : b.IsPosDefOn U)
    (hne : (qSpat.courantFischerSet b U k).Nonempty) :
    MonotoneOn (fun a ↦ (adiabaticForm qTemp qSpat a).courantFischer b U k) (Set.Ici 0) := by
  intro a₁ ha₁ a₂ ha₂ ha
  have ha_sq : a₁ ^ 2 ≤ a₂ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg ha₁, abs_of_nonneg ha₂]; exact ha)
  have hbdd₁ := bddBelow_courantFischerSet_of_nonneg (adiabaticForm_isNonnegOn hTemp hSpat a₁) hb k
  have hne₂ : ((adiabaticForm qTemp qSpat a₂).courantFischerSet b U k).Nonempty :=
    courantFischerSet_nonempty_transfer le_rfl hne
  refine le_csInf hne₂ ?_
  rintro _ ⟨W, ⟨hWU, hFin, hDim⟩, rfl⟩
  refine (csInf_le hbdd₁ ⟨W, ⟨hWU, hFin, hDim⟩, rfl⟩).trans ?_
  refine subspaceRayleighSup_le_of_forall_le (by omega) fun u hu hune ↦ ?_
  have hbu : 0 < b u u := hb u (hWU hu) hune
  have hle_num : adiabaticForm qTemp qSpat a₁ u u ≤ adiabaticForm qTemp qSpat a₂ u u := by
    simp only [adiabaticForm_apply]
    linarith [mul_le_mul_of_nonneg_right ha_sq (hTemp u (hWU hu))]
  exact (div_le_div_of_nonneg_right hle_num hbu.le).trans
    (le_subspaceRayleighSup_of_mem (hb.mono hWU) hu hune)

/-- Coupling monotonicity of `adiabaticEig` on `Set.Ici 0`. -/
theorem monotoneOn_adiabaticEig {qTemp qSpat b : BilinForm ℝ X} {k : ℕ}
    (hTemp : qTemp.IsNonnegOn ⊤) (hSpat : qSpat.IsNonnegOn ⊤) (hb : b.IsPosDefOn ⊤)
    (hne : (qSpat.courantFischerSet b ⊤ k).Nonempty) :
    MonotoneOn (fun a ↦ adiabaticEig qTemp qSpat b a k) (Set.Ici 0) :=
  monotoneOn_courantFischer_adiabaticForm hTemp hSpat hb hne

/-- Coupling monotonicity of `spatialEig` on `Set.Ici 0`. -/
theorem monotoneOn_spatialEig {qTemp qSpat b : BilinForm ℝ X} {V_spat : Submodule ℝ X} {k : ℕ}
    (hTemp : qTemp.IsNonnegOn V_spat) (hSpat : qSpat.IsNonnegOn V_spat)
    (hb : b.IsPosDefOn V_spat) (hne : (qSpat.courantFischerSet b V_spat k).Nonempty) :
    MonotoneOn (fun a ↦ spatialEig qTemp qSpat b V_spat a k) (Set.Ici 0) :=
  monotoneOn_courantFischer_adiabaticForm hTemp hSpat hb hne

/-- Coupling monotonicity of `temporalEig` on `Set.Ici 0`. -/
theorem monotoneOn_temporalEig {qTemp qSpat b : BilinForm ℝ X} {V_temp : Submodule ℝ X} {k : ℕ}
    (hTemp : qTemp.IsNonnegOn V_temp) (hSpat : qSpat.IsNonnegOn V_temp)
    (hb : b.IsPosDefOn V_temp) (hne : (qSpat.courantFischerSet b V_temp k).Nonempty) :
    MonotoneOn (fun a ↦ temporalEig qTemp qSpat b V_temp a k) (Set.Ici 0) :=
  monotoneOn_courantFischer_adiabaticForm hTemp hSpat hb hne

/-- Negated Laplace–Beltrami convention: `-adiabaticEig` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_neg_adiabaticEig {qTemp qSpat b : BilinForm ℝ X} {k : ℕ}
    (hTemp : qTemp.IsNonnegOn ⊤) (hSpat : qSpat.IsNonnegOn ⊤) (hb : b.IsPosDefOn ⊤)
    (hne : (qSpat.courantFischerSet b ⊤ k).Nonempty) :
    AntitoneOn (fun a ↦ -adiabaticEig qTemp qSpat b a k) (Set.Ici 0) :=
  fun _ ha₁ _ ha₂ ha ↦ neg_le_neg (monotoneOn_adiabaticEig hTemp hSpat hb hne ha₁ ha₂ ha)

/-- Negated Laplace–Beltrami convention: `-spatialEig` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_neg_spatialEig {qTemp qSpat b : BilinForm ℝ X} {V_spat : Submodule ℝ X} {k : ℕ}
    (hTemp : qTemp.IsNonnegOn V_spat) (hSpat : qSpat.IsNonnegOn V_spat)
    (hb : b.IsPosDefOn V_spat) (hne : (qSpat.courantFischerSet b V_spat k).Nonempty) :
    AntitoneOn (fun a ↦ -spatialEig qTemp qSpat b V_spat a k) (Set.Ici 0) :=
  fun _ ha₁ _ ha₂ ha ↦ neg_le_neg (monotoneOn_spatialEig hTemp hSpat hb hne ha₁ ha₂ ha)

/-- Negated Laplace–Beltrami convention: `-temporalEig` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_neg_temporalEig {qTemp qSpat b : BilinForm ℝ X} {V_temp : Submodule ℝ X} {k : ℕ}
    (hTemp : qTemp.IsNonnegOn V_temp) (hSpat : qSpat.IsNonnegOn V_temp)
    (hb : b.IsPosDefOn V_temp) (hne : (qSpat.courantFischerSet b V_temp k).Nonempty) :
    AntitoneOn (fun a ↦ -temporalEig qTemp qSpat b V_temp a k) (Set.Ici 0) :=
  fun _ ha₁ _ ha₂ ha ↦ neg_le_neg (monotoneOn_temporalEig hTemp hSpat hb hne ha₁ ha₂ ha)

end Monotonicity

/-! ### Part 3: Divergence of Temporal Eigenvalue Branches -/

section TemporalDivergence

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Quadratic scaling lower bound for temporal eigenvalues: for `a ≠ 0`,
`a ^ 2 * qTemp.courantFischer b V_temp k ≤ temporalEig qTemp qSpat b V_temp a k`. -/
theorem mul_courantFischer_le_temporalEig {qTemp qSpat b : BilinForm ℝ X}
    {V_temp : Submodule ℝ X} {a : ℝ} {k : ℕ} (ha : a ≠ 0)
    (hTemp : qTemp.IsNonnegOn V_temp) (hSpat : qSpat.IsNonnegOn V_temp)
    (hb : b.IsPosDefOn V_temp) (hne : (qTemp.courantFischerSet b V_temp k).Nonempty) :
    a ^ 2 * qTemp.courantFischer b V_temp k ≤ temporalEig qTemp qSpat b V_temp a k := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have h1 : (a ^ 2 / 1) * qTemp.courantFischer b V_temp k =
      ((a ^ 2) • qTemp).courantFischer ((1 : ℝ) • b) V_temp k :=
    (courantFischer_smul_both ha2 one_pos hTemp hb hne).symm
  rw [div_one, one_smul] at h1
  rw [h1, temporalEig_def]
  have hne_ad : ((adiabaticForm qTemp qSpat a).courantFischerSet b V_temp k).Nonempty :=
    courantFischerSet_nonempty_transfer le_rfl hne
  have hle := courantFischer_le_of_form_bounds (c₁ := 1) (c₂ := 1) zero_le_one one_pos
    (hTemp.smul ha2.le) hb hb hne_ad
    (fun u hu ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, adiabaticForm_apply, one_mul]
      linarith [hSpat u hu])
    (fun u _ ↦ by simp)
  simpa using hle

/-- **Part 3 (`tendsto_temporalEig_atTop`)**: if `0 < qTemp.courantFischer b V_temp k`, then
`temporalEig qTemp qSpat b V_temp a k → +∞` as `a → +∞`. -/
theorem tendsto_temporalEig_atTop {qTemp qSpat b : BilinForm ℝ X} {V_temp : Submodule ℝ X}
    {k : ℕ} (hTemp : qTemp.IsNonnegOn V_temp) (hSpat : qSpat.IsNonnegOn V_temp)
    (hb : b.IsPosDefOn V_temp) (hne : (qTemp.courantFischerSet b V_temp k).Nonempty)
    (hpos : 0 < qTemp.courantFischer b V_temp k) :
    Tendsto (fun a ↦ temporalEig qTemp qSpat b V_temp a k) atTop atTop := by
  have hsq : Tendsto (fun a : ℝ ↦ a ^ 2 * qTemp.courantFischer b V_temp k) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const hpos
  refine tendsto_atTop_mono' atTop ?_ hsq
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  exact mul_courantFischer_le_temporalEig (by linarith) hTemp hSpat hb hne

/-- Relative-coercivity corollary for temporal divergence: if `c * b u u ≤ qTemp u u` on `V_temp`
for some `c > 0`, then `temporalEig qTemp qSpat b V_temp a k → +∞` as `a → +∞`. -/
theorem tendsto_temporalEig_atTop_of_coercive {qTemp qSpat b : BilinForm ℝ X}
    {V_temp : Submodule ℝ X} {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ u ∈ V_temp, c * b u u ≤ qTemp u u)
    (hSpat : qSpat.IsNonnegOn V_temp) (hb : b.IsPosDefOn V_temp)
    (hne : (qTemp.courantFischerSet b V_temp k).Nonempty) :
    Tendsto (fun a ↦ temporalEig qTemp qSpat b V_temp a k) atTop atTop := by
  have hTemp : qTemp.IsNonnegOn V_temp := fun u hu ↦
    le_trans (mul_nonneg hc.le (hb.isNonnegOn u hu)) (hcoer u hu)
  have hc_le : c ≤ qTemp.courantFischer b V_temp k :=
    le_courantFischer_of_forall_ker_le hb hne (fun _ ↦ 0) fun v hv _ ↦ hcoer v hv
  exact tendsto_temporalEig_atTop hTemp hSpat hb hne (lt_of_lt_of_le hc hc_le)

/-- Negated Laplace–Beltrami convention: `-temporalEig qTemp qSpat b V_temp a k → -∞` as `a → +∞`.
-/
theorem tendsto_neg_temporalEig_atBot {qTemp qSpat b : BilinForm ℝ X} {V_temp : Submodule ℝ X}
    {k : ℕ} (hTemp : qTemp.IsNonnegOn V_temp) (hSpat : qSpat.IsNonnegOn V_temp)
    (hb : b.IsPosDefOn V_temp) (hne : (qTemp.courantFischerSet b V_temp k).Nonempty)
    (hpos : 0 < qTemp.courantFischer b V_temp k) :
    Tendsto (fun a ↦ -temporalEig qTemp qSpat b V_temp a k) atTop atBot :=
  tendsto_neg_atTop_atBot.comp (tendsto_temporalEig_atTop hTemp hSpat hb hne hpos)

end TemporalDivergence

/-! ### Finite-Rank Variational Eigenmode Attainment and Weak Lower Semicontinuity -/

section VariationalAttainmentAndWeakLSC

private lemma orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H} (hb : Orthonormal ℝ b)
    (i j : ι) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hb.1 i]
  · simp [h, hb.2 h]

private lemma gram_partial_sum_le {ι V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB_nonneg : ∀ u : V, 0 ≤ B u u)
    (hsymm : ∀ u v : V, B u v = B v u) {J_M : V →L[ℝ] M}
    {g : ι → M} (hg : Orthonormal ℝ g) {κ : ι → ℝ} {w : ι → V}
    (hJw : ∀ r, J_M (w r) = g r)
    (heig : ∀ r (v : V), B (w r) v = κ r * ⟪J_M (w r), J_M v⟫_ℝ)
    (S : Finset ι) (v : V) :
    ∑ r ∈ S, κ r * (⟪g r, J_M v⟫_ℝ) ^ 2 ≤ B v v := by
  classical
  let c : ι → ℝ := fun r ↦ ⟪g r, J_M v⟫_ℝ
  let s : V := ∑ r ∈ S, c r • w r
  have hBww (r₁ r₂ : ι) : B (w r₁) (w r₂) = if r₁ = r₂ then κ r₁ else 0 := by
    rw [heig r₁ (w r₂), hJw r₁, hJw r₂, orthonormal_inner_eq_ite hg r₁ r₂]
    split_ifs <;> ring
  have hBsv : B s v = ∑ r ∈ S, κ r * (c r) ^ 2 := by
    change B.toBilinForm s v = _
    simp only [s, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, heig r v, hJw r]; ring
  have hBvs : B v s = ∑ r ∈ S, κ r * (c r) ^ 2 := by rw [hsymm v s, hBsv]
  have hBss : B s s = ∑ r ∈ S, κ r * (c r) ^ 2 := by
    change B.toBilinForm s s = _
    simp only [s, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hinner : (∑ x ∈ S, c x * B.toBilinForm (w x) (w r)) = c r * κ r := by
      simp only [ContinuousLinearMap.toBilinForm_apply, hBww]
      rw [Finset.sum_eq_single r (fun x _ hxr ↦ by simp [hxr]) (fun h ↦ (h hr).elim)]
      simp
    rw [hinner]; ring
  have hexp : B (v - s) (v - s) = B v v - ∑ r ∈ S, κ r * (c r) ^ 2 := by
    change B.toBilinForm (v - s) (v - s) = _
    simp only [map_sub, LinearMap.sub_apply]
    change B v v - B s v - (B v s - B s s) = _
    rw [hBsv, hBvs, hBss]; ring
  linarith [hB_nonneg (v - s)]

private lemma bessel_lower_bound_fin {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB_nonneg : ∀ u : V, 0 ≤ B u u)
    (hsymm : ∀ u v : V, B u v = B v u) {J_M : V →L[ℝ] M}
    {d : ℕ} (f : OrthonormalBasis (Fin d) ℝ M) {κ : Fin d → ℝ} {w : Fin d → V}
    (hmono : Monotone κ) (hJw : ∀ r, J_M (w r) = f r)
    (heig : ∀ r (v : V), B (w r) v = κ r * ⟪J_M (w r), J_M v⟫_ℝ)
    {m : Fin d} {v : V} (hortho : ∀ r : Fin d, r < m → ⟪J_M (w r), J_M v⟫_ℝ = 0) :
    κ m * ‖J_M v‖ ^ 2 ≤ B v v := by
  have hsum_le := gram_partial_sum_le hB_nonneg hsymm f.orthonormal hJw heig Finset.univ v
  rw [← f.sum_sq_inner_right (J_M v), Finset.mul_sum]
  refine (Finset.sum_le_sum fun r _ ↦ ?_).trans hsum_le
  by_cases hrm : r < m
  · have hcr : ⟪f r, J_M v⟫_ℝ = 0 := by rw [← hJw r, hortho r hrm]
    simp [hcr]
  · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hrm)) (sq_nonneg _)

private lemma bessel_lower_bound_nat {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB_nonneg : ∀ u : V, 0 ≤ B u u)
    (hsymm : ∀ u v : V, B u v = B v u) {J_M : V →L[ℝ] M}
    (basis : HilbertBasis ℕ ℝ M) {κ : ℕ → ℝ} {w : ℕ → V}
    (hmono : Monotone κ) (hJw : ∀ r, J_M (w r) = basis r)
    (heig : ∀ r (v : V), B (w r) v = κ r * ⟪J_M (w r), J_M v⟫_ℝ)
    {m : ℕ} {v : V} (hortho : ∀ r < m, ⟪J_M (w r), J_M v⟫_ℝ = 0) :
    κ m * ‖J_M v‖ ^ 2 ≤ B v v := by
  have hpartial (N : ℕ) : κ m * ∑ r ∈ Finset.range N, (basis.repr (J_M v) r) ^ 2 ≤ B v v := by
    have hgram := gram_partial_sum_le hB_nonneg hsymm basis.orthonormal hJw heig (Finset.range N) v
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun r _ ↦ ?_).trans hgram
    rw [basis.repr_apply_apply (J_M v) r]
    by_cases hrm : r < m
    · have hcr : ⟪basis r, J_M v⟫_ℝ = 0 := by rw [← hJw r, hortho r hrm]
      simp [hcr]
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hrm)) (sq_nonneg _)
  have hparseval : HasSum (fun r : ℕ ↦ (basis.repr (J_M v) r) ^ 2) (‖J_M v‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (basis.repr (J_M v))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map] at h
    exact h.congr_fun fun r ↦ by simp [Real.norm_eq_abs, sq_abs]
  exact le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (κ m)) (Eventually.of_forall hpartial)

/-- **Finite-rank variational eigenmode attainment** (without assuming `DenseRange J` or
infinite-dimensionality): for a symmetric coercive continuous bilinear form `B` on a real Hilbert
space `V` and a compact injective operator `J : V →L[ℝ] H` into a real Hilbert space `H`, whenever
`V` contains a `(k + 1)`-dimensional subspace there exist `k + 1` variational eigenvectors
`e : Fin (k + 1) → V` that are `(innerBilin J)`-orthonormal and attain the first `k + 1`
Courant–Fischer eigenvalues of `(B.toBilinForm, innerBilin J)` on `⊤`. -/
theorem exists_b_orthonormal_eigenvecs_eq_courantFischer
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (hsymm : ∀ u v : V, B u v = B v u)
    {J : V →L[ℝ] H} (hJ : IsCompactOperator J) (hJ_inj : Function.Injective J)
    {k : ℕ} (hne : (B.toBilinForm.courantFischerSet (innerBilin J) ⊤ k).Nonempty) :
    ∃ (e : Fin (k + 1) → V) (lam : Fin (k + 1) → ℝ),
      (∀ i, 0 < lam i) ∧
      Monotone lam ∧
      (∀ i j, innerBilin J (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i (v : V), B (e i) v = lam i * ⟪J (e i), J v⟫_ℝ) ∧
      (∀ i : Fin (k + 1), B.toBilinForm.courantFischer (innerBilin J) ⊤ i.1 = lam i) ∧
      ∀ u ∈ Submodule.span ℝ (Set.range e),
        B u u ≤ B.toBilinForm.courantFischer (innerBilin J) ⊤ k * ‖J u‖ ^ 2 := by
  let M : Submodule ℝ H := (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let J_M : V →L[ℝ] M := J.codRestrict M fun v ↦
    Submodule.le_topologicalClosure (LinearMap.range (J : V →ₗ[ℝ] H)) ⟨v, rfl⟩
  have hJM_val (v : V) : (J_M v : H) = J v := rfl
  have hJM_inj : Function.Injective J_M := fun u v huv ↦ hJ_inj (congrArg Subtype.val huv)
  have hb_pos : (innerBilin J).IsPosDefOn ⊤ := isPosDefOn_innerBilin_of_injective hJ_inj ⊤
  suffices hmain : ∃ (e : Fin (k + 1) → V) (lam : Fin (k + 1) → ℝ),
      (∀ i, 0 < lam i) ∧ Monotone lam ∧
      (∀ i j, innerBilin J (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i (v : V), B (e i) v = lam i * ⟪J (e i), J v⟫_ℝ) ∧
      (∀ i : Fin (k + 1), B.toBilinForm.courantFischer (innerBilin J) ⊤ i.1 = lam i) by
    obtain ⟨e, lam, hpos, hmono, hortho, heig, hcf⟩ := hmain
    refine ⟨e, lam, hpos, hmono, hortho, heig, hcf, fun u hu ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    have he_gen : ∀ i, e i ∈ B.toBilinForm.genEigenspace (innerBilin J) ⊤ (lam i) :=
      fun i ↦ ⟨trivial, fun v _ ↦ heig i v⟩
    have ha_sum := apply_sum_smul_of_b_orthonormal_eigenvecs he_gen hortho c
    have hb_sum := b_apply_sum_smul_of_b_orthonormal hortho c
    have hlast : B.toBilinForm.courantFischer (innerBilin J) ⊤ k = lam (Fin.last k) :=
      hcf (Fin.last k)
    change B.toBilinForm (∑ i, c i • e i) (∑ i, c i • e i) ≤ _
    rw [ha_sum, ← innerBilin_self J, hb_sum, hlast, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := mul_le_mul_of_nonneg_left (hmono (Fin.le_last i)) (sq_nonneg (c i))
    linarith
  by_cases hfin : FiniteDimensional ℝ M
  · obtain ⟨_, W₀, ⟨_, hFinW₀, hDimW₀⟩, rfl⟩ := hne
    have hle_dim : k + 1 ≤ Module.finrank ℝ M := by
      have hInjW : Function.Injective (J_M.toLinearMap.domRestrict W₀) :=
        hJM_inj.comp Subtype.val_injective
      simpa [hDimW₀] using LinearMap.finrank_le_finrank_of_injective hInjW
    have hJM_dense : DenseRange J_M := by
      intro ⟨y, hy⟩
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
      have himg : ((↑) : M → H) '' Set.range J_M = (LinearMap.range (J : V →ₗ[ℝ] H) : Set H) := by
        ext z; simp [J_M]
      change y ∈ closure (((↑) : M → H) '' Set.range J_M)
      rwa [himg]
    let S : M →L[ℝ] M := hB.formSolutionOperator J_M
    have hS_sym : (S : M →ₗ[ℝ] M).IsSymmetric := hB.isSymmetric_formSolutionOperator J_M hsymm
    have hS_ker : LinearMap.ker (S : M →ₗ[ℝ] M) = ⊥ := by
      rw [← Module.End.eigenspace_zero]
      exact hB.eigenspace_formSolutionOperator_zero_eq_bot hJM_dense
    set d := Module.finrank ℝ M
    let f : OrthonormalBasis (Fin d) ℝ M := hS_sym.eigenvectorBasis rfl
    let ν : Fin d → ℝ := hS_sym.eigenvalues rfl
    have hSf (r : Fin d) : S (f r) = ν r • f r := hS_sym.apply_eigenvectorBasis rfl r
    have hν_anti : Antitone ν := hS_sym.eigenvalues_antitone rfl
    have hν_pos (r : Fin d) : 0 < ν r := by
      have hnn : 0 ≤ ⟪f r, S (f r)⟫_ℝ := hB.inner_formSolutionOperator_self_nonneg J_M (f r)
      rw [hSf r, real_inner_smul_right, real_inner_self_eq_norm_sq, f.orthonormal.1 r,
        one_pow, mul_one] at hnn
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have hker : f r ∈ LinearMap.ker (S : M →ₗ[ℝ] M) := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hSf r, ← h0, zero_smul]
      rw [hS_ker, Submodule.mem_bot] at hker
      have hn := f.orthonormal.1 r; rw [hker, norm_zero] at hn; norm_num at hn
    let κ : Fin d → ℝ := fun r ↦ (ν r)⁻¹
    let w : Fin d → V := fun r ↦ κ r • hB.formSolutionMap J_M (f r)
    have hκ_pos (r : Fin d) : 0 < κ r := inv_pos.mpr (hν_pos r)
    have hκ_mono : Monotone κ := fun r₁ r₂ hr ↦ inv_anti₀ (hν_pos r₂) (hν_anti hr)
    have hJw (r : Fin d) : J_M (w r) = f r := by
      dsimp only [w, κ]
      rw [map_smul, ← hB.formSolutionOperator_apply,
        show hB.formSolutionOperator J_M (f r) = S (f r) from rfl, hSf r, smul_smul,
        inv_mul_cancel₀ (hν_pos r).ne', one_smul]
    have heig_M (r : Fin d) (v : V) : B (w r) v = κ r * ⟪J_M (w r), J_M v⟫_ℝ := by
      rw [hJw r]
      simp only [w, map_smul, _root_.smul_apply, smul_eq_mul, hB.apply_formSolutionMap]
    let emb : Fin (k + 1) → Fin d := Fin.castLE hle_dim
    have hinner_JM (x y : V) : ⟪J x, J y⟫_ℝ = ⟪J_M x, J_M y⟫_ℝ := rfl
    have hnorm_JM (x : V) : ‖J x‖ = ‖J_M x‖ := rfl
    refine ⟨w ∘ emb, κ ∘ emb, fun i ↦ hκ_pos (emb i),
      fun i₁ i₂ hij ↦ hκ_mono (by exact hij),
      fun i j ↦ ?_, fun i v ↦ ?_, fun i ↦ ?_⟩
    · rw [Function.comp_apply, Function.comp_apply, innerBilin_apply, hinner_JM, hJw, hJw,
        orthonormal_inner_eq_ite f.orthonormal]
      simp [emb, Fin.ext_iff]
    · rw [Function.comp_apply, hinner_JM]
      exact heig_M (emb i) v
    · let idx : Fin (i.1 + 1) → Fin d := fun j ↦ ⟨j.1, by omega⟩
      refine courantFischer_eq_eigenvalue_of_b_orthonormal hb_pos
        (e := w ∘ idx) (μ := κ ∘ idx)
        (fun j₁ j₂ hj ↦ hκ_mono (by exact hj))
        (fun j ↦ ⟨trivial, fun v _ ↦ by
          rw [Function.comp_apply, ContinuousLinearMap.toBilinForm_apply, innerBilin_apply,
            hinner_JM]
          exact heig_M (idx j) v⟩)
        (fun j₁ j₂ ↦ by
          rw [Function.comp_apply, Function.comp_apply, innerBilin_apply, hinner_JM, hJw, hJw,
            orthonormal_inner_eq_ite f.orthonormal]
          simp [Fin.ext_iff, idx])
        (fun v _ hv ↦ ?_)
      have hlow := bessel_lower_bound_fin hB.apply_self_nonneg hsymm f hκ_mono hJw heig_M
        (m := idx (Fin.last i.1)) (v := v) fun r hr ↦ by
          have hr_lt : r.1 < i.1 := hr
          have h := hv ⟨r.1, hr_lt⟩
          rwa [Function.comp_apply, innerBilin_apply, hinner_JM] at h
      rw [ContinuousLinearMap.toBilinForm_apply, innerBilin_self, hnorm_JM]
      exact hlow
  · obtain ⟨basis, κ, w, hκ_pos, hκ_mono, _, hJw_val, heig⟩ :=
      hB.exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner hJ hsymm hfin
    have hJw_M (r : ℕ) : J_M (w r) = basis r := Subtype.ext (hJw_val r)
    have hinner_JM (x y : V) : ⟪J x, J y⟫_ℝ = ⟪J_M x, J_M y⟫_ℝ := rfl
    have hnorm_JM (x : V) : ‖J x‖ = ‖J_M x‖ := rfl
    have heig_M (r : ℕ) (v : V) : B (w r) v = κ r * ⟪J_M (w r), J_M v⟫_ℝ := by
      rw [← hinner_JM]; exact heig r v
    refine ⟨fun i ↦ w i.1, fun i ↦ κ i.1, fun i ↦ hκ_pos i.1,
      fun i j hij ↦ hκ_mono hij, fun i j ↦ ?_, fun i v ↦ heig i.1 v, fun i ↦ ?_⟩
    · rw [innerBilin_apply, hinner_JM, hJw_M, hJw_M, orthonormal_inner_eq_ite basis.orthonormal]
      simp [Fin.ext_iff]
    · refine courantFischer_eq_eigenvalue_of_b_orthonormal hb_pos
        (e := fun j : Fin (i.1 + 1) ↦ w j.1) (μ := fun j : Fin (i.1 + 1) ↦ κ j.1)
        (fun j₁ j₂ hj ↦ hκ_mono hj)
        (fun j ↦ ⟨trivial, fun v _ ↦ heig j.1 v⟩)
        (fun j₁ j₂ ↦ by
          rw [innerBilin_apply, hinner_JM, hJw_M, hJw_M,
            orthonormal_inner_eq_ite basis.orthonormal]
          simp [Fin.ext_iff])
        (fun v _ hv ↦ ?_)
      have hlow := bessel_lower_bound_nat hB.apply_self_nonneg hsymm basis hκ_mono hJw_M heig_M
        (m := i.1) (v := v) fun r hr ↦ by
          have h := hv ⟨r, hr⟩
          rwa [innerBilin_apply, hinner_JM] at h
      rw [ContinuousLinearMap.toBilinForm_apply, innerBilin_self, hnorm_JM]
      exact hlow

/-- Weak continuity in the right slot of a bounded bilinear form `q : BilinForm ℝ V`. -/
lemma tendsto_bilin_of_tendsto_toWeakSpace {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {q : BilinForm ℝ V} {C : ℝ}
    (hbound : ∀ u v : V, |q u v| ≤ C * ‖u‖ * ‖v‖)
    {u : ℕ → V} {u₀ : V}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀))) (w : V) :
    Tendsto (fun n ↦ q w (u n)) atTop (𝓝 (q w u₀)) := by
  let qCLM : V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.mkContinuousOfOneSidedBound q C fun x y ↦ (le_abs_self _).trans (hbound x y)
  exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (qCLM w)

/-- **Weak lower semicontinuity** of a bounded symmetric nonnegative bilinear form: if `u n ⇀ u₀`
weakly in `V` and `q (u n) (u n) ≤ M` eventually, then `q u₀ u₀ ≤ M`. -/
theorem le_of_tendsto_toWeakSpace_of_bounded_bilin {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {q : BilinForm ℝ V} (hsymm : q.IsSymm) (hnonneg : q.IsNonnegOn ⊤)
    {C : ℝ} (hbound : ∀ u v : V, |q u v| ≤ C * ‖u‖ * ‖v‖)
    {u : ℕ → V} {u₀ : V}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)))
    {M : ℝ} (hle : ∀ᶠ n in atTop, q (u n) (u n) ≤ M) :
    q u₀ u₀ ≤ M := by
  have hlim : Tendsto (fun n ↦ 2 * q u₀ (u n) - q u₀ u₀) atTop (𝓝 (q u₀ u₀)) := by
    have h1 := (tendsto_bilin_of_tendsto_toWeakSpace hbound hw u₀).const_mul 2
    simpa [two_mul] using h1.sub_const (q u₀ u₀)
  have hdom : ∀ᶠ n in atTop, 2 * q u₀ (u n) - q u₀ u₀ ≤ M := by
    filter_upwards [hle] with n hn
    have h0 : 0 ≤ q (u n - u₀) (u n - u₀) := hnonneg (u n - u₀) trivial
    simp only [map_sub, LinearMap.sub_apply, hsymm.eq (u n) u₀] at h0
    linarith
  exact le_of_tendsto hlim hdom

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_joint_weak_subseq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {R : ℝ}
    (hK : IsCompact (toWeakSpace ℝ V '' Metric.closedBall (0 : V) R)) :
    ∀ (m : ℕ) (f : ℕ → Fin m → V), (∀ n i, ‖f n i‖ ≤ R) →
      ∃ (φ : ℕ → ℕ) (eStar : Fin m → V), StrictMono φ ∧
        ∀ i : Fin m, Tendsto (fun n ↦ toWeakSpace ℝ V (f (φ n) i)) atTop
          (𝓝 (toWeakSpace ℝ V (eStar i)))
  | 0, _, _ => ⟨fun n : ℕ ↦ n, Fin.elim0, strictMono_id, fun i ↦ i.elim0⟩
  | m + 1, f, hnorm => by
    obtain ⟨φ₁, eInit, hφ₁, hlim₁⟩ :=
      exists_joint_weak_subseq hK m (fun n i ↦ f n i.castSucc) (fun n i ↦ hnorm n i.castSucc)
    have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
    obtain ⟨_, ⟨xLast, _, rfl⟩, φ₂, hφ₂, hlim₂⟩ :=
      hseq (x := fun n ↦ toWeakSpace ℝ V (f (φ₁ n) (Fin.last m))) fun n ↦
        Set.mem_image_of_mem _ (by simp [Metric.mem_closedBall, dist_zero_right,
          hnorm (φ₁ n) (Fin.last m)])
    refine ⟨φ₁ ∘ φ₂, Fin.snoc eInit xLast, hφ₁.comp hφ₂, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Fin.snoc_last, Function.comp_def] using hlim₂
    · simpa [Fin.snoc_castSucc, Function.comp_def] using (hlim₁ j).comp hφ₂.tendsto_atTop

end VariationalAttainmentAndWeakLSC

/-! ### Part 4: Exact Adiabatic Convergence to the Limit Eigenvalues -/

section AdiabaticConvergence

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Part 4 (`tendsto_adiabaticEig_eq_limitEig`)**: on real Hilbert spaces `(V, H)` with compact
injective `J : V →L[ℝ] H`, symmetric nonnegative continuous bilinear forms `qTemp, qSpat` on `V`,
and coercive total energy `c₀ * ‖u‖ ^ 2 ≤ qTemp u u + qSpat u u + ‖J u‖ ^ 2` (`0 < c₀`), the
ambient adiabatic eigenvalues converge to the reduced limit eigenvalues on the diagonal null
submodule `V_ker = qTemp.diagKer`:
`Tendsto (fun a ↦ adiabaticEig qTemp qSpat (innerBilin J) a k) atTop
  (𝓝 (limitEig qSpat (innerBilin J) V_ker k))`. -/
theorem tendsto_adiabaticEig_eq_limitEig {J : V →L[ℝ] H}
    (hJ_compact : IsCompactOperator J) (hJ_inj : Function.Injective J)
    {qTemp qSpat : BilinForm ℝ V}
    (hTemp_symm : qTemp.IsSymm) (hTemp_nonneg : qTemp.IsNonnegOn ⊤)
    (hSpat_symm : qSpat.IsSymm) (hSpat_nonneg : qSpat.IsNonnegOn ⊤)
    {C_temp C_spat c₀ : ℝ}
    (hTemp_bound : ∀ u v : V, |qTemp u v| ≤ C_temp * ‖u‖ * ‖v‖)
    (hSpat_bound : ∀ u v : V, |qSpat u v| ≤ C_spat * ‖u‖ * ‖v‖)
    (hc₀ : 0 < c₀)
    (hcoer : ∀ u : V, c₀ * ‖u‖ ^ 2 ≤ qTemp u u + qSpat u u + ‖J u‖ ^ 2)
    {k : ℕ}
    (hne : (qSpat.courantFischerSet (innerBilin J)
      (qTemp.diagKer hTemp_symm hTemp_nonneg) k).Nonempty) :
    Tendsto (fun a ↦ adiabaticEig qTemp qSpat (innerBilin J) a k) atTop
      (𝓝 (limitEig qSpat (innerBilin J) (qTemp.diagKer hTemp_symm hTemp_nonneg) k)) := by
  set b := innerBilin J
  set V_ker := qTemp.diagKer hTemp_symm hTemp_nonneg
  set μLim := limitEig qSpat b V_ker k
  have hb_pos : b.IsPosDefOn ⊤ := isPosDefOn_innerBilin_of_injective hJ_inj ⊤
  have hne_top_spat : (qSpat.courantFischerSet b ⊤ k).Nonempty :=
    courantFischerSet_nonempty_transfer le_top hne
  have hmono_a : MonotoneOn (fun a ↦ adiabaticEig qTemp qSpat b a k) (Set.Ici 0) :=
    monotoneOn_adiabaticEig hTemp_nonneg hSpat_nonneg hb_pos hne_top_spat
  have hle_lim : ∀ a : ℝ, adiabaticEig qTemp qSpat b a k ≤ μLim := fun a ↦
    adiabaticEig_le_limitEig (fun u hu ↦ hu) hTemp_nonneg hSpat_nonneg hb_pos hne
  let aSeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have haSeq_pos (n : ℕ) : 1 ≤ aSeq n := by dsimp [aSeq]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let g : ℕ → ℝ := fun n ↦ adiabaticEig qTemp qSpat b (aSeq n) k
  have hg_mono : Monotone g := fun m n hmn ↦
    hmono_a (by linarith [haSeq_pos m] : (0 : ℝ) ≤ aSeq m)
      (by linarith [haSeq_pos n] : (0 : ℝ) ≤ aSeq n)
      (by dsimp [aSeq]; linarith [(Nat.cast_le (α := ℝ)).mpr hmn])
  have hg_bdd : BddAbove (Set.range g) := ⟨μLim, by rintro _ ⟨n, rfl⟩; exact hle_lim (aSeq n)⟩
  set μStar : ℝ := ⨆ n : ℕ, g n
  have hg_tendsto : Tendsto g atTop (𝓝 μStar) := tendsto_atTop_ciSup hg_mono hg_bdd
  have hg_le_star (n : ℕ) : g n ≤ μStar := le_ciSup hg_bdd n
  have hstar_le_lim : μStar ≤ μLim := ciSup_le fun n ↦ hle_lim (aSeq n)
  suffices hlim_le_star : μLim ≤ μStar by
    have heq : μStar = μLim := le_antisymm hstar_le_lim hlim_le_star
    rw [← heq]
    rw [Metric.tendsto_atTop] at hg_tendsto ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hg_tendsto ε hε
    refine ⟨aSeq N, fun a ha ↦ ?_⟩
    have ha0 : (0 : ℝ) ≤ a := by linarith [haSeq_pos N]
    have h1 : g N ≤ adiabaticEig qTemp qSpat b a k :=
      hmono_a (by linarith [haSeq_pos N] : (0 : ℝ) ≤ aSeq N) ha0 ha
    have h2 : adiabaticEig qTemp qSpat b a k ≤ μStar := heq ▸ hle_lim a
    have hN' := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hg_le_star N])] at hN'
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  let qTempCLM : V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.mkContinuousOfOneSidedBound qTemp C_temp fun u v ↦
      (le_abs_self _).trans (hTemp_bound u v)
  let qSpatCLM : V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.mkContinuousOfOneSidedBound qSpat C_spat fun u v ↦
      (le_abs_self _).trans (hSpat_bound u v)
  let bCLM : V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.mkContinuousOfOneSidedBound b (‖J‖ ^ 2) fun u v ↦ by
      calc b u v = ⟪J u, J v⟫_ℝ := rfl
        _ ≤ ‖J u‖ * ‖J v‖ := real_inner_le_norm _ _
        _ ≤ (‖J‖ * ‖u‖) * (‖J‖ * ‖v‖) :=
            mul_le_mul (J.le_opNorm u) (J.le_opNorm v) (norm_nonneg _) (by positivity)
        _ = ‖J‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
  let B_seq : ℕ → V →L[ℝ] V →L[ℝ] ℝ := fun n ↦ (aSeq n ^ 2) • qTempCLM + qSpatCLM + bCLM
  have hB_raw (n : ℕ) (u v : V) :
      B_seq n u v = aSeq n ^ 2 * qTemp u v + qSpat u v + ⟪J u, J v⟫_ℝ := rfl
  have hB_coer (n : ℕ) : IsCoercive (B_seq n) := by
    refine ⟨c₀, hc₀, fun u ↦ ?_⟩
    have ha1 : 1 ≤ aSeq n ^ 2 := by nlinarith [haSeq_pos n]
    have htu : 0 ≤ qTemp u u := hTemp_nonneg u trivial
    rw [hB_raw, real_inner_self_eq_norm_sq]
    calc c₀ * ‖u‖ * ‖u‖ = c₀ * ‖u‖ ^ 2 := by ring
      _ ≤ qTemp u u + qSpat u u + ‖J u‖ ^ 2 := hcoer u
      _ ≤ aSeq n ^ 2 * qTemp u u + qSpat u u + ‖J u‖ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_right ha1 htu]
  have hB_symm (n : ℕ) (u v : V) : B_seq n u v = B_seq n v u := by
    rw [hB_raw, hB_raw, hTemp_symm.eq u v, hSpat_symm.eq u v, real_inner_comm]
  have hB_ex (n : ℕ) :=
    exists_b_orthonormal_eigenvecs_eq_courantFischer (hB_coer n) (hB_symm n) hJ_compact hJ_inj
      (courantFischerSet_nonempty_transfer le_rfl hne_top_spat)
  choose eSeq lamSeq _ _ horthoSeq _ _ hspanSeq using hB_ex
  have hcf_shift (n : ℕ) : (B_seq n).toBilinForm.courantFischer b ⊤ k = g n + 1 := by
    have heq_form : (B_seq n).toBilinForm = adiabaticForm qTemp qSpat (aSeq n) + (1 : ℝ) • b := by
      ext u v; change B_seq n u v = _; rw [hB_raw]; simp [b]
    rw [heq_form, courantFischer_add_smul 1 hb_pos
      (courantFischerSet_nonempty_transfer le_rfl hne_top_spat)
      (bddBelow_courantFischerSet_of_nonneg
        (adiabaticForm_isNonnegOn hTemp_nonneg hSpat_nonneg (aSeq n)) hb_pos k)]
    rfl
  have hquad_bound (n : ℕ) {u : V} (hu : u ∈ Submodule.span ℝ (Set.range (eSeq n))) :
      adiabaticForm qTemp qSpat (aSeq n) u u ≤ μStar * ‖J u‖ ^ 2 := by
    have h1 := hspanSeq n u hu
    rw [hcf_shift n, hB_raw, real_inner_self_eq_norm_sq, ← adiabaticForm_apply] at h1
    nlinarith [hg_le_star n, sq_nonneg ‖J u‖]
  set R : ℝ := Real.sqrt ((μStar + 1) / c₀)
  have hnorm_bound (n : ℕ) (i : Fin (k + 1)) : ‖eSeq n i‖ ≤ R := by
    have hi_mem : eSeq n i ∈ Submodule.span ℝ (Set.range (eSeq n)) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hJe : ‖J (eSeq n i)‖ ^ 2 = 1 := by simpa [b, innerBilin_self] using horthoSeq n i i
    have hq_le := hquad_bound n hi_mem
    rw [hJe, mul_one, adiabaticForm_apply] at hq_le
    have ha1 : 1 ≤ aSeq n ^ 2 := by nlinarith [haSeq_pos n]
    have htu : 0 ≤ qTemp (eSeq n i) (eSeq n i) := hTemp_nonneg _ trivial
    have hsq_le : c₀ * ‖eSeq n i‖ ^ 2 ≤ μStar + 1 := by
      calc c₀ * ‖eSeq n i‖ ^ 2 ≤ qTemp (eSeq n i) (eSeq n i) + qSpat (eSeq n i) (eSeq n i) +
            ‖J (eSeq n i)‖ ^ 2 := hcoer (eSeq n i)
        _ ≤ aSeq n ^ 2 * qTemp (eSeq n i) (eSeq n i) + qSpat (eSeq n i) (eSeq n i) + 1 := by
            rw [hJe]; linarith [mul_le_mul_of_nonneg_right ha1 htu]
        _ ≤ μStar + 1 := by linarith
    have hnorm_sq : ‖eSeq n i‖ ^ 2 ≤ (μStar + 1) / c₀ := (le_div_iff₀ hc₀).mpr (by linarith)
    exact le_trans (by rw [Real.sqrt_sq (norm_nonneg _)]) (Real.sqrt_le_sqrt hnorm_sq)
  have hK_weak : IsCompact (toWeakSpace ℝ V '' Metric.closedBall (0 : V) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 R
  obtain ⟨φ, eStar, hφ, hw_lim⟩ := exists_joint_weak_subseq hK_weak (k + 1) eSeq hnorm_bound
  have heStar_ker (i : Fin (k + 1)) : eStar i ∈ V_ker := by
    rw [mem_diagKer_iff]
    refine le_antisymm ?_ (hTemp_nonneg (eStar i) trivial)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have htemp_to_zero : Tendsto (fun n ↦ μStar / (aSeq (φ n)) ^ 2) atTop (𝓝 0) := by
      have ha_top : Tendsto (fun n ↦ (aSeq (φ n)) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hφ.tendsto_atTop)
      simpa using tendsto_const_nhds.div_atTop ha_top
    have hev : ∀ᶠ n in atTop, qTemp (eSeq (φ n) i) (eSeq (φ n) i) ≤ ε := by
      filter_upwards [htemp_to_zero.eventually (ge_mem_nhds hε)] with n hn
      have hi_mem : eSeq (φ n) i ∈ Submodule.span ℝ (Set.range (eSeq (φ n))) :=
        Submodule.subset_span ⟨i, rfl⟩
      have hJe : ‖J (eSeq (φ n) i)‖ ^ 2 = 1 := by
        simpa [b, innerBilin_self] using horthoSeq (φ n) i i
      have hq_le := hquad_bound (φ n) hi_mem
      rw [hJe, mul_one, adiabaticForm_apply] at hq_le
      have ha_pos : 0 < (aSeq (φ n)) ^ 2 := by positivity
      exact ((le_div_iff₀' ha_pos).mpr
        (by linarith [hSpat_nonneg (eSeq (φ n) i) trivial])).trans hn
    exact le_of_tendsto_toWeakSpace_of_bounded_bilin hTemp_symm hTemp_nonneg hTemp_bound
      (hw_lim i) hev
  have hJ_strong (i : Fin (k + 1)) :
      Tendsto (fun n ↦ J (eSeq (φ n) i)) atTop (𝓝 (J (eStar i))) :=
    (ContinuousLinearMap.isDunfordPettis_def.mp hJ_compact.isDunfordPettis) (hw_lim i)
  have hortho_star (i j : Fin (k + 1)) : b (eStar i) (eStar j) = if i = j then 1 else 0 := by
    have hinner_tend : Tendsto (fun n ↦ ⟪J (eSeq (φ n) i), J (eSeq (φ n) j)⟫_ℝ) atTop
        (𝓝 ⟪J (eStar i), J (eStar j)⟫_ℝ) :=
      Filter.Tendsto.inner (hJ_strong i) (hJ_strong j)
    have hconst : (fun n ↦ ⟪J (eSeq (φ n) i), J (eSeq (φ n) j)⟫_ℝ) =
        fun _ ↦ if i = j then (1 : ℝ) else 0 :=
      funext fun n ↦ horthoSeq (φ n) i j
    rw [hconst] at hinner_tend
    change ⟪J (eStar i), J (eStar j)⟫_ℝ = _
    exact tendsto_nhds_unique hinner_tend tendsto_const_nhds
  let W_star : Submodule ℝ V := Submodule.span ℝ (Set.range eStar)
  have : Module.Finite ℝ W_star := Module.Finite.span_of_finite ℝ (Set.finite_range eStar)
  have hW_le : W_star ≤ V_ker := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact heStar_ker i)
  have hW_dim : Module.finrank ℝ W_star = k + 1 := by
    rw [finrank_span_eq_card (linearIndependent_of_b_orthonormal b hortho_star), Fintype.card_fin]
  refine courantFischer_le_of_subspace hW_le hW_dim (hb_pos.mono le_top)
    (bddBelow_courantFischerSet_of_nonneg (hSpat_nonneg.mono le_top) (hb_pos.mono le_top) k)
    fun u hu ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  let u_sub : ℕ → V := fun n ↦ ∑ i : Fin (k + 1), c i • eSeq (φ n) i
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ V (u_sub n)) atTop
      (𝓝 (toWeakSpace ℝ V (∑ i : Fin (k + 1), c i • eStar i))) := by
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ ?_
    simp only [u_sub, map_sum, map_smul, smul_eq_mul]
    exact tendsto_sum_finset Finset.univ fun i _ ↦
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hw_lim i)) f).const_mul (c i)
  have hb_eq (n : ℕ) : ‖J (u_sub n)‖ ^ 2 =
      b (∑ i : Fin (k + 1), c i • eStar i) (∑ i : Fin (k + 1), c i • eStar i) := by
    rw [← innerBilin_self J (u_sub n),
      b_apply_sum_smul_of_b_orthonormal (horthoSeq (φ n)) c,
      b_apply_sum_smul_of_b_orthonormal hortho_star c]
  have hspat_ev : ∀ᶠ n in atTop,
      qSpat (u_sub n) (u_sub n) ≤
        μStar * b (∑ i : Fin (k + 1), c i • eStar i) (∑ i : Fin (k + 1), c i • eStar i) := by
    refine Eventually.of_forall fun n ↦ ?_
    have hmem_n : u_sub n ∈ Submodule.span ℝ (Set.range (eSeq (φ n))) :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, rfl⟩
    have hq_n := hquad_bound (φ n) hmem_n
    rw [hb_eq n, adiabaticForm_apply] at hq_n
    linarith [mul_nonneg (sq_nonneg (aSeq (φ n))) (hTemp_nonneg (u_sub n) trivial)]
  exact le_of_tendsto_toWeakSpace_of_bounded_bilin hSpat_symm hSpat_nonneg hSpat_bound
    hu_weak hspat_ev

/-- **Part 4 (`tendsto_spatialEig_eq_limitEig`)**: for any spatial submodule `V_spat ≤ V` containing
the diagonal null submodule `V_ker = qTemp.diagKer`, the spatial adiabatic eigenvalues also
converge to `limitEig qSpat (innerBilin J) V_ker k` as `a → +∞`. -/
theorem tendsto_spatialEig_eq_limitEig {J : V →L[ℝ] H}
    (hJ_compact : IsCompactOperator J) (hJ_inj : Function.Injective J)
    {qTemp qSpat : BilinForm ℝ V}
    (hTemp_symm : qTemp.IsSymm) (hTemp_nonneg : qTemp.IsNonnegOn ⊤)
    (hSpat_symm : qSpat.IsSymm) (hSpat_nonneg : qSpat.IsNonnegOn ⊤)
    {C_temp C_spat c₀ : ℝ}
    (hTemp_bound : ∀ u v : V, |qTemp u v| ≤ C_temp * ‖u‖ * ‖v‖)
    (hSpat_bound : ∀ u v : V, |qSpat u v| ≤ C_spat * ‖u‖ * ‖v‖)
    (hc₀ : 0 < c₀)
    (hcoer : ∀ u : V, c₀ * ‖u‖ ^ 2 ≤ qTemp u u + qSpat u u + ‖J u‖ ^ 2)
    {V_spat : Submodule ℝ V}
    (hker_le : qTemp.diagKer hTemp_symm hTemp_nonneg ≤ V_spat)
    {k : ℕ}
    (hne : (qSpat.courantFischerSet (innerBilin J)
      (qTemp.diagKer hTemp_symm hTemp_nonneg) k).Nonempty) :
    Tendsto (fun a ↦ spatialEig qTemp qSpat (innerBilin J) V_spat a k) atTop
      (𝓝 (limitEig qSpat (innerBilin J) (qTemp.diagKer hTemp_symm hTemp_nonneg) k)) := by
  have hb_pos : (innerBilin J).IsPosDefOn ⊤ := isPosDefOn_innerBilin_of_injective hJ_inj ⊤
  have htend_amb := tendsto_adiabaticEig_eq_limitEig hJ_compact hJ_inj hTemp_symm hTemp_nonneg
    hSpat_symm hSpat_nonneg hTemp_bound hSpat_bound hc₀ hcoer hne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_amb tendsto_const_nhds
    (Eventually.of_forall fun a ↦ adiabaticEig_le_spatialEig hTemp_nonneg hSpat_nonneg hb_pos
      (courantFischerSet_nonempty_transfer hker_le hne))
    (Eventually.of_forall fun a ↦ spatialEig_le_limitEig hker_le (fun u hu ↦ hu)
      (hTemp_nonneg.mono le_top) (hSpat_nonneg.mono le_top) (hb_pos.mono le_top) hne)

/-- Negated Laplace–Beltrami convention: `-adiabaticEig → -limitEig` as `a → +∞`. -/
theorem tendsto_neg_adiabaticEig_eq_neg_limitEig {J : V →L[ℝ] H}
    (hJ_compact : IsCompactOperator J) (hJ_inj : Function.Injective J)
    {qTemp qSpat : BilinForm ℝ V}
    (hTemp_symm : qTemp.IsSymm) (hTemp_nonneg : qTemp.IsNonnegOn ⊤)
    (hSpat_symm : qSpat.IsSymm) (hSpat_nonneg : qSpat.IsNonnegOn ⊤)
    {C_temp C_spat c₀ : ℝ}
    (hTemp_bound : ∀ u v : V, |qTemp u v| ≤ C_temp * ‖u‖ * ‖v‖)
    (hSpat_bound : ∀ u v : V, |qSpat u v| ≤ C_spat * ‖u‖ * ‖v‖)
    (hc₀ : 0 < c₀)
    (hcoer : ∀ u : V, c₀ * ‖u‖ ^ 2 ≤ qTemp u u + qSpat u u + ‖J u‖ ^ 2)
    {k : ℕ}
    (hne : (qSpat.courantFischerSet (innerBilin J)
      (qTemp.diagKer hTemp_symm hTemp_nonneg) k).Nonempty) :
    Tendsto (fun a ↦ -adiabaticEig qTemp qSpat (innerBilin J) a k) atTop
      (𝓝 (-limitEig qSpat (innerBilin J) (qTemp.diagKer hTemp_symm hTemp_nonneg) k)) :=
  (tendsto_adiabaticEig_eq_limitEig hJ_compact hJ_inj hTemp_symm hTemp_nonneg hSpat_symm
    hSpat_nonneg hTemp_bound hSpat_bound hc₀ hcoer hne).neg

/-- Negated Laplace–Beltrami convention: `-spatialEig → -limitEig` as `a → +∞`. -/
theorem tendsto_neg_spatialEig_eq_neg_limitEig {J : V →L[ℝ] H}
    (hJ_compact : IsCompactOperator J) (hJ_inj : Function.Injective J)
    {qTemp qSpat : BilinForm ℝ V}
    (hTemp_symm : qTemp.IsSymm) (hTemp_nonneg : qTemp.IsNonnegOn ⊤)
    (hSpat_symm : qSpat.IsSymm) (hSpat_nonneg : qSpat.IsNonnegOn ⊤)
    {C_temp C_spat c₀ : ℝ}
    (hTemp_bound : ∀ u v : V, |qTemp u v| ≤ C_temp * ‖u‖ * ‖v‖)
    (hSpat_bound : ∀ u v : V, |qSpat u v| ≤ C_spat * ‖u‖ * ‖v‖)
    (hc₀ : 0 < c₀)
    (hcoer : ∀ u : V, c₀ * ‖u‖ ^ 2 ≤ qTemp u u + qSpat u u + ‖J u‖ ^ 2)
    {V_spat : Submodule ℝ V}
    (hker_le : qTemp.diagKer hTemp_symm hTemp_nonneg ≤ V_spat)
    {k : ℕ}
    (hne : (qSpat.courantFischerSet (innerBilin J)
      (qTemp.diagKer hTemp_symm hTemp_nonneg) k).Nonempty) :
    Tendsto (fun a ↦ -spatialEig qTemp qSpat (innerBilin J) V_spat a k) atTop
      (𝓝 (-limitEig qSpat (innerBilin J) (qTemp.diagKer hTemp_symm hTemp_nonneg) k)) :=
  (tendsto_spatialEig_eq_limitEig hJ_compact hJ_inj hTemp_symm hTemp_nonneg hSpat_symm
    hSpat_nonneg hTemp_bound hSpat_bound hc₀ hcoer hker_le hne).neg

end AdiabaticConvergence

/-! ### Concrete Two-Dimensional Euclidean Witnesses -/

section ConcreteWitnesses

/-- Temporal quadratic form `qTemp (x, y) = x 1 * y 1` on `EuclideanSpace ℝ (Fin 2)`. -/
def adiabaticWitnessTempForm : BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mk₂ ℝ (fun x y ↦ x.ofLp 1 * y.ofLp 1)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)

lemma adiabaticWitnessTempForm_def :
    adiabaticWitnessTempForm =
      LinearMap.mk₂ ℝ (fun x y : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 * y.ofLp 1)
        (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring) := rfl

@[simp, grind =]
lemma adiabaticWitnessTempForm_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    adiabaticWitnessTempForm x y = x.ofLp 1 * y.ofLp 1 := rfl

/-- Spatial quadratic form `qSpat (x, y) = 2 * x 0 * y 0 + x 1 * y 1` on
`EuclideanSpace ℝ (Fin 2)`. -/
def adiabaticWitnessSpatForm : BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mk₂ ℝ (fun x y ↦ 2 * x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)

lemma adiabaticWitnessSpatForm_def :
    adiabaticWitnessSpatForm =
      LinearMap.mk₂ ℝ
        (fun x y : EuclideanSpace ℝ (Fin 2) ↦ 2 * x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1)
        (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring) := rfl

@[simp, grind =]
lemma adiabaticWitnessSpatForm_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    adiabaticWitnessSpatForm x y = 2 * x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := rfl

lemma adiabaticWitnessTempForm_isSymm : adiabaticWitnessTempForm.IsSymm :=
  ⟨fun x y ↦ by simp [mul_comm]⟩

lemma adiabaticWitnessTempForm_isNonnegOn : adiabaticWitnessTempForm.IsNonnegOn ⊤ :=
  fun x _ ↦ mul_self_nonneg (x.ofLp 1)

lemma adiabaticWitnessSpatForm_isSymm : adiabaticWitnessSpatForm.IsSymm :=
  ⟨fun x y ↦ by simp; ring⟩

lemma adiabaticWitnessSpatForm_isNonnegOn : adiabaticWitnessSpatForm.IsNonnegOn ⊤ :=
  fun x _ ↦ by simp; nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]

/-- Diagonal null submodule `ℝ × {0}` of `adiabaticWitnessTempForm` in `EuclideanSpace ℝ (Fin 2)`.
-/
def adiabaticWitnessKerSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  adiabaticWitnessTempForm.diagKer adiabaticWitnessTempForm_isSymm
    adiabaticWitnessTempForm_isNonnegOn

lemma adiabaticWitnessKerSubmodule_def :
    adiabaticWitnessKerSubmodule =
      adiabaticWitnessTempForm.diagKer adiabaticWitnessTempForm_isSymm
        adiabaticWitnessTempForm_isNonnegOn := rfl

@[simp, grind =]
lemma mem_adiabaticWitnessKerSubmodule_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ adiabaticWitnessKerSubmodule ↔ x.ofLp 1 = 0 := by
  rw [adiabaticWitnessKerSubmodule_def, mem_diagKer_iff, adiabaticWitnessTempForm_apply,
    mul_self_eq_zero]

/-- Temporal axis submodule `{0} × ℝ = span {(0, 1)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def adiabaticWitnessTempSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}

lemma adiabaticWitnessTempSubmodule_def :
    adiabaticWitnessTempSubmodule =
      Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} := rfl

private lemma norm_sq_euclidean2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

private lemma coord_abs_le_norm_euclidean2 (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_euclidean2]
    fin_cases i
    · change (x.ofLp 0) ^ 2 ≤ (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
      nlinarith [sq_nonneg (x.ofLp 1)]
    · change (x.ofLp 1) ^ 2 ≤ (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
      nlinarith [sq_nonneg (x.ofLp 0)]
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt hsq

private lemma single_ne_zero_euclidean2 (i : Fin 2) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) h
  simp at this

private lemma kerSubmodule_eq_span_single0 :
    adiabaticWitnessKerSubmodule =
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
  ext x
  rw [mem_adiabaticWitnessKerSubmodule_iff, Submodule.mem_span_singleton]
  exact ⟨fun hx1 ↦ ⟨x.ofLp 0, by ext i; fin_cases i <;> simp [hx1]⟩,
    by rintro ⟨c, rfl⟩; simp⟩

private lemma courantFischer_eq_rayleigh_of_finrank_one {X : Type*} [AddCommGroup X] [Module ℝ X]
    (q b : BilinForm ℝ X) (U : Submodule ℝ X) [Module.Finite ℝ U]
    {v : X} (hv : v ≠ 0) (hspan : U = Submodule.span ℝ {v}) :
    q.courantFischer b U 0 = q.rayleighQuotient b v := by
  have hdim : Module.finrank ℝ U = 1 := by rw [hspan, finrank_span_singleton hv]
  have hset : q.courantFischerSet b U 0 = {q.rayleighQuotient b v} := by
    ext r; rw [mem_courantFischerSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨U, le_rfl, inferInstance, hdim, ?_⟩⟩
    · rintro ⟨W, hWle, _, hDimW, rfl⟩
      rw [Submodule.eq_of_le_of_finrank_eq hWle (by omega), hspan,
        subspaceRayleighSup_span_singleton _ _ hv]
    · rw [hr, hspan, subspaceRayleighSup_span_singleton _ _ hv]
  rw [courantFischer_def, hset, csInf_singleton]

/-- Complete `[Nontrivial]` Euclidean witness on `EuclideanSpace ℝ (Fin 2)` simultaneously
realizing Parts 1–4, strict branch crossing (`adiabaticEig ... 0 0 = 1 < 2 = limitEig ... 0`),
monotonicity, temporal divergence, and exact convergence. -/
theorem witness_adiabaticLimit_euclidean2 :
    let J := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let b := innerBilin J
    limitEig adiabaticWitnessSpatForm b adiabaticWitnessKerSubmodule 0 = 2 ∧
      (∀ a : ℝ,
        adiabaticEig adiabaticWitnessTempForm adiabaticWitnessSpatForm b a 0 =
          min 2 (a ^ 2 + 1)) ∧
      (∀ a : ℝ,
        spatialEig adiabaticWitnessTempForm adiabaticWitnessSpatForm b ⊤ a 0 =
          min 2 (a ^ 2 + 1)) ∧
      adiabaticEig adiabaticWitnessTempForm adiabaticWitnessSpatForm b 0 0 <
        limitEig adiabaticWitnessSpatForm b adiabaticWitnessKerSubmodule 0 ∧
      (∀ a : ℝ,
        temporalEig adiabaticWitnessTempForm adiabaticWitnessSpatForm b
          adiabaticWitnessTempSubmodule a 0 = a ^ 2 + 1) ∧
      MonotoneOn
        (fun a ↦ adiabaticEig adiabaticWitnessTempForm adiabaticWitnessSpatForm b a 0)
        (Set.Ici 0) ∧
      Tendsto
        (fun a ↦ temporalEig adiabaticWitnessTempForm adiabaticWitnessSpatForm b
          adiabaticWitnessTempSubmodule a 0) atTop atTop ∧
      Tendsto
        (fun a ↦ adiabaticEig adiabaticWitnessTempForm adiabaticWitnessSpatForm b a 0) atTop
        (𝓝 (limitEig adiabaticWitnessSpatForm b adiabaticWitnessKerSubmodule 0)) ∧
      Tendsto
        (fun a ↦ spatialEig adiabaticWitnessTempForm adiabaticWitnessSpatForm b ⊤ a 0) atTop
        (𝓝 (limitEig adiabaticWitnessSpatForm b adiabaticWitnessKerSubmodule 0)) := by
  dsimp only
  set J := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  set b := innerBilin J
  have hJ_inj : Function.Injective J := Function.injective_id
  have hJ_compact : IsCompactOperator J := isCompactOperator_id
  have hb_pos : b.IsPosDefOn ⊤ := isPosDefOn_innerBilin_of_injective hJ_inj ⊤
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_ne : e₀ ≠ 0 := single_ne_zero_euclidean2 0
  have he₁_ne : e₁ ≠ 0 := single_ne_zero_euclidean2 1
  have hb_self (u : EuclideanSpace ℝ (Fin 2)) : b u u = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
    rw [innerBilin_self, ContinuousLinearMap.id_apply, norm_sq_euclidean2]
  have hker_dim : Module.finrank ℝ adiabaticWitnessKerSubmodule = 1 := by
    rw [kerSubmodule_eq_span_single0, finrank_span_singleton he₀_ne]
  have hker_fin : Module.Finite ℝ adiabaticWitnessKerSubmodule := by
    rw [kerSubmodule_eq_span_single0]; infer_instance
  have htemp_fin : Module.Finite ℝ adiabaticWitnessTempSubmodule := by
    rw [adiabaticWitnessTempSubmodule_def]; infer_instance
  have hne_ker : (adiabaticWitnessSpatForm.courantFischerSet b
      adiabaticWitnessKerSubmodule 0).Nonempty :=
    ⟨_, adiabaticWitnessKerSubmodule, ⟨le_rfl, hker_fin, hker_dim⟩, rfl⟩
  have hlim_eq : limitEig adiabaticWitnessSpatForm b adiabaticWitnessKerSubmodule 0 = 2 := by
    rw [limitEig_def, courantFischer_eq_rayleigh_of_finrank_one _ _ _ he₀_ne
      kerSubmodule_eq_span_single0, rayleighQuotient_def]
    simp [e₀, hb_self]
  have had_eq (a : ℝ) :
      (adiabaticForm adiabaticWitnessTempForm adiabaticWitnessSpatForm a).courantFischer b ⊤ 0 =
        min 2 (a ^ 2 + 1) := by
    set qa := adiabaticForm adiabaticWitnessTempForm adiabaticWitnessSpatForm a
    have hqa_nn : qa.IsNonnegOn ⊤ :=
      adiabaticForm_isNonnegOn adiabaticWitnessTempForm_isNonnegOn
        adiabaticWitnessSpatForm_isNonnegOn a
    have hbdd := bddBelow_courantFischerSet_of_nonneg hqa_nn hb_pos 0
    have hne_top : (qa.courantFischerSet b ⊤ 0).Nonempty :=
      ⟨_, Submodule.span ℝ {e₀}, ⟨le_top, inferInstance, finrank_span_singleton he₀_ne⟩, rfl⟩
    refine le_antisymm ?_ ?_
    · have hle0 : qa.courantFischer b ⊤ 0 ≤ 2 :=
        (courantFischer_zero_le_rayleighQuotient Submodule.mem_top he₀_ne hbdd).trans_eq
          (by rw [rayleighQuotient_def]; simp [qa, e₀, hb_self])
      have hle1 : qa.courantFischer b ⊤ 0 ≤ a ^ 2 + 1 :=
        (courantFischer_zero_le_rayleighQuotient Submodule.mem_top he₁_ne hbdd).trans_eq
          (by rw [rayleighQuotient_def]; simp [qa, e₁, hb_self])
      rcases le_total 2 (a ^ 2 + 1) with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    · refine le_courantFischer_of_forall_ker_le hb_pos hne_top Fin.elim0 fun u _ _ ↦ ?_
      simp only [qa, adiabaticForm_apply, adiabaticWitnessTempForm_apply,
        adiabaticWitnessSpatForm_apply, hb_self]
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left 2 (a ^ 2 + 1)) (sq_nonneg (u.ofLp 0)),
        mul_le_mul_of_nonneg_right (min_le_right 2 (a ^ 2 + 1)) (sq_nonneg (u.ofLp 1))]
  have htemp_eq (a : ℝ) :
      temporalEig adiabaticWitnessTempForm adiabaticWitnessSpatForm b
        adiabaticWitnessTempSubmodule a 0 = a ^ 2 + 1 := by
    rw [temporalEig_def, courantFischer_eq_rayleigh_of_finrank_one _ _ _ he₁_ne
      adiabaticWitnessTempSubmodule_def, rayleighQuotient_def]
    simp [e₁, hb_self]
  have hTemp_bound : ∀ u v : EuclideanSpace ℝ (Fin 2),
      |adiabaticWitnessTempForm u v| ≤ 1 * ‖u‖ * ‖v‖ := fun u v ↦ by
    rw [adiabaticWitnessTempForm_apply, abs_mul, one_mul]
    exact mul_le_mul (coord_abs_le_norm_euclidean2 u 1) (coord_abs_le_norm_euclidean2 v 1)
      (abs_nonneg _) (norm_nonneg _)
  have hSpat_bound : ∀ u v : EuclideanSpace ℝ (Fin 2),
      |adiabaticWitnessSpatForm u v| ≤ 3 * ‖u‖ * ‖v‖ := fun u v ↦ by
    rw [adiabaticWitnessSpatForm_apply]
    have h0 : |2 * u.ofLp 0 * v.ofLp 0| ≤ 2 * ‖u‖ * ‖v‖ := by
      rw [mul_assoc, abs_mul, abs_mul, abs_of_pos two_pos, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (coord_abs_le_norm_euclidean2 u 0) two_pos.le)
        (coord_abs_le_norm_euclidean2 v 0) (abs_nonneg _) (by positivity)
    have h1 : |u.ofLp 1 * v.ofLp 1| ≤ ‖u‖ * ‖v‖ := by
      rw [abs_mul]
      exact mul_le_mul (coord_abs_le_norm_euclidean2 u 1) (coord_abs_le_norm_euclidean2 v 1)
        (abs_nonneg _) (norm_nonneg _)
    linarith [abs_add_le (2 * u.ofLp 0 * v.ofLp 0) (u.ofLp 1 * v.ofLp 1)]
  have hcoer : ∀ u : EuclideanSpace ℝ (Fin 2),
      2 * ‖u‖ ^ 2 ≤ adiabaticWitnessTempForm u u + adiabaticWitnessSpatForm u u + ‖J u‖ ^ 2 :=
    fun u ↦ by
      rw [ContinuousLinearMap.id_apply, norm_sq_euclidean2, adiabaticWitnessTempForm_apply,
        adiabaticWitnessSpatForm_apply]
      nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
  have hne_temp : (adiabaticWitnessTempForm.courantFischerSet b
      adiabaticWitnessTempSubmodule 0).Nonempty :=
    ⟨_, adiabaticWitnessTempSubmodule, ⟨le_rfl, htemp_fin,
      by rw [adiabaticWitnessTempSubmodule_def, finrank_span_singleton he₁_ne]⟩, rfl⟩
  have hcoer_temp : ∀ u ∈ adiabaticWitnessTempSubmodule,
      1 * b u u ≤ adiabaticWitnessTempForm u u := fun u hu ↦ by
    rw [adiabaticWitnessTempSubmodule_def, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    simp [hb_self]
  refine ⟨hlim_eq, had_eq, had_eq, ?_, htemp_eq,
    monotoneOn_adiabaticEig adiabaticWitnessTempForm_isNonnegOn
      adiabaticWitnessSpatForm_isNonnegOn hb_pos
      ⟨_, Submodule.span ℝ {e₀}, ⟨le_top, inferInstance, finrank_span_singleton he₀_ne⟩, rfl⟩,
    tendsto_temporalEig_atTop_of_coercive one_pos hcoer_temp
      (adiabaticWitnessSpatForm_isNonnegOn.mono le_top) (hb_pos.mono le_top) hne_temp,
    tendsto_adiabaticEig_eq_limitEig hJ_compact hJ_inj adiabaticWitnessTempForm_isSymm
      adiabaticWitnessTempForm_isNonnegOn adiabaticWitnessSpatForm_isSymm
      adiabaticWitnessSpatForm_isNonnegOn hTemp_bound hSpat_bound two_pos hcoer hne_ker,
    tendsto_spatialEig_eq_limitEig hJ_compact hJ_inj adiabaticWitnessTempForm_isSymm
      adiabaticWitnessTempForm_isNonnegOn adiabaticWitnessSpatForm_isSymm
      adiabaticWitnessSpatForm_isNonnegOn hTemp_bound hSpat_bound two_pos hcoer le_top hne_ker⟩
  rw [adiabaticEig_def, had_eq 0, hlim_eq]; norm_num

end ConcreteWitnesses

end LinearMap.BilinForm

end
