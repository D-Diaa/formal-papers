/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Bishop–Phelps–Bollobás Properties and Spatial Numerical Radius

Norm-attaining operators $\mathrm{NA}(X, Y)$, compact operators $\mathcal{K}(X, Y)$, isometric
conjugation, Bishop–Phelps–Bollobás property variants (general, compact, pointwise, and restricted
to subsets $D \subseteq B_X$), spatial states $\Pi(X)$, spatial numerical radius $v(T)$,
numerical-radius-attaining operators $\mathrm{NRA}(X)$, and $\mathrm{BPBp}$-$\nu$ / weak
$\mathrm{BPBp}$-$\nu$ variants.

## Main declarations

* `conjCLM`, `conjLinearIsometryEquiv`, `IsNormAttaining`, `normAttainingSet`, `compactOperators`.
* `HasBPBp*`, `HasCompactBPBp*`, `HasPointwiseBPBp*`, `supNormOn`, `HasBPBpOn*`, `HasBPBpOnD*`,
  `HasBPBp.dense_normAttainingSet`, `HasCompactBPBp.compact_subset_closure_na_inter`,
  `forall_pos_exists_of_Ioo`.
* `spatialStates`, `numericalRadius`, `numericalRadiusSeminorm`, `IsNumericalRadiusAttaining`,
  `numericalRadiusAttainingSet`, `mapSpatialState`, `Has*BPBpNu*`,
  `HasWeakBPBpNu.dense_numericalRadiusAttainingSet`,
  `HasCompactWeakBPBpNu.compact_subset_closure_nra_inter`.
* Positive/negative witnesses: `*_field*`, `not_hasPointwiseBPBp_prod_real`, `l1DiagOp`.
-/

public section

namespace PaperLib.BishopPhelpsBollobas

private lemma exists_pos_fun_iff {P : ℝ → ℝ → Prop} :
    (∀ ε > 0, ∃ η > 0, P ε η) ↔ ∃ η : ℝ → ℝ, ∀ ε > 0, 0 < η ε ∧ P ε (η ε) :=
  ⟨fun h ↦ ⟨fun ε ↦ if hε : ε > 0 then (h ε hε).choose else 1,
      fun ε hε ↦ by simpa [hε] using (h ε hε).choose_spec⟩,
    fun ⟨η, hη⟩ ε hε ↦ ⟨η ε, (hη ε hε).1, (hη ε hε).2⟩⟩

/-- If an upward-closed predicate `P : ℝ → Prop` holds at `c * ε` for all `ε ∈ Set.Ioo 0 r` with
`0 < r` and `0 < c`, then `P ε` holds for all `ε > 0`. -/
lemma forall_pos_exists_of_Ioo {P : ℝ → Prop} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hmono : ∀ {a b : ℝ}, a < b → P a → P b) (h : ∀ ε ∈ Set.Ioo (0 : ℝ) r, P (c * ε)) :
    ∀ ε > 0, P ε := fun ε hε ↦ by
  let δ : ℝ := min (r / 2) (ε / (2 * c))
  have hcδ : c * δ < ε := (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le).trans_lt <| by
    rw [show c * (ε / (2 * c)) = ε / 2 by field_simp [hc.ne']]; linarith
  exact hmono hcδ (h δ ⟨lt_min (half_pos hr) (div_pos hε (by positivity)),
    (min_le_left _ _).trans_lt (half_lt_self hr)⟩)

section NormAttainingAndCompact

variable (𝕜 X Y : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A continuous linear operator `T : X →L[𝕜] Y` attains its norm on `Metric.sphere 0 1`. -/
@[expose] def IsNormAttaining (T : X →L[𝕜] Y) : Prop :=
  ∃ x₀ ∈ Metric.sphere (0 : X) 1, ‖T x₀‖ = ‖T‖

/-- The set $\mathrm{NA}(X, Y)$ of all norm-attaining operators in `X →L[𝕜] Y`. -/
@[expose] def normAttainingSet : Set (X →L[𝕜] Y) := {T | IsNormAttaining 𝕜 X Y T}

/-- The set $\mathcal{K}(X, Y)$ of all compact operators in `X →L[𝕜] Y`. -/
@[expose] def compactOperators : Set (X →L[𝕜] Y) := {T | IsCompactOperator T}

variable {𝕜 X Y}

@[simp] lemma mem_normAttainingSet_iff {T : X →L[𝕜] Y} :
    T ∈ normAttainingSet 𝕜 X Y ↔ IsNormAttaining 𝕜 X Y T := Iff.rfl

lemma isNormAttaining_iff {T : X →L[𝕜] Y} :
    IsNormAttaining 𝕜 X Y T ↔ ∃ x₀ : X, ‖x₀‖ = 1 ∧ ‖T x₀‖ = ‖T‖ := by simp [IsNormAttaining]

@[simp] lemma mem_compactOperators_iff {T : X →L[𝕜] Y} :
    T ∈ compactOperators 𝕜 X Y ↔ IsCompactOperator T := Iff.rfl

lemma IsNormAttaining.smul {T : X →L[𝕜] Y} (hT : IsNormAttaining 𝕜 X Y T) (c : 𝕜) :
    IsNormAttaining 𝕜 X Y (c • T) :=
  let ⟨x₀, hx₀, hTx₀⟩ := hT; ⟨x₀, hx₀, by simp [norm_smul, hTx₀]⟩

lemma not_isNormAttaining_of_subsingleton [Subsingleton X] (T : X →L[𝕜] Y) :
    ¬ IsNormAttaining 𝕜 X Y T := fun ⟨x₀, hx₀, _⟩ ↦ by simp [Subsingleton.elim x₀ 0] at hx₀

variable {X' Y' : Type*} [SeminormedAddCommGroup X'] [NormedSpace 𝕜 X']
  [SeminormedAddCommGroup Y'] [NormedSpace 𝕜 Y']

/-- Conjugate `T : X →L[𝕜] Y` by linear isometric equivalences `eX` and `eY`. -/
@[expose] noncomputable def conjCLM (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y')
    (T : X →L[𝕜] Y) : X' →L[𝕜] Y' :=
  eY.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp eX.symm.toLinearIsometry.toContinuousLinearMap)

@[simp] lemma conjCLM_apply (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') (T : X →L[𝕜] Y) (x' : X') :
    conjCLM eX eY T x' = eY (T (eX.symm x')) := rfl

@[simp] lemma conjCLM_symm_conjCLM (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') (T : X →L[𝕜] Y) :
    conjCLM eX.symm eY.symm (conjCLM eX eY T) = T := by ext; simp

@[simp] lemma conjCLM_conjCLM_symm (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') (T' : X' →L[𝕜] Y') :
    conjCLM eX eY (conjCLM eX.symm eY.symm T') = T' := by ext; simp

@[simp] lemma norm_conjCLM (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') (T : X →L[𝕜] Y) :
    ‖conjCLM eX eY T‖ = ‖T‖ :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x' ↦ by
      simpa using T.le_opNorm (eX.symm x'))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa using (conjCLM eX eY T).le_opNorm (eX x))

/-- Linear isometric equivalence `(X →L[𝕜] Y) ≃ₗᵢ[𝕜] (X' →L[𝕜] Y')` induced by `eX` and `eY`. -/
@[expose] noncomputable def conjLinearIsometryEquiv (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') :
    (X →L[𝕜] Y) ≃ₗᵢ[𝕜] (X' →L[𝕜] Y') where
  toLinearEquiv :=
    { toFun := conjCLM eX eY, map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp, invFun := conjCLM eX.symm eY.symm
      left_inv := conjCLM_symm_conjCLM eX eY, right_inv := conjCLM_conjCLM_symm eX eY }
  norm_map' := norm_conjCLM eX eY

@[simp] lemma conjLinearIsometryEquiv_apply (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y')
    (T : X →L[𝕜] Y) : conjLinearIsometryEquiv eX eY T = conjCLM eX eY T := rfl

@[simp] lemma conjLinearIsometryEquiv_symm_apply (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y')
    (T' : X' →L[𝕜] Y') : (conjLinearIsometryEquiv eX eY).symm T' = conjCLM eX.symm eY.symm T' := rfl

private lemma norm_conjCLM_sub (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y')
    (S : X →L[𝕜] Y) (T' : X' →L[𝕜] Y') :
    ‖conjCLM eX eY S - T'‖ = ‖S - conjCLM eX.symm eY.symm T'‖ := by
  rw [← (conjLinearIsometryEquiv eX eY).norm_map]; congr 1; ext; simp

private lemma norm_map_sub_eq (e : X ≃ₗᵢ[𝕜] X') (x : X) (x' : X') : ‖e x - x'‖ = ‖x - e.symm x'‖ :=
  by rw [← e.norm_map (x - e.symm x')]; simp

private lemma isCompactOperator_conjCLM {eX : X ≃ₗᵢ[𝕜] X'} {eY : Y ≃ₗᵢ[𝕜] Y'} {T : X →L[𝕜] Y}
    (hT : IsCompactOperator T) : IsCompactOperator (conjCLM eX eY T) :=
  (hT.comp_clm eX.symm.toLinearIsometry.toContinuousLinearMap).clm_comp
    eY.toLinearIsometry.toContinuousLinearMap

@[simp] lemma isCompactOperator_conjCLM_iff (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y')
    (T : X →L[𝕜] Y) : IsCompactOperator (conjCLM eX eY T) ↔ IsCompactOperator T :=
  ⟨fun h ↦ by simpa using isCompactOperator_conjCLM (eX := eX.symm) (eY := eY.symm) h,
    isCompactOperator_conjCLM⟩

lemma IsNormAttaining.conjCLM {eX : X ≃ₗᵢ[𝕜] X'} {eY : Y ≃ₗᵢ[𝕜] Y'} {T : X →L[𝕜] Y}
    (hT : IsNormAttaining 𝕜 X Y T) : IsNormAttaining 𝕜 X' Y' (conjCLM eX eY T) :=
  let ⟨x₀, hx₀, hTx₀⟩ := hT; ⟨eX x₀, by simpa using hx₀, by simp [hTx₀]⟩

@[simp] lemma isNormAttaining_conjCLM_iff (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') (T : X →L[𝕜] Y) :
    IsNormAttaining 𝕜 X' Y' (conjCLM eX eY T) ↔ IsNormAttaining 𝕜 X Y T :=
  ⟨fun h ↦ by simpa using h.conjCLM (eX := eX.symm) (eY := eY.symm), fun h ↦ h.conjCLM⟩

end NormAttainingAndCompact

section SphereWitness

/-- Every nontrivial normed space over an `RCLike` field contains a unit vector. -/
lemma exists_mem_sphere_one (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Nontrivial X] : ∃ x₀ : X, x₀ ∈ Metric.sphere (0 : X) 1 :=
  let ⟨x, hx⟩ := exists_ne (0 : X)
  ⟨(‖x‖⁻¹ : 𝕜) • x, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

/-- In a nontrivial normed space over an `RCLike` field, the zero operator attains its norm. -/
lemma isNormAttaining_zero {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Nontrivial X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    IsNormAttaining 𝕜 X Y (0 : X →L[𝕜] Y) :=
  let ⟨x₀, hx₀⟩ := exists_mem_sphere_one 𝕜 X; ⟨x₀, hx₀, by simp⟩

end SphereWitness

section BPBProperty

variable (𝕜 X Y : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A pair `(X, Y)` has the Bishop-Phelps-Bollobás property (`BPBp`) with function `η`. -/
@[expose] def HasBPBpWith (η : ℝ → ℝ) : Prop :=
  ∀ ε > 0, 0 < η ε ∧ ∀ (T : X →L[𝕜] Y), ‖T‖ = 1 → ∀ x₀ ∈ Metric.sphere (0 : X) 1,
    1 - η ε < ‖T x₀‖ → ∃ (S : X →L[𝕜] Y) (x₁ : X), ‖S‖ = 1 ∧ x₁ ∈ Metric.sphere (0 : X) 1 ∧
      ‖S x₁‖ = 1 ∧ ‖x₁ - x₀‖ < ε ∧ ‖S - T‖ < ε

/-- A pair `(X, Y)` has the Bishop-Phelps-Bollobás property (`BPBp`). -/
@[expose] def HasBPBp : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ (T : X →L[𝕜] Y), ‖T‖ = 1 → ∀ x₀ ∈ Metric.sphere (0 : X) 1,
    1 - η < ‖T x₀‖ → ∃ (S : X →L[𝕜] Y) (x₁ : X), ‖S‖ = 1 ∧ x₁ ∈ Metric.sphere (0 : X) 1 ∧
      ‖S x₁‖ = 1 ∧ ‖x₁ - x₀‖ < ε ∧ ‖S - T‖ < ε

/-- A pair `(X, Y)` has the `BPBp` for compact operators with function `η`. -/
@[expose] def HasCompactBPBpWith (η : ℝ → ℝ) : Prop :=
  ∀ ε > 0, 0 < η ε ∧ ∀ (T : X →L[𝕜] Y), IsCompactOperator T → ‖T‖ = 1 →
    ∀ x₀ ∈ Metric.sphere (0 : X) 1, 1 - η ε < ‖T x₀‖ → ∃ (S : X →L[𝕜] Y) (x₁ : X),
      IsCompactOperator S ∧ ‖S‖ = 1 ∧ x₁ ∈ Metric.sphere (0 : X) 1 ∧
        ‖S x₁‖ = 1 ∧ ‖x₁ - x₀‖ < ε ∧ ‖S - T‖ < ε

/-- A pair `(X, Y)` has the `BPBp` for compact operators. -/
@[expose] def HasCompactBPBp : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ (T : X →L[𝕜] Y), IsCompactOperator T → ‖T‖ = 1 →
    ∀ x₀ ∈ Metric.sphere (0 : X) 1, 1 - η < ‖T x₀‖ → ∃ (S : X →L[𝕜] Y) (x₁ : X),
      IsCompactOperator S ∧ ‖S‖ = 1 ∧ x₁ ∈ Metric.sphere (0 : X) 1 ∧
        ‖S x₁‖ = 1 ∧ ‖x₁ - x₀‖ < ε ∧ ‖S - T‖ < ε

/-- A pair `(X, Y)` has the pointwise `BPBp` with function `η`. -/
@[expose] def HasPointwiseBPBpWith (η : ℝ → ℝ) : Prop :=
  ∀ ε > 0, 0 < η ε ∧ ∀ (T : X →L[𝕜] Y), ‖T‖ = 1 → ∀ x₀ ∈ Metric.sphere (0 : X) 1,
    1 - η ε < ‖T x₀‖ → ∃ S : X →L[𝕜] Y, ‖S‖ = 1 ∧ ‖S x₀‖ = 1 ∧ ‖S - T‖ < ε

/-- A pair `(X, Y)` has the pointwise `BPBp`. -/
@[expose] def HasPointwiseBPBp : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ (T : X →L[𝕜] Y), ‖T‖ = 1 → ∀ x₀ ∈ Metric.sphere (0 : X) 1,
    1 - η < ‖T x₀‖ → ∃ S : X →L[𝕜] Y, ‖S‖ = 1 ∧ ‖S x₀‖ = 1 ∧ ‖S - T‖ < ε

/-- The supremum seminorm $\|T\|_D = \sup \{ \|Tx\| : x \in D \}$ of `T : X →L[𝕜] Y` on `D`. -/
@[expose] noncomputable def supNormOn (D : Set X) (T : X →L[𝕜] Y) : ℝ :=
  sSup ((fun x : X ↦ ‖T x‖) '' D)

/-- A pair `(X, Y)` has the `BPBp` on `D ⊆ X` with function `η` (global norm `‖S - T‖`). -/
@[expose] def HasBPBpOnWith (D : Set X) (η : ℝ → ℝ) : Prop :=
  ∀ ε > 0, 0 < η ε ∧ ∀ (T : X →L[𝕜] Y), supNormOn 𝕜 X Y D T = 1 → ∀ x ∈ D,
    1 - η ε < ‖T x‖ → ∃ (S : X →L[𝕜] Y) (z : X), supNormOn 𝕜 X Y D S = 1 ∧ z ∈ D ∧
      ‖S z‖ = 1 ∧ ‖z - x‖ < ε ∧ ‖S - T‖ < ε

/-- A pair `(X, Y)` has the `BPBp` on `D ⊆ X` (global operator norm `‖S - T‖`). -/
@[expose] def HasBPBpOn (D : Set X) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ (T : X →L[𝕜] Y), supNormOn 𝕜 X Y D T = 1 → ∀ x ∈ D,
    1 - η < ‖T x‖ → ∃ (S : X →L[𝕜] Y) (z : X), supNormOn 𝕜 X Y D S = 1 ∧ z ∈ D ∧
      ‖S z‖ = 1 ∧ ‖z - x‖ < ε ∧ ‖S - T‖ < ε

/-- A pair `(X, Y)` has the `BPBp` on `D ⊆ X` with function `η` (distance `supNormOn D`). -/
@[expose] def HasBPBpOnDWith (D : Set X) (η : ℝ → ℝ) : Prop :=
  ∀ ε > 0, 0 < η ε ∧ ∀ (T : X →L[𝕜] Y), supNormOn 𝕜 X Y D T = 1 → ∀ x ∈ D,
    1 - η ε < ‖T x‖ → ∃ (S : X →L[𝕜] Y) (z : X), supNormOn 𝕜 X Y D S = 1 ∧ z ∈ D ∧
      ‖S z‖ = 1 ∧ ‖z - x‖ < ε ∧ supNormOn 𝕜 X Y D (S - T) < ε

/-- A pair `(X, Y)` has the `BPBp` on `D ⊆ X` (distance `supNormOn D`). -/
@[expose] def HasBPBpOnD (D : Set X) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ (T : X →L[𝕜] Y), supNormOn 𝕜 X Y D T = 1 → ∀ x ∈ D,
    1 - η < ‖T x‖ → ∃ (S : X →L[𝕜] Y) (z : X), supNormOn 𝕜 X Y D S = 1 ∧ z ∈ D ∧
      ‖S z‖ = 1 ∧ ‖z - x‖ < ε ∧ supNormOn 𝕜 X Y D (S - T) < ε

variable {𝕜 X Y}

lemma supNormOn_nonneg (D : Set X) (T : X →L[𝕜] Y) : 0 ≤ supNormOn 𝕜 X Y D T :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

lemma supNormOn_le_of_forall {D : Set X} {T : X →L[𝕜] Y} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ D, ‖T x‖ ≤ M) : supNormOn 𝕜 X Y D T ≤ M :=
  D.eq_empty_or_nonempty.elim (fun he ↦ by simp [supNormOn, he, hM])
    (fun hne ↦ csSup_le (hne.image _) fun _ ⟨_, hx, hr⟩ ↦ hr ▸ h _ hx)

lemma norm_apply_le_supNormOn_of_bddAbove {D : Set X} {T : X →L[𝕜] Y}
    (hbdd : BddAbove ((fun x : X ↦ ‖T x‖) '' D)) {x : X} (hx : x ∈ D) :
    ‖T x‖ ≤ supNormOn 𝕜 X Y D T := le_csSup hbdd (Set.mem_image_of_mem _ hx)

lemma norm_apply_le_supNormOn_of_subset_closedBall {D : Set X}
    (hD : D ⊆ Metric.closedBall (0 : X) 1) (T : X →L[𝕜] Y) {x : X} (hx : x ∈ D) :
    ‖T x‖ ≤ supNormOn 𝕜 X Y D T :=
  norm_apply_le_supNormOn_of_bddAbove ⟨‖T‖, fun _ ⟨y, hy, hr⟩ ↦ hr ▸
    (T.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg T) (by simpa using hD hy))⟩ hx

lemma supNormOn_eq_of_forall_le_of_mem {D : Set X} {T : X →L[𝕜] Y} {M : ℝ}
    (h : ∀ x ∈ D, ‖T x‖ ≤ M) {z : X} (hz : z ∈ D) (hTz : ‖T z‖ = M) :
    supNormOn 𝕜 X Y D T = M :=
  le_antisymm (supNormOn_le_of_forall (hTz ▸ norm_nonneg (T z)) h)
    (hTz ▸ norm_apply_le_supNormOn_of_bddAbove ⟨M, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ h x hx⟩ hz)

lemma hasBPBp_iff_exists_hasBPBpWith :
    HasBPBp 𝕜 X Y ↔ ∃ η : ℝ → ℝ, HasBPBpWith 𝕜 X Y η := exists_pos_fun_iff

lemma hasCompactBPBp_iff_exists_hasCompactBPBpWith :
    HasCompactBPBp 𝕜 X Y ↔ ∃ η : ℝ → ℝ, HasCompactBPBpWith 𝕜 X Y η := exists_pos_fun_iff

lemma hasPointwiseBPBp_iff_exists_hasPointwiseBPBpWith :
    HasPointwiseBPBp 𝕜 X Y ↔ ∃ η : ℝ → ℝ, HasPointwiseBPBpWith 𝕜 X Y η := exists_pos_fun_iff

lemma hasBPBpOn_iff_exists_hasBPBpOnWith {D : Set X} :
    HasBPBpOn 𝕜 X Y D ↔ ∃ η : ℝ → ℝ, HasBPBpOnWith 𝕜 X Y D η := exists_pos_fun_iff

lemma hasBPBpOnD_iff_exists_hasBPBpOnDWith {D : Set X} :
    HasBPBpOnD 𝕜 X Y D ↔ ∃ η : ℝ → ℝ, HasBPBpOnDWith 𝕜 X Y D η := exists_pos_fun_iff

lemma HasPointwiseBPBpWith.hasBPBpWith {η : ℝ → ℝ} (h : HasPointwiseBPBpWith 𝕜 X Y η) :
    HasBPBpWith 𝕜 X Y η := fun ε hε ↦ ⟨(h ε hε).1, fun T hT x₀ hx₀ hTx₀ ↦
  let ⟨S, hS, hSx₀, hST⟩ := (h ε hε).2 T hT x₀ hx₀ hTx₀; ⟨S, x₀, hS, hx₀, hSx₀, by simp [hε], hST⟩⟩

/-- The pointwise BPBp implies the BPBp. -/
lemma HasPointwiseBPBp.hasBPBp (h : HasPointwiseBPBp 𝕜 X Y) : HasBPBp 𝕜 X Y :=
  let ⟨_, hη⟩ := hasPointwiseBPBp_iff_exists_hasPointwiseBPBpWith.mp h
  hasBPBp_iff_exists_hasBPBpWith.mpr ⟨_, hη.hasBPBpWith⟩

lemma hasBPBp_of_forall_Ioo {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∃ η > 0, ∀ (T : X →L[𝕜] Y), ‖T‖ = 1 →
      ∀ x₀ ∈ Metric.sphere (0 : X) 1, 1 - η < ‖T x₀‖ → ∃ (S : X →L[𝕜] Y) (x₁ : X),
        ‖S‖ = 1 ∧ x₁ ∈ Metric.sphere (0 : X) 1 ∧ ‖S x₁‖ = 1 ∧ ‖x₁ - x₀‖ < c * ε ∧ ‖S - T‖ < c * ε) :
    HasBPBp 𝕜 X Y :=
  forall_pos_exists_of_Ioo hr hc (fun hab ⟨η, hη₀, hη⟩ ↦ ⟨η, hη₀, fun T hT x₀ hx₀ hTx₀ ↦
    let ⟨S, x₁, hS, hx₁, hSx₁, hx₁₀, hST⟩ := hη T hT x₀ hx₀ hTx₀
    ⟨S, x₁, hS, hx₁, hSx₁, hx₁₀.trans hab, hST.trans hab⟩⟩) h

lemma hasCompactBPBp_of_forall_Ioo {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∃ η > 0, ∀ (T : X →L[𝕜] Y), IsCompactOperator T → ‖T‖ = 1 →
      ∀ x₀ ∈ Metric.sphere (0 : X) 1, 1 - η < ‖T x₀‖ → ∃ (S : X →L[𝕜] Y) (x₁ : X),
        IsCompactOperator S ∧ ‖S‖ = 1 ∧ x₁ ∈ Metric.sphere (0 : X) 1 ∧
          ‖S x₁‖ = 1 ∧ ‖x₁ - x₀‖ < c * ε ∧ ‖S - T‖ < c * ε) : HasCompactBPBp 𝕜 X Y :=
  forall_pos_exists_of_Ioo hr hc (fun hab ⟨η, hη₀, hη⟩ ↦ ⟨η, hη₀, fun T hTc hT x₀ hx₀ hTx₀ ↦
    let ⟨S, x₁, hSc, hS, hx₁, hSx₁, hx₁₀, hST⟩ := hη T hTc hT x₀ hx₀ hTx₀
    ⟨S, x₁, hSc, hS, hx₁, hSx₁, hx₁₀.trans hab, hST.trans hab⟩⟩) h

lemma hasPointwiseBPBp_of_forall_Ioo {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∃ η > 0, ∀ (T : X →L[𝕜] Y), ‖T‖ = 1 →
      ∀ x₀ ∈ Metric.sphere (0 : X) 1, 1 - η < ‖T x₀‖ →
        ∃ S : X →L[𝕜] Y, ‖S‖ = 1 ∧ ‖S x₀‖ = 1 ∧ ‖S - T‖ < c * ε) : HasPointwiseBPBp 𝕜 X Y :=
  forall_pos_exists_of_Ioo hr hc (fun hab ⟨η, hη₀, hη⟩ ↦ ⟨η, hη₀, fun T hT x₀ hx₀ hTx₀ ↦
    let ⟨S, hS, hSx₀, hST⟩ := hη T hT x₀ hx₀ hTx₀; ⟨S, hS, hSx₀, hST.trans hab⟩⟩) h

lemma hasBPBpOn_of_forall_Ioo {D : Set X} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∃ η > 0, ∀ (T : X →L[𝕜] Y), supNormOn 𝕜 X Y D T = 1 →
      ∀ x ∈ D, 1 - η < ‖T x‖ → ∃ (S : X →L[𝕜] Y) (z : X), supNormOn 𝕜 X Y D S = 1 ∧
        z ∈ D ∧ ‖S z‖ = 1 ∧ ‖z - x‖ < c * ε ∧ ‖S - T‖ < c * ε) : HasBPBpOn 𝕜 X Y D :=
  forall_pos_exists_of_Ioo hr hc (fun hab ⟨η, hη₀, hη⟩ ↦ ⟨η, hη₀, fun T hT x hx hTx ↦
    let ⟨S, z, hS, hz, hSz, hzx, hST⟩ := hη T hT x hx hTx
    ⟨S, z, hS, hz, hSz, hzx.trans hab, hST.trans hab⟩⟩) h

lemma hasBPBpOnD_of_forall_Ioo {D : Set X} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∃ η > 0, ∀ (T : X →L[𝕜] Y), supNormOn 𝕜 X Y D T = 1 →
      ∀ x ∈ D, 1 - η < ‖T x‖ → ∃ (S : X →L[𝕜] Y) (z : X), supNormOn 𝕜 X Y D S = 1 ∧
        z ∈ D ∧ ‖S z‖ = 1 ∧ ‖z - x‖ < c * ε ∧ supNormOn 𝕜 X Y D (S - T) < c * ε) :
    HasBPBpOnD 𝕜 X Y D :=
  forall_pos_exists_of_Ioo hr hc (fun hab ⟨η, hη₀, hη⟩ ↦ ⟨η, hη₀, fun T hT x hx hTx ↦
    let ⟨S, z, hS, hz, hSz, hzx, hST⟩ := hη T hT x hx hTx
    ⟨S, z, hS, hz, hSz, hzx.trans hab, hST.trans hab⟩⟩) h

variable {X' Y' : Type*} [SeminormedAddCommGroup X'] [NormedSpace 𝕜 X']
  [SeminormedAddCommGroup Y'] [NormedSpace 𝕜 Y']

lemma HasBPBp.congr (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') (h : HasBPBp 𝕜 X Y) :
    HasBPBp 𝕜 X' Y' := fun ε hε ↦ by
  obtain ⟨η, hη₀, hη⟩ := h ε hε; refine ⟨η, hη₀, fun T' hT' x₀' hx₀' hT'x₀' ↦ ?_⟩
  obtain ⟨S, x₁, hS, hx₁, hSx₁, hx₁₀, hST⟩ := hη (conjCLM eX.symm eY.symm T') (by simp [hT'])
    (eX.symm x₀') (by simpa using hx₀') (by simpa using hT'x₀')
  exact ⟨conjCLM eX eY S, eX x₁, by simp [hS], by simpa using hx₁, by simp [hSx₁],
    by rwa [norm_map_sub_eq], by rwa [norm_conjCLM_sub]⟩

lemma hasBPBp_congr_iff (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') :
    HasBPBp 𝕜 X Y ↔ HasBPBp 𝕜 X' Y' := ⟨fun h ↦ h.congr eX eY, fun h ↦ h.congr eX.symm eY.symm⟩

lemma HasCompactBPBp.congr (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') (h : HasCompactBPBp 𝕜 X Y) :
    HasCompactBPBp 𝕜 X' Y' := fun ε hε ↦ by
  obtain ⟨η, hη₀, hη⟩ := h ε hε; refine ⟨η, hη₀, fun T' hTc hT' x₀' hx₀' hT'x₀' ↦ ?_⟩
  obtain ⟨S, x₁, hSc, hS, hx₁, hSx₁, hx₁₀, hST⟩ := hη (conjCLM eX.symm eY.symm T')
    (isCompactOperator_conjCLM hTc) (by simp [hT']) (eX.symm x₀') (by simpa using hx₀')
    (by simpa using hT'x₀')
  exact ⟨conjCLM eX eY S, eX x₁, isCompactOperator_conjCLM hSc, by simp [hS],
    by simpa using hx₁, by simp [hSx₁], by rwa [norm_map_sub_eq], by rwa [norm_conjCLM_sub]⟩

lemma hasCompactBPBp_congr_iff (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') :
    HasCompactBPBp 𝕜 X Y ↔ HasCompactBPBp 𝕜 X' Y' :=
  ⟨fun h ↦ h.congr eX eY, fun h ↦ h.congr eX.symm eY.symm⟩

lemma HasPointwiseBPBp.congr (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y')
    (h : HasPointwiseBPBp 𝕜 X Y) : HasPointwiseBPBp 𝕜 X' Y' := fun ε hε ↦ by
  obtain ⟨η, hη₀, hη⟩ := h ε hε; refine ⟨η, hη₀, fun T' hT' x₀' hx₀' hT'x₀' ↦ ?_⟩
  obtain ⟨S, hS, hSx₀, hST⟩ := hη (conjCLM eX.symm eY.symm T') (by simp [hT'])
    (eX.symm x₀') (by simpa using hx₀') (by simpa using hT'x₀')
  exact ⟨conjCLM eX eY S, by simp [hS], by simp [hSx₀], by rwa [norm_conjCLM_sub]⟩

@[simp] lemma supNormOn_comp_left (eY : Y ≃ₗᵢ[𝕜] Y') (D : Set X) (T : X →L[𝕜] Y) :
    supNormOn 𝕜 X Y' D (eY.toLinearIsometry.toContinuousLinearMap.comp T) =
      supNormOn 𝕜 X Y D T := by simp [supNormOn]

@[simp] lemma supNormOn_conjCLM (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') (D : Set X)
    (T : X →L[𝕜] Y) :
    supNormOn 𝕜 X' Y' (eX '' D) (conjCLM eX eY T) = supNormOn 𝕜 X Y D T := by
  simp only [supNormOn, Set.image_image, conjCLM_apply, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.symm_apply_apply]

/-- Isometric transport of `HasBPBpOn` along domain and codomain linear isometric equivalences,
carrying `D` to `eX '' D`. -/
lemma HasBPBpOn.congr (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') {D : Set X}
    (h : HasBPBpOn 𝕜 X Y D) : HasBPBpOn 𝕜 X' Y' (eX '' D) := fun ε hε ↦ by
  obtain ⟨η, hη₀, hη⟩ := h ε hε; refine ⟨η, hη₀, fun T' hT' x' hx' hT'x' ↦ ?_⟩
  rcases hx' with ⟨x, hx, rfl⟩
  let T := conjCLM eX.symm eY.symm T'
  have hsupT : supNormOn 𝕜 X Y D T = 1 := by
    rw [← hT', ← supNormOn_conjCLM eX eY D T, show conjCLM eX eY T = T' by ext; simp [T]]
  obtain ⟨S, z, hS, hz, hSz, hzx, hST⟩ := hη T hsupT x hx (by simpa [T] using hT'x')
  exact ⟨conjCLM eX eY S, eX z, by simpa using hS, ⟨z, hz, rfl⟩, by simpa using hSz,
    by rw [← map_sub, eX.norm_map]; exact hzx, by rwa [norm_conjCLM_sub]⟩

lemma hasBPBpOn_congr_iff (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') {D : Set X} :
    HasBPBpOn 𝕜 X Y D ↔ HasBPBpOn 𝕜 X' Y' (eX '' D) :=
  ⟨fun h ↦ h.congr eX eY, fun h ↦ by simpa [Set.image_image] using h.congr eX.symm eY.symm⟩

lemma HasBPBpOn.congr_right (eY : Y ≃ₗᵢ[𝕜] Y') {D : Set X} (h : HasBPBpOn 𝕜 X Y D) :
    HasBPBpOn 𝕜 X Y' D := by
  simpa using h.congr (.refl 𝕜 X) eY

/-- Isometric transport of `HasBPBpOnD` along domain and codomain linear isometric equivalences,
carrying `D` to `eX '' D`. -/
lemma HasBPBpOnD.congr (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') {D : Set X}
    (h : HasBPBpOnD 𝕜 X Y D) : HasBPBpOnD 𝕜 X' Y' (eX '' D) := fun ε hε ↦ by
  obtain ⟨η, hη₀, hη⟩ := h ε hε; refine ⟨η, hη₀, fun T' hT' x' hx' hT'x' ↦ ?_⟩
  rcases hx' with ⟨x, hx, rfl⟩
  let T := conjCLM eX.symm eY.symm T'
  have hsupT : supNormOn 𝕜 X Y D T = 1 := by
    rw [← hT', ← supNormOn_conjCLM eX eY D T, show conjCLM eX eY T = T' by ext; simp [T]]
  obtain ⟨S, z, hS, hz, hSz, hzx, hST⟩ := hη T hsupT x hx (by simpa [T] using hT'x')
  refine ⟨conjCLM eX eY S, eX z, by simpa using hS, ⟨z, hz, rfl⟩, by simpa using hSz,
    by rw [← map_sub, eX.norm_map]; exact hzx, ?_⟩
  rw [show conjCLM eX eY S - T' = conjCLM eX eY (S - T) by ext w; simp [T], supNormOn_conjCLM]
  exact hST

lemma hasBPBpOnD_congr_iff (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') {D : Set X} :
    HasBPBpOnD 𝕜 X Y D ↔ HasBPBpOnD 𝕜 X' Y' (eX '' D) :=
  ⟨fun h ↦ h.congr eX eY, fun h ↦ by simpa [Set.image_image] using h.congr eX.symm eY.symm⟩

lemma HasBPBpOnD.congr_right (eY : Y ≃ₗᵢ[𝕜] Y') {D : Set X} (h : HasBPBpOnD 𝕜 X Y D) :
    HasBPBpOnD 𝕜 X Y' D := by
  simpa using h.congr (.refl 𝕜 X) eY

private lemma norm_apply_sphere_field (T : 𝕜 →L[𝕜] Y) {x₀ : 𝕜}
    (hx₀ : x₀ ∈ Metric.sphere (0 : 𝕜) 1) : ‖T x₀‖ = ‖T‖ := by
  rw [mem_sphere_zero_iff_norm] at hx₀; have hne : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  refine le_antisymm (by simpa [hx₀] using T.le_opNorm x₀)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      conv_lhs => rw [show x = (x * x₀⁻¹) • x₀ by
        rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]]
      rw [T.map_smul, norm_smul, norm_mul, norm_inv, hx₀, inv_one, mul_one, mul_comm])

/-- The pair `(𝕜, Y)` has the pointwise BPBp for every seminormed space `Y`. -/
lemma hasPointwiseBPBp_field_left : HasPointwiseBPBp 𝕜 𝕜 Y := fun ε hε ↦
  ⟨1, zero_lt_one, fun T hT x₀ hx₀ _ ↦
    ⟨T, hT, by rw [norm_apply_sphere_field T hx₀, hT], by simp [hε]⟩⟩

/-- The pair `(𝕜, Y)` has the BPBp for every seminormed space `Y`. -/
lemma hasBPBp_field_left : HasBPBp 𝕜 𝕜 Y := hasPointwiseBPBp_field_left.hasBPBp

/-- The pair `(𝕜, Y)` has the BPBp for compact operators for every seminormed space `Y`. -/
lemma hasCompactBPBp_field_left : HasCompactBPBp 𝕜 𝕜 Y := fun ε hε ↦
  ⟨1, zero_lt_one, fun T hTc hT x₀ hx₀ _ ↦ ⟨T, x₀, hTc, hT, hx₀,
    by rw [norm_apply_sphere_field T hx₀, hT], by simp [hε], by simp [hε]⟩⟩

@[simp] lemma supNormOn_sphere_field (T : 𝕜 →L[𝕜] Y) :
    supNormOn 𝕜 𝕜 Y (Metric.sphere (0 : 𝕜) 1) T = ‖T‖ :=
  supNormOn_eq_of_forall_le_of_mem (z := (1 : 𝕜)) (fun _ hx ↦ (norm_apply_sphere_field T hx).le)
    (by simp) (norm_apply_sphere_field T (by simp))

lemma hasBPBpOn_sphere_field_left : HasBPBpOn 𝕜 𝕜 Y (Metric.sphere (0 : 𝕜) 1) := fun ε hε ↦
  ⟨1, zero_lt_one, fun T hT x₀ hx₀ _ ↦ ⟨T, x₀, hT, hx₀, by
    rw [norm_apply_sphere_field T hx₀, ← supNormOn_sphere_field, hT], by simp [hε], by simp [hε]⟩⟩

lemma hasBPBpOnD_sphere_field_left : HasBPBpOnD 𝕜 𝕜 Y (Metric.sphere (0 : 𝕜) 1) := fun ε hε ↦
  ⟨1, zero_lt_one, fun T hT x₀ hx₀ _ ↦ ⟨T, x₀, hT, hx₀, by
    rw [norm_apply_sphere_field T hx₀, ← supNormOn_sphere_field, hT], by simp [hε], by simp [hε]⟩⟩

lemma not_hasBPBpWith_of_nonpos {η : ℝ → ℝ} (hη : η 1 ≤ 0) : ¬ HasBPBpWith 𝕜 X Y η :=
  fun h ↦ not_lt_of_ge hη (h 1 zero_lt_one).1

lemma not_hasCompactBPBpWith_of_nonpos {η : ℝ → ℝ} (hη : η 1 ≤ 0) :
    ¬ HasCompactBPBpWith 𝕜 X Y η := fun h ↦ not_lt_of_ge hη (h 1 zero_lt_one).1

lemma not_hasPointwiseBPBpWith_of_nonpos {η : ℝ → ℝ} (hη : η 1 ≤ 0) :
    ¬ HasPointwiseBPBpWith 𝕜 X Y η := fun h ↦ not_lt_of_ge hη (h 1 zero_lt_one).1

lemma not_hasBPBpOnWith_of_nonpos (D : Set X) {η : ℝ → ℝ} (hη : η 1 ≤ 0) :
    ¬ HasBPBpOnWith 𝕜 X Y D η := fun h ↦ not_lt_of_ge hη (h 1 zero_lt_one).1

/-- Non-tautology witness on a nontrivial space: `(ℝ × ℝ, ℝ)` does not have pointwise BPBp. -/
lemma not_hasPointwiseBPBp_prod_real : ¬ HasPointwiseBPBp ℝ (ℝ × ℝ) ℝ := by
  intro h; obtain ⟨η, hη₀, hη⟩ := h (1 / 2) (by norm_num)
  let T := ContinuousLinearMap.fst ℝ ℝ ℝ; let δ := min (1 / 2) (η / 2)
  let x₀ : ℝ × ℝ := (1 - δ, 1); let e₁ : ℝ × ℝ := (1, 0); let e₂ : ℝ × ℝ := (0, 1)
  have hT : ‖T‖ = 1 := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [T, Prod.norm_def])
    (by simpa [T, e₁, Prod.norm_def] using T.le_opNorm e₁)
  have hδ : 0 < δ ∧ δ ≤ 1 / 2 ∧ δ < η := ⟨lt_min (by norm_num) (half_pos hη₀), min_le_left _ _,
    (min_le_right _ _).trans_lt (half_lt_self hη₀)⟩
  have hx₀ : x₀ ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_of_nonneg (by linarith), norm_one]
    exact max_eq_right (by linarith)
  obtain ⟨S, hS, hSx₀, hST⟩ := hη T hT x₀ hx₀ (by
    change 1 - η < ‖1 - δ‖; rw [Real.norm_of_nonneg (by linarith)]; linarith)
  have hS_l1 : |S e₁| + |S e₂| ≤ 1 := by
    have h1 : |S e₁ + S e₂| ≤ 1 := by
      rw [← map_add]; simpa [e₁, e₂, Prod.norm_def, hS] using S.le_opNorm (e₁ + e₂)
    have h2 : |S e₁ - S e₂| ≤ 1 := by
      rw [← map_sub]; simpa [e₁, e₂, Prod.norm_def, hS] using S.le_opNorm (e₁ - e₂)
    rcases abs_cases (S e₁) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (S e₂) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [abs_le.mp h1, abs_le.mp h2]
  have hSx₀_le : |S x₀| ≤ (1 - δ) * |S e₁| + |S e₂| := by
    rw [show x₀ = (1 - δ) • e₁ + e₂ by ext <;> simp [x₀, e₁, e₂], map_add, map_smul, smul_eq_mul]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by linarith)])
  rw [Real.norm_eq_abs] at hSx₀; have hSe₁ : S e₁ = 0 := abs_nonpos_iff.mp (by nlinarith)
  linarith [show |(S - T) e₁| = 1 by simp [T, e₁, hSe₁],
    show |(S - T) e₁| ≤ ‖S - T‖ by simpa [e₁, Prod.norm_def] using (S - T).le_opNorm e₁]

end BPBProperty

section BPBPropertyDensity

private lemma norm_real_smul_sub {𝕜 X Y : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {c ε : ℝ} (hc : 0 < c)
    (T S₀ : X →L[𝕜] Y) (hST : ‖S₀ - ((c⁻¹ : ℝ) : 𝕜) • T‖ < ε / c) :
    ‖(c : 𝕜) • S₀ - T‖ < ε := by
  have hsub : (c : 𝕜) • S₀ - T = (c : 𝕜) • (S₀ - ((c⁻¹ : ℝ) : 𝕜) • T) := by
    ext x
    simp only [sub_apply, smul_apply, smul_sub, ← mul_smul, ← RCLike.ofReal_mul,
      mul_inv_cancel₀ hc.ne', RCLike.ofReal_one, one_smul]
  rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos hc]
  exact (mul_lt_mul_of_pos_left hST hc).trans_eq (mul_div_cancel₀ ε hc.ne')

private lemma exists_mem_sphere_one_lt_norm {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : X →L[𝕜] Y} (hT : ‖T‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ x₀ ∈ Metric.sphere (0 : X) 1, 1 - η < ‖T x₀‖ := by
  let m : ℝ := max (1 / 2) (1 - η)
  have hm1 : m < 1 := max_lt (by norm_num) (sub_lt_self _ hη)
  have hm0 : 0 ≤ m := le_max_of_le_left (by positivity)
  by_contra hle; push Not at hle
  have hbound : ‖T‖ ≤ m := ContinuousLinearMap.opNorm_le_bound _ hm0 fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hu : u ∈ Metric.sphere (0 : X) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
      have hTu : ‖T u‖ ≤ m := (hle u hu).trans (le_max_right _ _)
      have hx_eq : T x = (‖x‖ : 𝕜) • T u := by
        simp only [u, map_smul, ← mul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hxpos.ne',
          RCLike.ofReal_one, one_smul]
      rw [hx_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hxpos, mul_comm]
      exact mul_le_mul_of_nonneg_right hTu hxpos.le
  linarith [hT, hm1]

private lemma norm_apply_eq_zero_of_opNorm_eq_zero {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : X →L[𝕜] Y} (hT : ‖T‖ = 0) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) :
    ‖T x₀‖ = ‖T‖ := by
  rw [hT]
  exact le_antisymm (by simpa [hT, mem_sphere_zero_iff_norm.mp hx₀] using T.le_opNorm x₀)
    (norm_nonneg _)

/-- If `X ≠ {0}` and `(X, Y)` has the BPBp over an `RCLike` field `𝕜`, then
`normAttainingSet 𝕜 X Y` is dense in `X →L[𝕜] Y`. -/
theorem HasBPBp.dense_normAttainingSet {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (h : HasBPBp 𝕜 X Y) :
    Dense (normAttainingSet 𝕜 X Y) := Metric.dense_iff.mpr fun T ε hε ↦ by
  rcases eq_or_lt_of_le (norm_nonneg T) with hT0 | hTpos
  · obtain ⟨x₀, hx₀⟩ := exists_mem_sphere_one 𝕜 X
    exact ⟨T, by simpa [dist_eq_norm] using hε,
      ⟨x₀, hx₀, norm_apply_eq_zero_of_opNorm_eq_zero hT0.symm hx₀⟩⟩
  · let c : ℝ := ‖T‖
    let T₀ : X →L[𝕜] Y := ((c⁻¹ : ℝ) : 𝕜) • T
    have hT₀ : ‖T₀‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hTpos), inv_mul_cancel₀ hTpos.ne']
    obtain ⟨η, hη_pos, hη⟩ := h (ε / c) (div_pos hε hTpos)
    obtain ⟨x₀, hx₀, hTx₀⟩ := exists_mem_sphere_one_lt_norm hT₀ hη_pos
    obtain ⟨S₀, x₁, hS₀, hx₁, hS₀x₁, -, hS₀T₀⟩ := hη T₀ hT₀ x₀ hx₀ hTx₀
    refine ⟨(c : 𝕜) • S₀, ?_, IsNormAttaining.smul ⟨x₁, hx₁, hS₀x₁.trans hS₀.symm⟩ _⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact norm_real_smul_sub hTpos T S₀ hS₀T₀

/-- If `X ≠ {0}` and `(X, Y)` has the compact BPBp over an `RCLike` field `𝕜`, then
`normAttainingSet 𝕜 X Y ∩ compactOperators 𝕜 X Y` is dense in `compactOperators 𝕜 X Y`. -/
theorem HasCompactBPBp.compact_subset_closure_na_inter {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (h : HasCompactBPBp 𝕜 X Y) :
    compactOperators 𝕜 X Y ⊆ closure (normAttainingSet 𝕜 X Y ∩ compactOperators 𝕜 X Y) :=
  fun T hTc ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
    rcases eq_or_lt_of_le (norm_nonneg T) with hT0 | hTpos
    · obtain ⟨x₀, hx₀⟩ := exists_mem_sphere_one 𝕜 X
      exact ⟨T, ⟨⟨x₀, hx₀, norm_apply_eq_zero_of_opNorm_eq_zero hT0.symm hx₀⟩, hTc⟩,
        by simpa using hε⟩
    · let c : ℝ := ‖T‖
      let T₀ : X →L[𝕜] Y := ((c⁻¹ : ℝ) : 𝕜) • T
      have hT₀ : ‖T₀‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hTpos),
          inv_mul_cancel₀ hTpos.ne']
      obtain ⟨η, hη_pos, hη⟩ := h (ε / c) (div_pos hε hTpos)
      obtain ⟨x₀, hx₀, hTx₀⟩ := exists_mem_sphere_one_lt_norm hT₀ hη_pos
      obtain ⟨S₀, x₁, hS₀c, hS₀, hx₁, hS₀x₁, -, hS₀T₀⟩ :=
        hη T₀ ((mem_compactOperators_iff.mp hTc).smul _) hT₀ x₀ hx₀ hTx₀
      refine ⟨(c : 𝕜) • S₀, ⟨IsNormAttaining.smul ⟨x₁, hx₁, hS₀x₁.trans hS₀.symm⟩ _,
        hS₀c.smul _⟩, ?_⟩
      rw [dist_eq_norm']
      exact norm_real_smul_sub hTpos T S₀ hS₀T₀

end BPBPropertyDensity

section SpatialStatesAndNumericalRadius

variable (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The set $\Pi(X) = \{ (x, x^*) \in S_X \times S_{X^*} : x^*(x) = 1 \}$ of spatial states. -/
@[expose] def spatialStates : Set (X × StrongDual 𝕜 X) :=
  {p | p.1 ∈ Metric.sphere (0 : X) 1 ∧
    p.2 ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1 ∧ p.2 p.1 = 1}

/-- The numerical radius $v(T) = \sup \{ |x^*(Tx)| : (x, x^*) \in \Pi(X) \}$. -/
@[expose] noncomputable def numericalRadius (T : X →L[𝕜] X) : ℝ :=
  sSup ((fun p : X × StrongDual 𝕜 X ↦ ‖p.2 (T p.1)‖) '' spatialStates 𝕜 X)

/-- An operator `T : X →L[𝕜] X` attains its numerical radius on `spatialStates 𝕜 X`. -/
@[expose] def IsNumericalRadiusAttaining (T : X →L[𝕜] X) : Prop :=
  ∃ p ∈ spatialStates 𝕜 X, ‖p.2 (T p.1)‖ = numericalRadius 𝕜 X T

/-- The set $\mathrm{NRA}(X)$ of all numerical-radius-attaining operators on `X`. -/
@[expose] def numericalRadiusAttainingSet : Set (X →L[𝕜] X) :=
  {T | IsNumericalRadiusAttaining 𝕜 X T}

variable {𝕜 X}

lemma mem_spatialStates_iff {p : X × StrongDual 𝕜 X} :
    p ∈ spatialStates 𝕜 X ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ p.2 p.1 = 1 := by simp [spatialStates]

lemma mk_mem_spatialStates_iff {x : X} {xstar : StrongDual 𝕜 X} :
    (x, xstar) ∈ spatialStates 𝕜 X ↔ ‖x‖ = 1 ∧ ‖xstar‖ = 1 ∧ xstar x = 1 := by simp [spatialStates]

lemma spatialStates_eq_empty_of_subsingleton [Subsingleton X] : spatialStates 𝕜 X = ∅ := by
  ext p; simp only [mem_spatialStates_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp1, -, -⟩; simp [Subsingleton.elim p.1 0] at hp1

private lemma norm_apply_le_opNorm_of_mem_spatialStates (T : X →L[𝕜] X)
    {p : X × StrongDual 𝕜 X} (hp : p ∈ spatialStates 𝕜 X) : ‖p.2 (T p.1)‖ ≤ ‖T‖ := by
  rcases mem_spatialStates_iff.mp hp with ⟨hx, hxstar, -⟩
  exact (p.2.le_opNorm (T p.1)).trans <| by rw [hxstar, one_mul]; simpa [hx] using T.le_opNorm p.1

lemma numericalRadius_nonneg (T : X →L[𝕜] X) : 0 ≤ numericalRadius 𝕜 X T :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

lemma norm_apply_le_numericalRadius (T : X →L[𝕜] X) {p : X × StrongDual 𝕜 X}
    (hp : p ∈ spatialStates 𝕜 X) : ‖p.2 (T p.1)‖ ≤ numericalRadius 𝕜 X T :=
  le_csSup ⟨‖T‖, fun _ ⟨_, hq, hr⟩ ↦ hr ▸ norm_apply_le_opNorm_of_mem_spatialStates T hq⟩
    (Set.mem_image_of_mem _ hp)

lemma numericalRadius_le_of_forall {T : X →L[𝕜] X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p ∈ spatialStates 𝕜 X, ‖p.2 (T p.1)‖ ≤ M) : numericalRadius 𝕜 X T ≤ M :=
  (spatialStates 𝕜 X).eq_empty_or_nonempty.elim (fun he ↦ by simp [numericalRadius, he, hM])
    (fun hne ↦ csSup_le (hne.image _) fun _ ⟨_, hp, hr⟩ ↦ hr ▸ h _ hp)

/-- The numerical radius is bounded above by the operator norm: `v(T) ≤ ‖T‖`. -/
lemma numericalRadius_le_norm (T : X →L[𝕜] X) : numericalRadius 𝕜 X T ≤ ‖T‖ :=
  numericalRadius_le_of_forall (norm_nonneg T) fun _ hp ↦
    norm_apply_le_opNorm_of_mem_spatialStates T hp

@[simp] lemma numericalRadius_zero : numericalRadius 𝕜 X (0 : X →L[𝕜] X) = 0 :=
  le_antisymm ((numericalRadius_le_norm 0).trans (by simp)) (numericalRadius_nonneg 0)

lemma numericalRadius_add_le (S T : X →L[𝕜] X) :
    numericalRadius 𝕜 X (S + T) ≤ numericalRadius 𝕜 X S + numericalRadius 𝕜 X T :=
  numericalRadius_le_of_forall (add_nonneg (numericalRadius_nonneg S) (numericalRadius_nonneg T))
    fun _ hp ↦ by
      rw [add_apply, map_add]; exact (norm_add_le _ _).trans
        (add_le_add (norm_apply_le_numericalRadius S hp) (norm_apply_le_numericalRadius T hp))

lemma numericalRadius_smul (c : 𝕜) (T : X →L[𝕜] X) :
    numericalRadius 𝕜 X (c • T) = ‖c‖ * numericalRadius 𝕜 X T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine le_antisymm (numericalRadius_le_of_forall (mul_nonneg (norm_nonneg c)
      (numericalRadius_nonneg T)) fun _ hp ↦ by
        simpa [smul_apply, map_smul, norm_smul] using
          mul_le_mul_of_nonneg_left (norm_apply_le_numericalRadius T hp) (norm_nonneg c))
    ((le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp <| numericalRadius_le_of_forall
      (mul_nonneg (inv_nonneg.mpr (norm_nonneg c)) (numericalRadius_nonneg (c • T)))
      fun _ hp ↦ (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mpr <| by
        simpa [smul_apply, map_smul, norm_smul] using norm_apply_le_numericalRadius (c • T) hp)

@[simp] lemma numericalRadius_neg (T : X →L[𝕜] X) :
    numericalRadius 𝕜 X (-T) = numericalRadius 𝕜 X T := by
  rw [← neg_one_smul 𝕜 T, numericalRadius_smul, norm_neg, norm_one, one_mul]

variable (𝕜 X) in
/-- The numerical radius bundled as a `Seminorm 𝕜 (X →L[𝕜] X)`. -/
@[expose] noncomputable def numericalRadiusSeminorm : Seminorm 𝕜 (X →L[𝕜] X) :=
  Seminorm.ofSMulLE (numericalRadius 𝕜 X) numericalRadius_zero numericalRadius_add_le
    (fun c T ↦ (numericalRadius_smul c T).le)

@[simp] lemma numericalRadiusSeminorm_apply (T : X →L[𝕜] X) :
    numericalRadiusSeminorm 𝕜 X T = numericalRadius 𝕜 X T := rfl

lemma abs_numericalRadius_sub_le_norm (S T : X →L[𝕜] X) :
    |numericalRadius 𝕜 X S - numericalRadius 𝕜 X T| ≤ ‖S - T‖ :=
  (abs_sub_map_le_sub (numericalRadiusSeminorm 𝕜 X) S T).trans (numericalRadius_le_norm (S - T))

private lemma norm_apply_spatialStates_field (T : 𝕜 →L[𝕜] 𝕜) {p : 𝕜 × StrongDual 𝕜 𝕜}
    (hp : p ∈ spatialStates 𝕜 𝕜) : ‖p.2 (T p.1)‖ = ‖T 1‖ := by
  have heval := (mem_spatialStates_iff.mp hp).2.2
  have h1 : T p.1 = (T 1) • p.1 := by
    conv_lhs => rw [← mul_one p.1, ← smul_eq_mul, T.map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul]
  rw [h1, p.2.map_smul, smul_eq_mul, heval, mul_one]

@[simp] lemma mem_numericalRadiusAttainingSet_iff {T : X →L[𝕜] X} :
    T ∈ numericalRadiusAttainingSet 𝕜 X ↔ IsNumericalRadiusAttaining 𝕜 X T := Iff.rfl

lemma IsNumericalRadiusAttaining.smul {T : X →L[𝕜] X} (hT : IsNumericalRadiusAttaining 𝕜 X T)
    (c : 𝕜) : IsNumericalRadiusAttaining 𝕜 X (c • T) :=
  let ⟨p, hp, hTp⟩ := hT; ⟨p, hp, by simp [numericalRadius_smul, hTp]⟩

lemma not_isNumericalRadiusAttaining_of_subsingleton [Subsingleton X] (T : X →L[𝕜] X) :
    ¬ IsNumericalRadiusAttaining 𝕜 X T := fun ⟨_, hp, _⟩ ↦ by
  rw [spatialStates_eq_empty_of_subsingleton] at hp; exact hp

variable {X' : Type*} [SeminormedAddCommGroup X'] [NormedSpace 𝕜 X']

/-- Transport a spatial state `(x, x^*)` along a linear isometric equivalence `e`. -/
@[expose] noncomputable def mapSpatialState (e : X ≃ₗᵢ[𝕜] X') (p : X × StrongDual 𝕜 X) :
    X' × StrongDual 𝕜 X' :=
  (e p.1, p.2.comp e.symm.toLinearIsometry.toContinuousLinearMap)

@[simp] lemma mapSpatialState_fst (e : X ≃ₗᵢ[𝕜] X') (p : X × StrongDual 𝕜 X) :
    (mapSpatialState e p).1 = e p.1 := rfl

@[simp] lemma mapSpatialState_snd (e : X ≃ₗᵢ[𝕜] X') (p : X × StrongDual 𝕜 X) :
    (mapSpatialState e p).2 = p.2.comp e.symm.toLinearIsometry.toContinuousLinearMap := rfl

@[simp] lemma mapSpatialState_symm_mapSpatialState (e : X ≃ₗᵢ[𝕜] X') (p : X × StrongDual 𝕜 X) :
    mapSpatialState e.symm (mapSpatialState e p) = p := by ext <;> simp

@[simp] lemma mapSpatialState_mapSpatialState_symm (e : X ≃ₗᵢ[𝕜] X') (p' : X' × StrongDual 𝕜 X') :
    mapSpatialState e (mapSpatialState e.symm p') = p' := by ext <;> simp

lemma mapSpatialState_mem_spatialStates (e : X ≃ₗᵢ[𝕜] X') {p : X × StrongDual 𝕜 X}
    (hp : p ∈ spatialStates 𝕜 X) : mapSpatialState e p ∈ spatialStates 𝕜 X' := by
  rcases mem_spatialStates_iff.mp hp with ⟨hx, hxstar, heval⟩
  rw [mem_spatialStates_iff]; exact ⟨by simp [hx], by
    rw [mapSpatialState_snd, show p.2.comp e.symm.toLinearIsometry.toContinuousLinearMap =
      conjCLM e (.refl 𝕜 𝕜) p.2 by ext; rfl, norm_conjCLM, hxstar], by simp [heval]⟩

@[simp] lemma numericalRadius_conjCLM (e : X ≃ₗᵢ[𝕜] X') (T : X →L[𝕜] X) :
    numericalRadius 𝕜 X' (conjCLM e e T) = numericalRadius 𝕜 X T :=
  le_antisymm (numericalRadius_le_of_forall (numericalRadius_nonneg T) fun _ hp' ↦ by
      simpa [mapSpatialState] using
        norm_apply_le_numericalRadius T (mapSpatialState_mem_spatialStates e.symm hp'))
    (numericalRadius_le_of_forall (numericalRadius_nonneg _) fun _ hp ↦ by
      simpa [mapSpatialState] using
        norm_apply_le_numericalRadius (conjCLM e e T) (mapSpatialState_mem_spatialStates e hp))

lemma IsNumericalRadiusAttaining.conjCLM {e : X ≃ₗᵢ[𝕜] X'} {T : X →L[𝕜] X}
    (hT : IsNumericalRadiusAttaining 𝕜 X T) : IsNumericalRadiusAttaining 𝕜 X' (conjCLM e e T) :=
  let ⟨p, hp, hTp⟩ := hT
  ⟨mapSpatialState e p, mapSpatialState_mem_spatialStates e hp, by simp [mapSpatialState, hTp]⟩

@[simp] lemma isNumericalRadiusAttaining_conjCLM_iff (e : X ≃ₗᵢ[𝕜] X') (T : X →L[𝕜] X) :
    IsNumericalRadiusAttaining 𝕜 X' (conjCLM e e T) ↔ IsNumericalRadiusAttaining 𝕜 X T :=
  ⟨fun h ↦ by simpa using h.conjCLM (e := e.symm), fun h ↦ h.conjCLM⟩

private lemma norm_mapSpatialState_snd_sub_eq (e : X ≃ₗᵢ[𝕜] X')
    (q : X × StrongDual 𝕜 X) (p' : X' × StrongDual 𝕜 X') :
    ‖(mapSpatialState e q).2 - p'.2‖ = ‖q.2 - (mapSpatialState e.symm p').2‖ :=
  norm_conjCLM_sub e (.refl 𝕜 𝕜) q.2 p'.2

end SpatialStatesAndNumericalRadius

section SpatialStatesRCLike

/-- Every nontrivial normed space over an `RCLike` field has at least one spatial state. -/
lemma spatialStates_nonempty {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Nontrivial X] : (spatialStates 𝕜 X).Nonempty := by
  obtain ⟨x, hx⟩ := exists_mem_sphere_one 𝕜 X; rw [mem_sphere_zero_iff_norm] at hx
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector 𝕜 x (by simp [hx])
  exact ⟨(x, f), mk_mem_spatialStates_iff.mpr ⟨hx, hf, by simp [hx, hfx]⟩⟩

/-- Over an `RCLike` field `𝕜`, the numerical radius of `T : 𝕜 →L[𝕜] 𝕜` equals `‖T 1‖`. -/
lemma numericalRadius_field {𝕜 : Type*} [RCLike 𝕜] (T : 𝕜 →L[𝕜] 𝕜) :
    numericalRadius 𝕜 𝕜 T = ‖T 1‖ :=
  le_antisymm (numericalRadius_le_of_forall (norm_nonneg _) fun _ hp ↦
      (norm_apply_spatialStates_field T hp).le)
    (let ⟨_, hp⟩ := spatialStates_nonempty (𝕜 := 𝕜) (X := 𝕜);
      norm_apply_spatialStates_field T hp ▸ norm_apply_le_numericalRadius T hp)

/-- In a nontrivial normed space over an `RCLike` field, `0` attains its numerical radius. -/
lemma isNumericalRadiusAttaining_zero {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Nontrivial X] : IsNumericalRadiusAttaining 𝕜 X (0 : X →L[𝕜] X) :=
  let ⟨p, hp⟩ := spatialStates_nonempty (𝕜 := 𝕜) (X := X); ⟨p, hp, by simp⟩

end SpatialStatesRCLike

section BPBPropertyNu

variable (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A seminormed space `X` has `BPBp-nu` with function `η`. -/
@[expose] def HasBPBpNuWith (η : ℝ → ℝ) : Prop :=
  ∀ ε > 0, 0 < η ε ∧ ∀ (T : X →L[𝕜] X), numericalRadius 𝕜 X T = 1 → ∀ p ∈ spatialStates 𝕜 X,
    1 - η ε < ‖p.2 (T p.1)‖ → ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X),
      numericalRadius 𝕜 X S = 1 ∧ q ∈ spatialStates 𝕜 X ∧ ‖q.2 (S q.1)‖ = 1 ∧
        ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε

/-- A seminormed space `X` has the BPBp for the numerical radius (`BPBp-nu`). -/
@[expose] def HasBPBpNu : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ (T : X →L[𝕜] X), numericalRadius 𝕜 X T = 1 → ∀ p ∈ spatialStates 𝕜 X,
    1 - η < ‖p.2 (T p.1)‖ → ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X),
      numericalRadius 𝕜 X S = 1 ∧ q ∈ spatialStates 𝕜 X ∧ ‖q.2 (S q.1)‖ = 1 ∧
        ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε

/-- A seminormed space `X` has `weak BPBp-nu` with function `η`. -/
@[expose] def HasWeakBPBpNuWith (η : ℝ → ℝ) : Prop :=
  ∀ ε > 0, 0 < η ε ∧ ∀ (T : X →L[𝕜] X), numericalRadius 𝕜 X T = 1 → ∀ p ∈ spatialStates 𝕜 X,
    1 - η ε < ‖p.2 (T p.1)‖ → ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X),
      q ∈ spatialStates 𝕜 X ∧ ‖q.2 (S q.1)‖ = numericalRadius 𝕜 X S ∧
        ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε

/-- A seminormed space `X` has the weak BPBp for the numerical radius (`weak BPBp-nu`). -/
@[expose] def HasWeakBPBpNu : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ (T : X →L[𝕜] X), numericalRadius 𝕜 X T = 1 → ∀ p ∈ spatialStates 𝕜 X,
    1 - η < ‖p.2 (T p.1)‖ → ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X),
      q ∈ spatialStates 𝕜 X ∧ ‖q.2 (S q.1)‖ = numericalRadius 𝕜 X S ∧
        ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε

/-- A seminormed space `X` has `BPBp-nu` for compact operators with function `η`. -/
@[expose] def HasCompactBPBpNuWith (η : ℝ → ℝ) : Prop :=
  ∀ ε > 0, 0 < η ε ∧ ∀ (T : X →L[𝕜] X), IsCompactOperator T → numericalRadius 𝕜 X T = 1 →
    ∀ p ∈ spatialStates 𝕜 X, 1 - η ε < ‖p.2 (T p.1)‖ → ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X),
      IsCompactOperator S ∧ numericalRadius 𝕜 X S = 1 ∧ q ∈ spatialStates 𝕜 X ∧
        ‖q.2 (S q.1)‖ = 1 ∧ ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε

/-- A seminormed space `X` has `BPBp-nu` for compact operators. -/
@[expose] def HasCompactBPBpNu : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ (T : X →L[𝕜] X), IsCompactOperator T → numericalRadius 𝕜 X T = 1 →
    ∀ p ∈ spatialStates 𝕜 X, 1 - η < ‖p.2 (T p.1)‖ → ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X),
      IsCompactOperator S ∧ numericalRadius 𝕜 X S = 1 ∧ q ∈ spatialStates 𝕜 X ∧
        ‖q.2 (S q.1)‖ = 1 ∧ ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε

/-- A seminormed space `X` has `weak BPBp-nu` for compact operators with function `η`. -/
@[expose] def HasCompactWeakBPBpNuWith (η : ℝ → ℝ) : Prop :=
  ∀ ε > 0, 0 < η ε ∧ ∀ (T : X →L[𝕜] X), IsCompactOperator T → numericalRadius 𝕜 X T = 1 →
    ∀ p ∈ spatialStates 𝕜 X, 1 - η ε < ‖p.2 (T p.1)‖ → ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X),
      IsCompactOperator S ∧ q ∈ spatialStates 𝕜 X ∧ ‖q.2 (S q.1)‖ = numericalRadius 𝕜 X S ∧
        ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε

/-- A seminormed space `X` has `weak BPBp-nu` for compact operators. -/
@[expose] def HasCompactWeakBPBpNu : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ (T : X →L[𝕜] X), IsCompactOperator T → numericalRadius 𝕜 X T = 1 →
    ∀ p ∈ spatialStates 𝕜 X, 1 - η < ‖p.2 (T p.1)‖ → ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X),
      IsCompactOperator S ∧ q ∈ spatialStates 𝕜 X ∧ ‖q.2 (S q.1)‖ = numericalRadius 𝕜 X S ∧
        ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε

variable {𝕜 X}

lemma hasBPBpNu_iff_exists_hasBPBpNuWith :
    HasBPBpNu 𝕜 X ↔ ∃ η : ℝ → ℝ, HasBPBpNuWith 𝕜 X η := exists_pos_fun_iff

lemma hasWeakBPBpNu_iff_exists_hasWeakBPBpNuWith :
    HasWeakBPBpNu 𝕜 X ↔ ∃ η : ℝ → ℝ, HasWeakBPBpNuWith 𝕜 X η := exists_pos_fun_iff

lemma hasCompactBPBpNu_iff_exists_hasCompactBPBpNuWith :
    HasCompactBPBpNu 𝕜 X ↔ ∃ η : ℝ → ℝ, HasCompactBPBpNuWith 𝕜 X η := exists_pos_fun_iff

lemma hasCompactWeakBPBpNu_iff_exists_hasCompactWeakBPBpNuWith :
    HasCompactWeakBPBpNu 𝕜 X ↔ ∃ η : ℝ → ℝ, HasCompactWeakBPBpNuWith 𝕜 X η := exists_pos_fun_iff

lemma HasBPBpNu.hasWeakBPBpNu (h : HasBPBpNu 𝕜 X) : HasWeakBPBpNu 𝕜 X := fun ε hε ↦ by
  obtain ⟨η, hη₀, hη⟩ := h ε hε; refine ⟨η, hη₀, fun T hT p hp hTp ↦ ?_⟩
  obtain ⟨S, q, hS, hq, hSq, hq2, hq1, hST⟩ := hη T hT p hp hTp
  exact ⟨S, q, hq, hSq.trans hS.symm, hq2, hq1, hST⟩

lemma HasCompactBPBpNu.hasCompactWeakBPBpNu (h : HasCompactBPBpNu 𝕜 X) :
    HasCompactWeakBPBpNu 𝕜 X := fun ε hε ↦ by
  obtain ⟨η, hη₀, hη⟩ := h ε hε; refine ⟨η, hη₀, fun T hTc hT p hp hTp ↦ ?_⟩
  obtain ⟨S, q, hSc, hS, hq, hSq, hq2, hq1, hST⟩ := hη T hTc hT p hp hTp
  exact ⟨S, q, hSc, hq, hSq.trans hS.symm, hq2, hq1, hST⟩

lemma hasBPBpNu_of_forall_Ioo {r : ℝ} (hr : 0 < r)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∃ η > 0, ∀ (T : X →L[𝕜] X), numericalRadius 𝕜 X T = 1 →
      ∀ p ∈ spatialStates 𝕜 X, 1 - η < ‖p.2 (T p.1)‖ → ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X),
        numericalRadius 𝕜 X S = 1 ∧ q ∈ spatialStates 𝕜 X ∧ ‖q.2 (S q.1)‖ = 1 ∧
          ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε) : HasBPBpNu 𝕜 X :=
  forall_pos_exists_of_Ioo hr zero_lt_one (fun hab ⟨η, hη₀, hη⟩ ↦ ⟨η, hη₀, fun T hT p hp hTp ↦
    let ⟨S, q, hS, hq, hSq, hq2, hq1, hST⟩ := hη T hT p hp hTp
    ⟨S, q, hS, hq, hSq, hq2.trans hab, hq1.trans hab, hST.trans hab⟩⟩) (by simpa using h)

lemma hasWeakBPBpNu_of_forall_Ioo {r : ℝ} (hr : 0 < r)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∃ η > 0, ∀ (T : X →L[𝕜] X), numericalRadius 𝕜 X T = 1 →
      ∀ p ∈ spatialStates 𝕜 X, 1 - η < ‖p.2 (T p.1)‖ → ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X),
        q ∈ spatialStates 𝕜 X ∧ ‖q.2 (S q.1)‖ = numericalRadius 𝕜 X S ∧
          ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε) : HasWeakBPBpNu 𝕜 X :=
  forall_pos_exists_of_Ioo hr zero_lt_one (fun hab ⟨η, hη₀, hη⟩ ↦ ⟨η, hη₀, fun T hT p hp hTp ↦
    let ⟨S, q, hq, hSq, hq2, hq1, hST⟩ := hη T hT p hp hTp
    ⟨S, q, hq, hSq, hq2.trans hab, hq1.trans hab, hST.trans hab⟩⟩) (by simpa using h)

lemma hasCompactBPBpNu_of_forall_Ioo {r : ℝ} (hr : 0 < r)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∃ η > 0, ∀ (T : X →L[𝕜] X), IsCompactOperator T →
      numericalRadius 𝕜 X T = 1 → ∀ p ∈ spatialStates 𝕜 X, 1 - η < ‖p.2 (T p.1)‖ →
        ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X), IsCompactOperator S ∧
          numericalRadius 𝕜 X S = 1 ∧ q ∈ spatialStates 𝕜 X ∧ ‖q.2 (S q.1)‖ = 1 ∧
            ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε) : HasCompactBPBpNu 𝕜 X :=
  forall_pos_exists_of_Ioo hr zero_lt_one (fun hab ⟨η, hη₀, hη⟩ ↦ ⟨η, hη₀, fun T hTc hT p hp hTp ↦
    let ⟨S, q, hSc, hS, hq, hSq, hq2, hq1, hST⟩ := hη T hTc hT p hp hTp
    ⟨S, q, hSc, hS, hq, hSq, hq2.trans hab, hq1.trans hab, hST.trans hab⟩⟩) (by simpa using h)

lemma hasCompactWeakBPBpNu_of_forall_Ioo {r : ℝ} (hr : 0 < r)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∃ η > 0, ∀ (T : X →L[𝕜] X), IsCompactOperator T →
      numericalRadius 𝕜 X T = 1 → ∀ p ∈ spatialStates 𝕜 X, 1 - η < ‖p.2 (T p.1)‖ →
        ∃ (S : X →L[𝕜] X) (q : X × StrongDual 𝕜 X), IsCompactOperator S ∧
          q ∈ spatialStates 𝕜 X ∧ ‖q.2 (S q.1)‖ = numericalRadius 𝕜 X S ∧
            ‖q.2 - p.2‖ < ε ∧ ‖q.1 - p.1‖ < ε ∧ ‖S - T‖ < ε) : HasCompactWeakBPBpNu 𝕜 X :=
  forall_pos_exists_of_Ioo hr zero_lt_one (fun hab ⟨η, hη₀, hη⟩ ↦ ⟨η, hη₀, fun T hTc hT p hp hTp ↦
    let ⟨S, q, hSc, hq, hSq, hq2, hq1, hST⟩ := hη T hTc hT p hp hTp
    ⟨S, q, hSc, hq, hSq, hq2.trans hab, hq1.trans hab, hST.trans hab⟩⟩) (by simpa using h)

variable {X' : Type*} [SeminormedAddCommGroup X'] [NormedSpace 𝕜 X']

private lemma bpbNu_congr_step (e : X ≃ₗᵢ[𝕜] X') {S : X →L[𝕜] X} {q : X × StrongDual 𝕜 X}
    {T' : X' →L[𝕜] X'} {p' : X' × StrongDual 𝕜 X'} {ε : ℝ}
    (hq : q ∈ spatialStates 𝕜 X) (hq2 : ‖q.2 - (mapSpatialState e.symm p').2‖ < ε)
    (hq1 : ‖q.1 - (mapSpatialState e.symm p').1‖ < ε) (hST : ‖S - conjCLM e.symm e.symm T'‖ < ε) :
    mapSpatialState e q ∈ spatialStates 𝕜 X' ∧ ‖(mapSpatialState e q).2 - p'.2‖ < ε ∧
      ‖(mapSpatialState e q).1 - p'.1‖ < ε ∧ ‖conjCLM e e S - T'‖ < ε :=
  ⟨mapSpatialState_mem_spatialStates e hq, by rwa [norm_mapSpatialState_snd_sub_eq],
    by rwa [mapSpatialState_fst, norm_map_sub_eq], by rwa [norm_conjCLM_sub]⟩

lemma HasBPBpNu.congr (e : X ≃ₗᵢ[𝕜] X') (h : HasBPBpNu 𝕜 X) : HasBPBpNu 𝕜 X' := fun ε hε ↦ by
  obtain ⟨η, hη₀, hη⟩ := h ε hε; refine ⟨η, hη₀, fun T' hT' p' hp' hT'p' ↦ ?_⟩
  obtain ⟨S, q, hS, hq, hSq, hq2, hq1, hST⟩ := hη (conjCLM e.symm e.symm T') (by simp [hT'])
    (mapSpatialState e.symm p') (mapSpatialState_mem_spatialStates e.symm hp')
    (by simpa [mapSpatialState] using hT'p')
  have ⟨hq', hq2', hq1', hST'⟩ := bpbNu_congr_step e hq hq2 hq1 hST
  exact ⟨conjCLM e e S, mapSpatialState e q, by simp [hS], hq',
    by simpa [mapSpatialState] using hSq, hq2', hq1', hST'⟩

lemma HasWeakBPBpNu.congr (e : X ≃ₗᵢ[𝕜] X') (h : HasWeakBPBpNu 𝕜 X) :
    HasWeakBPBpNu 𝕜 X' := fun ε hε ↦ by
  obtain ⟨η, hη₀, hη⟩ := h ε hε; refine ⟨η, hη₀, fun T' hT' p' hp' hT'p' ↦ ?_⟩
  obtain ⟨S, q, hq, hSq, hq2, hq1, hST⟩ := hη (conjCLM e.symm e.symm T') (by simp [hT'])
    (mapSpatialState e.symm p') (mapSpatialState_mem_spatialStates e.symm hp')
    (by simpa [mapSpatialState] using hT'p')
  have ⟨hq', hq2', hq1', hST'⟩ := bpbNu_congr_step e hq hq2 hq1 hST
  exact ⟨conjCLM e e S, mapSpatialState e q, hq',
    by simpa [mapSpatialState] using hSq, hq2', hq1', hST'⟩

lemma HasCompactBPBpNu.congr (e : X ≃ₗᵢ[𝕜] X') (h : HasCompactBPBpNu 𝕜 X) :
    HasCompactBPBpNu 𝕜 X' := fun ε hε ↦ by
  obtain ⟨η, hη₀, hη⟩ := h ε hε; refine ⟨η, hη₀, fun T' hTc hT' p' hp' hT'p' ↦ ?_⟩
  obtain ⟨S, q, hSc, hS, hq, hSq, hq2, hq1, hST⟩ := hη (conjCLM e.symm e.symm T')
    (isCompactOperator_conjCLM hTc) (by simp [hT']) (mapSpatialState e.symm p')
    (mapSpatialState_mem_spatialStates e.symm hp') (by simpa [mapSpatialState] using hT'p')
  have ⟨hq', hq2', hq1', hST'⟩ := bpbNu_congr_step e hq hq2 hq1 hST
  exact ⟨conjCLM e e S, mapSpatialState e q, isCompactOperator_conjCLM hSc, by simp [hS], hq',
    by simpa [mapSpatialState] using hSq, hq2', hq1', hST'⟩

lemma HasCompactWeakBPBpNu.congr (e : X ≃ₗᵢ[𝕜] X') (h : HasCompactWeakBPBpNu 𝕜 X) :
    HasCompactWeakBPBpNu 𝕜 X' := fun ε hε ↦ by
  obtain ⟨η, hη₀, hη⟩ := h ε hε; refine ⟨η, hη₀, fun T' hTc hT' p' hp' hT'p' ↦ ?_⟩
  obtain ⟨S, q, hSc, hq, hSq, hq2, hq1, hST⟩ := hη (conjCLM e.symm e.symm T')
    (isCompactOperator_conjCLM hTc) (by simp [hT']) (mapSpatialState e.symm p')
    (mapSpatialState_mem_spatialStates e.symm hp') (by simpa [mapSpatialState] using hT'p')
  have ⟨hq', hq2', hq1', hST'⟩ := bpbNu_congr_step e hq hq2 hq1 hST
  exact ⟨conjCLM e e S, mapSpatialState e q, isCompactOperator_conjCLM hSc, hq',
    by simpa [mapSpatialState] using hSq, hq2', hq1', hST'⟩

lemma not_hasBPBpNuWith_of_nonpos {η : ℝ → ℝ} (hη : η 1 ≤ 0) : ¬ HasBPBpNuWith 𝕜 X η :=
  fun h ↦ not_lt_of_ge hη (h 1 zero_lt_one).1

lemma not_hasWeakBPBpNuWith_of_nonpos {η : ℝ → ℝ} (hη : η 1 ≤ 0) : ¬ HasWeakBPBpNuWith 𝕜 X η :=
  fun h ↦ not_lt_of_ge hη (h 1 zero_lt_one).1

end BPBPropertyNu

section BPBPropertyNuField

/-- Every `RCLike` field `𝕜` viewed as a 1-dimensional Banach space satisfies `HasBPBpNu 𝕜 𝕜`. -/
lemma hasBPBpNu_field (𝕜 : Type*) [RCLike 𝕜] : HasBPBpNu 𝕜 𝕜 := fun ε hε ↦ ⟨1, zero_lt_one,
  fun T hT p hp _ ↦ ⟨T, p, hT, hp, by rw [norm_apply_spatialStates_field T hp,
    ← numericalRadius_field, hT], by simp [hε], by simp [hε], by simp [hε]⟩⟩

lemma hasWeakBPBpNu_field (𝕜 : Type*) [RCLike 𝕜] : HasWeakBPBpNu 𝕜 𝕜 :=
  (hasBPBpNu_field 𝕜).hasWeakBPBpNu

lemma hasCompactBPBpNu_field (𝕜 : Type*) [RCLike 𝕜] : HasCompactBPBpNu 𝕜 𝕜 := fun ε hε ↦
  ⟨1, zero_lt_one, fun T hTc hT p hp _ ↦ ⟨T, p, hTc, hT, hp, by rw [norm_apply_spatialStates_field
    T hp, ← numericalRadius_field, hT], by simp [hε], by simp [hε], by simp [hε]⟩⟩

lemma hasCompactWeakBPBpNu_field (𝕜 : Type*) [RCLike 𝕜] : HasCompactWeakBPBpNu 𝕜 𝕜 :=
  (hasCompactBPBpNu_field 𝕜).hasCompactWeakBPBpNu

end BPBPropertyNuField

section BPBPropertyNuDensity

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_spatialState_gt_of_numericalRadius_eq_one [Nontrivial X]
    {T : X →L[𝕜] X} (hT : numericalRadius 𝕜 X T = 1) {η : ℝ} (hη : 0 < η) :
    ∃ p ∈ spatialStates 𝕜 X, 1 - η < ‖p.2 (T p.1)‖ := by
  have hlt : 1 - η < numericalRadius 𝕜 X T := by linarith
  obtain ⟨_, ⟨p, hp, rfl⟩, hTp⟩ :=
    exists_lt_of_lt_csSup ((spatialStates_nonempty (𝕜 := 𝕜) (X := X)).image _) hlt
  exact ⟨p, hp, hTp⟩

private lemma mem_closure_nra_of_weak_approx [Nontrivial X] {P : (X →L[𝕜] X) → Prop}
    (hP_smul : ∀ {S : X →L[𝕜] X} (c : 𝕜), P S → P (c • S)) {T : X →L[𝕜] X} (hPT : P T)
    (h : ∀ T₀ : X →L[𝕜] X, P T₀ → numericalRadius 𝕜 X T₀ = 1 → ∀ δ > 0,
      ∃ S₀ ∈ numericalRadiusAttainingSet 𝕜 X, P S₀ ∧ ‖S₀ - T₀‖ < δ) :
    T ∈ closure {S | S ∈ numericalRadiusAttainingSet 𝕜 X ∧ P S} :=
  Metric.mem_closure_iff.mpr fun ε hε ↦ by
    rcases eq_or_lt_of_le (numericalRadius_nonneg T) with hT0 | hTpos
    · obtain ⟨p, hp⟩ := spatialStates_nonempty (𝕜 := 𝕜) (X := X)
      have hTp : ‖p.2 (T p.1)‖ = numericalRadius 𝕜 X T :=
        (le_antisymm (hT0 ▸ norm_apply_le_numericalRadius T hp) (norm_nonneg _)).trans hT0
      exact ⟨T, ⟨⟨p, hp, hTp⟩, hPT⟩, by simpa using hε⟩
    · let c : ℝ := numericalRadius 𝕜 X T
      let T₀ : X →L[𝕜] X := ((c⁻¹ : ℝ) : 𝕜) • T
      have hT₀ : numericalRadius 𝕜 X T₀ = 1 := by
        rw [numericalRadius_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hTpos),
          inv_mul_cancel₀ hTpos.ne']
      obtain ⟨S₀, hS₀, hPS₀, hS₀T₀⟩ := h T₀ (hP_smul _ hPT) hT₀ (ε / c) (div_pos hε hTpos)
      refine ⟨(c : 𝕜) • S₀, ⟨hS₀.smul _, hP_smul _ hPS₀⟩, ?_⟩
      rw [dist_eq_norm']
      exact norm_real_smul_sub hTpos T S₀ hS₀T₀

/-- On a nontrivial normed space `X` over an `RCLike` field, the weak BPBp for the numerical radius
implies that `numericalRadiusAttainingSet 𝕜 X` is dense in `X →L[𝕜] X`. -/
theorem HasWeakBPBpNu.dense_numericalRadiusAttainingSet [Nontrivial X] (h : HasWeakBPBpNu 𝕜 X) :
    Dense (numericalRadiusAttainingSet 𝕜 X) := fun T ↦ by
  have hmem := mem_closure_nra_of_weak_approx (P := fun _ : X →L[𝕜] X ↦ True)
    (fun _ _ ↦ trivial) (T := T) trivial fun T₀ _ hT₀ δ hδ ↦ by
      obtain ⟨η, hη_pos, hη⟩ := h δ hδ
      obtain ⟨p, hp, hTp⟩ := exists_spatialState_gt_of_numericalRadius_eq_one hT₀ hη_pos
      obtain ⟨S, q, hq, hSq, -, -, hST⟩ := hη T₀ hT₀ p hp hTp
      exact ⟨S, ⟨q, hq, hSq⟩, trivial, hST⟩
  simpa only [and_true, Set.ofPred_mem_eq] using hmem

/-- On a nontrivial normed space `X` over an `RCLike` field, the BPBp for the numerical radius
implies that `numericalRadiusAttainingSet 𝕜 X` is dense in `X →L[𝕜] X`. -/
theorem HasBPBpNu.dense_numericalRadiusAttainingSet [Nontrivial X] (h : HasBPBpNu 𝕜 X) :
    Dense (numericalRadiusAttainingSet 𝕜 X) :=
  h.hasWeakBPBpNu.dense_numericalRadiusAttainingSet

/-- On a nontrivial normed space `X` over an `RCLike` field, the weak BPBp for the numerical radius
for compact operators implies that `numericalRadiusAttainingSet 𝕜 X ∩ compactOperators 𝕜 X X` is
dense in `compactOperators 𝕜 X X`. -/
theorem HasCompactWeakBPBpNu.compact_subset_closure_nra_inter
    [Nontrivial X] (h : HasCompactWeakBPBpNu 𝕜 X) :
    compactOperators 𝕜 X X ⊆
      closure (numericalRadiusAttainingSet 𝕜 X ∩ compactOperators 𝕜 X X) := fun _ hTc ↦
  mem_closure_nra_of_weak_approx (P := (· ∈ compactOperators 𝕜 X X))
    (fun c hS ↦ (mem_compactOperators_iff.mp hS).smul c) hTc fun T₀ hT₀c hT₀ δ hδ ↦ by
      obtain ⟨η, hη_pos, hη⟩ := h δ hδ
      obtain ⟨p, hp, hTp⟩ := exists_spatialState_gt_of_numericalRadius_eq_one hT₀ hη_pos
      obtain ⟨S, q, hSc, hq, hSq, -, -, hST⟩ := hη T₀ hT₀c hT₀ p hp hTp
      exact ⟨S, ⟨q, hq, hSq⟩, hSc, hST⟩

/-- On a nontrivial normed space `X` over an `RCLike` field, the BPBp for the numerical radius for
compact operators implies that `numericalRadiusAttainingSet 𝕜 X ∩ compactOperators 𝕜 X X` is dense
in `compactOperators 𝕜 X X`. -/
theorem HasCompactBPBpNu.compact_subset_closure_nra_inter
    [Nontrivial X] (h : HasCompactBPBpNu 𝕜 X) :
    compactOperators 𝕜 X X ⊆
      closure (numericalRadiusAttainingSet 𝕜 X ∩ compactOperators 𝕜 X X) :=
  h.hasCompactWeakBPBpNu.compact_subset_closure_nra_inter

end BPBPropertyNuDensity

section L1DiagonalWitness

private lemma l1DiagWeight_bounds (n : ℕ) :
    0 < 1 - 1 / ((n : ℝ) + 2) ∧ 1 - 1 / ((n : ℝ) + 2) < 1 :=
  ⟨by linarith [(div_lt_one (by positivity)).mpr (show (1 : ℝ) < (n : ℝ) + 2 by
      linarith [Nat.cast_nonneg (α := ℝ) n])], sub_lt_self _ (by positivity)⟩

private lemma norm_l1Diag_term_le (n : ℕ) (r : ℝ) : ‖(1 - 1 / ((n : ℝ) + 2)) * r‖ ≤ ‖r‖ := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (l1DiagWeight_bounds n).1, ← Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (l1DiagWeight_bounds n).2.le

private lemma summable_l1Diag (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖(1 - 1 / ((n : ℝ) + 2)) * x n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_l1Diag_term_le n (x n))
    (by simpa using (lp.memℓp x).summable (by norm_num))

/-- Diagonal operator `(Tx)_n = (1 - 1 / (n + 2)) x_n` on `lp (fun _ : ℕ ↦ ℝ) 1`, attaining
neither its norm nor its numerical radius. -/
noncomputable def l1DiagOp : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * x n,
        memℓp_gen (by simpa [ENNReal.toReal_one] using summable_l1Diag x)⟩
      map_add' := fun _ _ ↦ by ext n; exact mul_add _ _ _
      map_smul' := fun _ _ ↦ by ext n; exact mul_left_comm _ _ _ } 1 fun x ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
      exact (summable_l1Diag x).tsum_le_tsum (fun n ↦ norm_l1Diag_term_le n (x n))
        (by simpa using (lp.memℓp x).summable (by norm_num))

@[simp] lemma l1DiagOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    l1DiagOp x n = (1 - 1 / ((n : ℝ) + 2)) * x n := by
  rw [l1DiagOp, LinearMap.mkContinuous_apply]; rfl

/-- The numerical radius of `l1DiagOp` equals `1`. -/
lemma numericalRadius_l1DiagOp : numericalRadius ℝ (lp (fun _ : ℕ ↦ ℝ) 1) l1DiagOp = 1 := by
  refine le_antisymm ((numericalRadius_le_norm l1DiagOp).trans
    (LinearMap.mkContinuous_norm_le _ zero_le_one _)) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - numericalRadius ℝ (lp (fun _ : ℕ ↦ ℝ) 1) l1DiagOp))
  let e : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 n 1
  let f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n
  have hmem : (e, f) ∈ spatialStates ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
    have he : ‖e‖ = 1 := by simp [e, lp.norm_single]
    have hfe : f e = 1 := lp.single_apply_self 1 n 1
    exact mk_mem_spatialStates_iff.mpr ⟨he, le_antisymm (LinearMap.mkContinuous_norm_le _
      zero_le_one _) (by simpa [he, hfe] using f.le_opNorm e), hfe⟩
  have heval : ‖f (l1DiagOp e)‖ = 1 - 1 / ((n : ℝ) + 2) := by
    change ‖l1DiagOp e n‖ = _
    rw [l1DiagOp_apply, lp.single_apply_self, mul_one,
      Real.norm_of_nonneg (l1DiagWeight_bounds n).1.le]
  have h2 : 1 / ((n : ℝ) + 2) < 1 - numericalRadius ℝ (lp (fun _ : ℕ ↦ ℝ) 1) l1DiagOp := by
    rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ (sub_pos.mpr hlt)]; linarith
  linarith [heval ▸ norm_apply_le_numericalRadius l1DiagOp hmem]

/-- The operator norm of `l1DiagOp` equals `1`. -/
lemma norm_l1DiagOp : ‖l1DiagOp‖ = 1 :=
  le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _)
    (numericalRadius_l1DiagOp ▸ numericalRadius_le_norm l1DiagOp)

private lemma norm_l1DiagOp_apply_lt_one {x : lp (fun _ : ℕ ↦ ℝ) 1} (hx : ‖x‖ = 1) :
    ‖l1DiagOp x‖ < 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x k ≠ 0 := by
    by_contra hall; push Not at hall; have h0 : x = 0 := by ext n; exact hall n
    simp [h0] at hx
  have hx_sum : ∑' n, ‖x n‖ = 1 := by simpa [hx] using (lp.norm_eq_tsum_rpow (by norm_num) x).symm
  rw [lp.norm_eq_tsum_rpow (by norm_num)]; simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  exact hx_sum ▸ (summable_l1Diag x).tsum_lt_tsum (i := k) (fun n ↦ norm_l1Diag_term_le n (x n))
    (by rw [l1DiagOp_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (l1DiagWeight_bounds k).1,
        ← Real.norm_eq_abs]
        exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hk) (l1DiagWeight_bounds k).2)
    (by simpa using (lp.memℓp x).summable (by norm_num))

/-- Non-tautology witness on a nontrivial Banach space: `l1DiagOp` does not attain its norm. -/
lemma not_isNormAttaining_l1DiagOp :
    ¬ IsNormAttaining ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1) l1DiagOp := by
  rintro ⟨x, hx, hTx⟩; rw [mem_sphere_zero_iff_norm] at hx
  linarith [norm_l1DiagOp_apply_lt_one hx, norm_l1DiagOp]

/-- Non-tautology witness: `l1DiagOp` does not attain its numerical radius. -/
lemma not_isNumericalRadiusAttaining_l1DiagOp :
    ¬ IsNumericalRadiusAttaining ℝ (lp (fun _ : ℕ ↦ ℝ) 1) l1DiagOp := by
  rintro ⟨p, hp, hTp⟩; rcases mem_spatialStates_iff.mp hp with ⟨hp1, hp2, -⟩
  linarith [norm_l1DiagOp_apply_lt_one hp1, numericalRadius_l1DiagOp,
    show ‖p.2 (l1DiagOp p.1)‖ ≤ ‖l1DiagOp p.1‖ by simpa [hp2] using p.2.le_opNorm (l1DiagOp p.1)]

end L1DiagonalWitness

end PaperLib.BishopPhelpsBollobas
