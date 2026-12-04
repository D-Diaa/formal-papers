/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.ChernWeilInvariance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Elementary Symmetric Chern–Weil Classes and Real Pontryagin Classes

This module constructs the elementary symmetric Chern–Weil forms via Newton's identities, defines
the real Pontryagin forms and canonical connection-independent real Pontryagin classes
`p_k(TM) ∈ H^{4k}_{dR}(M; ℝ)` of a Hausdorff smooth manifold `M` modeled on a finite-dimensional
real normed space `E`, and establishes their connection-independence, explicit trace-free first
Pontryagin form, vanishing criteria, Riemannian realization via the Levi-Civita connection, and
vanishing on normed spaces.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ChernWeil.chernWeilElemForm` and `ChernWeil.chernWeilElemClass`: elementary symmetric
  Chern–Weil `2m`-forms (defined via Newton's identities) and their de Rham cohomology classes.
* `ChernWeil.chernWeilPontryaginForm` and `ChernWeil.chernWeilPontryaginClass`: Pontryagin
  `4k`-forms and their de Rham cohomology classes for a smooth tangent connection.
* `ChernWeil.realPontryaginClass`: the canonical connection-independent real Pontryagin class
  `p_k(TM) ∈ H^{4k}_{dR}(M; ℝ)`.
* `ChernWeil.smoothTangentConnectionOfRiemannian`: smooth tangent connection induced by the
  Levi-Civita connection of a smooth Riemannian bundle metric on `TM`.

## Main results

* `ChernWeil.chernWeilElemForm_mem_closedForms`, `ChernWeil.chernWeilElemClass_eq`, and
  `ChernWeil.chernWeilElemForm_eq_zero_of_power_eq_zero`: closedness, connection-independence,
  and vanishing of the elementary symmetric Chern–Weil forms and classes.
* `ChernWeil.chernWeilPontryaginClass_eq` and
  `ChernWeil.chernWeilPontryaginForm_one_of_trace_zero`: invariance of Pontryagin classes and
  explicit formula for the first Pontryagin form when the curvature is trace-free.
* `ChernWeil.realPontryaginClass_eq_of_connection`,
  `ChernWeil.realPontryaginClass_zero_of_connection`,
  `ChernWeil.realPontryaginClass_eq_zero_of_trace_and_sq_zero`, and
  `ChernWeil.realPontryaginClass_normedSpace_eq_zero`: representation, degree-zero unit class,
  curvature vanishing criterion, and vanishing on finite-dimensional real normed spaces.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace ChernWeil

section ElementaryAndPontryaginClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-! ### Elementary symmetric Chern–Weil forms and classes (Newton's identities) -/

/-- Elementary symmetric Chern–Weil `2m`-forms, defined recursively from the power-sum forms
`chernWeilPowerForm D r` via Newton's identities. -/
def chernWeilElemForm (D : SmoothTangentConnection I M) :
    (m : ℕ) → SmoothForm I M ℝ (2 * m)
  | 0 => constZeroForm I M 1
  | m + 1 =>
    ((1 : ℝ) / (m + 1 : ℝ)) •
      ∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ)) •
        castSmoothForm (by omega)
          (SmoothForm.wedge (chernWeilElemForm D (m - j)) (chernWeilPowerForm D (j + 1)))

/-- The degree-zero elementary symmetric Chern–Weil form is the constant `0`-form `1`. -/
@[simp]
theorem chernWeilElemForm_zero (D : SmoothTangentConnection I M) :
    chernWeilElemForm D 0 = constZeroForm I M 1 := by
  rw [chernWeilElemForm]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem castSmoothForm_wedge_constZeroForm_one {k : ℕ} (φ : SmoothForm I M ℝ k) :
    castSmoothForm (by omega : 0 + k = k) (SmoothForm.wedge (constZeroForm I M 1) φ) = φ := by
  ext x v
  rw [castSmoothForm_apply]
  have hw := SmoothForm.coe_wedge (constZeroForm I M 1) φ
  have hxw : (SmoothForm.wedge (constZeroForm I M 1) φ).1 x (v ∘ Fin.cast (by omega)) =
      RoughForm.wedge (constZeroForm I M 1).1 φ.1 x (v ∘ Fin.cast (by omega)) :=
    congrArg (fun f : RoughForm I M ℝ (0 + k) ↦ f x (v ∘ Fin.cast (by omega))) hw
  rw [hxw, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_apply_zero_left]
  simp only [constZeroForm_apply, ContinuousLinearMap.mul_apply', one_mul]
  congr 1

/-- The degree-two elementary symmetric Chern–Weil form equals `chernWeilPowerForm D 1`. -/
@[simp]
theorem chernWeilElemForm_one (D : SmoothTangentConnection I M) :
    chernWeilElemForm D 1 = chernWeilPowerForm D 1 := by
  rw [chernWeilElemForm, Fin.sum_univ_one]
  simp only [Nat.cast_zero, zero_add, div_one, one_smul, Fin.val_zero, pow_zero, Nat.sub_zero,
    chernWeilElemForm_zero]
  exact castSmoothForm_wedge_constZeroForm_one (chernWeilPowerForm D 1)

/-- Explicit formula for `chernWeilElemForm D 2 = (1/2) (p_1 ∧ p_1 - p_2)`. -/
theorem chernWeilElemForm_two (D : SmoothTangentConnection I M) :
    chernWeilElemForm D 2 =
      (1 / 2 : ℝ) •
        (castSmoothForm (by omega)
            (SmoothForm.wedge (chernWeilPowerForm D 1) (chernWeilPowerForm D 1)) -
          chernWeilPowerForm D 2) := by
  rw [chernWeilElemForm, Fin.sum_univ_two]
  simp only [Nat.cast_one, Fin.val_zero, pow_zero, one_smul, Nat.sub_zero, chernWeilElemForm_one,
    Fin.val_one, pow_one, neg_smul, ← sub_eq_add_neg]
  norm_num only
  rw [chernWeilElemForm_zero, castSmoothForm_wedge_constZeroForm_one (chernWeilPowerForm D 2)]

/-- Every elementary symmetric Chern–Weil form `chernWeilElemForm D m` is closed. -/
theorem chernWeilElemForm_mem_closedForms (D : SmoothTangentConnection I M) (m : ℕ) :
    chernWeilElemForm D m ∈ closedForms I M (2 * m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [chernWeilElemForm_zero]; exact constZeroForm_mem_closedForms 1
    | succ m =>
      rw [chernWeilElemForm]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_)
      exact castSmoothForm_mem_closedForms (by omega)
        (SmoothForm.wedge_mem_closedForms (ih (m - j) (by omega))
          (chernWeilPowerForm_mem_closedForms D (j + 1)))

/-- The de Rham cohomology class of the `m`-th elementary symmetric Chern–Weil form. -/
def chernWeilElemClass (D : SmoothTangentConnection I M) (m : ℕ) :
    deRhamCohomology I M (2 * m) :=
  deRhamCohomology.mk I (2 * m) ⟨chernWeilElemForm D m, chernWeilElemForm_mem_closedForms D m⟩

/-- Connection-independence of the elementary symmetric Chern–Weil classes. -/
theorem chernWeilElemClass_eq (D₀ D₁ : SmoothTangentConnection I M) (m : ℕ) :
    chernWeilElemClass D₀ m = chernWeilElemClass D₁ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [chernWeilElemClass, chernWeilElemClass]
      congr 1; exact Subtype.ext (by simp)
    | succ m =>
      rw [chernWeilElemClass, chernWeilElemClass, eq_comm, ← sub_eq_zero, ← map_sub,
        deRhamCohomology.mk_eq_zero_iff]
      change chernWeilElemForm D₁ (m + 1) - chernWeilElemForm D₀ (m + 1) ∈
        exactForms I M (2 * (m + 1))
      rw [chernWeilElemForm, chernWeilElemForm, ← smul_sub, ← Finset.sum_sub_distrib]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
      rw [← smul_sub, ← castSmoothForm_sub]
      refine Submodule.smul_mem _ _ (castSmoothForm_mem_exactForms (by omega) ?_)
      have he_ex : chernWeilElemForm D₁ (m - j) - chernWeilElemForm D₀ (m - j) ∈
          exactForms I M (2 * (m - j)) := by
        have h := ih (m - j) (by omega)
        rwa [chernWeilElemClass, chernWeilElemClass, eq_comm, ← sub_eq_zero, ← map_sub,
          deRhamCohomology.mk_eq_zero_iff] at h
      have hdecomp :
          SmoothForm.wedge (chernWeilElemForm D₁ (m - j)) (chernWeilPowerForm D₁ (j + 1)) -
            SmoothForm.wedge (chernWeilElemForm D₀ (m - j)) (chernWeilPowerForm D₀ (j + 1)) =
          SmoothForm.wedge (chernWeilElemForm D₁ (m - j) - chernWeilElemForm D₀ (m - j))
            (chernWeilPowerForm D₁ (j + 1)) +
          SmoothForm.wedge (chernWeilElemForm D₀ (m - j))
            (chernWeilPowerForm D₁ (j + 1) - chernWeilPowerForm D₀ (j + 1)) := by
        simp only [map_sub, LinearMap.sub_apply]; abel
      rw [hdecomp]
      exact Submodule.add_mem _
        (SmoothForm.wedge_mem_exactForms_of_left_mem he_ex
          (chernWeilPowerForm_mem_closedForms D₁ (j + 1)))
        (SmoothForm.wedge_mem_exactForms_of_right_mem
          (chernWeilElemForm_mem_closedForms D₀ (m - j))
          (chernWeilPowerForm_sub_mem_exactForms D₀ D₁ (j + 1)))

/-- If all positive-degree power-sum Chern–Weil forms vanish, then all positive-degree elementary
symmetric Chern–Weil forms vanish as well. -/
theorem chernWeilElemForm_eq_zero_of_power_eq_zero (D : SmoothTangentConnection I M)
    (h : ∀ r : ℕ, 1 ≤ r → chernWeilPowerForm D r = 0) {m : ℕ} (hm : 1 ≤ m) :
    chernWeilElemForm D m = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [chernWeilElemForm]
  have hsum : ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) •
      castSmoothForm (by omega : 2 * (n - j) + 2 * (j + 1) = 2 * (n + 1))
        (SmoothForm.wedge (chernWeilElemForm D (n - j)) (chernWeilPowerForm D (j + 1))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [h (j + 1) (by omega), map_zero, castSmoothForm_zero, smul_zero]
  rw [hsum, smul_zero]

/-! ### Canonical real Pontryagin forms and classes -/

/-- The `k`-th real Pontryagin `4k`-form associated to a smooth tangent connection `D`:
`p_k(D) = (2π)^{-2k} e_{2k}(Ω)`. -/
def chernWeilPontryaginForm (D : SmoothTangentConnection I M) (k : ℕ) :
    SmoothForm I M ℝ (4 * k) :=
  (1 / (2 * Real.pi) ^ (2 * k)) • castSmoothForm (by omega) (chernWeilElemForm D (2 * k))

/-- Every Pontryagin form `chernWeilPontryaginForm D k` is closed. -/
theorem chernWeilPontryaginForm_mem_closedForms (D : SmoothTangentConnection I M) (k : ℕ) :
    chernWeilPontryaginForm D k ∈ closedForms I M (4 * k) :=
  Submodule.smul_mem _ _
    (castSmoothForm_mem_closedForms (by omega) (chernWeilElemForm_mem_closedForms D (2 * k)))

/-- The `k`-th real Pontryagin cohomology class represented by a smooth tangent connection `D`. -/
def chernWeilPontryaginClass (D : SmoothTangentConnection I M) (k : ℕ) :
    deRhamCohomology I M (4 * k) :=
  deRhamCohomology.mk I (4 * k)
    ⟨chernWeilPontryaginForm D k, chernWeilPontryaginForm_mem_closedForms D k⟩

/-- Definitional unfolding of `chernWeilPontryaginClass`. -/
theorem chernWeilPontryaginClass_def (D : SmoothTangentConnection I M) (k : ℕ) :
    chernWeilPontryaginClass D k =
      deRhamCohomology.mk I (4 * k)
        ⟨chernWeilPontryaginForm D k, chernWeilPontryaginForm_mem_closedForms D k⟩ := by
  rfl

/-- Connection-independence of the real Pontryagin cohomology classes. -/
theorem chernWeilPontryaginClass_eq (D₀ D₁ : SmoothTangentConnection I M) (k : ℕ) :
    chernWeilPontryaginClass D₀ k = chernWeilPontryaginClass D₁ k := by
  rw [chernWeilPontryaginClass, chernWeilPontryaginClass, eq_comm, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff]
  change chernWeilPontryaginForm D₁ k - chernWeilPontryaginForm D₀ k ∈ exactForms I M (4 * k)
  rw [chernWeilPontryaginForm, chernWeilPontryaginForm, ← smul_sub, ← castSmoothForm_sub]
  refine Submodule.smul_mem _ _ (castSmoothForm_mem_exactForms (by omega) ?_)
  have h := chernWeilElemClass_eq D₀ D₁ (2 * k)
  rwa [chernWeilElemClass, chernWeilElemClass, eq_comm, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff] at h

/-- Explicit formula for the first Pontryagin `4`-form when the curvature is trace-free:
`p_1(D) = -(1 / (8π^2)) tr(Ω ∧ Ω)`. -/
theorem chernWeilPontryaginForm_one_of_trace_zero (D : SmoothTangentConnection I M)
    (htr : ∀ (x : M) (u v : TangentSpace I x),
      LinearMap.trace ℝ (TangentSpace I x) (D.conn.curvatureTensor x u v) = 0) :
    chernWeilPontryaginForm D 1 = -(1 / (8 * Real.pi ^ 2)) • chernWeilPowerForm D 2 := by
  have hp1 : chernWeilPowerForm D 1 = 0 := by
    ext x v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    exact (chernWeilPowerForm_one_apply D x (v 0) (v 1)).trans (htr x (v 0) (v 1))
  change (1 / (2 * Real.pi) ^ 2) • castSmoothForm rfl (chernWeilElemForm D 2) = _
  rw [castSmoothForm_rfl, chernWeilElemForm_two, hp1, map_zero,
    castSmoothForm_zero, zero_sub, smul_neg, smul_neg, smul_smul, ← neg_smul]
  congr 1; ring

variable (I M) in
/-- The canonical connection-independent `k`-th real Pontryagin class
`p_k(TM) ∈ H^{4k}_{dR}(M; ℝ)` of a smooth manifold `M`. -/
def realPontryaginClass (k : ℕ) : deRhamCohomology I M (4 * k) := by
  classical
  exact if h : Nonempty (SmoothTangentConnection I M) then
    chernWeilPontryaginClass h.some k
  else 0

/-- Any smooth tangent connection `D` represents the canonical real Pontryagin class
`realPontryaginClass I M k`. -/
theorem realPontryaginClass_eq_of_connection (D : SmoothTangentConnection I M) (k : ℕ) :
    realPontryaginClass I M k = chernWeilPontryaginClass D k := by
  classical
  have h : Nonempty (SmoothTangentConnection I M) := ⟨D⟩
  rw [realPontryaginClass]
  split_ifs
  exact chernWeilPontryaginClass_eq h.some D k

/-- The zeroth real Pontryagin class of a manifold admitting a smooth tangent connection is the
unit class `1 ∈ H^0_{dR}(M; ℝ)`. -/
theorem realPontryaginClass_zero_of_connection (D : SmoothTangentConnection I M) :
    realPontryaginClass I M 0 = deRhamCohomology.const I M 1 := by
  rw [realPontryaginClass_eq_of_connection D 0, deRhamCohomology.const_eq_mk,
    chernWeilPontryaginClass]
  congr 1
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_))
  rw [TauCeti.coe_closedFormsZeroEquiv_symm_apply, RoughForm.ofFunction_apply]
  change ((1 / (2 * Real.pi) ^ 0) • castSmoothForm rfl (chernWeilElemForm D 0)).1 x v = 1
  rw [castSmoothForm_rfl, chernWeilElemForm_zero]
  simp [constZeroForm_apply]

/-- If `M` admits a smooth tangent connection whose curvature has vanishing trace and vanishing
wedge-square `Ω ∧ Ω = 0`, then all positive-degree real Pontryagin classes vanish. -/
theorem realPontryaginClass_eq_zero_of_trace_and_sq_zero (D : SmoothTangentConnection I M)
    (htr : ∀ (x : M) (u v : TangentSpace I x),
      LinearMap.trace ℝ (TangentSpace I x) (D.conn.curvatureTensor x u v) = 0)
    (hsq : ∀ (x : M) (u : Fin 4 → TangentSpace I x),
      ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) •
        ((D.conn.curvatureTensor x (u (τ 0)) (u (τ 1))).comp
          (D.conn.curvatureTensor x (u (τ 2)) (u (τ 3)))) = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    realPontryaginClass I M k = 0 := by
  rw [realPontryaginClass_eq_of_connection D k, chernWeilPontryaginClass,
    deRhamCohomology.mk_eq_zero_iff]
  have helem : chernWeilElemForm D (2 * k) = 0 :=
    chernWeilElemForm_eq_zero_of_power_eq_zero D
      (fun _ hr ↦ chernWeilPowerForm_eq_zero_of_trace_and_sq_zero D htr hsq hr) (by omega)
  change chernWeilPontryaginForm D k ∈ exactForms I M (4 * k)
  rw [chernWeilPontryaginForm, helem, castSmoothForm_zero, smul_zero]
  exact Submodule.zero_mem _

/-- Every smooth Riemannian manifold carries a canonical smooth tangent connection given by its
Levi-Civita connection. -/
def smoothTangentConnectionOfRiemannian [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    SmoothTangentConnection I M where
  conn := CovariantDerivative.leviCivitaConnection I M
  smooth := CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff.mp
    (CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      isOpen_univ (by simp) (by simp))

omit [T2Space M] in
/-- The underlying covariant derivative of `smoothTangentConnectionOfRiemannian` is the
Levi-Civita connection. -/
@[simp]
theorem smoothTangentConnectionOfRiemannian_conn
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    (smoothTangentConnectionOfRiemannian (I := I) (M := M)).conn =
      CovariantDerivative.leviCivitaConnection I M := by
  rfl

/-- All positive-degree real Pontryagin classes of a finite-dimensional real normed space vanish. -/
theorem realPontryaginClass_normedSpace_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    realPontryaginClass 𝓘(ℝ, E) E k = 0 := by
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (0 : E)
  have hbase : e.baseSet = Set.univ := by simp [e, TangentBundle.trivializationAt_baseSet]
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) E := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ E)
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace 𝓘(ℝ, E) : E → Type _) 𝓘(ℝ, E) :=
    TangentBundle.contMDiffVectorBundle
  let D : SmoothTangentConnection 𝓘(ℝ, E) E :=
    { conn :=
        { toFun := TauCeti.Manifold.frameCovariantDerivative 𝓘(ℝ, E) b e
          isCovariantDerivativeOnUniv := by
            rw [← hbase]
            exact TauCeti.Manifold.isCovariantDerivativeOn_frameCovariantDerivative (I := 𝓘(ℝ, E))
              b (e := e) }
      smooth := CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff.mp (by
        change ContMDiffCovariantDerivativeOn E ∞
          (TauCeti.Manifold.frameCovariantDerivative 𝓘(ℝ, E) b e) Set.univ
        rw [← hbase]
        exact TauCeti.Manifold.contMDiffCovariantDerivativeOn_frameCovariantDerivative
          (I := 𝓘(ℝ, E)) (b := b) (e := e) (m := ∞) (k := ∞) (by simp) (by simp)) }
  have : D.conn.ContMDiffCovariantDerivative ∞ := D.smooth
  have hcurv0 (x : E) (u v : TangentSpace 𝓘(ℝ, E) x) : D.conn.curvatureTensor x u v = 0 := by
    have hΓ0 : TauCeti.Manifold.christoffelMap b
        (D.conn.isCovariantDerivativeOn (s :=
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet))
        = 0 := by
      funext y
      refine ContinuousLinearMap.ext fun w ↦ ContinuousLinearMap.ext fun a ↦ ?_
      have hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
        simp [TangentBundle.trivializationAt_baseSet]
      have hsym := TauCeti.Manifold.covariantDerivative_symm_apply_symm b
        (D.conn.isCovariantDerivativeOn (s :=
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet))
        hy w a
      have hconst : (fun z : E ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm z w) =
          (fun _ ↦ w : Π z : E, TangentSpace 𝓘(ℝ, E) z) := by
        funext z
        rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply (R := ℝ) (by
          simp [TangentBundle.trivializationAt_baseSet]), TangentBundle.symmL_model_space]; rfl
      rw [hconst] at hsym
      have hzero : D.conn (fun _ ↦ w : Π z : E, TangentSpace 𝓘(ℝ, E) z) y = 0 :=
        TauCeti.Manifold.frameCovariantDerivative_const_model_space b 0 y w
      rw [hzero, zero_apply] at hsym
      rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply (R := ℝ) hy,
        TangentBundle.symmL_model_space] at hsym
      exact hsym.symm
    refine LinearMap.ext fun w ↦ ?_
    have h := D.conn.curvatureTensor_symm_trivializationAt b x (mem_extChartAt_source x) u v w
    simp only [hΓ0, Pi.zero_apply, zero_apply] at h
    have hmv : mvfderiv 𝓘(ℝ, E) (0 : E → E →L[ℝ] E →L[ℝ] E) x = 0 :=
      mvfderiv_const (0 : E →L[ℝ] E →L[ℝ] E)
    rw [hmv] at h
    have hsym (z : E) : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm x z = z := by
      rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply (R := ℝ) (by
        simp [TangentBundle.trivializationAt_baseSet]), TangentBundle.symmL_model_space]; rfl
    change D.conn.curvatureTensor x ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm x u)
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm x v)
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm x w) = _ at h
    rw [hsym u, hsym v, hsym w, hsym] at h
    rw [h]
    change (0 : E) - 0 + 0 - 0 = 0
    simp
  refine realPontryaginClass_eq_zero_of_trace_and_sq_zero D
    (fun x u v ↦ by rw [hcurv0 x u v, map_zero]) (fun x u ↦ ?_) hk
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  rw [hcurv0, LinearMap.zero_comp, smul_zero]

end ElementaryAndPontryaginClasses

end ChernWeil
