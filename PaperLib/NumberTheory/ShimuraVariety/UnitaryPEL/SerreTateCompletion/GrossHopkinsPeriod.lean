/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# The Gross–Hopkins Rigid-Analytic Period Map, $D^\times$-Equivariance, and CM Differentials

Following Gross–Hopkins (1994), Lubin–Tate (1965), and Katz (1973), this module formalizes:

1. `GrossHopkinsPeriodDatum` (data-only carrier), standalone predicates, $D^\times$-equivariance
   of `periodMap`, and $1$-cocycle identities for `automorphyFactor`.
2. Projective differentials, Wronskian criterion, stabilizer equivariance, and differential
   isomorphism at regular CM points and along $D^\times$-orbits.
3. Explicit Hazewinkel–Gross–Hopkins period vector on `openUnitPolydisc K (h - 1)`, Teichmüller
   equivariance, origin Fréchet differentiability, and Wronskian determinant $p^{-(h-1)}$.
4. Closed $0$-binder evaluations over $\mathbb{Q}_2$ ($h=2$) and $\mathbb{Q}_3$ ($h=3$), plus
   drop-one sharpness counterexamples (automorphy, repeated CM eigenvalues, boundary $\|u\|=1$).

## References
* B. H. Gross and M. J. Hopkins, Contemp. Math. 158 (1994), 23–88, MR1263712.
* J. Lubin and J. Tate, Ann. of Math. 81 (1965), no. 2, 380–387, MR0172878.
* N. M. Katz, LNM 350, Springer (1973), 69–190, MR0447119.
-/

public section
noncomputable section
open scoped Topology BigOperators Matrix
namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion

/-! ### 1. Gross–Hopkins Period Datum, Polydisc Domain, and $D^\times$-Equivariance -/
section PeriodDatum
/-- The rigid-analytic open unit polydisc `{u : Fin m → K | ∀ i, ‖u i‖ < 1}`. -/
@[expose] def openUnitPolydisc (K : Type*) [NormedField K] (m : ℕ) : Set (Fin m → K) :=
  {u | ∀ i : Fin m, ‖u i‖ < 1}

/-- The origin `0` lies in `openUnitPolydisc K m`. -/
theorem zero_mem_openUnitPolydisc (K : Type*) [NormedField K] (m : ℕ) :
    (0 : Fin m → K) ∈ openUnitPolydisc K m := fun _ ↦ by simp

/-- Pure data-only carrier for a height-`h` Gross–Hopkins equivariant period bundle over a
nontrivially normed field `K` with division-algebra ring `D`. All structural axioms are standalone
`Prop` predicates. -/
structure GrossHopkinsPeriodBundle (K : Type*) [NontriviallyNormedField K]
    (D : Type*) [Ring D] (h : ℕ) where
  /-- Action of `Dˣ` on the Lubin–Tate coordinate space `Fin (h - 1) → K`. -/
  actSpace : Dˣ → (Fin (h - 1) → K) → (Fin (h - 1) → K)
  /-- Rational Dieudonné matrix representation `Dˣ → M_h(K)`. -/
  dieudonneRep : Dˣ → Matrix (Fin h) (Fin h) K
  /-- Local period lift `Φ̃ : (Fin (h - 1) → K) → (Fin h → K)`. -/
  periodLift : (Fin (h - 1) → K) → (Fin h → K)
  /-- Cotangent-line automorphy factor `j : Dˣ → (Fin (h - 1) → K) → K`. -/
  automorphyFactor : Dˣ → (Fin (h - 1) → K) → K

/-- Standard alias for `GrossHopkinsPeriodBundle`. -/
abbrev GrossHopkinsPeriodDatum := @GrossHopkinsPeriodBundle
variable {K : Type*} [NontriviallyNormedField K] {D : Type*} [Ring D] {h : ℕ}
/-- `d.actSpace` defines a left group action of `Dˣ` preserving the domain `U`. -/
@[expose] def IsGroupActionOn (d : GrossHopkinsPeriodDatum K D h)
    (U : Set (Fin (h - 1) → K)) : Prop :=
  (∀ g : Dˣ, ∀ u ∈ U, d.actSpace g u ∈ U) ∧ (∀ u ∈ U, d.actSpace 1 u = u) ∧
  (∀ g₁ g₂ : Dˣ, ∀ u ∈ U, d.actSpace (g₁ * g₂) u = d.actSpace g₁ (d.actSpace g₂ u))

/-- `d.dieudonneRep` is a multiplicative representation `Dˣ → GL_h(K)`. -/
@[expose] def IsDieudonneRep (d : GrossHopkinsPeriodDatum K D h) : Prop :=
  d.dieudonneRep 1 = 1 ∧
  ∀ g₁ g₂ : Dˣ, d.dieudonneRep (g₁ * g₂) = d.dieudonneRep g₁ * d.dieudonneRep g₂

/-- `d.periodLift` is nonvanishing throughout `U`. -/
@[expose] def IsNonvanishingOn (d : GrossHopkinsPeriodDatum K D h)
    (U : Set (Fin (h - 1) → K)) : Prop := ∀ u ∈ U, d.periodLift u ≠ 0

/-- Lifted $D^\times$-equivariance via a nonvanishing cotangent automorphy factor on `U`. -/
@[expose] def HasAutomorphyTransformation (d : GrossHopkinsPeriodDatum K D h)
    (U : Set (Fin (h - 1) → K)) : Prop :=
  ∀ g : Dˣ, ∀ u ∈ U, d.automorphyFactor g u ≠ 0 ∧
    d.periodLift (d.actSpace g u) =
      d.automorphyFactor g u • (d.dieudonneRep g).mulVec (d.periodLift u)

private lemma dieudonneRep_mul_inv {d : GrossHopkinsPeriodDatum K D h}
    (hrep : IsDieudonneRep d) (g : Dˣ) : d.dieudonneRep g * d.dieudonneRep g⁻¹ = 1 := by
  rw [← hrep.2 g g⁻¹, mul_inv_cancel, hrep.1]

private lemma dieudonneRep_inv_mul {d : GrossHopkinsPeriodDatum K D h}
    (hrep : IsDieudonneRep d) (g : Dˣ) : d.dieudonneRep g⁻¹ * d.dieudonneRep g = 1 := by
  rw [← hrep.2 g⁻¹ g, inv_mul_cancel, hrep.1]

/-- Every matrix `d.dieudonneRep g` in a Dieudonné representation has nonzero determinant. -/
theorem dieudonneRep_det_ne_zero {d : GrossHopkinsPeriodDatum K D h}
    (hrep : IsDieudonneRep d) (g : Dˣ) : (d.dieudonneRep g).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (dieudonneRep_mul_inv hrep g)

/-- The `K`-linear automorphism of `Fin h → K` induced by `d.dieudonneRep g`. -/
@[expose] def dieudonneLinearEquiv (d : GrossHopkinsPeriodDatum K D h)
    (hrep : IsDieudonneRep d) (g : Dˣ) : (Fin h → K) ≃ₗ[K] (Fin h → K) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin (d.dieudonneRep g))
    (Matrix.mulVecLin (d.dieudonneRep g⁻¹))
    (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, dieudonneRep_mul_inv hrep g])
    (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, dieudonneRep_inv_mul hrep g])

@[simp] private lemma dieudonneLinearEquiv_apply (d : GrossHopkinsPeriodDatum K D h)
    (hrep : IsDieudonneRep d) (g : Dˣ) (v : Fin h → K) :
    dieudonneLinearEquiv d hrep g v = (d.dieudonneRep g).mulVec v := rfl

/-- The projective linear action of `g : Dˣ` on `ℙ K (Fin h → K)` induced by `d.dieudonneRep`. -/
@[expose] def projectiveDieudonneAction (d : GrossHopkinsPeriodDatum K D h)
    (hrep : IsDieudonneRep d) (g : Dˣ) :
    Projectivization K (Fin h → K) → Projectivization K (Fin h → K) :=
  Projectivization.map (dieudonneLinearEquiv d hrep g).toLinearMap
    (dieudonneLinearEquiv d hrep g).injective

/-- The identity `1 : Dˣ` acts trivially on `ℙ K (Fin h → K)`. -/
theorem projectiveDieudonneAction_one (d : GrossHopkinsPeriodDatum K D h)
    (hrep : IsDieudonneRep d) (x : Projectivization K (Fin h → K)) :
    projectiveDieudonneAction d hrep 1 x = x := by
  induction x using Projectivization.ind with
  | h v hv => simp [projectiveDieudonneAction, Projectivization.map_mk, hrep.1]

/-- Multiplicativity of `projectiveDieudonneAction` on `ℙ K (Fin h → K)`. -/
theorem projectiveDieudonneAction_mul (d : GrossHopkinsPeriodDatum K D h)
    (hrep : IsDieudonneRep d) (g₁ g₂ : Dˣ) (x : Projectivization K (Fin h → K)) :
    projectiveDieudonneAction d hrep (g₁ * g₂) x =
      projectiveDieudonneAction d hrep g₁ (projectiveDieudonneAction d hrep g₂ x) := by
  induction x using Projectivization.ind with
  | h v hv =>
    simp [projectiveDieudonneAction, Projectivization.map_mk, hrep.2, Matrix.mulVec_mulVec]

/-- The Gross–Hopkins period map sending `u : Fin (h - 1) → K` to `[d.periodLift u]`. -/
@[expose] def periodMap (d : GrossHopkinsPeriodDatum K D h) (u : Fin (h - 1) → K)
    (hu : d.periodLift u ≠ 0) : Projectivization K (Fin h → K) :=
  Projectivization.mk K (d.periodLift u) hu

/-- **Gross–Hopkins $D^\times$-equivariance**: `periodMap` into $\mathbb{P}^{h-1}(K)$ is strictly
$D^\times$-equivariant on any $D^\times$-invariant domain `U`. -/
theorem grossHopkins_periodMap_divisionAlgebra_equivariant
    (d : GrossHopkinsPeriodDatum K D h) {U : Set (Fin (h - 1) → K)}
    (hact : IsGroupActionOn d U) (hrep : IsDieudonneRep d)
    (hnz : IsNonvanishingOn d U) (haut : HasAutomorphyTransformation d U)
    (g : Dˣ) {u : Fin (h - 1) → K} (hu : u ∈ U) :
    periodMap d (d.actSpace g u) (hnz _ (hact.1 g u hu)) =
      projectiveDieudonneAction d hrep g (periodMap d u (hnz u hu)) := by
  obtain ⟨hj_ne, htr⟩ := haut g u hu
  rw [periodMap, periodMap, projectiveDieudonneAction, Projectivization.map_mk,
    Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 (d.automorphyFactor g u) hj_ne, by simp [Units.smul_def, htr]⟩

/-- Normalization `j(1, u) = 1`, deduced from nonvanishing of `d.periodLift`. -/
theorem automorphyFactor_one {d : GrossHopkinsPeriodDatum K D h} {U : Set (Fin (h - 1) → K)}
    (hact : IsGroupActionOn d U) (hrep : IsDieudonneRep d) (hnz : IsNonvanishingOn d U)
    (haut : HasAutomorphyTransformation d U) {u : Fin (h - 1) → K} (hu : u ∈ U) :
    d.automorphyFactor 1 u = 1 := by
  have htr := (haut 1 u hu).2; rw [hact.2.1 u hu, hrep.1, Matrix.one_mulVec] at htr
  exact (smul_eq_zero.mp (show (d.automorphyFactor 1 u - 1) • d.periodLift u = 0 by
    rw [sub_smul, one_smul, ← htr, sub_self])).elim sub_eq_zero.mp (fun h0 ↦ absurd h0 (hnz u hu))

/-- Automatic $1$-cocycle law `j(g₁ * g₂, u) = j(g₁, g₂ · u) * j(g₂, u)`. -/
theorem automorphyFactor_mul {d : GrossHopkinsPeriodDatum K D h} {U : Set (Fin (h - 1) → K)}
    (hact : IsGroupActionOn d U) (hrep : IsDieudonneRep d) (hnz : IsNonvanishingOn d U)
    (haut : HasAutomorphyTransformation d U) (g₁ g₂ : Dˣ) {u : Fin (h - 1) → K} (hu : u ∈ U) :
    d.automorphyFactor (g₁ * g₂) u =
      d.automorphyFactor g₁ (d.actSpace g₂ u) * d.automorphyFactor g₂ u := by
  have h12 := (haut (g₁ * g₂) u hu).2
  rw [hact.2.2 g₁ g₂ u hu, (haut g₁ _ (hact.1 g₂ u hu)).2, (haut g₂ u hu).2, Matrix.mulVec_smul,
    smul_smul, Matrix.mulVec_mulVec, ← hrep.2 g₁ g₂] at h12
  have hvec_ne : (d.dieudonneRep (g₁ * g₂)).mulVec (d.periodLift u) ≠ 0 := fun h0 ↦
    hnz u hu ((dieudonneLinearEquiv d hrep (g₁ * g₂)).injective (by simpa using h0))
  exact (smul_eq_zero.mp (show (d.automorphyFactor (g₁ * g₂) u -
      d.automorphyFactor g₁ (d.actSpace g₂ u) * d.automorphyFactor g₂ u) •
      (d.dieudonneRep (g₁ * g₂)).mulVec (d.periodLift u) = 0 by
    rw [sub_smul, ← h12, sub_self])).elim sub_eq_zero.mp (fun h0 ↦ absurd h0 hvec_ne)

/-- Inverse cocycle law `j(g⁻¹, g · u) = j(g, u)⁻¹`. -/
theorem automorphyFactor_inv {d : GrossHopkinsPeriodDatum K D h} {U : Set (Fin (h - 1) → K)}
    (hact : IsGroupActionOn d U) (hrep : IsDieudonneRep d) (hnz : IsNonvanishingOn d U)
    (haut : HasAutomorphyTransformation d U) (g : Dˣ) {u : Fin (h - 1) → K} (hu : u ∈ U) :
    d.automorphyFactor g⁻¹ (d.actSpace g u) = (d.automorphyFactor g u)⁻¹ := by
  have hmul := automorphyFactor_mul hact hrep hnz haut g⁻¹ g hu
  rw [inv_mul_cancel, automorphyFactor_one hact hrep hnz haut hu] at hmul
  exact eq_inv_of_mul_eq_one_left hmul.symm
end PeriodDatum

/-! ### 2. Projective Differential, Wronskian Criterion, and CM Differential Isomorphism -/
section ProjectiveDifferential
variable {K : Type*} [NontriviallyNormedField K] {D : Type*} [Ring D] {h : ℕ}
private def mulVecCLM (M : Matrix (Fin h) (Fin h) K) : (Fin h → K) →L[K] (Fin h → K) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : Fin h, M i j • ContinuousLinearMap.proj (R := K) j

private lemma mulVecCLM_apply (M : Matrix (Fin h) (Fin h) K) (v : Fin h → K) :
    mulVecCLM M v = M.mulVec v := by ext i; simp [mulVecCLM, Matrix.mulVec, dotProduct]

/-- The canonical tangent space `Hom_K(K · v, K^h / (K · v))` to $\mathbb{P}^{h-1}(K)$ at `[v]`. -/
abbrev ProjTangentSpace (K : Type*) [Field K] (h : ℕ) (v : Fin h → K) : Type _ :=
  (K ∙ v) →ₗ[K] ((Fin h → K) ⧸ (K ∙ v))

private def spanSingletonEquiv {v : Fin h → K} (hv : v ≠ 0) : K ≃ₗ[K] (K ∙ v) :=
  LinearEquiv.ofBijective ((LinearMap.toSpanSingleton K (Fin h → K) v).codRestrict (K ∙ v)
      fun c ↦ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
    ⟨fun a b hab ↦ (smul_eq_zero.mp (show (a - b) • v = 0 by
        rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val hab)).elim sub_eq_zero.mp
        (fun h0 ↦ absurd h0 hv),
     fun ⟨_, hx⟩ ↦ let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx; ⟨c, Subtype.ext hc⟩⟩

/-- Evaluation at `v ≠ 0` identifies `ProjTangentSpace K h v` with `(Fin h → K) ⧸ (K ∙ v)`. -/
def projTangentQuotEquiv {v : Fin h → K} (hv : v ≠ 0) :
    ProjTangentSpace K h v ≃ₗ[K] ((Fin h → K) ⧸ (K ∙ v)) :=
  (LinearEquiv.arrowCongr (spanSingletonEquiv hv).symm (LinearEquiv.refl K _)).trans
    (LinearMap.ringLmapEquivSelf K K ((Fin h → K) ⧸ (K ∙ v)))

/-- Evaluation formula for `projTangentQuotEquiv`. -/
@[simp] theorem projTangentQuotEquiv_apply {v : Fin h → K} (hv : v ≠ 0)
    (ψ : ProjTangentSpace K h v) :
    projTangentQuotEquiv hv ψ = ψ ⟨v, Submodule.mem_span_singleton_self v⟩ :=
  congrArg ψ (Subtype.ext (one_smul K v))

/-- For `v ≠ 0`, `ProjTangentSpace K h v` has `K`-dimension `h - 1`. -/
theorem finrank_projTangentSpace {v : Fin h → K} (hv : v ≠ 0) :
    Module.finrank K (ProjTangentSpace K h v) = h - 1 := by
  rw [(projTangentQuotEquiv hv).finrank_eq]
  have := Submodule.finrank_quotient_add_finrank (K ∙ v)
  have := finrank_span_singleton (K := K) hv
  have : Module.finrank K (Fin h → K) = h := by rw [Module.finrank_pi, Fintype.card_fin]
  omega

/-- The projective differential `dΦ_u : (Fin (h - 1) → K) →ₗ[K] ProjTangentSpace K h v`. -/
@[expose] def projectiveDifferential {v : Fin h → K} (hv : v ≠ 0)
    (L : (Fin (h - 1) → K) →L[K] (Fin h → K)) :
    (Fin (h - 1) → K) →ₗ[K] ProjTangentSpace K h v :=
  (projTangentQuotEquiv hv).symm.toLinearMap.comp ((Submodule.mkQ (K ∙ v)).comp L.toLinearMap)

/-- Evaluating `projectiveDifferential hv L δ` at `v` yields `Submodule.Quotient.mk (L δ)`. -/
@[simp] theorem projectiveDifferential_apply_self {v : Fin h → K} (hv : v ≠ 0)
    (L : (Fin (h - 1) → K) →L[K] (Fin h → K)) (δ : Fin (h - 1) → K) :
    projectiveDifferential hv L δ ⟨v, Submodule.mem_span_singleton_self v⟩ =
      Submodule.Quotient.mk (L δ) := by
  rw [← projTangentQuotEquiv_apply hv]; exact (projTangentQuotEquiv hv).apply_symm_apply _

private lemma projDiff_eq_zero_iff {v : Fin h → K} (hv : v ≠ 0)
    (L : (Fin (h - 1) → K) →L[K] (Fin h → K)) (δ : Fin (h - 1) → K) :
    projectiveDifferential hv L δ = 0 ↔ ∃ c : K, c • v = L δ := by
  rw [← (projTangentQuotEquiv hv).map_eq_zero_iff, projTangentQuotEquiv_apply,
    projectiveDifferential_apply_self, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]

/-- **Scale-invariance of the projective differential** under nonvanishing differentiable rescaling.
-/
theorem projectiveDifferential_smul_invariant
    {f : (Fin (h - 1) → K) → (Fin h → K)} {φ : (Fin (h - 1) → K) → K}
    {u : Fin (h - 1) → K} {L : (Fin (h - 1) → K) →L[K] (Fin h → K)}
    {φ' : (Fin (h - 1) → K) →L[K] K} (hf : HasFDerivAt f L u) (hφ : HasFDerivAt φ φ' u)
    (hf_ne : f u ≠ 0) (hφ_ne : φ u ≠ 0) (δ : Fin (h - 1) → K) (c : K) :
    projectiveDifferential (smul_ne_zero hφ_ne hf_ne) (φ u • L + φ'.smulRight (f u)) δ
      ⟨(c * φ u) • f u, by
        rw [mul_smul]; exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩ =
      Submodule.Quotient.mk ((c * φ u) • L δ) ∧
    HasFDerivAt (fun x ↦ φ x • f x) (φ u • L + φ'.smulRight (f u)) u := by
  refine ⟨?_, hφ.smul hf⟩
  rw [show (⟨(c * φ u) • f u, _⟩ : K ∙ (φ u • f u)) =
      c • ⟨φ u • f u, Submodule.mem_span_singleton_self _⟩ by ext i; simp [mul_assoc],
    map_smul, projectiveDifferential_apply_self]
  change c • Submodule.Quotient.mk (φ u • L δ + φ' δ • f u) = _
  rw [Submodule.Quotient.mk_add, show Submodule.Quotient.mk (p := K ∙ (φ u • f u))
    (φ' δ • f u) = 0 from by
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      exact ⟨φ' δ * (φ u)⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hφ_ne, mul_one]⟩,
    add_zero, ← Submodule.Quotient.mk_smul, smul_smul]

/-- The `h × h` Wronskian matrix at `(v, L)`: column `0` is `v`, columns `1..h-1` are `L(e_k)`. -/
@[expose] def wronskianMatrix (v : Fin h → K) (L : (Fin (h - 1) → K) →L[K] (Fin h → K)) :
    Matrix (Fin h) (Fin h) K :=
  fun i j ↦ if hj : j.val = 0 then v i else L (Pi.single ⟨j.val - 1, by omega⟩ 1) i

private lemma sum_wronskianMatrix_cols {v : Fin h → K} (hh : 1 ≤ h)
    (L : (Fin (h - 1) → K) →L[K] (Fin h → K)) (g : Fin h → K) :
    (∑ j : Fin h, g j • fun i ↦ wronskianMatrix v L i j) =
      g ⟨0, hh⟩ • v + L (fun k : Fin (h - 1) ↦ g ⟨k.val + 1, by omega⟩) := by
  let e : Fin (h - 1 + 1) ≃ Fin h := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ,
    show (fun i ↦ wronskianMatrix v L i (e 0)) = v by funext i; simp [wronskianMatrix, e]]
  congr 1
  have hdecomp : (fun k : Fin (h - 1) ↦ g ⟨k.val + 1, by omega⟩) =
      ∑ k : Fin (h - 1), g ⟨k.val + 1, by omega⟩ • Pi.single k (1 : K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun i ↦ wronskianMatrix v L i (e k.succ)) = L (Pi.single k 1) by
    funext i; have : (e k.succ).val = k.val + 1 := rfl; simp [wronskianMatrix, this], map_smul]; rfl

/-- **Wronskian / Étale Criterion**: for `1 ≤ h` and `v ≠ 0`, `projectiveDifferential hv L` is
bijective if and only if `(wronskianMatrix v L).det ≠ 0`. -/
theorem projectiveDifferential_bijective_iff_wronskian_det_ne_zero
    {v : Fin h → K} (hh : 1 ≤ h) (hv : v ≠ 0)
    (L : (Fin (h - 1) → K) →L[K] (Fin h → K)) :
    Function.Bijective (projectiveDifferential hv L) ↔ (wronskianMatrix v L).det ≠ 0 := by
  have hfin : Module.finrank K (Fin (h - 1) → K) = Module.finrank K (ProjTangentSpace K h v) := by
    rw [Module.finrank_pi, Fintype.card_fin, finrank_projTangentSpace hv]
  rw [show Function.Bijective (projectiveDifferential hv L) ↔
      Function.Injective (projectiveDifferential hv L) from
    ⟨(·.1), fun hi ↦ ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hi⟩⟩]
  have hinj_lin : Function.Injective (projectiveDifferential hv L) ↔
      LinearIndependent K (fun j : Fin h ↦ fun i ↦ wronskianMatrix v L i j) := by
    constructor
    · intro hinj; rw [Fintype.linearIndependent_iff]; intro g hg
      rw [sum_wronskianMatrix_cols hh L g] at hg
      let δ : Fin (h - 1) → K := fun k ↦ g ⟨k.val + 1, by omega⟩
      have hLδ : L δ = -(g ⟨0, hh⟩ • v) := eq_neg_of_add_eq_zero_right hg
      have hδ0 : δ = 0 := hinj (by
        rw [map_zero, projDiff_eq_zero_iff]; exact ⟨-g ⟨0, hh⟩, by simp [hLδ]⟩)
      have hg0 : g ⟨0, hh⟩ = 0 := by
        rw [hδ0, map_zero] at hLδ
        exact (smul_eq_zero.mp (by simpa using congrArg Neg.neg hLδ.symm)).elim id
          (fun h0 ↦ absurd h0 hv)
      intro j; by_cases hj : j.val = 0
      · exact (Fin.ext hj : j = ⟨0, hh⟩) ▸ hg0
      · exact (Fin.ext (by dsimp; omega) :
          j = ⟨(⟨j.val - 1, by omega⟩ : Fin (h - 1)).val + 1, by omega⟩) ▸
          congrFun hδ0 ⟨j.val - 1, by omega⟩
    · intro hli; rw [injective_iff_map_eq_zero]; intro δ hδ
      obtain ⟨c, hc⟩ := (projDiff_eq_zero_iff hv L δ).mp hδ
      let g : Fin h → K := fun j ↦ if hj : j.val = 0 then -c else δ ⟨j.val - 1, by omega⟩
      have hsum : ∑ j : Fin h, g j • (fun i ↦ wronskianMatrix v L i j) = 0 := by
        rw [sum_wronskianMatrix_cols hh L g, show g ⟨0, hh⟩ = -c by simp [g],
          show (fun k : Fin (h - 1) ↦ g ⟨k.val + 1, by omega⟩) = δ by ext k; simp [g],
          ← hc, neg_smul, neg_add_cancel]
      ext k; simpa [g] using Fintype.linearIndependent_iff.mp hli g hsum ⟨k.val + 1, by omega⟩
  rw [hinj_lin]; refine ⟨fun hli hdet ↦ ?_, Matrix.linearIndependent_cols_of_det_ne_zero⟩
  have hinj : Function.Injective (Matrix.mulVecLin (wronskianMatrix v L)) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    exact funext (Fintype.linearIndependent_iff.mp hli x <| funext fun i ↦ by
      simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using congrFun hx i)
  let e := LinearEquiv.ofBijective (Matrix.mulVecLin (wronskianMatrix v L))
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hinv : LinearMap.toMatrix' e.symm.toLinearMap * wronskianMatrix v L = 1 :=
    Matrix.toLin'.injective (LinearMap.ext fun w ↦ by
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, Matrix.toLin'_one,
        LinearMap.id_apply]; exact e.symm_apply_apply w)
  exact Matrix.det_ne_zero_of_left_inverse hinv hdet

/-- At a fixed point `d.actSpace g u₀ = u₀`, `d.periodLift u₀` is an eigenvector of
`d.dieudonneRep g` with eigenvalue `(d.automorphyFactor g u₀)⁻¹`. -/
theorem periodLift_eigenvector_at_fixed {d : GrossHopkinsPeriodDatum K D h}
    {U : Set (Fin (h - 1) → K)} (haut : HasAutomorphyTransformation d U)
    {g : Dˣ} {u₀ : Fin (h - 1) → K} (hu₀ : u₀ ∈ U) (hfix : d.actSpace g u₀ = u₀) :
    (d.dieudonneRep g).mulVec (d.periodLift u₀) =
      (d.automorphyFactor g u₀)⁻¹ • d.periodLift u₀ := by
  obtain ⟨hj_ne, htr⟩ := haut g u₀ hu₀; rw [hfix] at htr
  have h1 := congrArg ((d.automorphyFactor g u₀)⁻¹ • ·) htr
  simpa [smul_smul, inv_mul_cancel₀ hj_ne] using h1.symm

/-- Given `M *ᵥ v = lam • v`, the induced endomorphism `lam⁻¹ • M̄` on `ProjTangentSpace K h v`. -/
@[expose] def inducedProjTangentEnd {v : Fin h → K} (hv : v ≠ 0)
    (M : Matrix (Fin h) (Fin h) K) (lam : K) (heig : M.mulVec v = lam • v) :
    Module.End K (ProjTangentSpace K h v) :=
  let quotMap : ((Fin h → K) ⧸ (K ∙ v)) →ₗ[K] ((Fin h → K) ⧸ (K ∙ v)) :=
    Submodule.mapQ (K ∙ v) (K ∙ v) (Matrix.mulVecLin M) (by
      intro x hx; rw [Submodule.mem_comap, Submodule.mem_span_singleton]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact ⟨c * lam, by simp [heig, smul_smul]⟩)
  (projTangentQuotEquiv hv).symm.toLinearMap.comp
    ((lam⁻¹ • quotMap).comp (projTangentQuotEquiv hv).toLinearMap)

private lemma fderiv_automorphy_apply {d : GrossHopkinsPeriodDatum K D h}
    {U : Set (Fin (h - 1) → K)} (hU_open : IsOpen U) (haut : HasAutomorphyTransformation d U)
    {g : Dˣ} {u₀ : Fin (h - 1) → K} (hu₀ : u₀ ∈ U)
    {L₀ L₁ : (Fin (h - 1) → K) →L[K] (Fin h → K)}
    {A : (Fin (h - 1) → K) →L[K] (Fin (h - 1) → K)} {j' : (Fin (h - 1) → K) →L[K] K}
    (hL₀ : HasFDerivAt d.periodLift L₀ u₀) (hL₁ : HasFDerivAt d.periodLift L₁ (d.actSpace g u₀))
    (hA : HasFDerivAt (d.actSpace g) A u₀) (hj : HasFDerivAt (d.automorphyFactor g) j' u₀)
    (δ : Fin (h - 1) → K) :
    L₁ (A δ) = d.automorphyFactor g u₀ • (d.dieudonneRep g).mulVec (L₀ δ) +
      j' δ • (d.dieudonneRep g).mulVec (d.periodLift u₀) := by
  have heq_ev : (fun u ↦ d.automorphyFactor g u • (d.dieudonneRep g).mulVec (d.periodLift u))
      =ᶠ[𝓝 u₀] (fun u ↦ d.periodLift (d.actSpace g u)) := by
    filter_upwards [hU_open.mem_nhds hu₀] with u hu; exact (haut g u hu).2.symm
  let Mlin := mulVecCLM (d.dieudonneRep g)
  have hM : HasFDerivAt (fun u ↦ (d.dieudonneRep g).mulVec (d.periodLift u)) (Mlin.comp L₀) u₀ := by
    rw [show (fun u ↦ (d.dieudonneRep g).mulVec (d.periodLift u)) = Mlin ∘ d.periodLift from
      funext fun u ↦ (mulVecCLM_apply _ _).symm]; exact Mlin.hasFDerivAt.comp u₀ hL₀
  have hδ := congrArg (fun f : (Fin (h - 1) → K) →L[K] (Fin h → K) ↦ f δ)
    (((hL₁.comp u₀ hA).congr_of_eventuallyEq heq_ev).unique (hj.smul hM))
  simpa only [ContinuousLinearMap.comp_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, Mlin, mulVecCLM_apply] using hδ

/-- **Differentiated stabilizer equivariance at a fixed point**: `projectiveDifferential` strictly
intertwines `A = d(actSpace g)_{u₀}` with `inducedProjTangentEnd`. -/
theorem projectiveDifferential_equivariant_at_fixed
    {d : GrossHopkinsPeriodDatum K D h} {U : Set (Fin (h - 1) → K)}
    (hU_open : IsOpen U) (haut : HasAutomorphyTransformation d U)
    {g : Dˣ} {u₀ : Fin (h - 1) → K} (hu₀ : u₀ ∈ U) (hfix : d.actSpace g u₀ = u₀)
    (hv : d.periodLift u₀ ≠ 0)
    {L : (Fin (h - 1) → K) →L[K] (Fin h → K)}
    {A : (Fin (h - 1) → K) →L[K] (Fin (h - 1) → K)} {j' : (Fin (h - 1) → K) →L[K] K}
    (hL : HasFDerivAt d.periodLift L u₀) (hA : HasFDerivAt (d.actSpace g) A u₀)
    (hj : HasFDerivAt (d.automorphyFactor g) j' u₀) (δ : Fin (h - 1) → K) :
    projectiveDifferential hv L (A δ) =
      inducedProjTangentEnd hv (d.dieudonneRep g) (d.automorphyFactor g u₀)⁻¹
        (periodLift_eigenvector_at_fixed haut hu₀ hfix) (projectiveDifferential hv L δ) := by
  apply (projTangentQuotEquiv hv).injective
  rw [projTangentQuotEquiv_apply, projectiveDifferential_apply_self,
    show projTangentQuotEquiv hv (inducedProjTangentEnd hv (d.dieudonneRep g)
      (d.automorphyFactor g u₀)⁻¹ (periodLift_eigenvector_at_fixed haut hu₀ hfix)
      (projectiveDifferential hv L δ)) = d.automorphyFactor g u₀ •
      Submodule.Quotient.mk (p := K ∙ d.periodLift u₀) ((d.dieudonneRep g).mulVec (L δ)) from by
      change projTangentQuotEquiv hv (inducedProjTangentEnd hv _ _ _
        ((projTangentQuotEquiv hv).symm (Submodule.Quotient.mk (L δ)))) = _
      simp [inducedProjTangentEnd],
    fderiv_automorphy_apply hU_open haut hu₀ hL (by rwa [hfix]) hA hj δ,
    Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
    show Submodule.Quotient.mk (p := K ∙ d.periodLift u₀)
      (j' δ • (d.dieudonneRep g).mulVec (d.periodLift u₀)) = 0 from by
      rw [Submodule.Quotient.mk_eq_zero, periodLift_eigenvector_at_fixed haut hu₀ hfix,
        smul_smul, Submodule.mem_span_singleton]
      exact ⟨j' δ * (d.automorphyFactor g u₀)⁻¹, rfl⟩, add_zero]

/-- Regular CM stabilizer predicate at `u₀ ∈ U`. -/
@[expose] def IsRegularCMStabilizer (d : GrossHopkinsPeriodDatum K D h)
    (U : Set (Fin (h - 1) → K)) (g : Dˣ) (u₀ : Fin (h - 1) → K) (hv : d.periodLift u₀ ≠ 0)
    (L : (Fin (h - 1) → K) →L[K] (Fin h → K))
    (A : (Fin (h - 1) → K) →L[K] (Fin (h - 1) → K)) : Prop :=
  u₀ ∈ U ∧ d.actSpace g u₀ = u₀ ∧ HasFDerivAt d.periodLift L u₀ ∧
  HasFDerivAt (d.actSpace g) A u₀ ∧
  (∃ j' : (Fin (h - 1) → K) →L[K] K, HasFDerivAt (d.automorphyFactor g) j' u₀) ∧
  ∃ (μ : Fin (h - 1) → K) (w : Fin (h - 1) → (Fin (h - 1) → K)),
    Function.Injective μ ∧ (∀ i, A (w i) = μ i • w i) ∧
    (∀ i, projectiveDifferential hv L (w i) ≠ 0)

/-- **Gross–Hopkins Differential Isomorphism at CM Points**: at any regular CM point `u₀`,
`projectiveDifferential hv L` is a bijective `K`-linear isomorphism. -/
theorem grossHopkins_differential_isom_at_cm
    {d : GrossHopkinsPeriodDatum K D h} {U : Set (Fin (h - 1) → K)}
    (hU_open : IsOpen U) (haut : HasAutomorphyTransformation d U)
    {g : Dˣ} {u₀ : Fin (h - 1) → K} (hv : d.periodLift u₀ ≠ 0)
    {L : (Fin (h - 1) → K) →L[K] (Fin h → K)}
    {A : (Fin (h - 1) → K) →L[K] (Fin (h - 1) → K)}
    (hcm : IsRegularCMStabilizer d U g u₀ hv L A) :
    Function.Bijective (projectiveDifferential hv L) := by
  obtain ⟨hu₀, hfix, hL, hA, ⟨j', hj⟩, μ, w, hμ_inj, hAw, hdw_ne⟩ := hcm
  let T := inducedProjTangentEnd hv (d.dieudonneRep g) (d.automorphyFactor g u₀)⁻¹
    (periodLift_eigenvector_at_fixed haut hu₀ hfix)
  have hli := T.eigenvectors_linearIndependent' μ hμ_inj _ fun i ↦ ⟨by
    rw [Module.End.mem_eigenspace_iff,
      ← projectiveDifferential_equivariant_at_fixed hU_open haut hu₀ hfix hv hL hA hj (w i),
      hAw i, map_smul], hdw_ne i⟩
  have hfin : Module.finrank K (Fin (h - 1) → K) =
      Module.finrank K (ProjTangentSpace K h (d.periodLift u₀)) := by
    rw [Module.finrank_pi, Fintype.card_fin, finrank_projTangentSpace hv]
  have hsurj : Function.Surjective (projectiveDifferential hv L) := by
    have htop : Submodule.span K (Set.range (fun i ↦ projectiveDifferential hv L (w i))) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_projTangentSpace hv])
    rw [← LinearMap.range_eq_top, eq_top_iff, ← htop, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact ⟨w i, rfl⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- **Orbit transport of the differential isomorphism** along `Dˣ`-orbits. -/
theorem grossHopkins_differential_isom_along_orbit
    {d : GrossHopkinsPeriodDatum K D h} {U : Set (Fin (h - 1) → K)}
    (hU_open : IsOpen U) (hrep : IsDieudonneRep d) (haut : HasAutomorphyTransformation d U)
    {g : Dˣ} {u₀ : Fin (h - 1) → K} (hu₀ : u₀ ∈ U)
    (hv₀ : d.periodLift u₀ ≠ 0) (hv₁ : d.periodLift (d.actSpace g u₀) ≠ 0)
    {L₀ L₁ : (Fin (h - 1) → K) →L[K] (Fin h → K)}
    {A : (Fin (h - 1) → K) →L[K] (Fin (h - 1) → K)} {j' : (Fin (h - 1) → K) →L[K] K}
    (hL₀ : HasFDerivAt d.periodLift L₀ u₀) (hL₁ : HasFDerivAt d.periodLift L₁ (d.actSpace g u₀))
    (hA : HasFDerivAt (d.actSpace g) A u₀) (hj : HasFDerivAt (d.automorphyFactor g) j' u₀)
    (hA_bij : Function.Bijective A) (hbij₀ : Function.Bijective (projectiveDifferential hv₀ L₀)) :
    Function.Bijective (projectiveDifferential hv₁ L₁) := by
  have hfin₁ : Module.finrank K (Fin (h - 1) → K) =
      Module.finrank K (ProjTangentSpace K h (d.periodLift (d.actSpace g u₀))) := by
    rw [Module.finrank_pi, Fintype.card_fin, finrank_projTangentSpace hv₁]
  have hinj₁ : Function.Injective (projectiveDifferential hv₁ L₁) := by
    rw [injective_iff_map_eq_zero]; intro δ₁ hδ₁; obtain ⟨δ₀, rfl⟩ := hA_bij.2 δ₁
    obtain ⟨c, hc⟩ := (projDiff_eq_zero_iff hv₁ L₁ (A δ₀)).mp hδ₁
    obtain ⟨hj_ne, htr⟩ := haut g u₀ hu₀
    have hsub : d.automorphyFactor g u₀ • (d.dieudonneRep g).mulVec (L₀ δ₀) =
        (c * d.automorphyFactor g u₀ - j' δ₀) • (d.dieudonneRep g).mulVec (d.periodLift u₀) := by
      rw [sub_smul, ← smul_smul, ← htr, hc, fderiv_automorphy_apply hU_open haut hu₀ hL₀ hL₁ hA hj,
        add_sub_cancel_right]
    have hL₀_mem : L₀ δ₀ =
        ((d.automorphyFactor g u₀)⁻¹ * (c * d.automorphyFactor g u₀ - j' δ₀)) • d.periodLift u₀ :=
      (dieudonneLinearEquiv d hrep g).injective (by
        simpa [smul_smul, inv_mul_cancel₀ hj_ne, Matrix.mulVec_smul] using
          congrArg ((d.automorphyFactor g u₀)⁻¹ • ·) hsub)
    rw [show δ₀ = 0 from hbij₀.1 (by rw [map_zero, projDiff_eq_zero_iff]; exact ⟨_, hL₀_mem.symm⟩),
      map_zero]
  exact ⟨hinj₁, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin₁).mp hinj₁⟩
end ProjectiveDifferential

/-! ### 3. Rigid-Analytic Height-$h$ Gross–Hopkins Period Map via Hazewinkel Logarithms -/
section HazewinkelGrossHopkins
section AlgebraicHazewinkel
variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Height-`h` Lubin–Tate deformation generators `v`: `v 0 = 0`, `v i = u_{i-1}` (`1 ≤ i < h`),
`v h = 1`, `v i = 0` (`i > h`). -/
@[expose] def ltDeformationGen {R : Type*} [Ring R] (h : ℕ) (u : Fin (h - 1) → R) (i : ℕ) : R :=
  if h0 : i = 0 then 0 else if hi : i < h then u ⟨i - 1, by omega⟩ else if i = h then 1 else 0

/-- Evaluation of `ltDeformationGen h u` for `1 ≤ i < h`. -/
theorem ltDeformationGen_of_lt {R : Type*} [Ring R] {h : ℕ} (u : Fin (h - 1) → R) {i : ℕ}
    (hi0 : 0 < i) (hi : i < h) : ltDeformationGen h u i = u ⟨i - 1, by omega⟩ := by
  simp [ltDeformationGen, hi0.ne', hi]

/-- Evaluation of `ltDeformationGen h u` at `i = h` (when `1 ≤ h`). -/
theorem ltDeformationGen_self {R : Type*} [Ring R] {h : ℕ} (hh : 1 ≤ h) (u : Fin (h - 1) → R) :
    ltDeformationGen h u h = 1 := by simp [ltDeformationGen, show h ≠ 0 by omega]

/-- Vanishing of `ltDeformationGen h u` above height `h`. -/
theorem ltDeformationGen_of_gt {R : Type*} [Ring R] {h : ℕ} (u : Fin (h - 1) → R) {i : ℕ}
    (hi : h < i) : ltDeformationGen h u i = 0 := by
  simp [ltDeformationGen, show i ≠ 0 by omega, not_lt.mpr (le_of_lt hi), ne_of_gt hi]

/-- Hazewinkel logarithm coefficients `m_n(v)` for `v : ℕ → K` over a `ℚ`-algebra `K`. -/
@[expose] def ltLogCoeff (p : ℕ) (v : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 => (p : ℚ)⁻¹ • ∑ i : Fin (n + 1), ltLogCoeff p v i.val * v (n + 1 - i.val) ^ (p ^ i.val)

/-- Base case `ltLogCoeff p v 0 = 1`. -/
@[simp] theorem ltLogCoeff_zero (p : ℕ) (v : ℕ → K) : ltLogCoeff p v 0 = 1 := by simp [ltLogCoeff]

private lemma natCast_mul_ratInv_algebraMap {p : ℕ} (hp : p ≠ 0) :
    (p : K) * algebraMap ℚ K (p : ℚ)⁻¹ = 1 := by
  rw [show (p : K) = algebraMap ℚ K (p : ℚ) by simp, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp), map_one]

private lemma ratInv_smul_natCast {p : ℕ} (hp : p ≠ 0) : ((p : ℚ)⁻¹ • (p : K)) = 1 := by
  rw [Algebra.smul_def, mul_comm, natCast_mul_ratInv_algebraMap hp]

/-- Defining recursion for `ltLogCoeff` when `p ≠ 0`. -/
theorem natCast_mul_ltLogCoeff_succ {p : ℕ} (hp : p ≠ 0) (v : ℕ → K) (n : ℕ) :
    (p : K) * ltLogCoeff p v (n + 1) =
      ∑ i ∈ Finset.range (n + 1), ltLogCoeff p v i * v (n + 1 - i) ^ (p ^ i) := by
  rw [ltLogCoeff, Algebra.smul_def, ← mul_assoc, natCast_mul_ratInv_algebraMap hp, one_mul,
    Fin.sum_univ_eq_sum_range (fun i ↦ ltLogCoeff p v i * v (n + 1 - i) ^ (p ^ i))]

/-- Degree-`1` formula `ltLogCoeff p v 1 = (p : ℚ)⁻¹ • v 1`. -/
theorem ltLogCoeff_one (p : ℕ) (v : ℕ → K) : ltLogCoeff p v 1 = (p : ℚ)⁻¹ • v 1 := by
  simp [ltLogCoeff]

/-- The `k`-th rigid-analytic Gross–Hopkins period approximant `c_{k, r}(u) = p^k m_{kh + r}(u)`. -/
@[expose] def grossHopkinsApprox (p h k : ℕ) (u : Fin (h - 1) → K) (r : Fin h) : K :=
  (p : K) ^ k * ltLogCoeff p (ltDeformationGen h u) (k * h + r.val)

/-- Exact height-`h` recurrence for `n ≥ h`. -/
theorem ltLogCoeff_ltDeformationGen_rec (p : ℕ) [hp : Fact p.Prime] {h : ℕ} (hh : 1 ≤ h)
    (u : Fin (h - 1) → K) {n : ℕ} (hn : h ≤ n) :
    (p : K) * ltLogCoeff p (ltDeformationGen h u) n =
      ltLogCoeff p (ltDeformationGen h u) (n - h) +
      ∑ j : Fin (h - 1),
        ltLogCoeff p (ltDeformationGen h u) (n - (j.val + 1)) * (u j) ^ (p ^ (n - (j.val + 1))) :=
  by
  let v := ltDeformationGen h u
  cases n with
  | zero => omega
  | succ m =>
    rw [natCast_mul_ltLogCoeff_succ hp.out.ne_zero]
    have hsplit : (∑ i ∈ Finset.range (m + 1), ltLogCoeff p v i * v (m + 1 - i) ^ p ^ i) =
        ∑ i ∈ Finset.filter (fun i ↦ m + 1 - h ≤ i) (Finset.range (m + 1)),
          ltLogCoeff p v i * v (m + 1 - i) ^ p ^ i := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him := Finset.mem_range.mp hi; split_ifs with hge
      · rfl
      · rw [show v (m + 1 - i) = 0 from ltDeformationGen_of_gt u (by omega),
          zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
    have hset : Finset.filter (fun i ↦ m + 1 - h ≤ i) (Finset.range (m + 1)) =
        insert (m + 1 - h)
          (Finset.image (fun j : Fin (h - 1) ↦ m + 1 - (j.val + 1)) Finset.univ) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hlt, hge⟩ ↦ if heq : i = m + 1 - h then Or.inl heq else
        Or.inr ⟨⟨m + 1 - i - 1, by omega⟩, by dsimp; omega⟩,
        by rintro (rfl | ⟨j, rfl⟩) <;> [omega; (have := j.isLt; omega)]⟩
    rw [hsplit, hset, Finset.sum_insert (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j; have := j.isLt; omega),
      Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega))]
    congr 1
    · rw [show m + 1 - (m + 1 - h) = h by omega,
        show v h = 1 from ltDeformationGen_self hh u, one_pow, mul_one]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := j.isLt
      rw [show v (m + 1 - (m + 1 - (j.val + 1))) = u ⟨m + 1 - (m + 1 - (j.val + 1)) - 1, by omega⟩
        from ltDeformationGen_of_lt u (by omega) (by omega),
        show (⟨m + 1 - (m + 1 - (j.val + 1)) - 1, by omega⟩ : Fin (h - 1)) = j from
          Fin.ext (by dsimp; omega)]

/-- Telescoping step identity for `grossHopkinsApprox`. -/
theorem grossHopkinsApprox_succ_sub (p : ℕ) [hp : Fact p.Prime] {h : ℕ} (hh : 1 ≤ h) (k : ℕ)
    (u : Fin (h - 1) → K) (r : Fin h) :
    grossHopkinsApprox p h (k + 1) u r - grossHopkinsApprox p h k u r =
      (p : K) ^ k * ∑ j : Fin (h - 1),
        ltLogCoeff p (ltDeformationGen h u) ((k + 1) * h + r.val - (j.val + 1)) *
          (u j) ^ (p ^ ((k + 1) * h + r.val - (j.val + 1))) := by
  have hrec := ltLogCoeff_ltDeformationGen_rec (K := K) p hh u (n := (k + 1) * h + r.val)
    (by nlinarith)
  rw [show (k + 1) * h + r.val - h = k * h + r.val by rw [add_mul, one_mul]; omega] at hrec
  unfold grossHopkinsApprox; rw [pow_succ, mul_assoc, hrec, mul_add, add_sub_cancel_left]

/-- Exact evaluation of `ltLogCoeff` at `u = 0`: `m_{kh}(0) = p ^ (-k)` and `0` otherwise. -/
theorem ltLogCoeff_ltDeformationGen_zero (p : ℕ) [hp : Fact p.Prime] {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    ltLogCoeff p (ltDeformationGen h (0 : Fin (h - 1) → K)) n =
      if h ∣ n then ((p : ℚ) ^ (n / h))⁻¹ • (1 : K) else 0 := by
  let v := ltDeformationGen h (0 : Fin (h - 1) → K)
  have hp_inv := ratInv_smul_natCast (K := K) hp.out.ne_zero
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp
    · by_cases hlt : n < h
      · simp only [Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) hlt, ↓reduceIte]
        cases n with
        | zero => exact absurd rfl hn0
        | succ m =>
          have hmul : (p : K) * ltLogCoeff p v (m + 1) = 0 := by
            rw [natCast_mul_ltLogCoeff_succ hp.out.ne_zero]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have him := Finset.mem_range.mp hi
            rw [show v (m + 1 - i) = 0 from ltDeformationGen_of_lt 0 (by omega) (by omega),
              zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
          simpa [v, ← smul_mul_assoc, hp_inv] using congrArg ((p : ℚ)⁻¹ • ·) hmul
      · have hge : h ≤ n := not_lt.mp hlt
        have hrec := ltLogCoeff_ltDeformationGen_rec (K := K) p hh 0 hge
        simp only [Pi.zero_apply] at hrec
        rw [Finset.sum_eq_zero fun j _ ↦ by rw [zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero],
          add_zero, ih (n - h) (Nat.sub_lt (by omega) (by omega))] at hrec
        rw [show ltLogCoeff p v n = (p : ℚ)⁻¹ • ((p : K) * ltLogCoeff p v n) by
          rw [← smul_mul_assoc, hp_inv, one_mul], hrec]
        have hdvd_iff : h ∣ (n - h) ↔ h ∣ n :=
          ⟨fun ⟨q, hq⟩ ↦ ⟨q + 1, by rw [mul_add, mul_one]; omega⟩,
           fun ⟨q, hq⟩ ↦ ⟨q - 1, by rw [Nat.mul_sub, mul_one]; omega⟩⟩
        by_cases hd : h ∣ n
        · simp only [hdvd_iff.mpr hd, hd, ↓reduceIte, smul_smul]
          obtain ⟨q, rfl⟩ := hd; cases q with
          | zero => omega
          | succ q =>
            rw [show h * (q + 1) - h = h * q by rw [mul_add, mul_one]; omega,
              Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega), pow_succ', mul_inv]
        · simp [mt hdvd_iff.mp hd, hd]

/-- At the CM origin `u = 0`, every approximant `grossHopkinsApprox p h k 0 = Pi.single 0 1`. -/
theorem grossHopkinsApprox_zero (p : ℕ) [hp : Fact p.Prime] {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    grossHopkinsApprox p h k (0 : Fin (h - 1) → K) = Pi.single ⟨0, hh⟩ 1 := by
  funext r; unfold grossHopkinsApprox; rw [ltLogCoeff_ltDeformationGen_zero p hh]
  by_cases hr : r.val = 0
  · obtain rfl : r = ⟨0, hh⟩ := Fin.ext hr
    simp only [show h ∣ k * h + 0 from ⟨k, by ring⟩, ↓reduceIte, Pi.single_eq_same,
      show (k * h + 0) / h = k by simp [Nat.mul_div_left k (by omega : 0 < h)],
      Algebra.smul_def, mul_one]
    rw [show (p : K) ^ k = algebraMap ℚ K ((p : ℚ) ^ k) by simp, ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)), map_one]
  · have hnd : ¬ h ∣ k * h + r.val := fun ⟨q, hq⟩ ↦ by
      have hkq : k ≤ q := by nlinarith [r.isLt]
      exact Nat.not_dvd_of_pos_of_lt (by omega) r.isLt
        ⟨q - k, by rw [Nat.mul_sub, mul_comm h k]; omega⟩
    simp [hnd, Pi.single_eq_of_ne (fun h0 : r = ⟨0, hh⟩ ↦ hr (congrArg Fin.val h0))]

omit [Algebra ℚ K] in private lemma units_inv_pow_eq_self {p h : ℕ} [hp : Fact p.Prime] (ζ : Kˣ)
    (hζ : (ζ : K) ^ (p ^ h - 1) = 1) : ((ζ⁻¹ : Kˣ) : K) ^ (p ^ h) = ((ζ⁻¹ : Kˣ) : K) := by
  have hζp : (ζ : K) ^ (p ^ h) = (ζ : K) := by
    rw [show p ^ h = (p ^ h - 1) + 1 from (Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)).symm,
      pow_succ, hζ, one_mul]
  rw [← one_mul (((ζ⁻¹ : Kˣ) : K) ^ (p ^ h)), ← Units.inv_mul ζ, mul_assoc,
    show (ζ : K) * ((ζ⁻¹ : Kˣ) : K) ^ (p ^ h) = 1 by rw [← hζp, ← mul_pow, Units.mul_inv, one_pow],
    mul_one]

/-- Scaling identity for `ltLogCoeff` under a `(p^h - 1)`-st root of unity `ζ : Kˣ`. -/
theorem ltLogCoeff_teichmuller_scaling {p : ℕ} [hp : Fact p.Prime] {h : ℕ} (hh : 1 ≤ h) (ζ : Kˣ)
    (hζ : (ζ : K) ^ (p ^ h - 1) = 1) (u : Fin (h - 1) → K) (n : ℕ) :
    ltLogCoeff p (ltDeformationGen h (fun j : Fin (h - 1) ↦
        (ζ : K) * (((ζ⁻¹ : Kˣ) : K) ^ (p ^ (j.val + 1))) * u j)) n =
      (ζ : K) * (((ζ⁻¹ : Kˣ) : K) ^ (p ^ n)) * ltLogCoeff p (ltDeformationGen h u) n := by
  let ζi : K := ((ζ⁻¹ : Kˣ) : K)
  let u' : Fin (h - 1) → K := fun j ↦ (ζ : K) * ζi ^ (p ^ (j.val + 1)) * u j
  have hv_scale : ∀ i : ℕ, ltDeformationGen h u' i =
      (ζ : K) * ζi ^ (p ^ i) * ltDeformationGen h u i := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0; simp [ltDeformationGen]
    · by_cases hlt : i < h
      · rw [ltDeformationGen_of_lt u' (by omega) hlt, ltDeformationGen_of_lt u (by omega) hlt]
        simp only [u', Nat.sub_add_cancel (by omega : 1 ≤ i)]
      · by_cases heq : i = h
        · rw [heq, ltDeformationGen_self hh u', ltDeformationGen_self hh u,
            units_inv_pow_eq_self (p := p) (h := h) ζ hζ, Units.mul_inv, one_mul]
        · rw [ltDeformationGen_of_gt u' (by omega), ltDeformationGen_of_gt u (by omega), mul_zero]
  have hp_inv := ratInv_smul_natCast (K := K) hp.out.ne_zero
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [Units.mul_inv]
    | succ m =>
      have hsum_eq : (p : K) * ltLogCoeff p (ltDeformationGen h u') (m + 1) =
          (ζ : K) * ζi ^ (p ^ (m + 1)) * ((p : K) * ltLogCoeff p (ltDeformationGen h u) (m + 1)) :=
        by
        rw [natCast_mul_ltLogCoeff_succ hp.out.ne_zero, natCast_mul_ltLogCoeff_succ hp.out.ne_zero,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him := Finset.mem_range.mp hi
        rw [ih i him, hv_scale (m + 1 - i), mul_pow, mul_pow]
        calc _ = (ζ : K) * (ζi ^ (p ^ i) * (ζ : K) ^ (p ^ i)) * (ζi ^ (p ^ (m + 1 - i))) ^ (p ^ i) *
              (ltLogCoeff p (ltDeformationGen h u) i *
                ltDeformationGen h u (m + 1 - i) ^ (p ^ i)) := by ring
          _ = _ := by
            rw [← mul_pow, Units.inv_mul, one_pow, mul_one, ← pow_mul, ← pow_add,
              Nat.sub_add_cancel (le_of_lt him)]
      have h1 := congrArg ((p : ℚ)⁻¹ • ·) hsum_eq
      rw [← smul_mul_assoc, hp_inv, one_mul, Algebra.smul_def] at h1
      calc ltLogCoeff p (ltDeformationGen h u') (m + 1)
          = (ζ : K) * ζi ^ (p ^ (m + 1)) *
              ((p : ℚ)⁻¹ • ((p : K) * ltLogCoeff p (ltDeformationGen h u) (m + 1))) := by
            rw [h1, Algebra.smul_def]; ring
        _ = _ := by rw [← smul_mul_assoc, hp_inv, one_mul]

end AlgebraicHazewinkel

section NormedHazewinkel
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NontriviallyNormedField K]

private lemma norm_prime_cast [NormedAlgebra ℚ_[p] K] : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [show (p : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) by simp, norm_algebraMap', Padic.norm_p]

private lemma norm_ltLogCoeff_init_le [IsUltrametricDist K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
    {h : ℕ} (u : Fin (h - 1) → K) (hu1 : ‖u‖ ≤ 1) {n : ℕ} (hn : n < h) :
    ‖ltLogCoeff p (ltDeformationGen h u) n‖ ≤ (p : ℝ) ^ n * ‖u‖ ^ min n 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
      have hbound : ‖(p : K) * ltLogCoeff p (ltDeformationGen h u) (m + 1)‖ ≤ (p : ℝ) ^ m * ‖u‖ :=
        by
        rw [natCast_mul_ltLogCoeff_succ hp.out.ne_zero]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
        have him := Finset.mem_range.mp hi
        rw [ltDeformationGen_of_lt u (by omega) (by omega), norm_mul, norm_pow]
        exact mul_le_mul (le_trans (ih i him (by omega)) (by
          simpa using mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (by omega))
            (pow_le_one₀ (norm_nonneg u) hu1) (by positivity) (by positivity)))
          (le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u _) _)
            (pow_le_of_le_one (norm_nonneg u) hu1
              (by have := Nat.one_le_pow i p hp.out.pos; omega)))
          (by positivity) (by positivity)
      rw [norm_mul, norm_prime_cast] at hbound; rw [Nat.min_eq_right (by omega), pow_one]
      have h1 := mul_le_mul_of_nonneg_left hbound hp_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, ← mul_assoc, ← pow_succ'] at h1

private lemma norm_ltLogCoeff_of_approx_le [Algebra ℚ K] [NormedAlgebra ℚ_[p] K] {h k : ℕ}
    {u : Fin (h - 1) → K} {r : Fin h} {M : ℝ} (hM : ‖grossHopkinsApprox p h k u r‖ ≤ M) :
    ‖ltLogCoeff p (ltDeformationGen h u) (k * h + r.val)‖ ≤ (p : ℝ) ^ k * M := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  unfold grossHopkinsApprox at hM; rw [norm_mul, norm_pow, norm_prime_cast, inv_pow] at hM
  have h1 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ k)
  rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp_pos.ne'), one_mul] at h1

private lemma grossHopkinsApprox_step_bound [IsUltrametricDist K] [Algebra ℚ K]
    [NormedAlgebra ℚ_[p] K] {h : ℕ} (hh : 1 ≤ h) (u : Fin (h - 1) → K) (hu1 : ‖u‖ ≤ 1) {k : ℕ}
    {M : ℝ} (hM_nn : 0 ≤ M) (hMk : ∀ r : Fin h, ‖grossHopkinsApprox p h k u r‖ ≤ M)
    (hsmall : (p : ℝ) * ‖u‖ ^ (p ^ (k * h + 1)) ≤ 1) :
    (∀ r : Fin h, ‖grossHopkinsApprox p h (k + 1) u r‖ ≤ M) ∧
    (∀ r : Fin h, ‖grossHopkinsApprox p h (k + 1) u r - grossHopkinsApprox p h k u r‖ ≤
        M * ((p : ℝ) * ‖u‖ ^ (p ^ (k * h + 1)))) := by
  let a := grossHopkinsApprox (K := K) p h; let v := ltDeformationGen h u
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have haux : ∀ m : ℕ, (hm : m < h) → ‖a (k + 1) u ⟨m, hm⟩‖ ≤ M ∧
      ‖a (k + 1) u ⟨m, hm⟩ - a k u ⟨m, hm⟩‖ ≤ M * ((p : ℝ) * ‖u‖ ^ (p ^ (k * h + 1))) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hdiff : ‖a (k + 1) u ⟨m, hm⟩ - a k u ⟨m, hm⟩‖ ≤
          M * ((p : ℝ) * ‖u‖ ^ (p ^ (k * h + 1))) := by
        rw [show a (k + 1) u ⟨m, hm⟩ - a k u ⟨m, hm⟩ = _ from
          grossHopkinsApprox_succ_sub p hh k u ⟨m, hm⟩, norm_mul, norm_pow, norm_prime_cast]
        have hsum : ‖∑ j : Fin (h - 1), ltLogCoeff p v ((k + 1) * h + m - (j.val + 1)) *
            u j ^ p ^ ((k + 1) * h + m - (j.val + 1))‖ ≤
            (p : ℝ) ^ k * (M * ((p : ℝ) * ‖u‖ ^ (p ^ (k * h + 1)))) := by
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦ ?_
          rw [norm_mul, norm_pow]; have hj := j.isLt
          have hcb : ‖ltLogCoeff p v ((k + 1) * h + m - (j.val + 1))‖ ≤ (p : ℝ) ^ (k + 1) * M := by
            by_cases hjle : j.val + 1 ≤ m
            · rw [show (k + 1) * h + m - (j.val + 1) = (k + 1) * h + (m - (j.val + 1)) by omega]
              exact norm_ltLogCoeff_of_approx_le (r := ⟨m - (j.val + 1), by omega⟩)
                (ih (m - (j.val + 1)) (by omega) (by omega)).1
            · rw [show (k + 1) * h + m - (j.val + 1) = k * h + (h + m - (j.val + 1)) by
                rw [add_mul, one_mul]; omega]
              exact le_trans (norm_ltLogCoeff_of_approx_le (hMk ⟨h + m - (j.val + 1), by omega⟩))
                (mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (Nat.le_succ k)) hM_nn)
          have hpow_u : ‖u j‖ ^ p ^ ((k + 1) * h + m - (j.val + 1)) ≤ ‖u‖ ^ p ^ (k * h + 1) :=
            le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u j) _)
              (pow_le_pow_of_le_one (norm_nonneg u) hu1
                (Nat.pow_le_pow_right hp.out.pos (by rw [add_mul, one_mul]; omega)))
          exact le_trans (mul_le_mul hcb hpow_u (by positivity) (by positivity))
            (by rw [pow_succ]; linarith)
        calc _ ≤ (p : ℝ)⁻¹ ^ k * ((p : ℝ) ^ k * (M * ((p : ℝ) * ‖u‖ ^ (p ^ (k * h + 1))))) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = _ := by rw [inv_pow]; field_simp [hp_pos.ne']
      refine ⟨?_, hdiff⟩
      rw [show a (k + 1) u ⟨m, hm⟩ = (a (k + 1) u ⟨m, hm⟩ - a k u ⟨m, hm⟩) + a k u ⟨m, hm⟩ by ring]
      exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
        (max_le (le_trans hdiff (mul_le_of_le_one_right hM_nn hsmall)) (hMk ⟨m, hm⟩))
  exact ⟨fun r ↦ (haux r.val r.isLt).1, fun r ↦ (haux r.val r.isLt).2⟩

/-- **Cauchy convergence of the Gross–Hopkins period sequence on the entire open unit polydisc**. -/
theorem cauchySeq_grossHopkinsApprox [IsUltrametricDist K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
    {h : ℕ} (hh : 1 ≤ h) {u : Fin (h - 1) → K} (hu : u ∈ openUnitPolydisc K (h - 1)) :
    CauchySeq (fun k ↦ grossHopkinsApprox p h k u) := by
  let a k := grossHopkinsApprox p h k u
  have hu_lt : ‖u‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hu
  have htend : Filter.Tendsto (fun k : ℕ ↦ (p : ℝ) * ‖u‖ ^ (p ^ (k * h + 1)))
      Filter.atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg u) hu_lt).comp
      ((Filter.tendsto_atTop_atTop (f := fun k : ℕ ↦ p ^ (k * h + 1))).mpr fun b ↦ ⟨b, fun k hk ↦
        le_trans hk (le_trans (by nlinarith) (le_of_lt (Nat.lt_pow_self hp.out.one_lt)))⟩)
    simpa [mul_zero] using h0.const_mul (p : ℝ)
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let M : ℝ := ‖a K₀‖; have hM_nn : 0 ≤ M := norm_nonneg _
  have hsmall_ge : ∀ k ≥ K₀, (p : ℝ) * ‖u‖ ^ (p ^ (k * h + 1)) ≤ 1 := fun k hk ↦ by
    have h := hK₀ k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h.le
  have hbound_ge : ∀ k ≥ K₀, ∀ r : Fin h, ‖a k r‖ ≤ M := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
    induction m with
    | zero => exact fun r ↦ norm_le_pi_norm _ r
    | succ m ihm => exact (grossHopkinsApprox_step_bound hh u hu_lt.le hM_nn ihm
        (hsmall_ge (K₀ + m) (Nat.le_add_right K₀ m))).1
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (by simpa [mul_zero] using htend.const_mul M)) ε hε
  refine ⟨max K₀ N₀, fun m hm n hn ↦ ?_⟩
  have hultra : ∀ s t, max K₀ N₀ ≤ s → s ≤ t → ∀ r : Fin h, dist (a s r) (a t r) < ε :=
    fun s t hs hst r ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst; clear hst
      induction d with
      | zero => simpa using hε
      | succ d ihd =>
        refine lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max _ _ _) (max_lt ihd ?_)
        rw [dist_comm, dist_eq_norm]; have hk := le_trans hs (Nat.le_add_right s d)
        have h2 := hN₀ (s + d) (le_trans (le_max_right _ _) hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
        exact lt_of_le_of_lt ((grossHopkinsApprox_step_bound hh u hu_lt.le hM_nn
          (hbound_ge _ (le_trans (le_max_left _ _) hk))
          (hsmall_ge _ (le_trans (le_max_left _ _) hk))).2 r) h2
  rw [dist_pi_lt_iff hε]; intro r
  rcases le_total m n with hmn | hnm
  · exact hultra m n hm hmn r
  · rw [dist_comm]; exact hultra n m hn hnm r

/-- The rigid-analytic Gross–Hopkins period vector `lim_{k → ∞} (p^k m_{kh + r}(u))_{r}`. -/
@[expose] def grossHopkinsPeriodVec [Algebra ℚ K] (p h : ℕ) (u : Fin (h - 1) → K) : Fin h → K :=
  Filter.limUnder Filter.atTop (fun k ↦ grossHopkinsApprox p h k u)

/-- Convergence of `grossHopkinsApprox p h k u` to `grossHopkinsPeriodVec p h u` when `K` is
complete. -/
theorem tendsto_grossHopkinsApprox [IsUltrametricDist K] [CompleteSpace K] [Algebra ℚ K]
    [NormedAlgebra ℚ_[p] K] {h : ℕ} (hh : 1 ≤ h) {u : Fin (h - 1) → K}
    (hu : u ∈ openUnitPolydisc K (h - 1)) :
    Filter.Tendsto (fun k ↦ grossHopkinsApprox p h k u) Filter.atTop
      (𝓝 (grossHopkinsPeriodVec p h u)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_grossHopkinsApprox hh hu))

/-- At the CM origin `u = 0`, `grossHopkinsPeriodVec p h 0 = Pi.single 0 1`. -/
theorem grossHopkinsPeriodVec_zero [Algebra ℚ K] {h : ℕ} (hh : 1 ≤ h) :
    grossHopkinsPeriodVec p h (0 : Fin (h - 1) → K) = Pi.single ⟨0, hh⟩ 1 := by
  rw [grossHopkinsPeriodVec, show (fun k ↦ grossHopkinsApprox p h k (0 : Fin (h - 1) → K)) =
    fun _ ↦ Pi.single ⟨0, hh⟩ (1 : K) from funext fun k ↦ grossHopkinsApprox_zero p hh k]
  exact tendsto_const_nhds.limUnder_eq

/-- At the CM origin `u = 0`, `grossHopkinsPeriodVec p h 0 ≠ 0`. -/
theorem grossHopkinsPeriodVec_zero_ne_zero [Algebra ℚ K] {h : ℕ} (hh : 1 ≤ h) :
    grossHopkinsPeriodVec p h (0 : Fin (h - 1) → K) ≠ 0 := by
  rw [grossHopkinsPeriodVec_zero hh]; intro h0; have := congrFun h0 ⟨0, hh⟩; simp at this

/-- **Teichmüller CM equivariance of `grossHopkinsPeriodVec`** on `openUnitPolydisc K (h - 1)`. -/
theorem grossHopkinsPeriodVec_teichmuller_equivariant [IsUltrametricDist K] [CompleteSpace K]
    [Algebra ℚ K] [NormedAlgebra ℚ_[p] K] {h : ℕ} (hh : 1 ≤ h) (ζ : Kˣ)
    (hζ : (ζ : K) ^ (p ^ h - 1) = 1) (hζ_norm : ‖(ζ : K)‖ = 1) {u : Fin (h - 1) → K}
    (hu : u ∈ openUnitPolydisc K (h - 1)) (r : Fin h) :
    grossHopkinsPeriodVec p h
        (fun j : Fin (h - 1) ↦ (ζ : K) * (((ζ⁻¹ : Kˣ) : K) ^ (p ^ (j.val + 1))) * u j) r =
      (ζ : K) * (((ζ⁻¹ : Kˣ) : K) ^ (p ^ r.val)) * grossHopkinsPeriodVec p h u r := by
  let ζi : K := ((ζ⁻¹ : Kˣ) : K)
  let u' : Fin (h - 1) → K := fun j ↦ (ζ : K) * ζi ^ (p ^ (j.val + 1)) * u j
  have hζinv_norm : ‖ζi‖ = 1 := by
    have h1 : ‖(ζ : K) * ζi‖ = 1 := by simp [ζi]
    rwa [norm_mul, hζ_norm, one_mul] at h1
  have hu' : u' ∈ openUnitPolydisc K (h - 1) := fun j ↦ by
    change ‖(ζ : K) * ζi ^ (p ^ (j.val + 1)) * u j‖ < 1
    rw [norm_mul, norm_mul, norm_pow, hζ_norm, hζinv_norm, one_pow, one_mul, one_mul]; exact hu j
  have hζinv_mod : ∀ k : ℕ, ζi ^ (p ^ (k * h + r.val)) = ζi ^ (p ^ r.val) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [show p ^ ((k + 1) * h + r.val) = p ^ h * p ^ (k * h + r.val) by
        rw [show (k + 1) * h + r.val = h + (k * h + r.val) by ring, pow_add],
        pow_mul, units_inv_pow_eq_self ζ hζ, ihk]
  have happrox : ∀ k : ℕ, grossHopkinsApprox p h k u' r =
      (ζ : K) * ζi ^ (p ^ r.val) * grossHopkinsApprox p h k u r := fun k ↦ by
    unfold grossHopkinsApprox
    rw [ltLogCoeff_teichmuller_scaling hh ζ hζ u (k * h + r.val), hζinv_mod k]; ring
  have ht1 := tendsto_pi_nhds.mp (tendsto_grossHopkinsApprox (p := p) hh hu') r
  exact tendsto_nhds_unique (by simpa only [happrox] using ht1)
    ((tendsto_pi_nhds.mp (tendsto_grossHopkinsApprox (p := p) hh hu) r).const_mul _)

/-- The canonical Fréchet derivative of `grossHopkinsPeriodVec p h` at `u = 0`. -/
@[expose] def canonicalOriginDeriv (F : Type*) [NontriviallyNormedField F] (p h : ℕ) :
    (Fin (h - 1) → F) →L[F] (Fin h → F) :=
  ContinuousLinearMap.pi fun r ↦
    if hr : r.val = 0 then 0
    else (p : F)⁻¹ • ContinuousLinearMap.proj (R := F) ⟨r.val - 1, by omega⟩

/-- Evaluation of `canonicalOriginDeriv K p h` at `r = 0`. -/
@[simp] theorem canonicalOriginDeriv_apply_zero (p : ℕ) {h : ℕ} (hh : 1 ≤ h)
    (δ : Fin (h - 1) → K) : canonicalOriginDeriv K p h δ ⟨0, hh⟩ = 0 := by
  simp [canonicalOriginDeriv]

/-- Evaluation of `canonicalOriginDeriv K p h` at `r = k + 1`. -/
@[simp] theorem canonicalOriginDeriv_apply_succ (p : ℕ) {h : ℕ} (δ : Fin (h - 1) → K)
    (k : Fin (h - 1)) : canonicalOriginDeriv K p h δ ⟨k.val + 1, by omega⟩ = (p : K)⁻¹ * δ k := by
  simp [canonicalOriginDeriv]

private lemma norm_grossHopkinsApprox_zero_sub_linear [IsUltrametricDist K] [Algebra ℚ K]
    [NormedAlgebra ℚ_[p] K] {h : ℕ} (hh : 1 ≤ h) {u : Fin (h - 1) → K} (hu_le1 : ‖u‖ ≤ 1)
    (r : Fin h) :
    ‖grossHopkinsApprox p h 0 u r -
        ((Pi.single (⟨0, hh⟩ : Fin h) (1 : K) : Fin h → K) r + canonicalOriginDeriv K p h u r)‖ ≤
      (p : ℝ) ^ h * ‖u‖ ^ 2 := by
  let v := ltDeformationGen h u; have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have : CharZero K := Algebra.charZero_of_charZero ℚ K
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  unfold grossHopkinsApprox; simp only [pow_zero, zero_mul, zero_add, one_mul]
  by_cases hr : r.val = 0
  · obtain rfl : r = ⟨0, hh⟩ := Fin.ext hr
    simp only [ltLogCoeff_zero, Pi.single_eq_same, canonicalOriginDeriv_apply_zero,
      add_zero, sub_self, norm_zero]; positivity
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr
    have hr_lt : m + 1 < h := by have := r.isLt; omega
    rw [Pi.single_eq_of_ne (fun h0 ↦ hr (congrArg Fin.val h0)), zero_add,
      (congrArg _ (Fin.ext hm : r = ⟨m + 1, hr_lt⟩)).trans
        (canonicalOriginDeriv_apply_succ p u ⟨m, by omega⟩), hm]
    have hsplit : (p : K) * ltLogCoeff p v (m + 1) - u ⟨m, by omega⟩ =
        ∑ i ∈ Finset.Ico 1 (m + 1), ltLogCoeff p v i * v (m + 1 - i) ^ (p ^ i) := by
      rw [natCast_mul_ltLogCoeff_succ hp.out.ne_zero, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
      simp only [ltLogCoeff_zero, pow_zero, pow_one, one_mul, Nat.sub_zero]
      rw [show v (m + 1) = u ⟨m + 1 - 1, by omega⟩ from ltDeformationGen_of_lt u (by omega) hr_lt,
        show (⟨m + 1 - 1, by omega⟩ : Fin (h - 1)) = ⟨m, by omega⟩ from Fin.ext (by simp),
        add_sub_cancel_left]
    rw [show ltLogCoeff p v (m + 1) - (p : K)⁻¹ * u ⟨m, by omega⟩ =
        (p : K)⁻¹ * ((p : K) * ltLogCoeff p v (m + 1) - u ⟨m, by omega⟩) by field_simp [hp_ne],
      hsplit, norm_mul, norm_inv, norm_prime_cast (p := p), inv_inv]
    have hsum_b : ‖∑ i ∈ Finset.Ico 1 (m + 1), ltLogCoeff p v i * v (m + 1 - i) ^ (p ^ i)‖ ≤
        (p : ℝ) ^ (h - 1) * ‖u‖ ^ 2 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
      have hi1 := (Finset.mem_Ico.mp hi).1; have him := (Finset.mem_Ico.mp hi).2
      rw [show v (m + 1 - i) = u ⟨m + 1 - i - 1, by omega⟩ from
        ltDeformationGen_of_lt u (by omega) (by omega), norm_mul, norm_pow]
      have hmi := norm_ltLogCoeff_init_le (p := p) u hu_le1 (n := i) (by omega)
      rw [Nat.min_eq_right hi1, pow_one] at hmi
      have hpow_u : ‖u ⟨m + 1 - i - 1, by omega⟩‖ ^ p ^ i ≤ ‖u‖ :=
        le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u _) _)
          (pow_le_of_le_one (norm_nonneg _) hu_le1
            (by have := Nat.one_le_pow i p hp.out.pos; omega))
      have h1 := mul_le_mul hmi hpow_u (by positivity) (by positivity); rw [mul_assoc, ← sq] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (by omega)) (by positivity))
    exact le_trans (mul_le_mul_of_nonneg_left hsum_b hp_pos.le)
      (le_of_eq (by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hh]))

/-- **Exact Fréchet differentiability of `grossHopkinsPeriodVec p h` at the CM origin `u = 0`**. -/
theorem hasFDerivAt_grossHopkinsPeriodVec_zero [IsUltrametricDist K] [CompleteSpace K]
    [Algebra ℚ K] [NormedAlgebra ℚ_[p] K] {h : ℕ} (hh : 1 ≤ h) :
    HasFDerivAt (grossHopkinsPeriodVec p h (K := K)) (canonicalOriginDeriv K p h) 0 := by
  let e0 : Fin h → K := Pi.single ⟨0, hh⟩ 1
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]; simp only [zero_add, grossHopkinsPeriodVec_zero hh]
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  filter_upwards [Metric.ball_mem_nhds (0 : Fin (h - 1) → K)
    (lt_min (by positivity : (0 : ℝ) < (p : ℝ)⁻¹ ^ (h + 1))
      (by positivity : (0 : ℝ) < c / (2 * (p : ℝ) ^ (h + 1))))] with u hu_ball
  let a k := grossHopkinsApprox p h k u
  rw [Metric.mem_ball, dist_zero_right] at hu_ball
  have hu_le_inv : ‖u‖ ≤ (p : ℝ)⁻¹ ^ (h + 1) := le_of_lt (lt_of_lt_of_le hu_ball (min_le_left _ _))
  have hu_lt1 : ‖u‖ < 1 := lt_of_le_of_lt hu_le_inv (pow_lt_one₀ (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)) (by omega))
  have hexp_ge2 : ∀ k : ℕ, 2 ≤ p ^ (k * h + 1) := fun k ↦ le_trans hp.out.two_le
    (by simpa using Nat.pow_le_pow_right hp.out.pos (show 1 ≤ k * h + 1 by omega))
  have hsmall_all : ∀ k : ℕ, (p : ℝ) * ‖u‖ ^ (p ^ (k * h + 1)) ≤ 1 := fun k ↦ by
    have hle_p : ‖u‖ ≤ (p : ℝ)⁻¹ := le_trans hu_le_inv (pow_le_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le)) (by omega))
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg u) hu_lt1.le (hexp_ge2 k)) hp_pos.le) ?_
    calc (p : ℝ) * ‖u‖ ^ 2 ≤ (p : ℝ) * ((p : ℝ)⁻¹ * 1) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul hle_p hu_lt1.le (norm_nonneg u) (by positivity)) hp_pos.le
      _ = 1 := by rw [mul_one, mul_inv_cancel₀ hp_pos.ne']
  have hMk : ∀ k : ℕ, ∀ r : Fin h, ‖a k r‖ ≤ (p : ℝ) ^ h := fun k ↦ by
    induction k with
    | zero =>
      intro r; simp only [a, grossHopkinsApprox, pow_zero, zero_mul, zero_add, one_mul]
      exact le_trans (norm_ltLogCoeff_init_le u hu_lt1.le r.isLt) (by
        simpa using mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le)
          (le_of_lt r.isLt)) (pow_le_one₀ (n := min r.val 1) (norm_nonneg u) hu_lt1.le)
          (by positivity) (by positivity))
    | succ k ihk =>
      exact (grossHopkinsApprox_step_bound hh u hu_lt1.le (by positivity) ihk (hsmall_all k)).1
  have htail_r : ∀ r : Fin h, ∀ k : ℕ, ‖a k r - a 0 r‖ ≤ (p : ℝ) ^ (h + 1) * ‖u‖ ^ 2 :=
    fun r k ↦ by
      induction k with
      | zero => simp only [sub_self, norm_zero]; positivity
      | succ k ihk =>
        rw [show a (k + 1) r - a 0 r = (a (k + 1) r - a k r) + (a k r - a 0 r) by ring]
        refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ihk)
        exact le_trans ((grossHopkinsApprox_step_bound hh u hu_lt1.le (by positivity) (hMk k)
          (hsmall_all k)).2 r) (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg u) hu_lt1.le (hexp_ge2 k)) hp_pos.le)
            (by positivity)) (le_of_eq (by rw [pow_succ]; ring)))
  have htotal : ‖grossHopkinsPeriodVec p h u - e0 - canonicalOriginDeriv K p h u‖ ≤
      (p : ℝ) ^ (h + 1) * ‖u‖ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r ↦ ?_
    rw [show (grossHopkinsPeriodVec p h u - e0 - canonicalOriginDeriv K p h u) r =
      (grossHopkinsPeriodVec p h u r - a 0 r) + (a 0 r - (e0 r + canonicalOriginDeriv K p h u r))
      by simp only [Pi.sub_apply]; ring]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le
      (le_of_tendsto (((tendsto_pi_nhds.mp (tendsto_grossHopkinsApprox (p := p) hh
        fun j ↦ lt_of_le_of_lt (norm_le_pi_norm u j) hu_lt1) r).sub_const (a 0 r)).norm)
        (Filter.Eventually.of_forall (htail_r r)))
      (le_trans (norm_grossHopkinsApprox_zero_sub_linear hh hu_lt1.le r)
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (Nat.le_succ h)) (by positivity))))
  have hu_le_c : ‖u‖ ≤ c / (2 * (p : ℝ) ^ (h + 1)) :=
    le_of_lt (lt_of_lt_of_le hu_ball (min_le_right _ _))
  calc ‖grossHopkinsPeriodVec p h u - e0 - canonicalOriginDeriv K p h u‖
      ≤ ((p : ℝ) ^ (h + 1) * ‖u‖) * ‖u‖ := by convert htotal using 1; ring
    _ ≤ ((p : ℝ) ^ (h + 1) * (c / (2 * (p : ℝ) ^ (h + 1)))) * ‖u‖ := by gcongr
    _ = (c / 2) * ‖u‖ := by field_simp
    _ ≤ c * ‖u‖ := by nlinarith [norm_nonneg u]

omit hp in
/-- Exact Wronskian determinant of `grossHopkinsPeriodVec p h` at the CM origin `u = 0`. -/
theorem wronskianMatrix_canonicalOriginDeriv_det {h : ℕ} (hh : 1 ≤ h) :
    (wronskianMatrix (Pi.single ⟨0, hh⟩ (1 : K)) (canonicalOriginDeriv K p h)).det =
      ((p : K)⁻¹) ^ (h - 1) := by
  let diagVec : Fin h → K := fun i ↦ if i.val = 0 then 1 else (p : K)⁻¹
  have hdiag : wronskianMatrix (Pi.single ⟨0, hh⟩ (1 : K)) (canonicalOriginDeriv K p h) =
      Matrix.diagonal diagVec := by
    ext i j; unfold wronskianMatrix
    by_cases hj : j.val = 0
    · obtain rfl : j = ⟨0, hh⟩ := Fin.ext hj
      simp only [↓reduceDIte, Matrix.diagonal_apply, diagVec]
      by_cases hi : i = ⟨0, hh⟩ <;> [subst hi; skip] <;> simp [*]
    · simp only [hj, ↓reduceDIte, Matrix.diagonal_apply, diagVec, canonicalOriginDeriv,
        ContinuousLinearMap.pi_apply]
      by_cases hi : i.val = 0
      · simp [hi, show i ≠ j from fun h0 ↦ hj (h0 ▸ hi)]
      · simp only [hi, ↓reduceDIte, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, show (⟨i.val - 1, by omega⟩ : Fin (h - 1)) ≠ ⟨j.val - 1, by omega⟩ from
            fun h0 ↦ hij (Fin.ext (by have := congrArg Fin.val h0; dsimp at this; omega))]
  let e : Fin (h - 1 + 1) ≃ Fin h := finCongr (by omega)
  rw [hdiag, Matrix.det_diagonal, ← Equiv.prod_comp e, Fin.prod_univ_succ,
    show diagVec (e 0) = 1 by simp [diagVec, e], one_mul,
    Finset.prod_congr rfl (g := fun _ ↦ (p : K)⁻¹) fun k _ ↦ by
      have hk : (e k.succ).val = k.val + 1 := rfl; simp [diagVec, hk]]
  simp

/-- **Differential isomorphism of the constructed rigid-analytic Gross–Hopkins period map at
the CM origin `0`**. -/
theorem hazewinkelGrossHopkins_differential_isom_at_origin [Algebra ℚ K] {h : ℕ} (hh : 1 ≤ h) :
    Function.Bijective
      (projectiveDifferential (grossHopkinsPeriodVec_zero_ne_zero (K := K) (p := p) hh)
        (canonicalOriginDeriv K p h)) := by
  have : CharZero K := Algebra.charZero_of_charZero ℚ K
  rw [projectiveDifferential_bijective_iff_wronskian_det_ne_zero hh,
    grossHopkinsPeriodVec_zero hh, wronskianMatrix_canonicalOriginDeriv_det (K := K) (p := p) hh]
  exact pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))

end NormedHazewinkel
end HazewinkelGrossHopkins

/-! ### 4. Closed 0-Binder Evaluations and Drop-One Sharpness Counterexamples -/
section GroundEvaluationsAndSharpness

/-- Closed `0`-binder evaluation over `ℚ_[2]` at height `h = 2`. -/
theorem heightTwo_padic2_origin_period_eval :
    grossHopkinsPeriodVec (K := ℚ_[2]) 2 2 0 = Pi.single 0 1 ∧
    HasFDerivAt (grossHopkinsPeriodVec (K := ℚ_[2]) 2 2) (canonicalOriginDeriv ℚ_[2] 2 2) 0 ∧
    (wronskianMatrix (grossHopkinsPeriodVec (K := ℚ_[2]) 2 2 0)
      (canonicalOriginDeriv ℚ_[2] 2 2)).det = (2 : ℚ_[2])⁻¹ ∧
    Function.Bijective
      (projectiveDifferential (grossHopkinsPeriodVec_zero_ne_zero (K := ℚ_[2]) (p := 2) (by omega))
        (canonicalOriginDeriv ℚ_[2] 2 2)) := by
  refine ⟨grossHopkinsPeriodVec_zero (by omega), hasFDerivAt_grossHopkinsPeriodVec_zero (by omega),
    by rw [grossHopkinsPeriodVec_zero (by omega),
      wronskianMatrix_canonicalOriginDeriv_det (K := ℚ_[2]) (p := 2) (by omega)]; simp,
    hazewinkelGrossHopkins_differential_isom_at_origin (by omega)⟩

private lemma norm_padicInt_unit {p : ℕ} [Fact p.Prime] (g : ℤ_[p]ˣ) : ‖(g.val : ℚ_[p])‖ = 1 := by
  have h1 : ‖(g.val : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one g.val
  have h2 : ‖(g.inv : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one g.inv
  have hmul : ‖(g.val : ℚ_[p])‖ * ‖(g.inv : ℚ_[p])‖ = 1 := by
    rw [← norm_mul, ← PadicInt.coe_mul, g.val_inv, PadicInt.coe_one, norm_one]
  nlinarith [norm_nonneg (g.val : ℚ_[p]), norm_nonneg (g.inv : ℚ_[p])]

private lemma isOpen_openUnitPolydisc {K : Type*} [NormedField K] (m : ℕ) :
    IsOpen (openUnitPolydisc K m) := by
  rw [show openUnitPolydisc K m = ⋂ i : Fin m, {u : Fin m → K | ‖u i‖ < 1} by
    ext u; simp [openUnitPolydisc]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i).norm continuous_const

private lemma norm_two_padic3 : ‖(2 : ℚ_[3])‖ = 1 := by
  have h2 : ‖(2 : ℚ_[3])‖ ≤ 1 := PadicInt.norm_le_one (2 : ℤ_[3])
  have h3 : ‖(-3 : ℚ_[3])‖ < 1 := by
    rw [norm_neg, show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num
  refine le_antisymm h2 (le_of_not_gt fun hlt ↦ ?_)
  have h1 : ‖(2 : ℚ_[3]) * 2 + (-3)‖ < 1 := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt (by rw [norm_mul]; nlinarith [norm_nonneg (2 : ℚ_[3])]) h3)
  rw [show (2 : ℚ_[3]) * 2 + (-3) = 1 by norm_num, norm_one] at h1; exact lt_irrefl 1 h1

/-- The `3`-adic integer `2` as an explicit unit in `ℤ_[3]ˣ`. -/
@[expose] def padic3UnitTwo : ℤ_[3]ˣ :=
  let inv2 : ℤ_[3] := ⟨(2 : ℚ_[3])⁻¹, by
    change ‖(2 : ℚ_[3])⁻¹‖ ≤ 1; rw [norm_inv, norm_two_padic3]; norm_num⟩
  ⟨(2 : ℤ_[3]), inv2,
    Subtype.ext (by change (2 : ℚ_[3]) * (2 : ℚ_[3])⁻¹ = 1; exact mul_inv_cancel₀ (by norm_num)),
    Subtype.ext (by change (2 : ℚ_[3])⁻¹ * (2 : ℚ_[3]) = 1; exact inv_mul_cancel₀ (by norm_num))⟩

private lemma padic3UnitTwo_coe : ((padic3UnitTwo.val : ℤ_[3]) : ℚ_[3]) = 2 := by
  rw [show padic3UnitTwo.val = ((2 : ℕ) : ℤ_[3]) from rfl, PadicInt.coe_natCast]; norm_num

/-- Genuine height-`3` `GrossHopkinsPeriodDatum` over `ℚ_[3]` with `D = ℤ_[3]` acting on
`openUnitPolydisc ℚ_[3] 2` via `(g · u) = (g u₀, g² u₁)`, Dieudonné representation
`diag(g, g², g³)`, period lift `(1, u₀, u₁)`, and nontrivial automorphy factor `g⁻¹`. -/
@[expose] def heightThreePadic3PeriodDatum : GrossHopkinsPeriodDatum ℚ_[3] ℤ_[3] 3 where
  actSpace g u := ![(g.val : ℚ_[3]) * u 0, (g.val : ℚ_[3]) ^ 2 * u 1]
  dieudonneRep g := Matrix.diagonal ![(g.val : ℚ_[3]), (g.val : ℚ_[3]) ^ 2, (g.val : ℚ_[3]) ^ 3]
  periodLift u := ![1, u 0, u 1]
  automorphyFactor g _ := (g.val : ℚ_[3])⁻¹

/-- Closed `0`-binder evaluation for `heightThreePadic3PeriodDatum` on `openUnitPolydisc ℚ_[3] 2`:
verifies all five standalone predicates (`IsGroupActionOn`, `IsDieudonneRep`, `IsNonvanishingOn`,
`HasAutomorphyTransformation`, and `IsRegularCMStabilizer` at `g = 2` with distinct eigenvalues
`2 ≠ 4`) and directly invokes `grossHopkins_periodMap_divisionAlgebra_equivariant` and
`grossHopkins_differential_isom_at_cm`. -/
theorem heightThree_padic3_periodDatum_eval :
    let d := heightThreePadic3PeriodDatum; let U := openUnitPolydisc ℚ_[3] 2
    let L : (Fin 2 → ℚ_[3]) →L[ℚ_[3]] (Fin 3 → ℚ_[3]) := ContinuousLinearMap.pi
      ![0, ContinuousLinearMap.proj (R := ℚ_[3]) (0 : Fin 2),
        ContinuousLinearMap.proj (R := ℚ_[3]) (1 : Fin 2)]
    let A : (Fin 2 → ℚ_[3]) →L[ℚ_[3]] (Fin 2 → ℚ_[3]) := ContinuousLinearMap.pi
      ![(2 : ℚ_[3]) • ContinuousLinearMap.proj (R := ℚ_[3]) (0 : Fin 2),
        (4 : ℚ_[3]) • ContinuousLinearMap.proj (R := ℚ_[3]) (1 : Fin 2)]
    ∃ (hact : IsGroupActionOn d U) (hrep : IsDieudonneRep d) (hnz : IsNonvanishingOn d U),
      HasAutomorphyTransformation d U ∧
      IsRegularCMStabilizer d U padic3UnitTwo 0 (hnz 0 (zero_mem_openUnitPolydisc ℚ_[3] 2)) L A ∧
      (∀ (g : ℤ_[3]ˣ) (u : Fin 2 → ℚ_[3]) (hu : u ∈ U),
        periodMap d (d.actSpace g u) (hnz _ (hact.1 g u hu)) =
          projectiveDieudonneAction d hrep g (periodMap d u (hnz u hu))) ∧
      Function.Bijective
        (projectiveDifferential (hnz 0 (zero_mem_openUnitPolydisc ℚ_[3] 2)) L) := by
  intro d U L A
  have hact : IsGroupActionOn d U := ⟨fun g u hu i ↦ by
    have hg := norm_padicInt_unit g; fin_cases i
    · simpa [d, heightThreePadic3PeriodDatum, norm_mul, hg] using hu 0
    · simpa [d, heightThreePadic3PeriodDatum, norm_mul, norm_pow, hg] using hu 1,
    fun u _ ↦ by ext i; fin_cases i <;> simp [d, heightThreePadic3PeriodDatum], fun g₁ g₂ u _ ↦ by
      ext i; fin_cases i <;> simp [d, heightThreePadic3PeriodDatum, mul_pow, mul_assoc]⟩
  have hrep : IsDieudonneRep d := ⟨by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d, heightThreePadic3PeriodDatum], fun g₁ g₂ ↦ by
      simp only [d, heightThreePadic3PeriodDatum, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> simp [mul_pow]⟩
  have hnz : IsNonvanishingOn d U := fun u _ h0 ↦ by
    have := congrFun h0 0; simp [d, heightThreePadic3PeriodDatum] at this
  have haut : HasAutomorphyTransformation d U := fun g u _ ↦ by
    have hg_ne : (g.val : ℚ_[3]) ≠ 0 := fun h0 ↦ by
      have := norm_padicInt_unit g; rw [h0, norm_zero] at this; norm_num at this
    refine ⟨inv_ne_zero hg_ne, ?_⟩
    ext i; fin_cases i <;>
      simp [d, heightThreePadic3PeriodDatum, Matrix.mulVec_diagonal, hg_ne] <;> field_simp [hg_ne]
  have hL : HasFDerivAt d.periodLift L 0 := by
    rw [show d.periodLift = fun u ↦ ![1, 0, 0] + L u from
      funext fun u ↦ by ext i; fin_cases i <;> simp [d, heightThreePadic3PeriodDatum, L]]
    have h := (hasFDerivAt_const (![1, 0, 0] : Fin 3 → ℚ_[3]) (0 : Fin 2 → ℚ_[3])).add
      (L.hasFDerivAt (x := 0)); rwa [zero_add] at h
  have hA : HasFDerivAt (d.actSpace padic3UnitTwo) A 0 := by
    rw [show d.actSpace padic3UnitTwo = fun u ↦ A u from funext fun u ↦ by
      ext i; fin_cases i <;>
        simp [d, heightThreePadic3PeriodDatum, A, padic3UnitTwo_coe]; norm_num]
    exact A.hasFDerivAt
  have hv := hnz 0 (zero_mem_openUnitPolydisc ℚ_[3] 2)
  have hcm : IsRegularCMStabilizer d U padic3UnitTwo 0 hv L A := by
    refine ⟨zero_mem_openUnitPolydisc ℚ_[3] 2,
      by ext i; fin_cases i <;> simp [d, heightThreePadic3PeriodDatum],
      hL, hA, ⟨0, hasFDerivAt_const _ 0⟩, ![(2 : ℚ_[3]), 4], ![Pi.single 0 1, Pi.single 1 1],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      fun i ↦ by fin_cases i <;> (ext j; fin_cases j <;> simp [A]), fun i h0 ↦ ?_⟩
    obtain ⟨c, hc⟩ := (projDiff_eq_zero_iff hv L _).mp h0
    have hc0 : c = 0 := by
      fin_cases i <;> (simpa [d, heightThreePadic3PeriodDatum, L] using congrFun hc 0)
    fin_cases i
    · have := congrFun hc 1; simp [d, heightThreePadic3PeriodDatum, L, hc0] at this
    · have := congrFun hc 2; simp [d, heightThreePadic3PeriodDatum, L, hc0] at this
  exact ⟨hact, hrep, hnz, haut, hcm,
    fun g u hu ↦ grossHopkins_periodMap_divisionAlgebra_equivariant d hact hrep hnz haut g hu,
    grossHopkins_differential_isom_at_cm (isOpen_openUnitPolydisc 2) haut hv hcm⟩

/-- **Drop-one sharpness (automorphy transformation)**: dropping `HasAutomorphyTransformation`
allows a valid datum whose `periodMap` fails $D^\times$-equivariance. -/
theorem not_periodMap_equivariant_without_automorphy :
    ∃ (d : GrossHopkinsPeriodDatum ℚ_[3] ℚ_[3] 2) (hrep : IsDieudonneRep d)
      (hnz : IsNonvanishingOn d Set.univ),
      IsGroupActionOn d Set.univ ∧ ¬ HasAutomorphyTransformation d Set.univ ∧
      ∃ (g : ℚ_[3]ˣ) (u : Fin 1 → ℚ_[3]),
        periodMap d (d.actSpace g u) (hnz _ trivial) ≠
          projectiveDieudonneAction d hrep g (periodMap d u (hnz u trivial)) := by
  let d : GrossHopkinsPeriodDatum ℚ_[3] ℚ_[3] 2 :=
    { actSpace := fun _ u ↦ u, dieudonneRep := fun g ↦ ![![1, 0], ![0, g.val]]
      periodLift := fun _ ↦ ![1, 1], automorphyFactor := fun _ _ ↦ 1 }
  have hact : IsGroupActionOn d Set.univ := ⟨fun _ _ _ ↦ trivial, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have hrep : IsDieudonneRep d := ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [d],
    fun a b ↦ by ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [d])⟩
  have hnz : IsNonvanishingOn d Set.univ := fun _ _ h ↦ by have := congrFun h 0; simp [d] at this
  let g2 : ℚ_[3]ˣ := Units.mk0 2 (by norm_num)
  have hne : periodMap d (d.actSpace g2 0) (hnz _ trivial) ≠
      projectiveDieudonneAction d hrep g2 (periodMap d 0 (hnz 0 trivial)) := by
    intro h; unfold periodMap projectiveDieudonneAction at h
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff] at h; obtain ⟨a, ha⟩ := h
    have h0 : (a : ℚ_[3]) = 1 := by
      simpa [d, g2, Matrix.mulVec, dotProduct, Units.smul_def] using congrFun ha 0
    have h1 : (a : ℚ_[3]) * 2 = 1 := by
      simpa [d, g2, Matrix.mulVec, dotProduct, Units.smul_def] using congrFun ha 1
    rw [h0, one_mul] at h1; norm_num at h1
  refine ⟨d, hrep, hnz, hact, fun haut ↦ hne ?_, g2, 0, hne⟩
  exact grossHopkins_periodMap_divisionAlgebra_equivariant d hact hrep hnz haut g2 trivial

/-- **Drop-one sharpness (distinct CM eigenvalues)**: at height `h = 3` over `ℚ_[3]` on
`openUnitPolydisc ℚ_[3] 2`, there exists a valid period datum satisfying all four datum predicates,
fixed-point differentiability, a linearly independent eigenbasis `w` of `A`, and nonvanishing
`projectiveDifferential hv L (w i) ≠ 0`, dropping only `Function.Injective μ` (repeated eigenvalue
`2 = 2`), whose projective differential fails to be bijective. -/
theorem not_differential_isom_with_repeated_cm_eigenvalues :
    ∃ (d : GrossHopkinsPeriodDatum ℚ_[3] ℤ_[3] 3) (hv : d.periodLift 0 ≠ 0)
      (L : (Fin 2 → ℚ_[3]) →L[ℚ_[3]] (Fin 3 → ℚ_[3]))
      (A : (Fin 2 → ℚ_[3]) →L[ℚ_[3]] (Fin 2 → ℚ_[3]))
      (μ : Fin 2 → ℚ_[3]) (w : Fin 2 → (Fin 2 → ℚ_[3])),
      IsGroupActionOn d (openUnitPolydisc ℚ_[3] 2) ∧ IsDieudonneRep d ∧
      IsNonvanishingOn d (openUnitPolydisc ℚ_[3] 2) ∧
      HasAutomorphyTransformation d (openUnitPolydisc ℚ_[3] 2) ∧
      (0 : Fin 2 → ℚ_[3]) ∈ openUnitPolydisc ℚ_[3] 2 ∧ d.actSpace padic3UnitTwo 0 = 0 ∧
      HasFDerivAt d.periodLift L 0 ∧ HasFDerivAt (d.actSpace padic3UnitTwo) A 0 ∧
      (∃ j' : (Fin 2 → ℚ_[3]) →L[ℚ_[3]] ℚ_[3],
        HasFDerivAt (d.automorphyFactor padic3UnitTwo) j' 0) ∧
      LinearIndependent ℚ_[3] w ∧
      (∀ i : Fin 2, A (w i) = μ i • w i) ∧ (∀ i : Fin 2, projectiveDifferential hv L (w i) ≠ 0) ∧
      ¬ Function.Injective μ ∧ ¬ Function.Bijective (projectiveDifferential hv L) := by
  let d : GrossHopkinsPeriodDatum ℚ_[3] ℤ_[3] 3 :=
    { actSpace := fun g u ↦ ![(g.val : ℚ_[3]) * u 0, (g.val : ℚ_[3]) * u 1]
      dieudonneRep := fun g ↦ Matrix.diagonal ![1, (g.val : ℚ_[3]), (g.val : ℚ_[3])]
      periodLift := fun u ↦ ![1, u 0 + u 1, 0], automorphyFactor := fun _ _ ↦ 1 }
  let L : (Fin 2 → ℚ_[3]) →L[ℚ_[3]] (Fin 3 → ℚ_[3]) := ContinuousLinearMap.pi
    ![0, ContinuousLinearMap.proj (R := ℚ_[3]) (φ := fun _ : Fin 2 ↦ ℚ_[3]) 0 +
      ContinuousLinearMap.proj (R := ℚ_[3]) (φ := fun _ : Fin 2 ↦ ℚ_[3]) 1, 0]
  let A : (Fin 2 → ℚ_[3]) →L[ℚ_[3]] (Fin 2 → ℚ_[3]) := (2 : ℚ_[3]) • ContinuousLinearMap.id ℚ_[3] _
  have hv : d.periodLift 0 ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [d] at this
  refine ⟨d, hv, L, A, ![(2 : ℚ_[3]), 2], ![Pi.single 0 1, Pi.single 1 1], ?_, ?_, ?_, ?_,
    zero_mem_openUnitPolydisc ℚ_[3] 2, by ext i; fin_cases i <;> simp [d], ?_, ?_,
    ⟨0, hasFDerivAt_const 1 0⟩, ?_, fun i ↦ by fin_cases i <;> simp [A], ?_, ?_, ?_⟩
  · exact ⟨fun g u hu i ↦ by
      have hg := norm_padicInt_unit g; fin_cases i <;> simpa [d, norm_mul, hg] using hu _,
      fun u _ ↦ by ext i; fin_cases i <;> simp [d],
      fun g₁ g₂ u _ ↦ by ext i; fin_cases i <;> simp [d, mul_assoc]⟩
  · exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [d], fun g₁ g₂ ↦ by
      simp only [d, Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp⟩
  · exact fun u _ h0 ↦ by have := congrFun h0 0; simp [d] at this
  · exact fun g u _ ↦ ⟨one_ne_zero, by
      ext i; fin_cases i <;> simp [d, Matrix.mulVec_diagonal, mul_add]⟩
  · rw [show d.periodLift = fun u ↦ ![1, 0, 0] + L u from
      funext fun u ↦ by ext i; fin_cases i <;> simp [d, L]]
    have h := (hasFDerivAt_const (![1, 0, 0] : Fin 3 → ℚ_[3]) (0 : Fin 2 → ℚ_[3])).add
      (L.hasFDerivAt (x := 0)); rwa [zero_add] at h
  · rw [show d.actSpace padic3UnitTwo = fun u ↦ A u from funext fun u ↦ by
      ext i; fin_cases i <;> simp [d, A, padic3UnitTwo_coe]]
    exact A.hasFDerivAt
  · refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    fin_cases i
    · simpa [Fin.sum_univ_two] using congrFun hc 0
    · simpa [Fin.sum_univ_two] using congrFun hc 1
  · intro i h0; obtain ⟨c, hc⟩ := (projDiff_eq_zero_iff hv L _).mp h0
    have hc0 : c = 0 := by fin_cases i <;> (simpa [d, L] using congrFun hc 0)
    have hc1 : (0 : ℚ_[3]) = 1 := by fin_cases i <;> (simpa [d, L, hc0] using congrFun hc 1)
    norm_num at hc1
  · exact fun hinj ↦
      Fin.zero_ne_one (hinj (show (![(2 : ℚ_[3]), 2] : Fin 2 → ℚ_[3]) 0 = ![2, 2] 1 by simp))
  · intro hbij
    have hker : projectiveDifferential hv L (![1, -1] : Fin 2 → ℚ_[3]) =
        projectiveDifferential hv L 0 := by
      rw [map_zero, projDiff_eq_zero_iff]
      exact ⟨0, by ext i; fin_cases i <;> simp [L]⟩
    have := congrFun (hbij.1 hker) 0; norm_num at this

/-- Exact blowup of height-`2` Gross–Hopkins approximants at the polydisc boundary `u = 1`. -/
theorem norm_grossHopkinsApprox_heightTwo_boundary_one {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
    (k : ℕ) :
    ‖grossHopkinsApprox p 2 k (fun _ : Fin 1 ↦ (1 : K)) 0‖ = (p : ℝ) ^ k ∧
    ‖grossHopkinsApprox p 2 k (fun _ : Fin 1 ↦ (1 : K)) 1‖ = (p : ℝ) ^ (k + 1) := by
  let c : Fin 1 → K := fun _ ↦ 1; let v := ltDeformationGen 2 c
  let a m := grossHopkinsApprox p 2 m c
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have : CharZero K := Algebra.charZero_of_charZero ℚ K
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsum1 : ∀ f : Fin (2 - 1) → K, (∑ j, f j) = f 0 := fun f ↦ Fin.sum_univ_one (f := f)
  induction k with
  | zero =>
    refine ⟨by simp [grossHopkinsApprox], ?_⟩
    simp only [grossHopkinsApprox, pow_zero, zero_mul, Fin.val_one, zero_add, one_mul,
      ltLogCoeff_one]
    rw [ltDeformationGen_of_lt _ (by omega) (by omega), Algebra.smul_def, mul_one, map_inv₀,
      map_natCast, norm_inv, norm_prime_cast, inv_inv, pow_one]
  | succ k ihk =>
    have hstep0 := grossHopkinsApprox_succ_sub (K := K) p (by omega : 1 ≤ 2) k c 0
    rw [hsum1] at hstep0
    simp only [c, Fin.val_zero, zero_add, add_zero, one_pow, mul_one] at hstep0
    rw [show (k + 1) * 2 - 1 = k * 2 + 1 by omega] at hstep0
    have hna : ‖a (k + 1) 0‖ = (p : ℝ) ^ (k + 1) := by
      rw [show a (k + 1) 0 = a k 0 + a k 1 by
        simp only [a, grossHopkinsApprox] at hstep0 ⊢; linear_combination hstep0,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [ihk.1, ihk.2]; exact ne_of_lt (pow_lt_pow_right₀ hp_gt1 (Nat.lt_succ_self k))),
        ihk.1, ihk.2, max_eq_right (pow_le_pow_right₀ hp_gt1.le (Nat.le_succ k))]
    have hstep1 := grossHopkinsApprox_succ_sub (K := K) p (by omega : 1 ≤ 2) k c 1
    rw [hsum1] at hstep1
    simp only [c, Fin.val_zero, Fin.val_one, zero_add, one_pow, mul_one,
      Nat.add_sub_cancel] at hstep1
    have hnb_t : ‖(p : K)⁻¹ * a (k + 1) 0‖ = (p : ℝ) ^ (k + 2) := by
      rw [norm_mul, norm_inv, norm_prime_cast, inv_inv, hna]; ring
    refine ⟨hna, ?_⟩; change ‖a (k + 1) 1‖ = _
    rw [show a (k + 1) 1 = a k 1 + (p : K)⁻¹ * a (k + 1) 0 by
      simp only [a, grossHopkinsApprox] at hstep1 ⊢
      have hterm : (p : K)⁻¹ * ((p : K) ^ (k + 1) * ltLogCoeff p v ((k + 1) * 2 + (0 : Fin 2).val))
          = (p : K) ^ k * ltLogCoeff p v ((k + 1) * 2) := by
        simp only [Fin.val_zero, add_zero]
        rw [pow_succ', ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
      rw [hterm]; linear_combination hstep1,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [ihk.2, hnb_t]; exact ne_of_lt (pow_lt_pow_right₀ hp_gt1 (Nat.lt_succ_self _))),
      ihk.2, hnb_t, max_eq_right (pow_le_pow_right₀ hp_gt1.le (Nat.le_succ _))]

/-- **Drop-one sharpness (polydisc boundary `‖u‖ = 1`)**: the height-`2` Gross–Hopkins period
sequence diverges at `u = 1`, proving sharpness of `openUnitPolydisc K 1`. -/
theorem not_convergent_grossHopkinsApprox_at_boundary_one {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K] :
    ¬ ∃ L : Fin 2 → K, Filter.Tendsto (fun k ↦ grossHopkinsApprox p 2 k (fun _ : Fin 1 ↦ (1 : K)))
        Filter.atTop (𝓝 L) := by
  rintro ⟨L, hL⟩; have h0 := (tendsto_pi_nhds.mp hL 0).norm
  rw [show (fun k ↦ ‖grossHopkinsApprox p 2 k (fun _ : Fin 1 ↦ (1 : K)) 0‖) = fun k ↦ (p : ℝ) ^ k
    from funext fun k ↦
      (norm_grossHopkinsApprox_heightTwo_boundary_one (K := K) (p := p) k).1] at h0
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.out.one_lt)) ‖L 0‖ h0
end GroundEvaluationsAndSharpness
end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion
end
