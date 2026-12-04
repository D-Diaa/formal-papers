/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import
  PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.SiuMoriwakiPairing
public import
  PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.MoriwakiSmallSections
public import
  PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.PositiveIntersectionProduct
public import
  PaperLib.AlgebraicGeometry.Arithmetic.ArithmeticHodgeHilbertSamuel.ArakelovHilbertSamuel
public import
  Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.AlgebraicGeometry.Arakelov.AmpleAsymptotics.StirlingHarmonic

/-!
# Birational Invariance, Chern–Weil Degree, and Bost–Gillet–Soulé Hyperplane Formulas

Standalone core for Bost–Gillet–Soulé (1994, §3.2 & §4.1) and Philippon (1986, 1991) under
standard Lean axioms: (1) birational invariance of top arithmetic degree, exceptional-divisor
vanishing, and positive-volume invariance; (2) Chern–Weil geometric degree identity, $dd^c$-metric
invariance, Fubini–Study determinant $(1 + \|z\|^2)^{-(n + 1)}$, and normalization on
$\mathbb{P}^n(\mathbb{C})$; (3) BGS hyperplane-section arithmetic degree formula, exact
$2n$-dimensional Fubini–Study Green integral $\sigma_n = \frac{1}{2} H_n$, Beta/Stiefel
log-integrals, and Mahler comparison bounds; (4) `0`-binder ground realizations and sharpness.
-/

public section

open Filter MeasureTheory Module Set Submodule Topology
open AlgebraicGeometry.Arakelov AlgebraicGeometry.Arakelov.AmpleAsymptotics
open PaperLib.AlgebraicGeometry.Arakelov
open scoped BigOperators ENNReal Matrix Nat Pointwise

namespace PaperLib.AlgebraicGeometry.Arithmetic.Arakelov

/-! ### Section 1: Birational Invariance of Top Arithmetic Degree -/
section BirationalInvariance
variable {d : ℕ} {P PK P' PK' : Type*}
variable [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]
variable [AddCommGroup P'] [Module ℝ P'] [AddCommGroup PK'] [Module ℝ PK']

/-- Proper birational arithmetic morphism `(pullback, pushforward)` between pairings `BX'` and
`BX`: an adjoint projection pair with `pushforward ∘ pullback = id`. -/
def IsBirationalArithMorphism
    (BX' : (Fin (d + 1) → P') →ₘₗ[ℝ] ℝ) (BX : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ)
    (pullback : P →ₗ[ℝ] P') (pushforward : P' →ₗ[ℝ] P) : Prop :=
  IsAdjointProjectionPair BX' BX pullback pushforward ∧ pushforward.comp pullback = LinearMap.id
/-- Characterization of `IsBirationalArithMorphism`. -/
theorem isBirationalArithMorphism_iff
    (BX' : (Fin (d + 1) → P') →ₘₗ[ℝ] ℝ) (BX : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ)
    (pullback : P →ₗ[ℝ] P') (pushforward : P' →ₗ[ℝ] P) :
    IsBirationalArithMorphism BX' BX pullback pushforward ↔
      IsAdjointProjectionPair BX' BX pullback pushforward ∧
        pushforward.comp pullback = LinearMap.id := Iff.rfl
/-- Subspace of `pushforward`-exceptional divisor classes $\ker(\pi_*)$. -/
@[expose] def exceptionalDivisorSubspace (pushforward : P' →ₗ[ℝ] P) : Submodule ℝ P' :=
  LinearMap.ker pushforward
/-- Membership in `exceptionalDivisorSubspace pushforward` is equivalent to `pushforward E = 0`. -/
@[simp] theorem mem_exceptionalDivisorSubspace_iff (pushforward : P' →ₗ[ℝ] P) (E : P') :
    E ∈ exceptionalDivisorSubspace pushforward ↔ pushforward E = 0 := Iff.rfl
/-- Every proper birational arithmetic morphism satisfies the degree-`1` projection formula. -/
theorem IsBirationalArithMorphism.toProjectionFormula
    {BX' : (Fin (d + 1) → P') →ₘₗ[ℝ] ℝ} {BX : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
    {pullback : P →ₗ[ℝ] P'} {pushforward : P' →ₗ[ℝ] P}
    (hbir : IsBirationalArithMorphism BX' BX pullback pushforward) :
    IsArithmeticProjectionFormula BX' BX pullback 1 :=
  isArithmeticProjectionFormula_iff.mpr fun T ↦ by
    have hcons : pullback ∘ T = Fin.cons (pullback (T 0)) (pullback ∘ Fin.tail T) := by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    have hpp : pushforward (pullback (T 0)) = T 0 := LinearMap.congr_fun hbir.2 (T 0)
    rw [hcons, isAdjointProjectionPair_iff.mp hbir.1, hpp, one_mul]
    congr 1; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
section Pairings
variable {BX : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} {BKX : (Fin d → PK) →ₘₗ[ℝ] ℝ}
variable {resX : P →ₗ[ℝ] PK} {constTwistX : ℝ →ₗ[ℝ] P}
variable {BX' : (Fin (d + 1) → P') →ₘₗ[ℝ] ℝ} {BKX' : (Fin d → PK') →ₘₗ[ℝ] ℝ}
variable {resX' : P' →ₗ[ℝ] PK'} {constTwistX' : ℝ →ₗ[ℝ] P'}
/-- **Birational Invariance of Top Arithmetic Self-Intersection Degree**: under a proper
birational morphism preserving constant-metric twists, top self-intersection, all mixed pullback
pairings, generic-fiber degree, constant-metric twists, and nef nonnegativity are preserved. -/
theorem birational_arithmetic_degree_eq
    (hX : IsArithmeticPairing d BX BKX resX constTwistX)
    (hX' : IsArithmeticPairing d BX' BKX' resX' constTwistX')
    {pullback : P →ₗ[ℝ] P'} {pushforward : P' →ₗ[ℝ] P}
    (hbir : IsBirationalArithMorphism BX' BX pullback pushforward)
    (htwist : ∀ c : ℝ, pushforward (constTwistX' c) = constTwistX c) (L : P) (c : ℝ) :
    BX'.evalDiag (pullback L) = BX.evalDiag L ∧
      (∀ T : Fin (d + 1) → P, BX' (pullback ∘ T) = BX T) ∧
      BKX'.evalDiag (resX' (pullback L)) = BKX.evalDiag (resX L) ∧
      BX'.evalDiag (pullback L + constTwistX' c) = BX.evalDiag (L + constTwistX c) ∧
      (∀ (S : ConvexCone ℝ P), IsArithNefCone d BX BKX resX constTwistX S →
        L ∈ S → 0 ≤ BX'.evalDiag (pullback L)) := by
  have hproj := hbir.toProjectionFormula
  have htop : BX'.evalDiag (pullback L) = BX.evalDiag L := by
    simpa [one_mul] using hproj.evalDiag L
  have hgen : BKX'.evalDiag (resX' (pullback L)) = BKX.evalDiag (resX L) := by
    simpa [Function.comp_def, one_mul] using hbir.1.generic_pairing_pullback (deg := (1 : ℝ))
      hX' hX (fun r ↦ by simpa [one_mul] using htwist r) (fun _ : Fin d ↦ L)
  refine ⟨htop, fun T ↦ by simpa [one_mul] using isArithmeticProjectionFormula_iff.mp hproj T,
    hgen, by rw [evalDiag_add_constTwist hX', evalDiag_add_constTwist hX, htop, hgen],
    fun S hS hL ↦ htop.symm ▸ evalDiag_nonneg_of_mem_arithNefCone hS hL⟩
end Pairings
/-- **Exceptional-Divisor Intersection and First-Variation Vanishing**: for a symmetric pairing
`BX'`, any class `E ∈ exceptionalDivisorSubspace pushforward` pairs to zero against `d`
pulled-back classes in any slot, and the derivative of `t ↦ BX'.evalDiag (pullback L + t • E)`
at `0` vanishes. -/
theorem birational_exceptional_vanishing_and_deriv
    {BX : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} {BX' : (Fin (d + 1) → P') →ₘₗ[ℝ] ℝ}
    (hsym' : BX'.IsSymmetric)
    {pullback : P →ₗ[ℝ] P'} {pushforward : P' →ₗ[ℝ] P}
    (hbir : IsBirationalArithMorphism BX' BX pullback pushforward)
    {E : P'} (hE : E ∈ exceptionalDivisorSubspace pushforward) (L : P) :
    (∀ T : Fin d → P, BX' (Fin.cons E (pullback ∘ T)) = 0) ∧
      (∀ (M : Fin (d + 1) → P) (j : Fin (d + 1)),
        BX' (Function.update (pullback ∘ M) j E) = 0) ∧
      HasDerivAt (fun t : ℝ ↦ BX'.evalDiag (pullback L + t • E)) 0 0 ∧
      deriv (fun t : ℝ ↦ BX'.evalDiag (pullback L + t • E)) 0 = 0 := by
  have hcons0 : ∀ T : Fin d → P, BX' (Fin.cons E (pullback ∘ T)) = 0 := fun T ↦ by
    rw [isAdjointProjectionPair_iff.mp hbir.1,
      (mem_exceptionalDivisorSubspace_iff pushforward E).mp hE]
    exact BX.map_coord_zero (0 : Fin (d + 1)) (by simp)
  have hderiv : HasDerivAt (fun t : ℝ ↦ BX'.evalDiag (pullback L + t • E)) 0 0 := by
    have h0 : BX' (Fin.cons E (fun _ : Fin d ↦ pullback L)) = 0 := hcons0 fun _ ↦ L
    simpa [h0] using hasDerivAt_evalDiag_ray hsym' (pullback L) E
  exact ⟨hcons0, fun M j ↦ by
      rw [apply_update_eq_cons_of_isSymmetric hsym' (pullback ∘ M) j E]
      exact hcons0 fun i ↦ M (j.succAbove i), hderiv, hderiv.deriv⟩
/-- **Orthogonal Exceptional-Divisor Splitting in an Arithmetic Chow Ring**: if
`f : R →ₐ[ℝ] R'` preserves `arithDeg` and `f L * E = 0`, then `(f L + E)^n` splits additively
and equals `L^n` whenever `arithVol arithDeg' n E = 0`. -/
theorem birational_exceptional_ortho_selfIntersection_eq
    {R R' : Type*} [CommRing R] [Algebra ℝ R] [CommRing R'] [Algebra ℝ R']
    {arithDeg : R →ₗ[ℝ] ℝ} {arithDeg' : R' →ₗ[ℝ] ℝ}
    (f : R →ₐ[ℝ] R') (hdeg : ∀ x : R, arithDeg' (f x) = arithDeg x)
    {n : ℕ} (hn : 1 ≤ n) {L : R} {E : R'} (horth : f L * E = 0) :
    arithVol arithDeg' n (f L + E) = arithVol arithDeg n L + arithVol arithDeg' n E ∧
      (arithVol arithDeg' n E = 0 → arithVol arithDeg' n (f L + E) = arithVol arithDeg n L) := by
  have hsplit : arithVol arithDeg' n (f L + E) =
      arithVol arithDeg n L + arithVol arithDeg' n E := by
    rw [arithVol_add_of_mul_eq_zero arithDeg' horth hn, arithVol_def, ← map_pow f, hdeg,
      ← arithVol_def]
  exact ⟨hsplit, fun hE0 ↦ by rw [hsplit, hE0, add_zero]⟩
/-- **Common-Resolution Birational Invariance & Hilbert–Samuel Volume Invariance**: two models
dominated by a common proper birational model with `pull₁ L₁ = pull₂ L₂` have equal top
arithmetic self-intersections and equal Hilbert–Samuel arithmetic volumes. -/
theorem birational_common_resolution_degree_eq
    {P₁ P₂ W : Type*} [AddCommGroup P₁] [Module ℝ P₁]
    [AddCommGroup P₂] [Module ℝ P₂] [AddCommGroup W] [Module ℝ W]
    {BX₁ : (Fin (d + 1) → P₁) →ₘₗ[ℝ] ℝ}
    {BX₂ : (Fin (d + 1) → P₂) →ₘₗ[ℝ] ℝ}
    {BW : (Fin (d + 1) → W) →ₘₗ[ℝ] ℝ}
    {pull₁ : P₁ →ₗ[ℝ] W} {push₁ : W →ₗ[ℝ] P₁}
    {pull₂ : P₂ →ₗ[ℝ] W} {push₂ : W →ₗ[ℝ] P₂}
    (hbir₁ : IsBirationalArithMorphism BW BX₁ pull₁ push₁)
    (hbir₂ : IsBirationalArithMorphism BW BX₂ pull₂ push₂)
    {L₁ : P₁} {L₂ : P₂} (heq : pull₁ L₁ = pull₂ L₂) :
    BX₁.evalDiag L₁ = BX₂.evalDiag L₂ ∧
      (∀ (r₁ r₂ : ℕ → ℕ)
        (Λ₁ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r₁ m))))
        (Λ₂ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r₂ m))))
        [∀ m, DiscreteTopology (Λ₁ m)] [∀ m, IsZLattice ℝ (Λ₁ m)]
        [∀ m, DiscreteTopology (Λ₂ m)] [∀ m, IsZLattice ℝ (Λ₂ m)]
        (K₁ : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r₁ m))))
        (K₂ : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r₂ m)))),
        HasArithHilbertSamuelAt d BX₁ L₁ r₁ Λ₁ K₁ →
        HasArithHilbertSamuelAt d BX₂ L₂ r₂ Λ₂ K₂ →
        arithVolume d (fun m ↦ h0Hat (Λ₁ m) (K₁ m)) =
          arithVolume d (fun m ↦ h0Hat (Λ₂ m) (K₂ m))) := by
  have hdeg : BX₁.evalDiag L₁ = BX₂.evalDiag L₂ := by
    rw [← (by simpa [one_mul] using hbir₁.toProjectionFormula.evalDiag L₁ :
          BW.evalDiag (pull₁ L₁) = BX₁.evalDiag L₁), heq,
      (by simpa [one_mul] using hbir₂.toProjectionFormula.evalDiag L₂ :
        BW.evalDiag (pull₂ L₂) = BX₂.evalDiag L₂)]
  exact ⟨hdeg, fun _ _ _ _ _ _ _ _ _ _ h1 h2 ↦ by
    rw [arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt h1,
      arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt h2, hdeg]⟩
/-- **Birational Invariance of Chen's Positive Arithmetic Volume** on `ArithIntersectionCone`. -/
theorem birational_positive_volume_eq {n : ℕ} {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (S : ArithIntersectionCone n E) (S' : ArithIntersectionCone n E')
    (pullback : E →ₗ[ℝ] E') (pushforward : E' →ₗ[ℝ] E)
    (hpull_nef : ∀ {A : E}, A ∈ S.nefCone → pullback A ∈ S'.nefCone)
    (hpull_eff : ∀ {D : E}, D ∈ S.effCone → pullback D ∈ S'.effCone)
    (hpull_self : ∀ A : E, S'.selfInter (pullback A) = S.selfInter A)
    (hpush_nef : ∀ {A' : E'}, A' ∈ S'.nefCone → pushforward A' ∈ S.nefCone)
    (hpush_eff : ∀ {D' : E'}, D' ∈ S'.effCone → pushforward D' ∈ S.effCone)
    (hpush_pull : pushforward.comp pullback = LinearMap.id)
    (hpush_le : ∀ {A' : E'}, A' ∈ S'.nefCone →
      S'.selfInter A' ≤ S.selfInter (pushforward A')) (L : E) :
    S'.arakelovVol (pullback L) = S.arakelovVol L := by
  have hpp : pushforward (pullback L) = L := LinearMap.congr_fun hpush_pull L
  have hpush_le' : ∀ {A' : E'}, S'.EffLe A' (pullback L) → S.EffLe (pushforward A') L :=
    fun {A'} h ↦ (S.effLe_iff _ _).mpr <|
      (show L - pushforward A' = pushforward (pullback L - A') by rw [map_sub, hpp]) ▸
        hpush_eff ((S'.effLe_iff _ _).mp h)
  have hpull_le' : ∀ {A : E}, S.EffLe A L → S'.EffLe (pullback A) (pullback L) := fun h ↦
    (S'.effLe_iff _ _).mpr <| (map_sub pullback L _).symm ▸ hpull_eff ((S.effLe_iff _ _).mp h)
  rw [S'.arakelovVol_eq_sSup, S.arakelovVol_eq_sSup]
  set T : Set ℝ := {r : ℝ | ∃ A ∈ S.nefCone, S.EffLe A L ∧ r = S.selfInter A}
  set T' : Set ℝ :=
    {r : ℝ | ∃ A' ∈ S'.nefCone, S'.EffLe A' (pullback L) ∧ r = S'.selfInter A'}
  by_cases hL : S.HasNefMinorant L
  · rcases (S.hasNefMinorant_iff L).mp hL with ⟨A₀, hA₀, hA₀L⟩
    obtain ⟨B, hB, hLB⟩ := S.exists_nef_ge L
    have hmono : ∀ {A : E}, A ∈ S.nefCone → S.EffLe A L → S.selfInter A ≤ S.selfInter B :=
      fun hA hAL ↦ by
        rw [S.selfInter_apply, S.selfInter_apply]
        exact S.inter_mono (fun _ ↦ hA) (fun _ ↦ hB) (fun _ ↦ S.effLe_trans hAL hLB)
    have hbdd : BddAbove T :=
      ⟨S.selfInter B, fun _ ⟨_, hA, hAL, hr⟩ ↦ hr ▸ hmono hA hAL⟩
    have hbdd' : BddAbove T' := ⟨S.selfInter B, fun _ ⟨_, hA', hA'L, hr⟩ ↦
      hr ▸ (hpush_le hA').trans (hmono (hpush_nef hA') (hpush_le' hA'L))⟩
    refine le_antisymm
      (csSup_le ⟨_, pullback A₀, hpull_nef hA₀, hpull_le' hA₀L, rfl⟩ ?_)
      (csSup_le ⟨_, A₀, hA₀, hA₀L, rfl⟩ ?_)
    · rintro _ ⟨A', hA', hA'L, rfl⟩
      exact (hpush_le hA').trans (le_csSup hbdd ⟨_, hpush_nef hA', hpush_le' hA'L, rfl⟩)
    · rintro _ ⟨A, hA, hAL, rfl⟩; rw [← hpull_self A]
      exact le_csSup hbdd' ⟨_, hpull_nef hA, hpull_le' hAL, rfl⟩
  · have h1 : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨A, hA, hAL, _⟩ ↦
      hL ((S.hasNefMinorant_iff L).mpr ⟨A, hA, hAL⟩)
    have h2 : T' = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨A', hA', hA'L, _⟩ ↦
      hL ((S.hasNefMinorant_iff L).mpr ⟨_, hpush_nef hA', hpush_le' hA'L⟩)
    rw [h1, h2]
end BirationalInvariance

/-! ### Section 2: Chern–Weil Geometric Degree Identity and Fubini–Study Normalization -/
section ChernWeilAndFubiniStudy

/-- Complex Fubini–Study Kähler metric / curvature Hermitian matrix on $\mathbb{C}^n$. -/
@[expose] noncomputable def fubiniStudyMetricMatrix (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k : Fin n ↦
    ((1 + (‖z‖ ^ 2 : ℝ) : ℂ) * (if j = k then (1 : ℂ) else 0) - star (z j) * z k) /
      ((1 + (‖z‖ ^ 2 : ℝ) : ℂ) ^ 2)
/-- Entry evaluation of `fubiniStudyMetricMatrix`. -/
@[simp] theorem fubiniStudyMetricMatrix_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n))
    (j k : Fin n) :
    fubiniStudyMetricMatrix n z j k =
      ((1 + (‖z‖ ^ 2 : ℝ) : ℂ) * (if j = k then (1 : ℂ) else 0) - star (z j) * z k) /
        ((1 + (‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) := rfl
/-- **Exact Fubini–Study Hermitian Curvature Determinant** via the Matrix Determinant Lemma:
$\det g_{\mathrm{FS}}(z) = (1 + \|z\|^2)^{-(n + 1)}$. -/
theorem det_fubiniStudyMetricMatrix (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    (fubiniStudyMetricMatrix n z).det = ((1 + (‖z‖ ^ 2 : ℝ) : ℂ) ^ (n + 1))⁻¹ := by
  set c : ℂ := ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)
  have hc_eq : (1 + (‖z‖ ^ 2 : ℝ) : ℂ) = c := by simp [c]
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let u : Fin n → ℂ := fun j ↦ -(c⁻¹) * star (z j); let v : Fin n → ℂ := fun k ↦ z k
  have hmat : fubiniStudyMetricMatrix n z = c⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℂ) +
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext j k
    simp only [fubiniStudyMetricMatrix_apply, hc_eq, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Fintype.sum_unique, smul_eq_mul, u, v]
    split_ifs <;> field_simp [hc_ne] <;> ring
  have hdot : v ⬝ᵥ u = -(c⁻¹) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin n, z i * star (z i) := by
      rw [EuclideanSpace.norm_sq_eq]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
    simp only [dotProduct, u, v, hnorm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) u v, hdot, hc_eq,
    show (1 : ℂ) + -(c⁻¹) * ((‖z‖ ^ 2 : ℝ) : ℂ) = c⁻¹ by
      rw [show ((‖z‖ ^ 2 : ℝ) : ℂ) = c - 1 by simp [c]]; field_simp [hc_ne]; ring,
    inv_pow, ← mul_inv, pow_succ]
/-- Top Fubini–Study curvature density $\rho_{\mathrm{FS}}^{(n)}(z) =
n! / (\pi^n (1 + \|z\|^2)^{n + 1})$ on $\mathbb{C}^n \hookrightarrow \mathbb{P}^n(\mathbb{C})$. -/
@[expose] noncomputable def fubiniStudyTopDensity (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (n.factorial : ℝ) / (Real.pi ^ n * (1 + ‖z‖ ^ 2) ^ (n + 1))
/-- Strict positivity of `fubiniStudyTopDensity n z`. -/
theorem fubiniStudyTopDensity_pos (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    0 < fubiniStudyTopDensity n z := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos; unfold fubiniStudyTopDensity; positivity
/-- Continuity of `fubiniStudyTopDensity n`. -/
@[fun_prop] theorem continuous_fubiniStudyTopDensity (n : ℕ) :
    Continuous (fubiniStudyTopDensity n) :=
  continuous_const.div
    (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).pow (n + 1)))
    fun _ ↦ mul_ne_zero (pow_ne_zero n Real.pi_pos.ne') (pow_ne_zero (n + 1) (by positivity))
/-- Fubini–Study top-curvature measure $\omega_{\mathrm{FS}}^n$ on $\mathbb{C}^n$. -/
@[expose] noncomputable def fubiniStudyMeasure (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  volume.withDensity fun z ↦ ENNReal.ofReal (fubiniStudyTopDensity n z)
private theorem finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]
private theorem volumeReal_unitBall_complex {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℂ (Fin n))).real (Metric.ball 0 1) =
      Real.pi ^ n / (n.factorial : ℝ) := by
  have _hnontriv : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_real_euclideanSpace_complex]; omega)
  rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even
      (finrank_real_euclideanSpace_complex n) (0 : EuclideanSpace ℂ (Fin n)) 1,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
private theorem hasDerivAt_one_add_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
  convert (hasDerivAt_pow 2 r).const_add (1 : ℝ) using 1; ring
private theorem hasDerivAt_sq_div_one_add_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2)) (2 * r / (1 + r ^ 2) ^ 2) r := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  convert (by simpa using hasDerivAt_pow 2 r : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r).div
    (hasDerivAt_one_add_sq r) hden using 1; field_simp [hden]; ring
private theorem hasDerivAt_radialFS (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x ^ 2 / (1 + x ^ 2)) ^ n)
      ((2 * (n : ℝ)) * r ^ (2 * n - 1) / (1 + r ^ 2) ^ (n + 1)) r := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  cases n with
  | zero => simpa using hasDerivAt_const r (1 : ℝ)
  | succ m =>
    convert (hasDerivAt_sq_div_one_add_sq r).pow (m + 1) using 1
    simp only [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    rw [div_pow, pow_succ, pow_succ, pow_mul]; field_simp [hden]; ring
private theorem tendsto_sq_div_one_add_sq :
    Tendsto (fun r : ℝ ↦ r ^ 2 / (1 + r ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ ↦ 1 - 1 / (1 + r ^ 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))
  rw [sub_zero] at h1
  exact h1.congr' (Eventually.of_forall fun r ↦ by
    dsimp only; have hd : 1 + r ^ 2 ≠ 0 := (by positivity); field_simp [hd]; ring)
private theorem integral_fubiniStudy_radial {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ)
    (hψ : IntegrableOn (fun r : ℝ ↦
      ψ r * ((2 * (n : ℝ)) * r ^ (2 * n - 1) / (1 + r ^ 2) ^ (n + 1))) (Set.Ioi 0)) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ ψ ‖z‖ * fubiniStudyTopDensity n z)
        (volume : Measure (EuclideanSpace ℂ (Fin n))) ∧
      (∫ z : EuclideanSpace ℂ (Fin n), ψ ‖z‖ * fubiniStudyTopDensity n z) =
        ∫ r in Set.Ioi (0 : ℝ),
          ψ r * ((2 * (n : ℝ)) * r ^ (2 * n - 1) / (1 + r ^ 2) ^ (n + 1)) := by
  have hdim := finrank_real_euclideanSpace_complex n
  have _hnontriv : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let f : ℝ → ℝ :=
    fun r ↦ ψ r * ((n.factorial : ℝ) / (Real.pi ^ n * (1 + r ^ 2) ^ (n + 1)))
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpi_ne : Real.pi ^ n ≠ 0 := pow_ne_zero n Real.pi_pos.ne'
  have hn_ne : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hscale : ∀ r : ℝ, r ^ (2 * n - 1) * f r =
      ((n.factorial : ℝ) / (2 * (n : ℝ) * Real.pi ^ n)) *
        (ψ r * ((2 * (n : ℝ)) * r ^ (2 * n - 1) / (1 + r ^ 2) ^ (n + 1))) := fun r ↦ by
    dsimp only [f]; field_simp [hn_ne, hpi_ne]
  refine ⟨(integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℂ (Fin n)))
      (f := f)).mpr (hdim ▸ by simp only [smul_eq_mul, hscale]; exact hψ.const_mul _), ?_⟩
  change ∫ z : EuclideanSpace ℂ (Fin n), f ‖z‖ = _
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℂ (Fin n))) f, hdim,
    volumeReal_unitBall_complex hn]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  simp_rw [hscale]; rw [integral_const_mul]; field_simp [hfac_ne, hpi_ne, hn_ne]
/-- **Chern–Weil Fubini–Study Normalization on $\mathbb{P}^n(\mathbb{C})$**: for $n \ge 1$,
`fubiniStudyTopDensity n` is Lebesgue-integrable over $\mathbb{C}^n$ with integral `1`. -/
theorem integrable_and_integral_fubiniStudyTopDensity {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fubiniStudyTopDensity n) (volume : Measure (EuclideanSpace ℂ (Fin n))) ∧
      ∫ z : EuclideanSpace ℂ (Fin n), fubiniStudyTopDensity n z = 1 := by
  have hcont := (hasDerivAt_radialFS n 0).continuousAt.continuousWithinAt (s := Set.Ici 0)
  have hlim : Tendsto (fun x : ℝ ↦ (x ^ 2 / (1 + x ^ 2)) ^ n) atTop (𝓝 1) := by
    simpa using tendsto_sq_div_one_add_sq.pow n
  have hnn : ∀ r ∈ Set.Ioi (0 : ℝ),
      0 ≤ (2 * (n : ℝ)) * r ^ (2 * n - 1) / (1 + r ^ 2) ^ (n + 1) := fun r hr ↦ by
    have hr0 : 0 < r := hr; positivity
  have hi := integrableOn_Ioi_deriv_of_nonneg hcont (fun r _ ↦ hasDerivAt_radialFS n r) hnn hlim
  have hv := integral_Ioi_of_hasDerivAt_of_nonneg hcont
    (fun r _ ↦ hasDerivAt_radialFS n r) hnn hlim
  rw [show ((0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2)) ^ n = 0 by simp [zero_pow (by omega : n ≠ 0)],
    sub_zero] at hv
  simpa [hv] using integral_fubiniStudy_radial hn (fun _ ↦ 1) (by simpa using hi)
/-- For every $n \ge 1$, `fubiniStudyMeasure n` is a probability measure on $\mathbb{C}^n$. -/
theorem isProbabilityMeasure_fubiniStudyMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (fubiniStudyMeasure n) := by
  constructor
  rw [fubiniStudyMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have ⟨hint, hval⟩ := integrable_and_integral_fubiniStudyTopDensity hn
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z ↦ (fubiniStudyTopDensity_pos n z).le), hval, ENNReal.ofReal_one]
/-- **Chern–Weil $dd^c$-Exactness (Metric-Change Invariance)**: adding a $dd^c$-exact form `α`
with Stokes vanishing `∀ ω, complexInt (α * ω) = 0` leaves `complexInt (c ^ d)` unchanged. -/
theorem chernWeil_metric_invariance {Ω : Type*} [CommRing Ω] [Algebra ℝ Ω]
    (complexInt : Ω →ₗ[ℝ] ℝ) {c α : Ω}
    (hstokes : ∀ ω : Ω, complexInt (α * ω) = 0) (d : ℕ) :
    complexInt ((c + α) ^ d) = complexInt (c ^ d) := by
  rw [add_pow, map_sum, Finset.sum_range_succ]
  have hzero :
      ∑ m ∈ Finset.range d, complexInt (c ^ m * α ^ (d - m) * (d.choose m : Ω)) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have hdm : 1 ≤ d - m := by have hm' := Finset.mem_range.mp hm; omega
      have hpow : α ^ (d - m) = α * α ^ (d - m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hdm, pow_succ']
      rw [hpow, show c ^ m * (α * α ^ (d - m - 1)) * (d.choose m : Ω) =
        α * (c ^ m * α ^ (d - m - 1) * (d.choose m : Ω)) by ring, hstokes]
  simp [hzero]
/-- **Chern–Weil Geometric Degree Identity**: in any `IsArithmeticChowRing (d + 1)`, algebraic
intersection degree equals `complexInt (chern L ^ d)`, is $dd^c$-metric invariant, equals
`(d + 1)⁻¹` times the constant-twist derivative, scales by `k ^ d`, and matches the leading
geometric Hilbert–Samuel rank limit. -/
theorem chernWeil_geometric_degree_eq
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing (d + 1) arithDeg chern complexInt pureArchClosed]
    (L : R) (k : ℝ) :
    (chowGenericPairing d complexInt).evalDiag (chern L) = complexInt (chern L ^ d) ∧
      (∀ α : Ω, (∀ ω : Ω, complexInt (α * ω) = 0) →
        complexInt ((chern L + α) ^ d) = (chowGenericPairing d complexInt).evalDiag (chern L)) ∧
      HasDerivAt (fun c : ℝ ↦ (chowArithmeticPairing d arithDeg).evalDiag
          (L + constMetric pureArchClosed c))
        (((d + 1 : ℕ) : ℝ) * complexInt (chern L ^ d)) 0 ∧
      (chowGenericPairing d complexInt).evalDiag (chern (k • L)) =
        k ^ d * complexInt (chern L ^ d) ∧
      (∀ r : ℕ → ℕ,
        Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / (m : ℝ) ^ d)
          atTop (𝓝 ((chowGenericPairing d complexInt).evalDiag (chern L))) →
        Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / (m : ℝ) ^ d)
          atTop (𝓝 (complexInt (chern L ^ d)))) := by
  have hdeg : (chowGenericPairing d complexInt).evalDiag (chern L) = complexInt (chern L ^ d) := by
    rw [chowGenericPairing_evalDiag, complexVol_def, Nat.add_sub_cancel]
  have hP := isArithmeticPairing_of_isArithmeticChowRing (d := d) (arithDeg := arithDeg)
    (chern := chern) (complexInt := complexInt) (pureArchClosed := pureArchClosed)
  have hfun : (fun c : ℝ ↦ (chowArithmeticPairing d arithDeg).evalDiag
      (L + constMetric pureArchClosed c)) = fun c : ℝ ↦
      (chowArithmeticPairing d arithDeg).evalDiag L +
        (((d + 1 : ℕ) : ℝ) * complexInt (chern L ^ d)) * c := funext fun c ↦ by
    have htw := evalDiag_add_constTwist hP L c; rw [constMetricLinearMap_apply] at htw
    change (chowArithmeticPairing d arithDeg).evalDiag (L + constMetric pureArchClosed c) = _
    rw [htw, show (chowGenericPairing d complexInt).evalDiag (chern.toLinearMap L) =
      complexInt (chern L ^ d) from hdeg]; ring
  refine ⟨hdeg, fun α hst ↦ (chernWeil_metric_invariance complexInt hst d).trans hdeg.symm,
    by rw [hfun]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul
        (((d + 1 : ℕ) : ℝ) * complexInt (chern L ^ d))).const_add
        ((chowArithmeticPairing d arithDeg).evalDiag L),
    by rw [chowGenericPairing_evalDiag, complexVol_smul, complexVol_def, Nat.add_sub_cancel],
    fun _ hr ↦ hdeg ▸ hr⟩
/-- **Chern–Weil Projective Space Fubini–Study Identity** ($n \ge 1$): algebraic degree of
$\mathcal{O}(k)$, Chow-ring complex volume, and $2n$-dimensional Fubini–Study integral all equal
$k^n$. -/
theorem chernWeil_projective_fubiniStudy_deg {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    (chowGenericPairing n (truncatedComplexInt (n + 1))).evalDiag
        (projectiveChern (n + 1) (k • fubiniStudyHyperplaneClass n)) = k ^ n ∧
      complexVol (projectiveChern (n + 1)) (truncatedComplexInt (n + 1)) (n + 1)
        (k • fubiniStudyHyperplaneClass n) = k ^ n ∧
      (∫ _z : EuclideanSpace ℂ (Fin n), k ^ n ∂(fubiniStudyMeasure n)) = k ^ n := by
  have hcv : complexVol (projectiveChern (n + 1)) (truncatedComplexInt (n + 1)) (n + 1)
      (k • fubiniStudyHyperplaneClass n) = k ^ n := by
    rw [complexVol_smul, Nat.add_sub_cancel, fubiniStudyHyperplaneClass_def,
      complexVol_projectiveHyperplaneClass (Nat.succ_pos n), mul_one]
  exact ⟨by rw [chowGenericPairing_evalDiag, hcv], hcv, by
    rw [integral_const, Measure.real, (isProbabilityMeasure_fubiniStudyMeasure hn).measure_univ,
      ENNReal.toReal_one, one_smul]⟩
end ChernWeilAndFubiniStudy

/-! ### Section 3: Bost–Gillet–Soulé Hyperplane-Section Formula and Stiefel/Mahler Bounds -/
section HyperplaneSectionAndStiefelMahler

/-- The Bost–Gillet–Soulé Stiefel constant $\sigma_n = \frac{1}{2} H_n$. -/
@[expose] noncomputable def bgsStiefelConst (n : ℕ) : ℝ := (1 / 2 : ℝ) * (harmonic n : ℝ)
/-- At $n = 0$, $\sigma_0 = 0$. -/
@[simp] theorem bgsStiefelConst_zero : bgsStiefelConst 0 = 0 := by
  simp [bgsStiefelConst, harmonic_zero]
/-- Inductive recurrence $\sigma_{n + 1} = \sigma_n + \frac{1}{2(n + 1)}$. -/
theorem bgsStiefelConst_succ (n : ℕ) :
    bgsStiefelConst (n + 1) = bgsStiefelConst n + (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
  simp only [bgsStiefelConst, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]; ring
/-- Explicit values $\sigma_1 = 1/2$, $\sigma_2 = 3/4$, $\sigma_3 = 11/12$. -/
theorem bgsStiefelConst_lowDim :
    bgsStiefelConst 1 = 1 / 2 ∧ bgsStiefelConst 2 = 3 / 4 ∧ bgsStiefelConst 3 = 11 / 12 := by
  simp only [bgsStiefelConst, harmonic_succ, harmonic_zero]; norm_num
/-- Fubini–Study section norm $\|s_0(z)\|_{\mathrm{FS}} = (1 + \|z\|^2)^{-1/2}$ of $X_0 = 0$
on $\mathbb{C}^n \hookrightarrow \mathbb{P}^n(\mathbb{C})$. -/
@[expose] noncomputable def fubiniStudyAffineSectionNorm (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ := (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹
/-- Positivity, unit bound, and Green-potential log of `fubiniStudyAffineSectionNorm`. -/
theorem fubiniStudyAffineSectionNorm_bounds (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    0 < fubiniStudyAffineSectionNorm n z ∧ fubiniStudyAffineSectionNorm n z ≤ 1 ∧
      -Real.log (fubiniStudyAffineSectionNorm n z) =
        (1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) := by
  have hs1 : (1 : ℝ) ≤ Real.sqrt (1 + ‖z‖ ^ 2) :=
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖z‖])
  refine ⟨inv_pos.mpr (lt_of_lt_of_le zero_lt_one hs1), inv_le_one_of_one_le₀ hs1, ?_⟩
  rw [fubiniStudyAffineSectionNorm, Real.log_inv, neg_neg, Real.log_sqrt (by positivity)]; ring
/-- Raw Fubini–Study norm $\|s_a([z])\|_{\mathrm{FS}} = |\langle a, z \rangle| / \|z\|_2$. -/
@[expose] noncomputable def fubiniStudyLinearFormNorm {n : ℕ}
    (a z : EuclideanSpace ℂ (Fin (n + 1))) : ℝ := ‖inner ℂ a z‖ / ‖z‖
/-- Unit-normalized chordal distance $|\langle a, z \rangle| / (\|a\|_2 \|z\|_2) \in [0, 1]$. -/
@[expose] noncomputable def fubiniStudyUnitHyperplaneNorm {n : ℕ}
    (a z : EuclideanSpace ℂ (Fin (n + 1))) : ℝ := ‖inner ℂ a z‖ / (‖a‖ * ‖z‖)
/-- Projective bounds and scaling of `fubiniStudyLinearFormNorm` and
`fubiniStudyUnitHyperplaneNorm` for nonzero hyperplane normal `a ≠ 0` and point `z ≠ 0`. -/
theorem fubiniStudyLinearFormNorm_basic {n : ℕ} {a z : EuclideanSpace ℂ (Fin (n + 1))}
    (ha : a ≠ 0) (hz : z ≠ 0) :
    0 ≤ fubiniStudyLinearFormNorm a z ∧ fubiniStudyLinearFormNorm a z ≤ ‖a‖ ∧
      0 ≤ fubiniStudyUnitHyperplaneNorm a z ∧ fubiniStudyUnitHyperplaneNorm a z ≤ 1 ∧
      (∀ c : ℂ, c ≠ 0 →
        fubiniStudyLinearFormNorm a (c • z) = fubiniStudyLinearFormNorm a z) ∧
      fubiniStudyLinearFormNorm a z = ‖a‖ * fubiniStudyUnitHyperplaneNorm a z := by
  have hcs : ‖inner ℂ a z‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨div_nonneg (norm_nonneg _) hz_pos.le, (div_le_iff₀ hz_pos).mpr hcs,
    div_nonneg (norm_nonneg _) (mul_pos ha_pos hz_pos).le,
    (div_le_one (mul_pos ha_pos hz_pos)).mpr hcs,
    fun c hc ↦ by
      unfold fubiniStudyLinearFormNorm
      rw [inner_smul_right, norm_mul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)],
    by unfold fubiniStudyLinearFormNorm fubiniStudyUnitHyperplaneNorm; field_simp [ha_pos.ne']⟩
/-- **Bost–Gillet–Soulé Inductive Hyperplane-Section Arithmetic Degree Formula** (BGS 1994,
Prop. 3.2.1): in `IsArithmeticChowRing (d + 1)`, if `L = divH + pureArchClosed gH` with
`complexInt (gH * chern L ^ d) = ∫ z, -log (sNorm z) ∂μZ`, then
$\widehat{\deg}(L^{d+1}) = \widehat{\deg}([H]\cdot L^d) + \int (-\log\|s_H\|)\,d\mu_Z =
\widehat{\deg}([H]\cdot L^d) - \int \log\|s_H\|\,d\mu_Z$, with monotonicity & twist covariance. -/
theorem hyperplane_section_arithmetic_degree_eq
    {R Ω Z : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] [MeasurableSpace Z]
    {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing (d + 1) arithDeg chern complexInt pureArchClosed]
    (μZ : Measure Z) (L divH : R) (gH : Ω) (sNorm : Z → ℝ)
    (hdiv : L = divH + pureArchClosed gH)
    (hgreen : complexInt (gH * chern L ^ d) = ∫ z : Z, -Real.log (sNorm z) ∂μZ) :
    arithVol arithDeg (d + 1) L =
        arithDeg (divH * L ^ d) + ∫ z : Z, -Real.log (sNorm z) ∂μZ ∧
      arithVol arithDeg (d + 1) L =
        arithDeg (divH * L ^ d) - ∫ z : Z, Real.log (sNorm z) ∂μZ ∧
      ((∀ᵐ z ∂μZ, 0 < sNorm z ∧ sNorm z ≤ 1) →
        arithDeg (divH * L ^ d) ≤ arithVol arithDeg (d + 1) L) ∧
      (∀ c : ℝ, arithDeg (divH * (L + constMetric pureArchClosed c) ^ d) =
          arithDeg (divH * L ^ d) + (d : ℝ) * c * complexInt (chern L ^ d) ∧
        arithVol arithDeg (d + 1) (L + constMetric pureArchClosed c) =
          arithDeg (divH * (L + constMetric pureArchClosed c) ^ d) +
            ((∫ z : Z, -Real.log (sNorm z) ∂μZ) + c * complexInt (chern L ^ d))) := by
  have hmain : arithVol arithDeg (d + 1) L =
      arithDeg (divH * L ^ d) + ∫ z : Z, -Real.log (sNorm z) ∂μZ := by
    rw [arithVol_def, pow_succ']; conv_lhs => arg 2; arg 1; rw [hdiv]
    rw [add_mul, map_add, IsArithmeticChowRing.pureArchClosed_mul_right_apply (dim := d + 1)
        (arithDeg := arithDeg) (complexInt := complexInt),
      IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := d + 1) (chern := chern),
      map_pow, hgreen]
  have hchern_div : chern divH = chern L := by
    rw [hdiv, map_add, IsArithmeticChowRing.chern_pureArchClosed_apply (dim := d + 1)
      (arithDeg := arithDeg) (complexInt := complexInt), add_zero]
  refine ⟨hmain, by rw [hmain, integral_neg, sub_eq_add_neg], fun hae ↦ by
      linarith [integral_nonneg_of_ae (hae.mono fun _ hz ↦
        neg_nonneg.mpr (Real.log_nonpos hz.1.le hz.2))], fun c ↦ ?_⟩
  have hdiv_tw : arithDeg (divH * (L + constMetric pureArchClosed c) ^ d) =
      arithDeg (divH * L ^ d) + (d : ℝ) * c * complexInt (chern L ^ d) := by
    cases d with
    | zero => simp
    | succ m =>
      have hshift := arithDeg_mul_add_constMetric_pow (dim := m + 2) (arithDeg := arithDeg)
        (chern := chern) (complexInt := complexInt) (pureArchClosed := pureArchClosed)
        (by omega : 2 ≤ m + 2) divH L c
      rwa [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, hchern_div,
        ← pow_succ'] at hshift
  have hvol_tw : arithVol arithDeg (d + 1) (L + constMetric pureArchClosed c) =
      arithVol arithDeg (d + 1) L + ((d + 1 : ℕ) : ℝ) * c * complexInt (chern L ^ d) := by
    simpa [complexVol_def, Nat.add_sub_cancel] using arithVol_add_constMetric (dim := d + 1)
      (arithDeg := arithDeg) (chern := chern) (complexInt := complexInt)
      (pureArchClosed := pureArchClosed) (Nat.succ_pos d) L c
  exact ⟨hdiv_tw, by rw [hvol_tw, hmain, hdiv_tw]; push_cast; ring⟩
/-- **Iterated Hyperplane-Section Telescoping Formula**: `h d = h 0 + ∑ k < d, g k`. -/
theorem iterated_hyperplane_section_eq (h g : ℕ → ℝ) (d : ℕ)
    (hstep : ∀ k < d, h (k + 1) = h k + g k) : h d = h 0 + ∑ k ∈ Finset.range d, g k := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [hstep m (Nat.lt_succ_self m), ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)),
      Finset.sum_range_succ]; ring
/-- Inductive uniqueness of hyperplane-section heights across all dimensions from `d = 0`. -/
theorem hyperplane_height_eq_of_recurrence (h₁ h₂ g : ℕ → ℝ) (d : ℕ)
    (h0 : h₁ 0 = h₂ 0) (hstep₁ : ∀ k < d, h₁ (k + 1) = h₁ k + g k)
    (hstep₂ : ∀ k < d, h₂ (k + 1) = h₂ k + g k) : h₁ d = h₂ d := by
  rw [iterated_hyperplane_section_eq h₁ g d hstep₁,
    iterated_hyperplane_section_eq h₂ g d hstep₂, h0]
private noncomputable def radialGreenAntideriv (n : ℕ) (r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (1 - (r ^ 2 / (1 + r ^ 2)) ^ n) * Real.log (1 + r ^ 2) +
    (1 / 2 : ℝ) *
      ∑ k ∈ Finset.range n, (r ^ 2 / (1 + r ^ 2)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
private theorem geom_sum_sq_div (n : ℕ) (r : ℝ) :
    (∑ k ∈ Finset.range n, (r ^ 2 / (1 + r ^ 2)) ^ k) * (1 + r ^ 2)⁻¹ =
      1 - (r ^ 2 / (1 + r ^ 2)) ^ n := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  rw [← show 1 - r ^ 2 / (1 + r ^ 2) = (1 + r ^ 2)⁻¹ by field_simp [hden]; ring]
  exact geom_sum_mul_neg _ n
private theorem hasDerivAt_radialGreenAntideriv (n : ℕ) (r : ℝ) :
    HasDerivAt (radialGreenAntideriv n) ((1 / 2 : ℝ) * Real.log (1 + r ^ 2) *
      ((2 * (n : ℝ)) * r ^ (2 * n - 1) / (1 + r ^ 2) ^ (n + 1))) r := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  let t : ℝ → ℝ := fun x ↦ x ^ 2 / (1 + x ^ 2)
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (2 * r / (1 + r ^ 2)) r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_one_add_sq r).log hden
  have hd_c : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * (1 - t x ^ n))
      ((1 / 2 : ℝ) * ((2 * (n : ℝ)) * r ^ (2 * n - 1) / (1 + r ^ 2) ^ (n + 1))) r := by
    convert ((hasDerivAt_radialFS n r).const_sub (1 : ℝ)).const_mul (-(1 / 2 : ℝ)) using 1; ring
  have hd_sum : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) *
        ∑ k ∈ Finset.range n, t x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      ((1 / 2 : ℝ) * ((∑ k ∈ Finset.range n, t r ^ k) * (2 * r / (1 + r ^ 2) ^ 2))) r := by
    have hs := HasDerivAt.fun_sum (u := Finset.range n)
      (A := fun k (x : ℝ) ↦ t x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      (A' := fun k ↦ t r ^ k * (2 * r / (1 + r ^ 2) ^ 2)) (x := r) fun k _ ↦ by
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        convert ((hasDerivAt_sq_div_one_add_sq r).pow (k + 1)).div_const
          ((k + 1 : ℕ) : ℝ) using 1
        dsimp only [t]; simp only [Nat.add_sub_cancel]; field_simp [hk]
    rw [← Finset.sum_mul] at hs; exact hs.const_mul (1 / 2 : ℝ)
  have hcancel : -(1 / 2 : ℝ) * (1 - t r ^ n) * (2 * r / (1 + r ^ 2)) +
      (1 / 2 : ℝ) * ((∑ k ∈ Finset.range n, t r ^ k) * (2 * r / (1 + r ^ 2) ^ 2)) = 0 := by
    rw [show (∑ k ∈ Finset.range n, t r ^ k) * (2 * r / (1 + r ^ 2) ^ 2) =
      ((∑ k ∈ Finset.range n, t r ^ k) * (1 + r ^ 2)⁻¹) * (2 * r / (1 + r ^ 2)) by
      field_simp [hden], geom_sum_sq_div n r]; ring
  refine ((hd_c.fun_mul hd_log).fun_add hd_sum).congr_deriv ?_
  rw [add_assoc, hcancel, add_zero]; ring
private theorem tendsto_sum_range {α : Type*} {l : Filter α} (n : ℕ)
    {f : ℕ → α → ℝ} {a : ℕ → ℝ} (hf : ∀ k < n, Tendsto (f k) l (𝓝 (a k))) :
    Tendsto (fun x ↦ ∑ k ∈ Finset.range n, f k x) l
      (𝓝 (∑ k ∈ Finset.range n, a k)) := by
  induction n with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf m (Nat.lt_succ_self m))
private theorem tendsto_radialGreenAntideriv (n : ℕ) :
    Tendsto (radialGreenAntideriv n) atTop (𝓝 (bgsStiefelConst n)) := by
  have hlog_q : Tendsto (fun r : ℝ ↦ Real.log (1 + r ^ 2) / (1 + r ^ 2)) atTop (𝓝 0) :=
    (by simpa [Real.rpow_one] using
      Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp
      (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have hgeom_lim : Tendsto (fun r : ℝ ↦ ∑ k ∈ Finset.range n, (r ^ 2 / (1 + r ^ 2)) ^ k)
      atTop (𝓝 (n : ℝ)) := by
    have hs := tendsto_sum_range (a := fun _ ↦ (1 : ℝ)) n fun k _ ↦ by
      simpa using tendsto_sq_div_one_add_sq.pow k
    simpa [Finset.sum_const, nsmul_eq_mul] using hs
  have hpart1 : Tendsto (fun r : ℝ ↦
      -(1 / 2 : ℝ) * (1 - (r ^ 2 / (1 + r ^ 2)) ^ n) * Real.log (1 + r ^ 2)) atTop (𝓝 0) := by
    have hprod := (hgeom_lim.mul hlog_q).const_mul (-(1 / 2 : ℝ))
    rw [mul_zero, mul_zero] at hprod
    exact hprod.congr fun r ↦ by rw [← geom_sum_sq_div n r]; ring
  have hpart2 : Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) *
      ∑ k ∈ Finset.range n, (r ^ 2 / (1 + r ^ 2)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 (bgsStiefelConst n)) := by
    have hs := (tendsto_sum_range n fun k _ ↦ by
      simpa using (tendsto_sq_div_one_add_sq.pow (k + 1)).div_const ((k + 1 : ℕ) : ℝ)).const_mul
      (1 / 2 : ℝ)
    simpa [bgsStiefelConst, ← harmonicReal_eq_ratCast_harmonic, harmonicReal_def] using hs
  have hsum := hpart1.add hpart2; rw [zero_add] at hsum; exact hsum
/-- **Exact $2n$-Dimensional Fubini–Study Hyperplane Green Integral** on $\mathbb{C}^n
\hookrightarrow \mathbb{P}^n(\mathbb{C})$: for $n \ge 1$,
$\int_{\mathbb{C}^n} (-\log\|s_0(z)\|_{\mathrm{FS}})\,d\mu_{\mathrm{FS}}^{(n)}(z) =
\sigma_n = \frac{1}{2} H_n$. -/
theorem integral_neg_log_fubiniStudyAffineSectionNorm {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
        -Real.log (fubiniStudyAffineSectionNorm n z)) (fubiniStudyMeasure n) ∧
      (∫ z : EuclideanSpace ℂ (Fin n),
        -Real.log (fubiniStudyAffineSectionNorm n z) ∂(fubiniStudyMeasure n)) =
        bgsStiefelConst n ∧
      (∫ z : EuclideanSpace ℂ (Fin n),
        Real.log (fubiniStudyAffineSectionNorm n z) ∂(fubiniStudyMeasure n)) =
        -bgsStiefelConst n := by
  have hcont0 := (hasDerivAt_radialGreenAntideriv n 0).continuousAt.continuousWithinAt
    (s := Set.Ici 0)
  have hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 / 2 : ℝ) * Real.log (1 + r ^ 2) *
      ((2 * (n : ℝ)) * r ^ (2 * n - 1) / (1 + r ^ 2) ^ (n + 1)) := fun r hr ↦ by
    have hr0 : 0 < r := hr; have hlog0 := Real.log_nonneg (show 1 ≤ 1 + r ^ 2 by nlinarith)
    positivity
  have hrad_int := integrableOn_Ioi_deriv_of_nonneg hcont0
    (fun r _ ↦ hasDerivAt_radialGreenAntideriv n r) hnn (tendsto_radialGreenAntideriv n)
  have hrad_val := integral_Ioi_of_hasDerivAt_of_nonneg hcont0
    (fun r _ ↦ hasDerivAt_radialGreenAntideriv n r) hnn (tendsto_radialGreenAntideriv n)
  rw [show radialGreenAntideriv n 0 = 0 by simp [radialGreenAntideriv], sub_zero] at hrad_val
  have ⟨hint_v, hval_v⟩ :=
    integral_fubiniStudy_radial hn (fun r ↦ (1 / 2 : ℝ) * Real.log (1 + r ^ 2)) hrad_int
  have hdm := (continuous_fubiniStudyTopDensity n).measurable.ennreal_ofReal
  have hdlt : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℂ (Fin n))),
      ENNReal.ofReal (fubiniStudyTopDensity n z) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hfeq : (fun z : EuclideanSpace ℂ (Fin n) ↦
      (ENNReal.ofReal (fubiniStudyTopDensity n z)).toReal •
        (-Real.log (fubiniStudyAffineSectionNorm n z))) =
      fun z ↦ (1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) * fubiniStudyTopDensity n z :=
    funext fun z ↦ by
      rw [ENNReal.toReal_ofReal (fubiniStudyTopDensity_pos n z).le, smul_eq_mul,
        (fubiniStudyAffineSectionNorm_bounds n z).2.2, mul_comm]
  have hval_fs : (∫ z : EuclideanSpace ℂ (Fin n),
      -Real.log (fubiniStudyAffineSectionNorm n z) ∂(fubiniStudyMeasure n)) =
      bgsStiefelConst n := by
    rw [fubiniStudyMeasure, integral_withDensity_eq_integral_toReal_smul hdm hdlt, hfeq, hval_v,
      hrad_val]
  have hneg := integral_neg (μ := fubiniStudyMeasure n)
    fun z : EuclideanSpace ℂ (Fin n) ↦ Real.log (fubiniStudyAffineSectionNorm n z)
  exact ⟨by rwa [fubiniStudyMeasure, integrable_withDensity_iff_integrable_smul' hdm hdlt, hfeq],
    hval_fs, by linarith⟩
/-- **Bost–Gillet–Soulé Inductive Projective Height Formula**: summing the $2k$-dimensional
affine Fubini–Study Green integrals recovers `fubiniStudySelfIntersection n`. -/
theorem fubiniStudySelfIntersection_eq_sum_affine_green (n : ℕ) :
    fubiniStudySelfIntersection n =
      ∑ k ∈ Finset.range n,
        (∫ z : EuclideanSpace ℂ (Fin (k + 1)),
          -Real.log (fubiniStudyAffineSectionNorm (k + 1) z) ∂(fubiniStudyMeasure (k + 1))) := by
  simpa [fubiniStudySelfIntersection_zero] using
    iterated_hyperplane_section_eq fubiniStudySelfIntersection
      (fun k ↦ ∫ z : EuclideanSpace ℂ (Fin (k + 1)),
        -Real.log (fubiniStudyAffineSectionNorm (k + 1) z) ∂(fubiniStudyMeasure (k + 1)))
      n fun k _ ↦ by
        rw [(integral_neg_log_fubiniStudyAffineSectionNorm (Nat.succ_pos k)).2.1,
          bgsStiefelConst, fubiniStudySelfIntersection_succ]
/-- Normalized Beta$(k, m + 1)$ density on $(0, 1)$:
$\beta_{k, m}(t) = \frac{(k + m)!}{(k - 1)!\,m!}\,t^{k - 1}(1 - t)^m$. -/
@[expose] noncomputable def betaDensity (k m : ℕ) (t : ℝ) : ℝ :=
  (((k + m).factorial : ℝ) / (((k - 1).factorial : ℝ) * (m.factorial : ℝ))) *
    t ^ (k - 1) * (1 - t) ^ m
private theorem intervalIntegrable_log_mul_betaDensity (k m : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log t * betaDensity k m t) volume 0 1 :=
  intervalIntegral.intervalIntegrable_log'.mul_continuousOn (by unfold betaDensity; fun_prop)
/-- **Exact Beta / Stiefel Partial-Norm Log-Integral Formula** (BGS 1994, §4.1):
for $k \ge 1$ and $m \in \mathbb{N}$,
$\int_0^1 \log(t)\,\beta_{k, m}(t)\,dt = H_{k - 1} - H_{k + m}$. -/
theorem integral_log_mul_betaDensity {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∫ t in (0 : ℝ)..1, Real.log t * betaDensity k m t =
      (harmonic (k - 1) : ℝ) - (harmonic (k + m) : ℝ) := by
  induction m generalizing k with
  | zero =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hfun : (fun t : ℝ ↦ Real.log t * betaDensity k 0 t) =
        fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) * Real.log t := funext fun t ↦ by
      unfold betaDensity; simp only [add_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
      rw [show (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]; ring
    let F : ℝ → ℝ := fun t ↦ t ^ k * Real.log t - t ^ k / (k : ℝ)
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt F ((k : ℝ) * t ^ (k - 1) * Real.log t) t := fun t ht ↦ by
      convert ((hasDerivAt_pow k t).mul (Real.hasDerivAt_log ht.1.ne')).sub
        ((hasDerivAt_pow k t).div_const (k : ℝ)) using 1
      rw [show t ^ k = t ^ (k - 1) * t by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]]
      field_simp [hk_pos.ne', ht.1.ne']; ring
    have h1 := (tendsto_log_mul_rpow_nhdsGT_zero (r := (k : ℝ)) hk_pos).congr'
      (by filter_upwards [self_mem_nhdsWithin] with t _; rw [Real.rpow_natCast, mul_comm])
    have h2 : Tendsto (fun t : ℝ ↦ t ^ k / (k : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (by omega : k ≠ 0)] using
        (((continuous_pow k).div_const (k : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 (-(k : ℝ)⁻¹)) := by
      have hc : ContinuousAt F 1 := ((continuousAt_id.pow k).mul
        (Real.continuousAt_log one_ne_zero)).sub ((continuousAt_id.pow k).div_const (k : ℝ))
      simpa [F, Real.log_one, one_div] using hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
      (hfun ▸ intervalIntegrable_log_mul_betaDensity k 0) (by simpa [F] using h1.sub h2) hlim1,
      sub_zero, add_zero]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast]; ring
  | succ m ih =>
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsplit : ∀ t : ℝ, betaDensity k (m + 1) t =
        (((k + m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * betaDensity k m t -
          ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) * betaDensity (k + 1) m t := fun t ↦ by
      unfold betaDensity; simp only [Nat.add_sub_cancel]
      have h1 : ((k + (m + 1)).factorial : ℝ) =
          ((k + m + 1 : ℕ) : ℝ) * ((k + m).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (k + m)
      rw [show ((k + 1 + m).factorial : ℝ) = ((k + (m + 1)).factorial : ℝ) by congr 2; omega,
        h1, show ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) by
          exact_mod_cast Nat.factorial_succ m,
        show (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm,
        show t ^ k = t ^ (k - 1) * t by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ], pow_succ (1 - t) m]
      field_simp [hm1, hk_ne, hk1_ne, hm_ne]
    rw [show (fun t : ℝ ↦ Real.log t * betaDensity k (m + 1) t) =
          fun t : ℝ ↦ (((k + m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
              (Real.log t * betaDensity k m t) -
            ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) * (Real.log t * betaDensity (k + 1) m t) from
          funext fun t ↦ by rw [hsplit t]; ring,
      intervalIntegral.integral_sub
        ((intervalIntegrable_log_mul_betaDensity k m).const_mul _)
        ((intervalIntegrable_log_mul_betaDensity (k + 1) m).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ih hk, ih (by omega : 1 ≤ k + 1)]
    have hk_h : (harmonic k : ℝ) = (harmonic (k - 1) : ℝ) + (k : ℝ)⁻¹ := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [harmonic_succ]
    have hkm_ne : ((k + m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simp only [Nat.add_sub_cancel, show k + 1 + m = k + m + 1 by omega, ← Nat.add_assoc] at *
    rw [hk_h, show (harmonic (k + m + 1) : ℝ) =
      (harmonic (k + m) : ℝ) + ((k + m + 1 : ℕ) : ℝ)⁻¹ by simp [harmonic_succ]]
    field_simp [hm1, hk_ne, hkm_ne]; push_cast; ring
/-- **Bost–Gillet–Soulé Stiefel Subspace Log-Integral Identity** for $\mathbb{P}^d \subsetneq
\mathbb{P}^n$ ($d < n$): summing the $(d + 1)$ Beta log-integrals equals
$h_{\mathrm{FS}}(\mathbb{P}^d) - (d + 1)\,\sigma_n$. -/
theorem stiefel_subspace_log_integral_eq {d n : ℕ} (hdn : d < n) :
    ∑ j ∈ Finset.range (d + 1),
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, Real.log t * betaDensity (j + 1) (n - (j + 1)) t =
      fubiniStudySelfIntersection d - ((d + 1 : ℕ) : ℝ) * bgsStiefelConst n := by
  have hterm : ∀ j ∈ Finset.range (d + 1),
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, Real.log t * betaDensity (j + 1) (n - (j + 1)) t =
        (1 / 2 : ℝ) * (harmonic j : ℝ) - bgsStiefelConst n := fun j hj ↦ by
    have hj1 : j + 1 ≤ n := by have hj' := Finset.mem_range.mp hj; omega
    rw [integral_log_mul_betaDensity (Nat.succ_pos j) (n - (j + 1)), Nat.succ_sub_one,
      show j.succ + (n - (j + 1)) = n by omega, bgsStiefelConst]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, fubiniStudySelfIntersection_eq_half_sum_harmonic]
  congr 2
  rw [show Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), harmonic_zero, Rat.cast_zero, zero_add]
/-- Projective / spherical Mahler integral $\int \log f\,d\mu$ over a probability space. -/
@[expose] noncomputable def projectiveMahlerIntegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) : ℝ := ∫ x, Real.log (f x) ∂μ
/-- **Jensen $L^2$ Upper Bound**: $\int \log f\,d\mu \le \frac{1}{2}\log(\int f^2\,d\mu)$. -/
theorem projectiveMahler_le_log_l2 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hlog : Integrable (fun x ↦ Real.log (f x)) μ) (hsq : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hpos : ∀ᵐ x ∂μ, 0 < f x) (hIpos : 0 < ∫ x, (f x) ^ 2 ∂μ) :
    projectiveMahlerIntegral μ f ≤ (1 / 2 : ℝ) * Real.log (∫ x, (f x) ^ 2 ∂μ) := by
  set I : ℝ := ∫ x, (f x) ^ 2 ∂μ
  have hpt : ∀ᵐ x ∂μ, 2 * Real.log (f x) - Real.log I ≤ (f x) ^ 2 / I - 1 :=
    hpos.mono fun x hx ↦ by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hx) hIpos)
      rw [Real.log_div (sq_pos_of_pos hx).ne' hIpos.ne', Real.log_pow] at h1
      norm_num at h1; linarith
  have hineq := integral_mono_ae
    (f := fun x ↦ 2 * Real.log (f x) - Real.log I) (g := fun x ↦ (f x) ^ 2 / I - 1)
    ((hlog.const_mul 2).sub (integrable_const _)) ((hsq.div_const I).sub (integrable_const _)) hpt
  rw [integral_sub (hlog.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
    integral_sub (hsq.div_const I) (integrable_const _), integral_div, integral_const,
    div_self hIpos.ne'] at hineq
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_self] at hineq
  rw [projectiveMahlerIntegral]; linarith
/-- **Supremum Upper Bound**: if $0 < f \le M$ a.e. then $\int \log f\,d\mu \le \log M$. -/
theorem projectiveMahler_le_log_sup {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} {M : ℝ}
    (hlog : Integrable (fun x ↦ Real.log (f x)) μ)
    (hbound : ∀ᵐ x ∂μ, 0 < f x ∧ f x ≤ M) :
    projectiveMahlerIntegral μ f ≤ Real.log M := by
  simpa [projectiveMahlerIntegral, Measure.real] using
    integral_mono_ae hlog (integrable_const (Real.log M))
      (hbound.mono fun _ hx ↦ Real.log_le_log hx.1 hx.2)
/-- Scaling and product additivity of `projectiveMahlerIntegral`. -/
theorem projectiveMahler_scale_and_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f g : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : Integrable (fun x ↦ Real.log (f x)) μ)
    (hg : Integrable (fun x ↦ Real.log (g x)) μ)
    (hfpos : ∀ᵐ x ∂μ, 0 < f x) (hgpos : ∀ᵐ x ∂μ, 0 < g x) :
    projectiveMahlerIntegral μ (fun x ↦ c * f x) = Real.log c + projectiveMahlerIntegral μ f ∧
      projectiveMahlerIntegral μ (fun x ↦ f x * g x) =
        projectiveMahlerIntegral μ f + projectiveMahlerIntegral μ g := by
  refine ⟨by rw [projectiveMahlerIntegral,
      integral_congr_ae (hfpos.mono fun _ hx ↦ Real.log_mul hc.ne' hx.ne'),
      integral_add (integrable_const _) hf, projectiveMahlerIntegral]; simp [Measure.real],
    by rw [projectiveMahlerIntegral,
      integral_congr_ae ((hfpos.and hgpos).mono fun _ h ↦ Real.log_mul h.1.ne' h.2.ne'),
      integral_add hf hg, projectiveMahlerIntegral, projectiveMahlerIntegral]⟩
/-- **Quantitative Harmonic Bounds on $\sigma_n$** and comparison with
`fubiniStudySelfIntersection d` for $d \le n$. -/
theorem bgsStiefelConst_bounds {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) ≤ bgsStiefelConst n ∧
      bgsStiefelConst n ≤ (1 / 2 : ℝ) * (1 + Real.log (n : ℝ)) ∧
      ∀ d ≤ n, 0 ≤ fubiniStudySelfIntersection d ∧
        fubiniStudySelfIntersection d ≤ ((d + 1 : ℕ) : ℝ) * bgsStiefelConst n := by
  have hlo : Real.log ((n : ℝ) + 1) ≤ (harmonic n : ℝ) := by
    simpa [harmonicReal_eq_ratCast_harmonic] using harmonicReal_ge_log_succ n
  have hhi : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    simpa [harmonicReal_eq_ratCast_harmonic] using harmonicReal_le_one_add_log hn
  refine ⟨by rw [bgsStiefelConst]; linarith, by rw [bgsStiefelConst]; linarith,
    fun d hdn ↦ ⟨fubiniStudySelfIntersection_nonneg d, ?_⟩⟩
  rw [fubiniStudySelfIntersection_eq_half_sum_harmonic, bgsStiefelConst]
  have h1 : ∑ k ∈ Finset.Icc 1 d, (harmonic k : ℝ) ≤
      ∑ _k ∈ Finset.Icc 1 d, (harmonic n : ℝ) := Finset.sum_le_sum fun k hk ↦ by
    simpa only [harmonicReal_eq_ratCast_harmonic] using
      harmonicReal_mono ((Finset.mem_Icc.mp hk).2.trans hdn)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
  have hhn : 0 ≤ (harmonic n : ℝ) := by
    simpa [harmonicReal_eq_ratCast_harmonic] using harmonicReal_nonneg n
  have hcard : ((d + 1 - 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le (d + 1) 1
  nlinarith
/-- **Bost–Gillet–Soulé / Philippon Stiefel–Mahler Chow-Height Comparison** (BGS §4.1;
Philippon 1986, 1991): two-sided bounds on the Stiefel-shifted projective Mahler integral
`projectiveMahlerIntegral μ F + (d + 1) * δ * bgsStiefelConst n` via $L^2$, $L^\infty$, and
harmonic bounds on $\sigma_n$. -/
theorem chowHeight_stiefel_mahler_comparison {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n d : ℕ} (hn : 1 ≤ n)
    {δ M : ℝ} (hδ : 0 ≤ δ) {F : α → ℝ}
    (hlog : Integrable (fun x ↦ Real.log (F x)) μ) (hsq : Integrable (fun x ↦ (F x) ^ 2) μ)
    (hbound : ∀ᵐ x ∂μ, 0 < F x ∧ F x ≤ M) (hIpos : 0 < ∫ x, (F x) ^ 2 ∂μ) :
    projectiveMahlerIntegral μ F + ((d + 1 : ℕ) : ℝ) * δ * bgsStiefelConst n ≤
        (1 / 2 : ℝ) * Real.log (∫ x, (F x) ^ 2 ∂μ) +
          ((d + 1 : ℕ) : ℝ) * δ * bgsStiefelConst n ∧
      projectiveMahlerIntegral μ F + ((d + 1 : ℕ) : ℝ) * δ * bgsStiefelConst n ≤
        Real.log M + ((d + 1 : ℕ) : ℝ) * δ * bgsStiefelConst n ∧
      projectiveMahlerIntegral μ F + ((d + 1 : ℕ) : ℝ) * δ * bgsStiefelConst n ≤
        Real.log M + ((d + 1 : ℕ) : ℝ) * δ * ((1 / 2 : ℝ) * (1 + Real.log (n : ℝ))) ∧
      (∀ C : ℝ, Real.log M - C ≤ projectiveMahlerIntegral μ F →
        Real.log M - C + ((d + 1 : ℕ) : ℝ) * δ * ((1 / 2 : ℝ) * Real.log ((n : ℝ) + 1)) ≤
          projectiveMahlerIntegral μ F + ((d + 1 : ℕ) : ℝ) * δ * bgsStiefelConst n) := by
  have hl2 := projectiveMahler_le_log_l2 μ hlog hsq (hbound.mono fun _ h ↦ h.1) hIpos
  have hsup := projectiveMahler_le_log_sup μ hlog hbound
  have hst := bgsStiefelConst_bounds hn
  have hc_nn : 0 ≤ ((d + 1 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
  exact ⟨by linarith, by linarith, by linarith [mul_le_mul_of_nonneg_left hst.2.1 hc_nn],
    fun C hC ↦ by linarith [mul_le_mul_of_nonneg_left hst.1 hc_nn]⟩
end HyperplaneSectionAndStiefelMahler

/-! ### Section 4: Concrete `0`-Binder Ground Realizations and Sharpness Bounds -/
section GroundRealizationsAndSharpness

/-- Pullback $\pi^*(r, h) = (r, h, 0)$ from $\mathbb{P}^1_{\mathbb{Z}}$ to
$\widetilde{\mathbb{P}^1_{\mathbb{Z}}}$. -/
@[expose] def blowupPullback : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
  ⟨⟨fun p ↦ (p.1, p.2, 0), fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩
/-- Pushforward $\pi_*(r, h, v) = (r, h)$ contracting $E = (0, 0, 1)$. -/
@[expose] def blowupPushforward : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ⟨⟨fun q ↦ (q.1, q.2.1), fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩
/-- Evaluation of `blowupPullback`. -/
@[simp] theorem blowupPullback_apply (p : ℝ × ℝ) : blowupPullback p = (p.1, p.2, 0) := rfl
/-- Evaluation of `blowupPushforward`. -/
@[simp] theorem blowupPushforward_apply (q : ℝ × ℝ × ℝ) :
    blowupPushforward q = (q.1, q.2.1) := rfl
private theorem p1Inter_apply (x : Fin 2 → ℝ × ℝ) :
    projectiveSpaceInter 2 x = (x 0).2 * (x 1).1 + (x 1).2 * (x 0).1 := by
  simp only [projectiveSpaceInter_apply, Fin.sum_univ_two]
  rw [show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
    show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide]; simp
private def p1ArithCone : ArithIntersectionCone 2 (ℝ × ℝ) where
  hd := by omega
  inter := projectiveSpaceInter 2
  inter_symm σ x := by
    have hne : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0 <;>
      rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · simp only [p1Inter_apply, Function.comp_apply, h0, h1]
    · simp only [p1Inter_apply, Function.comp_apply, h0, h1]; ring
    · exact absurd (h0.trans h1.symm) hne
  nefCone := nonnegPairCone
  effCone := nonnegPairCone
  nef_le_eff := le_rfl
  inter_nef_nonneg x hx := by
    rw [p1Inter_apply]
    nlinarith [(mem_nonnegPairCone _).mp (hx 0), (mem_nonnegPairCone _).mp (hx 1)]
  inter_mono_slot x i y hx hy := by
    have hy' := (mem_nonnegPairCone _).mp hy; simp only [Prod.fst_sub, Prod.snd_sub] at hy'
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have h1 := (mem_nonnegPairCone _).mp (hx 1 (by decide))
      simp only [p1Inter_apply, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; nlinarith
    · have h0 := (mem_nonnegPairCone _).mp (hx 0 (by decide))
      simp only [p1Inter_apply, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; nlinarith
  nef_directed {L A₁ A₂} hA₁ _ hLA₁ hLA₂ := by
    simp only [mem_nonnegPairCone, Prod.fst_sub, Prod.snd_sub] at hA₁ hLA₁ hLA₂ ⊢
    exact ⟨(max A₁.1 A₂.1, max A₁.2 A₂.2),
      ⟨hA₁.1.trans (le_max_left _ _), hA₁.2.trans (le_max_left _ _)⟩,
      ⟨sub_nonneg.mpr (le_max_left _ _), sub_nonneg.mpr (le_max_left _ _)⟩,
      ⟨sub_nonneg.mpr (le_max_right _ _), sub_nonneg.mpr (le_max_right _ _)⟩,
      ⟨sub_nonneg.mpr (max_le (sub_nonneg.mp hLA₁.1) (sub_nonneg.mp hLA₂.1)),
       sub_nonneg.mpr (max_le (sub_nonneg.mp hLA₁.2) (sub_nonneg.mp hLA₂.2))⟩⟩
  exists_nef_sub p :=
    ⟨(max p.1 0, max p.2 0), (mem_nonnegPairCone _).mpr ⟨le_max_right _ _, le_max_right _ _⟩,
     (max (-p.1) 0, max (-p.2) 0),
       (mem_nonnegPairCone _).mpr ⟨le_max_right _ _, le_max_right _ _⟩,
     Prod.ext (by rcases le_total p.1 0 with h | h <;> simp [h])
       (by rcases le_total p.2 0 with h | h <;> simp [h])⟩
/-- `(blowupPullback, blowupPushforward)` is a proper birational arithmetic morphism from
`blownUpSurfaceCone` to `projectiveSpaceInter 2` with exceptional class `E = (0, 0, 1)`. -/
theorem isBirationalArithMorphism_blowup :
    IsBirationalArithMorphism blownUpSurfaceInter (projectiveSpaceInter 2)
      blowupPullback blowupPushforward ∧
    ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ exceptionalDivisorSubspace blowupPushforward := by
  refine ⟨⟨isAdjointProjectionPair_iff.mpr fun α L ↦ ?_,
    LinearMap.ext fun _ ↦ rfl⟩, rfl⟩
  rw [blownUpSurfaceInter_apply, p1Inter_apply, show (1 : Fin 2) = Fin.succ 0 from rfl]
  simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, blowupPullback_apply,
    blowupPushforward_apply]; ring
/-- **Concrete `0`-Binder Ground Realizations** on $\widetilde{\mathbb{P}^1_{\mathbb{Z}}} \to
\mathbb{P}^1_{\mathbb{Z}}$ and $\mathbb{P}^1, \mathbb{P}^2, \mathbb{P}^3$. -/
theorem chowHyperplane_ground_realizations :
    (blownUpSurfaceInter.evalDiag (blowupPullback (2, 3)) = 12 ∧
      (projectiveSpaceInter 2).evalDiag (2, 3) = 12 ∧
      blownUpSurfaceInter
        (Fin.cons ((0 : ℝ), 0, 1) (blowupPullback ∘ fun _ : Fin 1 ↦ (2, 3))) = 0 ∧
      blownUpSurfaceCone.arakelovVol (blowupPullback (2, 3)) = 12) ∧
    ((∫ z : EuclideanSpace ℂ (Fin 1), fubiniStudyTopDensity 1 z) = 1 ∧
      (∫ z : EuclideanSpace ℂ (Fin 2), fubiniStudyTopDensity 2 z) = 1 ∧
      (∫ z : EuclideanSpace ℂ (Fin 3), fubiniStudyTopDensity 3 z) = 1 ∧
      (∫ _z : EuclideanSpace ℂ (Fin 2), (3 : ℝ) ^ 2 ∂(fubiniStudyMeasure 2)) = 9) ∧
    ((∫ z : EuclideanSpace ℂ (Fin 1),
        -Real.log (fubiniStudyAffineSectionNorm 1 z) ∂(fubiniStudyMeasure 1)) = 1 / 2 ∧
      (∫ z : EuclideanSpace ℂ (Fin 2),
        -Real.log (fubiniStudyAffineSectionNorm 2 z) ∂(fubiniStudyMeasure 2)) = 3 / 4 ∧
      (∫ z : EuclideanSpace ℂ (Fin 3),
        -Real.log (fubiniStudyAffineSectionNorm 3 z) ∂(fubiniStudyMeasure 3)) = 11 / 12 ∧
      fubiniStudySelfIntersection 1 = 1 / 2 ∧ fubiniStudySelfIntersection 2 = 5 / 4 ∧
      fubiniStudySelfIntersection 3 = 13 / 6 ∧
      (∫ t in (0 : ℝ)..1, Real.log t * betaDensity 1 1 t) = -(3 / 2 : ℝ) ∧
      (∫ t in (0 : ℝ)..1, Real.log t * betaDensity 2 0 t) = -(1 / 2 : ℝ)) := by
  have hvol : blownUpSurfaceCone.arakelovVol (blowupPullback (2, 3)) = 12 := by
    have hv := birational_positive_volume_eq p1ArithCone blownUpSurfaceCone
      blowupPullback blowupPushforward
      (fun {A} hA ↦ by
        rcases (mem_nonnegPairCone A).mp hA with ⟨h1, h2⟩
        rw [blownUpSurfaceCone_nefCone, mem_blownUpSurfaceNefCone, blowupPullback_apply]
        exact ⟨h1, h2, le_rfl, by linarith, by linarith⟩)
      (fun {D} hD ↦ by
        rcases (mem_nonnegPairCone D).mp hD with ⟨h1, h2⟩
        rw [blownUpSurfaceCone_effCone, mem_blownUpSurfaceEffCone, blowupPullback_apply]
        exact ⟨h1, h2, by linarith⟩)
      (fun A ↦ by
        simp only [ArithIntersectionCone.selfInter_apply, blownUpSurfaceCone_inter,
          blownUpSurfaceInter_apply, p1ArithCone, p1Inter_apply, blowupPullback_apply]; ring)
      (fun {A'} h ↦ (mem_nonnegPairCone _).mpr (by
        rw [blownUpSurfaceCone_nefCone, mem_blownUpSurfaceNefCone] at h; exact ⟨h.1, h.2.1⟩))
      (fun {D'} h ↦ (mem_nonnegPairCone _).mpr (by
        rw [blownUpSurfaceCone_effCone, mem_blownUpSurfaceEffCone] at h; exact ⟨h.1, h.2.1⟩))
      isBirationalArithMorphism_blowup.1.2
      (fun {A'} _ ↦ by
        simp only [ArithIntersectionCone.selfInter_apply, blownUpSurfaceCone_inter,
          blownUpSurfaceInter_apply, p1ArithCone, p1Inter_apply, blowupPushforward_apply]
        nlinarith [sq_nonneg A'.2.2]) (2, 3)
    have hnef : ((2 : ℝ), (3 : ℝ)) ∈ p1ArithCone.nefCone :=
      (mem_nonnegPairCone _).mpr ⟨by norm_num, by norm_num⟩
    rw [hv, p1ArithCone.arakelovVol_of_nef hnef, ArithIntersectionCone.selfInter_apply]
    change projectiveSpaceInter 2 (fun _ ↦ (2, 3)) = 12; rw [p1Inter_apply]; norm_num
  have hst := bgsStiefelConst_lowDim
  refine ⟨⟨by simp [MultilinearMap.evalDiag_apply, blownUpSurfaceInter_apply]; norm_num,
    by rw [MultilinearMap.evalDiag_apply, p1Inter_apply]; norm_num,
    by simp [blownUpSurfaceInter_apply], hvol⟩,
    ⟨(integrable_and_integral_fubiniStudyTopDensity (n := 1) le_rfl).2,
     (integrable_and_integral_fubiniStudyTopDensity (n := 2) (by omega)).2,
     (integrable_and_integral_fubiniStudyTopDensity (n := 3) (by omega)).2,
     by simpa [show (3 : ℝ) ^ 2 = 9 by norm_num] using
       (chernWeil_projective_fubiniStudy_deg (n := 2) (by omega) 3).2.2⟩,
    ⟨by rw [(integral_neg_log_fubiniStudyAffineSectionNorm (n := 1) le_rfl).2.1, hst.1],
     by rw [(integral_neg_log_fubiniStudyAffineSectionNorm (n := 2) (by omega)).2.1, hst.2.1],
     by rw [(integral_neg_log_fubiniStudyAffineSectionNorm (n := 3) (by omega)).2.1, hst.2.2],
     fubiniStudySelfIntersection_one, fubiniStudySelfIntersection_two,
     fubiniStudySelfIntersection_three,
     by rw [integral_log_mul_betaDensity (k := 1) le_rfl 1]
        simp only [harmonic_succ, harmonic_zero]; norm_num,
     by rw [integral_log_mul_betaDensity (k := 2) (by omega) 0]
        simp only [harmonic_succ, harmonic_zero]; norm_num⟩⟩
/-- **Concrete `0`-Binder Drop-One Sharpness Bounds** proving non-redundancy of exceptional
vanishing ($E^2 = -1$), birationality ($\deg = 1$ vs $\deg = 2$), Chern–Weil $dd^c$-exactness,
and sharpness of the BGS Stiefel constant $\sigma_n$. -/
theorem chowHyperplane_sharpness_bounds :
    (∀ t : ℝ, t ≠ 0 →
      blownUpSurfaceInter.evalDiag (blowupPullback (2, 3) + t • ((0 : ℝ), 0, 1)) <
        (projectiveSpaceInter 2).evalDiag (2, 3)) ∧
    (((2 : ℝ) • chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
        (fubiniStudyHyperplaneClass 1) = 1 ∧
      ((2 : ℝ) • chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
        (fubiniStudyHyperplaneClass 1) ≠
        (chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
          (fubiniStudyHyperplaneClass 1)) ∧
    (truncatedComplexInt 3 ((truncatedHyperplane 3 + truncatedHyperplane 3) ^ 2) = 4 ∧
      truncatedComplexInt 3 ((truncatedHyperplane 3 + truncatedHyperplane 3) ^ 2) ≠
        truncatedComplexInt 3 (truncatedHyperplane 3 ^ 2)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ κ : ℝ, κ < bgsStiefelConst n →
      (∫ z : EuclideanSpace ℂ (Fin n),
        Real.log (fubiniStudyAffineSectionNorm n z) ∂(fubiniStudyMeasure n)) + κ < 0) := by
  have hsq : truncatedComplexInt 3 ((truncatedHyperplane 3 + truncatedHyperplane 3) ^ 2) = 4 := by
    rw [show (truncatedHyperplane 3 + truncatedHyperplane 3) ^ 2 =
        (4 : ℕ) • (truncatedHyperplane 3 ^ 2) by rw [nsmul_eq_mul]; push_cast; ring,
      map_nsmul, truncatedComplexInt_hyperplane_pow (by omega)]; norm_num
  have hfs2 : ((2 : ℝ) • chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
      (fubiniStudyHyperplaneClass 1) = 1 := by
    rw [MultilinearMap.evalDiag_apply, smul_apply, smul_eq_mul, ← MultilinearMap.evalDiag_apply,
      chowArithmeticPairing_fubiniStudyHyperplaneClass_one]; norm_num
  refine ⟨fun t ht ↦ ?_,
    ⟨hfs2, by rw [hfs2, chowArithmeticPairing_fubiniStudyHyperplaneClass_one]; norm_num⟩,
    ⟨hsq, by rw [hsq, truncatedComplexInt_hyperplane_pow (by omega)]; norm_num⟩,
    fun n hn κ hκ ↦ by rw [(integral_neg_log_fubiniStudyAffineSectionNorm hn).2.2]; linarith⟩
  rw [show blownUpSurfaceInter.evalDiag (blowupPullback (2, 3) + t • ((0 : ℝ), 0, 1)) =
      12 - t ^ 2 by simp [MultilinearMap.evalDiag_apply, blownUpSurfaceInter_apply]; ring,
    chowHyperplane_ground_realizations.1.2.1]; nlinarith [sq_pos_of_ne_zero ht]
end GroundRealizationsAndSharpness
end PaperLib.AlgebraicGeometry.Arithmetic.Arakelov
