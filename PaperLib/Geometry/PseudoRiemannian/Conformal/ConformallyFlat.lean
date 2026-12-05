module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.QuadraticMap
import TauCeti.Analysis.InnerProductSpace.Euclidean.RadialContraction
import TauCeti.Analysis.ODE.Frobenius
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Locally Conformally Flat Pseudo-Riemannian Metrics and the 3D Weyl–Schouten Theorem
Arbitrary-signature conformal flatness, 3D Weyl vanishing, Frobenius flattening, and 3D witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold Set
open TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section ManifoldAPI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
local notation "Triv" => CovariantDerivative.trivial ℝ
private lemma curvatureTensor_eq_of_metric_eq
    {g₁ g₂ : ContMDiffNondegenerateMetric (I := I) (M := M)} (h : g₁ = g₂) (x : M) :
    g₁.leviCivitaConnection.curvatureTensor x = g₂.leviCivitaConnection.curvatureTensor x := by
  subst h; rfl

/-- `g` is locally conformally flat if near every `x` some smooth positive `Θ^2 g` is flat. -/
def IsLocallyConformallyFlat (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, ∃ (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y),
    ∀ᶠ y in 𝓝 x, (g.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection.curvatureTensor y = 0

/-- Definitional unfolding of `IsLocallyConformallyFlat`. -/
theorem isLocallyConformallyFlat_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.IsLocallyConformallyFlat ↔
      ∀ x : M, ∃ (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y),
        ∀ᶠ y in 𝓝 x, (g.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection.curvatureTensor y = 0 :=
  Iff.rfl

theorem isLocallyConformallyFlat_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.IsLocallyConformallyFlat ↔
      ∀ x : M, ∃ (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y),
        ∀ᶠ y in 𝓝 x, (g.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection.curvatureTensor y = 0 :=
  Iff.rfl

/-- Every flat smooth nondegenerate metric is locally conformally flat (with factor `1`). -/
theorem isLocallyConformallyFlat_of_curvatureTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (h : ∀ x : M, g.leviCivitaConnection.curvatureTensor x = 0) : g.IsLocallyConformallyFlat :=
  fun _ ↦ ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos, Eventually.of_forall fun y ↦
    (curvatureTensor_eq_of_metric_eq g.conformalScale_one y).trans (h y)⟩

/-- Three-dimensional Minkowski space `(ℝ^{2, 1}, minkowskiMetric3)` is locally conformally flat. -/
theorem isLocallyConformallyFlat_minkowskiMetric3 :
    TauCeti.Manifold.minkowskiMetric3.IsLocallyConformallyFlat :=
  isLocallyConformallyFlat_of_curvatureTensor_eq_zero _ fun x ↦
    let m := TauCeti.Manifold.minkowskiMetric3
    have h0 : m.IsLeviCivitaConnection (CovariantDerivative.leviCivitaConnection
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
      ⟨isMetricCompatible_iff_derivBilinearTensor_eq_zero.2
        ((isParallelBilin_iff_derivBilinearTensor_eq_zero _ _).1
          minkowskiMetric3_parallelBilin_witnesses.1), torsion_leviCivitaConnection_eq_zero _⟩
    (m.leviCivitaConnection.curvatureTensor_congr (fun _ hσ y ↦ ContinuousLinearMap.ext fun v ↦
      m.isLeviCivitaConnection_leviCivitaConnection.uniqueness h0
        ((hσ y).mdifferentiableAt (by simp)) v) x).trans
      (curvatureTensor_leviCivitaConnection_model_space x)

/-- Smooth positive conformal rescalings preserve local conformal flatness. -/
theorem IsLocallyConformallyFlat.conformalScale {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsLocallyConformallyFlat) {Ξ : M → ℝ} (hΞ : ContMDiff I 𝓘(ℝ) ∞ Ξ)
    (hΞ_pos : ∀ y, 0 < Ξ y) : (g.conformalScale Ξ hΞ hΞ_pos).IsLocallyConformallyFlat := fun x ↦ by
  obtain ⟨Θ, hΘ, hΘ_pos, hflat⟩ := hg x
  have hΘΞ : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ Θ y / Ξ y := hΘ.div₀ hΞ fun y ↦ (hΞ_pos y).ne'
  have heq : (g.conformalScale Ξ hΞ hΞ_pos).conformalScale (fun y ↦ Θ y / Ξ y) hΘΞ
      (fun y ↦ div_pos (hΘ_pos y) (hΞ_pos y)) = g.conformalScale Θ hΘ hΘ_pos := by
    rw [g.conformalScale_conformalScale]; ext y u v; simp [div_mul_cancel₀ _ (hΞ_pos y).ne']
  exact ⟨_, hΘΞ, fun y ↦ div_pos (hΘ_pos y) (hΞ_pos y),
    hflat.mono fun y hy ↦ (curvatureTensor_eq_of_metric_eq heq y).trans hy⟩

@[simp]
theorem isLocallyConformallyFlat_conformalScale_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {Ξ : M → ℝ}
    (hΞ : ContMDiff I 𝓘(ℝ) ∞ Ξ) (hΞ_pos : ∀ y, 0 < Ξ y) :
    (g.conformalScale Ξ hΞ hΞ_pos).IsLocallyConformallyFlat ↔ g.IsLocallyConformallyFlat :=
  ⟨fun hg ↦ by simpa only [g.conformalScale_inv] using
    hg.conformalScale (hΞ.inv₀ fun y ↦ (hΞ_pos y).ne') fun y ↦ inv_pos.mpr (hΞ_pos y),
   fun hg ↦ hg.conformalScale hΞ hΞ_pos⟩

/-- Local conformal flatness depends only on the conformal equivalence class of `g`. -/
theorem IsLocallyConformallyFlat.of_areConformallyRelated
    {g g' : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsLocallyConformallyFlat) (hrel : AreConformallyRelated g' g) :
    g'.IsLocallyConformallyFlat := by
  rw [areConformallyRelated_def] at hrel; rcases hrel with ⟨Ξ, hΞ, hΞ_pos, rfl⟩
  exact hg.conformalScale hΞ hΞ_pos

section LocalIsometryCurvature
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  {g₁ : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g₂ : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
local notation "df" => mfderiv I J f
local notation "pb" => VectorField.mpullback I J f
omit [T2Space M] in
private lemma IsLocalIsometry.exists_mpullback_section (hf : g₁.IsLocalIsometry g₂ f) {x : M}
    (u : TangentSpace I x) : ∃ X : Π y : N, TangentSpace J y, CMDiff ∞ (T% X) ∧
      CMDiff ∞ (T% (pb X)) ∧ X (f x) = df x u ∧ pb X x = u := by
  obtain ⟨X, hX, hXu⟩ := exists_contMDiff_section_eq J F ∞ (df x u)
  exact ⟨X, hX, hX.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (by simp), hXu,
    by rw [VectorField.mpullback_apply, hXu, (hf.isInvertible_mfderiv x).inverse_apply_self]⟩

private lemma IsLocalIsometry.mfderiv_curvatureTensor (hf : g₁.IsLocalIsometry g₂ f) (x : M)
    (u v w : TangentSpace I x) : df x (g₁.leviCivitaConnection.curvatureTensor x u v w) =
      g₂.leviCivitaConnection.curvatureTensor (f x) (df x u) (df x v) (df x w) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  let c₁ := g₁.leviCivitaConnection; let c₂ := g₂.leviCivitaConnection
  have h₁ := g₁.isLeviCivitaConnection_leviCivitaConnection
  have h₂ := g₂.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨X, hX, hX', hXu, hxX⟩ := hf.exists_mpullback_section u
  obtain ⟨Y, hY, hY', hYv, hxY⟩ := hf.exists_mpullback_section v
  obtain ⟨Z, hZ, hZ', hZw, hxZ⟩ := hf.exists_mpullback_section w
  have md {A : Π y : N, TangentSpace J y} (hA : CMDiff ∞ (T% A)) (z : N) :
      MDiffAt (T% A) z := (hA z).mdifferentiableAt (by simp)
  have hp {A B : Π y : N, TangentSpace J y} (hB : CMDiff ∞ (T% B)) :
      (fun y ↦ c₁ (pb B) y (pb A y)) = pb (fun z ↦ c₂ B z (A z)) := funext fun y ↦
    hf.mpullback_apply_mpullback_of_isLeviCivitaConnection h₁ h₂ (md hB (f y))
  rw [← hXu, ← hYv, ← hZw, ← hxX, ← hxY, ← hxZ, c₁.curvatureTensor_apply x hX' hY' hZ',
    c₂.curvatureTensor_apply (f x) hX hY hZ, curvatureOperator_apply, curvatureOperator_apply,
    hp hZ, hp hZ, (VectorField.mpullback_mlieBracket (md hX (f x)) (md hY (f x))
      hf.contMDiff.contMDiffAt (by simp)).symm, map_sub, map_sub,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h₁ h₂ (md (c₂.contMDiff_apply hY
      (by simpa using hZ)) (f x)), hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h₁ h₂
      (md (c₂.contMDiff_apply hX (by simpa using hZ)) (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h₁ h₂ (md hZ (f x)),
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]

private lemma IsLocalIsometry.curvatureTensor_eq_zero_iff (hf : g₁.IsLocalIsometry g₂ f) (x : M) :
    g₁.leviCivitaConnection.curvatureTensor x = 0 ↔
      g₂.leviCivitaConnection.curvatureTensor (f x) = 0 := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; have hmf (v) : df x v = e v := by rw [← he]; rfl
  exact ⟨fun h ↦ by ext u v w; rw [← e.apply_symm_apply u, ← e.apply_symm_apply v,
      ← e.apply_symm_apply w, ← hmf, ← hmf, ← hmf, ← hf.mfderiv_curvatureTensor x, h]; simp,
    fun h ↦ by ext u v w; apply e.injective; rw [← hmf, hf.mfderiv_curvatureTensor x, h]; simp⟩

private lemma IsLocalIsometry.schoutenTensor_apply (hf : g₁.IsLocalIsometry g₂ f) (x : M)
    (u v : TangentSpace I x) : g₁.schoutenTensor g₁.leviCivitaConnection x u v =
      g₂.schoutenTensor g₂.leviCivitaConnection (f x) (df x u) (df x v) := by
  let c₁ := g₁.leviCivitaConnection; let c₂ := g₂.leviCivitaConnection
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; have hmf (a) : df x a = e a := by rw [← he]; rfl
  have hRic (a b) : c₁.ricciTensor x a b = c₂.ricciTensor (f x) (e a) (e b) := by
    rw [c₁.ricciTensor_apply, c₂.ricciTensor_apply, (show ((c₂.curvatureTensor (f x)).flip
        (e a)).flip (e b) = e.toLinearEquiv.conj (((c₁.curvatureTensor x).flip a).flip b) from
      LinearMap.ext fun w ↦ by simpa [LinearEquiv.conj_apply, hmf] using
        (hf.mfderiv_curvatureTensor x (e.symm w) a b).symm), LinearMap.trace_conj']
  rw [g₁.schoutenTensor_apply, g₂.schoutenTensor_apply, e.toLinearEquiv.finrank_eq, hmf, hmf,
    hRic, g₁.scalarCurvature_def, g₂.scalarCurvature_def, (show c₁.ricciTensor x =
      LinearMap.BilinForm.comp (c₂.ricciTensor (f x)) e.toLinearMap e.toLinearMap from by
        ext a b; exact hRic a b),
    (LinearMap.BilinForm.metricTrace_isometry (g₁.nondegenerate x) (g₂.nondegenerate (f x))
      (c₂.ricciTensor (f x)) e.toLinearEquiv fun a b ↦ by
        simpa [hmf] using hf.apply_mfderiv x a b).symm, ← hmf, ← hmf, hf.apply_mfderiv x]

private lemma IsLocalIsometry.weylTensor_apply (hf : g₁.IsLocalIsometry g₂ f) (x : M)
    (u v w z : TangentSpace I x) : g₁.weylTensor g₁.leviCivitaConnection x u v w z =
      g₂.weylTensor g₂.leviCivitaConnection (f x) (df x u) (df x v) (df x w) (df x z) := by
  simp only [ContMDiffNondegenerateMetric.weylTensor_apply, riemannTensor_apply,
    kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply, ← hf.apply_mfderiv x,
    hf.mfderiv_curvatureTensor x, hf.schoutenTensor_apply x]

private lemma IsLocalIsometry.cottonTensor_apply (hf : g₁.IsLocalIsometry g₂ f) (x : M)
    (u v w : TangentSpace I x) : g₁.cottonTensor g₁.leviCivitaConnection x u v w =
      g₂.cottonTensor g₂.leviCivitaConnection (f x) (df x u) (df x v) (df x w) := by
  let c₁ := g₁.leviCivitaConnection; let c₂ := g₂.leviCivitaConnection
  have h₁ := g₁.isLeviCivitaConnection_leviCivitaConnection
  have h₂ := g₂.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨X, hX, hX', hXu, hxX⟩ := hf.exists_mpullback_section u
  obtain ⟨Y, hY, hY', hYv, hxY⟩ := hf.exists_mpullback_section v
  obtain ⟨Z, hZ, hZ', hZw, hxZ⟩ := hf.exists_mpullback_section w
  have hdP (A B C : Π z : N, TangentSpace J z) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
      (hA' : CMDiff ∞ (T% (pb A))) (hB' : CMDiff ∞ (T% (pb B))) :
      g₁.derivSchoutenTensor c₁ x (pb A x) (pb B x) (pb C x) =
        g₂.derivSchoutenTensor c₂ (f x) (A (f x)) (B (f x)) (C (f x)) := by
    have hdA := (hA (f x)).mdifferentiableAt (by simp)
    have hdB := (hB (f x)).mdifferentiableAt (by simp)
    rw [g₁.derivSchoutenTensor_apply c₁ ((hA' x).mdifferentiableAt (by simp))
        ((hB' x).mdifferentiableAt (by simp)), g₂.derivSchoutenTensor_apply c₂ hdA hdB,
      (funext fun y ↦ by rw [hf.schoutenTensor_apply y, hf.mfderiv_apply_mpullback,
        hf.mfderiv_apply_mpullback]; rfl : (fun y ↦ g₁.schoutenTensor c₁ y (pb A y) (pb B y)) =
        (fun z ↦ g₂.schoutenTensor c₂ z (A z) (B z)) ∘ f),
      mvfderiv_comp x (g₂.mdifferentiableAt_schoutenTensor_apply c₂ hdA hdB)
        (hf.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
      hf.mfderiv_apply_mpullback, hf.mpullback_apply_mpullback_of_isLeviCivitaConnection h₁ h₂ hdA,
      hf.mpullback_apply_mpullback_of_isLeviCivitaConnection h₁ h₂ hdB, hf.schoutenTensor_apply x,
      hf.schoutenTensor_apply x, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback,
      hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]
  rw [← hXu, ← hYv, ← hZw, ← hxX, ← hxY, ← hxZ, g₁.cottonTensor_apply, g₂.cottonTensor_apply,
    hdP X Y Z hX hY hX' hY', hdP X Z Y hX hZ hX' hZ']
end LocalIsometryCurvature

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma restrictOpenTangentSpace_conformalScale
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) {Θ : M → ℝ}
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y) :
    (g.restrictOpenTangentSpace U).conformalScale (Θ ∘ Subtype.val)
        (hΘ.comp contMDiff_subtype_val) (fun z ↦ hΘ_pos z) =
      (g.conformalScale Θ hΘ hΘ_pos).restrictOpenTangentSpace U := by
  ext z u v; simp only [conformalScale_apply, restrictOpenTangentSpace_apply]; rfl

/-- Local conformal flatness is inherited by every open submanifold `U : Opens M`. -/
theorem IsLocallyConformallyFlat.restrictOpenTangentSpace
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsLocallyConformallyFlat) (U : Opens M) :
    (g.restrictOpenTangentSpace U).IsLocallyConformallyFlat := fun x ↦ by
  obtain ⟨Θ, hΘ, hΘ_pos, hflat⟩ := hg (x : M)
  refine ⟨Θ ∘ Subtype.val, hΘ.comp contMDiff_subtype_val, fun y ↦ hΘ_pos y, ?_⟩
  filter_upwards [continuous_subtype_val.tendsto x hflat] with y hy
  exact (curvatureTensor_eq_of_metric_eq (g.restrictOpenTangentSpace_conformalScale U hΘ hΘ_pos)
    y).trans (((g.conformalScale Θ hΘ hΘ_pos).isLocalIsometry_subtype_val
      U).curvatureTensor_eq_zero_iff y |>.2 hy)

private lemma exists_conformalScale_flat_of_open
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x₀ : U)
    {Θ₀ : U → ℝ} (hΘ₀ : ContMDiff I 𝓘(ℝ) ∞ Θ₀) (hΘ₀_pos : ∀ y : U, 0 < Θ₀ y)
    (hflatU : ∀ᶠ y : U in 𝓝 x₀, ((g.restrictOpenTangentSpace U).conformalScale Θ₀ hΘ₀
      hΘ₀_pos).leviCivitaConnection.curvatureTensor y = 0) :
    ∃ (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y : M, 0 < Θ y), ∀ᶠ y : M in 𝓝 (x₀ : M),
      (g.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection.curvatureTensor y = 0 := by
  classical
  obtain ⟨ρ, hρ_sub, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I)
    (U.isOpen.mem_nhds x₀.2)).mem_iff.1 (U.isOpen.mem_nhds x₀.2)
  let extΘ₀ : M → ℝ := fun z ↦ if hz : z ∈ U then Θ₀ ⟨z, hz⟩ else 1
  let Θ : M → ℝ := fun y ↦ 1 + ρ y * (extΘ₀ y - 1)
  have hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ := fun y ↦ by
    by_cases hyU : y ∈ U
    · exact contMDiffAt_const.add ((ρ.contMDiff y).mul ((contMDiffAt_subtype_iff.1 ((hΘ₀
        ⟨y, hyU⟩).congr_of_eventuallyEq (Eventually.of_forall fun z : U ↦ by
          dsimp only [Function.comp_def, extΘ₀]; rw [dite_eq_left z.2]))).sub contMDiffAt_const))
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (eventually_of_mem
        ((isClosed_tsupport (ρ : M → ℝ)).isOpen_compl.mem_nhds fun h ↦ hyU (hρ_sub h))
        fun z hz ↦ ?_)
      dsimp only [Θ]; rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, add_zero]
  have hΘ_pos : ∀ y : M, 0 < Θ y := fun y ↦ by
    dsimp only [Θ, extΘ₀]; by_cases hyU : y ∈ U
    · rw [dite_eq_left hyU]; rcases eq_or_lt_of_le (ρ.nonneg : 0 ≤ (ρ : M → ℝ) y) with h0 | hp
      · rw [← h0]; norm_num
      · nlinarith [ρ.le_one (x := y), mul_pos hp (hΘ₀_pos ⟨y, hyU⟩)]
    · rw [dite_eq_right hyU]; norm_num
  have hΘ_eq : ∀ᶠ y : U in 𝓝 x₀, Θ (y : M) = Θ₀ y := by
    filter_upwards [continuous_subtype_val.tendsto x₀ ρ.eventuallyEq_one] with y hy
    have hy1 : (ρ : M → ℝ) y = 1 := hy; dsimp only [Θ, extΘ₀]; rw [dite_eq_left y.2, hy1]; ring
  obtain ⟨W₀, hW₀_sub, hW₀_open, hx₀W₀⟩ := eventually_nhds_iff.1 (hΘ_eq.and hflatU)
  let W : Opens U := ⟨W₀, hW₀_open⟩; let gs := g.conformalScale Θ hΘ hΘ_pos
  let g₁ := gs.restrictOpenTangentSpace U
  let g₂ := (g.restrictOpenTangentSpace U).conformalScale Θ₀ hΘ₀ hΘ₀_pos
  have hW_eq : g₁.restrictOpenTangentSpace W = g₂.restrictOpenTangentSpace W := by
    dsimp only [g₁, gs]; rw [← g.restrictOpenTangentSpace_conformalScale U hΘ hΘ_pos]
    exact restrictOpenTangentSpace_eq_of_apply_eq _ fun z hz ↦ by
      ext u v; simp [g₂, conformalScale_apply, (hW₀_sub z hz).1]
  refine ⟨Θ, hΘ, hΘ_pos, ?_⟩
  filter_upwards [(U.isOpen.isOpenMap_subtype_val W₀ hW₀_open).mem_nhds ⟨x₀, hx₀W₀, rfl⟩] with y hy
  rcases hy with ⟨yU, hyW₀, rfl⟩
  rw [← (gs.isLocalIsometry_subtype_val U).curvatureTensor_eq_zero_iff yU,
    ← (g₁.isLocalIsometry_subtype_val W).curvatureTensor_eq_zero_iff ⟨yU, hyW₀⟩,
    curvatureTensor_eq_of_metric_eq hW_eq ⟨yU, hyW₀⟩,
    (g₂.isLocalIsometry_subtype_val W).curvatureTensor_eq_zero_iff]
  exact (hW₀_sub yU hyW₀).2

/-- `g` is locally conformally flat iff every point lies in `U : Opens M` where `Θ^2 g|_U` is
flat. -/
theorem isLocallyConformallyFlat_iff_forall_opens
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.IsLocallyConformallyFlat ↔
      ∀ x : M, ∃ (U : Opens M) (_ : x ∈ U) (Θ : U → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
        (hΘ_pos : ∀ y, 0 < Θ y), ∀ y : U, ((g.restrictOpenTangentSpace U).conformalScale Θ hΘ
          hΘ_pos).leviCivitaConnection.curvatureTensor y = 0 := by
  refine ⟨fun hg x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨Θ, hΘ, hΘ_pos, hflat⟩ := hg x
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := eventually_nhds_iff.1 hflat; let U : Opens M := ⟨V, hV_open⟩
    exact ⟨U, hxV, Θ ∘ Subtype.val, hΘ.comp contMDiff_subtype_val, fun y ↦ hΘ_pos y, fun y ↦
      (curvatureTensor_eq_of_metric_eq (g.restrictOpenTangentSpace_conformalScale U hΘ hΘ_pos)
        y).trans (((g.conformalScale Θ hΘ hΘ_pos).isLocalIsometry_subtype_val
          U).curvatureTensor_eq_zero_iff y |>.2 (hV_sub y y.2))⟩
  · obtain ⟨U, hxU, Θ₀, hΘ₀, hΘ₀_pos, hflatU⟩ := h x
    exact g.exists_conformalScale_flat_of_open U ⟨x, hxU⟩ hΘ₀ hΘ₀_pos (Eventually.of_forall hflatU)

/-- **Forward Weyl–Schouten (Weyl vanishing, `dim ≠ 2`)**: every locally conformally flat metric has
identically vanishing Weyl tensor. -/
theorem IsLocallyConformallyFlat.weylTensor_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsLocallyConformallyFlat) (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    g.weylTensor g.leviCivitaConnection x = 0 := by
  obtain ⟨Θ, hΘ, hΘ_pos, hflat⟩ := hg x
  have hW := (g.conformalScale Θ hΘ hΘ_pos).weylTensor_eq_zero_of_curvatureTensor_eq_zero
    _ x hflat.self_of_nhds
  rw [g.weylTensor_conformalScale Θ hΘ hΘ_pos hn x] at hW
  exact (smul_eq_zero.mp hW).resolve_left (pow_ne_zero 2 (hΘ_pos x).ne')

/-- **Forward Weyl–Schouten (Cotton vanishing, `dim ≥ 3`)**: every locally conformally flat metric
in dimension at least `3` has identically vanishing Cotton tensor. -/
theorem IsLocallyConformallyFlat.cottonTensor_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsLocallyConformallyFlat) (hn : 3 ≤ Module.finrank ℝ E) (x : M) :
    g.cottonTensor g.leviCivitaConnection x = 0 := by
  obtain ⟨Θ, hΘ, hΘ_pos, hflat⟩ := hg x; let gt := g.conformalScale Θ hΘ hΘ_pos
  have hP : ∀ᶠ y in 𝓝 x, gt.schoutenTensor gt.leviCivitaConnection y = 0 :=
    hflat.mono fun y hy ↦ gt.schoutenTensor_eq_zero_of_curvatureTensor_eq_zero _ y hy
  have hCt : gt.cottonTensor gt.leviCivitaConnection x = 0 := by
    ext a e b; have hd (u v w : TangentSpace I x) :
        gt.derivSchoutenTensor gt.leviCivitaConnection x u v w = 0 := by
      obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
      obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
      have h0 : (fun y ↦ gt.schoutenTensor gt.leviCivitaConnection y (X y) (Y y)) =ᶠ[𝓝 x]
          fun _ ↦ 0 := hP.mono fun y hy ↦ by simp [hy]
      rw [gt.derivSchoutenTensor_apply gt.leviCivitaConnection ((hX x).mdifferentiableAt (by simp))
        ((hY x).mdifferentiableAt (by simp)), h0.mvfderiv_eq, mvfderiv_const, hP.self_of_nhds]; simp
    simp [cottonTensor_apply, hd]
  ext a e b; have h := g.cottonTensor_conformalScale Θ hΘ hΘ_pos hn x a e b; dsimp only at h
  rw [h, hCt, (hg.conformalScale hΘ hΘ_pos).weylTensor_eq_zero (by omega) x]; simp

private lemma eq_zero_of_sum_weighted_fin_three {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 3) ℝ V) {ε : Fin 3 → ℝ} (hε : ∀ i, ε i ≠ 0)
    {T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hT : ∀ u v, ∑ i : Fin 3, ε i * T (b i) u v (b i) = 0) : T = 0 := by
  have hd₁ (u w z : V) : T u u w z = 0 := by linarith [h₁ u u w z]
  have hd₂ (u v w : V) : T u v w w = 0 := by linarith [h₂ u v w w]
  have hs (u v : V) : T u v v u = T v u u v := by linarith [h₁ u v v u, h₂ v u v u]
  have he (u v : V) : ε 0 * T (b 0) u v (b 0) + ε 1 * T (b 1) u v (b 1) +
      ε 2 * T (b 2) u v (b 2) = 0 := by simpa [Fin.sum_univ_three] using hT u v
  have r0 := he (b 0) (b 0); have r1 := he (b 1) (b 1); have r2 := he (b 2) (b 2)
  simp only [hd₁, mul_zero, zero_add, add_zero] at r0 r1 r2
  have s01 : T (b 0) (b 1) (b 1) (b 0) = 0 := by
    have hc : 2 * (ε 0 * (ε 1 * T (b 0) (b 1) (b 1) (b 0))) = 0 := by
      linear_combination ε 0 * r0 + ε 1 * r1 - ε 2 * r2 + ε 0 * ε 1 * hs (b 0) (b 1) +
        ε 0 * ε 2 * hs (b 0) (b 2) + ε 1 * ε 2 * hs (b 1) (b 2)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 hc).resolve_left
      two_ne_zero)).resolve_left (hε 0))).resolve_left (hε 1)
  have s02 : T (b 0) (b 2) (b 2) (b 0) = 0 := by
    rw [hs (b 1) (b 0), s01, mul_zero, zero_add] at r0
    exact hs (b 0) (b 2) ▸ (mul_eq_zero.1 r0).resolve_left (hε 2)
  have s12 : T (b 1) (b 2) (b 2) (b 1) = 0 := by
    rw [s02, mul_zero, zero_add] at r2; exact (mul_eq_zero.1 r2).resolve_left (hε 1)
  have m01 := he (b 0) (b 1); have m10 := he (b 1) (b 0); have m02 := he (b 0) (b 2)
  have m20 := he (b 2) (b 0); have m12 := he (b 1) (b 2); have m21 := he (b 2) (b 1)
  simp only [hd₁, hd₂, mul_zero, zero_add, add_zero] at m01 m10 m02 m20 m12 m21
  have _ := (mul_eq_zero.1 m01).resolve_left (hε 2)
  have _ := (mul_eq_zero.1 m10).resolve_left (hε 2)
  have _ := (mul_eq_zero.1 m02).resolve_left (hε 1)
  have _ := (mul_eq_zero.1 m20).resolve_left (hε 1)
  have _ := (mul_eq_zero.1 m12).resolve_left (hε 0)
  have _ := (mul_eq_zero.1 m21).resolve_left (hε 0)
  refine b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ b.ext fun l ↦ ?_
  simp only [LinearMap.zero_apply]; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first | exact hd₁ _ _ _ | exact hd₂ _ _ _ | assumption |
      rwa [h₁, neg_eq_zero] | rwa [h₂, neg_eq_zero] | rwa [h₁, h₂, neg_neg]

/-- **Three-dimensional vanishing of the Weyl tensor**: for any smooth connection `cov` compatible
with `g` in dimension `3`, `g.weylTensor cov x = 0`. -/
theorem IsMetricCompatible.weylTensor_eq_zero_of_finrank_eq_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov)
    (x : M) (hn : Module.finrank ℝ E = 3) : g.weylTensor cov x = 0 := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := by rw [TauCeti.finrank_tangentSpace, hn]
  obtain ⟨b₀, ε₀, hε₀, hb₀⟩ :=
    LinearMap.BilinForm.exists_pseudoOrthonormal_basis (g.symm x) (g.nondegenerate x)
  let e := finCongr hdim; let b := b₀.reindex e; let ε (i : Fin 3) := ε₀ (e.symm i)
  have hε2 (i : Fin 3) : ε i ^ 2 = 1 := hε₀ (e.symm i)
  have hε (i : Fin 3) : ε i ≠ 0 := fun h ↦ by simpa [h] using hε2 i
  have hdual (i : Fin 3) : (g x).toBilinForm.dualBasis (g.nondegenerate x) b i = ε i • b i :=
    congrFun ((LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate x) b
      (fun j ↦ ε j • b j)).2 fun p q ↦ by
        rw [ContinuousLinearMap.toBilinForm_apply, map_smul, smul_apply, smul_eq_mul,
          (by simpa [b, ε, e.symm.injective.eq_iff] using hb₀ (e.symm p) (e.symm q) :
            g x (b p) (b q) = if p = q then ε p else 0)]
        split_ifs with h1 h2 h2
        · subst h1; simp [← sq, hε2 p]
        · exact False.elim (h2 h1.symm)
        · exact False.elim (h1 h2.symm)
        · simp) i
  refine eq_zero_of_sum_weighted_fin_three b hε (g.weylTensor_antisymm_first cov x)
    (hcov.weylTensor_antisymm_last x) fun u v ↦ ?_
  simpa only [hdual, map_smul, LinearMap.smul_apply, smul_eq_mul] using
    g.sum_weylTensor_dualBasis_eq_zero cov x (by omega) b u v

/-- In dimension `3`, the lowered Riemann tensor of a metric-compatible connection is `P ⊙ g`. -/
theorem IsMetricCompatible.riemannTensor_eq_kulkarniNomizu_of_finrank_eq_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov)
    (x : M) (hn : Module.finrank ℝ E = 3) :
    g.riemannTensor cov x = kulkarniNomizu (g.schoutenTensor cov x) (g x).toBilinForm := by
  ext u v w z; simpa only [weylTensor_apply, LinearMap.zero_apply, sub_eq_zero] using
    congr($(hcov.weylTensor_eq_zero_of_finrank_eq_three x hn) u v w z)

/-- The quadratic RHS `Φ_η(u, v) = P_g(u, v) + η(u) η(v) - (1 / 2) η(η♯) g(u, v)` at `x`. -/
def conformalFlatteningBilin (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (η : TangentSpace I x →L[ℝ] ℝ) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  g.schoutenTensor g.leviCivitaConnection x + η.toLinearMap.smulRight η.toLinearMap -
    ((1 / 2 : ℝ) * η (g.sharp x η)) • (g x).toBilinForm

@[simp, grind =]
theorem conformalFlatteningBilin_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (η : TangentSpace I x →L[ℝ] ℝ) (u v : TangentSpace I x) :
    g.conformalFlatteningBilin x η u v =
      g.schoutenTensor g.leviCivitaConnection x u v + η u * η v -
        (1 / 2 : ℝ) * η (g.sharp x η) * g x u v := by
  simp only [conformalFlatteningBilin, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]

private lemma schoutenTensor_conformalScale_exp_apply
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hn : 3 ≤ Module.finrank ℝ E) (x : M) (u v : TangentSpace I x) :
    (g₀.conformalScale (fun y ↦ Real.exp (φ y)) (Real.contDiff_exp.comp_contMDiff hφ)
        (fun _ ↦ Real.exp_pos _)).schoutenTensor
        (g₀.conformalScale (fun y ↦ Real.exp (φ y)) (Real.contDiff_exp.comp_contMDiff hφ)
          (fun _ ↦ Real.exp_pos _)).leviCivitaConnection x u v =
      g₀.conformalFlatteningBilin x (mvfderiv I φ x) u v -
        g₀.leviCivitaConnection.hom Triv (mvfderiv I φ) x v u := by
  let Θ : M → ℝ := fun y ↦ Real.exp (φ y)
  have hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ := Real.contDiff_exp.comp_contMDiff hφ
  have hΘ_pos : ∀ y, 0 < Θ y := fun _ ↦ Real.exp_pos _; let g := g₀.conformalScale Θ hΘ hΘ_pos
  have hlog : logDerivForm (I := I) Θ = mvfderiv I φ := funext fun y ↦ by
    rw [logDerivForm_eq_mvfderiv_log ((hΘ y).mdifferentiableAt (by simp)) (hΘ_pos y).ne']; simp [Θ]
  have hsch := g₀.schoutenTensor_conformalScale Θ hΘ hΘ_pos hn x u v
  have hhom := g₀.hom_trivial_of_conformalScale Θ hΘ hΘ_pos
    (hlog ▸ mdifferentiableAt_logDerivForm hΘ (fun y ↦ (hΘ_pos y).ne') x) v u
  dsimp only at hsch hhom; rw [hlog] at hsch hhom
  rw [conformalTransitionTensor_apply, map_sub, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, g₀.sharp_conformalScale Θ hΘ hΘ_pos x, map_smul, smul_eq_mul,
    conformalScale_apply] at hhom
  have hΘ0 : Θ x ≠ 0 := (hΘ_pos x).ne'
  have hnorm : g x (g.sharp x (mvfderiv I φ x)) (g.sharp x (mvfderiv I φ x)) * g x u v =
      mvfderiv I φ x (g₀.sharp x (mvfderiv I φ x)) * g₀ x u v := by
    dsimp only [g]; rw [conformalScale_apply, g₀.sharp_conformalScale Θ hΘ hΘ_pos x, map_smul,
      map_smul, smul_apply, smul_eq_mul, smul_eq_mul, g₀.apply_sharp_apply,
      ContinuousLinearMap.coe_coe, conformalScale_apply]; field_simp [hΘ0]
  rw [(by rw [g₀.apply_comm x v u]; field_simp [hΘ0] : Θ x ^ 2 * g₀ x v u *
    ((Θ x ^ 2)⁻¹ * mvfderiv I φ x (g₀.sharp x (mvfderiv I φ x))) =
      mvfderiv I φ x (g₀.sharp x (mvfderiv I φ x)) * g₀ x u v)] at hhom
  change g.schoutenTensor g.leviCivitaConnection x u v = _
  dsimp only [g] at hnorm ⊢; rw [hsch, mul_assoc (1 / 2 : ℝ), hnorm, conformalFlatteningBilin_apply]
  linarith

/-- **Conformal flattening PDE (`n ≥ 3`)**: the Schouten tensor of `e^{2φ} g₀` vanishes at `x` iff
`(∇^{g₀}_v dφ)_x(u) = Φ_{dφ_x}(u, v)` for all `u, v ∈ T_x M`. -/
theorem schoutenTensor_conformalScale_exp_eq_zero_iff
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hn : 3 ≤ Module.finrank ℝ E) (x : M) :
    (g₀.conformalScale (fun y ↦ Real.exp (φ y)) (Real.contDiff_exp.comp_contMDiff hφ)
        (fun _ ↦ Real.exp_pos _)).schoutenTensor
        (g₀.conformalScale (fun y ↦ Real.exp (φ y)) (Real.contDiff_exp.comp_contMDiff hφ)
          (fun _ ↦ Real.exp_pos _)).leviCivitaConnection x = 0 ↔
      ∀ u v : TangentSpace I x,
        g₀.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (mvfderiv I φ) x v u =
          g₀.conformalFlatteningBilin x (mvfderiv I φ x) u v := by
  rw [LinearMap.ext_iff₂]; exact forall₂_congr fun u v ↦ by
    rw [LinearMap.zero_apply, LinearMap.zero_apply,
      g₀.schoutenTensor_conformalScale_exp_apply hφ hn x u v, sub_eq_zero, eq_comm]

/-- **Flatness criterion for `e^{2φ} g₀` (`n ≥ 3`)**: curvature of `e^{2φ} g₀` vanishes at `x` iff
`W_{g₀,x} = 0` and `φ` solves the conformal flattening equation at `x`. -/
theorem curvatureTensor_conformalScale_exp_eq_zero_iff
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hn : 3 ≤ Module.finrank ℝ E) (x : M) :
    (g₀.conformalScale (fun y ↦ Real.exp (φ y)) (Real.contDiff_exp.comp_contMDiff hφ)
        (fun _ ↦ Real.exp_pos _)).leviCivitaConnection.curvatureTensor x = 0 ↔
      g₀.weylTensor g₀.leviCivitaConnection x = 0 ∧
        ∀ u v : TangentSpace I x,
          g₀.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (mvfderiv I φ) x v u =
            g₀.conformalFlatteningBilin x (mvfderiv I φ x) u v := by
  rw [curvatureTensor_eq_zero_iff_weylTensor_eq_zero_and_schoutenTensor_eq_zero,
    g₀.schoutenTensor_conformalScale_exp_eq_zero_iff hφ hn x]
  refine and_congr ?_ Iff.rfl
  rw [g₀.weylTensor_conformalScale (fun y ↦ Real.exp (φ y)) (Real.contDiff_exp.comp_contMDiff hφ)
    (fun _ ↦ Real.exp_pos _) (by omega) x]
  exact ⟨fun h ↦ (smul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (Real.exp_ne_zero _)),
    fun h ↦ by simp [h]⟩

private lemma mvfderiv_flatteningDefect_sub_swap
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hn : 3 ≤ Module.finrank ℝ E) {x : M}
    (hW : g₀.weylTensor g₀.leviCivitaConnection x = 0)
    (hC : g₀.cottonTensor g₀.leviCivitaConnection x = 0)
    (hsol : ∀ u v : TangentSpace I x,
      g₀.leviCivitaConnection.hom Triv (mvfderiv I φ) x v u =
        g₀.conformalFlatteningBilin x (mvfderiv I φ x) u v)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    let ψ (y : M) (u v : TangentSpace I y) : ℝ :=
      g₀.leviCivitaConnection.hom Triv (mvfderiv I φ) y v u -
        g₀.conformalFlatteningBilin y (mvfderiv I φ y) u v
    mvfderiv I (fun y ↦ ψ y (X y) (Y y)) x (Z x) -
      mvfderiv I (fun y ↦ ψ y (X y) (Z y)) x (Y x) = 0 := by
  intro ψ; let Θ : M → ℝ := fun y ↦ Real.exp (φ y)
  have hΘ := Real.contDiff_exp.comp_contMDiff hφ
  let g := g₀.conformalScale Θ hΘ (fun _ ↦ Real.exp_pos _)
  have hP_eq (y : M) (u v : TangentSpace I y) :
      g.schoutenTensor g.leviCivitaConnection y u v = -ψ y u v := by
    have h := g₀.schoutenTensor_conformalScale_exp_apply hφ hn y u v
    dsimp only [ψ, g, Θ] at h ⊢; linarith
  have hPx : g.schoutenTensor g.leviCivitaConnection x = 0 :=
    (g₀.schoutenTensor_conformalScale_exp_eq_zero_iff hφ hn x).2 hsol
  have hCg : g.cottonTensor g.leviCivitaConnection x (X x) (Y x) (Z x) = 0 := by
    have hcot := g₀.cottonTensor_conformalScale Θ hΘ (fun _ ↦ Real.exp_pos _) hn x (X x) (Y x) (Z x)
    have hWg := g₀.weylTensor_conformalScale Θ hΘ (fun _ ↦ Real.exp_pos _) (by omega) x
    dsimp only at hcot hWg; rw [hC, hWg, hW, smul_zero] at hcot; simpa using hcot.symm
  have hd (W : Π y : M, TangentSpace I y) (hW' : CMDiff ∞ (T% W)) (v : TangentSpace I x) :
      g.derivSchoutenTensor g.leviCivitaConnection x (X x) (W x) v =
        -mvfderiv I (fun y ↦ ψ y (X y) (W y)) x v := by
    rw [g.derivSchoutenTensor_apply g.leviCivitaConnection ((hX x).mdifferentiableAt (by simp))
      ((hW' x).mdifferentiableAt (by simp)), hPx, (funext fun y ↦ hP_eq y (X y) (W y) :
        (fun y ↦ g.schoutenTensor g.leviCivitaConnection y (X y) (W y)) =
          -(fun y ↦ ψ y (X y) (W y))), mvfderiv_neg]; simp
  rw [cottonTensor_apply, hd Y hY (Z x), hd Z hZ (Y x)] at hCg; linarith
end ManifoldAPI

section ModelSpaceSolvability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "τ" => tangentSpaceCastModel 𝓘(ℝ, E)
local notation "Γm" => christoffelSecondKind
local notation "Mmetric" => ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E)
private def modelMetricCLM (g : Mmetric) (y : E) : E →L[ℝ] E →L[ℝ] ℝ := g y
local notation "gm" => modelMetricCLM
private lemma contDiff_modelMetricCLM (g : Mmetric) : ContDiff ℝ ∞ (gm g) :=
  contDiff_clm_apply_iff.2 fun a ↦ contDiff_clm_apply_iff.2 fun b ↦
    let hC (v : E) : CMDiff ∞ (T% (fun y : E ↦ (τ y).symm v)) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
    contMDiff_iff_contDiff.1 fun y ↦
      (contMDiffAt_totalSpace_iff.1 ((g.contMDiff y).clm_bundle_apply₂ (hC a y) (hC b y))).2

private lemma leviCivitaConnection_model_space_eq_christoffel (g : Mmetric) {V : E → E} {x : E}
    (hV : DifferentiableAt ℝ V x) (u : E) :
    τ x (g.leviCivitaConnection (fun y ↦ (τ y).symm (V y)) x ((τ x).symm u)) =
      fderiv ℝ V x u + Γm (gm g) x u (V x) := by
  let C (a : E) : Π y : E, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ a
  let V' : Π y : E, TangentSpace 𝓘(ℝ, E) y := V
  have hC (a : E) : MDiffAt (T% (C a)) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const a)
  have hgx := (contDiff_modelMetricCLM g).differentiable (by simp) x
  have hgc (y : E) (a b : TangentSpace 𝓘(ℝ, E) y) : g y a b = gm g y (τ y a) (τ y b) := rfl
  have hin (A B : Π y : E, TangentSpace 𝓘(ℝ, E) y) : (fun y ↦ g y (A y) (B y)) =
      fun y ↦ gm g y (τ y (A y)) (τ y (B y)) := funext fun y ↦ hgc y (A y) (B y)
  have hfd (f : E → ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) f x v = fderiv ℝ f x (τ x v) := by rw [mvfderiv_eq_fderiv]; rfl
  have hV' : MDiffAt (T% V') x := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hV
  let lhs := τ x (g.leviCivitaConnection V' x ((τ x).symm u))
  let rhs := fderiv ℝ V x u + Γm (gm g) x u (V x)
  change lhs = rhs; rw [← sub_eq_zero, ← (τ x).symm.map_eq_zero_iff]
  refine (g.nondegenerate x).1 _ fun w ↦ ?_; let w' := τ x w
  have hk := g.two_apply_leviCivitaConnection_eq_koszul (hC u) hV' (hC w')
  have hτ_id (y : E) (a : E) : τ y a = a := rfl
  rw [g.koszul_apply, hin, hin, hin, hfd, hfd, hfd, hgc, hgc, hgc, hgc,
    mlieBracket_const_left_model_space u V' x, mlieBracket_const_model_space u w' x,
    mlieBracket_const_right_model_space V' w' x] at hk; simp only [C, V', hτ_id] at hk
  rw [TauCeti.fderiv_bilin_apply hgx hV (differentiableAt_const w'),
    TauCeti.fderiv_bilin_apply hgx (differentiableAt_const w') (differentiableAt_const u),
    TauCeti.fderiv_bilin_apply hgx (differentiableAt_const u) hV] at hk
  simp only [fderiv_const_apply, map_zero, _root_.zero_apply, add_zero, _root_.neg_apply, map_neg]
    at hk
  have h2 := apply_christoffelSecondKind (g := gm g) (g.nondegenerate x) u (V x) w'
  rw [christoffelFirstKind_apply, TauCeti.fderiv_apply_apply_comm (Eventually.of_forall fun y a b ↦
    g.apply_comm y a b : ∀ᶠ y in 𝓝 x, ∀ a b, gm g y a b = gm g y b a) (V x) u w'] at h2
  rw [ContinuousLinearMap.toBilinForm_apply, hgc, ContinuousLinearEquiv.apply_symm_apply, map_sub,
    _root_.sub_apply]
  have hrhs : gm g x rhs w' = gm g x (fderiv ℝ V x u) w' + gm g x (Γm (gm g) x u (V x)) w' := by
    simp only [rhs, map_add, _root_.add_apply]
  change gm g x lhs w' - gm g x rhs w' = 0; change 2 * gm g x lhs w' = _ at hk
  have hcomm : gm g x u (fderiv ℝ V x w') = gm g x (fderiv ℝ V x w') u := g.apply_comm x _ _
  rw [hrhs] at *; rw [hcomm] at hk; linarith

private def flatteningSystemField (g : Mmetric) (p : E × ℝ × (E →L[ℝ] ℝ)) :
    E →L[ℝ] ℝ × (E →L[ℝ] ℝ) :=
  let P : E →L[ℝ] E →L[ℝ] ℝ := (g.schoutenTensor g.leviCivitaConnection p.1 :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ).toContinuousBilinearMap
  p.2.2.prod (ContinuousLinearMap.compL ℝ E E ℝ p.2.2 ∘L Γm (gm g) p.1 + P +
    p.2.2.smulRight p.2.2 - ((1 / 2 : ℝ) * p.2.2 ((gm g p.1).inverse p.2.2)) • gm g p.1)

private lemma flatteningSystemField_apply_snd (g : Mmetric) (p : E × ℝ × (E →L[ℝ] ℝ)) (u v : E) :
    (flatteningSystemField g p u).2 v = p.2.2 (Γm (gm g) p.1 u v) +
      g.schoutenTensor g.leviCivitaConnection p.1 ((τ p.1).symm u) ((τ p.1).symm v) +
      p.2.2 u * p.2.2 v - (1 / 2 : ℝ) * p.2.2 ((gm g p.1).inverse p.2.2) * gm g p.1 u v := by
  simp only [flatteningSystemField, ContinuousLinearMap.prod_apply, _root_.sub_apply,
    _root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; rfl

private lemma flatteningSystemField_apply_snd_comm (g : Mmetric) (p : E × ℝ × (E →L[ℝ] ℝ))
    (u v : E) : (flatteningSystemField g p u).2 v = (flatteningSystemField g p v).2 u := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hgc : gm g p.1 u v = gm g p.1 v u := g.apply_comm p.1 _ _
  rw [flatteningSystemField_apply_snd, flatteningSystemField_apply_snd,
    christoffelSecondKind_comm (g := gm g) (Eventually.of_forall fun z ↦ g.symm z) u v,
    hlc.isMetricCompatible.schoutenTensor_comm hlc.torsion p.1, hgc]; ring

private lemma contDiff_flatteningSystemField (g : Mmetric) :
    ContDiff ℝ ∞ (flatteningSystemField g) := by
  have hg := contDiff_modelMetricCLM g
  have hΓ : ContDiff ℝ ∞ (Γm (gm g)) := contDiff_iff_contDiffAt.2 fun y ↦
    contDiffAt_christoffelSecondKind hg.contDiffAt (by simp) (g.nondegenerate y)
  have hP : ContDiff ℝ ∞ fun y : E ↦ (g.schoutenTensor g.leviCivitaConnection y :
      TangentSpace 𝓘(ℝ, E) y →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y →ₗ[ℝ] ℝ).toContinuousBilinearMap :=
    contDiff_clm_apply_iff.2 fun a ↦ contDiff_clm_apply_iff.2 fun b ↦
      contMDiff_iff_contDiff.1 fun y ↦ g.contMDiffAt_schoutenTensor_apply g.leviCivitaConnection
        ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const y)
        ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const y)
  have hα : ContDiff ℝ ∞ (fun p : E × ℝ × (E →L[ℝ] ℝ) ↦ p.2.2) := contDiff_snd.snd
  have hsh : ContDiff ℝ ∞ (fun p : E × ℝ × (E →L[ℝ] ℝ) ↦ (gm g p.1).inverse p.2.2) :=
    ((contDiff_iff_contDiffAt.2 fun y ↦ (g.isInvertible y).contDiffAt_map_inverse.comp y
      hg.contDiffAt).comp contDiff_fst).clm_apply hα
  refine contDiff_clm_apply_iff.2 fun u ↦ (hα.clm_apply contDiff_const).prodMk
    (contDiff_clm_apply_iff.2 fun v ↦ ?_)
  change ContDiff ℝ ∞ fun p ↦ (flatteningSystemField g p u).2 v
  rw [(funext fun p ↦ flatteningSystemField_apply_snd g p u v : (fun p ↦
    (flatteningSystemField g p u).2 v) = fun p ↦ p.2.2 (Γm (gm g) p.1 u v) +
      (g.schoutenTensor g.leviCivitaConnection p.1 :
        TangentSpace 𝓘(ℝ, E) p.1 →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p.1 →ₗ[ℝ] ℝ).toContinuousBilinearMap
        u v + p.2.2 u * p.2.2 v -
      (1 / 2 : ℝ) * p.2.2 ((gm g p.1).inverse p.2.2) * gm g p.1 u v)]
  exact (((hα.clm_apply (((hΓ.comp contDiff_fst).clm_apply contDiff_const).clm_apply
    contDiff_const)).add (((hP.comp contDiff_fst).clm_apply contDiff_const).clm_apply
      contDiff_const)).add ((hα.clm_apply contDiff_const).mul
        (hα.clm_apply contDiff_const))).sub ((contDiff_const.mul (hα.clm_apply hsh)).mul
          (((hg.comp contDiff_fst).clm_apply contDiff_const).clm_apply contDiff_const))

private lemma hom_trivial_fderiv_model_space (g : Mmetric) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (y u v : E) : g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (mvfderiv 𝓘(ℝ, E) φ) y
        ((τ y).symm v) ((τ y).symm u) -
        g.conformalFlatteningBilin y (mvfderiv 𝓘(ℝ, E) φ y) ((τ y).symm u) ((τ y).symm v) =
      fderiv ℝ (fderiv ℝ φ) y u v - (flatteningSystemField g (y, φ y, fderiv ℝ φ y) u).2 v := by
  let U : Π z : E, TangentSpace 𝓘(ℝ, E) z := fun z ↦ (τ z).symm u
  have hU : MDiffAt (T% U) y :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const u)
  have hlc := leviCivitaConnection_model_space_eq_christoffel g (V := fun _ ↦ u) (x := y)
    (differentiableAt_const u) v
  simp only [fderiv_const_apply, _root_.zero_apply, zero_add,
    christoffelSecondKind_comm (g := gm g) (Eventually.of_forall fun z ↦ g.symm z) v u] at hlc
  have hhom := g.leviCivitaConnection.hom_apply (CovariantDerivative.trivial ℝ)
    ((ContMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞) (contMDiff_iff_contDiff.2 hφ)
      y).mdifferentiableAt (by simp)) hU ((τ y).symm v)
  rw [CovariantDerivative.trivial_apply, ((τ y).injective (by simpa [U] using hlc) :
    g.leviCivitaConnection U y ((τ y).symm v) = (τ y).symm (Γm (gm g) y u v))] at hhom
  change g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (mvfderiv 𝓘(ℝ, E) φ) y
    ((τ y).symm v) (U y) - _ = _
  have hfd (f : E → ℝ) (w : TangentSpace 𝓘(ℝ, E) y) :
      mvfderiv 𝓘(ℝ, E) f y w = fderiv ℝ f y (τ y w) := by rw [mvfderiv_eq_fderiv]; rfl
  have hmvy (w : E) : mvfderiv 𝓘(ℝ, E) φ y ((τ y).symm w) = fderiv ℝ φ y w := by
    rw [hfd, ContinuousLinearEquiv.apply_symm_apply]
  have hmv1 : mvfderiv 𝓘(ℝ, E) (fun z ↦ mvfderiv 𝓘(ℝ, E) φ z (U z)) y ((τ y).symm v) =
      fderiv ℝ (fderiv ℝ φ) y u v := by
    rw [hfd, ContinuousLinearEquiv.apply_symm_apply, (funext fun z ↦ by rw [mvfderiv_eq_fderiv]; rfl
      : (fun z ↦ mvfderiv 𝓘(ℝ, E) φ z (U z)) = fun z ↦ fderiv ℝ φ z u),
      fderiv_clm_apply (((hφ.contDiffAt (x := y)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).fderiv_right
        (m := 1) (by norm_num) |>.differentiableAt (by simp)) (differentiableAt_const u)]
    simpa using hφ.contDiffAt.isSymmSndFDerivAt (by simp) v u
  have hsharp :
      g.sharp y (mvfderiv 𝓘(ℝ, E) φ y) = (τ y).symm ((gm g y).inverse (fderiv ℝ φ y)) := by
    refine ((g.eq_sharp_iff y _ _).2 fun w ↦ ?_).symm
    change gm g y ((gm g y).inverse (fderiv ℝ φ y)) (τ y w) = _
    rw [ContinuousLinearMap.coe_coe, hfd φ w]
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (τ y w)) ((g.isInvertible y).self_apply_inverse _)
  have hg_uv : g y ((τ y).symm u) ((τ y).symm v) = gm g y u v := rfl
  rw [hhom, hmv1, hmvy, conformalFlatteningBilin_apply, flatteningSystemField_apply_snd,
    hmvy u, hmvy v, hsharp, hmvy, hg_uv]; ring

private lemma isFrobeniusIntegrableAt_flatteningSystemField (g : Mmetric)
    (hn : 3 ≤ Module.finrank ℝ E) {y : E} (hW : g.weylTensor g.leviCivitaConnection y = 0)
    (hC : g.cottonTensor g.leviCivitaConnection y = 0) (q : ℝ × (E →L[ℝ] ℝ)) :
    IsFrobeniusIntegrableAt (flatteningSystemField g) (y, q) := by
  let B := ContinuousLinearMap.snd ℝ ℝ (E →L[ℝ] ℝ) ∘L flatteningSystemField g (y, q)
  obtain ⟨φ, hφ, hφy, hDφ, hD2φ⟩ := exists_contDiff_apply_eq_fderiv_eq_fderiv_fderiv_eq y q.1 q.2 B
    (flatteningSystemField_apply_snd_comm g (y, q))
  refine isFrobeniusIntegrableAt_of_fderiv_apply_snd_comm (fun _ _ ↦ rfl)
    (flatteningSystemField_apply_snd_comm g)
    (hφ.contDiffAt.of_le (by simp)) hφy hDφ (fun u v ↦ by simp [hD2φ, B])
    fun u v w ↦ ?_
  let C (a : E) : Π z : E, TangentSpace 𝓘(ℝ, E) z := fun z ↦ (τ z).symm a
  have hCs (a : E) : CMDiff ∞ (T% (C a)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  let ψ (z : E) (a b : TangentSpace 𝓘(ℝ, E) z) : ℝ :=
    g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (mvfderiv 𝓘(ℝ, E) φ) z b a -
      g.conformalFlatteningBilin z (mvfderiv 𝓘(ℝ, E) φ z) a b
  have hdefect (a b : E) : (fun z ↦ (flatteningSystemField g (z, φ z, fderiv ℝ φ z) a).2 b) =
      fun z ↦ B a b - ψ z (C a z) (C b z) := funext fun z ↦ by
    have hh := hom_trivial_fderiv_model_space g hφ z a b; dsimp only [ψ, C]; rw [hh, hD2φ]; ring
  have hHy (a b : TangentSpace 𝓘(ℝ, E) y) :
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (mvfderiv 𝓘(ℝ, E) φ) y b a =
        g.conformalFlatteningBilin y (mvfderiv 𝓘(ℝ, E) φ y) a b := by
    have hh := hom_trivial_fderiv_model_space g hφ y (τ y a) (τ y b)
    rw [hφy, hDφ, hD2φ, show B (τ y a) (τ y b) - (flatteningSystemField g (y, q.1, q.2)
      (τ y a)).2 (τ y b) = 0 from sub_self _] at hh
    simpa [sub_eq_zero] using hh
  have hint := g.mvfderiv_flatteningDefect_sub_swap (contMDiff_iff_contDiff.2 hφ) hn hW hC hHy
    (hCs u) (hCs v) (hCs w)
  dsimp only at hint; rw [hdefect, hdefect, fderiv_const_sub, fderiv_const_sub]
  simp only [_root_.neg_apply, neg_inj]
  have hmv_eq (a b c : E) : fderiv ℝ (fun z ↦ ψ z (C a z) (C b z)) y c =
      mvfderiv 𝓘(ℝ, E) (fun z ↦ ψ z (C a z) (C b z)) y (C c y) := by rw [mvfderiv_eq_fderiv]; rfl
  rw [hmv_eq u v w, hmv_eq u w v]; exact sub_eq_zero.1 hint

/-- **Model-space Frobenius solvability of the conformal flattening system (`n ≥ 3`)**: where the
Weyl and Cotton tensors of `g` vanish near `x₀`, any jet `(c, α₀)` extends to a smooth solution `φ`
such that `e^{2φ} g` has vanishing curvature tensor near `x₀`. -/
theorem exists_eventually_curvatureTensor_conformalScale_exp_eq_zero_model_space
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E)) (hn : 3 ≤ Module.finrank ℝ E)
    {x₀ : E} (hW : ∀ᶠ y in 𝓝 x₀, g.weylTensor g.leviCivitaConnection y = 0)
    (hC : ∀ᶠ y in 𝓝 x₀, g.cottonTensor g.leviCivitaConnection y = 0) (c : ℝ) (α₀ : E →L[ℝ] ℝ) :
    ∃ (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ), φ x₀ = c ∧ fderiv ℝ φ x₀ = α₀ ∧ ∀ᶠ y in 𝓝 x₀,
      (g.conformalScale (fun z ↦ Real.exp (φ z))
        (Real.contDiff_exp.comp_contMDiff (contMDiff_iff_contDiff.2 hφ))
        (fun _ ↦ Real.exp_pos _)).leviCivitaConnection.curvatureTensor y = 0 := by
  let q₀ : ℝ × (E →L[ℝ] ℝ) := (c, α₀)
  obtain ⟨s, U, hU, hx₀U, hs, hs₀, -, hsol⟩ :=
    exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt (n := ⊤)
      ((contDiff_flatteningSystemField g).contDiffOn (s := univ) |>.of_le (by simp)) univ_mem
      (((continuous_fst.tendsto (x₀, q₀)).eventually (hW.and hC)).mono fun p hp ↦
        isFrobeniusIntegrableAt_flatteningSystemField g hn hp.1 hp.2 p.2)
  let σ : E → ℝ × (E →L[ℝ] ℝ) := fun x ↦ s (x, q₀); let V : Set E := (fun x ↦ (x, q₀)) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
  have hσ : ContDiffOn ℝ ∞ σ V :=
    (hs.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hx ↦ hx).of_le (by simp)
  have hσsol : ∀ x ∈ V, HasFDerivAt σ (flatteningSystemField g (x, σ x)) x :=
    fun x hx ↦ hsol (x, q₀) hx
  have hDφ₀ (x : E) (hx : x ∈ V) : fderiv ℝ (fun y ↦ (σ y).1) x = (σ x).2 :=
    ((hσsol x hx).fst.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)).fderiv
  have hD2φ₀ (x : E) (hx : x ∈ V) (u v : E) :
      fderiv ℝ (fderiv ℝ fun y ↦ (σ y).1) x u v = (flatteningSystemField g (x, σ x) u).2 v := by
    have hEq : fderiv ℝ (fun y ↦ (σ y).1) =ᶠ[𝓝 x] fun z ↦ (σ z).2 :=
      eventually_of_mem (hV.mem_nhds hx) hDφ₀
    rw [hEq.fderiv_eq, (hσsol x hx).snd.fderiv]; simp
  obtain ⟨χ, hχ, -, hχ₁, -, hχV⟩ :=
    (isCompact_singleton (x := x₀)).exists_contDiff_cutoff_eventuallyEq_one hV
      (singleton_subset_iff.2 hx₀U)
  let φ : E → ℝ := fun x ↦ χ x • (σ x).1
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiffOn_fst.comp hσ (mapsTo_univ _ _)).contDiff_smul_of_tsupport_subset hV hχ.contDiffOn hχV
  have hφφ₀ : ∀ᶠ y in 𝓝 x₀, φ =ᶠ[𝓝 y] fun y ↦ (σ y).1 :=
    ((hχ₁ x₀ rfl).eventually_nhds).mono fun _ hy ↦ hy.mono fun z hz ↦ by simp [φ, hz]
  refine ⟨φ, hφ, by rw [hφφ₀.self_of_nhds.eq_of_nhds]; simp [σ, hs₀, q₀],
    by rw [hφφ₀.self_of_nhds.fderiv_eq, hDφ₀ x₀ hx₀U]; simp [σ, hs₀, q₀], ?_⟩
  filter_upwards [hW, hφφ₀, hV.mem_nhds hx₀U] with y hyW hy hyV
  rw [g.curvatureTensor_conformalScale_exp_eq_zero_iff (contMDiff_iff_contDiff.2 hφ) hn y]
  refine ⟨hyW, fun u v ↦ ?_⟩
  have hh := hom_trivial_fderiv_model_space g hφ y (τ y u) (τ y v)
  rw [hy.fderiv.fderiv_eq, hD2φ₀ y hyV,
    (show (y, φ y, fderiv ℝ φ y) = (y, σ y) by rw [hy.eq_of_nhds, hy.fderiv_eq, hDφ₀ y hyV]),
    sub_self] at hh; simpa [sub_eq_zero] using hh
end ModelSpaceSolvability

section GlobalWeylSchouten
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
private def pullbackOpenMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    (f : E → U) (hf_sm : ContMDiff 𝓘(ℝ, E) I ∞ f)
    (hf_inv : ∀ z : E, (mfderiv 𝓘(ℝ, E) I f z).IsInvertible) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) where
  toContMDiffSection :=
    ⟨fun z ↦ (ContinuousLinearMap.precomp ℝ (mfderiv 𝓘(ℝ, E) I f z)).comp
        ((g.restrictOpenTangentSpace U (f z)).comp (mfderiv 𝓘(ℝ, E) I f z)),
      fun z ↦ Bundle.contMDiffAt_bilinearForm_pullback
        ((g.restrictOpenTangentSpace U).contMDiff (f z)) (by simpa using hf_sm z)⟩
  symm z := ⟨fun u v ↦ (g.restrictOpenTangentSpace U).apply_comm (f z) _ _⟩
  nondegenerate z := by
    obtain ⟨e, he⟩ := hf_inv z
    convert ((g.restrictOpenTangentSpace U).nondegenerate (f z)).congr e.symm.toLinearEquiv using 1
    ext u v; change (g.restrictOpenTangentSpace U (f z)) (mfderiv 𝓘(ℝ, E) I f z u)
      (mfderiv 𝓘(ℝ, E) I f z v) = (g.restrictOpenTangentSpace U (f z)) (e u) (e v); rw [← he]; rfl

/-- **Indefinite Weyl–Schouten Theorem (`n ≥ 3`)**: on a smooth boundaryless Hausdorff
pseudo-Riemannian manifold `(M, g)` of dimension `n ≥ 3`, `g` is locally conformally flat iff both
its Weyl and Cotton tensors vanish identically. -/
theorem isLocallyConformallyFlat_iff_weylTensor_eq_zero_and_cottonTensor_eq_zero [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hn : 3 ≤ Module.finrank ℝ E) :
    g.IsLocallyConformallyFlat ↔
      (∀ x : M, g.weylTensor g.leviCivitaConnection x = 0) ∧
        (∀ x : M, g.cottonTensor g.leviCivitaConnection x = 0) := by
  refine ⟨fun hg ↦ ⟨hg.weylTensor_eq_zero (by omega), hg.cottonTensor_eq_zero hn⟩, ?_⟩
  rintro ⟨hW, hC⟩ x₀; let e := extChartAt I x₀
  obtain ⟨r, hr, hball_sub⟩ := Metric.nhds_basis_ball.mem_iff.1
    (((toEuclidean (E := E)).symm.continuousAt (x := toEuclidean (e x₀))).preimage_mem_nhds
      (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact extChartAt_target_mem_nhds _))
  obtain ⟨Θ, hΘ_src, _, hΘ_symm, hΘ_eq⟩ :=
    TauCeti.exists_radialContraction_eq_openPartialHomeomorph (e x₀) (pow_pos (inv_pos.2 hr) 2)
  have hΘ_mem (z : E) : Θ z ∈ e.target := by
    have hb : Θ z ∈ Euclidean.ball (e x₀) r :=
      hΘ_eq ▸ TauCeti.radialContraction_mem_ball (e x₀) z hr
    rw [Euclidean.ball_eq_preimage, mem_preimage] at hb
    simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hball_sub hb
  let U : Opens M :=
    ⟨e.source ∩ e ⁻¹' Θ.target, isOpen_extChartAt_preimage' (I := I) x₀ Θ.open_target⟩
  have hx₀U : x₀ ∈ U := ⟨mem_extChartAt_source x₀, by
    change e x₀ ∈ Θ.target
    rw [← (by rw [hΘ_eq]; exact TauCeti.radialContraction_self _ _ : Θ (e x₀) = e x₀)]
    exact Θ.map_source (hΘ_src.symm ▸ mem_univ _)⟩
  let f : E → U := fun z ↦ ⟨e.symm (Θ z), e.map_target (hΘ_mem z), by
    simpa [e.right_inv (hΘ_mem z)] using Θ.map_source (hΘ_src.symm ▸ mem_univ z)⟩
  let f_inv : U → E := fun y ↦ Θ.symm (e (y : M))
  have hf_sm : ContMDiff 𝓘(ℝ, E) I ∞ f := (TauCeti.ContMDiff.subtypeVal_comp_iff U f).1
    ((contMDiffOn_extChartAt_symm (I := I) x₀).comp_contMDiff (contMDiff_iff_contDiff.2
      (hΘ_eq ▸ TauCeti.contDiff_radialContraction (e x₀) (by positivity))) hΘ_mem)
  have hf_inv_sm : ContMDiff I 𝓘(ℝ, E) ∞ f_inv := fun y ↦
    ((hΘ_symm.contDiffAt (Θ.open_target.mem_nhds y.2.2)).contMDiffAt.comp (y : M)
      ((contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).contMDiffAt
        (by simpa only [extChartAt_source] using
          (isOpen_extChartAt_source x₀).mem_nhds y.2.1))).comp y (contMDiff_subtype_val y)
  have hinv_f (z : E) : f_inv (f z) = z := by
    simp [f_inv, f, e.right_inv (hΘ_mem z), Θ.left_inv (hΘ_src.symm ▸ mem_univ z)]
  have hf_right (y : U) : f (f_inv y) = y :=
    Subtype.ext (by simp [f, f_inv, Θ.right_inv y.2.2, e.left_inv y.2.1])
  have hf_inv (z : E) : (mfderiv 𝓘(ℝ, E) I f z).IsInvertible :=
    (⟨⟨f, f_inv, hinv_f, hf_right⟩, hf_sm, hf_inv_sm⟩ : E ≃ₘ^∞⟮𝓘(ℝ, E), I⟯ U).isInvertible_mfderiv
      (by simp)
  let gE := pullbackOpenMetric g U f hf_sm hf_inv
  have hiso : gE.IsLocalIsometry (g.restrictOpenTangentSpace U) f :=
    ⟨hf_sm, hf_inv, fun _ _ _ ↦ rfl⟩
  have hiso' := (g.isLocalIsometry_subtype_val U).comp hiso
  obtain ⟨φE, hφE, -, -, hflatE⟩ :=
    gE.exists_eventually_curvatureTensor_conformalScale_exp_eq_zero_model_space hn
      (Eventually.of_forall fun z ↦ by
        ext a b c d; rw [hiso'.weylTensor_apply z, Function.comp_apply, hW (f z : M)]; simp)
      (Eventually.of_forall fun z ↦ by
        ext a b c; rw [hiso'.cottonTensor_apply z, Function.comp_apply, hC (f z : M)]; simp)
      (x₀ := e x₀) 0 0
  let ΘU : U → ℝ := fun y ↦ Real.exp (φE (f_inv y))
  have hΘU : ContMDiff I 𝓘(ℝ) ∞ ΘU :=
    Real.contDiff_exp.comp_contMDiff (hφE.contMDiff.comp hf_inv_sm)
  have hiso_sc : (gE.conformalScale (fun z ↦ Real.exp (φE z))
      (Real.contDiff_exp.comp_contMDiff hφE.contMDiff) (fun _ ↦ Real.exp_pos _)).IsLocalIsometry
      ((g.restrictOpenTangentSpace U).conformalScale ΘU hΘU (fun _ ↦ Real.exp_pos _)) f :=
    ⟨hf_sm, hf_inv, fun z _ _ ↦ by simp [conformalScale_apply, ΘU, hinv_f z, hiso.apply_mfderiv z]⟩
  have hfinv_x₀ : f_inv ⟨x₀, hx₀U⟩ = e x₀ := by
    rw [← (Subtype.ext (by simp [f, hΘ_eq, TauCeti.radialContraction_self,
      e.left_inv (mem_extChartAt_source x₀)]) : f (e x₀) = ⟨x₀, hx₀U⟩), hinv_f]
  refine g.exists_conformalScale_flat_of_open U ⟨x₀, hx₀U⟩ hΘU (fun _ ↦ Real.exp_pos _) ?_
  filter_upwards [(hf_inv_sm.continuous.continuousAt).tendsto (hfinv_x₀.symm ▸ hflatE)] with y hy
  rwa [← hf_right y, ← hiso_sc.curvatureTensor_eq_zero_iff]

/-- **Three-Dimensional Indefinite Weyl–Schouten Theorem**: on a smooth boundaryless Hausdorff
3-dimensional pseudo-Riemannian manifold `(M, g)` of arbitrary signature, `g` is locally conformally
flat if and only if its Cotton tensor vanishes identically. -/
theorem isLocallyConformallyFlat_iff_cottonTensor_eq_zero [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hn : Module.finrank ℝ E = 3) :
    g.IsLocallyConformallyFlat ↔ ∀ x : M, g.cottonTensor g.leviCivitaConnection x = 0 := by
  rw [g.isLocallyConformallyFlat_iff_weylTensor_eq_zero_and_cottonTensor_eq_zero hn.ge]
  exact and_iff_right fun x ↦ g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.weylTensor_eq_zero_of_finrank_eq_three x hn
end GlobalWeylSchouten

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace PseudoRiemannian.Conformal
section LorentzWarpedBenchmark
open TauCeti.Manifold
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "τ3" => tangentSpaceCastModel 𝓘(ℝ, E3)
local notation "b3" => EuclideanSpace.basisFun (Fin 3) ℝ
private def warpedBilinCLM (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  Real.exp (2 * x 1) • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0) +
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1) -
    Real.exp (-2 * x 1) • (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2)

private lemma warpedBilinCLM_apply (x u v : E3) : warpedBilinCLM x u v =
    Real.exp (2 * x 1) * (u 0 * v 0) + u 1 * v 1 - Real.exp (-2 * x 1) * (u 2 * v 2) := by
  simp only [warpedBilinCLM, _root_.sub_apply, _root_.add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]

private lemma warpedBilinCLM_nondeg (x : E3) : (warpedBilinCLM x).toBilinForm.Nondegenerate := by
  have hs : ∀ u : E3, (∀ v, (warpedBilinCLM x).toBilinForm u v = 0) → u = 0 := fun u hu ↦ by
    have h0 := hu (b3 0); have h1 := hu (b3 1); have h2 := hu (b3 2)
    simp only [ContinuousLinearMap.toBilinForm_apply, warpedBilinCLM_apply,
      EuclideanSpace.basisFun_apply] at h0 h1 h2
    ext i; fin_cases i
    · exact (mul_eq_zero.1 (show Real.exp (2 * x 1) * u 0 = 0 by simpa using h0)).resolve_left
        (Real.exp_ne_zero _)
    · simpa using h1
    · exact (mul_eq_zero.1 (show Real.exp (-2 * x 1) * u 2 = 0 by
        linarith [show -(Real.exp (-2 * x 1) * u 2) = 0 by simpa using h2])).resolve_left
        (Real.exp_ne_zero _)
  exact ⟨hs, fun v hv ↦ hs v fun u ↦ (show (warpedBilinCLM x).toBilinForm u v =
    (warpedBilinCLM x).toBilinForm v u from by
      simp only [ContinuousLinearMap.toBilinForm_apply, warpedBilinCLM_apply]; ring) ▸ hv u⟩

/-- The smooth 3D Lorentzian warped metric `g = e^{2 x₁} dx₀² + dx₁² - e^{-2 x₁} dx₂²` on `ℝ³`. -/
def lorentzWarpedMetric3 : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E3)) (M := E3) where
  toContMDiffSection := ⟨warpedBilinCLM, (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, E3))
    (V := TangentSpace 𝓘(ℝ, E3)) (W := fun x ↦ TangentSpace 𝓘(ℝ, E3) x →L[ℝ] ℝ) _).2 fun X hX ↦
    (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, E3)) (V := TangentSpace 𝓘(ℝ, E3))
      (W := Bundle.Trivial E3 ℝ) _).2 fun Y hY x ↦ by
    rw [contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, contMDiffAt_iff_contDiffAt.2 ?_⟩
    let fx (y : E3) := τ3 y (X y); let fy (y : E3) := τ3 y (Y y)
    have hfX := contMDiffAt_vectorSpace_iff_contDiffAt.1 (hX x)
    have hfY := contMDiffAt_vectorSpace_iff_contDiffAt.1 (hY x)
    have he (c : ℝ) : ContDiffAt ℝ ∞ (fun y : E3 ↦ Real.exp (c * y 1)) x :=
      Real.contDiff_exp.contDiffAt.comp x
        (contDiffAt_const.mul (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.contDiffAt)
    have hc (Z : E3 → E3) (hZ : ContDiffAt ℝ ∞ Z x) (i : Fin 3) :
        ContDiffAt ℝ ∞ (fun y : E3 ↦ Z y i) x :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hZ
    change ContDiffAt ℝ ∞ (fun y : E3 ↦ Real.exp (2 * y 1) * (fx y 0 * fy y 0) +
      fx y 1 * fy y 1 - Real.exp (-2 * y 1) * (fx y 2 * fy y 2)) x
    exact (((he 2).mul ((hc _ hfX 0).mul (hc _ hfY 0))).add
      ((hc _ hfX 1).mul (hc _ hfY 1))).sub ((he (-2)).mul ((hc _ hfX 2).mul (hc _ hfY 2)))⟩
  symm x := ⟨fun u v ↦ by
    change warpedBilinCLM x (τ3 x u) (τ3 x v) = warpedBilinCLM x (τ3 x v) (τ3 x u)
    simp only [warpedBilinCLM_apply]; ring⟩
  nondegenerate := warpedBilinCLM_nondeg

@[simp, grind =]
theorem lorentzWarpedMetric3_apply (x u v : E3) : lorentzWarpedMetric3 x u v =
    Real.exp (2 * x 1) * (u 0 * v 0) + u 1 * v 1 - Real.exp (-2 * x 1) * (u 2 * v 2) :=
  warpedBilinCLM_apply x u v

private def warpedGamma (x u v : E3) : E3 :=
  (u 0 * v 1 + u 1 * v 0) • b3 0 + (-Real.exp (2 * x 1) * (u 0 * v 0) - Real.exp (-2 * x 1) *
    (u 2 * v 2)) • b3 1 + (-(u 2 * v 1 + u 1 * v 2)) • b3 2

private lemma hasFDerivAt_exp_proj1 (c : ℝ) (x : E3) :
    HasFDerivAt (fun y : E3 ↦ Real.exp (c * y 1))
      (Real.exp (c * x 1) • (c • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ))) x :=
  ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).hasFDerivAt.const_mul c).exp

private lemma lorentzWarpedMetric3_lc_apply {V : E3 → E3} {x : E3} (hV : DifferentiableAt ℝ V x)
    (u : E3) : τ3 x (lorentzWarpedMetric3.leviCivitaConnection (fun y ↦ (τ3 y).symm (V y)) x
      ((τ3 x).symm u)) = fderiv ℝ V x u + warpedGamma x u (V x) := by
  rw [ContMDiffNondegenerateMetric.leviCivitaConnection_model_space_eq_christoffel
    lorentzWarpedMetric3 hV u]
  congr 1; let gm := ContMDiffNondegenerateMetric.modelMetricCLM lorentzWarpedMetric3
  have hd (a b c : E3) : fderiv ℝ (fun y : E3 ↦ gm y b c) x a =
      2 * a 1 * (Real.exp (2 * x 1) * (b 0 * c 0) + Real.exp (-2 * x 1) * (b 2 * c 2)) := by
    rw [(funext fun y ↦ warpedBilinCLM_apply y b c : (fun y : E3 ↦ gm y b c) = ((fun y : E3 ↦
        Real.exp (2 * y 1) * (b 0 * c 0)) + fun _ ↦ b 1 * c 1) - fun y : E3 ↦
        Real.exp (-2 * y 1) * (b 2 * c 2)),
      ((((hasFDerivAt_exp_proj1 2 x).mul_const (b 0 * c 0)).add (hasFDerivAt_const (b 1 * c 1)
        x)).sub ((hasFDerivAt_exp_proj1 (-2) x).mul_const (b 2 * c 2))).fderiv]
    simp only [_root_.sub_apply, _root_.add_apply, smul_apply, _root_.zero_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]; ring
  rw [← sub_eq_zero]; refine (warpedBilinCLM_nondeg x).1 _ fun w ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, _root_.sub_apply]
  have h2 := apply_christoffelSecondKind (g := gm) (warpedBilinCLM_nondeg x) u (V x) w
  have hg := (ContMDiffNondegenerateMetric.contDiff_modelMetricCLM lorentzWarpedMetric3
    ).differentiable (by simp) x
  have hev (a b c : E3) : fderiv ℝ gm x a b c = fderiv ℝ (fun y : E3 ↦ gm y b c) x a := by
    simpa [fderiv_const_apply] using (TauCeti.fderiv_bilin_apply hg
      (differentiableAt_const b) (differentiableAt_const c) a).symm
  rw [christoffelFirstKind_apply, hev u (V x) w, hev (V x) u w, hev w u (V x), hd, hd, hd] at h2
  have hgam : warpedBilinCLM x (warpedGamma x u (V x)) w =
      Real.exp (2 * x 1) * (u 0 * V x 1 * w 0 + u 1 * V x 0 * w 0 - u 0 * V x 0 * w 1) +
        Real.exp (-2 * x 1) * (u 2 * V x 1 * w 2 + u 1 * V x 2 * w 2 - u 2 * V x 2 * w 1) := by
    simp only [warpedGamma, warpedBilinCLM_apply, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.basisFun_apply, smul_eq_mul]; norm_num; ring
  change warpedBilinCLM x _ w = _ at h2; linarith

private lemma lorentzWarpedMetric3_schoutenTensor_basis (x : E3) (j k : Fin 3) :
    lorentzWarpedMetric3.schoutenTensor lorentzWarpedMetric3.leviCivitaConnection x
        ((τ3 x).symm (b3 j)) ((τ3 x).symm (b3 k)) =
      -2 * (b3 j 1 * b3 k 1) +
        (1 / 2 : ℝ) * lorentzWarpedMetric3 x ((τ3 x).symm (b3 j)) ((τ3 x).symm (b3 k)) := by
  let gw := lorentzWarpedMetric3; let lc := gw.leviCivitaConnection; let tx := (τ3 x).symm
  let X (i : Fin 3) : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun y ↦ (τ3 y).symm (b3 i)
  have hX (i : Fin 3) : CMDiff ∞ (T% (X i)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hdgam (p q : Fin 3) (w : E3) : fderiv ℝ (fun y : E3 ↦ warpedGamma y (b3 p) (b3 q)) x w =
      (-2 * w 1 * Real.exp (2 * x 1) * (b3 p 0 * b3 q 0) +
        2 * w 1 * Real.exp (-2 * x 1) * (b3 p 2 * b3 q 2)) • b3 1 := by
    rw [((((hasFDerivAt_const ((b3 p 0 * b3 q 1 + b3 p 1 * b3 q 0) • b3 0) x).add
        ((((hasFDerivAt_exp_proj1 2 x).neg.mul_const (b3 p 0 * b3 q 0)).sub
          ((hasFDerivAt_exp_proj1 (-2) x).mul_const (b3 p 2 * b3 q 2))).smul_const (b3 1))).add
        (hasFDerivAt_const ((-(b3 p 2 * b3 q 1 + b3 p 1 * b3 q 2)) • b3 2) x)).congr_of_eventuallyEq
          (f := fun y : E3 ↦ warpedGamma y (b3 p) (b3 q))
          (Eventually.of_forall fun _ ↦ rfl)).fderiv]
    simp only [_root_.sub_apply, _root_.neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      zero_add, add_zero, EuclideanSpace.coe_proj, smul_eq_mul]; congr 1; ring
  have hR (p q r : Fin 3) : τ3 x (lc.curvatureTensor x (tx (b3 p)) (tx (b3 q)) (tx (b3 r))) =
      fderiv ℝ (fun y : E3 ↦ warpedGamma y (b3 q) (b3 r)) x (b3 p) -
        fderiv ℝ (fun y : E3 ↦ warpedGamma y (b3 p) (b3 r)) x (b3 q) +
        warpedGamma x (b3 p) (warpedGamma x (b3 q) (b3 r)) -
        warpedGamma x (b3 q) (warpedGamma x (b3 p) (b3 r)) := by
    change τ3 x (lc.curvatureTensor x (X p x) (X q x) (X r x)) = _
    rw [lc.curvatureTensor_apply x (hX p) (hX q) (hX r), curvatureOperator_apply,
      show mlieBracket 𝓘(ℝ, E3) (X p) (X q) x = 0 from mlieBracket_const_model_space _ _ x,
      map_zero, sub_zero]
    have hst (s : Fin 3) : (fun y : E3 ↦ lc (X r) y (X s y)) =
        fun y ↦ (τ3 y).symm (warpedGamma y (b3 s) (b3 r)) := funext fun y ↦ (τ3 y).injective (by
      rw [lorentzWarpedMetric3_lc_apply (V := fun _ ↦ b3 r) (differentiableAt_const _) (b3 s),
        fderiv_const_apply, _root_.zero_apply, zero_add, ContinuousLinearEquiv.apply_symm_apply])
    have hd (s : Fin 3) : DifferentiableAt ℝ (fun y : E3 ↦ warpedGamma y (b3 s) (b3 r)) x := by
      dsimp only [warpedGamma]; exact ((differentiableAt_const _).add ((((hasFDerivAt_exp_proj1 2
        x).differentiableAt.neg.mul_const _).sub ((hasFDerivAt_exp_proj1 (-2)
        x).differentiableAt.mul_const _)).smul_const _)).add (differentiableAt_const _)
    rw [hst q, hst p, map_sub, lorentzWarpedMetric3_lc_apply (hd q) (b3 p),
      lorentzWarpedMetric3_lc_apply (hd p) (b3 q)]; abel
  let bx : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) x) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map tx.toLinearEquiv
  have hbx (i : Fin 3) : bx i = tx (b3 i) := rfl
  have hRic_b (p q : Fin 3) : lc.ricciTensor x (bx p) (bx q) = -2 * (b3 p 1 * b3 q 1) := by
    rw [lc.ricciTensor_eq_sum x bx, Fin.sum_univ_three]
    have hc (i : Fin 3) (w : TangentSpace 𝓘(ℝ, E3) x) :
        bx.repr w i = ((EuclideanSpace.basisFun (Fin 3) ℝ).repr (τ3 x w)) i := rfl
    simp_rw [hc, hbx, hR, hdgam, warpedGamma, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]; fin_cases p <;> fin_cases q <;> simp <;> ring
  have hScal : gw.scalarCurvature lc x = -2 := by
    let d : Fin 3 → TangentSpace 𝓘(ℝ, E3) x := fun i ↦ if i = 0 then Real.exp (-2 * x 1) • bx 0
      else if i = 1 then bx 1 else (-Real.exp (2 * x 1)) • bx 2
    have hgb (p q : Fin 3) : gw x (bx p) (bx q) =
        if p = q then ![Real.exp (2 * x 1), 1, -Real.exp (-2 * x 1)] p else 0 := by
      change lorentzWarpedMetric3 x (b3 p) (b3 q) = _
      fin_cases p <;> fin_cases q <;> simp [lorentzWarpedMetric3_apply]
    rw [gw.scalarCurvature_def, LinearMap.BilinForm.metricTrace_eq_sum_of_dual (gw.symm x)
      (gw.nondegenerate x) _ bx d fun p q ↦ by
        fin_cases p <;> fin_cases q <;> simp [d, hgb, ← Real.exp_add], Fin.sum_univ_three]
    simp only [d, ↓reduceIte, Fin.isValue, one_ne_zero, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, map_smul, smul_eq_mul, hRic_b 0 0, hRic_b 1 1, hRic_b 2 2,
      EuclideanSpace.basisFun_apply]; norm_num
  change gw.schoutenTensor lc x (bx j) (bx k) =
    -2 * (b3 j 1 * b3 k 1) + (1 / 2 : ℝ) * gw x (bx j) (bx k)
  rw [gw.schoutenTensor_apply, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin,
    hRic_b j k, hScal]; norm_num

/-- **Non-flatness of the 3D Lorentzian warped metric**: `lorentzWarpedMetric3` has nonvanishing
Cotton tensor at the origin (`Cot_0(e₀, e₀, e₁) = 2 ≠ 0`), hence is not locally conformally flat. -/
theorem not_isLocallyConformallyFlat_lorentzWarpedMetric3 :
    ¬ lorentzWarpedMetric3.IsLocallyConformallyFlat := by
  intro hflat; let gw := lorentzWarpedMetric3; let lc := gw.leviCivitaConnection
  let X (i : Fin 3) : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun y ↦ (τ3 y).symm (b3 i)
  have hX (i : Fin 3) : MDiffAt (T% (X i)) (0 : E3) :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const (b3 i))
  have hval := congrArg (fun T ↦ T (X 0 0) (X 0 0) (X 1 0))
    (hflat.cottonTensor_eq_zero (by simp) (0 : E3))
  simp only [LinearMap.zero_apply] at hval
  have hlc (i j : Fin 3) : lc (X i) (0 : E3) (X j 0) =
      (τ3 (0 : E3)).symm (warpedGamma (0 : E3) (b3 j) (b3 i)) := (τ3 (0 : E3)).injective (by
    rw [lorentzWarpedMetric3_lc_apply (V := fun _ ↦ b3 i) (differentiableAt_const _) (b3 j),
      fderiv_const_apply, _root_.zero_apply, zero_add, ContinuousLinearEquiv.apply_symm_apply])
  have hg10 : (τ3 (0 : E3)).symm (warpedGamma (0 : E3) (b3 1) (b3 0)) = X 0 0 :=
    (τ3 (0 : E3)).injective (by ext i; fin_cases i <;> simp [X, warpedGamma])
  have hg01 : (τ3 (0 : E3)).symm (warpedGamma (0 : E3) (b3 0) (b3 1)) = X 0 0 :=
    (τ3 (0 : E3)).injective (by ext i; fin_cases i <;> simp [X, warpedGamma])
  have hg00 : (τ3 (0 : E3)).symm (warpedGamma (0 : E3) (b3 0) (b3 0)) = -X 1 0 :=
    (τ3 (0 : E3)).injective (by rw [map_neg]; ext i; fin_cases i <;> simp [X, warpedGamma])
  have hf00 : (fun y : E3 ↦ gw.schoutenTensor lc y (X 0 y) (X 0 y)) =
      fun y ↦ (1 / 2 : ℝ) * Real.exp (2 * y 1) := funext fun y ↦ by
    rw [lorentzWarpedMetric3_schoutenTensor_basis y 0 0]
    change -2 * (b3 0 1 * b3 0 1) + (1 / 2 : ℝ) * gw y (b3 0) (b3 0) = _
    dsimp only [gw]; simp [lorentzWarpedMetric3_apply]
  have hf01 : (fun y : E3 ↦ gw.schoutenTensor lc y (X 0 y) (X 1 y)) = fun _ ↦ 0 := funext fun y ↦ by
    rw [lorentzWarpedMetric3_schoutenTensor_basis y 0 1]
    change -2 * (b3 0 1 * b3 1 1) + (1 / 2 : ℝ) * gw y (b3 0) (b3 1) = 0
    dsimp only [gw]; simp [lorentzWarpedMetric3_apply]
  have hd00 : mvfderiv 𝓘(ℝ, E3) (fun y : E3 ↦ (1 / 2 : ℝ) * Real.exp (2 * y 1)) (0 : E3) (X 1 0) =
      1 := by
    rw [(by rw [mvfderiv_eq_fderiv]; rfl : mvfderiv 𝓘(ℝ, E3) (fun y : E3 ↦
        (1 / 2 : ℝ) * Real.exp (2 * y 1)) (0 : E3) (X 1 0) = fderiv ℝ (fun y : E3 ↦
        (1 / 2 : ℝ) * Real.exp (2 * y 1)) (0 : E3) (b3 1)),
      ((hasFDerivAt_exp_proj1 2 (0 : E3)).const_mul (1 / 2 : ℝ)).fderiv]; simp
  rw [ContMDiffNondegenerateMetric.cottonTensor_apply, gw.derivSchoutenTensor_apply lc (hX 0)
    (hX 0) (X 1 0), gw.derivSchoutenTensor_apply lc (hX 0) (hX 1) (X 0 0), hf00, hd00, hf01,
    mvfderiv_const, _root_.zero_apply, hlc 0 1, hg10, hlc 0 0, hg00, hlc 1 0, hg01, map_neg,
    LinearMap.neg_apply] at hval
  simp only [X] at hval; rw [lorentzWarpedMetric3_schoutenTensor_basis 0 0 0,
    lorentzWarpedMetric3_schoutenTensor_basis 0 1 1] at hval
  change 1 - (-2 * (b3 0 1 * b3 0 1) + (1 / 2 : ℝ) * gw 0 (b3 0) (b3 0)) -
      (-2 * (b3 0 1 * b3 0 1) + (1 / 2 : ℝ) * gw 0 (b3 0) (b3 0)) -
    (0 - -(-2 * (b3 1 1 * b3 1 1) + (1 / 2 : ℝ) * gw 0 (b3 1) (b3 1)) -
      (-2 * (b3 0 1 * b3 0 1) + (1 / 2 : ℝ) * gw 0 (b3 0) (b3 0))) = 0 at hval
  dsimp only [gw] at hval; simp only [lorentzWarpedMetric3_apply, EuclideanSpace.basisFun_apply]
    at hval; norm_num at hval
end LorentzWarpedBenchmark
end PseudoRiemannian.Conformal

end
