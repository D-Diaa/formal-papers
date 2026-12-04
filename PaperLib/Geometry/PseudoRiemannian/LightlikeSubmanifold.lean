module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.Distribution
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# Lightlike Submanifolds of Semi-Riemannian and Indefinite Kaehler Manifolds

This module develops the intrinsic differential-geometric foundations of lightlike submanifolds of
semi-Riemannian and indefinite Kaehler manifolds following Duggal--Bejancu (1996) and
Barros--Romero (1982), built directly on `TauCeti.Manifold.ContMDiffNondegenerateMetric`,
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection`,
`TauCeti.SmoothAlmostComplexStructure`, `Manifold.IsImmersion`, and
`TauCeti.IsInvolutiveDistribution`:

1. **Indefinite Kaehler structures (`PseudoRiemannian.IsIndefiniteKaehler`)**: Hermitian metric
   compatibility `g (J X) (J Y) = g X Y` and parallelism `∇_X (J Y) = J (∇_X Y)` of a smooth
   almost complex structure `J` on a pseudo-Riemannian manifold `(M, g)` with respect to a
   covariant derivative `∇` (in standard applications, the Levi-Civita connection of `g`).
2. **Lightlike submanifold splittings (`PseudoRiemannian.LightlikeSubmanifold`)**: induced
   degenerate metric `ρ = ι^* g`, radical distribution `Rad(TN)`, normal bundle `(TN)^⊥`,
   screen distribution `S(TN)`, screen transversal bundle `S(TN^⊥)`, lightlike transversal bundle
   `ltr(TN)`, direct-sum projections, and classification into `s`-lightlike, coisotropic,
   isotropic, and totally lightlike submanifolds.
3. **Gauss--Weingarten calculus (`PseudoRiemannian.LightlikeGaussWeingarten`)**: ambient derivative
   along an immersion, induced torsion-free connection `∇`, lightlike and screen second
   fundamental forms `h^l, h^s`, shape operators `A_N, A_Z`, transversal connections
   `∇^l, D^s, D^l, ∇^s`, screen connection and second fundamental form `∇^*, h^*`, radical shape
   operator `A^*_ξ` and transversal connection `∇^{*t}`, fundamental metric identities, and the
   characterization of metricity of `∇`.
4. **Canonical flat models**: standard indefinite Kaehler structures on Euclidean product spaces
   with explicit examples and counterexamples.

## Main declarations

- `PseudoRiemannian.IsIndefiniteKaehler`, `PseudoRiemannian.isIndefiniteKaehler_iff`
- `PseudoRiemannian.inducedMetric`, `PseudoRiemannian.radicalDistribution`,
  `PseudoRiemannian.normalSubspace`
- `PseudoRiemannian.LightlikeSubmanifold`, `PseudoRiemannian.IsSLightlike`,
  `PseudoRiemannian.IsCoisotropic`, `PseudoRiemannian.IsIsotropic`,
  `PseudoRiemannian.IsTotallyLightlike`
- `PseudoRiemannian.AmbientDerivAlong`, `PseudoRiemannian.LightlikeGaussWeingarten`,
  `PseudoRiemannian.LightlikeGaussWeingarten.isMetricConnection_of_hL_eq_zero`,
  `PseudoRiemannian.LightlikeGaussWeingarten.rad_parallel_iff_hL_screen_eq_zero`
- `PseudoRiemannian.stdIndefiniteKaehlerPair`,
  `PseudoRiemannian.isIndefiniteKaehler_stdIndefiniteKaehlerPair`,
  `PseudoRiemannian.not_isIndefiniteKaehler_antiHermitian`
-/

@[expose] public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace PseudoRiemannian

/-! ### 1. Indefinite Kaehler Manifolds -/

section IndefiniteKaehler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth almost complex structure `J` on a manifold `M` equipped with a smooth nondegenerate
metric `g` and a covariant derivative `cov` on `TM` satisfies `IsIndefiniteKaehler g cov J` if `J`
is `g`-orthogonal (`g (J u) (J v) = g u v`) and parallel with respect to `cov`
(`∇_X (J Y) = J (∇_X Y)`). For a textbook indefinite Kaehler manifold, pair this predicate with
`g.IsLeviCivitaConnection cov`. -/
structure IsIndefiniteKaehler
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop where
  /-- Metric compatibility `g_x(J_x u, J_x v) = g_x(u, v)`. -/
  hermitian : ∀ (x : M) (u v : TangentSpace I x), g x (J x u) (J x v) = g x u v
  /-- Parallelism of `J` along differentiable vector fields. -/
  parallel_J : ∀ ⦃x : M⦄ ⦃X Y : Π y : M, TangentSpace I y⦄,
    MDiffAt (T% X) x → MDiffAt (T% Y) x →
      cov (fun y ↦ J y (Y y)) x (X x) = J x (cov Y x (X x))

theorem isIndefiniteKaehler_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (J : TauCeti.SmoothAlmostComplexStructure I M) :
    IsIndefiniteKaehler g cov J ↔
      (∀ (x : M) (u v : TangentSpace I x), g x (J x u) (J x v) = g x u v) ∧
      (∀ ⦃x : M⦄ ⦃X Y : Π y : M, TangentSpace I y⦄,
        MDiffAt (T% X) x → MDiffAt (T% Y) x →
          cov (fun y ↦ J y (Y y)) x (X x) = J x (cov Y x (X x))) :=
  ⟨fun h ↦ ⟨h.hermitian, h.parallel_J⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsIndefiniteKaehler

variable {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {J : TauCeti.SmoothAlmostComplexStructure I M}

@[simp] theorem apply_J_apply_J (hK : IsIndefiniteKaehler g cov J)
    (x : M) (u v : TangentSpace I x) :
    g x (J x u) (J x v) = g x u v :=
  hK.hermitian x u v

theorem apply_J_left (hK : IsIndefiniteKaehler g cov J)
    (x : M) (u v : TangentSpace I x) :
    g x (J x u) v = -g x u (J x v) := by
  have h := hK.hermitian x (J x u) v
  rw [J.apply_apply, map_neg, neg_apply] at h
  linarith

theorem apply_J_right (hK : IsIndefiniteKaehler g cov J)
    (x : M) (u v : TangentSpace I x) :
    g x u (J x v) = -g x (J x u) v := by
  linarith [hK.apply_J_left x u v]

theorem apply_J_self (hK : IsIndefiniteKaehler g cov J)
    (x : M) (u : TangentSpace I x) :
    g x (J x u) u = 0 := by
  have h := hK.apply_J_left x u u
  have hcomm : g x (J x u) u = g x u (J x u) := g.apply_comm x (J x u) u
  linarith

theorem cov_neg_J_apply (hK : IsIndefiniteKaehler g cov J)
    {x : M} {X Y : Π y : M, TangentSpace I y}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov Y x (X x) = -J x (cov (fun y ↦ J y (Y y)) x (X x)) := by
  rw [hK.parallel_J hX hY, J.apply_apply, neg_neg]

end IsIndefiniteKaehler

end IndefiniteKaehler

/-! ### 2. Lightlike Submanifolds of Semi-Riemannian Manifolds -/

section LightlikeDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The **induced symmetric bilinear form** `ρ_x(u, v) = g_{ι(x)}(dι_x u, dι_x v)` on `T_x N`
pulled back along a smooth map `ι : N → M`. -/
def inducedMetric (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) : LinearMap.BilinForm ℝ (TangentSpace I' x) where
  toFun u :=
    { toFun := fun v ↦ g (ι x) (mfderiv I' I ι x u) (mfderiv I' I ι x v)
      map_add' := fun v₁ v₂ ↦ by simp [map_add]
      map_smul' := fun c v ↦ by simp [map_smul] }
  map_add' u₁ u₂ := by ext v; simp [map_add]
  map_smul' c u := by ext v; simp [map_smul]

theorem inducedMetric_def (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) (u v : TangentSpace I' x) :
    inducedMetric (I' := I') g ι x u v = g (ι x) (mfderiv I' I ι x u) (mfderiv I' I ι x v) := rfl

@[simp, grind =] theorem inducedMetric_apply
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) (u v : TangentSpace I' x) :
    inducedMetric (I' := I') g ι x u v = g (ι x) (mfderiv I' I ι x u) (mfderiv I' I ι x v) := rfl

theorem inducedMetric_symm
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) : (inducedMetric (I' := I') g ι x).IsSymm :=
  ⟨fun _ _ ↦ g.apply_comm (ι x) _ _⟩

/-- The **radical distribution** `Rad(T_x N) = {u ∈ T_x N | ∀ v ∈ T_x N, ρ_x(u, v) = 0}` of the
induced metric along `ι : N → M`. -/
def radicalDistribution (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) : Submodule ℝ (TangentSpace I' x) :=
  LinearMap.ker (inducedMetric (I' := I') g ι x)

theorem radicalDistribution_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) :
    radicalDistribution (I' := I') g ι x = LinearMap.ker (inducedMetric (I' := I') g ι x) := rfl

theorem mem_radicalDistribution_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) (u : TangentSpace I' x) :
    u ∈ radicalDistribution (I' := I') g ι x ↔
      ∀ v : TangentSpace I' x, inducedMetric (I' := I') g ι x u v = 0 := by
  rw [radicalDistribution_def, LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

/-- The **ambient normal subspace** `(T_x N)^⊥ = {w ∈ T_{ι(x)} M | ∀ v ∈ T_x N, g(w, dι_x v) = 0}`
along `ι : N → M`. -/
def normalSubspace (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) : Submodule ℝ (TangentSpace I (ι x)) where
  carrier := {w : TangentSpace I (ι x) |
    ∀ v : TangentSpace I' x, g (ι x) w (mfderiv I' I ι x v) = 0}
  add_mem' ha hb v := by
    rw [map_add, add_apply, ha v, hb v, add_zero]
  zero_mem' _ := by simp
  smul_mem' c _ ha v := by
    rw [map_smul, smul_apply, smul_eq_mul, ha v, mul_zero]

theorem normalSubspace_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) :
    (normalSubspace (I' := I') g ι x : Set (TangentSpace I (ι x))) =
      {w | ∀ v : TangentSpace I' x, g (ι x) w (mfderiv I' I ι x v) = 0} := rfl

theorem mem_normalSubspace_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) (w : TangentSpace I (ι x)) :
    w ∈ normalSubspace (I' := I') g ι x ↔
      ∀ v : TangentSpace I' x, g (ι x) w (mfderiv I' I ι x v) = 0 := Iff.rfl

theorem pushforward_mem_normalSubspace_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) (u : TangentSpace I' x) :
    mfderiv I' I ι x u ∈ normalSubspace (I' := I') g ι x ↔
      u ∈ radicalDistribution (I' := I') g ι x := by
  simp only [mem_normalSubspace_iff, mem_radicalDistribution_iff, inducedMetric_apply]

/-- A **lightlike submanifold** `(N, ι, S(TN), S(TN^⊥), ltr(TN))` of a semi-Riemannian manifold
`(M, g)` in the sense of Duggal--Bejancu (1996, Chapter 4):
- `ι : N → M` is a smooth immersion whose radical distribution `Rad(TN)` is nontrivial at every
  point;
- `screen` (`S(TN)`) is a nondegenerate complementary distribution to `Rad(TN)` in `TN`;
- `screenTransversal` (`S(TN^⊥)`) is a nondegenerate complementary bundle to `dι(Rad(TN))` in
  `(TN)^⊥`;
- `lightlikeTransversal` (`ltr(TN)`) is an isotropic bundle orthogonal to `dι(S(TN))` and
  `S(TN^⊥)` that pairs nondegenerately with `dι(Rad(TN))` and completes
  `tr(TN) = ltr(TN) ⊕ S(TN^⊥)` to a complement of `dι(TN)` in `TM|_N`. -/
structure LightlikeSubmanifold
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) where
  /-- The underlying map `ι : N → M` is a smooth immersion. -/
  isImmersion : Manifold.IsImmersion I' I ∞ ι
  /-- The screen distribution `S(TN) ≤ TN`. -/
  screen : Π x : N, Submodule ℝ (TangentSpace I' x)
  /-- The screen transversal vector bundle `S(TN^⊥) ≤ (TN)^⊥`. -/
  screenTransversal : Π x : N, Submodule ℝ (TangentSpace I (ι x))
  /-- The lightlike transversal vector bundle `ltr(TN) ≤ TM|_N`. -/
  lightlikeTransversal : Π x : N, Submodule ℝ (TangentSpace I (ι x))
  /-- The radical distribution is nontrivial at every point (`rank Rad(TN) ≥ 1`). -/
  nontrivial_rad : ∀ x : N, Nontrivial (radicalDistribution (I' := I') g ι x)
  /-- `TN = Rad(TN) ⊕ S(TN)` at every point. -/
  isCompl_rad_screen : ∀ x : N, IsCompl (radicalDistribution (I' := I') g ι x) (screen x)
  /-- The induced metric restricts to a nondegenerate bilinear form on `S(TN)`. -/
  nondegenerate_screen : ∀ x : N,
    ((inducedMetric (I' := I') g ι x).restrict (screen x)).Nondegenerate
  /-- `S(TN^⊥)` lies in the ambient normal bundle `(TN)^⊥`. -/
  screenTransversal_le_normal : ∀ x : N, screenTransversal x ≤ normalSubspace (I' := I') g ι x
  /-- `dι(Rad(TN))` and `S(TN^⊥)` are disjoint. -/
  disjoint_rad_screenTransversal : ∀ x : N,
    Disjoint (Submodule.map (mfderiv I' I ι x).toLinearMap (radicalDistribution (I' := I') g ι x))
      (screenTransversal x)
  /-- `(TN)^⊥ = dι(Rad(TN)) ⊕ S(TN^⊥)`. -/
  sup_rad_screenTransversal_eq_normal : ∀ x : N,
    Submodule.map (mfderiv I' I ι x).toLinearMap (radicalDistribution (I' := I') g ι x) ⊔
      screenTransversal x = normalSubspace (I' := I') g ι x
  /-- The ambient metric restricts to a nondegenerate bilinear form on `S(TN^⊥)`. -/
  nondegenerate_screenTransversal : ∀ x : N,
    ((g (ι x)).toBilinForm.restrict (screenTransversal x)).Nondegenerate
  /-- `ltr(TN)` is isotropic with respect to `g`. -/
  isotropic_ltr : ∀ (x : N) {N₁ N₂ : TangentSpace I (ι x)},
    N₁ ∈ lightlikeTransversal x → N₂ ∈ lightlikeTransversal x → g (ι x) N₁ N₂ = 0
  /-- `ltr(TN)` is `g`-orthogonal to `dι(S(TN))`. -/
  ortho_ltr_screen : ∀ (x : N) {N₁ : TangentSpace I (ι x)},
    N₁ ∈ lightlikeTransversal x → ∀ {v : TangentSpace I' x}, v ∈ screen x →
      g (ι x) N₁ (mfderiv I' I ι x v) = 0
  /-- `ltr(TN)` is `g`-orthogonal to `S(TN^⊥)`. -/
  ortho_ltr_screenTransversal : ∀ (x : N) {N₁ Z : TangentSpace I (ι x)},
    N₁ ∈ lightlikeTransversal x → Z ∈ screenTransversal x → g (ι x) N₁ Z = 0
  /-- `dι(Rad(TN))` separates `ltr(TN)` under `g`. -/
  nondegenerate_rad_ltr_left : ∀ (x : N) {ξ : TangentSpace I' x},
    ξ ∈ radicalDistribution (I' := I') g ι x →
      (∀ N₁ ∈ lightlikeTransversal x, g (ι x) (mfderiv I' I ι x ξ) N₁ = 0) → ξ = 0
  /-- `ltr(TN)` separates `dι(Rad(TN))` under `g`. -/
  nondegenerate_rad_ltr_right : ∀ (x : N) {N₁ : TangentSpace I (ι x)},
    N₁ ∈ lightlikeTransversal x →
      (∀ ξ ∈ radicalDistribution (I' := I') g ι x, g (ι x) (mfderiv I' I ι x ξ) N₁ = 0) → N₁ = 0
  /-- `ltr(TN)` and `S(TN^⊥)` are disjoint inside `tr(TN)`. -/
  disjoint_ltr_screenTransversal : ∀ x : N,
    Disjoint (lightlikeTransversal x) (screenTransversal x)
  /-- `TM|_N = dι(TN) ⊕ tr(TN)` where `tr(TN) = ltr(TN) ⊕ S(TN^⊥)`. -/
  isCompl_tangent_transversal : ∀ x : N,
    IsCompl (LinearMap.range (mfderiv I' I ι x).toLinearMap)
      (lightlikeTransversal x ⊔ screenTransversal x)

namespace LightlikeSubmanifold

variable {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ι : N → M}

/-- The transversal vector bundle `tr(T_x N) = ltr(T_x N) ⊕ S(T_x N^⊥)`. -/
def transversal (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    Submodule ℝ (TangentSpace I (ι x)) :=
  L.lightlikeTransversal x ⊔ L.screenTransversal x

theorem transversal_def (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    L.transversal x = L.lightlikeTransversal x ⊔ L.screenTransversal x := rfl

/-- The differential `dι_x : T_x N → T_{ι(x)} M` is injective at every point `x : N`. -/
theorem mfderiv_injective (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    Function.Injective (mfderiv I' I ι x) :=
  L.isImmersion.mfderiv_injective (by simp) x

/-- `Rad(T_x N)` and `S(T_x N)` are `ρ_x`-orthogonal. -/
theorem ortho_rad_screen (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {ξ v : TangentSpace I' x} (hξ : ξ ∈ radicalDistribution (I' := I') g ι x)
    (_hv : v ∈ L.screen x) :
    inducedMetric (I' := I') g ι x ξ v = 0 :=
  (mem_radicalDistribution_iff g ι x ξ).mp hξ v

/-- `dι(S(T_x N))` and `S(T_x N^⊥)` are `g`-orthogonal. -/
theorem ortho_screen_screenTransversal (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {v : TangentSpace I' x} (_hv : v ∈ L.screen x)
    {Z : TangentSpace I (ι x)} (hZ : Z ∈ L.screenTransversal x) :
    g (ι x) (mfderiv I' I ι x v) Z = 0 := by
  rw [g.apply_comm]
  exact L.screenTransversal_le_normal x hZ v

/-- `ltr(T_x N)` and `S(T_x N^⊥)` are `g`-orthogonal. -/
theorem ortho_ltr_screenTransversal' (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {N₁ Z : TangentSpace I (ι x)} (hN : N₁ ∈ L.lightlikeTransversal x)
    (hZ : Z ∈ L.screenTransversal x) :
    g (ι x) N₁ Z = 0 :=
  L.ortho_ltr_screenTransversal x hN hZ

/-- Any vector in `ltr(T_x N)` that is `g`-orthogonal to all of `T_x N` vanishes. -/
theorem eq_zero_of_mem_ltr_of_ortho_tangent (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {N₁ : TangentSpace I (ι x)} (hN : N₁ ∈ L.lightlikeTransversal x)
    (hortho : ∀ v : TangentSpace I' x, g (ι x) N₁ (mfderiv I' I ι x v) = 0) : N₁ = 0 :=
  L.nondegenerate_rad_ltr_right x hN fun ξ hξ ↦ by
    rw [g.apply_comm]
    exact hortho ξ

/-- Any vector in `S(T_x N^⊥)` that is `g`-orthogonal to all of `S(T_x N^⊥)` vanishes. -/
theorem eq_zero_of_mem_screenTransversal_of_ortho (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {Z : TangentSpace I (ι x)} (hZ : Z ∈ L.screenTransversal x)
    (hortho : ∀ E₁ ∈ L.screenTransversal x, g (ι x) Z E₁ = 0) : Z = 0 := by
  have hnd := L.nondegenerate_screenTransversal x
  have hsub : (⟨Z, hZ⟩ : L.screenTransversal x) = 0 :=
    hnd.1 ⟨Z, hZ⟩ fun w ↦ hortho w.1 w.2
  exact congrArg Subtype.val hsub

/-- Any vector in `S(T_x N)` that is `ρ_x`-orthogonal to all of `S(T_x N)` vanishes. -/
theorem eq_zero_of_mem_screen_of_ortho (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {v : TangentSpace I' x} (hv : v ∈ L.screen x)
    (hortho : ∀ w ∈ L.screen x, inducedMetric (I' := I') g ι x v w = 0) : v = 0 := by
  have hnd := L.nondegenerate_screen x
  have hsub : (⟨v, hv⟩ : L.screen x) = 0 :=
    hnd.1 ⟨v, hv⟩ fun w ↦ hortho w.1 w.2
  exact congrArg Subtype.val hsub

/-- Canonical linear projection `P_rad : T_x N →ₗ[ℝ] Rad(T_x N)` along `S(T_x N)`. -/
def radProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I' x →ₗ[ℝ] radicalDistribution (I' := I') g ι x :=
  Submodule.projectionOnto (radicalDistribution (I' := I') g ι x) (L.screen x)
    (L.isCompl_rad_screen x)

/-- Canonical linear projection `Q : T_x N →ₗ[ℝ] S(T_x N)` along `Rad(T_x N)`. -/
def screenProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I' x →ₗ[ℝ] L.screen x :=
  Submodule.projectionOnto (L.screen x) (radicalDistribution (I' := I') g ι x)
    (L.isCompl_rad_screen x).symm

@[simp] theorem radProj_add_screenProj (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) (v : TangentSpace I' x) :
    (L.radProj x v : TangentSpace I' x) + (L.screenProj x v : TangentSpace I' x) = v := by
  have hmem : v ∈ radicalDistribution (I' := I') g ι x ⊔ L.screen x := by
    rw [(L.isCompl_rad_screen x).sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, rfl⟩
  have h1 : (L.radProj x (u + w) : TangentSpace I' x) = u := by
    simp only [radProj, map_add, Submodule.coe_add]
    have ha : (Submodule.projectionOnto (radicalDistribution (I' := I') g ι x) (L.screen x)
        (L.isCompl_rad_screen x) u : TangentSpace I' x) = u :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_rad_screen x) hu)
    have hb : (Submodule.projectionOnto (radicalDistribution (I' := I') g ι x) (L.screen x)
        (L.isCompl_rad_screen x) w : TangentSpace I' x) = 0 :=
      congrArg Subtype.val
        (Submodule.projectionOnto_apply_right (L.isCompl_rad_screen x) ⟨w, hw⟩)
    rw [ha, hb, add_zero]
  have h2 : (L.screenProj x (u + w) : TangentSpace I' x) = w := by
    simp only [screenProj, map_add, Submodule.coe_add]
    have ha : (Submodule.projectionOnto (L.screen x) (radicalDistribution (I' := I') g ι x)
        (L.isCompl_rad_screen x).symm u : TangentSpace I' x) = 0 :=
      congrArg Subtype.val
        (Submodule.projectionOnto_apply_right (L.isCompl_rad_screen x).symm ⟨u, hu⟩)
    have hb : (Submodule.projectionOnto (L.screen x) (radicalDistribution (I' := I') g ι x)
        (L.isCompl_rad_screen x).symm w : TangentSpace I' x) = w :=
      congrArg Subtype.val
        (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_rad_screen x).symm hw)
    rw [ha, zero_add, hb]
  rw [h1, h2]

@[simp] theorem radProj_apply_of_mem_rad (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {ξ : TangentSpace I' x} (hξ : ξ ∈ radicalDistribution (I' := I') g ι x) :
    (L.radProj x ξ : TangentSpace I' x) = ξ :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_rad_screen x) hξ)

@[simp] theorem screenProj_apply_of_mem_rad (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {ξ : TangentSpace I' x} (hξ : ξ ∈ radicalDistribution (I' := I') g ι x) :
    (L.screenProj x ξ : TangentSpace I' x) = 0 :=
  congrArg Subtype.val
    (Submodule.projectionOnto_apply_right (L.isCompl_rad_screen x).symm ⟨ξ, hξ⟩)

@[simp] theorem screenProj_apply_of_mem_screen (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {v : TangentSpace I' x} (hv : v ∈ L.screen x) :
    (L.screenProj x v : TangentSpace I' x) = v :=
  congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_rad_screen x).symm hv)

@[simp] theorem radProj_apply_of_mem_screen (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {v : TangentSpace I' x} (hv : v ∈ L.screen x) :
    (L.radProj x v : TangentSpace I' x) = 0 :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_right (L.isCompl_rad_screen x) ⟨v, hv⟩)

/-- Uniqueness of the three-part decomposition
`T_{ι(x)} M = dι(T_x N) ⊕ ltr(T_x N) ⊕ S(T_x N^⊥)`. -/
theorem decomp_unique (L : LightlikeSubmanifold (I' := I') g ι) {x : N}
    {v₁ v₂ : TangentSpace I' x} {N₁ N₂ Z₁ Z₂ : TangentSpace I (ι x)}
    (hN₁ : N₁ ∈ L.lightlikeTransversal x) (hN₂ : N₂ ∈ L.lightlikeTransversal x)
    (hZ₁ : Z₁ ∈ L.screenTransversal x) (hZ₂ : Z₂ ∈ L.screenTransversal x)
    (heq : mfderiv I' I ι x v₁ + N₁ + Z₁ = mfderiv I' I ι x v₂ + N₂ + Z₂) :
    v₁ = v₂ ∧ N₁ = N₂ ∧ Z₁ = Z₂ := by
  have htr₁ : N₁ + Z₁ ∈ L.lightlikeTransversal x ⊔ L.screenTransversal x :=
    Submodule.add_mem _ (Submodule.mem_sup_left hN₁) (Submodule.mem_sup_right hZ₁)
  have htr₂ : N₂ + Z₂ ∈ L.lightlikeTransversal x ⊔ L.screenTransversal x :=
    Submodule.add_mem _ (Submodule.mem_sup_left hN₂) (Submodule.mem_sup_right hZ₂)
  have hdiff_tan : mfderiv I' I ι x (v₁ - v₂) = (N₂ + Z₂) - (N₁ + Z₁) := by
    rw [map_sub]
    calc mfderiv I' I ι x v₁ - mfderiv I' I ι x v₂
        = (mfderiv I' I ι x v₁ + N₁ + Z₁) - (mfderiv I' I ι x v₂ + N₂ + Z₂) +
            ((N₂ + Z₂) - (N₁ + Z₁)) := by abel
      _ = (N₂ + Z₂) - (N₁ + Z₁) := by rw [heq, sub_self, zero_add]
  have hmem_inter : mfderiv I' I ι x (v₁ - v₂) ∈
      LinearMap.range (mfderiv I' I ι x).toLinearMap ⊓
        (L.lightlikeTransversal x ⊔ L.screenTransversal x) :=
    ⟨⟨v₁ - v₂, rfl⟩, hdiff_tan ▸ Submodule.sub_mem _ htr₂ htr₁⟩
  rw [(L.isCompl_tangent_transversal x).inf_eq_bot, Submodule.mem_bot] at hmem_inter
  have hv : v₁ = v₂ :=
    sub_eq_zero.mp (L.mfderiv_injective x (hmem_inter.trans (map_zero _).symm))
  have hNZ : N₁ + Z₁ = N₂ + Z₂ := by
    have h0 : (N₂ + Z₂) - (N₁ + Z₁) = 0 := hdiff_tan.symm.trans hmem_inter
    exact (sub_eq_zero.mp h0).symm
  have hNdiff : N₁ - N₂ = Z₂ - Z₁ := by
    calc N₁ - N₂ = (N₁ + Z₁) - (N₂ + Z₂) + (Z₂ - Z₁) := by abel
      _ = Z₂ - Z₁ := by rw [hNZ, sub_self, zero_add]
  have hmem_NZ : N₁ - N₂ ∈ L.lightlikeTransversal x ⊓ L.screenTransversal x :=
    ⟨Submodule.sub_mem _ hN₁ hN₂, hNdiff ▸ Submodule.sub_mem _ hZ₂ hZ₁⟩
  rw [(L.disjoint_ltr_screenTransversal x).eq_bot, Submodule.mem_bot] at hmem_NZ
  have hN : N₁ = N₂ := sub_eq_zero.mp hmem_NZ
  have hZ : Z₁ = Z₂ := by
    have h0 : Z₂ - Z₁ = 0 := hNdiff.symm.trans hmem_NZ
    exact (sub_eq_zero.mp h0).symm
  exact ⟨hv, hN, hZ⟩

/-- `ltr(T_x N)` is complementary to `dι(T_x N) ⊕ S(T_x N^⊥)` in `T_{ι(x)} M`. -/
theorem isCompl_ltr_tangent_sup_screenTransversal
    (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    IsCompl (L.lightlikeTransversal x)
      (LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.screenTransversal x) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext w
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hN, hTZ⟩ ↦ ?_, fun h ↦ h ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
    rcases Submodule.mem_sup.mp hTZ with ⟨_, ⟨v, rfl⟩, Z, hZ, hsum⟩
    have heq : mfderiv I' I ι x 0 + w + 0 = mfderiv I' I ι x v + 0 + Z := by
      simpa using hsum.symm
    exact (L.decomp_unique hN (Submodule.zero_mem _) (Submodule.zero_mem _) hZ heq).2.1
  · calc L.lightlikeTransversal x ⊔
          (LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.screenTransversal x)
        = (L.lightlikeTransversal x ⊔ LinearMap.range (mfderiv I' I ι x).toLinearMap) ⊔
            L.screenTransversal x := (sup_assoc _ _ _).symm
      _ = (LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.lightlikeTransversal x) ⊔
            L.screenTransversal x := by rw [sup_comm (L.lightlikeTransversal x)]
      _ = LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔
            (L.lightlikeTransversal x ⊔ L.screenTransversal x) := sup_assoc _ _ _
      _ = ⊤ := (L.isCompl_tangent_transversal x).sup_eq_top

/-- `S(T_x N^⊥)` is complementary to `dι(T_x N) ⊕ ltr(T_x N)` in `T_{ι(x)} M`. -/
theorem isCompl_screenTransversal_tangent_sup_ltr
    (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    IsCompl (L.screenTransversal x)
      (LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.lightlikeTransversal x) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext w
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hZ, hTN⟩ ↦ ?_, fun h ↦ h ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
    rcases Submodule.mem_sup.mp hTN with ⟨_, ⟨v, rfl⟩, N₁, hN₁, hsum⟩
    have heq : mfderiv I' I ι x 0 + 0 + w = mfderiv I' I ι x v + N₁ + 0 := by
      simpa using hsum.symm
    exact (L.decomp_unique (Submodule.zero_mem _) hN₁ hZ (Submodule.zero_mem _) heq).2.2
  · rw [sup_comm, sup_assoc, (L.isCompl_tangent_transversal x).sup_eq_top]

/-- Tangential range projection `T_{ι(x)} M →ₗ[ℝ] dι(T_x N)` along `tr(T_x N)`. -/
def tanRangeProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I (ι x) →ₗ[ℝ] LinearMap.range (mfderiv I' I ι x).toLinearMap :=
  Submodule.projectionOnto (LinearMap.range (mfderiv I' I ι x).toLinearMap)
    (L.lightlikeTransversal x ⊔ L.screenTransversal x)
    (L.isCompl_tangent_transversal x)

/-- Tangential projection `tanProj : T_{ι(x)} M →ₗ[ℝ] T_x N` pulling back `tanRangeProj` along
the injective differential `dι_x`. -/
def tanProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I (ι x) →ₗ[ℝ] TangentSpace I' x :=
  (LinearEquiv.ofInjective (mfderiv I' I ι x).toLinearMap (L.mfderiv_injective x)).symm.comp
    (L.tanRangeProj x)

/-- Lightlike transversal projection `L_proj : T_{ι(x)} M →ₗ[ℝ] ltr(T_x N)`. -/
def ltrProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I (ι x) →ₗ[ℝ] L.lightlikeTransversal x :=
  Submodule.projectionOnto (L.lightlikeTransversal x)
    (LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.screenTransversal x)
    (L.isCompl_ltr_tangent_sup_screenTransversal x)

/-- Screen transversal projection `S_proj : T_{ι(x)} M →ₗ[ℝ] S(T_x N^⊥)`. -/
def screenTransvProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I (ι x) →ₗ[ℝ] L.screenTransversal x :=
  Submodule.projectionOnto (L.screenTransversal x)
    (LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.lightlikeTransversal x)
    (L.isCompl_screenTransversal_tangent_sup_ltr x)

@[simp] theorem mfderiv_tanProj (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) (w : TangentSpace I (ι x)) :
    mfderiv I' I ι x (L.tanProj x w) = (L.tanRangeProj x w : TangentSpace I (ι x)) := by
  simp only [tanProj, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (mfderiv I' I ι x).toLinearMap
      (L.mfderiv_injective x)).apply_symm_apply
      (L.tanRangeProj x w))

@[simp] theorem tanProj_mfderiv (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) (v : TangentSpace I' x) :
    L.tanProj x (mfderiv I' I ι x v) = v := by
  apply L.mfderiv_injective x
  rw [L.mfderiv_tanProj]
  have hv : mfderiv I' I ι x v ∈ LinearMap.range (mfderiv I' I ι x).toLinearMap := ⟨v, rfl⟩
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_tangent_transversal x) hv)

@[simp] theorem ltrProj_mfderiv (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) (v : TangentSpace I' x) :
    (L.ltrProj x (mfderiv I' I ι x v) : TangentSpace I (ι x)) = 0 := by
  have hv : mfderiv I' I ι x v ∈
      LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.screenTransversal x :=
    Submodule.mem_sup_left ⟨v, rfl⟩
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_right (L.isCompl_ltr_tangent_sup_screenTransversal x) ⟨_, hv⟩)

@[simp] theorem screenTransvProj_mfderiv (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) (v : TangentSpace I' x) :
    (L.screenTransvProj x (mfderiv I' I ι x v) : TangentSpace I (ι x)) = 0 := by
  have hv : mfderiv I' I ι x v ∈
      LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.lightlikeTransversal x :=
    Submodule.mem_sup_left ⟨v, rfl⟩
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_right (L.isCompl_screenTransversal_tangent_sup_ltr x) ⟨_, hv⟩)

@[simp] theorem tanProj_of_mem_ltr (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {N₁ : TangentSpace I (ι x)} (hN : N₁ ∈ L.lightlikeTransversal x) :
    L.tanProj x N₁ = 0 := by
  apply L.mfderiv_injective x
  rw [L.mfderiv_tanProj, map_zero]
  have hN' : N₁ ∈ L.lightlikeTransversal x ⊔ L.screenTransversal x := Submodule.mem_sup_left hN
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_right (L.isCompl_tangent_transversal x) ⟨N₁, hN'⟩)

@[simp] theorem ltrProj_of_mem_ltr (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {N₁ : TangentSpace I (ι x)} (hN : N₁ ∈ L.lightlikeTransversal x) :
    (L.ltrProj x N₁ : TangentSpace I (ι x)) = N₁ :=
  congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_ltr_tangent_sup_screenTransversal x) hN)

@[simp] theorem screenTransvProj_of_mem_ltr (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {N₁ : TangentSpace I (ι x)} (hN : N₁ ∈ L.lightlikeTransversal x) :
    (L.screenTransvProj x N₁ : TangentSpace I (ι x)) = 0 := by
  have hN' : N₁ ∈ LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.lightlikeTransversal x :=
    Submodule.mem_sup_right hN
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_right (L.isCompl_screenTransversal_tangent_sup_ltr x) ⟨N₁, hN'⟩)

@[simp] theorem tanProj_of_mem_screenTransversal (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {Z : TangentSpace I (ι x)} (hZ : Z ∈ L.screenTransversal x) :
    L.tanProj x Z = 0 := by
  apply L.mfderiv_injective x
  rw [L.mfderiv_tanProj, map_zero]
  have hZ' : Z ∈ L.lightlikeTransversal x ⊔ L.screenTransversal x := Submodule.mem_sup_right hZ
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_right (L.isCompl_tangent_transversal x) ⟨Z, hZ'⟩)

@[simp] theorem ltrProj_of_mem_screenTransversal (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {Z : TangentSpace I (ι x)} (hZ : Z ∈ L.screenTransversal x) :
    (L.ltrProj x Z : TangentSpace I (ι x)) = 0 := by
  have hZ' : Z ∈ LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.screenTransversal x :=
    Submodule.mem_sup_right hZ
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_right (L.isCompl_ltr_tangent_sup_screenTransversal x) ⟨Z, hZ'⟩)

@[simp] theorem screenTransvProj_of_mem_screenTransversal (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {Z : TangentSpace I (ι x)} (hZ : Z ∈ L.screenTransversal x) :
    (L.screenTransvProj x Z : TangentSpace I (ι x)) = Z :=
  congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_screenTransversal_tangent_sup_ltr x) hZ)

/-- **Ambient tangent decomposition**: every ambient tangent vector
`w ∈ T_{ι(x)} M` decomposes uniquely as `dι_x(tanProj w) + ltrProj w + screenTransvProj w`. -/
theorem eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj
    (L : LightlikeSubmanifold (I' := I') g ι) (x : N) (w : TangentSpace I (ι x)) :
    w = mfderiv I' I ι x (L.tanProj x w) +
      (L.ltrProj x w : TangentSpace I (ι x)) +
      (L.screenTransvProj x w : TangentSpace I (ι x)) := by
  have hmem : w ∈ LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔
      (L.lightlikeTransversal x ⊔ L.screenTransversal x) := by
    rw [(L.isCompl_tangent_transversal x).sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨v, rfl⟩, tr, htr, rfl⟩
  rcases Submodule.mem_sup.mp htr with ⟨N₁, hN₁, Z₁, hZ₁, rfl⟩
  have h1 : L.tanProj x (mfderiv I' I ι x v + (N₁ + Z₁)) = v := by
    rw [map_add, map_add, L.tanProj_mfderiv, L.tanProj_of_mem_ltr x hN₁,
      L.tanProj_of_mem_screenTransversal x hZ₁, add_zero, add_zero]
  have h2 : (L.ltrProj x (mfderiv I' I ι x v + (N₁ + Z₁)) : TangentSpace I (ι x)) = N₁ := by
    rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add, L.ltrProj_mfderiv,
      L.ltrProj_of_mem_ltr x hN₁, L.ltrProj_of_mem_screenTransversal x hZ₁, zero_add, add_zero]
  have h3 :
      (L.screenTransvProj x (mfderiv I' I ι x v + (N₁ + Z₁)) : TangentSpace I (ι x)) = Z₁ := by
    rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add, L.screenTransvProj_mfderiv,
      L.screenTransvProj_of_mem_ltr x hN₁, L.screenTransvProj_of_mem_screenTransversal x hZ₁,
      zero_add, zero_add]
  simp only [ContinuousLinearMap.coe_coe, h1, h2, h3, add_assoc]

end LightlikeSubmanifold

/-! ### 3. Four Classes of Lightlike Submanifolds -/

section LightlikeClasses

variable {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ι : N → M}

/-- A lightlike submanifold is **proper lightlike** if both `S(TN)` and `S(TN^⊥)` are nontrivial
at every point. -/
def IsSLightlike (L : LightlikeSubmanifold (I' := I') g ι) : Prop :=
  ∀ x : N, Nontrivial (L.screen x) ∧ Nontrivial (L.screenTransversal x)

/-- A lightlike submanifold is **coisotropic** if `S(TN^⊥) = {0}` and `S(TN)` is nontrivial at
every point. -/
def IsCoisotropic (L : LightlikeSubmanifold (I' := I') g ι) : Prop :=
  ∀ x : N, L.screenTransversal x = ⊥ ∧ Nontrivial (L.screen x)

/-- A lightlike submanifold is **isotropic** if `S(TN) = {0}` and `S(TN^⊥)` is nontrivial at
every point. -/
def IsIsotropic (L : LightlikeSubmanifold (I' := I') g ι) : Prop :=
  ∀ x : N, L.screen x = ⊥ ∧ Nontrivial (L.screenTransversal x)

/-- A lightlike submanifold is **totally lightlike** if `S(TN) = {0}` and `S(TN^⊥) = {0}` at
every point. -/
def IsTotallyLightlike (L : LightlikeSubmanifold (I' := I') g ι) : Prop :=
  ∀ x : N, L.screen x = ⊥ ∧ L.screenTransversal x = ⊥

theorem IsIsotropic.tangent_eq_rad {L : LightlikeSubmanifold (I' := I') g ι}
    (h : IsIsotropic L) (x : N) :
    radicalDistribution (I' := I') g ι x = ⊤ := by
  have hc := L.isCompl_rad_screen x
  rw [(h x).1] at hc
  exact eq_top_iff.mpr fun v _ ↦ by
    have hv : v ∈ radicalDistribution (I' := I') g ι x ⊔ ⊥ := hc.sup_eq_top ▸ trivial
    simpa using hv

theorem IsTotallyLightlike.tangent_eq_rad {L : LightlikeSubmanifold (I' := I') g ι}
    (h : IsTotallyLightlike L) (x : N) :
    radicalDistribution (I' := I') g ι x = ⊤ := by
  have hc := L.isCompl_rad_screen x
  rw [(h x).1] at hc
  exact eq_top_iff.mpr fun v _ ↦ by
    have hv : v ∈ radicalDistribution (I' := I') g ι x ⊔ ⊥ := hc.sup_eq_top ▸ trivial
    simpa using hv

theorem IsCoisotropic.normal_eq_rad {L : LightlikeSubmanifold (I' := I') g ι}
    (h : IsCoisotropic L) (x : N) :
    Submodule.map (mfderiv I' I ι x).toLinearMap (radicalDistribution (I' := I') g ι x) =
      normalSubspace (I' := I') g ι x := by
  have hs := L.sup_rad_screenTransversal_eq_normal x
  rw [(h x).1, sup_bot_eq] at hs
  exact hs

end LightlikeClasses

/-! ### 4. Gauss--Weingarten Calculus on Lightlike Submanifolds -/

section GaussWeingarten

variable [IsManifold I' ∞ N]
  {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)} {ι : N → M}

/-- Ambient covariant differentiation along a smooth map `ι : N → M` compatible with `(M, g)`
and its Levi-Civita connection `cov`. -/
structure AmbientDerivAlong
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ι : N → M) where
  /-- Covariant derivative `∇̄_X U` of an ambient section `U` along `ι` in direction `X`. -/
  deriv : (Π x : N, TangentSpace I (ι x)) → (Π x : N, TangentSpace I' x) →
    Π x : N, TangentSpace I (ι x)
  /-- `ℝ`-linearity in the differentiated section. -/
  deriv_add : ∀ (U V : Π x : N, TangentSpace I (ι x)) (X : Π x : N, TangentSpace I' x) (x : N),
    deriv (U + V) X x = deriv U X x + deriv V X x
  /-- Scalar homogeneity in the differentiated section. -/
  deriv_smul : ∀ (c : ℝ) (U : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N),
    deriv (c • U) X x = c • deriv U X x
  /-- Tensoriality (`ℝ`-linearity) in the direction field `X`. -/
  deriv_dir_add : ∀ (U : Π x : N, TangentSpace I (ι x))
    (X Y : Π x : N, TangentSpace I' x) (x : N),
    deriv U (X + Y) x = deriv U X x + deriv U Y x
  deriv_dir_smul : ∀ (c : ℝ) (U : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N),
    deriv U (c • X) x = c • deriv U X x
  /-- Agreement with the ambient connection `cov` on locally extended ambient vector fields. -/
  deriv_comp_eq : ∀ {x : N} {U : Π y : N, TangentSpace I (ι y)}
    {U_ext : Π z : M, TangentSpace I z},
    MDiffAt (T% U_ext) (ι x) → (∀ᶠ y in 𝓝 x, U y = U_ext (ι y)) →
      ∀ X : Π y : N, TangentSpace I' y,
        deriv U X x = cov U_ext (ι x) (mfderiv I' I ι x (X x))
  /-- Metric compatibility `X(g(U, V)) = g(∇̄_X U, V) + g(U, ∇̄_X V)` along `ι` for locally
  extendable sections. -/
  metric_compat : ∀ {x : N} {U V : Π y : N, TangentSpace I (ι y)},
    (∃ U_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% U_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, U y = U_ext (ι y)) →
    (∃ V_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% V_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, V y = V_ext (ι y)) →
    ∀ X : Π y : N, TangentSpace I' y,
      mvfderiv I' (fun y ↦ g (ι y) (U y) (V y)) x (X x) =
        g (ι x) (deriv U X x) (V x) + g (ι x) (U x) (deriv V X x)
  /-- Torsion-freeness `∇̄_X (dι Y) - ∇̄_Y (dι X) = dι [X, Y]` along `ι`. -/
  torsion_free : ∀ {x : N} {X Y : Π y : N, TangentSpace I' y},
    MDiffAt (T% X) x → MDiffAt (T% Y) x →
      deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x -
        deriv (fun y ↦ mfderiv I' I ι y (X y)) Y x =
      mfderiv I' I ι x (mlieBracket I' X Y x)

/-- The **Gauss--Weingarten package** of a lightlike submanifold `L` equipped with an ambient
covariant derivative `Damb` along `ι`, defining `∇`, `h^l`, `h^s`, `h`, `A_N`, `∇^l`, `D^s`,
`A_Z`, `D^l`, `∇^s`, `∇^*`, `h^*`, `A^*_ξ`, and `∇^{*t}` directly by direct-sum projection. -/
structure LightlikeGaussWeingarten
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {ι : N → M}
    (L : LightlikeSubmanifold (I' := I') g ι)
    (Damb : AmbientDerivAlong (I' := I') g cov ι) where
  /-- Pushforward of a tangent vector field `Y` on `N` to `TM|_N`. -/
  push : (Π x : N, TangentSpace I' x) → Π x : N, TangentSpace I (ι x) :=
    fun Y x ↦ mfderiv I' I ι x (Y x)

namespace LightlikeGaussWeingarten

variable {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {L : LightlikeSubmanifold (I' := I') g ι}
  {Damb : AmbientDerivAlong (I' := I') g cov ι}

/-- Induced linear connection `∇_X Y` on `N`. -/
def inducedConn (_GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  L.tanProj x (Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x)

/-- Lightlike second fundamental form `h^l(X, Y) ∈ ltr(T_x N)`. -/
def hL (_GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I (ι x) :=
  L.ltrProj x (Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x)

/-- Screen second fundamental form `h^s(X, Y) ∈ S(T_x N^⊥)`. -/
def hS (_GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I (ι x) :=
  L.screenTransvProj x (Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x)

/-- Total second fundamental form `h(X, Y) = h^l(X, Y) + h^s(X, Y) ∈ tr(T_x N)`. -/
def secondFF (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I (ι x) :=
  GW.hL X Y x + GW.hS X Y x

/-- Lightlike shape operator `A_N X ∈ T_x N` for `N ∈ Γ(ltr(TN))`. -/
def shapeLtr (_GW : LightlikeGaussWeingarten cov L Damb)
    (N_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  -L.tanProj x (Damb.deriv N_sec X x)

/-- Lightlike transversal connection `∇^l_X N ∈ ltr(T_x N)`. -/
def connLtr (_GW : LightlikeGaussWeingarten cov L Damb)
    (N_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I (ι x) :=
  L.ltrProj x (Damb.deriv N_sec X x)

/-- Transversal operator `D^s(X, N) ∈ S(T_x N^⊥)`. -/
def mixedTransvDS (_GW : LightlikeGaussWeingarten cov L Damb)
    (X : Π x : N, TangentSpace I' x)
    (N_sec : Π x : N, TangentSpace I (ι x)) (x : N) : TangentSpace I (ι x) :=
  L.screenTransvProj x (Damb.deriv N_sec X x)

/-- Screen transversal shape operator `A_Z X ∈ T_x N` for `Z ∈ Γ(S(TN^⊥))`. -/
def shapeScreen (_GW : LightlikeGaussWeingarten cov L Damb)
    (Z_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  -L.tanProj x (Damb.deriv Z_sec X x)

/-- Transversal operator `D^l(X, Z) ∈ ltr(T_x N)`. -/
def mixedTransvDL (_GW : LightlikeGaussWeingarten cov L Damb)
    (X : Π x : N, TangentSpace I' x)
    (Z_sec : Π x : N, TangentSpace I (ι x)) (x : N) : TangentSpace I (ι x) :=
  L.ltrProj x (Damb.deriv Z_sec X x)

/-- Screen transversal connection `∇^s_X Z ∈ S(T_x N^⊥)`. -/
def connScreen (_GW : LightlikeGaussWeingarten cov L Damb)
    (Z_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I (ι x) :=
  L.screenTransvProj x (Damb.deriv Z_sec X x)

/-- Induced screen connection `∇^*_X (QY) ∈ S(T_x N)`. -/
def screenConn (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  L.screenProj x (GW.inducedConn X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x)

/-- Screen second fundamental form `h^*(X, QY) ∈ Rad(T_x N)`. -/
def screenSecondFF (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  L.radProj x (GW.inducedConn X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x)

/-- Radical shape operator `A^*_ξ X ∈ S(T_x N)` for `ξ ∈ Γ(Rad(TN))`. -/
def radShape (GW : LightlikeGaussWeingarten cov L Damb)
    (ξ : Π x : N, TangentSpace I' x)
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  -L.screenProj x (GW.inducedConn X ξ x)

/-- Radical transversal connection `∇^{*t}_X ξ ∈ Rad(T_x N)`. -/
def radTransvConn (GW : LightlikeGaussWeingarten cov L Damb)
    (ξ : Π x : N, TangentSpace I' x)
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  L.radProj x (GW.inducedConn X ξ x)

@[simp] theorem hL_mem_ltr (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.hL X Y x ∈ L.lightlikeTransversal x :=
  (L.ltrProj x _).2

@[simp] theorem hS_mem_screenTransversal (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.hS X Y x ∈ L.screenTransversal x :=
  (L.screenTransvProj x _).2

@[simp] theorem connLtr_mem_ltr (GW : LightlikeGaussWeingarten cov L Damb)
    (N_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) :
    GW.connLtr N_sec X x ∈ L.lightlikeTransversal x :=
  (L.ltrProj x _).2

@[simp] theorem mixedTransvDS_mem_screenTransversal (GW : LightlikeGaussWeingarten cov L Damb)
    (X : Π x : N, TangentSpace I' x)
    (N_sec : Π x : N, TangentSpace I (ι x)) (x : N) :
    GW.mixedTransvDS X N_sec x ∈ L.screenTransversal x :=
  (L.screenTransvProj x _).2

@[simp] theorem mixedTransvDL_mem_ltr (GW : LightlikeGaussWeingarten cov L Damb)
    (X : Π x : N, TangentSpace I' x)
    (Z_sec : Π x : N, TangentSpace I (ι x)) (x : N) :
    GW.mixedTransvDL X Z_sec x ∈ L.lightlikeTransversal x :=
  (L.ltrProj x _).2

@[simp] theorem connScreen_mem_screenTransversal (GW : LightlikeGaussWeingarten cov L Damb)
    (Z_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) :
    GW.connScreen Z_sec X x ∈ L.screenTransversal x :=
  (L.screenTransvProj x _).2

@[simp] theorem screenConn_mem_screen (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.screenConn X Y x ∈ L.screen x :=
  (L.screenProj x _).2

theorem screenSecondFF_mem_rad (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.screenSecondFF X Y x ∈ radicalDistribution (I' := I') g ι x :=
  (L.radProj x _).2

@[simp] theorem radShape_mem_screen (GW : LightlikeGaussWeingarten cov L Damb)
    (ξ X : Π x : N, TangentSpace I' x) (x : N) :
    GW.radShape ξ X x ∈ L.screen x :=
  Submodule.neg_mem _ (L.screenProj x _).2

theorem radTransvConn_mem_rad (GW : LightlikeGaussWeingarten cov L Damb)
    (ξ X : Π x : N, TangentSpace I' x) (x : N) :
    GW.radTransvConn ξ X x ∈ radicalDistribution (I' := I') g ι x :=
  (L.radProj x _).2

/-- **Gauss formula**: `∇̄_X (dι Y) = dι(∇_X Y) + h^l(X, Y) + h^s(X, Y)`. -/
theorem gauss_formula (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x =
      mfderiv I' I ι x (GW.inducedConn X Y x) + GW.hL X Y x + GW.hS X Y x :=
  L.eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj x _

/-- **Weingarten formula along `ltr(TN)`**:
`∇̄_X N = -dι(A_N X) + ∇^l_X N + D^s(X, N)`. -/
theorem weingarten_ltr (GW : LightlikeGaussWeingarten cov L Damb)
    (N_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) :
    Damb.deriv N_sec X x =
      -(mfderiv I' I ι x (GW.shapeLtr N_sec X x)) +
        GW.connLtr N_sec X x + GW.mixedTransvDS X N_sec x := by
  have hd := L.eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj x (Damb.deriv N_sec X x)
  simpa only [shapeLtr, connLtr, mixedTransvDS, map_neg, neg_neg] using hd

/-- **Weingarten formula along `S(TN^⊥)`**:
`∇̄_X Z = -dι(A_Z X) + D^l(X, Z) + ∇^s_X Z`. -/
theorem weingarten_screenTransversal (GW : LightlikeGaussWeingarten cov L Damb)
    (Z_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) :
    Damb.deriv Z_sec X x =
      -(mfderiv I' I ι x (GW.shapeScreen Z_sec X x)) +
        GW.mixedTransvDL X Z_sec x + GW.connScreen Z_sec X x := by
  have hd := L.eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj x (Damb.deriv Z_sec X x)
  simpa only [shapeScreen, mixedTransvDL, connScreen, map_neg, neg_neg] using hd

/-- **Screen Gauss formula**: `∇_X (Q Y) = ∇^*_X (Q Y) + h^*(X, Q Y)`. -/
theorem screen_gauss (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.inducedConn X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x =
      GW.screenConn X Y x + GW.screenSecondFF X Y x := by
  rw [add_comm]
  exact (L.radProj_add_screenProj x _).symm

/-- **Radical Weingarten formula**: `∇_X ξ = -A^*_ξ X + ∇^{*t}_X ξ`. -/
theorem rad_weingarten (GW : LightlikeGaussWeingarten cov L Damb)
    (ξ X : Π x : N, TangentSpace I' x) (x : N) :
    GW.inducedConn X ξ x = -GW.radShape ξ X x + GW.radTransvConn ξ X x := by
  simp only [radShape, radTransvConn, neg_neg]
  rw [add_comm]
  exact (L.radProj_add_screenProj x _).symm

private theorem torsion_decomp (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π x : N, TangentSpace I' x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (GW.inducedConn X Y x - GW.inducedConn Y X x = mlieBracket I' X Y x) ∧
      (GW.hL X Y x - GW.hL Y X x = 0) ∧
      (GW.hS X Y x - GW.hS Y X x = 0) := by
  have htf := Damb.torsion_free hX hY
  rw [GW.gauss_formula X Y x, GW.gauss_formula Y X x] at htf
  have hdiff : mfderiv I' I ι x (GW.inducedConn X Y x - GW.inducedConn Y X x) +
      (GW.hL X Y x - GW.hL Y X x) + (GW.hS X Y x - GW.hS Y X x) =
      mfderiv I' I ι x (mlieBracket I' X Y x) + 0 + 0 := by
    rw [map_sub]
    calc mfderiv I' I ι x (GW.inducedConn X Y x) - mfderiv I' I ι x (GW.inducedConn Y X x) +
          (GW.hL X Y x - GW.hL Y X x) + (GW.hS X Y x - GW.hS Y X x)
        = (mfderiv I' I ι x (GW.inducedConn X Y x) + GW.hL X Y x + GW.hS X Y x) -
            (mfderiv I' I ι x (GW.inducedConn Y X x) + GW.hL Y X x + GW.hS Y X x) := by abel
      _ = mfderiv I' I ι x (mlieBracket I' X Y x) + 0 + 0 := by rw [htf, add_zero, add_zero]
  exact L.decomp_unique (Submodule.sub_mem _ (GW.hL_mem_ltr X Y x) (GW.hL_mem_ltr Y X x))
    (Submodule.zero_mem _)
    (Submodule.sub_mem _ (GW.hS_mem_screenTransversal X Y x) (GW.hS_mem_screenTransversal Y X x))
    (Submodule.zero_mem _) hdiff

/-- **Torsion-freeness of the induced connection `∇`**: `∇_X Y - ∇_Y X = [X, Y]`. -/
theorem inducedConn_sub_inducedConn_eq_mlieBracket (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π x : N, TangentSpace I' x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    GW.inducedConn X Y x - GW.inducedConn Y X x = mlieBracket I' X Y x :=
  (GW.torsion_decomp hX hY).1

/-- **Symmetry of `h^l`** for differentiable vector fields `X, Y`. -/
theorem hL_symm (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π x : N, TangentSpace I' x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    GW.hL X Y x = GW.hL Y X x :=
  sub_eq_zero.mp (GW.torsion_decomp hX hY).2.1

/-- **Symmetry of `h^s`** for differentiable vector fields `X, Y`. -/
theorem hS_symm (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π x : N, TangentSpace I' x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    GW.hS X Y x = GW.hS Y X x :=
  sub_eq_zero.mp (GW.torsion_decomp hX hY).2.2

/-- **Non-metricity identity**:
`(∇_X ρ)(Y, Z) = g(h^l(X, Y), dι Z) + g(h^l(X, Z), dι Y)`. -/
theorem non_metricity_identity (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y Z : Π y : N, TangentSpace I' y}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hZ : ∃ Z_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Z_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Z y) = Z_ext (ι y)) :
    mvfderiv I' (fun y ↦ inducedMetric (I' := I') g ι y (Y y) (Z y)) x (X x) -
      inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) -
      inducedMetric (I' := I') g ι x (Y x) (GW.inducedConn X Z x) =
      g (ι x) (GW.hL X Y x) (mfderiv I' I ι x (Z x)) +
        g (ι x) (GW.hL X Z x) (mfderiv I' I ι x (Y x)) := by
  have hm := Damb.metric_compat hY hZ X
  rw [GW.gauss_formula X Y x, GW.gauss_formula X Z x] at hm
  have hY_ortho : g (ι x) (GW.hS X Y x) (mfderiv I' I ι x (Z x)) = 0 :=
    L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal X Y x) (Z x)
  have hZ_ortho : g (ι x) (mfderiv I' I ι x (Y x)) (GW.hS X Z x) = 0 := by
    rw [g.apply_comm]
    exact L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal X Z x) (Y x)
  simp only [inducedMetric_apply, map_add, add_apply, hY_ortho, hZ_ortho, add_zero] at hm ⊢
  rw [g.apply_comm (ι x) (mfderiv I' I ι x (Y x)) (GW.hL X Z x)] at hm
  linarith

/-- **Fundamental identity (Eq. 7 of Duggal--Bejancu)**:
`g(h^s(X, Y), Z) + g(dι Y, D^l(X, Z)) = ρ(A_Z X, Y)`. -/
theorem eq7_identity (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π y : N, TangentSpace I' y} {Z_sec : Π y : N, TangentSpace I (ι y)}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hZ : ∃ Z_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Z_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, Z_sec y = Z_ext (ι y))
    (hZ_mem : ∀ y, Z_sec y ∈ L.screenTransversal y) :
    g (ι x) (GW.hS X Y x) (Z_sec x) +
      g (ι x) (mfderiv I' I ι x (Y x)) (GW.mixedTransvDL X Z_sec x) =
      inducedMetric (I' := I') g ι x (GW.shapeScreen Z_sec X x) (Y x) := by
  have h0 : (fun y ↦ g (ι y) (mfderiv I' I ι y (Y y)) (Z_sec y)) = fun _ ↦ 0 := by
    ext y
    rw [g.apply_comm]
    exact L.screenTransversal_le_normal y (hZ_mem y) (Y y)
  have hm := Damb.metric_compat hY hZ X
  rw [h0, mvfderiv_const, zero_apply,
    GW.gauss_formula X Y x, GW.weingarten_screenTransversal Z_sec X x] at hm
  have h1 : g (ι x) (mfderiv I' I ι x (GW.inducedConn X Y x)) (Z_sec x) = 0 := by
    rw [g.apply_comm]
    exact L.screenTransversal_le_normal x (hZ_mem x) _
  have h2 : g (ι x) (GW.hL X Y x) (Z_sec x) = 0 :=
    L.ortho_ltr_screenTransversal x (GW.hL_mem_ltr X Y x) (hZ_mem x)
  have h3 : g (ι x) (mfderiv I' I ι x (Y x)) (GW.connScreen Z_sec X x) = 0 := by
    rw [g.apply_comm]
    exact L.screenTransversal_le_normal x (GW.connScreen_mem_screenTransversal Z_sec X x) _
  simp only [map_add, map_neg, add_apply, h1, h2, h3, zero_add, add_zero] at hm
  have hsymm : g (ι x) (mfderiv I' I ι x (Y x)) (mfderiv I' I ι x (GW.shapeScreen Z_sec X x)) =
      inducedMetric (I' := I') g ι x (GW.shapeScreen Z_sec X x) (Y x) :=
    g.apply_comm (ι x) _ _
  linarith

/-- **Fundamental identity (Eq. 8, first part)**:
`g(h^l(X, Q Y), ξ) = ρ(A^*_ξ X, Q Y)`. -/
theorem eq8_rad_identity (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y ξ : Π y : N, TangentSpace I' y}
    (hQY : ∃ QY_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% QY_ext) (ι x) ∧
        ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (L.screenProj y (Y y)) = QY_ext (ι y))
    (hξ : ∃ ξ_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% ξ_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (ξ y) = ξ_ext (ι y))
    (hξ_mem : ∀ y, ξ y ∈ radicalDistribution (I' := I') g ι y) :
    g (ι x) (GW.hL X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x)
      (mfderiv I' I ι x (ξ x)) =
      inducedMetric (I' := I') g ι x (GW.radShape ξ X x) (L.screenProj x (Y x)) := by
  have h0 : (fun y ↦ g (ι y) (mfderiv I' I ι y (L.screenProj y (Y y)))
      (mfderiv I' I ι y (ξ y))) = fun _ ↦ 0 := by
    ext y
    rw [g.apply_comm]
    exact (mem_radicalDistribution_iff g ι y (ξ y)).mp (hξ_mem y) _
  have hm := Damb.metric_compat hQY hξ X
  rw [h0, mvfderiv_const, zero_apply,
    GW.gauss_formula X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x,
    GW.gauss_formula X ξ x, GW.rad_weingarten ξ X x] at hm
  have h1 : g (ι x) (mfderiv I' I ι x
      (GW.inducedConn X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x))
      (mfderiv I' I ι x (ξ x)) = 0 := by
    rw [g.apply_comm]
    exact (mem_radicalDistribution_iff g ι x (ξ x)).mp (hξ_mem x) _
  have h2 : g (ι x) (GW.hS X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x)
      (mfderiv I' I ι x (ξ x)) = 0 :=
    L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal _ _ x) _
  have h3 : g (ι x) (mfderiv I' I ι x (L.screenProj x (Y x)))
      (mfderiv I' I ι x (GW.radTransvConn ξ X x)) = 0 := by
    rw [g.apply_comm]
    exact (mem_radicalDistribution_iff g ι x _).mp (GW.radTransvConn_mem_rad ξ X x) _
  have h4 : g (ι x) (mfderiv I' I ι x (L.screenProj x (Y x))) (GW.hS X ξ x) = 0 := by
    rw [g.apply_comm]
    exact L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal X ξ x) _
  have h5 : g (ι x) (mfderiv I' I ι x (L.screenProj x (Y x))) (GW.hL X ξ x) = 0 := by
    rw [g.apply_comm]
    exact L.ortho_ltr_screen x (GW.hL_mem_ltr X ξ x) (L.screenProj x (Y x)).2
  simp only [map_add, map_neg, add_apply,
    h1, h2, h3, h4, h5, zero_add, add_zero] at hm
  have hsymm : g (ι x) (mfderiv I' I ι x (L.screenProj x (Y x)))
      (mfderiv I' I ι x (GW.radShape ξ X x)) =
      inducedMetric (I' := I') g ι x (GW.radShape ξ X x) (L.screenProj x (Y x)) :=
    g.apply_comm (ι x) _ _
  linarith

/-- **Radical parallelism criterion (Duggal--Bejancu Theorem 4.1, part 1)**: `∇_X Y ∈ Rad(TN)`
for all differentiable `Y ∈ Γ(Rad(TN))` if and only if `h^l(X, Z) = 0` for all differentiable
`Z ∈ Γ(S(TN))`. -/
theorem rad_parallel_iff_hL_screen_eq_zero (GW : LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : ∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
      ∃ Y_ext : Π z : M, TangentSpace I z,
        MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hrad_ext : ∀ ξ₀ ∈ radicalDistribution (I' := I') g ι x,
      ∃ Y : Π y : N, TangentSpace I' y,
        MDiffAt (T% Y) x ∧ (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) ∧ Y x = ξ₀)
    (hscr_ext : ∀ w₀ ∈ L.screen x,
      ∃ Z : Π y : N, TangentSpace I' y,
        MDiffAt (T% Z) x ∧ (∀ y, Z y ∈ L.screen y) ∧ Z x = w₀) :
    (∀ (X Y : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Y) x →
      (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) →
        GW.inducedConn X Y x ∈ radicalDistribution (I' := I') g ι x) ↔
      (∀ (X Z : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Z) x →
        (∀ y, Z y ∈ L.screen y) → GW.hL X Z x = 0) := by
  have hkey : ∀ (X Y Z : Π y : N, TangentSpace I' y),
      MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) →
      (∀ y, Z y ∈ L.screen y) →
      inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) +
        g (ι x) (mfderiv I' I ι x (Y x)) (GW.hL X Z x) = 0 := by
    intro X Y Z hY_diff hZ_diff hY hZ
    have h0 : (fun y ↦ inducedMetric (I' := I') g ι y (Y y) (Z y)) = fun _ ↦ 0 := by
      ext y
      exact (mem_radicalDistribution_iff g ι y (Y y)).mp (hY y) (Z y)
    have hnm := GW.non_metricity_identity (X := X) (Y := Y) (Z := Z)
      (hdiff Y hY_diff) (hdiff Z hZ_diff)
    rw [h0, mvfderiv_const, zero_apply, zero_sub] at hnm
    have hYZ : inducedMetric (I' := I') g ι x (Y x) (GW.inducedConn X Z x) = 0 :=
      (mem_radicalDistribution_iff g ι x (Y x)).mp (hY x) _
    have hL_Z : g (ι x) (GW.hL X Y x) (mfderiv I' I ι x (Z x)) = 0 :=
      L.ortho_ltr_screen x (GW.hL_mem_ltr X Y x) (hZ x)
    rw [hYZ, sub_zero, hL_Z, zero_add, g.apply_comm] at hnm
    linarith
  refine ⟨fun hrad X Z hX_diff hZ_diff hZ ↦ ?_, fun hhL X Y hX_diff hY_diff hY ↦ ?_⟩
  · refine L.nondegenerate_rad_ltr_right x (GW.hL_mem_ltr X Z x) fun ξ₀ hξ₀ ↦ ?_
    rcases hrad_ext ξ₀ hξ₀ with ⟨Y, hY_diff, hY_mem, hYx⟩
    have h1 := hkey X Y Z hY_diff hZ_diff hY_mem hZ
    have h2 : inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) = 0 :=
      (mem_radicalDistribution_iff g ι x _).mp (hrad X Y hX_diff hY_diff hY_mem) (Z x)
    rw [h2, zero_add, hYx] at h1
    exact h1
  · rw [mem_radicalDistribution_iff]
    intro W
    have hW := (L.radProj_add_screenProj x W).symm
    rcases hscr_ext (L.screenProj x W : TangentSpace I' x) (L.screenProj x W).2 with
      ⟨Z, hZ_diff, hZ_mem, hZx⟩
    have h1 := hkey X Y Z hY_diff hZ_diff hY hZ_mem
    rw [hhL X Z hX_diff hZ_diff hZ_mem, map_zero, add_zero, hZx] at h1
    calc inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) W
        = inducedMetric (I' := I') g ι x (GW.inducedConn X Y x)
            ((L.radProj x W : TangentSpace I' x) + (L.screenProj x W : TangentSpace I' x)) := by
            conv_lhs => rw [hW]
      _ = inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (L.radProj x W) +
            inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (L.screenProj x W) := by
            exact map_add _ _ _
      _ = 0 := by
            have hradW :
                inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (L.radProj x W) = 0 := by
              rw [(inducedMetric_symm g ι x).eq]
              exact (mem_radicalDistribution_iff g ι x _).mp (L.radProj x W).2 _
            rw [hradW, h1, add_zero]

/-- **Vanishing of `h^l` implies metricity of `∇` and parallelism of `Rad(TN)`**
(Duggal--Bejancu Theorem 4.1, part 2). -/
theorem isMetricConnection_of_hL_eq_zero (GW : LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : ∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
      ∃ Y_ext : Π z : M, TangentSpace I z,
        MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hrad_ext : ∀ ξ₀ ∈ radicalDistribution (I' := I') g ι x,
      ∃ Y : Π y : N, TangentSpace I' y,
        MDiffAt (T% Y) x ∧ (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) ∧ Y x = ξ₀)
    (hscr_ext : ∀ w₀ ∈ L.screen x,
      ∃ Z : Π y : N, TangentSpace I' y,
        MDiffAt (T% Z) x ∧ (∀ y, Z y ∈ L.screen y) ∧ Z x = w₀)
    (hhL : ∀ X Y : Π y : N, TangentSpace I' y,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → GW.hL X Y x = 0) :
    (∀ X Y Z : Π y : N, TangentSpace I' y,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      mvfderiv I' (fun y ↦ inducedMetric (I' := I') g ι y (Y y) (Z y)) x (X x) =
        inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) +
          inducedMetric (I' := I') g ι x (Y x) (GW.inducedConn X Z x)) ∧
      (∀ (X Y : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Y) x →
        (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) →
          GW.inducedConn X Y x ∈ radicalDistribution (I' := I') g ι x) := by
  refine ⟨fun X Y Z _ hY hZ ↦ ?_, ?_⟩
  · have h1 := GW.non_metricity_identity (X := X) (Y := Y) (Z := Z)
      (hdiff Y hY) (hdiff Z hZ)
    simp only [hhL X Y ‹_› hY, hhL X Z ‹_› hZ, map_zero, zero_apply, add_zero] at h1
    linarith
  · exact (GW.rad_parallel_iff_hL_screen_eq_zero x hdiff hrad_ext hscr_ext).mpr
      fun X Z hX hZ _ ↦ hhL X Z hX hZ

end LightlikeGaussWeingarten

end GaussWeingarten

/-! ### 5. Flat Indefinite Kaehler Model Witnesses -/

section FlatWitness

/-- The negative-definite bilinear form `((x₁, y₁), (x₂, y₂)) ↦ -x₁ * x₂ - y₁ * y₂` on `ℝ × ℝ`. -/
def negPlaneBilin : LinearMap.BilinForm ℝ (ℝ × ℝ) where
  toFun u :=
    { toFun := fun v ↦ -u.1 * v.1 - u.2 * v.2
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp; ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp; ring

theorem negPlaneBilin_isSymm : negPlaneBilin.IsSymm := ⟨fun _ _ ↦ by simp [negPlaneBilin]; ring⟩

theorem negPlaneBilin_nondegenerate : negPlaneBilin.Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro u hu
  have h1 := hu (1, 0); have h2 := hu (0, 1)
  simp only [negPlaneBilin, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
  apply Prod.ext <;> simp <;> linarith

/-- Constant bilinear form `-p₀ q₀ - p₁ q₁ + p₂ q₂ + p₃ q₃` on `EuclideanSpace ℝ (Fin 4)`. -/
def stdIndefiniteBilin : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  let B₀ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) :=
    { toFun := fun p ↦
        { toFun := fun q ↦ -p 0 * q 0 - p 1 * q 1 + p 2 * q 2 + p 3 * q 3
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring }
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ LinearMap.toContinuousLinearMap (B₀ p)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [B₀]; ring
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [B₀] }

@[simp] theorem stdIndefiniteBilin_apply (p q : EuclideanSpace ℝ (Fin 4)) :
    stdIndefiniteBilin p q = -p 0 * q 0 - p 1 * q 1 + p 2 * q 2 + p 3 * q 3 := rfl

/-- Linear complex structure `(x₀, x₁, x₂, x₃) ↦ (-x₁, x₀, -x₃, x₂)` on
`EuclideanSpace ℝ (Fin 4)`. -/
def stdIndefiniteJ₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-p 1, p 0, -p 3, p 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp] theorem stdIndefiniteJ₀_apply (p : EuclideanSpace ℝ (Fin 4)) :
    stdIndefiniteJ₀ p = (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-p 1, p 0, -p 3, p 2] := rfl

/-- Constant smooth almost complex structure `(x₀, x₁, x₂, x₃) ↦ (-x₁, x₀, -x₃, x₂)` on
`EuclideanSpace ℝ (Fin 4)`. -/
def stdIndefiniteJ : TauCeti.SmoothAlmostComplexStructure
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
  TauCeti.SmoothAlmostComplexStructure.const stdIndefiniteJ₀ (fun p ↦ by
    ext i; fin_cases i <;> simp)

/-- **Positive witness**: `stdIndefiniteJ₀` is `stdIndefiniteBilin`-Hermitian
(`B(J₀ u, J₀ v) = B(u, v)`) on `ℝ⁴₂`. -/
theorem stdIndefiniteBilin_hermitian_stdIndefiniteJ₀ (p q : EuclideanSpace ℝ (Fin 4)) :
    stdIndefiniteBilin (stdIndefiniteJ₀ p) (stdIndefiniteJ₀ q) = stdIndefiniteBilin p q := by
  simp [stdIndefiniteBilin_apply, stdIndefiniteJ₀_apply]
  ring

/-- **Negative witness**: swapping the two coordinate planes via
`(x₀, x₁, x₂, x₃) ↦ (-x₂, -x₃, x₀, x₁)` satisfies `(J'₀)² = -Id` on `ℝ⁴₂`
but breaks metric compatibility `B(J'₀ u, J'₀ v) = B(u, v)`. -/
theorem not_stdIndefiniteBilin_hermitian_antiHermitian :
    ∃ J'₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
      (∀ p, J'₀ (J'₀ p) = -p) ∧
      ¬ ∀ p q, stdIndefiniteBilin (J'₀ p) (J'₀ q) = stdIndefiniteBilin p q := by
  let J'₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-p 2, -p 3, p 0, p 1]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hJ'₀ : ∀ p, J'₀ p =
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-p 2, -p 3, p 0, p 1] := fun _ ↦ rfl
  refine ⟨J'₀, fun p ↦ by ext i; fin_cases i <;> simp [hJ'₀], fun hH ↦ ?_⟩
  have h := hH (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  simp [hJ'₀, stdIndefiniteBilin_apply] at h
  norm_num at h
end FlatWitness
end LightlikeDefs
end PseudoRiemannian
