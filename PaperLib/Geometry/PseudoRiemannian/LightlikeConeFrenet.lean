module

public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lightlike-Cone Null Frenet Frames in Neutral Four-Space

Moving-frame calculus of null curves on the lightlike cone $Q_2^3 \subset E_2^4$ in neutral
pseudo-Euclidean four-space under standard Lean axioms:

- `PseudoEuclidean.e42Bilin`, `PseudoEuclidean.e42QuadraticForm`,
  `PseudoEuclidean.bilinLightlikeCone`, `PseudoEuclidean.standardBilinLightlikeCone`,
  `PseudoEuclidean.deriv_e42Inner` (`lcf:sec-cone`).
- `PseudoEuclidean.LightlikeConeNullFrenetFrame` with `frameCombo`, curvature recovery (`h_eq`,
  `kappa1_eq`, `kappa2_eq`), pairing (`e42Inner_frameCombo`, `e42Inner_frameCombo_self`), basis
  expansion (`frameCombo_eq_zero_iff`, `eq_frameCombo_of_e42Inner`), derivatives
  (`deriv_frameCombo`, `deriv_normalized_frameCombo`), and `ofInnerProducts` (`lcf:sec-frame`).
- `PseudoEuclidean.orthoNull13`, `PseudoEuclidean.orthoNull14`, `PseudoEuclidean.coneCurveParam`,
  `PseudoEuclidean.coneCurveConstM`, `PseudoEuclidean.transversalNOfParam`, and
  `PseudoEuclidean.transversalWOfParam` (`lcf:sec-param`).
- `PseudoEuclidean.wittBasisE1`–`PseudoEuclidean.wittBasisE4`, `PseudoEuclidean.wittVec`,
  `PseudoEuclidean.exampleNullConeFrenetFrame`, `exampleNullConeFrenetFrame_curvatures_ne_zero`,
  and negative sharpness witnesses (`lcf:sec-witnesses`).
-/

public section

open scoped BigOperators

noncomputable section

namespace PseudoEuclidean

section ConeGeometry

private lemma e42Inner_comm (u v : Fin 4 → ℝ) : e42Inner u v = e42Inner v u :=
  signedInner_comm e42Sign u v

private lemma e42Inner_zero_left (v : Fin 4 → ℝ) : e42Inner 0 v = 0 :=
  signedInner_zero_left e42Sign v

private lemma e42Inner_add_left (u₁ u₂ v : Fin 4 → ℝ) :
    e42Inner (u₁ + u₂) v = e42Inner u₁ v + e42Inner u₂ v :=
  signedInner_add_left e42Sign u₁ u₂ v

private lemma e42Inner_add_right (u v₁ v₂ : Fin 4 → ℝ) :
    e42Inner u (v₁ + v₂) = e42Inner u v₁ + e42Inner u v₂ :=
  signedInner_add_right e42Sign u v₁ v₂

private lemma e42Inner_sub_left (u₁ u₂ v : Fin 4 → ℝ) :
    e42Inner (u₁ - u₂) v = e42Inner u₁ v - e42Inner u₂ v :=
  signedInner_sub_left e42Sign u₁ u₂ v

private lemma e42Inner_smul_left (c : ℝ) (u v : Fin 4 → ℝ) :
    e42Inner (c • u) v = c * e42Inner u v :=
  signedInner_smul_left e42Sign c u v

private lemma e42Inner_smul_right (c : ℝ) (u v : Fin 4 → ℝ) :
    e42Inner u (c • v) = c * e42Inner u v :=
  signedInner_smul_right e42Sign c u v

private lemma hasDerivAt_coord {u : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {t : ℝ}
    (hu : HasDerivAt u v t) (i : Fin 4) : HasDerivAt (fun s ↦ u s i) (v i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hu

private lemma hasDerivAt_fin4 {u : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {t : ℝ}
    (h : ∀ i : Fin 4, HasDerivAt (fun s ↦ u s i) (v i) t) : HasDerivAt u v t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt u
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v i)) t :=
    hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt
  convert hpi using 1; ext c; simp

/-- Neutral pseudo-Euclidean symmetric bilinear form on `Fin 4 → ℝ` of signature `(+, +, -, -)`. -/
def e42Bilin : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := signedBilinForm e42Sign

/-- Definitional unfolding of `PseudoEuclidean.e42Bilin`. -/
theorem e42Bilin_def : e42Bilin = signedBilinForm e42Sign := by rfl

/-- Explicit coordinate formula for `PseudoEuclidean.e42Bilin`. -/
@[simp] theorem e42Bilin_apply (u v : Fin 4 → ℝ) :
    e42Bilin u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := e42Inner_apply u v

/-- Identification of `PseudoEuclidean.e42Bilin` with `PseudoEuclidean.e42Inner`. -/
theorem e42Bilin_eq_e42Inner (u v : Fin 4 → ℝ) : e42Bilin u v = e42Inner u v := by rfl

/-- Quadratic form on `Fin 4 → ℝ` associated with `PseudoEuclidean.e42Bilin`. -/
def e42QuadraticForm : QuadraticForm ℝ (Fin 4 → ℝ) := e42Bilin.toQuadraticMap

/-- Definitional unfolding of `PseudoEuclidean.e42QuadraticForm`. -/
theorem e42QuadraticForm_def : e42QuadraticForm = e42Bilin.toQuadraticMap := by rfl

/-- Explicit coordinate formula for `PseudoEuclidean.e42QuadraticForm`. -/
@[simp] theorem e42QuadraticForm_apply (v : Fin 4 → ℝ) :
    e42QuadraticForm v = v 0 * v 0 + v 1 * v 1 - v 2 * v 2 - v 3 * v 3 := by
  rw [e42QuadraticForm_def, LinearMap.BilinMap.toQuadraticMap_apply, e42Bilin_apply]

/-- Lightlike (null) cone centered at `c` with respect to a bilinear form `B`. -/
def bilinLightlikeCone {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (c : V) : Set V :=
  {x | TauCeti.Manifold.IsNullVec B (x - c)}

/-- Definitional unfolding of `PseudoEuclidean.bilinLightlikeCone`. -/
theorem bilinLightlikeCone_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (c : V) :
    bilinLightlikeCone B c = {x | TauCeti.Manifold.IsNullVec B (x - c)} := by rfl

/-- Membership characterization for `PseudoEuclidean.bilinLightlikeCone`. -/
@[simp] theorem mem_bilinLightlikeCone_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {c x : V} :
    x ∈ bilinLightlikeCone B c ↔ TauCeti.Manifold.IsNullVec B (x - c) := by rfl

/-- Standard lightlike cone centered at the origin `0` with respect to `B`. -/
def standardBilinLightlikeCone {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) : Set V := bilinLightlikeCone B 0

/-- Definitional unfolding of `PseudoEuclidean.standardBilinLightlikeCone`. -/
theorem standardBilinLightlikeCone_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) : standardBilinLightlikeCone B = bilinLightlikeCone B 0 := by rfl

/-- Membership characterization for `PseudoEuclidean.standardBilinLightlikeCone`. -/
@[simp] theorem mem_standardBilinLightlikeCone_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {x : V} :
    x ∈ standardBilinLightlikeCone B ↔ TauCeti.Manifold.IsNullVec B x := by
  simp [standardBilinLightlikeCone_def]

/-- Product rule for `deriv` of the neutral `E_2^4` inner product of two differentiable curves. -/
theorem deriv_e42Inner {u v : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ e42Inner (u s) (v s)) t =
      e42Inner (deriv u t) (v t) + e42Inner (u t) (deriv v t) :=
  (hasDerivAt_e42Inner hu.hasDerivAt hv.hasDerivAt).deriv

end ConeGeometry

section NullFrenetFrame

/-- A natural lightlike-cone null Frenet frame `(γ, ξ, N, W)` with curvature functions
`(h, κ₁, κ₂)` along a smooth null curve `γ : ℝ → Q_2^3 ⊂ E_2^4`. -/
structure LightlikeConeNullFrenetFrame where
  /-- Base lightlike curve `γ : ℝ → Q_2^3`. -/
  γ : ℝ → Fin 4 → ℝ
  /-- Null tangent vector field `ξ = γ'`. -/
  ξ : ℝ → Fin 4 → ℝ
  /-- Transversal null vector field `N` dual to `ξ`. -/
  N : ℝ → Fin 4 → ℝ
  /-- Transversal null vector field `W` dual to `γ`. -/
  W : ℝ → Fin 4 → ℝ
  /-- First cone curvature function `h`. -/
  h : ℝ → ℝ
  /-- Second cone curvature function `κ₁`. -/
  κ₁ : ℝ → ℝ
  /-- Third cone curvature function `κ₂`. -/
  κ₂ : ℝ → ℝ
  /-- Global differentiability of `γ`. -/
  diff_γ : Differentiable ℝ γ
  /-- Global differentiability of `ξ`. -/
  diff_ξ : Differentiable ℝ ξ
  /-- Global differentiability of `N`. -/
  diff_N : Differentiable ℝ N
  /-- Global differentiability of `W`. -/
  diff_W : Differentiable ℝ W
  /-- Lightlike condition `⟨γ, γ⟩ = 0`. -/
  inner_γγ : ∀ t, e42Inner (γ t) (γ t) = 0
  /-- Orthogonality `⟨γ, ξ⟩ = 0`. -/
  inner_γξ : ∀ t, e42Inner (γ t) (ξ t) = 0
  /-- Orthogonality `⟨γ, N⟩ = 0`. -/
  inner_γN : ∀ t, e42Inner (γ t) (N t) = 0
  /-- Lightlike tangent condition `⟨ξ, ξ⟩ = 0`. -/
  inner_ξξ : ∀ t, e42Inner (ξ t) (ξ t) = 0
  /-- Orthogonality `⟨ξ, W⟩ = 0`. -/
  inner_ξW : ∀ t, e42Inner (ξ t) (W t) = 0
  /-- Transversal duality `⟨ξ, N⟩ = 1`. -/
  inner_ξN : ∀ t, e42Inner (ξ t) (N t) = 1
  /-- Transversal duality `⟨γ, W⟩ = 1`. -/
  inner_γW : ∀ t, e42Inner (γ t) (W t) = 1
  /-- Lightlike condition `⟨N, N⟩ = 0`. -/
  inner_NN : ∀ t, e42Inner (N t) (N t) = 0
  /-- Lightlike condition `⟨W, W⟩ = 0`. -/
  inner_WW : ∀ t, e42Inner (W t) (W t) = 0
  /-- Orthogonality `⟨N, W⟩ = 0`. -/
  inner_NW : ∀ t, e42Inner (N t) (W t) = 0
  /-- First Frenet equation `γ' = ξ`. -/
  deriv_γ : ∀ t, deriv γ t = ξ t
  /-- Second Frenet equation `ξ' = h • ξ + κ₁ • γ`. -/
  deriv_ξ : ∀ t, deriv ξ t = h t • ξ t + κ₁ t • γ t
  /-- Third Frenet equation `N' = (-h) • N + κ₂ • γ - W`. -/
  deriv_N : ∀ t, deriv N t = (-h t) • N t + κ₂ t • γ t - W t
  /-- Fourth Frenet equation `W' = (-κ₂) • ξ - κ₁ • N`. -/
  deriv_W : ∀ t, deriv W t = (-κ₂ t) • ξ t - κ₁ t • N t

namespace LightlikeConeNullFrenetFrame

variable (F : LightlikeConeNullFrenetFrame)

/-- The base curve `F.γ t` lies on the standard lightlike cone of `e42Bilin`. -/
theorem mem_standardLightlikeCone (t : ℝ) : F.γ t ∈ standardBilinLightlikeCone e42Bilin := by
  rw [mem_standardBilinLightlikeCone_iff, TauCeti.Manifold.isNullVec_iff, e42Bilin_eq_e42Inner]
  exact F.inner_γγ t

/-- Symmetry of `⟨ξ, γ⟩ = 0`. -/
theorem inner_ξγ (t : ℝ) : e42Inner (F.ξ t) (F.γ t) = 0 :=
  (e42Inner_comm _ _).trans (F.inner_γξ t)

/-- Symmetry of `⟨N, γ⟩ = 0`. -/
theorem inner_Nγ (t : ℝ) : e42Inner (F.N t) (F.γ t) = 0 :=
  (e42Inner_comm _ _).trans (F.inner_γN t)

/-- Symmetry of `⟨W, ξ⟩ = 0`. -/
theorem inner_Wξ (t : ℝ) : e42Inner (F.W t) (F.ξ t) = 0 :=
  (e42Inner_comm _ _).trans (F.inner_ξW t)

/-- Symmetry of `⟨N, ξ⟩ = 1`. -/
theorem inner_Nξ (t : ℝ) : e42Inner (F.N t) (F.ξ t) = 1 :=
  (e42Inner_comm _ _).trans (F.inner_ξN t)

/-- Symmetry of `⟨W, γ⟩ = 1`. -/
theorem inner_Wγ (t : ℝ) : e42Inner (F.W t) (F.γ t) = 1 :=
  (e42Inner_comm _ _).trans (F.inner_γW t)

/-- Symmetry of `⟨W, N⟩ = 0`. -/
theorem inner_WN (t : ℝ) : e42Inner (F.W t) (F.N t) = 0 :=
  (e42Inner_comm _ _).trans (F.inner_NW t)

/-- Linear combination `a₁ • γ t + a₂ • ξ t + a₃ • N t + a₄ • W t` in the null Frenet frame. -/
def frameCombo (t a₁ a₂ a₃ a₄ : ℝ) : Fin 4 → ℝ :=
  a₁ • F.γ t + a₂ • F.ξ t + a₃ • F.N t + a₄ • F.W t

/-- Definitional unfolding of `PseudoEuclidean.LightlikeConeNullFrenetFrame.frameCombo`. -/
theorem frameCombo_def (t a₁ a₂ a₃ a₄ : ℝ) :
    F.frameCombo t a₁ a₂ a₃ a₄ = a₁ • F.γ t + a₂ • F.ξ t + a₃ • F.N t + a₄ • F.W t := by rfl

/-- Coordinate evaluation of `PseudoEuclidean.LightlikeConeNullFrenetFrame.frameCombo`. -/
@[simp] theorem frameCombo_apply (t a₁ a₂ a₃ a₄ : ℝ) (i : Fin 4) :
    F.frameCombo t a₁ a₂ a₃ a₄ i =
      a₁ * F.γ t i + a₂ * F.ξ t i + a₃ * F.N t i + a₄ * F.W t i := by
  simp [frameCombo_def]

/-- Recovery of `h t` as `⟨ξ'(t), N(t)⟩`. -/
theorem h_eq (t : ℝ) : F.h t = e42Inner (deriv F.ξ t) (F.N t) := by
  rw [F.deriv_ξ t, e42Inner_add_left, e42Inner_smul_left, e42Inner_smul_left,
    F.inner_ξN t, F.inner_γN t]
  ring

/-- Recovery of `κ₁ t` as `⟨ξ'(t), W(t)⟩`. -/
theorem kappa1_eq (t : ℝ) : F.κ₁ t = e42Inner (deriv F.ξ t) (F.W t) := by
  rw [F.deriv_ξ t, e42Inner_add_left, e42Inner_smul_left, e42Inner_smul_left,
    F.inner_ξW t, F.inner_γW t]
  ring

/-- Recovery of `κ₂ t` as `⟨N'(t), W(t)⟩`. -/
theorem kappa2_eq (t : ℝ) : F.κ₂ t = e42Inner (deriv F.N t) (F.W t) := by
  rw [F.deriv_N t, e42Inner_sub_left, e42Inner_add_left, e42Inner_smul_left,
    e42Inner_smul_left, F.inner_NW t, F.inner_γW t, F.inner_WW t]
  ring

private lemma frame_symm_inners {γ₀ ξ₀ N₀ W₀ : Fin 4 → ℝ}
    (hγξ : e42Inner γ₀ ξ₀ = 0) (hγN : e42Inner γ₀ N₀ = 0)
    (hξW : e42Inner ξ₀ W₀ = 0) (hξN : e42Inner ξ₀ N₀ = 1)
    (hγW : e42Inner γ₀ W₀ = 1) (hNW : e42Inner N₀ W₀ = 0) :
    e42Inner ξ₀ γ₀ = 0 ∧ e42Inner N₀ γ₀ = 0 ∧ e42Inner W₀ ξ₀ = 0 ∧
      e42Inner N₀ ξ₀ = 1 ∧ e42Inner W₀ γ₀ = 1 ∧ e42Inner W₀ N₀ = 0 :=
  ⟨(e42Inner_comm _ _).trans hγξ, (e42Inner_comm _ _).trans hγN,
   (e42Inner_comm _ _).trans hξW, (e42Inner_comm _ _).trans hξN,
   (e42Inner_comm _ _).trans hγW, (e42Inner_comm _ _).trans hNW⟩

private lemma combo_eq_zero_iff_raw {γ₀ ξ₀ N₀ W₀ : Fin 4 → ℝ}
    (hγγ : e42Inner γ₀ γ₀ = 0) (hγξ : e42Inner γ₀ ξ₀ = 0) (hγN : e42Inner γ₀ N₀ = 0)
    (hξξ : e42Inner ξ₀ ξ₀ = 0) (hξW : e42Inner ξ₀ W₀ = 0) (hξN : e42Inner ξ₀ N₀ = 1)
    (hγW : e42Inner γ₀ W₀ = 1) (hNN : e42Inner N₀ N₀ = 0) (hWW : e42Inner W₀ W₀ = 0)
    (hNW : e42Inner N₀ W₀ = 0) (a₁ a₂ a₃ a₄ : ℝ) :
    a₁ • γ₀ + a₂ • ξ₀ + a₃ • N₀ + a₄ • W₀ = 0 ↔
      a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hW := congr_arg (fun u ↦ e42Inner u W₀) h0
    have hN := congr_arg (fun u ↦ e42Inner u N₀) h0
    have hξ := congr_arg (fun u ↦ e42Inner u ξ₀) h0
    have hγ := congr_arg (fun u ↦ e42Inner u γ₀) h0
    obtain ⟨hξγ, hNγ, hWξ, hNξ, hWγ, hWN⟩ := frame_symm_inners hγξ hγN hξW hξN hγW hNW
    simp only [e42Inner_add_left, e42Inner_smul_left, e42Inner_zero_left,
      hγγ, hγξ, hγN, hξξ, hξW, hξN, hγW, hNN, hWW, hNW, hξγ, hNγ, hWξ, hNξ, hWγ, hWN]
      at hW hN hξ hγ
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp

private lemma eq_combo_of_inner_raw {γ₀ ξ₀ N₀ W₀ : Fin 4 → ℝ}
    (hγγ : e42Inner γ₀ γ₀ = 0) (hγξ : e42Inner γ₀ ξ₀ = 0) (hγN : e42Inner γ₀ N₀ = 0)
    (hξξ : e42Inner ξ₀ ξ₀ = 0) (hξW : e42Inner ξ₀ W₀ = 0) (hξN : e42Inner ξ₀ N₀ = 1)
    (hγW : e42Inner γ₀ W₀ = 1) (hNN : e42Inner N₀ N₀ = 0) (hWW : e42Inner W₀ W₀ = 0)
    (hNW : e42Inner N₀ W₀ = 0) (v : Fin 4 → ℝ) :
    v = e42Inner v W₀ • γ₀ + e42Inner v N₀ • ξ₀ +
      e42Inner v ξ₀ • N₀ + e42Inner v γ₀ • W₀ := by
  obtain ⟨hξγ, hNγ, hWξ, hNξ, hWγ, hWN⟩ := frame_symm_inners hγξ hγN hξW hξN hγW hNW
  let basis : Fin 4 → Fin 4 → ℝ := ![γ₀, ξ₀, N₀, W₀]
  have hlin : LinearIndependent ℝ basis := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hcombo : g 0 • γ₀ + g 1 • ξ₀ + g 2 • N₀ + g 3 • W₀ = 0 := by
      simpa [basis, Fin.sum_univ_four, add_assoc] using hg
    obtain ⟨h0, h1, h2, h3⟩ := (combo_eq_zero_iff_raw hγγ hγξ hγN hξξ hξW hξN hγW hNN
      hWW hNW _ _ _ _).mp hcombo
    intro i; fin_cases i <;> assumption
  have htop : Submodule.span ℝ (Set.range basis) = ⊤ :=
    hlin.span_eq_top_of_card_eq_finrank (by simp)
  let w := v - (e42Inner v W₀ • γ₀ + e42Inner v N₀ • ξ₀ +
    e42Inner v ξ₀ • N₀ + e42Inner v γ₀ • W₀)
  have hw_pair : e42Inner w γ₀ = 0 ∧ e42Inner w ξ₀ = 0 ∧
      e42Inner w N₀ = 0 ∧ e42Inner w W₀ = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [w] <;>
      simp only [e42Inner_sub_left, e42Inner_add_left, e42Inner_smul_left,
        hγγ, hγξ, hγN, hγW, hξγ, hξξ, hξN, hξW, hNγ, hNξ, hNN, hNW, hWγ, hWξ, hWN, hWW] <;> ring
  refine sub_eq_zero.mp (eq_zero_of_forall_signedInner isCausalSignVec_e42Sign fun u ↦ ?_)
  have hu : u ∈ Submodule.span ℝ (Set.range basis) := by rw [htop]; trivial
  refine Submodule.span_induction ?_ (signedInner_zero_right e42Sign w) ?_ ?_ hu
  · rintro _ ⟨i, rfl⟩; change e42Inner w (basis i) = 0
    fin_cases i
    · exact hw_pair.1
    · exact hw_pair.2.1
    · exact hw_pair.2.2.1
    · exact hw_pair.2.2.2
  · intro x y _ _ hx hy; rw [signedInner_add_right, hx, hy, add_zero]
  · intro r x _ hx; rw [signedInner_smul_right, hx, mul_zero]

/-- Inner product of two linear combinations in the null Frenet frame. -/
theorem e42Inner_frameCombo (t a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    e42Inner (F.frameCombo t a₁ a₂ a₃ a₄) (F.frameCombo t b₁ b₂ b₃ b₄) =
      a₁ * b₄ + a₄ * b₁ + a₂ * b₃ + a₃ * b₂ := by
  simp only [frameCombo_def, e42Inner_add_left, e42Inner_add_right,
    e42Inner_smul_left, e42Inner_smul_right,
    F.inner_γγ t, F.inner_γξ t, F.inner_γN t, F.inner_γW t,
    F.inner_ξγ t, F.inner_ξξ t, F.inner_ξN t, F.inner_ξW t,
    F.inner_Nγ t, F.inner_Nξ t, F.inner_NN t, F.inner_NW t,
    F.inner_Wγ t, F.inner_Wξ t, F.inner_WN t, F.inner_WW t]
  ring

/-- Quadratic norm of a linear combination in the null Frenet frame: `2 * (a₁ * a₄ + a₂ * a₃)`. -/
theorem e42Inner_frameCombo_self (t a₁ a₂ a₃ a₄ : ℝ) :
    e42Inner (F.frameCombo t a₁ a₂ a₃ a₄) (F.frameCombo t a₁ a₂ a₃ a₄) =
      2 * (a₁ * a₄ + a₂ * a₃) := by
  rw [F.e42Inner_frameCombo]; ring

/-- Linear independence of the null Frenet frame `(γ t, ξ t, N t, W t)`. -/
theorem frameCombo_eq_zero_iff (t a₁ a₂ a₃ a₄ : ℝ) :
    F.frameCombo t a₁ a₂ a₃ a₄ = 0 ↔ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 := by
  rw [F.frameCombo_def]
  exact combo_eq_zero_iff_raw (F.inner_γγ t) (F.inner_γξ t) (F.inner_γN t) (F.inner_ξξ t)
    (F.inner_ξW t) (F.inner_ξN t) (F.inner_γW t) (F.inner_NN t) (F.inner_WW t)
    (F.inner_NW t) a₁ a₂ a₃ a₄

/-- Unique decomposition of any `v : Fin 4 → ℝ` in the null Frenet frame. -/
theorem eq_frameCombo_of_e42Inner (t : ℝ) (v : Fin 4 → ℝ) :
    v = F.frameCombo t (e42Inner v (F.W t)) (e42Inner v (F.N t))
      (e42Inner v (F.ξ t)) (e42Inner v (F.γ t)) := by
  rw [F.frameCombo_def]
  exact eq_combo_of_inner_raw (F.inner_γγ t) (F.inner_γξ t) (F.inner_γN t) (F.inner_ξξ t)
    (F.inner_ξW t) (F.inner_ξN t) (F.inner_γW t) (F.inner_NN t) (F.inner_WW t)
    (F.inner_NW t) v

/-- Derivative formula for a time-dependent linear combination in the null Frenet frame. -/
theorem deriv_frameCombo {a₁ a₂ a₃ a₄ : ℝ → ℝ} {t : ℝ}
    (ha₁ : DifferentiableAt ℝ a₁ t) (ha₂ : DifferentiableAt ℝ a₂ t)
    (ha₃ : DifferentiableAt ℝ a₃ t) (ha₄ : DifferentiableAt ℝ a₄ t) :
    deriv (fun s ↦ F.frameCombo s (a₁ s) (a₂ s) (a₃ s) (a₄ s)) t =
      F.frameCombo t
        (deriv a₁ t + a₂ t * F.κ₁ t + a₃ t * F.κ₂ t)
        (deriv a₂ t + a₁ t + a₂ t * F.h t - a₄ t * F.κ₂ t)
        (deriv a₃ t - a₃ t * F.h t - a₄ t * F.κ₁ t)
        (deriv a₄ t - a₃ t) := by
  have h1 := ha₁.hasDerivAt.fun_smul (F.diff_γ t).hasDerivAt
  have h2 := ha₂.hasDerivAt.fun_smul (F.diff_ξ t).hasDerivAt
  have h3 := ha₃.hasDerivAt.fun_smul (F.diff_N t).hasDerivAt
  have h4 := ha₄.hasDerivAt.fun_smul (F.diff_W t).hasDerivAt
  have hfun : (fun s ↦ F.frameCombo s (a₁ s) (a₂ s) (a₃ s) (a₄ s)) =
      fun s ↦ a₁ s • F.γ s + a₂ s • F.ξ s + a₃ s • F.N s + a₄ s • F.W s :=
    funext fun s ↦ F.frameCombo_def s (a₁ s) (a₂ s) (a₃ s) (a₄ s)
  rw [hfun, (((h1.fun_add h2).fun_add h3).fun_add h4).deriv,
    F.deriv_γ t, F.deriv_ξ t, F.deriv_N t, F.deriv_W t]
  ext i
  simp only [frameCombo_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Derivative formula for a rescaled linear combination `(r s)⁻¹ • F.frameCombo s ...`
with `r t ≠ 0`. -/
theorem deriv_normalized_frameCombo {r a₁ a₂ a₃ a₄ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hr0 : r t ≠ 0)
    (ha₁ : DifferentiableAt ℝ a₁ t) (ha₂ : DifferentiableAt ℝ a₂ t)
    (ha₃ : DifferentiableAt ℝ a₃ t) (ha₄ : DifferentiableAt ℝ a₄ t) :
    deriv (fun s ↦ (r s)⁻¹ • F.frameCombo s (a₁ s) (a₂ s) (a₃ s) (a₄ s)) t =
      (r t)⁻¹ • F.frameCombo t
        (deriv a₁ t + a₂ t * F.κ₁ t + a₃ t * F.κ₂ t - deriv r t / r t * a₁ t)
        (deriv a₂ t + a₁ t + a₂ t * F.h t - a₄ t * F.κ₂ t - deriv r t / r t * a₂ t)
        (deriv a₃ t - a₃ t * F.h t - a₄ t * F.κ₁ t - deriv r t / r t * a₃ t)
        (deriv a₄ t - a₃ t - deriv r t / r t * a₄ t) := by
  let V : ℝ → Fin 4 → ℝ := fun s ↦ F.frameCombo s (a₁ s) (a₂ s) (a₃ s) (a₄ s)
  have hV : DifferentiableAt ℝ V t := by
    have hfun : V = fun s ↦ a₁ s • F.γ s + a₂ s • F.ξ s + a₃ s • F.N s + a₄ s • F.W s :=
      funext fun s ↦ F.frameCombo_def s (a₁ s) (a₂ s) (a₃ s) (a₄ s)
    rw [hfun]
    exact (((ha₁.smul (F.diff_γ t)).add (ha₂.smul (F.diff_ξ t))).add
      (ha₃.smul (F.diff_N t))).add (ha₄.smul (F.diff_W t))
  have hhd := (hr.hasDerivAt.fun_inv hr0).fun_smul hV.hasDerivAt
  change deriv (fun s ↦ (r s)⁻¹ • V s) t = _
  rw [hhd.deriv, show deriv V t =
    deriv (fun s ↦ F.frameCombo s (a₁ s) (a₂ s) (a₃ s) (a₄ s)) t from rfl,
    F.deriv_frameCombo ha₁ ha₂ ha₃ ha₄]
  ext i
  simp only [V, frameCombo_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hr0]; ring

private lemma e42Inner_deriv_right_eq_neg {u v : ℝ → Fin 4 → ℝ} {c : ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (huv : ∀ t, e42Inner (u t) (v t) = c) (t : ℝ) :
    e42Inner (deriv v t) (u t) = -e42Inner (deriv u t) (v t) := by
  have hd := congr_arg (fun f ↦ deriv f t) (funext huv : (fun s ↦ e42Inner (u s) (v s)) = _)
  rw [deriv_e42Inner (hu t) (hv t), deriv_const] at hd
  rw [e42Inner_comm]
  linarith

private lemma e42Inner_deriv_self_eq_zero {u : ℝ → Fin 4 → ℝ} {c : ℝ}
    (hu : Differentiable ℝ u) (huu : ∀ t, e42Inner (u t) (u t) = c) (t : ℝ) :
    e42Inner (deriv u t) (u t) = 0 := by
  have h := e42Inner_deriv_right_eq_neg hu hu huu t
  linarith

/-- Construct a `LightlikeConeNullFrenetFrame` from four differentiable vector fields
satisfying the ten null/duality inner-product relations and `deriv γ = ξ`. -/
def ofInnerProducts (γ ξ N W : ℝ → Fin 4 → ℝ)
    (hdiff_γ : Differentiable ℝ γ) (hdiff_ξ : Differentiable ℝ ξ)
    (hdiff_N : Differentiable ℝ N) (hdiff_W : Differentiable ℝ W)
    (hγγ : ∀ t, e42Inner (γ t) (γ t) = 0) (hγξ : ∀ t, e42Inner (γ t) (ξ t) = 0)
    (hγN : ∀ t, e42Inner (γ t) (N t) = 0) (hξξ : ∀ t, e42Inner (ξ t) (ξ t) = 0)
    (hξW : ∀ t, e42Inner (ξ t) (W t) = 0) (hξN : ∀ t, e42Inner (ξ t) (N t) = 1)
    (hγW : ∀ t, e42Inner (γ t) (W t) = 1) (hNN : ∀ t, e42Inner (N t) (N t) = 0)
    (hWW : ∀ t, e42Inner (W t) (W t) = 0) (hNW : ∀ t, e42Inner (N t) (W t) = 0)
    (hderiv_γ : ∀ t, deriv γ t = ξ t) : LightlikeConeNullFrenetFrame where
  γ := γ; ξ := ξ; N := N; W := W
  h t := e42Inner (deriv ξ t) (N t); κ₁ t := e42Inner (deriv ξ t) (W t)
  κ₂ t := e42Inner (deriv N t) (W t)
  diff_γ := hdiff_γ; diff_ξ := hdiff_ξ; diff_N := hdiff_N; diff_W := hdiff_W
  inner_γγ := hγγ; inner_γξ := hγξ; inner_γN := hγN; inner_ξξ := hξξ
  inner_ξW := hξW; inner_ξN := hξN; inner_γW := hγW; inner_NN := hNN
  inner_WW := hWW; inner_NW := hNW; deriv_γ := hderiv_γ
  deriv_ξ t := by
    have h1 := e42Inner_deriv_self_eq_zero hdiff_ξ hξξ t
    have h2 := e42Inner_deriv_right_eq_neg hdiff_γ hdiff_ξ hγξ t
    rw [hderiv_γ t, hξξ t, neg_zero] at h2
    conv_lhs => rw [eq_combo_of_inner_raw (hγγ t) (hγξ t) (hγN t) (hξξ t) (hξW t) (hξN t)
      (hγW t) (hNN t) (hWW t) (hNW t) (deriv ξ t), h1, h2]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  deriv_N t := by
    have h1 := e42Inner_deriv_self_eq_zero hdiff_N hNN t
    have h2 := e42Inner_deriv_right_eq_neg hdiff_ξ hdiff_N hξN t
    have h3 := e42Inner_deriv_right_eq_neg hdiff_γ hdiff_N hγN t
    rw [hderiv_γ t, hξN t] at h3
    conv_lhs => rw [eq_combo_of_inner_raw (hγγ t) (hγξ t) (hγN t) (hξξ t) (hξW t) (hξN t)
      (hγW t) (hNN t) (hWW t) (hNW t) (deriv N t), h1, h2, h3]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  deriv_W t := by
    have h1 := e42Inner_deriv_self_eq_zero hdiff_W hWW t
    have h2 := e42Inner_deriv_right_eq_neg hdiff_N hdiff_W hNW t
    have h3 := e42Inner_deriv_right_eq_neg hdiff_ξ hdiff_W hξW t
    have h4 := e42Inner_deriv_right_eq_neg hdiff_γ hdiff_W hγW t
    rw [hderiv_γ t, hξW t, neg_zero] at h4
    conv_lhs => rw [eq_combo_of_inner_raw (hγγ t) (hγξ t) (hγN t) (hξξ t) (hξW t) (hξN t)
      (hγW t) (hNN t) (hWW t) (hNW t) (deriv W t), h1, h2, h3, h4]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Base curve projection of `ofInnerProducts`. -/
@[simp] theorem ofInnerProducts_γ (γ ξ N W : ℝ → Fin 4 → ℝ)
    (dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ) :
    (ofInnerProducts γ ξ N W dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ).γ =
      γ := by rfl

/-- Tangent curve projection of `ofInnerProducts`. -/
@[simp] theorem ofInnerProducts_ξ (γ ξ N W : ℝ → Fin 4 → ℝ)
    (dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ) :
    (ofInnerProducts γ ξ N W dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ).ξ =
      ξ := by rfl

/-- Normal field `N` projection of `ofInnerProducts`. -/
@[simp] theorem ofInnerProducts_N (γ ξ N W : ℝ → Fin 4 → ℝ)
    (dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ) :
    (ofInnerProducts γ ξ N W dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ).N =
      N := by rfl

/-- Transversal field `W` projection of `ofInnerProducts`. -/
@[simp] theorem ofInnerProducts_W (γ ξ N W : ℝ → Fin 4 → ℝ)
    (dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ) :
    (ofInnerProducts γ ξ N W dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ).W =
      W := by rfl

/-- Curvature `h` projection of `ofInnerProducts`. -/
@[simp] theorem ofInnerProducts_h (γ ξ N W : ℝ → Fin 4 → ℝ)
    (dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ) (t : ℝ) :
    (ofInnerProducts γ ξ N W dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ).h t =
      e42Inner (deriv ξ t) (N t) := by rfl

/-- Curvature `κ₁` projection of `ofInnerProducts`. -/
@[simp] theorem ofInnerProducts_kappa1 (γ ξ N W : ℝ → Fin 4 → ℝ)
    (dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ) (t : ℝ) :
    (ofInnerProducts γ ξ N W dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ).κ₁ t =
      e42Inner (deriv ξ t) (W t) := by rfl

/-- Curvature `κ₂` projection of `ofInnerProducts`. -/
@[simp] theorem ofInnerProducts_kappa2 (γ ξ N W : ℝ → Fin 4 → ℝ)
    (dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ) (t : ℝ) :
    (ofInnerProducts γ ξ N W dγ dξ dN dW cγγ cγξ cγN cξξ cξW cξN cγW cNN cWW cNW dγξ).κ₂ t =
      e42Inner (deriv N t) (W t) := by rfl

end LightlikeConeNullFrenetFrame

end NullFrenetFrame

section OrthoNullAndConeCurves

/-- First orthogonal null-preserving linear operator `![v 1, -v 0, v 3, -v 2]` on `E_2^4`. -/
def orthoNull13 (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![v 1, -v 0, v 3, -v 2]

/-- Definitional unfolding of `PseudoEuclidean.orthoNull13`. -/
theorem orthoNull13_def (v : Fin 4 → ℝ) : orthoNull13 v = ![v 1, -v 0, v 3, -v 2] := by rfl

/-- Coordinate `0` of `PseudoEuclidean.orthoNull13`. -/
@[simp] theorem orthoNull13_zero (v : Fin 4 → ℝ) : orthoNull13 v 0 = v 1 := by rfl

/-- Coordinate `1` of `PseudoEuclidean.orthoNull13`. -/
@[simp] theorem orthoNull13_one (v : Fin 4 → ℝ) : orthoNull13 v 1 = -v 0 := by rfl

/-- Coordinate `2` of `PseudoEuclidean.orthoNull13`. -/
@[simp] theorem orthoNull13_two (v : Fin 4 → ℝ) : orthoNull13 v 2 = v 3 := by rfl

/-- Coordinate `3` of `PseudoEuclidean.orthoNull13`. -/
@[simp] theorem orthoNull13_three (v : Fin 4 → ℝ) : orthoNull13 v 3 = -v 2 := by rfl

/-- Second orthogonal null-preserving linear operator `![v 1, -v 0, -v 3, v 2]` on `E_2^4`. -/
def orthoNull14 (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![v 1, -v 0, -v 3, v 2]

/-- Definitional unfolding of `PseudoEuclidean.orthoNull14`. -/
theorem orthoNull14_def (v : Fin 4 → ℝ) : orthoNull14 v = ![v 1, -v 0, -v 3, v 2] := by rfl

/-- Coordinate `0` of `PseudoEuclidean.orthoNull14`. -/
@[simp] theorem orthoNull14_zero (v : Fin 4 → ℝ) : orthoNull14 v 0 = v 1 := by rfl

/-- Coordinate `1` of `PseudoEuclidean.orthoNull14`. -/
@[simp] theorem orthoNull14_one (v : Fin 4 → ℝ) : orthoNull14 v 1 = -v 0 := by rfl

/-- Coordinate `2` of `PseudoEuclidean.orthoNull14`. -/
@[simp] theorem orthoNull14_two (v : Fin 4 → ℝ) : orthoNull14 v 2 = -v 3 := by rfl

/-- Coordinate `3` of `PseudoEuclidean.orthoNull14`. -/
@[simp] theorem orthoNull14_three (v : Fin 4 → ℝ) : orthoNull14 v 3 = v 2 := by rfl

/-- Orthogonality `⟨orthoNull13 v, v⟩ = 0`. -/
theorem e42Inner_orthoNull13_self (v : Fin 4 → ℝ) : e42Inner (orthoNull13 v) v = 0 := by
  simp only [e42Inner_apply, orthoNull13_zero, orthoNull13_one, orthoNull13_two,
    orthoNull13_three]; ring

/-- Orthogonality `⟨orthoNull14 v, v⟩ = 0`. -/
theorem e42Inner_orthoNull14_self (v : Fin 4 → ℝ) : e42Inner (orthoNull14 v) v = 0 := by
  simp only [e42Inner_apply, orthoNull14_zero, orthoNull14_one, orthoNull14_two,
    orthoNull14_three]; ring

/-- Orthogonality `⟨v, orthoNull13 v⟩ = 0`. -/
theorem e42Inner_self_orthoNull13 (v : Fin 4 → ℝ) : e42Inner v (orthoNull13 v) = 0 := by
  rw [e42Inner_comm]; exact e42Inner_orthoNull13_self v

/-- Orthogonality `⟨v, orthoNull14 v⟩ = 0`. -/
theorem e42Inner_self_orthoNull14 (v : Fin 4 → ℝ) : e42Inner v (orthoNull14 v) = 0 := by
  rw [e42Inner_comm]; exact e42Inner_orthoNull14_self v

/-- Isometry `⟨orthoNull13 u, orthoNull13 v⟩ = ⟨u, v⟩`. -/
theorem e42Inner_orthoNull13 (u v : Fin 4 → ℝ) :
    e42Inner (orthoNull13 u) (orthoNull13 v) = e42Inner u v := by
  simp only [e42Inner_apply, orthoNull13_zero, orthoNull13_one, orthoNull13_two,
    orthoNull13_three]; ring

/-- Isometry `⟨orthoNull14 u, orthoNull14 v⟩ = ⟨u, v⟩`. -/
theorem e42Inner_orthoNull14 (u v : Fin 4 → ℝ) :
    e42Inner (orthoNull14 u) (orthoNull14 v) = e42Inner u v := by
  simp only [e42Inner_apply, orthoNull14_zero, orthoNull14_one, orthoNull14_two,
    orthoNull14_three]; ring

/-- Preservation of nullity under `PseudoEuclidean.orthoNull13`. -/
theorem isNullVec_orthoNull13 (v : Fin 4 → ℝ) :
    TauCeti.Manifold.IsNullVec e42Bilin (orthoNull13 v) ↔
      TauCeti.Manifold.IsNullVec e42Bilin v := by
  simp only [TauCeti.Manifold.isNullVec_iff, e42Bilin_eq_e42Inner, e42Inner_orthoNull13]

/-- Preservation of nullity under `PseudoEuclidean.orthoNull14`. -/
theorem isNullVec_orthoNull14 (v : Fin 4 → ℝ) :
    TauCeti.Manifold.IsNullVec e42Bilin (orthoNull14 v) ↔
      TauCeti.Manifold.IsNullVec e42Bilin v := by
  simp only [TauCeti.Manifold.isNullVec_iff, e42Bilin_eq_e42Inner, e42Inner_orthoNull14]

/-- Skew-symmetry `⟨orthoNull13 u, v⟩ = -⟨u, orthoNull13 v⟩`. -/
theorem e42Inner_orthoNull13_skew (u v : Fin 4 → ℝ) :
    e42Inner (orthoNull13 u) v = -e42Inner u (orthoNull13 v) := by
  simp only [e42Inner_apply, orthoNull13_zero, orthoNull13_one, orthoNull13_two,
    orthoNull13_three]; ring

/-- Skew-symmetry `⟨orthoNull14 u, v⟩ = -⟨u, orthoNull14 v⟩`. -/
theorem e42Inner_orthoNull14_skew (u v : Fin 4 → ℝ) :
    e42Inner (orthoNull14 u) v = -e42Inner u (orthoNull14 v) := by
  simp only [e42Inner_apply, orthoNull14_zero, orthoNull14_one, orthoNull14_two,
    orthoNull14_three]; ring

private lemma hasDerivAt_orthoNull13 {v : ℝ → Fin 4 → ℝ} {v' : Fin 4 → ℝ} {t : ℝ}
    (hv : HasDerivAt v v' t) : HasDerivAt (fun s ↦ orthoNull13 (v s)) (orthoNull13 v') t := by
  refine hasDerivAt_fin4 fun i ↦ ?_; fin_cases i
  · exact hasDerivAt_coord hv 1
  · exact (hasDerivAt_coord hv 0).fun_neg
  · exact hasDerivAt_coord hv 3
  · exact (hasDerivAt_coord hv 2).fun_neg

private lemma hasDerivAt_orthoNull14 {v : ℝ → Fin 4 → ℝ} {v' : Fin 4 → ℝ} {t : ℝ}
    (hv : HasDerivAt v v' t) : HasDerivAt (fun s ↦ orthoNull14 (v s)) (orthoNull14 v') t := by
  refine hasDerivAt_fin4 fun i ↦ ?_; fin_cases i
  · exact hasDerivAt_coord hv 1
  · exact (hasDerivAt_coord hv 0).fun_neg
  · exact (hasDerivAt_coord hv 3).fun_neg
  · exact hasDerivAt_coord hv 2

/-- Commutation of `deriv` with `PseudoEuclidean.orthoNull13`. -/
theorem deriv_orthoNull13 {v : ℝ → Fin 4 → ℝ} {t : ℝ} (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ orthoNull13 (v s)) t = orthoNull13 (deriv v t) :=
  (hasDerivAt_orthoNull13 hv.hasDerivAt).deriv

/-- Commutation of `deriv` with `PseudoEuclidean.orthoNull14`. -/
theorem deriv_orthoNull14 {v : ℝ → Fin 4 → ℝ} {t : ℝ} (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ orthoNull14 (v s)) t = orthoNull14 (deriv v t) :=
  (hasDerivAt_orthoNull14 hv.hasDerivAt).deriv

/-- Coordinate parametrization of curves on the lightlike cone `Q_2^3 ⊂ E_2^4`. -/
def coneCurveParam (f g m : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ![f t + m t * g t, g t - m t * f t, f t - m t * g t, g t + m t * f t]

/-- Definitional unfolding of `PseudoEuclidean.coneCurveParam`. -/
theorem coneCurveParam_def (f g m : ℝ → ℝ) (t : ℝ) :
    coneCurveParam f g m t =
      ![f t + m t * g t, g t - m t * f t, f t - m t * g t, g t + m t * f t] := by rfl

/-- Coordinate `0` of `PseudoEuclidean.coneCurveParam`. -/
@[simp] theorem coneCurveParam_zero (f g m : ℝ → ℝ) (t : ℝ) :
    coneCurveParam f g m t 0 = f t + m t * g t := by rfl

/-- Coordinate `1` of `PseudoEuclidean.coneCurveParam`. -/
@[simp] theorem coneCurveParam_one (f g m : ℝ → ℝ) (t : ℝ) :
    coneCurveParam f g m t 1 = g t - m t * f t := by rfl

/-- Coordinate `2` of `PseudoEuclidean.coneCurveParam`. -/
@[simp] theorem coneCurveParam_two (f g m : ℝ → ℝ) (t : ℝ) :
    coneCurveParam f g m t 2 = f t - m t * g t := by rfl

/-- Coordinate `3` of `PseudoEuclidean.coneCurveParam`. -/
@[simp] theorem coneCurveParam_three (f g m : ℝ → ℝ) (t : ℝ) :
    coneCurveParam f g m t 3 = g t + m t * f t := by rfl

/-- Every point `coneCurveParam f g m t` lies on the lightlike cone `Q_2^3`. -/
theorem isNullVec_coneCurveParam (f g m : ℝ → ℝ) (t : ℝ) :
    TauCeti.Manifold.IsNullVec e42Bilin (coneCurveParam f g m t) := by
  rw [TauCeti.Manifold.isNullVec_iff, e42Bilin_apply]
  simp only [coneCurveParam_zero, coneCurveParam_one, coneCurveParam_two, coneCurveParam_three]
  ring

/-- Local coordinate representation of any null curve `γ` on `Q_2^3` away from the locus
`γ 0 + γ 2 = 0 ∧ γ 1 + γ 3 = 0`. -/
theorem eq_coneCurveParam_of_isNullVec {γ : ℝ → Fin 4 → ℝ}
    (hnull : ∀ t, TauCeti.Manifold.IsNullVec e42Bilin (γ t))
    (hne : ∀ t, γ t 0 + γ t 2 ≠ 0 ∨ γ t 1 + γ t 3 ≠ 0) :
    ∃ f g m : ℝ → ℝ, ∀ t, γ t = coneCurveParam f g m t := by
  refine ⟨fun t ↦ (γ t 0 + γ t 2) / 2, fun t ↦ (γ t 1 + γ t 3) / 2,
    fun t ↦ ((γ t 0 - γ t 2) * (γ t 1 + γ t 3) + (γ t 3 - γ t 1) * (γ t 0 + γ t 2)) /
      ((γ t 0 + γ t 2) ^ 2 + (γ t 1 + γ t 3) ^ 2), fun t ↦ ?_⟩
  have hq : γ t 0 * γ t 0 + γ t 1 * γ t 1 - γ t 2 * γ t 2 - γ t 3 * γ t 3 = 0 := by
    simpa [TauCeti.Manifold.isNullVec_iff] using hnull t
  have hden : (γ t 0 + γ t 2) ^ 2 + (γ t 1 + γ t 3) ^ 2 ≠ 0 := by
    rcases hne t with h02 | h13
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h02) (sq_nonneg _))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h13))
  ext i; fin_cases i
  · change γ t 0 = (γ t 0 + γ t 2) / 2 + _ * ((γ t 1 + γ t 3) / 2)
    field_simp [hden]; linear_combination (γ t 0 + γ t 2) * hq
  · change γ t 1 = (γ t 1 + γ t 3) / 2 - _ * ((γ t 0 + γ t 2) / 2)
    field_simp [hden]; linear_combination (γ t 1 + γ t 3) * hq
  · change γ t 2 = (γ t 0 + γ t 2) / 2 - _ * ((γ t 1 + γ t 3) / 2)
    field_simp [hden]; linear_combination -(γ t 0 + γ t 2) * hq
  · change γ t 3 = (γ t 1 + γ t 3) / 2 + _ * ((γ t 0 + γ t 2) / 2)
    field_simp [hden]; linear_combination -(γ t 1 + γ t 3) * hq

private lemma differentiableAt_coneCurveParam {f g m : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (hm : DifferentiableAt ℝ m t) :
    DifferentiableAt ℝ (coneCurveParam f g m) t := by
  refine differentiableAt_pi.mpr fun i ↦ ?_; fin_cases i
  · exact hf.add (hm.mul hg)
  · exact hg.sub (hm.mul hf)
  · exact hf.sub (hm.mul hg)
  · exact hg.add (hm.mul hf)

/-- Velocity formula for `PseudoEuclidean.coneCurveParam`. -/
theorem deriv_coneCurveParam {f g m : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (hm : DifferentiableAt ℝ m t) :
    deriv (coneCurveParam f g m) t =
      ![deriv f t + deriv m t * g t + m t * deriv g t,
        deriv g t - deriv m t * f t - m t * deriv f t,
        deriv f t - deriv m t * g t - m t * deriv g t,
        deriv g t + deriv m t * f t + m t * deriv f t] := by
  refine (hasDerivAt_fin4 fun i ↦ ?_).deriv; fin_cases i
  · simpa [add_assoc] using hf.hasDerivAt.fun_add (hm.hasDerivAt.fun_mul hg.hasDerivAt)
  · simpa [sub_sub] using hg.hasDerivAt.fun_sub (hm.hasDerivAt.fun_mul hf.hasDerivAt)
  · simpa [sub_sub] using hf.hasDerivAt.fun_sub (hm.hasDerivAt.fun_mul hg.hasDerivAt)
  · simpa [add_assoc] using hg.hasDerivAt.fun_add (hm.hasDerivAt.fun_mul hf.hasDerivAt)

/-- Squared speed `⟨γ'(t), γ'(t)⟩` of `coneCurveParam f g m`. -/
theorem e42Inner_deriv_coneCurveParam {f g m : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (hm : DifferentiableAt ℝ m t) :
    e42Inner (deriv (coneCurveParam f g m) t) (deriv (coneCurveParam f g m) t) =
      -4 * deriv m t * (f t * deriv g t - deriv f t * g t) := by
  rw [deriv_coneCurveParam hf hg hm, e42Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

/-- A regular coordinate curve on `Q_2^3` with null velocity has `deriv m t = 0`. -/
theorem deriv_m_eq_zero_of_null_velocity {f g m : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (hm : DifferentiableAt ℝ m t)
    (hnull : TauCeti.Manifold.IsNullVec e42Bilin (deriv (coneCurveParam f g m) t))
    (hreg : f t * deriv g t - deriv f t * g t ≠ 0) :
    deriv m t = 0 := by
  rw [TauCeti.Manifold.isNullVec_iff, e42Bilin_eq_e42Inner,
    e42Inner_deriv_coneCurveParam hf hg hm] at hnull
  rcases mul_eq_zero.mp hnull with h4m | h0
  · exact (mul_eq_zero.mp h4m).resolve_left (by norm_num)
  · exact absurd h0 hreg

/-- Constant-slope coordinate curve on the lightlike cone `Q_2^3`. -/
def coneCurveConstM (f g : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ := coneCurveParam f g (fun _ ↦ m) t

/-- Definitional unfolding of `PseudoEuclidean.coneCurveConstM`. -/
@[simp] theorem coneCurveConstM_def (f g : ℝ → ℝ) (m t : ℝ) :
    coneCurveConstM f g m t = coneCurveParam f g (fun _ ↦ m) t := by rfl

/-- Action of `orthoNull13` on `coneCurveConstM`. -/
theorem orthoNull13_coneCurveConstM (f g : ℝ → ℝ) (m t : ℝ) :
    orthoNull13 (coneCurveConstM f g m t) = coneCurveConstM g (-f) m t := by
  ext i; fin_cases i <;> simp <;> ring

/-- Action of `orthoNull14` on `coneCurveConstM`. -/
theorem orthoNull14_coneCurveConstM (f g : ℝ → ℝ) (m t : ℝ) :
    orthoNull14 (coneCurveConstM f g m t) =
      ![g t - m * f t, -f t - m * g t, -g t - m * f t, f t - m * g t] := by
  ext i; fin_cases i <;> simp <;> ring

/-- Derivative of `coneCurveConstM f g m`. -/
theorem deriv_coneCurveConstM {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (coneCurveConstM f g m) t = coneCurveConstM (deriv f) (deriv g) m t := by
  change deriv (coneCurveParam f g (fun _ ↦ m)) t = _
  rw [deriv_coneCurveParam hf hg (differentiableAt_const m)]
  ext i; fin_cases i <;> simp

/-- Orthogonality `⟨γ(t), γ'(t)⟩ = 0` along `coneCurveConstM f g m`. -/
theorem e42Inner_coneCurveConstM_deriv {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    e42Inner (coneCurveConstM f g m t) (deriv (coneCurveConstM f g m) t) = 0 := by
  rw [deriv_coneCurveConstM m hf hg, e42Inner_apply]
  simp only [coneCurveConstM_def, coneCurveParam_zero, coneCurveParam_one,
    coneCurveParam_two, coneCurveParam_three]
  ring

/-- Nullity `⟨γ'(t), γ'(t)⟩ = 0` of the velocity of `coneCurveConstM f g m`. -/
theorem e42Inner_deriv_coneCurveConstM_self {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    e42Inner (deriv (coneCurveConstM f g m) t) (deriv (coneCurveConstM f g m) t) = 0 := by
  change e42Inner (deriv (coneCurveParam f g (fun _ ↦ m)) t)
    (deriv (coneCurveParam f g (fun _ ↦ m)) t) = 0
  rw [e42Inner_deriv_coneCurveParam hf hg (differentiableAt_const m), deriv_const', mul_zero,
    zero_mul]

/-- Inner product `⟨orthoNull14 (γ t), γ'(t)⟩` along `coneCurveConstM f g m`. -/
theorem e42Inner_orthoNull14_deriv_coneCurveConstM {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    e42Inner (orthoNull14 (coneCurveConstM f g m t)) (deriv (coneCurveConstM f g m) t) =
      -2 * (1 + m ^ 2) * (f t * deriv g t - deriv f t * g t) := by
  rw [deriv_coneCurveConstM m hf hg, e42Inner_apply]
  simp only [orthoNull14_zero, orthoNull14_one, orthoNull14_two, orthoNull14_three,
    coneCurveConstM_def, coneCurveParam_zero, coneCurveParam_one, coneCurveParam_two,
    coneCurveParam_three]
  ring

/-- Normalized transversal null vector field `N` along `coneCurveConstM f g m`. -/
def transversalNOfParam (f g : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  (e42Inner (orthoNull14 (coneCurveConstM f g m t)) (deriv (coneCurveConstM f g m) t))⁻¹ •
    orthoNull14 (coneCurveConstM f g m t)

/-- Definitional unfolding of `PseudoEuclidean.transversalNOfParam`. -/
theorem transversalNOfParam_def (f g : ℝ → ℝ) (m t : ℝ) :
    transversalNOfParam f g m t =
      (e42Inner (orthoNull14 (coneCurveConstM f g m t)) (deriv (coneCurveConstM f g m) t))⁻¹ •
        orthoNull14 (coneCurveConstM f g m t) := by rfl

/-- Normalized transversal null vector field `W` dual to `coneCurveConstM f g m`. -/
def transversalWOfParam (f g : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  -(e42Inner (orthoNull14 (coneCurveConstM f g m t)) (deriv (coneCurveConstM f g m) t))⁻¹ •
    deriv (fun s ↦ orthoNull14 (coneCurveConstM f g m s)) t

/-- Definitional unfolding of `PseudoEuclidean.transversalWOfParam`. -/
theorem transversalWOfParam_def (f g : ℝ → ℝ) (m t : ℝ) :
    transversalWOfParam f g m t =
      -(e42Inner (orthoNull14 (coneCurveConstM f g m t)) (deriv (coneCurveConstM f g m) t))⁻¹ •
        deriv (fun s ↦ orthoNull14 (coneCurveConstM f g m s)) t := by rfl

/-- Nullity of `PseudoEuclidean.transversalNOfParam`. -/
theorem isNullVec_transversalNOfParam (f g : ℝ → ℝ) (m t : ℝ) :
    TauCeti.Manifold.IsNullVec e42Bilin (transversalNOfParam f g m t) := by
  have hnull : e42Inner (coneCurveConstM f g m t) (coneCurveConstM f g m t) = 0 := by
    simpa [TauCeti.Manifold.isNullVec_iff, e42Bilin_eq_e42Inner] using
      isNullVec_coneCurveParam f g (fun _ ↦ m) t
  rw [TauCeti.Manifold.isNullVec_iff, e42Bilin_eq_e42Inner, transversalNOfParam_def,
    e42Inner_smul_left, e42Inner_smul_right, e42Inner_orthoNull14, hnull, mul_zero, mul_zero]

private lemma differentiableAt_coneCurveConstM {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    DifferentiableAt ℝ (coneCurveConstM f g m) t :=
  differentiableAt_coneCurveParam hf hg (differentiableAt_const m)

private lemma e42Inner_orthoNull14_deriv_coneCurveConstM_ne_zero {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hreg : f t * deriv g t - deriv f t * g t ≠ 0) :
    e42Inner (orthoNull14 (coneCurveConstM f g m t)) (deriv (coneCurveConstM f g m) t) ≠ 0 := by
  rw [e42Inner_orthoNull14_deriv_coneCurveConstM m hf hg]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) hreg

/-- Nullity of `PseudoEuclidean.transversalWOfParam`. -/
theorem isNullVec_transversalWOfParam {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    TauCeti.Manifold.IsNullVec e42Bilin (transversalWOfParam f g m t) := by
  rw [TauCeti.Manifold.isNullVec_iff, e42Bilin_eq_e42Inner, transversalWOfParam_def,
    deriv_orthoNull14 (differentiableAt_coneCurveConstM m hf hg), e42Inner_smul_left,
    e42Inner_smul_right, e42Inner_orthoNull14, e42Inner_deriv_coneCurveConstM_self m hf hg,
    mul_zero, mul_zero]

/-- Orthogonality `⟨γ(t), N(t)⟩ = 0` for `transversalNOfParam`. -/
theorem e42Inner_self_transversalNOfParam (f g : ℝ → ℝ) (m t : ℝ) :
    e42Inner (coneCurveConstM f g m t) (transversalNOfParam f g m t) = 0 := by
  rw [transversalNOfParam_def, e42Inner_smul_right, e42Inner_self_orthoNull14, mul_zero]

/-- Duality normalization `⟨γ'(t), N(t)⟩ = 1` for `transversalNOfParam`. -/
theorem e42Inner_deriv_transversalNOfParam {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hreg : f t * deriv g t - deriv f t * g t ≠ 0) :
    e42Inner (deriv (coneCurveConstM f g m) t) (transversalNOfParam f g m t) = 1 := by
  rw [transversalNOfParam_def, e42Inner_smul_right, e42Inner_comm (deriv (coneCurveConstM f g m) t)]
  exact inv_mul_cancel₀ (e42Inner_orthoNull14_deriv_coneCurveConstM_ne_zero m hf hg hreg)

/-- Duality normalization `⟨γ(t), W(t)⟩ = 1` for `transversalWOfParam`. -/
theorem e42Inner_self_transversalWOfParam {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hreg : f t * deriv g t - deriv f t * g t ≠ 0) :
    e42Inner (coneCurveConstM f g m t) (transversalWOfParam f g m t) = 1 := by
  have hc := e42Inner_orthoNull14_deriv_coneCurveConstM_ne_zero m hf hg hreg
  have hnum : e42Inner (coneCurveConstM f g m t) (orthoNull14 (deriv (coneCurveConstM f g m) t)) =
      -e42Inner (orthoNull14 (coneCurveConstM f g m t)) (deriv (coneCurveConstM f g m) t) := by
    rw [e42Inner_comm, e42Inner_orthoNull14_skew, e42Inner_comm]
  rw [transversalWOfParam_def, e42Inner_smul_right,
    deriv_orthoNull14 (differentiableAt_coneCurveConstM m hf hg), hnum]
  field_simp [hc]

/-- Orthogonality `⟨γ'(t), W(t)⟩ = 0` for `transversalWOfParam`. -/
theorem e42Inner_deriv_transversalWOfParam {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    e42Inner (deriv (coneCurveConstM f g m) t) (transversalWOfParam f g m t) = 0 := by
  rw [transversalWOfParam_def, e42Inner_smul_right,
    deriv_orthoNull14 (differentiableAt_coneCurveConstM m hf hg), e42Inner_self_orthoNull14,
    mul_zero]

/-- Orthogonality `⟨N(t), W(t)⟩ = 0` between `transversalNOfParam` and `transversalWOfParam`. -/
theorem e42Inner_transversalNWOfParam {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    e42Inner (transversalNOfParam f g m t) (transversalWOfParam f g m t) = 0 := by
  rw [transversalNOfParam_def, transversalWOfParam_def, e42Inner_smul_left, e42Inner_smul_right,
    deriv_orthoNull14 (differentiableAt_coneCurveConstM m hf hg), e42Inner_orthoNull14,
    e42Inner_coneCurveConstM_deriv m hf hg, mul_zero, mul_zero]

end OrthoNullAndConeCurves

section WittBasisAndWitnesses

/-- First null Witt basis vector `![1 / 2, 0, 1 / 2, 0]` in `E_2^4`. -/
def wittBasisE1 : Fin 4 → ℝ := ![1 / 2, 0, 1 / 2, 0]

/-- Definitional unfolding of `PseudoEuclidean.wittBasisE1`. -/
theorem wittBasisE1_def : wittBasisE1 = ![1 / 2, 0, 1 / 2, 0] := by rfl

/-- Second null Witt basis vector `![1, 0, -1, 0]` in `E_2^4` dual to `wittBasisE1`. -/
def wittBasisE2 : Fin 4 → ℝ := ![1, 0, -1, 0]

/-- Definitional unfolding of `PseudoEuclidean.wittBasisE2`. -/
theorem wittBasisE2_def : wittBasisE2 = ![1, 0, -1, 0] := by rfl

/-- Unit spacelike Witt basis vector `![0, 1, 0, 0]` in `E_2^4`. -/
def wittBasisE3 : Fin 4 → ℝ := ![0, 1, 0, 0]

/-- Definitional unfolding of `PseudoEuclidean.wittBasisE3`. -/
theorem wittBasisE3_def : wittBasisE3 = ![0, 1, 0, 0] := by rfl

/-- Unit timelike Witt basis vector `![0, 0, 0, 1]` in `E_2^4`. -/
def wittBasisE4 : Fin 4 → ℝ := ![0, 0, 0, 1]

/-- Definitional unfolding of `PseudoEuclidean.wittBasisE4`. -/
theorem wittBasisE4_def : wittBasisE4 = ![0, 0, 0, 1] := by rfl

/-- Coordinate expansion `a • E₁ + b • E₂ + c • E₃ + d • E₄` in the Witt basis of `E_2^4`. -/
def wittVec (a b c d : ℝ) : Fin 4 → ℝ :=
  a • wittBasisE1 + b • wittBasisE2 + c • wittBasisE3 + d • wittBasisE4

/-- Definitional unfolding of `PseudoEuclidean.wittVec`. -/
theorem wittVec_def (a b c d : ℝ) :
    wittVec a b c d =
      a • wittBasisE1 + b • wittBasisE2 + c • wittBasisE3 + d • wittBasisE4 := by rfl

/-- Coordinate evaluation of `PseudoEuclidean.wittVec`. -/
@[simp] theorem wittVec_apply (a b c d : ℝ) (i : Fin 4) :
    wittVec a b c d i = ![a / 2 + b, c, a / 2 - b, d] i := by
  fin_cases i <;> simp [wittVec_def, wittBasisE1_def, wittBasisE2_def, wittBasisE3_def,
    wittBasisE4_def] <;> ring

/-- Neutral inner product formula in Witt basis coordinates. -/
theorem e42Inner_wittVec (a b c d a' b' c' d' : ℝ) :
    e42Inner (wittVec a b c d) (wittVec a' b' c' d') = a * b' + b * a' + c * c' - d * d' := by
  rw [e42Inner_apply]; simp only [wittVec_apply]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; ring

/-- Global differentiability of a curve given in Witt basis coordinates. -/
theorem differentiable_wittVec {a b c d : ℝ → ℝ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (hc : Differentiable ℝ c) (hd : Differentiable ℝ d) :
    Differentiable ℝ (fun t ↦ wittVec (a t) (b t) (c t) (d t)) := by
  have hfun : (fun t ↦ wittVec (a t) (b t) (c t) (d t)) =
      fun t ↦ a t • wittBasisE1 + b t • wittBasisE2 + c t • wittBasisE3 + d t • wittBasisE4 :=
    funext fun t ↦ wittVec_def (a t) (b t) (c t) (d t)
  rw [hfun]
  exact (((ha.smul_const wittBasisE1).add (hb.smul_const wittBasisE2)).add
    (hc.smul_const wittBasisE3)).add (hd.smul_const wittBasisE4)

/-- Coordinatewise derivative of a curve in Witt basis coordinates. -/
theorem deriv_wittVec {a b c d : ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t)
    (hc : DifferentiableAt ℝ c t) (hd : DifferentiableAt ℝ d t) :
    deriv (fun s ↦ wittVec (a s) (b s) (c s) (d s)) t =
      wittVec (deriv a t) (deriv b t) (deriv c t) (deriv d t) := by
  have d₁ := ha.hasDerivAt.smul_const wittBasisE1
  have d₂ := hb.hasDerivAt.smul_const wittBasisE2
  have d₃ := hc.hasDerivAt.smul_const wittBasisE3
  have d₄ := hd.hasDerivAt.smul_const wittBasisE4
  have hfun : (fun s ↦ wittVec (a s) (b s) (c s) (d s)) =
      fun s ↦ a s • wittBasisE1 + b s • wittBasisE2 + c s • wittBasisE3 + d s • wittBasisE4 :=
    funext fun s ↦ wittVec_def (a s) (b s) (c s) (d s)
  rw [hfun, (((d₁.fun_add d₂).fun_add d₃).fun_add d₄).deriv, wittVec_def]

private def wittExpQuad (s a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀ d₂ d₁ d₀ t : ℝ) : Fin 4 → ℝ :=
  wittVec
    (Real.exp (s * t) * (a₂ * t ^ 2 + a₁ * t + a₀))
    (Real.exp (s * t) * (b₂ * t ^ 2 + b₁ * t + b₀))
    (Real.exp (s * t) * (c₂ * t ^ 2 + c₁ * t + c₀))
    (Real.exp (s * t) * (d₂ * t ^ 2 + d₁ * t + d₀))

private lemma hasDerivAt_expQuad (s p₂ p₁ p₀ t : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (s * r) * (p₂ * r ^ 2 + p₁ * r + p₀))
      (Real.exp (s * t) *
        ((s * p₂) * t ^ 2 + (s * p₁ + 2 * p₂) * t + (s * p₀ + p₁))) t := by
  have he : HasDerivAt (fun r ↦ Real.exp (s * r)) (s * Real.exp (s * t)) t := by
    have h1 := (Real.hasDerivAt_exp (s * t)).comp t ((hasDerivAt_id' t).const_mul s)
    simpa [Function.comp_def, mul_comm] using h1
  have hq : HasDerivAt (fun r ↦ p₂ * r ^ 2 + p₁ * r + p₀) (p₂ * (2 * t) + p₁) t := by
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    simpa using (((hsq.const_mul p₂).fun_add ((hasDerivAt_id' t).const_mul p₁)).add_const p₀)
  convert he.fun_mul hq using 1; ring

private lemma differentiable_wittExpQuad (s a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀ d₂ d₁ d₀ : ℝ) :
    Differentiable ℝ (wittExpQuad s a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀ d₂ d₁ d₀) :=
  differentiable_wittVec
    (fun t ↦ (hasDerivAt_expQuad s a₂ a₁ a₀ t).differentiableAt)
    (fun t ↦ (hasDerivAt_expQuad s b₂ b₁ b₀ t).differentiableAt)
    (fun t ↦ (hasDerivAt_expQuad s c₂ c₁ c₀ t).differentiableAt)
    (fun t ↦ (hasDerivAt_expQuad s d₂ d₁ d₀ t).differentiableAt)

private lemma deriv_wittExpQuad (s a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀ d₂ d₁ d₀ t : ℝ) :
    deriv (wittExpQuad s a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀ d₂ d₁ d₀) t =
      wittExpQuad s (s * a₂) (s * a₁ + 2 * a₂) (s * a₀ + a₁)
        (s * b₂) (s * b₁ + 2 * b₂) (s * b₀ + b₁)
        (s * c₂) (s * c₁ + 2 * c₂) (s * c₀ + c₁)
        (s * d₂) (s * d₁ + 2 * d₂) (s * d₀ + d₁) t := by
  let ha := hasDerivAt_expQuad s a₂ a₁ a₀ t; let hb := hasDerivAt_expQuad s b₂ b₁ b₀ t
  let hc := hasDerivAt_expQuad s c₂ c₁ c₀ t; let hd := hasDerivAt_expQuad s d₂ d₁ d₀ t
  change deriv (fun r ↦ wittVec
    (Real.exp (s * r) * (a₂ * r ^ 2 + a₁ * r + a₀))
    (Real.exp (s * r) * (b₂ * r ^ 2 + b₁ * r + b₀))
    (Real.exp (s * r) * (c₂ * r ^ 2 + c₁ * r + c₀))
    (Real.exp (s * r) * (d₂ * r ^ 2 + d₁ * r + d₀))) t = _
  rw [deriv_wittVec ha.differentiableAt hb.differentiableAt hc.differentiableAt
    hd.differentiableAt, ha.deriv, hb.deriv, hc.deriv, hd.deriv]; rfl

private lemma e42Inner_wittExpQuad
    (s₁ a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀ d₂ d₁ d₀
     s₂ a₂' a₁' a₀' b₂' b₁' b₀' c₂' c₁' c₀' d₂' d₁' d₀' t : ℝ) :
    e42Inner (wittExpQuad s₁ a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀ d₂ d₁ d₀ t)
      (wittExpQuad s₂ a₂' a₁' a₀' b₂' b₁' b₀' c₂' c₁' c₀' d₂' d₁' d₀' t) =
      Real.exp ((s₁ + s₂) * t) *
        ((a₂ * t ^ 2 + a₁ * t + a₀) * (b₂' * t ^ 2 + b₁' * t + b₀') +
         (b₂ * t ^ 2 + b₁ * t + b₀) * (a₂' * t ^ 2 + a₁' * t + a₀') +
         (c₂ * t ^ 2 + c₁ * t + c₀) * (c₂' * t ^ 2 + c₁' * t + c₀') -
         (d₂ * t ^ 2 + d₁ * t + d₀) * (d₂' * t ^ 2 + d₁' * t + d₀')) := by
  dsimp only [wittExpQuad]; rw [e42Inner_wittVec]
  have hexp : Real.exp (s₁ * t) * Real.exp (s₂ * t) = Real.exp ((s₁ + s₂) * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [← hexp]; ring

private def exγ : ℝ → Fin 4 → ℝ :=
  wittExpQuad 1 0 0 1 0 (-1) 0 0 1 (1 / 2) 0 1 (-1 / 2)

private def exξ : ℝ → Fin 4 → ℝ :=
  wittExpQuad 1 0 0 1 0 (-1) (-1) 0 1 (3 / 2) 0 1 (1 / 2)

private def exN : ℝ → Fin 4 → ℝ :=
  wittExpQuad (-1) 0 1 0 (-1) (-1) 0 1 (1 / 2) (1 / 2) 1 (-1 / 2) (-1 / 2)

private def exW : ℝ → Fin 4 → ℝ :=
  wittExpQuad (-1) 0 (-1) 0 1 2 1 (-1) (-3 / 2) (-1 / 2) (-1) (-1 / 2) (1 / 2)

private lemma wittVec_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    wittVec a₁ b₁ c₁ d₁ + wittVec a₂ b₂ c₂ d₂ =
      wittVec (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i; simp only [wittVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma wittVec_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    wittVec a₁ b₁ c₁ d₁ - wittVec a₂ b₂ c₂ d₂ =
      wittVec (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i; simp only [wittVec_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma wittVec_smul (s a b c d : ℝ) :
    s • wittVec a b c d = wittVec (s * a) (s * b) (s * c) (s * d) := by
  ext i; simp only [wittVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma deriv_exγ_eq (t : ℝ) : deriv exγ t = exξ t := by
  rw [exγ, deriv_wittExpQuad, exξ]; congr 1 <;> norm_num

private lemma deriv_exξ_eq (t : ℝ) :
    deriv exξ t = (2 : ℝ) • exξ t + (-1 : ℝ) • exγ t := by
  conv_lhs => rw [exξ, deriv_wittExpQuad]
  dsimp only [exξ, exγ, wittExpQuad]
  rw [wittVec_smul, wittVec_smul, wittVec_add]; congr 1 <;> ring

private lemma deriv_exN_eq (t : ℝ) :
    deriv exN t = (-2 : ℝ) • exN t + Real.exp (-2 * t) • exγ t - exW t := by
  conv_lhs => rw [exN, deriv_wittExpQuad]
  have hexp : Real.exp (-1 * t) = Real.exp (-2 * t) * Real.exp (1 * t) := by
    rw [← Real.exp_add]; ring_nf
  dsimp only [exN, exγ, exW, wittExpQuad]
  rw [wittVec_smul, wittVec_smul, wittVec_add, wittVec_sub, hexp]; congr 1 <;> ring

/-- Explicit non-degenerate `LightlikeConeNullFrenetFrame` in `E_2^4` with all three
curvatures `h t = 2`, `κ₁ t = -1`, and `κ₂ t = Real.exp (-2 * t)` nonzero everywhere. -/
def exampleNullConeFrenetFrame : LightlikeConeNullFrenetFrame :=
  LightlikeConeNullFrenetFrame.ofInnerProducts exγ exξ exN exW
    (differentiable_wittExpQuad _ _ _ _ _ _ _ _ _ _ _ _ _)
    (differentiable_wittExpQuad _ _ _ _ _ _ _ _ _ _ _ _ _)
    (differentiable_wittExpQuad _ _ _ _ _ _ _ _ _ _ _ _ _)
    (differentiable_wittExpQuad _ _ _ _ _ _ _ _ _ _ _ _ _)
    (fun t ↦ by rw [exγ, e42Inner_wittExpQuad]; ring)
    (fun t ↦ by rw [exγ, exξ, e42Inner_wittExpQuad]; ring)
    (fun t ↦ by rw [exγ, exN, e42Inner_wittExpQuad]; ring)
    (fun t ↦ by rw [exξ, e42Inner_wittExpQuad]; ring)
    (fun t ↦ by rw [exξ, exW, e42Inner_wittExpQuad]; ring)
    (fun t ↦ by rw [exξ, exN, e42Inner_wittExpQuad]; simp; ring)
    (fun t ↦ by rw [exγ, exW, e42Inner_wittExpQuad]; simp; ring)
    (fun t ↦ by rw [exN, e42Inner_wittExpQuad]; ring)
    (fun t ↦ by rw [exW, e42Inner_wittExpQuad]; ring)
    (fun t ↦ by rw [exN, exW, e42Inner_wittExpQuad]; ring)
    deriv_exγ_eq

private lemma e42Inner_deriv_exξ_eq (v : Fin 4 → ℝ) (t : ℝ) :
    e42Inner (deriv exξ t) v = 2 * e42Inner (exξ t) v - e42Inner (exγ t) v := by
  rw [deriv_exξ_eq, e42Inner_add_left, e42Inner_smul_left, e42Inner_smul_left]; ring

/-- Curvature `h t = 2` of `exampleNullConeFrenetFrame`. -/
@[simp] theorem exampleNullConeFrenetFrame_h (t : ℝ) :
    exampleNullConeFrenetFrame.h t = 2 := by
  have h1 := exampleNullConeFrenetFrame.inner_ξN t
  have h2 := exampleNullConeFrenetFrame.inner_γN t
  rw [exampleNullConeFrenetFrame.h_eq t]
  dsimp only [exampleNullConeFrenetFrame, LightlikeConeNullFrenetFrame.ofInnerProducts] at h1 h2 ⊢
  rw [e42Inner_deriv_exξ_eq, h1, h2]; ring

/-- Curvature `κ₁ t = -1` of `exampleNullConeFrenetFrame`. -/
@[simp] theorem exampleNullConeFrenetFrame_kappa1 (t : ℝ) :
    exampleNullConeFrenetFrame.κ₁ t = -1 := by
  have h1 := exampleNullConeFrenetFrame.inner_ξW t
  have h2 := exampleNullConeFrenetFrame.inner_γW t
  rw [exampleNullConeFrenetFrame.kappa1_eq t]
  dsimp only [exampleNullConeFrenetFrame, LightlikeConeNullFrenetFrame.ofInnerProducts] at h1 h2 ⊢
  rw [e42Inner_deriv_exξ_eq, h1, h2]; ring

/-- Curvature `κ₂ t = Real.exp (-2 * t)` of `exampleNullConeFrenetFrame`. -/
@[simp] theorem exampleNullConeFrenetFrame_kappa2 (t : ℝ) :
    exampleNullConeFrenetFrame.κ₂ t = Real.exp (-2 * t) := by
  have h1 := exampleNullConeFrenetFrame.inner_NW t
  have h2 := exampleNullConeFrenetFrame.inner_γW t
  have h3 := exampleNullConeFrenetFrame.inner_WW t
  rw [exampleNullConeFrenetFrame.kappa2_eq t]
  dsimp only [exampleNullConeFrenetFrame,
    LightlikeConeNullFrenetFrame.ofInnerProducts] at h1 h2 h3 ⊢
  rw [deriv_exN_eq, e42Inner_sub_left, e42Inner_add_left, e42Inner_smul_left,
    e42Inner_smul_left, h1, h2, h3]; ring

/-- All three curvatures `h t`, `κ₁ t`, and `κ₂ t` of `exampleNullConeFrenetFrame` are nonzero
for every `t : ℝ`. -/
theorem exampleNullConeFrenetFrame_curvatures_ne_zero (t : ℝ) :
    exampleNullConeFrenetFrame.h t ≠ 0 ∧
      exampleNullConeFrenetFrame.κ₁ t ≠ 0 ∧
      exampleNullConeFrenetFrame.κ₂ t ≠ 0 := by
  rw [exampleNullConeFrenetFrame_h, exampleNullConeFrenetFrame_kappa1,
    exampleNullConeFrenetFrame_kappa2]
  exact ⟨by norm_num, by norm_num, Real.exp_ne_zero _⟩

/-- Negative sharpness witness: `![1, 0, 0, 0]` does not lie on
`standardBilinLightlikeCone e42Bilin`. -/
theorem exists_not_mem_standardLightlikeCone_e42 :
    ∃ x : Fin 4 → ℝ, x ∉ standardBilinLightlikeCone e42Bilin := by
  refine ⟨![1, 0, 0, 0], fun h ↦ ?_⟩
  simp only [mem_standardBilinLightlikeCone_iff, TauCeti.Manifold.isNullVec_iff, e42Bilin_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h
  norm_num at h

/-- Negative sharpness witness: a coordinate curve on `Q_2^3` with nonconstant slope `m`
can have non-null velocity. -/
theorem exists_not_isNullVec_deriv_coneCurveParam :
    ∃ (f g m : ℝ → ℝ) (t : ℝ),
      ¬ TauCeti.Manifold.IsNullVec e42Bilin (deriv (coneCurveParam f g m) t) := by
  refine ⟨fun _ ↦ 1, fun t ↦ t, fun t ↦ t, 0, fun h ↦ ?_⟩
  have hid : DifferentiableAt ℝ (fun s : ℝ ↦ s) 0 := differentiableAt_id
  rw [TauCeti.Manifold.isNullVec_iff, e42Bilin_eq_e42Inner,
    e42Inner_deriv_coneCurveParam (differentiableAt_const 1) hid hid] at h
  simp at h

end WittBasisAndWitnesses

end PseudoEuclidean
