module

public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Convexity
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Toric Roof Functions, Concave Legendre Duality, and Arithmetic Volume

This module develops the Burgos Gil--Philippon--Sombra convex-analytic calculus for adelic
toric metrized line bundles on $\mathbb{R}^n$:

1. Polytope support functions `polytopeSupportFn` on `Δ ⊆ Fin n → ℝ`, concavity, positive
   homogeneity, Minkowski additivity, and identification with fan support functions via
   `TauCeti.Toric.Fan.sectionPolytope`.
2. Local toric metrics `ToricLocalMetric`, concave Legendre--Fenchel roofs `localRoof`
   (bridged to `TauCeti.fenchelConjugate`), canonical/shifted metrics, concave envelope
   invariance (metric Zariski truncation), Minkowski addition, and positive scaling.
3. Adelic toric line bundles `AdelicToricLineBundle`, global roofs `globalRoof`, arithmetic
   volume `toricArakelovVol`, top self-intersection `toricArithHeight`, concave envelope
   invariance, and degree-$(n+1)$ positive homogeneity.
4. Polarized mixed intersection `toricMixedInter` (diagonal recovery via finite differences),
   same-polytope mixed roof integrals, explicit Yuan--Siu inequalities, and concrete
   non-vacuity and sharpness witnesses on `[0, 1] ⊆ ℝ`.

All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators Pointwise Matrix
open MeasureTheory

namespace PaperLib.AlgebraicGeometry.Arakelov

/-! ### Section 1: Support Functions of Compact Polytopes -/

/-- Support function $\psi_\Delta(x) = \inf_{u \in \Delta} \langle u, x \rangle$ of a subset
`Δ ⊆ Fin n → ℝ`. -/
noncomputable def polytopeSupportFn {n : ℕ} (Δ : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  sInf ((fun u : Fin n → ℝ ↦ u ⬝ᵥ x) '' Δ)

theorem polytopeSupportFn_def {n : ℕ} (Δ : Set (Fin n → ℝ)) :
    polytopeSupportFn Δ = fun x ↦ sInf ((fun u : Fin n → ℝ ↦ u ⬝ᵥ x) '' Δ) := by rfl

private theorem continuous_dotProduct_left {n : ℕ} (x : Fin n → ℝ) :
    Continuous (fun u : Fin n → ℝ ↦ u ⬝ᵥ x) := by simp only [dotProduct]; fun_prop

/-- For a compact set `Δ`, `polytopeSupportFn Δ x` is a lower bound for `u ⬝ᵥ x` on `Δ`. -/
theorem polytopeSupportFn_le {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔc : IsCompact Δ)
    (x : Fin n → ℝ) {u : Fin n → ℝ} (hu : u ∈ Δ) : polytopeSupportFn Δ x ≤ u ⬝ᵥ x :=
  csInf_le (hΔc.image (continuous_dotProduct_left x)).bddBelow ⟨u, hu, rfl⟩

/-- For a compact nonempty set `Δ`, the infimum defining `polytopeSupportFn Δ x` is attained. -/
theorem exists_polytopeSupportFn_eq {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔc : IsCompact Δ)
    (hΔne : Δ.Nonempty) (x : Fin n → ℝ) : ∃ u ∈ Δ, u ⬝ᵥ x = polytopeSupportFn Δ x := by
  obtain ⟨u, hu, hmin⟩ := hΔc.exists_isMinOn hΔne (continuous_dotProduct_left x).continuousOn
  have hleast : IsLeast ((fun v : Fin n → ℝ ↦ v ⬝ᵥ x) '' Δ) (u ⬝ᵥ x) :=
    ⟨⟨u, hu, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩
  exact ⟨u, hu, hleast.csInf_eq.symm⟩

/-- The support function vanishes at `0`. -/
@[simp]
theorem polytopeSupportFn_zero {n : ℕ} (Δ : Set (Fin n → ℝ)) : polytopeSupportFn Δ 0 = 0 := by
  by_cases hne : Δ.Nonempty
  · have himg : (fun u : Fin n → ℝ ↦ u ⬝ᵥ (0 : Fin n → ℝ)) '' Δ = {0} := by
      ext y; simp only [dotProduct_zero, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ ⟨hne.some, hne.some_mem, hy.symm⟩⟩
    rw [polytopeSupportFn, himg, csInf_singleton]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [polytopeSupportFn, hne]

/-- Positive homogeneity of `polytopeSupportFn`. -/
theorem polytopeSupportFn_smul_nonneg {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔc : IsCompact Δ)
    (hΔne : Δ.Nonempty) {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    polytopeSupportFn Δ (c • x) = c * polytopeSupportFn Δ x := by
  apply le_antisymm
  · obtain ⟨u, hu, hux⟩ := exists_polytopeSupportFn_eq hΔc hΔne x
    calc polytopeSupportFn Δ (c • x) ≤ u ⬝ᵥ (c • x) := polytopeSupportFn_le hΔc (c • x) hu
      _ = c * polytopeSupportFn Δ x := by rw [dotProduct_smul, smul_eq_mul, hux]
  · obtain ⟨u, hu, hux⟩ := exists_polytopeSupportFn_eq hΔc hΔne (c • x)
    rw [← hux, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (polytopeSupportFn_le hΔc x hu) hc

/-- Superadditivity of `polytopeSupportFn`. -/
theorem polytopeSupportFn_add_le {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔc : IsCompact Δ)
    (hΔne : Δ.Nonempty) (x y : Fin n → ℝ) :
    polytopeSupportFn Δ x + polytopeSupportFn Δ y ≤ polytopeSupportFn Δ (x + y) := by
  obtain ⟨u, hu, huxy⟩ := exists_polytopeSupportFn_eq hΔc hΔne (x + y)
  rw [← huxy, dotProduct_add]
  exact add_le_add (polytopeSupportFn_le hΔc x hu) (polytopeSupportFn_le hΔc y hu)

/-- The support function of a compact nonempty subset of `ℝⁿ` is globally concave. -/
theorem concaveOn_polytopeSupportFn {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔc : IsCompact Δ)
    (hΔne : Δ.Nonempty) : ConcaveOn ℝ Set.univ (polytopeSupportFn Δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, ← polytopeSupportFn_smul_nonneg hΔc hΔne ha,
    ← polytopeSupportFn_smul_nonneg hΔc hΔne hb]
  exact polytopeSupportFn_add_le hΔc hΔne (a • x) (b • y)

/-- Additivity of `polytopeSupportFn` under Minkowski sum. -/
theorem polytopeSupportFn_add_set {n : ℕ} {Δ₁ Δ₂ : Set (Fin n → ℝ)}
    (hΔ₁c : IsCompact Δ₁) (hΔ₁ne : Δ₁.Nonempty) (hΔ₂c : IsCompact Δ₂) (hΔ₂ne : Δ₂.Nonempty)
    (x : Fin n → ℝ) :
    polytopeSupportFn (Δ₁ + Δ₂) x = polytopeSupportFn Δ₁ x + polytopeSupportFn Δ₂ x := by
  apply le_antisymm
  · obtain ⟨u₁, hu₁, h₁⟩ := exists_polytopeSupportFn_eq hΔ₁c hΔ₁ne x
    obtain ⟨u₂, hu₂, h₂⟩ := exists_polytopeSupportFn_eq hΔ₂c hΔ₂ne x
    calc polytopeSupportFn (Δ₁ + Δ₂) x
        ≤ (u₁ + u₂) ⬝ᵥ x := polytopeSupportFn_le (hΔ₁c.add hΔ₂c) x (Set.add_mem_add hu₁ hu₂)
      _ = polytopeSupportFn Δ₁ x + polytopeSupportFn Δ₂ x := by rw [add_dotProduct, h₁, h₂]
  · obtain ⟨u, hu, hux⟩ := exists_polytopeSupportFn_eq (hΔ₁c.add hΔ₂c) (hΔ₁ne.add hΔ₂ne) x
    rcases Set.mem_add.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [← hux, add_dotProduct]
    exact add_le_add (polytopeSupportFn_le hΔ₁c x hu₁) (polytopeSupportFn_le hΔ₂c x hu₂)

/-- Scaling of `polytopeSupportFn` under nonnegative dilation of the polytope. -/
theorem polytopeSupportFn_smul_set {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔc : IsCompact Δ)
    (hΔne : Δ.Nonempty) {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    polytopeSupportFn (c • Δ) x = c * polytopeSupportFn Δ x := by
  apply le_antisymm
  · obtain ⟨u, hu, hux⟩ := exists_polytopeSupportFn_eq hΔc hΔne x
    calc polytopeSupportFn (c • Δ) x
        ≤ (c • u) ⬝ᵥ x := polytopeSupportFn_le (hΔc.smul c) x (Set.smul_mem_smul_set hu)
      _ = c * polytopeSupportFn Δ x := by rw [smul_dotProduct, smul_eq_mul, hux]
  · obtain ⟨w, hw, hwx⟩ := exists_polytopeSupportFn_eq (hΔc.smul c) hΔne.smul_set x
    rcases Set.mem_smul_set.mp hw with ⟨u, hu, rfl⟩
    rw [← hwx, smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (polytopeSupportFn_le hΔc x hu) hc

/-- Coordinate representation of a dual functional `φ : Module.Dual ℝ (Fin n → ℝ)`. -/
def dualToVec {n : ℕ} (φ : Module.Dual ℝ (Fin n → ℝ)) : Fin n → ℝ := fun i ↦ φ (Pi.single i 1)

@[simp]
theorem dualToVec_apply {n : ℕ} (φ : Module.Dual ℝ (Fin n → ℝ)) (i : Fin n) :
    dualToVec φ i = φ (Pi.single i 1) := by rfl

/-- Evaluating a dual functional `φ` on `x` agrees with `dualToVec φ ⬝ᵥ x`. -/
theorem dualToVec_dotProduct {n : ℕ} (φ : Module.Dual ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    dualToVec φ ⬝ᵥ x = φ x := by
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]; simp only [dotProduct, dualToVec_apply, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Bridge to `TauCeti.Toric.Fan.sectionPolytope`: any upper-convex support function `ψ` on a
toric fan `Φ` in `Fin n → ℝ` coincides on `Φ.support` with `polytopeSupportFn` of the dual
image of the section polytope `Φ.sectionPolytope (Φ.divisorOfSupportFunction ψ)`. -/
theorem toric_supportFunction_eq_polytopeSupportFn {n : ℕ} {N : Type*} [AddCommGroup N]
    {i : N →+ Fin n → ℝ} (Φ : TauCeti.Toric.Fan i) (ψ : Φ.SupportFunction)
    (hψ : ψ.IsUpperConvex) (x : Φ.support) :
    ψ x = polytopeSupportFn
      (dualToVec '' Φ.sectionPolytope (Φ.divisorOfSupportFunction ψ)) x.1 := by
  have himg : (fun u : Fin n → ℝ ↦ u ⬝ᵥ x.1) ''
        (dualToVec '' Φ.sectionPolytope (Φ.divisorOfSupportFunction ψ)) =
      (fun φ : Module.Dual ℝ (Fin n → ℝ) ↦ φ x.1) ''
        Φ.sectionPolytope (Φ.divisorOfSupportFunction ψ) := by
    rw [← Set.image_comp]; congr 1; ext φ; exact dualToVec_dotProduct φ x.1
  rw [polytopeSupportFn, himg]; exact (hψ.isLeast_eval_sectionPolytope x).csInf_eq.symm

/-! ### Section 2: Toric Local Metric Potentials and Concave Legendre Roofs -/

/-- A toric local metric potential on `Fin n → ℝ` associated to a polytope `Δ`, at bounded
uniform distance from `polytopeSupportFn Δ`. -/
@[ext]
structure ToricLocalMetric {n : ℕ} (Δ : Set (Fin n → ℝ)) where
  /-- The local toric potential $\psi_v : \mathbb{R}^n \to \mathbb{R}$. -/
  potential : (Fin n → ℝ) → ℝ
  /-- Uniform boundedness of `potential - polytopeSupportFn Δ`. -/
  bounded_sub_support : ∃ C : ℝ, ∀ x, |potential x - polytopeSupportFn Δ x| ≤ C

/-- A local toric metric potential is semipositive if it is globally concave on `ℝⁿ`. -/
def ToricLocalMetric.IsSemipositive {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (m : ToricLocalMetric Δ) : Prop := ConcaveOn ℝ Set.univ m.potential

@[simp]
theorem ToricLocalMetric.isSemipositive_iff {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (m : ToricLocalMetric Δ) : m.IsSemipositive ↔ ConcaveOn ℝ Set.univ m.potential := by rfl

/-- Concave Legendre--Fenchel local roof function
$\vartheta_v(u) = \inf_{x \in \mathbb{R}^n} (\langle u, x \rangle - \psi_v(x))$. -/
noncomputable def ToricLocalMetric.localRoof {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (m : ToricLocalMetric Δ) (u : Fin n → ℝ) : ℝ :=
  sInf (Set.range fun x : Fin n → ℝ ↦ u ⬝ᵥ x - m.potential x)

theorem ToricLocalMetric.localRoof_def {n : ℕ} {Δ : Set (Fin n → ℝ)} (m : ToricLocalMetric Δ) :
    m.localRoof = fun u ↦ sInf (Set.range fun x : Fin n → ℝ ↦ u ⬝ᵥ x - m.potential x) := by rfl

private theorem bddBelow_localRoof_range {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔc : IsCompact Δ)
    (m : ToricLocalMetric Δ) {u : Fin n → ℝ} (hu : u ∈ Δ) :
    BddBelow (Set.range fun x : Fin n → ℝ ↦ u ⬝ᵥ x - m.potential x) := by
  obtain ⟨C, hC⟩ := m.bounded_sub_support
  exact ⟨-C, by rintro _ ⟨x, rfl⟩; linarith [(le_abs_self _).trans (hC x),
    polytopeSupportFn_le hΔc x hu]⟩

/-- For `u ∈ Δ`, `m.localRoof u ≤ u ⬝ᵥ x - m.potential x` for all `x`. -/
theorem ToricLocalMetric.localRoof_le {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔc : IsCompact Δ)
    (m : ToricLocalMetric Δ) {u : Fin n → ℝ} (hu : u ∈ Δ) (x : Fin n → ℝ) :
    m.localRoof u ≤ u ⬝ᵥ x - m.potential x :=
  csInf_le (bddBelow_localRoof_range hΔc m hu) ⟨x, rfl⟩

/-- Uniform bound on `m.localRoof` on `Δ`. -/
theorem ToricLocalMetric.localRoof_bounded {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔc : IsCompact Δ)
    (m : ToricLocalMetric Δ) {C : ℝ} (hC : ∀ x, |m.potential x - polytopeSupportFn Δ x| ≤ C)
    {u : Fin n → ℝ} (hu : u ∈ Δ) : |m.localRoof u| ≤ C := by
  rw [abs_le]
  refine ⟨le_csInf (Set.range_nonempty _) ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; linarith [(le_abs_self _).trans (hC x), polytopeSupportFn_le hΔc x hu]
  · have h0 := m.localRoof_le hΔc hu 0
    have hC0 := (abs_le.mp (by simpa [polytopeSupportFn_zero] using hC 0)).1
    simp only [dotProduct_zero, zero_sub] at h0; linarith

/-- The negated dot-product bilinear pairing `(x, u) ↦ -(x ⬝ᵥ u)` on `Fin n → ℝ`. -/
def negDotBilin (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ := -(dotProductBilin ℝ ℝ)

@[simp]
theorem negDotBilin_apply (n : ℕ) (x u : Fin n → ℝ) :
    negDotBilin n x u = -(x ⬝ᵥ u) := by simp [negDotBilin]

/-- Exact bridge to `TauCeti.fenchelConjugate`: for `u ∈ Δ`, the local roof function is the
negation of the Fenchel conjugate of `-m.potential` with respect to `negDotBilin n`. -/
theorem ToricLocalMetric.coe_localRoof_eq_neg_fenchelConjugate {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (hΔc : IsCompact Δ) (m : ToricLocalMetric Δ) {u : Fin n → ℝ} (hu : u ∈ Δ) :
    (m.localRoof u : EReal) =
      -(TauCeti.fenchelConjugate (negDotBilin n) (fun x ↦ (-m.potential x : EReal)) u) := by
  set F : EReal :=
    TauCeti.fenchelConjugate (negDotBilin n) (fun x ↦ (-m.potential x : EReal)) u
  have hsub : ∀ x : Fin n → ℝ, (negDotBilin n x u : EReal) - (-m.potential x : EReal) =
      ((-(u ⬝ᵥ x - m.potential x) : ℝ) : EReal) := fun x ↦ by
    rw [negDotBilin_apply, dotProduct_comm]
    exact_mod_cast (by ring : -(u ⬝ᵥ x) - -m.potential x = -(u ⬝ᵥ x - m.potential x))
  have hF_le : F ≤ ((-m.localRoof u : ℝ) : EReal) :=
    TauCeti.fenchelConjugate_le (B := negDotBilin n) fun x ↦ by
      rw [hsub x]; exact EReal.coe_le_coe_iff.mpr (neg_le_neg (m.localRoof_le hΔc hu x))
  have hF_ne_bot : F ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot (B := negDotBilin n)
    (f := fun x ↦ (-m.potential x : EReal)) (x := 0) (EReal.coe_ne_top _) u
  have hF_ne_top : F ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hF_le
  have hle_F : ((-m.localRoof u : ℝ) : EReal) ≤ F := by
    rw [← EReal.coe_toReal hF_ne_top hF_ne_bot, EReal.coe_le_coe_iff, neg_le]
    refine le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
    rw [← hx]
    have hx' : (negDotBilin n x u : EReal) - (-m.potential x : EReal) ≤ F :=
      TauCeti.sub_le_fenchelConjugate (B := negDotBilin n)
        (f := fun y ↦ (-m.potential y : EReal)) x u
    rw [hsub x, ← EReal.coe_toReal hF_ne_top hF_ne_bot, EReal.coe_le_coe_iff] at hx'; linarith
  rw [le_antisymm hF_le hle_F, EReal.coe_neg, neg_neg]

/-- For a compact convex set `Δ`, `m.localRoof` is concave on `Δ`. -/
theorem ToricLocalMetric.concaveOn_localRoof {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (hΔc : IsCompact Δ) (hΔconv : Convex ℝ Δ) (m : ToricLocalMetric Δ) :
    ConcaveOn ℝ Δ m.localRoof := by
  refine ⟨hΔconv, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
  rw [← hx]; dsimp only
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have ha1 := mul_le_mul_of_nonneg_left (m.localRoof_le hΔc hu x) ha
  have hb1 := mul_le_mul_of_nonneg_left (m.localRoof_le hΔc hv x) hb
  have hlin : a * (u ⬝ᵥ x - m.potential x) + b * (v ⬝ᵥ x - m.potential x) =
      a * (u ⬝ᵥ x) + b * (v ⬝ᵥ x) - (a + b) * m.potential x := by ring
  rw [hab, one_mul] at hlin; linarith

/-- The canonical toric local metric associated to `Δ`, with potential `polytopeSupportFn Δ`. -/
noncomputable def ToricLocalMetric.canonical {n : ℕ} (Δ : Set (Fin n → ℝ)) :
    ToricLocalMetric Δ where
  potential := polytopeSupportFn Δ
  bounded_sub_support := ⟨0, fun x ↦ by simp⟩

@[simp]
theorem ToricLocalMetric.canonical_potential {n : ℕ} (Δ : Set (Fin n → ℝ)) :
    (ToricLocalMetric.canonical Δ).potential = polytopeSupportFn Δ := by rfl

/-- The canonical toric metric on a compact nonempty polytope is semipositive. -/
theorem ToricLocalMetric.isSemipositive_canonical {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (hΔc : IsCompact Δ) (hΔne : Δ.Nonempty) : (ToricLocalMetric.canonical Δ).IsSemipositive :=
  concaveOn_polytopeSupportFn hΔc hΔne

/-- The local roof of the canonical metric vanishes identically on `Δ`. -/
@[simp]
theorem ToricLocalMetric.localRoof_canonical {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (hΔc : IsCompact Δ) {u : Fin n → ℝ} (hu : u ∈ Δ) :
    (ToricLocalMetric.canonical Δ).localRoof u = 0 :=
  abs_nonpos_iff.mp <| (ToricLocalMetric.canonical Δ).localRoof_bounded hΔc (C :=
    0) (fun _ ↦ by simp) hu

/-- Shifting a local metric potential downward by `c` (increasing the roof by `+c`). -/
def ToricLocalMetric.shift {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (m : ToricLocalMetric Δ) (c : ℝ) : ToricLocalMetric Δ where
  potential x := m.potential x - c
  bounded_sub_support := by
    obtain ⟨C, hC⟩ := m.bounded_sub_support
    refine ⟨C + |c|, fun x ↦ ?_⟩
    have htri : |(m.potential x - polytopeSupportFn Δ x) - c| ≤
        |m.potential x - polytopeSupportFn Δ x| + |c| := abs_sub _ _
    linarith [hC x, (show m.potential x - c - polytopeSupportFn Δ x =
      (m.potential x - polytopeSupportFn Δ x) - c by ring) ▸ htri]

@[simp]
theorem ToricLocalMetric.shift_potential {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (m : ToricLocalMetric Δ) (c : ℝ) (x : Fin n → ℝ) :
    (m.shift c).potential x = m.potential x - c := by rfl

/-- Shifting preserves semipositivity. -/
theorem ToricLocalMetric.IsSemipositive.shift {n : ℕ} {Δ : Set (Fin n → ℝ)}
    {m : ToricLocalMetric Δ} (hm : m.IsSemipositive) (c : ℝ) : (m.shift c).IsSemipositive := by
  rw [ToricLocalMetric.isSemipositive_iff,
    show (m.shift c).potential = fun x ↦ m.potential x + (-c) by ext x; simp [sub_eq_add_neg]]
  exact hm.add (concaveOn_const (-c) convex_univ)

/-- Shifting a potential by `-c` adds `+c` to the local roof on `Δ`. -/
theorem ToricLocalMetric.localRoof_shift {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔc : IsCompact Δ)
    (m : ToricLocalMetric Δ) (c : ℝ) {u : Fin n → ℝ} (hu : u ∈ Δ) :
    (m.shift c).localRoof u = m.localRoof u + c := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
    have h := (m.shift c).localRoof_le hΔc hu x
    simp only [shift_potential] at h; rw [← hx]; linarith
  · refine le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
    rw [← hx]; simp only [shift_potential]; linarith [m.localRoof_le hΔc hu x]

/-- `m₂` is the semipositive (concave) envelope of `m₁` if `m₂` is semipositive, majorizes `m₁`,
and lies below every global concave majorant of `m₁`. -/
def ToricLocalMetric.IsSemipositiveEnvelope {n : ℕ} {Δ₁ Δ₂ : Set (Fin n → ℝ)}
    (m₁ : ToricLocalMetric Δ₁) (m₂ : ToricLocalMetric Δ₂) : Prop :=
  m₂.IsSemipositive ∧ (∀ x, m₁.potential x ≤ m₂.potential x) ∧
    ∀ h, ConcaveOn ℝ Set.univ h → (∀ x, m₁.potential x ≤ h x) → ∀ x, m₂.potential x ≤ h x
theorem ToricLocalMetric.isSemipositiveEnvelope_iff {n : ℕ} {Δ₁ Δ₂ : Set (Fin n → ℝ)}
    (m₁ : ToricLocalMetric Δ₁) (m₂ : ToricLocalMetric Δ₂) : m₁.IsSemipositiveEnvelope m₂ ↔
      m₂.IsSemipositive ∧ (∀ x, m₁.potential x ≤ m₂.potential x) ∧
        ∀ h, ConcaveOn ℝ Set.univ h → (∀ x, m₁.potential x ≤ h x) → ∀ x, m₂.potential x ≤ h x :=
  Iff.rfl
/-- Concave envelope invariance (metric Zariski truncation): replacing a local metric by its
semipositive envelope (`ToricLocalMetric.IsSemipositiveEnvelope`) leaves the local roof unchanged
on `Δ`. -/
theorem ToricLocalMetric.localRoof_eq_of_isConcaveEnvelope {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (hΔc : IsCompact Δ) {m₁ m₂ : ToricLocalMetric Δ} (henv : m₁.IsSemipositiveEnvelope m₂)
    {u : Fin n → ℝ} (hu : u ∈ Δ) : m₁.localRoof u = m₂.localRoof u := by
  apply le_antisymm
  · refine le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
    have hconc : ConcaveOn ℝ Set.univ (fun y : Fin n → ℝ ↦ u ⬝ᵥ y - m₁.localRoof u) :=
      ⟨convex_univ, fun y _ z _ a b _ _ hab ↦ by
        simp only [smul_eq_mul, dotProduct_add, dotProduct_smul]
        rw [show a * (u ⬝ᵥ y - m₁.localRoof u) + b * (u ⬝ᵥ z - m₁.localRoof u) =
          a * (u ⬝ᵥ y) + b * (u ⬝ᵥ z) - (a + b) * m₁.localRoof u by ring, hab, one_mul]⟩
    rw [← hx]; linarith [henv.2.2 _ hconc (fun y ↦ by linarith [m₁.localRoof_le hΔc hu y]) x]
  · refine le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
    rw [← hx]; linarith [m₂.localRoof_le hΔc hu x, henv.2.1 x]

/-- Sum of two local toric metrics, living over the Minkowski sum `Δ₁ + Δ₂`. -/
def ToricLocalMetric.add {n : ℕ} {Δ₁ Δ₂ : Set (Fin n → ℝ)}
    (hΔ₁c : IsCompact Δ₁) (hΔ₁ne : Δ₁.Nonempty) (hΔ₂c : IsCompact Δ₂) (hΔ₂ne : Δ₂.Nonempty)
    (m₁ : ToricLocalMetric Δ₁) (m₂ : ToricLocalMetric Δ₂) : ToricLocalMetric (Δ₁ + Δ₂) where
  potential x := m₁.potential x + m₂.potential x
  bounded_sub_support := by
    obtain ⟨C₁, hC₁⟩ := m₁.bounded_sub_support; obtain ⟨C₂, hC₂⟩ := m₂.bounded_sub_support
    refine ⟨C₁ + C₂, fun x ↦ ?_⟩
    rw [polytopeSupportFn_add_set hΔ₁c hΔ₁ne hΔ₂c hΔ₂ne,
      show m₁.potential x + m₂.potential x - (polytopeSupportFn Δ₁ x + polytopeSupportFn Δ₂ x) =
        (m₁.potential x - polytopeSupportFn Δ₁ x) + (m₂.potential x - polytopeSupportFn Δ₂ x) by
        ring]
    exact (abs_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))

@[simp]
theorem ToricLocalMetric.add_potential {n : ℕ} {Δ₁ Δ₂ : Set (Fin n → ℝ)}
    (hΔ₁c : IsCompact Δ₁) (hΔ₁ne : Δ₁.Nonempty) (hΔ₂c : IsCompact Δ₂) (hΔ₂ne : Δ₂.Nonempty)
    (m₁ : ToricLocalMetric Δ₁) (m₂ : ToricLocalMetric Δ₂) (x : Fin n → ℝ) :
    (m₁.add hΔ₁c hΔ₁ne hΔ₂c hΔ₂ne m₂).potential x = m₁.potential x + m₂.potential x := by rfl

/-- The sum of two semipositive local metrics is semipositive. -/
theorem ToricLocalMetric.IsSemipositive.add {n : ℕ} {Δ₁ Δ₂ : Set (Fin n → ℝ)}
    (hΔ₁c : IsCompact Δ₁) (hΔ₁ne : Δ₁.Nonempty) (hΔ₂c : IsCompact Δ₂) (hΔ₂ne : Δ₂.Nonempty)
    {m₁ : ToricLocalMetric Δ₁} {m₂ : ToricLocalMetric Δ₂}
    (h₁ : m₁.IsSemipositive) (h₂ : m₂.IsSemipositive) :
    (m₁.add hΔ₁c hΔ₁ne hΔ₂c hΔ₂ne m₂).IsSemipositive := ConcaveOn.add h₁ h₂

/-- Superadditivity of local roofs under Minkowski addition of local metrics. -/
theorem ToricLocalMetric.localRoof_add_le {n : ℕ} {Δ₁ Δ₂ : Set (Fin n → ℝ)}
    (hΔ₁c : IsCompact Δ₁) (hΔ₁ne : Δ₁.Nonempty) (hΔ₂c : IsCompact Δ₂) (hΔ₂ne : Δ₂.Nonempty)
    (m₁ : ToricLocalMetric Δ₁) (m₂ : ToricLocalMetric Δ₂)
    {u₁ u₂ : Fin n → ℝ} (hu₁ : u₁ ∈ Δ₁) (hu₂ : u₂ ∈ Δ₂) :
    m₁.localRoof u₁ + m₂.localRoof u₂ ≤
      (m₁.add hΔ₁c hΔ₁ne hΔ₂c hΔ₂ne m₂).localRoof (u₁ + u₂) := by
  refine le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
  rw [← hx]; simp only [add_potential, add_dotProduct]
  linarith [m₁.localRoof_le hΔ₁c hu₁ x, m₂.localRoof_le hΔ₂c hu₂ x]

/-- Positive scaling of a local toric metric, living over `c • Δ`. -/
def ToricLocalMetric.smul {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (hΔc : IsCompact Δ) (hΔne : Δ.Nonempty) {c : ℝ} (hc : 0 < c)
    (m : ToricLocalMetric Δ) : ToricLocalMetric (c • Δ) where
  potential x := c * m.potential x
  bounded_sub_support := by
    obtain ⟨C, hC⟩ := m.bounded_sub_support
    refine ⟨c * C, fun x ↦ ?_⟩
    rw [polytopeSupportFn_smul_set hΔc hΔne hc.le, ← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hC x) hc.le

@[simp]
theorem ToricLocalMetric.smul_potential {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (hΔc : IsCompact Δ) (hΔne : Δ.Nonempty) {c : ℝ} (hc : 0 < c)
    (m : ToricLocalMetric Δ) (x : Fin n → ℝ) :
    (m.smul hΔc hΔne hc).potential x = c * m.potential x := by rfl

/-- Positive scaling preserves semipositivity. -/
theorem ToricLocalMetric.IsSemipositive.smul {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (hΔc : IsCompact Δ) (hΔne : Δ.Nonempty) {c : ℝ} (hc : 0 < c)
    {m : ToricLocalMetric Δ} (hm : m.IsSemipositive) :
    (m.smul hΔc hΔne hc).IsSemipositive := ConcaveOn.smul hc.le hm

/-- Positive homogeneity of local roofs under scaling of the metric and polytope. -/
theorem ToricLocalMetric.localRoof_smul {n : ℕ} {Δ : Set (Fin n → ℝ)}
    (hΔc : IsCompact Δ) (hΔne : Δ.Nonempty) {c : ℝ} (hc : 0 < c)
    (m : ToricLocalMetric Δ) {u : Fin n → ℝ} (hu : u ∈ Δ) :
    (m.smul hΔc hΔne hc).localRoof (c • u) = c * m.localRoof u := by
  apply le_antisymm
  · rw [← div_le_iff₀' hc]; refine le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
    rw [← hx, div_le_iff₀' hc]
    have h := (m.smul hΔc hΔne hc).localRoof_le (hΔc.smul c) (Set.smul_mem_smul_set hu) x
    simp only [smul_potential, smul_dotProduct, smul_eq_mul] at h; linarith
  · refine le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
    rw [← hx]; simp only [smul_potential, smul_dotProduct, smul_eq_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (m.localRoof_le hΔc hu x) hc.le

/-! ### Section 3: Adelic Toric Metrized Line Bundles and Global Roof Volume -/

/-- An adelic toric metrized line bundle on an $n$-dimensional toric variety. -/
structure AdelicToricLineBundle (n : ℕ) (Place : Type*) where
  /-- The Newton polytope $\Delta \subseteq \mathbb{R}^n$. -/
  polytope : Set (Fin n → ℝ)
  /-- Compactness of the Newton polytope. -/
  isCompact_polytope : IsCompact polytope
  /-- Convexity of the Newton polytope. -/
  convex_polytope : Convex ℝ polytope
  /-- Nonemptiness of the Newton polytope. -/
  nonempty_polytope : polytope.Nonempty
  /-- Positive local multiplicity/degree weights $n_v > 0$. -/
  weight : Place → ℝ
  /-- Strict positivity of every place weight. -/
  weight_pos : ∀ v, 0 < weight v
  /-- Finite set of places where the local metric may differ from the canonical one. -/
  activePlaces : Finset Place
  /-- Family of local toric metrics indexed by places. -/
  localMetric : Place → ToricLocalMetric polytope
  /-- Outside `activePlaces`, the local metric coincides with the canonical metric. -/
  canonical_outside : ∀ v ∉ activePlaces, (localMetric v).potential = polytopeSupportFn polytope

/-- An adelic toric metrized line bundle is semipositive if every local metric is semipositive. -/
def AdelicToricLineBundle.IsSemipositive {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) : Prop := ∀ v, (L.localMetric v).IsSemipositive

theorem AdelicToricLineBundle.isSemipositive_iff {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) :
    L.IsSemipositive ↔ ∀ v, (L.localMetric v).IsSemipositive := by rfl

/-- The global concave roof function
$\vartheta_{\overline{L}}(u) = \sum_{v \in S} n_v \vartheta_v(u)$. -/
noncomputable def AdelicToricLineBundle.globalRoof {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) (u : Fin n → ℝ) : ℝ :=
  ∑ v ∈ L.activePlaces, L.weight v * (L.localMetric v).localRoof u

theorem AdelicToricLineBundle.globalRoof_def {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) :
    L.globalRoof = fun u ↦ ∑ v ∈ L.activePlaces, L.weight v * (L.localMetric v).localRoof u := by
      rfl

/-- The global roof function of an adelic toric line bundle is concave on `L.polytope`. -/
theorem AdelicToricLineBundle.concaveOn_globalRoof {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) : ConcaveOn ℝ L.polytope L.globalRoof := by
  classical
  have hsum : ∀ s : Finset Place, ConcaveOn ℝ L.polytope
      (fun u ↦ ∑ v ∈ s, L.weight v * (L.localMetric v).localRoof u) := fun s ↦ by
    refine Finset.induction_on s (by simpa using concaveOn_const (0 : ℝ) L.convex_polytope) ?_
    intro a s ha ih
    have hterm : ConcaveOn ℝ L.polytope (fun u ↦ L.weight a * (L.localMetric a).localRoof u) :=
      ((L.localMetric a).concaveOn_localRoof L.isCompact_polytope L.convex_polytope).smul
        (L.weight_pos a).le
    have hadd := hterm.add ih
    rwa [show (fun u ↦ ∑ v ∈ insert a s, L.weight v * (L.localMetric v).localRoof u) =
        (fun u ↦ L.weight a * (L.localMetric a).localRoof u) +
          (fun u ↦ ∑ v ∈ s, L.weight v * (L.localMetric v).localRoof u) by
      ext u; exact Finset.sum_insert ha]
  exact hsum L.activePlaces

/-- The global roof function is uniformly bounded on `L.polytope`. -/
theorem AdelicToricLineBundle.globalRoof_bounded {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) : ∃ M : ℝ, ∀ u ∈ L.polytope, |L.globalRoof u| ≤ M := by
  choose C hC using fun v ↦ (L.localMetric v).bounded_sub_support
  refine ⟨∑ v ∈ L.activePlaces, L.weight v * C v, fun u hu ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)⟩
  rw [abs_mul, abs_of_pos (L.weight_pos v)]
  exact mul_le_mul_of_nonneg_left
    ((L.localMetric v).localRoof_bounded L.isCompact_polytope (hC v) hu) (L.weight_pos v).le

/-- Summing local roofs over any finite superset `S ⊇ L.activePlaces` yields `L.globalRoof`. -/
theorem AdelicToricLineBundle.globalRoof_eq_sum_superset {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) {S : Finset Place} (hS : L.activePlaces ⊆ S)
    {u : Fin n → ℝ} (hu : u ∈ L.polytope) :
    L.globalRoof u = ∑ v ∈ S, L.weight v * (L.localMetric v).localRoof u := by
  refine Finset.sum_subset hS fun v _ hv ↦ ?_
  have hpot : L.localMetric v = ToricLocalMetric.canonical L.polytope := by
    ext x; exact congrFun (L.canonical_outside v hv) x
  rw [hpot, ToricLocalMetric.localRoof_canonical L.isCompact_polytope hu, mul_zero]

/-- The BPS arithmetic volume
$\widehat{\mathrm{vol}}(\overline{L}) =
  (n+1)! \int_\Delta \max(\vartheta_{\overline{L}}(u), 0)\,du$. -/
@[expose] noncomputable def AdelicToricLineBundle.toricArakelovVol {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) : ℝ :=
  ((n + 1).factorial : ℝ) * ∫ u in L.polytope, max (L.globalRoof u) 0

/-- The signed/semipositive arithmetic top self-intersection
$\overline{L}^{n+1} = (n+1)! \int_\Delta \vartheta_{\overline{L}}(u)\,du$. -/
@[expose] noncomputable def AdelicToricLineBundle.toricArithHeight {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) : ℝ :=
  ((n + 1).factorial : ℝ) * ∫ u in L.polytope, L.globalRoof u

/-- The arithmetic volume is always nonnegative. -/
theorem AdelicToricLineBundle.toricArakelovVol_nonneg {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) : 0 ≤ L.toricArakelovVol :=
  mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ le_max_right _ _)

/-- When the global roof is nonnegative on `L.polytope`, `toricArakelovVol = toricArithHeight`. -/
theorem AdelicToricLineBundle.toricArakelovVol_eq_toricArithHeight_of_nonneg
    {n : ℕ} {Place : Type*} (L : AdelicToricLineBundle n Place)
    (h : ∀ u ∈ L.polytope, 0 ≤ L.globalRoof u) : L.toricArakelovVol = L.toricArithHeight := by
  unfold toricArakelovVol toricArithHeight; congr 1
  exact setIntegral_congr_fun L.isCompact_polytope.measurableSet fun u hu ↦ max_eq_left (h u hu)

/-- Monotonicity of `toricArakelovVol` in the global roof on a common polytope. -/
theorem AdelicToricLineBundle.toricArakelovVol_le_of_globalRoof_le
    {n : ℕ} {Place : Type*} (L₁ L₂ : AdelicToricLineBundle n Place)
    (hP : L₁.polytope = L₂.polytope)
    (hle : ∀ u ∈ L₁.polytope, L₁.globalRoof u ≤ L₂.globalRoof u)
    (hInt₁ : IntegrableOn (fun u ↦ max (L₁.globalRoof u) 0) L₁.polytope)
    (hInt₂ : IntegrableOn (fun u ↦ max (L₂.globalRoof u) 0) L₂.polytope) :
    L₁.toricArakelovVol ≤ L₂.toricArakelovVol := by
  unfold toricArakelovVol; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← hP] at hInt₂ ⊢
  exact setIntegral_mono_on hInt₁ hInt₂ L₁.isCompact_polytope.measurableSet fun u hu ↦
    max_le_max_right 0 (hle u hu)

/-- Zariski truncation at the adelic metric level: replacing every local metric by its
semipositive envelope preserves the global roof and arithmetic volume. -/
theorem AdelicToricLineBundle.toricArakelovVol_eq_of_concaveEnvelope
    {n : ℕ} {Place : Type*} (L₁ L₂ : AdelicToricLineBundle n Place)
    (hP : L₁.polytope = L₂.polytope) (hw : L₁.weight = L₂.weight)
    (henv : ∀ v, (L₁.localMetric v).IsSemipositiveEnvelope (L₂.localMetric v)) :
    L₁.toricArakelovVol = L₂.toricArakelovVol := by
  classical
  have hroof : ∀ u ∈ L₁.polytope, L₁.globalRoof u = L₂.globalRoof u := fun u hu ↦ by
    rw [L₁.globalRoof_eq_sum_superset (S := L₁.activePlaces ∪ L₂.activePlaces)
          Finset.subset_union_left hu,
        L₂.globalRoof_eq_sum_superset (S := L₁.activePlaces ∪ L₂.activePlaces)
          Finset.subset_union_right (hP ▸ hu), hw]
    refine Finset.sum_congr rfl fun v _ ↦ congrArg (L₂.weight v * ·) ?_
    have hbdd₂ : ∃ C : ℝ, ∀ x, |(L₂.localMetric v).potential x - polytopeSupportFn L₁.polytope x| ≤
        C := by rw [hP]; exact (L₂.localMetric v).bounded_sub_support
    let m₂' : ToricLocalMetric L₁.polytope := ⟨(L₂.localMetric v).potential, hbdd₂⟩
    exact ToricLocalMetric.localRoof_eq_of_isConcaveEnvelope (m₁ := L₁.localMetric v) (m₂ := m₂')
      L₁.isCompact_polytope (henv v) hu
  unfold toricArakelovVol; rw [← hP]
  exact congrArg _ (setIntegral_congr_fun L₁.isCompact_polytope.measurableSet
    fun u hu ↦ by rw [hroof u hu])

/-- Positive scaling `c • L` of an adelic toric metrized line bundle for `c > 0`. -/
def AdelicToricLineBundle.smul {n : ℕ} {Place : Type*} {c : ℝ} (hc : 0 < c)
    (L : AdelicToricLineBundle n Place) : AdelicToricLineBundle n Place where
  polytope := c • L.polytope
  isCompact_polytope := L.isCompact_polytope.smul c
  convex_polytope := L.convex_polytope.smul c
  nonempty_polytope := L.nonempty_polytope.smul_set
  weight := L.weight
  weight_pos := L.weight_pos
  activePlaces := L.activePlaces
  localMetric v := (L.localMetric v).smul L.isCompact_polytope L.nonempty_polytope hc
  canonical_outside v hv := by
    ext x; simp only [ToricLocalMetric.smul_potential, L.canonical_outside v hv,
      polytopeSupportFn_smul_set L.isCompact_polytope L.nonempty_polytope hc.le]

/-- Scaling of the global roof under positive dilation of the bundle. -/
theorem AdelicToricLineBundle.globalRoof_smul {n : ℕ} {Place : Type*} {c : ℝ} (hc : 0 < c)
    (L : AdelicToricLineBundle n Place) {u : Fin n → ℝ} (hu : u ∈ L.polytope) :
    (L.smul hc).globalRoof (c • u) = c * L.globalRoof u := by
  simp only [AdelicToricLineBundle.globalRoof, AdelicToricLineBundle.smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [(L.localMetric v).localRoof_smul L.isCompact_polytope L.nonempty_polytope hc hu]; ring

private theorem setIntegral_smul_homog {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔm : MeasurableSet Δ)
    {c : ℝ} (hc : 0 < c) {f g : (Fin n → ℝ) → ℝ} (hfg : ∀ u ∈ Δ, g (c • u) = c * f u) :
    ∫ u in c • Δ, g u = c ^ (n + 1) * ∫ u in Δ, f u := by
  have hchg := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure (Fin n → ℝ))) g Δ hc
  rw [Module.finrank_fin_fun ℝ, smul_eq_mul,
    show ∫ u in Δ, g (c • u) = c * ∫ u in Δ, f u by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hΔm hfg] at hchg
  have hmul := congrArg (fun t ↦ c ^ n * t) hchg.symm
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hc.ne'), one_mul] at hmul
  rw [hmul, pow_succ, mul_assoc]

/-- Degree-$(n+1)$ homogeneity of `toricArakelovVol` under positive scaling. -/
theorem AdelicToricLineBundle.toricArakelovVol_smul {n : ℕ} {Place : Type*}
    {c : ℝ} (hc : 0 < c) (L : AdelicToricLineBundle n Place) :
    (L.smul hc).toricArakelovVol = c ^ (n + 1) * L.toricArakelovVol := by
  unfold toricArakelovVol
  have hint := setIntegral_smul_homog L.isCompact_polytope.measurableSet hc
    (f := fun u ↦ max (L.globalRoof u) 0) (g := fun u ↦ max ((L.smul hc).globalRoof u) 0)
    fun u hu ↦ by rw [L.globalRoof_smul hc hu, mul_max_of_nonneg _ _ hc.le, mul_zero]
  change ((n + 1).factorial : ℝ) * ∫ u in c • L.polytope, max ((L.smul hc).globalRoof u) 0 = _
  rw [hint]; ring

/-- Degree-$(n+1)$ homogeneity of `toricArithHeight` under positive scaling. -/
theorem AdelicToricLineBundle.toricArithHeight_smul {n : ℕ} {Place : Type*}
    {c : ℝ} (hc : 0 < c) (L : AdelicToricLineBundle n Place) :
    (L.smul hc).toricArithHeight = c ^ (n + 1) * L.toricArithHeight := by
  unfold toricArithHeight
  have hint := setIntegral_smul_homog L.isCompact_polytope.measurableSet hc
    (f := L.globalRoof) (g := (L.smul hc).globalRoof) fun u hu ↦ L.globalRoof_smul hc hu
  change ((n + 1).factorial : ℝ) * ∫ u in c • L.polytope, (L.smul hc).globalRoof u = _
  rw [hint]; ring

/-! ### Section 4: Mixed Integral Formula and Toric Yuan--Siu Inequalities -/

/-- Sum (tensor product) of two adelic toric metrized line bundles with a common weight. -/
@[expose] def AdelicToricLineBundle.add {n : ℕ} {Place : Type*} [DecidableEq Place]
    (L₁ L₂ : AdelicToricLineBundle n Place) : AdelicToricLineBundle n Place where
  polytope := L₁.polytope + L₂.polytope
  isCompact_polytope := L₁.isCompact_polytope.add L₂.isCompact_polytope
  convex_polytope := L₁.convex_polytope.add L₂.convex_polytope
  nonempty_polytope := L₁.nonempty_polytope.add L₂.nonempty_polytope
  weight := L₁.weight
  weight_pos := L₁.weight_pos
  activePlaces := L₁.activePlaces ∪ L₂.activePlaces
  localMetric v :=
    (L₁.localMetric v).add L₁.isCompact_polytope L₁.nonempty_polytope
      L₂.isCompact_polytope L₂.nonempty_polytope (L₂.localMetric v)
  canonical_outside v hv := by
    rw [Finset.mem_union, not_or] at hv; ext x
    simp only [ToricLocalMetric.add_potential, L₁.canonical_outside v hv.1,
      L₂.canonical_outside v hv.2,
      polytopeSupportFn_add_set L₁.isCompact_polytope L₁.nonempty_polytope
        L₂.isCompact_polytope L₂.nonempty_polytope]

/-- Superadditivity of global roofs under bundle addition (assuming identical weights). -/
theorem AdelicToricLineBundle.globalRoof_add_le {n : ℕ} {Place : Type*} [DecidableEq Place]
    (L₁ L₂ : AdelicToricLineBundle n Place) (hw : L₁.weight = L₂.weight)
    {u₁ u₂ : Fin n → ℝ} (hu₁ : u₁ ∈ L₁.polytope) (hu₂ : u₂ ∈ L₂.polytope) :
    L₁.globalRoof u₁ + L₂.globalRoof u₂ ≤ (L₁.add L₂).globalRoof (u₁ + u₂) := by
  rw [L₁.globalRoof_eq_sum_superset (S := L₁.activePlaces ∪ L₂.activePlaces)
        Finset.subset_union_left hu₁,
      L₂.globalRoof_eq_sum_superset (S := L₁.activePlaces ∪ L₂.activePlaces)
        Finset.subset_union_right hu₂, ← hw]
  simp only [AdelicToricLineBundle.globalRoof, AdelicToricLineBundle.add, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_; rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((L₁.localMetric v).localRoof_add_le L₁.isCompact_polytope L₁.nonempty_polytope
      L₂.isCompact_polytope L₂.nonempty_polytope (L₂.localMetric v) hu₁ hu₂)
    (L₁.weight_pos v).le

private theorem isCompact_finset_sum {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → Set (Fin n → ℝ)) (hc : ∀ i ∈ I, IsCompact (P i)) : IsCompact (∑ i ∈ I, P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (hc a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))

private theorem convex_finset_sum {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → Set (Fin n → ℝ)) (hconv : ∀ i ∈ I, Convex ℝ (P i)) : Convex ℝ (∑ i ∈ I, P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact convex_singleton (0 : Fin n → ℝ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (hconv a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))

private theorem nonempty_finset_sum {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → Set (Fin n → ℝ)) (hne : ∀ i ∈ I, (P i).Nonempty) : (∑ i ∈ I, P i).Nonempty := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (hne a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))

private theorem polytopeSupportFn_finset_sum {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → Set (Fin n → ℝ))
    (hc : ∀ i ∈ I, IsCompact (P i)) (hne : ∀ i ∈ I, (P i).Nonempty) (x : Fin n → ℝ) :
    polytopeSupportFn (∑ i ∈ I, P i) x = ∑ i ∈ I, polytopeSupportFn (P i) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change polytopeSupportFn ({0} : Set (Fin n → ℝ)) x = 0; simp [polytopeSupportFn]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      polytopeSupportFn_add_set (hc a (Finset.mem_insert_self _ _))
        (hne a (Finset.mem_insert_self _ _))
        (isCompact_finset_sum s P fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (nonempty_finset_sum s P fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))]

/-- Finite Minkowski sum of a subcollection `I ⊆ Fin (n + 1)` of adelic toric line bundles. -/
def AdelicToricLineBundle.finsetSum {n : ℕ} {Place : Type*} [DecidableEq Place]
    (L : Fin (n + 1) → AdelicToricLineBundle n Place)
    (I : Finset (Fin (n + 1))) : AdelicToricLineBundle n Place where
  polytope := ∑ i ∈ I, (L i).polytope
  isCompact_polytope := isCompact_finset_sum I _ fun i _ ↦ (L i).isCompact_polytope
  convex_polytope := convex_finset_sum I _ fun i _ ↦ (L i).convex_polytope
  nonempty_polytope := nonempty_finset_sum I _ fun i _ ↦ (L i).nonempty_polytope
  weight := (L 0).weight
  weight_pos := (L 0).weight_pos
  activePlaces := I.biUnion fun i ↦ (L i).activePlaces
  localMetric v :=
    { potential := fun x ↦ ∑ i ∈ I, ((L i).localMetric v).potential x
      bounded_sub_support := by
        choose C hC using fun i ↦ ((L i).localMetric v).bounded_sub_support
        refine ⟨∑ i ∈ I, C i, fun x ↦ ?_⟩
        rw [polytopeSupportFn_finset_sum I _ (fun i _ ↦ (L i).isCompact_polytope)
          (fun i _ ↦ (L i).nonempty_polytope), ← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i x) }
  canonical_outside v hv := by
    rw [Finset.mem_biUnion, not_exists] at hv; ext x
    rw [polytopeSupportFn_finset_sum I _ (fun i _ ↦ (L i).isCompact_polytope)
      (fun i _ ↦ (L i).nonempty_polytope)]
    exact Finset.sum_congr rfl fun i hi ↦
      congrFun ((L i).canonical_outside v fun hmem ↦ hv i ⟨hi, hmem⟩) x

private theorem convex_sum_const_eq_card_smul {n : ℕ} {ι : Type*} {Δ : Set (Fin n → ℝ)}
    (hconv : Convex ℝ Δ) (I : Finset ι) (hI : I.Nonempty) : (∑ _i ∈ I, Δ) = (I.card : ℝ) • Δ := by
  classical
  induction I using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hI).elim
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    by_cases hs : s.Nonempty
    · rw [ih hs]
      have htot : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
      ext x; constructor
      · intro hx; rcases Set.mem_add.mp hx with ⟨u, hu, w, hw, rfl⟩
        rcases Set.mem_smul_set.mp hw with ⟨v, hv, rfl⟩
        refine Set.mem_smul_set.mpr ⟨(1 / ((s.card : ℝ) + 1)) • u +
            ((s.card : ℝ) / ((s.card : ℝ) + 1)) • v,
          hconv hu hv (by positivity) (by positivity) (by field_simp; ring), ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_one_div_cancel htot.ne',
          mul_div_cancel₀ _ htot.ne', one_smul]
      · intro hx; rcases Set.mem_smul_set.mp hx with ⟨u, hu, rfl⟩
        rw [add_smul, one_smul, add_comm ((s.card : ℝ) • u) u]
        exact Set.add_mem_add hu (Set.smul_mem_smul_set hu)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simp

/-- Polarized mixed arithmetic intersection of `(n + 1)` adelic toric line bundles on
`Fin n → ℝ`. -/
noncomputable def toricMixedInter {n : ℕ} {Place : Type*} [DecidableEq Place]
    (L : Fin (n + 1) → AdelicToricLineBundle n Place) : ℝ :=
  ((n + 1).factorial : ℝ)⁻¹ *
    ∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.erase ∅,
      (-1 : ℝ) ^ (n + 1 - I.card) * (AdelicToricLineBundle.finsetSum L I).toricArithHeight

private def fwdDiff (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x + 1) - f x

private theorem fwdDiff_iter_eq_sum (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (fwdDiff^[m] f) x =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * f (x + k) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (x + 1), ih x]
    have h1 : ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * f (x + 1 + k) =
        (∑ j ∈ Finset.Ico 1 (m + 1),
          (-1 : ℝ) ^ (m + 1 - j) * (m.choose (j - 1) : ℝ) * f (x + j)) + f (x + (m + 1 : ℕ)) := by
      have hsh : ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * f (x + 1 + k) =
          ∑ j ∈ Finset.Ico 1 (m + 2),
            (-1 : ℝ) ^ (m + 1 - j) * (m.choose (j - 1) : ℝ) * f (x + j) :=
        Finset.sum_nbij (· + 1)
          (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_coe] at hj
                         exact ⟨j - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩)
          (fun k _ ↦ by
            have ha : m + 1 - (k + 1) = m - k := by omega
            have hb : k + 1 - 1 = k := by omega
            rw [ha, hb, Nat.cast_add, Nat.cast_one]; ring_nf)
      rw [hsh, Finset.sum_Ico_succ_top (by omega)]; simp
    have h2 : ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * f (x + k) =
        (-1 : ℝ) ^ m * f x +
          ∑ j ∈ Finset.Ico 1 (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f (x + j) := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]; simp
    have hR : ∑ k ∈ Finset.range (m + 2),
          (-1 : ℝ) ^ (m + 1 - k) * ((m + 1).choose k : ℝ) * f (x + k) =
        (-1 : ℝ) ^ (m + 1) * f x +
          (∑ j ∈ Finset.Ico 1 (m + 1),
            (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) * f (x + j)) +
          f (x + (m + 1 : ℕ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]; simp [add_assoc]
    have hmid :
        (∑ j ∈ Finset.Ico 1 (m + 1), (-1 : ℝ) ^ (m + 1 - j) * (m.choose (j - 1) : ℝ) * f (x + j)) -
        (∑ j ∈ Finset.Ico 1 (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f (x + j)) =
        ∑ j ∈ Finset.Ico 1 (m + 1),
          (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) * f (x + j) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have ha : m + 1 - (r + 1) = m - r := by omega
      have hb : m - r = (m - (r + 1)) + 1 := by omega
      have hc : ((m + 1).choose (r + 1) : ℝ) = (m.choose r : ℝ) + (m.choose (r + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ m r
      rw [ha, Nat.succ_sub_one, hc, hb, pow_succ]; ring
    have hpow : (-1 : ℝ) ^ (m + 1) * f x = -((-1 : ℝ) ^ m * f x) := by rw [pow_succ]; ring
    rw [h1, h2, hR]; linarith

private theorem fwdDiff_linear_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → ℝ → ℝ) (m : ℕ) :
    fwdDiff^[m] (fun x ↦ ∑ i ∈ s, c i * g i x) = fun x ↦ ∑ i ∈ s, c i * (fwdDiff^[m] (g i)) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]; ext x
    simp only [fwdDiff, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Function.iterate_succ_apply']; rfl

private theorem fwdDiff_iter_pow (m : ℕ) :
    (∀ j < m, fwdDiff^[m] (fun x : ℝ ↦ x ^ j) = fun _ ↦ 0) ∧
      fwdDiff^[m] (fun x : ℝ ↦ x ^ m) = fun _ ↦ (m.factorial : ℝ) := by
  induction m with
  | zero => exact ⟨fun j hj ↦ (Nat.not_lt_zero j hj).elim, by ext x; simp⟩
  | succ m ih =>
    have hstep : ∀ j, fwdDiff (fun x : ℝ ↦ x ^ j) =
        fun x ↦ ∑ i ∈ Finset.range j, (j.choose i : ℝ) * x ^ i := fun j ↦ by
      ext x; rw [fwdDiff, add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hstep j, fwdDiff_linear_sum]; ext x
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [ih.1 i (by omega), mul_zero]
    · rw [Function.iterate_succ_apply, hstep (m + 1), fwdDiff_linear_sum]; ext x
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [ih.1 i hi, mul_zero]),
        zero_add, ih.2, Nat.choose_succ_self_right, Nat.factorial_succ, Nat.cast_mul]

private theorem powerset_alternating_pow_sum (m : ℕ) (hm : 0 < m) :
    ∑ I ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
      (-1 : ℝ) ^ (m - I.card) * (I.card : ℝ) ^ m = (m.factorial : ℝ) := by
  rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset _)]
  simp only [Finset.card_empty, Nat.cast_zero, zero_pow hm.ne', mul_zero, sub_zero]
  have hunion : (Finset.range (m + 1)).biUnion
      (fun k ↦ (Finset.univ : Finset (Fin m)).powersetCard k) =
      (Finset.univ : Finset (Fin m)).powerset := by
    ext I; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨I.card, Nat.lt_succ_of_le (by simpa using I.card_le_univ),
      rfl⟩⟩
  rw [← hunion, Finset.sum_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun I hIa hIb ↦
    hab ((Finset.mem_powersetCard.mp hIa).2.symm.trans (Finset.mem_powersetCard.mp hIb).2))]
  have hgroup : ∑ k ∈ Finset.range (m + 1), ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (-1 : ℝ) ^ (m - I.card) * (I.card : ℝ) ^ m =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * (k : ℝ) ^ m := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2]),
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hgroup]; have heval := congrFun (fwdDiff_iter_pow m).2 0
  rw [fwdDiff_iter_eq_sum] at heval; simpa using heval

/-- Diagonal recovery identity: the polarized mixed arithmetic intersection of `(n + 1)` copies
of a single bundle `L` equals `L.toricArithHeight`. -/
theorem toricMixedInter_diag {n : ℕ} {Place : Type*} [DecidableEq Place]
    (L : AdelicToricLineBundle n Place) :
    toricMixedInter (fun _ ↦ L) = L.toricArithHeight := by
  unfold toricMixedInter
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.erase ∅,
      (AdelicToricLineBundle.finsetSum (fun _ ↦ L) I).toricArithHeight =
        (I.card : ℝ) ^ (n + 1) * L.toricArithHeight := fun I hI ↦ by
    have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hI)
    have ⟨i₀, hi₀⟩ := hIne
    have hc : (0 : ℝ) < I.card := Nat.cast_pos.mpr hIne.card_pos
    have hact : (AdelicToricLineBundle.finsetSum (fun _ ↦ L) I).activePlaces = L.activePlaces := by
      change (I.biUnion fun _ ↦ L.activePlaces) = L.activePlaces
      ext v; simp only [Finset.mem_biUnion]; exact ⟨fun ⟨_, _, hv⟩ ↦ hv, fun hv ↦ ⟨i₀, hi₀, hv⟩⟩
    have hht : (AdelicToricLineBundle.finsetSum (fun _ ↦ L) I).toricArithHeight =
        (L.smul hc).toricArithHeight := by
      unfold AdelicToricLineBundle.toricArithHeight
      rw [show (AdelicToricLineBundle.finsetSum (fun _ ↦ L) I).polytope = (L.smul hc).polytope from
        convex_sum_const_eq_card_smul L.convex_polytope I hIne]
      refine congrArg _ (setIntegral_congr_fun (L.smul hc).isCompact_polytope.measurableSet
        fun u _ ↦ ?_)
      simp only [AdelicToricLineBundle.globalRoof, hact]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change L.weight v * sInf (Set.range fun x ↦ u ⬝ᵥ x -
        ∑ _i ∈ I, (L.localMetric v).potential x) =
        L.weight v * sInf (Set.range fun x ↦ u ⬝ᵥ x - (I.card : ℝ) * (L.localMetric v).potential x)
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hht, L.toricArithHeight_smul hc]
  rw [Finset.sum_congr rfl (fun I hI ↦ by rw [hterm I hI, ← mul_assoc]), ← Finset.sum_mul,
    powerset_alternating_pow_sum (n + 1) (Nat.succ_pos n), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

/-- Same-polytope mixed roof integral for `n + 1` roof functions on a fixed polytope `Δ`. -/
noncomputable def samePolytopeMixedIntegral {n : ℕ} (Δ : Set (Fin n → ℝ))
    (ϑ : Fin (n + 1) → (Fin n → ℝ) → ℝ) : ℝ :=
  (n.factorial : ℝ) * ∑ i : Fin (n + 1), ∫ u in Δ, ϑ i u

/-- Diagonal agreement for `samePolytopeMixedIntegral`. -/
theorem samePolytopeMixedIntegral_diag {n : ℕ} (Δ : Set (Fin n → ℝ)) (ϑ : (Fin n → ℝ) → ℝ) :
    samePolytopeMixedIntegral Δ (fun _ ↦ ϑ) = ((n + 1).factorial : ℝ) * ∫ u in Δ, ϑ u := by
  unfold samePolytopeMixedIntegral
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1; rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- Permutation symmetry of `samePolytopeMixedIntegral`. -/
theorem samePolytopeMixedIntegral_perm {n : ℕ} (Δ : Set (Fin n → ℝ))
    (ϑ : Fin (n + 1) → (Fin n → ℝ) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) :
    samePolytopeMixedIntegral Δ (ϑ ∘ σ) = samePolytopeMixedIntegral Δ ϑ := by
  unfold samePolytopeMixedIntegral
  exact congrArg _ (Equiv.sum_comp σ (fun i ↦ ∫ u in Δ, ϑ i u))

/-- Additivity of `samePolytopeMixedIntegral` in any single argument `k`. -/
theorem samePolytopeMixedIntegral_update_add {n : ℕ} (Δ : Set (Fin n → ℝ))
    (ϑ : Fin (n + 1) → (Fin n → ℝ) → ℝ) (k : Fin (n + 1)) (f g : (Fin n → ℝ) → ℝ)
    (hf : IntegrableOn f Δ) (hg : IntegrableOn g Δ) :
    samePolytopeMixedIntegral Δ (Function.update ϑ k (fun u ↦ f u + g u)) =
      samePolytopeMixedIntegral Δ (Function.update ϑ k f) +
        (n.factorial : ℝ) * ∫ u in Δ, g u := by
  unfold samePolytopeMixedIntegral
  rw [← mul_add]; congr 1
  have herase :
      ∑ i ∈ Finset.univ.erase k, ∫ u in Δ, Function.update ϑ k (fun u ↦ f u + g u) i u =
        ∑ i ∈ Finset.univ.erase k, ∫ u in Δ, Function.update ϑ k f i u :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [← Finset.add_sum_erase Finset.univ
        (fun i ↦ ∫ u in Δ, Function.update ϑ k (fun u ↦ f u + g u) i u) (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ
        (fun i ↦ ∫ u in Δ, Function.update ϑ k f i u) (Finset.mem_univ k),
      herase, Function.update_self, Function.update_self, integral_add hf hg]
  ring

/-- Scalar homogeneity of `samePolytopeMixedIntegral`. -/
theorem samePolytopeMixedIntegral_smul {n : ℕ} (Δ : Set (Fin n → ℝ)) (c : ℝ)
    (ϑ : Fin (n + 1) → (Fin n → ℝ) → ℝ) :
    samePolytopeMixedIntegral Δ (fun i u ↦ c * ϑ i u) =
      c * samePolytopeMixedIntegral Δ ϑ := by
  unfold samePolytopeMixedIntegral
  simp only [integral_const_mul, ← Finset.mul_sum]; ring

/-- Toric Yuan--Siu inequality on a common polytope `Δ` in arbitrary dimension `n`. -/
theorem toric_yuan_siu_same_polytope {n : ℕ} {Δ : Set (Fin n → ℝ)} (hΔc : IsCompact Δ)
    {ϑ₁ ϑ₂ : (Fin n → ℝ) → ℝ}
    (h₁ : IntegrableOn ϑ₁ Δ) (h₂ : IntegrableOn ϑ₂ Δ) :
    ((n + 1).factorial : ℝ) * (∫ u in Δ, ϑ₁ u) -
        ((n + 1).factorial : ℝ) * (∫ u in Δ, ϑ₂ u) ≤
      ((n + 1).factorial : ℝ) * ∫ u in Δ, max (ϑ₁ u - ϑ₂ u) 0 := by
  rw [← mul_sub, ← integral_sub h₁ h₂]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hzero : IntegrableOn (fun _ : Fin n → ℝ ↦ (0 : ℝ)) Δ :=
    integrableOn_const (hs := hΔc.measure_lt_top.ne)
  exact integral_mono (h₁.sub h₂) ((h₁.sub h₂).sup hzero) fun u ↦ le_max_left _ _

/-! #### Explicit 1D Toric Yuan--Siu Inequality on `ℙ¹_ℤ` -/

/-- The closed interval `[0, a]` embedded in `Fin 1 → ℝ`. -/
@[expose] def intervalPolytope (a : ℝ) : Set (Fin 1 → ℝ) :=
  {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (0 : ℝ) a}

private theorem isCompact_intervalPolytope (a : ℝ) : IsCompact (intervalPolytope a) :=
  (Homeomorph.funUnique (Fin 1) ℝ).isClosedEmbedding.isCompact_preimage isCompact_Icc

private theorem convex_intervalPolytope (a : ℝ) : Convex ℝ (intervalPolytope a) :=
  fun _ hu _ hv _ _ hc hd hcd ↦ convex_Icc 0 a hu hv hc hd hcd

private theorem nonempty_intervalPolytope {a : ℝ} (ha : 0 ≤ a) :
    (intervalPolytope a).Nonempty := ⟨0, by simp [intervalPolytope, ha]⟩

private theorem intervalPolytope_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    intervalPolytope a + intervalPolytope b = intervalPolytope (a + b) := by
  ext u; simp only [intervalPolytope, Set.mem_add, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, h⟩ ↦ ?_, fun ⟨hu0, huab⟩ ↦ ?_⟩
  · rw [← h, Pi.add_apply]; exact ⟨by linarith, by linarith⟩
  · by_cases hle : u 0 ≤ a
    · exact ⟨u, ⟨hu0, hle⟩, 0, ⟨le_rfl, hb⟩, by simp⟩
    · exact ⟨fun _ ↦ a, ⟨ha, le_rfl⟩, fun _ ↦ u 0 - a, ⟨by linarith, by linarith⟩,
        by ext i; rw [Fin.eq_zero i]; simp⟩

private theorem setIntegral_intervalPolytope (a : ℝ) (f : (Fin 1 → ℝ) → ℝ) :
    ∫ u in intervalPolytope a, f u = ∫ t in Set.Icc (0 : ℝ) a, f (fun _ ↦ t) := by
  rw [← (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (fun t ↦ f (fun _ ↦ t))
    (Set.Icc (0 : ℝ) a)]
  refine setIntegral_congr_fun (isCompact_intervalPolytope a).measurableSet fun u _ ↦ ?_
  change f u = f (fun _ ↦ u 0); congr 1; ext i; rw [Fin.eq_zero i]

private theorem setIntegral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Icc a b, f t = ∫ t in a..b, f t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
/-- Polarization identity for 1D toric mixed intersections (`2 * (A · B) = (A + B)² - A² - B²`). -/
theorem toricMixedInter_fin2 {Place : Type*} [DecidableEq Place]
    (A B : AdelicToricLineBundle 1 Place) (hw : A.weight = B.weight) :
    2 * toricMixedInter ![A, B] =
      (A.add B).toricArithHeight - A.toricArithHeight - B.toricArithHeight := by
  unfold toricMixedInter
  rw [show ((Finset.univ : Finset (Fin 2)).powerset.erase ∅) =
      {{(0 : Fin 2)}, {(1 : Fin 2)}, {(0 : Fin 2), (1 : Fin 2)}} by decide,
    Finset.sum_insert (by decide : ({(0 : Fin 2)} : Finset (Fin 2)) ∉
      ({{(1 : Fin 2)}, {(0 : Fin 2), (1 : Fin 2)}} : Finset (Finset (Fin 2)))),
    Finset.sum_insert (by decide : ({(1 : Fin 2)} : Finset (Fin 2)) ∉
      ({{(0 : Fin 2), (1 : Fin 2)}} : Finset (Finset (Fin 2)))),
    Finset.sum_singleton]
  have hA : (AdelicToricLineBundle.finsetSum ![A, B] {0}).toricArithHeight =
      A.toricArithHeight := by
    unfold AdelicToricLineBundle.toricArithHeight AdelicToricLineBundle.finsetSum
      AdelicToricLineBundle.globalRoof
    simp only [Finset.sum_singleton, Finset.singleton_biUnion, Matrix.cons_val_zero]; congr 1
  have hB : (AdelicToricLineBundle.finsetSum ![A, B] {1}).toricArithHeight =
      B.toricArithHeight := by
    unfold AdelicToricLineBundle.toricArithHeight AdelicToricLineBundle.finsetSum
      AdelicToricLineBundle.globalRoof
    simp only [Finset.sum_singleton, Finset.singleton_biUnion, Matrix.cons_val_zero,
      Matrix.cons_val_one, hw]; congr 1
  have hAB : (AdelicToricLineBundle.finsetSum ![A, B] {0, 1}).toricArithHeight =
      (A.add B).toricArithHeight := by
    unfold AdelicToricLineBundle.toricArithHeight AdelicToricLineBundle.finsetSum
      AdelicToricLineBundle.add AdelicToricLineBundle.globalRoof
    simp only [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.biUnion_insert,
      Finset.singleton_biUnion, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrArg _ (setIntegral_congr_fun
      (A.isCompact_polytope.add B.isCompact_polytope).measurableSet
      fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl)
  rw [show ({(0 : Fin 2)} : Finset (Fin 2)).card = 1 by decide,
    show ({(1 : Fin 2)} : Finset (Fin 2)).card = 1 by decide,
    show ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)).card = 2 by decide,
    hA, hB, hAB]; norm_num; ring

private theorem concaveOn_diff_antitone {a b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc 0 a) f) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc 0 (a - b)) (hu₂ : u₂ ∈ Set.Icc 0 (a - b)) (hle : u₁ ≤ u₂) :
    f (u₂ + b) - f u₂ ≤ f (u₁ + b) - f u₁ := by
  by_cases hd : u₂ + b - u₁ = 0
  · rw [show u₁ = u₂ by linarith]
  · have hdpos : 0 < u₂ + b - u₁ := lt_of_le_of_ne (by linarith) (Ne.symm hd)
    have hα : 0 ≤ (u₂ - u₁) / (u₂ + b - u₁) := div_nonneg (by linarith) hdpos.le
    have hβ : 0 ≤ b / (u₂ + b - u₁) := div_nonneg hb hdpos.le
    have hone : (u₂ - u₁) / (u₂ + b - u₁) + b / (u₂ + b - u₁) = 1 := by field_simp; ring
    have hc1 := hf.2 (⟨hu₁.1, by linarith [hu₁.2]⟩ : u₁ ∈ Set.Icc 0 a)
      (⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩ : u₂ + b ∈ Set.Icc 0 a) hα hβ hone
    have hc2 := hf.2 (⟨hu₁.1, by linarith [hu₁.2]⟩ : u₁ ∈ Set.Icc 0 a)
      (⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩ : u₂ + b ∈ Set.Icc 0 a) hβ hα (by linarith)
    simp only [smul_eq_mul] at hc1 hc2
    rw [show (u₂ - u₁) / (u₂ + b - u₁) * u₁ + b / (u₂ + b - u₁) * (u₂ + b) = u₁ + b by
      field_simp; ring] at hc1
    rw [show b / (u₂ + b - u₁) * u₁ + (u₂ - u₁) / (u₂ + b - u₁) * (u₂ + b) = u₂ by
      field_simp; ring] at hc2
    have hsum : (1 : ℝ) * (f u₁ + f (u₂ + b)) ≤ f (u₁ + b) + f u₂ := by rw [← hone]; linarith
    linarith

private theorem concaveOn_Icc_min_endpoint {a b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc 0 a) f) {u v : ℝ}
    (hu : u ∈ Set.Icc 0 (a - b)) (hv : v ∈ Set.Icc 0 b) :
    min (f u) (f (u + b)) ≤ f (u + v) := by
  by_cases hb0 : b = 0
  · subst hb0; rw [le_antisymm hv.2 hv.1]; simp
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hα : 0 ≤ (b - v) / b := div_nonneg (by linarith [hv.2]) hbpos.le
    have hβ : 0 ≤ v / b := div_nonneg hv.1 hbpos.le
    have hcomb := hf.2 (⟨hu.1, by linarith [hu.2]⟩ : u ∈ Set.Icc 0 a)
      (⟨by linarith [hu.1], by linarith [hu.2]⟩ : u + b ∈ Set.Icc 0 a) hα hβ (by field_simp; ring)
    simp only [smul_eq_mul] at hcomb
    rw [show (b - v) / b * u + v / b * (u + b) = u + v by field_simp; ring] at hcomb
    linarith [mul_le_mul_of_nonneg_left (min_le_left (f u) (f (u + b))) hα,
      mul_le_mul_of_nonneg_left (min_le_right (f u) (f (u + b))) hβ,
      (by field_simp; ring : (b - v) / b * min (f u) (f (u + b)) +
        v / b * min (f u) (f (u + b)) = min (f u) (f (u + b)))]

private theorem integral_Icc_min_shift_ge {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 a)) (hf_conc : ConcaveOn ℝ (Set.Icc 0 a) f)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc 0 a, f t ≤ M) :
    (∫ t in (0 : ℝ)..a, f t) - b * M ≤ ∫ u in (0 : ℝ)..(a - b), min (f u) (f (u + b)) := by
  classical
  have hsub : 0 ≤ a - b := sub_nonneg.mpr hba
  let S : Set ℝ := {u ∈ Set.Icc 0 (a - b) | f u ≤ f (u + b)}
  let u₀ : ℝ := if S.Nonempty then sSup S else 0
  have hSbdd : BddAbove S := ⟨a - b, fun _ hx ↦ hx.1.2⟩
  have hu₀_mem : u₀ ∈ Set.Icc 0 (a - b) := by
    dsimp only [u₀]; split_ifs with hne
    · exact ⟨hne.some_mem.1.1.trans (le_csSup hSbdd hne.some_mem), csSup_le hne fun _ hx ↦ hx.1.2⟩
    · exact ⟨le_rfl, hsub⟩
  have hleft : ∀ u ∈ Set.Ico 0 u₀, min (f u) (f (u + b)) = f u := fun u hu ↦ by
    have hne : S.Nonempty := by
      by_contra h; have heq : u₀ = 0 := by dsimp only [u₀]; split_ifs; rfl
      rw [heq] at hu; linarith [hu.1, hu.2]
    have heq : u₀ = sSup S := by dsimp only [u₀]; split_ifs; rfl
    rw [heq] at hu; obtain ⟨w, hwS, huw⟩ := exists_lt_of_lt_csSup hne hu.2
    exact min_eq_left (by linarith [hwS.2,
      concaveOn_diff_antitone hb hf_conc ⟨hu.1, hu.2.le.trans (heq ▸ hu₀_mem.2)⟩ hwS.1 huw.le])
  have hright : ∀ u ∈ Set.Ioc u₀ (a - b), min (f u) (f (u + b)) = f (u + b) := fun u hu ↦ by
    have hnot : u ∉ S := fun huS ↦ by
      have hne : S.Nonempty := ⟨u, huS⟩
      have heq : u₀ = sSup S := by dsimp only [u₀]; split_ifs; rfl
      linarith [hu.1, heq.symm ▸ le_csSup hSbdd huS]
    exact min_eq_right (le_of_lt <| not_le.mp fun hge ↦
      hnot ⟨⟨hu₀_mem.1.trans hu.1.le, hu.2⟩, hge⟩)
  have hf_int : ∀ x y, 0 ≤ x → x ≤ y → y ≤ a → IntervalIntegrable f volume x y :=
    fun x y hx hxy hy ↦
      (hf_cont.mono (Set.uIcc_subset_Icc ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩)).intervalIntegrable
  have hmin_cont : ContinuousOn (fun u ↦ min (f u) (f (u + b))) (Set.Icc 0 (a - b)) :=
    (hf_cont.mono (Set.Icc_subset_Icc_right (by linarith))).inf
      (hf_cont.comp (by fun_prop : Continuous fun u : ℝ ↦ u + b).continuousOn
        fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hsplit_min := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hmin_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, hsub⟩ hu₀_mem)).intervalIntegrable
    (hmin_cont.mono (Set.uIcc_subset_Icc hu₀_mem ⟨hsub, le_rfl⟩)).intervalIntegrable).symm
  have hL : ∫ u in (0 : ℝ)..u₀, min (f u) (f (u + b)) = ∫ u in (0 : ℝ)..u₀, f u := by
    rw [intervalIntegral.integral_of_le hu₀_mem.1, intervalIntegral.integral_of_le hu₀_mem.1,
      ← MeasureTheory.integral_Ico_eq_integral_Ioc, ← MeasureTheory.integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico hleft
  have hR : ∫ u in u₀..(a - b), min (f u) (f (u + b)) = ∫ t in (u₀ + b)..a, f t := by
    rw [intervalIntegral.integral_of_le hu₀_mem.2, setIntegral_congr_fun measurableSet_Ioc hright,
      ← intervalIntegral.integral_of_le hu₀_mem.2,
      intervalIntegral.integral_comp_add_right f b, sub_add_cancel]
  have hpart : ∫ t in (0 : ℝ)..a, f t =
      (∫ t in (0 : ℝ)..u₀, f t) + (∫ t in u₀..(u₀ + b), f t) + ∫ t in (u₀ + b)..a, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hf_int 0 u₀ le_rfl hu₀_mem.1 (by linarith [hu₀_mem.2]))
          (hf_int u₀ (u₀ + b) hu₀_mem.1 (by linarith) (by linarith [hu₀_mem.2])),
        intervalIntegral.integral_add_adjacent_intervals
          (hf_int 0 (u₀ + b) le_rfl (by linarith [hu₀_mem.1]) (by linarith [hu₀_mem.2]))
          (hf_int (u₀ + b) a (by linarith [hu₀_mem.1]) (by linarith [hu₀_mem.2]) le_rfl)]
  have hmid : ∫ t in u₀..(u₀ + b), f t ≤ b * M := by
    have hle := intervalIntegral.integral_mono_on (by linarith)
      (hf_int u₀ (u₀ + b) hu₀_mem.1 (by linarith) (by linarith [hu₀_mem.2]))
      intervalIntegrable_const
      fun t ht ↦ hM t ⟨hu₀_mem.1.trans ht.1, ht.2.trans (by linarith [hu₀_mem.2])⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  linarith

/-- Explicit 1D toric Yuan--Siu inequality on $\mathbb{P}^1_{\mathbb{Z}}$ for an arbitrary
continuous concave roof on `[0, a]` and a constant nonnegative roof `hB` on `[0, b]`
(with `0 ≤ b ≤ a`). -/
theorem toric_yuan_siu_p1_concave {Place : Type*} [DecidableEq Place]
    {a b hB : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hhB : 0 ≤ hB)
    (A B : AdelicToricLineBundle 1 Place)
    (hPA : A.polytope = intervalPolytope a) (hPB : B.polytope = intervalPolytope b)
    (hwt : A.weight = B.weight)
    (hA_cont : ContinuousOn (fun t : ℝ ↦ A.globalRoof (fun _ ↦ t)) (Set.Icc 0 a))
    (hB_const : ∀ u ∈ B.polytope, B.globalRoof u = hB)
    (hAB_int : IntegrableOn (A.add B).globalRoof (A.add B).polytope) :
    let ϑSub : (Fin 1 → ℝ) → ℝ :=
      fun u ↦ sInf ((fun v : ℝ ↦ A.globalRoof (fun _ ↦ u 0 + v) - hB) '' Set.Icc 0 b)
    A.toricArithHeight - 2 * toricMixedInter ![A, B] ≤
      ((1 + 1).factorial : ℝ) * ∫ u in intervalPolytope (a - b), max (ϑSub u) 0 := by
  intro ϑSub
  have ha : 0 ≤ a := hb.trans hba; have hsub : 0 ≤ a - b := sub_nonneg.mpr hba
  let f : ℝ → ℝ := fun t ↦ A.globalRoof (fun _ ↦ t)
  have hf_conc : ConcaveOn ℝ (Set.Icc 0 a) f := ⟨convex_Icc 0 a, fun x hx y hy c d hc hd hcd ↦ by
    have h := A.concaveOn_globalRoof.2 (by rw [hPA]; exact hx : (fun _ ↦ x) ∈ A.polytope)
      (by rw [hPA]; exact hy : (fun _ ↦ y) ∈ A.polytope) hc hd hcd
    rwa [show c • (fun _ : Fin 1 ↦ x) + d • (fun _ : Fin 1 ↦ y) = fun _ ↦ c • x + d • y by
      ext _; simp] at h⟩
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ha) hA_cont
  have hA_ht : A.toricArithHeight = 2 * ∫ t in (0 : ℝ)..a, f t := by
    unfold AdelicToricLineBundle.toricArithHeight
    rw [hPA, setIntegral_intervalPolytope, setIntegral_Icc_eq_interval ha]; norm_num; rfl
  have hB_ht : B.toricArithHeight = 2 * (b * hB) := by
    unfold AdelicToricLineBundle.toricArithHeight
    rw [hPB, setIntegral_intervalPolytope,
      setIntegral_congr_fun measurableSet_Icc (fun t ht ↦ hB_const _ (hPB.symm ▸ ht)),
      setIntegral_Icc_eq_interval hb, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hPAB : (A.add B).polytope = intervalPolytope (a + b) := by
    change A.polytope + B.polytope = _; rw [hPA, hPB, intervalPolytope_add ha hb]
  let g : ℝ → ℝ := fun w ↦ (A.add B).globalRoof (fun _ ↦ w)
  have hg_int : IntegrableOn g (Set.Icc 0 (a + b)) := by
    refine ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integrableOn_comp_preimage
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (s := Set.Icc 0 (a + b))
      (f := g)).mp ((hPAB ▸ hAB_int).congr_fun (fun u _ ↦ ?_)
        (isCompact_intervalPolytope (a + b)).measurableSet)
    have hu : (fun _ : Fin 1 ↦ u 0) = u := by ext i; rw [Fin.eq_zero i]
    change (A.add B).globalRoof u = (A.add B).globalRoof (fun _ ↦ u 0); rw [hu]
  have hAB_ht : (A.add B).toricArithHeight = 2 * ∫ w in (0 : ℝ)..(a + b), g w := by
    unfold AdelicToricLineBundle.toricArithHeight
    rw [hPAB, setIntegral_intervalPolytope,
      setIntegral_Icc_eq_interval (by linarith)]; norm_num; rfl
  have hg_ii : ∀ x y, 0 ≤ x → x ≤ y → y ≤ a + b → IntervalIntegrable g volume x y :=
    fun x y hx hxy hy ↦ ⟨hg_int.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hx hy)),
      by simp [Set.Ioc_eq_empty_of_le hxy]⟩
  have hf_ii : ∀ x y, 0 ≤ x → x ≤ y → y ≤ a → IntervalIntegrable f volume x y :=
    fun x y hx hxy hy ↦
      (hA_cont.mono (Set.uIcc_subset_Icc ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩)).intervalIntegrable
  have hI1 : (∫ w in (0 : ℝ)..u₀, f w) + u₀ * hB ≤ ∫ w in (0 : ℝ)..u₀, g w := by
    have hle := intervalIntegral.integral_mono_on hu₀.1
      ((hf_ii 0 u₀ le_rfl hu₀.1 hu₀.2).add intervalIntegrable_const)
      (hg_ii 0 u₀ le_rfl hu₀.1 (by linarith [hu₀.2])) fun w hw ↦ by
        have h := A.globalRoof_add_le B hwt (u₁ := fun _ ↦ w) (u₂ := 0)
          (hPA.symm ▸ ⟨hw.1, hw.2.trans hu₀.2⟩) (hPB.symm ▸ ⟨le_rfl, hb⟩)
        rwa [add_zero, hB_const 0 (hPB.symm ▸ ⟨le_rfl, hb⟩)] at h
    rw [intervalIntegral.integral_add (hf_ii 0 u₀ le_rfl hu₀.1 hu₀.2) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle; exact hle
  have hI2 : b * (f u₀ + hB) ≤ ∫ w in u₀..(u₀ + b), g w := by
    have hle := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hg_ii u₀ (u₀ + b) hu₀.1 (by linarith) (by linarith [hu₀.2])) fun w hw ↦ by
        have h := A.globalRoof_add_le B hwt (u₁ := fun _ ↦ u₀) (u₂ := fun _ ↦ w - u₀)
          (hPA.symm ▸ hu₀) (hPB.symm ▸ ⟨by linarith [hw.1], by linarith [hw.2]⟩)
        rwa [show (fun _ : Fin 1 ↦ u₀) + (fun _ : Fin 1 ↦ w - u₀) = fun _ ↦ w by ext _; simp,
          hB_const _ (hPB.symm ▸ ⟨by linarith [hw.1], by linarith [hw.2]⟩)] at h
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hI3 : (∫ t in u₀..a, f t) + (a - u₀) * hB ≤ ∫ w in (u₀ + b)..(a + b), g w := by
    have hfs : IntervalIntegrable (fun w ↦ f (w - b)) volume (u₀ + b) (a + b) :=
      ((hA_cont.comp (by fun_prop : Continuous fun w : ℝ ↦ w - b).continuousOn
        (s := Set.Icc (u₀ + b) (a +
          b)) fun w hw ↦ ⟨by linarith [hw.1, hu₀.1], by linarith [hw.2]⟩).mono
          (by rw [Set.uIcc_of_le (by linarith [hu₀.2])])).intervalIntegrable
    have hle := intervalIntegral.integral_mono_on (by linarith [hu₀.2])
      (hfs.add intervalIntegrable_const)
      (hg_ii (u₀ + b) (a + b) (by linarith [hu₀.1]) (by linarith [hu₀.2]) le_rfl) fun w hw ↦ by
        have h := A.globalRoof_add_le B hwt (u₁ := fun _ ↦ w - b) (u₂ := fun _ ↦ b)
          (hPA.symm ▸ ⟨by linarith [hw.1, hu₀.1], by linarith [hw.2]⟩) (hPB.symm ▸ ⟨hb, le_rfl⟩)
        rwa [show (fun _ : Fin 1 ↦ w - b) + (fun _ : Fin 1 ↦ b) = fun _ ↦ w by ext _; simp,
          hB_const _ (hPB.symm ▸ ⟨hb, le_rfl⟩)] at h
    rw [intervalIntegral.integral_add hfs intervalIntegrable_const,
      intervalIntegral.integral_comp_sub_right f b, add_sub_cancel_right, add_sub_cancel_right,
      intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hsplit_g : ∫ w in (0 : ℝ)..(a + b), g w =
      (∫ w in (0 : ℝ)..u₀, g w) + (∫ w in u₀..(u₀ + b), g w) + ∫ w in (u₀ + b)..(a + b), g w := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hg_ii 0 u₀ le_rfl hu₀.1 (by linarith [hu₀.2]))
          (hg_ii u₀ (u₀ + b) hu₀.1 (by linarith) (by linarith [hu₀.2])),
        intervalIntegral.integral_add_adjacent_intervals
          (hg_ii 0 (u₀ + b) le_rfl (by linarith [hu₀.1]) (by linarith [hu₀.2]))
          (hg_ii (u₀ + b) (a + b) (by linarith [hu₀.1]) (by linarith [hu₀.2]) le_rfl)]
  have hsplit_f := (intervalIntegral.integral_add_adjacent_intervals
    (hf_ii 0 u₀ le_rfl hu₀.1 hu₀.2) (hf_ii u₀ a hu₀.1 hu₀.2 le_rfl)).symm
  have hϑSub_cont : ContinuousOn (fun u : ℝ ↦ ϑSub (fun _ ↦ u)) (Set.Icc 0 (a - b)) := by
    rw [Metric.continuousOn_iff]; intro u hu ε hε
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hA_cont) ε hε
    refine ⟨δ, hδ, fun y hy huy ↦ ?_⟩
    have hbdd : ∀ z ∈ Set.Icc 0 (a - b), BddBelow ((fun w : ℝ ↦ f (z + w) - hB) '' Set.Icc 0 b) :=
      fun z hz ↦ ⟨min (f z) (f (z + b)) - hB, by
        rintro _ ⟨w, hw,
          rfl⟩; exact sub_le_sub_right (concaveOn_Icc_min_endpoint hb hf_conc hz hw) hB⟩
    have hatt : ∀ z ∈ Set.Icc 0 (a - b), ∃ v ∈ Set.Icc 0 b, f (z + v) - hB = ϑSub (fun _ ↦ z) :=
      fun z hz ↦ by
        obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hb)
          ((hA_cont.comp (by fun_prop : Continuous fun w : ℝ ↦ z + w).continuousOn
            (s := Set.Icc 0 b) fun w hw ↦ ⟨by linarith [hz.1, hw.1], by linarith [hz.2, hw.2]⟩).sub
            continuousOn_const)
        have hl : IsLeast ((fun w : ℝ ↦ f (z + w) - hB) '' Set.Icc 0 b) (f (z + v) - hB) :=
          ⟨⟨v, hv, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hmin hw⟩
        exact ⟨v, hv, hl.csInf_eq.symm⟩
    obtain ⟨vu, hvu, hvu_eq⟩ := hatt u hu; obtain ⟨vy, hvy, hvy_eq⟩ := hatt y hy
    have h1 := hdist (y + vu) ⟨by linarith [hy.1, hvu.1], by linarith [hy.2, hvu.2]⟩
      (u + vu) ⟨by linarith [hu.1, hvu.1], by linarith [hu.2, hvu.2]⟩
      (by simpa [Real.dist_eq] using huy)
    have h2 := hdist (y + vy) ⟨by linarith [hy.1, hvy.1], by linarith [hy.2, hvy.2]⟩
      (u + vy) ⟨by linarith [hu.1, hvy.1], by linarith [hu.2, hvy.2]⟩
      (by simpa [Real.dist_eq] using huy)
    rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
    have hle1 : ϑSub (fun _ ↦ y) ≤ f (y + vu) - hB := csInf_le (hbdd y hy) ⟨vu, hvu, rfl⟩
    have hle2 : ϑSub (fun _ ↦ u) ≤ f (u + vy) - hB := csInf_le (hbdd u hu) ⟨vy, hvy, rfl⟩
    constructor <;> linarith
  have hmin_cont : ContinuousOn (fun u : ℝ ↦ min (f u) (f (u + b))) (Set.Icc 0 (a - b)) :=
    (hA_cont.mono (Set.Icc_subset_Icc_right (by linarith))).inf
      (hA_cont.comp (by fun_prop : Continuous fun u : ℝ ↦ u + b).continuousOn
        (s := Set.Icc 0 (a - b)) fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hmono : ∫ u in (0 : ℝ)..(a - b), (min (f u) (f (u + b)) - hB) ≤
      ∫ u in (0 : ℝ)..(a - b), max (ϑSub (fun _ ↦ u)) 0 :=
    intervalIntegral.integral_mono_on hsub
      (((hmin_cont.mono (by rw [Set.uIcc_of_le hsub])).intervalIntegrable).sub
        (intervalIntegrable_const (μ := volume)))
      (((hϑSub_cont.sup (continuousOn_const (c := (0 : ℝ)))).mono
        (by rw [Set.uIcc_of_le hsub])).intervalIntegrable)
      fun u hu ↦ (le_csInf ((Set.nonempty_Icc.mpr hb).image _) fun _ hmem ↦ by
        rcases hmem with ⟨v, hv, rfl⟩
        exact sub_le_sub_right (concaveOn_Icc_min_endpoint hb hf_conc hu hv) hB).trans
          (le_max_left _ 0)
  rw [intervalIntegral.integral_sub
    (hmin_cont.mono (by rw [Set.uIcc_of_le hsub])).intervalIntegrable
    (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at hmono
  have hmin_lb := integral_Icc_min_shift_ge hb hba hA_cont hf_conc hmax
  change (∫ t in (0 : ℝ)..a, f t) - b * f u₀ ≤ ∫ u in (0 : ℝ)..(a - b), min (f u) (f (u + b))
    at hmin_lb
  have hfac : ((1 + 1).factorial : ℝ) = 2 := by norm_num
  rw [setIntegral_intervalPolytope, setIntegral_Icc_eq_interval hsub,
    toricMixedInter_fin2 A B hwt, hA_ht, hB_ht, hAB_ht, hfac]
  linarith [mul_nonneg hb hhB]

/-- Explicit 1D toric bundle with shifted canonical metric on `[0, a]`, representing
$\overline{\mathcal{O}(a)}(h)$ on $\mathbb{P}^1_{\mathbb{Z}}$ with constant roof `h`. -/
noncomputable def p1ConstantRoofBundle {a : ℝ} (ha : 0 ≤ a) (h : ℝ) :
    AdelicToricLineBundle 1 Unit where
  polytope := intervalPolytope a
  isCompact_polytope := isCompact_intervalPolytope a
  convex_polytope := convex_intervalPolytope a
  nonempty_polytope := nonempty_intervalPolytope ha
  weight := fun _ ↦ 1
  weight_pos := fun _ ↦ zero_lt_one
  activePlaces := {()}
  localMetric := fun _ ↦ (ToricLocalMetric.canonical (intervalPolytope a)).shift h
  canonical_outside v hv := (hv (Finset.mem_singleton.mpr (Subsingleton.elim v ()))).elim

theorem p1ConstantRoofBundle_globalRoof {a : ℝ} (ha : 0 ≤ a) (h : ℝ)
    {u : Fin 1 → ℝ} (hu : u ∈ (p1ConstantRoofBundle ha h).polytope) :
    (p1ConstantRoofBundle ha h).globalRoof u = h := by
  simp only [AdelicToricLineBundle.globalRoof, p1ConstantRoofBundle, Finset.sum_singleton, one_mul]
  rw [ToricLocalMetric.localRoof_shift (isCompact_intervalPolytope a) _ h hu,
    ToricLocalMetric.localRoof_canonical (isCompact_intervalPolytope a) hu, zero_add]

theorem p1ConstantRoofBundle_toricArithHeight {a : ℝ} (ha : 0 ≤ a) (h : ℝ) :
    (p1ConstantRoofBundle ha h).toricArithHeight = 2 * a * h := by
  unfold AdelicToricLineBundle.toricArithHeight
  change ((1 + 1).factorial : ℝ) *
      ∫ u in intervalPolytope a, (p1ConstantRoofBundle ha h).globalRoof u = 2 * a * h
  rw [setIntegral_intervalPolytope,
    setIntegral_congr_fun measurableSet_Icc (fun t ht ↦ p1ConstantRoofBundle_globalRoof ha h ht),
    setIntegral_Icc_eq_interval ha, intervalIntegral.integral_const, smul_eq_mul]; norm_num; ring

theorem p1ConstantRoofBundle_toricArakelovVol {a : ℝ} (ha : 0 ≤ a) (h : ℝ) :
    (p1ConstantRoofBundle ha h).toricArakelovVol = 2 * a * max h 0 := by
  unfold AdelicToricLineBundle.toricArakelovVol
  change ((1 + 1).factorial : ℝ) *
      ∫ u in intervalPolytope a, max ((p1ConstantRoofBundle ha h).globalRoof u) 0 = 2 * a * max h 0
  rw [setIntegral_intervalPolytope, setIntegral_congr_fun measurableSet_Icc
      (fun t ht ↦ by rw [p1ConstantRoofBundle_globalRoof ha h ht]),
    setIntegral_Icc_eq_interval ha, intervalIntegral.integral_const, smul_eq_mul]; norm_num; ring

/-- Explicit 1D Yuan--Siu inequality directly on `AdelicToricLineBundle 1 Unit` for constant
roofs `hA` on `[0, a]` and `hB ≥ 0` on `[0, b]` (`0 ≤ b ≤ a`). -/
theorem toric_yuan_siu_p1_const {a b hA hB : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hhB : 0 ≤ hB) :
    let A := p1ConstantRoofBundle (hb.trans hba) hA
    let B := p1ConstantRoofBundle hb hB
    let diff := p1ConstantRoofBundle (sub_nonneg.mpr hba) (hA - hB)
    A.toricArithHeight - 2 * toricMixedInter ![A, B] ≤ diff.toricArakelovVol := by
  intro A B diff
  have ha : 0 ≤ a := hb.trans hba; have hsub : 0 ≤ a - b := sub_nonneg.mpr hba
  have hAB_ht : (A.add B).toricArithHeight = 2 * (a + b) * (hA + hB) := by
    have hPAB : (A.add B).polytope = intervalPolytope (a + b) := intervalPolytope_add ha hb
    have hroof : ∀ u ∈ (A.add B).polytope, (A.add B).globalRoof u = hA + hB := fun u hu ↦ by
      have hact : (A.add B).activePlaces = {()} := by
        change ({()} : Finset Unit) ∪ {()} = {()}; simp
      rw [AdelicToricLineBundle.globalRoof, hact, Finset.sum_singleton]
      have hpot : (A.add B).localMetric () =
          (ToricLocalMetric.canonical (A.add B).polytope).shift (hA + hB) := by
        ext x
        change (polytopeSupportFn (intervalPolytope a) x - hA) +
            (polytopeSupportFn (intervalPolytope b) x - hB) =
          polytopeSupportFn (intervalPolytope a + intervalPolytope b) x - (hA + hB)
        rw [polytopeSupportFn_add_set (isCompact_intervalPolytope a) (nonempty_intervalPolytope ha)
          (isCompact_intervalPolytope b) (nonempty_intervalPolytope hb)]; ring
      change 1 * ((A.add B).localMetric ()).localRoof u = hA + hB
      rw [one_mul, hpot, ToricLocalMetric.localRoof_shift (A.add B).isCompact_polytope _ _ hu,
        ToricLocalMetric.localRoof_canonical (A.add B).isCompact_polytope hu, zero_add]
    unfold AdelicToricLineBundle.toricArithHeight
    rw [hPAB, setIntegral_intervalPolytope,
      setIntegral_congr_fun measurableSet_Icc (fun t ht ↦ hroof _ (hPAB.symm ▸ ht)),
      setIntegral_Icc_eq_interval (by linarith), intervalIntegral.integral_const, smul_eq_mul]
    norm_num; ring
  rw [toricMixedInter_fin2 A B rfl, p1ConstantRoofBundle_toricArithHeight ha hA,
    p1ConstantRoofBundle_toricArithHeight hb hB, hAB_ht,
    p1ConstantRoofBundle_toricArakelovVol hsub (hA - hB)]
  nlinarith [le_max_left (hA - hB) 0, mul_nonneg hb hhB]

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

/-- Canonical adelic toric line bundle on `[0, 1] ⊆ ℝ` with a single place of weight `1`. -/
noncomputable def canonicalUnitBundle : AdelicToricLineBundle 1 Unit where
  polytope := intervalPolytope 1
  isCompact_polytope := isCompact_intervalPolytope 1
  convex_polytope := convex_intervalPolytope 1
  nonempty_polytope := nonempty_intervalPolytope zero_le_one
  weight := fun _ ↦ 1
  weight_pos := fun _ ↦ zero_lt_one
  activePlaces := {()}
  localMetric := fun _ ↦ ToricLocalMetric.canonical (intervalPolytope 1)
  canonical_outside v hv := (hv (Finset.mem_singleton.mpr (Subsingleton.elim v ()))).elim

theorem canonicalUnitBundle_isSemipositive : canonicalUnitBundle.IsSemipositive :=
  fun _ ↦ ToricLocalMetric.isSemipositive_canonical (isCompact_intervalPolytope 1)
    (nonempty_intervalPolytope zero_le_one)

theorem canonicalUnitBundle_toricArakelovVol : canonicalUnitBundle.toricArakelovVol = 0 := by
  unfold AdelicToricLineBundle.toricArakelovVol
  change ((1 + 1).factorial : ℝ) *
      ∫ u in intervalPolytope 1, max (canonicalUnitBundle.globalRoof u) 0 = 0
  rw [setIntegral_congr_fun (isCompact_intervalPolytope 1).measurableSet (g := fun _ ↦ (0 : ℝ))
    (fun u hu ↦ by simp [AdelicToricLineBundle.globalRoof, canonicalUnitBundle,
      ToricLocalMetric.localRoof_canonical (isCompact_intervalPolytope 1) hu]),
    integral_zero, mul_zero]

/-- Shifted canonical adelic toric line bundle on `[0, 1] ⊆ ℝ` with shift `c = 1`. -/
noncomputable def shiftedUnitBundle : AdelicToricLineBundle 1 Unit :=
  p1ConstantRoofBundle zero_le_one 1

theorem shiftedUnitBundle_isSemipositive : shiftedUnitBundle.IsSemipositive :=
  fun _ ↦ (ToricLocalMetric.isSemipositive_canonical (isCompact_intervalPolytope 1)
    (nonempty_intervalPolytope zero_le_one)).shift 1

theorem shiftedUnitBundle_toricArakelovVol : shiftedUnitBundle.toricArakelovVol = 2 := by
  rw [shiftedUnitBundle, p1ConstantRoofBundle_toricArakelovVol]; norm_num

private theorem polytopeSupportFn_unitInterval (x : Fin 1 → ℝ) :
    polytopeSupportFn (intervalPolytope 1) x = min 0 (x 0) := by
  apply le_antisymm
  · have h0 := polytopeSupportFn_le (isCompact_intervalPolytope 1) x
      (u := 0) (by simp [intervalPolytope])
    have h1 := polytopeSupportFn_le (isCompact_intervalPolytope 1) x
      (u := fun _ ↦ 1) (by simp [intervalPolytope])
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.zero_apply, zero_mul, one_mul] at h0 h1
    exact le_min h0 h1
  · obtain ⟨u, hu, hux⟩ := exists_polytopeSupportFn_eq (isCompact_intervalPolytope 1)
      (nonempty_intervalPolytope zero_le_one) x
    rw [← hux]; simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    simp only [intervalPolytope, Set.mem_ofPred_eq, Set.mem_Icc] at hu
    by_cases hx : 0 ≤ x 0
    · rw [min_eq_left hx]; exact mul_nonneg hu.1 hx
    · push Not at hx; rw [min_eq_right hx.le]; nlinarith

/-- Non-semipositive local metric on `[0, 1]` obtained by dropping the canonical potential by
`1` at the origin `x = 0`. -/
noncomputable def puncturedCanonicalMetric : ToricLocalMetric (intervalPolytope 1) where
  potential x := polytopeSupportFn (intervalPolytope 1) x - if x 0 = 0 then 1 else 0
  bounded_sub_support := ⟨1, fun x ↦ by split_ifs <;> norm_num⟩

/-- Sharpness witness: `puncturedCanonicalMetric` fails `IsSemipositive`. -/
theorem not_isSemipositive_puncturedCanonicalMetric :
    ¬ puncturedCanonicalMetric.IsSemipositive := by
  intro hconc
  have hmid := hconc.2 (Set.mem_univ (fun _ ↦ (-1 : ℝ))) (Set.mem_univ (fun _ ↦ (1 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (-1 : ℝ)) +
      (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 by ext i; norm_num] at hmid
  simp only [puncturedCanonicalMetric, polytopeSupportFn_unitInterval, smul_eq_mul,
    Pi.zero_apply] at hmid; norm_num at hmid

/-- The canonical metric `ToricLocalMetric.canonical (intervalPolytope 1)` is the semipositive
envelope of `puncturedCanonicalMetric`. -/
theorem isSemipositiveEnvelope_puncturedCanonicalMetric :
    puncturedCanonicalMetric.IsSemipositiveEnvelope
      (ToricLocalMetric.canonical (intervalPolytope 1)) := by
  refine ⟨ToricLocalMetric.isSemipositive_canonical (isCompact_intervalPolytope 1)
      (nonempty_intervalPolytope zero_le_one), fun x ↦ by
        dsimp only [puncturedCanonicalMetric, ToricLocalMetric.canonical]
        split_ifs <;> linarith, fun h hh hmaj x ↦ ?_⟩
  by_cases hx : x 0 = 0
  · have hx0 : x = 0 := by ext i; rw [Fin.eq_zero i, hx]; rfl
    subst hx0; rw [ToricLocalMetric.canonical_potential, polytopeSupportFn_zero]
    by_contra hlt; push Not at hlt
    set ε : ℝ := -h 0; have hε : 0 < ε := by linarith
    have hmid := hh.2 (Set.mem_univ (fun _ ↦ -ε)) (Set.mem_univ (fun _ ↦ ε))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ -ε) + (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ ε) = 0 by
      ext i; simp] at hmid
    have h1 := hmaj (fun _ ↦ -ε); have h2 := hmaj (fun _ ↦ ε)
    simp only [puncturedCanonicalMetric, polytopeSupportFn_unitInterval, neg_eq_zero.not.mpr hε.ne',
      hε.ne', ite_false, sub_zero, min_eq_right (by linarith : -ε ≤ 0), min_eq_left hε.le] at h1 h2
    simp only [smul_eq_mul] at hmid; linarith
  · exact (show puncturedCanonicalMetric.potential x =
        (ToricLocalMetric.canonical (intervalPolytope 1)).potential x by
      simp [puncturedCanonicalMetric, hx]) ▸ hmaj x
/-- Adelic bundle equipped with the non-semipositive `puncturedCanonicalMetric`. -/
noncomputable def puncturedUnitBundle : AdelicToricLineBundle 1 Unit :=
  { canonicalUnitBundle with
    localMetric := fun _ ↦ puncturedCanonicalMetric
    canonical_outside := fun v hv ↦
      (hv (Finset.mem_singleton.mpr (Subsingleton.elim v ()))).elim }
/-- Non-semipositive witness whose semipositive envelope has the exact same roof and volume as
`canonicalUnitBundle`. -/
theorem puncturedUnitBundle_not_isSemipositive_and_same_vol :
    ¬ puncturedUnitBundle.IsSemipositive ∧
      puncturedUnitBundle.toricArakelovVol = canonicalUnitBundle.toricArakelovVol :=
  ⟨fun h ↦ not_isSemipositive_puncturedCanonicalMetric (h ()),
    AdelicToricLineBundle.toricArakelovVol_eq_of_concaveEnvelope
      puncturedUnitBundle canonicalUnitBundle rfl rfl fun _ ↦
        isSemipositiveEnvelope_puncturedCanonicalMetric⟩
end PaperLib.AlgebraicGeometry.Arakelov
end
