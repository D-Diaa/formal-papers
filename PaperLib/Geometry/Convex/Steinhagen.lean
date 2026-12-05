module

public import PaperLib.Geometry.Convex.Epigraph.Inradius
public import PaperLib.Geometry.Convex.Plank.TarskiBang
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Euclidean.SimplexMetric
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Euclidean.SimplexIncenter
public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
public import Mathlib.Analysis.Normed.Affine.Simplex

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Geometry.Euclidean.Simplex
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Set Width, Steinhagen's Theorem, and Regular Simplex Minimal Width

Formalizes directional and minimal width for subsets of real normed spaces, closure--inradius
equivalence, Steinhagen's theorem, and exact minimal widths of regular $d$-simplices.
-/
public section
open Metric Set
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Set directional width and minimal width -/
namespace Set
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional width $w_P(f) = \sup f(P) + \sup (-f)(P)$ of $P \subseteq E$ along $f \in E^*$. -/
noncomputable def directionalWidth (P : Set E) (f : StrongDual ℝ E) : ℝ :=
  sSup (f '' P) + sSup ((-f) '' P)

/-- Definitional unfolding of `Set.directionalWidth`. -/
theorem directionalWidth_def (P : Set E) (f : StrongDual ℝ E) :
    Set.directionalWidth P f = sSup (f '' P) + sSup ((-f) '' P) := (rfl)

/-- Minimal width $w_{\min}(P) = \inf \{ w_P(f) \mid \|f\| = 1 \}$ of $P \subseteq E$. -/
noncomputable def minimalWidth (P : Set E) : ℝ :=
  sInf (Set.directionalWidth P '' Metric.sphere (0 : StrongDual ℝ E) 1)

/-- Definitional unfolding of `Set.minimalWidth`. -/
theorem minimalWidth_def (P : Set E) : Set.minimalWidth P =
    sInf (Set.directionalWidth P '' Metric.sphere (0 : StrongDual ℝ E) 1) := (rfl)

/-- `Set.directionalWidth` coincides with `ConvexBody.width` on convex bodies. -/
@[simp, grind =] theorem directionalWidth_coe (K : ConvexBody E) (f : StrongDual ℝ E) :
    Set.directionalWidth (K : Set E) f = K.width f := by
  rw [directionalWidth_def, K.width_def, K.supportFun_def, K.supportFun_def]

/-- `Set.minimalWidth` coincides with `ConvexBody.minimalWidth` on convex bodies. -/
@[simp, grind =] theorem minimalWidth_coe (K : ConvexBody E) :
    Set.minimalWidth (K : Set E) = K.minimalWidth := by
  rw [minimalWidth_def, K.minimalWidth_def]; simp_rw [directionalWidth_coe]

/-- The directional width of any set along the zero functional vanishes. -/
@[simp, grind =] theorem directionalWidth_zero (P : Set E) : Set.directionalWidth P 0 = 0 := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp [directionalWidth_def]
  rw [directionalWidth_def, neg_zero, show ((0 : StrongDual ℝ E) '' P) = {0} from
    Set.ext fun _ ↦ ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; exact ⟨x₀, hx₀, rfl⟩⟩,
    csSup_singleton, add_zero]

/-- Directional width is even in the functional: $w_P(-f) = w_P(f)$. -/
@[simp, grind =] theorem directionalWidth_neg (P : Set E) (f : StrongDual ℝ E) :
    Set.directionalWidth P (-f) = Set.directionalWidth P f := by
  rw [directionalWidth_def, directionalWidth_def, neg_neg, add_comm]

/-- The directional width of the empty set is `0`. -/
@[simp, grind =] theorem directionalWidth_empty (f : StrongDual ℝ E) :
    Set.directionalWidth (∅ : Set E) f = 0 := by simp [directionalWidth_def]

private lemma sphere_strongDual_eq_empty_of_subsingleton [Subsingleton E] :
    Metric.sphere (0 : StrongDual ℝ E) 1 = ∅ := by
  have : Subsingleton (StrongDual ℝ E) := ⟨fun _ _ ↦ by ext x; simp [Subsingleton.elim x 0]⟩
  ext f; simp [Subsingleton.elim f 0]

private lemma minimalWidth_eq_zero_of_forall_directionalWidth_eq_zero (c : Set E)
    (hc : ∀ f : StrongDual ℝ E, Set.directionalWidth c f = 0) : Set.minimalWidth c = 0 := by
  rw [minimalWidth_def]
  rcases (Metric.sphere (0 : StrongDual ℝ E) 1).eq_empty_or_nonempty with h | ⟨f₀, hf₀⟩
  · simp [h]
  rw [show Set.directionalWidth c '' Metric.sphere (0 : StrongDual ℝ E) 1 = {0} from Set.ext
    fun _ ↦ ⟨by rintro ⟨_, _, rfl⟩; exact hc _, by rintro rfl; exact ⟨f₀, hf₀, hc f₀⟩⟩,
    csInf_singleton]

/-- The minimal width of the empty set is `0`. -/
@[simp, grind =] theorem minimalWidth_empty : Set.minimalWidth (∅ : Set E) = 0 :=
  minimalWidth_eq_zero_of_forall_directionalWidth_eq_zero ∅ directionalWidth_empty

/-- The directional width of a singleton is `0`. -/
@[simp, grind =] theorem directionalWidth_singleton (x : E) (f : StrongDual ℝ E) :
    Set.directionalWidth ({x} : Set E) f = 0 := by simp [directionalWidth_def]

/-- The minimal width of a singleton is `0`. -/
@[simp, grind =] theorem minimalWidth_singleton (x : E) : Set.minimalWidth ({x} : Set E) = 0 :=
  minimalWidth_eq_zero_of_forall_directionalWidth_eq_zero {x} (directionalWidth_singleton x)

private lemma bddAbove_image_strongDual_of_isBounded {P : Set E} (hbdd : Bornology.IsBounded P)
    (f : StrongDual ℝ E) : BddAbove (f '' P) := (f.lipschitzWith.isBounded_image hbdd).bddAbove

/-- Directional width of a bounded set is nonnegative along every continuous linear functional. -/
theorem directionalWidth_nonneg {P : Set E} (hbdd : Bornology.IsBounded P) (f : StrongDual ℝ E) :
    0 ≤ Set.directionalWidth P f := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x, hx⟩; · simp
  rw [directionalWidth_def]; linarith [le_csSup (bddAbove_image_strongDual_of_isBounded hbdd f)
    ⟨x, hx, rfl⟩, le_csSup (bddAbove_image_strongDual_of_isBounded hbdd (-f)) ⟨x, hx, rfl⟩,
    neg_apply f x]

/-- Minimal width of any bounded set is nonnegative. -/
theorem minimalWidth_nonneg {P : Set E} (hbdd : Bornology.IsBounded P) : 0 ≤ Set.minimalWidth P :=
  Real.sInf_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ directionalWidth_nonneg hbdd f

/-- For a bounded set, minimal width is at most directional width along any unit functional. -/
theorem minimalWidth_le_directionalWidth {P : Set E} (hbdd : Bornology.IsBounded P)
    {f : StrongDual ℝ E} (hf : ‖f‖ = 1) : Set.minimalWidth P ≤ Set.directionalWidth P f :=
  csInf_le ⟨0, fun _ ⟨g, _, hg⟩ ↦ hg ▸ directionalWidth_nonneg hbdd g⟩
    ⟨f, mem_sphere_zero_iff_norm.mpr hf, rfl⟩

/-- Directional width is monotone under set inclusion into a bounded set. -/
theorem directionalWidth_mono {P Q : Set E} (hPQ : P ⊆ Q) (hQ : Bornology.IsBounded Q)
    (f : StrongDual ℝ E) : Set.directionalWidth P f ≤ Set.directionalWidth Q f := by
  rcases P.eq_empty_or_nonempty with rfl | hP; · simpa using directionalWidth_nonneg hQ f
  exact add_le_add (csSup_le_csSup (bddAbove_image_strongDual_of_isBounded hQ f) (hP.image f)
    (image_mono hPQ)) (csSup_le_csSup (bddAbove_image_strongDual_of_isBounded hQ (-f))
    (hP.image (-f)) (image_mono hPQ))

/-- Minimal width is monotone under set inclusion into a bounded set. -/
theorem minimalWidth_mono {P Q : Set E} (hPQ : P ⊆ Q) (hQ : Bornology.IsBounded Q) :
    Set.minimalWidth P ≤ Set.minimalWidth Q := by
  rcases (Metric.sphere (0 : StrongDual ℝ E) 1).eq_empty_or_nonempty with hemp | ⟨f₀, hf₀⟩
  · simp [minimalWidth_def, hemp]
  · exact le_csInf ⟨_, f₀, hf₀, rfl⟩ fun _ ⟨f, hf, hfeq⟩ ↦ hfeq ▸
      (minimalWidth_le_directionalWidth (hQ.subset hPQ)
        (mem_sphere_zero_iff_norm.mp hf)).trans (directionalWidth_mono hPQ hQ f)

private lemma sSup_image_eq_of_subset {P Q : Set E} (hP : P.Nonempty) (hPQ : P ⊆ Q)
    (hQ : ∀ f : StrongDual ℝ E, BddAbove (f '' P) → ∀ x ∈ Q, f x ≤ sSup (f '' P))
    (f : StrongDual ℝ E) : sSup (f '' Q) = sSup (f '' P) := by
  by_cases hbdd : BddAbove (f '' P)
  · exact le_antisymm (csSup_le ((hP.mono hPQ).image f) fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hQ f hbdd x hx)
      (csSup_le_csSup ⟨sSup (f '' P), fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hQ f hbdd x hx⟩
        (hP.image f) (image_mono hPQ))
  · rw [Real.sSup_of_not_bddAbove fun h ↦ hbdd (h.mono (image_mono hPQ)),
      Real.sSup_of_not_bddAbove hbdd]

/-- Taking the topological closure preserves `Set.directionalWidth`. -/
@[simp, grind =] theorem directionalWidth_closure (P : Set E) (f : StrongDual ℝ E) :
    Set.directionalWidth (closure P) f = Set.directionalWidth P f := by
  rcases P.eq_empty_or_nonempty with rfl | hP; · simp
  have hcl (g : StrongDual ℝ E) (hbdd : BddAbove (g '' P)) (x) (hx : x ∈ closure P) :
      g x ≤ sSup (g '' P) := isClosed_Iic.closure_subset_iff.mpr (fun _ hy ↦ le_csSup hbdd hy)
    (image_closure_subset_closure_image g.continuous ⟨x, hx, rfl⟩)
  rw [directionalWidth_def, directionalWidth_def, sSup_image_eq_of_subset hP subset_closure hcl f,
    sSup_image_eq_of_subset hP subset_closure hcl (-f)]

/-- Taking the topological closure preserves `Set.minimalWidth`. -/
@[simp, grind =] theorem minimalWidth_closure (P : Set E) :
    Set.minimalWidth (closure P) = Set.minimalWidth P := by
  rw [minimalWidth_def, minimalWidth_def]; simp_rw [directionalWidth_closure]

/-- Taking the convex hull preserves `Set.directionalWidth`. -/
@[simp, grind =] theorem directionalWidth_convexHull (P : Set E) (f : StrongDual ℝ E) :
    Set.directionalWidth (convexHull ℝ P) f = Set.directionalWidth P f := by
  rcases P.eq_empty_or_nonempty with rfl | hP; · simp
  have hch (g : StrongDual ℝ E) (hbdd : BddAbove (g '' P)) (x) (hx : x ∈ convexHull ℝ P) :
      g x ≤ sSup (g '' P) := convexHull_min (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩)
    ((convex_Iic (sSup (g '' P))).linear_preimage g.toLinearMap) hx
  rw [directionalWidth_def, directionalWidth_def,
    sSup_image_eq_of_subset hP (subset_convexHull ℝ P) hch f,
    sSup_image_eq_of_subset hP (subset_convexHull ℝ P) hch (-f)]

/-- Taking the convex hull preserves `Set.minimalWidth`. -/
@[simp, grind =] theorem minimalWidth_convexHull (P : Set E) :
    Set.minimalWidth (convexHull ℝ P) = Set.minimalWidth P := by
  rw [minimalWidth_def, minimalWidth_def]; simp_rw [directionalWidth_convexHull]

/-- Directional width of a bounded set along `f` is at most `‖f‖ * Metric.diam P`. -/
theorem directionalWidth_le_norm_mul_diam {P : Set E} (hbdd : Bornology.IsBounded P)
    (f : StrongDual ℝ E) : Set.directionalWidth P f ≤ ‖f‖ * Metric.diam P := by
  rcases P.eq_empty_or_nonempty with rfl | hP; · simp
  have hpair (x) (hx : x ∈ P) (y) (hy : y ∈ P) : f x + (-f) y ≤ ‖f‖ * Metric.diam P := by
    rw [neg_apply, ← sub_eq_add_neg, ← map_sub]
    refine (le_abs_self _).trans ((f.le_opNorm _).trans ?_); rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbdd hx hy) (norm_nonneg _)
  have h1 (y) (hy : y ∈ P) : sSup (f '' P) ≤ ‖f‖ * Metric.diam P - (-f) y :=
    csSup_le (hP.image f) fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ by linarith [hpair x hx y hy]
  have h2 : sSup ((-f) '' P) ≤ ‖f‖ * Metric.diam P - sSup (f '' P) :=
    csSup_le (hP.image (-f)) fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ by linarith [h1 y hy]
  rw [directionalWidth_def]; linarith

/-- Directional width of a bounded set along `f` with `‖f‖ ≤ 1` is at most `Metric.diam P`. -/
theorem directionalWidth_le_diam {P : Set E} (hbdd : Bornology.IsBounded P) {f : StrongDual ℝ E}
    (hf : ‖f‖ ≤ 1) : Set.directionalWidth P f ≤ Metric.diam P :=
  (directionalWidth_le_norm_mul_diam hbdd f).trans (mul_le_of_le_one_left Metric.diam_nonneg hf)

/-- Minimal width of a bounded set is at most its metric diameter. -/
theorem minimalWidth_le_diam {P : Set E} (hbdd : Bornology.IsBounded P) :
    Set.minimalWidth P ≤ Metric.diam P := by
  by_cases hE : Nontrivial E
  · obtain ⟨x₁, hx₁⟩ := exists_ne (0 : E)
    obtain ⟨f₀, hf₀, _⟩ := exists_dual_vector ℝ x₁ (norm_ne_zero_iff.mpr hx₁)
    exact (minimalWidth_le_directionalWidth hbdd hf₀).trans (directionalWidth_le_diam hbdd hf₀.le)
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    rw [minimalWidth_def, sphere_strongDual_eq_empty_of_subsingleton, image_empty,
      Real.sInf_empty]; exact Metric.diam_nonneg

/-- Translation invariance of `Set.directionalWidth` on bounded sets. -/
theorem directionalWidth_vadd {P : Set E} (hbdd : Bornology.IsBounded P) (a : E)
    (f : StrongDual ℝ E) : Set.directionalWidth (a +ᵥ P) f = Set.directionalWidth P f := by
  rcases P.eq_empty_or_nonempty with rfl | hP; · simp
  have hsSup_vadd (g : StrongDual ℝ E) : sSup (g '' (a +ᵥ P)) = g a + sSup (g '' P) :=
    le_antisymm (csSup_le ((hP.image (a +ᵥ ·)).image g) <| by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; dsimp only; rw [vadd_eq_add, map_add]
        linarith [le_csSup (bddAbove_image_strongDual_of_isBounded hbdd g) ⟨x, hx, rfl⟩])
      (by rw [add_comm, ← le_sub_iff_add_le]; refine csSup_le (hP.image g) fun _ ⟨x, hx, hgx⟩ ↦ ?_
          have hm := le_csSup (bddAbove_image_strongDual_of_isBounded (hbdd.vadd a) g)
            ⟨a +ᵥ x, vadd_mem_vadd_set hx, rfl⟩
          rw [vadd_eq_add, map_add, hgx] at hm; linarith)
  rw [directionalWidth_def, hsSup_vadd f, hsSup_vadd (-f), neg_apply, directionalWidth_def]; ring

/-- Translation invariance of `Set.minimalWidth` on bounded sets. -/
theorem minimalWidth_vadd {P : Set E} (hbdd : Bornology.IsBounded P) (a : E) :
    Set.minimalWidth (a +ᵥ P) = Set.minimalWidth P := by
  rw [minimalWidth_def, minimalWidth_def]; simp_rw [directionalWidth_vadd hbdd a]

/-- Positive homogeneity of `Set.directionalWidth` under nonnegative scaling. -/
theorem directionalWidth_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (P : Set E) (f : StrongDual ℝ E) :
    Set.directionalWidth (c • P) f = c * Set.directionalWidth P f := by
  rcases hc.eq_or_lt with rfl | _
  · rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
    rw [show (0 : ℝ) • P = {0} from Set.ext fun _ ↦
      ⟨by rintro ⟨_, _, rfl⟩; simp, by rintro rfl; exact ⟨x₀, hx₀, zero_smul ℝ x₀⟩⟩,
      directionalWidth_singleton, zero_mul]
  · have himg (g : StrongDual ℝ E) : g '' (c • P) = c • (g '' P) := Set.ext fun _ ↦
      ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨g x, ⟨x, hx, rfl⟩, (map_smul g c x).symm⟩,
        by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨c • x, ⟨x, hx, rfl⟩, map_smul g c x⟩⟩
    rw [directionalWidth_def, himg f, himg (-f), Real.sSup_smul_of_nonneg hc,
      Real.sSup_smul_of_nonneg hc, smul_eq_mul, smul_eq_mul, directionalWidth_def]; ring

/-- Positive homogeneity of `Set.minimalWidth` under nonnegative scaling. -/
theorem minimalWidth_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (P : Set E) :
    Set.minimalWidth (c • P) = c * Set.minimalWidth P := by
  rw [minimalWidth_def, minimalWidth_def]; simp_rw [directionalWidth_smul_of_nonneg hc]
  rw [show (fun f : StrongDual ℝ E ↦ c * Set.directionalWidth P f) ''
      Metric.sphere (0 : StrongDual ℝ E) 1 =
      c • (Set.directionalWidth P '' Metric.sphere (0 : StrongDual ℝ E) 1) from Set.ext fun _ ↦
    ⟨by rintro ⟨f, hf, rfl⟩; exact ⟨_, ⟨f, hf, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩⟩,
    Real.sInf_smul_of_nonneg hc, smul_eq_mul]

/-- A bounded set in a proper affine subspace of a finite-dimensional space has width `0`. -/
theorem minimalWidth_eq_zero_of_affineSpan_ne_top [FiniteDimensional ℝ E] {P : Set E}
    (hbdd : Bornology.IsBounded P) (hspan : affineSpan ℝ P ≠ ⊤) : Set.minimalWidth P = 0 := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩; · exact minimalWidth_empty
  let V : Submodule ℝ E := (affineSpan ℝ P).direction
  have hV_ne : V ≠ ⊤ := fun hV ↦ hspan <| eq_top_iff.mpr fun x _ ↦ by
    simpa using AffineSubspace.vadd_mem_of_mem_direction
      (hV ▸ Submodule.mem_top : x -ᵥ p₀ ∈ V) (subset_affineSpan ℝ P hp₀)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, x₀ ∉ V := by
    by_contra h; push Not at h; exact hV_ne (eq_top_iff.mpr fun x _ ↦ h x)
  obtain ⟨f, u, hfV, hfx₀⟩ :=
    geometric_hahn_banach_closed_point V.convex V.isClosed_of_finiteDimensional hx₀
  have hu_pos : 0 < u := by simpa using hfV 0 V.zero_mem
  have hf_zero : ∀ v ∈ V, f v = 0 := fun v hv ↦ by_contra fun hfv ↦ by
    have hlt := hfV _ (V.smul_mem ((u + 1) / f v) hv)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv] at hlt; linarith
  have hf_ne : f ≠ 0 := fun hf0 ↦ by rw [hf0, zero_apply] at hfx₀; linarith
  let g : StrongDual ℝ E := ‖f‖⁻¹ • f
  have hg_eq : ∀ y ∈ P, g y = g p₀ := fun y hy ↦ sub_eq_zero.mp <| by
    rw [← map_sub]; dsimp [g]; rw [smul_apply, smul_eq_mul, ← vsub_eq_sub, hf_zero _
      (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hy)
        (subset_affineSpan ℝ P hp₀)), mul_zero]
  have hconst (h : StrongDual ℝ E) (hh : ∀ y ∈ P, h y = h p₀) : h '' P = {h p₀} :=
    Set.ext fun _ ↦ ⟨by rintro ⟨y, hy, rfl⟩; exact hh y hy, by rintro rfl; exact ⟨p₀, hp₀, rfl⟩⟩
  have hw_g : Set.directionalWidth P g = 0 := by
    rw [directionalWidth_def, hconst g hg_eq, hconst (-g) (fun y hy ↦ by simp [hg_eq y hy]),
      csSup_singleton, csSup_singleton, neg_apply, add_neg_cancel]
  exact le_antisymm ((minimalWidth_le_directionalWidth hbdd (norm_smul_inv_norm hf_ne)).trans_eq
    hw_g) (minimalWidth_nonneg hbdd)
end Normed
section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- In a complete inner product space, `Set.minimalWidth P` is the infimum over unit vectors. -/
theorem minimalWidth_eq_sInf_inner (P : Set E) :
    Set.minimalWidth P = sInf ((fun u : E ↦ sSup ((fun x : E ↦ ⟪x, u⟫) '' P) +
      sSup ((fun x : E ↦ ⟪x, -u⟫) '' P)) '' Metric.sphere (0 : E) 1) := by
  have hdw (u : E) : Set.directionalWidth P (InnerProductSpace.toDual ℝ E u) =
      sSup ((fun x : E ↦ ⟪x, u⟫) '' P) + sSup ((fun x : E ↦ ⟪x, -u⟫) '' P) := by
    rw [directionalWidth_def]; congr 2 <;> [congr 1; congr 1] <;> ext x <;>
      simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [minimalWidth_def]; congr 1; ext y; constructor
  · rintro ⟨f, hf, rfl⟩; let u : E := (InnerProductSpace.toDual ℝ E).symm f
    refine ⟨u, by rw [mem_sphere_zero_iff_norm] at hf ⊢; simpa [u] using hf, ?_⟩
    dsimp only; rw [← hdw u, (InnerProductSpace.toDual ℝ E).apply_symm_apply f]
  · rintro ⟨u, hu, rfl⟩; exact ⟨InnerProductSpace.toDual ℝ E u,
      by rw [mem_sphere_zero_iff_norm] at hu ⊢; simpa using hu, hdw u⟩
end Inner
end Set

/-! ### 2. Closure body, closure-inradius equivalence, and inradius-width bound -/
namespace Convex
section ClosureBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
/-- The closure of a nonempty bounded convex set `P` bundled as a `ConvexBody E`. -/
def closureBody {P : Set E} (hP : Convex ℝ P) (hbdd : Bornology.IsBounded P)
    (hne : P.Nonempty) : ConvexBody E := ⟨closure P, hP.closure,
  isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure, hne.closure⟩

/-- Definitional unfolding of `Convex.closureBody`. -/
theorem closureBody_def {P : Set E} (hP : Convex ℝ P) (hbdd : Bornology.IsBounded P)
    (hne : P.Nonempty) : hP.closureBody hbdd hne = ⟨closure P, hP.closure,
      isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure, hne.closure⟩ := (rfl)

/-- Underlying set coercion for `Convex.closureBody`. -/
@[simp, grind =] theorem coe_closureBody {P : Set E} (hP : Convex ℝ P)
    (hbdd : Bornology.IsBounded P) (hne : P.Nonempty) :
    ((hP.closureBody hbdd hne : ConvexBody E) : Set E) = closure P := (rfl)

/-- Membership criterion for `Convex.closureBody`. -/
@[simp, grind =] theorem mem_closureBody {P : Set E} (hP : Convex ℝ P)
    (hbdd : Bornology.IsBounded P) (hne : P.Nonempty) {x : E} :
    x ∈ hP.closureBody hbdd hne ↔ x ∈ closure P := (Iff.rfl)
end ClosureBody
section InradiusBridge
/-- Taking the topological interior leaves `Convex.inradius` invariant. -/
@[simp, grind =] theorem inradius_interior_eq {E : Type*} [PseudoMetricSpace E] (P : Set E) :
    Convex.inradius (interior P) = Convex.inradius P := by
  rw [Convex.inradius_def, Convex.inradius_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  refine and_congr_right fun hr ↦ ⟨fun ⟨x, hx, hb⟩ ↦ ⟨x, interior_subset hx,
      hb.trans interior_subset⟩, fun ⟨x, _, hb⟩ ↦ ?_⟩
  have hs := Metric.isOpen_ball.subset_interior_iff.mpr hb
  exact ⟨x, hs (Metric.mem_ball_self hr), hs⟩

private lemma inradius_zero_of_subsingleton {E : Type*} [PseudoMetricSpace E] [Subsingleton E]
    (P : Set E) : Convex.inradius P = 0 := by
  rw [Convex.inradius_def]; rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
  rw [show {r : ℝ | 0 < r ∧ ∃ x ∈ P, Metric.ball x r ⊆ P} = Ioi 0 from Set.ext fun r ↦
    ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, x₀, hx₀, fun y _ ↦ by rwa [Subsingleton.elim y x₀]⟩⟩]
  exact Real.sSup_of_not_bddAbove fun ⟨B, hB⟩ ↦ not_le_of_gt (lt_add_one (max B 0))
    ((hB (by positivity : (0 : ℝ) < max B 0 + 1)).trans (le_max_left B 0))
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Twice the inradius of any bounded subset of a normed space is at most its minimal width. -/
theorem two_mul_inradius_le_minimalWidth {P : Set E} (hbdd : Bornology.IsBounded P) :
    2 * Convex.inradius P ≤ Set.minimalWidth P := by
  by_cases hE : Nontrivial E
  · rcases Set.eq_empty_or_nonempty
        {r : ℝ | 0 < r ∧ ∃ x ∈ P, Metric.ball x r ⊆ P} with h_emp | h_ne
    · rw [Convex.inradius_def, h_emp, Real.sSup_empty, mul_zero]
      exact Set.minimalWidth_nonneg hbdd
    · obtain ⟨x₁, hx₁⟩ := exists_ne (0 : E)
      obtain ⟨f₀, hf₀, _⟩ := exists_dual_vector ℝ x₁ (norm_ne_zero_iff.mpr hx₁)
      have hbw (r : ℝ) (hr : 0 < r) (x : E) (hsub : Metric.ball x r ⊆ P)
          (f : StrongDual ℝ E) (hf : ‖f‖ = 1) : 2 * r ≤ Set.directionalWidth P f := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set t : ℝ := max (1 / 2) (1 - ε / (4 * r))
        have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have ht_lt : t < 1 :=
          max_lt (by norm_num) (by linarith [div_pos hε (by positivity : 0 < 4 * r)])
        have hlt : t < ‖f‖ := hf ▸ ht_lt; rw [← f.sSup_unitClosedBall_eq_norm] at hlt
        obtain ⟨_, ⟨z, hz, rfl⟩, hy⟩ :=
          exists_lt_of_lt_csSup ((Metric.nonempty_closedBall.mpr zero_le_one).image _) hlt
        have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
        obtain ⟨u, hu1, hfu⟩ : ∃ u : E, ‖u‖ ≤ 1 ∧ t < f u := by
          by_cases hfz : 0 ≤ f z
          · exact ⟨z, hz1, by simpa [Real.norm_eq_abs, abs_of_nonneg hfz] using hy⟩
          · exact ⟨-z, by simpa using hz1,
              by simpa [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hfz)] using hy⟩
        have htr : 0 < t * r := mul_pos ht_pos hr
        have hmem_pm (s : ℝ) (hs : |s| = 1) : x + (s * (t * r)) • u ∈ P := hsub <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_mul, hs, one_mul, abs_of_pos htr]
          exact (mul_le_of_le_one_right htr.le hu1).trans_lt (by nlinarith)
        have h1 : f x + (t * r) * f u ≤ sSup (f '' P) := by
          simpa [map_add, map_smul, smul_eq_mul] using le_csSup
            (Set.bddAbove_image_strongDual_of_isBounded hbdd f) ⟨_, hmem_pm 1 (by norm_num), rfl⟩
        have h2 : -f x + (t * r) * f u ≤ sSup ((-f) '' P) := by
          have := le_csSup (Set.bddAbove_image_strongDual_of_isBounded hbdd (-f))
            ⟨_, hmem_pm (-1) (by norm_num), rfl⟩
          rw [map_add, map_smul, smul_eq_mul, neg_apply, neg_apply] at this; linarith
        have htr_ge : 2 * r - ε / 2 ≤ 2 * r * t := by
          have := mul_le_mul_of_nonneg_left (le_max_right (1 / 2) (1 - ε / (4 * r)))
            (by positivity : 0 ≤ 2 * r)
          have hdiv : 2 * r * (ε / (4 * r)) = ε / 2 := by field_simp [hr.ne']; ring
          linarith
        rw [Set.directionalWidth_def]; nlinarith
      rw [Convex.inradius_def]
      linarith [csSup_le h_ne fun r ⟨hr, x, _, hsub⟩ ↦ (show r ≤ Set.minimalWidth P / 2 by
        have hmin : 2 * r ≤ Set.minimalWidth P := le_csInf
          ⟨_, f₀, mem_sphere_zero_iff_norm.mpr hf₀, rfl⟩ fun _ ⟨f, hf, hfeq⟩ ↦
            hfeq ▸ hbw r hr x hsub f (mem_sphere_zero_iff_norm.mp hf)
        linarith)]
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    rw [Set.minimalWidth_def, Set.sphere_strongDual_eq_empty_of_subsingleton, image_empty,
      Real.sInf_empty, inradius_zero_of_subsingleton, mul_zero]

/-- In a finite-dimensional real normed space, `closure P` has the same inradius as `P`. -/
theorem inradius_closure_eq [FiniteDimensional ℝ E] {P : Set E} (hP : Convex ℝ P) :
    Convex.inradius (closure P) = Convex.inradius P := by
  by_cases hint : (interior P).Nonempty
  · rw [← inradius_interior_eq (closure P), ← inradius_interior_eq P,
      hP.interior_closure_eq_interior_of_nonempty_interior hint]
  · have hspan : affineSpan ℝ P ≠ ⊤ := mt hP.interior_nonempty_iff_affineSpan_eq_top.mpr hint
    have hcl_sub := closure_minimal (subset_affineSpan ℝ P)
      (affineSpan ℝ P).isClosed_of_finiteDimensional
    have hspan_cl : affineSpan ℝ (closure P) ≠ ⊤ := fun htop ↦ hspan <| top_unique <|
      htop ▸ (affineSpan_mono ℝ hcl_sub).trans_eq (AffineSubspace.affineSpan_coe _)
    rw [← inradius_interior_eq (closure P), ← inradius_interior_eq P,
      Set.not_nonempty_iff_eq_empty.mp
        (mt hP.closure.interior_nonempty_iff_affineSpan_eq_top.mp hspan_cl),
      Set.not_nonempty_iff_eq_empty.mp hint]

/-- Every bounded set in a proper real normed space with nonempty interior admits an inscribed
closed ball of radius `Convex.inradius P` contained in `closure P`, centered at a point of `P`. -/
theorem exists_closedBall_subset_closure_inradius [ProperSpace E] {P : Set E}
    (hbdd : Bornology.IsBounded P) (hint : (interior P).Nonempty) :
    ∃ x₀ ∈ P, Metric.closedBall x₀ (Convex.inradius P) ⊆ closure P := by
  by_cases hE : Nontrivial E
  · have hbdd_int := hbdd.subset (interior_subset (s := P))
    obtain ⟨x₀, hx₀, hball⟩ := Convex.exists_ball_subset_inradius isOpen_interior hint hbdd_int
    have hr_pos := Convex.inradius_pos_of_isOpen isOpen_interior hint hbdd_int
    rw [inradius_interior_eq] at hr_pos hball
    exact ⟨x₀, interior_subset hx₀, closure_ball x₀ hr_pos.ne' ▸
      closure_minimal ((hball.trans interior_subset).trans subset_closure) isClosed_closure⟩
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE; obtain ⟨x₀, hx₀⟩ := hint
    exact ⟨x₀, interior_subset hx₀, by
      rw [inradius_zero_of_subsingleton, Metric.closedBall_zero]
      exact Set.singleton_subset_iff.mpr (subset_closure (interior_subset hx₀))⟩
end InradiusBridge
end Convex

/-! ### 3. Steinhagen's theorem -/
section SteinhagenHelpers
private lemma steinhagen_factor_mono {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    (if Odd m then 2 * Real.sqrt (m : ℝ) else 2 * ((m : ℝ) + 1) / Real.sqrt ((m : ℝ) + 2)) ≤
    (if Odd d then 2 * Real.sqrt (d : ℝ) else 2 * ((d : ℝ) + 1) / Real.sqrt ((d : ℝ) + 2)) := by
  let f (k : ℕ) : ℝ :=
    if Odd k then 2 * Real.sqrt (k : ℝ) else 2 * ((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 2)
  have hstep (k : ℕ) (hk : 1 ≤ k) : f k ≤ f (k + 1) := by
    have hf_nn (j : ℕ) : 0 ≤ f j := by dsimp only [f]; split_ifs <;> positivity
    refine (sq_le_sq₀ (hf_nn k) (hf_nn (k + 1))).mp ?_; by_cases hodd : Odd k
    · have hev : ¬ Odd (k + 1) := by rw [Nat.odd_add]; simpa using hodd
      dsimp only [f]; simp only [hodd, hev, ite_true, ite_false, mul_pow, div_pow, Nat.cast_add,
        Nat.cast_one]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        le_div_iff₀ (by positivity)]; nlinarith
    · have hodd1 : Odd (k + 1) := by rw [Nat.odd_add]; simpa using hodd
      dsimp only [f]; simp only [hodd, hodd1, ite_true, ite_false, div_pow, mul_pow, Nat.cast_add,
        Nat.cast_one]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        div_le_iff₀ (by positivity)]; nlinarith
  change f m ≤ f d; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmd; clear hmd
  induction t with | zero => simp | succ t ih => exact ih.trans (hstep (m + t) (by omega))

private lemma steinhagen_choose_sum_identity (m p : ℕ) (hm : 1 ≤ m) (hp1 : 1 ≤ p) (hpm : p ≤ m) :
    (m : ℝ) * (m + 1 : ℝ) * ((Nat.choose (m - 1) (p - 1) : ℕ) : ℝ) =
      (p : ℝ) * ((m + 1 - p : ℕ) : ℝ) * ((Nat.choose (m + 1) p : ℕ) : ℝ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp1
  have h2 : Nat.choose (m - 1) q * m = Nat.choose m q * (m - q) := by
    have h := Nat.choose_mul_succ_eq (m - 1) q; rwa [Nat.sub_add_cancel hm] at h
  have hnat : m * (m + 1) * Nat.choose (m - 1) q =
      (q + 1) * (m + 1 - (q + 1)) * Nat.choose (m + 1) (q + 1) := by
    rw [show m + 1 - (q + 1) = m - q by omega]
    calc m * (m + 1) * Nat.choose (m - 1) q = (m + 1) * (Nat.choose (m - 1) q * m) := by ring
      _ = (m + 1) * Nat.choose m q * (m - q) := by rw [h2]; ring
      _ = (q + 1) * (m - q) * Nat.choose (m + 1) (q + 1) := by
          rw [Nat.add_one_mul_choose_eq m q]; ring
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast [show q + 1 ≤ m + 1 by omega] at hcast ⊢; simpa [Nat.add_sub_cancel] using hcast

private lemma steinhagen_powersetCard_norm_sq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {m p : ℕ} (hm : 1 ≤ m) (hp1 : 1 ≤ p)
    (hcard : Fintype.card ι = m + 1) {z : ι → E} (hz : ∀ i, ‖z i‖ = 1)
    {w : ι → ℝ} (hzero : ∑ i, w i • z i = 0) :
    (∑ A ∈ (Finset.univ : Finset ι).powersetCard p, ‖∑ i ∈ A, w i • z i‖ ^ 2) =
      ((Nat.choose (m - 1) (p - 1) : ℕ) : ℝ) * ∑ i : ι, w i ^ 2 := by
  classical
  let S := (Finset.univ : Finset ι).powersetCard p; let g (i j : ι) := ⟪w i • z i, w j • z j⟫
  have hnorm_sum (A : Finset ι) : ‖∑ i ∈ A, w i • z i‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, if i ∈ A ∧ j ∈ A then g i j else 0 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have h1 (i : ι) : (if i ∈ A then ∑ j ∈ A, g i j else 0) =
        ∑ j : ι, if i ∈ A ∧ j ∈ A then g i j else 0 := by
      by_cases hi : i ∈ A <;> simp [hi, Finset.sum_ite_mem]
    simp_rw [← h1, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_sum]
  let cDiag : ℝ := (Nat.choose m (p - 1) : ℝ)
  let cOff : ℝ := if p = 1 then 0 else (Nat.choose (m - 1) (p - 2) : ℝ)
  have hcount (i j : ι) :
      ((S.filter (fun A ↦ i ∈ A ∧ j ∈ A)).card : ℝ) = if i = j then cDiag else cOff := by
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      rw [show S.filter (fun A ↦ i ∈ A ∧ i ∈ A) = S.filter ({i} ⊆ ·) by
          ext; simp [Finset.singleton_subset_iff],
        Finset.card_filter_powersetCard_subset {i} Finset.univ p (Finset.subset_univ _)
          (by simp [hp1]), Finset.card_univ, hcard, Finset.card_singleton, Nat.add_sub_cancel]
    · simp only [hij, ite_false, cOff]; split_ifs with hp
      · subst hp; rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A hA ⟨hi, hj⟩
        have := Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
        rw [Finset.card_pair hij, (Finset.mem_powersetCard.mp hA).2] at this; omega
      · rw [show S.filter (fun A ↦ i ∈ A ∧ j ∈ A) = S.filter ({i, j} ⊆ ·) by
            ext; simp [Finset.insert_subset_iff],
          Finset.card_filter_powersetCard_subset {i, j} Finset.univ p (Finset.subset_univ _)
            (by rw [Finset.card_pair hij]; omega),
          Finset.card_univ, hcard, Finset.card_pair hij, show m + 1 - 2 = m - 1 by omega]
  have hdiff_c : cDiag - cOff = ((Nat.choose (m - 1) (p - 1) : ℕ) : ℝ) := by
    dsimp only [cDiag, cOff]; split_ifs with hp; · subst hp; simp
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ p)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega,
      show m' + 1 - 1 = m' by omega]
    have hc := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_succ m' r); push_cast at hc; linarith
  have hdiag_sum : ∑ i : ι, g i i = ∑ i : ι, w i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    dsimp only [g]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hz i]; ring
  have htot : ∑ i : ι, ∑ j : ι, g i j = 0 := by
    simpa [hnorm_sum Finset.univ] using
      (by rw [hzero, norm_zero, zero_pow two_ne_zero] : ‖∑ i : ι, w i • z i‖ ^ 2 = 0)
  calc ∑ A ∈ S, ‖∑ i ∈ A, w i • z i‖ ^ 2
      = ∑ i : ι, ∑ j : ι, ∑ A ∈ S, if i ∈ A ∧ j ∈ A then g i j else 0 := by
          rw [Finset.sum_congr rfl fun A _ ↦ hnorm_sum A, Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, ((if i = j then cDiag - cOff else 0) * g i j + cOff * g i j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount i j]
            split_ifs <;> ring
    _ = (cDiag - cOff) * ∑ i : ι, g i i + cOff * ∑ i : ι, ∑ j : ι, g i j := by
          simp_rw [Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true, ← Finset.mul_sum]
    _ = ((Nat.choose (m - 1) (p - 1) : ℕ) : ℝ) * ∑ i : ι, w i ^ 2 := by
          rw [hdiag_sum, htot, mul_zero, add_zero, hdiff_c]

private lemma steinhagen_exists_subset_norm_sq_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card ι = m + 1) {z : ι → E} (hz : ∀ i, ‖z i‖ = 1)
    {w : ι → ℝ} (hw_sum : ∑ i, w i = 1) (hzero : ∑ i, w i • z i = 0) :
    ∃ A : Finset ι, 1 ≤ (if Odd m then 4 * (m : ℝ)
      else 4 * ((m : ℝ) + 1) ^ 2 / ((m : ℝ) + 2)) * ‖∑ i ∈ A, w i • z i‖ ^ 2 := by
  let p : ℕ := (m + 1) / 2; have hp1 : 1 ≤ p := by omega
  let S := (Finset.univ : Finset ι).powersetCard p
  have hS_ne : S.Nonempty := by rw [Finset.powersetCard_nonempty, Finset.card_univ, hcard]; omega
  have hS_card : (S.card : ℝ) = ((Nat.choose (m + 1) p : ℕ) : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ, hcard]
  have hS_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  have hcs : ((m : ℝ) + 1)⁻¹ ≤ ∑ i : ι, w i ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w)
    rw [hw_sum, one_pow, Finset.card_univ, hcard, Nat.cast_add, Nat.cast_one] at h1
    exact (inv_le_iff_one_le_mul₀' (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr h1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have havg_ge : (p : ℝ) * ((m + 1 - p : ℕ) : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) ^ 2) ≤
      (∑ A ∈ S, ‖∑ i ∈ A, w i • z i‖ ^ 2) / (S.card : ℝ) := by
    rw [le_div_iff₀ hS_pos]
    calc (p : ℝ) * ((m + 1 - p : ℕ) : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) ^ 2) * (S.card : ℝ)
        = (p : ℝ) * ((m + 1 - p : ℕ) : ℝ) * ((Nat.choose (m + 1) p : ℕ) : ℝ) /
            ((m : ℝ) * ((m : ℝ) + 1) ^ 2) := by rw [hS_card]; ring
      _ = ((Nat.choose (m - 1) (p - 1) : ℕ) : ℝ) * ((m : ℝ) + 1)⁻¹ := by
            rw [← steinhagen_choose_sum_identity m p hm hp1 (by omega)]
            field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
      _ ≤ ∑ A ∈ S, ‖∑ i ∈ A, w i • z i‖ ^ 2 := by
            rw [steinhagen_powersetCard_norm_sq_sum hm hp1 hcard hz hzero]
            exact mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)
  obtain ⟨A, -, hA_max⟩ := S.exists_max_image (fun A ↦ ‖∑ i ∈ A, w i • z i‖ ^ 2) hS_ne
  have hA_norm : (p : ℝ) * ((m + 1 - p : ℕ) : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) ^ 2) ≤
      ‖∑ i ∈ A, w i • z i‖ ^ 2 := havg_ge.trans <| (div_le_iff₀ hS_pos).mpr <|
    (Finset.sum_le_sum fun B hB ↦ hA_max B hB).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  refine ⟨A, ?_⟩; by_cases hodd : Odd m
  · simp only [hodd, ite_true]; rcases hodd with ⟨k, rfl⟩
    rw [show 2 * k + 1 + 1 - p = k + 1 by dsimp [p]; omega,
      show p = k + 1 by dsimp [p]; omega] at hA_norm
    push_cast at hA_norm ⊢; rw [div_le_iff₀ (by positivity)] at hA_norm
    have hk2 : (0 : ℝ) < (2 * (k : ℝ) + 1 + 1) ^ 2 := by positivity
    nlinarith [show 4 * ((k : ℝ) + 1) ^ 2 = (2 * (k : ℝ) + 1 + 1) ^ 2 by ring]
  · simp only [hodd, ite_false]; obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [show k + k + 1 - p = k + 1 by dsimp [p]; omega, show p = k by dsimp [p]; omega] at hA_norm
    push_cast at hA_norm ⊢; rw [div_le_iff₀ (by positivity)] at hA_norm
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left (by nlinarith) hk_pos

private lemma zero_mem_convexHull_support_contact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {P : Set E} (hP : Convex ℝ P) (hbdd : Bornology.IsBounded P) (hint : (interior P).Nonempty)
    (K : ConvexBody E) (hK_coe : (K : Set E) = closure P)
    (hball_sub : Metric.closedBall (0 : E) (Convex.inradius P) ⊆ (K : Set E)) :
    (0 : E) ∈ convexHull ℝ
      {u ∈ Metric.sphere (0 : E) 1 | K.innerSupportFun u = Convex.inradius P} := by
  let r : ℝ := Convex.inradius P
  let S : Set E := {u ∈ Metric.sphere (0 : E) 1 | K.innerSupportFun u = r}
  have hr_pos : 0 < r := by
    dsimp only [r]; rw [← Convex.inradius_interior_eq P]
    exact Convex.inradius_pos_of_isOpen isOpen_interior hint (hbdd.subset interior_subset)
  have hK_ge (u : E) (hu : u ∈ Metric.sphere (0 : E) 1) : r ≤ K.innerSupportFun u := by
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hmem : r • u ∈ (K : Set E) := hball_sub <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, hu1, mul_one]
    have hinner := K.inner_le_innerSupportFun u hmem
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu1, one_pow, mul_one] at hinner
  have hcont : Continuous K.innerSupportFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩)
      fun u v ↦ by
        rw [Real.dist_eq, K.innerSupportFun_eq_supportFun_toDual u,
          K.innerSupportFun_eq_supportFun_toDual v, dist_eq_norm]
        exact (K.abs_supportFun_sub_le _ _).trans_eq <| by
          rw [← map_sub (InnerProductSpace.toDual ℝ E), LinearIsometryEquiv.norm_map]; rfl)
    |>.continuous
  have hinradius_contra (c : E) (r' : ℝ) (hr' : r < r')
      (hsup : ∀ u ∈ Metric.sphere (0 : E) 1, ⟪c, u⟫ + r' ≤ K.innerSupportFun u) : False := by
    have hB_sub : (ConvexBody.closedBall c _ (by linarith : 0 ≤ r') : Set E) ⊆ (K : Set E) :=
      ConvexBody.coe_subset_iff_forall_supportFun_le.mpr fun f ↦ by
        by_cases hf : f = 0; · simp [hf]
        have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
        let u : E := ‖f‖⁻¹ • (InnerProductSpace.toDual ℝ E).symm f
        have hu : u ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le),
            LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hf_pos.ne']
        have hf_eq : f = ‖f‖ • InnerProductSpace.toDual ℝ E u := by
          simp [u, smul_smul, mul_inv_cancel₀ hf_pos.ne']
        have hfc : f c = ‖f‖ * ⟪c, u⟫ := by
          conv_lhs => rw [hf_eq]
          rw [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm]
        have hKf : K.supportFun f = ‖f‖ * K.innerSupportFun u := by
          conv_lhs => rw [hf_eq]
          rw [K.supportFun_smul_of_nonneg _ hf_pos.le, K.innerSupportFun_eq_supportFun_toDual]
        nlinarith [ConvexBody.supportFun_closedBall c (by linarith : 0 ≤ r') f,
          mul_le_mul_of_nonneg_left (hsup u hu) hf_pos.le]
    have hball_P : Metric.ball c r' ⊆ P := fun y hy ↦ interior_subset <|
      hP.interior_closure_eq_interior_of_nonempty_interior hint ▸ interior_mono
        (by simpa [hK_coe] using hB_sub : Metric.closedBall c r' ⊆ closure P)
        (Metric.ball_subset_interior_closedBall hy)
    have hr_le : r' ≤ sSup {t : ℝ | 0 < t ∧ ∃ x ∈ P, Metric.ball x t ⊆ P} := le_csSup
      ⟨Metric.diam P / 2, fun t ⟨_, _, _, h⟩ ↦
        by linarith [Convex.two_mul_le_diam_of_ball_subset hbdd h]⟩
      ⟨by linarith, c, hball_P (Metric.mem_ball_self (by linarith)), hball_P⟩
    rw [← Convex.inradius_def] at hr_le; change r' ≤ r at hr_le; linarith
  by_contra h0_notMem; rcases S.eq_empty_or_nonempty with hS_emp | ⟨s₀, hs₀⟩
  · obtain ⟨x₁, hx₁⟩ := exists_ne (0 : E)
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      ⟨‖x₁‖⁻¹ • x₁, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx₁)⟩ hcont.continuousOn
    exact hinradius_contra 0 (K.innerSupportFun u₀)
      (lt_of_le_of_ne (hK_ge u₀ hu₀) fun heq ↦ hS_emp.subset ⟨hu₀, heq.symm⟩)
      fun u hu ↦ by simpa using hmin hu
  · have hS_cpt : IsCompact S := (isCompact_sphere (0 : E) 1).inter_right
      (isClosed_eq hcont (continuous_const (y := r)))
    obtain ⟨f, u, hfu_0, hfu_S⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ S) hS_cpt.convexHull.isClosed h0_notMem
    rw [map_zero] at hfu_0; have hfs₀ : u < f s₀ := hfu_S s₀ (subset_convexHull ℝ S hs₀)
    let v : E := (InnerProductSpace.toDual ℝ E).symm f; have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have hf0 : f = 0 := by simpa [v] using congrArg (InnerProductSpace.toDual ℝ E) hv0
      rw [hf0, zero_apply] at hfs₀; linarith
    let e : E := ‖v‖⁻¹ • v; have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hv_ne
    let δ : ℝ := u / ‖v‖; have hδ_pos : 0 < δ := div_pos hfu_0 (norm_pos_iff.mpr hv_ne)
    have hS_sep (w : E) (hw : w ∈ S) : δ ≤ ⟪w, e⟫ := by
      have hfw : f w = ⟪w, v⟫ := by
        rw [← (InnerProductSpace.toDual ℝ E).apply_symm_apply f,
          InnerProductSpace.toDual_apply_apply, real_inner_comm]
      dsimp only [e, δ]; rw [real_inner_smul_right, ← hfw, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hfu_S w (subset_convexHull ℝ S hw)).le
        (inv_nonneg.mpr (norm_nonneg v))
    let U₂ : Set E := {w ∈ Metric.sphere (0 : E) 1 | ⟪w, e⟫ ≤ δ / 2}
    have hU₂_cpt : IsCompact U₂ := (isCompact_sphere (0 : E) 1).inter_right
      (isClosed_le (continuous_id.inner continuous_const : Continuous fun w : E ↦ ⟪w, e⟫)
        continuous_const)
    obtain ⟨η, hη_pos, hU₂_ge⟩ : ∃ η : ℝ, 0 < η ∧ ∀ w ∈ U₂, r + η ≤ K.innerSupportFun w := by
      rcases U₂.eq_empty_or_nonempty with hU₂_emp | hU₂_ne
      · exact ⟨1, zero_lt_one, fun w hw ↦ False.elim (hU₂_emp.subset hw)⟩
      · obtain ⟨w₀, hw₀, hmin⟩ := hU₂_cpt.exists_isMinOn hU₂_ne hcont.continuousOn
        have hlt : r < K.innerSupportFun w₀ := lt_of_le_of_ne (hK_ge w₀ hw₀.1) fun heq ↦ by
          linarith [hS_sep w₀ ⟨hw₀.1, heq.symm⟩, hw₀.2]
        exact ⟨K.innerSupportFun w₀ - r, sub_pos.mpr hlt, fun w hw ↦ by
          have hle : K.innerSupportFun w₀ ≤ K.innerSupportFun w := hmin hw; linarith⟩
    let t : ℝ := η / 2; have ht_pos : 0 < t := half_pos hη_pos
    refine hinradius_contra ((-t) • e) (r + min (η / 2) (t * (δ / 2)))
      (by linarith [lt_min (half_pos hη_pos) (mul_pos ht_pos (half_pos hδ_pos))]) fun w hw ↦ ?_
    rw [show ⟪(-t) • e, w⟫ = -(t * ⟪w, e⟫) by rw [real_inner_smul_left, real_inner_comm]; ring]
    by_cases hwU₂ : ⟪w, e⟫ ≤ δ / 2
    · have hcs : -⟪w, e⟫ ≤ 1 := (neg_le_abs _).trans <| (abs_real_inner_le_norm w e).trans_eq <|
        by rw [mem_sphere_zero_iff_norm.mp hw, he_norm, mul_one]
      have h1 : -(t * ⟪w, e⟫) ≤ t := by nlinarith
      dsimp only [t] at h1 ⊢
      linarith [min_le_left (η / 2) ((η / 2) * (δ / 2)), hU₂_ge w ⟨hw, hwU₂⟩]
    · push Not at hwU₂; linarith [min_le_right (η / 2) (t * (δ / 2)),
        mul_le_mul_of_nonneg_left hwU₂.le ht_pos.le, hK_ge w hw]
end SteinhagenHelpers

namespace Convex
section SteinhagenTheorem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- **Steinhagen's theorem** for bounded convex sets in finite-dimensional Euclidean spaces. -/
theorem steinhagen {P : Set E} (hbdd : Bornology.IsBounded P) (hP : Convex ℝ P) :
    Set.minimalWidth P ≤ (if Odd (Module.finrank ℝ E) then 2 * Real.sqrt (Module.finrank ℝ E : ℝ)
      else 2 * ((Module.finrank ℝ E : ℝ) + 1) / Real.sqrt ((Module.finrank ℝ E : ℝ) + 2)) *
        Convex.inradius P := by
  classical
  let d : ℕ := Module.finrank ℝ E; by_cases hd0 : d = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    rw [Set.minimalWidth_def, Set.sphere_strongDual_eq_empty_of_subsingleton, image_empty,
      Real.sInf_empty]; refine mul_nonneg ?_ (Convex.inradius_nonneg P); split_ifs <;> positivity
  · have : Nontrivial E := by
      by_contra h; rw [not_nontrivial_iff_subsingleton] at h
      exact hd0 Module.finrank_zero_of_subsingleton
    by_cases hint : (interior P).Nonempty
    · obtain ⟨x₀, hx₀, hball_sub⟩ := Convex.exists_closedBall_subset_closure_inradius hbdd hint
      let P₀ : Set E := (-x₀) +ᵥ P; have hne₀ : P₀.Nonempty := ⟨0, ⟨x₀, hx₀, by simp⟩⟩
      have hint₀ : (interior P₀).Nonempty := by
        obtain ⟨y, hy⟩ := hint; refine ⟨-x₀ + y, ?_⟩
        rw [show interior ((-x₀) +ᵥ P) = (-x₀) +ᵥ interior P from
          (Homeomorph.addLeft (-x₀)).image_interior P |>.symm]; exact ⟨y, hy, rfl⟩
      let K₀ : ConvexBody E := (hP.vadd (-x₀)).closureBody (hbdd.vadd (-x₀)) hne₀
      have hball_sub₀ : Metric.closedBall (0 : E) (Convex.inradius P₀) ⊆ (K₀ : Set E) := by
        rw [Convex.inradius_vadd, show (K₀ : Set E) = closure P₀ from rfl]; intro y hy
        rw [show closure ((-x₀) +ᵥ P) = (-x₀) +ᵥ closure P from
          (Homeomorph.addLeft (-x₀)).image_closure P |>.symm]
        exact ⟨x₀ + y, hball_sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy),
          by simp [vadd_eq_add]⟩
      obtain ⟨ι, _, z, w, hzS, haff, hw_pos, hw_sum, hzero⟩ :=
        eq_pos_convex_span_of_mem_convexHull (zero_mem_convexHull_support_contact
          (hP.vadd (-x₀)) (hbdd.vadd (-x₀)) hint₀ K₀ rfl hball_sub₀)
      have hz_norm (i : ι) : ‖z i‖ = 1 := mem_sphere_zero_iff_norm.mp (hzS (mem_range_self i)).1
      have hz_sup (i : ι) : K₀.innerSupportFun (z i) = Convex.inradius P₀ :=
        (hzS (mem_range_self i)).2
      have hcard_ge2 : 2 ≤ Fintype.card ι := by
        by_contra hlt; rcases (by omega : Fintype.card ι = 0 ∨ Fintype.card ι = 1) with h0 | h1
        · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0; simp at hw_sum
        · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
          have hw1 : w i₀ = 1 :=
            (Fintype.sum_eq_single i₀ fun j hj ↦ absurd (hi₀ j) hj).symm.trans hw_sum
          have hz0 : z i₀ = 0 := by
            simpa [hw1] using (Fintype.sum_eq_single i₀ (f := fun i ↦ w i • z i)
              fun j hj ↦ absurd (hi₀ j) hj).symm.trans hzero
          exact (zero_ne_one (α := ℝ)) (by simpa [hz0] using hz_norm i₀)
      have hcard_le : Fintype.card ι ≤ d + 1 :=
        haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let m : ℕ := Fintype.card ι - 1; have hm1 : 1 ≤ m := by omega
      obtain ⟨A, hA⟩ := steinhagen_exists_subset_norm_sq_ge hm1
        (by omega : Fintype.card ι = m + 1) hz_norm hw_sum hzero
      let vA : E := ∑ i ∈ A, w i • z i; let r : ℝ := Convex.inradius P
      have hr_eq : Convex.inradius P₀ = r := Convex.inradius_vadd (-x₀) P
      have hwidth_vA : K₀.minimalWidth * ‖vA‖ ≤ r := by
        by_cases hvA0 : vA = 0
        · rw [hvA0, norm_zero, mul_zero]; exact Convex.inradius_nonneg P
        · have hvA_pos : 0 < ‖vA‖ := norm_pos_iff.mpr hvA0; let u : E := ‖vA‖⁻¹ • vA
          have hsub_bound (T : Finset ι) (vT : E) (hvT : vT = ∑ i ∈ T, w i • z i) :
              K₀.innerSupportFun (‖vA‖⁻¹ • vT) ≤ ‖vA‖⁻¹ * ((∑ i ∈ T, w i) * r) := by
            rw [K₀.innerSupportFun_le_iff]; intro x hx
            calc ⟪x, ‖vA‖⁻¹ • vT⟫ = ‖vA‖⁻¹ * ∑ i ∈ T, w i * ⟪x, z i⟫ := by
                  rw [real_inner_smul_right, hvT, inner_sum]; congr 1
                  exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
              _ ≤ ‖vA‖⁻¹ * ∑ i ∈ T, w i * r := mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                    (by simpa [hz_sup i, hr_eq] using K₀.inner_le_innerSupportFun (z i) hx)
                    (hw_pos i).le) (inv_nonneg.mpr hvA_pos.le)
              _ = ‖vA‖⁻¹ * ((∑ i ∈ T, w i) * r) := by rw [← Finset.sum_mul]
          have hmin_le : K₀.minimalWidth ≤ K₀.innerSupportFun u + K₀.innerSupportFun (-u) := by
            have hu1 : ‖InnerProductSpace.toDual ℝ E u‖ = 1 := by
              rw [LinearIsometryEquiv.norm_map]; exact norm_smul_inv_norm hvA0
            simpa [ConvexBody.width_def, K₀.innerSupportFun_eq_supportFun_toDual, map_neg] using
              K₀.minimalWidth_le_width hu1
          have hnsA := hsub_bound Aᶜ (-vA)
            (eq_neg_of_add_eq_zero_right ((Finset.sum_add_sum_compl A _).trans hzero)).symm
          rw [show ‖vA‖⁻¹ • (-vA) = -u by simp [u, smul_neg]] at hnsA
          have hmin_bound : K₀.minimalWidth ≤ ‖vA‖⁻¹ * r := by
            calc K₀.minimalWidth ≤ K₀.innerSupportFun u + K₀.innerSupportFun (-u) := hmin_le
              _ ≤ ‖vA‖⁻¹ * ((∑ i ∈ A, w i) * r) + ‖vA‖⁻¹ * ((∑ i ∈ Aᶜ, w i) * r) :=
                  add_le_add (hsub_bound A vA rfl) hnsA
              _ = ‖vA‖⁻¹ * r := by
                  rw [← mul_add, ← add_mul, (Finset.sum_add_sum_compl A w).trans hw_sum, one_mul]
          exact (mul_le_mul_of_nonneg_right hmin_bound hvA_pos.le).trans_eq
            (by field_simp [hvA_pos.ne'])
      let cm : ℝ :=
        if Odd m then 2 * Real.sqrt (m : ℝ) else 2 * ((m : ℝ) + 1) / Real.sqrt ((m : ℝ) + 2)
      have hcm_sq : cm ^ 2 =
          if Odd m then 4 * (m : ℝ) else 4 * ((m : ℝ) + 1) ^ 2 / ((m : ℝ) + 2) := by
        dsimp only [cm]; split_ifs
        · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
        · rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hsq_bound : K₀.minimalWidth ^ 2 ≤ (cm * r) ^ 2 :=
        (le_mul_of_one_le_right (sq_nonneg _) (hcm_sq ▸ hA)).trans_eq (by ring) |>.trans
          ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg K₀.minimalWidth_nonneg
            (norm_nonneg _)) hwidth_vA 2) (sq_nonneg cm)).trans_eq (by ring))
      have hmw_le_m : K₀.minimalWidth ≤ cm * r := by
        have hcm_nn : 0 ≤ cm := by dsimp only [cm]; split_ifs <;> positivity
        nlinarith [K₀.minimalWidth_nonneg, mul_nonneg hcm_nn (Convex.inradius_nonneg P)]
      rw [← Set.minimalWidth_vadd hbdd (-x₀), ← Set.minimalWidth_closure P₀,
        ← Convex.coe_closureBody (hP.vadd (-x₀)) (hbdd.vadd (-x₀)) hne₀, Set.minimalWidth_coe]
      exact hmw_le_m.trans (mul_le_mul_of_nonneg_right (steinhagen_factor_mono hm1 (by omega))
        (Convex.inradius_nonneg P))
    · rw [Set.minimalWidth_eq_zero_of_affineSpan_ne_top hbdd
        (mt hP.interior_nonempty_iff_affineSpan_eq_top.mpr hint)]
      refine mul_nonneg ?_ (Convex.inradius_nonneg P); split_ifs <;> positivity

/-- **Steinhagen's theorem (odd dimension)**: $w_{\min}(P) \le 2 \sqrt{d}\, r(P)$. -/
theorem steinhagen_odd {P : Set E} (hbdd : Bornology.IsBounded P) (hP : Convex ℝ P)
    (hodd : Odd (Module.finrank ℝ E)) :
    Set.minimalWidth P ≤ 2 * Real.sqrt (Module.finrank ℝ E : ℝ) * Convex.inradius P := by
  simpa [hodd] using steinhagen hbdd hP

/-- **Steinhagen's theorem (even dimension)** for bounded convex sets. -/
theorem steinhagen_even {P : Set E} (hbdd : Bornology.IsBounded P) (hP : Convex ℝ P)
    (heven : Even (Module.finrank ℝ E)) :
    Set.minimalWidth P ≤ 2 * ((Module.finrank ℝ E : ℝ) + 1) /
      Real.sqrt ((Module.finrank ℝ E : ℝ) + 2) * Convex.inradius P := by
  simpa [Nat.not_odd_iff_even.mpr heven] using steinhagen hbdd hP

/-- **Steinhagen's inradius lower bound (odd dimension)**. -/
theorem steinhagen_inradius_odd {P : Set E} (hbdd : Bornology.IsBounded P) (hP : Convex ℝ P)
    (hodd : Odd (Module.finrank ℝ E)) :
    Set.minimalWidth P / (2 * Real.sqrt (Module.finrank ℝ E : ℝ)) ≤ Convex.inradius P := by
  have : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
  rw [div_le_iff₀ (by positivity), mul_comm (Convex.inradius P)]
  exact steinhagen_odd hbdd hP hodd

/-- **Steinhagen's inradius lower bound (even dimension)**. -/
theorem steinhagen_inradius_even {P : Set E} (hbdd : Bornology.IsBounded P) (hP : Convex ℝ P)
    (heven : Even (Module.finrank ℝ E)) :
    Real.sqrt ((Module.finrank ℝ E : ℝ) + 2) / (2 * ((Module.finrank ℝ E : ℝ) + 1)) *
        Set.minimalWidth P ≤ Convex.inradius P := by
  have hst := steinhagen_even hbdd hP heven
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hst; linarith

/-- **Steinhagen's theorem (inradius lower-bound form)**. -/
theorem steinhagen_inradius {P : Set E} (hbdd : Bornology.IsBounded P) (hP : Convex ℝ P) :
    (if Odd (Module.finrank ℝ E) then (2 * Real.sqrt (Module.finrank ℝ E : ℝ))⁻¹
      else Real.sqrt ((Module.finrank ℝ E : ℝ) + 2) /
        (2 * ((Module.finrank ℝ E : ℝ) + 1))) * Set.minimalWidth P ≤ Convex.inradius P := by
  by_cases hodd : Odd (Module.finrank ℝ E)
  · simp only [hodd, ite_true, inv_mul_eq_div]; exact steinhagen_inradius_odd hbdd hP hodd
  · simp only [hodd, ite_false]
    exact steinhagen_inradius_even hbdd hP (Nat.not_odd_iff_even.mp hodd)
end SteinhagenTheorem
end Convex

namespace ConvexBody
section SteinhagenConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- **Steinhagen's theorem for convex bodies (odd dimension)**. -/
theorem minimalWidth_le_steinhagen_odd (K : ConvexBody E) (hodd : Odd (Module.finrank ℝ E)) :
    K.minimalWidth ≤ 2 * Real.sqrt (Module.finrank ℝ E : ℝ) * Convex.inradius (K : Set E) :=
  Set.minimalWidth_coe K ▸ Convex.steinhagen_odd K.isBounded K.convex hodd

/-- **Steinhagen's theorem for convex bodies (even dimension)**. -/
theorem minimalWidth_le_steinhagen_even (K : ConvexBody E) (heven : Even (Module.finrank ℝ E)) :
    K.minimalWidth ≤ 2 * ((Module.finrank ℝ E : ℝ) + 1) /
      Real.sqrt ((Module.finrank ℝ E : ℝ) + 2) * Convex.inradius (K : Set E) :=
  Set.minimalWidth_coe K ▸ Convex.steinhagen_even K.isBounded K.convex heven

/-- **Steinhagen's theorem for convex bodies**: upper bound on `K.minimalWidth`. -/
theorem minimalWidth_le_steinhagen (K : ConvexBody E) :
    K.minimalWidth ≤ (if Odd (Module.finrank ℝ E) then 2 * Real.sqrt (Module.finrank ℝ E : ℝ)
      else 2 * ((Module.finrank ℝ E : ℝ) + 1) / Real.sqrt ((Module.finrank ℝ E : ℝ) + 2)) *
        Convex.inradius (K : Set E) :=
  Set.minimalWidth_coe K ▸ Convex.steinhagen K.isBounded K.convex

/-- **Steinhagen's theorem for convex bodies (inradius lower-bound form)**. -/
theorem le_inradius_steinhagen (K : ConvexBody E) :
    (if Odd (Module.finrank ℝ E) then (2 * Real.sqrt (Module.finrank ℝ E : ℝ))⁻¹
      else Real.sqrt ((Module.finrank ℝ E : ℝ) + 2) /
        (2 * ((Module.finrank ℝ E : ℝ) + 1))) * K.minimalWidth ≤ Convex.inradius (K : Set E) :=
  Set.minimalWidth_coe K ▸ Convex.steinhagen_inradius K.isBounded K.convex
end SteinhagenConvexBody
end ConvexBody

/-! ### 4. Regular `d`-simplex tight frame, exact minimal width, and sharpness witnesses -/
namespace Affine.Simplex
section RegularSimplexGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- In an equilateral $n$-simplex, `s.maxEdgeLength` equals every edge distance $d(v_i, v_j)$ for
distinct indices $i \ne j$. -/
theorem Equilateral.maxEdgeLength_eq_dist {n : ℕ} {s : Affine.Simplex ℝ E n}
    (hs : s.Equilateral) {i j : Fin (n + 1)} (hij : i ≠ j) :
    s.maxEdgeLength = dist (s.points i) (s.points j) := by
  rcases hs with ⟨a, ha⟩; refine le_antisymm ?_ (s.dist_points_le_maxEdgeLength i j)
  rw [maxEdgeLength_def, vertexMaxEdgeLength_le_iff]; intro p q
  by_cases hpq : p = q; · subst hpq; simp
  · exact ((ha p q hpq).trans (ha i j hij).symm).le

private lemma equilateral_dist_point_centroid_sq_of_const {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {m : ℕ}
    {s : Affine.Simplex ℝ P m} {a : ℝ}
    (ha : ∀ i j : Fin (m + 1), i ≠ j → dist (s.points i) (s.points j) = a) (k : Fin (m + 1)) :
    dist (s.points k) s.centroid ^ 2 = ((m : ℝ) / (2 * (m : ℝ) + 2)) * a ^ 2 := by
  let u : Fin (m + 1) → V := fun i ↦ s.points i -ᵥ s.centroid
  let S : ℝ := ∑ j : Fin (m + 1), ‖u j‖ ^ 2; have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hrow (i : Fin (m + 1)) : ((m : ℝ) + 1) * ‖u i‖ ^ 2 + S = (m : ℝ) * a ^ 2 := by
    have hlhs : ∑ j : Fin (m + 1), dist (s.points i) (s.points j) ^ 2 = (m : ℝ) * a ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), dist_self, sq, mul_zero, zero_add,
        Finset.sum_congr rfl fun j hj ↦ by rw [ha i j (Finset.ne_of_mem_erase hj).symm],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, add_tsub_cancel_right, nsmul_eq_mul]
    have hrhs : ∑ j : Fin (m + 1), dist (s.points i) (s.points j) ^ 2 =
        ((m : ℝ) + 1) * ‖u i‖ ^ 2 + S := by
      have hexp (j : Fin (m + 1)) :
          dist (s.points i) (s.points j) ^ 2 = ‖u i‖ ^ 2 + ‖u j‖ ^ 2 - 2 * ⟪u i, u j⟫ := by
        rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right (s.points i) (s.points j)
          s.centroid, norm_sub_sq_real]; dsimp only [u]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← Finset.mul_sum, ← inner_sum]; dsimp only [u]
      rw [s.centroid_weighted_vsub_eq_zero, inner_zero_right, mul_zero, sub_zero]
    linarith
  have hsum_rows : 2 * (((m : ℝ) + 1) * S) = ((m : ℝ) + 1) * ((m : ℝ) * a ^ 2) := by
    calc 2 * (((m : ℝ) + 1) * S) = ∑ i : Fin (m + 1), (((m : ℝ) + 1) * ‖u i‖ ^ 2 + S) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
      _ = ((m : ℝ) + 1) * ((m : ℝ) * a ^ 2) := by
          rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hS : S = (m : ℝ) * a ^ 2 / 2 := by
    have := mul_left_cancel₀ hm1_pos.ne' (by linarith :
      ((m : ℝ) + 1) * (2 * S) = ((m : ℝ) + 1) * ((m : ℝ) * a ^ 2)); linarith
  have hk_row := hrow k; rw [hS] at hk_row; rw [dist_eq_norm_vsub V]
  refine mul_left_cancel₀ hm1_pos.ne' ?_
  rw [show (2 * (m : ℝ) + 2) = 2 * ((m : ℝ) + 1) by ring]; field_simp [hm1_pos.ne']; linarith

private lemma sum_sub_centroid_eq_zero {n : ℕ} (s : Affine.Simplex ℝ E n) :
    ∑ i : Fin (n + 1), (s.points i - s.centroid) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, s.centroid_eq_smul_sum, smul_smul, Nat.cast_add, Nat.cast_one,
    mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), one_smul, sub_self]

/-- Every vertex of an equilateral $n$-simplex lies at squared distance `n/(2*(n+1)) * L^2`. -/
theorem Equilateral.norm_sq_sub_centroid {n : ℕ} {s : Affine.Simplex ℝ E n}
    (hs : s.Equilateral) (i : Fin (n + 1)) :
    ‖s.points i - s.centroid‖ ^ 2 = (n : ℝ) / (2 * ((n : ℝ) + 1)) * s.maxEdgeLength ^ 2 := by
  rw [← dist_eq_norm, equilateral_dist_point_centroid_sq_of_const (V := E)
    (fun p q hpq ↦ (hs.maxEdgeLength_eq_dist hpq).symm) i]; ring

/-- Distinct vertices of an equilateral $n$-simplex have inner product `-L^2/(2*(n+1))`. -/
theorem Equilateral.inner_sub_centroid_of_ne {n : ℕ} {s : Affine.Simplex ℝ E n}
    (hs : s.Equilateral) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ⟪s.points i - s.centroid, s.points j - s.centroid⟫ =
      -(s.maxEdgeLength ^ 2 / (2 * ((n : ℝ) + 1))) := by
  have hsub := norm_sub_sq_real (s.points i - s.centroid) (s.points j - s.centroid)
  rw [show (s.points i - s.centroid) - (s.points j - s.centroid) = s.points i - s.points j by
      abel, ← dist_eq_norm, ← hs.maxEdgeLength_eq_dist hij, hs.norm_sq_sub_centroid i,
    hs.norm_sq_sub_centroid j] at hsub
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)] at hsub ⊢; linarith

private lemma equilateral_inradius_eq {n : ℕ} [NeZero n] {s : Affine.Simplex ℝ E n}
    (hs : s.Equilateral) :
    s.inradius = s.maxEdgeLength / Real.sqrt (2 * (n : ℝ) * ((n : ℝ) + 1)) := by
  have hL {p q : Fin (n + 1)} (hpq : p ≠ q) :
      dist (s.points p) (s.points q) = s.maxEdgeLength := (hs.maxEdgeLength_eq_dist hpq).symm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hheight (i : Fin (n + 1)) :
      s.height i = Real.sqrt (((n : ℝ) + 1) / (2 * (n : ℝ))) * s.maxEdgeLength := by
    have hdist_i (j : Fin (n - 1 + 1)) :
        dist ((s.faceOpposite i).points j) (s.points i) = s.maxEdgeLength := by
      rw [faceOpposite_point_eq_point_succAbove]; exact hL (Fin.succAbove_ne i _)
    have hface_dist (p q : Fin (n - 1 + 1)) (hpq : p ≠ q) :
        dist ((s.faceOpposite i).points p) ((s.faceOpposite i).points q) = s.maxEdgeLength := by
      rw [faceOpposite_point_eq_point_succAbove, faceOpposite_point_eq_point_succAbove]
      exact hL (Fin.succAbove_right_injective.ne (Fin.cast_injective _ |>.ne hpq))
    have hcirc : (s.faceOpposite i).circumcenter = (s.faceOpposite i).centroid :=
      ((s.faceOpposite i).eq_circumcenter_of_dist_eq (s.faceOpposite i).centroid_mem_affineSpan
        (r := Real.sqrt (((n - 1 : ℕ) : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) + 2)) * s.maxEdgeLength)
        fun j ↦ by rw [← Real.sqrt_sq dist_nonneg, equilateral_dist_point_centroid_sq_of_const
          (V := E) hface_dist j, Real.sqrt_mul (by positivity),
          Real.sqrt_sq s.maxEdgeLength_nonneg]).symm
    have hfoot : s.altitudeFoot i = s.faceOppositeCentroid i := by
      rw [altitudeFoot,
        (s.faceOpposite i).orthogonalProjection_eq_circumcenter_of_dist_eq hdist_i,
        hcirc, faceOppositeCentroid]
    have hratio : s.height i = (((n : ℝ) + 1) / (n : ℝ)) * dist (s.points i) s.centroid := by
      rw [height, hfoot, s.dist_point_faceOppositeCentroid i, s.dist_point_centroid i]
      field_simp [hn_pos.ne']
    rw [hratio, ← Real.sqrt_sq dist_nonneg, dist_eq_norm, hs.norm_sq_sub_centroid i,
      Real.sqrt_mul (by positivity), Real.sqrt_sq s.maxEdgeLength_nonneg, ← mul_assoc]
    congr 1; rw [← Real.sqrt_sq (div_pos hn1_pos hn_pos).le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp [hn_pos.ne', hn1_pos.ne']
  have hsum : ∑ i : Fin (n + 1), s.excenterWeightsUnnorm ∅ i =
      ((n : ℝ) + 1) / (Real.sqrt (((n : ℝ) + 1) / (2 * (n : ℝ))) * s.maxEdgeLength) := by
    simp_rw [excenterWeightsUnnorm_empty_apply, hheight, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  rw [inradius_eq_abs_inv_sum, abs_of_pos (inv_pos.mpr s.sum_excenterWeightsUnnorm_empty_pos),
    hsum, inv_div, div_eq_div_iff hn1_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
    mul_right_comm, ← Real.sqrt_mul (by positivity),
    show (((n : ℝ) + 1) / (2 * (n : ℝ))) * (2 * (n : ℝ) * ((n : ℝ) + 1)) = ((n : ℝ) + 1) ^ 2
      by field_simp [hn_pos.ne'], Real.sqrt_sq hn1_pos.le, mul_comm]

/-- **Tight-frame identity for regular simplices**. -/
theorem Equilateral.sum_inner_sub_centroid_sq {d : ℕ} [NeZero d] (hd : Module.finrank ℝ E = d)
    (s : Affine.Simplex ℝ E d) (hs : s.Equilateral) (u : E) :
    ∑ i : Fin (d + 1), ⟪s.points i - s.centroid, u⟫ ^ 2 =
      (s.maxEdgeLength ^ 2 / 2) * ‖u‖ ^ 2 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hd ▸ NeZero.pos d)
  let v : Fin (d + 1) → E := fun i ↦ s.points i - s.centroid
  let T : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑ i : Fin (d + 1), ⟪v i, x⟫ • v i
      map_add' := fun x y ↦ by simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp_rw [real_inner_smul_right, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  let S : E →ₗ[ℝ] E := (s.maxEdgeLength ^ 2 / 2) • LinearMap.id
  have hTv (j : Fin (d + 1)) : T (v j) = S (v j) := by
    have hother : ∑ i ∈ Finset.univ.erase j, v i = -v j := eq_neg_of_add_eq_zero_left <|
      (Finset.sum_erase_add Finset.univ v (Finset.mem_univ j)).trans s.sum_sub_centroid_eq_zero
    calc T (v j) = ⟪v j, v j⟫ • v j + ∑ i ∈ Finset.univ.erase j, ⟪v i, v j⟫ • v i := by
          dsimp [T]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      _ = ((d : ℝ) / (2 * ((d : ℝ) + 1)) * s.maxEdgeLength ^ 2) • v j +
            (-(s.maxEdgeLength ^ 2 / (2 * ((d : ℝ) + 1)))) • ∑ i ∈ Finset.univ.erase j, v i := by
          congr 1; · rw [real_inner_self_eq_norm_sq, hs.norm_sq_sub_centroid j]
          · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
              rw [hs.inner_sub_centroid_of_ne (Finset.ne_of_mem_erase hi)]
      _ = S (v j) := by rw [hother, smul_neg, neg_smul, neg_neg, ← add_smul,
          show (d : ℝ) / (2 * ((d : ℝ) + 1)) * s.maxEdgeLength ^ 2 +
            s.maxEdgeLength ^ 2 / (2 * ((d : ℝ) + 1)) = s.maxEdgeLength ^ 2 / 2 by
              field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]]; rfl
  have hdir : (affineSpan ℝ (Set.range s.points)).direction = ⊤ :=
    direction_affineSpan ℝ (Set.range s.points) ▸
      s.independent.vectorSpan_eq_top_of_card_eq_finrank_add_one (by rw [Fintype.card_fin, hd])
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    refine (le_antisymm (Submodule.span_le.mpr ?_) ?_).trans hdir
    · rintro _ ⟨i, rfl⟩
      exact AffineSubspace.vsub_mem_direction (s.mem_affineSpan_range i) s.centroid_mem_affineSpan
    · rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ s.points 0,
        Submodule.span_le]; rintro _ ⟨i, rfl⟩; dsimp only
      rw [vsub_eq_sub, show s.points i - s.points 0 = v i - v 0 by dsimp [v]; abel]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨0, rfl⟩)
  have hinner := congrArg (fun x ↦ ⟪x, u⟫) <| Submodule.span_induction (p := fun x _ ↦ T x = S x)
    (by rintro _ ⟨j, rfl⟩; exact hTv j) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun _ _ _ hx ↦ by rw [map_smul, map_smul, hx]) (hspan.symm ▸ Submodule.mem_top : u ∈ _)
  change ⟪∑ i : Fin (d + 1), ⟪v i, u⟫ • v i, u⟫ = ⟪(s.maxEdgeLength ^ 2 / 2) • u, u⟫ at hinner
  rw [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, sq]).trans hinner

/-- For any full-dimensional $d$-simplex `s`, `Convex.inradius s.closedSimplex = s.inradius`. -/
theorem inradius_closedSimplex_eq {d : ℕ} [NeZero d] (hd : Module.finrank ℝ E = d)
    (s : Affine.Simplex ℝ E d) : Convex.inradius s.closedSimplex = s.inradius := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hd ▸ NeZero.pos d)
  have : Nontrivial E := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact NeZero.ne d (hd.symm.trans Module.finrank_zero_of_subsingleton)
  have hdir_top : (affineSpan ℝ (Set.range s.points)).direction = ⊤ :=
    direction_affineSpan ℝ (Set.range s.points) ▸
      s.independent.vectorSpan_eq_top_of_card_eq_finrank_add_one (by rw [Fintype.card_fin, hd])
  have hspan_top : affineSpan ℝ (Set.range s.points) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    simpa using AffineSubspace.vadd_mem_of_mem_direction
      (hdir_top ▸ Submodule.mem_top : x -ᵥ s.points 0 ∈ _) (s.mem_affineSpan_range 0)
  have hS_bdd : BddAbove {r : ℝ | 0 < r ∧ ∃ x ∈ s.closedSimplex,
      Metric.ball x r ⊆ s.closedSimplex} := ⟨Metric.diam s.closedSimplex / 2, fun r ⟨_, _, _, h⟩ ↦
    by linarith [Convex.two_mul_le_diam_of_ball_subset s.isCompact_closedSimplex.isBounded h]⟩
  refine le_antisymm ?_ ?_
  · rcases Set.eq_empty_or_nonempty
        {r : ℝ | 0 < r ∧ ∃ x ∈ s.closedSimplex, Metric.ball x r ⊆ s.closedSimplex} with h | hne
    · rw [Convex.inradius_def, h, Real.sSup_empty]; exact s.inradius_pos.le
    · rw [Convex.inradius_def]; refine csSup_le hne fun r ⟨hr, x, _, hball⟩ ↦
        PaperLib.Affine.Simplex.le_inradius_of_closedBall_inter_subset_closedInterior s (p := x)
          (by rw [hspan_top]; trivial) fun y ⟨hy, _⟩ ↦ ?_
      rw [← s.closedSimplex_eq_closedInterior]; rw [← closure_ball x hr.ne'] at hy
      exact closure_minimal hball s.isClosed_closedSimplex hy
  · have hball_sub : Metric.ball s.incenter s.inradius ⊆ s.closedSimplex := fun x hx ↦ by
      rw [s.closedSimplex_eq_closedInterior,
        PaperLib.Affine.Simplex.mem_closedInterior_iff_forall_signedInfDist_nonneg s]
      refine ⟨by rw [hspan_top]; trivial, fun i ↦ ?_⟩
      have hsd_eq : s.signedInfDist i =
          signedDist (s.points i -ᵥ s.altitudeFoot i) (s.altitudeFoot i) := by
        simpa [Affine.Simplex.signedInfDist, Affine.Simplex.altitudeFoot,
          Affine.Simplex.orthogonalProjectionSpan, Affine.Simplex.range_faceOpposite_points] using
          AffineSubspace.signedInfDist_eq_signedDist_of_mem
            (s := affineSpan ℝ (s.points '' {i}ᶜ)) (p := s.points i)
            (s.altitudeFoot_mem_affineSpan_image_compl i)
      have hdiff : |s.signedInfDist i x - s.signedInfDist i s.incenter| ≤ dist x s.incenter := by
        rw [hsd_eq, signedDist_triangle_left, dist_comm x s.incenter]
        exact abs_signedDist_le_dist _ s.incenter x
      linarith [(abs_le.mp hdiff).1, s.signedInfDist_incenter i, Metric.mem_ball.mp hx]
    rw [Convex.inradius_def]
    exact le_csSup hS_bdd ⟨s.inradius_pos, s.incenter, s.closedSimplex_eq_closedInterior ▸
      s.interior_subset_closedInterior s.incenter_mem_interior, hball_sub⟩

private lemma equilateral_inner_directionalWidth_eq [CompleteSpace E] {d : ℕ}
    (s : Affine.Simplex ℝ E d) (u : E) :
    sSup ((fun x : E ↦ ⟪x, u⟫) '' s.closedSimplex) +
        sSup ((fun x : E ↦ ⟪x, -u⟫) '' s.closedSimplex) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (d + 1) ↦ ⟪s.points i - s.centroid, u⟫) -
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (d + 1) ↦ ⟪s.points i - s.centroid, u⟫) := by
  let v : Fin (d + 1) → E := fun i ↦ s.points i - s.centroid
  let f : StrongDual ℝ E := InnerProductSpace.toDual ℝ E u
  have hf (x : E) : f x = ⟪x, u⟫ := by rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hnf (x : E) : (-f) x = -⟪x, u⟫ := by rw [neg_apply, hf]
  have hrange : Set.range v = (-s.centroid) +ᵥ Set.range s.points := by
    ext y; simp only [mem_range, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    exact ⟨fun ⟨i, hy⟩ ↦ ⟨i, by rw [← hy]; dsimp [v]; abel⟩,
      fun ⟨i, hy⟩ ↦ ⟨i, by dsimp [v]; rw [hy, add_sub_cancel_left]⟩⟩
  have hdw : Set.directionalWidth s.closedSimplex f = Set.directionalWidth (Set.range v) f := by
    rw [s.closedSimplex_def, Set.directionalWidth_convexHull,
      ← Set.directionalWidth_vadd (Set.finite_range s.points).isBounded (-s.centroid), ← hrange]
  have hsup_pos : sSup (f '' Set.range v) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (d + 1) ↦ ⟪v i, u⟫) := le_antisymm
    (csSup_le ((Set.range_nonempty v).image f) fun _ ⟨_, ⟨i, rfl⟩, hy⟩ ↦
      hy ▸ by rw [hf]; exact Finset.le_sup' (fun i ↦ ⟪v i, u⟫) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦
      le_csSup ((Set.finite_range v).image f).bddAbove ⟨v i, ⟨i, rfl⟩, hf (v i)⟩)
  have hsup_neg : sSup ((-f) '' Set.range v) =
      -(Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (d + 1) ↦ ⟪v i, u⟫)) := le_antisymm
    (csSup_le ((Set.range_nonempty v).image (-f)) fun _ ⟨_, ⟨i, rfl⟩, hy⟩ ↦ hy ▸ by
      rw [hnf, neg_le_neg_iff]; exact Finset.inf'_le (fun i ↦ ⟪v i, u⟫) (Finset.mem_univ i))
    (neg_le.mpr <| Finset.le_inf' _ _ fun i _ ↦ neg_le.mp <|
      le_csSup ((Set.finite_range v).image (-f)).bddAbove ⟨v i, ⟨i, rfl⟩, hnf (v i)⟩)
  rw [show (fun x : E ↦ ⟪x, u⟫) = f from funext fun x ↦ (hf x).symm,
    show (fun x : E ↦ ⟪x, -u⟫) = -f from funext fun x ↦ by rw [inner_neg_right, ← hnf]; rfl]
  change Set.directionalWidth s.closedSimplex f = _
  rw [hdw, Set.directionalWidth_def, hsup_pos, hsup_neg, sub_eq_add_neg]

private lemma equilateral_inner_directionalWidth_lower_sq {d : ℕ} [NeZero d]
    (hd : Module.finrank ℝ E = d) (s : Affine.Simplex ℝ E d) (hs : s.Equilateral)
    (u : E) (hu : u ∈ Metric.sphere (0 : E) 1) {K : ℝ}
    (hK : ∀ A B : Finset (Fin (d + 1)),
      A.Nonempty → B.Nonempty → A.card + B.card = d + 1 → 4 * ((A.card : ℝ) * (B.card : ℝ)) ≤ K) :
    2 * ((d : ℝ) + 1) * s.maxEdgeLength ^ 2 ≤
      K * (sSup ((fun x : E ↦ ⟪x, u⟫) '' s.closedSimplex) +
        sSup ((fun x : E ↦ ⟪x, -u⟫) '' s.closedSimplex)) ^ 2 := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hd ▸ NeZero.pos d)
  rw [equilateral_inner_directionalWidth_eq]
  let c : Fin (d + 1) → ℝ := fun i ↦ ⟪s.points i - s.centroid, u⟫
  have hc_sum : ∑ i, c i = 0 := by
    dsimp only [c]; rw [← sum_inner, s.sum_sub_centroid_eq_zero, inner_zero_left]
  have hc_sq : ∑ i, c i ^ 2 = s.maxEdgeLength ^ 2 / 2 := by
    simpa [c, mem_sphere_zero_iff_norm.mp hu] using hs.sum_inner_sub_centroid_sq hd s u
  let A : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ 0 ≤ c i)
  let B : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ c i < 0)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hA hB ↦ by
    rw [Finset.mem_filter] at hA hB; linarith
  have hunion : A ∪ B = Finset.univ := by ext i; simp [A, B, le_or_gt 0 (c i)]
  have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hA0 ↦ by
    have hneg (i : Fin (d + 1)) : c i < 0 := (Finset.mem_filter.mp
      (show i ∈ B by simpa [hA0] using (hunion ▸ Finset.mem_univ i : i ∈ A ∪ B))).2
    have hlt := Finset.sum_lt_sum (fun i _ ↦ (hneg i).le) ⟨0, Finset.mem_univ 0, hneg 0⟩
    simp only [Finset.sum_const_zero] at hlt; linarith
  have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hB0 ↦ by
    have hnn (j : Fin (d + 1)) : 0 ≤ c j := (Finset.mem_filter.mp
      (show j ∈ A by simpa [hB0] using (hunion ▸ Finset.mem_univ j : j ∈ A ∪ B))).2
    have h0 : ∀ i, c i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hc_sum i (Finset.mem_univ i)
    have hL : 0 < s.maxEdgeLength := s.maxEdgeLength_pos; simp [h0] at hc_sq; nlinarith
  let S : ℝ := ∑ i ∈ A, c i
  have hS_B : S = -(∑ j ∈ B, c j) := by
    have hsplit := Finset.sum_union hdisj (f := c); rw [hunion, hc_sum] at hsplit; linarith
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty c
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hA_sq : ∑ i ∈ A, c i ^ 2 ≤ M * S := (Finset.sum_le_sum fun i hi ↦ by
    nlinarith [(Finset.mem_filter.mp hi).2, Finset.le_sup' c (Finset.mem_univ i)]).trans_eq
    (Finset.mul_sum A c M).symm
  have hB_sq : ∑ j ∈ B, c j ^ 2 ≤ (-m) * S :=
    (Finset.sum_le_sum (g := fun j ↦ (-m) * (-c j)) fun j hj ↦ by
      nlinarith [(Finset.mem_filter.mp hj).2, Finset.inf'_le c (Finset.mem_univ j)]).trans_eq
      (by rw [← Finset.mul_sum, Finset.sum_neg_distrib, hS_B])
  have hsplit_sq : s.maxEdgeLength ^ 2 / 2 = ∑ i ∈ A, c i ^ 2 + ∑ j ∈ B, c j ^ 2 := by
    rw [← hc_sq, ← Finset.sum_union hdisj, hunion]
  have hpq_sum : A.card + B.card = d + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hS_upper : ((d : ℝ) + 1) * S ^ 2 ≤
      (A.card : ℝ) * (B.card : ℝ) * (s.maxEdgeLength ^ 2 / 2) := by
    have hcast : (A.card : ℝ) + (B.card : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hpq_sum
    have hcsB : S ^ 2 ≤ (B.card : ℝ) * ∑ j ∈ B, c j ^ 2 := by
      simpa [Finset.sum_neg_distrib, hS_B] using sq_sum_le_card_mul_sum_sq (s := B) (f := (-c ·))
    have hsum12 : ((A.card : ℝ) + (B.card : ℝ)) * S ^ 2 ≤
        (A.card : ℝ) * (B.card : ℝ) * (∑ i ∈ A, c i ^ 2 + ∑ j ∈ B, c j ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := A) (f := c))
        (Nat.cast_nonneg B.card), mul_le_mul_of_nonneg_left hcsB (Nat.cast_nonneg A.card)]
    rwa [hcast, ← hsplit_sq] at hsum12
  have hK_AB := hK A B hA_ne hB_ne hpq_sum
  have hsq1 : (s.maxEdgeLength ^ 2 / 2) ^ 2 ≤ (M - m) ^ 2 * S ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) (by linarith :
      s.maxEdgeLength ^ 2 / 2 ≤ (M - m) * S) 2
  have hmul1 : ((d : ℝ) + 1) * (s.maxEdgeLength ^ 2 / 2) ^ 2 ≤
      (M - m) ^ 2 * ((A.card : ℝ) * (B.card : ℝ) * (s.maxEdgeLength ^ 2 / 2)) :=
    (mul_le_mul_of_nonneg_left hsq1 (by positivity)).trans_eq (by ring) |>.trans
      (mul_le_mul_of_nonneg_left hS_upper (sq_nonneg _))
  have hL : 0 < s.maxEdgeLength := s.maxEdgeLength_pos
  change 2 * ((d : ℝ) + 1) * s.maxEdgeLength ^ 2 ≤ K * (M - m) ^ 2
  exact le_of_mul_le_mul_right (by
    nlinarith [mul_nonneg (sq_nonneg (M - m)) (by positivity : 0 ≤ s.maxEdgeLength ^ 2 / 2)] :
    (2 * ((d : ℝ) + 1) * s.maxEdgeLength ^ 2) * (s.maxEdgeLength ^ 2 / 2) ≤
      (K * (M - m) ^ 2) * (s.maxEdgeLength ^ 2 / 2)) (by positivity)

private lemma equilateral_minimalWidth_unit_witness [CompleteSpace E] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (hs : s.Equilateral) {p : ℕ} (hp1 : 1 ≤ p) (hpd : p ≤ d) :
    ∃ u₀ : E, ‖u₀‖ = 1 ∧ 0 ≤ sSup ((fun x : E ↦ ⟪x, u₀⟫) '' s.closedSimplex) +
        sSup ((fun x : E ↦ ⟪x, -u₀⟫) '' s.closedSimplex) ∧
      (sSup ((fun x : E ↦ ⟪x, u₀⟫) '' s.closedSimplex) +
          sSup ((fun x : E ↦ ⟪x, -u₀⟫) '' s.closedSimplex)) ^ 2 =
        ((d : ℝ) + 1) / (2 * (p : ℝ) * ((d + 1 - p : ℕ) : ℝ)) * s.maxEdgeLength ^ 2 := by
  let L : ℝ := s.maxEdgeLength; have hL : 0 < L := s.maxEdgeLength_pos
  let v : Fin (d + 1) → E := fun i ↦ s.points i - s.centroid
  let A₀ : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ i.val < p)
  have hA₀_card : A₀.card = p := by
    simpa [Finset.card_range] using Finset.card_bij (s := A₀) (t := Finset.range p)
      (fun i _ ↦ i.val) (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦
        ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
  let w₁ : E := ∑ i ∈ A₀, v i
  have hinner_w₁ (k : Fin (d + 1)) :
      ⟪v k, w₁⟫ = if k ∈ A₀ then ((d + 1 - p : ℕ) : ℝ) / (2 * ((d : ℝ) + 1)) * L ^ 2
        else -((p : ℝ) / (2 * ((d : ℝ) + 1)) * L ^ 2) := by
    dsimp only [w₁]; rw [inner_sum]; have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have hqp : ((d + 1 - p : ℕ) : ℝ) = (d : ℝ) + 1 - (p : ℝ) := by
      push_cast [show p ≤ d + 1 by omega]; rfl
    by_cases hk : k ∈ A₀
    · simp only [hk, ite_true]; rw [← Finset.add_sum_erase A₀ _ hk, real_inner_self_eq_norm_sq,
        hs.norm_sq_sub_centroid k, Finset.sum_congr rfl fun i hi ↦
          hs.inner_sub_centroid_of_ne (Finset.ne_of_mem_erase hi).symm,
        Finset.sum_const, Finset.card_erase_of_mem hk, hA₀_card, nsmul_eq_mul,
        Nat.cast_sub hp1, Nat.cast_one, hqp]; field_simp [hd1]; ring
    · simp only [hk, ite_false]
      rw [Finset.sum_congr rfl fun i hi ↦
          hs.inner_sub_centroid_of_ne (by rintro rfl; exact hk hi),
        Finset.sum_const, hA₀_card, nsmul_eq_mul]; ring
  have hw₁_sq : ‖w₁‖ ^ 2 = (p : ℝ) * ((d + 1 - p : ℕ) : ℝ) / (2 * ((d : ℝ) + 1)) * L ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_congr rfl
        (g := fun _ ↦ ((d + 1 - p : ℕ) : ℝ) / (2 * ((d : ℝ) + 1)) * L ^ 2)
        fun k hk ↦ by simp [hinner_w₁ k, hk], Finset.sum_const, hA₀_card, nsmul_eq_mul]; ring
  have hqp_pos : (0 : ℝ) < ((d + 1 - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1 - p)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by
    have hpos : 0 < (p : ℝ) * ((d + 1 - p : ℕ) : ℝ) / (2 * ((d : ℝ) + 1)) * L ^ 2 := by positivity
    rw [← hw₁_sq, h0, norm_zero, zero_pow two_ne_zero] at hpos; linarith
  let u₀ : E := ‖w₁‖⁻¹ • w₁; refine ⟨u₀, norm_smul_inv_norm hw₁_ne, ?_⟩
  rw [equilateral_inner_directionalWidth_eq]
  let hi : ℝ := ((d + 1 - p : ℕ) : ℝ) / (2 * ((d : ℝ) + 1)) * L ^ 2 / ‖w₁‖
  let lo : ℝ := -((p : ℝ) / (2 * ((d : ℝ) + 1)) * L ^ 2 / ‖w₁‖)
  have hk_val (k : Fin (d + 1)) : ⟪v k, u₀⟫ = if k ∈ A₀ then hi else lo := by
    rw [real_inner_smul_right, hinner_w₁ k]; dsimp only [hi, lo, L]; split_ifs <;> ring
  have hhi_nn : 0 ≤ hi := by dsimp only [hi]; positivity
  have hlo_np : lo ≤ 0 := by dsimp only [lo]; exact neg_nonpos.mpr (by positivity)
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (d + 1) ↦ ⟪v k, u₀⟫) = hi :=
    le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by rw [hk_val k]; split_ifs <;> linarith)
      ((Finset.le_sup' (fun k : Fin (d + 1) ↦ ⟪v k, u₀⟫) (Finset.mem_univ 0)).trans_eq'
        (by simp [hk_val 0, show (0 : Fin (d + 1)) ∈ A₀ from
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩]))
  have hinf_eq : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (d + 1) ↦ ⟪v k, u₀⟫) = lo :=
    le_antisymm ((Finset.inf'_le (fun k : Fin (d + 1) ↦ ⟪v k, u₀⟫) (Finset.mem_univ (Fin.last d)))
      |>.trans_eq (by simp [hk_val (Fin.last d), show Fin.last d ∉ A₀ by simp [A₀]; omega]))
      (Finset.le_inf' _ _ fun k _ ↦ by rw [hk_val k]; split_ifs <;> linarith)
  have hdiff : hi - lo = L ^ 2 / (2 * ‖w₁‖) := by
    dsimp only [hi, lo]; rw [sub_neg_eq_add, ← add_div, ← add_mul, ← add_div,
      show ((d + 1 - p : ℕ) : ℝ) + (p : ℝ) = (d : ℝ) + 1 by
        push_cast [show p ≤ d + 1 by omega]; ring]
    field_simp [(by positivity : (d : ℝ) + 1 ≠ 0), norm_ne_zero_iff.mpr hw₁_ne]
  rw [hsup_eq, hinf_eq, hdiff]; refine ⟨by positivity, ?_⟩; rw [div_pow, mul_pow, hw₁_sq]
  field_simp [hp_pos.ne', hqp_pos.ne', hL.ne', (by positivity : (d : ℝ) + 1 ≠ 0)]; ring

private lemma equilateral_minimalWidth_of_K_and_p {d : ℕ} [NeZero d]
    (hd : Module.finrank ℝ E = d) (s : Affine.Simplex ℝ E d) (hs : s.Equilateral)
    {c K : ℝ} (hc_nn : 0 ≤ c) (hK_pos : 0 < K)
    (hc_sq : c ^ 2 * K = 2 * ((d : ℝ) + 1) * s.maxEdgeLength ^ 2)
    (hK : ∀ A B : Finset (Fin (d + 1)),
      A.Nonempty → B.Nonempty → A.card + B.card = d + 1 → 4 * ((A.card : ℝ) * (B.card : ℝ)) ≤ K)
    {p : ℕ} (hp1 : 1 ≤ p) (hpd : p ≤ d) (hpK : 4 * (p : ℝ) * ((d + 1 - p : ℕ) : ℝ) = K) :
    Set.minimalWidth s.closedSimplex = c := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hd ▸ NeZero.pos d)
  have hlower (u : E) (hu : u ∈ Metric.sphere (0 : E) 1) :
      c ≤ sSup ((fun x : E ↦ ⟪x, u⟫) '' s.closedSimplex) +
        sSup ((fun x : E ↦ ⟪x, -u⟫) '' s.closedSimplex) := by
    have hsq_K := equilateral_inner_directionalWidth_lower_sq hd s hs u hu hK
    set w := sSup ((fun x : E ↦ ⟪x, u⟫) '' s.closedSimplex) +
      sSup ((fun x : E ↦ ⟪x, -u⟫) '' s.closedSimplex)
    have hw_nn : 0 ≤ w := by
      dsimp only [w]; rw [equilateral_inner_directionalWidth_eq]
      linarith [Finset.inf'_le (fun i : Fin (d + 1) ↦ ⟪s.points i - s.centroid, u⟫)
        (Finset.mem_univ 0),
        Finset.le_sup' (fun i : Fin (d + 1) ↦ ⟪s.points i - s.centroid, u⟫) (Finset.mem_univ 0)]
    have hsq : c ^ 2 ≤ w ^ 2 := le_of_mul_le_mul_right (by linarith [hc_sq, hsq_K]) hK_pos
    nlinarith
  obtain ⟨u₀, hu₀_norm, hu₀_nn, hu₀_sq⟩ := equilateral_minimalWidth_unit_witness s hs hp1 hpd
  have hupper_u₀ : sSup ((fun x : E ↦ ⟪x, u₀⟫) '' s.closedSimplex) +
      sSup ((fun x : E ↦ ⟪x, -u₀⟫) '' s.closedSimplex) = c :=
    (sq_eq_sq₀ hu₀_nn hc_nn).mp <| mul_right_cancel₀ hK_pos.ne' <| by
      rw [hu₀_sq, hc_sq, show 2 * (p : ℝ) * ((d + 1 - p : ℕ) : ℝ) = K / 2 by linarith]
      field_simp [hK_pos.ne']
  rw [Set.minimalWidth_eq_sInf_inner]
  exact le_antisymm (csInf_le ⟨c, fun _ ⟨u, hu, h⟩ ↦ h ▸ hlower u hu⟩
      ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀_norm, hupper_u₀⟩)
    (le_csInf ⟨_, u₀, mem_sphere_zero_iff_norm.mpr hu₀_norm, rfl⟩
      fun _ ⟨u, hu, h⟩ ↦ h ▸ hlower u hu)

/-- **Exact minimal width of an odd-dimensional regular $d$-simplex**. -/
theorem Equilateral.minimalWidth_closedSimplex_odd {d : ℕ} [NeZero d]
    (hd : Module.finrank ℝ E = d) (s : Affine.Simplex ℝ E d) (hs : s.Equilateral) (hodd : Odd d) :
    Set.minimalWidth s.closedSimplex = Real.sqrt (2 / ((d : ℝ) + 1)) * s.maxEdgeLength := by
  let p : ℕ := (d + 1) / 2; have hp_eq : 2 * p = d + 1 := by rcases hodd with ⟨k, rfl⟩; omega
  refine equilateral_minimalWidth_of_K_and_p hd s hs (K := ((d : ℝ) + 1) ^ 2)
    (mul_nonneg (Real.sqrt_nonneg _) s.maxEdgeLength_nonneg) (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)])
    (fun A B _ _ hpq ↦ by
      have hcast : (A.card : ℝ) + (B.card : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hpq
      nlinarith [sq_nonneg ((A.card : ℝ) - (B.card : ℝ))]) (p := p) (by omega) (by omega) ?_
  rw [show d + 1 - p = p by omega]
  have hp_real : 2 * (p : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hp_eq
  nlinarith

/-- **Exact minimal width of an even-dimensional regular $d$-simplex**. -/
theorem Equilateral.minimalWidth_closedSimplex_even {d : ℕ} [NeZero d]
    (hd : Module.finrank ℝ E = d) (s : Affine.Simplex ℝ E d) (hs : s.Equilateral)
    (heven : Even d) : Set.minimalWidth s.closedSimplex =
      Real.sqrt (2 * ((d : ℝ) + 1)) / Real.sqrt ((d : ℝ) * ((d : ℝ) + 2)) * s.maxEdgeLength := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let p : ℕ := d / 2
  have hp_eq : 2 * p = d := by rcases heven with ⟨k, rfl⟩; omega
  refine equilateral_minimalWidth_of_K_and_p hd s hs (K := (d : ℝ) * ((d : ℝ) + 2))
    (mul_nonneg (by positivity) s.maxEdgeLength_nonneg) (by positivity)
    (by rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 2 ≠ 0)])
    (fun A B _ _ hpq ↦ by
      have hpq_ne : A.card ≠ B.card := fun heq ↦ by rcases heven with ⟨k, rfl⟩; omega
      have hge1 : (1 : ℝ) ≤ |(A.card : ℝ) - (B.card : ℝ)| := by
        exact_mod_cast Int.one_le_abs
          (sub_ne_zero.mpr (by exact_mod_cast hpq_ne : (A.card : ℤ) ≠ (B.card : ℤ)))
      have hdiff_sq : 1 ≤ ((A.card : ℝ) - (B.card : ℝ)) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hge1 2
      have hcast : (A.card : ℝ) + (B.card : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hpq
      nlinarith)
    (p := p) (by have := NeZero.pos d; omega) (by omega) ?_
  rw [show d + 1 - p = p + 1 by omega]; push_cast
  have hp_real : 2 * (p : ℝ) = (d : ℝ) := by exact_mod_cast hp_eq
  nlinarith

/-- **Exact minimal width of a regular $d$-simplex**. -/
theorem Equilateral.minimalWidth_closedSimplex {d : ℕ} [NeZero d] (hd : Module.finrank ℝ E = d)
    (s : Affine.Simplex ℝ E d) (hs : s.Equilateral) :
    Set.minimalWidth s.closedSimplex = (if Odd d then Real.sqrt (2 / ((d : ℝ) + 1))
      else Real.sqrt (2 * ((d : ℝ) + 1)) / Real.sqrt ((d : ℝ) * ((d : ℝ) + 2))) *
        s.maxEdgeLength := by
  by_cases hodd : Odd d
  · simp only [hodd, ite_true]; exact hs.minimalWidth_closedSimplex_odd hd s hodd
  · simp only [hodd, ite_false]
    exact hs.minimalWidth_closedSimplex_even hd s (Nat.not_odd_iff_even.mp hodd)

/-- Specialization of `Equilateral.minimalWidth_closedSimplex` to unit-edge regular simplices. -/
theorem Equilateral.minimalWidth_closedSimplex_of_maxEdgeLength_eq_one {d : ℕ} [NeZero d]
    (hd : Module.finrank ℝ E = d) (s : Affine.Simplex ℝ E d) (hs : s.Equilateral)
    (hL : s.maxEdgeLength = 1) :
    Set.minimalWidth s.closedSimplex = if Odd d then Real.sqrt (2 / ((d : ℝ) + 1))
      else Real.sqrt (2 * ((d : ℝ) + 1)) / Real.sqrt ((d : ℝ) * ((d : ℝ) + 2)) := by
  rw [hs.minimalWidth_closedSimplex hd s, hL, mul_one]

/-- Every full-dimensional regular $d$-simplex attains equality in Steinhagen's theorem. -/
theorem Equilateral.minimalWidth_closedSimplex_eq_steinhagen {d : ℕ} [NeZero d]
    (hd : Module.finrank ℝ E = d) (s : Affine.Simplex ℝ E d) (hs : s.Equilateral) :
    Set.minimalWidth s.closedSimplex = (if Odd d then 2 * Real.sqrt (d : ℝ)
      else 2 * ((d : ℝ) + 1) / Real.sqrt ((d : ℝ) + 2)) * Convex.inradius s.closedSimplex := by
  rw [hs.minimalWidth_closedSimplex hd s, inradius_closedSimplex_eq hd s,
    equilateral_inradius_eq hs]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  by_cases hodd : Odd d
  · simp only [hodd, ite_true]
    have hfac : Real.sqrt (2 / ((d : ℝ) + 1)) =
        2 * Real.sqrt (d : ℝ) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) + 1)) :=
      (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp <| by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 1 ≠ 0)]
    rw [hfac]; ring
  · simp only [hodd, ite_false]
    have hfac : Real.sqrt (2 * ((d : ℝ) + 1)) / Real.sqrt ((d : ℝ) * ((d : ℝ) + 2)) =
        (2 * ((d : ℝ) + 1) / Real.sqrt ((d : ℝ) + 2)) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) + 1)) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
        rw [div_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 1 ≠ 0),
          (by positivity : (d : ℝ) + 2 ≠ 0)]
    rw [hfac]; ring
end RegularSimplexGeometry
end Affine.Simplex
/-! ### 5. Concrete planar and three-dimensional sharpness witnesses -/
namespace Affine.Triangle
open PaperLib.Affine.Triangle
private lemma maxEdgeLength_equilateralTriangle2D : equilateralTriangle2D.maxEdgeLength = 1 := by
  rw [equilateral_equilateralTriangle2D.maxEdgeLength_eq_dist (by decide : (0 : Fin 3) ≠ 1)]
  exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp <| by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; norm_num [Real.dist_eq]

/-- `equilateralTriangle2D` in $\mathbb{R}^2$ has minimal width `Real.sqrt 3 / 2`. -/
theorem minimalWidth_closedSimplex_equilateralTriangle2D :
    Set.minimalWidth equilateralTriangle2D.closedSimplex = Real.sqrt 3 / 2 := by
  rw [equilateral_equilateralTriangle2D.minimalWidth_closedSimplex_of_maxEdgeLength_eq_one
      finrank_euclideanSpace_fin equilateralTriangle2D maxEdgeLength_equilateralTriangle2D]
  simp only [show ¬ Odd 2 by decide, ite_false]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; norm_num

/-- `equilateralTriangle2D` in $\mathbb{R}^2$ has convex-set inradius `Real.sqrt 3 / 6`. -/
theorem inradius_closedSimplex_equilateralTriangle2D :
    Convex.inradius equilateralTriangle2D.closedSimplex = Real.sqrt 3 / 6 := by
  rw [Affine.Simplex.inradius_closedSimplex_eq finrank_euclideanSpace_fin equilateralTriangle2D,
    Affine.Simplex.equilateral_inradius_eq equilateral_equilateralTriangle2D,
    maxEdgeLength_equilateralTriangle2D]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    norm_num

/-- Planar sharpness witness ($d = 2$): `equilateralTriangle2D` attains Steinhagen equality. -/
theorem steinhagen_equality_equilateralTriangle2D :
    Set.minimalWidth equilateralTriangle2D.closedSimplex =
      3 * Convex.inradius equilateralTriangle2D.closedSimplex := by
  rw [minimalWidth_closedSimplex_equilateralTriangle2D,
    inradius_closedSimplex_equilateralTriangle2D]; ring
end Affine.Triangle
namespace EuclideanGeometry
/-- `EuclideanGeometry.regularTetrahedron` in $\mathbb{R}^3$ is equilateral. -/
theorem equilateral_regularTetrahedron : regularTetrahedron.Equilateral := by
  refine ⟨2 * Real.sqrt 2, fun i j hij ↦ (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hvec (a b : Fin 3 → ℝ) : dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ^ 2 =
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp [Real.dist_eq, sq_abs]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (change dist (WithLp.toLp 2 _) (WithLp.toLp 2 _) ^ 2 = _
       rw [hvec, mul_pow, h2]; norm_num)

/-- `EuclideanGeometry.regularTetrahedron` has edge length `2 * Real.sqrt 2`. -/
theorem maxEdgeLength_regularTetrahedron :
    regularTetrahedron.maxEdgeLength = 2 * Real.sqrt 2 := by
  rw [equilateral_regularTetrahedron.maxEdgeLength_eq_dist (by decide : (0 : Fin 4) ≠ 1)]
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp <| by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num [Real.dist_eq]

/-- `EuclideanGeometry.regularTetrahedron` in $\mathbb{R}^3$ has minimal width `2`. -/
theorem minimalWidth_closedSimplex_regularTetrahedron :
    Set.minimalWidth regularTetrahedron.closedSimplex = 2 := by
  rw [equilateral_regularTetrahedron.minimalWidth_closedSimplex_odd finrank_euclideanSpace_fin
    regularTetrahedron (by decide : Odd 3), maxEdgeLength_regularTetrahedron]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; norm_num

/-- `EuclideanGeometry.regularTetrahedron` in $\mathbb{R}^3$ has convex-set inradius `1 / √3`. -/
theorem inradius_closedSimplex_regularTetrahedron :
    Convex.inradius regularTetrahedron.closedSimplex = 1 / Real.sqrt 3 := by
  rw [Affine.Simplex.inradius_closedSimplex_eq finrank_euclideanSpace_fin regularTetrahedron,
    inradius_regularTetrahedron]

/-- Three-dimensional sharpness witness ($d = 3$): `regularTetrahedron` attains equality. -/
theorem steinhagen_equality_regularTetrahedron :
    Set.minimalWidth regularTetrahedron.closedSimplex =
      2 * Real.sqrt 3 * Convex.inradius regularTetrahedron.closedSimplex := by
  rw [minimalWidth_closedSimplex_regularTetrahedron, inradius_closedSimplex_regularTetrahedron]
  exact ((sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; norm_num).symm
end EuclideanGeometry
