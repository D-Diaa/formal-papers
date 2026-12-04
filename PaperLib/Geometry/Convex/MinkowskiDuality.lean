module

public import PaperLib.Geometry.Convex.Epigraph.Recession
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import TauCeti.Analysis.Convex.Subdifferential

import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Minkowski Duality, Polar–Recession Duality, Iterated Support Faces, and $V$-Polytopes

This module develops extended-real convex analysis and unbounded polyhedral geometry in real
inner product spaces, Hilbert spaces, and finite-dimensional Euclidean spaces:

- **Indicators & extended support functions** (`Convex.indicatorTop`, `Convex.supportFunE`):
  extended-real indicator $\iota_A$ and conjugate $h_A(y) = \sup_{x \in A} \langle x, y \rangle$,
  with closure/hull invariance, Minkowski additivity, positive dilation, and translation.
- **Sublinear lsc functions & Minkowski duality** (`Convex.IsSublinearEReal`,
  `Convex.IsSublinearLsc`, `Convex.minkowskiDualEquiv`): conjugate `h⋆ = indicatorTop (∂h(0))`,
  Fenchel–Moreau bijection, additivity up to closure, and boundedness vs finiteness.
- **Cone polarity, polar–recession duality, & relative interiors** (`Convex.IsSublinearLscOn`,
  `Convex.minkowskiDualConeEquiv`): one-sided cone polarity, $(\overline{\mathrm{dom}(h)})^\circ =
  \mathrm{rec}(K)$, $\overline{\mathrm{dom}(h)} = (\mathrm{rec}(K))^\circ$,
  `intrinsicInterior ℝ (closure D) = intrinsicInterior ℝ D`, and cone-domain Minkowski duality.
- **Iterated support faces & $V$-polytopes** (`Convex.iterSupportFaceSet`, `Convex.IsVPolytope`):
  iterated support faces, Minkowski additivity, and calculus/closedness/recession/witnesses.

## Main declarations

- `Convex.indicatorTop`, `Convex.supportFunE`, `Convex.IsSublinearEReal`, `Convex.IsSublinearLsc`,
  `Convex.IsSublinearLscOn`, `Convex.effectiveDomainPointedCone`, `Convex.minkowskiDualEquiv`,
  `Convex.minkowskiDualConeEquiv`, `Convex.iterSupportFaceSet`, `Convex.IsVPolytope`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Extended-real indicators and support functions -/

section IndicatorTop

variable {E : Type*}

/-- The extended-real indicator function $\iota_A \colon E \to (-\infty, +\infty]$ of a subset
`A ⊆ E`, taking value `0` on `A` and `⊤` off `A`. -/
noncomputable def indicatorTop (A : Set E) (x : E) : EReal := by
  classical exact if x ∈ A then 0 else ⊤

/-- Definitional unfolding of `Convex.indicatorTop`. -/
theorem indicatorTop_def (A : Set E) [DecidablePred (· ∈ A)] :
    indicatorTop A = fun x ↦ if x ∈ A then (0 : EReal) else ⊤ := by
  ext x; dsimp [indicatorTop]; split_ifs <;> rfl

/-- Pointwise evaluation of `Convex.indicatorTop`. -/
theorem indicatorTop_apply (A : Set E) [DecidablePred (· ∈ A)] (x : E) :
    indicatorTop A x = if x ∈ A then (0 : EReal) else ⊤ := by
  dsimp [indicatorTop]; split_ifs <;> rfl

@[simp, grind =] theorem indicatorTop_of_mem {A : Set E} {x : E} (hx : x ∈ A) :
    indicatorTop A x = 0 := by dsimp [indicatorTop]; simp [hx]
@[simp, grind =] theorem indicatorTop_of_notMem {A : Set E} {x : E} (hx : x ∉ A) :
    indicatorTop A x = ⊤ := by dsimp [indicatorTop]; simp [hx]
@[simp, grind =] theorem indicatorTop_eq_zero_iff {A : Set E} {x : E} :
    indicatorTop A x = 0 ↔ x ∈ A := by by_cases hx : x ∈ A <;> simp [hx]
@[simp, grind =] theorem indicatorTop_eq_top_iff {A : Set E} {x : E} :
    indicatorTop A x = ⊤ ↔ x ∉ A := by by_cases hx : x ∈ A <;> simp [hx]
@[simp] theorem indicatorTop_ne_bot (A : Set E) (x : E) :
    indicatorTop A x ≠ ⊥ := by by_cases hx : x ∈ A <;> simp [hx]
theorem indicatorTop_nonneg (A : Set E) (x : E) :
    0 ≤ indicatorTop A x := by by_cases hx : x ∈ A <;> simp [hx]
theorem indicatorTop_empty (x : E) : indicatorTop (∅ : Set E) x = ⊤ := by simp
theorem indicatorTop_univ (x : E) : indicatorTop (Set.univ : Set E) x = 0 := by simp

theorem indicatorTop_le_coe_iff {A : Set E} {x : E} {t : ℝ} :
    indicatorTop A x ≤ (t : EReal) ↔ x ∈ A ∧ 0 ≤ t := by by_cases hx : x ∈ A <;> simp [hx]

theorem indicatorTop_antitone : Antitone (indicatorTop (E := E)) := fun A B hAB x ↦ by
  by_cases hxA : x ∈ A
  · simp [hxA, hAB hxA]
  · by_cases hxB : x ∈ B <;> simp [hxA, hxB]

@[simp]
theorem indicatorTop_le_indicatorTop_iff {A B : Set E} :
    indicatorTop A ≤ indicatorTop B ↔ B ⊆ A := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ indicatorTop_antitone h⟩
  by_contra hxA; have hle := h x; simp [hx, hxA] at hle

theorem indicatorTop_inter (A B : Set E) (x : E) :
    indicatorTop (A ∩ B) x = indicatorTop A x + indicatorTop B x := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

theorem indicatorTop_union (A B : Set E) (x : E) :
    indicatorTop (A ∪ B) x = min (indicatorTop A x) (indicatorTop B x) := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

end IndicatorTop

section IndicatorTopConvexLsc

theorem convex_epigraph_indicatorTop_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Set E) :
    Convex ℝ {p : E × ℝ | indicatorTop A p.1 ≤ (p.2 : EReal)} ↔ Convex ℝ A := by
  have hset : {p : E × ℝ | indicatorTop A p.1 ≤ (p.2 : EReal)} = A ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, t⟩; simp [indicatorTop_le_coe_iff]
  rw [hset]
  refine ⟨fun h x hx y hy a b ha hb hab ↦ ?_, fun h ↦ h.prod (convex_Ici (0 : ℝ))⟩
  exact (h (x := (x, (0 : ℝ))) (y := (y, (0 : ℝ))) ⟨hx, le_rfl⟩ ⟨hy, le_rfl⟩ ha hb hab).1

theorem lowerSemicontinuous_indicatorTop_iff {E : Type*} [TopologicalSpace E] (A : Set E) :
    LowerSemicontinuous (indicatorTop A) ↔ IsClosed A := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  constructor
  · intro h
    have hpre : indicatorTop A ⁻¹' Iic (0 : EReal) = A := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic]
      by_cases hx : x ∈ A <;> simp [hx]
    simpa [hpre] using h 0
  · intro hA y
    induction y with
    | bot =>
      have hpre : indicatorTop A ⁻¹' Iic (⊥ : EReal) = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, indicatorTop_ne_bot,
          Set.mem_empty_iff_false]
      rw [hpre]; exact isClosed_empty
    | coe r =>
      rcases le_or_gt 0 r with hr | hr
      · have hpre : indicatorTop A ⁻¹' Iic (r : EReal) = A := by
          ext x; simp [indicatorTop_le_coe_iff, hr]
        rwa [hpre]
      · have hpre : indicatorTop A ⁻¹' Iic (r : EReal) = ∅ := by
          ext x; simp [indicatorTop_le_coe_iff, hr.not_ge]
        rw [hpre]; exact isClosed_empty
    | top =>
      have hpre : indicatorTop A ⁻¹' Iic (⊤ : EReal) = Set.univ := by ext x; simp
      rw [hpre]; exact isClosed_univ

end IndicatorTopConvexLsc

section SupportFunE

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The extended-real support function $h_A(y) = \sup_{x \in A} \langle x, y \rangle \in
[-\infty, +\infty]$ of a subset `A ⊆ E`, defined as the Legendre–Fenchel conjugate of
`indicatorTop A` with respect to `innerₗ E`. -/
noncomputable def supportFunE (A : Set E) (y : E) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E) (indicatorTop A) y
theorem supportFunE_def (A : Set E) :
    supportFunE A = TauCeti.fenchelConjugate (innerₗ E) (indicatorTop A) := rfl
theorem supportFunE_apply (A : Set E) (y : E) :
    supportFunE A y = TauCeti.fenchelConjugate (innerₗ E) (indicatorTop A) y := rfl

/-- Representation of `Convex.supportFunE` as an extended-real supremum over `x ∈ A`. -/
theorem supportFunE_eq_iSup (A : Set E) (y : E) :
    supportFunE A y = ⨆ (x : E) (_ : x ∈ A), (⟪x, y⟫ : EReal) := by
  rw [supportFunE_apply, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_; by_cases hx : x ∈ A <;> simp [hx]

@[simp, grind =] theorem supportFunE_empty (y : E) :
    supportFunE (∅ : Set E) y = ⊥ := by rw [supportFunE_eq_iSup]; simp
@[simp, grind =] theorem supportFunE_zero_right {A : Set E} (hA : A.Nonempty) :
    supportFunE A 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := hA; rw [supportFunE_eq_iSup]
  refine le_antisymm (iSup₂_le fun _ _ ↦ by simp) ?_
  simpa using le_iSup₂ (f := fun x (_ : x ∈ A) ↦ (⟪x, (0 : E)⟫ : EReal)) x₀ hx₀
theorem inner_le_supportFunE {A : Set E} {x : E} (hx : x ∈ A) (y : E) :
    (⟪x, y⟫ : EReal) ≤ supportFunE A y := by
  rw [supportFunE_eq_iSup]; exact le_iSup₂ (f := fun z (_ : z ∈ A) ↦ (⟪z, y⟫ : EReal)) x hx
theorem supportFunE_ne_bot {A : Set E} (hA : A.Nonempty) (y : E) :
    supportFunE A y ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hA
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (inner_le_supportFunE hx₀ y)
theorem supportFunE_le_iff {A : Set E} {y : E} {a : EReal} :
    supportFunE A y ≤ a ↔ ∀ x ∈ A, (⟪x, y⟫ : EReal) ≤ a := by rw [supportFunE_eq_iSup, iSup₂_le_iff]
@[gcongr] theorem supportFunE_mono {A B : Set E} (hAB : A ⊆ B) (y : E) :
    supportFunE A y ≤ supportFunE B y :=
  supportFunE_le_iff.mpr fun _ hx ↦ inner_le_supportFunE (hAB hx) y

@[simp, grind =]
theorem supportFunE_closure (A : Set E) : supportFunE (closure A) = supportFunE A := by
  ext y; refine le_antisymm ?_ (supportFunE_mono subset_closure y)
  rw [supportFunE_le_iff]
  have hcont : Continuous (fun z : E ↦ (⟪z, y⟫ : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_id.inner continuous_const)
  exact isClosed_le hcont continuous_const |>.closure_subset_iff.mpr
    fun z hz ↦ inner_le_supportFunE hz y

@[simp, grind =]
theorem supportFunE_convexHull (A : Set E) : supportFunE (convexHull ℝ A) = supportFunE A := by
  ext y
  refine le_antisymm ?_ (supportFunE_mono (subset_convexHull ℝ A) y)
  rw [supportFunE_le_iff]
  intro x hx
  induction hsup : supportFunE A y using EReal.rec with
  | bot =>
    have hA : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
      have hle := inner_le_supportFunE ha y
      rw [hsup] at hle; exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
    simp [hA] at hx
  | top => exact le_top
  | coe r =>
    have hconv : Convex ℝ {z : E | ⟪z, y⟫ ≤ r} := by
      convert (convex_Iic r).linear_preimage (innerSL ℝ y).toLinearMap using 1
      ext z; simp [real_inner_comm]
    have hsub : A ⊆ {z : E | ⟪z, y⟫ ≤ r} := fun z hz ↦ by
      have hle := inner_le_supportFunE hz y
      rwa [hsup, EReal.coe_le_coe_iff] at hle
    exact EReal.coe_le_coe_iff.mpr (convexHull_min hsub hconv hx)

/-- Bridge to `ConvexBody.innerSupportFun`: for a convex body `K`, `supportFunE K y` is the
coercion of `K.innerSupportFun y`. -/
theorem supportFunE_coe_convexBody {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : ConvexBody F) (y : F) :
    supportFunE (K : Set F) y = (K.innerSupportFun y : EReal) := by
  refine le_antisymm (supportFunE_le_iff.mpr fun x hx ↦
    EReal.coe_le_coe_iff.mpr (K.inner_le_innerSupportFun y hx)) ?_
  obtain ⟨x, hxK, hxeq⟩ := K.exists_mem_inner_eq_innerSupportFun y
  rw [← hxeq]; exact inner_le_supportFunE hxK y

/-- Extended-real support functions are additive under Minkowski addition for arbitrary sets:
`supportFunE (A + B) y = supportFunE A y + supportFunE B y` (with `⊥ + ⊤ = ⊥`). -/
@[simp, grind =]
theorem supportFunE_add (A B : Set E) (y : E) :
    supportFunE (A + B) y = supportFunE A y + supportFunE B y := by
  rcases A.eq_empty_or_nonempty with rfl | hAne; · simp
  rcases B.eq_empty_or_nonempty with rfl | hBne; · simp
  refine le_antisymm ?_ ?_
  · rw [supportFunE_le_iff]; rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [inner_add_left, EReal.coe_add]
    exact add_le_add (inner_le_supportFunE ha y) (inner_le_supportFunE hb y)
  · rcases eq_or_ne (supportFunE (A + B) y) ⊤ with htop | htop
    · rw [htop]; exact le_top
    obtain ⟨c, hc⟩ : ∃ c : ℝ, supportFunE (A + B) y = c :=
      ⟨(supportFunE (A + B) y).toReal,
        (EReal.coe_toReal htop (supportFunE_ne_bot (hAne.add hBne) y)).symm⟩
    have hA_le : ∀ b ∈ B, supportFunE A y ≤ ((c - ⟪b, y⟫ : ℝ) : EReal) := fun b hb ↦ by
      rw [supportFunE_le_iff]; intro a ha
      have hle := inner_le_supportFunE (Set.add_mem_add ha hb) y
      rw [hc, inner_add_left, EReal.coe_le_coe_iff] at hle
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    obtain ⟨b₀, hb₀⟩ := hBne
    have hA_top : supportFunE A y ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hA_le b₀ hb₀)
    obtain ⟨rA, hrA⟩ : ∃ rA : ℝ, supportFunE A y = rA :=
      ⟨(supportFunE A y).toReal, (EReal.coe_toReal hA_top (supportFunE_ne_bot hAne y)).symm⟩
    have hB_le : supportFunE B y ≤ ((c - rA : ℝ) : EReal) := by
      rw [supportFunE_le_iff]; intro b hb
      have hle := hA_le b hb; rw [hrA, EReal.coe_le_coe_iff] at hle
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    rw [hc, hrA]
    calc (rA : EReal) + supportFunE B y ≤ (rA : EReal) + ((c - rA : ℝ) : EReal) :=
          add_le_add le_rfl hB_le
      _ = (c : EReal) := by rw [← EReal.coe_add]; congr 1; ring

theorem supportFunE_closure_add (A B : Set E) (y : E) :
    supportFunE (closure (A + B)) y = supportFunE A y + supportFunE B y := by
  rw [supportFunE_closure, supportFunE_add]

theorem supportFunE_smul_of_pos {c : ℝ} (hc : 0 < c) (A : Set E) (y : E) :
    supportFunE (c • A) y = (c : EReal) * supportFunE A y := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [EReal.coe_mul_bot_of_pos hc]
  refine le_antisymm ?_ ?_
  · rw [supportFunE_le_iff]; rintro _ ⟨x, hx, rfl⟩
    rw [real_inner_smul_left, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFunE hx y) (EReal.coe_nonneg.mpr hc.le)
  · rw [← EReal.coe_mul_le_coe_mul_iff (inv_pos.mpr hc), ← mul_assoc, ← EReal.coe_mul,
      inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul, supportFunE_le_iff]
    intro x hx
    have hle := inner_le_supportFunE (Set.smul_mem_smul_set (a := c) hx) y
    rw [real_inner_smul_left] at hle
    have hle' := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr (inv_pos.mpr hc).le)
    rwa [← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne'] at hle'

theorem supportFunE_smul_dir_of_pos {c : ℝ} (hc : 0 < c) (A : Set E) (y : E) :
    supportFunE A (c • y) = (c : EReal) * supportFunE A y := by
  rw [← supportFunE_smul_of_pos hc, supportFunE_eq_iSup, supportFunE_eq_iSup]
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun _ hx ↦ ?_)
  · simpa [real_inner_smul_right, ← real_inner_smul_left] using
      le_iSup₂ (f := fun z (_ : z ∈ c • A) ↦ (⟪z, y⟫ : EReal)) (c • x) (Set.smul_mem_smul_set hx)
  · obtain ⟨x, hxA, rfl⟩ := hx
    simpa [real_inner_smul_left, ← real_inner_smul_right] using
      le_iSup₂ (f := fun z (_ : z ∈ A) ↦ (⟪z, c • y⟫ : EReal)) x hxA

theorem supportFunE_vadd (v : E) (A : Set E) (y : E) :
    supportFunE (v +ᵥ A) y = (⟪v, y⟫ : EReal) + supportFunE A y := by
  have hv : v +ᵥ A = ({v} : Set E) + A := by
    ext x; simp only [Set.mem_vadd_set, Set.mem_add, Set.mem_singleton_iff, vadd_eq_add]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨v, rfl, z, hz, h⟩, fun ⟨_, rfl, z, hz, h⟩ ↦ ⟨z, hz, h⟩⟩
  have hs : supportFunE ({v} : Set E) y = (⟪v, y⟫ : EReal) := by rw [supportFunE_eq_iSup]; simp
  rw [hv, supportFunE_add, hs]

end SupportFunE

/-! ### 2. Sublinear lower semicontinuous functions and Minkowski duality -/

section SublinearDefs

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E]

/-- An extended-real function `h : E → EReal` is **sublinear** if it never takes `⊥`, is
positively homogeneous for `c > 0`, and is subadditive. -/
def IsSublinearEReal (h : E → EReal) : Prop :=
  (∀ y, h y ≠ ⊥) ∧
  (∀ c : ℝ, 0 < c → ∀ y, h (c • y) = (c : EReal) * h y) ∧
  (∀ y₁ y₂, h (y₁ + y₂) ≤ h y₁ + h y₂)

/-- Definitional unfolding of `Convex.IsSublinearEReal`. -/
theorem isSublinearEReal_def (h : E → EReal) :
    IsSublinearEReal h = ((∀ y, h y ≠ ⊥) ∧
      (∀ c : ℝ, 0 < c → ∀ y, h (c • y) = (c : EReal) * h y) ∧
      (∀ y₁ y₂, h (y₁ + y₂) ≤ h y₁ + h y₂)) := rfl

@[simp, grind =]
theorem isSublinearEReal_iff {h : E → EReal} :
    IsSublinearEReal h ↔ (∀ y, h y ≠ ⊥) ∧
      (∀ c : ℝ, 0 < c → ∀ y, h (c • y) = (c : EReal) * h y) ∧
      (∀ y₁ y₂, h (y₁ + y₂) ≤ h y₁ + h y₂) := Iff.rfl

theorem IsSublinearEReal.ne_bot {h : E → EReal} (hh : IsSublinearEReal h) (y : E) :
    h y ≠ ⊥ := hh.1 y
theorem IsSublinearEReal.map_smul_pos {h : E → EReal} (hh : IsSublinearEReal h) {c : ℝ}
    (hc : 0 < c) (y : E) : h (c • y) = (c : EReal) * h y := hh.2.1 c hc y
theorem IsSublinearEReal.map_add_le {h : E → EReal} (hh : IsSublinearEReal h) (y₁ y₂ : E) :
    h (y₁ + y₂) ≤ h y₁ + h y₂ := hh.2.2 y₁ y₂

end SublinearDefs

section SublinearModule

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

theorem IsSublinearEReal.map_smul_nonneg {h : E → EReal} (hh : IsSublinearEReal h) (h0 : h 0 = 0)
    {c : ℝ} (hc : 0 ≤ c) (y : E) : h (c • y) = (c : EReal) * h y := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [h0]
  · exact hh.map_smul_pos hc_pos y

theorem IsSublinearEReal.convex_epigraph {h : E → EReal} (hh : IsSublinearEReal h) (h0 : h 0 = 0) :
    Convex ℝ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨y₁, t₁⟩ ht₁ ⟨y₂, t₂⟩ ht₂ a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at ht₁ ht₂ ⊢
  calc h (a • y₁ + b • y₂)
      ≤ h (a • y₁) + h (b • y₂) := hh.map_add_le _ _
    _ = (a : EReal) * h y₁ + (b : EReal) * h y₂ := by
        rw [hh.map_smul_nonneg h0 ha, hh.map_smul_nonneg h0 hb]
    _ ≤ (a : EReal) * (t₁ : EReal) + (b : EReal) * (t₂ : EReal) :=
        add_le_add (mul_le_mul_of_nonneg_left ht₁ (EReal.coe_nonneg.mpr ha))
          (mul_le_mul_of_nonneg_left ht₂ (EReal.coe_nonneg.mpr hb))
    _ = ((a * t₁ + b * t₂ : ℝ) : EReal) := by simp [← EReal.coe_mul, ← EReal.coe_add]

/-- The effective domain `{y | h y ≠ ⊤}` of a sublinear function with `h 0 = 0`, bundled as a
`PointedCone ℝ E`. -/
def effectiveDomainPointedCone {h : E → EReal} (hh : IsSublinearEReal h) (h0 : h 0 = 0) :
    PointedCone ℝ E where
  carrier := {y | h y ≠ ⊤}
  zero_mem' := by simp [h0]
  add_mem' {y₁ y₂} hy₁ hy₂ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hy₁ hy₂) (hh.map_add_le y₁ y₂)
  smul_mem' c y hy := by
    rw [Set.mem_ofPred_eq, ← Nonneg.coe_smul, hh.map_smul_nonneg h0 c.property]
    rcases c.property.eq_or_lt with hc0 | hcpos
    · simp [← hc0]
    · intro heq; apply hy
      calc h y = ((c.1⁻¹ : ℝ) : EReal) * ((c.1 : EReal) * h y) := by
            rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hcpos.ne', EReal.coe_one, one_mul]
        _ = ((c.1⁻¹ : ℝ) : EReal) * ⊤ := by rw [heq]
        _ = ⊤ := EReal.coe_mul_top_of_pos (inv_pos.mpr hcpos)

@[simp, grind =]
theorem coe_effectiveDomainPointedCone {h : E → EReal} (hh : IsSublinearEReal h) (h0 : h 0 = 0) :
    (effectiveDomainPointedCone hh h0 : Set E) = {y | h y ≠ ⊤} := rfl

end SublinearModule

section SublinearLscDefs

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]

/-- An extended-real function `h : E → EReal` is **sublinear and lower semicontinuous** if it
is sublinear (`IsSublinearEReal h`), lower semicontinuous on `E`, and satisfies `h 0 = 0`. -/
def IsSublinearLsc (h : E → EReal) : Prop :=
  IsSublinearEReal h ∧ LowerSemicontinuous h ∧ h 0 = 0
theorem isSublinearLsc_def (h : E → EReal) :
    IsSublinearLsc h = (IsSublinearEReal h ∧ LowerSemicontinuous h ∧ h 0 = 0) := rfl
@[simp, grind =] theorem isSublinearLsc_iff {h : E → EReal} :
    IsSublinearLsc h ↔ IsSublinearEReal h ∧ LowerSemicontinuous h ∧ h 0 = 0 := Iff.rfl
theorem IsSublinearLsc.isSublinearEReal {h : E → EReal} (hh : IsSublinearLsc h) :
    IsSublinearEReal h := hh.1
theorem IsSublinearLsc.lowerSemicontinuous {h : E → EReal} (hh : IsSublinearLsc h) :
    LowerSemicontinuous h := hh.2.1
theorem IsSublinearLsc.map_zero {h : E → EReal} (hh : IsSublinearLsc h) : h 0 = 0 := hh.2.2

/-- An extended-real function `h : E → EReal` is **sublinear and lower semicontinuous with domain
closure `V`** if `IsSublinearLsc h` and `closure {y | h y ≠ ⊤} = V`. -/
def IsSublinearLscOn (V : Set E) (h : E → EReal) : Prop :=
  IsSublinearLsc h ∧ closure {y | h y ≠ ⊤} = V
theorem isSublinearLscOn_def (V : Set E) (h : E → EReal) :
    IsSublinearLscOn V h = (IsSublinearLsc h ∧ closure {y | h y ≠ ⊤} = V) := rfl
@[simp, grind =] theorem isSublinearLscOn_iff {V : Set E} {h : E → EReal} :
    IsSublinearLscOn V h ↔ IsSublinearLsc h ∧ closure {y | h y ≠ ⊤} = V := Iff.rfl
theorem IsSublinearLscOn.isSublinearLsc {V : Set E} {h : E → EReal} (hh : IsSublinearLscOn V h) :
    IsSublinearLsc h := hh.1
theorem IsSublinearLscOn.closure_effectiveDomain {V : Set E} {h : E → EReal}
    (hh : IsSublinearLscOn V h) : closure {y | h y ≠ ⊤} = V := hh.2
theorem IsSublinearLscOn.isClosed_domain {V : Set E} {h : E → EReal} (hh : IsSublinearLscOn V h) :
    IsClosed V := by rw [← hh.closure_effectiveDomain]; exact isClosed_closure

end SublinearLscDefs

section SublinearCalculus

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

theorem isSublinearLsc_zero : IsSublinearLsc (0 : E → EReal) :=
  ⟨⟨fun _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
    lowerSemicontinuous_const, rfl⟩

omit [TopologicalSpace E] in
theorem isSublinearEReal_add {h₁ h₂ : E → EReal} (h₁s : IsSublinearEReal h₁)
    (h₂s : IsSublinearEReal h₂) : IsSublinearEReal (h₁ + h₂) := by
  refine ⟨fun y ↦ EReal.add_ne_bot_iff.mpr ⟨h₁s.ne_bot y, h₂s.ne_bot y⟩, ?_, ?_⟩
  · intro c hc y
    simp only [Pi.add_apply, h₁s.map_smul_pos hc, h₂s.map_smul_pos hc]
    exact (EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc.le)
      (EReal.coe_ne_top c) (h₁ y) (h₂ y)).symm
  · intro y₁ y₂
    calc h₁ (y₁ + y₂) + h₂ (y₁ + y₂)
        ≤ (h₁ y₁ + h₁ y₂) + (h₂ y₁ + h₂ y₂) :=
          add_le_add (h₁s.map_add_le y₁ y₂) (h₂s.map_add_le y₁ y₂)
      _ = (h₁ y₁ + h₂ y₁) + (h₁ y₂ + h₂ y₂) := by ac_rfl

theorem isSublinearLsc_add {h₁ h₂ : E → EReal} (h₁s : IsSublinearLsc h₁)
    (h₂s : IsSublinearLsc h₂) : IsSublinearLsc (h₁ + h₂) :=
  ⟨isSublinearEReal_add h₁s.isSublinearEReal h₂s.isSublinearEReal,
    h₁s.lowerSemicontinuous.add' h₂s.lowerSemicontinuous fun x ↦ EReal.continuousAt_add
      (.inr (h₂s.isSublinearEReal.ne_bot x)) (.inl (h₁s.isSublinearEReal.ne_bot x)),
    by simp [h₁s.map_zero, h₂s.map_zero]⟩

theorem isSublinearLsc_smul_pos {c : ℝ} (hc : 0 < c) {h : E → EReal} (hs : IsSublinearLsc h) :
    IsSublinearLsc (fun y ↦ (c : EReal) * h y) := by
  refine ⟨⟨fun y ↦ ?_, ?_, ?_⟩, ?_, ?_⟩
  · by_contra hbot; dsimp only at hbot
    have h1 : h y = ((c⁻¹ : ℝ) : EReal) * ⊥ := by
      calc h y = ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * h y) := by
            rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
        _ = ((c⁻¹ : ℝ) : EReal) * ⊥ := by rw [hbot]
    rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)] at h1
    exact hs.isSublinearEReal.ne_bot y h1
  · intro a ha y; dsimp only; rw [hs.isSublinearEReal.map_smul_pos ha, mul_left_comm]
  · intro y₁ y₂
    calc (c : EReal) * h (y₁ + y₂)
        ≤ (c : EReal) * (h y₁ + h y₂) :=
          mul_le_mul_of_nonneg_left (hs.isSublinearEReal.map_add_le y₁ y₂)
            (EReal.coe_nonneg.mpr hc.le)
      _ = (c : EReal) * h y₁ + (c : EReal) * h y₂ :=
          EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc.le)
            (EReal.coe_ne_top c) (h y₁) (h y₂)
  · intro y b hb
    have hlt_iff (z : EReal) : ((c⁻¹ : ℝ) : EReal) * b < z ↔ b < (c : EReal) * z := by
      rw [← not_le, ← not_le, not_iff_not, ← EReal.coe_mul_le_coe_mul_iff hc (a := z),
        ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]
    exact (hs.lowerSemicontinuous y (((c⁻¹ : ℝ) : EReal) * b) ((hlt_iff (h y)).mpr hb)).mono
      fun z hz ↦ (hlt_iff (h z)).mp hz
  · simp [hs.map_zero]

theorem isSublinearLsc_indicatorTop_pointedCone {V : PointedCone ℝ E} (hV : IsClosed (V : Set E)) :
    IsSublinearLsc (indicatorTop (V : Set E)) := by
  refine ⟨⟨indicatorTop_ne_bot _, fun c hc y ↦ ?_, fun y₁ y₂ ↦ ?_⟩,
    (lowerSemicontinuous_indicatorTop_iff _).mpr hV, indicatorTop_of_mem V.zero_mem⟩
  · by_cases hy : y ∈ V
    · simp [hy, V.smul_mem hc.le hy]
    · have hcy : c • y ∉ V := fun h ↦ hy (by
        simpa [inv_smul_smul₀ hc.ne'] using V.smul_mem (inv_pos.mpr hc).le h)
      simp [hy, hcy, EReal.coe_mul_top_of_pos hc]
  · by_cases hy₁ : y₁ ∈ V <;> by_cases hy₂ : y₂ ∈ V
    · simp [hy₁, hy₂, V.add_mem hy₁ hy₂]
    all_goals simp [hy₁, hy₂]

end SublinearCalculus

section SublinearWitnesses

theorem isSublinearLsc_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSublinearLsc (fun y : E ↦ (‖y‖ : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, fun c hc y ↦ ?_, fun y₁ y₂ ↦ ?_⟩,
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous, by simp⟩
  · simp [norm_smul, Real.norm_of_nonneg hc.le, EReal.coe_mul]
  · simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using norm_add_le y₁ y₂

theorem not_isSublinearEReal_neg_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ IsSublinearEReal (fun y : E ↦ (-‖y‖ : EReal)) := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hle := h.map_add_le v (-v)
  simp only [add_neg_cancel, norm_zero, EReal.coe_zero, norm_neg] at hle
  have hle' : (0 : ℝ) ≤ -‖v‖ + -‖v‖ :=
    EReal.coe_le_coe_iff.mp (by simpa [← EReal.coe_add] using hle)
  linarith [norm_pos_iff.mpr hv]

theorem not_isSublinearLsc_const_one {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    [TopologicalSpace E] : ¬ IsSublinearLsc (fun _ : E ↦ (1 : EReal)) := fun h ↦ by
  have := h.map_zero; norm_num at this

theorem not_isSublinearLsc_indicatorTop_openBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ¬ IsSublinearLsc (indicatorTop (Metric.ball (0 : E) 1)) := by
  intro h
  have hcl := (lowerSemicontinuous_indicatorTop_iff
    (Metric.ball (0 : E) 1)).mp h.lowerSemicontinuous
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hu_mem : u ∈ closure (Metric.ball (0 : E) 1) := by
    rw [closure_ball (0 : E) one_ne_zero, Metric.mem_closedBall, dist_zero_right, hu]
  rw [hcl.closure_eq, Metric.mem_ball, dist_zero_right, hu] at hu_mem; exact lt_irrefl 1 hu_mem

end SublinearWitnesses

section InnerSubdifferential

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mem_subdifferential_zero_iff {h : E → EReal} (h0 : h 0 = 0) {x : E} :
    x ∈ TauCeti.subdifferential (innerₗ E) h 0 ↔ ∀ y : E, (⟪x, y⟫ : EReal) ≤ h y := by
  rw [TauCeti.mem_subdifferential_iff, h0]
  simp only [ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add, sub_zero,
    innerₗ_apply_apply, true_and]
  exact forall_congr' fun y ↦ by rw [real_inner_comm]
theorem isClosed_subdifferential_zero (h : E → EReal) :
    IsClosed (TauCeti.subdifferential (innerₗ E) h 0) :=
  TauCeti.isClosed_subdifferential (innerₗ E)
    (fun x ↦ (continuous_const.inner continuous_id).congr fun y ↦ (innerₗ_apply_apply x y).symm)
    h 0
theorem convex_subdifferential_zero (h : E → EReal) :
    Convex ℝ (TauCeti.subdifferential (innerₗ E) h 0) :=
  TauCeti.convex_subdifferential (innerₗ E) h 0

theorem subdifferential_zero_smul_pos {h : E → EReal} (h0 : h 0 = 0) {t : ℝ} (ht : 0 < t) :
    TauCeti.subdifferential (innerₗ E) (fun y ↦ (t : EReal) * h y) 0 =
      t • TauCeti.subdifferential (innerₗ E) h 0 := by
  have ht0 : (t : EReal) * h 0 = 0 := by simp [h0]
  ext x; rw [mem_subdifferential_zero_iff ht0, Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne',
    mem_subdifferential_zero_iff h0]
  refine forall_congr' fun y ↦ ?_; rw [real_inner_smul_left, EReal.coe_mul]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · calc ((t⁻¹ : ℝ) : EReal) * (⟪x, y⟫ : EReal)
        ≤ ((t⁻¹ : ℝ) : EReal) * ((t : EReal) * h y) :=
          mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr (inv_pos.mpr ht).le)
      _ = h y := by
          rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht.ne', EReal.coe_one, one_mul]
  · calc (⟪x, y⟫ : EReal) = (t : EReal) * (((t⁻¹ : ℝ) : EReal) * (⟪x, y⟫ : EReal)) := by
          rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht.ne', EReal.coe_one, one_mul]
      _ ≤ (t : EReal) * h y := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr ht.le)

/-- In a finite-dimensional real inner product space, if `h 0 = 0` and `h y ≠ ⊤` everywhere, then
`TauCeti.subdifferential (innerₗ E) h 0` is bounded. -/
theorem isBounded_subdifferential_zero_of_ne_top {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {h : F → EReal}
    (h0 : h 0 = 0) (htop : ∀ y, h y ≠ ⊤) (hbot : ∀ y, h y ≠ ⊥) :
    Bornology.IsBounded (TauCeti.subdifferential (innerₗ F) h 0) := by
  let b := stdOrthonormalBasis ℝ F
  let M : ℝ := ∑ i : Fin (Module.finrank ℝ F),
    (max |(h (b i)).toReal| |(h (-b i)).toReal| + 1) ^ 2
  refine (Metric.isBounded_closedBall (x := (0 : F)) (r := Real.sqrt M)).subset fun x hx ↦ ?_
  rw [mem_subdifferential_zero_iff h0] at hx
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_; rw [← b.sum_sq_norm_inner_right x]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : ⟪b i, x⟫ ≤ (h (b i)).toReal := by
    have := hx (b i); rwa [real_inner_comm,
      ← EReal.coe_toReal (htop (b i)) (hbot (b i)), EReal.coe_le_coe_iff] at this
  have h2 : -⟪b i, x⟫ ≤ (h (-b i)).toReal := by
    have := hx (-b i); rwa [real_inner_comm, inner_neg_left, EReal.coe_neg, ← EReal.coe_neg,
      ← EReal.coe_toReal (htop (-b i)) (hbot (-b i)), EReal.coe_le_coe_iff] at this
  have habs : ‖⟪b i, x⟫‖ ≤ max |(h (b i)).toReal| |(h (-b i)).toReal| + 1 := by
    rw [Real.norm_eq_abs, abs_le]; refine ⟨?_, ?_⟩ <;> linarith [le_abs_self (h (-b i)).toReal,
      le_abs_self (h (b i)).toReal, le_max_left |(h (b i)).toReal| |(h (-b i)).toReal|,
      le_max_right |(h (b i)).toReal| |(h (-b i)).toReal|]
  nlinarith [norm_nonneg ⟪b i, x⟫]

/-- For a sublinear function `h : E → EReal` with `h 0 = 0`, its Legendre–Fenchel conjugate equals
`indicatorTop (TauCeti.subdifferential (innerₗ E) h 0)`. -/
theorem fenchelConjugate_innerₗ_of_isSublinearEReal {h : E → EReal} (hh : IsSublinearEReal h)
    (h0 : h 0 = 0) :
    TauCeti.fenchelConjugate (innerₗ E) h =
      indicatorTop (TauCeti.subdifferential (innerₗ E) h 0) := by
  ext x
  by_cases hx : x ∈ TauCeti.subdifferential (innerₗ E) h 0
  · rw [indicatorTop_of_mem hx, TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun y ↦ ?_) ?_
    · have hy := (mem_subdifferential_zero_iff h0).mp hx y
      rw [real_inner_comm] at hy
      exact EReal.sub_nonpos.mpr (by simpa [innerₗ_apply_apply] using hy)
    · simpa [h0] using le_iSup (fun y ↦ (innerₗ E y x : EReal) - h y) 0
  · rw [indicatorTop_of_notMem hx]
    rw [mem_subdifferential_zero_iff h0] at hx; push Not at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨r, hr⟩ : ∃ r : ℝ, h y = r :=
      ⟨(h y).toReal, (EReal.coe_toReal (ne_top_of_lt hy) (hh.ne_bot y)).symm⟩
    rw [hr, EReal.coe_lt_coe_iff] at hy
    have hδ : 0 < ⟪x, y⟫ - r := sub_pos.mpr hy
    refine (EReal.eq_top_iff_forall_lt _).mpr fun M ↦ ?_
    set t : ℝ := max 1 ((M + 1) / (⟪x, y⟫ - r))
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one M)) ?_
    refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ E) h (t • y) x)
    rw [innerₗ_apply_apply, hh.map_smul_pos ht, hr, real_inner_smul_left, ← EReal.coe_mul,
      ← EReal.coe_sub, EReal.coe_le_coe_iff, real_inner_comm]
    have hmul : M + 1 ≤ t * (⟪x, y⟫ - r) := (div_le_iff₀ hδ).mp (le_max_right _ _)
    linarith

theorem fenchelConjugate_innerₗ_of_isSublinearLsc {h : E → EReal} (hh : IsSublinearLsc h) :
    TauCeti.fenchelConjugate (innerₗ E) h =
      indicatorTop (TauCeti.subdifferential (innerₗ E) h 0) :=
  fenchelConjugate_innerₗ_of_isSublinearEReal hh.isSublinearEReal hh.map_zero

end InnerSubdifferential

/-! ### 3. Minkowski duality on Hilbert spaces -/

section MinkowskiDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem isSublinearLsc_supportFunE {A : Set E} (hA : A.Nonempty) :
    IsSublinearLsc (supportFunE A) :=
  ⟨⟨supportFunE_ne_bot hA, fun c hc y ↦ supportFunE_smul_dir_of_pos hc A y,
    fun y₁ y₂ ↦ by
      rw [supportFunE_le_iff]; intro x hx
      rw [inner_add_right, EReal.coe_add]
      exact add_le_add (inner_le_supportFunE hx y₁) (inner_le_supportFunE hx y₂)⟩,
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _, supportFunE_zero_right hA⟩

theorem subdifferential_zero_supportFunE_eq_closure_convexHull (A : Set E) :
    TauCeti.subdifferential (innerₗ E) (supportFunE A) 0 = closure (convexHull ℝ A) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · ext x; simp [TauCeti.subdifferential_eq_empty_of_eq_bot]
  · ext x
    rw [mem_subdifferential_zero_iff (supportFunE_zero_right hAne)]
    constructor
    · intro hx; by_contra hxnot
      obtain ⟨l, u, hlu, hlx⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ A).closure isClosed_closure hxnot
      let y : E := (InnerProductSpace.toDual ℝ E).symm l
      have hy : ∀ z, ⟪z, y⟫ = l z := fun z ↦ by
        rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
      have hsup : supportFunE A y ≤ (u : EReal) := supportFunE_le_iff.mpr fun z hz ↦ by
        rw [hy]
        exact EReal.coe_le_coe_iff.mpr (hlu z (subset_closure (subset_convexHull ℝ A hz))).le
      have hxy := (hx y).trans hsup
      rw [hy, EReal.coe_le_coe_iff] at hxy; linarith
    · intro hx y
      rw [← supportFunE_convexHull, ← supportFunE_closure]
      exact inner_le_supportFunE hx y

theorem subdifferential_zero_supportFunE {A : Set E} (hAconv : Convex ℝ A) (hAcl : IsClosed A) :
    TauCeti.subdifferential (innerₗ E) (supportFunE A) 0 = A := by
  rw [subdifferential_zero_supportFunE_eq_closure_convexHull, hAconv.convexHull_eq, hAcl.closure_eq]

/-- **Minkowski duality (function side)**: on a real Hilbert space, every sublinear
lower-semicontinuous function `h` with `h 0 = 0` has `h = supportFunE (∂h(0))`. -/
theorem supportFunE_subdifferential_zero {h : E → EReal} (hh : IsSublinearLsc h) :
    supportFunE (TauCeti.subdifferential (innerₗ E) h 0) = h := by
  rw [supportFunE_def,
    ← fenchelConjugate_innerₗ_of_isSublinearEReal hh.isSublinearEReal hh.map_zero]
  exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (hh.isSublinearEReal.convex_epigraph hh.map_zero) hh.lowerSemicontinuous
    hh.isSublinearEReal.ne_bot
theorem nonempty_subdifferential_zero {h : E → EReal} (hh : IsSublinearLsc h) :
    (TauCeti.subdifferential (innerₗ E) h 0).Nonempty := by
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  have hfun := congrFun (supportFunE_subdifferential_zero hh) 0
  rw [hne, supportFunE_empty, hh.map_zero] at hfun; exact EReal.zero_ne_bot hfun.symm
theorem supportFunE_le_iff_subset {A B : Set E} (hBconv : Convex ℝ B) (hBcl : IsClosed B) :
    supportFunE A ≤ supportFunE B ↔ A ⊆ B := by
  refine ⟨fun h x hxA ↦ ?_, fun h y ↦ supportFunE_mono h y⟩
  have hsub : TauCeti.subdifferential (innerₗ E) (supportFunE A) 0 ⊆
      TauCeti.subdifferential (innerₗ E) (supportFunE B) 0 := by
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · have hbot := h x; simp only [supportFunE_empty, le_bot_iff] at hbot
      exact absurd hbot (supportFunE_ne_bot ⟨x, hxA⟩ x)
    · intro z hz
      rw [mem_subdifferential_zero_iff (supportFunE_zero_right hBne)]
      rw [mem_subdifferential_zero_iff (supportFunE_zero_right ⟨x, hxA⟩)] at hz
      exact fun y ↦ (hz y).trans (h y)
  rw [subdifferential_zero_supportFunE_eq_closure_convexHull,
    subdifferential_zero_supportFunE hBconv hBcl] at hsub
  exact hsub (subset_closure (subset_convexHull ℝ A hxA))
theorem supportFunE_le_iff_subset_closure_convexHull {A B : Set E} :
    supportFunE A ≤ supportFunE B ↔ closure (convexHull ℝ A) ⊆ closure (convexHull ℝ B) := by
  rw [← supportFunE_convexHull (A := A), ← supportFunE_closure (A := convexHull ℝ A),
    ← supportFunE_convexHull (A := B), ← supportFunE_closure (A := convexHull ℝ B)]
  exact supportFunE_le_iff_subset (convex_convexHull ℝ B).closure isClosed_closure
theorem le_iff_subdifferential_zero_subset {h₁ h₂ : E → EReal}
    (h₁s : IsSublinearLsc h₁) (h₂s : IsSublinearLsc h₂) :
    h₁ ≤ h₂ ↔
      TauCeti.subdifferential (innerₗ E) h₁ 0 ⊆ TauCeti.subdifferential (innerₗ E) h₂ 0 := by
  constructor
  · intro h x hx; rw [mem_subdifferential_zero_iff h₂s.map_zero]
    rw [mem_subdifferential_zero_iff h₁s.map_zero] at hx; exact fun y ↦ (hx y).trans (h y)
  · intro h y; rw [← supportFunE_subdifferential_zero h₁s, ← supportFunE_subdifferential_zero h₂s]
    exact supportFunE_mono h y
theorem subdifferential_zero_add {h₁ h₂ : E → EReal}
    (h₁s : IsSublinearLsc h₁) (h₂s : IsSublinearLsc h₂) :
    TauCeti.subdifferential (innerₗ E) (h₁ + h₂) 0 =
      closure (TauCeti.subdifferential (innerₗ E) h₁ 0 +
        TauCeti.subdifferential (innerₗ E) h₂ 0) := by
  have hsum : h₁ + h₂ = supportFunE (TauCeti.subdifferential (innerₗ E) h₁ 0 +
      TauCeti.subdifferential (innerₗ E) h₂ 0) := by
    ext y; rw [Pi.add_apply, supportFunE_add, supportFunE_subdifferential_zero h₁s,
      supportFunE_subdifferential_zero h₂s]
  rw [hsum, subdifferential_zero_supportFunE_eq_closure_convexHull,
    ((convex_subdifferential_zero h₁).add (convex_subdifferential_zero h₂)).convexHull_eq]

/-- **Minkowski duality bijection**: on a real Hilbert space, `supportFunE` and
`fun h ↦ TauCeti.subdifferential (innerₗ E) h 0` form an order-preserving equivalence between
nonempty closed convex sets and sublinear lower-semicontinuous functions with `h 0 = 0`. -/
noncomputable def minkowskiDualEquiv :
    {A : Set E // A.Nonempty ∧ IsClosed A ∧ Convex ℝ A} ≃o
      {h : E → EReal // IsSublinearLsc h} where
  toFun A := ⟨supportFunE A.1, isSublinearLsc_supportFunE A.2.1⟩
  invFun h := ⟨TauCeti.subdifferential (innerₗ E) h.1 0, nonempty_subdifferential_zero h.2,
    isClosed_subdifferential_zero h.1, convex_subdifferential_zero h.1⟩
  left_inv A := Subtype.ext (subdifferential_zero_supportFunE A.2.2.2 A.2.2.1)
  right_inv h := Subtype.ext (supportFunE_subdifferential_zero h.2)
  map_rel_iff' {A B} := by
    change supportFunE A.1 ≤ supportFunE B.1 ↔ A.1 ≤ B.1
    exact supportFunE_le_iff_subset B.2.2.2 B.2.2.1
@[simp] theorem minkowskiDualEquiv_apply
    (A : {A : Set E // A.Nonempty ∧ IsClosed A ∧ Convex ℝ A}) :
    (minkowskiDualEquiv A).1 = supportFunE A.1 := rfl
@[simp] theorem minkowskiDualEquiv_symm_apply (h : {h : E → EReal // IsSublinearLsc h}) :
    (minkowskiDualEquiv.symm h).1 = TauCeti.subdifferential (innerₗ E) h.1 0 := rfl

private lemma supportFunE_le_norm_of_isBounded {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {A : Set F} (hbdd : Bornology.IsBounded A) (y : F) :
    supportFunE A y ≠ ⊤ := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : F)).mp hbdd
  rw [← lt_top_iff_ne_top]
  refine (supportFunE_le_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_).trans_lt
    (EReal.coe_lt_top (max R 0 * ‖y‖))
  have hnorm : ‖x‖ ≤ R := by simpa [dist_zero_right] using hR hx
  exact (le_abs_self _).trans ((abs_real_inner_le_norm x y).trans
    (mul_le_mul_of_nonneg_right (hnorm.trans (le_max_left R 0)) (norm_nonneg y)))
theorem isBounded_subdifferential_zero_iff_forall_ne_top [FiniteDimensional ℝ E]
    {h : E → EReal} (hh : IsSublinearLsc h) :
    Bornology.IsBounded (TauCeti.subdifferential (innerₗ E) h 0) ↔ ∀ y : E, h y ≠ ⊤ :=
  ⟨fun hbdd y ↦ by
    rw [← supportFunE_subdifferential_zero hh]; exact supportFunE_le_norm_of_isBounded hbdd y,
   fun htop ↦ isBounded_subdifferential_zero_of_ne_top hh.map_zero htop hh.isSublinearEReal.ne_bot⟩
theorem isBounded_iff_forall_supportFunE_ne_top {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : Set F) :
    Bornology.IsBounded A ↔ ∀ y : F, supportFunE A y ≠ ⊤ := by
  refine ⟨fun hbdd y ↦ supportFunE_le_norm_of_isBounded hbdd y, fun htop ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact Bornology.isBounded_empty
  · exact ((isBounded_subdifferential_zero_iff_forall_ne_top
      (isSublinearLsc_supportFunE hAne)).mpr htop).subset (by
        rw [subdifferential_zero_supportFunE_eq_closure_convexHull]
        exact subset_trans (subset_convexHull ℝ A) subset_closure)
theorem subdifferential_zero_add_eq_add_of_isBounded [FiniteDimensional ℝ E] {h₁ h₂ : E → EReal}
    (h₁s : IsSublinearLsc h₁) (h₂s : IsSublinearLsc h₂) (h₁bdd : ∀ y, h₁ y ≠ ⊤) :
    TauCeti.subdifferential (innerₗ E) (h₁ + h₂) 0 =
      TauCeti.subdifferential (innerₗ E) h₁ 0 + TauCeti.subdifferential (innerₗ E) h₂ 0 := by
  rw [subdifferential_zero_add h₁s h₂s]
  have hcpt : IsCompact (TauCeti.subdifferential (innerₗ E) h₁ 0) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_subdifferential_zero h₁)
      ((isBounded_subdifferential_zero_iff_forall_ne_top h₁s).mpr h₁bdd)
  exact ((isClosed_subdifferential_zero h₂).add_left_of_isCompact hcpt).closure_eq

end MinkowskiDuality

/-! ### 4. Cone polarity, polar–recession duality, and relative-interior preservation -/

section PolarRecession

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mem_oneSidedPolar_cone_iff {V : Set E}
    (hV : ∀ v ∈ V, ∀ t : ℝ, 0 < t → t • v ∈ V) {y : E} :
    y ∈ InnerProductSpace.oneSidedPolar V ↔ ∀ v ∈ V, ⟪v, y⟫ ≤ 0 := by
  rw [InnerProductSpace.mem_oneSidedPolar]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ (h v hv).trans zero_le_one⟩
  by_contra hpos; push Not at hpos
  have hmem := h ((2 / ⟪v, y⟫) • v) (hV v hv (2 / ⟪v, y⟫) (div_pos two_pos hpos))
  rw [real_inner_smul_left, div_mul_cancel₀ _ hpos.ne'] at hmem; linarith
theorem mem_oneSidedPolar_pointedCone_iff (V : PointedCone ℝ E) {y : E} :
    y ∈ InnerProductSpace.oneSidedPolar (V : Set E) ↔ ∀ v ∈ V, ⟪v, y⟫ ≤ 0 :=
  mem_oneSidedPolar_cone_iff fun _ hv _ ht ↦ V.smul_mem ht.le hv
theorem subdifferential_zero_indicatorTop_pointedCone (V : PointedCone ℝ E) :
    TauCeti.subdifferential (innerₗ E) (indicatorTop (V : Set E)) 0 =
      InnerProductSpace.oneSidedPolar (V : Set E) := by
  ext y; rw [mem_subdifferential_zero_iff (indicatorTop_of_mem V.zero_mem),
    mem_oneSidedPolar_pointedCone_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v ↦ ?_⟩
  · have := h v
    rwa [indicatorTop_of_mem hv, ← EReal.coe_zero, EReal.coe_le_coe_iff, real_inner_comm] at this
  · by_cases hv : v ∈ V
    · rw [indicatorTop_of_mem hv, ← EReal.coe_zero, EReal.coe_le_coe_iff, real_inner_comm]
      exact h v hv
    · rw [indicatorTop_of_notMem hv]; exact le_top
theorem supportFunE_pointedCone (V : PointedCone ℝ E) :
    supportFunE (V : Set E) = indicatorTop (InnerProductSpace.oneSidedPolar (V : Set E)) := by
  ext y; by_cases hy : y ∈ InnerProductSpace.oneSidedPolar (V : Set E)
  · rw [indicatorTop_of_mem hy]
    refine le_antisymm (supportFunE_le_iff.mpr fun v hv ↦ by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact (mem_oneSidedPolar_pointedCone_iff V).mp hy v hv) ?_
    simpa using inner_le_supportFunE V.zero_mem y
  · rw [indicatorTop_of_notMem hy]; rw [mem_oneSidedPolar_pointedCone_iff] at hy; push Not at hy
    obtain ⟨v, hv, hpos⟩ := hy; refine (EReal.eq_top_iff_forall_lt _).mpr fun M ↦ ?_
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one M)) ?_
    refine le_trans ?_ (inner_le_supportFunE (V.smul_mem (le_max_left 0 ((M + 1) / ⟪v, y⟫)) hv) y)
    rw [real_inner_smul_left, EReal.coe_le_coe_iff]; exact (div_le_iff₀ hpos).mp (le_max_right _ _)

theorem oneSidedPolar_closure (S : Set E) :
    InnerProductSpace.oneSidedPolar (closure S) = InnerProductSpace.oneSidedPolar S := by
  ext y; simp only [InnerProductSpace.mem_oneSidedPolar]
  refine ⟨fun hy x hx ↦ hy x (subset_closure hx), fun hy x hx ↦ ?_⟩
  exact (isClosed_le (continuous_id.inner continuous_const) (continuous_const (y := (1 : ℝ)))
    |>.closure_subset_iff.mpr (fun z hz ↦ hy z hz)) hx

end PolarRecession

section PolarRecessionHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Polar–recession duality (forward direction): for any `h` satisfying `IsSublinearLsc h`, the
one-sided polar of the closure of `{y | h y ≠ ⊤}` equals `Set.recessionCone ℝ (∂h(0))`. -/
theorem oneSidedPolar_closure_effectiveDomain_eq_recessionCone {h : E → EReal}
    (hh : IsSublinearLsc h) :
    InnerProductSpace.oneSidedPolar (closure {y | h y ≠ ⊤}) =
      (Set.recessionCone ℝ (TauCeti.subdifferential (innerₗ E) h 0) : Set E) := by
  let D : PointedCone ℝ E := effectiveDomainPointedCone hh.isSublinearEReal hh.map_zero
  rw [oneSidedPolar_closure]; ext v
  change v ∈ InnerProductSpace.oneSidedPolar (D : Set E) ↔
    v ∈ (Set.recessionCone ℝ (TauCeti.subdifferential (innerₗ E) h 0) : Set E)
  rw [SetLike.mem_coe, Set.mem_recessionCone, mem_oneSidedPolar_pointedCone_iff D]
  constructor
  · intro hv x hx t ht
    rw [mem_subdifferential_zero_iff hh.map_zero] at hx ⊢
    intro y
    by_cases hy : h y = ⊤
    · rw [hy]; exact le_top
    · have hvy : ⟪v, y⟫ ≤ 0 := by rw [real_inner_comm]; exact hv y hy
      rw [inner_add_left, real_inner_smul_left]
      exact (EReal.coe_le_coe_iff.mpr (by nlinarith : ⟪x, y⟫ + t * ⟪v, y⟫ ≤ ⟪x, y⟫)).trans (hx y)
  · intro hv y hy
    obtain ⟨x₀, hx₀⟩ := nonempty_subdifferential_zero hh
    obtain ⟨r, hr⟩ : ∃ r : ℝ, h y = r :=
      ⟨(h y).toReal, (EReal.coe_toReal hy (hh.isSublinearEReal.ne_bot y)).symm⟩
    by_contra hpos; push Not at hpos
    set t : ℝ := max 0 ((r - ⟪x₀, y⟫ + 1) / ⟪y, v⟫)
    have hx_mem := hv x₀ hx₀ t (le_max_left 0 _)
    rw [mem_subdifferential_zero_iff hh.map_zero] at hx_mem
    have hxy := hx_mem y
    have hcomm : ⟪v, y⟫ = ⟪y, v⟫ := real_inner_comm y v
    rw [hr, inner_add_left, real_inner_smul_left, hcomm, EReal.coe_le_coe_iff] at hxy
    have hmul : r - ⟪x₀, y⟫ + 1 ≤ t * ⟪y, v⟫ := (div_le_iff₀ hpos).mp (le_max_right _ _)
    linarith

/-- Polar–recession duality (bipolar form): for any `h` satisfying `IsSublinearLsc h` on a Hilbert
space, `closure {y | h y ≠ ⊤}` equals the one-sided polar of `Set.recessionCone ℝ (∂h(0))`. -/
theorem closure_effectiveDomain_eq_oneSidedPolar_recessionCone {h : E → EReal}
    (hh : IsSublinearLsc h) :
    closure {y | h y ≠ ⊤} =
      InnerProductSpace.oneSidedPolar
        (Set.recessionCone ℝ (TauCeti.subdifferential (innerₗ E) h 0) : Set E) := by
  let D : PointedCone ℝ E := effectiveDomainPointedCone hh.isSublinearEReal hh.map_zero
  rw [← oneSidedPolar_closure_effectiveDomain_eq_recessionCone hh]
  exact (InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
    isClosed_closure D.convex.closure (subset_closure D.zero_mem)).symm
theorem oneSidedPolar_closure_effectiveDomain_supportFunE {A : Set E}
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAcl : IsClosed A) :
    InnerProductSpace.oneSidedPolar (closure {y | supportFunE A y ≠ ⊤}) =
      (Set.recessionCone ℝ A : Set E) := by
  have h := oneSidedPolar_closure_effectiveDomain_eq_recessionCone (isSublinearLsc_supportFunE hAne)
  rwa [subdifferential_zero_supportFunE hAconv hAcl] at h
theorem closure_effectiveDomain_supportFunE_eq_oneSidedPolar_recessionCone {A : Set E}
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAcl : IsClosed A) :
    closure {y | supportFunE A y ≠ ⊤} =
      InnerProductSpace.oneSidedPolar (Set.recessionCone ℝ A : Set E) := by
  have h := closure_effectiveDomain_eq_oneSidedPolar_recessionCone (isSublinearLsc_supportFunE hAne)
  rwa [subdifferential_zero_supportFunE hAconv hAcl] at h
end PolarRecessionHilbert

section FiniteDimMinkowskiCone

/-- **Relative interior of closure of a convex set** (Rockafellar, Theorem 6.3): in a
finite-dimensional real normed space, `intrinsicInterior ℝ (closure D) = intrinsicInterior ℝ D`
for every convex set `D`. -/
theorem intrinsicInterior_closure_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} (hD : Convex ℝ D) :
    intrinsicInterior ℝ (closure D) = intrinsicInterior ℝ D := by
  rcases D.eq_empty_or_nonempty with rfl | hDne; · simp
  have hspan : affineSpan ℝ (closure D) = affineSpan ℝ D := le_antisymm
    (affineSpan_le.mpr ((affineSpan ℝ D).isClosed_of_finiteDimensional.closure_subset_iff.mpr
      (subset_affineSpan ℝ D))) (affineSpan_mono ℝ subset_closure)
  refine Subset.antisymm ?_
    (TauCeti.intrinsicInterior_mono_of_affineSpan_eq subset_closure hspan.symm)
  intro x hx; obtain ⟨x₀, hx₀⟩ := hDne.intrinsicInterior hD
  have hdir : x - x₀ ∈ (affineSpan ℝ (closure D)).direction := by
    rw [hspan]; exact AffineSubspace.vsub_mem_direction
      (hspan ▸ subset_affineSpan ℝ (closure D) (intrinsicInterior_subset hx))
      (subset_affineSpan ℝ D (intrinsicInterior_subset hx₀))
  obtain ⟨ε, hεcl, hεpos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hdir).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hεpos : 0 < ε := mem_Ioi.mp hεpos
  have hy_ic : x + ε • (x - x₀) ∈ intrinsicClosure ℝ D := by rwa [intrinsicClosure_eq_closure]
  refine hD.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx₀ hy_ic ?_
  refine ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
  match_scalars
  · field_simp; ring
  · field_simp

theorem closure_effectiveDomain_eq_iff_intrinsicInterior_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : PointedCone ℝ E} (hV : IsClosed (V : Set E))
    {h : E → EReal} (hh : IsSublinearLsc h) :
    closure {y | h y ≠ ⊤} = (V : Set E) ↔
      intrinsicInterior ℝ (V : Set E) ⊆ {y | h y ≠ ⊤} ∧ {y | h y ≠ ⊤} ⊆ (V : Set E) := by
  let D : PointedCone ℝ E := effectiveDomainPointedCone hh.isSublinearEReal hh.map_zero
  change closure (D : Set E) = (V : Set E) ↔
    intrinsicInterior ℝ (V : Set E) ⊆ (D : Set E) ∧ (D : Set E) ⊆ (V : Set E)
  constructor
  · intro heq; refine ⟨?_, subset_closure.trans heq.le⟩
    rw [← heq, intrinsicInterior_closure_of_convex D.convex]; exact intrinsicInterior_subset
  · rintro ⟨hri, hsub⟩; refine Subset.antisymm (hV.closure_subset_iff.mpr hsub) fun v hv ↦ ?_
    obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior V.convex ⟨0, V.zero_mem⟩
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) • v + (((n : ℝ) + 2)⁻¹) • x₀, fun n ↦ hri ?_, ?_⟩
    · have hpos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
      have hlt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rcases eq_or_ne v x₀ with rfl | _
      · simpa [← add_smul] using hx₀
      · exact V.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          hx₀ (subset_intrinsicClosure hv) ⟨((n : ℝ) + 2)⁻¹, 1 - ((n : ℝ) + 2)⁻¹, hpos,
            sub_pos.mpr hlt, by ring, by rw [add_comm]⟩
    · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub h0
      simpa using (h1.smul_const v).add (h0.smul_const x₀)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem isSublinearLscOn_add {V : PointedCone ℝ E} (hV : IsClosed (V : Set E))
    {h₁ h₂ : E → EReal} (h₁s : IsSublinearLscOn (V : Set E) h₁)
    (h₂s : IsSublinearLscOn (V : Set E) h₂) : IsSublinearLscOn (V : Set E) (h₁ + h₂) := by
  refine ⟨isSublinearLsc_add h₁s.isSublinearLsc h₂s.isSublinearLsc, ?_⟩
  rw [closure_effectiveDomain_eq_iff_intrinsicInterior_subset hV
    (isSublinearLsc_add h₁s.isSublinearLsc h₂s.isSublinearLsc)]
  have h₁dom := (closure_effectiveDomain_eq_iff_intrinsicInterior_subset hV h₁s.isSublinearLsc).mp
    h₁s.closure_effectiveDomain
  have h₂dom := (closure_effectiveDomain_eq_iff_intrinsicInterior_subset hV h₂s.isSublinearLsc).mp
    h₂s.closure_effectiveDomain
  have heq : {y | (h₁ + h₂) y ≠ ⊤} = {y | h₁ y ≠ ⊤} ∩ {y | h₂ y ≠ ⊤} := by
    ext y; simp only [Set.mem_ofPred_eq, Pi.add_apply, Set.mem_inter_iff]
    exact EReal.add_ne_top_iff_ne_top₂ (h₁s.isSublinearLsc.isSublinearEReal.ne_bot y)
      (h₂s.isSublinearLsc.isSublinearEReal.ne_bot y)
  rw [heq]; exact ⟨subset_inter h₁dom.1 h₂dom.1, inter_subset_left.trans h₁dom.2⟩

theorem isSublinearLscOn_supportFunE {V : PointedCone ℝ E} (hV : IsClosed (V : Set E))
    {A : Set E} (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAcl : IsClosed A)
    (hrec : (Set.recessionCone ℝ A : Set E) = InnerProductSpace.oneSidedPolar (V : Set E)) :
    IsSublinearLscOn (V : Set E) (supportFunE A) := by
  refine ⟨isSublinearLsc_supportFunE hAne, ?_⟩
  rw [closure_effectiveDomain_supportFunE_eq_oneSidedPolar_recessionCone hAne hAconv hAcl, hrec]
  exact InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hV V.convex V.zero_mem
theorem recessionCone_subdifferential_zero_of_isSublinearLscOn {V : PointedCone ℝ E}
    {h : E → EReal} (hh : IsSublinearLscOn (V : Set E) h) :
    (Set.recessionCone ℝ (TauCeti.subdifferential (innerₗ E) h 0) : Set E) =
      InnerProductSpace.oneSidedPolar (V : Set E) := by
  rw [← oneSidedPolar_closure_effectiveDomain_eq_recessionCone hh.isSublinearLsc,
    hh.closure_effectiveDomain]
theorem recessionCone_closure_add_of_isSublinearLscOn {V : PointedCone ℝ E}
    (hV : IsClosed (V : Set E)) {A₁ A₂ : Set E} (hA₁ne : A₁.Nonempty) (hA₁conv : Convex ℝ A₁)
    (hA₁cl : IsClosed A₁)
    (hrec₁ : (Set.recessionCone ℝ A₁ : Set E) = InnerProductSpace.oneSidedPolar (V : Set E))
    (hA₂ne : A₂.Nonempty) (hA₂conv : Convex ℝ A₂) (hA₂cl : IsClosed A₂)
    (hrec₂ : (Set.recessionCone ℝ A₂ : Set E) = InnerProductSpace.oneSidedPolar (V : Set E)) :
    (Set.recessionCone ℝ (closure (A₁ + A₂)) : Set E) =
      InnerProductSpace.oneSidedPolar (V : Set E) := by
  have h1 := isSublinearLscOn_supportFunE hV hA₁ne hA₁conv hA₁cl hrec₁
  have h2 := isSublinearLscOn_supportFunE hV hA₂ne hA₂conv hA₂cl hrec₂
  have hsub : TauCeti.subdifferential (innerₗ E) (supportFunE A₁ + supportFunE A₂) 0 =
      closure (A₁ + A₂) := by
    rw [subdifferential_zero_add h1.isSublinearLsc h2.isSublinearLsc,
      subdifferential_zero_supportFunE hA₁conv hA₁cl,
      subdifferential_zero_supportFunE hA₂conv hA₂cl]
  simpa [hsub] using recessionCone_subdifferential_zero_of_isSublinearLscOn
    (isSublinearLscOn_add hV h1 h2)

/-- **Domain-constrained Minkowski duality**: on a finite-dimensional real inner product space, for
a closed pointed cone `V`, `supportFunE` and `fun h ↦ ∂h(0)` restrict to an order-preserving
equivalence between nonempty closed convex sets with recession cone `Vᵒ` and sublinear
lower-semicontinuous functions with domain closure `V`. -/
noncomputable def minkowskiDualConeEquiv {V : PointedCone ℝ E} (hV : IsClosed (V : Set E)) :
    {A : Set E // A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧
        (Set.recessionCone ℝ A : Set E) = InnerProductSpace.oneSidedPolar (V : Set E)} ≃o
      {h : E → EReal // IsSublinearLscOn (V : Set E) h} where
  toFun A := ⟨supportFunE A.1, isSublinearLscOn_supportFunE hV A.2.1 A.2.2.2.1 A.2.2.1 A.2.2.2.2⟩
  invFun h := ⟨TauCeti.subdifferential (innerₗ E) h.1 0,
    nonempty_subdifferential_zero h.2.isSublinearLsc, isClosed_subdifferential_zero h.1,
    convex_subdifferential_zero h.1, recessionCone_subdifferential_zero_of_isSublinearLscOn h.2⟩
  left_inv A := Subtype.ext (subdifferential_zero_supportFunE A.2.2.2.1 A.2.2.1)
  right_inv h := Subtype.ext (supportFunE_subdifferential_zero h.2.isSublinearLsc)
  map_rel_iff' {A B} := by
    change supportFunE A.1 ≤ supportFunE B.1 ↔ A.1 ≤ B.1
    exact supportFunE_le_iff_subset B.2.2.2.1 B.2.2.1

@[simp] theorem minkowskiDualConeEquiv_apply {V : PointedCone ℝ E} (hV : IsClosed (V : Set E))
    (A : {A : Set E // A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧
      (Set.recessionCone ℝ A : Set E) = InnerProductSpace.oneSidedPolar (V : Set E)}) :
    (minkowskiDualConeEquiv hV A).1 = supportFunE A.1 := rfl
@[simp] theorem minkowskiDualConeEquiv_symm_apply {V : PointedCone ℝ E} (hV : IsClosed (V : Set E))
    (h : {h : E → EReal // IsSublinearLscOn (V : Set E) h}) :
    (minkowskiDualConeEquiv hV |>.symm h).1 = TauCeti.subdifferential (innerₗ E) h.1 0 := rfl

end FiniteDimMinkowskiCone

/-! ### 5. Iterated support faces -/

section IterSupportFaceSet

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **iterated support face** $F(A; u_1, \dots, u_k)$ of a set `A` along a finite list of
directions `us`, obtained by repeatedly taking `Convex.supportFaceSet`. -/
def iterSupportFaceSet (A : Set E) (us : List E) : Set E := us.foldl supportFaceSet A
theorem iterSupportFaceSet_def (A : Set E) (us : List E) :
    iterSupportFaceSet A us = us.foldl supportFaceSet A := rfl
@[simp, grind =] theorem iterSupportFaceSet_nil (A : Set E) : iterSupportFaceSet A [] = A := rfl
@[simp, grind =] theorem iterSupportFaceSet_cons (A : Set E) (u : E) (us : List E) :
    iterSupportFaceSet A (u :: us) = iterSupportFaceSet (supportFaceSet A u) us := rfl
@[simp] theorem iterSupportFaceSet_singleton (A : Set E) (u : E) :
    iterSupportFaceSet A [u] = supportFaceSet A u := rfl
theorem iterSupportFaceSet_append (A : Set E) (us vs : List E) :
    iterSupportFaceSet A (us ++ vs) = iterSupportFaceSet (iterSupportFaceSet A us) vs :=
  List.foldl_append
@[simp] theorem iterSupportFaceSet_empty (us : List E) :
    iterSupportFaceSet (∅ : Set E) us = ∅ := by
  induction us with | nil => rfl | cons u us ih => simp [ih]

theorem iterSupportFaceSet_subset (A : Set E) (us : List E) : iterSupportFaceSet A us ⊆ A := by
  induction us generalizing A with
  | nil => exact Subset.rfl | cons u us ih => exact (ih _).trans (supportFaceSet_subset A u)
theorem convex_iterSupportFaceSet {A : Set E} (hA : Convex ℝ A) (us : List E) :
    Convex ℝ (iterSupportFaceSet A us) := by
  induction us generalizing A with
  | nil => exact hA | cons u us ih => exact ih (convex_supportFaceSet hA u)
theorem isClosed_iterSupportFaceSet {A : Set E} (hA : IsClosed A) (us : List E) :
    IsClosed (iterSupportFaceSet A us) := by
  induction us generalizing A with
  | nil => exact hA
  | cons u us ih =>
    refine ih ?_
    have heq : supportFaceSet A u = A ∩ ⋂ y ∈ A, {x : E | ⟪y, u⟫ ≤ ⟪x, u⟫} := by
      ext x; simp [mem_supportFaceSet_iff]
    rw [heq]; exact hA.inter (isClosed_biInter fun _ _ ↦
      isClosed_le continuous_const (continuous_id.inner continuous_const))
theorem isExtreme_iterSupportFaceSet (A : Set E) (us : List E) :
    IsExtreme ℝ A (iterSupportFaceSet A us) := by
  induction us generalizing A with
  | nil => exact IsExtreme.refl ℝ A
  | cons u us ih => exact (isFace_supportFaceSet A u).isExtreme.trans (ih (supportFaceSet A u))
theorem iterSupportFaceSet_add_of_nonempty {A B : Set E} {us : List E}
    (hA : (iterSupportFaceSet A us).Nonempty) (hB : (iterSupportFaceSet B us).Nonempty) :
    iterSupportFaceSet (A + B) us = iterSupportFaceSet A us + iterSupportFaceSet B us := by
  induction us generalizing A B with
  | nil => simp
  | cons u us ih =>
    have hAu : (supportFaceSet A u).Nonempty := hA.mono (iterSupportFaceSet_subset _ _)
    have hBu : (supportFaceSet B u).Nonempty := hB.mono (iterSupportFaceSet_subset _ _)
    simp only [iterSupportFaceSet_cons, supportFaceSet_add_of_nonempty hAu hBu]; exact ih hA hB

end IterSupportFaceSet

section IterSupportFaceSetCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `A` is a nonempty closed convex set in a finite-dimensional real inner product space with
recession cone `V`, and `u` exposes `linealitySpace (V : Set E)` on `V`, then `supportFaceSet A u`
is nonempty, splits as `F₀ + linealitySpace (V : Set E)` with `F₀ ⊆ (linealitySpace (V : Set E))ᗮ`
nonempty and compact, and has recession cone `linealitySpace (V : Set E)`. -/
theorem supportFaceSet_nonempty_and_recessionCone_eq_linealitySpace {V : PointedCone ℝ E}
    {A : Set E} (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAcl : IsClosed A)
    (hrec : Set.recessionCone ℝ A = V) {u : E}
    (hu : supportFaceSet (V : Set E) u = (linealitySpace (V : Set E) : Set E)) :
    (supportFaceSet A u).Nonempty ∧
      (Set.recessionCone ℝ (supportFaceSet A u) : Set E) = (linealitySpace (V : Set E) : Set E) ∧
      ∃ F₀ ⊆ ((linealitySpace (V : Set E))ᗮ : Set E),
        F₀.Nonempty ∧ IsCompact F₀ ∧
        supportFaceSet A u = F₀ + (linealitySpace (V : Set E) : Set E) := by
  let L : Submodule ℝ E := linealitySpace (V : Set E)
  let M : Submodule ℝ E := Lᗮ
  have hLA : linealitySpace A = L := by rw [← linealitySpace_recessionCone, hrec]
  have hV_le : ∀ v ∈ V, ⟪v, u⟫ ≤ 0 := fun v hv ↦ by
    by_contra hpos; push Not at hpos
    have h0_mem : (0 : E) ∈ supportFaceSet (V : Set E) u := (Set.ext_iff.mp hu 0).mpr L.zero_mem
    have hmem := h0_mem.2 (2 • v) (V.smul_mem (by positivity : (0 : ℝ) ≤ 2) hv)
    simp only [inner_zero_left, real_inner_smul_left] at hmem; linarith
  have hL_zero : ∀ v ∈ L, ⟪v, u⟫ = 0 := fun v hv ↦ by
    have hvV : v ∈ supportFaceSet (V : Set E) u := (Set.ext_iff.mp hu v).mpr hv
    have hnvV : -v ∈ supportFaceSet (V : Set E) u := (Set.ext_iff.mp hu (-v)).mpr (L.neg_mem hv)
    have h1 := hvV.2 0 V.zero_mem
    have h2 := hnvV.2 0 V.zero_mem
    rw [inner_zero_left] at h1 h2
    rw [inner_neg_left] at h2
    linarith
  have hV_neg : ∀ w ∈ V, w ∉ L → ⟪w, u⟫ < 0 := fun w hw hwL ↦
    lt_of_le_of_ne (hV_le w hw) fun heq ↦ hwL ((Set.ext_iff.mp hu w).mp ⟨hw, fun y hy ↦ by
      rw [heq]; exact hV_le y hy⟩)
  let S : Set E := A ∩ (M : Set E)
  have hSne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hAne
    refine ⟨M.starProjection x₀, ?_, M.starProjection_apply_mem x₀⟩
    have hmem := (mem_iff_starProjection_orthogonal_linealitySpace A x₀).mp hx₀
    rwa [hLA] at hmem
  have hSconv : Convex ℝ S := hAconv.inter M.convex
  have hScl : IsClosed S := hAcl.inter M.isClosed_of_finiteDimensional
  have hSrec : (Set.recessionCone ℝ S : Set E) = (V : Set E) ∩ (M : Set E) := by
    have h := recessionCone_inter_orthogonal_linealitySpace (K := A) hAne
    rwa [hLA, hrec] at h
  obtain ⟨x₀, hx₀S⟩ := hSne
  let S₀ : Set E := S ∩ {x : E | ⟪x₀, u⟫ ≤ ⟪x, u⟫}
  have hS₀ne : S₀.Nonempty := ⟨x₀, hx₀S, (le_rfl : ⟪x₀, u⟫ ≤ ⟪x₀, u⟫)⟩
  have hS₀conv : Convex ℝ S₀ := by
    refine hSconv.inter ?_
    convert (convex_Ici ⟪x₀, u⟫).linear_preimage (innerSL ℝ u).toLinearMap using 1
    ext z; simp [real_inner_comm]
  have hS₀cl : IsClosed S₀ :=
    hScl.inter (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have hS₀bdd : Bornology.IsBounded S₀ := by
    by_contra hunbdd
    obtain ⟨w, hwRec, hw0⟩ :=
      exists_nonzero_mem_recessionCone_of_not_isBounded hS₀conv hS₀cl hS₀ne hunbdd
    have hw_S : w ∈ Set.recessionCone ℝ S := mem_recessionCone_of_ray_mem hSconv hScl hx₀S
      fun t ht ↦ (Set.mem_recessionCone.mp hwRec x₀ ⟨hx₀S, (le_rfl : ⟪x₀, u⟫ ≤ ⟪x₀, u⟫)⟩ t ht).1
    have hwVM : w ∈ (V : Set E) ∩ (M : Set E) := hSrec ▸ hw_S
    have hw_ge : 0 ≤ ⟪w, u⟫ := by
      have h1 : ⟪x₀, u⟫ ≤ ⟪x₀ + w, u⟫ := by
        simpa [one_smul] using (Set.mem_recessionCone.mp hwRec x₀
          ⟨hx₀S, (le_rfl : ⟪x₀, u⟫ ≤ ⟪x₀, u⟫)⟩ 1 zero_le_one).2
      rw [inner_add_left] at h1; linarith
    have hwL : w ∈ L := by by_contra hwL; linarith [hV_neg w hwVM.1 hwL]
    exact hw0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal L w).mp hwVM.2 w hwL))
  have hS₀cpt : IsCompact S₀ := Metric.isCompact_of_isClosed_isBounded hS₀cl hS₀bdd
  let F₀ : Set E := supportFaceSet S u
  have hF₀eq : F₀ = supportFaceSet S₀ u := by
    ext x; simp only [F₀, mem_supportFaceSet_iff, S₀, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hxS, hmax⟩ ↦ ⟨⟨hxS, hmax x₀ hx₀S⟩, fun y hy ↦ hmax y hy.1⟩,
      fun ⟨⟨hxS, _⟩, hmax⟩ ↦ ⟨hxS, fun y hyS ↦ ?_⟩⟩
    rcases le_total ⟪x₀, u⟫ ⟪y, u⟫ with hle | hle
    · exact hmax y ⟨hyS, hle⟩
    · exact hle.trans (hmax x₀ ⟨hx₀S, le_rfl⟩)
  have hF₀ne : F₀.Nonempty := by rw [hF₀eq]; exact supportFaceSet_nonempty hS₀cpt hS₀ne u
  have hF₀cpt : IsCompact F₀ := by rw [hF₀eq]; exact isCompact_supportFaceSet hS₀cpt u
  have hF₀sub : F₀ ⊆ (M : Set E) := (supportFaceSet_subset S u).trans inter_subset_right
  have hdecomp : supportFaceSet A u = F₀ + (L : Set E) := by
    ext x
    have hsplit : x = M.starProjection x + L.starProjection x := by
      rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
    have hLx : L.starProjection x ∈ L := L.starProjection_apply_mem x
    have hMx : M.starProjection x ∈ M := M.starProjection_apply_mem x
    have hinner_x : ⟪x, u⟫ = ⟪M.starProjection x, u⟫ := by
      conv_lhs => rw [hsplit, inner_add_left, hL_zero _ hLx, add_zero]
    constructor
    · intro hxF
      refine ⟨M.starProjection x, ⟨⟨?_, hMx⟩, fun y hyS ↦ ?_⟩, L.starProjection x, hLx,
        hsplit.symm⟩
      · have := (mem_iff_starProjection_orthogonal_linealitySpace A x).mp hxF.1
        rwa [hLA] at this
      · rw [← hinner_x]; exact hxF.2 y hyS.1
    · rintro ⟨f, hf, l, hl, rfl⟩
      have hflA : f + l ∈ A := by
        have hfl_orth : M.starProjection (f + l) = f := by
          rw [map_add, Submodule.starProjection_eq_self_iff.mpr (hF₀sub hf),
            Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hl,
            sub_self, add_zero]
        rw [mem_iff_starProjection_orthogonal_linealitySpace, hLA, hfl_orth]; exact hf.1.1
      refine ⟨hflA, fun y hyA ↦ ?_⟩
      have hyM : M.starProjection y ∈ S := by
        have := (mem_iff_starProjection_orthogonal_linealitySpace A y).mp hyA
        rw [hLA] at this; exact ⟨this, M.starProjection_apply_mem y⟩
      have hy_inner : ⟪y, u⟫ = ⟪M.starProjection y, u⟫ := by
        conv_lhs =>
          rw [← sub_add_cancel y (L.starProjection y), ← Submodule.starProjection_orthogonal_val,
            inner_add_left, hL_zero _ (L.starProjection_apply_mem y), add_zero]
      rw [hy_inner, inner_add_left, hL_zero l hl, add_zero]; exact hf.2 _ hyM
  have hrec_eq : (Set.recessionCone ℝ (supportFaceSet A u) : Set E) = (L : Set E) := by
    ext v; rw [SetLike.mem_coe, Set.mem_recessionCone]; constructor
    · intro hv
      obtain ⟨f₀, hf₀⟩ := hF₀ne
      have hf₀F : f₀ ∈ supportFaceSet A u := by
        rw [hdecomp]; exact ⟨f₀, hf₀, 0, L.zero_mem, add_zero f₀⟩
      have hv_A : v ∈ Set.recessionCone ℝ A := mem_recessionCone_of_ray_mem hAconv hAcl
        hf₀F.1 fun t ht ↦ (hv f₀ hf₀F t ht).1
      rw [hrec] at hv_A
      have hvm : ⟪v, u⟫ = 0 := by
        have h1 := (hv f₀ hf₀F 1 zero_le_one).2 f₀ hf₀F.1
        have h2 := hf₀F.2 (f₀ + (1 : ℝ) • v) (hv f₀ hf₀F 1 zero_le_one).1
        rw [one_smul, inner_add_left] at h1 h2; linarith
      exact (Set.ext_iff.mp hu v).mp ⟨hv_A, fun y hy ↦ by rw [hvm]; exact hV_le y hy⟩
    · intro hv x hx t ht
      rw [hdecomp] at hx ⊢
      obtain ⟨f, hf, l, hl, rfl⟩ := hx
      exact ⟨f, hf, l + t • v, L.add_mem hl (L.smul_mem t hv), by simp only [add_assoc]⟩
  refine ⟨?_, hrec_eq, F₀, hF₀sub, hF₀ne, hF₀cpt, hdecomp⟩
  obtain ⟨f₀, hf₀⟩ := hF₀ne
  exact ⟨f₀, by rw [hdecomp]; exact ⟨f₀, hf₀, 0, L.zero_mem, add_zero f₀⟩⟩

omit [FiniteDimensional ℝ E] in
private lemma iterSupportFaceSet_add_plus_submodule {L : Submodule ℝ E}
    (hL : ∀ v ∈ L, ∀ u ∈ (Lᗮ : Set E), ⟪v, u⟫ = 0)
    {F₀ G₀ : Set E} (hF₀ne : F₀.Nonempty) (hF₀cpt : IsCompact F₀) (hF₀M : F₀ ⊆ (Lᗮ : Set E))
    (hG₀ne : G₀.Nonempty) (hG₀cpt : IsCompact G₀) (hG₀M : G₀ ⊆ (Lᗮ : Set E)) (us : List E) :
    iterSupportFaceSet ((F₀ + G₀) + (L : Set E)) us =
      iterSupportFaceSet (F₀ + (L : Set E)) us + iterSupportFaceSet (G₀ + (L : Set E)) us := by
  induction us generalizing F₀ G₀ with
  | nil =>
    simp only [iterSupportFaceSet_nil]; ext z; simp only [Set.mem_add, SetLike.mem_coe]; constructor
    · rintro ⟨_, ⟨f, hf, g, hg, rfl⟩, l, hl, rfl⟩
      exact ⟨f + l, ⟨f, hf, l, hl, rfl⟩, g, ⟨g, hg, 0, L.zero_mem, add_zero g⟩, by abel⟩
    · rintro ⟨_, ⟨f, hf, l₁, hl₁, rfl⟩, _, ⟨g, hg, l₂, hl₂, rfl⟩, rfl⟩
      exact ⟨f + g, ⟨f, hf, g, hg, rfl⟩, l₁ + l₂, L.add_mem hl₁ hl₂, by abel⟩
  | cons w us ih =>
    by_cases hwM : w ∈ Lᗮ
    · have hstep (K : Set E) (hKM : K ⊆ (Lᗮ : Set E)) :
          supportFaceSet (K + (L : Set E)) w = supportFaceSet K w + (L : Set E) := by
        ext z; simp only [mem_supportFaceSet_iff, Set.mem_add, SetLike.mem_coe]; constructor
        · rintro ⟨⟨k, hk, l, hl, rfl⟩, hmax⟩
          refine ⟨k, ⟨hk, fun k' hk' ↦ ?_⟩, l, hl, rfl⟩
          have h := hmax (k' + 0) ⟨k', hk', 0, L.zero_mem, rfl⟩
          rwa [add_zero, inner_add_left, hL l hl w hwM, add_zero] at h
        · rintro ⟨k, ⟨hk, hmax⟩, l, hl, rfl⟩
          refine ⟨⟨k, hk, l, hl, rfl⟩, ?_⟩; rintro _ ⟨k', hk', l', hl', rfl⟩
          rw [inner_add_left, inner_add_left, hL l hl w hwM, hL l' hl' w hwM, add_zero, add_zero]
          exact hmax k' hk'
      have hFGM : F₀ + G₀ ⊆ (Lᗮ : Set E) := fun _ ⟨f, hf, g, hg, heq⟩ ↦
        heq ▸ Lᗮ.add_mem (hF₀M hf) (hG₀M hg)
      simp only [iterSupportFaceSet_cons, hstep F₀ hF₀M, hstep G₀ hG₀M, hstep (F₀ + G₀) hFGM,
        supportFaceSet_add hF₀cpt hF₀ne hG₀cpt hG₀ne w]
      exact ih (supportFaceSet_nonempty hF₀cpt hF₀ne w) (isCompact_supportFaceSet hF₀cpt w)
        ((supportFaceSet_subset F₀ w).trans hF₀M) (supportFaceSet_nonempty hG₀cpt hG₀ne w)
        (isCompact_supportFaceSet hG₀cpt w) ((supportFaceSet_subset G₀ w).trans hG₀M)
    · have hempty (K : Set E) : supportFaceSet (K + (L : Set E)) w = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨⟨k, hk, l, hl, rfl⟩, hmax⟩
        rw [Submodule.mem_orthogonal] at hwM; push Not at hwM; obtain ⟨l₀, hl₀, hne⟩ := hwM
        have hpos : ∃ l₁ ∈ L, 0 < ⟪l₁, w⟫ := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨-l₀, L.neg_mem hl₀, by rw [inner_neg_left]; linarith⟩
          · exact ⟨l₀, hl₀, hgt⟩
        obtain ⟨l₁, hl₁, hl₁pos⟩ := hpos
        have h := hmax (k + (l + l₁)) ⟨k, hk, l + l₁, L.add_mem hl hl₁, rfl⟩
        rw [inner_add_left, inner_add_left, inner_add_left] at h; linarith
      simp only [iterSupportFaceSet_cons, hempty F₀, hempty G₀, hempty (F₀ + G₀),
        iterSupportFaceSet_empty, Set.empty_add]

/-- **Minkowski additivity of iterated support faces under a shared recession cone**: if `A` and
`B` are nonempty closed convex sets with recession cone `V`, and `u₁` exposes
`linealitySpace (V : Set E)` on `V`, then `iterSupportFaceSet (A + B) (u₁ :: us)` equals
`iterSupportFaceSet A (u₁ :: us) + iterSupportFaceSet B (u₁ :: us)`. -/
theorem iterSupportFaceSet_add_of_supportFaceSet_cone {V : PointedCone ℝ E}
    {A B : Set E} (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAcl : IsClosed A)
    (hrecA : Set.recessionCone ℝ A = V) (hBne : B.Nonempty) (hBconv : Convex ℝ B)
    (hBcl : IsClosed B) (hrecB : Set.recessionCone ℝ B = V)
    {u₁ : E} (hu₁ : supportFaceSet (V : Set E) u₁ = (linealitySpace (V : Set E) : Set E))
    (us : List E) :
    iterSupportFaceSet (A + B) (u₁ :: us) =
      iterSupportFaceSet A (u₁ :: us) + iterSupportFaceSet B (u₁ :: us) := by
  obtain ⟨hAu_ne, -, F₀, hF₀M, hF₀ne, hF₀cpt, hFA⟩ :=
    supportFaceSet_nonempty_and_recessionCone_eq_linealitySpace hAne hAconv hAcl hrecA hu₁
  obtain ⟨hBu_ne, -, G₀, hG₀M, hG₀ne, hG₀cpt, hFB⟩ :=
    supportFaceSet_nonempty_and_recessionCone_eq_linealitySpace hBne hBconv hBcl hrecB hu₁
  have hAB : supportFaceSet (A + B) u₁ = (F₀ + G₀) + (linealitySpace (V : Set E) : Set E) := by
    rw [supportFaceSet_add_of_nonempty hAu_ne hBu_ne, hFA, hFB]
    ext z; simp only [Set.mem_add, SetLike.mem_coe]; constructor
    · rintro ⟨_, ⟨f, hf, l₁, hl₁, rfl⟩, _, ⟨g, hg, l₂, hl₂, rfl⟩, rfl⟩
      exact ⟨f + g, ⟨f, hf, g, hg, rfl⟩, l₁ + l₂, (linealitySpace (V : Set E)).add_mem hl₁ hl₂,
        by abel⟩
    · rintro ⟨_, ⟨f, hf, g, hg, rfl⟩, l, hl, rfl⟩
      exact ⟨f + l, ⟨f, hf, l, hl, rfl⟩, g, ⟨g, hg, 0, (linealitySpace (V : Set E)).zero_mem,
        add_zero g⟩, by abel⟩
  simp only [iterSupportFaceSet_cons, hFA, hFB, hAB]
  exact iterSupportFaceSet_add_plus_submodule
    (fun v hv u hu ↦ (Submodule.mem_orthogonal _ u).mp hu v hv)
    hF₀ne hF₀cpt hF₀M hG₀ne hG₀cpt hG₀M us

end IterSupportFaceSetCone

/-! ### 6. $V$-polytopes -/

section VPolytope
section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `P ⊆ E` is a **$V$-polytope** with respect to a pointed cone `V : PointedCone ℝ E` if
`P = Q + V` for some convex polytope `Q` (`Convex.IsPolytope Q`). -/
def IsVPolytope (V : PointedCone ℝ E) (P : Set E) : Prop :=
  ∃ Q : Set E, IsPolytope Q ∧ P = Q + (V : Set E)
theorem isVPolytope_def (V : PointedCone ℝ E) (P : Set E) :
    IsVPolytope V P = ∃ Q : Set E, IsPolytope Q ∧ P = Q + (V : Set E) := rfl
@[simp, grind =] theorem isVPolytope_iff {V : PointedCone ℝ E} {P : Set E} :
    IsVPolytope V P ↔ ∃ Q : Set E, IsPolytope Q ∧ P = Q + (V : Set E) := Iff.rfl
theorem isVPolytope_iff_exists_finset (V : PointedCone ℝ E) (P : Set E) :
    IsVPolytope V P ↔ ∃ S : Finset E, P = convexHull ℝ (S : Set E) + (V : Set E) := by
  simp [isVPolytope_iff, isPolytope_iff]
theorem IsVPolytope.convex {V : PointedCone ℝ E} {P : Set E} (hP : IsVPolytope V P) :
    Convex ℝ P := by obtain ⟨Q, hQ, rfl⟩ := hP; exact hQ.convex.add V.convex
theorem isVPolytope_pointedCone (V : PointedCone ℝ E) : IsVPolytope V (V : Set E) := by
  refine ⟨{(0 : E)}, ⟨{0}, by simp⟩, ?_⟩; ext x; simp
theorem IsVPolytope.add {V : PointedCone ℝ E} {P₁ P₂ : Set E}
    (h₁ : IsVPolytope V P₁) (h₂ : IsVPolytope V P₂) : IsVPolytope V (P₁ + P₂) := by
  obtain ⟨Q₁, hQ₁, rfl⟩ := h₁; obtain ⟨Q₂, hQ₂, rfl⟩ := h₂
  refine ⟨Q₁ + Q₂, hQ₁.add hQ₂, ?_⟩; ext z; simp only [Set.mem_add, SetLike.mem_coe]; constructor
  · rintro ⟨_, ⟨q₁, hq₁, v₁, hv₁, rfl⟩, _, ⟨q₂, hq₂, v₂, hv₂, rfl⟩, rfl⟩
    exact ⟨q₁ + q₂, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, v₁ + v₂, V.add_mem hv₁ hv₂, by abel⟩
  · rintro ⟨_, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, v, hv, rfl⟩
    exact ⟨q₁ + v, ⟨q₁, hq₁, v, hv, rfl⟩, q₂, ⟨q₂, hq₂, 0, V.zero_mem, add_zero q₂⟩, by abel⟩
theorem IsVPolytope.smul_pos {V : PointedCone ℝ E} {P : Set E} (hP : IsVPolytope V P)
    {c : ℝ} (hc : 0 < c) : IsVPolytope V (c • P) := by
  obtain ⟨Q, hQ, rfl⟩ := hP; refine ⟨c • Q, hQ.image_linearMap (c • LinearMap.id), ?_⟩
  rw [smul_add, show c • (V : Set E) = (V : Set E) by
    ext x; simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', SetLike.mem_coe]
    exact ⟨fun h ↦ by simpa [smul_inv_smul₀ hc.ne'] using V.smul_mem hc.le h,
      fun h ↦ V.smul_mem (inv_pos.mpr hc).le h⟩]
theorem IsVPolytope.vadd {V : PointedCone ℝ E} {P : Set E} (hP : IsVPolytope V P) (a : E) :
    IsVPolytope V (a +ᵥ P) := by
  obtain ⟨Q, hQ, rfl⟩ := hP
  have hQa : IsPolytope (a +ᵥ Q) := by
    convert hQ.translate a using 1; ext x; simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, add_comm y a ▸ h⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, add_comm a y ▸ h⟩⟩
  refine ⟨a +ᵥ Q, hQa, ?_⟩
  ext z; simp only [Set.mem_vadd_set, Set.mem_add, vadd_eq_add, SetLike.mem_coe]; constructor
  · rintro ⟨_, ⟨q, hq, v, hv, rfl⟩, rfl⟩; exact ⟨a + q, ⟨q, hq, rfl⟩, v, hv, by abel⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, v, hv, rfl⟩; exact ⟨q + v, ⟨q, hq, v, hv, rfl⟩, by abel⟩
theorem isVPolytope_bot_iff_isPolytope {P : Set E} :
    IsVPolytope (⊥ : PointedCone ℝ E) P ↔ IsPolytope P := by simp [isVPolytope_iff]
end Algebra

section Topology
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem IsVPolytope.isClosed {V : PointedCone ℝ E} (hV : IsClosed (V : Set E))
    {P : Set E} (hP : IsVPolytope V P) : IsClosed P := by
  obtain ⟨Q, hQ, rfl⟩ := hP; exact hV.add_left_of_isCompact hQ.isCompact

theorem IsVPolytope.recessionCone_eq {V : PointedCone ℝ E} (hV : IsClosed (V : Set E))
    {P : Set E} (hP : IsVPolytope V P) (hPne : P.Nonempty) : Set.recessionCone ℝ P = V := by
  obtain ⟨Q, hQ, rfl⟩ := hP
  have hQne : Q.Nonempty := by
    by_contra hQe; rw [Set.not_nonempty_iff_eq_empty] at hQe
    rw [hQe, Set.empty_add] at hPne; exact Set.not_nonempty_empty hPne
  refine PointedCone.ext fun v ↦ ?_; rw [Set.mem_recessionCone]; constructor
  · intro hv; obtain ⟨q₀, hq₀⟩ := hQne
    have hq₀P : q₀ ∈ Q + (V : Set E) := ⟨q₀, hq₀, 0, V.zero_mem, add_zero q₀⟩
    have hex : ∀ n : ℕ, ∃ q ∈ Q, v + (((n : ℝ) + 1)⁻¹) • (q₀ - q) ∈ (V : Set E) := fun n ↦ by
      have hn : 0 < (n : ℝ) + 1 := by positivity
      obtain ⟨q, hq, w, hw, hsum⟩ := hv q₀ hq₀P ((n : ℝ) + 1) hn.le
      refine ⟨q, hq, ?_⟩
      have h1 : ((n : ℝ) + 1) • v = (q - q₀) + w := by
        have : q₀ + ((n : ℝ) + 1) • v = q + w := hsum.symm
        rw [← eq_sub_iff_add_eq'] at this; rw [this]; abel
      rw [show v + (((n : ℝ) + 1)⁻¹) • (q₀ - q) = (((n : ℝ) + 1)⁻¹) • w by
        rw [show v + (((n : ℝ) + 1)⁻¹) • (q₀ - q) =
          (((n : ℝ) + 1)⁻¹) • (((n : ℝ) + 1) • v + (q₀ - q)) by
            rw [smul_add, inv_smul_smul₀ hn.ne'], h1,
          show (q - q₀) + w + (q₀ - q) = w by abel]]
      exact V.smul_mem (inv_pos.mpr hn).le hw
    choose qseq hqseq hvseq using hex
    obtain ⟨q_lim, -, hcl⟩ := hQ.isCompact.exists_mapClusterPt_of_frequently
      (Filter.Frequently.of_forall hqseq : ∃ᶠ n : ℕ in atTop, qseq n ∈ Q)
    rw [← SetLike.mem_coe, ← hV.closure_eq, mem_closure_iff_nhds]; intro O hO
    have hcont : ContinuousAt (fun p : ℝ × E ↦ v + p.1 • (q₀ - p.2)) (0, q_lim) :=
      (continuous_const.add
        (continuous_fst.smul (continuous_const.sub continuous_snd))).continuousAt
    have hmem_nhds := hcont.preimage_mem_nhds (by simpa using hO)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_nhds
    obtain ⟨U, hU, W, hW, hUW⟩ := hmem_nhds
    have hU_ev : ∀ᶠ n : ℕ in atTop, (((n : ℝ) + 1)⁻¹) ∈ U := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.eventually hU
    have hW_fr : ∃ᶠ n : ℕ in atTop, qseq n ∈ W := by
      rw [mapClusterPt_iff_frequently] at hcl; exact hcl W hW
    obtain ⟨n, hnW, hnU⟩ := (hW_fr.and_eventually hU_ev).exists
    exact ⟨v + (((n : ℝ) + 1)⁻¹) • (q₀ - qseq n),
      @hUW (((n : ℝ) + 1)⁻¹, qseq n) ⟨hnU, hnW⟩, hvseq n⟩
  · rintro hv _ ⟨q, hq, w, hw, rfl⟩ t ht
    exact ⟨q, hq, w + t • v, V.add_mem hw (V.smul_mem ht hv), by simp only [add_assoc]⟩
end Topology

section Witnesses

theorem not_isVPolytope_bot_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ IsVPolytope (⊥ : PointedCone ℝ E) (Set.univ : Set E) := by
  rw [isVPolytope_bot_iff_isPolytope]; exact not_isPolytope_univ

theorem not_isVPolytope_bot_closedBall_fin_two :
    ¬ IsVPolytope (⊥ : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [isVPolytope_bot_iff_isPolytope]; intro hP
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[Real.cos t, Real.sin t]
  have hnorm_u (t : ℝ) : ‖u t‖ = 1 := by
    have hsq : ‖u t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (u t)]
  have hu_mem (t : ℝ) :
      u t ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).extremePoints ℝ := by
    refine ⟨by simp [Metric.mem_closedBall, dist_zero_right, hnorm_u], fun x hx y hy hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
    have hinner : a * ⟪x, u t⟫ + b * ⟪y, u t⟫ = 1 := by
      calc a * ⟪x, u t⟫ + b * ⟪y, u t⟫ = ⟪a • x + b • y, u t⟫ := by
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        _ = ⟪u t, u t⟫ := by rw [heq]
        _ = ‖u t‖ ^ 2 := real_inner_self_eq_norm_sq _
        _ = 1 := by rw [hnorm_u]; ring
    have hbd {z : EuclideanSpace ℝ (Fin 2)}
        (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : ⟪z, u t⟫ ≤ 1 := by
      have hnz : ‖z‖ ≤ 1 := by simpa [dist_zero_right] using hz
      have hcs := (le_abs_self _).trans (abs_real_inner_le_norm z (u t))
      rw [hnorm_u, mul_one] at hcs; exact hcs.trans hnz
    have hxe : ⟪x, u t⟫ = 1 := by nlinarith [hbd hx, hbd hy]
    have hnx : ‖x‖ ≤ 1 := by simpa [dist_zero_right] using hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      have hsub : ‖x - u t‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, hxe, hnorm_u]; nlinarith [sq_nonneg (1 - ‖x‖), norm_nonneg x]
      nlinarith [norm_nonneg (x - u t)]))
  have hinj : Set.InjOn u (Set.Icc 0 Real.pi) := fun t₁ ht₁ t₂ ht₂ heq ↦
    Real.strictAntiOn_cos.injOn ht₁ ht₂
      (by simpa [u] using congrFun (congrArg WithLp.ofLp heq) 0)
  exact (Set.Icc_infinite Real.pi_pos).image hinj
    (hP.extremePoints_finite.subset (Set.image_subset_iff.mpr fun t _ ↦ hu_mem t))

end Witnesses

end VPolytope

end Convex
