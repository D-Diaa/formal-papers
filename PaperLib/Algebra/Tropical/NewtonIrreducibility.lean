module

public import PaperLib.Algebra.Tropical.JointNewtonPolytope
public import PaperLib.Algebra.Tropical.NewtonPolytope
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Integral Polytopes, Gao's Pyramid Theorem, and Newton-Polytope Irreducibility

1. **Integral points, polytopes, and decomposability**: `Convex.IsIntegralPoint`,
   `Convex.IsIntegralPolytope`, `Convex.IntegrallyDecomposable`,
   and `Convex.IntegrallyIndecomposable`.
2. **Gao's Pyramid Theorem**: `Convex.integrallyIndecomposable_pyramid_iff_extremePoints`,
   `Convex.integrallyIndecomposable_pyramid_finset_real_iff`,
   `Convex.integrallyIndecomposable_pyramid_iff`, `Convex.integrallyIndecomposable_segment_iff`.
3. **Gao's Irreducibility Criterion**: `MvPolynomial.isIntegralPolytope_newtonPolytope`,
   `MvPolynomial.eq_monomial_of_newtonPolytope_subsingleton`,
   `MvPolynomial.isAbsolutelyIrreducible_of_integrallyIndecomposable`,
   `MvPolynomial.irreducible_map_of_integrallyIndecomposable_of_isUnit_coeff`.
-/

public section

open scoped Pointwise

universe u v w

/-! ### 1. Integral points, integral polytopes, and integral decomposability -/

namespace Convex

section IntegralPointsAndPolytopes

variable {ι : Type*}

/-- A vector `x : ι → ℝ` is an *integral point* if every coordinate `x i` is an integer cast. -/
def IsIntegralPoint (x : ι → ℝ) : Prop := ∀ i : ι, ∃ z : ℤ, x i = (z : ℝ)

/-- Explicit defining equivalence for `Convex.IsIntegralPoint`. -/
theorem isIntegralPoint_def (x : ι → ℝ) :
    IsIntegralPoint x ↔ ∀ i : ι, ∃ z : ℤ, x i = (z : ℝ) := Iff.rfl

/-- Simplification characterization of `Convex.IsIntegralPoint`. -/
@[simp, grind =] theorem isIntegralPoint_iff {x : ι → ℝ} :
    IsIntegralPoint x ↔ ∀ i : ι, ∃ z : ℤ, x i = (z : ℝ) := Iff.rfl

/-- Every integer vector cast `fun i ↦ (z i : ℝ)` is an integral point. -/
theorem isIntegralPoint_intCast (z : ι → ℤ) : IsIntegralPoint (fun i ↦ (z i : ℝ)) :=
  fun i ↦ ⟨z i, rfl⟩

/-- The zero vector `0 : ι → ℝ` is an integral point. -/
theorem isIntegralPoint_zero : IsIntegralPoint (0 : ι → ℝ) := fun _ ↦ ⟨0, by simp⟩

/-- The sum of two integral points is an integral point. -/
theorem isIntegralPoint_add {x y : ι → ℝ} (hx : IsIntegralPoint x) (hy : IsIntegralPoint y) :
    IsIntegralPoint (x + y) := fun i ↦
  let ⟨a, ha⟩ := hx i; let ⟨b, hb⟩ := hy i; ⟨a + b, by simp [ha, hb]⟩

/-- The negation of an integral point is an integral point. -/
theorem isIntegralPoint_neg {x : ι → ℝ} (hx : IsIntegralPoint x) : IsIntegralPoint (-x) :=
  fun i ↦ let ⟨a, ha⟩ := hx i; ⟨-a, by simp [ha]⟩

/-- The difference of two integral points is an integral point. -/
theorem isIntegralPoint_sub {x y : ι → ℝ} (hx : IsIntegralPoint x) (hy : IsIntegralPoint y) :
    IsIntegralPoint (x - y) :=
  sub_eq_add_neg x y ▸ isIntegralPoint_add hx (isIntegralPoint_neg hy)

/-- Integer scalar multiples of an integral point are integral points. -/
theorem isIntegralPoint_zsmul (k : ℤ) {x : ι → ℝ} (hx : IsIntegralPoint x) :
    IsIntegralPoint ((k : ℝ) • x) := fun i ↦ let ⟨a, ha⟩ := hx i; ⟨k * a, by simp [ha]⟩

/-- Natural scalar multiples of an integral point are integral points. -/
theorem isIntegralPoint_nsmul (k : ℕ) {x : ι → ℝ} (hx : IsIntegralPoint x) :
    IsIntegralPoint ((k : ℝ) • x) := isIntegralPoint_zsmul (k : ℤ) hx

/-- A subset `P ⊆ ι → ℝ` is an *integral polytope* if it is the real convex hull of a finite set
of integral points. -/
def IsIntegralPolytope (P : Set (ι → ℝ)) : Prop :=
  ∃ S : Finset (ι → ℝ), (∀ x ∈ S, IsIntegralPoint x) ∧ P = convexHull ℝ (S : Set (ι → ℝ))

/-- Explicit defining equivalence for `Convex.IsIntegralPolytope`. -/
theorem isIntegralPolytope_def (P : Set (ι → ℝ)) : IsIntegralPolytope P ↔
    ∃ S : Finset (ι → ℝ), (∀ x ∈ S, IsIntegralPoint x) ∧ P = convexHull ℝ (S : Set (ι → ℝ)) :=
  Iff.rfl

/-- Characterization of `Convex.IsIntegralPolytope`. -/
@[grind =] theorem isIntegralPolytope_iff {P : Set (ι → ℝ)} : IsIntegralPolytope P ↔
    ∃ S : Finset (ι → ℝ), (∀ x ∈ S, IsIntegralPoint x) ∧ P = convexHull ℝ (S : Set (ι → ℝ)) :=
  Iff.rfl

/-- The empty set is an integral polytope. -/
@[simp] theorem isIntegralPolytope_empty : IsIntegralPolytope (∅ : Set (ι → ℝ)) :=
  ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩

/-- A singleton of an integral point is an integral polytope. -/
theorem isIntegralPolytope_singleton {x : ι → ℝ} (hx : IsIntegralPoint x) :
    IsIntegralPolytope ({x} : Set (ι → ℝ)) := by
  classical
  exact ⟨{x}, fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ hx, by simp [convexHull_singleton]⟩

/-- The Minkowski sum of two integral polytopes is an integral polytope. -/
theorem isIntegralPolytope_add {A B : Set (ι → ℝ)} (hA : IsIntegralPolytope A)
    (hB : IsIntegralPolytope B) : IsIntegralPolytope (A + B) := by
  classical
  rcases hA with ⟨S₁, hS₁, rfl⟩; rcases hB with ⟨S₂, hS₂, rfl⟩
  refine ⟨(S₁ ×ˢ S₂).image (fun p ↦ p.1 + p.2), fun z hz ↦ ?_,
    by rw [← convexHull_add]; congr 1; ext z; simp [Set.mem_add]⟩
  rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
  exact isIntegralPoint_add (hS₁ x (Finset.mem_product.mp hxy).1)
    (hS₂ y (Finset.mem_product.mp hxy).2)

/-- Every integral polytope is compact in the product topology on `ι → ℝ`. -/
theorem IsIntegralPolytope.isCompact {P : Set (ι → ℝ)} (hP : IsIntegralPolytope P) :
    IsCompact P := by rcases hP with ⟨S, _, rfl⟩; exact S.finite_toSet.isCompact_convexHull ℝ

/-- Every integral polytope is convex over `ℝ`. -/
theorem IsIntegralPolytope.convex {P : Set (ι → ℝ)} (hP : IsIntegralPolytope P) :
    Convex ℝ P := by rcases hP with ⟨S, _, rfl⟩; exact convex_convexHull ℝ _

/-- Every integral polytope is closed in the product topology on `ι → ℝ`. -/
theorem IsIntegralPolytope.isClosed {P : Set (ι → ℝ)} (hP : IsIntegralPolytope P) :
    IsClosed P := hP.isCompact.isClosed

/-- Natural scalar dilations preserve integral polytopes. -/
theorem IsIntegralPolytope.nsmul {P : Set (ι → ℝ)} (hP : IsIntegralPolytope P) (d : ℕ) :
    IsIntegralPolytope ((d : ℝ) • P) := by
  classical
  rcases hP with ⟨S, hS, rfl⟩
  refine ⟨S.image ((d : ℝ) • ·), fun y hy ↦ ?_,
    by rw [← convexHull_smul]; congr 1; ext y; simp [Set.mem_smul_set]⟩
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact isIntegralPoint_nsmul d (hS x hx)

/-- Every extreme point of an integral polytope is an integral point. -/
theorem IsIntegralPolytope.extremePoints_subset_isIntegralPoint {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) {x : ι → ℝ} (hx : x ∈ P.extremePoints ℝ) :
    IsIntegralPoint x := by
  rcases hP with ⟨S, hS, rfl⟩; exact hS x (extremePoints_convexHull_subset hx)

/-- By Krein–Milman and finiteness of extreme points, every integral polytope equals the convex
hull of its extreme points. -/
theorem IsIntegralPolytope.convexHull_extremePoints {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) : convexHull ℝ (P.extremePoints ℝ) = P := by
  have hcomp : IsCompact (convexHull ℝ (P.extremePoints ℝ)) := by
    rcases hP with ⟨S, _, rfl⟩
    exact (S.finite_toSet.subset extremePoints_convexHull_subset).isCompact_convexHull ℝ
  simpa [hcomp.isClosed.closure_eq] using
    closure_convexHull_extremePoints hP.isCompact hP.convex

/-- An integral polytope `P ⊆ ι → ℝ` is *integrally decomposable* if `P = A + B` for two
nontrivial integral polytopes `A` and `B` (each having at least two points). -/
def IntegrallyDecomposable (P : Set (ι → ℝ)) : Prop := ∃ A B : Set (ι → ℝ),
  IsIntegralPolytope A ∧ IsIntegralPolytope B ∧ A.Nontrivial ∧ B.Nontrivial ∧ P = A + B

/-- Explicit defining equivalence for `Convex.IntegrallyDecomposable`. -/
theorem integrallyDecomposable_def (P : Set (ι → ℝ)) : IntegrallyDecomposable P ↔
    ∃ A B : Set (ι → ℝ),
      IsIntegralPolytope A ∧ IsIntegralPolytope B ∧ A.Nontrivial ∧ B.Nontrivial ∧ P = A + B :=
  Iff.rfl

/-- Characterization of `Convex.IntegrallyDecomposable`. -/
@[grind =] theorem integrallyDecomposable_iff {P : Set (ι → ℝ)} : IntegrallyDecomposable P ↔
    ∃ A B : Set (ι → ℝ),
      IsIntegralPolytope A ∧ IsIntegralPolytope B ∧ A.Nontrivial ∧ B.Nontrivial ∧ P = A + B :=
  Iff.rfl

/-- Every integrally decomposable polytope has at least two points. -/
theorem IntegrallyDecomposable.nontrivial {P : Set (ι → ℝ)} (hP : IntegrallyDecomposable P) :
    P.Nontrivial := by
  rcases hP with ⟨A, B, _, _, ⟨a₁, ha₁, a₂, ha₂, ha⟩, ⟨b, hb, _⟩, rfl⟩
  exact ⟨a₁ + b, Set.add_mem_add ha₁ hb, a₂ + b, Set.add_mem_add ha₂ hb,
    fun h ↦ ha (add_right_cancel h)⟩

/-- An integral polytope `P ⊆ ι → ℝ` is *integrally indecomposable* if it is an integral
polytope that is not integrally decomposable. -/
def IntegrallyIndecomposable (P : Set (ι → ℝ)) : Prop :=
  IsIntegralPolytope P ∧ ¬ IntegrallyDecomposable P

/-- Explicit defining equivalence for `Convex.IntegrallyIndecomposable`. -/
theorem integrallyIndecomposable_def (P : Set (ι → ℝ)) :
    IntegrallyIndecomposable P ↔ IsIntegralPolytope P ∧ ¬ IntegrallyDecomposable P := Iff.rfl

/-- Simplification characterization of `Convex.IntegrallyIndecomposable`. -/
@[simp, grind =] theorem integrallyIndecomposable_iff {P : Set (ι → ℝ)} :
    IntegrallyIndecomposable P ↔ IsIntegralPolytope P ∧ ¬ IntegrallyDecomposable P := Iff.rfl

/-- Every singleton of an integral point is integrally indecomposable. -/
theorem integrallyIndecomposable_singleton {x : ι → ℝ} (hx : IsIntegralPoint x) :
    IntegrallyIndecomposable ({x} : Set (ι → ℝ)) := ⟨isIntegralPolytope_singleton hx,
  fun hdec ↦ let ⟨a, ha, b, hb, hab⟩ := hdec.nontrivial; hab (by simp_all)⟩

private lemma nontrivial_add_singleton {C : Set (ι → ℝ)} {t : ι → ℝ} (hC : C.Nontrivial) :
    (C + {t}).Nontrivial := let ⟨x, hx, y, hy, hxy⟩ := hC
  ⟨x + t, Set.add_mem_add hx rfl, y + t, Set.add_mem_add hy rfl, fun h ↦ hxy (add_right_cancel h)⟩

private lemma integrallyIndecomposable_add_singleton_iff {P : Set (ι → ℝ)} {t : ι → ℝ}
    (ht : IsIntegralPoint t) :
    IntegrallyIndecomposable (P + {t}) ↔ IntegrallyIndecomposable P := by
  have hc : (P + {t}) + {-t} = P := by ext x; simp
  have hi : ∀ {Q : Set (ι → ℝ)} {s}, IsIntegralPoint s → IsIntegralPolytope Q →
      IsIntegralPolytope (Q + {s}) := fun hs hQ ↦
    isIntegralPolytope_add hQ (isIntegralPolytope_singleton hs)
  have hd : ∀ {Q : Set (ι → ℝ)} {s}, IsIntegralPoint s → IntegrallyDecomposable Q →
      IntegrallyDecomposable (Q + {s}) := by
    rintro Q s hs ⟨A, B, hA, hB, hAnt, hBnt, rfl⟩
    exact ⟨A + {s}, B, hi hs hA, hB, nontrivial_add_singleton hAnt, hBnt, add_right_comm A B {s}⟩
  exact and_congr ⟨fun h ↦ hc ▸ hi (isIntegralPoint_neg ht) h, hi ht⟩
    (not_congr ⟨fun h ↦ hc ▸ hd (isIntegralPoint_neg ht) h, hd ht⟩)

end IntegralPointsAndPolytopes

/-! ### 2. Gao's Pyramid Theorem -/

section GaoPyramid

private lemma convexHull_insert_convexHull {ι : Type*} (v : ι → ℝ) (S : Set (ι → ℝ)) :
    convexHull ℝ (insert v (convexHull ℝ S)) = convexHull ℝ (insert v S) :=
  le_antisymm (convexHull_min (fun _ h ↦ h.elim (fun e ↦ e ▸ subset_convexHull ℝ _
    (Set.mem_insert _ _)) (fun hx ↦ convexHull_mono (Set.subset_insert v S) hx))
    (convex_convexHull ℝ _)) (convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ S)))

private lemma add_singleton_extremePoints {ι : Type*} (P : Set (ι → ℝ)) (t : ι → ℝ) :
    (P + {t}).extremePoints ℝ = P.extremePoints ℝ + {t} := by
  ext z; simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left]; constructor
  · intro hz; refine ⟨z - t, ⟨?_, ?_⟩, sub_add_cancel z t⟩
    · rcases Set.mem_add.mp hz.1 with ⟨x, hx, u, hu, hxy⟩
      simpa [← hxy, Set.mem_singleton_iff.mp hu] using hx
    · rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hseg⟩
      exact eq_sub_of_add_eq (hz.2 (Set.add_mem_add hx₁ rfl) (Set.add_mem_add hx₂ rfl)
        ⟨a, b, ha, hb, hab, by rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab,
          one_smul, hseg, sub_add_cancel]⟩)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Set.add_mem_add hx.1 rfl, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hseg⟩ ↦ ?_⟩
    simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left] at hy₁ hy₂
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩; rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at hseg
    rw [hx.2 hx₁ hx₂ ⟨a, b, ha, hb, hab, add_right_cancel hseg⟩]

private lemma pyramid_zero_eq_cone_hull {ι : Type*} {Q : Set (ι → ℝ)} (hQ_conv : Convex ℝ Q)
    (hQ_ne : Q.Nonempty) : convexHull ℝ (insert (0 : ι → ℝ) Q) =
      {x : ι → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Q, x = t • q} := by
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro x (rfl | hxQ)
    · obtain ⟨q₀, hq₀⟩ := hQ_ne; exact ⟨0, ⟨le_rfl, zero_le_one⟩, q₀, hq₀, (zero_smul ℝ q₀).symm⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, x, hxQ, (one_smul ℝ x).symm⟩
  · rintro x ⟨t₁, ⟨ht₁0, _⟩, q₁, hq₁, rfl⟩ y ⟨t₂, ⟨ht₂0, _⟩, q₂, hq₂, rfl⟩ a b ha hb hab
    let t : ℝ := a * t₁ + b * t₂
    have ht0 : 0 ≤ t := add_nonneg (mul_nonneg ha ht₁0) (mul_nonneg hb ht₂0)
    rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
    · have h1 : a * t₁ = 0 := by have := mul_nonneg ha ht₁0; have := mul_nonneg hb ht₂0; linarith
      obtain ⟨q₀, hq₀⟩ := hQ_ne; exact ⟨0, ⟨le_rfl, zero_le_one⟩, q₀, hq₀,
        by simp [smul_smul, h1, show b * t₂ = 0 by linarith]⟩
    · exact ⟨t, ⟨ht0, by nlinarith⟩, ((a * t₁) / t) • q₁ + ((b * t₂) / t) • q₂,
        hQ_conv hq₁ hq₂ (div_nonneg (mul_nonneg ha ht₁0) ht_pos.le) (div_nonneg
          (mul_nonneg hb ht₂0) ht_pos.le) (by rw [← add_div, div_self ht_pos.ne']),
        by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [ht_pos.ne']⟩
  · rintro x ⟨t, ⟨ht0, ht1⟩, q, hq, rfl⟩
    simpa using (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Set.mem_insert _ _)) (subset_convexHull ℝ _ (Set.mem_insert_of_mem _
        hq)) ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, by simp⟩

private lemma pyramid_zero_eval_props {ι : Type*} {Q : Set (ι → ℝ)} (hQ_conv : Convex ℝ Q)
    (hQ_ne : Q.Nonempty) {L : (ι → ℝ) →ₗ[ℝ] ℝ} (hL : ∀ q ∈ Q, L q = -1) :
    (∀ x ∈ convexHull ℝ (insert (0 : ι → ℝ) Q), -1 ≤ L x ∧ L x ≤ 0) ∧
    (∀ x ∈ convexHull ℝ (insert (0 : ι → ℝ) Q), L x = 0 → x = 0) ∧
    (∀ x ∈ convexHull ℝ (insert (0 : ι → ℝ) Q), ∀ α : ℝ, 0 < α → L x = -α →
      ∃ q ∈ Q, x = α • q) := by
  have heval : ∀ x ∈ convexHull ℝ (insert (0 : ι → ℝ) Q),
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Q, x = t • q ∧ L x = -t := fun x hx ↦ by
    rw [pyramid_zero_eq_cone_hull hQ_conv hQ_ne] at hx; rcases hx with ⟨t, ht, q, hq, rfl⟩
    exact ⟨t, ht, q, hq, rfl, by rw [map_smul, smul_eq_mul, hL q hq]; ring⟩
  refine ⟨fun x hx ↦ ?_, fun x hx _ ↦ ?_, fun x hx α _ _ ↦ ?_⟩
  · rcases heval x hx with ⟨t, ⟨_, _⟩, _, _, _, hLx⟩; rw [hLx]; exact ⟨by linarith, by linarith⟩
  · rcases heval x hx with ⟨t, -, q, _, rfl, hLx⟩; simp [show t = 0 by linarith]
  · rcases heval x hx with ⟨t, -, q, hq, rfl, hLx⟩; exact ⟨q, hq, by rw [show t = α by linarith]⟩

private lemma exists_max_linear_on_polytope {ι : Type*} {A : Set (ι → ℝ)}
    (hA : IsIntegralPolytope A) (hA_ne : A.Nonempty) (L : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ a₀ ∈ A, IsIntegralPoint a₀ ∧ ∀ a ∈ A, L a ≤ L a₀ := by
  rcases hA with ⟨S, hS, rfl⟩
  obtain ⟨a₀, ha₀_S, ha₀_max⟩ := Finset.exists_max_image S L
    (Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hA_ne)
  have hconv : Convex ℝ {x : ι → ℝ | L x ≤ L a₀} := fun x hx y hy s t hs ht hst ↦ by
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    linarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht,
      show s * L a₀ + t * L a₀ = L a₀ by rw [← add_mul, hst, one_mul]]
  exact ⟨a₀, subset_convexHull ℝ _ ha₀_S, hS a₀ ha₀_S,
    fun _ ha ↦ convexHull_min (fun _ hx ↦ ha₀_max _ hx) hconv ha⟩

private lemma integrallyDecomposable_pyramid_zero_of_dvd {ι : Type*} {Q : Set (ι → ℝ)}
    (hQ : IsIntegralPolytope Q) (hQ_ne : Q.Nonempty) {L : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hL : ∀ q ∈ Q, L q = -1) {d : ℕ} (hd : 2 ≤ d)
    (hdiv : ∀ q ∈ Q.extremePoints ℝ, IsIntegralPoint ((d : ℝ)⁻¹ • q)) :
    IntegrallyDecomposable (convexHull ℝ (insert (0 : ι → ℝ) Q)) := by
  classical
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hconv_ext := hQ.convexHull_extremePoints; rcases hQ with ⟨S_Q, _, hQeq⟩
  have hE_fin : (Q.extremePoints ℝ).Finite :=
    hQeq ▸ S_Q.finite_toSet.subset extremePoints_convexHull_subset
  let S : Set (ι → ℝ) := convexHull ℝ (insert (0 : ι → ℝ) ((d : ℝ)⁻¹ • Q))
  have hS_int : IsIntegralPolytope S := ⟨insert 0 (hE_fin.toFinset.image ((d : ℝ)⁻¹ • ·)),
    fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ isIntegralPoint_zero) fun hx₁ ↦
      let ⟨q, hq, he⟩ := Finset.mem_image.mp hx₁; he ▸ hdiv q (hE_fin.mem_toFinset.mp hq),
    by have hS₁ : ((hE_fin.toFinset.image ((d : ℝ)⁻¹ • ·) : Finset (ι → ℝ)) : Set (ι → ℝ)) =
         (d : ℝ)⁻¹ • Q.extremePoints ℝ := by ext y; simp [hE_fin.coe_toFinset]
       rw [Finset.coe_insert, hS₁, ← convexHull_insert_convexHull, convexHull_smul, hconv_ext]⟩
  have hdS : (d : ℝ) • S = convexHull ℝ (insert (0 : ι → ℝ) Q) := by
    rw [← convexHull_smul]; congr 1; ext x; simp only [Set.mem_smul_set, Set.mem_insert_iff]
    exact ⟨by rintro ⟨y, rfl | ⟨q, hq, rfl⟩, rfl⟩; exacts [Or.inl (smul_zero _),
        Or.inr (by simpa [smul_smul, mul_inv_cancel₀ hd_ne] using hq)],
      by rintro (rfl | hxQ); exacts [⟨0, Or.inl rfl, smul_zero _⟩,
        ⟨(d : ℝ)⁻¹ • x, Or.inr ⟨x, hxQ, rfl⟩, by simp [smul_smul, mul_inv_cancel₀ hd_ne]⟩]⟩
  have hP_sum : convexHull ℝ (insert (0 : ι → ℝ) Q) = S + ((d - 1 : ℕ) : ℝ) • S := by
    rw [← hdS, ← show (1 : ℝ) + ((d - 1 : ℕ) : ℝ) = (d : ℝ) by norm_cast; omega]
    simpa [one_smul] using hS_int.convex.add_smul zero_le_one (Nat.cast_nonneg (d - 1))
  obtain ⟨q₀, hq₀⟩ := hQ_ne; let q₁ : ι → ℝ := (d : ℝ)⁻¹ • q₀
  have h0S : (0 : ι → ℝ) ∈ S := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hq₁S : q₁ ∈ S := subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨q₀, hq₀, rfl⟩)
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ inv_ne_zero hd_ne (by
    have hLq₁ : L q₁ = -(d : ℝ)⁻¹ := by simp [q₁, map_smul, hL q₀ hq₀]
    rw [h0, map_zero] at hLq₁; linarith)
  exact ⟨S, ((d - 1 : ℕ) : ℝ) • S, hS_int, hS_int.nsmul (d - 1),
    ⟨0, h0S, q₁, hq₁S, hq₁_ne.symm⟩, ⟨0, ⟨0, h0S, smul_zero _⟩, ((d - 1 : ℕ) : ℝ) • q₁,
      ⟨q₁, hq₁S, rfl⟩, fun h0 ↦ hq₁_ne ((smul_eq_zero.mp h0.symm).resolve_left
        (Nat.cast_ne_zero.mpr (by omega)))⟩, hP_sum⟩

private lemma exists_dvd_of_integrallyDecomposable_pyramid_zero {ι : Type*} {Q : Set (ι → ℝ)}
    (hQ : IsIntegralPolytope Q) (hQ_ne : Q.Nonempty) {L : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hL : ∀ q ∈ Q, L q = -1)
    (hdec : IntegrallyDecomposable (convexHull ℝ (insert (0 : ι → ℝ) Q))) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ q ∈ Q.extremePoints ℝ, IsIntegralPoint ((d : ℝ)⁻¹ • q) := by
  let P₀ : Set (ι → ℝ) := convexHull ℝ (insert (0 : ι → ℝ) Q)
  obtain ⟨hP_le, hP_zero, hP_cone⟩ := pyramid_zero_eval_props hQ.convex hQ_ne hL
  rcases hdec with ⟨A, B, hA, hB, hA_nt, hB_nt, hP_eq⟩
  obtain ⟨a₀, ha₀A, ha₀_int, hA_max⟩ := exists_max_linear_on_polytope hA hA_nt.nonempty L
  obtain ⟨b₀, hb₀B, hb₀_int, hB_max⟩ := exists_max_linear_on_polytope hB hB_nt.nonempty L
  obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := Set.mem_add.mp (show (0 : ι → ℝ) ∈ A + B from
    hP_eq ▸ subset_convexHull ℝ _ (Set.mem_insert _ _))
  have hab0P : a₀ + b₀ ∈ P₀ :=
    show a₀ + b₀ ∈ convexHull ℝ (insert 0 Q) from hP_eq ▸ Set.add_mem_add ha₀A hb₀B
  have hab0_zero : a₀ + b₀ = 0 := hP_zero _ hab0P (le_antisymm (hP_le _ hab0P).2 (by
    have h0L : L a₁ + L b₁ = 0 := by rw [← map_add, hab₁, map_zero]
    rw [map_add]; linarith [hA_max a₁ ha₁, hB_max b₁ hb₁]))
  let A' : Set (ι → ℝ) := A + {-a₀}; let B' : Set (ι → ℝ) := B + {-b₀}
  have hP'_eq : P₀ = A' + B' := by
    calc P₀ = A + B + {0} := by rw [show P₀ = A + B from hP_eq]; ext x; simp
      _ = A' + B' := by rw [show ({0} : Set (ι → ℝ)) = {-a₀} + {-b₀} by
          simp [← neg_add, hab0_zero]]; simp only [A', B', add_assoc, add_left_comm B {-a₀} {-b₀}]
  have hi : ∀ {C : Set (ι → ℝ)} {t}, IsIntegralPolytope C → IsIntegralPoint t →
      IsIntegralPolytope (C + {-t}) := fun hC ht ↦
    isIntegralPolytope_add hC (isIntegralPolytope_singleton (isIntegralPoint_neg ht))
  have h0A' : (0 : ι → ℝ) ∈ A' := ⟨a₀, ha₀A, -a₀, rfl, add_neg_cancel a₀⟩
  have h0B' : (0 : ι → ℝ) ∈ B' := ⟨b₀, hb₀B, -b₀, rfl, add_neg_cancel b₀⟩
  have hA'_sub : A' ⊆ P₀ := fun a ha ↦ hP'_eq ▸ (by simpa using Set.add_mem_add ha h0B')
  have hB'_sub : B' ⊆ P₀ := fun b hb ↦ hP'_eq ▸ (by simpa using Set.add_mem_add h0A' hb)
  have min_props : ∀ {C : Set (ι → ℝ)}, IsIntegralPolytope C → C.Nontrivial → C ⊆ P₀ →
      ∃ c ∈ C, 0 < -L c ∧ ∀ x ∈ C, -(-L c) ≤ L x := fun {C} hC hnt hsub ↦ by
    obtain ⟨c, hc, _, hmax⟩ := exists_max_linear_on_polytope hC hnt.nonempty (-L)
    have hmin : ∀ x ∈ C, -(-L c) ≤ L x := fun x hx ↦ by
      have := hmax x hx; simp only [LinearMap.neg_apply] at this; linarith
    obtain ⟨x, hx, hx0⟩ := hnt.exists_ne 0
    have := lt_of_le_of_ne (hP_le x (hsub hx)).2 fun h0 ↦ hx0 (hP_zero x (hsub hx) h0)
    exact ⟨c, hc, by linarith [hmin x hx], hmin⟩
  obtain ⟨a_min, ha_min_A', hα_pos, hA'_min⟩ :=
    min_props (hi hA ha₀_int) (nontrivial_add_singleton hA_nt) hA'_sub
  obtain ⟨b_min, hb_min_B', hβ_pos, hB'_min⟩ :=
    min_props (hi hB hb₀_int) (nontrivial_add_singleton hB_nt) hB'_sub
  let α : ℝ := -L a_min; let β : ℝ := -L b_min
  change 0 < α at hα_pos; change 0 < β at hβ_pos
  have hmemP : ∀ {q : ι → ℝ}, q ∈ Q → q ∈ P₀ :=
    fun hq ↦ subset_convexHull ℝ _ (Set.mem_insert_of_mem (0 : ι → ℝ) hq)
  have hαβ_eq : α + β = 1 := by
    obtain ⟨q₀, hq₀⟩ := hQ_ne
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (hP'_eq ▸ hmemP hq₀)
    have hLq : L a + L b = -1 := by rw [← map_add, hab, hL q₀ hq₀]
    have hle := (hP_le _ (hP'_eq ▸ Set.add_mem_add ha_min_A' hb_min_B')).1
    rw [map_add] at hle; linarith [hA'_min a ha, hB'_min b hb]
  have h_ext_int : ∀ q ∈ Q.extremePoints ℝ, IsIntegralPoint (α • q) := by
    intro q hq_ext; have hqQ : q ∈ Q := extremePoints_subset hq_ext
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (hP'_eq ▸ hmemP hqQ)
    have hLq : L a + L b = -1 := by rw [← map_add, hab, hL q hqQ]
    have hLa : L a = -α := by linarith [hA'_min a ha, hB'_min b hb]
    have hLb : L b = -β := by linarith [hA'_min a ha, hB'_min b hb]
    obtain ⟨q₁, hq₁Q, rfl⟩ := hP_cone a (hA'_sub ha) α hα_pos hLa
    obtain ⟨q₂, hq₂Q, rfl⟩ := hP_cone b (hB'_sub hb) β hβ_pos hLb
    have hq1 : q₁ = q := hq_ext.2 hq₁Q hq₂Q ⟨α, β, hα_pos, hβ_pos, hαβ_eq, hab⟩; subst hq1
    refine (hi hA ha₀_int).extremePoints_subset_isIntegralPoint ⟨ha, fun a₁ ha₁ a₂ ha₂
      ⟨c₁, c₂, hc₁, hc₂, hc_sum, hca⟩ ↦ ?_⟩
    have hLca : c₁ * L a₁ + c₂ * L a₂ = -α := by
      simpa [map_add, map_smul, smul_eq_mul, hLa] using congrArg L hca
    have hLa₁ : L a₁ = -α := by nlinarith [hA'_min a₁ ha₁, hA'_min a₂ ha₂]
    have hLa₂ : L a₂ = -α := by nlinarith [hA'_min a₁ ha₁, hA'_min a₂ ha₂]
    obtain ⟨p₁, hp₁Q, rfl⟩ := hP_cone a₁ (hA'_sub ha₁) α hα_pos hLa₁
    obtain ⟨p₂, hp₂Q, rfl⟩ := hP_cone a₂ (hA'_sub ha₂) α hα_pos hLa₂
    rw [hq_ext.2 hp₁Q hp₂Q ⟨c₁, c₂, hc₁, hc₂, hc_sum, by
      rw [← smul_right_inj hα_pos.ne']
      simpa [smul_add, smul_smul, mul_comm c₁ α, mul_comm c₂ α] using hca⟩]
  obtain ⟨q₀, hq₀_ext⟩ : (Q.extremePoints ℝ).Nonempty := by
    by_contra h0; rw [Set.not_nonempty_iff_eq_empty] at h0
    exact hQ_ne.ne_empty (by rw [← hQ.convexHull_extremePoints, h0, convexHull_empty])
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp fun h0 : q₀ = 0 ↦ by
    have := hL q₀ (extremePoints_subset hq₀_ext); rw [h0, map_zero] at this; linarith
  obtain ⟨n₀, hn₀⟩ := hQ.extremePoints_subset_isIntegralPoint hq₀_ext i₀
  obtain ⟨k₀, hk₀⟩ := h_ext_int q₀ hq₀_ext i₀
  let r : ℚ := (k₀ : ℚ) / (n₀ : ℚ)
  have hr_eq : (r : ℝ) = α := by
    simp only [r, Rat.cast_div, Rat.cast_intCast]
    rw [div_eq_iff (by simpa [hn₀] using hi₀)]; simpa [hn₀] using hk₀.symm
  have hd_ge2 : 2 ≤ r.den := by
    have := r.pos; by_contra hd_lt
    have hαZ : ((r.num : ℤ) : ℝ) = α := by
      rw [← hr_eq, ← (Rat.den_eq_one_iff r).mp (by omega)]; simp
    have h0 : (0 : ℤ) < r.num := (Int.cast_lt (R := ℝ)).mp (by simpa [hαZ] using hα_pos)
    have h1 : r.num < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by rw [hαZ]; norm_num; linarith)
    omega
  refine ⟨r.den, hd_ge2, fun q hq_ext i ↦ ?_⟩
  obtain ⟨z, hz⟩ := hQ.extremePoints_subset_isIntegralPoint hq_ext i
  obtain ⟨m, hm⟩ := h_ext_int q hq_ext i
  have hd_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmZ : r.num * z = m * (r.den : ℤ) := by
    exact_mod_cast show (r.num : ℝ) * z = m * r.den by
      have h1 : (r.num : ℝ) / r.den * z = m := by simpa [← hr_eq, Rat.cast_def, hz] using hm
      field_simp [hd_ne] at h1; linarith
  obtain ⟨w, hw⟩ := Int.natCast_dvd.mpr (r.reduced.symm.dvd_of_dvd_mul_left ⟨m.natAbs, by
    simpa [Int.natAbs_mul, mul_comm] using congrArg Int.natAbs hmZ⟩)
  refine ⟨w, ?_⟩; have hwR : (z : ℝ) = r.den * w := by exact_mod_cast hw
  change (r.den : ℝ)⁻¹ * q i = w; rw [hz, hwR]; field_simp [hd_ne]

/-- **Gao's Pyramid Theorem (Extreme-Points Form)**: let `Q ⊆ ι → ℝ` be a nonempty integral
polytope lying in an affine hyperplane `{x | ℓ x = c}`, and let `v : ι → ℝ` be an integral
point with `ℓ v ≠ c`. Then `conv(v, Q)` is integrally indecomposable iff no integer `d ≥ 2`
divides `q - v` across all extreme points `q` of `Q`. -/
theorem integrallyIndecomposable_pyramid_iff_extremePoints {ι : Type*} {Q : Set (ι → ℝ)}
    (hQ : IsIntegralPolytope Q) (hQ_ne : Q.Nonempty) {v : ι → ℝ} (hv : IsIntegralPoint v)
    {ℓ : (ι → ℝ) →ₗ[ℝ] ℝ} {c : ℝ} (hQc : ∀ q ∈ Q, ℓ q = c) (hvc : ℓ v ≠ c) :
    IntegrallyIndecomposable (convexHull ℝ (insert v Q)) ↔
      ¬ ∃ d : ℕ, 2 ≤ d ∧ ∀ q ∈ Q.extremePoints ℝ, IsIntegralPoint ((d : ℝ)⁻¹ • (q - v)) := by
  classical
  let Q₀ : Set (ι → ℝ) := Q + {-v}; let P₀ : Set (ι → ℝ) := convexHull ℝ (insert 0 Q₀)
  have hP_shift : convexHull ℝ (insert v Q) = P₀ + {v} := by
    rw [← convexHull_singleton (𝕜 := ℝ) v, ← convexHull_add]; congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_add, Set.mem_singleton_iff, exists_eq_left, Q₀]
    exact ⟨by rintro (rfl | hx); exacts [⟨0, Or.inl rfl, zero_add _⟩,
        ⟨x + -v, Or.inr ⟨x, hx, by simp⟩, by simp⟩],
      by rintro ⟨_, rfl | ⟨q, hq, rfl⟩, rfl⟩
         exacts [Or.inl (zero_add _), Or.inr (by simpa using hq)]⟩
  have hQ₀_int : IsIntegralPolytope Q₀ :=
    isIntegralPolytope_add hQ (isIntegralPolytope_singleton (isIntegralPoint_neg hv))
  have hQ₀_ne : Q₀.Nonempty := let ⟨q₀, hq₀⟩ := hQ_ne; ⟨q₀ + -v, Set.add_mem_add hq₀ rfl⟩
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := (ℓ v - c)⁻¹ • ℓ
  have hL : ∀ q₀ ∈ Q₀, L q₀ = -1 := by
    rintro _ ⟨q, hq, u, hu, rfl⟩; rw [Set.mem_singleton_iff] at hu; subst hu
    simp only [L, LinearMap.smul_apply, smul_eq_mul, map_add, map_neg, hQc q hq]
    field_simp [sub_ne_zero.mpr hvc]; ring
  have hext_iff : ∀ d : ℕ, (∀ q ∈ Q.extremePoints ℝ, IsIntegralPoint ((d : ℝ)⁻¹ • (q - v))) ↔
      (∀ q₀ ∈ Q₀.extremePoints ℝ, IsIntegralPoint ((d : ℝ)⁻¹ • q₀)) := fun d ↦ by
    have hE : Q₀.extremePoints ℝ = Q.extremePoints ℝ + {-v} := add_singleton_extremePoints Q (-v)
    simp only [hE, Set.mem_add, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨by rintro h _ ⟨q, hq, rfl⟩; simpa [sub_eq_add_neg] using h q hq,
      fun h q hq ↦ by simpa [sub_eq_add_neg] using h (q + -v) ⟨q, hq, rfl⟩⟩
  rw [hP_shift, integrallyIndecomposable_add_singleton_iff hv, integrallyIndecomposable_iff]
  refine ⟨fun ⟨_, hndec⟩ ⟨d, hd, hdiv⟩ ↦ hndec (integrallyDecomposable_pyramid_zero_of_dvd hQ₀_int
      hQ₀_ne hL hd ((hext_iff d).mp hdiv)), fun hndiv ↦ ⟨?_, fun hdec ↦ ?_⟩⟩
  · obtain ⟨S, hS, hS_eq⟩ := hQ₀_int
    exact ⟨insert 0 S, fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ isIntegralPoint_zero)
      (hS x), by dsimp only [P₀]; rw [Finset.coe_insert, hS_eq, convexHull_insert_convexHull]⟩
  · obtain ⟨d, hd, hdiv⟩ :=
      exists_dvd_of_integrallyDecomposable_pyramid_zero hQ₀_int hQ₀_ne hL hdec
    exact hndiv ⟨d, hd, (hext_iff d).mpr hdiv⟩

/-- **Gao's Pyramid Theorem (Real Vertex-Finset Form)**: specialization of
`Convex.integrallyIndecomposable_pyramid_iff_extremePoints` to a finite set `V` of extreme-point
vertices of the base polytope. -/
theorem integrallyIndecomposable_pyramid_finset_real_iff {ι : Type*} {V : Finset (ι → ℝ)}
    (hV_ne : V.Nonempty) (hV_int : ∀ q ∈ V, IsIntegralPoint q) {v : ι → ℝ}
    (hv_int : IsIntegralPoint v) {ℓ : (ι → ℝ) →ₗ[ℝ] ℝ} {c : ℝ}
    (hVc : ∀ q ∈ V, ℓ q = c) (hvc : ℓ v ≠ c)
    (hvert : ∀ q ∈ V, q ∈ (convexHull ℝ (V : Set (ι → ℝ))).extremePoints ℝ) :
    IntegrallyIndecomposable (convexHull ℝ (insert v (V : Set (ι → ℝ)))) ↔
      ¬ ∃ d : ℕ, 2 ≤ d ∧ ∀ q ∈ V, IsIntegralPoint ((d : ℝ)⁻¹ • (q - v)) := by
  let Q : Set (ι → ℝ) := convexHull ℝ (V : Set (ι → ℝ))
  have hQ_ne : Q.Nonempty := let ⟨q₀, hq₀⟩ := hV_ne; ⟨q₀, subset_convexHull ℝ _ hq₀⟩
  have hconv : Convex ℝ {x : ι → ℝ | ℓ x = c} := fun x hx y hy s t _ _ hst ↦ by
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]; linear_combination c * hst
  have hQc : ∀ q ∈ Q, ℓ q = c := fun _ hq ↦ convexHull_min (fun _ hx ↦ hVc _ hx) hconv hq
  have hQ_ext : Q.extremePoints ℝ = (V : Set (ι → ℝ)) :=
    Set.Subset.antisymm extremePoints_convexHull_subset fun q hq ↦ hvert q hq
  rw [← convexHull_insert_convexHull v (V : Set (ι → ℝ)),
    integrallyIndecomposable_pyramid_iff_extremePoints ⟨V, hV_int, rfl⟩ hQ_ne hv_int hQc hvc,
    hQ_ext]
  rfl

/-- **Gao's Pyramid Theorem (Coordinate GCD Form)**: for a finite coordinate type `ι`, a nonempty
finite set `Q_pts : Finset (ι → ℤ)` whose real casts are the extreme points of their convex hull
in `{x | ℓ x = c}`, and an integral apex `v : ι → ℤ` with `ℓ v ≠ c`, `conv(v, Q)` is
integrally indecomposable iff the GCD of all coordinates of `v - q` (`q ∈ Q_pts`) is `1`. -/
theorem integrallyIndecomposable_pyramid_iff {ι : Type*} [Fintype ι] {Q_pts : Finset (ι → ℤ)}
    (hQ_ne : Q_pts.Nonempty) (v : ι → ℤ) {ℓ : (ι → ℝ) →ₗ[ℝ] ℝ} {c : ℝ}
    (hQc : ∀ q ∈ Q_pts, ℓ (fun i ↦ (q i : ℝ)) = c)
    (hvc : ℓ (fun i ↦ (v i : ℝ)) ≠ c)
    (hvert : ∀ q ∈ Q_pts, (fun i ↦ (q i : ℝ)) ∈
      (convexHull ℝ ((fun q i ↦ (q i : ℝ)) '' (Q_pts : Set (ι → ℤ)))).extremePoints ℝ) :
    IntegrallyIndecomposable
        (convexHull ℝ (insert (fun i ↦ (v i : ℝ))
          ((fun q i ↦ (q i : ℝ)) '' (Q_pts : Set (ι → ℤ))))) ↔
      (Finset.univ.gcd fun i : ι ↦ Q_pts.gcd fun q ↦ Int.natAbs (v i - q i)) = 1 := by
  classical
  let castZ : (ι → ℤ) → (ι → ℝ) := fun q i ↦ (q i : ℝ)
  let V : Finset (ι → ℝ) := Q_pts.image castZ
  have hV_coe : (V : Set (ι → ℝ)) = castZ '' (Q_pts : Set (ι → ℤ)) := by ext x; simp [V]
  rw [← hV_coe, integrallyIndecomposable_pyramid_finset_real_iff (hQ_ne.image castZ)
    (fun _ hx ↦ let ⟨q, _, he⟩ := Finset.mem_image.mp hx; he ▸ isIntegralPoint_intCast q)
    (isIntegralPoint_intCast v)
    (fun _ hx ↦ let ⟨q, hq, he⟩ := Finset.mem_image.mp hx; he ▸ hQc q hq) hvc
    (fun _ hx ↦ let ⟨q, hq, he⟩ := Finset.mem_image.mp hx; he ▸ hV_coe ▸ hvert q hq)]
  let g : ℕ := Finset.univ.gcd fun i : ι ↦ Q_pts.gcd fun q ↦ Int.natAbs (v i - q i)
  have hg_ne0 : g ≠ 0 := by
    obtain ⟨q₀, hq₀⟩ := hQ_ne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp fun h : castZ q₀ = castZ v ↦
      hvc ((congrArg ℓ h).symm.trans (hQc q₀ hq₀))
    have hd0 : Int.natAbs (v i₀ - q₀ i₀) ≠ 0 := fun h0 ↦
      hi₀ (by simp [castZ, sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0)])
    exact fun hg0 ↦ hd0 (zero_dvd_iff.mp
      (hg0 ▸ (Finset.gcd_dvd (Finset.mem_univ i₀)).trans (Finset.gcd_dvd hq₀)))
  have hdvd_iff : ∀ d : ℕ, 1 ≤ d →
      (d ∣ g ↔ ∀ x ∈ V, IsIntegralPoint ((d : ℝ)⁻¹ • (x - castZ v))) := fun d hd1 ↦ by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.dvd_gcd_iff]; refine ⟨fun hd x hx i ↦ ?_, fun h i _ ↦ ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      obtain ⟨k, hk⟩ := Int.ofNat_dvd_left.mpr (Finset.dvd_gcd_iff.mp (hd i (by simp)) q hq)
      exact ⟨-k, by
        have hkR : (q i : ℝ) - (v i : ℝ) = (d : ℝ) * (-k : ℤ) := by
          exact_mod_cast show q i - v i = (d : ℤ) * (-k) by linarith
        change (d : ℝ)⁻¹ * ((q i : ℝ) - (v i : ℝ)) = (-k : ℤ); rw [hkR]; field_simp [hd_ne]⟩
    · rw [Finset.dvd_gcd_iff]; intro q hq
      obtain ⟨k, hk⟩ := h (castZ q) (Finset.mem_image_of_mem castZ hq) i
      have hkZ : q i - v i = (d : ℤ) * k := by
        exact_mod_cast show (q i : ℝ) - (v i : ℝ) = (d : ℝ) * (k : ℝ) by
          simpa [hd_ne, castZ] using congrArg ((d : ℝ) * ·) hk
      exact Int.ofNat_dvd_left.mp ⟨-k, by linarith⟩
  refine ⟨fun hndiv ↦ by_contra fun hg1 ↦ hndiv ⟨g, by omega, (hdvd_iff g (by omega)).mp dvd_rfl⟩,
    fun hg1 ⟨d, hd2, hdiv⟩ ↦ ?_⟩
  have hd_dvd : d ∣ g := (hdvd_iff d (by omega)).mpr hdiv
  rw [show g = 1 from hg1] at hd_dvd; have : d = 1 := Nat.dvd_one.mp hd_dvd; omega

/-- **Gao's Segment Criterion**: a line segment `conv{u, v}` joining two distinct integral points
`u ≠ v` in `ι → ℤ` (`[Fintype ι]`) is integrally indecomposable iff `gcd_i |v i - u i| = 1`. -/
theorem integrallyIndecomposable_segment_iff {ι : Type*} [Fintype ι] {u v : ι → ℤ}
    (huv : u ≠ v) :
    IntegrallyIndecomposable (convexHull ℝ {(fun i ↦ (u i : ℝ)), (fun i ↦ (v i : ℝ))}) ↔
      (Finset.univ.gcd fun i : ι ↦ Int.natAbs (v i - u i)) = 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp huv
  have hthm := integrallyIndecomposable_pyramid_iff (Finset.singleton_nonempty u) v
    (fun q hq ↦ by rw [Finset.mem_singleton] at hq; subst hq; rfl)
    (fun h ↦ hi₀ (Int.cast_injective h).symm)
    (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; simp [convexHull_singleton])
    (ℓ := LinearMap.proj i₀)
  have hset : insert (fun i ↦ (v i : ℝ)) ((fun q i ↦ (q i : ℝ)) ''
      (({u} : Finset (ι → ℤ)) : Set (ι → ℤ))) =
      {(fun i ↦ (u i : ℝ)), (fun i ↦ (v i : ℝ))} := by ext x; simp [or_comm]
  rw [hset] at hthm; simpa using hthm

end GaoPyramid

end Convex

/-! ### 3. Gao's Irreducibility Criterion for Multivariate Polynomials -/

namespace MvPolynomial

section IntegralNewtonPolytope

variable {ι R : Type*} [CommSemiring R]

/-- Equivalence between `Convex.IsIntegralPolytope` and `MvPolynomial.IsLatticePolytope`. -/
theorem isIntegralPolytope_iff_isLatticePolytope {P : Set (ι → ℝ)} :
    Convex.IsIntegralPolytope P ↔ IsLatticePolytope P := by
  classical
  constructor
  · rintro ⟨S, hS, rfl⟩; choose z hz using hS; refine ⟨S.attach.image fun x ↦ z x.1 x.2, ?_⟩
    congr 1; ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun hy ↦ ⟨z y hy, ⟨y, hy, rfl⟩, funext fun i ↦ (hz y hy i).symm⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, he⟩ ↦ he ▸ (by convert hx using 1; ext i; exact (hz x hx i).symm)⟩
  · rintro ⟨T, rfl⟩; refine ⟨T.image intCastVec, fun x hx ↦ ?_, by simp⟩
    rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩; exact Convex.isIntegralPoint_intCast z

/-- The Newton polytope `f.newtonPolytope` of any multivariate polynomial `f : MvPolynomial ι R`
is an integral polytope (`Convex.IsIntegralPolytope`). -/
theorem isIntegralPolytope_newtonPolytope (f : MvPolynomial ι R) :
    Convex.IsIntegralPolytope f.newtonPolytope :=
  isIntegralPolytope_iff_isLatticePolytope.mpr (isLatticePolytope_newtonPolytope f)

/-- If a nonzero polynomial `f : MvPolynomial ι R` has a subsingleton Newton polytope, then `f`
is a nonzero monomial `monomial u c`. -/
theorem eq_monomial_of_newtonPolytope_subsingleton {f : MvPolynomial ι R}
    (hf_sub : f.newtonPolytope.Subsingleton) (hf0 : f ≠ 0) :
    ∃ (u : ι →₀ ℕ) (c : R), c ≠ 0 ∧ f = monomial u c := by
  obtain ⟨u, hu⟩ := support_nonempty.mpr hf0
  have hsupp : f.support = {u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun v hv ↦
    exponentCast_injective (hf_sub (exponentCast_mem_newtonPolytope hv)
      (exponentCast_mem_newtonPolytope hu))⟩
  exact ⟨u, f.coeff u, mem_support_iff.mp hu,
    by conv_lhs => rw [f.as_sum, hsupp, Finset.sum_singleton]⟩

end IntegralNewtonPolytope

section IrreducibilityCriterion

private lemma X_dvd_iff_forall_coeff_eq_zero {ι R : Type*} [CommSemiring R] {i : ι}
    {f : MvPolynomial ι R} : X i ∣ f ↔ ∀ u : ι →₀ ℕ, u i = 0 → f.coeff u = 0 := by
  rw [X_dvd_iff_modMonomial_eq_zero]; refine ⟨fun h u hui ↦ ?_, fun h ↦ ?_⟩
  · have hnot : ¬ Finsupp.single i 1 ≤ u := by rw [Finsupp.single_le_iff]; omega
    simpa [coeff_modMonomial_of_not_le _ hnot] using congrArg (·.coeff u) h
  · ext u; by_cases hle : Finsupp.single i 1 ≤ u
    · simp [coeff_modMonomial_of_le _ hle]
    · rw [coeff_modMonomial_of_not_le _ hle]; rw [Finsupp.single_le_iff] at hle
      simpa using h u (by omega)

private lemma X_dvd_monomial_of_ne_zero {ι R : Type*} [CommSemiring R] {i : ι}
    {u : ι →₀ ℕ} (hi : u i ≠ 0) (c : R) : X i ∣ (monomial u c : MvPolynomial ι R) := by
  classical
  rw [X_dvd_iff_forall_coeff_eq_zero]
  intro v hvi; rw [coeff_monomial, ite_eq_right_iff]; exact fun h ↦ absurd (h ▸ hvi) hi

private lemma X_dvd_map_iff_of_injective {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (i : ι) (f : MvPolynomial ι R) :
    X i ∣ f.map φ ↔ X i ∣ f := by
  simp only [X_dvd_iff_forall_coeff_eq_zero, coeff_map]
  exact ⟨fun h u hu ↦ hφ (by simpa using h u hu), fun h u hu ↦ by simp [h u hu]⟩

private lemma irreducible_of_integrallyIndecomposable_aux {ι R : Type*} [CommRing R] [IsDomain R]
    {f : MvPolynomial ι R} (hf0 : f ≠ 0) (hf_nu : ¬ IsUnit f) (hf_var : ∀ i : ι, ¬ X i ∣ f)
    (hf_ind : Convex.IntegrallyIndecomposable f.newtonPolytope)
    (hconst : ∀ {a b : MvPolynomial ι R} {c : R}, f = a * b → a = C c → IsUnit c) :
    Irreducible f := by
  refine ⟨hf_nu, fun a b hab ↦ ?_⟩
  have hab0 : a * b ≠ 0 := hab ▸ hf0
  have hnot_both : ¬ (a.newtonPolytope.Nontrivial ∧ b.newtonPolytope.Nontrivial) :=
    fun ⟨ha_nt, hb_nt⟩ ↦ hf_ind.2 ⟨a.newtonPolytope, b.newtonPolytope,
      isIntegralPolytope_newtonPolytope a, isIntegralPolytope_newtonPolytope b,
      ha_nt, hb_nt, by rw [hab, newtonPolytope_mul]⟩
  have mono_unit : ∀ {g h : MvPolynomial ι R}, g ≠ 0 → f = g * h →
      g.newtonPolytope.Subsingleton → IsUnit g := fun {g h} hg0 hgh hg_sub ↦ by
    obtain ⟨u, c, _, rfl⟩ := eq_monomial_of_newtonPolytope_subsingleton hg_sub hg0
    have hu0 : u = 0 := by_contra fun hu_ne ↦ let ⟨i, hi⟩ := Finsupp.ne_iff.mp hu_ne
      hf_var i ((X_dvd_monomial_of_ne_zero hi c).trans ⟨h, hgh⟩)
    subst hu0; rw [monomial_zero'] at hgh ⊢; exact (hconst hgh rfl).map C
  rw [not_and_or, Set.not_nontrivial_iff, Set.not_nontrivial_iff] at hnot_both
  exact hnot_both.elim (fun h ↦ Or.inl (mono_unit (left_ne_zero_of_mul hab0) hab h))
    fun h ↦ Or.inr (mono_unit (right_ne_zero_of_mul hab0) (hab.trans (mul_comm a b)) h)

/-- **Gao's Irreducibility Criterion (Domain Base Case)**: over an integral domain `S`, a nonzero
nonunit polynomial `g : MvPolynomial ι S` not divisible by any variable `X i`, whose constant
coefficient `g.coeff 0` is a unit in `S` and whose Newton polytope is integrally indecomposable,
is irreducible in `MvPolynomial ι S`. -/
theorem irreducible_of_integrallyIndecomposable_of_isUnit_coeff {S ι : Type*}
    [CommRing S] [IsDomain S] {g : MvPolynomial ι S} (hg0 : g ≠ 0) (hg_nu : ¬ IsUnit g)
    (hg_var : ∀ i : ι, ¬ X i ∣ g) (hg_c0 : IsUnit (g.coeff 0))
    (hg_ind : Convex.IntegrallyIndecomposable g.newtonPolytope) : Irreducible g :=
  irreducible_of_integrallyIndecomposable_aux hg0 hg_nu hg_var hg_ind fun {a b c} hab haC ↦ by
    have hc_eq : g.coeff 0 = c * b.coeff 0 := by rw [hab, haC]; simp
    exact isUnit_of_dvd_unit ⟨b.coeff 0, hc_eq⟩ hg_c0

/-- **Gao's Irreducibility Criterion (Field Base Case)**: over a field `K`, any nonzero nonunit
polynomial `f : MvPolynomial ι K` not divisible by any variable `X i` with integrally
indecomposable Newton polytope is irreducible in `MvPolynomial ι K`. -/
theorem irreducible_of_integrallyIndecomposable {K : Type u} {ι : Type v} [Field K]
    {f : MvPolynomial ι K} (hf0 : f ≠ 0) (hf_nu : ¬ IsUnit f) (hf_var : ∀ i : ι, ¬ X i ∣ f)
    (hf_ind : Convex.IntegrallyIndecomposable f.newtonPolytope) : Irreducible f :=
  irreducible_of_integrallyIndecomposable_aux hf0 hf_nu hf_var hf_ind fun {a b c} hab haC ↦
    IsUnit.mk0 c fun hc0 ↦ hf0 (by rw [hab, haC, hc0, map_zero, zero_mul])

/-- **Gao's Absolute Irreducibility Criterion**: over any field `K`, a nonzero nonunit polynomial
`f : MvPolynomial ι K` not divisible by any variable `X i` whose Newton polytope
`f.newtonPolytope` is integrally indecomposable is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_of_integrallyIndecomposable {K : Type u} {ι : Type v} [Field K]
    {f : MvPolynomial ι K} (hf0 : f ≠ 0) (hf_nu : ¬ IsUnit f) (hf_var : ∀ i : ι, ¬ X i ∣ f)
    (hf_ind : Convex.IntegrallyIndecomposable f.newtonPolytope) :
    f.IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff]
  let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hφ : Function.Injective φ := φ.injective
  exact irreducible_of_integrallyIndecomposable
    (fun h0 ↦ hf0 (map_injective φ hφ (by simpa using h0)))
    (fun hu ↦ hf_nu (isUnit_of_map_unit (map φ) f hu))
    (fun i h ↦ hf_var i ((X_dvd_map_iff_of_injective hφ i f).mp h))
    (newtonPolytope_eq_of_support_eq (support_map_of_injective f hφ) ▸ hf_ind)

/-- **Gao's Irreducibility Criterion (Domain Extension Form)**: given an injective algebra map
`R →+* S` from a commutative ring `R` into an integral domain `S` and a nonzero polynomial
`f : MvPolynomial ι R` not divisible by any variable `X i` with unit constant term
`IsUnit (f.coeff 0)` and integrally indecomposable Newton polytope, if `f.map (algebraMap R S)`
is not a unit, then `f.map (algebraMap R S)` is irreducible in `MvPolynomial ι S`. -/
theorem irreducible_map_of_integrallyIndecomposable_of_isUnit_coeff
    {R : Type u} {S : Type v} {ι : Type w} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] (hinj : Function.Injective (algebraMap R S)) {f : MvPolynomial ι R}
    (hf0 : f ≠ 0) (hf_nu : ¬ IsUnit (f.map (algebraMap R S)))
    (hf_var : ∀ i : ι, ¬ X i ∣ f) (hf_c0 : IsUnit (f.coeff 0))
    (hf_ind : Convex.IntegrallyIndecomposable f.newtonPolytope) :
    Irreducible (f.map (algebraMap R S)) := by
  let φ : R →+* S := algebraMap R S
  exact irreducible_of_integrallyIndecomposable_of_isUnit_coeff
    (fun h0 ↦ hf0 (map_injective φ hinj (by simpa using h0))) hf_nu
    (fun i h ↦ hf_var i ((X_dvd_map_iff_of_injective hinj i f).mp h))
    (by rw [coeff_map]; exact hf_c0.map φ)
    (newtonPolytope_eq_of_support_eq (support_map_of_injective f hinj) ▸ hf_ind)

private lemma intCast_fin2_eq (a b : ℤ) :
    (fun i : Fin 2 ↦ (![a, b] i : ℝ)) = ![(a : ℝ), (b : ℝ)] := by
  ext i; fin_cases i <;> rfl

/-- Concrete witness of Gao's Pyramid Theorem and Irreducibility Criterion: in `ℤ[X₀, X₁]`,
the polynomial `1 + X₀^2 + X₁` has Newton polytope `conv{(0,0), (2,0), (0,1)}`, which is an
integrally indecomposable pyramid; hence `1 + X₀^2 + X₁` is irreducible over `ℤ` and
absolutely irreducible over `ℚ`. -/
theorem exists_isAbsolutelyIrreducible_pyramid_witness :
    ∃ (f : MvPolynomial (Fin 2) ℤ), Convex.IntegrallyIndecomposable f.newtonPolytope ∧
      Irreducible f ∧ (f.map (algebraMap ℤ ℚ)).IsAbsolutelyIrreducible := by
  let f : MvPolynomial (Fin 2) ℤ := 1 + X 0 ^ 2 + X 1
  let u₀ : Fin 2 →₀ ℕ := 0; let u₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let u₂ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hf_coeff (u : Fin 2 →₀ ℕ) : f.coeff u =
      (if u₀ = u then 1 else 0) + (if u₁ = u then 1 else 0) + (if u₂ = u then 1 else 0) := by
    simp [f, u₀, u₁, u₂, coeff_one, coeff_X_pow, coeff_X]
  have hu₀₁ : u₀ ≠ u₁ := fun h ↦ by simpa [u₀, u₁] using Finsupp.ext_iff.mp h 0
  have hu₀₂ : u₀ ≠ u₂ := fun h ↦ by simpa [u₀, u₂] using Finsupp.ext_iff.mp h 1
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ by simpa [u₁, u₂] using Finsupp.ext_iff.mp h 0
  have hf_supp : f.support = {u₀, u₁, u₂} := by
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton, mem_support_iff, hf_coeff]
    by_cases h0 : u₀ = u <;> by_cases h1 : u₁ = u <;> by_cases h2 : u₂ = u
    all_goals simp_all [eq_comm]
  let Q_pts : Finset (Fin 2 → ℤ) := {![0, 0], ![2, 0]}; let v : Fin 2 → ℤ := ![0, 1]
  have hf_poly : f.newtonPolytope = convexHull ℝ (insert (fun i ↦ (v i : ℝ))
      ((fun q i ↦ (q i : ℝ)) '' (Q_pts : Set (Fin 2 → ℤ)))) := by
    rw [newtonPolytope_def, exponentSupport_def, hf_supp]; congr 1; ext x
    have e0 : exponentCast u₀ = ![(0 : ℝ), 0] := by ext i; fin_cases i <;> simp [u₀]
    have e1 : exponentCast u₁ = ![(2 : ℝ), 0] := by ext i; fin_cases i <;> simp [u₁]
    have e2 : exponentCast u₂ = ![(0 : ℝ), 1] := by ext i; fin_cases i <;> simp [u₂]
    simp [Q_pts, v, intCast_fin2_eq, e0, e1, e2, or_comm, or_left_comm]
  let ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  have hQc : ∀ q ∈ Q_pts, ℓ (fun i ↦ (q i : ℝ)) = 0 := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hq <;> simp_all [Q_pts, ℓ]
  have hvert : ∀ q ∈ Q_pts, (fun i ↦ (q i : ℝ)) ∈ (convexHull ℝ
      ((fun q i ↦ (q i : ℝ)) '' (Q_pts : Set (Fin 2 → ℤ)))).extremePoints ℝ := by
    rw [show (fun q i ↦ (q i : ℝ)) '' (Q_pts : Set (Fin 2 → ℤ)) =
        {![(0 : ℝ), 0], ![(2 : ℝ), 0]} by ext x; simp [Q_pts, intCast_fin2_eq]]
    intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
    · simp only [intCast_fin2_eq, Int.cast_zero]
      exact mem_extremePoints_convexHull_of_strict_max (-LinearMap.proj (R := ℝ) 0) (by simp)
        fun x hx hne ↦ by rcases hx with rfl | rfl; exacts [absurd rfl hne, by norm_num]
    · rw [Finset.mem_singleton.mp hq]; simp only [intCast_fin2_eq, Int.cast_zero, Int.cast_ofNat]
      exact mem_extremePoints_convexHull_of_strict_max (LinearMap.proj (R := ℝ) 0) (by simp)
        fun x hx hne ↦ by rcases hx with rfl | rfl; exacts [by norm_num, absurd rfl hne]
  have hind : Convex.IntegrallyIndecomposable f.newtonPolytope := by
    rw [hf_poly, Convex.integrallyIndecomposable_pyramid_iff (Finset.insert_nonempty _ _) v
      hQc (by simp [ℓ, v]) hvert]; decide
  have hf0 : f ≠ 0 := support_nonempty.mp ⟨u₀, by rw [hf_supp]; simp⟩
  have hf_var : ∀ i : Fin 2, ¬ X i ∣ f := fun i hi ↦ by
    have h0 := (X_dvd_iff_forall_coeff_eq_zero.mp hi) (if i = 0 then u₂ else u₀)
      (by fin_cases i <;> simp [u₂, u₀])
    fin_cases i <;> simp [hf_coeff, hu₀₁.symm, hu₀₂, hu₀₂.symm, hu₁₂] at h0
  have hf_c0 : IsUnit (f.coeff 0) := by
    change IsUnit (f.coeff u₀); simp [hf_coeff, hu₀₁.symm, hu₀₂.symm]
  have hfQ_nu : ¬ IsUnit (f.map (algebraMap ℤ ℚ)) := fun hu ↦ by
    obtain ⟨_, hn⟩ := (isUnit_iff.mp hu).2 u₁ hu₀₁.symm
    simp [coeff_map, hf_coeff, hu₀₁, hu₁₂.symm] at hn
  have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  exact ⟨f, hind, irreducible_of_integrallyIndecomposable_of_isUnit_coeff hf0
      (fun hu ↦ hfQ_nu (hu.map _)) hf_var hf_c0 hind,
    isAbsolutelyIrreducible_of_integrallyIndecomposable
      (fun h0 ↦ hf0 (map_injective _ hinj (by simpa using h0))) hfQ_nu
      (fun i h ↦ hf_var i ((X_dvd_map_iff_of_injective hinj i f).mp h))
      (newtonPolytope_eq_of_support_eq (support_map_of_injective f hinj) ▸ hind)⟩

end IrreducibilityCriterion

end MvPolynomial
