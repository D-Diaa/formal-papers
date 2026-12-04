module

public import PaperLib.AlgebraicGeometry.TangentPositivity.NakaiMoishezon

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Monotone

/-!
# Kleiman's Criterion for Nef and Ample Invertible Sheaves

This module proves **Kleiman's ampleness criterion** (nef ⊗ ample is ample) and **Kleiman's
nonnegativity theorem** (top self-intersection of a nef bundle is nonnegative) on proper schemes
over an infinite field `k` carrying an auxiliary ample line bundle, using only elementary real
polynomial continuity and the Nakai–Moishezon criterion from `NakaiMoishezon`.

## Main results

- `AlgebraicGeometry.IsNef`: nefness of an invertible sheaf via nonnegativity of its 1-fold
  Snapper intersection number on every integral closed curve `closedPointClosure η`.
- `AlgebraicGeometry.snapperDiff_ample_list_nonneg`: nonnegativity of mixed intersection numbers
  of ample invertible sheaves on an integral proper `k`-scheme.
- `AlgebraicGeometry.snapperDiff_nef_ample_list_nonneg`: nonnegativity of mixed intersection
  numbers of one nef and `s` ample invertible sheaves on an `(s + 1)`-dimensional integral proper
  `k`-scheme.
- `AlgebraicGeometry.isAmple_tensor_of_isNef_of_isAmple`: **Kleiman's criterion**: if `D` is nef
  and `H` is ample on a proper `k`-scheme (`[Infinite k]`), then `D ⊗ H` is ample.
- `AlgebraicGeometry.snapperDiff_replicate_nonneg_of_isNef`: if `D` is nef on an integral proper
  `k`-scheme of dimension `r ≥ 1` carrying an ample bundle, then `0 ≤ Δ_{D^r}(𝒪_Z)`.
- `AlgebraicGeometry.isAmple_zpow_tensor_anticanonical_of_numericalAnticanonicalGeMul`: under
  `-K_X ≥ m L` with `L` ample, `L^{⊗ t} ⊗ ω_X^∨` is ample for every `t ≥ 1 - m`.
- `AlgebraicGeometry.snapperDiff_zpow_tensor_canonical_eq_zero_of_numericalAnticanonicalEqMul`:
  under `-K_X ≡ m L` with `L` ample on integral `X` of dimension `d + 1`,
  `Δ_{L^m ⊗ ω_X, L, …, L}(𝒪_X) = 0`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry

section Helpers

private lemma forall₂_replicate_kleiman {α : Type*} {R : α → α → Prop} (n : ℕ) {a b : α}
    (h : R a b) : List.Forall₂ R (List.replicate n a) (List.replicate n b) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons h ih

private lemma forall₂_refl_kleiman {α : Type*} {R : α → α → Prop} (hrefl : ∀ x, R x x)
    (l : List α) : List.Forall₂ R l l := by
  induction l with
  | nil => exact .nil
  | cons a t ih => exact .cons (hrefl a) ih

private lemma mk_pullback_zpow_kleiman {Z X : Scheme.{u}} (f : Z ⟶ X)
    (L : InvertibleSheaf X) (m : ℤ) :
    LineBundleClass.mk ((InvertibleSheaf.pullback f).obj (L.zpow m)) =
      LineBundleClass.mk (((InvertibleSheaf.pullback f).obj L).zpow m) := by
  rw [← LineBundleClass.pullback_mk, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply,
    ← LineBundleClass.pullbackHom_apply, map_zpow]

private lemma mk_pullback_tensorProduct_kleiman {Z X : Scheme.{u}} (f : Z ⟶ X)
    (L₁ L₂ : InvertibleSheaf X) :
    LineBundleClass.mk ((InvertibleSheaf.pullback f).obj (L₁.tensorProduct L₂)) =
      LineBundleClass.mk (((InvertibleSheaf.pullback f).obj L₁).tensorProduct
        ((InvertibleSheaf.pullback f).obj L₂)) := by
  rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
    LineBundleClass.pullback_mul, LineBundleClass.mk_tensorProduct,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk]

private lemma isIso_closedPointClosureι_genericPoint {X : Scheme.{u}} [IsIntegral X] :
    IsIso (closedPointClosureι (genericPoint X)) := by
  let g : closedPointClosure (genericPoint X) ⟶ X := closedPointClosureι (genericPoint X)
  have hsurj_g : Function.Surjective g.base := by
    have hrange : Set.range g.base = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← genericPoint_spec X]
      exact g.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr
          ⟨genericPoint (closedPointClosure (genericPoint X)),
            closedPointClosureι_genericPoint (genericPoint X)⟩)
    exact Set.range_eq_univ.mp hrange
  have _ : Surjective g := ⟨hsurj_g⟩
  exact isIso_of_isClosedImmersion_of_surjective g

private lemma snapperDiff_closedPointClosure_genericPoint (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
    (Ls : List (InvertibleSheaf X)) :
    snapperDiff k Ls (𝟙_ X.Modules) =
      snapperDiff k (Ls.map (InvertibleSheaf.pullback (closedPointClosureι (genericPoint X))).obj)
        (𝟙_ (closedPointClosure (genericPoint X)).Modules) := by
  let g := closedPointClosureι (genericPoint X)
  have _ : IsIso g := isIso_closedPointClosureι_genericPoint
  have _ : IsProper (closedPointClosure (genericPoint X) ↘ Spec (.of k)) := by
    change IsProper (g ≫ (X ↘ Spec (.of k)))
    infer_instance
  have _ : g.IsOver (Spec (.of k)) := ⟨rfl⟩
  let eUnit : (Scheme.Modules.pushforward g).obj
      (𝟙_ (closedPointClosure (genericPoint X)).Modules) ≅ 𝟙_ X.Modules :=
    pushforwardUnitIsoOfIsIso g
  rw [← snapperDiff_congr k Ls eUnit, snapperDiff_pushforward_isAffineHom k g]

private lemma snapperDiff_closedPointClosure_pullback (k : Type u) [Field k]
    {Z X : Scheme.{u}} [Scheme.Over Z (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    [IsProper (Z ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (ζ : Z) (Ls : List (InvertibleSheaf X)) :
    snapperDiff k (Ls.map (InvertibleSheaf.pullback (closedPointClosureι (i ζ))).obj)
        (𝟙_ (closedPointClosure (i ζ)).Modules) =
      snapperDiff k
        ((Ls.map (InvertibleSheaf.pullback i).obj).map
          (InvertibleSheaf.pullback (closedPointClosureι ζ)).obj)
        (𝟙_ (closedPointClosure ζ).Modules) := by
  obtain ⟨e, he⟩ := isIso_closedPointClosure_pullback i ζ
  have _ : IsProper (closedPointClosure ζ ↘ Spec (.of k)) := by
    change IsProper (closedPointClosureι ζ ≫ (Z ↘ Spec (.of k)))
    infer_instance
  have _ : IsProper (closedPointClosure (i ζ) ↘ Spec (.of k)) := by
    change IsProper (closedPointClosureι (i ζ) ≫ (X ↘ Spec (.of k)))
    infer_instance
  have _ : e.hom.IsOver (Spec (.of k)) := ⟨by
    change e.hom ≫ (closedPointClosureι (i ζ) ≫ (X ↘ Spec (.of k))) =
      closedPointClosureι ζ ≫ (Z ↘ Spec (.of k))
    have hi : i ≫ (X ↘ Spec (.of k)) = Z ↘ Spec (.of k) :=
      (inferInstance : i.IsOver (Spec (.of k))).1
    rw [← Category.assoc, he, Category.assoc, hi]⟩
  have _ : IsAffineHom e.hom := inferInstance
  let eUnit : (Scheme.Modules.pushforward e.hom).obj (𝟙_ (closedPointClosure ζ).Modules) ≅
      𝟙_ (closedPointClosure (i ζ)).Modules :=
    pushforwardUnitIsoOfIsIso e.hom
  rw [← snapperDiff_congr k _ eUnit, snapperDiff_pushforward_isAffineHom k e.hom,
    List.map_map, List.map_map]
  refine snapperDiff_congr_list k ?_ _
  induction Ls with
  | nil => exact .nil
  | cons L t ih =>
    refine .cons ?_ ih
    change LineBundleClass.mk
        ((InvertibleSheaf.pullback e.hom).obj
          ((InvertibleSheaf.pullback (closedPointClosureι (i ζ))).obj L)) =
      LineBundleClass.mk
        ((InvertibleSheaf.pullback (closedPointClosureι ζ)).obj
          ((InvertibleSheaf.pullback i).obj L))
    rw [← LineBundleClass.pullback_mk (f := e.hom),
      ← LineBundleClass.pullback_mk (f := closedPointClosureι (i ζ)),
      ← LineBundleClass.pullback_mk (f := closedPointClosureι ζ),
      ← LineBundleClass.pullback_mk (f := i),
      LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, he]

private noncomputable def mixedPoly (a : ℕ → ℤ) (k₁ m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.C ((m.choose j : ℝ) * (a (k₁ + j) : ℝ)) * Polynomial.X ^ j

private lemma mixedPoly_eval (a : ℕ → ℤ) (k₁ m : ℕ) (t : ℝ) :
    (mixedPoly a k₁ m).eval t =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (a (k₁ + j) : ℝ) * t ^ j := by
  rw [mixedPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp

private lemma mixedPoly_eval_zero_deg (a : ℕ → ℤ) (k₁ : ℕ) (t : ℝ) :
    (mixedPoly a k₁ 0).eval t = (a k₁ : ℝ) := by
  simp [mixedPoly_eval]

private lemma mixedPoly_eval_at_zero (a : ℕ → ℤ) (k₁ m : ℕ) :
    (mixedPoly a k₁ m).eval 0 = (a k₁ : ℝ) := by
  rw [mixedPoly_eval, Finset.sum_range_succ']
  simp

private lemma mixedPoly_pascal (a : ℕ → ℤ) (k₁ s : ℕ) (t : ℝ) :
    (mixedPoly a k₁ (s + 1)).eval t =
      (mixedPoly a k₁ s).eval t + t * (mixedPoly a (k₁ + 1) s).eval t := by
  rw [mixedPoly_eval, mixedPoly_eval, mixedPoly_eval, Finset.mul_sum]
  rw [Finset.sum_range_succ' (fun j ↦ ((s + 1).choose j : ℝ) * (a (k₁ + j) : ℝ) * t ^ j) (s + 1)]
  rw [Finset.sum_range_succ (fun j ↦ ((s + 1).choose (j + 1) : ℝ) *
    (a (k₁ + (j + 1)) : ℝ) * t ^ (j + 1)) s]
  rw [Finset.sum_range_succ' (fun j ↦ (s.choose j : ℝ) * (a (k₁ + j) : ℝ) * t ^ j) s]
  rw [Finset.sum_range_succ (fun j ↦ t * ((s.choose j : ℝ) *
    (a (k₁ + 1 + j) : ℝ) * t ^ j)) s]
  have hmid :
      ∑ j ∈ Finset.range s,
        ((s + 1).choose (j + 1) : ℝ) * (a (k₁ + (j + 1)) : ℝ) * t ^ (j + 1) =
      (∑ j ∈ Finset.range s, (s.choose (j + 1) : ℝ) * (a (k₁ + (j + 1)) : ℝ) * t ^ (j + 1)) +
      (∑ j ∈ Finset.range s, t * ((s.choose j : ℝ) * (a (k₁ + 1 + j) : ℝ) * t ^ j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hch : ((s + 1).choose (j + 1) : ℝ) = (s.choose j : ℝ) + (s.choose (j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ s j
    have hidx : k₁ + (j + 1) = k₁ + 1 + j := by omega
    rw [hch, hidx, pow_succ']
    ring
  rw [hmid]
  have htop : ((s + 1).choose (s + 1) : ℝ) = (s.choose s : ℝ) := by simp
  have hbot : ((s + 1).choose 0 : ℝ) = (s.choose 0 : ℝ) := by simp
  have hidx_top : k₁ + (s + 1) = k₁ + 1 + s := by omega
  rw [htop, hbot, hidx_top, pow_succ']
  ring

private lemma mixedPoly_eval_div (a : ℕ → ℤ) (k₁ m : ℕ) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    (p : ℝ) ^ m * (mixedPoly a k₁ m).eval ((q : ℝ) / (p : ℝ)) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (a (k₁ + j) : ℝ) * (p : ℝ) ^ (m - j) * (q : ℝ) ^ j := by
  rw [mixedPoly_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  rw [div_pow]
  have hpow : (p : ℝ) ^ m = (p : ℝ) ^ (m - j) * (p : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  rw [hpow]
  field_simp [hp0]

private lemma mixedPoly_bddAbove_nonpos (a : ℕ → ℤ) (r : ℕ) (hr : 1 ≤ r) (har : 0 < a r) :
    BddAbove { t : ℝ | 0 ≤ t ∧ (mixedPoly a 0 r).eval t ≤ 0 } := by
  let B : ℝ := ∑ j ∈ Finset.range r, (r.choose j : ℝ) * |(a j : ℝ)|
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have harR : (0 : ℝ) < (a r : ℝ) := Int.cast_pos.mpr har
  refine ⟨max 1 (B / (a r : ℝ) + 1), ?_⟩
  rintro t ⟨_, hle⟩
  by_contra hgt
  push Not at hgt
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) hgt
  have htB : B / (a r : ℝ) + 1 < t := lt_of_le_of_lt (le_max_right _ _) hgt
  have ht0 : 0 ≤ t := by linarith
  have hsum : (mixedPoly a 0 r).eval t =
      (a r : ℝ) * t ^ r + ∑ j ∈ Finset.range r, (r.choose j : ℝ) * (a j : ℝ) * t ^ j := by
    rw [mixedPoly_eval, Finset.sum_range_succ, add_comm]
    simp
  have hlow : -(B * t ^ (r - 1)) ≤
      ∑ j ∈ Finset.range r, (r.choose j : ℝ) * (a j : ℝ) * t ^ j := by
    have habs : |∑ j ∈ Finset.range r, (r.choose j : ℝ) * (a j : ℝ) * t ^ j| ≤
        B * t ^ (r - 1) := by
      calc
        |∑ j ∈ Finset.range r, (r.choose j : ℝ) * (a j : ℝ) * t ^ j|
          ≤ ∑ j ∈ Finset.range r, |(r.choose j : ℝ) * (a j : ℝ) * t ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range r, (r.choose j : ℝ) * |(a j : ℝ)| * t ^ j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (pow_nonneg ht0 j)]
        _ ≤ ∑ j ∈ Finset.range r, (r.choose j : ℝ) * |(a j : ℝ)| * t ^ (r - 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hle_exp : j ≤ r - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (le_of_lt ht1) hle_exp)
              (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
        _ = B * t ^ (r - 1) := (Finset.sum_mul _ _ _).symm
    exact neg_le_of_abs_le habs
  have hpow : t ^ r = t * t ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have hmul : B < (a r : ℝ) * t := by
    have h1 : B / (a r : ℝ) < t := by linarith
    have h2 := (div_lt_iff₀ harR).mp h1
    linarith
  have hpos_pow : 0 < t ^ (r - 1) := pow_pos (by linarith) (r - 1)
  have hpos_eval : 0 < (mixedPoly a 0 r).eval t := by
    rw [hsum, hpow]
    have : B * t ^ (r - 1) < (a r : ℝ) * t * t ^ (r - 1) := mul_lt_mul_of_pos_right hmul hpos_pow
    linarith
  linarith

end Helpers

/-! ### 1. Nef Invertible Sheaves and Mixed Positivity -/

section NefAndMixedPositivity

variable (k : Type u) [Field k]

/-- An invertible sheaf `D` on a `k`-scheme `X` is *nef* if its 1-fold Snapper intersection number
with every 1-dimensional integral closed subscheme `closedPointClosure η` is nonnegative. -/
def IsNef {X : Scheme.{u}} [X.Over (Spec (.of k))] (D : InvertibleSheaf X) : Prop :=
  ∀ η : X, topologicalKrullDim (closedPointClosure η) = (1 : WithBot ℕ∞) →
    0 ≤ snapperDiff k [(InvertibleSheaf.pullback (closedPointClosureι η)).obj D]
      (𝟙_ (closedPointClosure η).Modules)

/-- Nefness depends only on the Picard class of `D`. -/
theorem isNef_of_mk_eq {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {D₁ D₂ : InvertibleSheaf X} (hmk : LineBundleClass.mk D₁ = LineBundleClass.mk D₂)
    (hD₁ : IsNef k D₁) : IsNef k D₂ := by
  intro η hdim
  have hpull : LineBundleClass.mk ((InvertibleSheaf.pullback (closedPointClosureι η)).obj D₁) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (closedPointClosureι η)).obj D₂) := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, hmk]
  rw [← snapperDiff_congr_list k (List.Forall₂.cons hpull List.Forall₂.nil) _]
  exact hD₁ η hdim

/-- Pulling back a nef invertible sheaf along a closed immersion of proper `k`-schemes yields a
nef invertible sheaf. -/
theorem isNef_pullback_of_isClosedImmersion {Z X : Scheme.{u}}
    [Scheme.Over Z (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    [IsProper (Z ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    {D : InvertibleSheaf X} (hD : IsNef k D) :
    IsNef k ((InvertibleSheaf.pullback i).obj D) := by
  intro ζ hdimζ
  obtain ⟨e, _⟩ := isIso_closedPointClosure_pullback i ζ
  have hdim_iζ : topologicalKrullDim (closedPointClosure (i ζ)) = (1 : WithBot ℕ∞) := by
    rw [← (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph.topologicalKrullDim_eq,
      hdimζ]
  have hsnap := snapperDiff_closedPointClosure_pullback k i ζ [D]
  simp only [List.map_cons, List.map_nil] at hsnap
  rw [← hsnap]
  exact hD (i ζ) hdim_iζ

/-- Every ample invertible sheaf on a proper `k`-scheme (`[Infinite k]`) is nef. -/
theorem isNef_of_isAmple [Infinite k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] {H : InvertibleSheaf X} (hH : H.IsAmple) :
    IsNef k H := by
  intro η hdim
  have _ : IsProper (closedPointClosure η ↘ Spec (.of k)) := by
    change IsProper (closedPointClosureι η ≫ (X ↘ Spec (.of k)))
    infer_instance
  have hHη : ((InvertibleSheaf.pullback (closedPointClosureι η)).obj H).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
    exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isClosedImmersion (closedPointClosureι η)
  exact (snapperDiff_replicate_pos_of_isAmple k hdim _ hHη).le

/-- **Nonnegativity of mixed ample intersection numbers**: on an integral proper `k`-scheme
(`[Infinite k]`) of dimension `d` carrying an ample bundle `H`, every list `Ms` of `d` ample
invertible sheaves satisfies `0 ≤ Δ_{Ms}(𝒪_X)`. -/
theorem snapperDiff_ample_list_nonneg [Infinite k] :
    ∀ (d : ℕ) {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
      [IsIntegral X],
      topologicalKrullDim X = (d : WithBot ℕ∞) →
      ∀ (H : InvertibleSheaf X), H.IsAmple →
      ∀ (Ms : List (InvertibleSheaf X)), Ms.length = d →
      (∀ M ∈ Ms, M.IsAmple) →
      0 ≤ snapperDiff k Ms (𝟙_ X.Modules) := by
  intro d
  induction d with
  | zero =>
    intro X _ _ _ hdim H hH Ms hlen _
    cases Ms with
    | nil => exact (snapperDiff_replicate_pos_of_isAmple k hdim H hH).le
    | cons _ _ => simp at hlen
  | succ s ih =>
    intro X _ _ _ hdim H hH Ms hlen hMs
    cases Ms with
    | nil => simp at hlen
    | cons M Ms' =>
      have hlen' : Ms'.length = s := by simpa using hlen
      have hM : M.IsAmple := hMs M List.mem_cons_self
      have hMs' : ∀ N ∈ Ms', N.IsAmple := fun N hN ↦ hMs N (List.mem_cons_of_mem M hN)
      have _ : IsNoetherian (Spec (.of k)) := inferInstance
      have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
      have _ : IsLocallyNoetherian X := inferInstance
      obtain ⟨m₀, _, hgen⟩ :=
        (InvertibleSheaf.isAmple_iff.mp hM).exists_forall_ge_isGloballyGenerated
          (InvertibleSheaf.trivial X)
      let m : ℕ := max m₀ 1
      have hm1 : 1 ≤ m := le_max_right m₀ 1
      let N : InvertibleSheaf X := M.zpow (m : ℤ)
      have hN_gg : N.IsGloballyGenerated := by
        have hmk : LineBundleClass.mk N =
            LineBundleClass.mk M ^ m * LineBundleClass.mk (InvertibleSheaf.trivial X) := by
          simp [N, LineBundleClass.mk_trivial]
        exact (hgen m (le_max_left m₀ 1) N hmk).1
      obtain ⟨σ, hσ_gen⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hN_gg (genericPoint X)
      have hσ0 : σ ≠ 0 := by
        intro h0
        rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hσ_gen
        exact hσ_gen
      have hreg : N.IsRegularSection σ := InvertibleSheaf.isRegularSection_iff_ne_zero.mpr hσ0
      let I : X.IdealSheafData := N.zeroLocusIdealSheaf σ
      have hI : I.IsEffectiveCartier := hreg.isEffectiveCartier_zeroLocusIdealSheaf
      have hmk_D : LineBundleClass.mk hI.divisorLineBundle = LineBundleClass.mk N :=
        hreg.mk_divisorLineBundle_zeroLocusIdealSheaf
      have hsuppX : supportDim (𝟙_ X.Modules) ≤ (((Ms'.length + 1 : ℕ) : WithBot ℕ∞)) := by
        rw [hlen']
        exact ((Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le).trans hdim.le
      have hmul : snapperDiff k (hI.divisorLineBundle :: Ms') (𝟙_ X.Modules) =
          (m : ℤ) * snapperDiff k (M :: Ms') (𝟙_ X.Modules) := by
        have hlist : List.Forall₂ (fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
            (hI.divisorLineBundle :: Ms') (N :: Ms') :=
          List.Forall₂.cons hmk_D
            (forall₂_refl_kleiman (R := fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
              (fun _ ↦ rfl) Ms')
        rw [snapperDiff_congr_list k hlist (𝟙_ X.Modules)]
        exact snapperDiff_zpow_left k H hH M (m : ℤ) Ms' (𝟙_ X.Modules) hsuppX
      suffices hD_nonneg : 0 ≤ snapperDiff k (hI.divisorLineBundle :: Ms') (𝟙_ X.Modules) by
        rw [hmul] at hD_nonneg
        have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
        exact nonneg_of_mul_nonneg_right hD_nonneg hm_pos
      by_cases hItop : I = ⊤
      · have hnv : N.obj.IsNowhereVanishing σ := (N.zeroLocusIdealSheaf_eq_top_iff σ).mp hItop
        have _ : IsIso (N.obj.unitHomEquivTop.symm σ) :=
          (Scheme.Modules.isIso_unitHomEquivTop_symm_iff_isNowhereVanishing N.obj σ).mpr hnv
        have htriv : LineBundleClass.mk hI.divisorLineBundle =
            LineBundleClass.mk (InvertibleSheaf.trivial X) := by
          rw [hmk_D]
          exact LineBundleClass.mk_eq_mk_iff.mpr
            ⟨(asIso (N.obj.unitHomEquivTop.symm σ)).symm ≪≫
              (InvertibleSheaf.trivialObjIsoUnit X).symm⟩
        have hlist : List.Forall₂ (fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
            (hI.divisorLineBundle :: Ms') (InvertibleSheaf.trivial X :: Ms') :=
          List.Forall₂.cons htriv
            (forall₂_refl_kleiman (R := fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
              (fun _ ↦ rfl) Ms')
        rw [snapperDiff_congr_list k hlist (𝟙_ X.Modules), snapperDiff_trivial_left]
      · have _ : IsNoetherian I.subscheme := isNoetherian_of_finiteType I.subschemeι
        have _ : IsLocallyNoetherian I.subscheme := inferInstance
        let F : X.Modules := (Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)
        have _ : F.IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite I.subschemeι (𝟙_ I.subscheme.Modules)
        have hF_dim : supportDim F = (s : WithBot ℕ∞) :=
          supportDim_effectiveCartier_eq_pred k hdim hI hItop
        obtain ⟨T, hT_dim, hT_cov⟩ := exists_finset_topDim_supportSet F s hF_dim.le
        rw [snapperDiff_cons_eq_subscheme k H hH hI Ms',
          snapperDiff_eq_sum_stalkLength_mul k H hH Ms' hlen' T hT_dim F hF_dim.le hT_cov]
        refine Finset.sum_nonneg fun η hηT ↦ mul_nonneg (Nat.cast_nonneg _) ?_
        have _ : IsProper (closedPointClosure η ↘ Spec (.of k)) := by
          change IsProper (closedPointClosureι η ≫ (X ↘ Spec (.of k)))
          infer_instance
        have hHη : ((InvertibleSheaf.pullback (closedPointClosureι η)).obj H).IsAmple := by
          rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
          exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isClosedImmersion
            (closedPointClosureι η)
        have hZ_dim : topologicalKrullDim (closedPointClosure η) = (s : WithBot ℕ∞) :=
          (topologicalKrullDim_closedPointClosure η).trans (hT_dim η hηT)
        refine ih hZ_dim _ hHη _ (by simp [hlen']) fun A hA ↦ ?_
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
        rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
        exact (InvertibleSheaf.isAmple_iff.mp (hMs' B hB)).pullback_of_isClosedImmersion
          (closedPointClosureι η)

/-- **Nonnegativity of mixed nef–ample intersection numbers**: on an integral proper `k`-scheme
(`[Infinite k]`) of dimension `s + 1` carrying an ample bundle `H`, if `D` is nef and `Ms` is a
list of `s` ample invertible sheaves, then `0 ≤ Δ_{D, Ms}(𝒪_X)`. -/
theorem snapperDiff_nef_ample_list_nonneg [Infinite k] :
    ∀ (s : ℕ) {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
      [IsIntegral X],
      topologicalKrullDim X = ((s + 1 : ℕ) : WithBot ℕ∞) →
      ∀ (H : InvertibleSheaf X), H.IsAmple →
      ∀ (D : InvertibleSheaf X), IsNef k D →
      ∀ (Ms : List (InvertibleSheaf X)), Ms.length = s →
      (∀ M ∈ Ms, M.IsAmple) →
      0 ≤ snapperDiff k (D :: Ms) (𝟙_ X.Modules) := by
  intro s
  induction s with
  | zero =>
    intro X _ _ _ hdim _ _ D hD Ms hlen _
    cases Ms with
    | cons _ _ => simp at hlen
    | nil =>
      rw [snapperDiff_closedPointClosure_genericPoint k [D]]
      simp only [List.map_cons, List.map_nil]
      have hdim_gen : topologicalKrullDim (closedPointClosure (genericPoint X)) =
          (1 : WithBot ℕ∞) := by
        rw [topologicalKrullDim_closedPointClosure, genericPoint_spec X]
        exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq.trans hdim
      exact hD (genericPoint X) hdim_gen
  | succ s' ih =>
    intro X _ _ _ hdim H hH D hD Ms hlen hMs
    cases Ms with
    | nil => simp at hlen
    | cons M Ms' =>
      have hlen' : Ms'.length = s' := by simpa using hlen
      have hM : M.IsAmple := hMs M List.mem_cons_self
      have hMs' : ∀ N ∈ Ms', N.IsAmple := fun N hN ↦ hMs N (List.mem_cons_of_mem M hN)
      rw [snapperDiff_swap]
      have _ : IsNoetherian (Spec (.of k)) := inferInstance
      have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
      have _ : IsLocallyNoetherian X := inferInstance
      obtain ⟨m₀, _, hgen⟩ :=
        (InvertibleSheaf.isAmple_iff.mp hM).exists_forall_ge_isGloballyGenerated
          (InvertibleSheaf.trivial X)
      let m : ℕ := max m₀ 1
      have hm1 : 1 ≤ m := le_max_right m₀ 1
      let N : InvertibleSheaf X := M.zpow (m : ℤ)
      have hN_gg : N.IsGloballyGenerated := by
        have hmk : LineBundleClass.mk N =
            LineBundleClass.mk M ^ m * LineBundleClass.mk (InvertibleSheaf.trivial X) := by
          simp [N, LineBundleClass.mk_trivial]
        exact (hgen m (le_max_left m₀ 1) N hmk).1
      obtain ⟨σ, hσ_gen⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hN_gg (genericPoint X)
      have hσ0 : σ ≠ 0 := by
        intro h0
        rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hσ_gen
        exact hσ_gen
      have hreg : N.IsRegularSection σ := InvertibleSheaf.isRegularSection_iff_ne_zero.mpr hσ0
      let I : X.IdealSheafData := N.zeroLocusIdealSheaf σ
      have hI : I.IsEffectiveCartier := hreg.isEffectiveCartier_zeroLocusIdealSheaf
      have hmk_D : LineBundleClass.mk hI.divisorLineBundle = LineBundleClass.mk N :=
        hreg.mk_divisorLineBundle_zeroLocusIdealSheaf
      have hsuppX : supportDim (𝟙_ X.Modules) ≤ ((((D :: Ms').length + 1 : ℕ) : WithBot ℕ∞)) := by
        simp only [List.length_cons, hlen']
        exact ((Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le).trans hdim.le
      have hmul : snapperDiff k (hI.divisorLineBundle :: D :: Ms') (𝟙_ X.Modules) =
          (m : ℤ) * snapperDiff k (M :: D :: Ms') (𝟙_ X.Modules) := by
        have hlist : List.Forall₂ (fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
            (hI.divisorLineBundle :: D :: Ms') (N :: D :: Ms') :=
          List.Forall₂.cons hmk_D
            (forall₂_refl_kleiman (R := fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
              (fun _ ↦ rfl) (D :: Ms'))
        rw [snapperDiff_congr_list k hlist (𝟙_ X.Modules)]
        exact snapperDiff_zpow_left k H hH M (m : ℤ) (D :: Ms') (𝟙_ X.Modules) hsuppX
      suffices hD_nonneg : 0 ≤ snapperDiff k (hI.divisorLineBundle :: D :: Ms') (𝟙_ X.Modules) by
        rw [hmul] at hD_nonneg
        have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
        exact nonneg_of_mul_nonneg_right hD_nonneg hm_pos
      by_cases hItop : I = ⊤
      · have hnv : N.obj.IsNowhereVanishing σ := (N.zeroLocusIdealSheaf_eq_top_iff σ).mp hItop
        have _ : IsIso (N.obj.unitHomEquivTop.symm σ) :=
          (Scheme.Modules.isIso_unitHomEquivTop_symm_iff_isNowhereVanishing N.obj σ).mpr hnv
        have htriv : LineBundleClass.mk hI.divisorLineBundle =
            LineBundleClass.mk (InvertibleSheaf.trivial X) := by
          rw [hmk_D]
          exact LineBundleClass.mk_eq_mk_iff.mpr
            ⟨(asIso (N.obj.unitHomEquivTop.symm σ)).symm ≪≫
              (InvertibleSheaf.trivialObjIsoUnit X).symm⟩
        have hlist : List.Forall₂ (fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
            (hI.divisorLineBundle :: D :: Ms') (InvertibleSheaf.trivial X :: D :: Ms') :=
          List.Forall₂.cons htriv
            (forall₂_refl_kleiman (R := fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
              (fun _ ↦ rfl) (D :: Ms'))
        rw [snapperDiff_congr_list k hlist (𝟙_ X.Modules), snapperDiff_trivial_left]
      · have _ : IsNoetherian I.subscheme := isNoetherian_of_finiteType I.subschemeι
        have _ : IsLocallyNoetherian I.subscheme := inferInstance
        let F : X.Modules := (Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)
        have _ : F.IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite I.subschemeι (𝟙_ I.subscheme.Modules)
        have hF_dim : supportDim F = ((s' + 1 : ℕ) : WithBot ℕ∞) :=
          supportDim_effectiveCartier_eq_pred k hdim hI hItop
        obtain ⟨T, hT_dim, hT_cov⟩ := exists_finset_topDim_supportSet F (s' + 1) hF_dim.le
        have hlenD : (D :: Ms').length = s' + 1 := by simp [hlen']
        rw [snapperDiff_cons_eq_subscheme k H hH hI (D :: Ms'),
          snapperDiff_eq_sum_stalkLength_mul k H hH (D :: Ms') hlenD T hT_dim F hF_dim.le hT_cov]
        refine Finset.sum_nonneg fun η hηT ↦ mul_nonneg (Nat.cast_nonneg _) ?_
        have _ : IsProper (closedPointClosure η ↘ Spec (.of k)) := by
          change IsProper (closedPointClosureι η ≫ (X ↘ Spec (.of k)))
          infer_instance
        have _ : (closedPointClosureι η).IsOver (Spec (.of k)) := ⟨rfl⟩
        have hHη : ((InvertibleSheaf.pullback (closedPointClosureι η)).obj H).IsAmple := by
          rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
          exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isClosedImmersion
            (closedPointClosureι η)
        have hDη : IsNef k ((InvertibleSheaf.pullback (closedPointClosureι η)).obj D) :=
          isNef_pullback_of_isClosedImmersion k (closedPointClosureι η) hD
        have hZ_dim : topologicalKrullDim (closedPointClosure η) = ((s' + 1 : ℕ) : WithBot ℕ∞) :=
          (topologicalKrullDim_closedPointClosure η).trans (hT_dim η hηT)
        simp only [List.map_cons]
        refine ih hZ_dim _ hHη _ hDη _ (by simp [hlen']) fun A hA ↦ ?_
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
        rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
        exact (InvertibleSheaf.isAmple_iff.mp (hMs' B hB)).pullback_of_isClosedImmersion
          (closedPointClosureι η)

end NefAndMixedPositivity

/-! ### 2. Multinomial Expansion of Snapper Intersection Numbers -/

section MultinomialExpansion

variable (k : Type u) [Field k]

/-- **Binomial expansion of mixed Snapper intersection numbers**: for `A = D^{⊗ p} ⊗ H^{⊗ q}` and
`k₁ + ℓ + m = r` with `supportDim M ≤ r`,
`Δ_{H^{k₁}, D^ℓ, A^m}(M) = ∑_{j=0}^m C(m, j) · Δ_{H^{k₁+j}, D^{ℓ+m-j}}(M) · p^{m-j} · q^j`. -/
theorem snapperDiff_replicate_H_D_A [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple) (D : InvertibleSheaf X)
    (M : X.Modules) [M.IsCoherent] {r : ℕ} (hdim : supportDim M ≤ (r : WithBot ℕ∞))
    (p q : ℤ) :
    ∀ (m k₁ ℓ : ℕ), k₁ + ℓ + m = r →
      snapperDiff k
          (List.replicate k₁ H ++ List.replicate ℓ D ++
            List.replicate m ((D.zpow p).tensorProduct (H.zpow q))) M =
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℤ) *
            snapperDiff k (List.replicate (k₁ + j) H ++ List.replicate (ℓ + (m - j)) D) M *
            p ^ (m - j) * q ^ j := by
  let A : InvertibleSheaf X := (D.zpow p).tensorProduct (H.zpow q)
  intro m
  induction m with
  | zero =>
    intro k₁ ℓ _
    simp
  | succ m ih =>
    intro k₁ ℓ hsum
    let tail : List (InvertibleSheaf X) :=
      List.replicate k₁ H ++ List.replicate ℓ D ++ List.replicate m A
    have hperm_head :
        (List.replicate k₁ H ++ List.replicate ℓ D ++ List.replicate (m + 1) A).Perm
          (A :: tail) := by
      have h1 : List.replicate (m + 1) A = A :: List.replicate m A := List.replicate_succ
      rw [h1]
      exact List.perm_middle
    have htail_dim : supportDim M ≤ ((tail.length + 1 : ℕ) : WithBot ℕ∞) := by
      have hlen : tail.length + 1 = r := by
        simp [tail]
        omega
      rwa [hlen]
    rw [snapperDiff_perm k hperm_head,
      snapperDiff_tensor_left k H hH (D.zpow p) (H.zpow q) tail M htail_dim,
      snapperDiff_zpow_left k H hH D p tail M htail_dim,
      snapperDiff_zpow_left k H hH H q tail M htail_dim]
    have hpermD : (D :: tail).Perm
        (List.replicate k₁ H ++ List.replicate (ℓ + 1) D ++ List.replicate m A) := by
      dsimp only [tail]
      rw [List.replicate_succ (n := ℓ), List.append_assoc, List.append_assoc]
      exact List.perm_middle.symm
    have hpermH : (H :: tail).Perm
        (List.replicate (k₁ + 1) H ++ List.replicate ℓ D ++ List.replicate m A) := by
      dsimp only [tail]
      rw [List.replicate_succ (n := k₁), List.cons_append, List.cons_append]
    rw [snapperDiff_perm k hpermD, snapperDiff_perm k hpermH,
      ih k₁ (ℓ + 1) (by omega), ih (k₁ + 1) ℓ (by omega),
      Finset.mul_sum, Finset.mul_sum]
    -- Reassemble using Pascal's identity.
    let f : ℕ → ℤ := fun j ↦
      snapperDiff k (List.replicate (k₁ + j) H ++ List.replicate (ℓ + (m + 1 - j)) D) M *
        p ^ (m + 1 - j) * q ^ j
    have hL1 :
        ∑ j ∈ Finset.range (m + 1),
          p * ((m.choose j : ℤ) *
            snapperDiff k (List.replicate (k₁ + j) H ++ List.replicate (ℓ + 1 + (m - j)) D) M *
            p ^ (m - j) * q ^ j) =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) * f j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : ℓ + 1 + (m - j) = ℓ + (m + 1 - j) := by omega
      have hexp : m + 1 - j = (m - j) + 1 := by omega
      dsimp only [f]
      rw [hsub, hexp, pow_succ']
      ring
    have hL2 :
        ∑ j ∈ Finset.range (m + 1),
          q * ((m.choose j : ℤ) *
            snapperDiff k (List.replicate (k₁ + 1 + j) H ++ List.replicate (ℓ + (m - j)) D) M *
            p ^ (m - j) * q ^ j) =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) * f (j + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hidx : k₁ + 1 + j = k₁ + (j + 1) := by omega
      have hsub : m + 1 - (j + 1) = m - j := by omega
      dsimp only [f]
      rw [hidx, hsub, pow_succ']
      ring
    have hR :
        ∑ j ∈ Finset.range (m + 1 + 1),
          ((m + 1).choose j : ℤ) *
            snapperDiff k (List.replicate (k₁ + j) H ++ List.replicate (ℓ + (m + 1 - j)) D) M *
            p ^ (m + 1 - j) * q ^ j =
        ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℤ) * f j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f]
      ring
    rw [hL1, hL2, hR]
    rw [Finset.sum_range_succ' (fun j ↦ ((m + 1).choose j : ℤ) * f j) (m + 1),
      Finset.sum_range_succ (fun j ↦ ((m + 1).choose (j + 1) : ℤ) * f (j + 1)) m,
      Finset.sum_range_succ' (fun j ↦ (m.choose j : ℤ) * f j) m,
      Finset.sum_range_succ (fun j ↦ (m.choose j : ℤ) * f (j + 1)) m]
    have hmid :
        ∑ j ∈ Finset.range m, ((m + 1).choose (j + 1) : ℤ) * f (j + 1) =
          (∑ j ∈ Finset.range m, (m.choose (j + 1) : ℤ) * f (j + 1)) +
          (∑ j ∈ Finset.range m, (m.choose j : ℤ) * f (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hch : ((m + 1).choose (j + 1) : ℤ) = (m.choose j : ℤ) + (m.choose (j + 1) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ m j
      rw [hch]
      ring
    rw [hmid]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    ring

end MultinomialExpansion

/-! ### 3. Kleiman's Ampleness Criterion and Nonnegativity Theorem -/

section KleimanCriterion

variable (k : Type u) [Field k]

/-- **Core positivity of `D^{⊗ p} ⊗ H^{⊗ q}` on integral subschemes**: on an integral proper
`k`-scheme `Z` (`[Infinite k]`) of positive dimension `r ≥ 1`, if `D` is nef and `H` is ample,
then `0 < Δ_{(D^p ⊗ H^q)^r}(𝒪_Z)` for all positive integers `p, q ≥ 1`. -/
theorem snapperDiff_replicate_pos_of_isNef_tensor_isAmple [Infinite k] :
    ∀ (d : ℕ) {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [IsProper (Z ↘ Spec (.of k))]
      [IsIntegral Z],
      ∀ {r : ℕ}, 1 ≤ r → r ≤ d → topologicalKrullDim Z = (r : WithBot ℕ∞) →
      ∀ (D H : InvertibleSheaf Z), IsNef k D → H.IsAmple →
      ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
      0 < snapperDiff k
        (List.replicate r ((D.zpow (p : ℤ)).tensorProduct (H.zpow (q : ℤ))))
        (𝟙_ Z.Modules) := by
  intro d
  induction d with
  | zero =>
    intro Z _ _ _ r hr0 hrle
    omega
  | succ d ih =>
    intro Z _ _ _ r hr1 hrle hdimZ D H hD hH p₀ q₀ hp₀ hq₀
    have _ : IsNoetherian (Spec (.of k)) := inferInstance
    have _ : IsNoetherian Z := isNoetherian_of_finiteType (Z ↘ Spec (.of k))
    have _ : IsLocallyNoetherian Z := inferInstance
    have hsuppZ : supportDim (𝟙_ Z.Modules) ≤ (r : WithBot ℕ∞) :=
      ((Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le).trans hdimZ.le
    -- Define the mixed intersection coefficients `a j = Δ_{H^j, D^{r - j}}(𝒪_Z)`.
    let a : ℕ → ℤ := fun j ↦
      snapperDiff k (List.replicate j H ++ List.replicate (r - j) D) (𝟙_ Z.Modules)
    have har_pos : 0 < a r := by
      dsimp only [a]
      simpa using snapperDiff_replicate_pos_of_isAmple k hdimZ H hH
    -- Helper: relate `mixedPoly a k₁ (r - k₁)` at `q / p` to `snapperDiff` with `A = D^p ⊗ H^q`.
    have heval_P (k₁ : ℕ) (hk₁ : k₁ ≤ r) (p q : ℕ) (hp : 1 ≤ p) :
        (p : ℝ) ^ (r - k₁) * (mixedPoly a k₁ (r - k₁)).eval ((q : ℝ) / (p : ℝ)) =
          (snapperDiff k
            (List.replicate k₁ H ++
              List.replicate (r - k₁) ((D.zpow (p : ℤ)).tensorProduct (H.zpow (q : ℤ))))
            (𝟙_ Z.Modules) : ℝ) := by
      have hexp := snapperDiff_replicate_H_D_A k H hH D (𝟙_ Z.Modules) hsuppZ (p : ℤ) (q : ℤ)
        (r - k₁) k₁ 0 (by omega)
      simp only [List.replicate_zero, List.append_nil, zero_add] at hexp
      rw [mixedPoly_eval_div a k₁ (r - k₁) hp q, hexp]
      push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ r - k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : r - k₁ - j = r - (k₁ + j) := by omega
      dsimp only [a]
      rw [hsub]
    -- Helper: relate `mixedPoly a k₁ (r - k₁ - 1)` at `q / p` to `snapperDiff` with `D` included.
    have heval_Q (k₁ : ℕ) (hk₁ : k₁ < r) (p q : ℕ) (hp : 1 ≤ p) :
        (p : ℝ) ^ (r - k₁ - 1) * (mixedPoly a k₁ (r - k₁ - 1)).eval ((q : ℝ) / (p : ℝ)) =
          (snapperDiff k
            (D :: (List.replicate k₁ H ++
              List.replicate (r - k₁ - 1) ((D.zpow (p : ℤ)).tensorProduct (H.zpow (q : ℤ)))))
            (𝟙_ Z.Modules) : ℝ) := by
      have hexp := snapperDiff_replicate_H_D_A k H hH D (𝟙_ Z.Modules) hsuppZ (p : ℤ) (q : ℤ)
        (r - k₁ - 1) k₁ 1 (by omega)
      have hperm :
          (List.replicate k₁ H ++ List.replicate 1 D ++
            List.replicate (r - k₁ - 1) ((D.zpow (p : ℤ)).tensorProduct (H.zpow (q : ℤ)))).Perm
          (D :: (List.replicate k₁ H ++
            List.replicate (r - k₁ - 1) ((D.zpow (p : ℤ)).tensorProduct (H.zpow (q : ℤ))))) := by
        rw [List.replicate_one, List.append_assoc]
        exact List.perm_middle
      rw [← snapperDiff_perm k hperm, mixedPoly_eval_div a k₁ (r - k₁ - 1) hp q, hexp]
      push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ r - k₁ - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : 1 + (r - k₁ - 1 - j) = r - (k₁ + j) := by omega
      dsimp only [a]
      rw [hsub]
    -- By contradiction, suppose `P₀(q₀ / p₀) ≤ 0`.
    by_contra hnotpos
    push Not at hnotpos
    let S : Set ℝ := { t : ℝ | 0 ≤ t ∧ (mixedPoly a 0 r).eval t ≤ 0 }
    let t₀ : ℝ := (q₀ : ℝ) / (p₀ : ℝ)
    have ht₀_pos : 0 < t₀ := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have ht₀_mem : t₀ ∈ S := by
      refine ⟨ht₀_pos.le, ?_⟩
      have hP0 := heval_P 0 (Nat.zero_le r) p₀ q₀ hp₀
      simp only [Nat.sub_zero, List.replicate_zero, List.nil_append] at hP0
      have hp_pos : (0 : ℝ) < (p₀ : ℝ) ^ r := by positivity
      have hleR : (p₀ : ℝ) ^ r * (mixedPoly a 0 r).eval t₀ ≤ 0 := by
        rw [hP0]
        exact_mod_cast hnotpos
      exact nonpos_of_mul_nonpos_right hleR hp_pos
    have hS_ne : S.Nonempty := ⟨t₀, ht₀_mem⟩
    have hS_bdd : BddAbove S := mixedPoly_bddAbove_nonpos a r hr1 har_pos
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter (isClosed_Iic.preimage (mixedPoly a 0 r).continuous)
    let c : ℝ := sSup S
    have hc_mem : c ∈ S := hS_closed.closure_eq ▸ csSup_mem_closure hS_ne hS_bdd
    have hc_pos : 0 < c := lt_of_lt_of_le ht₀_pos (le_csSup hS_bdd ht₀_mem)
    -- Every `t > c` satisfies `0 < (mixedPoly a 0 r).eval t`.
    have hgt_pos (t : ℝ) (ht : c < t) : 0 < (mixedPoly a 0 r).eval t := by
      by_contra hle
      push Not at hle
      have htS : t ∈ S := ⟨le_of_lt (lt_trans hc_pos ht), hle⟩
      exact not_lt_of_ge (le_csSup hS_bdd htS) ht
    -- Therefore `(mixedPoly a 0 r).eval c = 0`.
    have hP0_c : (mixedPoly a 0 r).eval c = 0 := by
      refine le_antisymm hc_mem.2 ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuous_iff.mp (mixedPoly a 0 r).continuous c (-(mixedPoly a 0 r).eval c)
          (by linarith)
      have hdist : dist (c + δ / 2) c < δ := by
        rw [Real.dist_eq]
        have : c + δ / 2 - c = δ / 2 := by ring
        rw [this, abs_of_pos (by linarith)]
        linarith
      have hclose := hδ (c + δ / 2) hdist
      rw [Real.dist_eq] at hclose
      have hneg : (mixedPoly a 0 r).eval (c + δ / 2) < 0 := by
        have := (abs_lt.mp hclose).2
        linarith
      have hpos := hgt_pos (c + δ / 2) (by linarith)
      linarith
    -- For every rational `q / p > c`, the bundle `A = D^p ⊗ H^q` is ample on `Z`!
    have hample_of_gt (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hgt : c < (q : ℝ) / (p : ℝ)) :
        ((D.zpow (p : ℤ)).tensorProduct (H.zpow (q : ℤ))).IsAmple := by
      let A : InvertibleSheaf Z := (D.zpow (p : ℤ)).tensorProduct (H.zpow (q : ℤ))
      refine isAmple_of_nakaiMoishezon k H hH A fun ζ s hs1 hdimζ ↦ ?_
      let W := closedPointClosure ζ
      let ι := closedPointClosureι ζ
      have _ : IsProper (W ↘ Spec (.of k)) := by
        change IsProper (ι ≫ (Z ↘ Spec (.of k)))
        infer_instance
      have _ : ι.IsOver (Spec (.of k)) := ⟨rfl⟩
      have hdimζ_le : (s : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) := by
        rw [← hdimζ, topologicalKrullDim_closedPointClosure ζ, ← hdimZ]
        exact (Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le
      have hsr : s ≤ r := by exact_mod_cast hdimζ_le
      by_cases hlt : s < r
      · -- Proper subscheme of dimension `s ≤ d`: apply strong induction hypothesis `ih`!
        have hDW : IsNef k ((InvertibleSheaf.pullback ι).obj D) :=
          isNef_pullback_of_isClosedImmersion k ι hD
        have hHW : ((InvertibleSheaf.pullback ι).obj H).IsAmple := by
          rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
          exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isClosedImmersion ι
        have hmkA : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj A) =
            LineBundleClass.mk
              ((((InvertibleSheaf.pullback ι).obj D).zpow (p : ℤ)).tensorProduct
                (((InvertibleSheaf.pullback ι).obj H).zpow (q : ℤ))) := by
          dsimp only [A]
          rw [mk_pullback_tensorProduct_kleiman, LineBundleClass.mk_tensorProduct,
            LineBundleClass.mk_tensorProduct, mk_pullback_zpow_kleiman, mk_pullback_zpow_kleiman]
        rw [snapperDiff_congr_list k (forall₂_replicate_kleiman s hmkA) _]
        exact ih hs1 (by omega) hdimζ _ _ hDW hHW p q hp hq
      · -- Top dimension `s = r`: necessarily `ζ = genericPoint Z`, so `W ≅ Z`!
        have hs_eq : s = r := by omega
        subst hs_eq
        have hζ_gen : ζ = genericPoint Z := by
          by_contra hne
          have hgen_not : genericPoint Z ∉ closure ({ζ} : Set Z) := by
            intro hmem
            have hsp : ζ ⤳ genericPoint Z := specializes_iff_mem_closure.mpr hmem
            exact hne (hsp.antisymm (genericPoint_specializes ζ)).eq
          have hstrict := topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral (k := k)
            isClosed_closure hgen_not
          rw [← topologicalKrullDim_closedPointClosure ζ, hdimζ, hdimZ] at hstrict
          exact lt_irrefl _ hstrict
        subst hζ_gen
        have hsnap_eq := snapperDiff_closedPointClosure_genericPoint k (List.replicate s A)
        rw [List.map_replicate] at hsnap_eq
        rw [← hsnap_eq]
        have hP0_pos : 0 < (mixedPoly a 0 s).eval ((q : ℝ) / (p : ℝ)) := hgt_pos _ hgt
        have hP0_eq := heval_P 0 (Nat.zero_le s) p q hp
        simp only [Nat.sub_zero, List.replicate_zero, List.nil_append] at hP0_eq
        have hR_pos : (0 : ℝ) < (snapperDiff k (List.replicate s A) (𝟙_ Z.Modules) : ℝ) := by
          rw [← hP0_eq]
          exact mul_pos (by positivity) hP0_pos
        exact_mod_cast hR_pos
    -- By continuity and rational density above `c`, `P_{k₁}(c) ≥ 0` and `Q_{k₁}(c) ≥ 0`.
    have hP_nonneg (k₁ : ℕ) (hk₁ : k₁ ≤ r) : 0 ≤ (mixedPoly a k₁ (r - k₁)).eval c := by
      by_contra hlt
      push Not at hlt
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuous_iff.mp (mixedPoly a k₁ (r - k₁)).continuous c
          (-(mixedPoly a k₁ (r - k₁)).eval c) (by linarith)
      obtain ⟨q_rat, hcq, hqδ⟩ := exists_rat_btwn (lt_add_of_pos_right c hδ_pos)
      have hq_pos : (0 : ℚ) < q_rat := by exact_mod_cast lt_trans hc_pos hcq
      let p : ℕ := q_rat.den
      let q : ℕ := q_rat.num.toNat
      have hp1 : 1 ≤ p := q_rat.pos
      have hnum_pos : 0 < q_rat.num := Rat.num_pos.mpr hq_pos
      have hq1 : 1 ≤ q := by omega
      have hrat_eq : (q_rat : ℝ) = (q : ℝ) / (p : ℝ) := by
        have hnum_eq : (q : ℤ) = q_rat.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
        rw [Rat.cast_def]
        congr 1
        exact_mod_cast hnum_eq.symm
      have hA_amp := hample_of_gt p q hp1 hq1 (hrat_eq ▸ hcq)
      have hdiff_nonneg :
          0 ≤ snapperDiff k
            (List.replicate k₁ H ++
              List.replicate (r - k₁) ((D.zpow (p : ℤ)).tensorProduct (H.zpow (q : ℤ))))
            (𝟙_ Z.Modules) := by
        refine snapperDiff_ample_list_nonneg k r hdimZ H hH _ (by simp; omega) fun B hB ↦ ?_
        rcases List.mem_append.mp hB with hB1 | hB2
        · rwa [List.eq_of_mem_replicate hB1]
        · rwa [List.eq_of_mem_replicate hB2]
      have hval_nonneg : 0 ≤ (mixedPoly a k₁ (r - k₁)).eval (q_rat : ℝ) := by
        rw [hrat_eq]
        have hmul_nonneg :
            0 ≤ (p : ℝ) ^ (r - k₁) * (mixedPoly a k₁ (r - k₁)).eval ((q : ℝ) / (p : ℝ)) := by
          rw [heval_P k₁ hk₁ p q hp1]
          exact_mod_cast hdiff_nonneg
        exact nonneg_of_mul_nonneg_right hmul_nonneg (by positivity)
      have hdist : dist (q_rat : ℝ) c < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcq)]
        linarith
      have hclose := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ (q_rat : ℝ) hdist)).2
      linarith
    have hQ_nonneg (k₁ : ℕ) (hk₁ : k₁ < r) : 0 ≤ (mixedPoly a k₁ (r - k₁ - 1)).eval c := by
      by_contra hlt
      push Not at hlt
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuous_iff.mp (mixedPoly a k₁ (r - k₁ - 1)).continuous c
          (-(mixedPoly a k₁ (r - k₁ - 1)).eval c) (by linarith)
      obtain ⟨q_rat, hcq, hqδ⟩ := exists_rat_btwn (lt_add_of_pos_right c hδ_pos)
      have hq_pos : (0 : ℚ) < q_rat := by exact_mod_cast lt_trans hc_pos hcq
      let p : ℕ := q_rat.den
      let q : ℕ := q_rat.num.toNat
      have hp1 : 1 ≤ p := q_rat.pos
      have hnum_pos : 0 < q_rat.num := Rat.num_pos.mpr hq_pos
      have hq1 : 1 ≤ q := by omega
      have hrat_eq : (q_rat : ℝ) = (q : ℝ) / (p : ℝ) := by
        have hnum_eq : (q : ℤ) = q_rat.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
        rw [Rat.cast_def]
        congr 1
        exact_mod_cast hnum_eq.symm
      have hA_amp := hample_of_gt p q hp1 hq1 (hrat_eq ▸ hcq)
      have hdim_succ : topologicalKrullDim Z = (((r - 1) + 1 : ℕ) : WithBot ℕ∞) := by
        have : r - 1 + 1 = r := by omega
        rwa [this]
      have hdiff_nonneg :
          0 ≤ snapperDiff k
            (D :: (List.replicate k₁ H ++
              List.replicate (r - k₁ - 1) ((D.zpow (p : ℤ)).tensorProduct (H.zpow (q : ℤ)))))
            (𝟙_ Z.Modules) := by
        refine snapperDiff_nef_ample_list_nonneg k (r - 1) hdim_succ H hH D hD _
          (by simp; omega) fun B hB ↦ ?_
        rcases List.mem_append.mp hB with hB1 | hB2
        · rwa [List.eq_of_mem_replicate hB1]
        · rwa [List.eq_of_mem_replicate hB2]
      have hval_nonneg : 0 ≤ (mixedPoly a k₁ (r - k₁ - 1)).eval (q_rat : ℝ) := by
        rw [hrat_eq]
        have hmul_nonneg :
            0 ≤ (p : ℝ) ^ (r - k₁ - 1) *
              (mixedPoly a k₁ (r - k₁ - 1)).eval ((q : ℝ) / (p : ℝ)) := by
          rw [heval_Q k₁ hk₁ p q hp1]
          exact_mod_cast hdiff_nonneg
        exact nonneg_of_mul_nonneg_right hmul_nonneg (by positivity)
      have hdist : dist (q_rat : ℝ) c < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcq)]
        linarith
      have hclose := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ (q_rat : ℝ) hdist)).2
      linarith
    -- Pascal induction from `k₁ = 0` (`P₀(c) = 0`) forces `P_{k₁}(c) = 0` for all `k₁ ≤ r`!
    have hP_zero : ∀ k₁ : ℕ, k₁ ≤ r → (mixedPoly a k₁ (r - k₁)).eval c = 0 := by
      intro k₁
      induction k₁ with
      | zero =>
        intro _
        simpa using hP0_c
      | succ k₁ ihk =>
        intro hk₁
        have hk₁_lt : k₁ < r := by omega
        have hprev := ihk (by omega)
        have hsub : r - k₁ = (r - k₁ - 1) + 1 := by omega
        have hsub' : r - (k₁ + 1) = r - k₁ - 1 := by omega
        rw [hsub, mixedPoly_pascal] at hprev
        have hQ0 := hQ_nonneg k₁ hk₁_lt
        have hP1 := hP_nonneg (k₁ + 1) hk₁
        rw [hsub'] at hP1
        have hnext : (mixedPoly a (k₁ + 1) (r - k₁ - 1)).eval c = 0 := by nlinarith
        rwa [hsub']
    have hPr := hP_zero r le_rfl
    rw [Nat.sub_self, mixedPoly_eval_zero_deg] at hPr
    have harR : (0 : ℝ) < (a r : ℝ) := Int.cast_pos.mpr har_pos
    linarith

/-- **Kleiman's ampleness criterion (general powers)**: on a proper `k`-scheme `X` (`[Infinite k]`),
if `D` is nef and `H` is ample, then `D^{⊗ p} ⊗ H^{⊗ q}` is ample for all `p, q ≥ 1`. -/
theorem isAmple_zpow_tensor_zpow_of_isNef_of_isAmple [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {D H : InvertibleSheaf X} (hD : IsNef k D) (hH : H.IsAmple)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((D.zpow (p : ℤ)).tensorProduct (H.zpow (q : ℤ))).IsAmple := by
  refine isAmple_of_nakaiMoishezon k H hH _ fun η r hr1 hdimη ↦ ?_
  let Z := closedPointClosure η
  let ι := closedPointClosureι η
  have _ : IsProper (Z ↘ Spec (.of k)) := by
    change IsProper (ι ≫ (X ↘ Spec (.of k)))
    infer_instance
  have _ : ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hDZ : IsNef k ((InvertibleSheaf.pullback ι).obj D) :=
    isNef_pullback_of_isClosedImmersion k ι hD
  have hHZ : ((InvertibleSheaf.pullback ι).obj H).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
    exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isClosedImmersion ι
  have hmk : LineBundleClass.mk
      ((InvertibleSheaf.pullback ι).obj ((D.zpow (p : ℤ)).tensorProduct (H.zpow (q : ℤ)))) =
      LineBundleClass.mk
        ((((InvertibleSheaf.pullback ι).obj D).zpow (p : ℤ)).tensorProduct
          (((InvertibleSheaf.pullback ι).obj H).zpow (q : ℤ))) := by
    rw [mk_pullback_tensorProduct_kleiman, LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_tensorProduct, mk_pullback_zpow_kleiman, mk_pullback_zpow_kleiman]
  rw [snapperDiff_congr_list k (forall₂_replicate_kleiman r hmk) _]
  exact snapperDiff_replicate_pos_of_isNef_tensor_isAmple k r hr1 le_rfl hdimη _ _ hDZ hHZ p q hp hq

/-- **Kleiman's ampleness criterion**: on a proper `k`-scheme `X` (`[Infinite k]`), the tensor
product of a nef invertible sheaf `D` and an ample invertible sheaf `H` is ample. -/
theorem isAmple_tensor_of_isNef_of_isAmple [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {D H : InvertibleSheaf X} (hD : IsNef k D) (hH : H.IsAmple) :
    (D.tensorProduct H).IsAmple := by
  have h1 := isAmple_zpow_tensor_zpow_of_isNef_of_isAmple k hD hH (p := 1) (q := 1) le_rfl le_rfl
  rw [InvertibleSheaf.isAmple_iff] at h1 ⊢
  have hmk : LineBundleClass.mk ((D.zpow ((1 : ℕ) : ℤ)).tensorProduct (H.zpow ((1 : ℕ) : ℤ))) =
      LineBundleClass.mk (D.tensorProduct H) := by
    simp [LineBundleClass.mk_tensorProduct]
  rwa [hmk] at h1

/-- **Kleiman's numerical nonnegativity theorem**: on an integral proper `k`-scheme `Z`
(`[Infinite k]`) of positive dimension `r ≥ 1` carrying an ample bundle `H`, every nef invertible
sheaf `D` satisfies `0 ≤ Δ_{D^r}(𝒪_Z)`. -/
theorem snapperDiff_replicate_nonneg_of_isNef [Infinite k]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [IsProper (Z ↘ Spec (.of k))] [IsIntegral Z]
    {r : ℕ} (hr : 1 ≤ r) (hdimZ : topologicalKrullDim Z = (r : WithBot ℕ∞))
    (H : InvertibleSheaf Z) (hH : H.IsAmple) (D : InvertibleSheaf Z) (hD : IsNef k D) :
    0 ≤ snapperDiff k (List.replicate r D) (𝟙_ Z.Modules) := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian Z := isNoetherian_of_finiteType (Z ↘ Spec (.of k))
  have _ : IsLocallyNoetherian Z := inferInstance
  have hsuppZ : supportDim (𝟙_ Z.Modules) ≤ (r : WithBot ℕ∞) :=
    ((Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le).trans hdimZ.le
  let a : ℕ → ℤ := fun j ↦
    snapperDiff k (List.replicate j H ++ List.replicate (r - j) D) (𝟙_ Z.Modules)
  by_contra hlt
  push Not at hlt
  have h0_neg : (mixedPoly a 0 r).eval 0 < 0 := by
    rw [mixedPoly_eval_at_zero]
    dsimp only [a]
    simpa using (Int.cast_lt (R := ℝ)).mpr hlt
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuous_iff.mp (mixedPoly a 0 r).continuous 0
      (-(mixedPoly a 0 r).eval 0) (by linarith)
  obtain ⟨p₀, hp₀⟩ := exists_nat_gt (1 / δ)
  let p : ℕ := max p₀ 1
  have hp1 : 1 ≤ p := le_max_right p₀ 1
  have hp_gt : 1 / δ < (p : ℝ) := lt_of_lt_of_le hp₀ (by exact_mod_cast le_max_left p₀ 1)
  have hinv_lt : (1 : ℝ) / (p : ℝ) < δ := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    rw [div_lt_iff₀ hp_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hp_gt
    linarith
  have hdist : dist ((1 : ℝ) / (p : ℝ)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact hinv_lt
  have hclose := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ ((1 : ℝ) / (p : ℝ)) hdist)).2
  have hneg : (mixedPoly a 0 r).eval ((1 : ℝ) / (p : ℝ)) < 0 := by linarith
  have hpos_int := snapperDiff_replicate_pos_of_isNef_tensor_isAmple k r hr le_rfl hdimZ D H
    hD hH p 1 hp1 le_rfl
  have hexp := snapperDiff_replicate_H_D_A k H hH D (𝟙_ Z.Modules) hsuppZ (p : ℤ) (1 : ℤ)
    r 0 0 (by omega)
  simp only [List.replicate_zero, List.nil_append, List.append_nil, zero_add] at hexp
  have heval_eq : (p : ℝ) ^ r * (mixedPoly a 0 r).eval ((1 : ℝ) / (p : ℝ)) =
      (snapperDiff k (List.replicate r ((D.zpow (p : ℤ)).tensorProduct (H.zpow (1 : ℤ))))
        (𝟙_ Z.Modules) : ℝ) := by
    have hdiv := mixedPoly_eval_div a 0 r hp1 1
    simp only [Nat.cast_one, Nat.zero_add] at hdiv
    rw [hdiv, hexp]
    push_cast
    rfl
  have hmul_pos : 0 < (p : ℝ) ^ r * (mixedPoly a 0 r).eval ((1 : ℝ) / (p : ℝ)) := by
    rw [heval_eq]
    exact_mod_cast hpos_int
  have hmul_neg : (p : ℝ) ^ r * (mixedPoly a 0 r).eval ((1 : ℝ) / (p : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hneg
  linarith

end KleimanCriterion

/-! ### 4. Fano-Index Ampleness Corollaries -/

section FanoIndexAmpleness

variable (k : Type u) [Field k]

/-- Under `NumericalAnticanonicalGeMul k m (.mk L)` on a smooth proper `k`-scheme (`[Infinite k]`,
`[PerfectField k]`) carrying an ample line bundle, `L^{⊗ (-m)} ⊗ ω_X^∨` is nef. -/
theorem isNef_zpow_tensor_anticanonical_of_numericalAnticanonicalGeMul [Infinite k] [PerfectField k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple) (m : ℤ) (L : InvertibleSheaf X)
    (hge : X.NumericalAnticanonicalGeMul k m (LineBundleClass.mk L)) :
    IsNef k ((L.zpow (-m)).tensorProduct (anticanonicalSheaf k X)) := by
  intro η hdim
  let C := closedPointClosure η
  let ι := closedPointClosureι η
  have _ : IsProper (C ↘ Spec (.of k)) := by
    change IsProper (ι ≫ (X ↘ Spec (.of k)))
    infer_instance
  have _ : ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hdim⟩
  have hHC : ((InvertibleSheaf.pullback ι).obj H).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
    exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isClosedImmersion ι
  exact snapperDiff_singleton_nonneg_of_numericalAnticanonicalGeMul k _ hHC ι m L hge

/-- Under `NumericalAnticanonicalEqMul k m (.mk L)` on a smooth proper `k`-scheme (`[Infinite k]`,
`[PerfectField k]`) carrying an ample line bundle, `L^{⊗ m} ⊗ ω_X` is nef. -/
theorem isNef_zpow_tensor_canonical_of_numericalAnticanonicalEqMul [Infinite k] [PerfectField k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple) (m : ℤ) (L : InvertibleSheaf X)
    (heq : X.NumericalAnticanonicalEqMul k m (LineBundleClass.mk L)) :
    IsNef k ((L.zpow m).tensorProduct (canonicalSheaf k X)) := by
  intro η hdim
  let C := closedPointClosure η
  let ι := closedPointClosureι η
  have _ : IsProper (C ↘ Spec (.of k)) := by
    change IsProper (ι ≫ (X ↘ Spec (.of k)))
    infer_instance
  have _ : ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hdim⟩
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
  have _ : IsLocallyNoetherian C := inferInstance
  have hHC : ((InvertibleSheaf.pullback ι).obj H).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
    exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isClosedImmersion ι
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj
        ((L.zpow m).tensorProduct (canonicalSheaf k X))) =
      LineBundleClass.mk ((((InvertibleSheaf.pullback ι).obj L).zpow m).tensorProduct
        (((InvertibleSheaf.pullback ι).obj (anticanonicalSheaf k X)).dual)) := by
    rw [mk_pullback_tensorProduct_kleiman, LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_tensorProduct, mk_pullback_zpow_kleiman]
    congr 1
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      anticanonicalSheaf_def, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, inv_inv]
  have hC1 : supportDim (𝟙_ C.Modules) ≤ (1 : WithBot ℕ∞) :=
    ((Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le).trans hdim.le
  rw [snapperDiff_congr_list k (List.Forall₂.cons hmk List.Forall₂.nil) _,
    snapperDiff_tensor_left k _ hHC _ _ [] (𝟙_ C.Modules) (by simpa using hC1),
    snapperDiff_zpow_left k _ hHC _ m [] (𝟙_ C.Modules) (by simpa using hC1),
    snapperDiff_dual_left k _ hHC _ [] (𝟙_ C.Modules) (by simpa using hC1),
    snapperDiff_singleton_eq_mul_of_numericalAnticanonicalEqMul k _ hHC ι m L heq]
  linarith

/-- **Fano-index ampleness**: under `X.NumericalAnticanonicalGeMul k m (.mk L)` with `L` ample on
a smooth proper `k`-scheme (`[Infinite k]`, `[PerfectField k]`), the twisted anticanonical bundle
`L^{⊗ t} ⊗ ω_X^∨` is ample for every integer `t ≥ 1 - m`. -/
theorem isAmple_zpow_tensor_anticanonical_of_numericalAnticanonicalGeMul
    [Infinite k] [PerfectField k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) (m t : ℤ)
    (hge : X.NumericalAnticanonicalGeMul k m (LineBundleClass.mk L))
    (ht : 1 - m ≤ t) :
    ((L.zpow t).tensorProduct (anticanonicalSheaf k X)).IsAmple := by
  have hD_nef : IsNef k ((L.zpow (-m)).tensorProduct (anticanonicalSheaf k X)) :=
    isNef_zpow_tensor_anticanonical_of_numericalAnticanonicalGeMul k L hL m L hge
  let r : ℕ := (t + m).toNat
  have hr_pos : 0 < r := by omega
  have hr_cast : (r : ℤ) = t + m := Int.toNat_of_nonneg (by omega)
  have hLr_amp : (L.zpow (r : ℤ)).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, InvertibleSheaf.mk_zpow, zpow_natCast]
    exact (LineBundleClass.isAmple_pow_iff hr_pos).mpr (InvertibleSheaf.isAmple_iff.mp hL)
  have hprod := isAmple_tensor_of_isNef_of_isAmple k hD_nef hLr_amp
  rw [InvertibleSheaf.isAmple_iff] at hprod ⊢
  have hmk : LineBundleClass.mk
        (((L.zpow (-m)).tensorProduct (anticanonicalSheaf k X)).tensorProduct
          (L.zpow (r : ℤ))) =
      LineBundleClass.mk ((L.zpow t).tensorProduct (anticanonicalSheaf k X)) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow,
      InvertibleSheaf.mk_zpow, hr_cast, mul_right_comm, ← zpow_add]
    congr 2
    ring
  rwa [hmk] at hprod

/-- **Degree zero for `L^{⊗ m} ⊗ ω_X` under `-K_X ≡ m L`**: on a smooth integral proper `k`-scheme
(`[Infinite k]`, `[PerfectField k]`) of dimension `d + 1` with `L` ample and
`NumericalAnticanonicalEqMul k m (.mk L)`, the top intersection degree
`Δ_{L^m ⊗ ω_X, L, …, L}(𝒪_X)` vanishes. -/
theorem snapperDiff_zpow_tensor_canonical_eq_zero_of_numericalAnticanonicalEqMul
    [Infinite k] [PerfectField k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [IsIntegral X]
    {d : ℕ} (hdim : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞))
    (L : InvertibleSheaf X) (hL : L.IsAmple) (m : ℤ)
    (heq : X.NumericalAnticanonicalEqMul k m (LineBundleClass.mk L)) :
    snapperDiff k
        (((L.zpow m).tensorProduct (canonicalSheaf k X)) :: List.replicate d L)
        (𝟙_ X.Modules) = 0 := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := inferInstance
  let M : InvertibleSheaf X := (L.zpow m).tensorProduct (canonicalSheaf k X)
  have hM_nef : IsNef k M :=
    isNef_zpow_tensor_canonical_of_numericalAnticanonicalEqMul k L hL m L heq
  have hMdual_nef : IsNef k M.dual := by
    have hD_nef := isNef_zpow_tensor_anticanonical_of_numericalAnticanonicalGeMul k L hL m L heq.ge
    refine isNef_of_mk_eq k ?_ hD_nef
    dsimp only [M]
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      LineBundleClass.mk_tensorProduct, mul_inv, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow,
      zpow_neg, anticanonicalSheaf_def, ← LineBundleClass.inv_mk, mul_comm]
  have hnonneg₁ : 0 ≤ snapperDiff k (M :: List.replicate d L) (𝟙_ X.Modules) :=
    snapperDiff_nef_ample_list_nonneg k d hdim L hL M hM_nef (List.replicate d L)
      List.length_replicate (fun B hB ↦ List.eq_of_mem_replicate hB ▸ hL)
  have hnonneg₂ : 0 ≤ snapperDiff k (M.dual :: List.replicate d L) (𝟙_ X.Modules) :=
    snapperDiff_nef_ample_list_nonneg k d hdim L hL M.dual hMdual_nef (List.replicate d L)
      List.length_replicate (fun B hB ↦ List.eq_of_mem_replicate hB ▸ hL)
  have hsuppX : supportDim (𝟙_ X.Modules) ≤
      (((List.replicate d L).length + 1 : ℕ) : WithBot ℕ∞) := by
    rw [List.length_replicate]
    exact ((Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le).trans hdim.le
  rw [snapperDiff_dual_left k L hL M (List.replicate d L) (𝟙_ X.Modules) hsuppX] at hnonneg₂
  linarith

end FanoIndexAmpleness

end AlgebraicGeometry
