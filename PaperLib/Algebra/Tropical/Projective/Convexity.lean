/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Tropical.Projective.Torus

/-!
# Tropical Convexity, Tropical Polytope Projections, and Fermat–Weber Sets

This module develops max- and min-tropical convexity over $\mathbb{R}^\iota$ and the tropical
projective torus `TropicalProjectiveTorus ι`, tropical convex hulls, optimal non-expansive
projections onto tropical polytopes with both finite and extended (`WithBot ℝ`) generators, and
classical/tropical convexity of tropical Fermat–Weber sets:

1. **Max- and min-tropical convexity and convex hull**:
   `IsMaxTropConvex`, `IsMinTropConvex`, quotient-torus lifts `IsMaxTropConvexTorus` and
   `IsMinTropConvexTorus` characterized via `tropSpanSet`, closure under constant shifts
   (`IsMaxTropConvex.add_const_mem`, `IsMaxTropConvex.preimage_image_mk`), and the tropical
   convex hull `maxTropConvexHull` with its finite `Finset.sup'` representation
   `maxTropConvexHull_eq_setOf_finset_sup'`.
2. **Tropical polytopes and optimal non-expansive projections**:
   Real-valued generator polytopes `tropPolytope` (`tropPolytope_eq_maxTropConvexHull`),
   projection coefficients `tropProjCoeff`, and projections `tropProj` / `tropTorusProj` with
   dominance (`tropProj_le`), attainment (`exists_tropProj_eq`), optimality
   (`tropVecDist_tropProj_le`), fixed-point characterization (`tropProj_eq_self_of_mem`), and
   non-expansiveness (`tropVecDist_tropProj_nonExp`), together with their extended `WithBot ℝ`
   analogues `tropPolytopeWithBot`, `tropProjCoeffWithBot`, and `tropProjWithBot` and the
   $\{-\infty, 0\}$-generator specialization (`tropProjWithBot_of_bot_or_zero`,
   `tropProjWithBot_zero`).
3. **Submodularity, classical convexity, and Fermat–Weber sets**:
   Lattice submodularity `tropVecDist_tropAdd_add_minTropAdd_le` of $d_{\mathrm{tr}}(\cdot, u)$,
   classical convexity `convexOn_tropVecDist_left`, the Fermat–Weber objective `fermatWeberObj`
   and minimizer set `fermatWeberSet`, nonemptiness (`fermatWeberSet_nonempty`) via compact box
   attainment, classical/max-tropical/min-tropical convexity (`convex_fermatWeberSet`,
   `isMaxTropConvex_fermatWeberSet`, `isMinTropConvex_fermatWeberSet`), and the nontrivial
   witness `exists_fermatWeberSet_nontrivial_fin3` on `Fin 3`.

## Main declarations

* `PaperLib.TropicalProjective.IsMaxTropConvex`, `PaperLib.TropicalProjective.IsMinTropConvex`,
  `PaperLib.TropicalProjective.IsMaxTropConvex.add_const_mem`,
  `PaperLib.TropicalProjective.IsMaxTropConvex.preimage_image_mk`,
  `PaperLib.TropicalProjective.IsMaxTropConvexTorus`,
  `PaperLib.TropicalProjective.IsMinTropConvexTorus`,
  `PaperLib.TropicalProjective.isMaxTropConvexTorus_iff`,
  `PaperLib.TropicalProjective.isMinTropConvexTorus_iff`
* `PaperLib.TropicalProjective.maxTropConvexHull`,
  `PaperLib.TropicalProjective.subset_maxTropConvexHull`,
  `PaperLib.TropicalProjective.isMaxTropConvex_maxTropConvexHull`,
  `PaperLib.TropicalProjective.maxTropConvexHull_min`,
  `PaperLib.TropicalProjective.maxTropConvexHull_eq_setOf_finset_sup'`
* `PaperLib.TropicalProjective.tropPolytope`,
  `PaperLib.TropicalProjective.tropPolytope_eq_maxTropConvexHull`,
  `PaperLib.TropicalProjective.tropProjCoeff`, `PaperLib.TropicalProjective.tropProj`,
  `PaperLib.TropicalProjective.tropProj_le`, `PaperLib.TropicalProjective.exists_tropProj_eq`,
  `PaperLib.TropicalProjective.tropProj_mem_tropPolytope`,
  `PaperLib.TropicalProjective.tropProj_add_const`,
  `PaperLib.TropicalProjective.tropVecDist_tropProj_le`,
  `PaperLib.TropicalProjective.tropProj_eq_self_of_mem`,
  `PaperLib.TropicalProjective.tropVecDist_tropProj_nonExp`,
  `PaperLib.TropicalProjective.tropTorusProj`
* `PaperLib.TropicalProjective.tropPolytopeWithBot`,
  `PaperLib.TropicalProjective.tropProjCoeffWithBot`,
  `PaperLib.TropicalProjective.tropProjWithBot`,
  `PaperLib.TropicalProjective.tropProjWithBot_le`,
  `PaperLib.TropicalProjective.exists_tropProjWithBot_eq`,
  `PaperLib.TropicalProjective.tropProjWithBot_mem_tropPolytopeWithBot`,
  `PaperLib.TropicalProjective.tropProjWithBot_add_const`,
  `PaperLib.TropicalProjective.tropVecDist_tropProjWithBot_le`,
  `PaperLib.TropicalProjective.tropProjWithBot_eq_self_of_mem`,
  `PaperLib.TropicalProjective.tropVecDist_tropProjWithBot_nonExp`,
  `PaperLib.TropicalProjective.tropProjWithBot_of_bot_or_zero`,
  `PaperLib.TropicalProjective.tropProjWithBot_zero`
* `PaperLib.TropicalProjective.tropVecDist_tropAdd_add_minTropAdd_le`,
  `PaperLib.TropicalProjective.convexOn_tropVecDist_left`,
  `PaperLib.TropicalProjective.fermatWeberObj`, `PaperLib.TropicalProjective.fermatWeberSet`,
  `PaperLib.TropicalProjective.fermatWeberSet_nonempty`,
  `PaperLib.TropicalProjective.convex_fermatWeberSet`,
  `PaperLib.TropicalProjective.isMaxTropConvex_fermatWeberSet`,
  `PaperLib.TropicalProjective.isMinTropConvex_fermatWeberSet`,
  `PaperLib.TropicalProjective.exists_fermatWeberSet_nontrivial_fin3`

## References

* M. Develin and B. Sturmfels, *Tropical convexity*, Doc. Math. 9 (2004), 1–27.
* B. Lin, B. Sturmfels, X. Tang, and R. Yoshida, *Convexity in Tree Spaces*,
  SIAM J. Discrete Math. 31 (2017), 2015–2038.
* B. Lin and R. Yoshida, *Tropical Fermat–Weber Points*,
  SIAM J. Discrete Math. 32 (2018), 1229–1245.
* M. Joswig, *Essentials of Tropical Combinatorics*, AMS GSM 219, 2021.
-/

public section

namespace PaperLib.TropicalProjective

section FinsetHelpers

private lemma sup'_add_const_mem {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (c : ℝ) : s.sup' hs (fun a ↦ f a + c) = s.sup' hs f + c := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a ha ↦ by linarith [Finset.le_sup' f ha]
  · rw [← le_sub_iff_add_le]
    exact Finset.sup'_le _ _ fun a ha ↦ by linarith [Finset.le_sup' (fun b ↦ f b + c) ha]

private lemma const_add_sup'_mem {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (c : ℝ) (f : α → ℝ) : c + s.sup' hs f = s.sup' hs (fun a ↦ c + f a) := by
  have h1 : (fun a ↦ c + f a) = fun a ↦ f a + c := funext fun a ↦ add_comm c (f a)
  rw [h1, sup'_add_const_mem, add_comm]

private lemma inf'_add_const_mem {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (c : ℝ) : s.inf' hs (fun a ↦ f a + c) = s.inf' hs f + c := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact Finset.le_inf' _ _ fun a ha ↦ by linarith [Finset.inf'_le (fun b ↦ f b + c) ha]
  · exact Finset.le_inf' _ _ fun a ha ↦ by linarith [Finset.inf'_le f ha]

private lemma coe_unbotD_of_ne_bot {a : WithBot ℝ} (ha : a ≠ ⊥) :
    ((a.unbotD 0 : ℝ) : WithBot ℝ) = a := by
  cases a with | bot => exact absurd rfl ha | coe _ => simp

private lemma withBot_add_sup' {κ : Type*} [Fintype κ] [Nonempty κ]
    (t : WithBot ℝ) (f : κ → WithBot ℝ) :
    t + Finset.univ.sup' Finset.univ_nonempty f =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ t + f k) := by
  cases t with
  | bot =>
    simp only [WithBot.bot_add]
    exact (le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) bot_le).symm
  | coe r =>
    apply le_antisymm
    · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
      have hsup : Finset.univ.sup' Finset.univ_nonempty f = f k₀ :=
        le_antisymm (Finset.sup'_le _ _ hk₀) (Finset.le_sup' f (Finset.mem_univ k₀))
      rw [hsup]; exact Finset.le_sup' (fun k ↦ (r : WithBot ℝ) + f k) (Finset.mem_univ k₀)
    · exact Finset.sup'_le _ _ fun k hk ↦ add_le_add le_rfl (Finset.le_sup' f hk)

private lemma withBot_sup'_add {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : κ → WithBot ℝ) (t : WithBot ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f + t =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ f k + t) := by
  simpa only [add_comm _ t] using withBot_add_sup' t f

end FinsetHelpers

section TropicalConvexity

/-- A subset `S ⊆ ι → ℝ` is *max-tropically convex* if it is closed under all binary
max-tropical linear combinations `tropAdd (tropSmul a x) (tropSmul b y)`. -/
def IsMaxTropConvex {ι : Type*} (S : Set (ι → ℝ)) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → ∀ a b : ℝ, tropAdd (tropSmul a x) (tropSmul b y) ∈ S

/-- Definitional unfolding of `PaperLib.TropicalProjective.IsMaxTropConvex`. -/
theorem isMaxTropConvex_def {ι : Type*} (S : Set (ι → ℝ)) :
    IsMaxTropConvex S ↔
      ∀ ⦃x y⦄, x ∈ S → y ∈ S → ∀ a b : ℝ, tropAdd (tropSmul a x) (tropSmul b y) ∈ S := Iff.rfl

/-- A max-tropically convex set is closed under tropical scalar multiplication `tropSmul a`. -/
theorem IsMaxTropConvex.tropSmul_mem {ι : Type*} {S : Set (ι → ℝ)}
    (hS : IsMaxTropConvex S) {x : ι → ℝ} (hx : x ∈ S) (a : ℝ) : tropSmul a x ∈ S := by
  simpa [tropAdd_self] using hS hx hx a a

/-- Any max-tropically convex subset of `ι → ℝ` is closed under constant shifts `x + c · 1`. -/
theorem IsMaxTropConvex.add_const_mem {ι : Type*} {S : Set (ι → ℝ)}
    (hS : IsMaxTropConvex S) {x : ι → ℝ} (hx : x ∈ S) (c : ℝ) : (fun i ↦ x i + c) ∈ S := by
  have heq : tropSmul c x = fun i ↦ x i + c := funext fun i ↦ by rw [tropSmul_apply, add_comm]
  rw [← heq]; exact hS.tropSmul_mem hx c

/-- Any max-tropically convex subset of `ι → ℝ` is saturated under `mk`: `mk ⁻¹' (mk '' S) = S`. -/
theorem IsMaxTropConvex.preimage_image_mk {ι : Type*} {S : Set (ι → ℝ)}
    (hS : IsMaxTropConvex S) : mk ⁻¹' (mk '' S) = S := by
  apply Set.Subset.antisymm _ (Set.subset_preimage_image mk S)
  rintro x ⟨y, hy, hmk⟩; obtain ⟨c, rfl⟩ := mk_eq_mk_iff.mp hmk.symm; exact hS.add_const_mem hy c

/-- The intersection of two max-tropically convex sets is max-tropically convex. -/
theorem IsMaxTropConvex.inter {ι : Type*} {S T : Set (ι → ℝ)}
    (hS : IsMaxTropConvex S) (hT : IsMaxTropConvex T) : IsMaxTropConvex (S ∩ T) :=
  fun _ _ hx hy a b ↦ ⟨hS hx.1 hy.1 a b, hT hx.2 hy.2 a b⟩

/-- The intersection of an arbitrary family of max-tropically convex sets is max-tropically
convex. -/
theorem isMaxTropConvex_sInter {ι : Type*} {𝒞 : Set (Set (ι → ℝ))}
    (h : ∀ S ∈ 𝒞, IsMaxTropConvex S) : IsMaxTropConvex (⋂₀ 𝒞) :=
  fun _ _ hx hy a b S hS ↦ h S hS (hx S hS) (hy S hS) a b

/-- The empty set is max-tropically convex. -/
theorem isMaxTropConvex_empty (ι : Type*) : IsMaxTropConvex (∅ : Set (ι → ℝ)) :=
  fun _ _ hx ↦ False.elim hx

/-- The whole space `ι → ℝ` is max-tropically convex. -/
theorem isMaxTropConvex_univ (ι : Type*) : IsMaxTropConvex (Set.univ : Set (ι → ℝ)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- A subset `S ⊆ ι → ℝ` is *min-tropically convex* if it is closed under all binary
min-tropical linear combinations `minTropAdd (tropSmul a x) (tropSmul b y)`. -/
def IsMinTropConvex {ι : Type*} (S : Set (ι → ℝ)) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → ∀ a b : ℝ, minTropAdd (tropSmul a x) (tropSmul b y) ∈ S

/-- Definitional unfolding of `PaperLib.TropicalProjective.IsMinTropConvex`. -/
theorem isMinTropConvex_def {ι : Type*} (S : Set (ι → ℝ)) :
    IsMinTropConvex S ↔
      ∀ ⦃x y⦄, x ∈ S → y ∈ S → ∀ a b : ℝ, minTropAdd (tropSmul a x) (tropSmul b y) ∈ S := Iff.rfl

private lemma neg_tropAdd_tropSmul {ι : Type*} (a b : ℝ) (x y : ι → ℝ) :
    -(tropAdd (tropSmul a (-x)) (tropSmul b (-y))) =
      minTropAdd (tropSmul (-a) x) (tropSmul (-b) y) := by
  ext i
  simp only [Pi.neg_apply, tropAdd_apply, minTropAdd_apply, tropSmul_apply]
  rcases le_total (a + -x i) (b + -y i) with h | h
  · have h' : -b + y i ≤ -a + x i := by linarith
    rw [max_eq_right h, min_eq_right h']; ring
  · have h' : -a + x i ≤ -b + y i := by linarith
    rw [max_eq_left h, min_eq_left h']; ring

/-- Negation duality between min-tropical convexity and max-tropical convexity on `ι → ℝ`. -/
theorem isMinTropConvex_iff_isMaxTropConvex_neg {ι : Type*} (S : Set (ι → ℝ)) :
    IsMinTropConvex S ↔ IsMaxTropConvex (Neg.neg ⁻¹' S) := by
  constructor
  · intro hS x y hx hy a b
    change -tropAdd (tropSmul a x) (tropSmul b y) ∈ S
    have heq : -tropAdd (tropSmul a x) (tropSmul b y) =
        minTropAdd (tropSmul (-a) (-x)) (tropSmul (-b) (-y)) := by
      simpa using neg_tropAdd_tropSmul a b (-x) (-y)
    rw [heq]; exact hS hx hy (-a) (-b)
  · intro hS x y hx hy a b
    have hx' : -x ∈ Neg.neg ⁻¹' S := by simpa using hx
    have hy' : -y ∈ Neg.neg ⁻¹' S := by simpa using hy
    have hmem := hS hx' hy' (-a) (-b)
    change -tropAdd (tropSmul (-a) (-x)) (tropSmul (-b) (-y)) ∈ S at hmem
    simpa [neg_tropAdd_tropSmul] using hmem

/-- A min-tropically convex set is closed under tropical scalar multiplication `tropSmul a`. -/
theorem IsMinTropConvex.tropSmul_mem {ι : Type*} {S : Set (ι → ℝ)}
    (hS : IsMinTropConvex S) {x : ι → ℝ} (hx : x ∈ S) (a : ℝ) : tropSmul a x ∈ S := by
  simpa [minTropAdd_self] using hS hx hx a a

/-- Any min-tropically convex subset of `ι → ℝ` is closed under constant shifts `x + c · 1`. -/
theorem IsMinTropConvex.add_const_mem {ι : Type*} {S : Set (ι → ℝ)}
    (hS : IsMinTropConvex S) {x : ι → ℝ} (hx : x ∈ S) (c : ℝ) : (fun i ↦ x i + c) ∈ S := by
  have heq : tropSmul c x = fun i ↦ x i + c := funext fun i ↦ by rw [tropSmul_apply, add_comm]
  rw [← heq]; exact hS.tropSmul_mem hx c

/-- Any min-tropically convex subset of `ι → ℝ` is saturated under `mk`: `mk ⁻¹' (mk '' S) = S`. -/
theorem IsMinTropConvex.preimage_image_mk {ι : Type*} {S : Set (ι → ℝ)}
    (hS : IsMinTropConvex S) : mk ⁻¹' (mk '' S) = S := by
  apply Set.Subset.antisymm _ (Set.subset_preimage_image mk S)
  rintro x ⟨y, hy, hmk⟩; obtain ⟨c, rfl⟩ := mk_eq_mk_iff.mp hmk.symm; exact hS.add_const_mem hy c

/-- A subset `S ⊆ TropicalProjectiveTorus ι` is *max-tropically convex* if its preimage under
`mk` is max-tropically convex in `ι → ℝ`. -/
def IsMaxTropConvexTorus {ι : Type*} (S : Set (TropicalProjectiveTorus ι)) : Prop :=
  IsMaxTropConvex (mk ⁻¹' S)

/-- Definitional unfolding of `PaperLib.TropicalProjective.IsMaxTropConvexTorus`. -/
theorem isMaxTropConvexTorus_def {ι : Type*} (S : Set (TropicalProjectiveTorus ι)) :
    IsMaxTropConvexTorus S ↔ IsMaxTropConvex (mk ⁻¹' S) := Iff.rfl

/-- A subset `S ⊆ TropicalProjectiveTorus ι` is max-tropically convex iff it contains the
tropical line segment `tropSpanSet x y` for all `x, y ∈ S`. -/
@[grind =]
theorem isMaxTropConvexTorus_iff {ι : Type*} (S : Set (TropicalProjectiveTorus ι)) :
    IsMaxTropConvexTorus S ↔ ∀ ⦃x y⦄, x ∈ S → y ∈ S → tropSpanSet x y ⊆ S := by
  constructor
  · intro hS x y hx hy z hz
    rw [tropSpanSet_def] at hz; obtain ⟨x₀, y₀, rfl, rfl, a, b, rfl⟩ := hz; exact hS hx hy a b
  · intro hS x₀ y₀ hx₀ hy₀ a b
    change mk (tropAdd (tropSmul a x₀) (tropSmul b y₀)) ∈ S
    refine hS hx₀ hy₀ ?_; rw [tropSpanSet_mk]; exact ⟨a, b, rfl⟩

/-- The image under `mk` of a max-tropically convex set is max-tropically convex in the torus. -/
theorem IsMaxTropConvex.isMaxTropConvexTorus_image_mk {ι : Type*} {S : Set (ι → ℝ)}
    (hS : IsMaxTropConvex S) : IsMaxTropConvexTorus (mk '' S) := by
  rw [isMaxTropConvexTorus_def, hS.preimage_image_mk]; exact hS

/-- A subset `S ⊆ TropicalProjectiveTorus ι` is *min-tropically convex* if its preimage under
`mk` is min-tropically convex in `ι → ℝ`. -/
def IsMinTropConvexTorus {ι : Type*} (S : Set (TropicalProjectiveTorus ι)) : Prop :=
  IsMinTropConvex (mk ⁻¹' S)

/-- Definitional unfolding of `PaperLib.TropicalProjective.IsMinTropConvexTorus`. -/
theorem isMinTropConvexTorus_def {ι : Type*} (S : Set (TropicalProjectiveTorus ι)) :
    IsMinTropConvexTorus S ↔ IsMinTropConvex (mk ⁻¹' S) := Iff.rfl

/-- A subset `S ⊆ TropicalProjectiveTorus ι` is min-tropically convex iff `-z ∈ S` for every
`x, y ∈ S` and every `z ∈ tropSpanSet (-x) (-y)`. -/
@[grind =]
theorem isMinTropConvexTorus_iff {ι : Type*} (S : Set (TropicalProjectiveTorus ι)) :
    IsMinTropConvexTorus S ↔
      ∀ ⦃x y⦄, x ∈ S → y ∈ S → ∀ z ∈ tropSpanSet (-x) (-y), -z ∈ S := by
  constructor
  · intro hS x y hx hy z hz
    obtain ⟨x₀, rfl⟩ := mk_surjective ι x; obtain ⟨y₀, rfl⟩ := mk_surjective ι y
    rw [← mk_neg, ← mk_neg, tropSpanSet_mk] at hz; obtain ⟨a, b, rfl⟩ := hz
    rw [← mk_neg, neg_tropAdd_tropSmul]; exact hS hx hy (-a) (-b)
  · intro hS x₀ y₀ hx₀ hy₀ a b
    change mk (minTropAdd (tropSmul a x₀) (tropSmul b y₀)) ∈ S
    have heq : mk (minTropAdd (tropSmul a x₀) (tropSmul b y₀)) =
        -mk (tropAdd (tropSmul (-a) (-x₀)) (tropSmul (-b) (-y₀))) := by
      rw [← mk_neg, neg_tropAdd_tropSmul, neg_neg, neg_neg]
    rw [heq]; refine hS hx₀ hy₀ _ ?_; rw [← mk_neg, ← mk_neg, tropSpanSet_mk]; exact ⟨-a, -b, rfl⟩

/-- The image under `mk` of a min-tropically convex set is min-tropically convex in the torus. -/
theorem IsMinTropConvex.isMinTropConvexTorus_image_mk {ι : Type*} {S : Set (ι → ℝ)}
    (hS : IsMinTropConvex S) : IsMinTropConvexTorus (mk '' S) := by
  rw [isMinTropConvexTorus_def, hS.preimage_image_mk]; exact hS

/-- The max-tropical convex hull of `V ⊆ ι → ℝ`: intersection of all max-tropically convex
supersets of `V`. -/
def maxTropConvexHull {ι : Type*} (V : Set (ι → ℝ)) : Set (ι → ℝ) :=
  ⋂₀ {S : Set (ι → ℝ) | V ⊆ S ∧ IsMaxTropConvex S}

/-- Definitional unfolding of `PaperLib.TropicalProjective.maxTropConvexHull`. -/
theorem maxTropConvexHull_def {ι : Type*} (V : Set (ι → ℝ)) :
    maxTropConvexHull V = ⋂₀ {S : Set (ι → ℝ) | V ⊆ S ∧ IsMaxTropConvex S} := by
  rw [maxTropConvexHull]

/-- Every set `V ⊆ ι → ℝ` is contained in its max-tropical convex hull. -/
theorem subset_maxTropConvexHull {ι : Type*} (V : Set (ι → ℝ)) : V ⊆ maxTropConvexHull V :=
  fun _ hx _ hS ↦ hS.1 hx

/-- The max-tropical convex hull of any set is max-tropically convex. -/
theorem isMaxTropConvex_maxTropConvexHull {ι : Type*} (V : Set (ι → ℝ)) :
    IsMaxTropConvex (maxTropConvexHull V) := isMaxTropConvex_sInter fun _ hS ↦ hS.2

/-- Minimality of `maxTropConvexHull`: any max-tropically convex set containing `V` contains
`maxTropConvexHull V`. -/
theorem maxTropConvexHull_min {ι : Type*} {V S : Set (ι → ℝ)}
    (hVS : V ⊆ S) (hS : IsMaxTropConvex S) : maxTropConvexHull V ⊆ S :=
  Set.sInter_subset_of_mem ⟨hVS, hS⟩

/-- Monotonicity of `maxTropConvexHull`. -/
theorem maxTropConvexHull_mono {ι : Type*} {V W : Set (ι → ℝ)} (hVW : V ⊆ W) :
    maxTropConvexHull V ⊆ maxTropConvexHull W :=
  maxTropConvexHull_min (hVW.trans (subset_maxTropConvexHull W))
    (isMaxTropConvex_maxTropConvexHull W)

/-- Characterization of `maxTropConvexHull V` as all finite nonempty max-tropical linear
combinations of vectors in `V`. -/
theorem maxTropConvexHull_eq_setOf_finset_sup' {ι : Type*} (V : Set (ι → ℝ)) :
    maxTropConvexHull V =
      {x | ∃ (s : Finset (ι → ℝ)) (hs : s.Nonempty) (c : (ι → ℝ) → ℝ),
        (↑s ⊆ V) ∧ x = fun i ↦ s.sup' hs (fun v ↦ c v + v i)} := by
  classical
  apply Set.Subset.antisymm
  · refine maxTropConvexHull_min ?_ ?_
    · exact fun v hv ↦ ⟨{v}, Finset.singleton_nonempty v, fun _ ↦ 0, by simp [hv], by ext i; simp⟩
    · rintro x y ⟨s₁, hs₁, c₁, hs₁V, rfl⟩ ⟨s₂, hs₂, c₂, hs₂V, rfl⟩ a b
      let c : (ι → ℝ) → ℝ := fun v ↦
        if v ∈ s₁ then if v ∈ s₂ then max (a + c₁ v) (b + c₂ v) else a + c₁ v else b + c₂ v
      refine ⟨s₁ ∪ s₂, hs₁.mono Finset.subset_union_left, c,
        by simp [Set.union_subset_iff, hs₁V, hs₂V], ?_⟩
      ext i
      rw [tropAdd_apply, tropSmul_apply, tropSmul_apply, const_add_sup'_mem, const_add_sup'_mem]
      apply le_antisymm
      · refine max_le (Finset.sup'_le _ _ fun v hv₁ ↦ ?_) (Finset.sup'_le _ _ fun v hv₂ ↦ ?_)
        · have hle : a + (c₁ v + v i) ≤ c v + v i := by
            by_cases hv₂ : v ∈ s₂ <;> simp [c, hv₁, hv₂, ← add_assoc]
          exact hle.trans (Finset.le_sup' (fun w ↦ c w + w i) (Finset.mem_union_left s₂ hv₁))
        · have hle : b + (c₂ v + v i) ≤ c v + v i := by
            by_cases hv₁ : v ∈ s₁ <;> simp [c, hv₁, hv₂, ← add_assoc]
          exact hle.trans (Finset.le_sup' (fun w ↦ c w + w i) (Finset.mem_union_right s₁ hv₂))
      · refine Finset.sup'_le _ _ fun v hv ↦ ?_
        have h1 : v ∈ s₁ → a + c₁ v + v i ≤ s₁.sup' hs₁ (fun w ↦ a + (c₁ w + w i)) :=
          fun hv₁ ↦ by linarith [Finset.le_sup' (fun w ↦ a + (c₁ w + w i)) hv₁]
        have h2 : v ∈ s₂ → b + c₂ v + v i ≤ s₂.sup' hs₂ (fun w ↦ b + (c₂ w + w i)) :=
          fun hv₂ ↦ by linarith [Finset.le_sup' (fun w ↦ b + (c₂ w + w i)) hv₂]
        rcases Finset.mem_union.mp hv with hv₁ | hv₂
        · by_cases hv₂ : v ∈ s₂
          · simp only [c, hv₁, hv₂, ↓reduceIte]; rw [← max_add_add_right]
            exact max_le_max (h1 hv₁) (h2 hv₂)
          · simp only [c, hv₁, hv₂, ↓reduceIte]; exact (h1 hv₁).trans (le_max_left _ _)
        · by_cases hv₁ : v ∈ s₁
          · simp only [c, hv₁, hv₂, ↓reduceIte]; rw [← max_add_add_right]
            exact max_le_max (h1 hv₁) (h2 hv₂)
          · simp only [c, hv₁, ↓reduceIte]; exact (h2 hv₂).trans (le_max_right _ _)
  · rintro _ ⟨s, hs, c, hsV, rfl⟩
    induction hs using Finset.Nonempty.cons_induction with
    | singleton v =>
      have hv := subset_maxTropConvexHull V (hsV (Finset.mem_singleton_self v))
      have heq : (fun i ↦ ({v} : Finset (ι → ℝ)).sup' (Finset.singleton_nonempty v)
          (fun w ↦ c w + w i)) = tropSmul (c v) v := by ext i; simp [tropSmul_apply]
      rw [heq]; exact (isMaxTropConvex_maxTropConvexHull V).tropSmul_mem hv (c v)
    | cons v t hvt ht ih =>
      have hv := subset_maxTropConvexHull V (hsV (Finset.mem_cons_self v t))
      have hih := ih fun w hw ↦ hsV (Finset.mem_cons_of_mem hw)
      have heq : (fun i ↦ (Finset.cons v t hvt).sup' (Finset.cons_nonempty hvt)
          (fun w ↦ c w + w i)) =
          tropAdd (tropSmul (c v) v) (tropSmul 0 (fun i ↦ t.sup' ht (fun w ↦ c w + w i))) := by
        ext i; simp only [Finset.sup'_cons ht, tropAdd_apply, tropSmul_apply, zero_add]
      rw [heq]; exact isMaxTropConvex_maxTropConvexHull V hv hih (c v) 0

end TropicalConvexity

section TropicalPolytopesAndProjections

section TropVecDistHelpers

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma tropVecDist_le_of_le_of_exists_eq {x p y : ι → ℝ}
    (hp : p ≤ x) (heq : ∃ i, p i = x i)
    (hshift : ∀ i, y i + Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j - y j) ≤ p i) :
    tropVecDist x p ≤ tropVecDist x y := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j - y j)
  have hinf_p : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - p i) = 0 := by
    apply le_antisymm
    · obtain ⟨i₀, hi₀⟩ := heq
      linarith [Finset.inf'_le (fun i ↦ x i - p i) (Finset.mem_univ i₀)]
    · exact Finset.le_inf' _ _ fun i _ ↦ sub_nonneg.mpr (hp i)
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - p i) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) - m :=
    Finset.sup'_le _ _ fun i _ ↦ by
      linarith [Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ i), hshift i]
  rw [tropVecDist_def, tropVecDist_def, hinf_p, sub_zero]
  exact hsup_le

private lemma tropVecDist_map_le_of_mono_add_const (f : (ι → ℝ) → (ι → ℝ))
    (hmono : ∀ ⦃a b⦄, a ≤ b → f a ≤ f b)
    (hconst : ∀ a (c : ℝ), f (fun i ↦ a i + c) = fun i ↦ f a i + c)
    (x y : ι → ℝ) : tropVecDist (f x) (f y) ≤ tropVecDist x y := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i)
  have hfx := hmono (fun i ↦ show x i ≤ y i + M by
    linarith [Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ i)])
  have hfy := hmono (fun i ↦ show y i ≤ x i + (-m) by
    linarith [Finset.inf'_le (fun j ↦ x j - y j) (Finset.mem_univ i)])
  rw [hconst y M] at hfx; rw [hconst x (-m)] at hfy
  rw [tropVecDist_def, tropVecDist_def]
  exact sub_le_sub (Finset.sup'_le _ _ fun i _ ↦ by linarith [hfx i])
    (Finset.le_inf' _ _ fun i _ ↦ by linarith [hfy i])

end TropVecDistHelpers

section RealGenerators

section PolytopeDef

variable {ι κ : Type*} [Fintype κ] [Nonempty κ]

/-- The tropical polytope in `ι → ℝ` generated by finitely many real vectors `V : κ → ι → ℝ`. -/
noncomputable def tropPolytope (V : κ → ι → ℝ) : Set (ι → ℝ) :=
  {x | ∃ c : κ → ℝ, x = fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ c k + V k i)}

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropPolytope`. -/
theorem tropPolytope_def (V : κ → ι → ℝ) :
    tropPolytope V =
      {x | ∃ c : κ → ℝ, x = fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ c k + V k i)} :=
  by rw [tropPolytope]

/-- Membership characterization for `PaperLib.TropicalProjective.tropPolytope`. -/
@[grind =]
theorem mem_tropPolytope_iff (V : κ → ι → ℝ) (x : ι → ℝ) :
    x ∈ tropPolytope V ↔
      ∃ c : κ → ℝ, x = fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ c k + V k i) :=
  Iff.rfl

/-- Every tropical polytope `tropPolytope V` is max-tropically convex. -/
theorem isMaxTropConvex_tropPolytope (V : κ → ι → ℝ) : IsMaxTropConvex (tropPolytope V) := by
  rintro x y ⟨c₁, rfl⟩ ⟨c₂, rfl⟩ a b
  refine ⟨fun k ↦ max (a + c₁ k) (b + c₂ k), funext fun i ↦ ?_⟩
  rw [tropAdd_apply, tropSmul_apply, tropSmul_apply, const_add_sup'_mem, const_add_sup'_mem]
  apply le_antisymm
  · refine max_le (Finset.sup'_le _ _ fun k hk ↦ ?_) (Finset.sup'_le _ _ fun k hk ↦ ?_)
    · exact (show a + (c₁ k + V k i) ≤ max (a + c₁ k) (b + c₂ k) + V k i by
        linarith [le_max_left (a + c₁ k) (b + c₂ k)]).trans
        (Finset.le_sup' (fun k' ↦ max (a + c₁ k') (b + c₂ k') + V k' i) hk)
    · exact (show b + (c₂ k + V k i) ≤ max (a + c₁ k) (b + c₂ k) + V k i by
        linarith [le_max_right (a + c₁ k) (b + c₂ k)]).trans
        (Finset.le_sup' (fun k' ↦ max (a + c₁ k') (b + c₂ k') + V k' i) hk)
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    dsimp only; rw [← max_add_add_right]
    exact max_le_max (by linarith [Finset.le_sup' (fun k' ↦ a + (c₁ k' + V k' i)) hk])
      (by linarith [Finset.le_sup' (fun k' ↦ b + (c₂ k' + V k' i)) hk])

/-- Every generator `V k₀` lies in `tropPolytope V` when `ι` is finite. -/
theorem range_subset_tropPolytope [Finite ι] (V : κ → ι → ℝ) : Set.range V ⊆ tropPolytope V := by
  rintro _ ⟨k₀, rfl⟩
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · exact ⟨0, funext fun i ↦ (hEmpty.false i).elim⟩
  · cases nonempty_fintype ι
    refine ⟨fun k ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ V k₀ j - V k j), ?_⟩
    ext i; apply le_antisymm
    · have hk0 := Finset.le_sup' (fun k ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ V k₀ j - V k j) + V k i) (Finset.mem_univ k₀)
      have hinf : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ V k₀ j - V k₀ j) = 0 := by
        simp [sub_self]
      rw [hinf, zero_add] at hk0; exact hk0
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      linarith [Finset.inf'_le (fun j ↦ V k₀ j - V k j) (Finset.mem_univ i)]

/-- `tropPolytope V` equals `maxTropConvexHull (Set.range V)` when `ι` is finite. -/
theorem tropPolytope_eq_maxTropConvexHull [Finite ι] (V : κ → ι → ℝ) :
    tropPolytope V = maxTropConvexHull (Set.range V) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨c, rfl⟩
    suffices ∀ (t : Finset κ) (ht : t.Nonempty),
        (fun i ↦ t.sup' ht (fun k ↦ c k + V k i)) ∈ maxTropConvexHull (Set.range V) from
      this Finset.univ Finset.univ_nonempty
    intro t ht
    induction ht using Finset.Nonempty.cons_induction with
    | singleton k =>
      have hk := subset_maxTropConvexHull (Set.range V) ⟨k, rfl⟩
      have heq : (fun i ↦ ({k} : Finset κ).sup' (Finset.singleton_nonempty k)
          (fun k' ↦ c k' + V k' i)) = tropSmul (c k) (V k) := by ext i; simp [tropSmul_apply]
      rw [heq]; exact (isMaxTropConvex_maxTropConvexHull (Set.range V)).tropSmul_mem hk (c k)
    | cons k t' hkt' ht' ih =>
      have hk := subset_maxTropConvexHull (Set.range V) ⟨k, rfl⟩
      have heq : (fun i ↦ (Finset.cons k t' hkt').sup' (Finset.cons_nonempty hkt')
          (fun k' ↦ c k' + V k' i)) =
          tropAdd (tropSmul (c k) (V k))
            (tropSmul 0 (fun i ↦ t'.sup' ht' (fun k' ↦ c k' + V k' i))) := by
        ext i; simp only [Finset.sup'_cons ht', tropAdd_apply, tropSmul_apply, zero_add]
      rw [heq]; exact isMaxTropConvex_maxTropConvexHull (Set.range V) hk ih (c k) 0
  · exact maxTropConvexHull_min (range_subset_tropPolytope V) (isMaxTropConvex_tropPolytope V)

end PolytopeDef

section CoeffDef

variable {ι κ : Type*} [Fintype ι] [Nonempty ι]

/-- The tropical projection coefficient `min_j (x j - V k j)` onto generator `V k`. -/
noncomputable def tropProjCoeff (V : κ → ι → ℝ) (x : ι → ℝ) (k : κ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j - V k j)

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropProjCoeff`. -/
theorem tropProjCoeff_def (V : κ → ι → ℝ) (x : ι → ℝ) (k : κ) :
    tropProjCoeff V x k = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j - V k j) := by
  rw [tropProjCoeff]

/-- Upper bound for `tropProjCoeff`: `tropProjCoeff V x k ≤ x j - V k j`. -/
theorem tropProjCoeff_le (V : κ → ι → ℝ) (x : ι → ℝ) (k : κ) (j : ι) :
    tropProjCoeff V x k ≤ x j - V k j :=
  Finset.inf'_le (fun j' ↦ x j' - V k j') (Finset.mem_univ j)

/-- Shift equivariance of `tropProjCoeff` under adding a constant vector. -/
@[simp]
theorem tropProjCoeff_add_const (V : κ → ι → ℝ) (x : ι → ℝ) (c : ℝ) (k : κ) :
    tropProjCoeff V (fun i ↦ x i + c) k = tropProjCoeff V x k + c := by
  have heq : (fun j ↦ (x j + c) - V k j) = fun j ↦ (x j - V k j) + c := funext fun j ↦ by ring
  rw [tropProjCoeff_def, tropProjCoeff_def, heq, inf'_add_const_mem]

/-- Monotonicity of `tropProjCoeff` in `x`. -/
theorem tropProjCoeff_mono (V : κ → ι → ℝ) {x y : ι → ℝ} (hxy : x ≤ y) (k : κ) :
    tropProjCoeff V x k ≤ tropProjCoeff V y k :=
  Finset.le_inf' _ _ fun j _ ↦ le_trans (tropProjCoeff_le V x k j) (sub_le_sub_right (hxy j) _)

end CoeffDef

section ProjReal

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- The optimal tropical projection of `x : ι → ℝ` onto `tropPolytope V`:
`(tropProj V x) i = max_k (tropProjCoeff V x k + V k i)`. -/
noncomputable def tropProj (V : κ → ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ tropProjCoeff V x k + V k i)

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropProj`. -/
theorem tropProj_def (V : κ → ι → ℝ) (x : ι → ℝ) :
    tropProj V x =
      fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ tropProjCoeff V x k + V k i) := by
  ext i; rfl

/-- Coordinatewise evaluation of `PaperLib.TropicalProjective.tropProj`. -/
@[simp, grind =]
theorem tropProj_apply (V : κ → ι → ℝ) (x : ι → ℝ) (i : ι) :
    tropProj V x i = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ tropProjCoeff V x k + V k i) :=
  by rw [tropProj_def]

/-- Coordinatewise domination `tropProj V x ≤ x`. -/
theorem tropProj_le (V : κ → ι → ℝ) (x : ι → ℝ) : tropProj V x ≤ x := fun i ↦
  Finset.sup'_le _ _ fun k _ ↦ by linarith [tropProjCoeff_le V x k i]

/-- Attainment of equality at some coordinate: `∃ i, tropProj V x i = x i`. -/
theorem exists_tropProj_eq (V : κ → ι → ℝ) (x : ι → ℝ) : ∃ i : ι, tropProj V x i = x i := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j ↦ x j - V k₀ j)
    Finset.univ_nonempty
  have hcoeff : tropProjCoeff V x k₀ = x j₀ - V k₀ j₀ :=
    le_antisymm (tropProjCoeff_le V x k₀ j₀) (Finset.le_inf' _ _ fun j hj ↦ hj₀ j hj)
  have hge : x j₀ ≤ tropProj V x j₀ := by
    rw [tropProj_apply]
    linarith [Finset.le_sup' (fun k ↦ tropProjCoeff V x k + V k j₀) (Finset.mem_univ k₀), hcoeff]
  exact ⟨j₀, le_antisymm (tropProj_le V x j₀) hge⟩

/-- The projection `tropProj V x` lies in `tropPolytope V`. -/
theorem tropProj_mem_tropPolytope (V : κ → ι → ℝ) (x : ι → ℝ) : tropProj V x ∈ tropPolytope V :=
  ⟨tropProjCoeff V x, rfl⟩

/-- Shift equivariance of `tropProj` under adding a constant vector. -/
@[simp]
theorem tropProj_add_const (V : κ → ι → ℝ) (x : ι → ℝ) (c : ℝ) :
    tropProj V (fun i ↦ x i + c) = fun i ↦ tropProj V x i + c := by
  ext i; simp only [tropProj_apply, tropProjCoeff_add_const]
  have heq : (fun k ↦ tropProjCoeff V x k + c + V k i) =
      fun k ↦ (tropProjCoeff V x k + V k i) + c := funext fun k ↦ by ring
  rw [heq, sup'_add_const_mem]

/-- Monotonicity of `tropProj` in `x`. -/
theorem tropProj_mono (V : κ → ι → ℝ) {x y : ι → ℝ} (hxy : x ≤ y) :
    tropProj V x ≤ tropProj V y := fun i ↦
  Finset.sup'_le _ _ fun k hk ↦ (add_le_add (tropProjCoeff_mono V hxy k) le_rfl).trans
    (Finset.le_sup' (fun k' ↦ tropProjCoeff V y k' + V k' i) hk)

/-- Optimality of `tropProj V x`: it minimizes `tropVecDist x ·` over `tropPolytope V`. -/
theorem tropVecDist_tropProj_le (V : κ → ι → ℝ) (x : ι → ℝ) :
    ∀ y ∈ tropPolytope V, tropVecDist x (tropProj V x) ≤ tropVecDist x y := by
  rintro y ⟨c, rfl⟩
  refine tropVecDist_le_of_le_of_exists_eq (tropProj_le V x) (exists_tropProj_eq V x) fun i ↦ ?_
  rw [← sup'_add_const_mem]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hck : c k + Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ x j - Finset.univ.sup' Finset.univ_nonempty (fun k' ↦ c k' + V k' j)) ≤
      tropProjCoeff V x k := Finset.le_inf' _ _ fun j hj ↦ by
    have hm := Finset.inf'_le (fun j' ↦
      x j' - Finset.univ.sup' Finset.univ_nonempty (fun k' ↦ c k' + V k' j')) hj
    linarith [Finset.le_sup' (fun k' ↦ c k' + V k' j) hk]
  exact (show c k + V k i + Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ x j - Finset.univ.sup' Finset.univ_nonempty (fun k' ↦ c k' + V k' j)) ≤
      tropProjCoeff V x k + V k i by linarith).trans
    (Finset.le_sup' (fun k' ↦ tropProjCoeff V x k' + V k' i) hk)

/-- Every point in `tropPolytope V` is a fixed point of `tropProj V`. -/
theorem tropProj_eq_self_of_mem (V : κ → ι → ℝ) {x : ι → ℝ} (hx : x ∈ tropPolytope V) :
    tropProj V x = x := by
  obtain ⟨c, rfl⟩ := hx
  apply le_antisymm (tropProj_le V _)
  intro i; refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hck : c k ≤ tropProjCoeff V (fun j ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun k' ↦ c k' + V k' j)) k := Finset.le_inf' _ _ fun j _ ↦ by
    linarith [Finset.le_sup' (fun k' ↦ c k' + V k' j) hk]
  exact (add_le_add hck le_rfl).trans (Finset.le_sup' (fun k' ↦ tropProjCoeff V _ k' + V k' i) hk)

/-- Idempotence of `tropProj V`. -/
@[simp]
theorem tropProj_idem (V : κ → ι → ℝ) (x : ι → ℝ) : tropProj V (tropProj V x) = tropProj V x :=
  tropProj_eq_self_of_mem V (tropProj_mem_tropPolytope V x)

/-- Non-expansiveness of `tropProj V` with respect to `tropVecDist`. -/
theorem tropVecDist_tropProj_nonExp (V : κ → ι → ℝ) (x y : ι → ℝ) :
    tropVecDist (tropProj V x) (tropProj V y) ≤ tropVecDist x y :=
  tropVecDist_map_le_of_mono_add_const (tropProj V) (fun _ _ h ↦ tropProj_mono V h)
    (tropProj_add_const V) x y

/-- Descended tropical projection `tropTorusProj V` on `TropicalProjectiveTorus ι`. -/
noncomputable def tropTorusProj (V : κ → ι → ℝ) (x : TropicalProjectiveTorus ι) :
    TropicalProjectiveTorus ι :=
  Quotient.liftOn' x.toQuot (fun v ↦ mk (tropProj V v)) fun a b hab ↦ by
    obtain ⟨c, hc⟩ := mem_constOneLine_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
    have hb : b = fun i ↦ a i + c := funext fun i ↦ by
      have hi := congrFun hc i; simp only [Pi.add_apply, Pi.neg_apply] at hi; linarith
    rw [hb, tropProj_add_const, mk_add_constOne]

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropTorusProj`. -/
theorem tropTorusProj_def (V : κ → ι → ℝ) (x : TropicalProjectiveTorus ι) :
    tropTorusProj V x = Quotient.liftOn' x.toQuot (fun v ↦ mk (tropProj V v)) (fun a b hab ↦ by
      obtain ⟨c, hc⟩ := mem_constOneLine_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
      have hb : b = fun i ↦ a i + c := funext fun i ↦ by
        have hi := congrFun hc i; simp only [Pi.add_apply, Pi.neg_apply] at hi; linarith
      rw [hb, tropProj_add_const, mk_add_constOne]) := by
  rw [tropTorusProj]

/-- Evaluation of `PaperLib.TropicalProjective.tropTorusProj` on `mk x`. -/
@[simp, grind =]
theorem tropTorusProj_mk (V : κ → ι → ℝ) (x : ι → ℝ) :
    tropTorusProj V (mk x) = mk (tropProj V x) := by
  rw [tropTorusProj_def, mk_def]; rfl

/-- Every point `tropTorusProj V x` lies in `mk '' tropPolytope V`. -/
theorem tropTorusProj_mem (V : κ → ι → ℝ) (x : TropicalProjectiveTorus ι) :
    tropTorusProj V x ∈ mk '' tropPolytope V :=
  x.induction_on fun v ↦ ⟨tropProj V v, tropProj_mem_tropPolytope V v, (tropTorusProj_mk V v).symm⟩

/-- Optimality of `tropTorusProj V x` in `TropicalProjectiveTorus ι`. -/
theorem tropDist_tropTorusProj_le (V : κ → ι → ℝ) (x : TropicalProjectiveTorus ι) :
    ∀ y ∈ mk '' tropPolytope V, tropDist x (tropTorusProj V x) ≤ tropDist x y := by
  refine x.induction_on fun x₀ y hy ↦ ?_; obtain ⟨y₀, hy₀, rfl⟩ := hy
  rw [tropTorusProj_mk, tropDist_mk, tropDist_mk]; exact tropVecDist_tropProj_le V x₀ y₀ hy₀

/-- Every point in `mk '' tropPolytope V` is a fixed point of `tropTorusProj V`. -/
theorem tropTorusProj_eq_self_of_mem (V : κ → ι → ℝ) {x : TropicalProjectiveTorus ι}
    (hx : x ∈ mk '' tropPolytope V) : tropTorusProj V x = x := by
  obtain ⟨x₀, hx₀, rfl⟩ := hx; rw [tropTorusProj_mk, tropProj_eq_self_of_mem V hx₀]

/-- Idempotence of `tropTorusProj V`. -/
@[simp]
theorem tropTorusProj_idem (V : κ → ι → ℝ) (x : TropicalProjectiveTorus ι) :
    tropTorusProj V (tropTorusProj V x) = tropTorusProj V x :=
  tropTorusProj_eq_self_of_mem V (tropTorusProj_mem V x)

/-- Non-expansiveness of `tropTorusProj V` with respect to `tropDist`. -/
theorem tropDist_tropTorusProj_nonExp (V : κ → ι → ℝ) (x y : TropicalProjectiveTorus ι) :
    tropDist (tropTorusProj V x) (tropTorusProj V y) ≤ tropDist x y :=
  x.induction_on fun u ↦ y.induction_on fun v ↦ by
    simpa [tropTorusProj_mk, tropDist_mk] using tropVecDist_tropProj_nonExp V u v

end ProjReal

end RealGenerators

section WithBotGenerators

section PolytopeWithBotDef

variable {ι κ : Type*} [Fintype κ] [Nonempty κ]

/-- The tropical polytope in `ι → ℝ` generated by extended vectors `V : κ → ι → WithBot ℝ`. -/
noncomputable def tropPolytopeWithBot (V : κ → ι → WithBot ℝ) : Set (ι → ℝ) :=
  {y | ∃ c : κ → WithBot ℝ,
    ∀ i : ι, (y i : WithBot ℝ) = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ c k + V k i)}

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropPolytopeWithBot`. -/
theorem tropPolytopeWithBot_def (V : κ → ι → WithBot ℝ) :
    tropPolytopeWithBot V = {y | ∃ c : κ → WithBot ℝ, ∀ i : ι,
      (y i : WithBot ℝ) = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ c k + V k i)} := by
  rw [tropPolytopeWithBot]

/-- Membership characterization for `PaperLib.TropicalProjective.tropPolytopeWithBot`. -/
@[grind =]
theorem mem_tropPolytopeWithBot_iff (V : κ → ι → WithBot ℝ) (y : ι → ℝ) :
    y ∈ tropPolytopeWithBot V ↔ ∃ c : κ → WithBot ℝ, ∀ i : ι,
      (y i : WithBot ℝ) = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ c k + V k i) := Iff.rfl

/-- Every extended tropical polytope `tropPolytopeWithBot V` is max-tropically convex. -/
theorem isMaxTropConvex_tropPolytopeWithBot (V : κ → ι → WithBot ℝ) :
    IsMaxTropConvex (tropPolytopeWithBot V) := by
  rintro x y ⟨c₁, hx⟩ ⟨c₂, hy⟩ a b
  refine ⟨fun k ↦ max ((a : WithBot ℝ) + c₁ k) ((b : WithBot ℝ) + c₂ k), fun i ↦ ?_⟩
  rw [tropAdd_apply, tropSmul_apply, tropSmul_apply, WithBot.coe_max, WithBot.coe_add,
    WithBot.coe_add, hx i, hy i, withBot_add_sup', withBot_add_sup']
  apply le_antisymm
  · refine max_le (Finset.sup'_le _ _ fun k hk ↦ ?_) (Finset.sup'_le _ _ fun k hk ↦ ?_)
    · exact (by rw [← add_assoc]; exact add_le_add (le_max_left _ _) le_rfl :
        (a : WithBot ℝ) + (c₁ k + V k i) ≤
          max ((a : WithBot ℝ) + c₁ k) ((b : WithBot ℝ) + c₂ k) + V k i).trans
        (Finset.le_sup' (fun k' ↦
          max ((a : WithBot ℝ) + c₁ k') ((b : WithBot ℝ) + c₂ k') + V k' i) hk)
    · exact (by rw [← add_assoc]; exact add_le_add (le_max_right _ _) le_rfl :
        (b : WithBot ℝ) + (c₂ k + V k i) ≤
          max ((a : WithBot ℝ) + c₁ k) ((b : WithBot ℝ) + c₂ k) + V k i).trans
        (Finset.le_sup' (fun k' ↦
          max ((a : WithBot ℝ) + c₁ k') ((b : WithBot ℝ) + c₂ k') + V k' i) hk)
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rw [← max_add_add_right]
    have h1 := Finset.le_sup' (fun k' ↦ (a : WithBot ℝ) + (c₁ k' + V k' i)) hk
    have h2 := Finset.le_sup' (fun k' ↦ (b : WithBot ℝ) + (c₂ k' + V k' i)) hk
    rw [← add_assoc] at h1 h2; exact max_le_max h1 h2

end PolytopeWithBotDef

section CoeffWithBot

variable {ι κ : Type*} [Fintype ι]

/-- The tropical projection coefficient of `x : ι → ℝ` onto an extended generator `V k` having
at least one finite entry `hrow k : ∃ j, V k j ≠ ⊥`. -/
noncomputable def tropProjCoeffWithBot (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (x : ι → ℝ) (k : κ) : ℝ := by
  classical
  exact (Finset.univ.filter (fun j ↦ V k j ≠ ⊥)).inf'
    (by obtain ⟨j, hj⟩ := hrow k; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    (fun j ↦ x j - (V k j).unbotD 0)

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropProjCoeffWithBot`. -/
theorem tropProjCoeffWithBot_def (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (x : ι → ℝ) (k : κ) :
    tropProjCoeffWithBot V hrow x k = by
      classical
      exact (Finset.univ.filter (fun j ↦ V k j ≠ ⊥)).inf'
        (by obtain ⟨j, hj⟩ := hrow k; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
        (fun j ↦ x j - (V k j).unbotD 0) := by
  rw [tropProjCoeffWithBot]

/-- Upper bound for `tropProjCoeffWithBot` at every finite coordinate `V k j ≠ ⊥`. -/
theorem tropProjCoeffWithBot_le (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (x : ι → ℝ) (k : κ) {j : ι} (hj : V k j ≠ ⊥) :
    tropProjCoeffWithBot V hrow x k ≤ x j - (V k j).unbotD 0 := by
  classical
  exact Finset.inf'_le (fun j' ↦ x j' - (V k j').unbotD 0)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Universal `WithBot ℝ` bound `(tropProjCoeffWithBot V hrow x k : WithBot ℝ) + V k j ≤ x j`. -/
theorem coe_tropProjCoeffWithBot_add_le (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (x : ι → ℝ) (k : κ) (j : ι) :
    (tropProjCoeffWithBot V hrow x k : WithBot ℝ) + V k j ≤ (x j : WithBot ℝ) := by
  by_cases hj : V k j = ⊥
  · simp [hj]
  · rw [← coe_unbotD_of_ne_bot hj, ← WithBot.coe_add, WithBot.coe_le_coe]
    linarith [tropProjCoeffWithBot_le V hrow x k hj]

/-- Shift equivariance of `tropProjCoeffWithBot` under adding a constant vector. -/
@[simp]
theorem tropProjCoeffWithBot_add_const (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (x : ι → ℝ) (c : ℝ) (k : κ) :
    tropProjCoeffWithBot V hrow (fun i ↦ x i + c) k = tropProjCoeffWithBot V hrow x k + c := by
  classical
  have heq : (fun j ↦ (x j + c) - (V k j).unbotD 0) = fun j ↦ (x j - (V k j).unbotD 0) + c :=
    funext fun j ↦ by ring
  rw [tropProjCoeffWithBot_def, tropProjCoeffWithBot_def, heq, inf'_add_const_mem]

/-- Monotonicity of `tropProjCoeffWithBot` in `x`. -/
theorem tropProjCoeffWithBot_mono (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    {x y : ι → ℝ} (hxy : x ≤ y) (k : κ) :
    tropProjCoeffWithBot V hrow x k ≤ tropProjCoeffWithBot V hrow y k := by
  classical
  refine Finset.le_inf' _ _ fun j hj ↦ ?_
  exact (tropProjCoeffWithBot_le V hrow x k (Finset.mem_filter.mp hj).2).trans
    (sub_le_sub_right (hxy j) _)

end CoeffWithBot

section ProjWithBot

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The optimal tropical projection of `x : ι → ℝ` onto `tropPolytopeWithBot V`, under row
non-degeneracy (`hrow`) and column non-degeneracy (`hcol`). -/
noncomputable def tropProjWithBot (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : ι → ℝ) : ι → ℝ := by
  classical
  exact fun i ↦ (Finset.univ.filter (fun k ↦ V k i ≠ ⊥)).sup'
    (by obtain ⟨k, hk⟩ := hcol i; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
    (fun k ↦ tropProjCoeffWithBot V hrow x k + (V k i).unbotD 0)

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropProjWithBot`. -/
theorem tropProjWithBot_def (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : ι → ℝ) :
    tropProjWithBot V hrow hcol x = by
      classical
      exact fun i ↦ (Finset.univ.filter (fun k ↦ V k i ≠ ⊥)).sup'
        (by obtain ⟨k, hk⟩ := hcol i; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
        (fun k ↦ tropProjCoeffWithBot V hrow x k + (V k i).unbotD 0) := by
  ext i; rfl

/-- Coordinatewise evaluation of `PaperLib.TropicalProjective.tropProjWithBot`. -/
@[simp, grind =]
theorem tropProjWithBot_apply (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : ι → ℝ) (i : ι) :
    tropProjWithBot V hrow hcol x i = by
      classical
      exact (Finset.univ.filter (fun k ↦ V k i ≠ ⊥)).sup'
        (by obtain ⟨k, hk⟩ := hcol i; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
        (fun k ↦ tropProjCoeffWithBot V hrow x k + (V k i).unbotD 0) := by
  rw [tropProjWithBot_def]

/-- Coordinatewise domination `tropProjWithBot V hrow hcol x ≤ x`. -/
theorem tropProjWithBot_le (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : ι → ℝ) : tropProjWithBot V hrow hcol x ≤ x := by
  classical
  intro i; rw [tropProjWithBot_apply]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  linarith [tropProjCoeffWithBot_le V hrow x k (Finset.mem_filter.mp hk).2]

/-- Shift equivariance of `tropProjWithBot` under adding a constant vector. -/
@[simp]
theorem tropProjWithBot_add_const (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : ι → ℝ) (c : ℝ) :
    tropProjWithBot V hrow hcol (fun i ↦ x i + c) =
      fun i ↦ tropProjWithBot V hrow hcol x i + c := by
  classical
  ext i; simp only [tropProjWithBot_apply, tropProjCoeffWithBot_add_const]
  have heq : (fun k ↦ tropProjCoeffWithBot V hrow x k + c + (V k i).unbotD 0) =
      fun k ↦ (tropProjCoeffWithBot V hrow x k + (V k i).unbotD 0) + c := funext fun k ↦ by ring
  rw [heq, sup'_add_const_mem]

/-- Monotonicity of `tropProjWithBot` in `x`. -/
theorem tropProjWithBot_mono (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) {x y : ι → ℝ} (hxy : x ≤ y) :
    tropProjWithBot V hrow hcol x ≤ tropProjWithBot V hrow hcol y := by
  classical
  intro i; rw [tropProjWithBot_apply, tropProjWithBot_apply]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  exact (add_le_add (tropProjCoeffWithBot_mono V hrow hxy k) le_rfl).trans
    (Finset.le_sup' (fun k' ↦ tropProjCoeffWithBot V hrow y k' + (V k' i).unbotD 0) hk)

/-- For `{⊥, 0}`-valued generators, `tropProjWithBot` reduces to the single-linkage formula
`max_{k : V k i = 0} min_{j : V k j = 0} x j`. -/
theorem tropProjWithBot_of_bot_or_zero (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (hV : ∀ k j, V k j = ⊥ ∨ V k j = 0) (x : ι → ℝ) (i : ι) :
    tropProjWithBot V hrow hcol x i = by
      classical
      exact (Finset.univ.filter (fun k ↦ V k i = 0)).sup'
        (by
          obtain ⟨k, hk⟩ := hcol i
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, (hV k i).resolve_left hk⟩⟩)
        (fun k ↦ (Finset.univ.filter (fun j ↦ V k j = 0)).inf'
          (by
            obtain ⟨j, hj⟩ := hrow k
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hV k j).resolve_left hj⟩⟩) x) := by
  classical
  let g : κ → ℝ := fun k ↦ (Finset.univ.filter (fun j ↦ V k j = 0)).inf'
    (by
      obtain ⟨j, hj⟩ := hrow k
      have hmem : j ∈ Finset.univ.filter (fun j' ↦ V k j' = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hV k j).resolve_left hj⟩
      exact ⟨j, hmem⟩) x
  have hcoeff_eq : ∀ k, tropProjCoeffWithBot V hrow x k = g k := fun k ↦ le_antisymm
    (Finset.le_inf' _ _ fun j hj ↦ by
      have hj0 : V k j = 0 := (Finset.mem_filter.mp hj).2
      have hle := tropProjCoeffWithBot_le V hrow x k (by rw [hj0]; exact WithBot.zero_ne_bot)
      rwa [hj0, ← WithBot.coe_zero, WithBot.unbotD_coe, sub_zero] at hle)
    (by
      rw [tropProjCoeffWithBot_def]
      refine Finset.le_inf' _ _ fun j hj ↦ ?_
      have hj0 : V k j = 0 := (hV k j).resolve_left (Finset.mem_filter.mp hj).2
      have hmem : j ∈ Finset.univ.filter (fun j' ↦ V k j' = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
      rw [hj0, ← WithBot.coe_zero, WithBot.unbotD_coe, sub_zero]
      exact Finset.inf'_le x hmem)
  rw [tropProjWithBot_apply]; apply le_antisymm
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk0 : V k i = 0 := (hV k i).resolve_left (Finset.mem_filter.mp hk).2
    have hmem : k ∈ Finset.univ.filter (fun k' ↦ V k' i = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩
    calc tropProjCoeffWithBot V hrow x k + (V k i).unbotD 0
        = g k := by rw [hcoeff_eq k, hk0, ← WithBot.coe_zero, WithBot.unbotD_coe, add_zero]
      _ ≤ (Finset.univ.filter (fun k' ↦ V k' i = 0)).sup' _ g := Finset.le_sup' g hmem
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk0 : V k i = 0 := (Finset.mem_filter.mp hk).2
    have hmem : k ∈ Finset.univ.filter (fun k' ↦ V k' i ≠ ⊥) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rw [hk0]; exact WithBot.zero_ne_bot⟩
    have hsup := Finset.le_sup' (fun k' ↦ tropProjCoeffWithBot V hrow x k' + (V k' i).unbotD 0) hmem
    have heq : tropProjCoeffWithBot V hrow x k + (V k i).unbotD 0 = g k := by
      rw [hcoeff_eq k, hk0, ← WithBot.coe_zero, WithBot.unbotD_coe, add_zero]
    rw [heq] at hsup; exact hsup

/-- For `{⊥, 0}`-valued generators, `tropProjWithBot` fixes `0`. -/
theorem tropProjWithBot_zero (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (hV : ∀ k j, V k j = ⊥ ∨ V k j = 0) :
    tropProjWithBot V hrow hcol 0 = 0 := by
  classical
  apply le_antisymm (tropProjWithBot_le V hrow hcol 0)
  intro i
  obtain ⟨k₀, hk₀⟩ := hcol i
  have hk₀_zero : V k₀ i = 0 := (hV k₀ i).resolve_left hk₀
  have hcoeff : tropProjCoeffWithBot V hrow 0 k₀ = 0 := by
    rw [tropProjCoeffWithBot_def]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun j hj ↦ ?_)
    · obtain ⟨j₀, hj₀⟩ := hrow k₀
      have hmem : j₀ ∈ Finset.univ.filter (fun j ↦ V k₀ j ≠ ⊥) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
      have hj₀_zero : V k₀ j₀ = 0 := (hV k₀ j₀).resolve_left hj₀
      have hle := Finset.inf'_le (fun j ↦ (0 : ι → ℝ) j - (V k₀ j).unbotD 0) hmem
      simpa [hj₀_zero, ← WithBot.coe_zero] using hle
    · have hj_zero : V k₀ j = 0 := (hV k₀ j).resolve_left (Finset.mem_filter.mp hj).2
      simp [hj_zero, ← WithBot.coe_zero]
  rw [tropProjWithBot_apply]
  have hmem : k₀ ∈ Finset.univ.filter (fun k ↦ V k i ≠ ⊥) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩
  have hle := Finset.le_sup' (fun k ↦ tropProjCoeffWithBot V hrow 0 k + (V k i).unbotD 0) hmem
  simpa [hcoeff, hk₀_zero, ← WithBot.coe_zero] using hle

/-- Descended tropical projection `tropTorusProjWithBot` on `TropicalProjectiveTorus ι`. -/
noncomputable def tropTorusProjWithBot (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : TropicalProjectiveTorus ι) :
    TropicalProjectiveTorus ι :=
  Quotient.liftOn' x.toQuot (fun v ↦ mk (tropProjWithBot V hrow hcol v)) fun a b hab ↦ by
    obtain ⟨c, hc⟩ := mem_constOneLine_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
    have hb : b = fun i ↦ a i + c := funext fun i ↦ by
      have hi := congrFun hc i; simp only [Pi.add_apply, Pi.neg_apply] at hi; linarith
    rw [hb, tropProjWithBot_add_const, mk_add_constOne]

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropTorusProjWithBot`. -/
theorem tropTorusProjWithBot_def (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : TropicalProjectiveTorus ι) :
    tropTorusProjWithBot V hrow hcol x =
      Quotient.liftOn' x.toQuot (fun v ↦ mk (tropProjWithBot V hrow hcol v)) (fun a b hab ↦ by
        obtain ⟨c, hc⟩ := mem_constOneLine_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
        have hb : b = fun i ↦ a i + c := funext fun i ↦ by
          have hi := congrFun hc i; simp only [Pi.add_apply, Pi.neg_apply] at hi; linarith
        rw [hb, tropProjWithBot_add_const, mk_add_constOne]) := by
  rw [tropTorusProjWithBot]

/-- Evaluation of `PaperLib.TropicalProjective.tropTorusProjWithBot` on `mk x`. -/
@[simp, grind =]
theorem tropTorusProjWithBot_mk (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : ι → ℝ) :
    tropTorusProjWithBot V hrow hcol (mk x) = mk (tropProjWithBot V hrow hcol x) := by
  rw [tropTorusProjWithBot_def, mk_def]; rfl

section WithBotNonemptyIota

variable [Nonempty ι]

/-- Non-expansiveness of `tropProjWithBot V hrow hcol` with respect to `tropVecDist`. -/
theorem tropVecDist_tropProjWithBot_nonExp (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x y : ι → ℝ) :
    tropVecDist (tropProjWithBot V hrow hcol x) (tropProjWithBot V hrow hcol y) ≤
      tropVecDist x y :=
  tropVecDist_map_le_of_mono_add_const (tropProjWithBot V hrow hcol)
    (fun _ _ h ↦ tropProjWithBot_mono V hrow hcol h)
    (tropProjWithBot_add_const V hrow hcol) x y

/-- Non-expansiveness of `tropTorusProjWithBot V hrow hcol` with respect to `tropDist`. -/
theorem tropDist_tropTorusProjWithBot_nonExp (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x y : TropicalProjectiveTorus ι) :
    tropDist (tropTorusProjWithBot V hrow hcol x) (tropTorusProjWithBot V hrow hcol y) ≤
      tropDist x y :=
  x.induction_on fun u ↦ y.induction_on fun v ↦ by
    simpa [tropTorusProjWithBot_mk, tropDist_mk] using
      tropVecDist_tropProjWithBot_nonExp V hrow hcol u v

end WithBotNonemptyIota

section WithBotNonemptyKappa

variable [Nonempty κ]

/-- In `WithBot ℝ`, `tropProjWithBot V hrow hcol x i` equals the full `Finset.univ.sup'` over all
generators `k : κ`. -/
theorem coe_tropProjWithBot_apply (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : ι → ℝ) (i : ι) :
    (tropProjWithBot V hrow hcol x i : WithBot ℝ) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ (tropProjCoeffWithBot V hrow x k : WithBot ℝ) + V k i) := by
  classical
  rw [tropProjWithBot_apply]
  let g : κ → ℝ := fun k ↦ tropProjCoeffWithBot V hrow x k + (V k i).unbotD 0
  have hne : (Finset.univ.filter (fun k ↦ V k i ≠ ⊥)).Nonempty := by
    obtain ⟨k, hk⟩ := hcol i; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  apply le_antisymm
  · obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun k ↦ V k i ≠ ⊥)) g hne
    have hsup_eq : (Finset.univ.filter (fun k ↦ V k i ≠ ⊥)).sup' hne g = g k₀ :=
      le_antisymm (Finset.sup'_le _ _ hk₀_max) (Finset.le_sup' g hk₀_mem)
    rw [hsup_eq]; dsimp only [g]
    rw [WithBot.coe_add, coe_unbotD_of_ne_bot (Finset.mem_filter.mp hk₀_mem).2]
    exact Finset.le_sup' (fun k ↦ (tropProjCoeffWithBot V hrow x k : WithBot ℝ) + V k i)
      (Finset.mem_univ k₀)
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    by_cases hk : V k i = ⊥
    · simp [hk]
    · rw [← coe_unbotD_of_ne_bot hk, ← WithBot.coe_add, WithBot.coe_le_coe]
      have hmem : k ∈ Finset.univ.filter (fun k' ↦ V k' i ≠ ⊥) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      exact Finset.le_sup' g hmem

/-- The projection `tropProjWithBot V hrow hcol x` lies in `tropPolytopeWithBot V`. -/
theorem tropProjWithBot_mem_tropPolytopeWithBot (V : κ → ι → WithBot ℝ)
    (hrow : ∀ k, ∃ j, V k j ≠ ⊥) (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : ι → ℝ) :
    tropProjWithBot V hrow hcol x ∈ tropPolytopeWithBot V :=
  ⟨fun k ↦ (tropProjCoeffWithBot V hrow x k : WithBot ℝ),
    fun i ↦ coe_tropProjWithBot_apply V hrow hcol x i⟩

/-- Attainment of equality at some coordinate: `∃ i, tropProjWithBot V hrow hcol x i = x i`. -/
theorem exists_tropProjWithBot_eq (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : ι → ℝ) :
    ∃ i : ι, tropProjWithBot V hrow hcol x i = x i := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun j ↦ V k₀ j ≠ ⊥)) (fun j ↦ x j - (V k₀ j).unbotD 0)
    (by obtain ⟨j, hj⟩ := hrow k₀; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  have hj₀_ne : V k₀ j₀ ≠ ⊥ := (Finset.mem_filter.mp hj₀_mem).2
  have hcoeff : tropProjCoeffWithBot V hrow x k₀ = x j₀ - (V k₀ j₀).unbotD 0 :=
    le_antisymm (tropProjCoeffWithBot_le V hrow x k₀ hj₀_ne) (Finset.le_inf' _ _ hj₀_min)
  have hge : x j₀ ≤ tropProjWithBot V hrow hcol x j₀ := by
    rw [tropProjWithBot_apply]
    have hmem : k₀ ∈ Finset.univ.filter (fun k ↦ V k j₀ ≠ ⊥) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hj₀_ne⟩
    have hsup := Finset.le_sup' (fun k ↦ tropProjCoeffWithBot V hrow x k + (V k j₀).unbotD 0) hmem
    linarith [hcoeff]
  exact ⟨j₀, le_antisymm (tropProjWithBot_le V hrow hcol x j₀) hge⟩

private lemma coeff_le_tropProjCoeffWithBot_of_sup'_le {V : κ → ι → WithBot ℝ}
    (hrow : ∀ k, ∃ j, V k j ≠ ⊥) {x y : ι → ℝ} {c : κ → WithBot ℝ}
    (hy : ∀ i, (y i : WithBot ℝ) = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ c k + V k i))
    {m : ℝ} (hm : ∀ j, y j + m ≤ x j) (k : κ) :
    c k + (m : WithBot ℝ) ≤ (tropProjCoeffWithBot V hrow x k : WithBot ℝ) := by
  cases hck : c k with
  | bot => simp
  | coe r =>
    classical
    rw [← WithBot.coe_add, WithBot.coe_le_coe, tropProjCoeffWithBot_def]
    refine Finset.le_inf' _ _ fun j hj ↦ ?_
    have hj_ne : V k j ≠ ⊥ := (Finset.mem_filter.mp hj).2
    have hsup : (r : WithBot ℝ) + V k j ≤ (y j : WithBot ℝ) := by
      rw [hy j, ← hck]; exact Finset.le_sup' (fun k' ↦ c k' + V k' j) (Finset.mem_univ k)
    rw [← coe_unbotD_of_ne_bot hj_ne, ← WithBot.coe_add, WithBot.coe_le_coe] at hsup
    linarith [hm j]

/-- Every point in `tropPolytopeWithBot V` is a fixed point of `tropProjWithBot V hrow hcol`. -/
theorem tropProjWithBot_eq_self_of_mem (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) {x : ι → ℝ} (hx : x ∈ tropPolytopeWithBot V) :
    tropProjWithBot V hrow hcol x = x := by
  obtain ⟨c, hx⟩ := hx
  apply le_antisymm (tropProjWithBot_le V hrow hcol x); intro i
  rw [← WithBot.coe_le_coe, hx i, coe_tropProjWithBot_apply]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hck := coeff_le_tropProjCoeffWithBot_of_sup'_le hrow hx (m := 0) (fun j ↦ by linarith) k
  rw [WithBot.coe_zero, add_zero] at hck
  exact (add_le_add hck le_rfl).trans
    (Finset.le_sup' (fun k' ↦ (tropProjCoeffWithBot V hrow x k' : WithBot ℝ) + V k' i) hk)

/-- Idempotence of `tropProjWithBot V hrow hcol`. -/
@[simp]
theorem tropProjWithBot_idem (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : ι → ℝ) :
    tropProjWithBot V hrow hcol (tropProjWithBot V hrow hcol x) =
      tropProjWithBot V hrow hcol x :=
  tropProjWithBot_eq_self_of_mem V hrow hcol (tropProjWithBot_mem_tropPolytopeWithBot V hrow hcol x)

variable [Nonempty ι]

/-- Optimality of `tropProjWithBot V hrow hcol x`: it minimizes `tropVecDist x ·` over
`tropPolytopeWithBot V`. -/
theorem tropVecDist_tropProjWithBot_le (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : ι → ℝ) :
    ∀ y ∈ tropPolytopeWithBot V,
      tropVecDist x (tropProjWithBot V hrow hcol x) ≤ tropVecDist x y := by
  rintro y ⟨c, hy⟩
  refine tropVecDist_le_of_le_of_exists_eq (tropProjWithBot_le V hrow hcol x)
    (exists_tropProjWithBot_eq V hrow hcol x) fun i ↦ ?_
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j - y j)
  have hm : ∀ j, y j + m ≤ x j := fun j ↦ by
    have hj := Finset.inf'_le (fun j' ↦ x j' - y j') (Finset.mem_univ j)
    change m ≤ x j - y j at hj; linarith
  change y i + m ≤ tropProjWithBot V hrow hcol x i
  rw [← WithBot.coe_le_coe, WithBot.coe_add, hy i, withBot_sup'_add, coe_tropProjWithBot_apply]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hck := coeff_le_tropProjCoeffWithBot_of_sup'_le hrow hy hm k
  have hle : (c k + (m : WithBot ℝ)) + V k i ≤
      (tropProjCoeffWithBot V hrow x k : WithBot ℝ) + V k i := add_le_add hck le_rfl
  rw [add_right_comm]
  exact hle.trans
    (Finset.le_sup' (fun k' ↦ (tropProjCoeffWithBot V hrow x k' : WithBot ℝ) + V k' i) hk)

/-- Optimality of `tropTorusProjWithBot V hrow hcol x` in `TropicalProjectiveTorus ι`. -/
theorem tropDist_tropTorusProjWithBot_le (V : κ → ι → WithBot ℝ) (hrow : ∀ k, ∃ j, V k j ≠ ⊥)
    (hcol : ∀ j, ∃ k, V k j ≠ ⊥) (x : TropicalProjectiveTorus ι) :
    ∀ y ∈ mk '' tropPolytopeWithBot V,
      tropDist x (tropTorusProjWithBot V hrow hcol x) ≤ tropDist x y := by
  refine x.induction_on fun x₀ y hy ↦ ?_; obtain ⟨y₀, hy₀, rfl⟩ := hy
  rw [tropTorusProjWithBot_mk, tropDist_mk, tropDist_mk]
  exact tropVecDist_tropProjWithBot_le V hrow hcol x₀ y₀ hy₀

end WithBotNonemptyKappa

end ProjWithBot

end WithBotGenerators

end TropicalPolytopesAndProjections

section FermatWeber

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Submodularity of the tropical projective distance with respect to coordinatewise `max` and
`min`: `d_tr(x ⊕ y, u) + d_tr(x ⊕_min y, u) ≤ d_tr(x, u) + d_tr(y, u)`. -/
theorem tropVecDist_tropAdd_add_minTropAdd_le (x y u : ι → ℝ) :
    tropVecDist (tropAdd x y) u + tropVecDist (minTropAdd x y) u ≤
      tropVecDist x u + tropVecDist y u := by
  let f : ι → ℝ := fun i ↦ x i - u i
  let g : ι → ℝ := fun i ↦ y i - u i
  let Mf : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  let mf : ℝ := Finset.univ.inf' Finset.univ_nonempty f
  let Mg : ℝ := Finset.univ.sup' Finset.univ_nonempty g
  let mg : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  have hmax_fn : (fun i ↦ tropAdd x y i - u i) = fun i ↦ max (f i) (g i) :=
    funext fun i ↦ by rw [tropAdd_apply]; rcases le_total (x i) (y i) with h | h <;> simp [f, g, h]
  have hmin_fn : (fun i ↦ minTropAdd x y i - u i) = fun i ↦ min (f i) (g i) :=
    funext fun i ↦ by
      rw [minTropAdd_apply]; rcases le_total (x i) (y i) with h | h <;> simp [f, g, h]
  have hsup_max : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (f i) (g i)) ≤ max Mf Mg :=
    Finset.sup'_le _ _ fun i hi ↦ max_le_max (Finset.le_sup' f hi) (Finset.le_sup' g hi)
  have hsup_min : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ min (f i) (g i)) ≤ min Mf Mg :=
    Finset.sup'_le _ _ fun i hi ↦ min_le_min (Finset.le_sup' f hi) (Finset.le_sup' g hi)
  have hinf_max : max mf mg ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ max (f i) (g i)) :=
    Finset.le_inf' _ _ fun i hi ↦ max_le_max (Finset.inf'_le f hi) (Finset.inf'_le g hi)
  have hinf_min : min mf mg ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (f i) (g i)) :=
    Finset.le_inf' _ _ fun i hi ↦ min_le_min (Finset.inf'_le f hi) (Finset.inf'_le g hi)
  have hM := max_add_min Mf Mg; have hm := max_add_min mf mg
  rw [tropVecDist_def, tropVecDist_def, tropVecDist_def, tropVecDist_def, hmax_fn, hmin_fn]
  linarith

/-- Classical convexity of the left distance functional `x ↦ tropVecDist x u` on `ι → ℝ`. -/
theorem convexOn_tropVecDist_left (u : ι → ℝ) : ConvexOn ℝ Set.univ (fun x ↦ tropVecDist x u) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcoord : ∀ i : ι, (a • x + b • y) i - u i = a * (x i - u i) + b * (y i - u i) := fun i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (u i) * hab
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (a • x + b • y) i - u i) ≤
      a * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - u i) +
        b * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i - u i) :=
    Finset.sup'_le _ _ fun i hi ↦ by
      rw [hcoord i]
      exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ x j - u j) hi) ha)
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ y j - u j) hi) hb)
  have hinf : a * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - u i) +
      b * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y i - u i) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (a • x + b • y) i - u i) :=
    Finset.le_inf' _ _ fun i hi ↦ by
      rw [hcoord i]
      exact add_le_add (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ x j - u j) hi) ha)
        (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ y j - u j) hi) hb)
  simp only [smul_eq_mul]; rw [tropVecDist_def, tropVecDist_def, tropVecDist_def]; linarith

/-- Continuity of `x ↦ tropVecDist x u` on `ι → ℝ`. -/
theorem continuous_tropVecDist_left (u : ι → ℝ) : Continuous (fun x ↦ tropVecDist x u) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / 2, half_pos hε, fun {y} hy ↦ ?_⟩
  have hdist_le : tropVecDist y x ≤ 2 * dist y x := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i - x i) ≤ dist y x :=
      Finset.sup'_le _ _ fun i _ ↦ (le_abs_self _).trans
        ((Real.dist_eq (y i) (x i)).symm.le.trans (dist_le_pi_dist y x i))
    have hinf : -(dist y x) ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y i - x i) :=
      Finset.le_inf' _ _ fun i _ ↦ by
        linarith [neg_abs_le (y i - x i),
          (Real.dist_eq (y i) (x i)).symm.le.trans (dist_le_pi_dist y x i)]
    rw [tropVecDist_def]; linarith
  have htri1 : tropVecDist y u - tropVecDist x u ≤ tropVecDist y x := by
    linarith [tropVecDist_triangle y x u]
  have htri2 : tropVecDist x u - tropVecDist y u ≤ tropVecDist y x := by
    linarith [tropVecDist_triangle x y u, tropVecDist_comm x y]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- The tropical Fermat–Weber objective `x ↦ ∑ k, tropVecDist x (u k)` for a finite sample
`u : κ → ι → ℝ`. -/
noncomputable def fermatWeberObj {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : κ, tropVecDist x (u i)

/-- Definitional unfolding of `PaperLib.TropicalProjective.fermatWeberObj`. -/
theorem fermatWeberObj_def {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) (x : ι → ℝ) :
    fermatWeberObj u x = ∑ i : κ, tropVecDist x (u i) := by
  rw [fermatWeberObj]

/-- Constant-shift invariance of `PaperLib.TropicalProjective.fermatWeberObj`. -/
@[simp]
theorem fermatWeberObj_add_const {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) (x : ι → ℝ) (c : ℝ) :
    fermatWeberObj u (fun i ↦ x i + c) = fermatWeberObj u x := by
  simp [fermatWeberObj_def]

/-- Tropical scalar multiplication invariance of `PaperLib.TropicalProjective.fermatWeberObj`. -/
@[simp]
theorem fermatWeberObj_tropSmul {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) (a : ℝ) (x : ι → ℝ) :
    fermatWeberObj u (tropSmul a x) = fermatWeberObj u x := by
  have heq : tropSmul a x = fun i ↦ x i + a := funext fun i ↦ by rw [tropSmul_apply, add_comm]
  rw [heq, fermatWeberObj_add_const]

/-- Classical convexity of `fermatWeberObj u` on `ι → ℝ`. -/
theorem convexOn_fermatWeberObj {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) :
    ConvexOn ℝ Set.univ (fermatWeberObj u) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [fermatWeberObj_def, smul_eq_mul, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ by
    simpa only [smul_eq_mul] using
      (convexOn_tropVecDist_left (u k)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-- Continuity of `fermatWeberObj u` on `ι → ℝ`. -/
theorem continuous_fermatWeberObj {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) :
    Continuous (fermatWeberObj u) := by
  have heq : fermatWeberObj u = fun x ↦ ∑ i : κ, tropVecDist x (u i) := rfl
  rw [heq]; exact continuous_finsetSum Finset.univ fun k _ ↦ continuous_tropVecDist_left (u k)

/-- The tropical Fermat–Weber set of global minimizers of `fermatWeberObj u` in `ι → ℝ`. -/
def fermatWeberSet {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ y, fermatWeberObj u x ≤ fermatWeberObj u y}

/-- Definitional unfolding of `PaperLib.TropicalProjective.fermatWeberSet`. -/
theorem fermatWeberSet_def {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) :
    fermatWeberSet u = {x | ∀ y, fermatWeberObj u x ≤ fermatWeberObj u y} := by
  rw [fermatWeberSet]

/-- Membership characterization for `PaperLib.TropicalProjective.fermatWeberSet`. -/
@[grind =]
theorem mem_fermatWeberSet_iff {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) (x : ι → ℝ) :
    x ∈ fermatWeberSet u ↔ ∀ y, fermatWeberObj u x ≤ fermatWeberObj u y := Iff.rfl

/-- Nonemptiness of the tropical Fermat–Weber set `fermatWeberSet u` for any finite sample `u`. -/
theorem fermatWeberSet_nonempty {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) :
    (fermatWeberSet u).Nonempty := by
  rcases isEmpty_or_nonempty κ with hEmpty | hNe
  · exact ⟨0, fun y ↦ by simp [fermatWeberObj_def]⟩
  · obtain ⟨k₀⟩ := hNe; obtain ⟨i₀⟩ := ‹Nonempty ι›
    let R : ℝ := 2 * fermatWeberObj u 0
    let B : Set (ι → ℝ) := {x | x i₀ = 0 ∧ ∀ i, |x i| ≤ R}
    have h0_nonneg : 0 ≤ fermatWeberObj u 0 :=
      Finset.sum_nonneg fun k _ ↦ tropVecDist_nonneg 0 (u k)
    have h0B : (0 : ι → ℝ) ∈ B := ⟨rfl, fun i ↦ by simpa [R] using h0_nonneg⟩
    have hB_compact : IsCompact B := by
      have hbox : IsCompact (Set.pi Set.univ fun _ : ι ↦ Set.Icc (-R) R) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hclosed : IsClosed {x : ι → ℝ | x i₀ = 0} :=
        isClosed_eq (continuous_apply i₀) continuous_const
      have heq : B = (Set.pi Set.univ fun _ : ι ↦ Set.Icc (-R) R) ∩ {x : ι → ℝ | x i₀ = 0} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
          Set.mem_ofPred_eq, B, abs_le]; tauto
      rw [heq]; exact hbox.inter_right hclosed
    obtain ⟨x_min, _, hx_min⟩ :=
      hB_compact.exists_isMinOn ⟨0, h0B⟩ (continuous_fermatWeberObj u).continuousOn
    refine ⟨x_min, fun y ↦ ?_⟩
    let y' : ι → ℝ := fun i ↦ y i - y i₀
    have hobj_y : fermatWeberObj u y' = fermatWeberObj u y := by
      have heq : y' = fun i ↦ y i + (-y i₀) := funext fun i ↦ sub_eq_add_neg _ _
      rw [heq, fermatWeberObj_add_const]
    rw [← hobj_y]
    by_cases hy' : fermatWeberObj u y' ≤ fermatWeberObj u 0
    · refine hx_min ⟨sub_self (y i₀), fun i ↦ ?_⟩
      have hterm : tropVecDist y' (u k₀) ≤ fermatWeberObj u y' :=
        Finset.single_le_sum (fun k _ ↦ tropVecDist_nonneg y' (u k)) (Finset.mem_univ k₀)
      have hterm0 : tropVecDist 0 (u k₀) ≤ fermatWeberObj u 0 :=
        Finset.single_le_sum (fun k _ ↦ tropVecDist_nonneg 0 (u k)) (Finset.mem_univ k₀)
      have h1 : |(y' i - u k₀ i) - (y' i₀ - u k₀ i₀)| ≤ tropVecDist y' (u k₀) := by
        rw [tropVecDist_eq_sup'_abs_sub]
        exact Finset.le_sup' (fun p : ι × ι ↦ |(y' p.1 - u k₀ p.1) - (y' p.2 - u k₀ p.2)|)
          (Finset.mem_univ (i, i₀))
      have h2 : |u k₀ i - u k₀ i₀| ≤ tropVecDist 0 (u k₀) := by
        rw [tropVecDist_eq_sup'_abs_sub]
        have hle := Finset.le_sup'
          (fun p : ι × ι ↦ |((0 : ι → ℝ) p.1 - u k₀ p.1) - ((0 : ι → ℝ) p.2 - u k₀ p.2)|)
          (Finset.mem_univ (i₀, i))
        have heq2 : |u k₀ i - u k₀ i₀| =
            |((0 : ι → ℝ) i₀ - u k₀ i₀) - ((0 : ι → ℝ) i - u k₀ i)| := by
          simp only [Pi.zero_apply, zero_sub, neg_sub_neg, abs_sub_comm]
        exact heq2.le.trans hle
      have hid : y' i = ((y' i - u k₀ i) - (y' i₀ - u k₀ i₀)) + (u k₀ i - u k₀ i₀) := by
        have hy'0 : y' i₀ = 0 := sub_self (y i₀); rw [hy'0]; ring
      linarith [(congrArg abs hid).trans_le (abs_add_le _ _)]
    · exact (hx_min h0B).trans (le_of_not_ge hy')

/-- The tropical Fermat–Weber set `fermatWeberSet u` is classically convex. -/
theorem convex_fermatWeberSet {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) :
    Convex ℝ (fermatWeberSet u) := by
  intro x hx y hy a b ha hb hab z
  have hconv := (convexOn_fermatWeberObj u).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  calc fermatWeberObj u (a • x + b • y)
      ≤ a * fermatWeberObj u x + b * fermatWeberObj u y := hconv
    _ ≤ a * fermatWeberObj u z + b * fermatWeberObj u z :=
        add_le_add (mul_le_mul_of_nonneg_left (hx z) ha) (mul_le_mul_of_nonneg_left (hy z) hb)
    _ = (a + b) * fermatWeberObj u z := by ring
    _ = fermatWeberObj u z := by rw [hab, one_mul]

private lemma fermatWeberObj_tropAdd_add_minTropAdd_le {κ : Type*} [Fintype κ]
    (u : κ → ι → ℝ) (x y : ι → ℝ) :
    fermatWeberObj u (tropAdd x y) + fermatWeberObj u (minTropAdd x y) ≤
      fermatWeberObj u x + fermatWeberObj u y := by
  simp only [fermatWeberObj_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ tropVecDist_tropAdd_add_minTropAdd_le x y (u k)

/-- The tropical Fermat–Weber set `fermatWeberSet u` is max-tropically convex. -/
theorem isMaxTropConvex_fermatWeberSet {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) :
    IsMaxTropConvex (fermatWeberSet u) := fun x y hx hy a b z ↦ by
  have hsum := fermatWeberObj_tropAdd_add_minTropAdd_le u (tropSmul a x) (tropSmul b y)
  have hx' : fermatWeberObj u (tropSmul a x) ≤
      fermatWeberObj u (minTropAdd (tropSmul a x) (tropSmul b y)) := by
    simpa using hx (minTropAdd (tropSmul a x) (tropSmul b y))
  have hy' : fermatWeberObj u (tropSmul b y) ≤ fermatWeberObj u z := by simpa using hy z
  linarith

/-- The tropical Fermat–Weber set `fermatWeberSet u` is min-tropically convex. -/
theorem isMinTropConvex_fermatWeberSet {κ : Type*} [Fintype κ] (u : κ → ι → ℝ) :
    IsMinTropConvex (fermatWeberSet u) := fun x y hx hy a b z ↦ by
  have hsum := fermatWeberObj_tropAdd_add_minTropAdd_le u (tropSmul a x) (tropSmul b y)
  have hx' : fermatWeberObj u (tropSmul a x) ≤
      fermatWeberObj u (tropAdd (tropSmul a x) (tropSmul b y)) := by
    simpa using hx (tropAdd (tropSmul a x) (tropSmul b y))
  have hy' : fermatWeberObj u (tropSmul b y) ≤ fermatWeberObj u z := by simpa using hy z
  linarith

end FermatWeber

section FermatWeberWitness

private lemma tropVecDist_fin3_eq_two :
    tropVecDist (![0, 0, 0] : Fin 3 → ℝ) (![0, 1, 2] : Fin 3 → ℝ) = 2 := by
  rw [tropVecDist_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 3 ↦ (![0, 0, 0] : Fin 3 → ℝ) i - (![0, 1, 2] : Fin 3 → ℝ) i) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · have h0 := Finset.le_sup'
        (fun i : Fin 3 ↦ (![0, 0, 0] : Fin 3 → ℝ) i - (![0, 1, 2] : Fin 3 → ℝ) i)
        (Finset.mem_univ (0 : Fin 3))
      norm_num at h0; exact h0
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 3 ↦ (![0, 0, 0] : Fin 3 → ℝ) i - (![0, 1, 2] : Fin 3 → ℝ) i) = -2 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · have h2 := Finset.inf'_le
        (fun i : Fin 3 ↦ (![0, 0, 0] : Fin 3 → ℝ) i - (![0, 1, 2] : Fin 3 → ℝ) i)
        (Finset.mem_univ (2 : Fin 3))
      norm_num at h2; exact h2
    · fin_cases i <;> norm_num
  rw [hsup, hinf]; norm_num

private lemma mk_fin3_ne_of_coord_diff {x y : Fin 3 → ℝ} {i j : Fin 3}
    (h : x i - x j ≠ y i - y j) : mk x ≠ mk y := by
  intro hmk; rw [mk_eq_mk_iff] at hmk; obtain ⟨c, hc⟩ := hmk
  apply h; linarith [congrFun hc i, congrFun hc j]

/-- Concrete non-uniqueness witness on `Fin 3`: for the two distinct projective points
`![0, 0, 0]` and `![0, 1, 2]`, the tropical Fermat–Weber set contains both endpoints as well as
the entire classical, max-tropical, and min-tropical segments between them, with distinct
minimizers `![0, 1/2, 1]` and `![0, 0, 1]` in `TropicalProjectiveTorus (Fin 3)`. -/
theorem exists_fermatWeberSet_nontrivial_fin3 :
    ∃ u : Fin 2 → Fin 3 → ℝ,
      mk (u 0) ≠ mk (u 1) ∧ u 0 ∈ fermatWeberSet u ∧ u 1 ∈ fermatWeberSet u ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • u 0 + t • u 1 ∈ fermatWeberSet u) ∧
      (∀ a b : ℝ, tropAdd (tropSmul a (u 0)) (tropSmul b (u 1)) ∈ fermatWeberSet u) ∧
      (∀ a b : ℝ, minTropAdd (tropSmul a (u 0)) (tropSmul b (u 1)) ∈ fermatWeberSet u) ∧
      ∃ p q : Fin 3 → ℝ, p ∈ fermatWeberSet u ∧ q ∈ fermatWeberSet u ∧
        mk p ≠ mk (u 0) ∧ mk p ≠ mk (u 1) ∧ mk q ≠ mk (u 0) ∧ mk q ≠ mk (u 1) ∧ mk p ≠ mk q := by
  let u : Fin 2 → Fin 3 → ℝ := ![(![0, 0, 0] : Fin 3 → ℝ), (![0, 1, 2] : Fin 3 → ℝ)]
  have hobj_ge : ∀ y : Fin 3 → ℝ, 2 ≤ fermatWeberObj u y := fun y ↦ by
    have htri := tropVecDist_triangle (u 0) y (u 1); rw [tropVecDist_comm (u 0) y] at htri
    have hu01 : tropVecDist (u 0) (u 1) = 2 := tropVecDist_fin3_eq_two
    have hsum : fermatWeberObj u y = tropVecDist y (u 0) + tropVecDist y (u 1) := by
      simp [fermatWeberObj_def, Fin.sum_univ_two]
    linarith
  have hu0_mem : u 0 ∈ fermatWeberSet u := fun y ↦ by
    have h0 : fermatWeberObj u (u 0) = 2 := by
      simp only [fermatWeberObj_def, Fin.sum_univ_two, tropVecDist_self, zero_add]
      exact tropVecDist_fin3_eq_two
    linarith [hobj_ge y]
  have hu1_mem : u 1 ∈ fermatWeberSet u := fun y ↦ by
    have h1 : fermatWeberObj u (u 1) = 2 := by
      simp only [fermatWeberObj_def, Fin.sum_univ_two, tropVecDist_self, add_zero, u]
      rw [tropVecDist_comm]; exact tropVecDist_fin3_eq_two
    linarith [hobj_ge y]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • u 0 + t • u 1 ∈ fermatWeberSet u :=
    fun t ht ↦ convex_fermatWeberSet u hu0_mem hu1_mem (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hmax : ∀ a b : ℝ, tropAdd (tropSmul a (u 0)) (tropSmul b (u 1)) ∈ fermatWeberSet u :=
    fun a b ↦ isMaxTropConvex_fermatWeberSet u hu0_mem hu1_mem a b
  have hmin : ∀ a b : ℝ, minTropAdd (tropSmul a (u 0)) (tropSmul b (u 1)) ∈ fermatWeberSet u :=
    fun a b ↦ isMinTropConvex_fermatWeberSet u hu0_mem hu1_mem a b
  let p : Fin 3 → ℝ := ((1 : ℝ) - (1 / 2 : ℝ)) • u 0 + (1 / 2 : ℝ) • u 1
  let q : Fin 3 → ℝ := tropAdd (tropSmul 0 (u 0)) (tropSmul (-1) (u 1))
  have hp_mem : p ∈ fermatWeberSet u := hseg (1 / 2) (by constructor <;> norm_num)
  have hq_mem : q ∈ fermatWeberSet u := hmax 0 (-1)
  have hu_ne : mk (u 0) ≠ mk (u 1) := mk_fin3_ne_of_coord_diff (i := 0) (j := 1) (by simp [u])
  have hpu0 : mk p ≠ mk (u 0) := mk_fin3_ne_of_coord_diff (i := 0) (j := 1) (by simp [p, u])
  have hpu1 : mk p ≠ mk (u 1) := mk_fin3_ne_of_coord_diff (i := 0) (j := 1) (by simp [p, u])
  have hqu0 : mk q ≠ mk (u 0) :=
    mk_fin3_ne_of_coord_diff (i := 0) (j := 2)
      (by simp [q, tropAdd_apply, tropSmul_apply, u]; norm_num)
  have hqu1 : mk q ≠ mk (u 1) :=
    mk_fin3_ne_of_coord_diff (i := 0) (j := 1) (by simp [q, tropAdd_apply, tropSmul_apply, u])
  have hpq : mk p ≠ mk q :=
    mk_fin3_ne_of_coord_diff (i := 0) (j := 1) (by simp [p, q, tropAdd_apply, tropSmul_apply, u])
  exact ⟨u, hu_ne, hu0_mem, hu1_mem, hseg, hmax, hmin, p, q,
    hp_mem, hq_mem, hpu0, hpu1, hqu0, hqu1, hpq⟩

end FermatWeberWitness

end PaperLib.TropicalProjective
