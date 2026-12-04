module

public import PaperLib.Combinatorics.LatticePolytope.PolarDual

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Free Sums of Lattice Polytopes, Polar Duality, and Reflexivity

This module develops binary, indexed, and iterated free sums of subsets
$P \subseteq \mathbb{R}^\iota$ together with their Batyrev polar duality, affine dimension
additivity, integrality, and reflexivity properties under standard Lean axioms:

1. **Binary, Indexed, and Iterated Free Sums**: `LatticePolytope.freeSum`,
   `LatticePolytope.indexedFreeSum`, and `LatticePolytope.iterFreeSum`, coordinate swap
   equivalences (`LatticePolytope.sumCommLinearEquiv`, `LatticePolytope.sumCommAffineEquiv`),
   membership characterizations, compactness, boundedness, and inductive splittings.
2. **Polar Duality, Affine Dimension, Integrality, and Reflexivity**:
   $(P \oplus Q)^\circ = P^\circ \times Q^\circ$, $(P \times Q)^\circ = P^\circ \oplus Q^\circ$,
   $\bigl(\bigoplus_a P_a\bigr)^\circ = \prod_a P_a^\circ$, additivity of affine dimension, and
   preservation of integrality and reflexivity under binary, indexed, and iterated free sums.
3. **Witnesses**: reflexivity and affine dimension of $[-1, 1] \oplus [-1, 1]$ versus
   non-reflexivity of $[-1, 2] \oplus [-1, 1]$.

## Main declarations

- `LatticePolytope.freeSum`, `LatticePolytope.mem_freeSum_iff`, `LatticePolytope.freeSumComm`.
- `LatticePolytope.sigmaEmbed`, `LatticePolytope.indexedFreeSum`,
  `LatticePolytope.indexedFreeSum_option_eq_reindexPolytope`.
- `LatticePolytope.iterFreeSum`, `LatticePolytope.iterFreeSum_eq_reindexPolytope_indexedFreeSum`,
  `LatticePolytope.iterFreeSum_succ`.
- `LatticePolytope.polarDual_freeSum`, `LatticePolytope.polarDual_prodPolytope`,
  `LatticePolytope.polarDual_indexedFreeSum`.
- `LatticePolytope.affineDim_freeSum`, `LatticePolytope.affineDim_indexedFreeSum`,
  `LatticePolytope.affineDim_iterFreeSum`.
- `LatticePolytope.isIntegralPolytope_freeSum`, `LatticePolytope.isReflexive_freeSum_iff`,
  `LatticePolytope.IsReflexive.freeSum`, `LatticePolytope.isReflexive_indexedFreeSum`,
  `LatticePolytope.isReflexive_iterFreeSum`.
-/

public section

namespace LatticePolytope

/-! ### Binary, indexed, and iterated free sums -/

section FreeSums

private def reindexHomeomorph {ι κ : Type*} (e : ι ≃ κ) : (ι → ℝ) ≃ₜ (κ → ℝ) where
  toEquiv := Equiv.arrowCongr e (Equiv.refl ℝ)
  continuous_toFun := continuous_pi fun k ↦ continuous_apply (e.symm k)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (e i)

private lemma reindexPolytope_eq_image_homeomorph {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    reindexPolytope e P = reindexHomeomorph e '' P := by
  ext y; exact ⟨fun hy ↦ ⟨y ∘ e, hy, funext fun _ ↦ by simp [reindexHomeomorph]⟩,
    fun ⟨_, hx, hk⟩ ↦ hk ▸ by
      simpa [mem_reindexPolytope, reindexHomeomorph, Function.comp_def] using hx⟩

private lemma reindexPolytope_eq_image_affineEquiv {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    reindexPolytope e P = (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toAffineEquiv '' P := by
  ext y; exact ⟨fun hy ↦ ⟨y ∘ e, hy, funext fun _ ↦ by simp⟩,
    fun ⟨_, hx, hk⟩ ↦ hk ▸ by simpa [mem_reindexPolytope, Function.comp_def] using hx⟩

/-- The free sum $P \oplus Q = \mathrm{conv}((P \times \{0\}) \cup (\{0\} \times Q))$ in
$\mathbb{R}^{\iota \oplus \kappa}$. -/
noncomputable def freeSum {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    Set (ι ⊕ κ → ℝ) :=
  convexHull ℝ ((fun x ↦ Sum.elim x (0 : κ → ℝ)) '' P ∪
    (fun y ↦ Sum.elim (0 : ι → ℝ) y) '' Q)

theorem freeSum_def {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    freeSum P Q =
      convexHull ℝ ((fun x ↦ Sum.elim x (0 : κ → ℝ)) '' P ∪
        (fun y ↦ Sum.elim (0 : ι → ℝ) y) '' Q) := by rfl

theorem sumElimLeft_mem_freeSum {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    {x : ι → ℝ} (hx : x ∈ P) : Sum.elim x (0 : κ → ℝ) ∈ freeSum P Q :=
  subset_convexHull ℝ _ (Or.inl ⟨x, hx, rfl⟩)

theorem sumElimRight_mem_freeSum {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    {y : κ → ℝ} (hy : y ∈ Q) : Sum.elim (0 : ι → ℝ) y ∈ freeSum P Q :=
  subset_convexHull ℝ _ (Or.inr ⟨y, hy, rfl⟩)

theorem zero_mem_freeSum_of_left {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : (0 : ι → ℝ) ∈ P) : (0 : ι ⊕ κ → ℝ) ∈ freeSum P Q := by
  rw [show (0 : ι ⊕ κ → ℝ) = Sum.elim (0 : ι → ℝ) (0 : κ → ℝ) from
    funext fun t ↦ by cases t <;> rfl]
  exact sumElimLeft_mem_freeSum hP

theorem zero_mem_freeSum_of_right {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hQ : (0 : κ → ℝ) ∈ Q) : (0 : ι ⊕ κ → ℝ) ∈ freeSum P Q := by
  rw [show (0 : ι ⊕ κ → ℝ) = Sum.elim (0 : ι → ℝ) (0 : κ → ℝ) from
    funext fun t ↦ by cases t <;> rfl]
  exact sumElimRight_mem_freeSum hQ

theorem convex_freeSum {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    Convex ℝ (freeSum P Q) := convex_convexHull ℝ _

private lemma convex_combine_scaled {α : Type*} {P : Set (α → ℝ)} (hP : Convex ℝ P)
    (hP0 : (0 : α → ℝ) ∈ P) {s₁ s₂ a b : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {x₁ x₂ : α → ℝ} (hx₁ : x₁ ∈ P) (hx₂ : x₂ ∈ P) :
    ∃ x ∈ P, (a * s₁ + b * s₂) • x = a • (s₁ • x₁) + b • (s₂ • x₂) := by
  set s := a * s₁ + b * s₂
  by_cases h0 : s = 0
  · exact ⟨0, hP0, by rw [h0, zero_smul, smul_smul, smul_smul,
      (by nlinarith : a * s₁ = 0), (by nlinarith : b * s₂ = 0), zero_smul, zero_smul, add_zero]⟩
  · have hpos : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    refine ⟨((a * s₁) / s) • x₁ + ((b * s₂) / s) • x₂,
      hP hx₁ hx₂ (div_nonneg (by positivity) hpos.le) (div_nonneg (by positivity) hpos.le)
        (by rw [← add_div, div_self hpos.ne']), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
      mul_div_cancel₀ _ hpos.ne', smul_smul, smul_smul]

/-- Characterization of membership in `LatticePolytope.freeSum P Q` when $P$ and $Q$ are convex
and contain $0$. -/
theorem mem_freeSum_iff {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hPconv : Convex ℝ P) (hQconv : Convex ℝ Q)
    (hP0 : (0 : ι → ℝ) ∈ P) (hQ0 : (0 : κ → ℝ) ∈ Q) {z : ι ⊕ κ → ℝ} :
    z ∈ freeSum P Q ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ P, ∃ y ∈ Q,
        z = Sum.elim ((1 - t) • x) (t • y) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · refine convexHull_min (t := {w | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ P, ∃ y ∈ Q,
      w = Sum.elim ((1 - t) • x) (t • y)}) ?_ ?_ hz
    · rintro w (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, x, hx, 0, hQ0, by ext t; cases t <;> simp⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, 0, hP0, y, hy, by ext t; cases t <;> simp⟩
    · rintro w₁ ⟨t₁, ht₁, x₁, hx₁, y₁, hy₁, rfl⟩ w₂ ⟨t₂, ht₂, x₂, hx₂, y₂, hy₂, rfl⟩
        a b ha hb hab
      set t : ℝ := a * t₁ + b * t₂
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩
      have h1mt : 1 - t = a * (1 - t₁) + b * (1 - t₂) := by simp only [t]; linear_combination -hab
      obtain ⟨x, hx, hx_eq⟩ := convex_combine_scaled hPconv hP0
        (sub_nonneg.mpr ht₁.2) (sub_nonneg.mpr ht₂.2) ha hb hx₁ hx₂
      obtain ⟨y, hy, hy_eq⟩ := convex_combine_scaled hQconv hQ0 ht₁.1 ht₂.1 ha hb hy₁ hy₂
      rw [← h1mt] at hx_eq
      refine ⟨t, ht, x, hx, y, hy, funext fun s ↦ ?_⟩
      cases s with
      | inl i => simpa using (congrFun hx_eq i).symm
      | inr j => simpa [t] using (congrFun hy_eq j).symm
  · rintro ⟨t, ht, x, hx, y, hy, rfl⟩
    rw [show Sum.elim ((1 - t) • x) (t • y) =
      (1 - t) • Sum.elim x (0 : κ → ℝ) + t • Sum.elim (0 : ι → ℝ) y from
      funext fun s ↦ by cases s <;> simp]
    exact (convex_freeSum P Q) (sumElimLeft_mem_freeSum hx) (sumElimRight_mem_freeSum hy)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem isCompact_freeSum {ι κ : Type*} [Finite ι] [Finite κ]
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} (hP : IsCompact P) (hQ : IsCompact Q) :
    IsCompact (freeSum P Q) := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  have hcontL : Continuous (fun x : ι → ℝ ↦ Sum.elim x (0 : κ → ℝ)) := continuous_pi fun t ↦ by
    cases t with | inl i => exact continuous_apply i | inr _ => exact continuous_const
  have hcontR : Continuous (fun y : κ → ℝ ↦ Sum.elim (0 : ι → ℝ) y) := continuous_pi fun t ↦ by
    cases t with | inl _ => exact continuous_const | inr j => exact continuous_apply j
  exact ((hP.image hcontL).union (hQ.image hcontR)).convexHull

theorem isBounded_freeSum {ι κ : Type*} [Finite ι] [Finite κ]
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : Bornology.IsBounded P) (hQ : Bornology.IsBounded Q) :
    Bornology.IsBounded (freeSum P Q) := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  exact (isCompact_freeSum hP.isCompact_closure hQ.isCompact_closure).isBounded.subset
    (convexHull_mono (Set.union_subset_union (Set.image_mono subset_closure)
      (Set.image_mono subset_closure)))

private lemma linear_image_freeSum {ι κ μ : Type*} (f : (ι ⊕ κ → ℝ) →ₗ[ℝ] (μ → ℝ))
    (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    f '' freeSum P Q =
      convexHull ℝ ((fun x ↦ f (Sum.elim x 0)) '' P ∪ (fun y ↦ f (Sum.elim 0 y)) '' Q) := by
  rw [freeSum_def, f.image_convexHull, Set.image_union, ← Set.image_comp, ← Set.image_comp]; rfl

/-- Coordinate swap linear equivalence $\mathbb{R}^{\iota \oplus \kappa} \simeq_{\mathbb{R}}
\mathbb{R}^{\kappa \oplus \iota}$. -/
def sumCommLinearEquiv (ι κ : Type*) : (ι ⊕ κ → ℝ) ≃ₗ[ℝ] (κ ⊕ ι → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (Equiv.sumComm κ ι)

theorem sumCommLinearEquiv_def (ι κ : Type*) :
    sumCommLinearEquiv ι κ = LinearEquiv.funCongrLeft ℝ ℝ (Equiv.sumComm κ ι) := by rfl

@[simp] lemma sumCommLinearEquiv_apply {ι κ : Type*} (x : ι ⊕ κ → ℝ) (s : κ ⊕ ι) :
    sumCommLinearEquiv ι κ x s = x (Equiv.sumComm κ ι s) := by rfl

theorem isUnimodularLinearEquiv_sumCommLinearEquiv (ι κ : Type*) :
    IsUnimodularLinearEquiv (sumCommLinearEquiv ι κ) := by
  rw [isUnimodularLinearEquiv_iff]
  exact ⟨fun z ↦ ⟨z ∘ Equiv.sumComm κ ι, funext fun t ↦ by cases t <;> rfl⟩,
    fun w ↦ ⟨w ∘ Equiv.sumComm ι κ, funext fun t ↦ by cases t <;> rfl⟩⟩

/-- Symmetry of the free sum under `LatticePolytope.sumCommLinearEquiv`. -/
theorem image_sumCommLinearEquiv_freeSum {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    sumCommLinearEquiv ι κ '' freeSum P Q = freeSum Q P := by
  let f : (ι ⊕ κ → ℝ) →ₗ[ℝ] (κ ⊕ ι → ℝ) := (sumCommLinearEquiv ι κ).toLinearMap
  change f '' freeSum P Q = freeSum Q P
  rw [linear_image_freeSum,
    show (fun x : ι → ℝ ↦ f (Sum.elim x (0 : κ → ℝ))) = fun x ↦ Sum.elim (0 : κ → ℝ) x from
      funext fun _ ↦ funext fun t ↦ by cases t <;> rfl,
    show (fun y : κ → ℝ ↦ f (Sum.elim (0 : ι → ℝ) y)) = fun y ↦ Sum.elim y (0 : ι → ℝ) from
      funext fun _ ↦ funext fun t ↦ by cases t <;> rfl, Set.union_comm, freeSum_def]

/-- Coordinate swap affine equivalence $\mathbb{R}^{\iota \oplus \kappa} \simeq_{\mathrm{aff}}
\mathbb{R}^{\kappa \oplus \iota}$. -/
def sumCommAffineEquiv (ι κ : Type*) : (ι ⊕ κ → ℝ) ≃ᵃ[ℝ] (κ ⊕ ι → ℝ) :=
  (sumCommLinearEquiv ι κ).toAffineEquiv

theorem sumCommAffineEquiv_def (ι κ : Type*) :
    sumCommAffineEquiv ι κ = (sumCommLinearEquiv ι κ).toAffineEquiv := by rfl

@[simp] lemma sumCommAffineEquiv_apply {ι κ : Type*} (x : ι ⊕ κ → ℝ) (s : κ ⊕ ι) :
    sumCommAffineEquiv ι κ x s = x (Equiv.sumComm κ ι s) := by rfl

theorem isUnimodularAffineEquiv_sumCommAffineEquiv (ι κ : Type*) :
    IsUnimodularAffineEquiv (sumCommAffineEquiv ι κ) :=
  (isUnimodularLinearEquiv_sumCommLinearEquiv ι κ).toAffineEquiv

/-- Symmetry of the free sum under `LatticePolytope.sumCommAffineEquiv`. -/
theorem freeSumComm {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    sumCommAffineEquiv ι κ '' freeSum P Q = freeSum Q P :=
  image_sumCommLinearEquiv_freeSum P Q

theorem ehrCount_freeSum_comm {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) (q : ℕ) :
    ehrCount (freeSum P Q) q = ehrCount (freeSum Q P) q := by
  rw [← image_sumCommLinearEquiv_freeSum P Q]
  exact ((isUnimodularLinearEquiv_sumCommLinearEquiv ι κ).ehrCount_image _ q).symm

theorem affineDim_freeSum_comm {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    affineDim (freeSum P Q) = affineDim (freeSum Q P) := by
  rw [← freeSumComm P Q]
  exact (affineDim_image_affineEquiv (sumCommAffineEquiv ι κ) _).symm

theorem hStarPoly_freeSum_comm {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    hStarPoly (freeSum P Q) = hStarPoly (freeSum Q P) := by
  rw [← image_sumCommLinearEquiv_freeSum P Q]
  exact ((isUnimodularLinearEquiv_sumCommLinearEquiv ι κ).hStarPoly_image _).symm

/-- Zero-padded coordinate injection of $x \in \mathbb{R}^{\iota_a}$ into
$\mathbb{R}^{\Sigma_b \iota_b}$. -/
noncomputable def sigmaEmbed {α : Type*} {ι : α → Type*} (a : α) (x : ι a → ℝ) :
    ((b : α) × ι b) → ℝ := by
  classical exact fun p ↦ if h : p.1 = a then x (h ▸ p.2) else 0

@[simp] lemma sigmaEmbed_apply_self {α : Type*} {ι : α → Type*} (a : α) (x : ι a → ℝ)
    (i : ι a) : sigmaEmbed a x ⟨a, i⟩ = x i := by classical simp [sigmaEmbed]

@[simp] lemma sigmaEmbed_apply_of_ne {α : Type*} {ι : α → Type*} {a b : α} (hab : b ≠ a)
    (x : ι a → ℝ) (i : ι b) : sigmaEmbed a x ⟨b, i⟩ = 0 := by classical simp [sigmaEmbed, hab]

@[simp] lemma sigmaEmbed_zero {α : Type*} {ι : α → Type*} (a : α) :
    sigmaEmbed a (0 : ι a → ℝ) = 0 := by
  ext ⟨b, i⟩
  by_cases hab : b = a
  · subst hab; simp
  · simp [hab]

/-- The indexed free sum $\bigoplus_{a \in \alpha} P_a \subseteq \mathbb{R}^{\Sigma_a \iota_a}$,
defined as the convex hull of $\{0\} \cup \bigcup_{a \in \alpha} \sigma_a(P_a)$ so that the empty
indexed free sum equals $\{0\}$. -/
noncomputable def indexedFreeSum {α : Type*} {ι : α → Type*}
    (P : ∀ a, Set (ι a → ℝ)) : Set ((a : α) × ι a → ℝ) :=
  convexHull ℝ (insert 0 (⋃ a : α, sigmaEmbed a '' P a))

theorem indexedFreeSum_def {α : Type*} {ι : α → Type*} (P : ∀ a, Set (ι a → ℝ)) :
    indexedFreeSum P = convexHull ℝ (insert 0 (⋃ a : α, sigmaEmbed a '' P a)) := by rfl

/-- When at least one summand contains $0$, `LatticePolytope.indexedFreeSum P` coincides with
the convex hull of $\bigcup_{a \in \alpha} \sigma_a(P_a)$. -/
theorem indexedFreeSum_eq_convexHull_iUnion {α : Type*} {ι : α → Type*}
    {P : ∀ a, Set (ι a → ℝ)} (h0 : ∃ a, (0 : ι a → ℝ) ∈ P a) :
    indexedFreeSum P = convexHull ℝ (⋃ a : α, sigmaEmbed a '' P a) := by
  obtain ⟨a, ha⟩ := h0
  have hmem : (0 : (b : α) × ι b → ℝ) ∈ ⋃ b : α, sigmaEmbed b '' P b :=
    Set.mem_iUnion.mpr ⟨a, 0, ha, sigmaEmbed_zero a⟩
  rw [indexedFreeSum_def, Set.insert_eq_of_mem hmem]

theorem zero_mem_indexedFreeSum {α : Type*} {ι : α → Type*} (P : ∀ a, Set (ι a → ℝ)) :
    (0 : (a : α) × ι a → ℝ) ∈ indexedFreeSum P :=
  subset_convexHull ℝ _ (Set.mem_insert 0 _)

theorem sigmaEmbed_mem_indexedFreeSum {α : Type*} {ι : α → Type*} {P : ∀ a, Set (ι a → ℝ)}
    {a : α} {x : ι a → ℝ} (hx : x ∈ P a) : sigmaEmbed a x ∈ indexedFreeSum P :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨a, ⟨x, hx, rfl⟩⟩))

theorem convex_indexedFreeSum {α : Type*} {ι : α → Type*} (P : ∀ a, Set (ι a → ℝ)) :
    Convex ℝ (indexedFreeSum P) := convex_convexHull ℝ _

theorem isCompact_indexedFreeSum {α : Type*} [Finite α] {ι : α → Type*} [∀ a, Finite (ι a)]
    {P : ∀ a, Set (ι a → ℝ)} (hP : ∀ a, IsCompact (P a)) :
    IsCompact (indexedFreeSum P) := by
  have := Fintype.ofFinite α; have : ∀ a, Fintype (ι a) := fun a ↦ Fintype.ofFinite (ι a)
  have hcont : ∀ a : α, Continuous (sigmaEmbed (ι := ι) a) := fun a ↦
    continuous_pi fun ⟨b, i⟩ ↦ by
      by_cases hab : b = a
      · subst hab; simpa [sigmaEmbed_apply_self] using continuous_apply i
      · simp [sigmaEmbed_apply_of_ne hab, continuous_const]
  rw [indexedFreeSum_def, ← Set.singleton_union]
  exact (isCompact_singleton.union
    (isCompact_iUnion fun a ↦ (hP a).image (hcont a))).convexHull

theorem isBounded_indexedFreeSum {α : Type*} [Finite α] {ι : α → Type*} [∀ a, Finite (ι a)]
    {P : ∀ a, Set (ι a → ℝ)} (hP : ∀ a, Bornology.IsBounded (P a)) :
    Bornology.IsBounded (indexedFreeSum P) := by
  have := Fintype.ofFinite α; have : ∀ a, Fintype (ι a) := fun a ↦ Fintype.ofFinite (ι a)
  exact (isCompact_indexedFreeSum fun a ↦ (hP a).isCompact_closure).isBounded.subset
    (convexHull_mono (Set.insert_subset_insert
      (Set.iUnion_mono fun a ↦ Set.image_mono subset_closure)))

@[simp, grind =] theorem indexedFreeSum_empty {α : Type*} [IsEmpty α] {ι : α → Type*}
    (P : ∀ a, Set (ι a → ℝ)) : indexedFreeSum P = {0} := by
  simp [indexedFreeSum_def]

/-- Reindexing identification of `LatticePolytope.indexedFreeSum P` along `e : α ≃ β`. -/
theorem indexedFreeSum_reindex {α β : Type*} (e : α ≃ β) {ι : β → Type*}
    (P : ∀ b, Set (ι b → ℝ)) :
    indexedFreeSum P =
      reindexPolytope (Equiv.sigmaCongrLeft e) (indexedFreeSum fun a ↦ P (e a)) := by
  let σe : ((a : α) × ι (e a)) ≃ ((b : β) × ι b) := Equiv.sigmaCongrLeft e
  let f : (((a : α) × ι (e a)) → ℝ) ≃ₗ[ℝ] (((b : β) × ι b) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ σe.symm
  rw [reindexPolytope_eq_image_affineEquiv]
  change indexedFreeSum P = f.toLinearMap '' indexedFreeSum (fun a ↦ P (e a))
  rw [indexedFreeSum_def, indexedFreeSum_def, f.toLinearMap.image_convexHull, Set.image_insert_eq,
    map_zero, Set.image_iUnion]
  congr 2; ext y; simp only [LinearEquiv.coe_coe, Set.mem_iUnion, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    refine ⟨a, ⟨sigmaEmbed a x, ⟨x, hx, rfl⟩, funext fun p ↦ ?_⟩⟩
    obtain ⟨⟨a', j⟩, rfl⟩ := σe.surjective p
    change sigmaEmbed a x (σe.symm (σe ⟨a', j⟩)) = sigmaEmbed (e a) x ⟨e a', j⟩
    rw [σe.symm_apply_apply]
    by_cases ha : a' = a
    · subst ha; simp
    · simp [ha, e.injective.ne ha]
  · rintro ⟨a, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨e a, x, hx, funext fun p ↦ ?_⟩
    obtain ⟨⟨a', j⟩, rfl⟩ := σe.surjective p
    change sigmaEmbed (e a) x ⟨e a', j⟩ = sigmaEmbed a x (σe.symm (σe ⟨a', j⟩))
    rw [σe.symm_apply_apply]
    by_cases ha : a' = a
    · subst ha; simp
    · simp [ha, e.injective.ne ha]

private lemma linear_image_indexedFreeSum {α μ : Type*} {ι : α → Type*}
    (f : ((a : α) × ι a → ℝ) →ₗ[ℝ] (μ → ℝ)) (P : ∀ a, Set (ι a → ℝ)) :
    f '' indexedFreeSum P =
      convexHull ℝ (insert 0 (⋃ a : α, (fun x ↦ f (sigmaEmbed a x)) '' P a)) := by
  rw [indexedFreeSum_def, f.image_convexHull, Set.image_insert_eq, map_zero, Set.image_iUnion]
  congr 2; ext a; simp [Set.image_image]

/-- Coordinate equivalence identifying $\iota_{\mathrm{none}} \oplus \Sigma_{a : \alpha}
\iota_{\mathrm{some}\,a}$ with $\Sigma_{o : \mathrm{Option}\,\alpha} \iota_o$. -/
def sigmaOptionEquiv {α : Type*} (ι : Option α → Type*) :
    (ι none ⊕ ((a : α) × ι (some a))) ≃ ((o : Option α) × ι o) where
  toFun := Sum.elim (fun i ↦ ⟨none, i⟩) (fun p ↦ ⟨some p.1, p.2⟩)
  invFun p := match p with
    | ⟨none, i⟩ => Sum.inl i
    | ⟨some a, i⟩ => Sum.inr ⟨a, i⟩
  left_inv s := by rcases s with i | ⟨a, i⟩ <;> rfl
  right_inv := fun ⟨o, i⟩ ↦ by cases o <;> rfl

@[simp] lemma sigmaOptionEquiv_inl {α : Type*} (ι : Option α → Type*) (i : ι none) :
    sigmaOptionEquiv ι (Sum.inl i) = ⟨none, i⟩ := by rfl

@[simp] lemma sigmaOptionEquiv_inr {α : Type*} (ι : Option α → Type*)
    (p : (a : α) × ι (some a)) :
    sigmaOptionEquiv ι (Sum.inr p) = ⟨some p.1, p.2⟩ := by rfl

@[simp] lemma sigmaOptionEquiv_symm_none {α : Type*} (ι : Option α → Type*) (i : ι none) :
    (sigmaOptionEquiv ι).symm ⟨none, i⟩ = Sum.inl i := by rfl

@[simp] lemma sigmaOptionEquiv_symm_some {α : Type*} (ι : Option α → Type*) (a : α)
    (i : ι (some a)) :
    (sigmaOptionEquiv ι).symm ⟨some a, i⟩ = Sum.inr ⟨a, i⟩ := by rfl

/-- Reindexing identification splitting `LatticePolytope.indexedFreeSum` over `Option α`. -/
theorem indexedFreeSum_option_eq_reindexPolytope {α : Type*} {ι : Option α → Type*}
    (P : ∀ o, Set (ι o → ℝ)) :
    indexedFreeSum P =
      reindexPolytope (sigmaOptionEquiv ι)
        (freeSum (P none) (indexedFreeSum fun a ↦ P (some a))) := by
  let e := sigmaOptionEquiv ι
  let f : (ι none ⊕ ((a : α) × ι (some a)) → ℝ) →ₗ[ℝ] ((o : Option α) × ι o → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ e.symm
  let g : (((a : α) × ι (some a)) → ℝ) →ₗ[ℝ] ((o : Option α) × ι o → ℝ) :=
    { toFun := fun y ↦ f (Sum.elim (0 : ι none → ℝ) y)
      map_add' := fun y₁ y₂ ↦ by
        ext p; dsimp [f]; cases e.symm p <;> simp
      map_smul' := fun c y ↦ by
        ext p; dsimp [f]; cases e.symm p <;> simp }
  rw [reindexPolytope_eq_image_affineEquiv]
  change indexedFreeSum P = f '' freeSum (P none) (indexedFreeSum fun a ↦ P (some a))
  rw [linear_image_freeSum]
  change _ = convexHull ℝ ((fun x ↦ f (Sum.elim x 0)) '' P none ∪ g '' indexedFreeSum _)
  rw [linear_image_indexedFreeSum, indexedFreeSum_def]
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min (Set.union_subset ?_ (convexHull_min ?_ (convex_convexHull ℝ _)))
      (convex_convexHull ℝ _))
  · intro z hz; simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_image] at hz
    rcases hz with rfl | ⟨o, x, hx, rfl⟩
    · exact subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _ (Set.mem_insert 0 _)))
    · cases o with
      | none =>
        refine subset_convexHull ℝ _ (Or.inl ⟨x, hx, funext fun ⟨r, i⟩ ↦ ?_⟩)
        cases r <;> simp [f, e]
      | some a =>
        refine subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨a, ⟨x, hx, funext fun ⟨r, i⟩ ↦ ?_⟩⟩))))
        cases r with
        | none => simp [g, f, e]
        | some b =>
          by_cases hba : b = a
          · subst hba; simp [g, f, e]
          · simp [g, f, e, hba]
  · rintro _ ⟨x, hx, rfl⟩
    refine subset_convexHull ℝ _ (Set.mem_insert_of_mem _
      (Set.mem_iUnion.mpr ⟨none, ⟨x, hx, funext fun ⟨r, i⟩ ↦ ?_⟩⟩))
    cases r <;> simp [f, e]
  · intro z hz; simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_image] at hz
    rcases hz with rfl | ⟨a, x, hx, rfl⟩
    · exact subset_convexHull ℝ _ (Set.mem_insert 0 _)
    · refine subset_convexHull ℝ _ (Set.mem_insert_of_mem _
        (Set.mem_iUnion.mpr ⟨some a, ⟨x, hx, funext fun ⟨r, i⟩ ↦ ?_⟩⟩))
      cases r with
      | none => simp [g, f, e]
      | some b =>
        by_cases hba : b = a
        · subst hba; simp [g, f, e]
        · simp [g, f, e, hba]

/-- The $n$-fold iterated free sum $P^{\oplus n} \subseteq \mathbb{R}^{\mathrm{Fin}\,n \times
\iota}$, defined with $\{0\}$ included so that $P^{\oplus 0} = \{0\}$. -/
noncomputable def iterFreeSum {ι : Type*} (P : Set (ι → ℝ)) (n : ℕ) : Set (Fin n × ι → ℝ) :=
  convexHull ℝ
    (insert 0 (⋃ k : Fin n, (fun x (p : Fin n × ι) ↦ if p.1 = k then x p.2 else 0) '' P))

theorem iterFreeSum_def {ι : Type*} (P : Set (ι → ℝ)) (n : ℕ) :
    iterFreeSum P n =
      convexHull ℝ
        (insert 0 (⋃ k : Fin n, (fun x (p : Fin n × ι) ↦ if p.1 = k then x p.2 else 0) '' P)) :=
  by rfl

/-- When $0 \in P$ and $n \ge 1$, `LatticePolytope.iterFreeSum P n` coincides with the convex
hull of the $n$ orthogonal coordinate copies of $P$. -/
theorem iterFreeSum_eq_convexHull_iUnion {ι : Type*} {P : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∈ P)
    {n : ℕ} (hn : 1 ≤ n) :
    iterFreeSum P n =
      convexHull ℝ (⋃ k : Fin n, (fun x (p : Fin n × ι) ↦ if p.1 = k then x p.2 else 0) '' P) := by
  have hmem : (0 : Fin n × ι → ℝ) ∈
      ⋃ k : Fin n, (fun x (p : Fin n × ι) ↦ if p.1 = k then x p.2 else 0) '' P :=
    Set.mem_iUnion.mpr ⟨⟨0, hn⟩, 0, h0, funext fun _ ↦ by simp⟩
  rw [iterFreeSum_def, Set.insert_eq_of_mem hmem]

theorem zero_mem_iterFreeSum {ι : Type*} (P : Set (ι → ℝ)) (n : ℕ) :
    (0 : Fin n × ι → ℝ) ∈ iterFreeSum P n :=
  subset_convexHull ℝ _ (Set.mem_insert 0 _)

theorem convex_iterFreeSum {ι : Type*} (P : Set (ι → ℝ)) (n : ℕ) :
    Convex ℝ (iterFreeSum P n) := convex_convexHull ℝ _

@[simp, grind =] theorem iterFreeSum_zero {ι : Type*} (P : Set (ι → ℝ)) :
    iterFreeSum P 0 = {0} := by simp [iterFreeSum_def]

theorem iterFreeSum_eq_reindexPolytope_indexedFreeSum {ι : Type*} (P : Set (ι → ℝ)) (n : ℕ) :
    iterFreeSum P n =
      reindexPolytope (Equiv.sigmaEquivProd (Fin n) ι) (indexedFreeSum (fun _ : Fin n ↦ P)) := by
  let e : ((_ : Fin n) × ι) ≃ Fin n × ι := Equiv.sigmaEquivProd (Fin n) ι
  let f : ((_ : Fin n) × ι → ℝ) ≃ₗ[ℝ] (Fin n × ι → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ e.symm
  rw [reindexPolytope_eq_image_affineEquiv]
  change iterFreeSum P n = f.toLinearMap '' indexedFreeSum (fun _ : Fin n ↦ P)
  rw [indexedFreeSum_def, f.toLinearMap.image_convexHull, Set.image_insert_eq, map_zero,
    iterFreeSum_def]
  congr 2; ext y; simp only [LinearEquiv.coe_coe, Set.mem_image, Set.mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, x, hx, rfl⟩; refine ⟨sigmaEmbed k x, ⟨k, x, hx, rfl⟩, funext fun ⟨m, i⟩ ↦ ?_⟩
    by_cases hmk : m = k
    · subst hmk; simp [f, e]
    · simp [f, e, sigmaEmbed_apply_of_ne hmk, hmk]
  · rintro ⟨_, ⟨k, x, hx, rfl⟩, rfl⟩; refine ⟨k, x, hx, funext fun ⟨m, i⟩ ↦ ?_⟩
    by_cases hmk : m = k
    · subst hmk; simp [f, e]
    · simp [f, e, sigmaEmbed_apply_of_ne hmk, hmk]

theorem isCompact_iterFreeSum {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsCompact P) (n : ℕ) : IsCompact (iterFreeSum P n) := by
  have := Fintype.ofFinite ι
  rw [iterFreeSum_eq_reindexPolytope_indexedFreeSum, reindexPolytope_eq_image_homeomorph]
  exact (isCompact_indexedFreeSum fun _ ↦ hP).image (reindexHomeomorph _).continuous

theorem isBounded_iterFreeSum {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) (n : ℕ) : Bornology.IsBounded (iterFreeSum P n) := by
  have := Fintype.ofFinite ι
  exact (isCompact_iterFreeSum hP.isCompact_closure n).isBounded.subset
    (convexHull_mono (Set.insert_subset_insert
      (Set.iUnion_mono fun _ ↦ Set.image_mono subset_closure)))

/-- Coordinate equivalence identifying $\iota \oplus (\mathrm{Fin}\,n \times \iota)$ with
$\mathrm{Fin}\,(n + 1) \times \iota$. -/
def finSuccProdEquiv (ι : Type*) (n : ℕ) : ι ⊕ (Fin n × ι) ≃ Fin (n + 1) × ι where
  toFun := Sum.elim (fun i ↦ (0, i)) (fun p ↦ (p.1.succ, p.2))
  invFun p := Fin.cases (Sum.inl p.2) (fun k ↦ Sum.inr (k, p.2)) p.1
  left_inv s := by rcases s with i | ⟨k, i⟩ <;> simp
  right_inv := fun ⟨m, i⟩ ↦ by refine Fin.cases ?_ (fun k ↦ ?_) m <;> simp

@[simp] lemma finSuccProdEquiv_inl (ι : Type*) (n : ℕ) (i : ι) :
    finSuccProdEquiv ι n (Sum.inl i) = (0, i) := by rfl

@[simp] lemma finSuccProdEquiv_inr (ι : Type*) (n : ℕ) (p : Fin n × ι) :
    finSuccProdEquiv ι n (Sum.inr p) = (p.1.succ, p.2) := by rfl

@[simp] lemma finSuccProdEquiv_symm_zero (ι : Type*) (n : ℕ) (i : ι) :
    (finSuccProdEquiv ι n).symm (0, i) = Sum.inl i := by simp [finSuccProdEquiv]

@[simp] lemma finSuccProdEquiv_symm_succ (ι : Type*) (n : ℕ) (k : Fin n) (i : ι) :
    (finSuccProdEquiv ι n).symm (k.succ, i) = Sum.inr (k, i) := by simp [finSuccProdEquiv]

/-- Reindexing identification of `LatticePolytope.iterFreeSum P (n + 1)` with
`LatticePolytope.freeSum P (LatticePolytope.iterFreeSum P n)`. -/
theorem iterFreeSum_succ_eq_reindexPolytope {ι : Type*} (P : Set (ι → ℝ)) (n : ℕ) :
    iterFreeSum P (n + 1) =
      reindexPolytope (finSuccProdEquiv ι n) (freeSum P (iterFreeSum P n)) := by
  let e := finSuccProdEquiv ι n
  let f : (ι ⊕ (Fin n × ι) → ℝ) →ₗ[ℝ] (Fin (n + 1) × ι → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ e.symm
  let g : (Fin n × ι → ℝ) →ₗ[ℝ] (Fin (n + 1) × ι → ℝ) :=
    { toFun := fun y ↦ f (Sum.elim (0 : ι → ℝ) y)
      map_add' := fun y₁ y₂ ↦ by
        ext p; dsimp [f]; cases e.symm p <;> simp
      map_smul' := fun c y ↦ by
        ext p; dsimp [f]; cases e.symm p <;> simp }
  rw [reindexPolytope_eq_image_affineEquiv]
  change iterFreeSum P (n + 1) = f '' freeSum P (iterFreeSum P n)
  rw [linear_image_freeSum]
  change _ = convexHull ℝ ((fun x ↦ f (Sum.elim x 0)) '' P ∪ g '' iterFreeSum P n)
  rw [iterFreeSum_def, iterFreeSum_def, g.image_convexHull, Set.image_insert_eq, map_zero,
    Set.image_iUnion]
  refine Set.Subset.antisymm
    (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min (Set.union_subset ?_ (convexHull_min ?_ (convex_convexHull ℝ _)))
      (convex_convexHull ℝ _))
  · intro z hz; simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_image] at hz
    rcases hz with rfl | ⟨k, x, hx, rfl⟩
    · exact subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _ (Set.mem_insert 0 _)))
    · refine Fin.cases ?_ (fun m ↦ ?_) k
      · refine subset_convexHull ℝ _ (Or.inl ⟨x, hx, funext fun ⟨r, i⟩ ↦ ?_⟩)
        refine Fin.cases ?_ (fun j ↦ ?_) r <;> simp [f, e]
      · refine subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨m, ⟨_, ⟨x, hx, rfl⟩,
            funext fun ⟨r, i⟩ ↦ ?_⟩⟩))))
        refine Fin.cases ?_ (fun j ↦ ?_) r
        · simp [g, f, e, (Fin.succ_ne_zero m).symm]
        · by_cases hjm : j = m <;> simp [g, f, e, hjm, Fin.succ_inj]
  · rintro _ ⟨x, hx, rfl⟩
    refine subset_convexHull ℝ _ (Set.mem_insert_of_mem _
      (Set.mem_iUnion.mpr ⟨0, ⟨x, hx, funext fun ⟨r, i⟩ ↦ ?_⟩⟩))
    refine Fin.cases ?_ (fun j ↦ ?_) r <;> simp [f, e]
  · intro z hz; simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_image] at hz
    rcases hz with rfl | ⟨m, _, ⟨x, hx, rfl⟩, rfl⟩
    · exact subset_convexHull ℝ _ (Set.mem_insert 0 _)
    · refine subset_convexHull ℝ _ (Set.mem_insert_of_mem _
        (Set.mem_iUnion.mpr ⟨m.succ, ⟨x, hx, funext fun ⟨r, i⟩ ↦ ?_⟩⟩))
      refine Fin.cases ?_ (fun j ↦ ?_) r
      · simp [g, f, e, (Fin.succ_ne_zero m).symm]
      · by_cases hjm : j = m <;> simp [g, f, e, hjm, Fin.succ_inj]

/-- Unimodular affine equivalence identifying `LatticePolytope.iterFreeSum P (n + 1)` with
`LatticePolytope.freeSum P (LatticePolytope.iterFreeSum P n)`. -/
theorem iterFreeSum_succ {ι : Type*} (P : Set (ι → ℝ)) (n : ℕ) :
    ∃ f : (ι ⊕ (Fin n × ι) → ℝ) ≃ᵃ[ℝ] (Fin (n + 1) × ι → ℝ),
      IsUnimodularAffineEquiv f ∧ f '' freeSum P (iterFreeSum P n) = iterFreeSum P (n + 1) := by
  let e := finSuccProdEquiv ι n
  refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ e.symm).toAffineEquiv,
    isUnimodularAffineEquiv_iff.mpr
      ⟨fun z ↦ ⟨z ∘ e.symm, funext fun _ ↦ rfl⟩, fun w ↦ ⟨w ∘ e, funext fun _ ↦ rfl⟩⟩, ?_⟩
  rw [← reindexPolytope_eq_image_affineEquiv, ← iterFreeSum_succ_eq_reindexPolytope]

end FreeSums

/-! ### Polar duality, affine dimension, integrality, and reflexivity of free sums -/

section FreeSumDualityAndReflexivity

universe u v

/-- **Polar Duality of Free Sums**: $(P \oplus Q)^\circ = P^\circ \times Q^\circ$. -/
theorem polarDual_freeSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    polarDual (freeSum P Q) = prodPolytope (polarDual P) (polarDual Q) := by
  rw [freeSum_def, polarDual_convexHull]; ext z
  simp only [mem_polarDual_iff, Set.mem_union, Set.mem_image, mem_prodPolytope]
  refine ⟨fun hz ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, ?_⟩
  · simpa [Fintype.sum_sum_type] using hz (Sum.elim x 0) (Or.inl ⟨x, hx, rfl⟩)
  · simpa [Fintype.sum_sum_type] using hz (Sum.elim 0 y) (Or.inr ⟨y, hy, rfl⟩)
  · rintro ⟨hzP, hzQ⟩ _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · simpa [Fintype.sum_sum_type] using hzP x hx
    · simpa [Fintype.sum_sum_type] using hzQ y hy

private lemma isBounded_polarDual_of_zero_mem_interior {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP0 : (0 : ι → ℝ) ∈ interior P) :
    Bornology.IsBounded (polarDual P) := by
  classical
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hP0)
  refine (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mpr ⟨2 / r, fun y hy ↦ ?_⟩
  rw [mem_polarDual_iff] at hy
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hsingle : ∀ c : ℝ, |c| < r → Pi.single i c ∈ P := fun c hc ↦ hb (by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]; intro j
    by_cases hji : j = i
    · subst hji; simpa [Real.norm_eq_abs] using hc
    · simp [Pi.single_eq_of_ne hji, hr])
  have hsum : ∀ c : ℝ, ∑ j : ι, (Pi.single i c : ι → ℝ) j * y j = c * y i := fun c ↦ by
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same]
  have h1 := hy _ (hsingle (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith))
  have h2 := hy _ (hsingle (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith))
  rw [hsum] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by rw [← neg_div, div_le_iff₀ hr]; linarith, by rw [le_div_iff₀ hr]; linarith⟩

/-- **Polar Duality of Cartesian Products**: $(P \times Q)^\circ = P^\circ \oplus Q^\circ$ when
$P, Q$ are closed, convex, and contain $0$ in their interiors. -/
theorem polarDual_prodPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hPcl : IsClosed P) (hPconv : Convex ℝ P) (hP0 : (0 : ι → ℝ) ∈ interior P)
    (hQcl : IsClosed Q) (hQconv : Convex ℝ Q) (hQ0 : (0 : κ → ℝ) ∈ interior Q) :
    polarDual (prodPolytope P Q) = freeSum (polarDual P) (polarDual Q) := by
  have hbndP := isBounded_polarDual_of_zero_mem_interior hP0
  have hbndQ := isBounded_polarDual_of_zero_mem_interior hQ0
  have hcptP : IsCompact (polarDual P) :=
    (isClosed_polarDual P).closure_eq ▸ hbndP.isCompact_closure
  have hcptQ : IsCompact (polarDual Q) :=
    (isClosed_polarDual Q).closure_eq ▸ hbndQ.isCompact_closure
  have hclFS : IsClosed (freeSum (polarDual P) (polarDual Q)) :=
    (isCompact_freeSum hcptP hcptQ).isClosed
  have hb := polarDual_polarDual_of_isClosed_of_convex hclFS (convex_freeSum _ _)
    (zero_mem_freeSum_of_left (zero_mem_polarDual P))
  rw [polarDual_freeSum,
    polarDual_polarDual_of_isClosed_of_convex hPcl hPconv (interior_subset hP0),
    polarDual_polarDual_of_isClosed_of_convex hQcl hQconv (interior_subset hQ0)] at hb
  exact hb

/-- **Polar Duality of Indexed Free Sums**:
$\bigl(\bigoplus_{a \in \alpha} P_a\bigr)^\circ = \prod_{a \in \alpha} P_a^\circ$. -/
theorem polarDual_indexedFreeSum {α : Type*} [Fintype α] {ι : α → Type*}
    [∀ a, Fintype (ι a)] (P : ∀ a, Set (ι a → ℝ)) :
    polarDual (indexedFreeSum P) = piPolytope (fun a ↦ polarDual (P a)) := by
  classical
  rw [indexedFreeSum_def, polarDual_convexHull, polarDual_insert_zero]
  have hpair : ∀ (y : (a : α) × ι a → ℝ) (a : α) (x : ι a → ℝ),
      ∑ p : (b : α) × ι b, sigmaEmbed a x p * y p = ∑ i : ι a, x i * y ⟨a, i⟩ := by
    intro y a x
    rw [Fintype.sum_sigma, Finset.sum_eq_single a
      (fun b _ hba ↦ Finset.sum_eq_zero fun i _ ↦ by rw [sigmaEmbed_apply_of_ne hba, zero_mul])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sigmaEmbed_apply_self]
  ext y
  simp only [mem_polarDual_iff, Set.mem_iUnion, Set.mem_image, mem_piPolytope]
  refine ⟨fun hy a x hx ↦ ?_, fun hy z hz ↦ ?_⟩
  · have h := hy (sigmaEmbed a x) ⟨a, x, hx, rfl⟩
    rwa [hpair] at h
  · rcases hz with ⟨a, x, hx, rfl⟩
    rw [hpair]; exact hy a x hx

private lemma vectorSpan_convexHull_eq {α : Type*} (S : Set (α → ℝ)) :
    vectorSpan ℝ (convexHull ℝ S) = vectorSpan ℝ S := by
  have haff : affineSpan ℝ (convexHull ℝ S) = affineSpan ℝ S :=
    le_antisymm (affineSpan_le.mpr (convexHull_subset_affineSpan S))
      (affineSpan_mono ℝ (subset_convexHull ℝ S))
  rw [← direction_affineSpan, haff, direction_affineSpan]

private lemma vectorSpan_eq_span_of_zero_mem {α : Type*} {S : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ S) :
    vectorSpan ℝ S = Submodule.span ℝ S := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx ↦
    by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx h0)
  rw [vectorSpan_def]; refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simpa [vsub_eq_sub] using
    Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

/-- **Additivity of Affine Dimension on Free Sums**: for $0 \in P$ and $0 \in Q$,
$\dim_{\mathrm{aff}}(P \oplus Q) = \dim_{\mathrm{aff}}(P) + \dim_{\mathrm{aff}}(Q)$. -/
theorem affineDim_freeSum {ι κ : Type*} [Finite ι] [Finite κ]
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP0 : (0 : ι → ℝ) ∈ P) (hQ0 : (0 : κ → ℝ) ∈ Q) :
    affineDim (freeSum P Q) = affineDim P + affineDim Q := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  let e : (ι ⊕ κ → ℝ) ≃ₗ[ℝ] (ι → ℝ) × (κ → ℝ) := LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ
  let U : Set (ι ⊕ κ → ℝ) := (fun x ↦ Sum.elim x (0 : κ → ℝ)) '' P ∪
      (fun y ↦ Sum.elim (0 : ι → ℝ) y) '' Q
  have h0U : (0 : ι ⊕ κ → ℝ) ∈ U :=
    Or.inl ⟨0, hP0, funext fun s ↦ by cases s <;> rfl⟩
  have hmap : Submodule.map (e : (ι ⊕ κ → ℝ) →ₗ[ℝ] (ι → ℝ) × (κ → ℝ))
      (vectorSpan ℝ (freeSum P Q)) = (vectorSpan ℝ P).prod (vectorSpan ℝ Q) := by
    rw [freeSum_def, vectorSpan_convexHull_eq, vectorSpan_eq_span_of_zero_mem h0U,
      vectorSpan_eq_span_of_zero_mem hP0, vectorSpan_eq_span_of_zero_mem hQ0, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨_, (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩), rfl⟩
      · exact ⟨Submodule.subset_span hx, Submodule.zero_mem _⟩
      · exact ⟨Submodule.zero_mem _, Submodule.subset_span hy⟩
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      dsimp only at hu hv
      have hu' : (u, (0 : κ → ℝ)) ∈ Submodule.span ℝ (e '' U) := by
        induction hu using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span ⟨Sum.elim x 0, Or.inl ⟨x, hx, rfl⟩, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add a b _ _ iha ihb => simpa using Submodule.add_mem _ iha ihb
        | smul c a _ iha => simpa using Submodule.smul_mem _ c iha
      have hv' : ((0 : ι → ℝ), v) ∈ Submodule.span ℝ (e '' U) := by
        induction hv using Submodule.span_induction with
        | mem y hy => exact Submodule.subset_span ⟨Sum.elim 0 y, Or.inr ⟨y, hy, rfl⟩, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add a b _ _ iha ihb => simpa using Submodule.add_mem _ iha ihb
        | smul c a _ iha => simpa using Submodule.smul_mem _ c iha
      simpa using Submodule.add_mem _ hu' hv'
  have hprod_equiv :
      ((vectorSpan ℝ P).prod (vectorSpan ℝ Q) : Submodule ℝ ((ι → ℝ) × (κ → ℝ))) ≃ₗ[ℝ]
        (vectorSpan ℝ P) × (vectorSpan ℝ Q) :=
    { toFun := fun v ↦ (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
      invFun := fun v ↦ ⟨(v.1.1, v.2.1), ⟨v.1.2, v.2.2⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [affineDim_def, ← LinearEquiv.finrank_map_eq e, hmap,
    LinearEquiv.finrank_eq hprod_equiv, Module.finrank_prod, affineDim_def, affineDim_def]

/-- **Additivity of Affine Dimension on Indexed Free Sums**: when $0 \in P_a$ for every $a$,
$\dim_{\mathrm{aff}}\bigl(\bigoplus_{a \in \alpha} P_a\bigr) =
\sum_{a \in \alpha} \dim_{\mathrm{aff}}(P_a)$. -/
theorem affineDim_indexedFreeSum {α : Type u} [Fintype α] {ι : α → Type v}
    [∀ a, Finite (ι a)] {P : ∀ a, Set (ι a → ℝ)}
    (hP0 : ∀ a, (0 : ι a → ℝ) ∈ P a) :
    affineDim (indexedFreeSum P) = ∑ a : α, affineDim (P a) := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type u) _ ↦ ∀ {ι : α → Type v} [∀ a, Finite (ι a)] {P : ∀ a, Set (ι a → ℝ)},
      (∀ a, (0 : ι a → ℝ) ∈ P a) →
      affineDim (indexedFreeSum P) = ∑ a : α, affineDim (P a))
    ?_ ?_ ?_ α hP0
  · intro β γ _ e ih ι _ P hP0
    let _ : Fintype β := Fintype.ofEquiv γ e.symm
    rw [indexedFreeSum_reindex e, affineDim_reindexPolytope, ih (fun b ↦ hP0 (e b)),
      e.sum_comp (fun a ↦ affineDim (P a))]
  · intro ι _ P _
    rw [indexedFreeSum_empty, affineDim_singleton_zero]; simp
  · intro β _ ih ι _ P hP0
    rw [indexedFreeSum_option_eq_reindexPolytope, affineDim_reindexPolytope,
      affineDim_freeSum (hP0 none) (zero_mem_indexedFreeSum _),
      ih (fun b ↦ hP0 (some b)), Fintype.sum_option]

/-- **Affine Dimension of Iterated Free Sums**: when $0 \in P$,
$\dim_{\mathrm{aff}}(P^{\oplus n}) = n \cdot \dim_{\mathrm{aff}}(P)$ for all $n \in \mathbb{N}$. -/
theorem affineDim_iterFreeSum {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP0 : (0 : ι → ℝ) ∈ P) (n : ℕ) :
    affineDim (iterFreeSum P n) = n * affineDim P := by
  rw [iterFreeSum_eq_reindexPolytope_indexedFreeSum, affineDim_reindexPolytope,
    affineDim_indexedFreeSum (fun _ : Fin n ↦ hP0), Finset.sum_const, Finset.card_fin, smul_eq_mul]

/-- Binary free sums preserve integrality of polytopes. -/
theorem isIntegralPolytope_freeSum {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : IsIntegralPolytope P) (hQ : IsIntegralPolytope Q) :
    IsIntegralPolytope (freeSum P Q) := by
  classical
  obtain ⟨S, rfl⟩ := isIntegralPolytope_iff.mp hP
  obtain ⟨T, rfl⟩ := isIntegralPolytope_iff.mp hQ
  let inlLin : (ι → ℝ) →ₗ[ℝ] (ι ⊕ κ → ℝ) :=
    { toFun := fun x ↦ Sum.elim x 0, map_add' := fun _ _ ↦ funext fun s ↦ by cases s <;> simp,
      map_smul' := fun _ _ ↦ funext fun s ↦ by cases s <;> simp }
  let inrLin : (κ → ℝ) →ₗ[ℝ] (ι ⊕ κ → ℝ) :=
    { toFun := fun y ↦ Sum.elim 0 y, map_add' := fun _ _ ↦ funext fun s ↦ by cases s <;> simp,
      map_smul' := fun _ _ ↦ funext fun s ↦ by cases s <;> simp }
  rw [isIntegralPolytope_iff]
  refine ⟨S.image (fun v ↦ Sum.elim v (0 : κ → ℤ)) ∪ T.image (fun w ↦ Sum.elim (0 : ι → ℤ) w), ?_⟩
  have himgL : inlLin '' convexHull ℝ (intCast '' (S : Set (ι → ℤ))) =
      convexHull ℝ (intCast '' (S.image (fun v ↦ Sum.elim v (0 : κ → ℤ)) : Set (ι ⊕ κ → ℤ))) := by
    rw [inlLin.image_convexHull]; congr 1; ext z
    simp only [Finset.coe_image, Set.mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, h⟩ ↦ ⟨v, hv, ?_⟩⟩ <;>
      · rw [← h]; ext s; cases s <;> simp [inlLin]
  have himgR : inrLin '' convexHull ℝ (intCast '' (T : Set (κ → ℤ))) =
      convexHull ℝ (intCast '' (T.image (fun w ↦ Sum.elim (0 : ι → ℤ) w) : Set (ι ⊕ κ → ℤ))) := by
    rw [inrLin.image_convexHull]; congr 1; ext z
    simp only [Finset.coe_image, Set.mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, ?_⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw, ?_⟩⟩ <;>
      · rw [← h]; ext s; cases s <;> simp [inrLin]
  rw [freeSum_def]
  change convexHull ℝ (inlLin '' _ ∪ inrLin '' _) = _
  rw [himgL, himgR, Finset.coe_union, Set.image_union]
  exact Set.Subset.antisymm
    (convexHull_min (Set.union_subset (convexHull_mono Set.subset_union_left)
      (convexHull_mono Set.subset_union_right)) (convex_convexHull ℝ _))
    (convexHull_mono (Set.union_subset ((subset_convexHull ℝ _).trans Set.subset_union_left)
      ((subset_convexHull ℝ _).trans Set.subset_union_right)))

/-- Cartesian products preserve integrality of polytopes. -/
theorem isIntegralPolytope_prodPolytope {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : IsIntegralPolytope P) (hQ : IsIntegralPolytope Q) :
    IsIntegralPolytope (prodPolytope P Q) := by
  classical
  obtain ⟨S, rfl⟩ := isIntegralPolytope_iff.mp hP
  obtain ⟨T, rfl⟩ := isIntegralPolytope_iff.mp hQ
  rw [isIntegralPolytope_iff]
  refine ⟨(S ×ˢ T).image (fun p : (ι → ℤ) × (κ → ℤ) ↦ Sum.elim p.1 p.2), ?_⟩
  rw [prodPolytope_convexHull]; congr 1; ext z
  simp only [mem_prodPolytope, Set.mem_image, Finset.coe_image, Finset.coe_product, Set.mem_prod]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨v, hv, hvl⟩, ⟨w, hw, hwr⟩⟩
    refine ⟨Sum.elim v w, ⟨(v, w), ⟨hv, hw⟩, rfl⟩, funext fun s ↦ ?_⟩
    cases s with | inl i => exact congrFun hvl i | inr j => exact congrFun hwr j
  · rintro ⟨_, ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩, rfl⟩
    exact ⟨⟨v, hv, funext fun _ ↦ rfl⟩, ⟨w, hw, funext fun _ ↦ rfl⟩⟩

/-- Indexed free sums preserve integrality of polytopes. -/
theorem isIntegralPolytope_indexedFreeSum {α : Type u} [Finite α] {ι : α → Type v}
    {P : ∀ a, Set (ι a → ℝ)} (hP : ∀ a, IsIntegralPolytope (P a)) :
    IsIntegralPolytope (indexedFreeSum P) := by
  have := Fintype.ofFinite α
  refine Fintype.induction_empty_option
    (P := fun (α : Type u) _ ↦ ∀ {ι : α → Type v} {P : ∀ a, Set (ι a → ℝ)},
      (∀ a, IsIntegralPolytope (P a)) → IsIntegralPolytope (indexedFreeSum P))
    ?_ ?_ ?_ α hP
  · intro β γ _ e ih ι P hP
    rw [indexedFreeSum_reindex e]
    exact isIntegralPolytope_reindexPolytope _ (ih fun b ↦ hP (e b))
  · intro ι P _
    rw [indexedFreeSum_empty]; exact isIntegralPolytope_singleton_zero _
  · intro β _ ih ι P hP
    rw [indexedFreeSum_option_eq_reindexPolytope]
    exact isIntegralPolytope_reindexPolytope _
      (isIntegralPolytope_freeSum (hP none) (ih fun b ↦ hP (some b)))

/-- Iterated free sums preserve integrality of polytopes for all $n \in \mathbb{N}$. -/
theorem isIntegralPolytope_iterFreeSum {ι : Type*} {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) (n : ℕ) : IsIntegralPolytope (iterFreeSum P n) := by
  rw [iterFreeSum_eq_reindexPolytope_indexedFreeSum]
  exact isIntegralPolytope_reindexPolytope _ (isIntegralPolytope_indexedFreeSum fun _ ↦ hP)

/-- **Reflexivity of Free Sums**: for convex sets $P, Q$ containing $0$, $P \oplus Q$ is
reflexive iff both $P$ and $Q$ are reflexive. -/
theorem isReflexive_freeSum_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hPconv : Convex ℝ P) (hP0 : (0 : ι → ℝ) ∈ P)
    (hQconv : Convex ℝ Q) (hQ0 : (0 : κ → ℝ) ∈ Q) :
    IsReflexive (freeSum P Q) ↔ IsReflexive P ∧ IsReflexive Q := by
  let projL : (ι ⊕ κ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun z ↦ z ∘ Sum.inl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let projR : (ι ⊕ κ → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun z ↦ z ∘ Sum.inr, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨fun hrefl ↦ ?_, fun ⟨hP, hQ⟩ ↦ ?_⟩
  · obtain ⟨U, hU⟩ := isIntegralPolytope_iff.mp hrefl.isIntegralPolytope
    have hpol := hrefl.isIntegralPolytope_polarDual
    rw [polarDual_freeSum] at hpol
    obtain ⟨W, hW⟩ := isIntegralPolytope_iff.mp hpol
    have hprojL_FS : projL '' freeSum P Q = P := by
      ext x
      refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ⟨Sum.elim x 0, sumElimLeft_mem_freeSum hx, rfl⟩⟩
      obtain ⟨t, ht, x', hx', _, _, rfl⟩ := (mem_freeSum_iff hPconv hQconv hP0 hQ0).mp hz
      rw [← hzx, show projL (Sum.elim ((1 - t) • x') (t • _)) = (1 - t) • x' + t • (0 : ι → ℝ)
        by rw [smul_zero, add_zero]; rfl]
      exact hPconv hx' hP0 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hprojR_FS : projR '' freeSum P Q = Q := by
      ext y
      refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hy ↦ ⟨Sum.elim 0 y, sumElimRight_mem_freeSum hy, rfl⟩⟩
      obtain ⟨t, ht, _, _, y', hy', rfl⟩ := (mem_freeSum_iff hPconv hQconv hP0 hQ0).mp hz
      rw [← hzy, show projR (Sum.elim _ (t • y')) = (1 - t) • (0 : κ → ℝ) + t • y'
        by rw [smul_zero, zero_add]; rfl]
      exact hQconv hQ0 hy' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hproj_int : ∀ (M : Finset (ι ⊕ κ → ℤ)) (A : Set (ι ⊕ κ → ℝ)),
        A = convexHull ℝ (intCast '' (M : Set (ι ⊕ κ → ℤ))) →
        IsIntegralPolytope (projL '' A) ∧ IsIntegralPolytope (projR '' A) := by
      classical
      intro M A hA
      rw [isIntegralPolytope_iff, isIntegralPolytope_iff]
      refine ⟨⟨M.image (fun z ↦ z ∘ Sum.inl), ?_⟩, ⟨M.image (fun z ↦ z ∘ Sum.inr), ?_⟩⟩
      · rw [hA, projL.image_convexHull]; congr 1; ext u
        simp only [Finset.coe_image, Set.mem_image, exists_exists_and_eq_and]
        exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h⟩⟩
      · rw [hA, projR.image_convexHull]; congr 1; ext v
        simp only [Finset.coe_image, Set.mem_image, exists_exists_and_eq_and]
        exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h⟩⟩
    obtain ⟨hintP, hintQ⟩ := hproj_int U (freeSum P Q) hU
    rw [hprojL_FS] at hintP; rw [hprojR_FS] at hintQ
    have hpolL : projL '' prodPolytope (polarDual P) (polarDual Q) = polarDual P := by
      ext u; exact ⟨fun ⟨z, hz, hzu⟩ ↦ hzu ▸ (mem_prodPolytope.mp hz).1,
        fun hu ↦ ⟨Sum.elim u 0, mem_prodPolytope.mpr ⟨hu, zero_mem_polarDual Q⟩, rfl⟩⟩
    have hpolR : projR '' prodPolytope (polarDual P) (polarDual Q) = polarDual Q := by
      ext v; exact ⟨fun ⟨z, hz, hzv⟩ ↦ hzv ▸ (mem_prodPolytope.mp hz).2,
        fun hv ↦ ⟨Sum.elim 0 v, mem_prodPolytope.mpr ⟨zero_mem_polarDual P, hv⟩, rfl⟩⟩
    obtain ⟨hpolP, hpolQ⟩ := hproj_int W (prodPolytope (polarDual P) (polarDual Q)) hW
    rw [hpolL] at hpolP; rw [hpolR] at hpolQ
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hrefl.zero_mem_interior)
    have h0P : (0 : ι → ℝ) ∈ interior P :=
      mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun x hx ↦
        hprojL_FS ▸ ⟨Sum.elim x 0, hball (by
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hx ⊢
          rintro (i | j); · exact hx i
          · simp [hr]), rfl⟩⟩)
    have h0Q : (0 : κ → ℝ) ∈ interior Q :=
      mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun y hy ↦
        hprojR_FS ▸ ⟨Sum.elim 0 y, hball (by
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hy ⊢
          rintro (i | j); · simp [hr]
          · exact hy j), rfl⟩⟩)
    exact ⟨isReflexive_iff.mpr ⟨hintP, h0P, hpolP⟩, isReflexive_iff.mpr ⟨hintQ, h0Q, hpolQ⟩⟩
  · obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp hP.zero_mem_interior)
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp hQ.zero_mem_interior)
    let r : ℝ := min r₁ r₂ / 2
    have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
    have hrL : 2 * r ≤ r₁ := by dsimp [r]; linarith [min_le_left r₁ r₂]
    have hrR : 2 * r ≤ r₂ := by dsimp [r]; linarith [min_le_right r₁ r₂]
    have h0FS : (0 : ι ⊕ κ → ℝ) ∈ interior (freeSum P Q) := by
      refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun z hz ↦ ?_⟩)
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hz
      have hx_mem : (2 : ℝ) • (z ∘ Sum.inl) ∈ P := hb₁ (by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₁]; intro i
        have hi := hz (Sum.inl i)
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          Nat.abs_ofNat] at hi ⊢; linarith)
      have hy_mem : (2 : ℝ) • (z ∘ Sum.inr) ∈ Q := hb₂ (by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₂]; intro j
        have hj := hz (Sum.inr j)
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          Nat.abs_ofNat] at hj ⊢; linarith)
      refine (mem_freeSum_iff hPconv hQconv hP0 hQ0).mpr
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, (2 : ℝ) • (z ∘ Sum.inl), hx_mem,
          (2 : ℝ) • (z ∘ Sum.inr), hy_mem, funext fun s ↦ ?_⟩
      cases s <;> (simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Function.comp_apply,
        smul_eq_mul]; ring)
    refine isReflexive_iff.mpr ⟨isIntegralPolytope_freeSum hP.isIntegralPolytope
      hQ.isIntegralPolytope, h0FS, ?_⟩
    rw [polarDual_freeSum]
    exact isIntegralPolytope_prodPolytope hP.isIntegralPolytope_polarDual
      hQ.isIntegralPolytope_polarDual

theorem IsReflexive.freeSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} (hP : IsReflexive P) (hQ : IsReflexive Q) :
    IsReflexive (LatticePolytope.freeSum P Q) :=
  (isReflexive_freeSum_iff hP.isIntegralPolytope.convex hP.zero_mem
    hQ.isIntegralPolytope.convex hQ.zero_mem).mpr ⟨hP, hQ⟩

/-- **Reflexivity of Indexed Free Sums**: any finite indexed free sum of reflexive polytopes is
reflexive (including the empty free sum $\{0\}$). -/
theorem isReflexive_indexedFreeSum {α : Type u} [Fintype α]
    {ι : α → Type v} [∀ a, Fintype (ι a)] {Q : ∀ a, Set (ι a → ℝ)}
    (hQ : ∀ a, IsReflexive (Q a)) :
    IsReflexive (indexedFreeSum Q) := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type u) _ ↦ ∀ {ι : α → Type v} [∀ a, Fintype (ι a)] {Q : ∀ a, Set (ι a → ℝ)},
      (∀ a, IsReflexive (Q a)) → IsReflexive (indexedFreeSum Q))
    ?_ ?_ ?_ α hQ
  · intro β γ _ e ih ι _ Q hQ
    let _ : Fintype β := Fintype.ofEquiv γ e.symm
    rw [indexedFreeSum_reindex e]; exact isReflexive_reindexPolytope _ (ih fun b ↦ hQ (e b))
  · intro ι _ Q _
    rw [indexedFreeSum_empty]; exact isReflexive_singleton_zero_of_isEmpty _
  · intro β _ ih ι _ Q hQ
    rw [indexedFreeSum_option_eq_reindexPolytope]
    exact isReflexive_reindexPolytope _ ((hQ none).freeSum (ih fun b ↦ hQ (some b)))

/-- **Reflexivity of Iterated Free Sums**: $Q^{\oplus n}$ is reflexive for every reflexive
polytope $Q$ and every $n \in \mathbb{N}$. -/
theorem isReflexive_iterFreeSum {ι : Type*} [Fintype ι] {Q : Set (ι → ℝ)}
    (hQ : IsReflexive Q) (n : ℕ) : IsReflexive (iterFreeSum Q n) := by
  rw [iterFreeSum_eq_reindexPolytope_indexedFreeSum]
  exact isReflexive_reindexPolytope _ (isReflexive_indexedFreeSum fun _ : Fin n ↦ hQ)

end FreeSumDualityAndReflexivity

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- $[-1, 1] \oplus [-1, 1]$ (the 2-dimensional cross-polytope) is reflexive. -/
theorem isReflexive_freeSum_symmUnitInterval :
    IsReflexive (freeSum symmUnitInterval symmUnitInterval) :=
  isReflexive_symmUnitInterval.freeSum isReflexive_symmUnitInterval

theorem affineDim_freeSum_symmUnitInterval :
    affineDim (freeSum symmUnitInterval symmUnitInterval) = 2 := by
  have h1 : affineDim symmUnitInterval = 1 := by
    simpa using affineDim_eq_card_of_nonempty_interior
      ⟨0, isReflexive_symmUnitInterval.zero_mem_interior⟩
  rw [affineDim_freeSum isReflexive_symmUnitInterval.zero_mem
    isReflexive_symmUnitInterval.zero_mem, h1]

/-- $[-1, 2] \oplus [-1, 1]$ is an integral polytope containing $0$ in its interior, yet is not
reflexive because its first summand $[-1, 2]$ is not reflexive. -/
theorem not_isReflexive_freeSum_asymInterval_symmUnitInterval :
    ¬ IsReflexive (freeSum asymInterval symmUnitInterval) := by
  intro h
  have hasym := (isReflexive_freeSum_iff
    isIntegralPolytope_asymInterval.convex (interior_subset zero_mem_interior_asymInterval)
    isReflexive_symmUnitInterval.isIntegralPolytope.convex
    isReflexive_symmUnitInterval.zero_mem).mp h
  exact not_isReflexive_asymInterval hasym.1

end Witnesses

end LatticePolytope
