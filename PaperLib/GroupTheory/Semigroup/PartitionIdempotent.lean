module

public import PaperLib.GroupTheory.Semigroup.PartitionMonoid

import Mathlib.GroupTheory.Perm.Sign

/-!
# Idempotents, Decomposition, and Idempotent Generation in $\mathcal{P}_X$

Formalizes the first half of Section `\label{sec:partition-idempotents}` of `PartitionMonoid.tex`
for `Semigroup.PartitionDiagram X`: explicit $3$-layer product relations, connectedness
(`IsConnected`), indexed direct sums (`sigmaUnion`, `iSupUnion`), component restriction (`restrict`,
`restrictToBlock`), super-kernel idempotent decomposition
(`isIdempotentElem_iff_superKer_components`), and the idempotent-generated submonoid
(`mem_closure_idempotents_iff`, `closure_idempotents_eq`).

## Main declarations

- `Semigroup.PartitionDiagram.prodGraphSetoid_mid_iff`,
  `Semigroup.PartitionDiagram.mul_rel_inl_inl_iff`,
  `Semigroup.PartitionDiagram.mul_rel_inl_inr_iff`,
  `Semigroup.PartitionDiagram.mul_rel_inr_inr_iff`: $3$-layer product relations.
- `Semigroup.PartitionDiagram.IsConnected`, `Semigroup.PartitionDiagram.sigmaUnion`,
  `Semigroup.PartitionDiagram.iSupUnion`, `Semigroup.PartitionDiagram.restrict`,
  `Semigroup.PartitionDiagram.restrictToBlock`, `Semigroup.PartitionDiagram.rankZero`,
  `Semigroup.PartitionDiagram.singleTransversal`,
  `Semigroup.PartitionDiagram.isIdempotentElem_iff_superKer_components_subsingleton`,
  `Semigroup.PartitionDiagram.isIdempotentElem_iff_superKer_components`: direct sums and `prop:EPn`.
- `Semigroup.PartitionDiagram.mem_closure_idempotents_iff`,
  `Semigroup.PartitionDiagram.closure_idempotents_eq`: `thm:partition-idempotent-generated`.
- `Semigroup.PartitionDiagram.exists_isIdempotentElem_not_isConnected_fin3`,
  `Semigroup.PartitionDiagram.exists_mem_closure_idempotents_ne_one_fin3`,
  `Semigroup.PartitionDiagram.exists_not_mem_closure_idempotents_fin3`: `[Nontrivial]` witnesses.
-/

@[expose] public section

universe u

namespace Semigroup

namespace PartitionDiagram

/-! ### 1. Explicit Product Graph Characterization -/

section ProductGraph

variable {X : Type u}

/-- Extensionality for `PartitionDiagram X` split into the three relation blocks. -/
theorem ext_rel_three {a b : PartitionDiagram X}
    (hll : ∀ x y, a.Rel (Sum.inl x) (Sum.inl y) ↔ b.Rel (Sum.inl x) (Sum.inl y))
    (hlr : ∀ x y, a.Rel (Sum.inl x) (Sum.inr y) ↔ b.Rel (Sum.inl x) (Sum.inr y))
    (hrr : ∀ x y, a.Rel (Sum.inr x) (Sum.inr y) ↔ b.Rel (Sum.inr x) (Sum.inr y)) : a = b :=
  ext_rel_iff.mpr fun u v ↦ by
    rcases u with x | x <;> rcases v with y | y
    · exact hll x y
    · exact hlr x y
    · exact ⟨fun h ↦ b.rel_symm ((hlr y x).mp (a.rel_symm h)),
        fun h ↦ a.rel_symm ((hlr y x).mpr (b.rel_symm h))⟩
    · exact hrr x y

private noncomputable def prodLabel (a b : PartitionDiagram X) :
    Fin 3 × X → Quotient (a.coker ⊔ b.ker) ⊕ Quotient a.ker ⊕ Quotient b.coker :=
  let _ := Classical.decPred (· ∈ a.dom); let _ := Classical.decPred (· ∈ b.codom)
  fun p ↦ match p.1 with
    | 0 => if hx : p.2 ∈ a.dom then Sum.inl (Quotient.mk _ (Classical.choose hx))
        else Sum.inr (Sum.inl (Quotient.mk a.ker p.2))
    | 1 => Sum.inl (Quotient.mk _ p.2)
    | 2 => if hz : p.2 ∈ b.codom then Sum.inl (Quotient.mk _ (Classical.choose hz))
        else Sum.inr (Sum.inr (Quotient.mk b.coker p.2))

private lemma prodGraphSetoid_le_ker_prodLabel (a b : PartitionDiagram X) :
    prodGraphSetoid a b ≤ Setoid.ker (prodLabel a b) := by
  classical
  have hL : a.coker ≤ a.coker ⊔ b.ker := le_sup_left
  have hR : b.ker ≤ a.coker ⊔ b.ker := le_sup_right
  rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
  · rintro (u | u) (v | v) h
    · change prodLabel a b (0, u) = prodLabel a b (0, v); dsimp only [prodLabel]
      by_cases hu : u ∈ a.dom
      · have hv := dom_closed_ker hu h; simp only [hu, hv, ↓reduceDIte]
        exact congrArg Sum.inl (Quotient.sound (hL (a.rel_trans
          (a.rel_symm (Classical.choose_spec hu)) (a.rel_trans h (Classical.choose_spec hv)))))
      · simp only [hu, show v ∉ a.dom from fun hv ↦ hu (dom_closed_ker hv (a.rel_symm h)),
          ↓reduceDIte]
        exact congrArg (Sum.inr ∘ Sum.inl) (Quotient.sound h)
    · have hu : u ∈ a.dom := ⟨v, h⟩
      change prodLabel a b (0, u) = Sum.inl (Quotient.mk _ v)
      dsimp only [prodLabel]; simp only [hu, ↓reduceDIte]
      exact congrArg Sum.inl (Quotient.sound (hL (a.rel_trans
        (a.rel_symm (Classical.choose_spec hu)) h)))
    · have hv : v ∈ a.dom := ⟨u, a.rel_symm h⟩
      change Sum.inl (Quotient.mk _ u) = prodLabel a b (0, v)
      dsimp only [prodLabel]; simp only [hv, ↓reduceDIte]
      exact congrArg Sum.inl (Quotient.sound (hL (a.rel_trans h (Classical.choose_spec hv))))
    · exact congrArg Sum.inl (Quotient.sound (hL h))
  · rintro (u | u) (v | v) h
    · exact congrArg Sum.inl (Quotient.sound (hR h))
    · have hv : v ∈ b.codom := ⟨u, h⟩
      change Sum.inl (Quotient.mk _ u) = prodLabel a b (2, v)
      dsimp only [prodLabel]; simp only [hv, ↓reduceDIte]
      exact congrArg Sum.inl (Quotient.sound (hR (b.rel_trans h
        (b.rel_symm (Classical.choose_spec hv)))))
    · have hu : u ∈ b.codom := ⟨v, b.rel_symm h⟩
      change prodLabel a b (2, u) = Sum.inl (Quotient.mk _ v)
      dsimp only [prodLabel]; simp only [hu, ↓reduceDIte]
      exact congrArg Sum.inl (Quotient.sound (hR (b.rel_trans (Classical.choose_spec hu) h)))
    · change prodLabel a b (2, u) = prodLabel a b (2, v); dsimp only [prodLabel]
      by_cases hu : u ∈ b.codom
      · have hv := codom_closed_coker hu h; simp only [hu, hv, ↓reduceDIte]
        exact congrArg Sum.inl (Quotient.sound (hR (b.rel_trans (Classical.choose_spec hu)
          (b.rel_trans h (b.rel_symm (Classical.choose_spec hv))))))
      · simp only [hu, show v ∉ b.codom from fun hv ↦ hu (codom_closed_coker hv (b.rel_symm h)),
          ↓reduceDIte]
        exact congrArg (Sum.inr ∘ Sum.inr) (Quotient.sound h)

/-- Middle-layer connectivity in `prodGraphSetoid a b` coincides with `a.coker ⊔ b.ker`. -/
theorem prodGraphSetoid_mid_iff (a b : PartitionDiagram X) {x y : X} :
    prodGraphSetoid a b (1, x) (1, y) ↔ (a.coker ⊔ b.ker) x y :=
  ⟨fun h ↦ Quotient.exact (Sum.inl.inj (prodGraphSetoid_le_ker_prodLabel a b h)),
    fun h ↦ (sup_le (fun _ _ h' ↦ (le_prodUpper a b) (show a.Rel (Sum.inr _) (Sum.inr _) from h'))
      (fun _ _ h' ↦ (le_prodLower a b) (show b.Rel (Sum.inl _) (Sum.inl _) from h')) :
      a.coker ⊔ b.ker ≤ (prodGraphSetoid a b).comap (1, ·)) h⟩

/-- Explicit upper-upper relation characterization for `a * b`. -/
theorem mul_rel_inl_inl_iff {a b : PartitionDiagram X} {x x' : X} :
    (a * b).Rel (Sum.inl x) (Sum.inl x') ↔
      a.ker x x' ∨ ∃ y y', a.Rel (Sum.inl x) (Sum.inr y) ∧ a.Rel (Sum.inl x') (Sum.inr y') ∧
        (a.coker ⊔ b.ker) y y' := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ (le_prodUpper a b) h) fun ⟨y, y', hy, hy', hS⟩ ↦
    (prodGraphSetoid a b).trans' ((le_prodUpper a b) hy) ((prodGraphSetoid a b).trans'
      ((prodGraphSetoid_mid_iff a b).mpr hS)
      ((prodGraphSetoid a b).symm' ((le_prodUpper a b) hy')))⟩
  have hφ : prodLabel a b (0, x) = prodLabel a b (0, x') := prodGraphSetoid_le_ker_prodLabel a b h
  dsimp only [prodLabel] at hφ
  by_cases hx : x ∈ a.dom <;> by_cases hx' : x' ∈ a.dom <;> simp only [hx, hx', ↓reduceDIte] at hφ
  · exact Or.inr ⟨Classical.choose hx, Classical.choose hx', Classical.choose_spec hx,
      Classical.choose_spec hx', Quotient.exact (Sum.inl.inj hφ)⟩
  · cases hφ
  · cases hφ
  · exact Or.inl (Quotient.exact (Sum.inl.inj (Sum.inr.inj hφ)))

/-- Explicit upper-lower relation characterization for `a * b`. -/
theorem mul_rel_inl_inr_iff {a b : PartitionDiagram X} {x z : X} :
    (a * b).Rel (Sum.inl x) (Sum.inr z) ↔
      ∃ y y', a.Rel (Sum.inl x) (Sum.inr y) ∧ b.Rel (Sum.inl y') (Sum.inr z) ∧
        (a.coker ⊔ b.ker) y y' := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨y, y', hy, hy', hS⟩ ↦
    (prodGraphSetoid a b).trans' ((le_prodUpper a b) hy)
      ((prodGraphSetoid a b).trans' ((prodGraphSetoid_mid_iff a b).mpr hS)
        ((le_prodLower a b) hy'))⟩
  have hφ : prodLabel a b (0, x) = prodLabel a b (2, z) := prodGraphSetoid_le_ker_prodLabel a b h
  dsimp only [prodLabel] at hφ
  by_cases hx : x ∈ a.dom <;> by_cases hz : z ∈ b.codom <;> simp only [hx, hz, ↓reduceDIte] at hφ
  · exact ⟨Classical.choose hx, Classical.choose hz, Classical.choose_spec hx,
      Classical.choose_spec hz, Quotient.exact (Sum.inl.inj hφ)⟩
  · cases hφ
  · cases hφ
  · cases hφ

/-- Explicit lower-lower relation characterization for `a * b`. -/
theorem mul_rel_inr_inr_iff {a b : PartitionDiagram X} {z z' : X} :
    (a * b).Rel (Sum.inr z) (Sum.inr z') ↔
      b.coker z z' ∨ ∃ y y', b.Rel (Sum.inl y) (Sum.inr z) ∧ b.Rel (Sum.inl y') (Sum.inr z') ∧
        (a.coker ⊔ b.ker) y y' := by
  have h := mul_rel_inl_inl_iff (a := star b) (b := star a) (x := z) (x' := z')
  rw [← star_mul_eq, star_rel_iff] at h
  refine h.trans (or_congr Iff.rfl ⟨fun ⟨y, y', h1, h2, hS⟩ ↦ ?_, fun ⟨y, y', h1, h2, hS⟩ ↦ ?_⟩)
  · rw [coker_star, ker_star, sup_comm] at hS; exact ⟨y, y', b.rel_symm h1, b.rel_symm h2, hS⟩
  · exact ⟨y, y', b.rel_symm h1, b.rel_symm h2, by rwa [coker_star, ker_star, sup_comm]⟩

end ProductGraph

/-! ### 2. Connected Partitions, Direct Sums, and Idempotent Decomposition (`prop:EPn`) -/

section IdempotentDecomposition

variable {X : Type u}

/-- A partition diagram `a` is *connected* if `a.superKer = ⊤`. -/
def IsConnected (a : PartitionDiagram X) : Prop := a.superKer = ⊤

lemma isConnected_def (a : PartitionDiagram X) : a.IsConnected = (a.superKer = ⊤) := rfl

@[simp, grind =] theorem isConnected_iff {a : PartitionDiagram X} :
    a.IsConnected ↔ a.superKer = ⊤ := Iff.rfl

theorem isConnected_iff_forall {a : PartitionDiagram X} :
    a.IsConnected ↔ ∀ x y : X, a.superKer x y := by
  rw [isConnected_iff, eq_top_iff]; exact ⟨fun h x y ↦ h trivial, fun h x y _ ↦ h x y⟩

theorem isConnected_star {a : PartitionDiagram X} :
    (star a).IsConnected ↔ a.IsConnected := by rw [isConnected_iff, isConnected_iff, superKer_star]

/-- Reindexing map `(Σ i, P i) ⊕ (Σ i, P i) → Σ i, P i ⊕ P i`. -/
def sigmaSumTo {I : Type*} {P : I → Type*} : (Σ i, P i) ⊕ (Σ i, P i) → Σ i, P i ⊕ P i
  | Sum.inl ⟨i, x⟩ => ⟨i, Sum.inl x⟩
  | Sum.inr ⟨i, x⟩ => ⟨i, Sum.inr x⟩

@[simp] theorem sigmaSumTo_inl {I : Type*} {P : I → Type*} (i : I) (x : P i) :
    sigmaSumTo (Sum.inl ⟨i, x⟩) = (⟨i, Sum.inl x⟩ : Σ i, P i ⊕ P i) := rfl

@[simp] theorem sigmaSumTo_inr {I : Type*} {P : I → Type*} (i : I) (x : P i) :
    sigmaSumTo (Sum.inr ⟨i, x⟩) = (⟨i, Sum.inr x⟩ : Σ i, P i ⊕ P i) := rfl

/-- Indexed direct sum $\bigoplus_{i \in I} f_i$ on `Σ i : I, P i`. -/
def sigmaUnion {I : Type*} {P : I → Type*} (f : ∀ i, PartitionDiagram (P i)) :
    PartitionDiagram (Σ i, P i) :=
  ⟨Setoid.ker fun u ↦ let ⟨i, w⟩ := sigmaSumTo u
    (⟨i, Quotient.mk (f i).toSetoid w⟩ : Σ i, Quotient (f i).toSetoid)⟩

lemma sigmaUnion_def {I : Type*} {P : I → Type*} (f : ∀ i, PartitionDiagram (P i)) :
    sigmaUnion f = ⟨Setoid.ker fun u ↦ let ⟨i, w⟩ := sigmaSumTo u
      (⟨i, Quotient.mk (f i).toSetoid w⟩ : Σ i, Quotient (f i).toSetoid)⟩ := rfl

private lemma sigmaUnion_rel_eq {I : Type*} {P : I → Type*} (f : ∀ i, PartitionDiagram (P i))
    (u v : (Σ i, P i) ⊕ (Σ i, P i)) :
    (sigmaUnion f).Rel u v ↔
      (⟨(sigmaSumTo u).1, Quotient.mk (f (sigmaSumTo u).1).toSetoid (sigmaSumTo u).2⟩ :
        Σ i, Quotient (f i).toSetoid) =
      ⟨(sigmaSumTo v).1, Quotient.mk (f (sigmaSumTo v).1).toSetoid (sigmaSumTo v).2⟩ := Iff.rfl

@[simp] theorem sigmaUnion_rel_inl_inl {I : Type*} {P : I → Type*}
    (f : ∀ i, PartitionDiagram (P i)) (i : I) (x y : P i) :
    (sigmaUnion f).Rel (Sum.inl ⟨i, x⟩) (Sum.inl ⟨i, y⟩) ↔ (f i).Rel (Sum.inl x) (Sum.inl y) := by
  rw [sigmaUnion_rel_eq]; simp only [sigmaSumTo, Sigma.mk.injEq, heq_eq_eq, true_and, Quotient.eq]
  rfl

@[simp] theorem sigmaUnion_rel_inl_inr {I : Type*} {P : I → Type*}
    (f : ∀ i, PartitionDiagram (P i)) (i : I) (x y : P i) :
    (sigmaUnion f).Rel (Sum.inl ⟨i, x⟩) (Sum.inr ⟨i, y⟩) ↔ (f i).Rel (Sum.inl x) (Sum.inr y) := by
  rw [sigmaUnion_rel_eq]; simp only [sigmaSumTo, Sigma.mk.injEq, heq_eq_eq, true_and, Quotient.eq]
  rfl

@[simp] theorem sigmaUnion_rel_inr_inr {I : Type*} {P : I → Type*}
    (f : ∀ i, PartitionDiagram (P i)) (i : I) (x y : P i) :
    (sigmaUnion f).Rel (Sum.inr ⟨i, x⟩) (Sum.inr ⟨i, y⟩) ↔ (f i).Rel (Sum.inr x) (Sum.inr y) := by
  rw [sigmaUnion_rel_eq]; simp only [sigmaSumTo, Sigma.mk.injEq, heq_eq_eq, true_and, Quotient.eq]
  rfl

theorem sigmaUnion_fst_eq_of_rel {I : Type*} {P : I → Type*}
    {f : ∀ i, PartitionDiagram (P i)} {u v : (Σ i, P i) ⊕ (Σ i, P i)}
    (h : (sigmaUnion f).Rel u v) : (sigmaSumTo u).1 = (sigmaSumTo v).1 :=
  (Sigma.mk.inj_iff.mp ((sigmaUnion_rel_eq f u v).mp h)).1

/-- Indexed direct sum is multiplicative. -/
theorem sigmaUnion_mul {I : Type*} {P : I → Type*} (f g : ∀ i, PartitionDiagram (P i)) :
    sigmaUnion (fun i ↦ f i * g i) = sigmaUnion f * sigmaUnion g := by
  let ψ : Fin 3 × (Σ i, P i) → Σ i, Quotient (prodGraphSetoid (f i) (g i)) :=
    fun p ↦ ⟨p.2.1, Quotient.mk _ (p.1, p.2.2)⟩
  have hle : prodGraphSetoid (sigmaUnion f) (sigmaUnion g) ≤ Setoid.ker ψ := by
    rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · rintro (⟨i, x⟩ | ⟨i, x⟩) (⟨j, y⟩ | ⟨j, y⟩) h <;>
        (obtain rfl : i = j := sigmaUnion_fst_eq_of_rel h)
      · exact congrArg (Sigma.mk i) (Quotient.sound ((le_prodUpper (f i) (g i))
          ((sigmaUnion_rel_inl_inl f i x y).mp h)))
      · exact congrArg (Sigma.mk i) (Quotient.sound ((le_prodUpper (f i) (g i))
          ((sigmaUnion_rel_inl_inr f i x y).mp h)))
      · exact congrArg (Sigma.mk i) (Quotient.sound ((le_prodUpper (f i) (g i))
          ((f i).rel_symm ((sigmaUnion_rel_inl_inr f i y x).mp ((sigmaUnion f).rel_symm h)))))
      · exact congrArg (Sigma.mk i) (Quotient.sound ((le_prodUpper (f i) (g i))
          ((sigmaUnion_rel_inr_inr f i x y).mp h)))
    · rintro (⟨i, x⟩ | ⟨i, x⟩) (⟨j, y⟩ | ⟨j, y⟩) h <;>
        (obtain rfl : i = j := sigmaUnion_fst_eq_of_rel h)
      · exact congrArg (Sigma.mk i) (Quotient.sound ((le_prodLower (f i) (g i))
          ((sigmaUnion_rel_inl_inl g i x y).mp h)))
      · exact congrArg (Sigma.mk i) (Quotient.sound ((le_prodLower (f i) (g i))
          ((sigmaUnion_rel_inl_inr g i x y).mp h)))
      · exact congrArg (Sigma.mk i) (Quotient.sound ((le_prodLower (f i) (g i))
          ((g i).rel_symm ((sigmaUnion_rel_inl_inr g i y x).mp ((sigmaUnion g).rel_symm h)))))
      · exact congrArg (Sigma.mk i) (Quotient.sound ((le_prodLower (f i) (g i))
          ((sigmaUnion_rel_inr_inr g i x y).mp h)))
  have hge : ∀ i, (prodGraphSetoid (f i) (g i)).map (fun p ↦ (p.1, ⟨i, p.2⟩)) ≤
      prodGraphSetoid (sigmaUnion f) (sigmaUnion g) := fun i ↦ by
    rw [Setoid.gc_map_comap.le_iff_le, prodGraphSetoid_def]
    refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · rintro (x | x) (y | y) h
      · exact (le_prodUpper _ _) ((sigmaUnion_rel_inl_inl f i x y).mpr h)
      · exact (le_prodUpper _ _) ((sigmaUnion_rel_inl_inr f i x y).mpr h)
      · exact (le_prodUpper _ _) ((sigmaUnion f).rel_symm
          ((sigmaUnion_rel_inl_inr f i y x).mpr ((f i).rel_symm h)))
      · exact (le_prodUpper _ _) ((sigmaUnion_rel_inr_inr f i x y).mpr h)
    · rintro (x | x) (y | y) h
      · exact (le_prodLower _ _) ((sigmaUnion_rel_inl_inl g i x y).mpr h)
      · exact (le_prodLower _ _) ((sigmaUnion_rel_inl_inr g i x y).mpr h)
      · exact (le_prodLower _ _) ((sigmaUnion g).rel_symm
          ((sigmaUnion_rel_inl_inr g i y x).mpr ((g i).rel_symm h)))
      · exact (le_prodLower _ _) ((sigmaUnion_rel_inr_inr g i x y).mpr h)
  have hback : ∀ {a b : Fin 3} {i j : I} {x : P i} {y : P j},
      prodGraphSetoid (sigmaUnion f) (sigmaUnion g) (a, ⟨i, x⟩) (b, ⟨j, y⟩) →
      ∃ h : i = j, prodGraphSetoid (f i) (g i) (a, x) (b, h ▸ y) := fun h ↦ by
    have h' := hle h; obtain rfl : _ = _ := congrArg Sigma.fst h'
    exact ⟨rfl, Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2)⟩
  refine ext_rel_three (fun ⟨i, x⟩ ⟨j, y⟩ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
    (fun ⟨i, x⟩ ⟨j, y⟩ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
    (fun ⟨i, x⟩ ⟨j, y⟩ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · obtain rfl : i = j := sigmaUnion_fst_eq_of_rel h
    exact hge i (Relation.EqvGen.rel _ _
      ⟨(0, x), (0, y), (sigmaUnion_rel_inl_inl _ i x y).mp h, rfl, rfl⟩)
  · obtain ⟨rfl, h'⟩ := hback h; exact (sigmaUnion_rel_inl_inl _ i x y).mpr h'
  · obtain rfl : i = j := sigmaUnion_fst_eq_of_rel h
    exact hge i (Relation.EqvGen.rel _ _
      ⟨(0, x), (2, y), (sigmaUnion_rel_inl_inr _ i x y).mp h, rfl, rfl⟩)
  · obtain ⟨rfl, h'⟩ := hback h; exact (sigmaUnion_rel_inl_inr _ i x y).mpr h'
  · obtain rfl : i = j := sigmaUnion_fst_eq_of_rel h
    exact hge i (Relation.EqvGen.rel _ _
      ⟨(2, x), (2, y), (sigmaUnion_rel_inr_inr _ i x y).mp h, rfl, rfl⟩)
  · obtain ⟨rfl, h'⟩ := hback h; exact (sigmaUnion_rel_inr_inr _ i x y).mpr h'

/-- Canonical equivalence decomposing `X` into equivalence classes of `σ : Setoid X`. -/
def sigmaFiberEquiv (σ : Setoid X) :
    (Σ c : Quotient σ, {x : X // Quotient.mk σ x = c}) ≃ X where
  toFun p := p.2.1; invFun x := ⟨Quotient.mk σ x, ⟨x, rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl; right_inv _ := rfl

@[simp] theorem sigmaFiberEquiv_apply (σ : Setoid X)
    (p : Σ c : Quotient σ, {x : X // Quotient.mk σ x = c}) : sigmaFiberEquiv σ p = p.2.1 := rfl

@[simp] theorem sigmaFiberEquiv_symm_apply (σ : Setoid X) (x : X) :
    (sigmaFiberEquiv σ).symm x = ⟨Quotient.mk σ x, ⟨x, rfl⟩⟩ := rfl

/-- Indexed direct sum of partition diagrams supported on the equivalence classes of `σ`. -/
def iSupUnion (σ : Setoid X)
    (f : ∀ c : Quotient σ, PartitionDiagram {x : X // Quotient.mk σ x = c}) :
    PartitionDiagram X := congr (sigmaFiberEquiv σ) (sigmaUnion f)

lemma iSupUnion_def (σ : Setoid X)
    (f : ∀ c : Quotient σ, PartitionDiagram {x : X // Quotient.mk σ x = c}) :
    iSupUnion σ f = congr (sigmaFiberEquiv σ) (sigmaUnion f) := rfl

/-- Multiplicativity of `iSupUnion` along a fixed equivalence relation `σ`. -/
theorem iSupUnion_mul (σ : Setoid X)
    (f g : ∀ c : Quotient σ, PartitionDiagram {x : X // Quotient.mk σ x = c}) :
    iSupUnion σ (fun c ↦ f c * g c) = iSupUnion σ f * iSupUnion σ g := by
  rw [iSupUnion_def, iSupUnion_def, iSupUnion_def, sigmaUnion_mul, map_mul]

/-- Restriction of `a` to a subset `S : Set X`. -/
def restrict (a : PartitionDiagram X) (S : Set X) : PartitionDiagram S :=
  ⟨a.toSetoid.comap (Sum.map Subtype.val Subtype.val)⟩

lemma restrict_def (a : PartitionDiagram X) (S : Set X) :
    a.restrict S = ⟨a.toSetoid.comap (Sum.map Subtype.val Subtype.val)⟩ := rfl

@[simp, grind =] theorem restrict_rel_iff (a : PartitionDiagram X) (S : Set X) (u v : S ⊕ S) :
    (a.restrict S).Rel u v ↔
      a.Rel (Sum.map Subtype.val Subtype.val u) (Sum.map Subtype.val Subtype.val v) := Iff.rfl

/-- Restriction of `a` to a single equivalence class `c : Quotient σ`. -/
def restrictToBlock (a : PartitionDiagram X) (σ : Setoid X) (c : Quotient σ) :
    PartitionDiagram {x : X // Quotient.mk σ x = c} := a.restrict {x : X | Quotient.mk σ x = c}

lemma restrictToBlock_def (a : PartitionDiagram X) (σ : Setoid X) (c : Quotient σ) :
    a.restrictToBlock σ c = a.restrict {x : X | Quotient.mk σ x = c} := rfl

@[simp, grind =] theorem restrictToBlock_rel_iff (a : PartitionDiagram X) (σ : Setoid X)
    (c : Quotient σ)
    (u v : {x : X // Quotient.mk σ x = c} ⊕ {x : X // Quotient.mk σ x = c}) :
    (a.restrictToBlock σ c).Rel u v ↔
      a.Rel (Sum.map Subtype.val Subtype.val u) (Sum.map Subtype.val Subtype.val v) := Iff.rfl

/-- Every `a.superKer`-component `a.restrictToBlock a.superKer c` is connected. -/
theorem isConnected_restrictToBlock_superKer (a : PartitionDiagram X)
    (c : Quotient a.superKer) : (a.restrictToBlock a.superKer c).IsConnected := by
  classical
  rw [isConnected_iff_forall]; intro ⟨x, hx⟩ ⟨y, hy⟩
  let R := (a.restrictToBlock a.superKer c).superKer
  let ψ : X → Option (Quotient R) := fun z ↦
    if hz : Quotient.mk a.superKer z = c then some (Quotient.mk R ⟨z, hz⟩) else none
  have hstep : ∀ {r : Setoid X} {r' : Setoid {z : X // Quotient.mk a.superKer z = c}},
      r ≤ a.superKer → r' ≤ R →
      (∀ u v (hu : Quotient.mk a.superKer u = c) (hv : Quotient.mk a.superKer v = c),
        r u v → r' ⟨u, hu⟩ ⟨v, hv⟩) → r ≤ Setoid.ker ψ := fun hr hr' hlift u v huv ↦ by
    change ψ u = ψ v
    by_cases hu : Quotient.mk a.superKer u = c
    · have hv : Quotient.mk a.superKer v = c := (Quotient.sound (hr huv)).symm.trans hu
      simp only [ψ, hu, hv, ↓reduceDIte]
      exact congrArg some (Quotient.sound (hr' (hlift u v hu hv huv)))
    · have hv : Quotient.mk a.superKer v ≠ c := fun hv ↦ hu ((Quotient.sound (hr huv)).trans hv)
      simp only [ψ, hu, hv, ↓reduceDIte]
  have hψ : ψ x = ψ y := (sup_le (hstep le_sup_left le_sup_left fun _ _ _ _ h ↦ h)
    (hstep le_sup_right le_sup_right fun _ _ _ _ h ↦ h) : a.superKer ≤ Setoid.ker ψ)
    (Quotient.exact (hx.trans hy.symm))
  simp only [ψ, hx, hy, ↓reduceDIte] at hψ
  exact Quotient.exact (Option.some.inj hψ)

private lemma sigmaUnion_restrict_eq {a : PartitionDiagram X} {c₁ c₂ : Quotient a.superKer}
    (hc : c₁ = c₂)
    (u : {z // Quotient.mk a.superKer z = c₁} ⊕ {z // Quotient.mk a.superKer z = c₁})
    (v : {z // Quotient.mk a.superKer z = c₂} ⊕ {z // Quotient.mk a.superKer z = c₂})
    (h : a.Rel (Sum.map Subtype.val Subtype.val u) (Sum.map Subtype.val Subtype.val v)) :
    (⟨c₁, Quotient.mk (a.restrictToBlock a.superKer c₁).toSetoid u⟩ :
      Σ c, Quotient (a.restrictToBlock a.superKer c).toSetoid) = ⟨c₂, Quotient.mk _ v⟩ := by
  subst hc; exact congrArg (Sigma.mk c₁) (Quotient.sound h)

private lemma sigmaUnion_restrict_rev {a : PartitionDiagram X} {c₁ c₂ : Quotient a.superKer}
    (u : {z // Quotient.mk a.superKer z = c₁} ⊕ {z // Quotient.mk a.superKer z = c₁})
    (v : {z // Quotient.mk a.superKer z = c₂} ⊕ {z // Quotient.mk a.superKer z = c₂})
    (h : (⟨c₁, Quotient.mk (a.restrictToBlock a.superKer c₁).toSetoid u⟩ :
      Σ c, Quotient (a.restrictToBlock a.superKer c).toSetoid) = ⟨c₂, Quotient.mk _ v⟩) :
    a.Rel (Sum.map Subtype.val Subtype.val u) (Sum.map Subtype.val Subtype.val v) := by
  obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.mp h
  exact (restrictToBlock_rel_iff a a.superKer c₁ u v).mp (Quotient.exact (eq_of_heq hq))

/-- `a` decomposes as `iSupUnion` of its `superKer`-components iff it has no cross-component
transversal relations. -/
theorem eq_iSupUnion_restrictToBlock_superKer_iff {a : PartitionDiagram X} :
    a = iSupUnion a.superKer (a.restrictToBlock a.superKer) ↔
      ∀ ⦃x y : X⦄, a.Rel (Sum.inl x) (Sum.inr y) → a.superKer x y := by
  refine ⟨fun heq x y hxy ↦ ?_, fun hno ↦ ?_⟩
  · have h' := (congr_rel_iff (sigmaFiberEquiv a.superKer) _ _ _).mp
      (show (iSupUnion a.superKer (a.restrictToBlock a.superKer)).Rel (Sum.inl x) (Sum.inr y) from
        heq ▸ hxy)
    exact Quotient.exact (sigmaUnion_fst_eq_of_rel h')
  · refine ext_rel_iff.mpr fun u v ↦ ?_
    rw [iSupUnion_def, congr_rel_iff, sigmaUnion_rel_eq]
    have hmem : a.Rel u v → a.superKer (Sum.elim id id u) (Sum.elim id id v) := fun h ↦ by
      rcases u with x | x <;> rcases v with y | y
      · exact (le_sup_left : a.ker ≤ _) h
      · exact hno h
      · exact a.superKer.symm' (hno (a.rel_symm h))
      · exact (le_sup_right : a.coker ≤ _) h
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hq := Quotient.sound (hmem h)
      rcases u with x | x <;> rcases v with y | y <;>
        exact sigmaUnion_restrict_eq hq _ _ h
    · rcases u with x | x <;> rcases v with y | y <;>
        exact sigmaUnion_restrict_rev _ _ h

/-- Relational criterion for idempotence of `e : PartitionDiagram X` (for arbitrary `X`). -/
theorem isIdempotentElem_iff_superKer_rel {e : PartitionDiagram X} :
    IsIdempotentElem e ↔
      (∀ ⦃x y : X⦄, e.Rel (Sum.inl x) (Sum.inr y) → e.superKer x y) ∧
      (∀ ⦃x₁ x₂ y₁ y₂ : X⦄, e.Rel (Sum.inl x₁) (Sum.inr y₁) →
        e.Rel (Sum.inl x₂) (Sum.inr y₂) → e.superKer x₁ x₂ → e.ker x₁ x₂) := by
  constructor
  · intro hee; have hrel := ext_rel_iff.mp hee.eq
    have hno : ∀ ⦃x y : X⦄, e.Rel (Sum.inl x) (Sum.inr y) → e.superKer x y := fun x y hxy ↦ by
      obtain ⟨w₁, w₂, h1, h2, hS⟩ := mul_rel_inl_inr_iff.mp ((hrel _ _).mpr hxy)
      rw [sup_comm] at hS
      exact e.superKer.trans' ((le_sup_left : e.ker ≤ _) (e.rel_trans hxy (e.rel_symm h2)))
        (e.superKer.trans' (e.superKer.symm' hS)
          ((le_sup_right : e.coker ≤ _) (e.rel_trans (e.rel_symm h1) hxy)))
    refine ⟨hno, fun x₁ x₂ y₁ y₂ h1 h2 hsup ↦ (hrel (Sum.inl x₁) (Sum.inl x₂)).mp
      (mul_rel_inl_inl_iff.mpr (Or.inr ⟨y₁, y₂, h1, h2, by
        rw [sup_comm]
        exact e.superKer.trans' (e.superKer.symm' (hno h1)) (e.superKer.trans' hsup (hno h2))⟩))⟩
  · rintro ⟨hno, huniq⟩
    refine ext_rel_three (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    · rw [mul_rel_inl_inl_iff]; refine ⟨?_, fun h ↦ Or.inl h⟩
      rintro (h | ⟨y₁, y₂, h1, h2, hS⟩); · exact h
      rw [sup_comm] at hS
      exact huniq h1 h2 (e.superKer.trans' (hno h1)
        (e.superKer.trans' hS (e.superKer.symm' (hno h2))))
    · rw [mul_rel_inl_inr_iff]
      refine ⟨fun ⟨_, _, h1, h2, hS⟩ ↦ ?_,
        fun h ↦ ⟨y, x, h, h, by rw [sup_comm]; exact e.superKer.symm' (hno h)⟩⟩
      rw [sup_comm] at hS; exact e.rel_trans (huniq h1 h2 (e.superKer.trans' (hno h1) hS)) h2
    · rw [mul_rel_inr_inr_iff]; refine ⟨?_, fun h ↦ Or.inl h⟩
      rintro (h | ⟨_, _, h1, h2, hS⟩); · exact h
      rw [sup_comm] at hS; exact e.rel_trans (e.rel_symm h1) (e.rel_trans (huniq h1 h2 hS) h2)

/-- General (possibly infinite `X`) characterization of idempotents in `PartitionDiagram X`. -/
theorem isIdempotentElem_iff_superKer_components_subsingleton {e : PartitionDiagram X} :
    IsIdempotentElem e ↔
      e = iSupUnion e.superKer (e.restrictToBlock e.superKer) ∧
      ∀ c : Quotient e.superKer,
        (e.restrictToBlock e.superKer c).IsConnected ∧
        Subsingleton { q : Quotient (e.restrictToBlock e.superKer c).toSetoid //
          (∃ x, Quotient.mk _ (Sum.inl x) = q) ∧ (∃ y, Quotient.mk _ (Sum.inr y) = q) } := by
  rw [isIdempotentElem_iff_superKer_rel, eq_iSupUnion_restrictToBlock_superKer_iff]
  constructor
  · rintro ⟨hno, huniq⟩
    refine ⟨hno, fun c ↦ ⟨isConnected_restrictToBlock_superKer e c, ⟨?_⟩⟩⟩
    rintro ⟨q₁, ⟨⟨x₁, hx₁⟩, hq₁⟩, ⟨⟨y₁, hy₁⟩, hq₁'⟩⟩ ⟨q₂, ⟨⟨x₂, hx₂⟩, hq₂⟩, ⟨⟨y₂, hy₂⟩, hq₂'⟩⟩
    apply Subtype.ext
    have hr1 : e.Rel (Sum.inl x₁) (Sum.inr y₁) :=
      (restrictToBlock_rel_iff e e.superKer c _ _).mp (Quotient.exact (hq₁.trans hq₁'.symm))
    have hr2 : e.Rel (Sum.inl x₂) (Sum.inr y₂) :=
      (restrictToBlock_rel_iff e e.superKer c _ _).mp (Quotient.exact (hq₂.trans hq₂'.symm))
    have hrel : (e.restrictToBlock e.superKer c).Rel (Sum.inl ⟨x₁, hx₁⟩) (Sum.inl ⟨x₂, hx₂⟩) :=
      huniq hr1 hr2 (Quotient.exact (hx₁.trans hx₂.symm))
    exact hq₁.symm.trans ((Quotient.sound hrel).trans hq₂)
  · rintro ⟨hno, hcomp⟩; refine ⟨hno, fun x₁ x₂ y₁ y₂ h1 h2 hsup ↦ ?_⟩
    let c := Quotient.mk e.superKer x₁
    have hx₂ : Quotient.mk e.superKer x₂ = c := (Quotient.sound hsup).symm
    let t₁ : { q : Quotient (e.restrictToBlock e.superKer c).toSetoid //
        (∃ x, Quotient.mk _ (Sum.inl x) = q) ∧ (∃ y, Quotient.mk _ (Sum.inr y) = q) } :=
      ⟨Quotient.mk _ (Sum.inl ⟨x₁, rfl⟩), ⟨⟨x₁, rfl⟩, rfl⟩,
        ⟨⟨y₁, (Quotient.sound (hno h1)).symm⟩, Quotient.sound (e.rel_symm h1)⟩⟩
    let t₂ : { q : Quotient (e.restrictToBlock e.superKer c).toSetoid //
        (∃ x, Quotient.mk _ (Sum.inl x) = q) ∧ (∃ y, Quotient.mk _ (Sum.inr y) = q) } :=
      ⟨Quotient.mk _ (Sum.inl ⟨x₂, hx₂⟩), ⟨⟨x₂, hx₂⟩, rfl⟩,
        ⟨⟨y₂, (Quotient.sound (hno h2)).symm.trans hx₂⟩, Quotient.sound (e.rel_symm h2)⟩⟩
    exact (restrictToBlock_rel_iff e e.superKer c _ _).mp
      (Quotient.exact (congrArg Subtype.val ((hcomp c).2.elim t₁ t₂)))

/-- Characterization of idempotents in `PartitionDiagram X` for finite `X` (`prop:EPn`). -/
theorem isIdempotentElem_iff_superKer_components [Finite X] {e : PartitionDiagram X} :
    IsIdempotentElem e ↔
      e = iSupUnion e.superKer (e.restrictToBlock e.superKer) ∧
      ∀ c : Quotient e.superKer,
        (e.restrictToBlock e.superKer c).IsConnected ∧
        (e.restrictToBlock e.superKer c).rank ≤ 1 := by
  rw [isIdempotentElem_iff_superKer_components_subsingleton]
  refine and_congr Iff.rfl (forall_congr' fun c ↦ and_congr Iff.rfl ?_)
  let _ := Fintype.ofFinite {x : X // Quotient.mk e.superKer x = c}
  let hB : Finite { q : Quotient (e.restrictToBlock e.superKer c).toSetoid //
      (∃ x, Quotient.mk _ (Sum.inl x) = q) ∧ (∃ y, Quotient.mk _ (Sum.inr y) = q) } :=
    @Subtype.finite _ (@Quotient.finite _ (@Fintype.finite _ inferInstance) _) _
  rw [rank_def]; exact (@Finite.card_le_one_iff_subsingleton _ hB).symm

/-- Constructor for a rank-0 partition diagram with kernel `σ` and cokernel `τ`. -/
def rankZero (σ τ : Setoid X) : PartitionDiagram X :=
  ⟨Setoid.ker (Sum.map (Quotient.mk σ) (Quotient.mk τ))⟩

lemma rankZero_def (σ τ : Setoid X) :
    rankZero σ τ = ⟨Setoid.ker (Sum.map (Quotient.mk σ) (Quotient.mk τ))⟩ := rfl

@[simp] theorem rankZero_ker (σ τ : Setoid X) : (rankZero σ τ).ker = σ :=
  Setoid.ext fun _ _ ↦ by
    change Sum.inl (Quotient.mk σ _) = Sum.inl (Quotient.mk σ _) ↔ _
    simp only [Sum.inl.injEq, Quotient.eq]

@[simp] theorem rankZero_coker (σ τ : Setoid X) : (rankZero σ τ).coker = τ :=
  Setoid.ext fun _ _ ↦ by
    change Sum.inr (Quotient.mk τ _) = Sum.inr (Quotient.mk τ _) ↔ _
    simp only [Sum.inr.injEq, Quotient.eq]

@[simp] theorem rankZero_rel_inl_inr (σ τ : Setoid X) (x y : X) :
    ¬ (rankZero σ τ).Rel (Sum.inl x) (Sum.inr y) := by
  intro h; change Sum.inl (Quotient.mk σ x) = Sum.inr (Quotient.mk τ y) at h; cases h

@[simp] theorem rankZero_dom (σ τ : Setoid X) : (rankZero σ τ).dom = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h⟩ ↦ rankZero_rel_inl_inr σ τ _ _ h

@[simp] theorem rankZero_codom (σ τ : Setoid X) : (rankZero σ τ).codom = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h⟩ ↦ rankZero_rel_inl_inr σ τ _ _ h

@[simp] theorem rankZero_rank (σ τ : Setoid X) : (rankZero σ τ).rank = 0 := by
  rw [rank_eq_natCard_dom_quotKer, rankZero_dom]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨Quotient.ind fun x ↦ x.2⟩)

theorem isIdempotentElem_rankZero (σ τ : Setoid X) : IsIdempotentElem (rankZero σ τ) :=
  isIdempotentElem_iff_superKer_rel.mpr
    ⟨fun _ _ h ↦ False.elim (rankZero_rel_inl_inr σ τ _ _ h),
     fun _ _ _ _ h _ _ ↦ False.elim (rankZero_rel_inl_inr σ τ _ _ h)⟩

/-- Constructor for a rank-`≤ 1` partition diagram with single transversal `A ⊔ B'` and singletons
elsewhere. -/
noncomputable def singleTransversal (A B : Set X) : PartitionDiagram X :=
  let _ := Classical.decPred (· ∈ A); let _ := Classical.decPred (· ∈ B)
  ⟨Setoid.ker (Sum.elim
    (fun x ↦ if x ∈ A then (Sum.inl () : Unit ⊕ X ⊕ X) else Sum.inr (Sum.inl x))
    (fun y ↦ if y ∈ B then (Sum.inl () : Unit ⊕ X ⊕ X) else Sum.inr (Sum.inr y)))⟩

lemma singleTransversal_def (A B : Set X) : singleTransversal A B =
    (let _ := Classical.decPred (· ∈ A); let _ := Classical.decPred (· ∈ B)
    ⟨Setoid.ker (Sum.elim
      (fun x ↦ if x ∈ A then (Sum.inl () : Unit ⊕ X ⊕ X) else Sum.inr (Sum.inl x))
      (fun y ↦ if y ∈ B then (Sum.inl () : Unit ⊕ X ⊕ X) else Sum.inr (Sum.inr y)))⟩) := rfl

@[simp, grind =] theorem singleTransversal_rel_inl_inr_iff {A B : Set X} {x y : X} :
    (singleTransversal A B).Rel (Sum.inl x) (Sum.inr y) ↔ x ∈ A ∧ y ∈ B := by
  classical
  change (if x ∈ A then (Sum.inl () : Unit ⊕ X ⊕ X) else Sum.inr (Sum.inl x)) =
    (if y ∈ B then Sum.inl () else Sum.inr (Sum.inr y)) ↔ _
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]

@[simp] theorem singleTransversal_dom {A B : Set X} (hB : B.Nonempty) :
    (singleTransversal A B).dom = A := Set.ext fun _ ↦
  ⟨fun ⟨_, h⟩ ↦ (singleTransversal_rel_inl_inr_iff.mp h).1,
   fun hx ↦ let ⟨y, hy⟩ := hB; ⟨y, singleTransversal_rel_inl_inr_iff.mpr ⟨hx, hy⟩⟩⟩

@[simp] theorem singleTransversal_codom {A B : Set X} (hA : A.Nonempty) :
    (singleTransversal A B).codom = B := Set.ext fun _ ↦
  ⟨fun ⟨_, h⟩ ↦ (singleTransversal_rel_inl_inr_iff.mp h).2,
   fun hy ↦ let ⟨x, hx⟩ := hA; ⟨x, singleTransversal_rel_inl_inr_iff.mpr ⟨hx, hy⟩⟩⟩

/-- `singleTransversal A B` is idempotent whenever `A` and `B` intersect (or one is empty). -/
theorem isIdempotentElem_singleTransversal {A B : Set X}
    (hAB : A.Nonempty → B.Nonempty → (A ∩ B).Nonempty) :
    IsIdempotentElem (singleTransversal A B) := by
  classical
  let e := singleTransversal A B
  have hker_A : ∀ x₁ x₂, x₁ ∈ A → x₂ ∈ A → e.ker x₁ x₂ := fun x₁ x₂ h1 h2 ↦ by
    change (if x₁ ∈ A then (Sum.inl () : Unit ⊕ X ⊕ X) else _) =
      (if x₂ ∈ A then Sum.inl () else _); simp only [h1, h2, ↓reduceIte]
  have hcok_B : ∀ y₁ y₂, y₁ ∈ B → y₂ ∈ B → e.coker y₁ y₂ := fun y₁ y₂ h1 h2 ↦ by
    change (if y₁ ∈ B then (Sum.inl () : Unit ⊕ X ⊕ X) else _) =
      (if y₂ ∈ B then Sum.inl () else _); simp only [h1, h2, ↓reduceIte]
  refine isIdempotentElem_iff_superKer_rel.mpr ⟨fun x y hxy ↦ ?_, fun x₁ x₂ y₁ y₂ h1 h2 _ ↦ ?_⟩
  · obtain ⟨hx, hy⟩ := singleTransversal_rel_inl_inr_iff.mp hxy
    obtain ⟨w, hwA, hwB⟩ := hAB ⟨x, hx⟩ ⟨y, hy⟩
    exact e.superKer.trans' ((le_sup_left : e.ker ≤ _) (hker_A x w hx hwA))
      ((le_sup_right : e.coker ≤ _) (hcok_B w y hwB hy))
  · exact hker_A x₁ x₂ (singleTransversal_rel_inl_inr_iff.mp h1).1
      (singleTransversal_rel_inl_inr_iff.mp h2).1

end IdempotentDecomposition

/-! ### 3. Idempotent-Generated Submonoid (`thm:partition-idempotent-generated`) -/

section IdempotentGenerated

variable {X : Type u}

/-- A partition diagram on finite `X` has rank `Nat.card X` iff it is a permutation diagram. -/
theorem rank_eq_natCard_iff [Finite X] {a : PartitionDiagram X} :
    a.rank = Nat.card X ↔ ∃ σ : Equiv.Perm X, a = ofFun σ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  refine ⟨fun hr ↦ ?_, fun ⟨σ, h⟩ ↦ h ▸ by
    rw [rank_ofFun, Equiv.range_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ]⟩
  have hfull : ∀ (S : Set X) (r : Setoid X),
      Nat.card (Quotient (r.comap (Subtype.val : S → X))) = Nat.card X → S = Set.univ :=
    fun S r hq ↦ by
      let _ : Fintype S := Fintype.ofFinite S
      have hle1 : Nat.card S ≤ Nat.card X :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hle2 : Nat.card X ≤ Nat.card S :=
        hq ▸ Nat.card_le_card_of_surjective Quotient.mk'' Quotient.mk''_surjective
      have hcard : Fintype.card S = Fintype.card X := by
        simpa only [Nat.card_eq_fintype_card] using le_antisymm hle1 hle2
      exact Set.eq_univ_iff_forall.mpr fun x ↦ by
        by_contra hx
        have hlt := Fintype.card_lt_of_injective_not_surjective (Subtype.val : S → X)
          Subtype.val_injective fun hsurj ↦ let ⟨⟨y, hy⟩, hyx⟩ := hsurj x; hx (hyx ▸ hy)
        exact hlt.ne hcard
  have hdom : a.dom = Set.univ := hfull a.dom a.ker (rank_eq_natCard_dom_quotKer a ▸ hr)
  have hcod : a.codom = Set.univ := hfull a.codom a.coker (rank_eq_natCard_codom_quotCoker a ▸ hr)
  have hcoker_bot : a.coker = ⊥ := by
    have hq : Nat.card (Quotient a.coker) = Nat.card X := by
      have h1 : Nat.card (Quotient (a.coker.comap (Subtype.val : a.codom → X))) =
          Nat.card (Quotient a.coker) := Nat.card_congr
        { toFun := Quotient.lift (fun y ↦ Quotient.mk a.coker y.1) fun _ _ h ↦ Quotient.sound h
          invFun := Quotient.lift (fun y ↦ Quotient.mk _ ⟨y, hcod.symm ▸ Set.mem_univ _⟩)
            fun _ _ h ↦ Quotient.sound h
          left_inv := Quotient.ind fun _ ↦ rfl
          right_inv := Quotient.ind fun _ ↦ rfl }
      rw [← h1, ← rank_eq_natCard_codom_quotCoker, hr]
    have hbij := (Fintype.bijective_iff_surjective_and_card (Quotient.mk a.coker)).mpr
      ⟨Quotient.mk''_surjective, by simpa only [Nat.card_eq_fintype_card] using hq.symm⟩
    exact Setoid.ext fun x y ↦ ⟨fun h ↦ hbij.1 (Quotient.sound h), fun h ↦ h ▸ a.coker.refl' x⟩
  obtain ⟨f, rfl⟩ := mem_range_ofFun_iff.mpr ⟨hdom, hcoker_bot⟩
  have hf_surj : Function.Surjective f := Set.range_eq_univ.mp (codom_ofFun f ▸ hcod)
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩, rfl⟩

/-- The unique idempotent of full rank `Nat.card X` on a finite type `X` is `1`. -/
theorem eq_one_of_isIdempotentElem_of_rank_eq_natCard [Finite X] {e : PartitionDiagram X}
    (he : IsIdempotentElem e) (hr : e.rank = Nat.card X) : e = 1 := by
  obtain ⟨σ, rfl⟩ := rank_eq_natCard_iff.mp hr
  have hff : (σ : X → X) ∘ σ = σ :=
    ofFun_mem_idempotents_iff.mp (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mpr he)
  rw [show (σ : X → X) = id from funext fun x ↦ σ.injective (congrFun hff x), ofFun_id]

private noncomputable def pBij (A : Set X) (f : X → X) : PartitionDiagram X :=
  let _ := Classical.decPred (· ∈ A); let _ := Classical.decPred (· ∈ f '' A)
  ⟨Setoid.ker (Sum.elim
    (fun x ↦ if x ∈ A then (Sum.inl (f x) : X ⊕ X ⊕ X) else Sum.inr (Sum.inl x))
    (fun y ↦ if y ∈ f '' A then (Sum.inl y : X ⊕ X ⊕ X) else Sum.inr (Sum.inr y)))⟩

private lemma pBij_lr {A : Set X} {f : X → X} {x y : X} :
    (pBij A f).Rel (Sum.inl x) (Sum.inr y) ↔ x ∈ A ∧ f x = y := by
  classical
  change (if x ∈ A then (Sum.inl (f x) : X ⊕ X ⊕ X) else Sum.inr (Sum.inl x)) =
    (if y ∈ f '' A then Sum.inl y else Sum.inr (Sum.inr y)) ↔ _
  refine ⟨fun h ↦ ?_, fun ⟨hx, h⟩ ↦ ?_⟩
  · by_cases hx : x ∈ A <;> by_cases hy : y ∈ f '' A <;> simp only [hx, hy, ↓reduceIte] at h
    · exact ⟨hx, Sum.inl.inj h⟩
    · cases h
    · cases h
    · cases h
  · have hy : y ∈ f '' A := ⟨x, hx, h⟩; simp only [hx, hy, ↓reduceIte, h]

private lemma pBij_ker {A : Set X} {f : X → X} (hf : Set.InjOn f A) : (pBij A f).ker = ⊥ := by
  classical
  refine Setoid.ext fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ (pBij A f).ker.refl' x⟩
  change (if x ∈ A then (Sum.inl (f x) : X ⊕ X ⊕ X) else Sum.inr (Sum.inl x)) =
    (if y ∈ A then Sum.inl (f y) else Sum.inr (Sum.inl y)) at h
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [hx, hy, ↓reduceIte] at h
  · exact hf hx hy (Sum.inl.inj h)
  · cases h
  · cases h
  · exact Sum.inl.inj (Sum.inr.inj h)

private lemma pBij_cok {A : Set X} {f : X → X} : (pBij A f).coker = ⊥ := by
  classical
  refine Setoid.ext fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ (pBij A f).coker.refl' x⟩
  change (if x ∈ f '' A then (Sum.inl x : X ⊕ X ⊕ X) else Sum.inr (Sum.inr x)) =
    (if y ∈ f '' A then Sum.inl y else Sum.inr (Sum.inr y)) at h
  by_cases hx : x ∈ f '' A <;> by_cases hy : y ∈ f '' A <;> simp only [hx, hy, ↓reduceIte] at h
  · exact Sum.inl.inj h
  · cases h
  · cases h
  · exact Sum.inr.inj (Sum.inr.inj h)

private lemma pBij_idem_id (A : Set X) : IsIdempotentElem (pBij A id) :=
  isIdempotentElem_iff_superKer_rel.mpr ⟨fun x _ h ↦ by
      obtain ⟨_, rfl⟩ := pBij_lr.mp h; exact (pBij A id).superKer.refl' x,
    fun _ _ _ _ _ _ hsup ↦ by
      rw [superKer_def, pBij_cok, sup_bot_eq] at hsup; exact hsup⟩

private lemma pBij_congr {A : Set X} {f g : X → X} (hf : Set.InjOn f A) (hg : Set.InjOn g A)
    (heq : ∀ x ∈ A, f x = g x) : pBij A f = pBij A g :=
  ext_rel_three (fun _ _ ↦ by rw [← ker_rel_iff, ← ker_rel_iff, pBij_ker hf, pBij_ker hg])
    (fun x y ↦ by rw [pBij_lr, pBij_lr]
                  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, (heq x hx).symm.trans h⟩,
                    fun ⟨hx, h⟩ ↦ ⟨hx, (heq x hx).trans h⟩⟩)
    (fun _ _ ↦ by rw [← coker_rel_iff, ← coker_rel_iff, pBij_cok, pBij_cok])

private lemma pBij_mul {A : Set X} {f g : X → X} (hf : Set.InjOn f A) (hg : Set.InjOn g (f '' A)) :
    pBij A f * pBij (f '' A) g = pBij A (g ∘ f) := by
  have hgf : Set.InjOn (g ∘ f) A := hg.comp hf (Set.mapsTo_image f A)
  have hS : (pBij A f).coker ⊔ (pBij (f '' A) g).ker = ⊥ := by
    rw [pBij_cok, pBij_ker hg, bot_sup_eq]
  refine ext_rel_three (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
  · rw [mul_rel_inl_inl_iff, ← ker_rel_iff (a := pBij A (g ∘ f)), pBij_ker hf, pBij_ker hgf, hS]
    refine ⟨?_, fun h ↦ Or.inl h⟩; rintro (h | ⟨_, _, h1, h2, hy⟩); · exact h
    obtain rfl : _ = _ := hy; obtain ⟨hx, rfl⟩ := pBij_lr.mp h1
    obtain ⟨hy', hfx⟩ := pBij_lr.mp h2; exact hf hx hy' hfx.symm
  · rw [mul_rel_inl_inr_iff, hS, pBij_lr]
    refine ⟨fun ⟨_, _, h1, h2, hy⟩ ↦ ?_, fun ⟨hx, h⟩ ↦ ⟨f x, f x, pBij_lr.mpr ⟨hx, rfl⟩,
      pBij_lr.mpr ⟨⟨x, hx, rfl⟩, h⟩, rfl⟩⟩
    obtain rfl : _ = _ := hy; obtain ⟨hx, rfl⟩ := pBij_lr.mp h1
    obtain ⟨_, rfl⟩ := pBij_lr.mp h2; exact ⟨hx, rfl⟩
  · rw [mul_rel_inr_inr_iff, hS, ← coker_rel_iff (a := pBij A (g ∘ f)), pBij_cok, pBij_cok]
    refine ⟨?_, fun h ↦ Or.inl h⟩; rintro (h | ⟨_, _, h1, h2, hy⟩); · exact h
    obtain rfl : _ = _ := hy; obtain ⟨_, rfl⟩ := pBij_lr.mp h1; exact (pBij_lr.mp h2).2

private noncomputable def upd (y x : X) : X → X :=
  let _ := Classical.decEq X; fun z ↦ if z = y then x else z

private lemma upd_inj {A : Set X} {y x : X} (hx : x ∉ A) : Set.InjOn (upd y x) A := by
  classical
  intro a ha b hb hab; dsimp only [upd] at hab
  by_cases hay : a = y <;> by_cases hby : b = y <;> simp only [hay, hby, ↓reduceIte] at hab
  · exact hay.trans hby.symm
  · exact absurd (hab ▸ hb) hx
  · exact absurd (hab.symm ▸ ha) hx
  · exact hab

private lemma upd_img {A : Set X} {y x : X} (hy : y ∈ A) : upd y x '' A = insert x (A \ {y}) := by
  classical
  ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨a, ha, h⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨y, hy, by simp [upd, h]⟩)
    fun ⟨hz, hzy⟩ ↦ ⟨z, hz, by simp [upd, hzy]⟩⟩
  dsimp only [upd] at h
  by_cases hay : a = y
  · left; simp only [hay, ↓reduceIte] at h; exact h.symm
  · right; simp only [hay, ↓reduceIte] at h; exact ⟨h ▸ ha, fun h' ↦ hay (h.trans h')⟩

private noncomputable def mergeStep (y x : X) : PartitionDiagram X :=
  let _ := Classical.decEq X
  ⟨Setoid.ker (Sum.elim (fun u ↦ if u = y then (Sum.inl x : X ⊕ Unit) else Sum.inl u)
    (fun v ↦ if v = y then (Sum.inr () : X ⊕ Unit) else Sum.inl v))⟩

private lemma mergeStep_idem {y x : X} (hyx : y ≠ x) : IsIdempotentElem (mergeStep y x) := by
  classical
  have hker_yx : (mergeStep y x).ker y x := by
    change (if y = y then (Sum.inl x : X ⊕ Unit) else Sum.inl y) =
      (if x = y then Sum.inl x else Sum.inl x); simp [hyx.symm]
  refine isIdempotentElem_iff_superKer_rel.mpr ⟨fun u v h ↦ ?_, fun _ _ _ _ _ _ hsup ↦ ?_⟩
  · change (if u = y then (Sum.inl x : X ⊕ Unit) else Sum.inl u) =
      (if v = y then Sum.inr () else Sum.inl v) at h
    by_cases hu : u = y <;> by_cases hv : v = y <;> simp only [hu, hv, ↓reduceIte] at h
    · cases h
    · rw [hu]; obtain rfl := Sum.inl.inj h; exact (le_sup_left : (mergeStep y x).ker ≤ _) hker_yx
    · cases h
    · obtain rfl := Sum.inl.inj h; exact (mergeStep y x).superKer.refl' u
  · refine (sup_le le_rfl fun a b hab ↦ ?_ : (mergeStep y x).superKer ≤ (mergeStep y x).ker) hsup
    change (if a = y then (Sum.inr () : X ⊕ Unit) else Sum.inl a) =
      (if b = y then Sum.inr () else Sum.inl b) at hab
    by_cases ha : a = y <;> by_cases hb : b = y <;> simp only [ha, hb, ↓reduceIte] at hab
    · rw [ha, hb]
    · cases hab
    · cases hab
    · rw [Sum.inl.inj hab]

private lemma pBij_upd_mem {A : Set X} {y x : X} (hy : y ∈ A) (hx : x ∉ A) :
    pBij A (upd y x) ∈ Subsemigroup.closure {e : PartitionDiagram X | IsIdempotentElem e} := by
  classical
  have hidA : Set.InjOn (id : X → X) A := Set.injOn_id A
  have hf_inj : Set.InjOn (upd y x) A := upd_inj hx
  have hmk : ∀ u v, (mergeStep y x).ker u v ↔ upd y x u = upd y x v := fun u v ↦ by
    change (if u = y then (Sum.inl x : X ⊕ Unit) else Sum.inl u) = _ ↔ upd y x u = upd y x v
    dsimp only [upd]; by_cases hu : u = y <;> by_cases hv : v = y <;> simp [hu, hv]
  have hmlr : ∀ u v, (mergeStep y x).Rel (Sum.inl u) (Sum.inr v) ↔ v ≠ y ∧ upd y x u = v :=
    fun u v ↦ by
      change (if u = y then (Sum.inl x : X ⊕ Unit) else Sum.inl u) =
        (if v = y then Sum.inr () else Sum.inl v) ↔ v ≠ y ∧ upd y x u = v
      dsimp only [upd]; by_cases hu : u = y <;> by_cases hv : v = y <;> simp [hu, hv]
  have hmcok : (mergeStep y x).coker = ⊥ := Setoid.ext fun u v ↦ ⟨fun h ↦ by
    change (if u = y then (Sum.inr () : X ⊕ Unit) else Sum.inl u) =
      (if v = y then Sum.inr () else Sum.inl v) at h
    by_cases hu : u = y <;> by_cases hv : v = y <;> simp_all,
    fun h ↦ h ▸ (mergeStep y x).coker.refl' u⟩
  have hS : (pBij A id).coker ⊔ (mergeStep y x).ker = (mergeStep y x).ker := by
    rw [pBij_cok, bot_sup_eq]
  have hmul : pBij A id * mergeStep y x = pBij A (upd y x) := by
    refine ext_rel_three (fun u v ↦ ?_) (fun u v ↦ ?_) (fun u v ↦ ?_)
    · rw [mul_rel_inl_inl_iff, ← ker_rel_iff (a := pBij A (upd y x)), pBij_ker hidA,
        pBij_ker hf_inj, hS]
      refine ⟨?_, fun h ↦ Or.inl h⟩; rintro (h | ⟨_, _, h1, h2, hK⟩); · exact h
      obtain ⟨hu, rfl⟩ := pBij_lr.mp h1; obtain ⟨hv, rfl⟩ := pBij_lr.mp h2
      rw [hmk] at hK; dsimp only [upd, id_eq] at hK
      by_cases h1y : u = y <;> by_cases h2y : v = y <;> simp only [h1y, h2y, ↓reduceIte] at hK
      · exact h1y.trans h2y.symm
      · exact absurd (hK ▸ hv) hx
      · exact absurd (hK.symm ▸ hu) hx
      · exact hK
    · rw [mul_rel_inl_inr_iff, hS, pBij_lr]
      refine ⟨fun ⟨_, _, h1, h2, hK⟩ ↦ ?_, fun ⟨hu, h⟩ ↦ ⟨u, u, pBij_lr.mpr ⟨hu, rfl⟩,
        (hmlr u v).mpr ⟨fun hv ↦ by
          subst hv; dsimp only [upd] at h; split_ifs at h with huy
          · exact hx (h ▸ hy)
          · exact huy h, h⟩, (mergeStep y x).ker.refl' u⟩⟩
      obtain ⟨hu, rfl⟩ := pBij_lr.mp h1; obtain ⟨_, h2eq⟩ := (hmlr _ v).mp h2
      rw [hmk] at hK; exact ⟨hu, hK.trans h2eq⟩
    · rw [mul_rel_inr_inr_iff, hS, hmcok, ← coker_rel_iff, pBij_cok]
      refine ⟨?_, fun h ↦ Or.inl h⟩; rintro (h | ⟨_, _, h1, h2, hK⟩); · exact h
      rw [hmk] at hK; exact ((hmlr _ u).mp h1).2.symm.trans (hK.trans ((hmlr _ v).mp h2).2)
  rw [← hmul]
  exact Subsemigroup.mul_mem _ (Subsemigroup.subset_closure (pBij_idem_id A))
    (Subsemigroup.subset_closure (mergeStep_idem fun h ↦ hx (h ▸ hy)))

private lemma pBij_swap_mem [DecidableEq X] {A : Set X} {u v w : X} (hu : u ∈ A) (hv : v ∈ A)
    (hw : w ∉ A) (huv : u ≠ v) :
    pBij A (Equiv.swap u v) ∈
      Subsemigroup.closure {e : PartitionDiagram X | IsIdempotentElem e} := by
  let A1 := insert w (A \ {u}); let A2 := insert u (A1 \ {v})
  have hvA1 : v ∈ A1 := Or.inr ⟨hv, huv.symm⟩
  have huA1 : u ∉ A1 := fun h ↦ h.elim (fun h' ↦ hw (h' ▸ hu)) (fun ⟨_, h'⟩ ↦ h' rfl)
  have hwA2 : w ∈ A2 := Or.inr ⟨Or.inl rfl, fun h ↦ hw (h ▸ hv)⟩
  have hvA2 : v ∉ A2 := fun h ↦ h.elim (fun h' ↦ huv h'.symm) (fun ⟨_, h'⟩ ↦ h' rfl)
  have hA1 : upd u w '' A = A1 := upd_img hu
  have hA2 : upd v u '' A1 = A2 := upd_img hvA1
  have hprod : pBij A (upd u w) * pBij A1 (upd v u) * pBij A2 (upd w v) =
      pBij A (Equiv.swap u v) := by
    have h12 : pBij A (upd u w) * pBij A1 (upd v u) = pBij A (upd v u ∘ upd u w) := by
      rw [← hA1]; exact pBij_mul (upd_inj hw) (hA1.symm ▸ upd_inj huA1)
    have himg12 : (upd v u ∘ upd u w) '' A = A2 := by rw [Set.image_comp, hA1, hA2]
    rw [h12, ← himg12, pBij_mul ((upd_inj huA1).comp (upd_inj hw) (hA1 ▸ Set.mapsTo_image _ A))
      (himg12.symm ▸ upd_inj hvA2)]
    refine pBij_congr ((upd_inj hvA2).comp ((upd_inj huA1).comp (upd_inj hw)
        (hA1 ▸ Set.mapsTo_image _ A)) (himg12 ▸ Set.mapsTo_image _ A))
      (Equiv.swap u v).injective.injOn fun z hz ↦ ?_
    dsimp only [Function.comp_apply, upd]
    by_cases hzu : z = u
    · subst hzu; simp [show w ≠ v from fun h ↦ hw (h ▸ hv)]
    · by_cases hzv : z = v
      · subst hzv; simp [huv.symm, show u ≠ w from fun h ↦ hw (h ▸ hu)]
      · have hzw : z ≠ w := fun h ↦ hw (h ▸ hz)
        simp only [hzu, hzv, hzw, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hzu hzv]
  rw [← hprod]
  exact Subsemigroup.mul_mem _ (Subsemigroup.mul_mem _ (pBij_upd_mem hu hw)
    (pBij_upd_mem hvA1 huA1)) (pBij_upd_mem hwA2 hvA2)

private lemma pBij_perm_mem [Finite X] {A : Set X} (hA : A ≠ Set.univ) (f : X → X)
    (σ : Equiv.Perm A) (hf_eq : ∀ (x : X) (hx : x ∈ A), f x = (σ ⟨x, hx⟩).1) :
    pBij A f ∈ Subsemigroup.closure {e : PartitionDiagram X | IsIdempotentElem e} := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨w, hw⟩ : ∃ w : X, w ∉ A := by
    by_contra h; push Not at h; exact hA (Set.eq_univ_iff_forall.mpr h)
  let extP : Equiv.Perm A → (X → X) := fun τ x ↦ if hx : x ∈ A then (τ ⟨x, hx⟩).1 else x
  have hext_inj : ∀ τ : Equiv.Perm A, Set.InjOn (extP τ) A := fun τ a ha b hb hab ↦ by
    simp only [extP, ha, hb, ↓reduceDIte] at hab
    exact congrArg Subtype.val (τ.injective (Subtype.ext hab))
  have hext_img : ∀ τ : Equiv.Perm A, extP τ '' A = A := fun τ ↦ Set.ext fun y ↦ by
    simp only [Set.mem_image]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨(τ⁻¹ ⟨y, hy⟩).1, (τ⁻¹ ⟨y, hy⟩).2, ?_⟩⟩
    · simp only [extP, hx, ↓reduceDIte] at hxy; exact hxy ▸ (τ ⟨x, hx⟩).2
    · simp only [extP, (τ⁻¹ ⟨y, hy⟩).2, ↓reduceDIte, Subtype.coe_eta]
      exact congrArg Subtype.val (τ.apply_symm_apply ⟨y, hy⟩)
  have hf_inj : Set.InjOn f A := fun a ha b hb hab ↦ by
    rw [hf_eq a ha, hf_eq b hb] at hab
    exact congrArg Subtype.val (σ.injective (Subtype.ext hab))
  rw [pBij_congr hf_inj (hext_inj σ) fun x hx ↦ by
    simp only [extP, hx, ↓reduceDIte]; exact hf_eq x hx]
  suffices ∀ τ : Equiv.Perm A,
      pBij A (extP τ) ∈ Subsemigroup.closure {e : PartitionDiagram X | IsIdempotentElem e} from
    this σ
  intro τ
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [pBij_congr (hext_inj 1) (Set.injOn_id A) fun x hx ↦ by simp [extP, hx]]
    exact Subsemigroup.subset_closure (pBij_idem_id A)
  | swap_mul τ a b hab hτ =>
    have hmul : pBij A (extP τ) * pBij A (extP (Equiv.swap a b)) =
        pBij A (extP (Equiv.swap a b * τ)) := by
      have hm := pBij_mul (hext_inj τ) (by rw [hext_img τ]; exact hext_inj (Equiv.swap a b))
      rw [hext_img τ] at hm; rw [hm]
      have hmaps : Set.MapsTo (extP τ) A A := fun y hy ↦ by
        have h' : extP τ y ∈ extP τ '' A := Set.mem_image_of_mem (extP τ) hy
        rwa [hext_img τ] at h'
      refine pBij_congr ((hext_inj (Equiv.swap a b)).comp (hext_inj τ) hmaps)
        (hext_inj (Equiv.swap a b * τ)) fun x hx ↦ ?_
      simp only [Function.comp_apply, extP, hx, (τ ⟨x, hx⟩).2, ↓reduceDIte, Subtype.coe_eta,
        Equiv.Perm.mul_apply]
    rw [← hmul]; refine Subsemigroup.mul_mem _ hτ ?_
    rw [pBij_congr (hext_inj (Equiv.swap a b)) (Equiv.swap a.1 b.1).injective.injOn fun x hx ↦ by
      by_cases hxa : x = a.1
      · subst hxa; simp [extP, hx, Subtype.coe_eta]
      · by_cases hxb : x = b.1
        · subst hxb; simp [extP, hx, Subtype.coe_eta]
        · simp [extP, hx, Equiv.swap_apply_of_ne_of_ne (show (⟨x, hx⟩ : A) ≠ a from
            fun h ↦ hxa (congrArg Subtype.val h)) (show (⟨x, hx⟩ : A) ≠ b from
            fun h ↦ hxb (congrArg Subtype.val h)), Equiv.swap_apply_of_ne_of_ne hxa hxb]]
    exact pBij_swap_mem a.2 b.2 hw (fun h ↦ hab (Subtype.ext h))

private lemma pBij_mem_closure [Finite X] {A : Set X} (hA : A ≠ Set.univ) {f : X → X}
    (hf : Set.InjOn f A) :
    pBij A f ∈ Subsemigroup.closure {e : PartitionDiagram X | IsIdempotentElem e} := by
  classical
  suffices ∀ n : ℕ, ∀ (A : Set X) (f : X → X), A ≠ Set.univ → Set.InjOn f A →
      Nat.card (A \ (f '' A) : Set X) = n →
      pBij A f ∈ Subsemigroup.closure {e : PartitionDiagram X | IsIdempotentElem e} from
    this _ A f hA hf rfl
  intro n; induction n with
  | zero =>
    intro A f hA hf hcard
    have hsub : A ⊆ f '' A := fun x hx ↦ by
      by_contra hnx
      have : Nonempty (↥(A \ (f '' A))) := ⟨⟨x, hx, hnx⟩⟩
      exact (Nat.card_pos (α := ↥(A \ (f '' A)))).ne' hcard
    have heq : f '' A = A := (Set.eq_of_subset_of_ncard_le hsub
      (by simpa only [Nat.card_coe_set_eq] using
        (Nat.card_congr (Equiv.Set.imageOfInjOn f A hf)).ge) (Set.toFinite _)).symm
    let σFun : A → A := fun x ↦ ⟨f x.1, by
      have hx' : f x.1 ∈ f '' A := Set.mem_image_of_mem f x.2
      rwa [heq] at hx'⟩
    have hσ_inj : Function.Injective σFun :=
      fun a b h ↦ Subtype.ext (hf a.2 b.2 (congrArg Subtype.val h))
    have hσ_bij : Function.Bijective σFun :=
      ⟨hσ_inj, Finite.injective_iff_surjective.mp hσ_inj⟩
    let σ : Equiv.Perm A := Equiv.ofBijective σFun hσ_bij
    exact pBij_perm_mem hA f σ fun x hx ↦
      (congrArg Subtype.val (Equiv.ofBijective_apply σFun hσ_bij ⟨x, hx⟩)).symm
  | succ k ih =>
    intro A f hA hf hcard
    have hpos : 0 < Nat.card (↥(A \ (f '' A))) := hcard ▸ Nat.succ_pos k
    obtain ⟨⟨y, hyA, hyIm⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    have hB_pos : (f '' A \ A).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      have heq := Set.eq_of_subset_of_ncard_le h (by simpa only [Nat.card_coe_set_eq] using
        (Nat.card_congr (Equiv.Set.imageOfInjOn f A hf)).symm.ge) (Set.toFinite A)
      exact hyIm (heq.symm ▸ hyA)
    obtain ⟨x, hxIm, hxA⟩ := hB_pos
    let A' := insert x (A \ {y})
    have hA'_eq : upd y x '' A = A' := upd_img hyA
    have hA'_ne : A' ≠ Set.univ := fun huniv ↦
      (huniv.symm ▸ trivial : y ∈ A').elim (fun h ↦ hxA (h ▸ hyA)) (fun ⟨_, h⟩ ↦ h rfl)
    let g := Function.update f x (f y)
    have hg_inj : Set.InjOn g A' := fun a ha b hb hab ↦ by
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact hax.trans hbx.symm
      · simp only [g, hax, Function.update_self, Function.update_of_ne hbx] at hab
        rcases hb with rfl | ⟨hbA, hby⟩
        · exact absurd rfl hbx
        · exact absurd (hf hyA hbA hab).symm hby
      · simp only [g, hbx, Function.update_self, Function.update_of_ne hax] at hab
        rcases ha with rfl | ⟨haA, hay⟩
        · exact absurd rfl hax
        · exact absurd (hf haA hyA hab) hay
      · simp only [g, Function.update_of_ne hax, Function.update_of_ne hbx] at hab
        rcases ha with rfl | ⟨haA, _⟩; · exact absurd rfl hax
        rcases hb with rfl | ⟨hbA, _⟩; · exact absurd rfl hbx
        exact hf haA hbA hab
    have hg_img : g '' A' = f '' A := Set.ext fun z ↦ by
      simp only [Set.mem_image]; refine ⟨fun ⟨a, ha, h⟩ ↦ ?_, fun ⟨a, haA, h⟩ ↦ ?_⟩
      · by_cases hax : a = x
        · exact ⟨y, hyA, by simpa [g, hax] using h⟩
        · rcases ha with rfl | ⟨haA, _⟩
          · exact absurd rfl hax
          · exact ⟨a, haA, by simpa [g, hax] using h⟩
      · by_cases hay : a = y
        · subst hay; exact ⟨x, Or.inl rfl, by simpa [g] using h⟩
        · exact ⟨a, Or.inr ⟨haA, hay⟩, by
            simpa [g, show a ≠ x from fun h ↦ hxA (h ▸ haA)] using h⟩
    have hdiff_eq : (A' \ (g '' A') : Set X) = (A \ (f '' A)) \ {y} := by
      rw [hg_img]; ext z; simp only [A', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ absurd (h ▸ hxIm) h2) fun ⟨ha, hne⟩ ↦ ⟨⟨ha, h2⟩, hne⟩,
        fun ⟨⟨ha, h2⟩, hne⟩ ↦ ⟨Or.inr ⟨ha, hne⟩, h2⟩⟩
    have hcard' : Nat.card (A' \ (g '' A') : Set X) = k := by
      rw [hdiff_eq, Nat.card_coe_set_eq,
        Set.ncard_sdiff_singleton_of_mem (s := A \ (f '' A)) ⟨hyA, hyIm⟩,
        ← Nat.card_coe_set_eq, hcard, Nat.add_sub_cancel]
    have hprod : pBij A (upd y x) * pBij A' g = pBij A f := by
      rw [← hA'_eq, pBij_mul (upd_inj hxA) (hA'_eq.symm ▸ hg_inj)]
      refine pBij_congr (hg_inj.comp (upd_inj hxA) (hA'_eq ▸ Set.mapsTo_image _ A)) hf fun a ha ↦ ?_
      have hax : a ≠ x := fun h ↦ hxA (h ▸ ha)
      dsimp only [Function.comp_apply, upd, g]
      by_cases hay : a = y <;> simp [hay, hax]
    rw [← hprod]; exact Subsemigroup.mul_mem _ (pBij_upd_mem hyA hxA) (ih A' g hA'_ne hg_inj hcard')

private noncomputable def eKerMap (S : Set X) (r : Setoid X) (g : X → X) : PartitionDiagram X :=
  let _ := Classical.decPred (· ∈ S); let _ := Classical.decPred (· ∈ g '' S)
  ⟨Setoid.ker (Sum.elim
    (fun x ↦ if x ∈ S then (Sum.inl (g x) : X ⊕ Quotient r ⊕ X)
      else Sum.inr (Sum.inl (Quotient.mk r x)))
    (fun y ↦ if y ∈ g '' S then Sum.inl y else Sum.inr (Sum.inr y)))⟩

private lemma eKerMap_lr {S : Set X} {r : Setoid X} {g : X → X} {x y : X} :
    (eKerMap S r g).Rel (Sum.inl x) (Sum.inr y) ↔ x ∈ S ∧ g x = y := by
  classical
  change (if x ∈ S then (Sum.inl (g x) : X ⊕ Quotient r ⊕ X) else Sum.inr (Sum.inl _)) =
    (if y ∈ g '' S then Sum.inl y else Sum.inr (Sum.inr y)) ↔ _
  refine ⟨fun h ↦ ?_, fun ⟨hx, h⟩ ↦ ?_⟩
  · by_cases hx : x ∈ S <;> by_cases hy : y ∈ g '' S <;> simp only [hx, hy, ↓reduceIte] at h
    · exact ⟨hx, Sum.inl.inj h⟩
    · cases h
    · cases h
    · cases h
  · have hy : y ∈ g '' S := ⟨x, hx, h⟩; simp only [hx, hy, ↓reduceIte, h]

private lemma eKerMap_ker {S : Set X} {r : Setoid X} {g : X → X}
    (hS : ∀ ⦃x y⦄, x ∈ S → r x y → y ∈ S)
    (hg : ∀ ⦃x y⦄, x ∈ S → y ∈ S → (g x = g y ↔ r x y)) : (eKerMap S r g).ker = r := by
  classical
  refine Setoid.ext fun x y ↦ ?_
  change (if x ∈ S then (Sum.inl (g x) : X ⊕ Quotient r ⊕ X) else Sum.inr (Sum.inl _)) =
    (if y ∈ S then Sum.inl (g y) else Sum.inr (Sum.inl _)) ↔ _
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx, hy, ↓reduceIte]
  · simp only [Sum.inl.injEq]; exact hg hx hy
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd (hS hx h) hy⟩; cases h
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd (hS hy (r.symm' h)) hx⟩; cases h
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Quotient.eq]

private lemma eKerMap_cok {S : Set X} {r : Setoid X} {g : X → X} :
    (eKerMap S r g).coker = ⊥ := by
  classical
  refine Setoid.ext fun y₁ y₂ ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ (eKerMap S r g).coker.refl' y₁⟩
  change (if y₁ ∈ g '' S then (Sum.inl y₁ : X ⊕ Quotient r ⊕ X) else Sum.inr (Sum.inr y₁)) =
    (if y₂ ∈ g '' S then Sum.inl y₂ else Sum.inr (Sum.inr y₂)) at h
  by_cases h1 : y₁ ∈ g '' S <;> by_cases h2 : y₂ ∈ g '' S <;> simp only [h1, h2, ↓reduceIte] at h
  · exact Sum.inl.inj h
  · cases h
  · cases h
  · exact Sum.inr.inj (Sum.inr.inj h)

private lemma eKerMap_idem {S : Set X} {r : Setoid X} {g : X → X}
    (hS : ∀ ⦃x y⦄, x ∈ S → r x y → y ∈ S)
    (hg : ∀ ⦃x y⦄, x ∈ S → y ∈ S → (g x = g y ↔ r x y))
    (hid : ∀ ⦃x⦄, x ∈ S → r x (g x)) : IsIdempotentElem (eKerMap S r g) :=
  isIdempotentElem_iff_superKer_rel.mpr ⟨fun x _ h ↦ by
      obtain ⟨hx, rfl⟩ := eKerMap_lr.mp h
      exact (le_sup_left : (eKerMap S r g).ker ≤ _)
        ((Setoid.ext_iff.mp (eKerMap_ker hS hg) x (g x)).mpr (hid hx)),
    fun _ _ _ _ _ _ hsup ↦ by
      rwa [superKer_def, eKerMap_cok, sup_bot_eq] at hsup⟩

/-- **Idempotent-generated submonoid theorem (`thm:partition-idempotent-generated`)**: on any finite
type `X`, `a ∈ ⟨E(PartitionDiagram X)⟩ ↔ a = 1 ∨ a.rank < Nat.card X`. -/
theorem mem_closure_idempotents_iff [Finite X] {a : PartitionDiagram X} :
    a ∈ Subsemigroup.closure {e : PartitionDiagram X | IsIdempotentElem e} ↔
      a = 1 ∨ a.rank < Nat.card X := by
  classical
  let E := Subsemigroup.closure {e : PartitionDiagram X | IsIdempotentElem e}
  constructor
  · intro ha
    induction ha using Subsemigroup.closure_induction with
    | mem e he =>
      rcases lt_or_eq_of_le e.rank_le_natCard with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (eq_one_of_isIdempotentElem_of_rank_eq_natCard he heq)
    | mul x y _ _ ihx ihy =>
      rcases ihx with rfl | hx
      · simpa only [one_mul] using ihy
      · exact Or.inr (lt_of_le_of_lt (rank_mul_le_left x y) hx)
  · rintro (rfl | hlt)
    · exact Subsemigroup.subset_closure IsIdempotentElem.one
    · let repU : Quotient (a.ker.comap (Subtype.val : a.dom → X)) → X := fun q ↦ (Quotient.out q).1
      have hrepU_dom : ∀ q, repU q ∈ a.dom := fun q ↦ (Quotient.out q).2
      have hrepU_mk : ∀ q, Quotient.mk (a.ker.comap (Subtype.val : a.dom → X))
          ⟨repU q, hrepU_dom q⟩ = q := fun q ↦ Quotient.out_eq q
      let A : Set X := Set.range repU
      have hrepU_inj : Function.Injective repU := fun q₁ q₂ h ↦ by
        rw [← hrepU_mk q₁, ← hrepU_mk q₂]; exact congrArg _ (Subtype.ext h)
      have hrep_out : ∀ {x : X} (hx : x ∈ a.dom), a.ker x (repU (Quotient.mk _ ⟨x, hx⟩)) :=
        fun {x} hx ↦ (Quotient.exact (hrepU_mk (Quotient.mk _ ⟨x, hx⟩)).symm :
          (a.ker.comap Subtype.val) ⟨x, hx⟩ _)
      have hrep_ker : ∀ {x y : X} (hx : x ∈ a.dom) (hy : y ∈ a.dom),
          repU (Quotient.mk _ ⟨x, hx⟩) = repU (Quotient.mk _ ⟨y, hy⟩) → a.ker x y :=
        fun hx hy h ↦ (Quotient.exact (hrepU_inj h) : (a.ker.comap Subtype.val) ⟨_, hx⟩ ⟨_, hy⟩)
      have hA_ne : A ≠ Set.univ := fun huniv ↦ by
        have hcard : Nat.card A = a.rank := by
          rw [rank_eq_natCard_dom_quotKer]
          exact (Nat.card_congr (Equiv.ofInjective repU hrepU_inj)).symm
        rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ] at hcard; exact hlt.ne hcard.symm
      let f : X → X := fun x ↦ if hx : x ∈ a.dom then Classical.choose hx else x
      have hf_rel : ∀ x ∈ A, a.Rel (Sum.inl x) (Sum.inr (f x)) := fun x ⟨q, hq⟩ ↦ by
        subst hq; simpa only [f, hrepU_dom q, ↓reduceDIte] using Classical.choose_spec (hrepU_dom q)
      have hf_inj : Set.InjOn f A := fun _ ⟨q₁, h1⟩ _ ⟨q₂, h2⟩ hfx ↦ by
        subst h1; subst h2; rw [show q₁ = q₂ by
          rw [← hrepU_mk q₁, ← hrepU_mk q₂]
          exact Quotient.sound (a.rel_trans (hf_rel _ ⟨q₁, rfl⟩)
            (hfx ▸ a.rel_symm (hf_rel _ ⟨q₂, rfl⟩)))]
      let gU : X → X := fun x ↦ if hx : x ∈ a.dom then repU (Quotient.mk _ ⟨x, hx⟩) else x
      let gL : X → X := fun y ↦ if hy : y ∈ a.codom then
        f (repU (Quotient.mk _ ⟨Classical.choose hy, ⟨y, Classical.choose_spec hy⟩⟩)) else y
      have hgU_eq : ∀ {x y : X}, x ∈ a.dom → y ∈ a.dom → (gU x = gU y ↔ a.ker x y) :=
        fun hx hy ↦ by
          simp only [gU, hx, hy, ↓reduceDIte, hrepU_inj.eq_iff, Quotient.eq]; rfl
      have hgU_id : ∀ {x : X}, x ∈ a.dom → a.ker x (gU x) := fun hx ↦ by
        simp only [gU, hx, ↓reduceDIte]; exact hrep_out hx
      have hgL_eq : ∀ {y₁ y₂ : X}, y₁ ∈ a.codom → y₂ ∈ a.codom → (gL y₁ = gL y₂ ↔ a.coker y₁ y₂) :=
        fun {y₁ y₂} h1 h2 ↦ by
          simp only [gL, h1, h2, ↓reduceDIte]
          refine ⟨fun h ↦ a.rel_trans (a.rel_symm (Classical.choose_spec h1)) (a.rel_trans
              (hrep_ker _ _ (hf_inj ⟨_, rfl⟩ ⟨_, rfl⟩ h))
              (Classical.choose_spec h2)), fun hcok ↦ ?_⟩
          have hq : Quotient.mk (a.ker.comap (Subtype.val : a.dom → X))
              ⟨Classical.choose h1, ⟨y₁, Classical.choose_spec h1⟩⟩ =
              Quotient.mk _ ⟨Classical.choose h2, ⟨y₂, Classical.choose_spec h2⟩⟩ :=
            Quotient.sound (a.rel_trans (Classical.choose_spec h1)
              (a.rel_trans hcok (a.rel_symm (Classical.choose_spec h2))))
          rw [hq]
      have hgL_id : ∀ {y : X}, y ∈ a.codom → a.coker y (gL y) := fun {y} hy ↦ by
        simp only [gL, hy, ↓reduceDIte]
        have hker := hrep_out (⟨y, Classical.choose_spec hy⟩ : Classical.choose hy ∈ a.dom)
        exact a.rel_trans (a.rel_symm (Classical.choose_spec hy))
          (a.rel_trans hker (hf_rel _ ⟨_, rfl⟩))
      let eU := eKerMap a.dom a.ker gU
      let eL := star (eKerMap a.codom a.coker gL)
      have heU_idem : IsIdempotentElem eU :=
        eKerMap_idem (fun _ _ ↦ dom_closed_ker) (fun _ _ ↦ hgU_eq) (fun _ ↦ hgU_id)
      have heL_idem : IsIdempotentElem eL := isIdempotentElem_iff.mpr (by
        rw [show eL = star (eKerMap a.codom a.coker gL) from rfl, ← star_mul_eq,
          (eKerMap_idem (fun _ _ ↦ codom_closed_coker) (fun _ _ ↦ hgL_eq) (fun _ ↦ hgL_id)).eq])
      have heU_ker : eU.ker = a.ker := eKerMap_ker (fun _ _ ↦ dom_closed_ker) (fun _ _ ↦ hgU_eq)
      have heL_cok : eL.coker = a.coker := by
        rw [coker_star]; exact eKerMap_ker (fun _ _ ↦ codom_closed_coker) (fun _ _ ↦ hgL_eq)
      have heU_lr : ∀ x y, eU.Rel (Sum.inl x) (Sum.inr y) ↔
          ∃ hx : x ∈ a.dom, repU (Quotient.mk _ ⟨x, hx⟩) = y := fun x y ↦ by
        rw [eKerMap_lr]; exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by simpa only [gU, hx, ↓reduceDIte] using h⟩,
          fun ⟨hx, h⟩ ↦ ⟨hx, by simpa only [gU, hx, ↓reduceDIte] using h⟩⟩
      have heL_lr : ∀ x y, eL.Rel (Sum.inl x) (Sum.inr y) ↔
          ∃ hy : y ∈ a.codom, gL y = x := fun x y ↦ by
        rw [star_rel_iff]
        exact ⟨fun h ↦ let ⟨hy, h'⟩ := eKerMap_lr.mp ((eKerMap a.codom a.coker gL).rel_symm h)
            ⟨hy, h'⟩,
          fun ⟨hy, h'⟩ ↦ (eKerMap a.codom a.coker gL).rel_symm (eKerMap_lr.mpr ⟨hy, h'⟩)⟩
      let g := pBij A f
      have hS1 : eU.coker ⊔ g.ker = ⊥ := by rw [eKerMap_cok, pBij_ker hf_inj, bot_sup_eq]
      have heUg_ker : (eU * g).ker = a.ker := Setoid.ext fun x₁ x₂ ↦ by
        rw [ker_rel_iff, mul_rel_inl_inl_iff, heU_ker, hS1]
        refine ⟨?_, fun h ↦ Or.inl h⟩
        rintro (h | ⟨_, _, h1, h2, hy⟩); · exact h
        obtain rfl : _ = _ := hy
        obtain ⟨hx1, h1'⟩ := (heU_lr x₁ _).mp h1; obtain ⟨hx2, h2'⟩ := (heU_lr x₂ _).mp h2
        exact hrep_ker hx1 hx2 (h1'.trans h2'.symm)
      have heUg_cok : (eU * g).coker = ⊥ := Setoid.ext fun z₁ z₂ ↦ by
        rw [coker_rel_iff, mul_rel_inr_inr_iff, pBij_cok, hS1]
        refine ⟨?_, fun h ↦ Or.inl h⟩
        rintro (h | ⟨_, _, h1, h2, hy⟩); · exact h
        obtain rfl : _ = _ := hy; obtain ⟨_, rfl⟩ := pBij_lr.mp h1; exact (pBij_lr.mp h2).2
      have heUg_lr : ∀ x z, (eU * g).Rel (Sum.inl x) (Sum.inr z) ↔
          ∃ hx : x ∈ a.dom, f (repU (Quotient.mk _ ⟨x, hx⟩)) = z := fun x z ↦ by
        rw [mul_rel_inl_inr_iff, hS1]
        refine ⟨fun ⟨_, _, h1, h2, hy⟩ ↦ ?_, fun ⟨hx, h⟩ ↦ ⟨repU (Quotient.mk _ ⟨x, hx⟩),
          repU (Quotient.mk _ ⟨x, hx⟩), (heU_lr x _).mpr ⟨hx, rfl⟩,
          pBij_lr.mpr ⟨⟨_, rfl⟩, h⟩, rfl⟩⟩
        obtain rfl : _ = _ := hy; obtain ⟨hx, hrep⟩ := (heU_lr x _).mp h1
        obtain ⟨_, rfl⟩ := pBij_lr.mp h2; exact ⟨hx, by rw [hrep]⟩
      have hS2 : (eU * g).coker ⊔ eL.ker = ⊥ := by
        rw [heUg_cok, ker_star, eKerMap_cok, bot_sup_eq]
      have hfactor : eU * g * eL = a := by
        refine ext_rel_three (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
        · rw [mul_rel_inl_inl_iff, heUg_ker, hS2]
          refine ⟨?_, fun h ↦ Or.inl h⟩
          rintro (h | ⟨_, _, h1, h2, hz⟩); · exact h
          obtain rfl : _ = _ := hz
          obtain ⟨hx, hfx⟩ := (heUg_lr x _).mp h1; obtain ⟨hy, hfy⟩ := (heUg_lr y _).mp h2
          exact hrep_ker hx hy (hf_inj ⟨_, rfl⟩ ⟨_, rfl⟩ (hfx.trans hfy.symm))
        · rw [mul_rel_inl_inr_iff, hS2]
          refine ⟨fun ⟨_, _, h1, h2, hz⟩ ↦ ?_, fun hxy ↦ ⟨f (repU (Quotient.mk _ ⟨x, ⟨y, hxy⟩⟩)),
            f (repU (Quotient.mk _ ⟨x, ⟨y, hxy⟩⟩)), (heUg_lr x _).mpr ⟨⟨y, hxy⟩, rfl⟩,
            (heL_lr _ y).mpr ⟨⟨x, hxy⟩, by
              simp only [gL, show y ∈ a.codom from ⟨x, hxy⟩, ↓reduceDIte]
              congr 1; apply congrArg repU; apply Quotient.sound
              exact a.rel_trans (Classical.choose_spec (⟨x, hxy⟩ : y ∈ a.codom)) (a.rel_symm hxy)⟩,
            rfl⟩⟩
          obtain rfl : _ = _ := hz; obtain ⟨hx, hfx⟩ := (heUg_lr x _).mp h1
          obtain ⟨hy, hgy⟩ := (heL_lr _ y).mp h2
          simp only [gL, hy, ↓reduceDIte] at hgy
          have hker := hrep_ker hx ⟨y, Classical.choose_spec hy⟩
            (hf_inj ⟨_, rfl⟩ ⟨_, rfl⟩ (hfx.trans hgy.symm))
          exact a.rel_trans hker (Classical.choose_spec hy)
        · rw [mul_rel_inr_inr_iff, heL_cok, hS2]
          refine ⟨?_, fun h ↦ Or.inl h⟩
          rintro (h | ⟨_, _, h1, h2, hz⟩); · exact h
          obtain rfl : _ = _ := hz
          obtain ⟨hx, hgx⟩ := (heL_lr _ x).mp h1; obtain ⟨hy, hgy⟩ := (heL_lr _ y).mp h2
          simp only [gL, hx, hy, ↓reduceDIte] at hgx hgy
          have hker := hrep_ker ⟨x, Classical.choose_spec hx⟩ ⟨y, Classical.choose_spec hy⟩
            (hf_inj ⟨_, rfl⟩ ⟨_, rfl⟩ (hgx.trans hgy.symm))
          exact a.rel_trans (a.rel_symm (Classical.choose_spec hx))
            (a.rel_trans hker (Classical.choose_spec hy))
      rw [← hfactor]
      exact E.mul_mem (E.mul_mem (Subsemigroup.subset_closure heU_idem)
        (pBij_mem_closure hA_ne hf_inj)) (Subsemigroup.subset_closure heL_idem)

/-- Set-equality form of `thm:partition-idempotent-generated` on a `[Fintype X]`. -/
theorem closure_idempotents_eq [Fintype X] :
    (Subsemigroup.closure {e : PartitionDiagram X | IsIdempotentElem e} :
      Set (PartitionDiagram X)) = {a | a = 1 ∨ a.rank < Fintype.card X} := by
  ext a; simp only [SetLike.mem_coe, mem_closure_idempotents_iff, Nat.card_eq_fintype_card,
    Set.mem_ofPred_eq]

end IdempotentGenerated

/-! ### 4. `[Nontrivial]` Witnesses -/

/-- Positive `[Nontrivial]` witness on `Fin 3`: `1 : PartitionDiagram (Fin 3)` is idempotent and
not connected. -/
theorem exists_isIdempotentElem_not_isConnected_fin3 :
    ∃ e : PartitionDiagram (Fin 3), IsIdempotentElem e ∧ ¬ e.IsConnected := by
  refine ⟨1, IsIdempotentElem.one, fun h ↦ ?_⟩
  have h01 : (1 : PartitionDiagram (Fin 3)).superKer 0 1 := isConnected_iff_forall.mp h 0 1
  rw [superKer_def, ker_one, coker_one, bot_sup_eq] at h01
  exact Fin.zero_ne_one h01

/-- Positive `[Nontrivial]` witness on `Fin 3`: `rankZero ⊥ ⊥` is a non-identity element of
the idempotent-generated submonoid of `PartitionDiagram (Fin 3)`. -/
theorem exists_mem_closure_idempotents_ne_one_fin3 :
    ∃ a : PartitionDiagram (Fin 3),
      a ∈ Subsemigroup.closure {e : PartitionDiagram (Fin 3) | IsIdempotentElem e} ∧ a ≠ 1 := by
  refine ⟨rankZero ⊥ ⊥, Subsemigroup.subset_closure (isIdempotentElem_rankZero ⊥ ⊥), fun h ↦ ?_⟩
  have hr : (rankZero (⊥ : Setoid (Fin 3)) ⊥).rank = (1 : PartitionDiagram (Fin 3)).rank :=
    congrArg rank h
  rw [rankZero_rank, rank_one, Nat.card_eq_fintype_card, Fintype.card_fin] at hr
  omega

/-- Negative `[Nontrivial]` witness on `Fin 3`: a non-identity permutation diagram does not lie in
the idempotent-generated submonoid of `PartitionDiagram (Fin 3)`. -/
theorem exists_not_mem_closure_idempotents_fin3 :
    ∃ a : PartitionDiagram (Fin 3),
      a ∉ Subsemigroup.closure {e : PartitionDiagram (Fin 3) | IsIdempotentElem e} := by
  refine ⟨ofFun (Equiv.swap (0 : Fin 3) 1), fun hmem ↦ ?_⟩
  rcases mem_closure_idempotents_iff.mp hmem with h1 | hlt
  · exact absurd (congrFun (ofFun_injective h1) 0) (by decide)
  · have hr : (ofFun (Equiv.swap (0 : Fin 3) 1)).rank = Nat.card (Fin 3) :=
      rank_eq_natCard_iff.mpr ⟨Equiv.swap 0 1, rfl⟩
    omega

end PartitionDiagram

end Semigroup
