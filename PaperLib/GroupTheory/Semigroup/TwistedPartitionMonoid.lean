module

public import PaperLib.GroupTheory.Semigroup.FreeIdempotentSemigroup
public import PaperLib.GroupTheory.Semigroup.PartitionMonoid

import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The Twisted Partition Monoid

Formalizes the $\mathbb{Z}$-twisted partition monoid $\mathcal{P}_X^\Phi$
(`Semigroup.TwistedPartition X`), the floating-component 2-cocycle
`Semigroup.PartitionDiagram.floatingCount` ($\Phi(a, b)$), its monoid structure, regularity,
Green's relations pullback, maximal subgroup isomorphisms onto
`Multiplicative ℤ × Equiv.Perm (Fin e.val.rank)`, the biorder isomorphism
`IdempotentPoset (PartitionDiagram X) ≃ IdempotentPoset (TwistedPartition X)`, the
idempotent-generated submonoid characterization of $\mathcal{P}_n^\Phi$ ($n \ge 2$), and the
resulting surjective homomorphisms from maximal subgroups of
`FreeIdempotentSemigroup (PartitionDiagram (Fin n))` onto
`Multiplicative ℤ × Equiv.Perm (Fin e₀.val.rank)`.

## Main declarations

- `Semigroup.PartitionDiagram.IsFloatingClass`, `Semigroup.PartitionDiagram.floatingCount`:
  floating connected components of `prodGraphSetoid a b` and their count
  $\Phi(a, b) \in \mathbb{N}$.
- `Semigroup.PartitionDiagram.floatingCount_two_cocycle`,
  `Semigroup.PartitionDiagram.floatingCount_one_left`,
  `Semigroup.PartitionDiagram.floatingCount_one_right`,
  `Semigroup.PartitionDiagram.floatingCount_eq_of_greenL_greenR`:
  2-cocycle identity, unit laws, and constancy on Green's $\mathcal{L}/\mathcal{R}$ pairs.
- `Semigroup.TwistedPartition`, `Semigroup.TwistedPartition.instMonoid`,
  `Semigroup.TwistedPartition.toPartitionHom`, `Semigroup.TwistedPartition.isIdempotentElem_iff`,
  `Semigroup.TwistedPartition.idemLift`, `Semigroup.TwistedPartition.isRegular`:
  the twisted partition monoid $\mathcal{P}_X^\Phi$, projection homomorphism, idempotent
  characterization, canonical lift $\bar{e} = (-\Phi(e, e), e)$, and regularity.
- `Semigroup.TwistedPartition.greenRLE_iff`, `Semigroup.TwistedPartition.greenLLE_iff`,
  `Semigroup.TwistedPartition.greenR_iff`, `Semigroup.TwistedPartition.greenL_iff`,
  `Semigroup.TwistedPartition.greenH_iff`, `Semigroup.TwistedPartition.greenD_iff`,
  `Semigroup.TwistedPartition.maximalSubgroupMulEquiv`:
  Green's relations pullback along `toPartitionHom` and maximal subgroup isomorphisms onto
  `Multiplicative ℤ × Equiv.Perm (Fin e.val.rank)`.
- `Semigroup.TwistedPartition.biorderEquiv`, `Semigroup.TwistedPartition.idempotentOrderIso`:
  biorder and Rees-order isomorphisms between `IdempotentPoset (PartitionDiagram X)` and
  `IdempotentPoset (TwistedPartition X)`.
- `Semigroup.TwistedPartition.exists_nontrivial_floating_witness_fin2`:
  `[Nontrivial]` non-vacuity witness on `Fin 2` (see `TwistedPartitionSurmorphism` for
  $\langle E(\mathcal{P}_n^\Phi)\rangle$ and surmorphisms).
-/

@[expose] public section

universe u

namespace Semigroup

/-! ### 1. Floating Components and the 2-Cocycle Identity -/

namespace PartitionDiagram

section FloatingCount

variable {X : Type u}

/-- A connected component `q : Quotient (prodGraphSetoid a b)` of the three-layer product graph
$\Gamma(a, b)$ is *floating* if it lies strictly inside the middle layer `{1} × X`, i.e. contains
no vertex from the top layer `{0} × X` or the bottom layer `{2} × X`. -/
def IsFloatingClass (a b : PartitionDiagram X) (q : Quotient (prodGraphSetoid a b)) : Prop :=
  (∃ x : X, Quotient.mk (prodGraphSetoid a b) (1, x) = q) ∧
    (∀ x : X, Quotient.mk (prodGraphSetoid a b) (0, x) ≠ q) ∧
    (∀ y : X, Quotient.mk (prodGraphSetoid a b) (2, y) ≠ q)

/-- Definitional unfolding of `PartitionDiagram.IsFloatingClass`. -/
lemma isFloatingClass_def (a b : PartitionDiagram X) (q : Quotient (prodGraphSetoid a b)) :
    IsFloatingClass a b q =
      ((∃ x : X, Quotient.mk (prodGraphSetoid a b) (1, x) = q) ∧
        (∀ x : X, Quotient.mk (prodGraphSetoid a b) (0, x) ≠ q) ∧
        (∀ y : X, Quotient.mk (prodGraphSetoid a b) (2, y) ≠ q)) := rfl

/-- Simp characterization of `PartitionDiagram.IsFloatingClass`. -/
@[simp, grind =] theorem isFloatingClass_iff {a b : PartitionDiagram X}
    {q : Quotient (prodGraphSetoid a b)} :
    IsFloatingClass a b q ↔
      (∃ x : X, Quotient.mk (prodGraphSetoid a b) (1, x) = q) ∧
        (∀ x : X, Quotient.mk (prodGraphSetoid a b) (0, x) ≠ q) ∧
        (∀ y : X, Quotient.mk (prodGraphSetoid a b) (2, y) ≠ q) := Iff.rfl

/-- Alternative characterization of floating classes: disjoint from the boundary layers `0` and
`2` (the middle-layer representative is then automatic). -/
theorem isFloatingClass_iff_forall_boundary {a b : PartitionDiagram X}
    {q : Quotient (prodGraphSetoid a b)} :
    IsFloatingClass a b q ↔
      ∀ w : X ⊕ X, Quotient.mk (prodGraphSetoid a b) (Sum.elim (0, ·) (2, ·) w) ≠ q := by
  refine ⟨fun ⟨_, h0, h2⟩ ↦ by rintro (x | y) <;> [exact h0 x; exact h2 y], fun h ↦ ?_⟩
  induction q using Quotient.inductionOn with | _ p =>
  rcases p with ⟨i, x⟩; fin_cases i
  · exact absurd rfl (h (Sum.inl x))
  · exact ⟨⟨x, rfl⟩, fun u ↦ h (Sum.inl u), fun v ↦ h (Sum.inr v)⟩
  · exact absurd rfl (h (Sum.inr x))

/-- The number $\Phi(a, b) \in \mathbb{N}$ of floating connected components of the three-layer
product graph $\Gamma(a, b)$. -/
noncomputable def floatingCount (a b : PartitionDiagram X) : ℕ :=
  Nat.card { q : Quotient (prodGraphSetoid a b) // IsFloatingClass a b q }

/-- Definitional unfolding of `PartitionDiagram.floatingCount`. -/
lemma floatingCount_def (a b : PartitionDiagram X) :
    floatingCount a b =
      Nat.card { q : Quotient (prodGraphSetoid a b) // IsFloatingClass a b q } := rfl

/-- Reversal symmetry of floating components:
`floatingCount (star b) (star a) = floatingCount a b`. -/
theorem floatingCount_star (a b : PartitionDiagram X) :
    floatingCount (star b) (star a) = floatingCount a b := by
  let rev : Fin 3 × X → Fin 3 × X := fun p ↦ (⟨2 - p.1.1, by omega⟩, p.2)
  have hrev_invol : ∀ p : Fin 3 × X, rev (rev p) = p := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  have h01 : ∀ w : X ⊕ X, rev (Sum.elim (0, ·) (1, ·) w) = Sum.elim (1, ·) (2, ·) w.swap := by
    rintro (x | x) <;> rfl
  have h12 : ∀ w : X ⊕ X, rev (Sum.elim (1, ·) (2, ·) w) = Sum.elim (0, ·) (1, ·) w.swap := by
    rintro (x | x) <;> rfl
  have hle : ∀ c d : PartitionDiagram X,
      prodGraphSetoid (star d) (star c) ≤ (prodGraphSetoid c d).comap rev := fun c d ↦ by
    rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · intro u v h; change (prodGraphSetoid c d) (rev _) (rev _); rw [h01 u, h01 v]
      exact (le_prodLower c d) h
    · intro u v h; change (prodGraphSetoid c d) (rev _) (rev _); rw [h12 u, h12 v]
      exact (le_prodUpper c d) h
  have h1 := hle a b
  have h2 : prodGraphSetoid a b ≤ (prodGraphSetoid (star b) (star a)).comap rev := by
    have h := hle (star b) (star a); rwa [star_star, star_star] at h
  let f : Quotient (prodGraphSetoid (star b) (star a)) → Quotient (prodGraphSetoid a b) :=
    Quotient.lift (fun p ↦ Quotient.mk _ (rev p)) fun _ _ hp ↦ Quotient.sound (h1 hp)
  let g : Quotient (prodGraphSetoid a b) → Quotient (prodGraphSetoid (star b) (star a)) :=
    Quotient.lift (fun p ↦ Quotient.mk _ (rev p)) fun _ _ hp ↦ Quotient.sound (h2 hp)
  have hfg : ∀ q, f (g q) = q := fun q ↦ by
    induction q using Quotient.inductionOn with | _ p => exact congrArg _ (hrev_invol p)
  have hgf : ∀ q, g (f q) = q := fun q ↦ by
    induction q using Quotient.inductionOn with | _ p => exact congrArg _ (hrev_invol p)
  have hf_flt : ∀ q, IsFloatingClass (star b) (star a) q → IsFloatingClass a b (f q) := by
    intro q hq; rw [isFloatingClass_iff_forall_boundary] at hq ⊢
    rintro (x | y) h
    · exact hq (Sum.inr x) ((congrArg g h).trans (hgf q))
    · exact hq (Sum.inl y) ((congrArg g h).trans (hgf q))
  have hg_flt : ∀ q, IsFloatingClass a b q → IsFloatingClass (star b) (star a) (g q) := by
    intro q hq; rw [isFloatingClass_iff_forall_boundary] at hq ⊢
    rintro (x | y) h
    · exact hq (Sum.inr x) ((congrArg f h).trans (hfg q))
    · exact hq (Sum.inl y) ((congrArg f h).trans (hfg q))
  exact Nat.card_congr
    { toFun := fun ⟨q, hq⟩ ↦ ⟨f q, hf_flt q hq⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨g q, hg_flt q hq⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (hgf q)
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (hfg q) }

/-- Left unit law for the floating-component count: `floatingCount 1 a = 0`. -/
@[simp] theorem floatingCount_one_left (a : PartitionDiagram X) : floatingCount 1 a = 0 := by
  rw [floatingCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨q, ⟨⟨x, hx⟩, h0, _⟩⟩ ↦ ?_⟩
  have hrel : prodGraphSetoid (1 : PartitionDiagram X) a (0, x) (1, x) :=
    (le_prodUpper (1 : PartitionDiagram X) a)
      (show (1 : PartitionDiagram X).Rel (Sum.inl x) (Sum.inr x) from rfl)
  exact h0 x ((Quotient.sound hrel).trans hx)

/-- Right unit law for the floating-component count: `floatingCount a 1 = 0`. -/
@[simp] theorem floatingCount_one_right (a : PartitionDiagram X) : floatingCount a 1 = 0 := by
  have h1 : star (1 : PartitionDiagram X) = 1 :=
    ext_rel_iff.mpr fun u v ↦ by rcases u with x | x <;> rcases v with y | y <;> simp
  rw [← floatingCount_star, h1, floatingCount_one_left]

private def twJ01 : X ⊕ X → Fin 4 × X := Sum.elim (0, ·) (1, ·)

private def twJ12 : X ⊕ X → Fin 4 × X := Sum.elim (1, ·) (2, ·)

private def twJ23 : X ⊕ X → Fin 4 × X := Sum.elim (2, ·) (3, ·)

private def twK012 : Fin 3 × X → Fin 4 × X := fun p ↦
  match p.1 with | 0 => (0, p.2) | 1 => (1, p.2) | 2 => (2, p.2)

private def twK023 : Fin 3 × X → Fin 4 × X := fun p ↦
  match p.1 with | 0 => (0, p.2) | 1 => (2, p.2) | 2 => (3, p.2)

private def twGraph4 (a b c : PartitionDiagram X) : Setoid (Fin 4 × X) :=
  a.toSetoid.map twJ01 ⊔ b.toSetoid.map twJ12 ⊔ c.toSetoid.map twJ23

private def twRev4 (p : Fin 4 × X) : Fin 4 × X := (⟨3 - p.1.1, by omega⟩, p.2)

private lemma tw_prod_map_k012 (a b : PartitionDiagram X) :
    (prodGraphSetoid a b).map twK012 = a.toSetoid.map twJ01 ⊔ b.toSetoid.map twJ12 := by
  rw [prodGraphSetoid_def, Setoid.gc_map_comap.l_sup, Setoid.map_map, Setoid.map_map]
  have h1 : twK012 ∘ Sum.elim (0, ·) (1, ·) = (twJ01 : X ⊕ X → Fin 4 × X) := by
    ext (x | x) <;> rfl
  have h2 : twK012 ∘ Sum.elim (1, ·) (2, ·) = (twJ12 : X ⊕ X → Fin 4 × X) := by
    ext (x | x) <;> rfl
  rw [h1, h2]

private lemma tw_graph4_rev_le (a b c : PartitionDiagram X) :
    twGraph4 (star c) (star b) (star a) ≤ (twGraph4 a b c).comap (twRev4 (X := X)) := by
  rw [twGraph4]; refine sup_le (sup_le ?_ ?_) ?_ <;>
    rw [Setoid.gc_map_comap.le_iff_le, ← Setoid.comap_comp] <;> intro u v h
  · exact (le_sup_right : c.toSetoid.map twJ23 ≤ twGraph4 a b c)
      (Relation.EqvGen.rel _ _ ⟨u.swap, v.swap, h, by cases u <;> rfl, by cases v <;> rfl⟩)
  · exact (le_trans le_sup_right le_sup_left : b.toSetoid.map twJ12 ≤ twGraph4 a b c)
      (Relation.EqvGen.rel _ _ ⟨u.swap, v.swap, h, by cases u <;> rfl, by cases v <;> rfl⟩)
  · exact (le_trans le_sup_left le_sup_left : a.toSetoid.map twJ01 ≤ twGraph4 a b c)
      (Relation.EqvGen.rel _ _ ⟨u.swap, v.swap, h, by cases u <;> rfl, by cases v <;> rfl⟩)

private lemma card_internal_graph4_eq_left [Finite X] (a b c : PartitionDiagram X) :
    Nat.card { q : Quotient (twGraph4 a b c) //
      (∀ x : X, Quotient.mk (twGraph4 a b c) (0, x) ≠ q) ∧
        (∀ y : X, Quotient.mk (twGraph4 a b c) (3, y) ≠ q) } =
      floatingCount a b + floatingCount (a * b) c := by
  classical
  let Q := prodGraphSetoid a b
  let P := prodGraphSetoid (a * b) c
  let G := twGraph4 a b c
  let φ : Fin 4 × X → Quotient P ⊕ Quotient Q := fun p ↦ match p.1 with
    | 0 => Sum.inl ⟦(0, p.2)⟧ | 2 => Sum.inl ⟦(1, p.2)⟧ | 3 => Sum.inl ⟦(2, p.2)⟧
    | 1 => if h : ∃ w : X ⊕ X, Q (1, p.2) (Sum.elim (0, ·) (2, ·) w) then
        Sum.inl ⟦Sum.elim (0, ·) (1, ·) (Classical.choose h)⟧ else Sum.inr ⟦(1, p.2)⟧
  have hQ_le_G : Q.map twK012 ≤ G := by rw [tw_prod_map_k012]; exact le_sup_left
  have hP_le_G : P.map twK023 ≤ G := by
    rw [Setoid.gc_map_comap.le_iff_le]; dsimp only [P]; rw [prodGraphSetoid_def]
    refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le] <;> intro w₁ w₂ hw
    · have hk : ∀ w : X ⊕ X, twK023 (Sum.elim (0, ·) (1, ·) w) =
          twK012 (Sum.elim (0, ·) (2, ·) w) := by rintro (x | x) <;> rfl
      change G (twK023 _) (twK023 _); rw [hk w₁, hk w₂]
      exact hQ_le_G (Relation.EqvGen.rel _ _ ⟨_, _, hw, rfl, rfl⟩)
    · have hk : ∀ w : X ⊕ X, twK023 (Sum.elim (1, ·) (2, ·) w) = twJ23 w := by
        rintro (x | x) <;> rfl
      change G (twK023 _) (twK023 _); rw [hk w₁, hk w₂]
      exact (le_sup_right : c.toSetoid.map twJ23 ≤ G)
        (Relation.EqvGen.rel _ _ ⟨w₁, w₂, hw, rfl, rfl⟩)
  have hG_ker : G ≤ Setoid.ker φ := by
    rw [show G = Q.map twK012 ⊔ c.toSetoid.map twJ23 by rw [tw_prod_map_k012]; rfl]
    refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · intro r₁ r₂ hr; change φ (twK012 r₁) = φ (twK012 r₂)
      have hval : ∀ r : Fin 3 × X, (∃ w : X ⊕ X, Q r (Sum.elim (0, ·) (2, ·) w)) →
          ∃ w : X ⊕ X, Q r (Sum.elim (0, ·) (2, ·) w) ∧
            φ (twK012 r) = Sum.inl ⟦Sum.elim (0, ·) (1, ·) w⟧ := by
        rintro ⟨⟨_ | _ | _ | i, hi⟩, x⟩ hw
        · exact ⟨Sum.inl x, Q.refl' _, rfl⟩
        · have hw' : ∃ w, Q (1, x) (Sum.elim (0, ·) (2, ·) w) := hw
          exact ⟨Classical.choose hw', Classical.choose_spec hw',
            dite_eq_left_of_eq_true (eq_true hw')⟩
        · exact ⟨Sum.inr x, Q.refl' _, rfl⟩
        · omega
      by_cases hw₁ : ∃ w : X ⊕ X, Q r₁ (Sum.elim (0, ·) (2, ·) w)
      · obtain ⟨w₁, hw₁_rel, hφ₁⟩ := hval r₁ hw₁
        obtain ⟨w₂, hw₂_rel, hφ₂⟩ := hval r₂ ⟨w₁, Q.trans' (Q.symm' hr) hw₁_rel⟩
        rw [hφ₁, hφ₂]; exact congrArg Sum.inl (Quotient.sound ((le_prodUpper (a * b) c)
          (Q.trans' (Q.symm' hw₁_rel) (Q.trans' hr hw₂_rel))))
      · have hw₂ : ¬ ∃ w : X ⊕ X, Q r₂ (Sum.elim (0, ·) (2, ·) w) :=
          fun ⟨w, hw⟩ ↦ hw₁ ⟨w, Q.trans' hr hw⟩
        have hnr : ∀ r : Fin 3 × X, (¬ ∃ w : X ⊕ X, Q r (Sum.elim (0, ·) (2, ·) w)) →
            φ (twK012 r) = Sum.inr ⟦r⟧ := by
          rintro ⟨⟨_ | _ | _ | i, hi⟩, x⟩ hn
          · exact False.elim (hn ⟨Sum.inl x, Q.refl' _⟩)
          · have hn' : ¬ ∃ w, Q (1, x) (Sum.elim (0, ·) (2, ·) w) := hn
            exact dite_eq_right_of_eq_false (eq_false hn')
          · exact False.elim (hn ⟨Sum.inr x, Q.refl' _⟩)
          · omega
        rw [hnr r₁ hw₁, hnr r₂ hw₂]; exact congrArg Sum.inr (Quotient.sound hr)
    · intro w₁ w₂ hw
      have hj : ∀ w : X ⊕ X, φ (twJ23 w) = Sum.inl ⟦Sum.elim (1, ·) (2, ·) w⟧ := by
        rintro (x | x) <;> rfl
      change φ (twJ23 w₁) = φ (twJ23 w₂); rw [hj w₁, hj w₂]
      exact congrArg Sum.inl (Quotient.sound ((le_prodLower (a * b) c) hw))
  let Φ : Quotient G → Quotient P ⊕ Quotient Q := Quotient.lift φ fun _ _ h ↦ hG_ker h
  let ψP : Quotient P → Quotient G := Quotient.lift (fun p ↦ Quotient.mk G (twK023 p)) fun _ _ h ↦
    Quotient.sound (hP_le_G (Relation.EqvGen.rel _ _ ⟨_, _, h, rfl, rfl⟩))
  let ψQ : Quotient Q → Quotient G := Quotient.lift (fun p ↦ Quotient.mk G (twK012 p)) fun _ _ h ↦
    Quotient.sound (hQ_le_G (Relation.EqvGen.rel _ _ ⟨_, _, h, rfl, rfl⟩))
  let IntG := { q : Quotient G //
    (∀ x : X, Quotient.mk G (0, x) ≠ q) ∧ (∀ y : X, Quotient.mk G (3, y) ≠ q) }
  let FltP := { q : Quotient P // IsFloatingClass (a * b) c q }
  let FltQ := { q : Quotient Q // IsFloatingClass a b q }
  have hΦ_ψP : ∀ qp : Quotient P, Φ (ψP qp) = Sum.inl qp := fun qp ↦ by
    induction qp using Quotient.inductionOn with | _ p => rcases p with ⟨i, x⟩; fin_cases i <;> rfl
  have hΦ_ψQ : ∀ qq : FltQ, Φ (ψQ qq.1) = Sum.inr qq.1 := fun ⟨qq, hqq⟩ ↦ by
    obtain ⟨⟨x, hx⟩, _, _⟩ := isFloatingClass_iff.mp hqq
    have hnot : ¬ ∃ w : X ⊕ X, Q (1, x) (Sum.elim (0, ·) (2, ·) w) := fun ⟨w, hw⟩ ↦
      isFloatingClass_iff_forall_boundary.mp hqq w ((Quotient.sound (Q.symm' hw)).trans hx)
    have h1 : Φ (ψQ (Quotient.mk Q (1, x))) = Sum.inr (Quotient.mk Q (1, x)) := by
      change (if h : ∃ w, Q (1, x) _ then _ else Sum.inr ⟦(1, x)⟧) = Sum.inr ⟦(1, x)⟧
      exact dite_eq_right_of_eq_false (eq_false hnot)
    rwa [hx] at h1
  have hΦ_inj : Function.Injective Φ := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | _ p₁ =>
    induction q₂ using Quotient.inductionOn with | _ p₂ =>
    change φ p₁ = φ p₂ at hq
    have hrep : ∀ p : Fin 4 × X, (∃ r : Fin 3 × X, φ p = Sum.inl ⟦r⟧ ∧ G p (twK023 r)) ∨
        (∃ r : Fin 3 × X, φ p = Sum.inr ⟦r⟧ ∧ G p (twK012 r)) := by
      rintro ⟨i, x⟩; fin_cases i
      · exact Or.inl ⟨(0, x), rfl, G.refl' _⟩
      · by_cases hw : ∃ w : X ⊕ X, Q (1, x) (Sum.elim (0, ·) (2, ·) w)
        · refine Or.inl ⟨Sum.elim (0, ·) (1, ·) (Classical.choose hw), ?_, ?_⟩
          · change (if h : ∃ w, Q (1, x) _ then _ else _) = _; simp only [hw, ↓reduceDIte]
          · have hk : twK023 (Sum.elim (0, ·) (1, ·) (Classical.choose hw)) =
                twK012 (Sum.elim (0, ·) (2, ·) (Classical.choose hw)) := by
              cases Classical.choose hw <;> rfl
            rw [hk]
            exact hQ_le_G (Relation.EqvGen.rel _ _ ⟨_, _, Classical.choose_spec hw, rfl, rfl⟩)
        · refine Or.inr ⟨(1, x), ?_, G.refl' _⟩
          change (if h : ∃ w, Q (1, x) _ then _ else _) = _; simp only [hw, ↓reduceDIte]
      · exact Or.inl ⟨(1, x), rfl, G.refl' _⟩
      · exact Or.inl ⟨(2, x), rfl, G.refl' _⟩
    rcases hrep p₁ with ⟨r₁, h1, hg1⟩ | ⟨r₁, h1, hg1⟩ <;>
      rcases hrep p₂ with ⟨r₂, h2, hg2⟩ | ⟨r₂, h2, hg2⟩ <;> rw [h1, h2] at hq
    · exact Quotient.sound (G.trans' hg1 (G.trans' (hP_le_G (Relation.EqvGen.rel _ _
        ⟨r₁, r₂, Quotient.exact (Sum.inl.inj hq), rfl, rfl⟩)) (G.symm' hg2)))
    · cases hq
    · cases hq
    · exact Quotient.sound (G.trans' hg1 (G.trans' (hQ_le_G (Relation.EqvGen.rel _ _
        ⟨r₁, r₂, Quotient.exact (Sum.inr.inj hq), rfl, rfl⟩)) (G.symm' hg2)))
  have hΦ_mem : ∀ q : IntG,
      (∃ qp : FltP, Φ q.1 = Sum.inl qp.1) ∨ (∃ qq : FltQ, Φ q.1 = Sum.inr qq.1) := by
    rintro ⟨q, h0, h3⟩; cases hq : Φ q with
    | inl qp =>
      refine Or.inl ⟨⟨qp, isFloatingClass_iff_forall_boundary.mpr ?_⟩, rfl⟩
      rintro (x | y) hxy
      · exact h0 x (hΦ_inj
          ((hΦ_ψP (Quotient.mk P (0, x))).trans (congrArg Sum.inl hxy) |>.trans hq.symm))
      · exact h3 y (hΦ_inj
          ((hΦ_ψP (Quotient.mk P (2, y))).trans (congrArg Sum.inl hxy) |>.trans hq.symm))
    | inr qq =>
      refine Or.inr ⟨⟨qq, isFloatingClass_iff_forall_boundary.mpr ?_⟩, rfl⟩
      induction q using Quotient.inductionOn with | _ p =>
      change φ p = Sum.inr qq at hq; rcases p with ⟨i, z⟩; fin_cases i
      · cases hq
      · by_cases hw : ∃ w : X ⊕ X, Q (1, z) (Sum.elim (0, ·) (2, ·) w)
        · change (if h : ∃ w, Q (1, z) _ then _ else _) = Sum.inr qq at hq
          simp only [hw, ↓reduceDIte] at hq; cases hq
        · change (if h : ∃ w, Q (1, z) _ then _ else _) = Sum.inr qq at hq
          simp only [hw, ↓reduceDIte, Sum.inr.injEq] at hq
          exact fun w hrel ↦ hw ⟨w, Q.symm' (Quotient.exact (hrel.trans hq.symm))⟩
      · cases hq
      · cases hq
  have hψP_mem : ∀ qp : FltP,
      (∀ x : X, Quotient.mk G (0, x) ≠ ψP qp.1) ∧ (∀ y : X, Quotient.mk G (3, y) ≠ ψP qp.1) :=
    fun ⟨qp, hqp⟩ ↦ ⟨fun x hx ↦ (isFloatingClass_iff.mp hqp).2.1 x
        (Sum.inl.inj (by have := congrArg Φ hx; rwa [hΦ_ψP] at this)),
      fun y hy ↦ (isFloatingClass_iff.mp hqp).2.2 y
        (Sum.inl.inj (by have := congrArg Φ hy; rwa [hΦ_ψP] at this))⟩
  have hψQ_mem : ∀ qq : FltQ,
      (∀ x : X, Quotient.mk G (0, x) ≠ ψQ qq.1) ∧ (∀ y : X, Quotient.mk G (3, y) ≠ ψQ qq.1) :=
    fun ⟨qq, hqq⟩ ↦
      ⟨fun x hx ↦ (by have := congrArg Φ hx; rw [hΦ_ψQ ⟨qq, hqq⟩] at this; cases this),
       fun y hy ↦ (by have := congrArg Φ hy; rw [hΦ_ψQ ⟨qq, hqq⟩] at this; cases this)⟩
  let e : FltQ ⊕ FltP ≃ IntG :=
    { toFun := Sum.elim (fun qq ↦ ⟨ψQ qq.1, hψQ_mem qq⟩) (fun qp ↦ ⟨ψP qp.1, hψP_mem qp⟩)
      invFun := fun q ↦ if h : ∃ qq : FltQ, Φ q.1 = Sum.inr qq.1 then Sum.inl (Classical.choose h)
        else Sum.inr (Classical.choose ((hΦ_mem q).resolve_right h))
      left_inv := by
        rintro (qq | qp)
        · have hex : ∃ qq' : FltQ, Φ (ψQ qq.1) = Sum.inr qq'.1 := ⟨qq, hΦ_ψQ qq⟩
          change (if h : ∃ qq' : FltQ, Φ (ψQ qq.1) = Sum.inr qq'.1 then
            Sum.inl (Classical.choose h) else _) = Sum.inl qq
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          exact congrArg Sum.inl (Subtype.ext (Sum.inr.inj
            ((Classical.choose_spec hex).symm.trans (hΦ_ψQ qq))))
        · have hno : ¬ ∃ qq' : FltQ, Φ (ψP qp.1) = Sum.inr qq'.1 := by
            rintro ⟨qq', hqq'⟩; rw [hΦ_ψP] at hqq'; cases hqq'
          change (if h : ∃ qq' : FltQ, Φ (ψP qp.1) = Sum.inr qq'.1 then _ else
            Sum.inr (Classical.choose ((hΦ_mem ⟨ψP qp.1, hψP_mem qp⟩).resolve_right h))) =
            Sum.inr qp
          rw [dite_eq_right_of_eq_false (eq_false hno)]
          have hspec := Classical.choose_spec ((hΦ_mem ⟨ψP qp.1, hψP_mem qp⟩).resolve_right hno)
          exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj (hspec.symm.trans (hΦ_ψP qp.1))))
      right_inv := fun q ↦ by
        by_cases h : ∃ qq : FltQ, Φ q.1 = Sum.inr qq.1
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext (hΦ_inj ((hΦ_ψQ _).trans (Classical.choose_spec h).symm))
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext (hΦ_inj
            ((hΦ_ψP _).trans (Classical.choose_spec ((hΦ_mem q).resolve_right h)).symm)) }
  rw [← Nat.card_congr e, Nat.card_sum, floatingCount_def, floatingCount_def]

/-- The 2-cocycle identity for `floatingCount`:
`floatingCount a b + floatingCount (a * b) c = floatingCount b c + floatingCount a (b * c)`. -/
theorem floatingCount_two_cocycle [Finite X] (a b c : PartitionDiagram X) :
    floatingCount a b + floatingCount (a * b) c =
      floatingCount b c + floatingCount a (b * c) := by
  have hL := card_internal_graph4_eq_left a b c
  have hR := card_internal_graph4_eq_left (star c) (star b) (star a)
  rw [← star_mul_eq b c, floatingCount_star, floatingCount_star] at hR
  rw [← hL, ← hR]
  have hrev_invol : ∀ p : Fin 4 × X, twRev4 (twRev4 p) = p := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  have h1 := tw_graph4_rev_le a b c
  have h2 : twGraph4 a b c ≤ (twGraph4 (star c) (star b) (star a)).comap (twRev4 (X := X)) := by
    have h := tw_graph4_rev_le (star c) (star b) (star a)
    rwa [star_star, star_star, star_star] at h
  let f : Quotient (twGraph4 a b c) → Quotient (twGraph4 (star c) (star b) (star a)) :=
    Quotient.lift (fun p ↦ Quotient.mk _ (twRev4 p)) fun _ _ hp ↦ Quotient.sound (h2 hp)
  let g : Quotient (twGraph4 (star c) (star b) (star a)) → Quotient (twGraph4 a b c) :=
    Quotient.lift (fun p ↦ Quotient.mk _ (twRev4 p)) fun _ _ hp ↦ Quotient.sound (h1 hp)
  have hfg : ∀ q, f (g q) = q := fun q ↦ by
    induction q using Quotient.inductionOn with | _ p => exact congrArg _ (hrev_invol p)
  have hgf : ∀ q, g (f q) = q := fun q ↦ by
    induction q using Quotient.inductionOn with | _ p => exact congrArg _ (hrev_invol p)
  exact Nat.card_congr
    { toFun := fun ⟨q, h0, h3⟩ ↦ ⟨f q,
        fun x hx ↦ h3 x (by have := congrArg g hx; rwa [hgf] at this),
        fun y hy ↦ h0 y (by have := congrArg g hy; rwa [hgf] at this)⟩
      invFun := fun ⟨q, h0, h3⟩ ↦ ⟨g q,
        fun x hx ↦ h3 x (by have := congrArg f hx; rwa [hfg] at this),
        fun y hy ↦ h0 y (by have := congrArg f hy; rwa [hfg] at this)⟩
      left_inv := fun ⟨q, _, _⟩ ↦ Subtype.ext (hgf q)
      right_inv := fun ⟨q, _, _⟩ ↦ Subtype.ext (hfg q) }

/-- The set of middle-layer vertices whose `(a.coker ⊔ b.ker)`-class avoids `a.codom` and
`b.dom`. -/
def middleFloatSet (a b : PartitionDiagram X) : Set X :=
  { x : X | ∀ y : X, (a.coker ⊔ b.ker) x y → y ∉ a.codom ∧ y ∉ b.dom }

lemma middleFloatSet_def (a b : PartitionDiagram X) :
    middleFloatSet a b =
      { x : X | ∀ y : X, (a.coker ⊔ b.ker) x y → y ∉ a.codom ∧ y ∉ b.dom } := rfl

@[simp, grind =] theorem mem_middleFloatSet_iff {a b : PartitionDiagram X} {x : X} :
    x ∈ middleFloatSet a b ↔
      ∀ y : X, (a.coker ⊔ b.ker) x y → y ∉ a.codom ∧ y ∉ b.dom := Iff.rfl

/-- Equivalence between middle-layer floating classes
`Quotient ((a.coker ⊔ b.ker).comap Subtype.val)` and floating components of `prodGraphSetoid a b`.
-/
noncomputable def middleFloatEquiv (a b : PartitionDiagram X) :
    Quotient ((a.coker ⊔ b.ker).comap (Subtype.val : middleFloatSet a b → X)) ≃
      { q : Quotient (prodGraphSetoid a b) // IsFloatingClass a b q } := by
  classical
  let S := a.coker ⊔ b.ker
  let U := middleFloatSet a b
  let P := prodGraphSetoid a b
  have hS_le : S ≤ P.comap (1, ·) :=
    sup_le (fun _ _ h ↦ (le_prodUpper a b) h) (fun _ _ h ↦ (le_prodLower a b) h)
  let φ : Fin 3 × X → Option (Quotient S) := fun p ↦ match p.1 with
    | 1 => if p.2 ∈ U then some (Quotient.mk S p.2) else none
    | _ => none
  have hU_closed : ∀ {x y : X}, S x y → (x ∈ U ↔ y ∈ U) := fun {x y} hxy ↦
    ⟨fun hx z hzy ↦ hx z (S.trans' hxy hzy), fun hy z hzx ↦ hy z (S.trans' (S.symm' hxy) hzx)⟩
  have hstep : ∀ u v : X, S u v → φ (1, u) = φ (1, v) := fun u v hS ↦ by
    by_cases hu : u ∈ U
    · have hv : v ∈ U := (hU_closed hS).mp hu
      simp only [φ, hu, hv, ↓reduceIte]; exact congrArg some (Quotient.sound hS)
    · have hv : v ∉ U := fun hv ↦ hu ((hU_closed hS).mpr hv)
      simp only [φ, hu, hv, ↓reduceIte]
  have hP_ker : P ≤ Setoid.ker φ := by
    dsimp only [P]; rw [prodGraphSetoid_def]
    refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le] <;> rintro (u | u) (v | v) h
    · rfl
    · have hv : v ∉ U := fun hv ↦ (hv v (S.refl' v)).1 ⟨u, h⟩
      change none = φ (1, v); simp only [φ, hv, ↓reduceIte]
    · have hu : u ∉ U := fun hu ↦ (hu u (S.refl' u)).1 ⟨v, a.rel_symm h⟩
      change φ (1, u) = none; simp only [φ, hu, ↓reduceIte]
    · exact hstep u v ((le_sup_left : a.coker ≤ S) h)
    · exact hstep u v ((le_sup_right : b.ker ≤ S) h)
    · have hu : u ∉ U := fun hu ↦ (hu u (S.refl' u)).2 ⟨v, h⟩
      change φ (1, u) = none; simp only [φ, hu, ↓reduceIte]
    · have hv : v ∉ U := fun hv ↦ (hv v (S.refl' v)).2 ⟨u, b.rel_symm h⟩
      change none = φ (1, v); simp only [φ, hv, ↓reduceIte]
    · rfl
  have h_flt_of_mem : ∀ x ∈ U, IsFloatingClass a b (Quotient.mk P (1, x)) := fun x hx ↦
    ⟨⟨x, rfl⟩,
      fun u hu ↦ (by
        have h : none = (if x ∈ U then some (Quotient.mk S x) else none) :=
          hP_ker (Quotient.exact hu)
        simp only [hx, ↓reduceIte] at h; cases h),
      fun v hv ↦ (by
        have h : none = (if x ∈ U then some (Quotient.mk S x) else none) :=
          hP_ker (Quotient.exact hv)
        simp only [hx, ↓reduceIte] at h; cases h)⟩
  have h_mem_of_flt : ∀ x : X, IsFloatingClass a b (Quotient.mk P (1, x)) → x ∈ U :=
    fun x hflt y hxy ↦
      ⟨fun ⟨u, hu⟩ ↦ hflt.2.1 u
        (Quotient.sound (P.trans' ((le_prodUpper a b) hu) (P.symm' (hS_le hxy)))),
       fun ⟨v, hv⟩ ↦ hflt.2.2 v
        (Quotient.sound (P.trans' (P.symm' ((le_prodLower a b) hv)) (P.symm' (hS_le hxy))))⟩
  let toF : Quotient (S.comap (Subtype.val : U → X)) →
      { q : Quotient P // IsFloatingClass a b q } :=
    Quotient.lift (fun x : U ↦ ⟨Quotient.mk P (1, x.1), h_flt_of_mem x.1 x.2⟩)
      fun _ _ h ↦ Subtype.ext (Quotient.sound (hS_le h))
  refine Equiv.ofBijective toF ⟨fun q₁ q₂ h ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn with | _ x₁ =>
    induction q₂ using Quotient.inductionOn with | _ x₂ =>
    have hφ : (if x₁.1 ∈ U then some (Quotient.mk S x₁.1) else none) =
        (if x₂.1 ∈ U then some (Quotient.mk S x₂.1) else none) :=
      hP_ker (Quotient.exact (congrArg Subtype.val h))
    have hx₁ : x₁.1 ∈ U := x₁.2
    have hx₂ : x₂.1 ∈ U := x₂.2
    simp only [hx₁, hx₂, ↓reduceIte] at hφ
    exact Quotient.sound (@Quotient.exact _ S _ _ (Option.some.inj hφ))
  · obtain ⟨x, hx⟩ := hq.1
    exact ⟨Quotient.mk _ ⟨x, h_mem_of_flt x (hx.symm ▸ hq)⟩, Subtype.ext hx⟩

private lemma natCard_quotient_set_congr' {s t : Set X} {r₁ r₂ : Setoid X}
    (hs : s = t) (hr : r₁ = r₂) :
    Nat.card (Quotient (r₁.comap (Subtype.val : s → X))) =
      Nat.card (Quotient (r₂.comap (Subtype.val : t → X))) := by subst hs; subst hr; rfl

/-- `floatingCount a b` depends only on `(a.codom, a.coker)` and `(b.dom, b.ker)`. -/
theorem floatingCount_congr_params {a₁ a₂ b₁ b₂ : PartitionDiagram X}
    (hcod : a₁.codom = a₂.codom) (hcok : a₁.coker = a₂.coker)
    (hdom : b₁.dom = b₂.dom) (hker : b₁.ker = b₂.ker) :
    floatingCount a₁ b₁ = floatingCount a₂ b₂ := by
  rw [floatingCount_def, floatingCount_def,
    ← Nat.card_congr (middleFloatEquiv a₁ b₁), ← Nat.card_congr (middleFloatEquiv a₂ b₂)]
  have hS : a₁.coker ⊔ b₁.ker = a₂.coker ⊔ b₂.ker := by rw [hcok, hker]
  have hU : middleFloatSet a₁ b₁ = middleFloatSet a₂ b₂ := by
    ext x; simp only [mem_middleFloatSet_iff, hcod, hdom]; rw [hS]
  exact natCard_quotient_set_congr' hU hS

/-- If `GreenL g e` and `GreenR h e`, then `floatingCount g h = floatingCount e e`. -/
theorem floatingCount_eq_of_greenL_greenR {e g h : PartitionDiagram X}
    (hg : GreenL g e) (hh : GreenR h e) :
    floatingCount g h = floatingCount e e := by
  obtain ⟨hcod, hcok⟩ := greenL_iff.mp hg; obtain ⟨hdom, hker⟩ := greenR_iff.mp hh
  exact floatingCount_congr_params hcod hcok hdom hker

end FloatingCount

end PartitionDiagram

/-! ### 2. The Twisted Partition Monoid $\mathcal{P}_X^\Phi$ -/

/-- The $\mathbb{Z}$-twisted partition monoid $\mathcal{P}_X^\Phi$ on a type `X`, with underlying
set `ℤ × PartitionDiagram X` and multiplication
`(i, a) * (j, b) = (i + j + floatingCount a b, a * b)`. -/
@[ext]
structure TwistedPartition (X : Type u) where
  /-- The integer twist coordinate. -/
  twist : ℤ
  /-- The underlying partition diagram. -/
  diagram : PartitionDiagram X

namespace TwistedPartition

section Basic

variable {X : Type u}

/-- Multiplication on `TwistedPartition X`:
`(i, a) * (j, b) = (i + j + floatingCount a b, a * b)`. -/
noncomputable instance instMul : Mul (TwistedPartition X) where
  mul x y := ⟨x.twist + y.twist + (PartitionDiagram.floatingCount x.diagram y.diagram : ℤ),
    x.diagram * y.diagram⟩

/-- Identity element `(0, 1)` of `TwistedPartition X`. -/
instance instOne : One (TwistedPartition X) where
  one := ⟨0, 1⟩

@[simp, grind =] theorem mul_twist (x y : TwistedPartition X) :
    (x * y).twist =
      x.twist + y.twist + (PartitionDiagram.floatingCount x.diagram y.diagram : ℤ) := rfl

@[simp, grind =] theorem mul_diagram (x y : TwistedPartition X) :
    (x * y).diagram = x.diagram * y.diagram := rfl

@[simp, grind =] theorem one_twist : (1 : TwistedPartition X).twist = 0 := rfl

@[simp, grind =] theorem one_diagram : (1 : TwistedPartition X).diagram = 1 := rfl

/-- Monoid structure on `TwistedPartition X` for finite `X`, using the 2-cocycle identity for
`floatingCount`. -/
noncomputable instance instMonoid [Finite X] : Monoid (TwistedPartition X) where
  mul_assoc x y z := by
    apply TwistedPartition.ext
    · simp only [mul_twist, mul_diagram]
      have hcoc := PartitionDiagram.floatingCount_two_cocycle x.diagram y.diagram z.diagram
      have hcocZ : (PartitionDiagram.floatingCount x.diagram y.diagram : ℤ) +
          (PartitionDiagram.floatingCount (x.diagram * y.diagram) z.diagram : ℤ) =
          (PartitionDiagram.floatingCount y.diagram z.diagram : ℤ) +
          (PartitionDiagram.floatingCount x.diagram (y.diagram * z.diagram) : ℤ) := by
        exact_mod_cast hcoc
      omega
    · exact mul_assoc x.diagram y.diagram z.diagram
  one_mul x := TwistedPartition.ext
    (by simp only [mul_twist, one_twist, one_diagram, PartitionDiagram.floatingCount_one_left,
      Nat.cast_zero, zero_add, add_zero])
    (one_mul x.diagram)
  mul_one x := TwistedPartition.ext
    (by simp only [mul_twist, one_twist, one_diagram, PartitionDiagram.floatingCount_one_right,
      Nat.cast_zero, add_zero])
    (mul_one x.diagram)

/-- The canonical projection monoid homomorphism `TwistedPartition X →* PartitionDiagram X`. -/
noncomputable def toPartitionHom [Finite X] : TwistedPartition X →* PartitionDiagram X where
  toFun := TwistedPartition.diagram
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem toPartitionHom_apply [Finite X] (x : TwistedPartition X) :
    toPartitionHom x = x.diagram := rfl

theorem toPartitionHom_surjective [Finite X] : Function.Surjective (toPartitionHom (X := X)) :=
  fun a ↦ ⟨⟨0, a⟩, rfl⟩

/-- Characterization of idempotents in `TwistedPartition X`: `x` is idempotent iff
`x.diagram` is idempotent and `x.twist = -(floatingCount x.diagram x.diagram)`. -/
@[simp, grind =] theorem isIdempotentElem_iff (x : TwistedPartition X) :
    IsIdempotentElem x ↔
      IsIdempotentElem x.diagram ∧
        x.twist = -(PartitionDiagram.floatingCount x.diagram x.diagram : ℤ) := by
  constructor
  · intro hx
    have ht : x.twist + x.twist + (PartitionDiagram.floatingCount x.diagram x.diagram : ℤ) =
        x.twist := congrArg TwistedPartition.twist hx
    have hd : x.diagram * x.diagram = x.diagram := congrArg TwistedPartition.diagram hx
    exact ⟨hd, by omega⟩
  · rintro ⟨hd, ht⟩
    apply TwistedPartition.ext
    · simp only [mul_twist]; omega
    · exact hd

/-- Canonical lift of an idempotent `e : IdempotentPoset (PartitionDiagram X)` to
`IdempotentPoset (TwistedPartition X)`: `idemLift e = (-floatingCount e e, e)`. -/
noncomputable def idemLift [Finite X] (e : IdempotentPoset (PartitionDiagram X)) :
    IdempotentPoset (TwistedPartition X) :=
  ⟨⟨-(PartitionDiagram.floatingCount e.val e.val : ℤ), e.val⟩,
    (isIdempotentElem_iff _).mpr ⟨e.isIdempotent, rfl⟩⟩

lemma idemLift_def [Finite X] (e : IdempotentPoset (PartitionDiagram X)) :
    idemLift e = ⟨⟨-(PartitionDiagram.floatingCount e.val e.val : ℤ), e.val⟩,
      (isIdempotentElem_iff _).mpr ⟨e.isIdempotent, rfl⟩⟩ := rfl

@[simp, grind =] theorem idemLift_val_twist [Finite X]
    (e : IdempotentPoset (PartitionDiagram X)) :
    (idemLift e).val.twist = -(PartitionDiagram.floatingCount e.val e.val : ℤ) := rfl

@[simp, grind =] theorem idemLift_val_diagram [Finite X]
    (e : IdempotentPoset (PartitionDiagram X)) :
    (idemLift e).val.diagram = e.val := rfl

/-- Regularity of `TwistedPartition X`: every element `(i, a)` has inner inverse
`(-i - Φ(a, a*) - Φ(a*a*, a), a*)`. -/
theorem isRegular [Finite X] : Semigroup.IsRegular (TwistedPartition X) := by
  intro x
  let a := x.diagram
  let j : ℤ := -x.twist - (PartitionDiagram.floatingCount a (star a) : ℤ) -
    (PartitionDiagram.floatingCount (a * star a) a : ℤ)
  refine ⟨⟨j, star a⟩, isInnerInverse_iff.mpr (TwistedPartition.ext ?_ ?_)⟩
  · simp only [mul_twist, mul_diagram, j, a]; omega
  · exact PartitionDiagram.mul_star_mul_self_eq a

end Basic

/-! ### 3. Green's Relations Pullback, Maximal Subgroups, and Biorder Isomorphism -/

section GreenAndBiorder

variable {X : Type u} [Finite X]

/-- Green's $\le_{\mathcal{R}}$ relation on `TwistedPartition X` pulls back along `diagram`. -/
@[grind =] theorem greenRLE_iff {x y : TwistedPartition X} :
    GreenRLE x y ↔ GreenRLE x.diagram y.diagram := by
  refine ⟨fun h ↦ h.map toPartitionHom.toMulHom, fun h ↦ ?_⟩
  rw [greenRLE_monoid_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨x.twist - y.twist - (PartitionDiagram.floatingCount y.diagram c : ℤ), c⟩,
    TwistedPartition.ext ?_ hc⟩
  simp only [mul_twist]; omega

/-- Green's $\le_{\mathcal{L}}$ relation on `TwistedPartition X` pulls back along `diagram`. -/
@[grind =] theorem greenLLE_iff {x y : TwistedPartition X} :
    GreenLLE x y ↔ GreenLLE x.diagram y.diagram := by
  refine ⟨fun h ↦ h.map toPartitionHom.toMulHom, fun h ↦ ?_⟩
  rw [greenLLE_monoid_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨x.twist - y.twist - (PartitionDiagram.floatingCount c y.diagram : ℤ), c⟩,
    TwistedPartition.ext ?_ hc⟩
  simp only [mul_twist]; omega

/-- Green's $\mathcal{R}$-relation on `TwistedPartition X` pulls back along `diagram`. -/
@[grind =] theorem greenR_iff {x y : TwistedPartition X} :
    GreenR x y ↔ GreenR x.diagram y.diagram :=
  and_congr greenRLE_iff greenRLE_iff

/-- Green's $\mathcal{L}$-relation on `TwistedPartition X` pulls back along `diagram`. -/
@[grind =] theorem greenL_iff {x y : TwistedPartition X} :
    GreenL x y ↔ GreenL x.diagram y.diagram :=
  and_congr greenLLE_iff greenLLE_iff

/-- Green's $\mathcal{H}$-relation on `TwistedPartition X` pulls back along `diagram`. -/
@[grind =] theorem greenH_iff {x y : TwistedPartition X} :
    GreenH x y ↔ GreenH x.diagram y.diagram :=
  and_congr greenL_iff greenR_iff

/-- Green's $\mathcal{D}$-relation on `TwistedPartition X` pulls back along `diagram`. -/
@[grind =] theorem greenD_iff {x y : TwistedPartition X} :
    GreenD x y ↔ GreenD x.diagram y.diagram := by
  refine ⟨fun h ↦ h.map toPartitionHom.toMulHom, fun ⟨c, hac, hcb⟩ ↦ ?_⟩
  exact ⟨⟨0, c⟩, greenL_iff.mpr hac, greenR_iff.mpr hcb⟩

/-- Group isomorphism `IdempotentPoset.MaximalSubgroup (idemLift e) ≃*
Multiplicative ℤ × IdempotentPoset.MaximalSubgroup e`. -/
noncomputable def maximalSubgroupMulEquivProd (e : IdempotentPoset (PartitionDiagram X)) :
    IdempotentPoset.MaximalSubgroup (idemLift e) ≃*
      Multiplicative ℤ × IdempotentPoset.MaximalSubgroup e where
  toFun x :=
    (Multiplicative.ofAdd (x.val.twist + (PartitionDiagram.floatingCount e.val e.val : ℤ)),
      ⟨x.val.diagram, greenH_iff.mp x.mem⟩)
  invFun p :=
    ⟨⟨Multiplicative.toAdd p.1 - (PartitionDiagram.floatingCount e.val e.val : ℤ), p.2.val⟩,
      greenH_iff.mpr p.2.mem⟩
  left_inv x := IdempotentPoset.MaximalSubgroup.ext (TwistedPartition.ext (by simp) rfl)
  right_inv p := Prod.ext (by simp) (IdempotentPoset.MaximalSubgroup.ext rfl)
  map_mul' x y := by
    apply Prod.ext
    · change Multiplicative.ofAdd
        (x.val.twist + y.val.twist +
          (PartitionDiagram.floatingCount x.val.diagram y.val.diagram : ℤ) +
          (PartitionDiagram.floatingCount e.val e.val : ℤ)) =
        Multiplicative.ofAdd (x.val.twist + (PartitionDiagram.floatingCount e.val e.val : ℤ)) *
        Multiplicative.ofAdd (y.val.twist + (PartitionDiagram.floatingCount e.val e.val : ℤ))
      rw [← ofAdd_add]
      have hflt : PartitionDiagram.floatingCount x.val.diagram y.val.diagram =
          PartitionDiagram.floatingCount e.val e.val :=
        PartitionDiagram.floatingCount_eq_of_greenL_greenR
          (greenH_iff.mp x.mem).greenL (greenH_iff.mp y.mem).greenR
      rw [hflt]; congr 1; omega
    · exact IdempotentPoset.MaximalSubgroup.ext rfl

@[simp, grind =] theorem maximalSubgroupMulEquivProd_apply_fst
    (e : IdempotentPoset (PartitionDiagram X))
    (x : IdempotentPoset.MaximalSubgroup (idemLift e)) :
    (maximalSubgroupMulEquivProd e x).1 =
      Multiplicative.ofAdd (x.val.twist + (PartitionDiagram.floatingCount e.val e.val : ℤ)) := rfl

@[simp, grind =] theorem maximalSubgroupMulEquivProd_apply_snd
    (e : IdempotentPoset (PartitionDiagram X))
    (x : IdempotentPoset.MaximalSubgroup (idemLift e)) :
    ((maximalSubgroupMulEquivProd e x).2).val = x.val.diagram := rfl

private lemma floatingCount_mul_of_mul_eq_left {e f : PartitionDiagram X}
    (hf : IsIdempotentElem f) (h : e * f = e) :
    PartitionDiagram.floatingCount e f = PartitionDiagram.floatingCount f f := by
  have hcoc := PartitionDiagram.floatingCount_two_cocycle e f f
  rw [h, hf.eq] at hcoc; omega

private lemma floatingCount_mul_of_mul_eq_right {e f : PartitionDiagram X}
    (he : IsIdempotentElem e) (h : e * f = f) :
    PartitionDiagram.floatingCount e f = PartitionDiagram.floatingCount e e := by
  have hcoc := PartitionDiagram.floatingCount_two_cocycle e e f
  rw [he.eq, h] at hcoc; omega

/-- On any basic pair `(e, f)` of idempotents in `PartitionDiagram X`, the canonical lift
satisfies `idemLift e * idemLift f = idemLift (e * f)`. -/
theorem idemLift_mul_of_isBasicPair {e f : IdempotentPoset (PartitionDiagram X)}
    (h : IsBasicPair e f) :
    (idemLift e).val * (idemLift f).val =
      (idemLift ⟨e.val * f.val, h.isIdempotentElem_mul⟩).val := by
  refine TwistedPartition.ext ?_ rfl
  simp only [mul_twist, idemLift_val_twist, idemLift_val_diagram]
  suffices hnat : PartitionDiagram.floatingCount e.val f.val +
      PartitionDiagram.floatingCount (e.val * f.val) (e.val * f.val) =
      PartitionDiagram.floatingCount e.val e.val +
      PartitionDiagram.floatingCount f.val f.val by omega
  rcases h with hL | hR | hL | hR
  · have hm : e.val * f.val = e.val := hL.mul_eq_left
    have h1 := floatingCount_mul_of_mul_eq_left f.isIdempotent hm
    rw [hm, h1, Nat.add_comm]
  · have hm : f.val * e.val = e.val := hR.mul_eq_right
    have h1 := floatingCount_mul_of_mul_eq_right f.isIdempotent hm
    have h2 : PartitionDiagram.floatingCount (e.val * f.val) e.val =
        PartitionDiagram.floatingCount (e.val * f.val) (e.val * f.val) := by
      have hcoc := PartitionDiagram.floatingCount_two_cocycle (e.val * f.val) e.val f.val
      have hfe : e.val * f.val * e.val = e.val := by rw [mul_assoc, hm, e.isIdempotent.eq]
      rw [hfe] at hcoc; omega
    have hcoc := PartitionDiagram.floatingCount_two_cocycle e.val f.val e.val
    rw [h2, hm, h1] at hcoc; omega
  · have hm : f.val * e.val = f.val := hL.mul_eq_left
    have h1 := floatingCount_mul_of_mul_eq_left e.isIdempotent hm
    have h2 : PartitionDiagram.floatingCount f.val (e.val * f.val) =
        PartitionDiagram.floatingCount (e.val * f.val) (e.val * f.val) := by
      have hcoc := PartitionDiagram.floatingCount_two_cocycle e.val f.val (e.val * f.val)
      have hfe : f.val * (e.val * f.val) = f.val := by rw [← mul_assoc, hm, f.isIdempotent.eq]
      rw [hfe] at hcoc; omega
    have hcoc := PartitionDiagram.floatingCount_two_cocycle f.val e.val f.val
    rw [hm, h1, h2] at hcoc; omega
  · have hm : e.val * f.val = f.val := hR.mul_eq_right
    have h1 := floatingCount_mul_of_mul_eq_right e.isIdempotent hm
    rw [hm, h1]

/-- Biorder isomorphism between `IdempotentPoset (PartitionDiagram X)` and
`IdempotentPoset (TwistedPartition X)` sending `e ↦ idemLift e`. -/
noncomputable def biorderEquiv :
    BiorderEquiv (IdempotentPoset (PartitionDiagram X)) (IdempotentPoset (TwistedPartition X)) where
  toFun := idemLift
  invFun x := ⟨x.val.diagram, ((isIdempotentElem_iff _).mp x.isIdempotent).1⟩
  left_inv _ := IdempotentPoset.ext rfl
  right_inv x := IdempotentPoset.ext (TwistedPartition.ext
    ((isIdempotentElem_iff _).mp x.isIdempotent).2.symm rfl)
  map_biorderMul?' {e f g} h := by
    obtain ⟨hbp, hg⟩ := IdempotentPoset.biorderMul?_eq_some_iff.mp h
    have hmul : (idemLift e).val * (idemLift f).val = (idemLift g).val := by
      have h1 := idemLift_mul_of_isBasicPair hbp
      have hg' : (⟨e.val * f.val, hbp.isIdempotentElem_mul⟩ :
          IdempotentPoset (PartitionDiagram X)) = g := IdempotentPoset.ext hg.symm
      rwa [hg'] at h1
    refine IdempotentPoset.biorderMul?_eq_some_iff.mpr ⟨?_, hmul.symm⟩
    rcases hbp with hL | hR | hL | hR
    · exact Or.inl (biorderL_iff.mpr (by
        have h1 := idemLift_mul_of_isBasicPair hL.isBasicPair
        exact (h1.trans (congrArg (fun z ↦ (idemLift z).val)
          (IdempotentPoset.ext hL.mul_eq_left))).symm))
    · exact Or.inr (Or.inl (biorderR_iff.mpr (by
        have h1 := idemLift_mul_of_isBasicPair hR.isBasicPair.symm
        exact (h1.trans (congrArg (fun z ↦ (idemLift z).val)
          (IdempotentPoset.ext hR.mul_eq_right))).symm)))
    · exact Or.inr (Or.inr (Or.inl (biorderL_iff.mpr (by
        have h1 := idemLift_mul_of_isBasicPair hL.isBasicPair
        exact (h1.trans (congrArg (fun z ↦ (idemLift z).val)
          (IdempotentPoset.ext hL.mul_eq_left))).symm))))
    · exact Or.inr (Or.inr (Or.inr (biorderR_iff.mpr (by
        have h1 := idemLift_mul_of_isBasicPair hR.isBasicPair.symm
        exact (h1.trans (congrArg (fun z ↦ (idemLift z).val)
          (IdempotentPoset.ext hR.mul_eq_right))).symm))))
  symm_map_biorderMul?' {x y z} h :=
    (IdempotentPoset.mapBiorderHom toPartitionHom.toMulHom).map_biorderMul?' h

@[simp, grind =] theorem biorderEquiv_apply (e : IdempotentPoset (PartitionDiagram X)) :
    biorderEquiv e = idemLift e := rfl

@[simp, grind =] theorem biorderEquiv_symm_apply_val
    (x : IdempotentPoset (TwistedPartition X)) :
    (biorderEquiv.symm x).val = x.val.diagram := rfl

/-- Rees-order isomorphism `IdempotentPoset (PartitionDiagram X) ≃o
IdempotentPoset (TwistedPartition X)`. -/
noncomputable def idempotentOrderIso :
    IdempotentPoset (PartitionDiagram X) ≃o IdempotentPoset (TwistedPartition X) where
  toEquiv := biorderEquiv.toEquiv
  map_rel_iff' {e f} := by
    simp only [BiorderEquiv.coe_toEquiv, biorderEquiv_apply,
      IdempotentPoset.le_iff_biorderL_and_biorderR, biorderL_iff_greenLLE, biorderR_iff_greenRLE,
      greenLLE_iff, greenRLE_iff, idemLift_val_diagram]

@[simp, grind =] theorem idempotentOrderIso_apply (e : IdempotentPoset (PartitionDiagram X)) :
    idempotentOrderIso e = idemLift e := rfl

end GreenAndBiorder

/-- Maximal subgroup isomorphism onto `Multiplicative ℤ × Equiv.Perm (Fin e.val.rank)`
for `[Fintype X]`. -/
noncomputable def maximalSubgroupMulEquiv {X : Type u} [Fintype X]
    (e : IdempotentPoset (PartitionDiagram X)) :
    IdempotentPoset.MaximalSubgroup (idemLift e) ≃*
      Multiplicative ℤ × Equiv.Perm (Fin e.val.rank) :=
  (maximalSubgroupMulEquivProd e).trans
    (MulEquiv.prodCongr (MulEquiv.refl (Multiplicative ℤ))
      (PartitionDiagram.maximalSubgroupMulEquivPerm e))



/-! ### 4. `[Nontrivial]` Non-Vacuity Witness on `Fin 2` -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 2`: a rank-1 projection `p` with
`floatingCount p p = 1`, `idemLift p = (-1, p)`, `(0, p) * (0, p) = (1, p) ≠ (-1, p)`, and
`¬ IsIdempotentElem (0, p)`. -/
theorem exists_nontrivial_floating_witness_fin2 :
    ∃ (p : IdempotentPoset (PartitionDiagram (Fin 2))),
      Nontrivial (TwistedPartition (Fin 2)) ∧
      PartitionDiagram.floatingCount p.val p.val = 1 ∧
      (idemLift p).val = ⟨-1, p.val⟩ ∧
      (⟨0, p.val⟩ : TwistedPartition (Fin 2)) * ⟨0, p.val⟩ = ⟨1, p.val⟩ ∧
      ¬ IsIdempotentElem (⟨0, p.val⟩ : TwistedPartition (Fin 2)) := by
  let pFun : Fin 2 ⊕ Fin 2 → Fin 3 := Sum.elim
    (fun x ↦ if x = 0 then (0 : Fin 3) else 1) (fun y ↦ if y = 0 then (2 : Fin 3) else 1)
  let pDiag : PartitionDiagram (Fin 2) := ⟨Setoid.ker pFun⟩
  have hker : pDiag.ker = ⊥ := Setoid.ext fun x y ↦ by
    change pFun (Sum.inl x) = pFun (Sum.inl y) ↔ x = y
    fin_cases x <;> fin_cases y <;> decide
  have hcok : pDiag.coker = ⊥ := Setoid.ext fun x y ↦ by
    change pFun (Sum.inr x) = pFun (Sum.inr y) ↔ x = y
    fin_cases x <;> fin_cases y <;> decide
  have hp_idem : IsIdempotentElem pDiag := (PartitionDiagram.mem_projections_iff.mpr
    ⟨hker.trans hcok.symm,
     Set.ext fun x ↦ by
       simp only [PartitionDiagram.mem_dom_iff, PartitionDiagram.mem_codom_iff]
       change (∃ y, pFun (Sum.inl x) = pFun (Sum.inr y)) ↔
         (∃ y, pFun (Sum.inl y) = pFun (Sum.inr x))
       fin_cases x <;> exact ⟨fun ⟨y, hy⟩ ↦ by fin_cases y <;> simp_all [pFun],
         fun ⟨y, hy⟩ ↦ by fin_cases y <;> simp_all [pFun]⟩,
     fun x hx ↦ by
       rw [PartitionDiagram.mem_dom_iff] at hx; obtain ⟨y, hy⟩ := hx
       change pFun (Sum.inl x) = pFun (Sum.inr y) at hy
       change pFun (Sum.inl x) = pFun (Sum.inr x)
       fin_cases x <;> fin_cases y <;> simp_all [pFun]⟩).1
  let p : IdempotentPoset (PartitionDiagram (Fin 2)) := ⟨pDiag, hp_idem⟩
  have hS : pDiag.coker ⊔ pDiag.ker = ⊥ := by rw [hcok, hker, bot_sup_eq]
  have hU : ∀ x : Fin 2, x ∈ PartitionDiagram.middleFloatSet pDiag pDiag ↔ x = 0 := fun x ↦ by
    rw [PartitionDiagram.mem_middleFloatSet_iff, hS]
    refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
    · fin_cases x
      · rfl
      · exfalso; exact (hx 1 rfl).1 ⟨1, rfl⟩
    · subst hx; obtain rfl := hy
      simp only [PartitionDiagram.mem_codom_iff, PartitionDiagram.mem_dom_iff]
      change (¬ ∃ y, pFun (Sum.inl y) = pFun (Sum.inr 0)) ∧
        (¬ ∃ y, pFun (Sum.inl 0) = pFun (Sum.inr y))
      exact ⟨fun ⟨y, hy⟩ ↦ by fin_cases y <;> simp_all [pFun],
        fun ⟨y, hy⟩ ↦ by fin_cases y <;> simp_all [pFun]⟩
  have hflt : PartitionDiagram.floatingCount p.val p.val = 1 := by
    rw [PartitionDiagram.floatingCount_def,
      ← Nat.card_congr (PartitionDiagram.middleFloatEquiv pDiag pDiag)]
    let e : Quotient ((pDiag.coker ⊔ pDiag.ker).comap
        (Subtype.val : PartitionDiagram.middleFloatSet pDiag pDiag → Fin 2)) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ Quotient.mk _ ⟨0, (hU 0).mpr rfl⟩
        left_inv := fun q ↦ by
          induction q using Quotient.inductionOn with | _ x =>
          exact congrArg (Quotient.mk _) (Subtype.ext ((hU x.1).mp x.2).symm)
        right_inv := fun () ↦ rfl }
    exact (Nat.card_congr e).trans Nat.card_unique
  have hnt : Nontrivial (TwistedPartition (Fin 2)) :=
    ⟨⟨⟨0, p.val⟩, ⟨1, p.val⟩, fun h ↦ Int.zero_ne_one (congrArg TwistedPartition.twist h)⟩⟩
  refine ⟨p, hnt, hflt, TwistedPartition.ext (by simp [hflt]) rfl,
    TwistedPartition.ext (by simp [hflt]) p.isIdempotent.eq, fun hid ↦ ?_⟩
  have ht : (0 : ℤ) = -(PartitionDiagram.floatingCount p.val p.val : ℤ) :=
    ((isIdempotentElem_iff _).mp hid).2
  rw [hflt] at ht; omega

end Witnesses

end TwistedPartition

end Semigroup
