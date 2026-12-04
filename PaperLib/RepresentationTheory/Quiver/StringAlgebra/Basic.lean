module

public import PaperLib.RepresentationTheory.Quiver.StringAlgebra.Walk
public import Mathlib.RingTheory.Artinian.Ring
public import TauCeti.RingTheory.Semisimple.BasicAlgebra

/-!
# String Algebras, Unique Right Completions, and Minimal Annihilators

Foundations of string algebras `pathAlgebra k Q ⧸ I` over a field `k` and a finite quiver `Q`:
1. Finite string algebras (`PaperLib.StringAlgebra.IsFiniteStringAlgebra`) and the weaker
   `Nat.card`-based predicate (`PaperLib.StringAlgebra.IsStringAlgebra`), defined by monomial
   admissibility, local in-degree and out-degree bounds `≤ 2`, arrow-set finiteness, and
   left/right non-branching of surviving length-two paths, with finite-dimensionality,
   Artinianity, and basicness corollaries.
2. Uniqueness of right completions
   (`PaperLib.StringAlgebra.IsStringAlgebra.unique_isRightCompletion`,
   `PaperLib.StringAlgebra.IsStringAlgebra.existsUnique_isRightCompletion`,
   `PaperLib.StringAlgebra.IsStringAlgebra.notMem_iff_isPrefix_of_isRightCompletion`) for
   positive-length surviving paths.
3. Minimal annihilators (`PaperLib.StringAlgebra.IsMinimalAnnihilator`) for a surviving path `w`,
   first-arrow injectivity (`IsStringAlgebra.isMinimalAnnihilator_unique_of_firstArrow?_eq`),
   prefix characterization (`IsStringAlgebra.mem_iff_isPrefix_of_isMinimalAnnihilator`),
   existence, the bound `≤ 2` (`IsFiniteStringAlgebra.card_isMinimalAnnihilator_le_two`,
   `IsStringAlgebra.card_isMinimalAnnihilator_le_two`), and short-kernel dichotomy
   (`IsStringAlgebra.exists_short_isMinimalAnnihilator_of_ne`).

## Main definitions

* `PaperLib.StringAlgebra.IsFiniteStringAlgebra`
* `PaperLib.StringAlgebra.IsStringAlgebra`
* `PaperLib.StringAlgebra.IsMinimalAnnihilator`

## Main results

* `PaperLib.StringAlgebra.isFiniteStringAlgebra_iff`,
  `PaperLib.StringAlgebra.isFiniteStringAlgebra_iff_finite_sigma`,
  `PaperLib.StringAlgebra.IsFiniteStringAlgebra.finiteDimensional_quotient`,
  `PaperLib.StringAlgebra.IsFiniteStringAlgebra.isArtinianRing_quotient`,
  `PaperLib.StringAlgebra.IsFiniteStringAlgebra.isBasic`,
  `PaperLib.StringAlgebra.isStringAlgebra_iff`,
  `PaperLib.StringAlgebra.IsStringAlgebra.finiteDimensional_quotient`,
  `PaperLib.StringAlgebra.IsStringAlgebra.isArtinianRing_quotient`,
  `PaperLib.StringAlgebra.IsStringAlgebra.isBasic`
* `PaperLib.StringAlgebra.IsStringAlgebra.unique_isRightCompletion`,
  `PaperLib.StringAlgebra.IsStringAlgebra.existsUnique_isRightCompletion`,
  `PaperLib.StringAlgebra.IsStringAlgebra.existsUnique_isRightCompletion_ofHom`,
  `PaperLib.StringAlgebra.IsStringAlgebra.notMem_iff_isPrefix_of_isRightCompletion`
* `PaperLib.StringAlgebra.isMinimalAnnihilator_iff`,
  `PaperLib.StringAlgebra.IsStringAlgebra.isMinimalAnnihilator_unique_of_firstArrow?_eq`,
  `PaperLib.StringAlgebra.IsStringAlgebra.mem_iff_isPrefix_of_isMinimalAnnihilator`,
  `PaperLib.StringAlgebra.IsStringAlgebra.exists_isMinimalAnnihilator_of_exists_mem`,
  `PaperLib.StringAlgebra.IsFiniteStringAlgebra.finite_isMinimalAnnihilator`,
  `PaperLib.StringAlgebra.IsFiniteStringAlgebra.card_isMinimalAnnihilator_le_two`,
  `PaperLib.StringAlgebra.IsStringAlgebra.finite_isMinimalAnnihilator`,
  `PaperLib.StringAlgebra.IsStringAlgebra.card_isMinimalAnnihilator_le_two`,
  `PaperLib.StringAlgebra.IsStringAlgebra.exists_short_isMinimalAnnihilator_of_ne`

## References

* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory*, LMS Student Texts 65, Cambridge
  University Press, 2006 (ISBN 978-0-521-58423-4).
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics 36, Cambridge University Press, 1995
  (DOI: 10.1017/cbo9780511623608).
* M. C. R. Butler, C. M. Ringel, *Auslander–Reiten sequences with few middle terms and
  applications to string algebras*, Comm. Algebra 15 (1987), 145–179
  (DOI: 10.1080/00927878708823416).
* B. Wald, J. Waschbüsch, *Tame biserial algebras*, J. Algebra 95 (1985), 480–500
  (DOI: 10.1016/0021-8693(85)90119-x).
-/

public section

universe u v w

/-! ### String algebras -/

namespace PaperLib.StringAlgebra

open TauCeti PathAlgebra
open TauCeti.Quiver (TotalPath)

section StringAlgebraDef

variable (k : Type w) (Q : Type u) [Field k] [_root_.Quiver.{v} Q] [Finite Q]

/-- A bound quiver algebra `pathAlgebra k Q ⧸ I` satisfies `IsStringAlgebra` when `I` is an
admissible monomial ideal, `Nat.card` of the outgoing and incoming arrow types at every vertex is
at most `2`, and surviving length-two paths are left and right non-branching.

Note: because `Nat.card` evaluates to `0` on infinite types, `IsStringAlgebra` does not itself
enforce finiteness of arrow hom-sets; for the canonical textbook definition on a finite quiver
(which directly implies finite-dimensionality, Artinianity, and the `≤ 2` minimal-annihilator
bound), see `PaperLib.StringAlgebra.IsFiniteStringAlgebra`. -/
structure IsStringAlgebra (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] : Prop where
  /-- `I` is an admissible ideal of `pathAlgebra k Q`. -/
  isAdmissible : IsAdmissibleIdeal I
  /-- `I` is a monomial ideal of `pathAlgebra k Q`. -/
  isMonomial : IsMonomialIdeal I
  /-- Every vertex has outgoing `Nat.card` at most `2`. -/
  out_le_two : ∀ v : Q, Nat.card (Σ w : Q, v ⟶ w) ≤ 2
  /-- Every vertex has incoming `Nat.card` at most `2`. -/
  in_le_two : ∀ v : Q, Nat.card (Σ u : Q, u ⟶ v) ≤ 2
  /-- Right non-branching: any arrow `a : u ⟶ v` extends on the right to at most one surviving
  length-two path. -/
  unique_succ : ∀ {u v w₁ w₂ : Q} (a : u ⟶ v) (b₁ : v ⟶ w₁) (b₂ : v ⟶ w₂),
    (ofPath ⟨u, w₁, a.toPath.comp b₁.toPath⟩ : pathAlgebra k Q) ∉ I →
    (ofPath ⟨u, w₂, a.toPath.comp b₂.toPath⟩ : pathAlgebra k Q) ∉ I →
    (⟨w₁, b₁⟩ : Σ w : Q, v ⟶ w) = ⟨w₂, b₂⟩
  /-- Left non-branching: any arrow `b : v ⟶ w` extends on the left to at most one surviving
  length-two path. -/
  unique_pred : ∀ {u₁ u₂ v w : Q} (a₁ : u₁ ⟶ v) (a₂ : u₂ ⟶ v) (b : v ⟶ w),
    (ofPath ⟨u₁, w, a₁.toPath.comp b.toPath⟩ : pathAlgebra k Q) ∉ I →
    (ofPath ⟨u₂, w, a₂.toPath.comp b.toPath⟩ : pathAlgebra k Q) ∉ I →
    (⟨u₁, a₁⟩ : Σ u : Q, u ⟶ v) = ⟨u₂, a₂⟩

/-- A bound quiver algebra `pathAlgebra k Q ⧸ I` is a **finite string algebra** when it satisfies
`IsStringAlgebra` and every arrow hom-set `a ⟶ b` of `Q` is finite.

This enforces genuine finiteness of outgoing and incoming arrow sets at every vertex (ruling out
the `Nat.card` junk value `0` on infinite types) and yields finite-dimensionality, Artinianity,
and the `≤ 2` minimal-annihilator bound without external arrow-finiteness hypotheses. -/
structure IsFiniteStringAlgebra (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] : Prop
    extends IsStringAlgebra k Q I where
  /-- Every arrow hom-set `a ⟶ b` of `Q` is finite. -/
  finite_hom : ∀ a b : Q, Finite (a ⟶ b)

end StringAlgebraDef

section StringAlgebraProps

variable {k : Type w} {Q : Type u} [Field k] [_root_.Quiver.{v} Q] [Finite Q]
variable [∀ a b : Q, Finite (a ⟶ b)]
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- Characterization of `PaperLib.StringAlgebra.IsStringAlgebra` in terms of its six defining
axioms. -/
theorem isStringAlgebra_iff :
    IsStringAlgebra k Q I ↔
      IsAdmissibleIdeal I ∧ IsMonomialIdeal I ∧
      (∀ v : Q, Nat.card (Σ w : Q, v ⟶ w) ≤ 2) ∧
      (∀ v : Q, Nat.card (Σ u : Q, u ⟶ v) ≤ 2) ∧
      (∀ {u v w₁ w₂ : Q} (a : u ⟶ v) (b₁ : v ⟶ w₁) (b₂ : v ⟶ w₂),
        (ofPath ⟨u, w₁, a.toPath.comp b₁.toPath⟩ : pathAlgebra k Q) ∉ I →
        (ofPath ⟨u, w₂, a.toPath.comp b₂.toPath⟩ : pathAlgebra k Q) ∉ I →
        (⟨w₁, b₁⟩ : Σ w : Q, v ⟶ w) = ⟨w₂, b₂⟩) ∧
      (∀ {u₁ u₂ v w : Q} (a₁ : u₁ ⟶ v) (a₂ : u₂ ⟶ v) (b : v ⟶ w),
        (ofPath ⟨u₁, w, a₁.toPath.comp b.toPath⟩ : pathAlgebra k Q) ∉ I →
        (ofPath ⟨u₂, w, a₂.toPath.comp b.toPath⟩ : pathAlgebra k Q) ∉ I →
        (⟨u₁, a₁⟩ : Σ u : Q, u ⟶ v) = ⟨u₂, a₂⟩) :=
  ⟨fun h => ⟨h.isAdmissible, h.isMonomial, h.out_le_two, h.in_le_two, h.unique_succ, h.unique_pred⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- Characterization of `PaperLib.StringAlgebra.IsFiniteStringAlgebra` as `IsStringAlgebra`
together with finiteness of arrow hom-sets. -/
theorem isFiniteStringAlgebra_iff :
    IsFiniteStringAlgebra k Q I ↔
      IsStringAlgebra k Q I ∧ ∀ a b : Q, Finite (a ⟶ b) :=
  ⟨fun h => ⟨h.toIsStringAlgebra, h.finite_hom⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- Characterization of `PaperLib.StringAlgebra.IsFiniteStringAlgebra` in terms of explicit
finiteness of outgoing and incoming arrow sets at every vertex. -/
theorem isFiniteStringAlgebra_iff_finite_sigma :
    IsFiniteStringAlgebra k Q I ↔
      IsStringAlgebra k Q I ∧
        (∀ v : Q, Finite (Σ w : Q, v ⟶ w)) ∧
        (∀ v : Q, Finite (Σ u : Q, u ⟶ v)) := by
  refine ⟨fun h => ?_, fun ⟨hA, hout, _⟩ => ?_⟩
  · have : ∀ a b : Q, Finite (a ⟶ b) := h.finite_hom
    exact ⟨h.toIsStringAlgebra, fun _ => inferInstance, fun _ => inferInstance⟩
  · refine ⟨hA, fun a b => ?_⟩
    have : Finite (Σ w : Q, a ⟶ w) := hout a
    exact Finite.of_injective (fun e : a ⟶ b => (⟨b, e⟩ : Σ w : Q, a ⟶ w))
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

/-- Any `IsStringAlgebra` over a quiver with finite hom-sets is an `IsFiniteStringAlgebra`. -/
theorem IsStringAlgebra.toIsFiniteStringAlgebra (hA : IsStringAlgebra k Q I) :
    IsFiniteStringAlgebra k Q I :=
  ⟨hA, inferInstance⟩

namespace IsFiniteStringAlgebra

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- Every vertex in a finite string algebra has finitely many outgoing arrows. -/
theorem finite_out (hA : IsFiniteStringAlgebra k Q I) (v : Q) :
    Finite (Σ w : Q, v ⟶ w) := by
  have : ∀ a b : Q, Finite (a ⟶ b) := hA.finite_hom
  infer_instance

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- Every vertex in a finite string algebra has finitely many incoming arrows. -/
theorem finite_in (hA : IsFiniteStringAlgebra k Q I) (v : Q) :
    Finite (Σ u : Q, u ⟶ v) := by
  have : ∀ a b : Q, Finite (a ⟶ b) := hA.finite_hom
  infer_instance

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- Every finite string algebra is finite-dimensional over its base field. -/
theorem finiteDimensional_quotient (hA : IsFiniteStringAlgebra k Q I) :
    FiniteDimensional k (pathAlgebra k Q ⧸ I) := by
  have : ∀ a b : Q, Finite (a ⟶ b) := hA.finite_hom
  exact hA.isAdmissible.finiteDimensional_quotient

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- Every finite string algebra is an Artinian ring. -/
theorem isArtinianRing_quotient (hA : IsFiniteStringAlgebra k Q I) :
    IsArtinianRing (pathAlgebra k Q ⧸ I) := by
  have := hA.finiteDimensional_quotient
  exact IsArtinianRing.of_finite k (pathAlgebra k Q ⧸ I)

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- Every finite string algebra is a basic algebra. -/
theorem isBasic (hA : IsFiniteStringAlgebra k Q I) :
    IsBasic (pathAlgebra k Q ⧸ I) :=
  hA.isAdmissible.isBasic

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- A finite string algebra over a nonempty quiver is nontrivial. -/
theorem nontrivial_quotient [Nonempty Q] (hA : IsFiniteStringAlgebra k Q I) :
    Nontrivial (pathAlgebra k Q ⧸ I) :=
  hA.isAdmissible.nontrivial_quotient

end IsFiniteStringAlgebra

namespace IsStringAlgebra

/-- Every string algebra over a quiver with finite hom-sets is finite-dimensional over its base
field. -/
theorem finiteDimensional_quotient (hA : IsStringAlgebra k Q I) :
    FiniteDimensional k (pathAlgebra k Q ⧸ I) :=
  hA.toIsFiniteStringAlgebra.finiteDimensional_quotient

/-- Every string algebra over a quiver with finite hom-sets is an Artinian ring. -/
theorem isArtinianRing_quotient (hA : IsStringAlgebra k Q I) :
    IsArtinianRing (pathAlgebra k Q ⧸ I) :=
  hA.toIsFiniteStringAlgebra.isArtinianRing_quotient

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- Every string algebra is a basic algebra. -/
theorem isBasic (hA : IsStringAlgebra k Q I) :
    IsBasic (pathAlgebra k Q ⧸ I) :=
  hA.isAdmissible.isBasic

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- A string algebra over a nonempty quiver is nontrivial. -/
theorem nontrivial_quotient [Nonempty Q] (hA : IsStringAlgebra k Q I) :
    Nontrivial (pathAlgebra k Q ⧸ I) :=
  hA.isAdmissible.nontrivial_quotient

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- In a string algebra, a positive-length path `w` has at most one surviving right one-arrow
extension `w.cons b`. -/
theorem notMem_cons_unique (hA : IsStringAlgebra k Q I) {w : TotalPath Q}
    (hw_pos : 0 < w.2.2.length) {v₁ v₂ : Q} (b₁ : w.2.1 ⟶ v₁) (b₂ : w.2.1 ⟶ v₂)
    (h₁ : (ofPath ⟨w.1, v₁, w.2.2.cons b₁⟩ : pathAlgebra k Q) ∉ I)
    (h₂ : (ofPath ⟨w.1, v₂, w.2.2.cons b₂⟩ : pathAlgebra k Q) ∉ I) :
    (⟨v₁, b₁⟩ : Σ v : Q, w.2.1 ⟶ v) = ⟨v₂, b₂⟩ := by
  obtain ⟨z, p', τ, hw_eq, -⟩ := PaperLib.Quiver.TotalPath.exists_cons_of_length_pos hw_pos
  rcases w with ⟨aw, bw, pw⟩
  dsimp only at hw_pos b₁ b₂ h₁ h₂ z p' τ hw_eq
  obtain ⟨_, hp⟩ := Sigma.mk.inj hw_eq
  obtain ⟨_, hp'⟩ := Sigma.mk.inj (eq_of_heq hp)
  obtain rfl : pw = p'.cons τ := eq_of_heq hp'
  have hsuf₁ : TotalPath.IsSubpath ⟨z, v₁, τ.toPath.comp b₁.toPath⟩
      ⟨aw, v₁, (p'.cons τ).cons b₁⟩ :=
    TotalPath.isSubpath_of_isSuffix (TotalPath.isSuffix_iff.mpr
      ⟨⟨aw, z, p'⟩, by rw [TotalPath.mul?_mk, Option.some.injEq]; rfl⟩)
  have hsuf₂ : TotalPath.IsSubpath ⟨z, v₂, τ.toPath.comp b₂.toPath⟩
      ⟨aw, v₂, (p'.cons τ).cons b₂⟩ :=
    TotalPath.isSubpath_of_isSuffix (TotalPath.isSuffix_iff.mpr
      ⟨⟨aw, z, p'⟩, by rw [TotalPath.mul?_mk, Option.some.injEq]; rfl⟩)
  exact hA.unique_succ τ b₁ b₂
    (ofPath_notMem_of_isSubpath h₁ hsuf₁)
    (ofPath_notMem_of_isSubpath h₂ hsuf₂)

/-! ### Prefix linearity and unique right completions -/

omit [∀ a b : Q, Finite (a ⟶ b)] in
private theorem isPrefix_or_isPrefix_of_notMem_mul?_aux (hA : IsStringAlgebra k Q I) :
    ∀ (m : ℕ) {w r₁ r₂ wr₁ wr₂ : TotalPath Q},
      r₁.2.2.length = m → 0 < w.2.2.length →
      r₁.mul? w = some wr₁ → r₂.mul? w = some wr₂ →
      (ofPath wr₁ : pathAlgebra k Q) ∉ I → (ofPath wr₂ : pathAlgebra k Q) ∉ I →
      TotalPath.IsPrefix r₁ r₂ ∨ TotalPath.IsPrefix r₂ r₁
  | 0, w, r₁, r₂, wr₁, _, hm, _, hmul₁, hmul₂, _, _ => by
    left
    have hr₁_eq : r₁ = TotalPath.nil r₂.1 := by
      have h1 : r₁.1 = w.2.1 := (TotalPath.mul?_eq_some_iff.mp hmul₁).1.symm
      have h2 : r₂.1 = w.2.1 := (TotalPath.mul?_eq_some_iff.mp hmul₂).1.symm
      rw [TotalPath.nil_def]
      exact TotalPath.eq_nil_iff.mpr ⟨h1.trans h2.symm, hm⟩
    rw [hr₁_eq]
    exact TotalPath.isPrefix_nil r₂
  | m + 1, w, r₁, r₂, wr₁, wr₂, hm, hw_pos, hmul₁, hmul₂, hwr₁, hwr₂ => by
    by_cases hr₂_zero : r₂.2.2.length = 0
    · right
      have hr₂_eq : r₂ = TotalPath.nil r₁.1 := by
        have h1 : r₁.1 = w.2.1 := (TotalPath.mul?_eq_some_iff.mp hmul₁).1.symm
        have h2 : r₂.1 = w.2.1 := (TotalPath.mul?_eq_some_iff.mp hmul₂).1.symm
        rw [TotalPath.nil_def]
        exact TotalPath.eq_nil_iff.mpr ⟨h2.trans h1.symm, hr₂_zero⟩
      rw [hr₂_eq]
      exact TotalPath.isPrefix_nil r₁
    · rcases r₁ with ⟨s₁, t₁, pr₁⟩
      rcases r₂ with ⟨s₂, t₂, pr₂⟩
      dsimp only at hm
      have hr₁_fst : s₁ = w.2.1 := (TotalPath.mul?_eq_some_iff.mp hmul₁).1.symm
      have hr₂_fst : s₂ = w.2.1 := (TotalPath.mul?_eq_some_iff.mp hmul₂).1.symm
      subst hr₁_fst; subst hr₂_fst
      obtain ⟨z₁, a₁, q₁, rfl, -⟩ := pr₁.length_ne_zero_iff_eq_comp.mp (by omega)
      obtain ⟨z₂, a₂, q₂, rfl, -⟩ :=
        pr₂.length_ne_zero_iff_eq_comp.mp (Nat.ne_of_gt (Nat.pos_of_ne_zero hr₂_zero))
      have hwa₁_pre : TotalPath.IsPrefix ⟨w.1, z₁, w.2.2.cons a₁⟩ wr₁ := by
        obtain ⟨aw, bw, pw⟩ := w
        obtain ⟨_, hwr₁_eq⟩ := TotalPath.mul?_eq_some_iff.mp hmul₁
        refine TotalPath.isPrefix_iff.mpr ⟨⟨z₁, t₁, q₁⟩, ?_⟩
        rw [TotalPath.mul?_mk, Option.some.injEq, hwr₁_eq]
        exact congrArg (Sigma.mk aw) (congrArg (Sigma.mk t₁)
          (_root_.Quiver.Path.comp_assoc pw a₁.toPath q₁))
      have hwa₂_pre : TotalPath.IsPrefix ⟨w.1, z₂, w.2.2.cons a₂⟩ wr₂ := by
        obtain ⟨aw, bw, pw⟩ := w
        obtain ⟨_, hwr₂_eq⟩ := TotalPath.mul?_eq_some_iff.mp hmul₂
        refine TotalPath.isPrefix_iff.mpr ⟨⟨z₂, t₂, q₂⟩, ?_⟩
        rw [TotalPath.mul?_mk, Option.some.injEq, hwr₂_eq]
        exact congrArg (Sigma.mk aw) (congrArg (Sigma.mk t₂)
          (_root_.Quiver.Path.comp_assoc pw a₂.toPath q₂))
      have ha_eq : (⟨z₁, a₁⟩ : Σ z : Q, w.2.1 ⟶ z) = ⟨z₂, a₂⟩ :=
        hA.notMem_cons_unique hw_pos a₁ a₂
          (ofPath_notMem_of_isSubpath hwr₁ (TotalPath.isSubpath_of_isPrefix hwa₁_pre))
          (ofPath_notMem_of_isSubpath hwr₂ (TotalPath.isSubpath_of_isPrefix hwa₂_pre))
      obtain ⟨rfl, ha_heq⟩ := Sigma.mk.inj ha_eq
      obtain rfl : a₁ = a₂ := eq_of_heq ha_heq
      let w' : TotalPath Q := ⟨w.1, z₁, w.2.2.cons a₁⟩
      let c₁ : TotalPath Q := ⟨z₁, t₁, q₁⟩
      let c₂ : TotalPath Q := ⟨z₁, t₂, q₂⟩
      have hc₁_mul : c₁.mul? w' = some wr₁ := by
        obtain ⟨aw, bw, pw⟩ := w
        obtain ⟨_, hwr₁_eq⟩ := TotalPath.mul?_eq_some_iff.mp hmul₁
        rw [TotalPath.mul?_mk, Option.some.injEq, hwr₁_eq]
        exact congrArg (Sigma.mk aw) (congrArg (Sigma.mk t₁)
          (_root_.Quiver.Path.comp_assoc pw a₁.toPath q₁))
      have hc₂_mul : c₂.mul? w' = some wr₂ := by
        obtain ⟨aw, bw, pw⟩ := w
        obtain ⟨_, hwr₂_eq⟩ := TotalPath.mul?_eq_some_iff.mp hmul₂
        rw [TotalPath.mul?_mk, Option.some.injEq, hwr₂_eq]
        exact congrArg (Sigma.mk aw) (congrArg (Sigma.mk t₂)
          (_root_.Quiver.Path.comp_assoc pw a₁.toPath q₂))
      have hc₁_len : c₁.2.2.length = m := by
        simp only [_root_.Quiver.Path.length_comp, _root_.Quiver.Hom.toPath,
          _root_.Quiver.Path.length_cons, _root_.Quiver.Path.length_nil] at hm
        dsimp only [c₁]; omega
      have hc_pre := isPrefix_or_isPrefix_of_notMem_mul?_aux hA m hc₁_len
        (by simp [w', _root_.Quiver.Path.length_cons]) hc₁_mul hc₂_mul hwr₁ hwr₂
      have hc₁_r₁ : c₁.mul? (TotalPath.ofHom a₁) = some ⟨w.2.1, t₁, a₁.toPath.comp q₁⟩ := by
        rw [TotalPath.ofHom_def, TotalPath.mul?_mk]
      have hc₂_r₂ : c₂.mul? (TotalPath.ofHom a₁) = some ⟨w.2.1, t₂, a₁.toPath.comp q₂⟩ := by
        rw [TotalPath.ofHom_def, TotalPath.mul?_mk]
      rcases hc_pre with h12 | h21
      · obtain ⟨d, hd⟩ := TotalPath.isPrefix_iff.mp h12
        left; refine TotalPath.isPrefix_iff.mpr ⟨d, ?_⟩
        have hassoc := TotalPath.mul?_assoc d c₁ (TotalPath.ofHom a₁)
        rw [hd, Option.bind_some, hc₁_r₁, Option.bind_some] at hassoc
        exact hassoc.symm.trans hc₂_r₂
      · obtain ⟨d, hd⟩ := TotalPath.isPrefix_iff.mp h21
        right; refine TotalPath.isPrefix_iff.mpr ⟨d, ?_⟩
        have hassoc := TotalPath.mul?_assoc d c₂ (TotalPath.ofHom a₁)
        rw [hd, Option.bind_some, hc₂_r₂, Option.bind_some] at hassoc
        exact hassoc.symm.trans hc₁_r₁

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- **Prefix linearity**: in a string algebra, two surviving right extensions of a positive-length
path `w` are comparable in the prefix order. -/
theorem isPrefix_or_isPrefix_of_notMem_mul? (hA : IsStringAlgebra k Q I)
    {w r₁ r₂ wr₁ wr₂ : TotalPath Q} (hw_pos : 0 < w.2.2.length)
    (hmul₁ : r₁.mul? w = some wr₁) (hmul₂ : r₂.mul? w = some wr₂)
    (hwr₁ : (ofPath wr₁ : pathAlgebra k Q) ∉ I)
    (hwr₂ : (ofPath wr₂ : pathAlgebra k Q) ∉ I) :
    TotalPath.IsPrefix r₁ r₂ ∨ TotalPath.IsPrefix r₂ r₁ :=
  isPrefix_or_isPrefix_of_notMem_mul?_aux hA r₁.2.2.length rfl hw_pos hmul₁ hmul₂ hwr₁ hwr₂

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- Two surviving right extensions of a positive-length path with equal lengths are equal. -/
theorem eq_of_notMem_mul?_of_length_eq (hA : IsStringAlgebra k Q I)
    {w r₁ r₂ wr₁ wr₂ : TotalPath Q} (hw_pos : 0 < w.2.2.length)
    (hmul₁ : r₁.mul? w = some wr₁) (hmul₂ : r₂.mul? w = some wr₂)
    (hwr₁ : (ofPath wr₁ : pathAlgebra k Q) ∉ I)
    (hwr₂ : (ofPath wr₂ : pathAlgebra k Q) ∉ I)
    (hlen : r₁.2.2.length = r₂.2.2.length) : r₁ = r₂ := by
  rcases hA.isPrefix_or_isPrefix_of_notMem_mul? hw_pos hmul₁ hmul₂ hwr₁ hwr₂ with h12 | h21
  · exact TotalPath.eq_of_isSubpath_of_length_eq
      (TotalPath.isSubpath_of_isPrefix h12) hlen
  · exact (TotalPath.eq_of_isSubpath_of_length_eq
      (TotalPath.isSubpath_of_isPrefix h21) hlen.symm).symm

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- **Uniqueness of right completions**: in a string algebra, any positive-length path admits at
most one right completion modulo `I`. -/
theorem unique_isRightCompletion (hA : IsStringAlgebra k Q I) {w r₁ r₂ : TotalPath Q}
    (hw_pos : 0 < w.2.2.length)
    (hr₁ : IsRightCompletion k Q I w r₁) (hr₂ : IsRightCompletion k Q I w r₂) :
    r₁ = r₂ := by
  obtain ⟨wr₁, hmul₁, hwr₁, hmax₁⟩ := isRightCompletion_iff.mp hr₁
  obtain ⟨wr₂, hmul₂, hwr₂, hmax₂⟩ := isRightCompletion_iff.mp hr₂
  have hcomp := hA.isPrefix_or_isPrefix_of_notMem_mul? hw_pos hmul₁ hmul₂ hwr₁ hwr₂
  suffices hnot_proper : ∀ {r r' wr wr' : TotalPath Q},
      r.mul? w = some wr → r'.mul? w = some wr' → (ofPath wr' : pathAlgebra k Q) ∉ I →
      (∀ {v : Q} (b : wr.2.1 ⟶ v), (ofPath ⟨wr.1, v, wr.2.2.cons b⟩ : pathAlgebra k Q) ∈ I) →
      ¬ PaperLib.Quiver.TotalPath.IsProperPrefix r r' by
    rcases hcomp with h12 | h21
    · by_contra hne
      exact hnot_proper hmul₁ hmul₂ hwr₂ hmax₁
        (PaperLib.Quiver.TotalPath.isProperPrefix_iff.mpr ⟨h12, hne⟩)
    · by_contra hne
      exact hnot_proper hmul₂ hmul₁ hwr₁ hmax₂
        (PaperLib.Quiver.TotalPath.isProperPrefix_iff.mpr ⟨h21, Ne.symm hne⟩)
  intro r r' wr wr' hmul hmul' hwr' hmax hprop
  obtain ⟨z, b, hpre_b⟩ := PaperLib.Quiver.TotalPath.exists_cons_isPrefix_of_isProperPrefix hprop
  obtain ⟨hrw, hwr_eq⟩ := TotalPath.mul?_eq_some_iff.mp hmul
  obtain ⟨hr'w, hwr'_eq⟩ := TotalPath.mul?_eq_some_iff.mp hmul'
  obtain ⟨aw, bw, pw⟩ := w
  obtain ⟨ar, br, pr⟩ := r
  obtain ⟨ar', br', pr'⟩ := r'
  dsimp only at hrw hwr_eq hr'w hwr'_eq z b hmax hpre_b
  subst hrw; subst hr'w; subst hwr_eq; subst hwr'_eq
  obtain ⟨⟨uc, bc, qc⟩, hqc⟩ := TotalPath.isPrefix_iff.mp hpre_b
  obtain ⟨hz_uc, hqc_eq⟩ := TotalPath.mul?_eq_some_iff.mp hqc
  dsimp only at hz_uc hqc_eq
  subst hz_uc
  obtain ⟨_, h1⟩ := Sigma.mk.inj hqc_eq
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj (eq_of_heq h1)
  obtain rfl : pr' = (pr.cons b).comp qc := eq_of_heq h2
  have hsub : TotalPath.IsSubpath ⟨aw, z, (pw.comp pr).cons b⟩
      ⟨aw, br', pw.comp ((pr.cons b).comp qc)⟩ :=
    TotalPath.isSubpath_of_isPrefix (TotalPath.isPrefix_iff.mpr ⟨⟨z, br', qc⟩, by
      rw [TotalPath.mul?_mk, Option.some.injEq]
      exact congrArg (Sigma.mk aw) (congrArg (Sigma.mk br')
        (_root_.Quiver.Path.comp_assoc pw (pr.cons b) qc))⟩)
  exact ofPath_notMem_of_isSubpath hwr' hsub (hmax b)

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- **Existence and uniqueness of right completions**: every positive-length surviving path in a
string algebra admits a unique right completion modulo `I`. -/
theorem existsUnique_isRightCompletion (hA : IsStringAlgebra k Q I) {w : TotalPath Q}
    (hw_pos : 0 < w.2.2.length) (hw : (ofPath w : pathAlgebra k Q) ∉ I) :
    ∃! r : TotalPath Q, IsRightCompletion k Q I w r :=
  let ⟨r, hr⟩ := IsAdmissibleIdeal.exists_isRightCompletion hA.isAdmissible hw
  ⟨r, hr, fun _ hr' => hA.unique_isRightCompletion hw_pos hr' hr⟩

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- Every single arrow `a : v ⟶ w` in a string algebra admits a unique right completion modulo `I`.
-/
theorem existsUnique_isRightCompletion_ofHom (hA : IsStringAlgebra k Q I) {v w : Q} (a : v ⟶ w) :
    ∃! r : TotalPath Q, IsRightCompletion k Q I (TotalPath.ofHom a) r :=
  hA.existsUnique_isRightCompletion (by simp)
    (hA.isAdmissible.ofPath_notMem_of_length_lt_two (by simp))

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- For an arrow `a : v ⟶ w` with right completion `r` and `r.mul? (ofHom a) = some ar`, any path
`u` starting with `a` survives modulo `I` iff `u` is a prefix of `ar`. -/
theorem notMem_iff_isPrefix_of_isRightCompletion (hA : IsStringAlgebra k Q I)
    {v w : Q} (a : v ⟶ w) {r ar u : TotalPath Q}
    (hr : IsRightCompletion k Q I (TotalPath.ofHom a) r)
    (har : r.mul? (TotalPath.ofHom a) = some ar)
    (hu_first : PaperLib.Quiver.TotalPath.firstArrow? u = some ⟨v, w, a⟩) :
    (ofPath u : pathAlgebra k Q) ∉ I ↔ TotalPath.IsPrefix u ar := by
  obtain ⟨ar', har', har'_notMem, har'_max⟩ := isRightCompletion_iff.mp hr
  obtain rfl : ar' = ar := Option.some.inj (har'.symm.trans har)
  refine ⟨fun hu => ?_, fun hpre =>
    ofPath_notMem_of_isSubpath har'_notMem (TotalPath.isSubpath_of_isPrefix hpre)⟩
  obtain ⟨hu_fst, q, hu_eq, hu_mul⟩ :=
    PaperLib.Quiver.TotalPath.exists_toPath_comp_of_firstArrow?_eq_some hu_first
  let u' : TotalPath Q := ⟨w, u.2.1, q⟩
  have hcomp := hA.isPrefix_or_isPrefix_of_notMem_mul?
    (by rw [TotalPath.ofHom_def]; simp) hu_mul har hu har'_notMem
  rcases hcomp with hcu | hru'
  · obtain ⟨c, hc⟩ := TotalPath.isPrefix_iff.mp hcu
    refine TotalPath.isPrefix_iff.mpr ⟨c, ?_⟩
    have hassoc := TotalPath.mul?_assoc c u' (TotalPath.ofHom a)
    rw [hc, Option.bind_some, hu_mul, Option.bind_some] at hassoc
    exact hassoc.symm.trans har
  · by_cases h_eq : r = u'
    · subst h_eq
      obtain rfl : ar' = u := Option.some.inj (har.symm.trans hu_mul)
      exact TotalPath.IsPrefix.refl ar'
    · obtain ⟨z, b, hpre_b⟩ :=
        PaperLib.Quiver.TotalPath.exists_cons_isPrefix_of_isProperPrefix
          (PaperLib.Quiver.TotalPath.isProperPrefix_iff.mpr ⟨hru', h_eq⟩)
      obtain ⟨hw_ad, har_eq⟩ := TotalPath.mul?_eq_some_iff.mp har
      obtain ⟨ad, bd, qd⟩ := r; obtain ⟨ar1, ar2, arq⟩ := ar'; dsimp only [u'] at *
      obtain ⟨rfl, h1a⟩ := Sigma.mk.inj_iff.mp har_eq
      obtain ⟨rfl, h2a⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h1a); obtain rfl := eq_of_heq h2a
      obtain ⟨⟨uc, bc, qc⟩, hqc⟩ := TotalPath.isPrefix_iff.mp hpre_b
      obtain ⟨hz_uc, hqc_eq⟩ := TotalPath.mul?_eq_some_iff.mp hqc
      dsimp only at hz_uc hqc_eq; subst hz_uc
      obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.mp hqc_eq
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h1); obtain rfl := eq_of_heq h2
      have hsub : TotalPath.IsSubpath
          ⟨_, z, ((hw_ad ▸ (TotalPath.ofHom a).snd.snd).comp qd).cons b⟩ u :=
        TotalPath.isSubpath_of_isPrefix
          (TotalPath.isPrefix_iff.mpr ⟨⟨z, u.2.1, qc⟩, by
            rw [TotalPath.mul?_mk, Option.some.injEq]; conv_rhs => rw [hu_eq]
            simp only [Sigma.mk.injEq, TotalPath.ofHom_fst, true_and]
            revert hw_ad; generalize h_oa : TotalPath.ofHom a = oa
            rw [TotalPath.ofHom_def] at h_oa; subst h_oa; intros
            simpa only [← _root_.Quiver.Path.comp_toPath_eq_cons,
              _root_.Quiver.Path.comp_assoc] using HEq.rfl⟩)
      exact False.elim (ofPath_notMem_of_isSubpath hu hsub (har'_max b))

end IsStringAlgebra
end StringAlgebraProps

/-! ### Minimal annihilators -/

section MinimalAnnihilatorDef

variable (k : Type w) (Q : Type u) [Semiring k] [_root_.Quiver.{v} Q] [Finite Q]

/-- `IsMinimalAnnihilator k Q I w u` holds when `w` and `u` have positive length, `u.1 = w.2.1`,
`ofPath u ∉ I`, `u * w ∈ I`, and `u' * w ∉ I` for every proper prefix `u'` of `u`. -/
def IsMinimalAnnihilator (I : Ideal (pathAlgebra k Q)) (w u : TotalPath Q) : Prop :=
  0 < w.2.2.length ∧ 0 < u.2.2.length ∧ u.1 = w.2.1 ∧
    (ofPath u : pathAlgebra k Q) ∉ I ∧
    (∀ uw, u.mul? w = some uw → (ofPath uw : pathAlgebra k Q) ∈ I) ∧
    (∀ u', PaperLib.Quiver.TotalPath.IsProperPrefix u' u →
      ∀ uw', u'.mul? w = some uw' → (ofPath uw' : pathAlgebra k Q) ∉ I)

variable {k Q}

/-- Defining equation for `PaperLib.StringAlgebra.IsMinimalAnnihilator`. -/
theorem isMinimalAnnihilator_def (I : Ideal (pathAlgebra k Q)) (w u : TotalPath Q) :
    IsMinimalAnnihilator k Q I w u =
      (0 < w.2.2.length ∧ 0 < u.2.2.length ∧ u.1 = w.2.1 ∧
        (ofPath u : pathAlgebra k Q) ∉ I ∧
        (∀ uw, u.mul? w = some uw → (ofPath uw : pathAlgebra k Q) ∈ I) ∧
        (∀ u', PaperLib.Quiver.TotalPath.IsProperPrefix u' u →
          ∀ uw', u'.mul? w = some uw' → (ofPath uw' : pathAlgebra k Q) ∉ I)) := (rfl)

/-- Unfolding equivalence for `PaperLib.StringAlgebra.IsMinimalAnnihilator`. -/
theorem isMinimalAnnihilator_iff {I : Ideal (pathAlgebra k Q)}
    {w u : TotalPath Q} :
    IsMinimalAnnihilator k Q I w u ↔
      0 < w.2.2.length ∧ 0 < u.2.2.length ∧ u.1 = w.2.1 ∧
        (ofPath u : pathAlgebra k Q) ∉ I ∧
        (∀ uw, u.mul? w = some uw → (ofPath uw : pathAlgebra k Q) ∈ I) ∧
        (∀ u', PaperLib.Quiver.TotalPath.IsProperPrefix u' u →
          ∀ uw', u'.mul? w = some uw' → (ofPath uw' : pathAlgebra k Q) ∉ I) := Iff.rfl

/-- A path admitting a minimal annihilator has positive length. -/
theorem IsMinimalAnnihilator.length_left_pos {I : Ideal (pathAlgebra k Q)}
    {w u : TotalPath Q} (h : IsMinimalAnnihilator k Q I w u) : 0 < w.2.2.length := h.1

/-- Every minimal annihilator has positive length. -/
theorem IsMinimalAnnihilator.length_right_pos {I : Ideal (pathAlgebra k Q)}
    {w u : TotalPath Q} (h : IsMinimalAnnihilator k Q I w u) : 0 < u.2.2.length := h.2.1

/-- A minimal annihilator for `w` starts at the target vertex of `w`. -/
theorem IsMinimalAnnihilator.fst_eq {I : Ideal (pathAlgebra k Q)}
    {w u : TotalPath Q} (h : IsMinimalAnnihilator k Q I w u) : u.1 = w.2.1 := h.2.2.1

/-- Every minimal annihilator survives modulo `I`. -/
theorem IsMinimalAnnihilator.ofPath_notMem {I : Ideal (pathAlgebra k Q)}
    {w u : TotalPath Q} (h : IsMinimalAnnihilator k Q I w u) :
    (ofPath u : pathAlgebra k Q) ∉ I := h.2.2.2.1

/-- Short-kernel criterion: if `w` is a surviving positive-length path and `w.cons a ∈ I` for an
arrow `a : w.2.1 ⟶ v` with `ofHom a ∉ I`, then `ofHom a` is a minimal annihilator for `w`. -/
theorem IsMinimalAnnihilator.ofHom_of_mem {I : Ideal (pathAlgebra k Q)}
    {w : TotalPath Q} (hw_pos : 0 < w.2.2.length)
    (hw : (ofPath w : pathAlgebra k Q) ∉ I) {v : Q} (a : w.2.1 ⟶ v)
    (ha : (ofPath (TotalPath.ofHom a) : pathAlgebra k Q) ∉ I)
    (hwa : (ofPath ⟨w.1, v, w.2.2.cons a⟩ : pathAlgebra k Q) ∈ I) :
    IsMinimalAnnihilator k Q I w (TotalPath.ofHom a) := by
  refine ⟨hw_pos, by simp, ?_, ha, ?_, ?_⟩
  · rw [TotalPath.ofHom_fst]
  · intro uw hmul
    obtain ⟨aw, bw, pw⟩ := w
    dsimp only at a hwa hmul ⊢
    rw [TotalPath.ofHom_def, TotalPath.mul?_mk, Option.some.injEq] at hmul
    subst hmul
    exact hwa
  · intro u' hu' uw' hmul'
    obtain rfl := PaperLib.Quiver.TotalPath.eq_nil_of_isProperPrefix_ofHom a hu'
    rw [TotalPath.nil_mul?, Option.some.injEq] at hmul'
    subst hmul'
    exact hw

/-- If `w.cons a ∈ I`, any minimal annihilator `u` for `w` starting with `a` equals `ofHom a`. -/
theorem IsMinimalAnnihilator.eq_ofHom_of_firstArrow?_eq {I : Ideal (pathAlgebra k Q)}
    {w u : TotalPath Q} (hu : IsMinimalAnnihilator k Q I w u) {v : Q} (a : w.2.1 ⟶ v)
    (hu_first : PaperLib.Quiver.TotalPath.firstArrow? u = some ⟨w.2.1, v, a⟩)
    (hwa : (ofPath ⟨w.1, v, w.2.2.cons a⟩ : pathAlgebra k Q) ∈ I) :
    u = TotalPath.ofHom a := by
  by_contra hne
  obtain ⟨_, _, _, _, _, hmin⟩ := hu
  obtain ⟨_, q, _, hu_mul⟩ :=
    PaperLib.Quiver.TotalPath.exists_toPath_comp_of_firstArrow?_eq_some hu_first
  have hpre : TotalPath.IsPrefix (TotalPath.ofHom a) u :=
    TotalPath.isPrefix_iff.mpr ⟨⟨v, u.2.1, q⟩, hu_mul⟩
  have hwa_mul : (TotalPath.ofHom a).mul? w = some ⟨w.1, v, w.2.2.cons a⟩ := by
    obtain ⟨aw, bw, pw⟩ := w
    dsimp only at a hwa ⊢
    rw [TotalPath.ofHom_def, TotalPath.mul?_mk]; rfl
  exact hmin (TotalPath.ofHom a)
    (PaperLib.Quiver.TotalPath.isProperPrefix_iff.mpr ⟨hpre, Ne.symm hne⟩)
    ⟨w.1, v, w.2.2.cons a⟩ hwa_mul hwa

end MinimalAnnihilatorDef

section MinimalAnnihilatorString

variable {k : Type w} {Q : Type u} [Field k] [_root_.Quiver.{v} Q] [Finite Q]
variable [∀ a b : Q, Finite (a ⟶ b)]
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

namespace IsStringAlgebra

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- **First-arrow injectivity of minimal annihilators**: in a string algebra, two minimal
annihilators for `w` with the same first arrow are equal. -/
theorem isMinimalAnnihilator_unique_of_firstArrow?_eq (hA : IsStringAlgebra k Q I)
    {w u₁ u₂ : TotalPath Q}
    (hu₁ : IsMinimalAnnihilator k Q I w u₁) (hu₂ : IsMinimalAnnihilator k Q I w u₂)
    (hfirst : PaperLib.Quiver.TotalPath.firstArrow? u₁ =
      PaperLib.Quiver.TotalPath.firstArrow? u₂) : u₁ = u₂ := by
  obtain ⟨hw_pos, hu₁_pos, hu₁_fst, hu₁_notMem, hu₁_mem, hu₁_min⟩ := hu₁
  obtain ⟨_, hu₂_pos, hu₂_fst, hu₂_notMem, hu₂_mem, hu₂_min⟩ := hu₂
  obtain ⟨z, a, q₁, hu₁_eq, _⟩ := PaperLib.Quiver.TotalPath.exists_toPath_comp_of_length_pos hu₁_pos
  have hf₁ : PaperLib.Quiver.TotalPath.firstArrow? u₁ = some ⟨u₁.1, z, a⟩ := by
    conv_lhs => rw [hu₁_eq]
    rw [PaperLib.Quiver.TotalPath.firstArrow?_mk, PaperLib.Quiver.Path.firstArrow?_toPath_comp,
      Option.map_some]
  let a' : w.2.1 ⟶ z := hu₁_fst ▸ a
  have hf₁' : PaperLib.Quiver.TotalPath.firstArrow? u₁ = some ⟨w.2.1, z, a'⟩ := by
    rcases u₁ with ⟨u₁_s, u₁_t, pu₁⟩; dsimp only [a'] at hu₁_fst hf₁ ⊢; subst hu₁_fst; exact hf₁
  have hf₂' : PaperLib.Quiver.TotalPath.firstArrow? u₂ = some ⟨w.2.1, z, a'⟩ :=
    hfirst.symm.trans hf₁'
  by_cases hwa : (ofPath ⟨w.1, z, w.2.2.cons a'⟩ : pathAlgebra k Q) ∈ I
  · exact (IsMinimalAnnihilator.eq_ofHom_of_firstArrow?_eq
        ⟨hw_pos, hu₁_pos, hu₁_fst, hu₁_notMem, hu₁_mem, hu₁_min⟩ a' hf₁' hwa).trans
      (IsMinimalAnnihilator.eq_ofHom_of_firstArrow?_eq
        ⟨hw_pos, hu₂_pos, hu₂_fst, hu₂_notMem, hu₂_mem, hu₂_min⟩ a' hf₂' hwa).symm
  · have hu₁_gt1 : 1 < u₁.2.2.length := by
      by_contra hle
      have hu₁_atom : u₁ = TotalPath.ofHom a' := by
        obtain ⟨_, q₁', hu₁_eq', _⟩ :=
          PaperLib.Quiver.TotalPath.exists_toPath_comp_of_firstArrow?_eq_some hf₁'
        have hlen_q : q₁'.length = 0 := by
          have := congrArg (fun x : TotalPath Q => x.2.2.length) hu₁_eq'
          simp [_root_.Quiver.Path.length_comp, _root_.Quiver.Hom.toPath] at this; omega
        obtain rfl := q₁'.eq_of_length_zero hlen_q
        obtain rfl := q₁'.eq_nil_of_length_zero hlen_q
        rw [TotalPath.ofHom_def]; exact hu₁_eq'
      rw [hu₁_atom] at hu₁_mem
      obtain ⟨aw, bw, pw⟩ := w; dsimp only at a' hwa hu₁_mem
      apply hwa; apply hu₁_mem ⟨aw, z, pw.cons a'⟩
      rw [TotalPath.ofHom_def, TotalPath.mul?_mk]; rfl
    have hu₂_gt1 : 1 < u₂.2.2.length := by
      by_contra hle
      have hu₂_atom : u₂ = TotalPath.ofHom a' := by
        obtain ⟨_, q₂', hu₂_eq', _⟩ :=
          PaperLib.Quiver.TotalPath.exists_toPath_comp_of_firstArrow?_eq_some hf₂'
        have hlen_q : q₂'.length = 0 := by
          have := congrArg (fun x : TotalPath Q => x.2.2.length) hu₂_eq'
          simp [_root_.Quiver.Path.length_comp, _root_.Quiver.Hom.toPath] at this; omega
        obtain rfl := q₂'.eq_of_length_zero hlen_q
        obtain rfl := q₂'.eq_nil_of_length_zero hlen_q
        rw [TotalPath.ofHom_def]; exact hu₂_eq'
      rw [hu₂_atom] at hu₂_mem
      obtain ⟨aw, bw, pw⟩ := w; dsimp only at a' hwa hu₂_mem
      apply hwa; apply hu₂_mem ⟨aw, z, pw.cons a'⟩
      rw [TotalPath.ofHom_def, TotalPath.mul?_mk]; rfl
    obtain ⟨y₁, r₁', b₁, hu₁_cons, _⟩ := PaperLib.Quiver.TotalPath.exists_cons_of_length_pos hu₁_pos
    obtain ⟨y₂, r₂', b₂, hu₂_cons, _⟩ := PaperLib.Quiver.TotalPath.exists_cons_of_length_pos hu₂_pos
    let p₁ : TotalPath Q := ⟨u₁.1, y₁, r₁'⟩
    let p₂ : TotalPath Q := ⟨u₂.1, y₂, r₂'⟩
    have hp₁_pos : 0 < p₁.2.2.length := by
      have := congrArg (fun x : TotalPath Q => x.2.2.length) hu₁_cons
      simp [p₁] at this ⊢; omega
    have hp₂_pos : 0 < p₂.2.2.length := by
      have := congrArg (fun x : TotalPath Q => x.2.2.length) hu₂_cons
      simp [p₂] at this ⊢; omega
    have hp₁_prop : PaperLib.Quiver.TotalPath.IsProperPrefix p₁ u₁ :=
      PaperLib.Quiver.TotalPath.isProperPrefix_iff_length_lt.mpr
        ⟨TotalPath.isPrefix_iff.mpr ⟨TotalPath.ofHom b₁, by
          rw [TotalPath.ofHom_def, TotalPath.mul?_mk, Option.some.injEq]
          exact hu₁_cons.symm⟩,
        by have := congrArg (fun x : TotalPath Q => x.2.2.length) hu₁_cons
           simp [p₁] at this ⊢; omega⟩
    have hp₂_prop : PaperLib.Quiver.TotalPath.IsProperPrefix p₂ u₂ :=
      PaperLib.Quiver.TotalPath.isProperPrefix_iff_length_lt.mpr
        ⟨TotalPath.isPrefix_iff.mpr ⟨TotalPath.ofHom b₂, by
          rw [TotalPath.ofHom_def, TotalPath.mul?_mk, Option.some.injEq]
          exact hu₂_cons.symm⟩,
        by have := congrArg (fun x : TotalPath Q => x.2.2.length) hu₂_cons
           simp [p₂] at this ⊢; omega⟩
    let p₁w : TotalPath Q := ⟨w.1, y₁, (hu₁_fst.symm ▸ w.2.2).comp r₁'⟩
    let p₂w : TotalPath Q := ⟨w.1, y₂, (hu₂_fst.symm ▸ w.2.2).comp r₂'⟩
    have hp₁_mul : p₁.mul? w = some p₁w :=
      TotalPath.mul?_eq_some_iff.mpr ⟨hu₁_fst.symm, rfl⟩
    have hp₂_mul : p₂.mul? w = some p₂w :=
      TotalPath.mul?_eq_some_iff.mpr ⟨hu₂_fst.symm, rfl⟩
    have hp_cmp := hA.isPrefix_or_isPrefix_of_notMem_mul? hw_pos hp₁_mul hp₂_mul
      (hu₁_min p₁ hp₁_prop p₁w hp₁_mul) (hu₂_min p₂ hp₂_prop p₂w hp₂_mul)
    have hp_eq : p₁ = p₂ := by
      rcases hp_cmp with h12 | h21
      · by_contra hne
        obtain ⟨z', c, hc_pre⟩ :=
          PaperLib.Quiver.TotalPath.exists_cons_isPrefix_of_isProperPrefix
            (PaperLib.Quiver.TotalPath.isProperPrefix_iff.mpr ⟨h12, hne⟩)
        have hc_notMem : (ofPath ⟨p₁.1, z', p₁.2.2.cons c⟩ : pathAlgebra k Q) ∉ I :=
          ofPath_notMem_of_isSubpath hu₂_notMem
            (TotalPath.isSubpath_of_isPrefix
              (hc_pre.trans (PaperLib.Quiver.TotalPath.isProperPrefix_iff.mp hp₂_prop).1))
        have hb₁_notMem : (ofPath ⟨p₁.1, u₁.2.1, p₁.2.2.cons b₁⟩ : pathAlgebra k Q) ∉ I := by
          have : (⟨p₁.1, u₁.2.1, p₁.2.2.cons b₁⟩ : TotalPath Q) = u₁ := hu₁_cons.symm
          rw [this]; exact hu₁_notMem
        have hcb := hA.notMem_cons_unique hp₁_pos c b₁ hc_notMem hb₁_notMem
        obtain ⟨rfl, hcb'⟩ := Sigma.mk.inj hcb
        have hcb_eq : c = b₁ := eq_of_heq hcb'
        subst hcb_eq
        have hu₁_pre_p₂ : TotalPath.IsPrefix u₁ p₂ := by
          have : (⟨p₁.1, u₁.2.1, p₁.2.2.cons c⟩ : TotalPath Q) = u₁ := hu₁_cons.symm
          rwa [this] at hc_pre
        have hu₁_prop_u₂ : PaperLib.Quiver.TotalPath.IsProperPrefix u₁ u₂ :=
          PaperLib.Quiver.TotalPath.isProperPrefix_iff_length_lt.mpr
            ⟨hu₁_pre_p₂.trans (PaperLib.Quiver.TotalPath.isProperPrefix_iff.mp hp₂_prop).1,
              Nat.lt_of_le_of_lt
                (TotalPath.isSubpath_of_isPrefix hu₁_pre_p₂).length_le
                (PaperLib.Quiver.TotalPath.isProperPrefix_iff_length_lt.mp hp₂_prop).2⟩
        let u₁w : TotalPath Q := ⟨w.1, u₁.2.1, (hu₁_fst.symm ▸ w.2.2).comp u₁.2.2⟩
        have hu₁_mul : u₁.mul? w = some u₁w :=
          TotalPath.mul?_eq_some_iff.mpr ⟨hu₁_fst.symm, rfl⟩
        exact hu₂_min u₁ hu₁_prop_u₂ u₁w hu₁_mul (hu₁_mem u₁w hu₁_mul)
      · by_contra hne
        obtain ⟨z', c, hc_pre⟩ :=
          PaperLib.Quiver.TotalPath.exists_cons_isPrefix_of_isProperPrefix
            (PaperLib.Quiver.TotalPath.isProperPrefix_iff.mpr ⟨h21, Ne.symm hne⟩)
        have hc_notMem : (ofPath ⟨p₂.1, z', p₂.2.2.cons c⟩ : pathAlgebra k Q) ∉ I :=
          ofPath_notMem_of_isSubpath hu₁_notMem
            (TotalPath.isSubpath_of_isPrefix
              (hc_pre.trans (PaperLib.Quiver.TotalPath.isProperPrefix_iff.mp hp₁_prop).1))
        have hb₂_notMem : (ofPath ⟨p₂.1, u₂.2.1, p₂.2.2.cons b₂⟩ : pathAlgebra k Q) ∉ I := by
          have : (⟨p₂.1, u₂.2.1, p₂.2.2.cons b₂⟩ : TotalPath Q) = u₂ := hu₂_cons.symm
          rw [this]; exact hu₂_notMem
        have hcb := hA.notMem_cons_unique hp₂_pos c b₂ hc_notMem hb₂_notMem
        obtain ⟨rfl, hcb'⟩ := Sigma.mk.inj hcb
        have hcb_eq : c = b₂ := eq_of_heq hcb'
        subst hcb_eq
        have hu₂_pre_p₁ : TotalPath.IsPrefix u₂ p₁ := by
          have : (⟨p₂.1, u₂.2.1, p₂.2.2.cons c⟩ : TotalPath Q) = u₂ := hu₂_cons.symm
          rwa [this] at hc_pre
        have hu₂_prop_u₁ : PaperLib.Quiver.TotalPath.IsProperPrefix u₂ u₁ :=
          PaperLib.Quiver.TotalPath.isProperPrefix_iff_length_lt.mpr
            ⟨hu₂_pre_p₁.trans (PaperLib.Quiver.TotalPath.isProperPrefix_iff.mp hp₁_prop).1,
              Nat.lt_of_le_of_lt
                (TotalPath.isSubpath_of_isPrefix hu₂_pre_p₁).length_le
                (PaperLib.Quiver.TotalPath.isProperPrefix_iff_length_lt.mp hp₁_prop).2⟩
        let u₂w : TotalPath Q := ⟨w.1, u₂.2.1, (hu₂_fst.symm ▸ w.2.2).comp u₂.2.2⟩
        have hu₂_mul : u₂.mul? w = some u₂w :=
          TotalPath.mul?_eq_some_iff.mpr ⟨hu₂_fst.symm, rfl⟩
        exact hu₁_min u₂ hu₂_prop_u₁ u₂w hu₂_mul (hu₂_mem u₂w hu₂_mul)
    rcases u₁, u₂ with ⟨⟨u₁_s, u₁_t, pu₁⟩, ⟨u₂_s, u₂_t, pu₂⟩⟩
    dsimp only [p₁, p₂] at hp_eq hu₁_cons hu₂_cons hp₁_pos
    obtain ⟨rfl, h2'⟩ := Sigma.mk.inj hp_eq
    obtain ⟨rfl, hr_heq⟩ := Sigma.mk.inj (eq_of_heq h2')
    have hr_eq : r₁' = r₂' := eq_of_heq hr_heq
    subst hr_eq
    have hb₁_notMem : (ofPath ⟨u₁_s, u₁_t, r₁'.cons b₁⟩ : pathAlgebra k Q) ∉ I := by
      rw [← hu₁_cons]; exact hu₁_notMem
    have hb₂_notMem : (ofPath ⟨u₁_s, u₂_t, r₁'.cons b₂⟩ : pathAlgebra k Q) ∉ I := by
      rw [← hu₂_cons]; exact hu₂_notMem
    have hb_eq := hA.notMem_cons_unique (w := ⟨u₁_s, y₁, r₁'⟩) hp₁_pos b₁ b₂ hb₁_notMem hb₂_notMem
    obtain ⟨rfl, hb_heq⟩ := Sigma.mk.inj hb_eq
    have hb_eq' : b₁ = b₂ := eq_of_heq hb_heq
    subst hb_eq'
    exact hu₁_cons.trans hu₂_cons.symm

omit [∀ a b : Q, Finite (a ⟶ b)] in
private theorem exists_min_length_prefix_annihilator
    {w q : TotalPath Q} (hw_pos : 0 < w.2.2.length)
    (hw : (ofPath w : pathAlgebra k Q) ∉ I)
    (hq : (ofPath q : pathAlgebra k Q) ∉ I)
    (hq_fst : q.1 = w.2.1)
    (hqw : ∀ qw, q.mul? w = some qw → (ofPath qw : pathAlgebra k Q) ∈ I) :
    ∃ u : TotalPath Q,
      IsMinimalAnnihilator k Q I w u ∧ TotalPath.IsPrefix u q := by
  classical
  let P (n : ℕ) : Prop :=
    ∃ u : TotalPath Q, TotalPath.IsPrefix u q ∧ u.2.2.length = n ∧
      ∀ uw, u.mul? w = some uw → (ofPath uw : pathAlgebra k Q) ∈ I
  have hP_ex : ∃ n, P n := ⟨q.2.2.length, q, TotalPath.IsPrefix.refl q, rfl, hqw⟩
  obtain ⟨u, hu_pre, hu_len, hu_mem⟩ := Nat.find_spec hP_ex
  have hu_notMem : (ofPath u : pathAlgebra k Q) ∉ I :=
    ofPath_notMem_of_isSubpath hq (TotalPath.isSubpath_of_isPrefix hu_pre)
  have hu_fst : u.1 = w.2.1 := by
    obtain ⟨c, hc⟩ := TotalPath.isPrefix_iff.mp hu_pre
    exact (TotalPath.fst_of_mul?_eq_some hc).symm.trans hq_fst
  have hu_pos : 0 < u.2.2.length := by
    by_contra h0
    have hu_nil : u = TotalPath.nil w.2.1 := by
      rw [TotalPath.nil_def]
      exact TotalPath.eq_nil_iff.mpr ⟨hu_fst, by omega⟩
    rw [hu_nil] at hu_mem
    exact hw (hu_mem w (TotalPath.nil_mul? w))
  refine ⟨u, ⟨hw_pos, hu_pos, hu_fst, hu_notMem, hu_mem, ?_⟩, hu_pre⟩
  intro u' hu'_prop uw' hmul' hmem'
  have hu'_lt : u'.2.2.length < Nat.find hP_ex := by
    rw [← hu_len]; exact (PaperLib.Quiver.TotalPath.isProperPrefix_iff_length_lt.mp hu'_prop).2
  exact Nat.find_min hP_ex hu'_lt
    ⟨u', (PaperLib.Quiver.TotalPath.isProperPrefix_iff.mp hu'_prop).1.trans hu_pre, rfl,
      fun uw'' hmul'' => by
        obtain rfl : uw'' = uw' := Option.some.inj (hmul''.symm.trans hmul'); exact hmem'⟩

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- **Prefix characterization of annihilating extensions**: for a minimal annihilator `u` of `w`
and a surviving path `q` with the same first arrow as `u`, `q` annihilates `w` on the left iff `u`
is a prefix of `q`. -/
theorem mem_iff_isPrefix_of_isMinimalAnnihilator (hA : IsStringAlgebra k Q I)
    {w u q : TotalPath Q} (hu : IsMinimalAnnihilator k Q I w u)
    (hq : (ofPath q : pathAlgebra k Q) ∉ I)
    (hfirst : PaperLib.Quiver.TotalPath.firstArrow? q = PaperLib.Quiver.TotalPath.firstArrow? u) :
    (∀ qw, q.mul? w = some qw → (ofPath qw : pathAlgebra k Q) ∈ I) ↔
      TotalPath.IsPrefix u q := by
  obtain ⟨hw_pos, hu_pos, hu_fst, hu_notMem, hu_mem, hu_min⟩ := hu
  let uw : TotalPath Q := ⟨w.1, u.2.1, (hu_fst.symm ▸ w.2.2).comp u.2.2⟩
  have hu_mul : u.mul? w = some uw := TotalPath.mul?_eq_some_iff.mpr ⟨hu_fst.symm, rfl⟩
  have huw_mem : (ofPath uw : pathAlgebra k Q) ∈ I := hu_mem uw hu_mul
  refine ⟨fun hqw => ?_, fun hpre qw hqw => ?_⟩
  · obtain ⟨z, a, q', hu_eq, _⟩ := PaperLib.Quiver.TotalPath.exists_toPath_comp_of_length_pos hu_pos
    have huf : PaperLib.Quiver.TotalPath.firstArrow? u = some ⟨u.1, z, a⟩ := by
      conv_lhs => rw [hu_eq]
      rw [PaperLib.Quiver.TotalPath.firstArrow?_mk, PaperLib.Quiver.Path.firstArrow?_toPath_comp,
        Option.map_some]
    let a' : w.2.1 ⟶ z := hu_fst ▸ a
    have huf' : PaperLib.Quiver.TotalPath.firstArrow? u = some ⟨w.2.1, z, a'⟩ := by
      rcases u with ⟨u_s, u_t, pu⟩; dsimp only [a'] at hu_fst huf ⊢; subst hu_fst; exact huf
    obtain ⟨hq_fst, q_tail, _, hq_mul⟩ :=
      PaperLib.Quiver.TotalPath.exists_toPath_comp_of_firstArrow?_eq_some (hfirst.trans huf')
    by_cases hw : (ofPath w : pathAlgebra k Q) ∈ I
    · have hwa_mem : (ofPath ⟨w.1, z, w.2.2.cons a'⟩ : pathAlgebra k Q) ∈ I :=
        ofPath_mem_of_isSubpath hw (TotalPath.isSubpath_of_isPrefix
          (TotalPath.isPrefix_iff.mpr ⟨TotalPath.ofHom a', by
            obtain ⟨aw, bw, pw⟩ := w; dsimp only at a' hw ⊢
            rw [TotalPath.ofHom_def, TotalPath.mul?_mk]; rfl⟩))
      have hu_eq_a : u = TotalPath.ofHom a' :=
        IsMinimalAnnihilator.eq_ofHom_of_firstArrow?_eq
          ⟨hw_pos, hu_pos, hu_fst, hu_notMem, hu_mem, hu_min⟩ a' huf' hwa_mem
      rw [hu_eq_a]
      exact TotalPath.isPrefix_iff.mpr ⟨⟨z, q.2.1, q_tail⟩, hq_mul⟩
    · obtain ⟨u₀, hu₀, hu₀_pre⟩ :=
        exists_min_length_prefix_annihilator hw_pos hw hq hq_fst hqw
      have hu₀_first :
          PaperLib.Quiver.TotalPath.firstArrow? u₀ = PaperLib.Quiver.TotalPath.firstArrow? u :=
        (PaperLib.Quiver.TotalPath.firstArrow?_eq_of_isPrefix hu₀.2.1 hu₀_pre).symm.trans hfirst
      obtain rfl := hA.isMinimalAnnihilator_unique_of_firstArrow?_eq
        ⟨hw_pos, hu_pos, hu_fst, hu_notMem, hu_mem, hu_min⟩ hu₀ hu₀_first.symm
      exact hu₀_pre
  · obtain ⟨c, hc⟩ := TotalPath.isPrefix_iff.mp hpre
    have hassoc := TotalPath.mul?_assoc c u w
    rw [hc, Option.bind_some, hqw, hu_mul, Option.bind_some] at hassoc
    exact ofPath_mem_of_isSubpath huw_mem
      (TotalPath.isSubpath_of_isPrefix (TotalPath.isPrefix_iff.mpr ⟨c, hassoc.symm⟩))

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- **Existence and uniqueness of minimal annihilators with prescribed first arrow**: if `w` is a
surviving positive-length path and some surviving path starting with `a : w.2.1 ⟶ v` annihilates
`w`, there is a unique minimal annihilator for `w` starting with `a`. -/
theorem exists_isMinimalAnnihilator_of_exists_mem (hA : IsStringAlgebra k Q I)
    {w : TotalPath Q} (hw_pos : 0 < w.2.2.length)
    (hw : (ofPath w : pathAlgebra k Q) ∉ I) {v : Q} (a : w.2.1 ⟶ v)
    (hex : ∃ q : TotalPath Q,
      (ofPath q : pathAlgebra k Q) ∉ I ∧
      PaperLib.Quiver.TotalPath.firstArrow? q = some ⟨w.2.1, v, a⟩ ∧
      ∀ qw, q.mul? w = some qw → (ofPath qw : pathAlgebra k Q) ∈ I) :
    ∃! u : TotalPath Q,
      IsMinimalAnnihilator k Q I w u ∧
        PaperLib.Quiver.TotalPath.firstArrow? u = some ⟨w.2.1, v, a⟩ := by
  obtain ⟨q, hq, hq_first, hqw⟩ := hex
  obtain ⟨hq_fst, _, _, _⟩ :=
    PaperLib.Quiver.TotalPath.exists_toPath_comp_of_firstArrow?_eq_some hq_first
  obtain ⟨u, hu, hu_pre⟩ := exists_min_length_prefix_annihilator hw_pos hw hq hq_fst hqw
  have hu_first : PaperLib.Quiver.TotalPath.firstArrow? u = some ⟨w.2.1, v, a⟩ :=
    (PaperLib.Quiver.TotalPath.firstArrow?_eq_of_isPrefix hu.2.1 hu_pre).symm.trans hq_first
  exact ⟨u, ⟨hu, hu_first⟩, fun u' ⟨hu', hu'_first⟩ =>
    hA.isMinimalAnnihilator_unique_of_firstArrow?_eq hu' hu (hu'_first.trans hu_first.symm)⟩

omit [∀ a b : Q, Finite (a ⟶ b)] [I.IsTwoSided] in
private theorem exists_outArrow_of_isMinimalAnnihilator {w u : TotalPath Q}
    (hu : IsMinimalAnnihilator k Q I w u) :
    ∃ α : Σ v : Q, w.2.1 ⟶ v, PaperLib.Quiver.TotalPath.firstArrow? u = some ⟨w.2.1, α.1, α.2⟩ := by
  obtain ⟨_, hu_pos, hu_fst, _, _, _⟩ := hu
  obtain ⟨z, a, _, hu_eq, _⟩ := PaperLib.Quiver.TotalPath.exists_toPath_comp_of_length_pos hu_pos
  have hf : PaperLib.Quiver.TotalPath.firstArrow? u = some ⟨u.1, z, a⟩ := by
    conv_lhs => rw [hu_eq]
    rw [PaperLib.Quiver.TotalPath.firstArrow?_mk, PaperLib.Quiver.Path.firstArrow?_toPath_comp,
      Option.map_some]
  let a' : w.2.1 ⟶ z := hu_fst ▸ a
  refine ⟨⟨z, a'⟩, ?_⟩
  rcases u with ⟨u_s, u_t, pu⟩; dsimp only [a'] at hu_fst hf ⊢; subst hu_fst; exact hf

/-- In a string algebra over a quiver with finite hom-sets, the set of minimal annihilators of
`w` is finite. -/
theorem finite_isMinimalAnnihilator (hA : IsStringAlgebra k Q I) (w : TotalPath Q) :
    {u : TotalPath Q | IsMinimalAnnihilator k Q I w u}.Finite := by
  classical
  let f : {u : TotalPath Q | IsMinimalAnnihilator k Q I w u} → Σ v : Q, w.2.1 ⟶ v :=
    fun u => Classical.choose (exists_outArrow_of_isMinimalAnnihilator u.2)
  have hf_spec (u : {u : TotalPath Q | IsMinimalAnnihilator k Q I w u}) :
      PaperLib.Quiver.TotalPath.firstArrow? u.1 = some ⟨w.2.1, (f u).1, (f u).2⟩ :=
    Classical.choose_spec (exists_outArrow_of_isMinimalAnnihilator u.2)
  have hf_inj : Function.Injective f := fun u₁ u₂ h => Subtype.ext <|
    hA.isMinimalAnnihilator_unique_of_firstArrow?_eq u₁.2 u₂.2
      ((hf_spec u₁).trans ((congrArg (fun α : Σ v : Q, w.2.1 ⟶ v =>
        (some ⟨w.2.1, α.1, α.2⟩ : Option (_root_.Quiver.Total Q))) h).trans (hf_spec u₂).symm))
  have : Finite {u : TotalPath Q | IsMinimalAnnihilator k Q I w u} :=
    Finite.of_injective f hf_inj
  exact Set.toFinite _

/-- In a string algebra over a quiver with finite hom-sets, every path `w` admits at most `2`
minimal annihilators. -/
theorem card_isMinimalAnnihilator_le_two (hA : IsStringAlgebra k Q I) (w : TotalPath Q) :
    Nat.card {u : TotalPath Q | IsMinimalAnnihilator k Q I w u} ≤ 2 := by
  classical
  let f : {u : TotalPath Q | IsMinimalAnnihilator k Q I w u} → Σ v : Q, w.2.1 ⟶ v :=
    fun u => Classical.choose (exists_outArrow_of_isMinimalAnnihilator u.2)
  have hf_spec (u : {u : TotalPath Q | IsMinimalAnnihilator k Q I w u}) :
      PaperLib.Quiver.TotalPath.firstArrow? u.1 = some ⟨w.2.1, (f u).1, (f u).2⟩ :=
    Classical.choose_spec (exists_outArrow_of_isMinimalAnnihilator u.2)
  have hf_inj : Function.Injective f := fun u₁ u₂ h => Subtype.ext <|
    hA.isMinimalAnnihilator_unique_of_firstArrow?_eq u₁.2 u₂.2
      ((hf_spec u₁).trans ((congrArg (fun α : Σ v : Q, w.2.1 ⟶ v =>
        (some ⟨w.2.1, α.1, α.2⟩ : Option (_root_.Quiver.Total Q))) h).trans (hf_spec u₂).symm))
  have : Finite {u : TotalPath Q | IsMinimalAnnihilator k Q I w u} :=
    Finite.of_injective f hf_inj
  let _ := Fintype.ofFinite {u : TotalPath Q | IsMinimalAnnihilator k Q I w u}
  let _ := Fintype.ofFinite (Σ v : Q, w.2.1 ⟶ v)
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective f hf_inj).trans
    (by simpa [Nat.card_eq_fintype_card] using hA.out_le_two w.2.1)

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- **Short-kernel dichotomy**: for a positive-length surviving path `w` in a string algebra and
two distinct outgoing arrows `a₁, a₂` from `w.2.1`, at least one of `ofHom a₁` or `ofHom a₂` is a
minimal annihilator for `w`. -/
theorem exists_short_isMinimalAnnihilator_of_ne (hA : IsStringAlgebra k Q I)
    {w : TotalPath Q} (hw_pos : 0 < w.2.2.length)
    (hw : (ofPath w : pathAlgebra k Q) ∉ I)
    {v₁ v₂ : Q} (a₁ : w.2.1 ⟶ v₁) (a₂ : w.2.1 ⟶ v₂)
    (hne : (⟨v₁, a₁⟩ : Σ v : Q, w.2.1 ⟶ v) ≠ ⟨v₂, a₂⟩) :
    IsMinimalAnnihilator k Q I w (TotalPath.ofHom a₁) ∨
      IsMinimalAnnihilator k Q I w (TotalPath.ofHom a₂) := by
  by_cases h₁ : (ofPath ⟨w.1, v₁, w.2.2.cons a₁⟩ : pathAlgebra k Q) ∈ I
  · left
    exact IsMinimalAnnihilator.ofHom_of_mem hw_pos hw a₁
      (hA.isAdmissible.ofPath_notMem_of_length_lt_two (by simp)) h₁
  · right
    by_cases h₂ : (ofPath ⟨w.1, v₂, w.2.2.cons a₂⟩ : pathAlgebra k Q) ∈ I
    · exact IsMinimalAnnihilator.ofHom_of_mem hw_pos hw a₂
        (hA.isAdmissible.ofPath_notMem_of_length_lt_two (by simp)) h₂
    · exact False.elim (hne (hA.notMem_cons_unique hw_pos a₁ a₂ h₁ h₂))

end IsStringAlgebra

namespace IsFiniteStringAlgebra

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- In a finite string algebra, the set of minimal annihilators of `w` is finite. -/
theorem finite_isMinimalAnnihilator (hA : IsFiniteStringAlgebra k Q I) (w : TotalPath Q) :
    {u : TotalPath Q | IsMinimalAnnihilator k Q I w u}.Finite := by
  have : ∀ a b : Q, Finite (a ⟶ b) := hA.finite_hom
  exact hA.toIsStringAlgebra.finite_isMinimalAnnihilator w

omit [∀ a b : Q, Finite (a ⟶ b)] in
/-- In a finite string algebra, every path `w` admits at most `2` minimal annihilators. -/
theorem card_isMinimalAnnihilator_le_two (hA : IsFiniteStringAlgebra k Q I) (w : TotalPath Q) :
    Nat.card {u : TotalPath Q | IsMinimalAnnihilator k Q I w u} ≤ 2 := by
  have : ∀ a b : Q, Finite (a ⟶ b) := hA.finite_hom
  exact hA.toIsStringAlgebra.card_isMinimalAnnihilator_le_two w

end IsFiniteStringAlgebra

end MinimalAnnihilatorString

/-! ### Concrete cyclic string algebra witness -/

namespace StringAlgebraWitness

open _root_.Quiver

/-- Two-vertex quiver carrier `{v₀, v₁}` for a directed two-cycle string algebra. -/
inductive TwoCycleQuiver : Type
  | /-- First vertex `v₀`. -/ v₀ | /-- Second vertex `v₁`. -/ v₁
  deriving DecidableEq

/-- Arrows of `TwoCycleQuiver`: `a : v₀ ⟶ v₁` and `b : v₁ ⟶ v₀`. -/
inductive TwoCycleArrow : TwoCycleQuiver → TwoCycleQuiver → Type
  | /-- Forward arrow `a : v₀ ⟶ v₁`. -/ a : TwoCycleArrow .v₀ .v₁
  | /-- Return arrow `b : v₁ ⟶ v₀`. -/ b : TwoCycleArrow .v₁ .v₀
  deriving DecidableEq

instance instFintypeTwoCycleQuiver : Fintype TwoCycleQuiver :=
  ⟨{.v₀, .v₁}, by rintro (_ | _) <;> simp⟩

instance instQuiverTwoCycleQuiver : Quiver TwoCycleQuiver := ⟨TwoCycleArrow⟩

/-- The arrow `a : v₀ ⟶ v₁`. -/
abbrev arrowA : TwoCycleQuiver.v₀ ⟶ TwoCycleQuiver.v₁ := TwoCycleArrow.a

/-- The arrow `b : v₁ ⟶ v₀`. -/
abbrev arrowB : TwoCycleQuiver.v₁ ⟶ TwoCycleQuiver.v₀ := TwoCycleArrow.b

instance instFintypeTwoCycleArrow : ∀ x y : TwoCycleQuiver, Fintype (x ⟶ y)
  | .v₀, .v₁ => Fintype.ofEquiv Unit ⟨fun _ => arrowA, fun _ => (), fun _ => rfl,
      fun e => by cases e; rfl⟩
  | .v₁, .v₀ => Fintype.ofEquiv Unit ⟨fun _ => arrowB, fun _ => (), fun _ => rfl,
      fun e => by cases e; rfl⟩
  | .v₀, .v₀ | .v₁, .v₁ => ⟨∅, fun e => by cases e⟩

/-- The length-two cycle `a · b : v₀ → v₁ → v₀` based at `v₀`. -/
def cycleABA : TotalPath TwoCycleQuiver := ⟨.v₀, .v₀, arrowA.toPath.comp arrowB.toPath⟩

/-- The cycle `a · b` has length `2`. -/
@[simp] theorem cycleABA_length : cycleABA.2.2.length = 2 := by rfl

/-- The length-two cycle `b · a : v₁ → v₀ → v₁` based at `v₁`. -/
def cycleBAB : TotalPath TwoCycleQuiver := ⟨.v₁, .v₁, arrowB.toPath.comp arrowA.toPath⟩

/-- The cycle `b · a` has length `2`. -/
@[simp] theorem cycleBAB_length : cycleBAB.2.2.length = 2 := by rfl

/-- The length-three path `a · b · a : v₀ → v₁ → v₀ → v₁`. -/
def pathABA : TotalPath TwoCycleQuiver :=
  ⟨.v₀, .v₁, (arrowA.toPath.comp arrowB.toPath).comp arrowA.toPath⟩

/-- The path `a · b · a` has length `3`. -/
@[simp] theorem pathABA_length : pathABA.2.2.length = 3 := by rfl

/-- The monomial relation ideal `I = ⟨a · b · a⟩` in `pathAlgebra ℚ TwoCycleQuiver`. -/
noncomputable def cycleIdeal : Ideal (pathAlgebra ℚ TwoCycleQuiver) :=
  (TwoSidedIdeal.span (ofPath '' ({pathABA} : Set (TotalPath TwoCycleQuiver)) :
    Set (pathAlgebra ℚ TwoCycleQuiver))).asIdeal

instance instIsTwoSidedCycleIdeal : cycleIdeal.IsTwoSided := by
  change (TwoSidedIdeal.span _).asIdeal.IsTwoSided; infer_instance

/-- `cycleIdeal` is a monomial ideal generated by `{pathABA}`. -/
theorem isMonomialIdeal_cycleIdeal : IsMonomialIdeal cycleIdeal :=
  isMonomialIdeal_twoSidedSpan {pathABA} fun s hs => by
    rw [Set.mem_singleton_iff.mp hs]; simp [pathABA]

private theorem subpath_pathABA_of_four_le :
    ∀ {x y : TwoCycleQuiver} (p : Path x y), 4 ≤ p.length →
      TotalPath.IsSubpath pathABA ⟨x, y, p⟩ := by
  rintro x y (_ | ⟨_ | ⟨_ | ⟨_ | ⟨p₄, e₄⟩, e₃⟩, e₂⟩, e₁⟩) hp <;> try (simp at hp; done)
  cases e₁ <;> cases e₂ <;> cases e₃ <;> cases e₄
  · exact TotalPath.isSubpath_iff_exists_comp.mpr
      ⟨p₄.cons .b, .nil, by simp [pathABA, _root_.Quiver.Hom.toPath]⟩
  · exact TotalPath.isSubpath_iff_exists_comp.mpr
      ⟨p₄, arrowB.toPath, by simp [pathABA, _root_.Quiver.Hom.toPath]⟩

/-- `cycleIdeal` is an admissible ideal (`arrowIdeal ^ 4 ≤ cycleIdeal ≤ arrowIdeal ^ 2`). -/
theorem isAdmissibleIdeal_cycleIdeal : IsAdmissibleIdeal cycleIdeal :=
  isMonomialIdeal_cycleIdeal.isAdmissibleIdeal_iff.mpr ⟨4, fun x hx => by
    rw [cycleIdeal, ofPath_mem_asIdeal_twoSidedIdeal_span_iff]
    exact ⟨pathABA, rfl, subpath_pathABA_of_four_le x.2.2 hx⟩⟩

/-- The length-three path `a · b · a` lies in `cycleIdeal`. -/
theorem ofPath_pathABA_mem_cycleIdeal :
    (ofPath pathABA : pathAlgebra ℚ TwoCycleQuiver) ∈ cycleIdeal := by
  rw [cycleIdeal, ofPath_mem_asIdeal_twoSidedIdeal_span_iff]
  exact ⟨pathABA, rfl, TotalPath.IsSubpath.refl _⟩

/-- The length-two cycle `a · b` survives modulo `cycleIdeal`. -/
theorem ofPath_cycleABA_notMem_cycleIdeal :
    (ofPath cycleABA : pathAlgebra ℚ TwoCycleQuiver) ∉ cycleIdeal := by
  intro hmem; rw [cycleIdeal, ofPath_mem_asIdeal_twoSidedIdeal_span_iff] at hmem
  obtain ⟨s, hs, hsub⟩ := hmem; rw [Set.mem_singleton_iff.mp hs] at hsub
  obtain ⟨p₁, p₂, hp⟩ := TotalPath.isSubpath_iff_exists_comp.mp hsub
  have hlen := congrArg (fun x : TotalPath TwoCycleQuiver => x.2.2.length) hp
  rw [_root_.Quiver.Path.length_comp, _root_.Quiver.Path.length_comp] at hlen
  have h1 : cycleABA.2.2.length = 2 := rfl
  have h2 : pathABA.2.2.length = 3 := rfl
  omega

private def finOneOut : ∀ v : TwoCycleQuiver, (Σ w : TwoCycleQuiver, v ⟶ w) ≃ Fin 1
  | .v₀ => ⟨fun _ => 0, fun _ => ⟨.v₁, arrowA⟩,
      by rintro ⟨_ | _, e⟩ <;> cases e; rfl, fun i => by fin_cases i; rfl⟩
  | .v₁ => ⟨fun _ => 0, fun _ => ⟨.v₀, arrowB⟩,
      by rintro ⟨_ | _, e⟩ <;> cases e; rfl, fun i => by fin_cases i; rfl⟩

private def finOneIn : ∀ v : TwoCycleQuiver, (Σ u : TwoCycleQuiver, u ⟶ v) ≃ Fin 1
  | .v₀ => ⟨fun _ => 0, fun _ => ⟨.v₁, arrowB⟩,
      by rintro ⟨_ | _, e⟩ <;> cases e; rfl, fun i => by fin_cases i; rfl⟩
  | .v₁ => ⟨fun _ => 0, fun _ => ⟨.v₀, arrowA⟩,
      by rintro ⟨_ | _, e⟩ <;> cases e; rfl, fun i => by fin_cases i; rfl⟩

/-- The directed two-cycle quotient `ℚ Q_2cyc ⧸ ⟨a · b · a⟩` is a string algebra. -/
theorem isStringAlgebra_cycleIdeal : IsStringAlgebra ℚ TwoCycleQuiver cycleIdeal where
  isAdmissible := isAdmissibleIdeal_cycleIdeal
  isMonomial := isMonomialIdeal_cycleIdeal
  out_le_two v := by
    rw [Nat.card_congr (finOneOut v), Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  in_le_two v := by
    rw [Nat.card_congr (finOneIn v), Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  unique_succ e f₁ f₂ _ _ := by cases e <;> cases f₁ <;> cases f₂ <;> rfl
  unique_pred e₁ e₂ f _ _ := by cases e₁ <;> cases e₂ <;> cases f <;> rfl

/-- The directed two-cycle quotient `ℚ Q_2cyc ⧸ ⟨a · b · a⟩` is a finite string algebra. -/
theorem isFiniteStringAlgebra_cycleIdeal :
    IsFiniteStringAlgebra ℚ TwoCycleQuiver cycleIdeal :=
  isStringAlgebra_cycleIdeal.toIsFiniteStringAlgebra

/-- In `ℚ Q_2cyc ⧸ ⟨a · b · a⟩`, `b` is the unique right completion of `a`. -/
theorem isRightCompletion_a_b :
    IsRightCompletion ℚ TwoCycleQuiver cycleIdeal
      (TotalPath.ofHom arrowA) (TotalPath.ofHom arrowB) := by
  refine isRightCompletion_iff.mpr
    ⟨cycleABA, ?_, ofPath_cycleABA_notMem_cycleIdeal, fun {_} e => ?_⟩
  · rw [TotalPath.ofHom_def, TotalPath.ofHom_def, TotalPath.mul?_mk]; rfl
  · cases e; exact ofPath_pathABA_mem_cycleIdeal

/-- Short-kernel witness: `a` is a minimal annihilator for `a · b`. -/
theorem isMinimalAnnihilator_cycleABA_a :
    IsMinimalAnnihilator ℚ TwoCycleQuiver cycleIdeal
      cycleABA (TotalPath.ofHom arrowA) :=
  have ha : (ofPath (TotalPath.ofHom arrowA) : pathAlgebra ℚ TwoCycleQuiver) ∉
      cycleIdeal := by
    rw [TotalPath.ofHom_def, ← ofArrow_eq_ofPath]
    exact isMonomialIdeal_cycleIdeal.ofArrow_notMem arrowA
  IsMinimalAnnihilator.ofHom_of_mem (k := ℚ) (Q := TwoCycleQuiver) (I := cycleIdeal)
    (w := cycleABA) (by simp [cycleABA]) ofPath_cycleABA_notMem_cycleIdeal arrowA ha
    ofPath_pathABA_mem_cycleIdeal

/-- Long-kernel witness: `b · a` (length `2`) is a minimal annihilator for `a`. -/
theorem isMinimalAnnihilator_a_cycleBAB :
    IsMinimalAnnihilator ℚ TwoCycleQuiver cycleIdeal
      (TotalPath.ofHom arrowA) cycleBAB := by
  refine ⟨by rw [TotalPath.ofHom_def]; simp, by simp [cycleBAB],
    by rw [TotalPath.ofHom_def]; rfl, ?_, ?_, ?_⟩
  · intro hmem; rw [cycleIdeal, ofPath_mem_asIdeal_twoSidedIdeal_span_iff] at hmem
    obtain ⟨s, hs, hsub⟩ := hmem; rw [Set.mem_singleton_iff.mp hs] at hsub
    obtain ⟨p₁, p₂, hp⟩ := TotalPath.isSubpath_iff_exists_comp.mp hsub
    have hlen := congrArg (fun x : TotalPath TwoCycleQuiver => x.2.2.length) hp
    rw [_root_.Quiver.Path.length_comp, _root_.Quiver.Path.length_comp] at hlen
    have h1 : cycleBAB.2.2.length = 2 := rfl
    have h2 : pathABA.2.2.length = 3 := rfl
    omega
  · intro ba hmul
    rw [TotalPath.ofHom_def, cycleBAB, TotalPath.mul?_mk, Option.some.injEq] at hmul
    subst hmul; exact ofPath_pathABA_mem_cycleIdeal
  · intro u' hu' uw' hmul'
    obtain ⟨hpre, hlt⟩ := PaperLib.Quiver.TotalPath.isProperPrefix_iff_length_lt.mp hu'
    obtain ⟨c, hc⟩ := TotalPath.isPrefix_iff.mp hpre
    simp only [cycleBAB, _root_.Quiver.Path.length_comp, _root_.Quiver.Hom.toPath,
      _root_.Quiver.Path.length_cons, _root_.Quiver.Path.length_nil] at hlt
    have hu'_fst : u'.1 = .v₁ := (TotalPath.fst_of_mul?_eq_some hc).symm
    rcases (by omega : u'.2.2.length = 0 ∨ u'.2.2.length = 1) with h0 | h1
    · have hu'_nil : u' = ⟨.v₁, .v₁, _root_.Quiver.Path.nil⟩ :=
        TotalPath.eq_nil_iff.mpr ⟨hu'_fst, h0⟩
      rw [hu'_nil, TotalPath.ofHom_def, TotalPath.mul?_mk, Option.some.injEq] at hmul'
      subst hmul'; simp only [_root_.Quiver.Path.comp_nil]
      rw [← ofArrow_eq_ofPath]; exact isMonomialIdeal_cycleIdeal.ofArrow_notMem arrowA
    · rcases u' with ⟨u'_s, u'_t, pu'⟩
      dsimp only at hu'_fst h1; subst hu'_fst
      rcases pu' with _ | ⟨_ | ⟨p₂, e₂⟩, e₁⟩
      · simp at h1
      · cases e₁
        rw [TotalPath.ofHom_def, TotalPath.mul?_mk, Option.some.injEq] at hmul'
        subst hmul'; exact ofPath_cycleABA_notMem_cycleIdeal
      · simp at h1
end StringAlgebraWitness
end PaperLib.StringAlgebra
