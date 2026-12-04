module

public import PaperLib.ModelTheory.MultiSorted.CompleteType
public import PaperLib.ModelTheory.MultiSorted.ElementaryMap
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Cofinality.Basic

import Mathlib.SetTheory.Cardinal.Regular
import PaperLib.ModelTheory.MultiSorted.Compactness
import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation
import PaperLib.ModelTheory.MultiSorted.InductiveTheory

/-!
# Multi-Sorted $\kappa$-Saturation and Saturated Elementary Extensions

This module develops $\kappa$-saturation for multi-sorted first-order structures over an arbitrary
sort type `S : Type w` (allowing empty sort carriers unconditionally), proves finite-tuple
realization and the complete-$1$-type equivalence, constructs one-step elementary extensions
realizing all finitely realized $1$-types via multi-sorted compactness, builds saturating
transfinite elementary chains via Zorn's lemma and `MSDirectLimit.ofElementary`, proves the general
existence theorem for $\kappa$-saturated elementary extensions, establishes the
large-realization-set dichotomy for infinite definable subsets, and provides nontrivial
multi-sorted positive and negative witnesses.

## Main declarations

- `PaperLib.FirstOrder.MSLanguage.IsMSKappaSaturated`: multi-sorted $\kappa$-saturation predicate
  for finitely realized $1$-variable partial types over small sort-indexed parameter subsets,
  together with `isMSKappaSaturated_def`, `isMSKappaSaturated_iff`, monotonicity, isomorphism
  invariance, finite-carrier saturation, `IsMSKappaSaturated.realize_bvar`, and
  `isMSKappaSaturated_iff_completeTypeOver`.
- `PaperLib.FirstOrder.MSLanguage.OneStepExtension`,
  `PaperLib.FirstOrder.MSLanguage.oneStepEmbedding`,
  `PaperLib.FirstOrder.MSLanguage.exists_elementaryEmbedding_realize_all_small_types`: one-step
  elementary extension realizing all finitely realized $1$-types over small parameter subsets via
  compactness.
- `PaperLib.FirstOrder.MSLanguage.TransfiniteChain`,
  `PaperLib.FirstOrder.MSLanguage.TransfiniteChain.IsSaturating`,
  `PaperLib.FirstOrder.MSLanguage.exists_transfiniteChain`,
  `PaperLib.FirstOrder.MSLanguage.exists_isMSKappaSaturated_of_transfiniteChain`,
  `PaperLib.FirstOrder.MSLanguage.exists_elementaryEmbedding_isMSKappaSaturated`: transfinite
  elementary chains, colimit saturation at regular cofinality, and existence of $\kappa$-saturated
  elementary extensions.
- `PaperLib.FirstOrder.MSLanguage.IsMSKappaSaturated.exists_infinite_realize`: infinite definable
  subsets in a $\kappa$-saturated structure ($\aleph_0 \le \kappa$) have cardinality at least
  $\kappa$.

## References

- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., Studies in Logic and the Foundations of
  Mathematics, vol. 73, North-Holland, 1990, ISBN 978-0-444-88054-3.
- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, vol. 42, Cambridge
  University Press, 1993, doi:10.1017/CBO9780511551574.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, vol. 40, Cambridge
  University Press, 2012, doi:10.1017/CBO9781139015417.
- I. Ben-Yaacov, *Positive Model Theory and Compact Abstract Theories*, J. Math. Logic **3**
  (2003), no. 1, 85–118, doi:10.1142/S0219061303000212.
-/

public section

section KappaSaturationDef

universe u v w w' w₁ w₂ z₁ z₂

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage
open Cardinal Set

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Finite realizability of a `1`-variable `L[[fun s ↦ ↥(A s)]]$-formula set in `M`. -/
abbrev IsFinitelyRealized₁ (L : MSLanguage.{u, v, w} S) {M : S → Type w₁}
    [L.MSStructure M] (A : ∀ s, Set (M s)) (s₀ : S)
    (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])) : Prop :=
  ∀ F : Finset (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]),
    (F : Set _) ⊆ p →
    ∃ b : M s₀, ∀ φ ∈ F, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil)

/-- An `L`-structure `M : S → Type w₁` is $\kappa$-saturated (`IsMSKappaSaturated`) if for every
sort-indexed parameter subset `A : ∀ s, Set (M s)` with
`Cardinal.lift #(Σ s, ↥(A s)) < Cardinal.lift κ`, every sort `s₀ : S`, and every set `p` of
`1`-variable `L[[fun s ↦ ↥(A s)]]$-formulas in context `[s₀]` that is finitely realized in `M`,
`p` is realized in `M` by a single element `b : M s₀`. -/
def IsMSKappaSaturated (L : MSLanguage.{u, v, w} S) (κ : Cardinal.{w'})
    (M : S → Type w₁) [L.MSStructure M] : Prop :=
  ∀ (A : ∀ s, Set (M s)),
    Cardinal.lift.{w'} #(Σ s, ↥(A s)) < Cardinal.lift.{max w w₁} κ →
    ∀ (s₀ : S) (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
      (∀ F : Finset (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]),
        (F : Set _) ⊆ p →
        ∃ b : M s₀, ∀ φ ∈ F, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil)) →
      ∃ b : M s₀, ∀ φ ∈ p, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil)

/-- Definitional equality for `PaperLib.FirstOrder.MSLanguage.IsMSKappaSaturated`. -/
lemma isMSKappaSaturated_def (L : MSLanguage.{u, v, w} S) (κ : Cardinal.{w'})
    (M : S → Type w₁) [L.MSStructure M] :
    IsMSKappaSaturated L κ M =
      (∀ (A : ∀ s, Set (M s)),
        Cardinal.lift.{w'} #(Σ s, ↥(A s)) < Cardinal.lift.{max w w₁} κ →
        ∀ (s₀ : S) (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
          (∀ F : Finset (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]),
            (F : Set _) ⊆ p →
            ∃ b : M s₀, ∀ φ ∈ F, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil)) →
          ∃ b : M s₀, ∀ φ ∈ p, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil)) :=
  propext Iff.rfl

/-- Unfolding characterization of `PaperLib.FirstOrder.MSLanguage.IsMSKappaSaturated`. -/
@[grind =]
theorem isMSKappaSaturated_iff {κ : Cardinal.{w'}} {M : S → Type w₁} [L.MSStructure M] :
    IsMSKappaSaturated L κ M ↔
      ∀ (A : ∀ s, Set (M s)),
        Cardinal.lift.{w'} #(Σ s, ↥(A s)) < Cardinal.lift.{max w w₁} κ →
        ∀ (s₀ : S) (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
          (∀ F : Finset (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]),
            (F : Set _) ⊆ p →
            ∃ b : M s₀, ∀ φ ∈ F, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil)) →
          ∃ b : M s₀, ∀ φ ∈ p, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil) :=
  Iff.rfl

/-- Multi-sorted $\kappa$-saturation is invariant under cardinal universe lifting. -/
@[simp]
theorem isMSKappaSaturated_lift_iff {κ : Cardinal.{w'}} {M : S → Type w₁} [L.MSStructure M] :
    IsMSKappaSaturated L (Cardinal.lift.{w₂} κ) M ↔ IsMSKappaSaturated L κ M := by
  simp only [isMSKappaSaturated_iff]; refine forall_congr' fun A ↦ imp_congr_left ?_
  rw [← Cardinal.lift_lt.{max w w₁ w', w₂}, Cardinal.lift_lift, Cardinal.lift_lift]
  simp only [Cardinal.lift_lift]

/-- Monotonicity of `IsMSKappaSaturated` under decreasing the cardinal bound. -/
theorem IsMSKappaSaturated.mono {κ₁ κ₂ : Cardinal.{w'}} {M : S → Type w₁} [L.MSStructure M]
    (h : IsMSKappaSaturated L κ₂ M) (hle : κ₁ ≤ κ₂) : IsMSKappaSaturated L κ₁ M :=
  fun A hA s₀ p hp ↦ h A (lt_of_lt_of_le hA (Cardinal.lift_le.mpr hle)) s₀ p hp

/-- Elementary embeddings preserve and reflect satisfaction of `L[[α]]`-bounded formulas when
parameters in `N` are interpreted via `f ∘ params`. -/
lemma ElementaryEmbedding.map_boundedFormula_withConstants {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (f : M ↪ₑ[L] N) {α : S → Type z₁}
    (params : ∀ s, α s → M s) {β : S → Type z₂} {Γ : List S} (φ : L[[α]].MSBoundedFormula β Γ)
    (v : ∀ s, β s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    @MSBoundedFormula.Realize S L[[α]] N
        (MSStructure.withConstants (L := L) (fun s a ↦ f s (params s a)))
        β Γ φ (fun s b ↦ f s (v s b)) (fun ⦃s⦄ u ↦ f s (xs u)) ↔
      @MSBoundedFormula.Realize S L[[α]] M (MSStructure.withConstants (L := L) params)
        β Γ φ v xs := by
  rw [← MSBoundedFormula.realize_constantsVarsEquiv (L := L) (fun s a ↦ f s (params s a)) φ,
    ← MSBoundedFormula.realize_constantsVarsEquiv (L := L) params φ]
  have hsum : (fun r ↦ Sum.elim (fun a ↦ f r (params r a)) (fun b ↦ f r (v r b))) =
      fun r x ↦ f r (Sum.elim (params r) (v r) x) := by funext r x; cases x <;> rfl
  rw [hsum]; exact f.map_boundedFormula (MSBoundedFormula.constantsVarsEquiv φ) _ xs

private lemma realize_mapConstants_image_iff {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure N] (f : ∀ s, M s → N s) (A : ∀ s, Set (M s))
    {β : S → Type z₁} {Γ : List S} (φ : L[[fun s ↦ ↥(A s)]].MSBoundedFormula β Γ)
    (v : ∀ s, β s → N s) (xs : ∀ ⦃s⦄, BVar Γ s → N s) :
    @MSBoundedFormula.Realize S L[[fun s ↦ ↥(f s '' A s)]] N
        (instMSStructureSetConstants (fun s ↦ f s '' A s)) β Γ
        ((LHom.mapConstants L fun s (a : ↥(A s)) ↦
          (⟨f s a.1, a.1, a.2, rfl⟩ : ↥(f s '' A s))).onBoundedFormula φ) v xs ↔
      @MSBoundedFormula.Realize S L[[fun s ↦ ↥(A s)]] N
        (MSStructure.withConstants (L := L) fun s (a : ↥(A s)) ↦ f s a.1) β Γ φ v xs := by
  let mapA : ∀ s, ↥(A s) → ↥(f s '' A s) := fun s a ↦ ⟨f s a.1, a.1, a.2, rfl⟩
  let _ : L[[fun s ↦ ↥(A s)]].MSStructure N :=
    MSStructure.withConstants (L := L) fun s (a : ↥(A s)) ↦ f s a.1
  have _ : (LHom.mapConstants L mapA).IsExpansionOn N :=
    LHom.isExpansionOn_mapConstants_withConstants (L := L) mapA (fun _ a ↦ a.1)
  exact (LHom.mapConstants L mapA).realize_onBoundedFormula φ v xs

private lemma realize_mapConstants_of_elem_left {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (f : M ↪ₑ[L] N) {A : ∀ s, Set (M s)} {B : ∀ s, Set (N s)}
    (g : ∀ s, ↥(A s) → ↥(B s)) (hg : ∀ s a, (g s a).1 = f s a.1) {s₀ : S}
    (φ : L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]) (b : M s₀) :
    ((LHom.mapConstants L g).onBoundedFormula φ).Realize
        (fun _ ↦ Empty.elim) (BVar.cons (f s₀ b) BVar.elimNil) ↔
      φ.Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil) := by
  have hpar : (fun s (a : ↥(A s)) ↦ (g s a).1) = fun s a ↦ f s a.1 := funext fun s ↦ funext (hg s)
  let _ : L[[fun s ↦ ↥(A s)]].MSStructure N := MSStructure.withConstants (L := L) fun s a ↦ f s a.1
  have _ : (LHom.mapConstants L g).IsExpansionOn N := by
    have h := LHom.isExpansionOn_mapConstants_withConstants (L := L) g (fun _ c ↦ c.1)
    rwa [hpar] at h
  rw [(LHom.mapConstants L g).realize_onBoundedFormula]
  have hmap := ElementaryEmbedding.map_boundedFormula_withConstants f
    (fun _ (a : ↥(A _)) ↦ a.1) φ (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil)
  have hv : (fun s (a : Empty) ↦ f s (Empty.elim a)) = fun _ ↦ Empty.elim := by
    funext _ a; exact a.elim
  have hc : (fun ⦃s⦄ (u : BVar [s₀] s) ↦ f s (BVar.cons b BVar.elimNil u)) =
      BVar.cons (f s₀ b) BVar.elimNil := by
    funext s u; cases u with | zero => rfl | succ w => cases w
  rwa [hv, hc] at hmap

private lemma finRealized_mapConstants_of_elem_left {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (f : M ↪ₑ[L] N) {A : ∀ s, Set (M s)} {B : ∀ s, Set (N s)}
    (g : ∀ s, ↥(A s) → ↥(B s)) (hg : ∀ s a, (g s a).1 = f s a.1) {s₀ : S}
    {p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])}
    (hp : IsFinitelyRealized₁ L A s₀ p) :
    IsFinitelyRealized₁ L B s₀ ((LHom.mapConstants L g).onBoundedFormula '' p) := by
  classical
  intro FB hFB
  have hpre (ψ : FB) : ∃ φ ∈ p, (LHom.mapConstants L g).onBoundedFormula φ = ψ.1 := hFB ψ.2
  obtain ⟨b, hb⟩ := hp (FB.attach.image fun ψ ↦ Classical.choose (hpre ψ)) fun φ hφ ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hφ) with ⟨ψ, -, rfl⟩
    exact (Classical.choose_spec (hpre ψ)).1
  refine ⟨f s₀ b, fun ψ hψ ↦ ?_⟩
  have hspec := (Classical.choose_spec (hpre ⟨ψ, hψ⟩)).2; dsimp only at hspec
  rw [← hspec, realize_mapConstants_of_elem_left f g hg]
  exact hb _ (Finset.mem_image.mpr ⟨⟨ψ, hψ⟩, Finset.mem_attach _ _, rfl⟩)

private lemma isMSKappaSaturated_of_equiv {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {κ : Cardinal.{w'}}
    (e : M ≃[L] N) (hM : IsMSKappaSaturated L κ M) : IsMSKappaSaturated L κ N := by
  intro B hB s₀ p hp
  let A : ∀ s, Set (M s) := fun s ↦ e s ⁻¹' B s
  let eAB : (Σ s, ↥(A s)) ≃ (Σ s, ↥(B s)) :=
    ⟨fun ⟨s, a⟩ ↦ ⟨s, ⟨e s a.1, a.2⟩⟩, fun ⟨s, b⟩ ↦ ⟨s, ⟨e.symm s b.1, by simp [A, b.2]⟩⟩,
      fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  have hA : Cardinal.lift.{w'} #(Σ s, ↥(A s)) < Cardinal.lift.{max w w₁} κ := by
    have h1 := Cardinal.lift_mk_eq.{max w w₁, max w w₂, max w' w₁ w₂}.mpr ⟨eAB⟩
    rw [congrFun (Cardinal.lift_umax.{max w w₁, max w' w₂}) _,
      congrFun (Cardinal.lift_umax.{max w w₂, max w' w₁}) _] at h1
    have hB' := Cardinal.lift_lt.{max w w₂ w', w₁}.mpr hB; simp only [Cardinal.lift_lift] at hB'
    rw [← Cardinal.lift_lt.{max w w₁ w', w₂}, Cardinal.lift_lift, Cardinal.lift_lift, h1]; exact hB'
  let mapBA : ∀ s, ↥(B s) → ↥(A s) := fun s b ↦ ⟨e.symm s b.1, by simp [A, b.2]⟩
  obtain ⟨b, hb⟩ := hM A hA s₀ ((LHom.mapConstants L mapBA).onBoundedFormula '' p)
    (finRealized_mapConstants_of_elem_left e.symm.toElementaryEmbedding mapBA (fun _ _ ↦ rfl) hp)
  refine ⟨e s₀ b, fun φ hφ ↦ ?_⟩
  have h1 := hb _ ⟨φ, hφ, rfl⟩; rw [← e.symm_apply_apply s₀ b] at h1
  exact (realize_mapConstants_of_elem_left e.symm.toElementaryEmbedding mapBA
    (fun _ _ ↦ rfl) φ (e s₀ b)).mp h1

/-- Multi-sorted $\kappa$-saturation is invariant under `L`-isomorphism across arbitrary carrier
universes. -/
theorem Equiv.isMSKappaSaturated_iff {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {κ : Cardinal.{w'}} (e : M ≃[L] N) :
    IsMSKappaSaturated L κ M ↔ IsMSKappaSaturated L κ N :=
  ⟨isMSKappaSaturated_of_equiv e, isMSKappaSaturated_of_equiv e.symm⟩

/-- Any multi-sorted structure whose sort carriers are finite is $\kappa$-saturated for every
cardinal $\kappa$. -/
theorem IsMSKappaSaturated.of_finite {κ : Cardinal.{w'}} {M : S → Type w₁} [L.MSStructure M]
    [∀ s, Finite (M s)] : IsMSKappaSaturated L κ M := by
  classical
  intro A _ s₀ p hp; cases nonempty_fintype (M s₀)
  by_contra hnot; push Not at hnot; choose φ_bad hφ_mem hφ_bad using hnot
  obtain ⟨b, hb⟩ := hp (Finset.univ.image φ_bad) fun ψ hψ ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hψ) with ⟨b, -, rfl⟩; exact hφ_mem b
  exact hφ_bad b (hb (φ_bad b) (Finset.mem_image_of_mem _ (Finset.mem_univ b)))

private def substZeroConst {α : S → Type z₁} {s₀ : S} {Γ : List S} (c : α s₀)
    (φ : L[[α]].MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ)) :
    L[[α]].MSBoundedFormula (fun _ ↦ Empty) Γ :=
  let φ' : L[[α]].MSBoundedFormula (BVar [s₀]) Γ := φ.mapVars fun ⦃_⦄ x ↦ match x with
    | Sum.inl e => e.elim | Sum.inr BVar.zero => Sum.inl BVar.zero
    | Sum.inr (BVar.succ w) => Sum.inr w
  φ'.subst fun ⦃_⦄ u ↦ match u with | BVar.zero => conTerm c

private lemma realize_substZeroConst {M : S → Type w₁} [L.MSStructure M] {A : ∀ s, Set (M s)}
    {s₀ : S} {Γ : List S} (c : ↥(A s₀))
    (φ : L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ))
    (ys : ∀ ⦃r⦄, BVar Γ r → M r) :
    (substZeroConst (L := L) c φ).Realize (fun _ ↦ Empty.elim) ys ↔
      φ.Realize (fun _ ↦ Empty.elim) (BVar.cons c.1 ys) := by
  dsimp only [substZeroConst]; rw [MSBoundedFormula.realize_subst, MSBoundedFormula.realize_mapVars]
  refine Eq.to_iff (congrArg₂ φ.Realize (funext fun _ ↦ funext fun e ↦ e.elim) ?_)
  funext r u; cases u with | zero => simp [constantMap_withConstants_con] | succ w => rfl

private def swapHeadToLast {s₀ : S} {Γ : List S} :
    ∀ ⦃r : S⦄, BVar (s₀ :: Γ) r → BVar (Γ ++ [s₀]) r
  | _, .zero => BVar.inrAppend Γ .zero
  | _, .succ u => BVar.inlAppend u

private lemma realize_exs_swapHeadToLast {M : S → Type w₁} {α : S → Type z₁}
    {L' : MSLanguage.{u, v, w} S} [L'.MSStructure M] {s₀ : S} {Γ : List S}
    (θ : L'.MSBoundedFormula α (s₀ :: Γ)) (v : ∀ s, α s → M s) (b : M s₀) :
    ((θ.renameBound swapHeadToLast).exs Γ).Realize v (BVar.cons b BVar.elimNil) ↔
      ∃ ys : ∀ r, BVar Γ r → M r, θ.Realize v (BVar.cons b fun ⦃r⦄ u ↦ ys r u) := by
  rw [MSBoundedFormula.realize_exs]; refine exists_congr fun ys ↦ ?_
  rw [MSBoundedFormula.realize_renameBound]; refine Eq.to_iff (congrArg (θ.Realize v) ?_)
  funext r u; cases u with | zero => simp [swapHeadToLast] | succ w => simp [swapHeadToLast]

/-- Finite-tuple realization in a $\kappa$-saturated multi-sorted structure under the sharp
cardinality hypothesis `#(Σ s, ↥(A s)) + Δ.length < κ` (valid for all cardinals $\kappa$,
including finite $\kappa$). -/
theorem IsMSKappaSaturated.realize_bvar_of_add_lt {κ : Cardinal.{w'}}
    {M : S → Type w₁} [L.MSStructure M] (hsat : IsMSKappaSaturated L κ M) :
    ∀ {Δ : List S} (A : ∀ s, Set (M s)),
      Cardinal.lift.{w'} #(Σ s, ↥(A s)) + (Δ.length : Cardinal.{max w w₁ w'}) <
        Cardinal.lift.{max w w₁} κ →
      ∀ (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) Δ)),
        (∀ F : Finset (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) Δ),
          (F : Set _) ⊆ p →
          ∃ xs : ∀ ⦃s⦄, BVar Δ s → M s, ∀ φ ∈ F, φ.Realize (fun _ ↦ Empty.elim) xs) →
        ∃ xs : ∀ ⦃s⦄, BVar Δ s → M s, ∀ φ ∈ p, φ.Realize (fun _ ↦ Empty.elim) xs
  | [], _, _, _, hp => by
    refine ⟨BVar.elimNil, fun φ hφ ↦ ?_⟩; classical
    obtain ⟨xs, hxs⟩ := hp {φ} (by simpa using hφ)
    rw [BVar.eq_elimNil xs] at hxs; exact hxs φ (Finset.mem_singleton_self φ)
  | s₀ :: Γ, A, hA, p, hp => by
    classical
    let q : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]) :=
      { ψ | ∃ F : Finset (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ)),
          (F : Set _) ⊆ p ∧
          ψ = ((MSBoundedFormula.listInf F.toList).renameBound swapHeadToLast).exs Γ }
    have hq_fin : IsFinitelyRealized₁ L A s₀ q := fun G hG ↦ by
      have hpre : ∀ ψ : G, ∃ F : Finset _, (F : Set _) ⊆ p ∧
          ψ.1 = ((MSBoundedFormula.listInf F.toList).renameBound swapHeadToLast).exs Γ :=
        fun ψ ↦ hG ψ.2
      obtain ⟨xs, hxs⟩ := hp (G.attach.biUnion fun ψ ↦ Classical.choose (hpre ψ)) fun θ hθ ↦ by
        rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hθ) with ⟨ψ, -, hθψ⟩
        exact (Classical.choose_spec (hpre ψ)).1 hθψ
      refine ⟨xs BVar.zero, fun ψ hψ ↦ ?_⟩
      let ψ' : G := ⟨ψ, hψ⟩
      have hspec := (Classical.choose_spec (hpre ψ')).2; dsimp only [ψ'] at hspec
      rw [hspec, realize_exs_swapHeadToLast]
      refine ⟨fun r u ↦ xs (.succ u), (MSBoundedFormula.realize_listInf _ _ _).mpr fun θ hθ ↦ ?_⟩
      have hcons : BVar.cons (xs BVar.zero) (fun ⦃r⦄ u ↦ xs (.succ u)) = xs := by
        funext r u; cases u <;> rfl
      rw [hcons]; exact hxs θ (Finset.mem_biUnion.mpr ⟨ψ', Finset.mem_attach _ _,
        Finset.mem_toList.mp hθ⟩)
    obtain ⟨b, hb⟩ := hsat A ((le_self_add : Cardinal.lift.{w'} #(Σ s, ↥(A s)) ≤ _).trans_lt hA)
      s₀ q hq_fin
    let A' : ∀ s, Set (M s) := fun s ↦ { x : M s | x ∈ A s ∨ ∃ h : s = s₀, x = h ▸ b }
    have hsub_le : #(Σ s, ↥(A' s)) ≤ #(Σ s, ↥(A s)) + 1 := by
      let surj : (Σ s, ↥(A s)) ⊕ Unit → (Σ s, ↥(A' s)) :=
        Sum.elim (fun ⟨s, a⟩ ↦ ⟨s, ⟨a.1, Or.inl a.2⟩⟩) (fun _ ↦ ⟨s₀, ⟨b, Or.inr ⟨rfl, rfl⟩⟩⟩)
      simpa using Cardinal.mk_le_of_surjective (f := surj) (by
        rintro ⟨s, ⟨x, hx | ⟨hs, hx⟩⟩⟩
        · exact ⟨Sum.inl ⟨s, ⟨x, hx⟩⟩, rfl⟩
        · subst hs; dsimp only at hx; exact ⟨Sum.inr (), by simp [surj, hx]⟩)
    have hA' : Cardinal.lift.{w'} #(Σ s, ↥(A' s)) + (Γ.length : Cardinal.{max w w₁ w'}) <
        Cardinal.lift.{max w w₁} κ := by
      have h1 := Cardinal.lift_le.{w'}.mpr hsub_le; rw [Cardinal.lift_add, Cardinal.lift_one] at h1
      exact (add_le_add_left h1 _).trans_lt (by simpa [add_assoc, add_comm] using hA)
    let hAA' : A ≤ A' := fun _ _ ha ↦ Or.inl ha
    let inc : ∀ s, ↥(A s) → ↥(A' s) := fun s a ↦ ⟨a.1, hAA' s a.2⟩
    let tr : L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ) →
        L[[fun s ↦ ↥(A' s)]].MSBoundedFormula (fun _ ↦ Empty) Γ := fun φ ↦
      substZeroConst (L := L) ⟨b, Or.inr ⟨rfl, rfl⟩⟩ ((LHom.mapConstants L inc).onBoundedFormula φ)
    have htr_real (φ) (ys : ∀ ⦃r⦄, BVar Γ r → M r) :
        (tr φ).Realize (fun _ ↦ Empty.elim) ys ↔
          φ.Realize (fun _ ↦ Empty.elim) (BVar.cons b ys) := by
      dsimp only [tr]; rw [realize_substZeroConst]
      exact (LHom.mapConstants L inc).realize_onBoundedFormula φ _ _
    obtain ⟨ys, hys⟩ := hsat.realize_bvar_of_add_lt A' hA' (tr '' p) fun F' hF' ↦ by
      have hpre : ∀ ψ : F', ∃ φ ∈ p, tr φ = ψ.1 := fun ψ ↦ hF' ψ.2
      let F : Finset _ := F'.attach.image fun ψ ↦ Classical.choose (hpre ψ)
      obtain ⟨ys, hys⟩ := (realize_exs_swapHeadToLast _ _ _).mp (hb _ ⟨F, fun φ hφ ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hφ) with ⟨ψ, -, rfl⟩
        exact (Classical.choose_spec (hpre ψ)).1, rfl⟩)
      rw [MSBoundedFormula.realize_listInf] at hys
      refine ⟨fun ⦃r⦄ u ↦ ys r u, fun ψ hψ ↦ ?_⟩
      let ψ' : F' := ⟨ψ, hψ⟩
      have hspec := (Classical.choose_spec (hpre ψ')).2; dsimp only [ψ'] at hspec
      rw [← hspec, htr_real]
      exact hys _ (Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨ψ', Finset.mem_attach _ _, rfl⟩))
    exact ⟨BVar.cons b ys, fun φ hφ ↦ (htr_real φ ys).mp (hys _ ⟨φ, hφ, rfl⟩)⟩

/-- **Finite-Tuple Realization in $\kappa$-Saturated Structures**: for an infinite cardinal
$\kappa \ge \aleph_0$, every finitely realized partial type over a small parameter subset
`A : ∀ s, Set (M s)` in a finite context `Δ : List S` is realized in `M`. -/
theorem IsMSKappaSaturated.realize_bvar {κ : Cardinal.{w'}} {M : S → Type w₁} [L.MSStructure M]
    (hsat : IsMSKappaSaturated L κ M) (hκ : ℵ₀ ≤ κ) {A : ∀ s, Set (M s)}
    (hA : Cardinal.lift.{w'} #(Σ s, ↥(A s)) < Cardinal.lift.{max w w₁} κ)
    {Δ : List S} (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) Δ))
    (hp : ∀ F : Finset (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) Δ),
      (F : Set _) ⊆ p →
      ∃ xs : ∀ ⦃s⦄, BVar Δ s → M s, ∀ φ ∈ F, φ.Realize (fun _ ↦ Empty.elim) xs) :
    ∃ xs : ∀ ⦃s⦄, BVar Δ s → M s, ∀ φ ∈ p, φ.Realize (fun _ ↦ Empty.elim) xs := by
  have hκ_inf : ℵ₀ ≤ Cardinal.lift.{max w w₁} κ := by simpa using Cardinal.lift_le.{max w w₁}.mpr hκ
  exact hsat.realize_bvar_of_add_lt A
    (Cardinal.add_lt_of_lt hκ_inf hA ((Cardinal.natCast_lt_aleph0).trans_le hκ_inf)) p hp

private def oneVarToConstSent {L' : MSLanguage.{u, v, w} S} {s₀ : S}
    (φ : L'.MSBoundedFormula (fun _ ↦ Empty) [s₀]) : L'[[(BVar [s₀])]].MSSentence :=
  MSSentence.constantsVarsEquiv.symm
    (φ.mapVars fun ⦃_⦄ x ↦ match x with | Sum.inl e => e.elim | Sum.inr u => Sum.inl u)

private def constSentToOneVar {L' : MSLanguage.{u, v, w} S} {s₀ : S}
    (σ : L'[[(BVar [s₀])]].MSSentence) : L'.MSBoundedFormula (fun _ ↦ Empty) [s₀] :=
  (MSSentence.constantsVarsEquiv σ).mapVars
    fun ⦃_⦄ x ↦ match x with | Sum.inl u => Sum.inr u | Sum.inr e => nomatch e

private lemma realize_oneVarToConstSent {L' : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L'.MSStructure M] {s₀ : S} (φ : L'.MSBoundedFormula (fun _ ↦ Empty) [s₀]) (b : M s₀) :
    @MSSentence.Realize S L'[[(BVar [s₀])]] M
        (MSStructure.withConstants (L := L') fun r u ↦ BVar.cons b BVar.elimNil (s := r) u)
        (oneVarToConstSent φ) ↔
      φ.Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil) := by
  dsimp only [oneVarToConstSent]
  rw [← MSSentence.realize_constantsVarsEquiv (L := L')
    (fun r u ↦ BVar.cons b BVar.elimNil (s := r) u),
    _root_.Equiv.apply_symm_apply, MSFormula.realize_iff, MSBoundedFormula.realize_mapVars]
  refine Eq.to_iff (congrArg₂ φ.Realize (funext fun _ ↦ funext fun e ↦ e.elim) ?_)
  funext r u; cases u with | zero => rfl | succ w => cases w

private lemma realize_constSentToOneVar {L' : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L'.MSStructure M] {s₀ : S} (σ : L'[[(BVar [s₀])]].MSSentence) (b : M s₀) :
    (constSentToOneVar σ).Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil) ↔
      @MSSentence.Realize S L'[[(BVar [s₀])]] M
        (MSStructure.withConstants (L := L') fun r u ↦ BVar.cons b BVar.elimNil (s := r) u) σ := by
  dsimp only [constSentToOneVar]
  rw [MSBoundedFormula.realize_mapVars,
    ← MSSentence.realize_constantsVarsEquiv (L := L')
      (fun r u ↦ BVar.cons b BVar.elimNil (s := r) u) σ, MSFormula.realize_iff]
  have hnil : (fun ⦃s⦄ (u : BVar [] s) ↦
      Sum.elim Empty.elim (fun u' ↦ BVar.cons b BVar.elimNil (s := s) u')
        (match (Sum.inr u : BVar [s₀] s ⊕ BVar [] s) with
          | Sum.inl u => Sum.inr u | Sum.inr e => nomatch e)) = BVar.elimNil := BVar.eq_elimNil _
  rw [hnil]; rfl

/-- **Complete-$1$-Type Characterization of $\kappa$-Saturation**: a multi-sorted structure `M` is
$\kappa$-saturated if and only if every complete $1$-type over every parameter subset
`A : ∀ s, Set (M s)` with `Cardinal.lift #(Σ s, ↥(A s)) < Cardinal.lift κ` is realized in `M`. -/
theorem isMSKappaSaturated_iff_completeTypeOver {κ : Cardinal.{w'}}
    {M : S → Type w₁} [L.MSStructure M] :
    IsMSKappaSaturated L κ M ↔
      ∀ (A : ∀ s, Set (M s)),
        Cardinal.lift.{w'} #(Σ s, ↥(A s)) < Cardinal.lift.{max w w₁} κ →
        ∀ (s₀ : S) (q : L.CompleteTypeOver A (BVar [s₀])),
          ∃ b : M s₀, ∀ σ ∈ q,
            @MSSentence.Realize S L[[fun s ↦ ↥(A s)]][[(BVar [s₀])]] M
              (MSStructure.withConstants (L := L[[fun s ↦ ↥(A s)]])
                fun r u ↦ BVar.cons b BVar.elimNil (s := r) u) σ := by
  refine ⟨fun hsat A hA s₀ q ↦ ?_, fun hcomp A hA s₀ p hp ↦ ?_⟩
  · let p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]) :=
      constSentToOneVar '' (q : Set L[[fun s ↦ ↥(A s)]][[(BVar [s₀])]].MSSentence)
    classical
    have hp : IsFinitelyRealized₁ L A s₀ p := fun F hF ↦ by
      have hpre (φ : F) : ∃ σ ∈ q, constSentToOneVar σ = φ.1 := hF φ.2
      let ψ : L[[fun s ↦ ↥(A s)]].MSSentence := (MSBoundedFormula.listInf F.toList).ex s₀
      by_contra hnone
      have hnegM : M ⊨ ∼ψ := fun hψ ↦ by
        rw [MSBoundedFormula.realize_ex] at hψ; obtain ⟨b, hb⟩ := hψ
        exact hnone ⟨b, fun φ hφ ↦ ((MSBoundedFormula.realize_listInf _ _ _).mp hb) φ
          (Finset.mem_toList.mpr hφ)⟩
      let ι := L[[fun s ↦ ↥(A s)]].lhomWithConstants (BVar [s₀])
      obtain ⟨N, instN, hN⟩ := q.isSatisfiable
      let _ : L[[fun s ↦ ↥(A s)]][[(BVar [s₀])]].MSStructure N := instN
      let _ : L[[fun s ↦ ↥(A s)]].MSStructure N := ι.reduct N
      have _ : ι.IsExpansionOn N := ι.isExpansionOn_reduct N
      apply (ι.realize_onSentence (∼ψ)).mp (hN _ (q.subset' ⟨∼ψ, hnegM, rfl⟩))
      rw [MSBoundedFormula.realize_ex]
      let bN : N s₀ := @constantMap S L[[fun s ↦ ↥(A s)]][[(BVar [s₀])]] N instN s₀
        (con (L := L[[fun s ↦ ↥(A s)]]) BVar.zero)
      refine ⟨bN, (MSBoundedFormula.realize_listInf _ _ _).mpr fun φ hφ ↦ ?_⟩
      let φ' : F := ⟨φ, Finset.mem_toList.mp hφ⟩
      have hNσ := hN _ (Classical.choose_spec (hpre φ')).1
      rw [← MSStructure.withConstants_constantMap (L := L[[fun s ↦ ↥(A s)]]) instN] at hNσ
      have hpar : (fun r (u : BVar [s₀] r) ↦
          @constantMap S L[[fun s ↦ ↥(A s)]][[(BVar [s₀])]] N instN r
            (con (L := L[[fun s ↦ ↥(A s)]]) u)) =
          fun r u ↦ BVar.cons bN BVar.elimNil (s := r) u := by
        funext r u; cases u with | zero => rfl | succ w => cases w
      rw [hpar] at hNσ
      have hspec := (Classical.choose_spec (hpre φ')).2; dsimp only [φ'] at hspec
      rw [← hspec]; exact (realize_constSentToOneVar _ bN).mpr hNσ
    obtain ⟨b, hb⟩ := hsat A hA s₀ p hp
    exact ⟨b, fun σ hσ ↦ (realize_constSentToOneVar σ b).mp (hb _ ⟨σ, hσ, rfl⟩)⟩
  · let L' := L[[fun s ↦ ↥(A s)]]
    let ι := L'.lhomWithConstants (BVar [s₀])
    let Th_p : L'[[(BVar [s₀])]].MSTheory :=
      ι.onTheory (L'.completeTheory M) ∪ { σ | ∃ φ ∈ p, σ = oneVarToConstSent φ }
    have hsatT : Th_p.IsSatisfiable := by
      rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]; intro G hG; classical
      let Gp := G.filter (· ∈ { σ | ∃ φ ∈ p, σ = oneVarToConstSent φ })
      have hpre (σ : Gp) : ∃ φ ∈ p, σ.1 = oneVarToConstSent φ := (Finset.mem_filter.mp σ.2).2
      obtain ⟨b, hb⟩ := hp (Gp.attach.image fun σ ↦ Classical.choose (hpre σ)) fun φ hφ ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hφ) with ⟨σ, -, rfl⟩
        exact (Classical.choose_spec (hpre σ)).1
      let _ : L'[[(BVar [s₀])]].MSStructure M :=
        MSStructure.withConstants (L := L') fun r u ↦ BVar.cons b BVar.elimNil (s := r) u
      have _ : ι.IsExpansionOn M := LHom.isExpansionOn_withConstants (L := L')
        fun r u ↦ BVar.cons b BVar.elimNil (s := r) u
      refine MSTheory.isSatisfiable_of_models (L := L'[[(BVar [s₀])]]) M fun σ hσ ↦ ?_
      rcases hG hσ with hth | hpσ
      · exact (ι.models_onTheory (L'.completeTheory M)).mpr (fun _ h ↦ h) σ hth
      · let σ' : Gp := ⟨σ, Finset.mem_filter.mpr ⟨hσ, hpσ⟩⟩
        have hspec := (Classical.choose_spec (hpre σ')).2; dsimp only [σ'] at hspec
        rw [hspec, realize_oneVarToConstSent]
        exact hb _ (Finset.mem_image.mpr ⟨σ', Finset.mem_attach _ _, rfl⟩)
    obtain ⟨N, instN, hN⟩ := hsatT
    let _ : L'[[(BVar [s₀])]].MSStructure N := instN
    let _ : L'.MSStructure N := ι.reduct N; have _ : ι.IsExpansionOn N := ι.isExpansionOn_reduct N
    have hN_th : N ⊨ L'.completeTheory M :=
      (ι.models_onTheory (L'.completeTheory M)).mp fun σ hσ ↦ hN σ (Or.inl hσ)
    let vN : ∀ s, BVar [s₀] s → N s :=
      fun s u ↦ @constantMap S L'[[(BVar [s₀])]] N instN s (con (L := L') u)
    have _ : ∀ s, Small.{max (max u w₁) v w w} (N s) := fun _ ↦ small_self _
    obtain ⟨b, hb⟩ := hcomp A hA s₀ ((L'.completeTheory M).typeOf hN_th vN)
    refine ⟨b, fun φ hφ ↦ (realize_oneVarToConstSent φ b).mp (hb (oneVarToConstSent φ) ?_)⟩
    rw [MSTheory.mem_typeOf_iff]
    change @MSSentence.Realize S L'[[(BVar [s₀])]] N
      (@MSStructure.withConstants S L' N (ι.reduct N) (BVar [s₀]) vN) (oneVarToConstSent φ)
    rw [MSStructure.withConstants_constantMap (L := L') instN]
    exact hN _ (Or.inr ⟨φ, hφ, rfl⟩)

end PaperLib.FirstOrder.MSLanguage

end KappaSaturationDef

section OneStepRealization

universe u v w w' w₁ w₂

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage
open Cardinal Set

variable {S : Type w}

private structure FinRealizedOneType (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] : Type (max u v w w₁) where
  A : ∀ s, Set (M s)
  s₀ : S
  p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])
  finRealized : IsFinitelyRealized₁ L A s₀ p

private def OneTypeConst (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) [L.MSStructure M]
    (s : S) : Type (max u v w w₁) := { q : FinRealizedOneType L M // q.s₀ = s }

private def oneTypeSentence (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) [L.MSStructure M]
    (q : FinRealizedOneType L M)
    (φ : L[[fun s ↦ ↥(q.A s)]].MSBoundedFormula (fun _ ↦ Empty) [q.s₀]) :
    L[[fun s ↦ M s ⊕ OneTypeConst L M s]].MSSentence :=
  let β : S → Type (max u v w w₁) := fun s ↦ M s ⊕ OneTypeConst L M s
  let φ₁ := (LHom.mapConstants L fun _ (a : ↥(q.A _)) ↦ (Sum.inl a.1 : β _)).onBoundedFormula φ
  let φ₂ : L[[β]].MSFormula (BVar [q.s₀]) :=
    φ₁.mapVars fun ⦃_⦄ x ↦ match x with | Sum.inl e => e.elim | Sum.inr u => Sum.inl u
  φ₂.subst fun ⦃_⦄ u ↦ match u with | BVar.zero => conTerm (L := L) (α := β) (Sum.inr ⟨q, rfl⟩)

private lemma realize_oneTypeSentence_iff {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] {P : S → Type w₂} [L.MSStructure P]
    (g : ∀ s, M s → P s) (h : ∀ s, OneTypeConst L M s → P s) (q : FinRealizedOneType L M)
    (φ : L[[fun s ↦ ↥(q.A s)]].MSBoundedFormula (fun _ ↦ Empty) [q.s₀]) :
    @MSSentence.Realize S L[[fun s ↦ M s ⊕ OneTypeConst L M s]] P
        (MSStructure.withConstants (L := L) fun s x ↦ Sum.elim (g s) (h s) x)
        (oneTypeSentence L M q φ) ↔
      @MSBoundedFormula.Realize S L[[fun s ↦ ↥(q.A s)]] P
        (MSStructure.withConstants (L := L) fun s (a : ↥(q.A s)) ↦ g s a.1)
        (fun _ ↦ Empty) [q.s₀] φ (fun _ ↦ Empty.elim)
        (BVar.cons (h q.s₀ ⟨q, rfl⟩) BVar.elimNil) := by
  let β : S → Type (max u v w w₁) := fun s ↦ M s ⊕ OneTypeConst L M s
  let _ : L[[β]].MSStructure P :=
    MSStructure.withConstants (L := L) fun s x ↦ Sum.elim (g s) (h s) x
  let _ : L[[fun s ↦ ↥(q.A s)]].MSStructure P :=
    MSStructure.withConstants (L := L) fun s (a : ↥(q.A s)) ↦ g s a.1
  let mapA : L[[fun s ↦ ↥(q.A s)]] →ᴸ L[[β]] :=
    LHom.mapConstants L fun _ (a : ↥(q.A _)) ↦ (Sum.inl a.1 : β _)
  have _ : mapA.IsExpansionOn P := LHom.isExpansionOn_mapConstants_withConstants (L := L)
    (fun _ (a : ↥(q.A _)) ↦ (Sum.inl a.1 : β _)) (fun s x ↦ Sum.elim (g s) (h s) x)
  rw [MSSentence.realize_iff, oneTypeSentence, MSBoundedFormula.realize_subst,
    MSBoundedFormula.realize_mapVars, mapA.realize_onBoundedFormula]
  refine Eq.to_iff (congrArg₂ φ.Realize (funext fun _ ↦ funext fun e ↦ e.elim) ?_)
  funext r u; cases u with
  | zero =>
    change constantMap (L := L[[β]]) (M := P) (con (Sum.inr ⟨q, rfl⟩)) = h q.s₀ ⟨q, rfl⟩
    rw [constantMap_withConstants_con]; rfl
  | succ w => cases w

private def oneStepTheory (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) [L.MSStructure M] :
    L[[fun s ↦ M s ⊕ OneTypeConst L M s]].MSTheory :=
  (LHom.mapConstants L fun s (m : M s) ↦
      (Sum.inl m : M s ⊕ OneTypeConst L M s)).onTheory (elementaryDiagram L M) ∪
    { σ | ∃ (q : FinRealizedOneType L M) (φ : _) (_ : φ ∈ q.p), σ = oneTypeSentence L M q φ }

private lemma isSatisfiable_oneStepTheory (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] : (oneStepTheory L M).IsSatisfiable := by
  classical
  rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hF
  let β : S → Type (max u v w w₁) := fun s ↦ M s ⊕ OneTypeConst L M s
  let inlMap : L[[M]] →ᴸ L[[β]] := LHom.mapConstants L fun s (m : M s) ↦ (Sum.inl m : β s)
  let F_type := F.filter (· ∈ { σ | ∃ (q : FinRealizedOneType L M) (φ : _) (_ : φ ∈ q.p),
    σ = oneTypeSentence L M q φ })
  have hpre (σ : F_type) : ∃ (q : FinRealizedOneType L M) (φ : _) (_ : φ ∈ q.p),
      σ.1 = oneTypeSentence L M q φ := (Finset.mem_filter.mp σ.2).2
  let q_of : F_type → FinRealizedOneType L M := fun σ ↦ Classical.choose (hpre σ)
  let φ_of (σ : F_type) : L[[fun s ↦ ↥((q_of σ).A s)]].MSBoundedFormula (fun _ ↦ Empty)
      [(q_of σ).s₀] := Classical.choose (Classical.choose_spec (hpre σ))
  have hfib (q : FinRealizedOneType L M) : ∃ b : M q.s₀, ∀ x : F_type, ∀ hq : q_of x = q,
      (hq ▸ φ_of x).Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil) := by
    let Fq := (F_type.attach.subtype (fun x ↦ q_of x = q)).image
      fun (y : { x : F_type // q_of x = q }) ↦ y.2 ▸ φ_of y.1
    obtain ⟨b, hb⟩ := q.finRealized Fq fun ψ hψ ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hψ) with ⟨⟨x, hqx⟩, -, rfl⟩
      cases hqx; exact (Classical.choose_spec (Classical.choose_spec (hpre x))).1
    exact ⟨b, fun x hqx ↦ hb _ (Finset.mem_image.mpr ⟨⟨x, hqx⟩,
      Finset.mem_subtype.mpr (Finset.mem_attach _ _), rfl⟩)⟩
  let wit : ∀ s, OneTypeConst L M s → M s := fun _ ⟨q, hqs⟩ ↦ hqs ▸ Classical.choose (hfib q)
  let _ : L[[M]].MSStructure M := selfExpansion L M
  let _ : L[[β]].MSStructure M := MSStructure.withConstants (L := L) fun s x ↦ Sum.elim id (wit s) x
  have _ : inlMap.IsExpansionOn M := LHom.isExpansionOn_mapConstants_withConstants (L := L)
    (fun s (m : M s) ↦ (Sum.inl m : β s)) (fun s x ↦ Sum.elim id (wit s) x)
  refine MSTheory.isSatisfiable_of_models (L := L[[β]]) M fun σ hσ ↦ ?_
  rcases hF hσ with ⟨ξ, hξ, rfl⟩ | htype
  · exact (inlMap.realize_onSentence ξ).mpr hξ
  · let x : F_type := ⟨σ, Finset.mem_filter.mpr ⟨hσ, htype⟩⟩
    have hx_eq := (Classical.choose_spec (Classical.choose_spec (hpre x))).2
    dsimp only [x] at hx_eq
    rw [hx_eq, realize_oneTypeSentence_iff (L := L) (M := M) (fun _ ↦ id) wit (q_of x) (φ_of x)]
    exact Classical.choose_spec (hfib (q_of x)) x rfl

/-- Existence of a bundled one-step elementary extension realizing all finitely realized
`1`-variable partial types over `M`. -/
theorem exists_bundled_oneStepExtension (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] :
    ∃ (N : S → Type (max u v w w₁)) (instN : L.MSStructure N)
      (f : @ElementaryEmbedding S L M N _ instN),
      ∀ (A : ∀ s, Set (M s)) (s₀ : S)
        (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
        IsFinitelyRealized₁ L A s₀ p →
        ∃ c : N s₀, ∀ φ ∈ p,
          @MSBoundedFormula.Realize S L[[fun s ↦ ↥(A s)]] N
            (MSStructure.withConstants (L := L) fun s (a : ↥(A s)) ↦ f s a.1)
            (fun _ ↦ Empty) [s₀] φ (fun _ ↦ Empty.elim) (BVar.cons c BVar.elimNil) := by
  let β : S → Type (max u v w w₁) := fun s ↦ M s ⊕ OneTypeConst L M s
  obtain ⟨N, instNβ, hN⟩ := isSatisfiable_oneStepTheory L M
  let _ : L[[β]].MSStructure N := instNβ; let instN := (L.lhomWithConstants β).reduct N
  let fFun : ∀ s, M s → N s := fun s m ↦ @constantMap S L[[β]] N instNβ s (con (Sum.inl m))
  let hFun : ∀ s, OneTypeConst L M s → N s :=
    fun s c ↦ @constantMap S L[[β]] N instNβ s (con (Sum.inr c))
  let _ : L[[M]].MSStructure N := @MSStructure.withConstants S L N instN M fFun
  have _ : (LHom.mapConstants L fun s (m : M s) ↦ (Sum.inl m : β s)).IsExpansionOn N :=
    LHom.isExpansionOn_mapConstants_reduct (L := L) instNβ (fun s (m : M s) ↦ (Sum.inl m : β s))
  let f : @ElementaryEmbedding S L M N _ instN :=
    @elementaryEmbeddingOfModelsElementaryDiagram S L M N _ instN fFun fun ξ hξ ↦
      ((LHom.mapConstants L fun s (m : M s) ↦ (Sum.inl m : β s)).realize_onSentence ξ).mp
        (hN _ (Or.inl ⟨ξ, hξ, rfl⟩))
  refine ⟨N, instN, f, fun A s₀ p hp ↦ ?_⟩
  let q : FinRealizedOneType L M := ⟨A, s₀, p, hp⟩
  refine ⟨hFun s₀ ⟨q, rfl⟩, fun φ hφ ↦ ?_⟩
  have hreal := hN _ (Or.inr ⟨q, φ, hφ, rfl⟩)
  rw [← MSStructure.withConstants_constantMap (L := L) instNβ] at hreal
  have hsum : (fun s (x : β s) ↦ @constantMap S L[[β]] N instNβ s (con x)) =
      fun s x ↦ Sum.elim (fFun s) (hFun s) x := by funext s x; cases x <;> rfl
  rwa [hsum, realize_oneTypeSentence_iff (L := L) (M := M) fFun hFun q φ] at hreal

/-- One-step elementary extension carrier of `M : S → Type w₁` in universe `max u v w w₁`
realizing every finitely realized `1`-variable partial type over `M`. -/
@[expose] def OneStepExtension (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] : S → Type (max u v w w₁) :=
  Classical.choose (exists_bundled_oneStepExtension L M)

/-- Canonical multi-sorted `L`-structure on
`PaperLib.FirstOrder.MSLanguage.OneStepExtension`. -/
noncomputable instance instMSStructureOneStepExtension (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] : L.MSStructure (OneStepExtension L M) :=
  Classical.choose (Classical.choose_spec (exists_bundled_oneStepExtension L M))

/-- Canonical elementary embedding of `M` into
`PaperLib.FirstOrder.MSLanguage.OneStepExtension L M`. -/
@[expose] noncomputable def oneStepEmbedding (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] : M ↪ₑ[L] OneStepExtension L M :=
  Classical.choose
    (Classical.choose_spec (Classical.choose_spec (exists_bundled_oneStepExtension L M)))

private lemma exists_realize_oneStepExtension (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] (A : ∀ s, Set (M s)) (s₀ : S)
    (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]))
    (hp : IsFinitelyRealized₁ L A s₀ p) :
    ∃ c : OneStepExtension L M s₀, ∀ φ ∈ p,
      @MSBoundedFormula.Realize S L[[fun s ↦ ↥(A s)]] (OneStepExtension L M)
        (MSStructure.withConstants (L := L) fun s (a : ↥(A s)) ↦ oneStepEmbedding L M s a.1)
        (fun _ ↦ Empty) [s₀] φ (fun _ ↦ Empty.elim) (BVar.cons c BVar.elimNil) :=
  Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_bundled_oneStepExtension L M)))
    A s₀ p hp

/-- **One-Step Realization of All Small $1$-Types**: for every multi-sorted `L`-structure
`M : S → Type w₁` and every cardinal `κ : Cardinal.{w'}`, there exist an `L`-structure
`N : S → Type (max u v w w₁)` and an elementary embedding `f : M ↪ₑ[L] N` such that every finitely
realized `1`-variable partial type over any parameter subset `A : ∀ s, Set (M s)` with
`Cardinal.lift #(Σ s, ↥(A s)) < Cardinal.lift κ` is realized in `N` along `f` (allowing empty sort
carriers unconditionally). -/
theorem exists_elementaryEmbedding_realize_all_small_types (L : MSLanguage.{u, v, w} S)
    (κ : Cardinal.{w'}) (M : S → Type w₁) [L.MSStructure M] :
    ∃ (N : S → Type (max u v w w₁)) (instN : L.MSStructure N)
      (f : @ElementaryEmbedding S L M N _ instN),
      ∀ (A : ∀ s, Set (M s)),
        Cardinal.lift.{w'} #(Σ s, ↥(A s)) < Cardinal.lift.{max w w₁} κ →
        ∀ (s₀ : S) (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
          (∀ F : Finset (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]),
            (F : Set _) ⊆ p →
            ∃ b : M s₀, ∀ φ ∈ F, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons b BVar.elimNil)) →
          ∃ c : N s₀, ∀ φ ∈ p,
            @MSBoundedFormula.Realize S L[[fun s ↦ ↥(f s '' A s)]] N
              (instMSStructureSetConstants (fun s ↦ f s '' A s)) (fun _ ↦ Empty) [s₀]
              ((LHom.mapConstants L fun s (a : ↥(A s)) ↦
                (⟨f s a.1, a.1, a.2, rfl⟩ : ↥(f s '' A s))).onBoundedFormula φ)
              (fun _ ↦ Empty.elim) (BVar.cons c BVar.elimNil) := by
  refine ⟨OneStepExtension L M, inferInstance, oneStepEmbedding L M, fun A _ s₀ p hp ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_realize_oneStepExtension L M A s₀ p hp
  exact ⟨c, fun φ hφ ↦ (realize_mapConstants_image_iff (oneStepEmbedding L M) A φ _ _).mpr
    (hc φ hφ)⟩

end PaperLib.FirstOrder.MSLanguage

end OneStepRealization

section TransfiniteElementaryChain

universe u v w w₀ w₁ w₂

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage
open Cardinal Order Set

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

private structure ElemStage (L : MSLanguage.{u, v, w} S)
    (M : S → Type (max u v w w₀)) [L.MSStructure M] : Type (max u v w w₀ + 1) where
  Carrier : S → Type (max u v w w₀)
  struc : L.MSStructure Carrier
  fromBase : @ElementaryEmbedding S L M Carrier _ struc

private structure ElemChain (L : MSLanguage.{u, v, w} S) (M : S → Type (max u v w w₀))
    [L.MSStructure M] (J : Type*) [LinearOrder J] where
  st : J → ElemStage L M
  emb : ∀ i j, i ≤ j →
    @ElementaryEmbedding S L (st i).Carrier (st j).Carrier (st i).struc (st j).struc

section StageHelpers

variable {M : S → Type (max u v w w₀)} [L.MSStructure M]

private def castElemEmb {A A' B B' : ElemStage L M} (hA : A = A') (hB : B = B')
    (f : @ElementaryEmbedding S L A.Carrier B.Carrier A.struc B.struc) :
    @ElementaryEmbedding S L A'.Carrier B'.Carrier A'.struc B'.struc := hA ▸ hB ▸ f

private lemma heq_castElemEmb {A A' B B' : ElemStage L M} (hA : A = A') (hB : B = B')
    (f : @ElementaryEmbedding S L A.Carrier B.Carrier A.struc B.struc) :
    HEq (castElemEmb hA hB f) f := by subst hA; subst hB; rfl

private lemma heq_refl_of_eq {A B : ElemStage L M} (h : A = B) :
    HEq (@ElementaryEmbedding.refl S L A.Carrier A.struc)
      (@ElementaryEmbedding.refl S L B.Carrier B.struc) := by subst h; rfl

private lemma msComp_eq_of_heq {A₁ A₂ B₁ B₂ C₁ C₂ : ElemStage L M}
    {f₁ : @ElementaryEmbedding S L A₁.Carrier B₁.Carrier A₁.struc B₁.struc}
    {f₂ : @ElementaryEmbedding S L A₂.Carrier B₂.Carrier A₂.struc B₂.struc}
    {g₁ : @ElementaryEmbedding S L B₁.Carrier C₁.Carrier B₁.struc C₁.struc}
    {g₂ : @ElementaryEmbedding S L B₂.Carrier C₂.Carrier B₂.struc C₂.struc}
    {k₁ : @ElementaryEmbedding S L A₁.Carrier C₁.Carrier A₁.struc C₁.struc}
    {k₂ : @ElementaryEmbedding S L A₂.Carrier C₂.Carrier A₂.struc C₂.struc}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (hk : HEq k₁ k₂) (h : (@ElementaryEmbedding.comp S L A₁.Carrier B₁.Carrier A₁.struc B₁.struc
      C₁.Carrier C₁.struc g₁ f₁) = k₁) :
    (@ElementaryEmbedding.comp S L A₂.Carrier B₂.Carrier A₂.struc B₂.struc
      C₂.Carrier C₂.struc g₂ f₂) = k₂ := by
  subst hA; subst hB; subst hC; cases hf; cases hg; cases hk; exact h

private lemma realize_oneType_of_heq {A₁ A₂ B₁ B₂ : ElemStage L M}
    {f₁ : @ElementaryEmbedding S L A₁.Carrier B₁.Carrier A₁.struc B₁.struc}
    {f₂ : @ElementaryEmbedding S L A₂.Carrier B₂.Carrier A₂.struc B₂.struc}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hf : HEq f₁ f₂)
    (hr : ∀ (A : ∀ s, Set (A₁.Carrier s)) (s₀ : S)
      (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
      @IsFinitelyRealized₁ S L A₁.Carrier A₁.struc A s₀ p →
      ∃ c : B₁.Carrier s₀, ∀ φ ∈ p, @MSBoundedFormula.Realize S L[[fun s ↦ ↥(A s)]] B₁.Carrier
        (@MSStructure.withConstants S L B₁.Carrier B₁.struc (fun s ↦ ↥(A s))
          fun s (a : ↥(A s)) ↦ f₁ s a.1)
        (fun _ ↦ Empty) [s₀] φ (fun _ ↦ Empty.elim) (BVar.cons c BVar.elimNil))
    (A : ∀ s, Set (A₂.Carrier s)) (s₀ : S)
    (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]))
    (hp : @IsFinitelyRealized₁ S L A₂.Carrier A₂.struc A s₀ p) :
    ∃ c : B₂.Carrier s₀, ∀ φ ∈ p, @MSBoundedFormula.Realize S L[[fun s ↦ ↥(A s)]] B₂.Carrier
      (@MSStructure.withConstants S L B₂.Carrier B₂.struc (fun s ↦ ↥(A s))
        fun s (a : ↥(A s)) ↦ f₂ s a.1)
      (fun _ ↦ Empty) [s₀] φ (fun _ ↦ Empty.elim) (BVar.cons c BVar.elimNil) := by
  subst hA; subst hB; cases hf; exact hr A s₀ p hp

private def ElemChain.IsSaturating {J : Type*} [LinearOrder J] (C : ElemChain L M J) : Prop :=
  (∀ i : J, C.emb i i le_rfl = @ElementaryEmbedding.refl S L (C.st i).Carrier (C.st i).struc) ∧
  (∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k),
    (@ElementaryEmbedding.comp S L (C.st i).Carrier (C.st j).Carrier (C.st i).struc
      (C.st j).struc (C.st k).Carrier (C.st k).struc (C.emb j k hjk) (C.emb i j hij)) =
      C.emb i k (hij.trans hjk)) ∧
  (∀ {i j : J} (_ : i < j) (A : ∀ s, Set ((C.st i).Carrier s)) (s₀ : S)
    (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
    @IsFinitelyRealized₁ S L (C.st i).Carrier (C.st i).struc A s₀ p →
    ∃ c : (C.st j).Carrier s₀, ∀ φ ∈ p, @MSBoundedFormula.Realize S L[[fun s ↦ ↥(A s)]]
      (C.st j).Carrier (@MSStructure.withConstants S L (C.st j).Carrier (C.st j).struc
        (fun s ↦ ↥(A s)) fun s a ↦ C.emb i j ‹i < j›.le s a.1)
      (fun _ ↦ Empty) [s₀] φ (fun _ ↦ Empty.elim) (BVar.cons c BVar.elimNil))

private lemma ElemChain.IsSaturating.isMSDirectedSystem {J : Type*} [LinearOrder J]
    {C : ElemChain L M J} (hC : C.IsSaturating) :
    @IsMSDirectedSystem S L J _ (fun j ↦ (C.st j).Carrier) (fun j ↦ (C.st j).struc)
      (fun i j h ↦ @ElementaryEmbedding.toEmbedding S L (C.st i).Carrier (C.st j).Carrier
        (C.st i).struc (C.st j).struc (C.emb i j h)) := by
  let _ : ∀ j, L.MSStructure (C.st j).Carrier := fun j ↦ (C.st j).struc
  refine ⟨fun i hii s x ↦ ?_, fun i j k hij hjk s x ↦ ?_⟩
  · have hii' : hii = le_rfl := rfl
    rw [hii', ElementaryEmbedding.toEmbedding_apply, hC.1 i, ElementaryEmbedding.refl_apply]
  · simp only [ElementaryEmbedding.toEmbedding_apply, ← ElementaryEmbedding.comp_apply,
      hC.2.1 hij hjk]

end StageHelpers

private abbrev PartialChain (L : MSLanguage.{u, v, w} S) (M : S → Type (max u v w w₀))
    [L.MSStructure M] (ι : Type (max u v w w₀)) [LinearOrder ι] : Type (max u v w w₀ + 1) :=
  Σ S_set : { S_set : Set ι // IsLowerSet S_set }, { C : ElemChain L M ↥S_set.1 // C.IsSaturating }

section PartialChainHelpers

variable {M : S → Type (max u v w w₀)} [L.MSStructure M]

private def PartialChain.Rel {ι : Type (max u v w w₀)} [LinearOrder ι]
    (P Q : PartialChain L M ι) : Prop :=
  ∃ hsub : P.1.1 ⊆ Q.1.1,
    (∀ (i : ι) (hi : i ∈ P.1.1), P.2.1.st ⟨i, hi⟩ = Q.2.1.st ⟨i, hsub hi⟩) ∧
    (∀ (i j : ι) (hi : i ∈ P.1.1) (hj : j ∈ P.1.1) (hij : i ≤ j),
      HEq (P.2.1.emb ⟨i, hi⟩ ⟨j, hj⟩ hij) (Q.2.1.emb ⟨i, hsub hi⟩ ⟨j, hsub hj⟩ hij))

private lemma PartialChain.rel_refl {ι : Type (max u v w w₀)} [LinearOrder ι]
    (P : PartialChain L M ι) : PartialChain.Rel P P :=
  ⟨Subset.rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ HEq.rfl⟩

private lemma PartialChain.rel_trans {ι : Type (max u v w w₀)} [LinearOrder ι]
    {P Q R : PartialChain L M ι} (hPQ : PartialChain.Rel P Q) (hQR : PartialChain.Rel Q R) :
    PartialChain.Rel P R := by
  rcases hPQ with ⟨hsubPQ, hstPQ, hePQ⟩; rcases hQR with ⟨hsubQR, hstQR, heQR⟩
  exact ⟨hsubPQ.trans hsubQR, fun i hi ↦ (hstPQ i hi).trans (hstQR i (hsubPQ hi)),
    fun i j hi hj hij ↦ (hePQ i j hi hj hij).trans (heQR i j (hsubPQ hi) (hsubPQ hj) hij)⟩

private lemma PartialChain.exists_upper_bound_of_isChain {ι : Type (max u v w w₀)} [LinearOrder ι]
    (c : Set (PartialChain L M ι)) (hc : IsChain PartialChain.Rel c) :
    ∃ ub : PartialChain L M ι, ∀ P ∈ c, PartialChain.Rel P ub := by
  classical
  have htot {P Q : PartialChain L M ι} (hP : P ∈ c) (hQ : Q ∈ c) :
      PartialChain.Rel P Q ∨ PartialChain.Rel Q P :=
    if hPQ : P = Q then Or.inl (hPQ ▸ PartialChain.rel_refl P) else hc hP hQ hPQ
  let S_ub : Set ι := ⋃ P ∈ c, P.1.1
  have hS_ub : IsLowerSet S_ub := fun i j hij hi ↦ by
    rcases mem_iUnion₂.mp hi with ⟨P, hPc, hiP⟩; exact mem_iUnion₂.mpr ⟨P, hPc, P.1.2 hij hiP⟩
  have hex (x : ↥S_ub) : ∃ P : PartialChain L M ι, P ∈ c ∧ x.1 ∈ P.1.1 := by
    rcases mem_iUnion₂.mp x.2 with ⟨P, hPc, hxP⟩; exact ⟨P, hPc, hxP⟩
  let wit : ↥S_ub → PartialChain L M ι := fun x ↦ Classical.choose (hex x)
  have hwit_c (x : ↥S_ub) : wit x ∈ c := (Classical.choose_spec (hex x)).1
  have hwit_mem (x : ↥S_ub) : x.1 ∈ (wit x).1.1 := (Classical.choose_spec (hex x)).2
  have hst_xy (x y : ↥S_ub) (hxy : x ≤ y) :
      (wit y).2.1.st ⟨x.1, (wit y).1.2 hxy (hwit_mem y)⟩ = (wit x).2.1.st ⟨x.1, hwit_mem x⟩ := by
    rcases htot (hwit_c y) (hwit_c x) with ⟨_, hst, -⟩ | ⟨_, hst, -⟩
    · exact hst x.1 ((wit y).1.2 hxy (hwit_mem y))
    · exact (hst x.1 (hwit_mem x)).symm
  let C_ub : ElemChain L M ↥S_ub :=
    { st := fun x ↦ (wit x).2.1.st ⟨x.1, hwit_mem x⟩
      emb := fun x y hxy ↦ castElemEmb (hst_xy x y hxy) rfl
        ((wit y).2.1.emb ⟨x.1, (wit y).1.2 hxy (hwit_mem y)⟩ ⟨y.1, hwit_mem y⟩ hxy) }
  have hagree {P : PartialChain L M ι} (hPc : P ∈ c) (x : ↥S_ub) (hxP : x.1 ∈ P.1.1) :
      P.2.1.st ⟨x.1, hxP⟩ = C_ub.st x := by
    rcases htot hPc (hwit_c x) with ⟨_, hst, -⟩ | ⟨_, hst, -⟩
    · exact hst x.1 hxP
    · exact (hst x.1 (hwit_mem x)).symm
  have hemb_heq {P : PartialChain L M ι} (hPc : P ∈ c) (x y : ↥S_ub)
      (hxP : x.1 ∈ P.1.1) (hyP : y.1 ∈ P.1.1) (hxy : x ≤ y) :
      HEq (P.2.1.emb ⟨x.1, hxP⟩ ⟨y.1, hyP⟩ hxy) (C_ub.emb x y hxy) := by
    have htr := heq_castElemEmb (hst_xy x y hxy) rfl
      ((wit y).2.1.emb ⟨x.1, (wit y).1.2 hxy (hwit_mem y)⟩ ⟨y.1, hwit_mem y⟩ hxy)
    rcases htot hPc (hwit_c y) with ⟨_, _, he⟩ | ⟨_, _, he⟩
    · exact (he x.1 y.1 hxP hyP hxy).trans htr.symm
    · exact (he x.1 y.1 ((wit y).1.2 hxy (hwit_mem y)) (hwit_mem y) hxy).symm.trans htr.symm
  have hsat_ub : C_ub.IsSaturating :=
    ⟨fun x ↦ (eq_of_heq (hemb_heq (hwit_c x) x x (hwit_mem x) (hwit_mem x) le_rfl)).symm.trans
       ((wit x).2.2.1 ⟨x.1, hwit_mem x⟩),
     fun {x y z} hxy hyz ↦ by
       let P := wit z; have hPc := hwit_c z; have hzP := hwit_mem z
       have hyP := P.1.2 hyz hzP; have hxP := P.1.2 hxy hyP
       exact msComp_eq_of_heq (hagree hPc x hxP) (hagree hPc y hyP) (hagree hPc z hzP)
         (hemb_heq hPc x y hxP hyP hxy) (hemb_heq hPc y z hyP hzP hyz)
         (hemb_heq hPc x z hxP hzP (hxy.trans hyz)) (P.2.2.2.1 hxy hyz),
     fun {x y} hlt A s₀ p hp ↦ by
       let P := wit y; have hPc := hwit_c y; have hyP := hwit_mem y; have hxP := P.1.2 hlt.le hyP
       exact realize_oneType_of_heq (hagree hPc x hxP) (hagree hPc y hyP)
         (hemb_heq hPc x y hxP hyP hlt.le) (fun A' s₀' p' hp' ↦ P.2.2.2.2 hlt A' s₀' p' hp')
         A s₀ p hp⟩
  refine ⟨⟨⟨S_ub, hS_ub⟩, ⟨C_ub, hsat_ub⟩⟩, fun P hPc ↦ ?_⟩
  have hsub : P.1.1 ⊆ S_ub := fun i hi ↦ mem_iUnion₂.mpr ⟨P, hPc, hi⟩
  exact ⟨hsub, fun i hi ↦ hagree hPc ⟨i, hsub hi⟩ hi,
    fun i j hi hj hij ↦ hemb_heq hPc ⟨i, hsub hi⟩ ⟨j, hsub hj⟩ hi hj hij⟩

private noncomputable def extendStage {ι : Type (max u v w w₀)} (P_dom : Set ι)
    (st : ↥P_dom → ElemStage L M) (top : ElemStage L M) (u : ι) : ElemStage L M := by
  classical
  exact if hu : u ∈ P_dom then st ⟨u, hu⟩ else top

private lemma extendStage_pos {ι : Type (max u v w w₀)} {P_dom : Set ι}
    {st : ↥P_dom → ElemStage L M} {top : ElemStage L M} {u : ι} (hu : u ∈ P_dom) :
    extendStage P_dom st top u = st ⟨u, hu⟩ := by
  classical
  simp [extendStage, hu]

private lemma extendStage_neg {ι : Type (max u v w w₀)} {P_dom : Set ι}
    {st : ↥P_dom → ElemStage L M} {top : ElemStage L M} {u : ι} (hu : u ∉ P_dom) :
    extendStage P_dom st top u = top := by
  classical
  simp [extendStage, hu]

private lemma PartialChain.eq_univ_of_maximal {ι : Type (max u v w w₀)} [LinearOrder ι]
    [WellFoundedLT ι] {m : PartialChain L M ι}
    (hm_max : ∀ a : PartialChain L M ι, PartialChain.Rel m a → PartialChain.Rel a m) :
    m.1.1 = Set.univ := by
  classical
  by_contra hne_univ
  have hcompl : (m.1.1)ᶜ.Nonempty := nonempty_compl.mpr hne_univ
  let i₀ : ι := (wellFounded_lt (α := ι)).min (m.1.1)ᶜ hcompl
  have hi₀_not : i₀ ∉ m.1.1 := (wellFounded_lt (α := ι)).min_mem (m.1.1)ᶜ hcompl
  have hS_eq : m.1.1 = Iio i₀ := by
    ext j; simp only [mem_Iio]
    exact ⟨fun hj ↦ by_contra fun hle ↦ hi₀_not (m.1.2 (le_of_not_gt hle) hj),
      fun hj ↦ by_contra fun hj_not ↦ (wellFounded_lt (α := ι)).not_lt_min (m.1.1)ᶜ hj_not hj⟩
  let S' : Set ι := insert i₀ m.1.1
  have hS' : IsLowerSet S' := fun j k hkj hk ↦ by
    rcases mem_insert_iff.mp hk with rfl | hk_m
    · rcases hkj.eq_or_lt with rfl | hlt
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (hS_eq.symm ▸ hlt)
    · exact mem_insert_of_mem _ (m.1.2 hkj hk_m)
  by_cases hne : Nonempty ↥m.1.1
  · let _ : ∀ j : ↥m.1.1, L.MSStructure (m.2.1.st j).Carrier := fun j ↦ (m.2.1.st j).struc
    let fEmb : ∀ a b, a ≤ b → (m.2.1.st a).Carrier ↪[L] (m.2.1.st b).Carrier :=
      fun a b h ↦ (m.2.1.emb a b h).toEmbedding
    have hdir := m.2.2.isMSDirectedSystem
    let Lim := MSDirectLimit (fun j ↦ (m.2.1.st j).Carrier) fEmb hdir
    let ofElem : ∀ x : ↥m.1.1, (m.2.1.st x).Carrier ↪ₑ[L] Lim :=
      MSDirectLimit.ofElementary hdir (fun a b h {_} φ v ↦ (m.2.1.emb a b h).map_formula' φ v)
    let eStep : Lim ↪ₑ[L] OneStepExtension L Lim := oneStepEmbedding L Lim
    let x₀ : ↥m.1.1 := Classical.arbitrary _
    let intoTop : ∀ x : ↥m.1.1, (m.2.1.st x).Carrier ↪ₑ[L] OneStepExtension L Lim :=
      fun x ↦ eStep.comp (ofElem x)
    let topSt : ElemStage L M :=
      ⟨OneStepExtension L Lim, inferInstance, (intoTop x₀).comp (m.2.1.st x₀).fromBase⟩
    let st' : ↥S' → ElemStage L M := fun u ↦ extendStage m.1.1 m.2.1.st topSt u.1
    have hst_pos {u : ↥S'} (hu : u.1 ∈ m.1.1) : st' u = m.2.1.st ⟨u.1, hu⟩ := extendStage_pos hu
    have hst_neg {u : ↥S'} (hu : u.1 ∉ m.1.1) : st' u = topSt := extendStage_neg hu
    have hbad {u v : ↥S'} (huv : u ≤ v) (hnu : u.1 ∉ m.1.1) (hv : v.1 ∈ m.1.1) : False :=
      (not_lt.mpr huv) (Subtype.mk_lt_mk.mpr
        (((mem_insert_iff.mp u.2).resolve_right hnu) ▸ (mem_Iio.mp (hS_eq ▸ hv))))
    let emb' : ∀ u v : ↥S', u ≤ v →
        @ElementaryEmbedding S L (st' u).Carrier (st' v).Carrier (st' u).struc (st' v).struc :=
      fun u v huv ↦
        if hu : u.1 ∈ m.1.1 then
          if hv : v.1 ∈ m.1.1 then
            castElemEmb (hst_pos hu).symm (hst_pos hv).symm (m.2.1.emb ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv)
          else castElemEmb (hst_pos hu).symm (hst_neg hv).symm (intoTop ⟨u.1, hu⟩)
        else if hv : v.1 ∈ m.1.1 then False.elim (hbad huv hu hv)
        else castElemEmb (hst_neg hu).symm (hst_neg hv).symm
          (ElementaryEmbedding.refl L topSt.Carrier)
    have heq_pos {u v : ↥S'} (hu : u.1 ∈ m.1.1) (hv : v.1 ∈ m.1.1) (huv : u ≤ v) :
        HEq (emb' u v huv) (m.2.1.emb ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv) := by
      dsimp only [emb']; split_ifs; exact heq_castElemEmb _ _ _
    have heq_top {u v : ↥S'} (hu : u.1 ∈ m.1.1) (hv : v.1 ∉ m.1.1) (huv : u ≤ v) :
        HEq (emb' u v huv) (intoTop ⟨u.1, hu⟩) := by
      dsimp only [emb']; split_ifs; exact heq_castElemEmb _ _ _
    have heq_refl {u v : ↥S'} (hu : u.1 ∉ m.1.1) (hv : v.1 ∉ m.1.1) (huv : u ≤ v) :
        HEq (emb' u v huv) (@ElementaryEmbedding.refl S L topSt.Carrier topSt.struc) := by
      dsimp only [emb']; split_ifs; exact heq_castElemEmb _ _ _
    have hsat' : (⟨st', emb'⟩ : ElemChain L M ↥S').IsSaturating := by
      let _ : ∀ u : ↥S', L.MSStructure (st' u).Carrier := fun u ↦ (st' u).struc
      refine ⟨fun u ↦ ?_, fun {u v w} huv hvw ↦ ?_, fun {u v} hlt A s₀ p hp ↦ ?_⟩
      · by_cases hu : u.1 ∈ m.1.1
        · exact eq_of_heq ((heq_pos hu hu le_rfl).trans (by
            rw [m.2.2.1 ⟨u.1, hu⟩]; exact heq_refl_of_eq (hst_pos hu).symm))
        · exact eq_of_heq ((heq_refl hu hu le_rfl).trans (heq_refl_of_eq (hst_neg hu).symm))
      · by_cases hu : u.1 ∈ m.1.1 <;> by_cases hv : v.1 ∈ m.1.1 <;> by_cases hw : w.1 ∈ m.1.1
        · exact msComp_eq_of_heq (hst_pos hu).symm (hst_pos hv).symm (hst_pos hw).symm
            (heq_pos hu hv huv).symm (heq_pos hv hw hvw).symm (heq_pos hu hw (huv.trans hvw)).symm
            (m.2.2.2.1 huv hvw)
        · have hcomm : (intoTop ⟨v.1, hv⟩).comp (m.2.1.emb ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv) =
              intoTop ⟨u.1, hu⟩ := by
            ext s z; exact congrArg (eStep s) (MSDirectLimit.ofStage_map hdir huv s z)
          exact msComp_eq_of_heq (hst_pos hu).symm (hst_pos hv).symm (hst_neg hw).symm
            (heq_pos hu hv huv).symm (heq_top hv hw hvw).symm (heq_top hu hw (huv.trans hvw)).symm
            hcomm
        · exact False.elim (hbad hvw hv hw)
        · exact msComp_eq_of_heq (hst_pos hu).symm (hst_neg hv).symm (hst_neg hw).symm
            (heq_top hu hv huv).symm (heq_refl hv hw hvw).symm (heq_top hu hw (huv.trans hvw)).symm
            (by ext s z; rfl)
        · exact False.elim (hbad huv hu hv)
        · exact False.elim (hbad huv hu hv)
        · exact False.elim (hbad hvw hv hw)
        · exact msComp_eq_of_heq (hst_neg hu).symm (hst_neg hv).symm (hst_neg hw).symm
            (heq_refl hu hv huv).symm (heq_refl hv hw hvw).symm
            (heq_refl hu hw (huv.trans hvw)).symm (by ext s z; rfl)
      · by_cases hv : v.1 ∈ m.1.1
        · have hu := m.1.2 hlt.le hv
          exact realize_oneType_of_heq (hst_pos hu).symm (hst_pos hv).symm
            (heq_pos hu hv hlt.le).symm
            (fun A' s₀' p' hp' ↦ m.2.2.2.2 (Subtype.mk_lt_mk.mpr hlt) A' s₀' p' hp') A s₀ p hp
        · have hu : u.1 ∈ m.1.1 := hS_eq.symm ▸ ((mem_insert_iff.mp v.2).resolve_right hv ▸ hlt)
          refine realize_oneType_of_heq (hst_pos hu).symm (hst_neg hv).symm
            (heq_top hu hv hlt.le).symm (fun A' s₀' p' hp' ↦ ?_) A s₀ p hp
          let A_lim : ∀ s, Set (Lim s) := fun s ↦ ofElem ⟨u.1, hu⟩ s '' A' s
          let mapA : ∀ s, ↥(A' s) → ↥(A_lim s) := fun s a ↦ ⟨ofElem ⟨u.1, hu⟩ s a.1, a.1, a.2, rfl⟩
          let τ : L[[fun s ↦ ↥(A' s)]] →ᴸ L[[fun s ↦ ↥(A_lim s)]] := LHom.mapConstants L mapA
          obtain ⟨c, hc⟩ := exists_realize_oneStepExtension L Lim A_lim s₀'
            (τ.onBoundedFormula '' p')
            (finRealized_mapConstants_of_elem_left (ofElem ⟨u.1, hu⟩) mapA (fun _ _ ↦ rfl) hp')
          refine ⟨c, fun φ hφ ↦ ?_⟩
          let _ : L[[fun s ↦ ↥(A' s)]].MSStructure (OneStepExtension L Lim) :=
            MSStructure.withConstants (L := L) fun s a ↦ eStep s (ofElem ⟨u.1, hu⟩ s a.1)
          let _ : L[[fun s ↦ ↥(A_lim s)]].MSStructure (OneStepExtension L Lim) :=
            MSStructure.withConstants (L := L) fun s b ↦ eStep s b.1
          have _ : τ.IsExpansionOn (OneStepExtension L Lim) :=
            LHom.isExpansionOn_mapConstants_withConstants (L := L) mapA (fun s b ↦ eStep s b.1)
          exact (τ.realize_onBoundedFormula φ (fun _ ↦ Empty.elim)
            (BVar.cons c BVar.elimNil)).mp (hc _ ⟨φ, hφ, rfl⟩)
    obtain ⟨hsub_back, -⟩ := hm_max ⟨⟨S', hS'⟩, ⟨⟨st', emb'⟩, hsat'⟩⟩ ⟨subset_insert i₀ m.1.1,
      fun i hi ↦ (hst_pos (u := ⟨i, subset_insert _ _ hi⟩) hi).symm,
      fun i j hi hj hij ↦ (@heq_pos ⟨i, subset_insert _ _ hi⟩ ⟨j, subset_insert _ _ hj⟩
        hi hj hij).symm⟩
    exact hi₀_not (hsub_back (mem_insert i₀ m.1.1))
  · let st' : ↥S' → ElemStage L M := fun _ ↦ ⟨M, inferInstance, ElementaryEmbedding.refl L M⟩
    let emb' : ∀ u v : ↥S', u ≤ v →
        @ElementaryEmbedding S L (st' u).Carrier (st' v).Carrier (st' u).struc (st' v).struc :=
      fun _ _ _ ↦ ElementaryEmbedding.refl L M
    have hsat' : (⟨st', emb'⟩ : ElemChain L M ↥S').IsSaturating :=
      ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun {u v} hlt _ _ _ _ ↦
        False.elim (hne ⟨⟨u.1, (mem_insert_iff.mp u.2).resolve_left fun hu ↦
          ((mem_insert_iff.mp v.2).elim (fun hv ↦ ne_of_lt hlt (Subtype.ext (hu.trans hv.symm)))
            fun hv ↦ hne ⟨⟨v.1, hv⟩⟩)⟩⟩)⟩
    obtain ⟨hsub_back, -⟩ := hm_max ⟨⟨S', hS'⟩, ⟨⟨st', emb'⟩, hsat'⟩⟩ ⟨subset_insert i₀ m.1.1,
      fun i hi ↦ False.elim (hne ⟨⟨i, hi⟩⟩), fun i _ hi _ _ ↦ False.elim (hne ⟨⟨i, hi⟩⟩)⟩
    exact hi₀_not (hsub_back (mem_insert i₀ m.1.1))

private lemma exists_isMSKappaSaturated_of_elemChain
    {κ : Cardinal.{max u v w w₀}} {ι : Type (max u v w w₀)} [LinearOrder ι]
    (hcof_inf : ℵ₀ ≤ Order.cof ι) (hcof_κ : κ ≤ Order.cof ι)
    (C : ElemChain L M ι) (hC : C.IsSaturating) :
    ∃ (N : S → Type (max u v w w₀)) (instN : L.MSStructure N)
      (_ : @ElementaryEmbedding S L M N _ instN), @IsMSKappaSaturated S L κ N instN := by
  have hcof_one : 1 < Order.cof ι := Cardinal.one_lt_aleph0.trans_le hcof_inf
  have _ : Nonempty ι := Order.cof_ne_zero_iff.mp (zero_lt_one.trans hcof_one).ne'
  let _ : ∀ j : ι, L.MSStructure (C.st j).Carrier := fun j ↦ (C.st j).struc
  let fEmb : ∀ i j, i ≤ j → (C.st i).Carrier ↪[L] (C.st j).Carrier :=
    fun i j h ↦ (C.emb i j h).toEmbedding
  have hdir := hC.isMSDirectedSystem
  let Lim : S → Type (max u v w w₀) := MSDirectLimit (fun j ↦ (C.st j).Carrier) fEmb hdir
  let ofElem : ∀ i : ι, (C.st i).Carrier ↪ₑ[L] Lim :=
    MSDirectLimit.ofElementary hdir (fun i j h {_} φ v ↦ (C.emb i j h).map_formula' φ v)
  refine ⟨Lim, inferInstance, (ofElem (Classical.arbitrary ι)).comp
    (C.st (Classical.arbitrary ι)).fromBase, fun A hA s₀ p hp ↦ ?_⟩
  have hA_cof : #(Σ s, ↥(A s)) < Order.cof ι := by
    rw [Cardinal.lift_id, Cardinal.lift_id] at hA; exact hA.trans_le hcof_κ
  have hrep (x : Σ s, ↥(A s)) : ∃ q : Σ i : ι, (C.st i).Carrier x.1,
      ofElem q.1 x.1 q.2 = x.2.1 := by
    obtain ⟨i, y, hy⟩ := MSDirectLimit.exists_ofStage hdir x.1 x.2.1; exact ⟨⟨i, y⟩, hy⟩
  let pick : (Σ s, ↥(A s)) → Σ (i : ι) (s : S), (C.st i).Carrier s :=
    fun x ↦ ⟨(Classical.choose (hrep x)).1, x.1, (Classical.choose (hrep x)).2⟩
  have hnot_cof : ¬ IsCofinal (range fun x ↦ (pick x).1) := fun hcof ↦
    not_le_of_gt (Cardinal.mk_range_le.trans_lt hA_cof) (Order.cof_le hcof)
  dsimp only [IsCofinal] at hnot_cof; push Not at hnot_cof; obtain ⟨i₀, hi₀⟩ := hnot_cof
  have hle (x : Σ s, ↥(A s)) : (pick x).1 ≤ i₀ := (hi₀ _ (mem_range_self x)).le
  have hnot_cof_i₀ : ¬ IsCofinal ({i₀} : Set ι) := fun hc ↦
    not_lt_of_ge ((Order.cof_le hc).trans_eq (Cardinal.mk_singleton i₀)) hcof_one
  dsimp only [IsCofinal] at hnot_cof_i₀; push Not at hnot_cof_i₀
  obtain ⟨j₀, hj₀⟩ := hnot_cof_i₀
  have hij₀ : i₀ < j₀ := hj₀ i₀ (mem_singleton i₀)
  let B : ∀ s, Set ((C.st i₀).Carrier s) := fun s ↦ ofElem i₀ s ⁻¹' A s
  have hsurjB (s) (a : ↥(A s)) : ∃ b : ↥(B s), ofElem i₀ s b.1 = a.1 := by
    let x : Σ r, ↥(A r) := ⟨s, a⟩
    let b0 := C.emb (pick x).1 i₀ (hle x) s (pick x).2.2
    have hb0 : ofElem i₀ s b0 = a.1 :=
      (MSDirectLimit.ofStage_map hdir (hle x) s (pick x).2.2 : _).trans
        (Classical.choose_spec (hrep x))
    exact ⟨⟨b0, by simp [B, hb0]⟩, hb0⟩
  classical
  let mapBA : ∀ s, ↥(A s) → ↥(B s) := fun s a ↦ Classical.choose (hsurjB s a)
  have hmapBA (s) (a : ↥(A s)) : ofElem i₀ s (mapBA s a).1 = a.1 :=
    Classical.choose_spec (hsurjB s a)
  let τ : L[[fun s ↦ ↥(A s)]] →ᴸ L[[fun s ↦ ↥(B s)]] := LHom.mapConstants L mapBA
  let _ : L[[fun s ↦ ↥(B s)]].MSStructure Lim :=
    MSStructure.withConstants (L := L) fun s (b : ↥(B s)) ↦ ofElem i₀ s b.1
  have _ : τ.IsExpansionOn Lim := by
    have hpar : (fun s a ↦ ofElem i₀ s (mapBA s a).1) = fun _ (a : ↥(A _)) ↦ a.1 :=
      funext fun s ↦ funext (hmapBA s)
    have heq := LHom.isExpansionOn_mapConstants_withConstants (L := L) mapBA
      (fun s (b : ↥(B s)) ↦ ofElem i₀ s b.1)
    rwa [hpar] at heq
  have hp₀ : @IsFinitelyRealized₁ S L (C.st i₀).Carrier (C.st i₀).struc B s₀
      (τ.onBoundedFormula '' p) := fun F₀ hF₀ ↦ by
    have hpre (ψ : F₀) : ∃ φ ∈ p, τ.onBoundedFormula φ = ψ.1 := hF₀ ψ.2
    let F := F₀.attach.image fun ψ ↦ Classical.choose (hpre ψ)
    obtain ⟨b_lim, hb_lim⟩ := hp F fun φ hφ ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hφ) with ⟨ψ, -, rfl⟩
      exact (Classical.choose_spec (hpre ψ)).1
    let σ_lim : L[[fun s ↦ ↥(A s)]].MSSentence := (MSBoundedFormula.listInf F.toList).ex s₀
    have hσ₀_i₀ : @MSSentence.Realize S L[[fun s ↦ ↥(B s)]] (C.st i₀).Carrier
        (@instMSStructureSetConstants S L (C.st i₀).Carrier (C.st i₀).struc B)
        (τ.onSentence σ_lim) := by
      have hmap := ElementaryEmbedding.map_boundedFormula_withConstants (ofElem i₀)
        (fun _ (b : ↥(B _)) ↦ b.1) (τ.onSentence σ_lim) (fun _ ↦ Empty.elim) BVar.elimNil
      have hv : (fun s (a : Empty) ↦ ofElem i₀ s (Empty.elim a)) = fun _ ↦ Empty.elim := by
        funext _ a; exact a.elim
      rw [hv, BVar.eq_elimNil (fun ⦃s⦄ u ↦ ofElem i₀ s (BVar.elimNil u))] at hmap
      exact hmap.mp ((τ.realize_onSentence σ_lim).mpr (by
        rw [MSSentence.realize_iff, MSBoundedFormula.realize_ex]
        exact ⟨b_lim, (MSBoundedFormula.realize_listInf _ _ _).mpr fun φ hφ ↦
          hb_lim φ (Finset.mem_toList.mp hφ)⟩))
    change ((τ.onBoundedFormula (MSBoundedFormula.listInf F.toList)).ex s₀).Realize
      (fun _ ↦ Empty.elim) BVar.elimNil at hσ₀_i₀
    rw [MSBoundedFormula.realize_ex] at hσ₀_i₀; obtain ⟨b₀, hb₀⟩ := hσ₀_i₀
    have hlist (l : List (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])) :
        τ.onBoundedFormula (MSBoundedFormula.listInf l) =
          MSBoundedFormula.listInf (l.map τ.onBoundedFormula) := by
      induction l with | nil => rfl | cons θ tl ih => exact congrArg (τ.onBoundedFormula θ ⊓ ·) ih
    rw [hlist, MSBoundedFormula.realize_listInf] at hb₀
    refine ⟨b₀, fun ψ hψ ↦ ?_⟩
    let ψ' : F₀ := ⟨ψ, hψ⟩
    have hspec := (Classical.choose_spec (hpre ψ')).2; dsimp only [ψ'] at hspec; rw [← hspec]
    exact hb₀ _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr
      (Finset.mem_image.mpr ⟨ψ', Finset.mem_attach _ _, rfl⟩), rfl⟩)
  obtain ⟨c₀, hc₀⟩ := hC.2.2 hij₀ B s₀ (τ.onBoundedFormula '' p) hp₀
  refine ⟨ofElem j₀ s₀ c₀, fun φ hφ ↦ ?_⟩
  have hmap := ElementaryEmbedding.map_boundedFormula_withConstants (ofElem j₀)
    (fun s (b : ↥(B s)) ↦ C.emb i₀ j₀ hij₀.le s b.1) (τ.onBoundedFormula φ)
    (fun _ ↦ Empty.elim) (BVar.cons c₀ BVar.elimNil)
  have hpar : (fun s (b : ↥(B s)) ↦ ofElem j₀ s (C.emb i₀ j₀ hij₀.le s b.1)) =
      fun s b ↦ ofElem i₀ s b.1 := funext fun s ↦ funext fun b ↦
    (MSDirectLimit.ofStage_map hdir hij₀.le s b.1 : _)
  have hv : (fun s (a : Empty) ↦ ofElem j₀ s (Empty.elim a)) = fun _ ↦ Empty.elim := by
    funext _ a; exact a.elim
  have hcons : (fun ⦃s⦄ (u : BVar [s₀] s) ↦ ofElem j₀ s (BVar.cons c₀ BVar.elimNil u)) =
      BVar.cons (ofElem j₀ s₀ c₀) BVar.elimNil := by
    funext s u; cases u with | zero => rfl | succ w => cases w
  rw [hpar, hv, hcons] at hmap
  exact (τ.realize_onBoundedFormula φ (fun _ ↦ Empty.elim)
    (BVar.cons (ofElem j₀ s₀ c₀) BVar.elimNil)).mp (hmap.mpr (hc₀ _ ⟨φ, hφ, rfl⟩))

end PartialChainHelpers

/-- Stage data of a transfinite elementary chain of multi-sorted `L`-structures over a linearly
ordered index type `J`, starting from `M : S → Type (max u v w w₀)`. -/
structure TransfiniteChain (L : MSLanguage.{u, v, w} S) (M : S → Type (max u v w w₀))
    [L.MSStructure M] (J : Type*) [LinearOrder J] where
  /-- Stage carrier family `G j : S → Type (max u v w w₀)`. -/
  G : J → S → Type (max u v w w₀)
  /-- Multi-sorted `L`-structure on each stage `G j`. -/
  struc : ∀ j, L.MSStructure (G j)
  /-- Elementary embedding `M ↪ₑ[L] G j` from the base structure at stage `j`. -/
  fromBase : ∀ j, @ElementaryEmbedding S L M (G j) _ (struc j)
  /-- Transition elementary embedding `G i ↪ₑ[L] G j` for `i ≤ j`. -/
  emb : ∀ i j, i ≤ j → @ElementaryEmbedding S L (G i) (G j) (struc i) (struc j)

/-- A `TransfiniteChain` `C` is *saturating* (`IsSaturating`) when its transition embeddings are
reflexive and functorial and realize every finitely realized `1`-variable partial type over
`C.G i` inside `C.G j` whenever `i < j`. -/
def TransfiniteChain.IsSaturating {M : S → Type (max u v w w₀)} [L.MSStructure M]
    {J : Type*} [LinearOrder J] (C : TransfiniteChain L M J) : Prop :=
  (∀ i : J, C.emb i i le_rfl = @ElementaryEmbedding.refl S L (C.G i) (C.struc i)) ∧
  (∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k),
    (@ElementaryEmbedding.comp S L (C.G i) (C.G j) (C.struc i) (C.struc j) (C.G k) (C.struc k)
      (C.emb j k hjk) (C.emb i j hij)) = C.emb i k (hij.trans hjk)) ∧
  (∀ {i j : J} (_ : i < j) (A : ∀ s, Set (C.G i s)) (s₀ : S)
    (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
    @IsFinitelyRealized₁ S L (C.G i) (C.struc i) A s₀ p →
    ∃ c : C.G j s₀, ∀ φ ∈ p, @MSBoundedFormula.Realize S L[[fun s ↦ ↥(A s)]] (C.G j)
      (@MSStructure.withConstants S L (C.G j) (C.struc j) (fun s ↦ ↥(A s))
        fun s a ↦ C.emb i j ‹i < j›.le s a.1)
      (fun _ ↦ Empty) [s₀] φ (fun _ ↦ Empty.elim) (BVar.cons c BVar.elimNil))

/-- Definitional equality for `TransfiniteChain.IsSaturating`. -/
lemma TransfiniteChain.isSaturating_def {M : S → Type (max u v w w₀)} [L.MSStructure M]
    {J : Type*} [LinearOrder J] (C : TransfiniteChain L M J) :
    C.IsSaturating =
      ((∀ i : J, C.emb i i le_rfl = @ElementaryEmbedding.refl S L (C.G i) (C.struc i)) ∧
      (∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k),
        (@ElementaryEmbedding.comp S L (C.G i) (C.G j) (C.struc i) (C.struc j) (C.G k) (C.struc k)
          (C.emb j k hjk) (C.emb i j hij)) = C.emb i k (hij.trans hjk)) ∧
      (∀ {i j : J} (_ : i < j) (A : ∀ s, Set (C.G i s)) (s₀ : S)
        (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
        @IsFinitelyRealized₁ S L (C.G i) (C.struc i) A s₀ p →
        ∃ c : C.G j s₀, ∀ φ ∈ p, @MSBoundedFormula.Realize S L[[fun s ↦ ↥(A s)]] (C.G j)
          (@MSStructure.withConstants S L (C.G j) (C.struc j) (fun s ↦ ↥(A s))
            fun s a ↦ C.emb i j ‹i < j›.le s a.1)
          (fun _ ↦ Empty) [s₀] φ (fun _ ↦ Empty.elim) (BVar.cons c BVar.elimNil))) :=
  propext Iff.rfl

/-- Unfolding characterization of `TransfiniteChain.IsSaturating`. -/
@[grind =]
theorem TransfiniteChain.isSaturating_iff {M : S → Type (max u v w w₀)} [L.MSStructure M]
    {J : Type*} [LinearOrder J] {C : TransfiniteChain L M J} :
    C.IsSaturating ↔
      (∀ i : J, C.emb i i le_rfl = @ElementaryEmbedding.refl S L (C.G i) (C.struc i)) ∧
      (∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k),
        (@ElementaryEmbedding.comp S L (C.G i) (C.G j) (C.struc i) (C.struc j) (C.G k) (C.struc k)
          (C.emb j k hjk) (C.emb i j hij)) = C.emb i k (hij.trans hjk)) ∧
      (∀ {i j : J} (_ : i < j) (A : ∀ s, Set (C.G i s)) (s₀ : S)
        (p : Set (L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
        @IsFinitelyRealized₁ S L (C.G i) (C.struc i) A s₀ p →
        ∃ c : C.G j s₀, ∀ φ ∈ p, @MSBoundedFormula.Realize S L[[fun s ↦ ↥(A s)]] (C.G j)
          (@MSStructure.withConstants S L (C.G j) (C.struc j) (fun s ↦ ↥(A s))
            fun s a ↦ C.emb i j ‹i < j›.le s a.1)
          (fun _ ↦ Empty) [s₀] φ (fun _ ↦ Empty.elim) (BVar.cons c BVar.elimNil)) := Iff.rfl

/-- **Existence of Saturating Transfinite Elementary Chains**: over any well-ordered index type
`ι : Type (max u v w w₀)`, every multi-sorted `L`-structure `M : S → Type (max u v w w₀)` admits a
saturating `TransfiniteChain` indexed by `ι`. -/
theorem exists_transfiniteChain (L : MSLanguage.{u, v, w} S)
    (M : S → Type (max u v w w₀)) [L.MSStructure M]
    (ι : Type (max u v w w₀)) [LinearOrder ι] [WellFoundedLT ι] :
    ∃ C : TransfiniteChain L M ι, C.IsSaturating := by
  obtain ⟨m, hm_max⟩ := exists_maximal_of_chains_bounded
    (r := PartialChain.Rel (L := L) (M := M) (ι := ι))
    PartialChain.exists_upper_bound_of_isChain (fun {_ _ _} ↦ PartialChain.rel_trans)
  let eUniv : ι ≃o ↥m.1.1 := OrderIso.trans
    { toEquiv := (_root_.Equiv.Set.univ ι).symm, map_rel_iff' := Iff.rfl }
    (Set.orderIsoOfEq m.1.1 Set.univ (PartialChain.eq_univ_of_maximal hm_max)).symm
  exact ⟨{ G := fun j ↦ (m.2.1.st (eUniv j)).Carrier
           struc := fun j ↦ (m.2.1.st (eUniv j)).struc
           fromBase := fun j ↦ (m.2.1.st (eUniv j)).fromBase
           emb := fun i j h ↦ m.2.1.emb (eUniv i) (eUniv j) (eUniv.monotone h) },
    ⟨fun i ↦ m.2.2.1 (eUniv i), fun hij hjk ↦ m.2.2.2.1 (eUniv.monotone hij) (eUniv.monotone hjk),
      fun hlt A s₀ p hp ↦ m.2.2.2.2 (eUniv.strictMono hlt) A s₀ p hp⟩⟩

/-- **Colimit Saturation Theorem**: if `C` is a saturating `TransfiniteChain` over a linear order
`ι` with `ℵ₀ ≤ Order.cof ι` and `κ ≤ Order.cof ι`, then its directed colimit is $\kappa$-saturated
and receives an elementary embedding from `M`. -/
theorem exists_isMSKappaSaturated_of_transfiniteChain
    {κ : Cardinal.{max u v w w₀}} {M : S → Type (max u v w w₀)} [L.MSStructure M]
    {ι : Type (max u v w w₀)} [LinearOrder ι]
    (hcof_inf : ℵ₀ ≤ Order.cof ι) (hcof_κ : κ ≤ Order.cof ι)
    (C : TransfiniteChain L M ι) (hC : C.IsSaturating) :
    ∃ (N : S → Type (max u v w w₀)) (instN : L.MSStructure N)
      (_ : @ElementaryEmbedding S L M N _ instN), @IsMSKappaSaturated S L κ N instN :=
  exists_isMSKappaSaturated_of_elemChain hcof_inf hcof_κ
    ⟨fun j ↦ ⟨C.G j, C.struc j, C.fromBase j⟩, C.emb⟩ hC

/-- **Existence of Multi-Sorted $\kappa$-Saturated Elementary Extensions**: for every multi-sorted
`L`-structure `M : S → Type w₁` and every cardinal `κ : Cardinal.{w₂}`, there exist an `L`-structure
`N : S → Type (max u v w w₁ w₂)` and an elementary embedding `f : M ↪ₑ[L] N` such that `N` is
$\kappa$-saturated (allowing empty sort carriers unconditionally). -/
theorem exists_elementaryEmbedding_isMSKappaSaturated (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] (κ : Cardinal.{w₂}) :
    ∃ (N : S → Type (max u v w w₁ w₂)) (instN : L.MSStructure N)
      (_ : @ElementaryEmbedding S L M N _ instN), @IsMSKappaSaturated S L κ N instN := by
  let M_up : S → Type (max u v w w₁ w₂) := fun s ↦ ULift.{max u v w w₂} (M s)
  let e_up : ∀ s, M s ≃ M_up s := fun _ ↦ _root_.Equiv.ulift.symm
  let instM_up : L.MSStructure M_up := Equiv.inducedStructure (L := L) e_up
  let iso_up : @Equiv S L M M_up _ instM_up := Equiv.ofEquiv e_up
  let κ_up : Cardinal.{max u v w w₁ w₂} := Cardinal.lift.{max u v w w₁} κ
  let lam : Cardinal.{max u v w w₁ w₂} := Order.succ (max ℵ₀ κ_up)
  have hreg : lam.IsRegular := Cardinal.isRegular_succ (le_max_left ℵ₀ κ_up)
  let ι : Type (max u v w w₁ w₂) := lam.ord.ToType
  have hcof_eq : Order.cof ι = lam := by rw [Ordinal.cof_toType, hreg.cof_ord]
  obtain ⟨C, hC⟩ := exists_transfiniteChain.{u, v, w, max w₁ w₂} L M_up ι
  have hκ_le : κ_up ≤ Order.cof ι :=
    ((le_max_right ℵ₀ κ_up).trans (Order.le_succ _)).trans_eq hcof_eq.symm
  obtain ⟨N, instN, f_up, hsat_up⟩ := exists_isMSKappaSaturated_of_transfiniteChain
    (hcof_eq.symm ▸ hreg.aleph0_le) hκ_le C hC
  exact ⟨N, instN, f_up.comp iso_up.toElementaryEmbedding, isMSKappaSaturated_lift_iff.mp hsat_up⟩

/-- **Large Realization Set Dichotomy**: in a $\kappa$-saturated multi-sorted structure `M` with
`ℵ₀ ≤ κ`, any infinite $1$-variable `L[[A]]`-definable subset (where
`Cardinal.lift #(Σ s, ↥(A s)) < Cardinal.lift κ`) has cardinality at least `κ`. -/
theorem IsMSKappaSaturated.exists_infinite_realize {κ : Cardinal.{w₁}}
    {M : S → Type w₂} [L.MSStructure M] (hsat : IsMSKappaSaturated L κ M)
    (hκ : ℵ₀ ≤ κ) {A : ∀ s, Set (M s)}
    (hA : Cardinal.lift.{w₁} #(Σ s, ↥(A s)) < Cardinal.lift.{max w w₂} κ)
    {s₀ : S} (φ : L[[fun s ↦ ↥(A s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])
    (hinf : { x : M s₀ | φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil) }.Infinite) :
    Cardinal.lift.{max w w₂} κ ≤
      Cardinal.lift.{max w w₁}
        #{ x : M s₀ | φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil) } := by
  classical
  let X : Set (M s₀) :=
    { x : M s₀ | φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil) }
  by_contra! hlt
  let B : ∀ s, Set (M s) := fun s ↦ A s ∪ { x : M s | ∃ h : s = s₀, h ▸ x ∈ X }
  have hB_le : #(Σ s, ↥(B s)) ≤ #(Σ s, ↥(A s)) + Cardinal.lift.{max w w₂} #X := by
    let surj : (Σ s, ↥(A s)) ⊕ ↥X → (Σ s, ↥(B s)) :=
      Sum.elim (fun ⟨s, a⟩ ↦ ⟨s, ⟨a.1, Or.inl a.2⟩⟩) (fun x ↦ ⟨s₀, ⟨x.1, Or.inr ⟨rfl, x.2⟩⟩⟩)
    simpa [Cardinal.mk_sum] using Cardinal.mk_le_of_surjective (f := surj) (by
      rintro ⟨s, ⟨y, hy | ⟨hs, hy⟩⟩⟩
      · exact ⟨Sum.inl ⟨s, ⟨y, hy⟩⟩, rfl⟩
      · subst hs; exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩)
  have hκ_inf : ℵ₀ ≤ Cardinal.lift.{max w w₂} κ := by simpa using Cardinal.lift_le.{max w w₂}.mpr hκ
  have hlt' : Cardinal.lift.{w₁} (Cardinal.lift.{max w w₂} #X) < Cardinal.lift.{max w w₂} κ := by
    rw [Cardinal.lift_lift]; simpa only [congrFun (Cardinal.lift_umax.{w₂, max w w₁}) _] using hlt
  have hB_lt : Cardinal.lift.{w₁} #(Σ s, ↥(B s)) < Cardinal.lift.{max w w₂} κ := by
    have h1 := Cardinal.lift_le.{w₁}.mpr hB_le; rw [Cardinal.lift_add] at h1
    exact lt_of_le_of_lt h1 (Cardinal.add_lt_of_lt hκ_inf hA hlt')
  have hAB : A ≤ B := fun _ _ ha ↦ Or.inl ha
  let inc : ∀ s, ↥(A s) → ↥(B s) := fun s a ↦ ⟨a.1, hAB s a.2⟩
  let φB : L[[fun s ↦ ↥(B s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀] :=
    (LHom.mapConstants L inc).onBoundedFormula φ
  let neqB : ↥(B s₀) → L[[fun s ↦ ↥(B s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀] :=
    fun b ↦ ∼(.equal (.var (Sum.inr BVar.zero)) (conTerm b))
  have hp : IsFinitelyRealized₁ L B s₀ ({φB} ∪ range neqB) := fun F hF ↦ by
    let F_neq := F.filter (· ∈ range neqB)
    have hpre (ψ : F_neq) : ∃ b : ↥(B s₀), neqB b = ψ.1 := (Finset.mem_filter.mp ψ.2).2
    let used : Finset (M s₀) := F_neq.attach.image fun ψ ↦ (Classical.choose (hpre ψ)).1
    obtain ⟨c, hcX, hc_not⟩ := (hinf.sdiff used.finite_toSet).nonempty
    refine ⟨c, fun ψ hψ ↦ ?_⟩
    rcases hF hψ with rfl | ⟨b, rfl⟩
    · exact ((LHom.mapConstants L inc).realize_onBoundedFormula φ _ _).mpr hcX
    · let ψ' : F_neq := ⟨neqB b, Finset.mem_filter.mpr ⟨hψ, b, rfl⟩⟩
      have hspec := Classical.choose_spec (hpre ψ'); dsimp only [ψ'] at hspec; rw [← hspec]
      change c ≠ (Classical.choose (hpre ψ')).1
      intro heq; apply hc_not; rw [Finset.mem_coe, heq]
      exact Finset.mem_image.mpr ⟨ψ', Finset.mem_attach _ _, rfl⟩
  obtain ⟨c, hc⟩ := hsat B hB_lt s₀ ({φB} ∪ range neqB) hp
  have hcX : c ∈ X :=
    ((LHom.mapConstants L inc).realize_onBoundedFormula φ _ _).mp (hc φB (Or.inl rfl))
  let hcB : ↥(B s₀) := ⟨c, Or.inr ⟨rfl, hcX⟩⟩
  exact (hc (neqB hcB) (Or.inr ⟨hcB, rfl⟩)) rfl

end PaperLib.FirstOrder.MSLanguage

end TransfiniteElementaryChain

section SaturationWitnesses

universe u v w w' w₁

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage
open Cardinal Set

/-- Positive witness for `IsMSKappaSaturated` on nontrivial finite multi-sorted structures over
`binaryRelLang (ULift ℕ)`. -/
theorem exists_isMSKappaSaturated_finite :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M),
      ∀ κ : Cardinal.{w'}, IsMSKappaSaturated L κ M := by
  let S₀ := ULift.{w} ℕ; let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} Bool
  let inst₀ : L₀.MSStructure M₀ := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} _ ↦ Set.univ⟩
  let _ : ∀ s, Finite (M₀ s) := fun _ ↦ inferInstance
  exact ⟨S₀, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_bool, inst₀,
    fun _ ↦ IsMSKappaSaturated.of_finite⟩

@[instance_reducible] private def arithBinRelStruct (S₀ : Type w) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{w₁} ℕ) where
  funMap f _ := f.elim
  relMap {m _} _ :=
    { xs | if hm : m = 2 then (xs (hm ▸ 0)).down < (xs (hm ▸ 1)).down else False }

private lemma not_isMSKappaSaturated_arithBinRelStruct :
    ¬ @IsMSKappaSaturated (ULift.{w} ℕ) (binaryRelLang.{u, v, w} (ULift.{w} ℕ))
        (ℵ₁ : Cardinal.{w'}) (fun _ ↦ ULift.{w₁} ℕ) (arithBinRelStruct (ULift.{w} ℕ)) := by
  classical
  let S₀ := ULift.{w} ℕ; let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let _ : L₀.MSStructure M₀ := arithBinRelStruct S₀; let s₀ : S₀ := ULift.up 0
  let A₀ : ∀ s : S₀, Set (M₀ s) := fun s ↦ { _x : M₀ s | s = s₀ }
  let eA : (Σ s, ↥(A₀ s)) ≃ ℕ :=
    ⟨fun ⟨_, a⟩ ↦ a.1.down, fun n ↦ ⟨s₀, ⟨ULift.up n, rfl⟩⟩,
      fun ⟨s, ⟨_, hs⟩⟩ ↦ by cases (hs : s = s₀); rfl, fun _ ↦ rfl⟩
  have hA_card : Cardinal.lift.{w'} #(Σ s, ↥(A₀ s)) <
      Cardinal.lift.{max w w₁} (ℵ₁ : Cardinal.{w'}) := by
    have h1 := congrArg Cardinal.lift.{w'} (Cardinal.lift_mk_eq'.mpr ⟨eA⟩)
    simp only [Cardinal.lift_lift, Cardinal.mk_nat, Cardinal.lift_aleph0] at h1
    have h1' : Cardinal.lift.{w'} #(Σ s, ↥(A₀ s)) = (ℵ₀ : Cardinal.{max w w₁ w'}) := by
      simpa only [Cardinal.lift_id'] using h1
    have h2 : Cardinal.lift.{max w w₁} (ℵ₁ : Cardinal.{w'}) = (ℵ₁ : Cardinal.{max w w₁ w'}) := by
      simp
    rw [h1', h2]; exact Cardinal.aleph0_lt_aleph_one
  let neq : ↥(A₀ s₀) → L₀[[fun s ↦ ↥(A₀ s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀] :=
    fun a ↦ ∼(.equal (.var (Sum.inr BVar.zero)) (conTerm a))
  intro hsat
  have hp : IsFinitelyRealized₁ L₀ A₀ s₀ (range neq) := fun F hF ↦ by
    have hpre (φ : F) : ∃ a : ↥(A₀ s₀), neq a = φ.1 := hF φ.2
    let m : ℕ := F.attach.sup (fun φ ↦ (Classical.choose (hpre φ)).1.down) + 1
    refine ⟨ULift.up m, fun φ hφ ↦ ?_⟩
    let φ' : F := ⟨φ, hφ⟩
    have hspec := Classical.choose_spec (hpre φ'); dsimp only [φ'] at hspec; rw [← hspec]
    change ULift.up m ≠ (Classical.choose (hpre φ')).1; intro heq
    have hle : (Classical.choose (hpre φ')).1.down ≤
        F.attach.sup (fun ψ : F ↦ (Classical.choose (hpre ψ)).1.down) :=
      Finset.le_sup (f := fun ψ : F ↦ (Classical.choose (hpre ψ)).1.down)
        (Finset.mem_attach F φ')
    have hm := congrArg ULift.down heq; dsimp only [m] at hm; omega
  obtain ⟨b, hb⟩ := hsat A₀ hA_card s₀ (range neq) hp
  exact hb (neq ⟨b, rfl⟩) (mem_range_self (⟨b, rfl⟩ : ↥(A₀ s₀))) rfl

/-- Negative witness for `IsMSKappaSaturated`: the nontrivial arithmetic structure
`(ULift ℕ, <)` on `ULift ℕ` sorts is not $\aleph_1$-saturated. -/
theorem exists_not_isMSKappaSaturated_aleph1 :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M),
      ¬ IsMSKappaSaturated L (ℵ₁ : Cardinal.{w'}) M :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, binaryRelLang.{u, v, w} _, fun _ ↦ ULift.{w₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, arithBinRelStruct _, not_isMSKappaSaturated_arithBinRelStruct⟩

/-- Positive witness for `exists_elementaryEmbedding_isMSKappaSaturated` on an infinite
non-$\aleph_1$-saturated multi-sorted structure: yields a proper (`∃ s, ¬ Surjective (f s)`)
elementary extension into an infinite $\aleph_1$-saturated structure. -/
theorem exists_infinite_isMSKappaSaturated_strict :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Infinite (M s)) (instM : L.MSStructure M)
      (N : S → Type (max u v w w₁ w')) (_ : ∀ s, Infinite (N s)) (instN : L.MSStructure N)
      (f : @ElementaryEmbedding S L M N _ instN),
      @IsMSKappaSaturated S L (ℵ₁ : Cardinal.{w'}) N instN ∧
      ¬ @IsMSKappaSaturated S L (ℵ₁ : Cardinal.{w'}) M instM ∧
      ∃ s : S, ¬ Function.Surjective (f s) := by
  let S₀ := ULift.{w} ℕ; let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let instM : L₀.MSStructure M₀ := arithBinRelStruct S₀; let _ : L₀.MSStructure M₀ := instM
  obtain ⟨N₀, instN, f, hsat⟩ :=
    exists_elementaryEmbedding_isMSKappaSaturated L₀ M₀ (ℵ₁ : Cardinal.{w'})
  let _ : L₀.MSStructure N₀ := instN
  have hnot : ¬ @IsMSKappaSaturated S₀ L₀ (ℵ₁ : Cardinal.{w'}) M₀ instM :=
    not_isMSKappaSaturated_arithBinRelStruct
  have hinfM : ∀ s, Infinite (M₀ s) := fun _ ↦
    @Infinite.of_surjective _ _ inferInstance (fun x : ULift.{w₁} ℕ ↦ x.down)
      (fun m ↦ ⟨ULift.up m, rfl⟩)
  have hinfN : ∀ s, Infinite (N₀ s) := fun s ↦ Infinite.of_injective (f s) (f.injective s)
  have hnsurj : ∃ s : S₀, ¬ Function.Surjective (f s) := by
    by_contra hall; push Not at hall
    let e : M₀ ≃[L₀] N₀ :=
      { toEquiv := fun s ↦ _root_.Equiv.ofBijective (f s) ⟨f.injective s, hall s⟩
        map_fun' := f.map_fun, map_rel' := f.map_rel }
    exact hnot ((Equiv.isMSKappaSaturated_iff e).mpr hsat)
  exact ⟨S₀, nontrivial_ulift_nat, L₀, M₀, hinfM, instM, N₀, hinfN, instN, f, hsat, hnot, hnsurj⟩

end PaperLib.FirstOrder.MSLanguage

end SaturationWitnesses
