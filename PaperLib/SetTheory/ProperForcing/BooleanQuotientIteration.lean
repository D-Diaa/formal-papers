module

public import PaperLib.SetTheory.ProperForcing.BooleanPosetCompletion
public import PaperLib.SetTheory.IteratedProperForcing.ProperStage
public import PaperLib.SetTheory.IteratedProperForcing.TwoStep.Basic
public import PaperLib.SetTheory.IteratedProperForcing.TwoStep.GenericFilter

/-!
# Boolean Two-Step Iterations, Frobenius Projection Calculus, and Quotient Factoring

This module develops the complete Boolean algebra theory of two-step iterated forcing,
following standard expositions in Jech (2003, Ch. 16), Kunen (2011, Ch. V), Solovay–Tennenbaum
(1971), and Baumgartner (1984). Every result is proved under standard Lean axioms.

Given an injective complete Boolean algebra homomorphism `i : CompleteLatticeHom B₁ B₂`,
the canonical left-adjoint Boolean projection `i.proj : B₂ → B₁` satisfies arbitrary supremum
preservation, the left-inverse law `i.proj (i a) = a`, and the Frobenius reciprocity
(push-pull) identity `i.proj (i a ⊓ b) = a ⊓ i.proj b`. On fibered forcing families
`F : Forcing.FiberedForcing P Q`, the canonical base embedding `Forcing.TwoStep.inl F`
induces an injective complete homomorphism `PaperLib.Forcing.TwoStep.regularOpenInl F`
satisfying `regularOpenInl F (toRegularOpen p) = toRegularOpen (TwoStep.inl F p)` and
`(regularOpenInl F).proj (toRegularOpen q) = toRegularOpen q.fst`.

We further establish full associativity `(P * Q) * R ≃o P * (Q * R)` for iterated fibered
forcing (`PaperLib.Forcing.FiberedForcing.sliceAt`, `PaperLib.Forcing.FiberedForcing.comp`,
`PaperLib.Forcing.TwoStep.assocOrderIso`, `PaperLib.Forcing.TwoStep.assocRegularOpenIso`),
define the Boolean two-step iteration `PaperLib.Forcing.BooleanTwoStep` with its canonical base
embedding `PaperLib.Forcing.BooleanTwoStep.inlHom`, and prove the exact quotient factoring
theorem: every injective `i : CompleteLatticeHom B₁ B₂` factors `B₂` as
`BooleanTwoStep B₁ (quotientFiber i hi) ≃o B₂` compatibly with `i`, with `quotientFiber i hi`
satisfying `HasAntichainMixing`, inducing a two-step filter decomposition
`Order.PFilter {b : B₂ // b ≠ ⊥} ≃ (G : Order.PFilter {a : B₁ // a ≠ ⊥}) × ...` and a concrete
quotient poset `PaperLib.CompleteLatticeHom.QuotientPoset i hi G` (`B₂ / G`) canonically
order-equivalent to `Forcing.GenericFiber (quotientFiber i hi) G`.

## Main definitions

- `PaperLib.Forcing.TwoStep.regularOpenInl`: Canonical complete Boolean algebra embedding
  `RO(P) → RO(P * Q)` induced by `P ↪ P * Q`.
- `PaperLib.Forcing.FiberedForcing.sliceAt`, `PaperLib.Forcing.FiberedForcing.comp`,
  `PaperLib.Forcing.TwoStep.assocOrderIso`, `PaperLib.Forcing.TwoStep.assocRegularOpenIso`:
  Fiber slices, composition, and associativity of two-step iterated forcing.
- `PaperLib.Forcing.orderIsoRegularOpenNonzero`, `PaperLib.Forcing.pfilterEquivOfOrderIso`,
  `PaperLib.Forcing.BooleanTwoStep`, `PaperLib.Forcing.BooleanTwoStep.inlHom`:
  Nonzero Boolean completion and Boolean two-step iteration.
- `PaperLib.CompleteLatticeHom.QuotientFiber`, `PaperLib.CompleteLatticeHom.quotientFiber`,
  `PaperLib.CompleteLatticeHom.twoStepQuotientFiberOrderIso`,
  `PaperLib.CompleteLatticeHom.booleanTwoStepQuotientIso`,
  `PaperLib.CompleteLatticeHom.pfilterEquivTwoStep`,
  `PaperLib.CompleteLatticeHom.QuotientPoset`,
  `PaperLib.CompleteLatticeHom.QuotientPoset.toGenericFiber`,
  `PaperLib.CompleteLatticeHom.QuotientPoset.regularOpenOrderIso`:
  Exact quotient factoring and concrete quotient poset `B₂ / G`.

## Main results

- `PaperLib.CompleteLatticeHom.proj_mono`, `PaperLib.CompleteLatticeHom.proj_bot`,
  `PaperLib.CompleteLatticeHom.proj_sup`, `PaperLib.CompleteLatticeHom.proj_sSup`,
  `PaperLib.CompleteLatticeHom.proj_iSup`, `PaperLib.CompleteLatticeHom.proj_apply_map`,
  `PaperLib.CompleteLatticeHom.proj_inf_map`, `PaperLib.CompleteLatticeHom.proj_eq_bot_iff`,
  `PaperLib.CompleteLatticeHom.proj_top`: Galois projection calculus and Frobenius reciprocity.
- `PaperLib.Forcing.TwoStep.injective_regularOpenInl`,
  `PaperLib.Forcing.TwoStep.regularOpenInl_toRegularOpen`,
  `PaperLib.Forcing.TwoStep.proj_regularOpenInl_toRegularOpen`:
  Properties of the Boolean completion of `P ↪ P * Q`.
- `PaperLib.Forcing.TwoStep.assocOrderIso_inl`,
  `PaperLib.Forcing.TwoStep.assocRegularOpenIso_comp_regularOpenInl`:
  Intertwining laws for two-step associativity.
- `PaperLib.Forcing.isBooleanCompletion_nonzero_val`,
  `PaperLib.Forcing.BooleanTwoStep.injective_inlHom`,
  `PaperLib.Forcing.BooleanTwoStep.proj_inlHom_toRegularOpen`:
  Properties of the Boolean two-step base embedding.
- `PaperLib.CompleteLatticeHom.hasAntichainMixing_quotientFiber`,
  `PaperLib.CompleteLatticeHom.booleanTwoStepQuotientIso_inlHom`,
  `PaperLib.CompleteLatticeHom.mem_pfilterEquivTwoStep_fst_iff`,
  `PaperLib.CompleteLatticeHom.QuotientPoset.toGenericFiber_surjective`,
  `PaperLib.CompleteLatticeHom.QuotientPoset.toGenericFiber_le_iff`,
  `PaperLib.CompleteLatticeHom.QuotientPoset.isDenseEmbedding_toGenericFiber`:
  Antichain mixing, exact quotient factoring compatibility, and quotient poset equivalence.

## References

- Thomas Jech, *Set Theory*, 3rd Millennium Edition, Springer, 2003, Chapter 16.
- Kenneth Kunen, *Set Theory*, Studies in Logic, Vol. 34, College Publications, 2011, Chapter V.
- James E. Baumgartner, *Iterated Forcing*, in *Surveys in Set Theory*, Cambridge University Press,
  1983, pp. 1–59.
- Robert M. Solovay and Stanley Tennenbaum, *Iterated Cohen Extensions and Souslin's Problem*,
  Annals of Mathematics 94 (1971), 201–245.
-/

public section

open Function

universe u v w

/-! ### Projection Galois connection and Frobenius reciprocity -/

namespace PaperLib.CompleteLatticeHom

section ProjectionCalculus

variable {B₁ : Type u} {B₂ : Type v} [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]

/-- The canonical Boolean projection `i.proj : B₂ → B₁` is monotone. -/
theorem proj_mono (i : CompleteLatticeHom B₁ B₂) : Monotone i.proj :=
  i.gc_proj.monotone_l

/-- The canonical Boolean projection preserves `⊥`. -/
@[simp, grind =]
theorem proj_bot (i : CompleteLatticeHom B₁ B₂) : i.proj ⊥ = ⊥ :=
  i.gc_proj.l_bot

/-- The canonical Boolean projection preserves binary suprema. -/
@[simp, grind =]
theorem proj_sup (i : CompleteLatticeHom B₁ B₂) (b₁ b₂ : B₂) :
    i.proj (b₁ ⊔ b₂) = i.proj b₁ ⊔ i.proj b₂ :=
  i.gc_proj.l_sup

/-- The canonical Boolean projection preserves arbitrary `sSup`. -/
theorem proj_sSup (i : CompleteLatticeHom B₁ B₂) (s : Set B₂) :
    i.proj (sSup s) = sSup (i.proj '' s) := by
  rw [i.gc_proj.l_sSup, sSup_image]

/-- The canonical Boolean projection preserves arbitrary indexed suprema `iSup`. -/
theorem proj_iSup {ι : Sort*} (i : CompleteLatticeHom B₁ B₂) (f : ι → B₂) :
    i.proj (⨆ k, f k) = ⨆ k, i.proj (f k) :=
  i.gc_proj.l_iSup

/-- An element `b : B₂` has zero projection onto `B₁` if and only if `b = ⊥`. -/
@[simp, grind =]
theorem proj_eq_bot_iff (i : CompleteLatticeHom B₁ B₂) {b : B₂} :
    i.proj b = ⊥ ↔ b = ⊥ := by
  constructor
  · intro h
    have hb : b ≤ i ⊥ := h ▸ i.le_apply_proj b
    rw [map_bot] at hb
    exact le_bot_iff.mp hb
  · rintro rfl
    exact proj_bot i

/-- An element `b : B₂` has nonzero projection onto `B₁` if and only if `b ≠ ⊥`. -/
@[grind =]
theorem proj_ne_bot_iff (i : CompleteLatticeHom B₁ B₂) {b : B₂} :
    i.proj b ≠ ⊥ ↔ b ≠ ⊥ :=
  not_congr (proj_eq_bot_iff i)

/-- For an injective complete Boolean algebra homomorphism `i : CompleteLatticeHom B₁ B₂`,
the Boolean projection `i.proj` is a left inverse to `i`. -/
@[simp, grind =]
theorem proj_apply_map {i : CompleteLatticeHom B₁ B₂} (hi : Injective i) (a : B₁) :
    i.proj (i a) = a :=
  le_antisymm (i.proj_le_iff.mpr le_rfl)
    ((_root_.CompleteLatticeHom.map_le_map_iff_of_injective hi).mp (i.le_apply_proj (i a)))

/-- **Frobenius reciprocity (push-pull formula)**: for an injective complete Boolean algebra
homomorphism `i : CompleteLatticeHom B₁ B₂`, `i.proj (i a ⊓ b) = a ⊓ i.proj b`. -/
theorem proj_inf_map {i : CompleteLatticeHom B₁ B₂} (hi : Injective i) (a : B₁) (b : B₂) :
    i.proj (i a ⊓ b) = a ⊓ i.proj b := by
  refine le_antisymm
    (le_inf ((proj_mono i inf_le_left).trans_eq (proj_apply_map hi a))
      (proj_mono i inf_le_right)) ?_
  have hle : i.proj b ≤ aᶜ ⊔ i.proj (i a ⊓ b) := by
    rw [i.proj_le_iff, map_sup, map_compl]
    calc
      b = ((i a)ᶜ ⊔ i a) ⊓ b := by rw [compl_sup_eq_top, top_inf_eq]
      _ = ((i a)ᶜ ⊓ b) ⊔ (i a ⊓ b) := inf_sup_right _ _ _
      _ ≤ (i a)ᶜ ⊔ i (i.proj (i a ⊓ b)) :=
        sup_le_sup inf_le_left (i.le_apply_proj (i a ⊓ b))
  calc
    a ⊓ i.proj b ≤ a ⊓ (aᶜ ⊔ i.proj (i a ⊓ b)) := inf_le_inf_left a hle
    _ = (a ⊓ aᶜ) ⊔ (a ⊓ i.proj (i a ⊓ b)) := inf_sup_left _ _ _
    _ ≤ i.proj (i a ⊓ b) := by rw [inf_compl_eq_bot, bot_sup_eq]; exact inf_le_right

/-- Right-handed Frobenius reciprocity: `i.proj (b ⊓ i a) = i.proj b ⊓ a`. -/
theorem proj_inf_map_right {i : CompleteLatticeHom B₁ B₂} (hi : Injective i) (b : B₂) (a : B₁) :
    i.proj (b ⊓ i a) = i.proj b ⊓ a := by
  rw [inf_comm, proj_inf_map hi, inf_comm]

/-- For an injective complete Boolean algebra homomorphism `i`, `i.proj ⊤ = ⊤`. -/
@[simp, grind =]
theorem proj_top {i : CompleteLatticeHom B₁ B₂} (hi : Injective i) : i.proj ⊤ = ⊤ := by
  rw [← map_top i, proj_apply_map hi]

/-- For an injective complete Boolean algebra homomorphism `i`, `i a ⊓ b = ⊥ ↔ a ⊓ i.proj b = ⊥`. -/
theorem map_inf_eq_bot_iff {i : CompleteLatticeHom B₁ B₂} (hi : Injective i) (a : B₁) (b : B₂) :
    i a ⊓ b = ⊥ ↔ a ⊓ i.proj b = ⊥ := by
  rw [← proj_eq_bot_iff i, proj_inf_map hi]

end ProjectionCalculus

end PaperLib.CompleteLatticeHom

/-! ### Canonical complete Boolean embedding `RO(P) ↪ RO(P * Q)` -/

namespace PaperLib.Forcing

open _root_.Forcing

namespace TwoStep

section RegularOpenInl

variable {P : Type u} [Preorder P] {Q : P → Type v}
  [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]

/-- Canonical complete Boolean algebra homomorphism `RO(P) → RO(P * Q)` induced by the
complete embedding `Forcing.TwoStep.inl F : P ↪o Forcing.TwoStep F`. -/
def regularOpenInl (F : FiberedForcing P Q) :
    CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra (TwoStep F)) :=
  (_root_.Forcing.TwoStep.isCompleteEmbedding_inl F).regularOpenHom

theorem regularOpenInl_def (F : FiberedForcing P Q) :
    regularOpenInl F = (_root_.Forcing.TwoStep.isCompleteEmbedding_inl F).regularOpenHom := by rfl

theorem regularOpenInl_apply (F : FiberedForcing P Q) (u : RegularOpenAlgebra P) :
    regularOpenInl F u =
      (_root_.Forcing.TwoStep.isCompleteEmbedding_inl F).regularOpenHom u := by rfl

/-- The canonical Boolean embedding `regularOpenInl F : RO(P) → RO(P * Q)` is injective. -/
theorem injective_regularOpenInl (F : FiberedForcing P Q) : Injective (regularOpenInl F) :=
  (_root_.Forcing.TwoStep.isCompleteEmbedding_inl F).injective_regularOpenHom

/-- On principal regular opens, `regularOpenInl F` commutes strictly with `toRegularOpen`:
`regularOpenInl F (toRegularOpen p) = toRegularOpen (Forcing.TwoStep.inl F p)`. -/
@[simp, grind =]
theorem regularOpenInl_toRegularOpen (F : FiberedForcing P Q) (p : P) :
    regularOpenInl F (toRegularOpen p) = toRegularOpen (_root_.Forcing.TwoStep.inl F p) := by
  refine le_antisymm ?_
    ((_root_.Forcing.TwoStep.isCompleteEmbedding_inl F).toRegularOpen_le_regularOpenHom p)
  rw [regularOpenInl_apply, IsCompleteEmbedding.regularOpenHom_apply]
  refine iSup₂_le fun p' hp' ↦ toRegularOpen_le_iff.mpr fun q hq ↦ ?_
  have hcompat : Compat q.fst p := mem_toRegularOpen_iff.mp hp' q.fst hq.1
  obtain ⟨r, hrq, hrp⟩ := _root_.Forcing.compat_iff.mp hcompat
  refine _root_.Forcing.compat_iff.mpr ⟨⟨r, F.res hrq q.snd⟩, ⟨hrq, le_rfl⟩, ?_⟩
  exact ⟨hrp, (F.res_top hrp).symm ▸ le_top⟩

/-- The Boolean projection along `regularOpenInl F` sends each principal regular open
`toRegularOpen q` to `toRegularOpen q.fst`. -/
@[simp, grind =]
theorem proj_regularOpenInl_toRegularOpen (F : FiberedForcing P Q) (q : TwoStep F) :
    (regularOpenInl F).proj (toRegularOpen q) = toRegularOpen q.fst := by
  refine le_antisymm ?_ ?_
  · rw [_root_.CompleteLatticeHom.proj_le_iff, regularOpenInl_toRegularOpen]
    exact toRegularOpen.monotone (_root_.Forcing.TwoStep.le_inl_fst q)
  · by_contra hnotle
    have hne : toRegularOpen q.fst ⊓ ((regularOpenInl F).proj (toRegularOpen q))ᶜ ≠ ⊥ :=
      fun hbot ↦ hnotle (by
        simpa only [compl_compl] using (disjoint_iff.mpr hbot).le_compl_right)
    obtain ⟨p', hp'⟩ := exists_toRegularOpen_le hne
    have hcomp : Compat p' q.fst := by
      have hp'q : toRegularOpen p' ≤ toRegularOpen q.fst := hp'.trans inf_le_left
      exact mem_toRegularOpen_iff.mp (toRegularOpen_le_iff_mem.mp hp'q) p' le_rfl
    obtain ⟨r, hrp', hrq⟩ := _root_.Forcing.compat_iff.mp hcomp
    have hr_disj : toRegularOpen r ⊓ (regularOpenInl F).proj (toRegularOpen q) = ⊥ := by
      have hr_le : toRegularOpen r ≤ ((regularOpenInl F).proj (toRegularOpen q))ᶜ :=
        (toRegularOpen.monotone hrp').trans (hp'.trans inf_le_right)
      exact le_bot_iff.mp ((inf_le_inf_right _ hr_le).trans_eq compl_inf_eq_bot)
    have hbot : toRegularOpen (_root_.Forcing.TwoStep.inl F r) ⊓ toRegularOpen q = ⊥ := by
      have h1 : regularOpenInl F (toRegularOpen r) ⊓
          regularOpenInl F ((regularOpenInl F).proj (toRegularOpen q)) = ⊥ := by
        rw [← map_inf, hr_disj, map_bot]
      refine le_bot_iff.mp ?_
      calc
        toRegularOpen (_root_.Forcing.TwoStep.inl F r) ⊓ toRegularOpen q
            ≤ regularOpenInl F (toRegularOpen r) ⊓
                regularOpenInl F ((regularOpenInl F).proj (toRegularOpen q)) := by
              rw [regularOpenInl_toRegularOpen]
              exact inf_le_inf_left _ ((regularOpenInl F).le_apply_proj (toRegularOpen q))
        _ = ⊥ := h1
    exact (disjoint_toRegularOpen_iff.mp (disjoint_iff.mpr hbot))
      (_root_.Forcing.TwoStep.compat_inl_of_le_fst F q r hrq)

end RegularOpenInl

end TwoStep

/-! ### Associativity of two-step iterated forcing `(P * Q) * R ≃o P * (Q * R)` -/

namespace FiberedForcing

section Associativity

variable {P : Type u} [Preorder P] {Q : P → Type v}
  [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
  (F : FiberedForcing P Q)
  {R : TwoStep F → Type w} [∀ x, Preorder (R x)] [∀ x, OrderTop (R x)]
  (G : FiberedForcing (TwoStep F) R)

/-- Fiber slice of `G : FiberedForcing (TwoStep F) R` over a fixed base condition `p : P`,
yielding a fibered forcing family over `Q p`. -/
def sliceAt (p : P) : FiberedForcing (Q p) (fun q ↦ R ⟨p, q⟩) where
  res {q' q} h := G.res (show (⟨p, q'⟩ : TwoStep F) ≤ ⟨p, q⟩ from ⟨le_rfl, by simpa using h⟩)
  res_refl q r := G.res_refl ⟨p, q⟩ r
  res_trans h₂ h₁ r := G.res_trans _ _ r
  res_top _ := G.res_top _

@[simp, grind =]
theorem sliceAt_res_apply (p : P) {q' q : Q p} (h : q' ≤ q) (r : R ⟨p, q⟩) :
    (sliceAt F G p).res h r =
      G.res (show (⟨p, q'⟩ : TwoStep F) ≤ ⟨p, q⟩ from ⟨le_rfl, by simpa using h⟩) r := by
  rfl

private lemma twoStep_sliceAt_mk_res_refl (p : P) {q₁ q₂ : Q p} (hq : q₁ = q₂)
    (hle : (⟨p, q₁⟩ : TwoStep F) ≤ ⟨p, q₂⟩) (r : R ⟨p, q₂⟩) :
    (⟨q₁, G.res hle r⟩ : TwoStep (sliceAt F G p)) = ⟨q₂, r⟩ := by
  subst hq
  congr 1
  exact G.res_refl ⟨p, q₁⟩ r

private lemma twoStep_sliceAt_mk_res_congr {p' p : P} {q₁ q₂ : Q p'} {q : Q p} (hq : q₁ = q₂)
    (h₁ : (⟨p', q₁⟩ : TwoStep F) ≤ ⟨p, q⟩) (h₂ : (⟨p', q₂⟩ : TwoStep F) ≤ ⟨p, q⟩)
    (r : R ⟨p, q⟩) :
    (⟨q₁, G.res h₁ r⟩ : TwoStep (sliceAt F G p')) = ⟨q₂, G.res h₂ r⟩ := by
  subst hq
  rfl

private lemma twoStep_sliceAt_mk_top (p' : P) {q₁ : Q p'} (hq : q₁ = ⊤) :
    (⟨q₁, (⊤ : R ⟨p', q₁⟩)⟩ : TwoStep (sliceAt F G p')) = ⊤ := by
  subst hq
  rfl

/-- Composition of fibered forcing families `F : FiberedForcing P Q` and
`G : FiberedForcing (TwoStep F) R`, forming the composite fiber `p ↦ TwoStep (sliceAt F G p)`
over `P`. -/
def comp : FiberedForcing P (fun p ↦ TwoStep (sliceAt F G p)) where
  res {p' p} h :=
    { toFun x := ⟨F.res h x.fst, G.res (show (⟨p', F.res h x.fst⟩ : TwoStep F) ≤ ⟨p, x.fst⟩ from
        ⟨h, le_rfl⟩) x.snd⟩
      monotone' := by
        rintro ⟨q', r'⟩ ⟨q, r⟩ ⟨hq, hr⟩
        refine ⟨(F.res h).monotone hq, ?_⟩
        rw [sliceAt_res_apply, G.res_trans]
        have hstep :
            G.res (show (⟨p', F.res h q'⟩ : TwoStep F) ≤ ⟨p, q'⟩ from ⟨h, le_rfl⟩) r' ≤
              G.res (show (⟨p', F.res h q'⟩ : TwoStep F) ≤ ⟨p, q'⟩ from ⟨h, le_rfl⟩)
                ((sliceAt F G p).res hq r) :=
          (G.res _).monotone hr
        rw [sliceAt_res_apply, G.res_trans] at hstep
        exact hstep }
  res_refl p x := by
    cases x with
    | mk q r =>
      exact twoStep_sliceAt_mk_res_refl F G p (F.res_refl p q) _ r
  res_trans {p'' p' p} h₂ h₁ x := by
    cases x with
    | mk q r =>
      change (⟨F.res h₂ (F.res h₁ q), G.res _ (G.res _ r)⟩ : TwoStep (sliceAt F G p'')) =
        ⟨F.res (h₂.trans h₁) q, G.res _ r⟩
      rw [G.res_trans]
      exact twoStep_sliceAt_mk_res_congr F G (F.res_trans h₂ h₁ q) _ _ r
  res_top {p' p} h := by
    change (⟨F.res h ⊤, G.res _ ⊤⟩ : TwoStep (sliceAt F G p')) = ⊤
    rw [G.res_top]
    exact twoStep_sliceAt_mk_top F G p' (F.res_top h)

@[simp, grind =]
theorem comp_res_apply {p' p : P} (h : p' ≤ p) (x : TwoStep (sliceAt F G p)) :
    (comp F G).res h x =
      ⟨F.res h x.fst, G.res (show (⟨p', F.res h x.fst⟩ : TwoStep F) ≤ ⟨p, x.fst⟩ from
        ⟨h, le_rfl⟩) x.snd⟩ := by
  rfl

@[grind =]
theorem comp_res_fst {p' p : P} (h : p' ≤ p) (x : TwoStep (sliceAt F G p)) :
    ((comp F G).res h x).fst = F.res h x.fst := by rfl

end Associativity

end FiberedForcing

namespace TwoStep

section Associativity

variable {P : Type u} [Preorder P] {Q : P → Type v}
  [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
  (F : FiberedForcing P Q)
  {R : TwoStep F → Type w} [∀ x, Preorder (R x)] [∀ x, OrderTop (R x)]
  (G : FiberedForcing (TwoStep F) R)

/-- **Associativity of two-step iterated forcing**: canonical order isomorphism
`(P * Q) * R ≃o P * (Q * R)`. -/
def assocOrderIso : TwoStep G ≃o TwoStep (FiberedForcing.comp F G) where
  toFun x := ⟨x.fst.fst, ⟨x.fst.snd, x.snd⟩⟩
  invFun y := ⟨⟨y.fst, y.snd.fst⟩, y.snd.snd⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
  map_rel_iff' := by
    rintro ⟨⟨p', q'⟩, r'⟩ ⟨⟨p, q⟩, r⟩
    change (⟨p', ⟨q', r'⟩⟩ : TwoStep (FiberedForcing.comp F G)) ≤ ⟨p, ⟨q, r⟩⟩ ↔
      (⟨⟨p', q'⟩, r'⟩ : TwoStep G) ≤ ⟨⟨p, q⟩, r⟩
    simp only [_root_.Forcing.TwoStep.le_iff, FiberedForcing.comp_res_apply,
      FiberedForcing.sliceAt_res_apply, G.res_trans]
    constructor
    · rintro ⟨hp, hq, hr⟩
      exact ⟨⟨hp, hq⟩, hr⟩
    · rintro ⟨⟨hp, hq⟩, hr⟩
      exact ⟨hp, hq, hr⟩

@[simp, grind =]
theorem assocOrderIso_apply (x : TwoStep G) :
    assocOrderIso F G x = ⟨x.fst.fst, ⟨x.fst.snd, x.snd⟩⟩ := by rfl

@[simp, grind =]
theorem assocOrderIso_symm_apply (y : TwoStep (FiberedForcing.comp F G)) :
    (assocOrderIso F G).symm y = ⟨⟨y.fst, y.snd.fst⟩, y.snd.snd⟩ := by rfl

/-- The associativity isomorphism intertwines the iterated base embeddings `inl`. -/
@[grind =]
theorem assocOrderIso_inl (p : P) :
    assocOrderIso F G (_root_.Forcing.TwoStep.inl G (_root_.Forcing.TwoStep.inl F p)) =
      _root_.Forcing.TwoStep.inl (FiberedForcing.comp F G) p := by rfl

/-- Induced complete Boolean algebra isomorphism
`RO((P * Q) * R) ≃o RO(P * (Q * R))` from two-step forcing associativity. -/
def assocRegularOpenIso :
    RegularOpenAlgebra (TwoStep G) ≃o RegularOpenAlgebra (TwoStep (FiberedForcing.comp F G)) :=
  (isDenseEmbedding_of_orderIso (assocOrderIso F G)).regularOpenOrderIso

theorem assocRegularOpenIso_def :
    assocRegularOpenIso F G =
      (isDenseEmbedding_of_orderIso (assocOrderIso F G)).regularOpenOrderIso := by rfl

@[simp, grind =]
theorem assocRegularOpenIso_toRegularOpen (x : TwoStep G) :
    assocRegularOpenIso F G (toRegularOpen x) = toRegularOpen (assocOrderIso F G x) :=
  (isDenseEmbedding_of_orderIso (assocOrderIso F G)).regularOpenOrderIso_toRegularOpen x

/-- The Boolean associativity isomorphism intertwines the iterated canonical embeddings
`regularOpenInl`. -/
theorem assocRegularOpenIso_comp_regularOpenInl (u : RegularOpenAlgebra P) :
    assocRegularOpenIso F G (regularOpenInl G (regularOpenInl F u)) =
      regularOpenInl (FiberedForcing.comp F G) u := by
  conv_lhs => rw [eq_biSup_toRegularOpen u]
  conv_rhs => rw [eq_biSup_toRegularOpen u]
  simp_rw [map_iSup, regularOpenInl_toRegularOpen, assocRegularOpenIso_toRegularOpen,
    assocOrderIso_inl]

end Associativity

end TwoStep

/-! ### Boolean two-step iteration `B₁ * B₂` and nonzero completion -/

section NonzeroCompletion

/-- For any complete Boolean algebra `B`, the subtype inclusion `{b : B // b ≠ ⊥} → B` is a
Boolean completion of the forcing poset `{b : B // b ≠ ⊥}`. -/
theorem isBooleanCompletion_nonzero_val (B : Type u) [CompleteBooleanAlgebra B] :
    IsBooleanCompletion (Subtype.val : {b : B // b ≠ ⊥} → B) := by
  rw [isBooleanCompletion_iff]
  refine ⟨fun _ _ h ↦ h, fun x ↦ x.2,
    fun x y ↦ _root_.CompleteLatticeHom.compat_subtype_ne_bot_iff, ?_⟩
  exact fun b hb ↦ ⟨⟨b, hb⟩, le_rfl⟩

/-- Canonical order isomorphism (complete Boolean algebra isomorphism) between `B` and the
regular open completion `RO(B⁺)` of its nonzero forcing poset. -/
noncomputable def orderIsoRegularOpenNonzero (B : Type u) [CompleteBooleanAlgebra B] :
    B ≃o RegularOpenAlgebra {b : B // b ≠ ⊥} :=
  (isBooleanCompletion_nonzero_val B).toRegularOpenIso

theorem orderIsoRegularOpenNonzero_def (B : Type u) [CompleteBooleanAlgebra B] :
    orderIsoRegularOpenNonzero B = (isBooleanCompletion_nonzero_val B).toRegularOpenIso := by rfl

@[simp, grind =]
theorem orderIsoRegularOpenNonzero_apply_nonzero (B : Type u) [CompleteBooleanAlgebra B]
    (b : {b : B // b ≠ ⊥}) :
    orderIsoRegularOpenNonzero B b.1 = toRegularOpen b :=
  (isBooleanCompletion_nonzero_val B).toRegularOpenIso_apply_e b

@[simp, grind =]
theorem orderIsoRegularOpenNonzero_symm_toRegularOpen (B : Type u) [CompleteBooleanAlgebra B]
    (b : {b : B // b ≠ ⊥}) :
    (orderIsoRegularOpenNonzero B).symm (toRegularOpen b) = b.1 :=
  (isBooleanCompletion_nonzero_val B).toRegularOpenIso_symm_apply_toRegularOpen b

/-- Transport of order filters `Order.PFilter` along an order isomorphism `e : P ≃o Q`. -/
def pfilterEquivOfOrderIso {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    Order.PFilter P ≃ Order.PFilter Q where
  toFun F :=
    (Order.IsPFilter.of_def (F := e.symm ⁻¹' (F : Set P))
      (let ⟨p, hp⟩ := F.nonempty; ⟨e p, by simpa using hp⟩)
      (fun q₁ hq₁ q₂ hq₂ ↦ by
        obtain ⟨p, hpF, hp₁, hp₂⟩ := F.directed (e.symm q₁) hq₁ (e.symm q₂) hq₂
        exact ⟨e p, by simpa using hpF, (e.le_symm_apply).mp hp₁, (e.le_symm_apply).mp hp₂⟩)
      (fun {q₁ q₂} hle hq₁ ↦ F.mem_of_le (e.symm.monotone hle) hq₁)).toPFilter
  invFun G :=
    (Order.IsPFilter.of_def (F := e ⁻¹' (G : Set Q))
      (let ⟨q, hq⟩ := G.nonempty; ⟨e.symm q, by simpa using hq⟩)
      (fun p₁ hp₁ p₂ hp₂ ↦ by
        obtain ⟨q, hqG, hq₁, hq₂⟩ := G.directed (e p₁) hp₁ (e p₂) hp₂
        exact ⟨e.symm q, by simpa using hqG, (e.symm_apply_le).mpr hq₁,
          (e.symm_apply_le).mpr hq₂⟩)
      (fun {p₁ p₂} hle hp₁ ↦ G.mem_of_le (e.monotone hle) hp₁)).toPFilter
  left_inv F := by ext p; change e.symm (e p) ∈ F ↔ p ∈ F; simp
  right_inv G := by ext q; change e (e.symm q) ∈ G ↔ q ∈ G; simp

@[simp, grind =]
theorem mem_pfilterEquivOfOrderIso_iff {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (F : Order.PFilter P) (q : Q) :
    q ∈ pfilterEquivOfOrderIso e F ↔ e.symm q ∈ F := Iff.rfl

@[simp, grind =]
theorem mem_pfilterEquivOfOrderIso_symm_iff {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (G : Order.PFilter Q) (p : P) :
    p ∈ (pfilterEquivOfOrderIso e).symm G ↔ e p ∈ G := Iff.rfl

end NonzeroCompletion

/-- **Boolean two-step iteration** `B₁ * Q`: the regular open complete Boolean completion of the
two-step forcing poset `TwoStep F` over the nonzero poset `{a : B₁ // a ≠ ⊥}`. -/
abbrev BooleanTwoStep (B₁ : Type u) [CompleteBooleanAlgebra B₁]
    {Q : {a : B₁ // a ≠ ⊥} → Type v} [∀ a, Preorder (Q a)] [∀ a, OrderTop (Q a)]
    (F : FiberedForcing {a : B₁ // a ≠ ⊥} Q) : Type (max u v) :=
  RegularOpenAlgebra (TwoStep F)

namespace BooleanTwoStep

section Basic

variable {B₁ : Type u} [CompleteBooleanAlgebra B₁]
  {Q : {a : B₁ // a ≠ ⊥} → Type v} [∀ a, Preorder (Q a)] [∀ a, OrderTop (Q a)]

/-- Canonical injective complete Boolean algebra homomorphism `B₁ → BooleanTwoStep B₁ F`. -/
noncomputable def inlHom (F : FiberedForcing {a : B₁ // a ≠ ⊥} Q) :
    CompleteLatticeHom B₁ (BooleanTwoStep B₁ F) :=
  (TwoStep.regularOpenInl F).comp (isBooleanCompletion_nonzero_val B₁).toRegularOpenHom

theorem inlHom_def (F : FiberedForcing {a : B₁ // a ≠ ⊥} Q) :
    inlHom F = (TwoStep.regularOpenInl F).comp
      (isBooleanCompletion_nonzero_val B₁).toRegularOpenHom := by rfl

theorem inlHom_apply (F : FiberedForcing {a : B₁ // a ≠ ⊥} Q) (a : B₁) :
    inlHom F a = TwoStep.regularOpenInl F (orderIsoRegularOpenNonzero B₁ a) := by
  rw [inlHom_def, _root_.CompleteLatticeHom.comp_apply,
    IsBooleanCompletion.toRegularOpenHom_apply, orderIsoRegularOpenNonzero_def]

/-- The canonical base homomorphism `BooleanTwoStep.inlHom F` is injective. -/
theorem injective_inlHom (F : FiberedForcing {a : B₁ // a ≠ ⊥} Q) : Injective (inlHom F) := by
  intro a₁ a₂ h
  rw [inlHom_apply, inlHom_apply] at h
  exact (orderIsoRegularOpenNonzero B₁).injective (TwoStep.injective_regularOpenInl F h)

/-- On nonzero elements `a : {a : B₁ // a ≠ ⊥}`,
`inlHom F a.1 = toRegularOpen (Forcing.TwoStep.inl F a)`. -/
@[simp, grind =]
theorem inlHom_apply_nonzero (F : FiberedForcing {a : B₁ // a ≠ ⊥} Q) (a : {a : B₁ // a ≠ ⊥}) :
    inlHom F a.1 = toRegularOpen (_root_.Forcing.TwoStep.inl F a) := by
  rw [inlHom_apply, orderIsoRegularOpenNonzero_apply_nonzero, TwoStep.regularOpenInl_toRegularOpen]

/-- The Boolean projection along `inlHom F` sends `toRegularOpen q` to `q.fst.1`. -/
@[simp, grind =]
theorem proj_inlHom_toRegularOpen (F : FiberedForcing {a : B₁ // a ≠ ⊥} Q) (q : TwoStep F) :
    (inlHom F).proj (toRegularOpen q) = q.fst.1 := by
  refine eq_of_forall_ge_iff fun a ↦ ?_
  rw [_root_.CompleteLatticeHom.proj_le_iff, inlHom_apply, ← _root_.CompleteLatticeHom.proj_le_iff,
    TwoStep.proj_regularOpenInl_toRegularOpen, ← orderIsoRegularOpenNonzero_apply_nonzero B₁ q.fst,
    (orderIsoRegularOpenNonzero B₁).le_iff_le]

end Basic

end BooleanTwoStep

end PaperLib.Forcing

/-! ### Exact quotient factoring along injective complete Boolean homomorphisms -/

namespace PaperLib.CompleteLatticeHom

section QuotientFactoring

variable {B₁ : Type u} {B₂ : Type v} [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]

/-- The **quotient fiber** at a nonzero base condition `a : {a : B₁ // a ≠ ⊥}` associated to an
injective complete Boolean algebra homomorphism `i : CompleteLatticeHom B₁ B₂`: elements `b : B₂`
whose canonical projection `i.proj b` equals `a`. -/
@[ext]
structure QuotientFiber (i : CompleteLatticeHom B₁ B₂) (_hi : Injective i)
    (a : {a : B₁ // a ≠ ⊥}) : Type v where
  /-- Underlying element of `B₂`. -/
  val : B₂
  /-- Canonical projection equality `i.proj val = a`. -/
  proj_eq : i.proj val = a.1

namespace QuotientFiber

variable {i : CompleteLatticeHom B₁ B₂} {hi : Injective i} {a : {a : B₁ // a ≠ ⊥}}

/-- Partial order on `QuotientFiber i hi a` inherited from `B₂`. -/
instance instPartialOrder : PartialOrder (QuotientFiber i hi a) where
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := QuotientFiber.ext (le_antisymm h₁ h₂)

@[simp, grind =]
theorem le_iff {x y : QuotientFiber i hi a} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

theorem le_def {x y : QuotientFiber i hi a} : (x ≤ y) = (x.val ≤ y.val) := by rfl

/-- Greatest element `i a` in `QuotientFiber i hi a`. -/
instance instOrderTop : OrderTop (QuotientFiber i hi a) where
  top := ⟨i a.1, proj_apply_map hi a.1⟩
  le_top x := (i.le_apply_proj x.val).trans_eq (congrArg i x.proj_eq)

@[simp, grind =]
theorem top_val : (⊤ : QuotientFiber i hi a).val = i a.1 := by rfl

/-- Every element of `QuotientFiber i hi a` satisfies `x.val ≤ i a.1`. -/
theorem val_le_map (x : QuotientFiber i hi a) : x.val ≤ i a.1 := le_top (a := x)

/-- Every element of `QuotientFiber i hi a` is nonzero in `B₂`. -/
theorem val_ne_bot (x : QuotientFiber i hi a) : x.val ≠ ⊥ := by
  intro hbot
  have ha : a.1 = ⊥ := x.proj_eq.symm.trans (hbot ▸ proj_bot i)
  exact a.2 ha

end QuotientFiber

/-- The **quotient fibered forcing family** associated to an injective complete Boolean algebra
homomorphism `i : CompleteLatticeHom B₁ B₂`, with restriction `res h x = i a' ⊓ x`. -/
def quotientFiber (i : CompleteLatticeHom B₁ B₂) (hi : Injective i) :
    _root_.Forcing.FiberedForcing {a : B₁ // a ≠ ⊥} (QuotientFiber i hi) where
  res {a' a} h :=
    { toFun x := ⟨i a'.1 ⊓ x.val, by
        rw [proj_inf_map hi, x.proj_eq, inf_eq_left.mpr h]⟩
      monotone' _ _ hxy := inf_le_inf_left _ hxy }
  res_refl a x := by
    apply QuotientFiber.ext
    exact inf_eq_right.mpr x.val_le_map
  res_trans {a'' a' a} h₂ h₁ x := by
    apply QuotientFiber.ext
    change i a''.1 ⊓ (i a'.1 ⊓ x.val) = i a''.1 ⊓ x.val
    rw [← inf_assoc, ← map_inf, inf_eq_left.mpr h₂]
  res_top {a' a} h := by
    apply QuotientFiber.ext
    change i a'.1 ⊓ i a.1 = i a'.1
    rw [← map_inf, inf_eq_left.mpr h]

@[simp, grind =]
theorem quotientFiber_res_val (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    {a' a : {a : B₁ // a ≠ ⊥}} (h : a' ≤ a) (x : QuotientFiber i hi a) :
    ((quotientFiber i hi).res h x).val = i a'.1 ⊓ x.val := by rfl

/-- The quotient fibered forcing family `quotientFiber i hi` satisfies `HasAntichainMixing`. -/
theorem hasAntichainMixing_quotientFiber (i : CompleteLatticeHom B₁ B₂) (hi : Injective i) :
    (quotientFiber i hi).HasAntichainMixing := by
  intro a x A hA hanti y hy
  let s : B₁ := ⨆ c : A, c.1.1
  let r : B₁ := a.1 \ s
  have hs_le : s ≤ a.1 := iSup_le fun c ↦ hA c.1 c.2
  let zVal : B₂ := (i r ⊓ x.val) ⊔ ⨆ c : A, (y c).val
  have hz_proj : i.proj zVal = a.1 := by
    change i.proj ((i r ⊓ x.val) ⊔ ⨆ c : A, (y c).val) = a.1
    rw [proj_sup, proj_inf_map hi, x.proj_eq, proj_iSup]
    have hsup : (⨆ c : A, i.proj (y c).val) = s := iSup_congr fun c ↦ (y c).proj_eq
    rw [hsup, inf_eq_left.mpr sdiff_le]
    change (a.1 \ s) ⊔ s = a.1
    rw [sdiff_eq, sup_inf_right, compl_sup_eq_top, inf_top_eq, sup_eq_left.mpr hs_le]
  let z : QuotientFiber i hi a := ⟨zVal, hz_proj⟩
  refine ⟨z, ?_, fun c ↦ ?_⟩
  · refine sup_le inf_le_right (iSup_le fun c ↦ ?_)
    exact (QuotientFiber.le_iff.mp (hy c)).trans inf_le_right
  · have h_eq : ((quotientFiber i hi).res (hA c.1 c.2) z).val = (y c).val := by
      change i c.1.1 ⊓ ((i r ⊓ x.val) ⊔ ⨆ d : A, (y d).val) = (y c).val
      rw [inf_sup_left, inf_iSup_eq]
      have hfirst : i c.1.1 ⊓ (i r ⊓ x.val) = ⊥ := by
        have hcr : c.1.1 ⊓ r = ⊥ := by
          have hc_le : c.1.1 ≤ s := le_iSup (fun d : A ↦ d.1.1) c
          exact le_bot_iff.mp ((inf_le_inf_right r hc_le).trans_eq inf_sdiff_self_right)
        rw [← inf_assoc, ← map_inf, hcr, map_bot, bot_inf_eq]
      rw [hfirst, bot_sup_eq]
      refine le_antisymm (iSup_le fun d ↦ ?_) ?_
      · by_cases hdc : d = c
        · subst hdc
          exact inf_le_right
        · have hne : c.1 ≠ d.1 := fun h ↦ hdc (Subtype.ext h.symm)
          have hdisj : c.1.1 ⊓ d.1.1 = ⊥ := by
            by_contra hnbot
            exact (_root_.Forcing.isAntichain_compat_iff.mp hanti c.2 d.2 hne)
              (_root_.CompleteLatticeHom.compat_subtype_ne_bot_iff.mpr hnbot)
          calc
            i c.1.1 ⊓ (y d).val ≤ i c.1.1 ⊓ i d.1.1 := inf_le_inf_left _ (y d).val_le_map
            _ = i (c.1.1 ⊓ d.1.1) := (map_inf i _ _).symm
            _ = ⊥ := by rw [hdisj, map_bot]
            _ ≤ (y c).val := bot_le
      · refine le_iSup_of_le c ?_
        exact (inf_eq_right.mpr (y c).val_le_map).ge
    exact ⟨h_eq.le, h_eq.ge⟩

/-- **Exact Poset Factoring Isomorphism**: for any injective `i : CompleteLatticeHom B₁ B₂`,
`TwoStep (quotientFiber i hi) ≃o {b : B₂ // b ≠ ⊥}`. -/
def twoStepQuotientFiberOrderIso (i : CompleteLatticeHom B₁ B₂) (hi : Injective i) :
    _root_.Forcing.TwoStep (quotientFiber i hi) ≃o {b : B₂ // b ≠ ⊥} where
  toFun x := ⟨x.snd.val, x.snd.val_ne_bot⟩
  invFun b := ⟨⟨i.proj b.1, i.proj_ne_bot b.2⟩, ⟨b.1, rfl⟩⟩
  left_inv x := by
    cases x with
    | mk a b =>
      cases a with
      | mk a₁ ha₁ =>
        cases b with
        | mk v hv =>
          dsimp only at hv
          subst hv
          rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x' x
    constructor
    · intro hle
      have hfst : x'.fst ≤ x.fst := by
        change x'.fst.1 ≤ x.fst.1
        rw [← x'.snd.proj_eq, ← x.snd.proj_eq]
        exact proj_mono i hle
      exact ⟨hfst, le_inf x'.snd.val_le_map hle⟩
    · rintro ⟨_, hle⟩
      exact (QuotientFiber.le_iff.mp hle).trans inf_le_right

@[simp, grind =]
theorem twoStepQuotientFiberOrderIso_apply_val (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    (x : _root_.Forcing.TwoStep (quotientFiber i hi)) :
    ((twoStepQuotientFiberOrderIso i hi x : {b : B₂ // b ≠ ⊥}) : B₂) = x.snd.val := by rfl

@[simp, grind =]
theorem twoStepQuotientFiberOrderIso_symm_fst_val (i : CompleteLatticeHom B₁ B₂)
    (hi : Injective i) (b : {b : B₂ // b ≠ ⊥}) :
    ((twoStepQuotientFiberOrderIso i hi).symm b).fst.1 = i.proj b.1 := by rfl

@[simp, grind =]
theorem twoStepQuotientFiberOrderIso_symm_snd_val (i : CompleteLatticeHom B₁ B₂)
    (hi : Injective i) (b : {b : B₂ // b ≠ ⊥}) :
    ((twoStepQuotientFiberOrderIso i hi).symm b).snd.val = b.1 := by rfl

/-- The poset factoring isomorphism sends `TwoStep.inl (quotientFiber i hi) a` to
`i.toNonzero hi a`. -/
@[simp, grind =]
theorem twoStepQuotientFiberOrderIso_inl (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    (a : {a : B₁ // a ≠ ⊥}) :
    twoStepQuotientFiberOrderIso i hi (_root_.Forcing.TwoStep.inl (quotientFiber i hi) a) =
      i.toNonzero hi a := by
  rfl

/-- **Exact Complete Boolean Algebra Quotient Factoring**: every injective complete Boolean
algebra homomorphism `i : CompleteLatticeHom B₁ B₂` factors `B₂` as
`BooleanTwoStep B₁ (quotientFiber i hi) ≃o B₂`. -/
noncomputable def booleanTwoStepQuotientIso (i : CompleteLatticeHom B₁ B₂) (hi : Injective i) :
    Forcing.BooleanTwoStep B₁ (quotientFiber i hi) ≃o B₂ :=
  ((_root_.Forcing.isDenseEmbedding_of_orderIso
      (twoStepQuotientFiberOrderIso i hi)).regularOpenOrderIso).trans
    (Forcing.orderIsoRegularOpenNonzero B₂).symm

theorem booleanTwoStepQuotientIso_def (i : CompleteLatticeHom B₁ B₂) (hi : Injective i) :
    booleanTwoStepQuotientIso i hi =
      ((_root_.Forcing.isDenseEmbedding_of_orderIso
        (twoStepQuotientFiberOrderIso i hi)).regularOpenOrderIso).trans
        (Forcing.orderIsoRegularOpenNonzero B₂).symm := by rfl

@[simp, grind =]
theorem booleanTwoStepQuotientIso_toRegularOpen (i : CompleteLatticeHom B₁ B₂)
    (hi : Injective i) (x : _root_.Forcing.TwoStep (quotientFiber i hi)) :
    booleanTwoStepQuotientIso i hi (_root_.Forcing.toRegularOpen x) = x.snd.val := by
  rw [booleanTwoStepQuotientIso_def, OrderIso.trans_apply,
    _root_.Forcing.IsDenseEmbedding.regularOpenOrderIso_toRegularOpen,
    Forcing.orderIsoRegularOpenNonzero_symm_toRegularOpen,
    twoStepQuotientFiberOrderIso_apply_val]

/-- Compatibility of the quotient factoring isomorphism with the base embedding `i`:
`booleanTwoStepQuotientIso i hi (BooleanTwoStep.inlHom (quotientFiber i hi) a) = i a`. -/
@[simp, grind =]
theorem booleanTwoStepQuotientIso_inlHom (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    (a : B₁) :
    booleanTwoStepQuotientIso i hi
      (Forcing.BooleanTwoStep.inlHom (quotientFiber i hi) a) = i a := by
  conv_lhs => rw [(Forcing.isBooleanCompletion_nonzero_val B₁).eq_iSup_le a]
  conv_rhs => rw [(Forcing.isBooleanCompletion_nonzero_val B₁).eq_iSup_le a]
  simp_rw [map_iSup, Forcing.BooleanTwoStep.inlHom_apply_nonzero,
    booleanTwoStepQuotientIso_toRegularOpen]
  rfl

/-- **Two-step filter decomposition along an injective `CompleteLatticeHom`**:
`Order.PFilter {b : B₂ // b ≠ ⊥}` is equivalent to pairs `(G, K)` of a base filter `G` on `B₁⁺`
and a fiber filter `K` on `GenericFiber (quotientFiber i hi) G`. -/
def pfilterEquivTwoStep (i : CompleteLatticeHom B₁ B₂) (hi : Injective i) :
    Order.PFilter {b : B₂ // b ≠ ⊥} ≃
      (G : Order.PFilter {a : B₁ // a ≠ ⊥}) ×
        Order.PFilter (_root_.Forcing.GenericFiber (quotientFiber i hi) G) :=
  (Forcing.pfilterEquivOfOrderIso (twoStepQuotientFiberOrderIso i hi).symm).trans
    (_root_.Forcing.TwoStep.pfilterEquiv (quotientFiber i hi))

theorem pfilterEquivTwoStep_def (i : CompleteLatticeHom B₁ B₂) (hi : Injective i) :
    pfilterEquivTwoStep i hi =
      (Forcing.pfilterEquivOfOrderIso (twoStepQuotientFiberOrderIso i hi).symm).trans
        (_root_.Forcing.TwoStep.pfilterEquiv (quotientFiber i hi)) := by rfl

/-- The base filter extracted by `pfilterEquivTwoStep i hi H` is precisely the preimage of `H`
along `i.toNonzero hi`. -/
@[simp, grind =]
theorem mem_pfilterEquivTwoStep_fst_iff (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    (H : Order.PFilter {b : B₂ // b ≠ ⊥}) (a : {a : B₁ // a ≠ ⊥}) :
    a ∈ (pfilterEquivTwoStep i hi H).1 ↔ i.toNonzero hi a ∈ H := by
  rw [pfilterEquivTwoStep_def, Equiv.trans_apply, _root_.Forcing.TwoStep.pfilterEquiv_apply,
    _root_.Forcing.TwoStep.mem_baseFilter_iff_inl_mem, Forcing.mem_pfilterEquivOfOrderIso_iff,
    OrderIso.symm_symm, twoStepQuotientFiberOrderIso_inl]

/-! ### Concrete quotient poset `B₂ / G` -/

/-- The **concrete quotient poset** `B₂ / G` of an injective complete Boolean algebra homomorphism
`i : CompleteLatticeHom B₁ B₂` over a base filter `G : Order.PFilter {a : B₁ // a ≠ ⊥}`,
consisting of all elements `b : B₂` whose projection `i.proj b` lies in `G`, ordered by
`x ≤ y ↔ ∃ a ∈ G, i a ⊓ x ≤ y`. -/
@[ext]
structure QuotientPoset (i : CompleteLatticeHom B₁ B₂) (_hi : Injective i)
    (G : Order.PFilter {a : B₁ // a ≠ ⊥}) : Type v where
  /-- Underlying element of `B₂`. -/
  val : B₂
  /-- The projection `i.proj val` is nonzero. -/
  proj_ne_bot : i.proj val ≠ ⊥
  /-- The nonzero projection `⟨i.proj val, proj_ne_bot⟩` belongs to `G`. -/
  proj_mem : (⟨i.proj val, proj_ne_bot⟩ : {a : B₁ // a ≠ ⊥}) ∈ G

namespace QuotientPoset

variable {i : CompleteLatticeHom B₁ B₂} {hi : Injective i}
  {G : Order.PFilter {a : B₁ // a ≠ ⊥}}

/-- Preorder on `QuotientPoset i hi G`: `x ≤ y ↔ ∃ a ∈ G, i a ⊓ x.val ≤ y.val`. -/
instance instPreorder : Preorder (QuotientPoset i hi G) where
  le x y := ∃ a ∈ G, i a.1 ⊓ x.val ≤ y.val
  le_refl x := ⟨⟨i.proj x.val, x.proj_ne_bot⟩, x.proj_mem, inf_le_right⟩
  le_trans x y z := by
    rintro ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
    obtain ⟨a, haG, ha₁', ha₂'⟩ := G.directed a₁ ha₁ a₂ ha₂
    refine ⟨a, haG, ?_⟩
    calc
      i a.1 ⊓ x.val = i a.1 ⊓ (i a.1 ⊓ x.val) := by rw [← inf_assoc, inf_idem]
      _ ≤ i a₂.1 ⊓ (i a₁.1 ⊓ x.val) :=
        inf_le_inf (OrderHomClass.mono i ha₂') (inf_le_inf_right _ (OrderHomClass.mono i ha₁'))
      _ ≤ i a₂.1 ⊓ y.val := inf_le_inf_left _ h₁
      _ ≤ z.val := h₂

@[grind =]
theorem le_iff {x y : QuotientPoset i hi G} :
    x ≤ y ↔ ∃ a ∈ G, i a.1 ⊓ x.val ≤ y.val := Iff.rfl

theorem le_def {x y : QuotientPoset i hi G} :
    (x ≤ y) = ∃ a ∈ G, i a.1 ⊓ x.val ≤ y.val := by rfl

/-- Greatest element `⊤` of `QuotientPoset i hi G`. -/
instance instOrderTop : OrderTop (QuotientPoset i hi G) where
  top :=
    { val := ⊤
      proj_ne_bot := by
        rw [proj_top hi]
        obtain ⟨a₀, _⟩ := G.nonempty
        exact ne_bot_of_le_ne_bot a₀.2 le_top
      proj_mem := by
        obtain ⟨a₀, ha₀⟩ := G.nonempty
        refine G.mem_of_le ?_ ha₀
        change a₀.1 ≤ i.proj ⊤
        rw [proj_top hi]
        exact le_top }
  le_top x := ⟨⟨i.proj x.val, x.proj_ne_bot⟩, x.proj_mem, le_top⟩

@[simp, grind =]
theorem top_val : (⊤ : QuotientPoset i hi G).val = ⊤ := by rfl

/-- Canonical map `QuotientPoset i hi G → GenericFiber (quotientFiber i hi) G` sending `x` to the
equivalence class of `(i.proj x.val, x.val)`. -/
def toGenericFiber (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    (G : Order.PFilter {a : B₁ // a ≠ ⊥}) (x : QuotientPoset i hi G) :
    _root_.Forcing.GenericFiber (quotientFiber i hi) G :=
  _root_.Forcing.GenericFiber.mkQuot (quotientFiber i hi) G
    ⟨i.proj x.val, x.proj_ne_bot⟩ x.proj_mem ⟨x.val, rfl⟩

theorem toGenericFiber_def (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    (G : Order.PFilter {a : B₁ // a ≠ ⊥}) (x : QuotientPoset i hi G) :
    toGenericFiber i hi G x =
      _root_.Forcing.GenericFiber.mkQuot (quotientFiber i hi) G
        ⟨i.proj x.val, x.proj_ne_bot⟩ x.proj_mem ⟨x.val, rfl⟩ := by rfl

/-- The canonical map `toGenericFiber : B₂ / G → GenericFiber (quotientFiber i hi) G` is
surjective. -/
theorem toGenericFiber_surjective (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    (G : Order.PFilter {a : B₁ // a ≠ ⊥}) :
    Surjective (toGenericFiber i hi G) := by
  intro u
  obtain ⟨a, haG, b, rfl⟩ := _root_.Forcing.GenericFiber.exists_rep u
  have hne : i.proj b.val ≠ ⊥ := b.proj_eq.symm ▸ a.2
  have hmem : (⟨i.proj b.val, hne⟩ : {a : B₁ // a ≠ ⊥}) ∈ G := by
    convert haG using 1
    exact Subtype.ext b.proj_eq
  refine ⟨⟨b.val, hne, hmem⟩, ?_⟩
  rw [toGenericFiber_def, _root_.Forcing.GenericFiber.mkQuot_eq_mkQuot_iff]
  refine ⟨a, haG, (Subtype.ext b.proj_eq).ge, le_rfl, ?_⟩
  apply QuotientFiber.ext
  change i a.1 ⊓ b.val = i a.1 ⊓ b.val
  rfl

/-- `toGenericFiber` both preserves and reflects the forcing preorder (`B₂ / G` and
`GenericFiber (quotientFiber i hi) G` carry the exact same preorder). -/
@[simp, grind =]
theorem toGenericFiber_le_iff (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    (G : Order.PFilter {a : B₁ // a ≠ ⊥}) {x y : QuotientPoset i hi G} :
    toGenericFiber i hi G x ≤ toGenericFiber i hi G y ↔ x ≤ y := by
  rw [toGenericFiber_def, toGenericFiber_def,
    _root_.Forcing.GenericFiber.mkQuot_le_mkQuot_iff, le_iff]
  constructor
  · rintro ⟨r, hrG, _, _, hle⟩
    exact ⟨r, hrG, (QuotientFiber.le_iff.mp hle).trans inf_le_right⟩
  · rintro ⟨a, haG, hle⟩
    obtain ⟨r₁, hr₁G, hr₁a, hr₁x⟩ := G.directed a haG ⟨i.proj x.val, x.proj_ne_bot⟩ x.proj_mem
    obtain ⟨r, hrG, hrr₁, hry⟩ := G.directed r₁ hr₁G ⟨i.proj y.val, y.proj_ne_bot⟩ y.proj_mem
    refine ⟨r, hrG, hrr₁.trans hr₁x, hry, ?_⟩
    change i r.1 ⊓ x.val ≤ i r.1 ⊓ y.val
    refine le_inf inf_le_left ?_
    exact (inf_le_inf_right _ (OrderHomClass.mono i (hrr₁.trans hr₁a))).trans hle

/-- `toGenericFiber` preserves the greatest element `⊤`. -/
@[simp, grind =]
theorem toGenericFiber_top (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    (G : Order.PFilter {a : B₁ // a ≠ ⊥}) :
    toGenericFiber i hi G ⊤ = ⊤ := by
  rw [toGenericFiber_def]
  have heq : (⟨(⊤ : QuotientPoset i hi G).val, rfl⟩ :
      QuotientFiber i hi ⟨i.proj (⊤ : QuotientPoset i hi G).val,
        (⊤ : QuotientPoset i hi G).proj_ne_bot⟩) = ⊤ := by
    apply QuotientFiber.ext
    change (⊤ : B₂) = i (i.proj ⊤)
    rw [proj_top hi, map_top]
  rw [heq, _root_.Forcing.GenericFiber.mkQuot_top]

/-- The canonical map `toGenericFiber : B₂ / G → GenericFiber (quotientFiber i hi) G` is a dense
embedding of forcing preorders. -/
theorem isDenseEmbedding_toGenericFiber (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    (G : Order.PFilter {a : B₁ // a ≠ ⊥}) :
    _root_.Forcing.IsDenseEmbedding (toGenericFiber i hi G) := by
  rw [_root_.Forcing.isDenseEmbedding_iff]
  refine ⟨fun _ _ h ↦ (toGenericFiber_le_iff i hi G).mpr h, fun x y hcompat ↦ ?_, ?_⟩
  · obtain ⟨u, hux, huy⟩ := _root_.Forcing.compat_iff.mp hcompat
    obtain ⟨z, rfl⟩ := toGenericFiber_surjective i hi G u
    exact _root_.Forcing.compat_iff.mpr
      ⟨z, (toGenericFiber_le_iff i hi G).mp hux, (toGenericFiber_le_iff i hi G).mp huy⟩
  · rw [_root_.Forcing.isDense_iff]
    intro u
    obtain ⟨z, rfl⟩ := toGenericFiber_surjective i hi G u
    exact ⟨toGenericFiber i hi G z, le_rfl, ⟨z, rfl⟩⟩

/-- The regular open completion of the concrete quotient poset `B₂ / G` is canonically
isomorphic to the regular open completion of `GenericFiber (quotientFiber i hi) G`. -/
def regularOpenOrderIso (i : CompleteLatticeHom B₁ B₂) (hi : Injective i)
    (G : Order.PFilter {a : B₁ // a ≠ ⊥}) :
    _root_.Forcing.RegularOpenAlgebra (QuotientPoset i hi G) ≃o
      _root_.Forcing.RegularOpenAlgebra (_root_.Forcing.GenericFiber (quotientFiber i hi) G) :=
  (isDenseEmbedding_toGenericFiber i hi G).regularOpenOrderIso

end QuotientPoset

end QuotientFactoring

end PaperLib.CompleteLatticeHom

/-! ### Concrete non-vacuity and instantiated witnesses on `BinaryTreeCond` -/

namespace PaperLib.Forcing

open _root_.Forcing

section Witnesses

/-- Concrete injective complete Boolean algebra homomorphism
`RO(BinaryTreeCond) → RO(BinaryTreeCond × BinaryTreeCond)` induced by `p ↦ (p, ⊤)`. -/
private def binaryTreeProdInlHom :
    CompleteLatticeHom (RegularOpenAlgebra BinaryTreeCond)
      (RegularOpenAlgebra (BinaryTreeCond × BinaryTreeCond)) :=
  isCompleteEmbedding_inlTopBinaryTreeCond.regularOpenHom

/-- Injectivity of `binaryTreeProdInlHom`. -/
private theorem injective_binaryTreeProdInlHom : Injective binaryTreeProdInlHom :=
  isCompleteEmbedding_inlTopBinaryTreeCond.injective_regularOpenHom

private lemma proj_binaryTreeProdInlHom_top_pair (q : BinaryTreeCond) :
    binaryTreeProdInlHom.proj (toRegularOpen ((⊤ : BinaryTreeCond), q)) = ⊤ := by
  refine le_antisymm le_top ?_
  by_contra hnotle
  have hne : (⊤ : RegularOpenAlgebra BinaryTreeCond) ⊓
      (binaryTreeProdInlHom.proj (toRegularOpen ((⊤ : BinaryTreeCond), q)))ᶜ ≠ ⊥ :=
    fun hbot ↦ hnotle (by
      simpa only [compl_compl] using (disjoint_iff.mpr hbot).le_compl_right)
  obtain ⟨p, hp⟩ := exists_toRegularOpen_le hne
  have hp_disj : toRegularOpen p ⊓
      binaryTreeProdInlHom.proj (toRegularOpen ((⊤ : BinaryTreeCond), q)) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right _ (hp.trans inf_le_right)).trans_eq compl_inf_eq_bot)
  have hbot : toRegularOpen (inlTopBinaryTreeCond p) ⊓
      toRegularOpen ((⊤ : BinaryTreeCond), q) = ⊥ := by
    have h1 : binaryTreeProdInlHom (toRegularOpen p) ⊓
        binaryTreeProdInlHom
          (binaryTreeProdInlHom.proj (toRegularOpen ((⊤ : BinaryTreeCond), q))) = ⊥ := by
      rw [← map_inf, hp_disj, map_bot]
    refine le_bot_iff.mp ?_
    calc
      toRegularOpen (inlTopBinaryTreeCond p) ⊓ toRegularOpen ((⊤ : BinaryTreeCond), q)
          ≤ binaryTreeProdInlHom (toRegularOpen p) ⊓
              binaryTreeProdInlHom
                (binaryTreeProdInlHom.proj (toRegularOpen ((⊤ : BinaryTreeCond), q))) :=
        inf_le_inf (isCompleteEmbedding_inlTopBinaryTreeCond.toRegularOpen_le_regularOpenHom p)
          (binaryTreeProdInlHom.le_apply_proj _)
      _ = ⊥ := h1
  have hcompat : Compat (inlTopBinaryTreeCond p) ((⊤ : BinaryTreeCond), q) :=
    compat_prod_iff.mpr ⟨compat_of_le_right le_top, compat_of_le_left le_top⟩
  exact (disjoint_toRegularOpen_iff.mp (disjoint_iff.mpr hbot)) hcompat

/-- Concrete nontrivial witness for exact Boolean quotient factoring on `BinaryTreeCond`:
`binaryTreeProdInlHom` is injective, its quotient fiber at `⊤` is nontrivial, its quotient
fibered family satisfies `HasAntichainMixing`, its `BooleanTwoStep` is nontrivial, and
`booleanTwoStepQuotientIso` intertwines `BooleanTwoStep.inlHom` with `binaryTreeProdInlHom`. -/
private theorem binaryTreeProd_quotient_witness :
    let F := CompleteLatticeHom.quotientFiber binaryTreeProdInlHom injective_binaryTreeProdInlHom
    Injective binaryTreeProdInlHom ∧
      Nontrivial (CompleteLatticeHom.QuotientFiber binaryTreeProdInlHom
        injective_binaryTreeProdInlHom ⟨⊤, top_ne_bot⟩) ∧
      F.HasAntichainMixing ∧
      Nontrivial (BooleanTwoStep (RegularOpenAlgebra BinaryTreeCond) F) ∧
      ∀ a : RegularOpenAlgebra BinaryTreeCond,
        CompleteLatticeHom.booleanTwoStepQuotientIso binaryTreeProdInlHom
          injective_binaryTreeProdInlHom (BooleanTwoStep.inlHom F a) =
            binaryTreeProdInlHom a := by
  let F := CompleteLatticeHom.quotientFiber binaryTreeProdInlHom injective_binaryTreeProdInlHom
  have hfib_nontriv :
      Nontrivial (CompleteLatticeHom.QuotientFiber binaryTreeProdInlHom
        injective_binaryTreeProdInlHom ⟨⊤, top_ne_bot⟩) := by
    let x₀ : CompleteLatticeHom.QuotientFiber binaryTreeProdInlHom
        injective_binaryTreeProdInlHom ⟨⊤, top_ne_bot⟩ :=
      ⟨toRegularOpen ((⊤ : BinaryTreeCond), (⟨[false]⟩ : BinaryTreeCond)),
        proj_binaryTreeProdInlHom_top_pair ⟨[false]⟩⟩
    let x₁ : CompleteLatticeHom.QuotientFiber binaryTreeProdInlHom
        injective_binaryTreeProdInlHom ⟨⊤, top_ne_bot⟩ :=
      ⟨toRegularOpen ((⊤ : BinaryTreeCond), (⟨[true]⟩ : BinaryTreeCond)),
        proj_binaryTreeProdInlHom_top_pair ⟨[true]⟩⟩
    refine ⟨x₀, x₁, fun heq ↦ ?_⟩
    have hval :
        toRegularOpen ((⊤ : BinaryTreeCond), (⟨[false]⟩ : BinaryTreeCond)) =
          toRegularOpen ((⊤ : BinaryTreeCond), (⟨[true]⟩ : BinaryTreeCond)) :=
      congrArg CompleteLatticeHom.QuotientFiber.val heq
    have hcomp : Compat ((⊤ : BinaryTreeCond), (⟨[false]⟩ : BinaryTreeCond))
        ((⊤ : BinaryTreeCond), (⟨[true]⟩ : BinaryTreeCond)) := by
      by_contra hnc
      have hinf := disjoint_iff.mp (disjoint_toRegularOpen_iff.mpr hnc)
      rw [← hval, inf_idem] at hinf
      exact toRegularOpen_ne_bot _ hinf
    have hc₂ : Compat (⟨[false]⟩ : BinaryTreeCond) ⟨[true]⟩ := (compat_prod_iff.mp hcomp).2
    rw [compat_binaryTreeCond_iff] at hc₂
    simp at hc₂
  have hbt_nontriv : Nontrivial (BooleanTwoStep (RegularOpenAlgebra BinaryTreeCond) F) := by
    let e := CompleteLatticeHom.booleanTwoStepQuotientIso binaryTreeProdInlHom
      injective_binaryTreeProdInlHom
    exact e.symm.injective.nontrivial
  exact ⟨injective_binaryTreeProdInlHom, hfib_nontriv,
    CompleteLatticeHom.hasAntichainMixing_quotientFiber _ _, hbt_nontriv,
    CompleteLatticeHom.booleanTwoStepQuotientIso_inlHom _ _⟩

/-- Concrete 3-stage associativity witness on constant fibers of `BinaryTreeCond`:
`TwoStep G` is nontrivial, `assocOrderIso` intertwines the iterated base embeddings `inl`, and
`assocRegularOpenIso` intertwines the iterated Boolean embeddings `regularOpenInl`. -/
private theorem binaryTreeCond_threeStage_assoc_witness :
    let F := FiberedForcing.const BinaryTreeCond BinaryTreeCond
    let G := FiberedForcing.const (TwoStep F) BinaryTreeCond
    Nontrivial (TwoStep G) ∧
      (∀ p : BinaryTreeCond,
        TwoStep.assocOrderIso F G
            (_root_.Forcing.TwoStep.inl G (_root_.Forcing.TwoStep.inl F p)) =
          _root_.Forcing.TwoStep.inl (FiberedForcing.comp F G) p) ∧
      (∀ u : RegularOpenAlgebra BinaryTreeCond,
        TwoStep.assocRegularOpenIso F G (TwoStep.regularOpenInl G (TwoStep.regularOpenInl F u)) =
          TwoStep.regularOpenInl (FiberedForcing.comp F G) u) := by
  let F := FiberedForcing.const BinaryTreeCond BinaryTreeCond
  let G := FiberedForcing.const (TwoStep F) BinaryTreeCond
  exact ⟨inferInstance, TwoStep.assocOrderIso_inl F G,
    TwoStep.assocRegularOpenIso_comp_regularOpenInl F G⟩

end Witnesses

end PaperLib.Forcing
