module

public import PaperLib.GroupTheory.Semigroup.TransformationSemigroup
public import PaperLib.GroupTheory.Semigroup.Variant.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Local Subsemigroups and Variants of Full Transformation Monoids

This module develops local subsemigroups $\alpha T_X \alpha$ and Hickey sandwich variants $T_X^c$
of full right transformation monoids $T_X = \mathrm{End}(X)^{\mathrm{op}}$ (`Semigroup.EndRight X`)
with diagram-order multiplication $(\alpha \cdot \beta)(x) = \beta(\alpha(x))$.

## Main declarations

- `PaperLib.Semigroup.EndRight.im`, `PaperLib.Semigroup.EndRight.rank`,
  `PaperLib.Semigroup.EndRight.imRestrict`, `PaperLib.Semigroup.EndRight.rank_imRestrict`: image,
  rank, unit criteria, and image restriction.
- `PaperLib.Semigroup.EndRight.mem_localSubsemigroup_iff_im_subset_and_ker`,
  `PaperLib.Semigroup.EndRight.localSubsemigroupMulEquivVariantIm`,
  `PaperLib.Semigroup.EndRight.natCard_localSubsemigroup`,
  `PaperLib.Semigroup.EndRight.exists_variant_mulEquiv_localSubsemigroup`: section-free isomorphism
  $\alpha T_X \alpha \simeq_* T_{\mathrm{im}(\alpha)}^{\alpha|_{\mathrm{im}(\alpha)}}$ and finite
  cardinality $\mathrm{rank}(\alpha)^{\mathrm{rank}(\alpha)}$.
- `PaperLib.Semigroup.rightZeros`, `PaperLib.MulEquiv.rightZerosEquiv`,
  `PaperLib.Semigroup.EndRight.constElem`,
  `PaperLib.Semigroup.EndRight.nonempty_variant_mulEquiv_iff`,
  `PaperLib.Semigroup.EndRight.nonempty_variant_mulEquiv_iff_ker`,
  `PaperLib.Semigroup.EndRight.nonempty_variant_fin_mulEquiv_iff`,
  `PaperLib.Semigroup.EndRight.nonempty_localSubsemigroup_fin_mulEquiv_iff`: right-zero sets and
  the Dolinka–East variant and local-subsemigroup isomorphism theorems.
- `PaperLib.Semigroup.EndRight.stableImage`, `PaperLib.Semigroup.EndRight.stabiliser`,
  `PaperLib.Semigroup.EndRight.stableImage_eq_im_pow_stabiliser`,
  `PaperLib.Semigroup.EndRight.nonempty_localSubsemigroup_mulEquiv_of_stabiliser_le_one`,
  `PaperLib.Semigroup.EndRight.not_exists_isUnit_or_id_of_two_le_stabiliser`,
  `PaperLib.Semigroup.EndRight.nonempty_localSubsemigroup_fin_mulEquiv_of_rank_le_two`: stable
  image, stabiliser index $s(\alpha)$, the $s(\alpha) \le 1$ isomorphism, and $s(\alpha) \ge 2$
  structure.
- `PaperLib.Semigroup.EndRight.finFiveLocalLeft`, `PaperLib.Semigroup.EndRight.finFiveLocalRight`,
  `PaperLib.Semigroup.EndRight.not_nonempty_localSubsemigroup_finFiveLocal_mulEquiv`,
  `PaperLib.Semigroup.EndRight.finFourSandwichLeft`,
  `PaperLib.Semigroup.EndRight.finFourSandwichRight`,
  `PaperLib.Semigroup.EndRight.not_nonempty_variant_finFourSandwich_mulEquiv`: sharpness witnesses.

## References

- I. Dolinka and J. East, *Variants of finite full transformation semigroups*, Internat. J. Algebra
  Comput. (2015).
- J. B. Hickey, *Semigroups under a sandwich operation*, Proc. Edinburgh Math. Soc. (1983).
- O. Ganyushkin and V. Mazorchuk, *Classical Finite Transformation Semigroups: An Introduction*,
  Springer (2009).
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995).
-/

public section

namespace PaperLib

open _root_.Semigroup (EndRight)

namespace Semigroup

namespace EndRight

/-! ### 1. Finiteness, Image, Rank, and Image Restriction on `EndRight X` -/

section FinitenessAndCongr

/-- Bijection between `Semigroup.EndRight X` and `X → X`. -/
@[expose] def equivFun (X : Type*) : EndRight X ≃ (X → X) :=
  ⟨fun f x ↦ f.unop x, _root_.Semigroup.EndRight.of X, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma equivFun_def (X : Type*) :
    equivFun X = ⟨fun f x ↦ f.unop x, _root_.Semigroup.EndRight.of X, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

@[simp, grind =] theorem equivFun_apply {X : Type*} (f : EndRight X) (x : X) :
    equivFun X f x = f.unop x := rfl

@[simp, grind =] theorem equivFun_symm_apply {X : Type*} (f : X → X) :
    (equivFun X).symm f = _root_.Semigroup.EndRight.of X f := rfl

/-- Decidable equality on `Semigroup.EndRight X` when `X` is finite with decidable equality.
Enable with `open scoped PaperLib.Semigroup.EndRight`. -/
@[instance_reducible] def instDecidableEq {X : Type*} [Fintype X]
    [DecidableEq X] : DecidableEq (EndRight X) :=
  Equiv.decidableEq (equivFun X)

/-- Finiteness of `Semigroup.EndRight X` inherited from `[Finite X]`.
Enable with `open scoped PaperLib.Semigroup.EndRight`. -/
theorem instFinite {X : Type*} [Finite X] : Finite (EndRight X) :=
  Finite.of_equiv (X → X) (equivFun X).symm

/-- Finite enumeration on `Semigroup.EndRight X` when `X` is a `Fintype` with decidable equality.
Enable with `open scoped PaperLib.Semigroup.EndRight`. -/
@[instance_reducible] def instFintype {X : Type*} [Fintype X] [DecidableEq X] :
    Fintype (EndRight X) :=
  Fintype.ofEquiv (X → X) (equivFun X).symm

scoped[PaperLib.Semigroup.EndRight] attribute [instance] instDecidableEq
scoped[PaperLib.Semigroup.EndRight] attribute [instance] instFinite
scoped[PaperLib.Semigroup.EndRight] attribute [instance] instFintype

section
open scoped PaperLib.Semigroup.EndRight

/-- Cardinality of `Semigroup.EndRight X` on a finite type `X`. -/
theorem card_endRight {X : Type*} [Fintype X] [DecidableEq X] :
    Fintype.card (EndRight X) = Fintype.card X ^ Fintype.card X := by
  rw [Fintype.card_congr (equivFun X), Fintype.card_fun]

scoped[PaperLib.Semigroup.EndRight] attribute [simp] card_endRight

/-- `Nat.card` of `Semigroup.EndRight X` on a finite type `X`. -/
theorem natCard_endRight {X : Type*} [Finite X] :
    Nat.card (EndRight X) = Nat.card X ^ Nat.card X := by
  classical cases nonempty_fintype X; simp [Nat.card_eq_fintype_card]

end

private def congr {X Y : Type*} (e : X ≃ Y) : EndRight X ≃* EndRight Y where
  toFun f := _root_.Semigroup.EndRight.of Y (fun y ↦ e (f.unop (e.symm y)))
  invFun g := _root_.Semigroup.EndRight.of X (fun x ↦ e.symm (g.unop (e x)))
  left_inv f := _root_.Semigroup.EndRight.ext fun x ↦ by simp
  right_inv g := _root_.Semigroup.EndRight.ext fun y ↦ by simp
  map_mul' f g := _root_.Semigroup.EndRight.ext fun y ↦ by simp

end FinitenessAndCongr

section ImageAndRank

variable {X : Type*}

/-- The image $\mathrm{im}(\alpha) = \{\alpha(x) \mid x \in X\} \subseteq X$ of $\alpha \in T_X$. -/
@[expose] def im (α : EndRight X) : Set X := Set.range α.unop

lemma im_def (α : EndRight X) : im α = Set.range α.unop := rfl

@[grind =] theorem mem_im_iff {α : EndRight X} {y : X} :
    y ∈ im α ↔ ∃ x : X, α.unop x = y := Iff.rfl

/-- The identity transformation $1 \in T_X$ has image `Set.univ`. -/
@[simp] theorem im_one : im (1 : EndRight X) = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩

private lemma im_mul_eq_image (α β : EndRight X) : im (α * β) = β.unop '' im α :=
  Set.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨α.unop x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨x, hy⟩⟩

/-- In diagram order, $\mathrm{im}(\alpha \cdot \beta) \subseteq \mathrm{im}(\beta)$. -/
theorem im_mul_subset_right (α β : EndRight X) : im (α * β) ⊆ im β := by
  rintro _ ⟨x, rfl⟩; exact ⟨α.unop x, rfl⟩

private lemma im_pow_succ (α : EndRight X) (n : ℕ) : im (α ^ (n + 1)) = α.unop '' im (α ^ n) := by
  rw [pow_succ, im_mul_eq_image]

/-- Descent of iterated images $\mathrm{im}(\alpha^{n+1}) \subseteq \mathrm{im}(\alpha^n)$. -/
theorem im_pow_succ_subset (α : EndRight X) (n : ℕ) : im (α ^ (n + 1)) ⊆ im (α ^ n) := by
  rw [pow_succ']; exact im_mul_subset_right α (α ^ n)

/-- The sequence $n \mapsto \mathrm{im}(\alpha^n)$ is antitone. -/
theorem antitone_im_pow (α : EndRight X) : Antitone (fun n : ℕ ↦ im (α ^ n)) :=
  antitone_nat_of_succ_le (im_pow_succ_subset α)

/-- The rank $\mathrm{rank}(\alpha) = \lvert \mathrm{im}(\alpha) \rvert$ via `Nat.card`. -/
@[expose] noncomputable def rank (α : EndRight X) : ℕ := Nat.card (im α)

lemma rank_def (α : EndRight X) : rank α = Nat.card (im α) := rfl

private lemma rank_congr {Y : Type*} (e : X ≃ Y) (α : EndRight X) : rank (congr e α) = rank α :=
  Nat.card_congr
    { toFun := fun y ↦ ⟨e.symm y.1, let ⟨z, hz⟩ := y.2; ⟨e.symm z, by simp [congr, ← hz]⟩⟩
      invFun := fun x ↦ ⟨e x.1, let ⟨z, hz⟩ := x.2; ⟨e z, by simp [congr, hz]⟩⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1) }

/-- On a finite type with decidable equality, `rank α` equals `(Finset.univ.image α.unop).card`. -/
theorem rank_eq_finset_card [Fintype X] [DecidableEq X] (α : EndRight X) :
    rank α = (Finset.univ.image α.unop).card := by
  let s : Finset X := Finset.univ.image (fun x ↦ α.unop x)
  have heq : im α ≃ s :=
    { toFun := fun y ↦ ⟨y.1, Finset.mem_image.mpr (let ⟨x, hx⟩ := y.2; ⟨x, Finset.mem_univ x, hx⟩)⟩
      invFun := fun y ↦ ⟨y.1, let ⟨x, _, hx⟩ := Finset.mem_image.mp y.2; ⟨x, hx⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [rank_def, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Every transformation on a finite type `X` has $\mathrm{rank}(\alpha) \le \lvert X \rvert$. -/
theorem rank_le_card [Fintype X] (α : EndRight X) : rank α ≤ Fintype.card X := by
  classical rw [rank_eq_finset_card]; exact Finset.card_image_le.trans (by simp)

/-- Every transformation $\alpha \in T_n$ satisfies $\mathrm{rank}(\alpha) \le n$. -/
theorem rank_fin_le {n : ℕ} (α : EndRight (Fin n)) : rank α ≤ n := by
  simpa using rank_le_card α

/-- The identity transformation on a finite type `X` has rank `Fintype.card X`. -/
@[simp] theorem rank_one [Fintype X] : rank (1 : EndRight X) = Fintype.card X := by
  simp [rank_def, Nat.card_eq_fintype_card]

/-- The identity transformation on `Fin n` has rank `n`. -/
theorem rank_one_fin (n : ℕ) : rank (1 : EndRight (Fin n)) = n := by simp

/-- An element $\alpha \in T_X$ is a unit if and only if its underlying map is bijective. -/
theorem isUnit_iff_bijective {α : EndRight X} : IsUnit α ↔ Function.Bijective α.unop :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨Function.HasLeftInverse.injective
      ⟨(↑u⁻¹ : EndRight X).unop, fun x ↦ congrArg (fun f : EndRight X ↦ f.unop x) u.val_inv⟩,
    Function.HasRightInverse.surjective
      ⟨(↑u⁻¹ : EndRight X).unop, fun x ↦ congrArg (fun f : EndRight X ↦ f.unop x) u.inv_val⟩⟩,
    fun h ↦ let e := Equiv.ofBijective α.unop h
      ⟨⟨α, _root_.Semigroup.EndRight.of X e.symm,
        _root_.Semigroup.EndRight.ext e.symm_apply_apply,
        _root_.Semigroup.EndRight.ext e.apply_symm_apply⟩, rfl⟩⟩

/-- On a finite type `X`, $\alpha \in T_X$ is a unit iff
$\mathrm{rank}(\alpha) = \lvert X \rvert$. -/
theorem isUnit_iff_rank_eq_card [Fintype X] {α : EndRight X} :
    IsUnit α ↔ rank α = Fintype.card X := by
  classical
  let f : X → X := fun x ↦ α.unop x
  refine isUnit_iff_bijective.trans ((Finite.surjective_iff_bijective (f := f)).symm.trans ?_)
  rw [rank_eq_finset_card]
  change Function.Surjective f ↔ (Finset.univ.image f).card = Fintype.card X
  refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
  · have huniv : Finset.univ.image f = Finset.univ :=
      Finset.ext fun y ↦ by simpa [Finset.mem_image] using h y
    rw [huniv, Finset.card_univ]
  · have huniv : Finset.univ.image f = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [h, Finset.card_univ])
    exact (Finset.mem_image.mp (huniv ▸ Finset.mem_univ y)).imp fun _ hx ↦ hx.2

/-- Restriction $c_\alpha = \alpha|_{\mathrm{im}(\alpha)} \in T_{\mathrm{im}(\alpha)}$ of
$\alpha \in T_X$ to its image. -/
@[expose] def imRestrict (α : EndRight X) : EndRight (im α) :=
  _root_.Semigroup.EndRight.of (im α) (fun y ↦ ⟨α.unop y.1, ⟨y.1, rfl⟩⟩)

lemma imRestrict_def (α : EndRight X) :
    imRestrict α = _root_.Semigroup.EndRight.of (im α) (fun y ↦ ⟨α.unop y.1, ⟨y.1, rfl⟩⟩) := rfl

@[simp, grind =] theorem coe_imRestrict_unop_apply (α : EndRight X) (y : im α) :
    ((imRestrict α).unop y : X) = α.unop y.1 := rfl

/-- Canonical bijection between $\mathrm{im}(\alpha|_{\mathrm{im}(\alpha)})$ and
$\mathrm{im}(\alpha^2)$ valid for arbitrary `X : Type*`. -/
@[expose] def imImRestrictEquivImSq (α : EndRight X) : im (imRestrict α) ≃ im (α ^ 2) where
  toFun w := ⟨w.1.1, let ⟨⟨_, ⟨x, rfl⟩⟩, hw⟩ := w.2
    ⟨x, by simpa [sq, _root_.Semigroup.EndRight.mul_apply] using congrArg Subtype.val hw⟩⟩
  invFun z := ⟨⟨z.1, im_pow_succ_subset α 1 (by simpa [sq] using z.2)⟩, let ⟨x, hx⟩ := z.2
    ⟨⟨α.unop x, ⟨x, rfl⟩⟩,
      Subtype.ext (by simpa [sq, _root_.Semigroup.EndRight.mul_apply] using hx)⟩⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

@[simp, grind =] theorem coe_imImRestrictEquivImSq_apply (α : EndRight X) (w : im (imRestrict α)) :
    (imImRestrictEquivImSq α w : X) = w.1.1 := rfl

@[simp, grind =] theorem coe_coe_imImRestrictEquivImSq_symm_apply (α : EndRight X)
    (z : im (α ^ 2)) :
    ((((imImRestrictEquivImSq α).symm z : im (imRestrict α)) : im α) : X) = z.1 := rfl

/-- For any set `X`, $\mathrm{rank}(\alpha|_{\mathrm{im}(\alpha)}) = \mathrm{rank}(\alpha^2)$. -/
@[simp] theorem rank_imRestrict (α : EndRight X) : rank (imRestrict α) = rank (α ^ 2) :=
  Nat.card_congr (imImRestrictEquivImSq α)

end ImageAndRank

/-! ### 2. Canonical Local-to-Variant Isomorphism and Finite Cardinality -/

section LocalToVariant

variable {X : Type*}

/-- Membership criterion for $\alpha T_X \alpha$: $\gamma \in \alpha T_X \alpha$ holds iff
$\mathrm{im}(\gamma) \subseteq \mathrm{im}(\alpha)$ and $\ker(\alpha) \subseteq \ker(\gamma)$. -/
theorem mem_localSubsemigroup_iff_im_subset_and_ker {α γ : EndRight X} :
    γ ∈ localSubsemigroup (EndRight X) α ↔
      im γ ⊆ im α ∧ ∀ x₁ x₂ : X, α.unop x₁ = α.unop x₂ → γ.unop x₁ = γ.unop x₂ := by
  classical
  rw [mem_localSubsemigroup_iff]
  refine ⟨fun ⟨β, hβ⟩ ↦ hβ ▸ ⟨im_mul_subset_right (α * β) α,
    fun _ _ h ↦ by simp only [_root_.Semigroup.EndRight.mul_apply, h]⟩, fun ⟨him, hker⟩ ↦ ?_⟩
  let β : X → X := fun z ↦
    if hz : z ∈ im α then Classical.choose (him ⟨Classical.choose hz, rfl⟩) else z
  refine ⟨_root_.Semigroup.EndRight.of X β, _root_.Semigroup.EndRight.ext fun x ↦ ?_⟩
  have hx : α.unop x ∈ im α := ⟨x, rfl⟩
  have hβ : β (α.unop x) = Classical.choose (him ⟨Classical.choose hx, rfl⟩) := by
    dsimp only [β]; split_ifs; rfl
  change α.unop (β (α.unop x)) = γ.unop x
  rw [hβ, Classical.choose_spec (him ⟨Classical.choose hx, rfl⟩)]
  exact hker _ _ (Classical.choose_spec hx)

/-- Canonical section-free semigroup isomorphism
$\alpha T_X \alpha \simeq_* T_{\mathrm{im}(\alpha)}^{\alpha|_{\mathrm{im}(\alpha)}}$ for any set
`X`, whose inverse maps $g \in T_{\mathrm{im}(\alpha)}^{\alpha|_{\mathrm{im}(\alpha)}}$ to
$x \mapsto g(\alpha(x))$. -/
@[expose] noncomputable def localSubsemigroupMulEquivVariantIm (α : EndRight X) :
    localSubsemigroup (EndRight X) α ≃* Variant (EndRight (im α)) (imRestrict α) where
  toFun γ := ⟨_root_.Semigroup.EndRight.of (im α) fun y ↦
    ⟨γ.1.unop (Classical.choose y.2),
      (mem_localSubsemigroup_iff_im_subset_and_ker.mp γ.2).1 ⟨Classical.choose y.2, rfl⟩⟩⟩
  invFun g := ⟨_root_.Semigroup.EndRight.of X (fun x ↦ (g.val.unop ⟨α.unop x, ⟨x, rfl⟩⟩).1),
    mem_localSubsemigroup_iff_im_subset_and_ker.mpr
      ⟨by rintro _ ⟨x, rfl⟩; exact (g.val.unop ⟨α.unop x, ⟨x, rfl⟩⟩).2,
       fun _ _ h ↦ congrArg (fun y : im α ↦ (g.val.unop y).1) (Subtype.ext h)⟩⟩
  left_inv γ := Subtype.ext <| _root_.Semigroup.EndRight.ext fun x ↦
    (mem_localSubsemigroup_iff_im_subset_and_ker.mp γ.2).2 _ _
      (Classical.choose_spec (⟨x, rfl⟩ : α.unop x ∈ im α))
  right_inv g := Variant.ext <| _root_.Semigroup.EndRight.ext fun y ↦ Subtype.ext <|
    congrArg (fun z : im α ↦ (g.val.unop z).1) (Subtype.ext (Classical.choose_spec y.2))
  map_mul' γ₁ γ₂ := Variant.ext <| _root_.Semigroup.EndRight.ext fun y ↦ Subtype.ext <| by
    let w : im α := ⟨α.unop (γ₁.1.unop (Classical.choose y.2)),
      ⟨γ₁.1.unop (Classical.choose y.2), rfl⟩⟩
    exact ((mem_localSubsemigroup_iff_im_subset_and_ker.mp γ₂.2).2 _ _
      (Classical.choose_spec w.2)).symm

@[simp, grind =] theorem coe_localSubsemigroupMulEquivVariantIm_symm_unop_apply (α : EndRight X)
    (g : Variant (EndRight (im α)) (imRestrict α)) (x : X) :
    (((localSubsemigroupMulEquivVariantIm α).symm g : EndRight X).unop : X → X) x =
      (g.val.unop ⟨α.unop x, ⟨x, rfl⟩⟩).1 := rfl

@[simp, grind =] theorem coe_val_localSubsemigroupMulEquivVariantIm_unop_apply (α : EndRight X)
    (γ : localSubsemigroup (EndRight X) α) (x : X) (hx : α.unop x ∈ im α) :
    (((localSubsemigroupMulEquivVariantIm α γ).val.unop ⟨α.unop x, hx⟩) : X) = γ.1.unop x :=
  (mem_localSubsemigroup_iff_im_subset_and_ker.mp γ.2).2 _ _ (Classical.choose_spec hx)

@[simp, grind =] theorem coe_val_localSubsemigroupMulEquivVariantIm_mkLocal_unop_apply
    (α β : EndRight X) (y : im α) :
    (((localSubsemigroupMulEquivVariantIm α (mkLocal α β)).val.unop y) : X) =
      α.unop (β.unop y.1) := by
  change (α * β * α).unop (Classical.choose y.2) = α.unop (β.unop y.1)
  simp only [_root_.Semigroup.EndRight.mul_apply, Classical.choose_spec y.2]

/-- On a finite type `X`, $\lvert \alpha T_X \alpha \rvert =
\mathrm{rank}(\alpha)^{\mathrm{rank}(\alpha)}$. -/
theorem natCard_localSubsemigroup [Finite X] (α : EndRight X) :
    Nat.card (localSubsemigroup (EndRight X) α) = rank α ^ rank α := by
  rw [Nat.card_congr (localSubsemigroupMulEquivVariantIm α).toEquiv, natCard_variant,
    natCard_endRight, rank_def]

/-- On a finite type `X`, if $\mathrm{rank}(\alpha) = m$, then $\lvert \alpha T_X \alpha \rvert =
\lvert T_m \rvert$. -/
theorem natCard_localSubsemigroup_eq_card_fin [Finite X] {m : ℕ} (α : EndRight X)
    (hm : rank α = m) :
    Nat.card (localSubsemigroup (EndRight X) α) = Fintype.card (EndRight (Fin m)) := by
  rw [natCard_localSubsemigroup, hm, card_endRight, Fintype.card_fin]

/-- On a finite type `X`, if $\mathrm{rank}(\alpha) = \lvert X \rvert$, then
$\alpha T_X \alpha = \top$. -/
theorem localSubsemigroup_eq_top_of_rank_eq_card [Fintype X] {α : EndRight X}
    (h : rank α = Fintype.card X) : localSubsemigroup (EndRight X) α = ⊤ :=
  PaperLib.IsUnit.localSubsemigroup_eq_top (isUnit_iff_rank_eq_card.mpr h)

/-- On a finite type `X`, if $\mathrm{rank}(\alpha) = r$, then $\alpha T_X \alpha \simeq_* T_r^c$
for some $c \in T_r$ with $\mathrm{rank}(c) = \mathrm{rank}(\alpha^2)$. -/
theorem exists_variant_mulEquiv_localSubsemigroup [Finite X] {r : ℕ} (α : EndRight X)
    (hr : rank α = r) :
    ∃ c : EndRight (Fin r), rank c = rank (α ^ 2) ∧
      Nonempty (localSubsemigroup (EndRight X) α ≃* Variant (EndRight (Fin r)) c) :=
  let e : im α ≃ Fin r := Finite.equivFinOfCardEq hr
  ⟨congr e (imRestrict α), by rw [rank_congr, rank_imRestrict],
    ⟨(localSubsemigroupMulEquivVariantIm α).trans
      (PaperLib.MulEquiv.variantCongr (congr e) (imRestrict α))⟩⟩

end LocalToVariant

end EndRight

/-! ### 3. Right-Zero Elements and the Dolinka–East Variant Isomorphism Theorem -/

/-- The set $\mathrm{RZ}(S) = \{r \in S \mid \forall s \in S,\; s \cdot r = r\}$ of right-zero
elements of a multiplicative magma `S`. -/
@[expose] def rightZeros (S : Type*) [Mul S] : Set S := {r : S | ∀ s : S, s * r = r}

lemma rightZeros_def (S : Type*) [Mul S] : rightZeros S = {r : S | ∀ s : S, s * r = r} := rfl

@[grind =] theorem mem_rightZeros_iff {S : Type*} [Mul S] {r : S} :
    r ∈ rightZeros S ↔ ∀ s : S, s * r = r := Iff.rfl

end Semigroup

/-- Any multiplicative equivalence $\varphi : S \simeq_* T$ restricts to a bijection between
`PaperLib.Semigroup.rightZeros S` and `PaperLib.Semigroup.rightZeros T`. -/
@[expose] def MulEquiv.rightZerosEquiv {S T : Type*} [Mul S] [Mul T] (φ : S ≃* T) :
    Semigroup.rightZeros S ≃ Semigroup.rightZeros T where
  toFun r := ⟨φ r.1, fun t ↦ by simpa [map_mul] using congrArg φ (r.2 (φ.symm t))⟩
  invFun r := ⟨φ.symm r.1, fun s ↦ φ.injective (by simpa [map_mul] using r.2 (φ s))⟩
  left_inv r := Subtype.ext (φ.symm_apply_apply r.1)
  right_inv r := Subtype.ext (φ.apply_symm_apply r.1)

@[simp, grind =] theorem MulEquiv.coe_rightZerosEquiv_apply {S T : Type*} [Mul S] [Mul T]
    (φ : S ≃* T) (r : Semigroup.rightZeros S) :
    (MulEquiv.rightZerosEquiv φ r : T) = φ r.1 := rfl

@[simp, grind =] theorem MulEquiv.coe_rightZerosEquiv_symm_apply {S T : Type*} [Mul S] [Mul T]
    (φ : S ≃* T) (r : Semigroup.rightZeros T) :
    ((MulEquiv.rightZerosEquiv φ).symm r : S) = φ.symm r.1 := rfl

namespace Semigroup.EndRight

section DolinkaEast

/-- Constant transformation $\mathrm{const}_x \in T_X$ sending every element to `x`. -/
@[expose] def constElem {X : Type*} (x : X) : EndRight X :=
  _root_.Semigroup.EndRight.of X (fun _ ↦ x)

lemma constElem_def {X : Type*} (x : X) :
    constElem x = _root_.Semigroup.EndRight.of X (fun _ ↦ x) := rfl

@[simp, grind =] theorem constElem_unop_apply {X : Type*} (x z : X) :
    (constElem x).unop z = x := rfl

/-- On a nonempty carrier `X`, `constElem` is injective. -/
theorem constElem_injective {X : Type*} [Nonempty X] :
    Function.Injective (constElem : X → EndRight X) :=
  fun _ _ h ↦ let ⟨x₀⟩ := ‹Nonempty X›; congrArg (fun f : EndRight X ↦ f.unop x₀) h

@[simp, grind =] theorem mul_constElem {X : Type*} (f : EndRight X) (x : X) :
    f * constElem x = constElem x := _root_.Semigroup.EndRight.ext fun _ ↦ rfl

@[simp, grind =] theorem constElem_mul {X : Type*} (x : X) (f : EndRight X) :
    constElem x * f = constElem (f.unop x) := _root_.Semigroup.EndRight.ext fun _ ↦ rfl

@[simp, grind =] theorem variant_mul_constElem {X : Type*} (c : EndRight X)
    (g : Variant (EndRight X) c) (x : X) :
    g * (⟨constElem x⟩ : Variant (EndRight X) c) = ⟨constElem x⟩ :=
  Variant.ext (_root_.Semigroup.EndRight.ext fun _ ↦ rfl)

@[simp, grind =] theorem variant_constElem_mul {X : Type*} (c : EndRight X) (x : X)
    (f : Variant (EndRight X) c) :
    (⟨constElem x⟩ : Variant (EndRight X) c) * f = ⟨constElem (f.val.unop (c.unop x))⟩ :=
  Variant.ext (_root_.Semigroup.EndRight.ext fun _ ↦ rfl)

/-- On a nonempty carrier `X`, `x ↦ ⟨constElem x⟩` into `Variant (EndRight X) c` is injective. -/
theorem variant_mk_constElem_injective {X : Type*} [Nonempty X] (c : EndRight X) :
    Function.Injective (fun x : X ↦ (⟨constElem x⟩ : Variant (EndRight X) c)) :=
  fun _ _ h ↦ constElem_injective (congrArg Variant.val h)

/-- When `X` is nonempty, $\mathrm{RZ}(T_X^c) = \{\mathrm{const}_x \mid x \in X\}$. -/
theorem rightZeros_variant_eq_range_constElem {X : Type*} [Nonempty X] (c : EndRight X) :
    rightZeros (Variant (EndRight X) c) =
      Set.range (fun x : X ↦ (⟨constElem x⟩ : Variant (EndRight X) c)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; ext r
  refine ⟨fun hr ↦ ⟨r.val.unop (c.unop x₀), by simpa using hr ⟨constElem x₀⟩⟩, ?_⟩
  rintro ⟨x, rfl⟩ s; exact variant_mul_constElem c s x

/-- Canonical bijection $X \simeq \mathrm{RZ}(T_X^c)$ sending $x \mapsto \mathrm{const}_x$. -/
@[expose] noncomputable def equivRightZerosVariant {X : Type*} [Nonempty X] (c : EndRight X) :
    X ≃ rightZeros (Variant (EndRight X) c) where
  toFun x := ⟨⟨constElem x⟩, fun s ↦ variant_mul_constElem c s x⟩
  invFun r := r.1.val.unop (c.unop (Classical.arbitrary X))
  left_inv _ := rfl
  right_inv r := Subtype.ext <| by
    simpa only [variant_constElem_mul] using r.2 ⟨constElem (Classical.arbitrary X)⟩

@[simp, grind =] theorem coe_equivRightZerosVariant_apply {X : Type*} [Nonempty X]
    (c : EndRight X) (x : X) :
    (equivRightZerosVariant c x : Variant (EndRight X) c) = ⟨constElem x⟩ := rfl

/-- Left multiplication by constant elements in $T_X^c$ detects $\ker(c)$. -/
theorem forall_variant_constElem_mul_eq_iff {X : Type*} (c : EndRight X) (x₁ x₂ : X) :
    (∀ h : Variant (EndRight X) c,
      (⟨constElem x₁⟩ : Variant (EndRight X) c) * h = ⟨constElem x₂⟩ * h) ↔
      c.unop x₁ = c.unop x₂ :=
  ⟨fun h ↦ congrArg (fun g : Variant (EndRight X) c ↦ g.val.unop x₁) (h ⟨1⟩),
    fun hc h ↦ by simp [hc]⟩

/-- Semigroup isomorphism $T_X^c \simeq_* T_Y^d$ induced by bijections $\sigma, \tau : X \simeq Y$
satisfying $\tau(c(x)) = d(\sigma(x))$ for all $x \in X$. -/
@[expose] def variantMulEquivOfIntertwine {X Y : Type*} {c : EndRight X} {d : EndRight Y}
    (σ τ : X ≃ Y) (h : ∀ x : X, τ (c.unop x) = d.unop (σ x)) :
    Variant (EndRight X) c ≃* Variant (EndRight Y) d where
  toFun f := ⟨_root_.Semigroup.EndRight.of Y (fun y ↦ σ (f.val.unop (τ.symm y)))⟩
  invFun g := ⟨_root_.Semigroup.EndRight.of X (fun x ↦ σ.symm (g.val.unop (τ x)))⟩
  left_inv f := Variant.ext (_root_.Semigroup.EndRight.ext fun x ↦ by simp)
  right_inv g := Variant.ext (_root_.Semigroup.EndRight.ext fun y ↦ by simp)
  map_mul' f₁ f₂ := Variant.ext <| _root_.Semigroup.EndRight.ext fun y ↦ by
    have hc : ∀ z : X, τ.symm (d.unop (σ z)) = c.unop z :=
      fun z ↦ τ.injective (by rw [τ.apply_symm_apply, h z])
    simp only [Variant.val_mul, _root_.Semigroup.EndRight.mul_apply,
      _root_.Semigroup.EndRight.of_unop, hc]

@[simp, grind =] theorem val_variantMulEquivOfIntertwine_unop_apply {X Y : Type*} {c : EndRight X}
    {d : EndRight Y} (σ τ : X ≃ Y) (h : ∀ x : X, τ (c.unop x) = d.unop (σ x))
    (f : Variant (EndRight X) c) (y : Y) :
    ((variantMulEquivOfIntertwine σ τ h f).val.unop : Y → Y) y = σ (f.val.unop (τ.symm y)) := rfl

@[simp, grind =] theorem val_variantMulEquivOfIntertwine_symm_unop_apply {X Y : Type*}
    {c : EndRight X} {d : EndRight Y} (σ τ : X ≃ Y) (h : ∀ x : X, τ (c.unop x) = d.unop (σ x))
    (g : Variant (EndRight Y) d) (x : X) :
    (((variantMulEquivOfIntertwine σ τ h).symm g).val.unop : X → X) x =
      σ.symm (g.val.unop (τ x)) := rfl

private theorem exists_intertwine_of_ker_iff {X Y : Type*} [Finite X] [Finite Y]
    {c : EndRight X} {d : EndRight Y} (σ : X ≃ Y)
    (hker : ∀ x₁ x₂ : X, c.unop x₁ = c.unop x₂ ↔ d.unop (σ x₁) = d.unop (σ x₂)) :
    ∃ τ : X ≃ Y, ∀ x : X, τ (c.unop x) = d.unop (σ x) := by
  cases nonempty_fintype X; cases nonempty_fintype Y; classical
  let τ₀ : im c ≃ im d :=
    { toFun := fun u ↦ ⟨d.unop (σ (Classical.choose u.2)), ⟨σ (Classical.choose u.2), rfl⟩⟩
      invFun := fun v ↦
        ⟨c.unop (σ.symm (Classical.choose v.2)), ⟨σ.symm (Classical.choose v.2), rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext <| by
        set x := Classical.choose u.2
        set y := Classical.choose (⟨σ x, rfl⟩ : d.unop (σ x) ∈ im d)
        have hy : d.unop (σ (σ.symm y)) = d.unop (σ x) := by
          rw [σ.apply_symm_apply]; exact Classical.choose_spec (⟨σ x, rfl⟩ : d.unop (σ x) ∈ im d)
        exact ((hker (σ.symm y) x).mpr hy).trans (Classical.choose_spec u.2)
      right_inv := fun v ↦ Subtype.ext <| by
        set y := Classical.choose v.2
        have hx := Classical.choose_spec (⟨σ.symm y, rfl⟩ : c.unop (σ.symm y) ∈ im c)
        exact ((hker _ (σ.symm y)).mp hx).trans
          (by rw [σ.apply_symm_apply, Classical.choose_spec v.2]) }
  have hc₁ := Fintype.card_congr (Equiv.sumCompl (· ∈ im c))
  have hc₂ := Fintype.card_congr (Equiv.sumCompl (· ∈ im d))
  rw [Fintype.card_sum] at hc₁ hc₂
  have := Fintype.card_congr σ; have := Fintype.card_congr τ₀
  have hcompl : Fintype.card ↑((im c)ᶜ : Set X) = Fintype.card ↑((im d)ᶜ : Set Y) := by
    change Fintype.card (im c) + Fintype.card ↑((im c)ᶜ : Set X) = Fintype.card X at hc₁
    change Fintype.card (im d) + Fintype.card ↑((im d)ᶜ : Set Y) = Fintype.card Y at hc₂; omega
  let τ₁ := Fintype.equivOfCardEq hcompl
  refine ⟨(Equiv.sumCompl (· ∈ im c)).symm.trans
    ((Equiv.sumCongr τ₀ τ₁).trans (Equiv.sumCompl (· ∈ im d))), fun x ↦ ?_⟩
  have hx : c.unop x ∈ im c := ⟨x, rfl⟩
  have hsum : (Equiv.sumCompl (· ∈ im c)).symm (c.unop x) = Sum.inl ⟨c.unop x, hx⟩ :=
    (Equiv.sumCompl (· ∈ im c)).injective (by simp)
  change Equiv.sumCompl (· ∈ im d)
    (Equiv.sumCongr τ₀ τ₁ ((Equiv.sumCompl (· ∈ im c)).symm (c.unop x))) = d.unop (σ x)
  rw [hsum]; exact (hker _ x).mp (Classical.choose_spec hx)

/-- **Dolinka–East Variant Isomorphism Theorem** (kernel-partition formulation). -/
theorem nonempty_variant_mulEquiv_iff_ker {X Y : Type*} [Finite X] [Finite Y]
    (heq : Nonempty (X ≃ Y)) {c : EndRight X} {d : EndRight Y} :
    Nonempty (Variant (EndRight X) c ≃* Variant (EndRight Y) d) ↔
      ∃ σ : X ≃ Y, ∀ x₁ x₂ : X, c.unop x₁ = c.unop x₂ ↔ d.unop (σ x₁) = d.unop (σ x₂) := by
  refine ⟨?_, fun ⟨σ, hker⟩ ↦ ?_⟩
  · rintro ⟨Φ⟩; obtain ⟨e₀⟩ := heq
    by_cases hX : Nonempty X
    · have hY : Nonempty Y := hX.map e₀
      let σ :=
        (equivRightZerosVariant c).trans
          ((PaperLib.MulEquiv.rightZerosEquiv Φ).trans (equivRightZerosVariant d).symm)
      have hΦ : ∀ x : X, Φ ⟨constElem x⟩ = ⟨constElem (σ x)⟩ := fun x ↦ by
        have hsub : PaperLib.MulEquiv.rightZerosEquiv Φ (equivRightZerosVariant c x) =
            equivRightZerosVariant d (σ x) := by simp [σ]
        simpa using congrArg Subtype.val hsub
      refine ⟨σ, fun x₁ x₂ ↦ ?_⟩
      rw [← forall_variant_constElem_mul_eq_iff c x₁ x₂,
        ← forall_variant_constElem_mul_eq_iff d (σ x₁) (σ x₂)]
      exact ⟨fun h g ↦ by
          simpa only [map_mul, hΦ, Φ.apply_symm_apply] using congrArg Φ (h (Φ.symm g)),
        fun h f ↦ Φ.injective (by simpa only [map_mul, hΦ] using h (Φ f))⟩
    · rw [not_nonempty_iff] at hX; exact ⟨e₀, fun x₁ ↦ (IsEmpty.false x₁).elim⟩
  · obtain ⟨τ, hτ⟩ := exists_intertwine_of_ker_iff σ hker
    exact ⟨variantMulEquivOfIntertwine σ τ hτ⟩

/-- **Dolinka–East Variant Isomorphism Theorem** (intertwining formulation). -/
theorem nonempty_variant_mulEquiv_iff {X Y : Type*} [Finite X] [Finite Y]
    (heq : Nonempty (X ≃ Y)) {c : EndRight X} {d : EndRight Y} :
    Nonempty (Variant (EndRight X) c ≃* Variant (EndRight Y) d) ↔
      ∃ σ τ : X ≃ Y, ∀ x : X, τ (c.unop x) = d.unop (σ x) := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, τ, hστ⟩ ↦ ⟨variantMulEquivOfIntertwine σ τ hστ⟩⟩
  obtain ⟨σ, hker⟩ := (nonempty_variant_mulEquiv_iff_ker heq).mp h
  obtain ⟨τ, hτ⟩ := exists_intertwine_of_ker_iff σ hker; exact ⟨σ, τ, hτ⟩

/-- Dolinka–East variant isomorphism theorem on `Fin m` (intertwining formulation). -/
theorem nonempty_variant_fin_mulEquiv_iff {m : ℕ} {c d : EndRight (Fin m)} :
    Nonempty (Variant (EndRight (Fin m)) c ≃* Variant (EndRight (Fin m)) d) ↔
      ∃ σ τ : Fin m ≃ Fin m, ∀ x : Fin m, τ (c.unop x) = d.unop (σ x) :=
  nonempty_variant_mulEquiv_iff ⟨Equiv.refl (Fin m)⟩

/-- Dolinka–East variant isomorphism theorem on `Fin m` (kernel-partition formulation). -/
theorem nonempty_variant_fin_mulEquiv_iff_ker {m : ℕ} {c d : EndRight (Fin m)} :
    Nonempty (Variant (EndRight (Fin m)) c ≃* Variant (EndRight (Fin m)) d) ↔
      ∃ σ : Fin m ≃ Fin m, ∀ x₁ x₂ : Fin m,
        c.unop x₁ = c.unop x₂ ↔ d.unop (σ x₁) = d.unop (σ x₂) :=
  nonempty_variant_mulEquiv_iff_ker ⟨Equiv.refl (Fin m)⟩

private lemma eq_of_pow_self_eq_pow_self {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a ^ a = b ^ b) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd h (ne_of_lt ((Nat.pow_le_pow_right ha (le_of_lt hab)).trans_lt
      (Nat.pow_lt_pow_left hab (by omega))))
  · rfl
  · exact absurd h.symm (ne_of_lt ((Nat.pow_le_pow_right hb (le_of_lt hba)).trans_lt
      (Nat.pow_lt_pow_left hba (by omega))))

/-- Zero-hypothesis isomorphism classification of local subsemigroups $\alpha T_n \alpha$ and
$\beta T_n \beta$ on `Fin n`. -/
theorem nonempty_localSubsemigroup_fin_mulEquiv_iff {n : ℕ} {α β : EndRight (Fin n)} :
    Nonempty (localSubsemigroup (EndRight (Fin n)) α ≃* localSubsemigroup (EndRight (Fin n)) β) ↔
      ∃ σ : im α ≃ im β, ∀ x y : im α,
        (imRestrict α).unop x = (imRestrict α).unop y ↔
          (imRestrict β).unop (σ x) = (imRestrict β).unop (σ y) := by
  refine ⟨?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · rintro ⟨φ⟩
    have hpow : rank α ^ rank α = rank β ^ rank β := by
      rw [← natCard_localSubsemigroup α, ← natCard_localSubsemigroup β]
      exact Nat.card_congr φ.toEquiv
    have hrank : rank α = rank β := by
      cases n with
      | zero => have := rank_fin_le α; have := rank_fin_le β; omega
      | succ _ =>
        have : Nonempty (im α) := ⟨⟨α.unop 0, ⟨0, rfl⟩⟩⟩
        have : Nonempty (im β) := ⟨⟨β.unop 0, ⟨0, rfl⟩⟩⟩
        exact eq_of_pow_self_eq_pow_self Nat.card_pos Nat.card_pos hpow
    have heq : Nonempty (im α ≃ im β) :=
      ⟨(Finite.equivFinOfCardEq (rfl : Nat.card (im α) = rank α)).trans
        (Finite.equivFinOfCardEq hrank.symm).symm⟩
    exact (nonempty_variant_mulEquiv_iff_ker heq).mp
      ⟨(localSubsemigroupMulEquivVariantIm α).symm.trans
        (φ.trans (localSubsemigroupMulEquivVariantIm β))⟩
  · obtain ⟨ψ⟩ := (nonempty_variant_mulEquiv_iff_ker ⟨σ⟩).mpr ⟨σ, hσ⟩
    exact ⟨(localSubsemigroupMulEquivVariantIm α).trans
      (ψ.trans (localSubsemigroupMulEquivVariantIm β).symm)⟩

end DolinkaEast

/-! ### 4. Stable Image and Stabiliser Index -/

section StableImageGeneral

variable {X : Type*}

/-- The stable image $\mathrm{sim}(\alpha) = \bigcap_{n \in \mathbb{N}} \mathrm{im}(\alpha^n)$. -/
@[expose] def stableImage (α : EndRight X) : Set X := ⋂ n : ℕ, im (α ^ n)

lemma stableImage_def (α : EndRight X) : stableImage α = ⋂ n : ℕ, im (α ^ n) := rfl

@[grind =] theorem mem_stableImage_iff {α : EndRight X} {y : X} :
    y ∈ stableImage α ↔ ∀ n : ℕ, y ∈ im (α ^ n) := Set.mem_iInter

/-- Restriction of $\alpha \in T_X$ to its stable image $\mathrm{sim}(\alpha)$. -/
@[expose] def stableImageRestrict (α : EndRight X) (y : stableImage α) : stableImage α :=
  ⟨α.unop y.1, mem_stableImage_iff.mpr fun
    | 0 => by simp [im_one]
    | m + 1 => by rw [im_pow_succ]; exact ⟨y.1, mem_stableImage_iff.mp y.2 m, rfl⟩⟩

@[simp, grind =] theorem coe_stableImageRestrict_apply (α : EndRight X) (y : stableImage α) :
    (stableImageRestrict α y : X) = α.unop y.1 := rfl

private lemma im_pow_add_eq_of_im_pow_eq_succ {α : EndRight X} {k : ℕ}
    (h : im (α ^ k) = im (α ^ (k + 1))) : ∀ j : ℕ, im (α ^ (k + j)) = im (α ^ k)
  | 0 => rfl
  | j + 1 => by rw [← add_assoc, im_pow_succ, im_pow_add_eq_of_im_pow_eq_succ h j,
      ← im_pow_succ, ← h]

private lemma im_pow_eq_of_le_of_im_pow_eq_succ {α : EndRight X} {k m : ℕ}
    (h : im (α ^ k) = im (α ^ (k + 1))) (hkm : k ≤ m) : im (α ^ m) = im (α ^ k) :=
  let ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkm
  hj ▸ im_pow_add_eq_of_im_pow_eq_succ h j

end StableImageGeneral

section StabiliserFinite

variable {X : Type*} [Finite X]

private lemma natCard_subset_le {s t : Set X} (h : s ⊆ t) : Nat.card s ≤ Nat.card t := by
  cases nonempty_fintype X; classical
  simpa only [Nat.card_eq_fintype_card, Set.toFinset_card] using
    Finset.card_le_card (Set.toFinset_subset_toFinset.mpr h)

private lemma natCard_ssubset_lt {s t : Set X} (h : s ⊂ t) : Nat.card s < Nat.card t := by
  cases nonempty_fintype X; classical
  simpa only [Nat.card_eq_fintype_card, Set.toFinset_card] using
    Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr h)

private lemma eq_of_subset_of_natCard_le {s t : Set X} (h : s ⊆ t)
    (hc : Nat.card t ≤ Nat.card s) : s = t := by
  by_contra hne; exact absurd (natCard_ssubset_lt (lt_of_le_of_ne h hne)) (not_lt.mpr hc)

private lemma rank_pow_add_le_natCard_of_forall_lt_ne (α : EndRight X) :
    ∀ r : ℕ, (∀ k < r, im (α ^ k) ≠ im (α ^ (k + 1))) → rank (α ^ r) + r ≤ Nat.card X
  | 0, _ => by cases nonempty_fintype X; simp [Nat.card_eq_fintype_card]
  | r + 1, hne => by
    have := rank_pow_add_le_natCard_of_forall_lt_ne α r fun k hk ↦ hne k (Nat.lt_succ_of_lt hk)
    have := natCard_ssubset_lt
      (lt_of_le_of_ne (im_pow_succ_subset α r) (hne r (Nat.lt_succ_self r)).symm)
    change rank (α ^ (r + 1)) < rank (α ^ r) at this; omega

/-- On any finite set `X`, $\mathrm{im}(\alpha^s) = \mathrm{im}(\alpha^{s+1})$ holds for some
$s \in \mathbb{N}$. -/
theorem exists_im_pow_eq_succ (α : EndRight X) : ∃ s : ℕ, im (α ^ s) = im (α ^ (s + 1)) := by
  by_contra! hne
  have := rank_pow_add_le_natCard_of_forall_lt_ne α (Nat.card X + 1) fun k _ ↦ hne k; omega

/-- The stabiliser index $s(\alpha) = \min\{s \in \mathbb{N} \mid \mathrm{im}(\alpha^s) =
\mathrm{im}(\alpha^{s+1})\}$ on a finite set `X`. -/
@[expose] noncomputable def stabiliser (α : EndRight X) : ℕ :=
  @Nat.find (fun s ↦ im (α ^ s) = im (α ^ (s + 1))) (Classical.decPred _)
    (exists_im_pow_eq_succ α)

lemma stabiliser_def (α : EndRight X) :
    stabiliser α = @Nat.find (fun s ↦ im (α ^ s) = im (α ^ (s + 1))) (Classical.decPred _)
      (exists_im_pow_eq_succ α) := rfl

/-- At $s = s(\alpha)$, $\mathrm{im}(\alpha^s) = \mathrm{im}(\alpha^{s+1})$. -/
theorem im_pow_stabiliser_eq_succ (α : EndRight X) :
    im (α ^ stabiliser α) = im (α ^ (stabiliser α + 1)) :=
  @Nat.find_spec (fun s ↦ im (α ^ s) = im (α ^ (s + 1))) (Classical.decPred _)
    (exists_im_pow_eq_succ α)

/-- Upper-bound criterion:
$s(\alpha) \le k \iff \mathrm{im}(\alpha^k) = \mathrm{im}(\alpha^{k+1})$. -/
theorem stabiliser_le_iff {α : EndRight X} {k : ℕ} :
    stabiliser α ≤ k ↔ im (α ^ k) = im (α ^ (k + 1)) :=
  ⟨fun hk ↦ (im_pow_eq_of_le_of_im_pow_eq_succ (im_pow_stabiliser_eq_succ α) hk).trans
      (im_pow_eq_of_le_of_im_pow_eq_succ (im_pow_stabiliser_eq_succ α)
        (Nat.le_succ_of_le hk)).symm,
    fun h ↦ @Nat.find_min' (fun s ↦ im (α ^ s) = im (α ^ (s + 1))) (Classical.decPred _)
      (exists_im_pow_eq_succ α) k h⟩

/-- For all $k \ge s(\alpha)$, $\mathrm{im}(\alpha^k) = \mathrm{im}(\alpha^{s(\alpha)})$. -/
theorem im_pow_eq_of_stabiliser_le {α : EndRight X} {k : ℕ} (hk : stabiliser α ≤ k) :
    im (α ^ k) = im (α ^ stabiliser α) :=
  im_pow_eq_of_le_of_im_pow_eq_succ (im_pow_stabiliser_eq_succ α) hk

/-- On a finite set `X`, $\mathrm{sim}(\alpha) = \mathrm{im}(\alpha^{s(\alpha)})$. -/
theorem stableImage_eq_im_pow_stabiliser (α : EndRight X) :
    stableImage α = im (α ^ stabiliser α) := by
  refine Set.Subset.antisymm (Set.iInter_subset _ (stabiliser α)) fun y hy ↦ ?_
  rw [mem_stableImage_iff]; intro n
  exact (le_or_gt (stabiliser α) n).elim
    (fun hle ↦ (im_pow_eq_of_stabiliser_le hle).symm ▸ hy)
    (fun hlt ↦ antitone_im_pow α (le_of_lt hlt) hy)

/-- On a finite set `X`, $\alpha$ restricts to a bijection of $\mathrm{sim}(\alpha)$ onto itself. -/
theorem bijective_stableImageRestrict (α : EndRight X) :
    Function.Bijective (stableImageRestrict α) := by
  refine Finite.surjective_iff_bijective.mp fun z ↦ ?_
  have hz : z.1 ∈ im (α ^ (stabiliser α + 1)) := by
    rw [← im_pow_stabiliser_eq_succ α, ← stableImage_eq_im_pow_stabiliser α]; exact z.2
  rw [im_pow_succ] at hz; obtain ⟨y, hy, hyz⟩ := hz
  exact ⟨⟨y, (stableImage_eq_im_pow_stabiliser α).symm ▸ hy⟩, Subtype.ext hyz⟩

/-- One has $s(\alpha) = 0$ if and only if $\alpha$ is bijective on the finite set `X`. -/
theorem stabiliser_eq_zero_iff {α : EndRight X} : stabiliser α = 0 ↔ Function.Bijective α.unop := by
  rw [← Nat.le_zero, stabiliser_le_iff, pow_zero, zero_add, pow_one, im_one]
  refine Iff.trans ?_ (Finite.surjective_iff_bijective (f := fun x ↦ α.unop x))
  refine ⟨fun h y ↦ ?_, fun h ↦ Set.ext fun y ↦ ⟨fun _ ↦ h y, fun _ ↦ trivial⟩⟩
  have hy : y ∈ im α := h ▸ Set.mem_univ y; exact hy

/-- One has $s(\alpha) \le 1$ if and only if $\mathrm{im}(\alpha) = \mathrm{im}(\alpha^2)$. -/
theorem stabiliser_le_one_iff {α : EndRight X} : stabiliser α ≤ 1 ↔ im α = im (α ^ 2) := by
  rw [stabiliser_le_iff, pow_one]

private lemma stabiliser_le_one_iff_rank_sq_eq {α : EndRight X} :
    stabiliser α ≤ 1 ↔ rank (α ^ 2) = rank α := by
  rw [stabiliser_le_one_iff]
  exact ⟨fun h ↦ by rw [rank_def, rank_def, h], fun h ↦
    (eq_of_subset_of_natCard_le
      (by simpa [sq] using im_pow_succ_subset α 1) (le_of_eq h.symm)).symm⟩

/-- One has $s(\alpha) = 1$ iff $\alpha$ is not bijective and
$\mathrm{im}(\alpha) = \mathrm{im}(\alpha^2)$. -/
theorem stabiliser_eq_one_iff {α : EndRight X} :
    stabiliser α = 1 ↔ ¬ Function.Bijective α.unop ∧ im α = im (α ^ 2) := by
  rw [show (stabiliser α = 1 ↔ stabiliser α ≠ 0 ∧ stabiliser α ≤ 1) by omega,
    ne_eq, stabiliser_eq_zero_iff, stabiliser_le_one_iff]

private lemma rank_sq_lt_rank_of_two_le_stabiliser {α : EndRight X} (hs : 2 ≤ stabiliser α) :
    rank (α ^ 2) < rank α :=
  lt_of_le_of_ne (natCard_subset_le (by simpa [sq] using im_pow_succ_subset α 1))
    fun heq ↦ by have := stabiliser_le_one_iff_rank_sq_eq.mpr heq; omega

/-- When $s(\alpha) \ge 2$ on a finite set `X`, $\mathrm{rank}(\alpha^2) < \mathrm{rank}(\alpha)$
and $\alpha T_X \alpha$ has no two-sided identity element. -/
theorem not_exists_isUnit_or_id_of_two_le_stabiliser {α : EndRight X} (hs : 2 ≤ stabiliser α) :
    rank (α ^ 2) < rank α ∧
      ¬ ∃ e : localSubsemigroup (EndRight X) α,
        ∀ x : localSubsemigroup (EndRight X) α, e * x = x ∧ x * e = x := by
  have hlt := rank_sq_lt_rank_of_two_le_stabiliser hs
  refine ⟨hlt, fun ⟨e, he⟩ ↦ ?_⟩
  let φ := localSubsemigroupMulEquivVariantIm α
  have hright : (⟨1⟩ : Variant (EndRight (im α)) (imRestrict α)) * φ e = ⟨1⟩ :=
    φ.symm.injective (by simpa [map_mul] using (he (φ.symm ⟨1⟩)).2)
  have hinj : Function.Injective (imRestrict α).unop :=
    Function.HasLeftInverse.injective ⟨(φ e).val.unop, fun y ↦
      congrArg (fun g : Variant (EndRight (im α)) (imRestrict α) ↦ g.val.unop y) hright⟩
  have him_univ : im (imRestrict α) = Set.univ :=
    Set.range_eq_univ.mpr (Finite.injective_iff_bijective.mp hinj).2
  have : rank (α ^ 2) = rank α := by
    rw [← rank_imRestrict, rank_def, him_univ, Nat.card_univ, rank_def]
  omega

/-- When $s(\alpha) \ge 2$, $\alpha T_X \alpha$ is not isomorphic to any $T_m$. -/
theorem not_nonempty_localSubsemigroup_mulEquiv_endRight_of_two_le_stabiliser {α : EndRight X}
    {m : ℕ} (hs : 2 ≤ stabiliser α) :
    ¬ Nonempty (localSubsemigroup (EndRight X) α ≃* EndRight (Fin m)) :=
  fun ⟨φ⟩ ↦ (not_exists_isUnit_or_id_of_two_le_stabiliser hs).2
    ⟨φ.symm 1, fun _ ↦ ⟨φ.injective (by simp [map_mul]), φ.injective (by simp [map_mul])⟩⟩

/-- If $\mathrm{rank}(\alpha) = m$ and $s(\alpha) \le 1$, then $\alpha T_X \alpha \simeq_* T_m$. -/
theorem nonempty_localSubsemigroup_mulEquiv_of_stabiliser_le_one {m : ℕ} (α : EndRight X)
    (hm : rank α = m) (hs : stabiliser α ≤ 1) :
    Nonempty (localSubsemigroup (EndRight X) α ≃* EndRight (Fin m)) := by
  obtain ⟨c, hc_rank, ⟨φ⟩⟩ := exists_variant_mulEquiv_localSubsemigroup α hm
  have hc_unit : IsUnit c := by
    rw [isUnit_iff_rank_eq_card, Fintype.card_fin, hc_rank,
      stabiliser_le_one_iff_rank_sq_eq.mp hs, hm]
  obtain ⟨ψ⟩ := PaperLib.IsUnit.nonempty_variant_mulEquiv hc_unit
  exact ⟨φ.trans ψ⟩

end StabiliserFinite

section StabiliserFintype

/-- On a `Fintype` carrier `X`, $s(\alpha) \le \lvert X \rvert$. -/
theorem stabiliser_le_card {X : Type*} [Fintype X] (α : EndRight X) :
    stabiliser α ≤ Fintype.card X := by
  have hle := rank_pow_add_le_natCard_of_forall_lt_ne α (stabiliser α) fun k hk ↦
    @Nat.find_min (fun s ↦ im (α ^ s) = im (α ^ (s + 1))) (Classical.decPred _)
      (exists_im_pow_eq_succ α) k hk
  rw [Nat.card_eq_fintype_card] at hle; omega

/-- On a `Fintype` carrier `X`, $s(\alpha) = 0 \iff \mathrm{rank}(\alpha) = \lvert X \rvert$. -/
theorem stabiliser_eq_zero_iff_rank_eq_card {X : Type*} [Fintype X] {α : EndRight X} :
    stabiliser α = 0 ↔ rank α = Fintype.card X := by
  rw [stabiliser_eq_zero_iff, ← isUnit_iff_bijective, isUnit_iff_rank_eq_card]

/-- At rank $m \le 2$, any $\alpha, \beta \in T_n$ of equal rank with $s(\alpha), s(\beta) \ge 2$
satisfy $\alpha T_n \alpha \simeq_* \beta T_n \beta$. -/
theorem nonempty_localSubsemigroup_fin_mulEquiv_of_rank_le_two {n : ℕ} {α β : EndRight (Fin n)}
    (hαβ : rank α = rank β) (hm : rank α ≤ 2) (hα : 2 ≤ stabiliser α) (hβ : 2 ≤ stabiliser β) :
    Nonempty (localSubsemigroup (EndRight (Fin n)) α ≃*
        localSubsemigroup (EndRight (Fin n)) β) := by
  have := rank_sq_lt_rank_of_two_le_stabiliser hα
  have := rank_sq_lt_rank_of_two_le_stabiliser hβ
  have : Subsingleton (im (imRestrict α)) := by
    rw [← Finite.card_le_one_iff_subsingleton, ← rank_def, rank_imRestrict]; omega
  have : Subsingleton (im (imRestrict β)) := by
    rw [← Finite.card_le_one_iff_subsingleton, ← rank_def, rank_imRestrict]; omega
  let σ : im α ≃ im β :=
    (Finite.equivFinOfCardEq (rfl : Nat.card (im α) = rank α)).trans
      (Finite.equivFinOfCardEq hαβ.symm).symm
  refine nonempty_localSubsemigroup_fin_mulEquiv_iff.mpr ⟨σ, fun x y ↦ ?_⟩
  exact ⟨fun _ ↦ congrArg Subtype.val
      (Subsingleton.elim (⟨_, ⟨σ x, rfl⟩⟩ : im (imRestrict β)) ⟨_, ⟨σ y, rfl⟩⟩),
    fun _ ↦ congrArg Subtype.val
      (Subsingleton.elim (⟨_, ⟨x, rfl⟩⟩ : im (imRestrict α)) ⟨_, ⟨y, rfl⟩⟩)⟩

end StabiliserFintype

/-! ### 5. Concrete `[Nontrivial]` Benchmark and Sharpness Witnesses -/

section SharpnessWitnesses

/-- First benchmark transformation $(0, 0, 0, 1, 2) \in T_5$ of rank $3$ and stabiliser $2$. -/
@[expose] def finFiveLocalLeft : EndRight (Fin 5) :=
  _root_.Semigroup.EndRight.of (Fin 5) ![0, 0, 0, 1, 2]

lemma finFiveLocalLeft_def :
    finFiveLocalLeft = _root_.Semigroup.EndRight.of (Fin 5) ![0, 0, 0, 1, 2] := rfl

/-- Second benchmark transformation $(0, 0, 1, 2, 2) \in T_5$ of rank $3$ and stabiliser $3$. -/
@[expose] def finFiveLocalRight : EndRight (Fin 5) :=
  _root_.Semigroup.EndRight.of (Fin 5) ![0, 0, 1, 2, 2]

lemma finFiveLocalRight_def :
    finFiveLocalRight = _root_.Semigroup.EndRight.of (Fin 5) ![0, 0, 1, 2, 2] := rfl

@[simp] theorem rank_finFiveLocalLeft : rank finFiveLocalLeft = 3 := by
  rw [rank_eq_finset_card, finFiveLocalLeft_def, _root_.Semigroup.EndRight.of_unop]; decide

@[simp] theorem rank_finFiveLocalRight : rank finFiveLocalRight = 3 := by
  rw [rank_eq_finset_card, finFiveLocalRight_def, _root_.Semigroup.EndRight.of_unop]; decide

@[simp] theorem stabiliser_finFiveLocalLeft : stabiliser finFiveLocalLeft = 2 := by
  have hle : stabiliser finFiveLocalLeft ≤ 2 := by
    rw [stabiliser_le_iff]; refine Set.Subset.antisymm ?_ (im_pow_succ_subset _ 2)
    rintro _ ⟨x, rfl⟩; exact ⟨0, by fin_cases x <;> rfl⟩
  have hgt : ¬ stabiliser finFiveLocalLeft ≤ 1 := by
    rw [stabiliser_le_one_iff]; intro heq
    have hmem : (1 : Fin 5) ∈ im finFiveLocalLeft := ⟨3, rfl⟩
    rw [heq] at hmem; rcases hmem with ⟨x, hx⟩; fin_cases x <;> exact absurd hx (by decide)
  omega

@[simp] theorem stabiliser_finFiveLocalRight : stabiliser finFiveLocalRight = 3 := by
  have hle : stabiliser finFiveLocalRight ≤ 3 := by
    rw [stabiliser_le_iff]; refine Set.Subset.antisymm ?_ (im_pow_succ_subset _ 3)
    rintro _ ⟨x, rfl⟩; exact ⟨0, by fin_cases x <;> rfl⟩
  have hgt : ¬ stabiliser finFiveLocalRight ≤ 2 := by
    rw [stabiliser_le_iff]; intro heq
    have hmem : (1 : Fin 5) ∈ im (finFiveLocalRight ^ 2) := ⟨3, rfl⟩
    rw [heq] at hmem; rcases hmem with ⟨x, hx⟩; fin_cases x <;> exact absurd hx (by decide)
  omega

/-- On `Fin 5`, `finFiveLocalLeft` and `finFiveLocalRight` both have rank $3$ and stabilisers $2$
and $3$, yet their local subsemigroups are non-isomorphic. -/
theorem not_nonempty_localSubsemigroup_finFiveLocal_mulEquiv :
    ¬ Nonempty (localSubsemigroup (EndRight (Fin 5)) finFiveLocalLeft ≃*
        localSubsemigroup (EndRight (Fin 5)) finFiveLocalRight) := by
  rw [nonempty_localSubsemigroup_fin_mulEquiv_iff]; rintro ⟨σ, hσ⟩
  let u₀ : im finFiveLocalRight := ⟨0, ⟨0, rfl⟩⟩
  let u₂ : im finFiveLocalRight := ⟨2, ⟨3, rfl⟩⟩
  have hconst : ∀ z : im finFiveLocalLeft,
      (imRestrict finFiveLocalLeft).unop z = ⟨0, ⟨0, rfl⟩⟩ := by
    rintro ⟨_, x, rfl⟩; apply Subtype.ext; fin_cases x <;> rfl
  have heq_right :
      (imRestrict finFiveLocalRight).unop u₀ = (imRestrict finFiveLocalRight).unop u₂ := by
    simpa using (hσ (σ.symm u₀) (σ.symm u₂)).mp ((hconst _).trans (hconst _).symm)
  exact absurd (congrArg Subtype.val heq_right : (0 : Fin 5) = 1) (by decide)

/-- Existence witness on `Fin 5` of rank-$3$ transformations with stabilisers $2$ and $3$ and
non-isomorphic local subsemigroups. -/
theorem exists_fin_five_rank_three_not_nonempty_localSubsemigroup_mulEquiv :
    ∃ α β : EndRight (Fin 5),
      rank α = 3 ∧ rank β = 3 ∧ stabiliser α = 2 ∧ stabiliser β = 3 ∧
      ¬ Nonempty (localSubsemigroup (EndRight (Fin 5)) α ≃*
          localSubsemigroup (EndRight (Fin 5)) β) :=
  ⟨finFiveLocalLeft, finFiveLocalRight, rank_finFiveLocalLeft, rank_finFiveLocalRight,
    stabiliser_finFiveLocalLeft, stabiliser_finFiveLocalRight,
    not_nonempty_localSubsemigroup_finFiveLocal_mulEquiv⟩

/-- First sandwich witness $(0, 0, 0, 1) \in T_4$ of rank $2$ (kernel block sizes $\{3, 1\}$). -/
@[expose] def finFourSandwichLeft : EndRight (Fin 4) :=
  _root_.Semigroup.EndRight.of (Fin 4) ![0, 0, 0, 1]

lemma finFourSandwichLeft_def :
    finFourSandwichLeft = _root_.Semigroup.EndRight.of (Fin 4) ![0, 0, 0, 1] := rfl

/-- Second sandwich witness $(0, 0, 1, 1) \in T_4$ of rank $2$ (kernel block sizes $\{2, 2\}$). -/
@[expose] def finFourSandwichRight : EndRight (Fin 4) :=
  _root_.Semigroup.EndRight.of (Fin 4) ![0, 0, 1, 1]

lemma finFourSandwichRight_def :
    finFourSandwichRight = _root_.Semigroup.EndRight.of (Fin 4) ![0, 0, 1, 1] := rfl

@[simp] theorem rank_finFourSandwichLeft : rank finFourSandwichLeft = 2 := by
  rw [rank_eq_finset_card, finFourSandwichLeft_def, _root_.Semigroup.EndRight.of_unop]; decide

@[simp] theorem rank_finFourSandwichRight : rank finFourSandwichRight = 2 := by
  rw [rank_eq_finset_card, finFourSandwichRight_def, _root_.Semigroup.EndRight.of_unop]; decide

/-- Equal rank of sandwich elements does not suffice for variant isomorphism on $T_4$:
`finFourSandwichLeft` and `finFourSandwichRight` both have rank $2$, yet $T_4^{c_1} \not\simeq_*
T_4^{c_2}$. -/
theorem not_nonempty_variant_finFourSandwich_mulEquiv :
    ¬ Nonempty (Variant (EndRight (Fin 4)) finFourSandwichLeft ≃*
        Variant (EndRight (Fin 4)) finFourSandwichRight) := by
  rw [nonempty_variant_fin_mulEquiv_iff_ker]; rintro ⟨σ, hσ⟩
  let f₂ : Fin 4 → Fin 4 := ![0, 0, 1, 1]
  let S : Finset (Fin 4) := ({0, 1, 2} : Finset (Fin 4)).image σ
  have hS_card : S.card = 3 := by rw [Finset.card_image_of_injective _ σ.injective]; decide
  have hS_sub : S ⊆ Finset.univ.filter (fun y : Fin 4 ↦ f₂ y = f₂ (σ 0)) := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hσ x 0).mp ?_⟩
    fin_cases x <;> simp_all [finFourSandwichLeft_def]
  have hfib_le : ∀ w : Fin 4, (Finset.univ.filter (fun y : Fin 4 ↦ f₂ y = w)).card ≤ 2 :=
    fun w ↦ by fin_cases w <;> decide
  have := (Finset.card_le_card hS_sub).trans (hfib_le (f₂ (σ 0))); omega

/-- Existence witness on `Fin 4` of rank-$2$ sandwich elements with non-isomorphic variants. -/
theorem exists_fin_four_rank_two_not_nonempty_variant_mulEquiv :
    ∃ c₁ c₂ : EndRight (Fin 4),
      rank c₁ = 2 ∧ rank c₂ = 2 ∧
      ¬ Nonempty (Variant (EndRight (Fin 4)) c₁ ≃* Variant (EndRight (Fin 4)) c₂) :=
  ⟨finFourSandwichLeft, finFourSandwichRight, rank_finFourSandwichLeft, rank_finFourSandwichRight,
    not_nonempty_variant_finFourSandwich_mulEquiv⟩

end SharpnessWitnesses

end Semigroup.EndRight

end PaperLib
