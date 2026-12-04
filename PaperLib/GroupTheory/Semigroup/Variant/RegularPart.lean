module

public import PaperLib.GroupTheory.Semigroup.FiniteStructure
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.RegularSubsemigroup
public import PaperLib.GroupTheory.Semigroup.Variant.Basic
public import PaperLib.GroupTheory.Semigroup.Variant.Transformation
import PaperLib.GroupTheory.Semigroup.TransformationGreen

/-!
# Regular Elements and Hat Relations in Variants of Full Transformation Semigroups

This module develops the structure theory of the maximum regular subsemigroup
$P = \mathrm{Reg}(T_X^a)$ of Hickey's sandwich variant $T_X^a$ of the full right transformation
monoid $T_X = \mathrm{End}(X)^{\mathrm{op}}$ (`Semigroup.EndRight X`) with diagram-order
multiplication $(\alpha \cdot \beta)(x) = \beta(\alpha(x))$.

## Main declarations

- `PaperLib.Semigroup.IsRectangularGroup`, `PaperLib.Semigroup.isRectangularGroup_prod`,
  `PaperLib.Semigroup.isRectangularGroup_iff_leftZero_prod_group_prod_rightZero`: rectangular
  groups as direct products of rectangular bands and groups.
- `PaperLib.Semigroup.EndRight.ofPerm`, `PaperLib.Semigroup.EndRight.permUnit`,
  `PaperLib.Semigroup.EndRight.ofPermMulEquiv`,
  `PaperLib.Semigroup.EndRight.variantPermRightMulEquiv`,
  `PaperLib.Semigroup.EndRight.exists_perm_isIdempotentElem_mul`: permutation units in
  `EndRight X`, right-permutation variant isomorphism $T_X^a \simeq_* T_X^{a p}$, and finite
  reduction of any sandwich element $a$ to an idempotent $a p$ of the same kernel and rank.
- `PaperLib.Semigroup.EndRight.mem_regularSet_variant_iff_image_and_injOn`,
  `PaperLib.Semigroup.EndRight.mem_regularSet_variant_iff_rank`,
  `PaperLib.Semigroup.EndRight.regVariant`, `PaperLib.Semigroup.EndRight.isRegular_regVariant`,
  `PaperLib.Semigroup.EndRight.rank_le_of_mem_regVariant`: image/injectivity and rank
  characterizations of $\mathrm{Reg}(T_X^a)$ and proof that `regVariant X a` is the largest regular
  subsemigroup of `Variant (EndRight X) a`.
- `PaperLib.Semigroup.EndRight.localMonoidP`,
  `PaperLib.Semigroup.EndRight.localMonoidPMulEquivEndRightIm`,
  `PaperLib.Semigroup.EndRight.localMonoidPMulEquivFin`,
  `PaperLib.Semigroup.EndRight.retractHom`, `PaperLib.Semigroup.EndRight.retractHom_coe`,
  `PaperLib.Semigroup.EndRight.rank_retractHom`: the compressed local monoid $T = a T_X a \le P$
  for idempotent $a$, canonical isomorphism $T \simeq_* T_{\mathrm{im}(a)}$, and the
  rank-preserving retraction homomorphism $\phi : P \to T$, $f \mapsto a f a$.
- `PaperLib.Semigroup.EndRight.regVariant_greenL_iff`,
  `PaperLib.Semigroup.EndRight.regVariant_greenR_iff`,
  `PaperLib.Semigroup.EndRight.regVariant_greenH_iff`,
  `PaperLib.Semigroup.EndRight.regVariant_greenD_iff`,
  `PaperLib.Semigroup.EndRight.regVariant_greenJ_iff`,
  `PaperLib.Semigroup.EndRight.localMonoidP_greenH_coe_iff`,
  `PaperLib.Semigroup.EndRight.image_coe_greenHClass_localMonoidP`,
  `PaperLib.Semigroup.EndRight.HatL`, `PaperLib.Semigroup.EndRight.HatR`,
  `PaperLib.Semigroup.EndRight.HatH`, `PaperLib.Semigroup.EndRight.HatD`,
  `PaperLib.Semigroup.EndRight.hatD_iff_greenD`: Green's preorders and equivalences on $P$ and $T$,
  equality $H_t^T = H_t^P$ for $t \in T$, and induced hat relations $\widehat{\mathcal{L}},
  \widehat{\mathcal{R}}, \widehat{\mathcal{H}}, \widehat{\mathcal{D}}$ on $P$.
- `PaperLib.Semigroup.EndRight.retractHomHClassEquiv`,
  `PaperLib.Semigroup.EndRight.existsUnique_mem_greenHClass_retractHom_eq`,
  `PaperLib.Semigroup.EndRight.memSubgroup_iff_retractHom`,
  `PaperLib.Semigroup.EndRight.hatHClassSubsemigroup`,
  `PaperLib.Semigroup.EndRight.hatHIdempotentSubsemigroup`,
  `PaperLib.Semigroup.EndRight.hatHClassMulEquivProd`,
  `PaperLib.Semigroup.EndRight.isRectangularGroup_hatHClassSubsemigroup`: bijection $H_f^P \simeq
  H_{\overline{f}}^T$, subgroup preservation, and rectangular-group structure of subgroup
  $\widehat{\mathcal{H}}$-classes.
- `PaperLib.Semigroup.EndRight.finFourIdemSandwich`,
  `PaperLib.Semigroup.EndRight.finFourRegWitnessLeft`,
  `PaperLib.Semigroup.EndRight.finFourRegWitnessRight`,
  `PaperLib.Semigroup.EndRight.hatH_and_not_greenH_finFourRegWitness`: concrete separation witness
  on `Fin 4`.

## References

- I. Dolinka and J. East, *Variants of finite full transformation semigroups*, Internat. J. Algebra
  Comput. 25 (2015), 1187–1222.
- T. A. Khan and M. V. Lawson, *Variants of regular semigroups*, Semigroup Forum 62 (2001),
  358–374.
- J. B. Hickey, *Semigroups under a sandwich operation*, Proc. Edinburgh Math. Soc. 26 (1983),
  371–382.
- O. Ganyushkin and V. Mazorchuk, *Classical Finite Transformation Semigroups: An Introduction*,
  Springer (2009).
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995).
-/

public section

universe u

namespace PaperLib

open _root_.Semigroup

namespace Semigroup

/-! ### 0. Rectangular Groups -/

section RectangularGroup

/-- A semigroup $S$ is a *rectangular group* if it is multiplicatively isomorphic to a direct
product $B \times G$ of a rectangular band $B$ and a group $G$. -/
@[expose] def IsRectangularGroup (S : Type u) [Semigroup S] : Prop :=
  ∃ (B G : Type u) (_ : Semigroup B) (_ : Group G), IsRectangularBand B ∧ Nonempty (S ≃* B × G)

lemma isRectangularGroup_def (S : Type u) [Semigroup S] :
    IsRectangularGroup S = ∃ (B G : Type u) (_ : Semigroup B) (_ : Group G),
      IsRectangularBand B ∧ Nonempty (S ≃* B × G) := by rfl

theorem isRectangularGroup_iff {S : Type u} [Semigroup S] :
    IsRectangularGroup S ↔ ∃ (B G : Type u) (_ : Semigroup B) (_ : Group G),
      IsRectangularBand B ∧ Nonempty (S ≃* B × G) := by rfl

/-- Any direct product $B \times G$ of a rectangular band $B$ and a group $G$ in the same universe
is a rectangular group. -/
theorem isRectangularGroup_prod {B G : Type u} [Semigroup B] [Group G] (hB : IsRectangularBand B) :
    IsRectangularGroup (B × G) :=
  ⟨B, G, inferInstance, inferInstance, hB, ⟨MulEquiv.refl (B × G)⟩⟩

/-- Isomorphism invariance of `PaperLib.Semigroup.IsRectangularGroup`. -/
theorem IsRectangularGroup.of_mulEquiv {S T : Type u} [Semigroup S] [Semigroup T]
    (hS : IsRectangularGroup S) (φ : S ≃* T) : IsRectangularGroup T :=
  let ⟨B, G, iB, iG, hB, ⟨ψ⟩⟩ := hS; ⟨B, G, iB, iG, hB, ⟨φ.symm.trans ψ⟩⟩

private lemma isRegular_of_rectProd {S B G : Type u} [Semigroup S] [Semigroup B] [Group G]
    (hB : IsRectangularBand B) (φ : S ≃* B × G) : IsRegular S :=
  φ.isRegular_iff.mpr fun x ↦
    isVonNeumannRegularElem_prod_iff.mpr ⟨⟨x.1, hB x.1 x.1⟩, Group.isRegular (G := G) x.2⟩

/-- Every rectangular group is a regular semigroup. -/
theorem IsRectangularGroup.isRegular {S : Type u} [Semigroup S] (hS : IsRectangularGroup S) :
    IsRegular S :=
  let ⟨_, _, _, _, hB, ⟨φ⟩⟩ := hS; isRegular_of_rectProd hB φ

private lemma exists_leftRight_of_rectProd {S B G : Type u} [Semigroup S] [Nonempty S]
    [Semigroup B] [Group G] (hB : IsRectangularBand B) (φ : S ≃* B × G) :
    ∃ (L G' R : Type u) (_ : Group G'),
      Nonempty (S ≃* LeftZeroSemigroup L × G' × RightZeroSemigroup R) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let e₀ : B := (φ s₀).1
  let eB := hB.mulEquivProd e₀
  let ψ : B × G ≃* LeftZeroSemigroup (leftMulSubsemigroup e₀) × G ×
      RightZeroSemigroup (rightMulSubsemigroup e₀) :=
    { toFun := fun p ↦ (⟨(eB p.1).1⟩, p.2, ⟨(eB p.1).2⟩)
      invFun := fun q ↦ (eB.symm (q.1.val, q.2.2.val), q.2.1)
      left_inv := fun p ↦ Prod.ext (eB.left_inv p.1) rfl
      right_inv := fun q ↦ Prod.ext
        (congrArg LeftZeroSemigroup.mk
          (congrArg Prod.fst (eB.apply_symm_apply (q.1.val, q.2.2.val))))
        (Prod.ext rfl (congrArg RightZeroSemigroup.mk
          (congrArg Prod.snd (eB.apply_symm_apply (q.1.val, q.2.2.val)))))
      map_mul' := fun p₁ p₂ ↦ by
        refine Prod.ext (congrArg LeftZeroSemigroup.mk ?_)
          (Prod.ext rfl (congrArg RightZeroSemigroup.mk ?_))
        · have h := congrArg Prod.fst (eB.map_mul p₁.1 p₂.1)
          exact h.trans
            (hB.isLeftZeroSemigroup_leftMulSubsemigroup e₀ (eB p₁.1).1 (eB p₂.1).1)
        · have h := congrArg Prod.snd (eB.map_mul p₁.1 p₂.1)
          exact h.trans
            (hB.isRightZeroSemigroup_rightMulSubsemigroup e₀ (eB p₁.1).2 (eB p₂.1).2) }
  exact ⟨leftMulSubsemigroup e₀, G, rightMulSubsemigroup e₀, inferInstance, ⟨φ.trans ψ⟩⟩

private lemma isRectangularGroup_of_leftRight {S L G R : Type u} [Semigroup S] [Group G]
    (φ : S ≃* LeftZeroSemigroup L × G × RightZeroSemigroup R) : IsRectangularGroup S :=
  let swap : LeftZeroSemigroup L × G × RightZeroSemigroup R ≃*
      (LeftZeroSemigroup L × RightZeroSemigroup R) × G :=
    ⟨⟨fun q ↦ ((q.1, q.2.2), q.2.1), fun p ↦ (p.1.1, p.2, p.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩
  ⟨LeftZeroSemigroup L × RightZeroSemigroup R, G, inferInstance, inferInstance,
    isRectangularBand_prod (LeftZeroSemigroup.isLeftZeroSemigroup L)
      (RightZeroSemigroup.isRightZeroSemigroup R), ⟨φ.trans swap⟩⟩

/-- A nonempty semigroup $S$ is a rectangular group iff $S \simeq_* L \times G \times R$ for a
left-zero semigroup `LeftZeroSemigroup L`, a group `G`, and a right-zero semigroup
`RightZeroSemigroup R`. -/
theorem isRectangularGroup_iff_leftZero_prod_group_prod_rightZero {S : Type u} [Semigroup S]
    [Nonempty S] :
    IsRectangularGroup S ↔
      ∃ (L G R : Type u) (_ : Group G),
        Nonempty (S ≃* LeftZeroSemigroup L × G × RightZeroSemigroup R) :=
  ⟨fun ⟨_, _, _, _, hB, ⟨φ⟩⟩ ↦ exists_leftRight_of_rectProd hB φ,
    fun ⟨_, _, _, _, ⟨φ⟩⟩ ↦ isRectangularGroup_of_leftRight φ⟩

end RectangularGroup

namespace EndRight

open _root_.Semigroup.EndRight (of_unop mul_apply)

/-! ### 1. Permutations in `EndRight X` and Idempotent Sandwich Reduction -/

section PermutationsAndIdempotents
variable {X : Type*}

/-- A transformation $a \in T_X$ is idempotent iff it fixes every element of its image. -/
theorem isIdempotentElem_iff_forall_mem_im {a : EndRight X} :
    IsIdempotentElem a ↔ ∀ y ∈ im a, a.unop y = y :=
  ⟨fun ha _ ⟨x, hx⟩ ↦ hx ▸ congrArg (fun f : EndRight X ↦ f.unop x) ha.eq,
    fun h ↦ _root_.Semigroup.EndRight.ext fun x ↦ h (a.unop x) ⟨x, rfl⟩⟩
/-- When $a \in T_X$ is idempotent, $y \in \mathrm{im}(a)$ holds iff $a(y) = y$. -/
theorem mem_im_iff_unop_eq_self {a : EndRight X} (ha : IsIdempotentElem a) {y : X} :
    y ∈ im a ↔ a.unop y = y := ⟨isIdempotentElem_iff_forall_mem_im.mp ha y, fun h ↦ ⟨y, h⟩⟩
/-- Embedding of a permutation $p \in \mathrm{Sym}(X)$ into `Semigroup.EndRight X`. -/
@[expose] def ofPerm (p : Equiv.Perm X) : EndRight X := _root_.Semigroup.EndRight.of X p
lemma ofPerm_def (p : Equiv.Perm X) : ofPerm p = _root_.Semigroup.EndRight.of X p := by rfl
@[simp, grind =] theorem ofPerm_unop_apply (p : Equiv.Perm X) (x : X) :
    (ofPerm p).unop x = p x := by rfl
@[simp, grind =] theorem ofPerm_one : ofPerm (1 : Equiv.Perm X) = 1 := by rfl
@[simp, grind =] theorem ofPerm_refl : ofPerm (Equiv.refl X) = 1 := by rfl
/-- Because `EndRight X` uses diagram-order composition, `ofPerm p * ofPerm q = ofPerm (q * p)`. -/
@[simp, grind =] theorem ofPerm_mul_ofPerm (p q : Equiv.Perm X) :
    ofPerm p * ofPerm q = ofPerm (q * p) := _root_.Semigroup.EndRight.ext fun _ ↦ rfl
@[grind =] theorem ofPerm_mul_symm (p : Equiv.Perm X) :
    ofPerm p * ofPerm p.symm = 1 := _root_.Semigroup.EndRight.ext p.symm_apply_apply
@[grind =] theorem ofPerm_symm_mul (p : Equiv.Perm X) :
    ofPerm p.symm * ofPerm p = 1 := _root_.Semigroup.EndRight.ext p.apply_symm_apply
/-- Unit of `Semigroup.EndRight X` associated to a permutation $p \in \mathrm{Sym}(X)$. -/
@[expose] def permUnit (p : Equiv.Perm X) : (EndRight X)ˣ :=
  ⟨ofPerm p, ofPerm p.symm, ofPerm_mul_symm p, ofPerm_symm_mul p⟩
lemma permUnit_def (p : Equiv.Perm X) :
    permUnit p = ⟨ofPerm p, ofPerm p.symm, ofPerm_mul_symm p, ofPerm_symm_mul p⟩ := by rfl
@[simp, grind =] theorem coe_permUnit (p : Equiv.Perm X) :
    (permUnit p : EndRight X) = ofPerm p := by rfl
@[simp, grind =] theorem coe_permUnit_inv (p : Equiv.Perm X) :
    (↑(permUnit p)⁻¹ : EndRight X) = ofPerm p.symm := by rfl
/-- Canonical multiplicative isomorphism `(Equiv.Perm X)ᵐᵒᵖ ≃* (EndRight X)ˣ` identifying the
unit group of `EndRight X` with the opposite symmetric group. -/
@[expose] def ofPermMulEquiv (X : Type*) : (Equiv.Perm X)ᵐᵒᵖ ≃* (EndRight X)ˣ where
  toFun p := permUnit p.unop
  invFun u := MulOpposite.op
    { toFun := (u : EndRight X).unop, invFun := (↑u⁻¹ : EndRight X).unop
      left_inv := fun x ↦ congrArg (fun f : EndRight X ↦ f.unop x) u.val_inv
      right_inv := fun x ↦ congrArg (fun f : EndRight X ↦ f.unop x) u.inv_val }
  left_inv _ := MulOpposite.unop_injective (Equiv.ext fun _ ↦ rfl)
  right_inv _ := Units.ext (_root_.Semigroup.EndRight.ext fun _ ↦ rfl)
  map_mul' _ _ := Units.ext (ofPerm_mul_ofPerm _ _).symm
@[simp, grind =] theorem ofPermMulEquiv_op (p : Equiv.Perm X) :
    ofPermMulEquiv X (MulOpposite.op p) = permUnit p := by rfl
@[simp, grind =] theorem apply_unop_ofPermMulEquiv_symm (u : (EndRight X)ˣ) (x : X) :
    ((ofPermMulEquiv X).symm u).unop x = (u : EndRight X).unop x := by rfl
/-- Right multiplication by `ofPerm p` maps $\mathrm{im}(a)$ to $p(\mathrm{im}(a))$. -/
theorem im_mul_ofPerm (a : EndRight X) (p : Equiv.Perm X) : im (a * ofPerm p) = p '' im a :=
  Set.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨a.unop x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨x, hy⟩⟩
/-- Left multiplication by `ofPerm p` preserves the image $\mathrm{im}(a)$. -/
@[simp] theorem im_ofPerm_mul (p : Equiv.Perm X) (a : EndRight X) : im (ofPerm p * a) = im a :=
  Set.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨p x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨p.symm x, by simpa using hx⟩⟩
/-- Right multiplication by `ofPerm p` preserves the kernel setoid of $a$. -/
theorem ker_mul_ofPerm (a : EndRight X) (p : Equiv.Perm X) :
    Setoid.ker (a * ofPerm p).unop = Setoid.ker a.unop := Setoid.ext fun _ _ ↦ p.injective.eq_iff
/-- Right multiplication by `ofPerm p` preserves the rank of $a$. -/
@[simp] theorem rank_mul_ofPerm (a : EndRight X) (p : Equiv.Perm X) :
    rank (a * ofPerm p) = rank a := by
  rw [rank_def, rank_def, im_mul_ofPerm]
  exact Nat.card_congr (Equiv.Set.image p (im a) p.injective).symm
/-- Left multiplication by `ofPerm p` preserves the rank of $a$. -/
@[simp] theorem rank_ofPerm_mul (p : Equiv.Perm X) (a : EndRight X) :
    rank (ofPerm p * a) = rank a := by rw [rank_def, im_ofPerm_mul, rank_def]
/-- Right-permutation variant isomorphism $T_X^a \simeq_* T_X^{a p}$ sending $f \mapsto p^{-1} f$
with inverse $g \mapsto p g$ in diagram order. -/
@[expose] def variantPermRightMulEquiv (a : EndRight X) (p : Equiv.Perm X) :
    Variant (EndRight X) a ≃* Variant (EndRight X) (a * ofPerm p) where
  toFun f := ⟨ofPerm p.symm * f.val⟩
  invFun g := ⟨ofPerm p * g.val⟩
  left_inv f := Variant.ext <| by dsimp only; rw [← mul_assoc, ofPerm_mul_symm, one_mul]
  right_inv g := Variant.ext <| by dsimp only; rw [← mul_assoc, ofPerm_symm_mul, one_mul]
  map_mul' f g := Variant.ext <| by
    dsimp only [Variant.val_mul]; symm
    calc (ofPerm p.symm * f.val) * (a * ofPerm p) * (ofPerm p.symm * g.val)
        = ofPerm p.symm * (f.val * a * ((ofPerm p * ofPerm p.symm) * g.val)) := by
            simp only [mul_assoc]
      _ = ofPerm p.symm * (f.val * a * g.val) := by rw [ofPerm_mul_symm, one_mul]
@[simp, grind =] theorem val_variantPermRightMulEquiv_apply (a : EndRight X) (p : Equiv.Perm X)
    (f : Variant (EndRight X) a) :
    (variantPermRightMulEquiv a p f).val = ofPerm p.symm * f.val := by rfl
@[simp, grind =] theorem val_variantPermRightMulEquiv_symm_apply (a : EndRight X)
    (p : Equiv.Perm X) (g : Variant (EndRight X) (a * ofPerm p)) :
    ((variantPermRightMulEquiv a p).symm g).val = ofPerm p * g.val := by rfl
/-- On any finite set `X`, every transformation $a \in T_X$ admits a permutation $p \in
\mathrm{Sym}(X)$ such that $a p$ is idempotent with the same kernel and rank as $a$. -/
theorem exists_perm_isIdempotentElem_mul [Finite X] (a : EndRight X) :
    ∃ p : Equiv.Perm X,
      IsIdempotentElem (a * ofPerm p) ∧
      Setoid.ker (a * ofPerm p).unop = Setoid.ker a.unop ∧
      rank (a * ofPerm p) = rank a := by
  cases nonempty_fintype X; classical
  let s : im a → X := fun y ↦ Classical.choose y.2
  have hs_spec : ∀ y : im a, a.unop (s y) = y.1 := fun y ↦ Classical.choose_spec y.2
  have hs_inj : Function.Injective s := fun y₁ y₂ h ↦ Subtype.ext <| by
    rw [← hs_spec y₁, ← hs_spec y₂, h]
  let S : Set X := Set.range s
  let e₀ : im a ≃ S := Equiv.ofInjective s hs_inj
  have hc₁ := Fintype.card_congr (Equiv.sumCompl (· ∈ im a))
  have hc₂ := Fintype.card_congr (Equiv.sumCompl (· ∈ S))
  rw [Fintype.card_sum] at hc₁ hc₂
  have hc₀ := Fintype.card_congr e₀
  have hcompl : Fintype.card ↑((im a)ᶜ : Set X) = Fintype.card ↑(Sᶜ : Set X) := by
    change Fintype.card (im a) + Fintype.card ↑((im a)ᶜ : Set X) = Fintype.card X at hc₁
    change Fintype.card S + Fintype.card ↑(Sᶜ : Set X) = Fintype.card X at hc₂; omega
  let p : Equiv.Perm X := (Equiv.sumCompl (· ∈ im a)).symm.trans
    ((Equiv.sumCongr e₀ (Fintype.equivOfCardEq hcompl)).trans (Equiv.sumCompl (· ∈ S)))
  have hp : ∀ y : im a, p y.1 = s y := fun y ↦ by
    have hsum : (Equiv.sumCompl (· ∈ im a)).symm y.1 = Sum.inl y :=
      (Equiv.sumCompl (· ∈ im a)).injective (by simp)
    change Equiv.sumCompl (· ∈ S) (Equiv.sumCongr e₀ _ ((Equiv.sumCompl (· ∈ im a)).symm y.1)) = s y
    rw [hsum]; rfl
  refine ⟨p, _root_.Semigroup.EndRight.ext fun x ↦ ?_, ker_mul_ofPerm a p, rank_mul_ofPerm a p⟩
  change p (a.unop (p (a.unop x))) = p (a.unop x)
  have hpx : p (a.unop x) = s ⟨a.unop x, ⟨x, rfl⟩⟩ := hp ⟨a.unop x, ⟨x, rfl⟩⟩
  rw [hpx, hs_spec ⟨a.unop x, ⟨x, rfl⟩⟩]; exact hp ⟨a.unop x, ⟨x, rfl⟩⟩
end PermutationsAndIdempotents

/-! ### 2. Regular Elements and the Maximum Regular Subsemigroup `regVariant X a` -/

section RegularVariant
private lemma im_mul_eq {X : Type*} (α β : EndRight X) : im (α * β) = β.unop '' im α :=
  Set.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨α.unop x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨x, hy⟩⟩
private lemma ker_eq_iff {X : Type*} {f g : Function.End X} :
    Setoid.ker f = Setoid.ker g ↔ ∀ x y : X, f x = f y ↔ g x = g y := Setoid.ext_iff
private lemma natCard_image_le {X : Type*} [Finite X] (f : X → X) (s : Set X) :
    Nat.card ↑(f '' s) ≤ Nat.card s := by
  cases nonempty_fintype X; classical
  let q : s → f '' s := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
  have hsurj : Function.Surjective q := fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective q hsurj
private lemma eq_of_subset_of_natCard_eq {X : Type*} [Finite X] {s t : Set X} (hst : s ⊆ t)
    (hc : Nat.card s = Nat.card t) : s = t := by
  cases nonempty_fintype X; classical
  exact Set.toFinset_inj.mp <| Finset.eq_of_subset_of_card_le
    (Set.toFinset_subset_toFinset.mpr hst)
    (by simpa only [Nat.card_eq_fintype_card, Set.toFinset_card] using le_of_eq hc.symm)
private lemma injOn_of_natCard_image_eq {X : Type*} [Finite X] {f : X → X} {s : Set X}
    (hc : Nat.card ↑(f '' s) = Nat.card s) : Set.InjOn f s := by
  cases nonempty_fintype X; classical
  let q : s → f '' s := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
  have hsurj : Function.Surjective q := fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩
  have hbij : Function.Bijective q := (Fintype.bijective_iff_surjective_and_card q).mpr
    ⟨hsurj, by simpa only [Nat.card_eq_fintype_card] using hc.symm⟩
  exact fun x₁ hx₁ x₂ hx₂ hfx ↦
    congrArg Subtype.val (hbij.1 (Subtype.ext hfx : q ⟨x₁, hx₁⟩ = q ⟨x₂, hx₂⟩))

/-- Khan–Lawson image-and-injectivity characterization of regular elements in $T_X^a$:
$f \in \mathrm{Reg}(T_X^a)$ holds iff $f(\mathrm{im}(a)) = \mathrm{im}(f)$ and $a$ is injective on
$\mathrm{im}(f)$. -/
theorem mem_regularSet_variant_iff_image_and_injOn {X : Type*} {a : EndRight X}
    {f : Variant (EndRight X) a} :
    f ∈ _root_.Semigroup.regularSet (Variant (EndRight X) a) ↔
      f.val.unop '' im a = im f.val ∧ Set.InjOn a.unop (im f.val) := by
  classical
  rw [_root_.Semigroup.mem_regularSet_iff, isVonNeumannRegularElem_iff]
  refine ⟨fun ⟨g, hfgf⟩ ↦ ?_, fun ⟨him, hinj⟩ ↦ ?_⟩
  · have hpt : ∀ x : X,
        f.val.unop (a.unop (g.val.unop (a.unop (f.val.unop x)))) = f.val.unop x := fun x ↦
      congrArg (fun h : Variant (EndRight X) a ↦ h.val.unop x) hfgf
    refine ⟨Set.Subset.antisymm (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩) ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨a.unop (g.val.unop (a.unop (f.val.unop x))), ⟨_, rfl⟩, hpt x⟩
    · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hax; rw [← hpt x₁, ← hpt x₂, hax]
  · let Z : Set X := a.unop '' im f.val
    have hpre : ∀ (z : X) (hz : z ∈ Z), ∃ u : X, f.val.unop (a.unop u) = Classical.choose hz :=
      fun z hz ↦ by
        have hy : Classical.choose hz ∈ f.val.unop '' im a := by
          rw [him]; exact (Classical.choose_spec hz).1
        rcases hy with ⟨_, ⟨u, rfl⟩, hu⟩; exact ⟨u, hu⟩
    let g₀ : X → X := fun z ↦ if hz : z ∈ Z then Classical.choose (hpre z hz) else z
    refine ⟨⟨_root_.Semigroup.EndRight.of X g₀⟩,
      Variant.ext <| _root_.Semigroup.EndRight.ext fun x ↦ ?_⟩
    change f.val.unop (a.unop (g₀ (a.unop (f.val.unop x)))) = f.val.unop x
    have hy : f.val.unop x ∈ im f.val := ⟨x, rfl⟩
    have hz : a.unop (f.val.unop x) ∈ Z := ⟨f.val.unop x, hy, rfl⟩
    simp only [g₀, hz, ↓reduceDIte, Classical.choose_spec (hpre _ hz)]
    exact hinj (Classical.choose_spec hz).1 hy (Classical.choose_spec hz).2
/-- Kernel-transversal formulation of regularity in $T_X^a$: every $\ker(f)$-class meets
$\mathrm{im}(a)$ and $a$ is injective on $\mathrm{im}(f)$. -/
theorem mem_regularSet_variant_iff_forall_ker_and_injOn {X : Type*} {a : EndRight X}
    {f : Variant (EndRight X) a} :
    f ∈ _root_.Semigroup.regularSet (Variant (EndRight X) a) ↔
      (∀ x : X, ∃ y ∈ im a, f.val.unop y = f.val.unop x) ∧ Set.InjOn a.unop (im f.val) := by
  rw [mem_regularSet_variant_iff_image_and_injOn]
  refine and_congr_left' ⟨fun h x ↦ ?_, fun h ↦
    Set.Subset.antisymm (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩) fun _ ⟨x, hx⟩ ↦ hx ▸ h x⟩
  have hx : f.val.unop x ∈ f.val.unop '' im a := by rw [h]; exact ⟨x, rfl⟩
  exact hx
/-- On a finite set `X`, an element $f \in T_X^a$ is regular iff
$\mathrm{rank}(a f a) = \mathrm{rank}(f)$. -/
theorem mem_regularSet_variant_iff_rank {X : Type*} [Finite X] {a : EndRight X}
    {f : Variant (EndRight X) a} :
    f ∈ _root_.Semigroup.regularSet (Variant (EndRight X) a) ↔
      rank (a * f.val * a) = rank f.val := by
  rw [mem_regularSet_variant_iff_image_and_injOn, rank_def, rank_def, im_mul_eq, im_mul_eq]
  refine ⟨fun ⟨him, hinj⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · rw [him]; exact Nat.card_congr (Equiv.Set.imageOfInjOn a.unop (im f.val) hinj).symm
  · have hsub : f.val.unop '' im a ⊆ im f.val := by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
    have hle₁ := natCard_image_le a.unop (f.val.unop '' (im a))
    have hle₂ : Nat.card ↑(f.val.unop '' im a) ≤ Nat.card (im f.val) := by
      cases nonempty_fintype X; classical
      simpa only [Nat.card_eq_fintype_card, Set.toFinset_card] using
        Finset.card_le_card (Set.toFinset_subset_toFinset.mpr hsub)
    have him : f.val.unop '' im a = im f.val := eq_of_subset_of_natCard_eq hsub (by omega)
    rw [him] at hcard; exact ⟨him, injOn_of_natCard_image_eq hcard⟩
/-- In $T_X^a$, the set of regular elements is closed under the sandwich multiplication. -/
theorem mul_mem_regularSet_variant {X : Type*} {a : EndRight X} {f g : Variant (EndRight X) a}
    (hf : f ∈ _root_.Semigroup.regularSet (Variant (EndRight X) a))
    (hg : g ∈ _root_.Semigroup.regularSet (Variant (EndRight X) a)) :
    f * g ∈ _root_.Semigroup.regularSet (Variant (EndRight X) a) := by
  obtain ⟨hf_im, _⟩ := mem_regularSet_variant_iff_image_and_injOn.mp hf
  obtain ⟨_, hg_inj⟩ := mem_regularSet_variant_iff_image_and_injOn.mp hg
  refine mem_regularSet_variant_iff_image_and_injOn.mpr
    ⟨Set.Subset.antisymm (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩) ?_,
      hg_inj.mono (im_mul_subset_right (f.val * a) g.val)⟩
  rintro _ ⟨x, rfl⟩
  have hfx : f.val.unop x ∈ f.val.unop '' im a := by rw [hf_im]; exact ⟨x, rfl⟩
  rcases hfx with ⟨y, hy, hfy⟩; refine ⟨y, hy, ?_⟩
  change g.val.unop (a.unop (f.val.unop y)) = g.val.unop (a.unop (f.val.unop x)); rw [hfy]
/-- The maximum regular subsemigroup $P = \mathrm{Reg}(T_X^a)$ of `Variant (EndRight X) a`,
whose carrier is `Semigroup.regularSet (Variant (EndRight X) a)`. -/
@[expose] def regVariant (X : Type*) (a : EndRight X) : Subsemigroup (Variant (EndRight X) a) where
  carrier := _root_.Semigroup.regularSet (Variant (EndRight X) a)
  mul_mem' := mul_mem_regularSet_variant
lemma regVariant_def (X : Type*) (a : EndRight X) :
    (regVariant X a).carrier = _root_.Semigroup.regularSet (Variant (EndRight X) a) := by rfl
@[simp] theorem coe_regVariant (X : Type*) (a : EndRight X) :
    (regVariant X a : Set (Variant (EndRight X) a)) =
      _root_.Semigroup.regularSet (Variant (EndRight X) a) := by rfl
@[simp, grind =] theorem mem_regVariant_iff {X : Type*} {a : EndRight X}
    {f : Variant (EndRight X) a} : f ∈ regVariant X a ↔ IsVonNeumannRegularElem f := by rfl
/-- Image-and-injectivity membership criterion for `regVariant X a`. -/
theorem mem_regVariant_iff_image_and_injOn {X : Type*} {a : EndRight X}
    {f : Variant (EndRight X) a} :
    f ∈ regVariant X a ↔ f.val.unop '' im a = im f.val ∧ Set.InjOn a.unop (im f.val) :=
  mem_regularSet_variant_iff_image_and_injOn
/-- Kernel-transversal membership criterion for `regVariant X a`. -/
theorem mem_regVariant_iff_forall_ker_and_injOn {X : Type*} {a : EndRight X}
    {f : Variant (EndRight X) a} :
    f ∈ regVariant X a ↔
      (∀ x : X, ∃ y ∈ im a, f.val.unop y = f.val.unop x) ∧ Set.InjOn a.unop (im f.val) :=
  mem_regularSet_variant_iff_forall_ker_and_injOn
/-- Finite rank membership criterion for `regVariant X a`. -/
theorem mem_regVariant_iff_rank {X : Type*} [Finite X] {a : EndRight X}
    {f : Variant (EndRight X) a} :
    f ∈ regVariant X a ↔ rank (a * f.val * a) = rank f.val := mem_regularSet_variant_iff_rank
/-- For any regular element $f \in \mathrm{Reg}(T_X^a)$ (even on an infinite set `X`),
$\mathrm{rank}(a f a) = \mathrm{rank}(f)$. -/
theorem rank_mul_self_of_mem_regVariant {X : Type*} {a : EndRight X}
    {f : Variant (EndRight X) a} (hf : f ∈ regVariant X a) :
    rank (a * f.val * a) = rank f.val := by
  obtain ⟨him, hinj⟩ := mem_regVariant_iff_image_and_injOn.mp hf
  rw [rank_def, rank_def, im_mul_eq, im_mul_eq, him]
  exact Nat.card_congr (Equiv.Set.imageOfInjOn a.unop (im f.val) hinj).symm
/-- On a finite set `X`, every $f \in \mathrm{Reg}(T_X^a)$ satisfies
$\mathrm{rank}(f) \le \mathrm{rank}(a)$. -/
theorem rank_le_of_mem_regVariant {X : Type*} [Finite X] {a : EndRight X}
    {f : Variant (EndRight X) a} (hf : f ∈ regVariant X a) : rank f.val ≤ rank a := by
  obtain ⟨him, _⟩ := mem_regVariant_iff_image_and_injOn.mp hf
  rw [rank_def, ← him, rank_def]; exact natCard_image_le f.val.unop (im a)
/-- `regVariant X a` is a von Neumann regular semigroup. -/
theorem isRegular_regVariant (X : Type*) (a : EndRight X) :
    _root_.Semigroup.IsRegular (regVariant X a) := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hfgf⟩ := isVonNeumannRegularElem_iff.mp hf
  have hinv : IsSemigroupInverse f (g * f * g) :=
    (show IsInnerInverse f g from hfgf).isSemigroupInverse_mul_self
  exact ⟨⟨g * f * g, ⟨f, hinv.2⟩⟩, Subtype.ext hinv.1⟩
/-- `regVariant X a` is a regular subsemigroup of `Variant (EndRight X) a`. -/
theorem isRegularSubsemigroup_regVariant (X : Type*) (a : EndRight X) :
    _root_.Semigroup.IsRegularSubsemigroup (regVariant X a) := isRegular_regVariant X a
/-- `regVariant X a` contains every regular subsemigroup of `Variant (EndRight X) a`. -/
theorem isRegularSubsemigroup_le_regVariant {X : Type*} {a : EndRight X}
    {S : Subsemigroup (Variant (EndRight X) a)} (hS : _root_.Semigroup.IsRegularSubsemigroup S) :
    S ≤ regVariant X a := hS.subset_regularSet
/-- Right-permutation isomorphism `regVariant X a ≃* regVariant X (a * ofPerm p)` induced by
`variantPermRightMulEquiv`. -/
@[expose] def regVariantPermRightMulEquiv {X : Type*} (a : EndRight X) (p : Equiv.Perm X) :
    regVariant X a ≃* regVariant X (a * ofPerm p) where
  toFun f := ⟨variantPermRightMulEquiv a p f.1,
    (variantPermRightMulEquiv a p).mem_regularSet_iff.mpr f.2⟩
  invFun g := ⟨(variantPermRightMulEquiv a p).symm g.1,
    (variantPermRightMulEquiv a p).symm.mem_regularSet_iff.mpr g.2⟩
  left_inv f := Subtype.ext ((variantPermRightMulEquiv a p).left_inv f.1)
  right_inv g := Subtype.ext ((variantPermRightMulEquiv a p).right_inv g.1)
  map_mul' f g := Subtype.ext ((variantPermRightMulEquiv a p).map_mul f.1 g.1)
@[simp, grind =] theorem coe_regVariantPermRightMulEquiv_apply {X : Type*} (a : EndRight X)
    (p : Equiv.Perm X) (f : regVariant X a) :
    (regVariantPermRightMulEquiv a p f : Variant (EndRight X) (a * ofPerm p)) =
      variantPermRightMulEquiv a p f.1 := by rfl
end RegularVariant

/-! ### 3. Compressed Local Monoid `localMonoidP` and Retraction `retractHom` -/

section IdempotentLocalMonoidAndRetraction
variable {X : Type*}
private lemma unop_apply_unop_of_mul_eq_self {a g : EndRight X} (ha : IsIdempotentElem a)
    (hg : a * g * a = g) (x : X) : g.unop (a.unop x) = g.unop x := by
  have h1 := congrArg (fun k : EndRight X ↦ k.unop (a.unop x)) hg
  have h2 := congrArg (fun k : EndRight X ↦ k.unop x) hg
  have ha2 : a.unop (a.unop x) = a.unop x := congrArg (fun k : EndRight X ↦ k.unop x) ha.eq
  simp only [mul_apply] at h1 h2
  rw [ha2] at h1
  exact h1.symm.trans h2
private lemma im_subset_of_mul_eq_self {a g : EndRight X} (hg : a * g * a = g) : im g ⊆ im a :=
  hg ▸ im_mul_subset_right (a * g) a
private lemma mem_regVariant_of_mul_eq_self {a g : EndRight X} (ha : IsIdempotentElem a)
    (hg : a * g * a = g) : (⟨g⟩ : Variant (EndRight X) a) ∈ regVariant X a := by
  refine mem_regVariant_iff_image_and_injOn.mpr
    ⟨Set.Subset.antisymm (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩) fun _ ⟨x, hx⟩ ↦
      hx ▸ ⟨a.unop x, ⟨x, rfl⟩, unop_apply_unop_of_mul_eq_self ha hg x⟩,
      fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_⟩
  have h₁ := isIdempotentElem_iff_forall_mem_im.mp ha y₁ (im_subset_of_mul_eq_self hg hy₁)
  have h₂ := isIdempotentElem_iff_forall_mem_im.mp ha y₂ (im_subset_of_mul_eq_self hg hy₂)
  rwa [h₁, h₂] at hEq
/-- For idempotent $a \in T_X$, the compressed local subsemigroup
$T = a T_X a = \{f \in P \mid a f a = f\} \le \mathrm{Reg}(T_X^a)$. -/
@[expose] def localMonoidP (X : Type*) {a : EndRight X} (ha : IsIdempotentElem a) :
    Subsemigroup (regVariant X a) where
  carrier := {f : regVariant X a | a * f.1.val * a = f.1.val}
  mul_mem' {f g} hf hg := by
    let u := f.1.val; let v := g.1.val
    have hu : a * u * a = u := hf; have hv : a * v * a = v := hg
    have hua : u * a = u := by
      calc u * a = (a * u * a) * a := by rw [hu]
        _ = a * u * (a * a) := by simp only [mul_assoc]
        _ = u := by rw [ha.eq, hu]
    have hva : v * a = v := by
      calc v * a = (a * v * a) * a := by rw [hv]
        _ = a * v * (a * a) := by simp only [mul_assoc]
        _ = v := by rw [ha.eq, hv]
    change a * (u * a * v) * a = u * a * v
    calc a * (u * a * v) * a = (a * u * a) * v * a := by simp only [mul_assoc]
      _ = u * (v * a) := by rw [hu, mul_assoc]
      _ = u * v := by rw [hva]
      _ = u * a * v := by rw [hua]
lemma localMonoidP_def (X : Type*) {a : EndRight X} (ha : IsIdempotentElem a) :
    (localMonoidP X ha).carrier = {f : regVariant X a | a * f.1.val * a = f.1.val} := by rfl
@[simp, grind =] theorem mem_localMonoidP_iff {a : EndRight X} {ha : IsIdempotentElem a}
    {f : regVariant X a} : f ∈ localMonoidP X ha ↔ a * f.1.val * a = f.1.val := by rfl
/-- On elements of `localMonoidP X ha`, variant multiplication with sandwich $a$ agrees with
ordinary multiplication in `EndRight X`. -/
theorem val_mul_localMonoidP {a : EndRight X} {ha : IsIdempotentElem a}
    (s t : localMonoidP X ha) :
    ((s * t : localMonoidP X ha) : regVariant X a).1.val =
      (s : regVariant X a).1.val * (t : regVariant X a).1.val := by
  have hs : a * s.1.1.val * a = s.1.1.val := s.2
  change s.1.1.val * a * t.1.1.val = s.1.1.val * t.1.1.val
  have h1 : s.1.1.val * a = s.1.1.val := by
    calc s.1.1.val * a = (a * s.1.1.val * a) * a := by rw [hs]
      _ = a * s.1.1.val * (a * a) := by simp only [mul_assoc]
      _ = s.1.1.val := by rw [ha.eq, hs]
  rw [h1]
/-- Canonical semigroup isomorphism $T = a T_X a \simeq_* T_{\mathrm{im}(a)}$ between
`localMonoidP X ha` and the full transformation monoid `EndRight a.im`. -/
def localMonoidPMulEquivEndRightIm {a : EndRight X} (ha : IsIdempotentElem a) :
    localMonoidP X ha ≃* EndRight (im a) where
  toFun t := _root_.Semigroup.EndRight.of (im a) fun y ↦
    ⟨t.1.1.val.unop y.1, im_subset_of_mul_eq_self t.2 ⟨y.1, rfl⟩⟩
  invFun h :=
    have hg : a * _root_.Semigroup.EndRight.of X (fun x ↦ (h.unop ⟨a.unop x, ⟨x, rfl⟩⟩).1) * a =
        _root_.Semigroup.EndRight.of X (fun x ↦ (h.unop ⟨a.unop x, ⟨x, rfl⟩⟩).1) :=
      _root_.Semigroup.EndRight.ext fun x ↦ by
        have ha2 : a.unop (a.unop x) = a.unop x :=
          congrArg (fun k : EndRight X ↦ k.unop x) ha.eq
        have hsub : (⟨a.unop (a.unop x), ⟨a.unop x, rfl⟩⟩ : im a) = ⟨a.unop x, ⟨x, rfl⟩⟩ :=
          Subtype.ext ha2
        change a.unop (h.unop ⟨a.unop (a.unop x), ⟨a.unop x, rfl⟩⟩).1 =
          (h.unop ⟨a.unop x, ⟨x, rfl⟩⟩).1
        rw [hsub]; exact isIdempotentElem_iff_forall_mem_im.mp ha _ (h.unop ⟨a.unop x, ⟨x, rfl⟩⟩).2
    ⟨⟨⟨_root_.Semigroup.EndRight.of X (fun x ↦ (h.unop ⟨a.unop x, ⟨x, rfl⟩⟩).1)⟩,
      mem_regVariant_of_mul_eq_self ha hg⟩, hg⟩
  left_inv t := Subtype.ext <| Subtype.ext <| Variant.ext <| _root_.Semigroup.EndRight.ext fun x ↦
    unop_apply_unop_of_mul_eq_self ha t.2 x
  right_inv h := _root_.Semigroup.EndRight.ext fun y ↦ Subtype.ext <| by
    have hy : (⟨a.unop y.1, ⟨y.1, rfl⟩⟩ : im a) = y :=
      Subtype.ext (isIdempotentElem_iff_forall_mem_im.mp ha y.1 y.2)
    change (h.unop ⟨a.unop y.1, ⟨y.1, rfl⟩⟩).1 = (h.unop y).1; rw [hy]
  map_mul' s t := _root_.Semigroup.EndRight.ext fun y ↦ Subtype.ext <| by
    have hy : s.1.1.val.unop y.1 ∈ im a := im_subset_of_mul_eq_self s.2 ⟨y.1, rfl⟩
    change t.1.1.val.unop (a.unop (s.1.1.val.unop y.1)) = t.1.1.val.unop (s.1.1.val.unop y.1)
    rw [isIdempotentElem_iff_forall_mem_im.mp ha _ hy]

@[simp, grind =] theorem coe_localMonoidPMulEquivEndRightIm_unop_apply {a : EndRight X}
    (ha : IsIdempotentElem a) (t : localMonoidP X ha) (y : im a) :
    ((localMonoidPMulEquivEndRightIm ha t).unop y : X) = t.1.1.val.unop y.1 := by rfl
@[simp, grind =] theorem val_coe_localMonoidPMulEquivEndRightIm_symm_unop_apply {a : EndRight X}
    (ha : IsIdempotentElem a) (h : EndRight (im a)) (x : X) :
    ((localMonoidPMulEquivEndRightIm ha).symm h : regVariant X a).1.val.unop x =
      (h.unop ⟨a.unop x, ⟨x, rfl⟩⟩).1 := by rfl

/-- Canonical isomorphism `localMonoidP X ha ≃* EndRight (Fin r)` induced by `e : a.im ≃ Fin r`. -/
def localMonoidPMulEquivFin {r : ℕ} {a : EndRight X} (ha : IsIdempotentElem a)
    (e : im a ≃ Fin r) : localMonoidP X ha ≃* EndRight (Fin r) :=
  (localMonoidPMulEquivEndRightIm ha).trans
    { toFun := fun f ↦ _root_.Semigroup.EndRight.of (Fin r) (fun i ↦ e (f.unop (e.symm i)))
      invFun := fun g ↦ _root_.Semigroup.EndRight.of (im a) (fun y ↦ e.symm (g.unop (e y)))
      left_inv := fun _ ↦ _root_.Semigroup.EndRight.ext fun _ ↦ by simp
      right_inv := fun _ ↦ _root_.Semigroup.EndRight.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ _root_.Semigroup.EndRight.ext fun _ ↦ by simp }
/-- On a finite set `X`, if $a \in T_X$ is idempotent of rank $r$, then `localMonoidP X ha` is
isomorphic to `EndRight (Fin r)`. -/
theorem nonempty_localMonoidP_mulEquiv_fin [Finite X] {r : ℕ} {a : EndRight X}
    (ha : IsIdempotentElem a) (hr : rank a = r) :
    Nonempty (localMonoidP X ha ≃* EndRight (Fin r)) :=
  ⟨localMonoidPMulEquivFin ha (Finite.equivFinOfCardEq hr)⟩
/-- `localMonoidP X ha` is von Neumann regular. -/
theorem isRegular_localMonoidP {a : EndRight X} (ha : IsIdempotentElem a) :
    _root_.Semigroup.IsRegular (localMonoidP X ha) :=
  (localMonoidPMulEquivEndRightIm ha).isRegular_iff.mpr (_root_.Semigroup.isRegular_endOp (im a))

/-- Retraction homomorphism $\phi : P \to T$, $f \mapsto \overline{f} = a f a$, from
`regVariant X a` onto `localMonoidP X ha` for an idempotent $a \in T_X$. -/
def retractHom {a : EndRight X} (ha : IsIdempotentElem a) :
    regVariant X a →ₙ* localMonoidP X ha where
  toFun f :=
    have hg : a * (a * f.1.val * a) * a = a * f.1.val * a := by
      calc a * (a * f.1.val * a) * a = (a * a) * f.1.val * (a * a) := by simp only [mul_assoc]
        _ = a * f.1.val * a := by rw [ha.eq]
    ⟨⟨⟨a * f.1.val * a⟩, mem_regVariant_of_mul_eq_self ha hg⟩, hg⟩
  map_mul' f g := Subtype.ext <| Subtype.ext <| Variant.ext <| by
    change a * (f.1.val * a * g.1.val) * a = (a * f.1.val * a) * a * (a * g.1.val * a)
    calc a * (f.1.val * a * g.1.val) * a
        = a * f.1.val * (a * (a * a)) * g.1.val * a := by rw [ha.eq, ha.eq]; simp only [mul_assoc]
      _ = (a * f.1.val * a) * a * (a * g.1.val * a) := by simp only [mul_assoc]
@[simp, grind =] theorem val_coe_retractHom {a : EndRight X} (ha : IsIdempotentElem a)
    (f : regVariant X a) : (retractHom ha f : regVariant X a).1.val = a * f.1.val * a := by rfl
/-- `retractHom ha` restricts to the identity on `localMonoidP X ha`. -/
@[simp, grind =] theorem retractHom_coe {a : EndRight X} (ha : IsIdempotentElem a)
    (t : localMonoidP X ha) : retractHom ha (t : regVariant X a) = t :=
  Subtype.ext <| Subtype.ext <| Variant.ext t.2
/-- `retractHom ha` is surjective onto `localMonoidP X ha`. -/
theorem retractHom_surjective {a : EndRight X} (ha : IsIdempotentElem a) :
    Function.Surjective (retractHom ha) := fun t ↦ ⟨t.1, retractHom_coe ha t⟩
/-- `retractHom ha` preserves transformation rank on all of `regVariant X a`. -/
theorem rank_retractHom {a : EndRight X} (ha : IsIdempotentElem a)
    (f : regVariant X a) : rank (retractHom ha f : regVariant X a).1.val = rank f.1.val :=
  rank_mul_self_of_mem_regVariant f.2
end IdempotentLocalMonoidAndRetraction

/-! ### 4. Green's Relations and Hat Relations on `regVariant` and `localMonoidP` -/

section GreenAndHatRelations
variable {X : Type*}

private lemma variant_rank_mul_le_left [Finite X] {a : EndRight X}
    (u v : Variant (EndRight X) a) : rank (u * v).val ≤ rank u.val := by
  have heq : im (u * v).val = (fun z ↦ v.val.unop (a.unop z)) '' im u.val := by
    ext w; simp only [mem_im_iff, Set.mem_image, Variant.val_mul, mul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨u.val.unop x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
  rw [rank_def, rank_def, heq]
  exact natCard_image_le (fun z ↦ v.val.unop (a.unop z)) (im u.val)

private lemma variant_rank_mul_le_right [Finite X] {a : EndRight X}
    (u v : Variant (EndRight X) a) : rank (u * v).val ≤ rank v.val := by
  cases nonempty_fintype X; classical
  have hsub : im (u * v).val ⊆ im v.val := im_mul_subset_right (u.val * a) v.val
  simpa only [rank_def, Nat.card_eq_fintype_card, Set.toFinset_card] using
    Finset.card_le_card (Set.toFinset_subset_toFinset.mpr hsub)

/-- On $P = \mathrm{Reg}(T_X^a)$ with idempotent $a$, $f \le_{\mathcal{L}} g$ holds iff
$\mathrm{im}(f) \subseteq \mathrm{im}(g)$. -/
theorem regVariant_greenLLE_iff {a : EndRight X} (ha : IsIdempotentElem a)
    {f g : regVariant X a} : _root_.Semigroup.GreenLLE f g ↔ im f.1.val ⊆ im g.1.val := by
  classical
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · cases u with
    | one =>
      have hfg : f = g := (WithOne.coe_inj.mp ((one_mul _).symm.trans hu)).symm
      exact hfg ▸ Set.Subset.refl _
    | coe p =>
      have hfg : p * g = f := WithOne.coe_inj.mp ((WithOne.coe_mul p g).trans hu)
      exact hfg ▸ im_mul_subset_right (p.1.val * a) g.1.val
  · obtain ⟨hf_im, _⟩ := mem_regVariant_iff_image_and_injOn.mp f.2
    obtain ⟨hg_im, _⟩ := mem_regVariant_iff_image_and_injOn.mp g.2
    have hpre : ∀ z : im f.1.val, ∃ w ∈ im a, g.1.val.unop w = z.1 := fun z ↦ by
      have hz : z.1 ∈ g.1.val.unop '' im a := by rw [hg_im]; exact hsub z.2
      exact hz
    let u₀ : X → X := fun x ↦ Classical.choose (hpre ⟨f.1.val.unop x, ⟨x, rfl⟩⟩)
    have hu₀_mem : ∀ x : X, u₀ x ∈ im a := fun x ↦
      (Classical.choose_spec (hpre ⟨f.1.val.unop x, ⟨x, rfl⟩⟩)).1
    have hu₀_eq : ∀ x : X, g.1.val.unop (u₀ x) = f.1.val.unop x := fun x ↦
      (Classical.choose_spec (hpre ⟨f.1.val.unop x, ⟨x, rfl⟩⟩)).2
    have hu_reg :
        (⟨_root_.Semigroup.EndRight.of X u₀⟩ : Variant (EndRight X) a) ∈ regVariant X a := by
      refine mem_regVariant_iff_image_and_injOn.mpr ⟨?_, ?_⟩
      · refine Set.Subset.antisymm (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩) ?_
        rintro _ ⟨x, rfl⟩
        have hfx : f.1.val.unop x ∈ f.1.val.unop '' im a := by rw [hf_im]; exact ⟨x, rfl⟩
        rcases hfx with ⟨y, hy, hfy⟩
        exact ⟨y, hy, congrArg (fun z : im f.1.val ↦ Classical.choose (hpre z)) (Subtype.ext hfy)⟩
      · intro w₁ ⟨x₁, hx₁⟩ w₂ ⟨x₂, hx₂⟩ hw
        have h₁ := isIdempotentElem_iff_forall_mem_im.mp ha w₁ (hx₁ ▸ hu₀_mem x₁)
        have h₂ := isIdempotentElem_iff_forall_mem_im.mp ha w₂ (hx₂ ▸ hu₀_mem x₂)
        rwa [h₁, h₂] at hw
    let u : regVariant X a := ⟨⟨_root_.Semigroup.EndRight.of X u₀⟩, hu_reg⟩
    have hug : u * g = f := Subtype.ext <| Variant.ext <| _root_.Semigroup.EndRight.ext fun x ↦ by
      change g.1.val.unop (a.unop (u₀ x)) = f.1.val.unop x
      rw [isIdempotentElem_iff_forall_mem_im.mp ha (u₀ x) (hu₀_mem x), hu₀_eq x]
    exact hug ▸ _root_.Semigroup.greenLLE_mul_left u g
/-- On $P = \mathrm{Reg}(T_X^a)$ with idempotent $a$, $f \mathrel{\mathcal{L}} g$ holds iff
$\mathrm{im}(f) = \mathrm{im}(g)$. -/
theorem regVariant_greenL_iff {a : EndRight X} (ha : IsIdempotentElem a)
    {f g : regVariant X a} : _root_.Semigroup.GreenL f g ↔ im f.1.val = im g.1.val := by
  rw [_root_.Semigroup.greenL_iff, regVariant_greenLLE_iff ha, regVariant_greenLLE_iff ha,
    Set.Subset.antisymm_iff]

/-- On $P = \mathrm{Reg}(T_X^a)$ for any $a \in T_X$, $f \le_{\mathcal{R}} g$ holds iff
$\ker(g) \subseteq \ker(f)$. -/
theorem regVariant_greenRLE_iff {a : EndRight X} {f g : regVariant X a} :
    _root_.Semigroup.GreenRLE f g ↔ Setoid.ker g.1.val.unop ≤ Setoid.ker f.1.val.unop := by
  classical
  refine ⟨fun ⟨v, hv⟩ x₁ x₂ hgx ↦ ?_, fun hker ↦ ?_⟩
  · cases v with
    | one =>
      have hfg : f = g := (WithOne.coe_inj.mp ((mul_one _).symm.trans hv)).symm
      subst hfg; exact hgx
    | coe q =>
      have hfg : g * q = f := WithOne.coe_inj.mp ((WithOne.coe_mul g q).trans hv)
      rw [← hfg]
      change q.1.val.unop (a.unop (g.1.val.unop x₁)) = q.1.val.unop (a.unop (g.1.val.unop x₂))
      rw [show g.1.val.unop x₁ = g.1.val.unop x₂ from hgx]
  · by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      obtain ⟨_, hf_inj⟩ := mem_regVariant_iff_image_and_injOn.mp f.2
      obtain ⟨_, hg_inj⟩ := mem_regVariant_iff_image_and_injOn.mp g.2
      let Z : Set X := a.unop '' im g.1.val
      let v₀ : X → X := fun w ↦
        if hw : w ∈ Z then f.1.val.unop (Classical.choose (Classical.choose_spec hw).1)
        else f.1.val.unop x₀
      have hv₀_apply : ∀ x : X, v₀ (a.unop (g.1.val.unop x)) = f.1.val.unop x := fun x ↦ by
        have hw : a.unop (g.1.val.unop x) ∈ Z := ⟨g.1.val.unop x, ⟨x, rfl⟩, rfl⟩
        simp only [v₀, hw, ↓reduceDIte]
        have hgy : g.1.val.unop (Classical.choose (Classical.choose_spec hw).1) =
            g.1.val.unop x := by
          rw [Classical.choose_spec (Classical.choose_spec hw).1]
          exact hg_inj (Classical.choose_spec hw).1 ⟨x, rfl⟩ (Classical.choose_spec hw).2
        exact hker hgy
      have hv_im : im (_root_.Semigroup.EndRight.of X v₀) = im f.1.val := by
        refine Set.Subset.antisymm ?_ fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨a.unop (g.1.val.unop x), hv₀_apply x⟩
        rintro _ ⟨w, rfl⟩; dsimp only [of_unop, v₀]; split_ifs <;> exact ⟨_, rfl⟩
      have hv_reg :
          (⟨_root_.Semigroup.EndRight.of X v₀⟩ : Variant (EndRight X) a) ∈ regVariant X a := by
        refine mem_regVariant_iff_image_and_injOn.mpr ⟨?_, hv_im ▸ hf_inj⟩
        refine Set.Subset.antisymm (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩) ?_
        rw [hv_im]; rintro _ ⟨x, rfl⟩
        exact ⟨a.unop (g.1.val.unop x), ⟨g.1.val.unop x, rfl⟩, hv₀_apply x⟩
      let v : regVariant X a := ⟨⟨_root_.Semigroup.EndRight.of X v₀⟩, hv_reg⟩
      have hgv : g * v = f := Subtype.ext <| Variant.ext <| _root_.Semigroup.EndRight.ext hv₀_apply
      exact hgv ▸ _root_.Semigroup.greenRLE_mul_right g v
    · rw [not_nonempty_iff] at hX
      have hfg : f = g :=
        Subtype.ext <| Variant.ext <| _root_.Semigroup.EndRight.ext fun x ↦ (IsEmpty.false x).elim
      exact hfg ▸ _root_.Semigroup.GreenRLE.refl g
/-- On $P = \mathrm{Reg}(T_X^a)$ for any $a \in T_X$, $f \mathrel{\mathcal{R}} g$ holds iff
$\ker(f) = \ker(g)$. -/
theorem regVariant_greenR_iff {a : EndRight X} {f g : regVariant X a} :
    _root_.Semigroup.GreenR f g ↔ Setoid.ker f.1.val.unop = Setoid.ker g.1.val.unop := by
  rw [_root_.Semigroup.greenR_iff, regVariant_greenRLE_iff, regVariant_greenRLE_iff,
    le_antisymm_iff,
    and_comm]
/-- On $P = \mathrm{Reg}(T_X^a)$ with idempotent $a$, $f \mathrel{\mathcal{H}} g$ holds iff
$\mathrm{im}(f) = \mathrm{im}(g)$ and $\ker(f) = \ker(g)$. -/
theorem regVariant_greenH_iff {a : EndRight X} (ha : IsIdempotentElem a)
    {f g : regVariant X a} :
    _root_.Semigroup.GreenH f g ↔
      im f.1.val = im g.1.val ∧ Setoid.ker f.1.val.unop = Setoid.ker g.1.val.unop := by
  rw [_root_.Semigroup.greenH_iff, regVariant_greenL_iff ha, regVariant_greenR_iff]

private lemma exists_surjective_of_rank_le [Finite X] {s t : Set X} [Nonempty s]
    (hle : Nat.card s ≤ Nat.card t) : ∃ q : t → s, Function.Surjective q := by
  obtain ⟨z₀⟩ := ‹Nonempty s›
  let es : Fin (Nat.card s) ≃ s := (Finite.equivFinOfCardEq rfl).symm
  let et : t ≃ Fin (Nat.card t) := Finite.equivFinOfCardEq rfl
  refine ⟨fun y ↦ if h : (et y).1 < Nat.card s then es ⟨(et y).1, h⟩ else z₀, fun z ↦ ?_⟩
  let k := es.symm z
  refine ⟨et.symm ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩, ?_⟩
  simp only [Equiv.apply_symm_apply, k.2, ↓reduceDIte, Fin.eta]; exact es.apply_symm_apply z

/-- On a finite set `X` with idempotent $a \in T_X$, $f \le_{\mathcal{J}} g$ in `regVariant X a`
holds iff $\mathrm{rank}(f) \le \mathrm{rank}(g)$. -/
theorem regVariant_greenJLE_iff [Finite X] {a : EndRight X} (ha : IsIdempotentElem a)
    {f g : regVariant X a} : _root_.Semigroup.GreenJLE f g ↔ rank f.1.val ≤ rank g.1.val := by
  refine ⟨fun ⟨u, v, huv⟩ ↦ ?_, fun hle ↦ ?_⟩
  · cases u with
    | one =>
      cases v with
      | one =>
        have hfg : f = g := (WithOne.coe_inj.mp (by simpa only [one_mul, mul_one] using huv)).symm
        exact hfg ▸ le_rfl
      | coe q =>
        have hfg : g * q = f :=
          WithOne.coe_inj.mp (by simpa only [one_mul, ← WithOne.coe_mul] using huv)
        exact hfg ▸ variant_rank_mul_le_left g.1 q.1
    | coe p =>
      cases v with
      | one =>
        have hfg : p * g = f :=
          WithOne.coe_inj.mp (by simpa only [mul_one, ← WithOne.coe_mul] using huv)
        exact hfg ▸ variant_rank_mul_le_right p.1 g.1
      | coe q =>
        have hfg : p * g * q = f :=
          WithOne.coe_inj.mp (by simpa only [← WithOne.coe_mul] using huv)
        exact hfg ▸ (variant_rank_mul_le_left (p * g).1 q.1).trans
          (variant_rank_mul_le_right p.1 g.1)
  · by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      have : Nonempty (im f.1.val) := ⟨⟨f.1.val.unop x₀, ⟨x₀, rfl⟩⟩⟩
      obtain ⟨q, hq⟩ := exists_surjective_of_rank_le hle
      obtain ⟨_, hf_inj⟩ := mem_regVariant_iff_image_and_injOn.mp f.2
      obtain ⟨hg_im, _⟩ := mem_regVariant_iff_image_and_injOn.mp g.2
      let h₀ : X → X := fun x ↦ (q ⟨g.1.val.unop x, ⟨x, rfl⟩⟩).1
      have hh_im : im (_root_.Semigroup.EndRight.of X h₀) = im f.1.val := by
        refine Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (q _).2) fun z hz ↦ ?_
        obtain ⟨⟨_, x, rfl⟩, hyz⟩ := hq ⟨z, hz⟩; exact ⟨x, congrArg Subtype.val hyz⟩
      have hh_reg :
          (⟨_root_.Semigroup.EndRight.of X h₀⟩ : Variant (EndRight X) a) ∈ regVariant X a := by
        refine mem_regVariant_iff_image_and_injOn.mpr ⟨?_, hh_im ▸ hf_inj⟩
        refine Set.Subset.antisymm (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩) ?_
        rw [hh_im]; intro z hz; obtain ⟨y, hyz⟩ := hq ⟨z, hz⟩
        have hy_im : y.1 ∈ g.1.val.unop '' im a := by rw [hg_im]; exact y.2
        rcases hy_im with ⟨u, hu, huy⟩; refine ⟨u, hu, ?_⟩
        have hsub : (⟨g.1.val.unop u, ⟨u, rfl⟩⟩ : im g.1.val) = y := Subtype.ext huy
        change (q ⟨g.1.val.unop u, ⟨u, rfl⟩⟩).1 = z; rw [hsub, hyz]
      let h : regVariant X a := ⟨⟨_root_.Semigroup.EndRight.of X h₀⟩, hh_reg⟩
      have hfh : _root_.Semigroup.GreenLLE f h := (regVariant_greenLLE_iff ha).mpr hh_im.symm.subset
      have hhg : _root_.Semigroup.GreenRLE h g := regVariant_greenRLE_iff.mpr fun x₁ x₂ hgx ↦
        congrArg (fun y : im g.1.val ↦ (q y).1) (Subtype.ext hgx)
      exact hfh.greenJLE.trans hhg.greenJLE
    · rw [not_nonempty_iff] at hX
      have hfg : f = g :=
        Subtype.ext <| Variant.ext <| _root_.Semigroup.EndRight.ext fun x ↦ (IsEmpty.false x).elim
      exact hfg ▸ _root_.Semigroup.GreenJLE.refl g
/-- On a finite set `X` with idempotent $a \in T_X$, $f \mathrel{\mathcal{J}} g$ in `regVariant X a`
holds iff $\mathrm{rank}(f) = \mathrm{rank}(g)$. -/
theorem regVariant_greenJ_iff [Finite X] {a : EndRight X} (ha : IsIdempotentElem a)
    {f g : regVariant X a} : _root_.Semigroup.GreenJ f g ↔ rank f.1.val = rank g.1.val := by
  rw [_root_.Semigroup.greenJ_iff, regVariant_greenJLE_iff ha, regVariant_greenJLE_iff ha,
    le_antisymm_iff]
/-- On a finite set `X` with idempotent $a \in T_X$, $f \mathrel{\mathcal{D}} g$ in `regVariant X a`
holds iff $\mathrm{rank}(f) = \mathrm{rank}(g)$. -/
theorem regVariant_greenD_iff [Finite X] {a : EndRight X} (ha : IsIdempotentElem a)
    {f g : regVariant X a} : _root_.Semigroup.GreenD f g ↔ rank f.1.val = rank g.1.val :=
  _root_.Semigroup.isStable_of_finite.greenD_iff_greenJ.trans (regVariant_greenJ_iff ha)

/-- On $T = a T_X a$, $t_1 \le_{\mathcal{L}} t_2$ holds iff
$\mathrm{im}(t_1) \subseteq \mathrm{im}(t_2)$. -/
theorem localMonoidP_greenLLE_iff {a : EndRight X} (ha : IsIdempotentElem a)
    {t₁ t₂ : localMonoidP X ha} : _root_.Semigroup.GreenLLE t₁ t₂ ↔
      im t₁.1.1.val ⊆ im t₂.1.1.val := by
  rw [← (localMonoidPMulEquivEndRightIm ha).greenLLE_iff]
  have hφ : ∀ t : localMonoidP X ha,
      localMonoidPMulEquivEndRightIm ha t =
        MulOpposite.op (localMonoidPMulEquivEndRightIm ha t).unop := fun _ ↦ rfl
  rw [hφ t₁, hφ t₂, _root_.Semigroup.endOp_greenLLE_iff_range_subset]
  refine ⟨fun h z hz ↦ ?_, fun h w hw ↦ ?_⟩
  · rcases hz with ⟨x, rfl⟩
    have hx := unop_apply_unop_of_mul_eq_self ha t₁.2 x
    obtain ⟨u, hu⟩ := h ⟨⟨a.unop x, ⟨x, rfl⟩⟩, rfl⟩
    exact ⟨u.1, by simpa [hx] using congrArg Subtype.val hu⟩
  · rcases hw with ⟨y, rfl⟩; obtain ⟨x, hx⟩ := h ⟨y.1, rfl⟩
    exact ⟨⟨a.unop x, ⟨x, rfl⟩⟩,
      Subtype.ext (by simpa [unop_apply_unop_of_mul_eq_self ha t₂.2 x] using hx)⟩
/-- On $T = a T_X a$, $t_1 \mathrel{\mathcal{L}} t_2$ holds iff
$\mathrm{im}(t_1) = \mathrm{im}(t_2)$. -/
theorem localMonoidP_greenL_iff {a : EndRight X} (ha : IsIdempotentElem a)
    {t₁ t₂ : localMonoidP X ha} : _root_.Semigroup.GreenL t₁ t₂ ↔
      im t₁.1.1.val = im t₂.1.1.val := by
  rw [_root_.Semigroup.greenL_iff, localMonoidP_greenLLE_iff ha, localMonoidP_greenLLE_iff ha,
    Set.Subset.antisymm_iff]

/-- On $T = a T_X a$, $t_1 \le_{\mathcal{R}} t_2$ holds iff
$\ker(t_2) \subseteq \ker(t_1)$. -/
theorem localMonoidP_greenRLE_iff {a : EndRight X} (ha : IsIdempotentElem a)
    {t₁ t₂ : localMonoidP X ha} :
    _root_.Semigroup.GreenRLE t₁ t₂ ↔ Setoid.ker t₂.1.1.val.unop ≤ Setoid.ker t₁.1.1.val.unop := by
  rw [← (localMonoidPMulEquivEndRightIm ha).greenRLE_iff]
  have hφ : ∀ t : localMonoidP X ha,
      localMonoidPMulEquivEndRightIm ha t =
        MulOpposite.op (localMonoidPMulEquivEndRightIm ha t).unop := fun _ ↦ rfl
  rw [hφ t₁, hφ t₂, _root_.Semigroup.endOp_greenRLE_iff_ker_le]
  refine ⟨fun h x₁ x₂ (hx : t₂.1.1.val.unop x₁ = t₂.1.1.val.unop x₂) ↦ ?_,
    fun h y₁ y₂ hy ↦ Subtype.ext (h (congrArg Subtype.val hy))⟩
  have h₂ : (localMonoidPMulEquivEndRightIm ha t₂).unop ⟨a.unop x₁, ⟨x₁, rfl⟩⟩ =
      (localMonoidPMulEquivEndRightIm ha t₂).unop ⟨a.unop x₂, ⟨x₂, rfl⟩⟩ := Subtype.ext <| by
    change t₂.1.1.val.unop (a.unop x₁) = t₂.1.1.val.unop (a.unop x₂)
    rw [unop_apply_unop_of_mul_eq_self ha t₂.2, unop_apply_unop_of_mul_eq_self ha t₂.2, hx]
  have h₁ : t₁.1.1.val.unop (a.unop x₁) = t₁.1.1.val.unop (a.unop x₂) :=
    congrArg Subtype.val (h h₂)
  change t₁.1.1.val.unop x₁ = t₁.1.1.val.unop x₂
  rwa [unop_apply_unop_of_mul_eq_self ha t₁.2, unop_apply_unop_of_mul_eq_self ha t₁.2] at h₁
/-- On $T = a T_X a$, $t_1 \mathrel{\mathcal{R}} t_2$ holds iff $\ker(t_1) = \ker(t_2)$. -/
theorem localMonoidP_greenR_iff {a : EndRight X} (ha : IsIdempotentElem a)
    {t₁ t₂ : localMonoidP X ha} :
    _root_.Semigroup.GreenR t₁ t₂ ↔ Setoid.ker t₁.1.1.val.unop = Setoid.ker t₂.1.1.val.unop := by
  rw [_root_.Semigroup.greenR_iff, localMonoidP_greenRLE_iff ha, localMonoidP_greenRLE_iff ha,
    le_antisymm_iff, and_comm]
/-- On $T = a T_X a$, $t_1 \mathrel{\mathcal{H}} t_2$ holds iff
$\mathrm{im}(t_1) = \mathrm{im}(t_2)$ and $\ker(t_1) = \ker(t_2)$. -/
theorem localMonoidP_greenH_iff {a : EndRight X} (ha : IsIdempotentElem a)
    {t₁ t₂ : localMonoidP X ha} :
    _root_.Semigroup.GreenH t₁ t₂ ↔
      im t₁.1.1.val = im t₂.1.1.val ∧
      Setoid.ker t₁.1.1.val.unop = Setoid.ker t₂.1.1.val.unop := by
  rw [_root_.Semigroup.greenH_iff, localMonoidP_greenL_iff ha, localMonoidP_greenR_iff ha]

/-- On a finite set `X` with idempotent $a \in T_X$, $t_1 \le_{\mathcal{J}} t_2$ in
`localMonoidP X ha` holds iff $\mathrm{rank}(t_1) \le \mathrm{rank}(t_2)$. -/
theorem localMonoidP_greenJLE_iff [Finite X] {a : EndRight X} (ha : IsIdempotentElem a)
    {t₁ t₂ : localMonoidP X ha} :
    _root_.Semigroup.GreenJLE t₁ t₂ ↔ rank t₁.1.1.val ≤ rank t₂.1.1.val := by
  let incl : localMonoidP X ha →ₙ* regVariant X a := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  refine ⟨fun h ↦ (regVariant_greenJLE_iff ha).mp (h.map incl), fun hle ↦ ?_⟩
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have : Nonempty (im t₁.1.1.val) := ⟨⟨t₁.1.1.val.unop x₀, ⟨x₀, rfl⟩⟩⟩
    obtain ⟨q, hq⟩ := exists_surjective_of_rank_le hle
    let h₀ : X → X := fun x ↦ (q ⟨t₂.1.1.val.unop x, ⟨x, rfl⟩⟩).1
    have hh_mul : a * _root_.Semigroup.EndRight.of X h₀ * a = _root_.Semigroup.EndRight.of X h₀ :=
      _root_.Semigroup.EndRight.ext fun x ↦ by
      have ht₂x : (⟨t₂.1.1.val.unop (a.unop x), ⟨a.unop x, rfl⟩⟩ : im t₂.1.1.val) =
          ⟨t₂.1.1.val.unop x, ⟨x, rfl⟩⟩ :=
        Subtype.ext (unop_apply_unop_of_mul_eq_self ha t₂.2 x)
      have hqx : h₀ (a.unop x) = h₀ x := congrArg (fun y : im t₂.1.1.val ↦ (q y).1) ht₂x
      have him : h₀ x ∈ im a := im_subset_of_mul_eq_self t₁.2 (q _).2
      change a.unop (h₀ (a.unop x)) = h₀ x
      rw [hqx, isIdempotentElem_iff_forall_mem_im.mp ha _ him]
    let h : localMonoidP X ha :=
      ⟨⟨⟨_root_.Semigroup.EndRight.of X h₀⟩, mem_regVariant_of_mul_eq_self ha hh_mul⟩, hh_mul⟩
    have hh_sub : im t₁.1.1.val ⊆ im h.1.1.val := fun z hz ↦ by
      obtain ⟨⟨_, x, rfl⟩, hyz⟩ := hq ⟨z, hz⟩; exact ⟨x, congrArg Subtype.val hyz⟩
    have ht₁h : _root_.Semigroup.GreenLLE t₁ h := (localMonoidP_greenLLE_iff ha).mpr hh_sub
    have hht₂ : _root_.Semigroup.GreenRLE h t₂ := (localMonoidP_greenRLE_iff ha).mpr fun x₁ x₂ hx ↦
      congrArg (fun y : im t₂.1.1.val ↦ (q y).1) (Subtype.ext hx)
    exact ht₁h.greenJLE.trans hht₂.greenJLE
  · rw [not_nonempty_iff] at hX
    have h12 : t₁ = t₂ :=
      Subtype.ext <| Subtype.ext <| Variant.ext <|
        _root_.Semigroup.EndRight.ext fun x ↦ (IsEmpty.false x).elim
    exact h12 ▸ _root_.Semigroup.GreenJLE.refl t₂
/-- On a finite set `X` with idempotent $a \in T_X$, $t_1 \mathrel{\mathcal{J}} t_2$ in
`localMonoidP X ha` holds iff $\mathrm{rank}(t_1) = \mathrm{rank}(t_2)$. -/
theorem localMonoidP_greenJ_iff [Finite X] {a : EndRight X} (ha : IsIdempotentElem a)
    {t₁ t₂ : localMonoidP X ha} :
    _root_.Semigroup.GreenJ t₁ t₂ ↔ rank t₁.1.1.val = rank t₂.1.1.val := by
  rw [_root_.Semigroup.greenJ_iff, localMonoidP_greenJLE_iff ha, localMonoidP_greenJLE_iff ha,
    le_antisymm_iff]
/-- On a finite set `X` with idempotent $a \in T_X$, $t_1 \mathrel{\mathcal{D}} t_2$ in
`localMonoidP X ha` holds iff $\mathrm{rank}(t_1) = \mathrm{rank}(t_2)$. -/
theorem localMonoidP_greenD_iff [Finite X] {a : EndRight X} (ha : IsIdempotentElem a)
    {t₁ t₂ : localMonoidP X ha} :
    _root_.Semigroup.GreenD t₁ t₂ ↔ rank t₁.1.1.val = rank t₂.1.1.val :=
  _root_.Semigroup.isStable_of_finite.greenD_iff_greenJ.trans (localMonoidP_greenJ_iff ha)
/-- Inclusion $T \hookrightarrow P$ preserves and reflects Green's $\mathcal{H}$-relation. -/
@[grind =] theorem localMonoidP_greenH_coe_iff {a : EndRight X} (ha : IsIdempotentElem a)
    {t₁ t₂ : localMonoidP X ha} :
    _root_.Semigroup.GreenH (t₁ : regVariant X a) (t₂ : regVariant X a) ↔
      _root_.Semigroup.GreenH t₁ t₂ := by
  rw [regVariant_greenH_iff ha, localMonoidP_greenH_iff ha]

/-- For every $t \in T = a T_X a$, the $\mathcal{H}$-class of $t$ in $T$ coincides with the
$\mathcal{H}$-class of $t$ in $P$ ($H_t^T = H_t^P$). -/
theorem image_coe_greenHClass_localMonoidP {a : EndRight X} (ha : IsIdempotentElem a)
    (t : localMonoidP X ha) :
    (Subtype.val : localMonoidP X ha → regVariant X a) '' _root_.Semigroup.greenHClass t =
      _root_.Semigroup.greenHClass (t : regVariant X a) := by
  ext g; refine ⟨fun ⟨s, hs, hsg⟩ ↦ hsg ▸ (localMonoidP_greenH_coe_iff ha).mpr hs, fun hg ↦ ?_⟩
  obtain ⟨him, hker⟩ := (regVariant_greenH_iff ha).mp hg
  have hg_mem : a * g.1.val * a = g.1.val := _root_.Semigroup.EndRight.ext fun x ↦ by
    have hgx : g.1.val.unop (a.unop x) = g.1.val.unop x :=
      (ker_eq_iff.mp hker (a.unop x) x).mpr (unop_apply_unop_of_mul_eq_self ha t.2 x)
    have hg_im : g.1.val.unop x ∈ im a := im_subset_of_mul_eq_self t.2 (him ▸ ⟨x, rfl⟩)
    change a.unop (g.1.val.unop (a.unop x)) = g.1.val.unop x
    rw [hgx, isIdempotentElem_iff_forall_mem_im.mp ha _ hg_im]
  exact ⟨⟨g, hg_mem⟩, (localMonoidP_greenH_coe_iff ha).mp hg, rfl⟩

/-- Induced hat-$\mathcal{L}$ relation $\widehat{\mathcal{L}}$ on $P = \mathrm{Reg}(T_X^a)$. -/
@[expose] def HatL {a : EndRight X} (ha : IsIdempotentElem a) (f g : regVariant X a) : Prop :=
  _root_.Semigroup.GreenL (retractHom ha f) (retractHom ha g)
lemma hatL_def {a : EndRight X} (ha : IsIdempotentElem a) (f g : regVariant X a) :
    HatL ha f g = _root_.Semigroup.GreenL (retractHom ha f) (retractHom ha g) := by rfl
@[simp, grind =] theorem hatL_iff {a : EndRight X} {ha : IsIdempotentElem a}
    {f g : regVariant X a} : HatL ha f g ↔
      _root_.Semigroup.GreenL (retractHom ha f) (retractHom ha g) :=
  by rfl
/-- Induced hat-$\mathcal{R}$ relation $\widehat{\mathcal{R}}$ on $P = \mathrm{Reg}(T_X^a)$. -/
@[expose] def HatR {a : EndRight X} (ha : IsIdempotentElem a) (f g : regVariant X a) : Prop :=
  _root_.Semigroup.GreenR (retractHom ha f) (retractHom ha g)
lemma hatR_def {a : EndRight X} (ha : IsIdempotentElem a) (f g : regVariant X a) :
    HatR ha f g = _root_.Semigroup.GreenR (retractHom ha f) (retractHom ha g) := by rfl
@[simp, grind =] theorem hatR_iff {a : EndRight X} {ha : IsIdempotentElem a}
    {f g : regVariant X a} : HatR ha f g ↔
      _root_.Semigroup.GreenR (retractHom ha f) (retractHom ha g) :=
  by rfl
/-- Induced hat-$\mathcal{H}$ relation $\widehat{\mathcal{H}}$ on $P = \mathrm{Reg}(T_X^a)$. -/
@[expose] def HatH {a : EndRight X} (ha : IsIdempotentElem a) (f g : regVariant X a) : Prop :=
  _root_.Semigroup.GreenH (retractHom ha f) (retractHom ha g)
lemma hatH_def {a : EndRight X} (ha : IsIdempotentElem a) (f g : regVariant X a) :
    HatH ha f g = _root_.Semigroup.GreenH (retractHom ha f) (retractHom ha g) := by rfl
@[simp, grind =] theorem hatH_iff {a : EndRight X} {ha : IsIdempotentElem a}
    {f g : regVariant X a} : HatH ha f g ↔
      _root_.Semigroup.GreenH (retractHom ha f) (retractHom ha g) :=
  by rfl
theorem hatH_iff_hatL_and_hatR {a : EndRight X} {ha : IsIdempotentElem a}
    {f g : regVariant X a} : HatH ha f g ↔ HatL ha f g ∧ HatR ha f g := by rfl
/-- Induced hat-$\mathcal{D}$ relation $\widehat{\mathcal{D}}$ on $P = \mathrm{Reg}(T_X^a)$. -/
@[expose] def HatD {a : EndRight X} (ha : IsIdempotentElem a) (f g : regVariant X a) : Prop :=
  _root_.Semigroup.GreenD (retractHom ha f) (retractHom ha g)
lemma hatD_def {a : EndRight X} (ha : IsIdempotentElem a) (f g : regVariant X a) :
    HatD ha f g = _root_.Semigroup.GreenD (retractHom ha f) (retractHom ha g) := by rfl
@[simp, grind =] theorem hatD_iff {a : EndRight X} {ha : IsIdempotentElem a}
    {f g : regVariant X a} : HatD ha f g ↔
      _root_.Semigroup.GreenD (retractHom ha f) (retractHom ha g) :=
  by rfl
/-- The $\widehat{\mathcal{H}}$-class $\{g \in P \mid g \mathrel{\widehat{\mathcal{H}}} f\}$ of
$f \in \mathrm{Reg}(T_X^a)$. -/
@[expose] def hatHClass {a : EndRight X} (ha : IsIdempotentElem a) (f : regVariant X a) :
    Set (regVariant X a) := {g : regVariant X a | HatH ha g f}
lemma hatHClass_def {a : EndRight X} (ha : IsIdempotentElem a) (f : regVariant X a) :
    hatHClass ha f = {g : regVariant X a | HatH ha g f} := by rfl
@[simp, grind =] theorem mem_hatHClass_iff {a : EndRight X} {ha : IsIdempotentElem a}
    {f g : regVariant X a} : g ∈ hatHClass ha f ↔ HatH ha g f := by rfl
/-- `HatL ha` is an equivalence relation on `regVariant X a`. -/
theorem hatL_equivalence {a : EndRight X} (ha : IsIdempotentElem a) : Equivalence (HatL ha) :=
  ⟨fun f ↦ _root_.Semigroup.GreenL.refl (retractHom ha f), fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- `HatR ha` is an equivalence relation on `regVariant X a`. -/
theorem hatR_equivalence {a : EndRight X} (ha : IsIdempotentElem a) : Equivalence (HatR ha) :=
  ⟨fun f ↦ _root_.Semigroup.GreenR.refl (retractHom ha f), fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- `HatH ha` is an equivalence relation on `regVariant X a`. -/
theorem hatH_equivalence {a : EndRight X} (ha : IsIdempotentElem a) : Equivalence (HatH ha) :=
  ⟨fun f ↦ _root_.Semigroup.GreenH.refl (retractHom ha f), fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- `HatD ha` is an equivalence relation on `regVariant X a`. -/
theorem hatD_equivalence {a : EndRight X} (ha : IsIdempotentElem a) : Equivalence (HatD ha) :=
  ⟨fun f ↦ _root_.Semigroup.GreenD.refl (retractHom ha f), fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Image characterization of `HatL`: $f \mathrel{\widehat{\mathcal{L}}} g \iff
a(\mathrm{im}(f)) = a(\mathrm{im}(g))$. -/
theorem hatL_iff_image_im_eq {a : EndRight X} (ha : IsIdempotentElem a)
    {f g : regVariant X a} : HatL ha f g ↔ a.unop '' im f.1.val = a.unop '' im g.1.val := by
  obtain ⟨hf_im, _⟩ := mem_regVariant_iff_image_and_injOn.mp f.2
  obtain ⟨hg_im, _⟩ := mem_regVariant_iff_image_and_injOn.mp g.2
  rw [hatL_iff, localMonoidP_greenL_iff ha, val_coe_retractHom, val_coe_retractHom,
    im_mul_eq, im_mul_eq, hf_im, im_mul_eq, im_mul_eq, hg_im]
/-- Kernel-on-$\mathrm{im}(a)$ characterization of `HatR`: $f \mathrel{\widehat{\mathcal{R}}} g$
holds iff $f(x) = f(y) \leftrightarrow g(x) = g(y)$ for all $x, y \in \mathrm{im}(a)$. -/
theorem hatR_iff_eq_on_im {a : EndRight X} (ha : IsIdempotentElem a)
    {f g : regVariant X a} :
    HatR ha f g ↔ ∀ x ∈ im a, ∀ y ∈ im a,
      (f.1.val.unop x = f.1.val.unop y ↔ g.1.val.unop x = g.1.val.unop y) := by
  obtain ⟨_, hf_inj⟩ := mem_regVariant_iff_image_and_injOn.mp f.2
  obtain ⟨_, hg_inj⟩ := mem_regVariant_iff_image_and_injOn.mp g.2
  rw [hatR_iff, localMonoidP_greenR_iff ha, ker_eq_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h u v ↦ ?_⟩
  · have hax := isIdempotentElem_iff_forall_mem_im.mp ha x hx
    have hay := isIdempotentElem_iff_forall_mem_im.mp ha y hy
    have hxy : a.unop (f.1.val.unop (a.unop x)) = a.unop (f.1.val.unop (a.unop y)) ↔
        a.unop (g.1.val.unop (a.unop x)) = a.unop (g.1.val.unop (a.unop y)) := by
      simpa only [val_coe_retractHom, mul_apply] using h x y
    rw [hax, hay] at hxy
    exact ⟨fun hfx ↦ hg_inj ⟨x, rfl⟩ ⟨y, rfl⟩ (hxy.mp (congrArg a.unop hfx)),
      fun hgx ↦ hf_inj ⟨x, rfl⟩ ⟨y, rfl⟩ (hxy.mpr (congrArg a.unop hgx))⟩
  · simp only [val_coe_retractHom, mul_apply]
    have huv := h (a.unop u) ⟨u, rfl⟩ (a.unop v) ⟨v, rfl⟩
    exact ⟨fun hfu ↦ congrArg a.unop (huv.mp (hf_inj ⟨_, rfl⟩ ⟨_, rfl⟩ hfu)),
      fun hgu ↦ congrArg a.unop (huv.mpr (hg_inj ⟨_, rfl⟩ ⟨_, rfl⟩ hgu))⟩
/-- On a finite set `X` with idempotent $a \in T_X$, $\widehat{\mathcal{D}}$ coincides with
Green's $\mathcal{D}$-relation on `regVariant X a` ($\widehat{\mathcal{D}}^P = \mathcal{D}^P$). -/
theorem hatD_iff_greenD [Finite X] {a : EndRight X} (ha : IsIdempotentElem a)
    {f g : regVariant X a} : HatD ha f g ↔ _root_.Semigroup.GreenD f g := by
  rw [hatD_iff, localMonoidP_greenD_iff ha, rank_retractHom, rank_retractHom,
    regVariant_greenD_iff ha]
/-- Green's $\mathcal{L}$-relation on `regVariant X a` implies `HatL ha`. -/
theorem greenL_imp_hatL {a : EndRight X} (ha : IsIdempotentElem a) {f g : regVariant X a}
    (h : _root_.Semigroup.GreenL f g) : HatL ha f g := h.map (retractHom ha)
/-- Green's $\mathcal{R}$-relation on `regVariant X a` implies `HatR ha`. -/
theorem greenR_imp_hatR {a : EndRight X} (ha : IsIdempotentElem a) {f g : regVariant X a}
    (h : _root_.Semigroup.GreenR f g) : HatR ha f g := h.map (retractHom ha)
/-- Green's $\mathcal{H}$-relation on `regVariant X a` implies `HatH ha`. -/
theorem greenH_imp_hatH {a : EndRight X} (ha : IsIdempotentElem a) {f g : regVariant X a}
    (h : _root_.Semigroup.GreenH f g) : HatH ha f g := h.map (retractHom ha)
/-- Right compatibility of `HatL`: $f \mathrel{\widehat{\mathcal{L}}} g \implies
f k \mathrel{\widehat{\mathcal{L}}} g k$. -/
theorem HatL.mul_right {a : EndRight X} {ha : IsIdempotentElem a} {f g : regVariant X a}
    (h : HatL ha f g) (k : regVariant X a) : HatL ha (f * k) (g * k) := by
  rw [hatL_iff, map_mul, map_mul]; exact _root_.Semigroup.GreenL.mul_right h (retractHom ha k)
/-- Left compatibility of `HatR`: $f \mathrel{\widehat{\mathcal{R}}} g \implies
k f \mathrel{\widehat{\mathcal{R}}} k g$. -/
theorem HatR.mul_left {a : EndRight X} {ha : IsIdempotentElem a} {f g : regVariant X a}
    (h : HatR ha f g) (k : regVariant X a) : HatR ha (k * f) (k * g) := by
  rw [hatR_iff, map_mul, map_mul]; exact _root_.Semigroup.GreenR.mul_left h (retractHom ha k)

/-! ### 5. Dolinka–East $\mathcal{H}$-Class Bijection and Rectangular-Group Hat-Classes -/

/-- **Dolinka–East $\mathcal{H}$-Class Bijection**: for every $f \in \mathrm{Reg}(T_X^a)$ with
idempotent $a$, `retractHom ha` restricts to a bijection $H_f^P \simeq H_{\overline{f}}^T$. -/
noncomputable def retractHomHClassEquiv {a : EndRight X} (ha : IsIdempotentElem a)
    (f : regVariant X a)
      : _root_.Semigroup.greenHClass f ≃ _root_.Semigroup.greenHClass (retractHom ha f) := by
  classical
  obtain ⟨hf_ker, hf_inj⟩ := mem_regVariant_iff_forall_ker_and_injOn.mp f.2
  let αf : im f.1.val ≃ ↑(a.unop '' im f.1.val) :=
    Equiv.Set.imageOfInjOn a.unop (im f.1.val) hf_inj
  have hbar_im : im (retractHom ha f : regVariant X a).1.val = a.unop '' im f.1.val := by
    obtain ⟨hf_im, _⟩ := mem_regVariant_iff_image_and_injOn.mp f.2
    rw [val_coe_retractHom, im_mul_eq, im_mul_eq, hf_im]
  let liftFun : _root_.Semigroup.greenHClass (retractHom ha f) → _root_.Semigroup.greenHClass f :=
    fun t ↦ by
    obtain ⟨ht_im, ht_ker⟩ := (localMonoidP_greenH_iff ha).mp t.2
    have ht_mem : ∀ z : X, t.1.1.1.val.unop z ∈ a.unop '' im f.1.val := fun z ↦
      hbar_im ▸ ht_im ▸ ⟨z, rfl⟩
    let g₀ : X → X := fun x ↦
      (αf.symm ⟨t.1.1.1.val.unop (Classical.choose (hf_ker x)), ht_mem _⟩).1
    have hag₀ : ∀ x : X, a.unop (g₀ x) = t.1.1.1.val.unop (Classical.choose (hf_ker x)) :=
      fun x ↦ congrArg Subtype.val
        (αf.apply_symm_apply ⟨t.1.1.1.val.unop (Classical.choose (hf_ker x)), ht_mem _⟩)
    have hty_eq : ∀ x : X, ∀ y ∈ im a, f.1.val.unop y = f.1.val.unop x →
        t.1.1.1.val.unop y = t.1.1.1.val.unop (Classical.choose (hf_ker x)) :=
      fun x y hy hfy ↦ by
        have hcy := Classical.choose_spec (hf_ker x)
        have hay := isIdempotentElem_iff_forall_mem_im.mp ha y hy
        have hac := isIdempotentElem_iff_forall_mem_im.mp ha _ hcy.1
        have hbar : (retractHom ha f : regVariant X a).1.val.unop y =
            (retractHom ha f : regVariant X a).1.val.unop (Classical.choose (hf_ker x)) := by
          simp only [val_coe_retractHom, mul_apply, hay, hac, hfy, hcy.2]
        exact (ker_eq_iff.mp ht_ker y _).mpr hbar
    have hg₀_im : im (_root_.Semigroup.EndRight.of X g₀) = im f.1.val := by
      refine Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (αf.symm _).2) fun w hw ↦ ?_
      rcases (ht_im.symm ▸ hbar_im.symm ▸ ⟨w, hw, rfl⟩ : a.unop w ∈ im t.1.1.1.val) with ⟨u, hu⟩
      have htu : t.1.1.1.val.unop (a.unop u) = a.unop w :=
        (unop_apply_unop_of_mul_eq_self ha t.1.2 u).trans hu
      refine ⟨a.unop u, hf_inj (αf.symm _).2 hw ?_⟩
      rw [hag₀ (a.unop u), ← hty_eq (a.unop u) (a.unop u) ⟨u, rfl⟩ rfl, htu]
    have hg₀_ker : Setoid.ker (_root_.Semigroup.EndRight.of X g₀).unop =
      Setoid.ker f.1.val.unop := by
      rw [ker_eq_iff]; intro x₁ x₂
      change g₀ x₁ = g₀ x₂ ↔ f.1.val.unop x₁ = f.1.val.unop x₂
      refine ⟨fun hg ↦ ?_, fun hf_eq ↦ ?_⟩
      · have hcx₁ := Classical.choose_spec (hf_ker x₁)
        have hcx₂ := Classical.choose_spec (hf_ker x₂)
        have ht₁₂ : t.1.1.1.val.unop (Classical.choose (hf_ker x₁)) =
            t.1.1.1.val.unop (Classical.choose (hf_ker x₂)) := by
          rw [← hag₀ x₁, ← hag₀ x₂, hg]
        have hbar : (retractHom ha f : regVariant X a).1.val.unop (Classical.choose (hf_ker x₁)) =
            (retractHom ha f : regVariant X a).1.val.unop (Classical.choose (hf_ker x₂)) :=
          (ker_eq_iff.mp ht_ker _ _).mp ht₁₂
        simp only [val_coe_retractHom, mul_apply,
          isIdempotentElem_iff_forall_mem_im.mp ha _ hcx₁.1,
          isIdempotentElem_iff_forall_mem_im.mp ha _ hcx₂.1] at hbar
        rw [← hcx₁.2, ← hcx₂.2]; exact hf_inj ⟨_, rfl⟩ ⟨_, rfl⟩ hbar
      · have hcx₁ := Classical.choose_spec (hf_ker x₁)
        exact hf_inj (αf.symm _).2 (αf.symm _).2
          ((hag₀ x₁).trans (hty_eq x₂ _ hcx₁.1 (hcx₁.2.trans hf_eq) |>.trans (hag₀ x₂).symm))
    have hg₀_reg :
        (⟨_root_.Semigroup.EndRight.of X g₀⟩ : Variant (EndRight X) a) ∈ regVariant X a := by
      refine mem_regVariant_iff_forall_ker_and_injOn.mpr ⟨fun x ↦ ?_, hg₀_im ▸ hf_inj⟩
      obtain ⟨y, hy, hfy⟩ := hf_ker x
      exact ⟨y, hy, (ker_eq_iff.mp hg₀_ker y x).mpr hfy⟩
    exact ⟨⟨⟨_root_.Semigroup.EndRight.of X g₀⟩, hg₀_reg⟩, (regVariant_greenH_iff ha).mpr ⟨hg₀_im,
      hg₀_ker⟩⟩
  refine
    { toFun := fun g ↦ ⟨retractHom ha g.1, g.2.map (retractHom ha)⟩
      invFun := liftFun
      left_inv := fun g ↦ Subtype.ext <| Subtype.ext <| Variant.ext <|
        _root_.Semigroup.EndRight.ext fun x ↦ ?_
      right_inv := fun t ↦ Subtype.ext <| Subtype.ext <| Subtype.ext <| Variant.ext <|
        _root_.Semigroup.EndRight.ext fun x ↦ ?_ }
  · obtain ⟨hg_im, hg_ker⟩ := (regVariant_greenH_iff ha).mp g.2
    obtain ⟨hlg_im, hlg_ker⟩ := (regVariant_greenH_iff ha).mp
      (liftFun ⟨retractHom ha g.1, g.2.map (retractHom ha)⟩).2
    obtain ⟨y, _, hfy⟩ := hf_ker x
    have hcy := Classical.choose_spec (hf_ker y)
    have hac := isIdempotentElem_iff_forall_mem_im.mp ha _ hcy.1
    have hg_cy : g.1.1.val.unop (Classical.choose (hf_ker y)) = g.1.1.val.unop y :=
      (ker_eq_iff.mp hg_ker _ y).mpr hcy.2
    have hgy : g.1.1.val.unop y = g.1.1.val.unop x := (ker_eq_iff.mp hg_ker y x).mpr hfy
    have hlgy : (liftFun ⟨retractHom ha g.1, g.2.map (retractHom ha)⟩).1.1.val.unop y =
        (liftFun ⟨retractHom ha g.1, g.2.map (retractHom ha)⟩).1.1.val.unop x :=
      (ker_eq_iff.mp hlg_ker y x).mpr hfy
    have happ := congrArg Subtype.val (αf.apply_symm_apply
      ⟨(retractHom ha g.1 : regVariant X a).1.val.unop (Classical.choose (hf_ker y)),
        hbar_im ▸ ((localMonoidP_greenH_iff ha).mp (g.2.map (retractHom ha))).1 ▸ ⟨_, rfl⟩⟩)
    have hret_y : a.unop ((liftFun ⟨retractHom ha g.1, g.2.map (retractHom ha)⟩).1.1.val.unop x) =
        a.unop (g.1.1.val.unop x) := by
      rw [← hlgy, ← hgy]
      exact happ.trans (by simp only [val_coe_retractHom, mul_apply, hac, hg_cy])
    exact hf_inj (hlg_im ▸ ⟨x, rfl⟩) (hg_im ▸ ⟨x, rfl⟩) hret_y
  · have hcu := Classical.choose_spec (hf_ker (a.unop x))
    have hac := isIdempotentElem_iff_forall_mem_im.mp ha _ hcu.1
    have hax := isIdempotentElem_iff_forall_mem_im.mp ha _ ⟨x, rfl⟩
    obtain ⟨ht_im, ht_ker⟩ := (localMonoidP_greenH_iff ha).mp t.2
    have hbar : (retractHom ha f : regVariant X a).1.val.unop
          (Classical.choose (hf_ker (a.unop x))) =
        (retractHom ha f : regVariant X a).1.val.unop (a.unop x) := by
      change a.unop (f.1.val.unop (a.unop _)) = a.unop (f.1.val.unop (a.unop (a.unop x)))
      rw [hac, hax, hcu.2]
    have ht_eq : t.1.1.1.val.unop (Classical.choose (hf_ker (a.unop x))) = t.1.1.1.val.unop x :=
      ((ker_eq_iff.mp ht_ker _ _).mpr hbar).trans (unop_apply_unop_of_mul_eq_self ha t.1.2 x)
    have happ := congrArg Subtype.val (αf.apply_symm_apply
      ⟨t.1.1.1.val.unop (Classical.choose (hf_ker (a.unop x))), hbar_im ▸ ht_im ▸ ⟨_, rfl⟩⟩)
    exact happ.trans ht_eq
@[simp, grind =] theorem coe_retractHomHClassEquiv_apply {a : EndRight X}
    (ha : IsIdempotentElem a) (f : regVariant X a) (g : _root_.Semigroup.greenHClass f) :
    (retractHomHClassEquiv ha f g : localMonoidP X ha) = retractHom ha g.1 := by rfl

private lemma eq_of_greenH_of_retractHom_eq {a : EndRight X} (ha : IsIdempotentElem a)
    {g₁ g₂ : regVariant X a} (hH : _root_.Semigroup.GreenH g₁ g₂)
    (hret : retractHom ha g₁ = retractHom ha g₂) : g₁ = g₂ := by
  have hEq : retractHomHClassEquiv ha g₂ ⟨g₁, hH⟩ =
      retractHomHClassEquiv ha g₂ ⟨g₂, _root_.Semigroup.mem_greenHClass_self g₂⟩ := by
    apply Subtype.ext
    rw [coe_retractHomHClassEquiv_apply, coe_retractHomHClassEquiv_apply, hret]
  exact congrArg Subtype.val ((retractHomHClassEquiv ha g₂).injective hEq)

/-- In any $\mathcal{H}$-class $H_g^P$ inside $\widehat{H}_f^P$ and for any
$t \in H_{\overline{f}}^T$, there exists a unique $h \in H_g^P$ with $\overline{h} = t$. -/
theorem existsUnique_mem_greenHClass_retractHom_eq {a : EndRight X} (ha : IsIdempotentElem a)
    {f g : regVariant X a} (hg : HatH ha g f) {t : localMonoidP X ha}
    (ht : t ∈ _root_.Semigroup.greenHClass (retractHom ha f)) :
    ∃! h : regVariant X a, h ∈ _root_.Semigroup.greenHClass g ∧ retractHom ha h = t := by
  have ht' : t ∈ _root_.Semigroup.greenHClass (retractHom ha g) := ht.trans hg.symm
  let h₀ := (retractHomHClassEquiv ha g).symm ⟨t, ht'⟩
  have hh₀_ret : retractHom ha h₀.1 = t :=
    congrArg Subtype.val ((retractHomHClassEquiv ha g).apply_symm_apply ⟨t, ht'⟩)
  exact ⟨h₀.1, ⟨h₀.2, hh₀_ret⟩, fun h ⟨hh, hret⟩ ↦
    eq_of_greenH_of_retractHom_eq ha (hh.trans h₀.2.symm) (hret.trans hh₀_ret.symm)⟩

private lemma greenR_and_greenL_mul_of_mem_hatHClass [Finite X] {a : EndRight X}
    (ha : IsIdempotentElem a) {f u v : regVariant X a}
    (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f))
    (hu : u ∈ hatHClass ha f) (hv : v ∈ hatHClass ha f) :
    HatH ha (u * v) f ∧ _root_.Semigroup.GreenR (u * v) u ∧ _root_.Semigroup.GreenL (u * v) v := by
  rcases _root_.Semigroup.memSubgroup_iff_isSubgroupSet_greenHClass.mp hmem with ⟨_, _, _, _, hmul,
    _⟩
  have huv_hat : HatH ha (u * v) f := by rw [hatH_iff, map_mul]; exact hmul _ hu _ hv
  have hrank_u : rank (u * v).1.val = rank u.1.val := by
    rw [← rank_retractHom ha (u * v), ← rank_retractHom ha u]
    exact (localMonoidP_greenD_iff ha).mp (huv_hat.trans hu.symm).greenD
  have hrank_v : rank (u * v).1.val = rank v.1.val := by
    rw [← rank_retractHom ha (u * v), ← rank_retractHom ha v]
    exact (localMonoidP_greenD_iff ha).mp (huv_hat.trans hv.symm).greenD
  have hSt : _root_.Semigroup.IsStable (regVariant X a) := _root_.Semigroup.isStable_of_finite
  exact ⟨huv_hat, (@hSt u v).1 ((regVariant_greenJ_iff ha).mpr hrank_u),
    (@hSt v u).2 ((regVariant_greenJ_iff ha).mpr hrank_v)⟩

/-- On a finite set `X` with idempotent $a \in T_X$, an element $f \in \mathrm{Reg}(T_X^a)$ lies
in a subgroup of `regVariant X a` iff $\overline{f} = a f a$ lies in a subgroup of
`localMonoidP X ha`. -/
theorem memSubgroup_iff_retractHom [Finite X] {a : EndRight X} (ha : IsIdempotentElem a)
    (f : regVariant X a) :
    _root_.Semigroup.MemSubgroup f ↔ _root_.Semigroup.MemSubgroup (retractHom ha f) := by
  rw [_root_.Semigroup.memSubgroup_iff_exists_idempotent_greenH,
    _root_.Semigroup.memSubgroup_iff_exists_idempotent_greenH]
  refine ⟨fun ⟨e, hfe, he⟩ ↦ ⟨retractHom ha e, hfe.map (retractHom ha), he.map (retractHom ha)⟩,
    fun ⟨eT, hfeT, heT⟩ ↦ ?_⟩
  obtain ⟨e, ⟨he_mem, he_ret⟩, he_uniq⟩ :=
    existsUnique_mem_greenHClass_retractHom_eq ha ((hatH_equivalence ha).refl f) hfeT.symm
  have he_hat : e ∈ hatHClass ha f := greenH_imp_hatH ha he_mem
  have hmemT : _root_.Semigroup.MemSubgroup (retractHom ha f) :=
    _root_.Semigroup.memSubgroup_iff_exists_idempotent_greenH.mpr ⟨eT, hfeT, heT⟩
  obtain ⟨_, hR, hL⟩ := greenR_and_greenL_mul_of_mem_hatHClass ha hmemT he_hat he_hat
  have he2_mem : e * e ∈ _root_.Semigroup.greenHClass f := ⟨hL.trans he_mem.1, hR.trans he_mem.2⟩
  have he2_ret : retractHom ha (e * e) = eT := by rw [map_mul, he_ret, heT.eq]
  exact ⟨e, he_mem.symm, he_uniq (e * e) ⟨he2_mem, he2_ret⟩⟩

/-- When $\overline{f} = a f a$ belongs to a subgroup of $T$, `hatHClass ha f` is a subsemigroup
of `regVariant X a`. -/
@[expose] def hatHClassSubsemigroup {a : EndRight X} (ha : IsIdempotentElem a) {f : regVariant X a}
    (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f)) : Subsemigroup (regVariant X a) where
  carrier := hatHClass ha f
  mul_mem' {u v} hu hv := by
    obtain ⟨_, _, _, _, hmul, _⟩ :=
      _root_.Semigroup.memSubgroup_iff_isSubgroupSet_greenHClass.mp hmem
    rw [mem_hatHClass_iff, hatH_iff, map_mul]; exact hmul _ hu _ hv
@[simp, grind =] theorem mem_hatHClassSubsemigroup_iff {a : EndRight X} (ha : IsIdempotentElem a)
    {f : regVariant X a} (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f))
      {g : regVariant X a} :
    g ∈ hatHClassSubsemigroup ha hmem ↔ HatH ha g f := by rfl

/-- Canonical idempotent of `localMonoidP X ha` in $H_{\overline{f}}^T$ when $\overline{f}$ lies in
a subgroup. -/
noncomputable def hatHClassGroupIdempotent {a : EndRight X} (ha : IsIdempotentElem a)
    {f : regVariant X a} (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f)) :
    _root_.Semigroup.IdempotentPoset (localMonoidP X ha) :=
  let hex := _root_.Semigroup.memSubgroup_iff_exists_idempotent_greenH.mp hmem
  ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
private lemma hatHClassGroupIdempotent_greenH {a : EndRight X} (ha : IsIdempotentElem a)
    {f : regVariant X a} (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f)) :
    _root_.Semigroup.GreenH (retractHom ha f) (hatHClassGroupIdempotent ha hmem).val :=
  (Classical.choose_spec (_root_.Semigroup.memSubgroup_iff_exists_idempotent_greenH.mp hmem)).1
private lemma retractHom_eq_hatHClassGroupIdempotent_of_isIdempotentElem {a : EndRight X}
    (ha : IsIdempotentElem a) {f e : regVariant X a}
    (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f)) (he_hat : HatH ha e f)
    (he_idem : IsIdempotentElem e) :
    retractHom ha e = (hatHClassGroupIdempotent ha hmem).val :=
  _root_.Semigroup.eq_of_mem_greenHClass_of_isIdempotentElem
    (hatHClassGroupIdempotent ha hmem).isIdempotent
    (he_hat.trans (hatHClassGroupIdempotent_greenH ha hmem)) (he_idem.map (retractHom ha))
private lemma mul_mul_self_eq_of_hatH_idempotents [Finite X] {a : EndRight X}
    (ha : IsIdempotentElem a) {f e₁ e₂ : regVariant X a}
    (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f))
    (h₁ : HatH ha e₁ f ∧ IsIdempotentElem e₁) (h₂ : HatH ha e₂ f ∧ IsIdempotentElem e₂) :
    e₁ * e₂ * e₁ = e₁ := by
  obtain ⟨he₁₂_hat, hR₁₂, _⟩ := greenR_and_greenL_mul_of_mem_hatHClass ha hmem h₁.1 h₂.1
  obtain ⟨_, hR_aba, hL_aba⟩ := greenR_and_greenL_mul_of_mem_hatHClass ha hmem he₁₂_hat h₁.1
  have haba_H : _root_.Semigroup.GreenH (e₁ * e₂ * e₁) e₁ := ⟨hL_aba, hR_aba.trans hR₁₂⟩
  have he₁_ret := retractHom_eq_hatHClassGroupIdempotent_of_isIdempotentElem ha hmem h₁.1 h₁.2
  have he₂_ret := retractHom_eq_hatHClassGroupIdempotent_of_isIdempotentElem ha hmem h₂.1 h₂.2
  have haba_ret : retractHom ha (e₁ * e₂ * e₁) = retractHom ha e₁ := by
    rw [map_mul, map_mul, he₁_ret, he₂_ret, (hatHClassGroupIdempotent ha hmem).isIdempotent.eq,
      (hatHClassGroupIdempotent ha hmem).isIdempotent.eq]
  exact eq_of_greenH_of_retractHom_eq ha haba_H haba_ret

/-- On a finite set `X`, when $\overline{f}$ lies in a subgroup of $T$, the idempotents of
`hatHClass ha f` form a subsemigroup of `regVariant X a`. -/
def hatHIdempotentSubsemigroup [Finite X] {a : EndRight X} (ha : IsIdempotentElem a)
    {f : regVariant X a} (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f)) :
    Subsemigroup (regVariant X a) where
  carrier := {e : regVariant X a | HatH ha e f ∧ IsIdempotentElem e}
  mul_mem' {e₁ e₂} h₁ h₂ := by
    refine ⟨(greenR_and_greenL_mul_of_mem_hatHClass ha hmem h₁.1 h₂.1).1, ?_⟩
    change (e₁ * e₂) * (e₁ * e₂) = e₁ * e₂
    rw [← mul_assoc (e₁ * e₂) e₁ e₂, mul_mul_self_eq_of_hatH_idempotents ha hmem h₁ h₂]
@[simp, grind =] theorem mem_hatHIdempotentSubsemigroup_iff [Finite X] {a : EndRight X}
    (ha : IsIdempotentElem a) {f : regVariant X a}
    (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f)) {e : regVariant X a} :
    e ∈ hatHIdempotentSubsemigroup ha hmem ↔ HatH ha e f ∧ IsIdempotentElem e := by rfl
/-- `hatHIdempotentSubsemigroup ha hmem` is a rectangular band ($e_1 e_2 e_1 = e_1$). -/
theorem isRectangularBand_hatHIdempotentSubsemigroup [Finite X] {a : EndRight X}
    (ha : IsIdempotentElem a) {f : regVariant X a}
    (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f)) :
    _root_.Semigroup.IsRectangularBand (hatHIdempotentSubsemigroup ha hmem) := fun e₁ e₂ ↦
  Subtype.ext (mul_mul_self_eq_of_hatH_idempotents ha hmem e₁.2 e₂.2)

/-- **Dolinka–East Rectangular-Group Decomposition**: when $\overline{f}$ lies in a subgroup of
$T$, `hatHClassSubsemigroup ha hmem` is canonically isomorphic via $(e, g) \mapsto e g e$ to the
direct product of the rectangular band `hatHIdempotentSubsemigroup ha hmem` and the maximal
subgroup $H_{e_T}^T$. -/
noncomputable def hatHClassMulEquivProd [Finite X] {a : EndRight X} (ha : IsIdempotentElem a)
    {f : regVariant X a} (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f)) :
    hatHClassSubsemigroup ha hmem ≃*
      hatHIdempotentSubsemigroup ha hmem ×
        _root_.Semigroup.IdempotentPoset.MaximalSubgroup (hatHClassGroupIdempotent ha hmem) := by
  let eT := hatHClassGroupIdempotent ha hmem
  have heT_H := hatHClassGroupIdempotent_greenH ha hmem
  have hg_hat : ∀ g : _root_.Semigroup.IdempotentPoset.MaximalSubgroup eT,
      (g.val : regVariant X a) ∈ hatHClass ha f := fun g ↦ by
    rw [mem_hatHClass_iff, hatH_iff, retractHom_coe]; exact g.mem.trans heT_H.symm
  have hege_H_ret : ∀ (e : hatHIdempotentSubsemigroup ha hmem)
      (g : _root_.Semigroup.IdempotentPoset.MaximalSubgroup eT),
      (e.1 * (g.val : regVariant X a) * e.1) ∈ _root_.Semigroup.greenHClass e.1 ∧
      retractHom ha (e.1 * (g.val : regVariant X a) * e.1) = g.val := fun e g ↦ by
    obtain ⟨heg_hat, hR_eg, _⟩ :=
      greenR_and_greenL_mul_of_mem_hatHClass ha hmem e.2.1 (hg_hat g)
    obtain ⟨_, hR_ege, hL_ege⟩ := greenR_and_greenL_mul_of_mem_hatHClass ha hmem heg_hat e.2.1
    have he_ret := retractHom_eq_hatHClassGroupIdempotent_of_isIdempotentElem ha hmem e.2.1 e.2.2
    refine ⟨⟨hL_ege, hR_ege.trans hR_eg⟩, ?_⟩
    rw [map_mul, map_mul, he_ret, retractHom_coe]
    change (1 * g * 1 : _root_.Semigroup.IdempotentPoset.MaximalSubgroup eT).val = g.val
    rw [one_mul, mul_one]
  let idempOf : hatHClassSubsemigroup ha hmem → hatHIdempotentSubsemigroup ha hmem := fun u ↦ by
    have heT_u : eT.val ∈ _root_.Semigroup.greenHClass (retractHom ha u.1) :=
      heT_H.symm.trans u.2.symm
    let eu := (retractHomHClassEquiv ha u.1).symm ⟨eT.val, heT_u⟩
    have heu_ret : retractHom ha eu.1 = eT.val :=
      congrArg Subtype.val ((retractHomHClassEquiv ha u.1).apply_symm_apply ⟨eT.val, heT_u⟩)
    have heu_hat : HatH ha eu.1 f := (greenH_imp_hatH ha eu.2).trans u.2
    obtain ⟨_, hR, hL⟩ := greenR_and_greenL_mul_of_mem_hatHClass ha hmem heu_hat heu_hat
    have heu2_ret : retractHom ha (eu.1 * eu.1) = retractHom ha eu.1 := by
      rw [map_mul, heu_ret, eT.isIdempotent.eq]
    have heu_idem : IsIdempotentElem eu.1 :=
      show eu.1 * eu.1 = eu.1 from eq_of_greenH_of_retractHom_eq ha ⟨hL, hR⟩ heu2_ret
    exact ⟨eu.1, heu_hat, heu_idem⟩
  refine
    { toFun := fun u ↦ (idempOf u, ⟨retractHom ha u.1, u.2.trans heT_H⟩)
      invFun := fun p ↦ ⟨p.1.1 * (p.2.val : regVariant X a) * p.1.1,
        (greenH_imp_hatH ha (hege_H_ret p.1 p.2).1).trans p.1.2.1⟩
      left_inv := fun u ↦ Subtype.ext <| by
        let eu := idempOf u
        have hu_eu : _root_.Semigroup.GreenH eu.1 u.1 :=
          ((retractHomHClassEquiv ha u.1).symm ⟨eT.val, heT_H.symm.trans u.2.symm⟩).2
        obtain ⟨hege_H, hege_ret⟩ := hege_H_ret eu ⟨retractHom ha u.1, u.2.trans heT_H⟩
        exact eq_of_greenH_of_retractHom_eq ha (hege_H.trans hu_eu) hege_ret
      right_inv := fun ⟨e, g⟩ ↦ Prod.ext
        (Subtype.ext <| by
          let u : hatHClassSubsemigroup ha hmem :=
            ⟨e.1 * (g.val : regVariant X a) * e.1,
              (greenH_imp_hatH ha (hege_H_ret e g).1).trans e.2.1⟩
          have hu_e : (idempOf u).1 ∈ _root_.Semigroup.greenHClass e.1 :=
            (((retractHomHClassEquiv ha u.1).symm _).2).trans (hege_H_ret e g).1
          exact _root_.Semigroup.eq_of_mem_greenHClass_of_isIdempotentElem
            e.2.2 hu_e (idempOf u).2.2)
        (_root_.Semigroup.IdempotentPoset.MaximalSubgroup.ext (hege_H_ret e g).2)
      map_mul' := fun u₁ u₂ ↦ Prod.ext
        (Subtype.ext <| by
          obtain ⟨_, hR_u, hL_u⟩ := greenR_and_greenL_mul_of_mem_hatHClass ha hmem u₁.2 u₂.2
          obtain ⟨_, hR_e, hL_e⟩ := greenR_and_greenL_mul_of_mem_hatHClass ha hmem
            (idempOf u₁).2.1 (idempOf u₂).2.1
          have hH₁ : _root_.Semigroup.GreenH (idempOf u₁).1 u₁.1 :=
            ((retractHomHClassEquiv ha u₁.1).symm _).2
          have hH₂ : _root_.Semigroup.GreenH (idempOf u₂).1 u₂.1 :=
            ((retractHomHClassEquiv ha u₂.1).symm _).2
          have hH₁₂ : _root_.Semigroup.GreenH (idempOf (u₁ * u₂)).1 (u₁ * u₂).1 :=
            ((retractHomHClassEquiv ha (u₁ * u₂).1).symm _).2
          have hmem_H : (idempOf (u₁ * u₂)).1 ∈
              _root_.Semigroup.greenHClass ((idempOf u₁ * idempOf u₂).1) :=
            ⟨hH₁₂.1.trans (hL_u.trans (hH₂.symm.1.trans hL_e.symm)),
              hH₁₂.2.trans (hR_u.trans (hH₁.symm.2.trans hR_e.symm))⟩
          exact _root_.Semigroup.eq_of_mem_greenHClass_of_isIdempotentElem
            (idempOf u₁ * idempOf u₂).2.2 hmem_H (idempOf (u₁ * u₂)).2.2)
        (_root_.Semigroup.IdempotentPoset.MaximalSubgroup.ext (map_mul (retractHom ha) u₁.1 u₂.1)) }
/-- On a finite set `X` with idempotent $a \in T_X$, whenever $\overline{f}$ lies in a subgroup of
$T$, `hatHClassSubsemigroup ha hmem` is a rectangular group. -/
theorem isRectangularGroup_hatHClassSubsemigroup [Finite X] {a : EndRight X}
    (ha : IsIdempotentElem a) {f : regVariant X a}
    (hmem : _root_.Semigroup.MemSubgroup (retractHom ha f)) :
    IsRectangularGroup (hatHClassSubsemigroup ha hmem) :=
  ⟨hatHIdempotentSubsemigroup ha hmem,
    _root_.Semigroup.IdempotentPoset.MaximalSubgroup (hatHClassGroupIdempotent ha hmem),
    inferInstance, inferInstance, isRectangularBand_hatHIdempotentSubsemigroup ha hmem,
    ⟨hatHClassMulEquivProd ha hmem⟩⟩
end GreenAndHatRelations

/-! ### 6. Concrete Non-Vacuity and Separation Witness on `Fin 4` -/

section ConcreteWitness
/-- Idempotent sandwich transformation $a = (0, 1, 2, 2) \in T_4$ of rank $3$. -/
@[expose] def finFourIdemSandwich : EndRight (Fin 4) :=
  _root_.Semigroup.EndRight.of (Fin 4) ![0, 1, 2, 2]
lemma finFourIdemSandwich_def :
    finFourIdemSandwich = _root_.Semigroup.EndRight.of (Fin 4) ![0, 1, 2, 2] := by rfl
/-- `finFourIdemSandwich` is idempotent in `EndRight (Fin 4)`. -/
theorem isIdempotentElem_finFourIdemSandwich : IsIdempotentElem finFourIdemSandwich := by
  rw [finFourIdemSandwich_def]; apply _root_.Semigroup.EndRight.ext; intro x; fin_cases x <;> rfl
/-- `finFourIdemSandwich` has rank $3$. -/
@[simp] theorem rank_finFourIdemSandwich : rank finFourIdemSandwich = 3 := by
  rw [rank_eq_finset_card, finFourIdemSandwich_def, of_unop]; decide
/-- First regular witness $f = (0, 1, 2, 2) \in \mathrm{Reg}(T_4^a)$. -/
@[expose] def finFourRegWitnessLeft : regVariant (Fin 4) finFourIdemSandwich :=
  ⟨⟨finFourIdemSandwich⟩, mem_regVariant_iff_rank.mpr <| by
    have h : finFourIdemSandwich * finFourIdemSandwich * finFourIdemSandwich =
        finFourIdemSandwich := by
      rw [isIdempotentElem_finFourIdemSandwich.eq, isIdempotentElem_finFourIdemSandwich.eq]
    rw [h]⟩
/-- Second regular witness $g = (0, 1, 3, 3) \in \mathrm{Reg}(T_4^a)$. -/
@[expose] def finFourRegWitnessRight : regVariant (Fin 4) finFourIdemSandwich :=
  ⟨⟨_root_.Semigroup.EndRight.of (Fin 4) ![0, 1, 3, 3]⟩, mem_regVariant_iff_rank.mpr <| by
    have hmul : finFourIdemSandwich * _root_.Semigroup.EndRight.of (Fin 4) ![0, 1, 3, 3] *
        finFourIdemSandwich = finFourIdemSandwich := by
      rw [finFourIdemSandwich_def]
      apply _root_.Semigroup.EndRight.ext; intro x; fin_cases x <;> rfl
    rw [hmul, rank_finFourIdemSandwich, rank_eq_finset_card, of_unop]; decide⟩
/-- `finFourRegWitnessLeft` and `finFourRegWitnessRight` are distinct elements of
`regVariant (Fin 4) finFourIdemSandwich`. -/
theorem finFourRegWitnessLeft_ne_right : finFourRegWitnessLeft ≠ finFourRegWitnessRight := by
  intro h
  have hval : finFourRegWitnessLeft.1.val = finFourRegWitnessRight.1.val :=
    congrArg (fun k : regVariant (Fin 4) finFourIdemSandwich ↦ k.1.val) h
  change finFourIdemSandwich = _root_.Semigroup.EndRight.of (Fin 4) ![0, 1, 3, 3] at hval
  rw [finFourIdemSandwich_def] at hval
  exact absurd (congrArg (fun k : EndRight (Fin 4) ↦ k.unop 2) hval : (2 : Fin 4) = 3) (by decide)
/-- `regVariant (Fin 4) finFourIdemSandwich` is `[Nontrivial]`. -/
instance instNontrivialRegVariantFinFourIdemSandwich :
    Nontrivial (regVariant (Fin 4) finFourIdemSandwich) :=
  ⟨⟨finFourRegWitnessLeft, finFourRegWitnessRight, finFourRegWitnessLeft_ne_right⟩⟩
/-- Both witnesses map to the same compressed element under `retractHom`. -/
theorem retractHom_finFourRegWitnessLeft_eq_right :
    retractHom isIdempotentElem_finFourIdemSandwich finFourRegWitnessLeft =
      retractHom isIdempotentElem_finFourIdemSandwich finFourRegWitnessRight := by
  apply Subtype.ext; apply Subtype.ext; apply Variant.ext
  rw [val_coe_retractHom, val_coe_retractHom]
  change finFourIdemSandwich * finFourIdemSandwich * finFourIdemSandwich =
    finFourIdemSandwich * _root_.Semigroup.EndRight.of (Fin 4) ![0, 1, 3, 3] * finFourIdemSandwich
  rw [finFourIdemSandwich_def]; apply _root_.Semigroup.EndRight.ext; intro x; fin_cases x <;> rfl
/-- On $T_4^a$ with $a = (0, 1, 2, 2)$, `finFourRegWitnessLeft` and `finFourRegWitnessRight` are
$\widehat{\mathcal{H}}$-related (`HatH`) yet not $\mathcal{H}$-related (`¬ GreenH`). -/
theorem hatH_and_not_greenH_finFourRegWitness :
    HatH isIdempotentElem_finFourIdemSandwich finFourRegWitnessLeft finFourRegWitnessRight ∧
      ¬ _root_.Semigroup.GreenH finFourRegWitnessLeft finFourRegWitnessRight := by
  refine ⟨?_, fun hH ↦ finFourRegWitnessLeft_ne_right
    (eq_of_greenH_of_retractHom_eq isIdempotentElem_finFourIdemSandwich hH
      retractHom_finFourRegWitnessLeft_eq_right)⟩
  rw [hatH_iff, retractHom_finFourRegWitnessLeft_eq_right]
end ConcreteWitness
end EndRight
end Semigroup

end PaperLib
