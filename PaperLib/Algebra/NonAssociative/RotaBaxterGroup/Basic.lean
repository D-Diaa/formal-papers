module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Relative Rota--Baxter Groups, Rota--Baxter Groups, and Descendent Groups

This module develops the foundations of **relative Rota--Baxter groups** $(H, G, \phi, R)$ and
**Rota--Baxter groups** $(G, R)$ unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), following Guo--Lang--Sheng, Bardakov--Gubarev,
Jiang--Sheng--Zhu, and Rathee--Singh:

- `PaperLib.RotaBaxter.RelRotaBaxterGroup H G`: a group homomorphism `act : G →* MulAut H`
  ($\phi$) together with a map `toFun : H → G` ($R$) satisfying
  $R(h_1) R(h_2) = R(h_1 \phi_{R(h_1)}(h_2))$ for all $h_1, h_2 \in H$.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.IsTrivial`: triviality of the action $\phi = 1$,
  under which $R : H \to G$ is a group homomorphism, together with the converse criterion when
  $R$ is a group isomorphism.
- `PaperLib.RotaBaxter.RotaBaxterGroup G`: ordinary Rota--Baxter groups $(G, R)$ satisfying
  $R(x) R(y) = R(x R(x) y R(x)^{-1})$, canonically embedded into
  `PaperLib.RotaBaxter.RelRotaBaxterGroup G G` via the adjoint conjugation action.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Descendent R`: the descendent group
  $H^{(\circ_R)}$ with operation $h_1 \circ_R h_2 = h_1 \phi_{R(h_1)}(h_2)$, for which
  $R : H^{(\circ_R)} \to G$ is a group homomorphism with subgroup image `R.rangeSubgroup`.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Equiv`: bundled homomorphisms $(\psi, \eta)$ and
  isomorphisms of relative Rota--Baxter groups, embeddings, surjectivity, and direct products
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.prod`.
- Canonical non-degenerate realizations: exact group factorizations (`ofComplement`), opposite
  groups (`opposite`), and upper triangular $2 \times 2$ matrices (`upperTriangularTwoRB`).

## Main definitions

- `PaperLib.RotaBaxter.RelRotaBaxterGroup`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.IsTrivial`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.IsTrivial.toMonoidHom`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.ofMonoidHom`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.trivial`.
- `PaperLib.RotaBaxter.RotaBaxterGroup`,
  `PaperLib.RotaBaxter.RotaBaxterGroup.toRelRotaBaxterGroup`.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Descendent`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Descendent.instGroup`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.descendentHom`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.rangeSubgroup`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.IsBijective`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.IsBijective.descendentMulEquiv`.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.id`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.comp`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.IsEmbedding`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.IsSurjective`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.toDescendentHom`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Equiv`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Equiv.ofBijective`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.prod`.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.ofComplement`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.opposite`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.upperTriangularTwo`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.upperTriangularTwoRB`.

## Main results

- `PaperLib.RotaBaxter.RelRotaBaxterGroup.map_mul_act`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.map_one`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.isTrivial_iff`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.isTrivial_of_bijective_monoidHom`.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.mem_rangeSubgroup`: subgroup characterization of the
  image of a relative Rota--Baxter operator.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.not_isTrivial_upperTriangularTwoRB_real`: non-vacuity
  and non-triviality witness on `upperTriangularTwoRB ℝ`.

## References

- L. Guo, *An Introduction to Rota--Baxter Algebra*, Surveys of Modern Mathematics,
  International Press, 2012.
- L. Guo, H. Lang, and Y. Sheng, *Integration and geometrization of Rota--Baxter Lie algebras*,
  Adv. Math. **387** (2021), 107834, `doi:10.1016/j.aim.2021.107834`.
- V. G. Bardakov and V. Gubarev, *Rota--Baxter groups, skew left braces, and the Yang--Baxter
  equation*, J. Algebra **596** (2022), 328--351, `doi:10.1016/j.jalgebra.2021.12.036`.
- J. Jiang, Y. Sheng, and C. Zhu, *Lie theory and cohomology of relative Rota--Baxter operators*,
  J. Lond. Math. Soc. (2024), `doi:10.1112/jlms.12863`.
- N. Rathee and M. Singh, *Relative Rota--Baxter groups and skew left braces*, Forum Math.
  (2024), `doi:10.1515/forum-2024-0020`.

## Tags

relative Rota-Baxter group, Rota-Baxter group, descendent group, group factorization
-/

public section

namespace PaperLib.RotaBaxter

section RelRotaBaxterGroupDefs

/-- A **relative Rota--Baxter group** is a quadruple $(H, G, \phi, R)$ consisting of groups $H$ and
$G$, a group homomorphism $\phi : G \to^* \mathrm{MulAut}(H)$, and a map $R : H \to G$ satisfying
$R(h_1) R(h_2) = R(h_1 \cdot \phi_{R(h_1)}(h_2))$ for all $h_1, h_2 \in H$. -/
structure RelRotaBaxterGroup (H G : Type*) [Group H] [Group G] where
  /-- Group action $\phi : G \to^* \mathrm{MulAut}(H)$. -/
  act : G →* MulAut H
  /-- Underlying relative Rota--Baxter operator $R : H \to G$. -/
  toFun : H → G
  /-- Relative Rota--Baxter identity $R(h_1) R(h_2) = R(h_1 \phi_{R(h_1)}(h_2))$. -/
  map_mul_act' : ∀ h₁ h₂ : H, toFun h₁ * toFun h₂ = toFun (h₁ * act (toFun h₁) h₂)

namespace RelRotaBaxterGroup

variable {H G : Type*} [Group H] [Group G]

/-- Function coercion for `RelRotaBaxterGroup H G`. -/
instance instCoeFun : CoeFun (RelRotaBaxterGroup H G) (fun _ ↦ H → G) where
  coe R := R.toFun

@[ext]
theorem ext {R₁ R₂ : RelRotaBaxterGroup H G} (hact : R₁.act = R₂.act)
    (hfun : ∀ h : H, R₁ h = R₂ h) : R₁ = R₂ := by
  cases R₁
  cases R₂
  congr
  exact funext hfun

@[simp]
theorem toFun_mk (act : G →* MulAut H) (toFun : H → G)
    (h : ∀ h₁ h₂ : H, toFun h₁ * toFun h₂ = toFun (h₁ * act (toFun h₁) h₂)) :
    (mk act toFun h).toFun = toFun :=
  rfl

/-- Applying a relative Rota--Baxter operator obeys $R(h_1) R(h_2) = R(h_1 \phi_{R(h_1)}(h_2))$. -/
theorem map_mul_act (R : RelRotaBaxterGroup H G) (h₁ h₂ : H) :
    R h₁ * R h₂ = R (h₁ * R.act (R h₁) h₂) :=
  R.map_mul_act' h₁ h₂

/-- Every relative Rota--Baxter operator preserves the identity element: $R(1) = 1$. -/
@[simp, grind =]
theorem map_one (R : RelRotaBaxterGroup H G) : R 1 = 1 := by
  have h := R.map_mul_act 1 1
  rw [MulEquiv.map_one, mul_one] at h
  exact mul_left_cancel (a := R 1) (by rw [h, mul_one])

/-- A relative Rota--Baxter group $(H, G, \phi, R)$ is **trivial** if $\phi : G \to \mathrm{Aut}(H)$
is the trivial homomorphism. -/
@[expose] def IsTrivial (R : RelRotaBaxterGroup H G) : Prop :=
  R.act = 1

theorem isTrivial_def (R : RelRotaBaxterGroup H G) : R.IsTrivial = (R.act = 1) := rfl

@[grind =]
theorem isTrivial_iff (R : RelRotaBaxterGroup H G) :
    R.IsTrivial ↔ ∀ (g : G) (h : H), R.act g h = h := by
  rw [isTrivial_def]
  constructor
  · intro h g x
    rw [h, MonoidHom.one_apply, MulAut.one_apply]
  · intro h
    ext g x
    exact h g x

/-- If $(H, G, \phi, R)$ is trivial, then $R$ is a group homomorphism. -/
@[expose] def IsTrivial.toMonoidHom {R : RelRotaBaxterGroup H G} (hR : R.IsTrivial) : H →* G where
  toFun := R
  map_one' := R.map_one
  map_mul' h₁ h₂ := by
    rw [R.map_mul_act, (R.isTrivial_iff.mp hR) (R h₁) h₂]

@[simp, grind =]
theorem IsTrivial.toMonoidHom_apply {R : RelRotaBaxterGroup H G} (hR : R.IsTrivial) (h : H) :
    hR.toMonoidHom h = R h :=
  rfl

/-- Any group homomorphism $f : H \to* G$ determines a trivial relative Rota--Baxter group. -/
@[expose] def ofMonoidHom (f : H →* G) : RelRotaBaxterGroup H G where
  act := 1
  toFun := f
  map_mul_act' h₁ h₂ := by simp [map_mul]

theorem ofMonoidHom_def (f : H →* G) :
    ofMonoidHom f =
      { act := 1, toFun := f, map_mul_act' := fun h₁ h₂ ↦ by simp [map_mul] } :=
  rfl

@[simp, grind =]
theorem ofMonoidHom_apply (f : H →* G) (h : H) : ofMonoidHom f h = f h := rfl

@[simp, grind =]
theorem ofMonoidHom_act (f : H →* G) : (ofMonoidHom f).act = 1 := rfl

theorem ofMonoidHom_isTrivial (f : H →* G) : (ofMonoidHom f).IsTrivial := rfl

/-- If $R : H \to G$ is both a group isomorphism and a relative Rota--Baxter operator, then
$(H, G, \phi, R)$ is trivial. -/
theorem isTrivial_of_bijective_monoidHom (R : RelRotaBaxterGroup H G) (f : H ≃* G)
    (hf : ∀ h : H, R h = f h) : R.IsTrivial := by
  rw [isTrivial_iff]
  intro g h
  obtain ⟨x, rfl⟩ := f.surjective g
  have hmul := R.map_mul_act x h
  rw [hf x, hf h, hf (x * R.act (f x) h), ← map_mul] at hmul
  exact mul_left_cancel (f.injective hmul).symm

variable (H G) in
/-- Canonical trivial relative Rota--Baxter group $(H, G, 1, 1)$. -/
@[expose] def trivial : RelRotaBaxterGroup H G :=
  ofMonoidHom (1 : H →* G)

@[simp, grind =]
theorem trivial_apply (h : H) : trivial H G h = 1 := rfl

@[simp, grind =]
theorem trivial_act : (trivial H G).act = 1 := rfl

theorem trivial_isTrivial : (trivial H G).IsTrivial := rfl

end RelRotaBaxterGroup

/-- A **Rota--Baxter group** is a group $G$ equipped with a map $R : G \to G$ satisfying
$R(x) R(y) = R(x R(x) y R(x)^{-1})$ for all $x, y \in G$. -/
structure RotaBaxterGroup (G : Type*) [Group G] where
  /-- Underlying Rota--Baxter operator $R : G \to G$. -/
  toFun : G → G
  /-- Rota--Baxter identity $R(x) R(y) = R(x R(x) y R(x)^{-1})$. -/
  map_mul_conj' : ∀ x y : G, toFun x * toFun y = toFun (x * toFun x * y * (toFun x)⁻¹)

namespace RotaBaxterGroup

variable {G : Type*} [Group G]

/-- Function coercion from a Rota--Baxter group structure on `G` to its underlying operator
`G → G`. -/
instance instFunLike : FunLike (RotaBaxterGroup G) G G where
  coe R := R.toFun
  coe_injective := by
    intro R₁ R₂ h
    cases R₁
    cases R₂
    congr

@[ext]
theorem ext {R₁ R₂ : RotaBaxterGroup G} (h : ∀ x : G, R₁ x = R₂ x) : R₁ = R₂ :=
  DFunLike.ext R₁ R₂ h

@[simp, grind =]
theorem coe_mk (toFun : G → G)
    (h : ∀ x y : G, toFun x * toFun y = toFun (x * toFun x * y * (toFun x)⁻¹)) :
    ⇑(mk toFun h) = toFun :=
  rfl

/-- The Rota--Baxter identity $R(x) R(y) = R(x R(x) y R(x)^{-1})$. -/
theorem map_mul_conj (R : RotaBaxterGroup G) (x y : G) :
    R x * R y = R (x * R x * y * (R x)⁻¹) :=
  R.map_mul_conj' x y

/-- Every Rota--Baxter group $(G, R)$ is a relative Rota--Baxter group $(G, G, \mathrm{Ad}, R)$
under the adjoint conjugation action. -/
@[expose] def toRelRotaBaxterGroup (R : RotaBaxterGroup G) : RelRotaBaxterGroup G G where
  act := MulAut.conj
  toFun := R
  map_mul_act' x y := by
    simpa only [MulAut.conj_apply, mul_assoc] using R.map_mul_conj x y

@[simp, grind =]
theorem toRelRotaBaxterGroup_apply (R : RotaBaxterGroup G) (x : G) :
    R.toRelRotaBaxterGroup x = R x :=
  rfl

@[simp, grind =]
theorem toRelRotaBaxterGroup_act (R : RotaBaxterGroup G) :
    R.toRelRotaBaxterGroup.act = MulAut.conj :=
  rfl

end RotaBaxterGroup

end RelRotaBaxterGroupDefs

section DescendentGroup

namespace RelRotaBaxterGroup

variable {H G : Type*} [Group H] [Group G] (R : RelRotaBaxterGroup H G)

/-- Type wrapper equipping $H$ with the **descendent group** operation
$h_1 \circ_R h_2 = h_1 \phi_{R(h_1)}(h_2)$. -/
structure Descendent (R : RelRotaBaxterGroup H G) where
  /-- Wrap an element of $H$ into `Descendent R`. -/
  of ::
  /-- Unwrap an element of `Descendent R` back to $H$. -/
  val : H

namespace Descendent

variable {R}

@[ext]
theorem ext {x y : Descendent R} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

variable (R) in
/-- Equivalence between `Descendent R` and the underlying type $H$. -/
@[expose] def equiv : Descendent R ≃ H :=
  ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem equiv_apply (x : Descendent R) : equiv R x = x.val := rfl

@[simp, grind =]
theorem equiv_symm_apply (h : H) : (equiv R).symm h = of h := rfl

/-- Group structure on `Descendent R` with $x \circ_R y = x \phi_{R(x)}(y)$. -/
instance instGroup : Group (Descendent R) where
  one := of 1
  mul x y := of (x.val * R.act (R x.val) y.val)
  inv x := of (R.act (R x.val)⁻¹ x.val⁻¹)
  mul_assoc x y z := ext (by
    change (x.val * R.act (R x.val) y.val) *
        R.act (R (x.val * R.act (R x.val) y.val)) z.val =
      x.val * R.act (R x.val) (y.val * R.act (R y.val) z.val)
    rw [← R.map_mul_act x.val y.val, map_mul, MulAut.mul_apply, map_mul, mul_assoc])
  one_mul x := ext (by
    change (1 : H) * R.act (R 1) x.val = x.val
    rw [R.map_one, MonoidHom.map_one, MulAut.one_apply, one_mul])
  mul_one x := ext (by
    change x.val * R.act (R x.val) 1 = x.val
    rw [MulEquiv.map_one, mul_one])
  inv_mul_cancel x := ext (by
    change R.act (R x.val)⁻¹ x.val⁻¹ * R.act (R (R.act (R x.val)⁻¹ x.val⁻¹)) x.val = 1
    have hinv : R (R.act (R x.val)⁻¹ x.val⁻¹) = (R x.val)⁻¹ := by
      apply mul_left_cancel (a := R x.val)
      rw [R.map_mul_act, MonoidHom.map_inv, MulAut.apply_inv_self, mul_inv_cancel, R.map_one,
        mul_inv_cancel]
    rw [hinv, ← MulEquiv.map_mul, inv_mul_cancel, MulEquiv.map_one])

@[simp, grind =]
theorem val_one : (1 : Descendent R).val = 1 := rfl

@[simp, grind =]
theorem val_mul (x y : Descendent R) : (x * y).val = x.val * R.act (R x.val) y.val := rfl

@[simp, grind =]
theorem val_inv (x : Descendent R) : x⁻¹.val = R.act (R x.val)⁻¹ x.val⁻¹ := rfl

/-- `Descendent R` is nontrivial whenever $H$ is nontrivial. -/
instance instNontrivial [Nontrivial H] : Nontrivial (Descendent R) :=
  (equiv R).symm.injective.nontrivial

/-- `Descendent R` is finite whenever $H$ is finite. -/
instance instFinite [Finite H] : Finite (Descendent R) :=
  Finite.of_equiv H (equiv R).symm

/-- `Fintype` structure on `Descendent R` inherited from $H$. -/
instance instFintype [Fintype H] : Fintype (Descendent R) :=
  Fintype.ofEquiv H (equiv R).symm

end Descendent

/-- The relative Rota--Baxter map viewed as a group homomorphism `Descendent R →* G`. -/
@[expose] def descendentHom : Descendent R →* G where
  toFun x := R x.val
  map_one' := R.map_one
  map_mul' x y := (R.map_mul_act x.val y.val).symm

theorem descendentHom_def : descendentHom R =
    { toFun := fun x ↦ R x.val
      map_one' := R.map_one
      map_mul' := fun x y ↦ (R.map_mul_act x.val y.val).symm } :=
  rfl

@[simp, grind =]
theorem descendentHom_apply (x : Descendent R) : descendentHom R x = R x.val := rfl

/-- The image $R(H)$ of a relative Rota--Baxter operator is a subgroup of $G$. -/
@[expose] def rangeSubgroup : _root_.Subgroup G := (descendentHom R).range

theorem rangeSubgroup_def : rangeSubgroup R = (descendentHom R).range := rfl

@[grind =]
theorem mem_rangeSubgroup {g : G} : g ∈ rangeSubgroup R ↔ ∃ h : H, R h = g := by
  rw [rangeSubgroup_def, MonoidHom.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, hx⟩, fun ⟨h, hh⟩ ↦ ⟨Descendent.of h, hh⟩⟩

/-- A relative Rota--Baxter group is **bijective** if its operator $R : H \to G$ is bijective. -/
@[expose] def IsBijective : Prop := Function.Bijective R

theorem isBijective_def : R.IsBijective = Function.Bijective R := rfl

@[simp, grind =]
theorem isBijective_iff : R.IsBijective ↔ Function.Bijective R := Iff.rfl

/-- For a bijective relative Rota--Baxter group, `descendentHom` upgrades to a group isomorphism
`Descendent R ≃* G`. -/
@[expose] noncomputable def IsBijective.descendentMulEquiv {R : RelRotaBaxterGroup H G}
    (hR : R.IsBijective) : Descendent R ≃* G :=
  MulEquiv.ofBijective (descendentHom R)
    ⟨fun _ _ hxy ↦ Descendent.ext (hR.1 hxy), fun g ↦ let ⟨h, hh⟩ := hR.2 g; ⟨Descendent.of h, hh⟩⟩

@[simp, grind =]
theorem IsBijective.descendentMulEquiv_apply {R : RelRotaBaxterGroup H G} (hR : R.IsBijective)
    (x : Descendent R) :
    hR.descendentMulEquiv x = R x.val :=
  rfl

end RelRotaBaxterGroup

end DescendentGroup

section MorphismsAndProducts

namespace RelRotaBaxterGroup

variable {H G K L M N P Q : Type*}
  [Group H] [Group G] [Group K] [Group L] [Group M] [Group N] [Group P] [Group Q]

/-- A **homomorphism of relative Rota--Baxter groups** $(\psi, \eta) : R \to S$ consists of group
homomorphisms $\psi : H \to* K$ and $\eta : G \to* L$ intertwining $R, S$ and the actions:
$\eta(R(h)) = S(\psi(h))$ and $\psi(\phi_g(h)) = \varphi_{\eta(g)}(\psi(h))$. -/
@[ext]
structure Hom (R : RelRotaBaxterGroup H G) (S : RelRotaBaxterGroup K L) where
  /-- Group homomorphism on the acting domain groups $H \to* K$. -/
  fst : H →* K
  /-- Group homomorphism on the codomain acting groups $G \to* L$. -/
  snd : G →* L
  /-- Compatibility with the relative Rota--Baxter operators: $\eta(R(h)) = S(\psi(h))$. -/
  map_rb' : ∀ h : H, snd (R h) = S (fst h)
  /-- Compatibility with the actions: $\psi(\phi_g(h)) = \varphi_{\eta(g)}(\psi(h))$. -/
  map_act' : ∀ (g : G) (h : H), fst (R.act g h) = S.act (snd g) (fst h)

namespace Hom

variable {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L}
  {T : RelRotaBaxterGroup M N} {U : RelRotaBaxterGroup P Q}

@[simp, grind =]
theorem map_rb (f : Hom R S) (h : H) : f.snd (R h) = S (f.fst h) := f.map_rb' h

@[simp, grind =]
theorem map_act (f : Hom R S) (g : G) (h : H) :
    f.fst (R.act g h) = S.act (f.snd g) (f.fst h) :=
  f.map_act' g h

/-- Identity homomorphism of a relative Rota--Baxter group. -/
@[expose] def id (R : RelRotaBaxterGroup H G) : Hom R R where
  fst := MonoidHom.id H
  snd := MonoidHom.id G
  map_rb' _ := rfl
  map_act' _ _ := rfl

@[simp, grind =]
theorem id_fst (R : RelRotaBaxterGroup H G) : (Hom.id R).fst = MonoidHom.id H := rfl

@[simp, grind =]
theorem id_snd (R : RelRotaBaxterGroup H G) : (Hom.id R).snd = MonoidHom.id G := rfl

/-- Composition of homomorphisms of relative Rota--Baxter groups. -/
@[expose] def comp (g : Hom S T) (f : Hom R S) : Hom R T where
  fst := g.fst.comp f.fst
  snd := g.snd.comp f.snd
  map_rb' h := by simp [f.map_rb, g.map_rb]
  map_act' x h := by simp [f.map_act, g.map_act]

@[simp, grind =]
theorem comp_fst (g : Hom S T) (f : Hom R S) : (g.comp f).fst = g.fst.comp f.fst := rfl

@[simp, grind =]
theorem comp_snd (g : Hom S T) (f : Hom R S) : (g.comp f).snd = g.snd.comp f.snd := rfl

@[simp, grind =]
theorem id_comp (f : Hom R S) : (Hom.id S).comp f = f := by ext <;> rfl

@[simp, grind =]
theorem comp_id (f : Hom R S) : f.comp (Hom.id R) = f := by ext <;> rfl

theorem comp_assoc (h : Hom T U) (g : Hom S T) (f : Hom R S) :
    h.comp (g.comp f) = (h.comp g).comp f := by ext <;> rfl

/-- A homomorphism $(\psi, \eta)$ is an **embedding** if both $\psi$ and $\eta$ are injective. -/
@[expose] def IsEmbedding (f : Hom R S) : Prop :=
  Function.Injective f.fst ∧ Function.Injective f.snd

theorem isEmbedding_def (f : Hom R S) :
    f.IsEmbedding = (Function.Injective f.fst ∧ Function.Injective f.snd) := rfl

@[grind =]
theorem isEmbedding_iff (f : Hom R S) :
    f.IsEmbedding ↔ Function.Injective f.fst ∧ Function.Injective f.snd := Iff.rfl

/-- A homomorphism $(\psi, \eta)$ is **surjective** if both $\psi$ and $\eta$ are surjective. -/
@[expose] def IsSurjective (f : Hom R S) : Prop :=
  Function.Surjective f.fst ∧ Function.Surjective f.snd

theorem isSurjective_def (f : Hom R S) :
    f.IsSurjective = (Function.Surjective f.fst ∧ Function.Surjective f.snd) := rfl

@[grind =]
theorem isSurjective_iff (f : Hom R S) :
    f.IsSurjective ↔ Function.Surjective f.fst ∧ Function.Surjective f.snd := Iff.rfl

/-- Induced group homomorphism `Descendent R →* Descendent S`. -/
@[expose] def toDescendentHom (f : Hom R S) : Descendent R →* Descendent S where
  toFun x := Descendent.of (f.fst x.val)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [map_mul, f.map_act, f.map_rb]

@[simp, grind =]
theorem toDescendentHom_apply (f : Hom R S) (x : Descendent R) :
    (f.toDescendentHom x).val = f.fst x.val :=
  rfl

end Hom

/-- An **isomorphism of relative Rota--Baxter groups** between $R$ and $S$. -/
@[ext]
structure Equiv (R : RelRotaBaxterGroup H G) (S : RelRotaBaxterGroup K L) where
  /-- Group isomorphism on the first components $H \simeq* K$. -/
  fst : H ≃* K
  /-- Group isomorphism on the second components $G \simeq* L$. -/
  snd : G ≃* L
  /-- Compatibility with the relative Rota--Baxter operators. -/
  map_rb' : ∀ h : H, snd (R h) = S (fst h)
  /-- Compatibility with the actions. -/
  map_act' : ∀ (g : G) (h : H), fst (R.act g h) = S.act (snd g) (fst h)

namespace Equiv

variable {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L}
  {T : RelRotaBaxterGroup M N}

@[simp, grind =]
theorem map_rb (e : Equiv R S) (h : H) : e.snd (R h) = S (e.fst h) := e.map_rb' h

@[simp, grind =]
theorem map_act (e : Equiv R S) (g : G) (h : H) :
    e.fst (R.act g h) = S.act (e.snd g) (e.fst h) :=
  e.map_act' g h

/-- Underlying homomorphism of an isomorphism of relative Rota--Baxter groups. -/
@[expose] def toHom (e : Equiv R S) : Hom R S where
  fst := e.fst.toMonoidHom
  snd := e.snd.toMonoidHom
  map_rb' := e.map_rb'
  map_act' := e.map_act'

@[simp, grind =]
theorem toHom_fst (e : Equiv R S) : e.toHom.fst = e.fst.toMonoidHom := rfl

@[simp, grind =]
theorem toHom_snd (e : Equiv R S) : e.toHom.snd = e.snd.toMonoidHom := rfl

/-- Identity isomorphism on $R$. -/
@[expose] def refl (R : RelRotaBaxterGroup H G) : Equiv R R where
  fst := MulEquiv.refl H
  snd := MulEquiv.refl G
  map_rb' _ := rfl
  map_act' _ _ := rfl

@[simp, grind =]
theorem refl_fst (R : RelRotaBaxterGroup H G) : (Equiv.refl R).fst = MulEquiv.refl H := rfl

@[simp, grind =]
theorem refl_snd (R : RelRotaBaxterGroup H G) : (Equiv.refl R).snd = MulEquiv.refl G := rfl

/-- Inverse isomorphism of $e : R \simeq S$. -/
@[expose] def symm (e : Equiv R S) : Equiv S R where
  fst := e.fst.symm
  snd := e.snd.symm
  map_rb' k := e.snd.injective (by simp [e.map_rb])
  map_act' l k := e.fst.injective (by simp [e.map_act])

@[simp, grind =]
theorem symm_fst (e : Equiv R S) : e.symm.fst = e.fst.symm := rfl

@[simp, grind =]
theorem symm_snd (e : Equiv R S) : e.symm.snd = e.snd.symm := rfl

@[simp, grind =]
theorem symm_symm (e : Equiv R S) : e.symm.symm = e := by ext <;> rfl

/-- Composition of isomorphisms of relative Rota--Baxter groups. -/
@[expose] def trans (e₁ : Equiv R S) (e₂ : Equiv S T) : Equiv R T where
  fst := e₁.fst.trans e₂.fst
  snd := e₁.snd.trans e₂.snd
  map_rb' h := by simp [e₁.map_rb, e₂.map_rb]
  map_act' g h := by simp [e₁.map_act, e₂.map_act]

@[simp, grind =]
theorem trans_fst (e₁ : Equiv R S) (e₂ : Equiv S T) : (e₁.trans e₂).fst = e₁.fst.trans e₂.fst :=
  rfl

@[simp, grind =]
theorem trans_snd (e₁ : Equiv R S) (e₂ : Equiv S T) : (e₁.trans e₂).snd = e₁.snd.trans e₂.snd :=
  rfl

/-- Construct an isomorphism from a bijective homomorphism. -/
@[expose] noncomputable def ofBijective (f : Hom R S) (hfst : Function.Bijective f.fst)
    (hsnd : Function.Bijective f.snd) : Equiv R S where
  fst := MulEquiv.ofBijective f.fst hfst
  snd := MulEquiv.ofBijective f.snd hsnd
  map_rb' := f.map_rb'
  map_act' := f.map_act'

@[simp, grind =]
theorem ofBijective_fst (f : Hom R S) (hfst : Function.Bijective f.fst)
    (hsnd : Function.Bijective f.snd) (h : H) :
    (ofBijective f hfst hsnd).fst h = f.fst h :=
  rfl

@[simp, grind =]
theorem ofBijective_snd (f : Hom R S) (hfst : Function.Bijective f.fst)
    (hsnd : Function.Bijective f.snd) (g : G) :
    (ofBijective f hfst hsnd).snd g = f.snd g :=
  rfl

end Equiv

/-- The **direct product** of two relative Rota--Baxter groups $(A, B, \beta, T)$ and
$(K, L, \alpha, S)$. -/
@[expose] def prod (R₁ : RelRotaBaxterGroup H G) (R₂ : RelRotaBaxterGroup K L) :
    RelRotaBaxterGroup (H × K) (G × L) where
  act :=
    { toFun p :=
        { toFun x := (R₁.act p.1 x.1, R₂.act p.2 x.2)
          invFun x := ((R₁.act p.1).symm x.1, (R₂.act p.2).symm x.2)
          left_inv x := Prod.ext ((R₁.act p.1).left_inv x.1) ((R₂.act p.2).left_inv x.2)
          right_inv x := Prod.ext ((R₁.act p.1).right_inv x.1) ((R₂.act p.2).right_inv x.2)
          map_mul' x y := Prod.ext (map_mul (R₁.act p.1) x.1 y.1) (map_mul (R₂.act p.2) x.2 y.2) }
      map_one' := by ext <;> simp
      map_mul' p q := by ext <;> simp }
  toFun x := (R₁ x.1, R₂ x.2)
  map_mul_act' x y := Prod.ext (R₁.map_mul_act x.1 y.1) (R₂.map_mul_act x.2 y.2)

@[simp, grind =]
theorem prod_apply (R₁ : RelRotaBaxterGroup H G) (R₂ : RelRotaBaxterGroup K L) (x : H × K) :
    prod R₁ R₂ x = (R₁ x.1, R₂ x.2) :=
  rfl

@[simp, grind =]
theorem prod_act_apply (R₁ : RelRotaBaxterGroup H G) (R₂ : RelRotaBaxterGroup K L)
    (p : G × L) (x : H × K) :
    (prod R₁ R₂).act p x = (R₁.act p.1 x.1, R₂.act p.2 x.2) :=
  rfl

/-- First coordinate projection from a direct product of relative Rota--Baxter groups. -/
@[expose] def fstHom (R₁ : RelRotaBaxterGroup H G) (R₂ : RelRotaBaxterGroup K L) :
    Hom (prod R₁ R₂) R₁ where
  fst := MonoidHom.fst H K
  snd := MonoidHom.fst G L
  map_rb' _ := rfl
  map_act' _ _ := rfl

/-- Second coordinate projection from a direct product of relative Rota--Baxter groups. -/
@[expose] def sndHom (R₁ : RelRotaBaxterGroup H G) (R₂ : RelRotaBaxterGroup K L) :
    Hom (prod R₁ R₂) R₂ where
  fst := MonoidHom.snd H K
  snd := MonoidHom.snd G L
  map_rb' _ := rfl
  map_act' _ _ := rfl

end RelRotaBaxterGroup

end MorphismsAndProducts

section ConcreteRealizations

namespace RelRotaBaxterGroup

/-- **Exact factorization realization**: if $G = H L$ with $H \cap L = \{1\}$ (i.e.
`H.IsComplement' L`), then $R(h l) = l^{-1}$ defines a Rota--Baxter group (hence a relative
Rota--Baxter group with the adjoint action). -/
@[expose] noncomputable def ofComplement {G : Type*} [Group G] {H L : _root_.Subgroup G}
    (hHL : H.IsComplement' L) : RotaBaxterGroup G where
  toFun g := ((_root_.Equiv.ofBijective _ hHL).symm g).2.1⁻¹
  map_mul_conj' g₁ g₂ := by
    let e := _root_.Equiv.ofBijective _ hHL
    obtain ⟨⟨h₁, l₁⟩, hg₁⟩ := hHL.2 g₁
    obtain ⟨⟨h₂, l₂⟩, hg₂⟩ := hHL.2 g₂
    have he1 : e.symm g₁ = (h₁, l₁) := e.symm_apply_eq.mpr hg₁.symm
    have he2 : e.symm g₂ = (h₂, l₂) := e.symm_apply_eq.mpr hg₂.symm
    have hprod : g₁ * (l₁.1⁻¹ * g₂ * l₁.1) = (h₁ * h₂ : H).1 * (l₂ * l₁ : L).1 := by
      rw [← hg₁, ← hg₂]
      change (h₁.1 * l₁.1) * (l₁.1⁻¹ * (h₂.1 * l₂.1) * l₁.1) = (h₁.1 * h₂.1) * (l₂.1 * l₁.1)
      group
    have he3 : e.symm (g₁ * (e.symm g₁).2.1⁻¹ * g₂ * ((e.symm g₁).2.1⁻¹)⁻¹) =
        (h₁ * h₂, l₂ * l₁) := by
      rw [he1]
      apply e.symm_apply_eq.mpr
      simpa [e, mul_assoc] using hprod
    rw [he3, he1, he2]
    simp [_root_.Subgroup.coe_mul, mul_inv_rev]

@[simp]
theorem ofComplement_apply_mul {G : Type*} [Group G] {H L : _root_.Subgroup G}
    (hHL : H.IsComplement' L) (h : H) (l : L) :
    ofComplement hHL (h.1 * l.1) = l.1⁻¹ := by
  change ((_root_.Equiv.ofBijective _ hHL).symm (h.1 * l.1)).2.1⁻¹ = l.1⁻¹
  have he : (_root_.Equiv.ofBijective _ hHL).symm (h.1 * l.1) = (h, l) :=
    (_root_.Equiv.ofBijective _ hHL).symm_apply_eq.mpr rfl
  rw [he]

/-- **Opposite group realization**: for any group $G$,
$(G, G^{\mathrm{op}}, x \mapsto \mathrm{conj}\, x^{-1}, \mathrm{op})$ is a relative Rota--Baxter
group. -/
@[expose] def opposite (G : Type*) [Group G] : RelRotaBaxterGroup G Gᵐᵒᵖ where
  act :=
    { toFun x := MulAut.conj x.unop⁻¹
      map_one' := by ext y; simp
      map_mul' x y := by ext z; simp [mul_assoc] }
  toFun := MulOpposite.op
  map_mul_act' x y := by
    apply MulOpposite.unop_injective
    change y * x = x * (MulAut.conj (MulOpposite.unop (MulOpposite.op x))⁻¹) y
    simp only [MulOpposite.unop_op, inv_inv, MulAut.conj_apply]
    group

@[simp, grind =]
theorem opposite_apply {G : Type*} [Group G] (g : G) :
    opposite G g = MulOpposite.op g := rfl

@[simp, grind =]
theorem opposite_act_apply {G : Type*} [Group G] (x : Gᵐᵒᵖ) (y : G) :
    (opposite G).act x y = x.unop⁻¹ * y * x.unop := by
  change (MulAut.conj x.unop⁻¹) y = x.unop⁻¹ * y * x.unop
  simp

/-- The group of invertible $2 \times 2$ upper triangular matrices over a commutative ring $R$,
realized as a genuine subgroup of `Matrix.GeneralLinearGroup (Fin 2) R`. -/
@[expose] def upperTriangularTwo (R : Type*) [CommRing R] :
    _root_.Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    change ((a : Matrix (Fin 2) (Fin 2) R) * (b : Matrix (Fin 2) (Fin 2) R)) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have ha' : (a : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := ha
    have hb' : (b : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := hb
    rw [ha', hb', zero_mul, mul_zero, add_zero]
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
    simp
  inv_mem' {a} ha := by
    change ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
    have hmul : (a : Matrix (Fin 2) (Fin 2) R) *
        ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 0) hmul
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 1) hmul
    have ha' : (a : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := ha
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha', zero_mul, zero_add] at h10
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha', zero_mul, zero_add] at h11
    have h10_one : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by simp
    have h11_one : (1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by simp
    rw [h10_one] at h10
    rw [h11_one] at h11
    calc ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0
        = 1 * ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 :=
          (one_mul _).symm
      _ = (((a : Matrix (Fin 2) (Fin 2) R) 1 1) *
            ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1) *
            ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
          rw [h11]
      _ = ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 *
            (((a : Matrix (Fin 2) (Fin 2) R) 1 1) *
            ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0) := by
          ring
      _ = 0 := by rw [h10, mul_zero]

/-- Top-left unit extraction from an invertible $2 \times 2$ upper triangular matrix. -/
@[expose] def upperTriangularTopLeftUnit {R : Type*} [CommRing R] (g : upperTriangularTwo R) :
    Rˣ where
  val := (g.1 : Matrix (Fin 2) (Fin 2) R) 0 0
  inv := ((g⁻¹.1 : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0
  val_inv := by
    have hmul : (g.1 : Matrix (Fin 2) (Fin 2) R) *
        ((g⁻¹.1 : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 := by
      change (g.1 : Matrix (Fin 2) (Fin 2) R) *
        ((g.1⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) hmul
    have hinv10 : ((g⁻¹.1 : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := g⁻¹.2
    rw [Matrix.mul_apply, Fin.sum_univ_two, hinv10, mul_zero, add_zero] at h00
    simpa using h00
  inv_val := by
    have hmul : ((g⁻¹.1 : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
        (g.1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
      change ((g.1⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
        (g.1 : Matrix (Fin 2) (Fin 2) R) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) hmul
    have hg10 : (g.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := g.2
    rw [Matrix.mul_apply, Fin.sum_univ_two, hg10, mul_zero, add_zero] at h00
    simpa using h00

/-- Group homomorphism `upperTriangularTwo R →* Rˣ` sending a matrix to its top-left entry. -/
@[expose] def upperTriangularTopLeftHom (R : Type*) [CommRing R] :
    upperTriangularTwo R →* Rˣ where
  toFun := upperTriangularTopLeftUnit
  map_one' := by ext; simp [upperTriangularTopLeftUnit]
  map_mul' a b := by
    ext
    have hb10 : (b.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := b.2
    change (((a.1 : Matrix (Fin 2) (Fin 2) R) * (b.1 : Matrix (Fin 2) (Fin 2) R)) 0 0) =
      (a.1 : Matrix (Fin 2) (Fin 2) R) 0 0 * (b.1 : Matrix (Fin 2) (Fin 2) R) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hb10, mul_zero, add_zero]

/-- Shear matrix $\begin{pmatrix} 1 & r \\ 0 & 1 \end{pmatrix}$ in `upperTriangularTwo R`. -/
@[expose] def shearMatrix (R : Type*) [CommRing R] (r : R) : upperTriangularTwo R :=
  ⟨{ val := Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (1 : R)
        else if i = 0 ∧ j = 1 then r
        else if i = 1 ∧ j = 0 then 0
        else 1
     inv := Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (1 : R)
        else if i = 0 ∧ j = 1 then -r
        else if i = 1 ∧ j = 0 then 0
        else 1
     val_inv := by
       ext i j
       rw [Matrix.mul_apply, Fin.sum_univ_two]
       fin_cases i <;> fin_cases j <;> simp
     inv_val := by
       ext i j
       rw [Matrix.mul_apply, Fin.sum_univ_two]
       fin_cases i <;> fin_cases j <;> simp },
   by change (Matrix.of _) 1 0 = 0; simp⟩

@[simp, grind =]
theorem shearMatrix_entry {R : Type*} [CommRing R] (r : R) (i j : Fin 2) :
    ((shearMatrix R r).1 : Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 ∧ j = 0 then (1 : R)
      else if i = 0 ∧ j = 1 then r
      else if i = 1 ∧ j = 0 then 0
      else 1 :=
  rfl

/-- **Upper-triangular $2 \times 2$ matrix realization**: over any commutative ring $R$ (in
particular $R = \mathbb{R}$), `(Multiplicative R, upperTriangularTwo R, φ, S)` is a relative
Rota--Baxter group with $\phi_{\begin{pmatrix} a & b \\ 0 & c \end{pmatrix}}(r) = a r$ and
$S(r) = \begin{pmatrix} 1 & r \\ 0 & 1 \end{pmatrix}$. -/
@[expose] def upperTriangularTwoRB (R : Type*) [CommRing R] :
    RelRotaBaxterGroup (Multiplicative R) (upperTriangularTwo R) where
  act :=
    { toFun g :=
        { toFun x := Multiplicative.ofAdd ((upperTriangularTopLeftHom R g : R) * x.toAdd)
          invFun x := Multiplicative.ofAdd (((upperTriangularTopLeftHom R g)⁻¹ : Rˣ) * x.toAdd)
          left_inv x := by
            apply Multiplicative.toAdd.injective
            change ((upperTriangularTopLeftHom R g)⁻¹ : Rˣ) *
              ((upperTriangularTopLeftHom R g : Rˣ) * x.toAdd : R) = x.toAdd
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          right_inv x := by
            apply Multiplicative.toAdd.injective
            change (upperTriangularTopLeftHom R g : R) *
              (((upperTriangularTopLeftHom R g)⁻¹ : Rˣ) * x.toAdd : R) = x.toAdd
            rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
          map_mul' x y := by
            apply Multiplicative.toAdd.injective
            simp [mul_add] }
      map_one' := by
        ext x
        change (upperTriangularTopLeftHom R 1 : R) * x.toAdd = x.toAdd
        simp
      map_mul' g₁ g₂ := by
        ext x
        change (upperTriangularTopLeftHom R (g₁ * g₂) : R) * x.toAdd =
          (upperTriangularTopLeftHom R g₁ : R) * ((upperTriangularTopLeftHom R g₂ : R) * x.toAdd)
        rw [map_mul, Units.val_mul, mul_assoc] }
  toFun x := shearMatrix R x.toAdd
  map_mul_act' x y := by
    ext i j
    have htl : (upperTriangularTopLeftHom R (shearMatrix R x.toAdd) : R) = 1 := by
      simp [upperTriangularTopLeftHom, upperTriangularTopLeftUnit]
    change (((shearMatrix R x.toAdd).1 : Matrix (Fin 2) (Fin 2) R) *
        ((shearMatrix R y.toAdd).1 : Matrix (Fin 2) (Fin 2) R)) i j =
      ((shearMatrix R (x.toAdd +
        (upperTriangularTopLeftHom R (shearMatrix R x.toAdd) : R) * y.toAdd)).1 :
        Matrix (Fin 2) (Fin 2) R) i j
    rw [htl, one_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [add_comm]

@[simp, grind =]
theorem upperTriangularTwoRB_act_apply {R : Type*} [CommRing R]
    (g : upperTriangularTwo R) (x : Multiplicative R) :
    ((upperTriangularTwoRB R).act g x).toAdd =
      (g.1 : Matrix (Fin 2) (Fin 2) R) 0 0 * x.toAdd :=
  rfl

@[simp, grind =]
theorem upperTriangularTwoRB_apply_entry {R : Type*} [CommRing R] (x : Multiplicative R)
    (i j : Fin 2) :
    (((upperTriangularTwoRB R x).1 : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 ∧ j = 0 then (1 : R)
      else if i = 0 ∧ j = 1 then x.toAdd
      else if i = 1 ∧ j = 0 then 0
      else 1 :=
  rfl

/-- Concrete non-vacuity and non-triviality witness: `upperTriangularTwoRB ℝ` has a nontrivial
action on `Multiplicative ℝ`. -/
theorem not_isTrivial_upperTriangularTwoRB_real :
    ¬ (upperTriangularTwoRB ℝ).IsTrivial := by
  rw [isTrivial_iff]
  push Not
  let g : upperTriangularTwo ℝ :=
    ⟨{ val := Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then (2 : ℝ)
          else if i = 1 ∧ j = 1 then 1
          else 0
       inv := Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then (2⁻¹ : ℝ)
          else if i = 1 ∧ j = 1 then 1
          else 0
       val_inv := by
         ext i j
         rw [Matrix.mul_apply, Fin.sum_univ_two]
         fin_cases i <;> fin_cases j <;> simp
       inv_val := by
         ext i j
         rw [Matrix.mul_apply, Fin.sum_univ_two]
         fin_cases i <;> fin_cases j <;> simp },
     by change (Matrix.of _) 1 0 = 0; simp⟩
  refine ⟨g, Multiplicative.ofAdd 1, ?_⟩
  intro h
  have h1 := congrArg Multiplicative.toAdd h
  change (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (1 : ℝ) = 1 at h1
  dsimp [g] at h1
  linarith

end RelRotaBaxterGroup

end ConcreteRealizations

end PaperLib.RotaBaxter
