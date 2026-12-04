module

public import Mathlib.Dynamics.FixedPoints.Defs
public import TauCeti.Data.Set.Prod

/-!
# Fibered Products, Equivariant Fixed Points, and Cyclic Shtuka Chains

This module develops equivariant fixed-point equivalences on `Function.fixedPoints`, symmetry,
functoriality, equivariant fixed-point descent, and the $3 \times 3$ Fubini commutation equivalence
on canonical set-theoretic fibered products (`Function.Pullback`), together with the cyclic
Frobenius-shift presentation of $r$-step shtuka chains.

## Main declarations

* `PaperLib.Function.fixedPointsCongrEquiv`, `PaperLib.Function.piFixedPointsEquiv`: equivalences
  of fixed-point subtypes across equivariant bijections and indexed dependent products, with
  `PaperLib.Function.fixedPointsCongrEquiv_def`,
  `PaperLib.Function.coe_fixedPointsCongrEquiv_apply`,
  `PaperLib.Function.coe_fixedPointsCongrEquiv_symm_apply`,
  `PaperLib.Function.fixedPointsCongrEquiv_refl`, `PaperLib.Function.fixedPointsCongrEquiv_symm`,
  `PaperLib.Function.fixedPointsCongrEquiv_trans`, `PaperLib.Function.piFixedPointsEquiv_def`,
  `PaperLib.Function.coe_piFixedPointsEquiv_apply`, and
  `PaperLib.Function.coe_piFixedPointsEquiv_symm_apply`.
* `PaperLib.Function.Pullback.fst_mk`, `PaperLib.Function.Pullback.snd_mk`,
  `PaperLib.Function.Pullback.condition`, `PaperLib.Function.Pullback.symm`,
  `PaperLib.Function.Pullback.map`, `PaperLib.Function.Pullback.mapEquiv`,
  `PaperLib.Function.Pullback.fixedPointsEquiv`, `PaperLib.Function.Pullback.threeByThreeEquiv`:
  projections, symmetry, functorial maps and equivalences (bridged to `Function.mapPullback` via
  `PaperLib.Function.Pullback.map_eq_mapPullback` and
  `PaperLib.Function.Pullback.mapPullback_eq_map`), equivariant fixed-point descent, and the
  $3 \times 3$ Fubini commutation equivalence on `Function.Pullback`.
* `PaperLib.AlgebraicGeometry.Shtuka.phiShift`,
  `PaperLib.AlgebraicGeometry.Shtuka.IsShtukaChain`,
  `PaperLib.AlgebraicGeometry.Shtuka.shtukaChainEquivPullback`: the cyclic Frobenius-shift map
  $\Phi_S^r : S^r \to (S \times S)^r$, the $r$-step shtuka chain compatibility class, and the
  canonical equivalence with the fibered product along $\Phi_S^r$.
* `PaperLib.AlgebraicGeometry.Shtuka.cyclicPerm`,
  `PaperLib.AlgebraicGeometry.Shtuka.cyclicPermStates`,
  `PaperLib.AlgebraicGeometry.Shtuka.cyclicPermSteps`,
  `PaperLib.AlgebraicGeometry.Shtuka.isShtukaChain_cyclicPerm`,
  `PaperLib.AlgebraicGeometry.Shtuka.exists_isShtukaChain`,
  `PaperLib.AlgebraicGeometry.Shtuka.exists_not_isShtukaChain`: non-identity cyclic-shift shtuka
  chain witnesses and non-tautology witnesses on `Fin (r + 1)` for $r \ge 2$.
-/

public section

namespace PaperLib.Function

section EquivariantFixedPoints

/-- An equivariant equivalence `e : α ≃ β` intertwining endomorphisms `σ₁ : α → α` and
`σ₂ : β → β` restricts to an equivalence `fixedPoints σ₁ ≃ fixedPoints σ₂`. -/
@[expose]
def fixedPointsCongrEquiv {α β : Type*} (σ₁ : α → α) (σ₂ : β → β) (e : α ≃ β)
    (he : ∀ x, e (σ₁ x) = σ₂ (e x)) :
    _root_.Function.fixedPoints σ₁ ≃ _root_.Function.fixedPoints σ₂ where
  toFun x := ⟨e x.1, (he x.1).symm.trans (congrArg e x.2)⟩
  invFun y :=
    ⟨e.symm y.1,
      ((congrArg e.symm ((congrArg σ₂ (e.apply_symm_apply y.1)).symm.trans
        (he (e.symm y.1)).symm)).trans (e.symm_apply_apply (σ₁ (e.symm y.1)))).symm.trans
        (congrArg e.symm y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Explicit construction of `PaperLib.Function.fixedPointsCongrEquiv`. -/
theorem fixedPointsCongrEquiv_def {α β : Type*} (σ₁ : α → α) (σ₂ : β → β) (e : α ≃ β)
    (he : ∀ x, e (σ₁ x) = σ₂ (e x)) :
    fixedPointsCongrEquiv σ₁ σ₂ e he =
      { toFun := fun x ↦ ⟨e x.1, (he x.1).symm.trans (congrArg e x.2)⟩
        invFun := fun y ↦
          ⟨e.symm y.1,
            ((congrArg e.symm ((congrArg σ₂ (e.apply_symm_apply y.1)).symm.trans
              (he (e.symm y.1)).symm)).trans (e.symm_apply_apply (σ₁ (e.symm y.1)))).symm.trans
              (congrArg e.symm y.2)⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) } :=
  rfl

/-- Underlying value of `PaperLib.Function.fixedPointsCongrEquiv` applied to a fixed point. -/
@[simp, grind =]
theorem coe_fixedPointsCongrEquiv_apply {α β : Type*} (σ₁ : α → α) (σ₂ : β → β) (e : α ≃ β)
    (he : ∀ x, e (σ₁ x) = σ₂ (e x)) (x : _root_.Function.fixedPoints σ₁) :
    (fixedPointsCongrEquiv σ₁ σ₂ e he x : β) = e x :=
  rfl

/-- Underlying value of the inverse of `PaperLib.Function.fixedPointsCongrEquiv` applied to a fixed
point. -/
@[simp, grind =]
theorem coe_fixedPointsCongrEquiv_symm_apply {α β : Type*} (σ₁ : α → α) (σ₂ : β → β) (e : α ≃ β)
    (he : ∀ x, e (σ₁ x) = σ₂ (e x)) (y : _root_.Function.fixedPoints σ₂) :
    ((fixedPointsCongrEquiv σ₁ σ₂ e he).symm y : α) = e.symm y :=
  rfl

/-- Identity law for `PaperLib.Function.fixedPointsCongrEquiv`. -/
@[simp, grind =]
theorem fixedPointsCongrEquiv_refl {α : Type*} (σ : α → α) :
    fixedPointsCongrEquiv σ σ (Equiv.refl α) (fun _ ↦ rfl) =
      Equiv.refl (_root_.Function.fixedPoints σ) :=
  Equiv.ext fun _ ↦ Subtype.ext rfl

/-- Inversion law for `PaperLib.Function.fixedPointsCongrEquiv`. -/
theorem fixedPointsCongrEquiv_symm {α β : Type*} (σ₁ : α → α) (σ₂ : β → β) (e : α ≃ β)
    (he : ∀ x, e (σ₁ x) = σ₂ (e x)) :
    (fixedPointsCongrEquiv σ₁ σ₂ e he).symm =
      fixedPointsCongrEquiv σ₂ σ₁ e.symm (fun y ↦
        (congrArg e.symm ((congrArg σ₂ (e.apply_symm_apply y)).symm.trans
          (he (e.symm y)).symm)).trans (e.symm_apply_apply (σ₁ (e.symm y)))) :=
  Equiv.ext fun _ ↦ Subtype.ext rfl

/-- Composition law for `PaperLib.Function.fixedPointsCongrEquiv`. -/
theorem fixedPointsCongrEquiv_trans {α β γ : Type*} (σ₁ : α → α) (σ₂ : β → β) (σ₃ : γ → γ)
    (e₁ : α ≃ β) (he₁ : ∀ x, e₁ (σ₁ x) = σ₂ (e₁ x))
    (e₂ : β ≃ γ) (he₂ : ∀ y, e₂ (σ₂ y) = σ₃ (e₂ y)) :
    (fixedPointsCongrEquiv σ₁ σ₂ e₁ he₁).trans (fixedPointsCongrEquiv σ₂ σ₃ e₂ he₂) =
      fixedPointsCongrEquiv σ₁ σ₃ (e₁.trans e₂)
        (fun x ↦ (congrArg e₂ (he₁ x)).trans (he₂ (e₁ x))) :=
  Equiv.ext fun _ ↦ Subtype.ext rfl

/-- Canonical equivalence between fixed points of a coordinatewise endomorphism on a dependent
product `∀ i, α i` and the dependent product `∀ i, fixedPoints (σ i)` of fiberwise fixed points. -/
@[expose]
def piFixedPointsEquiv {ι : Type*} {α : ι → Type*} (σ : ∀ i, α i → α i) :
    _root_.Function.fixedPoints (fun (f : ∀ i, α i) i ↦ σ i (f i)) ≃
      ∀ i, _root_.Function.fixedPoints (σ i) where
  toFun f i := ⟨f.1 i, congrFun f.2 i⟩
  invFun g := ⟨fun i ↦ (g i).1, funext fun i ↦ (g i).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl

/-- Explicit construction of `PaperLib.Function.piFixedPointsEquiv`. -/
theorem piFixedPointsEquiv_def {ι : Type*} {α : ι → Type*} (σ : ∀ i, α i → α i) :
    piFixedPointsEquiv σ =
      { toFun := fun f i ↦ ⟨f.1 i, congrFun f.2 i⟩
        invFun := fun g ↦ ⟨fun i ↦ (g i).1, funext fun i ↦ (g i).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl } :=
  rfl

/-- Underlying coordinate value of `PaperLib.Function.piFixedPointsEquiv` applied to a fixed
point. -/
@[simp, grind =]
theorem coe_piFixedPointsEquiv_apply {ι : Type*} {α : ι → Type*} (σ : ∀ i, α i → α i)
    (f : _root_.Function.fixedPoints (fun (f : ∀ i, α i) i ↦ σ i (f i))) (i : ι) :
    (piFixedPointsEquiv σ f i : α i) = (f : ∀ i, α i) i :=
  rfl

/-- Coordinate value of the inverse of `PaperLib.Function.piFixedPointsEquiv` applied to a family of
fixed points. -/
@[simp, grind =]
theorem coe_piFixedPointsEquiv_symm_apply {ι : Type*} {α : ι → Type*} (σ : ∀ i, α i → α i)
    (g : ∀ i, _root_.Function.fixedPoints (σ i)) (i : ι) :
    ((piFixedPointsEquiv σ).symm g : ∀ i, α i) i = g i :=
  rfl

end EquivariantFixedPoints

namespace Pullback

section Basic

variable {X Y Z : Type*} {f : X → Y} {g : Z → Y}

/-- First projection of a fibered-product element `⟨(x, z), h⟩ : f.Pullback g`. -/
@[simp, grind =]
theorem fst_mk (x : X) (z : Z) (h : f x = g z) :
    _root_.Function.Pullback.fst (⟨(x, z), h⟩ : f.Pullback g) = x :=
  rfl

/-- Second projection of a fibered-product element `⟨(x, z), h⟩ : f.Pullback g`. -/
@[simp, grind =]
theorem snd_mk (x : X) (z : Z) (h : f x = g z) :
    _root_.Function.Pullback.snd (⟨(x, z), h⟩ : f.Pullback g) = z :=
  rfl

/-- Defining fibered-product compatibility `f p.fst = g p.snd` of `p : f.Pullback g`. -/
theorem condition (p : f.Pullback g) : f p.fst = g p.snd :=
  p.2

/-- Canonical symmetry equivalence `f.Pullback g ≃ g.Pullback f` swapping the two factors of a
fibered product. -/
@[expose]
def symm (f : X → Y) (g : Z → Y) : f.Pullback g ≃ g.Pullback f where
  toFun p := ⟨(p.snd, p.fst), (condition p).symm⟩
  invFun q := ⟨(q.snd, q.fst), (condition q).symm⟩
  left_inv _ := _root_.Function.Pullback.ext rfl rfl
  right_inv _ := _root_.Function.Pullback.ext rfl rfl

/-- Explicit construction of `PaperLib.Function.Pullback.symm`. -/
theorem symm_def (f : X → Y) (g : Z → Y) :
    symm f g =
      { toFun := fun p ↦ ⟨(p.snd, p.fst), (condition p).symm⟩
        invFun := fun q ↦ ⟨(q.snd, q.fst), (condition q).symm⟩
        left_inv := fun _ ↦ _root_.Function.Pullback.ext rfl rfl
        right_inv := fun _ ↦ _root_.Function.Pullback.ext rfl rfl } :=
  rfl

/-- First projection of `PaperLib.Function.Pullback.symm f g p`. -/
@[simp, grind =]
theorem fst_symm_apply (f : X → Y) (g : Z → Y) (p : f.Pullback g) :
    (symm f g p).fst = p.snd :=
  rfl

/-- Second projection of `PaperLib.Function.Pullback.symm f g p`. -/
@[simp, grind =]
theorem snd_symm_apply (f : X → Y) (g : Z → Y) (p : f.Pullback g) :
    (symm f g p).snd = p.fst :=
  rfl

/-- Involution law for `PaperLib.Function.Pullback.symm`. -/
@[simp, grind =]
theorem symm_symm (f : X → Y) (g : Z → Y) :
    (symm f g).symm = symm g f :=
  Equiv.ext fun _ ↦ _root_.Function.Pullback.ext rfl rfl

end Basic

section Functoriality

/-- Pointwise functorial map `f.Pullback g → f'.Pullback g'` induced by compatible maps on the
three factors of two cospans. -/
@[expose]
def map {X Y Z X' Y' Z' : Type*} {f : X → Z} {g : Y → Z} {f' : X' → Z'} {g' : Y' → Z'}
    (uX : X → X') (uY : Y → Y') (uZ : Z → Z')
    (huX : ∀ x, f' (uX x) = uZ (f x)) (huY : ∀ y, g' (uY y) = uZ (g y))
    (p : f.Pullback g) : f'.Pullback g' :=
  ⟨(uX p.fst, uY p.snd),
    (huX p.fst).trans ((congrArg uZ (condition p)).trans (huY p.snd).symm)⟩

/-- Explicit construction of `PaperLib.Function.Pullback.map`. -/
theorem map_def {X Y Z X' Y' Z' : Type*} {f : X → Z} {g : Y → Z} {f' : X' → Z'} {g' : Y' → Z'}
    (uX : X → X') (uY : Y → Y') (uZ : Z → Z')
    (huX : ∀ x, f' (uX x) = uZ (f x)) (huY : ∀ y, g' (uY y) = uZ (g y))
    (p : f.Pullback g) :
    map uX uY uZ huX huY p =
      ⟨(uX p.fst, uY p.snd),
        (huX p.fst).trans ((congrArg uZ (condition p)).trans (huY p.snd).symm)⟩ :=
  rfl

/-- First projection of `PaperLib.Function.Pullback.map`. -/
@[simp, grind =]
theorem fst_map {X Y Z X' Y' Z' : Type*} {f : X → Z} {g : Y → Z} {f' : X' → Z'} {g' : Y' → Z'}
    (uX : X → X') (uY : Y → Y') (uZ : Z → Z')
    (huX : ∀ x, f' (uX x) = uZ (f x)) (huY : ∀ y, g' (uY y) = uZ (g y))
    (p : f.Pullback g) :
    (map uX uY uZ huX huY p).fst = uX p.fst :=
  rfl

/-- Second projection of `PaperLib.Function.Pullback.map`. -/
@[simp, grind =]
theorem snd_map {X Y Z X' Y' Z' : Type*} {f : X → Z} {g : Y → Z} {f' : X' → Z'} {g' : Y' → Z'}
    (uX : X → X') (uY : Y → Y') (uZ : Z → Z')
    (huX : ∀ x, f' (uX x) = uZ (f x)) (huY : ∀ y, g' (uY y) = uZ (g y))
    (p : f.Pullback g) :
    (map uX uY uZ huX huY p).snd = uY p.snd :=
  rfl

/-- Identity functoriality of `PaperLib.Function.Pullback.map`. -/
@[simp, grind =]
theorem map_id {X Y Z : Type*} {f : X → Z} {g : Y → Z} (p : f.Pullback g) :
    map (f' := f) (g' := g) id id id (fun _ ↦ rfl) (fun _ ↦ rfl) p = p :=
  _root_.Function.Pullback.ext rfl rfl

/-- Composition functoriality of `PaperLib.Function.Pullback.map` along compatible triples of
maps. -/
theorem map_comp {X Y Z X' Y' Z' X'' Y'' Z'' : Type*}
    {f : X → Z} {g : Y → Z} {f' : X' → Z'} {g' : Y' → Z'} {f'' : X'' → Z''} {g'' : Y'' → Z''}
    (uX : X → X') (uY : Y → Y') (uZ : Z → Z')
    (huX : ∀ x, f' (uX x) = uZ (f x)) (huY : ∀ y, g' (uY y) = uZ (g y))
    (vX : X' → X'') (vY : Y' → Y'') (vZ : Z' → Z'')
    (hvX : ∀ x', f'' (vX x') = vZ (f' x')) (hvY : ∀ y', g'' (vY y') = vZ (g' y'))
    (p : f.Pullback g) :
    map vX vY vZ hvX hvY (map uX uY uZ huX huY p) =
      map (vX ∘ uX) (vY ∘ uY) (vZ ∘ uZ)
        (fun x ↦ (hvX (uX x)).trans (congrArg vZ (huX x)))
        (fun y ↦ (hvY (uY y)).trans (congrArg vZ (huY y))) p :=
  _root_.Function.Pullback.ext rfl rfl

/-- Bridge identifying `PaperLib.Function.Pullback.map` with Mathlib's `Function.mapPullback`. -/
theorem map_eq_mapPullback {X Y Z X' Y' Z' : Type*}
    {f : X → Z} {g : Y → Z} {f' : X' → Z'} {g' : Y' → Z'}
    (uX : X → X') (uY : Y → Y') (uZ : Z → Z')
    (huX : ∀ x, f' (uX x) = uZ (f x)) (huY : ∀ y, g' (uY y) = uZ (g y))
    (p : f.Pullback g) :
    map uX uY uZ huX huY p =
      _root_.Function.mapPullback uX uZ uY (funext huX) (funext huY) p :=
  _root_.Function.Pullback.ext rfl rfl

/-- Bridge expressing `Function.mapPullback` in terms of `PaperLib.Function.Pullback.map`. -/
theorem mapPullback_eq_map {X Y Z X' Y' Z' : Type*}
    {f : X → Z} {g : Y → Z} {f' : X' → Z'} {g' : Y' → Z'}
    (uX : X → X') (uZ : Z → Z') (uY : Y → Y')
    (commX : f' ∘ uX = uZ ∘ f) (commY : g' ∘ uY = uZ ∘ g)
    (p : f.Pullback g) :
    _root_.Function.mapPullback uX uZ uY commX commY p =
      map uX uY uZ (congrFun commX) (congrFun commY) p :=
  _root_.Function.Pullback.ext rfl rfl

/-- Functorial equivalence `f.Pullback g ≃ f'.Pullback g'` induced by compatible equivalences on
the three factors of two cospans. -/
@[expose]
def mapEquiv {X Y Z X' Y' Z' : Type*} {f : X → Z} {g : Y → Z} {f' : X' → Z'} {g' : Y' → Z'}
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z')
    (heX : ∀ x, f' (eX x) = eZ (f x)) (heY : ∀ y, g' (eY y) = eZ (g y)) :
    f.Pullback g ≃ f'.Pullback g' where
  toFun := map eX eY eZ heX heY
  invFun := map eX.symm eY.symm eZ.symm
    (fun x' ↦ (eZ.symm_apply_apply (f (eX.symm x'))).symm.trans
      (congrArg eZ.symm ((heX (eX.symm x')).symm.trans (congrArg f' (eX.apply_symm_apply x')))))
    (fun y' ↦ (eZ.symm_apply_apply (g (eY.symm y'))).symm.trans
      (congrArg eZ.symm ((heY (eY.symm y')).symm.trans (congrArg g' (eY.apply_symm_apply y')))))
  left_inv p :=
    _root_.Function.Pullback.ext (eX.symm_apply_apply p.fst) (eY.symm_apply_apply p.snd)
  right_inv q :=
    _root_.Function.Pullback.ext (eX.apply_symm_apply q.fst) (eY.apply_symm_apply q.snd)

/-- Explicit construction of `PaperLib.Function.Pullback.mapEquiv`. -/
theorem mapEquiv_def {X Y Z X' Y' Z' : Type*} {f : X → Z} {g : Y → Z}
    {f' : X' → Z'} {g' : Y' → Z'}
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z')
    (heX : ∀ x, f' (eX x) = eZ (f x)) (heY : ∀ y, g' (eY y) = eZ (g y)) :
    mapEquiv eX eY eZ heX heY =
      { toFun := map eX eY eZ heX heY
        invFun := map eX.symm eY.symm eZ.symm
          (fun x' ↦ (eZ.symm_apply_apply (f (eX.symm x'))).symm.trans
            (congrArg eZ.symm ((heX (eX.symm x')).symm.trans
              (congrArg f' (eX.apply_symm_apply x')))))
          (fun y' ↦ (eZ.symm_apply_apply (g (eY.symm y'))).symm.trans
            (congrArg eZ.symm ((heY (eY.symm y')).symm.trans
              (congrArg g' (eY.apply_symm_apply y')))))
        left_inv := fun p ↦
          _root_.Function.Pullback.ext (eX.symm_apply_apply p.fst) (eY.symm_apply_apply p.snd)
        right_inv := fun q ↦
          _root_.Function.Pullback.ext (eX.apply_symm_apply q.fst) (eY.apply_symm_apply q.snd) } :=
  rfl

/-- First projection of `PaperLib.Function.Pullback.mapEquiv`. -/
@[simp, grind =]
theorem fst_mapEquiv {X Y Z X' Y' Z' : Type*} {f : X → Z} {g : Y → Z}
    {f' : X' → Z'} {g' : Y' → Z'}
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z')
    (heX : ∀ x, f' (eX x) = eZ (f x)) (heY : ∀ y, g' (eY y) = eZ (g y))
    (p : f.Pullback g) :
    (mapEquiv eX eY eZ heX heY p).fst = eX p.fst :=
  rfl

/-- Second projection of `PaperLib.Function.Pullback.mapEquiv`. -/
@[simp, grind =]
theorem snd_mapEquiv {X Y Z X' Y' Z' : Type*} {f : X → Z} {g : Y → Z}
    {f' : X' → Z'} {g' : Y' → Z'}
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z')
    (heX : ∀ x, f' (eX x) = eZ (f x)) (heY : ∀ y, g' (eY y) = eZ (g y))
    (p : f.Pullback g) :
    (mapEquiv eX eY eZ heX heY p).snd = eY p.snd :=
  rfl

/-- First projection of the inverse of `PaperLib.Function.Pullback.mapEquiv`. -/
@[simp, grind =]
theorem fst_mapEquiv_symm {X Y Z X' Y' Z' : Type*} {f : X → Z} {g : Y → Z}
    {f' : X' → Z'} {g' : Y' → Z'}
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z')
    (heX : ∀ x, f' (eX x) = eZ (f x)) (heY : ∀ y, g' (eY y) = eZ (g y))
    (q : f'.Pullback g') :
    ((mapEquiv eX eY eZ heX heY).symm q).fst = eX.symm q.fst :=
  rfl

/-- Second projection of the inverse of `PaperLib.Function.Pullback.mapEquiv`. -/
@[simp, grind =]
theorem snd_mapEquiv_symm {X Y Z X' Y' Z' : Type*} {f : X → Z} {g : Y → Z}
    {f' : X' → Z'} {g' : Y' → Z'}
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z')
    (heX : ∀ x, f' (eX x) = eZ (f x)) (heY : ∀ y, g' (eY y) = eZ (g y))
    (q : f'.Pullback g') :
    ((mapEquiv eX eY eZ heX heY).symm q).snd = eY.symm q.snd :=
  rfl

/-- Identity functoriality of `PaperLib.Function.Pullback.mapEquiv`. -/
@[simp, grind =]
theorem mapEquiv_refl {X Y Z : Type*} (f : X → Z) (g : Y → Z) :
    mapEquiv (f := f) (g := g) (f' := f) (g' := g)
      (Equiv.refl X) (Equiv.refl Y) (Equiv.refl Z) (fun _ ↦ rfl) (fun _ ↦ rfl) =
      Equiv.refl (f.Pullback g) :=
  Equiv.ext fun _ ↦ _root_.Function.Pullback.ext rfl rfl

/-- Inversion functoriality of `PaperLib.Function.Pullback.mapEquiv`. -/
theorem mapEquiv_symm {X Y Z X' Y' Z' : Type*} {f : X → Z} {g : Y → Z}
    {f' : X' → Z'} {g' : Y' → Z'}
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z')
    (heX : ∀ x, f' (eX x) = eZ (f x)) (heY : ∀ y, g' (eY y) = eZ (g y)) :
    (mapEquiv eX eY eZ heX heY).symm =
      mapEquiv eX.symm eY.symm eZ.symm
        (fun x' ↦ (eZ.symm_apply_apply (f (eX.symm x'))).symm.trans
          (congrArg eZ.symm ((heX (eX.symm x')).symm.trans
            (congrArg f' (eX.apply_symm_apply x')))))
        (fun y' ↦ (eZ.symm_apply_apply (g (eY.symm y'))).symm.trans
          (congrArg eZ.symm ((heY (eY.symm y')).symm.trans
            (congrArg g' (eY.apply_symm_apply y'))))) :=
  Equiv.ext fun _ ↦ _root_.Function.Pullback.ext rfl rfl

/-- Composition functoriality of `PaperLib.Function.Pullback.mapEquiv`. -/
theorem mapEquiv_trans {X Y Z X' Y' Z' X'' Y'' Z'' : Type*}
    {f : X → Z} {g : Y → Z} {f' : X' → Z'} {g' : Y' → Z'} {f'' : X'' → Z''} {g'' : Y'' → Z''}
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z')
    (heX : ∀ x, f' (eX x) = eZ (f x)) (heY : ∀ y, g' (eY y) = eZ (g y))
    (dX : X' ≃ X'') (dY : Y' ≃ Y'') (dZ : Z' ≃ Z'')
    (hdX : ∀ x', f'' (dX x') = dZ (f' x')) (hdY : ∀ y', g'' (dY y') = dZ (g' y')) :
    (mapEquiv eX eY eZ heX heY).trans (mapEquiv dX dY dZ hdX hdY) =
      mapEquiv (eX.trans dX) (eY.trans dY) (eZ.trans dZ)
        (fun x ↦ (hdX (eX x)).trans (congrArg dZ (heX x)))
        (fun y ↦ (hdY (eY y)).trans (congrArg dZ (heY y))) :=
  Equiv.ext fun _ ↦ _root_.Function.Pullback.ext rfl rfl

/-- Canonical equivalence identifying fixed points of
`PaperLib.Function.Pullback.map σX σY σZ hX hY` with the fibered product of the restricted maps on
`Function.fixedPoints σX` and `Function.fixedPoints σY`. -/
@[expose]
def fixedPointsEquiv {X Y Z : Type*} {f : X → Z} {g : Y → Z}
    (σX : X → X) (σY : Y → Y) (σZ : Z → Z)
    (hX : ∀ x, f (σX x) = σZ (f x)) (hY : ∀ y, g (σY y) = σZ (g y)) :
    _root_.Function.fixedPoints (map σX σY σZ hX hY) ≃
      _root_.Function.Pullback (fun x : _root_.Function.fixedPoints σX ↦ f x.1)
        (fun y : _root_.Function.fixedPoints σY ↦ g y.1) where
  toFun z :=
    ⟨(⟨z.1.fst, congrArg _root_.Function.Pullback.fst z.2⟩,
      ⟨z.1.snd, congrArg _root_.Function.Pullback.snd z.2⟩), condition z.1⟩
  invFun q :=
    ⟨⟨(q.fst.1, q.snd.1), condition q⟩, _root_.Function.Pullback.ext q.fst.2 q.snd.2⟩
  left_inv _ := Subtype.ext (_root_.Function.Pullback.ext rfl rfl)
  right_inv _ := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

/-- Explicit construction of `PaperLib.Function.Pullback.fixedPointsEquiv`. -/
theorem fixedPointsEquiv_def {X Y Z : Type*} {f : X → Z} {g : Y → Z}
    (σX : X → X) (σY : Y → Y) (σZ : Z → Z)
    (hX : ∀ x, f (σX x) = σZ (f x)) (hY : ∀ y, g (σY y) = σZ (g y)) :
    fixedPointsEquiv σX σY σZ hX hY =
      { toFun := fun z ↦
          ⟨(⟨z.1.fst, congrArg _root_.Function.Pullback.fst z.2⟩,
            ⟨z.1.snd, congrArg _root_.Function.Pullback.snd z.2⟩), condition z.1⟩
        invFun := fun q ↦
          ⟨⟨(q.fst.1, q.snd.1), condition q⟩, _root_.Function.Pullback.ext q.fst.2 q.snd.2⟩
        left_inv := fun _ ↦ Subtype.ext (_root_.Function.Pullback.ext rfl rfl)
        right_inv := fun _ ↦ Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)) } :=
  rfl

/-- Underlying first coordinate of `PaperLib.Function.Pullback.fixedPointsEquiv`. -/
@[simp, grind =]
theorem coe_fst_fixedPointsEquiv_apply {X Y Z : Type*} {f : X → Z} {g : Y → Z}
    (σX : X → X) (σY : Y → Y) (σZ : Z → Z)
    (hX : ∀ x, f (σX x) = σZ (f x)) (hY : ∀ y, g (σY y) = σZ (g y))
    (z : _root_.Function.fixedPoints (map σX σY σZ hX hY)) :
    ((fixedPointsEquiv σX σY σZ hX hY z).fst : X) = (z : f.Pullback g).fst :=
  rfl

/-- Underlying second coordinate of `PaperLib.Function.Pullback.fixedPointsEquiv`. -/
@[simp, grind =]
theorem coe_snd_fixedPointsEquiv_apply {X Y Z : Type*} {f : X → Z} {g : Y → Z}
    (σX : X → X) (σY : Y → Y) (σZ : Z → Z)
    (hX : ∀ x, f (σX x) = σZ (f x)) (hY : ∀ y, g (σY y) = σZ (g y))
    (z : _root_.Function.fixedPoints (map σX σY σZ hX hY)) :
    ((fixedPointsEquiv σX σY σZ hX hY z).snd : Y) = (z : f.Pullback g).snd :=
  rfl

/-- First projection of the underlying pullback element of the inverse of
`PaperLib.Function.Pullback.fixedPointsEquiv`. -/
@[simp, grind =]
theorem fst_coe_fixedPointsEquiv_symm_apply {X Y Z : Type*} {f : X → Z} {g : Y → Z}
    (σX : X → X) (σY : Y → Y) (σZ : Z → Z)
    (hX : ∀ x, f (σX x) = σZ (f x)) (hY : ∀ y, g (σY y) = σZ (g y))
    (q : _root_.Function.Pullback (fun x : _root_.Function.fixedPoints σX ↦ f x.1)
      (fun y : _root_.Function.fixedPoints σY ↦ g y.1)) :
    (((fixedPointsEquiv σX σY σZ hX hY).symm q : f.Pullback g)).fst = q.fst :=
  rfl

/-- Second projection of the underlying pullback element of the inverse of
`PaperLib.Function.Pullback.fixedPointsEquiv`. -/
@[simp, grind =]
theorem snd_coe_fixedPointsEquiv_symm_apply {X Y Z : Type*} {f : X → Z} {g : Y → Z}
    (σX : X → X) (σY : Y → Y) (σZ : Z → Z)
    (hX : ∀ x, f (σX x) = σZ (f x)) (hY : ∀ y, g (σY y) = σZ (g y))
    (q : _root_.Function.Pullback (fun x : _root_.Function.fixedPoints σX ↦ f x.1)
      (fun y : _root_.Function.fixedPoints σY ↦ g y.1)) :
    (((fixedPointsEquiv σX σY σZ hX hY).symm q : f.Pullback g)).snd = q.snd :=
  rfl

end Functoriality

section Fubini

/-- The $3 \times 3$ Fubini commutation equivalence for a commutative grid of cospans: taking
fibered products first along rows and then along the induced vertical cospan is canonically
equivalent to taking fibered products first along columns and then along the induced horizontal
cospan. -/
@[expose]
def threeByThreeEquiv {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Type*}
    (f₁ : A₁ → B₁) (g₁ : C₁ → B₁)
    (f₂ : A₂ → B₂) (g₂ : C₂ → B₂)
    (f₃ : A₃ → B₃) (g₃ : C₃ → B₃)
    (uA : A₁ → A₂) (vA : A₃ → A₂)
    (uB : B₁ → B₂) (vB : B₃ → B₂)
    (uC : C₁ → C₂) (vC : C₃ → C₂)
    (hu_f : ∀ a₁, f₂ (uA a₁) = uB (f₁ a₁))
    (hv_f : ∀ a₃, f₂ (vA a₃) = vB (f₃ a₃))
    (hu_g : ∀ c₁, g₂ (uC c₁) = uB (g₁ c₁))
    (hv_g : ∀ c₃, g₂ (vC c₃) = vB (g₃ c₃)) :
    _root_.Function.Pullback
      (map uA uC uB hu_f hu_g : f₁.Pullback g₁ → f₂.Pullback g₂)
      (map vA vC vB hv_f hv_g : f₃.Pullback g₃ → f₂.Pullback g₂) ≃
    _root_.Function.Pullback
      (map f₁ f₃ f₂ (fun a₁ ↦ (hu_f a₁).symm) (fun a₃ ↦ (hv_f a₃).symm) :
        uA.Pullback vA → uB.Pullback vB)
      (map g₁ g₃ g₂ (fun c₁ ↦ (hu_g c₁).symm) (fun c₃ ↦ (hv_g c₃).symm) :
        uC.Pullback vC → uB.Pullback vB) where
  toFun p :=
    ⟨(⟨(p.fst.fst, p.snd.fst), congrArg _root_.Function.Pullback.fst (condition p)⟩,
      ⟨(p.fst.snd, p.snd.snd), congrArg _root_.Function.Pullback.snd (condition p)⟩),
      _root_.Function.Pullback.ext (condition p.fst) (condition p.snd)⟩
  invFun q :=
    ⟨(⟨(q.fst.fst, q.snd.fst), congrArg _root_.Function.Pullback.fst (condition q)⟩,
      ⟨(q.fst.snd, q.snd.snd), congrArg _root_.Function.Pullback.snd (condition q)⟩),
      _root_.Function.Pullback.ext (condition q.fst) (condition q.snd)⟩
  left_inv _ :=
    _root_.Function.Pullback.ext
      (_root_.Function.Pullback.ext rfl rfl) (_root_.Function.Pullback.ext rfl rfl)
  right_inv _ :=
    _root_.Function.Pullback.ext
      (_root_.Function.Pullback.ext rfl rfl) (_root_.Function.Pullback.ext rfl rfl)

/-- Explicit construction of `PaperLib.Function.Pullback.threeByThreeEquiv`. -/
theorem threeByThreeEquiv_def {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Type*}
    (f₁ : A₁ → B₁) (g₁ : C₁ → B₁) (f₂ : A₂ → B₂) (g₂ : C₂ → B₂)
    (f₃ : A₃ → B₃) (g₃ : C₃ → B₃)
    (uA : A₁ → A₂) (vA : A₃ → A₂) (uB : B₁ → B₂) (vB : B₃ → B₂)
    (uC : C₁ → C₂) (vC : C₃ → C₂)
    (hu_f : ∀ a₁, f₂ (uA a₁) = uB (f₁ a₁)) (hv_f : ∀ a₃, f₂ (vA a₃) = vB (f₃ a₃))
    (hu_g : ∀ c₁, g₂ (uC c₁) = uB (g₁ c₁)) (hv_g : ∀ c₃, g₂ (vC c₃) = vB (g₃ c₃)) :
    threeByThreeEquiv f₁ g₁ f₂ g₂ f₃ g₃ uA vA uB vB uC vC hu_f hv_f hu_g hv_g =
      { toFun := fun p ↦
          ⟨(⟨(p.fst.fst, p.snd.fst), congrArg _root_.Function.Pullback.fst (condition p)⟩,
            ⟨(p.fst.snd, p.snd.snd), congrArg _root_.Function.Pullback.snd (condition p)⟩),
            _root_.Function.Pullback.ext (condition p.fst) (condition p.snd)⟩
        invFun := fun q ↦
          ⟨(⟨(q.fst.fst, q.snd.fst), congrArg _root_.Function.Pullback.fst (condition q)⟩,
            ⟨(q.fst.snd, q.snd.snd), congrArg _root_.Function.Pullback.snd (condition q)⟩),
            _root_.Function.Pullback.ext (condition q.fst) (condition q.snd)⟩
        left_inv := fun _ ↦
          _root_.Function.Pullback.ext
            (_root_.Function.Pullback.ext rfl rfl) (_root_.Function.Pullback.ext rfl rfl)
        right_inv := fun _ ↦
          _root_.Function.Pullback.ext
            (_root_.Function.Pullback.ext rfl rfl) (_root_.Function.Pullback.ext rfl rfl) } :=
  rfl

/-- Top-left projection `(·.fst.fst)` of `PaperLib.Function.Pullback.threeByThreeEquiv`. -/
@[simp, grind =]
theorem threeByThreeEquiv_fst_fst {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Type*}
    (f₁ : A₁ → B₁) (g₁ : C₁ → B₁) (f₂ : A₂ → B₂) (g₂ : C₂ → B₂)
    (f₃ : A₃ → B₃) (g₃ : C₃ → B₃)
    (uA : A₁ → A₂) (vA : A₃ → A₂) (uB : B₁ → B₂) (vB : B₃ → B₂)
    (uC : C₁ → C₂) (vC : C₃ → C₂)
    (hu_f : ∀ a₁, f₂ (uA a₁) = uB (f₁ a₁)) (hv_f : ∀ a₃, f₂ (vA a₃) = vB (f₃ a₃))
    (hu_g : ∀ c₁, g₂ (uC c₁) = uB (g₁ c₁)) (hv_g : ∀ c₃, g₂ (vC c₃) = vB (g₃ c₃))
    (p : _root_.Function.Pullback
      (map uA uC uB hu_f hu_g : f₁.Pullback g₁ → f₂.Pullback g₂)
      (map vA vC vB hv_f hv_g : f₃.Pullback g₃ → f₂.Pullback g₂)) :
    (threeByThreeEquiv f₁ g₁ f₂ g₂ f₃ g₃ uA vA uB vB uC vC
      hu_f hv_f hu_g hv_g p).fst.fst = p.fst.fst :=
  rfl

/-- Bottom-left projection `(·.fst.snd)` of `PaperLib.Function.Pullback.threeByThreeEquiv`. -/
@[simp, grind =]
theorem threeByThreeEquiv_fst_snd {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Type*}
    (f₁ : A₁ → B₁) (g₁ : C₁ → B₁) (f₂ : A₂ → B₂) (g₂ : C₂ → B₂)
    (f₃ : A₃ → B₃) (g₃ : C₃ → B₃)
    (uA : A₁ → A₂) (vA : A₃ → A₂) (uB : B₁ → B₂) (vB : B₃ → B₂)
    (uC : C₁ → C₂) (vC : C₃ → C₂)
    (hu_f : ∀ a₁, f₂ (uA a₁) = uB (f₁ a₁)) (hv_f : ∀ a₃, f₂ (vA a₃) = vB (f₃ a₃))
    (hu_g : ∀ c₁, g₂ (uC c₁) = uB (g₁ c₁)) (hv_g : ∀ c₃, g₂ (vC c₃) = vB (g₃ c₃))
    (p : _root_.Function.Pullback
      (map uA uC uB hu_f hu_g : f₁.Pullback g₁ → f₂.Pullback g₂)
      (map vA vC vB hv_f hv_g : f₃.Pullback g₃ → f₂.Pullback g₂)) :
    (threeByThreeEquiv f₁ g₁ f₂ g₂ f₃ g₃ uA vA uB vB uC vC
      hu_f hv_f hu_g hv_g p).fst.snd = p.snd.fst :=
  rfl

/-- Top-right projection `(·.snd.fst)` of `PaperLib.Function.Pullback.threeByThreeEquiv`. -/
@[simp, grind =]
theorem threeByThreeEquiv_snd_fst {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Type*}
    (f₁ : A₁ → B₁) (g₁ : C₁ → B₁) (f₂ : A₂ → B₂) (g₂ : C₂ → B₂)
    (f₃ : A₃ → B₃) (g₃ : C₃ → B₃)
    (uA : A₁ → A₂) (vA : A₃ → A₂) (uB : B₁ → B₂) (vB : B₃ → B₂)
    (uC : C₁ → C₂) (vC : C₃ → C₂)
    (hu_f : ∀ a₁, f₂ (uA a₁) = uB (f₁ a₁)) (hv_f : ∀ a₃, f₂ (vA a₃) = vB (f₃ a₃))
    (hu_g : ∀ c₁, g₂ (uC c₁) = uB (g₁ c₁)) (hv_g : ∀ c₃, g₂ (vC c₃) = vB (g₃ c₃))
    (p : _root_.Function.Pullback
      (map uA uC uB hu_f hu_g : f₁.Pullback g₁ → f₂.Pullback g₂)
      (map vA vC vB hv_f hv_g : f₃.Pullback g₃ → f₂.Pullback g₂)) :
    (threeByThreeEquiv f₁ g₁ f₂ g₂ f₃ g₃ uA vA uB vB uC vC
      hu_f hv_f hu_g hv_g p).snd.fst = p.fst.snd :=
  rfl

/-- Bottom-right projection `(·.snd.snd)` of `PaperLib.Function.Pullback.threeByThreeEquiv`. -/
@[simp, grind =]
theorem threeByThreeEquiv_snd_snd {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Type*}
    (f₁ : A₁ → B₁) (g₁ : C₁ → B₁) (f₂ : A₂ → B₂) (g₂ : C₂ → B₂)
    (f₃ : A₃ → B₃) (g₃ : C₃ → B₃)
    (uA : A₁ → A₂) (vA : A₃ → A₂) (uB : B₁ → B₂) (vB : B₃ → B₂)
    (uC : C₁ → C₂) (vC : C₃ → C₂)
    (hu_f : ∀ a₁, f₂ (uA a₁) = uB (f₁ a₁)) (hv_f : ∀ a₃, f₂ (vA a₃) = vB (f₃ a₃))
    (hu_g : ∀ c₁, g₂ (uC c₁) = uB (g₁ c₁)) (hv_g : ∀ c₃, g₂ (vC c₃) = vB (g₃ c₃))
    (p : _root_.Function.Pullback
      (map uA uC uB hu_f hu_g : f₁.Pullback g₁ → f₂.Pullback g₂)
      (map vA vC vB hv_f hv_g : f₃.Pullback g₃ → f₂.Pullback g₂)) :
    (threeByThreeEquiv f₁ g₁ f₂ g₂ f₃ g₃ uA vA uB vB uC vC
      hu_f hv_f hu_g hv_g p).snd.snd = p.snd.snd :=
  rfl

/-- Top-left projection `(·.fst.fst)` of the inverse of
`PaperLib.Function.Pullback.threeByThreeEquiv`. -/
@[simp, grind =]
theorem threeByThreeEquiv_symm_fst_fst {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Type*}
    (f₁ : A₁ → B₁) (g₁ : C₁ → B₁) (f₂ : A₂ → B₂) (g₂ : C₂ → B₂)
    (f₃ : A₃ → B₃) (g₃ : C₃ → B₃)
    (uA : A₁ → A₂) (vA : A₃ → A₂) (uB : B₁ → B₂) (vB : B₃ → B₂)
    (uC : C₁ → C₂) (vC : C₃ → C₂)
    (hu_f : ∀ a₁, f₂ (uA a₁) = uB (f₁ a₁)) (hv_f : ∀ a₃, f₂ (vA a₃) = vB (f₃ a₃))
    (hu_g : ∀ c₁, g₂ (uC c₁) = uB (g₁ c₁)) (hv_g : ∀ c₃, g₂ (vC c₃) = vB (g₃ c₃))
    (q : _root_.Function.Pullback
      (map f₁ f₃ f₂ (fun a₁ ↦ (hu_f a₁).symm) (fun a₃ ↦ (hv_f a₃).symm) :
        uA.Pullback vA → uB.Pullback vB)
      (map g₁ g₃ g₂ (fun c₁ ↦ (hu_g c₁).symm) (fun c₃ ↦ (hv_g c₃).symm) :
        uC.Pullback vC → uB.Pullback vB)) :
    ((threeByThreeEquiv f₁ g₁ f₂ g₂ f₃ g₃ uA vA uB vB uC vC
      hu_f hv_f hu_g hv_g).symm q).fst.fst = q.fst.fst :=
  rfl

/-- Top-right projection `(·.fst.snd)` of the inverse of
`PaperLib.Function.Pullback.threeByThreeEquiv`. -/
@[simp, grind =]
theorem threeByThreeEquiv_symm_fst_snd {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Type*}
    (f₁ : A₁ → B₁) (g₁ : C₁ → B₁) (f₂ : A₂ → B₂) (g₂ : C₂ → B₂)
    (f₃ : A₃ → B₃) (g₃ : C₃ → B₃)
    (uA : A₁ → A₂) (vA : A₃ → A₂) (uB : B₁ → B₂) (vB : B₃ → B₂)
    (uC : C₁ → C₂) (vC : C₃ → C₂)
    (hu_f : ∀ a₁, f₂ (uA a₁) = uB (f₁ a₁)) (hv_f : ∀ a₃, f₂ (vA a₃) = vB (f₃ a₃))
    (hu_g : ∀ c₁, g₂ (uC c₁) = uB (g₁ c₁)) (hv_g : ∀ c₃, g₂ (vC c₃) = vB (g₃ c₃))
    (q : _root_.Function.Pullback
      (map f₁ f₃ f₂ (fun a₁ ↦ (hu_f a₁).symm) (fun a₃ ↦ (hv_f a₃).symm) :
        uA.Pullback vA → uB.Pullback vB)
      (map g₁ g₃ g₂ (fun c₁ ↦ (hu_g c₁).symm) (fun c₃ ↦ (hv_g c₃).symm) :
        uC.Pullback vC → uB.Pullback vB)) :
    ((threeByThreeEquiv f₁ g₁ f₂ g₂ f₃ g₃ uA vA uB vB uC vC
      hu_f hv_f hu_g hv_g).symm q).fst.snd = q.snd.fst :=
  rfl

/-- Bottom-left projection `(·.snd.fst)` of the inverse of
`PaperLib.Function.Pullback.threeByThreeEquiv`. -/
@[simp, grind =]
theorem threeByThreeEquiv_symm_snd_fst {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Type*}
    (f₁ : A₁ → B₁) (g₁ : C₁ → B₁) (f₂ : A₂ → B₂) (g₂ : C₂ → B₂)
    (f₃ : A₃ → B₃) (g₃ : C₃ → B₃)
    (uA : A₁ → A₂) (vA : A₃ → A₂) (uB : B₁ → B₂) (vB : B₃ → B₂)
    (uC : C₁ → C₂) (vC : C₃ → C₂)
    (hu_f : ∀ a₁, f₂ (uA a₁) = uB (f₁ a₁)) (hv_f : ∀ a₃, f₂ (vA a₃) = vB (f₃ a₃))
    (hu_g : ∀ c₁, g₂ (uC c₁) = uB (g₁ c₁)) (hv_g : ∀ c₃, g₂ (vC c₃) = vB (g₃ c₃))
    (q : _root_.Function.Pullback
      (map f₁ f₃ f₂ (fun a₁ ↦ (hu_f a₁).symm) (fun a₃ ↦ (hv_f a₃).symm) :
        uA.Pullback vA → uB.Pullback vB)
      (map g₁ g₃ g₂ (fun c₁ ↦ (hu_g c₁).symm) (fun c₃ ↦ (hv_g c₃).symm) :
        uC.Pullback vC → uB.Pullback vB)) :
    ((threeByThreeEquiv f₁ g₁ f₂ g₂ f₃ g₃ uA vA uB vB uC vC
      hu_f hv_f hu_g hv_g).symm q).snd.fst = q.fst.snd :=
  rfl

/-- Bottom-right projection `(·.snd.snd)` of the inverse of
`PaperLib.Function.Pullback.threeByThreeEquiv`. -/
@[simp, grind =]
theorem threeByThreeEquiv_symm_snd_snd {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Type*}
    (f₁ : A₁ → B₁) (g₁ : C₁ → B₁) (f₂ : A₂ → B₂) (g₂ : C₂ → B₂)
    (f₃ : A₃ → B₃) (g₃ : C₃ → B₃)
    (uA : A₁ → A₂) (vA : A₃ → A₂) (uB : B₁ → B₂) (vB : B₃ → B₂)
    (uC : C₁ → C₂) (vC : C₃ → C₂)
    (hu_f : ∀ a₁, f₂ (uA a₁) = uB (f₁ a₁)) (hv_f : ∀ a₃, f₂ (vA a₃) = vB (f₃ a₃))
    (hu_g : ∀ c₁, g₂ (uC c₁) = uB (g₁ c₁)) (hv_g : ∀ c₃, g₂ (vC c₃) = vB (g₃ c₃))
    (q : _root_.Function.Pullback
      (map f₁ f₃ f₂ (fun a₁ ↦ (hu_f a₁).symm) (fun a₃ ↦ (hv_f a₃).symm) :
        uA.Pullback vA → uB.Pullback vB)
      (map g₁ g₃ g₂ (fun c₁ ↦ (hu_g c₁).symm) (fun c₃ ↦ (hv_g c₃).symm) :
        uC.Pullback vC → uB.Pullback vB)) :
    ((threeByThreeEquiv f₁ g₁ f₂ g₂ f₃ g₃ uA vA uB vB uC vC
      hu_f hv_f hu_g hv_g).symm q).snd.snd = q.snd.snd :=
  rfl

end Fubini

end Pullback

end PaperLib.Function

namespace PaperLib.AlgebraicGeometry.Shtuka

section CyclicChain

/-- The cyclic Frobenius-shift map $\Phi_S^r : S^r \to (S \times S)^r$ sending a state tuple
$(\xi_0, \dots, \xi_{r-1})$ to $(\xi_i, \xi_{i+1})$ for $i + 1 < r$ and to
$(\xi_{r-1}, \mathrm{frob}(\xi_0))$ at the final index. -/
@[expose]
def phiShift {S : Type*} (r : ℕ) (frob : S → S) (ξ : Fin r → S) (i : Fin r) : S × S :=
  (ξ i, if hlt : i.val + 1 < r then ξ ⟨i.val + 1, hlt⟩ else frob (ξ ⟨0, Nat.zero_lt_of_lt i.isLt⟩))

/-- Explicit formula for `PaperLib.AlgebraicGeometry.Shtuka.phiShift`. -/
theorem phiShift_def {S : Type*} (r : ℕ) (frob : S → S) (ξ : Fin r → S) (i : Fin r) :
    phiShift r frob ξ i =
      (ξ i, if hlt : i.val + 1 < r then ξ ⟨i.val + 1, hlt⟩
        else frob (ξ ⟨0, Nat.zero_lt_of_lt i.isLt⟩)) :=
  rfl

/-- First coordinate of `PaperLib.AlgebraicGeometry.Shtuka.phiShift`. -/
@[simp, grind =]
theorem phiShift_fst {S : Type*} (r : ℕ) (frob : S → S) (ξ : Fin r → S) (i : Fin r) :
    (phiShift r frob ξ i).1 = ξ i :=
  rfl

/-- Second coordinate of `PaperLib.AlgebraicGeometry.Shtuka.phiShift`. -/
@[simp, grind =]
theorem phiShift_snd {S : Type*} (r : ℕ) (frob : S → S) (ξ : Fin r → S) (i : Fin r) :
    (phiShift r frob ξ i).2 =
      if hlt : i.val + 1 < r then ξ ⟨i.val + 1, hlt⟩
      else frob (ξ ⟨0, Nat.zero_lt_of_lt i.isLt⟩) :=
  rfl

/-- Second coordinate of `PaperLib.AlgebraicGeometry.Shtuka.phiShift` at a non-terminal step
`i.val + 1 < r`. -/
theorem phiShift_snd_of_lt {S : Type*} (r : ℕ) (frob : S → S) (ξ : Fin r → S) (i : Fin r)
    (hlt : i.val + 1 < r) :
    (phiShift r frob ξ i).2 = ξ ⟨i.val + 1, hlt⟩ :=
  by simp [hlt]

/-- Second coordinate of `PaperLib.AlgebraicGeometry.Shtuka.phiShift` at the cyclic wrap step
`i.val + 1 = r`. -/
theorem phiShift_snd_of_eq {S : Type*} (r : ℕ) (frob : S → S) (ξ : Fin r → S) (i : Fin r)
    (heq : i.val + 1 = r) :
    (phiShift r frob ξ i).2 = frob (ξ ⟨0, Nat.zero_lt_of_lt i.isLt⟩) :=
  by simp [heq]

/-- Endpoint compatibility predicate asserting that a state tuple `ξ : Fin r → S` and a step
tuple `h : Fin r → H₁` form an $r$-step shtuka chain with respect to projections
`pr₀ pr₁ : H₁ → S` and Frobenius map `frob : S → S`. -/
class IsShtukaChain {S H₁ : Type*} (pr₀ pr₁ : H₁ → S) (frob : S → S) {r : ℕ}
    (ξ : Fin r → S) (h : Fin r → H₁) : Prop where
  /-- Left endpoint compatibility `pr₀ (h i) = ξ i` at every index `i`. -/
  pr₀_eq : ∀ i : Fin r, pr₀ (h i) = ξ i
  /-- Right endpoint compatibility `pr₁ (h i) = ξ (i + 1)` for `i + 1 < r` and cyclic wrap
  `pr₁ (h (r - 1)) = frob (ξ 0)` at the final step. -/
  pr₁_eq : ∀ i : Fin r,
    pr₁ (h i) = if hlt : i.val + 1 < r then ξ ⟨i.val + 1, hlt⟩
      else frob (ξ ⟨0, Nat.zero_lt_of_lt i.isLt⟩)

/-- Fieldwise characterization of `PaperLib.AlgebraicGeometry.Shtuka.IsShtukaChain`. -/
@[grind =]
theorem isShtukaChain_iff {S H₁ : Type*} (pr₀ pr₁ : H₁ → S) (frob : S → S) {r : ℕ}
    (ξ : Fin r → S) (h : Fin r → H₁) :
    IsShtukaChain pr₀ pr₁ frob ξ h ↔
      (∀ i : Fin r, pr₀ (h i) = ξ i) ∧
        ∀ i : Fin r,
          pr₁ (h i) = if hlt : i.val + 1 < r then ξ ⟨i.val + 1, hlt⟩
            else frob (ξ ⟨0, Nat.zero_lt_of_lt i.isLt⟩) :=
  ⟨fun hc ↦ ⟨hc.pr₀_eq, hc.pr₁_eq⟩, fun ⟨h₀, h₁⟩ ↦ ⟨h₀, h₁⟩⟩

/-- Left endpoint identity `pr₀ (h i) = ξ i` for an $r$-step shtuka chain. -/
theorem IsShtukaChain.pr₀_step {S H₁ : Type*} {pr₀ pr₁ : H₁ → S} {frob : S → S} {r : ℕ}
    {ξ : Fin r → S} {h : Fin r → H₁} (hc : IsShtukaChain pr₀ pr₁ frob ξ h) (i : Fin r) :
    pr₀ (h i) = ξ i :=
  hc.pr₀_eq i

/-- Right endpoint identity for an $r$-step shtuka chain. -/
theorem IsShtukaChain.pr₁_step {S H₁ : Type*} {pr₀ pr₁ : H₁ → S} {frob : S → S} {r : ℕ}
    {ξ : Fin r → S} {h : Fin r → H₁} (hc : IsShtukaChain pr₀ pr₁ frob ξ h) (i : Fin r) :
    pr₁ (h i) =
      if hlt : i.val + 1 < r then ξ ⟨i.val + 1, hlt⟩
      else frob (ξ ⟨0, Nat.zero_lt_of_lt i.isLt⟩) :=
  hc.pr₁_eq i

/-- Characterization of `PaperLib.AlgebraicGeometry.Shtuka.IsShtukaChain` via pointwise agreement
with `PaperLib.AlgebraicGeometry.Shtuka.phiShift`. -/
theorem isShtukaChain_iff_phiShift {S H₁ : Type*} (pr₀ pr₁ : H₁ → S) (frob : S → S) {r : ℕ}
    (ξ : Fin r → S) (h : Fin r → H₁) :
    IsShtukaChain pr₀ pr₁ frob ξ h ↔
      ∀ i : Fin r, phiShift r frob ξ i = (pr₀ (h i), pr₁ (h i)) :=
  ⟨fun hc i ↦ Prod.ext (hc.pr₀_step i).symm (hc.pr₁_step i).symm,
    fun hφ ↦ ⟨fun i ↦ (congrArg Prod.fst (hφ i)).symm,
      fun i ↦ (congrArg Prod.snd (hφ i)).symm⟩⟩

/-- Canonical equivalence between the subtype of $r$-step shtuka chains `(ξ, h)` and the fibered
product of `phiShift r frob` with the $r$-fold endpoint projection
`fun h i ↦ (pr₀ (h i), pr₁ (h i))`. -/
@[expose]
def shtukaChainEquivPullback {S H₁ : Type*} (pr₀ pr₁ : H₁ → S) (frob : S → S) (r : ℕ) :
    {p : (Fin r → S) × (Fin r → H₁) // IsShtukaChain pr₀ pr₁ frob p.1 p.2} ≃
      _root_.Function.Pullback (phiShift r frob)
        (fun (h : Fin r → H₁) (i : Fin r) ↦ (pr₀ (h i), pr₁ (h i))) where
  toFun c :=
    ⟨c.1, funext ((isShtukaChain_iff_phiShift pr₀ pr₁ frob c.1.1 c.1.2).mp c.2)⟩
  invFun p :=
    ⟨p.1, (isShtukaChain_iff_phiShift pr₀ pr₁ frob p.fst p.snd).mpr
      (congrFun (PaperLib.Function.Pullback.condition p))⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Explicit construction of `PaperLib.AlgebraicGeometry.Shtuka.shtukaChainEquivPullback`. -/
theorem shtukaChainEquivPullback_def {S H₁ : Type*} (pr₀ pr₁ : H₁ → S) (frob : S → S) (r : ℕ) :
    shtukaChainEquivPullback pr₀ pr₁ frob r =
      { toFun := fun c ↦
          ⟨c.1, funext ((isShtukaChain_iff_phiShift pr₀ pr₁ frob c.1.1 c.1.2).mp c.2)⟩
        invFun := fun p ↦
          ⟨p.1, (isShtukaChain_iff_phiShift pr₀ pr₁ frob p.fst p.snd).mpr
            (congrFun (PaperLib.Function.Pullback.condition p))⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl } :=
  rfl

/-- First projection of `PaperLib.AlgebraicGeometry.Shtuka.shtukaChainEquivPullback`. -/
@[simp, grind =]
theorem fst_shtukaChainEquivPullback_apply {S H₁ : Type*} (pr₀ pr₁ : H₁ → S) (frob : S → S)
    (r : ℕ) (c : {p : (Fin r → S) × (Fin r → H₁) // IsShtukaChain pr₀ pr₁ frob p.1 p.2}) :
    (shtukaChainEquivPullback pr₀ pr₁ frob r c).fst = c.1.1 :=
  rfl

/-- Second projection of `PaperLib.AlgebraicGeometry.Shtuka.shtukaChainEquivPullback`. -/
@[simp, grind =]
theorem snd_shtukaChainEquivPullback_apply {S H₁ : Type*} (pr₀ pr₁ : H₁ → S) (frob : S → S)
    (r : ℕ) (c : {p : (Fin r → S) × (Fin r → H₁) // IsShtukaChain pr₀ pr₁ frob p.1 p.2}) :
    (shtukaChainEquivPullback pr₀ pr₁ frob r c).snd = c.1.2 :=
  rfl

/-- State tuple component of the inverse of
`PaperLib.AlgebraicGeometry.Shtuka.shtukaChainEquivPullback`. -/
@[simp, grind =]
theorem fst_coe_shtukaChainEquivPullback_symm_apply {S H₁ : Type*} (pr₀ pr₁ : H₁ → S)
    (frob : S → S) (r : ℕ)
    (p : _root_.Function.Pullback (phiShift r frob)
      (fun (h : Fin r → H₁) (i : Fin r) ↦ (pr₀ (h i), pr₁ (h i)))) :
    (((shtukaChainEquivPullback pr₀ pr₁ frob r).symm p :
      (Fin r → S) × (Fin r → H₁))).1 = p.fst :=
  rfl

/-- Step tuple component of the inverse of
`PaperLib.AlgebraicGeometry.Shtuka.shtukaChainEquivPullback`. -/
@[simp, grind =]
theorem snd_coe_shtukaChainEquivPullback_symm_apply {S H₁ : Type*} (pr₀ pr₁ : H₁ → S)
    (frob : S → S) (r : ℕ)
    (p : _root_.Function.Pullback (phiShift r frob)
      (fun (h : Fin r → H₁) (i : Fin r) ↦ (pr₀ (h i), pr₁ (h i)))) :
    (((shtukaChainEquivPullback pr₀ pr₁ frob r).symm p :
      (Fin r → S) × (Fin r → H₁))).2 = p.snd :=
  rfl

end CyclicChain

section Witnesses

/-- Cyclic shift map `x ↦ (x + k) mod (r + 1)` on `Fin (r + 1)`. -/
@[expose]
def cyclicPerm (r k : ℕ) (x : Fin (r + 1)) : Fin (r + 1) :=
  ⟨(x.val + k) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩

/-- Explicit formula for `PaperLib.AlgebraicGeometry.Shtuka.cyclicPerm`. -/
theorem cyclicPerm_def (r k : ℕ) (x : Fin (r + 1)) :
    cyclicPerm r k x = ⟨(x.val + k) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩ :=
  rfl

/-- Underlying natural-number value of `PaperLib.AlgebraicGeometry.Shtuka.cyclicPerm`. -/
@[simp, grind =]
theorem val_cyclicPerm (r k : ℕ) (x : Fin (r + 1)) :
    (cyclicPerm r k x).val = (x.val + k) % (r + 1) :=
  rfl

/-- Canonical injective state tuple `i ↦ i + 1` in `Fin (r + 1)` for the cyclic-shift shtuka
chain witness. -/
@[expose]
def cyclicPermStates (r : ℕ) (i : Fin r) : Fin (r + 1) :=
  ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Explicit formula for `PaperLib.AlgebraicGeometry.Shtuka.cyclicPermStates`. -/
theorem cyclicPermStates_def (r : ℕ) (i : Fin r) :
    cyclicPermStates r i = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ :=
  rfl

/-- Underlying natural-number value of `PaperLib.AlgebraicGeometry.Shtuka.cyclicPermStates`. -/
@[simp, grind =]
theorem val_cyclicPermStates (r : ℕ) (i : Fin r) :
    (cyclicPermStates r i).val = i.val + 1 :=
  rfl

/-- Canonical step tuple `i ↦ i` in `Fin (r + 1)` for the cyclic-shift shtuka chain witness. -/
@[expose]
def cyclicPermSteps (r : ℕ) (i : Fin r) : Fin (r + 1) :=
  ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/-- Explicit formula for `PaperLib.AlgebraicGeometry.Shtuka.cyclicPermSteps`. -/
theorem cyclicPermSteps_def (r : ℕ) (i : Fin r) :
    cyclicPermSteps r i = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ :=
  rfl

/-- Underlying natural-number value of `PaperLib.AlgebraicGeometry.Shtuka.cyclicPermSteps`. -/
@[simp, grind =]
theorem val_cyclicPermSteps (r : ℕ) (i : Fin r) :
    (cyclicPermSteps r i).val = i.val :=
  rfl

/-- For every `r : ℕ`, `(cyclicPermStates r, cyclicPermSteps r)` forms a shtuka chain on
`Fin (r + 1)` with projections `cyclicPerm r 1`, `cyclicPerm r 2`, and Frobenius
`cyclicPerm r r`. -/
theorem isShtukaChain_cyclicPerm (r : ℕ) :
    IsShtukaChain (cyclicPerm r 1) (cyclicPerm r 2) (cyclicPerm r r)
      (cyclicPermStates r) (cyclicPermSteps r) where
  pr₀_eq i := Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt))
  pr₁_eq i := by
    by_cases hlt : i.val + 1 < r
    · simp only [hlt, ↓reduceDIte]
      exact Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt))
    · simp only [hlt, ↓reduceDIte]
      refine Fin.ext ?_
      simp only [val_cyclicPerm, val_cyclicPermStates, val_cyclicPermSteps]
      have hi := i.isLt
      have h1 : i.val + 2 = r + 1 := by omega
      have h2 : 0 + 1 + r = r + 1 := by omega
      rw [h1, h2]

/-- Non-vacuity witness for every `r ≥ 2`: on the nontrivial finite type `Fin (r + 1)`, there
exist non-identity projections `pr₀ ≠ pr₁` and Frobenius `frob ≠ id` together with an $r$-step
shtuka chain `(ξ, h)` having injective states `ξ`. -/
theorem exists_isShtukaChain (r : ℕ) (hr : 2 ≤ r) :
    ∃ (S : Type), Nontrivial S ∧
      ∃ (pr₀ pr₁ frob : S → S) (ξ h : Fin r → S),
        pr₀ ≠ id ∧ pr₁ ≠ id ∧ pr₀ ≠ pr₁ ∧ frob ≠ id ∧
          _root_.Function.Injective ξ ∧ IsShtukaChain pr₀ pr₁ frob ξ h := by
  have hr1 : 1 < r + 1 := Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_two hr)
  have hr2 : 2 < r + 1 := Nat.lt_succ_of_le hr
  have hrr : r < r + 1 := Nat.lt_succ_self r
  refine ⟨Fin (r + 1),
    ⟨⟨⟨0, Nat.succ_pos r⟩, ⟨1, hr1⟩, fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)⟩,
    cyclicPerm r 1, cyclicPerm r 2, cyclicPerm r r, cyclicPermStates r, cyclicPermSteps r,
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    fun i j hij ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val hij)),
    isShtukaChain_cyclicPerm r⟩⟩
  · have h0 := congrArg Fin.val (congrFun h ⟨0, Nat.succ_pos r⟩)
    simp only [val_cyclicPerm, id_eq, Nat.zero_add, Nat.mod_eq_of_lt hr1] at h0
    exact Nat.one_ne_zero h0
  · have h0 := congrArg Fin.val (congrFun h ⟨0, Nat.succ_pos r⟩)
    simp only [val_cyclicPerm, id_eq, Nat.zero_add, Nat.mod_eq_of_lt hr2] at h0
    omega
  · have h0 := congrArg Fin.val (congrFun h ⟨0, Nat.succ_pos r⟩)
    simp only [val_cyclicPerm, Nat.zero_add, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h0
    omega
  · have h0 := congrArg Fin.val (congrFun h ⟨0, Nat.succ_pos r⟩)
    simp only [val_cyclicPerm, id_eq, Nat.zero_add, Nat.mod_eq_of_lt hrr] at h0
    omega

/-- Non-tautology witness on `Fin (r + 1)` for every `r ≥ 2`: there exist state and step tuples
violating `IsShtukaChain` for `(cyclicPerm r 1, cyclicPerm r 2, cyclicPerm r r)`. -/
theorem exists_not_isShtukaChain (r : ℕ) (hr : 2 ≤ r) :
    ∃ (ξ h : Fin r → Fin (r + 1)),
      ¬ IsShtukaChain (cyclicPerm r 1) (cyclicPerm r 2) (cyclicPerm r r) ξ h := by
  refine ⟨fun _ ↦ ⟨0, Nat.succ_pos r⟩, cyclicPermSteps r, fun hc ↦ ?_⟩
  have hr0 : 0 < r := Nat.lt_of_lt_of_le Nat.zero_lt_two hr
  have hr1 : 1 < r + 1 := Nat.succ_lt_succ hr0
  have h0 := congrArg Fin.val (hc.pr₀_step ⟨0, hr0⟩)
  simp only [val_cyclicPerm, val_cyclicPermSteps, Nat.zero_add, Nat.mod_eq_of_lt hr1] at h0
  exact Nat.one_ne_zero h0

end Witnesses

end PaperLib.AlgebraicGeometry.Shtuka
