module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.LinearAlgebra.Finsupp.ReducedFree

import all TauCeti.LinearAlgebra.Finsupp.ReducedFree

/-!
# Reduced Free Modules: Universal Equivalences, Augmentation Splitting, Bases, and Smash Products

This module develops the structural linear algebra of `TauCeti.ReducedFreeModule` on a pointed type
$(\alpha, a)$ over a ring $R$, establishing its universal pointed-map equivalence, canonical
augmentation splitting, punctured free basis, pointed equivalences, disjoint-basepoint `Option`
realization, wedge-sum decomposition, and smash-product tensor isomorphism.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ReducedFreeModule.liftLinearEquiv`: $S$-linear equivalence between
  $\ker(\mathrm{proj}_a : (\alpha \to M) \to_S M)$ and `ReducedFreeModule R a →ₗ[R] M`.
- `PaperLib.ReducedFreeModule.sectionMap`, `PaperLib.ReducedFreeModule.finsuppProdEquiv`: canonical
  $R$-linear section (`mk R x ↦ δ_x - δ_a`) onto the augmentation kernel and splitting
  $(\alpha \to_0 R) \simeq_R \mathrm{ReducedFreeModule}(R, a) \times R$.
- `PaperLib.ReducedFreeModule.equivFinsuppNe`, `PaperLib.ReducedFreeModule.basisNe`: punctured
  coordinate equivalence with $(\{x : \alpha \mid x \ne a\} \to_0 R)$ and free $R$-basis.
- `PaperLib.ReducedFreeModule.congr`, `PaperLib.ReducedFreeModule.optionNoneEquiv`,
  `PaperLib.ReducedFreeModule.wedgeProdEquiv`: pointed-equivalence functoriality, choice-free
  disjoint-basepoint equivalence on $(\mathrm{Option}\,\alpha, \mathrm{none})$, and wedge-sum
  coproduct equivalence.
- `PaperLib.ReducedFreeModule.smashOption`, `PaperLib.ReducedFreeModule.smashOptionTensorEquiv`:
  smash product of pointed `Option` types and tensor equivalence over a commutative ring $R$.

## Main results

- `PaperLib.ReducedFreeModule.liftLinearEquiv_apply`,
  `PaperLib.ReducedFreeModule.liftLinearEquiv_apply_mk`,
  `PaperLib.ReducedFreeModule.liftLinearEquiv_symm_apply_coe`: universal lifting equivalence API.
- `PaperLib.ReducedFreeModule.mk_def`, `PaperLib.ReducedFreeModule.quotient_mk_single`,
  `PaperLib.ReducedFreeModule.sectionMap_mk`, `PaperLib.ReducedFreeModule.mkQ_comp_sectionMap`,
  `PaperLib.ReducedFreeModule.quotient_mk_sectionMap`,
  `PaperLib.ReducedFreeModule.sectionMap_injective`,
  `PaperLib.ReducedFreeModule.linearCombination_one_sectionMap`,
  `PaperLib.ReducedFreeModule.range_sectionMap`,
  `PaperLib.ReducedFreeModule.finsuppProdEquiv_apply_fst`,
  `PaperLib.ReducedFreeModule.finsuppProdEquiv_apply_snd`,
  `PaperLib.ReducedFreeModule.finsuppProdEquiv_single`,
  `PaperLib.ReducedFreeModule.finsuppProdEquiv_symm_apply`: canonical augmentation splitting and
  section properties.
- `PaperLib.ReducedFreeModule.equivFinsuppNe_mk_of_ne`,
  `PaperLib.ReducedFreeModule.equivFinsuppNe_symm_single`,
  `PaperLib.ReducedFreeModule.basisNe_apply`, `PaperLib.ReducedFreeModule.basisNe_repr`,
  `PaperLib.ReducedFreeModule.linearIndependent_mk_ne`,
  `PaperLib.ReducedFreeModule.instModuleFree`, `PaperLib.ReducedFreeModule.instSubsingleton`,
  `PaperLib.ReducedFreeModule.nontrivial_iff`: punctured free basis, freeness, subsingleton
  criterion, and nontriviality characterization.
- `PaperLib.ReducedFreeModule.congr_mk`, `PaperLib.ReducedFreeModule.congr_toLinearMap`,
  `PaperLib.ReducedFreeModule.congr_symm`, `PaperLib.ReducedFreeModule.congr_refl`,
  `PaperLib.ReducedFreeModule.congr_trans`,
  `PaperLib.ReducedFreeModule.optionNoneEquiv_mk_some`,
  `PaperLib.ReducedFreeModule.optionNoneEquiv_symm_single`,
  `PaperLib.ReducedFreeModule.wedgeProdEquiv_toLinearMap`,
  `PaperLib.ReducedFreeModule.wedgeProdEquiv_symm_toLinearMap`,
  `PaperLib.ReducedFreeModule.wedgeProdEquiv_apply`,
  `PaperLib.ReducedFreeModule.wedgeProdEquiv_symm_mk_left`,
  `PaperLib.ReducedFreeModule.wedgeProdEquiv_symm_mk_right`: pointed equivalences, disjoint
  basepoint, and wedge-sum coproduct characterizations.
- `PaperLib.ReducedFreeModule.smashOption_some_some`,
  `PaperLib.ReducedFreeModule.smashOption_none_left`,
  `PaperLib.ReducedFreeModule.smashOption_none_right`,
  `PaperLib.ReducedFreeModule.smashOptionTensorEquiv_toLinearMap`,
  `PaperLib.ReducedFreeModule.smashOptionTensorEquiv_symm_toLinearMap`,
  `PaperLib.ReducedFreeModule.smashOptionTensorEquiv_tmul_mk`,
  `PaperLib.ReducedFreeModule.smashOptionTensorEquiv_symm_mk_some`: smash-product tensor
  isomorphism identities.

## References

* A. Hatcher, *Algebraic Topology* (2001), Cambridge University Press.
* N. Bourbaki, *Algebra. I. Chapters 1–3* (1998), Springer-Verlag, Berlin, ISBN 3-540-64243-9.

## Tags

reduced free module, pointed set, augmentation splitting, free basis, wedge sum, smash product
-/

public section

universe u v w

open scoped TensorProduct

namespace PaperLib.ReducedFreeModule

open _root_.TauCeti (ReducedFreeModule)
open _root_.TauCeti.ReducedFreeModule

noncomputable section

section LiftLinearEquiv

variable (R S : Type*) [Ring R] [Semiring S] {α : Type u} (a : α)
  (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [SMulCommClass R S M]

/-- Universal pointed-map equivalence: the kernel of evaluation at the basepoint $a$ on all
functions $\alpha \to M$ is $S$-linearly equivalent to $R$-linear maps out of
`ReducedFreeModule R a`, when the $R$- and $S$-module structures on $M$ commute. -/
def liftLinearEquiv :
    LinearMap.ker (LinearMap.proj a : (α → M) →ₗ[S] M) ≃ₗ[S] (ReducedFreeModule R a →ₗ[R] M) where
  toFun f := lift R f.1 f.2
  map_add' f g := linearMap_ext fun x ↦ by
    rw [lift_mk R (f + g).1 (f + g).2 x, LinearMap.add_apply, lift_mk R f.1 f.2 x,
      lift_mk R g.1 g.2 x]
    rfl
  map_smul' s f := linearMap_ext fun x ↦ by
    rw [lift_mk R (s • f).1 (s • f).2 x, LinearMap.smul_apply, lift_mk R f.1 f.2 x]
    rfl
  invFun g := ⟨fun x ↦ g (mk R x), by simp⟩
  left_inv f := Subtype.ext <| funext fun x ↦ lift_mk R f.1 f.2 x
  right_inv g := linearMap_ext fun x ↦ lift_mk R (fun y ↦ g (mk R y)) (by simp) x

/-- Applying `liftLinearEquiv` to $f \in \ker(\mathrm{proj}_a)$ yields `lift R f.1 f.2`. -/
@[simp, grind =]
theorem liftLinearEquiv_apply (f : LinearMap.ker (LinearMap.proj a : (α → M) →ₗ[S] M)) :
    liftLinearEquiv R S a M f = lift R f.1 f.2 := by rfl

/-- Evaluating `liftLinearEquiv R S a M f` at `mk R x` recovers `f.1 x`. -/
@[grind =]
theorem liftLinearEquiv_apply_mk (f : LinearMap.ker (LinearMap.proj a : (α → M) →ₗ[S] M))
    (x : α) :
    liftLinearEquiv R S a M f (mk R x) = f.1 x :=
  lift_mk R f.1 f.2 x

/-- Evaluating `(liftLinearEquiv R S a M).symm g` at $x \in \alpha$ yields `g (mk R x)`. -/
@[simp, grind =]
theorem liftLinearEquiv_symm_apply_coe (g : ReducedFreeModule R a →ₗ[R] M) (x : α) :
    ((liftLinearEquiv R S a M).symm g : α → M) x = g (mk R x) := by rfl

end LiftLinearEquiv

section SplittingAndBasis

variable (R : Type*) [Ring R] {α : Type u}

/-- Quotient-coset characterization of the generator `mk R x` in `ReducedFreeModule R a`. -/
theorem mk_def {a : α} (x : α) :
    mk R (a := a) x = Submodule.Quotient.mk (Finsupp.single x 1) := by rfl

variable (a : α)

/-- Projecting `Finsupp.single x r` into `ReducedFreeModule R a` yields `r • mk R x`. -/
@[scoped simp, scoped grind =]
theorem quotient_mk_single (x : α) (r : R) :
    (Submodule.Quotient.mk (Finsupp.single x r) : ReducedFreeModule R a) = r • mk R x := by
  rw [mk_def, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]

/-- Canonical $R$-linear section of the quotient projection $(\alpha \to_0 R) \to$
`ReducedFreeModule R a`, sending each generator `mk R x` to
`Finsupp.single x 1 - Finsupp.single a 1`. -/
def sectionMap : ReducedFreeModule R a →ₗ[R] (α →₀ R) :=
  lift R (fun x ↦ Finsupp.single x 1 - Finsupp.single a 1) (sub_self _)

/-- Evaluating `sectionMap R a` at `mk R x` yields `Finsupp.single x 1 - Finsupp.single a 1`. -/
@[simp, grind =]
theorem sectionMap_mk (x : α) :
    sectionMap R a (mk R x) = Finsupp.single x 1 - Finsupp.single a 1 := by
  rw [sectionMap, lift_mk]

/-- Composing the quotient projection `(R ∙ Finsupp.single a 1).mkQ` with `sectionMap R a` yields
the identity on `ReducedFreeModule R a`. -/
@[simp]
theorem mkQ_comp_sectionMap :
    (R ∙ Finsupp.single a (1 : R)).mkQ ∘ₗ sectionMap R a = LinearMap.id :=
  linearMap_ext fun _ ↦ by simp [one_smul]

/-- Projecting `sectionMap R a v` back to `ReducedFreeModule R a` recovers `v`. -/
@[simp, grind =]
theorem quotient_mk_sectionMap (v : ReducedFreeModule R a) :
    (Submodule.Quotient.mk (sectionMap R a v) : ReducedFreeModule R a) = v :=
  LinearMap.congr_fun (mkQ_comp_sectionMap R a) v

/-- The canonical section `sectionMap R a` is injective. -/
theorem sectionMap_injective : Function.Injective (sectionMap R a) :=
  Function.LeftInverse.injective (quotient_mk_sectionMap R a)

/-- Every element in the image of `sectionMap R a` has zero total coefficient sum under
`Finsupp.linearCombination R (fun _ ↦ 1)`. -/
@[simp, grind =]
theorem linearCombination_one_sectionMap (v : ReducedFreeModule R a) :
    Finsupp.linearCombination R (fun _ : α ↦ (1 : R)) (sectionMap R a v) = 0 := by
  induction v using induction_on with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | smul_mk r x => simp

private theorem self_sub_sum_single_eq_sectionMap_quotient_mk (v : α →₀ R) :
    v - Finsupp.linearCombination R (fun _ : α ↦ (1 : R)) v • Finsupp.single a 1 =
      sectionMap R a (Submodule.Quotient.mk v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, add_smul, Submodule.Quotient.mk_add, map_add, ← hf, ← hg]
    abel
  | single x r => simp [smul_sub]

/-- The range of `sectionMap R a` equals the kernel of the augmentation map
`Finsupp.linearCombination R (fun _ ↦ 1)`. -/
theorem range_sectionMap :
    LinearMap.range (sectionMap R a) =
      LinearMap.ker (Finsupp.linearCombination R (fun _ : α ↦ (1 : R))) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ linearCombination_one_sectionMap R a w, fun hv ↦
    ⟨Submodule.Quotient.mk v, ?_⟩⟩
  have h := (self_sub_sum_single_eq_sectionMap_quotient_mk R a v).symm
  rwa [hv, zero_smul, sub_zero] at h

/-- Augmentation splitting of the free module on a pointed type $(\alpha, a)$ over a ring $R$:
$(\alpha \to_0 R) \simeq_R \mathrm{ReducedFreeModule}(R, a) \times R$. -/
def finsuppProdEquiv : (α →₀ R) ≃ₗ[R] ReducedFreeModule R a × R where
  toFun v := (Submodule.Quotient.mk v, Finsupp.linearCombination R (fun _ : α ↦ (1 : R)) v)
  map_add' v w := by simp
  map_smul' r v := by simp
  invFun p := sectionMap R a p.1 + p.2 • Finsupp.single a 1
  left_inv v := by
    dsimp only
    rw [← self_sub_sum_single_eq_sectionMap_quotient_mk, sub_add_cancel]
  right_inv p := by
    rcases p with ⟨u, r⟩
    ext <;> simp

/-- First component of `finsuppProdEquiv R a v` as `Submodule.Quotient.mk v`. -/
@[simp, grind =]
theorem finsuppProdEquiv_apply_fst (v : α →₀ R) :
    (finsuppProdEquiv R a v).1 = Submodule.Quotient.mk v := by rfl

/-- Second component of `finsuppProdEquiv R a v` as `Finsupp.linearCombination R (fun _ ↦ 1) v`. -/
@[simp, grind =]
theorem finsuppProdEquiv_apply_snd (v : α →₀ R) :
    (finsuppProdEquiv R a v).2 = Finsupp.linearCombination R (fun _ : α ↦ (1 : R)) v := by rfl

/-- Evaluating `finsuppProdEquiv R a` on `Finsupp.single x r` yields `(r • mk R x, r)`. -/
@[simp, grind =]
theorem finsuppProdEquiv_single (x : α) (r : R) :
    finsuppProdEquiv R a (Finsupp.single x r) = (r • mk R x, r) := by
  ext <;> simp

/-- Evaluating `(finsuppProdEquiv R a).symm` on `p` yields
`sectionMap R a p.1 + p.2 • Finsupp.single a 1`. -/
@[simp, grind =]
theorem finsuppProdEquiv_symm_apply (p : ReducedFreeModule R a × R) :
    (finsuppProdEquiv R a).symm p = sectionMap R a p.1 + p.2 • Finsupp.single a 1 := by rfl

/-- Punctured free-module equivalence identifying `ReducedFreeModule R a` with finitely supported
functions on the punctured complement $\{x : \alpha \mid x \ne a\}$. -/
def equivFinsuppNe : ReducedFreeModule R a ≃ₗ[R] ({x : α // x ≠ a} →₀ R) :=
  LinearEquiv.ofLinearMap
    (lift R
      (fun x ↦ by
        classical
        exact if hx : x = a then 0 else Finsupp.single ⟨x, hx⟩ 1)
      (by simp))
    (Finsupp.linearCombination R fun u : {x : α // x ≠ a} ↦ mk R u.1)
    (Finsupp.lhom_ext' fun u ↦ LinearMap.ext_ring <| by simp [u.2])
    (linearMap_ext fun x ↦ by
      classical
      by_cases hx : x = a <;> simp [hx])

/-- Evaluating `equivFinsuppNe R a` on `mk R x` for $x \ne a$ yields `Finsupp.single ⟨x, hx⟩ 1`. -/
@[simp, grind =]
theorem equivFinsuppNe_mk_of_ne {x : α} (hx : x ≠ a) :
    equivFinsuppNe R a (mk R x) = Finsupp.single ⟨x, hx⟩ 1 := by
  simp [equivFinsuppNe, hx]

/-- Evaluating `(equivFinsuppNe R a).symm` on `Finsupp.single u r` yields `r • mk R u.1`. -/
@[simp, grind =]
theorem equivFinsuppNe_symm_single (u : {x : α // x ≠ a}) (r : R) :
    (equivFinsuppNe R a).symm (Finsupp.single u r) = r • mk R u.1 := by
  simp [equivFinsuppNe]

/-- The canonical free $R$-basis of `ReducedFreeModule R a` indexed by the punctured complement
$\{x : \alpha \mid x \ne a\}$. -/
def basisNe : Module.Basis {x : α // x ≠ a} R (ReducedFreeModule R a) :=
  Module.Basis.ofRepr (equivFinsuppNe R a)

/-- The basis vector `basisNe R a u` for $u \in \{x : \alpha \mid x \ne a\}$ is `mk R u.1`. -/
@[simp, grind =]
theorem basisNe_apply (u : {x : α // x ≠ a}) : basisNe R a u = mk R u.1 := by
  simp [basisNe]

/-- Coordinate representation of `basisNe R a` as `equivFinsuppNe R a`. -/
@[simp]
theorem basisNe_repr : (basisNe R a).repr = equivFinsuppNe R a := by rfl

/-- The non-basepoint generators `mk R u.1` indexed by $u \in \{x : \alpha \mid x \ne a\}$ are
$R$-linearly independent in `ReducedFreeModule R a`. -/
theorem linearIndependent_mk_ne :
    LinearIndependent R (fun u : {x : α // x ≠ a} ↦ mk R (a := a) u.1) := by
  simpa [funext (basisNe_apply R a)] using (basisNe R a).linearIndependent

/-- Every reduced free module over a ring $R$ is a free $R$-module (scoped in
`namespace PaperLib.ReducedFreeModule` to avoid a global orphan instance). -/
scoped instance instModuleFree : Module.Free R (ReducedFreeModule R a) :=
  Module.Free.of_basis (basisNe R a)

/-- When $\alpha$ is a subsingleton, `ReducedFreeModule R a` is a subsingleton (scoped in
`namespace PaperLib.ReducedFreeModule` to avoid a global orphan instance). -/
scoped instance instSubsingleton [Subsingleton α] : Subsingleton (ReducedFreeModule R a) := by
  have : IsEmpty {x : α // x ≠ a} := ⟨fun u ↦ u.2 (Subsingleton.elim u.1 a)⟩
  exact (equivFinsuppNe R a).injective.subsingleton

/-- Characterization of nontriviality of `ReducedFreeModule R a`: it is nontrivial if and only if
both the scalar ring $R$ and the pointed type $\alpha$ are nontrivial. -/
theorem nontrivial_iff :
    Nontrivial (ReducedFreeModule R a) ↔ Nontrivial R ∧ Nontrivial α := by
  rw [(equivFinsuppNe R a).toEquiv.nontrivial_congr, Finsupp.nontrivial_iff, and_comm]
  refine and_congr_right fun _ ↦ ⟨fun ⟨u⟩ ↦ ⟨⟨u.1, a, u.2⟩⟩, fun _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_ne a
  exact ⟨⟨x, hx⟩⟩

end SplittingAndBasis

section PointedEquivWedgeSmash

variable (R : Type*) [Ring R]

/-- Pointed equivalence `e : α ≃ β` sending `a` to `b` induces an $R$-linear equivalence
`ReducedFreeModule R a ≃ₗ[R] ReducedFreeModule R b`. -/
def congr {α : Type u} {β : Type v} {a : α} {b : β} (e : α ≃ β) (he : e a = b) :
    ReducedFreeModule R a ≃ₗ[R] ReducedFreeModule R b :=
  LinearEquiv.ofLinearMap
    (map R e he)
    (map R e.symm (e.symm_apply_eq.mpr he.symm))
    (linearMap_ext fun y ↦ by simp)
    (linearMap_ext fun x ↦ by simp)

/-- Applying `congr R e he` to `mk R x` yields `mk R (e x)`. -/
@[simp, grind =]
theorem congr_mk {α : Type u} {β : Type v} {a : α} {b : β} (e : α ≃ β) (he : e a = b) (x : α) :
    congr R e he (mk R x) = mk R (e x) := by
  simp [congr]

/-- Underlying linear map of `congr R e he` equals `map R e he`. -/
@[simp]
theorem congr_toLinearMap {α : Type u} {β : Type v} {a : α} {b : β} (e : α ≃ β) (he : e a = b) :
    (congr R e he).toLinearMap = map R e he := by rfl

/-- Symmetry of `congr` corresponds to inverting the pointed equivalence `e`. -/
@[simp]
theorem congr_symm {α : Type u} {β : Type v} {a : α} {b : β} (e : α ≃ β) (he : e a = b) :
    (congr R e he).symm = congr R e.symm (e.symm_apply_eq.mpr he.symm) :=
  LinearEquiv.ext fun _ ↦ rfl

/-- The identity equivalence on $(\alpha, a)$ induces `LinearEquiv.refl` on
`ReducedFreeModule R a`. -/
@[simp]
theorem congr_refl {α : Type u} (a : α) :
    congr R (Equiv.refl α) (rfl : Equiv.refl α a = a) =
      LinearEquiv.refl R (ReducedFreeModule R a) :=
  LinearEquiv.toLinearMap_injective <| linearMap_ext fun x ↦ by
    rw [congr_toLinearMap, map_mk]
    rfl

/-- Transitivity of `congr` along composable pointed equivalences `e₁` and `e₂`. -/
theorem congr_trans {α : Type u} {β : Type v} {γ : Type w} {a : α} {b : β} {c : γ}
    (e₁ : α ≃ β) (he₁ : e₁ a = b) (e₂ : β ≃ γ) (he₂ : e₂ b = c) :
    (congr R e₁ he₁).trans (congr R e₂ he₂) =
      congr R (e₁.trans e₂) (by simp [he₁, he₂]) :=
  LinearEquiv.toLinearMap_injective <| linearMap_ext fun _ ↦ by simp

/-- Choice-free $R$-linear equivalence between the reduced free module on $(\mathrm{Option}\,\alpha,
\mathrm{none})$ (adjoining a disjoint basepoint) and the unreduced free module $\alpha \to_0 R$. -/
def optionNoneEquiv (α : Type u) : ReducedFreeModule R (none : Option α) ≃ₗ[R] (α →₀ R) :=
  LinearEquiv.ofLinearMap
    (lift R (fun o : Option α ↦ o.elim 0 fun x ↦ Finsupp.single x 1) (Option.elim_none _ _))
    (Finsupp.linearCombination R fun x : α ↦ mk R (some x))
    (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
        one_smul, LinearMap.id_apply]
      rw [lift_mk]
      rfl)
    (linearMap_ext fun o ↦ by
      cases o with
      | none => simp
      | some x =>
        rw [LinearMap.comp_apply, lift_mk, Option.elim_some, Finsupp.linearCombination_single,
          one_smul, LinearMap.id_apply])

/-- Evaluating `optionNoneEquiv R α` on `mk R (some x)` yields `Finsupp.single x 1`. -/
@[simp, grind =]
theorem optionNoneEquiv_mk_some {α : Type u} (x : α) :
    optionNoneEquiv R α (mk R (some x)) = Finsupp.single x 1 := by
  change lift R (fun o : Option α ↦ o.elim 0 fun y ↦ Finsupp.single y 1) (Option.elim_none _ _)
    (mk R (some x)) = _
  rw [lift_mk, Option.elim_some]

/-- Evaluating `(optionNoneEquiv R α).symm` on `Finsupp.single x r` yields `r • mk R (some x)`. -/
@[simp, grind =]
theorem optionNoneEquiv_symm_single {α : Type u} (x : α) (r : R) :
    (optionNoneEquiv R α).symm (Finsupp.single x r) = r • mk R (some x) := by
  simp [optionNoneEquiv]

private lemma sumFinsuppLEquivProdFinsupp_single_inl {ι₁ : Type u} {ι₂ : Type v}
    (u : ι₁) (r : R) :
    Finsupp.sumFinsuppLEquivProdFinsupp R (Finsupp.single (Sum.inl u : ι₁ ⊕ ι₂) r) =
      (Finsupp.single u r, 0) := by
  ext x
  · rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp]; classical simp [Finsupp.single_apply]
  · rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]; classical simp

private lemma sumFinsuppLEquivProdFinsupp_single_inr {ι₁ : Type u} {ι₂ : Type v}
    (v : ι₂) (r : R) :
    Finsupp.sumFinsuppLEquivProdFinsupp R (Finsupp.single (Sum.inr v : ι₁ ⊕ ι₂) r) =
      (0, Finsupp.single v r) := by
  ext x
  · rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp]; classical simp
  · rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]; classical simp [Finsupp.single_apply]

/-- Wedge-sum $R$-linear equivalence: given pointed maps $i_1 : (\alpha, a) \to (\gamma, c)$ and
$i_2 : (\beta, b) \to (\gamma, c)$ whose non-basepoint fibers assemble into an equivalence
$e : \{x : \alpha \mid x \ne a\} \oplus \{y : \beta \mid y \ne b\} \simeq
\{z : \gamma \mid z \ne c\}$, the coproduct `(map R i₁ hi₁).coprod (map R i₂ hi₂)` upgrades to an
explicit $R$-linear equivalence
`(ReducedFreeModule R a × ReducedFreeModule R b) ≃ₗ[R] ReducedFreeModule R c`. -/
def wedgeProdEquiv {α : Type u} {β : Type v} {γ : Type w} {a : α} {b : β} {c : γ}
    (i₁ : α → γ) (hi₁ : i₁ a = c) (i₂ : β → γ) (hi₂ : i₂ b = c)
    (e : {x : α // x ≠ a} ⊕ {y : β // y ≠ b} ≃ {z : γ // z ≠ c})
    (he₁ : ∀ u : {x : α // x ≠ a}, (e (Sum.inl u)).1 = i₁ u.1)
    (he₂ : ∀ v : {y : β // y ≠ b}, (e (Sum.inr v)).1 = i₂ v.1) :
    (ReducedFreeModule R a × ReducedFreeModule R b) ≃ₗ[R] ReducedFreeModule R c :=
  LinearEquiv.ofLinearMap
    ((map R i₁ hi₁).coprod (map R i₂ hi₂))
    (((equivFinsuppNe R c).trans (Finsupp.mapDomain.linearEquiv R R e.symm)).trans
      ((Finsupp.sumFinsuppLEquivProdFinsupp R).trans
        ((equivFinsuppNe R a).symm.prodCongr (equivFinsuppNe R b).symm))).toLinearMap
    (linearMap_ext fun z ↦ by
      by_cases hz : z = c
      · subst hz; simp
      · obtain ⟨u | v, hs⟩ := e.surjective ⟨z, hz⟩
        · have hzu : z = i₁ u.1 := (congrArg Subtype.val hs).symm.trans (he₁ u)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
            equivFinsuppNe_mk_of_ne R c hz, Finsupp.mapDomain.coe_linearEquiv,
            Finsupp.mapDomain_single, e.symm_apply_eq.mpr hs.symm,
            sumFinsuppLEquivProdFinsupp_single_inl, LinearEquiv.prodCongr_apply,
            equivFinsuppNe_symm_single, one_smul, map_zero, LinearMap.coprod_apply, map_mk,
            LinearMap.id_apply, add_zero]
          rw [hzu]
        · have hzv : z = i₂ v.1 := (congrArg Subtype.val hs).symm.trans (he₂ v)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
            equivFinsuppNe_mk_of_ne R c hz, Finsupp.mapDomain.coe_linearEquiv,
            Finsupp.mapDomain_single, e.symm_apply_eq.mpr hs.symm,
            sumFinsuppLEquivProdFinsupp_single_inr, LinearEquiv.prodCongr_apply,
            equivFinsuppNe_symm_single, one_smul, map_zero, LinearMap.coprod_apply, map_mk,
            LinearMap.id_apply, zero_add]
          rw [hzv])
    (LinearMap.prod_ext
      (linearMap_ext fun x ↦ by
        by_cases hx : x = a
        · subst hx; simp
        · have hix : i₁ x ≠ c := he₁ ⟨x, hx⟩ ▸ (e (Sum.inl ⟨x, hx⟩)).2
          have heq : (⟨i₁ x, hix⟩ : {z : γ // z ≠ c}) = e (Sum.inl ⟨x, hx⟩) :=
            Subtype.ext (he₁ ⟨x, hx⟩).symm
          simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.coprod_apply,
            map_mk, map_zero, add_zero, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
            equivFinsuppNe_mk_of_ne R c hix, heq, Finsupp.mapDomain.coe_linearEquiv,
            Finsupp.mapDomain_single, Equiv.symm_apply_apply,
            sumFinsuppLEquivProdFinsupp_single_inl, LinearEquiv.prodCongr_apply,
            equivFinsuppNe_symm_single, one_smul, LinearMap.id_apply])
      (linearMap_ext fun y ↦ by
        by_cases hy : y = b
        · subst hy; simp
        · have hiy : i₂ y ≠ c := he₂ ⟨y, hy⟩ ▸ (e (Sum.inr ⟨y, hy⟩)).2
          have heq : (⟨i₂ y, hiy⟩ : {z : γ // z ≠ c}) = e (Sum.inr ⟨y, hy⟩) :=
            Subtype.ext (he₂ ⟨y, hy⟩).symm
          simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.coprod_apply,
            map_mk, map_zero, zero_add, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
            equivFinsuppNe_mk_of_ne R c hiy, heq, Finsupp.mapDomain.coe_linearEquiv,
            Finsupp.mapDomain_single, Equiv.symm_apply_apply,
            sumFinsuppLEquivProdFinsupp_single_inr, LinearEquiv.prodCongr_apply,
            equivFinsuppNe_symm_single, one_smul, LinearMap.id_apply]))

/-- Underlying linear map of `wedgeProdEquiv` equals `(map R i₁ hi₁).coprod (map R i₂ hi₂)`. -/
@[simp]
theorem wedgeProdEquiv_toLinearMap {α : Type u} {β : Type v} {γ : Type w} {a : α} {b : β} {c : γ}
    (i₁ : α → γ) (hi₁ : i₁ a = c) (i₂ : β → γ) (hi₂ : i₂ b = c)
    (e : {x : α // x ≠ a} ⊕ {y : β // y ≠ b} ≃ {z : γ // z ≠ c})
    (he₁ : ∀ u : {x : α // x ≠ a}, (e (Sum.inl u)).1 = i₁ u.1)
    (he₂ : ∀ v : {y : β // y ≠ b}, (e (Sum.inr v)).1 = i₂ v.1) :
    (wedgeProdEquiv R i₁ hi₁ i₂ hi₂ e he₁ he₂).toLinearMap =
      (map R i₁ hi₁).coprod (map R i₂ hi₂) := by rfl

/-- Underlying linear map of `(wedgeProdEquiv ...).symm` via punctured coordinate equivalences. -/
theorem wedgeProdEquiv_symm_toLinearMap {α : Type u} {β : Type v} {γ : Type w} {a : α} {b : β}
    {c : γ} (i₁ : α → γ) (hi₁ : i₁ a = c) (i₂ : β → γ) (hi₂ : i₂ b = c)
    (e : {x : α // x ≠ a} ⊕ {y : β // y ≠ b} ≃ {z : γ // z ≠ c})
    (he₁ : ∀ u : {x : α // x ≠ a}, (e (Sum.inl u)).1 = i₁ u.1)
    (he₂ : ∀ v : {y : β // y ≠ b}, (e (Sum.inr v)).1 = i₂ v.1) :
    (wedgeProdEquiv R i₁ hi₁ i₂ hi₂ e he₁ he₂).symm.toLinearMap =
      (((equivFinsuppNe R c).trans (Finsupp.mapDomain.linearEquiv R R e.symm)).trans
        ((Finsupp.sumFinsuppLEquivProdFinsupp R).trans
          ((equivFinsuppNe R a).symm.prodCongr (equivFinsuppNe R b).symm))).toLinearMap := by rfl

/-- Applying `wedgeProdEquiv` to `p` evaluates `map R i₁ hi₁ p.1 + map R i₂ hi₂ p.2`. -/
@[simp, grind =]
theorem wedgeProdEquiv_apply {α : Type u} {β : Type v} {γ : Type w} {a : α} {b : β} {c : γ}
    (i₁ : α → γ) (hi₁ : i₁ a = c) (i₂ : β → γ) (hi₂ : i₂ b = c)
    (e : {x : α // x ≠ a} ⊕ {y : β // y ≠ b} ≃ {z : γ // z ≠ c})
    (he₁ : ∀ u : {x : α // x ≠ a}, (e (Sum.inl u)).1 = i₁ u.1)
    (he₂ : ∀ v : {y : β // y ≠ b}, (e (Sum.inr v)).1 = i₂ v.1)
    (p : ReducedFreeModule R a × ReducedFreeModule R b) :
    wedgeProdEquiv R i₁ hi₁ i₂ hi₂ e he₁ he₂ p = map R i₁ hi₁ p.1 + map R i₂ hi₂ p.2 := by rfl

/-- Applying `(wedgeProdEquiv ...).symm` to `mk R (i₁ x)` recovers `(mk R x, 0)`. -/
@[simp]
theorem wedgeProdEquiv_symm_mk_left {α : Type u} {β : Type v} {γ : Type w} {a : α} {b : β}
    {c : γ} (i₁ : α → γ) (hi₁ : i₁ a = c) (i₂ : β → γ) (hi₂ : i₂ b = c)
    (e : {x : α // x ≠ a} ⊕ {y : β // y ≠ b} ≃ {z : γ // z ≠ c})
    (he₁ : ∀ u : {x : α // x ≠ a}, (e (Sum.inl u)).1 = i₁ u.1)
    (he₂ : ∀ v : {y : β // y ≠ b}, (e (Sum.inr v)).1 = i₂ v.1) (x : α) :
    (wedgeProdEquiv R i₁ hi₁ i₂ hi₂ e he₁ he₂).symm (mk R (i₁ x)) = (mk R x, 0) :=
  (wedgeProdEquiv R i₁ hi₁ i₂ hi₂ e he₁ he₂).injective <| by simp

/-- Applying `(wedgeProdEquiv ...).symm` to `mk R (i₂ y)` recovers `(0, mk R y)`. -/
@[simp]
theorem wedgeProdEquiv_symm_mk_right {α : Type u} {β : Type v} {γ : Type w} {a : α} {b : β}
    {c : γ} (i₁ : α → γ) (hi₁ : i₁ a = c) (i₂ : β → γ) (hi₂ : i₂ b = c)
    (e : {x : α // x ≠ a} ⊕ {y : β // y ≠ b} ≃ {z : γ // z ≠ c})
    (he₁ : ∀ u : {x : α // x ≠ a}, (e (Sum.inl u)).1 = i₁ u.1)
    (he₂ : ∀ v : {y : β // y ≠ b}, (e (Sum.inr v)).1 = i₂ v.1) (y : β) :
    (wedgeProdEquiv R i₁ hi₁ i₂ hi₂ e he₁ he₂).symm (mk R (i₂ y)) = (0, mk R y) :=
  (wedgeProdEquiv R i₁ hi₁ i₂ hi₂ e he₁ he₂).injective <| by simp

end PointedEquivWedgeSmash

section SmashTensor

/-- Smash product of pointed `Option` types $(\mathrm{Option}\,\alpha, \mathrm{none})$ and
$(\mathrm{Option}\,\beta, \mathrm{none})$, sending `(some x, some y)` to `some (x, y)` and
collapsing either `none` axis to `none`. -/
def smashOption {α : Type u} {β : Type v} : Option α → Option β → Option (α × β)
  | some x, some y => some (x, y)
  | _, _ => none

/-- `smashOption` maps `(some x, some y)` to `some (x, y)`. -/
@[simp, grind =]
theorem smashOption_some_some {α : Type u} {β : Type v} (x : α) (y : β) :
    smashOption (some x) (some y) = some (x, y) := by rfl

/-- `smashOption` maps `(none, o)` to `none`. -/
@[simp, grind =]
theorem smashOption_none_left {α : Type u} {β : Type v} (o : Option β) :
    smashOption (none : Option α) o = none := by rfl

/-- `smashOption` maps `(o, none)` to `none`. -/
@[simp, grind =]
theorem smashOption_none_right {α : Type u} {β : Type v} (o : Option α) :
    smashOption o (none : Option β) = none := by
  cases o <;> rfl

variable (R : Type*) [CommRing R]

/-- Smash-product tensor equivalence over a commutative ring $R$:
$\mathrm{ReducedFreeModule}(R, \mathrm{none}) \otimes_R
\mathrm{ReducedFreeModule}(R, \mathrm{none}) \simeq_R
\mathrm{ReducedFreeModule}(R, \mathrm{none} : \mathrm{Option}(\alpha \times \beta))$, with forward
map `TensorProduct.lift (map₂ R smashOption ...)` and explicit inverse built via `optionNoneEquiv`
and `finsuppTensorFinsupp'`. -/
def smashOptionTensorEquiv (α : Type u) (β : Type v) :
    ReducedFreeModule R (none : Option α) ⊗[R] ReducedFreeModule R (none : Option β) ≃ₗ[R]
      ReducedFreeModule R (none : Option (α × β)) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (map₂ R smashOption smashOption_none_left smashOption_none_right))
    (((TensorProduct.congr (optionNoneEquiv R α) (optionNoneEquiv R β)).trans
        (finsuppTensorFinsupp' R α β)).symm.toLinearMap ∘ₗ
      (optionNoneEquiv R (α × β)).toLinearMap)
    (linearMap_ext fun o ↦ by
      cases o with
      | none => simp
      | some p =>
        rcases p with ⟨x, y⟩
        simp [finsuppTensorFinsupp'_symm_single_eq_single_one_tmul])
    (TensorProduct.ext <| linearMap_ext₂ fun o₁ o₂ ↦ by
      cases o₁ <;> cases o₂ <;>
        simp [finsuppTensorFinsupp'_symm_single_eq_single_one_tmul])

/-- Underlying linear map of `smashOptionTensorEquiv` as
`TensorProduct.lift (map₂ R smashOption ...)`. -/
@[simp]
theorem smashOptionTensorEquiv_toLinearMap (α : Type u) (β : Type v) :
    (smashOptionTensorEquiv R α β).toLinearMap =
      TensorProduct.lift (map₂ R smashOption smashOption_none_left smashOption_none_right) := by
  rfl

/-- Underlying linear map of `(smashOptionTensorEquiv R α β).symm` via `optionNoneEquiv` and
`finsuppTensorFinsupp'`. -/
theorem smashOptionTensorEquiv_symm_toLinearMap (α : Type u) (β : Type v) :
    (smashOptionTensorEquiv R α β).symm.toLinearMap =
      (((TensorProduct.congr (optionNoneEquiv R α) (optionNoneEquiv R β)).trans
          (finsuppTensorFinsupp' R α β)).symm.toLinearMap ∘ₗ
        (optionNoneEquiv R (α × β)).toLinearMap) := by rfl

/-- Evaluating `smashOptionTensorEquiv` on `mk R o₁ ⊗ₜ mk R o₂` yields
`mk R (smashOption o₁ o₂)`. -/
@[simp, grind =]
theorem smashOptionTensorEquiv_tmul_mk {α : Type u} {β : Type v}
    (o₁ : Option α) (o₂ : Option β) :
    smashOptionTensorEquiv R α β (mk R o₁ ⊗ₜ[R] mk R o₂) = mk R (smashOption o₁ o₂) := by
  simp [smashOptionTensorEquiv]

/-- Evaluating `(smashOptionTensorEquiv R α β).symm` on `mk R (some p)` yields
`mk R (some p.1) ⊗ₜ mk R (some p.2)`. -/
@[simp, grind =]
theorem smashOptionTensorEquiv_symm_mk_some {α : Type u} {β : Type v} (p : α × β) :
    (smashOptionTensorEquiv R α β).symm (mk R (some p)) =
      mk R (some p.1) ⊗ₜ[R] mk R (some p.2) := by
  rcases p with ⟨x, y⟩
  simp [smashOptionTensorEquiv, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

end SmashTensor

end

end PaperLib.ReducedFreeModule
