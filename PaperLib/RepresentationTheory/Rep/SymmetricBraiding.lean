module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.FDRep.Pivotal

import Mathlib.Algebra.Group.Shrink
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Classification of Positive-Trace Symmetric Braidings on `FDRep k G`

This module defines the finite-dimensional left regular representation `FDRep.leftRegular k G`
and establishes a (under standard Lean axioms) classification of symmetric braidings on `FDRep k G`
whose braided
dimension on `FDRep.leftRegular k G` equals `(Nat.card G : k) • 𝟙 _`, over an algebraically
closed field `k` of characteristic zero and a finite group `G`.

Every such symmetric braiding `S : SymmetricCategory (FDRep k G)` is uniquely governed by:
* a normal abelian subgroup `A : Subgroup G`, and
* a nondegenerate alternating `G`-invariant bicharacter `R_dual : (A →* kˣ) → (A →* kˣ) → kˣ`,
acting on `A`-weight vectors `v ∈ V_φ` and `w ∈ W_ψ` by
`(S.braiding V W).hom.hom.hom.hom (v ⊗ₜ[k] w) = (R_dual ψ φ : k) • (w ⊗ₜ[k] v)`.

## Main declarations

* `FDRep.leftRegular`: the finite-dimensional left regular representation of a finite monoid `G`
  over a commutative ring `k`.
* `FDRep.exists_normal_abelian_bicharacter_of_symmetricBraiding`: classification of positive-trace
  symmetric braidings on `FDRep k G` via normal abelian subgroups and alternating `G`-invariant
  bicharacters.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing TauCeti
open scoped MonoidAlgebra TensorProduct BigOperators

universe u v w

/-! ### Left regular representation in `FDRep` -/

namespace FDRep

/-- The finite-dimensional left regular representation of a finite monoid `G` over a commutative
ring `k`, obtained by shrinking `Representation.leftRegular k G` to the universe of `k`. -/
@[expose] noncomputable def leftRegular (k : Type u) (G : Type v) [CommRing k] [Monoid G]
    [Finite G] : FDRep k G :=
  let _ : Fintype G := Fintype.ofFinite G
  FDRep.ofShrink (Representation.leftRegular k G)

/-- Defining equation for `FDRep.leftRegular`. -/
theorem leftRegular_def (k : Type u) (G : Type v) [CommRing k] [Monoid G] [Finite G] :
    leftRegular k G =
      @FDRep.ofShrink k G k[G] _ _ _ _
        (let _ : Fintype G := Fintype.ofFinite G; inferInstance)
        (Representation.leftRegular k G) :=
  rfl

/-- The `k`-vector space dimension of `FDRep.leftRegular k G` equals `Nat.card G`. -/
@[simp]
theorem finrank_leftRegular (k : Type u) (G : Type v) [Field k] [Monoid G] [Finite G] :
    Module.finrank k (leftRegular k G) = Nat.card G := by
  have : Fintype G := Fintype.ofFinite G
  rw [leftRegular, finrank_ofShrink, Module.finrank_eq_card_basis (MonoidAlgebra.basis G k),
    Nat.card_eq_fintype_card]

end FDRep

/-! ### Braided trace invariance and universe transport -/

section BraidedTraceHelpers

variable {k : Type u} [Field k]

/-- The braided trace `η_ X Xᘁ ≫ (S.braiding X Xᘁ).hom ≫ ε_ X Xᘁ` is invariant under
isomorphism of objects for any symmetric braiding `S` on a rigid category. -/
private theorem braidedTrace_eq_of_iso {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] (S : SymmetricCategory C) {X Y : C} (e : X ≅ Y) :
    η_ X Xᘁ ≫ (S.braiding X Xᘁ).hom ≫ ε_ X Xᘁ =
      η_ Y Yᘁ ≫ (S.braiding Y Yᘁ).hom ≫ ε_ Y Yᘁ := by
  have h1 : e.homᘁ ≫ e.invᘁ = 𝟙 Yᘁ := by
    rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  have h2 : e.invᘁ ≫ e.homᘁ = 𝟙 Xᘁ := by
    rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  symm
  calc η_ Y Yᘁ ≫ (S.braiding Y Yᘁ).hom ≫ ε_ Y Yᘁ
      = η_ Y Yᘁ ≫ Y ◁ (e.homᘁ ≫ e.invᘁ) ≫ (S.braiding Y Yᘁ).hom ≫ ε_ Y Yᘁ := by
          rw [h1, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = (η_ X Xᘁ ≫ e.hom ▷ Xᘁ) ≫ Y ◁ e.invᘁ ≫ (S.braiding Y Yᘁ).hom ≫ ε_ Y Yᘁ := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc,
            ← coevaluation_comp_rightAdjointMate]
    _ = η_ X Xᘁ ≫ (S.braiding X Xᘁ).hom ≫ e.invᘁ ▷ X ≫ e.homᘁ ▷ X ≫ ε_ X Xᘁ := by
          simp only [Category.assoc]
          rw [S.braiding_naturality_right_assoc, S.braiding_naturality_left_assoc,
            whisker_exchange_assoc, rightAdjointMate_comp_evaluation]
    _ = η_ X Xᘁ ≫ (S.braiding X Xᘁ).hom ≫ ε_ X Xᘁ := by
          rw [← comp_whiskerRight_assoc, h2, id_whiskerRight, Category.id_comp]

/-- Transport a symmetric braiding along a group isomorphism `φ : G ≃* H`. -/
@[instance_reducible]
private noncomputable def symmCatOfMulEquiv {G : Type v} {H : Type w} [Group G] [Group H]
    (φ : G ≃* H) (S : SymmetricCategory (FDRep k G)) : SymmetricCategory (FDRep k H) :=
  let res : FDRep k H ⥤ FDRep k G := Action.res (FGModuleCat.{u} k) φ.toMonoidHom
  have hρ : ∀ (X Y : FDRep k H) (h : H),
      Action.ρ (res.obj X ⊗ res.obj Y) (φ.symm h) = Action.ρ (X ⊗ Y : FDRep k H) h :=
    fun X Y h ↦ End.ext (FGModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ by
      change (X.ρ (φ (φ.symm h)) x) ⊗ₜ[k] (Y.ρ (φ (φ.symm h)) y) = (X.ρ h x) ⊗ₜ[k] (Y.ρ h y)
      rw [φ.apply_symm_apply]))
  let liftEq {A B : FDRep k H} {f g : A ⟶ B} {f' g' : res.obj A ⟶ res.obj B}
      (hf : f.hom = f'.hom) (hg : g.hom = g'.hom) (h : f' = g') : f = g :=
    Action.hom_ext _ _ (hf.trans ((congrArg Action.Hom.hom h).trans hg.symm))
  { braiding := fun X Y ↦
      { hom := ⟨(S.braiding (res.obj X) (res.obj Y)).hom.hom, fun h ↦ by
          have hc := (S.braiding (res.obj X) (res.obj Y)).hom.comm (φ.symm h)
          rwa [hρ X Y h, hρ Y X h] at hc⟩
        inv := ⟨(S.braiding (res.obj X) (res.obj Y)).inv.hom, fun h ↦ by
          have hc := (S.braiding (res.obj X) (res.obj Y)).inv.comm (φ.symm h)
          rwa [hρ Y X h, hρ X Y h] at hc⟩
        hom_inv_id := liftEq rfl rfl (S.braiding (res.obj X) (res.obj Y)).hom_inv_id
        inv_hom_id := liftEq rfl rfl (S.braiding (res.obj X) (res.obj Y)).inv_hom_id }
    braiding_naturality_right := fun X _ _ f ↦
      liftEq rfl rfl (S.braiding_naturality_right (res.obj X) (res.map f))
    braiding_naturality_left := fun f Z ↦
      liftEq rfl rfl (S.braiding_naturality_left (res.map f) (res.obj Z))
    hexagon_forward := fun X Y Z ↦
      liftEq rfl rfl (S.hexagon_forward (res.obj X) (res.obj Y) (res.obj Z))
    hexagon_reverse := fun X Y Z ↦
      liftEq rfl rfl (S.hexagon_reverse (res.obj X) (res.obj Y) (res.obj Z))
    symmetry := fun X Y ↦ liftEq rfl rfl (S.symmetry (res.obj X) (res.obj Y)) }

private theorem symmCatOfMulEquiv_braiding_hom_hom {G : Type v} {H : Type w} [Group G] [Group H]
    (φ : G ≃* H) (S : SymmetricCategory (FDRep k G)) (X Y : FDRep k H) :
    ((symmCatOfMulEquiv φ S).braiding X Y).hom.hom =
      (S.braiding ((Action.res (FGModuleCat.{u} k) φ.toMonoidHom).obj X)
        ((Action.res (FGModuleCat.{u} k) φ.toMonoidHom).obj Y)).hom.hom := rfl

end BraidedTraceHelpers

/-! ### Algebraic helpers for group algebras and characters -/

section AlgebraicHelpers

variable {k : Type u} [Field k]

/-- Subgroup constructor from a subset of a finite group containing `1` and closed under `*`. -/
private def subgroupOfFiniteMulClosed {G : Type*} [Group G] [Finite G]
    (P : G → Prop) (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b)) : Subgroup G where
  carrier := {g | P g}
  one_mem' := h1
  mul_mem' := fun ha hb ↦ hmul _ _ ha hb
  inv_mem' := fun {a} ha ↦ by
    have hpow : ∀ n : ℕ, P (a ^ n) := fun n ↦ by
      induction n with
      | zero => simpa using h1
      | succ n ih => rw [pow_succ]; exact hmul _ _ ih ha
    have hinv : a⁻¹ = a ^ (orderOf a - 1) := mul_left_cancel (a := a) (by
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one])
    rw [hinv]; exact hpow (orderOf a - 1)

/-- Restrict a sum over a finite group `G` to a subgroup `A` when terms outside `A` vanish. -/
private theorem sum_eq_sum_subgroup_of_eq_zero {G M : Type*} [Group G] [Fintype G]
    [AddCommMonoid M] (A : Subgroup G) [DecidablePred (· ∈ A)] (f : G → M)
    (h0 : ∀ g : G, g ∉ A → f g = 0) :
    (∑ g : G, f g) = ∑ a : A, f a.1 := by
  have h1 : (∑ g : G, f g) = ∑ g ∈ Finset.univ.filter (· ∈ A), f g :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦
      h0 x (by simpa using hx)).symm
  rw [h1, Finset.sum_subtype (Finset.univ.filter (· ∈ A)) (p := (· ∈ A)) (fun _ ↦ by simp)]

/-- In a tensor product over a field, `x ⊗ₜ[k] y = 0` implies `x = 0 ∨ y = 0`. -/
private theorem eq_zero_or_eq_zero_of_tmul_eq_zero {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {x : V} {y : W} (h : x ⊗ₜ[k] y = 0) : x = 0 ∨ y = 0 := by
  classical
  by_contra hne; push Not at hne; obtain ⟨hx, hy⟩ := hne
  let BV := Module.Basis.ofVectorSpace k V; let BW := Module.Basis.ofVectorSpace k W
  obtain ⟨i, hi⟩ : ∃ i, BV.repr x i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (BV.repr.injective (Finsupp.ext fun i ↦ by simpa using hall i))
  obtain ⟨j, hj⟩ : ∃ j, BW.repr y j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hy (BW.repr.injective (Finsupp.ext fun j ↦ by simpa using hall j))
  have h0 := congrArg (fun t ↦ (BV.tensorProduct BW).repr t (i, j)) h
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    smul_eq_mul] at h0
  exact (mul_ne_zero hj hi) h0

/-- Row orthogonality for characters of a finite group into `kˣ`. -/
private theorem sum_inv_mul_char_eq_ite {G : Type*} [Group G] [Fintype G]
    (χ ψ : G →* kˣ) [Decidable (χ = ψ)] :
    (∑ x : G, (((χ x)⁻¹ : kˣ) : k) * (ψ x : k)) =
      if χ = ψ then (Nat.card G : k) else 0 := by
  by_cases h : χ = ψ
  · subst h; simp [Nat.card_eq_fintype_card]
  · simp only [h, ite_false]
    obtain ⟨g, hg⟩ : ∃ g : G, χ g ≠ ψ g := by
      by_contra hall; push Not at hall; exact h (MonoidHom.ext hall)
    let S : k := ∑ x : G, (((χ x)⁻¹ : kˣ) : k) * (ψ x : k)
    have hmul : (((χ g)⁻¹ : kˣ) : k) * (ψ g : k) * S = S := by
      dsimp only [S]; rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x ↦ ?_
      change (((χ g)⁻¹ : kˣ) : k) * (ψ g : k) * ((((χ x)⁻¹ : kˣ) : k) * (ψ x : k)) =
        (((χ (g * x))⁻¹ : kˣ) : k) * (ψ (g * x) : k)
      rw [map_mul, map_mul, mul_inv_rev, Units.val_mul, Units.val_mul]; ring
    have hne : (((χ g)⁻¹ : kˣ) : k) * (ψ g : k) ≠ 1 := fun heq ↦ hg (Units.ext (by
      have h1 := congrArg ((χ g : k) * ·) heq
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at h1
      exact h1.symm))
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hmul, sub_self])).resolve_left
      (sub_ne_zero.mpr hne)

/-- Expansion of any element of `k[G]` in the basis `MonoidAlgebra.single x 1`. -/
private theorem monoidAlgebra_eq_sum_coeff {G : Type*} [Monoid G] [Fintype G] (f : k[G]) :
    f = ∑ x : G, f.coeff x • MonoidAlgebra.single x (1 : k) := by
  classical
  ext y; rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

end AlgebraicHelpers

/-! ### Same-universe extraction of the R-matrix and idempotents from a symmetric braiding -/

section SameUniverseExtraction

/-- The same-universe left regular representation `FDRep.of (Representation.leftRegular k G)`. -/
private noncomputable def leftRegObj (k G : Type u) [Field k] [Group G] [Fintype G] : FDRep k G :=
  FDRep.of (Representation.leftRegular k G)

/-- Comultiplication `Δ : k[G] →ₗ[k] k[G] ⊗[k] k[G]` on the group algebra `k[G]`. -/
private noncomputable def comul (k G : Type u) [Field k] :
    k[G] →ₗ[k] (k[G] ⊗[k] k[G]) :=
  (MonoidAlgebra.basis G k).constr k
    (fun x : G ↦ MonoidAlgebra.single x (1 : k) ⊗ₜ[k] MonoidAlgebra.single x (1 : k))

variable {k G : Type u} [Field k] [Group G] [Fintype G]

private theorem assoc_hom_leftReg (x y z : k[G]) :
    (α_ (leftRegObj k G) (leftRegObj k G) (leftRegObj k G)).hom.hom.hom
      ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) := rfl

private theorem assoc_inv_leftReg (x y z : k[G]) :
    (α_ (leftRegObj k G) (leftRegObj k G) (leftRegObj k G)).inv.hom.hom.hom
      (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = (x ⊗ₜ[k] y) ⊗ₜ[k] z := rfl

private theorem leftRegObj_ρ_single (g x : G) :
    (leftRegObj k G).ρ g (MonoidAlgebra.single x (1 : k)) =
      MonoidAlgebra.single (g * x) (1 : k) := by
  change Representation.leftRegular k G g (MonoidAlgebra.single x (1 : k)) = _
  simp [Representation.leftRegular, Representation.ofMulAction_single]

/-- Universal evaluation morphism `k[G] ⟶ V` sending `single 1 1 ↦ v`. -/
private noncomputable def evalHom (V : FDRep k G) (v : V) : leftRegObj k G ⟶ V :=
  { hom := FGModuleCat.ofHom ((MonoidAlgebra.basis G k).constr k (fun g : G ↦ V.ρ g v))
    comm := fun g ↦ by
      apply FGModuleCat.hom_ext; apply (MonoidAlgebra.basis G k).ext; intro x
      change (MonoidAlgebra.basis G k).constr k (fun h ↦ V.ρ h v)
          ((leftRegObj k G).ρ g (MonoidAlgebra.basis G k x)) =
        V.ρ g ((MonoidAlgebra.basis G k).constr k (fun h ↦ V.ρ h v) (MonoidAlgebra.basis G k x))
      have hx : (leftRegObj k G).ρ g (MonoidAlgebra.basis G k x) =
          MonoidAlgebra.basis G k (g * x) := leftRegObj_ρ_single g x
      rw [hx, Module.Basis.constr_basis, Module.Basis.constr_basis, map_mul, mul_apply_eq_comp] }

private theorem evalHom_single (V : FDRep k G) (v : V) (g : G) :
    (evalHom V v).hom.hom.hom (MonoidAlgebra.single g (1 : k)) = V.ρ g v := by
  change (MonoidAlgebra.basis G k).constr k (fun h ↦ V.ρ h v) (MonoidAlgebra.basis G k g) = V.ρ g v
  rw [Module.Basis.constr_basis]

private theorem evalHom_one (V : FDRep k G) (v : V) :
    (evalHom V v).hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k)) = v := by
  rw [evalHom_single, map_one]; rfl

/-- The R-matrix coefficients `c(a, b)` of a symmetric braiding `S` on `FDRep k G`. -/
private noncomputable def braidCoeff (S : SymmetricCategory (FDRep k G)) (a b' : G) : k :=
  ((MonoidAlgebra.basis G k).tensorProduct (MonoidAlgebra.basis G k)).repr
    ((S.braiding (leftRegObj k G) (leftRegObj k G)).hom.hom.hom.hom
      (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)))
    (b', a)

/-- The idempotent elements `e_a = ∑_b c(a, b) • single b 1 ∈ k[G]`. -/
private noncomputable def braidIdemp (S : SymmetricCategory (FDRep k G)) (a : G) : k[G] :=
  ∑ b' : G, braidCoeff S a b' • MonoidAlgebra.single b' (1 : k)

private theorem braidIdemp_coeff (S : SymmetricCategory (FDRep k G)) (a b' : G) :
    (braidIdemp S a).coeff b' = braidCoeff S a b' := by
  classical
  dsimp only [braidIdemp]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

omit [Group G] [Fintype G] in
private theorem basis_repr_single [DecidableEq G] (u v : G) :
    (MonoidAlgebra.basis G k).repr (MonoidAlgebra.single u (1 : k)) v = if u = v then 1 else 0 := by
  rw [← MonoidAlgebra.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]

private theorem basis_repr_braidIdemp (S : SymmetricCategory (FDRep k G)) (u v : G) :
    (MonoidAlgebra.basis G k).repr (braidIdemp S u) v = braidCoeff S u v := by
  classical
  simp only [braidIdemp, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    basis_repr_single, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private theorem braid_leftReg_one (S : SymmetricCategory (FDRep k G)) :
    ((S.braiding (leftRegObj k G) (leftRegObj k G)).hom.hom.hom.hom
      (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) :
      k[G] ⊗[k] k[G]) =
      ∑ a : G, ∑ b' : G, braidCoeff S a b' •
        (MonoidAlgebra.single b' (1 : k) ⊗ₜ[k] MonoidAlgebra.single a (1 : k)) := by
  let b := MonoidAlgebra.basis G k
  have hsum := ((b.tensorProduct b).sum_repr
    ((S.braiding (leftRegObj k G) (leftRegObj k G)).hom.hom.hom.hom
      (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)))).symm
  rw [Fintype.sum_prod_type_right] at hsum
  simp only [b, Module.Basis.tensorProduct_apply, MonoidAlgebra.basis_apply] at hsum
  exact hsum

/-- Naturality formula: `(S.braiding V W) (v ⊗ₜ w) = ∑_{a, b} c(a, b) (b • w ⊗ₜ a • v)`. -/
private theorem braid_apply_tmul (S : SymmetricCategory (FDRep k G))
    (V W : FDRep k G) (v : V) (w : W) :
    (S.braiding V W).hom.hom.hom.hom (v ⊗ₜ[k] w) =
      ∑ a : G, ∑ b' : G, braidCoeff S a b' • (W.ρ b' w ⊗ₜ[k] V.ρ a v) := by
  let L := leftRegObj k G
  have hnat : (evalHom V v ⊗ₘ evalHom W w) ≫ (S.braiding V W).hom =
      (S.braiding L L).hom ≫ (evalHom W w ⊗ₘ evalHom V v) := by
    rw [tensorHom_def, Category.assoc, S.braiding_naturality_right, ← Category.assoc,
      S.braiding_naturality_left, Category.assoc, ← tensorHom_def']
  have happ := congrArg (fun f : (L ⊗ L : FDRep k G) ⟶ (W ⊗ V : FDRep k G) ↦
    f.hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k]
      MonoidAlgebra.single (1 : G) (1 : k))) hnat
  simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at happ
  have hlhs : (evalHom V v ⊗ₘ evalHom W w).hom.hom.hom
      (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) =
      v ⊗ₜ[k] w :=
    (TensorProduct.map_tmul (evalHom V v).hom.hom.hom (evalHom W w).hom.hom.hom
      (MonoidAlgebra.single (1 : G) (1 : k)) (MonoidAlgebra.single (1 : G) (1 : k))).trans
      (by rw [evalHom_one, evalHom_one])
  rw [hlhs] at happ; rw [happ, braid_leftReg_one S]
  let fWV : (k[G] ⊗[k] k[G]) →ₗ[k] (W ⊗[k] V) :=
    TensorProduct.map (evalHom W w).hom.hom.hom (evalHom V v).hom.hom.hom
  change fWV (∑ a : G, ∑ b' : G, braidCoeff S a b' •
    (MonoidAlgebra.single b' (1 : k) ⊗ₜ[k] MonoidAlgebra.single a (1 : k))) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [map_smul]; congr 1
  exact (TensorProduct.map_tmul (evalHom W w).hom.hom.hom (evalHom V v).hom.hom.hom _ _).trans
    (by rw [evalHom_single, evalHom_single])

private theorem braid_leftReg_single (S : SymmetricCategory (FDRep k G)) (x y : G) :
    ((S.braiding (leftRegObj k G) (leftRegObj k G)).hom.hom.hom.hom
      (MonoidAlgebra.single x (1 : k) ⊗ₜ[k] MonoidAlgebra.single y (1 : k)) :
      k[G] ⊗[k] k[G]) =
      ∑ a : G, ∑ b' : G, braidCoeff S a b' •
        (MonoidAlgebra.single (b' * y) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (a * x) (1 : k)) := by
  refine (braid_apply_tmul S (leftRegObj k G) (leftRegObj k G)
    (MonoidAlgebra.single x (1 : k)) (MonoidAlgebra.single y (1 : k))).trans ?_
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b' _ ↦
    congrArg (braidCoeff S a b' • ·)
      (congrArg₂ (· ⊗ₜ[k] ·) (leftRegObj_ρ_single b' y) (leftRegObj_ρ_single a x))

/-- `G`-conjugation invariance of the R-matrix coefficients `braidCoeff S`. -/
private theorem braidCoeff_conj (S : SymmetricCategory (FDRep k G)) (g a b' : G) :
    braidCoeff S (g * a * g⁻¹) (g * b' * g⁻¹) = braidCoeff S a b' := by
  classical
  let L := leftRegObj k G
  let b2 := (MonoidAlgebra.basis G k).tensorProduct (MonoidAlgebra.basis G k)
  have hcomm := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (S.braiding L L).hom g)
    (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k))
  have hlhs : ((S.braiding L L).hom.hom.hom.hom ∘ₗ (L ⊗ L : FDRep k G).ρ g)
      (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) =
      ∑ a₁ : G, ∑ b₁ : G, braidCoeff S a₁ b₁ •
        (MonoidAlgebra.single (b₁ * g) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (a₁ * g) (1 : k)) := by
    rw [LinearMap.comp_apply]
    change (S.braiding L L).hom.hom.hom.hom (L.ρ g (MonoidAlgebra.single (1 : G) (1 : k)) ⊗ₜ[k]
      L.ρ g (MonoidAlgebra.single (1 : G) (1 : k))) = _
    rw [leftRegObj_ρ_single, mul_one]
    exact braid_leftReg_single S g g
  have hrhs : ((L ⊗ L : FDRep k G).ρ g ∘ₗ (S.braiding L L).hom.hom.hom.hom)
      (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) =
      ∑ a₁ : G, ∑ b₁ : G, braidCoeff S a₁ b₁ •
        (MonoidAlgebra.single (g * b₁) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g * a₁) (1 : k)) := by
    rw [LinearMap.comp_apply, braid_leftReg_one S]
    let ρg : (k[G] ⊗[k] k[G]) →ₗ[k] (k[G] ⊗[k] k[G]) := (L ⊗ L : FDRep k G).ρ g
    change ρg (∑ a₁ : G, ∑ b₁ : G, braidCoeff S a₁ b₁ •
      (MonoidAlgebra.single b₁ (1 : k) ⊗ₜ[k] MonoidAlgebra.single a₁ (1 : k))) = _
    rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [map_smul]; congr 1
    exact congrArg₂ (· ⊗ₜ[k] ·) (leftRegObj_ρ_single g b₁) (leftRegObj_ρ_single g a₁)
  rw [hlhs, hrhs] at hcomm
  have eval_sum : ∀ (f₁ f₂ : G → G), Function.Injective f₁ → Function.Injective f₂ →
      ∀ u v : G, b2.repr (∑ a₁ : G, ∑ b₁ : G, braidCoeff S a₁ b₁ •
        (MonoidAlgebra.single (f₁ b₁) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (f₂ a₁) (1 : k)))
        (f₁ u, f₂ v) = braidCoeff S v u := fun f₁ f₂ hf₁ hf₂ u v ↦ by
    simp only [b2, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, basis_repr_single, smul_eq_mul, hf₁.eq_iff,
      hf₂.eq_iff]
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v)]
    · rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u)] <;> simp +contextual
    · intro a₁ _ ha₁; exact Finset.sum_eq_zero fun b₁ _ ↦ by simp [ha₁]
  have hcoeff := congrArg (fun t ↦ b2.repr t (g * b', g * a)) hcomm
  have hL := eval_sum (· * g) (· * g) (mul_left_injective g) (mul_left_injective g)
    (g * b' * g⁻¹) (g * a * g⁻¹)
  simp only [inv_mul_cancel_right] at hL
  rw [hL, eval_sum (g * ·) (g * ·) (mul_right_injective g) (mul_right_injective g) b' a] at hcoeff
  exact hcoeff

private theorem braidIdemp_conj (S : SymmetricCategory (FDRep k G)) (g a : G) :
    braidIdemp S (g * a * g⁻¹) =
      MonoidAlgebra.single g (1 : k) * braidIdemp S a * MonoidAlgebra.single g⁻¹ (1 : k) := by
  dsimp only [braidIdemp]; rw [Finset.mul_sum, Finset.sum_mul]
  let eConj : G ≃ G := (Equiv.mulLeft g).trans (Equiv.mulRight g⁻¹)
  refine Fintype.sum_equiv eConj.symm _ _ fun b' ↦ ?_
  have heq : eConj.symm b' = g⁻¹ * b' * g := by simp [eConj, mul_assoc]
  have hinv : g * (g⁻¹ * b' * g) * g⁻¹ = b' := by group
  rw [heq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, mul_one,
    ← braidCoeff_conj S g a (g⁻¹ * b' * g), hinv]

/-- Unit braiding identities: `∑ a, braidIdemp S a = 1` and `braidIdemp S 1 ≠ 0`. -/
private theorem sum_braidIdemp_and_one_ne_zero (S : SymmetricCategory (FDRep k G)) :
    (∑ a : G, braidIdemp S a = 1) ∧ braidIdemp S 1 ≠ 0 := by
  classical
  let L := leftRegObj k G
  have hsum_e : ∑ a : G, braidIdemp S a = 1 := by
    have happ := congrArg (fun f : (𝟙_ (FDRep k G) ⊗ L : FDRep k G) ⟶ L ↦
      f.hom.hom.hom ((1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)))
      (@CategoryTheory.braiding_rightUnitor _ _ _ S.toBraidedCategory L)
    simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at happ
    rw [braid_apply_tmul S (𝟙_ (FDRep k G)) L (1 : k)
      (MonoidAlgebra.single (1 : G) (1 : k))] at happ
    have hlhs : (ρ_ L).hom.hom.hom (∑ a : G, ∑ b' : G, braidCoeff S a b' •
        (L.ρ b' (MonoidAlgebra.single (1 : G) (1 : k)) ⊗ₜ[k] (𝟙_ (FDRep k G)).ρ a (1 : k))) =
        ∑ a : G, braidIdemp S a := by
      rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [map_smul, leftRegObj_ρ_single, mul_one]
      exact congrArg (braidCoeff S a b' • ·) (by
        change TensorProduct.rid k k[G] (MonoidAlgebra.single b' (1 : k) ⊗ₜ[k] (1 : k)) = _
        rw [TensorProduct.rid_tmul, one_smul])
    rw [hlhs] at happ
    exact happ.trans (by
      change TensorProduct.lid k k[G] ((1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) = 1
      rw [TensorProduct.lid_tmul, one_smul]; rfl)
  have hsum_c : ∑ b' : G, braidCoeff S 1 b' = 1 := by
    have happ := congrArg (fun f : (L ⊗ 𝟙_ (FDRep k G) : FDRep k G) ⟶ L ↦
      f.hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] (1 : k)))
      (@CategoryTheory.braiding_leftUnitor _ _ _ S.toBraidedCategory L)
    simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at happ
    rw [braid_apply_tmul S L (𝟙_ (FDRep k G))
      (MonoidAlgebra.single (1 : G) (1 : k)) (1 : k)] at happ
    have hlhs : (λ_ L).hom.hom.hom (∑ a : G, ∑ b' : G, braidCoeff S a b' •
        ((𝟙_ (FDRep k G)).ρ b' (1 : k) ⊗ₜ[k] L.ρ a (MonoidAlgebra.single (1 : G) (1 : k)))) =
        ∑ a : G, (∑ b' : G, braidCoeff S a b') • MonoidAlgebra.single a (1 : k) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum, Finset.sum_smul]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [map_smul, leftRegObj_ρ_single, mul_one]
      exact congrArg (braidCoeff S a b' • ·) (by
        change TensorProduct.lid k k[G] ((1 : k) ⊗ₜ[k] MonoidAlgebra.single a (1 : k)) = _
        rw [TensorProduct.lid_tmul, one_smul])
    rw [hlhs] at happ
    have hEq : ∑ a : G, (∑ b' : G, braidCoeff S a b') • MonoidAlgebra.single a (1 : k) =
        MonoidAlgebra.single (1 : G) (1 : k) := happ.trans (by
      change TensorProduct.rid k k[G] (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] (1 : k)) = _
      rw [TensorProduct.rid_tmul, one_smul])
    have hc := congrArg (fun f : k[G] ↦ f.coeff (1 : G)) hEq
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hc
    simpa [MonoidAlgebra.coeff_single, Finsupp.single_apply] using hc
  refine ⟨hsum_e, fun h0 ↦ ?_⟩
  have h2 : ∀ b' : G, braidCoeff S 1 b' = 0 := fun b' ↦ by
    rw [← braidIdemp_coeff S 1 b', h0, MonoidAlgebra.coeff_zero]; rfl
  simp [h2] at hsum_c

/-- From `hexagon_reverse`: `braidIdemp S a₁ * braidIdemp S a₂ = δ_{a₁, a₂} braidIdemp S a₁`. -/
private theorem braidIdemp_mul (S : SymmetricCategory (FDRep k G)) [DecidableEq G] (a₁ a₂ : G) :
    braidIdemp S a₁ * braidIdemp S a₂ = if a₁ = a₂ then braidIdemp S a₁ else 0 := by
  let L := leftRegObj k G
  let b := MonoidAlgebra.basis G k
  let b3L := (b.tensorProduct b).tensorProduct b
  have happ := congrArg (fun f : (L ⊗ (L ⊗ L) : FDRep k G) ⟶ ((L ⊗ L) ⊗ L : FDRep k G) ↦
    f.hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k]
      (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k))))
    (S.hexagon_reverse L L L)
  simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at happ
  have hlhs : (α_ L L L).inv.hom.hom.hom ((S.braiding (L ⊗ L) L).hom.hom.hom.hom
      ((α_ L L L).inv.hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k]
        (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k))))) =
      ∑ a : G, ∑ b' : G, braidCoeff S a b' •
        ((MonoidAlgebra.single b' (1 : k) ⊗ₜ[k] MonoidAlgebra.single a (1 : k)) ⊗ₜ[k]
          MonoidAlgebra.single a (1 : k)) := by
    have hstep := congrArg (α_ L L L).inv.hom.hom.hom (braid_apply_tmul S (L ⊗ L) L
      ((MonoidAlgebra.single (1 : G) (1 : k) : L) ⊗ₜ[k] (MonoidAlgebra.single (1 : G) (1 : k) : L))
      (MonoidAlgebra.single (1 : G) (1 : k) : L))
    refine hstep.trans ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [map_smul]; congr 1
    change (α_ L L L).inv.hom.hom.hom (L.ρ b' (MonoidAlgebra.single (1 : G) (1 : k)) ⊗ₜ[k]
      (L.ρ a (MonoidAlgebra.single (1 : G) (1 : k)) ⊗ₜ[k]
        L.ρ a (MonoidAlgebra.single (1 : G) (1 : k)))) = _
    rw [leftRegObj_ρ_single, leftRegObj_ρ_single, mul_one, mul_one, assoc_inv_leftReg]
  have hrhs : ((S.braiding L L).hom ▷ L).hom.hom.hom ((α_ L L L).inv.hom.hom.hom
      ((L ◁ (S.braiding L L).hom).hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k]
        (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k))))) =
      ∑ x₁ : G, ∑ b₁ : G, ∑ x₂ : G, ∑ b₂ : G, (braidCoeff S x₁ b₁ * braidCoeff S x₂ b₂) •
        ((MonoidAlgebra.single (b₂ * b₁) (1 : k) ⊗ₜ[k] MonoidAlgebra.single x₂ (1 : k)) ⊗ₜ[k]
          MonoidAlgebra.single x₁ (1 : k)) := by
    let fR : (k[G] ⊗[k] (k[G] ⊗[k] k[G])) →ₗ[k] ((k[G] ⊗[k] k[G]) ⊗[k] k[G]) :=
      ((S.braiding L L).hom ▷ L).hom.hom.hom ∘ₗ (α_ L L L).inv.hom.hom.hom
    let gL : (k[G] ⊗[k] k[G]) →ₗ[k] ((k[G] ⊗[k] k[G]) ⊗[k] k[G]) :=
      fR.comp (TensorProduct.mk k k[G] (k[G] ⊗[k] k[G]) (MonoidAlgebra.single (1 : G) (1 : k)))
    change gL ((S.braiding L L).hom.hom.hom.hom
      (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k))) = _
    rw [braid_leftReg_one S, map_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [map_smul]
    have hgL : gL (MonoidAlgebra.single b₁ (1 : k) ⊗ₜ[k] MonoidAlgebra.single x₁ (1 : k)) =
        (∑ x₂ : G, ∑ b₂ : G, braidCoeff S x₂ b₂ •
          (MonoidAlgebra.single (b₂ * b₁) (1 : k) ⊗ₜ[k]
            MonoidAlgebra.single (x₂ * 1) (1 : k))) ⊗ₜ[k]
          MonoidAlgebra.single x₁ (1 : k) :=
      congrArg (· ⊗ₜ[k] MonoidAlgebra.single x₁ (1 : k)) (braid_leftReg_single S 1 b₁)
    rw [hgL, TensorProduct.sum_tmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ by
      rw [TensorProduct.sum_tmul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b₂ _ ↦ by rw [← TensorProduct.smul_tmul', smul_smul, mul_one]
  rw [hlhs, hrhs] at happ; ext z
  have hcoeff := congrArg (fun t ↦ b3L.repr t ((z, a₁), a₂)) happ
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hcoeff
  have hbasis : ∀ x y w : G, b3L.repr
      ((MonoidAlgebra.single x (1 : k) ⊗ₜ[k] MonoidAlgebra.single y (1 : k)) ⊗ₜ[k]
        MonoidAlgebra.single w (1 : k)) ((z, a₁), a₂) =
      if x = z ∧ y = a₁ ∧ w = a₂ then 1 else 0 := fun x y w ↦ by
    simp only [b3L, b, Module.Basis.tensorProduct_repr_tmul_apply, basis_repr_single, smul_eq_mul]
    by_cases h1 : x = z <;> by_cases h2 : y = a₁ <;> by_cases h3 : w = a₂ <;> simp [h1, h2, h3]
  simp_rw [hbasis] at hcoeff
  have hL : (∑ a : G, ∑ b' : G, braidCoeff S a b' * if b' = z ∧ a = a₁ ∧ a = a₂ then 1 else 0) =
      if a₁ = a₂ then braidCoeff S a₁ z else 0 := by
    by_cases ha : a₁ = a₂
    · subst ha
      rw [Finset.sum_eq_single_of_mem a₁ (Finset.mem_univ a₁)]
      · rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)] <;> simp +contextual
      · intro a _ ha'; exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha']
    · simp only [ha, ite_false]
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b' _ ↦ by
        simp [show ¬(b' = z ∧ a = a₁ ∧ a = a₂) from fun ⟨_, h1, h2⟩ ↦ ha (h1.symm.trans h2)]
  have hR : (∑ x₁ : G, ∑ b₁ : G, ∑ x₂ : G, ∑ b₂ : G, braidCoeff S x₁ b₁ * braidCoeff S x₂ b₂ *
        if b₂ * b₁ = z ∧ x₂ = a₁ ∧ x₁ = a₂ then 1 else 0) =
      (braidIdemp S a₁ * braidIdemp S a₂).coeff z := by
    rw [Finset.sum_eq_single_of_mem a₂ (Finset.mem_univ a₂)]
    · rw [Finset.sum_comm, Finset.sum_eq_single_of_mem a₁ (Finset.mem_univ a₁)]
      · dsimp only [braidIdemp]; rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          MonoidAlgebra.single_mul_single, mul_one]
        rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
          MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by
          simp [eq_comm, mul_comm]
      · intro x₂ _ hx₂
        exact Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ by simp [hx₂]
    · intro x₁ _ hx₁
      exact Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun x₂ _ ↦
        Finset.sum_eq_zero fun b₂ _ ↦ by simp [hx₁]
  rw [hL, hR] at hcoeff; rw [← hcoeff]
  by_cases ha : a₁ = a₂ <;> simp [ha, braidIdemp_coeff]

omit [Group G] [Fintype G] in
private theorem comul_single (x : G) :
    comul k G (MonoidAlgebra.single x (1 : k)) =
      MonoidAlgebra.single x (1 : k) ⊗ₜ[k] MonoidAlgebra.single x (1 : k) := by
  change (MonoidAlgebra.basis G k).constr k _ (MonoidAlgebra.basis G k x) = _
  rw [Module.Basis.constr_basis]

omit [Fintype G] in
private theorem comul_mul_single [Finite G] (x : G) (f : k[G]) :
    comul k G (MonoidAlgebra.single x (1 : k) * f) =
      (TensorProduct.map (LinearMap.mulLeft k (MonoidAlgebra.single x (1 : k)))
        (LinearMap.mulLeft k (MonoidAlgebra.single x (1 : k)))) (comul k G f) := by
  let _ : Fintype G := Fintype.ofFinite G
  conv_lhs => rw [monoidAlgebra_eq_sum_coeff f]
  conv_rhs => rw [monoidAlgebra_eq_sum_coeff f]
  rw [Finset.mul_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Algebra.mul_smul_comm, map_smul, map_smul, map_smul, MonoidAlgebra.single_mul_single,
    mul_one, comul_single, comul_single, TensorProduct.map_tmul]
  simp [LinearMap.mulLeft_apply, MonoidAlgebra.single_mul_single]

/-- From `hexagon_forward`:
`comul k G (braidIdemp S g) = ∑ a, braidIdemp S a ⊗ₜ braidIdemp S (g * a⁻¹)`. -/
private theorem comul_braidIdemp (S : SymmetricCategory (FDRep k G)) (g : G) :
    comul k G (braidIdemp S g) = ∑ a : G, braidIdemp S a ⊗ₜ[k] braidIdemp S (g * a⁻¹) := by
  classical
  let L := leftRegObj k G; let b := MonoidAlgebra.basis G k
  let b2 := b.tensorProduct b; let b3R := b.tensorProduct (b.tensorProduct b)
  have happ := congrArg (fun f : ((L ⊗ L) ⊗ L : FDRep k G) ⟶ (L ⊗ (L ⊗ L) : FDRep k G) ↦
    f.hom.hom.hom ((MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k]
      MonoidAlgebra.single (1 : G) (1 : k)) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)))
    (S.hexagon_forward L L L)
  simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at happ
  have hlhs : (α_ L L L).hom.hom.hom ((S.braiding L (L ⊗ L)).hom.hom.hom.hom
      ((α_ L L L).hom.hom.hom ((MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single (1 : G) (1 : k)) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)))) =
      ∑ a : G, ∑ b' : G, braidCoeff S a b' •
        (MonoidAlgebra.single b' (1 : k) ⊗ₜ[k]
          (MonoidAlgebra.single b' (1 : k) ⊗ₜ[k] MonoidAlgebra.single a (1 : k))) := by
    have hstep := congrArg (α_ L L L).hom.hom.hom (braid_apply_tmul S L (L ⊗ L)
      (MonoidAlgebra.single (1 : G) (1 : k) : L)
      ((MonoidAlgebra.single (1 : G) (1 : k) : L) ⊗ₜ[k] (MonoidAlgebra.single (1 : G) (1 : k) : L)))
    refine hstep.trans ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [map_smul]; congr 1
    change (α_ L L L).hom.hom.hom ((L.ρ b' (MonoidAlgebra.single (1 : G) (1 : k)) ⊗ₜ[k]
      L.ρ b' (MonoidAlgebra.single (1 : G) (1 : k))) ⊗ₜ[k]
      L.ρ a (MonoidAlgebra.single (1 : G) (1 : k))) = _
    rw [leftRegObj_ρ_single, leftRegObj_ρ_single, mul_one, mul_one, assoc_hom_leftReg]
  have hrhs : (L ◁ (S.braiding L L).hom).hom.hom.hom ((α_ L L L).hom.hom.hom.hom
      (((S.braiding L L).hom ▷ L).hom.hom.hom ((MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single (1 : G) (1 : k)) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)))) =
      ∑ a₁ : G, ∑ b₁ : G, ∑ a₂ : G, ∑ b₂ : G, (braidCoeff S a₁ b₁ * braidCoeff S a₂ b₂) •
        (MonoidAlgebra.single b₁ (1 : k) ⊗ₜ[k]
          (MonoidAlgebra.single b₂ (1 : k) ⊗ₜ[k] MonoidAlgebra.single (a₂ * a₁) (1 : k))) := by
    let fL : ((k[G] ⊗[k] k[G]) ⊗[k] k[G]) →ₗ[k] (k[G] ⊗[k] (k[G] ⊗[k] k[G])) :=
      (L ◁ (S.braiding L L).hom).hom.hom.hom ∘ₗ (α_ L L L).hom.hom.hom.hom
    let gR : (k[G] ⊗[k] k[G]) →ₗ[k] (k[G] ⊗[k] (k[G] ⊗[k] k[G])) :=
      fL.comp ((TensorProduct.mk k (k[G] ⊗[k] k[G]) k[G]).flip
        (MonoidAlgebra.single (1 : G) (1 : k)))
    change gR ((S.braiding L L).hom.hom.hom.hom
      (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k))) = _
    rw [braid_leftReg_one S, map_sum]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [map_smul]
    have hgR : gR (MonoidAlgebra.single b₁ (1 : k) ⊗ₜ[k] MonoidAlgebra.single a₁ (1 : k)) =
        MonoidAlgebra.single b₁ (1 : k) ⊗ₜ[k]
          (∑ a₂ : G, ∑ b₂ : G, braidCoeff S a₂ b₂ •
            (MonoidAlgebra.single (b₂ * 1) (1 : k) ⊗ₜ[k]
              MonoidAlgebra.single (a₂ * a₁) (1 : k))) :=
      congrArg (MonoidAlgebra.single b₁ (1 : k) ⊗ₜ[k] ·) (braid_leftReg_single S a₁ 1)
    rw [hgR, TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a₂ _ ↦ by
      rw [TensorProduct.tmul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b₂ _ ↦ by rw [TensorProduct.tmul_smul, smul_smul, mul_one]
  rw [hlhs, hrhs] at happ; apply b2.repr.injective; ext ⟨x, y⟩
  have hcoeff := congrArg (fun t ↦ b3R.repr t (x, (y, g))) happ
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hcoeff
  have hbasis : ∀ u v w : G, b3R.repr
      (MonoidAlgebra.single u (1 : k) ⊗ₜ[k]
        (MonoidAlgebra.single v (1 : k) ⊗ₜ[k] MonoidAlgebra.single w (1 : k)))
      (x, (y, g)) = if u = x ∧ v = y ∧ w = g then 1 else 0 := fun u v w ↦ by
    simp only [b3R, b, Module.Basis.tensorProduct_repr_tmul_apply, basis_repr_single, smul_eq_mul]
    by_cases h1 : u = x <;> by_cases h2 : v = y <;> by_cases h3 : w = g <;> simp [h1, h2, h3]
  simp_rw [hbasis] at hcoeff
  have hL : (∑ a : G, ∑ b' : G, braidCoeff S a b' * if b' = x ∧ b' = y ∧ a = g then 1 else 0) =
      b2.repr (comul k G (braidIdemp S g)) (x, y) := by
    dsimp only [braidIdemp]; rw [map_sum, map_sum]
    simp only [b2, b, map_smul, comul_single, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, basis_repr_single, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g)]
    · refine Finset.sum_congr rfl fun b' _ ↦ ?_
      by_cases h1 : b' = x <;> by_cases h2 : b' = y <;> simp [h1, h2]
    · intro a _ ha; exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha]
  have hR : (∑ a₁ : G, ∑ b₁ : G, ∑ a₂ : G, ∑ b₂ : G, braidCoeff S a₁ b₁ * braidCoeff S a₂ b₂ *
        if b₁ = x ∧ b₂ = y ∧ a₂ * a₁ = g then 1 else 0) =
      b2.repr (∑ a : G, braidIdemp S a ⊗ₜ[k] braidIdemp S (g * a⁻¹)) (x, y) := by
    rw [map_sum]
    simp only [b2, Finsupp.finsetSum_apply, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
    · rw [Finset.sum_eq_single_of_mem (g * a₁⁻¹) (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
        · simp only [inv_mul_cancel_right, and_self, ite_true, mul_one]
          rw [basis_repr_braidIdemp S, basis_repr_braidIdemp S, mul_comm]
        · intro b₂ _ hb₂; simp [hb₂]
      · intro a₂ _ ha₂
        refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
        have hne : a₂ * a₁ ≠ g := fun h ↦ ha₂ (by rw [← h, mul_inv_cancel_right])
        simp [hne]
    · intro b₁ _ hb₁
      exact Finset.sum_eq_zero fun a₂ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ by simp [hb₁]
  rw [hL, hR] at hcoeff; exact hcoeff

private theorem mulRight_comul_braidIdemp (S : SymmetricCategory (FDRep k G)) (g a : G) :
    (TensorProduct.map (LinearMap.mulRight k (braidIdemp S a)) LinearMap.id)
      (comul k G (braidIdemp S g)) = braidIdemp S a ⊗ₜ[k] braidIdemp S (g * a⁻¹) := by
  classical
  rw [comul_braidIdemp S g, map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change (braidIdemp S a * braidIdemp S a) ⊗ₜ[k] braidIdemp S (g * a⁻¹) = _
    simp only [braidIdemp_mul S a a, ↓reduceIte]
  · intro x _ hxa
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change (braidIdemp S x * braidIdemp S a) ⊗ₜ[k] braidIdemp S (g * x⁻¹) = 0
    simp only [braidIdemp_mul S x a, hxa, ite_false, TensorProduct.zero_tmul]

/-- Symmetry `R₂₁ * R₁₂ = 1` implies `braidCoeff S y x = braidCoeff S x⁻¹ y`. -/
private theorem braidCoeff_symm (S : SymmetricCategory (FDRep k G)) (x y : G) :
    braidCoeff S y x = braidCoeff S x⁻¹ y := by
  classical
  let L := leftRegObj k G
  let b := MonoidAlgebra.basis G k
  let b2 := b.tensorProduct b
  let R12 : k[G] ⊗[k] k[G] := ∑ a : G, MonoidAlgebra.single a (1 : k) ⊗ₜ[k] braidIdemp S a
  let R21 : k[G] ⊗[k] k[G] := ∑ a : G, braidIdemp S a ⊗ₜ[k] MonoidAlgebra.single a (1 : k)
  let Sinv : k[G] ⊗[k] k[G] := ∑ a : G, MonoidAlgebra.single a⁻¹ (1 : k) ⊗ₜ[k] braidIdemp S a
  have hsum_e : ∑ a : G, braidIdemp S a = 1 := (sum_braidIdemp_and_one_ne_zero S).1
  have hR12_Sinv : R12 * Sinv = 1 := by
    dsimp only [R12, Sinv]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
    have hinner : ∀ a : G,
        (∑ b' : G, (MonoidAlgebra.single a (1 : k) * MonoidAlgebra.single b'⁻¹ (1 : k)) ⊗ₜ[k]
          (braidIdemp S a * braidIdemp S b')) =
        MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] braidIdemp S a := fun a ↦ by
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
      · simp only [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, braidIdemp_mul S,
          ↓reduceIte]
      · intro b' _ hba
        simp only [braidIdemp_mul S, hba.symm, ite_false, TensorProduct.tmul_zero]
    simp_rw [hinner, ← TensorProduct.tmul_sum, hsum_e]; rfl
  have hR21_R12 : R21 * R12 = 1 := by
    have happ := congrArg (fun f : (L ⊗ L : FDRep k G) ⟶ (L ⊗ L : FDRep k G) ↦
      f.hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single (1 : G) (1 : k))) (S.symmetry L L)
    simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      Action.id_hom, FGModuleCat.hom_hom_id, LinearMap.id_apply] at happ
    have hlhs : (S.braiding L L).hom.hom.hom.hom ((S.braiding L L).hom.hom.hom.hom
        (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k))) =
        R21 * R12 := by
      rw [braid_leftReg_one S]
      let fB : (k[G] ⊗[k] k[G]) →ₗ[k] (k[G] ⊗[k] k[G]) := (S.braiding L L).hom.hom.hom.hom
      change fB (∑ a : G, ∑ b' : G, braidCoeff S a b' •
        (MonoidAlgebra.single b' (1 : k) ⊗ₜ[k] MonoidAlgebra.single a (1 : k))) = R21 * R12
      rw [map_sum]
      have hterm : ∀ a : G, fB (∑ b' : G, braidCoeff S a b' •
          (MonoidAlgebra.single b' (1 : k) ⊗ₜ[k] MonoidAlgebra.single a (1 : k))) =
          ∑ a' : G, (braidIdemp S a' * MonoidAlgebra.single a (1 : k)) ⊗ₜ[k]
            (MonoidAlgebra.single a' (1 : k) * braidIdemp S a) := fun a ↦ by
        rw [map_sum]
        have hsub : ∀ b' : G, fB (braidCoeff S a b' •
            (MonoidAlgebra.single b' (1 : k) ⊗ₜ[k] MonoidAlgebra.single a (1 : k))) =
            ∑ a' : G, (braidCoeff S a b' • (braidIdemp S a' * MonoidAlgebra.single a (1 : k))) ⊗ₜ[k]
              MonoidAlgebra.single (a' * b') (1 : k) := fun b' ↦ by
          rw [map_smul, show fB (MonoidAlgebra.single b' (1 : k) ⊗ₜ[k]
              MonoidAlgebra.single a (1 : k)) = _ from braid_leftReg_single S b' a,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          dsimp only [braidIdemp]
          rw [Finset.sum_mul, Finset.smul_sum, Finset.smul_sum, TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          rw [Algebra.smul_mul_assoc, MonoidAlgebra.single_mul_single, mul_one,
            ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
        simp_rw [hsub]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        dsimp only [braidIdemp]; rw [Finset.mul_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      simp_rw [hterm]; rw [Finset.sum_comm]
      dsimp only [R21, R12]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
    rw [← hlhs]; exact happ
  have hR21_eq_Sinv : R21 = Sinv := by
    calc R21 = R21 * (R12 * Sinv) := by rw [hR12_Sinv, mul_one]
      _ = (R21 * R12) * Sinv := (mul_assoc _ _ _).symm
      _ = Sinv := by rw [hR21_R12, one_mul]
  have hcoeff := congrArg (fun t ↦ b2.repr t (x, y)) hR21_eq_Sinv
  have hR21_val : b2.repr R21 (x, y) = braidCoeff S y x := by
    simp only [R21, b2, b, map_sum, Finsupp.finsetSum_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, basis_repr_single, basis_repr_braidIdemp,
      smul_eq_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hSinv_val : b2.repr Sinv (x, y) = braidCoeff S x⁻¹ y := by
    simp only [Sinv, b2, b, map_sum, Finsupp.finsetSum_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, basis_repr_single, basis_repr_braidIdemp,
      smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem x⁻¹ (Finset.mem_univ _)]
    · simp
    · intro a _ hax; simp [show a⁻¹ ≠ x from fun h ↦ hax (by rw [← h, inv_inv])]
  rw [hR21_val, hSinv_val] at hcoeff; exact hcoeff

/-- Computation of the braided trace of `leftRegObj k G` in terms of `∑ a, braidCoeff S a a`. -/
private theorem sum_braidCoeff_diag_eq_one [CharZero k] (S : SymmetricCategory (FDRep k G))
    (htrace :
      η_ (leftRegObj k G) (leftRegObj k G)ᘁ ≫
        (S.braiding (leftRegObj k G) (leftRegObj k G)ᘁ).hom ≫
        ε_ (leftRegObj k G) (leftRegObj k G)ᘁ =
        (Nat.card G : k) • 𝟙 (𝟙_ (FDRep k G))) :
    ∑ a : G, braidCoeff S a a = 1 := by
  classical
  let L := leftRegObj k G; let b := MonoidAlgebra.basis G k
  have hε_hom : (ε_ L Lᘁ).hom.hom.hom = contractLeft k k[G] :=
    (congrArg (fun f : L.Vᘁ ⊗ L.V ⟶ 𝟙_ (FGModuleCat k) ↦ f.hom.hom)
      (Action.evaluation_hom L)).trans (FGModuleCat.evaluation_hom_hom L.V)
  have hη_hom : (η_ L Lᘁ).hom.hom.hom = coevaluation k k[G] :=
    (congrArg (fun f : 𝟙_ (FGModuleCat k) ⟶ L.V ⊗ L.Vᘁ ↦ f.hom.hom)
      (Action.coevaluation_hom L)).trans (FGModuleCat.coevaluation_hom_hom L.V)
  have hcoev_b : coevaluation k k[G] (1 : k) = ∑ g : G, b g ⊗ₜ[k] b.coord g := by
    rw [coevaluation_apply_one k k[G]]
    let B0 := Module.Basis.ofVectorSpace k k[G]
    apply ((b.tensorProduct b.dualBasis).repr).injective; ext ⟨g₁, g₂⟩
    have hL : (b.tensorProduct b.dualBasis).repr (∑ i, B0 i ⊗ₜ[k] B0.coord i) (g₁, g₂) =
        if g₂ = g₁ then 1 else 0 := by
      simp only [map_sum, Finsupp.finsetSum_apply, Module.Basis.tensorProduct_repr_tmul_apply,
        smul_eq_mul, Module.Basis.dualBasis_repr]
      have hsum : (∑ i, B0.coord i (b g₂) * b.repr (B0 i) g₁) = b.repr (b g₂) g₁ := by
        conv_rhs => rw [← B0.sum_repr (b g₂)]
        rw [map_sum]; simp only [map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
          smul_eq_mul, Module.Basis.coord_apply]
      rw [hsum, b.repr_self, Finsupp.single_apply]
    have hR : (b.tensorProduct b.dualBasis).repr (∑ g : G, b g ⊗ₜ[k] b.coord g) (g₁, g₂) =
        if g₂ = g₁ then 1 else 0 := by
      simp only [map_sum, Finsupp.finsetSum_apply, Module.Basis.tensorProduct_repr_tmul_apply,
        smul_eq_mul, Module.Basis.dualBasis_repr, b.repr_self, Finsupp.single_apply,
        Module.Basis.coord_apply]
      rw [Finset.sum_eq_single_of_mem g₁ (Finset.mem_univ g₁)] <;> simp +contextual
    rw [hL, hR]
  have htr_val := congrArg (fun f : 𝟙_ (FDRep k G) ⟶ 𝟙_ (FDRep k G) ↦ f.hom.hom.hom (1 : k)) htrace
  simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
    Action.smul_hom, Action.id_hom, FGModuleCat.hom_hom_smul, FGModuleCat.hom_hom_id,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one] at htr_val
  rw [hη_hom, hε_hom] at htr_val
  let fBL : (k[G] ⊗[k] Module.Dual k k[G]) →ₗ[k] (Module.Dual k k[G] ⊗[k] k[G]) :=
    (S.braiding L Lᘁ).hom.hom.hom.hom
  change contractLeft k k[G] (fBL (coevaluation k k[G] (1 : k))) = (Nat.card G : k) at htr_val
  rw [hcoev_b, map_sum, map_sum] at htr_val
  let coordL (g : G) : ↑(Lᘁ : FDRep k G) := b.coord g
  let basisL (g : G) : ↑L := b g
  let cL : (↑(Lᘁ : FDRep k G) ⊗[k] ↑L) →ₗ[k] k := contractLeft k k[G]
  let coordG (g : G) : ↑L →ₗ[k] k := b.coord g
  have hdual_act : ∀ (h g : G) (v : ↑L),
      cL ((Lᘁ.ρ h (coordL g)) ⊗ₜ[k] v) = coordG g (L.ρ h⁻¹ v) := by
    intro h g v
    have hv : L.ρ h (L.ρ h⁻¹ v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have h1 := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (ε_ L Lᘁ) h)
      (coordL g ⊗ₜ[k] L.ρ h⁻¹ v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hε_hom] at h1
    let f1 : Module.Dual k k[G] := Lᘁ.ρ h (coordL g)
    change contractLeft k k[G] (f1 ⊗ₜ[k] L.ρ h (L.ρ h⁻¹ v)) =
      contractLeft k k[G] (b.coord g ⊗ₜ[k] L.ρ h⁻¹ v) at h1
    rw [hv] at h1; exact h1.trans (contractLeft_apply _ _)
  have hterm_g : ∀ g : G,
      contractLeft k k[G] (fBL (b g ⊗ₜ[k] b.coord g)) = ∑ a : G, braidCoeff S a a := fun g ↦ by
    refine (congrArg cL (braid_apply_tmul S L Lᘁ (basisL g) (coordL g))).trans ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]; simp_rw [map_smul, hdual_act]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · have hg : L.ρ a⁻¹ (L.ρ a (basisL g)) = basisL g := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      rw [hg]
      change braidCoeff S a a • b.coord g (b g) = braidCoeff S a a
      rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro b' _ hba
      have hact : L.ρ b'⁻¹ (L.ρ a (basisL g)) = basisL (b'⁻¹ * (a * g)) := by
        change L.ρ b'⁻¹ (L.ρ a (MonoidAlgebra.single g (1 : k))) = _
        rw [leftRegObj_ρ_single, leftRegObj_ρ_single]; rfl
      have hne : g ≠ b'⁻¹ * (a * g) := fun heq ↦
        hba (mul_right_cancel ((congrArg (b' * ·) heq).trans (mul_inv_cancel_left b' (a * g))))
      rw [hact]
      change braidCoeff S a b' • b.coord g (b (b'⁻¹ * (a * g))) = 0
      rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]; simp [hne.symm]
  simp_rw [hterm_g] at htr_val
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at htr_val
  have hcardG_ne : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'
  exact mul_left_cancel₀ hcardG_ne (by rw [mul_one]; exact htr_val)

end SameUniverseExtraction

/-! ### Same-universe classification theorem -/

section SameUniverseClassification

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Classification of positive-trace symmetric braidings on `FDRep k G` when `G : Type u` lives in
the same universe as `k : Type u`. -/
private theorem exists_normal_abelian_bicharacter_sameUniv
    {G : Type u} [Group G] [Finite G]
    (S : SymmetricCategory (FDRep k G))
    (htrace :
      η_ (FDRep.of (Representation.leftRegular k G))
        (FDRep.of (Representation.leftRegular k G))ᘁ ≫
        (S.braiding (FDRep.of (Representation.leftRegular k G))
          (FDRep.of (Representation.leftRegular k G))ᘁ).hom ≫
        ε_ (FDRep.of (Representation.leftRegular k G))
          (FDRep.of (Representation.leftRegular k G))ᘁ =
        (Nat.card G : k) • 𝟙 (𝟙_ (FDRep k G))) :
    ∃ (A : Subgroup G) (_ : A.Normal) (_ : IsMulCommutative A)
      (R_dual : (A →* kˣ) → (A →* kˣ) → kˣ),
      (∀ φ ψ₁ ψ₂, R_dual φ (ψ₁ * ψ₂) = R_dual φ ψ₁ * R_dual φ ψ₂) ∧
      (∀ φ₁ φ₂ ψ, R_dual (φ₁ * φ₂) ψ = R_dual φ₁ ψ * R_dual φ₂ ψ) ∧
      (∀ φ, R_dual φ φ = 1) ∧
      (∀ ψ, (∀ φ, R_dual ψ φ = 1) → ψ = 1) ∧
      (∀ (g : G) (φ ψ : A →* kˣ),
        R_dual (φ.comp (MulAut.conjNormal g).toMonoidHom)
          (ψ.comp (MulAut.conjNormal g).toMonoidHom) = R_dual φ ψ) ∧
      (∀ (V W : FDRep k G) (φ ψ : A →* kˣ) (v : V) (w : W),
        (∀ a : A, V.ρ a v = (φ a : k) • v) →
        (∀ a : A, W.ρ a w = (ψ a : k) • w) →
        (S.braiding V W).hom.hom.hom.hom (v ⊗ₜ[k] w) = (R_dual ψ φ : k) • (w ⊗ₜ[k] v)) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hsum_e : ∑ a : G, braidIdemp S a = 1 := (sum_braidIdemp_and_one_ne_zero S).1
  have he1_ne : braidIdemp S 1 ≠ 0 := (sum_braidIdemp_and_one_ne_zero S).2
  -- Step 1: Normal subgroup `A := {a : G | braidIdemp S a ≠ 0}`.
  let A : Subgroup G :=
    subgroupOfFiniteMulClosed (fun a ↦ braidIdemp S a ≠ 0) he1_ne fun b' a hb ha hba ↦ by
      have h0 : braidIdemp S a ⊗ₜ[k] braidIdemp S b' = 0 := by
        have h1 := mulRight_comul_braidIdemp S (b' * a) a
        rw [hba, map_zero, mul_inv_cancel_right] at h1; exact h1.symm
      exact (eq_zero_or_eq_zero_of_tmul_eq_zero h0).elim ha hb
  have hA_normal : A.Normal := ⟨fun a ha g h0 ↦ ha (by
    have h1 := braidIdemp_conj S g a
    rw [show braidIdemp S (g * a * g⁻¹) = 0 from h0] at h1
    have h2 : MonoidAlgebra.single g⁻¹ (1 : k) *
        (MonoidAlgebra.single g (1 : k) * braidIdemp S a * MonoidAlgebra.single g⁻¹ (1 : k)) *
        MonoidAlgebra.single g (1 : k) = 0 := by rw [← h1]; simp
    simpa only [mul_assoc, ← mul_assoc (MonoidAlgebra.single g⁻¹ (1 : k)),
      MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_inv_cancel, mul_one,
      ← MonoidAlgebra.one_def, one_mul] using h2)⟩
  have hsum_eA : ∑ a : A, braidIdemp S a.1 = 1 :=
    (sum_eq_sum_subgroup_of_eq_zero A (braidIdemp S) fun _ hx ↦ not_not.mp hx).symm.trans hsum_e
  -- Step 2: Sub-coalgebra `B := span {braidIdemp S a | a ∈ A}` and abelian subgroup `K`.
  let B : Submodule k k[G] := Submodule.span k (Set.range fun a : A ↦ braidIdemp S a.1)
  have he_mem_B : ∀ a : G, braidIdemp S a ∈ B := fun a ↦ by
    by_cases ha : a ∈ A
    · exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    · rw [not_not.mp ha]; exact B.zero_mem
  have hB_mul : ∀ u ∈ B, ∀ v ∈ B, u * v ∈ B := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨a, rfl⟩; intro v hv; induction hv using Submodule.span_induction with
      | mem _ hy => rcases hy with ⟨b', rfl⟩
                    rw [braidIdemp_mul S]; split_ifs <;> [exact he_mem_B _; exact B.zero_mem]
      | zero => simp [B.zero_mem]
      | add _ _ _ _ ihy ihz => rw [mul_add]; exact B.add_mem ihy ihz
      | smul r _ _ ihy => rw [Algebra.mul_smul_comm]; exact B.smul_mem r ihy
    | zero => intro _ _; simp [B.zero_mem]
    | add _ _ _ _ ihx ihy => intro v hv; rw [add_mul]; exact B.add_mem (ihx v hv) (ihy v hv)
    | smul r _ _ ihx => intro v hv; rw [Algebra.smul_mul_assoc]; exact B.smul_mem r (ihx v hv)
  have hB_comm : ∀ u ∈ B, ∀ v ∈ B, u * v = v * u := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨a, rfl⟩; intro v hv; induction hv using Submodule.span_induction with
      | mem _ hy => rcases hy with ⟨b', rfl⟩
                    rw [braidIdemp_mul S, braidIdemp_mul S]
                    by_cases h : a.1 = b'.1 <;> simp [h, eq_comm]
      | zero => simp
      | add _ _ _ _ ihy ihz => rw [mul_add, add_mul, ihy, ihz]
      | smul _ _ _ ihy => rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ihy]
    | zero => intro _ _; simp
    | add _ _ _ _ ihx ihy => intro v hv; rw [add_mul, mul_add, ihx v hv, ihy v hv]
    | smul _ _ _ ihx => intro v hv; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ihx v hv]
  have hcoeff_mem_B : ∀ f ∈ B, ∀ g : G, f.coeff g ≠ 0 → MonoidAlgebra.single g (1 : k) ∈ B := by
    intro f hf g hfg; by_contra hnot
    have hqne : Submodule.Quotient.mk (p := B) (MonoidAlgebra.single g (1 : k)) ≠ 0 := by
      rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
    let BQ := Module.Basis.ofVectorSpace k (k[G] ⧸ B)
    obtain ⟨i, hi⟩ : ∃ i,
        BQ.repr (Submodule.Quotient.mk (p := B) (MonoidAlgebra.single g (1 : k))) i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hqne (BQ.repr.injective (Finsupp.ext fun i ↦ by simpa using hall i))
    let φ : k[G] →ₗ[k] k := (BQ.coord i).comp (Submodule.mkQ B)
    have hφB : ∀ u ∈ B, φ u = 0 := fun u hu ↦ by
      change BQ.coord i (Submodule.Quotient.mk (p := B) u) = 0
      rw [(Submodule.Quotient.mk_eq_zero B).mpr hu, map_zero]
    let Fφ : (k[G] ⊗[k] k[G]) →ₗ[k] k[G] := TensorProduct.lift ((LinearMap.lsmul k k[G]).comp φ)
    have hFφ_zero : ∀ u ∈ B, Fφ (comul k G u) = 0 := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem _ hx => rcases hx with ⟨a, rfl⟩; rw [comul_braidIdemp S a.1, map_sum]
                    exact Finset.sum_eq_zero fun v _ ↦ by
                      change φ (braidIdemp S v) • braidIdemp S (a.1 * v⁻¹) = 0
                      rw [hφB _ (he_mem_B v), zero_smul]
      | zero => simp
      | add _ _ _ _ ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
      | smul _ _ _ ihx => rw [map_smul, map_smul, ihx, smul_zero]
    have hFφ_f := hFφ_zero f hf
    have hFφ_eval : Fφ (comul k G f) = ∑ x : G, (f.coeff x * φ (MonoidAlgebra.single x (1 : k))) •
        MonoidAlgebra.single x (1 : k) := by
      conv_lhs => rw [monoidAlgebra_eq_sum_coeff f]
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_smul, map_smul, comul_single]
      change f.coeff x • (φ (MonoidAlgebra.single x (1 : k)) • MonoidAlgebra.single x (1 : k)) = _
      rw [smul_smul]
    rw [hFφ_eval] at hFφ_f
    have hg0 := congrArg (fun u : k[G] ↦ u.coeff g) hFφ_f
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hg0
    exact (mul_ne_zero hfg hi) hg0
  have hB_one : (1 : k[G]) ∈ B := by
    rw [← hsum_eA]; exact B.sum_mem fun a _ ↦ he_mem_B a.1
  let K : Subgroup G :=
    subgroupOfFiniteMulClosed (fun x ↦ MonoidAlgebra.single x (1 : k) ∈ B)
      (by simpa [MonoidAlgebra.one_def] using hB_one)
      fun x y hx hy ↦ by simpa [MonoidAlgebra.single_mul_single] using hB_mul _ hx _ hy
  have hK_comm : IsMulCommutative K := ⟨⟨fun x y ↦ Subtype.ext (by
    have hc := hB_comm _ x.2 _ y.2
    simp only [MonoidAlgebra.single_mul_single, mul_one] at hc
    have h1 := congrArg (fun u : k[G] ↦ u.coeff (x.1 * y.1)) hc
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte] at h1
    by_contra hne
    have hne' : y.1 * x.1 ≠ x.1 * y.1 := fun h ↦ hne h.symm
    simp only [hne', ↓reduceIte] at h1; exact one_ne_zero h1)⟩⟩
  let _ : CommGroup K := { (inferInstance : Group K) with mul_comm := hK_comm.is_comm.comm }
  have hB_eq_spanK :
      B = Submodule.span k (Set.range fun x : K ↦ MonoidAlgebra.single x.1 (1 : k)) := by
    apply le_antisymm
    · intro f hf; rw [monoidAlgebra_eq_sum_coeff f]
      refine Submodule.sum_mem _ fun x _ ↦ ?_
      by_cases hfx : f.coeff x = 0
      · rw [hfx, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨x, hcoeff_mem_B f hf x hfx⟩, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩; exact x.2
  have hliA : LinearIndependent k (fun a : A ↦ braidIdemp S a.1) := by
    rw [Fintype.linearIndependent_iff]; intro r hr a
    have hmul : (∑ c' : A, r c' • braidIdemp S c'.1) * braidIdemp S a.1 = 0 := by rw [hr, zero_mul]
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at hmul
    · simp only [Algebra.smul_mul_assoc, braidIdemp_mul S, ↓reduceIte] at hmul
      exact (smul_eq_zero.mp hmul).resolve_right a.2
    · intro c' _ hca
      simp only [Algebra.smul_mul_assoc, braidIdemp_mul S, Subtype.coe_ne_coe.mpr hca, ite_false,
        smul_zero]
  have hcardAK : Nat.card A = Nat.card K := by
    have hliK : LinearIndependent k (fun x : K ↦ MonoidAlgebra.single x.1 (1 : k)) :=
      (MonoidAlgebra.basis G k).linearIndependent.comp Subtype.val Subtype.val_injective
    have h1 : Module.finrank k B = Fintype.card A := by simpa [B] using finrank_span_eq_card hliA
    have h2 : Module.finrank k B = Fintype.card K := by
      rw [hB_eq_spanK]; exact finrank_span_eq_card hliK
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; omega
  -- Step 3: Eigencharacter isomorphism `Φ : A ≃* (K →* kˣ)` and `K = A`.
  have hex_eig : ∀ (a : A) (x : K),
      ∃ r : k, MonoidAlgebra.single x.1 (1 : k) * braidIdemp S a.1 = r • braidIdemp S a.1 := by
    intro a x; have hxmem : MonoidAlgebra.single x.1 (1 : k) ∈ B := x.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hxmem
    obtain ⟨r, hr⟩ := hxmem; refine ⟨r a, ?_⟩
    rw [← hr, Finset.sum_mul, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp only [Algebra.smul_mul_assoc, braidIdemp_mul S, ↓reduceIte]
    · intro c' _ hca
      simp only [Algebra.smul_mul_assoc, braidIdemp_mul S, Subtype.coe_ne_coe.mpr hca, ite_false,
        smul_zero]
  let eigVal (a : A) (x : K) : k := Classical.choose (hex_eig a x)
  have heig_spec : ∀ (a : A) (x : K),
      MonoidAlgebra.single x.1 (1 : k) * braidIdemp S a.1 = eigVal a x • braidIdemp S a.1 :=
    fun a x ↦ Classical.choose_spec (hex_eig a x)
  have heig_mul : ∀ (a : A) (x y : K), eigVal a (x * y) = eigVal a x * eigVal a y := fun a x y ↦
    smul_left_injective k a.2 (by
      dsimp only; rw [← heig_spec a (x * y)]
      change MonoidAlgebra.single (x.1 * y.1) (1 : k) * braidIdemp S a.1 = _
      rw [← mul_one (1 : k), ← MonoidAlgebra.single_mul_single, mul_assoc, heig_spec a y,
        Algebra.mul_smul_comm, heig_spec a x, smul_smul, mul_comm])
  have heig_one : ∀ a : A, eigVal a 1 = 1 := fun a ↦
    smul_left_injective k a.2 (by
      dsimp only; rw [← heig_spec a 1]
      change MonoidAlgebra.single (1 : G) (1 : k) * braidIdemp S a.1 = _
      rw [← MonoidAlgebra.one_def, one_mul, one_smul])
  have heig_ne : ∀ (a : A) (x : K), eigVal a x ≠ 0 := fun a x h0 ↦ by
    have h1 : eigVal a x * eigVal a x⁻¹ = 1 := by rw [← heig_mul, mul_inv_cancel, heig_one]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  let χ (a : A) : K →* kˣ :=
    { toFun := fun x ↦ Units.mk0 (eigVal a x) (heig_ne a x)
      map_one' := Units.ext (heig_one a)
      map_mul' := fun x y ↦ Units.ext (heig_mul a x y) }
  have hχ_mul : ∀ (b' a : A) (x : K), χ (b' * a) x = χ b' x * χ a x := fun b' a x ↦ by
    apply Units.ext
    have hne : braidIdemp S a.1 ⊗ₜ[k] braidIdemp S b'.1 ≠ (0 : k[G] ⊗[k] k[G]) := fun h0 ↦
      (eq_zero_or_eq_zero_of_tmul_eq_zero h0).elim a.2 b'.2
    have h2 : (TensorProduct.map (LinearMap.mulRight k (braidIdemp S a.1)) LinearMap.id)
        (comul k G (MonoidAlgebra.single x.1 (1 : k) * braidIdemp S (b'.1 * a.1))) =
        (χ (b' * a) x : k) • (braidIdemp S a.1 ⊗ₜ[k] braidIdemp S b'.1) := by
      have hm := heig_spec (b' * a) x
      change MonoidAlgebra.single x.1 (1 : k) * braidIdemp S (b'.1 * a.1) =
        (χ (b' * a) x : k) • braidIdemp S (b'.1 * a.1) at hm
      rw [hm, map_smul, map_smul, mulRight_comul_braidIdemp S (b'.1 * a.1) a.1,
        mul_inv_cancel_right]
    have h3 : (TensorProduct.map (LinearMap.mulRight k (braidIdemp S a.1)) LinearMap.id)
        (comul k G (MonoidAlgebra.single x.1 (1 : k) * braidIdemp S (b'.1 * a.1))) =
        ((χ b' x : k) * (χ a x : k)) • (braidIdemp S a.1 ⊗ₜ[k] braidIdemp S b'.1) := by
      rw [comul_mul_single, comul_braidIdemp S (b'.1 * a.1), map_sum, map_sum,
        Finset.sum_eq_single_of_mem a.1 (Finset.mem_univ a.1)]
      · rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        change ((MonoidAlgebra.single x.1 (1 : k) * braidIdemp S a.1) * braidIdemp S a.1) ⊗ₜ[k]
          (MonoidAlgebra.single x.1 (1 : k) * braidIdemp S (b'.1 * a.1 * a.1⁻¹)) = _
        rw [mul_inv_cancel_right, heig_spec a x, heig_spec b' x, Algebra.smul_mul_assoc,
          braidIdemp_mul S]
        simp only [↓reduceIte]
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]; rfl
      · intro u _ hua
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        change ((MonoidAlgebra.single x.1 (1 : k) * braidIdemp S u) * braidIdemp S a.1) ⊗ₜ[k] _ = 0
        simp only [mul_assoc, braidIdemp_mul S, hua, ite_false, mul_zero, TensorProduct.zero_tmul]
    exact smul_left_injective k hne (h2.symm.trans h3)
  let Φ : A →* (K →* kˣ) :=
    { toFun := χ
      map_one' := MonoidHom.ext fun x ↦ by
        have h1 := hχ_mul 1 1 x; rw [one_mul] at h1
        exact mul_left_cancel (a := χ 1 x) (by rw [← h1, MonoidHom.one_apply, mul_one])
      map_mul' := fun b' a ↦ MonoidHom.ext (hχ_mul b' a) }
  have hΦ_inj : Function.Injective Φ := by
    intro a₁ a₂ h12; by_contra hne
    have hmem : braidIdemp S a₁.1 ∈
        Submodule.span k (Set.range fun x : K ↦ MonoidAlgebra.single x.1 (1 : k)) :=
      hB_eq_spanK ▸ he_mem_B a₁.1
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨r, hr⟩ := hmem
    have hcoeff_eq : ∀ c' : A, (∑ x : K, r x * (Φ c' x : k)) • braidIdemp S c'.1 =
        if c' = a₁ then braidIdemp S a₁.1 else 0 := fun c' ↦ by
      have hm := congrArg (· * braidIdemp S c'.1) hr
      rw [Finset.sum_mul, braidIdemp_mul S] at hm
      have hlhs : (∑ x : K, (r x • MonoidAlgebra.single x.1 (1 : k)) * braidIdemp S c'.1) =
          (∑ x : K, r x * (Φ c' x : k)) • braidIdemp S c'.1 := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [Algebra.smul_mul_assoc, heig_spec c' x, smul_smul]; rfl
      rw [hlhs] at hm
      by_cases h : c' = a₁
      · subst h; simpa using hm
      · simpa [h, Subtype.coe_ne_coe.mpr (Ne.symm h)] using hm
    have h1 : (∑ x : K, r x * (Φ a₁ x : k)) = 1 :=
      smul_left_injective k a₁.2 (by simpa using hcoeff_eq a₁)
    have h2 : (∑ x : K, r x * (Φ a₂ x : k)) = 0 :=
      (smul_eq_zero.mp (by simpa [Ne.symm hne] using hcoeff_eq a₂)).resolve_right a₂.2
    rw [← h12, h1] at h2; exact one_ne_zero h2
  have hA_comm : IsMulCommutative A :=
    ⟨⟨fun a₁ a₂ ↦ hΦ_inj (MonoidHom.ext fun x ↦ by
      simp only [map_mul, MonoidHom.mul_apply]; exact mul_comm _ _)⟩⟩
  have hΦ_bij : Function.Bijective Φ := by
    have : Fintype (K →* kˣ) := Fintype.ofFinite _
    have hcard_eq : Fintype.card A = Fintype.card (K →* kˣ) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity K k, hcardAK]
    exact ⟨hΦ_inj,
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp hΦ_inj⟩
  have hcardK_ne : (Nat.card K : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := K)).ne'
  have he_formula : ∀ a : A, braidIdemp S a.1 = (Nat.card K : k)⁻¹ •
        ∑ x : K, (((Φ a x)⁻¹ : kˣ) : k) • MonoidAlgebra.single x.1 (1 : k) := fun a ↦ by
    let idem : k[G] :=
      (Nat.card K : k)⁻¹ • ∑ x : K, (((Φ a x)⁻¹ : kˣ) : k) • MonoidAlgebra.single x.1 (1 : k)
    have hidem_mul : ∀ c' : A, idem * braidIdemp S c'.1 = if c' = a then braidIdemp S a.1 else 0 :=
      fun c' ↦ by
        dsimp only [idem]; rw [Algebra.smul_mul_assoc, Finset.sum_mul]
        have hterm : ∀ x : K,
            ((((Φ a x)⁻¹ : kˣ) : k) • MonoidAlgebra.single x.1 (1 : k)) * braidIdemp S c'.1 =
              ((((Φ a x)⁻¹ : kˣ) : k) * (Φ c' x : k)) • braidIdemp S c'.1 := fun x ↦ by
          rw [Algebra.smul_mul_assoc, heig_spec c' x, smul_smul]; rfl
        simp_rw [hterm, ← Finset.sum_smul, smul_smul, sum_inv_mul_char_eq_ite]
        by_cases hca : c' = a
        · subst hca; simp
        · simp [hca, show Φ a ≠ Φ c' from fun h ↦ hca (hΦ_inj h).symm]
    calc braidIdemp S a.1 = ∑ c' : A, if c' = a then braidIdemp S a.1 else 0 := by simp
      _ = ∑ c' : A, idem * braidIdemp S c'.1 := Finset.sum_congr rfl fun c' _ ↦ (hidem_mul c').symm
      _ = idem * ∑ c' : A, braidIdemp S c'.1 := (Finset.mul_sum _ _ _).symm
      _ = idem := by rw [hsum_eA, mul_one]
  have hc_formula : ∀ a x : G,
      braidCoeff S a x = if ha : a ∈ A then if hx : x ∈ K then
        (Nat.card K : k)⁻¹ * (((Φ ⟨a, ha⟩ ⟨x, hx⟩)⁻¹ : kˣ) : k) else 0 else 0 := fun a x ↦ by
    by_cases ha : a ∈ A
    · simp only [ha, dite_true]
      rw [← braidIdemp_coeff S a x, he_formula ⟨a, ha⟩, MonoidAlgebra.coeff_smul_apply,
        MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, smul_eq_mul]
      simp only [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        smul_eq_mul]
      by_cases hx : x ∈ K
      · simp only [hx, dite_true]
        rw [Finset.sum_eq_single_of_mem ⟨x, hx⟩ (Finset.mem_univ _)]
        · simp
        · intro y _ hy; simp [show y.1 ≠ x from fun h ↦ hy (Subtype.ext h)]
      · simp only [hx, dite_false]
        rw [Finset.sum_eq_zero fun y _ ↦ by simp [show y.1 ≠ x from fun h ↦ hx (h ▸ y.2)],
          mul_zero]
    · simp only [ha, dite_false]
      rw [← braidIdemp_coeff S a x, not_not.mp ha, MonoidAlgebra.coeff_zero]; rfl
  have hK_le_A : K ≤ A := fun x hx ↦ by
    have h1 := braidCoeff_symm S x 1
    rw [hc_formula 1 x] at h1; simp only [A.one_mem, hx, dite_true] at h1
    have hne : (Nat.card K : k)⁻¹ * (((Φ ⟨1, A.one_mem⟩ ⟨x, hx⟩)⁻¹ : kˣ) : k) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hcardK_ne) (Units.ne_zero _)
    have hinv_mem : x⁻¹ ∈ A := by
      by_contra hnot
      rw [hc_formula x⁻¹ 1] at h1; simp only [hnot, dite_false] at h1; exact hne h1
    simpa using A.inv_mem hinv_mem
  have hK_eq_A : K = A := Subgroup.eq_of_le_of_card_ge hK_le_A (le_of_eq hcardAK)
  -- Step 4: Build `ΦA : A ≃* (A →* kˣ)`, skew-symmetry, alternating, and `R_dual`.
  let eKA : K ≃* A := MulEquiv.subgroupCongr hK_eq_A
  let ΦA_hom : A →* (A →* kˣ) :=
    { toFun := fun a ↦ (Φ a).comp eKA.symm.toMonoidHom
      map_one' := by ext x; simp
      map_mul' := fun a₁ a₂ ↦ by ext x; simp }
  let ΦA : A ≃* (A →* kˣ) :=
    MulEquiv.ofBijective ΦA_hom
      ⟨fun a₁ a₂ h ↦ hΦ_inj (MonoidHom.ext fun x ↦ by
          simpa [ΦA_hom] using congrArg (fun f : A →* kˣ ↦ f (eKA x)) h),
        fun ψ ↦ by
          obtain ⟨a, ha⟩ := hΦ_bij.2 (ψ.comp eKA.toMonoidHom)
          exact ⟨a, MonoidHom.ext fun x ↦ by
            simpa [ΦA_hom] using congrArg (fun f : K →* kˣ ↦ f (eKA.symm x)) ha⟩⟩
  have hcardA_ne : (Nat.card A : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := A)).ne'
  have hc_A : ∀ a x : G,
      braidCoeff S a x = if ha : a ∈ A then if hx : x ∈ A then
        (Nat.card A : k)⁻¹ * (((ΦA ⟨a, ha⟩ ⟨x, hx⟩)⁻¹ : kˣ) : k) else 0 else 0 := fun a x ↦ by
    rw [hc_formula a x]
    by_cases ha : a ∈ A
    · simp only [ha, dite_true]
      by_cases hx : x ∈ A
      · have hxK : x ∈ K := hK_eq_A.symm ▸ hx
        simp only [hx, hxK, dite_true, hcardAK]; congr 2
      · simp [hx, show x ∉ K from fun h ↦ hx (hK_eq_A ▸ h)]
    · simp [ha]
  have hΦA_skew : ∀ a b' : A, ΦA a b' * ΦA b' a = 1 := fun a b' ↦ by
    have h1 := braidCoeff_symm S b'.1 a.1
    rw [hc_A a.1 b'.1, hc_A b'.1⁻¹ a.1] at h1
    simp only [a.2, b'.2, A.inv_mem b'.2, dite_true] at h1
    have h3 : (ΦA a b')⁻¹ = (ΦA b'⁻¹ a)⁻¹ :=
      Units.ext (mul_left_cancel₀ (inv_ne_zero hcardA_ne) h1)
    rw [inv_inj, map_inv, MonoidHom.inv_apply] at h3; rw [h3, inv_mul_cancel]
  have hΦA_diag : ∀ a : A, ΦA a a = 1 := by
    have hsum_diag : ∑ a : G, braidCoeff S a a = 1 := sum_braidCoeff_diag_eq_one S htrace
    have hsum_A : ∑ a : A, (((ΦA a a)⁻¹ : kˣ) : k) = (Nat.card A : k) := by
      have h1 : (∑ a : G, braidCoeff S a a) =
          (Nat.card A : k)⁻¹ * ∑ a : A, (((ΦA a a)⁻¹ : kˣ) : k) := by
        rw [Finset.mul_sum,
          sum_eq_sum_subgroup_of_eq_zero A (fun a ↦ braidCoeff S a a) fun x hx ↦ by
            rw [hc_A x x]; simp [hx]]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hc_A a.1 a.1]; simp [a.2]
      rw [h1] at hsum_diag
      exact mul_left_cancel₀ (inv_ne_zero hcardA_ne)
        (by rw [hsum_diag, inv_mul_cancel₀ hcardA_ne])
    have hpm : ∀ a : A, (((ΦA a a)⁻¹ : kˣ) : k) = 1 ∨ (((ΦA a a)⁻¹ : kˣ) : k) = -1 := fun a ↦ by
      have hsq : (((ΦA a a)⁻¹ : kˣ) : k) * (((ΦA a a)⁻¹ : kˣ) : k) = 1 := by
        rw [← Units.val_mul, ← mul_inv, hΦA_skew a a, inv_one, Units.val_one]
      rcases mul_eq_zero.mp (by linear_combination hsq :
        ((((ΦA a a)⁻¹ : kˣ) : k) - 1) * ((((ΦA a a)⁻¹ : kˣ) : k) + 1) = 0) with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    let Sneg : Finset A := Finset.univ.filter (fun a : A ↦ ΦA a a ≠ 1)
    have hdiff : ∑ a : A, ((1 : k) - (((ΦA a a)⁻¹ : kˣ) : k)) = 2 * (Sneg.card : k) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun a : A ↦ ΦA a a ≠ 1) Finset.univ)]
      · have h2 : ∀ a ∈ Sneg, (1 : k) - (((ΦA a a)⁻¹ : kˣ) : k) = 2 := fun a ha ↦ by
          simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          rcases hpm a with h1 | hneg
          · exact (ha (inv_eq_one.mp (Units.ext h1))).elim
          · rw [hneg]; ring
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · intro a _ ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
        rw [ha, inv_one, Units.val_one, sub_self]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, hsum_A, sub_self] at hdiff
    have hS0 : Sneg.card = 0 :=
      Nat.cast_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_left two_ne_zero)
    intro a; by_contra hne
    exact Finset.notMem_empty a (Finset.card_eq_zero.mp hS0 ▸ (by simp [Sneg, hne] : a ∈ Sneg))
  have hΦA_conj : ∀ (g : G) (a b' : A),
      ΦA (MulAut.conjNormal g a) (MulAut.conjNormal g b') = ΦA a b' := fun g a b' ↦ by
    have h1 := braidCoeff_conj S g a.1 b'.1
    rw [hc_A (g * a.1 * g⁻¹) (g * b'.1 * g⁻¹), hc_A a.1 b'.1] at h1
    simp only [hA_normal.conj_mem a.1 a.2 g, hA_normal.conj_mem b'.1 b'.2 g, a.2, b'.2,
      dite_true] at h1
    exact inv_injective (Units.ext (mul_left_cancel₀ (inv_ne_zero hcardA_ne) h1))
  let R_dual : (A →* kˣ) → (A →* kˣ) → kˣ := fun ψ φ ↦ φ (ΦA.symm ψ)
  refine ⟨A, hA_normal, hA_comm, R_dual, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ ψ₁ ψ₂; rfl
  · intro φ₁ φ₂ ψ; dsimp only [R_dual]; rw [map_mul, map_mul]
  · intro φ; obtain ⟨a, rfl⟩ := ΦA.surjective φ
    dsimp only [R_dual]; rw [ΦA.symm_apply_apply]; exact hΦA_diag a
  · intro ψ hψ
    have h2 : ΦA.symm ψ = 1 := ΦA.injective (MonoidHom.ext fun a ↦ by
      have hs := hΦA_skew a (ΦA.symm ψ)
      rw [show ΦA a (ΦA.symm ψ) = 1 from hψ (ΦA a), one_mul] at hs
      exact hs.trans (by simp))
    rw [← ΦA.apply_symm_apply ψ, h2, map_one]
  · intro g φ ψ
    dsimp only [R_dual]
    have hcancel : MulAut.conjNormal g (MulAut.conjNormal g⁻¹ (ΦA.symm φ)) = ΦA.symm φ := by
      ext; simp
    have hsymm : ΦA.symm (φ.comp (MulAut.conjNormal g).toMonoidHom) =
        MulAut.conjNormal g⁻¹ (ΦA.symm φ) := by
      apply ΦA.injective; rw [ΦA.apply_symm_apply]
      refine MonoidHom.ext fun x ↦ ?_
      have h1 := hΦA_conj g (MulAut.conjNormal g⁻¹ (ΦA.symm φ)) x
      rw [hcancel, ΦA.apply_symm_apply] at h1; exact h1
    rw [hsymm]
    change ψ (MulAut.conjNormal g (MulAut.conjNormal g⁻¹ (ΦA.symm φ))) = ψ (ΦA.symm φ)
    rw [hcancel]
  · intro V W φ ψ v w hv hw
    rw [braid_apply_tmul S V W v w, sum_eq_sum_subgroup_of_eq_zero A _ fun x hx ↦
      Finset.sum_eq_zero fun b' _ ↦ by rw [hc_A x b']; simp [hx]]
    have hterm : ∀ a : A,
        (∑ b' : G, braidCoeff S a.1 b' • (W.ρ b' w ⊗ₜ[k] V.ρ a.1 v)) =
        if a = ΦA.symm ψ then (R_dual ψ φ : k) • (w ⊗ₜ[k] v) else 0 := fun a ↦ by
      rw [sum_eq_sum_subgroup_of_eq_zero A _ fun x hx ↦ by rw [hc_A a.1 x]; simp [a.2, hx]]
      have h1 : ∀ b' : A, braidCoeff S a.1 b'.1 • (W.ρ b'.1 w ⊗ₜ[k] V.ρ a.1 v) =
          ((Nat.card A : k)⁻¹ * ((((ΦA a b')⁻¹ : kˣ) : k) * (ψ b' : k)) * (φ a : k)) •
            (w ⊗ₜ[k] v) := fun b' ↦ by
        rw [hc_A a.1 b'.1, hw b', hv a]
        simp only [a.2, b'.2, dite_true, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_smul]
        congr 1; ring
      simp_rw [h1, ← Finset.sum_smul, ← Finset.sum_mul, ← Finset.mul_sum, sum_inv_mul_char_eq_ite]
      by_cases ha : a = ΦA.symm ψ
      · subst ha
        simp only [ΦA.apply_symm_apply, ite_true, inv_mul_cancel₀ hcardA_ne, one_mul, R_dual]
      · simp [ha, show ΦA a ≠ ψ from fun h ↦ ha (by rw [← h, ΦA.symm_apply_apply])]
    simp_rw [hterm]; simp

end SameUniverseClassification

/-! ### Universe-polymorphic classification of symmetric braidings on `FDRep k G` -/

namespace FDRep

/-- **Classification of positive-trace symmetric braidings on `FDRep k G`**:
let `k` be an algebraically closed field of characteristic zero, `G` a finite group, and
`S : SymmetricCategory (FDRep k G)` a symmetric braiding whose braided trace on the left regular
representation `FDRep.leftRegular k G` equals `(Nat.card G : k) • 𝟙 _`. Then there exist a normal
abelian subgroup `A : Subgroup G` and a nondegenerate alternating `G`-invariant bicharacter
`R_dual : (A →* kˣ) → (A →* kˣ) → kˣ` such that for all `V, W : FDRep k G` and `A`-weight vectors
`v ∈ V_φ`, `w ∈ W_ψ`,
`(S.braiding V W).hom.hom.hom.hom (v ⊗ₜ[k] w) = (R_dual ψ φ : k) • (w ⊗ₜ[k] v)`. -/
theorem exists_normal_abelian_bicharacter_of_symmetricBraiding
    {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Finite G]
    (S : SymmetricCategory (FDRep k G))
    (htrace :
      η_ (leftRegular k G) (leftRegular k G)ᘁ ≫
        (S.braiding (leftRegular k G) (leftRegular k G)ᘁ).hom ≫
        ε_ (leftRegular k G) (leftRegular k G)ᘁ =
        (Nat.card G : k) • 𝟙 (𝟙_ (FDRep k G))) :
    ∃ (A : Subgroup G) (_ : A.Normal) (_ : IsMulCommutative A)
      (R_dual : (A →* kˣ) → (A →* kˣ) → kˣ),
      (∀ φ ψ₁ ψ₂, R_dual φ (ψ₁ * ψ₂) = R_dual φ ψ₁ * R_dual φ ψ₂) ∧
      (∀ φ₁ φ₂ ψ, R_dual (φ₁ * φ₂) ψ = R_dual φ₁ ψ * R_dual φ₂ ψ) ∧
      (∀ φ, R_dual φ φ = 1) ∧
      (∀ ψ, (∀ φ, R_dual ψ φ = 1) → ψ = 1) ∧
      (∀ (g : G) (φ ψ : A →* kˣ),
        R_dual (φ.comp (MulAut.conjNormal g).toMonoidHom)
          (ψ.comp (MulAut.conjNormal g).toMonoidHom) = R_dual φ ψ) ∧
      (∀ (V W : FDRep k G) (φ ψ : A →* kˣ) (v : V) (w : W),
        (∀ a : A, V.ρ a v = (φ a : k) • v) →
        (∀ a : A, W.ρ a w = (ψ a : k) • w) →
        (S.braiding V W).hom.hom.hom.hom (v ⊗ₜ[k] w) = (R_dual ψ φ : k) • (w ⊗ₜ[k] v)) := by
  have : Small.{u} G := Small.mk' ((Finite.equivFin G).trans Equiv.ulift.symm)
  let H := Shrink.{u} G
  have : Finite H := Finite.of_equiv G (equivShrink G)
  have : Fintype H := Fintype.ofFinite H
  let φ : G ≃* H := (Shrink.mulEquiv (α := G)).symm
  let S' : SymmetricCategory (FDRep k H) := symmCatOfMulEquiv φ S
  let res : FDRep k H ⥤ FDRep k G := Action.res (FGModuleCat.{u} k) φ.toMonoidHom
  let LH : FDRep k H := FDRep.of (Representation.leftRegular k H)
  let resLH : FDRep k G := res.obj LH
  have hres_iso : leftRegular k G ≅ resLH := by
    have : Fintype G := Fintype.ofFinite G
    let eS := FDRep.ofShrinkEquiv (Representation.leftRegular k G)
    let eLin : leftRegular k G ≃ₗ[k] resLH :=
      eS.toLinearEquiv.trans (MonoidAlgebra.domCongr k k φ).toLinearEquiv
    refine eLin.toFDRepIso fun g x ↦ ?_
    let x' : FDRep.ofShrink (Representation.leftRegular k G) := x
    have hint := LinearMap.congr_fun (eS.isIntertwining' g) x'
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hint
    change (MonoidAlgebra.domCongr k k φ) (eS.toLinearMap ((FDRep.ofShrink _).ρ g x')) =
      LH.ρ (φ g) ((MonoidAlgebra.domCongr k k φ) (eS.toLinearMap x'))
    rw [hint]; set y := eS.toLinearMap x'
    rw [monoidAlgebra_eq_sum_coeff y, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul]; congr 1
    simp [LH, Representation.leftRegular, Representation.ofMulAction_single,
      MonoidAlgebra.domCongr_single]
  have htrace_res : η_ resLH resLHᘁ ≫ (S.braiding resLH resLHᘁ).hom ≫ ε_ resLH resLHᘁ =
      (Nat.card G : k) • 𝟙 (𝟙_ (FDRep k G)) := by rw [← braidedTrace_eq_of_iso S hres_iso, htrace]
  let hdual_iso : res.obj LHᘁ ≅ resLHᘁ :=
    Action.mkIso (Iso.refl (LH.Vᘁ : FGModuleCat.{u} k)) fun g ↦
      FGModuleCat.hom_ext (LinearMap.ext fun f ↦ LinearMap.ext fun v ↦ by
        let f' : Module.Dual k k[H] := f; let v' : k[H] := v
        have hεLH : (ε_ LH LHᘁ).hom.hom.hom = contractLeft k k[H] :=
          (congrArg (fun m : LH.Vᘁ ⊗ LH.V ⟶ 𝟙_ (FGModuleCat k) ↦ m.hom.hom)
            (Action.evaluation_hom LH)).trans (FGModuleCat.evaluation_hom_hom LH.V)
        have hεres : (ε_ resLH resLHᘁ).hom.hom.hom = contractLeft k k[H] :=
          (congrArg (fun m : resLH.Vᘁ ⊗ resLH.V ⟶ 𝟙_ (FGModuleCat k) ↦ m.hom.hom)
            (Action.evaluation_hom resLH)).trans (FGModuleCat.evaluation_hom_hom resLH.V)
        have hv_inv : LH.ρ (φ g) (LH.ρ ((φ g)⁻¹) v') = v' := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
        have h1 := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (ε_ LH LHᘁ) (φ g))
          ((show (LHᘁ : FDRep k H) from f') ⊗ₜ[k] LH.ρ ((φ g)⁻¹) v')
        have h2 := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (ε_ resLH resLHᘁ) g)
          ((show (resLHᘁ : FDRep k G) from f') ⊗ₜ[k]
            (show (resLH : FDRep k G) from LH.ρ ((φ g)⁻¹) v'))
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hεLH] at h1
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hεres] at h2
        let f1 : Module.Dual k k[H] := LHᘁ.ρ (φ g) f'
        let f2 : Module.Dual k k[H] := resLHᘁ.ρ g f'
        change contractLeft k k[H] (f1 ⊗ₜ[k] LH.ρ (φ g) (LH.ρ ((φ g)⁻¹) v')) =
          contractLeft k k[H] (f' ⊗ₜ[k] LH.ρ ((φ g)⁻¹) v') at h1
        change contractLeft k k[H] (f2 ⊗ₜ[k] LH.ρ (φ g) (LH.ρ ((φ g)⁻¹) v')) =
          contractLeft k k[H] (f' ⊗ₜ[k] LH.ρ ((φ g)⁻¹) v') at h2
        rw [hv_inv, contractLeft_apply, contractLeft_apply] at h1 h2
        exact h1.trans h2.symm)
  have htraceH : η_ LH LHᘁ ≫ (S'.braiding LH LHᘁ).hom ≫ ε_ LH LHᘁ =
      (Nat.card H : k) • 𝟙 (𝟙_ (FDRep k H)) := by
    apply Action.hom_ext
    have hnat_eq : (S.braiding resLH resLHᘁ).hom.hom =
        (S.braiding resLH (res.obj LHᘁ)).hom.hom := by
      apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y
      let y' : res.obj LHᘁ := y
      have h := congrArg (fun m : (resLH ⊗ res.obj LHᘁ : FDRep k G) ⟶ (resLHᘁ ⊗ resLH : FDRep k G) ↦
        m.hom.hom.hom (x ⊗ₜ[k] y')) (S.braiding_naturality_right resLH hdual_iso.hom)
      simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at h
      have hL : (resLH ◁ hdual_iso.hom).hom.hom.hom (x ⊗ₜ[k] y') = x ⊗ₜ[k] y :=
        (TensorProduct.map_tmul (LinearMap.id : resLH →ₗ[k] resLH) hdual_iso.hom.hom.hom.hom
          x y').trans rfl
      have hR : ∀ z : (res.obj LHᘁ ⊗ resLH : FDRep k G),
          (hdual_iso.hom ▷ resLH).hom.hom.hom z = z := fun z ↦
        congrFun (congrArg DFunLike.coe
          (TensorProduct.map_id (R := k) (M := res.obj LHᘁ) (N := resLH))) z
      rw [hL] at h; exact h.trans (hR _)
    have h1 := congrArg Action.Hom.hom htrace_res
    simp only [Action.comp_hom, Action.evaluation_hom, Action.coevaluation_hom,
      Action.smul_hom, Action.id_hom] at h1 ⊢
    rw [Nat.card_congr φ.toEquiv.symm, symmCatOfMulEquiv_braiding_hom_hom φ S LH LHᘁ, ← hnat_eq]
    exact h1
  obtain ⟨AH, hAH_norm, hAH_comm, R_H, hR_mul2, hR_mul1, hR_alt, hR_nondeg, hR_conj, hR_act⟩ :=
    exists_normal_abelian_bicharacter_sameUniv S' htraceH
  -- Transport `(AH, R_H)` back to `G` along `φ : G ≃* H`.
  let A : Subgroup G := AH.comap φ.toMonoidHom
  let eA : A ≃* AH :=
    { toFun := fun a ↦ ⟨φ a.1, a.2⟩
      invFun := fun b ↦ ⟨φ.symm b.1, by change φ (φ.symm b.1) ∈ AH; simp⟩
      left_inv := fun a ↦ Subtype.ext (φ.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (φ.apply_symm_apply b.1)
      map_mul' := fun a₁ a₂ ↦ Subtype.ext (map_mul φ a₁.1 a₂.1) }
  let push (χ : A →* kˣ) : AH →* kˣ := χ.comp eA.symm.toMonoidHom
  let R_dual : (A →* kˣ) → (A →* kˣ) → kˣ := fun ψ χ ↦ R_H (push ψ) (push χ)
  refine ⟨A, Subgroup.Normal.comap hAH_norm φ.toMonoidHom,
    ⟨⟨fun a₁ a₂ ↦ eA.injective (by rw [map_mul, map_mul, hAH_comm.is_comm.comm])⟩⟩,
    R_dual, fun χ ψ₁ ψ₂ ↦ hR_mul2 (push χ) (push ψ₁) (push ψ₂),
    fun χ₁ χ₂ ψ ↦ hR_mul1 (push χ₁) (push χ₂) (push ψ),
    fun χ ↦ hR_alt (push χ), ?_, ?_, ?_⟩
  · intro ψ hψ
    have hH : push ψ = 1 := hR_nondeg (push ψ) fun χH ↦ by
      have h1 := hψ (χH.comp eA.toMonoidHom)
      have hp : push (χH.comp eA.toMonoidHom) = χH :=
        MonoidHom.ext fun x ↦ congrArg χH (eA.apply_symm_apply x)
      dsimp only [R_dual] at h1; rwa [hp] at h1
    exact MonoidHom.ext fun a ↦ by simpa [push] using congrArg (fun f : AH →* kˣ ↦ f (eA a)) hH
  · intro g χ ψ; dsimp only [R_dual]
    have hconj_push : ∀ τ : A →* kˣ,
        push (τ.comp (MulAut.conjNormal g).toMonoidHom) =
          (push τ).comp (MulAut.conjNormal (φ g)).toMonoidHom := fun τ ↦
      MonoidHom.ext fun b ↦ congrArg τ (Subtype.ext (by
        change g * φ.symm b.1 * g⁻¹ = φ.symm (φ g * b.1 * (φ g)⁻¹)
        simp [map_mul, map_inv]))
    rw [hconj_push, hconj_push]; exact hR_conj (φ g) (push χ) (push ψ)
  · intro V W χ ψ v w hv hw
    let VH : FDRep k H := (Action.res (FGModuleCat.{u} k) φ.symm.toMonoidHom).obj V
    let WH : FDRep k H := (Action.res (FGModuleCat.{u} k) φ.symm.toMonoidHom).obj W
    have hact := hR_act VH WH (push χ) (push ψ) v w
      (fun a ↦ hv (eA.symm a)) (fun a ↦ hw (eA.symm a))
    rw [symmCatOfMulEquiv_braiding_hom_hom φ S VH WH] at hact
    let mkIso (U : FDRep k G) :
        res.obj ((Action.res (FGModuleCat.{u} k) φ.symm.toMonoidHom).obj U) ≅ U :=
      Action.mkIso (Iso.refl U.V) fun g ↦ FGModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        change U.ρ (φ.symm (φ g)) x = U.ρ g x; rw [φ.symm_apply_apply])
    let eV := mkIso V; let eW := mkIso W
    have hnat : (eV.hom ⊗ₘ eW.hom) ≫ (S.braiding V W).hom =
        (S.braiding (res.obj VH) (res.obj WH)).hom ≫ (eW.hom ⊗ₘ eV.hom) := by
      rw [tensorHom_def, Category.assoc, S.braiding_naturality_right, ← Category.assoc,
        S.braiding_naturality_left, Category.assoc, ← tensorHom_def']
    have h1 := congrArg (fun m : (res.obj VH ⊗ res.obj WH : FDRep k G) ⟶ (W ⊗ V : FDRep k G) ↦
      m.hom.hom.hom (v ⊗ₜ[k] w)) hnat
    simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at h1
    have hL : (eV.hom ⊗ₘ eW.hom).hom.hom.hom (v ⊗ₜ[k] w) = v ⊗ₜ[k] w :=
      (TensorProduct.map_tmul (LinearMap.id : V →ₗ[k] V) (LinearMap.id : W →ₗ[k] W) v w).trans rfl
    have hR : ∀ z : W ⊗[k] V, (eW.hom ⊗ₘ eV.hom).hom.hom.hom z = z := fun z ↦
      congrFun (congrArg DFunLike.coe (TensorProduct.map_id (R := k) (M := W) (N := V))) z
    rw [hL] at h1; exact h1.trans ((hR _).trans hact)

end FDRep
