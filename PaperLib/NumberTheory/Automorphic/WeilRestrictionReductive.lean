module

public import Mathlib.NumberTheory.NumberField.Basic
public import PaperLib.RepresentationTheory.ReductiveGroup.ArithmeticLattices
public import PaperLib.RepresentationTheory.ReductiveGroup.ArithmeticSubgroups
public import PaperLib.RepresentationTheory.ReductiveGroup.GaloisForms
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.RingTheory.WeilRestriction.Basic

import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.BaseChange
import TauCeti.Algebra.AlgebraicGroup.NormTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Reductive.Product
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.RingTheory.Etale.Field
import TauCeti.RingTheory.Etale.Galois

/-!
# Weil Restriction of Connected Reductive Groups over Number Fields

This module proves, under standard Lean axioms, that for a connected reductive algebraic group
$G$ over a number field $F$, the Weil restriction $\mathrm{Res}_{F/\mathbb{Q}} G$ has the
following structural properties:

1. **Reductivity and linear embedding**
   (`PaperLib.AdelicAutomorphic.exists_generalLinearQuotient_reductive_weilRestriction`):
   $\mathrm{Res}_{F/\mathbb{Q}} G$ is isomorphic over $\mathbb{Q}$ to a closed connected
   reductive subgroup of $\mathrm{GL}_{n, \mathbb{Q}}$.
2. **Anisotropy equivalence**
   (`PaperLib.AdelicAutomorphic.isRationalAnisotropic_weilRestriction_iff`):
   $\mathrm{Res}_{F/\mathbb{Q}} G$ is $\mathbb{Q}$-anisotropic if and only if $G$ is
   $F$-anisotropic.
3. **Character-triviality equivalence**
   (`PaperLib.AdelicAutomorphic.subsingleton_groupLike_weilRestriction_iff`):
   $\mathrm{Res}_{F/\mathbb{Q}} G$ has no nontrivial $\mathbb{Q}$-rational characters if and only
   if $G$ has no nontrivial $F$-rational characters.

## Source correspondence

- `PaperLib.AdelicAutomorphic.exists_generalLinearQuotient_reductive_weilRestriction`:
  Theorem `thm:wrr-reductive-embedding` in `WeilRestrictionReductive.tex`.
- `PaperLib.AdelicAutomorphic.isRationalAnisotropic_weilRestriction_iff`:
  Theorem `thm:wrr-anisotropic-iff` in `WeilRestrictionReductive.tex`.
- `PaperLib.AdelicAutomorphic.subsingleton_groupLike_weilRestriction_iff`:
  Theorem `thm:wrr-character-iff` in `WeilRestrictionReductive.tex`.

## References

- A. Borel and J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), 55–150, §6.17–6.21.
- A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer, 1991.
- B. Conrad, O. Gabber, and G. Prasad, *Pseudo-reductive Groups*, 2nd ed., Cambridge University
  Press, 2015, Appendix A.5.
- J. S. Milne, *Algebraic Groups*, Cambridge Studies in Advanced Mathematics 170, Cambridge
  University Press, 2017.
-/

public section

open CategoryTheory NumberField WithConv
open scoped LaurentPolynomial TensorProduct

namespace PaperLib.AdelicAutomorphic

section WeilRestrictionReductive

universe u

variable (F : Type u) [Field F] [NumberField F]

/-- An opaque copy of `AlgebraicClosure F` carrying only its `ℚ`-algebra structure, avoiding any
typeclass diamond when equipping it with an arbitrary `ℚ`-embedding `τ : F →ₐ[ℚ] SplitField F`. -/
private def SplitField : Type u := AlgebraicClosure F

private noncomputable local instance : Field (SplitField F) :=
  inferInstanceAs (Field (AlgebraicClosure F))

private local instance : CharZero (SplitField F) :=
  inferInstanceAs (CharZero (AlgebraicClosure F))

private local instance : IsAlgClosed (SplitField F) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure F))

private noncomputable local instance : Algebra ℚ (SplitField F) :=
  inferInstanceAs (Algebra ℚ (AlgebraicClosure F))

private local instance : Algebra.IsAlgebraic ℚ (SplitField F) :=
  Algebra.IsAlgebraic.trans (R := ℚ) (S := F) (A := AlgebraicClosure F)

private noncomputable def canonicalEmb : F →ₐ[ℚ] SplitField F :=
  IsScalarTower.toAlgHom ℚ F (AlgebraicClosure F)

private lemma algebra_etale_rat : Algebra.Etale ℚ F :=
  Algebra.Etale.of_isSeparable ℚ F

private noncomputable def splitTensorRightEquiv
    (T : Type u) [CommRing T] [Algebra (SplitField F) T]
    [Algebra ℚ T] [IsScalarTower ℚ (SplitField F) T] :
    T ⊗[ℚ] F ≃ₐ[T] ((F →ₐ[ℚ] SplitField F) → T) := by
  classical
  let _ : Algebra.Etale ℚ F := algebra_etale_rat F
  refine (Algebra.TensorProduct.cancelBaseChange ℚ (SplitField F) T T F).symm.trans ?_
  refine (Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T)
    (Algebra.Etale.tensorProductEquivPi ℚ (SplitField F) F)).trans ?_
  refine (Algebra.TensorProduct.piRight (SplitField F) T T
    (fun _ : F →ₐ[ℚ] SplitField F ↦ SplitField F)).trans ?_
  exact AlgEquiv.piCongrRight fun _ ↦
    Algebra.TensorProduct.rid (SplitField F) T T

@[simp]
private theorem splitTensorRightEquiv_tmul
    (T : Type u) [CommRing T] [Algebra (SplitField F) T]
    [Algebra ℚ T] [IsScalarTower ℚ (SplitField F) T]
    (t : T) (b : F) (τ : F →ₐ[ℚ] SplitField F) :
    splitTensorRightEquiv F T (t ⊗ₜ[ℚ] b) τ =
      t * algebraMap (SplitField F) T (τ b) := by
  classical
  simp [splitTensorRightEquiv, Algebra.algebraMap_eq_smul_one]

private noncomputable def splitTensorLeftEquiv
    (T : Type u) [CommRing T] [Algebra (SplitField F) T]
    [Algebra ℚ T] [IsScalarTower ℚ (SplitField F) T] :
    F ⊗[ℚ] T ≃ₐ[ℚ] ((F →ₐ[ℚ] SplitField F) → T) :=
  (Algebra.TensorProduct.comm ℚ F T).trans
    ((splitTensorRightEquiv F T).restrictScalars ℚ)

@[simp]
private theorem splitTensorLeftEquiv_tmul
    (T : Type u) [CommRing T] [Algebra (SplitField F) T]
    [Algebra ℚ T] [IsScalarTower ℚ (SplitField F) T]
    (b : F) (t : T) (τ : F →ₐ[ℚ] SplitField F) :
    splitTensorLeftEquiv F T (b ⊗ₜ[ℚ] t) τ =
      t * algebraMap (SplitField F) T (τ b) := by
  simp [splitTensorLeftEquiv]

private noncomputable def baseChangeAt
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (τ : F →ₐ[ℚ] SplitField F) :
    TauCeti.FiniteTypeCommHopfAlgCat.{u, u} (SplitField F) :=
  let _ : Algebra F (SplitField F) := τ.toAlgebra
  TauCeti.FiniteTypeCommHopfAlgCat.baseChange (K := SplitField F) G

private theorem reductive_baseChangeAt
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (hRed : TauCeti.reductiveCommHopfAlgProperty F G)
    (τ : F →ₐ[ℚ] SplitField F) :
    TauCeti.reductiveCommHopfAlgProperty (SplitField F) (baseChangeAt F G τ) := by
  let _ : Algebra F (SplitField F) := τ.toAlgebra
  have hConn : TauCeti.geometricallyConnectedCommHopfAlgProperty (SplitField F)
      (baseChangeAt F G τ).obj :=
    TauCeti.geometricallyConnectedCommHopfAlgProperty.baseChange F (SplitField F) G.obj
      hRed.geometricallyConnected
  have hLR : TauCeti.linearlyReductiveCommHopfAlgProperty (SplitField F)
      (baseChangeAt F G τ).obj :=
    hRed.linearlyReductive.baseChange (SplitField F)
  exact (TauCeti.reductiveCommHopfAlgProperty_iff_linearlyReductive
    (baseChangeAt F G τ) hConn).mpr hLR

private def piCongrLeftMulEquiv {ι₁ ι₂ : Type*}
    (M : ι₂ → Type*) [∀ i, Mul (M i)] (e : ι₁ ≃ ι₂) :
    (∀ i, M (e i)) ≃* (∀ j, M j) :=
  MulEquiv.symm
    { toFun := fun g i ↦ g (e i)
      invFun := fun f j ↦ (e.apply_symm_apply j) ▸ f (e.symm j)
      left_inv := fun g ↦ funext fun j ↦ by
        have h : ∀ (j' : ι₂) (hj : j' = j), (hj ▸ g j' : M j) = g j := by
          intro j' hj; subst hj; rfl
        exact h (e (e.symm j)) (e.apply_symm_apply j)
      right_inv := fun f ↦ funext fun i ↦ by
        have h : ∀ (i' : ι₁) (hi : e i' = e i), (hi ▸ f i' : M (e i)) = f i := by
          intro i' hi; cases e.injective hi; rfl
        exact h (e.symm (e i)) (e.apply_symm_apply (e i))
      map_mul' := fun _ _ ↦ rfl }

@[simp]
private theorem piCongrLeftMulEquiv_apply {ι₁ ι₂ : Type*}
    (M : ι₂ → Type*) [∀ i, Mul (M i)] (e : ι₁ ≃ ι₂) (f : ∀ i, M (e i)) (j : ι₂) :
    piCongrLeftMulEquiv M e f j = (e.apply_symm_apply j) ▸ f (e.symm j) :=
  rfl

@[simp]
private theorem piCongrLeftMulEquiv_symm_apply {ι₁ ι₂ : Type*}
    (M : ι₂ → Type*) [∀ i, Mul (M i)] (e : ι₁ ≃ ι₂) (g : ∀ j, M j) (i : ι₁) :
    (piCongrLeftMulEquiv M e).symm g i = g (e i) :=
  rfl

private noncomputable def finTensorProd {Ω : Type u} [Field Ω] :
    ∀ {d : ℕ}, (Fin (d + 1) → TauCeti.FiniteTypeCommHopfAlgCat.{u, u} Ω) →
      TauCeti.FiniteTypeCommHopfAlgCat.{u, u} Ω
  | 0, f => f 0
  | _ + 1, f =>
      TauCeti.FiniteTypeCommHopfAlgCat.tensorProduct (f 0)
        (finTensorProd fun i ↦ f i.succ)

private theorem reductive_finTensorProd {Ω : Type u} [Field Ω] :
    ∀ {d : ℕ} (f : Fin (d + 1) → TauCeti.FiniteTypeCommHopfAlgCat.{u, u} Ω),
      (∀ i, TauCeti.reductiveCommHopfAlgProperty Ω (f i)) →
      TauCeti.reductiveCommHopfAlgProperty Ω (finTensorProd f)
  | 0, _, hf => hf 0
  | _ + 1, f, hf =>
      TauCeti.reductiveCommHopfAlgProperty.tensorProduct (f 0)
        (finTensorProd fun i ↦ f i.succ) (hf 0)
        (reductive_finTensorProd (fun i ↦ f i.succ) fun i ↦ hf i.succ)

private noncomputable def finTensorProdPointsMulEquiv {Ω : Type u} [Field Ω]
    {T : Type u} [CommRing T] [Algebra Ω T] :
    ∀ {d : ℕ} (f : Fin (d + 1) → TauCeti.FiniteTypeCommHopfAlgCat.{u, u} Ω),
      WithConv ((finTensorProd f).obj →ₐ[Ω] T) ≃*
        ∀ i : Fin (d + 1), WithConv ((f i).obj →ₐ[Ω] T)
  | 0, _ =>
      { toFun := fun x i ↦ by cases Fin.eq_zero i; exact x
        invFun := fun g ↦ g 0
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ funext fun i ↦ by cases Fin.eq_zero i; rfl
        map_mul' := fun _ _ ↦ funext fun i ↦ by cases Fin.eq_zero i; rfl }
  | _ + 1, f =>
      (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := (f 0).obj)
        (H₂ := (finTensorProd fun i ↦ f i.succ).obj) (A := T)).trans
      { toFun := fun p ↦ Fin.cons p.1 (finTensorProdPointsMulEquiv (fun i ↦ f i.succ) p.2)
        invFun := fun g ↦
          (g 0, (finTensorProdPointsMulEquiv (fun i ↦ f i.succ)).symm (fun i ↦ g i.succ))
        left_inv := fun ⟨_, b⟩ ↦ by
          refine Prod.ext rfl ?_
          simp
        right_inv := fun g ↦ by
          funext i
          refine Fin.cases rfl (fun j ↦ ?_) i
          simp
        map_mul' := fun p q ↦ by
          funext i
          refine Fin.cases rfl (fun j ↦ ?_) i
          simp [map_mul] }

private lemma toConv_comp_eq_mapValue {Ω H T₁ T₂ : Type u}
    [Field Ω] [CommRing H] [Bialgebra Ω H] [CommRing T₁] [Algebra Ω T₁]
    [CommRing T₂] [Algebra Ω T₂] (h : T₁ →ₐ[Ω] T₂) (x : WithConv (H →ₐ[Ω] T₁)) :
    toConv (h.comp x.ofConv) = AlgHom.mapValue (H := H) h x :=
  WithConv.ofConv_injective <| by rw [AlgHom.mapValue_apply]

private theorem finTensorProdPointsMulEquiv_natural {Ω : Type u} [Field Ω]
    {T₁ T₂ : Type u} [CommRing T₁] [Algebra Ω T₁] [CommRing T₂] [Algebra Ω T₂]
    (h : T₁ →ₐ[Ω] T₂) :
    ∀ {d : ℕ} (f : Fin (d + 1) → TauCeti.FiniteTypeCommHopfAlgCat.{u, u} Ω)
      (x : WithConv ((finTensorProd f).obj →ₐ[Ω] T₁)) (i : Fin (d + 1)),
      finTensorProdPointsMulEquiv f (toConv (h.comp x.ofConv)) i =
        toConv (h.comp (finTensorProdPointsMulEquiv f x i).ofConv)
  | 0, _, _, i => by cases Fin.eq_zero i; rfl
  | _ + 1, f, x, i => by
      let H₁ := (f 0).obj
      let H₂ := (finTensorProd fun k ↦ f k.succ).obj
      let x' : WithConv ((H₁ ⊗[Ω] H₂) →ₐ[Ω] T₁) := x
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := H₁) (H₂ := H₂)
            (A := T₂) (toConv (h.comp x'.ofConv))).1 =
          toConv (h.comp (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := H₁)
            (H₂ := H₂) (A := T₁) x').1.ofConv)
        rw [toConv_comp_eq_mapValue, TauCeti.AffineGroup.Product.pointsMulEquiv_mapValue_fst,
          toConv_comp_eq_mapValue]
      · change finTensorProdPointsMulEquiv (fun k ↦ f k.succ)
            (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := H₁) (H₂ := H₂)
              (A := T₂) (toConv (h.comp x'.ofConv))).2 j =
          toConv (h.comp (finTensorProdPointsMulEquiv (fun k ↦ f k.succ)
            (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := H₁) (H₂ := H₂)
              (A := T₁) x').2 j).ofConv)
        rw [toConv_comp_eq_mapValue, TauCeti.AffineGroup.Product.pointsMulEquiv_mapValue_snd,
          ← toConv_comp_eq_mapValue]
        exact finTensorProdPointsMulEquiv_natural h (fun k ↦ f k.succ) _ j

private noncomputable def finTensorProdProj {Ω : Type u} [Field Ω] :
    ∀ {d : ℕ} (f : Fin (d + 1) → TauCeti.FiniteTypeCommHopfAlgCat.{u, u} Ω)
      (i : Fin (d + 1)),
      (finTensorProd f).obj →ₐc[Ω] (f i).obj
  | 0, _, i => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact BialgHom.id Ω _
  | _ + 1, f, i =>
      Fin.cases
        (TauCeti.Bialgebra.TensorProduct.projectLeft (R := Ω) (H₁ := (f 0).obj)
          (H₂ := (finTensorProd fun k ↦ f k.succ).obj))
        (fun j ↦ (finTensorProdProj (fun k ↦ f k.succ) j).comp
          (TauCeti.Bialgebra.TensorProduct.projectRight (R := Ω) (H₁ := (f 0).obj)
            (H₂ := (finTensorProd fun k ↦ f k.succ).obj)))
        i

private theorem groupLike_eq_one_of_projectLeft_right {Ω H₁ H₂ : Type u}
    [Field Ω] [CommRing H₁] [HopfAlgebra Ω H₁] [CommRing H₂] [HopfAlgebra Ω H₂]
    (ψ : GroupLike Ω (H₁ ⊗[Ω] H₂))
    (hL : (TauCeti.Bialgebra.TensorProduct.projectLeft (R := Ω) (H₁ := H₁) (H₂ := H₂)) ψ.1 = 1)
    (hR : (TauCeti.Bialgebra.TensorProduct.projectRight (R := Ω) (H₁ := H₁) (H₂ := H₂)) ψ.1 = 1) :
    ψ = 1 := by
  let pL : H₁ ⊗[Ω] H₂ →ₐ[Ω] H₁ ⊗[Ω] H₂ :=
    (TauCeti.Bialgebra.TensorProduct.includeLeft (R := Ω) (H₁ := H₁) (H₂ := H₂)).toAlgHom.comp
      (TauCeti.Bialgebra.TensorProduct.projectLeft (R := Ω) (H₁ := H₁) (H₂ := H₂)).toAlgHom
  let pR : H₁ ⊗[Ω] H₂ →ₐ[Ω] H₁ ⊗[Ω] H₂ :=
    (TauCeti.Bialgebra.TensorProduct.includeRight (R := Ω) (H₁ := H₁) (H₂ := H₂)).toAlgHom.comp
      (TauCeti.Bialgebra.TensorProduct.projectRight (R := Ω) (H₁ := H₁) (H₂ := H₂)).toAlgHom
  have hid : toConv (AlgHom.id Ω (H₁ ⊗[Ω] H₂)) = toConv pL * toConv pR := by
    apply (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := H₁) (H₂ := H₂)
      (A := H₁ ⊗[Ω] H₂)).injective
    rw [map_mul]
    have hL_pt : toConv pL = (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := H₁)
        (H₂ := H₂) (A := H₁ ⊗[Ω] H₂)).symm
        (toConv (TauCeti.Bialgebra.TensorProduct.includeLeft (R := Ω) (H₁ := H₁)
          (H₂ := H₂)).toAlgHom, 1) :=
      TauCeti.AffineGroup.Product.mapDomain_projectLeft (R := Ω) (H₁ := H₁) (H₂ := H₂)
        (toConv (TauCeti.Bialgebra.TensorProduct.includeLeft (R := Ω) (H₁ := H₁)
          (H₂ := H₂)).toAlgHom)
    have hR_pt : toConv pR = (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := H₁)
        (H₂ := H₂) (A := H₁ ⊗[Ω] H₂)).symm
        (1, toConv (TauCeti.Bialgebra.TensorProduct.includeRight (R := Ω) (H₁ := H₁)
          (H₂ := H₂)).toAlgHom) :=
      TauCeti.AffineGroup.Product.mapDomain_projectRight (R := Ω) (H₁ := H₁) (H₂ := H₂)
        (toConv (TauCeti.Bialgebra.TensorProduct.includeRight (R := Ω) (H₁ := H₁)
          (H₂ := H₂)).toAlgHom)
    rw [hL_pt, hR_pt, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    simp [TauCeti.AffineGroup.Product.pointsMulEquiv_apply, BialgHom.mapDomain_apply]
  apply GroupLike.val_injective
  have hval := congrArg (fun f : WithConv ((H₁ ⊗[Ω] H₂) →ₐ[Ω] H₁ ⊗[Ω] H₂) ↦ f.ofConv ψ.1) hid
  rw [ofConv_toConv, AlgHom.id_apply, AlgHom.convMul_apply,
    ψ.isGroupLikeElem_val.comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul] at hval
  have hpL : pL ψ.1 = 1 := by
    change (TauCeti.Bialgebra.TensorProduct.includeLeft (R := Ω) (H₁ := H₁) (H₂ := H₂))
      ((TauCeti.Bialgebra.TensorProduct.projectLeft (R := Ω) (H₁ := H₁) (H₂ := H₂)) ψ.1) = 1
    rw [hL, map_one]
  have hpR : pR ψ.1 = 1 := by
    change (TauCeti.Bialgebra.TensorProduct.includeRight (R := Ω) (H₁ := H₁) (H₂ := H₂))
      ((TauCeti.Bialgebra.TensorProduct.projectRight (R := Ω) (H₁ := H₁) (H₂ := H₂)) ψ.1) = 1
    rw [hR, map_one]
  rw [ofConv_toConv, ofConv_toConv, hpL, hpR, mul_one] at hval
  exact hval

private theorem groupLike_eq_one_of_finTensorProd {Ω : Type u} [Field Ω] :
    ∀ {d : ℕ} (f : Fin (d + 1) → TauCeti.FiniteTypeCommHopfAlgCat.{u, u} Ω)
      (ψ : GroupLike Ω (finTensorProd f).obj),
      (∀ i, finTensorProdProj f i ψ.1 = 1) → ψ = 1
  | 0, _, ψ, h => by
      have h0 := h 0
      dsimp [finTensorProdProj] at h0
      exact GroupLike.val_injective h0
  | _ + 1, f, ψ, h => by
      let H₁ := (f 0).obj
      let H₂ := (finTensorProd fun k ↦ f k.succ).obj
      let ψ' : GroupLike Ω (H₁ ⊗[Ω] H₂) := ψ
      have hL : (TauCeti.Bialgebra.TensorProduct.projectLeft (R := Ω) (H₁ := H₁) (H₂ := H₂))
          ψ'.1 = 1 := h 0
      have hR_gl : ((TauCeti.Bialgebra.TensorProduct.projectRight (R := Ω) (H₁ := H₁)
          (H₂ := H₂)).mapGroupLike ψ') = 1 :=
        groupLike_eq_one_of_finTensorProd (fun k ↦ f k.succ) _ fun j ↦ by
          have hj := h j.succ
          change (finTensorProdProj (fun k ↦ f k.succ) j)
            ((TauCeti.Bialgebra.TensorProduct.projectRight (R := Ω) (H₁ := H₁) (H₂ := H₂))
              ψ'.1) = 1 at hj
          rwa [BialgHom.val_mapGroupLike]
      have hR : (TauCeti.Bialgebra.TensorProduct.projectRight (R := Ω) (H₁ := H₁) (H₂ := H₂))
          ψ'.1 = 1 := by
        have hval := congrArg GroupLike.val hR_gl
        rwa [BialgHom.val_mapGroupLike, GroupLike.val_one] at hval
      exact groupLike_eq_one_of_projectLeft_right ψ' hL hR

private noncomputable def weilRestrictionSplitPointsMulEquiv
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (T : Type u) [CommRing T] [Algebra (SplitField F) T]
    [Algebra ℚ T] [IsScalarTower ℚ (SplitField F) T] :
    WithConv (TauCeti.Algebra.WeilRestriction ℚ F G.obj →ₐ[ℚ] T) ≃*
      ∀ τ : F →ₐ[ℚ] SplitField F, WithConv ((baseChangeAt F G τ).obj →ₐ[SplitField F] T) := by
  let Ω := SplitField F
  let proj (τ : F →ₐ[ℚ] Ω) :
      let _ : Algebra F T := RingHom.toAlgebra ((algebraMap Ω T).comp τ.toRingHom)
      F ⊗[ℚ] T →ₐ[F] T :=
    let _ : Algebra F T := RingHom.toAlgebra ((algebraMap Ω T).comp τ.toRingHom)
    { toRingHom := (Pi.evalRingHom (fun _ : F →ₐ[ℚ] Ω ↦ T) τ).comp
        (splitTensorLeftEquiv F T).toAlgHom.toRingHom
      commutes' := fun b ↦ by
        change splitTensorLeftEquiv F T (b ⊗ₜ[ℚ] 1) τ = algebraMap Ω T (τ b)
        rw [splitTensorLeftEquiv_tmul, one_mul] }
  let toFun_τ (τ : F →ₐ[ℚ] Ω) :
      WithConv (G.obj →ₐ[F] F ⊗[ℚ] T) →* WithConv ((baseChangeAt F G τ).obj →ₐ[Ω] T) :=
    let _ : Algebra F Ω := τ.toAlgebra
    let _ : Algebra F T := RingHom.toAlgebra ((algebraMap Ω T).comp τ.toRingHom)
    let _ : IsScalarTower F Ω T := IsScalarTower.of_algebraMap_eq' rfl
    (TauCeti.AlgHom.baseChangePointsMulEquiv (k := F) (K := Ω)
      (A := G.obj) (R := T)).toMonoidHom.comp (AlgHom.mapValue (proj τ))
  let Φ : WithConv (G.obj →ₐ[F] F ⊗[ℚ] T) →*
      ∀ τ : F →ₐ[ℚ] Ω, WithConv ((baseChangeAt F G τ).obj →ₐ[Ω] T) :=
    MonoidHom.pi toFun_τ
  refine (TauCeti.Algebra.WeilRestriction.pointsMulEquiv ℚ F G.obj T).trans
    (MulEquiv.ofBijective Φ ?_)
  constructor
  · intro f₁ f₂ hEq
    apply WithConv.ofConv_injective
    ext x
    apply (splitTensorLeftEquiv F T).injective
    funext τ
    let _ : Algebra F Ω := τ.toAlgebra
    let _ : Algebra F T := RingHom.toAlgebra ((algebraMap Ω T).comp τ.toRingHom)
    let _ : IsScalarTower F Ω T := IsScalarTower.of_algebraMap_eq' rfl
    have hτ := congrArg (fun g : ∀ τ, WithConv ((baseChangeAt F G τ).obj →ₐ[Ω] T) ↦
      (g τ).ofConv ((1 : Ω) ⊗ₜ[F] x)) hEq
    let e := TauCeti.AlgHom.baseChangePointsMulEquiv (k := F) (K := Ω) (A := G.obj) (R := T)
    change (e (AlgHom.mapValue (proj τ) f₁)).ofConv ((1 : Ω) ⊗ₜ[F] x) =
      (e (AlgHom.mapValue (proj τ) f₂)).ofConv ((1 : Ω) ⊗ₜ[F] x) at hτ
    rw [TauCeti.AlgHom.baseChangePointsMulEquiv_apply_ofConv,
      TauCeti.AlgHom.baseChangePointsMulEquiv_apply_ofConv,
      AlgHom.liftEquiv_tmul, AlgHom.liftEquiv_tmul, one_smul, one_smul,
      AlgHom.mapValue_apply, AlgHom.mapValue_apply] at hτ
    exact hτ
  · intro g
    let hRing (τ : F →ₐ[ℚ] Ω) : G.obj →+* T :=
      let _ : Algebra F Ω := τ.toAlgebra
      let _ : Algebra F T := RingHom.toAlgebra ((algebraMap Ω T).comp τ.toRingHom)
      let _ : IsScalarTower F Ω T := IsScalarTower.of_algebraMap_eq' rfl
      ((TauCeti.AlgHom.baseChangePointsMulEquiv (k := F) (K := Ω) (A := G.obj) (R := T)).symm
        (g τ)).ofConv.toRingHom
    let f : G.obj →ₐ[F] F ⊗[ℚ] T :=
      { toRingHom := (splitTensorLeftEquiv F T).symm.toAlgHom.toRingHom.comp (RingHom.pi hRing)
        commutes' := fun b ↦ by
          apply (splitTensorLeftEquiv F T).injective
          funext τ
          change splitTensorLeftEquiv F T ((splitTensorLeftEquiv F T).symm (fun τ' ↦
            hRing τ' (algebraMap F G.obj b))) τ = splitTensorLeftEquiv F T (b ⊗ₜ[ℚ] 1) τ
          rw [AlgEquiv.apply_symm_apply, splitTensorLeftEquiv_tmul, one_mul]
          let _ : Algebra F Ω := τ.toAlgebra
          let _ : Algebra F T := RingHom.toAlgebra ((algebraMap Ω T).comp τ.toRingHom)
          let _ : IsScalarTower F Ω T := IsScalarTower.of_algebraMap_eq' rfl
          exact ((TauCeti.AlgHom.baseChangePointsMulEquiv (k := F) (K := Ω) (A := G.obj)
            (R := T)).symm (g τ)).ofConv.commutes b }
    refine ⟨toConv f, funext fun τ ↦ ?_⟩
    let _ : Algebra F Ω := τ.toAlgebra
    let _ : Algebra F T := RingHom.toAlgebra ((algebraMap Ω T).comp τ.toRingHom)
    let _ : IsScalarTower F Ω T := IsScalarTower.of_algebraMap_eq' rfl
    let e := TauCeti.AlgHom.baseChangePointsMulEquiv (k := F) (K := Ω) (A := G.obj) (R := T)
    apply e.symm.injective
    apply WithConv.ofConv_injective
    ext x
    change (e.symm (e (AlgHom.mapValue (proj τ) (toConv f)))).ofConv x = hRing τ x
    rw [e.symm_apply_apply, AlgHom.mapValue_apply]
    change splitTensorLeftEquiv F T
        ((splitTensorLeftEquiv F T).symm (fun τ' ↦ hRing τ' x)) τ = hRing τ x
    rw [AlgEquiv.apply_symm_apply]

private theorem weilRestrictionSplitPointsMulEquiv_apply_tmul
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    {T : Type u} [CommRing T] [Algebra (SplitField F) T]
    [Algebra ℚ T] [IsScalarTower ℚ (SplitField F) T]
    (x : WithConv (TauCeti.Algebra.WeilRestriction ℚ F G.obj →ₐ[ℚ] T))
    (τ : F →ₐ[ℚ] SplitField F) (ω : SplitField F) (h : G.obj) :
    let _ : Algebra F (SplitField F) := τ.toAlgebra
    (weilRestrictionSplitPointsMulEquiv F G T x τ).ofConv (ω ⊗ₜ[F] h) =
      algebraMap (SplitField F) T ω *
        splitTensorLeftEquiv F T
          (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F G.obj T x.ofConv h) τ := by
  let _ : Algebra F (SplitField F) := τ.toAlgebra
  let _ : Algebra F T := RingHom.toAlgebra ((algebraMap (SplitField F) T).comp τ.toRingHom)
  let _ : IsScalarTower F (SplitField F) T := IsScalarTower.of_algebraMap_eq' rfl
  change ((TauCeti.AlgHom.baseChangePointsMulEquiv (k := F) (K := SplitField F) (A := G.obj)
    (R := T)) (AlgHom.mapValue
      ({ toRingHom := (Pi.evalRingHom (fun _ : F →ₐ[ℚ] SplitField F ↦ T) τ).comp
          (splitTensorLeftEquiv F T).toAlgHom.toRingHom
         commutes' := fun b ↦ by
          change splitTensorLeftEquiv F T (b ⊗ₜ[ℚ] 1) τ = algebraMap (SplitField F) T (τ b)
          rw [splitTensorLeftEquiv_tmul, one_mul] } : F ⊗[ℚ] T →ₐ[F] T)
      (TauCeti.Algebra.WeilRestriction.pointsMulEquiv ℚ F G.obj T x))).ofConv (ω ⊗ₜ[F] h) = _
  rw [TauCeti.AlgHom.baseChangePointsMulEquiv_apply_ofConv, AlgHom.liftEquiv_tmul,
    Algebra.smul_def, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    TauCeti.Algebra.WeilRestriction.pointsMulEquiv_apply]
  rfl

private theorem weilRestrictionSplitPointsMulEquiv_natural
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    {T₁ T₂ : Type u} [CommRing T₁] [Algebra (SplitField F) T₁]
    [Algebra ℚ T₁] [IsScalarTower ℚ (SplitField F) T₁]
    [CommRing T₂] [Algebra (SplitField F) T₂]
    [Algebra ℚ T₂] [IsScalarTower ℚ (SplitField F) T₂]
    (φ : T₁ →ₐ[SplitField F] T₂)
    (x : WithConv (TauCeti.Algebra.WeilRestriction ℚ F G.obj →ₐ[ℚ] T₁))
    (τ : F →ₐ[ℚ] SplitField F) :
    weilRestrictionSplitPointsMulEquiv F G T₂
        (toConv ((φ.restrictScalars ℚ).comp x.ofConv)) τ =
      toConv (φ.comp (weilRestrictionSplitPointsMulEquiv F G T₁ x τ).ofConv) := by
  let _ : Algebra F (SplitField F) := τ.toAlgebra
  let _ : Algebra F T₂ := RingHom.toAlgebra ((algebraMap (SplitField F) T₂).comp τ.toRingHom)
  let _ : IsScalarTower F (SplitField F) T₂ := IsScalarTower.of_algebraMap_eq' rfl
  apply WithConv.ofConv_injective
  apply Algebra.TensorProduct.ext'
  intro ω h
  have hL := weilRestrictionSplitPointsMulEquiv_apply_tmul F G
    (toConv ((φ.restrictScalars ℚ).comp x.ofConv)) τ ω h
  have hR := weilRestrictionSplitPointsMulEquiv_apply_tmul F G x τ ω h
  dsimp only at hL hR
  change (weilRestrictionSplitPointsMulEquiv F G T₂
      (toConv ((φ.restrictScalars ℚ).comp x.ofConv)) τ).ofConv (ω ⊗ₜ[F] h) =
    φ ((weilRestrictionSplitPointsMulEquiv F G T₁ x τ).ofConv (ω ⊗ₜ[F] h))
  rw [hL, hR, map_mul, AlgHom.commutes, ofConv_toConv,
    TauCeti.Algebra.WeilRestriction.homEquiv_comp]
  congr 1
  have hsplit : ∀ z : F ⊗[ℚ] T₁,
      splitTensorLeftEquiv F T₂ (Algebra.TensorProduct.lTensor (S := F) F
        (φ.restrictScalars ℚ) z) τ = φ (splitTensorLeftEquiv F T₁ z τ) := by
    intro z
    induction z with
    | tmul b t =>
      simp [Algebra.TensorProduct.lTensor, map_mul, AlgHom.commutes]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]
  exact hsplit _

private noncomputable def weilRestrictionToFinTensorProdPointsEquiv
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    {d : ℕ} (eι : Fin (d + 1) ≃ (F →ₐ[ℚ] SplitField F))
    (T : CommAlgCat.{u} (SplitField F)) :
    WithConv (TauCeti.CommHopfAlgCat.baseChange (K := SplitField F)
      (CommHopfAlgCat.of ℚ (TauCeti.Algebra.WeilRestriction ℚ F G.obj)) →ₐ[SplitField F] T) ≃*
      WithConv ((finTensorProd fun i ↦ baseChangeAt F G (eι i)).obj →ₐ[SplitField F] T) :=
  let Ω := SplitField F
  let _ : Algebra ℚ T := Algebra.compHom T (algebraMap ℚ Ω)
  let _ : IsScalarTower ℚ Ω T := IsScalarTower.of_algebraMap_eq' rfl
  ((TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := Ω)
      (A := TauCeti.Algebra.WeilRestriction ℚ F G.obj) (R := T)).symm.trans
    (weilRestrictionSplitPointsMulEquiv F G T)).trans
    ((piCongrLeftMulEquiv (fun τ ↦ WithConv ((baseChangeAt F G τ).obj →ₐ[Ω] T)) eι).symm.trans
      (finTensorProdPointsMulEquiv (fun i ↦ baseChangeAt F G (eι i))).symm)

private theorem weilRestrictionToFinTensorProdPointsEquiv_natural
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    {d : ℕ} (eι : Fin (d + 1) ≃ (F →ₐ[ℚ] SplitField F))
    {T₁ T₂ : CommAlgCat.{u} (SplitField F)} (φ : T₁ ⟶ T₂)
    (x : WithConv (TauCeti.CommHopfAlgCat.baseChange (K := SplitField F)
      (CommHopfAlgCat.of ℚ (TauCeti.Algebra.WeilRestriction ℚ F G.obj)) →ₐ[SplitField F] T₁)) :
    weilRestrictionToFinTensorProdPointsEquiv F G eι T₂ (toConv (φ.hom.comp x.ofConv)) =
      toConv (φ.hom.comp (weilRestrictionToFinTensorProdPointsEquiv F G eι T₁ x).ofConv) := by
  let Ω := SplitField F
  let _ : Algebra ℚ T₁ := Algebra.compHom T₁ (algebraMap ℚ Ω)
  let _ : IsScalarTower ℚ Ω T₁ := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra ℚ T₂ := Algebra.compHom T₂ (algebraMap ℚ Ω)
  let _ : IsScalarTower ℚ Ω T₂ := IsScalarTower.of_algebraMap_eq' rfl
  apply (finTensorProdPointsMulEquiv (fun i ↦ baseChangeAt F G (eι i))).injective
  funext i
  rw [finTensorProdPointsMulEquiv_natural φ.hom]
  simp only [weilRestrictionToFinTensorProdPointsEquiv, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, piCongrLeftMulEquiv_symm_apply]
  have hbc : ((TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := Ω)
        (A := TauCeti.Algebra.WeilRestriction ℚ F G.obj) (R := T₂)).symm
        (toConv (φ.hom.comp x.ofConv))) =
      toConv ((φ.hom.restrictScalars ℚ).comp
        ((TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := Ω)
          (A := TauCeti.Algebra.WeilRestriction ℚ F G.obj) (R := T₁)).symm x).ofConv) := by
    apply WithConv.ofConv_injective; ext w; rfl
  rw [hbc, weilRestrictionSplitPointsMulEquiv_natural F G φ.hom]

private lemma pointsFunctor_map_eq_comp {Ω : Type u} [Field Ω]
    {H : CommHopfAlgCat.{u} Ω} {T₁ T₂ : CommAlgCat.{u} Ω}
    (φ : T₁ ⟶ T₂) (x : WithConv (H →ₐ[Ω] T₁)) :
    ((TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := H)).map φ :
        WithConv (H →ₐ[Ω] T₁) → WithConv (H →ₐ[Ω] T₂)) x =
      toConv (φ.hom.comp x.ofConv) :=
  WithConv.ofConv_injective <| AlgHom.ext fun h ↦
    TauCeti.HopfAlgebra.pointsFunctor_map_apply_apply (H := H) φ x h

private noncomputable def baseChangeWeilRestrictionIsoFinTensorProd
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    {d : ℕ} (eι : Fin (d + 1) ≃ (F →ₐ[ℚ] SplitField F)) :
    TauCeti.CommHopfAlgCat.baseChange (K := SplitField F)
      (CommHopfAlgCat.of ℚ (TauCeti.Algebra.WeilRestriction ℚ F G.obj)) ≅
      (finTensorProd fun i ↦ baseChangeAt F G (eι i)).obj := by
  let Ω := SplitField F
  let W_Q : CommHopfAlgCat.{u} ℚ :=
    CommHopfAlgCat.of ℚ (TauCeti.Algebra.WeilRestriction ℚ F G.obj)
  let W_Ω : CommHopfAlgCat.{u} Ω := TauCeti.CommHopfAlgCat.baseChange (K := Ω) W_Q
  let P_Ω : CommHopfAlgCat.{u} Ω := (finTensorProd fun i ↦ baseChangeAt F G (eι i)).obj
  let eqObj := weilRestrictionToFinTensorProdPointsEquiv F G eι
  let α : TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := W_Ω) ⟶
      TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := P_Ω) :=
    { app := fun T ↦ GrpCat.ofHom (eqObj T).toMonoidHom
      naturality := fun T₁ T₂ φ ↦ by
        ext x
        change eqObj T₂ ((TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := W_Ω)).map φ x) =
          (TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := P_Ω)).map φ (eqObj T₁ x)
        rw [pointsFunctor_map_eq_comp (H := W_Ω) φ x,
          pointsFunctor_map_eq_comp (H := P_Ω) φ (eqObj T₁ x)]
        exact weilRestrictionToFinTensorProdPointsEquiv_natural F G eι φ x }
  let β : TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := P_Ω) ⟶
      TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := W_Ω) :=
    { app := fun T ↦ GrpCat.ofHom (eqObj T).symm.toMonoidHom
      naturality := fun T₁ T₂ φ ↦ by
        ext y
        let y' : WithConv (P_Ω →ₐ[Ω] T₁) := y
        change (eqObj T₂).symm ((TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := P_Ω)).map φ y') =
          (TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := W_Ω)).map φ ((eqObj T₁).symm y')
        rw [pointsFunctor_map_eq_comp (H := P_Ω) φ y',
          pointsFunctor_map_eq_comp (H := W_Ω) φ ((eqObj T₁).symm y')]
        apply (eqObj T₂).injective
        rw [(eqObj T₂).apply_symm_apply,
          weilRestrictionToFinTensorProdPointsEquiv_natural F G eι φ,
          (eqObj T₁).apply_symm_apply y'] }
  have hαβ : α ≫ β = 𝟙 _ := by
    ext T x; exact (eqObj T).symm_apply_apply x
  have hβα : β ≫ α = 𝟙 _ := by
    ext T y; exact (eqObj T).apply_symm_apply y
  exact
    { hom := TauCeti.CommHopfAlgCat.homOfPointsMap β
      inv := TauCeti.CommHopfAlgCat.homOfPointsMap α
      hom_inv_id := by
        rw [← TauCeti.CommHopfAlgCat.homOfPointsMap_comp, hαβ,
          TauCeti.CommHopfAlgCat.homOfPointsMap_id]
      inv_hom_id := by
        rw [← TauCeti.CommHopfAlgCat.homOfPointsMap_comp, hβα,
          TauCeti.CommHopfAlgCat.homOfPointsMap_id] }

private theorem baseChangeWeilRestrictionIsoFinTensorProd_hom_apply_tmul
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    {d : ℕ} (eι : Fin (d + 1) ≃ (F →ₐ[ℚ] SplitField F))
    (T : CommAlgCat.{u} (SplitField F))
    (y : WithConv ((finTensorProd fun i ↦ baseChangeAt F G (eι i)).obj →ₐ[SplitField F] T))
    (w : TauCeti.Algebra.WeilRestriction ℚ F G.obj) :
    y.ofConv ((baseChangeWeilRestrictionIsoFinTensorProd F G eι).hom.hom
        ((1 : SplitField F) ⊗ₜ[ℚ] w)) =
      ((weilRestrictionToFinTensorProdPointsEquiv F G eι T).symm y).ofConv
        ((1 : SplitField F) ⊗ₜ[ℚ] w) := by
  let Ω := SplitField F
  let W_Q : CommHopfAlgCat.{u} ℚ :=
    CommHopfAlgCat.of ℚ (TauCeti.Algebra.WeilRestriction ℚ F G.obj)
  let W_Ω : CommHopfAlgCat.{u} Ω := TauCeti.CommHopfAlgCat.baseChange (K := Ω) W_Q
  let P_Ω : CommHopfAlgCat.{u} Ω := (finTensorProd fun i ↦ baseChangeAt F G (eι i)).obj
  let eqObj := weilRestrictionToFinTensorProdPointsEquiv F G eι
  let β : TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := P_Ω) ⟶
      TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := W_Ω) :=
    { app := fun T ↦ GrpCat.ofHom (eqObj T).symm.toMonoidHom
      naturality := fun T₁ T₂ φ ↦ by
        ext z
        let z' : WithConv (P_Ω →ₐ[Ω] T₁) := z
        change (eqObj T₂).symm ((TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := P_Ω)).map φ z') =
          (TauCeti.HopfAlgebra.pointsFunctor (R := Ω) (H := W_Ω)).map φ ((eqObj T₁).symm z')
        rw [pointsFunctor_map_eq_comp (H := P_Ω) φ z',
          pointsFunctor_map_eq_comp (H := W_Ω) φ ((eqObj T₁).symm z')]
        apply (eqObj T₂).injective
        rw [(eqObj T₂).apply_symm_apply,
          weilRestrictionToFinTensorProdPointsEquiv_natural F G eι φ,
          (eqObj T₁).apply_symm_apply z'] }
  have hmp : (CommHopfAlgCat.Hom.mapPointsFunctor
      (baseChangeWeilRestrictionIsoFinTensorProd F G eι).hom) = β :=
    TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap β
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply
    (baseChangeWeilRestrictionIsoFinTensorProd F G eι).hom T y ((1 : Ω) ⊗ₜ[ℚ] w), hmp]
  rfl

/-- Every connected reductive $F$-group $G$ over a number field $F$ has Weil restriction
$\mathrm{Res}_{F/\mathbb{Q}} G$ isomorphic over $\mathbb{Q}$ to a closed connected reductive
subgroup of $\mathrm{GL}_{n, \mathbb{Q}}$. -/
theorem exists_generalLinearQuotient_reductive_weilRestriction
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (hRed : TauCeti.reductiveCommHopfAlgProperty F G) :
    ∃ (n : ℕ)
      (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)),
      Nonempty ((HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ]
        TauCeti.Algebra.WeilRestriction ℚ F G.obj) ∧
      TauCeti.reductiveCommHopfAlgProperty ℚ (HopfAlgebra.generalLinearQuotient ℚ n I) := by
  classical
  let W := TauCeti.Algebra.WeilRestriction ℚ F G.obj
  have : Algebra.FiniteType ℚ W := inferInstance
  obtain ⟨M, n, b, hb_surj⟩ :=
    TauCeti.Comodule.exists_coordinateBialgHom_surjective (k := ℚ) (H := W)
  let f : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n →ₐc[ℚ] W :=
    TauCeti.Comodule.coordinateBialgHom (H := W) b
  let I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) :=
    TauCeti.HopfIdeal.kerOfSurjective f hb_surj
  let H_Q := HopfAlgebra.generalLinearQuotient ℚ n I
  let eW : H_Q.obj ≃ₐc[ℚ] W := TauCeti.HopfIdeal.kerLiftBialgEquiv f hb_surj
  refine ⟨n, I, ⟨eW⟩, ?_⟩
  let Ω := SplitField F
  have hpos : 0 < Fintype.card (F →ₐ[ℚ] Ω) :=
    Fintype.card_pos_iff.mpr ⟨canonicalEmb F⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let eι : Fin (d + 1) ≃ (F →ₐ[ℚ] Ω) := (Fintype.equivFinOfCardEq hd).symm
  let P := finTensorProd fun i ↦ baseChangeAt F G (eι i)
  have hRedP : TauCeti.reductiveCommHopfAlgProperty Ω P :=
    reductive_finTensorProd _ fun i ↦ reductive_baseChangeAt F G hRed (eι i)
  let eBase : TauCeti.CommHopfAlgCat.baseChange (K := Ω) H_Q.obj ≅
      TauCeti.CommHopfAlgCat.baseChange (K := Ω) (CommHopfAlgCat.of ℚ W) :=
    { hom := CommHopfAlgCat.ofHom
        (Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) eW.toBialgHom)
      inv := CommHopfAlgCat.ofHom
        (Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) eW.symm.toBialgHom)
      hom_inv_id := by
        apply CommHopfAlgCat.hom_ext
        apply BialgHom.coe_toAlgHom_injective
        apply Algebra.TensorProduct.ext'
        intro ω x
        simp
      inv_hom_id := by
        apply CommHopfAlgCat.hom_ext
        apply BialgHom.coe_toAlgHom_injective
        apply Algebra.TensorProduct.ext'
        intro ω x
        simp }
  let eIso : TauCeti.CommHopfAlgCat.baseChange (K := Ω) H_Q.obj ≅ P.obj :=
    eBase ≪≫ baseChangeWeilRestrictionIsoFinTensorProd F G eι
  have hConnΩ : TauCeti.geometricallyConnectedCommHopfAlgProperty Ω
      (TauCeti.CommHopfAlgCat.baseChange (K := Ω) H_Q.obj) :=
    (TauCeti.geometricallyConnectedCommHopfAlgProperty Ω).prop_of_iso eIso.symm
      hRedP.geometricallyConnected
  have hLRΩ : TauCeti.linearlyReductiveCommHopfAlgProperty Ω
      (TauCeti.CommHopfAlgCat.baseChange (K := Ω) H_Q.obj) :=
    (TauCeti.linearlyReductiveCommHopfAlgProperty Ω).prop_of_iso eIso.symm
      hRedP.linearlyReductive
  have hConnQ : TauCeti.geometricallyConnectedCommHopfAlgProperty ℚ H_Q.obj :=
    TauCeti.geometricallyConnectedCommHopfAlgProperty.of_baseChange ℚ Ω H_Q.obj hConnΩ
  have hLRQ : TauCeti.linearlyReductiveCommHopfAlgProperty ℚ H_Q.obj :=
    TauCeti.linearlyReductiveCommHopfAlgProperty.of_baseChange Ω hLRΩ
  exact (TauCeti.reductiveCommHopfAlgProperty_iff_linearlyReductive H_Q hConnQ).mpr hLRQ

/-- **Anisotropy under Weil restriction.** For a commutative Hopf $F$-algebra $H$, the Weil
restriction $\mathrm{Res}_{F/\mathbb{Q}} \mathrm{Spec} H$ is $\mathbb{Q}$-anisotropic iff
$\mathrm{Spec} H$ is $F$-anisotropic. -/
theorem isRationalAnisotropic_weilRestriction_iff
    (H : Type u) [CommRing H] [HopfAlgebra F H] :
    HopfAlgebra.IsRationalAnisotropic (TauCeti.Algebra.WeilRestriction ℚ F H) ↔
      HopfAlgebra.IsAnisotropicGroup F H := by
  rw [HopfAlgebra.isRationalAnisotropic_iff_subsingleton, HopfAlgebra.isAnisotropicGroup_iff]
  let W := TauCeti.Algebra.WeilRestriction ℚ F H
  let eL : (F ⊗[ℚ] LaurentPolynomial ℚ) ≃ₐc[F] LaurentPolynomial F :=
    AddMonoidAlgebra.scalarTensorBialgEquiv ℚ F (G := ℤ)
  let eT := TauCeti.Bialgebra.TensorProduct.baseChangeTensorBialgEquiv ℚ F
    (LaurentPolynomial ℚ) (LaurentPolynomial ℚ)
  have heT_comul : ∀ z : F ⊗[ℚ] LaurentPolynomial ℚ,
      eT (Algebra.TensorProduct.lTensor (S := F) F
        (Bialgebra.comulAlgHom ℚ (LaurentPolynomial ℚ)) z) =
        Coalgebra.comul (R := F) z := by
    intro z
    induction z with
    | tmul b p =>
      simp only [Algebra.TensorProduct.lTensor, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Bialgebra.comulAlgHom_apply, TensorProduct.comul_tmul]
      change eT (b ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) p) = _
      induction Coalgebra.comul (R := ℚ) p with
      | tmul p₁ p₂ =>
        rw [TauCeti.Bialgebra.TensorProduct.baseChangeTensorBialgEquiv_tmul,
          show Coalgebra.comul (R := F) b = 1 ⊗ₜ[F] b from rfl,
          TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
        have h1 : (b ⊗ₜ[ℚ] p₁) = b • ((1 : F) ⊗ₜ[ℚ] p₁) := by
          simp [TensorProduct.smul_tmul']
        have h2 : (b ⊗ₜ[ℚ] p₂) = b • ((1 : F) ⊗ₜ[ℚ] p₂) := by
          simp [TensorProduct.smul_tmul']
        rw [h1, h2, TensorProduct.smul_tmul]
      | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have heT_lift : ∀ (g : H →ₐ[F] F ⊗[ℚ] LaurentPolynomial ℚ) (x : H),
      eT (Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.lTensor (S := F) F
          Algebra.TensorProduct.includeLeft).comp g)
        ((Algebra.TensorProduct.lTensor (S := F) F
          Algebra.TensorProduct.includeRight).comp g)
        (fun _ _ ↦ Commute.all _ _) (Coalgebra.comul (R := F) x)) =
        (Algebra.TensorProduct.map g g) (Coalgebra.comul (R := F) x) := by
    intro g x
    induction Coalgebra.comul (R := F) x with
    | tmul x₁ x₂ =>
      simp only [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
        Algebra.TensorProduct.map_tmul, map_mul]
      have hA : ∀ z : F ⊗[ℚ] LaurentPolynomial ℚ,
          eT (Algebra.TensorProduct.lTensor (S := F) F
            Algebra.TensorProduct.includeLeft z) = z ⊗ₜ[F] 1 := by
        intro z
        induction z with
        | tmul b p =>
          simp only [Algebra.TensorProduct.lTensor, Algebra.TensorProduct.map_tmul,
            AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply]
          rw [TauCeti.Bialgebra.TensorProduct.baseChangeTensorBialgEquiv_tmul,
            Algebra.TensorProduct.one_def]
        | add z₁ z₂ h₁ h₂ => simp [map_add, TensorProduct.add_tmul, h₁, h₂]
      have hB : ∀ z : F ⊗[ℚ] LaurentPolynomial ℚ,
          eT (Algebra.TensorProduct.lTensor (S := F) F
            Algebra.TensorProduct.includeRight z) = 1 ⊗ₜ[F] z := by
        intro z
        induction z with
        | tmul b p =>
          simp only [Algebra.TensorProduct.lTensor, Algebra.TensorProduct.map_tmul,
            AlgHom.id_apply, Algebra.TensorProduct.includeRight_apply]
          rw [TauCeti.Bialgebra.TensorProduct.baseChangeTensorBialgEquiv_tmul]
          have h1 : (b ⊗ₜ[ℚ] (1 : LaurentPolynomial ℚ)) =
              b • ((1 : F) ⊗ₜ[ℚ] (1 : LaurentPolynomial ℚ)) := by
            simp [TensorProduct.smul_tmul']
          rw [h1, TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
            Algebra.TensorProduct.one_def]
        | add z₁ z₂ h₁ h₂ => simp [map_add, TensorProduct.tmul_add, h₁, h₂]
      rw [hA, hB, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add u v hu hv => simp [map_add, hu, hv]
  have hrid_counit : ∀ z : F ⊗[ℚ] LaurentPolynomial ℚ,
      Algebra.TensorProduct.rid ℚ F F
        (Algebra.TensorProduct.lTensor (S := F) F
          (Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ)) z) =
        Coalgebra.counit (R := F) z := by
    intro z
    induction z with
    | tmul b p =>
      simp [Algebra.TensorProduct.lTensor, Algebra.smul_def, mul_comm]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hToBialg : ∀ φ : W →ₐc[ℚ] LaurentPolynomial ℚ,
      ∃ ψ : H →ₐc[F] LaurentPolynomial F,
        ψ.toAlgHom = eL.toAlgEquiv.toAlgHom.comp
          (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _ φ.toAlgHom) := by
    intro φ
    let g : H →ₐ[F] F ⊗[ℚ] LaurentPolynomial ℚ :=
      TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _ φ.toAlgHom
    let gB : H →ₐc[F] F ⊗[ℚ] LaurentPolynomial ℚ :=
      BialgHom.ofAlgHom g
        (by
          have hcou := congrArg (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H ℚ)
            (show (Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ)).comp φ.toAlgHom =
                TauCeti.Algebra.WeilRestriction.counit ℚ F H from
              AlgHom.ext fun w ↦ by
                change Coalgebra.counit (R := ℚ) (φ w) = Coalgebra.counit (R := ℚ) w
                exact CoalgHomClass.counit_comp_apply φ w)
          rw [TauCeti.Algebra.WeilRestriction.homEquiv_comp,
            TauCeti.Algebra.WeilRestriction.homEquiv_counit] at hcou
          ext x
          have hx := congrArg (Algebra.TensorProduct.rid ℚ F F) (AlgHom.congr_fun hcou x)
          have hR : Algebra.TensorProduct.rid ℚ F F
              (((Algebra.ofId F (F ⊗[ℚ] ℚ)).comp (Bialgebra.counitAlgHom F H)) x) =
              Coalgebra.counit (R := F) x := by
            simp [Algebra.TensorProduct.algebraMap_apply]
          exact (hrid_counit (g x)).symm.trans (hx.trans hR))
        (by
          have hcom := congrArg (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _)
            (show (Bialgebra.comulAlgHom ℚ (LaurentPolynomial ℚ)).comp φ.toAlgHom =
                (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom).comp
                  (TauCeti.Algebra.WeilRestriction.comul ℚ F H) from
              AlgHom.ext fun w ↦ by
                change Coalgebra.comul (R := ℚ) (φ w) =
                  (TensorProduct.map φ.toLinearMap φ.toLinearMap) (Coalgebra.comul (R := ℚ) w)
                exact (CoalgHomClass.map_comp_comul_apply φ w).symm)
          rw [TauCeti.Algebra.WeilRestriction.homEquiv_comp,
            TauCeti.Algebra.WeilRestriction.homEquiv_comp_comul] at hcom
          have h1 : TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _
              ((Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom).comp
                Algebra.TensorProduct.includeLeft) =
              (Algebra.TensorProduct.lTensor (S := F) F
                Algebra.TensorProduct.includeLeft).comp g := by
            rw [Algebra.TensorProduct.map_comp_includeLeft,
              TauCeti.Algebra.WeilRestriction.homEquiv_comp]
          have h2 : TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _
              ((Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom).comp
                Algebra.TensorProduct.includeRight) =
              (Algebra.TensorProduct.lTensor (S := F) F
                Algebra.TensorProduct.includeRight).comp g := by
            rw [Algebra.TensorProduct.map_comp_includeRight,
              TauCeti.Algebra.WeilRestriction.homEquiv_comp]
          rw [h1, h2] at hcom
          ext x
          have hx := AlgHom.congr_fun hcom x
          rw [AlgHom.comp_apply, AlgHom.convMul_apply] at hx
          have hxe := congrArg eT hx
          exact (heT_lift g x).symm.trans (hxe.symm.trans (heT_comul (g x))))
    exact ⟨eL.toBialgHom.comp gB, rfl⟩
  have hFromBialg : ∀ ψ : H →ₐc[F] LaurentPolynomial F,
      ∃ φ : W →ₐc[ℚ] LaurentPolynomial ℚ,
        φ.toAlgHom = (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _).symm
          (eL.symm.toAlgEquiv.toAlgHom.comp ψ.toAlgHom) := by
    intro ψ
    let g : H →ₐc[F] F ⊗[ℚ] LaurentPolynomial ℚ := eL.symm.toBialgHom.comp ψ
    let φA : W →ₐ[ℚ] LaurentPolynomial ℚ :=
      (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _).symm g.toAlgHom
    refine ⟨BialgHom.ofAlgHom φA ?_ ?_, rfl⟩
    · apply (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H ℚ).injective
      rw [TauCeti.Algebra.WeilRestriction.homEquiv_comp,
        TauCeti.Algebra.WeilRestriction.counitAlgHom_eq,
        TauCeti.Algebra.WeilRestriction.homEquiv_counit]
      simp only [φA, Equiv.apply_symm_apply]
      ext x
      apply (Algebra.TensorProduct.rid ℚ F F).injective
      have hR : Algebra.TensorProduct.rid ℚ F F
          (((Algebra.ofId F (F ⊗[ℚ] ℚ)).comp (Bialgebra.counitAlgHom F H)) x) =
          Coalgebra.counit (R := F) x := by
        simp [Algebra.TensorProduct.algebraMap_apply]
      change Algebra.TensorProduct.rid ℚ F F
          (Algebra.TensorProduct.lTensor (S := F) F
            (Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ)) (g x)) =
        Algebra.TensorProduct.rid ℚ F F
          (((Algebra.ofId F (F ⊗[ℚ] ℚ)).comp (Bialgebra.counitAlgHom F H)) x)
      rw [hrid_counit, hR]
      exact CoalgHomClass.counit_comp_apply g x
    · symm
      apply (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _).injective
      rw [TauCeti.Algebra.WeilRestriction.homEquiv_comp,
        TauCeti.Algebra.WeilRestriction.comulAlgHom_eq,
        TauCeti.Algebra.WeilRestriction.homEquiv_comp_comul,
        Algebra.TensorProduct.map_comp_includeLeft,
        Algebra.TensorProduct.map_comp_includeRight,
        TauCeti.Algebra.WeilRestriction.homEquiv_comp,
        TauCeti.Algebra.WeilRestriction.homEquiv_comp]
      simp only [φA, Equiv.apply_symm_apply]
      ext x
      apply eT.injective
      change eT (Algebra.TensorProduct.lTensor (S := F) F
          (Bialgebra.comulAlgHom ℚ (LaurentPolynomial ℚ)) (g x)) =
        eT ((toConv ((Algebra.TensorProduct.lTensor (S := F) F
            Algebra.TensorProduct.includeLeft).comp g.toAlgHom) *
          toConv ((Algebra.TensorProduct.lTensor (S := F) F
            Algebra.TensorProduct.includeRight).comp g.toAlgHom)).ofConv x)
      rw [AlgHom.convMul_apply, heT_comul, heT_lift]
      exact (CoalgHomClass.map_comp_comul_apply g x).symm
  refine ⟨fun hsub ↦ ⟨fun ψ₁ ψ₂ ↦ ?_⟩, fun hsub ↦ ⟨fun φ₁ φ₂ ↦ ?_⟩⟩
  · obtain ⟨φ₁, hφ₁⟩ := hFromBialg ψ₁
    obtain ⟨φ₂, hφ₂⟩ := hFromBialg ψ₂
    have hEq := Subsingleton.elim φ₁ φ₂
    have hAlg : eL.symm.toAlgEquiv.toAlgHom.comp ψ₁.toAlgHom =
        eL.symm.toAlgEquiv.toAlgHom.comp ψ₂.toAlgHom :=
      (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _).symm.injective
        (hφ₁.symm.trans ((congrArg BialgHom.toAlgHom hEq).trans hφ₂))
    exact BialgHom.coe_toAlgHom_injective (AlgHom.ext fun x ↦
      eL.symm.injective (AlgHom.congr_fun hAlg x))
  · obtain ⟨ψ₁, hψ₁⟩ := hToBialg φ₁
    obtain ⟨ψ₂, hψ₂⟩ := hToBialg φ₂
    have hEq := Subsingleton.elim ψ₁ ψ₂
    have hAlg : TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _ φ₁.toAlgHom =
        TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _ φ₂.toAlgHom :=
      AlgHom.ext fun x ↦ eL.injective (AlgHom.congr_fun
        (hψ₁.symm.trans ((congrArg BialgHom.toAlgHom hEq).trans hψ₂)) x)
    exact BialgHom.coe_toAlgHom_injective
      ((TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H _).injective hAlg)

private theorem norm_splitTensorRightEquiv
    {T : Type u} [CommRing T] [Algebra (SplitField F) T]
    [Algebra ℚ T] [IsScalarTower ℚ (SplitField F) T]
    (u : (F ⊗[ℚ] T)ˣ) :
    (TauCeti.NormTorus.norm ℚ F T u : T) =
      ∏ τ : F →ₐ[ℚ] SplitField F,
        splitTensorLeftEquiv F T (u : F ⊗[ℚ] T) τ := by
  classical
  let ι := F →ₐ[ℚ] SplitField F
  rw [TauCeti.NormTorus.coe_norm,
    ← Algebra.norm_eq_of_algEquiv (splitTensorRightEquiv F T)]
  let f : ι → T := splitTensorRightEquiv F T (Algebra.TensorProduct.comm ℚ F T u)
  change Algebra.norm T f = ∏ τ : ι, f τ
  have hmat : LinearMap.toMatrix' (Algebra.lmul T (ι → T) f) = Matrix.diagonal f := by
    ext i j
    simp [LinearMap.toMatrix'_apply, Matrix.diagonal_apply, Pi.single_apply, mul_ite]
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal]

private theorem finTensorProdPointsMulEquiv_proj {Ω : Type u} [Field Ω] :
    ∀ {d : ℕ} (f : Fin (d + 1) → TauCeti.FiniteTypeCommHopfAlgCat.{u, u} Ω)
      (i j : Fin (d + 1)),
      finTensorProdPointsMulEquiv f (toConv (finTensorProdProj f i).toAlgHom) j =
        if hj : j = i then hj.symm ▸ toConv (AlgHom.id Ω (f i).obj) else 1
  | 0, _, i, j => by
      have hj : j = 0 := Fin.eq_zero j
      have hi : i = 0 := Fin.eq_zero i
      subst hj; subst hi; rfl
  | _ + 1, f, i, j => by
      let H₁ := (f 0).obj
      let H₂ := (finTensorProd fun k ↦ f k.succ).obj
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · change (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := H₁) (H₂ := H₂)
              (A := H₁) (toConv (TauCeti.Bialgebra.TensorProduct.projectLeft (R := Ω) (H₁ := H₁)
                (H₂ := H₂)).toAlgHom)).1 = toConv (AlgHom.id Ω H₁)
          rw [TauCeti.AffineGroup.Product.pointsMulEquiv_apply]
          apply WithConv.ofConv_injective; ext x; simp [BialgHom.mapDomain_apply]
        · change finTensorProdPointsMulEquiv (fun k ↦ f k.succ)
              (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := H₁) (H₂ := H₂) (A := H₁)
                (toConv (TauCeti.Bialgebra.TensorProduct.projectLeft (R := Ω) (H₁ := H₁)
                  (H₂ := H₂)).toAlgHom)).2 j' =
              if hj : j'.succ = 0 then _ else 1
          rw [TauCeti.AffineGroup.Product.pointsMulEquiv_apply,
            dite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero j'))]
          have hcomp : ((TauCeti.Bialgebra.TensorProduct.includeRight (R := Ω)
              (H₁ := H₁) (H₂ := H₂)).mapDomain
              (toConv (TauCeti.Bialgebra.TensorProduct.projectLeft (R := Ω)
                (H₁ := H₁) (H₂ := H₂)).toAlgHom)) = 1 := by
            apply WithConv.ofConv_injective; ext x
            simp [BialgHom.mapDomain_apply, AlgHom.convOne_def, Algebra.algebraMap_eq_smul_one]
          rw [hcomp, map_one]; rfl
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · change (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := H₁) (H₂ := H₂)
              (A := (f i'.succ).obj)
              (toConv ((finTensorProdProj (fun k ↦ f k.succ) i').comp
                (TauCeti.Bialgebra.TensorProduct.projectRight (R := Ω) (H₁ := H₁)
                  (H₂ := H₂))).toAlgHom)).1 =
              if hj : (0 : Fin (_ + 1 + 1)) = i'.succ then _ else 1
          rw [TauCeti.AffineGroup.Product.pointsMulEquiv_apply,
            dite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero i').symm)]
          apply WithConv.ofConv_injective; ext x
          simp [BialgHom.mapDomain_apply, AlgHom.convOne_def, Algebra.algebraMap_eq_smul_one]
        · change finTensorProdPointsMulEquiv (fun k ↦ f k.succ)
              (TauCeti.AffineGroup.Product.pointsMulEquiv (R := Ω) (H₁ := H₁) (H₂ := H₂)
                (A := (f i'.succ).obj)
                (toConv ((finTensorProdProj (fun k ↦ f k.succ) i').comp
                  (TauCeti.Bialgebra.TensorProduct.projectRight (R := Ω) (H₁ := H₁)
                    (H₂ := H₂))).toAlgHom)).2 j' =
              if hj : j'.succ = i'.succ then _ else 1
          rw [TauCeti.AffineGroup.Product.pointsMulEquiv_apply]
          have hcomp : ((TauCeti.Bialgebra.TensorProduct.includeRight (R := Ω)
              (H₁ := H₁) (H₂ := H₂)).mapDomain
              (toConv ((finTensorProdProj (fun k ↦ f k.succ) i').comp
                (TauCeti.Bialgebra.TensorProduct.projectRight (R := Ω)
                  (H₁ := H₁) (H₂ := H₂))).toAlgHom)) =
              toConv (finTensorProdProj (fun k ↦ f k.succ) i').toAlgHom := by
            apply WithConv.ofConv_injective; ext x; simp [BialgHom.mapDomain_apply]
          rw [hcomp, finTensorProdPointsMulEquiv_proj (fun k ↦ f k.succ) i' j']
          by_cases hij : j' = i'
          · subst hij; simp
          · simp [hij]

omit [NumberField F] in
private def LiftDst : Type u := SplitField F
omit [NumberField F] in
private noncomputable instance : Field (LiftDst F) :=
  inferInstanceAs (Field (SplitField F))
omit [NumberField F] in
private instance : IsAlgClosed (LiftDst F) :=
  inferInstanceAs (IsAlgClosed (SplitField F))

private noncomputable def extendEmbToAut (τ₀ τ : F →ₐ[ℚ] SplitField F) :
    SplitField F ≃ₐ[ℚ] SplitField F := by
  let _ : Algebra F (SplitField F) := τ₀.toAlgebra
  let _ : IsScalarTower ℚ F (SplitField F) :=
    IsScalarTower.of_algebraMap_eq' τ₀.comp_algebraMap.symm
  have _ : Algebra.IsAlgebraic F (SplitField F) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (L := F) (A := SplitField F)
  let _ : Algebra F (LiftDst F) := τ.toAlgebra
  let φF : SplitField F →ₐ[F] LiftDst F := IsAlgClosed.lift
  let φQ : SplitField F →ₐ[ℚ] SplitField F :=
    { toRingHom := φF.toRingHom
      commutes' := fun q ↦ by
        have hc : φF (τ₀ (algebraMap ℚ F q)) = τ (algebraMap ℚ F q) :=
          φF.commutes (algebraMap ℚ F q)
        rw [τ₀.commutes, τ.commutes] at hc
        exact hc }
  exact AlgEquiv.ofBijective φQ (Algebra.IsAlgebraic.algHom_bijective φQ)

private theorem extendEmbToAut_apply (τ₀ τ : F →ₐ[ℚ] SplitField F) (b : F) :
    extendEmbToAut F τ₀ τ (τ₀ b) = τ b := by
  let _ : Algebra F (SplitField F) := τ₀.toAlgebra
  let _ : IsScalarTower ℚ F (SplitField F) :=
    IsScalarTower.of_algebraMap_eq' τ₀.comp_algebraMap.symm
  have _ : Algebra.IsAlgebraic F (SplitField F) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (L := F) (A := SplitField F)
  let _ : Algebra F (LiftDst F) := τ.toAlgebra
  exact (IsAlgClosed.lift (R := F) (S := SplitField F) (M := LiftDst F)).commutes b

private noncomputable def baseChangeMapOfAut (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (τ₀ τ : F →ₐ[ℚ] SplitField F) (σ : SplitField F ≃ₐ[ℚ] SplitField F)
    (hσ : ∀ b : F, σ (τ₀ b) = τ b) :
    let _ : Algebra ℚ (baseChangeAt F G τ₀).obj :=
      Algebra.compHom (baseChangeAt F G τ₀).obj (algebraMap ℚ (SplitField F))
    let _ : Algebra ℚ (baseChangeAt F G τ).obj :=
      Algebra.compHom (baseChangeAt F G τ).obj (algebraMap ℚ (SplitField F))
    (baseChangeAt F G τ₀).obj →ₐ[ℚ] (baseChangeAt F G τ).obj := by
  let Ω := SplitField F
  let T₀ := (baseChangeAt F G τ₀).obj
  let Ti := (baseChangeAt F G τ).obj
  let _ : Algebra ℚ T₀ := Algebra.compHom T₀ (algebraMap ℚ Ω)
  let _ : Algebra ℚ Ti := Algebra.compHom Ti (algebraMap ℚ Ω)
  let fR : Ω →+* Ti := (algebraMap Ω Ti).comp σ.toRingHom
  let fB : G.obj →+* Ti :=
    let _ : Algebra F Ω := τ.toAlgebra
    (Algebra.TensorProduct.includeRight (R := F) (A := Ω) (B := G.obj)).toRingHom
  have hfB_comm : ∀ b : F, fB (algebraMap F G.obj b) = algebraMap Ω Ti (τ b) := fun b ↦ by
    let _ : Algebra F Ω := τ.toAlgebra
    change (1 : Ω) ⊗ₜ[F] algebraMap F G.obj b = τ b ⊗ₜ[F] (1 : G.obj)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
    change (τ b * 1) ⊗ₜ[F] (1 : G.obj) = τ b ⊗ₜ[F] (1 : G.obj)
    rw [mul_one]
  let _ : Algebra F Ω := τ₀.toAlgebra
  let _ : Algebra F Ti := RingHom.toAlgebra ((algebraMap Ω Ti).comp τ.toRingHom)
  let fF : (Ω ⊗[F] G.obj) →ₐ[F] Ti :=
    Algebra.TensorProduct.lift
      { toRingHom := fR
        commutes' := fun b ↦ by
          change algebraMap Ω Ti (σ (τ₀ b)) = algebraMap Ω Ti (τ b); rw [hσ b] }
      { toRingHom := fB
        commutes' := hfB_comm }
      fun _ _ ↦ Commute.all _ _
  exact
    { toRingHom := fF.toRingHom
      commutes' := fun q ↦ by
        change algebraMap Ω Ti (σ (algebraMap ℚ Ω q)) * fB 1 = algebraMap Ω Ti (algebraMap ℚ Ω q)
        rw [σ.commutes, map_one, mul_one] }

private theorem baseChangeMapOfAut_tmul (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (τ₀ τ : F →ₐ[ℚ] SplitField F) (σ : SplitField F ≃ₐ[ℚ] SplitField F)
    (hσ : ∀ b : F, σ (τ₀ b) = τ b) (ω : SplitField F) (g : G.obj) :
    let _ : Algebra F (SplitField F) := τ₀.toAlgebra
    let x : (baseChangeAt F G τ₀).obj := ω ⊗ₜ[F] g
    let _ : Algebra F (SplitField F) := τ.toAlgebra
    baseChangeMapOfAut F G τ₀ τ σ hσ x = (σ ω ⊗ₜ[F] g : (baseChangeAt F G τ).obj) := by
  let _ : Algebra F (SplitField F) := τ.toAlgebra
  change (σ ω ⊗ₜ[F] (1 : G.obj)) * ((1 : SplitField F) ⊗ₜ[F] g) = σ ω ⊗ₜ[F] g
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma baseChangeMapOfAut_comp_weilRestrictionSplit
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    [DecidableEq (F →ₐ[ℚ] SplitField F)]
    (τ₀ τ : F →ₐ[ℚ] SplitField F) (σ : SplitField F ≃ₐ[ℚ] SplitField F)
    (hσ : ∀ b : F, σ (τ₀ b) = τ b) :
    let Ω := SplitField F
    let T₀ := (baseChangeAt F G τ₀).obj
    let Ti := (baseChangeAt F G τ).obj
    let _ : Algebra ℚ T₀ := Algebra.compHom T₀ (algebraMap ℚ Ω)
    let _ : IsScalarTower ℚ Ω T₀ := IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra ℚ Ti := Algebra.compHom Ti (algebraMap ℚ Ω)
    let _ : IsScalarTower ℚ Ω Ti := IsScalarTower.of_algebraMap_eq' rfl
    let x₀ := (weilRestrictionSplitPointsMulEquiv F G T₀).symm fun τ' ↦
      if hτ' : τ' = τ₀ then hτ'.symm ▸ toConv (AlgHom.id Ω T₀) else 1
    let xi := (weilRestrictionSplitPointsMulEquiv F G Ti).symm fun τ' ↦
      if hτ' : τ' = τ then hτ'.symm ▸ toConv (AlgHom.id Ω Ti) else 1
    xi.ofConv = (baseChangeMapOfAut F G τ₀ τ σ hσ).comp x₀.ofConv := by
  let Ω := SplitField F; let T₀ := (baseChangeAt F G τ₀).obj; let Ti := (baseChangeAt F G τ).obj
  let _ : Algebra ℚ T₀ := Algebra.compHom T₀ (algebraMap ℚ Ω)
  let _ : IsScalarTower ℚ Ω T₀ := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra ℚ Ti := Algebra.compHom Ti (algebraMap ℚ Ω)
  let _ : IsScalarTower ℚ Ω Ti := IsScalarTower.of_algebraMap_eq' rfl
  let Sσ : T₀ →ₐ[ℚ] Ti := baseChangeMapOfAut F G τ₀ τ σ hσ
  have hSσ_tmul := baseChangeMapOfAut_tmul F G τ₀ τ σ hσ
  let g₀ : ∀ τ' : F →ₐ[ℚ] Ω, WithConv ((baseChangeAt F G τ').obj →ₐ[Ω] T₀) := fun τ' ↦
    if hτ' : τ' = τ₀ then hτ'.symm ▸ toConv (AlgHom.id Ω T₀) else 1
  let gi : ∀ τ' : F →ₐ[ℚ] Ω, WithConv ((baseChangeAt F G τ').obj →ₐ[Ω] Ti) := fun τ' ↦
    if hτ' : τ' = τ then hτ'.symm ▸ toConv (AlgHom.id Ω Ti) else 1
  let x₀ := (weilRestrictionSplitPointsMulEquiv F G T₀).symm g₀
  let xi := (weilRestrictionSplitPointsMulEquiv F G Ti).symm gi
  change xi.ofConv = Sσ.comp x₀.ofConv
  have eval_one : ∀ (τ₁ : F →ₐ[ℚ] Ω)
      (T₁ : CommHopfAlgCat.{u} Ω) [Algebra ℚ T₁] [IsScalarTower ℚ Ω T₁] (g : G.obj),
      let _ : Algebra F Ω := τ₁.toAlgebra
      ((1 : WithConv ((baseChangeAt F G τ₁).obj →ₐ[Ω] T₁)).ofConv) ((1 : Ω) ⊗ₜ[F] g) =
        algebraMap Ω T₁ (τ₁ (Coalgebra.counit (R := F) g)) := by
    intro τ₁ T₁ _ _ g; let _ : Algebra F Ω := τ₁.toAlgebra
    rw [AlgHom.convOne_def, ofConv_toConv]
    change algebraMap Ω T₁ (Coalgebra.counit (R := Ω) ((1 : Ω) ⊗ₜ[F] g)) = _
    rw [TensorProduct.counit_tmul, show Coalgebra.counit (R := Ω) (1 : Ω) = 1 from rfl,
      Algebra.smul_def, mul_one]; rfl
  apply (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F G.obj Ti).injective; ext g
  apply (splitTensorLeftEquiv F Ti).injective; funext τ'
  rw [TauCeti.Algebra.WeilRestriction.homEquiv_comp, AlgHom.comp_apply]
  have hcomm : ∀ z : F ⊗[ℚ] T₀,
      splitTensorLeftEquiv F Ti (Algebra.TensorProduct.lTensor (S := F) F Sσ z) τ' =
        Sσ (splitTensorLeftEquiv F T₀ z (σ.symm.toAlgHom.comp τ')) := by
    intro z
    induction z with
    | tmul b t =>
      have hmap : Algebra.TensorProduct.lTensor (S := F) F Sσ (b ⊗ₜ[ℚ] t) = b ⊗ₜ[ℚ] Sσ t := rfl
      rw [hmap, splitTensorLeftEquiv_tmul, splitTensorLeftEquiv_tmul, map_mul]; congr 1
      let _ : Algebra F Ω := τ₀.toAlgebra
      change algebraMap Ω Ti (τ' b) = Sσ ((σ.symm (τ' b) ⊗ₜ[F] (1 : G.obj) : T₀))
      rw [hSσ_tmul, σ.apply_symm_apply]; rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]
  rw [hcomm]
  have hxi_app := weilRestrictionSplitPointsMulEquiv_apply_tmul F G xi τ' 1 g
  rw [(weilRestrictionSplitPointsMulEquiv F G Ti).apply_symm_apply] at hxi_app
  have hx₀_app :=
    weilRestrictionSplitPointsMulEquiv_apply_tmul F G x₀ (σ.symm.toAlgHom.comp τ') 1 g
  rw [(weilRestrictionSplitPointsMulEquiv F G T₀).apply_symm_apply] at hx₀_app
  by_cases hτ' : τ' = τ
  · rcases hτ' with rfl
    have hcomp_τ₀ : σ.symm.toAlgHom.comp τ' = τ₀ := by
      ext b; apply σ.injective
      change σ (σ.symm (τ' b)) = σ (τ₀ b); rw [σ.apply_symm_apply, hσ b]
    have hL :
        let _ : Algebra F Ω := τ'.toAlgebra
        splitTensorLeftEquiv F Ti
          ((TauCeti.Algebra.WeilRestriction.homEquiv ℚ F G.obj Ti xi.ofConv) g) τ' =
          ((1 : Ω) ⊗ₜ[F] g : Ti) := by
      let _ : Algebra F Ω := τ'.toAlgebra; have h1 := hxi_app; rw [map_one, one_mul] at h1
      exact h1.symm.trans (by simp [gi]; rfl)
    have hR :
        let _ : Algebra F Ω := τ₀.toAlgebra
        splitTensorLeftEquiv F T₀
          ((TauCeti.Algebra.WeilRestriction.homEquiv ℚ F G.obj T₀ x₀.ofConv) g)
          (σ.symm.toAlgHom.comp τ') = ((1 : Ω) ⊗ₜ[F] g : T₀) := by
      rw [hcomp_τ₀]
      have h1 := weilRestrictionSplitPointsMulEquiv_apply_tmul F G x₀ τ₀ 1 g
      rw [(weilRestrictionSplitPointsMulEquiv F G T₀).apply_symm_apply] at h1
      let _ : Algebra F Ω := τ₀.toAlgebra; rw [map_one, one_mul] at h1
      exact h1.symm.trans (by simp [g₀]; rfl)
    rw [hR]; exact hL.trans (by rw [hSσ_tmul, map_one])
  · have hne : σ.symm.toAlgHom.comp τ' ≠ τ₀ := by
      intro heq; apply hτ'; ext b
      have hb := congrArg σ (AlgHom.congr_fun heq b)
      change σ (σ.symm (τ' b)) = σ (τ₀ b) at hb; rwa [σ.apply_symm_apply, hσ b] at hb
    have hL :
        splitTensorLeftEquiv F Ti
          ((TauCeti.Algebra.WeilRestriction.homEquiv ℚ F G.obj Ti xi.ofConv) g) τ' =
          algebraMap Ω Ti (τ' (Coalgebra.counit (R := F) g)) := by
      let _ : Algebra F Ω := τ'.toAlgebra; have h1 := hxi_app
      simp only [gi, dite_eq_right_iff.mpr (fun h ↦ absurd h hτ'), map_one, one_mul] at h1
      exact h1.symm.trans (eval_one τ' Ti g)
    have hR :
        splitTensorLeftEquiv F T₀
          ((TauCeti.Algebra.WeilRestriction.homEquiv ℚ F G.obj T₀ x₀.ofConv) g)
          (σ.symm.toAlgHom.comp τ') =
          algebraMap Ω T₀ (σ.symm (τ' (Coalgebra.counit (R := F) g))) := by
      let _ : Algebra F Ω := (σ.symm.toAlgHom.comp τ').toAlgebra; have h1 := hx₀_app
      simp only [g₀, dite_eq_right_iff.mpr (fun h ↦ absurd h hne), map_one, one_mul] at h1
      exact h1.symm.trans (eval_one (σ.symm.toAlgHom.comp τ') T₀ g)
    rw [hL, hR]; let _ : Algebra F Ω := τ₀.toAlgebra
    change algebraMap Ω Ti (τ' (Coalgebra.counit (R := F) g)) =
      Sσ ((σ.symm (τ' (Coalgebra.counit (R := F) g)) ⊗ₜ[F] (1 : G.obj) : T₀))
    rw [hSσ_tmul, σ.apply_symm_apply]; rfl

/-- **Character triviality under Weil restriction.** For a finite-type commutative Hopf $F$-algebra
$G$ over a number field $F$, $\mathrm{Res}_{F/\mathbb{Q}} G$ has no nontrivial $\mathbb{Q}$-rational
character iff $G$ has no nontrivial $F$-rational character. -/
theorem subsingleton_groupLike_weilRestriction_iff
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F) :
    Subsingleton (GroupLike ℚ (TauCeti.Algebra.WeilRestriction ℚ F G.obj)) ↔
      Subsingleton (GroupLike F G.obj) := by
  classical
  let Ω := SplitField F; let W := TauCeti.Algebra.WeilRestriction ℚ F G.obj
  let ι := F →ₐ[ℚ] Ω; let τ₀ : ι := canonicalEmb F
  let _ : Algebra F Ω := τ₀.toAlgebra; let T₀ := (baseChangeAt F G τ₀).obj
  let _ : Algebra ℚ T₀ := Algebra.compHom T₀ (algebraMap ℚ Ω)
  let _ : IsScalarTower ℚ Ω T₀ := IsScalarTower.of_algebraMap_eq' rfl
  let g₀ : ∀ τ : ι, WithConv ((baseChangeAt F G τ).obj →ₐ[Ω] T₀) := fun τ ↦
    if hτ : τ = τ₀ then hτ.symm ▸ toConv (AlgHom.id Ω T₀) else 1
  let x₀ : WithConv (W →ₐ[ℚ] T₀) := (weilRestrictionSplitPointsMulEquiv F G T₀).symm g₀
  have hx₀_τ₀ : ∀ h : G.obj,
      splitTensorLeftEquiv F T₀
        (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F G.obj T₀ x₀.ofConv h) τ₀ =
        ((1 : Ω) ⊗ₜ[F] h : T₀) := fun h ↦ by
    have happ := weilRestrictionSplitPointsMulEquiv_apply_tmul F G x₀ τ₀ 1 h
    rw [(weilRestrictionSplitPointsMulEquiv F G T₀).apply_symm_apply, map_one, one_mul] at happ
    exact happ.symm.trans (by simp [g₀]; rfl)
  have hx₀_ne : ∀ {τ : ι}, τ ≠ τ₀ → ∀ h : G.obj,
      splitTensorLeftEquiv F T₀
        (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F G.obj T₀ x₀.ofConv h) τ =
        algebraMap Ω T₀ (τ (Coalgebra.counit (R := F) h)) := fun {τ} hne h ↦ by
    have happ := weilRestrictionSplitPointsMulEquiv_apply_tmul F G x₀ τ 1 h
    rw [(weilRestrictionSplitPointsMulEquiv F G T₀).apply_symm_apply] at happ
    simp only [g₀, dite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), map_one, one_mul] at happ
    have h1 :
        let _ : Algebra F Ω := τ.toAlgebra
        ((1 : WithConv ((baseChangeAt F G τ).obj →ₐ[Ω] T₀)).ofConv) ((1 : Ω) ⊗ₜ[F] h) =
          algebraMap Ω T₀ (τ (Coalgebra.counit (R := F) h)) := by
      let _ : Algebra F Ω := τ.toAlgebra; rw [AlgHom.convOne_def, ofConv_toConv]
      change algebraMap Ω T₀ (Coalgebra.counit (R := Ω) ((1 : Ω) ⊗ₜ[F] h)) = _
      rw [TensorProduct.counit_tmul, show Coalgebra.counit (R := Ω) (1 : Ω) = 1 from rfl,
        Algebra.smul_def, mul_one]; rfl
    exact happ.symm.trans h1
  constructor
  · intro hSub
    refine ⟨fun χ₁ χ₂ ↦ ?_⟩
    suffices hTriv : ∀ χ : GroupLike F G.obj, χ = 1 from (hTriv χ₁).trans (hTriv χ₂).symm
    intro χ
    let u₀ : TauCeti.Algebra.WeilRestriction ℚ F (LaurentPolynomial F) :=
      TauCeti.NormTorus.normHom ℚ F (LaurentPolynomial.T 1)
    have hu₀_comul : Coalgebra.comul (R := ℚ) u₀ = u₀ ⊗ₜ[ℚ] u₀ := by
      let Wgm := TauCeti.Algebra.WeilRestriction ℚ F (LaurentPolynomial F)
      have hmul :
          toConv (TauCeti.Algebra.WeilRestriction.comul ℚ F (LaurentPolynomial F)) =
            toConv (Algebra.TensorProduct.includeLeft : Wgm →ₐ[ℚ] Wgm ⊗[ℚ] Wgm) *
              toConv (Algebra.TensorProduct.includeRight : Wgm →ₐ[ℚ] Wgm ⊗[ℚ] Wgm) := by
        apply (TauCeti.Algebra.WeilRestriction.pointsMulEquiv ℚ F (LaurentPolynomial F) _).injective
        rw [map_mul]; apply WithConv.ofConv_injective
        rw [TauCeti.Algebra.WeilRestriction.pointsMulEquiv_apply, ofConv_toConv,
          TauCeti.Algebra.WeilRestriction.homEquiv_comul]
        congr 2 <;> apply WithConv.ofConv_injective <;>
          rw [TauCeti.Algebra.WeilRestriction.pointsMulEquiv_apply, ofConv_toConv]
      have hnorm := TauCeti.NormTorus.pointsMulEquiv_comp_normHom
        (k := ℚ) (k' := F) (R := Wgm ⊗[ℚ] Wgm)
        (toConv (TauCeti.Algebra.WeilRestriction.comul ℚ F (LaurentPolynomial F)))
      have hL := TauCeti.NormTorus.pointsMulEquiv_comp_normHom (k := ℚ) (k' := F)
        (R := Wgm ⊗[ℚ] Wgm)
        (toConv (Algebra.TensorProduct.includeLeft : Wgm →ₐ[ℚ] Wgm ⊗[ℚ] Wgm))
      have hR := TauCeti.NormTorus.pointsMulEquiv_comp_normHom (k := ℚ) (k' := F)
        (R := Wgm ⊗[ℚ] Wgm)
        (toConv (Algebra.TensorProduct.includeRight : Wgm →ₐ[ℚ] Wgm ⊗[ℚ] Wgm))
      have hval := congrArg Units.val (hnorm.trans (by rw [hmul, map_mul, map_mul, ← hL, ← hR]))
      simp only [Units.val_mul, TauCeti.MultiplicativeGroup.pointsMulEquiv_apply,
        TauCeti.laurentEvalEquiv_symm_apply, AlgHom.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at hval
      exact hval
    have hu₀_counit : Coalgebra.counit (R := ℚ) u₀ = 1 := by
      have hnorm := TauCeti.NormTorus.pointsMulEquiv_comp_normHom (k := ℚ) (k' := F) (R := ℚ)
        (toConv (TauCeti.Algebra.WeilRestriction.counit ℚ F (LaurentPolynomial F)))
      have hone :
          toConv (TauCeti.Algebra.WeilRestriction.counit ℚ F (LaurentPolynomial F)) = 1 := by
        apply WithConv.ofConv_injective
        rw [ofConv_toConv, AlgHom.convOne_def, ofConv_toConv,
          TauCeti.Algebra.WeilRestriction.counitAlgHom_eq]
        exact (AlgHom.id_comp _).symm
      rw [hone, map_one, map_one] at hnorm
      have hval := congrArg Units.val hnorm
      simpa [u₀, TauCeti.MultiplicativeGroup.pointsMulEquiv_apply,
        TauCeti.laurentEvalEquiv_symm_apply, BialgHom.mapDomain_apply,
        TauCeti.Algebra.WeilRestriction.counitAlgHom_eq] using hval
    let g_gm : GroupLike ℚ (TauCeti.Algebra.WeilRestriction ℚ F (LaurentPolynomial F)) :=
      ⟨u₀, ⟨hu₀_counit, hu₀_comul⟩⟩
    let mapχ : TauCeti.Algebra.WeilRestriction ℚ F (LaurentPolynomial F) →ₐc[ℚ] W :=
      TauCeti.Algebra.WeilRestriction.mapBialgHom ℚ F (HopfAlgebra.groupLikeToLaurentBialgHom χ)
    let ψ : GroupLike ℚ W := mapχ.mapGroupLike g_gm
    have hψ1 : ψ = 1 := Subsingleton.elim ψ 1
    have hval1 : x₀.ofConv ψ.1 = 1 := by
      rw [hψ1, GroupLike.val_one, map_one]
    have hcomp_eval : x₀.ofConv ψ.1 = (TauCeti.NormTorus.norm ℚ F T₀
        (TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints ℚ F T₀
          (toConv (x₀.ofConv.comp mapχ.toAlgHom))) : T₀) := by
      have hnorm := TauCeti.NormTorus.pointsMulEquiv_comp_normHom (k := ℚ) (k' := F) (R := T₀)
        (toConv (x₀.ofConv.comp mapχ.toAlgHom))
      have hval := congrArg Units.val hnorm
      simpa [ψ, mapχ, g_gm, u₀, BialgHom.val_mapGroupLike, BialgHom.mapDomain_apply,
        TauCeti.MultiplicativeGroup.pointsMulEquiv_apply,
        TauCeti.laurentEvalEquiv_symm_apply] using hval
    rw [hcomp_eval, norm_splitTensorRightEquiv F] at hval1
    have hpt : ((TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints ℚ F T₀
            (toConv (x₀.ofConv.comp mapχ.toAlgHom)) : (F ⊗[ℚ] T₀)ˣ) : F ⊗[ℚ] T₀) =
          TauCeti.Algebra.WeilRestriction.homEquiv ℚ F G.obj T₀ x₀.ofConv χ.1 := by
      rw [TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints_apply, ofConv_toConv]
      change TauCeti.Algebra.WeilRestriction.homEquiv ℚ F (LaurentPolynomial F) T₀
          (x₀.ofConv.comp mapχ.toAlgHom) (LaurentPolynomial.T 1) = _
      rw [show mapχ.toAlgHom = TauCeti.Algebra.WeilRestriction.map ℚ F
          (HopfAlgebra.groupLikeToLaurentBialgHom χ).toAlgHom from
            TauCeti.Algebra.WeilRestriction.mapBialgHom_toAlgHom _,
        TauCeti.Algebra.WeilRestriction.homEquiv_comp_map, AlgHom.comp_apply,
        BialgHom.coe_toAlgHom, HopfAlgebra.groupLikeToLaurentBialgHom_T, zpow_one]
    have hprod : (∏ τ : ι, splitTensorLeftEquiv F T₀
        ((TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints ℚ F T₀
          (toConv (x₀.ofConv.comp mapχ.toAlgHom)) : (F ⊗[ℚ] T₀)ˣ) : F ⊗[ℚ] T₀) τ) =
        (1 : Ω) ⊗ₜ[F] χ.1 := by
      rw [Finset.prod_eq_single τ₀]
      · rw [hpt, hx₀_τ₀]
      · intro τ _ hne
        rw [hpt, hx₀_ne hne, χ.isGroupLikeElem_val.counit_eq_one, map_one, map_one]
      · intro h; exact absurd (Finset.mem_univ τ₀) h
    rw [hprod] at hval1
    have hval1' : ((1 : Ω) ⊗ₜ[F] χ.1 : Ω ⊗[F] G.obj) = (1 : Ω) ⊗ₜ[F] (1 : G.obj) := by
      change ((1 : Ω) ⊗ₜ[F] χ.1 : Ω ⊗[F] G.obj) = 1 at hval1
      rwa [Algebra.TensorProduct.one_def] at hval1
    exact GroupLike.val_injective
      (Algebra.TensorProduct.includeRight_injective (algebraMap F Ω).injective hval1')
  · intro hSub
    refine ⟨fun ψ₁ ψ₂ ↦ ?_⟩
    suffices hTriv : ∀ ψ : GroupLike ℚ W, ψ = 1 from (hTriv ψ₁).trans (hTriv ψ₂).symm
    intro ψ
    have hGal : ∀ σ : Ω ≃ₐ[F] Ω,
        TensorProduct.map σ.toLinearMap LinearMap.id (x₀.ofConv ψ.1) = x₀.ofConv ψ.1 := by
      intro σ
      let σQ : Ω ≃ₐ[ℚ] Ω :=
        { toRingEquiv := σ.toRingEquiv
          commutes' := fun q ↦ by
            have hc := σ.commutes (algebraMap ℚ F q)
            have hτ : τ₀ (algebraMap ℚ F q) = algebraMap ℚ Ω q := τ₀.commutes q
            exact (congrArg σ hτ.symm).trans (hc.trans hτ) }
      let Sσ : T₀ →ₐ[ℚ] T₀ := baseChangeMapOfAut F G τ₀ τ₀ σQ (fun b ↦ σ.commutes b)
      have hSσ_eq : ∀ z : Ω ⊗[F] G.obj,
          Sσ z = TensorProduct.map σ.toLinearMap LinearMap.id z := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul ω g => exact baseChangeMapOfAut_tmul F G τ₀ τ₀ σQ (fun b ↦ σ.commutes b) ω g
        | add u v hu hv =>
          have h1 : Sσ (u + v) = Sσ u + Sσ v := map_add Sσ u v
          rw [h1, map_add, hu, hv]; rfl
      have hEq := baseChangeMapOfAut_comp_weilRestrictionSplit F G τ₀ τ₀ σQ (fun b ↦ σ.commutes b)
      exact (hSσ_eq (x₀.ofConv ψ.1)).symm.trans (AlgHom.congr_fun hEq ψ.1).symm
    let _ : IsScalarTower ℚ F Ω := IsScalarTower.of_algebraMap_eq' τ₀.comp_algebraMap.symm
    have _ : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := F) (A := Ω)
    have _ : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩; let _ : IsGalois F Ω := ⟨⟩
    obtain ⟨h, hh⟩ :=
      (TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq
        (x₀.ofConv ψ.1)).mp hGal
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨τ₀⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let eι : Fin (d + 1) ≃ ι := (Fintype.equivFinOfCardEq hd).symm
    let eIso := baseChangeWeilRestrictionIsoFinTensorProd F G eι
    let ψΩ : GroupLike Ω (TauCeti.CommHopfAlgCat.baseChange (K := Ω) (CommHopfAlgCat.of ℚ W)) :=
      TauCeti.groupLikeBaseChange (K := Ω) ψ
    let ψP : GroupLike Ω (finTensorProd fun j ↦ baseChangeAt F G (eι j)).obj :=
      eIso.hom.hom.mapGroupLike ψΩ
    have hproj_eval : ∀ (i : Fin (d + 1)),
        let Ti := (baseChangeAt F G (eι i)).obj
        let _ : Algebra ℚ Ti := Algebra.compHom Ti (algebraMap ℚ Ω)
        let _ : IsScalarTower ℚ Ω Ti := IsScalarTower.of_algebraMap_eq' rfl
        (finTensorProdProj (fun j ↦ baseChangeAt F G (eι j)) i) ψP.1 =
        ((weilRestrictionSplitPointsMulEquiv F G Ti).symm fun τ ↦
          if hτ : τ = eι i then hτ.symm ▸ toConv (AlgHom.id Ω Ti) else 1).ofConv ψ.1 := by
      intro i
      let Ti := (baseChangeAt F G (eι i)).obj
      let _ : Algebra ℚ Ti := Algebra.compHom Ti (algebraMap ℚ Ω)
      let _ : IsScalarTower ℚ Ω Ti := IsScalarTower.of_algebraMap_eq' rfl
      let pr := finTensorProdProj (fun j ↦ baseChangeAt F G (eι j)) i
      have happ := baseChangeWeilRestrictionIsoFinTensorProd_hom_apply_tmul F G eι
        (CommAlgCat.of Ω Ti) (toConv pr.toAlgHom) ψ.1
      have hsymm :
          ((weilRestrictionToFinTensorProdPointsEquiv F G eι (CommAlgCat.of Ω Ti)).symm
            (toConv pr.toAlgHom)).ofConv ((1 : Ω) ⊗ₜ[ℚ] ψ.1) =
          ((weilRestrictionSplitPointsMulEquiv F G Ti).symm fun τ ↦
            if hτ : τ = eι i then hτ.symm ▸ toConv (AlgHom.id Ω Ti) else 1).ofConv ψ.1 := by
        simp only [weilRestrictionToFinTensorProdPointsEquiv, MulEquiv.symm_trans_apply,
          MulEquiv.symm_symm, TauCeti.AlgHom.baseChangePointsMulEquiv_apply_ofConv,
          AlgHom.liftEquiv_tmul, one_smul]
        congr 3; funext τ
        change (piCongrLeftMulEquiv (fun τ ↦ WithConv ((baseChangeAt F G τ).obj →ₐ[Ω] Ti)) eι)
          (finTensorProdPointsMulEquiv (fun j ↦ baseChangeAt F G (eι j)) (toConv pr.toAlgHom)) τ = _
        rw [piCongrLeftMulEquiv_apply,
          finTensorProdPointsMulEquiv_proj (fun j ↦ baseChangeAt F G (eι j)) i (eι.symm τ)]
        by_cases hτ : τ = eι i
        · subst hτ
          have hhelper : ∀ (k : Fin (d + 1)) (hk : k = i) (h1 : eι k = eι i),
              @Eq.ndrec ι (eι k) (fun τ' ↦ WithConv ((baseChangeAt F G τ').obj →ₐ[Ω] Ti))
                (if h : k = i then
                  @Eq.ndrec (Fin (d + 1)) i
                    (fun j ↦ WithConv ((baseChangeAt F G (eι j)).obj →ₐ[Ω] Ti))
                    (toConv (AlgHom.id Ω Ti)) k h.symm
                else 1) (eι i) h1 = toConv (AlgHom.id Ω Ti) := fun k hk _ ↦ by subst hk; simp
          simp only [↓reduceDIte]
          exact hhelper (eι.symm (eι i)) (eι.symm_apply_apply i) (eι.apply_symm_apply (eι i))
        · have hne : eι.symm τ ≠ i := fun h ↦ hτ (by rw [← h, eι.apply_symm_apply])
          simp only [dite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            dite_eq_right_iff.mpr (fun h ↦ absurd h hτ)]
          have hhelper : ∀ (τ' : ι) (h1 : τ' = τ),
              (h1 ▸ (1 : WithConv ((baseChangeAt F G τ').obj →ₐ[Ω] Ti))) = 1 :=
            fun τ' h1 ↦ by subst h1; rfl
          exact hhelper (eι (eι.symm τ)) (eι.apply_symm_apply τ)
      have hψP : ψP.1 = eIso.hom.hom ((1 : Ω) ⊗ₜ[ℚ] ψ.1) := by
        rw [BialgHom.val_mapGroupLike, TauCeti.val_groupLikeBaseChange]
      rw [hψP]; exact happ.trans hsymm
    have hx₀_eq_one : x₀.ofConv ψ.1 = 1 := by
      have hgl_any : ∀ (τ' : ι),
          let T' := (baseChangeAt F G τ').obj
          let _ : Algebra ℚ T' := Algebra.compHom T' (algebraMap ℚ Ω)
          let _ : IsScalarTower ℚ Ω T' := IsScalarTower.of_algebraMap_eq' rfl
          IsGroupLikeElem Ω
            (((weilRestrictionSplitPointsMulEquiv F G T').symm fun τ ↦
              if hτ : τ = τ' then hτ.symm ▸ toConv (AlgHom.id Ω T') else 1).ofConv ψ.1) := by
        intro τ'
        have hstep : ∀ (i : Fin (d + 1)) (τ₁ : ι) (hi : eι i = τ₁),
            let T₁ := (baseChangeAt F G τ₁).obj
            let _ : Algebra ℚ T₁ := Algebra.compHom T₁ (algebraMap ℚ Ω)
            let _ : IsScalarTower ℚ Ω T₁ := IsScalarTower.of_algebraMap_eq' rfl
            IsGroupLikeElem Ω
              (((weilRestrictionSplitPointsMulEquiv F G T₁).symm fun τ ↦
                if hτ : τ = τ₁ then hτ.symm ▸ toConv (AlgHom.id Ω T₁) else 1).ofConv ψ.1) := by
          intro i τ₁ hi; subst hi; dsimp only; rw [← hproj_eval i]
          let pr := finTensorProdProj (fun j ↦ baseChangeAt F G (eι j)) i
          rw [← BialgHom.val_mapGroupLike pr ψP]; exact (pr.mapGroupLike ψP).isGroupLikeElem_val
        exact hstep (eι.symm τ') τ' (eι.apply_symm_apply τ')
      have hgl_T0 : IsGroupLikeElem Ω ((1 : Ω) ⊗ₜ[F] h : T₀) := by rw [hh]; exact hgl_any τ₀
      have hcounit : Coalgebra.counit (R := F) h = 1 := by
        apply (algebraMap F Ω).injective
        have hc := hgl_T0.counit_eq_one
        change Coalgebra.counit (R := Ω) ((1 : Ω) ⊗ₜ[F] h) = 1 at hc
        rw [TensorProduct.counit_tmul, show Coalgebra.counit (R := Ω) (1 : Ω) = 1 from rfl,
          Algebra.smul_def, mul_one] at hc; rwa [map_one]
      have hcomul : Coalgebra.comul (R := F) h = h ⊗ₜ[F] h := by
        let eBC := TauCeti.Bialgebra.TensorProduct.baseChangeTensorBialgEquiv F Ω G.obj G.obj
        apply Algebra.TensorProduct.includeRight_injective (algebraMap F Ω).injective
        apply eBC.injective
        have h1 : eBC ((1 : Ω) ⊗ₜ[F] Coalgebra.comul (R := F) h) =
            Coalgebra.comul (R := Ω) ((1 : Ω) ⊗ₜ[F] h) := by
          rw [TensorProduct.comul_tmul,
            show Coalgebra.comul (R := Ω) (1 : Ω) = (1 : Ω) ⊗ₜ[Ω] (1 : Ω) from rfl]
          induction Coalgebra.comul (R := F) h with
          | tmul g₁ g₂ =>
            rw [TauCeti.Bialgebra.TensorProduct.baseChangeTensorBialgEquiv_tmul,
              TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
          | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
        exact h1.trans (hgl_T0.comul_eq_tmul_self.trans
          (TauCeti.Bialgebra.TensorProduct.baseChangeTensorBialgEquiv_tmul
            F Ω G.obj G.obj 1 h h).symm)
      let χ : GroupLike F G.obj := ⟨h, ⟨hcounit, hcomul⟩⟩
      have hh1 : h = 1 := congrArg GroupLike.val (Subsingleton.elim χ 1)
      rw [← hh, hh1]; rfl
    have hAllProj : ∀ i : Fin (d + 1),
        finTensorProdProj (fun j ↦ baseChangeAt F G (eι j)) i ψP.1 = 1 := by
      intro i; rw [hproj_eval i]
      let Ti := (baseChangeAt F G (eι i)).obj
      let _ : Algebra ℚ Ti := Algebra.compHom Ti (algebraMap ℚ Ω)
      let _ : IsScalarTower ℚ Ω Ti := IsScalarTower.of_algebraMap_eq' rfl
      have hEq := baseChangeMapOfAut_comp_weilRestrictionSplit F G τ₀ (eι i)
        (extendEmbToAut F τ₀ (eι i)) (extendEmbToAut_apply F τ₀ (eι i))
      rw [AlgHom.congr_fun hEq ψ.1, AlgHom.comp_apply, hx₀_eq_one, map_one]
    have hψP1 : ψP = 1 := groupLike_eq_one_of_finTensorProd _ ψP hAllProj
    have hψΩ1 : ψΩ = 1 := by
      apply GroupLike.val_injective
      have h1 : eIso.hom.hom ψΩ.1 = 1 := by
        simpa [ψP, BialgHom.val_mapGroupLike] using congrArg GroupLike.val hψP1
      have h2 := congrArg eIso.inv.hom h1
      have hcomp : eIso.inv.hom (eIso.hom.hom ψΩ.1) = ψΩ.1 := by
        change (eIso.hom ≫ eIso.inv).hom ψΩ.1 = ψΩ.1; rw [eIso.hom_inv_id]; rfl
      rw [hcomp, map_one] at h2; exact h2
    have hψ_tmul : ((1 : Ω) ⊗ₜ[ℚ] ψ.1 : Ω ⊗[ℚ] W) = (1 : Ω) ⊗ₜ[ℚ] (1 : W) := by
      have hval := congrArg GroupLike.val hψΩ1
      rw [TauCeti.val_groupLikeBaseChange, GroupLike.val_one] at hval
      change ((1 : Ω) ⊗ₜ[ℚ] ψ.1 : Ω ⊗[ℚ] W) = 1 at hval; rwa [Algebra.TensorProduct.one_def] at hval
    exact GroupLike.val_injective
      (Algebra.TensorProduct.includeRight_injective (algebraMap ℚ Ω).injective hψ_tmul)

end WeilRestrictionReductive

end PaperLib.AdelicAutomorphic
