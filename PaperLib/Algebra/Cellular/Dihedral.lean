module

public import PaperLib.Algebra.Cellular.Stratified
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Orthogonal Central Gluing, Obstructions, and Cellularity of Dihedral Group Algebras

Orthogonal central idempotent gluing and central involution splitting for
`CellularAlgebra.IsCellularWith` and `CellularAlgebra.IsCellularAlgebra`, the division-algebra
dimension obstruction to cellularity over non-splitting fields, twisted `2 × 2` matrix cellularity,
unconditional integral cellular bases for `D₂` and `D₄`, and cellularity of finite dihedral group
algebras `R[D_{2n}]` (`DihedralGroup n` for all `n ≥ 1`) over cyclotomic and complex coefficient
rings.

## Main declarations

* `IsIdempotentElem.cornerAntiInvolution`: restriction of an algebra anti-involution to the corner
  algebra `he.Corner` of an anti-involution-fixed idempotent.
* `TauCeti.CellularBasis.pi`, `TauCeti.CellularBasis.prod`: finite-product and binary-product
  Graham--Lehrer cellular bases over disjoint-sum cell preorders.
* `CellularAlgebra.orthogonalCentralCornerEquiv`,
  `CellularAlgebra.IsCellularWith.of_orthogonal_central_idempotents`,
  `CellularAlgebra.IsCellularWith.of_central_orthogonal_pair`,
  `CellularAlgebra.IsCellularWith.of_central_involution`: gluing `IsCellularWith` along central
  anti-involution-fixed orthogonal idempotents and central involutions `(1 ± z) / 2`.
* `CellularAlgebra.IsCellularAlgebra.finrank_eq_one_of_divisionRing`,
  `CellularAlgebra.not_isCellularAlgebra_real_complex`: every finite-dimensional cellular division
  algebra over a field `K` has `K`-dimension `1`; in particular `ℂ` is not cellular over `ℝ`.
* `Matrix.offDiagSwapAntiInvolution`, `Matrix.offDiagSwapCellularBasis`: explicit `2 × 2` cellular
  basis on `Matrix (Fin 2) (Fin 2) R` for the conjugated-transpose anti-involution
  `X ↦ (Xᵀ).submatrix (swap 0 1) (swap 0 1)`.
* `DihedralGroup.cellularBasisOne`, `DihedralGroup.cellularBasisTwo`: unconditional integral
  Graham--Lehrer cellular bases of `MonoidAlgebra R (DihedralGroup 1)` and
  `MonoidAlgebra R (DihedralGroup 2)` over any commutative ring `R`.
* `DihedralGroup.isCellularWith_of_fourierRoot`,
  `DihedralGroup.isCellularWith_of_isPrimitiveRoot`,
  `DihedralGroup.isCellularAlgebra_of_isPrimitiveRoot`,
  `DihedralGroup.isCellularWith_complex`, `DihedralGroup.isCellularAlgebra_complex`: cellularity of
  `MonoidAlgebra R (DihedralGroup n)` with respect to group inversion for all `n ≥ 1`.
-/

public section

open Module Submodule MulOpposite
open scoped Matrix

universe u v w z

/-! ### 1. Corner Anti-Involutions, Product Cellular Bases, and Orthogonal Central Gluing -/

namespace IsIdempotentElem

/-- Restrict an `R`-algebra anti-involution `ι : A ≃ₐ[R] Aᵐᵒᵖ` to the corner algebra `he.Corner`
of an `ι`-fixed idempotent `e`. -/
noncomputable def cornerAntiInvolution {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {e : A} (he : IsIdempotentElem e) (ι : A ≃ₐ[R] Aᵐᵒᵖ) (heι : (ι e).unop = e) :
    he.Corner ≃ₐ[R] (he.Corner)ᵐᵒᵖ :=
  have he_op : ι e = op e := MulOpposite.unop_injective heι
  have he_symm : ι.symm (op e) = e := by rw [← he_op, ι.symm_apply_apply]
  have hmem (x : he.Corner) : (ι x.1).unop ∈ Subsemigroup.corner e :=
    (Subsemigroup.mem_corner_iff he).mpr
      ⟨by conv_lhs => arg 1; rw [← heι]
          rw [← MulOpposite.unop_mul, ← map_mul, he.corner_val_mul],
       by conv_lhs => arg 2; rw [← heι]
          rw [← MulOpposite.unop_mul, ← map_mul, he.mul_corner_val]⟩
  have hmem_symm (x : he.Corner) : ι.symm (op x.1) ∈ Subsemigroup.corner e :=
    (Subsemigroup.mem_corner_iff he).mpr
      ⟨by conv_lhs => arg 1; rw [← he_symm]
          rw [← map_mul, ← MulOpposite.op_mul, he.corner_val_mul],
       by conv_lhs => arg 2; rw [← he_symm]
          rw [← map_mul, ← MulOpposite.op_mul, he.mul_corner_val]⟩
  AlgEquiv.ofAlgHom
    { toFun := fun x ↦ op ⟨(ι x.1).unop, hmem x⟩
      map_one' := MulOpposite.unop_injective <| Subtype.ext heι
      map_mul' := fun x y ↦ MulOpposite.unop_injective <| Subtype.ext <| by
        change (ι (x.1 * y.1)).unop = (ι y.1).unop * (ι x.1).unop
        rw [map_mul, MulOpposite.unop_mul]
      map_zero' := MulOpposite.unop_injective <| Subtype.ext <| by change (ι 0).unop = 0; simp
      map_add' := fun x y ↦ MulOpposite.unop_injective <| Subtype.ext <| by
        change (ι (x.1 + y.1)).unop = (ι x.1).unop + (ι y.1).unop
        rw [map_add, MulOpposite.unop_add]
      commutes' := fun r ↦ MulOpposite.unop_injective <| Subtype.ext <| by
        change (ι (r • e)).unop = r • e; rw [map_smul, MulOpposite.unop_smul, heι] }
    { toFun := fun y ↦ ⟨ι.symm (op y.unop.1), hmem_symm y.unop⟩
      map_one' := Subtype.ext he_symm
      map_mul' := fun x y ↦ Subtype.ext <| by
        change ι.symm (op (y.unop.1 * x.unop.1)) = ι.symm (op x.unop.1) * ι.symm (op y.unop.1)
        rw [MulOpposite.op_mul, map_mul]
      map_zero' := Subtype.ext <| by simp
      map_add' := fun x y ↦ Subtype.ext <| by
        change ι.symm (op (x.unop.1 + y.unop.1)) = ι.symm (op x.unop.1) + ι.symm (op y.unop.1)
        rw [MulOpposite.op_add, map_add]
      commutes' := fun r ↦ Subtype.ext <| ι.injective <| by
        change ι (ι.symm (op (r • e))) = ι (r • e)
        rw [ι.apply_symm_apply, map_smul, he_op]; rfl }
    (AlgHom.ext fun x ↦ MulOpposite.unop_injective <| Subtype.ext <| by
      change (ι (ι.symm (op x.unop.1))).unop = x.unop.1; simp)
    (AlgHom.ext fun x ↦ Subtype.ext <| by change ι.symm (op (ι x.1).unop) = x.1; simp)

theorem unop_cornerAntiInvolution_val {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {e : A} (he : IsIdempotentElem e) (ι : A ≃ₐ[R] Aᵐᵒᵖ) (heι : (ι e).unop = e)
    (x : he.Corner) : ((he.cornerAntiInvolution ι heι x).unop : he.Corner).1 = (ι x.1).unop := by
  dsimp only [cornerAntiInvolution]; rfl

end IsIdempotentElem

namespace CellularAlgebra

open TauCeti

/-- Disjoint-union cell preorder `∐ i, Λ i` across a family `I`, in which cells from distinct
components `i ≠ j` are incomparable. -/
inductive DisjointPiCell {I : Type*} (Λ : I → Type*)
  | mk (i : I) (μ : Λ i)

instance instPreorderDisjointPiCell {I : Type*} {Λ : I → Type*} [∀ i, Preorder (Λ i)] :
    Preorder (DisjointPiCell Λ) where
  le x y := match x, y with
    | .mk i ν, .mk j μ => ∃ h : i = j, h ▸ ν ≤ μ
  le_refl
    | .mk _ _ => ⟨rfl, le_rfl⟩
  le_trans
    | .mk _ _, .mk _ _, .mk _ _, ⟨rfl, h1⟩, ⟨rfl, h2⟩ => ⟨rfl, le_trans h1 h2⟩

private theorem disjointPiCell_lt_iff {I : Type*} {Λ : I → Type*} [∀ i, Preorder (Λ i)]
    {i j : I} {ν : Λ j} {μ : Λ i} :
    DisjointPiCell.mk j ν < DisjointPiCell.mk i μ ↔ ∃ h : j = i, h ▸ ν < μ := by
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · obtain ⟨⟨hji, hle⟩, hnge⟩ := lt_iff_le_not_ge.mp hlt
    subst hji
    exact ⟨rfl, lt_of_le_not_ge hle fun hge ↦ hnge ⟨rfl, hge⟩⟩
  · rintro ⟨rfl, hlt⟩
    exact lt_of_le_not_ge ⟨rfl, hlt.le⟩ fun ⟨_, hge⟩ ↦ hlt.not_ge hge

/-- Disjoint-union cell preorder on `Λ₁ ⊕ Λ₂` in which `inl μ₁` and `inr μ₂` are incomparable. -/
inductive DisjointCellSum (Λ₁ : Type*) (Λ₂ : Type*)
  | inl (μ : Λ₁)
  | inr (μ : Λ₂)

/-- Fiber family over `DisjointCellSum Λ₁ Λ₂`. -/
@[expose, reducible]
def DisjointCellSum.Fiber {Λ₁ Λ₂ : Type*} (M₁ : Λ₁ → Type w) (M₂ : Λ₂ → Type w) :
    DisjointCellSum Λ₁ Λ₂ → Type w
  | .inl μ => M₁ μ
  | .inr μ => M₂ μ

instance instFintypeDisjointCellSumFiber {Λ₁ Λ₂ : Type*} (M₁ : Λ₁ → Type w) (M₂ : Λ₂ → Type w)
    [∀ μ, Fintype (M₁ μ)] [∀ μ, Fintype (M₂ μ)] (x : DisjointCellSum Λ₁ Λ₂) :
    Fintype (DisjointCellSum.Fiber M₁ M₂ x) :=
  match x with
  | .inl _ => inferInstance
  | .inr _ => inferInstance

instance instPreorderDisjointCellSum {Λ₁ Λ₂ : Type*} [Preorder Λ₁] [Preorder Λ₂] :
    Preorder (DisjointCellSum Λ₁ Λ₂) where
  le x y := match x, y with
    | .inl a, .inl b => a ≤ b
    | .inr a, .inr b => a ≤ b
    | .inl _, .inr _ => False
    | .inr _, .inl _ => False
  le_refl x := by cases x <;> exact le_rfl
  le_trans {x y z} hxy hyz := by
    cases x <;> cases y <;> cases z <;>
      first | exact False.elim hxy | exact False.elim hyz | exact le_trans hxy hyz

end CellularAlgebra

namespace TauCeti.CellularBasis

open TauCeti CellularAlgebra

/-- Finite direct-product `CellularBasis` on `∀ i : I, A i` over `DisjointPiCell Λ`. -/
noncomputable def pi {R I : Type*} [CommRing R] [Fintype I]
    {A : I → Type*} [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
    {Λ : I → Type*} [∀ i, Preorder (Λ i)]
    {M : ∀ i, Λ i → Type*} [∀ i μ, Fintype (M i μ)]
    (c : ∀ i : I, CellularBasis R (A i) (M i)) :
    CellularBasis R (∀ i : I, A i) (fun x : DisjointPiCell Λ ↦ M x.1 x.2) :=
  let Mtot : DisjointPiCell Λ → Type _ := fun x ↦ M x.1 x.2
  let eIdx : (Σ i : I, Σ μ : Λ i, M i μ × M i μ) ≃ Σ x : DisjointPiCell Λ, Mtot x × Mtot x :=
    { toFun := fun ⟨i, μ, s, t⟩ ↦ ⟨.mk i μ, s, t⟩
      invFun := fun ⟨.mk i μ, s, t⟩ ↦ ⟨i, μ, s, t⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨.mk _ _, _, _⟩ ↦ rfl }
  let invLin : (∀ i : I, A i) ≃ₗ[R] ∀ i : I, A i :=
    { toFun := fun a i ↦ ((c i).antiInvolution (a i)).unop
      invFun := fun b i ↦ (c i).antiInvolution.symm (op (b i))
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun _ ↦ funext fun _ ↦ by simp }
  { basis := (Pi.basis fun i : I ↦ (c i).basis).reindex eIdx
    antiInvolution := AlgEquiv.ofLinearEquiv (invLin.trans (MulOpposite.opLinearEquiv R))
      (MulOpposite.unop_injective <| funext fun i ↦ by simp [invLin])
      (fun x y ↦ MulOpposite.unop_injective <| funext fun i ↦ by
        change ((c i).antiInvolution (x i * y i)).unop =
          ((c i).antiInvolution (y i)).unop * ((c i).antiInvolution (x i)).unop
        simp)
    unop_antiInvolution_basis := fun ⟨i, μ⟩ s t ↦ by
      classical
      rw [Basis.reindex_apply, Basis.reindex_apply]
      change invLin ((Pi.basis fun j : I ↦ (c j).basis) ⟨i, ⟨μ, s, t⟩⟩) =
        (Pi.basis fun j : I ↦ (c j).basis) ⟨i, ⟨μ, t, s⟩⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [invLin, Pi.basis_apply]
      · simp [invLin, Pi.basis_apply, Pi.single_eq_of_ne hj]
    exists_mul_basis := fun a ⟨i, μ⟩ s ↦ by
      classical
      obtain ⟨r, hr⟩ := (c i).exists_mul_basis (a i) μ s
      refine ⟨r, fun t ↦ ?_⟩
      have hsingle {ν : Λ i} (u v : M i ν) :
          ((Pi.basis fun j : I ↦ (c j).basis).reindex eIdx) ⟨.mk i ν, u, v⟩ =
            LinearMap.single R A i ((c i).basis ⟨ν, u, v⟩) := by
        rw [Basis.reindex_apply]
        change (Pi.basis fun j : I ↦ (c j).basis) ⟨i, ⟨ν, u, v⟩⟩ = _
        rw [Pi.basis_apply]; rfl
      have hdiff : a * ((Pi.basis fun j : I ↦ (c j).basis).reindex eIdx) ⟨.mk i μ, s, t⟩ -
            ∑ u : M i μ, r u • ((Pi.basis fun j : I ↦ (c j).basis).reindex eIdx) ⟨.mk i μ, u, t⟩ =
          LinearMap.single R A i
            (a i * (c i).basis ⟨μ, s, t⟩ - ∑ u, r u • (c i).basis ⟨μ, u, t⟩) := by
        rw [hsingle s t, Finset.sum_congr rfl fun u _ ↦ by rw [hsingle u t]]
        ext j
        by_cases hj : j = i
        · subst hj; simp [Finset.sum_apply]
        · simp [Pi.single_eq_of_ne hj, Finset.sum_apply]
      rw [hdiff]
      refine span_induction (fun _ hx ↦ ?_) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
        (fun k _ _ hx ↦ by rw [map_smul]; exact smul_mem _ k hx) (hr t)
      rcases hx with ⟨⟨ν, u, v⟩, hlt, rfl⟩
      rw [← hsingle u v]
      exact subset_span ⟨⟨.mk i ν, u, v⟩, disjointPiCell_lt_iff.mpr ⟨rfl, hlt⟩, rfl⟩ }

/-- Binary direct-product `CellularBasis` on `A₁ × A₂`. -/
noncomputable def prod {R A₁ A₂ Λ₁ Λ₂ : Type*} [CommRing R] [Ring A₁] [Algebra R A₁]
    [Ring A₂] [Algebra R A₂] [Preorder Λ₁] [Preorder Λ₂] {M₁ : Λ₁ → Type w} {M₂ : Λ₂ → Type w}
    [∀ μ, Fintype (M₁ μ)] [∀ μ, Fintype (M₂ μ)] (c₁ : CellularBasis R A₁ M₁)
    (c₂ : CellularBasis R A₂ M₂) :
    CellularBasis R (A₁ × A₂) (DisjointCellSum.Fiber M₁ M₂) :=
  let M := DisjointCellSum.Fiber M₁ M₂
  let eIdx : (Σ μ₁ : Λ₁, M₁ μ₁ × M₁ μ₁) ⊕ (Σ μ₂ : Λ₂, M₂ μ₂ × M₂ μ₂) ≃
      Σ x : DisjointCellSum Λ₁ Λ₂, M x × M x :=
    { toFun := fun s ↦ match s with
        | .inl ⟨μ, p, q⟩ => ⟨.inl μ, p, q⟩
        | .inr ⟨μ, p, q⟩ => ⟨.inr μ, p, q⟩
      invFun := fun ⟨x, p, q⟩ ↦ match x, p, q with
        | .inl μ, p, q => .inl ⟨μ, p, q⟩
        | .inr μ, p, q => .inr ⟨μ, p, q⟩
      left_inv := fun s ↦ by rcases s with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl
      right_inv := fun ⟨x, _, _⟩ ↦ by cases x <;> rfl }
  let bProd : Basis (Σ x : DisjointCellSum Λ₁ Λ₂, M x × M x) R (A₁ × A₂) :=
    (c₁.basis.prod c₂.basis).reindex eIdx
  let invLin : (A₁ × A₂) ≃ₗ[R] (A₁ × A₂) :=
    { toFun := fun a ↦ ((c₁.antiInvolution a.1).unop, (c₂.antiInvolution a.2).unop)
      invFun := fun b ↦ (c₁.antiInvolution.symm (op b.1), c₂.antiInvolution.symm (op b.2))
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext <;> simp }
  have hb1 {ν : Λ₁} (u v : M₁ ν) : bProd ⟨.inl ν, u, v⟩ = (c₁.basis ⟨ν, u, v⟩, 0) := by
    rw [Basis.reindex_apply]
    exact Prod.ext (Basis.prod_apply_inl_fst _ _ _) (Basis.prod_apply_inl_snd _ _ _)
  have hb2 {ν : Λ₂} (u v : M₂ ν) : bProd ⟨.inr ν, u, v⟩ = (0, c₂.basis ⟨ν, u, v⟩) := by
    rw [Basis.reindex_apply]
    exact Prod.ext (Basis.prod_apply_inr_fst _ _ _) (Basis.prod_apply_inr_snd _ _ _)
  { basis := bProd
    antiInvolution := AlgEquiv.ofLinearEquiv (invLin.trans (MulOpposite.opLinearEquiv R))
      (MulOpposite.unop_injective <| by ext <;> simp [invLin])
      (fun x y ↦ MulOpposite.unop_injective <| by ext <;> simp [invLin])
    unop_antiInvolution_basis := fun x s t ↦ by
      cases x with
      | inl μ =>
        rw [hb1 s t, hb1 t s]
        exact Prod.ext (c₁.unop_antiInvolution_basis μ s t) (by simp [invLin])
      | inr μ =>
        rw [hb2 s t, hb2 t s]
        exact Prod.ext (by simp [invLin]) (c₂.unop_antiInvolution_basis μ s t)
    exists_mul_basis := fun a x s ↦ by
      cases x with
      | inl μ =>
        obtain ⟨r, hr⟩ := c₁.exists_mul_basis a.1 μ s
        refine ⟨r, fun t ↦ ?_⟩
        have hdiff : a * bProd ⟨.inl μ, s, t⟩ - ∑ u, r u • bProd ⟨.inl μ, u, t⟩ =
            (LinearMap.inl R A₁ A₂)
              (a.1 * c₁.basis ⟨μ, s, t⟩ - ∑ u, r u • c₁.basis ⟨μ, u, t⟩) := by
          rw [hb1 s t, Finset.sum_congr rfl fun u _ ↦ by rw [hb1 u t]]
          ext <;> simp [Prod.fst_sum, Prod.snd_sum]
        rw [hdiff]
        refine span_induction (fun _ hx ↦ ?_) (by simp only [map_zero]; exact zero_mem _)
          (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
          (fun k _ _ hx ↦ by rw [map_smul]; exact smul_mem _ k hx) (hr t)
        rcases hx with ⟨⟨ν, u, v⟩, hlt, rfl⟩
        have hlt' : ν < μ := Set.mem_ofPred_eq.mp hlt
        have hlt2 : ν ≤ μ ∧ ¬ μ ≤ ν := lt_iff_le_not_ge.mp hlt'
        exact subset_span ⟨⟨.inl ν, u, v⟩,
          (show (DisjointCellSum.inl ν : DisjointCellSum Λ₁ Λ₂) < .inl μ from
            lt_iff_le_not_ge.mpr hlt2), hb1 u v⟩
      | inr μ =>
        obtain ⟨r, hr⟩ := c₂.exists_mul_basis a.2 μ s
        refine ⟨r, fun t ↦ ?_⟩
        have hdiff : a * bProd ⟨.inr μ, s, t⟩ - ∑ u, r u • bProd ⟨.inr μ, u, t⟩ =
            (LinearMap.inr R A₁ A₂)
              (a.2 * c₂.basis ⟨μ, s, t⟩ - ∑ u, r u • c₂.basis ⟨μ, u, t⟩) := by
          rw [hb2 s t, Finset.sum_congr rfl fun u _ ↦ by rw [hb2 u t]]
          ext <;> simp [Prod.fst_sum, Prod.snd_sum]
        rw [hdiff]
        refine span_induction (fun _ hx ↦ ?_) (by simp only [map_zero]; exact zero_mem _)
          (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
          (fun k _ _ hx ↦ by rw [map_smul]; exact smul_mem _ k hx) (hr t)
        rcases hx with ⟨⟨ν, u, v⟩, hlt, rfl⟩
        have hlt' : ν < μ := Set.mem_ofPred_eq.mp hlt
        have hlt2 : ν ≤ μ ∧ ¬ μ ≤ ν := lt_iff_le_not_ge.mp hlt'
        exact subset_span ⟨⟨.inr ν, u, v⟩,
          (show (DisjointCellSum.inr ν : DisjointCellSum Λ₁ Λ₂) < .inr μ from
            lt_iff_le_not_ge.mpr hlt2), hb2 u v⟩ }

end TauCeti.CellularBasis

namespace CellularAlgebra

open TauCeti

/-- Orthogonal central idempotent decomposition `A ≃ₐ[R] ∀ i : I, (he i).Corner` for a finite
complete family of pairwise orthogonal central idempotents `ε : I → A`. -/
noncomputable def orthogonalCentralCornerEquiv {R A I : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Fintype I] {ε : I → A} (he : ∀ i, IsIdempotentElem (ε i))
    (horth : Pairwise fun i j ↦ ε i * ε j = 0) (hsum : ∑ i, ε i = 1)
    (hc : ∀ i (a : A), ε i * a = a * ε i) : A ≃ₐ[R] ∀ i : I, (he i).Corner :=
  have hcomp (i : I) (a b : A) : ε i * (a * b) * ε i = (ε i * a * ε i) * (ε i * b * ε i) := by
    calc ε i * (a * b) * ε i = (ε i * ε i) * (a * b) * ε i := by rw [(he i).eq]
      _ = ε i * ((ε i * a) * b) * ε i := by simp only [mul_assoc]
      _ = ε i * ((a * ε i) * b) * ε i := by rw [hc i a]
      _ = ε i * a * (ε i * b * ε i) := by simp only [mul_assoc]
      _ = ε i * a * ((ε i * ε i) * b * ε i) := by rw [(he i).eq]
      _ = (ε i * a * ε i) * (ε i * b * ε i) := by simp only [mul_assoc]
  let fHom : A →ₐ[R] ∀ i : I, (he i).Corner :=
    { toFun := fun a i ↦ (he i).compress a
      map_one' := funext fun i ↦ Subtype.ext <| by simp [(he i).eq]
      map_mul' := fun a b ↦ funext fun i ↦ Subtype.ext <| by
        rw [IsIdempotentElem.val_compress, Pi.mul_apply, IsIdempotentElem.Corner.val_mul,
          IsIdempotentElem.val_compress, IsIdempotentElem.val_compress]
        exact hcomp i a b
      map_zero' := funext fun _ ↦ by simp
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      commutes' := fun r ↦ funext fun i ↦ Subtype.ext <| by
        simp [Algebra.algebraMap_eq_smul_one, (he i).eq] }
  let gHom : (∀ i : I, (he i).Corner) →ₐ[R] A :=
    { toFun := fun f ↦ ∑ i, (f i).1
      map_one' := hsum
      map_mul' := fun f g ↦ by
        classical
        rw [Finset.sum_mul]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rfl
        · intro j _ hji
          rw [← (he i).corner_val_mul (f i), ← (he j).mul_corner_val (g j), mul_assoc,
            ← mul_assoc (ε i) (ε j), horth hji.symm, zero_mul, mul_zero]
        · simp
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      commutes' := fun r ↦ by simp [← Finset.smul_sum, hsum, Algebra.algebraMap_eq_smul_one] }
  AlgEquiv.ofAlgHom fHom gHom
    (AlgHom.ext fun f ↦ funext fun i ↦ Subtype.ext <| by
      classical
      change ((he i).compress (∑ j, (f j).1)).1 = (f i).1
      rw [IsIdempotentElem.val_compress, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
      · rw [(he i).mul_corner_val, (he i).corner_val_mul]
      · intro j _ hji
        rw [← (he j).mul_corner_val (f j), ← mul_assoc (ε i) (ε j), horth hji.symm, zero_mul,
          zero_mul]
      · simp)
    (AlgHom.ext fun a ↦ by
      change ∑ i, ((he i).compress a).1 = a
      have hterm (i : I) : ((he i).compress a).1 = ε i * a := by
        rw [IsIdempotentElem.val_compress, hc i a, mul_assoc, (he i).eq, ← hc i a]
      simp_rw [hterm, ← Finset.sum_mul, hsum, one_mul])

/-- **Orthogonal central idempotent gluing for `IsCellularWith`**: if `1 = ∑ i, ε i` is a finite
decomposition into pairwise orthogonal central `ι`-fixed idempotents and each corner `(he i).Corner`
is cellular with respect to `(he i).cornerAntiInvolution ι (hι i)`, then `A` is cellular with
respect to `ι`. -/
theorem IsCellularWith.of_orthogonal_central_idempotents {R : Type u} {A : Type v} {I : Type*}
    [CommRing R] [Ring A] [Algebra R A] [Fintype I] {ι : A ≃ₐ[R] Aᵐᵒᵖ} (ε : I → A)
    (he : ∀ i, IsIdempotentElem (ε i)) (horth : Pairwise fun i j ↦ ε i * ε j = 0)
    (hsum : ∑ i, ε i = 1) (hc : ∀ i (a : A), ε i * a = a * ε i)
    (hι : ∀ i, (ι (ε i)).unop = ε i)
    (hcell : ∀ i, IsCellularWith R ((he i).cornerAntiInvolution ι (hι i))) :
    IsCellularWith R ι := by
  have hcell' : ∀ i, ∃ (Λ : Type v) (_ : Preorder Λ) (M : Λ → Type) (_ : ∀ μ, Fintype (M μ))
      (c : CellularBasis R (he i).Corner M),
      c.antiInvolution = (he i).cornerAntiInvolution ι (hι i) :=
    fun i ↦ (isCellularWith_def R _).mp (hcell i)
  choose Λ hPO M hFin c hc_ι using hcell'
  let cPi := CellularBasis.pi c
  let φ := orthogonalCentralCornerEquiv (R := R) he horth hsum hc
  refine (IsCellularWith.of_cellularBasis cPi).of_algEquiv φ.symm fun f ↦ ?_
  change (ι (∑ i, (f i).1)).unop = ∑ i, ((c i).antiInvolution (f i)).unop.1
  have hunop_sum : (ι (∑ i, (f i).1)).unop = ∑ i, (ι (f i).1).unop :=
    map_sum ((MulOpposite.opLinearEquiv R).symm.toLinearMap.comp ι.toLinearMap) _ _
  rw [hunop_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hc_ι i]; rfl

/-- Binary gluing of `IsCellularWith` along complementary central `ι`-fixed orthogonal idempotents
`e₁ + e₂ = 1`, `e₁ * e₂ = 0`. -/
theorem IsCellularWith.of_central_orthogonal_pair {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] {ι : A ≃ₐ[R] Aᵐᵒᵖ} {e₁ e₂ : A} (he₁ : IsIdempotentElem e₁)
    (he₂ : IsIdempotentElem e₂) (horth : e₁ * e₂ = 0) (hsum : e₁ + e₂ = 1)
    (hc₁ : ∀ a : A, e₁ * a = a * e₁) (hc₂ : ∀ a : A, e₂ * a = a * e₂)
    (hι₁ : (ι e₁).unop = e₁) (hι₂ : (ι e₂).unop = e₂)
    (hcell₁ : IsCellularWith R (he₁.cornerAntiInvolution ι hι₁))
    (hcell₂ : IsCellularWith R (he₂.cornerAntiInvolution ι hι₂)) :
    IsCellularWith R ι := by
  have horth' : e₂ * e₁ = 0 := by rw [← hc₁ e₂, horth]
  let ε : Bool → A := fun b ↦ cond b e₁ e₂
  have he : ∀ b : Bool, IsIdempotentElem (ε b) := Bool.rec he₂ he₁
  have hι : ∀ b : Bool, (ι (ε b)).unop = ε b := Bool.rec hι₂ hι₁
  refine IsCellularWith.of_orthogonal_central_idempotents ε he
    (fun {b₁ b₂} hne ↦ by cases b₁ <;> cases b₂ <;> first | exact False.elim (hne rfl) | assumption)
    (by simp [ε, hsum])
    (Bool.rec hc₂ hc₁) hι (Bool.rec hcell₂ hcell₁)

/-- **Central involution splitting for `IsCellularWith`**: when `IsUnit (2 : R)` and `z : A` is a
central `ι`-fixed involution (`z * z = 1`), `e₊ = 2⁻¹ • (1 + z)` and `e₋ = 2⁻¹ • (1 - z)` split `A`
into two orthogonal central corners, so cellularity of both corners implies `IsCellularWith R ι`. -/
theorem IsCellularWith.of_central_involution {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] {ι : A ≃ₐ[R] Aᵐᵒᵖ} (h2 : IsUnit (2 : R)) {z : A} (hz_sq : z * z = 1)
    (hz_comm : ∀ a : A, z * a = a * z) (hz_ι : (ι z).unop = z)
    (hplus : IsCellularWith R
      ((show IsIdempotentElem ((↑h2.unit⁻¹ : R) • (1 + z)) by
          set half : R := ↑h2.unit⁻¹
          have h2h : (2 : R) * half = 1 := h2.mul_val_inv
          change (half • (1 + z)) * (half • (1 + z)) = half • (1 + z)
          have hsq : (1 + z) * (1 + z) = (2 : R) • (1 + z) := by
            simp [add_mul, mul_add, hz_sq, two_smul]; abel
          rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul]
          congr 1; linear_combination half * h2h).cornerAntiInvolution ι
        (by simp [map_smul, hz_ι])))
    (hminus : IsCellularWith R
      ((show IsIdempotentElem ((↑h2.unit⁻¹ : R) • (1 - z)) by
          set half : R := ↑h2.unit⁻¹
          have h2h : (2 : R) * half = 1 := h2.mul_val_inv
          change (half • (1 - z)) * (half • (1 - z)) = half • (1 - z)
          have hsq : (1 - z) * (1 - z) = (2 : R) • (1 - z) := by
            simp [sub_mul, mul_sub, hz_sq, two_smul]; abel
          rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul]
          congr 1; linear_combination half * h2h).cornerAntiInvolution ι
        (by simp [map_smul, hz_ι]))) :
    IsCellularWith R ι := by
  set half : R := ↑h2.unit⁻¹
  have h2h : (2 : R) * half = 1 := h2.mul_val_inv
  refine IsCellularWith.of_central_orthogonal_pair _ _ ?_ ?_ ?_ ?_ _ _ hplus hminus
  · rw [smul_mul_assoc, mul_smul_comm, show (1 + z) * (1 - z) = (0 : A) by
      simp only [add_mul, mul_sub, one_mul, mul_one, hz_sq]; abel]
    simp
  · rw [← smul_add, add_add_sub_cancel, ← two_smul R (1 : A), smul_smul, mul_comm, h2h, one_smul]
  · intro a; rw [smul_mul_assoc, mul_smul_comm]; congr 1; rw [add_mul, mul_add, one_mul, mul_one,
      hz_comm a]
  · intro a; rw [smul_mul_assoc, mul_smul_comm]; congr 1; rw [sub_mul, mul_sub, one_mul, mul_one,
      hz_comm a]

/-! ### 2. Division-Algebra Dimension Obstruction and Twisted `2 × 2` Matrix Cellularity -/

/-- **Division-algebra cellularity obstruction**: every finite-dimensional division algebra `D` over
a field `K` that is cellular over `K` has `Module.finrank K D = 1` (so no proper finite field or
division-ring extension of `K` admits a `K`-cellular basis). -/
theorem IsCellularAlgebra.finrank_eq_one_of_divisionRing {K : Type u} {D : Type v} [Field K]
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] (h : IsCellularAlgebra K D) :
    Module.finrank K D = 1 := by
  classical
  rw [isCellularAlgebra_def] at h
  obtain ⟨Λ, _, M, _, ⟨c⟩⟩ := h
  let c₁ := c.pruneEmpty
  let Λ' := {μ : Λ // Nonempty (M μ)}
  let Idx := Σ μ : Λ', M μ.1 × M μ.1
  have hFinIdx : Finite Idx := Module.Finite.finite_basis c₁.basis
  have hneIdx : Nonempty Idx := by
    by_contra! hE
    have h10 : (1 : D) = 0 := c₁.basis.repr.injective (Subsingleton.elim _ _)
    exact one_ne_zero h10
  let s₀ : ∀ μ : Λ', M μ.1 := fun μ ↦ Classical.choice μ.2
  have hinj : Function.Injective (fun μ : Λ' ↦ (⟨μ, s₀ μ, s₀ μ⟩ : Idx)) :=
    fun _ _ heq ↦ congrArg Sigma.fst heq
  have hFinΛ' : Finite Λ' := Finite.of_injective _ hinj
  let _ : Fintype Λ' := Fintype.ofFinite Λ'
  let _ : Fintype Idx := Sigma.instFintype
  have hneΛ' : (Finset.univ : Finset Λ').Nonempty :=
    let ⟨⟨μ, _⟩⟩ := hneIdx; ⟨μ, Finset.mem_univ μ⟩
  obtain ⟨μ₀, hmin⟩ := (Finset.univ : Finset Λ').exists_minimal hneΛ'
  have hnot_lt (ν : Λ') : ¬ ν < μ₀ := fun hlt ↦
    lt_irrefl μ₀ (lt_of_le_of_lt (hmin.2 (Finset.mem_univ ν) hlt.le) hlt)
  have hbot : span K (c₁.basis '' {i : Idx | i.1 < μ₀}) = ⊥ := by
    suffices hE : {i : Idx | i.1 < μ₀} = ∅ by simp [hE]
    ext ⟨ν, _⟩; simp [hnot_lt ν]
  let b₀ : D := c₁.basis ⟨μ₀, s₀ μ₀, s₀ μ₀⟩
  have hb₀ : b₀ ≠ 0 := c₁.basis.ne_zero _
  have htop : (⊤ : Submodule K D) ≤
      span K (Set.range fun u : M μ₀.1 ↦ c₁.basis ⟨μ₀, u, s₀ μ₀⟩) := by
    intro d _
    obtain ⟨r, hr⟩ := c₁.exists_mul_basis (d * b₀⁻¹) μ₀ (s₀ μ₀)
    have hmul := hr (s₀ μ₀)
    rw [hbot, mem_bot, sub_eq_zero] at hmul
    have hd : (d * b₀⁻¹) * b₀ = d := by rw [mul_assoc, inv_mul_cancel₀ hb₀, mul_one]
    rw [← hd, show (d * b₀⁻¹) * b₀ = ∑ u : M μ₀.1, r u • c₁.basis ⟨μ₀, u, s₀ μ₀⟩ from hmul]
    exact sum_mem fun u _ ↦ smul_mem _ _ (subset_span ⟨u, rfl⟩)
  have hle_m : Module.finrank K D ≤ Fintype.card (M μ₀.1) := by
    have h1 : Module.finrank K D = Module.finrank K (⊤ : Submodule K D) :=
      (LinearEquiv.ofTop ⊤ rfl).finrank_eq.symm
    rw [h1]
    exact (Submodule.finrank_mono htop).trans
      ((finrank_span_le_card _).trans (by rw [Set.toFinset_card]; exact Fintype.card_range_le _))
  have hm_sq : Fintype.card (M μ₀.1) * Fintype.card (M μ₀.1) ≤ Module.finrank K D := by
    rw [Module.finrank_eq_card_basis c₁.basis, Fintype.card_sigma]
    have hterm : Fintype.card (M μ₀.1 × M μ₀.1) ≤
        ∑ μ : Λ', Fintype.card (M μ.1 × M μ.1) :=
      Finset.single_le_sum (f := fun μ : Λ' ↦ Fintype.card (M μ.1 × M μ.1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ μ₀)
    simpa [Fintype.card_prod] using hterm
  have hm_pos : 0 < Fintype.card (M μ₀.1) := @Fintype.card_pos _ _ μ₀.2
  have hm_eq : Fintype.card (M μ₀.1) = 1 := by nlinarith
  have hge1 : 1 ≤ Module.finrank K D := by simpa [hm_eq] using hm_sq
  have hle1 : Module.finrank K D ≤ 1 := by simpa [hm_eq] using hle_m
  omega

/-- Over `ℝ`, the proper field extension `ℂ` is **not** a cellular algebra. -/
theorem not_isCellularAlgebra_real_complex : ¬ IsCellularAlgebra ℝ ℂ := fun h ↦ by
  have h1 := h.finrank_eq_one_of_divisionRing
  rw [Complex.finrank_real_complex] at h1
  omega

end CellularAlgebra

namespace Matrix

open TauCeti

/-- Conjugated-transpose anti-involution `X ↦ op ((Xᵀ).submatrix (swap 0 1) (swap 0 1))` on
`Matrix (Fin 2) (Fin 2) R`, swapping the diagonal entries `X 0 0 ↔ X 1 1` and fixing `X 0 1` and
`X 1 0`. -/
noncomputable def offDiagSwapAntiInvolution (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) R ≃ₐ[R] (Matrix (Fin 2) (Fin 2) R)ᵐᵒᵖ :=
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let fLin : Matrix (Fin 2) (Fin 2) R ≃ₗ[R] Matrix (Fin 2) (Fin 2) R :=
    { toFun := fun X ↦ X.transpose.submatrix σ σ
      invFun := fun X ↦ X.transpose.submatrix σ σ
      map_add' := fun _ _ ↦ Matrix.ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Matrix.ext fun _ _ ↦ rfl
      left_inv := fun X ↦ Matrix.ext fun i j ↦ by simp [σ]
      right_inv := fun X ↦ Matrix.ext fun i j ↦ by simp [σ] }
  AlgEquiv.ofLinearEquiv (fLin.trans (MulOpposite.opLinearEquiv R))
    (MulOpposite.unop_injective <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [fLin, σ])
    (fun X Y ↦ MulOpposite.unop_injective <| by
      change ((X * Y).transpose).submatrix σ σ =
        Y.transpose.submatrix σ σ * X.transpose.submatrix σ σ
      rw [Matrix.transpose_mul, ← Matrix.submatrix_mul_equiv _ _ _ σ _])

@[simp, grind =]
theorem unop_offDiagSwapAntiInvolution_apply {R : Type*} [CommRing R]
    (X : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    ((offDiagSwapAntiInvolution R X).unop : Matrix (Fin 2) (Fin 2) R) i j =
      X (Equiv.swap 0 1 j) (Equiv.swap 0 1 i) := by rfl

/-- Single-cell `2 × 2` Graham--Lehrer `CellularBasis` on `Matrix (Fin 2) (Fin 2) R` for
`Matrix.offDiagSwapAntiInvolution R`, sending `(p, q)` to `Matrix.single p (swap 0 1 q) 1`. -/
noncomputable def offDiagSwapCellularBasis (R : Type*) [CommRing R] :
    CellularBasis R (Matrix (Fin 2) (Fin 2) R) (fun _ : Unit ↦ Fin 2) :=
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let eIdx : Fin 2 × Fin 2 ≃ Σ _ : Unit, Fin 2 × Fin 2 :=
    { toFun := fun ⟨i, j⟩ ↦ ⟨(), i, σ j⟩
      invFun := fun ⟨_, p, q⟩ ↦ ⟨p, σ q⟩
      left_inv := fun ⟨i, j⟩ ↦ by simp [σ]
      right_inv := fun ⟨(), p, q⟩ ↦ by simp [σ] }
  let bStd : Basis (Fin 2 × Fin 2) R (Matrix (Fin 2) (Fin 2) R) :=
    Matrix.stdBasis R (Fin 2) (Fin 2)
  have hb (p q : Fin 2) :
      (bStd.reindex eIdx) ⟨(), p, q⟩ = Matrix.single p (σ q) (1 : R) := by
    rw [Basis.reindex_apply]
    change Matrix.stdBasis R (Fin 2) (Fin 2) (p, σ q) = _
    rw [Matrix.stdBasis_eq_single]
  { basis := bStd.reindex eIdx
    antiInvolution := offDiagSwapAntiInvolution R
    unop_antiInvolution_basis := fun _ p q ↦ by
      rw [hb p q, hb q p]
      ext i j
      fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;> simp [σ]
    exists_mul_basis := fun X _ p ↦ ⟨fun u ↦ X u p, fun q ↦ by
      suffices hmul : X * (bStd.reindex eIdx) ⟨(), p, q⟩ =
          ∑ u : Fin 2, X u p • (bStd.reindex eIdx) ⟨(), u, q⟩ by
        rw [hmul, sub_self]; exact zero_mem _
      rw [hb p q, Finset.sum_congr rfl fun u _ ↦ by rw [hb u q]]
      ext i j
      fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
        simp [σ, Matrix.mul_apply, Matrix.single_apply]⟩ }

end Matrix

/-! ### 3. Unconditional Integral Cellularity for `D₂` and `D₄` and General Dihedral Algebras -/

namespace DihedralGroup

open TauCeti CellularAlgebra

/-- Unconditional integral `CellularBasis` of `MonoidAlgebra R (DihedralGroup 1)` (`D₂` of order
`2`) over any commutative ring `R`, with cells `c₀ = 1 + sr 0` and `c₁ = 1`. -/
noncomputable def cellularBasisOne (R : Type*) [CommRing R] :
    CellularBasis R (MonoidAlgebra R (DihedralGroup 1)) (fun _ : Fin 2 ↦ Unit) :=
  let s : MonoidAlgebra R (DihedralGroup 1) := MonoidAlgebra.single (sr 0) 1
  have hs_sq : s * s = 1 := by
    dsimp only [s]
    rw [MonoidAlgebra.single_mul_single, sr_mul_sr, sub_self, mul_one, r_zero,
      ← MonoidAlgebra.one_def]
  have hsr_ne : sr (0 : ZMod 1) ≠ 1 := by decide
  have ha_exp (a : MonoidAlgebra R (DihedralGroup 1)) :
      a = a.coeff (r 0) • (1 : MonoidAlgebra R (DihedralGroup 1)) + a.coeff (sr 0) • s := by
    refine MonoidAlgebra.ext <| Finsupp.ext fun g ↦ ?_
    rcases g with i | i <;> rw [Subsingleton.elim i 0]
    · simp [s, MonoidAlgebra.one_def, hsr_ne.symm]
    · simp [s, MonoidAlgebra.one_def, hsr_ne]
  let bVec : Fin 2 → MonoidAlgebra R (DihedralGroup 1) := ![1 + s, 1]
  let φ : ((Σ _ : Fin 2, Unit × Unit) →₀ R) ≃ₗ[R] MonoidAlgebra R (DihedralGroup 1) :=
    LinearEquiv.ofLinearMap
      (Finsupp.linearCombination R fun idx ↦ bVec idx.1)
      { toFun := fun a ↦
          Finsupp.single ⟨0, (), ()⟩ (a.coeff (sr 0)) +
            Finsupp.single ⟨1, (), ()⟩ (a.coeff (r 0) - a.coeff (sr 0))
        map_add' := fun a b ↦ Finsupp.ext fun ⟨m, ⟨⟩, ⟨⟩⟩ ↦ by
          fin_cases m <;> simp; ring
        map_smul' := fun r a ↦ Finsupp.ext fun ⟨m, ⟨⟩, ⟨⟩⟩ ↦ by
          fin_cases m <;> simp; ring }
      (LinearMap.ext fun a ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          map_add, Finsupp.linearCombination_single, bVec, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        conv_rhs => rw [ha_exp a]
        simp only [smul_add, sub_smul]; abel)
      (LinearMap.ext fun f ↦ Finsupp.ext fun ⟨m, ⟨⟩, ⟨⟩⟩ ↦ by
        have hf : f = f ⟨0, (), ()⟩ • Finsupp.single ⟨0, (), ()⟩ 1 +
            f ⟨1, (), ()⟩ • Finsupp.single ⟨1, (), ()⟩ 1 := by
          ext ⟨k, _, _⟩; fin_cases k <;> simp
        conv_lhs => rw [hf]
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          map_add, map_smul, Finsupp.linearCombination_single, bVec, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
        have hsr_one : (1 : MonoidAlgebra R (DihedralGroup 1)).coeff (sr 0) = 0 := by
          rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
            ite_eq_right hsr_ne.symm]
        have hr_one : (1 : MonoidAlgebra R (DihedralGroup 1)).coeff 1 = 1 :=
          MonoidAlgebra.coeff_one_one
        have hsr_s : s.coeff (sr 0) = 1 := by simp [s]
        have hr_s : s.coeff 1 = 0 := by simp [s, hsr_ne]
        fin_cases m <;> simp [hsr_one, hr_one, hsr_s, hr_s])
  have hb (m : Fin 2) (u v : Unit) : (Basis.ofRepr φ.symm) ⟨m, u, v⟩ = bVec m := by
    cases u; cases v; change φ (Finsupp.single ⟨m, (), ()⟩ 1) = bVec m; simp [φ]
  have hFin2 (m : Fin 2) : m = 0 ∨ m = 1 := by fin_cases m <;> decide
  { basis := Basis.ofRepr φ.symm
    antiInvolution := PaperLib.MonoidAlgebra.invOpEquiv R (DihedralGroup 1)
    unop_antiInvolution_basis := fun m u v ↦ by
      rw [hb m u v]
      rcases hFin2 m with rfl | rfl <;>
        dsimp only [bVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      · have hs_inv : (PaperLib.MonoidAlgebra.invOpEquiv R (DihedralGroup 1) s).unop = s := by
          dsimp only [s]; rw [PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_sr]
        rw [map_add, MulOpposite.unop_add, map_one, MulOpposite.unop_one, hs_inv]
      · simp
    exists_mul_basis := fun a m u ↦ by
      rcases hFin2 m with rfl | rfl
      · refine ⟨fun _ ↦ a.coeff (r 0) + a.coeff (sr 0), fun v ↦ ?_⟩
        rw [Finset.univ_unique, Finset.sum_singleton, hb 0 u v]
        dsimp only [bVec, Matrix.cons_val_zero]
        have hmul : a * (1 + s) = (a.coeff (r 0) + a.coeff (sr 0)) • (1 + s) := by
          conv_lhs => arg 1; rw [ha_exp a]
          simp only [add_mul, mul_add, smul_mul_assoc, one_mul, mul_one, hs_sq, smul_add, add_smul]
          abel
        rw [hmul, sub_self]; exact zero_mem _
      · refine ⟨fun _ ↦ a.coeff (r 0) - a.coeff (sr 0), fun v ↦ ?_⟩
        rw [Finset.univ_unique, Finset.sum_singleton, hb 1 u v]
        dsimp only [bVec, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [mul_one]
        have hdiff : a - (a.coeff (r 0) - a.coeff (sr 0)) •
            (1 : MonoidAlgebra R (DihedralGroup 1)) = a.coeff (sr 0) • (1 + s) := by
          conv_lhs => arg 1; rw [ha_exp a]
          simp only [sub_smul, smul_add]; abel
        rw [hdiff, show 1 + s = (Basis.ofRepr φ.symm) ⟨0, (), ()⟩ from (hb 0 () ()).symm]
        exact smul_mem _ _ (subset_span ⟨⟨0, (), ()⟩, Fin.zero_lt_one, rfl⟩) }

/-- Unconditional integral `CellularBasis` of `MonoidAlgebra R (DihedralGroup 2)` (Klein four group
`D₄ = V₄`) over any commutative ring `R`, with `1 × 1` cells `x y`, `x`, `y`, `1` where
`x = r 1 - 1` and `y = sr 0 - 1`. -/
noncomputable def cellularBasisTwo (R : Type*) [CommRing R] :
    CellularBasis R (MonoidAlgebra R (DihedralGroup 2)) (fun _ : Fin 4 ↦ Unit) :=
  let r1 : MonoidAlgebra R (DihedralGroup 2) := MonoidAlgebra.single (r 1) 1
  let s0 : MonoidAlgebra R (DihedralGroup 2) := MonoidAlgebra.single (sr 0) 1
  let s1 : MonoidAlgebra R (DihedralGroup 2) := MonoidAlgebra.single (sr 1) 1
  let x : MonoidAlgebra R (DihedralGroup 2) := r1 - 1
  let y : MonoidAlgebra R (DihedralGroup 2) := s0 - 1
  have hr1_sq : r1 * r1 = 1 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    dsimp only [r1]
    rw [MonoidAlgebra.single_mul_single, r_mul_r, h11, mul_one, r_zero, ← MonoidAlgebra.one_def]
  have hs0_sq : s0 * s0 = 1 := by
    dsimp only [s0]
    rw [MonoidAlgebra.single_mul_single, sr_mul_sr, sub_self, mul_one, r_zero,
      ← MonoidAlgebra.one_def]
  have hrs_eq : r1 * s0 = s1 := by
    have h01 : (0 : ZMod 2) - 1 = 1 := by decide
    dsimp only [r1, s0, s1]; rw [MonoidAlgebra.single_mul_single, r_mul_sr, h01, mul_one]
  have hrs_comm : s0 * r1 = r1 * s0 := by
    rw [hrs_eq]; dsimp only [s0, r1, s1]
    rw [MonoidAlgebra.single_mul_single, sr_mul_r, zero_add, mul_one]
  have hx_sq : x * x = (-2 : R) • x := by
    simp only [x, sub_mul, mul_sub, hr1_sq, mul_one, one_mul, neg_smul, two_smul, smul_sub]; abel
  have hy_sq : y * y = (-2 : R) • y := by
    simp only [y, sub_mul, mul_sub, hs0_sq, mul_one, one_mul, neg_smul, two_smul, smul_sub]; abel
  have hxy_comm : y * x = x * y := by
    simp only [x, y, sub_mul, mul_sub, mul_one, one_mul, hrs_comm]; abel
  let bVec : Fin 4 → MonoidAlgebra R (DihedralGroup 2) := ![x * y, x, y, 1]
  have hxy_expand : x * y = s1 - r1 - s0 + 1 := by
    simp only [x, y, sub_mul, mul_sub, mul_one, one_mul, hrs_eq]; abel
  have hr1_ne : (r (1 : ZMod 2)) ≠ 1 := by decide
  have hs0_ne : (sr (0 : ZMod 2)) ≠ 1 := by decide
  have hs1_ne : (sr (1 : ZMod 2)) ≠ 1 := by decide
  have hr1_s0 : r (1 : ZMod 2) ≠ sr 0 := by decide
  have hr1_s1 : r (1 : ZMod 2) ≠ sr 1 := by decide
  have hs0_s1 : sr (0 : ZMod 2) ≠ sr 1 := by decide
  have ha_exp (a : MonoidAlgebra R (DihedralGroup 2)) : a = a.coeff (sr 1) • (x * y) +
      (a.coeff (r 1) + a.coeff (sr 1)) • x + (a.coeff (sr 0) + a.coeff (sr 1)) • y +
      (a.coeff (r 0) + a.coeff (r 1) + a.coeff (sr 0) + a.coeff (sr 1)) •
        (1 : MonoidAlgebra R (DihedralGroup 2)) := by
    rw [hxy_expand]
    have hexpr : a.coeff (sr 1) • (s1 - r1 - s0 + 1) +
        (a.coeff (r 1) + a.coeff (sr 1)) • (r1 - 1) +
        (a.coeff (sr 0) + a.coeff (sr 1)) • (s0 - 1) +
        (a.coeff (r 0) + a.coeff (r 1) + a.coeff (sr 0) + a.coeff (sr 1)) •
          (1 : MonoidAlgebra R (DihedralGroup 2)) =
        a.coeff (r 0) • (1 : MonoidAlgebra R (DihedralGroup 2)) + a.coeff (r 1) • r1 +
          a.coeff (sr 0) • s0 + a.coeff (sr 1) • s1 := by
      simp only [smul_add, smul_sub, add_smul]; abel
    dsimp only [x, y]; rw [hexpr]
    refine MonoidAlgebra.ext <| Finsupp.ext fun g ↦ ?_
    have hZMod2 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rcases g with i | i <;> rcases hZMod2 i with rfl | rfl <;>
      simp [r1, s0, s1, MonoidAlgebra.one_def, r_zero, hr1_ne, hr1_ne.symm, hs0_ne, hs1_ne,
        hr1_s0, hr1_s1, hs0_s1]
  let φ : ((Σ _ : Fin 4, Unit × Unit) →₀ R) ≃ₗ[R] MonoidAlgebra R (DihedralGroup 2) :=
    LinearEquiv.ofLinearMap
      (Finsupp.linearCombination R fun idx ↦ bVec idx.1)
      { toFun := fun a ↦
          Finsupp.single ⟨0, (), ()⟩ (a.coeff (sr 1)) +
          Finsupp.single ⟨1, (), ()⟩ (a.coeff (r 1) + a.coeff (sr 1)) +
          Finsupp.single ⟨2, (), ()⟩ (a.coeff (sr 0) + a.coeff (sr 1)) +
          Finsupp.single ⟨3, (), ()⟩
            (a.coeff (r 0) + a.coeff (r 1) + a.coeff (sr 0) + a.coeff (sr 1))
        map_add' := fun _ _ ↦ Finsupp.ext fun ⟨m, ⟨⟩, ⟨⟩⟩ ↦ by fin_cases m <;> simp <;> ring
        map_smul' := fun _ _ ↦ Finsupp.ext fun ⟨m, ⟨⟩, ⟨⟩⟩ ↦ by fin_cases m <;> simp }
      (LinearMap.ext fun a ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          map_add, Finsupp.linearCombination_single, bVec, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
        exact (ha_exp a).symm)
      (LinearMap.ext fun f ↦ Finsupp.ext fun ⟨m, ⟨⟩, ⟨⟩⟩ ↦ by
        have hf : f = f ⟨0, (), ()⟩ • Finsupp.single ⟨0, (), ()⟩ 1 +
            f ⟨1, (), ()⟩ • Finsupp.single ⟨1, (), ()⟩ 1 +
            f ⟨2, (), ()⟩ • Finsupp.single ⟨2, (), ()⟩ 1 +
            f ⟨3, (), ()⟩ • Finsupp.single ⟨3, (), ()⟩ 1 := by
          ext ⟨k, _, _⟩; fin_cases k <;> simp
        conv_lhs => rw [hf]
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          map_add, map_smul, Finsupp.linearCombination_single, one_smul, bVec,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          hxy_expand]
        fin_cases m <;> simp [x, y, r1, s0, s1, MonoidAlgebra.one_def, hr1_ne, hr1_ne.symm, hs0_ne,
          hs1_ne, hs1_ne.symm, hr1_s0, hr1_s0.symm, hr1_s1, hr1_s1.symm, hs0_s1, hs0_s1.symm])
  have hb (m : Fin 4) (u v : Unit) : (Basis.ofRepr φ.symm) ⟨m, u, v⟩ = bVec m := by
    cases u; cases v; change φ (Finsupp.single ⟨m, (), ()⟩ 1) = bVec m; simp [φ]
  have hFin4 (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> decide
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  have hinv_x : (PaperLib.MonoidAlgebra.invOpEquiv R (DihedralGroup 2) x).unop = x := by
    dsimp only [x, r1]
    rw [map_sub, MulOpposite.unop_sub, PaperLib.MonoidAlgebra.unop_invOpEquiv_single, map_one,
      MulOpposite.unop_one, inv_r, hneg1]
  have hinv_y : (PaperLib.MonoidAlgebra.invOpEquiv R (DihedralGroup 2) y).unop = y := by
    dsimp only [y, s0]
    rw [map_sub, MulOpposite.unop_sub, PaperLib.MonoidAlgebra.unop_invOpEquiv_single, map_one,
      MulOpposite.unop_one, inv_sr]
  { basis := Basis.ofRepr φ.symm
    antiInvolution := PaperLib.MonoidAlgebra.invOpEquiv R (DihedralGroup 2)
    unop_antiInvolution_basis := fun m u v ↦ by
      rw [hb m u v]
      rcases hFin4 m with rfl | rfl | rfl | rfl <;>
        dsimp only [bVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three]
      · rw [map_mul, MulOpposite.unop_mul, hinv_x, hinv_y, hxy_comm]
      · exact hinv_x
      · exact hinv_y
      · simp
    exists_mul_basis := fun a m u ↦ by
      let c0 := a.coeff (sr 1)
      let c1 := a.coeff (r 1) + a.coeff (sr 1)
      let c2 := a.coeff (sr 0) + a.coeff (sr 1)
      let c3 := a.coeff (r 0) + a.coeff (r 1) + a.coeff (sr 0) + a.coeff (sr 1)
      have ha : a = c0 • (x * y) + c1 • x + c2 • y +
          c3 • (1 : MonoidAlgebra R (DihedralGroup 2)) := ha_exp a
      have hx_xy : x * (x * y) = (-2 : R) • (x * y) := by rw [← mul_assoc, hx_sq, smul_mul_assoc]
      have hy_xy : y * (x * y) = (-2 : R) • (x * y) := by
        rw [← mul_assoc, hxy_comm, mul_assoc, hy_sq, mul_smul_comm]
      have hxy_xy : (x * y) * (x * y) = (4 : R) • (x * y) := by
        rw [mul_assoc x y, ← mul_assoc y x, hxy_comm, mul_assoc x y y, hy_sq, mul_smul_comm,
          mul_smul_comm, ← mul_assoc, hx_sq, smul_mul_assoc, smul_smul]; norm_num
      rcases hFin4 m with rfl | rfl | rfl | rfl
      · refine ⟨fun _ ↦ 4 * c0 - 2 * c1 - 2 * c2 + c3, fun v ↦ ?_⟩
        rw [Finset.univ_unique, Finset.sum_singleton, hb 0 u v]
        change a * (x * y) - (4 * c0 - 2 * c1 - 2 * c2 + c3) • (x * y) ∈ _
        have hmul : a * (x * y) = (4 * c0 - 2 * c1 - 2 * c2 + c3) • (x * y) := by
          conv_lhs => rw [ha]
          simp only [add_mul, smul_mul_assoc, hxy_xy, hx_xy, hy_xy, one_mul, smul_smul]
          module
        rw [hmul, sub_self]; exact zero_mem _
      · refine ⟨fun _ ↦ c3 - 2 * c1, fun v ↦ ?_⟩
        rw [Finset.univ_unique, Finset.sum_singleton, hb 1 u v]
        change a * x - (c3 - 2 * c1) • x ∈ _
        have hdiff : a * x - (c3 - 2 * c1) • x = (c2 - 2 * c0) • (x * y) := by
          have hxy_x : (x * y) * x = (-2 : R) • (x * y) := by
            rw [mul_assoc, hxy_comm, ← mul_assoc, hx_sq, smul_mul_assoc]
          conv_lhs => rw [ha]
          simp only [add_mul, smul_mul_assoc, hxy_x, hx_sq, hxy_comm, one_mul, smul_smul]; module
        rw [hdiff, show x * y = (Basis.ofRepr φ.symm) ⟨0, (), ()⟩ from (hb 0 () ()).symm]
        exact smul_mem _ _ (subset_span ⟨⟨0, (), ()⟩, by decide, rfl⟩)
      · refine ⟨fun _ ↦ c3 - 2 * c2, fun v ↦ ?_⟩
        rw [Finset.univ_unique, Finset.sum_singleton, hb 2 u v]
        change a * y - (c3 - 2 * c2) • y ∈ _
        have hdiff : a * y - (c3 - 2 * c2) • y = (c1 - 2 * c0) • (x * y) := by
          have hxy_y : (x * y) * y = (-2 : R) • (x * y) := by
            rw [mul_assoc, hy_sq, mul_smul_comm]
          conv_lhs => rw [ha]
          simp only [add_mul, smul_mul_assoc, hxy_y, hy_sq, one_mul, smul_smul]; module
        rw [hdiff, show x * y = (Basis.ofRepr φ.symm) ⟨0, (), ()⟩ from (hb 0 () ()).symm]
        exact smul_mem _ _ (subset_span ⟨⟨0, (), ()⟩, by decide, rfl⟩)
      · refine ⟨fun _ ↦ c3, fun v ↦ ?_⟩
        rw [Finset.univ_unique, Finset.sum_singleton, hb 3 u v]
        change a * 1 - c3 • 1 ∈ _
        have hdiff : a * 1 - c3 • (1 : MonoidAlgebra R (DihedralGroup 2)) =
            c0 • (x * y) + c1 • x + c2 • y := by
          rw [mul_one]; (conv_lhs => rw [ha]); module
        rw [hdiff, show x * y = (Basis.ofRepr φ.symm) ⟨0, (), ()⟩ from (hb 0 () ()).symm,
          show x = (Basis.ofRepr φ.symm) ⟨1, (), ()⟩ from (hb 1 () ()).symm,
          show y = (Basis.ofRepr φ.symm) ⟨2, (), ()⟩ from (hb 2 () ()).symm]
        exact add_mem (add_mem
          (smul_mem _ _ (subset_span ⟨⟨0, (), ()⟩, by decide, rfl⟩))
          (smul_mem _ _ (subset_span ⟨⟨1, (), ()⟩, by decide, rfl⟩)))
          (smul_mem _ _ (subset_span ⟨⟨2, (), ()⟩, by decide, rfl⟩)) }

private theorem pow_mod_eq_pow {R : Type*} [CommRing R] {n : ℕ} {ζ : R} (hζ : ζ ^ n = 1)
    (m : ℕ) : ζ ^ (m % n) = ζ ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [pow_add, pow_mul, hζ, one_pow, mul_one]

private theorem zmod_pow_add {R : Type*} [CommRing R] {n : ℕ} [NeZero n] {ζ : R}
    (hζ : ζ ^ n = 1) (a b : ZMod n) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq_pow hζ, pow_add]

private theorem zmod_pow_zero {R : Type*} [CommRing R] {n : ℕ} (ζ : R) :
    ζ ^ (0 : ZMod n).val = 1 := by simp

/-- **Cellularity of finite dihedral group algebras from a Fourier-orthogonal `n`-th root of
unity**: for any commutative ring `R` and `n ≥ 1` (`[NeZero n]`), if `(n : R)` is a unit and
`ζ : R` satisfies `ζ ^ n = 1` and `∀ m : ZMod n, m ≠ 0 → ∑ j : ZMod n, ζ ^ (m * j).val = 0`, then
`MonoidAlgebra R (DihedralGroup n)` is cellular with respect to group inversion
`PaperLib.MonoidAlgebra.invOpEquiv R (DihedralGroup n)`. -/
theorem isCellularWith_of_fourierRoot {R : Type u} [CommRing R] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) {ζ : R} (hζ_pow : ζ ^ n = 1)
    (hζ_sum : ∀ m : ZMod n, m ≠ 0 → ∑ j : ZMod n, ζ ^ (m * j).val = 0) :
    IsCellularWith R (PaperLib.MonoidAlgebra.invOpEquiv R (DihedralGroup n)) := by
  classical
  let ι : MonoidAlgebra R (DihedralGroup n) ≃ₐ[R] (MonoidAlgebra R (DihedralGroup n))ᵐᵒᵖ :=
    PaperLib.MonoidAlgebra.invOpEquiv R (DihedralGroup n)
  let nInv : R := ↑hn.unit⁻¹
  have hnn : (n : R) * nInv = 1 := hn.mul_val_inv
  let ψ : ZMod n → R := fun m ↦ ζ ^ m.val
  have hψ_add (a b : ZMod n) : ψ (a + b) = ψ a * ψ b := zmod_pow_add hζ_pow a b
  have hψ_zero : ψ 0 = 1 := zmod_pow_zero ζ
  let f : ZMod n → MonoidAlgebra R (DihedralGroup n) := fun k ↦
    nInv • ∑ j : ZMod n, ψ (-(k * j)) • MonoidAlgebra.single (r j) 1
  let s : MonoidAlgebra R (DihedralGroup n) := MonoidAlgebra.single (sr 0) 1
  have hs_sq : s * s = 1 := by
    dsimp only [s]
    rw [MonoidAlgebra.single_mul_single, sr_mul_sr, sub_self, mul_one, r_zero,
      ← MonoidAlgebra.one_def]
  have hr_mul_f (m k : ZMod n) : MonoidAlgebra.single (r m) (1 : R) * f k = ψ (k * m) • f k := by
    dsimp only [f]
    rw [mul_smul_comm, smul_smul, mul_comm (ψ (k * m)) nInv, ← smul_smul, Finset.mul_sum]
    conv_rhs => rw [Finset.smul_sum]
    refine congrArg (fun x : MonoidAlgebra R (DihedralGroup n) ↦ nInv • x)
      (Fintype.sum_equiv (Equiv.addLeft m) _ _ fun j ↦ ?_)
    rw [show (Equiv.addLeft m) j = m + j from rfl, mul_smul_comm, MonoidAlgebra.single_mul_single,
      one_mul, r_mul_r, smul_smul]
    congr 1; rw [← hψ_add, show k * m + -(k * (m + j)) = -(k * j) by ring]
  have hf_mul_r (k m : ZMod n) : f k * MonoidAlgebra.single (r m) (1 : R) = ψ (k * m) • f k := by
    have hcomm : f k * MonoidAlgebra.single (r m) 1 = MonoidAlgebra.single (r m) 1 * f k := by
      dsimp only [f]
      rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
      exact congrArg (fun x : MonoidAlgebra R (DihedralGroup n) ↦ nInv • x)
        (Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_mul_assoc, mul_smul_comm, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, r_mul_r, r_mul_r, add_comm j m, mul_comm 1 1])
    rw [hcomm, hr_mul_f]
  have hf_mul_f (k l : ZMod n) : f k * f l = if k = l then f k else 0 := by
    have hexp : f k * f l = (nInv * ∑ j : ZMod n, ψ ((l - k) * j)) • f l := by
      conv_lhs => dsimp only [f]
      rw [smul_mul_assoc, Finset.sum_mul]
      have hsum : ∑ j : ZMod n, (ψ (-(k * j)) • MonoidAlgebra.single (r j) 1) * f l =
          (∑ j : ZMod n, ψ ((l - k) * j)) • f l := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_mul_assoc, hr_mul_f, smul_smul, ← hψ_add,
            show -(k * j) + l * j = (l - k) * j by ring]
      rw [hsum, smul_smul]
    rw [hexp]
    split_ifs with hkl
    · subst hkl
      have hsum_one : ∑ j : ZMod n, ψ ((k - k) * j) = (n : R) := by
        simp [sub_self, hψ_zero, ZMod.card]
      rw [hsum_one, mul_comm, hnn, one_smul]
    · rw [hζ_sum (l - k) (sub_ne_zero.mpr (Ne.symm hkl)), mul_zero, zero_smul]
  have hsum_f : ∑ k : ZMod n, f k = 1 := by
    dsimp only [f]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hterm (j : ZMod n) : (∑ k : ZMod n, ψ (-(k * j)) • MonoidAlgebra.single (r j) (1 : R)) =
        if j = 0 then (n : R) • (1 : MonoidAlgebra R (DihedralGroup n)) else 0 := by
      rw [← Finset.sum_smul]
      split_ifs with hj
      · subst hj
        rw [MonoidAlgebra.one_def, ← DihedralGroup.one_def]
        simp only [mul_zero, neg_zero, hψ_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one, MonoidAlgebra.smul_single']
      · have h0 : ∑ k : ZMod n, ψ (-(k * j)) = 0 := by
          have heq : (∑ k : ZMod n, ψ (-(k * j))) = ∑ k : ZMod n, ζ ^ ((-j) * k).val :=
            Finset.sum_congr rfl fun k _ ↦ congrArg ψ (by ring)
          rw [heq]; exact hζ_sum (-j) (neg_ne_zero.mpr hj)
        rw [h0, zero_smul]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), smul_smul, mul_comm, hnn, one_smul]
  have hs_mul_f (k : ZMod n) : s * f k = f (-k) * s := by
    dsimp only [f]
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    refine congrArg (fun x : MonoidAlgebra R (DihedralGroup n) ↦ nInv • x)
      (Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun j ↦ ?_)
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    · congr 1; simp [Equiv.neg_apply]
    · simp only [s, Equiv.neg_apply, MonoidAlgebra.single_mul_single, sr_mul_r, r_mul_sr, mul_one,
        zero_add, zero_sub, neg_neg]
  have hinv_f (k : ZMod n) : (ι (f k)).unop = f (-k) := by
    have hunop : (ι (f k)).unop =
        nInv • ∑ j : ZMod n, ψ (-(k * j)) • MonoidAlgebra.single (r (-j)) 1 := by
      let g : MonoidAlgebra R (DihedralGroup n) →ₗ[R] MonoidAlgebra R (DihedralGroup n) :=
        (MulOpposite.opLinearEquiv R).symm.toLinearMap.comp ι.toLinearMap
      change g (f k) = _
      have hterm (j : ZMod n) : g (ψ (-(k * j)) • MonoidAlgebra.single (r j) 1) =
          ψ (-(k * j)) • MonoidAlgebra.single (r (-j)) 1 := by
        change (ι (ψ (-(k * j)) • MonoidAlgebra.single (r j) 1)).unop = _
        rw [map_smul, MulOpposite.unop_smul, PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_r]
      dsimp only [f]
      rw [map_smul, map_sum]
      exact congrArg (fun x : MonoidAlgebra R (DihedralGroup n) ↦ nInv • x)
        (Finset.sum_congr rfl fun j _ ↦ hterm j)
    rw [hunop]
    dsimp only [f]
    refine congrArg (fun x : MonoidAlgebra R (DihedralGroup n) ↦ nInv • x)
      (Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun j ↦ ?_)
    simp
  have hinv_s : (ι s).unop = s := by
    dsimp only [s]; rw [PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_sr]
  have hsr_ne_r (a b : ZMod n) : sr a ≠ r b := by rintro h; cases h
  have hcoeff_smul (c : R) (x : MonoidAlgebra R (DihedralGroup n)) (g : DihedralGroup n) :
      (c • x).coeff g = c * x.coeff g := rfl
  have hcoeff_f_r0 (k : ZMod n) : (f k).coeff (r 0) = nInv := by
    dsimp only [f]
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single 0]
    · simp [hψ_zero]
    · intro j _ hj
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, ite_eq_right (fun h ↦ hj (r.inj h)), mul_zero]
    · simp
  have hcoeff_f_sr0 (k : ZMod n) : (f k).coeff (sr 0) = 0 := by
    dsimp only [f]
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_zero]
    · rw [mul_zero]
    · intro j _
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, ite_eq_right (fun h ↦ (hsr_ne_r 0 j) h.symm), mul_zero]
  have hfs_eq (k : ZMod n) :
      f k * s = nInv • ∑ j : ZMod n, ψ (-(k * j)) • MonoidAlgebra.single (sr (-j)) 1 := by
    dsimp only [f]
    rw [smul_mul_assoc, Finset.sum_mul]
    refine congrArg (fun x : MonoidAlgebra R (DihedralGroup n) ↦ nInv • x)
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [smul_mul_assoc, show MonoidAlgebra.single (r j) (1 : R) * s =
        MonoidAlgebra.single (sr (-j)) 1 by
      dsimp only [s]; rw [MonoidAlgebra.single_mul_single, r_mul_sr, zero_sub, mul_one]]
  have hcoeff_fs_r0 (k : ZMod n) : (f k * s).coeff (r 0) = 0 := by
    rw [hfs_eq, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_zero]
    · rw [mul_zero]
    · intro j _
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, ite_eq_right (fun h ↦ hsr_ne_r (-j) 0 h), mul_zero]
  have hcoeff_fs_sr0 (k : ZMod n) : (f k * s).coeff (sr 0) = nInv := by
    rw [hfs_eq, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single 0]
    · simp [hψ_zero]
    · intro j _ hj
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, ite_eq_right (fun h ↦ hj (neg_eq_zero.mp (sr.inj h))), mul_zero]
    · simp
  have hf_mul_any (k : ZMod n) (x : MonoidAlgebra R (DihedralGroup n)) :
      ∃ α β : R, f k * x = α • f k + β • (f k * s) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add x₁ x₂ hx₁ hx₂ =>
      obtain ⟨α₁, β₁, h₁⟩ := hx₁; obtain ⟨α₂, β₂, h₂⟩ := hx₂
      exact ⟨α₁ + α₂, β₁ + β₂, by rw [mul_add, h₁, h₂, add_smul, add_smul]; abel⟩
    | single g c =>
      rcases g with j | j
      · refine ⟨c * ψ (k * j), 0, ?_⟩
        rw [show MonoidAlgebra.single (r j) c = c • MonoidAlgebra.single (r j) (1 : R) by simp,
          mul_smul_comm, hf_mul_r, smul_smul, zero_smul, add_zero]
      · refine ⟨0, c * ψ (-(k * j)), ?_⟩
        have hsr : MonoidAlgebra.single (sr j) c =
            c • (MonoidAlgebra.single (r (-j)) (1 : R) * s) := by
          dsimp only [s]
          rw [MonoidAlgebra.single_mul_single, r_mul_sr, zero_sub, neg_neg, mul_one,
            MonoidAlgebra.smul_single', mul_one]
        rw [hsr, mul_smul_comm, ← mul_assoc, hf_mul_r, smul_mul_assoc, smul_smul, zero_smul,
          zero_add, mul_neg]
  let OrbitIdx := {k : ZMod n // k.val ≤ (-k).val}
  let ε : OrbitIdx → MonoidAlgebra R (DihedralGroup n) :=
    fun o ↦ if o.1 = -o.1 then f o.1 else f o.1 + f (-o.1)
  have he (o : OrbitIdx) : IsIdempotentElem (ε o) := by
    dsimp only [IsIdempotentElem, ε]
    split_ifs with ho
    · simp only [hf_mul_f, ↓reduceIte]
    · have hne' : -o.1 ≠ o.1 := Ne.symm ho
      simp only [add_mul, mul_add, hf_mul_f, ↓reduceIte, ho, hne', add_zero, zero_add]
  have horth : Pairwise fun o₁ o₂ : OrbitIdx ↦ ε o₁ * ε o₂ = 0 := by
    intro o₁ o₂ hne
    have h12 : o₁.1 ≠ o₂.1 := fun h ↦ hne (Subtype.ext h)
    have h12_neg : o₁.1 ≠ -o₂.1 := fun h ↦ by
      have hle1 : (-o₂.1).val ≤ o₂.1.val := by simpa [h] using o₁.2
      exact hne (Subtype.ext (h.trans (ZMod.val_injective n (le_antisymm hle1 o₂.2))))
    have h21_neg : -o₁.1 ≠ o₂.1 := fun h ↦ h12_neg (by rw [← h, neg_neg])
    have hneg_ne : -o₁.1 ≠ -o₂.1 := fun h ↦ h12 (neg_inj.mp h)
    dsimp only [ε]
    split_ifs <;>
      simp only [add_mul, mul_add, hf_mul_f, h12, h12_neg, h21_neg, hneg_ne, ↓reduceIte, add_zero]
  have hsum : ∑ o : OrbitIdx, ε o = 1 := by
    have hsub : (∑ o : OrbitIdx, ε o) =
        ∑ k ∈ Finset.univ.filter (fun k : ZMod n ↦ k.val ≤ (-k).val),
          (if k = -k then f k else f k + f (-k)) :=
      (Finset.sum_subtype (Finset.univ.filter fun k : ZMod n ↦ k.val ≤ (-k).val)
        (fun x ↦ by simp) (fun k ↦ if k = -k then f k else f k + f (-k))).symm
    rw [hsub, Finset.sum_filter]
    have hsplit (k : ZMod n) :
        (if k.val ≤ (-k).val then (if k = -k then f k else f k + f (-k)) else 0) =
          (if k.val ≤ (-k).val then f k else 0) + (if k.val < (-k).val then f (-k) else 0) := by
      by_cases hle : k.val ≤ (-k).val
      · by_cases heq : k = -k
        · have hlt : ¬ k.val < (-k).val := by rw [← heq]; exact lt_irrefl _
          rw [ite_eq_left hle, ite_eq_left heq, ite_eq_left hle, ite_eq_right hlt, add_zero]
        · have hlt : k.val < (-k).val :=
            lt_of_le_of_ne hle (fun hv ↦ heq (ZMod.val_injective n hv))
          rw [ite_eq_left hle, ite_eq_right heq, ite_eq_left hle, ite_eq_left hlt]
      · have hlt : ¬ k.val < (-k).val := fun h ↦ hle h.le
        rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right hlt, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsecond : (∑ k : ZMod n, if k.val < (-k).val then f (-k) else 0) =
        ∑ k : ZMod n, if (-k).val < k.val then f k else 0 :=
      Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun k ↦ by simp [Equiv.neg_apply]
    rw [hsecond, ← Finset.sum_add_distrib]
    have hmerge (k : ZMod n) :
        (if k.val ≤ (-k).val then f k else 0) + (if (-k).val < k.val then f k else 0) = f k := by
      rcases le_or_gt k.val (-k).val with h | h
      · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
      · rw [ite_eq_right (not_le.mpr h), ite_eq_left h, zero_add]
    simp_rw [hmerge]
    exact hsum_f
  have hc (o : OrbitIdx) (a : MonoidAlgebra R (DihedralGroup n)) : ε o * a = a * ε o := by
    have hcomm_r (m : ZMod n) : ε o * MonoidAlgebra.single (r m) 1 =
        MonoidAlgebra.single (r m) 1 * ε o := by
      dsimp only [ε]; split_ifs <;> simp only [add_mul, mul_add, hr_mul_f, hf_mul_r]
    have hcomm_s : ε o * s = s * ε o := by
      dsimp only [ε]
      split_ifs with ho
      · conv_rhs => rw [hs_mul_f, ← ho]
      · rw [add_mul, mul_add, hs_mul_f, hs_mul_f, neg_neg, add_comm]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp [mul_add, add_mul, hx, hy]
    | single g c =>
      rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : R) by simp,
        mul_smul_comm, smul_mul_assoc]
      congr 1
      rcases g with m | m
      · exact hcomm_r m
      · have hsr : MonoidAlgebra.single (sr m) (1 : R) = s * MonoidAlgebra.single (r m) 1 := by
          dsimp only [s]; rw [MonoidAlgebra.single_mul_single, sr_mul_r, zero_add, mul_one]
        rw [hsr, ← mul_assoc, hcomm_s, mul_assoc, hcomm_r, ← mul_assoc]
  have hι (o : OrbitIdx) : (ι (ε o)).unop = ε o := by
    dsimp only [ε]
    split_ifs with ho
    · rw [hinv_f, ← ho]
    · rw [map_add, MulOpposite.unop_add, hinv_f, hinv_f, neg_neg, add_comm]
  refine IsCellularWith.of_orthogonal_central_idempotents ε he horth hsum hc hι fun o ↦ ?_
  by_cases ho : o.1 = -o.1
  · let k := o.1
    have he_eq : ε o = f k := ite_eq_left ho
    have hfk_s_comm : f k * s = s * f k := by rw [hs_mul_f, ← ho]
    have hfk_fk : f k * f k = f k := by rw [hf_mul_f, ite_eq_left rfl]
    have hmem_fk : f k ∈ Subsemigroup.corner (ε o) :=
      (Subsemigroup.mem_corner_iff (he o)).mpr ⟨by rw [he_eq, hfk_fk], by rw [he_eq, hfk_fk]⟩
    have hmem_fks : f k * s ∈ Subsemigroup.corner (ε o) :=
      (Subsemigroup.mem_corner_iff (he o)).mpr
        ⟨by rw [he_eq, ← mul_assoc, hfk_fk],
         by rw [he_eq, mul_assoc, ← hfk_s_comm, ← mul_assoc, hfk_fk]⟩
    let eFk : (he o).Corner := ⟨f k, hmem_fk⟩
    let eFks : (he o).Corner := ⟨f k * s, hmem_fks⟩
    let b0 : (he o).Corner := eFk + eFks
    let b1 : (he o).Corner := eFk
    have hks_sq : eFks * eFks = eFk := Subtype.ext <| by
      change (f k * s) * (f k * s) = f k
      rw [mul_assoc (f k) s (f k * s), ← mul_assoc s (f k) s, ← hfk_s_comm,
        mul_assoc (f k) s s, hs_sq, mul_one, hfk_fk]
    have hfk_sq : eFk * eFk = eFk := Subtype.ext hfk_fk
    have hfk_fks : eFk * eFks = eFks := Subtype.ext <| by
      change f k * (f k * s) = f k * s; rw [← mul_assoc, hfk_fk]
    have hfks_fk : eFks * eFk = eFks := Subtype.ext <| by
      change (f k * s) * f k = f k * s; rw [mul_assoc, ← hfk_s_comm, ← mul_assoc, hfk_fk]
    have hspan_corner (x : (he o).Corner) :
        x = ((n : R) * x.1.coeff (sr 0)) • b0 +
          ((n : R) * (x.1.coeff (r 0) - x.1.coeff (sr 0))) • b1 := by
      have hx_eq : x.1 = f k * x.1 := by rw [← he_eq, (he o).mul_corner_val]
      obtain ⟨α, β, hαβ⟩ := hf_mul_any k x.1
      have hx_val : x.1 = α • f k + β • (f k * s) := hx_eq.trans hαβ
      have hc_r0 : x.1.coeff (r 0) = α * nInv := by
        rw [hx_val, MonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_smul α (f k),
          hcoeff_smul β (f k * s), hcoeff_f_r0, hcoeff_fs_r0]; ring
      have hc_sr0 : x.1.coeff (sr 0) = β * nInv := by
        rw [hx_val, MonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_smul α (f k),
          hcoeff_smul β (f k * s), hcoeff_f_sr0, hcoeff_fs_sr0]; ring
      have hα : (n : R) * x.1.coeff (r 0) = α := by rw [hc_r0]; linear_combination α * hnn
      have hβ : (n : R) * x.1.coeff (sr 0) = β := by rw [hc_sr0]; linear_combination β * hnn
      apply Subtype.ext
      change x.1 = ((n : R) * x.1.coeff (sr 0)) • (f k + f k * s) +
        ((n : R) * (x.1.coeff (r 0) - x.1.coeff (sr 0))) • f k
      rw [mul_sub, hα, hβ, hx_val, smul_add, sub_smul]; abel
    let bVec : Fin 2 → (he o).Corner := ![b0, b1]
    let φ1 : ((Σ _ : Fin 2, Unit × Unit) →₀ R) ≃ₗ[R] (he o).Corner :=
      LinearEquiv.ofLinearMap
        (Finsupp.linearCombination R fun idx ↦ bVec idx.1)
        { toFun := fun x ↦
            Finsupp.single ⟨0, (), ()⟩ ((n : R) * x.1.coeff (sr 0)) +
              Finsupp.single ⟨1, (), ()⟩ ((n : R) * (x.1.coeff (r 0) - x.1.coeff (sr 0)))
          map_add' := fun x y ↦ Finsupp.ext fun ⟨m, ⟨⟩, ⟨⟩⟩ ↦ by
            fin_cases m <;> simp [IsIdempotentElem.Corner.val_add] <;> ring
          map_smul' := fun r x ↦ Finsupp.ext fun ⟨m, ⟨⟩, ⟨⟩⟩ ↦ by
            fin_cases m <;> simp [IsIdempotentElem.Corner.val_smul] <;> ring }
        (LinearMap.ext fun x ↦ by
          simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
            map_add, Finsupp.linearCombination_single, bVec, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          exact (hspan_corner x).symm)
        (LinearMap.ext fun g ↦ Finsupp.ext fun ⟨m, ⟨⟩, ⟨⟩⟩ ↦ by
          have hg : g = g ⟨0, (), ()⟩ • Finsupp.single ⟨0, (), ()⟩ 1 +
              g ⟨1, (), ()⟩ • Finsupp.single ⟨1, (), ()⟩ 1 := by
            ext ⟨j, _, _⟩; fin_cases j <;> simp
          conv_lhs => rw [hg]
          simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
            map_add, map_smul, Finsupp.linearCombination_single, bVec, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
          fin_cases m <;> dsimp only <;>
            simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
              Fin.zero_eta, Fin.mk_one, Fin.isValue]
          · have hb0s : b0.1.coeff (sr 0) = nInv := by
              change (f k + f k * s).coeff (sr 0) = nInv
              rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_f_sr0, hcoeff_fs_sr0,
                zero_add]
            have hb1s : b1.1.coeff (sr 0) = 0 := hcoeff_f_sr0 k
            simp [hb0s, hb1s]; linear_combination (g ⟨0, (), ()⟩) * hnn
          · have hb0d : b0.1.coeff 1 - b0.1.coeff (sr 0) = 0 := by
              change (f k + f k * s).coeff (r 0) - (f k + f k * s).coeff (sr 0) = 0
              simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_f_r0, hcoeff_fs_r0,
                hcoeff_f_sr0, hcoeff_fs_sr0, add_zero, zero_add, sub_self]
            have hb1d : b1.1.coeff 1 - b1.1.coeff (sr 0) = nInv := by
              change (f k).coeff (r 0) - (f k).coeff (sr 0) = nInv
              rw [hcoeff_f_r0, hcoeff_f_sr0, sub_zero]
            simp [hb0d, hb1d]; linear_combination (g ⟨1, (), ()⟩) * hnn)
    have hb (m : Fin 2) (u v : Unit) : (Basis.ofRepr φ1.symm) ⟨m, u, v⟩ = bVec m := by
      cases u; cases v; change φ1 (Finsupp.single ⟨m, (), ()⟩ 1) = bVec m; simp [φ1]
    let cCorner : CellularBasis R (he o).Corner (fun _ : Fin 2 ↦ Unit) :=
      { basis := Basis.ofRepr φ1.symm
        antiInvolution := (he o).cornerAntiInvolution ι (hι o)
        unop_antiInvolution_basis := fun m u v ↦ by
          rw [hb m u v]
          fin_cases m <;> dsimp only [bVec, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
            apply Subtype.ext <;> rw [IsIdempotentElem.unop_cornerAntiInvolution_val]
          · change (ι (f k + f k * s)).unop = f k + f k * s
            rw [map_add, MulOpposite.unop_add, map_mul, MulOpposite.unop_mul, hinv_f, hinv_s, ← ho,
              hfk_s_comm]
          · change (ι (f k)).unop = f k; rw [hinv_f, ← ho]
        exists_mul_basis := fun x m u ↦ by
          let β := (n : R) * x.1.coeff (sr 0)
          let γ := (n : R) * (x.1.coeff (r 0) - x.1.coeff (sr 0))
          have hx : x = β • b0 + γ • b1 := hspan_corner x
          have hb0_mul : b0 * b0 = (2 : R) • b0 := by
            simp only [b0, add_mul, mul_add, hfk_sq, hfk_fks, hfks_fk, hks_sq]; module
          have hb1_b0 : b1 * b0 = b0 := by simp [b0, b1, mul_add, hfk_sq, hfk_fks]
          have hb0_b1 : b0 * b1 = b0 := by simp [b0, b1, add_mul, hfk_sq, hfks_fk]
          fin_cases m <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
          · refine ⟨fun _ ↦ 2 * β + γ, fun v ↦ ?_⟩
            rw [Finset.univ_unique, Finset.sum_singleton, hb 0 u v]
            have hmul : x * b0 = (2 * β + γ) • b0 := Subtype.ext <| by
              have hx1 : x.1 = β • b0.1 + γ • b1.1 := congrArg Subtype.val hx
              have hm0 : b0.1 * b0.1 = (2 : R) • b0.1 := congrArg Subtype.val hb0_mul
              have hm1 : b1.1 * b0.1 = b0.1 := congrArg Subtype.val hb1_b0
              change x.1 * b0.1 = (2 * β + γ) • b0.1
              rw [hx1, add_mul, smul_mul_assoc, smul_mul_assoc, hm0, hm1]; module
            change x * b0 - (2 * β + γ) • b0 ∈ _
            rw [hmul, sub_self]; exact zero_mem _
          · refine ⟨fun _ ↦ γ, fun v ↦ ?_⟩
            rw [Finset.univ_unique, Finset.sum_singleton, hb 1 u v]
            have hdiff : x * b1 - γ • b1 = β • b0 := Subtype.ext <| by
              have hx1 : x.1 = β • b0.1 + γ • b1.1 := congrArg Subtype.val hx
              have hm0 : b0.1 * b1.1 = b0.1 := congrArg Subtype.val hb0_b1
              have hm1 : b1.1 * b1.1 = b1.1 := congrArg Subtype.val hfk_sq
              change x.1 * b1.1 - γ • b1.1 = β • b0.1
              rw [hx1, add_mul, smul_mul_assoc, smul_mul_assoc, hm0, hm1]; module
            change x * b1 - γ • b1 ∈ _
            rw [hdiff, show b0 = (Basis.ofRepr φ1.symm) ⟨0, (), ()⟩ from (hb 0 () ()).symm]
            exact smul_mem _ _ (subset_span ⟨⟨0, (), ()⟩, Fin.zero_lt_one, rfl⟩) }
    exact IsCellularWith.of_cellularBasis cCorner
  · let k := o.1
    have hne' : -k ≠ k := Ne.symm ho
    have he_eq : ε o = f k + f (-k) := ite_eq_right ho
    have hfk_fk : f k * f k = f k := by rw [hf_mul_f, ite_eq_left rfl]
    have hfnk_fnk : f (-k) * f (-k) = f (-k) := by rw [hf_mul_f, ite_eq_left rfl]
    have hfk_fnk : f k * f (-k) = 0 := by rw [hf_mul_f, ite_eq_right ho]
    have hfnk_fk : f (-k) * f k = 0 := by rw [hf_mul_f, ite_eq_right hne']
    have hmem_corner {y : MonoidAlgebra R (DihedralGroup n)}
        (hL : (f k + f (-k)) * y = y) (hR : y * (f k + f (-k)) = y) :
        y ∈ Subsemigroup.corner (ε o) :=
      (Subsemigroup.mem_corner_iff (he o)).mpr ⟨he_eq ▸ hL, he_eq ▸ hR⟩
    have hm00 : f k ∈ Subsemigroup.corner (ε o) :=
      hmem_corner (by rw [add_mul, hfk_fk, hfnk_fk, add_zero])
        (by rw [mul_add, hfk_fk, hfk_fnk, add_zero])
    have hm01 : f k * s ∈ Subsemigroup.corner (ε o) :=
      hmem_corner (by rw [add_mul, ← mul_assoc, hfk_fk, ← mul_assoc, hfnk_fk, zero_mul, add_zero])
        (by rw [mul_add, mul_assoc (f k) s (f k), hs_mul_f, ← mul_assoc, hfk_fnk, zero_mul,
          zero_add, mul_assoc (f k) s (f (-k)), hs_mul_f, neg_neg, ← mul_assoc, hfk_fk])
    have hm10 : s * f k ∈ Subsemigroup.corner (ε o) :=
      hmem_corner (by rw [add_mul, hs_mul_f, ← mul_assoc, hfk_fnk, zero_mul, ← mul_assoc,
          hfnk_fnk, zero_add, ← hs_mul_f])
        (by rw [mul_add, mul_assoc, hfk_fk, mul_assoc, hfk_fnk, mul_zero, add_zero])
    have hm11 : f (-k) ∈ Subsemigroup.corner (ε o) :=
      hmem_corner (by rw [add_mul, hfk_fnk, hfnk_fnk, zero_add])
        (by rw [mul_add, hfnk_fk, hfnk_fnk, zero_add])
    let E00 : (he o).Corner := ⟨f k, hm00⟩
    let E01 : (he o).Corner := ⟨f k * s, hm01⟩
    let E10 : (he o).Corner := ⟨s * f k, hm10⟩
    let E11 : (he o).Corner := ⟨f (-k), hm11⟩
    let toCornerFun : Matrix (Fin 2) (Fin 2) R → (he o).Corner :=
      fun M ↦ M 0 0 • E00 + M 0 1 • E01 + M 1 0 • E10 + M 1 1 • E11
    let ofCornerFun : (he o).Corner → Matrix (Fin 2) (Fin 2) R :=
      fun x ↦ Matrix.of ![![(n : R) * (f k * x.1).coeff (r 0),
          (n : R) * (f k * x.1).coeff (sr 0)],
        ![(n : R) * (f (-k) * x.1).coeff (sr 0),
          (n : R) * (f (-k) * x.1).coeff (r 0)]]
    have hfk_E : f k * f k = f k ∧ f k * (f k * s) = f k * s ∧
        f k * (s * f k) = 0 ∧ f k * f (-k) = 0 :=
      ⟨hfk_fk, by rw [← mul_assoc, hfk_fk],
        by rw [hs_mul_f, ← mul_assoc, hfk_fnk, zero_mul], hfk_fnk⟩
    have hfnk_E : f (-k) * f k = 0 ∧ f (-k) * (f k * s) = 0 ∧
        f (-k) * (s * f k) = s * f k ∧ f (-k) * f (-k) = f (-k) :=
      ⟨hfnk_fk, by rw [← mul_assoc, hfnk_fk, zero_mul],
        by rw [hs_mul_f, ← mul_assoc, hfnk_fnk], hfnk_fnk⟩
    have hleft_inv (M : Matrix (Fin 2) (Fin 2) R) : ofCornerFun (toCornerFun M) = M := by
      have hval : (toCornerFun M).1 =
          M 0 0 • f k + M 0 1 • (f k * s) + M 1 0 • (s * f k) + M 1 1 • f (-k) := rfl
      have h1 : f k * (toCornerFun M).1 = M 0 0 • f k + M 0 1 • (f k * s) := by
        rw [hval]
        simp only [mul_add, mul_smul_comm, hfk_E.1, hfk_E.2.1, hfk_E.2.2.1, hfk_E.2.2.2,
          smul_zero, add_zero]
      have h2 : f (-k) * (toCornerFun M).1 = M 1 0 • (f (-k) * s) + M 1 1 • f (-k) := by
        rw [hval]
        simp only [mul_add, mul_smul_comm, hfnk_E.1, hfnk_E.2.1, hfnk_E.2.2.1, hfnk_E.2.2.2,
          smul_zero, zero_add]
        rw [hs_mul_f]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [ofCornerFun, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]
      · rw [h1, MonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_smul (M 0 0) (f k),
          hcoeff_smul (M 0 1) (f k * s), hcoeff_f_r0, hcoeff_fs_r0]
        linear_combination M 0 0 * hnn
      · rw [h1, MonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_smul (M 0 0) (f k),
          hcoeff_smul (M 0 1) (f k * s), hcoeff_f_sr0, hcoeff_fs_sr0]
        linear_combination M 0 1 * hnn
      · rw [h2, MonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_smul (M 1 0) (f (-k) * s),
          hcoeff_smul (M 1 1) (f (-k)), hcoeff_fs_sr0, hcoeff_f_sr0]
        linear_combination M 1 0 * hnn
      · rw [h2, MonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_smul (M 1 0) (f (-k) * s),
          hcoeff_smul (M 1 1) (f (-k)), hcoeff_fs_r0, hcoeff_f_r0]
        linear_combination M 1 1 * hnn
    have hright_inv (x : (he o).Corner) : toCornerFun (ofCornerFun x) = x := by
      obtain ⟨m00, m01, h1⟩ := hf_mul_any k x.1
      obtain ⟨m11, m10, h2⟩ := hf_mul_any (-k) x.1
      have hx_sum : x.1 = m00 • f k + m01 • (f k * s) + m10 • (s * f k) + m11 • f (-k) := by
        have hmul : (f k + f (-k)) * x.1 = x.1 := by rw [← he_eq]; exact (he o).mul_corner_val x
        rw [add_mul, h1, h2, ← hs_mul_f] at hmul
        rw [← hmul]; abel
      let M : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![m00, m01], ![m10, m11]]
      have hxM : x = toCornerFun M := Subtype.ext hx_sum
      rw [hxM, hleft_inv]
    have htoCorner_mul (M N : Matrix (Fin 2) (Fin 2) R) :
        toCornerFun (M * N) = toCornerFun M * toCornerFun N := Subtype.ext <| by
      have he01_10 : (f k * s) * (s * f k) = f k := by
        rw [mul_assoc, ← mul_assoc s s, hs_sq, one_mul, hfk_fk]
      have he10_01 : (s * f k) * (f k * s) = f (-k) := by
        rw [hs_mul_f, mul_assoc (f (-k)) s (f k * s), ← mul_assoc s (f k) s, hs_mul_f,
          mul_assoc (f (-k)) s s, hs_sq, mul_one, hfnk_fnk]
      have he01_01 : (f k * s) * (f k * s) = 0 := by
        rw [mul_assoc (f k) s (f k * s), ← mul_assoc s (f k) s, hs_mul_f,
          mul_assoc (f (-k)) s s, hs_sq, mul_one, hfk_fnk]
      have he10_10 : (s * f k) * (s * f k) = 0 := by
        rw [hs_mul_f, mul_assoc (f (-k)) s (f (-k) * s), ← mul_assoc s (f (-k)) s, hs_mul_f,
          neg_neg, mul_assoc (f k) s s, hs_sq, mul_one, hfnk_fk]
      have he00_10 : f k * (s * f k) = 0 := hfk_E.2.2.1
      have he10_11 : (s * f k) * f (-k) = 0 := by rw [mul_assoc, hfk_fnk, mul_zero]
      have he01_00 : (f k * s) * f k = 0 := by
        rw [mul_assoc, hs_mul_f, ← mul_assoc, hfk_fnk, zero_mul]
      have he11_01 : f (-k) * (f k * s) = 0 := hfnk_E.2.1
      have he01_11 : (f k * s) * f (-k) = f k * s := by
        rw [mul_assoc, hs_mul_f, neg_neg, ← mul_assoc, hfk_fk]
      have he10_00 : (s * f k) * f k = s * f k := by rw [mul_assoc, hfk_fk]
      change (M * N) 0 0 • f k + (M * N) 0 1 • (f k * s) +
          (M * N) 1 0 • (s * f k) + (M * N) 1 1 • f (-k) =
        (M 0 0 • f k + M 0 1 • (f k * s) + M 1 0 • (s * f k) + M 1 1 • f (-k)) *
          (N 0 0 • f k + N 0 1 • (f k * s) + N 1 0 • (s * f k) + N 1 1 • f (-k))
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, hfk_E.1, hfk_E.2.1, he00_10,
        hfk_E.2.2.2, hfnk_E.1, he11_01, hfnk_E.2.2.1, hfnk_E.2.2.2, he01_10, he10_01, he01_01,
        he10_10, he10_11, he01_00, he01_11, he10_00, smul_zero, add_zero, zero_add, add_smul]
      module
    let φMat : Matrix (Fin 2) (Fin 2) R ≃ₐ[R] (he o).Corner :=
      AlgEquiv.ofAlgHom
        { toFun := toCornerFun
          map_one' := Subtype.ext <| by
            change (1 : R) • f k + (0 : R) • (f k * s) + (0 : R) • (s * f k) +
              (1 : R) • f (-k) = ε o
            simp [he_eq]
          map_mul' := htoCorner_mul
          map_zero' := Subtype.ext <| by dsimp only [toCornerFun]; simp
          map_add' := fun M N ↦ Subtype.ext <| by
            change (M 0 0 + N 0 0) • f k + (M 0 1 + N 0 1) • (f k * s) +
              (M 1 0 + N 1 0) • (s * f k) + (M 1 1 + N 1 1) • f (-k) =
              (M 0 0 • f k + M 0 1 • (f k * s) + M 1 0 • (s * f k) + M 1 1 • f (-k)) +
                (N 0 0 • f k + N 0 1 • (f k * s) + N 1 0 • (s * f k) + N 1 1 • f (-k))
            simp only [add_smul]; abel
          commutes' := fun r ↦ Subtype.ext <| by
            change r • f k + (0 : R) • (f k * s) + (0 : R) • (s * f k) + r • f (-k) = r • ε o
            simp [he_eq, smul_add] }
        { toFun := ofCornerFun
          map_one' := by
            have h1 : (1 : (he o).Corner) = toCornerFun 1 := Subtype.ext <| by
              change ε o = (1 : R) • f k + (0 : R) • (f k * s) +
                (0 : R) • (s * f k) + (1 : R) • f (-k)
              simp [he_eq]
            rw [h1, hleft_inv]
          map_mul' := fun x y ↦ by
            conv_lhs => rw [← hright_inv x, ← hright_inv y, ← htoCorner_mul, hleft_inv]
          map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [ofCornerFun]
          map_add' := fun x y ↦ by
            ext i j; fin_cases i <;> fin_cases j <;>
              dsimp only [ofCornerFun, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one] <;>
              simp [IsIdempotentElem.Corner.val_add, mul_add]
          commutes' := fun r ↦ by
            have hr : (algebraMap R (he o).Corner r) = toCornerFun (algebraMap R _ r) :=
              Subtype.ext <| by
                change r • ε o = r • f k + (0 : R) • (f k * s) +
                  (0 : R) • (s * f k) + r • f (-k)
                simp [he_eq, smul_add]
            rw [hr, hleft_inv] }
        (AlgHom.ext hright_inv)
        (AlgHom.ext hleft_inv)
    have hMat : IsCellularWith R (Matrix.offDiagSwapAntiInvolution R) :=
      IsCellularWith.of_cellularBasis (Matrix.offDiagSwapCellularBasis R)
    refine hMat.of_algEquiv φMat fun M ↦ Subtype.ext <| ?_
    change (ι (M 0 0 • f k + M 0 1 • (f k * s) + M 1 0 • (s * f k) + M 1 1 • f (-k))).unop =
      M 1 1 • f k + M 0 1 • (f k * s) + M 1 0 • (s * f k) + M 0 0 • f (-k)
    have hunop_fs : (ι (f k * s)).unop = f k * s := by
      rw [map_mul, MulOpposite.unop_mul, hinv_s, hinv_f, hs_mul_f, neg_neg]
    have hunop_sf : (ι (s * f k)).unop = s * f k := by
      rw [map_mul, MulOpposite.unop_mul, hinv_f, hinv_s, ← hs_mul_f]
    simp only [map_add, map_smul, MulOpposite.unop_add, MulOpposite.unop_smul, hinv_f, neg_neg,
      hunop_fs, hunop_sf]
    abel

/-- **Cellularity of finite dihedral group algebras over integral domains with primitive `n`-th
roots of unity**: if `R` is an integral domain, `(n : R)` is a unit (`n ≥ 1`), and `R` contains a
primitive `n`-th root of unity `ζ`, then `MonoidAlgebra R (DihedralGroup n)` is cellular with
respect to group inversion `PaperLib.MonoidAlgebra.invOpEquiv R (DihedralGroup n)`. -/
theorem isCellularWith_of_isPrimitiveRoot {R : Type u} [CommRing R] [IsDomain R] (n : ℕ)
    [NeZero n] (hn : IsUnit (n : R)) {ζ : R} (hζ : IsPrimitiveRoot ζ n) :
    IsCellularWith R (PaperLib.MonoidAlgebra.invOpEquiv R (DihedralGroup n)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨n', rfl⟩
  refine isCellularWith_of_fourierRoot (n' + 1) hn hζ.pow_eq_one fun m hm ↦ ?_
  let ξ : R := ζ ^ m.val
  have hξ_pow : ξ ^ (n' + 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hξ_ne : ξ ≠ 1 := fun h1 ↦
    hm (ZMod.val_injective (n' + 1) (by
      simpa using Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one m.val h1) m.val_lt))
  have hsum_fin : ∑ j : Fin (n' + 1), ξ ^ (j : ℕ) = 0 := by
    have hmul : (∑ j ∈ Finset.range (n' + 1), ξ ^ j) * (ξ - 1) = 0 := by
      rw [geom_sum_mul, hξ_pow, sub_self]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ξ ^ j) (n' + 1)]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hξ_ne)
  have heq_sum : (∑ j : ZMod (n' + 1), ζ ^ (m * j).val) = ∑ j : Fin (n' + 1), ξ ^ (j : ℕ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [(ZMod.natCast_zmod_val j).symm]
    rw [ZMod.val_mul, pow_mod_eq_pow hζ.pow_eq_one, ZMod.val_natCast_of_lt j.val_lt, pow_mul]
    rfl
  rw [heq_sum, hsum_fin]

/-- Under `IsUnit (n : R)` and `IsPrimitiveRoot ζ n` over an integral domain `R`,
`MonoidAlgebra R (DihedralGroup n)` is a cellular `R`-algebra (`IsCellularAlgebra`). -/
theorem isCellularAlgebra_of_isPrimitiveRoot {R : Type u} [CommRing R] [IsDomain R] (n : ℕ)
    [NeZero n] (hn : IsUnit (n : R)) {ζ : R} (hζ : IsPrimitiveRoot ζ n) :
    IsCellularAlgebra R (MonoidAlgebra R (DihedralGroup n)) :=
  (isCellularWith_of_isPrimitiveRoot n hn hζ).isCellularAlgebra

/-- Over `ℂ`, every finite dihedral group algebra `MonoidAlgebra ℂ (DihedralGroup n)` (`n ≥ 1`) is
cellular with respect to group inversion `PaperLib.MonoidAlgebra.invOpEquiv ℂ (DihedralGroup n)`. -/
theorem isCellularWith_complex (n : ℕ) [NeZero n] :
    IsCellularWith ℂ (PaperLib.MonoidAlgebra.invOpEquiv ℂ (DihedralGroup n)) :=
  isCellularWith_of_isPrimitiveRoot n (IsUnit.mk0 (n : ℂ) (Nat.cast_ne_zero.mpr (NeZero.ne n)))
    (Complex.isPrimitiveRoot_exp n (NeZero.ne n))

/-- Over `ℂ`, every finite dihedral group algebra `MonoidAlgebra ℂ (DihedralGroup n)` (`n ≥ 1`) is
a cellular algebra. -/
theorem isCellularAlgebra_complex (n : ℕ) [NeZero n] :
    IsCellularAlgebra ℂ (MonoidAlgebra ℂ (DihedralGroup n)) :=
  (isCellularWith_complex n).isCellularAlgebra

end DihedralGroup
