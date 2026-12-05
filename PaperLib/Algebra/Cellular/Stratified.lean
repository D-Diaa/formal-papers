module

public import PaperLib.Algebra.Algebra.BrauerAlgebra.Cellular
public import PaperLib.Algebra.Cellular.Graded

import Mathlib.Algebra.Algebra.TransferInstance

/-!
# Existential Cellularity and Cellularly Stratified Algebras

Existential cellularity predicates `CellularAlgebra.IsCellularAlgebra` and
`CellularAlgebra.IsCellularWith`, cellular-basis transport and reindexing infrastructure, and
König--Xi / Hartmann--Henke--Koenig--Paget cellularly stratified algebras
(`CellularAlgebra.CellularStratification`, `CellularAlgebra.IsCellularlyStratified`) with iterated
cellular inflation and single-stratum, matrix-product, and two-strand Brauer benchmark
instantiations.

## Main declarations

* `TauCeti.CellularBasis.pruneEmpty`, `TauCeti.CellularBasis.reindex`,
  `TauCeti.CellularBasis.mapAlgEquiv`, `TauCeti.CellularBasis.ofSubsingleton`: empty-cell pruning,
  strict-order-preserving reindexing, algebra-equivalence transport, and subsingleton cellular
  bases.
* `CellularAlgebra.IsCellularAlgebra`, `CellularAlgebra.IsCellularWith`,
  `AlgEquiv.isCellularAlgebra_iff`: existential cellularity predicates in Lean with standard axioms
  and invariance under `R`-algebra equivalences.
* `CellularAlgebra.CellularStratification`,
  `CellularAlgebra.CellularStratification.lowerStratumSpan`,
  `CellularAlgebra.CellularStratification.stratumSpanLe`,
  `CellularAlgebra.CellularStratification.stratumSpanLe_eq_lowerStratumSpan_sup_ideal`,
  `CellularAlgebra.CellularStratification.toCellularBasis`,
  `CellularAlgebra.IsCellularlyStratified`: cellular stratifications, `*`-stable two-sided
  stratification ideals and idempotent generation, and König--Xi iterated cellular inflation.
* `TauCeti.CellularBasis.toCellularStratification`,
  `CellularAlgebra.CellularStratification.piMatrix`,
  `TauCeti.BrauerAlgebra.cellularStratificationTwo`: single-stratum, finite matrix-product, and
  non-split two-strand Brauer instantiations of `CellularStratification`.
-/

public section

open Module Submodule MulOpposite
open scoped Matrix

universe u v w x y z

/-! ### 1. Reindexing, Transport, `IsCellularAlgebra`, and `IsCellularWith` -/

namespace TauCeti.CellularBasis

open TauCeti

section Transport

variable {R A B Λ Λ' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [Preorder Λ] [Preorder Λ'] {M : Λ → Type*} {M' : Λ' → Type*}
  [∀ μ, Fintype (M μ)] [∀ μ', Fintype (M' μ')]

/-- Prune all empty cells `IsEmpty (M μ)` from a `CellularBasis`, restricting the cell preorder to
`{μ : Λ // Nonempty (M μ)}` without altering the underlying `R`-basis vectors or anti-involution. -/
noncomputable def pruneEmpty (c : CellularBasis R A M) :
    CellularBasis R A (fun μ : {μ : Λ // Nonempty (M μ)} ↦ M μ.1) :=
  let e : (Σ μ : Λ, M μ × M μ) ≃ Σ μ : {μ : Λ // Nonempty (M μ)}, M μ.1 × M μ.1 :=
    { toFun := fun ⟨μ, s, t⟩ ↦ ⟨⟨μ, ⟨s⟩⟩, s, t⟩
      invFun := fun ⟨μ, s, t⟩ ↦ ⟨μ.1, s, t⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
  { basis := c.basis.reindex e
    antiInvolution := c.antiInvolution
    unop_antiInvolution_basis := fun μ s t ↦ by simp [e]
    exists_mul_basis := fun a μ s ↦ by
      obtain ⟨r, hr⟩ := c.exists_mul_basis a μ.1 s
      refine ⟨r, fun t ↦ ?_⟩
      have hspan : span R (c.basis '' {i | i.1 < μ.1}) ≤
          span R (c.basis.reindex e '' {i | i.1 < μ}) :=
        span_mono fun _ hx ↦ by
          rcases hx with ⟨⟨ν, u, v⟩, hlt, rfl⟩
          exact ⟨⟨⟨ν, ⟨u⟩⟩, u, v⟩, hlt, by simp [e]⟩
      exact hspan (by simpa [e] using hr t) }

@[simp, grind =]
theorem pruneEmpty_basis (c : CellularBasis R A M) (μ : {μ : Λ // Nonempty (M μ)})
    (s t : M μ.1) : c.pruneEmpty.basis ⟨μ, s, t⟩ = c.basis ⟨μ.1, s, t⟩ := by
  simp [pruneEmpty]

@[simp, grind =]
theorem antiInvolution_pruneEmpty (c : CellularBasis R A M) :
    c.pruneEmpty.antiInvolution = c.antiInvolution := by rfl

/-- Reindex a `CellularBasis` along a bijection `eΛ : Λ ≃ Λ'` satisfying `ν < μ → eΛ ν < eΛ μ`
(allowing strict-order extensions as well as order isomorphisms) and index equivalences
`eM : ∀ μ, M μ ≃ M' (eΛ μ)`. -/
noncomputable def reindex (c : CellularBasis R A M) (eΛ : Λ ≃ Λ')
    (hlt : ∀ {ν μ : Λ}, ν < μ → eΛ ν < eΛ μ) (eM : ∀ μ, M μ ≃ M' (eΛ μ)) :
    CellularBasis R A M' :=
  let eIdx : (Σ μ : Λ, M μ × M μ) ≃ Σ μ' : Λ', M' μ' × M' μ' :=
    Equiv.sigmaCongr eΛ fun μ ↦ Equiv.prodCongr (eM μ) (eM μ)
  { basis := c.basis.reindex eIdx
    antiInvolution := c.antiInvolution
    unop_antiInvolution_basis := fun μ' s' t' ↦ by
      obtain ⟨μ, rfl⟩ := eΛ.surjective μ'
      obtain ⟨s, rfl⟩ := (eM μ).surjective s'
      obtain ⟨t, rfl⟩ := (eM μ).surjective t'
      have hb (u v : M μ) : (c.basis.reindex eIdx) ⟨eΛ μ, eM μ u, eM μ v⟩ = c.basis ⟨μ, u, v⟩ := by
        rw [Basis.reindex_apply]
        exact congrArg c.basis (eIdx.symm_apply_apply ⟨μ, u, v⟩)
      rw [hb s t, hb t s, c.unop_antiInvolution_basis]
    exists_mul_basis := fun a μ' s' ↦ by
      obtain ⟨μ, rfl⟩ := eΛ.surjective μ'
      obtain ⟨s, rfl⟩ := (eM μ).surjective s'
      have hb {ν : Λ} (u v : M ν) :
          (c.basis.reindex eIdx) ⟨eΛ ν, eM ν u, eM ν v⟩ = c.basis ⟨ν, u, v⟩ := by
        rw [Basis.reindex_apply]
        exact congrArg c.basis (eIdx.symm_apply_apply ⟨ν, u, v⟩)
      obtain ⟨r, hr⟩ := c.exists_mul_basis a μ s
      refine ⟨fun u' ↦ r ((eM μ).symm u'), fun t' ↦ ?_⟩
      obtain ⟨t, rfl⟩ := (eM μ).surjective t'
      have hsum : ∑ u' : M' (eΛ μ), r ((eM μ).symm u') •
            (c.basis.reindex eIdx) ⟨eΛ μ, u', eM μ t⟩ =
          ∑ u : M μ, r u • c.basis ⟨μ, u, t⟩ :=
        Fintype.sum_equiv (eM μ).symm _ _ fun u' ↦ by
          simpa using congrArg (r ((eM μ).symm u') • ·) (hb ((eM μ).symm u') t)
      rw [hb s t, hsum]
      refine span_mono (fun _ hx ↦ ?_) (hr t)
      rcases hx with ⟨⟨ν, u, v⟩, hν, rfl⟩
      exact ⟨⟨eΛ ν, eM ν u, eM ν v⟩, hlt hν, hb u v⟩ }

@[simp, grind =]
theorem reindex_basis (c : CellularBasis R A M) (eΛ : Λ ≃ Λ')
    (hlt : ∀ {ν μ : Λ}, ν < μ → eΛ ν < eΛ μ) (eM : ∀ μ, M μ ≃ M' (eΛ μ))
    (μ : Λ) (s t : M μ) :
    (c.reindex eΛ hlt eM).basis ⟨eΛ μ, eM μ s, eM μ t⟩ = c.basis ⟨μ, s, t⟩ := by
  let eIdx : (Σ ν : Λ, M ν × M ν) ≃ Σ μ' : Λ', M' μ' × M' μ' :=
    Equiv.sigmaCongr eΛ fun ν ↦ Equiv.prodCongr (eM ν) (eM ν)
  rw [reindex, Basis.reindex_apply]
  exact congrArg c.basis (eIdx.symm_apply_apply ⟨μ, s, t⟩)

@[simp, grind =]
theorem antiInvolution_reindex (c : CellularBasis R A M) (eΛ : Λ ≃ Λ')
    (hlt : ∀ {ν μ : Λ}, ν < μ → eΛ ν < eΛ μ) (eM : ∀ μ, M μ ≃ M' (eΛ μ)) :
    (c.reindex eΛ hlt eM).antiInvolution = c.antiInvolution := by rfl

/-- Transport a `CellularBasis` across an `R`-algebra equivalence `φ : A ≃ₐ[R] B`. -/
noncomputable def mapAlgEquiv (c : CellularBasis R A M) (φ : A ≃ₐ[R] B) :
    CellularBasis R B M where
  basis := c.basis.map φ.toLinearEquiv
  antiInvolution := AlgEquiv.ofLinearEquiv
    (φ.symm.toLinearEquiv.trans
      (c.antiInvolution.toLinearEquiv.trans
        ((MulOpposite.opLinearEquiv R).symm.trans
          (φ.toLinearEquiv.trans (MulOpposite.opLinearEquiv R)))))
    (by simp)
    (fun x y ↦ MulOpposite.unop_injective <| by
      change φ (c.antiInvolution (φ.symm (x * y))).unop =
        φ (c.antiInvolution (φ.symm y)).unop * φ (c.antiInvolution (φ.symm x)).unop
      rw [map_mul, map_mul, MulOpposite.unop_mul, map_mul])
  unop_antiInvolution_basis μ s t := by
    rw [Basis.map_apply, Basis.map_apply]
    change φ (c.antiInvolution (φ.symm (φ (c.basis ⟨μ, s, t⟩)))).unop = φ (c.basis ⟨μ, t, s⟩)
    rw [φ.symm_apply_apply, c.unop_antiInvolution_basis]
  exists_mul_basis b μ s := by
    obtain ⟨r, hr⟩ := c.exists_mul_basis (φ.symm b) μ s
    refine ⟨r, fun t ↦ ?_⟩
    have hmap : φ (φ.symm b * c.basis ⟨μ, s, t⟩ - ∑ u, r u • c.basis ⟨μ, u, t⟩) =
        b * (c.basis.map φ.toLinearEquiv) ⟨μ, s, t⟩ -
          ∑ u, r u • (c.basis.map φ.toLinearEquiv) ⟨μ, u, t⟩ := by
      simp [map_sub, map_mul, map_sum, map_smul]
    rw [← hmap]
    refine span_induction (fun _ hx ↦ ?_)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun k _ _ hx ↦ by rw [map_smul]; exact smul_mem _ k hx) (hr t)
    rcases hx with ⟨i, hi, rfl⟩
    exact subset_span ⟨i, hi, Basis.map_apply c.basis φ.toLinearEquiv i⟩

@[simp, grind =]
theorem mapAlgEquiv_basis (c : CellularBasis R A M) (φ : A ≃ₐ[R] B) (μ : Λ) (s t : M μ) :
    (c.mapAlgEquiv φ).basis ⟨μ, s, t⟩ = φ (c.basis ⟨μ, s, t⟩) := by
  rw [mapAlgEquiv, Basis.map_apply]; rfl

@[simp, grind =]
theorem unop_antiInvolution_mapAlgEquiv (c : CellularBasis R A M) (φ : A ≃ₐ[R] B) (b : B) :
    ((c.mapAlgEquiv φ).antiInvolution b).unop = φ (c.antiInvolution (φ.symm b)).unop := by rfl

/-- Canonical empty-cell `CellularBasis` on any `Subsingleton` algebra `A` with prescribed
anti-involution `ι`. -/
noncomputable def ofSubsingleton [Subsingleton A] (ι : A ≃ₐ[R] Aᵐᵒᵖ) :
    CellularBasis R A (fun _ : Empty ↦ Empty) where
  basis := Basis.empty A
  antiInvolution := ι
  unop_antiInvolution_basis μ := μ.elim
  exists_mul_basis _ μ := μ.elim

@[simp, grind =]
theorem antiInvolution_ofSubsingleton [Subsingleton A] (ι : A ≃ₐ[R] Aᵐᵒᵖ) :
    (ofSubsingleton ι).antiInvolution = ι := by rfl

end Transport

end TauCeti.CellularBasis

namespace CellularAlgebra

open TauCeti

/-- An `R`-algebra `A` is a **cellular algebra** (in the sense of Graham and Lehrer) if it admits
a cellular basis over some cell preorder and finite cell index family. -/
def IsCellularAlgebra (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] : Prop :=
  ∃ (Λ : Type v) (_ : Preorder Λ) (M : Λ → Type) (_ : ∀ μ, Fintype (M μ)),
    Nonempty (CellularBasis R A M)

theorem isCellularAlgebra_def (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] :
    IsCellularAlgebra R A ↔
      ∃ (Λ : Type v) (_ : Preorder Λ) (M : Λ → Type) (_ : ∀ μ, Fintype (M μ)),
        Nonempty (CellularBasis R A M) := Iff.rfl

/-- An `R`-algebra `A` is **cellular with respect to an anti-involution** `ι : A ≃ₐ[R] Aᵐᵒᵖ` if it
admits a Graham--Lehrer cellular basis whose anti-involution equals `ι`. -/
def IsCellularWith (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (ι : A ≃ₐ[R] Aᵐᵒᵖ) : Prop :=
  ∃ (Λ : Type v) (_ : Preorder Λ) (M : Λ → Type) (_ : ∀ μ, Fintype (M μ))
    (c : CellularBasis R A M), c.antiInvolution = ι

theorem isCellularWith_def (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (ι : A ≃ₐ[R] Aᵐᵒᵖ) :
    IsCellularWith R ι ↔
      ∃ (Λ : Type v) (_ : Preorder Λ) (M : Λ → Type) (_ : ∀ μ, Fintype (M μ))
        (c : CellularBasis R A M), c.antiInvolution = ι := Iff.rfl

/-- Universe-polymorphic constructor for `IsCellularWith`: any `CellularBasis R A M` (with cell
preorder and cell index types in arbitrary universes) witnesses `IsCellularWith R c.antiInvolution`
by pruning empty cells and injecting nonempty cells into `A`. -/
theorem IsCellularWith.of_cellularBasis {R : Type u} {A : Type v} {Λ : Type w} {M : Λ → Type z}
    [CommRing R] [Ring A] [Algebra R A] [Preorder Λ] [∀ μ, Fintype (M μ)]
    (c : CellularBasis R A M) : IsCellularWith R c.antiInvolution := by
  classical
  by_cases hR : Nontrivial R
  · let c₁ := c.pruneEmpty
    let s₀ : ∀ μ : {μ : Λ // Nonempty (M μ)}, M μ.1 := fun μ ↦ Classical.choice μ.2
    let f : {μ : Λ // Nonempty (M μ)} → A := fun μ ↦ c₁.basis ⟨μ, s₀ μ, s₀ μ⟩
    have hf : Function.Injective f := fun _ _ h ↦ congrArg Sigma.fst (c₁.basis.injective h)
    let eΛ : {μ : Λ // Nonempty (M μ)} ≃ Set.range f := Equiv.ofInjective f hf
    let instPO : Preorder (Set.range f) := Preorder.lift eΛ.symm
    let M' : Set.range f → Type := fun x ↦ Fin (Fintype.card (M (eΛ.symm x).1))
    let _ : ∀ x, Fintype (M' x) := fun _ ↦ Fin.fintype _
    let eM : ∀ μ : {μ : Λ // Nonempty (M μ)}, M μ.1 ≃ M' (eΛ μ) := fun μ ↦
      (Fintype.equivFin (M μ.1)).trans (finCongr (by simp [eΛ]))
    exact ⟨Set.range f, instPO, M', inferInstance,
      c₁.reindex eΛ (fun {ν μ} h ↦ by
        change eΛ.symm (eΛ ν) < eΛ.symm (eΛ μ); simpa using h) eM, rfl⟩
  · rw [not_nontrivial_iff_subsingleton] at hR
    have : Subsingleton A := Module.subsingleton R A
    let ePEmpty : Empty ≃ PEmpty.{v + 1} :=
      { toFun := Empty.elim
        invFun := fun x ↦ PEmpty.elim x
        left_inv := fun x ↦ Empty.elim x
        right_inv := fun x ↦ PEmpty.elim x }
    let instPO : Preorder PEmpty.{v + 1} :=
      Preorder.lift (fun x : PEmpty.{v + 1} ↦ PEmpty.elim x : PEmpty.{v + 1} → Unit)
    exact ⟨PEmpty.{v + 1}, instPO, fun _ ↦ Empty, inferInstance,
      (CellularBasis.ofSubsingleton c.antiInvolution).reindex ePEmpty
        (fun {x} ↦ x.elim) (fun x ↦ x.elim), rfl⟩

theorem IsCellularWith.of_subsingleton {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] [Subsingleton A] (ι : A ≃ₐ[R] Aᵐᵒᵖ) : IsCellularWith R ι :=
  IsCellularWith.of_cellularBasis (CellularBasis.ofSubsingleton ι)

theorem IsCellularWith.isCellularAlgebra {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] {ι : A ≃ₐ[R] Aᵐᵒᵖ} (h : IsCellularWith R ι) : IsCellularAlgebra R A := by
  obtain ⟨Λ, hPO, M, hFin, c, -⟩ := h
  exact ⟨Λ, hPO, M, hFin, ⟨c⟩⟩

/-- Universe-polymorphic constructor for `IsCellularAlgebra` from any `CellularBasis`. -/
theorem IsCellularAlgebra.of_cellularBasis {R : Type u} {A : Type v} {Λ : Type w} {M : Λ → Type z}
    [CommRing R] [Ring A] [Algebra R A] [Preorder Λ] [∀ μ, Fintype (M μ)]
    (c : CellularBasis R A M) : IsCellularAlgebra R A :=
  (IsCellularWith.of_cellularBasis c).isCellularAlgebra

/-- Transport `IsCellularWith` across an `R`-algebra equivalence intertwining the
anti-involutions. -/
theorem IsCellularWith.of_algEquiv {R : Type u} {A : Type v} {B : Type w} [CommRing R]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B] {ιA : A ≃ₐ[R] Aᵐᵒᵖ} {ιB : B ≃ₐ[R] Bᵐᵒᵖ}
    (h : IsCellularWith R ιA) (φ : A ≃ₐ[R] B)
    (hι : ∀ a : A, (ιB (φ a)).unop = φ (ιA a).unop) : IsCellularWith R ιB := by
  obtain ⟨Λ, _, M, _, c, rfl⟩ := h
  have heq : (c.mapAlgEquiv φ).antiInvolution = ιB := by
    ext b
    apply MulOpposite.unop_injective
    simpa using (hι (φ.symm b)).symm
  exact heq ▸ IsCellularWith.of_cellularBasis (c.mapAlgEquiv φ)

/-- Transport `IsCellularAlgebra` across an `R`-algebra equivalence. -/
theorem IsCellularAlgebra.of_algEquiv {R : Type u} {A : Type v} {B : Type w} [CommRing R]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B] (h : IsCellularAlgebra R A) (φ : A ≃ₐ[R] B) :
    IsCellularAlgebra R B := by
  obtain ⟨Λ, _, M, _, ⟨c⟩⟩ := h
  exact IsCellularAlgebra.of_cellularBasis (c.mapAlgEquiv φ)

end CellularAlgebra

namespace AlgEquiv

/-- `CellularAlgebra.IsCellularAlgebra` is invariant under `R`-algebra isomorphism. -/
theorem isCellularAlgebra_iff {R : Type u} {A : Type v} {B : Type w} [CommRing R]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B] (φ : A ≃ₐ[R] B) :
    CellularAlgebra.IsCellularAlgebra R A ↔ CellularAlgebra.IsCellularAlgebra R B :=
  ⟨fun h ↦ h.of_algEquiv φ, fun h ↦ h.of_algEquiv φ.symm⟩

end AlgEquiv

namespace CellularAlgebra

open TauCeti

/-! ### 2. Cellularly Stratified Algebras and Iterated Cellular Inflation -/

/-- A **cellular stratification** of length `r` on an `R`-algebra `A` (following König--Xi 1999,
Hartmann--Henke--Koenig--Paget 2010 Definition 2.1, and Bowman 2012 Definition 1.2): a decomposition
of `A` into `r` nonzero inflation layers `V_l ⊗ B_l ⊗ V_l` over cellular `R`-algebras `B_l`,
compatible with an anti-involution `antiInvolution`, satisfying the left inflation multiplication
axiom modulo lower strata `k < l`, and admitting a stratification idempotent `e_l` in
`V_l ⊗ 1_{B_l} ⊗ V_l` generating the `l`-th stratum ideal modulo lower strata. -/
structure CellularStratification (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]
    (r : ℕ) where
  /-- Ambient algebra anti-involution `* : A ≃ₐ[R] Aᵐᵒᵖ`. -/
  antiInvolution : A ≃ₐ[R] Aᵐᵒᵖ
  /-- Stratum `R`-algebra `B_l` at layer `l : Fin r`. -/
  stratumAlg : Fin r → Type w
  /-- Ring structure on each stratum algebra `B_l`. -/
  [instRingStratumAlg : ∀ l, Ring (stratumAlg l)]
  /-- `R`-algebra structure on each stratum algebra `B_l`. -/
  [instAlgebraStratumAlg : ∀ l, Algebra R (stratumAlg l)]
  /-- Cell preorder `Λ_l` of the `l`-th stratum algebra `B_l`. -/
  CellPoset : Fin r → Type x
  /-- Preorder instance on `CellPoset l`. -/
  [instPreorderCellPoset : ∀ l, Preorder (CellPoset l)]
  /-- Finite cell index family `M_l` on `CellPoset l`. -/
  CellIndex : ∀ l : Fin r, CellPoset l → Type y
  /-- Finiteness of each cell index type `CellIndex l μ`. -/
  [instFintypeCellIndex : ∀ l μ, Fintype (CellIndex l μ)]
  /-- Cellular basis of the `l`-th stratum algebra `B_l`. -/
  stratumBasis : ∀ l : Fin r, CellularBasis R (stratumAlg l) (CellIndex l)
  /-- Finite inflation basis index type `LayerIndex l` of the nonzero inflation space `V_l`. -/
  LayerIndex : Fin r → Type z
  /-- Finiteness of each inflation index type `LayerIndex l`. -/
  [instFintypeLayerIndex : ∀ l, Fintype (LayerIndex l)]
  /-- Nonemptiness of each inflation index type `LayerIndex l` (`V_l ≠ 0`). -/
  [instNonemptyLayerIndex : ∀ l, Nonempty (LayerIndex l)]
  /-- `R`-linear inflation embedding `b ↦ ψ_l(u ⊗ b ⊗ v)` for `u, v : LayerIndex l`. -/
  layerMap : ∀ l : Fin r, LayerIndex l → LayerIndex l → (stratumAlg l →ₗ[R] A)
  /-- Global `R`-basis of `A` formed by all inflated stratum cellular basis elements. -/
  totalBasis : Basis
    (Σ l : Fin r, LayerIndex l × LayerIndex l × (Σ μ : CellPoset l, CellIndex l μ × CellIndex l μ))
    R A
  /-- Evaluation of `totalBasis` as `layerMap l u v` applied to `(stratumBasis l).basis`. -/
  totalBasis_apply (l : Fin r) (u v : LayerIndex l) (μ : CellPoset l) (p q : CellIndex l μ) :
    totalBasis ⟨l, u, v, ⟨μ, p, q⟩⟩ = layerMap l u v ((stratumBasis l).basis ⟨μ, p, q⟩)
  /-- Compatibility of `antiInvolution` with `layerMap` and `(stratumBasis l).antiInvolution`. -/
  unop_antiInvolution_layerMap (l : Fin r) (u v : LayerIndex l) (b : stratumAlg l) :
    (antiInvolution (layerMap l u v b)).unop =
      layerMap l v u ((stratumBasis l).antiInvolution b).unop
  /-- Left inflation multiplication modulo lower strata `k < l`, with coefficients `coeff` in `B_l`
  independent of `v : LayerIndex l` and `b : stratumAlg l`. -/
  exists_mul_layerMap (a : A) (l : Fin r) (u : LayerIndex l) :
    ∃ coeff : LayerIndex l → stratumAlg l, ∀ (v : LayerIndex l) (b : stratumAlg l),
      a * layerMap l u v b - ∑ u', layerMap l u' v (coeff u' * b) ∈
        span R (totalBasis ''
          {x : Σ k : Fin r, LayerIndex k × LayerIndex k ×
            (Σ μ : CellPoset k, CellIndex k μ × CellIndex k μ) | x.1 < l})
  /-- Stratification idempotent condition: each layer `l` admits an idempotent `e_l` in
  `ψ_l(V_l ⊗ 1_{B_l} ⊗ V_l)` generating layer `l` as a two-sided ideal modulo lower strata. -/
  exists_stratumIdempotent (l : Fin r) :
    ∃ cL cR : LayerIndex l → R,
      let e := ∑ u, ∑ v, (cL u * cR v) • layerMap l u v 1
      IsIdempotentElem e ∧ ∀ (u v : LayerIndex l) (b : stratumAlg l),
        layerMap l u v b ∈
          span R (totalBasis ''
            {x : Σ k : Fin r, LayerIndex k × LayerIndex k ×
              (Σ μ : CellPoset k, CellIndex k μ × CellIndex k μ) | x.1 < l}) ⊔
            span R {y : A | ∃ x z : A, y = x * e * z}

namespace CellularStratification

section FiltrationAndInflation

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A] {r : ℕ}
  (S : CellularStratification.{u, v, w, x, y, z} R A r)

instance (l : Fin r) : Ring (S.stratumAlg l) := S.instRingStratumAlg l

instance (l : Fin r) : Algebra R (S.stratumAlg l) := S.instAlgebraStratumAlg l

instance (l : Fin r) : Preorder (S.CellPoset l) := S.instPreorderCellPoset l

instance (l : Fin r) (μ : S.CellPoset l) : Fintype (S.CellIndex l μ) := S.instFintypeCellIndex l μ

instance (l : Fin r) : Fintype (S.LayerIndex l) := S.instFintypeLayerIndex l

instance (l : Fin r) : Nonempty (S.LayerIndex l) := S.instNonemptyLayerIndex l

attribute [simp] totalBasis_apply unop_antiInvolution_layerMap

/-- Index type of `S.totalBasis`. -/
abbrev TotalIdx : Type _ :=
  Σ l : Fin r, S.LayerIndex l × S.LayerIndex l ×
    (Σ μ : S.CellPoset l, S.CellIndex l μ × S.CellIndex l μ)

/-- Strictly lower stratum filtration span `J_{< l}` spanned by basis vectors in strata `k < l`. -/
noncomputable def lowerStratumSpan (l : Fin r) : Submodule R A :=
  span R (S.totalBasis '' {x : S.TotalIdx | x.1 < l})

theorem lowerStratumSpan_def (l : Fin r) :
    S.lowerStratumSpan l = span R (S.totalBasis '' {x : S.TotalIdx | x.1 < l}) := by rfl

/-- Closed stratum filtration span `J_{≤ l}` spanned by basis vectors in strata `k ≤ l`. -/
noncomputable def stratumSpanLe (l : Fin r) : Submodule R A :=
  span R (S.totalBasis '' {x : S.TotalIdx | x.1 ≤ l})

theorem stratumSpanLe_def (l : Fin r) :
    S.stratumSpanLe l = span R (S.totalBasis '' {x : S.TotalIdx | x.1 ≤ l}) := by rfl

theorem lowerStratumSpan_mono : Monotone S.lowerStratumSpan := fun _ _ h ↦
  span_mono <| Set.image_mono fun _ (hx : _ < _) ↦ lt_of_lt_of_le hx h

theorem stratumSpanLe_mono : Monotone S.stratumSpanLe := fun _ _ h ↦
  span_mono <| Set.image_mono fun _ (hx : _ ≤ _) ↦ le_trans hx h

theorem lowerStratumSpan_le_stratumSpanLe (l : Fin r) :
    S.lowerStratumSpan l ≤ S.stratumSpanLe l :=
  span_mono <| Set.image_mono fun _ (hx : _ < l) ↦ le_of_lt hx

theorem stratumSpanLe_le_lowerStratumSpan_of_lt {k l : Fin r} (h : k < l) :
    S.stratumSpanLe k ≤ S.lowerStratumSpan l :=
  span_mono <| Set.image_mono fun _ (hx : _ ≤ k) ↦ lt_of_le_of_lt hx h

@[simp]
theorem unop_antiInvolution_unop_antiInvolution (a : A) :
    (S.antiInvolution (S.antiInvolution a).unop).unop = a := by
  let f : A →ₗ[R] A :=
    (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ S.antiInvolution.toLinearMap
  have hf : f ∘ₗ f = LinearMap.id := S.totalBasis.ext fun ⟨k, u, v, ⟨μ, p, q⟩⟩ ↦ by
    simp [f, S.totalBasis_apply]
  exact LinearMap.congr_fun hf a

/-- Every `layerMap l u v` is injective on `S.stratumAlg l`. -/
theorem layerMap_injective (l : Fin r) (u v : S.LayerIndex l) :
    Function.Injective (S.layerMap l u v) := by
  classical
  intro b₁ b₂ h
  rw [← sub_eq_zero, ← map_sub] at h
  set b := b₁ - b₂
  suffices hb : b = 0 by exact sub_eq_zero.mp hb
  apply (S.stratumBasis l).basis.repr.injective
  ext idx
  rw [map_zero, Finsupp.zero_apply]
  have hexp : S.layerMap l u v b =
      (((S.stratumBasis l).basis.repr b).sum fun j c ↦
        c • S.totalBasis ⟨l, u, v, j⟩) := by
    conv_lhs => rw [← (S.stratumBasis l).basis.linearCombination_repr b]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun ⟨μ, p, q⟩ _ ↦ by
      dsimp only
      rw [map_smul, S.totalBasis_apply]
  rw [hexp] at h
  have hrepr := congrArg (fun z ↦ S.totalBasis.repr z ⟨l, u, v, idx⟩) h
  simp only [Finsupp.sum, map_sum, map_smul, Basis.repr_self, map_zero, Finset.sum_apply',
    Finsupp.smul_single_one] at hrepr
  have hcongr : ∀ j ∈ ((S.stratumBasis l).basis.repr b).support,
      ((Finsupp.single (⟨l, u, v, j⟩ : S.TotalIdx)
        ((S.stratumBasis l).basis.repr b j)) ⟨l, u, v, idx⟩) =
      if j = idx then (S.stratumBasis l).basis.repr b idx else 0 := fun j _ ↦ by
    rw [Finsupp.single_apply]
    by_cases hj : j = idx
    · subst hj; simp
    · have hne : (⟨l, u, v, j⟩ : S.TotalIdx) ≠ ⟨l, u, v, idx⟩ :=
        fun heq ↦ hj (by cases heq; rfl)
      simp [hj, hne]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq'] at hrepr
  split_ifs at hrepr with hmem
  · exact hrepr
  · exact Finsupp.notMem_support_iff.mp hmem

/-- Every inflated element `S.layerMap k u v b` with `k ≤ l` belongs to `S.stratumSpanLe l`. -/
theorem layerMap_mem_stratumSpanLe {k l : Fin r} (h : k ≤ l) (u v : S.LayerIndex k)
    (b : S.stratumAlg k) : S.layerMap k u v b ∈ S.stratumSpanLe l := by
  rw [← (S.stratumBasis k).basis.linearCombination_repr b, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  exact sum_mem fun ⟨μ, p, q⟩ _ ↦ by
    rw [map_smul, ← S.totalBasis_apply]
    exact smul_mem _ _ (subset_span ⟨⟨k, u, v, ⟨μ, p, q⟩⟩, h, rfl⟩)

/-- Every inflated element `S.layerMap k u v b` with `k < l` belongs to `S.lowerStratumSpan l`. -/
theorem layerMap_mem_lowerStratumSpan {k l : Fin r} (h : k < l) (u v : S.LayerIndex k)
    (b : S.stratumAlg k) : S.layerMap k u v b ∈ S.lowerStratumSpan l :=
  S.stratumSpanLe_le_lowerStratumSpan_of_lt h (S.layerMap_mem_stratumSpanLe le_rfl u v b)

/-- `S.antiInvolution` preserves `S.lowerStratumSpan l`. -/
theorem unop_antiInvolution_mem_lowerStratumSpan {l : Fin r} {x : A}
    (hx : x ∈ S.lowerStratumSpan l) : (S.antiInvolution x).unop ∈ S.lowerStratumSpan l := by
  induction hx using span_induction with
  | mem _ hy =>
    obtain ⟨⟨k, u, v, ⟨μ, p, q⟩⟩, hk : k < l, rfl⟩ := hy
    rw [S.totalBasis_apply, S.unop_antiInvolution_layerMap,
      (S.stratumBasis k).unop_antiInvolution_basis, ← S.totalBasis_apply]
    exact subset_span ⟨⟨k, v, u, ⟨μ, q, p⟩⟩, hk, rfl⟩
  | zero => simp
  | add _ _ _ _ hx hy => simpa using add_mem hx hy
  | smul c _ _ hx => simpa using smul_mem _ c hx

/-- `S.antiInvolution` preserves `S.stratumSpanLe l`. -/
theorem unop_antiInvolution_mem_stratumSpanLe {l : Fin r} {x : A}
    (hx : x ∈ S.stratumSpanLe l) : (S.antiInvolution x).unop ∈ S.stratumSpanLe l := by
  induction hx using span_induction with
  | mem _ hy =>
    obtain ⟨⟨k, u, v, ⟨μ, p, q⟩⟩, hk : k ≤ l, rfl⟩ := hy
    rw [S.totalBasis_apply, S.unop_antiInvolution_layerMap,
      (S.stratumBasis k).unop_antiInvolution_basis, ← S.totalBasis_apply]
    exact subset_span ⟨⟨k, v, u, ⟨μ, q, p⟩⟩, hk, rfl⟩
  | zero => simp
  | add _ _ _ _ hx hy => simpa using add_mem hx hy
  | smul c _ _ hx => simpa using smul_mem _ c hx

/-- `S.lowerStratumSpan l` is a left ideal of `A`. -/
theorem mul_mem_lowerStratumSpan (a : A) {l : Fin r} {x : A} (hx : x ∈ S.lowerStratumSpan l) :
    a * x ∈ S.lowerStratumSpan l := by
  induction hx using span_induction with
  | mem _ hy =>
    obtain ⟨⟨k, u, v, ⟨μ, p, q⟩⟩, hk : k < l, rfl⟩ := hy
    rw [S.totalBasis_apply]
    obtain ⟨coeff, hcoeff⟩ := S.exists_mul_layerMap a k u
    have h1 := S.lowerStratumSpan_mono hk.le (hcoeff v ((S.stratumBasis k).basis ⟨μ, p, q⟩))
    have h2 : ∑ u', S.layerMap k u' v (coeff u' * (S.stratumBasis k).basis ⟨μ, p, q⟩) ∈
        S.lowerStratumSpan l :=
      sum_mem fun u' _ ↦ S.layerMap_mem_lowerStratumSpan hk u' v _
    simpa [sub_add_cancel] using add_mem h1 h2
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c _ _ hx => rw [mul_smul_comm]; exact smul_mem _ c hx

/-- `S.lowerStratumSpan l` is a right ideal of `A`. -/
theorem mem_lowerStratumSpan_mul (a : A) {l : Fin r} {x : A} (hx : x ∈ S.lowerStratumSpan l) :
    x * a ∈ S.lowerStratumSpan l := by
  simpa using S.unop_antiInvolution_mem_lowerStratumSpan
    (S.mul_mem_lowerStratumSpan (S.antiInvolution a).unop
      (S.unop_antiInvolution_mem_lowerStratumSpan hx))

/-- `S.lowerStratumSpan l` is a `*`-stable two-sided ideal of `A`. -/
theorem lowerStratumSpan_isTwoSidedIdeal (l : Fin r) :
    (∀ a : A, ∀ x ∈ S.lowerStratumSpan l, a * x ∈ S.lowerStratumSpan l) ∧
      (∀ a : A, ∀ x ∈ S.lowerStratumSpan l, x * a ∈ S.lowerStratumSpan l) ∧
      (∀ x ∈ S.lowerStratumSpan l, (S.antiInvolution x).unop ∈ S.lowerStratumSpan l) :=
  ⟨fun a _ hx ↦ S.mul_mem_lowerStratumSpan a hx,
    fun a _ hx ↦ S.mem_lowerStratumSpan_mul a hx,
    fun _ hx ↦ S.unop_antiInvolution_mem_lowerStratumSpan hx⟩

/-- `S.stratumSpanLe l` is a left ideal of `A`. -/
theorem mul_mem_stratumSpanLe (a : A) {l : Fin r} {x : A} (hx : x ∈ S.stratumSpanLe l) :
    a * x ∈ S.stratumSpanLe l := by
  induction hx using span_induction with
  | mem _ hy =>
    obtain ⟨⟨k, u, v, ⟨μ, p, q⟩⟩, hk : k ≤ l, rfl⟩ := hy
    rw [S.totalBasis_apply]
    obtain ⟨coeff, hcoeff⟩ := S.exists_mul_layerMap a k u
    have h1 := S.lowerStratumSpan_le_stratumSpanLe l
      (S.lowerStratumSpan_mono hk (hcoeff v ((S.stratumBasis k).basis ⟨μ, p, q⟩)))
    have h2 : ∑ u', S.layerMap k u' v (coeff u' * (S.stratumBasis k).basis ⟨μ, p, q⟩) ∈
        S.stratumSpanLe l :=
      sum_mem fun u' _ ↦ S.layerMap_mem_stratumSpanLe hk u' v _
    simpa [sub_add_cancel] using add_mem h1 h2
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c _ _ hx => rw [mul_smul_comm]; exact smul_mem _ c hx

/-- `S.stratumSpanLe l` is a right ideal of `A`. -/
theorem mem_stratumSpanLe_mul (a : A) {l : Fin r} {x : A} (hx : x ∈ S.stratumSpanLe l) :
    x * a ∈ S.stratumSpanLe l := by
  simpa using S.unop_antiInvolution_mem_stratumSpanLe
    (S.mul_mem_stratumSpanLe (S.antiInvolution a).unop
      (S.unop_antiInvolution_mem_stratumSpanLe hx))

/-- `S.stratumSpanLe l` is a `*`-stable two-sided ideal of `A`. -/
theorem stratumSpanLe_isTwoSidedIdeal (l : Fin r) :
    (∀ a : A, ∀ x ∈ S.stratumSpanLe l, a * x ∈ S.stratumSpanLe l) ∧
      (∀ a : A, ∀ x ∈ S.stratumSpanLe l, x * a ∈ S.stratumSpanLe l) ∧
      (∀ x ∈ S.stratumSpanLe l, (S.antiInvolution x).unop ∈ S.stratumSpanLe l) :=
  ⟨fun a _ hx ↦ S.mul_mem_stratumSpanLe a hx,
    fun a _ hx ↦ S.mem_stratumSpanLe_mul a hx,
    fun _ hx ↦ S.unop_antiInvolution_mem_stratumSpanLe hx⟩

/-- **Stratification ideal generation theorem**: for each layer `l : Fin r`, there exists an
idempotent `e_l = ∑ u, ∑ v, (cL u * cR v) • S.layerMap l u v 1 ∈ S.stratumSpanLe l` such that
`J_{≤ l} = J_{< l} + A e_l A` as `R`-submodules of `A`. -/
theorem stratumSpanLe_eq_lowerStratumSpan_sup_ideal (l : Fin r) :
    ∃ cL cR : S.LayerIndex l → R,
      let e := ∑ u, ∑ v, (cL u * cR v) • S.layerMap l u v 1
      e ∈ S.stratumSpanLe l ∧ IsIdempotentElem e ∧
        S.stratumSpanLe l =
          S.lowerStratumSpan l ⊔ span R {y : A | ∃ x z : A, y = x * e * z} := by
  obtain ⟨cL, cR, he, hgen⟩ := S.exists_stratumIdempotent l
  set e := ∑ u, ∑ v, (cL u * cR v) • S.layerMap l u v 1
  have he_mem : e ∈ S.stratumSpanLe l :=
    sum_mem fun u _ ↦ sum_mem fun v _ ↦ smul_mem _ _ (S.layerMap_mem_stratumSpanLe le_rfl u v 1)
  refine ⟨cL, cR, he_mem, he, le_antisymm ?_ ?_⟩
  · rw [stratumSpanLe_def, span_le]
    rintro _ ⟨⟨k, u, v, ⟨μ, p, q⟩⟩, hk : k ≤ l, rfl⟩
    rcases hk.lt_or_eq with hlt | rfl
    · exact mem_sup_left (subset_span ⟨⟨k, u, v, ⟨μ, p, q⟩⟩, hlt, rfl⟩)
    · rw [S.totalBasis_apply]
      exact hgen u v _
  · refine sup_le (S.lowerStratumSpan_le_stratumSpanLe l) (span_le.mpr ?_)
    rintro _ ⟨x, z, rfl⟩
    exact S.mem_stratumSpanLe_mul z (S.mul_mem_stratumSpanLe x he_mem)

/-- **König--Xi iterated cellular inflation**: every `CellularStratification R A r` induces a
Graham--Lehrer `CellularBasis` of `A` over the lexicographic cell preorder
`Σₗ l : Fin r, S.CellPoset l` with cell index sets `S.LayerIndex l × S.CellIndex l μ` and
anti-involution `S.antiInvolution`. -/
noncomputable def toCellularBasis :
    CellularBasis R A
      (fun x : Σₗ l : Fin r, S.CellPoset l ↦
        S.LayerIndex (ofLex x).1 × S.CellIndex (ofLex x).1 (ofLex x).2) :=
  let M : (Σₗ l : Fin r, S.CellPoset l) → Type _ :=
    fun x ↦ S.LayerIndex (ofLex x).1 × S.CellIndex (ofLex x).1 (ofLex x).2
  let eIdx : S.TotalIdx ≃ Σ x : (Σₗ l : Fin r, S.CellPoset l), M x × M x :=
    { toFun := fun ⟨l, u, v, ⟨μ, p, q⟩⟩ ↦ ⟨toLex ⟨l, μ⟩, (u, p), (v, q)⟩
      invFun := fun ⟨x, up, vq⟩ ↦ ⟨(ofLex x).1, up.1, vq.1, ⟨(ofLex x).2, up.2, vq.2⟩⟩
      left_inv := fun ⟨_, _, _, ⟨_, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨x, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ by cases x using Lex.rec; rfl }
  { basis := S.totalBasis.reindex eIdx
    antiInvolution := S.antiInvolution
    unop_antiInvolution_basis := fun x up vq ↦ by
      cases x using Lex.rec with | h lμ =>
      rcases lμ with ⟨l, μ⟩
      change S.LayerIndex l × S.CellIndex l μ at up vq
      rcases up with ⟨u, p⟩; rcases vq with ⟨v, q⟩
      rw [Basis.reindex_apply, Basis.reindex_apply]
      change (S.antiInvolution (S.totalBasis ⟨l, u, v, ⟨μ, p, q⟩⟩)).unop =
        S.totalBasis ⟨l, v, u, ⟨μ, q, p⟩⟩
      rw [S.totalBasis_apply, S.unop_antiInvolution_layerMap,
        (S.stratumBasis l).unop_antiInvolution_basis, S.totalBasis_apply]
    exists_mul_basis := fun a x up ↦ by
      classical
      cases x using Lex.rec with | h lμ =>
      rcases lμ with ⟨l, μ⟩
      obtain ⟨coeff, hcoeff⟩ := S.exists_mul_layerMap a l up.1
      choose rStr hrStr using fun u' : S.LayerIndex l ↦
        (S.stratumBasis l).exists_mul_basis (coeff u') μ up.2
      let rFun : M (toLex ⟨l, μ⟩) → R := fun up' ↦ rStr up'.1 up'.2
      refine ⟨rFun, fun vq ↦ ?_⟩
      have hb {l' : Fin r} {μ' : S.CellPoset l'} (up' vq' : M (toLex ⟨l', μ'⟩)) :
          (S.totalBasis.reindex eIdx) ⟨toLex ⟨l', μ'⟩, up', vq'⟩ =
            S.layerMap l' up'.1 vq'.1 ((S.stratumBasis l').basis ⟨μ', up'.2, vq'.2⟩) := by
        rw [Basis.reindex_apply]
        exact S.totalBasis_apply l' up'.1 vq'.1 μ' up'.2 vq'.2
      have hsum : ∑ up' : M (toLex ⟨l, μ⟩),
            rFun up' • (S.totalBasis.reindex eIdx) ⟨toLex ⟨l, μ⟩, up', vq⟩ =
          ∑ u' : S.LayerIndex l, S.layerMap l u' vq.1
            (∑ p' : S.CellIndex l μ, rStr u' p' • (S.stratumBasis l).basis ⟨μ, p', vq.2⟩) := by
        have hpair (u' : S.LayerIndex l) (p' : S.CellIndex l μ) :
            (S.totalBasis.reindex eIdx) ⟨toLex ⟨l, μ⟩, (u', p'), vq⟩ =
              S.layerMap l u' vq.1 ((S.stratumBasis l).basis ⟨μ, p', vq.2⟩) :=
          hb (u', p') vq
        change ∑ up' : S.LayerIndex l × S.CellIndex l μ,
          rStr up'.1 up'.2 • (S.totalBasis.reindex eIdx) ⟨toLex ⟨l, μ⟩, up', vq⟩ = _
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun u' _ ↦ by
          rw [map_sum]
          exact Finset.sum_congr rfl fun p' _ ↦
            (congrArg (rStr u' p' • ·) (hpair u' p')).trans (map_smul _ _ _).symm
      rw [hb up vq, hsum]
      have hsplit : a * S.layerMap l up.1 vq.1 ((S.stratumBasis l).basis ⟨μ, up.2, vq.2⟩) -
            ∑ u', S.layerMap l u' vq.1 (∑ p', rStr u' p' • (S.stratumBasis l).basis ⟨μ, p', vq.2⟩) =
          (a * S.layerMap l up.1 vq.1 ((S.stratumBasis l).basis ⟨μ, up.2, vq.2⟩) -
              ∑ u', S.layerMap l u' vq.1 (coeff u' * (S.stratumBasis l).basis ⟨μ, up.2, vq.2⟩)) +
            ∑ u', S.layerMap l u' vq.1 (coeff u' * (S.stratumBasis l).basis ⟨μ, up.2, vq.2⟩ -
              ∑ p', rStr u' p' • (S.stratumBasis l).basis ⟨μ, p', vq.2⟩) := by
        simp only [map_sub, Finset.sum_sub_distrib, sub_add_sub_cancel]
      rw [hsplit]
      refine add_mem ?_ (sum_mem fun u' _ ↦ ?_)
      · refine span_mono (fun _ hx ↦ ?_) (hcoeff vq.1 ((S.stratumBasis l).basis ⟨μ, up.2, vq.2⟩))
        rcases hx with ⟨⟨k, u₁, v₁, ⟨ν, p₁, q₁⟩⟩, hk, rfl⟩
        exact ⟨⟨toLex ⟨k, ν⟩, (u₁, p₁), (v₁, q₁)⟩, Sigma.Lex.left _ _ hk, Basis.reindex_apply _ _ _⟩
      · refine span_induction (fun _ hx ↦ ?_) (by simp)
          (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
          (fun c _ _ hx ↦ by rw [map_smul]; exact smul_mem _ c hx) (hrStr u' vq.2)
        rcases hx with ⟨⟨ν, p₁, q₁⟩, hν, rfl⟩
        have hν_eq : S.layerMap l u' vq.1 ((S.stratumBasis l).basis ⟨ν, p₁, q₁⟩) =
            (S.totalBasis.reindex eIdx) ⟨toLex ⟨l, ν⟩, (u', p₁), (vq.1, q₁)⟩ :=
          (hb (l' := l) (μ' := ν) (u', p₁) (vq.1, q₁)).symm
        rw [hν_eq]
        exact subset_span ⟨⟨toLex ⟨l, ν⟩, (u', p₁), (vq.1, q₁)⟩, Sigma.Lex.right _ _ hν, rfl⟩ }

@[simp, grind =]
theorem toCellularBasis_basis (x : Σₗ l : Fin r, S.CellPoset l)
    (up vq : S.LayerIndex (ofLex x).1 × S.CellIndex (ofLex x).1 (ofLex x).2) :
    S.toCellularBasis.basis ⟨x, up, vq⟩ =
      S.layerMap (ofLex x).1 up.1 vq.1
        ((S.stratumBasis (ofLex x).1).basis ⟨(ofLex x).2, up.2, vq.2⟩) := by
  cases x using Lex.rec with | h lμ =>
  rcases lμ with ⟨l, μ⟩
  rw [toCellularBasis, Basis.reindex_apply]
  exact S.totalBasis_apply l up.1 vq.1 μ up.2 vq.2

@[simp, grind =]
theorem antiInvolution_toCellularBasis :
    S.toCellularBasis.antiInvolution = S.antiInvolution := by rfl

theorem isCellularWith : IsCellularWith R S.antiInvolution :=
  IsCellularWith.of_cellularBasis S.toCellularBasis

end FiltrationAndInflation

theorem isCellularAlgebra {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A] {r : ℕ}
    (S : CellularStratification.{u, v, w, x, y, z} R A r) : IsCellularAlgebra R A :=
  S.isCellularWith.isCellularAlgebra

/-- König--Xi bilinear-form sufficient condition for `exists_stratumIdempotent`: if layer `l` has
an intra-layer multiplication form `φ : LayerIndex l → LayerIndex l → B_l` modulo `J_{< l}` and
`e = ∑ u, ∑ v, (cL u * cR v) • layerMap l u v 1` is idempotent with
`∑ v, ∑ u, (cR v * cL u) • φ v u = 1`, then `e` generates layer `l` modulo `J_{< l}`. -/
theorem exists_stratumIdempotent_of_layerForm {R A B LayerIdx : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Ring B] [Algebra R B] [Fintype LayerIdx] (Jlt : Submodule R A)
    (hJright : ∀ (a : A) {x : A}, x ∈ Jlt → x * a ∈ Jlt)
    (ψ : LayerIdx → LayerIdx → (B →ₗ[R] A)) (φ : LayerIdx → LayerIdx → B)
    (hφ : ∀ (u₁ v₁ u₂ v₂ : LayerIdx) (b₁ b₂ : B),
      ψ u₁ v₁ b₁ * ψ u₂ v₂ b₂ - ψ u₁ v₂ (b₁ * φ v₁ u₂ * b₂) ∈ Jlt)
    (cL cR : LayerIdx → R)
    (he : IsIdempotentElem (∑ u, ∑ v, (cL u * cR v) • ψ u v 1))
    (hunit : ∑ v, ∑ u, (cR v * cL u) • φ v u = 1) :
    ∃ cL' cR' : LayerIdx → R,
      let e := ∑ u, ∑ v, (cL' u * cR' v) • ψ u v 1
      IsIdempotentElem e ∧ ∀ (w₁ w₂ : LayerIdx) (b : B),
        ψ w₁ w₂ b ∈ Jlt ⊔ span R {y : A | ∃ x z : A, y = x * e * z} := by
  set e := ∑ u, ∑ v, (cL u * cR v) • ψ u v 1
  refine ⟨cL, cR, he, fun w₁ w₂ b ↦ ?_⟩
  set xL : A := ∑ v₁, cR v₁ • ψ w₁ v₁ b
  set xR : A := ∑ u₃, cL u₃ • ψ u₃ w₂ 1
  have hmul_sum (z : LayerIdx) :
      xL * (∑ u₂, cL u₂ • ψ u₂ z 1) - ψ w₁ z b ∈ Jlt := by
    have h1 : xL * (∑ u₂, cL u₂ • ψ u₂ z 1) =
        ∑ v₁, ∑ u₂, (cR v₁ * cL u₂) • (ψ w₁ v₁ b * ψ u₂ z 1) := by
      simp only [xL, Finset.sum_mul]; refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
      exact Finset.sum_congr rfl fun u₂ _ ↦ congrArg (· • (ψ w₁ v₁ b * ψ u₂ z 1)) (mul_comm _ _)
    have h2 : ψ w₁ z b = ∑ v₁, ∑ u₂, (cR v₁ * cL u₂) • ψ w₁ z (b * φ v₁ u₂ * 1) := by
      conv_lhs => rw [show b = b * (∑ v₁, ∑ u₂, (cR v₁ * cL u₂) • φ v₁ u₂) * 1 by
        rw [hunit, mul_one, mul_one]]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine sum_mem fun v₁ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun u₂ _ ↦ by rw [← smul_sub]; exact smul_mem _ _ (hφ w₁ v₁ u₂ z b 1)
  have he_alt : e = ∑ v₂, cR v₂ • ∑ u₂, cL u₂ • ψ u₂ v₂ 1 := by
    rw [show e = ∑ u₂, ∑ v₂, (cL u₂ * cR v₂) • ψ u₂ v₂ 1 from rfl, Finset.sum_comm]
    exact Finset.sum_congr rfl fun v₂ _ ↦ by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun u₂ _ ↦ by rw [mul_comm, mul_smul]
  have hstep1 : xL * e - xL ∈ Jlt := by
    rw [he_alt, Finset.mul_sum, show xL = ∑ v₂, cR v₂ • ψ w₁ v₂ b from rfl,
      ← Finset.sum_sub_distrib]
    exact sum_mem fun v₂ _ ↦ by
      rw [mul_smul_comm, ← smul_sub]; exact smul_mem _ _ (hmul_sum v₂)
  have hdiff : ψ w₁ w₂ b - xL * e * xR = -((xL * e - xL) * xR + (xL * xR - ψ w₁ w₂ b)) := by
    rw [sub_mul]; abel
  have htot : ψ w₁ w₂ b - xL * e * xR ∈ Jlt :=
    hdiff ▸ neg_mem (add_mem (hJright xR hstep1) (hmul_sum w₂))
  have hideal : xL * e * xR ∈ span R {y : A | ∃ x z : A, y = x * e * z} :=
    subset_span (show xL * e * xR ∈ {y : A | ∃ x z : A, y = x * e * z} from ⟨xL, xR, rfl⟩)
  simpa [sub_add_cancel] using add_mem (mem_sup_left htot) (mem_sup_right hideal)

end CellularStratification

/-- An `R`-algebra `A` is **cellularly stratified** if it admits a `CellularStratification` of some
finite length `r : ℕ`. -/
def IsCellularlyStratified (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] : Prop :=
  ∃ r : ℕ, Nonempty (CellularStratification.{u, v, v, v, 0, 0} R A r)

theorem isCellularlyStratified_def (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] :
    IsCellularlyStratified R A ↔
      ∃ r : ℕ, Nonempty (CellularStratification.{u, v, v, v, 0, 0} R A r) := Iff.rfl

/-- Universe-polymorphic constructor for `IsCellularlyStratified` from any
`CellularStratification` in arbitrary internal universes. -/
theorem IsCellularlyStratified.of_cellularStratification {R : Type u} {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] {r : ℕ}
    (S : CellularStratification.{u, v, w, x, y, z} R A r) : IsCellularlyStratified R A := by
  classical
  by_cases hR : Nontrivial R
  · let u₀ : ∀ l : Fin r, S.LayerIndex l := fun l ↦ Classical.choice (S.instNonemptyLayerIndex l)
    let B' : Fin r → Type v := fun l ↦ Set.range (S.layerMap l (u₀ l) (u₀ l))
    let eB : ∀ l : Fin r, B' l ≃ S.stratumAlg l := fun l ↦
      (Equiv.ofInjective _ (S.layerMap_injective l (u₀ l) (u₀ l))).symm
    let _ : ∀ l, Ring (B' l) := fun l ↦ Equiv.ring (eB l)
    let _ : ∀ l, Algebra R (B' l) := fun l ↦ Equiv.algebra R (eB l)
    let φB : ∀ l : Fin r, S.stratumAlg l ≃ₐ[R] B' l := fun l ↦ (Equiv.algEquiv R (eB l)).symm
    let c₁ : ∀ l : Fin r, CellularBasis R (B' l)
        (fun μ : {μ : S.CellPoset l // Nonempty (S.CellIndex l μ)} ↦ S.CellIndex l μ.1) :=
      fun l ↦ ((S.stratumBasis l).mapAlgEquiv (φB l)).pruneEmpty
    let s₀ : ∀ (l : Fin r) (μ : {μ : S.CellPoset l // Nonempty (S.CellIndex l μ)}),
        S.CellIndex l μ.1 := fun _ μ ↦ Classical.choice μ.2
    let fCell : ∀ l : Fin r, {μ : S.CellPoset l // Nonempty (S.CellIndex l μ)} → B' l :=
      fun l μ ↦ (c₁ l).basis ⟨μ, s₀ l μ, s₀ l μ⟩
    have hfCell (l : Fin r) : Function.Injective (fCell l) := fun _ _ h ↦
      congrArg Sigma.fst ((c₁ l).basis.injective h)
    let CellPoset' : Fin r → Type v := fun l ↦ Set.range (fCell l)
    let eΛ : ∀ l : Fin r, {μ : S.CellPoset l // Nonempty (S.CellIndex l μ)} ≃ CellPoset' l :=
      fun l ↦ Equiv.ofInjective (fCell l) (hfCell l)
    let _ : ∀ l : Fin r, Preorder (CellPoset' l) := fun l ↦ Preorder.lift (eΛ l).symm
    let CellIndex' : ∀ l : Fin r, CellPoset' l → Type := fun l x ↦
      Fin (Fintype.card (S.CellIndex l ((eΛ l).symm x).1))
    let _ : ∀ l x, Fintype (CellIndex' l x) := fun _ _ ↦ Fin.fintype _
    let eM : ∀ (l : Fin r) (μ : {μ : S.CellPoset l // Nonempty (S.CellIndex l μ)}),
        S.CellIndex l μ.1 ≃ CellIndex' l (eΛ l μ) := fun l μ ↦
      (Fintype.equivFin _).trans (finCongr (by simp [eΛ]))
    let cB' : ∀ l : Fin r, CellularBasis R (B' l) (CellIndex' l) := fun l ↦
      (c₁ l).reindex (eΛ l)
        (fun {ν μ} h ↦ by change (eΛ l).symm (eΛ l ν) < (eΛ l).symm (eΛ l μ); simpa using h)
        (eM l)
    let LayerIndex' : Fin r → Type := fun l ↦ Fin (Fintype.card (S.LayerIndex l))
    let eL : ∀ l : Fin r, S.LayerIndex l ≃ LayerIndex' l := fun l ↦ Fintype.equivFin _
    let _ : ∀ l, Nonempty (LayerIndex' l) := fun l ↦ ⟨eL l (u₀ l)⟩
    let layerMap' : ∀ l : Fin r, LayerIndex' l → LayerIndex' l → (B' l →ₗ[R] A) :=
      fun l u' v' ↦ S.layerMap l ((eL l).symm u') ((eL l).symm v') ∘ₗ (φB l).symm.toLinearMap
    let eCellIdx : ∀ l : Fin r,
        (Σ μ : S.CellPoset l, S.CellIndex l μ × S.CellIndex l μ) ≃
          (Σ μ' : CellPoset' l, CellIndex' l μ' × CellIndex' l μ') := fun l ↦
      ({ toFun := fun ⟨μ, p, q⟩ ↦ ⟨⟨μ, ⟨p⟩⟩, p, q⟩
         invFun := fun ⟨μ, p, q⟩ ↦ ⟨μ.1, p, q⟩
         left_inv := fun ⟨_, _, _⟩ ↦ rfl
         right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl } :
        (Σ μ : S.CellPoset l, S.CellIndex l μ × S.CellIndex l μ) ≃
          Σ μ : {μ : S.CellPoset l // Nonempty (S.CellIndex l μ)},
            S.CellIndex l μ.1 × S.CellIndex l μ.1).trans
        (Equiv.sigmaCongr (eΛ l) fun μ ↦ Equiv.prodCongr (eM l μ) (eM l μ))
    let eTot : S.TotalIdx ≃ Σ l : Fin r, LayerIndex' l × LayerIndex' l ×
        (Σ μ' : CellPoset' l, CellIndex' l μ' × CellIndex' l μ') :=
      Equiv.sigmaCongrRight fun l ↦
        Equiv.prodCongr (eL l) (Equiv.prodCongr (eL l) (eCellIdx l))
    have hbB' (l : Fin r) (μ' : CellPoset' l) (p' q' : CellIndex' l μ') :
        (φB l).symm ((cB' l).basis ⟨μ', p', q'⟩) =
          (S.stratumBasis l).basis ((eCellIdx l).symm ⟨μ', p', q'⟩) := by
      obtain ⟨μ, rfl⟩ := (eΛ l).surjective μ'
      obtain ⟨p, rfl⟩ := (eM l μ).surjective p'
      obtain ⟨q, rfl⟩ := (eM l μ).surjective q'
      rw [CellularBasis.reindex_basis, CellularBasis.pruneEmpty_basis,
        CellularBasis.mapAlgEquiv_basis, (φB l).symm_apply_apply]
      exact congrArg (S.stratumBasis l).basis ((eCellIdx l).symm_apply_apply ⟨μ.1, p, q⟩).symm
    have hspan_eq (l : Fin r) :
        span R ((S.totalBasis.reindex eTot) '' {x | x.1 < l}) =
          span R (S.totalBasis '' {x : S.TotalIdx | x.1 < l}) := by
      apply le_antisymm <;> rw [span_le]
      · rintro _ ⟨x', hx', rfl⟩
        rw [Basis.reindex_apply]
        exact subset_span ⟨eTot.symm x', hx', rfl⟩
      · rintro _ ⟨x, hx, rfl⟩; exact subset_span ⟨eTot x, hx, by simp⟩
    refine ⟨r, ⟨{
      antiInvolution := S.antiInvolution
      stratumAlg := B'
      CellPoset := CellPoset'
      CellIndex := CellIndex'
      stratumBasis := cB'
      LayerIndex := LayerIndex'
      layerMap := layerMap'
      totalBasis := S.totalBasis.reindex eTot
      totalBasis_apply := fun l u' v' μ' p' q' ↦ by
        rw [Basis.reindex_apply]
        change S.totalBasis ⟨l, (eL l).symm u', (eL l).symm v', (eCellIdx l).symm ⟨μ', p', q'⟩⟩ =
          S.layerMap l ((eL l).symm u') ((eL l).symm v') ((φB l).symm ((cB' l).basis ⟨μ', p', q'⟩))
        rw [hbB', S.totalBasis_apply]
      unop_antiInvolution_layerMap := fun l u' v' b' ↦ by
        change (S.antiInvolution (S.layerMap l ((eL l).symm u') ((eL l).symm v')
          ((φB l).symm b'))).unop =
          S.layerMap l ((eL l).symm v') ((eL l).symm u')
            ((φB l).symm ((cB' l).antiInvolution b').unop)
        rw [S.unop_antiInvolution_layerMap]; congr 1
        change _ = (φB l).symm (φB l ((S.stratumBasis l).antiInvolution ((φB l).symm b')).unop)
        rw [(φB l).symm_apply_apply]
      exists_mul_layerMap := fun a l u' ↦ by
        obtain ⟨coeff, hcoeff⟩ := S.exists_mul_layerMap a l ((eL l).symm u')
        refine ⟨fun w' ↦ φB l (coeff ((eL l).symm w')), fun v' b' ↦ ?_⟩
        rw [hspan_eq]
        have hsum : ∑ w' : LayerIndex' l,
              layerMap' l w' v' (φB l (coeff ((eL l).symm w')) * b') =
            ∑ w : S.LayerIndex l, S.layerMap l w ((eL l).symm v') (coeff w * (φB l).symm b') :=
          Fintype.sum_equiv (eL l).symm _ _ fun w' ↦ by
            change S.layerMap l ((eL l).symm w') ((eL l).symm v')
              ((φB l).symm (φB l (coeff ((eL l).symm w')) * b')) = _
            rw [map_mul, (φB l).symm_apply_apply]
        rw [hsum]; exact hcoeff ((eL l).symm v') ((φB l).symm b')
      exists_stratumIdempotent := fun l ↦ by
        obtain ⟨cL, cR, he, hgen⟩ := S.exists_stratumIdempotent l
        refine ⟨fun u' ↦ cL ((eL l).symm u'), fun v' ↦ cR ((eL l).symm v'), ?_⟩
        have he_eq : (∑ u' : LayerIndex' l, ∑ v' : LayerIndex' l,
            (cL ((eL l).symm u') * cR ((eL l).symm v')) • layerMap' l u' v' 1) =
            ∑ u : S.LayerIndex l, ∑ v : S.LayerIndex l,
              (cL u * cR v) • S.layerMap l u v 1 := by
          refine Fintype.sum_equiv (eL l).symm _ _ fun u' ↦
            Fintype.sum_equiv (eL l).symm _ _ fun v' ↦ ?_
          change (cL ((eL l).symm u') * cR ((eL l).symm v')) •
            S.layerMap l ((eL l).symm u') ((eL l).symm v') ((φB l).symm 1) = _
          rw [map_one]
        dsimp only
        rw [he_eq, hspan_eq]
        exact ⟨he, fun u' v' b' ↦ hgen ((eL l).symm u') ((eL l).symm v') ((φB l).symm b')⟩ }⟩⟩
  · rw [not_nontrivial_iff_subsingleton] at hR
    have : Subsingleton A := Module.subsingleton R A
    let Idx0 := Σ l : Fin 0, PEmpty.{1} × PEmpty.{1} ×
      (Σ _ : PEmpty.{v + 1}, PEmpty.{1} × PEmpty.{1})
    have : IsEmpty Idx0 := ⟨fun x ↦ x.1.elim0⟩
    exact ⟨0, ⟨{
      antiInvolution := S.antiInvolution
      stratumAlg := fun _ ↦ PEmpty.{v + 1}
      instRingStratumAlg := fun l ↦ l.elim0
      instAlgebraStratumAlg := fun l ↦ l.elim0
      CellPoset := fun _ ↦ PEmpty.{v + 1}
      instPreorderCellPoset := fun l ↦ l.elim0
      CellIndex := fun _ _ ↦ PEmpty.{1}
      instFintypeCellIndex := fun l ↦ l.elim0
      stratumBasis := fun l ↦ l.elim0
      LayerIndex := fun _ ↦ PEmpty.{1}
      instFintypeLayerIndex := fun l ↦ l.elim0
      instNonemptyLayerIndex := fun l ↦ l.elim0
      layerMap := fun l ↦ l.elim0
      totalBasis := (Basis.empty A).reindex (Equiv.equivOfIsEmpty Empty Idx0)
      totalBasis_apply := fun l ↦ l.elim0
      unop_antiInvolution_layerMap := fun l ↦ l.elim0
      exists_mul_layerMap := fun _ l ↦ l.elim0
      exists_stratumIdempotent := fun l ↦ l.elim0 }⟩⟩

/-- Every cellularly stratified `R`-algebra is cellular (`IsCellularAlgebra R A`). -/
theorem IsCellularlyStratified.isCellularAlgebra {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] (h : IsCellularlyStratified R A) : IsCellularAlgebra R A := by
  obtain ⟨_, ⟨S⟩⟩ := h
  exact S.isCellularAlgebra

end CellularAlgebra

namespace TauCeti.CellularBasis

open TauCeti

/-- Every `CellularBasis` on `A` defines a canonical length-`1` `CellularStratification` (`r = 1`),
with single stratum `B₀ = A`, trivial `1`-dimensional inflation space `Unit`, and idempotent `1`. -/
noncomputable def toCellularStratification {R A Λ : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Preorder Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] (c : CellularBasis R A M) :
    CellularAlgebra.CellularStratification R A 1 :=
  let eIdx : (Σ μ : Λ, M μ × M μ) ≃
      Σ _ : Fin 1, Unit × Unit × (Σ μ : Λ, M μ × M μ) :=
    { toFun := fun x ↦ ⟨0, (), (), x⟩
      invFun := fun ⟨_, _, _, x⟩ ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨l, _, _, _⟩ ↦ by fin_cases l; rfl }
  { antiInvolution := c.antiInvolution
    stratumAlg := fun _ ↦ A
    CellPoset := fun _ ↦ Λ
    CellIndex := fun _ ↦ M
    stratumBasis := fun _ ↦ c
    LayerIndex := fun _ ↦ Unit
    layerMap := fun _ _ _ ↦ LinearMap.id
    totalBasis := c.basis.reindex eIdx
    totalBasis_apply := fun l _ _ _ _ _ ↦ by fin_cases l; simp [eIdx]
    unop_antiInvolution_layerMap := fun _ _ _ _ ↦ rfl
    exists_mul_layerMap := fun a l _ ↦ ⟨fun _ ↦ a, fun _ _ ↦ by fin_cases l; simp⟩
    exists_stratumIdempotent := fun l ↦ ⟨fun _ ↦ 1, fun _ ↦ 1, by
      fin_cases l
      exact ⟨by simp [IsIdempotentElem.one], fun _ _ b ↦ mem_sup_right
        (subset_span (show b ∈ {y : A | _} from ⟨b, 1, by simp⟩))⟩⟩ }

end TauCeti.CellularBasis

namespace CellularAlgebra

open TauCeti

/-- Canonical `r`-stratum `CellularStratification` on a finite product of matrix inflations
`∀ l : Fin r, Matrix (n l) (n l) (B l)` over cellular algebras `B l` with nonempty finite matrix
sizes `n l`. -/
noncomputable def CellularStratification.piMatrix {R : Type*} [CommRing R] {r : ℕ}
    {B : Fin r → Type*} [∀ l, Ring (B l)] [∀ l, Algebra R (B l)]
    {Λ : Fin r → Type*} [∀ l, Preorder (Λ l)]
    {M : ∀ l, Λ l → Type*} [∀ l μ, Fintype (M l μ)]
    (c : ∀ l : Fin r, CellularBasis R (B l) (M l))
    (n : Fin r → Type*) [∀ l, Fintype (n l)] [∀ l, DecidableEq (n l)] [∀ l, Nonempty (n l)] :
    CellularStratification R (∀ l : Fin r, Matrix (n l) (n l) (B l)) r :=
  let layerMap : ∀ l : Fin r, n l → n l →
      (B l →ₗ[R] ∀ k : Fin r, Matrix (n k) (n k) (B k)) := fun l u v ↦
    (LinearMap.single R (fun k : Fin r ↦ Matrix (n k) (n k) (B k)) l).comp
      (Matrix.singleLinearMap R u v)
  let eMat : (∀ l : Fin r, n l × n l → B l) ≃ₗ[R] ∀ l : Fin r, Matrix (n l) (n l) (B l) :=
    LinearEquiv.piCongrRight fun _ ↦
      { toFun := fun f ↦ Matrix.of fun u v ↦ f (u, v)
        invFun := fun X uv ↦ X uv.1 uv.2
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let bPi : Basis (Σ l : Fin r, Σ _ : n l × n l, Σ μ : Λ l, M l μ × M l μ) R
      (∀ l : Fin r, Matrix (n l) (n l) (B l)) :=
    (Pi.basis fun l : Fin r ↦
      Pi.basis (Ms := fun _ : n l × n l ↦ B l) fun _ ↦ (c l).basis).map eMat
  let eIdx : (Σ l : Fin r, Σ _ : n l × n l, Σ μ : Λ l, M l μ × M l μ) ≃
      Σ l : Fin r, n l × n l × (Σ μ : Λ l, M l μ × M l μ) :=
    Equiv.sigmaCongrRight fun l ↦
      (Equiv.sigmaEquivProd (n l × n l) _).trans (Equiv.prodAssoc (n l) (n l) _)
  let invLin : (∀ l : Fin r, Matrix (n l) (n l) (B l)) ≃ₗ[R]
      ∀ l : Fin r, Matrix (n l) (n l) (B l) :=
    { toFun := fun X l ↦ Matrix.of fun u v ↦ ((c l).antiInvolution (X l v u)).unop
      invFun := fun Y l ↦ Matrix.of fun u v ↦ (c l).antiInvolution.symm (op (Y l v u))
      map_add' := fun _ _ ↦ funext fun _ ↦ Matrix.ext fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ Matrix.ext fun _ _ ↦ by simp
      left_inv := fun _ ↦ funext fun _ ↦ Matrix.ext fun _ _ ↦ by simp
      right_inv := fun _ ↦ funext fun _ ↦ Matrix.ext fun _ _ ↦ by simp }
  have hmul_lay {l : Fin r} (u v w : n l) (b₁ b₂ : B l) :
      layerMap l u v b₁ * layerMap l v w b₂ = layerMap l u w (b₁ * b₂) := by
    classical
    ext k i j; by_cases hk : k = l
    · subst hk; simp [layerMap, Matrix.single_apply, ite_and]
    · simp [layerMap, hk]
  { antiInvolution := AlgEquiv.ofLinearEquiv (invLin.trans (MulOpposite.opLinearEquiv R))
      (MulOpposite.unop_injective <| funext fun l ↦ Matrix.ext fun u v ↦ by
        change ((c l).antiInvolution ((1 : Matrix (n l) (n l) (B l)) v u)).unop =
          (1 : Matrix (n l) (n l) (B l)) u v
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv, Ne.symm huv])
      (fun X Y ↦ MulOpposite.unop_injective <| funext fun l ↦ Matrix.ext fun u v ↦ by
        let g : B l →ₗ[R] B l :=
          (MulOpposite.opLinearEquiv R).symm.toLinearMap.comp (c l).antiInvolution.toLinearMap
        change g (∑ k, X l v k * Y l k u) = ∑ k, g (Y l k u) * g (X l v k)
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [g])
    stratumAlg := B
    CellPoset := Λ
    CellIndex := M
    stratumBasis := c
    LayerIndex := n
    layerMap := layerMap
    totalBasis := bPi.reindex eIdx
    totalBasis_apply := fun l u v μ p q ↦ by
      classical
      rw [Basis.reindex_apply]
      have hsymm : eIdx.symm ⟨l, u, v, ⟨μ, p, q⟩⟩ = ⟨l, (u, v), ⟨μ, p, q⟩⟩ := rfl
      rw [hsymm]
      ext k i j
      by_cases hk : k = l
      · subst hk
        rw [Basis.map_apply, Pi.basis_apply]
        dsimp only [eMat, LinearEquiv.piCongrRight_apply]
        rw [Pi.single_eq_same, Pi.basis_apply]
        change (Pi.single (u, v) ((c k).basis ⟨μ, p, q⟩) : n k × n k → B k) (i, j) =
          layerMap k u v ((c k).basis ⟨μ, p, q⟩) k i j
        simp [layerMap, Pi.single_apply, Matrix.single_apply, Prod.ext_iff, eq_comm]
      · simp [bPi, eMat, layerMap, Pi.basis_apply, hk]
    unop_antiInvolution_layerMap := fun l u v b ↦ by
      classical
      ext k i j
      by_cases hk : k = l
      · subst hk
        simp [invLin, layerMap, Matrix.single_apply,
          apply_ite (fun z : B k ↦ ((c k).antiInvolution z).unop), and_comm, eq_comm]
      · simp [invLin, layerMap, hk]
    exists_mul_layerMap := fun a l u ↦ ⟨fun u' ↦ a l u' u, fun v b ↦ by
      classical
      suffices h : a * layerMap l u v b = ∑ u', layerMap l u' v (a l u' u * b) by
        rw [h, sub_self]; exact zero_mem _
      ext k i j
      by_cases hk : k = l
      · subst hk
        simp [layerMap, Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, ite_and]
      · simp [layerMap, hk]⟩
    exists_stratumIdempotent := fun l ↦ by
      classical
      let u₀ : n l := Classical.choice inferInstance
      let ind : n l → R := fun u ↦ if u = u₀ then 1 else 0
      refine ⟨ind, ind, ?_⟩
      have he : (∑ u : n l, ∑ v : n l, (ind u * ind v) • layerMap l u v 1) =
          layerMap l u₀ u₀ 1 := by
        rw [Finset.sum_eq_single u₀ (fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ by simp [ind, hu])
            (by simp),
          Finset.sum_eq_single u₀ (fun v _ hv ↦ by simp [ind, hv]) (by simp)]
        simp [ind]
      dsimp only
      rw [he]
      refine ⟨show layerMap l u₀ u₀ 1 * layerMap l u₀ u₀ 1 = layerMap l u₀ u₀ 1 by
          rw [hmul_lay, mul_one],
        fun u v b ↦ mem_sup_right (subset_span
          (show layerMap l u v b ∈ {y | _} from
            ⟨layerMap l u u₀ b, layerMap l u₀ v 1, by simp [hmul_lay]⟩))⟩ }

end CellularAlgebra

namespace TauCeti.BrauerAlgebra

open TauCeti PaperLib BrauerDiagram PaperLib.BrauerDiagram

private theorem glueHalf_zeroTwo_eq_capCup :
    (glueHalf BrauerHalfDiagram.zeroTwo BrauerHalfDiagram.zeroTwo 1).1 = capCup 0 1 := by
  have hcard := (glueHalf BrauerHalfDiagram.zeroTwo BrauerHalfDiagram.zeroTwo 1).2
  rcases (glueHalf BrauerHalfDiagram.zeroTwo BrauerHalfDiagram.zeroTwo 1).1
    |>.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with h | h | h
  · rw [h, propagatingNumber_permToBrauer] at hcard; omega
  · rw [h, propagatingNumber_permToBrauer] at hcard; omega
  · exact h

private theorem glueHalf_id_two_eq_permToBrauer (π : Equiv.Perm (Fin 2)) :
    (glueHalf (BrauerHalfDiagram.id 2) (BrauerHalfDiagram.id 2) π).1 = permToBrauer π := by
  have hdef : (BrauerHalfDiagram.id 2).defectOrderIso =
      ⟨⟨fun i ↦ ⟨i, rfl⟩, fun i ↦ i.1, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ :=
    Subsingleton.elim _ _
  refine Subtype.ext <| Equiv.ext fun x ↦ ?_
  rcases x with i | j
  · have hi : (BrauerHalfDiagram.id 2).val i = i := rfl
    rw [glueHalf_val_inl, permToBrauer_val_inl, dite_eq_left hi, hdef]; rfl
  · have hj : (BrauerHalfDiagram.id 2).val j = j := rfl
    rw [glueHalf_val_inr, permToBrauer_val_inr, dite_eq_left hj, hdef]; rfl

private theorem glueHalfLinearMap_id_two_mul {R : Type*} [CommRing R] (δ : R)
    (x y : MonoidAlgebra R (Equiv.Perm (Fin 2))) :
    BrauerAlgebra.glueHalfLinearMap R δ (BrauerHalfDiagram.id 2) (BrauerHalfDiagram.id 2)
        (x * y) =
      BrauerAlgebra.glueHalfLinearMap R δ (BrauerHalfDiagram.id 2) (BrauerHalfDiagram.id 2) x *
        BrauerAlgebra.glueHalfLinearMap R δ (BrauerHalfDiagram.id 2)
          (BrauerHalfDiagram.id 2) y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [add_mul, hx, hy]
  | single π₁ r₁ =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp [mul_add, hx, hy]
    | single π₂ r₂ =>
      simp [MonoidAlgebra.single_mul_single, BrauerAlgebra.glueHalfLinearMap_single,
        glueHalf_id_two_eq_permToBrauer, smul_smul, mul_comm]

/-- Genuine `2`-stratum diagram-algebra `CellularStratification` on the two-strand Brauer algebra
`BrauerAlgebra R δ 2` whenever the loop parameter `δ` is a unit in `R`: stratum `0` inflates
`R[S₀]` along `BrauerHalfDiagram 2 0` with idempotent `δ⁻¹ • of (capCup 0 1)`, and stratum `1`
inflates `R[S₂]` along `BrauerHalfDiagram 2 2` with idempotent `1` and non-split multiplication
landing in stratum `0`. -/
noncomputable def cellularStratificationTwo {R : Type*} [CommRing R] {δ : R}
    (hδ : IsUnit δ) : CellularAlgebra.CellularStratification R (BrauerAlgebra R δ 2) 2 :=
  let cFull := BrauerAlgebra.cellularBasisOfSymm δ
    (fun p : Fin 3 ↦ CellularBasis.permOfLeTwo R (by omega))
    (fun p : Fin 3 ↦ CellularBasis.antiInvolution_permOfLeTwo R (by omega))
  let eTwo : (Σ μ : (Σₗ p : Fin 3, CellularBasis.LowStrandCell p),
      (BrauerHalfDiagram 2 (ofLex μ).1 × Unit) × (BrauerHalfDiagram 2 (ofLex μ).1 × Unit)) ≃
      Σ l : Fin 2, BrauerHalfDiagram 2 (2 * l.val) × BrauerHalfDiagram 2 (2 * l.val) ×
        (Σ _ : CellularBasis.LowStrandCell (2 * l.val), Unit × Unit) :=
    { toFun := fun ⟨μ, (T, ()), (B', ())⟩ ↦ match ofLex μ, T, B' with
        | ⟨⟨0, _⟩, m⟩, T, B' => ⟨0, T, B', ⟨m, (), ()⟩⟩
        | ⟨⟨1, _⟩, _⟩, T, _ => (BrauerHalfDiagram.instIsEmptyTwoOne.false T).elim
        | ⟨⟨2, _⟩, m⟩, T, B' => ⟨1, T, B', ⟨m, (), ()⟩⟩
      invFun := fun ⟨⟨l, hl⟩, T, B', ⟨m, (), ()⟩⟩ ↦ match l, hl, T, B', m with
        | 0, _, T, B', m => ⟨toLex ⟨0, m⟩, (T, ()), (B', ())⟩
        | 1, _, T, B', m => ⟨toLex ⟨2, m⟩, (T, ()), (B', ())⟩
      left_inv := fun ⟨μ, (T, ()), (B', ())⟩ ↦ by
        cases μ using Lex.rec with | h pm =>
        rcases pm with ⟨⟨p, hp⟩, m⟩
        match p, hp, m, T, B' with
        | 0, _, _, _, _ => rfl
        | 1, _, _, T, _ => exact (BrauerHalfDiagram.instIsEmptyTwoOne.false T).elim
        | 2, _, _, _, _ => rfl
      right_inv := fun ⟨⟨l, hl⟩, T, B', ⟨m, (), ()⟩⟩ ↦ by
        match l, hl, T, B', m with | 0, _, _, _, _ => rfl | 1, _, _, _, _ => rfl }
  let cap : BrauerAlgebra R δ 2 := BrauerAlgebra.of (capCup 0 1)
  have hglue0 : BrauerAlgebra.glueHalfLinearMap R δ BrauerHalfDiagram.zeroTwo
      BrauerHalfDiagram.zeroTwo 1 = cap := by
    rw [MonoidAlgebra.one_def, BrauerAlgebra.glueHalfLinearMap_single, one_smul,
      glueHalf_zeroTwo_eq_capCup]
  have hcap_b (v u : BrauerHalfDiagram 2 0) (b : MonoidAlgebra R (Equiv.Perm (Fin 0))) :
      BrauerAlgebra.glueHalfLinearMap R δ v u b = b.coeff 1 • cap := by
    have hb : b = b.coeff 1 • 1 := MonoidAlgebra.ext <| Finsupp.ext fun g ↦ by
      rw [Subsingleton.elim g 1, MonoidAlgebra.coeff_smul, MonoidAlgebra.one_def,
        MonoidAlgebra.coeff_single]; simp
    conv_lhs => rw [hb]
    rw [map_smul, Subsingleton.elim v BrauerHalfDiagram.zeroTwo,
      Subsingleton.elim u BrauerHalfDiagram.zeroTwo, hglue0]
  have hcap_sq : cap * cap = δ • cap := BrauerAlgebra.of_capCup_mul_of_capCup (by decide)
  have hneLayer : ∀ l : Fin 2, Nonempty (BrauerHalfDiagram 2 (2 * l.val)) := fun l ↦ by
    fin_cases l
    · exact ⟨BrauerHalfDiagram.zeroTwo⟩
    · exact ⟨BrauerHalfDiagram.id 2⟩
  { antiInvolution := BrauerAlgebra.flipOpEquiv R δ 2
    stratumAlg := fun l ↦ MonoidAlgebra R (Equiv.Perm (Fin (2 * l.val)))
    CellPoset := fun l ↦ CellularBasis.LowStrandCell (2 * l.val)
    CellIndex := fun _ _ ↦ Unit
    stratumBasis := fun l ↦ CellularBasis.permOfLeTwo R (by have := l.isLt; omega)
    LayerIndex := fun l ↦ BrauerHalfDiagram 2 (2 * l.val)
    instNonemptyLayerIndex := hneLayer
    layerMap := fun _ u v ↦ BrauerAlgebra.glueHalfLinearMap R δ v u
    totalBasis := cFull.basis.reindex eTwo
    totalBasis_apply := fun l u v μ p q ↦ by
      rcases p with ⟨⟩; rcases q with ⟨⟩; fin_cases l <;>
        (rw [Basis.reindex_apply]; exact BrauerAlgebra.cellularBasisOfSymm_basis _ _ _ _ _ _)
    unop_antiInvolution_layerMap := fun l u v b ↦ by
      rw [CellularBasis.antiInvolution_permOfLeTwo, BrauerAlgebra.unop_flipOpEquiv_apply,
        MonoidAlgebra.unop_invOpEquiv_apply]
      exact BrauerAlgebra.flipLinearEquiv_glueHalfLinearMap δ v u b
    exists_mul_layerMap := fun a l u ↦ by
      let sBrauer : BrauerAlgebra R δ 2 := BrauerAlgebra.of (permToBrauer (Equiv.swap 0 1))
      have hs_cap : sBrauer * cap = cap := BrauerAlgebra.of_permToBrauer_swap_mul_of_capCup 0 1
      have hcap_s : cap * sBrauer = cap := BrauerAlgebra.of_capCup_mul_of_permToBrauer_swap 0 1
      have hne_1s : permToBrauer (1 : Equiv.Perm (Fin 2)) ≠ permToBrauer (Equiv.swap 0 1) :=
        (permToBrauer_injective (k := 2)).ne (by decide)
      have hne_1c : permToBrauer (1 : Equiv.Perm (Fin 2)) ≠ capCup 0 1 :=
        permToBrauer_ne_capCup (by decide) 1
      have hne_sc : permToBrauer (Equiv.swap (0 : Fin 2) 1) ≠ capCup 0 1 :=
        permToBrauer_ne_capCup (by decide) _
      have ha_exp : a = a.coeff (permToBrauer 1) • 1 +
          a.coeff (permToBrauer (Equiv.swap 0 1)) • sBrauer + a.coeff (capCup 0 1) • cap := by
        refine BrauerAlgebra.ext <| Finsupp.ext fun D ↦ ?_
        rcases D.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with rfl | rfl | rfl <;>
          simp [sBrauer, cap, BrauerAlgebra.one_def, hne_1s, hne_1s.symm, hne_1c, hne_1c.symm,
            hne_sc, hne_sc.symm]
      fin_cases l
      · change BrauerHalfDiagram 2 0 at u
        let cA : R := a.coeff (permToBrauer 1) + a.coeff (permToBrauer (Equiv.swap 0 1)) +
          a.coeff (capCup 0 1) * δ
        refine ⟨fun _ ↦ MonoidAlgebra.single (1 : Equiv.Perm (Fin 0)) cA, fun v b ↦ ?_⟩
        change BrauerHalfDiagram 2 0 at v
        change MonoidAlgebra R (Equiv.Perm (Fin 0)) at b
        have huniq0 : (Finset.univ : Finset (BrauerHalfDiagram 2 0)) = {u} :=
          Finset.ext fun w ↦ ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim w u),
            fun _ ↦ Finset.mem_univ w⟩
        have hmul_cap : a * cap = cA • cap := by
          conv_lhs => rw [ha_exp]
          simp only [add_mul, smul_mul_assoc, one_mul, hs_cap, hcap_sq, smul_smul, cA, add_smul]
        have hc : (MonoidAlgebra.single (1 : Equiv.Perm (Fin 0)) cA * b).coeff 1 =
            b.coeff 1 * cA := by
          have hb : b = b.coeff 1 • 1 := MonoidAlgebra.ext <| Finsupp.ext fun g ↦ by
            rw [Subsingleton.elim g 1, MonoidAlgebra.coeff_smul, MonoidAlgebra.one_def,
              MonoidAlgebra.coeff_single]; simp
          conv_lhs => rw [hb]; simp [MonoidAlgebra.one_def, mul_comm]
        suffices hz : a * BrauerAlgebra.glueHalfLinearMap R δ v u b -
            ∑ u' : BrauerHalfDiagram 2 0, BrauerAlgebra.glueHalfLinearMap R δ v u'
              (MonoidAlgebra.single (1 : Equiv.Perm (Fin 0)) cA * b) = 0 by
          change a * BrauerAlgebra.glueHalfLinearMap R δ v u b -
            ∑ u' : BrauerHalfDiagram 2 0, BrauerAlgebra.glueHalfLinearMap R δ v u'
              (MonoidAlgebra.single (1 : Equiv.Perm (Fin 0)) cA * b) ∈ _
          rw [hz]; exact zero_mem _
        rw [huniq0, Finset.sum_singleton, hcap_b v u b, hcap_b, mul_smul_comm, hmul_cap,
          smul_smul, hc, sub_self]
      · change BrauerHalfDiagram 2 2 at u
        let aSymm : MonoidAlgebra R (Equiv.Perm (Fin 2)) :=
          MonoidAlgebra.single 1 (a.coeff (permToBrauer 1)) +
            MonoidAlgebra.single (Equiv.swap 0 1) (a.coeff (permToBrauer (Equiv.swap 0 1)))
        refine ⟨fun _ ↦ aSymm, fun v b ↦ ?_⟩
        change BrauerHalfDiagram 2 2 at v
        change MonoidAlgebra R (Equiv.Perm (Fin 2)) at b
        have huniq : (Finset.univ : Finset (BrauerHalfDiagram 2 2)) = {u} :=
          Finset.ext fun w ↦ ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim w u),
            fun _ ↦ Finset.mem_univ w⟩
        change a * BrauerAlgebra.glueHalfLinearMap R δ v u b -
          ∑ u' : BrauerHalfDiagram 2 2, BrauerAlgebra.glueHalfLinearMap R δ v u' (aSymm * b) ∈ _
        rw [huniq, Finset.sum_singleton, Subsingleton.elim u (BrauerHalfDiagram.id 2),
          Subsingleton.elim v (BrauerHalfDiagram.id 2)]
        have ha_decomp : a = BrauerAlgebra.glueHalfLinearMap R δ (BrauerHalfDiagram.id 2)
            (BrauerHalfDiagram.id 2) aSymm + a.coeff (capCup 0 1) • cap := by
          simpa [aSymm, BrauerAlgebra.glueHalfLinearMap_single, glueHalf_id_two_eq_permToBrauer,
            ← BrauerAlgebra.one_def] using ha_exp
        rw [ha_decomp, add_mul, ← glueHalfLinearMap_id_two_mul, add_sub_cancel_left]
        have hcap_mem : cap ∈ span R ((cFull.basis.reindex eTwo) '' {x | x.1 < (1 : Fin 2)}) := by
          refine subset_span ⟨⟨0, BrauerHalfDiagram.zeroTwo, BrauerHalfDiagram.zeroTwo,
            ⟨(), (), ()⟩⟩, Fin.zero_lt_one, ?_⟩
          rw [Basis.reindex_apply]
          change cFull.basis ⟨toLex ⟨0, ()⟩, (BrauerHalfDiagram.zeroTwo, ()),
            (BrauerHalfDiagram.zeroTwo, ())⟩ = cap
          rw [BrauerAlgebra.cellularBasisOfSymm_basis]
          change BrauerAlgebra.glueHalfLinearMap R δ BrauerHalfDiagram.zeroTwo
            BrauerHalfDiagram.zeroTwo ((CellularBasis.permUnique R (Nat.zero_le 1)).basis
              ⟨(), (), ()⟩) = cap
          rwa [CellularBasis.permUnique_basis]
        induction b using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
        | single π r =>
          rw [BrauerAlgebra.glueHalfLinearMap_single, smul_mul_assoc, mul_smul_comm]
          have hπ : π ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) :=
            (by decide : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1}) ▸
              Finset.mem_univ π
          rcases Finset.mem_insert.mp hπ with rfl | hπ2
          · rw [glueHalf_id_two_eq_permToBrauer, ← BrauerAlgebra.one_def, mul_one]
            exact smul_mem _ _ (smul_mem _ _ hcap_mem)
          · rw [Finset.mem_singleton.mp hπ2, glueHalf_id_two_eq_permToBrauer, hcap_s]
            exact smul_mem _ _ (smul_mem _ _ hcap_mem)
    exists_stratumIdempotent := fun l ↦ by
      fin_cases l
      · let dInv : R := ↑hδ.unit⁻¹
        have hhd : δ * dInv = 1 := hδ.mul_val_inv
        refine ⟨fun _ ↦ dInv, fun _ ↦ 1, ?_⟩
        dsimp only
        have he0 : (∑ u : BrauerHalfDiagram 2 0, ∑ v : BrauerHalfDiagram 2 0,
            (dInv * 1) • BrauerAlgebra.glueHalfLinearMap R δ v u 1) = dInv • cap := by
          rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton, mul_one]
          exact congrArg (dInv • ·) hglue0
        rw [he0]
        refine ⟨?_, fun u v b ↦ mem_sup_right ?_⟩
        · change (dInv • cap) * (dInv • cap) = dInv • cap
          rw [smul_mul_assoc, mul_smul_comm, hcap_sq, smul_smul, smul_smul]
          congr 1; linear_combination dInv * hhd
        · change BrauerHalfDiagram 2 0 at u v
          change MonoidAlgebra R (Equiv.Perm (Fin 0)) at b
          change BrauerAlgebra.glueHalfLinearMap R δ v u b ∈ _
          rw [hcap_b v u b]
          refine subset_span (show b.coeff 1 • cap ∈ {y | _} from ⟨b.coeff 1 • cap, 1, ?_⟩)
          rw [mul_one, smul_mul_assoc, mul_smul_comm, hcap_sq, smul_smul, smul_smul]
          congr 1; linear_combination -b.coeff 1 * hhd
      · refine ⟨fun _ ↦ 1, fun _ ↦ 1, ?_⟩
        dsimp only
        have huniq : (Finset.univ : Finset (BrauerHalfDiagram 2 2)) =
            {BrauerHalfDiagram.id 2} :=
          Finset.ext fun w ↦ ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim w _),
            fun _ ↦ Finset.mem_univ w⟩
        have hg1 : BrauerAlgebra.glueHalfLinearMap R δ (BrauerHalfDiagram.id 2)
            (BrauerHalfDiagram.id 2) 1 = 1 := by
          rw [MonoidAlgebra.one_def, BrauerAlgebra.glueHalfLinearMap_single, one_smul,
            glueHalf_id_two_eq_permToBrauer, ← BrauerAlgebra.one_def]
        have he1 : (∑ u : BrauerHalfDiagram 2 2, ∑ v : BrauerHalfDiagram 2 2,
            ((1 : R) * 1) • BrauerAlgebra.glueHalfLinearMap R δ v u 1) = 1 := by
          rw [huniq, Finset.sum_singleton, Finset.sum_singleton, mul_one, one_smul]; exact hg1
        rw [he1]
        exact ⟨IsIdempotentElem.one, fun u v b ↦ mem_sup_right
          (subset_span (show BrauerAlgebra.glueHalfLinearMap R δ v u b ∈ {y | _} from
            ⟨BrauerAlgebra.glueHalfLinearMap R δ v u b, 1, by simp⟩))⟩ }

end TauCeti.BrauerAlgebra
