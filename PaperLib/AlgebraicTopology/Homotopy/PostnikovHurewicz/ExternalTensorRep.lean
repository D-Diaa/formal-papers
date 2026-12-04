/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Iso
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution
public import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RepresentationTheory.Coinvariants

/-!
# External Tensor Products and Finite Products of Representations

This module provides the representation-theoretic building blocks for the cast-free box tensor
product of projective resolutions of trivial group modules:

* External tensor products `extTensorRep M N : Rep R (G × H)` of `G`- and `H`-representations,
  their functoriality (`extTensorMap`, `extTensorZpowMap`), preservation of free representations
  (`extTensorFreeIso`), and preservation of trivial coinvariants (`coinvariantsExtTensorEquiv`).
* Finite products `piRep M : Rep R K` of `K`-representations, their identification on free
  representations (`piFreeIso`), and their commutation with trivial coinvariants
  (`coinvariantsPiEquiv`).
-/

public section

noncomputable section

open CategoryTheory Limits Representation
open scoped MonoidAlgebra TensorProduct

universe u

open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ExternalTensorRep

/-! ### 1. External tensor product of representations -/

/-- External tensor product `M ⊠_R N` as a `G × H`-representation. -/
abbrev extTensorRep {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (M : Rep.{u} R G) (N : Rep.{u} R H) : Rep.{u} R (G × H) :=
  Rep.of
    { toFun gh := TensorProduct.map (M.ρ gh.1) (N.ρ gh.2)
      map_one' := by
        apply TensorProduct.ext'
        intro m n
        simp [Prod.fst_one, Prod.snd_one]
      map_mul' a b := by
        apply TensorProduct.ext'
        intro m n
        simp [Prod.fst_mul, Prod.snd_mul, Module.End.mul_eq_comp] }

/-- Functoriality of external tensor products on morphisms of representations. -/
def extTensorMap {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    {M₁ M₂ : Rep.{u} R G} {N₁ N₂ : Rep.{u} R H} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    extTensorRep M₁ N₁ ⟶ extTensorRep M₂ N₂ :=
  Rep.ofHom
    { toLinearMap := TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap
      isIntertwining' gh := by
        apply TensorProduct.ext'
        intro m n
        change f.hom (M₁.ρ gh.1 m) ⊗ₜ[R] g.hom (N₁.ρ gh.2 n) =
          M₂.ρ gh.1 (f.hom m) ⊗ₜ[R] N₂.ρ gh.2 (g.hom n)
        rw [Rep.hom_comm_apply f gh.1 m, Rep.hom_comm_apply g gh.2 n] }

@[simp]
theorem extTensorMap_hom {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    {M₁ M₂ : Rep.{u} R G} {N₁ N₂ : Rep.{u} R H} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    (extTensorMap f g).hom.toLinearMap = TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap := by
  exact rfl

@[simp]
theorem extTensorMap_id {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (M : Rep.{u} R G) (N : Rep.{u} R H) :
    extTensorMap (𝟙 M) (𝟙 N) = 𝟙 (extTensorRep M N) := by
  exact Rep.hom_ext (IntertwiningMap.ext (TensorProduct.ext' fun _ _ ↦ rfl))

theorem extTensorMap_comp {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    {M₁ M₂ M₃ : Rep.{u} R G} {N₁ N₂ N₃ : Rep.{u} R H}
    (f₁ : M₁ ⟶ M₂) (f₂ : M₂ ⟶ M₃) (g₁ : N₁ ⟶ N₂) (g₂ : N₂ ⟶ N₃) :
    extTensorMap f₁ g₁ ≫ extTensorMap f₂ g₂ = extTensorMap (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  exact Rep.hom_ext (IntertwiningMap.ext (TensorProduct.ext' fun _ _ ↦ rfl))

/-- External tensor product of `zpowGroupHom`-twisted morphisms. -/
def extTensorZpowMap {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    {M₁ M₂ : Rep.{u} R G} {N₁ N₂ : Rep.{u} R H} (k : ℤ)
    (f : M₁ ⟶ Rep.res (zpowGroupHom G k) M₂) (g : N₁ ⟶ Rep.res (zpowGroupHom H k) N₂) :
    extTensorRep M₁ N₁ ⟶ Rep.res (zpowGroupHom (G × H) k) (extTensorRep M₂ N₂) :=
  Rep.ofHom
    { toLinearMap := TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap
      isIntertwining' gh := by
        apply TensorProduct.ext'
        intro m n
        change f.hom (M₁.ρ gh.1 m) ⊗ₜ[R] g.hom (N₁.ρ gh.2 n) =
          M₂.ρ ((gh ^ k).1) (f.hom m) ⊗ₜ[R] N₂.ρ ((gh ^ k).2) (g.hom n)
        have h1 : (gh ^ k).1 = gh.1 ^ k := rfl
        have h2 : (gh ^ k).2 = gh.2 ^ k := rfl
        rw [h1, h2, Rep.hom_comm_apply f gh.1 m, Rep.hom_comm_apply g gh.2 n]
        rfl }

@[simp]
theorem extTensorZpowMap_hom {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    {M₁ M₂ : Rep.{u} R G} {N₁ N₂ : Rep.{u} R H} (k : ℤ)
    (f : M₁ ⟶ Rep.res (zpowGroupHom G k) M₂) (g : N₁ ⟶ Rep.res (zpowGroupHom H k) N₂) :
    (extTensorZpowMap k f g).hom.toLinearMap =
      TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap := by
  exact rfl

private def monoidAlgebraTensorLEquiv (R G H : Type u) [CommRing R] :
    MonoidAlgebra R G ⊗[R] MonoidAlgebra R H ≃ₗ[R] MonoidAlgebra R (G × H) :=
  TensorProduct.congr (MonoidAlgebra.coeffLinearEquiv R) (MonoidAlgebra.coeffLinearEquiv R) ≪≫ₗ
    finsuppTensorFinsupp' R G H ≪≫ₗ (MonoidAlgebra.coeffLinearEquiv R).symm

private theorem monoidAlgebraTensorLEquiv_single (R : Type u) [CommRing R] {G H : Type u}
    (g : G) (r : R) (h : H) (s : R) :
    monoidAlgebraTensorLEquiv R G H (MonoidAlgebra.single g r ⊗ₜ[R] MonoidAlgebra.single h s) =
      MonoidAlgebra.single (g, h) (r * s) := by
  simp [monoidAlgebraTensorLEquiv]

/-- The external tensor product of free representations is free on the product index type. -/
def extTensorFreeIso {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (α β : Type u) :
    extTensorRep (Rep.free R G α) (Rep.free R H β) ≅ Rep.free R (G × H) (α × β) :=
  let e : (α →₀ MonoidAlgebra R G) ⊗[R] (β →₀ MonoidAlgebra R H) ≃ₗ[R]
      (α × β →₀ MonoidAlgebra R (G × H)) :=
    finsuppTensorFinsupp R R (MonoidAlgebra R G) (MonoidAlgebra R H) α β ≪≫ₗ
      Finsupp.mapRange.linearEquiv (monoidAlgebraTensorLEquiv R G H)
  Rep.mkIso
    { toLinearEquiv := e
      isIntertwining' gh := by
        apply TensorProduct.ext'
        intro f₁ f₂
        induction f₁ using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
        | single a x =>
          induction f₂ using Finsupp.induction_linear with
          | zero => simp
          | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
          | single b y =>
            induction x using MonoidAlgebra.induction_linear with
            | zero => simp
            | add x₁ x₂ hx₁ hx₂ =>
              simp only [Finsupp.single_add, TensorProduct.add_tmul, map_add, hx₁, hx₂]
            | single g r =>
              induction y using MonoidAlgebra.induction_linear with
              | zero => simp
              | add y₁ y₂ hy₁ hy₂ =>
                simp only [Finsupp.single_add, TensorProduct.tmul_add, map_add, hy₁, hy₂]
              | single h s =>
                simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidHom.coe_mk,
                  OneHom.coe_mk, TensorProduct.map_tmul]
                change e (Representation.free R G α gh.1
                      (Finsupp.single a (MonoidAlgebra.single g r)) ⊗ₜ[R]
                    Representation.free R H β gh.2
                      (Finsupp.single b (MonoidAlgebra.single h s))) =
                  Representation.free R (G × H) (α × β) gh
                    (e (Finsupp.single a (MonoidAlgebra.single g r) ⊗ₜ[R]
                      Finsupp.single b (MonoidAlgebra.single h s)))
                simp [e, monoidAlgebraTensorLEquiv_single]
                rfl }

/-! ### 2. Finite product of representations -/

/-- Pointwise product of a family of `K`-representations indexed by a small type `ι`. -/
abbrev piRep {R K : Type u} [CommRing R] [CommGroup K] {ι : Type} (M : ι → Rep.{u} R K) :
    Rep.{u} R K :=
  Rep.of
    ({ toFun k :=
        { toFun (f : ∀ i : ι, (M i).V) i := (M i).ρ k (f i)
          map_add' _ _ := by
            ext i
            exact map_add _ _ _
          map_smul' _ _ := by
            ext i
            exact map_smul _ _ _ }
       map_one' := by
         apply LinearMap.ext
         intro f
         ext i
         simp
       map_mul' a b := by
         apply LinearMap.ext
         intro f
         ext i
         simp [Module.End.mul_eq_comp] } :
      Representation R K (∀ i : ι, (M i).V))

/-- A finite product of free representations is free on the disjoint union of index types. -/
def piFreeIso {R K : Type u} [CommRing R] [CommGroup K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (α : ι → Type u) :
    piRep (fun i ↦ Rep.free R K (α i)) ≅ Rep.free R K (Σ i : ULift.{u} ι, α i.down) :=
  let emb (i : ι) : α i ↪ (Σ j : ULift.{u} ι, α j.down) :=
    ⟨fun a ↦ ⟨ULift.up i, a⟩, fun _ _ h ↦ by
      cases h
      rfl⟩
  let toLin : (∀ i : ι, α i →₀ MonoidAlgebra R K) →ₗ[R]
      ((Σ i : ULift.{u} ι, α i.down) →₀ MonoidAlgebra R K) :=
    { toFun f := ∑ i : ι, Finsupp.lmapDomain (MonoidAlgebra R K) R (emb i) (f i)
      map_add' f g := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' r f := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  let invFun (F : (Σ i : ULift.{u} ι, α i.down) →₀ MonoidAlgebra R K) (i : ι) :
      α i →₀ MonoidAlgebra R K :=
    F.comapDomain (emb i) (emb i).injective.injOn
  have happly : ∀ (i : ι) (u : α i →₀ MonoidAlgebra R K) (j : ι) (a : α j),
      (Finsupp.lmapDomain (MonoidAlgebra R K) R (emb i) u) ⟨ULift.up j, a⟩ =
        if h : j = i then u (h ▸ a) else 0 := by
    intro i u j a
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]
      split_ifs
      · simp
      · simp
    | single b r =>
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      by_cases h : j = i
      · subst h
        simp only [↓reduceDIte]
        by_cases hba : b = a
        · subst hba
          change (Finsupp.single (emb j b) r) (emb j b) = (Finsupp.single b r) b
          rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
        · have hne : (⟨ULift.up j, a⟩ : Σ k : ULift.{u} ι, α k.down) ≠ emb j b :=
            fun heq ↦ hba (by
              cases heq
              rfl)
          rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne (Ne.symm hba)]
      · simp only [h, ↓reduceDIte]
        have hne : (⟨ULift.up j, a⟩ : Σ k : ULift.{u} ι, α k.down) ≠ emb i b :=
          fun heq ↦ h (congrArg (fun p : Σ k : ULift.{u} ι, α k.down ↦ p.1.down) heq)
        exact Finsupp.single_eq_of_ne hne
  have hsum_apply : ∀ (g : ι → (Σ k : ULift.{u} ι, α k.down) →₀ MonoidAlgebra R K)
      (p : Σ k : ULift.{u} ι, α k.down), (∑ j : ι, g j) p = ∑ j : ι, g j p := by
    intro g p
    exact map_sum
      (Finsupp.applyAddHom p :
        ((Σ k : ULift.{u} ι, α k.down) →₀ MonoidAlgebra R K) →+ MonoidAlgebra R K) g Finset.univ
  let e : (∀ i : ι, α i →₀ MonoidAlgebra R K) ≃ₗ[R]
      ((Σ i : ULift.{u} ι, α i.down) →₀ MonoidAlgebra R K) :=
    { toLinearMap := toLin
      invFun := invFun
      left_inv f := by
        funext i
        refine Finsupp.ext fun a ↦ ?_
        change (∑ j : ι, Finsupp.lmapDomain (MonoidAlgebra R K) R (emb j) (f j))
            ⟨ULift.up i, a⟩ = f i a
        rw [hsum_apply, Finset.sum_eq_single i]
        · simpa using happly i (f i) i a
        · intro j _ hji
          simpa [hji.symm] using happly j (f j) i a
        · intro h
          exact absurd (Finset.mem_univ i) h
      right_inv F := by
        refine Finsupp.ext fun ⟨⟨i⟩, a⟩ ↦ ?_
        change (∑ j : ι, Finsupp.lmapDomain (MonoidAlgebra R K) R (emb j) (invFun F j))
            ⟨ULift.up i, a⟩ = F ⟨ULift.up i, a⟩
        rw [hsum_apply, Finset.sum_eq_single i]
        · exact (happly i (invFun F i) i a).trans (by
            simp [invFun, emb]
            rfl)
        · intro j _ hji
          simpa [hji.symm] using happly j (invFun F j) i a
        · intro h
          exact absurd (Finset.mem_univ i) h }
  Rep.mkIso
    { toLinearEquiv := e
      isIntertwining' k := by
        apply LinearMap.ext
        intro f
        change ∑ i : ι, Finsupp.lmapDomain (MonoidAlgebra R K) R (emb i)
              (Representation.free R K (α i) k (f i)) =
          Representation.free R K _ k
            (∑ i : ι, Finsupp.lmapDomain (MonoidAlgebra R K) R (emb i) (f i))
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        induction f i using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
        | single a x =>
          simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Representation.free,
            Representation.finsupp_single] }

/-! ### 3. Coinvariants of external tensor products and finite products -/

private def coinvariantsExtTensorToFun {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (M : Rep.{u} R G) (N : Rep.{u} R H) :
    ((Rep.coinvariantsTensor R (G × H)).obj (Rep.trivial R (G × H) R)).obj (extTensorRep M N) →ₗ[R]
      (((Rep.coinvariantsTensor R G).obj (Rep.trivial R G R)).obj M) ⊗[R]
        (((Rep.coinvariantsTensor R H).obj (Rep.trivial R H R)).obj N) :=
  let toInner (r : R) : M.V ⊗[R] N.V →ₗ[R]
      (((Rep.coinvariantsTensor R G).obj (Rep.trivial R G R)).obj M) ⊗[R]
        (((Rep.coinvariantsTensor R H).obj (Rep.trivial R H R)).obj N) :=
    TensorProduct.lift <| LinearMap.mk₂ R
      (fun (m : M.V) (n : N.V) ↦
        Rep.coinvariantsTensorMk (Rep.trivial R G R) M r m ⊗ₜ[R]
          Rep.coinvariantsTensorMk (Rep.trivial R H R) N 1 n)
      (fun m₁ m₂ n ↦ by rw [map_add, TensorProduct.add_tmul])
      (fun c m n ↦ by rw [map_smul, TensorProduct.smul_tmul'])
      (fun m n₁ n₂ ↦ by rw [map_add, TensorProduct.tmul_add])
      (fun c m n ↦ by rw [map_smul, TensorProduct.tmul_smul])
  let toPair : R →ₗ[R] (M.V ⊗[R] N.V →ₗ[R] _) :=
    { toFun := toInner
      map_add' r₁ r₂ := TensorProduct.ext' fun m n ↦ by
        simp only [toInner, TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.add_apply,
          map_add, TensorProduct.add_tmul]
      map_smul' c r := TensorProduct.ext' fun m n ↦ by
        simp only [toInner, TensorProduct.lift.tmul, LinearMap.mk₂_apply, RingHom.id_apply,
          LinearMap.smul_apply, map_smul, TensorProduct.smul_tmul'] }
  Coinvariants.lift _ (TensorProduct.lift toPair) fun gh ↦ TensorProduct.ext' fun r mn ↦ by
    induction mn using TensorProduct.inductionOn with
    | tmul m n =>
      change Rep.coinvariantsTensorMk (Rep.trivial R G R) M r (M.ρ gh.1 m) ⊗ₜ[R]
          Rep.coinvariantsTensorMk (Rep.trivial R H R) N 1 (N.ρ gh.2 n) =
        Rep.coinvariantsTensorMk (Rep.trivial R G R) M r m ⊗ₜ[R]
          Rep.coinvariantsTensorMk (Rep.trivial R H R) N 1 n
      have h1 : Rep.coinvariantsTensorMk (Rep.trivial R G R) M r (M.ρ gh.1 m) =
          Rep.coinvariantsTensorMk (Rep.trivial R G R) M r m :=
        Coinvariants.mk_self_apply ((Rep.trivial R G R).ρ.tprod M.ρ) gh.1 (r ⊗ₜ[R] m)
      have h2 : Rep.coinvariantsTensorMk (Rep.trivial R H R) N 1 (N.ρ gh.2 n) =
          Rep.coinvariantsTensorMk (Rep.trivial R H R) N 1 n :=
        Coinvariants.mk_self_apply ((Rep.trivial R H R).ρ.tprod N.ρ) gh.2 (1 ⊗ₜ[R] n)
      rw [h1, h2]
    | add x y hx hy =>
      simp only [LinearMap.comp_apply] at hx hy ⊢
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy]

private theorem coinvariantsTensorMk_extTensor_act {R G H : Type u} [CommRing R] [CommGroup G]
    [CommGroup H] (M : Rep.{u} R G) (N : Rep.{u} R H) (g : G) (h : H) (r : R)
    (m : M.V) (n : N.V) :
    Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N) r
        (M.ρ g m ⊗ₜ[R] N.ρ h n) =
      Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N) r (m ⊗ₜ[R] n) :=
  Coinvariants.mk_self_apply
    (((MonoidalCategory.curriedTensor (Rep.{u} R (G × H))).obj
      (Rep.trivial R (G × H) R)).obj (extTensorRep M N)).ρ (g, h) (r ⊗ₜ[R] (m ⊗ₜ[R] n))

private def coinvariantsExtTensorInvInner {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (M : Rep.{u} R G) (N : Rep.{u} R H) (r : R) (m : M.V) :
    ((Rep.coinvariantsTensor R H).obj (Rep.trivial R H R)).obj N →ₗ[R]
      ((Rep.coinvariantsTensor R (G × H)).obj (Rep.trivial R (G × H) R)).obj (extTensorRep M N) :=
  Coinvariants.lift _
    (TensorProduct.lift <| LinearMap.mk₂ R
      (fun (s : R) (n : N.V) ↦
        Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
          (r * s) (m ⊗ₜ[R] n))
      (fun s₁ s₂ n ↦ by
        rw [mul_add, map_add, LinearMap.add_apply])
      (fun c s n ↦ by
        rw [smul_eq_mul, mul_left_comm r c s, ← smul_eq_mul c (r * s), map_smul,
          LinearMap.smul_apply])
      (fun s n₁ n₂ ↦ by rw [TensorProduct.tmul_add, map_add])
      (fun c s n ↦ by rw [TensorProduct.tmul_smul, map_smul]))
    fun h ↦ TensorProduct.ext' fun s n ↦ by
      change Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
          (r * s) (m ⊗ₜ[R] N.ρ h n) =
        Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
          (r * s) (m ⊗ₜ[R] n)
      simpa using coinvariantsTensorMk_extTensor_act M N 1 h (r * s) m n

private def coinvariantsExtTensorInvBilin {R G H : Type u} [CommRing R] [CommGroup G]
    [CommGroup H] (M : Rep.{u} R G) (N : Rep.{u} R H) :
    (Rep.trivial R G R).V →ₗ[R] M.V →ₗ[R]
      (((Rep.coinvariantsTensor R H).obj (Rep.trivial R H R)).obj N →ₗ[R]
        ((Rep.coinvariantsTensor R (G × H)).obj (Rep.trivial R (G × H) R)).obj
          (extTensorRep M N)) :=
  LinearMap.mk₂ R (coinvariantsExtTensorInvInner M N)
    (fun r₁ r₂ m ↦ LinearMap.ext fun y ↦ by
      obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective _ y
      induction y using TensorProduct.inductionOn with
      | tmul s n =>
        change Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            ((r₁ + r₂) * s) (m ⊗ₜ[R] n) =
          Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            (r₁ * s) (m ⊗ₜ[R] n) +
          Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            (r₂ * s) (m ⊗ₜ[R] n)
        rw [add_mul, map_add, LinearMap.add_apply]
      | add u v hu hv =>
        simp only [map_add, LinearMap.add_apply] at hu hv ⊢
        rw [hu, hv])
    (fun c r m ↦ LinearMap.ext fun y ↦ by
      obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective _ y
      induction y using TensorProduct.inductionOn with
      | tmul s n =>
        change Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            ((c • r) * s) (m ⊗ₜ[R] n) =
          c • Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            (r * s) (m ⊗ₜ[R] n)
        rw [smul_mul_assoc, map_smul, LinearMap.smul_apply]
      | add u v hu hv =>
        simp only [map_add, LinearMap.smul_apply] at hu hv ⊢
        rw [hu, hv])
    (fun r m₁ m₂ ↦ LinearMap.ext fun y ↦ by
      obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective _ y
      induction y using TensorProduct.inductionOn with
      | tmul s n =>
        change Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            (r * s) ((m₁ + m₂) ⊗ₜ[R] n) =
          Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            (r * s) (m₁ ⊗ₜ[R] n) +
          Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            (r * s) (m₂ ⊗ₜ[R] n)
        rw [TensorProduct.add_tmul, map_add]
      | add u v hu hv =>
        simp only [map_add, LinearMap.add_apply] at hu hv ⊢
        rw [hu, hv])
    (fun c r m ↦ LinearMap.ext fun y ↦ by
      obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective _ y
      induction y using TensorProduct.inductionOn with
      | tmul s n =>
        change Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            (r * s) ((c • m) ⊗ₜ[R] n) =
          c • Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            (r * s) (m ⊗ₜ[R] n)
        rw [← TensorProduct.smul_tmul', map_smul]
      | add u v hu hv =>
        simp only [map_add, LinearMap.smul_apply] at hu hv ⊢
        rw [hu, hv])

private def coinvariantsExtTensorInvFun {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (M : Rep.{u} R G) (N : Rep.{u} R H) :
    (((Rep.coinvariantsTensor R G).obj (Rep.trivial R G R)).obj M) ⊗[R]
      (((Rep.coinvariantsTensor R H).obj (Rep.trivial R H R)).obj N) →ₗ[R]
      ((Rep.coinvariantsTensor R (G × H)).obj (Rep.trivial R (G × H) R)).obj (extTensorRep M N) :=
  TensorProduct.lift <| Coinvariants.lift _ (TensorProduct.lift (coinvariantsExtTensorInvBilin M N))
    fun g ↦ TensorProduct.ext' fun r m ↦ by
      change coinvariantsExtTensorInvInner M N r (M.ρ g m) =
        coinvariantsExtTensorInvInner M N r m
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective _ y
      induction y using TensorProduct.inductionOn with
      | tmul s n =>
        change Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            (r * s) (M.ρ g m ⊗ₜ[R] n) =
          Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
            (r * s) (m ⊗ₜ[R] n)
        simpa using coinvariantsTensorMk_extTensor_act M N g 1 (r * s) m n
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

/-- Trivial coinvariants of an external tensor product split as the tensor product of
trivial coinvariants. -/
def coinvariantsExtTensorEquiv {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (M : Rep.{u} R G) (N : Rep.{u} R H) :
    ((Rep.coinvariantsTensor R (G × H)).obj (Rep.trivial R (G × H) R)).obj (extTensorRep M N) ≅
      ModuleCat.of R
        ((((Rep.coinvariantsTensor R G).obj (Rep.trivial R G R)).obj M) ⊗[R]
          (((Rep.coinvariantsTensor R H).obj (Rep.trivial R H R)).obj N)) :=
  let toFun := coinvariantsExtTensorToFun M N
  let invFun := coinvariantsExtTensorInvFun M N
  ({ toFun := toFun
     map_add' := toFun.map_add
     map_smul' := toFun.map_smul
     invFun := invFun
     left_inv z := by
       obtain ⟨z, rfl⟩ := Coinvariants.mk_surjective _ z
       induction z using TensorProduct.inductionOn with
       | tmul r mn =>
         induction mn using TensorProduct.inductionOn with
         | tmul m n =>
           change Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
               (r * 1) (m ⊗ₜ[R] n) =
             Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
               r (m ⊗ₜ[R] n)
           rw [mul_one]
         | add a b ha hb =>
           rw [TensorProduct.tmul_add, map_add, map_add, map_add, ha, hb]
       | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
     right_inv w := by
       induction w using TensorProduct.inductionOn with
       | tmul x y =>
         obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ x
         obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective _ y
         induction x using TensorProduct.inductionOn with
         | tmul r m =>
           induction y using TensorProduct.inductionOn with
           | tmul s n =>
             change Rep.coinvariantsTensorMk (Rep.trivial R G R) M (r * s) m ⊗ₜ[R]
                 Rep.coinvariantsTensorMk (Rep.trivial R H R) N 1 n =
               Rep.coinvariantsTensorMk (Rep.trivial R G R) M r m ⊗ₜ[R]
                 Rep.coinvariantsTensorMk (Rep.trivial R H R) N s n
             rw [show r * s = s • r by simp [mul_comm], map_smul, LinearMap.smul_apply,
               TensorProduct.smul_tmul, ← LinearMap.smul_apply, ← map_smul, smul_eq_mul, mul_one]
           | add c d hc hd =>
             rw [map_add, TensorProduct.tmul_add, map_add, map_add, hc, hd]
         | add a b ha hb =>
           rw [map_add, TensorProduct.add_tmul, map_add, map_add, ha, hb]
       | add u v hu hv => rw [map_add, map_add, hu, hv] } :
    _ ≃ₗ[R] _).toModuleIso

/-- Formula for `coinvariantsExtTensorEquiv.hom` on elementary coinvariant tensors. -/
theorem coinvariantsExtTensorEquiv_hom_mk {R G H : Type u} [CommRing R] [CommGroup G]
    [CommGroup H] (M : Rep.{u} R G) (N : Rep.{u} R H) (r : R) (m : M.V) (n : N.V) :
    (coinvariantsExtTensorEquiv M N).hom.hom
        (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N) r (m ⊗ₜ[R] n)) =
      Rep.coinvariantsTensorMk (Rep.trivial R G R) M r m ⊗ₜ[R]
        Rep.coinvariantsTensorMk (Rep.trivial R H R) N 1 n := by
  exact rfl

/-- Formula for `coinvariantsExtTensorEquiv.inv` on elementary tensors of coinvariants. -/
theorem coinvariantsExtTensorEquiv_inv_tmul {R G H : Type u} [CommRing R] [CommGroup G]
    [CommGroup H] (M : Rep.{u} R G) (N : Rep.{u} R H) (r s : R) (m : M.V) (n : N.V) :
    (coinvariantsExtTensorEquiv M N).inv.hom
        (Rep.coinvariantsTensorMk (Rep.trivial R G R) M r m ⊗ₜ[R]
          Rep.coinvariantsTensorMk (Rep.trivial R H R) N s n) =
      Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M N)
        (r * s) (m ⊗ₜ[R] n) := by
  exact rfl

/-- Trivial coinvariants commute with finite products of representations. -/
def coinvariantsPiEquiv {R K : Type u} [CommRing R] [CommGroup K] {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → Rep.{u} R K) :
    ((Rep.coinvariantsTensor R K).obj (Rep.trivial R K R)).obj (piRep M) ≅
      ModuleCat.of R
        (∀ i : ι, ((Rep.coinvariantsTensor R K).obj (Rep.trivial R K R)).obj (M i)) :=
  let proj (i : ι) : piRep M ⟶ M i :=
    Rep.ofHom
      { toFun (f : ∀ j : ι, (M j).V) := f i
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        isIntertwining' _ := rfl }
  let incl (i : ι) : M i ⟶ piRep M :=
    Rep.ofHom
      { toFun x := (Pi.single i x : ∀ j : ι, (M j).V)
        map_add' _ _ := Pi.single_add i _ _
        map_smul' _ _ := Pi.single_smul i _ _
        isIntertwining' k := by
          apply LinearMap.ext
          intro x
          ext j
          by_cases h : j = i
          · subst h
            simp
          · simp [h] }
  let toFun : ((Rep.coinvariantsTensor R K).obj (Rep.trivial R K R)).obj (piRep M) →ₗ[R]
      (∀ i : ι, ((Rep.coinvariantsTensor R K).obj (Rep.trivial R K R)).obj (M i)) :=
    LinearMap.pi fun i ↦ (((Rep.coinvariantsTensor R K).obj (Rep.trivial R K R)).map (proj i)).hom
  let invFun : (∀ i : ι, ((Rep.coinvariantsTensor R K).obj (Rep.trivial R K R)).obj (M i)) →ₗ[R]
      ((Rep.coinvariantsTensor R K).obj (Rep.trivial R K R)).obj (piRep M) :=
    { toFun v := ∑ i : ι, (((Rep.coinvariantsTensor R K).obj (Rep.trivial R K R)).map (incl i)).hom
        (v i)
      map_add' u v := by simp [Finset.sum_add_distrib]
      map_smul' r v := by simp [Finset.smul_sum] }
  ({ toFun := toFun
     map_add' := toFun.map_add
     map_smul' := toFun.map_smul
     invFun := invFun
     left_inv z := by
       obtain ⟨z, rfl⟩ := Coinvariants.mk_surjective _ z
       induction z using TensorProduct.inductionOn with
       | tmul r f =>
         change ∑ i : ι, Rep.coinvariantsTensorMk (Rep.trivial R K R) (piRep M) r
             (Pi.single i (f i)) =
           Rep.coinvariantsTensorMk (Rep.trivial R K R) (piRep M) r f
         rw [← map_sum, Finset.univ_sum_single]
       | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
     right_inv v := by
       ext i
       simp only [toFun, invFun, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
       rw [Finset.sum_eq_single i]
       · have h : incl i ≫ proj i = 𝟙 (M i) := by
           refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
           change (Pi.single i x : ∀ j : ι, (M j).V) i = x
           simp
         change ((((Rep.coinvariantsTensor R K).obj _).map (incl i) ≫
           ((Rep.coinvariantsTensor R K).obj _).map (proj i)).hom (v i)) = v i
         rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]
         rfl
       · intro j _ hji
         have h : incl j ≫ proj i = 0 := by
           refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
           change (Pi.single j x : ∀ k : ι, (M k).V) i = 0
           simp [hji.symm]
         change ((((Rep.coinvariantsTensor R K).obj _).map (incl j) ≫
           ((Rep.coinvariantsTensor R K).obj _).map (proj i)).hom (v j)) = 0
         rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_zero]
         rfl
       · intro h
         exact absurd (Finset.mem_univ i) h } :
    _ ≃ₗ[R] _).toModuleIso

/-- Formula for `coinvariantsPiEquiv.hom` on elementary coinvariant tensors. -/
theorem coinvariantsPiEquiv_hom_mk {R K : Type u} [CommRing R] [CommGroup K] {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → Rep.{u} R K) (r : R) (f : (piRep M).V) (i : ι) :
    (coinvariantsPiEquiv M).hom.hom
        (Rep.coinvariantsTensorMk (Rep.trivial R K R) (piRep M) r f) i =
      Rep.coinvariantsTensorMk (Rep.trivial R K R) (M i) r (f i) := by
  exact rfl

/-! ### 4. Box chain complex and its coinvariant identification -/

/-- Degree-cast morphism in a chain complex of representations. -/
def repCast {R G : Type u} [CommRing R] [Group G]
    (Q : ChainComplex (Rep.{u} R G) ℕ) {i j : ℕ} (h : i = j) : Q.X i ⟶ Q.X j :=
  eqToHom (congrArg Q.X h)

theorem repCast_refl {R G : Type u} [CommRing R] [Group G]
    (Q : ChainComplex (Rep.{u} R G) ℕ) (i : ℕ) (h : i = i) :
    (repCast Q h).hom.toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rfl

theorem repCast_comp {R G : Type u} [CommRing R] [Group G]
    (Q : ChainComplex (Rep.{u} R G) ℕ) {i j k : ℕ} (h₁ : i = j) (h₂ : j = k) :
    (repCast Q h₂).hom.toLinearMap.comp (repCast Q h₁).hom.toLinearMap =
      (repCast Q (h₁.trans h₂)).hom.toLinearMap := by
  subst h₁
  subst h₂
  apply LinearMap.ext
  intro x
  rfl

theorem repCast_comp_d {R G : Type u} [CommRing R] [Group G]
    (Q : ChainComplex (Rep.{u} R G) ℕ) {i i' j j' : ℕ} (hi : i = i') (hj : j = j') :
    (Q.d i' j').hom.toLinearMap.comp (repCast Q hi).hom.toLinearMap =
      (repCast Q hj).hom.toLinearMap.comp (Q.d i j).hom.toLinearMap := by
  subst hi
  subst hj
  apply LinearMap.ext
  intro x
  rfl

/-- Degree-cast morphism in a chain complex of modules. -/
def modCast {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) {i j : ℕ} (h : i = j) : C.X i ⟶ C.X j :=
  eqToHom (congrArg C.X h)

theorem modCast_refl {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (i : ℕ) (h : i = i) :
    (modCast C h).hom = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rfl

theorem modCast_comp {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) {i j k : ℕ} (h₁ : i = j) (h₂ : j = k) :
    (modCast C h₂).hom.comp (modCast C h₁).hom = (modCast C (h₁.trans h₂)).hom := by
  subst h₁
  subst h₂
  apply LinearMap.ext
  intro x
  rfl

theorem modCast_comp_d {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) {i i' j j' : ℕ} (hi : i = i') (hj : j = j') :
    (C.d i' j').hom.comp (modCast C hi).hom = (modCast C hj).hom.comp (C.d i j).hom := by
  subst hi
  subst hj
  apply LinearMap.ext
  intro x
  rfl

theorem modCast_comp_chainMap {R : Type u} [CommRing R]
    {C D : ChainComplex (ModuleCat.{u} R) ℕ} (φ : C ⟶ D) {i j : ℕ} (h : i = j) :
    (φ.f j).hom.comp (modCast C h).hom = (modCast D h).hom.comp (φ.f i).hom := by
  subst h
  apply LinearMap.ext
  intro x
  rfl

theorem tensorProduct_map_comp_apply {R : Type u} [CommRing R]
    {M₁ M₂ M₃ N₁ N₂ N₃ : Type u}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]
    (f₂ : M₂ →ₗ[R] M₃) (f₁ : M₁ →ₗ[R] M₂) (g₂ : N₂ →ₗ[R] N₃) (g₁ : N₁ →ₗ[R] N₂)
    (t : M₁ ⊗[R] N₁) :
    TensorProduct.map f₂ g₂ (TensorProduct.map f₁ g₁ t) =
      TensorProduct.map (f₂.comp f₁) (g₂.comp g₁) t := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp [hu, hv]
  | tmul x y => rfl

theorem coinvariantsExtTensorEquiv_repCast {R G H : Type u} [CommRing R] [CommGroup G]
    [CommGroup H] {M₁ M₂ : Rep.{u} R G} (P₂ : ChainComplex (Rep.{u} R H) ℕ)
    (f : M₁ ⟶ M₂) {i j : ℕ} (h : i = j) (r : R) (t : M₁.V ⊗[R] (P₂.X i).V) :
    (coinvariantsExtTensorEquiv M₂ (P₂.X j)).hom.hom
        (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M₂ (P₂.X j)) r
          (TensorProduct.map f.hom.toLinearMap (repCast P₂ h).hom.toLinearMap t)) =
      TensorProduct.map (((Rep.coinvariantsTensor R G).obj (Rep.trivial R G R)).map f).hom
          (modCast (P₂.coinvariantsTensorObj (Rep.trivial R H R)) h).hom
        ((coinvariantsExtTensorEquiv M₁ (P₂.X i)).hom.hom
          (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (extTensorRep M₁ (P₂.X i)) r t)) := by
  subst h
  induction t using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add] at hu hv ⊢
    rw [hu, hv]
  | tmul x y =>
    rw [repCast_refl, modCast_refl, TensorProduct.map_tmul, LinearMap.id_apply,
      coinvariantsExtTensorEquiv_hom_mk, coinvariantsExtTensorEquiv_hom_mk,
      TensorProduct.map_tmul, LinearMap.id_apply]
    rfl

/-- Degree-`n` term `∏_{a : Fin (n+1)} P_a ⊠_R Q_{n-a}` of the box tensor product complex. -/
abbrev boxObj {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P : ChainComplex (Rep.{u} R G) ℕ) (Q : ChainComplex (Rep.{u} R H) ℕ) (n : ℕ) :
    Rep.{u} R (G × H) :=
  piRep fun a : Fin (n + 1) ↦ extTensorRep (P.X a.1) (Q.X (n - a.1))

/-- Differential `boxObj P Q (n + 1) ⟶ boxObj P Q n` of the box tensor product complex. -/
def boxD {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P : ChainComplex (Rep.{u} R G) ℕ) (Q : ChainComplex (Rep.{u} R H) ℕ) (n : ℕ) :
    boxObj P Q (n + 1) ⟶ boxObj P Q n :=
  Rep.ofHom
    { toFun f a :=
        TensorProduct.map (P.d (a.1 + 1) a.1).hom.toLinearMap
          (repCast Q (Nat.succ_sub_succ n a.1)).hom.toLinearMap (f a.succ) +
        (-1 : R) ^ a.1 • TensorProduct.map (LinearMap.id (R := R) (M := (P.X a.1).V))
          (Q.d (n + 1 - a.1) (n - a.1)).hom.toLinearMap (f a.castSucc)
      map_add' f g := by
        funext a
        simp only [Pi.add_apply, map_add, smul_add]
        abel
      map_smul' r f := by
        funext a
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add,
          smul_comm r ((-1 : R) ^ a.1)]
      isIntertwining' gh := by
        apply LinearMap.ext
        intro f
        funext a
        change TensorProduct.map (P.d (a.1 + 1) a.1).hom.toLinearMap
              (repCast Q (Nat.succ_sub_succ n a.1)).hom.toLinearMap
              (TensorProduct.map ((P.X (a.1 + 1)).ρ gh.1)
                ((Q.X (n + 1 - a.succ.1)).ρ gh.2) (f a.succ)) +
            (-1 : R) ^ a.1 • TensorProduct.map (LinearMap.id (R := R) (M := (P.X a.1).V))
              (Q.d (n + 1 - a.1) (n - a.1)).hom.toLinearMap
              (TensorProduct.map ((P.X a.1).ρ gh.1)
                ((Q.X (n + 1 - a.1)).ρ gh.2) (f a.castSucc)) =
          TensorProduct.map ((P.X a.1).ρ gh.1) ((Q.X (n - a.1)).ρ gh.2)
            (TensorProduct.map (P.d (a.1 + 1) a.1).hom.toLinearMap
                (repCast Q (Nat.succ_sub_succ n a.1)).hom.toLinearMap (f a.succ) +
              (-1 : R) ^ a.1 • TensorProduct.map (LinearMap.id (R := R) (M := (P.X a.1).V))
                (Q.d (n + 1 - a.1) (n - a.1)).hom.toLinearMap (f a.castSucc))
        rw [map_add, map_smul]
        congr 1
        · induction f a.succ using TensorProduct.inductionOn with
          | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
          | tmul m x => simp [Rep.hom_comm_apply]
        · congr 1
          induction f a.castSucc using TensorProduct.inductionOn with
          | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
          | tmul m x => simp [Rep.hom_comm_apply] }

theorem boxD_apply {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P : ChainComplex (Rep.{u} R G) ℕ) (Q : ChainComplex (Rep.{u} R H) ℕ) (n : ℕ)
    (f : (boxObj P Q (n + 1)).V) (a : Fin (n + 1)) :
    (boxD P Q n).hom f a =
      TensorProduct.map (P.d (a.1 + 1) a.1).hom.toLinearMap
        (repCast Q (Nat.succ_sub_succ n a.1)).hom.toLinearMap (f a.succ) +
      (-1 : R) ^ a.1 • TensorProduct.map (LinearMap.id (R := R) (M := (P.X a.1).V))
        (Q.d (n + 1 - a.1) (n - a.1)).hom.toLinearMap (f a.castSucc) := by
  exact rfl

/-- Box tensor product chain complex of two chain complexes of representations. -/
@[expose]
def boxComplex {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P : ChainComplex (Rep.{u} R G) ℕ) (Q : ChainComplex (Rep.{u} R H) ℕ) :
    ChainComplex (Rep.{u} R (G × H)) ℕ where
  X := boxObj P Q
  d i j := if h : j + 1 = i then eqToHom (congrArg _ h.symm) ≫ boxD P Q j else 0
  shape _ _ h := dite_eq_right fun h' ↦ absurd h' h
  d_comp_d' i j k hij hjk := by
    obtain rfl : j + 1 = i := by simpa using hij
    obtain rfl : k + 1 = j := by simpa using hjk
    simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
    refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun f ↦ funext fun a ↦ ?_))
    change (boxD P Q k).hom ((boxD P Q (k + 1)).hom f) a = 0
    have hP : (P.d (a.1 + 1) a.1).hom.toLinearMap.comp
        (P.d (a.succ.1 + 1) a.succ.1).hom.toLinearMap = 0 := by
      apply LinearMap.ext
      intro x
      exact congrArg (fun φ : P.X (a.succ.1 + 1) ⟶ P.X a.1 ↦ φ.hom x)
        (P.d_comp_d (a.succ.1 + 1) (a.1 + 1) a.1)
    have hQ : (Q.d (k + 1 - a.1) (k - a.1)).hom.toLinearMap.comp
        (Q.d (k + 1 + 1 - a.castSucc.1) (k + 1 - a.castSucc.1)).hom.toLinearMap = 0 := by
      apply LinearMap.ext
      intro x
      exact congrArg (fun φ : Q.X (k + 1 + 1 - a.castSucc.1) ⟶ Q.X (k - a.1) ↦ φ.hom x)
        (Q.d_comp_d (k + 1 + 1 - a.castSucc.1) (k + 1 - a.1) (k - a.1))
    rw [boxD_apply, boxD_apply, boxD_apply]
    have hmid : a.succ.castSucc = a.castSucc.succ := by
      ext
      simp
    have hf : f a.succ.castSucc = f a.castSucc.succ := eq_of_heq (congr_arg_heq f hmid)
    simp only [map_add, map_smul, smul_add, smul_smul, tensorProduct_map_comp_apply]
    have h1 : TensorProduct.map ((P.d (a.1 + 1) a.1).hom.toLinearMap.comp
          (P.d (a.succ.1 + 1) a.succ.1).hom.toLinearMap)
          ((repCast Q (Nat.succ_sub_succ k a.1)).hom.toLinearMap.comp
            (repCast Q (Nat.succ_sub_succ (k + 1) a.succ.1)).hom.toLinearMap)
          (f a.succ.succ) = 0 := by
      rw [hP, TensorProduct.map_zero_left, LinearMap.zero_apply]
    have h4 : TensorProduct.map (LinearMap.id.comp LinearMap.id)
          ((Q.d (k + 1 - a.1) (k - a.1)).hom.toLinearMap.comp
            (Q.d (k + 1 + 1 - a.castSucc.1) (k + 1 - a.castSucc.1)).hom.toLinearMap)
          (f a.castSucc.castSucc) = 0 := by
      rw [hQ, TensorProduct.map_zero_right, LinearMap.zero_apply]
    rw [h1, h4, zero_add, smul_zero, add_zero]
    have hcomm : TensorProduct.map ((P.d (a.1 + 1) a.1).hom.toLinearMap.comp LinearMap.id)
          ((repCast Q (Nat.succ_sub_succ k a.1)).hom.toLinearMap.comp
            (Q.d (k + 1 + 1 - a.succ.1) (k + 1 - a.succ.1)).hom.toLinearMap)
          (f a.succ.castSucc) =
        TensorProduct.map (LinearMap.id.comp (P.d (a.castSucc.1 + 1) a.castSucc.1).hom.toLinearMap)
          ((Q.d (k + 1 - a.1) (k - a.1)).hom.toLinearMap.comp
            (repCast Q (Nat.succ_sub_succ (k + 1) a.castSucc.1)).hom.toLinearMap)
          (f a.castSucc.succ) := by
      rw [LinearMap.comp_id, LinearMap.id_comp, hf,
        repCast_comp_d Q (Nat.succ_sub_succ (k + 1) a.1) (Nat.succ_sub_succ k a.1)]
      rfl
    have hsign : (-1 : R) ^ a.succ.1 + (-1 : R) ^ a.1 = 0 := by
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_add_cancel]
    rw [hcomm, ← add_smul, hsign, zero_smul]

theorem boxComplex_X {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P : ChainComplex (Rep.{u} R G) ℕ) (Q : ChainComplex (Rep.{u} R H) ℕ) (n : ℕ) :
    (boxComplex P Q).X n = boxObj P Q n := by
  exact rfl

theorem boxComplex_d_succ {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P : ChainComplex (Rep.{u} R G) ℕ) (Q : ChainComplex (Rep.{u} R H) ℕ) (n : ℕ) :
    (boxComplex P Q).d (n + 1) n = boxD P Q n := by
  simp [boxComplex]

/-- Degreewise identification of the coinvariants of `boxComplex P₁ P₂` with the box tensor
product of the coinvariant complexes. -/
def boxCoinvIso {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P₁ : ChainComplex (Rep.{u} R G) ℕ) (P₂ : ChainComplex (Rep.{u} R H) ℕ) (n : ℕ) :
    ((boxComplex P₁ P₂).coinvariantsTensorObj (Rep.trivial R (G × H) R)).X n ≅
      ModuleCat.of R (∀ a : Fin (n + 1),
        ((P₁.coinvariantsTensorObj (Rep.trivial R G R)).X a.1) ⊗[R]
          ((P₂.coinvariantsTensorObj (Rep.trivial R H R)).X (n - a.1))) :=
  coinvariantsPiEquiv (fun a : Fin (n + 1) ↦ extTensorRep (P₁.X a.1) (P₂.X (n - a.1))) ≪≫
    (LinearEquiv.piCongrRight fun a : Fin (n + 1) ↦
      (coinvariantsExtTensorEquiv (P₁.X a.1) (P₂.X (n - a.1))).toLinearEquiv).toModuleIso

theorem boxCoinvIso_hom_mk {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P₁ : ChainComplex (Rep.{u} R G) ℕ) (P₂ : ChainComplex (Rep.{u} R H) ℕ)
    (n : ℕ) (r : R) (f : (boxObj P₁ P₂ n).V) (a : Fin (n + 1)) :
    (boxCoinvIso P₁ P₂ n).hom.hom
        (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (boxObj P₁ P₂ n) r f) a =
      (coinvariantsExtTensorEquiv (P₁.X a.1) (P₂.X (n - a.1))).hom.hom
        (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R)
          (extTensorRep (P₁.X a.1) (P₂.X (n - a.1))) r (f a)) := by
  change (coinvariantsExtTensorEquiv (P₁.X a.1) (P₂.X (n - a.1))).hom.hom
    ((coinvariantsPiEquiv (fun b : Fin (n + 1) ↦ extTensorRep (P₁.X b.1) (P₂.X (n - b.1)))).hom.hom
      (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (boxObj P₁ P₂ n) r f) a) = _
  rw [coinvariantsPiEquiv_hom_mk]

/-- Differential on the split coinvariant complex of `boxComplex P₁ P₂`. -/
def boxDC {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P₁ : ChainComplex (Rep.{u} R G) ℕ) (P₂ : ChainComplex (Rep.{u} R H) ℕ) (n : ℕ) :
    ModuleCat.of R (∀ a : Fin (n + 2),
        ((P₁.coinvariantsTensorObj (Rep.trivial R G R)).X a.1) ⊗[R]
          ((P₂.coinvariantsTensorObj (Rep.trivial R H R)).X (n + 1 - a.1))) ⟶
      ModuleCat.of R (∀ a : Fin (n + 1),
        ((P₁.coinvariantsTensorObj (Rep.trivial R G R)).X a.1) ⊗[R]
          ((P₂.coinvariantsTensorObj (Rep.trivial R H R)).X (n - a.1))) :=
  let C₁ := P₁.coinvariantsTensorObj (Rep.trivial R G R)
  let C₂ := P₂.coinvariantsTensorObj (Rep.trivial R H R)
  ModuleCat.ofHom
    { toFun v a :=
        TensorProduct.map (C₁.d (a.1 + 1) a.1).hom
          (modCast C₂ (Nat.succ_sub_succ n a.1)).hom (v a.succ) +
        (-1 : R) ^ a.1 • TensorProduct.map (LinearMap.id (R := R) (M := C₁.X a.1))
          (C₂.d (n + 1 - a.1) (n - a.1)).hom (v a.castSucc)
      map_add' u v := by
        funext a
        simp only [Pi.add_apply, map_add, smul_add]
        abel
      map_smul' r v := by
        funext a
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add,
          smul_comm r ((-1 : R) ^ a.1)] }

theorem boxDC_apply {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P₁ : ChainComplex (Rep.{u} R G) ℕ) (P₂ : ChainComplex (Rep.{u} R H) ℕ) (n : ℕ)
    (v : ∀ a : Fin (n + 2),
      ((P₁.coinvariantsTensorObj (Rep.trivial R G R)).X a.1) ⊗[R]
        ((P₂.coinvariantsTensorObj (Rep.trivial R H R)).X (n + 1 - a.1)))
    (a : Fin (n + 1)) :
    (boxDC P₁ P₂ n).hom v a =
      TensorProduct.map ((P₁.coinvariantsTensorObj (Rep.trivial R G R)).d (a.1 + 1) a.1).hom
        (modCast (P₂.coinvariantsTensorObj (Rep.trivial R H R)) (Nat.succ_sub_succ n a.1)).hom
        (v a.succ) +
      (-1 : R) ^ a.1 • TensorProduct.map
        (LinearMap.id (R := R) (M := (P₁.coinvariantsTensorObj (Rep.trivial R G R)).X a.1))
        ((P₂.coinvariantsTensorObj (Rep.trivial R H R)).d (n + 1 - a.1) (n - a.1)).hom
        (v a.castSucc) := by
  exact rfl

theorem boxCoinvIso_d {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P₁ : ChainComplex (Rep.{u} R G) ℕ) (P₂ : ChainComplex (Rep.{u} R H) ℕ) (n : ℕ) :
    ((boxComplex P₁ P₂).coinvariantsTensorObj (Rep.trivial R (G × H) R)).d (n + 1) n ≫
        (boxCoinvIso P₁ P₂ n).hom =
      (boxCoinvIso P₁ P₂ (n + 1)).hom ≫ boxDC P₁ P₂ n := by
  refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun r (f : (boxObj P₁ P₂ (n + 1)).V) ↦ ?_)
  simp only [ModuleCat.hom_comp, Functor.mapHomologicalComplex_obj_d, boxComplex_d_succ]
  funext a
  change (boxCoinvIso P₁ P₂ n).hom.hom
      (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (boxObj P₁ P₂ n) r
        ((boxD P₁ P₂ n).hom f)) a =
    (boxDC P₁ P₂ n).hom ((boxCoinvIso P₁ P₂ (n + 1)).hom.hom
      (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R) (boxObj P₁ P₂ (n + 1)) r f)) a
  rw [boxDC_apply, boxCoinvIso_hom_mk, boxCoinvIso_hom_mk, boxCoinvIso_hom_mk,
    boxD_apply, map_add, map_add, map_smul, map_smul]
  congr 1
  · exact coinvariantsExtTensorEquiv_repCast P₂ (P₁.d (a.1 + 1) a.1)
      (Nat.succ_sub_succ n a.1) r (f a.succ)
  · congr 1
    induction f a.castSucc using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [map_add] at hu hv ⊢
      rw [hu, hv]
    | tmul x y =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply, coinvariantsExtTensorEquiv_hom_mk,
        coinvariantsExtTensorEquiv_hom_mk, TensorProduct.map_tmul, LinearMap.id_apply]
      rfl

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ExternalTensorRep
