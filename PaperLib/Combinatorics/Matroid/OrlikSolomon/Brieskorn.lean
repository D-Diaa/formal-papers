/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial
public import PaperLib.Combinatorics.Matroid.OrlikSolomon.Basic

/-!
# Orlik–Solomon Algebra: Functoriality and Brieskorn's Decomposition

Constructs matroid-isomorphism functoriality `PaperLib.Matroid.osMapOfIso` on Orlik–Solomon pieces
`PaperLib.Matroid.OSPiece k M r`, flat restriction and inclusion maps
`PaperLib.Matroid.osRestrictMap` and `PaperLib.Matroid.osIncludeMap`, and Brieskorn's canonical
decomposition `PaperLib.Matroid.osPieceBrieskornEquiv`
($\mathrm{OS}_{M, r} \simeq_k \prod_{\mathrm{rk}(F) = r} \mathrm{OS}_{M|_F, r}$) for any finite
matroid `M` over a commutative ring `k`.

## Main definitions

- `PaperLib.Matroid.isoLinMap`, `PaperLib.Matroid.osMapOfIsoLinear`,
  `PaperLib.Matroid.osMapOfIso`: functoriality of `OSPiece k M r` under `M.Iso N`.
- `PaperLib.Matroid.resLinMap`, `PaperLib.Matroid.incLinMap`, `PaperLib.Matroid.osRestrictMap`,
  `PaperLib.Matroid.osIncludeMap`: flat restriction and inclusion homomorphisms on Orlik–Solomon
  pieces.
- `PaperLib.Matroid.osPieceBrieskornEquiv`: Brieskorn's decomposition
  $\mathrm{OS}_{M, r} \simeq_k \prod_{\mathrm{rk}(F) = r} \mathrm{OS}_{M|_F, r}$.
- `PaperLib.Matroid.contractFlatOrderIso`: order isomorphism `Set.Ici F ≃o (M ／ F).Flat`.

## Main results

- `PaperLib.Matroid.osMapOfIso_refl`, `PaperLib.Matroid.osMapOfIso_trans`,
  `PaperLib.Matroid.osBoundary_comp_osMapOfIso`: functoriality laws and compatibility with
  `osBoundary`.
- `PaperLib.Matroid.osRestrictMap_osIncludeMap_self`,
  `PaperLib.Matroid.osRestrictMap_osIncludeMap_of_ne`,
  `PaperLib.Matroid.sum_osIncludeMap_osRestrictMap`: orthogonal idempotent decomposition across
  rank-`r` flats.
- `PaperLib.Matroid.contract_flat_rank`, `PaperLib.Matroid.rk_orderIso_apply`,
  `PaperLib.Matroid.contract_isFlat_iff_of_flat`: rank and flat-lattice lemmas for contractions.

## References

- P. Orlik and L. Solomon, *Combinatorics and topology of complements of hyperplanes*,
  Invent. Math. 56 (1980), 167–189, DOI `10.1007/BF01392549`.
- P. Orlik and H. Terao, *Arrangements of Hyperplanes*, Grundlehren Math. Wiss. 300,
  Springer, 1992, DOI `10.1007/978-3-662-02772-1`.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open Set Function
open scoped BigOperators

namespace PaperLib.Matroid

open _root_.Matroid

private theorem exteriorAlgebra_map_comp {k V W' U : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] [AddCommGroup W'] [Module k W'] [AddCommGroup U] [Module k U]
    (g : W' →ₗ[k] U) (f : V →ₗ[k] W') (x : ExteriorAlgebra k V) :
    ExteriorAlgebra.map (g.comp f) x = ExteriorAlgebra.map g (ExteriorAlgebra.map f x) := by
  induction x using ExteriorAlgebra.induction <;> simp [*]

private theorem exteriorAlgebra_map_id {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (x : ExteriorAlgebra k V) : ExteriorAlgebra.map (LinearMap.id : V →ₗ[k] V) x = x := by
  induction x using ExteriorAlgebra.induction <;> simp [*]

section BrieskornDecomposition

/-- Pushforward linear map on ground-set chains induced by a matroid isomorphism `M.Iso N`. -/
noncomputable def isoLinMap (k : Type*) [CommRing k] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) : (M.E →₀ k) →ₗ[k] (N.E →₀ k) :=
  Finsupp.lmapDomain k k e.toEquiv

/-- Evaluation of `isoLinMap` on a single basis element. -/
@[simp] theorem isoLinMap_single {k : Type*} [CommRing k] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) (a : M.E) (c : k) :
    isoLinMap k e (Finsupp.single a c) = Finsupp.single (e.toEquiv a) c := by
  simp [isoLinMap]

/-- `ExteriorAlgebra.map (isoLinMap k e)` acts on `extProd n f` by composing with `e.toEquiv`. -/
theorem isoAlgMap_extProd {k : Type*} [CommRing k] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) (n : ℕ) (f : Fin n → M.E) :
    ExteriorAlgebra.map (isoLinMap k e) (extProd (k := k) n f) =
      extProd (k := k) n (e.toEquiv ∘ f) := by
  rw [extProd_def, extProd_def, ExteriorAlgebra.map_apply_ιMulti]
  congr 1; ext i; simp [isoLinMap_single]

/-- `augLinear` commutes with `isoLinMap`. -/
@[simp] theorem augLinear_comp_isoLinMap {k : Type*} [CommRing k] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    (augLinear k N.E).comp (isoLinMap k e) = augLinear k M.E :=
  augLinear_comp_lmapDomain k M.E e.toEquiv

/-- Linear map `OSPiece k M r →ₗ[k] OSPiece k N r` induced by `φ : M.Iso N`. -/
noncomputable def osMapOfIsoLinear (k : Type*) [CommRing k] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (φ : M.Iso N) (r : ℕ) :
    OSPiece k M r →ₗ[k] OSPiece k N r :=
  osMapOfLinearMap (ExteriorAlgebra.map (isoLinMap k φ)).toLinearMap
    (fun f ↦ by simp [isoAlgMap_extProd, extProd_mem_extGrade])
    fun c s hcs f g hf hC ↦ by
      refine ⟨osGen k N hcs (φ.toEquiv ∘ f) (φ.toEquiv ∘ g), ?_, ?_⟩
      · have hCsub : Set.range (Subtype.val ∘ f) ⊆ M.E := fun _ ⟨i, hi⟩ ↦ hi ▸ (f i).2
        have himg : Set.range (Subtype.val ∘ (φ.toEquiv ∘ f)) =
            φ.image (Set.range (Subtype.val ∘ f)) := by
          ext y
          simp only [Matroid.Iso.image_def, Set.mem_range, Function.comp_apply, Set.mem_image,
            Set.mem_preimage]
          refine ⟨fun ⟨i, hi⟩ ↦ ⟨φ.toEquiv (f i), ⟨f i, ⟨i, rfl⟩, rfl⟩, hi⟩, ?_⟩
          rintro ⟨_, ⟨a, ⟨i, ha⟩, rfl⟩, rfl⟩
          exact ⟨i, congrArg (fun u : M.E ↦ (φ.toEquiv u : β)) (Subtype.ext ha)⟩
        exact osGen_mem_osRel k N hcs (φ.toEquiv ∘ f) (φ.toEquiv ∘ g)
          (φ.toEquiv.injective.comp hf) (himg ▸ (φ.isCircuit_image_iff hCsub).mpr hC)
      · rw [osGen_def, osGen_def, AlgHom.toLinearMap_apply, map_mul, isoAlgMap_extProd,
          ← isoAlgMap_extProd φ (c + 1) f]
        congr 1; exact extBoundary_map (augLinear k M.E) (augLinear k N.E) (isoLinMap k φ)
          (augLinear_comp_isoLinMap φ) (extProd (k := k) (c + 1) f)

/-- Linear equivalence `OSPiece k M r ≃ₗ[k] OSPiece k N r` induced by a matroid isomorphism. -/
noncomputable def osMapOfIso (k : Type*) [CommRing k] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) (r : ℕ) :
    OSPiece k M r ≃ₗ[k] OSPiece k N r :=
  LinearEquiv.ofLinearMap (osMapOfIsoLinear k e r) (osMapOfIsoLinear k e.symm r)
    (by
      ext x
      change osMapOfIsoLinear k e r (osMapOfIsoLinear k e.symm r (Submodule.Quotient.mk x)) =
        Submodule.Quotient.mk x
      rw [osMapOfIsoLinear, osMapOfIsoLinear, osMapOfLinearMap_apply_mk, osMapOfLinearMap_apply_mk]
      apply osPiece_mk_eq
      have hcomp : (isoLinMap k e).comp (isoLinMap k e.symm) = LinearMap.id := by
        ext b; simp [isoLinMap]
      change ExteriorAlgebra.map (isoLinMap k e)
        (ExteriorAlgebra.map (isoLinMap k e.symm) x.1) = x.1
      rw [← exteriorAlgebra_map_comp, hcomp, exteriorAlgebra_map_id])
    (by
      ext x
      change osMapOfIsoLinear k e.symm r (osMapOfIsoLinear k e r (Submodule.Quotient.mk x)) =
        Submodule.Quotient.mk x
      rw [osMapOfIsoLinear, osMapOfIsoLinear, osMapOfLinearMap_apply_mk, osMapOfLinearMap_apply_mk]
      apply osPiece_mk_eq
      have hcomp : (isoLinMap k e.symm).comp (isoLinMap k e) = LinearMap.id := by
        ext a; simp [isoLinMap]
      change ExteriorAlgebra.map (isoLinMap k e.symm)
        (ExteriorAlgebra.map (isoLinMap k e) x.1) = x.1
      rw [← exteriorAlgebra_map_comp, hcomp, exteriorAlgebra_map_id])

/-- Evaluation of `osMapOfIso k e r` on a quotient representative. -/
theorem osMapOfIso_apply_mk {k : Type*} [CommRing k] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) (r : ℕ) (x : extGrade k M r) :
    osMapOfIso k e r (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨ExteriorAlgebra.map (isoLinMap k e) x.1,
        map_mem_extGrade (ExteriorAlgebra.map (isoLinMap k e)).toLinearMap
          (fun f ↦ by simp [isoAlgMap_extProd, extProd_mem_extGrade]) x.2⟩ :=
  osMapOfLinearMap_apply_mk _ _ _ x

/-- `osMapOfIso` preserves the identity isomorphism `Matroid.Iso.refl M`. -/
@[simp] theorem osMapOfIso_refl {k : Type*} [CommRing k] {α : Type*} (M : Matroid α) (r : ℕ) :
    (osMapOfIso k (Matroid.Iso.refl M) r).toLinearMap = LinearMap.id := by
  ext x
  change osMapOfIso k (Matroid.Iso.refl M) r (Submodule.Quotient.mk x) = Submodule.Quotient.mk x
  rw [osMapOfIso_apply_mk]; apply osPiece_mk_eq
  have hid : isoLinMap k (Matroid.Iso.refl M) = LinearMap.id := by ext a; simp [isoLinMap]
  change ExteriorAlgebra.map (isoLinMap k (Matroid.Iso.refl M)) x.1 = x.1
  rw [hid, exteriorAlgebra_map_id]

/-- `osMapOfIso` respects composition of matroid isomorphisms. -/
@[simp] theorem osMapOfIso_trans {k : Type*} [CommRing k] {α β γ : Type*}
    {M : Matroid α} {N : Matroid β} {P : Matroid γ}
    (e₁ : M.Iso N) (e₂ : N.Iso P) (r : ℕ) :
    (osMapOfIso k (e₁.trans e₂) r).toLinearMap =
      (osMapOfIso k e₂ r).toLinearMap.comp (osMapOfIso k e₁ r).toLinearMap := by
  ext x
  change osMapOfIso k (e₁.trans e₂) r (Submodule.Quotient.mk x) =
    osMapOfIso k e₂ r (osMapOfIso k e₁ r (Submodule.Quotient.mk x))
  rw [osMapOfIso_apply_mk, osMapOfIso_apply_mk, osMapOfIso_apply_mk]; apply osPiece_mk_eq
  have hcomp : isoLinMap k (e₁.trans e₂) = (isoLinMap k e₂).comp (isoLinMap k e₁) := by
    ext a; simp [isoLinMap]
  change ExteriorAlgebra.map (isoLinMap k (e₁.trans e₂)) x.1 =
    ExteriorAlgebra.map (isoLinMap k e₂) (ExteriorAlgebra.map (isoLinMap k e₁) x.1)
  rw [hcomp, exteriorAlgebra_map_comp]

/-- `osMapOfIso` commutes with the boundary differential `osBoundary`. -/
theorem osBoundary_comp_osMapOfIso (k : Type*) [CommRing k] {α β : Type*}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) (r : ℕ) :
    (osBoundary k N r).comp (osMapOfIso k e (r + 1)).toLinearMap =
      (osMapOfIso k e r).toLinearMap.comp (osBoundary k M r) := by
  ext x
  change osBoundary k N r (osMapOfIso k e (r + 1) (Submodule.Quotient.mk x)) =
    osMapOfIso k e r (osBoundary k M r (Submodule.Quotient.mk x))
  rw [osMapOfIso_apply_mk, osBoundary_apply_mk, osBoundary_apply_mk, osMapOfIso_apply_mk]
  apply osPiece_mk_eq
  exact extBoundary_map (augLinear k M.E) (augLinear k N.E) (isoLinMap k e)
    (augLinear_comp_isoLinMap e) x.1

/-- Chain restriction linear map projecting `(M.E →₀ k)` onto `((M ↾ (F : Set α)).E →₀ k)`. -/
noncomputable def resLinMap (k : Type*) [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) : (M.E →₀ k) →ₗ[k] ((M ↾ (F : Set α)).E →₀ k) :=
  let _ := Classical.propDecidable
  Finsupp.lsum k fun e ↦ if he : (e : α) ∈ (F : Set α) then Finsupp.lsingle ⟨e, he⟩ else 0

private theorem resLinMap_single_mem {k : Type*} [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) (e : M.E) (he : (e : α) ∈ (F : Set α)) :
    resLinMap k M F (Finsupp.single e 1) = Finsupp.single ⟨e.1, he⟩ 1 := by
  classical
  simp only [resLinMap, Finsupp.lsum_single, dite_eq_left he]; rfl

private theorem resLinMap_single_notMem {k : Type*} [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) (e : M.E) (he : (e : α) ∉ (F : Set α)) :
    resLinMap k M F (Finsupp.single e 1) = 0 := by
  classical
  simp only [resLinMap, Finsupp.lsum_single, dite_eq_right he, LinearMap.zero_apply]

/-- Chain inclusion linear map embedding `((M ↾ (F : Set α)).E →₀ k)` into `(M.E →₀ k)`. -/
noncomputable def incLinMap (k : Type*) [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) : ((M ↾ (F : Set α)).E →₀ k) →ₗ[k] (M.E →₀ k) :=
  Finsupp.lmapDomain k k fun e ↦ ⟨e.1, F.subset_ground e.2⟩

/-- Evaluation of `incLinMap` on a single basis element. -/
@[grind =] theorem incLinMap_single {k : Type*} [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) (e : (M ↾ (F : Set α)).E) (c : k) :
    incLinMap k M F (Finsupp.single e c) =
      Finsupp.single ⟨e.1, F.subset_ground e.2⟩ c := by
  rw [incLinMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem resAlgMap_extProd_of_mem {k : Type*} [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) {n : ℕ} (f : Fin n → M.E)
    (hf : ∀ i, (f i : α) ∈ (F : Set α)) :
    ExteriorAlgebra.map (resLinMap k M F) (extProd (k := k) n f) =
      extProd (k := k) n fun i ↦ ⟨(f i).1, hf i⟩ := by
  rw [extProd_def, extProd_def, ExteriorAlgebra.map_apply_ιMulti]
  have hfn : (resLinMap k M F ∘ fun i ↦ Finsupp.single (f i) (1 : k)) =
      fun i ↦ Finsupp.single (⟨(f i).1, hf i⟩ : (M ↾ (F : Set α)).E) (1 : k) :=
    funext fun i ↦ resLinMap_single_mem (k := k) M F (f i) (hf i)
  rw [hfn]

private theorem resAlgMap_extProd_of_notMem {k : Type*} [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) {n : ℕ} (f : Fin n → M.E)
    (hf : ∃ i, (f i : α) ∉ (F : Set α)) :
    ExteriorAlgebra.map (resLinMap k M F) (extProd (k := k) n f) = 0 := by
  induction n with
  | zero => exact absurd hf.choose_spec (Fin.elim0 hf.choose)
  | succ n ih =>
    obtain ⟨j, hj⟩ := hf; rw [extProd_succ, map_mul]
    cases j using Fin.cases with
    | zero =>
      rw [ExteriorAlgebra.map_apply_ι, resLinMap_single_notMem (k := k) M F (f 0) hj,
        map_zero, zero_mul]
    | succ j => rw [ih (f ∘ Fin.succ) ⟨j, hj⟩, mul_zero]

/-- `ExteriorAlgebra.map (incLinMap k M F)` acts on `extProd n f` by lifting ground elements. -/
theorem incAlgMap_extProd {k : Type*} [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) {n : ℕ} (f : Fin n → (M ↾ (F : Set α)).E) :
    ExteriorAlgebra.map (incLinMap k M F) (extProd (k := k) n f) =
      extProd (k := k) n fun i ↦ ⟨(f i).1, F.subset_ground (f i).2⟩ := by
  rw [extProd_def, extProd_def, ExteriorAlgebra.map_apply_ιMulti]
  have hfn : (incLinMap k M F ∘ fun i ↦ Finsupp.single (f i) (1 : k)) =
      fun i ↦ Finsupp.single (⟨(f i).1, F.subset_ground (f i).2⟩ : M.E) (1 : k) :=
    funext fun i ↦ incLinMap_single M F (f i) 1
  rw [hfn]

/-- Flat restriction map `OSPiece k M r →ₗ[k] OSPiece k (M ↾ (F : Set α)) r` for `F : M.Flat`. -/
noncomputable def osRestrictMap (k : Type*) [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) (r : ℕ) : OSPiece k M r →ₗ[k] OSPiece k (M ↾ (F : Set α)) r :=
  osMapOfLinearMap (ExteriorAlgebra.map (resLinMap k M F)).toLinearMap
    (fun f ↦ by
      by_cases hf : ∀ i, (f i : α) ∈ (F : Set α)
      · rw [AlgHom.toLinearMap_apply, resAlgMap_extProd_of_mem M F f hf]
        exact extProd_mem_extGrade k (M ↾ (F : Set α)) _
      · rw [AlgHom.toLinearMap_apply, resAlgMap_extProd_of_notMem M F f (not_forall.mp hf)]
        exact Submodule.zero_mem _)
    fun c s hcs f g hf hC ↦ by
      by_cases hCF : Set.range (Subtype.val ∘ f) ⊆ (F : Set α)
      · have hfF : ∀ i, (f i : α) ∈ (F : Set α) := fun i ↦ hCF ⟨i, rfl⟩
        let fF : Fin (c + 1) → (M ↾ (F : Set α)).E := fun i ↦ ⟨(f i).1, hfF i⟩
        by_cases hgF : ∀ j, (g j : α) ∈ (F : Set α)
        · refine ⟨osGen k (M ↾ (F : Set α)) hcs fF fun j ↦ ⟨(g j).1, hgF j⟩, ?_, ?_⟩
          · have hr : Set.range (Subtype.val ∘ fF) = Set.range (Subtype.val ∘ f) := by
              ext y; simp [fF]
            exact osGen_mem_osRel k (M ↾ (F : Set α)) hcs fF _
              (fun i j h ↦ hf (Subtype.ext (congrArg (fun u : (M ↾ (F : Set α)).E ↦ u.1) h)))
              ((restrict_isCircuit_iff F.subset_ground).mpr ⟨hr ▸ hC, hr ▸ hCF⟩)
          · rw [osGen_def, osGen_def, AlgHom.toLinearMap_apply, map_mul,
              resAlgMap_extProd_of_mem M F g hgF, extBoundary_extProd, extBoundary_extProd, map_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, resAlgMap_extProd_of_mem M F (f ∘ i.succAbove) (fun _ ↦ hfF _)]; rfl
        · refine ⟨0, Submodule.zero_mem _, ?_⟩
          rw [osGen_def, AlgHom.toLinearMap_apply, map_mul,
            resAlgMap_extProd_of_notMem M F g (not_forall.mp hgF), mul_zero]; rfl
      · obtain ⟨x, ⟨i₀, rfl⟩, hxnotF⟩ := Set.not_subset.mp hCF
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        change (0 : ExteriorAlgebra k ((M ↾ (F : Set α)).E →₀ k)) =
          ExteriorAlgebra.map (resLinMap k M F) (osGen k M hcs f g).1
        rw [osGen_def, map_mul, extBoundary_extProd, map_sum, Finset.sum_eq_zero]
        · rw [zero_mul]
        intro i _; rw [map_smul, resAlgMap_extProd_of_notMem M F (f ∘ i.succAbove), smul_zero]
        by_contra! hall
        have hsub : Set.range (Subtype.val ∘ f) \ {(f i : α)} ⊆ (F : Set α) := by
          rintro y ⟨⟨j, rfl⟩, hyne⟩
          obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (fun h : j = i ↦ hyne (by simp [h]))
          exact hall m
        have hcl : (f i : α) ∈ M.closure (Set.range (Subtype.val ∘ f) \ {(f i : α)}) := by
          have hind : M.Indep (Set.range (Subtype.val ∘ f) \ {(f i : α)}) :=
            hC.sdiff_singleton_indep ⟨i, rfl⟩
          rw [hind.mem_closure_iff']
          refine ⟨(f i).2, fun h ↦ absurd ?_ hC.not_indep⟩
          have hins : insert (f i : α) (Set.range (Subtype.val ∘ f) \ {(f i : α)}) =
              Set.range (Subtype.val ∘ f) := by
            ext y; by_cases hy : y = (f i : α) <;> simp [hy]
          exact hins ▸ h
        have hinF : (f i : α) ∈ (F : Set α) := by
          have := M.closure_subset_closure hsub hcl; rwa [F.closure_coe] at this
        rcases eq_or_ne i i₀ with rfl | hii₀
        · exact hxnotF hinF
        · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hii₀.symm; exact hxnotF (hm ▸ hall m)

/-- Evaluation of `osRestrictMap` on a quotient representative. -/
theorem osRestrictMap_apply_mk (k : Type*) [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) (r : ℕ) (x : extGrade k M r) :
    osRestrictMap k M F r (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨ExteriorAlgebra.map (resLinMap k M F) x.1,
        map_mem_extGrade (ExteriorAlgebra.map (resLinMap k M F)).toLinearMap
          (fun f ↦ by
            by_cases hf : ∀ i, (f i : α) ∈ (F : Set α)
            · rw [AlgHom.toLinearMap_apply, resAlgMap_extProd_of_mem M F f hf]
              exact extProd_mem_extGrade k (M ↾ (F : Set α)) _
            · rw [AlgHom.toLinearMap_apply, resAlgMap_extProd_of_notMem M F f (not_forall.mp hf)]
              exact Submodule.zero_mem _) x.2⟩ :=
  osMapOfLinearMap_apply_mk _ _ _ x

/-- Canonical inclusion `OSPiece k (M ↾ (F : Set α)) r →ₗ[k] OSPiece k M r` for `F : M.Flat`. -/
noncomputable def osIncludeMap (k : Type*) [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) (r : ℕ) : OSPiece k (M ↾ (F : Set α)) r →ₗ[k] OSPiece k M r :=
  osMapOfLinearMap (ExteriorAlgebra.map (incLinMap k M F)).toLinearMap
    (fun f ↦ by rw [AlgHom.toLinearMap_apply, incAlgMap_extProd]; exact extProd_mem_extGrade k M _)
    fun c s hcs f g hf hC ↦ by
      let fM : Fin (c + 1) → M.E := fun i ↦ ⟨(f i).1, F.subset_ground (f i).2⟩
      let gM : Fin s → M.E := fun j ↦ ⟨(g j).1, F.subset_ground (g j).2⟩
      refine ⟨osGen k M hcs fM gM, osGen_mem_osRel k M hcs fM gM
          (fun i j h ↦ hf (Subtype.ext (congrArg (fun u : M.E ↦ u.1) h)))
          ((restrict_isCircuit_iff F.subset_ground).mp hC).1, ?_⟩
      rw [osGen_def, osGen_def, AlgHom.toLinearMap_apply, map_mul, incAlgMap_extProd,
        ← incAlgMap_extProd M F f]
      congr 1; exact extBoundary_map (augLinear k (M ↾ (F : Set α)).E) (augLinear k M.E)
        (incLinMap k M F) (augLinear_comp_lmapDomain k (M ↾ (F : Set α)).E _)
        (extProd (k := k) (c + 1) f)

/-- Evaluation of `osIncludeMap` on a quotient representative. -/
theorem osIncludeMap_apply_mk (k : Type*) [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) (r : ℕ) (x : extGrade k (M ↾ (F : Set α)) r) :
    osIncludeMap k M F r (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨ExteriorAlgebra.map (incLinMap k M F) x.1,
        map_mem_extGrade (ExteriorAlgebra.map (incLinMap k M F)).toLinearMap
          (fun f ↦ by
            rw [AlgHom.toLinearMap_apply, incAlgMap_extProd]
            exact extProd_mem_extGrade k M _) x.2⟩ :=
  osMapOfLinearMap_apply_mk _ _ _ x

/-- Diagonal section identity `osRestrictMap F ∘ osIncludeMap F = id` for every flat `F`. -/
@[simp] theorem osRestrictMap_osIncludeMap_self {k : Type*} [CommRing k] {α : Type*}
    (M : Matroid α) (F : M.Flat) (r : ℕ) :
    (osRestrictMap k M F r).comp (osIncludeMap k M F r) = LinearMap.id := by
  ext x
  change osRestrictMap k M F r (osIncludeMap k M F r (Submodule.Quotient.mk x)) =
    Submodule.Quotient.mk x
  rw [osIncludeMap_apply_mk, osRestrictMap_apply_mk]
  apply osPiece_mk_eq
  have hcomp : (resLinMap k M F).comp (incLinMap k M F) = LinearMap.id := by
    refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext fun c ↦ ?_
    have h1 : Finsupp.single e c = c • Finsupp.single e (1 : k) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    change resLinMap k M F (incLinMap k M F (Finsupp.single e c)) = Finsupp.single e c
    rw [h1, map_smul, map_smul, incLinMap_single,
      resLinMap_single_mem (k := k) M F ⟨e.1, F.subset_ground e.2⟩ e.2]
  change ExteriorAlgebra.map (resLinMap k M F) (ExteriorAlgebra.map (incLinMap k M F) x.1) = x.1
  rw [← exteriorAlgebra_map_comp, hcomp, exteriorAlgebra_map_id]

/-- Off-diagonal orthogonality `osRestrictMap F₂ ∘ osIncludeMap F₁ = 0` for distinct flats
`F₁ ≠ F₂` of the same rank `r`. -/
theorem osRestrictMap_osIncludeMap_of_ne {k : Type*} [CommRing k] {α : Type*}
    (M : Matroid α) [M.Finite] {r : ℕ} {F₁ F₂ : M.Flat}
    (h1 : M.rk (F₁ : Set α) = r) (h2 : M.rk (F₂ : Set α) = r) (hne : F₁ ≠ F₂) :
    (osRestrictMap k M F₂ r).comp (osIncludeMap k M F₁ r) = 0 := by
  ext x
  change osRestrictMap k M F₂ r (osIncludeMap k M F₁ r (Submodule.Quotient.mk x)) = 0
  induction (Submodule.Quotient.mk x : OSPiece k (M ↾ (F₁ : Set α)) r) using
      osPiece_span_induction (M ↾ (F₁ : Set α)) r with
  | hgen f =>
    by_cases hinj : Function.Injective f
    · by_cases hmem : ∀ i, (f i : α) ∈ (F₂ : Set α)
      · by_cases hind1 : (M ↾ (F₁ : Set α)).Indep (Set.range (Subtype.val ∘ f))
        · have hle : r ≤ M.rk ((F₁ ⊓ F₂ : M.Flat) : Set α) := by
            calc r = (Set.range (Subtype.val ∘ f)).ncard :=
                  (Set.ncard_range_of_injective (Subtype.val_injective.comp hinj) ▸
                    Nat.card_fin r).symm
              _ = M.rk (Set.range (Subtype.val ∘ f)) := hind1.of_restrict.rk_eq_ncard.symm
              _ ≤ M.rk ((F₁ ⊓ F₂ : M.Flat) : Set α) :=
                  M.rk_mono fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨(f i).2, hmem i⟩
          have hlt : F₁ ⊓ F₂ < F₁ ∨ F₁ ⊓ F₂ < F₂ := by
            by_cases hlt1 : F₁ ⊓ F₂ < F₁
            · exact Or.inl hlt1
            · refine Or.inr (lt_of_le_of_ne inf_le_right fun heq2 ↦ hne ?_)
              have heq1 : F₁ ⊓ F₂ = F₁ := eq_of_le_of_not_lt inf_le_left hlt1
              exact heq1.symm.trans heq2
          have hlt_rk : M.rk ((F₁ ⊓ F₂ : M.Flat) : Set α) < r := by
            rcases hlt with h | h
            · simpa [h1] using grade_strictMono (𝕆 := ℕ) h
            · simpa [h2] using grade_strictMono (𝕆 := ℕ) h
          exact absurd (hle.trans_lt hlt_rk) (lt_irrefl r)
        · rw [(Submodule.Quotient.mk_eq_zero _).mpr
            (extProd_mem_osRel_of_not_indep k (M ↾ (F₁ : Set α)) f hind1), map_zero, map_zero]
      · rw [osIncludeMap_apply_mk, osRestrictMap_apply_mk]
        apply osPiece_mk_eq
        change ExteriorAlgebra.map (resLinMap k M F₂)
          (ExteriorAlgebra.map (incLinMap k M F₁) (extProd (k := k) r f)) = 0
        rw [incAlgMap_extProd]
        exact resAlgMap_extProd_of_notMem M F₂ _ (not_forall.mp hmem)
    · have h0 : (⟨extProd (k := k) r f, extProd_mem_extGrade k _ f⟩ :
          extGrade k (M ↾ (F₁ : Set α)) r) = 0 := Subtype.ext (extProd_eq_zero_of_not_inj hinj)
      rw [h0, Submodule.Quotient.mk_zero, map_zero, map_zero]
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha => simp [ha]

/-- On a finite matroid `M`, `M.Flat` carries a `Fintype` structure. -/
noncomputable instance instFintypeFlat {α : Type*} (M : Matroid α) [M.Finite] : Fintype M.Flat :=
  Fintype.ofFinite M.Flat

/-- Decomposition of the identity on `OSPiece k M r` as
`∑ rk(F)=r, osIncludeMap F ∘ osRestrictMap F`. -/
theorem sum_osIncludeMap_osRestrictMap {k : Type*} [CommRing k] {α : Type*}
    (M : Matroid α) [M.Finite] (r : ℕ) :
    ∑ F : {F : M.Flat // M.rk (F : Set α) = r},
      (osIncludeMap k M F.1 r).comp (osRestrictMap k M F.1 r) = LinearMap.id := by
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.sum_apply, LinearMap.id_apply]; simp only [LinearMap.comp_apply]
  induction z using osPiece_span_induction M r with
  | hgen f =>
    by_cases hinj : Function.Injective f
    · by_cases hind : M.Indep (Set.range (Subtype.val ∘ f))
      · let F₀ : M.Flat := ⟨M.closure (Set.range (Subtype.val ∘ f)), M.isFlat_closure _⟩
        have hF₀rk : M.rk (F₀ : Set α) = r := by
          change M.rk (M.closure (Set.range (Subtype.val ∘ f))) = r
          rw [rk_closure_eq, hind.rk_eq_ncard,
            Set.ncard_range_of_injective (Subtype.val_injective.comp hinj), Nat.card_fin]
        let Fidx : {F : M.Flat // M.rk (F : Set α) = r} := ⟨F₀, hF₀rk⟩
        refine (Finset.sum_eq_single_of_mem Fidx (Finset.mem_univ _) ?_).trans ?_
        · intro F _ hne
          have hne_val : F.1 ≠ F₀ := fun h ↦ hne (Subtype.ext h)
          have hnotmem : ∃ i, (f i : α) ∉ (F.1 : Set α) := by
            by_contra! hall
            have hsub : F₀ ≤ F.1 := by
              change (F₀ : Set α) ⊆ (F.1 : Set α)
              have := M.closure_subset_closure (Set.range_subset_iff.mpr fun i ↦ hall i)
              rwa [F.1.closure_coe] at this
            exact absurd (grade_strictMono (𝕆 := ℕ) (lt_of_le_of_ne hsub hne_val.symm))
              (by simp [hF₀rk, F.2])
          rw [osRestrictMap_apply_mk, osIncludeMap_apply_mk]
          apply osPiece_mk_eq
          change ExteriorAlgebra.map (incLinMap k M F.1)
            (ExteriorAlgebra.map (resLinMap k M F.1) (extProd (k := k) r f)) = 0
          rw [resAlgMap_extProd_of_notMem M F.1 f hnotmem, map_zero]
        · rw [osRestrictMap_apply_mk, osIncludeMap_apply_mk]
          apply osPiece_mk_eq
          change ExteriorAlgebra.map (incLinMap k M F₀)
            (ExteriorAlgebra.map (resLinMap k M F₀) (extProd (k := k) r f)) = _
          rw [resAlgMap_extProd_of_mem M F₀ f
            (fun i ↦ M.mem_closure_of_mem' ⟨i, rfl⟩ (f i).2), incAlgMap_extProd]
      · rw [(Submodule.Quotient.mk_eq_zero _).mpr (extProd_mem_osRel_of_not_indep k M f hind)]; simp
    · have h0 : (⟨extProd (k := k) r f, extProd_mem_extGrade k M f⟩ : extGrade k M r) = 0 :=
        Subtype.ext (extProd_eq_zero_of_not_inj hinj)
      rw [h0, Submodule.Quotient.mk_zero]; simp
  | h0 => simp
  | hadd a b ha hb => simp_rw [map_add, Finset.sum_add_distrib, ha, hb]
  | hsmul c a ha => simp_rw [map_smul, ← Finset.smul_sum, ha]

/-- **Brieskorn's Decomposition Theorem**: for any finite matroid `M` over a commutative ring `k`
and any degree `r`, `OSPiece k M r` decomposes canonically as the product over rank-`r` flats
`F` of the top-degree Orlik–Solomon pieces `OSPiece k (M ↾ (F : Set α)) r`. -/
noncomputable def osPieceBrieskornEquiv (k : Type*) [CommRing k] {α : Type*}
    (M : Matroid α) [M.Finite] (r : ℕ) :
    OSPiece k M r ≃ₗ[k]
      Π F : {F : M.Flat // M.rk (F : Set α) = r}, OSPiece k (M ↾ (F.1 : Set α)) r :=
  { toFun := fun x F ↦ osRestrictMap k M F.1 r x
    invFun := fun y ↦ ∑ F : {F : M.Flat // M.rk (F : Set α) = r}, osIncludeMap k M F.1 r (y F)
    left_inv := fun x ↦ by
      have hsub := DFunLike.congr_fun (sum_osIncludeMap_osRestrictMap (k := k) M r) x
      rwa [LinearMap.sum_apply, LinearMap.id_apply] at hsub
    right_inv := fun y ↦ by
      ext F
      change osRestrictMap k M F.1 r
        (∑ G : {G : M.Flat // M.rk (G : Set α) = r}, osIncludeMap k M G.1 r (y G)) = y F
      rw [map_sum]
      refine (Finset.sum_eq_single F ?_ (fun h ↦ absurd (Finset.mem_univ F) h)).trans ?_
      · intro G _ hGF
        exact DFunLike.congr_fun
          (osRestrictMap_osIncludeMap_of_ne M G.2 F.2 (fun h ↦ hGF (Subtype.ext h))) (y G)
      · exact DFunLike.congr_fun (osRestrictMap_osIncludeMap_self M F.1 r) (y F)
    map_add' := fun x y ↦ by ext F; exact map_add _ x y
    map_smul' := fun c x ↦ by ext F; exact map_smul _ c x }

/-- Coordinate evaluation of `osPieceBrieskornEquiv k M r`. -/
@[simp] theorem osPieceBrieskornEquiv_apply {k : Type*} [CommRing k] {α : Type*}
    (M : Matroid α) [M.Finite] (r : ℕ)
    (x : OSPiece k M r) (F : {F : M.Flat // M.rk (F : Set α) = r}) :
    osPieceBrieskornEquiv k M r x F = osRestrictMap k M F.1 r x := by rfl

/-- Inverse evaluation of `osPieceBrieskornEquiv k M r`. -/
@[simp] theorem osPieceBrieskornEquiv_symm_apply {k : Type*} [CommRing k] {α : Type*}
    (M : Matroid α) [M.Finite] (r : ℕ)
    (y : Π F : {F : M.Flat // M.rk (F : Set α) = r}, OSPiece k (M ↾ (F.1 : Set α)) r) :
    (osPieceBrieskornEquiv k M r).symm y =
      ∑ F : {F : M.Flat // M.rk (F : Set α) = r}, osIncludeMap k M F.1 r (y F) := by rfl

/-- Rank of the contraction `M ／ F` by a flat `F : M.Flat` equals `M.rank - M.rk F`. -/
theorem contract_flat_rank {α : Type*} (M : Matroid α) [RankFinite M] (F : M.Flat) :
    (M ／ (F : Set α)).rank = M.rank - M.rk (F : Set α) := by
  have h := minor_interval_rank M (le_top : F ≤ ⊤)
  simpa [Flat.coe_top, restrict_ground_eq_self] using h

/-- Contraction of any matroid `M` by a flat `F : M.Flat` is loopless. -/
instance instLooplessContractFlat {α : Type*} (M : Matroid α) (F : M.Flat) :
    (M ／ (F : Set α)).Loopless := by
  have h := minor_interval_loopless M (le_top : F ≤ ⊤)
  simpa [Flat.coe_top, restrict_ground_eq_self] using h

/-- Any order isomorphism between flat lattices of finite matroids preserves flat rank. -/
theorem rk_orderIso_apply {α β : Type*} {M : Matroid α} {N : Matroid β}
    [M.Finite] [N.Finite] (φ : M.Flat ≃o N.Flat) (F : M.Flat) :
    N.rk (φ F : Set β) = M.rk (F : Set α) := by
  classical
  induction hn : M.rk (F : Set α) using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    by_cases hbot : F = ⊥
    · subst hbot; rw [← hn]; simp [φ.map_bot, loops]
    · have hne : (Finset.univ.filter (· < F)).Nonempty :=
        ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_lt_iff_ne_bot.mpr hbot⟩⟩
      obtain ⟨G, hGlt, hGmax⟩ := Finset.exists_max_image _ (fun X : M.Flat ↦ M.rk (X : Set α)) hne
      have hGF : G < F := (Finset.mem_filter.mp hGlt).2
      have hcov : G ⋖ F := ⟨hGF, fun X hGX hXF ↦ by
        have hle := hGmax X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXF⟩)
        have hlt := grade_strictMono (𝕆 := ℕ) hGX
        change M.rk (G : Set α) < M.rk (X : Set α) at hlt; omega⟩
      have hrkF : M.rk (F : Set α) = M.rk (G : Set α) + 1 := by
        have hc := Nat.covBy_iff_add_one_eq.mp (hcov.grade ℕ)
        rw [Flat.grade_nat_eq_rk, Flat.grade_nat_eq_rk] at hc; exact hc.symm
      have hcov' : φ G ⋖ φ F := ⟨φ.strictMono hcov.1, fun Y h1 h2 ↦
        hcov.2 (φ.symm_apply_apply G ▸ φ.symm.strictMono h1)
          (φ.symm_apply_apply F ▸ φ.symm.strictMono h2)⟩
      have hrkF' : N.rk (φ F : Set β) = N.rk (φ G : Set β) + 1 := by
        have hc := Nat.covBy_iff_add_one_eq.mp (hcov'.grade ℕ)
        rw [Flat.grade_nat_eq_rk, Flat.grade_nat_eq_rk] at hc; exact hc.symm
      rw [← hn, hrkF, hrkF', ih (M.rk (G : Set α)) (hn ▸ hrkF ▸ Nat.lt_succ_self _) G rfl]

/-- Characterization of flats in the contraction `M ／ F` for `F : M.Flat`. -/
theorem contract_isFlat_iff_of_flat {α : Type*} (M : Matroid α) (F : M.Flat) {X : Set α} :
    (M ／ (F : Set α)).IsFlat X ↔ X ⊆ M.E \ F ∧ M.IsFlat (X ∪ F) := by
  have h := minor_interval_isFlat_iff M (le_top : F ≤ ⊤) (X := X)
  simpa [Flat.coe_top, restrict_ground_eq_self] using h

/-- Order isomorphism `Set.Ici F ≃o (M ／ F).Flat` sending `X ↦ X \ F`. -/
@[expose] def contractFlatOrderIso {α : Type*} (M : Matroid α) (F : M.Flat) :
    Set.Ici F ≃o (M ／ (F : Set α)).Flat where
  toFun X := ⟨(X.1 : Set α) \ F, (contract_isFlat_iff_of_flat M F).mpr
    ⟨sdiff_subset_sdiff_left X.1.subset_ground, (sdiff_union_of_subset X.2).symm ▸ X.1.isFlat⟩⟩
  invFun K :=
    have hK := (contract_isFlat_iff_of_flat M F).mp K.isFlat
    ⟨⟨(K : Set α) ∪ F, hK.2⟩, show F ≤ ⟨(K : Set α) ∪ F, hK.2⟩ from Set.subset_union_right⟩
  left_inv X := Subtype.ext (SetLike.coe_injective (sdiff_union_of_subset X.2))
  right_inv K := SetLike.coe_injective <| by
    change ((K : Set α) ∪ F) \ F = K
    exact Set.ext fun _ ↦ ⟨fun ⟨hx, hxF⟩ ↦ hx.resolve_right hxF,
      fun hx ↦ ⟨Or.inl hx, (((contract_isFlat_iff_of_flat M F).mp K.isFlat).1 hx).2⟩⟩
  map_rel_iff' {X₁ X₂} := ⟨fun h ↦ by
    change (X₁.1 : Set α) ⊆ X₂.1
    rw [← sdiff_union_of_subset X₁.2, ← sdiff_union_of_subset X₂.2]
    exact union_subset_union_left _ h, fun h ↦ sdiff_subset_sdiff_left h⟩

/-- Underlying set of `contractFlatOrderIso M F X`. -/
@[simp, norm_cast, grind =] theorem coe_contractFlatOrderIso_apply {α : Type*} (M : Matroid α)
    (F : M.Flat) (X : Set.Ici F) :
    ((contractFlatOrderIso M F X : (M ／ (F : Set α)).Flat) : Set α) = (X.1 : Set α) \ F := by rfl

end BrieskornDecomposition

end PaperLib.Matroid
