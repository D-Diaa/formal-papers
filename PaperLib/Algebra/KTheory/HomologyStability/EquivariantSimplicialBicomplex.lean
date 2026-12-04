/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import PaperLib.Algebra.KTheory.HomologyStability.BicomplexFirstPage
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro
public import TauCeti.RepresentationTheory.Induction.Permutation

import PaperLib.GroupTheory.GroupHomology.InnerConjugation
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Equivariant Semi-Simplicial Complexes, Hyperhomology Bicomplexes, and Shapiro Orbits

Following K. S. Brown (*Cohomology of Groups*, GTM **87**, Springer, 1982, Chapter VII) and
W. van der Kallen (*Invent. Math.* **60** (1980), 269–295), this module defines `G`-equivariant
semi-simplicial complexes, constructs their shifted augmented chain complexes `C̃_*(K; k)` in
`Rep k G` and first-quadrant equivariant hyperhomology bicomplexes `C_q(G, C̃_p(K; k))`, proves
total-hyperhomology vanishing from augmented acyclicity, establishes Shapiro's isomorphism
`H_q(G, k[X]) ≅ H_q(Stab_G(σ), k)` together with its augmentation and face-conjugation formulas
on transitive orbits.

## Main definitions

* `EquivariantSemiSimplicialComplex`: a `G`-equivariant semi-simplicial complex.
* `EquivariantSemiSimplicialComplex.augmentedChainComplex`: the shifted augmented chain complex
  `C̃_*(K; k)` in `Rep k G`.
* `EquivariantSemiSimplicialComplex.hyperhomologyBicomplex`: the first-quadrant equivariant
  hyperhomology bicomplex `C_q(G, C̃_p(K; k))`.
* `shapiroTransitiveIso`: Shapiro's isomorphism `H_q(G, k[X]) ≅ H_q(Stab_G(σ), k)` on a
  transitive `G`-set `X`.

## Main results

* `isZero_hyperhomologyTotal_of_augmented_exact`: augmented exactness of `C̃(K; k)` through
  degree `D` implies `H_n(Tot C_•(G, C̃_•(K; k))) = 0` for all `n ≤ D`.
* `shapiroTransitiveIso_inv_comp_aug`: augmentation corresponds to corestriction along
  `Stab_G(σ) ≤ G`.
* `shapiroTransitiveIso_inv_comp_face`: an equivariant face map `f σ = g • τ` corresponds to
  inner conjugation `s ↦ g⁻¹ s g` from `Stab_G(σ)` to `Stab_G(τ)`.
-/

public noncomputable section

open CategoryTheory Limits ComplexShape
open PaperLib.Algebra.KTheory.HomologyStability.BicomplexFirstPage

namespace PaperLib.Algebra.KTheory.HomologyStability.EquivariantSimplicialBicomplex

universe u

/-- A `G`-equivariant semi-simplicial complex: `G`-sets of `m`-simplices (`m : ℕ`) equipped with
`G`-equivariant face maps satisfying `d_b ∘ d_{a.castSucc} = d_a ∘ d_{b.succ}` for `a ≤ b`. -/
structure EquivariantSemiSimplicialComplex (G : Type u) [Group G] where
  /-- The type of `m`-simplices. -/
  simplex : ℕ → Type u
  /-- The `G`-action on `m`-simplices. -/
  instAction : ∀ m, MulAction G (simplex m)
  /-- The `i`-th face map from `(m + 1)`-simplices to `m`-simplices. -/
  face : ∀ m, Fin (m + 2) → simplex (m + 1) → simplex m
  /-- Face maps are `G`-equivariant. -/
  face_smul : ∀ m i (g : G) (x : simplex (m + 1)), face m i (g • x) = g • face m i x
  /-- Simplicial face identity `d_b ∘ d_{a.castSucc} = d_a ∘ d_{b.succ}` for `a ≤ b`. -/
  face_comp : ∀ m (a b : Fin (m + 2)), a ≤ b → ∀ x : simplex (m + 2),
    face m b (face (m + 1) a.castSucc x) = face m a (face (m + 1) b.succ x)

/-- Scoped `MulAction G` instance on the `m`-simplices of an equivariant semi-simplicial complex. -/
scoped instance {G : Type u} [Group G] (K : EquivariantSemiSimplicialComplex G) (m : ℕ) :
    MulAction G (K.simplex m) := K.instAction m

/-- Canonical identity morphism `Rep.trivial k H k ⟶ Rep.res f (Rep.trivial k G k)` for any
group homomorphism `f : H →* G`. -/
@[expose] def trivialResHom (k : Type u) [CommRing k] {H G : Type u} [Group H] [Group G]
    (f : H →* G) :
    Rep.trivial k H k ⟶ Rep.res f (Rep.trivial k G k) :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

@[simp] lemma trivialResHom_hom_apply (k : Type u) [CommRing k] {H G : Type u} [Group H] [Group G]
    (f : H →* G) (a : k) : (trivialResHom k f).hom a = a := by rfl

/-- The `G`-equivariant augmentation morphism `k[X] ⟶ k` sending every basis element to `1`. -/
def augRepHom (k : Type u) [CommRing k] (G : Type u) [Group G] (X : Type u) [MulAction G X] :
    Rep.ofMulAction k G X ⟶ Rep.trivial k G k :=
  Rep.ofHom
    { toLinearMap :=
        Finsupp.lsum k (fun _ : X => LinearMap.id (R := k) (M := k)) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
      isIntertwining' := fun g => MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring (by
        simp [Representation.ofMulAction_single]) }

@[simp] lemma augRepHom_hom_single (k : Type u) [CommRing k] (G : Type u) [Group G]
    (X : Type u) [MulAction G X] (x : X) (r : k) :
    (augRepHom k G X).hom (MonoidAlgebra.single x r) = r := by
  simp [augRepHom]

/-- The `G`-representation morphism `k[X] ⟶ k[Y]` induced by an equivariant map `f : X → Y`. -/
def permMapHom (k : Type u) [CommRing k] {G X Y : Type u} [Group G] [MulAction G X]
    [MulAction G Y] (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y :=
  Rep.ofHom
    { toLinearMap := MonoidAlgebra.mapDomainLinearMap k k f
      isIntertwining' := fun g => MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring (by
        simp [Representation.ofMulAction_single, hf]) }

@[simp] lemma permMapHom_hom_single (k : Type u) [CommRing k] {G X Y : Type u} [Group G]
    [MulAction G X] [MulAction G Y] (f : X → Y)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X) (r : k) :
    (permMapHom k f hf).hom (MonoidAlgebra.single x r) = MonoidAlgebra.single (f x) r := by
  simp [permMapHom]

private lemma rep_zsmul_hom_apply {k G : Type u} [CommRing k] [Group G] {A B : Rep.{u} k G}
    (c : ℤ) (φ : A ⟶ B) (v : A) : (c • φ).hom v = c • φ.hom v := by
  induction c using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, Rep.add_hom]
    exact congrArg (· + φ.hom v) ih
  | pred n ih =>
    rw [sub_eq_add_neg, add_zsmul, add_zsmul, neg_one_zsmul, neg_one_zsmul,
      Rep.add_hom, Rep.neg_hom]
    exact congrArg (· + -φ.hom v) ih

private lemma rep_sum_hom_apply {k G : Type u} [CommRing k] [Group G] {A B : Rep.{u} k G}
    {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) (v : A) :
    (∑ i ∈ s, f i).hom v = ∑ i ∈ s, (f i).hom v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Rep.add_hom]
    exact congrArg ((f a).hom v + ·) ih

/-- Simplicial boundary morphism `∑_{i : Fin (m + 2)} (-1)^i • (face m i)_*` in `Rep k G`. -/
def EquivariantSemiSimplicialComplex.faceDiff {G : Type u} [Group G]
    (K : EquivariantSemiSimplicialComplex G) (k : Type u) [CommRing k] (m : ℕ) :
    Rep.ofMulAction k G (K.simplex (m + 1)) ⟶ Rep.ofMulAction k G (K.simplex m) :=
  ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • permMapHom k (K.face m i) (K.face_smul m i)

lemma EquivariantSemiSimplicialComplex.faceDiff_eq_sum {G : Type u} [Group G]
    (K : EquivariantSemiSimplicialComplex G) (k : Type u) [CommRing k] (m : ℕ) :
    K.faceDiff k m =
      ∑ i : Fin (m + 2),
        ((-1 : ℤ) ^ (i : ℕ)) • permMapHom k (K.face m i) (K.face_smul m i) := by
  rfl

@[simp] lemma EquivariantSemiSimplicialComplex.faceDiff_hom_single {G : Type u} [Group G]
    (K : EquivariantSemiSimplicialComplex G) (k : Type u) [CommRing k] (m : ℕ)
    (x : K.simplex (m + 1)) (r : k) :
    (K.faceDiff k m).hom (MonoidAlgebra.single x r) =
      ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • MonoidAlgebra.single (K.face m i x) r := by
  rw [EquivariantSemiSimplicialComplex.faceDiff, rep_sum_hom_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rep_zsmul_hom_apply, permMapHom_hom_single]

/-- Augmentation kills the degree-`1` simplicial boundary `d_0 - d_1`. -/
lemma faceDiff_comp_aug {G : Type u} [Group G] (K : EquivariantSemiSimplicialComplex G)
    (k : Type u) [CommRing k] :
    K.faceDiff k 0 ≫ augRepHom k G (K.simplex 0) = 0 := by
  apply Rep.ofMulAction_hom_ext; intro x
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    EquivariantSemiSimplicialComplex.faceDiff_hom_single, Fin.sum_univ_two, Rep.zero_hom]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, map_add, map_neg]
  rw [augRepHom_hom_single, augRepHom_hom_single, add_neg_cancel]
  rfl

/-- The simplicial boundary squares to zero: `faceDiff (m + 1) ≫ faceDiff m = 0`. -/
lemma faceDiff_comp_faceDiff {G : Type u} [Group G] (K : EquivariantSemiSimplicialComplex G)
    (k : Type u) [CommRing k] (m : ℕ) :
    K.faceDiff k (m + 1) ≫ K.faceDiff k m = 0 := by
  apply Rep.ofMulAction_hom_ext; intro x
  have hterm : (K.faceDiff k (m + 1) ≫ K.faceDiff k m).hom (MonoidAlgebra.single x (1 : k)) =
      ∑ p : Fin (m + 2) × Fin (m + 3),
        ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
          MonoidAlgebra.single (K.face m p.1 (K.face (m + 1) p.2 x)) (1 : k) := by
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      EquivariantSemiSimplicialComplex.faceDiff_hom_single, map_sum,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, EquivariantSemiSimplicialComplex.faceDiff_hom_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← pow_add, add_comm]
  rw [hterm]
  change _ = 0
  let P : Fin (m + 2) × Fin (m + 3) → Prop := fun p => (p.2 : ℕ) ≤ (p.1 : ℕ)
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hbij : ∑ p ∈ Finset.univ.filter (fun p => ¬ P p),
        ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
          MonoidAlgebra.single (K.face m p.1 (K.face (m + 1) p.2 x)) (1 : k) =
      ∑ p ∈ Finset.univ.filter P,
        - (((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
          MonoidAlgebra.single (K.face m p.1 (K.face (m + 1) p.2 x)) (1 : k)) := by
    refine Finset.sum_bij'
      (fun p hp => (⟨p.2.val - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_le] at hp; omega⟩,
        p.1.castSucc))
      (fun p hp => (⟨p.2.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp; omega⟩,
        p.1.succ))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_le,
        Fin.val_castSucc] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_le, Fin.val_succ] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_le] at hp
      ext <;> simp; omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
      ext <;> simp
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_le] at hp
      let b : Fin (m + 2) := ⟨p.2.val - 1, by omega⟩
      have hle : p.1 ≤ b := Fin.le_def.2 (by change p.1.val ≤ p.2.val - 1; omega)
      have hp2 : p.2 = b.succ := Fin.ext (by change p.2.val = (p.2.val - 1) + 1; omega)
      have hfc := K.face_comp m p.1 b hle x
      rw [← hp2] at hfc
      rw [← hfc, ← neg_zsmul]
      congr 1
      have hpow : (p.1 : ℕ) + (p.2 : ℕ) = (b : ℕ) + (p.1.castSucc : ℕ) + 1 := by
        simp only [Fin.val_castSucc, b]; omega
      rw [hpow, pow_succ, mul_neg_one]
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- The shifted augmented chain complex `C̃_*(K; k)` in `Rep k G`: `C̃_0 = k` (trivial),
`C̃_{m+1} = k[K_m]`, `d_1 = ε`, and `d_{m+2} = ∑ (-1)^i (d_i)_*`. -/
@[expose] def EquivariantSemiSimplicialComplex.augmentedChainComplex {G : Type u} [Group G]
    (K : EquivariantSemiSimplicialComplex G) (k : Type u) [CommRing k] :
    ChainComplex (Rep.{u} k G) ℕ :=
  ChainComplex.of
    (fun n => match n with | 0 => Rep.trivial k G k | m + 1 => Rep.ofMulAction k G (K.simplex m))
    (fun n => match n with | 0 => augRepHom k G (K.simplex 0) | m + 1 => K.faceDiff k m)
    (fun n => match n with
      | 0 => faceDiff_comp_aug K k
      | m + 1 => faceDiff_comp_faceDiff K k m)

lemma augmentedChainComplex_d_one {G : Type u} [Group G]
    (K : EquivariantSemiSimplicialComplex G) (k : Type u) [CommRing k] :
    (K.augmentedChainComplex k).d 1 0 = augRepHom k G (K.simplex 0) := by
  simp [EquivariantSemiSimplicialComplex.augmentedChainComplex, ChainComplex.of.d]

lemma augmentedChainComplex_d_succ_succ {G : Type u} [Group G]
    (K : EquivariantSemiSimplicialComplex G) (k : Type u) [CommRing k] (m : ℕ) :
    (K.augmentedChainComplex k).d (m + 2) (m + 1) = K.faceDiff k m := by
  simp [EquivariantSemiSimplicialComplex.augmentedChainComplex, ChainComplex.of.d]

/-- The first-quadrant **equivariant hyperhomology bicomplex** `C_q(G, C̃_p(K; k))`. -/
@[expose] def EquivariantSemiSimplicialComplex.hyperhomologyBicomplex {G : Type u} [Group G]
    (K : EquivariantSemiSimplicialComplex G) (k : Type u) [CommRing k] :
    HomologicalComplex₂ (ModuleCat.{u} k) (down ℕ) (down ℕ) :=
  ((groupHomology.chainsFunctor k G).mapHomologicalComplex (down ℕ)).obj
    (K.augmentedChainComplex k)

/-- Exactness of `C̃(K; k)` at degree `p` implies exactness of row `q` of the hyperhomology
bicomplex at degree `p` for every `q : ℕ`. -/
lemma isZero_row_homology_hyperhomologyBicomplex {k G : Type u} [CommRing k] [Group G]
    (K : EquivariantSemiSimplicialComplex G) (p q : ℕ)
    (hex : ∀ x : (K.augmentedChainComplex k).X p,
      (p = 0 ∨ ((K.augmentedChainComplex k).d p (p - 1)).hom x = 0) →
      ∃ y : (K.augmentedChainComplex k).X (p + 1),
        ((K.augmentedChainComplex k).d (p + 1) p).hom y = x) :
    IsZero ((((HomologicalComplex.eval (ModuleCat.{u} k) (down ℕ) q).mapHomologicalComplex
      (down ℕ)).obj (K.hyperhomologyBicomplex k)).homology p) := by
  classical
  let R := ((HomologicalComplex.eval (ModuleCat.{u} k) (down ℕ) q).mapHomologicalComplex
    (down ℕ)).obj (K.hyperhomologyBicomplex k)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  refine (R.exactAt_iff' (p + 1) p (p - 1) (by simp) ?_).2 ?_
  · rcases p with _ | p' <;> simp
  · rw [ShortComplex.moduleCat_exact_iff]
    intro f hf
    let f' : (Fin q → G) →₀ (K.augmentedChainComplex k).X p := f
    have hcoeff : ∀ g : Fin q → G,
        ∃ y : (K.augmentedChainComplex k).X (p + 1),
          ((K.augmentedChainComplex k).d (p + 1) p).hom y = f' g := by
      intro g
      apply hex (f' g)
      rcases p with _ | p'
      · exact Or.inl rfl
      · right
        have hmr : (R.d (p' + 1) p').hom =
            Finsupp.mapRange.linearMap
              (((K.augmentedChainComplex k).d (p' + 1) p').hom.toLinearMap) :=
          groupHomology.chainsMap_id_f_hom_eq_mapRange q _
        have hfg : ((Finsupp.mapRange.linearMap
            (((K.augmentedChainComplex k).d (p' + 1) p').hom.toLinearMap)) f') g = 0 := by
          have h0 : ((R.d (p' + 1) p').hom f') = 0 := hf
          rw [hmr] at h0
          change (Finsupp.mapRange.linearMap
            (((K.augmentedChainComplex k).d (p' + 1) p').hom.toLinearMap)) f' = 0 at h0
          exact congrFun (congrArg DFunLike.coe h0) g
        simpa [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] using hfg
    choose y hy using hcoeff
    let F : (Fin q → G) →₀ (K.augmentedChainComplex k).X (p + 1) :=
      f'.support.sum fun g => Finsupp.single g (y g)
    refine ⟨F, ?_⟩
    have hmr : (R.d (p + 1) p).hom =
        Finsupp.mapRange.linearMap
          (((K.augmentedChainComplex k).d (p + 1) p).hom.toLinearMap) :=
      groupHomology.chainsMap_id_f_hom_eq_mapRange q _
    change (R.d (p + 1) p).hom F = f'
    rw [hmr]
    change (Finsupp.mapRange.linearMap
      (((K.augmentedChainComplex k).d (p + 1) p).hom.toLinearMap))
        (f'.support.sum fun g => Finsupp.single g (y g)) = f'
    rw [map_sum]
    conv_rhs => rw [← Finsupp.sum_single f']
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    exact congrArg (Finsupp.single g) (hy g)

/-- **Total hyperhomology vanishing from augmented acyclicity.** If `C̃(K; k)` is exact in all
degrees `p ≤ D`, then `H_n(Tot C_•(G, C̃_•(K; k))) = 0` for all `n ≤ D`. -/
theorem isZero_hyperhomologyTotal_of_augmented_exact {k G : Type u} [CommRing k] [Group G]
    (K : EquivariantSemiSimplicialComplex G) (D : ℕ)
    (hacyc : ∀ p ≤ D, ∀ x : (K.augmentedChainComplex k).X p,
      (p = 0 ∨ ((K.augmentedChainComplex k).d p (p - 1)).hom x = 0) →
      ∃ y : (K.augmentedChainComplex k).X (p + 1),
        ((K.augmentedChainComplex k).d (p + 1) p).hom y = x)
    (n : ℕ) (hn : n ≤ D) :
    IsZero (((K.hyperhomologyBicomplex k).total (down ℕ)).homology n) :=
  isZero_total_homology_of_rows_exact (K.hyperhomologyBicomplex k) D
    (fun q p hp => isZero_row_homology_hyperhomologyBicomplex K p q (hacyc p hp)) n hn

/-- For a transitive `G`-set `X` with basepoint `σ : X`, `Ind_{Stab_G(σ)}^G k ≅ k[X]` in
`Rep k G`. -/
def transitivePermRepIso (k : Type u) [CommRing k] (G : Type u) [Group G] {X : Type u}
    [MulAction G X] [MulAction.IsPretransitive G X] (σ : X) :
    Rep.ind (MulAction.stabilizer G σ).subtype (Rep.trivial k (MulAction.stabilizer G σ) k) ≅
      Rep.ofMulAction k G X :=
  TauCeti.indTrivialIso k (MulAction.stabilizer G σ) ≪≫
    Rep.mkIso (TauCeti.ofMulActionEquivCongr k (TauCeti.quotientStabilizerEquiv G σ)
      (TauCeti.quotientStabilizerEquiv_smul G σ))

lemma transitivePermRepIso_hom_mk (k : Type u) [CommRing k] (G : Type u) [Group G]
    {X : Type u} [MulAction G X] [MulAction.IsPretransitive G X] (σ : X) (x : G) (a : k) :
    (transitivePermRepIso k G σ).hom.hom
        (Representation.IndV.mk (MulAction.stabilizer G σ).subtype
          (Representation.trivial k (MulAction.stabilizer G σ) k) x a) =
      MonoidAlgebra.single (x⁻¹ • σ) a := by
  rw [transitivePermRepIso, Iso.trans_hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    TauCeti.indTrivialIso_hom_hom_apply_mk, Rep.mkIso_hom_hom_apply]
  change TauCeti.ofMulActionEquivCongr k (TauCeti.quotientStabilizerEquiv G σ)
    (TauCeti.quotientStabilizerEquiv_smul G σ)
    (MonoidAlgebra.single (QuotientGroup.mk x⁻¹) a) = _
  rw [TauCeti.ofMulActionEquivCongr_apply_single, TauCeti.quotientStabilizerEquiv_mk]

/-- **Shapiro's isomorphism on a transitive orbit**:
`H_q(G, k[X]) ≅ H_q(Stab_G(σ), k)` for any transitive `G`-set `X` and basepoint `σ : X`. -/
def shapiroTransitiveIso (k : Type u) [CommRing k] (G : Type u) [Group G] {X : Type u}
    [MulAction G X] [MulAction.IsPretransitive G X] (σ : X) (q : ℕ) :
    groupHomology (Rep.ofMulAction k G X) q ≅
      groupHomology (Rep.trivial k (MulAction.stabilizer G σ) k) q :=
  (groupHomology.functor k G q).mapIso (transitivePermRepIso k G σ).symm ≪≫
    groupHomology.indIso (MulAction.stabilizer G σ) (Rep.trivial k (MulAction.stabilizer G σ) k) q

private lemma shapiroTransitiveIso_inv_eq (k : Type u) [CommRing k] (G : Type u) [Group G]
    {X : Type u} [MulAction G X] [MulAction.IsPretransitive G X] (σ : X) (q : ℕ) :
    (shapiroTransitiveIso k G σ q).inv =
      groupHomology.map (MulAction.stabilizer G σ).subtype
        ((Rep.indResAdjunction.{u, u, u, u} k (MulAction.stabilizer G σ).subtype).unit.app
            (Rep.trivial k (MulAction.stabilizer G σ) k) ≫
          (Rep.resFunctor (MulAction.stabilizer G σ).subtype).map
            (transitivePermRepIso k G σ).hom) q := by
  simp only [shapiroTransitiveIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv,
    groupHomology.functor_map, TauCeti.groupHomology.indIso_inv, ← groupHomology.map_comp]
  rfl

/-- Under `shapiroTransitiveIso`, the augmentation map `H_q(G, k[X]) ⟶ H_q(G, k)` corresponds to
corestriction `H_q(Stab_G(σ), k) ⟶ H_q(G, k)` along `Stab_G(σ) ≤ G`. -/
theorem shapiroTransitiveIso_inv_comp_aug (k : Type u) [CommRing k] (G : Type u) [Group G]
    {X : Type u} [MulAction G X] [MulAction.IsPretransitive G X] (σ : X) (q : ℕ) :
    (shapiroTransitiveIso k G σ q).inv ≫
        groupHomology.map (MonoidHom.id G) (augRepHom k G X) q =
      groupHomology.map (MulAction.stabilizer G σ).subtype
        (trivialResHom k (MulAction.stabilizer G σ).subtype) q := by
  rw [shapiroTransitiveIso_inv_eq, ← groupHomology.map_comp]
  refine groupHomology.map_congr rfl (LinearMap.ext fun a => ?_) q
  change (augRepHom k G X).hom ((transitivePermRepIso k G σ).hom.hom
    (((Rep.indResAdjunction.{u, u, u, u} k (MulAction.stabilizer G σ).subtype).unit.app
      (Rep.trivial k (MulAction.stabilizer G σ) k)).hom a)) = a
  have hunit : ((Rep.indResAdjunction.{u, u, u, u} k (MulAction.stabilizer G σ).subtype).unit.app
      (Rep.trivial k (MulAction.stabilizer G σ) k)).hom a =
      Representation.IndV.mk (MulAction.stabilizer G σ).subtype
        (Representation.trivial k (MulAction.stabilizer G σ) k) 1 a := by
    simp [Rep.indResAdjunction, Rep.indResHomEquiv]
  rw [hunit, transitivePermRepIso_hom_mk, augRepHom_hom_single]

/-- Conjugation homomorphism `Stab_G(σ) →* Stab_G(τ)` sending `s ↦ g⁻¹ s g` when
`f σ = g • τ` for a `G`-equivariant map `f : X → Y`. -/
def conjStabilizerHom {G X Y : Type u} [Group G] [MulAction G X] [MulAction G Y]
    (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) {σ : X} {τ : Y} {g : G}
    (hfg : f σ = g • τ) :
    MulAction.stabilizer G σ →* MulAction.stabilizer G τ where
  toFun s := ⟨g⁻¹ * (s : G) * g, by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← hfg, ← hf,
      MulAction.mem_stabilizer_iff.1 s.2, hfg, inv_smul_smul]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

@[simp] lemma coe_conjStabilizerHom {G X Y : Type u} [Group G] [MulAction G X] [MulAction G Y]
    (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) {σ : X} {τ : Y} {g : G}
    (hfg : f σ = g • τ) (s : MulAction.stabilizer G σ) :
    (conjStabilizerHom f hf hfg s : G) = g⁻¹ * (s : G) * g := by rfl

/-- Under `shapiroTransitiveIso`, a `G`-equivariant map `f : X → Y` between transitive `G`-sets
with `f σ = g • τ` induces on `H_q` the conjugation homomorphism `s ↦ g⁻¹ s g` from
`Stab_G(σ)` to `Stab_G(τ)`. -/
theorem shapiroTransitiveIso_inv_comp_face (k : Type u) [CommRing k] (G : Type u) [Group G]
    {X Y : Type u} [MulAction G X] [MulAction G Y] [MulAction.IsPretransitive G X]
    [MulAction.IsPretransitive G Y] (f : X → Y)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    {σ : X} {τ : Y} {g : G} (hfg : f σ = g • τ) (q : ℕ) :
    (shapiroTransitiveIso k G σ q).inv ≫
        groupHomology.map (MonoidHom.id G) (permMapHom k f hf) q ≫
        (shapiroTransitiveIso k G τ q).hom =
      groupHomology.map (conjStabilizerHom f hf hfg)
        (trivialResHom k (conjStabilizerHom f hf hfg)) q := by
  rw [← Category.assoc, ← Iso.eq_comp_inv, shapiroTransitiveIso_inv_eq,
    shapiroTransitiveIso_inv_eq, ← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_eq_of_conj g
    (fun s => by simp [mul_assoc]) (fun a => ?_) q
  have hunit : ∀ {Z : Type u} [MulAction G Z] (z : Z),
      ((Rep.indResAdjunction.{u, u, u, u} k (MulAction.stabilizer G z).subtype).unit.app
        (Rep.trivial k (MulAction.stabilizer G z) k)).hom a =
      Representation.IndV.mk (MulAction.stabilizer G z).subtype
        (Representation.trivial k (MulAction.stabilizer G z) k) 1 a := fun z => by
    simp [Rep.indResAdjunction, Rep.indResHomEquiv]
  change (permMapHom k f hf).hom ((transitivePermRepIso k G σ).hom.hom
      (((Rep.indResAdjunction.{u, u, u, u} k (MulAction.stabilizer G σ).subtype).unit.app
        (Rep.trivial k (MulAction.stabilizer G σ) k)).hom a)) =
    (Rep.ofMulAction k G Y).ρ g ((transitivePermRepIso k G τ).hom.hom
      (((Rep.indResAdjunction.{u, u, u, u} k (MulAction.stabilizer G τ).subtype).unit.app
        (Rep.trivial k (MulAction.stabilizer G τ) k)).hom a))
  rw [hunit σ, hunit τ, transitivePermRepIso_hom_mk, transitivePermRepIso_hom_mk, inv_one,
    one_smul, one_smul, permMapHom_hom_single, hfg]
  simp [Representation.ofMulAction_single]


end PaperLib.Algebra.KTheory.HomologyStability.EquivariantSimplicialBicomplex
