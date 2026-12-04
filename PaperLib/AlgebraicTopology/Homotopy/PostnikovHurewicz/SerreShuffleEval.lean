/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
public import TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle

/-!
# Explicit Simplicial Shuffle and Degeneracy-Vanishing Evaluation

This module constructs an explicit, transparent recursive Eilenberg–Mac Lane simplicial shuffle
chain map `localShuffle` on simplicial chains of
`R`-modules and proves:

1. **Acyclic-models Eilenberg–Zilber splitting**:
   `localShuffle K L A B ≫ SSet.alexanderWhitney K L A B` is naturally chain homotopic to the
   identity (`localShuffleAlexanderWhitneyHomotopy`).
2. **Fiberwise shuffle–Alexander–Whitney evaluation**: For simplicial maps `φ : K ⟶ M` and
   `τ : K ⊗ L ⟶ N` and any morphism `α : C_p(M; R) ⟶ T` vanishing on degenerate `p`-simplices,
   evaluating the `(p, q)`-component of the Alexander–Whitney projection (`awProj`) on the
   pushforward of `localShuffle` along `(φ ∘ fst, τ)` isolates the single identity shuffle,
   evaluating `α` on `φ(x)` and `τ` at the last vertex `Fin.last p` of `x`
   (`iotaChainComplex_localShuffle_lift_awProj`).

## Main definitions

* `prodSimplex`: syntactic simplex constructor in
  `(K ⊗ L) _⦋m⦌`.
* `localShuffle`: explicit recursive simplicial
  shuffle map `C_*(K; A) ⊗ C_*(L; B) ⟶ C_*(K × L; A ⊗ B)`.
* `localShuffleAlexanderWhitneyHomotopy`: natural
  chain homotopy `localShuffle ≫ SSet.alexanderWhitney ≃ 𝟙`.
* `awProj`: single-bidegree `(p, q)` Alexander–Whitney
  projection composed with a map on degree-`p` chains of the first factor.

## Main results

* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.alexanderWhitney_whiskerRight_eq_awProj`:
  factorization of `AW ≫ (α ▷ C_*(N))` through `awProj` when the target of `α` is concentrated in
  degree `p`.
* `iotaChainComplex_localShuffle_lift_awProj`: closed
  evaluation of fiberwise shuffle–Alexander–Whitney composites for degeneracy-vanishing maps.

## References

* S. Eilenberg and S. Mac Lane, *On the groups H(Π, n), I*, Ann. of Math. 58 (1953), 55–106.
* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953), 200–204.
* C. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Sections 8.5–8.6.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
  AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

section ShuffleEval

variable {R : Type u} [CommRing R]

/-- A simplex of the product simplicial set `K ⊗ L` built from a pair of `m`-simplices of `K` and
`L`, packaged with syntactic type `(K ⊗ L) _⦋m⦌`. -/
abbrev prodSimplex {K L : SSet.{u}} {m : ℕ} (a : K _⦋m⦌) (b : L _⦋m⦌) : (K ⊗ L) _⦋m⦌ :=
  (a, b)

private theorem sset_chainComplex_X_hom_ext {X : SSet.{u}} {A Z : ModuleCat.{u} R} {n : ℕ}
    {f g : (X.chainComplex A).X n ⟶ Z}
    (h : ∀ x : X _⦋n⦌, X.ιChainComplex (R := A) x ≫ f = X.ιChainComplex (R := A) x ≫ g) :
    f = g :=
  (SSet.isColimitChainComplexXCofan X A n).hom_ext fun ⟨x⟩ ↦ h x

/-! ### Transparent product cone and explicit shuffle map -/

private def localProdCone {a b m : ℕ} (x : ((Δ[a] : SSet.{u}) ⊗ Δ[b]) _⦋m⦌) :
    ((Δ[a] : SSet.{u}) ⊗ Δ[b]) _⦋m + 1⦌ :=
  (SSet.stdSimplex.cone x.1, SSet.stdSimplex.cone x.2)

private theorem δ_zero_localProdCone {a b m : ℕ} (x : ((Δ[a] : SSet.{u}) ⊗ Δ[b]) _⦋m⦌) :
    ((Δ[a] : SSet.{u}) ⊗ Δ[b]).δ 0 (localProdCone x) = x :=
  Prod.ext (SSet.stdSimplex.δ_zero_cone _) (SSet.stdSimplex.δ_zero_cone _)

private theorem δ_succ_localProdCone {a b m : ℕ} (x : ((Δ[a] : SSet.{u}) ⊗ Δ[b]) _⦋m + 1⦌)
    (i : Fin (m + 2)) :
    ((Δ[a] : SSet.{u}) ⊗ Δ[b]).δ i.succ (localProdCone x) =
      localProdCone (((Δ[a] : SSet.{u}) ⊗ Δ[b]).δ i x) :=
  Prod.ext (SSet.stdSimplex.δ_succ_cone _ _) (SSet.stdSimplex.δ_succ_cone _ _)

private def localProdConeChain (a b : ℕ) (A : ModuleCat.{u} R) (m : ℕ) :
    (((Δ[a] : SSet.{u}) ⊗ Δ[b]).chainComplex A).X m ⟶
      (((Δ[a] : SSet.{u}) ⊗ Δ[b]).chainComplex A).X (m + 1) :=
  Cofan.IsColimit.desc (SSet.isColimitChainComplexXCofan _ A m) fun x ↦
    ((Δ[a] : SSet.{u}) ⊗ Δ[b]).ιChainComplex (localProdCone x)

@[reassoc (attr := simp)]
private theorem ιChainComplex_localProdConeChain {a b m : ℕ} {A : ModuleCat.{u} R}
    (x : ((Δ[a] : SSet.{u}) ⊗ Δ[b]) _⦋m⦌) :
    ((Δ[a] : SSet.{u}) ⊗ Δ[b]).ιChainComplex (R := A) x ≫ localProdConeChain a b A m =
      ((Δ[a] : SSet.{u}) ⊗ Δ[b]).ιChainComplex (localProdCone x) :=
  Cofan.IsColimit.fac _ _ x

private theorem localProdConeChain_d (a b : ℕ) (A : ModuleCat.{u} R) (m : ℕ) :
    localProdConeChain a b A (m + 1) ≫
        (((Δ[a] : SSet.{u}) ⊗ Δ[b]).chainComplex A).d (m + 1 + 1) (m + 1) =
      𝟙 _ - (((Δ[a] : SSet.{u}) ⊗ Δ[b]).chainComplex A).d (m + 1) m ≫
        localProdConeChain a b A m := by
  refine sset_chainComplex_X_hom_ext fun x ↦ ?_
  simp only [ιChainComplex_localProdConeChain_assoc, SSet.ιChainComplex_d, Preadditive.comp_sub,
    Category.comp_id, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp,
    ιChainComplex_localProdConeChain]
  rw [Fin.sum_univ_succ, δ_zero_localProdCone, Fin.val_zero, pow_zero, one_smul]
  simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg, δ_succ_localProdCone]

@[reassoc]
private theorem chainComplexMap_f_localProdConeChain {a b a' b' : ℕ} {A : ModuleCat.{u} R}
    (f : (Δ[a] : SSet.{u}) ⊗ Δ[b] ⟶ (Δ[a'] : SSet.{u}) ⊗ Δ[b'])
    (hf : ∀ (m : ℕ) (x : ((Δ[a] : SSet.{u}) ⊗ Δ[b]) _⦋m⦌),
      f.app _ (localProdCone x) = localProdCone (f.app _ x)) (m : ℕ) :
    (SSet.chainComplexMap f A).f m ≫ localProdConeChain a' b' A m =
      localProdConeChain a b A m ≫ (SSet.chainComplexMap f A).f (m + 1) := by
  refine sset_chainComplex_X_hom_ext fun x ↦ ?_
  rw [SSet.ι_chainComplexMap_f_assoc, ιChainComplex_localProdConeChain,
    ιChainComplex_localProdConeChain_assoc, SSet.ι_chainComplexMap_f, hf]

private def localHStep (A : ModuleCat.{u} R) (p q n : ℕ) :
    (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex A).X n ⟶
      (((Δ[p + 1] : SSet.{u}) ⊗ Δ[q]).chainComplex A).X (n + 1) :=
  (SSet.chainComplexMap (SSet.stdSimplex.δ 0 ▷ (Δ[q] : SSet.{u})) A).f n ≫
    localProdConeChain (p + 1) q A n

private def localVStep (A : ModuleCat.{u} R) (p q n : ℕ) :
    (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex A).X n ⟶
      (((Δ[p] : SSet.{u}) ⊗ Δ[q + 1]).chainComplex A).X (n + 1) :=
  (SSet.chainComplexMap ((Δ[p] : SSet.{u}) ◁ SSet.stdSimplex.δ 0) A).f n ≫
    localProdConeChain p (q + 1) A n

private def localXFaces (A : ModuleCat.{u} R) (p q n : ℕ) :
    (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex A).X n ⟶
      (((Δ[p + 1] : SSet.{u}) ⊗ Δ[q]).chainComplex A).X n :=
  ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
    (SSet.chainComplexMap (SSet.stdSimplex.δ j ▷ (Δ[q] : SSet.{u})) A).f n

private def localYFaces (A : ModuleCat.{u} R) (p q n : ℕ) :
    (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex A).X n ⟶
      (((Δ[p] : SSet.{u}) ⊗ Δ[q + 1]).chainComplex A).X n :=
  ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
    (SSet.chainComplexMap ((Δ[p] : SSet.{u}) ◁ SSet.stdSimplex.δ j) A).f n

private theorem localHStep_d (A : ModuleCat.{u} R) (p q n : ℕ) :
    localHStep A p q (n + 1) ≫
        (((Δ[p + 1] : SSet.{u}) ⊗ Δ[q]).chainComplex A).d (n + 1 + 1) (n + 1) =
      (SSet.chainComplexMap (SSet.stdSimplex.δ 0 ▷ (Δ[q] : SSet.{u})) A).f (n + 1) -
        (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex A).d (n + 1) n ≫ localHStep A p q n := by
  rw [localHStep, localHStep, Category.assoc, localProdConeChain_d, Preadditive.comp_sub,
    Category.comp_id, (SSet.chainComplexMap _ A).comm_assoc]

private theorem localVStep_d (A : ModuleCat.{u} R) (p q n : ℕ) :
    localVStep A p q (n + 1) ≫
        (((Δ[p] : SSet.{u}) ⊗ Δ[q + 1]).chainComplex A).d (n + 1 + 1) (n + 1) =
      (SSet.chainComplexMap ((Δ[p] : SSet.{u}) ◁ SSet.stdSimplex.δ 0) A).f (n + 1) -
        (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex A).d (n + 1) n ≫ localVStep A p q n := by
  rw [localVStep, localVStep, Category.assoc, localProdConeChain_d, Preadditive.comp_sub,
    Category.comp_id, (SSet.chainComplexMap _ A).comm_assoc]

private theorem localHStep_whiskerRight_succ (A : ModuleCat.{u} R) (p q n : ℕ) (k : Fin (p + 2)) :
    localHStep A p q n ≫
        (SSet.chainComplexMap (SSet.stdSimplex.δ k.succ ▷ (Δ[q] : SSet.{u})) A).f (n + 1) =
      (SSet.chainComplexMap (SSet.stdSimplex.δ k ▷ (Δ[q] : SSet.{u})) A).f n ≫
        localHStep A (p + 1) q n := by
  rw [localHStep, localHStep, Category.assoc, ← chainComplexMap_f_localProdConeChain _
      (fun _ x ↦ Prod.ext
        (SSet.stdSimplex.map_cone (SimplexCategory.δ k.succ) (Fin.succ_succAbove_zero k) x.1) rfl),
    SSet.chainComplexMap_f_comp_assoc, SSet.chainComplexMap_f_comp_assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, SSet.stdSimplex.δ_comp_δ (Fin.zero_le k), Fin.castSucc_zero]

private theorem localHStep_whiskerLeft_succ (A : ModuleCat.{u} R) (p q n : ℕ) (k : Fin (q + 1)) :
    localHStep A p q n ≫
        (SSet.chainComplexMap ((Δ[p + 1] : SSet.{u}) ◁ SSet.stdSimplex.δ k.succ) A).f (n + 1) =
      (SSet.chainComplexMap ((Δ[p] : SSet.{u}) ◁ SSet.stdSimplex.δ k.succ) A).f n ≫
        localHStep A p (q + 1) n := by
  rw [localHStep, localHStep, Category.assoc, ← chainComplexMap_f_localProdConeChain _
      (fun _ x ↦ Prod.ext rfl
        (SSet.stdSimplex.map_cone (SimplexCategory.δ k.succ) (Fin.succ_succAbove_zero k) x.2)),
    SSet.chainComplexMap_f_comp_assoc, SSet.chainComplexMap_f_comp_assoc, whisker_exchange]

private theorem localVStep_whiskerLeft_succ (A : ModuleCat.{u} R) (p q n : ℕ) (k : Fin (q + 2)) :
    localVStep A p q n ≫
        (SSet.chainComplexMap ((Δ[p] : SSet.{u}) ◁ SSet.stdSimplex.δ k.succ) A).f (n + 1) =
      (SSet.chainComplexMap ((Δ[p] : SSet.{u}) ◁ SSet.stdSimplex.δ k) A).f n ≫
        localVStep A p (q + 1) n := by
  rw [localVStep, localVStep, Category.assoc, ← chainComplexMap_f_localProdConeChain _
      (fun _ x ↦ Prod.ext rfl
        (SSet.stdSimplex.map_cone (SimplexCategory.δ k.succ) (Fin.succ_succAbove_zero k) x.2)),
    SSet.chainComplexMap_f_comp_assoc, SSet.chainComplexMap_f_comp_assoc, ← whiskerLeft_comp,
    ← whiskerLeft_comp, SSet.stdSimplex.δ_comp_δ (Fin.zero_le k), Fin.castSucc_zero]

private theorem localVStep_whiskerRight_succ (A : ModuleCat.{u} R) (p q n : ℕ) (k : Fin (p + 1)) :
    localVStep A p q n ≫
        (SSet.chainComplexMap (SSet.stdSimplex.δ k.succ ▷ (Δ[q + 1] : SSet.{u})) A).f (n + 1) =
      (SSet.chainComplexMap (SSet.stdSimplex.δ k.succ ▷ (Δ[q] : SSet.{u})) A).f n ≫
        localVStep A (p + 1) q n := by
  rw [localVStep, localVStep, Category.assoc, ← chainComplexMap_f_localProdConeChain _
      (fun _ x ↦ Prod.ext
        (SSet.stdSimplex.map_cone (SimplexCategory.δ k.succ) (Fin.succ_succAbove_zero k) x.1) rfl),
    SSet.chainComplexMap_f_comp_assoc, SSet.chainComplexMap_f_comp_assoc, ← whisker_exchange]

@[reassoc]
private theorem whiskerLeft_localHStep (A : ModuleCat.{u} R) (p q n : ℕ) :
    (SSet.chainComplexMap ((Δ[p] : SSet.{u}) ◁ SSet.stdSimplex.δ 0) A).f n ≫
        localHStep A p (q + 1) n =
      (SSet.chainComplexMap (SSet.stdSimplex.δ 0 ▷ (Δ[q] : SSet.{u})) A).f n ≫
        localVStep A (p + 1) q n := by
  rw [localHStep, localVStep, SSet.chainComplexMap_f_comp_assoc, SSet.chainComplexMap_f_comp_assoc,
    whisker_exchange]

@[reassoc]
private theorem localHStep_xFaces (A : ModuleCat.{u} R) (p q n : ℕ) :
    localHStep A p q n ≫ localXFaces A (p + 1) q (n + 1) =
      localHStep A p q n ≫
        (SSet.chainComplexMap (SSet.stdSimplex.δ 0 ▷ (Δ[q] : SSet.{u})) A).f (n + 1) -
      localXFaces A p q n ≫ localHStep A (p + 1) q n := by
  rw [localXFaces, localXFaces, Fin.sum_univ_succ, Preadditive.comp_add, Preadditive.comp_sum,
    Preadditive.sum_comp]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Preadditive.comp_neg, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    localHStep_whiskerRight_succ, Finset.sum_neg_distrib, sub_eq_add_neg]

@[reassoc]
private theorem localVStep_yFaces (A : ModuleCat.{u} R) (p q n : ℕ) :
    localVStep A p q n ≫ localYFaces A p (q + 1) (n + 1) =
      localVStep A p q n ≫
        (SSet.chainComplexMap ((Δ[p] : SSet.{u}) ◁ SSet.stdSimplex.δ 0) A).f (n + 1) -
      localYFaces A p q n ≫ localVStep A p (q + 1) n := by
  rw [localYFaces, localYFaces, Fin.sum_univ_succ, Preadditive.comp_add, Preadditive.comp_sum,
    Preadditive.sum_comp]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Preadditive.comp_neg, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    localVStep_whiskerLeft_succ, Finset.sum_neg_distrib, sub_eq_add_neg]

@[reassoc]
private theorem localHStep_yFaces (A : ModuleCat.{u} R) (p q n : ℕ) :
    localHStep A p q n ≫ localYFaces A (p + 1) q (n + 1) =
      localHStep A p q n ≫
        (SSet.chainComplexMap ((Δ[p + 1] : SSet.{u}) ◁ SSet.stdSimplex.δ 0) A).f (n + 1) +
      localYFaces A p q n ≫ localHStep A p (q + 1) n -
      (SSet.chainComplexMap ((Δ[p] : SSet.{u}) ◁ SSet.stdSimplex.δ 0) A).f n ≫
        localHStep A p (q + 1) n := by
  rw [localYFaces, localYFaces, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [Fin.sum_univ_succ (n := q + 1), Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, localHStep_whiskerLeft_succ]
  abel

@[reassoc]
private theorem localVStep_xFaces (A : ModuleCat.{u} R) (p q n : ℕ) :
    localVStep A p q n ≫ localXFaces A p (q + 1) (n + 1) =
      localVStep A p q n ≫
        (SSet.chainComplexMap (SSet.stdSimplex.δ 0 ▷ (Δ[q + 1] : SSet.{u})) A).f (n + 1) +
      localXFaces A p q n ≫ localVStep A (p + 1) q n -
      (SSet.chainComplexMap (SSet.stdSimplex.δ 0 ▷ (Δ[q] : SSet.{u})) A).f n ≫
        localVStep A (p + 1) q n := by
  rw [localXFaces, localXFaces, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [Fin.sum_univ_succ (n := p + 1), Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, localVStep_whiskerRight_succ]
  abel

private def localShuffleChain (A : ModuleCat.{u} R) (p q n : ℕ) (h : p + q = n) :
    A ⟶ (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex A).X n :=
  match p, q, n, h with
  | 0, 0, 0, _ => ((Δ[0] : SSet.{u}) ⊗ Δ[0]).ιChainComplex
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)))
  | p + 1, 0, n + 1, _ => localShuffleChain A p 0 n (by omega) ≫ localHStep A p 0 n
  | 0, q + 1, n + 1, _ => localShuffleChain A 0 q n (by omega) ≫ localVStep A 0 q n
  | p + 1, q + 1, n + 1, _ =>
      localShuffleChain A p (q + 1) n (by omega) ≫ localHStep A p (q + 1) n +
      (-1 : ℤ) ^ (p + 1) • localShuffleChain A (p + 1) q n (by omega) ≫ localVStep A (p + 1) q n
  | 0, 0, _ + 1, h | _ + 1, _, 0, h | 0, _ + 1, 0, h => absurd h (by omega)

private def localXFace (A : ModuleCat.{u} R) (p q n : ℕ) (h : p + q = n + 1) :
    A ⟶ (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex A).X n :=
  match p, q, n, h with
  | 0, _, _, _ => 0
  | p + 1, q, n, _ => localShuffleChain A p q n (by omega) ≫ localXFaces A p q n

private def localYFace (A : ModuleCat.{u} R) (p q n : ℕ) (h : p + q = n + 1) :
    A ⟶ (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex A).X n :=
  match p, q, n, h with
  | _, 0, _, _ => 0
  | p, q + 1, n, _ => localShuffleChain A p q n (by omega) ≫ localYFaces A p q n

private theorem localShuffleChain_zero_left (A : ModuleCat.{u} R) (q : ℕ) (h : 0 + q = q)
    (f : (Δ[q] : SSet.{u}) ⟶ Δ[0]) :
    localShuffleChain A 0 q q h = ((Δ[0] : SSet.{u}) ⊗ Δ[q]).ιChainComplex
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift f (𝟙 _))) := by
  induction q with
  | zero =>
    rw [localShuffleChain]
    congr 1
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
      (SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  | succ q ih =>
    rw [localShuffleChain, localVStep, ih _ (SSet.stdSimplex.δ 0 ≫ f),
      SSet.ι_chainComplexMap_f_assoc, ιChainComplex_localProdConeChain]
    congr 1
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
      (SSet.stdSimplex.cone_δ_zero_yonedaEquiv_id q)

private theorem localShuffleChain_d (A : ModuleCat.{u} R) (n : ℕ) :
    ∀ (p q : ℕ) (h : p + q = n + 1),
      localShuffleChain A p q (n + 1) h ≫
          (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex A).d (n + 1) n =
        localXFace A p q n h + (-1 : ℤ) ^ p • localYFace A p q n h := by
  induction n with
  | zero =>
    rintro (_ | _ | p) (_ | _ | q) h
    · omega
    · rw [localShuffleChain, localVStep, localXFace, localYFace, localYFaces, localShuffleChain]
      simp only [Category.assoc, ιChainComplex_localProdConeChain_assoc,
        SSet.ι_chainComplexMap_f_assoc, SSet.ιChainComplex_d, Preadditive.comp_add,
        Preadditive.comp_zsmul, SSet.ι_chainComplexMap_f, zero_add, Fin.sum_univ_succ,
        Fin.sum_univ_zero, add_zero, δ_zero_localProdCone, pow_zero, one_smul]
      congr 3
      have hy2 : (SSet.yonedaEquiv (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]))).2 =
          SSet.stdSimplex.const 0 0 _ :=
        SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
        ((SSet.stdSimplex.δ_one_cone _).trans ?_)
      change SSet.stdSimplex.const 1 0 _ = (SSet.stdSimplex.δ 1).app (op ⦋0⦌)
        (SSet.yonedaEquiv (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]))).2
      rw [hy2]
      exact SSet.stdSimplex.ext _ _ fun i ↦ by
        fin_cases i
        rfl
    · omega
    · rw [localShuffleChain, localHStep, localXFace, localYFace, localXFaces, localShuffleChain]
      simp only [Category.assoc, ιChainComplex_localProdConeChain_assoc,
        SSet.ι_chainComplexMap_f_assoc, SSet.ιChainComplex_d, Preadditive.comp_add,
        Preadditive.comp_zsmul, SSet.ι_chainComplexMap_f, Fin.sum_univ_succ,
        Fin.sum_univ_zero, add_zero, δ_zero_localProdCone, Fin.val_zero, pow_zero,
        one_smul, smul_zero]
      congr 3
      have hy1 : (SSet.yonedaEquiv (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]))).1 =
          SSet.stdSimplex.const 0 0 _ :=
        SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
      refine Prod.ext ((SSet.stdSimplex.δ_one_cone _).trans ?_)
        (SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
      change SSet.stdSimplex.const 1 0 _ = (SSet.stdSimplex.δ 1).app (op ⦋0⦌)
        (SSet.yonedaEquiv (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]))).1
      rw [hy1]
      exact SSet.stdSimplex.ext _ _ fun i ↦ by
        fin_cases i
        rfl
    · omega
    · omega
    · omega
    · omega
    · omega
  | succ n ih =>
    rintro (_ | p) (_ | q) h
    · omega
    · rcases q with _ | q
      · omega
      rw [localShuffleChain, Category.assoc, localVStep_d, Preadditive.comp_sub,
        reassoc_of% (ih 0 (q + 1) (by omega))]
      simp only [localXFace, localYFace, localShuffleChain, Category.assoc, localVStep_yFaces,
        Preadditive.comp_sub, zero_add, pow_zero, one_smul]
    · rcases p with _ | p
      · omega
      rw [localShuffleChain, Category.assoc, localHStep_d, Preadditive.comp_sub,
        reassoc_of% (ih (p + 1) 0 (by omega))]
      simp only [localXFace, localYFace, localShuffleChain, Category.assoc, localHStep_xFaces,
        Preadditive.comp_sub, smul_zero, add_zero]
    · rw [localShuffleChain, Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
        Category.assoc, localHStep_d, localVStep_d, Preadditive.comp_sub, Preadditive.comp_sub,
        reassoc_of% (ih p (q + 1) (by omega)), reassoc_of% (ih (p + 1) q (by omega))]
      rcases p with _ | p
      · rcases q with _ | q
        all_goals
          simp only [localXFace, localYFace, localShuffleChain, Category.assoc,
            Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_sub,
            Preadditive.zsmul_comp, smul_zero, zero_add, add_zero,
            localHStep_yFaces, localVStep_xFaces, localVStep_yFaces, whiskerLeft_localHStep]
          module
      · rcases q with _ | q
        all_goals
          simp only [localXFace, localYFace, localShuffleChain, Category.assoc,
            Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_sub,
            Preadditive.zsmul_comp, smul_zero, add_zero, localHStep_xFaces,
            localHStep_yFaces, localVStep_xFaces, localVStep_yFaces, whiskerLeft_localHStep]
          module

private def localShuffleX (K L : SSet.{u}) (A B : ModuleCat.{u} R) (n : ℕ) :
    (K.chainComplex A ⊗ L.chainComplex B).X n ⟶ ((K ⊗ L).chainComplex (A ⊗ B)).X n :=
  mapBifunctorDesc fun p q h ↦ SSet.tensorChainComplexXDesc fun x y ↦
    localShuffleChain (A ⊗ B) p q n h ≫
      (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y) (A ⊗ B)).f n

@[reassoc]
private theorem ι_localShuffleX (K L : SSet.{u}) (A B : ModuleCat.{u} R) {p q n : ℕ}
    (x : K _⦋p⦌) (y : L _⦋q⦌) (h : p + q = n) :
    (K.ιChainComplex (R := A) x ⊗ₘ L.ιChainComplex (R := B) y) ≫
        ιTensorObj (K.chainComplex A) (L.chainComplex B) p q n h ≫ localShuffleX K L A B n =
      localShuffleChain (A ⊗ B) p q n h ≫
        (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y) (A ⊗ B)).f n :=
  by simp [localShuffleX]

/-- Explicit Eilenberg–Mac Lane simplicial shuffle chain map with transparent recursion. -/
def localShuffle (K L : SSet.{u}) (A B : ModuleCat.{u} R) :
    K.chainComplex A ⊗ L.chainComplex B ⟶ (K ⊗ L).chainComplex (A ⊗ B) where
  f := localShuffleX K L A B
  comm' := by
    rintro _ n rfl
    refine mapBifunctor.hom_ext fun p q h ↦ SSet.tensorChainComplexX_hom_ext fun x y ↦ ?_
    have hd : (K.chainComplex A ⊗ L.chainComplex B).d (n + 1) n =
        mapBifunctor.D₁ _ _ (curriedTensor _) (ComplexShape.down ℕ) (n + 1) n +
          mapBifunctor.D₂ _ _ (curriedTensor _) (ComplexShape.down ℕ) (n + 1) n :=
      mapBifunctor.d_eq _ _ _ _ _ _
    have hD₁ : (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex A) (L.chainComplex B) p q (n + 1) h ≫
        mapBifunctor.D₁ (K.chainComplex A) (L.chainComplex B) (curriedTensor _)
          (ComplexShape.down ℕ) (n + 1) n ≫ localShuffleX K L A B n =
        localXFace (A ⊗ B) p q n h ≫
          (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
            (A ⊗ B)).f n := by
      rcases p with _ | p
      · obtain rfl : q = n + 1 := by
          simp at h
          omega
        rw [ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp, comp_zero, localXFace, zero_comp]
      · rw [ChainComplex.ιTensorObj_D₁_succ_assoc, tensorHom_comp_whiskerRight_assoc,
          SSet.ιChainComplex_d, sum_tensor, Preadditive.sum_comp, localXFace, localXFaces,
          Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zsmul_tensorHom, Preadditive.zsmul_comp, ι_localShuffleX, Preadditive.zsmul_comp,
          Preadditive.comp_zsmul, SSet.chainComplexMap_f_comp, whiskerRight_comp_tensorHom,
          SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    have hD₂ : (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex A) (L.chainComplex B) p q (n + 1) h ≫
        mapBifunctor.D₂ (K.chainComplex A) (L.chainComplex B) (curriedTensor _)
          (ComplexShape.down ℕ) (n + 1) n ≫ localShuffleX K L A B n =
        ((-1 : ℤ) ^ p • localYFace (A ⊗ B) p q n h) ≫
          (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
            (A ⊗ B)).f n := by
      rcases q with _ | q
      · obtain rfl : p = n + 1 := by
          simp at h
          omega
        rw [ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp, comp_zero, localYFace, smul_zero,
          zero_comp]
      · simp only [ChainComplex.ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp,
          Preadditive.comp_zsmul, Category.assoc, tensorHom_comp_whiskerLeft_assoc,
          SSet.ιChainComplex_d, tensor_sum, Preadditive.sum_comp, localYFace, localYFaces,
          Preadditive.comp_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [tensorHom_zsmul, Preadditive.zsmul_comp, ι_localShuffleX, SSet.chainComplexMap_f_comp,
          whiskerLeft_comp_tensorHom, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    rw [ι_localShuffleX_assoc, (SSet.chainComplexMap _ _).comm, ← Category.assoc,
      localShuffleChain_d, hd]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
    rw [hD₁, hD₂]

@[reassoc]
private theorem ιChainComplex_tensorHom_ιChainComplex_localShuffle_f (K L : SSet.{u})
    (A B : ModuleCat.{u} R) {p q n : ℕ} (x : K _⦋p⦌) (y : L _⦋q⦌) (h : p + q = n) :
    (K.ιChainComplex (R := A) x ⊗ₘ L.ιChainComplex (R := B) y) ≫
        ιTensorObj (K.chainComplex A) (L.chainComplex B) p q n h ≫
        (localShuffle K L A B).f n =
      localShuffleChain (A ⊗ B) p q n h ≫
        (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y) (A ⊗ B)).f n :=
  ι_localShuffleX K L A B x y h

@[reassoc]
theorem localShuffle_naturality {K K' L L' : SSet.{u}} (f : K ⟶ K') (g : L ⟶ L')
    (A B : ModuleCat.{u} R) :
    (SSet.chainComplexMap f A ⊗ₘ SSet.chainComplexMap g B) ≫ localShuffle K' L' A B =
      localShuffle K L A B ≫ SSet.chainComplexMap (f ⊗ₘ g) (A ⊗ B) := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q h ↦ SSet.tensorChainComplexX_hom_ext fun x y ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, tensorHom_eq_mapBifunctorMap,
    ι_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, SSet.ι_chainComplexMap_f,
    SSet.ι_chainComplexMap_f, ιChainComplex_tensorHom_ιChainComplex_localShuffle_f,
    ιChainComplex_tensorHom_ιChainComplex_localShuffle_f_assoc, SSet.chainComplexMap_f_comp,
    tensorHom_comp_tensorHom, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]

theorem localShuffle_f_zero (K L : SSet.{u}) (A B : ModuleCat.{u} R) :
    (localShuffle K L A B).f 0 = (SSet.shuffle K L A B).f 0 := by
  refine mapBifunctor.hom_ext fun p q h ↦ SSet.tensorChainComplexX_hom_ext fun x y ↦ ?_
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by
    simp at h
    omega
  rw [ιChainComplex_tensorHom_ιChainComplex_localShuffle_f, localShuffleChain,
    SSet.ι_chainComplexMap_f, SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_zero]
  exact congrArg _ (Prod.ext (SSet.yonedaEquiv_symm_app_id x) (SSet.yonedaEquiv_symm_app_id y))

/-- Natural chain homotopy `AW ∘ localShuffle ≃ 𝟙` via acyclic models. -/
def localShuffleAlexanderWhitneyHomotopy (K L : SSet.{u}) (A B : ModuleCat.{u} R) :
    _root_.Homotopy (localShuffle K L A B ≫ SSet.alexanderWhitney K L A B) (𝟙 _) :=
  SSet.tensorChainComplexHomotopy
    (fun K L ↦ localShuffle K L A B ≫ SSet.alexanderWhitney K L A B)
    (fun _ _ ↦ 𝟙 _)
    (fun _ _ _ _ f g ↦ by
      rw [localShuffle_naturality_assoc, SSet.alexanderWhitney_naturality, Category.assoc])
    (fun _ _ _ _ _ _ ↦ by rw [Category.comp_id, Category.id_comp])
    (fun K L ↦ by
      rw [HomologicalComplex.comp_f, localShuffle_f_zero, SSet.shuffle_alexanderWhitney_f_zero,
        HomologicalComplex.id_f])
    K L

@[reassoc]
theorem localShuffleAlexanderWhitneyHomotopy_hom_naturality {K K' L L' : SSet.{u}}
    (f : K ⟶ K') (g : L ⟶ L') (A B : ModuleCat.{u} R) (i j : ℕ) :
    (SSet.chainComplexMap f A ⊗ₘ SSet.chainComplexMap g B).f i ≫
        (localShuffleAlexanderWhitneyHomotopy K' L' A B).hom i j =
      (localShuffleAlexanderWhitneyHomotopy K L A B).hom i j ≫
        (SSet.chainComplexMap f A ⊗ₘ SSet.chainComplexMap g B).f j :=
  SSet.tensorChainComplexHomotopy_hom_naturality _ _ _ _ _ f g i j

/-! ### Degeneracy-vanishing evaluation on `localShuffle` -/

/-- The single-bidegree `(p, q)` Alexander–Whitney projection on
`(M ⊗ N).chainComplex (ModuleCat.of R R ⊗ ModuleCat.of R R)` in degree `n = p + q`, composed with
`α : C_p(M; R) ⟶ T` on the first factor. -/
def awProj (M N : SSet.{u}) {T : ModuleCat.{u} R} (p q n : ℕ) (hn : p + q = n)
    (α : (M.chainComplex (ModuleCat.of R R)).X p ⟶ T) :
    ((M ⊗ N).chainComplex (ModuleCat.of R R ⊗ ModuleCat.of R R)).X n ⟶
      T ⊗ (N.chainComplex (ModuleCat.of R R)).X q :=
  Cofan.IsColimit.desc
    (SSet.isColimitChainComplexXCofan (M ⊗ N) (ModuleCat.of R R ⊗ ModuleCat.of R R) n)
    fun x ↦
      (M.ιChainComplex (M.map (SimplexCategory.subinterval 0 p (by omega)).op x.1) ≫ α) ⊗ₘ
        N.ιChainComplex (N.map (SimplexCategory.subinterval p q (by omega)).op x.2)

@[reassoc (attr := simp)]
theorem iotaChainComplex_awProj (M N : SSet.{u}) {T : ModuleCat.{u} R} (p q n : ℕ) (hn : p + q = n)
    (α : (M.chainComplex (ModuleCat.of R R)).X p ⟶ T) (x : (M ⊗ N) _⦋n⦌) :
    (M ⊗ N).ιChainComplex (R := ModuleCat.of R R ⊗ ModuleCat.of R R) x ≫ awProj M N p q n hn α =
      (M.ιChainComplex (M.map (SimplexCategory.subinterval 0 p (by omega)).op x.1) ≫ α) ⊗ₘ
        N.ιChainComplex (N.map (SimplexCategory.subinterval p q (by omega)).op x.2) :=
  Cofan.IsColimit.fac _ _ x

/-- When `α : C(M; R) ⟶ K'` lands in a chain complex `K'` whose terms vanish outside degree `p`,
the Alexander–Whitney map followed by `α ▷ C(N; R)` in degree `n = p + q` factors through
`awProj`. -/
theorem alexanderWhitney_whiskerRight_eq_awProj (M N : SSet.{u})
    {K' : ChainComplex (ModuleCat.{u} R) ℕ} (p q n : ℕ) (hn : p + q = n)
    (hzero : ∀ a : ℕ, a ≠ p → IsZero (K'.X a))
    (α : M.chainComplex (ModuleCat.of R R) ⟶ K') :
    (SSet.alexanderWhitney M N (ModuleCat.of R R) (ModuleCat.of R R) ≫
      (α ▷ N.chainComplex (ModuleCat.of R R))).f n =
      awProj M N p q n hn (α.f p) ≫
        ιTensorObj K' (N.chainComplex (ModuleCat.of R R)) p q n hn := by
  refine sset_chainComplex_X_hom_ext fun x ↦ ?_
  rw [HomologicalComplex.comp_f, SSet.ιChainComplex_alexanderWhitney_f_assoc,
    Preadditive.sum_comp, iotaChainComplex_awProj_assoc]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
  · have hsub : n - p = q := by omega
    rw [← tensorHom_id]
    erw [Category.assoc, HomologicalComplex.ι_tensorHom]
    cases hsub
    rw [HomologicalComplex.id_f, tensorHom_id, tensorHom_comp_whiskerRight_assoc]
  · intro a _ ha
    have hne : (a : ℕ) ≠ p := fun h ↦ ha (Fin.ext h)
    rw [← tensorHom_id]
    erw [Category.assoc, HomologicalComplex.ι_tensorHom]
    have hz : IsZero (K'.X a) := hzero a hne
    rw [HomologicalComplex.id_f, tensorHom_id, tensorHom_comp_whiskerRight_assoc,
      hz.eq_of_tgt (_ ≫ α.f a) 0, MonoidalPreadditive.zero_tensor, zero_comp]
  · intro hp
    exact False.elim (hp (Finset.mem_univ _))

private theorem localShuffleChain_succ_comp_eq_zero_of_apply_zero
    {A Z : ModuleCat.{u} R} (p q n : ℕ) (hn : p + 1 + q = n)
    (φ : (((Δ[p + 1] : SSet.{u}) ⊗ Δ[q]).chainComplex A).X n ⟶ Z)
    (hφ : ∀ x : ((Δ[p + 1] : SSet.{u}) ⊗ Δ[q]) _⦋n⦌, x.1 0 = 0 →
      ((Δ[p + 1] : SSet.{u}) ⊗ Δ[q]).ιChainComplex (R := A) x ≫ φ = 0) :
    localShuffleChain A (p + 1) q n hn ≫ φ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
  have hcone : localProdConeChain (p + 1) q A m ≫ φ = 0 := by
    refine sset_chainComplex_X_hom_ext fun x ↦ ?_
    rw [ιChainComplex_localProdConeChain_assoc, comp_zero]
    exact hφ (localProdCone x) (SSet.stdSimplex.cone_apply_zero x.1)
  cases q with
  | zero =>
    simp [localShuffleChain, localHStep, Category.assoc, hcone]
  | succ q =>
    simp [localShuffleChain, localHStep, localVStep, Preadditive.add_comp, Category.assoc, hcone]

private theorem subinterval_cone_eq_map_σ_zero {p q n : ℕ} (hn : p + 1 + q = n)
    (u : (Δ[p + 1] : SSet.{u}) _⦋n⦌) (hu : u 0 = 0) :
    let w : (Δ[p + 1] : SSet.{u}) _⦋p + 1⦌ :=
      (Δ[p + 1] : SSet.{u}).map
        (SimplexCategory.subinterval 0 (p + 1) (by omega : 0 + (p + 1) ≤ n + 1)).op
        (SSet.stdSimplex.cone u)
    w = (Δ[p + 1] : SSet.{u}).map (SimplexCategory.σ (0 : Fin (p + 1))).op
      ((Δ[p + 1] : SSet.{u}).δ 0 w) := by
  intro w
  refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
  cases j using Fin.cases with
  | zero =>
    change SSet.stdSimplex.cone u 0 = SSet.stdSimplex.cone u 1
    rw [SSet.stdSimplex.cone_apply_zero, ← Fin.succ_zero_eq_one,
      SSet.stdSimplex.cone_apply_succ, hu]
  | succ j =>
    have hσ : (SimplexCategory.σ (0 : Fin (p + 1))).toOrderHom j.succ = j := by
      ext
      simp [SimplexCategory.σ, Fin.predAbove]
    change SSet.stdSimplex.cone u ⟨j.val + 1, _⟩ =
      SSet.stdSimplex.cone u
        ⟨((SimplexCategory.σ (0 : Fin (p + 1))).toOrderHom j.succ).val + 1, _⟩
    simp [hσ]

private theorem not_mono_σ_zero (p : ℕ) : ¬Mono (SimplexCategory.σ (0 : Fin (p + 1))) := by
  rw [SimplexCategory.mono_iff_injective]
  intro hinj
  have h01 : (SimplexCategory.σ (0 : Fin (p + 1))).toOrderHom (0 : Fin (p + 2)) =
      (SimplexCategory.σ (0 : Fin (p + 1))).toOrderHom (1 : Fin (p + 2)) := by
    ext
    simp [SimplexCategory.σ, Fin.predAbove]
  exact Fin.zero_ne_one (hinj h01)

private def coneSimplexHom {p : ℕ} {Δ' : SimplexCategory} (θ : ⦋p⦌ ⟶ Δ') :
    ⦋p + 1⦌ ⟶ ⦋Δ'.len + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 fun k ↦ (θ.toOrderHom k).succ, by
      intro i j hij
      cases i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (Nat.not_lt_zero _ hij)
        | succ j =>
          exact Fin.succ_le_succ_iff.2 (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hij))⟩

private theorem coneSimplexHom_apply_zero {p : ℕ} {Δ' : SimplexCategory} (θ : ⦋p⦌ ⟶ Δ') :
    (coneSimplexHom θ).toOrderHom 0 = 0 := rfl

private theorem coneSimplexHom_apply_succ {p : ℕ} {Δ' : SimplexCategory} (θ : ⦋p⦌ ⟶ Δ')
    (k : Fin (p + 1)) :
    (coneSimplexHom θ).toOrderHom k.succ = (θ.toOrderHom k).succ := rfl

private theorem not_mono_coneSimplexHom {p : ℕ} {Δ' : SimplexCategory} {θ : ⦋p⦌ ⟶ Δ'}
    (hθ : ¬Mono θ) : ¬Mono (coneSimplexHom θ) := by
  rw [SimplexCategory.mono_iff_injective] at hθ ⊢
  intro hinj
  apply hθ
  intro i j hij
  have hEq : (coneSimplexHom θ).toOrderHom i.succ = (coneSimplexHom θ).toOrderHom j.succ := by
    rw [coneSimplexHom_apply_succ, coneSimplexHom_apply_succ, hij]
  exact Fin.succ_injective _ (hinj hEq)

private theorem cone_δ_zero_map_eq {p : ℕ} {Δ' : SimplexCategory} (θ : ⦋p⦌ ⟶ Δ')
    (w : (Δ[p] : SSet.{u}).obj (op Δ')) :
    SSet.stdSimplex.cone ((SSet.stdSimplex.δ 0).app _ ((Δ[p] : SSet.{u}).map θ.op w)) =
      (Δ[p + 1] : SSet.{u}).map (coneSimplexHom θ).op
        (SSet.stdSimplex.cone ((SSet.stdSimplex.δ 0).app _ w)) := by
  refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
  cases j using Fin.cases with
  | zero =>
    rw [SSet.stdSimplex.cone_apply_zero]
    change (0 : Fin (p + 2)) =
      SSet.stdSimplex.cone ((SSet.stdSimplex.δ 0).app _ w) ((coneSimplexHom θ).toOrderHom 0)
    rw [coneSimplexHom_apply_zero, SSet.stdSimplex.cone_apply_zero]
  | succ j =>
    rw [SSet.stdSimplex.cone_apply_succ]
    change (((Δ[p] : SSet.{u}).map θ.op w) j).succ =
      SSet.stdSimplex.cone ((SSet.stdSimplex.δ 0).app _ w) ((coneSimplexHom θ).toOrderHom j.succ)
    rw [coneSimplexHom_apply_succ, SSet.stdSimplex.cone_apply_succ]
    rfl

private theorem localShuffleChain_comp_lift_awProj
    {N : SSet.{u}} {T : ModuleCat.{u} R} (p : ℕ) :
    ∀ {M : SSet.{u}} (q n : ℕ) (hn : p + q = n)
      (g₁ : (Δ[p] : SSet.{u}) ⟶ M) (g₂ : (Δ[p] : SSet.{u}) ⊗ Δ[q] ⟶ N)
      (α : (M.chainComplex (ModuleCat.of R R)).X p ⟶ T),
      (∀ (Δ' : SimplexCategory) (θ : ⦋p⦌ ⟶ Δ'), ¬Mono θ →
        ∀ (σ : M.obj (op Δ')),
          M.ιChainComplex (R := ModuleCat.of R R) (M.map θ.op σ) ≫ α = 0) →
      localShuffleChain (ModuleCat.of R R ⊗ ModuleCat.of R R) p q n hn ≫
        (SSet.chainComplexMap
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) ≫ g₁) g₂)
          (ModuleCat.of R R ⊗ ModuleCat.of R R)).f n ≫
        awProj M N p q n hn α =
      (M.ιChainComplex (R := ModuleCat.of R R) (g₁.app _ (SSet.yonedaEquiv (𝟙 _))) ≫ α) ⊗ₘ
        N.ιChainComplex (R := ModuleCat.of R R) (g₂.app _
          (prodSimplex (SSet.stdSimplex.const p (Fin.last p) _) (SSet.yonedaEquiv (𝟙 _)))) := by
  induction p with
  | zero =>
    intro M q n hn g₁ g₂ α _
    obtain rfl : q = n := by omega
    let f0 : (Δ[q] : SSet.{u}) ⟶ Δ[0] :=
      SSet.yonedaEquiv.symm (SSet.stdSimplex.const 0 (0 : Fin 1) _)
    rw [localShuffleChain_zero_left _ q hn f0, SSet.ι_chainComplexMap_f_assoc,
      iotaChainComplex_awProj]
    congr 1
    · congr 2
      change M.map _ (g₁.app _ _) = _
      rw [← NatTrans.naturality_apply]
      congr 1
      exact SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
    · congr 1
      have hsub : SimplexCategory.subinterval 0 q (by omega : 0 + q ≤ q) = 𝟙 _ := by
        ext i
        simp [SimplexCategory.subinterval]
      rw [hsub, op_id, N.map_id]
      rfl
  | succ p ih =>
    intro M q n hn g₁ g₂ α hdeg
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    let F := CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst (Δ[p + 1] : SSet.{u}) (Δ[q] : SSet.{u}) ≫ g₁) g₂
    let α' : ((Δ[p] : SSet.{u}).chainComplex (ModuleCat.of R R)).X p ⟶ T :=
      Cofan.IsColimit.desc
        (SSet.isColimitChainComplexXCofan (Δ[p] : SSet.{u}) (ModuleCat.of R R) p)
        fun w ↦
          M.ιChainComplex (g₁.app _ (SSet.stdSimplex.cone ((SSet.stdSimplex.δ 0).app _ w))) ≫ α
    have hα' : ∀ (w : (Δ[p] : SSet.{u}) _⦋p⦌),
        (Δ[p] : SSet.{u}).ιChainComplex (R := ModuleCat.of R R) w ≫ α' =
          M.ιChainComplex (g₁.app _ (SSet.stdSimplex.cone ((SSet.stdSimplex.δ 0).app _ w))) ≫ α :=
      fun w ↦ Cofan.IsColimit.fac _ _ w
    have hdeg' : ∀ (Δ' : SimplexCategory) (θ : ⦋p⦌ ⟶ Δ'), ¬Mono θ →
        ∀ (σ : (Δ[p] : SSet.{u}).obj (op Δ')),
          (Δ[p] : SSet.{u}).ιChainComplex (R := ModuleCat.of R R)
            ((Δ[p] : SSet.{u}).map θ.op σ) ≫ α' = 0 := by
      intro Δ' θ hθ σ
      rw [hα', cone_δ_zero_map_eq θ σ, NatTrans.naturality_apply]
      exact hdeg _ (coneSimplexHom θ) (not_mono_coneSimplexHom hθ) _
    let g₂' : (Δ[p] : SSet.{u}) ⊗ Δ[q] ⟶ N :=
      (SSet.stdSimplex.δ 0 ▷ (Δ[q] : SSet.{u})) ≫ g₂
    have hhStep :
        localHStep (ModuleCat.of R R ⊗ ModuleCat.of R R) p q m ≫
          (SSet.chainComplexMap F (ModuleCat.of R R ⊗ ModuleCat.of R R)).f (m + 1) ≫
          awProj M N (p + 1) q (m + 1) hn α =
        (SSet.chainComplexMap
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) ≫ 𝟙 _) g₂')
            (ModuleCat.of R R ⊗ ModuleCat.of R R)).f m ≫
          awProj (Δ[p] : SSet.{u}) N p q m (by omega) α' := by
      refine sset_chainComplex_X_hom_ext fun x ↦ ?_
      simp only [localHStep, Category.assoc]
      rw [SSet.ι_chainComplexMap_f_assoc, ιChainComplex_localProdConeChain_assoc,
        SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f_assoc, iotaChainComplex_awProj,
        iotaChainComplex_awProj, hα']
      congr 1
      · congr 2
        have hF1 : (F.app (op ⦋m + 1⦌) (localProdCone
              ((SSet.stdSimplex.δ 0 ▷ (Δ[q] : SSet.{u})).app (op ⦋m⦌) x))).1 =
            g₁.app (op ⦋m + 1⦌) (SSet.stdSimplex.cone ((SSet.stdSimplex.δ 0).app (op ⦋m⦌) x.1)) :=
          rfl
        have hL1 : ((CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) ≫ 𝟙 _) g₂').app
              (op ⦋m⦌) x).1 = x.1 := rfl
        rw [hF1, hL1, ← NatTrans.naturality_apply]
        congr 1
        have hsub : coneSimplexHom (SimplexCategory.subinterval 0 p (by omega : 0 + p ≤ m)) =
            SimplexCategory.subinterval 0 (p + 1) (by omega : 0 + (p + 1) ≤ m + 1) := by
          ext j
          cases j using Fin.cases with
          | zero => rfl
          | succ j => simp [coneSimplexHom, SimplexCategory.subinterval]
        rw [← hsub]
        exact (cone_δ_zero_map_eq (SimplexCategory.subinterval 0 p (by omega)) x.1).symm
      · congr 1
        have hF2 : (F.app (op ⦋m + 1⦌) (localProdCone
              ((SSet.stdSimplex.δ 0 ▷ (Δ[q] : SSet.{u})).app (op ⦋m⦌) x))).2 =
            g₂.app (op ⦋m + 1⦌) (localProdCone
              ((SSet.stdSimplex.δ 0 ▷ (Δ[q] : SSet.{u})).app (op ⦋m⦌) x)) := rfl
        have hL2 : ((CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) ≫ 𝟙 _) g₂').app
              (op ⦋m⦌) x).2 = g₂'.app (op ⦋m⦌) x := rfl
        rw [hF2, hL2, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
        change g₂.app _ _ = g₂.app _ _
        congr 1
        have hsub : SimplexCategory.subinterval (p + 1) q (by omega : (p + 1) + q ≤ m + 1) =
            SimplexCategory.subinterval p q (by omega : p + q ≤ m) ≫ SimplexCategory.δ 0 := by
          ext j
          have hj : (j : ℕ) ≤ q := Nat.lt_succ_iff.mp j.isLt
          change (j : ℕ) + (p + 1) = ((Fin.succAbove (0 : Fin (m + 2))
            ⟨(j : ℕ) + p, by omega⟩ : Fin (m + 2)) : ℕ)
          simp [Fin.succAbove]
          omega
        rw [hsub, op_comp, Functor.map_comp, types_comp_apply]
        change ((Δ[p + 1] : SSet.{u}) ⊗ Δ[q]).map
            (SimplexCategory.subinterval p q (by omega)).op
            (((Δ[p + 1] : SSet.{u}) ⊗ Δ[q]).δ 0
              (localProdCone ((SSet.stdSimplex.δ 0 ▷ (Δ[q] : SSet.{u})).app (op ⦋m⦌) x))) = _
        rw [δ_zero_localProdCone, ← NatTrans.naturality_apply]
        rfl
    have hres := ih (M := (Δ[p] : SSet.{u})) q m (by omega) (𝟙 (Δ[p] : SSet.{u})) g₂' α' hdeg'
    have hres' :
        localShuffleChain (ModuleCat.of R R ⊗ ModuleCat.of R R) p q m (by omega) ≫
          localHStep (ModuleCat.of R R ⊗ ModuleCat.of R R) p q m ≫
          (SSet.chainComplexMap F (ModuleCat.of R R ⊗ ModuleCat.of R R)).f (m + 1) ≫
          awProj M N (p + 1) q (m + 1) hn α =
        (M.ιChainComplex (R := ModuleCat.of R R) (g₁.app _ (SSet.yonedaEquiv (𝟙 _))) ≫ α) ⊗ₘ
          N.ιChainComplex (R := ModuleCat.of R R) (g₂.app _
            (prodSimplex (SSet.stdSimplex.const (p + 1) (Fin.last (p + 1)) _)
              (SSet.yonedaEquiv (𝟙 _)))) := by
      rw [hhStep, hres, hα']
      congr 1
      congr 3
      exact SSet.stdSimplex.cone_δ_zero_yonedaEquiv_id p
    cases q with
    | zero =>
      rw [localShuffleChain, Category.assoc]
      exact hres'
    | succ q =>
      rw [localShuffleChain, Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
        Category.assoc]
      have hvStep :
          localShuffleChain (ModuleCat.of R R ⊗ ModuleCat.of R R) (p + 1) q m (by omega) ≫
            localVStep (ModuleCat.of R R ⊗ ModuleCat.of R R) (p + 1) q m ≫
            (SSet.chainComplexMap F (ModuleCat.of R R ⊗ ModuleCat.of R R)).f (m + 1) ≫
            awProj M N (p + 1) (q + 1) (m + 1) hn α = 0 := by
        refine localShuffleChain_succ_comp_eq_zero_of_apply_zero p q m (by omega) _ fun x hx ↦ ?_
        simp only [localVStep, Category.assoc]
        rw [SSet.ι_chainComplexMap_f_assoc, ιChainComplex_localProdConeChain_assoc,
          SSet.ι_chainComplexMap_f_assoc, iotaChainComplex_awProj]
        have hF1 : (F.app (op ⦋m + 1⦌) (localProdCone
              (((Δ[p + 1] : SSet.{u}) ◁ SSet.stdSimplex.δ 0).app (op ⦋m⦌) x))).1 =
            g₁.app (op ⦋m + 1⦌) (SSet.stdSimplex.cone x.1) := rfl
        have hkill : M.ιChainComplex (R := ModuleCat.of R R)
            (M.map (SimplexCategory.subinterval 0 (p + 1) (by omega)).op
              (g₁.app (op ⦋m + 1⦌) (SSet.stdSimplex.cone x.1))) ≫ α = 0 := by
          rw [← NatTrans.naturality_apply]
          have hdeg_cone := subinterval_cone_eq_map_σ_zero (by omega : p + 1 + q = m) x.1 hx
          rw [hdeg_cone, NatTrans.naturality_apply]
          exact hdeg _ (SimplexCategory.σ (0 : Fin (p + 1))) (not_mono_σ_zero p) _
        rw [hF1, hkill, MonoidalPreadditive.zero_tensor]
      rw [hvStep, smul_zero, add_zero]
      exact hres'

/-- **Evaluation of `localShuffle` followed by `(φ ∘ fst, τ)_*` and `awProj`** on a pair of
simplices `(x, y)` of `K × L`. -/
theorem iotaChainComplex_localShuffle_lift_awProj
    {K L M N : SSet.{u}} {T : ModuleCat.{u} R}
    (p q n : ℕ) (hn : p + q = n) (φ : K ⟶ M) (τ : K ⊗ L ⟶ N)
    (α : (M.chainComplex (ModuleCat.of R R)).X p ⟶ T)
    (hdeg : ∀ (Δ' : SimplexCategory) (θ : ⦋p⦌ ⟶ Δ'), ¬Mono θ →
      ∀ (σ : M.obj (op Δ')),
        M.ιChainComplex (R := ModuleCat.of R R) (M.map θ.op σ) ≫ α = 0)
    (x : K _⦋p⦌) (y : L _⦋q⦌) :
    (K.ιChainComplex (R := ModuleCat.of R R) x ⊗ₘ L.ιChainComplex (R := ModuleCat.of R R) y) ≫
      ιTensorObj _ _ p q n hn ≫
      (localShuffle K L (ModuleCat.of R R) (ModuleCat.of R R)).f n ≫
      (SSet.chainComplexMap
        (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst K L ≫ φ) τ)
        (ModuleCat.of R R ⊗ ModuleCat.of R R)).f n ≫
      awProj M N p q n hn α =
    (M.ιChainComplex (R := ModuleCat.of R R) (φ.app _ x) ≫ α) ⊗ₘ
      N.ιChainComplex (R := ModuleCat.of R R)
        (τ.app _ (prodSimplex (K.map (SimplexCategory.const ⦋q⦌ ⦋p⦌ (Fin.last p)).op x) y)) := by
  rw [ιChainComplex_tensorHom_ιChainComplex_localShuffle_f_assoc,
    SSet.chainComplexMap_f_comp_assoc]
  have hcomp :
      (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y) ≫
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst K L ≫ φ) τ =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) ≫
          (SSet.yonedaEquiv.symm x ≫ φ))
        ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y) ≫ τ) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  rw [hcomp, localShuffleChain_comp_lift_awProj p q n hn _ _ α hdeg]
  have hyon_x : (SSet.yonedaEquiv.symm x).app (op ⦋p⦌) (SSet.yonedaEquiv (𝟙 _)) = x := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x) = x
    exact SSet.yonedaEquiv.apply_symm_apply x
  have hyon_y : (SSet.yonedaEquiv.symm y).app (op ⦋q⦌) (SSet.yonedaEquiv (𝟙 _)) = y := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm y) = y
    exact SSet.yonedaEquiv.apply_symm_apply y
  congr 1
  · congr 2
    change φ.app _ ((SSet.yonedaEquiv.symm x).app _ (SSet.yonedaEquiv (𝟙 _))) = φ.app _ x
    rw [hyon_x]
  · congr 1
    change τ.app _ ((SSet.yonedaEquiv.symm x).app _ (SSet.stdSimplex.const p (Fin.last p) _),
      (SSet.yonedaEquiv.symm y).app _ (SSet.yonedaEquiv (𝟙 _))) = _
    congr 1
    refine Prod.ext ?_ ?_
    · have hconst : SSet.stdSimplex.const p (Fin.last p) (op ⦋q⦌) =
          (Δ[p] : SSet.{u}).map (SimplexCategory.const ⦋q⦌ ⦋p⦌ (Fin.last p)).op
            (SSet.yonedaEquiv (𝟙 _)) :=
        SSet.stdSimplex.ext _ _ fun _ ↦ rfl
      rw [hconst, NatTrans.naturality_apply, hyon_x]
    · rw [hyon_y]

end ShuffleEval

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
