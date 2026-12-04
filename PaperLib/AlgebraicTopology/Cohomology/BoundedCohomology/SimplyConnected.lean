/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.DiscreteMean
public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.EilenbergSubcomplex
public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.HigherHomotopy
public import TauCeti.AlgebraicTopology.Homotopy.SingularSet

/-!
# Vanishing of Bounded Cohomology for Simply Connected Spaces

This module proves Gromov's vanishing theorem for the real bounded cohomology of simply connected
spaces: for every simply connected topological space `Y` and every degree `n ≥ 1`,
`H_b^n(Y; ℝ) = 0`.

Following Ivanov's Whitehead-tower proof via discrete amenable averaging, the proof proceeds in
four stages (building on `DiscreteMean`, `EilenbergSubcomplex`, and `HigherHomotopy`):

1. **Simplicial thickening (`XExt`, `extRetract`)**: adjoining integer vertex labels
   `Fin (n + 1) → ℤ` to a simplicial set `X` yields `XExt X` with projection `fstExt : XExt X ⟶ X`
   and bounded cochain retraction `extRetract : C_b^•(XExt X; ℝ) ⟶ C_b^•(X; ℝ)` that annihilates
   cochains vanishing on injective vertex tuples.
2. **Whitehead fiber (`whiteheadFiber`)**: for an `(m + 1)`-reduced Kan complex `X` (unique
   `j`-simplices for `j < m + 2`), pulling back the normalized Eilenberg–MacLane path fibration
   `emCoboundary (HigherPi m X x₀) (m + 1)` along the `k`-invariant `kInvariant` yields an
   `(m + 2)`-connected Kan complex `E` with `π_{m+1}(E) = 0` and `π_{m+2}(E) = 0`.
3. **Injectivity on bounded cohomology**: the discrete abelian group of normalized `m`-cochains on
   `XExt X` acts on `XExt E` over `XExt X`, transitively on fibers over injective tuples. Averaging
   a bounded primitive over this abelian group and applying `extRetract` shows that
   `whiteheadProj^* : H_b^{r+1}(X; ℝ) ⟶ H_b^{r+1}(E; ℝ)` is injective.
4. **Downward Whitehead induction**: alternating `whiteheadFiber` with `eilenbergSubcomplex`
   reduces a simply connected Kan complex in degree `n ≥ 1` to an `n`-reduced Kan complex, whose
   `H_b^n` vanishes by `isZero_boundedCohomology_of_subsingleton_le`.

## Main declarations

* `PaperLib.BoundedCohomology.isZero_boundedCohomology_of_simplyConnected`: vanishing of
  `H_b^n(X; ℝ)` for `n ≥ 1` for every simply connected Kan complex `X`.
* `PaperLib.BoundedCohomology.isZero_boundedSingularCohomology_of_simplyConnectedSpace`: vanishing
  of `H_b^n(Y; ℝ)` for `n ≥ 1` for every simply connected topological space `Y`.

## References

* M. Gromov, *Volume and bounded cohomology*, Inst. Hautes Études Sci. Publ. Math. 56 (1982),
  5–99, §3.1.
* N. V. Ivanov, *Foundations of the theory of bounded cohomology*, J. Soviet Math. 37 (1987),
  1090–1115 (Zap. Nauchn. Sem. LOMI 143 (1985), 69–109).
* R. Frigerio, *Bounded cohomology of discrete groups*, Math. Surveys Monogr. 227, Amer. Math.
  Soc., Providence, RI, 2017, §5.9 and Theorem 5.10.
-/

public noncomputable section

open CategoryTheory Opposite Simplicial SSet.modelCategoryQuillen

namespace PaperLib.BoundedCohomology

/-! ### Part 1: Simplicial Thickening `XExt` and Bounded Cochain Retraction -/

section SimplicialThickening

/-- Thickening of a simplicial set `X` by adjoining integer vertex labels `Fin (n + 1) → ℤ`. -/
private def XExt (X : SSet.{0}) : SSet.{0} where
  obj n := X.obj n × (Fin (n.unop.len + 1) → ℤ)
  map f := TypeCat.ofHom fun p ↦ (X.map f p.1, fun i ↦ p.2 (f.unop.toOrderHom i))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro p
    ext
    · exact ConcreteCategory.congr_hom (X.map_id _) p.1
    · rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    ext
    · exact ConcreteCategory.congr_hom (X.map_comp _ _) p.1
    · rfl

private def fstExt (X : SSet.{0}) : XExt X ⟶ X where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

private def mapExt {X Y : SSet.{0}} (f : X ⟶ Y) : XExt X ⟶ XExt Y where
  app n := TypeCat.ofHom fun p ↦ (f.app n p.1, p.2)
  naturality _ _ u := by
    apply ConcreteCategory.hom_ext
    intro p
    change (f.app _ (X.map u p.1), fun i ↦ p.2 (u.unop.toOrderHom i)) =
      (Y.map u (f.app _ p.1), fun i ↦ p.2 (u.unop.toOrderHom i))
    exact Prod.ext (NatTrans.naturality_apply f u p.1) rfl

private lemma mapExt_comp_fstExt {X Y : SSet.{0}} (f : X ⟶ Y) :
    mapExt f ≫ fstExt Y = fstExt X ≫ f := by
  ext n p
  rfl

private def extRetractLinear (X : SSet.{0}) (n : ℕ) :
    (PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ).X n →ₗ[ℝ]
      (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).X n where
  toFun φ :=
    ⟨PaperLib.SSet.mkCochain X ℝ fun σ ↦
      iterMean (n + 1) (fun w ↦
        PaperLib.SSet.cochainEval (XExt X) ((σ, w) : (XExt X) _⦋n⦌) φ.1),
     (PaperLib.SSet.mem_boundedCochainSubmodule X ℝ ℝ).2 <|
       (PaperLib.SSet.isBoundedCochain_iff X n _).2 <| by
       obtain ⟨C, hC, hφ⟩ :=
         (PaperLib.SSet.isBoundedCochain_iff (XExt X) n φ.1).1
           ((PaperLib.SSet.mem_boundedCochainSubmodule (XExt X) ℝ ℝ).1 φ.2)
       refine ⟨C, hC, fun σ ↦ ?_⟩
       rw [PaperLib.SSet.cochainEval_mkCochain, Real.norm_eq_abs]
       exact abs_iterMean_le (n + 1) fun w ↦ by
         simpa [Real.norm_eq_abs] using hφ ((σ, w) : (XExt X) _⦋n⦌)⟩
  map_add' φ ψ := by
    apply Subtype.ext
    refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
    change PaperLib.SSet.cochainEval X σ (PaperLib.SSet.mkCochain X ℝ _) =
      PaperLib.SSet.cochainEval X σ
        (PaperLib.SSet.mkCochain X ℝ _ + PaperLib.SSet.mkCochain X ℝ _)
    rw [PaperLib.SSet.cochainEval_add, PaperLib.SSet.cochainEval_mkCochain,
      PaperLib.SSet.cochainEval_mkCochain, PaperLib.SSet.cochainEval_mkCochain]
    obtain ⟨C₁, _, h₁⟩ :=
      (PaperLib.SSet.isBoundedCochain_iff (XExt X) n φ.1).1
        ((PaperLib.SSet.mem_boundedCochainSubmodule (XExt X) ℝ ℝ).1 φ.2)
    obtain ⟨C₂, _, h₂⟩ :=
      (PaperLib.SSet.isBoundedCochain_iff (XExt X) n ψ.1).1
        ((PaperLib.SSet.mem_boundedCochainSubmodule (XExt X) ℝ ℝ).1 ψ.2)
    have hpt : (fun w ↦ PaperLib.SSet.cochainEval (XExt X) ((σ, w) : (XExt X) _⦋n⦌) (φ + ψ).1) =
        fun w ↦ PaperLib.SSet.cochainEval (XExt X) ((σ, w) : (XExt X) _⦋n⦌) φ.1 +
          PaperLib.SSet.cochainEval (XExt X) ((σ, w) : (XExt X) _⦋n⦌) ψ.1 := by
      funext w
      exact PaperLib.SSet.cochainEval_add (XExt X) ((σ, w) : (XExt X) _⦋n⦌) φ.1 ψ.1
    rw [hpt]
    exact iterMean_add (n + 1)
      ⟨C₁, fun w ↦ by simpa [Real.norm_eq_abs] using h₁ ((σ, w) : (XExt X) _⦋n⦌)⟩
      ⟨C₂, fun w ↦ by simpa [Real.norm_eq_abs] using h₂ ((σ, w) : (XExt X) _⦋n⦌)⟩
  map_smul' c φ := by
    apply Subtype.ext
    refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
    change PaperLib.SSet.cochainEval X σ (PaperLib.SSet.mkCochain X ℝ _) =
      PaperLib.SSet.cochainEval X σ (c • PaperLib.SSet.mkCochain X ℝ _)
    rw [PaperLib.SSet.cochainEval_smul, PaperLib.SSet.cochainEval_mkCochain,
      PaperLib.SSet.cochainEval_mkCochain, smul_eq_mul]
    obtain ⟨C, _, hφ⟩ :=
      (PaperLib.SSet.isBoundedCochain_iff (XExt X) n φ.1).1
        ((PaperLib.SSet.mem_boundedCochainSubmodule (XExt X) ℝ ℝ).1 φ.2)
    have hpt : (fun w : Fin (n + 1) → ℤ ↦
        PaperLib.SSet.cochainEval (XExt X) ((σ, w) : (XExt X) _⦋n⦌) (c • φ).1) =
        fun w ↦ c * PaperLib.SSet.cochainEval (XExt X) ((σ, w) : (XExt X) _⦋n⦌) φ.1 := by
      funext w
      let σw : (XExt X) _⦋n⦌ := (σ, w)
      change PaperLib.SSet.cochainEval (XExt X) σw (c • φ.1) =
        c * PaperLib.SSet.cochainEval (XExt X) σw φ.1
      rw [PaperLib.SSet.cochainEval_smul, smul_eq_mul]
    rw [hpt]
    exact iterMean_mul_const (n + 1) c
      ⟨C, fun w ↦ by simpa [Real.norm_eq_abs] using hφ ((σ, w) : (XExt X) _⦋n⦌)⟩

private def extRetract (X : SSet.{0}) :
    PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ ⟶
      PaperLib.SSet.boundedCochainComplex X ℝ ℝ where
  f n := ModuleCat.ofHom (extRetractLinear X n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := by simpa [ComplexShape.up_Rel] using hij
    ext φ
    apply Subtype.ext
    refine PaperLib.SSet.cochain_ext fun τ ↦ ?_
    change PaperLib.SSet.cochainEval X τ
        ((PaperLib.SSet.cochainComplex X ℝ ℝ).d i (i + 1) (extRetractLinear X i φ).1) =
      PaperLib.SSet.cochainEval X τ (PaperLib.SSet.mkCochain X ℝ _)
    rw [PaperLib.SSet.cochainEval_d X (n := i), PaperLib.SSet.cochainEval_mkCochain]
    obtain ⟨C, _, hφ⟩ :=
      (PaperLib.SSet.isBoundedCochain_iff (XExt X) i φ.1).1
        ((PaperLib.SSet.mem_boundedCochainSubmodule (XExt X) ℝ ℝ).1 φ.2)
    have hpt : (fun w : Fin (i + 2) → ℤ ↦
        PaperLib.SSet.cochainEval (XExt X) ((τ, w) : (XExt X) _⦋i + 1⦌)
          ((PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ).d i (i + 1) φ).1) =
        fun w ↦ ∑ k : Fin (i + 2), (-1 : ℝ) ^ (k : ℕ) *
          PaperLib.SSet.cochainEval (XExt X)
            ((X.δ k τ, fun t ↦ w (k.succAbove t)) : (XExt X) _⦋i⦌) φ.1 := by
      funext w
      let τw : (XExt X) _⦋i + 1⦌ := (τ, w)
      change PaperLib.SSet.cochainEval (XExt X) τw
        ((PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ).d i (i + 1) φ).1 = _
      rw [PaperLib.SSet.boundedCochainComplex_d_val,
        PaperLib.SSet.cochainEval_d (XExt X) (n := i)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hδ : (XExt X).δ k τw = ((X.δ k τ, fun t ↦ w (k.succAbove t)) : (XExt X) _⦋i⦌) := rfl
      rw [hδ, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hrhs : iterMean (i + 2) (fun w ↦ PaperLib.SSet.cochainEval (XExt X)
          ((τ, w) : (XExt X) _⦋i + 1⦌)
          ((PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ).d i (i + 1) φ).1) =
        ∑ k : Fin (i + 2), (-1 : ℤ) ^ (k : ℕ) •
          PaperLib.SSet.cochainEval X (X.δ k τ) (extRetractLinear X i φ).1 := by
      rw [hpt, iterMean_sum (i + 2) Finset.univ _ fun k _ ↦
        isBoundedFun_mul_const _ ⟨C, fun w ↦ by simpa [Real.norm_eq_abs] using hφ _⟩]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change iterMean (i + 2) _ =
        (-1 : ℤ) ^ (k : ℕ) • PaperLib.SSet.cochainEval X (X.δ k τ) (PaperLib.SSet.mkCochain X ℝ _)
      rw [PaperLib.SSet.cochainEval_mkCochain, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one]
      let g : (Fin (i + 1) → ℤ) → ℝ := fun w ↦
        PaperLib.SSet.cochainEval (XExt X) ((X.δ k τ, w) : (XExt X) _⦋i⦌) φ.1
      have hg_bd : IsBoundedFun g :=
        ⟨C, fun w ↦ by simpa [g, Real.norm_eq_abs] using hφ ((X.δ k τ, w) : (XExt X) _⦋i⦌)⟩
      change iterMean (i + 2) (fun w ↦ (-1 : ℝ) ^ (k : ℕ) * g (fun t ↦ w (k.succAbove t))) =
        (-1 : ℝ) ^ (k : ℕ) * iterMean (i + 1) g
      rw [iterMean_mul_const (i + 2) _ (isBoundedFun_comp hg_bd _),
        iterMean_comp_succAbove i k hg_bd]
    exact hrhs.symm

private lemma boundedCochainMap_fstExt_comp_extRetract (X : SSet.{0}) :
    PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X) ≫ extRetract X =
      𝟙 (PaperLib.SSet.boundedCochainComplex X ℝ ℝ) := by
  ext n φ
  apply Subtype.ext
  refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
  change PaperLib.SSet.cochainEval X σ (PaperLib.SSet.mkCochain X ℝ _) =
    PaperLib.SSet.cochainEval X σ φ.1
  rw [PaperLib.SSet.cochainEval_mkCochain]
  have hpt : (fun w : Fin (n + 1) → ℤ ↦
      PaperLib.SSet.cochainEval (XExt X) ((σ, w) : (XExt X) _⦋n⦌)
        ((PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X)).f n φ).1) =
      fun _ ↦ PaperLib.SSet.cochainEval X σ φ.1 := by
    funext w
    let σw : (XExt X) _⦋n⦌ := (σ, w)
    change PaperLib.SSet.cochainEval (XExt X) σw
      ((PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X)).f n φ).1 = _
    rw [PaperLib.SSet.boundedCochainMap_f_val, PaperLib.SSet.cochainEval_cochainComplexMap]
    rfl
  change iterMean (n + 1) (fun w ↦ PaperLib.SSet.cochainEval (XExt X) ((σ, w) : (XExt X) _⦋n⦌)
      ((PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X)).f n φ).1) =
    PaperLib.SSet.cochainEval X σ φ.1
  rw [hpt, iterMean_const]

private lemma extRetract_eq_zero_of_injective (X : SSet.{0}) (n : ℕ)
    (φ : (PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ).X n)
    (hφ : ∀ (σ : X _⦋n⦌) (w : Fin (n + 1) → ℤ),
      Function.Injective w →
        PaperLib.SSet.cochainEval (XExt X) ((σ, w) : (XExt X) _⦋n⦌) φ.1 = 0) :
    (extRetract X).f n φ = 0 := by
  apply Subtype.ext
  refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
  change PaperLib.SSet.cochainEval X σ (PaperLib.SSet.mkCochain X ℝ _) =
    PaperLib.SSet.cochainEval X σ (0 : (PaperLib.SSet.cochainComplex X ℝ ℝ).X n)
  rw [PaperLib.SSet.cochainEval_mkCochain, PaperLib.SSet.cochainEval_zero]
  obtain ⟨C, _, hbd⟩ :=
    (PaperLib.SSet.isBoundedCochain_iff (XExt X) n φ.1).1
      ((PaperLib.SSet.mem_boundedCochainSubmodule (XExt X) ℝ ℝ).1 φ.2)
  exact iterMean_eq_zero_of_injective (n + 1)
    ⟨C, fun w ↦ by simpa [Real.norm_eq_abs] using hbd ((σ, w) : (XExt X) _⦋n⦌)⟩
    (fun w hw ↦ hφ σ w hw)

end SimplicialThickening

/-! ### Part 2: Whitehead Fiber of an `(m + 1)`-Reduced Kan Complex -/

section WhiteheadFiber

private lemma injective_hom_eq_id {k : ℕ} (u : (⦋k⦌ : SimplexCategory) ⟶ ⦋k⦌)
    (hu : Function.Injective u.toOrderHom) : u = 𝟙 ⦋k⦌ := by
  apply SimplexCategory.Hom.ext
  refine OrderHom.ext _ _ (funext fun t ↦ ?_)
  have hstrict : StrictMono u.toOrderHom := u.toOrderHom.monotone.strictMono_of_injective hu
  have hge : ∀ s : Fin (k + 1), s.val ≤ (u.toOrderHom s).val := fun s ↦ by
    induction s using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ s' ih =>
      have hlt : (u.toOrderHom s'.castSucc).val < (u.toOrderHom s'.succ).val :=
        hstrict (Fin.castSucc_lt_succ (i := s'))
      have hs1 : s'.castSucc.val = s'.val := rfl
      have hs2 : s'.succ.val = s'.val + 1 := rfl
      omega
  have hle : ∀ s : Fin (k + 1), (u.toOrderHom s).val ≤ s.val := fun s ↦ by
    induction s using Fin.reverseInduction with
    | last =>
      have h1 : (u.toOrderHom (Fin.last k)).val < k + 1 := (u.toOrderHom (Fin.last k)).isLt
      have h2 : (Fin.last k).val = k := rfl
      omega
    | cast s' ih =>
      have hlt : (u.toOrderHom s'.castSucc).val < (u.toOrderHom s'.succ).val :=
        hstrict (Fin.castSucc_lt_succ (i := s'))
      have hs1 : s'.castSucc.val = s'.val := rfl
      have hs2 : s'.succ.val = s'.val + 1 := rfl
      omega
  exact Fin.ext (le_antisymm (hle t) (hge t))

private lemma injective_hom_eq_δ {k : ℕ} (u : (⦋k⦌ : SimplexCategory) ⟶ ⦋k + 1⦌)
    (hu : Function.Injective u.toOrderHom) :
    ∃ i : Fin (k + 2), u = SimplexCategory.δ i := by
  have hstrict : StrictMono u.toOrderHom := u.toOrderHom.monotone.strictMono_of_injective hu
  have hge : ∀ s : Fin (k + 1), s.val ≤ (u.toOrderHom s).val := fun s ↦ by
    induction s using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ s' ih =>
      have hlt : (u.toOrderHom s'.castSucc).val < (u.toOrderHom s'.succ).val :=
        hstrict (Fin.castSucc_lt_succ (i := s'))
      have hs1 : s'.castSucc.val = s'.val := rfl
      have hs2 : s'.succ.val = s'.val + 1 := rfl
      omega
  have hle : ∀ s : Fin (k + 1), (u.toOrderHom s).val ≤ s.val + 1 := fun s ↦ by
    induction s using Fin.reverseInduction with
    | last =>
      have h1 : (u.toOrderHom (Fin.last k)).val < k + 2 := (u.toOrderHom (Fin.last k)).isLt
      have h2 : (Fin.last k).val = k := rfl
      omega
    | cast s' ih =>
      have hlt : (u.toOrderHom s'.castSucc).val < (u.toOrderHom s'.succ).val :=
        hstrict (Fin.castSucc_lt_succ (i := s'))
      have hs1 : s'.castSucc.val = s'.val := rfl
      have hs2 : s'.succ.val = s'.val + 1 := rfl
      omega
  have hstep : ∀ {a b : Fin (k + 1)}, a ≤ b → a.val < (u.toOrderHom a).val →
      b.val < (u.toOrderHom b).val := by
    intro a b hab ha
    induction b using Fin.induction with
    | zero =>
      have : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero hab)
      rwa [← this]
    | succ b' ih =>
      rcases lt_or_eq_of_le hab with hlt | rfl
      · have hle' : a ≤ b'.castSucc := by
          change a.val ≤ b'.val
          have : a.val < b'.val + 1 := hlt
          omega
        have hb' := ih hle'
        have hst : (u.toOrderHom b'.castSucc).val < (u.toOrderHom b'.succ).val :=
          hstrict (Fin.castSucc_lt_succ (i := b'))
        have hs1 : b'.castSucc.val = b'.val := rfl
        have hs2 : b'.succ.val = b'.val + 1 := rfl
        omega
      · exact ha
  classical
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun s ↦ s.val < (u.toOrderHom s).val
  by_cases hS : S.Nonempty
  · let s₀ : Fin (k + 1) := S.min' hS
    have hs₀_mem : s₀ ∈ S := Finset.min'_mem S hS
    have hs₀_lt : s₀.val < (u.toOrderHom s₀).val := (Finset.mem_filter.1 hs₀_mem).2
    refine ⟨s₀.castSucc, ?_⟩
    apply SimplexCategory.Hom.ext
    refine OrderHom.ext _ _ (funext fun t ↦ ?_)
    change u.toOrderHom t = s₀.castSucc.succAbove t
    by_cases ht : t.castSucc < s₀.castSucc
    · rw [Fin.succAbove_of_castSucc_lt _ _ ht]
      have hnot : t ∉ S := fun htS ↦
        not_le_of_gt (show t < s₀ from ht) (Finset.min'_le S t htS)
      have hle_t : (u.toOrderHom t).val ≤ t.val := by
        have : ¬ (t.val < (u.toOrderHom t).val) := fun h ↦
          hnot (Finset.mem_filter.2 ⟨Finset.mem_univ t, h⟩)
        omega
      exact Fin.ext (le_antisymm hle_t (hge t))
    · have hle_st : s₀.castSucc ≤ t.castSucc := not_lt.1 ht
      rw [Fin.succAbove_of_le_castSucc _ _ hle_st]
      have hgt_t : t.val < (u.toOrderHom t).val := hstep hle_st hs₀_lt
      have hle_t := hle t
      exact Fin.ext (by change (u.toOrderHom t).val = t.val + 1; omega)
  · refine ⟨Fin.last (k + 1), ?_⟩
    apply SimplexCategory.Hom.ext
    refine OrderHom.ext _ _ (funext fun t ↦ ?_)
    change u.toOrderHom t = (Fin.last (k + 1)).succAbove t
    rw [Fin.succAbove_last]
    have hnot : ¬ (t.val < (u.toOrderHom t).val) := fun h ↦
      hS ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, h⟩⟩
    exact Fin.ext (by have := hge t; change (u.toOrderHom t).val = t.val; omega)

private lemma map_yonedaEquiv {X : SSet.{0}} {k n : ℕ} (u : (⦋k⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (f : Δ[n] ⟶ X) :
    X.map u.op (SSet.yonedaEquiv f) = SSet.yonedaEquiv (SSet.stdSimplex.map u ≫ f) :=
  SSet.yonedaEquiv_naturality u f

private lemma δ_yonedaEquiv {X : SSet.{0}} {n : ℕ} (i : Fin (n + 2)) (f : Δ[n + 1] ⟶ X) :
    X.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) :=
  map_yonedaEquiv (SimplexCategory.δ i) f

private def ptOfSimplex {X : SSet.{0}} (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) (τ : X _⦋m + 2⦌) : X.PtSimplex (m + 2) x₀ where
  map := SSet.yonedaEquiv.symm τ
  comm := by
    ext i : 1
    simp only [SSet.boundary.ι_ι_assoc, SSet.comp_const, SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    let _ : Subsingleton (X _⦋m + 1⦌) := hsub (m + 1) (by omega)
    exact Subsingleton.elim _ _

private lemma ptOfSimplex_const {X : SSet.{0}} (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) :
    ptOfSimplex x₀ m hsub (SSet.yonedaEquiv (SSet.const x₀ : Δ[m + 2] ⟶ X)) = .const := by
  ext : 1
  exact SSet.yonedaEquiv.symm_apply_apply _

private lemma ptOfSimplex_map_of_not_injective {X : SSet.{0}} (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) {n : ℕ} (σ : X _⦋n⦌)
    (u : (⦋m + 2⦌ : SimplexCategory) ⟶ ⦋n⦌) (hu : ¬ Function.Injective u.toOrderHom) :
    ptOfSimplex x₀ m hsub (X.map u.op σ) = .const := by
  have hadj : ∃ j : Fin (m + 2), u.toOrderHom j.castSucc = u.toOrderHom j.succ := by
    by_contra h
    push Not at h
    have hlt : ∀ j : Fin (m + 2), u.toOrderHom j.castSucc < u.toOrderHom j.succ := fun j ↦
      lt_of_le_of_ne (u.toOrderHom.monotone (Fin.castSucc_le_succ j)) (h j)
    have hstrict : StrictMono u.toOrderHom := by
      intro a b hab
      induction b using Fin.induction with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b' ih =>
        have hle : a.val ≤ b'.val := Nat.lt_succ_iff.1 hab
        rcases hle.eq_or_lt with h1 | h1
        · rw [show a = b'.castSucc from Fin.ext h1]; exact hlt b'
        · exact lt_trans (ih h1) (hlt b')
    exact hu hstrict.injective
  obtain ⟨j, hj⟩ := hadj
  let u' : (⦋m + 1⦌ : SimplexCategory) ⟶ ⦋n⦌ := SimplexCategory.δ j.castSucc ≫ u
  have hfac : SimplexCategory.σ j ≫ u' = u := by
    apply SimplexCategory.Hom.ext
    refine OrderHom.ext _ _ (funext fun t ↦ ?_)
    change u.toOrderHom (j.castSucc.succAbove (j.predAbove t)) = u.toOrderHom t
    by_cases ht : t ≤ j.castSucc
    · have ht_ne : t ≠ Fin.last (m + 2) :=
        ne_of_lt (lt_of_le_of_lt ht (Fin.castSucc_lt_last j))
      rw [Fin.predAbove_of_le_castSucc j t ht]
      rcases lt_or_eq_of_le ht with hlt | heq
      · have hlt' : (t.castPred ht_ne).castSucc < j.castSucc := by simpa using hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
        simp
      · subst heq
        have hle' : j.castSucc ≤ (j.castSucc.castPred ht_ne).castSucc := by simp
        rw [Fin.succAbove_of_le_castSucc _ _ hle']
        simp [hj]
    · have hgt : j.castSucc < t := lt_of_not_ge ht
      have ht_ne : t ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hgt)
      rw [Fin.predAbove_of_castSucc_lt j t hgt]
      have hle' : j.castSucc ≤ (t.pred ht_ne).castSucc := by
        change j.val ≤ t.val - 1
        have : j.val < t.val := hgt
        omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle', Fin.succ_pred]
  have hmap : X.map u.op σ = X.map (SimplexCategory.σ j).op (X.map u'.op σ) := by
    rw [← hfac, op_comp, X.map_comp]
    rfl
  let _ : Subsingleton (X _⦋m + 1⦌) := hsub (m + 1) (by omega)
  have hconst1 : X.map u'.op σ = SSet.yonedaEquiv (SSet.const x₀ : Δ[m + 1] ⟶ X) :=
    Subsingleton.elim _ _
  have hconst2 : X.map u.op σ = SSet.yonedaEquiv (SSet.const x₀ : Δ[m + 2] ⟶ X) := by
    rw [hmap, hconst1, map_yonedaEquiv, SSet.comp_const]
  rw [hconst2]
  exact ptOfSimplex_const x₀ m hsub

private def kInvariant {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) :
    X ⟶ emSpace (HigherPi m X x₀) (m + 1) where
  app n := TypeCat.ofHom fun σ ↦
    ⟨fun u ↦ HigherPi.mk (SSet.KanComplex.π.mk (ptOfSimplex x₀ m hsub (X.map u.op σ))),
      ⟨fun u hu ↦ by
         cases n with | op n =>
         induction n using SimplexCategory.rec with | _ k
         change HigherPi.mk (SSet.KanComplex.π.mk (ptOfSimplex x₀ m hsub (X.map u.op σ))) = 0
         rw [ptOfSimplex_map_of_not_injective x₀ m hsub σ u hu, higherPi_mk_const],
       fun v ↦ by
         cases n with | op n =>
         induction n using SimplexCategory.rec with | _ k
         let w : (Δ[m + 3] : SSet.{0}) ⟶ X := SSet.yonedaEquiv.symm (X.map v.op σ)
         let p : Fin (m + 4) → X.PtSimplex (m + 2) x₀ :=
           fun i ↦ ptOfSimplex x₀ m hsub (X.map (SimplexCategory.δ i ≫ v).op σ)
         have hface : ∀ i : Fin (m + 4), SSet.stdSimplex.δ i ≫ w = (p i).map := fun i ↦ by
           apply SSet.yonedaEquiv.injective
           rw [← δ_yonedaEquiv]
           change X.δ i (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (X.map v.op σ))) =
             SSet.yonedaEquiv (SSet.yonedaEquiv.symm (X.map (SimplexCategory.δ i ≫ v).op σ))
           rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, op_comp, X.map_comp]
           rfl
         exact alternatingFaceSum_pi_eq_zero w p hface⟩⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    funext u
    change HigherPi.mk (SSet.KanComplex.π.mk
        (ptOfSimplex x₀ m hsub (X.map u.op (X.map f σ)))) =
      HigherPi.mk (SSet.KanComplex.π.mk
        (ptOfSimplex x₀ m hsub (X.map (u ≫ f.unop).op σ)))
    have hcomp : X.map (u ≫ f.unop).op σ = X.map u.op (X.map f σ) := by
      rw [op_comp, X.map_comp]; rfl
    rw [hcomp]

private def whiteheadFiber {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) : SSet.{0} where
  obj n :=
    { p : X.obj n × (pathEM (HigherPi m X x₀) (m + 1)).obj n //
      (kInvariant x₀ m hsub).app n p.1 =
        (emCoboundary (HigherPi m X x₀) (m + 1)).app n p.2 }
  map f := TypeCat.ofHom fun p ↦
    ⟨(X.map f p.1.1, (pathEM (HigherPi m X x₀) (m + 1)).map f p.1.2), by
      have h1 := NatTrans.naturality_apply (kInvariant x₀ m hsub) f p.1.1
      have h2 := NatTrans.naturality_apply (emCoboundary (HigherPi m X x₀) (m + 1)) f p.1.2
      exact h1.trans ((congrArg ((emSpace (HigherPi m X x₀) (m + 1)).map f) p.2).trans h2.symm)⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact Prod.ext (ConcreteCategory.congr_hom (X.map_id _) p.1.1)
      (ConcreteCategory.congr_hom ((pathEM (HigherPi m X x₀) (m + 1)).map_id _) p.1.2)
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact Prod.ext (ConcreteCategory.congr_hom (X.map_comp _ _) p.1.1)
      (ConcreteCategory.congr_hom ((pathEM (HigherPi m X x₀) (m + 1)).map_comp _ _) p.1.2)

private def whiteheadProj {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) : whiteheadFiber x₀ m hsub ⟶ X where
  app _ := TypeCat.ofHom fun p ↦ p.1.1
  naturality _ _ _ := rfl

private def whiteheadPathProj {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) :
    whiteheadFiber x₀ m hsub ⟶ pathEM (HigherPi m X x₀) (m + 1) where
  app _ := TypeCat.ofHom fun p ↦ p.1.2
  naturality _ _ _ := rfl

private def whiteheadPt {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) : (whiteheadFiber x₀ m hsub) _⦋0⦌ :=
  ⟨(x₀, 0), by
    apply Subtype.ext
    funext u
    have hnot : ¬ Function.Injective u.toOrderHom := by
      intro hinj
      have hcard := Fintype.card_le_of_injective u.toOrderHom hinj
      simp at hcard
    rw [((kInvariant x₀ m hsub).app (op ⦋0⦌) x₀).2.1 u hnot,
      ((emCoboundary (HigherPi m X x₀) (m + 1)).app (op ⦋0⦌) 0).2.1 u hnot]⟩

private instance kanComplex_whiteheadFiber {S : SSet.{0}} [SSet.KanComplex S] (x₀ : S _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (S _⦋j⦌)) : SSet.KanComplex (whiteheadFiber x₀ m hsub) := by
  change HomotopicalAlgebra.IsFibrant (whiteheadFiber x₀ m hsub)
  rw [HomotopicalAlgebra.isFibrant_iff]
  refine ⟨?_⟩
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨k, ⟨i⟩⟩ := hf
  refine ⟨fun {σ₀ _} _ ↦ ?_⟩
  let σX : (Λ[k + 1, i] : SSet.{0}) ⟶ S := σ₀ ≫ whiteheadProj x₀ m hsub
  obtain ⟨τX, hτX⟩ := SSet.KanComplex.hornFilling σX
  let σP : (Λ[k + 1, i] : SSet.{0}) ⟶ pathEM (HigherPi m S x₀) (m + 1) :=
    σ₀ ≫ whiteheadPathProj x₀ m hsub
  have hsq : CommSq σP Λ[k + 1, i].ι (emCoboundary (HigherPi m S x₀) (m + 1))
      (τX ≫ kInvariant x₀ m hsub) := by
    constructor
    rw [← Category.assoc, ← hτX]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro y
    exact (σ₀.app n y).2.symm
  have _ : hsq.HasLift := inferInstance
  let τP : Δ[k + 1] ⟶ pathEM (HigherPi m S x₀) (m + 1) := hsq.lift
  have hτP_left : Λ[k + 1, i].ι ≫ τP = σP := hsq.fac_left
  have hτP_right : τP ≫ emCoboundary (HigherPi m S x₀) (m + 1) =
      τX ≫ kInvariant x₀ m hsub := hsq.fac_right
  let τ : Δ[k + 1] ⟶ whiteheadFiber x₀ m hsub := {
    app := fun n ↦ TypeCat.ofHom fun y ↦
      ⟨(τX.app n y, τP.app n y),
        (ConcreteCategory.congr_hom (congrArg (fun f : Δ[k + 1] ⟶ _ ↦ f.app n) hτP_right) y).symm⟩
    naturality := fun _ _ f ↦ by
      apply ConcreteCategory.hom_ext
      intro y
      apply Subtype.ext
      apply Prod.ext
      · exact NatTrans.naturality_apply τX f y
      · exact NatTrans.naturality_apply τP f y }
  have hτ_left : Λ[k + 1, i].ι ≫ τ = σ₀ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom
        (congrArg (fun f : (Λ[k + 1, i] : SSet.{0}) ⟶ _ ↦ f.app n) hτX.symm) y
    · exact ConcreteCategory.congr_hom
        (congrArg (fun f : (Λ[k + 1, i] : SSet.{0}) ⟶ _ ↦ f.app n) hτP_left) y
  exact ⟨⟨⟨τ, hτ_left, Limits.terminal.hom_ext _ _⟩⟩⟩

private lemma subsingleton_pathEM_of_lt (A : Type*) [AddCommGroup A] {k j : ℕ} (hj : j < k) :
    Subsingleton ((pathEM A k) _⦋j⦌) := by
  refine ⟨fun α β ↦ Subtype.ext (funext fun u ↦ ?_)⟩
  have hnot : ¬ Function.Injective u.toOrderHom := by
    intro hinj
    have hcard := Fintype.card_le_of_injective u.toOrderHom hinj
    simp at hcard
    omega
  rw [α.2 u hnot, β.2 u hnot]

private lemma subsingleton_whiteheadFiber_of_lt {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌)
    (m : ℕ) (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) {j : ℕ} (hj : j < m + 1) :
    Subsingleton ((whiteheadFiber x₀ m hsub) _⦋j⦌) := by
  let _ : Subsingleton (X _⦋j⦌) := hsub j (by omega)
  let _ : Subsingleton ((pathEM (HigherPi m X x₀) (m + 1)) _⦋j⦌) :=
    subsingleton_pathEM_of_lt _ hj
  exact ⟨fun a b ↦ Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩

private lemma const_whiteheadPt_val {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) (n : ℕ) :
    (SSet.yonedaEquiv (SSet.const (whiteheadPt x₀ m hsub) :
        Δ[n] ⟶ whiteheadFiber x₀ m hsub)).1 =
      (SSet.yonedaEquiv (SSet.const x₀ : Δ[n] ⟶ X), 0) := by
  ext : 1
  · have h := congrArg SSet.yonedaEquiv
      (SSet.const_comp (whiteheadPt x₀ m hsub) (whiteheadProj x₀ m hsub) (X := Δ[n]))
    simpa [SSet.yonedaEquiv_comp, whiteheadProj, whiteheadPt] using h
  · apply Subtype.ext
    funext u
    have h := congrArg SSet.yonedaEquiv
      (SSet.const_comp (whiteheadPt x₀ m hsub) (whiteheadPathProj x₀ m hsub) (X := Δ[n]))
    have h' : (SSet.yonedaEquiv (SSet.const (whiteheadPt x₀ m hsub) :
          Δ[n] ⟶ whiteheadFiber x₀ m hsub)).1.2 =
        SSet.yonedaEquiv (SSet.const (0 : (pathEM (HigherPi m X x₀) (m + 1)) _⦋0⦌) :
          Δ[n] ⟶ pathEM (HigherPi m X x₀) (m + 1)) := by
      simpa [SSet.yonedaEquiv_comp, whiteheadPathProj, whiteheadPt] using h
    rw [h']
    rfl

private lemma subsingleton_pi_succ_whiteheadFiber {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌)
    (m : ℕ) (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) :
    Subsingleton (SSet.KanComplex.π (m + 1) (whiteheadFiber x₀ m hsub)
      (whiteheadPt x₀ m hsub)) := by
  let E := whiteheadFiber x₀ m hsub
  let e₀ := whiteheadPt x₀ m hsub
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ c : SSet.KanComplex.π (m + 1) E e₀, c = SSet.KanComplex.π.mk .const by
    rw [h0 a, h0 b]
  intro c
  induction c with | mk p
  rw [SSet.KanComplex.π.mk_eq_mk_iff]
  let p_s : E _⦋m + 1⦌ := SSet.yonedaEquiv p.map
  let a_val : HigherPi m X x₀ := p_s.1.2.1 (𝟙 ⦋m + 1⦌)
  obtain ⟨q, hq⟩ : ∃ q : X.PtSimplex (m + 2) x₀, HigherPi.mk (SSet.KanComplex.π.mk q) = a_val := by
    cases a_val with | mk a' =>
    induction a' with | mk q
    exact ⟨q, rfl⟩
  let σ : X _⦋m + 2⦌ := SSet.yonedaEquiv q.map
  classical
  let α : (pathEM (HigherPi m X x₀) (m + 1)) _⦋m + 2⦌ :=
    ⟨fun u ↦ if u = SimplexCategory.δ 0 then a_val else 0, fun u hu ↦ by
      dsimp only
      rw [ite_eq_right_iff]
      rintro rfl
      change ¬ Function.Injective (0 : Fin (m + 3)).succAbove at hu
      exact (hu Fin.succAbove_right_injective).elim⟩
  have hcompat : (kInvariant x₀ m hsub).app (op ⦋m + 2⦌) σ =
      (emCoboundary (HigherPi m X x₀) (m + 1)).app (op ⦋m + 2⦌) α := by
    apply Subtype.ext
    funext u
    by_cases hu : Function.Injective u.toOrderHom
    · have hid := injective_hom_eq_id u hu
      subst hid
      rw [emCoboundary_app_apply]
      change HigherPi.mk (SSet.KanComplex.π.mk (ptOfSimplex x₀ m hsub (X.map (𝟙 _) σ))) =
        ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • α.1 (SimplexCategory.δ i ≫ 𝟙 _)
      rw [Fin.sum_univ_succ]
      have h0_term : (-1 : ℤ) ^ (0 : ℕ) • α.1 (SimplexCategory.δ (0 : Fin (m + 3)) ≫ 𝟙 _) =
          a_val := by
        simp [α]
      have hrest : ∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i.succ : Fin (m + 3)) : ℕ) •
          α.1 (SimplexCategory.δ i.succ ≫ 𝟙 _) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : SimplexCategory.δ i.succ ≠ SimplexCategory.δ (0 : Fin (m + 3)) := by
          intro heq
          have h0_val := congrArg (fun f : (⦋m + 1⦌ : SimplexCategory) ⟶ ⦋m + 2⦌ ↦
            f.toOrderHom 0) heq
          change i.succ.succAbove 0 = (0 : Fin (m + 3)).succAbove 0 at h0_val
          rw [Fin.succAbove_zero, Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i)] at h0_val
          exact absurd (congrArg Fin.val h0_val) (by simp)
        simp [α, hne]
      rw [Fin.val_zero, h0_term, hrest, add_zero]
      have hpt_eq : ptOfSimplex x₀ m hsub (X.map (𝟙 _) σ) = q := by
        ext : 1
        simp [ptOfSimplex, σ]
      rw [hpt_eq, hq]
    · rw [((kInvariant x₀ m hsub).app (op ⦋m + 2⦌) σ).2.1 u hu,
        ((emCoboundary (HigherPi m X x₀) (m + 1)).app (op ⦋m + 2⦌) α).2.1 u hu]
  let τ : E _⦋m + 2⦌ := ⟨(σ, α), hcompat⟩
  refine ⟨{
    map := SSet.yonedaEquiv.symm τ
    δ_castSucc_map := by
      apply SSet.yonedaEquiv.injective
      change E.δ 0 τ = p_s
      apply Subtype.ext
      ext : 1
      · let _ : Subsingleton (X _⦋m + 1⦌) := hsub (m + 1) (by omega)
        exact Subsingleton.elim _ _
      · apply Subtype.ext
        funext u
        by_cases hu : Function.Injective u.toOrderHom
        · have hid := injective_hom_eq_id u hu
          subst hid
          change α.1 (𝟙 _ ≫ SimplexCategory.δ 0) = p_s.1.2.1 (𝟙 _)
          simp [α, a_val]
        · rw [(E.δ 0 τ).1.2.2 u hu, p_s.1.2.2 u hu]
    δ_succ_map := by
      apply SSet.yonedaEquiv.injective
      change E.δ 1 τ = SSet.yonedaEquiv (SSet.const e₀ : Δ[m + 1] ⟶ E)
      apply Subtype.ext
      rw [const_whiteheadPt_val]
      ext : 1
      · let _ : Subsingleton (X _⦋m + 1⦌) := hsub (m + 1) (by omega)
        exact Subsingleton.elim _ _
      · apply Subtype.ext
        funext u
        by_cases hu : Function.Injective u.toOrderHom
        · have hid := injective_hom_eq_id u hu
          subst hid
          change α.1 (𝟙 _ ≫ SimplexCategory.δ (1 : Fin (m + 3))) = 0
          rw [Category.id_comp]
          have hne : SimplexCategory.δ (1 : Fin (m + 3)) ≠ SimplexCategory.δ 0 := by
            intro heq
            have h0_val := congrArg (fun f : (⦋m + 1⦌ : SimplexCategory) ⟶ ⦋m + 2⦌ ↦
              f.toOrderHom 0) heq
            change (1 : Fin (m + 3)).succAbove 0 = (0 : Fin (m + 3)).succAbove 0 at h0_val
            have h01 : (0 : Fin (m + 2)).castSucc < (1 : Fin (m + 3)) := Fin.zero_lt_one
            rw [Fin.succAbove_zero, Fin.succAbove_of_castSucc_lt _ _ h01] at h0_val
            exact absurd (congrArg Fin.val h0_val) (by simp)
          simp [α, hne]
        · rw [(E.δ 1 τ).1.2.2 u hu]; rfl
    δ_map_of_lt := fun j hj ↦ absurd hj (Fin.not_lt_zero _)
    δ_map_of_gt := fun j hj ↦ by
      apply SSet.yonedaEquiv.injective
      change E.δ j τ = SSet.yonedaEquiv (SSet.const e₀ : Δ[m + 1] ⟶ E)
      apply Subtype.ext
      rw [const_whiteheadPt_val]
      ext : 1
      · let _ : Subsingleton (X _⦋m + 1⦌) := hsub (m + 1) (by omega)
        exact Subsingleton.elim _ _
      · apply Subtype.ext
        funext u
        by_cases hu : Function.Injective u.toOrderHom
        · have hid := injective_hom_eq_id u hu
          subst hid
          change α.1 (𝟙 _ ≫ SimplexCategory.δ j) = 0
          rw [Category.id_comp]
          have hne : SimplexCategory.δ j ≠ SimplexCategory.δ 0 := by
            intro heq
            have hj0 : (0 : Fin (m + 2)).castSucc < j := lt_of_le_of_lt (Fin.zero_le _) hj
            have h0_val := congrArg (fun f : (⦋m + 1⦌ : SimplexCategory) ⟶ ⦋m + 2⦌ ↦
              f.toOrderHom 0) heq
            change j.succAbove 0 = (0 : Fin (m + 3)).succAbove 0 at h0_val
            rw [Fin.succAbove_zero, Fin.succAbove_of_castSucc_lt _ _ hj0] at h0_val
            exact absurd (congrArg Fin.val h0_val) (by simp)
          simp [α, hne]
        · rw [(E.δ j τ).1.2.2 u hu]; rfl }⟩

private lemma subsingleton_pi_succ_succ_whiteheadFiber {X : SSet.{0}} [SSet.KanComplex X]
    (x₀ : X _⦋0⦌) (m : ℕ) (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) :
    Subsingleton (SSet.KanComplex.π (m + 2) (whiteheadFiber x₀ m hsub)
      (whiteheadPt x₀ m hsub)) := by
  let E := whiteheadFiber x₀ m hsub
  let e₀ := whiteheadPt x₀ m hsub
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ c : SSet.KanComplex.π (m + 2) E e₀, c = SSet.KanComplex.π.mk .const by
    rw [h0 a, h0 b]
  intro c
  induction c with | mk p
  rw [SSet.KanComplex.π.mk_eq_mk_iff]
  let p_s : E _⦋m + 2⦌ := SSet.yonedaEquiv p.map
  let σ : X _⦋m + 2⦌ := p_s.1.1
  let α : (pathEM (HigherPi m X x₀) (m + 1)) _⦋m + 2⦌ := p_s.1.2
  have hα_zero : α = 0 := by
    apply Subtype.ext
    funext u
    by_cases hu : Function.Injective u.toOrderHom
    · obtain ⟨i, rfl⟩ := injective_hom_eq_δ u hu
      have hface : E.δ i p_s = SSet.yonedaEquiv (SSet.const e₀ : Δ[m + 1] ⟶ E) := by
        rw [δ_yonedaEquiv]
        exact congrArg SSet.yonedaEquiv (p.δ_map i)
      have hval := congrArg (fun z : E _⦋m + 1⦌ ↦ z.1.2.1 (𝟙 ⦋m + 1⦌)) hface
      have hconst := congrArg
        (fun z : X _⦋m + 1⦌ × (pathEM (HigherPi m X x₀) (m + 1)) _⦋m + 1⦌ ↦ z.2.1 (𝟙 ⦋m + 1⦌))
        (const_whiteheadPt_val x₀ m hsub (m + 1))
      have hval' : α.1 (𝟙 ⦋m + 1⦌ ≫ SimplexCategory.δ i) =
          (0 : (pathEM (HigherPi m X x₀) (m + 1)) _⦋m + 2⦌).1 (SimplexCategory.δ i) :=
        hval.trans hconst
      simpa [Category.id_comp] using hval'
    · exact α.2 u hu
  have hk_zero : HigherPi.mk (SSet.KanComplex.π.mk (ptOfSimplex x₀ m hsub σ)) = 0 := by
    have h2 := congrArg (fun β : (emSpace (HigherPi m X x₀) (m + 1)) _⦋m + 2⦌ ↦ β.1 (𝟙 ⦋m + 2⦌))
      p_s.2
    change ((kInvariant x₀ m hsub).app (op ⦋m + 2⦌) σ).1 (𝟙 ⦋m + 2⦌) =
      ((emCoboundary (HigherPi m X x₀) (m + 1)).app (op ⦋m + 2⦌) α).1 (𝟙 ⦋m + 2⦌) at h2
    rw [hα_zero, emCoboundary_app_apply] at h2
    have h1 : X.map (𝟙 ⦋m + 2⦌).op σ = σ := by simp
    change HigherPi.mk (SSet.KanComplex.π.mk (ptOfSimplex x₀ m hsub (X.map (𝟙 ⦋m + 2⦌).op σ))) =
      ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (0 : HigherPi m X x₀) at h2
    simpa [h1] using h2
  have hpi_eq : SSet.KanComplex.π.mk (ptOfSimplex x₀ m hsub σ) =
      SSet.KanComplex.π.mk (.const : X.PtSimplex (m + 2) x₀) := by
    have := congrArg HigherPi.toPi hk_zero
    simpa [← higherPi_mk_const] using this
  obtain ⟨rel⟩ := SSet.KanComplex.π.mk_eq_mk_iff.1 hpi_eq
  let τX : X _⦋m + 3⦌ := SSet.yonedaEquiv rel.map
  have hk_τX : (kInvariant x₀ m hsub).app (op ⦋m + 3⦌) τX =
      (emCoboundary (HigherPi m X x₀) (m + 1)).app (op ⦋m + 3⦌) 0 := by
    apply Subtype.ext
    funext u
    rw [emCoboundary_app_apply]
    change HigherPi.mk (SSet.KanComplex.π.mk (ptOfSimplex x₀ m hsub (X.map u.op τX))) =
      ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (0 : HigherPi m X x₀)
    simp only [smul_zero, Finset.sum_const_zero]
    by_cases hu : Function.Injective u.toOrderHom
    · obtain ⟨i, rfl⟩ := injective_hom_eq_δ u hu
      have hface_i : X.map (SimplexCategory.δ i).op τX =
          SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ rel.map) :=
        δ_yonedaEquiv i rel.map
      rw [hface_i]
      by_cases hi0 : i = 0
      · subst hi0
        have h0 := rel.δ_castSucc_map
        rw [Fin.castSucc_zero] at h0
        rw [h0]
        change HigherPi.mk (SSet.KanComplex.π.mk (ptOfSimplex x₀ m hsub
          (SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ)))) = 0
        rw [Equiv.apply_symm_apply]
        exact hk_zero
      · by_cases hi1 : i = 1
        · subst hi1
          have h1 := rel.δ_succ_map
          rw [Fin.succ_zero_eq_one] at h1
          rw [h1]
          change HigherPi.mk (SSet.KanComplex.π.mk (ptOfSimplex x₀ m hsub
            (SSet.yonedaEquiv (SSet.const x₀ : Δ[m + 2] ⟶ X)))) = 0
          rw [ptOfSimplex_const, higherPi_mk_const]
        · have hgt : (0 : Fin (m + 3)).succ < i := by
            rw [Fin.succ_zero_eq_one]
            have hne0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            have hne1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
            change 1 < i.val
            omega
          rw [rel.δ_map_of_gt i hgt, ptOfSimplex_const, higherPi_mk_const]
    · rw [ptOfSimplex_map_of_not_injective x₀ m hsub τX u hu, higherPi_mk_const]
  let τE : E _⦋m + 3⦌ := ⟨(τX, 0), hk_τX⟩
  refine ⟨{
    map := SSet.yonedaEquiv.symm τE
    δ_castSucc_map := by
      apply SSet.yonedaEquiv.injective
      change E.δ 0 τE = p_s
      apply Subtype.ext
      ext : 1
      · have h0 := congrArg SSet.yonedaEquiv rel.δ_castSucc_map
        rw [Fin.castSucc_zero] at h0
        change X.δ 0 τX = σ
        rw [δ_yonedaEquiv 0 rel.map, h0]
        exact Equiv.apply_symm_apply _ σ
      · exact hα_zero.symm
    δ_succ_map := by
      apply SSet.yonedaEquiv.injective
      change E.δ 1 τE = SSet.yonedaEquiv (SSet.const e₀ : Δ[m + 2] ⟶ E)
      apply Subtype.ext
      rw [const_whiteheadPt_val]
      ext : 1
      · have h1 := congrArg SSet.yonedaEquiv rel.δ_succ_map
        rw [Fin.succ_zero_eq_one] at h1
        change X.δ 1 τX = SSet.yonedaEquiv (SSet.const x₀ : Δ[m + 2] ⟶ X)
        rw [δ_yonedaEquiv 1 rel.map, h1]
        rfl
      · rfl
    δ_map_of_lt := fun j hj ↦ absurd hj (Fin.not_lt_zero _)
    δ_map_of_gt := fun j hj ↦ by
      apply SSet.yonedaEquiv.injective
      change E.δ j τE = SSet.yonedaEquiv (SSet.const e₀ : Δ[m + 2] ⟶ E)
      apply Subtype.ext
      rw [const_whiteheadPt_val]
      ext : 1
      · have hgt := congrArg SSet.yonedaEquiv (rel.δ_map_of_gt j hj)
        change X.δ j τX = SSet.yonedaEquiv (SSet.const x₀ : Δ[m + 2] ⟶ X)
        rw [δ_yonedaEquiv j rel.map, hgt]
      · rfl }⟩

/-! ### Part 3: Injectivity of `whiteheadProj^*` on `H_b^{r+1}(-; ℝ)` -/

private def fiberActionSubgroup {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ) :
    AddSubgroup ((XExt X) _⦋m⦌ → HigherPi m X x₀) where
  carrier := { g | ∀ (σ : X _⦋m⦌) (w : Fin (m + 1) → ℤ),
    ¬ Function.Injective w → g (σ, w) = 0 }
  add_mem' {a b} ha hb σ w hw := by
    change a (σ, w) + b (σ, w) = 0
    rw [ha σ w hw, hb σ w hw, add_zero]
  zero_mem' _ _ _ := rfl
  neg_mem' {a} ha σ w hw := by
    change -(a (σ, w)) = 0
    rw [ha σ w hw, neg_zero]

private abbrev FiberGroup {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ) : Type :=
  fiberActionSubgroup x₀ m

private def pullCochain {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (g : FiberGroup x₀ m) (n : SimplexCategoryᵒᵖ) (p : (XExt X).obj n) :
    (pathEM (HigherPi m X x₀) m).obj n :=
  ⟨fun u ↦ g.1 ((XExt X).map u.op p), fun u hu ↦ by
    apply g.2
    intro hinj
    apply hu
    intro a b hab
    exact hinj (congrArg p.2 hab)⟩

private def actFiber {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) (g : FiberGroup x₀ m) :
    XExt (whiteheadFiber x₀ m hsub) ⟶ XExt (whiteheadFiber x₀ m hsub) where
  app n := TypeCat.ofHom fun q ↦
    let β := (emCoboundary (HigherPi m X x₀) m).app n (pullCochain x₀ m g n (q.1.1.1, q.2))
    let β_path : (pathEM (HigherPi m X x₀) (m + 1)).obj n := ⟨β.1, β.2.1⟩
    (⟨(q.1.1.1, q.1.1.2 + β_path), by
      have hzero : (emCoboundary (HigherPi m X x₀) (m + 1)).app n β_path = 0 := by
        apply Subtype.ext
        funext v
        rw [emCoboundary_app_apply]
        exact β.2.2 v
      have hadd : (emCoboundary (HigherPi m X x₀) (m + 1)).app n (q.1.1.2 + β_path) =
          (emCoboundary (HigherPi m X x₀) (m + 1)).app n q.1.1.2 +
          (emCoboundary (HigherPi m X x₀) (m + 1)).app n β_path := by
        apply Subtype.ext
        funext u
        rw [emCoboundary_app_apply]
        change ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (q.1.1.2.1 _ + β_path.1 _) =
          ((emCoboundary (HigherPi m X x₀) (m + 1)).app n q.1.1.2).1 u +
          ((emCoboundary (HigherPi m X x₀) (m + 1)).app n β_path).1 u
        rw [emCoboundary_app_apply, emCoboundary_app_apply]
        simp_rw [smul_add, Finset.sum_add_distrib]
      rw [hadd, hzero, add_zero]
      exact q.1.2⟩, q.2)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro q
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        funext u
        change q.1.1.2.1 (u ≫ f.unop) +
          ((emCoboundary (HigherPi m X x₀) m).app _
            (pullCochain x₀ m g _ ((XExt X).map f (q.1.1.1, q.2)))).1 u =
          q.1.1.2.1 (u ≫ f.unop) +
          ((emCoboundary (HigherPi m X x₀) m).app _
            (pullCochain x₀ m g _ (q.1.1.1, q.2))).1 (u ≫ f.unop)
        rw [emCoboundary_app_apply, emCoboundary_app_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let p : (XExt X).obj _ := (q.1.1.1, q.2)
        have hcomp : (XExt X).map (SimplexCategory.δ i ≫ u).op ((XExt X).map f p) =
            (XExt X).map (SimplexCategory.δ i ≫ u ≫ f.unop).op p :=
          (ConcreteCategory.congr_hom
            ((XExt X).map_comp f (SimplexCategory.δ i ≫ u).op).symm p).trans
            (by rw [← Quiver.Hom.op_unop f, ← op_comp, ← Category.assoc]; rfl)
        change (-1 : ℤ) ^ (i : ℕ) •
            g.1 ((XExt X).map (SimplexCategory.δ i ≫ u).op ((XExt X).map f p)) =
          (-1 : ℤ) ^ (i : ℕ) •
            g.1 ((XExt X).map (SimplexCategory.δ i ≫ u ≫ f.unop).op p)
        rw [hcomp]
    · rfl

private lemma actFiber_add {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) (g₁ g₂ : FiberGroup x₀ m) :
    actFiber x₀ m hsub (g₁ + g₂) = actFiber x₀ m hsub g₂ ≫ actFiber x₀ m hsub g₁ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro q
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext u
      change q.1.1.2.1 u +
        ((emCoboundary (HigherPi m X x₀) m).app n
          (pullCochain x₀ m (g₁ + g₂) n (q.1.1.1, q.2))).1 u =
        (q.1.1.2.1 u +
          ((emCoboundary (HigherPi m X x₀) m).app n
            (pullCochain x₀ m g₂ n (q.1.1.1, q.2))).1 u) +
        ((emCoboundary (HigherPi m X x₀) m).app n
          (pullCochain x₀ m g₁ n (q.1.1.1, q.2))).1 u
      rw [emCoboundary_app_apply, emCoboundary_app_apply, emCoboundary_app_apply]
      change q.1.1.2.1 u +
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          (g₁.1 ((XExt X).map (SimplexCategory.δ i ≫ u).op (q.1.1.1, q.2)) +
           g₂.1 ((XExt X).map (SimplexCategory.δ i ≫ u).op (q.1.1.1, q.2))) =
        (q.1.1.2.1 u +
          ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
            g₂.1 ((XExt X).map (SimplexCategory.δ i ≫ u).op (q.1.1.1, q.2))) +
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          g₁.1 ((XExt X).map (SimplexCategory.δ i ≫ u).op (q.1.1.1, q.2))
      simp_rw [smul_add, Finset.sum_add_distrib]
      abel
  · rfl

private lemma actFiber_comp_mapExt {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) (g : FiberGroup x₀ m) :
    actFiber x₀ m hsub g ≫ mapExt (whiteheadProj x₀ m hsub) =
      mapExt (whiteheadProj x₀ m hsub) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro q
  rfl

private lemma actFiber_transitive {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) {k : ℕ}
    (q₁ q₂ : (XExt (whiteheadFiber x₀ m hsub)) _⦋k⦌)
    (hproj : (mapExt (whiteheadProj x₀ m hsub)).app (op ⦋k⦌) q₁ =
      (mapExt (whiteheadProj x₀ m hsub)).app (op ⦋k⦌) q₂)
    (hw : Function.Injective q₁.2) :
    ∃ g : FiberGroup x₀ m, (actFiber x₀ m hsub g).app (op ⦋k⦌) q₁ = q₂ := by
  change (q₁.1.1.1, q₁.2) = (q₂.1.1.1, q₂.2) at hproj
  have hσ : q₁.1.1.1 = q₂.1.1.1 :=
    congrArg (fun x : X _⦋k⦌ × (Fin (k + 1) → ℤ) ↦ x.1) hproj
  have hw_eq : q₁.2 = q₂.2 :=
    congrArg (fun x : X _⦋k⦌ × (Fin (k + 1) → ℤ) ↦ x.2) hproj
  let β : (emSpace (HigherPi m X x₀) m) _⦋k⦌ :=
    ⟨fun u ↦ q₂.1.1.2.1 u - q₁.1.1.2.1 u,
      ⟨fun u hu ↦ by dsimp only; rw [q₂.1.1.2.2 u hu, q₁.1.1.2.2 u hu, sub_self],
       fun v ↦ by
         have h1 := congrArg (fun c : (emSpace (HigherPi m X x₀) (m + 1)) _⦋k⦌ ↦ c.1 v)
           (q₂.1.2.symm.trans (hσ ▸ q₁.1.2))
         rw [emCoboundary_app_apply, emCoboundary_app_apply] at h1
         change ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) •
           (q₂.1.1.2.1 (SimplexCategory.δ i ≫ v) - q₁.1.1.2.1 (SimplexCategory.δ i ≫ v)) = 0
         simp_rw [smul_sub, Finset.sum_sub_distrib]
         exact sub_eq_zero.2 h1⟩⟩
  obtain ⟨γ, hγ⟩ := emCoboundary_surjective (HigherPi m X x₀) m k β
  classical
  let gFun : (XExt X) _⦋m⦌ → HigherPi m X x₀ := fun τ ↦
    if h : ∃ u : (⦋m⦌ : SimplexCategory) ⟶ ⦋k⦌,
        Function.Injective u.toOrderHom ∧ (XExt X).map u.op (q₁.1.1.1, q₁.2) = τ then
      γ.1 (Classical.choose h)
    else 0
  let g : FiberGroup x₀ m := ⟨gFun, fun σ' w' hnot ↦ by
    dsimp only [gFun]
    rw [dite_eq_right_iff]
    rintro ⟨u, hu, heq⟩
    exfalso
    apply hnot
    have h2 : (fun t ↦ q₁.2 (u.toOrderHom t)) = w' := congrArg Prod.snd heq
    rw [← h2]
    exact hw.comp hu⟩
  refine ⟨g, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · exact hσ
    · apply Subtype.ext
      funext u
      have hpull : pullCochain x₀ m g (op ⦋k⦌) (q₁.1.1.1, q₁.2) = γ := by
        apply Subtype.ext
        funext v
        by_cases hv : Function.Injective v.toOrderHom
        · have hex : ∃ u' : (⦋m⦌ : SimplexCategory) ⟶ ⦋k⦌,
              Function.Injective u'.toOrderHom ∧
              (XExt X).map u'.op (q₁.1.1.1, q₁.2) = (XExt X).map v.op (q₁.1.1.1, q₁.2) :=
            ⟨v, hv, rfl⟩
          change (if h : _ then γ.1 (Classical.choose h) else 0) = γ.1 v
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          have hspec := (Classical.choose_spec hex).2
          have hv_eq : Classical.choose hex = v := by
            apply SimplexCategory.Hom.ext
            refine OrderHom.ext _ _ (funext fun t ↦ ?_)
            exact hw (congrFun (congrArg Prod.snd hspec) t)
          rw [hv_eq]
        · rw [(pullCochain x₀ m g (op ⦋k⦌) (q₁.1.1.1, q₁.2)).2 v hv, γ.2 v hv]
      have hγu := congrArg (fun c : (emSpace (HigherPi m X x₀) m) _⦋k⦌ ↦ c.1 u) hγ
      change q₁.1.1.2.1 u +
        ((emCoboundary (HigherPi m X x₀) m).app (op ⦋k⦌)
          (pullCochain x₀ m g (op ⦋k⦌) (q₁.1.1.1, q₁.2))).1 u = q₂.1.1.2.1 u
      rw [hpull, hγu]
      change q₁.1.1.2.1 u + (q₂.1.1.2.1 u - q₁.1.1.2.1 u) = q₂.1.1.2.1 u
      abel
  · exact hw_eq

private lemma whiteheadProj_surjective {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) (k : ℕ) :
    Function.Surjective ((whiteheadProj x₀ m hsub).app (op ⦋k⦌)) := by
  intro σ
  obtain ⟨α, hα⟩ := emCoboundary_surjective (HigherPi m X x₀) (m + 1) k
    ((kInvariant x₀ m hsub).app (op ⦋k⦌) σ)
  exact ⟨⟨(σ, α), hα.symm⟩, rfl⟩

private lemma injective_boundedCohomologyMap_whiteheadProj {X : SSet.{0}} [SSet.KanComplex X]
    (x₀ : X _⦋0⦌) (m : ℕ) (hsub : ∀ j < m + 2, Subsingleton (X _⦋j⦌)) (r : ℕ) :
    Function.Injective
      (PaperLib.SSet.boundedCohomologyMap (k := ℝ) (V := ℝ) (whiteheadProj x₀ m hsub) (r + 1)) := by
  let E := whiteheadFiber x₀ m hsub
  let p := whiteheadProj x₀ m hsub
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro α hα
  change PaperLib.SSet.boundedCohomologyMap (k := ℝ) (V := ℝ) p (r + 1) α = 0 at hα
  obtain ⟨z, rfl⟩ :=
    (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).moduleCat_homologyπ_surjective (r + 1) α
  let φ : (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).X (r + 1) :=
    (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).iCycles (r + 1) z
  have hπ_zero : (PaperLib.SSet.boundedCochainComplex E ℝ ℝ).homologyπ (r + 1)
      (HomologicalComplex.cyclesMap (PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) p)
        (r + 1) z) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
    exact hα
  obtain ⟨η, hη_cyc⟩ := ((PaperLib.SSet.boundedCochainComplex E ℝ ℝ).moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ r) _).1 hπ_zero
  have hη : (PaperLib.SSet.boundedCochainComplex E ℝ ℝ).d r (r + 1) η =
      (PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) p).f (r + 1) φ := by
    have h1 := congrArg ((PaperLib.SSet.boundedCochainComplex E ℝ ℝ).iCycles (r + 1)) hη_cyc
    have h2 := ConcreteCategory.congr_hom
      ((PaperLib.SSet.boundedCochainComplex E ℝ ℝ).toCycles_i r (r + 1)) η
    have h3 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        (PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) p) (r + 1)) z
    exact h2.symm.trans (h1.trans h3)
  let η₀ : (PaperLib.SSet.boundedCochainComplex (XExt E) ℝ ℝ).X r :=
    (PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt E)).f r η
  have hdη₀ : (PaperLib.SSet.boundedCochainComplex (XExt E) ℝ ℝ).d r (r + 1) η₀ =
      (PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (mapExt p)).f (r + 1)
        ((PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X)).f (r + 1) φ) := by
    have hcomm := HomologicalComplex.Hom.comm_apply
      (PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt E)) r (r + 1) η
    change (PaperLib.SSet.boundedCochainComplex (XExt E) ℝ ℝ).d r (r + 1)
      ((PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt E)).f r η) = _
    rw [hcomm, hη]
    have hcomp1 := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (PaperLib.SSet.boundedCochainMap_comp (k := ℝ) (V := ℝ) (fstExt E) p) (r + 1)) φ
    have hcomp2 := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (PaperLib.SSet.boundedCochainMap_comp (k := ℝ) (V := ℝ) (mapExt p) (fstExt X)) (r + 1)) φ
    rw [← mapExt_comp_fstExt p] at hcomp1
    exact hcomp1.symm.trans hcomp2
  obtain ⟨C, hC, hη₀_bd⟩ :=
    (PaperLib.SSet.isBoundedCochain_iff (XExt E) r η₀.1).1
      ((PaperLib.SSet.mem_boundedCochainSubmodule (XExt E) ℝ ℝ).1 η₀.2)
  let η'Fun : (XExt E) _⦋r⦌ → ℝ := fun q ↦
    addMean (FiberGroup x₀ m) (fun g ↦
      PaperLib.SSet.cochainEval (XExt E) ((actFiber x₀ m hsub g).app (op ⦋r⦌) q) η₀.1)
  have hη'_bd : ∀ q, |η'Fun q| ≤ C := fun q ↦
    abs_addMean_le fun g ↦ by simpa [Real.norm_eq_abs] using hη₀_bd _
  let η' : (PaperLib.SSet.boundedCochainComplex (XExt E) ℝ ℝ).X r :=
    ⟨PaperLib.SSet.mkCochain (XExt E) ℝ η'Fun,
      (PaperLib.SSet.mem_boundedCochainSubmodule (XExt E) ℝ ℝ).2 <|
        (PaperLib.SSet.isBoundedCochain_iff (XExt E) r _).2 ⟨C, hC, fun q ↦ by
          rw [PaperLib.SSet.cochainEval_mkCochain, Real.norm_eq_abs]; exact hη'_bd q⟩⟩
  have hη'_inv : ∀ (g₀ : FiberGroup x₀ m) (q : (XExt E) _⦋r⦌),
      η'Fun ((actFiber x₀ m hsub g₀).app (op ⦋r⦌) q) = η'Fun q := by
    intro g₀ q
    have hpt : (fun g : FiberGroup x₀ m ↦
        PaperLib.SSet.cochainEval (XExt E) ((actFiber x₀ m hsub g).app (op ⦋r⦌)
          ((actFiber x₀ m hsub g₀).app (op ⦋r⦌) q)) η₀.1) =
        fun g ↦ PaperLib.SSet.cochainEval (XExt E)
          ((actFiber x₀ m hsub (g₀ + g)).app (op ⦋r⦌) q) η₀.1 := by
      funext g
      rw [add_comm g₀ g, actFiber_add]
      rfl
    change addMean (FiberGroup x₀ m) _ = addMean (FiberGroup x₀ m) _
    rw [hpt]
    let f : FiberGroup x₀ m → ℝ := fun g ↦
      PaperLib.SSet.cochainEval (XExt E) ((actFiber x₀ m hsub g).app (op ⦋r⦌) q) η₀.1
    exact addMean_translate g₀ (f := f) ⟨C, fun g ↦ by simpa [f, Real.norm_eq_abs] using hη₀_bd _⟩
  have hdη' : ∀ q : (XExt E) _⦋r + 1⦌,
      PaperLib.SSet.cochainEval (XExt E) q
        ((PaperLib.SSet.boundedCochainComplex (XExt E) ℝ ℝ).d r (r + 1) η').1 =
      PaperLib.SSet.cochainEval (XExt X) ((mapExt p).app (op ⦋r + 1⦌) q)
        ((PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X)).f (r + 1) φ).1 := by
    intro q
    rw [PaperLib.SSet.boundedCochainComplex_d_val,
      PaperLib.SSet.cochainEval_d (XExt E) (n := r)]
    have hterm : ∀ i : Fin (r + 2),
        ((-1 : ℤ) ^ (i : ℕ)) • PaperLib.SSet.cochainEval (XExt E) ((XExt E).δ i q) η'.1 =
        addMean (FiberGroup x₀ m) (fun g ↦
          (-1 : ℝ) ^ (i : ℕ) * PaperLib.SSet.cochainEval (XExt E)
            ((XExt E).δ i ((actFiber x₀ m hsub g).app (op ⦋r + 1⦌) q)) η₀.1) := by
      intro i
      rw [PaperLib.SSet.cochainEval_mkCochain, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one]
      have hnat : ∀ g : FiberGroup x₀ m,
          (XExt E).δ i ((actFiber x₀ m hsub g).app (op ⦋r + 1⦌) q) =
            (actFiber x₀ m hsub g).app (op ⦋r⦌) ((XExt E).δ i q) := fun g ↦
        (NatTrans.naturality_apply (actFiber x₀ m hsub g) (SimplexCategory.δ i).op q).symm
      simp_rw [hnat]
      exact (addMean_mul_const _ ⟨C, fun g ↦ by simpa [Real.norm_eq_abs] using hη₀_bd _⟩).symm
    simp_rw [hterm]
    rw [← addMean_sum Finset.univ _ fun i _ ↦
      isBoundedFun_mul_const _ ⟨C, fun g ↦ by simpa [Real.norm_eq_abs] using hη₀_bd _⟩]
    have hsum_eq : (fun g : FiberGroup x₀ m ↦
        ∑ i : Fin (r + 2), (-1 : ℝ) ^ (i : ℕ) *
          PaperLib.SSet.cochainEval (XExt E)
            ((XExt E).δ i ((actFiber x₀ m hsub g).app (op ⦋r + 1⦌) q)) η₀.1) =
        fun _ ↦ PaperLib.SSet.cochainEval (XExt X) ((mapExt p).app (op ⦋r + 1⦌) q)
          ((PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X)).f (r + 1) φ).1 := by
      funext g
      have h1 : ∑ i : Fin (r + 2), (-1 : ℝ) ^ (i : ℕ) *
            PaperLib.SSet.cochainEval (XExt E)
              ((XExt E).δ i ((actFiber x₀ m hsub g).app (op ⦋r + 1⦌) q)) η₀.1 =
          PaperLib.SSet.cochainEval (XExt E) ((actFiber x₀ m hsub g).app (op ⦋r + 1⦌) q)
            ((PaperLib.SSet.boundedCochainComplex (XExt E) ℝ ℝ).d r (r + 1) η₀).1 := by
        rw [PaperLib.SSet.boundedCochainComplex_d_val,
          PaperLib.SSet.cochainEval_d (XExt E) (n := r)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [h1, hdη₀, PaperLib.SSet.boundedCochainMap_f_val,
        PaperLib.SSet.cochainEval_cochainComplexMap]
      have hproj := ConcreteCategory.congr_hom
        (congrArg (fun f : XExt E ⟶ XExt X ↦ f.app (op ⦋r + 1⦌))
          (actFiber_comp_mapExt x₀ m hsub g)) q
      exact congrArg (fun x ↦ PaperLib.SSet.cochainEval (XExt X) x _) hproj
    rw [hsum_eq, addMean_const]
  let chooseLift : ∀ k : ℕ, (XExt X) _⦋k⦌ → (XExt E) _⦋k⦌ := fun k s ↦
    (Classical.choose (whiteheadProj_surjective x₀ m hsub k s.1), s.2)
  have hchooseLift : ∀ (k : ℕ) (s : (XExt X) _⦋k⦌),
      (mapExt p).app (op ⦋k⦌) (chooseLift k s) = s := fun k s ↦
    Prod.ext (Classical.choose_spec (whiteheadProj_surjective x₀ m hsub k s.1)) rfl
  let θ : (PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ).X r :=
    ⟨PaperLib.SSet.mkCochain (XExt X) ℝ (fun s ↦ η'Fun (chooseLift r s)),
      (PaperLib.SSet.mem_boundedCochainSubmodule (XExt X) ℝ ℝ).2 <|
        (PaperLib.SSet.isBoundedCochain_iff (XExt X) r _).2 ⟨C, hC, fun s ↦ by
          rw [PaperLib.SSet.cochainEval_mkCochain, Real.norm_eq_abs]; exact hη'_bd _⟩⟩
  have hdiff_zero : ∀ (σ : X _⦋r + 1⦌) (w : Fin (r + 2) → ℤ),
      Function.Injective w →
      PaperLib.SSet.cochainEval (XExt X) ((σ, w) : (XExt X) _⦋r + 1⦌)
        ((PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ).d r (r + 1) θ -
          (PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X)).f (r + 1) φ).1 = 0 := by
    intro σ w hw
    let σw : (XExt X) _⦋r + 1⦌ := (σ, w)
    change PaperLib.SSet.cochainEval (XExt X) σw
      (((PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ).d r (r + 1) θ).1 -
        ((PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X)).f (r + 1) φ).1) = 0
    rw [PaperLib.SSet.cochainEval_sub, sub_eq_zero]
    let q := chooseLift (r + 1) σw
    have hq_proj : (mapExt p).app (op ⦋r + 1⦌) q = σw := hchooseLift (r + 1) σw
    rw [← hq_proj, ← hdη' q]
    rw [PaperLib.SSet.boundedCochainComplex_d_val, PaperLib.SSet.cochainEval_d (XExt X) (n := r),
      PaperLib.SSet.boundedCochainComplex_d_val, PaperLib.SSet.cochainEval_d (XExt E) (n := r)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [PaperLib.SSet.cochainEval_mkCochain, PaperLib.SSet.cochainEval_mkCochain]
    have hface_proj : (mapExt p).app (op ⦋r⦌) (chooseLift r ((XExt X).δ i σw)) =
        (mapExt p).app (op ⦋r⦌) ((XExt E).δ i q) := by
      rw [hchooseLift r ((XExt X).δ i σw)]
      have hnat := NatTrans.naturality_apply (mapExt p) (SimplexCategory.δ i).op q
      change (XExt X).δ i σw = (mapExt p).app (op ⦋r⦌) ((XExt E).δ i q)
      rw [← hq_proj]
      exact hnat
    have hwi : Function.Injective (chooseLift r ((XExt X).δ i σw)).2 :=
      hw.comp Fin.succAbove_right_injective
    obtain ⟨g, hg⟩ := actFiber_transitive x₀ m hsub
      (chooseLift r ((XExt X).δ i σw)) ((XExt E).δ i q) hface_proj hwi
    rw [← hg, hη'_inv, hq_proj]
  have hret_diff : (extRetract X).f (r + 1)
      ((PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ).d r (r + 1) θ -
        (PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X)).f (r + 1) φ) = 0 :=
    extRetract_eq_zero_of_injective X (r + 1) _ hdiff_zero
  let ψ : (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).X r := (extRetract X).f r θ
  have hdψ : (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).d r (r + 1) ψ = φ := by
    have h1 := map_sub ((extRetract X).f (r + 1)).hom
      ((PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ).d r (r + 1) θ)
      ((PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X)).f (r + 1) φ)
    rw [hret_diff] at h1
    have h2 : (extRetract X).f (r + 1)
          ((PaperLib.SSet.boundedCochainComplex (XExt X) ℝ ℝ).d r (r + 1) θ) =
        (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).d r (r + 1) ψ :=
      (HomologicalComplex.Hom.comm_apply (extRetract X) r (r + 1) θ).symm
    have h3 : (extRetract X).f (r + 1)
        ((PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (fstExt X)).f (r + 1) φ) = φ := by
      have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
        (boundedCochainMap_fstExt_comp_extRetract X) (r + 1)) φ
      simpa using h
    rw [h2, h3] at h1
    exact sub_eq_zero.1 h1.symm
  have hz_eq : z = (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).toCycles r (r + 1) ψ := by
    apply (ModuleCat.mono_iff_injective
      ((PaperLib.SSet.boundedCochainComplex X ℝ ℝ).iCycles (r + 1))).1 inferInstance
    change φ = ((PaperLib.SSet.boundedCochainComplex X ℝ ℝ).toCycles r (r + 1) ≫
      (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).iCycles (r + 1)) ψ
    rw [HomologicalComplex.toCycles_i, hdψ]
  rw [hz_eq]
  exact ConcreteCategory.congr_hom
    ((PaperLib.SSet.boundedCochainComplex X ℝ ℝ).toCycles_comp_homologyπ r (r + 1)) ψ

end WhiteheadFiber

/-! ### Part 4: Downward Whitehead Induction and Simply Connected Spaces -/

section SimplyConnectedVanishing

private lemma isZero_of_injective_hom {A B : ModuleCat.{0} ℝ} (f : A ⟶ B)
    (hf : Function.Injective f) (hB : Limits.IsZero B) : Limits.IsZero A := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext a
  apply hf
  simp only [ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.id_apply, LinearMap.zero_apply,
    map_zero]
  have hB0 : ∀ b : B, b = 0 := fun b ↦ by
    have := ConcreteCategory.congr_hom ((Limits.IsZero.iff_id_eq_zero B).1 hB) b
    simpa using this
  exact hB0 (f a)

private lemma isZero_boundedCohomology_of_reduced_aux (r d : ℕ) :
    ∀ (k : ℕ), 2 ≤ k → k + d = r + 2 →
      ∀ (X : SSet.{0}) [SSet.KanComplex X], X _⦋0⦌ →
        (∀ j < k, Subsingleton (X _⦋j⦌)) →
        Limits.IsZero (PaperLib.SSet.boundedCohomology X ℝ ℝ (r + 1)) := by
  induction d with
  | zero =>
    intro k _ hkd X _ _ hsub
    exact isZero_boundedCohomology_of_subsingleton_le X (Nat.succ_pos r) fun j hj ↦
      hsub j (by omega)
  | succ d ih =>
    intro k hk2 hkd X _ x₀ hsub
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
    let E := whiteheadFiber x₀ m hsub
    let e₀ := whiteheadPt x₀ m hsub
    have h₀_conn : ∀ v : E _⦋0⦌, ∃ e : E _⦋1⦌, E.δ 1 e = e₀ ∧ E.δ 0 e = v := by
      intro v
      let _ : Subsingleton (E _⦋0⦌) := subsingleton_whiteheadFiber_of_lt x₀ m hsub (by omega)
      exact ⟨E.σ 0 e₀, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have hπ : ∀ j : ℕ, 1 ≤ j → j < m + 3 → Subsingleton (SSet.KanComplex.π j E e₀) := by
      intro j hj1 hjlt
      by_cases hlt : j < m + 1
      · let _ : Subsingleton (E _⦋j⦌) := subsingleton_whiteheadFiber_of_lt x₀ m hsub hlt
        refine ⟨fun a b ↦ ?_⟩
        cases j with
        | zero => exact (Nat.not_succ_le_zero 0 hj1).elim
        | succ j' =>
          induction a with | mk pa
          induction b with | mk pb
          congr 1
          ext : 1
          apply SSet.yonedaEquiv.injective
          exact Subsingleton.elim _ _
      · by_cases heq1 : j = m + 1
        · subst heq1
          exact subsingleton_pi_succ_whiteheadFiber x₀ m hsub
        · have heq2 : j = m + 2 := by omega
          subst heq2
          exact subsingleton_pi_succ_succ_whiteheadFiber x₀ m hsub
    let E' := eilenbergSubcomplex E e₀ (m + 3)
    have hE'_zero : Limits.IsZero (PaperLib.SSet.boundedCohomology (E' : SSet.{0}) ℝ ℝ (r + 1)) :=
      ih (m + 3) (by omega) (by omega) (E' : SSet.{0}) (eilenbergBasepoint e₀ (m + 3))
        (fun j hj ↦ subsingleton_eilenbergSubcomplex_of_lt e₀ (m + 3) j hj)
    have _ : IsIso (PaperLib.SSet.boundedCohomologyMap (k := ℝ) (V := ℝ) E'.ι (r + 1)) :=
      isIso_boundedCohomologyMap_eilenbergSubcomplex e₀ (m + 3) (r + 1) h₀_conn hπ
    have hE_zero : Limits.IsZero (PaperLib.SSet.boundedCohomology E ℝ ℝ (r + 1)) :=
      isZero_of_injective_hom (PaperLib.SSet.boundedCohomologyMap (k := ℝ) (V := ℝ) E'.ι (r + 1))
        ((ModuleCat.mono_iff_injective _).1 inferInstance) hE'_zero
    exact isZero_of_injective_hom
      (PaperLib.SSet.boundedCohomologyMap (k := ℝ) (V := ℝ) (whiteheadProj x₀ m hsub) (r + 1))
      (injective_boundedCohomologyMap_whiteheadProj x₀ m hsub r) hE_zero

/-- Real bounded simplicial cohomology vanishes in every positive degree `n ≥ 1` for every
simply connected Kan complex `X`. -/
theorem isZero_boundedCohomology_of_simplyConnected (X : SSet.{0}) [SSet.KanComplex X]
    (x₀ : X _⦋0⦌)
    (h₀_conn : ∀ v : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = x₀ ∧ X.δ 0 e = v)
    (hπ₁ : Subsingleton (SSet.KanComplex.π 1 X x₀))
    {n : ℕ} (hn : 1 ≤ n) :
    Limits.IsZero (PaperLib.SSet.boundedCohomology X ℝ ℝ n) := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ r =>
    have hπ : ∀ j : ℕ, 1 ≤ j → j < 2 → Subsingleton (SSet.KanComplex.π j X x₀) := by
      intro j hj1 hj2
      have hj : j = 1 := by omega
      subst hj
      exact hπ₁
    let X' := eilenbergSubcomplex X x₀ 2
    have hX'_zero : Limits.IsZero (PaperLib.SSet.boundedCohomology (X' : SSet.{0}) ℝ ℝ (r + 1)) :=
      isZero_boundedCohomology_of_reduced_aux r r 2 le_rfl (by omega)
        (X' : SSet.{0}) (eilenbergBasepoint x₀ 2)
        (fun j hj ↦ subsingleton_eilenbergSubcomplex_of_lt x₀ 2 j hj)
    have _ : IsIso (PaperLib.SSet.boundedCohomologyMap (k := ℝ) (V := ℝ) X'.ι (r + 1)) :=
      isIso_boundedCohomologyMap_eilenbergSubcomplex x₀ 2 (r + 1) h₀_conn hπ
    exact isZero_of_injective_hom
      (PaperLib.SSet.boundedCohomologyMap (k := ℝ) (V := ℝ) X'.ι (r + 1))
      ((ModuleCat.mono_iff_injective _).1 inferInstance) hX'_zero

/-- Real bounded singular cohomology vanishes in every positive degree `n ≥ 1` for every simply
connected topological space `Y`. -/
theorem isZero_boundedSingularCohomology_of_simplyConnectedSpace
    (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y] {n : ℕ} (hn : 1 ≤ n) :
    Limits.IsZero (PaperLib.SSet.boundedCohomology (TopCat.toSSet.obj (TopCat.of Y)) ℝ ℝ n) := by
  have hpc : PathConnectedSpace Y := (simply_connected_iff_paths_homotopic.1 inferInstance).1
  obtain ⟨y₀⟩ := hpc.nonempty
  let X := TopCat.of Y
  let x₀ : (TopCat.toSSet.obj X) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm (y₀ : X)
  have h₀_conn : ∀ v : (TopCat.toSSet.obj X) _⦋0⦌,
      ∃ e : (TopCat.toSSet.obj X) _⦋1⦌,
        (TopCat.toSSet.obj X).δ 1 e = x₀ ∧ (TopCat.toSSet.obj X).δ 0 e = v := by
    intro v
    let y : Y := TopCat.toSSetObj₀Equiv v
    let γ : Path y₀ y := PathConnectedSpace.somePath y₀ y
    refine ⟨TauCeti.TopCat.simplex₁ (X := X) γ.toContinuousMap, ?_, ?_⟩
    · rw [TauCeti.TopCat.δ_one_simplex₁]
      change (TopCat.toSSetObj₀Equiv (X := X)).symm (γ 0) =
        (TopCat.toSSetObj₀Equiv (X := X)).symm y₀
      rw [γ.source]
    · rw [TauCeti.TopCat.δ_zero_simplex₁]
      change (TopCat.toSSetObj₀Equiv (X := X)).symm (γ 1) = v
      rw [γ.target]
      exact Equiv.symm_apply_apply _ v
  have hπ₁ : Subsingleton (SSet.KanComplex.π 1 (TopCat.toSSet.obj X) x₀) := by
    let _ : Subsingleton (Path.Homotopic.Quotient y₀ y₀) :=
      (simply_connected_iff_paths_homotopic.1 inferInstance).2 y₀ y₀
    let _ : Subsingleton (FundamentalGroup Y y₀) :=
      ⟨fun a b ↦ CategoryTheory.End.ext (Subsingleton.elim a.asHom b.asHom)⟩
    have e1 : SSet.KanComplex.π 1 (TopCat.toSSet.obj X) x₀ ≃ HomotopyGroup (Fin 1) X y₀ :=
      TopCat.toSSetPiEquivHomotopyGroup X y₀ 0
    have e2 : HomotopyGroup (Fin 1) X y₀ ≃ FundamentalGroup Y y₀ :=
      HomotopyGroup.pi1EquivFundamentalGroup
    exact (e1.trans e2).subsingleton
  exact isZero_boundedCohomology_of_simplyConnected (TopCat.toSSet.obj X) x₀ h₀_conn hπ₁ hn

end SimplyConnectedVanishing

end PaperLib.BoundedCohomology
