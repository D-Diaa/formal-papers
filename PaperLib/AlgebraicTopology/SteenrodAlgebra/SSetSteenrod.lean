/-
Copyright (c) 2026 PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Authors
-/
module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.AdemExtraction
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.AdemHomotopy
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

/-!
# Mod-$2$ Steenrod Squares on Simplicial Sets

This module constructs mod-$2$ Steenrod squares $\mathrm{Sq}^r_n$ on the mod-$2$ cohomology of any
simplicial set `K : SSet.{0}` directly from Steenrod's higher diagonal `steenrodDiag`, proves their
additivity, coboundary invariance, degree-$0$ normalization, unstability, naturality along arbitrary
simplicial maps, the cochain-level Cartan formula (via `exists_cartan_homotopy`), and the graded
mod-$2$ Adem relations (via `exists_adem_homotopy` and `satisfiesGradedAdem_of_ademSymmSum_symm`).

## Main definitions and results

* `ssetModTwoCochainComplex`, `ssetModTwoCohomology`, `ssetModTwoCohomologyMap`: mod-$2$ cochain
  complex, cohomology, and contravariant pullback for any `K : SSet.{0}`.
* `cochainClass`: cohomology class of a mod-$2$ simplicial cocycle `u : K _⦋n⦌ → ZMod 2`.
* `sqCochain`, `sqSSet`: the cochain-level and cohomology-level mod-$2$ Steenrod squares.
* `sqSSet_zero`, `sqSSet_of_gt`, `sqSSet_naturality`: degree-$0$ normalization, unstability, and
  contravariant naturality for all morphisms `f : K ⟶ L` in `SSet.{0}`.
* `cochainClass_sqCochain_cupCochain`: cochain-level Cartan formula up to coboundary.
* `ssetGradedSqModule`, `ssetGradedSqModule_satisfiesGradedAdem`: graded mod-$2$ Adem relations on
  any simplicial set `K : SSet.{0}`.

## References

* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) **48**
  (1947), no. 2, 290–320, DOI `10.2307/1969172`.
* J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Nat. Acad. Sci.
  U.S.A. **38** (1952), no. 8, 720–726, DOI `10.1073/pnas.38.8.720`.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, Chapters I and VIII.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial Opposite HomologicalComplex
open AlgebraicTopology

namespace PaperLib.AlgebraicTopology.SteenrodAlgebra

/-! ### Part 1: Simplicial Mod-$2$ Cohomology and Cochain Coordinates -/

/-- The mod-$2$ cochain complex of a simplicial set `K : SSet.{0}`. -/
abbrev ssetModTwoCochainComplex (K : SSet.{0}) :
    CochainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  (K.chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).linearYonedaObj (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2))

/-- The degree-`n` mod-$2$ cohomology of a simplicial set `K : SSet.{0}`. -/
abbrev ssetModTwoCohomology (K : SSet.{0}) (n : ℕ) : Type :=
  (ssetModTwoCochainComplex K).homology n

/-- Contravariant pullback $f^* \colon H^n(L; \mathbb{Z}/2\mathbb{Z}) \to
H^n(K; \mathbb{Z}/2\mathbb{Z})$ induced by a simplicial map `f : K ⟶ L`. -/
abbrev ssetModTwoCohomologyMap {K L : SSet.{0}} (f : K ⟶ L) (n : ℕ) :
    ssetModTwoCohomology L n →ₗ[ZMod 2] ssetModTwoCohomology K n :=
  (HomologicalComplex.homologyMap
    (SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
      (M := ModuleCat.of (ZMod 2) (ZMod 2)) f) n).hom

/-- Identification of mod-$2$ simplicial `n`-cochains with functions `K _⦋n⦌ → ZMod 2`. -/
def cochainVal (K : SSet.{0}) (n : ℕ) :
    (ssetModTwoCochainComplex K).X n ≃ₗ[ZMod 2] (K _⦋n⦌ → ZMod 2) :=
  TauCeti.cochainValuesLinearEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) K n

/-- Value-coordinate evaluation agrees with `TauCeti.cochainValuesEquiv`. -/
theorem cochainVal_apply_eq (K : SSet.{0}) (n : ℕ)
    (φ : (ssetModTwoCochainComplex K).X n) (σ : K _⦋n⦌) :
    cochainVal K n φ σ =
      TauCeti.cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) K n φ σ := by
  exact congrFun (congrArg (fun f ↦ f φ)
    (TauCeti.coe_cochainValuesLinearEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) K n)) σ

private lemma neg_one_pow_zsmul_zmod2 (k : ℕ) (x : ZMod 2) : ((-1 : ℤ) ^ k) • x = x := by
  have h : (-1 : ZMod 2) = 1 := by decide
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, h, one_pow, one_mul]

/-- The cochain complex differential in value coordinates equals `dCochain`. -/
theorem cochainVal_d (K : SSet.{0}) (n : ℕ) (φ : (ssetModTwoCochainComplex K).X n) :
    cochainVal K (n + 1) ((ssetModTwoCochainComplex K).d n (n + 1) φ) =
      dCochain (cochainVal K n φ) := by
  ext σ
  rw [cochainVal_apply_eq, TauCeti.cochainValuesEquiv_linearYonedaObj_d, dCochain_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cochainVal_apply_eq]
  exact neg_one_pow_zsmul_zmod2 i.val _

/-- Value-coordinate expression of a simplicial pullback on cochains. -/
theorem cochainVal_cochainComplexMap {K L : SSet.{0}} (f : K ⟶ L) (n : ℕ)
    (φ : (ssetModTwoCochainComplex L).X n) (σ : K _⦋n⦌) :
    cochainVal K n
        ((SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
          (M := ModuleCat.of (ZMod 2) (ZMod 2)) f).f n φ) σ =
      cochainVal L n φ (f.app _ σ) := by
  rw [cochainVal_apply_eq, cochainVal_apply_eq, SSet.cochainComplexMap_f_apply]
  exact TauCeti.cochainValuesEquiv_chainComplexMap (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
    K f n φ σ

/-- The coboundary of a coboundary vanishes. -/
theorem dCochain_dCochain {K : SSet.{0}} {n : ℕ} (u : K _⦋n⦌ → ZMod 2) :
    dCochain (dCochain u) = 0 := by
  ext σ
  simp only [dCochain_apply, Pi.zero_apply]
  have h := simplicial_double_face_sum_zero (K := K) (f := u) σ
  simpa only [neg_one_pow_zsmul_zmod2] using h

/-- The coboundary of the zero cochain vanishes. -/
theorem dCochain_zero {K : SSet.{0}} {n : ℕ} :
    dCochain (0 : K _⦋n⦌ → ZMod 2) = 0 := by
  ext σ; simp [dCochain_apply]

private lemma dCochain_add {K : SSet.{0}} {n : ℕ} (u v : K _⦋n⦌ → ZMod 2) :
    dCochain (u + v) = dCochain u + dCochain v := by
  ext σ; simp [dCochain_apply, Finset.sum_add_distrib]

private lemma dCochain_smul {K : SSet.{0}} {n : ℕ} (c : ZMod 2) (u : K _⦋n⦌ → ZMod 2) :
    dCochain (c • u) = c • dCochain u := by
  ext σ; simp [dCochain_apply, Finset.mul_sum]

private lemma dCochain_sum {ι : Type*} {K : SSet.{0}} {n : ℕ} (s : Finset ι)
    (f : ι → K _⦋n⦌ → ZMod 2) :
    dCochain (∑ i ∈ s, f i) = ∑ i ∈ s, dCochain (f i) := by
  ext σ
  simp only [dCochain_apply, Finset.sum_apply]
  exact Finset.sum_comm

private lemma dCochain_of_add {K : SSet.{0}} {n : ℕ} {u v : K _⦋n⦌ → ZMod 2}
    (hu : dCochain u = 0) (hv : dCochain v = 0) : dCochain (u + v) = 0 := by
  rw [dCochain_add, hu, hv, add_zero]

private lemma dCochain_of_sum {ι : Type*} {K : SSet.{0}} {n : ℕ} (s : Finset ι)
    (f : ι → K _⦋n⦌ → ZMod 2) (hf : ∀ i, dCochain (f i) = 0) :
    dCochain (∑ i ∈ s, f i) = 0 := by
  rw [dCochain_sum]; exact Finset.sum_eq_zero fun i _ ↦ hf i

/-- Construct a cycle in `ssetModTwoCochainComplex K` from a cocycle `u : K _⦋n⦌ → ZMod 2`. -/
def cochainMkCycle (K : SSet.{0}) {n : ℕ} (u : K _⦋n⦌ → ZMod 2) (hu : dCochain u = 0) :
    (ssetModTwoCochainComplex K).cycles n :=
  (ssetModTwoCochainComplex K).moduleCatCyclesMk ((cochainVal K n).symm u) (n + 1)
    (CochainComplex.next ℕ n) <| by
      apply (cochainVal K (n + 1)).injective
      rw [cochainVal_d, LinearEquiv.apply_symm_apply, map_zero, hu]

@[simp]
theorem cochainVal_iCycles_cochainMkCycle (K : SSet.{0}) {n : ℕ} (u : K _⦋n⦌ → ZMod 2)
    (hu : dCochain u = 0) :
    cochainVal K n ((ssetModTwoCochainComplex K).iCycles n (cochainMkCycle K u hu)) = u := by
  rw [cochainMkCycle, HomologicalComplex.iCycles_moduleCatCyclesMk, LinearEquiv.apply_symm_apply]

/-- The cohomology class in `ssetModTwoCohomology K n` represented by a cocycle `u`. -/
def cochainClass (K : SSet.{0}) {n : ℕ} (u : K _⦋n⦌ → ZMod 2) (hu : dCochain u = 0) :
    ssetModTwoCohomology K n :=
  (ssetModTwoCochainComplex K).homologyπ n (cochainMkCycle K u hu)

theorem cochainClass_def (K : SSet.{0}) {n : ℕ} (u : K _⦋n⦌ → ZMod 2) (hu : dCochain u = 0) :
    cochainClass K u hu = (ssetModTwoCochainComplex K).homologyπ n (cochainMkCycle K u hu) := by
  rfl

/-- Every mod-$2$ simplicial cohomology class is represented by a cocycle function. -/
theorem exists_cochainClass_eq (K : SSet.{0}) (n : ℕ) (α : ssetModTwoCohomology K n) :
    ∃ (u : K _⦋n⦌ → ZMod 2) (hu : dCochain u = 0), cochainClass K u hu = α := by
  obtain ⟨φ, hφ, rfl⟩ := (ssetModTwoCochainComplex K).exists_homologyπ_moduleCatCyclesMk_eq
    (n + 1) (CochainComplex.next ℕ n) α
  have hu : dCochain (cochainVal K n φ) = 0 := by
    rw [← cochainVal_d, hφ, map_zero]
  refine ⟨cochainVal K n φ, hu, congrArg ((ssetModTwoCochainComplex K).homologyπ n) ?_⟩
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, cochainMkCycle,
    HomologicalComplex.iCycles_moduleCatCyclesMk, LinearEquiv.symm_apply_apply]

theorem cochainClass_eq_of_eq (K : SSet.{0}) {n : ℕ} {u v : K _⦋n⦌ → ZMod 2}
    (hu : dCochain u = 0) (hv : dCochain v = 0) (h : u = v) :
    cochainClass K u hu = cochainClass K v hv := by
  subst h; rfl

theorem cochainClass_zero (K : SSet.{0}) (n : ℕ) :
    cochainClass K (0 : K _⦋n⦌ → ZMod 2) dCochain_zero = 0 := by
  rw [cochainClass]
  have hz : cochainMkCycle K (0 : K _⦋n⦌ → ZMod 2) dCochain_zero = 0 := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    apply (cochainVal K n).injective
    simp
  rw [hz, map_zero]

theorem cochainClass_add (K : SSet.{0}) {n : ℕ} {u v : K _⦋n⦌ → ZMod 2}
    (hu : dCochain u = 0) (hv : dCochain v = 0)
    (huv : dCochain (u + v) = 0) :
    cochainClass K (u + v) huv = cochainClass K u hu + cochainClass K v hv := by
  rw [cochainClass, cochainClass, cochainClass, ← map_add]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  apply (cochainVal K n).injective
  simp

theorem cochainClass_smul (K : SSet.{0}) {n : ℕ} (c : ZMod 2) {u : K _⦋n⦌ → ZMod 2}
    (hu : dCochain u = 0) (hcu : dCochain (c • u) = 0) :
    cochainClass K (c • u) hcu = c • cochainClass K u hu := by
  rw [cochainClass, cochainClass, ← map_smul]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  apply (cochainVal K n).injective
  simp

theorem cochainClass_sum_all {ι : Type*} (K : SSet.{0}) {n : ℕ} (s : Finset ι)
    (f : ι → K _⦋n⦌ → ZMod 2) (hf : ∀ i, dCochain (f i) = 0)
    (hsum : dCochain (∑ i ∈ s, f i) = 0) :
    cochainClass K (∑ i ∈ s, f i) hsum = ∑ i ∈ s, cochainClass K (f i) (hf i) := by
  classical
  revert hsum
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using cochainClass_zero K n
  · intro a t ha ih hsum
    have hsumt : dCochain (∑ i ∈ t, f i) = 0 := dCochain_of_sum t f hf
    have hsplit : ∑ i ∈ insert a t, f i = f a + ∑ i ∈ t, f i := Finset.sum_insert ha
    rw [cochainClass_eq_of_eq K hsum (by rwa [← hsplit]) hsplit,
      cochainClass_add K (hf a) hsumt, ih hsumt, Finset.sum_insert ha]

/-- Two cocycles differing by a coboundary represent the same cohomology class. -/
theorem cochainClass_eq_of_add_eq_dCochain (K : SSet.{0}) {m : ℕ}
    {u v : K _⦋m + 1⦌ → ZMod 2} (hu : dCochain u = 0) (hv : dCochain v = 0)
    (w : K _⦋m⦌ → ZMod 2) (hw : u + v = dCochain w) :
    cochainClass K u hu = cochainClass K v hv := by
  refine HomologicalComplex.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d
    (K := ssetModTwoCochainComplex K) ((cochainVal K m).symm w) ?_
  apply (cochainVal K (m + 1)).injective
  rw [map_sub, cochainVal_iCycles_cochainMkCycle, cochainVal_iCycles_cochainMkCycle,
    cochainVal_d, LinearEquiv.apply_symm_apply]
  have hsub : u - v = u + v := by
    ext σ; simp [sub_eq_add_neg, zmod2_neg_eq]
  rw [hsub, hw]

private lemma cochainClass_eq_of_add_eq_dCochain_cast (K : SSet.{0}) {n m : ℕ}
    (hm : n = m + 1) {u v : K _⦋n⦌ → ZMod 2} (hu : dCochain u = 0) (hv : dCochain v = 0)
    (w : K _⦋m⦌ → ZMod 2) (hw : ∀ σ : K _⦋n⦌, u σ + v σ = dCochain w (hm ▸ σ)) :
    cochainClass K u hu = cochainClass K v hv := by
  cases hm
  exact cochainClass_eq_of_add_eq_dCochain K hu hv w (funext hw)

/-- A degree-`0` cocycle has trivial cohomology class iff it is identically zero. -/
theorem cochainClass_eq_zero_iff_zero (K : SSet.{0}) {u : K _⦋0⦌ → ZMod 2}
    (hu : dCochain u = 0) : cochainClass K u hu = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [cochainClass, HomologicalComplex.moduleCat_homologyπ_eq_zero_iff
      (K := ssetModTwoCochainComplex K) (m := 0) (by simp)] at h
    obtain ⟨y, hy⟩ := h
    have hi := congrArg ((ssetModTwoCochainComplex K).iCycles 0) hy
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
      (ssetModTwoCochainComplex K).shape 0 0 (by simp)] at hi
    have hv := congrArg (cochainVal K 0) hi.symm
    simpa [cochainVal_iCycles_cochainMkCycle] using hv
  · rintro rfl; exact cochainClass_zero K 0

/-- A positive-degree cocycle has trivial cohomology class iff it is a coboundary. -/
theorem cochainClass_eq_zero_iff_succ (K : SSet.{0}) {m : ℕ} {u : K _⦋m + 1⦌ → ZMod 2}
    (hu : dCochain u = 0) :
    cochainClass K u hu = 0 ↔ ∃ w : K _⦋m⦌ → ZMod 2, u = dCochain w := by
  constructor
  · intro h
    rw [cochainClass, HomologicalComplex.moduleCat_homologyπ_eq_zero_iff
      (K := ssetModTwoCochainComplex K) (m := m) (CochainComplex.prev_nat_succ m)] at h
    obtain ⟨y, hy⟩ := h
    refine ⟨cochainVal K m y, ?_⟩
    have hi := congrArg ((ssetModTwoCochainComplex K).iCycles (m + 1)) hy
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at hi
    have hv := congrArg (cochainVal K (m + 1)) hi.symm
    rw [cochainVal_iCycles_cochainMkCycle, cochainVal_d] at hv
    exact hv
  · rintro ⟨w, rfl⟩
    rw [← cochainClass_zero K (m + 1)]
    exact cochainClass_eq_of_add_eq_dCochain K hu _ w (by simp)

/-- Pullback of a cocycle class along a simplicial map `f : K ⟶ L`. -/
theorem ssetModTwoCohomologyMap_cochainClass {K L : SSet.{0}} (f : K ⟶ L) {n : ℕ}
    (u : L _⦋n⦌ → ZMod 2) (hu : dCochain u = 0) :
    ssetModTwoCohomologyMap f n (cochainClass L u hu) =
      cochainClass K (fun σ ↦ u (f.app _ σ)) (by
        ext σ
        simp only [dCochain_apply, Pi.zero_apply]
        have hδ : ∀ i : Fin (n + 2),
            f.app (op ⦋n⦌) (K.δ i σ) = L.δ i (f.app (op ⦋n + 1⦌) σ) := fun i ↦ by
          simp [SimplicialObject.δ_def]
        simp_rw [hδ]
        have h0 := congrFun hu (f.app _ σ)
        rw [dCochain_apply] at h0
        exact h0) := by
  let φ := SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
    (M := ModuleCat.of (ZMod 2) (ZMod 2)) f
  change (HomologicalComplex.homologyMap φ n)
      ((ssetModTwoCochainComplex L).homologyπ n (cochainMkCycle L u hu)) =
    (ssetModTwoCochainComplex K).homologyπ n (cochainMkCycle K _ _)
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  apply (cochainVal K n).injective
  ext σ
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply,
    cochainVal_cochainComplexMap, cochainVal_iCycles_cochainMkCycle,
    cochainVal_iCycles_cochainMkCycle]

/-! ### Part 2: Cochain-Level Steenrod Squares and Well-Definedness -/

private lemma steenrodDiag_cast {K : SSet.{0}} (i : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (σ : K _⦋m₁⦌) : steenrodDiag K i (h ▸ σ) = steenrodDiag K i σ := by
  cases h; rfl

private lemma cartanF_cast {K : SSet.{0}} (i : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (σ : K _⦋m₁⦌) : cartanF K i (h ▸ σ) = cartanF K i σ := by
  cases h; rfl

private lemma cartanG_cast {K : SSet.{0}} (i : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (σ : K _⦋m₁⦌) : cartanG K i (h ▸ σ) = cartanG K i σ := by
  cases h; rfl

private lemma ademPsi_cast {K : SSet.{0}} (p q : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (σ : K _⦋m₁⦌) : ademPsi K p q (h ▸ σ) = ademPsi K p q σ := by
  cases h; rfl

private lemma dCochain_cast_eq {K : SSet.{0}} {n m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (h₁ : n = m₁ + 1) (h₂ : n = m₂ + 1) (f : K _⦋m₁⦌ → ZMod 2) (σ : K _⦋n⦌) :
    dCochain (fun τ : K _⦋m₂⦌ ↦ f (hm.symm ▸ τ)) (h₂ ▸ σ) = dCochain f (h₁ ▸ σ) := by
  cases hm; rfl

private lemma evalPair_zero_right {K : SSet.{0}} {p q : ℕ} (u : K _⦋p⦌ → ZMod 2) (z : Chain₂ K) :
    evalPair u (0 : K _⦋q⦌ → ZMod 2) z = 0 := by
  have h := evalPair_add_right u (0 : K _⦋q⦌ → ZMod 2) 0 z
  rw [add_zero] at h
  have h2 : evalPair u (0 : K _⦋q⦌ → ZMod 2) z + evalPair u (0 : K _⦋q⦌ → ZMod 2) z = 0 :=
    zmod2_add_self _
  rw [← h] at h2
  exact h2

private lemma linearMap_eq_on_single_pair {K : SSet.{0}} {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {f g : Chain₂ K →ₗ[ZMod 2] M}
    (h : ∀ x : SimplexPair K, f (Finsupp.single x 1) = g (Finsupp.single x 1)) : f = g :=
  Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (h x)

private lemma dCochain_evalPair_steenrodDiag_zero {K : SSet.{0}} {p q m : ℕ}
    (u : K _⦋p⦌ → ZMod 2) (v : K _⦋q⦌ → ZMod 2) (σ : K _⦋m + 1⦌) :
    dCochain (fun τ : K _⦋m⦌ ↦ evalPair u v (steenrodDiag K 0 τ)) σ =
      evalPair u v (dPair K (steenrodDiag K 0 σ)) := by
  have hb := steenrodDiag_boundary_zero K σ
  have h1 : steenrodDiagChain K 0 (faceSum σ) = dPair K (steenrodDiag K 0 σ) := by
    have := add_eq_zero_iff_eq_neg.mp hb
    rw [zmod2_neg_eq] at this
    exact this.symm
  rw [dCochain_apply, ← map_sum]
  have hsum : (∑ j : Fin (m + 2), steenrodDiag K 0 (K.δ j σ)) =
      steenrodDiagChain K 0 (faceSum σ) := by
    simp [faceSum_succ, map_sum, steenrodDiagChain_single]
  rw [hsum, h1]

private lemma dCochain_evalPair_steenrodDiag_succ {K : SSet.{0}} {p q m : ℕ}
    (u : K _⦋p⦌ → ZMod 2) (v : K _⦋q⦌ → ZMod 2) (i : ℕ) (σ : K _⦋m + 1⦌) :
    dCochain (fun τ : K _⦋m⦌ ↦ evalPair u v (steenrodDiag K (i + 1) τ)) σ =
      evalPair u v (dPair K (steenrodDiag K (i + 1) σ)) +
        evalPair u v (steenrodDiag K i σ) + evalPair v u (steenrodDiag K i σ) := by
  have hb := steenrodDiag_boundary_succ K i σ
  have h1 : steenrodDiagChain K (i + 1) (faceSum σ) =
      dPair K (steenrodDiag K (i + 1) σ) +
        (steenrodDiag K i σ + swap₂ K (steenrodDiag K i σ)) := by
    calc steenrodDiagChain K (i + 1) (faceSum σ)
        = (dPair K (steenrodDiag K (i + 1) σ) +
            steenrodDiagChain K (i + 1) (faceSum σ)) +
            dPair K (steenrodDiag K (i + 1) σ) := by
          rw [add_comm (dPair K _), add_assoc, zmod2_add_self, add_zero]
      _ = (steenrodDiag K i σ + swap₂ K (steenrodDiag K i σ)) +
            dPair K (steenrodDiag K (i + 1) σ) := by rw [hb]
      _ = _ := add_comm _ _
  rw [dCochain_apply, ← map_sum]
  have hsum : (∑ j : Fin (m + 2), steenrodDiag K (i + 1) (K.δ j σ)) =
      steenrodDiagChain K (i + 1) (faceSum σ) := by
    simp [faceSum_succ, map_sum, steenrodDiagChain_single]
  rw [hsum, h1, map_add, map_add, evalPair_swap₂, add_assoc]

/-- Cochain-level Steenrod square `sqCochain K r n u : K _⦋n + r⦌ → ZMod 2`: equals
`σ ↦ evalPair u u (steenrodDiag K (n - r) σ)` when `r ≤ n`, and `0` when `n < r`. -/
def sqCochain (K : SSet.{0}) (r n : ℕ) (u : K _⦋n⦌ → ZMod 2) : K _⦋n + r⦌ → ZMod 2 :=
  if r ≤ n then fun σ ↦ evalPair u u (steenrodDiag K (n - r) σ) else 0

/-- Degree-`0` cochain Steenrod square is the identity (`x * x = x` in `ZMod 2`). -/
theorem sqCochain_zero (K : SSet.{0}) (n : ℕ) (u : K _⦋n⦌ → ZMod 2) :
    sqCochain K 0 n u = u := by
  ext σ
  simp only [sqCochain, Nat.zero_le, ↓reduceIte, Nat.sub_zero, steenrodDiag_self,
    evalPair_single, evalOne_same]
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (u σ) with h | h <;> simp [h]

/-- Unstability at cochain level: `sqCochain K r n u = 0` for `n < r`. -/
theorem sqCochain_of_gt (K : SSet.{0}) {r n : ℕ} (h : n < r) (u : K _⦋n⦌ → ZMod 2) :
    sqCochain K r n u = 0 := by
  simp [sqCochain, Nat.not_le.mpr h]

/-- `sqCochain` sends cocycles to cocycles. -/
theorem dCochain_sqCochain (K : SSet.{0}) (r n : ℕ) {u : K _⦋n⦌ → ZMod 2}
    (hu : dCochain u = 0) : dCochain (sqCochain K r n u) = 0 := by
  by_cases hr : r ≤ n
  · ext σ
    simp only [sqCochain, hr, ↓reduceIte, Pi.zero_apply]
    cases hi : n - r with
    | zero =>
      rw [dCochain_evalPair_steenrodDiag_zero, evalPair_dPair_of_cocycles hu hu]
    | succ i' =>
      rw [dCochain_evalPair_steenrodDiag_succ, evalPair_dPair_of_cocycles hu hu, zero_add,
        zmod2_add_self]
  · ext σ; simp [sqCochain, hr, dCochain_apply]

/-- Additivity of `sqCochain` on cocycles up to a coboundary (for `r ≥ 1`, `r ≤ n`). -/
theorem sqCochain_add_cocycle (K : SSet.{0}) {r n : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {u v : K _⦋n⦌ → ZMod 2} (hu : dCochain u = 0) (hv : dCochain v = 0) :
    ∃ h : K _⦋n + r - 1⦌ → ZMod 2,
      ∀ σ : K _⦋n + r⦌,
        sqCochain K r n (u + v) σ + (sqCochain K r n u σ + sqCochain K r n v σ) =
          dCochain h ((by omega : n + r = (n + r - 1) + 1) ▸ σ) := by
  refine ⟨fun τ ↦ evalPair u v (steenrodDiag K (n - r + 1) τ), fun σ ↦ ?_⟩
  have heq : n + r = (n + r - 1) + 1 := by omega
  rw [dCochain_evalPair_steenrodDiag_succ, evalPair_dPair_of_cocycles hu hv, zero_add,
    steenrodDiag_cast (n - r) heq σ]
  simp only [sqCochain, hrn, ↓reduceIte, evalPair_add_left, evalPair_add_right]
  have hcancel : ∀ a b c d : ZMod 2, (a + b + (c + d)) + (a + d) = b + c := by
    intro a b c d
    calc (a + b + (c + d)) + (a + d) = (b + c) + (a + a) + (d + d) := by ring
      _ = b + c := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  rw [hcancel, add_comm]

/-- On a coboundary `dCochain w`, `sqCochain K r (k + 1) (dCochain w)` is a coboundary. -/
theorem sqCochain_dCochain_is_coboundary (K : SSet.{0}) {r k : ℕ} (hrk : r ≤ k + 1)
    (w : K _⦋k⦌ → ZMod 2) :
    ∃ h : K _⦋k + r⦌ → ZMod 2,
      ∀ σ : K _⦋(k + 1) + r⦌,
        sqCochain K r (k + 1) (dCochain w) σ =
          dCochain h ((by omega : (k + 1) + r = (k + r) + 1) ▸ σ) := by
  have heq : (k + 1) + r = (k + r) + 1 := by omega
  cases hi : (k + 1) - r with
  | zero =>
    refine ⟨fun τ ↦ evalPair w (dCochain w) (steenrodDiag K 0 τ), fun σ ↦ ?_⟩
    rw [dCochain_evalPair_steenrodDiag_zero, evalPair_dPair, dCochain_dCochain,
      evalPair_zero_right, add_zero, steenrodDiag_cast 0 heq σ]
    simp [sqCochain, hrk, hi]
  | succ i' =>
    refine ⟨fun τ ↦ evalPair w (dCochain w) (steenrodDiag K (i' + 1) τ) +
        evalPair w w (steenrodDiag K i' τ), fun σ ↦ ?_⟩
    set σ' : K _⦋(k + r) + 1⦌ := heq ▸ σ
    have hadd : dCochain (fun τ : K _⦋k + r⦌ ↦ evalPair w (dCochain w) (steenrodDiag K (i' + 1) τ) +
          evalPair w w (steenrodDiag K i' τ)) σ' =
        dCochain (fun τ ↦ evalPair w (dCochain w) (steenrodDiag K (i' + 1) τ)) σ' +
          dCochain (fun τ ↦ evalPair w w (steenrodDiag K i' τ)) σ' := by
      simp [dCochain_apply, Finset.sum_add_distrib]
    rw [hadd, dCochain_evalPair_steenrodDiag_succ, evalPair_dPair, dCochain_dCochain,
      evalPair_zero_right, add_zero, steenrodDiag_cast (i' + 1) heq σ]
    have hsecond : dCochain (fun τ : K _⦋k + r⦌ ↦ evalPair w w (steenrodDiag K i' τ)) σ' =
        evalPair w w (dPair K (steenrodDiag K i' σ')) := by
      cases i' with
      | zero => exact dCochain_evalPair_steenrodDiag_zero w w σ'
      | succ i'' =>
        rw [dCochain_evalPair_steenrodDiag_succ, add_assoc, zmod2_add_self, add_zero]
    rw [hsecond, evalPair_dPair]
    simp only [sqCochain, hrk, ↓reduceIte, hi]
    have hcancel : ∀ a b c : ZMod 2, a = a + b + c + (c + b) := by
      intro a b c
      calc a = a + (b + b) + (c + c) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
        _ = a + b + c + (c + b) := by ring
    exact hcancel _ _ _

/-- `cochainClass K (sqCochain K r n u)` depends only on `cochainClass K u hu`. -/
theorem cochainClass_sqCochain_well_defined (K : SSet.{0}) (r n : ℕ)
    {u v : K _⦋n⦌ → ZMod 2} (hu : dCochain u = 0) (hv : dCochain v = 0)
    (heq : cochainClass K u hu = cochainClass K v hv) :
    cochainClass K (sqCochain K r n u) (dCochain_sqCochain K r n hu) =
      cochainClass K (sqCochain K r n v) (dCochain_sqCochain K r n hv) := by
  by_cases hr0 : r = 0
  · subst hr0
    have h1 := cochainClass_eq_of_eq K (dCochain_sqCochain K 0 n hu) hu (sqCochain_zero K n u)
    have h2 := cochainClass_eq_of_eq K (dCochain_sqCochain K 0 n hv) hv (sqCochain_zero K n v)
    rw [h1, h2, heq]
  · by_cases hrn : r ≤ n
    · have hr1 : 1 ≤ r := by omega
      cases n with
      | zero => omega
      | succ k =>
        have hdiff0 : cochainClass K (u + v) (dCochain_of_add hu hv) = 0 := by
          rw [cochainClass_add K hu hv, heq]
          exact zmod2_add_self _
        obtain ⟨w, hw⟩ := (cochainClass_eq_zero_iff_succ K _).mp hdiff0
        have huv : u = v + dCochain w := by
          ext σ
          have hσ := congrFun hw σ
          simp only [Pi.add_apply] at hσ ⊢
          calc u σ = u σ + (v σ + v σ) := by rw [zmod2_add_self, add_zero]
            _ = v σ + (u σ + v σ) := by ring
            _ = v σ + dCochain w σ := by rw [hσ]
        obtain ⟨h₁, hh₁⟩ := sqCochain_add_cocycle K hr1 hrn hv (dCochain_dCochain w)
        obtain ⟨h₂, hh₂⟩ := sqCochain_dCochain_is_coboundary K hrn w
        have hdeg : (k + 1) + r = (k + r) + 1 := by omega
        have hdeg' : (k + 1) + r - 1 = k + r := by omega
        refine cochainClass_eq_of_add_eq_dCochain_cast K hdeg _ _
          (fun τ ↦ h₁ (hdeg'.symm ▸ τ) + h₂ τ) fun σ ↦ ?_
        have h1σ := hh₁ σ
        have h2σ := hh₂ σ
        rw [← huv] at h1σ
        have hd_add : dCochain (fun τ ↦ h₁ (hdeg'.symm ▸ τ) + h₂ τ) (hdeg ▸ σ) =
            dCochain h₁ ((by omega : (k + 1) + r = ((k + 1) + r - 1) + 1) ▸ σ) +
              dCochain h₂ (hdeg ▸ σ) := by
          rw [← dCochain_cast_eq hdeg' (by omega) hdeg h₁ σ]
          simp [dCochain_apply, Finset.sum_add_distrib]
        rw [hd_add, ← h1σ, ← h2σ]
        calc sqCochain K r (k + 1) u σ + sqCochain K r (k + 1) v σ
            = sqCochain K r (k + 1) u σ + sqCochain K r (k + 1) v σ +
                (sqCochain K r (k + 1) (dCochain w) σ +
                  sqCochain K r (k + 1) (dCochain w) σ) := by rw [zmod2_add_self, add_zero]
          _ = _ := by ring
    · have hgt : n < r := by omega
      rw [cochainClass_eq_of_eq K _ dCochain_zero (sqCochain_of_gt K hgt u),
        cochainClass_eq_of_eq K _ dCochain_zero (sqCochain_of_gt K hgt v)]

/-- The mod-$2$ Steenrod square $\mathrm{Sq}^r_n \colon H^n(K; \mathbb{Z}/2\mathbb{Z}) \to
H^{n+r}(K; \mathbb{Z}/2\mathbb{Z})$ on any simplicial set `K : SSet.{0}`. -/
def sqSSet (K : SSet.{0}) (r n : ℕ) :
    ssetModTwoCohomology K n →ₗ[ZMod 2] ssetModTwoCohomology K (n + r) where
  toFun α :=
    let h := exists_cochainClass_eq K n α
    cochainClass K (sqCochain K r n h.choose) (dCochain_sqCochain K r n h.choose_spec.choose)
  map_add' α β := by
    obtain ⟨u, hu, rfl⟩ := exists_cochainClass_eq K n α
    obtain ⟨v, hv, rfl⟩ := exists_cochainClass_eq K n β
    have huv : dCochain (u + v) = 0 := dCochain_of_add hu hv
    have hα : cochainClass K (sqCochain K r n (exists_cochainClass_eq K n
        (cochainClass K u hu)).choose) _ =
        cochainClass K (sqCochain K r n u) (dCochain_sqCochain K r n hu) :=
      cochainClass_sqCochain_well_defined K r n _ hu (exists_cochainClass_eq K n _).choose_spec.2
    have hβ : cochainClass K (sqCochain K r n (exists_cochainClass_eq K n
        (cochainClass K v hv)).choose) _ =
        cochainClass K (sqCochain K r n v) (dCochain_sqCochain K r n hv) :=
      cochainClass_sqCochain_well_defined K r n _ hv (exists_cochainClass_eq K n _).choose_spec.2
    have hαβ : cochainClass K (sqCochain K r n (exists_cochainClass_eq K n
        (cochainClass K u hu + cochainClass K v hv)).choose) _ =
        cochainClass K (sqCochain K r n (u + v)) (dCochain_sqCochain K r n huv) :=
      cochainClass_sqCochain_well_defined K r n _ huv
        ((exists_cochainClass_eq K n _).choose_spec.2.trans (cochainClass_add K hu hv huv).symm)
    rw [hα, hβ, hαβ]
    by_cases hr0 : r = 0
    · subst hr0
      rw [cochainClass_eq_of_eq K _ huv (sqCochain_zero K n (u + v)),
        cochainClass_eq_of_eq K _ hu (sqCochain_zero K n u),
        cochainClass_eq_of_eq K _ hv (sqCochain_zero K n v),
        cochainClass_add K hu hv huv]
    · by_cases hrn : r ≤ n
      · have hr1 : 1 ≤ r := by omega
        obtain ⟨h, hh⟩ := sqCochain_add_cocycle K hr1 hrn hu hv
        rw [← cochainClass_add K (dCochain_sqCochain K r n hu) (dCochain_sqCochain K r n hv)
          (dCochain_of_add (dCochain_sqCochain K r n hu) (dCochain_sqCochain K r n hv))]
        exact cochainClass_eq_of_add_eq_dCochain_cast K (by omega : n + r = (n + r - 1) + 1)
          _ _ h hh
      · have hgt : n < r := by omega
        rw [cochainClass_eq_of_eq K _ dCochain_zero (sqCochain_of_gt K hgt _),
          cochainClass_eq_of_eq K _ dCochain_zero (sqCochain_of_gt K hgt u),
          cochainClass_eq_of_eq K _ dCochain_zero (sqCochain_of_gt K hgt v),
          cochainClass_zero, add_zero]
  map_smul' c α := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
    · simp only [zero_smul, RingHom.id_apply]
      have h0 : cochainClass K (0 : K _⦋n⦌ → ZMod 2) dCochain_zero = 0 :=
        cochainClass_zero K n
      have h1 := cochainClass_sqCochain_well_defined K r n _ dCochain_zero
        ((exists_cochainClass_eq K n 0).choose_spec.2.trans h0.symm)
      rw [h1]
      have hsq0 : sqCochain K r n 0 = 0 := by
        ext σ; unfold sqCochain
        split_ifs
        · exact evalPair_zero_right 0 _
        · rfl
      rw [cochainClass_eq_of_eq K _ dCochain_zero hsq0, cochainClass_zero]
    · simp

/-- Evaluation of `sqSSet` on a cocycle class. -/
theorem sqSSet_cochainClass (K : SSet.{0}) (r n : ℕ) {u : K _⦋n⦌ → ZMod 2}
    (hu : dCochain u = 0) :
    sqSSet K r n (cochainClass K u hu) =
      cochainClass K (sqCochain K r n u) (dCochain_sqCochain K r n hu) :=
  cochainClass_sqCochain_well_defined K r n _ hu (exists_cochainClass_eq K n _).choose_spec.2

/-- Degree-$0$ normalization: $\mathrm{Sq}^0_n = \mathrm{id}$. -/
theorem sqSSet_zero (K : SSet.{0}) (n : ℕ) (α : ssetModTwoCohomology K n) :
    sqSSet K 0 n α = α := by
  obtain ⟨u, hu, rfl⟩ := exists_cochainClass_eq K n α
  rw [sqSSet_cochainClass, cochainClass_eq_of_eq K _ hu (sqCochain_zero K n u)]

/-- Unstability: $\mathrm{Sq}^r_n = 0$ whenever $n < r$. -/
theorem sqSSet_of_gt (K : SSet.{0}) {r n : ℕ} (h : n < r) (α : ssetModTwoCohomology K n) :
    sqSSet K r n α = 0 := by
  obtain ⟨u, hu, rfl⟩ := exists_cochainClass_eq K n α
  rw [sqSSet_cochainClass,
    cochainClass_eq_of_eq K _ dCochain_zero (sqCochain_of_gt K h u),
    cochainClass_zero]

/-- Contravariant naturality of `sqSSet` along any morphism `f : K ⟶ L` in `SSet.{0}`. -/
theorem sqSSet_naturality {K L : SSet.{0}} (f : K ⟶ L) (r n : ℕ)
    (α : ssetModTwoCohomology L n) :
    ssetModTwoCohomologyMap f (n + r) (sqSSet L r n α) =
      sqSSet K r n (ssetModTwoCohomologyMap f n α) := by
  obtain ⟨u, hu, rfl⟩ := exists_cochainClass_eq L n α
  rw [sqSSet_cochainClass, ssetModTwoCohomologyMap_cochainClass,
    ssetModTwoCohomologyMap_cochainClass, sqSSet_cochainClass]
  refine cochainClass_eq_of_eq K _ _ ?_
  ext σ
  unfold sqCochain
  split_ifs with hr
  · dsimp only; rw [← steenrodDiag_naturality, evalPair_mapPair]
  · rfl

/-! ### Part 3: Cochain Cup Product and Cartan Formula -/

/-- Simplicial Alexander–Whitney cup product on mod-$2$ cochains. -/
def cupCochain (K : SSet.{0}) {p q : ℕ} (u : K _⦋p⦌ → ZMod 2) (v : K _⦋q⦌ → ZMod 2) :
    K _⦋p + q⦌ → ZMod 2 :=
  fun σ ↦ evalPair u v (steenrodDiag K 0 σ)

/-- Top-degree cochain Steenrod square coincides with the Alexander–Whitney cup square. -/
theorem sqCochain_self (K : SSet.{0}) (p : ℕ) (u : K _⦋p⦌ → ZMod 2) :
    sqCochain K p p u = cupCochain K u u := by
  ext σ
  simp only [sqCochain, le_refl, ↓reduceIte, Nat.sub_self, cupCochain]

private lemma evalOne_subinterval_eq {K : SSet.{0}} {p q r : ℕ} (hr : r = q)
    (v : K _⦋q⦌ → ZMod 2) (σ : K _⦋p + q⦌) :
    evalOne v r (K.map (SimplexCategory.subinterval p r (by omega)).op σ) =
      v (K.map (SimplexCategory.subinterval p q (by omega)).op σ) := by
  cases hr; exact evalOne_same v _

/-- Explicit Alexander–Whitney formula for `cupCochain`. -/
theorem cupCochain_apply (K : SSet.{0}) {p q : ℕ} (u : K _⦋p⦌ → ZMod 2)
    (v : K _⦋q⦌ → ZMod 2) (σ : K _⦋p + q⦌) :
    cupCochain K u v σ =
      u (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
        v (K.map (SimplexCategory.subinterval p q (by omega)).op σ) := by
  rw [cupCochain, steenrodDiag_zero, map_sum]
  rw [Finset.sum_eq_single ⟨p, by omega⟩]
  · simp only [evalPair_single, evalOne_same]
    rw [evalOne_subinterval_eq (Nat.add_sub_cancel_left p q) v σ]
  · intro k _ hk
    simp only [evalPair_single]
    have hne : k.1 ≠ p := fun h ↦ hk (Fin.ext h)
    rw [evalOne_ne u hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `cupCochain` of two cocycles is a cocycle. -/
theorem dCochain_cupCochain (K : SSet.{0}) {p q : ℕ} {u : K _⦋p⦌ → ZMod 2}
    {v : K _⦋q⦌ → ZMod 2} (hu : dCochain u = 0) (hv : dCochain v = 0) :
    dCochain (cupCochain K u v) = 0 := by
  ext σ
  change dCochain (fun τ : K _⦋p + q⦌ ↦ evalPair u v (steenrodDiag K 0 τ)) σ = 0
  rw [dCochain_evalPair_steenrodDiag_zero, evalPair_dPair_of_cocycles hu hv]

/-- Helper: `evalPair u v (steenrodDiag K i s) = 0` whenever `d + i ≠ p + q`. -/
private lemma evalPair_steenrodDiag_eq_zero_of_deg_ne {K : SSet.{0}} {p q d : ℕ}
    (u : K _⦋p⦌ → ZMod 2) (v : K _⦋q⦌ → ZMod 2) {i : ℕ} (s : K _⦋d⦌)
    (hne : d + i ≠ p + q) :
    evalPair u v (steenrodDiag K i s) = 0 := by
  rw [← Finsupp.sum_single (steenrodDiag K i s), Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsm : Finsupp.single x (steenrodDiag K i s x) =
      steenrodDiag K i s x • Finsupp.single x 1 := by simp
  rw [hsm, map_smul, evalPair_single]
  have hdeg := steenrodDiag_support_deg K i s x hx
  by_cases hp : x.p = p
  · have hq : x.q ≠ q := by omega
    simp [evalOne_ne v hq]
  · simp [evalOne_ne u hp]

/-- Helper: `evalQuad u₁ u₂ u₃ u₄ (pairApply K (Δ_a) (Δ_b) z) = 0` when `n₁ + n₂ < 2 * a`. -/
private lemma evalQuad_pairApply_steenrod_eq_zero_left {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2)
    {a b : ℕ} (ha : n₁ + n₂ < 2 * a) (z : Chain₂ K) :
    evalQuad u₁ u₂ u₃ u₄ (pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b) z) = 0 := by
  have h : (evalQuad u₁ u₂ u₃ u₄).comp
      (pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b)) = 0 :=
    linearMap_eq_on_single_pair fun ⟨d₁, d₂, s, t⟩ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, pairApply_single,
        steenrodDiagChain_single, evalQuad_tensor₂₂]
      by_cases hd : d₁ < a
      · rw [steenrodDiag_of_gt K hd s, map_zero, zero_mul]
      · rw [evalPair_steenrodDiag_eq_zero_of_deg_ne u₁ u₂ s (by omega), zero_mul]
  exact LinearMap.congr_fun h z

private lemma evalQuad_pairApply_steenrod_eq_zero_right {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2)
    {a b : ℕ} (hb : n₃ + n₄ < 2 * b) (z : Chain₂ K) :
    evalQuad u₁ u₂ u₃ u₄ (pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b) z) = 0 := by
  have h : (evalQuad u₁ u₂ u₃ u₄).comp
      (pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b)) = 0 :=
    linearMap_eq_on_single_pair fun ⟨d₁, d₂, s, t⟩ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, pairApply_single,
        steenrodDiagChain_single, evalQuad_tensor₂₂]
      by_cases hd : d₂ < b
      · rw [steenrodDiag_of_gt K hd t, map_zero, mul_zero]
      · rw [evalPair_steenrodDiag_eq_zero_of_deg_ne u₃ u₄ t (by omega), mul_zero]
  exact LinearMap.congr_fun h z

private lemma evalQuad_evalFaceSum_succ {K : SSet.{0}} {n₁ n₂ n₃ n₄ m : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2)
    (F : ∀ (L : SSet.{0}) {k : ℕ}, L _⦋k⦌ → Chain₄ L) (σ : K _⦋m + 1⦌) :
    evalQuad u₁ u₂ u₃ u₄ (evalFaceSum F K σ) =
      dCochain (fun τ : K _⦋m⦌ ↦ evalQuad u₁ u₂ u₃ u₄ (F K τ)) σ := by
  rw [evalFaceSum_succ, map_sum, dCochain_apply]

/-- Transport a cochain along a degree equality `h : n₁ = n₂`. -/
private def castCochain {K : SSet.{0}} {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : K _⦋n₁⦌ → ZMod 2) :
    K _⦋n₂⦌ → ZMod 2 :=
  h ▸ u

private lemma castCochain_apply {K : SSet.{0}} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (u : K _⦋n₁⦌ → ZMod 2) (σ : K _⦋n₂⦌) :
    castCochain h u σ = u (h.symm ▸ σ) := by
  cases h; rfl

private lemma dCochain_castCochain {K : SSet.{0}} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {u : K _⦋n₁⦌ → ZMod 2} (hu : dCochain u = 0) :
    dCochain (castCochain h u) = 0 := by
  cases h; exact hu

private lemma cochainClass_castCochain (K : SSet.{0}) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {u : K _⦋n₁⦌ → ZMod 2} (hu : dCochain u = 0) :
    cochainClass K (castCochain h u) (dCochain_castCochain h hu) =
      (h ▸ cochainClass K u hu : ssetModTwoCohomology K n₂) := by
  cases h; rfl

private lemma eqRec_zero_cohom (K : SSet.{0}) {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    (h ▸ (0 : ssetModTwoCohomology K n₁) : ssetModTwoCohomology K n₂) = 0 := by
  cases h; rfl

/-- **Cochain-level Cartan formula** (up to coboundary): for cocycles `u : K _⦋p⦌ → ZMod 2` and
`v : K _⦋q⦌ → ZMod 2`, `sqCochain K k (p + q) (cupCochain K u v)` represents the same cohomology
class as `∑ i ∈ Finset.range (k + 1), (sqCochain K i p u ⌣ sqCochain K (k - i) q v)`. -/
theorem cochainClass_sqCochain_cupCochain (K : SSet.{0}) (p q k : ℕ)
    {u : K _⦋p⦌ → ZMod 2} {v : K _⦋q⦌ → ZMod 2}
    (hu : dCochain u = 0) (hv : dCochain v = 0) :
    cochainClass K (sqCochain K k (p + q) (cupCochain K u v))
        (dCochain_sqCochain K k (p + q) (dCochain_cupCochain K hu hv)) =
      ∑ i ∈ Finset.range (k + 1),
        if h : (p + i) + (q + (k - i)) = p + q + k then
          h ▸ cochainClass K (cupCochain K (sqCochain K i p u) (sqCochain K (k - i) q v))
            (dCochain_cupCochain K (dCochain_sqCochain K i p hu)
              (dCochain_sqCochain K (k - i) q hv))
        else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.sub_zero,
      ↓reduceDIte]
    rw [cochainClass_eq_of_eq K _ (dCochain_cupCochain K hu hv) (sqCochain_zero K (p + q) _)]
    refine cochainClass_eq_of_eq K _ _ ?_
    rw [sqCochain_zero K p u, sqCochain_zero K q v]
  · by_cases hkpq : k ≤ p + q
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨D, _, hD0, hDs⟩ := exists_cartan_homotopy
      let m := p + q - k
      have hdeg : p + q + k = (p + q + k - 1) + 1 := by omega
      have hcartan : ∀ σ : K _⦋p + q + k⦌,
          evalQuad u v u v (cartanF K m σ) + evalQuad u v u v (cartanG K m σ) =
            dCochain (fun τ : K _⦋p + q + k - 1⦌ ↦ evalQuad u v u v (D K m τ)) (hdeg ▸ σ) := by
        intro σ
        set σ' : K _⦋(p + q + k - 1) + 1⦌ := hdeg ▸ σ
        rw [← evalQuad_evalFaceSum_succ u v u v (fun L _ τ ↦ D L m τ) σ']
        have hstep : ∀ j : ℕ,
            evalQuad u v u v (cartanF K j σ) + evalQuad u v u v (cartanG K j σ) =
              evalQuad u v u v (evalFaceSum (fun L _ τ ↦ D L j τ) K σ') := fun j ↦ by
          cases j with
          | zero =>
            have hb := congrArg (evalQuad u v u v) (hD0 K σ')
            rw [map_add, map_add, evalQuad_dQuad_of_cocycle hu hv hu hv, zero_add,
              cartanF_cast 0 hdeg σ, cartanG_cast 0 hdeg σ] at hb
            exact hb.symm
          | succ j' =>
            have hb := congrArg (evalQuad u v u v) (hDs K j' σ')
            rw [map_add, map_add, map_add, map_add, evalQuad_dQuad_of_cocycle hu hv hu hv, zero_add,
              evalQuad_beta₄, add_assoc _ (evalQuad u v u v (D K j' σ')), zmod2_add_self, add_zero,
              cartanF_cast (j' + 1) hdeg σ, cartanG_cast (j' + 1) hdeg σ] at hb
            exact hb.symm
        exact hstep m
      have hLHS : ∀ σ : K _⦋p + q + k⦌,
          evalQuad u v u v (cartanF K m σ) = sqCochain K k (p + q) (cupCochain K u v) σ := by
        intro σ
        rw [cartanF_def, iterDiag_def,
          evalQuad_pairApply_steenrod u v u v 0 0 (Nat.zero_le _) (Nat.zero_le _)]
        simp only [Nat.sub_zero, sqCochain, hkpq, ↓reduceIte, m]
        rfl
      let rhsTerm (i : ℕ) : K _⦋p + q + k⦌ → ZMod 2 :=
        if h : (p + i) + (q + (k - i)) = p + q + k then
          castCochain h (cupCochain K (sqCochain K i p u) (sqCochain K (k - i) q v))
        else 0
      have hrhs_cocycle : ∀ i, dCochain (rhsTerm i) = 0 := fun i ↦ by
        unfold rhsTerm
        split_ifs with h
        · exact dCochain_castCochain h (dCochain_cupCochain K
            (dCochain_sqCochain K i p hu) (dCochain_sqCochain K (k - i) q hv))
        · exact dCochain_zero
      have hRHS : ∀ σ : K _⦋p + q + k⦌,
          evalQuad u v u v (cartanG K m σ) = ∑ i ∈ Finset.range (k + 1), rhsTerm i σ := by
        intro σ
        rw [cartanG_def, map_sum]
        have hterm : ∀ a ∈ Finset.range (m + 1),
            evalQuad u v u v (cartanTerm K a (m - a) σ) =
              evalQuad u u v v (iterDiag K 0 a (m - a) σ) := fun a _ ↦ by
          rw [cartanTerm_def]
          split_ifs
          · rw [evalQuad_tau₂₃]
          · rw [evalQuad_tau₂₃, evalQuad_tau₂]
        rw [Finset.sum_congr rfl hterm]
        let S₁ := (Finset.range (m + 1)).filter (fun a ↦ a ≤ p ∧ m - a ≤ q)
        let S₂ := (Finset.range (k + 1)).filter (fun i ↦ i ≤ p ∧ k - i ≤ q)
        have hS₁ : (∑ a ∈ Finset.range (m + 1), evalQuad u u v v (iterDiag K 0 a (m - a) σ)) =
            ∑ a ∈ S₁, evalQuad u u v v (iterDiag K 0 a (m - a) σ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_
          have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          simp only [S₁, Finset.mem_filter, ha, true_and, not_and_or, not_le] at hnot
          rw [iterDiag_def]
          rcases hnot with hpa | hqb
          · exact evalQuad_pairApply_steenrod_eq_zero_left u u v v (by omega) _
          · exact evalQuad_pairApply_steenrod_eq_zero_right u u v v (by omega) _
        have hS₂ : (∑ i ∈ Finset.range (k + 1), rhsTerm i σ) = ∑ i ∈ S₂, rhsTerm i σ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          simp only [S₂, Finset.mem_filter, hi, true_and, not_and_or, not_le] at hnot
          unfold rhsTerm
          split_ifs with h
          · rw [castCochain_apply, cupCochain_apply]
            rcases hnot with hpi | hqi
            · rw [sqCochain_of_gt K hpi u]; simp
            · rw [sqCochain_of_gt K hqi v]; simp
          · rfl
        rw [hS₁, hS₂]
        refine Finset.sum_nbij (fun a ↦ p - a) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range] at ha ⊢
          omega
        · intro a₁ ha₁ a₂ ha₂ heq'
          simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
          dsimp only at heq'
          omega
        · intro i hi
          simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_range] at hi
          refine ⟨p - i, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_range]
          omega
        · intro a ha
          simp only [S₁, Finset.mem_filter, Finset.mem_range] at ha
          have hi_le_p : p - a ≤ p := Nat.sub_le p a
          have hki_le_q : k - (p - a) ≤ q := by omega
          have heq_deg : (p + (p - a)) + (q + (k - (p - a))) = p + q + k := by omega
          have hp_eq : p + p - a = p + (p - a) := by omega
          have hq_eq : q + q - (m - a) = q + (k - (p - a)) := by omega
          have ha_eq : p - (p - a) = a := by omega
          have hb_eq : q - (k - (p - a)) = m - a := by omega
          simp only [rhsTerm, heq_deg, ↓reduceDIte, castCochain_apply]
          rw [iterDiag_def, evalQuad_pairApply_steenrod u u v v a (m - a) (by omega) (by omega),
            cupCochain, steenrodDiag_cast 0 heq_deg.symm σ]
          have htrans : ∀ (n₁ n₂ : ℕ) (hn₁ : p + p - a = n₁) (hn₂ : q + q - (m - a) = n₂)
              (f₁ : K _⦋n₁⦌ → ZMod 2) (f₂ : K _⦋n₂⦌ → ZMod 2)
              (hf₁ : ∀ s : K _⦋p + p - a⦌, evalPair u u (steenrodDiag K a s) = f₁ (hn₁ ▸ s))
              (hf₂ : ∀ t : K _⦋q + q - (m - a)⦌,
                evalPair v v (steenrodDiag K (m - a) t) = f₂ (hn₂ ▸ t)),
              evalPair (fun s : K _⦋p + p - a⦌ ↦ evalPair u u (steenrodDiag K a s))
                (fun t : K _⦋q + q - (m - a)⦌ ↦ evalPair v v (steenrodDiag K (m - a) t))
                (steenrodDiag K 0 σ) =
              evalPair f₁ f₂ (steenrodDiag K 0 σ) := by
            intro n₁ n₂ hn₁ hn₂ f₁ f₂ hf₁ hf₂
            cases hn₁; cases hn₂
            have h1 : (fun s ↦ evalPair u u (steenrodDiag K a s)) = f₁ := funext hf₁
            have h2 : (fun t ↦ evalPair v v (steenrodDiag K (m - a) t)) = f₂ := funext hf₂
            rw [h1, h2]
          refine htrans (p + (p - a)) (q + (k - (p - a))) hp_eq hq_eq
            (sqCochain K (p - a) p u) (sqCochain K (k - (p - a)) q v) ?_ ?_
          · intro s
            simp only [sqCochain, hi_le_p, ↓reduceIte, ha_eq]
            exact (steenrodDiag_cast a hp_eq s ▸ rfl)
          · intro t
            simp only [sqCochain, hki_le_q, ↓reduceIte, hb_eq]
            exact (steenrodDiag_cast (m - a) hq_eq t ▸ rfl)
      have hsum_cocycle : dCochain (∑ i ∈ Finset.range (k + 1), rhsTerm i) = 0 :=
        dCochain_of_sum _ rhsTerm hrhs_cocycle
      have hcls_eq : cochainClass K (sqCochain K k (p + q) (cupCochain K u v))
            (dCochain_sqCochain K k (p + q) (dCochain_cupCochain K hu hv)) =
          cochainClass K (∑ i ∈ Finset.range (k + 1), rhsTerm i) hsum_cocycle := by
        refine cochainClass_eq_of_add_eq_dCochain_cast K hdeg _ _
          (fun τ ↦ evalQuad u v u v (D K m τ)) fun σ ↦ ?_
        simp only [Finset.sum_apply, ← hLHS σ, ← hRHS σ]
        exact hcartan σ
      rw [hcls_eq, cochainClass_sum_all K _ rhsTerm hrhs_cocycle hsum_cocycle]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold rhsTerm
      split_ifs with h
      · exact cochainClass_castCochain K h _
      · exact cochainClass_zero K (p + q + k)
    · have hgt : p + q < k := by omega
      rw [cochainClass_eq_of_eq K _ dCochain_zero (sqCochain_of_gt K hgt _), cochainClass_zero]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      split_ifs with h
      · by_cases hip : p < i
        · have h0 : cupCochain K (sqCochain K i p u) (sqCochain K (k - i) q v) = 0 := by
            ext σ; rw [cupCochain_apply, sqCochain_of_gt K hip u]; simp
          rw [cochainClass_eq_of_eq K _ dCochain_zero h0, cochainClass_zero, eqRec_zero_cohom]
        · have hqi : q < k - i := by omega
          have h0 : cupCochain K (sqCochain K i p u) (sqCochain K (k - i) q v) = 0 := by
            ext σ; rw [cupCochain_apply, sqCochain_of_gt K hqi v]; simp
          rw [cochainClass_eq_of_eq K _ dCochain_zero h0, cochainClass_zero, eqRec_zero_cohom]
      · rfl

/-! ### Part 4: Graded Mod-$2$ Adem Relations on Simplicial Sets -/

/-- The `GradedSqModule` structure on `ssetModTwoCohomology K` induced by `sqSSet`. -/
def ssetGradedSqModule (K : SSet.{0}) : GradedSqModule (ssetModTwoCohomology K) where
  sq r n := sqSSet K r n

/-- Evaluation of `(ssetGradedSqModule K).sq` coincides with `sqSSet K`. -/
@[simp]
theorem ssetGradedSqModule_sq (K : SSet.{0}) (r n : ℕ) :
    (ssetGradedSqModule K).sq r n = sqSSet K r n := by rfl

/-- Pairing off-diagonal terms `(a, b)` and `(b, a)` in a sum over `Finset.range (S + 1)`. -/
private lemma sum_range_split_diag {M : Type*} [AddCommGroup M] (S : ℕ) (F : ℕ → ℕ → M) :
    (∑ a ∈ Finset.range (S + 1), F a (S - a)) =
      (if Even S then F (S / 2) (S / 2) else 0) +
        ∑ a ∈ (Finset.range (S + 1)).filter (fun a ↦ a < S - a),
          (F a (S - a) + F (S - a) a) := by
  let L := (Finset.range (S + 1)).filter (fun a ↦ a < S - a)
  let R := (Finset.range (S + 1)).filter (fun a ↦ S - a < a)
  let D := (Finset.range (S + 1)).filter (fun a ↦ a = S - a)
  have hpart : Finset.range (S + 1) = D ∪ (L ∪ R) := by
    ext a
    simp only [D, L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ha
      rcases lt_trichotomy a (S - a) with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨ha, hlt⟩)
      · exact Or.inl ⟨ha, heq⟩
      · exact Or.inr (Or.inr ⟨ha, hgt⟩)
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hLR : Disjoint L R := Finset.disjoint_left.mpr fun a hL hR ↦ by
    simp only [L, R, Finset.mem_filter] at hL hR; omega
  have hDLR : Disjoint D (L ∪ R) := Finset.disjoint_left.mpr fun a hD hLR' ↦ by
    simp only [D, L, R, Finset.mem_union, Finset.mem_filter] at hD hLR'
    rcases hLR' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hDsum : (∑ a ∈ D, F a (S - a)) = if Even S then F (S / 2) (S / 2) else 0 := by
    by_cases he : Even S
    · rw [ite_eq_left he]
      have hD : D = {S / 2} := by
        ext a; simp only [D, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        obtain ⟨k, rfl⟩ := he; omega
      rw [hD, Finset.sum_singleton]
      have hsub : S - S / 2 = S / 2 := by obtain ⟨k, rfl⟩ := he; omega
      rw [hsub]
    · rw [ite_eq_right he]
      have hD : D = ∅ := by
        ext a; simp only [D, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        intro ⟨_, heq⟩; exact he ⟨a, by omega⟩
      rw [hD, Finset.sum_empty]
  have hRsum : (∑ a ∈ R, F a (S - a)) = ∑ a ∈ L, F (S - a) a := by
    symm
    refine Finset.sum_nbij (fun a ↦ S - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [L, R, Finset.mem_filter, Finset.mem_range] at ha ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_coe, L, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      dsimp only at heq; omega
    · intro b hb
      simp only [Finset.mem_coe, R, Finset.mem_filter, Finset.mem_range] at hb
      refine ⟨S - b, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, L, Finset.mem_filter, Finset.mem_range]; omega
    · intro a ha
      simp only [L, Finset.mem_filter, Finset.mem_range] at ha
      have : S - (S - a) = a := by omega
      rw [this]
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hDLR, Finset.sum_union hLR, hDsum, hRsum, ← Finset.sum_add_distrib]

private lemma castTarget_eq_eqRec {K : SSet.{0}} {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (L : ssetModTwoCohomology K n →ₗ[ZMod 2] ssetModTwoCohomology K m₁)
    (x : ssetModTwoCohomology K n) :
    (h ▸ L x : ssetModTwoCohomology K m₂) = GradedSqModule.castTarget h L x := by
  cases h; rfl

/-- Symmetric diagonal identity `ademSymmSum (ssetGradedSqModule K) n d p α =
ademSymmSum (ssetGradedSqModule K) n d q α` for any simplicial set `K : SSet.{0}`. -/
theorem sqSSet_ademSymmSum_symm (K : SSet.{0}) (n d p q : ℕ)
    (α : ssetModTwoCohomology K n) (hd : d ≤ 3 * n) (hpq : p + q = 3 * n - d) :
    ademSymmSum (ssetGradedSqModule K) n d p α =
      ademSymmSum (ssetGradedSqModule K) n d q α := by
  by_cases hM0 : n + d = 0
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    rw [hp0, hq0]
  · obtain ⟨u, hu, rfl⟩ := exists_cochainClass_eq K n α
    have hdegM : n + d = (n + d - 1) + 1 := by omega
    have hpsi_eq : ∀ (p' q' : ℕ) (hpq' : p' + q' = 3 * n - d),
        ∃ (f : K _⦋n + d⦌ → ZMod 2) (hf : dCochain f = 0)
          (h : K _⦋n + d - 1⦌ → ZMod 2),
          cochainClass K f hf = ademSymmSum (ssetGradedSqModule K) n d p' (cochainClass K u hu) ∧
          ∀ σ : K _⦋n + d⦌,
            evalQuad u u u u (ademPsi K p' q' σ) + f σ = dCochain h (hdegM ▸ σ) := by
      intro p' q' hpq'
      let termCoch (r : ℕ) : K _⦋n + d⦌ → ZMod 2 :=
        if h : d ≤ n + 2 * r ∧ r ≤ d ∧ p' ≤ 2 * (n - r) then
          ((Nat.choose (n - r) (2 * (n - r) - p') : ℕ) : ZMod 2) •
            castCochain (by omega : (n + r) + (d - r) = n + d)
              (sqCochain K (d - r) (n + r) (sqCochain K r n u))
        else 0
      have hterm_cocycle : ∀ r, dCochain (termCoch r) = 0 := fun r ↦ by
        unfold termCoch
        split_ifs with h
        · rw [dCochain_smul,
            dCochain_castCochain (by omega : (n + r) + (d - r) = n + d)
              (dCochain_sqCochain K (d - r) (n + r) (dCochain_sqCochain K r n hu)),
            smul_zero]
        · exact dCochain_zero
      let f : K _⦋n + d⦌ → ZMod 2 := ∑ r ∈ Finset.range (n + 1), termCoch r
      have hf : dCochain f = 0 := dCochain_of_sum _ termCoch hterm_cocycle
      have hf_cls : cochainClass K f hf =
          ademSymmSum (ssetGradedSqModule K) n d p' (cochainClass K u hu) := by
        rw [cochainClass_sum_all K _ termCoch hterm_cocycle hf, ademSymmSum_def]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        unfold termCoch
        split_ifs with h
        · have h1 := dCochain_sqCochain K r n hu
          have h2 := dCochain_sqCochain K (d - r) (n + r) h1
          have h3 := dCochain_castCochain (by omega : (n + r) + (d - r) = n + d) h2
          rw [cochainClass_smul K _ h3, cochainClass_castCochain K _ h2,
            ← sqSSet_cochainClass K (d - r) (n + r) h1, ← sqSSet_cochainClass K r n hu,
            castTarget_eq_eqRec]
          rfl
        · exact cochainClass_zero K (n + d)
      let offTerm (c a : ℕ) : K _⦋n + d - 1⦌ → ZMod 2 :=
        if a ≤ n ∧ p' + q' - c - a ≤ n then
          fun τ ↦
            ((Nat.choose a (q' - c) * Nat.choose (p' + q' - c - a) (q' - c) : ℕ) : ZMod 2) *
              evalPair (fun s : K _⦋2 * n - a⦌ ↦ evalPair u u (steenrodDiag K a s))
                (fun t : K _⦋2 * n - (p' + q' - c - a)⦌ ↦
                  evalPair u u (steenrodDiag K (p' + q' - c - a) t))
                (steenrodDiag K (c + 1) τ)
        else 0
      let h : K _⦋n + d - 1⦌ → ZMod 2 := fun τ ↦
        ∑ c ∈ Finset.range (q' + 1),
          ∑ a ∈ (Finset.range (p' + q' - c + 1)).filter (fun a ↦ a < p' + q' - c - a),
            offTerm c a τ
      refine ⟨f, hf, h, hf_cls, fun σ ↦ ?_⟩
      have hpsi_val : evalQuad u u u u (ademPsi K p' q' σ) =
          ∑ c ∈ Finset.range (q' + 1), ∑ a ∈ Finset.range (p' + q' - c + 1),
            ((Nat.choose a (q' - c) * Nat.choose (p' + q' - c - a) (q' - c) : ℕ) : ZMod 2) *
              evalQuad u u u u (iterDiag K c a (p' + q' - c - a) σ) := by
        rw [ademPsi_def]
        simp only [map_sum, evalQuad_ademCoeffOp_diag]
      have hsplit : ∀ c ∈ Finset.range (q' + 1),
          (∑ a ∈ Finset.range (p' + q' - c + 1),
            ((Nat.choose a (q' - c) * Nat.choose (p' + q' - c - a) (q' - c) : ℕ) : ZMod 2) *
              evalQuad u u u u (iterDiag K c a (p' + q' - c - a) σ)) =
          (if Even (p' + q' - c) then
            ((Nat.choose ((p' + q' - c) / 2) (q' - c) : ℕ) : ZMod 2) *
              evalQuad u u u u (iterDiag K c ((p' + q' - c) / 2) ((p' + q' - c) / 2) σ)
          else 0) +
          ∑ a ∈ (Finset.range (p' + q' - c + 1)).filter (fun a ↦ a < p' + q' - c - a),
            dCochain (offTerm c a) (hdegM ▸ σ) := by
        intro c hc
        have hsp := sum_range_split_diag (M := ZMod 2) (p' + q' - c)
          (fun a b ↦ ((Nat.choose a (q' - c) * Nat.choose b (q' - c) : ℕ) : ZMod 2) *
            evalQuad u u u u (iterDiag K c a b σ))
        rw [hsp]
        congr 1
        · split_ifs with he
          · congr 1
            rw [Nat.cast_mul]
            rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
              ((Nat.choose ((p' + q' - c) / 2) (q' - c) : ℕ) : ZMod 2) with hz | hz <;> simp [hz]
          · rfl
        · refine Finset.sum_congr rfl fun a ha ↦ ?_
          set b := p' + q' - c - a
          unfold offTerm
          by_cases hab : a ≤ n ∧ b ≤ n
          · rw [ite_eq_left hab]
            have hua : dCochain (fun s : K _⦋2 * n - a⦌ ↦ evalPair u u (steenrodDiag K a s)) =
                0 := by
              have hsq := dCochain_sqCochain K (n - a) n hu
              have heq_a : n + (n - a) = 2 * n - a := by omega
              have hsub_a : n - (n - a) = a := by omega
              have hc' := dCochain_castCochain heq_a hsq
              have hfun : castCochain heq_a (sqCochain K (n - a) n u) =
                  fun s : K _⦋2 * n - a⦌ ↦ evalPair u u (steenrodDiag K a s) := by
                ext s; rw [castCochain_apply]
                simp only [sqCochain, Nat.sub_le, ↓reduceIte, hsub_a]
                exact (steenrodDiag_cast a heq_a.symm s ▸ rfl)
              rwa [hfun] at hc'
            have hub : dCochain (fun t : K _⦋2 * n - b⦌ ↦ evalPair u u (steenrodDiag K b t)) =
                0 := by
              have hsq := dCochain_sqCochain K (n - b) n hu
              have heq_b : n + (n - b) = 2 * n - b := by omega
              have hsub_b : n - (n - b) = b := by omega
              have hc' := dCochain_castCochain heq_b hsq
              have hfun : castCochain heq_b (sqCochain K (n - b) n u) =
                  fun t : K _⦋2 * n - b⦌ ↦ evalPair u u (steenrodDiag K b t) := by
                ext t; rw [castCochain_apply]
                simp only [sqCochain, Nat.sub_le, ↓reduceIte, hsub_b]
                exact (steenrodDiag_cast b heq_b.symm t ▸ rfl)
              rwa [hfun] at hc'
            have hmul_d : dCochain (fun τ ↦
                ((Nat.choose a (q' - c) * Nat.choose b (q' - c) : ℕ) : ZMod 2) *
                  evalPair (fun s : K _⦋2 * n - a⦌ ↦ evalPair u u (steenrodDiag K a s))
                    (fun t : K _⦋2 * n - b⦌ ↦ evalPair u u (steenrodDiag K b t))
                    (steenrodDiag K (c + 1) τ)) (hdegM ▸ σ) =
                ((Nat.choose a (q' - c) * Nat.choose b (q' - c) : ℕ) : ZMod 2) *
                  dCochain (fun τ ↦
                    evalPair (fun s : K _⦋2 * n - a⦌ ↦ evalPair u u (steenrodDiag K a s))
                      (fun t : K _⦋2 * n - b⦌ ↦ evalPair u u (steenrodDiag K b t))
                      (steenrodDiag K (c + 1) τ)) (hdegM ▸ σ) := by
              simp [dCochain_apply, Finset.mul_sum]
            rw [hmul_d, dCochain_evalPair_steenrodDiag_succ,
              evalPair_dPair_of_cocycles hua hub, zero_add, steenrodDiag_cast c hdegM σ, mul_add]
            have hsym_coeff : Nat.choose b (q' - c) * Nat.choose a (q' - c) =
                Nat.choose a (q' - c) * Nat.choose b (q' - c) := Nat.mul_comm _ _
            rw [hsym_coeff]
            have h2n : n + n = 2 * n := by omega
            have hpair : ∀ (x y : ℕ) (hx : x ≤ n) (hy : y ≤ n),
                evalQuad u u u u (iterDiag K c x y σ) =
                  evalPair (fun s : K _⦋2 * n - x⦌ ↦ evalPair u u (steenrodDiag K x s))
                    (fun t : K _⦋2 * n - y⦌ ↦ evalPair u u (steenrodDiag K y t))
                    (steenrodDiag K c σ) := fun x y hx hy ↦ by
              rw [iterDiag_def, evalQuad_pairApply_steenrod u u u u x y (by omega) (by omega)]
              have hcast : ∀ (m₁ m₂ : ℕ) (hm₁ : n + n - x = m₁) (hm₂ : n + n - y = m₂),
                  evalPair (fun s : K _⦋n + n - x⦌ ↦ evalPair u u (steenrodDiag K x s))
                    (fun t : K _⦋n + n - y⦌ ↦ evalPair u u (steenrodDiag K y t))
                    (steenrodDiag K c σ) =
                  evalPair (fun s : K _⦋m₁⦌ ↦ evalPair u u (steenrodDiag K x s))
                    (fun t : K _⦋m₂⦌ ↦ evalPair u u (steenrodDiag K y t))
                    (steenrodDiag K c σ) := by
                intro m₁ m₂ hm₁ hm₂; cases hm₁; cases hm₂; rfl
              exact hcast (2 * n - x) (2 * n - y) (by omega) (by omega)
            rw [hpair a b hab.1 hab.2, hpair b a hab.2 hab.1]
          · rw [ite_eq_right hab, dCochain_zero, Pi.zero_apply]
            rw [not_and_or, not_le, not_le] at hab
            rw [iterDiag_def, iterDiag_def]
            rcases hab with hna | hnb
            · rw [evalQuad_pairApply_steenrod_eq_zero_left u u u u (by omega),
                evalQuad_pairApply_steenrod_eq_zero_right u u u u (by omega),
                mul_zero, mul_zero, add_zero]
            · rw [evalQuad_pairApply_steenrod_eq_zero_right u u u u (by omega),
                evalQuad_pairApply_steenrod_eq_zero_left u u u u (by omega),
                mul_zero, mul_zero, add_zero]
      have hdiag_sum :
          (∑ c ∈ Finset.range (q' + 1),
            if Even (p' + q' - c) then
              ((Nat.choose ((p' + q' - c) / 2) (q' - c) : ℕ) : ZMod 2) *
                evalQuad u u u u (iterDiag K c ((p' + q' - c) / 2) ((p' + q' - c) / 2) σ)
            else 0) = f σ := by
        simp only [f, Finset.sum_apply]
        let Sc := (Finset.range (q' + 1)).filter (fun c ↦
          Even (p' + q' - c) ∧ (p' + q' - c) / 2 ≤ n ∧ c ≤ 2 * n - (p' + q' - c) / 2)
        let Sr := (Finset.range (n + 1)).filter (fun r ↦
          d ≤ n + 2 * r ∧ r ≤ d ∧ p' ≤ 2 * (n - r))
        have hSc : (∑ c ∈ Finset.range (q' + 1),
              if Even (p' + q' - c) then
                ((Nat.choose ((p' + q' - c) / 2) (q' - c) : ℕ) : ZMod 2) *
                  evalQuad u u u u (iterDiag K c ((p' + q' - c) / 2) ((p' + q' - c) / 2) σ)
              else 0) =
            ∑ c ∈ Sc,
              ((Nat.choose ((p' + q' - c) / 2) (q' - c) : ℕ) : ZMod 2) *
                evalQuad u u u u (iterDiag K c ((p' + q' - c) / 2) ((p' + q' - c) / 2) σ) := by
          have hsub : Sc ⊆ Finset.range (q' + 1) := Finset.filter_subset _ _
          refine (Finset.sum_subset hsub ?_).symm.trans (Finset.sum_congr rfl fun c hc ↦ ?_)
          · intro c hc hnot
            split_ifs with he
            · simp only [Sc, Finset.mem_filter, hc, true_and, he, not_and_or, not_le] at hnot
              rw [iterDiag_def]
              rcases hnot with hgt | hgt
              · rw [evalQuad_pairApply_steenrod_eq_zero_left u u u u (by omega), mul_zero]
              · by_cases ha : (p' + q' - c) / 2 ≤ n
                · rw [evalQuad_pairApply_steenrod u u u u _ _ (by omega) (by omega)]
                  have hcm : n + d < c := by
                    have hcq : c ≤ q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
                    omega
                  rw [steenrodDiag_of_gt K hcm σ, map_zero, mul_zero]
                · rw [evalQuad_pairApply_steenrod_eq_zero_left u u u u (by omega), mul_zero]
            · rfl
          · exact ite_eq_left (Finset.mem_filter.mp hc).2.1
        have hSr : (∑ r ∈ Finset.range (n + 1), termCoch r σ) = ∑ r ∈ Sr, termCoch r σ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
          simp only [Sr, Finset.mem_filter, hr, true_and] at hnot
          simp [termCoch, hnot]
        rw [hSc, hSr]
        refine Finset.sum_nbij (fun c ↦ n - (p' + q' - c) / 2) ?_ ?_ ?_ ?_
        · intro c hc
          have ⟨hcq, ⟨k, hk⟩, hkn, hcle⟩ := (Finset.mem_filter.mp hc)
          have hcq' : c ≤ q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcq)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, by omega, by omega⟩
        · intro c₁ hc₁ c₂ hc₂ heq
          have ⟨hcq₁, ⟨k₁, hk₁⟩, hkn₁, _⟩ := (Finset.mem_filter.mp hc₁)
          have ⟨hcq₂, ⟨k₂, hk₂⟩, hkn₂, _⟩ := (Finset.mem_filter.mp hc₂)
          have hcq₁' : c₁ ≤ q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcq₁)
          have hcq₂' : c₂ ≤ q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcq₂)
          dsimp only at heq
          omega
        · intro r hr
          have ⟨hrn, h1, h2, h3⟩ := Finset.mem_filter.mp hr
          have hrn' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrn)
          refine ⟨n + 2 * r - d, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              ⟨n - r, by omega⟩, by omega, by omega⟩
          · dsimp only; omega
        · intro c hc
          have ⟨hcq, ⟨a, ha⟩, han, hcle⟩ := Finset.mem_filter.mp hc
          have hcq' : c ≤ q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcq)
          have ha_eq : (p' + q' - c) / 2 = a := by omega
          let r := n - a
          have hr_cond : d ≤ n + 2 * r ∧ r ≤ d ∧ p' ≤ 2 * (n - r) := by omega
          have hnr : n - r = a := by omega
          have hqc : q' - c = 2 * (n - r) - p' := by omega
          have hca : (n + r) - (d - r) = c := by omega
          have hdeg_r : (n + r) + (d - r) = n + d := by omega
          have h2n_eq : n + n - a = n + r := by omega
          rw [ha_eq]
          change _ = termCoch r σ
          have hterm_eq : termCoch r σ =
              ((Nat.choose (n - r) (2 * (n - r) - p') : ℕ) : ZMod 2) *
                sqCochain K (d - r) (n + r) (sqCochain K r n u) (hdeg_r.symm ▸ σ) := by
            simp [termCoch, hr_cond, castCochain_apply]
          rw [hterm_eq, hqc, hnr]
          congr 1
          rw [iterDiag_def, evalQuad_pairApply_steenrod u u u u a a (by omega) (by omega)]
          simp only [sqCochain, show d - r ≤ n + r by omega, ↓reduceIte, hca]
          rw [steenrodDiag_cast c hdeg_r.symm σ]
          have htrans : ∀ (m₁ : ℕ) (hm₁ : n + n - a = m₁)
              (g : K _⦋m₁⦌ → ZMod 2)
              (hg : ∀ s : K _⦋n + n - a⦌, evalPair u u (steenrodDiag K a s) = g (hm₁ ▸ s)),
              evalPair (fun s : K _⦋n + n - a⦌ ↦ evalPair u u (steenrodDiag K a s))
                (fun s : K _⦋n + n - a⦌ ↦ evalPair u u (steenrodDiag K a s))
                (steenrodDiag K c σ) =
              evalPair g g (steenrodDiag K c σ) := by
            intro m₁ hm₁ g hg
            cases hm₁
            have h1 : (fun s ↦ evalPair u u (steenrodDiag K a s)) = g := funext hg
            rw [h1]
          refine htrans (n + r) h2n_eq (sqCochain K r n u) fun s ↦ ?_
          simp only [sqCochain, show r ≤ n by omega, ↓reduceIte, hnr]
          exact (steenrodDiag_cast a h2n_eq s ▸ rfl)
      have hd_h : dCochain h (hdegM ▸ σ) =
          ∑ c ∈ Finset.range (q' + 1),
            ∑ a ∈ (Finset.range (p' + q' - c + 1)).filter (fun a ↦ a < p' + q' - c - a),
              dCochain (offTerm c a) (hdegM ▸ σ) := by
        simp only [h, dCochain_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
      rw [hpsi_val, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hdiag_sum, ← hd_h,
        add_comm (f σ), add_assoc, zmod2_add_self, add_zero]
    obtain ⟨f₁, hf₁, h₁, hcls₁, hdiff₁⟩ := hpsi_eq p q hpq
    obtain ⟨f₂, hf₂, h₂, hcls₂, hdiff₂⟩ := hpsi_eq q p (by omega)
    obtain ⟨D, _, hD⟩ := exists_adem_homotopy
    have hv4_gen : ∀ (p₀ q₀ : ℕ) {m₀ : ℕ} (τ : K _⦋m₀⦌),
        evalQuad u u u u (v4BdryTerm D K p₀ q₀ τ) = 0 := fun p₀ q₀ _ τ ↦ by
      rw [v4BdryTerm_def, map_add]
      cases p₀ <;> cases q₀ <;> simp [evalQuad_alpha₄, evalQuad_beta₄, zmod2_add_self]
    have hD_eval : ∀ σ : K _⦋n + d⦌,
        evalQuad u u u u (ademPsi K p q σ) + evalQuad u u u u (ademPsi K q p σ) =
          dCochain (fun τ : K _⦋n + d - 1⦌ ↦ evalQuad u u u u (D K p q τ)) (hdegM ▸ σ) := by
      intro σ
      set σ' : K _⦋(n + d - 1) + 1⦌ := hdegM ▸ σ
      have hb := congrArg (evalQuad u u u u) (hD K p q σ')
      rw [map_add, map_add, map_add, evalQuad_dQuad_of_cocycle hu hu hu hu, zero_add,
        hv4_gen p q σ', add_zero, ademPsi'_def, evalQuad_tau₂₃, ademPsi_cast p q hdegM σ,
        ademPsi_cast q p hdegM σ,
        evalQuad_evalFaceSum_succ u u u u (fun L _ τ ↦ D L p q τ) σ'] at hb
      exact hb.symm
    rw [← hcls₁, ← hcls₂]
    refine cochainClass_eq_of_add_eq_dCochain_cast K hdegM hf₁ hf₂
      (fun τ ↦ h₁ τ + h₂ τ + evalQuad u u u u (D K p q τ)) fun σ ↦ ?_
    have hd_sum : dCochain (fun τ ↦ h₁ τ + h₂ τ + evalQuad u u u u (D K p q τ)) (hdegM ▸ σ) =
        dCochain h₁ (hdegM ▸ σ) + dCochain h₂ (hdegM ▸ σ) +
          dCochain (fun τ ↦ evalQuad u u u u (D K p q τ)) (hdegM ▸ σ) := by
      simp [dCochain_apply, Finset.sum_add_distrib]
    rw [hd_sum, ← hdiff₁ σ, ← hdiff₂ σ, ← hD_eval σ]
    set x := evalQuad u u u u (ademPsi K p q σ)
    set y := evalQuad u u u u (ademPsi K q p σ)
    calc f₁ σ + f₂ σ = f₁ σ + f₂ σ + (x + x) + (y + y) := by
            rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      _ = (x + f₁ σ) + (y + f₂ σ) + (x + y) := by ring

/-- **Graded mod-$2$ Adem relations on any simplicial set `K : SSet.{0}`**. -/
theorem ssetGradedSqModule_satisfiesGradedAdem (K : SSet.{0}) :
    (ssetGradedSqModule K).SatisfiesGradedAdem :=
  satisfiesGradedAdem_of_ademSymmSum_symm (ssetGradedSqModule K)
    (fun n ↦ LinearMap.ext (sqSSet_zero K n))
    (fun _ _ h ↦ LinearMap.ext (sqSSet_of_gt K h))
    (fun n d p q α hd hpq ↦ sqSSet_ademSymmSum_symm K n d p q α hd hpq)

end PaperLib.AlgebraicTopology.SteenrodAlgebra
