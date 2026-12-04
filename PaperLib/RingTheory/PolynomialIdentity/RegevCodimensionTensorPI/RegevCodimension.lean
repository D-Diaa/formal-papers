/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PolynomialIdentity.RegevCodimensionTensorPI.MultilinearCodimension

import PaperLib.Algebra.PolynomialIdentity.StandardIdentity
import PaperLib.Order.UpperLower.Dilworth
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Regev's Exponential Codimension Bound and Tensor Products of PI-Algebras

This module proves the Dilworth chain-partition bound on permutations avoiding decreasing
subsequences of length `d`, the Latyshev--Regev exponential codimension upper bound
`c_n(A) ≤ (d - 1) ^ (2 * n)` for unital and non-unital `PI`-algebras over fields, the
submultiplicativity of multilinear codimensions under tensor products, and Regev's theorem that
the tensor product of two `PI`-algebras over a field is again a `PI`-algebra.

All results are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RingTheory.PolynomialIdentity.AvoidsDecSubseq`,
  `PaperLib.RingTheory.PolynomialIdentity.avoidsDecSubseq_def`,
  `PaperLib.RingTheory.PolynomialIdentity.avoidsDecSubseq_iff`,
  `PaperLib.RingTheory.PolynomialIdentity.instDecidableAvoidsDecSubseq`: permutations avoiding a
  decreasing subsequence of length `d` and their decidability instance.

## Main results

* `PaperLib.RingTheory.PolynomialIdentity.card_avoidsDecSubseq_le_via_dilworth`: the
  `(d - 1) ^ (2 * n)` upper bound on permutations avoiding decreasing subsequences of length `d`
  via Dilworth's chain-partition theorem.
* `PaperLib.RingTheory.PolynomialIdentity.multilinearCodimension_piAlgebra_expUpperBound`,
  `PaperLib.RingTheory.PolynomialIdentity.codim_le_pow_of_multilinearPoly`,
  `PaperLib.RingTheory.PolynomialIdentity.exists_expBound_unitalCodim_of_isPI`: Latyshev--Regev
  exponential upper bounds for unital and ordinary codimensions.
* `PaperLib.RingTheory.PolynomialIdentity.unitalCodim_tensorProduct_le`,
  `PaperLib.RingTheory.PolynomialIdentity.codim_tensorProduct_le`,
  `PaperLib.RingTheory.PolynomialIdentity.regevTheorem_tensorProduct_piAlgebras_isPI`:
  tensor-product submultiplicativity of codimensions and Regev's tensor-product theorem for
  `PI`-algebras.

## References

* R. P. Dilworth, *A decomposition theorem for partially ordered sets*, Ann. of Math. (2) **51**
  (1950), 161--166, doi:10.2307/1969503.
* A. Giambruno and M. Zaicev, *Polynomial Identities and Asymptotic Methods*, Mathematical Surveys
  and Monographs **122**, Amer. Math. Soc., Providence, RI, 2005, ISBN 0-8218-3829-6.
* V. N. Latyshev, *On Regev's theorem on identities in a tensor product of PI-algebras*,
  Uspekhi Mat. Nauk **27** (1972), no. 4 (166), 213--214.
* A. Regev, *Existence of identities in $A \otimes B$*, Israel J. Math. **11** (1972), 131--152,
  doi:10.1007/BF02762615.

## Tags

PI-algebra, codimension, Dilworth theorem, Latyshev-Regev bound, tensor product, Regev theorem
-/

public section

namespace PaperLib.RingTheory.PolynomialIdentity

open scoped TensorProduct

/-! ### 1. Good permutations and Dilworth chain-partition bound -/

section DilworthBound

/-- A permutation `π : Equiv.Perm (Fin n)` avoids a decreasing subsequence of length `d` if there
is no strictly increasing index map `g : Fin d → Fin n` such that `π ∘ g` is strictly
decreasing. -/
def AvoidsDecSubseq {d n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ g : Fin d → Fin n, StrictMono g ∧ StrictAnti (π ∘ g)

/-- Definitional formula for `AvoidsDecSubseq`. -/
theorem avoidsDecSubseq_def {d n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsDecSubseq (d := d) π =
      (¬ ∃ g : Fin d → Fin n, StrictMono g ∧ StrictAnti (π ∘ g)) := by rfl

/-- Characterization of `AvoidsDecSubseq`. -/
theorem avoidsDecSubseq_iff {d n : ℕ} {π : Equiv.Perm (Fin n)} :
    AvoidsDecSubseq (d := d) π ↔
      ¬ ∃ g : Fin d → Fin n, StrictMono g ∧ StrictAnti (π ∘ g) := by rfl

/-- Computable decidability of `AvoidsDecSubseq` on finite permutations. -/
instance instDecidableAvoidsDecSubseq {d n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (AvoidsDecSubseq (d := d) π) :=
  decidable_of_iff
    (¬ ∃ g : Fin d → Fin n,
      (∀ i j : Fin d, i < j → g i < g j) ∧ (∀ i j : Fin d, i < j → π (g j) < π (g i)))
    (by
      rw [avoidsDecSubseq_iff]
      refine not_congr (exists_congr fun g ↦ and_congr ?_ ?_)
      · exact ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩
      · exact ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩)

private structure PermPoset {n : ℕ} (_π : Equiv.Perm (Fin n)) where
  val : Fin n
  deriving DecidableEq

private instance instPartialOrderPermPoset {n : ℕ} (π : Equiv.Perm (Fin n)) :
    PartialOrder (PermPoset π) where
  le x y := x.val ≤ y.val ∧ π x.val ≤ π y.val
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm x y h₁ h₂ := by
    cases x; cases y; congr; exact le_antisymm h₁.1 h₂.1

private instance instFinitePermPoset {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finite (PermPoset π) :=
  Finite.of_equiv (Fin n)
    { toFun := PermPoset.mk
      invFun := PermPoset.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

private theorem hasBoundedAntichainWidth_permPoset {d n : ℕ} (hd : 1 ≤ d)
    {π : Equiv.Perm (Fin n)} (hπ : AvoidsDecSubseq (d := d) π) :
    Order.HasBoundedAntichainWidth (PermPoset π) (d - 1) := by
  rw [Order.hasBoundedAntichainWidth_iff]
  intro A hA
  by_contra hlt
  have hd_le : d ≤ A.card := by omega
  let S : Finset (Fin n) := A.image PermPoset.val
  have hS_card : S.card = A.card :=
    Finset.card_image_of_injective A fun ⟨_⟩ ⟨_⟩ h ↦ by cases h; rfl
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let g : Fin d → Fin n := fun i ↦ (e ⟨i.1, lt_of_lt_of_le i.2 (hS_card ▸ hd_le)⟩).1
  have hg_mono : StrictMono g := fun i j hij ↦ by
    change (e ⟨i.1, _⟩).1 < (e ⟨j.1, _⟩).1
    exact e.strictMono (Fin.mk_lt_mk.mpr hij)
  have hg_mem : ∀ i : Fin d, (⟨g i⟩ : PermPoset π) ∈ A := fun i ↦ by
    have hmemS : g i ∈ S := (e ⟨i.1, lt_of_lt_of_le i.2 (hS_card ▸ hd_le)⟩).2
    obtain ⟨x, hxA, hxv⟩ := Finset.mem_image.mp hmemS
    cases x; dsimp only at hxv; subst hxv; exact hxA
  have hg_anti : StrictAnti (π ∘ g) := fun i j hij ↦ by
    have hgi_lt : g i < g j := hg_mono hij
    have hne : (⟨g i⟩ : PermPoset π) ≠ ⟨g j⟩ := fun h ↦
      hgi_lt.ne (congrArg PermPoset.val h)
    have hnotle : ¬ ((⟨g i⟩ : PermPoset π) ≤ ⟨g j⟩) := hA (hg_mem i) (hg_mem j) hne
    change ¬ (g i ≤ g j ∧ π (g i) ≤ π (g j)) at hnotle
    exact lt_of_not_ge fun hle ↦ hnotle ⟨hgi_lt.le, hle⟩
  exact hπ ⟨g, hg_mono, hg_anti⟩

private theorem eqOn_of_strictMonoOn_image_eq {n : ℕ} {S : Set (Fin n)} {f g : Fin n → Fin n}
    (hf : StrictMonoOn f S) (hg : StrictMonoOn g S) (himg : f '' S = g '' S) :
    ∀ x ∈ S, f x = g x := by
  intro x
  refine WellFoundedLT.induction (motive := fun x ↦ x ∈ S → f x = g x) x fun x ih hx ↦ ?_
  rcases lt_trichotomy (f x) (g x) with hlt | heq | hgt
  · have hmem : f x ∈ g '' S := himg ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hgy⟩ := hmem
    have hyx : y < x := by
      by_contra hge
      have hxy : x ≤ y := not_lt.mp hge
      rcases eq_or_lt_of_le hxy with rfl | hlt'
      · exact hlt.ne hgy.symm
      · exact hlt.not_ge (hgy ▸ (hg hx hy hlt').le)
    have hfy : f y = g y := ih y hyx hy
    exact absurd (hfy.trans hgy) (hf hy hx hyx).ne
  · exact heq
  · have hmem : g x ∈ f '' S := himg.symm ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hfy⟩ := hmem
    have hyx : y < x := by
      by_contra hge
      have hxy : x ≤ y := not_lt.mp hge
      rcases eq_or_lt_of_le hxy with rfl | hlt'
      · exact hgt.ne hfy.symm
      · exact hgt.not_ge (hfy ▸ (hf hx hy hlt').le)
    have hgy : f y = g y := ih y hyx hy
    exact absurd (hgy.symm.trans hfy) (hg hy hx hyx).ne

/-- **Dilworth chain-partition bound for good permutations**: the number of permutations in
`Equiv.Perm (Fin n)` avoiding a decreasing subsequence of length `d ≥ 1` is at most
`(d - 1) ^ (2 * n)`. -/
theorem card_avoidsDecSubseq_le_via_dilworth {d n : ℕ} (hd : 1 ≤ d) :
    Fintype.card {π : Equiv.Perm (Fin n) // AvoidsDecSubseq (d := d) π} ≤
      (d - 1) ^ (2 * n) := by
  classical
  let Good := {π : Equiv.Perm (Fin n) // AvoidsDecSubseq (d := d) π}
  have hex : ∀ p : Good,
      ∃ (col : Fin n → Fin (d - 1)),
        ∀ ⦃i j : Fin n⦄, col i = col j → i < j → p.1 i < p.1 j := fun ⟨π, hπ⟩ ↦ by
    obtain ⟨𝒞, hcard, hpart⟩ := Order.exists_chain_partition_of_hasBoundedAntichainWidth
      (hasBoundedAntichainWidth_permPoset hd hπ)
    let e𝒞 : ↥𝒞 ≃ Fin 𝒞.card := 𝒞.equivFin
    let chainOf : Fin n → ↥𝒞 := fun i ↦
      ⟨(hpart.exists_unique_mem ⟨i⟩).choose, (hpart.exists_unique_mem ⟨i⟩).choose_spec.1.1⟩
    let col : Fin n → Fin (d - 1) := fun i ↦ Fin.castLE hcard (e𝒞 (chainOf i))
    refine ⟨col, fun i j hij hlt ↦ ?_⟩
    have hch_eq : chainOf i = chainOf j := e𝒞.injective (Fin.castLE_injective hcard hij)
    have hi_mem : (⟨i⟩ : PermPoset π) ∈ (chainOf i).1 :=
      (hpart.exists_unique_mem ⟨i⟩).choose_spec.1.2
    have hj_mem : (⟨j⟩ : PermPoset π) ∈ (chainOf i).1 := by
      rw [hch_eq]; exact (hpart.exists_unique_mem ⟨j⟩).choose_spec.1.2
    have hchain : IsChain (· ≤ ·) ((chainOf i).1 : Set (PermPoset π)) :=
      ((Order.isChainPartition_iff (PermPoset π) 𝒞).mp hpart).1 _ (chainOf i).2 |>.2
    have hne : (⟨i⟩ : PermPoset π) ≠ ⟨j⟩ := fun h ↦ hlt.ne (congrArg PermPoset.val h)
    rcases hchain hi_mem hj_mem hne with hle | hge
    · exact lt_of_le_of_ne hle.2 (fun h ↦ hlt.ne (π.injective h))
    · exact absurd hge.1 (not_le_of_gt hlt)
  choose colA hcolA using hex
  let Φ : Good → (Fin n → Fin (d - 1)) × (Fin n → Fin (d - 1)) :=
    fun p ↦ (colA p, fun y ↦ colA p (p.1.symm y))
  have hΦ_inj : Function.Injective Φ := by
    rintro p₁ p₂ heq
    have hA : colA p₁ = colA p₂ := congrArg Prod.fst heq
    have hB : (fun y ↦ colA p₁ (p₁.1.symm y)) = (fun y ↦ colA p₂ (p₂.1.symm y)) :=
      congrArg Prod.snd heq
    apply Subtype.ext; apply Equiv.ext; intro x
    let r : Fin (d - 1) := colA p₁ x
    let S : Set (Fin n) := {i : Fin n | colA p₁ i = r}
    have hf₁ : StrictMonoOn p₁.1 S := fun i hi j hj hlt ↦ hcolA p₁ (hi.trans hj.symm) hlt
    have hf₂ : StrictMonoOn p₂.1 S := fun i hi j hj hlt ↦
      hcolA p₂ (by rw [← hA]; exact hi.trans hj.symm) hlt
    have himg : p₁.1 '' S = p₂.1 '' S := by
      ext y; constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨p₂.1.symm (p₁.1 i), ?_, p₂.1.apply_symm_apply _⟩
        change colA p₁ (p₂.1.symm (p₁.1 i)) = r
        rw [hA, ← congrFun hB (p₁.1 i), p₁.1.symm_apply_apply]; exact hi
      · rintro ⟨i, hi, rfl⟩
        refine ⟨p₁.1.symm (p₂.1 i), ?_, p₁.1.apply_symm_apply _⟩
        change colA p₁ (p₁.1.symm (p₂.1 i)) = r
        rw [congrFun hB (p₂.1 i), p₂.1.symm_apply_apply, ← hA]; exact hi
    exact eqOn_of_strictMonoOn_image_eq hf₁ hf₂ himg x rfl
  calc
    Fintype.card Good
      ≤ Fintype.card ((Fin n → Fin (d - 1)) × (Fin n → Fin (d - 1))) :=
        Fintype.card_le_of_injective Φ hΦ_inj
    _ = (d - 1) ^ n * (d - 1) ^ n := by simp
    _ = (d - 1) ^ (2 * n) := by rw [← pow_add, two_mul]

end DilworthBound

/-! ### 2. Permutation basis and Latyshev--Regev exponential codimension bound -/

section ExponentialCodimBound

private theorem prod_ofFn_ι_eq_multilinearPoly_single {F : Type*} [Field F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι F (σ i)).prod =
      FreeAlgebra.multilinearPoly F
        (fun τ : Equiv.Perm (Fin n) ↦ if τ = σ then 1 else 0) := by
  classical
  rw [FreeAlgebra.multilinearPoly_def, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτσ; simp [hτσ]
  · intro hσ; exact absurd (Finset.mem_univ σ) hσ

private theorem mem_unitalMultilinearSubmodule_iff {F : Type*} [Field F] {n : ℕ}
    {f : FreeAlgebra F (Fin n)} :
    f ∈ unitalMultilinearSubmodule F n ↔
      f = FreeAlgebra.multilinearPoly F
        (fun σ : Equiv.Perm (Fin n) ↦
          FreeAlgebra.wordCoeff f (FreeMonoid.ofList (List.ofFn σ))) := by
  rw [unitalMultilinearSubmodule_def]
  refine ⟨fun hf ↦ Submodule.span_induction
    (p := fun g _ ↦ g = FreeAlgebra.multilinearPoly F
      (fun σ : Equiv.Perm (Fin n) ↦
        FreeAlgebra.wordCoeff g (FreeMonoid.ofList (List.ofFn σ))))
    ?_ ?_ ?_ ?_ hf, fun hf ↦ ?_⟩
  · rintro _ ⟨τ, rfl⟩; dsimp only; rw [prod_ofFn_ι_eq_multilinearPoly_single τ]
    congr 1; ext σ; rw [FreeAlgebra.wordCoeff_multilinearPoly_ofFn]
  · rw [FreeAlgebra.multilinearPoly_def]; simp
  · intro g₁ g₂ _ _ hg₁ hg₂; conv_lhs => rw [hg₁, hg₂]
    simp [FreeAlgebra.multilinearPoly_def, add_smul, Finset.sum_add_distrib]
  · intro r g _ hg; conv_lhs => rw [hg]
    simp [FreeAlgebra.multilinearPoly_def, Finset.smul_sum, mul_smul]
  · rw [hf, FreeAlgebra.multilinearPoly_def]
    exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

private noncomputable def permBasis (F : Type*) [Field F] (n : ℕ) :
    Module.Basis (Equiv.Perm (Fin n)) F (unitalMultilinearSubmodule F n) :=
  Module.Basis.ofRepr
    { toFun := fun f ↦ Finsupp.equivFunOnFinite.symm fun σ ↦
        FreeAlgebra.wordCoeff f.1 (FreeMonoid.ofList (List.ofFn σ))
      invFun := fun c ↦
        ⟨FreeAlgebra.multilinearPoly F c, mem_unitalMultilinearSubmodule_iff.mpr <|
          by congr 1; ext σ; exact (FreeAlgebra.wordCoeff_multilinearPoly_ofFn F c σ).symm⟩
      left_inv := fun ⟨_, hf⟩ ↦
        Subtype.ext (by simpa using (mem_unitalMultilinearSubmodule_iff.mp hf).symm)
      right_inv := fun c ↦
        Finsupp.ext fun σ ↦ by simp [FreeAlgebra.wordCoeff_multilinearPoly_ofFn]
      map_add' := fun f g ↦ Finsupp.ext fun σ ↦ by simp
      map_smul' := fun r f ↦ Finsupp.ext fun σ ↦ by simp }

private theorem permBasis_val {F : Type*} [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permBasis F n σ).1 = (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι F (σ i)).prod := by
  classical
  rw [mem_unitalMultilinearSubmodule_iff.mp (permBasis F n σ).2,
    prod_ofFn_ι_eq_multilinearPoly_single σ]
  congr 1; ext τ
  change ((permBasis F n).repr (permBasis F n σ)) τ = if τ = σ then 1 else 0
  rw [(permBasis F n).repr_self, Finsupp.single_apply]
  by_cases hτσ : τ = σ
  · subst hτσ; simp
  · simp [hτσ, Ne.symm hτσ]

private def permLexLt {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) : Prop :=
  ∃ k : Fin n, (∀ i < k, π₁ i = π₂ i) ∧ π₁ k < π₂ k

private theorem wellFounded_permLexLt (n : ℕ) : WellFounded (permLexLt (n := n)) := by
  have hirr : Std.Irrefl (permLexLt (n := n)) := ⟨fun π ⟨k, _, hlt⟩ ↦ hlt.false⟩
  have htr : IsTrans (Equiv.Perm (Fin n)) permLexLt :=
    ⟨fun π₁ π₂ π₃ ⟨k₁, hp₁, hlt₁⟩ ⟨k₂, hp₂, hlt₂⟩ ↦ by
      rcases lt_trichotomy k₁ k₂ with h | rfl | h
      · exact ⟨k₁, fun i hi ↦ (hp₁ i hi).trans (hp₂ i (hi.trans h)),
          by rwa [← hp₂ k₁ h]⟩
      · exact ⟨k₁, fun i hi ↦ (hp₁ i hi).trans (hp₂ i hi), hlt₁.trans hlt₂⟩
      · exact ⟨k₂, fun i hi ↦ (hp₁ i (hi.trans h)).trans (hp₂ i hi),
          by rwa [hp₁ k₂ h]⟩⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

private theorem slice_append_slice {α : Type*} (l : List α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (l.drop a).take (b - a) ++ (l.drop b).take (c - b) = (l.drop a).take (c - a) := by
  have h1 : l.drop b = (l.drop a).drop (b - a) := by
    rw [List.drop_drop, Nat.add_sub_of_le hab]
  have h2 : c - a = (b - a) + (c - b) := by omega
  rw [h1, h2, List.take_add]

private theorem flatten_ofFn_slice {α : Type*} (l : List α) :
    ∀ {m : ℕ} (a : Fin (m + 1) → ℕ), Monotone a →
      (List.ofFn fun r : Fin m ↦ (l.drop (a r.castSucc)).take (a r.succ - a r.castSucc)).flatten =
        (l.drop (a 0)).take (a (Fin.last m) - a 0)
  | 0, a, _ => by simp
  | m + 1, a, hmono => by
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    have ih := flatten_ofFn_slice l (fun i : Fin (m + 1) ↦ a i.castSucc)
      (fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
    have hcast : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun i ↦ by ext; simp
    simp_rw [hcast]
    rw [ih]
    exact slice_append_slice l (hmono (Fin.zero_le _))
      (hmono (Fin.le_iff_val_le_val.mpr (Nat.le_succ m)))

private theorem latyshev_blocks_of_decSubseq {F : Type*} [Field F] {d n : ℕ}
    (π : Equiv.Perm (Fin n)) (g : Fin d → Fin n) (hg_mono : StrictMono g)
    (hg_anti : StrictAnti (π ∘ g)) :
    ∃ (pref : FreeAlgebra F (Fin n)) (u : Fin d → FreeAlgebra F (Fin n))
      (πσ : Equiv.Perm (Fin d) → Equiv.Perm (Fin n)),
      πσ 1 = π ∧
      (∀ σ : Equiv.Perm (Fin d),
        pref * (List.ofFn fun r : Fin d ↦ u (σ r)).prod = (permBasis F n (πσ σ)).1) ∧
      (∀ σ : Equiv.Perm (Fin d), σ ≠ 1 → permLexLt (πσ σ) π) := by
  classical
  -- Step 1: Partition `Fin n` into prefix and `d` blocks anchored at `g 0 < ... < g (d - 1)`.
  let a : Fin (d + 1) → ℕ := fun i ↦ if h : i.1 < d then (g ⟨i.1, h⟩).1 else n
  have ha_mono : Monotone a := by
    intro i j hij
    dsimp only [a]
    split_ifs with hi hj hj
    · exact hg_mono.monotone (Fin.mk_le_mk.mpr hij)
    · exact (g ⟨i.1, hi⟩).2.le
    · omega
    · exact le_rfl
  have ha_lt : ∀ r : Fin d, a r.castSucc < a r.succ := fun r ↦ by
    dsimp only [a]
    have hr : r.1 < d := r.2
    simp only [Fin.val_castSucc, hr, ↓reduceDIte, Fin.val_succ]
    split_ifs with hr'
    · exact hg_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))
    · exact (g r).2
  let prefList : List (Fin n) := (List.finRange n).take (a 0)
  let blk : Fin d → List (Fin n) := fun r ↦
    ((List.finRange n).drop (a r.castSucc)).take (a r.succ - a r.castSucc)
  have hblk_len : ∀ r : Fin d, (blk r).length = a r.succ - a r.castSucc := fun r ↦ by
    have hle : a r.succ ≤ n := by
      dsimp only [a]; split_ifs with h
      · exact (g ⟨r.1 + 1, h⟩).2.le
      · exact le_rfl
    have hlen : ((List.finRange n).drop (a r.castSucc)).length = n - a r.castSucc := by
      rw [List.length_drop, List.length_finRange]
    rw [List.length_take, hlen]; omega
  have hblk_head : ∀ r : Fin d, (blk r)[0]'(by rw [hblk_len r]; have := ha_lt r; omega) = g r := by
    intro r
    simp only [blk, List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_finRange]
    ext; simp [a, r.2]
  have hfull : prefList ++ (List.ofFn blk).flatten = List.finRange n := by
    rw [flatten_ofFn_slice (List.finRange n) a ha_mono]
    have hlast : a (Fin.last d) = n := by simp [a]
    rw [hlast]
    have hdrop : ((List.finRange n).drop (a 0)).take (n - a 0) = (List.finRange n).drop (a 0) :=
      List.take_of_length_le (by rw [List.length_drop, List.length_finRange])
    rw [hdrop, List.take_append_drop]
  -- Step 2: Permute the `d` blocks via `σ ∈ S_d` to construct `πσ σ` and factor `pref * ∏ u (σ r)`.
  let wordList : Equiv.Perm (Fin d) → List (Fin n) := fun σ ↦
    prefList ++ (List.ofFn (blk ∘ σ)).flatten
  have hword_perm : ∀ σ : Equiv.Perm (Fin d), (wordList σ).Perm (List.finRange n) := fun σ ↦ by
    have h1 : (List.ofFn (blk ∘ σ)).flatten.Perm (List.ofFn blk).flatten :=
      (Equiv.Perm.ofFn_comp_perm σ blk).flatten
    exact (h1.append_left prefList).trans (by rw [hfull])
  have hword_len : ∀ σ : Equiv.Perm (Fin d), (wordList σ).length = n := fun σ ↦
    (hword_perm σ).length_eq.trans (List.length_finRange)
  have hword_nd : ∀ σ : Equiv.Perm (Fin d), (wordList σ).Nodup := fun σ ↦
    (hword_perm σ).nodup_iff.mpr (List.nodup_finRange n)
  let τ : Equiv.Perm (Fin d) → Equiv.Perm (Fin n) := fun σ ↦
    Equiv.ofBijective (fun i : Fin n ↦ (wordList σ)[i.1]'(by rw [hword_len σ]; exact i.2))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j hij ↦ Fin.ext ((hword_nd σ).getElem_inj_iff.mp hij), rfl⟩)
  have hτ_ofFn : ∀ σ : Equiv.Perm (Fin d), List.ofFn (τ σ) = wordList σ := fun σ ↦
    List.ext_getElem (by simp [hword_len σ]) fun idx h₁ h₂ ↦ by
      rw [List.getElem_ofFn]; rfl
  let πσ : Equiv.Perm (Fin d) → Equiv.Perm (Fin n) := fun σ ↦ π * τ σ
  let pref : FreeAlgebra F (Fin n) := (prefList.map fun i ↦ FreeAlgebra.ι F (π i)).prod
  let u : Fin d → FreeAlgebra F (Fin n) := fun r ↦
    ((blk r).map fun i ↦ FreeAlgebra.ι F (π i)).prod
  refine ⟨pref, u, πσ, ?_, ?_, ?_⟩
  · apply Equiv.ext; intro i
    change π (τ 1 i) = π i
    congr 1
    have hw1 : wordList 1 = List.finRange n := hfull
    change (wordList 1)[i.1]'(by rw [hword_len 1]; exact i.2) = i
    simp [hw1]
  · intro σ
    rw [permBasis_val]
    have hprod_u : (List.ofFn fun r : Fin d ↦ u (σ r)).prod =
        ((List.ofFn (blk ∘ σ)).flatten.map fun i ↦ FreeAlgebra.ι F (π i)).prod := by
      rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]; rfl
    rw [hprod_u, ← List.prod_append, ← List.map_append]
    change ((wordList σ).map fun i ↦ FreeAlgebra.ι F (π i)).prod = _
    rw [← hτ_ofFn σ, List.map_ofFn]; rfl
  · -- Step 3: Show `σ ≠ 1` makes `πσ σ` strictly lexicographically smaller than `π` at `g k`.
    intro σ hσ1
    have hdiff_ne : (Finset.univ.filter fun r : Fin d ↦ σ r ≠ r).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      exact hσ1 (Equiv.ext fun r ↦ by simpa using hempty (Finset.mem_univ r))
    let k : Fin d := (Finset.univ.filter fun r : Fin d ↦ σ r ≠ r).min' hdiff_ne
    have hk_ne : σ k ≠ k := (Finset.mem_filter.mp (Finset.min'_mem _ hdiff_ne)).2
    have hk_min : ∀ r : Fin d, r < k → σ r = r := fun r hr ↦ by
      by_contra hne
      exact not_le_of_gt hr (Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    have hk_lt : k < σ k := by
      rcases lt_or_gt_of_ne hk_ne with hgt | hlt
      · exact absurd (σ.injective (hk_min (σ k) hgt)) hk_ne
      · exact hlt
    let prefK : List (Fin n) :=
      prefList ++ (List.ofFn fun r : Fin k.1 ↦ blk ⟨r.1, lt_trans r.2 k.2⟩).flatten
    have hprefK_eq : prefK = (List.finRange n).take (g k).1 := by
      let ak : Fin (k.1 + 1) → ℕ := fun i ↦ a ⟨i.1, by omega⟩
      have hak_mono : Monotone ak := fun i j hij ↦ ha_mono (Fin.mk_le_mk.mpr hij)
      have hflat : (List.ofFn fun r : Fin k.1 ↦ blk ⟨r.1, lt_trans r.2 k.2⟩).flatten =
          ((List.finRange n).drop (a 0)).take (a k.castSucc - a 0) :=
        flatten_ofFn_slice (List.finRange n) ak hak_mono
      dsimp only [prefK]; rw [hflat]
      have hsub := slice_append_slice (List.finRange n) (Nat.zero_le (a 0))
        (ha_mono (Fin.zero_le k.castSucc))
      simp only [List.drop_zero, Nat.sub_zero] at hsub
      rw [hsub]; simp [a, k.2]
    have hprefK_len : prefK.length = (g k).1 := by
      rw [hprefK_eq, List.length_take, List.length_finRange, min_eq_left (g k).2.le]
    have hsplit : wordList σ = prefK ++ (blk (σ k) ++
        (List.ofFn fun r : Fin (d - k.1 - 1) ↦ blk (σ ⟨k.1 + 1 + r.1, by omega⟩)).flatten) := by
      have hofFn_split : List.ofFn (blk ∘ σ) =
          (List.ofFn fun r : Fin k.1 ↦ blk ⟨r.1, lt_trans r.2 k.2⟩) ++
          (blk (σ k) ::
            (List.ofFn fun r : Fin (d - k.1 - 1) ↦ blk (σ ⟨k.1 + 1 + r.1, by omega⟩))) := by
        refine List.ext_getElem (by simp; omega) fun idx h₁ h₂ ↦ ?_
        simp only [List.length_ofFn] at h₁
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, Function.comp_def]
        split_ifs with hlt1
        · rw [hk_min ⟨idx, h₁⟩ (Fin.mk_lt_mk.mpr hlt1)]
        · simp only [List.getElem_cons, List.getElem_ofFn]
          split_ifs <;> exact congrArg (blk ∘ σ) (Fin.ext (by dsimp; omega))
      dsimp only [wordList, prefK]
      rw [hofFn_split, List.flatten_append, List.flatten_cons, List.append_assoc]
    refine ⟨g k, fun i hi ↦ ?_, ?_⟩
    · change π (τ σ i) = π i; congr 1
      change (wordList σ)[i.1]'(by rw [hword_len σ]; exact i.2) = i
      have hi_lt : i.1 < prefK.length := hprefK_len.symm ▸ hi
      simp_rw [hsplit]
      rw [List.getElem_append_left hi_lt]
      simp [hprefK_eq]
    · change π (τ σ (g k)) < π (g k)
      have hτgk : τ σ (g k) = g (σ k) := by
        change (wordList σ)[(g k).1]'(by rw [hword_len σ]; exact (g k).2) = g (σ k)
        simp_rw [hsplit]
        rw [List.getElem_append_right (by omega),
          List.getElem_append_left (by
            rw [hprefK_len, Nat.sub_self, hblk_len]; have := ha_lt (σ k); omega)]
        simpa [hprefK_len] using hblk_head (σ k)
      rw [hτgk]
      exact hg_anti hk_lt

/-- **Latyshev--Regev exponential codimension bound (unital codimensions)**: if a unital
`F`-algebra `A` over a field `F` satisfies a nonzero homogeneous multilinear polynomial identity
of degree `d ≥ 1`, then `unitalCodim F A n ≤ (d - 1) ^ (2 * n)` for every `n : ℕ`. -/
theorem multilinearCodimension_piAlgebra_expUpperBound {F A : Type*} [Field F] [Ring A]
    [Algebra F A] {d : ℕ} (hd : 1 ≤ d) {c : Equiv.Perm (Fin d) → F} (hc : c ≠ 0)
    (hsat : Algebra.SatisfiesPoly F A (FreeAlgebra.multilinearPoly F c)) (n : ℕ) :
    unitalCodim F A n ≤ (d - 1) ^ (2 * n) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.mp hc
  let c' : Equiv.Perm (Fin d) → F := fun τ ↦ (c σ₀)⁻¹ * c (σ₀ * τ)
  have hc'1 : c' 1 = 1 := by simp [c', inv_mul_cancel₀ hσ₀]
  have hsat' : Algebra.SatisfiesPoly F A (FreeAlgebra.multilinearPoly F c') := by
    have heq : FreeAlgebra.multilinearPoly F c' =
        (c σ₀)⁻¹ • FreeAlgebra.rename (σ₀.symm : Fin d → Fin d)
          (FreeAlgebra.multilinearPoly F c) := by
      simp only [FreeAlgebra.multilinearPoly_def, map_sum, map_smul, map_list_prod,
        List.map_ofFn, Function.comp_def, FreeAlgebra.rename_ι, Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft σ₀) _ _ fun τ ↦ ?_
      dsimp only [c', Equiv.coe_mulLeft]; rw [smul_smul]; congr 2
      ext1 i; simp
    rw [heq]; exact (hsat.rename (σ₀.symm : Fin d → Fin d)).smul _
  let P := unitalMultilinearSubmodule F n
  let b := permBasis F n
  let K : Submodule F P :=
    ((Algebra.tIdeal F (Fin n) A).asIdeal.restrictScalars F).comap P.subtype
  let Good := {π : Equiv.Perm (Fin n) // AvoidsDecSubseq (d := d) π}
  let S : Submodule F (P ⧸ K) := Submodule.span F (Set.range fun p : Good ↦ K.mkQ (b p.1))
  have hmem_S : ∀ π : Equiv.Perm (Fin n), K.mkQ (b π) ∈ S := fun π ↦ by
    refine WellFounded.induction (C := fun π ↦ K.mkQ (b π) ∈ S)
      (wellFounded_permLexLt n) π fun π ih ↦ ?_
    by_cases hgood : AvoidsDecSubseq (d := d) π
    · exact Submodule.subset_span ⟨⟨π, hgood⟩, rfl⟩
    · rw [avoidsDecSubseq_iff, not_not] at hgood
      obtain ⟨g, hg_mono, hg_anti⟩ := hgood
      obtain ⟨pref, u, πσ, hπσ1, hprod, hlex⟩ :=
        latyshev_blocks_of_decSubseq (F := F) π g hg_mono hg_anti
      let Q : FreeAlgebra F (Fin n) :=
        pref * FreeAlgebra.lift F u (FreeAlgebra.multilinearPoly F c')
      have hQ_sat : Algebra.SatisfiesPoly F A Q :=
        (hsat'.comp_algHom (FreeAlgebra.lift F u)).mul_left pref
      have hQ_exp : Q = ∑ σ : Equiv.Perm (Fin d), c' σ • (b (πσ σ)).1 := by
        dsimp only [Q]
        rw [FreeAlgebra.lift_multilinearPoly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [mul_smul_comm, hprod σ]
      have hQ_mem : Q ∈ P := by
        rw [hQ_exp]; exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (b (πσ σ)).2
      have hQ_zero : K.mkQ ⟨Q, hQ_mem⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero K).mpr (Algebra.mem_asIdeal_tIdeal_iff.mpr hQ_sat)
      have hQ_sub : (⟨Q, hQ_mem⟩ : P) = b π +
          ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)), c' σ • b (πσ σ) := by
        apply Subtype.ext
        rw [Submodule.coe_add, Submodule.coe_sum]
        simp only [Submodule.coe_smul]
        rw [hQ_exp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin d))),
          hc'1, one_smul, hπσ1]
      have hmk_eq : K.mkQ (b π) =
          - ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)), c' σ • K.mkQ (b (πσ σ)) := by
        have h0 := congrArg K.mkQ hQ_sub
        rw [hQ_zero, map_add, map_sum] at h0
        simp only [map_smul] at h0
        exact eq_neg_of_add_eq_zero_left h0.symm
      rw [hmk_eq]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun σ hσ ↦
        Submodule.smul_mem _ _ (ih (πσ σ) (hlex σ (Finset.mem_erase.mp hσ).1)))
  have hS_top : S = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro q
    obtain ⟨m, rfl⟩ := K.mkQ_surjective q
    have hm : m = ∑ π : Equiv.Perm (Fin n), (b.repr m π) • b π := by simp
    rw [hm, map_sum]
    exact Submodule.sum_mem _ fun π _ ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ (hmem_S π)
  rw [unitalCodim_def]
  have hfin_le : Module.finrank F (P ⧸ K) ≤ Fintype.card Good := by
    let gen : Finset (P ⧸ K) := Finset.univ.image fun p : Good ↦ K.mkQ (b p.1)
    have hgen_eq : (gen : Set (P ⧸ K)) = Set.range fun p : Good ↦ K.mkQ (b p.1) := by
      ext x; simp [gen]
    have h1 := finrank_span_le_card (R := F) (gen : Set (P ⧸ K))
    have htoFin : (gen : Set (P ⧸ K)).toFinset = gen := by ext x; simp
    rw [htoFin, hgen_eq,
      show Submodule.span F (Set.range fun p : Good ↦ K.mkQ (b p.1)) = ⊤ from hS_top,
      finrank_top] at h1
    exact h1.trans Finset.card_image_le
  exact hfin_le.trans (card_avoidsDecSubseq_le_via_dilworth hd)

/-- **Latyshev--Regev exponential codimension bound (ordinary codimensions)**: if a unital
`F`-algebra `A` over a field `F` satisfies a nonzero homogeneous multilinear polynomial identity
of degree `d ≥ 1`, then `NonUnitalAlgebra.codim F A n ≤ (d - 1) ^ (2 * n)` for every `n : ℕ`. -/
theorem codim_le_pow_of_multilinearPoly {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {d : ℕ} (hd : 1 ≤ d) {c : Equiv.Perm (Fin d) → F} (hc : c ≠ 0)
    (hsat : Algebra.SatisfiesPoly F A (FreeAlgebra.multilinearPoly F c)) (n : ℕ) :
    NonUnitalAlgebra.codim F A n ≤ (d - 1) ^ (2 * n) := by
  cases n with
  | zero => simp [NonUnitalAlgebra.codim_zero]
  | succ k =>
    rw [← unitalCodim_eq_codim F A (Nat.succ_pos k)]
    exact multilinearCodimension_piAlgebra_expUpperBound hd hc hsat (k + 1)

/-- Every unital `PI`-algebra `A` over a field `F` admits a degree `d ≥ 1` such that
`unitalCodim F A n ≤ (d - 1) ^ (2 * n)` for all `n : ℕ`. -/
theorem exists_expBound_unitalCodim_of_isPI (F A : Type*) [Field F] [Ring A] [Algebra F A]
    [Algebra.IsPI F A] :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, unitalCodim F A n ≤ (d - 1) ^ (2 * n) := by
  obtain ⟨d, hd, c, hc1, hsat⟩ := exists_monic_multilinear_satisfiesPoly_of_isPI F A
  have hc : c ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 1
    rw [hc1] at h1
    exact one_ne_zero h1
  exact ⟨d, hd, fun n ↦ multilinearCodimension_piAlgebra_expUpperBound hd hc hsat n⟩

end ExponentialCodimBound

/-! ### 3. Tensor product codimension submultiplicativity and Regev's theorem -/

section TensorProductPI

private theorem multilinear_tensor_eq_zero_of_pure
    {F A B N ι : Type*} [CommSemiring F] [AddCommMonoid A] [Module F A]
    [AddCommMonoid B] [Module F B] [AddCommMonoid N] [Finite ι] [DecidableEq ι]
    (Φ : (ι → A ⊗[F] B) → N)
    (hadd : ∀ (v : ι → A ⊗[F] B) (i : ι) (x y : A ⊗[F] B),
      Φ (Function.update v i (x + y)) = Φ (Function.update v i x) + Φ (Function.update v i y))
    (hpure : ∀ (a : ι → A) (b : ι → B), Φ (fun i ↦ a i ⊗ₜ[F] b i) = 0)
    (v : ι → A ⊗[F] B) : Φ v = 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ (S : Finset ι) (w : ι → A ⊗[F] B),
      (∀ i ∉ S, ∃ a b, w i = a ⊗ₜ[F] b) → Φ w = 0 from
    h Finset.univ v fun i hi ↦ absurd (Finset.mem_univ i) hi
  intro S; induction S using Finset.induction_on with
  | empty =>
    intro w hw; choose a b hab using fun i ↦ hw i (Finset.notMem_empty i)
    rw [show w = fun i ↦ a i ⊗ₜ[F] b i from funext hab]; exact hpure a b
  | @insert x S _ ih =>
    intro w hw
    have htail : ∀ t : A ⊗[F] B, Φ (Function.update w x t) = 0 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a₀ b₀ =>
        refine ih _ fun i hi ↦ ?_
        by_cases hix : i = x
        · subst hix; exact ⟨a₀, b₀, by simp⟩
        · simpa [Function.update_of_ne hix] using
            hw i fun hm ↦ (Finset.mem_insert.mp hm).elim hix hi
      | add t₁ t₂ ht₁ ht₂ => rw [hadd, ht₁, ht₂, add_zero]
    simpa using htail (w x)

private theorem list_prod_map_update_add {ι A : Type*} [DecidableEq ι] [Semiring A]
    (v : ι → A) (k : ι) (x y : A) :
    ∀ {l : List ι}, l.Nodup → k ∈ l →
      (l.map (Function.update v k (x + y))).prod =
        (l.map (Function.update v k x)).prod + (l.map (Function.update v k y)).prod
  | [], _, hk => absurd hk List.not_mem_nil
  | a :: as, hnd, hk => by
    obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    by_cases hak : a = k
    · subst hak
      have hcongr : ∀ z : A, as.map (Function.update v a z) = as.map v := fun z ↦
        List.map_congr_left fun b hb ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ha_not)]
      simp only [List.map_cons, List.prod_cons, Function.update_self, hcongr, add_mul]
    · have ih := list_prod_map_update_add v k x y has_nd
        ((List.mem_cons.mp hk).resolve_left (Ne.symm hak))
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne hak, ih, mul_add]

private theorem list_prod_tmul_map {F A B ι : Type*} [CommSemiring F] [Semiring A]
    [Algebra F A] [Semiring B] [Algebra F B] (a : ι → A) (b : ι → B) :
    ∀ xs : List ι,
      (xs.map fun i ↦ a i ⊗ₜ[F] b i).prod = (xs.map a).prod ⊗ₜ[F] (xs.map b).prod
  | [] => by simp [Algebra.TensorProduct.one_def]
  | x :: xs => by
    simp only [List.map_cons, List.prod_cons, list_prod_tmul_map a b xs,
      Algebra.TensorProduct.tmul_mul_tmul]

/-- **Tensor product submultiplicativity for unital codimensions**: for any unital `F`-algebras
`A` and `B` over a field `F`, `unitalCodim F (A ⊗[F] B) n ≤ unitalCodim F A n * unitalCodim F B n`
for all `n : ℕ`. -/
theorem unitalCodim_tensorProduct_le (F A B : Type*) [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (n : ℕ) :
    unitalCodim F (A ⊗[F] B) n ≤ unitalCodim F A n * unitalCodim F B n := by
  classical
  -- Step 1: Define the diagonal map `Φ : P →ₗ[F] (P ⧸ K_A) ⊗[F] (P ⧸ K_B)`.
  let P := unitalMultilinearSubmodule F n
  let b := permBasis F n
  have : Module.Finite F P := Module.Finite.of_basis b
  let K_A : Submodule F P :=
    ((Algebra.tIdeal F (Fin n) A).asIdeal.restrictScalars F).comap P.subtype
  let K_B : Submodule F P :=
    ((Algebra.tIdeal F (Fin n) B).asIdeal.restrictScalars F).comap P.subtype
  let K_AB : Submodule F P :=
    ((Algebra.tIdeal F (Fin n) (A ⊗[F] B)).asIdeal.restrictScalars F).comap P.subtype
  let Φ : P →ₗ[F] (P ⧸ K_A) ⊗[F] (P ⧸ K_B) :=
    b.constr F fun σ ↦ K_A.mkQ (b σ) ⊗ₜ[F] K_B.mkQ (b σ)
  -- Step 2: Show `ker Φ ≤ K_AB` by pure-tensor evaluation and coordinatewise additivity.
  have hker : LinearMap.ker Φ ≤ K_AB := by
    intro f hf
    rw [LinearMap.mem_ker] at hf
    change f.1 ∈ (Algebra.tIdeal F (Fin n) (A ⊗[F] B)).asIdeal
    rw [Algebra.mem_asIdeal_tIdeal_iff]
    intro v
    have hpure : ∀ (a : Fin n → A) (b' : Fin n → B),
        FreeAlgebra.lift F (fun i ↦ a i ⊗ₜ[F] b' i) f.1 = 0 := fun a b' ↦ by
      let evA : (P ⧸ K_A) →ₗ[F] A :=
        K_A.liftQ ((FreeAlgebra.lift F a).toLinearMap.comp P.subtype) fun g hg ↦
          (Algebra.mem_asIdeal_tIdeal_iff.mp hg) a
      let evB : (P ⧸ K_B) →ₗ[F] B :=
        K_B.liftQ ((FreeAlgebra.lift F b').toLinearMap.comp P.subtype) fun g hg ↦
          (Algebra.mem_asIdeal_tIdeal_iff.mp hg) b'
      have hcomp : (TensorProduct.map evA evB).comp Φ =
          (FreeAlgebra.lift F (fun i ↦ a i ⊗ₜ[F] b' i)).toLinearMap.comp P.subtype :=
        b.ext fun σ ↦ by
          change TensorProduct.map evA evB (Φ (b σ)) =
            FreeAlgebra.lift F (fun i ↦ a i ⊗ₜ[F] b' i) (b σ).1
          rw [show Φ (b σ) = K_A.mkQ (b σ) ⊗ₜ[F] K_B.mkQ (b σ) by simp [Φ],
            TensorProduct.map_tmul]
          change FreeAlgebra.lift F a (b σ).1 ⊗ₜ[F] FreeAlgebra.lift F b' (b σ).1 = _
          rw [permBasis_val σ, map_list_prod, map_list_prod, map_list_prod]
          have htm := list_prod_tmul_map (F := F) a b' (List.ofFn σ)
          simp only [List.map_ofFn, Function.comp_def, FreeAlgebra.lift_ι_apply] at htm ⊢
          exact htm.symm
      have happly := LinearMap.congr_fun hcomp f
      dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply] at happly
      rw [← happly, hf, map_zero]
    have hml := mem_unitalMultilinearSubmodule_iff.mp f.2
    have hadd : ∀ (w : Fin n → A ⊗[F] B) (k : Fin n) (x y : A ⊗[F] B),
        FreeAlgebra.lift F (Function.update w k (x + y)) f.1 =
          FreeAlgebra.lift F (Function.update w k x) f.1 +
            FreeAlgebra.lift F (Function.update w k y) f.1 := fun w k x y ↦ by
      rw [hml, FreeAlgebra.lift_multilinearPoly, FreeAlgebra.lift_multilinearPoly,
        FreeAlgebra.lift_multilinearPoly, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hupd := list_prod_map_update_add w k x y (List.nodup_ofFn.mpr σ.injective)
        (List.mem_ofFn.mpr ⟨σ.symm k, σ.apply_symm_apply k⟩)
      simp only [List.map_ofFn, Function.comp_def] at hupd
      rw [hupd, smul_add]
    exact multilinear_tensor_eq_zero_of_pure (F := F) (A := A) (B := B)
      (fun w ↦ FreeAlgebra.lift F w f.1) hadd hpure v
  -- Step 3: Compare finranks via `P ⧸ ker Φ ≃ₗ range Φ ≤ (P ⧸ K_A) ⊗ (P ⧸ K_B)`.
  rw [unitalCodim_def, unitalCodim_def, unitalCodim_def]
  calc
    Module.finrank F (P ⧸ K_AB)
      ≤ Module.finrank F (P ⧸ LinearMap.ker Φ) :=
        LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hker)
    _ = Module.finrank F (LinearMap.range Φ) := Φ.quotKerEquivRange.finrank_eq
    _ ≤ Module.finrank F ((P ⧸ K_A) ⊗[F] (P ⧸ K_B)) := Submodule.finrank_le (LinearMap.range Φ)
    _ = Module.finrank F (P ⧸ K_A) * Module.finrank F (P ⧸ K_B) :=
        Module.finrank_tensorProduct

/-- **Tensor product submultiplicativity for ordinary codimensions**: for any unital `F`-algebras
`A` and `B` over a field `F`, `NonUnitalAlgebra.codim F (A ⊗[F] B) n` is at most
`NonUnitalAlgebra.codim F A n * NonUnitalAlgebra.codim F B n` for all `n : ℕ`. -/
theorem codim_tensorProduct_le (F A B : Type*) [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (n : ℕ) :
    NonUnitalAlgebra.codim F (A ⊗[F] B) n ≤
      NonUnitalAlgebra.codim F A n * NonUnitalAlgebra.codim F B n := by
  cases n with
  | zero => simp [NonUnitalAlgebra.codim_zero]
  | succ k =>
    rw [← unitalCodim_eq_codim F (A ⊗[F] B) (Nat.succ_pos k),
      ← unitalCodim_eq_codim F A (Nat.succ_pos k),
      ← unitalCodim_eq_codim F B (Nat.succ_pos k)]
    exact unitalCodim_tensorProduct_le F A B (k + 1)

private theorem pow_le_factorial_shift (C : ℕ) : ∀ m : ℕ, (2 * C) ^ m ≤ (2 * C + m).factorial
  | 0 => Nat.factorial_pos (2 * C)
  | m + 1 => by
    calc
      (2 * C) ^ (m + 1) = (2 * C) ^ m * (2 * C) := pow_succ _ _
      _ ≤ (2 * C + m).factorial * (2 * C + m + 1) :=
        Nat.mul_le_mul (pow_le_factorial_shift C m) (by omega)
      _ = (2 * C + (m + 1)).factorial := by
        rw [← add_assoc, Nat.factorial_succ, mul_comm]

/-- **Regev's Tensor Product Theorem**: if `A` and `B` are unital `PI`-algebras over a field `F`,
then their tensor product `A ⊗[F] B` is again a `PI`-algebra over `F`. -/
theorem regevTheorem_tensorProduct_piAlgebras_isPI (F A B : Type*) [Field F] [Ring A]
    [Algebra F A] [Ring B] [Algebra F B] [Algebra.IsPI F A] [Algebra.IsPI F B] :
    Algebra.IsPI F (A ⊗[F] B) := by
  obtain ⟨d₁, _, h₁⟩ := exists_expBound_unitalCodim_of_isPI F A
  obtain ⟨d₂, _, h₂⟩ := exists_expBound_unitalCodim_of_isPI F B
  let C : ℕ := max 1 (((d₁ - 1) ^ 2) * ((d₂ - 1) ^ 2))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hbound : ∀ n : ℕ, unitalCodim F (A ⊗[F] B) n ≤ C ^ n := fun n ↦
    calc
      unitalCodim F (A ⊗[F] B) n
        ≤ unitalCodim F A n * unitalCodim F B n := unitalCodim_tensorProduct_le F A B n
      _ ≤ (d₁ - 1) ^ (2 * n) * (d₂ - 1) ^ (2 * n) := Nat.mul_le_mul (h₁ n) (h₂ n)
      _ = ((d₁ - 1) ^ 2) ^ n * ((d₂ - 1) ^ 2) ^ n := by rw [pow_mul, pow_mul]
      _ = (((d₁ - 1) ^ 2) * ((d₂ - 1) ^ 2)) ^ n := (mul_pow _ _ n).symm
      _ ≤ C ^ n := Nat.pow_le_pow_left (le_max_right _ _) n
  let m : ℕ := C ^ (2 * C) + 1
  let n : ℕ := 2 * C + m
  have h2m : C ^ (2 * C) < 2 ^ m :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_two_pow_self).le
  have hC_lt_fac : C ^ n < n.factorial := by
    calc
      C ^ n = C ^ (2 * C) * C ^ m := by dsimp [n]; rw [pow_add]
      _ < 2 ^ m * C ^ m := Nat.mul_lt_mul_of_pos_right h2m (pow_pos hC1 m)
      _ = (2 * C) ^ m := (mul_pow 2 C m).symm
      _ ≤ n.factorial := pow_le_factorial_shift C m
  have hcodim_lt : unitalCodim F (A ⊗[F] B) n < n.factorial :=
    lt_of_le_of_lt (hbound n) hC_lt_fac
  let P := unitalMultilinearSubmodule F n
  let K : Submodule F P :=
    ((Algebra.tIdeal F (Fin n) (A ⊗[F] B)).asIdeal.restrictScalars F).comap P.subtype
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    have heq : unitalCodim F (A ⊗[F] B) n = n.factorial := by
      rw [unitalCodim_def, (Submodule.quotEquivOfEqBot K hbot).finrank_eq,
        finrank_unitalMultilinearSubmodule]
    omega
  obtain ⟨f, hfK, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
  have hf1_ne : f.1 ≠ 0 := fun h0 ↦ hf_ne (Subtype.ext h0)
  have hf_unit : f.1.HasUnitWordCoeff := FreeAlgebra.hasUnitWordCoeff_iff_ne_zero.mpr hf1_ne
  have hf_sat : Algebra.SatisfiesPoly F (A ⊗[F] B) f.1 :=
    Algebra.mem_asIdeal_tIdeal_iff.mp hfK
  exact Algebra.IsPI.of_satisfiesPoly_fin hf_unit hf_sat

end TensorProductPI

/-! ### 4. Separating matrix and free-algebra witnesses -/

section Witnesses

private theorem regevCodimension_tensorProduct_witness :
    Algebra.IsPI ℚ (Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ∧
      (∀ n : ℕ,
        unitalCodim ℚ (Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) n ≤ 81 ^ n) ∧
      ¬ Algebra.IsPI ℚ (FreeAlgebra ℚ ℕ ⊗[ℚ] ℚ) := by
  let c₄ : Equiv.Perm (Fin 4) → ℚ := fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℚ)
  have hc₄_1 : c₄ 1 = 1 := by simp [c₄]
  have hc₄_ne : c₄ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 1
    rw [hc₄_1] at h1
    exact one_ne_zero h1
  have hsat₄ : Algebra.SatisfiesPoly ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (FreeAlgebra.multilinearPoly ℚ c₄) := fun M ↦ by
    have hst := Matrix.standardIdentity_four_fin_two M
    rw [Algebra.standardIdentity_def] at hst
    rw [FreeAlgebra.lift_multilinearPoly]
    refine hst.symm ▸ Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def]
  have hunit₄ : (FreeAlgebra.multilinearPoly ℚ c₄).HasUnitWordCoeff :=
    FreeAlgebra.hasUnitWordCoeff_multilinearPoly_iff.mpr ⟨1, by rw [hc₄_1]; exact isUnit_one⟩
  have hpiM₂ : Algebra.IsPI ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    Algebra.IsPI.of_satisfiesPoly_fin hunit₄ hsat₄
  have hcodimM₂ : ∀ n : ℕ, unitalCodim ℚ (Matrix (Fin 2) (Fin 2) ℚ) n ≤ 9 ^ n := fun n ↦ by
    have h := multilinearCodimension_piAlgebra_expUpperBound (d := 4) (by decide) hc₄_ne hsat₄ n
    simpa only [show (4 - 1 : ℕ) ^ (2 * n) = 9 ^ n by rw [pow_mul]; norm_num] using h
  refine ⟨regevTheorem_tensorProduct_piAlgebras_isPI ℚ _ _, fun n ↦ ?_, ?_⟩
  · calc
      unitalCodim ℚ (Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) n
        ≤ unitalCodim ℚ (Matrix (Fin 2) (Fin 2) ℚ) n *
            unitalCodim ℚ (Matrix (Fin 2) (Fin 2) ℚ) n :=
          unitalCodim_tensorProduct_le ℚ _ _ n
      _ ≤ 9 ^ n * 9 ^ n := Nat.mul_le_mul (hcodimM₂ n) (hcodimM₂ n)
      _ = 81 ^ n := by rw [← mul_pow]; norm_num
  · intro hpi
    have hfree : Algebra.IsPI ℚ (FreeAlgebra ℚ ℕ) :=
      Algebra.IsPI.of_injective (Algebra.TensorProduct.includeLeft :
        FreeAlgebra ℚ ℕ →ₐ[ℚ] FreeAlgebra ℚ ℕ ⊗[ℚ] ℚ)
        (fun x y hxy ↦ by
          have h := congrArg (TensorProduct.rid ℚ (FreeAlgebra ℚ ℕ)) hxy
          simpa using h)
    exact Algebra.not_isPI_freeAlgebra_nat hfree

example :
    Algebra.IsPI ℚ (Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ∧
      (∀ n : ℕ,
        unitalCodim ℚ (Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) n ≤ 81 ^ n) ∧
      ¬ Algebra.IsPI ℚ (FreeAlgebra ℚ ℕ ⊗[ℚ] ℚ) :=
  regevCodimension_tensorProduct_witness

end Witnesses

end PaperLib.RingTheory.PolynomialIdentity
