module

public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Defs
public import PaperLib.AlgebraicTopology.ToricTopology.QuasitoricCohomology

import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Cohomology
import Mathlib.Tactic.FinCases

/-!
# Characteristic Pairs and Quasitoric Cohomology of Generalized Bott Towers

This module connects $h$-stage generalized Bott towers
(`PaperLib.AlgebraicTopology.GeneralizedBottTower`) to the Davis--Januszkiewicz quasitoric
framework (`PaperLib.AlgebraicTopology.ToricTopology.{Quasitoric,QuasitoricCohomology}`) over the
product of standard simplices $\prod_{i=0}^{h-1} \Delta^{n_i}$:
1. The integral characteristic linear map `GeneralizedBottTower.bottCharMap`, acting as the
   identity block on coordinate facets $\langle i, r.\mathrm{castSucc} \rangle$ and as the reduced
   characteristic matrix $\Lambda_* = -A^T$ on slanted facets $\langle k, \mathrm{last} \rangle$,
   specializing on `trivialGeneralizedBottTower` to `TopologicalSpace.piCharMap` of
   `TopologicalSpace.stdSimplexCharMap`.
2. Unimodular splitting `GeneralizedBottTower.isUnimodularlySplit_bottCharMap` on
   `AlgebraicTopology.prodSimplexLowerSet B.fiberDim`, proved by lower-triangular recursion across
   stages.
3. The graded $R$-algebra isomorphism `GeneralizedBottTower.bottToQuasitoricCohomologyAlgEquiv`
   identifying `B.BottCohomologyRing R` with
   `AlgebraicTopology.QuasitoricCohomologyRing (prodSimplexLowerSet B.fiberDim) B.bottCharMap R`,
   mapping each generator $x_i$ to the $i$-th slanted facet variable and preserving every
   homogeneous degree.

## Main declarations

- `PaperLib.AlgebraicTopology.GeneralizedBottTower.bottCharMap`,
  `bottCharMap_classicalSingle_castSucc`, `bottCharMap_classicalSingle_last`,
  `bottCharMap_trivialGeneralizedBottTower_eq_piCharMap`:
  integral characteristic map of a generalized Bott tower and trivial-tower specialization.
- `PaperLib.AlgebraicTopology.GeneralizedBottTower.isUnimodularlySplit_bottCharMap`:
  unimodularity of `bottCharMap` on `prodSimplexLowerSet B.fiberDim`.
- `PaperLib.AlgebraicTopology.GeneralizedBottTower.charLinearForm_bottCharMap`,
  `bottQuasitoricVar_castSucc_eq`, `bottToQuasitoricCohomologyAlgEquiv`,
  `isGradedRingEquiv_bottToQuasitoricCohomologyAlgEquiv`:
  graded $R$-algebra isomorphism between Borel--Hirzebruch and Davis--Januszkiewicz cohomology
  rings.
- `PaperLib.AlgebraicTopology.GeneralizedBottTower.instNontrivialQuasitoricCohomologyRingBott`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.bottCharMap_twoStageBottTower_last_zero`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.twoStageBottTower_quasitoricVar_ne_zero`:
  nontriviality and concrete $2$-stage Bott tower witnesses.
-/

public section

open AlgebraicTopology

namespace PaperLib.AlgebraicTopology
namespace GeneralizedBottTower

section CharacteristicMap

variable {h : ℕ}

/-- Integral characteristic linear map
$\Lambda_B : \mathbb{Z}^{\Sigma_i \mathrm{Fin}(n_i + 1)} \to
  \mathbb{Z}^{\Sigma_i \mathrm{Fin}\,n_i}$
associated to an $h$-stage generalized Bott tower $B$ over $\prod_{i=0}^{h-1} \Delta^{n_i}$:
it sends coordinate facet $\langle i, r.\mathrm{castSucc} \rangle$ to the basis vector
$\langle i, r \rangle$ and slanted facet $\langle k, \mathrm{last} \rangle$ to the column
$q \mapsto -A^T_{q, k}$ (`-B.associatedMatrixEntry q.1 q.2 k`). -/
def bottCharMap (B : GeneralizedBottTower h) :
    ((Σ i : Fin h, Fin (B.fiberDim i + 1)) → ℤ) →ₗ[ℤ]
      ((Σ i : Fin h, Fin (B.fiberDim i)) → ℤ) where
  toFun u q :=
    u ⟨q.1, q.2.castSucc⟩ -
      ∑ k : Fin h, B.associatedMatrixEntry q.1 q.2 k * u ⟨k, Fin.last (B.fiberDim k)⟩
  map_add' u v := funext fun q ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c u := funext fun q ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm, ← Finset.mul_sum]; ring

lemma bottCharMap_def (B : GeneralizedBottTower h)
    (u : (Σ i : Fin h, Fin (B.fiberDim i + 1)) → ℤ) (q : Σ i : Fin h, Fin (B.fiberDim i)) :
    B.bottCharMap u q = u ⟨q.1, q.2.castSucc⟩ -
      ∑ k : Fin h, B.associatedMatrixEntry q.1 q.2 k * u ⟨k, Fin.last (B.fiberDim k)⟩ := by rfl

@[simp, grind =] lemma bottCharMap_apply (B : GeneralizedBottTower h)
    (u : (Σ i : Fin h, Fin (B.fiberDim i + 1)) → ℤ) (q : Σ i : Fin h, Fin (B.fiberDim i)) :
    B.bottCharMap u q = u ⟨q.1, q.2.castSucc⟩ -
      ∑ k : Fin h, B.associatedMatrixEntry q.1 q.2 k * u ⟨k, Fin.last (B.fiberDim k)⟩ := by rfl

/-- On a coordinate facet basis vector `⟨i, r.castSucc⟩`, `B.bottCharMap` acts as the identity
block `Pi.classicalSingle ⟨i, r⟩ 1`. -/
@[simp, grind =] theorem bottCharMap_classicalSingle_castSucc (B : GeneralizedBottTower h)
    (i : Fin h) (r : Fin (B.fiberDim i)) :
    B.bottCharMap (Pi.classicalSingle (⟨i, r.castSucc⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) 1) =
      Pi.classicalSingle (⟨i, r⟩ : Σ a : Fin h, Fin (B.fiberDim a)) 1 := by
  ext ⟨j, s⟩
  rw [bottCharMap_apply]
  have hsum : ∑ k : Fin h, B.associatedMatrixEntry j s k *
      Pi.classicalSingle (α := ℤ) (⟨i, r.castSucc⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) 1
        ⟨k, Fin.last (B.fiberDim k)⟩ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hne : (⟨k, Fin.last (B.fiberDim k)⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) ≠
          ⟨i, r.castSucc⟩ := fun heq ↦ by
        rcases Sigma.mk.inj heq with ⟨rfl, h2⟩
        exact (Fin.castSucc_ne_last r) (eq_of_heq h2).symm
      rw [Pi.classicalSingle_eq_of_ne hne, mul_zero]
  rw [hsum, sub_zero]
  by_cases hji : (⟨j, s⟩ : Σ a : Fin h, Fin (B.fiberDim a)) = ⟨i, r⟩
  · rcases Sigma.mk.inj hji with ⟨rfl, h2⟩
    rcases eq_of_heq h2 with rfl
    rw [Pi.classicalSingle_eq_same, Pi.classicalSingle_eq_same]
  · have hne : (⟨j, s.castSucc⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) ≠ ⟨i, r.castSucc⟩ :=
      fun heq ↦ hji <| by
        rcases Sigma.mk.inj heq with ⟨rfl, h2⟩
        exact congrArg (Sigma.mk j) (Fin.castSucc_injective _ (eq_of_heq h2))
    rw [Pi.classicalSingle_eq_of_ne hne, Pi.classicalSingle_eq_of_ne hji]

/-- On a slanted facet basis vector `⟨k, Fin.last (B.fiberDim k)⟩`, `B.bottCharMap` evaluates to
the negative associated matrix column `q ↦ -B.associatedMatrixEntry q.1 q.2 k`. -/
@[simp, grind =] theorem bottCharMap_classicalSingle_last (B : GeneralizedBottTower h) (k : Fin h) :
    B.bottCharMap (Pi.classicalSingle
        (⟨k, Fin.last (B.fiberDim k)⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) 1) =
      fun q ↦ -B.associatedMatrixEntry q.1 q.2 k := by
  ext ⟨j, s⟩
  rw [bottCharMap_apply]
  have hcast : Pi.classicalSingle (α := ℤ)
      (⟨k, Fin.last (B.fiberDim k)⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) 1 ⟨j, s.castSucc⟩ = 0 :=
    Pi.classicalSingle_eq_of_ne (fun heq ↦ by
      rcases Sigma.mk.inj heq with ⟨rfl, h2⟩
      exact Fin.castSucc_ne_last s (eq_of_heq h2)) 1
  rw [hcast, zero_sub, Finset.sum_eq_single k]
  · rw [Pi.classicalSingle_eq_same, mul_one]
  · intro m _ hmk
    have hne : (⟨m, Fin.last (B.fiberDim m)⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) ≠
        ⟨k, Fin.last (B.fiberDim k)⟩ := fun heq ↦ hmk (congrArg Sigma.fst heq)
    rw [Pi.classicalSingle_eq_of_ne hne, mul_zero]
  · intro habs; exact (habs (Finset.mem_univ k)).elim

/-- On the trivial generalized Bott tower, `bottCharMap` coincides with the block-diagonal product
characteristic map `TopologicalSpace.piCharMap (fun i ↦ TopologicalSpace.stdSimplexCharMap (n i))`.
-/
theorem bottCharMap_trivialGeneralizedBottTower_eq_piCharMap (n : Fin h → ℕ)
    (hn : ∀ i : Fin h, 0 < n i) :
    (trivialGeneralizedBottTower n hn).bottCharMap =
      TopologicalSpace.piCharMap fun i ↦ TopologicalSpace.stdSimplexCharMap (n i) := by
  refine LinearMap.ext fun u ↦ funext fun ⟨i, r⟩ ↦ ?_
  change u ⟨i, r.castSucc⟩ -
      ∑ k : Fin h, (trivialGeneralizedBottTower n hn).associatedMatrixEntry i r k *
        u ⟨k, Fin.last ((trivialGeneralizedBottTower n hn).fiberDim k)⟩ =
    u ⟨i, r.castSucc⟩ - u ⟨i, Fin.last ((trivialGeneralizedBottTower n hn).fiberDim i)⟩
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [associatedMatrixEntry_self, one_mul]
  · intro k _ hki
    rw [associatedMatrixEntry_of_ne _ _ hki]
    have hexp : (trivialGeneralizedBottTower n hn).exponent i r k = 0 :=
      trivialGeneralizedBottTower_exponent n hn i r k
    rw [hexp, zero_mul]
  · intro habs; exact (habs (Finset.mem_univ i)).elim

private def recoverLastLin (B : GeneralizedBottTower h)
    (miss : ∀ i : Fin h, Fin (B.fiberDim i + 1)) :
    (m : ℕ) → m < h → (((Σ i : Fin h, Fin (B.fiberDim i)) → ℤ) →ₗ[ℤ] ℤ)
  | m, hm =>
    let i : Fin h := ⟨m, hm⟩
    Fin.lastCases
      0
      (fun r₀ ↦
        -(LinearMap.proj (⟨i, r₀⟩ : Σ a : Fin h, Fin (B.fiberDim a))) -
          ∑ k : Fin m,
            B.exponent i r₀ ⟨k.val, Nat.lt_trans k.isLt hm⟩ •
              recoverLastLin B miss k.val (Nat.lt_trans k.isLt hm))
      (miss i)

private lemma recoverLastLin_bottCharMap_zeroExtend (B : GeneralizedBottTower h)
    {σ : Finset (Σ i : Fin h, Fin (B.fiberDim i + 1))}
    (miss : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (hmiss : ∀ i : Fin h, (⟨i, miss i⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) ∉ (σ : Set _))
    (u : ↥(σ : Set (Σ i : Fin h, Fin (B.fiberDim i + 1))) → ℤ) :
    ∀ (m : ℕ) (hm : m < h),
      recoverLastLin B miss m hm
          (B.bottCharMap
            (LinearMap.zeroExtend ℤ (σ : Set (Σ a : Fin h, Fin (B.fiberDim a + 1))) u)) =
        LinearMap.zeroExtend ℤ (σ : Set (Σ a : Fin h, Fin (B.fiberDim a + 1))) u
          ⟨⟨m, hm⟩, Fin.last (B.fiberDim ⟨m, hm⟩)⟩ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let i : Fin h := ⟨m, hm⟩
    let w : (Σ a : Fin h, Fin (B.fiberDim a + 1)) → ℤ := LinearMap.zeroExtend ℤ (σ : Set _) u
    have hmiss_i : (⟨i, miss i⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) ∉ (σ : Set _) := hmiss i
    unfold recoverLastLin
    revert hmiss_i
    refine Fin.lastCases (motive := fun s ↦
        (⟨i, s⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) ∉ (σ : Set _) →
        (Fin.lastCases (motive := fun _ ↦ (((Σ a : Fin h, Fin (B.fiberDim a)) → ℤ) →ₗ[ℤ] ℤ)) 0
          (fun r₀ ↦ -(LinearMap.proj (⟨i, r₀⟩ : Σ a : Fin h, Fin (B.fiberDim a))) -
            ∑ k : Fin m, B.exponent i r₀ ⟨k.val, Nat.lt_trans k.isLt hm⟩ •
              recoverLastLin B miss k.val (Nat.lt_trans k.isLt hm)) s)
          (B.bottCharMap w) = w ⟨i, Fin.last (B.fiberDim i)⟩) ?_ (fun r₀ ↦ ?_) (miss i)
    · intro hnot
      rw [Fin.lastCases_last, LinearMap.zero_apply]
      exact (LinearMap.zeroExtend_apply_notMem u hnot).symm
    · intro hnot
      rw [Fin.lastCases_castSucc, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.proj_apply,
        LinearMap.sum_apply, bottCharMap_apply]
      have hcast0 : w ⟨i, r₀.castSucc⟩ = 0 := LinearMap.zeroExtend_apply_notMem u hnot
      rw [hcast0, zero_sub, neg_neg]
      have hsum_split : ∑ k : Fin h, B.associatedMatrixEntry i r₀ k * w ⟨k, Fin.last _⟩ =
          w ⟨i, Fin.last (B.fiberDim i)⟩ +
            ∑ k : Fin m, B.exponent i r₀ ⟨k.val, Nat.lt_trans k.isLt hm⟩ *
              w ⟨⟨k.val, Nat.lt_trans k.isLt hm⟩, Fin.last _⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), associatedMatrixEntry_self, one_mul]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.erase i) (p := fun k ↦ k < i)]
        have hgt0 : ∑ k ∈ (Finset.univ.erase i).filter (fun k ↦ ¬ k < i),
            B.associatedMatrixEntry i r₀ k * w ⟨k, Fin.last _⟩ = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rcases Finset.mem_filter.mp hk with ⟨her, hnotlt⟩
            have hne : k ≠ i := (Finset.mem_erase.mp her).1
            have hik : i < k := lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
            rw [associatedMatrixEntry_of_gt B r₀ hik, zero_mul]
        rw [hgt0, add_zero]
        refine Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
          (fun k _ ↦ ⟨⟨k.val, Nat.lt_trans k.isLt hm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨fun heq ↦ Nat.ne_of_lt k.isLt (congrArg Fin.val heq), Finset.mem_univ _⟩, k.isLt⟩,
            Fin.ext rfl⟩)
          fun k hk ↦ ?_
        have hlt : k < i := (Finset.mem_filter.mp hk).2
        rw [associatedMatrixEntry_of_lt B r₀ hlt]
      rw [hsum_split]
      have hih : ∑ k : Fin m, (B.exponent i r₀ ⟨k.val, Nat.lt_trans k.isLt hm⟩ •
            recoverLastLin B miss k.val (Nat.lt_trans k.isLt hm)) (B.bottCharMap w) =
          ∑ k : Fin m, B.exponent i r₀ ⟨k.val, Nat.lt_trans k.isLt hm⟩ *
            w ⟨⟨k.val, Nat.lt_trans k.isLt hm⟩, Fin.last _⟩ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [LinearMap.smul_apply, smul_eq_mul, ih k.val k.isLt (Nat.lt_trans k.isLt hm)]
      rw [hih, add_sub_cancel_right]

/-- `B.bottCharMap` is unimodularly split on the face lower set
`AlgebraicTopology.prodSimplexLowerSet B.fiberDim` of $\prod_{i=0}^{h-1} \Delta^{n_i}$. -/
theorem isUnimodularlySplit_bottCharMap (B : GeneralizedBottTower h) :
    B.bottCharMap.IsUnimodularlySplit (prodSimplexLowerSet B.fiberDim) := by
  rw [LinearMap.isUnimodularlySplit_iff]
  intro σ hσ
  rw [mem_prodSimplexLowerSet_iff] at hσ
  choose miss hmiss using hσ
  let retract : ((Σ i : Fin h, Fin (B.fiberDim i)) → ℤ) →ₗ[ℤ]
      (↥(σ : Set (Σ i : Fin h, Fin (B.fiberDim i + 1))) → ℤ) :=
    LinearMap.pi fun p ↦
      Fin.lastCases
        (recoverLastLin B miss p.1.1.val p.1.1.isLt)
        (fun r ↦ LinearMap.proj (⟨p.1.1, r⟩ : Σ a : Fin h, Fin (B.fiberDim a)) +
          ∑ k : Fin h, B.associatedMatrixEntry p.1.1 r k • recoverLastLin B miss k.val k.isLt)
        p.1.2
  refine ⟨retract, LinearMap.ext fun u ↦ funext fun ⟨⟨i, s⟩, hi⟩ ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.faceRestrict_apply]
  change (Fin.lastCases
      (motive := fun _ ↦ (((Σ a : Fin h, Fin (B.fiberDim a)) → ℤ) →ₗ[ℤ] ℤ))
      (recoverLastLin B miss i.val i.isLt)
      (fun r ↦ LinearMap.proj (⟨i, r⟩ : Σ a : Fin h, Fin (B.fiberDim a)) +
        ∑ k : Fin h, B.associatedMatrixEntry i r k • recoverLastLin B miss k.val k.isLt) s)
      (B.bottCharMap (LinearMap.zeroExtend ℤ (σ : Set _) u)) = u ⟨⟨i, s⟩, hi⟩
  refine Fin.lastCases
    (motive := fun s ↦ ∀ hs : (⟨i, s⟩ : Σ a, Fin (B.fiberDim a + 1)) ∈ (σ : Set _),
      (Fin.lastCases (motive := fun _ ↦ (((Σ a : Fin h, Fin (B.fiberDim a)) → ℤ) →ₗ[ℤ] ℤ))
        (recoverLastLin B miss i.val i.isLt)
        (fun r ↦ LinearMap.proj (⟨i, r⟩ : Σ a : Fin h, Fin (B.fiberDim a)) +
          ∑ k : Fin h, B.associatedMatrixEntry i r k • recoverLastLin B miss k.val k.isLt) s)
        (B.bottCharMap (LinearMap.zeroExtend ℤ (σ : Set _) u)) = u ⟨⟨i, s⟩, hs⟩)
    (fun hlast ↦ by
      rw [Fin.lastCases_last, recoverLastLin_bottCharMap_zeroExtend B miss hmiss u i.val i.isLt,
        LinearMap.zeroExtend_apply_mem u hlast])
    (fun r hcast ↦ by
      rw [Fin.lastCases_castSucc, LinearMap.add_apply, LinearMap.proj_apply, LinearMap.sum_apply,
        bottCharMap_apply]
      have hsum : ∑ k : Fin h, (B.associatedMatrixEntry i r k •
            recoverLastLin B miss k.val k.isLt)
            (B.bottCharMap
              (LinearMap.zeroExtend ℤ (σ : Set (Σ a : Fin h, Fin (B.fiberDim a + 1))) u)) =
          ∑ k : Fin h, B.associatedMatrixEntry i r k *
            LinearMap.zeroExtend ℤ (σ : Set (Σ a : Fin h, Fin (B.fiberDim a + 1))) u
              ⟨k, Fin.last (B.fiberDim k)⟩ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [LinearMap.smul_apply, smul_eq_mul,
            recoverLastLin_bottCharMap_zeroExtend B miss hmiss u k.val k.isLt]
      rw [hsum, sub_add_cancel, LinearMap.zeroExtend_apply_mem u hcast]) s hi

end CharacteristicMap

section QuasitoricCohomologyIso

variable {h : ℕ}

/-- Explicit formula for the characteristic linear form of `B.bottCharMap` at `q = ⟨i, r⟩`:
`X ⟨i, r.castSucc⟩ - ∑ k, A^T_{q, k} • X ⟨k, Fin.last _⟩`. -/
theorem charLinearForm_bottCharMap (B : GeneralizedBottTower h) (R : Type*) [CommRing R]
    (q : Σ i : Fin h, Fin (B.fiberDim i)) :
    charLinearForm B.bottCharMap R q =
      MvPolynomial.X ⟨q.1, q.2.castSucc⟩ -
        ∑ k : Fin h, (B.associatedMatrixEntry q.1 q.2 k : R) •
          MvPolynomial.X ⟨k, Fin.last (B.fiberDim k)⟩ := by
  rcases q with ⟨i, r⟩
  rw [charLinearForm_def, Fintype.sum_sigma]
  have hsplit : ∀ k : Fin h,
      ∑ s : Fin (B.fiberDim k + 1),
          (B.bottCharMap (Pi.classicalSingle
            (⟨k, s⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) 1) ⟨i, r⟩ : R) •
            (MvPolynomial.X (⟨k, s⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) : MvPolynomial _ R) =
        (∑ s : Fin (B.fiberDim k),
          (B.bottCharMap (Pi.classicalSingle
            (⟨k, s.castSucc⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) 1) ⟨i, r⟩ : R) •
            (MvPolynomial.X (⟨k, s.castSucc⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) :
              MvPolynomial _ R)) -
          (B.associatedMatrixEntry i r k : R) •
            MvPolynomial.X (⟨k, Fin.last (B.fiberDim k)⟩ : Σ a : Fin h, Fin (B.fiberDim a + 1)) :=
    fun k ↦ by
      rw [Fin.sum_univ_castSucc, bottCharMap_classicalSingle_last]
      simp [sub_eq_add_neg]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · rw [bottCharMap_classicalSingle_castSucc, Pi.classicalSingle_eq_same, Int.cast_one, one_smul]
    · intro s _ hsr
      have hne : (⟨i, r⟩ : Σ a : Fin h, Fin (B.fiberDim a)) ≠ ⟨i, s⟩ :=
        fun heq ↦ hsr (eq_of_heq (Sigma.mk.inj heq).2).symm
      rw [bottCharMap_classicalSingle_castSucc, Pi.classicalSingle_eq_of_ne hne, Int.cast_zero,
        zero_smul]
    · intro habs; exact (habs (Finset.mem_univ r)).elim
  · intro k _ hki
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : (⟨i, r⟩ : Σ a : Fin h, Fin (B.fiberDim a)) ≠ ⟨k, s⟩ :=
      fun heq ↦ hki (congrArg Sigma.fst heq).symm
    rw [bottCharMap_classicalSingle_castSucc, Pi.classicalSingle_eq_of_ne hne, Int.cast_zero,
      zero_smul]
  · intro habs; exact (habs (Finset.mem_univ i)).elim

/-- In `QuasitoricCohomologyRing (prodSimplexLowerSet B.fiberDim) B.bottCharMap R`, each coordinate
facet variable `var ⟨i, r.castSucc⟩` equals `var ⟨i, Fin.last _⟩ + ∑ k, a^i_{r, k} • var ⟨k, last⟩`.
-/
theorem bottQuasitoricVar_castSucc_eq (B : GeneralizedBottTower h) (R : Type*) [CommRing R]
    (i : Fin h) (r : Fin (B.fiberDim i)) :
    quasitoricCohomologyVar (prodSimplexLowerSet B.fiberDim) B.bottCharMap R ⟨i, r.castSucc⟩ =
      quasitoricCohomologyVar (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
          ⟨i, Fin.last (B.fiberDim i)⟩ +
        ∑ k : Fin h, (B.exponent i r k : R) •
          quasitoricCohomologyVar (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
            ⟨k, Fin.last (B.fiberDim k)⟩ := by
  have hlin := quasitoricCohomologyMk_charLinearForm_eq_zero
    (prodSimplexLowerSet B.fiberDim) B.bottCharMap R ⟨i, r⟩
  rw [charLinearForm_bottCharMap, map_sub, quasitoricCohomologyMk_X, map_sum] at hlin
  have hsub := sub_eq_zero.mp hlin
  rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), map_smul, associatedMatrixEntry_self,
    Int.cast_one, one_smul, quasitoricCohomologyMk_X]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), B.exponent_eq_zero_of_ge i r i le_rfl,
    Int.cast_zero, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [map_smul, associatedMatrixEntry_of_ne B r (Finset.mem_erase.mp hk).1,
    quasitoricCohomologyMk_X]

private noncomputable def bottStageToFacetPoly (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] :
    MvPolynomial (Fin h) R →ₐ[R] MvPolynomial (Σ i : Fin h, Fin (B.fiberDim i + 1)) R :=
  MvPolynomial.rename fun i : Fin h ↦ (⟨i, Fin.last (B.fiberDim i)⟩ : Σ a, Fin (B.fiberDim a + 1))

private noncomputable def bottFacetToStagePoly (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] :
    MvPolynomial (Σ i : Fin h, Fin (B.fiberDim i + 1)) R →ₐ[R] MvPolynomial (Fin h) R :=
  MvPolynomial.aeval fun p : Σ i : Fin h, Fin (B.fiberDim i + 1) ↦
    Fin.lastCases (MvPolynomial.X p.1)
      (fun r ↦ MvPolynomial.X p.1 + B.lineBundleRootPoly R p.1 r) p.2

private lemma bottFacetToStagePoly_isHomogeneous (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] {d : ℕ} {p : MvPolynomial (Σ i : Fin h, Fin (B.fiberDim i + 1)) R}
    (hp : p.IsHomogeneous d) :
    (bottFacetToStagePoly B R p).IsHomogeneous d := by
  have h := hp.aeval (fun p : Σ i : Fin h, Fin (B.fiberDim i + 1) ↦
      Fin.lastCases (MvPolynomial.X p.1)
        (fun r ↦ MvPolynomial.X p.1 + B.lineBundleRootPoly R p.1 r) p.2)
    fun ⟨i, s⟩ ↦ by
      refine Fin.lastCases ?_ (fun r ↦ ?_) s
      · simpa using MvPolynomial.isHomogeneous_X R i
      · simpa using
          (MvPolynomial.isHomogeneous_X R i).add (B.isHomogeneous_lineBundleRootPoly R i r)
  simpa [bottFacetToStagePoly] using h

private lemma bottFacetToStagePoly_charLinearForm (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] (q : Σ i : Fin h, Fin (B.fiberDim i)) :
    bottFacetToStagePoly B R (charLinearForm B.bottCharMap R q) = 0 := by
  rcases q with ⟨i, r⟩
  rw [charLinearForm_bottCharMap, map_sub, map_sum]
  have hlhs : bottFacetToStagePoly B R (MvPolynomial.X ⟨i, r.castSucc⟩) =
      MvPolynomial.X i + B.lineBundleRootPoly R i r := by
    simp [bottFacetToStagePoly]
  have hrhs : ∑ k : Fin h, bottFacetToStagePoly B R
        ((B.associatedMatrixEntry i r k : R) • MvPolynomial.X ⟨k, Fin.last (B.fiberDim k)⟩) =
      MvPolynomial.X i + B.lineBundleRootPoly R i r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), map_smul, associatedMatrixEntry_self,
      Int.cast_one, one_smul]
    have hlast : ∀ k : Fin h, bottFacetToStagePoly B R
        (MvPolynomial.X ⟨k, Fin.last (B.fiberDim k)⟩) = MvPolynomial.X k := fun k ↦ by
      simp [bottFacetToStagePoly]
    rw [hlast i, lineBundleRootPoly_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      B.exponent_eq_zero_of_ge i r i le_rfl, Int.cast_zero, zero_smul, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [map_smul, associatedMatrixEntry_of_ne B r (Finset.mem_erase.mp hk).1, hlast k]
  rw [hlhs, hrhs, sub_self]

private lemma bottStageToFacet_mk_stageRelationPoly (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] (i : Fin h) :
    quasitoricCohomologyMk (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
      (bottStageToFacetPoly B R (B.stageRelationPoly R i)) = 0 := by
  rw [stageRelationPoly_def, map_mul, map_mul, map_prod, map_prod]
  have hX : ∀ k : Fin h, quasitoricCohomologyMk (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
      (bottStageToFacetPoly B R (MvPolynomial.X k)) =
      quasitoricCohomologyVar (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
        ⟨k, Fin.last (B.fiberDim k)⟩ := fun k ↦ by
    rw [bottStageToFacetPoly, MvPolynomial.rename_X, quasitoricCohomologyMk_X]
  rw [hX i]
  have hterm : ∀ r : Fin (B.fiberDim i),
      quasitoricCohomologyMk (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
        (bottStageToFacetPoly B R (MvPolynomial.X i + B.lineBundleRootPoly R i r)) =
      quasitoricCohomologyVar (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
        ⟨i, r.castSucc⟩ := fun r ↦ by
    rw [map_add, map_add, hX i, lineBundleRootPoly_def, map_sum, map_sum,
      bottQuasitoricVar_castSucc_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, hX k]
  rw [Finset.prod_congr rfl fun r _ ↦ hterm r]
  let emb : Fin (B.fiberDim i + 1) ↪ Σ a : Fin h, Fin (B.fiberDim a + 1) :=
    ⟨fun s ↦ ⟨i, s⟩, fun _ _ heq ↦ eq_of_heq (Sigma.mk.inj heq).2⟩
  have hT : ((Finset.univ.map emb : Finset _) : Set _) ∉ prodSimplexLowerSet B.fiberDim := by
    rw [mem_prodSimplexLowerSet_iff]; push Not
    exact ⟨i, fun s ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩)⟩
  have hsr := quasitoricCohomologyMk_squarefreeMonomial_eq_zero B.bottCharMap R hT
  rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_map, map_prod, Fin.prod_univ_castSucc,
    mul_comm] at hsr
  exact hsr

/-- Canonical graded $R$-algebra isomorphism identifying the Borel--Hirzebruch cohomology ring
`B.BottCohomologyRing R` with the Davis--Januszkiewicz quasitoric cohomology ring
`QuasitoricCohomologyRing (prodSimplexLowerSet B.fiberDim) B.bottCharMap R`. -/
noncomputable def bottToQuasitoricCohomologyAlgEquiv (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] :
    B.BottCohomologyRing R ≃ₐ[R]
      QuasitoricCohomologyRing (prodSimplexLowerSet B.fiberDim) B.bottCharMap R :=
  AlgEquiv.ofAlgHom
    (B.bottCohomologyLift R
      ((quasitoricCohomologyMk (prodSimplexLowerSet B.fiberDim) B.bottCharMap R).comp
        (bottStageToFacetPoly B R))
      (fun i ↦ bottStageToFacet_mk_stageRelationPoly B R i))
    (Ideal.Quotient.liftₐ
      (quasitoricCohomologyIdeal (prodSimplexLowerSet B.fiberDim) B.bottCharMap R)
      ((B.bottCohomologyMk R).comp (bottFacetToStagePoly B R))
      fun _ hp ↦ algHom_eq_zero_of_mem_quasitoricCohomologyIdeal _
        (fun S hS ↦ by
          rw [mem_prodSimplexLowerSet_iff] at hS; push Not at hS; obtain ⟨i, hi⟩ := hS
          let emb : Fin (B.fiberDim i + 1) ↪ Σ a : Fin h, Fin (B.fiberDim a + 1) :=
            ⟨fun s ↦ ⟨i, s⟩, fun _ _ heq ↦ eq_of_heq (Sigma.mk.inj heq).2⟩
          have hsub : Finset.univ.map emb ⊆ S := fun p hp ↦ by
            obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hp; exact Finset.mem_coe.mp (hi s)
          obtain ⟨q, hq⟩ := MvPolynomial.squarefreeMonomial_dvd_of_subset R hsub
          rw [AlgHom.comp_apply, hq, map_mul, map_mul]
          have hrel : bottFacetToStagePoly B R
              (MvPolynomial.squarefreeMonomial R (Finset.univ.map emb)) =
              B.stageRelationPoly R i := by
            rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_map, map_prod,
              Fin.prod_univ_castSucc, mul_comm, stageRelationPoly_def]
            have hlast : bottFacetToStagePoly B R (MvPolynomial.X (emb (Fin.last (B.fiberDim i)))) =
                MvPolynomial.X i := by
              change bottFacetToStagePoly B R (MvPolynomial.X ⟨i, Fin.last (B.fiberDim i)⟩) = _
              simp [bottFacetToStagePoly]
            rw [hlast]
            congr 1
            refine Finset.prod_congr rfl fun r _ ↦ by
              change bottFacetToStagePoly B R (MvPolynomial.X ⟨i, r.castSucc⟩) = _
              simp [bottFacetToStagePoly]
          rw [hrel, bottCohomologyMk_stageRelationPoly, zero_mul])
        (fun q ↦ by rw [AlgHom.comp_apply, bottFacetToStagePoly_charLinearForm, map_zero]) hp)
    (Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun ⟨i, s⟩ ↦ by
      change quasitoricCohomologyMk (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
          (bottStageToFacetPoly B R (bottFacetToStagePoly B R (MvPolynomial.X ⟨i, s⟩))) =
        quasitoricCohomologyVar (prodSimplexLowerSet B.fiberDim) B.bottCharMap R ⟨i, s⟩
      refine Fin.lastCases ?_ (fun r ↦ ?_) s
      · simp [bottFacetToStagePoly, bottStageToFacetPoly]
      · have hev : bottFacetToStagePoly B R (MvPolynomial.X ⟨i, r.castSucc⟩) =
            MvPolynomial.X i + B.lineBundleRootPoly R i r := by simp [bottFacetToStagePoly]
        rw [hev, map_add, map_add, bottQuasitoricVar_castSucc_eq, lineBundleRootPoly_def,
          map_sum, map_sum]
        have hX : ∀ k : Fin h,
            quasitoricCohomologyMk (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
              (bottStageToFacetPoly B R (MvPolynomial.X k)) =
            quasitoricCohomologyVar (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
              ⟨k, Fin.last (B.fiberDim k)⟩ := fun k ↦ by
          rw [bottStageToFacetPoly, MvPolynomial.rename_X, quasitoricCohomologyMk_X]
        rw [hX i]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, hX k])
    (bottCohomologyAlgHom_ext fun i ↦ by
      change B.bottCohomologyMk R
          (bottFacetToStagePoly B R (bottStageToFacetPoly B R (MvPolynomial.X i))) =
        B.bottCohomologyMk R (MvPolynomial.X i)
      simp [bottStageToFacetPoly, bottFacetToStagePoly])

@[simp, grind =] lemma bottToQuasitoricCohomologyAlgEquiv_mk (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] (p : MvPolynomial (Fin h) R) :
    B.bottToQuasitoricCohomologyAlgEquiv R (B.bottCohomologyMk R p) =
      quasitoricCohomologyMk (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
        (MvPolynomial.rename
          (fun i : Fin h ↦ (⟨i, Fin.last (B.fiberDim i)⟩ : Σ a, Fin (B.fiberDim a + 1))) p) := by
  rfl

/-- `bottToQuasitoricCohomologyAlgEquiv` sends the $i$-th Bott cohomology generator $x_i$ to the
$i$-th slanted facet variable `var ⟨i, Fin.last (B.fiberDim i)⟩`. -/
@[simp, grind =] theorem bottToQuasitoricCohomologyAlgEquiv_gen (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] (i : Fin h) :
    B.bottToQuasitoricCohomologyAlgEquiv R (B.bottCohomologyGen R i) =
      quasitoricCohomologyVar (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
        ⟨i, Fin.last (B.fiberDim i)⟩ := by
  rw [bottCohomologyGen_def, bottToQuasitoricCohomologyAlgEquiv_mk, MvPolynomial.rename_X,
    quasitoricCohomologyMk_X]

@[simp, grind =] lemma bottToQuasitoricCohomologyAlgEquiv_symm_var_last (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] (i : Fin h) :
    (B.bottToQuasitoricCohomologyAlgEquiv R).symm
        (quasitoricCohomologyVar (prodSimplexLowerSet B.fiberDim) B.bottCharMap R
          ⟨i, Fin.last (B.fiberDim i)⟩) =
      B.bottCohomologyGen R i := by
  rw [← bottToQuasitoricCohomologyAlgEquiv_gen, AlgEquiv.symm_apply_apply]

/-- `bottToQuasitoricCohomologyAlgEquiv` is a graded ring isomorphism identifying
`B.bottHomogeneousSubmodule R d` with `quasitoricHomogeneousSubmodule _ B.bottCharMap R d`. -/
theorem isGradedRingEquiv_bottToQuasitoricCohomologyAlgEquiv (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] :
    IsGradedRingEquiv
      (fun d ↦ (B.bottHomogeneousSubmodule R d : Set (B.BottCohomologyRing R)))
      (fun d ↦ (quasitoricHomogeneousSubmodule (prodSimplexLowerSet B.fiberDim) B.bottCharMap R d :
        Set _))
      (B.bottToQuasitoricCohomologyAlgEquiv R).toRingEquiv := by
  rw [isGradedRingEquiv_iff]
  refine ⟨fun d x hx ↦ ?_, fun d y hy ↦ ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_bottHomogeneousSubmodule_iff.mp hx
    exact mem_quasitoricHomogeneousSubmodule_iff.mpr
      ⟨bottStageToFacetPoly B R p, MvPolynomial.IsHomogeneous.rename_isHomogeneous hp, by rfl⟩
  · obtain ⟨q, hq, rfl⟩ := mem_quasitoricHomogeneousSubmodule_iff.mp hy
    exact mem_bottHomogeneousSubmodule_iff.mpr
      ⟨bottFacetToStagePoly B R q, bottFacetToStagePoly_isHomogeneous B R hq, by rfl⟩

end QuasitoricCohomologyIso

section Witnesses

/-- Over any `[Nontrivial R]`, the quasitoric cohomology ring of any generalized Bott tower $B$
is `Nontrivial`. -/
instance instNontrivialQuasitoricCohomologyRingBott {h : ℕ} (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (QuasitoricCohomologyRing (prodSimplexLowerSet B.fiberDim) B.bottCharMap R) :=
  (B.bottToQuasitoricCohomologyAlgEquiv R).symm.surjective.nontrivial

/-- Concrete $2$-stage Bott tower witness: on `twoStageBottTower 1 1 _ _ (fun _ ↦ a)`, the slanted
column at stage `0` has entry `-a` at coordinate `⟨1, 0⟩`. -/
theorem bottCharMap_twoStageBottTower_last_zero (a : ℤ) :
    (twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ a)).bottCharMap
      (Pi.classicalSingle
        ⟨0, Fin.last ((twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ a)).fiberDim 0)⟩ 1)
      ⟨1, ⟨0, Nat.one_pos⟩⟩ = -a := by
  let B := twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ a)
  rw [bottCharMap_classicalSingle_last]
  exact congrArg Neg.neg
    ((B.associatedMatrixEntry_of_ne (⟨0, Nat.one_pos⟩ : Fin (B.fiberDim 1))
        (by decide : (0 : Fin 2) ≠ 1)).trans
      (twoStageBottTower_exponent_one_zero 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ a)
        ⟨0, Nat.one_pos⟩))

/-- Concrete non-vanishing witness on a twisted $2$-stage Bott tower over $\mathbb{Z}$: the top
slanted facet variable is nonzero. -/
theorem twoStageBottTower_quasitoricVar_ne_zero (a : ℤ) :
    quasitoricCohomologyVar
      (prodSimplexLowerSet (twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ a)).fiberDim)
      (twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ a)).bottCharMap ℤ
      ⟨1, Fin.last ((twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ a)).fiberDim 1)⟩ ≠
      0 := by
  let B := twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ a)
  intro h0
  have hgen : B.bottCohomologyGen ℤ 1 = 0 := by
    have h := congrArg (B.bottToQuasitoricCohomologyAlgEquiv ℤ).symm h0
    rw [bottToQuasitoricCohomologyAlgEquiv_symm_var_last, map_zero] at h
    exact h
  have hc := congrArg (B.h2Coord ℤ 1) hgen
  simp at hc

end Witnesses

end GeneralizedBottTower
end PaperLib.AlgebraicTopology
