module

public import PaperLib.AlgebraicGeometry.FlagVarieties.PluckerIdeal
public import PaperLib.FieldTheory.Transcendence.PurelyTranscendental
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.LinearAlgebra.Grassmannian.PluckerEquivariance
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Data.ZMod.Defs
public import TauCeti.LinearAlgebra.Monomial
public import TauCeti.Topology.Grassmannian.Plucker

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import TauCeti.Data.Fin.Basic
import TauCeti.Order.Hom.PowersetCard

/-!
# Sorted-Subset Plücker Quadrics, Diagonal Torus Action, and Chart Rationality

Specializes `Module.Grassmannian.pluckerQuadric` to sorted subsets, establishes diagonal torus
actions on Grassmannians and Plücker coordinates, and proves that `PluckerFunctionField K ι k`
is purely transcendental over `K` of transcendence degree `k * (Fintype.card ι - k)` via explicit
affine chart coordinates on every standard chart `J₀`.

## Main declarations

- `Module.Grassmannian.sortedPluckerQuadric`, `Module.Grassmannian.sortedPluckerQuadric_eq_sum`,
  `Module.Grassmannian.signless_pluckerQuadric_finFour_ne_zero`.
- `Matrix.pluckerMinor_smul_cols`, `Matrix.pluckerMinor_mul_diagonal`,
  `Grassmannian.diagAction`, `Grassmannian.instMulActionUnitsGrassmannian`,
  `TauCeti.finiteGrassmannian.diagAction`, `TauCeti.finiteGrassmannian.pluckerMap_diagAction`.
- `Module.Grassmannian.PluckerConeField`, `Module.Grassmannian.PluckerFunctionField`,
  `Module.Grassmannian.diagAmbientAlgEquiv`, `Module.Grassmannian.diagConeAlgEquiv`,
  `Module.Grassmannian.diagFunctionAlgEquiv`, `Module.Grassmannian.pluckerChartRatio`,
  `Module.Grassmannian.pluckerFunctionFieldAlgEquivChart`,
  `Module.Grassmannian.isPurelyTranscendental_pluckerFunctionField`,
  `Module.Grassmannian.trdeg_pluckerFunctionField`.
-/

public section

/-! ### Part A: Sorted-subset Plücker quadrics -/

namespace Module.Grassmannian

section SortedPluckerQuadric

variable {ι : Type*} [LinearOrder ι] {m : ℕ}

/-- The quadratic Plücker polynomial for sorted subsets `I : Set.powersetCard ι m` and
`J : Set.powersetCard ι (m + 2)`. -/
noncomputable def sortedPluckerQuadric (R : Type*) [CommRing R] (I : Set.powersetCard ι m)
    (J : Set.powersetCard ι (m + 2)) : MvPolynomial (Set.powersetCard ι (m + 1)) R :=
  pluckerQuadric R (Set.powersetCard.ofFinEmbEquiv.symm I)
    (Set.powersetCard.ofFinEmbEquiv.symm J)

/-- Definitional formula for `Module.Grassmannian.sortedPluckerQuadric`. -/
theorem sortedPluckerQuadric_def (R : Type*) [CommRing R] (I : Set.powersetCard ι m)
    (J : Set.powersetCard ι (m + 2)) :
    sortedPluckerQuadric R I J = pluckerQuadric R (Set.powersetCard.ofFinEmbEquiv.symm I)
      (Set.powersetCard.ofFinEmbEquiv.symm J) := by rfl

/-- Every sorted-subset Plücker quadric lies in `Module.Grassmannian.pluckerIdeal`. -/
theorem sortedPluckerQuadric_mem_pluckerIdeal {R : Type*} [CommRing R]
    (I : Set.powersetCard ι m) (J : Set.powersetCard ι (m + 2)) :
    sortedPluckerQuadric R I J ∈ pluckerIdeal R ι m := by
  rw [sortedPluckerQuadric_def]; exact pluckerQuadric_mem_pluckerIdeal _ _

/-- Every sorted-subset Plücker quadric lies in `Module.Grassmannian.pluckerIdealOfRank`. -/
theorem sortedPluckerQuadric_mem_pluckerIdealOfRank {R : Type*} [CommRing R]
    (I : Set.powersetCard ι m) (J : Set.powersetCard ι (m + 2)) :
    sortedPluckerQuadric R I J ∈ pluckerIdealOfRank R ι (m + 1) := by
  rw [sortedPluckerQuadric_def]; exact pluckerQuadric_mem_pluckerIdealOfRank _ _

/-- Evaluating `sortedPluckerQuadric R I J` at `TauCeti.plucker x` yields `0`. -/
@[simp]
theorem aeval_plucker_sortedPluckerQuadric {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : Fin (m + 1) → ι → S) (I : Set.powersetCard ι m)
    (J : Set.powersetCard ι (m + 2)) :
    MvPolynomial.aeval (TauCeti.plucker x) (sortedPluckerQuadric R I J) = 0 := by
  rw [sortedPluckerQuadric_def]; exact aeval_plucker_pluckerQuadric x _ _

private lemma powersetCard_ofFinEmb_succAbove_eq_erase (J : Set.powersetCard ι (m + 2))
    (r : Fin (m + 2)) :
    let B := Set.powersetCard.ofFinEmbEquiv.symm J
    Set.powersetCard.ofFinEmb (m + 1) ι
        ⟨B ∘ r.succAbove, B.injective.comp Fin.succAbove_right_injective⟩ =
      ⟨(J : Finset ι).erase (B r), by
        rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem
          (Set.powersetCard.mem_coe_iff.mpr
            ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨r, rfl⟩)),
          J.prop]; omega⟩ := by
  intro B; refine SetLike.ext fun x ↦ ?_
  rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range]
  change (∃ j : Fin (m + 1), B (r.succAbove j) = x) ↔ x ∈ (J : Finset ι).erase (B r)
  rw [Finset.mem_erase, Set.powersetCard.mem_coe_iff,
    ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J x]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨hj ▸ B.injective.ne (Fin.succAbove_ne r j), ⟨r.succAbove j, hj⟩⟩, ?_⟩
  rintro ⟨hx, s, rfl⟩
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (fun h ↦ hx (congrArg B h))
  exact ⟨j, congrArg B hj⟩

private lemma card_filter_ge_fin (m a : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦ a ≤ (j : ℕ)).card = m - a := by
  by_cases ha : a < m
  · have h : (Finset.univ.filter fun j : Fin m ↦ a ≤ (j : ℕ)) = Finset.Ici ⟨a, ha⟩ := by
      ext j; simp [Fin.le_def]
    rw [h, Fin.card_Ici]
  · have h : (Finset.univ.filter fun j : Fin m ↦ a ≤ (j : ℕ)) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; omega
    rw [h, Finset.card_empty]; omega

private lemma filter_gt_eq_filter_le (I : Set.powersetCard ι m) (b : ι) :
    let A := Set.powersetCard.ofFinEmbEquiv.symm I
    let sPos := m - ((I : Finset ι).filter fun x ↦ b < x).card
    (Finset.univ.filter fun j : Fin m ↦ b < A j) =
      Finset.univ.filter fun j : Fin m ↦ sPos ≤ (j : ℕ) := by
  intro A sPos; let Sgt := Finset.univ.filter fun j : Fin m ↦ b < A j
  have himg : Sgt.image A = (I : Finset ι).filter fun x ↦ b < x := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Sgt,
      Set.powersetCard.mem_coe_iff, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, h⟩, h ▸ hj⟩, fun ⟨⟨j, h⟩, hx⟩ ↦ ⟨j, h ▸ hx, h⟩⟩
  have hSgt : Sgt.card = ((I : Finset ι).filter fun x ↦ b < x).card := by
    rw [← himg, Finset.card_image_of_injective Sgt A.injective]
  have hle : ((I : Finset ι).filter fun x ↦ b < x).card ≤ m := by
    simpa [I.prop] using Finset.card_filter_le (I : Finset ι) (fun x ↦ b < x)
  refine Finset.eq_of_subset_of_card_le (fun j₀ hj₀ ↦ ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀ ⊢
    have hsub : Finset.Ici j₀ ⊆ Sgt := fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_lt_of_le hj₀ (A.monotone (Finset.mem_Ici.mp hj))⟩
    have hc := Finset.card_le_card hsub; rw [Fin.card_Ici, hSgt] at hc; omega
  · rw [card_filter_ge_fin, hSgt]; omega

private lemma signedPluckerVar_snoc_of_notMem (R : Type*) [CommRing R]
    (I : Set.powersetCard ι m) {b : ι} (hb : b ∉ (I : Finset ι)) :
    signedPluckerVar R (Fin.snoc (Set.powersetCard.ofFinEmbEquiv.symm I) b) =
      ((-1 : ℤ) ^ ((I : Finset ι).filter fun x ↦ b < x).card) •
        MvPolynomial.X ⟨insert b (I : Finset ι),
          by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hb, I.prop]⟩ := by
  let A := Set.powersetCard.ofFinEmbEquiv.symm I
  let c : ℕ := ((I : Finset ι).filter fun x ↦ b < x).card
  let sPos : ℕ := m - c
  have hc_le : c ≤ m := by
    simpa [c, I.prop] using Finset.card_filter_le (I : Finset ι) (fun x ↦ b < x)
  let k₀ : Fin (m + 1) := ⟨sPos, by omega⟩
  have hfilter := filter_gt_eq_filter_le I b
  have hlt_iff : ∀ j : Fin m, (j : ℕ) < sPos ↔ A j < b := fun j ↦ by
    have hmem : j ∉ Finset.univ.filter (fun t : Fin m ↦ sPos ≤ (t : ℕ)) ↔ (j : ℕ) < sPos := by
      simp
    rw [← hmem, ← hfilter]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    refine ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hb ?_, le_of_lt⟩
    exact Set.powersetCard.mem_coe_iff.mp
      ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I b).mp ⟨j, heq⟩)
  have hgt_iff : ∀ j : Fin m, sPos ≤ (j : ℕ) ↔ b < A j := fun j ↦ by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (Finset.ext_iff.mp hfilter j).symm
  have hmono : StrictMono (Fin.insertNth (α := fun _ ↦ ι) k₀ b A) :=
    (Fin.strictMono_insertNth_iff k₀ b A).mpr
      ⟨A.strictMono, fun i hi ↦ (hlt_iff i).mp hi, fun i hi ↦ (hgt_iff i).mp hi⟩
  let I' : Set.powersetCard ι (m + 1) := ⟨insert b (I : Finset ι),
    by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hb, I.prop]⟩
  have hI'_eq : Set.powersetCard.ofFinEmbEquiv
      (OrderEmbedding.ofStrictMono (Fin.insertNth (α := fun _ ↦ ι) k₀ b A) hmono) = I' := by
    refine SetLike.ext fun x ↦ ?_
    rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
    dsimp only [OrderEmbedding.coe_ofStrictMono]
    rw [Fin.range_insertNth]
    change x ∈ insert b (Set.range ⇑A) ↔ x ∈ insert b (I : Finset ι)
    rw [Set.mem_insert_iff, Finset.mem_insert, Set.powersetCard.mem_coe_iff,
      ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
  have hτ' : ⇑(Set.powersetCard.ofFinEmbEquiv.symm I') =
      Fin.insertNth (α := fun _ ↦ ι) k₀ b A := by
    rw [← hI'_eq, Equiv.symm_apply_apply]; rfl
  let π : Equiv.Perm (Fin (m + 1)) := k₀.cycleRange⁻¹ * finRotate (m + 1)
  have hcomp : Fin.snoc A b = ⇑(Set.powersetCard.ofFinEmbEquiv.symm I') ∘ ⇑π := by
    ext j; rw [Function.comp_apply, hτ', Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.Perm.inv_def, Fin.insertNth_apply_cycleRange_symm]
    induction j using Fin.lastCases <;> simp
  have hsign : (Equiv.Perm.sign π : ℤ) = (-1 : ℤ) ^ c := by
    rw [map_mul, map_inv, ← Fin.cycleRange_last m, Fin.sign_cycleRange, Fin.sign_cycleRange,
      Fin.val_last, ← inv_pow, show (-1 : ℤˣ)⁻¹ = -1 by decide, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← pow_add,
      show (k₀ : ℕ) + m = c + 2 * (k₀ : ℕ) by simp only [k₀, sPos]; omega, pow_add, pow_mul]
    norm_num
  rw [signedPluckerVar_eq_sign_smul_X R hcomp, hsign]

/-- Explicit signed expansion of `Module.Grassmannian.sortedPluckerQuadric` with insertion sign
`(-1) ^ (r + #{x ∈ I | B r < x})`. -/
theorem sortedPluckerQuadric_eq_sum (R : Type*) [CommRing R] (I : Set.powersetCard ι m)
    (J : Set.powersetCard ι (m + 2)) :
    sortedPluckerQuadric R I J =
      ∑ r : Fin (m + 2),
        let b := Set.powersetCard.ofFinEmbEquiv.symm J r
        if hb : b ∈ (I : Finset ι) then 0
        else (-1) ^ ((r : ℕ) + ((I : Finset ι).filter fun x ↦ b < x).card) *
          MvPolynomial.X ⟨insert b (I : Finset ι),
            by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hb, I.prop]⟩ *
          MvPolynomial.X ⟨(J : Finset ι).erase b, by
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem
              (Set.powersetCard.mem_coe_iff.mpr
                ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨r, rfl⟩)),
              J.prop]; omega⟩ := by
  rw [sortedPluckerQuadric_def, pluckerQuadric_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp only
  let B := Set.powersetCard.ofFinEmbEquiv.symm J
  split_ifs with hb
  · obtain ⟨t, ht⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I (B r)).mpr
      (Set.powersetCard.mem_coe_iff.mp hb)
    have hz : signedPluckerVar R (Fin.snoc (Set.powersetCard.ofFinEmbEquiv.symm I) (B r)) = 0 :=
      signedPluckerVar_eq_zero_of_eq R (a := t.castSucc) (b := Fin.last m)
        (Fin.castSucc_ne_last t) (by simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact ht)
    rw [hz, mul_zero, zero_mul]
  · rw [signedPluckerVar_of_strictMono R (B.strictMono.comp (Fin.strictMono_succAbove r)),
      powersetCard_ofFinEmb_succAbove_eq_erase J r, signedPluckerVar_snoc_of_notMem R I hb,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add]
    ring

private lemma plucker_finFour_pair (A : Fin 2 → Fin 4 → ZMod 5)
    (s : Set.powersetCard (Fin 4) 2) {a b : Fin 4} (hab : a < b)
    (hs : (s : Finset (Fin 4)) = {a, b}) :
    TauCeti.plucker A s = A 0 a * A 1 b - A 0 b * A 1 a := by
  have hs_eq : s = Set.powersetCard.ofCard (s := ({a, b} : Finset (Fin 4)))
      (Finset.card_pair hab.ne) := Subtype.ext hs
  let e : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![a, b]
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hab)
  have he : Set.powersetCard.ofFinEmbEquiv.symm s = e := by
    rw [hs_eq, Equiv.symm_apply_eq]; refine SetLike.ext fun x ↦ ?_
    rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
    change x ∈ ({a, b} : Finset (Fin 4)) ↔ x ∈ Set.range ![a, b]
    simp [eq_comm]; tauto
  rw [TauCeti.plucker_apply, he, Matrix.det_fin_two]; simp [e]

/-- Concrete separation witness on `Fin 4`, `k = 2` over `ZMod 5`: `sortedPluckerQuadric`
vanishes at `{2}`, `{0, 1, 3}` on `![![1, 0, 1, 1], ![0, 1, 1, 2]]`, while the signless sum
evaluates to `3 ≠ 0`. -/
theorem signless_pluckerQuadric_finFour_ne_zero :
    let I : Set.powersetCard (Fin 4) 1 :=
      Set.powersetCard.ofCard (s := ({2} : Finset (Fin 4))) (by decide)
    let J : Set.powersetCard (Fin 4) 3 :=
      Set.powersetCard.ofCard (s := ({0, 1, 3} : Finset (Fin 4))) (by decide)
    let A : Fin 2 → Fin 4 → ZMod 5 := ![![1, 0, 1, 1], ![0, 1, 1, 2]]
    MvPolynomial.aeval (TauCeti.plucker A) (sortedPluckerQuadric (ZMod 5) I J) = 0 ∧
      MvPolynomial.aeval (TauCeti.plucker A) (∑ r : Fin 3,
        let b := Set.powersetCard.ofFinEmbEquiv.symm J r
        if hb : b ∈ (I : Finset (Fin 4)) then 0
        else MvPolynomial.X (R := ZMod 5) ⟨insert b (I : Finset (Fin 4)),
          by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hb, I.prop]⟩ *
          MvPolynomial.X ⟨(J : Finset (Fin 4)).erase b, by
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem (Set.powersetCard.mem_coe_iff.mpr
              ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨r, rfl⟩)),
              J.prop]⟩) = (3 : ZMod 5) ∧ (3 : ZMod 5) ≠ 0 := by
  intro I J A; refine ⟨aeval_plucker_sortedPluckerQuadric A I J, ?_, by decide⟩
  let eJ : Fin 3 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![0, 1, 3] (by decide)
  have heJ : Set.powersetCard.ofFinEmbEquiv.symm J = eJ := by
    rw [Equiv.symm_apply_eq]; refine SetLike.ext fun x ↦ ?_
    rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
    change x ∈ ({0, 1, 3} : Finset (Fin 4)) ↔ x ∈ Set.range ![0, 1, 3]; fin_cases x <;> decide
  have hm0 : eJ 0 ∉ (I : Finset (Fin 4)) := by decide
  have hm1 : eJ 1 ∉ (I : Finset (Fin 4)) := by decide
  have hm2 : eJ 2 ∉ (I : Finset (Fin 4)) := by decide
  have hI : (I : Finset (Fin 4)) = {2} := rfl
  have hJ : (J : Finset (Fin 4)) = {0, 1, 3} := rfl
  have he0 : eJ 0 = 0 := rfl; have he1 : eJ 1 = 1 := rfl; have he2 : eJ 2 = 3 := rfl
  rw [Fin.sum_univ_three, map_add, map_add]
  simp only [heJ, hm0, hm1, hm2, ↓reduceDIte, map_mul, MvPolynomial.aeval_X]
  rw [plucker_finFour_pair A _ (a := 0) (b := 2) (by decide) (by dsimp only; rw [he0, hI]),
    plucker_finFour_pair A _ (a := 1) (b := 3) (by decide) (by dsimp only; rw [he0, hJ]; decide),
    plucker_finFour_pair A _ (a := 1) (b := 2) (by decide) (by dsimp only; rw [he1, hI]),
    plucker_finFour_pair A _ (a := 0) (b := 3) (by decide) (by dsimp only; rw [he1, hJ]; decide),
    plucker_finFour_pair A _ (a := 2) (b := 3) (by decide)
      (by dsimp only; rw [he2, hI]; decide),
    plucker_finFour_pair A _ (a := 0) (b := 1) (by decide) (by dsimp only; rw [he2, hJ]; decide)]
  decide

end SortedPluckerQuadric

end Module.Grassmannian

/-! ### Part B: Diagonal torus action on matrices, Grassmannians, and Plücker coordinates -/

namespace Matrix

section DiagonalMinorScaling

variable {κ ν R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]

/-- Scaling column `i` of `A` by `d i` scales `A.pluckerMinor I` by `∏ t : κ, d (I t)`. -/
theorem pluckerMinor_smul_cols (A : Matrix κ ν R) (d : ν → R) (I : κ → ν) :
    (Matrix.of fun r c ↦ d c * A r c).pluckerMinor I = (∏ t : κ, d (I t)) * A.pluckerMinor I := by
  have hsub : (Matrix.of fun r c ↦ d c * A r c).pluckerSubmatrix I =
      A.pluckerSubmatrix I * Matrix.diagonal (d ∘ I) := by
    ext r c; simp [Matrix.mul_diagonal, mul_comm]
  rw [pluckerMinor_def, hsub, det_mul, det_diagonal, mul_comm, pluckerMinor_def]; rfl

/-- Column scaling law for `pluckerMinor` indexed by sorted subsets `I : Set.powersetCard ι k`. -/
theorem pluckerMinor_smul_cols_ofFinEmbEquiv_symm {k : ℕ} {ι : Type*} [LinearOrder ι]
    (A : Matrix (Fin k) ι R) (d : ι → R) (I : Set.powersetCard ι k) :
    (Matrix.of fun r c ↦ d c * A r c).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) =
      (∏ i ∈ (I : Finset ι), d i) *
        A.pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) := by
  rw [pluckerMinor_smul_cols, Set.powersetCard.prod_comp_ofFinEmbEquiv_symm]

variable [Fintype ν] [DecidableEq ν]

/-- Right multiplication of `A` by `Matrix.diagonal d` scales `A.pluckerMinor I` by
`∏ t : κ, d (I t)`. -/
theorem pluckerMinor_mul_diagonal (A : Matrix κ ν R) (d : ν → R) (I : κ → ν) :
    (A * Matrix.diagonal d).pluckerMinor I = (∏ t : κ, d (I t)) * A.pluckerMinor I := by
  have hmul : A * Matrix.diagonal d = Matrix.of fun r c ↦ d c * A r c := by
    ext r c; simp [Matrix.mul_diagonal, mul_comm]
  rw [hmul, pluckerMinor_smul_cols]

/-- Right diagonal multiplication law for `pluckerMinor` indexed by sorted subsets `I`. -/
theorem pluckerMinor_mul_diagonal_ofFinEmbEquiv_symm {k : ℕ} {ι : Type*} [Fintype ι]
    [LinearOrder ι] (A : Matrix (Fin k) ι R) (d : ι → R) (I : Set.powersetCard ι k) :
    (A * Matrix.diagonal d).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) =
      (∏ i ∈ (I : Finset ι), d i) *
        A.pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) := by
  rw [pluckerMinor_mul_diagonal, Set.powersetCard.prod_comp_ofFinEmbEquiv_symm]

end DiagonalMinorScaling

end Matrix

namespace Grassmannian

section DiagAction

variable {K ι : Type*} [Field K] {k : ℕ}

/-- Diagonal torus action of `d : ι → Kˣ` on `Grassmannian K k (ι → K)`. -/
def diagAction (d : ι → Kˣ) (U : Grassmannian K k (ι → K)) : Grassmannian K k (ι → K) :=
  mapEquiv (TauCeti.monomialEquiv d (Equiv.refl ι)) U

/-- Definitional equation for `Grassmannian.diagAction`. -/
theorem diagAction_def (d : ι → Kˣ) (U : Grassmannian K k (ι → K)) :
    diagAction d U = mapEquiv (TauCeti.monomialEquiv d (Equiv.refl ι)) U := by rfl

/-- Underlying submodule of `Grassmannian.diagAction d U`. -/
@[simp]
theorem diagAction_submodule (d : ι → Kˣ) (U : Grassmannian K k (ι → K)) :
    (diagAction d U).submodule =
      U.submodule.map (TauCeti.monomialEquiv d (Equiv.refl ι)).toLinearMap := by
  rw [diagAction_def, mapEquiv_submodule]

/-- Membership characterization for `Grassmannian.diagAction d U`. -/
theorem mem_diagAction_iff (d : ι → Kˣ) (U : Grassmannian K k (ι → K)) {v : ι → K} :
    v ∈ diagAction d U ↔ (fun i ↦ ↑(d i)⁻¹ * v i) ∈ U := by
  rw [diagAction_def, mapEquiv_apply, mem_map]
  refine ⟨fun ⟨w, hw, hwv⟩ ↦ ?_, fun hv ↦ ⟨_, hv, funext fun i ↦ by
    simp [TauCeti.monomialEquiv_apply]⟩⟩
  convert hw using 1; ext i; rw [← hwv]; simp [TauCeti.monomialEquiv_apply]

/-- Identity law for `Grassmannian.diagAction`. -/
@[simp]
theorem diagAction_one (U : Grassmannian K k (ι → K)) :
    diagAction (1 : ι → Kˣ) U = U := by
  rw [diagAction_def, TauCeti.monomialEquiv_one, Equiv.refl_symm, LinearEquiv.funCongrLeft_id,
    mapEquiv_refl, Equiv.refl_apply]

/-- Multiplicativity law for `Grassmannian.diagAction`. -/
theorem diagAction_mul (d₁ d₂ : ι → Kˣ) (U : Grassmannian K k (ι → K)) :
    diagAction (d₁ * d₂) U = diagAction d₁ (diagAction d₂ U) := by
  rw [diagAction_def, diagAction_def, diagAction_def]
  have ht : TauCeti.monomialEquiv (d₁ * d₂) (Equiv.refl ι) =
      (TauCeti.monomialEquiv d₂ (Equiv.refl ι)).trans
        (TauCeti.monomialEquiv d₁ (Equiv.refl ι)) := by
    rw [TauCeti.monomialEquiv_trans, Equiv.refl_trans]; congr 1; ext i; simp [mul_comm]
  rw [ht, mapEquiv_trans, Equiv.trans_apply]

/-- Left `MulAction` of `ι → Kˣ` on `Grassmannian K k (ι → K)`. -/
instance instMulActionUnitsGrassmannian : MulAction (ι → Kˣ) (Grassmannian K k (ι → K)) where
  smul := diagAction
  one_smul := diagAction_one
  mul_smul := diagAction_mul

/-- Definitional equality between `(· • ·)` and `Grassmannian.diagAction`. -/
@[simp]
theorem smul_eq_diagAction (d : ι → Kˣ) (U : Grassmannian K k (ι → K)) :
    d • U = diagAction d U := by rfl

end DiagAction

end Grassmannian

namespace TauCeti.finiteGrassmannian

section DiagAction

variable {𝕜 : Type*} [Field 𝕜] {r N : ℕ}

/-- Diagonal torus action of `d : Fin N → 𝕜ˣ` on `TauCeti.finiteGrassmannian 𝕜 r N`. -/
def diagAction (d : Fin N → 𝕜ˣ) (V : finiteGrassmannian 𝕜 r N) :
    finiteGrassmannian 𝕜 r N :=
  Grassmannian.equivFiniteGrassmannian 𝕜 r N
    (Grassmannian.diagAction d ((Grassmannian.equivFiniteGrassmannian 𝕜 r N).symm V))

/-- Definitional equation for `TauCeti.finiteGrassmannian.diagAction`. -/
theorem diagAction_def (d : Fin N → 𝕜ˣ) (V : finiteGrassmannian 𝕜 r N) :
    diagAction d V = Grassmannian.equivFiniteGrassmannian 𝕜 r N
      (Grassmannian.diagAction d ((Grassmannian.equivFiniteGrassmannian 𝕜 r N).symm V)) := by
  rfl

/-- Underlying submodule of `TauCeti.finiteGrassmannian.diagAction d V`. -/
theorem coe_diagAction (d : Fin N → 𝕜ˣ) (V : finiteGrassmannian 𝕜 r N) :
    (diagAction d V).1 =
      V.1.map (TauCeti.monomialEquiv d (Equiv.refl (Fin N))).toLinearMap := by
  rw [diagAction_def, Grassmannian.coe_equivFiniteGrassmannian_apply,
    Grassmannian.diagAction_submodule, Grassmannian.submodule_equivFiniteGrassmannian_symm_apply]

/-- Identity law for `TauCeti.finiteGrassmannian.diagAction`. -/
theorem diagAction_one (V : finiteGrassmannian 𝕜 r N) :
    diagAction (1 : Fin N → 𝕜ˣ) V = V := by simp [diagAction_def]

/-- Multiplicativity law for `TauCeti.finiteGrassmannian.diagAction`. -/
theorem diagAction_mul (d₁ d₂ : Fin N → 𝕜ˣ) (V : finiteGrassmannian 𝕜 r N) :
    diagAction (d₁ * d₂) V = diagAction d₁ (diagAction d₂ V) := by
  simp [diagAction_def, Grassmannian.diagAction_mul]

/-- Plücker equivariance of `TauCeti.finiteGrassmannian.diagAction`. -/
theorem pluckerMap_diagAction (d : Fin N → 𝕜ˣ) (V : finiteGrassmannian 𝕜 r N) :
    pluckerMap (diagAction d V) =
      Projectivization.map
        (TauCeti.monomialEquiv
          (fun I : Set.powersetCard (Fin N) r ↦ ∏ i ∈ (I : Finset (Fin N)), d i)
          (Equiv.refl _)).toLinearMap
        (TauCeti.monomialEquiv
          (fun I : Set.powersetCard (Fin N) r ↦ ∏ i ∈ (I : Finset (Fin N)), d i)
          (Equiv.refl _)).injective (pluckerMap V) := by
  obtain ⟨f, rfl⟩ := frameSpan_surjective V
  let e : (Fin N → 𝕜) ≃ₗ[𝕜] (Fin N → 𝕜) := TauCeti.monomialEquiv d (Equiv.refl (Fin N))
  let g : TauCeti.finiteFullRankFrame 𝕜 r N := ⟨fun i ↦ e (f.1 i), f.2.map' e.toLinearMap e.ker⟩
  have hdiag : diagAction d (frameSpan f) = frameSpan g := Subtype.ext <| by
    rw [coe_diagAction, coe_frameSpan, coe_frameSpan, Submodule.map_span, ← Set.range_comp]; rfl
  rw [hdiag, pluckerMap_frameSpan, pluckerMap_frameSpan, Projectivization.map_mk]
  congr 1; ext I
  have hfI : TauCeti.plucker f.1 I =
      (Matrix.of f.1).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) :=
    (Matrix.pluckerMinor_ofFinEmbEquiv_symm (Matrix.of f.1) I).symm
  have hgI : TauCeti.plucker g.1 I =
      (Matrix.of g.1).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) :=
    (Matrix.pluckerMinor_ofFinEmbEquiv_symm (Matrix.of g.1) I).symm
  have hg_eq : Matrix.of g.1 = Matrix.of fun i j ↦ (d j : 𝕜) * Matrix.of f.1 i j := by
    ext i j; simp [g, e, TauCeti.monomialEquiv_apply]
  rw [LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
    Units.coe_prod, hgI, hfI, hg_eq, Matrix.pluckerMinor_smul_cols_ofFinEmbEquiv_symm]

end DiagAction

end TauCeti.finiteGrassmannian

namespace Grassmannian

/-- Compatibility of `equivFiniteGrassmannian` with diagonal torus actions. -/
theorem equivFiniteGrassmannian_diagAction {𝕜 : Type*} [Field 𝕜] {r N : ℕ}
    (d : Fin N → 𝕜ˣ) (U : Grassmannian 𝕜 r (Fin N → 𝕜)) :
    equivFiniteGrassmannian 𝕜 r N (diagAction d U) =
      TauCeti.finiteGrassmannian.diagAction d (equivFiniteGrassmannian 𝕜 r N U) := by
  rw [TauCeti.finiteGrassmannian.diagAction_def, Equiv.symm_apply_apply]

end Grassmannian

/-! ### Part C: Plücker cone field, function field, torus action, and chart rationality -/

namespace Module.Grassmannian

section AmbientAndFields

/-- Ambient polynomial ring `MvPolynomial (Fin k × ι) K` in generic matrix entries. -/
abbrev PluckerAmbientPoly (K ι : Type*) [Field K] (k : ℕ) : Type _ :=
  MvPolynomial (Fin k × ι) K

/-- Ambient rational function field `FractionRing (MvPolynomial (Fin k × ι) K)`. -/
abbrev PluckerAmbientField (K ι : Type*) [Field K] (k : ℕ) : Type _ :=
  FractionRing (MvPolynomial (Fin k × ι) K)

/-- Generic `(k × ι)` matrix of polynomial indeterminates `MvPolynomial.X (r, i)`. -/
noncomputable def genericPluckerMatrix (K ι : Type*) [Field K] (k : ℕ) :
    Matrix (Fin k) ι (PluckerAmbientPoly K ι k) := Matrix.of fun r i ↦ MvPolynomial.X (r, i)

/-- Entrywise evaluation of `genericPluckerMatrix`. -/
@[simp]
theorem genericPluckerMatrix_apply (K ι : Type*) [Field K] (k : ℕ) (r : Fin k) (i : ι) :
    genericPluckerMatrix K ι k r i = MvPolynomial.X (r, i) := by
  change (Matrix.of fun r i ↦ MvPolynomial.X (R := K) (r, i)) r i = _; rw [Matrix.of_apply]

/-- Generic `I`-th Plücker coordinate in `FractionRing (MvPolynomial (Fin k × ι) K)`. -/
noncomputable def genericPluckerCoord (K : Type*) [Field K] (ι : Type*) [LinearOrder ι]
    (k : ℕ) (I : Set.powersetCard ι k) : PluckerAmbientField K ι k :=
  algebraMap (PluckerAmbientPoly K ι k) (PluckerAmbientField K ι k)
    ((genericPluckerMatrix K ι k).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I))

/-- Definitional formula for `genericPluckerCoord`. -/
theorem genericPluckerCoord_def (K : Type*) [Field K] (ι : Type*) [LinearOrder ι]
    (k : ℕ) (I : Set.powersetCard ι k) :
    genericPluckerCoord K ι k I = algebraMap (PluckerAmbientPoly K ι k)
      (PluckerAmbientField K ι k) ((genericPluckerMatrix K ι k).pluckerMinor
        (Set.powersetCard.ofFinEmbEquiv.symm I)) := by rfl

private lemma genericPluckerMinor_eval_indicator (K : Type*) [Field K] {ι : Type*} [LinearOrder ι]
    {k : ℕ} (I J : Set.powersetCard ι k) :
    MvPolynomial.aeval (fun p : Fin k × ι ↦
      if Set.powersetCard.ofFinEmbEquiv.symm I p.1 = p.2 then (1 : K) else 0)
        ((genericPluckerMatrix K ι k).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm J)) =
      if I = J then 1 else 0 := by
  let φ : PluckerAmbientPoly K ι k →ₐ[K] K := MvPolynomial.aeval fun p ↦
    if Set.powersetCard.ofFinEmbEquiv.symm I p.1 = p.2 then 1 else 0
  change φ.toRingHom ((genericPluckerMatrix K ι k).pluckerMinor _) = _
  rw [← Matrix.pluckerMinor_map]
  by_cases hIJ : I = J
  · subst hIJ
    have h1 : ((genericPluckerMatrix K ι k).map φ.toRingHom).pluckerSubmatrix
        (Set.powersetCard.ofFinEmbEquiv.symm I) = 1 := by
      ext r c; simp [φ, Matrix.one_apply, (Set.powersetCard.ofFinEmbEquiv.symm I).injective.eq_iff]
    rw [Matrix.pluckerMinor_def, h1, Matrix.det_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hIJ]
    obtain ⟨b, hbJ, hbI⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne J I).mp (Ne.symm hIJ)
    obtain ⟨s, hs⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J b).mpr hbJ
    refine Matrix.det_eq_zero_of_column_eq_zero s fun r ↦ ?_
    change φ (MvPolynomial.X (r, Set.powersetCard.ofFinEmbEquiv.symm J s)) = 0
    have hne : Set.powersetCard.ofFinEmbEquiv.symm I r ≠
        Set.powersetCard.ofFinEmbEquiv.symm J s := fun heq ↦
      hbI ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I b).mp ⟨r, hs ▸ heq⟩)
    simp [φ, hne]

/-- Every generic Plücker coordinate `genericPluckerCoord K ι k I` is nonzero. -/
theorem genericPluckerCoord_ne_zero (K : Type*) [Field K] (ι : Type*) [LinearOrder ι]
    (k : ℕ) (I : Set.powersetCard ι k) : genericPluckerCoord K ι k I ≠ 0 := by
  intro hzero; rw [genericPluckerCoord_def] at hzero
  have hm : (genericPluckerMatrix K ι k).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) =
      0 := IsFractionRing.injective (PluckerAmbientPoly K ι k) (PluckerAmbientField K ι k)
    (by simpa using hzero)
  have hev := genericPluckerMinor_eval_indicator K I I
  rw [hm, map_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hev; exact zero_ne_one hev

/-- Distinct `k`-subsets give distinct generic Plücker coordinates. -/
theorem genericPluckerCoord_injective (K : Type*) [Field K] (ι : Type*) [LinearOrder ι]
    (k : ℕ) : Function.Injective (genericPluckerCoord K ι k) := by
  intro I J hIJ; by_contra hne; rw [genericPluckerCoord_def, genericPluckerCoord_def] at hIJ
  have hm : (genericPluckerMatrix K ι k).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) =
      (genericPluckerMatrix K ι k).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm J) :=
    IsFractionRing.injective (PluckerAmbientPoly K ι k) (PluckerAmbientField K ι k) hIJ
  have hevI := genericPluckerMinor_eval_indicator K I I
  have hevJ := genericPluckerMinor_eval_indicator K I J
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hevI
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ← hm] at hevJ
  exact one_ne_zero (hevI.symm.trans hevJ)

/-- All Plücker quadrics vanish on `genericPluckerCoord K ι (m + 1)`. -/
@[simp]
theorem genericPluckerCoord_pluckerQuadric (K : Type*) [Field K] (ι : Type*) [LinearOrder ι]
    {m : ℕ} (A : Fin m → ι) (B : Fin (m + 2) → ι) :
    MvPolynomial.aeval (genericPluckerCoord K ι (m + 1)) (pluckerQuadric K A B) = 0 := by
  let emb : PluckerAmbientPoly K ι (m + 1) →ₐ[K] PluckerAmbientField K ι (m + 1) :=
    IsScalarTower.toAlgHom K _ _
  have hcomp :
      emb.comp (MvPolynomial.aeval (TauCeti.plucker (genericPluckerMatrix K ι (m + 1)).row)) =
        MvPolynomial.aeval (genericPluckerCoord K ι (m + 1)) := by
    refine MvPolynomial.algHom_ext fun I ↦ ?_
    simp [emb, genericPluckerCoord_def, Matrix.pluckerMinor_ofFinEmbEquiv_symm]
  rw [← hcomp, AlgHom.comp_apply, aeval_plucker_pluckerQuadric, map_zero]

/-- Every sorted Plücker quadric vanishes on `genericPluckerCoord K ι (m + 1)`. -/
@[simp]
theorem genericPluckerCoord_sortedPluckerQuadric (K : Type*) [Field K] (ι : Type*)
    [LinearOrder ι] {m : ℕ} (I : Set.powersetCard ι m) (J : Set.powersetCard ι (m + 2)) :
    MvPolynomial.aeval (genericPluckerCoord K ι (m + 1)) (sortedPluckerQuadric K I J) = 0 := by
  rw [sortedPluckerQuadric_def]; exact genericPluckerCoord_pluckerQuadric K ι _ _

/-- The Plücker cone field `K(p_I : I ∈ Set.powersetCard ι k)`. -/
noncomputable def PluckerConeField (K : Type*) [Field K] (ι : Type*) [LinearOrder ι]
    (k : ℕ) : IntermediateField K (PluckerAmbientField K ι k) :=
  IntermediateField.adjoin K (Set.range (genericPluckerCoord K ι k))

/-- Definitional formula for `PluckerConeField`. -/
theorem pluckerConeField_def (K : Type*) [Field K] (ι : Type*) [LinearOrder ι] (k : ℕ) :
    PluckerConeField K ι k =
      IntermediateField.adjoin K (Set.range (genericPluckerCoord K ι k)) := by rfl

/-- Every generic Plücker coordinate belongs to `PluckerConeField`. -/
theorem genericPluckerCoord_mem_pluckerConeField (K : Type*) [Field K] (ι : Type*)
    [LinearOrder ι] (k : ℕ) (I : Set.powersetCard ι k) :
    genericPluckerCoord K ι k I ∈ PluckerConeField K ι k := by
  rw [pluckerConeField_def]; exact IntermediateField.subset_adjoin K _ ⟨I, rfl⟩

/-- The Plücker function field `K(p_I / p_J : I, J ∈ Set.powersetCard ι k)`. -/
noncomputable def PluckerFunctionField (K : Type*) [Field K] (ι : Type*) [LinearOrder ι]
    (k : ℕ) : IntermediateField K (PluckerAmbientField K ι k) :=
  IntermediateField.adjoin K {x | ∃ I J : Set.powersetCard ι k,
    x = genericPluckerCoord K ι k I / genericPluckerCoord K ι k J}

/-- Definitional formula for `PluckerFunctionField`. -/
theorem pluckerFunctionField_def (K : Type*) [Field K] (ι : Type*) [LinearOrder ι] (k : ℕ) :
    PluckerFunctionField K ι k = IntermediateField.adjoin K {x | ∃ I J : Set.powersetCard ι k,
      x = genericPluckerCoord K ι k I / genericPluckerCoord K ι k J} := by rfl

/-- Ratios `p_I / p_J` of generic Plücker coordinates lie in `PluckerFunctionField`. -/
theorem div_genericPluckerCoord_mem_pluckerFunctionField (K : Type*) [Field K] (ι : Type*)
    [LinearOrder ι] (k : ℕ) (I J : Set.powersetCard ι k) :
    genericPluckerCoord K ι k I / genericPluckerCoord K ι k J ∈ PluckerFunctionField K ι k := by
  rw [pluckerFunctionField_def]; exact IntermediateField.subset_adjoin K _ ⟨I, J, rfl⟩

/-- `PluckerFunctionField K ι k` is a subfield of `PluckerConeField K ι k`. -/
theorem pluckerFunctionField_le_pluckerConeField (K : Type*) [Field K] (ι : Type*)
    [LinearOrder ι] (k : ℕ) : PluckerFunctionField K ι k ≤ PluckerConeField K ι k := by
  rw [pluckerFunctionField_def, IntermediateField.adjoin_le_iff]; rintro x ⟨I, J, rfl⟩
  exact div_mem (genericPluckerCoord_mem_pluckerConeField K ι k I)
    (genericPluckerCoord_mem_pluckerConeField K ι k J)

/-- Single-denominator generation of `PluckerFunctionField K ι k` on any chart `J₀`. -/
theorem pluckerFunctionField_eq_adjoin_div {K : Type*} [Field K] {ι : Type*} [LinearOrder ι]
    {k : ℕ} (J₀ : Set.powersetCard ι k) :
    PluckerFunctionField K ι k = IntermediateField.adjoin K
      (Set.range fun I : Set.powersetCard ι k ↦
        genericPluckerCoord K ι k I / genericPluckerCoord K ι k J₀) := by
  refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.mpr fun x ⟨I, h⟩ ↦
    h ▸ div_genericPluckerCoord_mem_pluckerFunctionField K ι k I J₀)
  rw [pluckerFunctionField_def, IntermediateField.adjoin_le_iff]; rintro x ⟨I, J, rfl⟩
  have hJ₀ := genericPluckerCoord_ne_zero K ι k J₀
  rw [show genericPluckerCoord K ι k I / genericPluckerCoord K ι k J =
      (genericPluckerCoord K ι k I / genericPluckerCoord K ι k J₀) /
        (genericPluckerCoord K ι k J / genericPluckerCoord K ι k J₀) by field_simp [hJ₀]]
  exact div_mem (IntermediateField.subset_adjoin K _ ⟨I, rfl⟩)
    (IntermediateField.subset_adjoin K _ ⟨J, rfl⟩)

end AmbientAndFields

section DiagonalFieldAction

/-- Diagonal torus `K`-algebra automorphism on `PluckerAmbientPoly K ι k`. -/
noncomputable def diagAmbientPolyAlgEquiv (K : Type*) [Field K] {ι : Type*} {k : ℕ}
    (d : ι → Kˣ) : PluckerAmbientPoly K ι k ≃ₐ[K] PluckerAmbientPoly K ι k :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun p ↦ (d p.2 : K) • MvPolynomial.X p)
    (MvPolynomial.aeval fun p ↦ (↑(d p.2)⁻¹ : K) • MvPolynomial.X p)
    (MvPolynomial.algHom_ext fun p ↦ by simp [smul_smul])
    (MvPolynomial.algHom_ext fun p ↦ by simp [smul_smul])

/-- Action of `diagAmbientPolyAlgEquiv K d` on coordinate generators `MvPolynomial.X`. -/
@[simp]
theorem diagAmbientPolyAlgEquiv_X (K : Type*) [Field K] {ι : Type*} {k : ℕ} (d : ι → Kˣ)
    (r : Fin k) (i : ι) :
    diagAmbientPolyAlgEquiv (k := k) K d (MvPolynomial.X (r, i)) =
      (d i : K) • MvPolynomial.X (r, i) := by
  rw [diagAmbientPolyAlgEquiv, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]

private lemma diagAmbientPolyAlgEquiv_one (K : Type*) [Field K] {ι : Type*} {k : ℕ} :
    diagAmbientPolyAlgEquiv (k := k) K (1 : ι → Kˣ) = AlgEquiv.refl :=
  AlgEquiv.ext fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c => simp [diagAmbientPolyAlgEquiv, MvPolynomial.algebraMap_eq]
    | add f g hf hg => simp [hf, hg]
    | mul_X f x hf =>
      rcases x with ⟨r, i⟩
      simp [hf]

private lemma diagAmbientPolyAlgEquiv_mul (K : Type*) [Field K] {ι : Type*} {k : ℕ}
    (d₁ d₂ : ι → Kˣ) :
    diagAmbientPolyAlgEquiv (k := k) K (d₁ * d₂) =
      (diagAmbientPolyAlgEquiv K d₂).trans (diagAmbientPolyAlgEquiv K d₁) :=
  AlgEquiv.ext fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c => simp [diagAmbientPolyAlgEquiv, MvPolynomial.algebraMap_eq]
    | add f g hf hg => simp [hf, hg]
    | mul_X f x hf =>
      rcases x with ⟨r, i⟩
      simp [hf, smul_smul, mul_comm]

/-- Diagonal torus `K`-algebra automorphism on `PluckerAmbientField K ι k`. -/
noncomputable def diagAmbientAlgEquiv (K : Type*) [Field K] {ι : Type*} {k : ℕ}
    (d : ι → Kˣ) : PluckerAmbientField K ι k ≃ₐ[K] PluckerAmbientField K ι k :=
  IsFractionRing.algEquivOfAlgEquiv (K := PluckerAmbientField K ι k)
    (L := PluckerAmbientField K ι k) (diagAmbientPolyAlgEquiv (k := k) K d)

/-- Definitional formula for `diagAmbientAlgEquiv`. -/
theorem diagAmbientAlgEquiv_def (K : Type*) [Field K] {ι : Type*} {k : ℕ} (d : ι → Kˣ) :
    diagAmbientAlgEquiv (k := k) K d =
      IsFractionRing.algEquivOfAlgEquiv (K := PluckerAmbientField K ι k)
        (L := PluckerAmbientField K ι k) (diagAmbientPolyAlgEquiv (k := k) K d) := by rfl

/-- Compatibility of `diagAmbientAlgEquiv` with the canonical `algebraMap` from polynomials. -/
theorem diagAmbientAlgEquiv_algebraMap (K : Type*) [Field K] {ι : Type*} {k : ℕ}
    (d : ι → Kˣ) (P : PluckerAmbientPoly K ι k) :
    diagAmbientAlgEquiv (k := k) K d
        (algebraMap (PluckerAmbientPoly K ι k) (PluckerAmbientField K ι k) P) =
      algebraMap (PluckerAmbientPoly K ι k) (PluckerAmbientField K ι k)
        (diagAmbientPolyAlgEquiv K d P) := by
  rw [diagAmbientAlgEquiv_def]
  exact IsFractionRing.algEquivOfAlgEquiv_algebraMap (diagAmbientPolyAlgEquiv K d) P

/-- Action of `diagAmbientAlgEquiv K d` on embedded coordinate variables. -/
@[simp]
theorem diagAmbientAlgEquiv_X (K : Type*) [Field K] {ι : Type*} {k : ℕ}
    (d : ι → Kˣ) (r : Fin k) (i : ι) :
    diagAmbientAlgEquiv (k := k) K d
        (algebraMap (PluckerAmbientPoly K ι k) (PluckerAmbientField K ι k)
          (MvPolynomial.X (r, i))) =
      (d i : K) • algebraMap (PluckerAmbientPoly K ι k) (PluckerAmbientField K ι k)
        (MvPolynomial.X (r, i)) := by
  rw [diagAmbientAlgEquiv_algebraMap, diagAmbientPolyAlgEquiv_X, MvPolynomial.smul_eq_C_mul,
    map_mul, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]

/-- Identity law for `diagAmbientAlgEquiv`. -/
@[simp]
theorem diagAmbientAlgEquiv_one (K : Type*) [Field K] {ι : Type*} {k : ℕ} :
    diagAmbientAlgEquiv K (ι := ι) (k := k) 1 = AlgEquiv.refl := by
  refine AlgEquiv.ext fun x ↦ ?_
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := PluckerAmbientPoly K ι k) x
  simp [map_div₀, diagAmbientAlgEquiv_algebraMap, diagAmbientPolyAlgEquiv_one]

/-- Multiplicativity law for `diagAmbientAlgEquiv`. -/
theorem diagAmbientAlgEquiv_mul (K : Type*) [Field K] {ι : Type*} {k : ℕ} (d₁ d₂ : ι → Kˣ) :
    diagAmbientAlgEquiv K (k := k) (d₁ * d₂) =
      (diagAmbientAlgEquiv K d₂).trans (diagAmbientAlgEquiv K d₁) := by
  refine AlgEquiv.ext fun x ↦ ?_
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := PluckerAmbientPoly K ι k) x
  simp only [AlgEquiv.trans_apply, map_div₀, diagAmbientAlgEquiv_algebraMap,
    diagAmbientPolyAlgEquiv_mul]

/-- Inverse formula for `diagAmbientAlgEquiv`. -/
@[simp]
theorem diagAmbientAlgEquiv_symm (K : Type*) [Field K] {ι : Type*} {k : ℕ} (d : ι → Kˣ) :
    (diagAmbientAlgEquiv K (k := k) d).symm = diagAmbientAlgEquiv K d⁻¹ := by
  refine AlgEquiv.ext fun x ↦ ?_
  rw [AlgEquiv.symm_apply_eq, ← AlgEquiv.trans_apply, ← diagAmbientAlgEquiv_mul, mul_inv_cancel,
    diagAmbientAlgEquiv_one]; rfl

/-- Scaling weight of `genericPluckerCoord K ι k I` under `diagAmbientAlgEquiv K d`. -/
@[simp]
theorem diagAmbientAlgEquiv_genericPluckerCoord (K : Type*) [Field K] {ι : Type*} [LinearOrder ι]
    {k : ℕ} (d : ι → Kˣ) (I : Set.powersetCard ι k) :
    diagAmbientAlgEquiv K d (genericPluckerCoord K ι k I) =
      (∏ i ∈ (I : Finset ι), (d i : K)) • genericPluckerCoord K ι k I := by
  rw [genericPluckerCoord_def, diagAmbientAlgEquiv_algebraMap]
  have hmap : diagAmbientPolyAlgEquiv K d ((genericPluckerMatrix K ι k).pluckerMinor
      (Set.powersetCard.ofFinEmbEquiv.symm I)) =
      (Matrix.of fun r c ↦ MvPolynomial.C (d c : K) * genericPluckerMatrix K ι k r c).pluckerMinor
        (Set.powersetCard.ofFinEmbEquiv.symm I) := by
    change (diagAmbientPolyAlgEquiv (k := k) K d).toRingHom _ = _
    rw [← Matrix.pluckerMinor_map]; congr 1; ext r c; simp [MvPolynomial.smul_eq_C_mul]
  rw [hmap, Matrix.pluckerMinor_smul_cols_ofFinEmbEquiv_symm (genericPluckerMatrix K ι k)]
  have hprod : (∏ i ∈ (I : Finset ι), MvPolynomial.C (R := K) (σ := Fin k × ι) (d i : K)) =
      MvPolynomial.C (∏ i ∈ (I : Finset ι), (d i : K)) := by rw [← map_prod]
  rw [hprod, ← MvPolynomial.smul_eq_C_mul, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, ← genericPluckerCoord_def]

/-- Scaling weight of ratios `p_I / p_J` under `diagAmbientAlgEquiv K d`. -/
theorem diagAmbientAlgEquiv_div_genericPluckerCoord (K : Type*) [Field K] {ι : Type*}
    [LinearOrder ι] {k : ℕ} (d : ι → Kˣ) (I J : Set.powersetCard ι k) :
    diagAmbientAlgEquiv K d (genericPluckerCoord K ι k I / genericPluckerCoord K ι k J) =
      ((∏ i ∈ (I : Finset ι), (d i : K)) / (∏ i ∈ (J : Finset ι), (d i : K))) •
        (genericPluckerCoord K ι k I / genericPluckerCoord K ι k J) := by
  rw [map_div₀, diagAmbientAlgEquiv_genericPluckerCoord, diagAmbientAlgEquiv_genericPluckerCoord]
  have hJ : (∏ i ∈ (J : Finset ι), (d i : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (d i).ne_zero
  simp only [Algebra.smul_def, map_div₀]; field_simp [hJ]

/-- Left `MulSemiringAction` of `ι → Kˣ` on `PluckerAmbientField K ι k`. -/
@[instance_reducible]
noncomputable def diagAmbientMulSemiringAction (K ι : Type*) [Field K] (k : ℕ) :
    MulSemiringAction (ι → Kˣ) (PluckerAmbientField K ι k) where
  smul d x := diagAmbientAlgEquiv K d x
  one_smul x := by change diagAmbientAlgEquiv K 1 x = x; simp
  mul_smul d₁ d₂ x := by
    change diagAmbientAlgEquiv K (d₁ * d₂) x = diagAmbientAlgEquiv K d₁ (diagAmbientAlgEquiv K d₂ x)
    rw [diagAmbientAlgEquiv_mul, AlgEquiv.trans_apply]
  smul_zero _ := map_zero _; smul_add _ x y := map_add _ x y
  smul_one _ := map_one _; smul_mul _ x y := map_mul _ x y

/-- `PluckerConeField K ι k` is stable under `diagAmbientAlgEquiv K d`. -/
theorem diagAmbientAlgEquiv_mem_pluckerConeField (K : Type*) [Field K] {ι : Type*}
    [LinearOrder ι] {k : ℕ} (d : ι → Kˣ) {x : PluckerAmbientField K ι k}
    (hx : x ∈ PluckerConeField K ι k) : diagAmbientAlgEquiv K d x ∈ PluckerConeField K ι k := by
  have hmap : (PluckerConeField K ι k).map (diagAmbientAlgEquiv K d).toAlgHom ≤
      PluckerConeField K ι k := by
    rw [pluckerConeField_def, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨I, rfl⟩, rfl⟩; rw [AlgEquiv.coe_toAlgHom, diagAmbientAlgEquiv_genericPluckerCoord]
    exact Subalgebra.smul_mem (PluckerConeField K ι k).toSubalgebra
      (genericPluckerCoord_mem_pluckerConeField K ι k I) _
  exact hmap ((IntermediateField.mem_map _).mpr ⟨x, hx, rfl⟩)

/-- Restricted diagonal torus `K`-algebra automorphism on `↥(PluckerConeField K ι k)`. -/
noncomputable def diagConeAlgEquiv (K : Type*) [Field K] {ι : Type*} [LinearOrder ι] {k : ℕ}
    (d : ι → Kˣ) : ↥(PluckerConeField K ι k) ≃ₐ[K] ↥(PluckerConeField K ι k) where
  toFun x := ⟨diagAmbientAlgEquiv K d x.1, diagAmbientAlgEquiv_mem_pluckerConeField K d x.2⟩
  invFun x := ⟨(diagAmbientAlgEquiv K d).symm x.1, by
    rw [diagAmbientAlgEquiv_symm]; exact diagAmbientAlgEquiv_mem_pluckerConeField K d⁻¹ x.2⟩
  left_inv x := Subtype.ext ((diagAmbientAlgEquiv K d).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((diagAmbientAlgEquiv K d).apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  commutes' c := Subtype.ext ((diagAmbientAlgEquiv K d).commutes c)

/-- Coercion of `diagConeAlgEquiv K d x` into `PluckerAmbientField K ι k`. -/
@[simp]
theorem coe_diagConeAlgEquiv_apply (K : Type*) [Field K] {ι : Type*} [LinearOrder ι] {k : ℕ}
    (d : ι → Kˣ) (x : ↥(PluckerConeField K ι k)) :
    ((diagConeAlgEquiv K d x : ↥(PluckerConeField K ι k)) : PluckerAmbientField K ι k) =
      diagAmbientAlgEquiv K d x.1 := by rfl

/-- Identity law for `diagConeAlgEquiv`. -/
@[simp]
theorem diagConeAlgEquiv_one (K : Type*) [Field K] (ι : Type*) [LinearOrder ι] (k : ℕ) :
    diagConeAlgEquiv K (ι := ι) (k := k) 1 = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ Subtype.ext (by simp)

/-- Multiplicativity law for `diagConeAlgEquiv`. -/
theorem diagConeAlgEquiv_mul (K : Type*) [Field K] {ι : Type*} [LinearOrder ι] {k : ℕ}
    (d₁ d₂ : ι → Kˣ) :
    diagConeAlgEquiv K (ι := ι) (k := k) (d₁ * d₂) =
      (diagConeAlgEquiv K d₂).trans (diagConeAlgEquiv K d₁) :=
  AlgEquiv.ext fun x ↦ Subtype.ext (by simp [diagAmbientAlgEquiv_mul])

/-- Left `MulSemiringAction` of `ι → Kˣ` on `↥(PluckerConeField K ι k)`. -/
@[instance_reducible]
noncomputable def diagConeMulSemiringAction (K : Type*) [Field K] (ι : Type*) [LinearOrder ι]
    (k : ℕ) : MulSemiringAction (ι → Kˣ) ↥(PluckerConeField K ι k) where
  smul d x := diagConeAlgEquiv K d x
  one_smul x := by change diagConeAlgEquiv K 1 x = x; simp
  mul_smul d₁ d₂ x := by
    change diagConeAlgEquiv K (d₁ * d₂) x = diagConeAlgEquiv K d₁ (diagConeAlgEquiv K d₂ x)
    rw [diagConeAlgEquiv_mul, AlgEquiv.trans_apply]
  smul_zero _ := map_zero _; smul_add _ x y := map_add _ x y
  smul_one _ := map_one _; smul_mul _ x y := map_mul _ x y

/-- `PluckerFunctionField K ι k` is stable under `diagAmbientAlgEquiv K d`. -/
theorem diagAmbientAlgEquiv_mem_pluckerFunctionField (K : Type*) [Field K] {ι : Type*}
    [LinearOrder ι] {k : ℕ} (d : ι → Kˣ) {x : PluckerAmbientField K ι k}
    (hx : x ∈ PluckerFunctionField K ι k) :
    diagAmbientAlgEquiv K d x ∈ PluckerFunctionField K ι k := by
  have hmap : (PluckerFunctionField K ι k).map (diagAmbientAlgEquiv K d).toAlgHom ≤
      PluckerFunctionField K ι k := by
    rw [pluckerFunctionField_def, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨I, J, rfl⟩, rfl⟩
    rw [AlgEquiv.coe_toAlgHom, diagAmbientAlgEquiv_div_genericPluckerCoord]
    exact Subalgebra.smul_mem (PluckerFunctionField K ι k).toSubalgebra
      (div_genericPluckerCoord_mem_pluckerFunctionField K ι k I J) _
  exact hmap ((IntermediateField.mem_map _).mpr ⟨x, hx, rfl⟩)

/-- Restricted diagonal torus `K`-algebra automorphism on `↥(PluckerFunctionField K ι k)`. -/
noncomputable def diagFunctionAlgEquiv (K : Type*) [Field K] {ι : Type*} [LinearOrder ι]
    {k : ℕ} (d : ι → Kˣ) : ↥(PluckerFunctionField K ι k) ≃ₐ[K] ↥(PluckerFunctionField K ι k) where
  toFun x := ⟨diagAmbientAlgEquiv K d x.1, diagAmbientAlgEquiv_mem_pluckerFunctionField K d x.2⟩
  invFun x := ⟨(diagAmbientAlgEquiv K d).symm x.1, by
    rw [diagAmbientAlgEquiv_symm]; exact diagAmbientAlgEquiv_mem_pluckerFunctionField K d⁻¹ x.2⟩
  left_inv x := Subtype.ext ((diagAmbientAlgEquiv K d).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((diagAmbientAlgEquiv K d).apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  commutes' c := Subtype.ext ((diagAmbientAlgEquiv K d).commutes c)

/-- Coercion of `diagFunctionAlgEquiv K d x` into `PluckerAmbientField K ι k`. -/
@[simp]
theorem coe_diagFunctionAlgEquiv_apply (K : Type*) [Field K] {ι : Type*} [LinearOrder ι]
    {k : ℕ} (d : ι → Kˣ) (x : ↥(PluckerFunctionField K ι k)) :
    ((diagFunctionAlgEquiv K d x : ↥(PluckerFunctionField K ι k)) : PluckerAmbientField K ι k) =
      diagAmbientAlgEquiv K d x.1 := by rfl

/-- Identity law for `diagFunctionAlgEquiv`. -/
@[simp]
theorem diagFunctionAlgEquiv_one (K : Type*) [Field K] (ι : Type*) [LinearOrder ι] (k : ℕ) :
    diagFunctionAlgEquiv K (ι := ι) (k := k) 1 = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ Subtype.ext (by simp)

/-- Multiplicativity law for `diagFunctionAlgEquiv`. -/
theorem diagFunctionAlgEquiv_mul (K : Type*) [Field K] {ι : Type*} [LinearOrder ι] {k : ℕ}
    (d₁ d₂ : ι → Kˣ) :
    diagFunctionAlgEquiv K (ι := ι) (k := k) (d₁ * d₂) =
      (diagFunctionAlgEquiv K d₂).trans (diagFunctionAlgEquiv K d₁) :=
  AlgEquiv.ext fun x ↦ Subtype.ext (by simp [diagAmbientAlgEquiv_mul])

/-- Left `MulSemiringAction` of `ι → Kˣ` on `↥(PluckerFunctionField K ι k)`. -/
@[instance_reducible]
noncomputable def diagFunctionMulSemiringAction (K : Type*) [Field K] (ι : Type*)
    [LinearOrder ι] (k : ℕ) : MulSemiringAction (ι → Kˣ) ↥(PluckerFunctionField K ι k) where
  smul d x := diagFunctionAlgEquiv K d x
  one_smul x := by change diagFunctionAlgEquiv K 1 x = x; simp
  mul_smul d₁ d₂ x := by
    change diagFunctionAlgEquiv K (d₁ * d₂) x =
      diagFunctionAlgEquiv K d₁ (diagFunctionAlgEquiv K d₂ x)
    rw [diagFunctionAlgEquiv_mul, AlgEquiv.trans_apply]
  smul_zero _ := map_zero _; smul_add _ x y := map_add _ x y
  smul_one _ := map_one _; smul_mul _ x y := map_mul _ x y

end DiagonalFieldAction

section ChartRationality

variable {ι : Type*} [LinearOrder ι] {k : ℕ}

/-- Injectivity of the single-column update `Function.update τ_{J₀} p.1 p.2`. -/
theorem pluckerChartUpdate_injective (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) :
    Function.Injective
      (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.1) := by
  let τ₀ := ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀)
  have hmem : ∀ t, τ₀ t ∈ (J₀ : Finset ι) := fun t ↦ Set.powersetCard.mem_coe_iff.mpr
    ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J₀ _).mp ⟨t, rfl⟩)
  intro i j hij; by_cases hip : i = p.1 <;> by_cases hjp : j = p.1
  · rw [hip, hjp]
  · subst hip; simp only [Function.update_self, Function.update_of_ne hjp] at hij
    exact absurd (hij ▸ hmem j) p.2.2
  · subst hjp; simp only [Function.update_self, Function.update_of_ne hip] at hij
    exact absurd (hij.symm ▸ hmem i) p.2.2
  · simp only [Function.update_of_ne hip, Function.update_of_ne hjp] at hij
    exact (Set.powersetCard.ofFinEmbEquiv.symm J₀).injective hij

/-- The `k`-subset obtained from `J₀` by replacing its `p.1`-th element with `p.2`. -/
noncomputable def pluckerChartSubset (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) :
    Set.powersetCard ι k :=
  Set.powersetCard.ofFinEmb k ι
    ⟨Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.1,
      pluckerChartUpdate_injective J₀ p⟩

/-- Definitional formula for `pluckerChartSubset`. -/
theorem pluckerChartSubset_def (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) :
    pluckerChartSubset J₀ p = Set.powersetCard.ofFinEmb k ι
      ⟨Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.1,
        pluckerChartUpdate_injective J₀ p⟩ := by rfl

/-- The sorting sign `±1` aligning `Function.update τ_{J₀} p.1 p.2` with `pluckerChartSubset`. -/
noncomputable def pluckerChartSign (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) : ℤˣ :=
  Equiv.Perm.sign (pluckerSortingPerm (pluckerChartUpdate_injective J₀ p))

/-- Definitional formula for `pluckerChartSign`. -/
theorem pluckerChartSign_def (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) :
    pluckerChartSign J₀ p =
      Equiv.Perm.sign (pluckerSortingPerm (pluckerChartUpdate_injective J₀ p)) := by rfl

/-- Affine chart coordinate function `± p_{I_p} / p_{J₀}` in `↥(PluckerFunctionField K ι k)`. -/
noncomputable def pluckerChartRatio (K : Type*) [Field K] (J₀ : Set.powersetCard ι k)
    (p : PluckerChartIdx J₀) : ↥(PluckerFunctionField K ι k) :=
  ⟨(pluckerChartSign J₀ p : ℤ) •
      (genericPluckerCoord K ι k (pluckerChartSubset J₀ p) / genericPluckerCoord K ι k J₀),
    (PluckerFunctionField K ι k).zsmul_mem
      (div_genericPluckerCoord_mem_pluckerFunctionField K ι k (pluckerChartSubset J₀ p) J₀) _⟩

/-- Coercion of `pluckerChartRatio K J₀ p` into `PluckerAmbientField K ι k`. -/
@[simp]
theorem coe_pluckerChartRatio (K : Type*) [Field K] (J₀ : Set.powersetCard ι k)
    (p : PluckerChartIdx J₀) :
    (pluckerChartRatio K J₀ p : PluckerAmbientField K ι k) =
      (pluckerChartSign J₀ p : ℤ) •
        (genericPluckerCoord K ι k (pluckerChartSubset J₀ p) / genericPluckerCoord K ι k J₀) := by
  rfl

/-- Expression of `pluckerChartRatio` as a ratio of unsorted generic Plücker minors. -/
theorem coe_pluckerChartRatio_eq_minor_div (K : Type*) [Field K] (J₀ : Set.powersetCard ι k)
    (p : PluckerChartIdx J₀) :
    (pluckerChartRatio K J₀ p : PluckerAmbientField K ι k) =
      algebraMap (PluckerAmbientPoly K ι k) (PluckerAmbientField K ι k)
          ((genericPluckerMatrix K ι k).pluckerMinor
            (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.1)) /
        algebraMap (PluckerAmbientPoly K ι k) (PluckerAmbientField K ι k)
          ((genericPluckerMatrix K ι k).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm J₀)) := by
  have hcomp : Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.1 =
      ⇑(Set.powersetCard.ofFinEmbEquiv.symm (pluckerChartSubset J₀ p)) ∘
        ⇑(pluckerSortingPerm (pluckerChartUpdate_injective J₀ p)) := by
    rw [pluckerChartSubset_def]
    exact (ofFinEmbEquiv_symm_comp_pluckerSortingPerm (pluckerChartUpdate_injective J₀ p)).symm
  rw [coe_pluckerChartRatio, genericPluckerCoord_def, genericPluckerCoord_def]
  conv_rhs => rw [hcomp, Matrix.pluckerMinor_comp_perm, ← zsmul_eq_mul, map_zsmul]
  rw [pluckerChartSign_def, smul_div_assoc]

private lemma map_genericPluckerMatrix_evalChart (K : Type*) [Field K]
    (J₀ : Set.powersetCard ι k) :
    (genericPluckerMatrix K ι k).map
        (MvPolynomial.aeval fun q : Fin k × ι ↦ pluckerChartMatrix K J₀ q.1 q.2).toRingHom =
      Matrix.of (pluckerChartMatrix K J₀) := by
  refine Matrix.ext fun r i ↦ ?_
  change (MvPolynomial.aeval fun q : Fin k × ι ↦ pluckerChartMatrix K J₀ q.1 q.2)
    (genericPluckerMatrix K ι k r i) = pluckerChartMatrix K J₀ r i
  rw [genericPluckerMatrix_apply]; exact MvPolynomial.aeval_X _ (r, i)

private lemma aeval_pluckerChartMatrix_pluckerMinor_update (K : Type*) [Field K]
    (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) :
    MvPolynomial.aeval (fun q : Fin k × ι ↦ pluckerChartMatrix K J₀ q.1 q.2)
        ((genericPluckerMatrix K ι k).pluckerMinor
          (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.1)) =
      MvPolynomial.X p := by
  let evalChart : PluckerAmbientPoly K ι k →ₐ[K] MvPolynomial (PluckerChartIdx J₀) K :=
    MvPolynomial.aeval fun q : Fin k × ι ↦ pluckerChartMatrix K J₀ q.1 q.2
  change evalChart.toRingHom _ = _
  rw [← Matrix.pluckerMinor_map, map_genericPluckerMatrix_evalChart K J₀,
    Matrix.pluckerMinor_def, Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq,
      Matrix.pluckerSubmatrix_apply, Matrix.of_apply]
    rw [Finset.prod_eq_single p.1]
    · simp
    · intro j _ hjp; simp [Function.update_of_ne hjp]
    · intro hp; exact absurd (Finset.mem_univ p.1) hp
  · intro σ _ hσ1
    have hex : ∃ j : Fin k, j ≠ p.1 ∧ σ j ≠ j := by
      by_contra! hall; apply hσ1; refine Equiv.ext fun j ↦ ?_; rw [Equiv.Perm.coe_one, id_eq]
      by_cases hjp : j = p.1
      · subst hjp; by_contra hσp; exact hσp (σ.injective (hall (σ p.1) hσp))
      · exact hall j hjp
    obtain ⟨j, hjp, hσj⟩ := hex
    have hzero : pluckerChartMatrix K J₀ (σ j)
        (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.1 j) = 0 := by
      rw [Function.update_of_ne hjp, pluckerChartMatrix_ofFinEmbEquiv_symm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hσj]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hzero), smul_zero]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

/-- The affine chart coordinates `pluckerChartRatio K J₀` are algebraically independent over `K`.
-/
theorem algebraicIndependent_pluckerChartRatio (K : Type*) [Field K]
    (J₀ : Set.powersetCard ι k) : AlgebraicIndependent K (pluckerChartRatio K J₀) := by
  rw [algebraicIndependent_iff]; intro P hP
  have hval_comp :
      (PluckerFunctionField K ι k).val.comp (MvPolynomial.aeval (pluckerChartRatio K J₀)) =
        MvPolynomial.aeval (fun p ↦ (pluckerChartRatio K J₀ p : PluckerAmbientField K ι k)) :=
    MvPolynomial.algHom_ext fun p ↦ by simp
  have hPamb : MvPolynomial.aeval
      (fun p ↦ (pluckerChartRatio K J₀ p : PluckerAmbientField K ι k)) P = 0 := by
    rw [← hval_comp, AlgHom.comp_apply, hP, map_zero]
  let A := PluckerAmbientPoly K ι k
  let D₀ : A :=
    (genericPluckerMatrix K ι k).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm J₀)
  let Np : PluckerChartIdx J₀ → A := fun p ↦ (genericPluckerMatrix K ι k).pluckerMinor
    (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.1)
  let d := P.totalDegree
  let Q : A := ∑ m ∈ P.support,
    MvPolynomial.C (P.coeff m) * (∏ p ∈ m.support, Np p ^ m p) * D₀ ^ (d - m.sum fun _ e ↦ e)
  have hD₀_ne : algebraMap A (FractionRing A) D₀ ≠ 0 := by
    rw [← genericPluckerCoord_def]; exact genericPluckerCoord_ne_zero K ι k J₀
  have hQ_frac : algebraMap A (FractionRing A) Q =
      (algebraMap A (FractionRing A) D₀) ^ d *
        MvPolynomial.aeval (fun p ↦ (pluckerChartRatio K J₀ p : PluckerAmbientField K ι k)) P := by
    conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
    simp only [Q, map_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hdeg : (m.sum fun _ e ↦ e) ≤ d := MvPolynomial.le_totalDegree hm
    conv_rhs => rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd,
      IsScalarTower.algebraMap_apply K A (FractionRing A),
      show (algebraMap K A) (P.coeff m) = MvPolynomial.C (P.coeff m) from rfl]
    simp only [map_pow, MvPolynomial.aeval_X, map_mul, map_prod]
    have hpart : (algebraMap A (FractionRing A) D₀) ^ (m.sum fun _ e ↦ e) *
        (m.prod fun p e ↦ (pluckerChartRatio K J₀ p : PluckerAmbientField K ι k) ^ e) =
        ∏ p ∈ m.support, (algebraMap A (FractionRing A) (Np p)) ^ m p := by
      rw [Finsupp.sum, Finsupp.prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [coe_pluckerChartRatio_eq_minor_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hD₀_ne)]
    conv_rhs => rw [← Nat.sub_add_cancel hdeg, pow_add]
    rw [← hpart]; ring
  rw [hPamb, mul_zero] at hQ_frac
  have hQ_zero : Q = 0 := IsFractionRing.injective A (FractionRing A) (by simpa using hQ_frac)
  let evalChart : A →ₐ[K] MvPolynomial (PluckerChartIdx J₀) K :=
    MvPolynomial.aeval fun q : Fin k × ι ↦ pluckerChartMatrix K J₀ q.1 q.2
  have heval_D₀ : evalChart D₀ = 1 := by
    change evalChart.toRingHom D₀ = 1
    rw [← Matrix.pluckerMinor_map, map_genericPluckerMatrix_evalChart K J₀,
      Matrix.pluckerMinor_ofFinEmbEquiv_symm]; exact plucker_pluckerChartMatrix_self K J₀
  have heval_Q : evalChart Q = P := by
    simp only [Q, map_sum, map_mul, map_pow, map_prod]; conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hC : evalChart (MvPolynomial.C (P.coeff m)) = MvPolynomial.C (P.coeff m) := by
      rw [← MvPolynomial.algebraMap_eq, evalChart.commutes, MvPolynomial.algebraMap_eq]
    rw [hC, heval_D₀, one_pow, mul_one, MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [aeval_pluckerChartMatrix_pluckerMinor_update K J₀ p]
  rw [← heval_Q, hQ_zero, map_zero]

private lemma genericPluckerCoord_div_mem_adjoin_chart (K : Type*) [Field K]
    (J₀ : Set.powersetCard ι k) (I : Set.powersetCard ι k) :
    genericPluckerCoord K ι k I / genericPluckerCoord K ι k J₀ ∈
      IntermediateField.adjoin K (Set.range fun p : PluckerChartIdx J₀ ↦
        (pluckerChartRatio K J₀ p : PluckerAmbientField K ι k)) := by
  cases k with
  | zero =>
    have hI : I = J₀ := SetLike.ext fun x ↦ by
      simp [← Set.powersetCard.mem_coe_iff, Finset.card_eq_zero.mp I.prop,
        Finset.card_eq_zero.mp J₀.prop]
    rw [hI, div_self (genericPluckerCoord_ne_zero K ι 0 J₀)]; exact IntermediateField.one_mem _
  | succ m =>
    let S := IntermediateField.adjoin K (Set.range fun p : PluckerChartIdx J₀ ↦
      (pluckerChartRatio K J₀ p : PluckerAmbientField K ι (m + 1)))
    let evalRatio : MvPolynomial (Set.powersetCard ι (m + 1)) K →ₐ[K]
        PluckerAmbientField K ι (m + 1) := MvPolynomial.aeval fun L ↦
      genericPluckerCoord K ι (m + 1) L / genericPluckerCoord K ι (m + 1) J₀
    have hker : dehomogPluckerIdeal K J₀ ≤ RingHom.ker evalRatio.toRingHom := by
      rw [dehomogPluckerIdeal_def, sup_le_iff, pluckerIdeal_le_iff, Ideal.span_singleton_le_iff_mem]
      refine ⟨fun A B ↦ ?_, ?_⟩
      · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        let c : PluckerAmbientField K ι (m + 1) := (genericPluckerCoord K ι (m + 1) J₀)⁻¹
        have hsc : ∀ σ : Fin (m + 1) → ι, evalRatio (signedPluckerVar K σ) =
            c * MvPolynomial.aeval (genericPluckerCoord K ι (m + 1)) (signedPluckerVar K σ) :=
          fun σ ↦ by
            classical
            rw [signedPluckerVar_def]; split_ifs
            · simp [evalRatio, c, div_eq_mul_inv, mul_comm, zsmul_eq_mul]; ring
            · simp
        rw [pluckerQuadric_def, map_sum]
        have hsum : ∑ r : Fin (m + 2),
            evalRatio ((-1) ^ (r : ℕ) * signedPluckerVar K (Fin.snoc A (B r)) *
              signedPluckerVar K (B ∘ r.succAbove)) =
            c ^ 2 * MvPolynomial.aeval (genericPluckerCoord K ι (m + 1))
              (pluckerQuadric K A B) := by
          rw [pluckerQuadric_def, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [map_mul, map_pow, map_neg, map_one, hsc]; ring
        rw [hsum, genericPluckerCoord_pluckerQuadric, mul_zero]
      · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_one,
          MvPolynomial.aeval_X, div_self (genericPluckerCoord_ne_zero K ι (m + 1) J₀), sub_self]
    let desc := Ideal.Quotient.liftₐ (dehomogPluckerIdeal K J₀) evalRatio fun _ ha ↦ hker ha
    obtain ⟨Q, hQ⟩ := chartToDehomogPluckerAlgHom_surjective K J₀
      (Ideal.Quotient.mk (dehomogPluckerIdeal K J₀) (MvPolynomial.X I))
    have hcomp : desc.comp (chartToDehomogPluckerAlgHom K J₀) =
        MvPolynomial.aeval (fun p : PluckerChartIdx J₀ ↦
          (pluckerChartRatio K J₀ p : PluckerAmbientField K ι (m + 1))) := by
      refine MvPolynomial.algHom_ext fun p ↦ ?_
      rw [AlgHom.comp_apply, chartToDehomogPluckerAlgHom_X]
      change evalRatio (signedPluckerVar K
        (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.1)) = _
      have hupd : Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.1 =
          ⇑(Set.powersetCard.ofFinEmbEquiv.symm (pluckerChartSubset J₀ p)) ∘
            ⇑(pluckerSortingPerm (pluckerChartUpdate_injective J₀ p)) := by
        rw [pluckerChartSubset_def]
        exact (ofFinEmbEquiv_symm_comp_pluckerSortingPerm (pluckerChartUpdate_injective J₀ p)).symm
      rw [signedPluckerVar_eq_sign_smul_X K hupd, map_zsmul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, coe_pluckerChartRatio, pluckerChartSign_def]
    have hmem : MvPolynomial.aeval (fun p : PluckerChartIdx J₀ ↦
        (pluckerChartRatio K J₀ p : PluckerAmbientField K ι (m + 1))) Q ∈ S :=
      PaperLib.MvPolynomial.aeval_mem_adjoin_range _ Q
    rw [← AlgHom.congr_fun hcomp Q, AlgHom.comp_apply, hQ] at hmem
    change evalRatio (MvPolynomial.X I) ∈ S at hmem; rw [MvPolynomial.aeval_X] at hmem; exact hmem

/-- The affine chart coordinates `pluckerChartRatio K J₀` generate `PluckerFunctionField K ι k`.
-/
@[simp]
theorem adjoin_pluckerChartRatio_eq_top (K : Type*) [Field K] (J₀ : Set.powersetCard ι k) :
    IntermediateField.adjoin K (Set.range (pluckerChartRatio K J₀)) = ⊤ := by
  rw [eq_top_iff]; rintro x -
  let S := (IntermediateField.adjoin K (Set.range (pluckerChartRatio K J₀))).map
    (PluckerFunctionField K ι k).val
  have hS_eq : S = IntermediateField.adjoin K (Set.range fun p : PluckerChartIdx J₀ ↦
      (pluckerChartRatio K J₀ p : PluckerAmbientField K ι k)) := by
    dsimp only [S]; rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  have hle : PluckerFunctionField K ι k ≤ S := by
    rw [pluckerFunctionField_eq_adjoin_div J₀, IntermediateField.adjoin_le_iff, hS_eq]
    rintro y ⟨I, rfl⟩; exact genericPluckerCoord_div_mem_adjoin_chart K J₀ I
  obtain ⟨y, hy, hyx⟩ := hle x.2; have hy_eq : y = x := Subtype.ext hyx; rwa [← hy_eq]

/-- Canonical `K`-algebra isomorphism between `↥(PluckerFunctionField K ι k)` and
`FractionRing (MvPolynomial (PluckerChartIdx J₀) K)`. -/
noncomputable def pluckerFunctionFieldAlgEquivChart (K : Type*) [Field K]
    (J₀ : Set.powersetCard ι k) :
    ↥(PluckerFunctionField K ι k) ≃ₐ[K] FractionRing (MvPolynomial (PluckerChartIdx J₀) K) :=
  ((algebraicIndependent_pluckerChartRatio K J₀).aevalEquivField.trans
    ((IntermediateField.equivOfEq (adjoin_pluckerChartRatio_eq_top K J₀)).trans
      IntermediateField.topEquiv)).symm

/-- Inverse image of chart variable `p` under `pluckerFunctionFieldAlgEquivChart`. -/
theorem pluckerFunctionFieldAlgEquivChart_symm_fractionRingX (K : Type*) [Field K]
    (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) :
    (pluckerFunctionFieldAlgEquivChart K J₀).symm
        (PaperLib.MvPolynomial.fractionRingX K (PluckerChartIdx J₀) p) =
      pluckerChartRatio K J₀ p := by
  change ((algebraicIndependent_pluckerChartRatio K J₀).aevalEquivField.trans
    ((IntermediateField.equivOfEq (adjoin_pluckerChartRatio_eq_top K J₀)).trans
      IntermediateField.topEquiv))
      (PaperLib.MvPolynomial.fractionRingX K (PluckerChartIdx J₀) p) = _
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]; apply Subtype.ext; simp

/-- Forward image of `pluckerChartRatio K J₀ p` under `pluckerFunctionFieldAlgEquivChart`. -/
@[simp]
theorem pluckerFunctionFieldAlgEquivChart_apply_pluckerChartRatio (K : Type*) [Field K]
    (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) :
    pluckerFunctionFieldAlgEquivChart K J₀ (pluckerChartRatio K J₀ p) =
      PaperLib.MvPolynomial.fractionRingX K (PluckerChartIdx J₀) p := by
  rw [← pluckerFunctionFieldAlgEquivChart_symm_fractionRingX K J₀ p, AlgEquiv.apply_symm_apply]

/-- Pure transcendence of `PluckerFunctionField K ι k` whenever a chart `J₀` exists. -/
theorem isPurelyTranscendental_pluckerFunctionField_of_nonempty (K : Type*) [Field K]
    [Nonempty (Set.powersetCard ι k)] :
    PaperLib.Algebra.IsPurelyTranscendental K ↥(PluckerFunctionField K ι k) := by
  obtain ⟨J₀⟩ := ‹Nonempty (Set.powersetCard ι k)›
  exact PaperLib.Algebra.IsPurelyTranscendental.of_algEquiv_fractionRing
    (pluckerFunctionFieldAlgEquivChart K J₀).symm

/-- For finite `ι` and `k ≤ Fintype.card ι`, `↥(PluckerFunctionField K ι k)` is purely
transcendental over `K`. -/
theorem isPurelyTranscendental_pluckerFunctionField (K : Type*) [Field K] [Fintype ι]
    (hk : k ≤ Fintype.card ι) :
    PaperLib.Algebra.IsPurelyTranscendental K ↥(PluckerFunctionField K ι k) :=
  have : Nonempty (Set.powersetCard ι k) := Set.powersetCard.nonempty_iff.mpr hk
  isPurelyTranscendental_pluckerFunctionField_of_nonempty K

/-- For finite `ι` and `k ≤ Fintype.card ι`, `Algebra.trdeg K ↥(PluckerFunctionField K ι k)`
equals `k * (Fintype.card ι - k)`. -/
theorem trdeg_pluckerFunctionField (K : Type*) [Field K] [Fintype ι]
    (hk : k ≤ Fintype.card ι) :
    Algebra.trdeg K ↥(PluckerFunctionField K ι k) = ↑(k * (Fintype.card ι - k)) := by
  rcases Set.powersetCard.nonempty_iff.mpr hk with ⟨J₀⟩
  rw [(pluckerFunctionFieldAlgEquivChart K J₀).trdeg_eq,
    PaperLib.MvPolynomial.trdeg_fractionRing]
  simp only [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card, natCard_pluckerChartIdx,
    Cardinal.lift_natCast]

end ChartRationality

end Module.Grassmannian
