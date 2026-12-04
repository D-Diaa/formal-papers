module

public import PaperLib.InformationTheory.Coding.LeeCode.Defs
public import Mathlib.GroupTheory.Index

import PaperLib.InformationTheory.Coding.LeeCode.Diametric
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diameter-Perfect Lee Codes (`DPL(n, d)`) and Horak–AlBdaiwi Lattice-Tiling Theorems

This module develops diameter-perfect Lee codes (`DPL(n, d)`) and proves the
Horak–AlBdaiwi (2012) structural theorems under standard Lean axioms:

1. **Diameter-perfect Lee codes and the Horak–AlBdaiwi conjecture**: defines
   `PaperLib.InformationTheory.IsDiameterPerfectLeeCode` and
   `PaperLib.InformationTheory.HorakAlBdaiwiDPLConjecture`, and proves
   `PaperLib.InformationTheory.IsPerfectLeeCode.isDiameterPerfectLeeCode`
   (`PL(n, r) → DPL(n, 2 * r + 1)`).
2. **Structural index and lattice-tiling theorems**: proves via periodic box-counting on
   `Fin n → ℤ` and the Ahlswede–Blinovsky diametric theorem the index identity
   `PaperLib.InformationTheory.IsLinearDiameterPerfectLeeCode.natIndex_eq_maxLeeAnticodeCard`,
   the optimal-anticode and double-Lee-sphere lattice-tiling theorems
   `PaperLib.InformationTheory.IsLinearDiameterPerfectLeeCode.isLatticeTiling_of_isLeeAnticode`
   and
   `PaperLib.InformationTheory.IsLinearDiameterPerfectLeeCode.isLatticeTiling_doubleLeeSphere`,
   the odd-diameter linear equivalence
   `PaperLib.InformationTheory.isDiameterPerfectLeeCode_coe_addSubgroup_odd_iff_isPerfectLeeCode`,
   and the finite abelian group criterion
   `PaperLib.InformationTheory.isLatticeTiling_iff_exists_addMonoidHom_bijOn`.
3. **Concrete `[Nontrivial]` witness**: constructs an explicit linear `DPL(2, 4)` lattice code
   `L = {(x₀, x₁) ∈ ℤ² : x₀ + 3 x₁ ≡ 0 (mod 8)}` tiling `ℤ²` by the double Lee sphere of
   radius `1` and cardinality `8`.

## Main definitions

* `PaperLib.InformationTheory.IsDiameterPerfectLeeCode`,
  `PaperLib.InformationTheory.HorakAlBdaiwiDPLConjecture`.

## Main results

* `PaperLib.InformationTheory.isDiameterPerfectLeeCode_def`,
  `PaperLib.InformationTheory.horakAlBdaiwiDPLConjecture_def`,
  `PaperLib.InformationTheory.horakAlBdaiwiDPLConjecture_iff`.
* `PaperLib.InformationTheory.IsPerfectLeeCode.isDiameterPerfectLeeCode`,
  `PaperLib.InformationTheory.IsLinearDiameterPerfectLeeCode.natIndex_eq_maxLeeAnticodeCard`,
  `PaperLib.InformationTheory.IsLinearDiameterPerfectLeeCode.isLatticeTiling_of_isLeeAnticode`,
  `PaperLib.InformationTheory.IsLinearDiameterPerfectLeeCode.isLatticeTiling_doubleLeeSphere`,
  `PaperLib.InformationTheory.isDiameterPerfectLeeCode_coe_addSubgroup_odd_iff_isPerfectLeeCode`,
  `PaperLib.InformationTheory.isLatticeTiling_iff_exists_addMonoidHom_bijOn`,
  `PaperLib.InformationTheory.exists_addSubgroup_isDiameterPerfectLeeCode_fin_two_four`.

## References

* P. Horak and B. F. AlBdaiwi, "Diameter perfect Lee codes",
  *IEEE Trans. Inform. Theory* 58 (2012), 5490–5499, doi:10.1109/TIT.2012.2196257.
* T. Etzion, "Product constructions for perfect Lee codes",
  *IEEE Trans. Inform. Theory* 57 (2011), 7473–7481, doi:10.1109/TIT.2011.2161133.
* R. Ahlswede and V. Blinovsky, *Lectures on Advances in Combinatorics*, Springer, 2008,
  doi:10.1007/978-3-540-78602-3.
-/

public section

open Finset Function Set

namespace PaperLib.InformationTheory

section DiameterPerfect

/-- A code `C ⊆ Fin n → ℤ` is diameter-`d` perfect (`IsDiameterPerfectLeeCode C d`, `DPL(n, d)`)
if `C` has minimum Lee distance at least `d` and there exists a partition
`W : I → Finset (Fin n → ℤ)` of `Fin n → ℤ` into Lee `(d - 1)`-anticodes of maximum cardinality
`maxLeeAnticodeCard n (d - 1)` such that `C` is a transversal of `W`. -/
@[expose] def IsDiameterPerfectLeeCode {n : ℕ} (C : Set (Fin n → ℤ)) (d : ℕ) : Prop :=
  IsLeeDiamCode C d ∧
    ∃ (I : Type) (W : I → Finset (Fin n → ℤ)),
      (∀ i : I, IsLeeAnticode (W i) (d - 1) ∧ #(W i) = maxLeeAnticodeCard n (d - 1)) ∧
      (∀ x : Fin n → ℤ, ∃! i : I, x ∈ W i) ∧
      IsSetTransversal C (fun i : I ↦ (W i : Set (Fin n → ℤ)))

/-- Definitional expansion of `PaperLib.InformationTheory.IsDiameterPerfectLeeCode`. -/
theorem isDiameterPerfectLeeCode_def {n : ℕ} (C : Set (Fin n → ℤ)) (d : ℕ) :
    IsDiameterPerfectLeeCode C d =
      (IsLeeDiamCode C d ∧
        ∃ (I : Type) (W : I → Finset (Fin n → ℤ)),
          (∀ i : I, IsLeeAnticode (W i) (d - 1) ∧ #(W i) = maxLeeAnticodeCard n (d - 1)) ∧
          (∀ x : Fin n → ℤ, ∃! i : I, x ∈ W i) ∧
          IsSetTransversal C (fun i : I ↦ (W i : Set (Fin n → ℤ)))) := rfl

/-- **Horak–AlBdaiwi (2012) DPL Conjecture**: there do not exist diameter-`d` perfect Lee codes
in $\mathbb{Z}^n$ for `n ≥ 3` and `d > 4`, except possibly at `(n, d) = (3, 6)`.

Reference: P. Horak and B. F. AlBdaiwi, *"Diameter perfect Lee codes"*, IEEE Trans. Inform.
Theory 58(8), 5490–5499 (2012); T. Etzion, *"Product constructions for perfect Lee codes"*,
IEEE Trans. Inform. Theory 57(11), 7473–7481 (2011). -/
@[expose] def HorakAlBdaiwiDPLConjecture : Prop :=
  ∀ n d : ℕ, 3 ≤ n → 4 < d → ¬ (n = 3 ∧ d = 6) →
    ¬ ∃ C : Set (Fin n → ℤ), IsDiameterPerfectLeeCode C d

/-- Definitional expansion of `PaperLib.InformationTheory.HorakAlBdaiwiDPLConjecture`. -/
theorem horakAlBdaiwiDPLConjecture_def :
    HorakAlBdaiwiDPLConjecture =
      (∀ n d : ℕ, 3 ≤ n → 4 < d → ¬ (n = 3 ∧ d = 6) →
        ¬ ∃ C : Set (Fin n → ℤ), IsDiameterPerfectLeeCode C d) := rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.HorakAlBdaiwiDPLConjecture`. -/
theorem horakAlBdaiwiDPLConjecture_iff :
    HorakAlBdaiwiDPLConjecture ↔
      ∀ n d : ℕ, 3 ≤ n → 4 < d → ¬ (n = 3 ∧ d = 6) →
        ¬ ∃ C : Set (Fin n → ℤ), IsDiameterPerfectLeeCode C d := Iff.rfl

/-- Every `r`-perfect Lee code (`PL(n, r)`) is diameter-`(2 * r + 1)` perfect
(`DPL(n, 2 * r + 1)`), when `1 ≤ n` (or `r = 0`). -/
theorem IsPerfectLeeCode.isDiameterPerfectLeeCode {n r : ℕ} (hn : 1 ≤ n ∨ r = 0)
    {C : Set (Fin n → ℤ)} (h : IsPerfectLeeCode C r) :
    IsDiameterPerfectLeeCode C (2 * r + 1) := by
  have hdiam := h.isLeeDiamCode
  rw [isPerfectLeeCode_iff] at h
  refine ⟨hdiam, C, fun c ↦ leeSphere c.1 r, fun c ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using isLeeAnticode_leeSphere c.1 r
  · rw [card_leeSphere, Nat.add_sub_cancel]
    rcases hn with hn | rfl
    · exact (maxLeeAnticodeCard_even_eq_leeSphereVolume hn r).symm
    · simp
  · intro x
    obtain ⟨c, hc, hx⟩ := h.2 x
    refine ⟨⟨c, hc⟩, hx, fun c' hc' ↦ Subtype.ext ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (h.1 c'.2 hc hne) hc' hx
  · rw [isSetTransversal_iff_of_pairwiseDisjoint]
    · intro c
      exact ⟨c.1, ⟨c.2, self_mem_leeSphere c.1 r⟩, fun c' ⟨hc', hmem⟩ ↦
        by_contra fun hne ↦ Finset.disjoint_left.mp (h.1 hc' c.2 hne)
          (self_mem_leeSphere c' r) hmem⟩
    · intro c₁ c₂ hne
      simpa using h.1 c₁.2 c₂.2 (fun hce ↦ hne (Subtype.ext hce))

private lemma card_quotient_eq_max_of_dpl {n d : ℕ} (hn : 1 ≤ n)
    {L : AddSubgroup (Fin n → ℤ)}
    (hL : IsDiameterPerfectLeeCode (L : Set (Fin n → ℤ)) d) :
    L.index = maxLeeAnticodeCard n (d - 1) := by
  classical
  obtain ⟨_hL_diam, I, W, hW_anti, hW_part, hW_trans⟩ := hL
  rw [isSetTransversal_iff] at hW_trans
  let M := maxLeeAnticodeCard n (d - 1)
  let π : (Fin n → ℤ) →+ (Fin n → ℤ) ⧸ L := QuotientAddGroup.mk' L
  have hcover_sphere : ∀ x : Fin n → ℤ, ∃ c ∈ L, leeDist x c ≤ d - 1 := by
    intro x
    obtain ⟨i, hi, -⟩ := hW_part x
    obtain ⟨c, ⟨hcL, hci⟩, -⟩ := hW_trans.1 i
    exact ⟨c, hcL, isLeeAnticode_iff.mp (hW_anti i).1 x hi c hci⟩
  have hfin_quot : Finite ((Fin n → ℤ) ⧸ L) := by
    refine Finite.of_surjective (fun y : leeSphere (0 : Fin n → ℤ) (d - 1) ↦ π y.1) ?_
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L q
    obtain ⟨c, hcL, hdist⟩ := hcover_sphere x
    refine ⟨⟨x - c, mem_leeSphere.mpr (by rwa [leeDist_zero_left, ← leeDist_def])⟩, ?_⟩
    change QuotientAddGroup.mk (x - c) = QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq, sub_eq_add_neg, neg_add_eq_sub]
    simpa [sub_sub_cancel] using L.neg_mem hcL
  let _ : Fintype ((Fin n → ℤ) ⧸ L) := Fintype.ofFinite _
  let N := L.index
  have hN_pos : 0 < N := by
    change 0 < L.index
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_pos
  have hN_mul_mem : ∀ x : Fin n → ℤ, (N : ℤ) • x ∈ L := fun x ↦ by
    have hord : addOrderOf (π x) ∣ N := by
      simpa [N, AddSubgroup.index_eq_card] using addOrderOf_dvd_natCard (π x)
    have hzero : N • π x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hord
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hzero
    simpa using hzero
  let _ : NeZero N := ⟨hN_pos.ne'⟩
  let modN : (Fin n → ℤ) →+ (Fin n → ZMod N) :=
    { toFun := fun x i ↦ (x i : ZMod N)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hker_modN : modN.ker ≤ L := by
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx
    have hdiv : ∀ i : Fin n, (N : ℤ) ∣ x i := fun i ↦ by
      have hi : (x i : ZMod N) = 0 := congrFun hx i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) N).mp hi
    let y : Fin n → ℤ := fun i ↦ x i / (N : ℤ)
    have hxy : x = (N : ℤ) • y := funext fun i ↦ (Int.mul_ediv_cancel' (hdiv i)).symm
    rw [hxy]
    exact hN_mul_mem y
  let H : AddSubgroup (Fin n → ZMod N) := L.map modN
  have hmem_L_iff (x : Fin n → ℤ) : x ∈ L ↔ modN x ∈ H := by
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hyL, hyx⟩
    have hsub : x - y ∈ modN.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hyx, sub_self]
    have hmem : x - y ∈ L := hker_modN hsub
    simpa using L.add_mem hmem hyL
  have hH_index : H.index = N := by
    have hsurj : Function.Surjective modN := fun z ↦
      ⟨fun i ↦ ((z i).val : ℤ), funext fun i ↦ by simp [modN]⟩
    rw [← AddSubgroup.index_comap_of_surjective H hsurj]
    have hEq : H.comap modN = L := by
      ext x; rw [AddSubgroup.mem_comap]; exact (hmem_L_iff x).symm
    rw [hEq]
  have hH_card_mul : #((Finset.univ : Finset (Fin n → ZMod N)).filter (· ∈ H)) * N = N ^ n := by
    have hcard_H : Fintype.card H =
        #((Finset.univ : Finset (Fin n → ZMod N)).filter (· ∈ H)) := by
      simpa using Fintype.card_of_subtype
        ((Finset.univ : Finset (Fin n → ZMod N)).filter (· ∈ H)) (by simp)
    have hlag := H.card_mul_index
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hH_index, hcard_H] at hlag
    simpa [Fintype.card_pi, ZMod.card] using hlag
  let box (a : Fin n → ℤ) (k : ℕ) : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun i : Fin n ↦ Finset.Ico (a i) (a i + (k * N : ℤ))
  have hunit_card (b : Fin n → ℤ) :
      #(Finset.filter (· ∈ L) (box b 1)) =
        #((Finset.univ : Finset (Fin n → ZMod N)).filter (· ∈ H)) := by
    let inv (z : Fin n → ZMod N) (i : Fin n) : ℤ :=
      b i + ((z i - (b i : ZMod N)).val : ℤ)
    have hmod_inv (z : Fin n → ZMod N) : modN (inv z) = z := by
      ext i
      simp only [modN, inv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_add,
        Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
    refine Finset.card_nbij' modN inv ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_coe, Finset.mem_filter] at hx
      rw [mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hmem_L_iff x).mp hx.2⟩
    · intro z hz
      rw [mem_coe, Finset.mem_filter] at hz
      rw [mem_coe, Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Ico.mpr ?_, ?_⟩
      · have hlt : (z i - (b i : ZMod N)).val < N := ZMod.val_lt _
        dsimp only [inv]; simp only [Nat.cast_one, one_mul]; omega
      · rw [hmem_L_iff, hmod_inv]; exact hz.2
    · intro x hx
      rw [mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hx
      ext i
      have hbi := Finset.mem_Ico.mp (hx.1 i)
      simp only [Nat.cast_one, one_mul] at hbi
      set m : ℕ := (x i - b i).toNat
      have hm_eq : (m : ℤ) = x i - b i := Int.toNat_of_nonneg (by omega)
      have hm_lt : m < N := by omega
      have hdiff : modN x i - (b i : ZMod N) = (m : ZMod N) := by
        have hcast : ((m : ℤ) : ZMod N) = (m : ZMod N) := Int.cast_natCast m
        rw [← hcast, hm_eq, Int.cast_sub]; rfl
      dsimp only [inv]
      rw [hdiff, ZMod.val_natCast_of_lt hm_lt, hm_eq]; omega
    · intro z _; exact hmod_inv z
  have htile_card (a : Fin n → ℤ) (k : ℕ) :
      #(Finset.filter (· ∈ L) (box a k)) =
        k ^ n * #((Finset.univ : Finset (Fin n → ZMod N)).filter (· ∈ H)) := by
    let Q := Fintype.piFinset fun _ : Fin n ↦ Finset.range k
    have hQ_card : #Q = k ^ n := by rw [Fintype.card_piFinset]; simp
    have hbi : Finset.filter (· ∈ L) (box a k) =
        Q.biUnion fun q ↦ Finset.filter (· ∈ L) (box (fun i ↦ a i + ((q i : ℤ) * N)) 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, Q, box, Fintype.mem_piFinset,
        Finset.mem_Ico, Finset.mem_range, Nat.cast_one, one_mul]
      constructor
      · rintro ⟨hx, hxL⟩
        refine ⟨fun i ↦ ((x i - a i) / (N : ℤ)).toNat, fun i ↦ ?_, fun i ↦ ?_, hxL⟩
        · have hxi := hx i
          have hdiv0 : 0 ≤ (x i - a i) / (N : ℤ) := Int.ediv_nonneg (by omega) (by omega)
          have hdiv1 : (x i - a i) / (N : ℤ) < (k : ℤ) :=
            Int.ediv_lt_of_lt_mul (by omega) (by omega)
          exact (Int.toNat_lt hdiv0).mpr hdiv1
        · have hxi := hx i
          have hdiv0 : 0 ≤ (x i - a i) / (N : ℤ) := Int.ediv_nonneg (by omega) (by omega)
          have htoNat : (((x i - a i) / (N : ℤ)).toNat : ℤ) = (x i - a i) / (N : ℤ) :=
            Int.toNat_of_nonneg hdiv0
          have hdm := Int.mul_ediv_add_emod (x i - a i) (N : ℤ)
          have hm0 : 0 ≤ (x i - a i) % (N : ℤ) := Int.emod_nonneg _ (by omega)
          have hm1 : (x i - a i) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
          rw [htoNat]
          constructor <;> nlinarith
      · rintro ⟨q, hq, hx, hxL⟩
        refine ⟨fun i ↦ ?_, hxL⟩
        have hqi := hq i
        have hxi := hx i
        constructor <;> nlinarith
    rw [hbi, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun q _ ↦ hunit_card _, Finset.sum_const, hQ_card, smul_eq_mul]
    · intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_Ico,
        Nat.cast_one, one_mul] at hx₁ hx₂
      apply hne; ext i
      have h1 := hx₁.1 i
      have h2 := hx₂.1 i
      have _hle : ((q₁ i : ℤ) - (q₂ i : ℤ)) * (N : ℤ) < (N : ℤ) := by nlinarith
      have _hge : -((N : ℤ)) < ((q₁ i : ℤ) - (q₂ i : ℤ)) * (N : ℤ) := by nlinarith
      nlinarith
  have hbox_card (a : Fin n → ℤ) (m : ℕ) : #(box a m) = (m * N) ^ n := by
    rw [Fintype.card_piFinset]
    have hIco (i : Fin n) : #(Finset.Ico (a i) (a i + (m * N : ℤ))) = m * N := by
      rw [Int.card_Ico, add_sub_cancel_left]
      exact Int.toNat_natCast (m * N)
    simp [hIco]
  have htile_mul_N (a : Fin n → ℤ) (k : ℕ) :
      #(Finset.filter (· ∈ L) (box a k)) * N = (k * N) ^ n := by
    rw [htile_card, mul_assoc, hH_card_mul, mul_pow]
  let i_of (x : Fin n → ℤ) : I := (hW_part x).choose
  have hi_of (x : Fin n → ℤ) : x ∈ W (i_of x) := (hW_part x).choose_spec.1
  let c_of (i : I) : Fin n → ℤ := (hW_trans.1 i).choose
  have hc_of (i : I) : c_of i ∈ L ∧ c_of i ∈ W i := (hW_trans.1 i).choose_spec.1
  have hbox_lower (k : ℕ) :
      (k * N) ^ n ≤ M * #(Finset.filter (· ∈ L)
        (box (fun _ ↦ -(d : ℤ)) (k + 2 * d))) := by
    have hsub : box (fun _ ↦ (0 : ℤ)) k ⊆
        (Finset.filter (· ∈ L) (box (fun _ ↦ -(d : ℤ)) (k + 2 * d))).biUnion
          fun c ↦ W (i_of c) := by
      intro x hx
      rw [Finset.mem_biUnion]
      let i := i_of x
      let c := c_of i
      have hxi : x ∈ W i := hi_of x
      have hci : c ∈ W i := (hc_of i).2
      have hcL : c ∈ L := (hc_of i).1
      have hc_eq : i_of c = i := by
        obtain ⟨j, -, huniq⟩ := hW_part c
        have h1 : i = j := huniq i (hc_of i).2
        have h2 : i_of c = j := huniq (i_of c) (hi_of c)
        exact h2.trans h1.symm
      have hdist : leeDist x c ≤ d - 1 := isLeeAnticode_iff.mp (hW_anti i).1 x hxi c hci
      have hc_box : c ∈ box (fun _ ↦ -(d : ℤ)) (k + 2 * d) := by
        rw [Fintype.mem_piFinset] at hx ⊢
        intro j
        have hxj := Finset.mem_Ico.mp (hx j)
        dsimp only at hxj
        have hcoord : (x j - c j).natAbs ≤ d - 1 := (natAbs_sub_le_leeDist x c j).trans hdist
        have h1 : -(d : ℤ) ≤ x j - c j := by omega
        have h2 : x j - c j ≤ (d : ℤ) := by omega
        rw [Finset.mem_Ico]
        dsimp only
        have _hN1 : (1 : ℤ) ≤ (N : ℤ) := by omega
        push_cast
        constructor <;> nlinarith
      refine ⟨c, Finset.mem_filter.mpr ⟨hc_box, hcL⟩, ?_⟩
      rwa [hc_eq]
    calc (k * N) ^ n = #(box (fun _ ↦ (0 : ℤ)) k) := (hbox_card _ k).symm
      _ ≤ #((Finset.filter (· ∈ L) (box (fun _ ↦ -(d : ℤ)) (k + 2 * d))).biUnion
            fun c ↦ W (i_of c)) := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ Finset.filter (· ∈ L) (box (fun _ ↦ -(d : ℤ)) (k + 2 * d)), #(W (i_of c)) :=
          Finset.card_biUnion_le
      _ = #(Finset.filter (· ∈ L) (box (fun _ ↦ -(d : ℤ)) (k + 2 * d))) * M := by
          rw [Finset.sum_congr rfl fun c _ ↦ (hW_anti (i_of c)).2, Finset.sum_const, smul_eq_mul]
      _ = M * #(Finset.filter (· ∈ L) (box (fun _ ↦ -(d : ℤ)) (k + 2 * d))) := mul_comm _ _
  have hbox_upper (k : ℕ) :
      M * #(Finset.filter (· ∈ L) (box (fun _ ↦ (0 : ℤ)) k)) ≤
        ((k + 2 * d) * N) ^ n := by
    have hdisj :
        (Finset.filter (· ∈ L) (box (fun _ ↦ (0 : ℤ)) k) : Set (Fin n → ℤ)).PairwiseDisjoint
          fun c ↦ W (i_of c) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Finset.disjoint_left]; intro y hy₁ hy₂
      obtain ⟨j, -, huniq⟩ := hW_part y
      have hij : i_of c₁ = i_of c₂ := (huniq _ hy₁).trans (huniq _ hy₂).symm
      have hc1W : c₁ ∈ W (i_of c₁) := hi_of c₁
      have hc2W : c₂ ∈ W (i_of c₁) := hij ▸ hi_of c₂
      obtain ⟨_, -, huniq_c⟩ := hW_trans.1 (i_of c₁)
      exact hne ((huniq_c c₁ ⟨(Finset.mem_filter.mp hc₁).2, hc1W⟩).trans
        (huniq_c c₂ ⟨(Finset.mem_filter.mp hc₂).2, hc2W⟩).symm)
    have hsub : (Finset.filter (· ∈ L) (box (fun _ ↦ (0 : ℤ)) k)).biUnion (fun c ↦ W (i_of c)) ⊆
        box (fun _ ↦ -(d : ℤ)) (k + 2 * d) := by
      intro y hy
      obtain ⟨c, hc, hyc⟩ := Finset.mem_biUnion.mp hy
      have hc_box := (Finset.mem_filter.mp hc).1
      rw [Fintype.mem_piFinset] at hc_box ⊢
      intro j
      have hcj := Finset.mem_Ico.mp (hc_box j)
      dsimp only at hcj
      have hdist : leeDist c y ≤ d - 1 :=
        isLeeAnticode_iff.mp (hW_anti (i_of c)).1 c (hi_of c) y hyc
      have hcoord : (c j - y j).natAbs ≤ d - 1 := (natAbs_sub_le_leeDist c y j).trans hdist
      have h1 : -(d : ℤ) ≤ c j - y j := by omega
      have h2 : c j - y j ≤ (d : ℤ) := by omega
      rw [Finset.mem_Ico]
      dsimp only
      have _hN1 : (1 : ℤ) ≤ (N : ℤ) := by omega
      push_cast
      constructor <;> nlinarith
    calc M * #(Finset.filter (· ∈ L) (box (fun _ ↦ (0 : ℤ)) k))
        = ∑ c ∈ Finset.filter (· ∈ L) (box (fun _ ↦ (0 : ℤ)) k), #(W (i_of c)) := by
          rw [Finset.sum_congr rfl fun c _ ↦ (hW_anti (i_of c)).2, Finset.sum_const, smul_eq_mul,
            mul_comm]
      _ = #((Finset.filter (· ∈ L) (box (fun _ ↦ (0 : ℤ)) k)).biUnion
            fun c ↦ W (i_of c)) := (Finset.card_biUnion hdisj).symm
      _ ≤ #(box (fun _ ↦ -(d : ℤ)) (k + 2 * d)) := Finset.card_le_card hsub
      _ = ((k + 2 * d) * N) ^ n := hbox_card _ (k + 2 * d)
  have hlower_N (k : ℕ) :
      N * k ^ n ≤ M * (k + 2 * d) ^ n := by
    have h := Nat.mul_le_mul_right N (hbox_lower k)
    rw [mul_assoc, htile_mul_N] at h
    have hNpow : N ^ n ≠ 0 := pow_ne_zero n hN_pos.ne'
    have hmul_eq : M * ((k + 2 * d) * N) ^ n = (M * (k + 2 * d) ^ n) * N ^ n := by
      rw [mul_pow]; ring
    have hmul_lhs : (k * N) ^ n * N = (N * k ^ n) * N ^ n := by
      rw [mul_pow]; ring
    rw [hmul_eq, hmul_lhs] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.pos_of_ne_zero hNpow)
  have hupper_M (k : ℕ) : M * k ^ n ≤ N * (k + 2 * d) ^ n := by
    have h := Nat.mul_le_mul_right N (hbox_upper k)
    rw [mul_assoc, htile_mul_N] at h
    have hNpow : N ^ n ≠ 0 := pow_ne_zero n hN_pos.ne'
    have hmul_lhs : M * (k * N) ^ n = (M * k ^ n) * N ^ n := by
      rw [mul_pow]; ring
    have hmul_rhs : ((k + 2 * d) * N) ^ n * N = (N * (k + 2 * d) ^ n) * N ^ n := by
      rw [mul_pow]; ring
    rw [hmul_lhs, hmul_rhs] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.pos_of_ne_zero hNpow)
  have asymp_le (A B C : ℕ) (hbound : ∀ k : ℕ, C ≤ k → A * k ^ n ≤ B * (k + 2 * d) ^ n) :
      A ≤ B := by
    by_contra hlt; push Not at hlt
    have hAB : B + 1 ≤ A := hlt
    have hlim : ∃ k : ℕ, C ≤ k ∧ B * (k + 2 * d) ^ n < (B + 1) * k ^ n := by
      have hdiff_le : ∀ m k c : ℕ, c ≤ k → (k + c) ^ m ≤ k ^ m + (2 ^ m - 1) * c * k ^ (m - 1) := by
        intro m
        induction m with
        | zero => intro k c _; simp
        | succ m ih =>
          intro k c hck
          rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
          · subst hm0; simp
          · have ih' := ih k c hck
            have hpow : k ^ m = k * k ^ (m - 1) := by
              obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
              simp [pow_succ']
            have hpow2 : k ^ (m + 1 - 1) = k ^ m := by simp
            have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
            have hcoeff : 1 + (2 ^ m - 1) + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
              rw [pow_succ']; omega
            calc (k + c) ^ (m + 1)
                = (k + c) ^ m * (k + c) := by rw [pow_succ]
              _ ≤ (k ^ m + (2 ^ m - 1) * c * k ^ (m - 1)) * (k + c) := Nat.mul_le_mul_right _ ih'
              _ = k ^ (m + 1) + k ^ m * c + (2 ^ m - 1) * c * (k ^ (m - 1) * k) +
                    (2 ^ m - 1) * c * k ^ (m - 1) * c := by rw [pow_succ]; ring
              _ ≤ k ^ (m + 1) + k ^ m * c + (2 ^ m - 1) * c * k ^ m +
                    (2 ^ m - 1) * c * k ^ m := by
                  have h1 : k ^ (m - 1) * k = k ^ m := by rw [mul_comm, ← hpow]
                  have h2 : (2 ^ m - 1) * c * k ^ (m - 1) * c ≤ (2 ^ m - 1) * c * k ^ m := by
                    calc (2 ^ m - 1) * c * k ^ (m - 1) * c
                        = (2 ^ m - 1) * c * (k ^ (m - 1) * c) := by ring
                      _ ≤ (2 ^ m - 1) * c * (k ^ (m - 1) * k) :=
                          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hck)
                      _ = (2 ^ m - 1) * c * k ^ m := by rw [h1]
                  rw [h1]; omega
              _ = k ^ (m + 1) + (1 + (2 ^ m - 1) + (2 ^ m - 1)) * c * k ^ m := by ring
              _ = k ^ (m + 1) + (2 ^ (m + 1) - 1) * c * k ^ (m + 1 - 1) := by
                  rw [hcoeff, hpow2]
      let k := C + 2 * d + B * (2 ^ n - 1) * (2 * d) + 1
      have hck : 2 * d ≤ k := by omega
      have hbd := hdiff_le n k (2 * d) hck
      have hk_pos : 0 < k := by omega
      have hpow_n : k ^ n = k * k ^ (n - 1) := by
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        simp [pow_succ']
      have hlt_k : B * (2 ^ n - 1) * (2 * d) < k := by omega
      have hmul_lt : B * (2 ^ n - 1) * (2 * d) * k ^ (n - 1) < k ^ n := by
        rw [hpow_n]
        exact Nat.mul_lt_mul_of_pos_right hlt_k (pow_pos hk_pos _)
      refine ⟨k, by omega, ?_⟩
      calc B * (k + 2 * d) ^ n
          ≤ B * (k ^ n + (2 ^ n - 1) * (2 * d) * k ^ (n - 1)) := Nat.mul_le_mul_left B hbd
        _ = B * k ^ n + B * (2 ^ n - 1) * (2 * d) * k ^ (n - 1) := by ring
        _ < B * k ^ n + k ^ n := Nat.add_lt_add_left hmul_lt _
        _ = (B + 1) * k ^ n := by ring
    obtain ⟨k, hkC, hk_lt⟩ := hlim
    have h1 := hbound k hkC
    have h2 : (B + 1) * k ^ n ≤ A * k ^ n := Nat.mul_le_mul_right _ hAB
    omega
  refine le_antisymm ?_ ?_
  · exact asymp_le N M 0 fun k _ ↦ hlower_N k
  · exact asymp_le M N 0 fun k _ ↦ hupper_M k

/-- **Horak–AlBdaiwi (2012) Structural Index Theorem**: if `L : AddSubgroup (Fin n → ℤ)` (`1 ≤ n`)
is a linear `DPL(n, d)` code, then `L.index = maxLeeAnticodeCard n (d - 1)`. -/
theorem IsLinearDiameterPerfectLeeCode.natIndex_eq_maxLeeAnticodeCard {n d : ℕ} (hn : 1 ≤ n)
    {L : AddSubgroup (Fin n → ℤ)}
    (hL : IsDiameterPerfectLeeCode (L : Set (Fin n → ℤ)) d) :
    L.index = maxLeeAnticodeCard n (d - 1) :=
  card_quotient_eq_max_of_dpl hn hL

/-- **Horak–AlBdaiwi (2012) Lattice-Tiling Theorem (General Optimal Anticode Form)**: if
`L : AddSubgroup (Fin n → ℤ)` (`1 ≤ n`) is a linear `DPL(n, d)` code (`1 ≤ d`), and
`V : Finset (Fin n → ℤ)` is any Lee `(d - 1)`-anticode of maximum cardinality
`#V = maxLeeAnticodeCard n (d - 1)`, then `{V + c : c ∈ L}` is a lattice tiling of
$\mathbb{Z}^n$. -/
theorem IsLinearDiameterPerfectLeeCode.isLatticeTiling_of_isLeeAnticode {n d : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) {L : AddSubgroup (Fin n → ℤ)}
    (hL : IsDiameterPerfectLeeCode (L : Set (Fin n → ℤ)) d)
    {V : Finset (Fin n → ℤ)} (hV_anti : IsLeeAnticode V (d - 1))
    (hV_card : #V = maxLeeAnticodeCard n (d - 1)) :
    IsLatticeTiling V L := by
  classical
  have hL_diam := hL.1
  let π : (Fin n → ℤ) →+ (Fin n → ℤ) ⧸ L := QuotientAddGroup.mk' L
  have hidx := card_quotient_eq_max_of_dpl hn hL
  have hfin_quot : Finite ((Fin n → ℤ) ⧸ L) := by
    rw [AddSubgroup.index_eq_card] at hidx
    exact Nat.finite_of_card_ne_zero (hidx ▸ (maxLeeAnticodeCard_pos n (d - 1)).ne')
  let _ : Fintype ((Fin n → ℤ) ⧸ L) := Fintype.ofFinite _
  have hinj : Set.InjOn π V := fun u hu v hv huv ↦ by
    by_contra hne
    have hsub : u - v ∈ L := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at huv
      simpa [neg_add_eq_sub] using L.neg_mem huv
    have hd1 : d ≤ leeDist u v := by
      rw [leeDist_def]
      exact isLeeDiamCode_coe_addSubgroup_iff.mp hL_diam (u - v) hsub (sub_ne_zero.mpr hne)
    have hd2 : leeDist u v ≤ d - 1 :=
      isLeeAnticode_iff.mp hV_anti u (mem_coe.mp hu) v (mem_coe.mp hv)
    omega
  have himg_card : #(V.image π) = Fintype.card ((Fin n → ℤ) ⧸ L) := by
    rw [Finset.card_image_of_injOn hinj, hV_card, ← hidx, AddSubgroup.index_eq_card,
      Nat.card_eq_fintype_card]
  have himg_univ : V.image π = Finset.univ := Finset.eq_univ_of_card _ himg_card
  rw [isLatticeTiling_iff, isZznTiling_iff_existsUnique_translate]
  intro x
  obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp (himg_univ ▸ Finset.mem_univ (π x))
  have hc_mem : x - v ∈ L := by
    change QuotientAddGroup.mk v = QuotientAddGroup.mk x at hv_eq
    rw [QuotientAddGroup.eq] at hv_eq
    simpa [sub_eq_add_neg, add_comm] using hv_eq
  refine ⟨x - v, ⟨hc_mem, (sub_sub_cancel x v).symm ▸ hv⟩, fun c' ⟨hc', hxc'⟩ ↦ ?_⟩
  have hπc' : π c' = 0 := (QuotientAddGroup.eq_zero_iff c').mpr hc'
  have hπ_eq : π (x - c') = π v := by
    rw [map_sub, hπc', sub_zero, hv_eq]
  have hv' := hinj (mem_coe.mpr hxc') (mem_coe.mpr hv) hπ_eq
  rw [← sub_sub_cancel x c', hv']

/-- **Horak–AlBdaiwi (2012) Double-Lee-Sphere Lattice Tiling Theorem**: if `1 ≤ n` and
`L : AddSubgroup (Fin n → ℤ)` is a linear `DPL(n, 2 * r + 2)` code, then for any centers
`u, v : Fin n → ℤ` with `leeDist u v = 1`, `L` forms a lattice tiling of $\mathbb{Z}^n$ by the
double Lee sphere `doubleLeeSphere u v r`. -/
theorem IsLinearDiameterPerfectLeeCode.isLatticeTiling_doubleLeeSphere {n : ℕ} (hn : 1 ≤ n)
    {r : ℕ} {L : AddSubgroup (Fin n → ℤ)}
    (hL : IsDiameterPerfectLeeCode (L : Set (Fin n → ℤ)) (2 * r + 2))
    {u v : Fin n → ℤ} (huv : leeDist u v = 1) :
    IsLatticeTiling (doubleLeeSphere u v r) L := by
  refine IsLinearDiameterPerfectLeeCode.isLatticeTiling_of_isLeeAnticode hn (by omega) hL
    (by simpa [show 2 * r + 2 - 1 = 2 * r + 1 by omega] using
      isLeeAnticode_doubleLeeSphere huv.le r) ?_
  rw [card_doubleLeeSphere hn huv r, show 2 * r + 2 - 1 = 2 * r + 1 by omega,
    maxLeeAnticodeCard_odd_eq_doubleLeeSphereVolume hn r]

/-- **Odd-diameter linear `DPL` equivalence**: for `1 ≤ n` and any additive subgroup
`L : AddSubgroup (Fin n → ℤ)`, `L` is `DPL(n, 2 * r + 1)` if and only if `L` is an `r`-perfect Lee
code (`PL(n, r)`). -/
theorem isDiameterPerfectLeeCode_coe_addSubgroup_odd_iff_isPerfectLeeCode {n r : ℕ}
    (hn : 1 ≤ n) (L : AddSubgroup (Fin n → ℤ)) :
    IsDiameterPerfectLeeCode (L : Set (Fin n → ℤ)) (2 * r + 1) ↔
      IsPerfectLeeCode (L : Set (Fin n → ℤ)) r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isDiameterPerfectLeeCode (Or.inl hn)⟩
  rw [isPerfectLeeCode_iff_isZznTiling, ← isLatticeTiling_iff]
  refine IsLinearDiameterPerfectLeeCode.isLatticeTiling_of_isLeeAnticode hn (by omega) h
    (by simpa using isLeeAnticode_leeSphere (0 : Fin n → ℤ) r) ?_
  rw [card_leeSphere, Nat.add_sub_cancel, maxLeeAnticodeCard_even_eq_leeSphereVolume hn r]

/-- **Horak–AlBdaiwi (2012) Group-Homomorphism Criterion**: a finite tile `V : Finset (Fin n → ℤ)`
admits a lattice tiling `IsLatticeTiling V L` by an additive subgroup `L : AddSubgroup (Fin n → ℤ)`
if and only if there exist a finite abelian group `G` of order `#V` and a group homomorphism
`φ : (Fin n → ℤ) →+ G` mapping `V` bijectively onto `G`. -/
theorem isLatticeTiling_iff_exists_addMonoidHom_bijOn {n : ℕ} (V : Finset (Fin n → ℤ)) :
    (∃ L : AddSubgroup (Fin n → ℤ), IsLatticeTiling V L) ↔
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
        Fintype.card G = #V ∧ ∃ φ : (Fin n → ℤ) →+ G, Set.BijOn φ V Set.univ := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    rw [isLatticeTiling_iff] at hL
    let π : (Fin n → ℤ) →+ (Fin n → ℤ) ⧸ L := QuotientAddGroup.mk' L
    have hbij : Set.BijOn π V Set.univ := by
      refine ⟨Set.mapsTo_univ _ _, fun u hu v hv huv ↦ ?_, fun q _ ↦ ?_⟩
      · have hsub : u - v ∈ L := by
          change QuotientAddGroup.mk u = QuotientAddGroup.mk v at huv
          rw [QuotientAddGroup.eq] at huv
          simpa [neg_add_eq_sub] using L.neg_mem huv
        obtain ⟨t, -, huniq⟩ := (isZznTiling_iff_existsUnique_translate.mp hL) u
        have h1 : 0 = t := huniq 0 ⟨L.zero_mem, by simpa using mem_coe.mp hu⟩
        have h2 : u - v = t := huniq (u - v) ⟨hsub, by simpa using mem_coe.mp hv⟩
        have huv0 : u - v = 0 := h2.trans h1.symm
        exact sub_eq_zero.mp huv0
      · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L q
        obtain ⟨t, ⟨htL, hxt⟩, -⟩ := (isZznTiling_iff_existsUnique_translate.mp hL) x
        refine ⟨x - t, hxt, ?_⟩
        change QuotientAddGroup.mk (x - t) = QuotientAddGroup.mk x
        rw [QuotientAddGroup.eq, sub_eq_add_neg, neg_add_eq_sub]
        simpa [sub_sub_cancel] using L.neg_mem htL
    have hfin : Finite ((Fin n → ℤ) ⧸ L) :=
      Finite.of_surjective (fun v : V ↦ π v.1) fun q ↦
        let ⟨v, hv, hvq⟩ := hbij.2.2 (Set.mem_univ q)
        ⟨⟨v, hv⟩, hvq⟩
    let _ : Fintype ((Fin n → ℤ) ⧸ L) := Fintype.ofFinite _
    have hcard_eq : Fintype.card ((Fin n → ℤ) ⧸ L) = #V := by
      have himg : V.image π = Finset.univ := Finset.eq_univ_iff_forall.mpr fun q ↦ by
        obtain ⟨v, hv, rfl⟩ := hbij.2.2 (Set.mem_univ q)
        exact Finset.mem_image_of_mem π hv
      rw [← Finset.card_univ, ← himg, Finset.card_image_of_injOn hbij.2.1]
    exact ⟨(Fin n → ℤ) ⧸ L, inferInstance, inferInstance, hcard_eq, π, hbij⟩
  · rintro ⟨G, _, _, _, φ, hbij⟩
    refine ⟨φ.ker, isLatticeTiling_iff.mpr (isZznTiling_iff_existsUnique_translate.mpr fun x ↦ ?_)⟩
    obtain ⟨v, hv, hv_eq⟩ := hbij.2.2 (Set.mem_univ (φ x))
    have hc_mem : x - v ∈ φ.ker := by simp [AddMonoidHom.mem_ker, map_sub, hv_eq]
    refine ⟨x - v, ⟨hc_mem, (sub_sub_cancel x v).symm ▸ hv⟩, fun c' ⟨hc', hxc'⟩ ↦ ?_⟩
    have hφ_eq : φ (x - c') = φ v := by
      rw [map_sub, AddMonoidHom.mem_ker.mp hc', sub_zero, hv_eq]
    have hv' := hbij.2.1 (mem_coe.mpr hxc') hv hφ_eq
    rw [← sub_sub_cancel x c', hv']

/-- **Concrete `[Nontrivial]` linear `DPL(2, 4)` witness**: the lattice
`L = {(x₀, x₁) ∈ ℤ² : x₀ + 3 x₁ ≡ 0 (mod 8)}` is a diameter-`4` perfect Lee code in `Fin 2 → ℤ`
tiling `Fin 2 → ℤ` by the double Lee sphere `doubleLeeSphere 0 (1, 0) 1` of size `8`. -/
theorem exists_addSubgroup_isDiameterPerfectLeeCode_fin_two_four :
    ∃ L : AddSubgroup (Fin 2 → ℤ), IsDiameterPerfectLeeCode (L : Set (Fin 2 → ℤ)) 4 := by
  let φ : (Fin 2 → ℤ) →+ ZMod 8 :=
    { toFun := fun x ↦ (x 0 : ZMod 8) + 3 * (x 1 : ZMod 8)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Pi.add_apply, Int.cast_add]; ring }
  let e₀ : Fin 2 → ℤ := Pi.single 0 1
  let V : Finset (Fin 2 → ℤ) := doubleLeeSphere 0 e₀ 1
  have hinj : ∀ u ∈ V, ∀ v ∈ V,
      (u 0 : ZMod 8) + 3 * (u 1 : ZMod 8) = (v 0 : ZMod 8) + 3 * (v 1 : ZMod 8) → u = v := by
    decide
  have hinj' : Set.InjOn φ V := fun u hu v hv h ↦ hinj u (mem_coe.mp hu) v (mem_coe.mp hv) h
  have hcard : #(V.image φ) = Fintype.card (ZMod 8) := by
    rw [Finset.card_image_of_injOn hinj']
    have hV : #V = 8 := by decide
    rw [hV]; decide
  have himg : V.image φ = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hbij : Set.BijOn φ V Set.univ :=
    ⟨Set.mapsTo_univ _ _, hinj', fun g _ ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ g)
      exact ⟨v, hv, rfl⟩⟩
  have htiling : IsZznTiling V (φ.ker : Set (Fin 2 → ℤ)) := by
    rw [isZznTiling_iff_existsUnique_translate]
    intro x
    obtain ⟨v, hv, hv_eq⟩ := hbij.2.2 (Set.mem_univ (φ x))
    have hc_mem : x - v ∈ φ.ker := by simp [AddMonoidHom.mem_ker, map_sub, hv_eq]
    refine ⟨x - v, ⟨hc_mem, (sub_sub_cancel x v).symm ▸ hv⟩, fun c' ⟨hc', hxc'⟩ ↦ ?_⟩
    have hφ_eq : φ (x - c') = φ v := by
      rw [map_sub, AddMonoidHom.mem_ker.mp hc', sub_zero, hv_eq]
    have hv' := hinj' (mem_coe.mpr hxc') hv hφ_eq
    rw [← sub_sub_cancel x c', hv']
  have hdiam : IsLeeDiamCode (φ.ker : Set (Fin 2 → ℤ)) 4 := by
    rw [isLeeDiamCode_coe_addSubgroup_iff]
    intro c hc hne
    by_contra hlt; push Not at hlt
    have hmem : c ∈ leeSphere (0 : Fin 2 → ℤ) 3 := mem_leeSphere.mpr (by simpa using by omega)
    have hbad : ∀ z ∈ leeSphere (0 : Fin 2 → ℤ) 3, z ≠ 0 →
        (z 0 : ZMod 8) + 3 * (z 1 : ZMod 8) ≠ 0 := by decide
    exact hbad c hmem hne (AddMonoidHom.mem_ker.mp hc)
  have hdisj_part := isZznTiling_iff_pairwiseDisjoint_and_cover.mp htiling
  refine ⟨φ.ker, hdiam, φ.ker, fun c ↦ V.image (· + c.1), fun c ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · have hV_anti : IsLeeAnticode V 3 := isLeeAnticode_doubleLeeSphere (by decide) 1
    exact hV_anti.image_add_right c.1
  · rw [Finset.card_image_of_injective _ (add_left_injective c.1)]
    have hV : #V = 8 := by decide
    have hmax : maxLeeAnticodeCard 2 3 = 8 := by
      rw [show (3 : ℕ) = 2 * 1 + 1 by rfl,
        maxLeeAnticodeCard_odd_eq_doubleLeeSphereVolume (by omega) 1]
      decide
    rw [hV, hmax]
  · intro x
    obtain ⟨c, ⟨hc, hxc⟩, huniq⟩ :=
      (isZznTiling_iff_existsUnique_translate.mp htiling) x
    refine ⟨⟨c, hc⟩, Finset.mem_image.mpr ⟨x - c, hxc, sub_add_cancel x c⟩, fun c' hc' ↦ ?_⟩
    obtain ⟨v, hv, hvc⟩ := Finset.mem_image.mp hc'
    have hsub : x - c'.1 = v := by rw [← hvc, add_sub_cancel_right]
    exact Subtype.ext (huniq c'.1 ⟨c'.2, hsub ▸ hv⟩)
  · rw [isSetTransversal_iff_of_pairwiseDisjoint]
    · intro c
      have h0V : (0 : Fin 2 → ℤ) ∈ V := by decide
      refine ⟨c.1, ⟨c.2, Finset.mem_image.mpr ⟨0, h0V, zero_add c.1⟩⟩,
        fun c' ⟨hc', hc'mem⟩ ↦ ?_⟩
      by_contra hne
      have hdisj := hdisj_part.1 hc' c.2 hne
      have hc'mem2 : c' ∈ V.image (· + c') := Finset.mem_image.mpr ⟨0, h0V, zero_add c'⟩
      exact Finset.disjoint_left.mp hdisj hc'mem2 hc'mem
    · intro c₁ c₂ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact Finset.disjoint_left.mp (hdisj_part.1 c₁.2 c₂.2 (fun heq ↦ hne (Subtype.ext heq)))
        (mem_coe.mp hx1) (mem_coe.mp hx2)

end DiameterPerfect

end PaperLib.InformationTheory
