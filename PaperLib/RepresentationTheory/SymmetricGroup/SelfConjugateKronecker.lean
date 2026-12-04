module

public import PaperLib.RepresentationTheory.SymmetricGroup.AlternatingCharBranching
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
public import PaperLib.RepresentationTheory.SymmetricGroup.KroneckerMonotonicity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.RepresentationTheory.Symmetric.Alternating
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Frobenius's Character Difference, Self-Conjugate Kronecker Positivity, and Open Conjectures

This module proves Frobenius's alternating-group character difference theorem
(`SymmetricGroup.altCharDiff_eq_zero_of_ne_principalHooks`,
`SymmetricGroup.norm_sq_altCharDiff_of_principalHooks`,
`SymmetricGroup.altCharDiff_sq_of_principalHooks`), the Bessenrodt–Behns oddness and positivity
theorem for self-conjugate Kronecker coefficients
(`SymmetricGroup.odd_spechtKroneckerCoeff_self_of_conjugate_eq`,
`SymmetricGroup.one_le_spechtKroneckerCoeff_self_of_conjugate_eq`,
`SymmetricGroup.one_le_diagramKroneckerCoeff_self_of_transpose_eq`), the staircase Young diagram
`YoungDiagram.staircaseDiag` and partition `Nat.Partition.staircase`, and canonical open
conjectures on symmetric and Durfee-bounded Kronecker coefficients.

## Main declarations

* `SymmetricGroup.altCharDiff_eq_zero_of_ne_principalHooks`,
  `SymmetricGroup.norm_sq_altCharDiff_of_principalHooks`,
  `SymmetricGroup.altCharDiff_sq_of_principalHooks`:
  Frobenius's support-isolation and value-square theorem for `altCharDiff`.
* `SymmetricGroup.spechtKroneckerCoeff_self_eq_one_add_two_mul`,
  `SymmetricGroup.odd_spechtKroneckerCoeff_self_of_conjugate_eq`,
  `SymmetricGroup.one_le_spechtKroneckerCoeff_self_of_conjugate_eq`,
  `SymmetricGroup.odd_diagramKroneckerCoeff_self_of_transpose_eq`,
  `SymmetricGroup.one_le_diagramKroneckerCoeff_self_of_transpose_eq`: the Bessenrodt–Behns oddness
  and positivity theorem for self-conjugate partitions and Young diagrams.
* `SymmetricGroup.spechtKroneckerCoeff_twoTwo_self_odd`,
  `SymmetricGroup.one_le_spechtKroneckerCoeff_twoTwo_self`: concrete witnesses on `(2, 2) ⊢ 4`.
* `YoungDiagram.staircaseDiag`, `Nat.Partition.staircase`, `Nat.Partition.conjugate_staircase`,
  `SymmetricGroup.one_le_spechtKroneckerCoeff_staircase_self`: staircase shapes and self-Kronecker
  positivity.
* `SymmetricGroup.BriandRattanRosasHookConjecture`,
  `SymmetricGroup.FullySymmetricKroneckerConjecture`,
  `SymmetricGroup.DurfeeKroneckerLowerConjecture`,
  `SymmetricGroup.StaircaseKroneckerConjecture`,
  `SymmetricGroup.SquareKroneckerConjecture`: open conjectures on Kronecker coefficients.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module
open scoped BigOperators

namespace SymmetricGroup

open TauCeti
open YoungDiagram (ofPartition)

/-! ### Part 6: Frobenius's alternating-group character difference theorem -/

/-- Conjugacy-class form of the $L^2$ norm identity:
$\sum_{\rho \vdash n} \frac{n!}{z_\rho} \|d_\lambda(\rho)\|^2 = n!$. -/
private theorem sum_norm_sq_altCharDiff_over_partitions {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) (rep : n.Partition → Equiv.Perm (Fin n))
    (hrep : ∀ ρ, (rep ρ).partition =
      Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n).symm) ρ) :
    ∑ ρ : n.Partition, (‖altCharDiff hn lam hlam (rep ρ)‖ ^ 2) / (zPart ρ : ℝ) = 1 := by
  classical
  have hnorm := sum_norm_sq_altCharDiff hn lam hlam
  -- Partition `Equiv.Perm (Fin n)` by cycle type `ρ : n.Partition`.
  have hpart_fib : ∑ g : Equiv.Perm (Fin n), ‖altCharDiff hn lam hlam g‖ ^ 2 =
      ∑ ρ : n.Partition,
        ((Finset.univ.filter fun g : Equiv.Perm (Fin n) ↦
            ConjClasses.mk g = partitionEquivConjClasses n ρ).card : ℝ) *
          ‖altCharDiff hn lam hlam (rep ρ)‖ ^ 2 := by
    have hbij := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset n.Partition))
      (g := fun g : Equiv.Perm (Fin n) ↦ (partitionEquivConjClasses n).symm (ConjClasses.mk g))
      (fun _ _ ↦ Finset.mem_univ _) (fun g ↦ ‖altCharDiff hn lam hlam g‖ ^ 2)
    rw [← hbij]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hfilt : (Finset.univ.filter fun g : Equiv.Perm (Fin n) ↦
          (partitionEquivConjClasses n).symm (ConjClasses.mk g) = ρ) =
        Finset.univ.filter fun g : Equiv.Perm (Fin n) ↦
          ConjClasses.mk g = partitionEquivConjClasses n ρ := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_eq]
    rw [hfilt]
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦
        ConjClasses.mk g = partitionEquivConjClasses n ρ),
        ‖altCharDiff hn lam hlam g‖ ^ 2 = ‖altCharDiff hn lam hlam (rep ρ)‖ ^ 2 := by
      intro g hg
      have hmk : ConjClasses.mk g = partitionEquivConjClasses n ρ := (Finset.mem_filter.mp hg).2
      have hrep_mk : ConjClasses.mk (rep ρ) = partitionEquivConjClasses n ρ := by
        apply (partitionEquivConjClasses n).symm.injective
        rw [Equiv.symm_apply_apply]
        have h1 : permConjClassPartition (ConjClasses.mk (rep ρ)) = (rep ρ).partition :=
          permConjClassPartition_mk (rep ρ)
        have h2 := permConjClassPartition_partitionEquivConjClasses n
          ((partitionEquivConjClasses n).symm (ConjClasses.mk (rep ρ)))
        rw [Equiv.apply_symm_apply, h1, hrep ρ] at h2
        exact (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n).symm)).injective h2.symm
      have hconj : IsConj g (rep ρ) := ConjClasses.mk_eq_mk_iff_isConj.mp (hmk.trans hrep_mk.symm)
      rw [norm_altCharDiff_eq_of_isConj hn lam hlam hconj]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hpart_fib] at hnorm
  have hcard_eq (ρ : n.Partition) :
      ((Finset.univ.filter fun g : Equiv.Perm (Fin n) ↦
          ConjClasses.mk g = partitionEquivConjClasses n ρ).card : ℝ) * (zPart ρ : ℝ) =
        (n.factorial : ℝ) := by
    have hset : (Finset.univ.filter fun g : Equiv.Perm (Fin n) ↦
        ConjClasses.mk g = partitionEquivConjClasses n ρ).card =
        Nat.card (partitionEquivConjClasses n ρ).carrier := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij (fun g hg ↦ ⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr
          (Finset.mem_filter.mp hg).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨g, hg⟩ _ ↦ ⟨g, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ConjClasses.mem_carrier_iff_mk_eq.mp hg⟩, rfl⟩)
    rw [hset]
    exact_mod_cast card_carrier_partitionEquivConjClasses_mul_zPart ρ
  have hz_pos (ρ : n.Partition) : (0 : ℝ) < (zPart ρ : ℝ) := by
    exact_mod_cast (by
      have h := card_carrier_partitionEquivConjClasses_mul_zPart ρ
      have hfac : 0 < n.factorial := Nat.factorial_pos n
      by_contra h0; have hz : zPart ρ = 0 := by omega
      rw [hz, mul_zero] at h; omega : 0 < zPart ρ)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hmul : (n.factorial : ℝ) *
      ∑ ρ : n.Partition, (‖altCharDiff hn lam hlam (rep ρ)‖ ^ 2) / (zPart ρ : ℝ) =
      (n.factorial : ℝ) := by
    rw [Finset.mul_sum]; refine Eq.trans (Finset.sum_congr rfl fun ρ _ ↦ ?_) hnorm
    have hc := hcard_eq ρ; have hz : (zPart ρ : ℝ) ≠ 0 := (hz_pos ρ).ne'
    rw [← hc]; field_simp [hz]
  exact mul_left_cancel₀ hfac_pos.ne' (by simpa using hmul)

/-- **Frobenius's alternating-group character difference theorem (combined form)**: for every
`n ≥ 2` and every self-conjugate partition `lam : n.Partition`, `altCharDiff hn lam hlam g` is
supported solely on the conjugacy class of `lam.principalHooks hlam`, where its squared norm
equals `zPart (lam.principalHooks hlam)`. -/
private theorem frobenius_altCharDiff_master :
    ∀ (n : ℕ) (hn : 2 ≤ n) (lam : n.Partition) (hlam : lam.conjugate = lam)
      (g : Equiv.Perm (Fin n)),
      let h_lam := lam.principalHooks hlam
      (g.partition.parts ≠ h_lam.parts → altCharDiff hn lam hlam g = 0) ∧
      (g.partition.parts = h_lam.parts →
        ‖altCharDiff hn lam hlam g‖ ^ 2 = (zPart h_lam : ℝ)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn lam hlam
    have hex_rep : ∀ ρ : n.Partition, ∃ σ : Equiv.Perm (Fin n),
        σ.partition = Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n).symm) ρ :=
      fun ρ ↦ exists_perm_partition_eq _
    let rep (ρ : n.Partition) : Equiv.Perm (Fin n) := (hex_rep ρ).choose
    have hrep (ρ : n.Partition) :
        (rep ρ).partition = Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n).symm) ρ :=
      (hex_rep ρ).choose_spec
    have hrep_parts (ρ : n.Partition) : (rep ρ).partition.parts = ρ.parts := by
      rw [hrep ρ, parts_equivCast (Fintype.card_fin n).symm ρ]
    have hfrom_lower : (zPart (lam.principalHooks hlam) : ℝ) ≤
        ‖altCharDiff hn lam hlam (rep (lam.principalHooks hlam))‖ ^ 2 →
        ∀ g : Equiv.Perm (Fin n),
          (g.partition.parts ≠ (lam.principalHooks hlam).parts →
            altCharDiff hn lam hlam g = 0) ∧
          (g.partition.parts = (lam.principalHooks hlam).parts →
            ‖altCharDiff hn lam hlam g‖ ^ 2 = (zPart (lam.principalHooks hlam) : ℝ)) := by
      intro hlow
      set h_lam := lam.principalHooks hlam
      have hsum1 := sum_norm_sq_altCharDiff_over_partitions hn lam hlam rep hrep
      have hz_pos (ρ : n.Partition) : (0 : ℝ) < (zPart ρ : ℝ) := by
        exact_mod_cast (by
          have h := card_carrier_partitionEquivConjClasses_mul_zPart ρ
          have hfac : 0 < n.factorial := Nat.factorial_pos n
          by_contra h0; have hz : zPart ρ = 0 := by omega
          rw [hz, mul_zero] at h; omega : 0 < zPart ρ)
      have hterm_ge : 1 ≤ ‖altCharDiff hn lam hlam (rep h_lam)‖ ^ 2 / (zPart h_lam : ℝ) :=
        (one_le_div (hz_pos h_lam)).mpr hlow
      have hnonneg (ρ : n.Partition) :
          0 ≤ ‖altCharDiff hn lam hlam (rep ρ)‖ ^ 2 / (zPart ρ : ℝ) :=
        div_nonneg (sq_nonneg _) (hz_pos ρ).le
      have hsplit : ‖altCharDiff hn lam hlam (rep h_lam)‖ ^ 2 / (zPart h_lam : ℝ) +
          ∑ ρ ∈ Finset.univ.erase h_lam,
            ‖altCharDiff hn lam hlam (rep ρ)‖ ^ 2 / (zPart ρ : ℝ) = 1 :=
        (Finset.add_sum_erase Finset.univ
          (fun ρ ↦ ‖altCharDiff hn lam hlam (rep ρ)‖ ^ 2 / (zPart ρ : ℝ))
          (Finset.mem_univ h_lam)).trans hsum1
      have hrest_nonneg : 0 ≤ ∑ ρ ∈ Finset.univ.erase h_lam,
          ‖altCharDiff hn lam hlam (rep ρ)‖ ^ 2 / (zPart ρ : ℝ) :=
        Finset.sum_nonneg fun ρ _ ↦ hnonneg ρ
      have hrest_zero : ∑ ρ ∈ Finset.univ.erase h_lam,
          ‖altCharDiff hn lam hlam (rep ρ)‖ ^ 2 / (zPart ρ : ℝ) = 0 := by linarith
      have htop_eq : ‖altCharDiff hn lam hlam (rep h_lam)‖ ^ 2 = (zPart h_lam : ℝ) := by
        have h1 : ‖altCharDiff hn lam hlam (rep h_lam)‖ ^ 2 / (zPart h_lam : ℝ) = 1 := by linarith
        exact (div_eq_one_iff_eq (hz_pos h_lam).ne').mp h1
      have hother_zero (ρ : n.Partition) (hρ : ρ ≠ h_lam) :
          ‖altCharDiff hn lam hlam (rep ρ)‖ = 0 := by
        have ht0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ hnonneg r)).mp hrest_zero ρ
          (Finset.mem_erase.mpr ⟨hρ, Finset.mem_univ _⟩)
        have hsq0 : ‖altCharDiff hn lam hlam (rep ρ)‖ ^ 2 = 0 :=
          (div_eq_zero_iff.mp ht0).resolve_right (hz_pos ρ).ne'
        exact sq_eq_zero_iff.mp hsq0
      intro g
      let ρg : n.Partition := Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n)) g.partition
      have hρg_parts : ρg.parts = g.partition.parts :=
        parts_equivCast (Fintype.card_fin n) g.partition
      have hconj_g : IsConj g (rep ρg) :=
        Equiv.Perm.partition_eq_of_isConj.mpr (Nat.Partition.ext (by rw [hrep_parts, hρg_parts]))
      have hnorm_g := norm_altCharDiff_eq_of_isConj hn lam hlam hconj_g
      constructor
      · intro hne
        have hρ_ne : ρg ≠ h_lam := fun h ↦ hne (by rw [← hρg_parts, h])
        exact norm_eq_zero.mp (hnorm_g.trans (hother_zero ρg hρ_ne))
      · intro heq
        have hρ_eq : ρg = h_lam := Nat.Partition.ext (hρg_parts.trans heq)
        rw [hnorm_g, hρ_eq, htop_eq]
    have hd_ge1 : 1 ≤ lam.durfee := by
      by_contra h0; have hz : lam.durfee = 0 := by omega
      rw [Nat.Partition.durfee_eq_zero_iff] at hz; omega
    rcases eq_or_lt_of_le hd_ge1 with hd1 | hd2
    · -- Case 1: `lam.durfee = 1`, so `lam.principalHooks hlam = indiscrete n` (`n` odd, `n ≥ 3`).
      have hcard_h : (lam.principalHooks hlam).parts.card = 1 := by
        rw [Nat.Partition.card_parts_principalHooks, ← hd1]
      obtain ⟨a, ha_eq⟩ := Multiset.card_eq_one.mp hcard_h
      have ha_sum := (lam.principalHooks hlam).parts_sum
      rw [ha_eq, Multiset.sum_singleton] at ha_sum
      have hh_eq : lam.principalHooks hlam = Nat.Partition.indiscrete n :=
        Nat.Partition.ext (by rw [ha_eq, ha_sum, Nat.Partition.indiscrete_parts (by omega)])
      have hodd_n : Odd n := by
        have h := (Nat.Partition.isOddDistinct_iff.mp
          (Nat.Partition.isOddDistinct_principalHooks lam hlam)).1 n
        rw [hh_eq, Nat.Partition.indiscrete_parts (by omega)] at h
        exact h (Multiset.mem_singleton_self n)
      -- We show `d_lam` vanishes on EVERY odd-distinct partition `ρ ≠ indiscrete n`!
      -- Any `ρ ≠ indiscrete n` has ≥ 2 parts, so we split `ρ = (a_max) + ρ_rest` with `a_max ≥ 3`
      -- and `b = n - a_max ≥ 1`:
      -- Wait: what if `b = 1` (e.g., `ρ = (n-1, 1)` where `n-1` is even)? Not odd-distinct!
      -- Since `n` is odd and every part of `ρ` is odd, `ρ` has at least 3 parts,
      -- so taking `a = max part ≥ 5` gives `b = n - a ≥ 1 + 3 = 4 ≥ 2`!
      have hvanish_other : ∀ ρ : n.Partition, ρ ≠ lam.principalHooks hlam →
          altCharDiff hn lam hlam (rep ρ) = 0 := by
        intro ρ hρ_ne
        by_cases hodd : ρ.IsOddDistinct
        · -- `ρ` is odd-distinct and `ρ ≠ indiscrete n`, so `ρ.parts.card ≥ 2` (in fact ≥ 3 since
          -- `n` is odd and sum of two odd numbers is even!).
          have hcard_ge2 : 2 ≤ ρ.parts.card := by
            by_contra hlt
            rcases Nat.eq_zero_or_pos ρ.parts.card with h0 | hpos
            · have hs := ρ.parts_sum; rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs
              omega
            · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp (by omega : ρ.parts.card = 1)
              have hs := ρ.parts_sum; rw [hx, Multiset.sum_singleton] at hs
              exact hρ_ne (Nat.Partition.ext (by
                rw [hx, hs, hh_eq, Nat.Partition.indiscrete_parts (by omega)]))
          -- Pick a part `k ≥ 2` of `ρ` such that `n - k ≥ 2`! Since `ρ` is odd-distinct and has
          -- `≥ 2` parts, the maximum part `k` satisfies `k ≥ 3` (cannot be 1 since `Nodup`), and
          -- what if `n - k = 1`? Then `n = k + 1` is even, contradicting `Odd n`!
          have hne_one : ∃ k ∈ ρ.parts, 2 ≤ k := by
            by_contra hall; push Not at hall
            have h1 : ∀ k ∈ ρ.parts, k = 1 := fun k hk ↦ by
              have hp := ρ.parts_pos hk; have := hall k hk; omega
            have hnodup := (Nat.Partition.isOddDistinct_iff.mp hodd).2
            obtain ⟨x, hx, y, hy, hxy⟩ := by
              have hcard_pos : 1 < ρ.parts.toFinset.card := by
                rw [Multiset.toFinset_card_of_nodup hnodup]; omega
              exact Finset.one_lt_card.mp hcard_pos
            exact hxy ((h1 x (Multiset.mem_toFinset.mp hx)).trans
              (h1 y (Multiset.mem_toFinset.mp hy)).symm)
          obtain ⟨k, hk_mem, hk_ge2⟩ := hne_one
          have hk_odd : Odd k := (Nat.Partition.isOddDistinct_iff.mp hodd).1 k hk_mem
          have hk_le : k ≤ n := by
            have := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) k hk_mem
            rwa [ρ.parts_sum] at this
          have hrest_ge2 : 2 ≤ n - k := by
            have hne0 : n - k ≠ 0 := by
              intro h0
              have hrest_empty : ρ.parts.erase k = 0 := by
                have hcons := Multiset.cons_erase hk_mem
                have hs := congrArg Multiset.sum hcons
                rw [Multiset.sum_cons, ρ.parts_sum] at hs
                exact Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
                  have hxp := ρ.parts_pos (Multiset.mem_of_mem_erase hx)
                  have hle := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx; omega
              have hcard1 : ρ.parts.card = 1 := by
                rw [← Multiset.cons_erase hk_mem, hrest_empty]; simp
              omega
            have hne1 : n - k ≠ 1 := by
              obtain ⟨r, rfl⟩ := hk_odd; obtain ⟨t, ht⟩ := hodd_n; omega
            omega
          let rest := ρ.parts.erase k
          have hcons : k ::ₘ rest = ρ.parts := Multiset.cons_erase hk_mem
          have hrest_sum : rest.sum = n - k := by
            have hs := congrArg Multiset.sum hcons
            rw [Multiset.sum_cons, ρ.parts_sum] at hs; omega
          obtain ⟨τ_rest, hτ_rest⟩ := exists_perm_of_parts rest
            (fun x hx ↦ ρ.parts_pos (Multiset.mem_of_mem_erase hx)) hrest_sum
          have hkn : k + (n - k) = n := Nat.add_sub_of_le hk_le
          let σ_k : Equiv.Perm (Fin k) := finRotate k
          have hσ_k_even : σ_k ∈ alternatingGroup (Fin k) := by
            rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]
            obtain ⟨r, rfl⟩ := hk_odd
            have : Even (2 * r + 1 - 1) := ⟨r, by omega⟩
            exact this.neg_one_pow
          have hτ_rest_even : τ_rest ∈ alternatingGroup (Fin (n - k)) := by
            rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_parts_partition]
            have hrest_odd : ∀ x ∈ τ_rest.partition.parts, Odd x := fun x hx ↦
              (Nat.Partition.isOddDistinct_iff.mp hodd).1 x
                (Multiset.mem_of_mem_erase (hτ_rest ▸ hx))
            have hpar : Even (Fintype.card (Fin (n - k)) + τ_rest.partition.parts.card) := by
              have hall : ∀ s : Multiset ℕ, (∀ x ∈ s, Odd x) → Even (s.sum + s.card) := fun s ↦ by
                induction s using Multiset.induction_on with
                | empty => intro _; exact Even.zero
                | @cons a s ihs =>
                  intro hs; obtain ⟨r, rfl⟩ := hs a (Multiset.mem_cons_self _ _)
                  obtain ⟨t, ht⟩ := ihs fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
                  rw [Multiset.sum_cons, Multiset.card_cons]; exact ⟨r + 1 + t, by omega⟩
              have hev := hall _ hrest_odd
              rwa [τ_rest.partition.parts_sum] at hev
            exact hpar.neg_one_pow
          let lam' : (k + (n - k)).Partition := Equiv.cast (congrArg Nat.Partition hkn.symm) lam
          have hlam'_conj : lam'.conjugate = lam' := by
            have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
                (Equiv.cast (congrArg Nat.Partition h) p).conjugate =
                  Equiv.cast (congrArg Nat.Partition h) p.conjugate := by rintro _ _ rfl _; rfl
            rw [this hkn.symm lam, hlam]
          have hlam'_dur : lam'.durfee = 1 := by
            have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
                (Equiv.cast (congrArg Nat.Partition h) p).durfee = p.durfee := by
              rintro _ _ rfl _; rfl
            rw [this hkn.symm lam, ← hd1]
          have heven_rest : Even (n - k) := by
            obtain ⟨r, rfl⟩ := hk_odd; obtain ⟨t, ht⟩ := hodd_n; exact ⟨t - r, by omega⟩
          obtain ⟨ε, hε_le, -, hexp⟩ :=
            exists_altCharDiff_finSumPerm_expansion hk_ge2 hrest_ge2 lam' hlam'_conj
          have hzero_blk : altCharDiff (by omega : 2 ≤ k + (n - k)) lam' hlam'_conj
              (Equiv.Perm.finSumPerm σ_k τ_rest) = 0 := by
            rw [hexp σ_k hσ_k_even τ_rest hτ_rest_even]
            refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
            split_ifs with hα hβ
            · have h2 : 2 ≤ β.durfee :=
                Nat.Partition.two_le_durfee_of_conjugate_eq_of_even hβ heven_rest (by omega)
              have hlr0 : littlewoodRichardsonCoeff α β lam' = 0 := by
                by_contra hpos
                have hdur := (durfee_le_of_lrCoeff_pos (Nat.pos_of_ne_zero hpos)).2; omega
              have hε0 : ε α β = 0 := by
                have := hε_le α β; rw [hlr0, Nat.cast_zero] at this
                exact_mod_cast (abs_nonpos_iff.mp this : ((ε α β : ℤ) : ℝ) = 0)
              rw [hε0]; simp
            · rfl
            · rfl
          have htrans : ∀ {x y : ℕ} (h : x = y) (hx : 2 ≤ x) (hy : 2 ≤ y) (p : x.Partition)
              (hp : p.conjugate = p) (σ : Equiv.Perm (Fin x)),
              altCharDiff hx p hp σ = 0 →
              altCharDiff hy (Equiv.cast (congrArg Nat.Partition h) p)
                (by subst h; exact hp) ((finCongr h).permCongr σ) = 0 := by
            rintro _ _ rfl hx _ p hp σ h0
            have h1 : (finCongr rfl).permCongr σ = σ := by ext i; simp
            rw [h1]; exact h0
          have hblk_zero : altCharDiff hn lam hlam (blockPerm hkn σ_k τ_rest) = 0 := by
            have h := htrans hkn (by omega) hn lam' hlam'_conj (Equiv.Perm.finSumPerm σ_k τ_rest)
              hzero_blk
            have hcast_id : Equiv.cast (congrArg Nat.Partition hkn) lam' = lam := by simp [lam']
            have hblk_eq : (finCongr hkn).permCongr (Equiv.Perm.finSumPerm σ_k τ_rest) =
                blockPerm hkn σ_k τ_rest := (blockPerm_def hkn σ_k τ_rest).symm
            rw [hblk_eq] at h
            have hcast_d : ∀ (p q : n.Partition) (hp : p.conjugate = p) (hq : q.conjugate = q),
                p = q → altCharDiff hn p hp (blockPerm hkn σ_k τ_rest) =
                  altCharDiff hn q hq (blockPerm hkn σ_k τ_rest) := by rintro p _ hp _ rfl; rfl
            rw [← hcast_d _ lam _ hlam hcast_id]; exact h
          have hconj_rep : IsConj (rep ρ) (blockPerm hkn σ_k τ_rest) :=
            Equiv.Perm.partition_eq_of_isConj.mpr (Nat.Partition.ext (by
              rw [hrep_parts, parts_partition_blockPerm, parts_partition_finRotate (by omega),
                hτ_rest, Multiset.singleton_add, hcons]))
          exact norm_eq_zero.mp ((norm_altCharDiff_eq_of_isConj hn lam hlam hconj_rep).trans
            (by rw [hblk_zero, norm_zero]))
        · exact altCharDiff_eq_zero_of_not_isOddDistinct hn lam hlam (by
            rwa [Nat.Partition.isOddDistinct_iff, hrep_parts, ← Nat.Partition.isOddDistinct_iff])
      have hsum1 := sum_norm_sq_altCharDiff_over_partitions hn lam hlam rep hrep
      rw [Finset.sum_eq_single (lam.principalHooks hlam) (fun ρ _ hne ↦ by
        rw [hvanish_other ρ hne, norm_zero]; simp) (fun h ↦ absurd (Finset.mem_univ _) h)] at hsum1
      have hz_pos : (0 : ℝ) < (zPart (lam.principalHooks hlam) : ℝ) := by
        exact_mod_cast (by
          have h := card_carrier_partitionEquivConjClasses_mul_zPart (lam.principalHooks hlam)
          have hfac : 0 < n.factorial := Nat.factorial_pos n
          by_contra h0; have hz : zPart (lam.principalHooks hlam) = 0 := by omega
          rw [hz, mul_zero] at h; omega : 0 < zPart (lam.principalHooks hlam))
      have heq_norm : ‖altCharDiff hn lam hlam (rep (lam.principalHooks hlam))‖ ^ 2 =
          (zPart (lam.principalHooks hlam) : ℝ) := (div_eq_one_iff_eq hz_pos.ne').mp hsum1
      exact hfrom_lower heq_norm.ge
    · -- Case 2: `2 ≤ lam.durfee`. Peel off top principal hook `h0 = 2 * lam_0 - 1 ≥ 3`.
      set h0 := 2 * (YoungDiagram.ofPartition lam).rowLen 0 - 1
      have ht : (YoungDiagram.ofPartition lam).transpose = YoungDiagram.ofPartition lam := by
        rw [← YoungDiagram.ofPartition_conjugate, hlam]
      have hne : YoungDiagram.ofPartition lam ≠ ⊥ := fun h ↦ by
        have hc := YoungDiagram.card_ofPartition lam; rw [h] at hc
        simp only [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty] at hc; omega
      have hr0_ge2 : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 0 := by
        have hd_of : 1 < (YoungDiagram.ofPartition lam).durfee := by
          rw [Nat.Partition.durfee_ofPartition]; omega
        have h11 : (1, 1) ∈ YoungDiagram.ofPartition lam := YoungDiagram.lt_durfee_iff.mp hd_of
        have h01 : (0, 1) ∈ YoungDiagram.ofPartition lam :=
          (YoungDiagram.ofPartition lam).up_left_mem (Nat.zero_le 1) le_rfl h11
        exact YoungDiagram.mem_iff_lt_rowLen.mp h01
      have hh0_ge3 : 3 ≤ h0 := by omega
      have hcard_in := Nat.Partition.card_innerDiagram_add_hook ht hne
      rw [YoungDiagram.card_ofPartition] at hcard_in
      let inner := Nat.Partition.innerPartition lam hlam (by omega)
      have hinner_conj := Nat.Partition.conjugate_innerPartition lam hlam (by omega)
      have hof_in : YoungDiagram.ofPartition inner =
          Nat.Partition.innerDiagram (YoungDiagram.ofPartition lam) :=
        Nat.Partition.ofPartition_innerPartition lam hlam (by omega)
      have hd_in : inner.durfee = lam.durfee - 1 := by
        rw [Nat.Partition.durfee_def, hof_in, Nat.Partition.durfee_innerDiagram,
          Nat.Partition.durfee_ofPartition]
      have hb_ge1 : 1 ≤ n - h0 := by
        have h1 : 1 ≤ inner.durfee := by omega
        have h2 := inner.durfee_sq_le; nlinarith
      rcases eq_or_lt_of_le hb_ge1 with hb1 | hb2
      · -- Subcase 2a: `n - h0 = 1`, so `h0 = n - 1 ≥ 3`, `inner = (1) ⊢ 1`, `h_lam = (h0, 1)`.
        have hhn : h0 + 1 = n := by omega
        obtain ⟨m, hm⟩ : ∃ m, 2 * m + 1 = h0 := ⟨(ofPartition lam).rowLen 0 - 1, by omega⟩
        let lam' : (h0 + 1).Partition := Equiv.cast (congrArg Nat.Partition hhn.symm) lam
        have hlam'_conj : lam'.conjugate = lam' := by
          have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
              (Equiv.cast (congrArg Nat.Partition h) p).conjugate =
                Equiv.cast (congrArg Nat.Partition h) p.conjugate := by rintro _ _ rfl _; rfl
          rw [this hhn.symm lam, hlam]
        obtain ⟨ε1, hε1_one, hexp1⟩ :=
          exists_altCharDiff_finSumPerm_one_expansion (by omega : 2 ≤ h0) lam' hlam'_conj
        let sh : h0.Partition := Equiv.cast (congrArg Nat.Partition hm) (Nat.Partition.symHook m)
        have hsh_conj : sh.conjugate = sh := by
          have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
              (Equiv.cast (congrArg Nat.Partition h) p).conjugate =
                Equiv.cast (congrArg Nat.Partition h) p.conjugate := by rintro _ _ rfl _; rfl
          rw [this hm _, Nat.Partition.conjugate_symHook]
        have hlr_sh1 : littlewoodRichardsonCoeff sh (Nat.Partition.indiscrete 1) lam' = 1 := by
          have hof : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
              ofPartition (Equiv.cast (congrArg Nat.Partition h) p) = ofPartition p := by
            rintro _ _ rfl _; rfl
          have h2m1 : (2 * m + 1) + 1 = n := by omega
          have hlr := (littlewoodRichardsonCoeff_symHook_eq_one_and_zero lam hlam (by omega)
            hm h2m1 (Nat.Partition.indiscrete 1)).1 (by
              have heq : Nat.Partition.indiscrete 1 =
                  Equiv.cast (congrArg Nat.Partition hb1.symm) inner := Subsingleton.elim _ _
              rw [heq, hof hb1.symm inner, hof_in])
          rw [littlewoodRichardsonCoeff_def] at hlr ⊢
          rw [show ofPartition sh = ofPartition (Nat.Partition.symHook m) from hof hm _,
            show ofPartition lam' = ofPartition lam from hof hhn.symm lam]
          rwa [hof h2m1.symm lam] at hlr
        let σ_h0 : Equiv.Perm (Fin h0) := finRotate h0
        have hσ_even : σ_h0 ∈ alternatingGroup (Fin h0) := by
          rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]
          have : Even (h0 - 1) := ⟨m, by omega⟩; exact this.neg_one_pow
        have heval := hexp1 σ_h0 hσ_even
        have hα_zero : ∀ (α : h0.Partition) (hα : α.conjugate = α), α ≠ sh →
            altCharDiff (by omega : 2 ≤ h0) α hα σ_h0 = 0 := by
          intro α hα hne
          refine (ih h0 (by omega) (by omega) α hα σ_h0).1 ?_
          rw [parts_partition_finRotate (by omega)]; intro hparts; apply hne
          have hd1' : α.durfee = 1 := by
            rw [← Nat.Partition.card_parts_principalHooks α hα, ← hparts]; simp
          have hof_sh : ofPartition sh = ofPartition (Nat.Partition.symHook m) := by
            have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
                ofPartition (Equiv.cast (congrArg Nat.Partition h) p) = ofPartition p := by
              rintro _ _ rfl _; rfl
            exact this hm _
          have hcol_α : (ofPartition α).colLen 0 = (ofPartition α).rowLen 0 := by
            rw [← YoungDiagram.rowLen_transpose, ← YoungDiagram.ofPartition_conjugate, hα]
          have hrow1_le : (ofPartition α).rowLen 1 ≤ 1 := by
            by_contra! hgt
            have hlt := YoungDiagram.lt_durfee_iff.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hgt)
            rw [Nat.Partition.durfee_ofPartition, hd1'] at hlt; omega
          have hr0_eq : (ofPartition α).rowLen 0 = m + 1 := by
            have h1 := congrArg Multiset.sum hparts
            rw [Multiset.sum_singleton, Nat.Partition.principalHooks_parts, hd1'] at h1
            have hr : (Finset.range 1).val = {0} := rfl
            rw [hr, Multiset.map_singleton, Multiset.sum_singleton, Nat.sub_zero] at h1; omega
          refine YoungDiagram.ofPartition_injective
            (YoungDiagram.rowLen_injective <| funext fun i ↦ ?_)
          rw [hof_sh, Nat.Partition.rowLen_ofPartition_symHook]
          cases i with
          | zero => simp [hr0_eq]
          | succ k =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            split_ifs with hk
            · have hmem : (k + 1, 0) ∈ ofPartition α :=
                YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
              have hpos := YoungDiagram.mem_iff_lt_rowLen.mp hmem
              have hanti := (ofPartition α).rowLen_anti 1 (k + 1) (by omega); omega
            · exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
        rw [Finset.sum_eq_single sh (fun α _ hne ↦ by
          split_ifs with hα
          · rw [hα_zero α hα hne, mul_zero]
          · rfl) (fun h ↦ absurd (Finset.mem_univ _) h), dite_eq_left hsh_conj] at heval
        have hε1_norm : ‖(ε1 sh : ℂ)‖ ^ 2 = 1 := by
          rw [Complex.norm_intCast, sq_abs]; exact_mod_cast hε1_one sh hsh_conj hlr_sh1
        have hsh_parts : (sh.principalHooks hsh_conj).parts = {h0} := by
          have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition) (hp : p.conjugate = p),
              (Nat.Partition.principalHooks (Equiv.cast (congrArg Nat.Partition h) p)
                (by subst h; exact hp)).parts = (p.principalHooks hp).parts := by
            rintro _ _ rfl _ _; rfl
          rw [this hm _ (Nat.Partition.conjugate_symHook m), Nat.Partition.principalHooks_symHook,
            Nat.Partition.indiscrete_parts (by omega), hm]
        have hnorm_sh : ‖altCharDiff (by omega : 2 ≤ h0) sh hsh_conj σ_h0‖ ^ 2 = (h0 : ℝ) := by
          have h := (ih h0 (by omega) (by omega) sh hsh_conj σ_h0).2
            (by rw [parts_partition_finRotate (by omega), hsh_parts])
          rw [h, zPart_eq_prod_of_isOddDistinct (Nat.Partition.isOddDistinct_principalHooks _ _),
            hsh_parts, Multiset.prod_singleton]
        have h_lam_parts : (lam.principalHooks hlam).parts = h0 ::ₘ {1} := by
          rw [Nat.Partition.principalHooks_cons_innerPartition lam hlam (by omega)]
          congr 1
          have h1d : inner.durfee = 1 := by
            have hle := inner.durfee_sq_le
            have hge1 : 1 ≤ inner.durfee := by omega
            have hle1 : inner.durfee ^ 2 ≤ 1 := by omega
            nlinarith
          have h1p : (inner.principalHooks hinner_conj).parts.card = 1 := by
            rw [Nat.Partition.card_parts_principalHooks, h1d]
          obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1p
          have hs := (inner.principalHooks hinner_conj).parts_sum
          rw [ha, Multiset.sum_singleton] at hs; rw [ha, hs, ← hb1]
        have hz_eq : zPart (lam.principalHooks hlam) = h0 := by
          rw [zPart_eq_prod_of_isOddDistinct (Nat.Partition.isOddDistinct_principalHooks lam hlam),
            h_lam_parts, Multiset.prod_cons, Multiset.prod_singleton, mul_one]
        have hnorm_prod : ‖altCharDiff (by omega : 2 ≤ h0 + 1) lam' hlam'_conj
            (Equiv.Perm.finSumPerm σ_h0 (1 : Equiv.Perm (Fin 1)))‖ ^ 2 =
            (zPart (lam.principalHooks hlam) : ℝ) := by
          rw [heval, norm_mul, mul_pow, hε1_norm, one_mul, hnorm_sh, hz_eq]
        have htrans_norm : ∀ {x y : ℕ} (h : x = y) (hx : 2 ≤ x) (hy : 2 ≤ y) (p : x.Partition)
            (hp : p.conjugate = p) (σ : Equiv.Perm (Fin x)),
            ‖altCharDiff hy (Equiv.cast (congrArg Nat.Partition h) p) (by subst h; exact hp)
              ((finCongr h).permCongr σ)‖ = ‖altCharDiff hx p hp σ‖ := by
          rintro _ _ rfl hx _ p hp σ
          have h1 : (finCongr rfl).permCongr σ = σ := by ext i; simp
          rw [h1]; rfl
        have hnorm_blk : ‖altCharDiff hn lam hlam (blockPerm hhn σ_h0 1)‖ ^ 2 =
            (zPart (lam.principalHooks hlam) : ℝ) := by
          have h := htrans_norm hhn (by omega) hn lam' hlam'_conj (Equiv.Perm.finSumPerm σ_h0 1)
          have hcast_id : Equiv.cast (congrArg Nat.Partition hhn) lam' = lam := by simp [lam']
          have hcast_n : ∀ (p q : n.Partition) (hp : p.conjugate = p) (hq : q.conjugate = q),
              p = q → ‖altCharDiff hn p hp (blockPerm hhn σ_h0 1)‖ =
                ‖altCharDiff hn q hq (blockPerm hhn σ_h0 1)‖ := by rintro p _ hp _ rfl; rfl
          rw [← Equiv.permCongrHom_coe, ← blockPerm_def hhn σ_h0 1] at h
          rw [← hcast_n (Equiv.cast (congrArg Nat.Partition hhn) lam') lam (by
            have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
                (Equiv.cast (congrArg Nat.Partition h) p).conjugate =
                  Equiv.cast (congrArg Nat.Partition h) p.conjugate := by rintro _ _ rfl _; rfl
            rw [this hhn lam', hlam'_conj]) hlam hcast_id, h, hnorm_prod]
        have hconj_h : IsConj (rep (lam.principalHooks hlam)) (blockPerm hhn σ_h0 1) :=
          Equiv.Perm.partition_eq_of_isConj.mpr (Nat.Partition.ext (by
            have h1_parts : (1 : Equiv.Perm (Fin 1)).partition.parts = {1} := by
              have h1eq : (1 : Equiv.Perm (Fin 1)) = finRotate 1 := Subsingleton.elim _ _
              rw [h1eq, parts_partition_finRotate (by decide)]
            rw [hrep_parts, parts_partition_blockPerm, parts_partition_finRotate (by omega),
              h1_parts, Multiset.singleton_add, h_lam_parts]))
        rw [← norm_altCharDiff_eq_of_isConj hn lam hlam hconj_h] at hnorm_blk
        exact hfrom_lower hnorm_blk.ge
      · -- Subcase 2b: `2 ≤ n - h0` (`b ≥ 2` and `a = h0 ≥ 3`).
        have hhn : h0 + (n - h0) = n := by omega
        obtain ⟨m, hm⟩ : ∃ m, 2 * m + 1 = h0 := ⟨(ofPartition lam).rowLen 0 - 1, by omega⟩
        let lam' : (h0 + (n - h0)).Partition := Equiv.cast (congrArg Nat.Partition hhn.symm) lam
        have hlam'_conj : lam'.conjugate = lam' := by
          have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
              (Equiv.cast (congrArg Nat.Partition h) p).conjugate =
                Equiv.cast (congrArg Nat.Partition h) p.conjugate := by rintro _ _ rfl _; rfl
          rw [this hhn.symm lam, hlam]
        obtain ⟨ε, hε_le, hε_one, hexp⟩ :=
          exists_altCharDiff_finSumPerm_expansion (by omega : 2 ≤ h0) hb2 lam' hlam'_conj
        let σ_h0 : Equiv.Perm (Fin h0) := finRotate h0
        have hσ_even : σ_h0 ∈ alternatingGroup (Fin h0) := by
          rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]
          have : Even (h0 - 1) := ⟨m, by omega⟩
          exact this.neg_one_pow
        obtain ⟨τ_in, hτ_in⟩ := exists_perm_partition_eq
          (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin (n - h0)).symm)
            (inner.principalHooks hinner_conj))
        have hτ_parts : τ_in.partition.parts = (inner.principalHooks hinner_conj).parts := by
          rw [hτ_in, parts_equivCast (Fintype.card_fin (n - h0)).symm]
        have hτ_even : τ_in ∈ alternatingGroup (Fin (n - h0)) := by
          rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_parts_partition]
          have hcard_eq : Fintype.card (Fin (n - h0)) + τ_in.partition.parts.card =
              (n - h0) + inner.durfee := by
            have hc1 : Fintype.card (Fin (n - h0)) = n - h0 := Fintype.card_fin _
            have hc2 : τ_in.partition.parts.card = inner.durfee := by
              rw [hτ_parts, Nat.Partition.card_parts_principalHooks]
            exact congrArg₂ (· + ·) hc1 hc2
          have hpar := Nat.Partition.even_sub_durfee_of_conjugate_eq hinner_conj
          have hle : inner.durfee ≤ n - h0 :=
            (Nat.le_self_pow (by decide) _).trans inner.durfee_sq_le
          obtain ⟨t, ht'⟩ := hpar
          have hev : Even (Fintype.card (Fin (n - h0)) + τ_in.partition.parts.card) := by
            rw [hcard_eq]
            refine ⟨t + inner.durfee, ?_⟩
            have ht2 : n - h0 - inner.durfee = t + t := ht'
            omega
          exact hev.neg_one_pow
        have hexp_val := hexp σ_h0 hσ_even τ_in hτ_even
        let sh : h0.Partition := Equiv.cast (congrArg Nat.Partition hm) (Nat.Partition.symHook m)
        have hsh_conj : sh.conjugate = sh := by
          have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
              (Equiv.cast (congrArg Nat.Partition h) p).conjugate =
                Equiv.cast (congrArg Nat.Partition h) p.conjugate := by rintro _ _ rfl _; rfl
          rw [this hm _, Nat.Partition.conjugate_symHook]
        have hα_zero : ∀ (α : h0.Partition) (hα : α.conjugate = α), α ≠ sh →
            altCharDiff (by omega : 2 ≤ h0) α hα σ_h0 = 0 := by
          intro α hα hne
          refine (ih h0 (by omega) (by omega) α hα σ_h0).1 ?_
          rw [parts_partition_finRotate (by omega)]
          intro hparts
          apply hne
          have hd1' : α.durfee = 1 := by
            rw [← Nat.Partition.card_parts_principalHooks α hα, ← hparts]; simp
          have hof_sh : ofPartition sh = ofPartition (Nat.Partition.symHook m) := by
            have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
                ofPartition (Equiv.cast (congrArg Nat.Partition h) p) = ofPartition p := by
              rintro _ _ rfl _; rfl
            exact this hm _
          have hcol_α : (ofPartition α).colLen 0 = (ofPartition α).rowLen 0 := by
            rw [← YoungDiagram.rowLen_transpose, ← YoungDiagram.ofPartition_conjugate, hα]
          have hrow1_le : (ofPartition α).rowLen 1 ≤ 1 := by
            by_contra! hgt
            have hlt := YoungDiagram.lt_durfee_iff.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hgt)
            rw [Nat.Partition.durfee_ofPartition, hd1'] at hlt; omega
          have hr0_eq : (ofPartition α).rowLen 0 = m + 1 := by
            have h1 := congrArg Multiset.sum hparts
            rw [Multiset.sum_singleton, Nat.Partition.principalHooks_parts, hd1'] at h1
            have hr : (Finset.range 1).val = {0} := rfl
            rw [hr, Multiset.map_singleton, Multiset.sum_singleton, Nat.sub_zero] at h1; omega
          refine YoungDiagram.ofPartition_injective
            (YoungDiagram.rowLen_injective <| funext fun i ↦ ?_)
          rw [hof_sh, Nat.Partition.rowLen_ofPartition_symHook]
          cases i with
          | zero => simp [hr0_eq]
          | succ k =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            split_ifs with hk
            · have hmem : (k + 1, 0) ∈ ofPartition α :=
                YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
              have hpos := YoungDiagram.mem_iff_lt_rowLen.mp hmem
              have hanti := (ofPartition α).rowLen_anti 1 (k + 1) (by omega); omega
            · exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
        have hlr_sh : ∀ β : (n - h0).Partition,
            littlewoodRichardsonCoeff sh β lam' = if β = inner then 1 else 0 := by
          intro β
          have h2m_b : (2 * m + 1) + (n - h0) = n := by omega
          have hlr := littlewoodRichardsonCoeff_symHook_eq_one_and_zero lam hlam (by omega)
            hm h2m_b β
          have hcast_lr : littlewoodRichardsonCoeff sh β lam' =
              littlewoodRichardsonCoeff (Nat.Partition.symHook m) β
                (Equiv.cast (congrArg Nat.Partition h2m_b.symm) lam) := by
            rw [littlewoodRichardsonCoeff_def, littlewoodRichardsonCoeff_def]
            have hof : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
                ofPartition (Equiv.cast (congrArg Nat.Partition h) p) = ofPartition p := by
              rintro _ _ rfl _; rfl
            rw [show ofPartition sh = ofPartition (Nat.Partition.symHook m) from hof hm _,
              show ofPartition lam' = ofPartition lam from hof hhn.symm lam, hof h2m_b.symm lam]
          rw [hcast_lr]
          by_cases hβ : β = inner
          · subst hβ; rw [ite_eq_left rfl]; exact hlr.1 hof_in
          · rw [ite_eq_right hβ]
            exact hlr.2 fun heq ↦ hβ (YoungDiagram.ofPartition_injective (heq.trans hof_in.symm))
        rw [Finset.sum_eq_single sh (fun α _ hne ↦ Finset.sum_eq_zero fun β _ ↦ by
          split_ifs with hα hβ
          · rw [hα_zero α hα hne, mul_zero, zero_mul]
          · rfl
          · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)] at hexp_val
        rw [Finset.sum_eq_single inner (fun β _ hne ↦ by
          rw [dite_eq_left hsh_conj]; split_ifs with hβ
          · have h0 := hlr_sh β; rw [ite_eq_right hne] at h0
            have hε0 : ε sh β = 0 := by
              have := hε_le sh β; rw [h0, Nat.cast_zero] at this
              exact_mod_cast (abs_nonpos_iff.mp this : ((ε sh β : ℤ) : ℝ) = 0)
            rw [hε0]; simp
          · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)] at hexp_val
        rw [dite_eq_left hsh_conj, dite_eq_left hinner_conj] at hexp_val
        have hε_sq : (ε sh inner) ^ 2 = 1 :=
          hε_one sh inner hsh_conj hinner_conj (by rw [hlr_sh, ite_eq_left rfl])
        have hε_norm : ‖(ε sh inner : ℂ)‖ ^ 2 = 1 := by
          rw [Complex.norm_intCast, sq_abs]; exact_mod_cast hε_sq
        have hnorm_sh : ‖altCharDiff (by omega : 2 ≤ h0) sh hsh_conj σ_h0‖ ^ 2 = (h0 : ℝ) := by
          have hsh_parts : (sh.principalHooks hsh_conj).parts = {h0} := by
            have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition) (hp : p.conjugate = p),
                (Nat.Partition.principalHooks (Equiv.cast (congrArg Nat.Partition h) p)
                  (by subst h; exact hp)).parts = (p.principalHooks hp).parts := by
              rintro _ _ rfl _ _; rfl
            rw [this hm _ (Nat.Partition.conjugate_symHook m), Nat.Partition.principalHooks_symHook,
              Nat.Partition.indiscrete_parts (by omega), hm]
          have h := (ih h0 (by omega) (by omega) sh hsh_conj σ_h0).2
            (by rw [parts_partition_finRotate (by omega), hsh_parts])
          rw [h, zPart_eq_prod_of_isOddDistinct (Nat.Partition.isOddDistinct_principalHooks _ _),
            hsh_parts, Multiset.prod_singleton]
        have hnorm_in : ‖altCharDiff hb2 inner hinner_conj τ_in‖ ^ 2 =
            (zPart (inner.principalHooks hinner_conj) : ℝ) :=
          (ih (n - h0) (by omega) hb2 inner hinner_conj τ_in).2 hτ_parts
        have hnorm_prod : ‖altCharDiff (by omega : 2 ≤ h0 + (n - h0)) lam' hlam'_conj
            (Equiv.Perm.finSumPerm σ_h0 τ_in)‖ ^ 2 = (zPart (lam.principalHooks hlam) : ℝ) := by
          rw [hexp_val, norm_mul, norm_mul, mul_pow, mul_pow, hε_norm, one_mul, hnorm_sh, hnorm_in,
            zPart_eq_prod_of_isOddDistinct (Nat.Partition.isOddDistinct_principalHooks lam hlam),
            zPart_eq_prod_of_isOddDistinct
              (Nat.Partition.isOddDistinct_principalHooks inner hinner_conj),
            Nat.Partition.principalHooks_cons_innerPartition lam hlam (by omega),
            Multiset.prod_cons, Nat.cast_mul]
        have htrans_norm : ∀ {x y : ℕ} (h : x = y) (hx : 2 ≤ x) (hy : 2 ≤ y) (p : x.Partition)
            (hp : p.conjugate = p) (σ : Equiv.Perm (Fin x)),
            ‖altCharDiff hy (Equiv.cast (congrArg Nat.Partition h) p) (by subst h; exact hp)
              ((finCongr h).permCongr σ)‖ = ‖altCharDiff hx p hp σ‖ := by
          rintro _ _ rfl hx _ p hp σ
          have h1 : (finCongr rfl).permCongr σ = σ := by ext i; simp
          rw [h1]; rfl
        have hnorm_blk : ‖altCharDiff hn lam hlam (blockPerm hhn σ_h0 τ_in)‖ ^ 2 =
            (zPart (lam.principalHooks hlam) : ℝ) := by
          have h := htrans_norm hhn (by omega) hn lam' hlam'_conj (Equiv.Perm.finSumPerm σ_h0 τ_in)
          have hcast_id : Equiv.cast (congrArg Nat.Partition hhn) lam' = lam := by simp [lam']
          have hcast_n : ∀ (p q : n.Partition) (hp : p.conjugate = p) (hq : q.conjugate = q),
              p = q → ‖altCharDiff hn p hp (blockPerm hhn σ_h0 τ_in)‖ =
                ‖altCharDiff hn q hq (blockPerm hhn σ_h0 τ_in)‖ := by rintro p _ hp _ rfl; rfl
          rw [← Equiv.permCongrHom_coe, ← blockPerm_def hhn σ_h0 τ_in] at h
          rw [← hcast_n (Equiv.cast (congrArg Nat.Partition hhn) lam') lam (by
            have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
                (Equiv.cast (congrArg Nat.Partition h) p).conjugate =
                  Equiv.cast (congrArg Nat.Partition h) p.conjugate := by rintro _ _ rfl _; rfl
            rw [this hhn lam', hlam'_conj]) hlam hcast_id, h, hnorm_prod]
        have hconj_h : IsConj (rep (lam.principalHooks hlam)) (blockPerm hhn σ_h0 τ_in) :=
          Equiv.Perm.partition_eq_of_isConj.mpr (Nat.Partition.ext (by
            rw [hrep_parts, parts_partition_blockPerm, parts_partition_finRotate (by omega),
              hτ_parts, Multiset.singleton_add,
              Nat.Partition.principalHooks_cons_innerPartition lam hlam (by omega)]))
        rw [← norm_altCharDiff_eq_of_isConj hn lam hlam hconj_h] at hnorm_blk
        exact hfrom_lower hnorm_blk.ge

/-- **Frobenius's alternating-group character difference theorem (vanishing off $h(\lambda)$)**:
for `2 ≤ n`, self-conjugate `lam : n.Partition`, and any permutation `g : Equiv.Perm (Fin n)` whose
cycle-type partition differs from `lam.principalHooks hlam`, `altCharDiff hn lam hlam g = 0`. -/
theorem altCharDiff_eq_zero_of_ne_principalHooks {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) {g : Equiv.Perm (Fin n)}
    (hne : g.partition.parts ≠ (lam.principalHooks hlam).parts) :
    altCharDiff hn lam hlam g = 0 :=
  (frobenius_altCharDiff_master n hn lam hlam g).1 hne

/-- **Frobenius's alternating-group character difference theorem (squared modulus on
$h(\lambda)$)**:
for `2 ≤ n`, self-conjugate `lam : n.Partition`, and any permutation `g : Equiv.Perm (Fin n)` of
cycle type `lam.principalHooks hlam`,
$$\|d_\lambda(g)\|^2 = z_{h(\lambda)} = \prod_{i < d(\lambda)} (2(\lambda_i - i) - 1).$$ -/
theorem norm_sq_altCharDiff_of_principalHooks {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) {g : Equiv.Perm (Fin n)}
    (heq : g.partition.parts = (lam.principalHooks hlam).parts) :
    ‖altCharDiff hn lam hlam g‖ ^ 2 = (zPart (lam.principalHooks hlam) : ℝ) :=
  (frobenius_altCharDiff_master n hn lam hlam g).2 heq

/-- **Frobenius's alternating-group character difference theorem (square on $h(\lambda)$)**:
for `2 ≤ n`, self-conjugate `lam : n.Partition`, and any permutation `g : Equiv.Perm (Fin n)` of
cycle type `lam.principalHooks hlam`,
$$d_\lambda(g)^2 = (-1)^{(n - d(\lambda))/2} z_{h(\lambda)}.$$ -/
theorem altCharDiff_sq_of_principalHooks {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) {g : Equiv.Perm (Fin n)}
    (heq : g.partition.parts = (lam.principalHooks hlam).parts) :
    (altCharDiff hn lam hlam g) ^ 2 =
      ((-1 : ℤ) ^ ((n - lam.durfee) / 2) : ℂ) * (zPart (lam.principalHooks hlam) : ℂ) := by
  have hodd : g.partition.IsOddDistinct := by
    rw [Nat.Partition.isOddDistinct_iff, heq]
    exact Nat.Partition.isOddDistinct_iff.mp (Nat.Partition.isOddDistinct_principalHooks lam hlam)
  rw [altCharDiff_sq_eq_sign_mul_norm_sq hn lam hlam hodd,
    norm_sq_altCharDiff_of_principalHooks hn lam hlam heq, heq,
    Nat.Partition.card_parts_principalHooks, Complex.ofReal_natCast]

/-! ### Part 7: Bessenrodt–Behns oddness and positivity theorem -/

/-- **Bessenrodt–Behns alternating-group multiplicity formula**: for every `n ≥ 2` and every
self-conjugate partition `lam : n.Partition`, if `Res_{A_n} S_ℂ^lam ≅ W₁ ⊞ W₂` is the Clifford
splitting, then
$$g_{\lambda,\lambda,\lambda} = 1 + 2\,\dim_{\mathbb{C}}
  \mathrm{Hom}_{A_n}(\mathrm{Res}^{S_n}_{A_n} S_{\mathbb{C}}^\lambda,\, W_1 \otimes W_2).$$ -/
theorem spechtKroneckerCoeff_self_eq_one_add_two_mul {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) :
    ∃ (W₁ W₂ : FDRep ℂ (alternatingGroup (Fin n))),
      Simple W₁ ∧ Simple W₂ ∧
      Nonempty ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) ≅ W₁ ⊞ W₂) ∧
      spechtKroneckerCoeff lam lam lam =
        1 + 2 * finrank ℂ ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) ⟶ W₁ ⊗ W₂) := by
  classical
  let N := alternatingGroup (Fin n)
  let _ : Invertible (Nat.card N : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  set W₁ := (cliffordPair hn hlam).1; set W₂ := (cliffordPair hn hlam).2
  have hspec := cliffordPair_spec hn hlam
  refine ⟨W₁, W₂, hspec.1, hspec.2.1, hspec.2.2.1, ?_⟩
  obtain ⟨iso⟩ := hspec.2.2.1
  have hodd_zero : ∀ g : Equiv.Perm (Fin n), g ∉ N → spechtChar lam g = 0 := fun g hg ↦ by
    have hsign : Equiv.Perm.sign g = -1 :=
      (Int.units_eq_one_or (Equiv.Perm.sign g)).resolve_left
        fun h ↦ hg (Equiv.Perm.mem_alternatingGroup.mpr h)
    have h1 := spechtChar_conjugate lam g
    rw [hlam, hsign] at h1
    simp only [Units.val_neg, Units.val_one, neg_one_mul] at h1; omega
  have hchi_eq (x : N) : (spechtChar lam x.1 : ℂ) = W₁.character x + W₂.character x := by
    have h1 := congrFun (FDRep.char_iso iso) x
    rw [FDRep.char_biprod, Pi.add_apply] at h1
    simpa [character_spechtModuleℂ_intCast] using h1
  have hsum_kron : (n.factorial : ℂ) * (spechtKroneckerCoeff lam lam lam : ℂ) =
      ∑ g : Equiv.Perm (Fin n),
        (4 * (spechtChar lam g : ℂ) * (if hg : g ∈ N then
            W₁.character ⟨g, hg⟩ * W₂.character ⟨g, hg⟩ else 0) +
          (spechtChar lam g : ℂ) * (altCharDiff hn lam hlam g) ^ 2) := by
    have hk := factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar lam lam lam
    have hkC : (n.factorial : ℂ) * (spechtKroneckerCoeff lam lam lam : ℂ) =
        ∑ g : Equiv.Perm (Fin n),
          (spechtChar lam g : ℂ) * (spechtChar lam g : ℂ) * (spechtChar lam g : ℂ) := by
      exact_mod_cast hk
    rw [hkC]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hg : g ∈ N
    · rw [dite_eq_left hg, altCharDiff_apply_mem hn lam hlam hg, hchi_eq ⟨g, hg⟩]; ring
    · rw [dite_eq_right hg, altCharDiff_eq_zero_of_notMem hn lam hlam hg, hodd_zero g hg]; simp
  rw [Finset.sum_add_distrib] at hsum_kron
  have hcard_N : (2 : ℂ) * (Nat.card N : ℂ) = (n.factorial : ℂ) := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    have hidx := Subgroup.index_mul_card N
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hidx
    exact_mod_cast hidx
  have hsum_first : (∑ g : Equiv.Perm (Fin n),
        4 * (spechtChar lam g : ℂ) *
          (if hg : g ∈ N then W₁.character ⟨g, hg⟩ * W₂.character ⟨g, hg⟩ else 0)) =
      (n.factorial : ℂ) * (2 * (finrank ℂ (N.resFDRep (spechtModuleℂ lam) ⟶ W₁ ⊗ W₂) : ℂ)) := by
    have hpair := ClassFunction.characterPairing_ofFDRep_eq_finrank
      (W₁ ⊗ W₂) (N.resFDRep (spechtModuleℂ lam))
    rw [ClassFunction.characterPairing_apply] at hpair
    have hsum_N : ∑ x : N, (W₁.character x * W₂.character x) * (spechtChar lam x.1 : ℂ) =
        (Nat.card N : ℂ) * (finrank ℂ (N.resFDRep (spechtModuleℂ lam) ⟶ W₁ ⊗ W₂) : ℂ) := by
      rw [← hpair, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ClassFunction.ofFDRep_apply, ClassFunction.ofFDRep_apply, FDRep.char_tensor, Pi.mul_apply]
      congr 1
      change (spechtChar lam x.1 : ℂ) = (spechtModuleℂ lam).character x.1⁻¹
      rw [character_spechtModuleℂ_intCast,
        spechtChar_eq_of_isConj lam (Equiv.Perm.isConj_iff_cycleType_eq.mpr
          (Equiv.Perm.cycleType_inv x.1).symm)]
    have hrestrict : (∑ g : Equiv.Perm (Fin n),
        4 * (spechtChar lam g : ℂ) *
          (if hg : g ∈ N then W₁.character ⟨g, hg⟩ * W₂.character ⟨g, hg⟩ else 0)) =
        4 * ∑ x : N, (W₁.character x * W₂.character x) * (spechtChar lam x.1 : ℂ) := by
      rw [Finset.mul_sum]
      calc _ = ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦ g ∈ N),
                4 * (spechtChar lam g : ℂ) *
                  (if hg : g ∈ N then W₁.character ⟨g, hg⟩ * W₂.character ⟨g, hg⟩ else 0) := by
              refine (Finset.sum_subset (Finset.filter_subset _ _) fun g _ hg ↦ ?_).symm
              have hgn : g ∉ N := fun hm ↦ hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
              rw [dite_eq_right hgn, mul_zero]
        _ = ∑ x : N, 4 * (spechtChar lam x.1 : ℂ) * (W₁.character x * W₂.character x) :=
            Finset.sum_bij (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
              (fun g hg ↦ by rw [dite_eq_left (Finset.mem_filter.mp hg).2])
        _ = _ := Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hrestrict, hsum_N]
    linear_combination 2 * (finrank ℂ (N.resFDRep (spechtModuleℂ lam) ⟶ W₁ ⊗ W₂) : ℂ) * hcard_N
  have hsum_second : ∑ g : Equiv.Perm (Fin n),
        (spechtChar lam g : ℂ) * (altCharDiff hn lam hlam g) ^ 2 = (n.factorial : ℂ) := by
    set h_lam := lam.principalHooks hlam
    let S_h := Finset.univ.filter fun g : Equiv.Perm (Fin n) ↦ g.partition.parts = h_lam.parts
    have hsub : ∑ g : Equiv.Perm (Fin n),
          (spechtChar lam g : ℂ) * (altCharDiff hn lam hlam g) ^ 2 =
        ∑ g ∈ S_h, (spechtChar lam g : ℂ) * (altCharDiff hn lam hlam g) ^ 2 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun g _ hg ↦ ?_).symm
      have hne : g.partition.parts ≠ h_lam.parts := fun h ↦
        hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [altCharDiff_eq_zero_of_ne_principalHooks hn lam hlam hne]; simp
    rw [hsub]
    have hmk_of_parts (g : Equiv.Perm (Fin n)) (hparts : g.partition.parts = h_lam.parts) :
        ConjClasses.mk g = partitionEquivConjClasses n h_lam := by
      apply (partitionEquivConjClasses n).symm.injective
      rw [Equiv.symm_apply_apply]
      have h1 := permConjClassPartition_mk g
      have h2 := permConjClassPartition_partitionEquivConjClasses n
        ((partitionEquivConjClasses n).symm (ConjClasses.mk g))
      rw [Equiv.apply_symm_apply, h1] at h2
      apply Nat.Partition.ext
      have h3 := congrArg Nat.Partition.parts h2
      rw [parts_equivCast (Fintype.card_fin n).symm] at h3
      exact h3.symm.trans hparts
    have hval_on (g : Equiv.Perm (Fin n)) (hg : g ∈ S_h) :
        (spechtChar lam g : ℂ) * (altCharDiff hn lam hlam g) ^ 2 = (zPart h_lam : ℂ) := by
      have hparts : g.partition.parts = h_lam.parts := (Finset.mem_filter.mp hg).2
      have hchi : spechtChar lam g = (-1 : ℤ) ^ ((n - lam.durfee) / 2) := by
        rw [← spechtCharValue_eq_spechtChar lam h_lam (hmk_of_parts g hparts),
          spechtCharValue_principalHooks lam hlam]
      rw [hchi, altCharDiff_sq_of_principalHooks hn lam hlam hparts, ← mul_assoc]
      have hsq : (((-1 : ℤ) ^ ((n - lam.durfee) / 2) : ℤ) : ℂ) *
          (((-1 : ℤ) ^ ((n - lam.durfee) / 2) : ℤ) : ℂ) = 1 := by
        rw [← Int.cast_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
      have hsq' : (((-1 : ℤ) ^ ((n - lam.durfee) / 2) : ℤ) : ℂ) *
          ((-1 : ℤ) ^ ((n - lam.durfee) / 2) : ℂ) = 1 := by simpa using hsq
      rw [hsq', one_mul]
    rw [Finset.sum_congr rfl hval_on, Finset.sum_const, nsmul_eq_mul]
    have hcard_S : S_h.card * zPart h_lam = n.factorial := by
      have hset : S_h.card = Nat.card (partitionEquivConjClasses n h_lam).carrier := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        refine Finset.card_bij (fun g hg ↦ ⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr
            (hmk_of_parts g (Finset.mem_filter.mp hg).2)⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨g, hg⟩ _ ↦ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hmk := ConjClasses.mem_carrier_iff_mk_eq.mp hg
            have h1 := permConjClassPartition_mk g
            rw [hmk, permConjClassPartition_partitionEquivConjClasses] at h1
            have h3 := congrArg Nat.Partition.parts h1
            rw [parts_equivCast (Fintype.card_fin n).symm] at h3; exact h3.symm⟩, rfl⟩)
      rw [hset]; exact card_carrier_partitionEquivConjClasses_mul_zPart h_lam
    exact_mod_cast hcard_S
  rw [hsum_first, hsum_second] at hsum_kron
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have heqC : (spechtKroneckerCoeff lam lam lam : ℂ) =
      (1 + 2 * finrank ℂ (N.resFDRep (spechtModuleℂ lam) ⟶ W₁ ⊗ W₂) : ℕ) := by
    apply mul_left_cancel₀ hfac_ne
    rw [hsum_kron]; push_cast; ring
  exact_mod_cast heqC

/-- **Bessenrodt–Behns theorem (oddness)**: for every `n : ℕ` and every self-conjugate partition
`lam : n.Partition`, the self-Kronecker coefficient `spechtKroneckerCoeff lam lam lam` is odd. -/
theorem odd_spechtKroneckerCoeff_self_of_conjugate_eq {n : ℕ} {lam : n.Partition}
    (hlam : lam.conjugate = lam) : Odd (spechtKroneckerCoeff lam lam lam) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨W₁, W₂, _, _, _, hEq⟩ := spechtKroneckerCoeff_self_eq_one_add_two_mul hn lam hlam
    exact ⟨finrank ℂ ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) ⟶ W₁ ⊗ W₂), by omega⟩
  · have hcase : n = 0 ∨ n = 1 := by omega
    rcases hcase with rfl | rfl
    · have h0 : lam = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
      subst h0; simp [odd_one]
    · have h1 : lam = Nat.Partition.indiscrete 1 := Subsingleton.elim _ _
      subst h1; simp [odd_one]

/-- **Bessenrodt–Behns theorem (positivity)**: for every `n : ℕ` and every self-conjugate partition
`lam : n.Partition`, `1 ≤ spechtKroneckerCoeff lam lam lam`. -/
theorem one_le_spechtKroneckerCoeff_self_of_conjugate_eq {n : ℕ} {lam : n.Partition}
    (hlam : lam.conjugate = lam) : 1 ≤ spechtKroneckerCoeff lam lam lam := by
  obtain ⟨k, hk⟩ := odd_spechtKroneckerCoeff_self_of_conjugate_eq hlam; omega

/-- **Bessenrodt–Behns theorem for Young diagrams (oddness)**: for every self-transpose Young
diagram `μ : YoungDiagram`, `diagramKroneckerCoeff μ μ μ` is odd. -/
theorem odd_diagramKroneckerCoeff_self_of_transpose_eq {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    Odd (diagramKroneckerCoeff μ μ μ) := by
  have hsc : (shapePartition μ).conjugate = shapePartition μ := by
    apply YoungDiagram.ofPartition_injective
    rw [YoungDiagram.ofPartition_conjugate, ofPartition_shapePartition, hμ]
  have heq : diagramKroneckerCoeff μ μ μ =
      spechtKroneckerCoeff (shapePartition μ) (shapePartition μ) (shapePartition μ) := by
    rw [← diagramKroneckerCoeff_ofPartition, ofPartition_shapePartition]
  rw [heq]
  exact odd_spechtKroneckerCoeff_self_of_conjugate_eq hsc

/-- **Bessenrodt–Behns theorem for Young diagrams (positivity)**: for every self-transpose Young
diagram `μ : YoungDiagram`, `1 ≤ diagramKroneckerCoeff μ μ μ`. -/
theorem one_le_diagramKroneckerCoeff_self_of_transpose_eq {μ : YoungDiagram}
    (hμ : μ.transpose = μ) : 1 ≤ diagramKroneckerCoeff μ μ μ := by
  obtain ⟨k, hk⟩ := odd_diagramKroneckerCoeff_self_of_transpose_eq hμ; omega

/-- Explicit witness on the self-conjugate square partition `(2, 2) ⊢ 4`:
`spechtKroneckerCoeff (2, 2) (2, 2) (2, 2)` is odd. -/
theorem spechtKroneckerCoeff_twoTwo_self_odd :
    let twoTwo : (4 : ℕ).Partition :=
      ⟨{2, 2}, fun {k} hk ↦ by simp at hk; omega, by decide⟩
    Odd (spechtKroneckerCoeff twoTwo twoTwo twoTwo) := by
  intro twoTwo
  refine odd_spechtKroneckerCoeff_self_of_conjugate_eq ?_
  apply YoungDiagram.ofPartition_injective
  rw [YoungDiagram.ofPartition_conjugate]
  have hrow (i : ℕ) : (YoungDiagram.ofPartition twoTwo).rowLen i = if i < 2 then 2 else 0 := by
    have hsort : twoTwo.parts.sort (· ≥ ·) = [2, 2] := by
      have hp : (twoTwo.parts.sort (· ≥ ·)).Perm [2, 2] := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; rfl
      exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
        (Multiset.pairwise_sort _ _) (by decide) hp
    rw [YoungDiagram.rowLen_ofPartition, hsort]
    match i with | 0 => rfl | 1 => rfl | k + 2 => simp
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, Prod.fst_swap, Prod.snd_swap,
    hrow, hrow]
  split_ifs <;> omega

/-- Explicit witness on `(2, 2) ⊢ 4`: `1 ≤ spechtKroneckerCoeff (2, 2) (2, 2) (2, 2)`. -/
theorem one_le_spechtKroneckerCoeff_twoTwo_self :
    let twoTwo : (4 : ℕ).Partition :=
      ⟨{2, 2}, fun {k} hk ↦ by simp at hk; omega, by decide⟩
    1 ≤ spechtKroneckerCoeff twoTwo twoTwo twoTwo := by
  intro twoTwo
  have hodd : Odd (spechtKroneckerCoeff twoTwo twoTwo twoTwo) :=
    spechtKroneckerCoeff_twoTwo_self_odd
  obtain ⟨k, hk⟩ := hodd; omega

end SymmetricGroup

/-! ### Part 8: Staircase partitions and canonical open conjectures on Kronecker coefficients -/

namespace YoungDiagram

/-- The staircase Young diagram $\rho_k$ of order $k$, with row lengths $(k - 1, k - 2, \dots, 1)$
and cell set $\{(i, j) : i + j + 1 < k\}$. -/
def staircaseDiag (k : ℕ) : YoungDiagram where
  cells := (Finset.range k ×ˢ Finset.range k).filter fun c ↦ c.1 + c.2 + 1 < k
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi : i₂ ≤ i₁, hj : j₂ ≤ j₁⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    omega

/-- Membership in `YoungDiagram.staircaseDiag k`. -/
@[simp, grind =]
theorem mem_staircaseDiag {k : ℕ} {c : ℕ × ℕ} :
    c ∈ staircaseDiag k ↔ c.1 + c.2 + 1 < k := by
  change c ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 + 1 < k) ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Row lengths of `YoungDiagram.staircaseDiag k`: row `i` has length `k - 1 - i`. -/
@[simp]
theorem rowLen_staircaseDiag (k i : ℕ) : (staircaseDiag k).rowLen i = k - 1 - i := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_staircaseDiag]
  omega

/-- `YoungDiagram.staircaseDiag k` is self-transpose. -/
@[simp]
theorem transpose_staircaseDiag (k : ℕ) : (staircaseDiag k).transpose = staircaseDiag k := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_transpose, mem_staircaseDiag, mem_staircaseDiag]
  simp only [Prod.swap_prod_mk]; omega

/-- The number of cells of `YoungDiagram.staircaseDiag k` is $\binom{k}{2}$. -/
@[simp]
theorem card_staircaseDiag (k : ℕ) : (staircaseDiag k).card = k.choose 2 := by
  induction k with
  | zero =>
    have h0 : (staircaseDiag 0).cells = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun ⟨i, j⟩ h ↦ by
        rw [mem_cells, mem_staircaseDiag] at h; omega
    exact congrArg Finset.card h0
  | succ k ih =>
    have hdisj : Disjoint (staircaseDiag k).cells
        ((Finset.range k).image fun i ↦ (i, k - 1 - i)) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      change (i, j) ∈ staircaseDiag k at h1
      rw [mem_staircaseDiag] at h1
      simp only [Finset.mem_image, Finset.mem_range] at h2
      obtain ⟨r, hr, hpair⟩ := h2
      injection hpair with hri hrj; omega
    have hunion : (staircaseDiag (k + 1)).cells =
        (staircaseDiag k).cells ∪ (Finset.range k).image (fun i ↦ (i, k - 1 - i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
      change (i, j) ∈ staircaseDiag (k + 1) ↔ (i, j) ∈ staircaseDiag k ∨ _
      rw [mem_staircaseDiag, mem_staircaseDiag]
      constructor
      · intro hlt
        by_cases h2 : i + j + 1 < k
        · exact Or.inl h2
        · exact Or.inr ⟨i, by omega, Prod.ext rfl (by omega)⟩
      · rintro (h2 | ⟨r, hr, hpair⟩)
        · omega
        · injection hpair with hri hrj; omega
    have hinj : Function.Injective (fun i : ℕ ↦ (i, k - 1 - i)) :=
      fun a b h ↦ congrArg Prod.fst h
    change (staircaseDiag (k + 1)).cells.card = (k + 1).choose 2
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
      Finset.card_range, show (staircaseDiag k).cells.card = (staircaseDiag k).card from rfl, ih,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

end YoungDiagram

namespace Nat.Partition

/-- The **staircase partition** $\rho_k = (k - 1, k - 2, \dots, 2, 1) \vdash \binom{k}{2}$. -/
def staircase (k : ℕ) : (k.choose 2).Partition :=
  (YoungDiagram.staircaseDiag k).toPartition (YoungDiagram.card_staircaseDiag k)

/-- Unfolding identity for `Nat.Partition.staircase`. -/
theorem staircase_def (k : ℕ) :
    staircase k = (YoungDiagram.staircaseDiag k).toPartition (YoungDiagram.card_staircaseDiag k) :=
  (rfl)

/-- The Young diagram of `Nat.Partition.staircase k` is `YoungDiagram.staircaseDiag k`. -/
@[simp]
theorem ofPartition_staircase (k : ℕ) :
    YoungDiagram.ofPartition (staircase k) = YoungDiagram.staircaseDiag k :=
  YoungDiagram.ofPartition_toPartition _

/-- `Nat.Partition.staircase k` is self-conjugate ($\rho_k' = \rho_k$). -/
@[simp]
theorem conjugate_staircase (k : ℕ) : (staircase k).conjugate = staircase k := by
  apply YoungDiagram.ofPartition_injective
  rw [YoungDiagram.ofPartition_conjugate, ofPartition_staircase,
    YoungDiagram.transpose_staircaseDiag]

/-- `Nat.Partition.staircase k` has `k - 1` parts. -/
@[simp]
theorem card_parts_staircase (k : ℕ) : (staircase k).parts.card = k - 1 := by
  rw [← YoungDiagram.colLen_zero_ofPartition, ofPartition_staircase,
    ← YoungDiagram.rowLen_transpose, YoungDiagram.transpose_staircaseDiag,
    YoungDiagram.rowLen_staircaseDiag, Nat.sub_zero]

end Nat.Partition

namespace SymmetricGroup

open TauCeti

/-- Bessenrodt–Behns positivity specialized to the staircase partition $\rho_k \vdash \binom{k}{2}$:
$1 \le g(\rho_k, \rho_k, \rho_k)$ for all $k \in \mathbb{N}$. -/
theorem one_le_spechtKroneckerCoeff_staircase_self (k : ℕ) :
    1 ≤ spechtKroneckerCoeff (Nat.Partition.staircase k)
      (Nat.Partition.staircase k) (Nat.Partition.staircase k) :=
  one_le_spechtKroneckerCoeff_self_of_conjugate_eq (Nat.Partition.conjugate_staircase k)

/-- **Briand–Rattan–Rosas hook-extension conjecture** (Briand, Rattan, and Rosas,
*Sém. Lothar. Combin.* **78B** (2017), Art. 70, Conjecture 5.12): for all $n \ge 1$ and all
partitions $\lambda, \mu, \nu \vdash n$, adjoining one box to the first row and one new row of
length $1$ never decreases the Kronecker coefficient:
$g(\lambda, \mu, \nu) \le
g((\lambda + (1)) \cup (1), (\mu + (1)) \cup (1), (\nu + (1)) \cup (1))$. -/
def BriandRattanRosasHookConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ lam μ ν : n.Partition,
    let u : (1 : ℕ).Partition := _root_.Nat.Partition.indiscrete 1
    spechtKroneckerCoeff lam μ ν ≤
      spechtKroneckerCoeff ((lam.rowAdd u).unionPart u)
        ((μ.rowAdd u).unionPart u) ((ν.rowAdd u).unionPart u)

/-- Unfolding identity for `SymmetricGroup.BriandRattanRosasHookConjecture`. -/
@[simp]
theorem briandRattanRosasHookConjecture_iff :
    BriandRattanRosasHookConjecture ↔
      ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ lam μ ν : n.Partition,
        let u : (1 : ℕ).Partition := _root_.Nat.Partition.indiscrete 1
        spechtKroneckerCoeff lam μ ν ≤
          spechtKroneckerCoeff ((lam.rowAdd u).unionPart u)
            ((μ.rowAdd u).unionPart u) ((ν.rowAdd u).unionPart u) :=
  Iff.rfl

/-- **Pak–Panova fully symmetric Kronecker asymptotic conjecture** (Pak and Panova,
*Linear Algebra Appl.* **602** (2020), 157–178, Conjecture 6.7): there exists $C > 0$ such that
for every $n \ge 3$ (excluding $n = 2$, where no self-conjugate partition exists), there is a
self-conjugate partition $\lambda \vdash n$ with
$\frac{1}{2} n \log n - C n \le \log g(\lambda, \lambda, \lambda)$. -/
def FullySymmetricKroneckerConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∃ lam : n.Partition, lam.conjugate = lam ∧
      (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - C * (n : ℝ) ≤
        Real.log (spechtKroneckerCoeff lam lam lam : ℝ)

/-- Unfolding identity for `SymmetricGroup.FullySymmetricKroneckerConjecture`. -/
@[simp]
theorem fullySymmetricKroneckerConjecture_iff :
    FullySymmetricKroneckerConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
        ∃ lam : n.Partition, lam.conjugate = lam ∧
          (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - C * (n : ℝ) ≤
            Real.log (spechtKroneckerCoeff lam lam lam : ℝ) :=
  Iff.rfl

/-- **Durfee-bounded Kronecker cubic-exponent lower-bound conjecture** (Pak and Panova,
*J. Algebra* **629** (2023), 358–380, Conjecture 6.1): there exists a universal constant $c > 0$
such that for all $n, k \ge 1$, some triple $\lambda, \mu, \nu \vdash n$ with
$d(\lambda), d(\mu), d(\nu) \le k$ satisfies $g(\lambda, \mu, \nu) \ge n^{4 k^3 - c k^2}$. -/
def DurfeeKroneckerLowerConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ∃ lam μ ν : n.Partition,
      lam.durfee ≤ k ∧ μ.durfee ≤ k ∧ ν.durfee ≤ k ∧
        (n : ℝ) ^ (4 * (k : ℝ) ^ (3 : ℕ) - c * (k : ℝ) ^ (2 : ℕ)) ≤
          (spechtKroneckerCoeff lam μ ν : ℝ)

/-- Unfolding identity for `SymmetricGroup.DurfeeKroneckerLowerConjecture`. -/
@[simp]
theorem durfeeKroneckerLowerConjecture_iff :
    DurfeeKroneckerLowerConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        ∃ lam μ ν : n.Partition,
          lam.durfee ≤ k ∧ μ.durfee ≤ k ∧ ν.durfee ≤ k ∧
            (n : ℝ) ^ (4 * (k : ℝ) ^ (3 : ℕ) - c * (k : ℝ) ^ (2 : ℕ)) ≤
              (spechtKroneckerCoeff lam μ ν : ℝ) :=
  Iff.rfl

/-- **Staircase self-Kronecker asymptotic conjecture** (Pak and Panova, *J. Algebra* **629**
(2023), 358–380, Conjecture 6.2, first claim): there exists $C > 0$ such that for all $k \ge 1$
with $n = \binom{k}{2}$, $g(\rho_k, \rho_k, \rho_k) \ge \sqrt{n!}\, e^{-C n}$. -/
def StaircaseKroneckerConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    Real.sqrt ((k.choose 2).factorial : ℝ) * Real.exp (-C * (k.choose 2 : ℝ)) ≤
      (spechtKroneckerCoeff (Nat.Partition.staircase k)
        (Nat.Partition.staircase k) (Nat.Partition.staircase k) : ℝ)

/-- Unfolding identity for `SymmetricGroup.StaircaseKroneckerConjecture`. -/
@[simp]
theorem staircaseKroneckerConjecture_iff :
    StaircaseKroneckerConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        Real.sqrt ((k.choose 2).factorial : ℝ) * Real.exp (-C * (k.choose 2 : ℝ)) ≤
          (spechtKroneckerCoeff (Nat.Partition.staircase k)
            (Nat.Partition.staircase k) (Nat.Partition.staircase k) : ℝ) :=
  Iff.rfl

/-- **Square self-Kronecker asymptotic conjecture** (Pak and Panova, *J. Algebra* **629** (2023),
358–380, Conjecture 6.2, second claim): there exists $C > 0$ such that for all $\ell \ge 1$ with
$n = \ell^2$, $g(\delta_\ell, \delta_\ell, \delta_\ell) \ge \sqrt{n!}\, e^{-C n}$. -/
def SquareKroneckerConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
    Real.sqrt ((ℓ ^ 2).factorial : ℝ) * Real.exp (-C * (ℓ ^ 2 : ℝ)) ≤
      (diagramKroneckerCoeff (YoungDiagram.rectangle ℓ ℓ)
        (YoungDiagram.rectangle ℓ ℓ) (YoungDiagram.rectangle ℓ ℓ) : ℝ)

/-- Unfolding identity for `SymmetricGroup.SquareKroneckerConjecture`. -/
@[simp]
theorem squareKroneckerConjecture_iff :
    SquareKroneckerConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
        Real.sqrt ((ℓ ^ 2).factorial : ℝ) * Real.exp (-C * (ℓ ^ 2 : ℝ)) ≤
          (diagramKroneckerCoeff (YoungDiagram.rectangle ℓ ℓ)
            (YoungDiagram.rectangle ℓ ℓ) (YoungDiagram.rectangle ℓ ℓ) : ℝ) :=
  Iff.rfl

end SymmetricGroup
