module

public import PaperLib.Combinatorics.CentralSet.PiecewiseSyndetic
public import PaperLib.Combinatorics.IPSet.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Combinatorics.CentralSet.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Multiset.DershowitzManna

/-!
# Bounded `IP_r*` Filter Closure, Walters' `IP_N` Polynomial Theorem, and Rational Shifts

This module develops the bounded-complexity dual-IP intersection calculus, multiplicative thickness
preservation under additive $\mathrm{IP}_r^*$ intersections on $\mathbb{N}_+$, Walters'
multidimensional $\mathrm{IP}_N$ integer polynomial van der Waerden theorem, and the
$\mathrm{IP}_n^*$ rational polynomial van der Waerden theorem on additively piecewise syndetic sets:

1. **Bounded $\mathrm{IP}_r^*$ intersection closure and multiplicative thickness (`Set`)**:
   Using the Finite Unions Ramsey theorem (`Combinatorics.exists_finiteUnions_ramsey`), binary and
   finite intersections of $\mathrm{IP}_{r_i}^*$-sets in additive commutative monoids and in
   $\mathbb{N}_+$ remain $\mathrm{IP}_N^*$ for a uniform bound $N$ (`Set.IsIPrStar.inter_exists`,
   `Set.IsIPrStar.inter_exists_pnat`, `Set.IsIPrStar.biInter_finset_exists`,
   `Set.IsIPrStar.biInter_finset_exists_pnat`). Combining left-dilation invariance on $\mathbb{N}_+$
   (`Set.IsIPrStar.preimage_mul_left_pnat`) with finite-multiplier stabilization of multiplicatively
   thick sets (`Set.IsThickSet.setOf_forall_mul_mem`) shows that intersecting a multiplicatively
   thick set $T \subseteq \mathbb{N}_+$ with an additively $\mathrm{IP}_r^*$-set $I \subseteq
   \mathbb{N}_+$ preserves multiplicative thickness (`Set.IsThickSet.inter_isIPrStar_pnat`).
2. **Walters' multidimensional $\mathrm{IP}_N$ polynomial van der Waerden theorem
   (`Combinatorics`)**: Extending Walters' color-focusing induction via Taylor-shift auxiliary
   polynomial coordinates in the Dershowitz--Manna multiset order yields uniform bounded-subset-sum
   polynomial configurations with finite basepoint templates
   (`Combinatorics.exists_ipr_mono_poly_int_pi`, `Combinatorics.exists_ipr_mono_poly_int`).
3. **$\mathrm{IP}_n^*$ rational polynomial van der Waerden theorem on piecewise syndetic sets
   (`Set`)**: Defining rational polynomial shift preimages (`Set.ratPolyShiftPreimage`), clearing
   denominators across degree powers, and pulling back colorings from minimal additive left ideals
   in $\beta \mathbb{N}_+$ establishes that for every additively piecewise syndetic $A \subseteq
   \mathbb{N}_+$ and finite zero-constant family $P \subseteq \mathbb{Q}[X]$, the set of steps $d$
   for which $A \cap \bigcap_{p \in P} (A - p(d))$ remains additively piecewise syndetic belongs to
   $\mathrm{IP}_n^*$ for some $n \in \mathbb{N}_+$
   (`Set.IsAddPiecewiseSyndeticSet.exists_isIPrStar_ratPolyShiftPreimage`,
   `Set.IsAddPiecewiseSyndeticSet.exists_finset_sum_ratPolyShiftPreimage`).
4. **Sharpness and concrete rational witnesses (`Set`)**: Dropping $p(0) = 0$ fails on the even
   positive integers for $P = \{1\}$ (`Set.not_exists_isIPrStar_ratPolyShiftPreimage_const_one`),
   while the non-integer rational polynomial $p(X) = \frac{1}{2} X^2$ on the even positive integers
   exhibits the exact $\mathrm{IP}_2^* \setminus \mathrm{IP}_1^*$ threshold
   (`Set.isIPrStar_two_ratPolyShiftPreimage_half_sq_even_pnat`).

## Main declarations

- `Set.IsIPrStar.inter_exists`, `Set.IsIPrStar.biInter_finset_exists`,
  `Set.IsIPrStar.inter_exists_pnat`, `Set.IsIPrStar.biInter_finset_exists_pnat`: bounded
  $\mathrm{IP}_r^*$ intersection closure on `[AddCommMonoid M]` and `ℕ+`.
- `Set.IsIPrStar.preimage_mul_left_pnat`, `Set.IsThickSet.setOf_forall_mul_mem`,
  `Set.IsThickSet.inter_isIPrStar_pnat`: dilation invariance and multiplicative thickness of
  $T \cap I$ on `ℕ+`.
- `Combinatorics.exists_ipr_mono_poly_int_pi`, `Combinatorics.exists_ipr_mono_poly_int`:
  multidimensional and one-dimensional $\mathrm{IP}_N$ integer polynomial van der Waerden theorems.
- `Set.ratPolyShiftPreimage`,
  `Set.IsAddPiecewiseSyndeticSet.exists_isIPrStar_ratPolyShiftPreimage`,
  `Set.IsAddPiecewiseSyndeticSet.exists_finset_sum_ratPolyShiftPreimage`: $\mathrm{IP}_n^*$
  rational polynomial van der Waerden theorem on additively piecewise syndetic subsets of `ℕ+`.
- `Set.not_exists_isIPrStar_ratPolyShiftPreimage_const_one`,
  `Set.isIPrStar_two_ratPolyShiftPreimage_half_sq_even_pnat`: zero-constant sharpness counterexample
  and exact $\mathrm{IP}_2^*$ rational witness.
-/

public section

open scoped Finset Pointwise

/-! ### 1. Bounded `IP_r*` intersection closure and multiplicative thickness on `ℕ+` -/

namespace Set

/-- **Bounded $\mathrm{IP}_r^*$ binary intersection closure**: in any additive commutative monoid
`M`, the intersection of an $\mathrm{IP}_{r_1}^*$-set and an $\mathrm{IP}_{r_2}^*$-set is an
$\mathrm{IP}_N^*$-set for some uniform bound `N : ℕ`. -/
theorem IsIPrStar.inter_exists {M : Type*} [AddCommMonoid M] {r₁ r₂ : ℕ} {A B : Set M}
    (hA : A.IsIPrStar r₁) (hB : B.IsIPrStar r₂) :
    ∃ N : ℕ, (A ∩ B).IsIPrStar N := by
  classical
  let k : Fin 2 → ℕ := fun i ↦ if i = 0 then r₁ else r₂
  obtain ⟨N, hN⟩ := Combinatorics.exists_finiteUnions_ramsey 2 k
  refine ⟨N, ?_⟩
  rintro C ⟨x, hx⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hnotAB : ∀ S : Finset (Fin N), S.Nonempty → ∑ t ∈ S, x t ∉ A ∩ B := by
    intro S hS hmem
    have hFS : Hindman.FSFin x (∑ t ∈ S, x t) :=
      Hindman.fsFin_iff_exists_finsetSum.mpr ⟨S, hS, rfl⟩
    have hmemC : ∑ t ∈ S, x t ∈ (A ∩ B) ∩ C := ⟨hmem, hx _ hFS⟩
    rw [hempty] at hmemC
    exact hmemC
  let c : Finset (Fin N) → Fin 2 := fun S ↦ if ∑ t ∈ S, x t ∉ A then 0 else 1
  obtain ⟨i, D, hD_ne, hD_disj, hD_col⟩ := hN c
  let y : Fin (k i) → M := fun j ↦ ∑ t ∈ D j, x t
  have hy_sum : ∀ m : M, Hindman.FSFin y m →
      ∃ S : Finset (Fin N), S.Nonempty ∧ ∑ t ∈ S, x t = m ∧ c S = i := by
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Hindman.fsFin_iff_exists_finsetSum.mp hm
    have hsD_ne : (s.biUnion D).Nonempty := by
      obtain ⟨j, hj⟩ := hs
      obtain ⟨t, ht⟩ := hD_ne j
      exact ⟨t, Finset.mem_biUnion.mpr ⟨j, hj, ht⟩⟩
    have hdisj_s : (s : Set (Fin (k i))).PairwiseDisjoint D :=
      fun j₁ _ j₂ _ hne ↦ hD_disj hne
    refine ⟨s.biUnion D, hsD_ne, ?_, hD_col s hs⟩
    rw [Finset.sum_biUnion hdisj_s]
  fin_cases i
  · have hk0 : k 0 = r₁ := rfl
    let y₀ : Fin r₁ → M := fun j ↦ y (j.cast hk0.symm)
    obtain ⟨m, hmA, hmFS⟩ := hA (B := {m : M | Hindman.FSFin y₀ m}) ⟨y₀, fun _ hs ↦ hs⟩
    obtain ⟨s, hs, rfl⟩ := Hindman.fsFin_iff_exists_finsetSum.mp hmFS
    let s' : Finset (Fin (k 0)) := s.map (Fin.castOrderIso hk0.symm).toEmbedding
    have hmFS' : Hindman.FSFin y (∑ j ∈ s, y₀ j) := by
      refine Hindman.fsFin_iff_exists_finsetSum.mpr ⟨s', hs.map, ?_⟩
      rw [Finset.sum_map]
      rfl
    obtain ⟨S, _, hSsum, hcS⟩ := hy_sum _ hmFS'
    have hnotA : ∑ t ∈ S, x t ∉ A := by
      intro hmemA
      simp only [c, hmemA, not_true_eq_false, ↓reduceIte] at hcS
      exact Fin.zero_ne_one hcS.symm
    exact hnotA (hSsum.symm ▸ hmA)
  · have hk1 : k 1 = r₂ := rfl
    let y₁ : Fin r₂ → M := fun j ↦ y (j.cast hk1.symm)
    obtain ⟨m, hmB, hmFS⟩ := hB (B := {m : M | Hindman.FSFin y₁ m}) ⟨y₁, fun _ hs ↦ hs⟩
    obtain ⟨s, hs, rfl⟩ := Hindman.fsFin_iff_exists_finsetSum.mp hmFS
    let s' : Finset (Fin (k 1)) := s.map (Fin.castOrderIso hk1.symm).toEmbedding
    have hmFS' : Hindman.FSFin y (∑ j ∈ s, y₁ j) := by
      refine Hindman.fsFin_iff_exists_finsetSum.mpr ⟨s', hs.map, ?_⟩
      rw [Finset.sum_map]
      rfl
    obtain ⟨S, hSne, hSsum, hcS⟩ := hy_sum _ hmFS'
    have hmemA : ∑ t ∈ S, x t ∈ A := by
      by_contra hnotA
      simp only [c, hnotA] at hcS
      exact Fin.zero_ne_one hcS
    exact hnotAB S hSne ⟨hmemA, hSsum.symm ▸ hmB⟩

/-- **Bounded $\mathrm{IP}_r^*$ finite indexed intersection closure** in an additive commutative
monoid `M`. -/
theorem IsIPrStar.biInter_finset_exists {M ι : Type*} [AddCommMonoid M] {I : Finset ι}
    {F : ι → Set M} {A₀ : Set M} {r₀ : ℕ} (hA₀ : A₀.IsIPrStar r₀)
    (hF : ∀ i ∈ I, ∃ r : ℕ, (F i).IsIPrStar r) :
    ∃ N : ℕ, (A₀ ∩ ⋂ i ∈ I, F i).IsIPrStar N := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨r₀, by simpa using hA₀⟩
  | @insert a s ha ih =>
    obtain ⟨N₁, hN₁⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨ra, hra⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨N, hN⟩ := hra.inter_exists hN₁
    refine ⟨N, ?_⟩
    convert hN using 1; rw [Finset.set_biInter_insert]; ext x; simp only [Set.mem_inter_iff]; tauto

private lemma isIPrStar_nat_lift_of_pnat {r : ℕ} {A : Set ℕ+} (hA : A.IsIPrStar r) :
    ({n : ℕ | ∀ h : 0 < n, (⟨n, h⟩ : ℕ+) ∈ A}).IsIPrStar r := by
  rintro B ⟨x, hx⟩
  by_cases hzero : ∃ i : Fin r, x i = 0
  · obtain ⟨i, hi⟩ := hzero
    exact ⟨0, fun h ↦ absurd h (lt_irrefl 0), hx 0 (hi ▸ Hindman.FSFin.singleton x i)⟩
  · push Not at hzero
    let xp : Fin r → ℕ+ := fun i ↦ ⟨x i, Nat.pos_of_ne_zero (hzero i)⟩
    obtain ⟨s, hsA, hsFS⟩ := hA (B := {s : ℕ+ | Hindman.FSFin xp s}) ⟨xp, fun _ hs ↦ hs⟩
    have hcomp : (PNat.coeAddHom ∘ xp) = x := funext fun _ ↦ rfl
    exact ⟨(s : ℕ), fun _ ↦ hsA,
      hx (s : ℕ) (by simpa [hcomp] using Hindman.FSFin.map PNat.coeAddHom hsFS)⟩

/-- **Bounded $\mathrm{IP}_r^*$ binary intersection closure on `ℕ+`**. -/
theorem IsIPrStar.inter_exists_pnat {r₁ r₂ : ℕ} {A B : Set ℕ+}
    (hA : A.IsIPrStar r₁) (hB : B.IsIPrStar r₂) :
    ∃ N : ℕ, (A ∩ B).IsIPrStar N := by
  obtain ⟨N, hN⟩ := (isIPrStar_nat_lift_of_pnat hA).inter_exists (isIPrStar_nat_lift_of_pnat hB)
  refine ⟨N, ?_⟩
  rintro C ⟨y, hy⟩
  let yn : Fin N → ℕ := fun i ↦ (y i : ℕ)
  obtain ⟨m, ⟨hmA, hmB⟩, hmFS⟩ := hN (B := {m : ℕ | Hindman.FSFin yn m}) ⟨yn, fun _ hs ↦ hs⟩
  obtain ⟨H, hH, hsum⟩ := Hindman.fsFin_iff_exists_finsetSum.mp hmFS
  have hm_pos : 0 < m := hsum ▸ Finset.sum_pos (fun i _ ↦ (y i).2) hH
  exact ⟨⟨m, hm_pos⟩, ⟨hmA hm_pos, hmB hm_pos⟩,
    hy ⟨m, hm_pos⟩ (Hindman.fsFin_pnat_iff_exists_finsetSum.mpr ⟨H, hH, hsum⟩)⟩

/-- **Bounded $\mathrm{IP}_r^*$ finite indexed intersection closure on `ℕ+`**. -/
theorem IsIPrStar.biInter_finset_exists_pnat {ι : Type*} {I : Finset ι}
    {F : ι → Set ℕ+} {A₀ : Set ℕ+} {r₀ : ℕ} (hA₀ : A₀.IsIPrStar r₀)
    (hF : ∀ i ∈ I, ∃ r : ℕ, (F i).IsIPrStar r) :
    ∃ N : ℕ, (A₀ ∩ ⋂ i ∈ I, F i).IsIPrStar N := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨r₀, by simpa using hA₀⟩
  | @insert a s ha ih =>
    obtain ⟨N₁, hN₁⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨ra, hra⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨N, hN⟩ := hra.inter_exists_pnat hN₁
    refine ⟨N, ?_⟩
    convert hN using 1; rw [Finset.set_biInter_insert]; ext x; simp only [Set.mem_inter_iff]; tauto

/-- Left-dilation preimage invariance of $\mathrm{IP}_r^*$-sets on `ℕ+`: if `I` is an
$\mathrm{IP}_r^*$-set in `(ℕ+, +)` and `m : ℕ+`, then `{x : ℕ+ | m * x ∈ I}` is also an
$\mathrm{IP}_r^*$-set. -/
theorem IsIPrStar.preimage_mul_left_pnat {r : ℕ} {I : Set ℕ+} (hI : I.IsIPrStar r) (m : ℕ+) :
    ({x : ℕ+ | m * x ∈ I}).IsIPrStar r := by
  rintro B ⟨x, hx⟩
  let mx : Fin r → ℕ+ := fun i ↦ m * x i
  obtain ⟨z, hzI, hzFS⟩ := hI (B := {z : ℕ+ | Hindman.FSFin mx z}) ⟨mx, fun _ hs ↦ hs⟩
  rw [Set.mem_ofPred_eq, Hindman.fsFin_pnat_iff_exists_finsetSum] at hzFS
  obtain ⟨H, hH, hsum⟩ := hzFS
  let s : ℕ+ := ⟨∑ i ∈ H, (x i : ℕ), Finset.sum_pos (fun i _ ↦ (x i).2) hH⟩
  have hsFS : Hindman.FSFin x s :=
    Hindman.fsFin_pnat_iff_exists_finsetSum.mpr ⟨H, hH, rfl⟩
  have hms : m * s = z := PNat.eq <| by
    change (m : ℕ) * ∑ i ∈ H, (x i : ℕ) = (z : ℕ)
    rw [Finset.mul_sum]
    exact hsum
  exact ⟨s, show m * s ∈ I by rwa [hms], hx s hsFS⟩

/-- In any commutative semigroup `S`, if `T : Set S` is multiplicatively thick and `F : Finset S`,
then `{t ∈ T | ∀ f ∈ F, t * f ∈ T}` is also multiplicatively thick. -/
theorem IsThickSet.setOf_forall_mul_mem {S : Type*} [CommSemigroup S] {T : Set S}
    (hT : IsThickSet T) (F : Finset S) :
    IsThickSet {t ∈ T | ∀ f ∈ F, t * f ∈ T} := by
  classical
  rw [isThickSet_iff] at hT ⊢
  intro K
  let K' : Finset S := K ∪ (K ×ˢ F).image (fun p ↦ p.1 * p.2)
  obtain ⟨s, hs⟩ := hT K'
  refine ⟨s, fun k hk ↦ ⟨hs k (Finset.mem_union_left _ hk), fun f hf ↦ ?_⟩⟩
  have hkf : k * f ∈ K' :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, f), Finset.mem_product.mpr ⟨hk, hf⟩, rfl⟩)
  have hmem := hs (k * f) hkf
  rwa [mul_right_comm] at hmem

/-- **Multiplicative thickness of $T \cap I$ on `ℕ+`**: if `T : Set ℕ+` is multiplicatively thick
and `I : Set ℕ+` is additively $\mathrm{IP}_r^*$, then `T ∩ I` is multiplicatively thick. -/
theorem IsThickSet.inter_isIPrStar_pnat {r : ℕ} {T I : Set ℕ+}
    (hT : IsThickSet T) (hI : I.IsIPrStar r) :
    IsThickSet (T ∩ I) := by
  classical
  rw [isThickSet_iff]
  intro F
  let F' : Finset ℕ+ := insert 1 F
  obtain ⟨N, hJ⟩ := hI.biInter_finset_exists_pnat (I := F')
    (F := fun f ↦ {x : ℕ+ | f * x ∈ I}) (fun f _ ↦ ⟨r, hI.preimage_mul_left_pnat f⟩)
  let J : Set ℕ+ := I ∩ ⋂ f ∈ F', {x : ℕ+ | f * x ∈ I}
  have hN_pos : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · exact absurd hJ (not_isIPrStar_zero J)
    · exact hpos
  let T' : Set ℕ+ := {t ∈ T | ∀ f ∈ F', t * f ∈ T}
  have hT' : IsThickSet T' := hT.setOf_forall_mul_mem F'
  let B : Finset ℕ+ :=
    (Finset.Icc 1 (N * (N + 1))).attach.image
      (fun b ↦ ⟨b.1, (Finset.mem_Icc.mp b.2).1⟩)
  obtain ⟨t, ht⟩ := isThickSet_iff.mp hT' B
  let w : Fin N → ℕ+ := fun i ↦ t * ⟨i.1 + 1, Nat.succ_pos i.1⟩
  obtain ⟨s, hsJ, hsFS⟩ := hJ (B := {s : ℕ+ | Hindman.FSFin w s}) ⟨w, fun _ hs ↦ hs⟩
  rw [Set.mem_ofPred_eq, Hindman.fsFin_pnat_iff_exists_finsetSum] at hsFS
  obtain ⟨H, hH, hsum⟩ := hsFS
  let b₀ : ℕ := ∑ i ∈ H, (i.1 + 1)
  have hb₀_pos : 1 ≤ b₀ := by
    obtain ⟨i₀, hi₀⟩ := hH
    exact le_trans (Nat.succ_pos i₀.1)
      (Finset.single_le_sum (f := fun i : Fin N ↦ i.1 + 1) (fun _ _ ↦ Nat.zero_le _) hi₀)
  have hb₀_le : b₀ ≤ N * (N + 1) := by
    calc b₀
        ≤ ∑ _i ∈ H, N := Finset.sum_le_sum fun i _ ↦ Nat.succ_le_of_lt i.2
      _ = H.card * N := by simp
      _ ≤ N * N := Nat.mul_le_mul_right N (by simpa using H.card_le_univ)
      _ ≤ N * (N + 1) := Nat.mul_le_mul_left N (Nat.le_succ N)
  let bp : ℕ+ := ⟨b₀, hb₀_pos⟩
  have hbpB : bp ∈ B := by
    refine Finset.mem_image.mpr ⟨⟨b₀, Finset.mem_Icc.mpr ⟨hb₀_pos, hb₀_le⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  have hs_eq : s = bp * t := PNat.eq <| by
    rw [← hsum]
    change ∑ i ∈ H, (t : ℕ) * (i.1 + 1) = b₀ * (t : ℕ)
    rw [← Finset.mul_sum, Nat.mul_comm]
  have hsT' : s ∈ T' := hs_eq ▸ ht bp hbpB
  refine ⟨s, fun f hf ↦ ?_⟩
  have hf' : f ∈ F' := Finset.mem_insert_of_mem hf
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    exact hsT'.2 f hf'
  · have hmemInter := hsJ.2
    rw [Set.mem_iInter₂] at hmemInter
    exact hmemInter f hf'

end Set

/-! ### 2. Walters' `IP_N` multidimensional integer polynomial van der Waerden theorem -/

namespace Combinatorics

private lemma isDershowitzMannaLT_of_count_lt {M N : Multiset ℕ} {k₀ : ℕ}
    (hk₀ : M.count k₀ < N.count k₀) (hgt : ∀ k, k₀ < k → M.count k ≤ N.count k) :
    Multiset.IsDershowitzMannaLT M N := by
  refine ⟨M ∩ N, M - N, N - M, fun hZ ↦ ?_, ?_, ?_, fun y hy ↦ ?_⟩
  · have hmem : k₀ ∈ N - M := Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)
    rw [hZ] at hmem; exact Multiset.notMem_zero k₀ hmem
  · ext k; rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
  · ext k; rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
  · have hpos : 0 < (M - N).count y := Multiset.count_pos.mpr hy
    rw [Multiset.count_sub] at hpos
    have hlt : y < k₀ := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with h | rfl
      · exact absurd (hgt y h) (by omega)
      · omega
    exact ⟨k₀, Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega), hlt⟩

private lemma map_fst_count_eq_card {β : Type*} (s : Finset (ℕ × β)) (k : ℕ) :
    (s.val.map Prod.fst).count k = (s.filter (fun x ↦ x.1 = k)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons,
      Finset.filter_insert]
    by_cases h : a.1 = k
    · have ha' : a ∉ s.filter (fun x ↦ x.1 = k) := fun hx ↦ ha (Finset.mem_filter.mp hx).1
      simp [h, Finset.card_insert_of_notMem ha', ih]
    · simp [h, Ne.symm h, ih]

private def evalTuple {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) (x : ℤ) : Fin ℓ → ℤ :=
  fun j ↦ (p j).eval x

private def IsZeroConst {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) : Prop := ∀ j, (p j).eval 0 = 0

private noncomputable def tupleNatDeg {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) : ℕ :=
  Finset.univ.sup (fun j ↦ (p j).natDegree)

private noncomputable def coeffTuple {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) (k : ℕ) : Fin ℓ → ℤ :=
  fun j ↦ (p j).coeff k

private noncomputable def leadSet {ℓ : ℕ} (F : Finset (Fin ℓ → Polynomial ℤ)) :
    Finset (ℕ × (Fin ℓ → ℤ)) := by
  classical
  exact (F.filter (· ≠ 0)).image (fun p ↦ (tupleNatDeg p, coeffTuple p (tupleNatDeg p)))

private noncomputable def leadVecs {ℓ : ℕ} (F : Finset (Fin ℓ → Polynomial ℤ)) (k : ℕ) :
    Finset (Fin ℓ → ℤ) := by
  classical
  exact (F.filter (fun p ↦ p ≠ 0 ∧ tupleNatDeg p = k)).image (fun p ↦ coeffTuple p k)

private noncomputable def polyWeight {ℓ : ℕ} (F : Finset (Fin ℓ → Polynomial ℤ)) : Multiset ℕ :=
  (leadSet F).val.map Prod.fst

private lemma natDegree_le_tupleNatDeg {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) (j : Fin ℓ) :
    (p j).natDegree ≤ tupleNatDeg p :=
  Finset.le_sup (f := fun j ↦ (p j).natDegree) (Finset.mem_univ j)

private lemma tupleNatDeg_le_iff {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ} {d : ℕ} :
    tupleNatDeg p ≤ d ↔ ∀ j, (p j).natDegree ≤ d := by simp [tupleNatDeg]

private lemma tupleNatDeg_pos_of_ne_zero {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ}
    (h0 : IsZeroConst p) (hne : p ≠ 0) : 0 < tupleNatDeg p := by
  by_contra hd
  apply hne; funext j
  have hj : (p j).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Nat.eq_zero_of_not_pos hd) ▸ natDegree_le_tupleNatDeg p j)
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hj
  have hc0 : (p j).coeff 0 = 0 := by have hev := h0 j; rwa [hC, Polynomial.eval_C] at hev
  rw [hC, hc0, map_zero]; rfl

private lemma coeffTuple_tupleNatDeg_ne_zero {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ} (hne : p ≠ 0) :
    coeffTuple p (tupleNatDeg p) ≠ 0 := by
  have hne_univ : (Finset.univ : Finset (Fin ℓ)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne (funext fun j ↦ absurd (Finset.mem_univ j) (hemp ▸ Finset.notMem_empty j))
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ (fun i ↦ (p i).natDegree)
  by_cases hpj : p j = 0
  · have hdeg0 : tupleNatDeg p = 0 := by rw [tupleNatDeg, hj, hpj, Polynomial.natDegree_zero]
    have hne_some : ∃ i, p i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hne_some
    have hi_deg : (p i).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (hdeg0 ▸ natDegree_le_tupleNatDeg p i)
    intro hc0
    have hci : (p i).coeff 0 = 0 := by simpa [coeffTuple, hdeg0] using congrFun hc0 i
    exact hi (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, hi_deg, hci]))
  · intro hc0
    have hcj : (p j).coeff (p j).natDegree = 0 := by
      simpa [coeffTuple, tupleNatDeg, hj] using congrFun hc0 j
    exact hpj (Polynomial.leadingCoeff_eq_zero.mp hcj)

private lemma coeffTuple_eq_zero_of_gt {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ} {k : ℕ}
    (hk : tupleNatDeg p < k) : coeffTuple p k = 0 :=
  funext fun j ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_le_tupleNatDeg p j) hk)

private lemma tupleNatDeg_eq_of_le_of_coeffTuple_ne_zero {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ} {d : ℕ}
    (hle : tupleNatDeg p ≤ d) (hne : coeffTuple p d ≠ 0) : tupleNatDeg p = d := by
  by_contra hne_deg; exact hne (coeffTuple_eq_zero_of_gt (lt_of_le_of_ne hle hne_deg))

private lemma polyWeight_count_eq_card_leadVecs {ℓ : ℕ}
    (F : Finset (Fin ℓ → Polynomial ℤ)) (k : ℕ) :
    (polyWeight F).count k = (leadVecs F k).card := by
  classical
  rw [polyWeight, map_fst_count_eq_card]
  have himg : ((leadSet F).filter (fun x ↦ x.1 = k)).image Prod.snd = leadVecs F k := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, leadSet, leadVecs, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, ⟨⟨p, ⟨hpF, hpne⟩, hp_eq⟩, rfl⟩, rfl⟩
      rcases Prod.mk.inj hp_eq with ⟨hdeg, hcoeff⟩
      exact ⟨p, ⟨hpF, hpne, hdeg⟩, hdeg ▸ hcoeff⟩
    · rintro ⟨p, ⟨hpF, hpne, hdeg⟩, rfl⟩
      exact ⟨k, coeffTuple p k, ⟨⟨p, ⟨hpF, hpne⟩, by simp [hdeg]⟩, rfl⟩, rfl⟩
  rw [← himg]; symm
  exact Finset.card_image_of_injOn fun x hx y hy hxy ↦
    Prod.ext (((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm) hxy

private noncomputable def tayPoly (d : ℕ) (P : Polynomial ℤ) (k : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.Icc 1 d, Polynomial.monomial r (((r + k).choose k : ℤ) * P.coeff (r + k))

private lemma tayPoly_eval_zero (d : ℕ) (P : Polynomial ℤ) (k : ℕ) :
    (tayPoly d P k).eval 0 = 0 := by
  rw [tayPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr1 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
  simp [Polynomial.eval_monomial, zero_pow hr1]

private lemma coeff_tayPoly_eq_zero_of_le {d m k r : ℕ} {P : Polynomial ℤ}
    (hk : 1 ≤ k) (hP : P.natDegree ≤ m) (hmr : m ≤ r) :
    (tayPoly d P k).coeff r = 0 := by
  rw [tayPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Polynomial.coeff_monomial_apply]
  split_ifs with hir
  · subst hir
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rfl

private lemma natDegree_tayPoly_lt {d m k : ℕ} {P : Polynomial ℤ}
    (hk : 1 ≤ k) (hm : 0 < m) (hP : P.natDegree ≤ m) :
    (tayPoly d P k).natDegree < m := by
  have hle : (tayPoly d P k).natDegree ≤ m - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro r hr
    exact coeff_tayPoly_eq_zero_of_le hk hP (by omega)
  omega

private lemma eval_eq_sum_Icc_of_eval_zero {d : ℕ} {P : Polynomial ℤ}
    (h0 : P.eval 0 = 0) (hd : P.natDegree ≤ d) (x : ℤ) :
    P.eval x = ∑ n ∈ Finset.Icc 1 d, P.coeff n * x ^ n := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  have hrng : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 d := by simp
  have hc0 : P.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  rw [hrng, Finset.sum_insert h0_not, hc0, zero_mul, zero_add]

private lemma tayPoly_eval_shift {d : ℕ} {P : Polynomial ℤ}
    (h0 : P.eval 0 = 0) (hd : P.natDegree ≤ d) (y s : ℤ) :
    P.eval (y + s) - P.eval s =
      P.eval y + ∑ k : Fin d, s ^ (k.1 + 1) * (tayPoly d P (k.1 + 1)).eval y := by
  rw [eval_eq_sum_Icc_of_eval_zero h0 hd (y + s),
    eval_eq_sum_Icc_of_eval_zero h0 hd s,
    eval_eq_sum_Icc_of_eval_zero h0 hd y]
  have hexp : ∀ n ∈ Finset.Icc 1 d,
      P.coeff n * (y + s) ^ n =
        P.coeff n * y ^ n + P.coeff n * s ^ n +
          ∑ k ∈ Finset.Icc 1 (n - 1), P.coeff n * (s ^ k * y ^ (n - k) * (n.choose k : ℤ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [add_comm y s, add_pow s y n]
    have hrng : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0n : (0 : ℕ) ∉ insert n (Finset.Icc 1 (n - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnn : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hrng, Finset.sum_insert h0n, Finset.sum_insert hnn]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
      Nat.sub_self, Nat.choose_self]
    rw [mul_add, mul_add, ← add_assoc, Finset.mul_sum]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hfin_sum : (∑ k : Fin d, s ^ (k.1 + 1) * (tayPoly d P (k.1 + 1)).eval y) =
      ∑ k ∈ Finset.Icc 1 d, s ^ k * (tayPoly d P k).eval y := by
    refine Finset.sum_bij (fun (k : Fin d) _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ h; exact Fin.ext (by omega)
    · intro k hk
      have hk_mem := Finset.mem_Icc.mp hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl
  rw [hfin_sum]
  suffices hmid :
      (∑ n ∈ Finset.Icc 1 d, ∑ k ∈ Finset.Icc 1 (n - 1),
        P.coeff n * (s ^ k * y ^ (n - k) * (n.choose k : ℤ))) =
      ∑ k ∈ Finset.Icc 1 d, s ^ k * (tayPoly d P k).eval y by
    omega
  have hrhs : (∑ k ∈ Finset.Icc 1 d, s ^ k * (tayPoly d P k).eval y) =
      ∑ p ∈ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p ↦ p.1 + p.2 ≤ d),
        P.coeff (p.2 + p.1) * (s ^ p.1 * y ^ p.2 * ((p.2 + p.1).choose p.1 : ℤ)) := by
    have hstep : ∀ k ∈ Finset.Icc 1 d,
        s ^ k * (tayPoly d P k).eval y =
          ∑ r ∈ Finset.Icc 1 d, P.coeff (r + k) * (s ^ k * y ^ r * ((r + k).choose k : ℤ)) := by
      intro k _
      rw [tayPoly, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.eval_monomial]
      ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hpprod hpnot
    rw [Finset.mem_filter] at hpnot
    have hgt : d < p.1 + p.2 := by push Not at hpnot; have := hpnot hpprod; omega
    have hc : P.coeff (p.2 + p.1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc, zero_mul]
  rw [hrhs]
  have hsig := Finset.sum_sigma (s := Finset.Icc 1 d) (t := fun n ↦ Finset.Icc 1 (n - 1))
    (f := fun x : Σ _ : ℕ, ℕ ↦
      P.coeff x.1 * (s ^ x.2 * y ^ (x.1 - x.2) * (x.1.choose x.2 : ℤ)))
  rw [← hsig]
  refine Finset.sum_bij
    (fun (x : Σ n : ℕ, ℕ) _ ↦ (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hn, hk⟩
    have hn' := Finset.mem_Icc.mp hn
    have hk' := Finset.mem_Icc.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases Finset.mem_sigma.mp hx₁ with ⟨_, hk₁⟩
    rcases Finset.mem_sigma.mp hx₂ with ⟨_, hk₂⟩
    have hk₁' := Finset.mem_Icc.mp hk₁
    have hk₂' := Finset.mem_Icc.mp hk₂
    rcases Prod.mk.inj heq with ⟨h2, hsub⟩
    exact Sigma.ext (by omega) (heq_of_eq h2)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpprod, hsum⟩
    rcases Finset.mem_product.mp hpprod with ⟨hk, hr⟩
    have hk' := Finset.mem_Icc.mp hk
    have hr' := Finset.mem_Icc.mp hr
    refine ⟨⟨p.2 + p.1, p.1⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
    · dsimp only; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · dsimp only; exact Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩
    · simp
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hk⟩
    have hk' := Finset.mem_Icc.mp hk
    have hadd : x.1 - x.2 + x.2 = x.1 := by omega
    rw [hadd]

private noncomputable def auxShift {ℓ ℓ' N_t d : ℕ}
    (e : Fin ℓ ⊕ (Finset (Fin N_t) × Fin d × Fin ℓ) ≃ Fin ℓ')
    (q p : Fin ℓ → Polynomial ℤ) (S : Finset (Fin N_t)) :
    Fin ℓ' → Polynomial ℤ := by
  classical
  exact fun u ↦ match e.symm u with
    | Sum.inl j => p j - q j
    | Sum.inr (S', k, j) => if S' = S then tayPoly d (p j) (k.1 + 1) else 0

private def liftInl {ℓ ℓ' : ℕ} {α : Type*}
    (e : Fin ℓ ⊕ α ≃ Fin ℓ') (v : Fin ℓ → ℤ) : Fin ℓ' → ℤ :=
  fun u ↦ match e.symm u with
    | Sum.inl j => v j
    | Sum.inr _ => 0

private lemma liftInl_injective {ℓ ℓ' : ℕ} {α : Type*}
    (e : Fin ℓ ⊕ α ≃ Fin ℓ') : Function.Injective (liftInl e) := by
  intro v₁ v₂ h
  funext j
  have hu := congrFun h (e (Sum.inl j))
  simpa [liftInl] using hu

private lemma auxShift_isZeroConst {ℓ ℓ' N_t d : ℕ}
    (e : Fin ℓ ⊕ (Finset (Fin N_t) × Fin d × Fin ℓ) ≃ Fin ℓ')
    {q p : Fin ℓ → Polynomial ℤ} (hq : IsZeroConst q) (hp : IsZeroConst p)
    (S : Finset (Fin N_t)) :
    IsZeroConst (auxShift e q p S) := by
  intro u
  dsimp only [auxShift]
  rcases e.symm u with j | ⟨S', k, j⟩
  · simp [hp j, hq j]
  · dsimp only
    split_ifs
    · exact tayPoly_eval_zero d (p j) (k.1 + 1)
    · simp

private lemma auxShift_of_gt {ℓ ℓ' N_t d : ℕ}
    (e : Fin ℓ ⊕ (Finset (Fin N_t) × Fin d × Fin ℓ) ≃ Fin ℓ')
    {q p : Fin ℓ → Polynomial ℤ} (S : Finset (Fin N_t))
    (hlt : tupleNatDeg q < tupleNatDeg p) (hp_ne : p ≠ 0) :
    tupleNatDeg (auxShift e q p S) = tupleNatDeg p ∧
    coeffTuple (auxShift e q p S) (tupleNatDeg p) = liftInl e (coeffTuple p (tupleNatDeg p)) := by
  set m := tupleNatDeg p
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hle : tupleNatDeg (auxShift e q p S) ≤ m := by
    rw [tupleNatDeg_le_iff]
    intro u
    dsimp only [auxShift]
    rcases e.symm u with j | ⟨S', k, j⟩
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact natDegree_le_tupleNatDeg p j
      · exact le_trans (natDegree_le_tupleNatDeg q j) (le_of_lt hlt)
    · dsimp only
      split_ifs
      · exact le_of_lt
          (natDegree_tayPoly_lt (Nat.succ_pos k.1) hm_pos (natDegree_le_tupleNatDeg p j))
      · simp
  have hcoeff : coeffTuple (auxShift e q p S) m = liftInl e (coeffTuple p m) := by
    funext u
    simp only [coeffTuple, auxShift, liftInl]
    rcases e.symm u with j | ⟨S', k, j⟩
    · simp only [Polynomial.coeff_sub]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_le_tupleNatDeg q j) hlt), sub_zero]
    · dsimp only
      split_ifs
      · exact coeff_tayPoly_eq_zero_of_le (Nat.succ_pos k.1) (natDegree_le_tupleNatDeg p j) le_rfl
      · simp
  have hne_lift : liftInl e (coeffTuple p m) ≠ 0 := by
    intro h0
    have h0' : liftInl e 0 = 0 := by funext u; simp [liftInl]; cases e.symm u <;> rfl
    exact coeffTuple_tupleNatDeg_ne_zero hp_ne (liftInl_injective e (h0.trans h0'.symm))
  exact ⟨tupleNatDeg_eq_of_le_of_coeffTuple_ne_zero hle (hcoeff ▸ hne_lift), hcoeff⟩

private lemma auxShift_of_eq {ℓ ℓ' N_t d : ℕ}
    (e : Fin ℓ ⊕ (Finset (Fin N_t) × Fin d × Fin ℓ) ≃ Fin ℓ')
    {q p : Fin ℓ → Polynomial ℤ} (S : Finset (Fin N_t))
    (hq_pos : 0 < tupleNatDeg q) (heq : tupleNatDeg p = tupleNatDeg q) :
    tupleNatDeg (auxShift e q p S) ≤ tupleNatDeg q ∧
    coeffTuple (auxShift e q p S) (tupleNatDeg q) =
      liftInl e (coeffTuple p (tupleNatDeg q) - coeffTuple q (tupleNatDeg q)) := by
  set k₀ := tupleNatDeg q
  have hle : tupleNatDeg (auxShift e q p S) ≤ k₀ := by
    rw [tupleNatDeg_le_iff]
    intro u
    dsimp only [auxShift]
    rcases e.symm u with j | ⟨S', k, j⟩
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact heq ▸ natDegree_le_tupleNatDeg p j
      · exact natDegree_le_tupleNatDeg q j
    · dsimp only
      split_ifs
      · exact le_of_lt (natDegree_tayPoly_lt (Nat.succ_pos k.1) hq_pos
          (heq ▸ natDegree_le_tupleNatDeg p j))
      · simp
  have hcoeff : coeffTuple (auxShift e q p S) k₀ =
      liftInl e (coeffTuple p k₀ - coeffTuple q k₀) := by
    funext u
    simp only [coeffTuple, auxShift, liftInl]
    rcases e.symm u with j | ⟨S', k, j⟩
    · simp [coeffTuple, Pi.sub_apply]
    · dsimp only
      split_ifs
      · exact coeff_tayPoly_eq_zero_of_le (Nat.succ_pos k.1)
          (heq ▸ natDegree_le_tupleNatDeg p j) le_rfl
      · simp
  exact ⟨hle, hcoeff⟩

private lemma polyWeight_auxShift_lt {ℓ ℓ' N_t d : ℕ}
    (e : Fin ℓ ⊕ (Finset (Fin N_t) × Fin d × Fin ℓ) ≃ Fin ℓ')
    {F : Finset (Fin ℓ → Polynomial ℤ)}
    (hF : ∀ p ∈ F, p ≠ 0 ∧ IsZeroConst p)
    {q : Fin ℓ → Polynomial ℤ} (hqF : q ∈ F)
    (hq_min : ∀ p ∈ F, tupleNatDeg q ≤ tupleNatDeg p)
    [DecidableEq (Fin ℓ' → Polynomial ℤ)] :
    let G := ((F ×ˢ (Finset.univ : Finset (Finset (Fin N_t)))).image
      (fun pS ↦ auxShift e q pS.1 pS.2)).erase 0
    Multiset.IsDershowitzMannaLT (polyWeight G) (polyWeight F) := by
  classical
  set G := ((F ×ˢ (Finset.univ : Finset (Finset (Fin N_t)))).image
    (fun pS ↦ auxShift e q pS.1 pS.2)).erase 0
  set k₀ := tupleNatDeg q
  have hq_ne : q ≠ 0 := (hF q hqF).1
  have hq_pos : 0 < k₀ := tupleNatDeg_pos_of_ne_zero (hF q hqF).2 hq_ne
  refine isDershowitzMannaLT_of_count_lt (k₀ := k₀) ?_ ?_
  · rw [polyWeight_count_eq_card_leadVecs, polyWeight_count_eq_card_leadVecs]
    have hq_mem : coeffTuple q k₀ ∈ leadVecs F k₀ := by
      simp only [leadVecs, Finset.mem_image, Finset.mem_filter]
      exact ⟨q, ⟨hqF, hq_ne, rfl⟩, rfl⟩
    let φ : (Fin ℓ → ℤ) → (Fin ℓ' → ℤ) := fun v ↦ liftInl e (v - coeffTuple q k₀)
    have hφ_inj : Function.Injective φ :=
      (liftInl_injective e).comp (sub_left_injective)
    have hsub : leadVecs G k₀ ⊆ ((leadVecs F k₀).erase (coeffTuple q k₀)).image φ := by
      intro w hw
      simp only [leadVecs, Finset.mem_image, Finset.mem_filter] at hw
      rcases hw with ⟨g, ⟨hgG, hg_ne, hg_deg⟩, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hgG).2 with ⟨⟨p, S⟩, hpS, rfl⟩
      have hpF : p ∈ F := (Finset.mem_product.mp hpS).1
      have hp_ne : p ≠ 0 := (hF p hpF).1
      have hp_deg_eq : tupleNatDeg p = k₀ := by
        rcases lt_or_eq_of_le (hq_min p hpF) with hlt | heq
        · have hdeg := (auxShift_of_gt e S hlt hp_ne).1
          dsimp only at hg_deg
          omega
        · exact heq.symm
      have hshift := auxShift_of_eq e S hq_pos hp_deg_eq
      refine Finset.mem_image.mpr ⟨coeffTuple p k₀, Finset.mem_erase.mpr ⟨?_, ?_⟩, hshift.2.symm⟩
      · intro hpeq
        have hzero : coeffTuple (auxShift e q p S) k₀ = 0 := by
          rw [hshift.2, hpeq, sub_self]
          funext u; simp [liftInl]; cases e.symm u <;> rfl
        exact coeffTuple_tupleNatDeg_ne_zero hg_ne (hg_deg.symm ▸ hzero)
      · simp only [leadVecs, Finset.mem_image, Finset.mem_filter]
        exact ⟨p, ⟨hpF, hp_ne, hp_deg_eq⟩, rfl⟩
    have hcard_le : (leadVecs G k₀).card ≤ ((leadVecs F k₀).erase (coeffTuple q k₀)).card := by
      calc (leadVecs G k₀).card
          ≤ (((leadVecs F k₀).erase (coeffTuple q k₀)).image φ).card := Finset.card_le_card hsub
        _ = ((leadVecs F k₀).erase (coeffTuple q k₀)).card :=
            Finset.card_image_of_injective _ hφ_inj
    exact lt_of_le_of_lt hcard_le (Finset.card_erase_lt_of_mem hq_mem)
  · intro k hk
    rw [polyWeight_count_eq_card_leadVecs, polyWeight_count_eq_card_leadVecs]
    have hsub : leadVecs G k ⊆ (leadVecs F k).image (liftInl e) := by
      intro w hw
      simp only [leadVecs, Finset.mem_image, Finset.mem_filter] at hw
      rcases hw with ⟨g, ⟨hgG, -, hg_deg⟩, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hgG).2 with ⟨⟨p, S⟩, hpS, rfl⟩
      have hpF : p ∈ F := (Finset.mem_product.mp hpS).1
      have hp_ne : p ≠ 0 := (hF p hpF).1
      rcases lt_or_eq_of_le (hq_min p hpF) with hlt | heq
      · have ⟨hdeg, hcoeff⟩ := auxShift_of_gt e S hlt hp_ne
        dsimp only at hg_deg
        have hp_deg : tupleNatDeg p = k := hdeg.symm.trans hg_deg
        refine Finset.mem_image.mpr ⟨coeffTuple p k, ?_, ?_⟩
        · simp only [leadVecs, Finset.mem_image, Finset.mem_filter]
          exact ⟨p, ⟨hpF, hp_ne, hp_deg⟩, rfl⟩
        · rw [← hp_deg, ← hcoeff, hp_deg]
      · have hle := (auxShift_of_eq e S hq_pos heq.symm).1
        dsimp only at hg_deg
        omega
    calc (leadVecs G k).card
        ≤ ((leadVecs F k).image (liftInl e)).card := Finset.card_le_card hsub
      _ = (leadVecs F k).card := Finset.card_image_of_injective _ (liftInl_injective e)

private def auxProj {ℓ ℓ' N_t d : ℕ}
    (e : Fin ℓ ⊕ (Finset (Fin N_t) × Fin d × Fin ℓ) ≃ Fin ℓ')
    (x₂ : Fin N_t → ℤ) (z : Fin ℓ' → ℤ) : Fin ℓ → ℤ :=
  fun j ↦ z (e (Sum.inl j)) +
    ∑ S : Finset (Fin N_t), ∑ k : Fin d, (∑ u ∈ S, x₂ u) ^ (k.1 + 1) * z (e (Sum.inr (S, k, j)))

private lemma auxProj_shift_eval {ℓ ℓ' N_t d : ℕ}
    (e : Fin ℓ ⊕ (Finset (Fin N_t) × Fin d × Fin ℓ) ≃ Fin ℓ')
    {q p : Fin ℓ → Polynomial ℤ} (hp0 : IsZeroConst p) (hpd : tupleNatDeg p ≤ d)
    (x₂ : Fin N_t → ℤ) (z : Fin ℓ' → ℤ) (S₀ : Finset (Fin N_t)) (y : ℤ) :
    auxProj e x₂ (z + evalTuple (auxShift e q p S₀) y) =
      auxProj e x₂ z + evalTuple p (y + ∑ u ∈ S₀, x₂ u) -
        evalTuple p (∑ u ∈ S₀, x₂ u) - evalTuple q y := by
  classical
  funext j
  simp only [auxProj, Pi.add_apply, Pi.sub_apply, evalTuple]
  have hinl : (auxShift e q p S₀ (e (Sum.inl j))).eval y = (p j).eval y - (q j).eval y := by
    simp [auxShift]
  have hinr : ∀ (S : Finset (Fin N_t)) (k : Fin d),
      (auxShift e q p S₀ (e (Sum.inr (S, k, j)))).eval y =
        if S = S₀ then (tayPoly d (p j) (k.1 + 1)).eval y else 0 := by
    intro S k
    simp only [auxShift, Equiv.symm_apply_apply]
    split_ifs <;> simp
  have hsum_add :
      (∑ S : Finset (Fin N_t), ∑ k : Fin d,
        (∑ u ∈ S, x₂ u) ^ (k.1 + 1) *
          (z (e (Sum.inr (S, k, j))) + (auxShift e q p S₀ (e (Sum.inr (S, k, j)))).eval y)) =
      (∑ S : Finset (Fin N_t), ∑ k : Fin d,
        (∑ u ∈ S, x₂ u) ^ (k.1 + 1) * z (e (Sum.inr (S, k, j)))) +
      (∑ k : Fin d, (∑ u ∈ S₀, x₂ u) ^ (k.1 + 1) * (tayPoly d (p j) (k.1 + 1)).eval y) := by
    have hsplit : ∀ S : Finset (Fin N_t),
        (∑ k : Fin d, (∑ u ∈ S, x₂ u) ^ (k.1 + 1) *
          (z (e (Sum.inr (S, k, j))) + (auxShift e q p S₀ (e (Sum.inr (S, k, j)))).eval y)) =
        (∑ k : Fin d, (∑ u ∈ S, x₂ u) ^ (k.1 + 1) * z (e (Sum.inr (S, k, j)))) +
        (if S = S₀ then
          ∑ k : Fin d, (∑ u ∈ S₀, x₂ u) ^ (k.1 + 1) * (tayPoly d (p j) (k.1 + 1)).eval y
        else 0) := by
      intro S
      simp_rw [mul_add, Finset.sum_add_distrib, hinr]
      congr 1
      by_cases hS : S = S₀
      · subst hS; simp
      · simp [hS]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  rw [hinl, hsum_add]
  have htay := tayPoly_eval_shift (hp0 j) (le_trans (natDegree_le_tupleNatDeg p j) hpd)
    y (∑ u ∈ S₀, x₂ u)
  omega

private lemma fin_snoc_injective {α : Type*} {t : ℕ} {f : Fin t → α} {x : α}
    (hf : Function.Injective f) (hx : ∀ i, f i ≠ x) :
    Function.Injective (Fin.snoc f x) := by
  intro k₁ k₂
  refine Fin.lastCases ?_ ?_ k₁ <;> refine Fin.lastCases ?_ ?_ k₂
  · intro _; rfl
  · intro i h
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
    exact absurd h.symm (hx i)
  · intro i h
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
    exact absurd h (hx i)
  · intro i₁ i₂ h
    simp only [Fin.snoc_castSucc] at h
    exact congrArg Fin.castSucc (hf h)

private lemma ipr_color_focusing_induction.{u} {ℓ : ℕ}
    {F : Finset (Fin ℓ → Polynomial ℤ)}
    (hF : ∀ p ∈ F, p ≠ 0 ∧ IsZeroConst p)
    {q : Fin ℓ → Polynomial ℤ} (hqF : q ∈ F)
    (hq_min : ∀ p ∈ F, tupleNatDeg q ≤ tupleNatDeg p)
    {κ : Type u} [Finite κ]
    (hIH : ∀ (ℓ' : ℕ) (G : Finset (Fin ℓ' → Polynomial ℤ)),
      Multiset.IsDershowitzMannaLT (polyWeight G) (polyWeight F) →
      (∀ g ∈ G, g ≠ 0 ∧ IsZeroConst g) →
      ∀ (κ' : Type u) [Finite κ'],
        ∃ (N M : ℕ) (val : (Fin N → ℤ) → Fin M → (Fin ℓ' → ℤ)),
          1 ≤ N ∧ 1 ≤ M ∧ ∀ (x : Fin N → ℤ) (C : (Fin ℓ' → ℤ) → κ'),
            ∃ (m₀ : Fin M) (H : Finset (Fin N)) (col : κ'),
              H.Nonempty ∧ C (val x m₀) = col ∧
              ∀ g ∈ G, C (val x m₀ + evalTuple g (∑ i ∈ H, x i)) = col)
    (t : ℕ) :
    ∃ (N M : ℕ) (val : (Fin N → ℤ) → Fin M → (Fin ℓ → ℤ)),
      1 ≤ N ∧ 1 ≤ M ∧ ∀ (x : Fin N → ℤ) (c : (Fin ℓ → ℤ) → κ),
        (∃ (m₀ : Fin M) (H : Finset (Fin N)) (col : κ),
          H.Nonempty ∧ c (val x m₀) = col ∧
          ∀ p ∈ F, c (val x m₀ + evalTuple p (∑ i ∈ H, x i)) = col) ∨
        (∃ (m₀ : Fin M) (H : Fin t → Finset (Fin N)) (cols : Fin t → κ),
          (∀ i, (H i).Nonempty) ∧ Function.Injective cols ∧
          ∀ i, ∀ p ∈ F, c (val x m₀ + evalTuple p (∑ u ∈ H i, x u)) = cols i) := by
  classical
  induction t with
  | zero =>
    exact ⟨1, 1, fun _ _ ↦ 0, le_rfl, le_rfl, fun _ _ ↦
      Or.inr ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  | succ t ih =>
    obtain ⟨N_t, M_t, val_t, hN_t, hM_t, hFocus_t⟩ := ih
    let d : ℕ := F.sup tupleNatDeg
    have hd : ∀ p ∈ F, tupleNatDeg p ≤ d := fun p hp ↦ Finset.le_sup hp
    let Aux := Finset (Fin N_t) × Fin d × Fin ℓ
    let ℓ' : ℕ := Fintype.card (Fin ℓ ⊕ Aux)
    let e : Fin ℓ ⊕ Aux ≃ Fin ℓ' := Fintype.equivFin (Fin ℓ ⊕ Aux)
    let G_t : Finset (Fin ℓ' → Polynomial ℤ) :=
      ((F ×ˢ (Finset.univ : Finset (Finset (Fin N_t)))).image
        (fun pS ↦ auxShift e q pS.1 pS.2)).erase 0
    have hG_wf : Multiset.IsDershowitzMannaLT (polyWeight G_t) (polyWeight F) :=
      polyWeight_auxShift_lt e hF hqF hq_min
    have hG_zero : ∀ g ∈ G_t, g ≠ 0 ∧ IsZeroConst g := by
      intro g hg
      refine ⟨(Finset.mem_erase.mp hg).1, ?_⟩
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hg).2 with ⟨⟨p, S⟩, hpS, rfl⟩
      exact auxShift_isZeroConst e (hF q hqF).2 (hF p (Finset.mem_product.mp hpS).1).2 S
    let Idx_t := Fin M_t × Option (↥F × Finset (Fin N_t))
    let pt_t : (Fin N_t → ℤ) → Idx_t → (Fin ℓ → ℤ) := fun x₂ idx ↦
      match idx.2 with
      | none => val_t x₂ idx.1
      | some (p, S) => val_t x₂ idx.1 + evalTuple p.1 (∑ u ∈ S, x₂ u)
    have _ : Finite (Idx_t → κ) := Pi.finite
    obtain ⟨N_G, M_G, val_G, hN_G, hM_G, hG_ramsey⟩ := hIH ℓ' G_t hG_wf hG_zero (Idx_t → κ)
    let BaseIdx := Fin M_G × Fin M_t × Finset (Fin N_G)
    let M_new : ℕ := Fintype.card BaseIdx
    let eM : BaseIdx ≃ Fin M_new := Fintype.equivFin BaseIdx
    have hM_new : 1 ≤ M_new := by
      have : Nonempty BaseIdx := ⟨(⟨0, hM_G⟩, ⟨0, hM_t⟩, ∅)⟩
      exact Fintype.card_pos
    let val_new : (Fin (N_G + N_t) → ℤ) → Fin M_new → (Fin ℓ → ℤ) := fun x m ↦
      let x₁ : Fin N_G → ℤ := fun v ↦ x (Fin.castAdd N_t v)
      let x₂ : Fin N_t → ℤ := fun u ↦ x (Fin.natAdd N_G u)
      let (mG, mT, H₁) := eM.symm m
      auxProj e x₂ (val_G x₁ mG) + val_t x₂ mT - evalTuple q (∑ v ∈ H₁, x₁ v)
    refine ⟨N_G + N_t, M_new, val_new, by omega, hM_new, fun x c ↦ ?_⟩
    let x₁ : Fin N_G → ℤ := fun v ↦ x (Fin.castAdd N_t v)
    let x₂ : Fin N_t → ℤ := fun u ↦ x (Fin.natAdd N_G u)
    let C : (Fin ℓ' → ℤ) → (Idx_t → κ) := fun z idx ↦ c (auxProj e x₂ z + pt_t x₂ idx)
    obtain ⟨mG, H₁, colC, hH₁_ne, hCb, hCg⟩ := hG_ramsey x₁ C
    let b : Fin ℓ → ℤ := auxProj e x₂ (val_G x₁ mG)
    let y : ℤ := ∑ v ∈ H₁, x₁ v
    have hShiftEq : ∀ p ∈ F, ∀ (S₀ : Finset (Fin N_t)) (idx : Idx_t),
        c (b + evalTuple p (y + ∑ u ∈ S₀, x₂ u) - evalTuple p (∑ u ∈ S₀, x₂ u) -
          evalTuple q y + pt_t x₂ idx) = c (b + pt_t x₂ idx) := by
      intro p hp S₀ idx
      have heval := auxProj_shift_eval (q := q) e (hF p hp).2 (hd p hp) x₂ (val_G x₁ mG) S₀ y
      have harg : b + evalTuple p (y + ∑ u ∈ S₀, x₂ u) - evalTuple p (∑ u ∈ S₀, x₂ u) -
          evalTuple q y + pt_t x₂ idx =
          auxProj e x₂ (val_G x₁ mG + evalTuple (auxShift e q p S₀) y) + pt_t x₂ idx := by
        rw [heval]
      rw [harg]
      by_cases h0 : auxShift e q p S₀ = 0
      · have hev0 : evalTuple (auxShift e q p S₀) y = 0 := by funext u; simp [evalTuple, h0]
        rw [hev0, add_zero]
      · have hmem : auxShift e q p S₀ ∈ G_t :=
          Finset.mem_erase.mpr ⟨h0, Finset.mem_image.mpr
            ⟨(p, S₀), Finset.mem_product.mpr ⟨hp, Finset.mem_univ S₀⟩, rfl⟩⟩
        exact congrFun ((hCg _ hmem).trans hCb.symm) idx
    have hval_empty : ∀ mT : Fin M_t,
        val_new x (eM (mG, mT, ∅)) = b + val_t x₂ mT := by
      intro mT
      have hq0 : evalTuple q 0 = 0 := funext fun j ↦ (hF q hqF).2 j
      simp [val_new, b, x₁, x₂, hq0]
    let embR : Fin N_t ↪ Fin (N_G + N_t) := ⟨Fin.natAdd N_G, Fin.natAdd_injective N_t N_G⟩
    let embL : Fin N_G ↪ Fin (N_G + N_t) := ⟨Fin.castAdd N_t, Fin.castAdd_injective N_G N_t⟩
    rcases hFocus_t x₂ (fun w ↦ c (b + w)) with
      ⟨mT, H₂, col, hH₂_ne, hca', hcp⟩ |
      ⟨mT, H₂, cols, hH₂_ne, hcols_inj, hcs⟩
    · refine Or.inl ⟨eM (mG, mT, ∅), H₂.map embR, col, hH₂_ne.map, ?_, ?_⟩
      · rwa [hval_empty mT]
      · intro p hp
        rw [hval_empty mT, Finset.sum_map]
        simpa [add_assoc, embR, x₂] using hcp p hp
    · by_cases hhit : ∃ i : Fin t, cols i = c (b + val_t x₂ mT)
      · obtain ⟨i, hi⟩ := hhit
        refine Or.inl ⟨eM (mG, mT, ∅), (H₂ i).map embR, c (b + val_t x₂ mT),
          (hH₂_ne i).map, ?_, ?_⟩
        · rw [hval_empty mT]
        · intro p hp
          rw [hval_empty mT, Finset.sum_map]
          simpa [add_assoc, embR, x₂, hi] using hcs i p hp
      · push Not at hhit
        let m_new : Fin M_new := eM (mG, mT, H₁)
        have hval_H₁ : val_new x m_new = b + val_t x₂ mT - evalTuple q y := by
          simp [m_new, val_new, b, y, x₁, x₂]
        let H_new : Fin (t + 1) → Finset (Fin (N_G + N_t)) :=
          Fin.snoc (fun i ↦ H₁.map embL ∪ (H₂ i).map embR) (H₁.map embL)
        let cols_new : Fin (t + 1) → κ := Fin.snoc cols (c (b + val_t x₂ mT))
        refine Or.inr ⟨m_new, H_new, cols_new, ?_, fin_snoc_injective hcols_inj hhit, ?_⟩
        · refine Fin.lastCases (by simp [H_new, hH₁_ne.map]) fun i ↦ ?_
          simp only [H_new, Fin.snoc_castSucc]; exact hH₁_ne.map.mono Finset.subset_union_left
        · intro k p hp
          refine Fin.lastCases ?_ ?_ k
          · simp only [H_new, cols_new, Fin.snoc_last]
            rw [hval_H₁, Finset.sum_map]
            have hp0 : ∀ j, (p j).eval 0 = 0 := (hF p hp).2
            have hpt : b + val_t x₂ mT - evalTuple q y + evalTuple p y =
                b + evalTuple p (y + ∑ u ∈ (∅ : Finset (Fin N_t)), x₂ u) -
                  evalTuple p (∑ u ∈ (∅ : Finset (Fin N_t)), x₂ u) - evalTuple q y +
                  pt_t x₂ (mT, none) := by
              funext j
              simp only [pt_t, Pi.add_apply, Pi.sub_apply, Finset.sum_empty, add_zero,
                evalTuple, hp0]; omega
            change c (b + val_t x₂ mT - evalTuple q y + evalTuple p y) = c (b + val_t x₂ mT)
            rw [hpt]; exact hShiftEq p hp ∅ (mT, none)
          · intro i
            simp only [H_new, cols_new, Fin.snoc_castSucc]
            have hdisj : Disjoint (H₁.map embL) ((H₂ i).map embR) := by
              rw [Finset.disjoint_left]; intro w hwL hwR
              rcases Finset.mem_map.mp hwL with ⟨v, -, rfl⟩
              rcases Finset.mem_map.mp hwR with ⟨u, -, heq⟩
              have hval := congrArg Fin.val heq
              simp only [embL, embR, Function.Embedding.coeFn_mk, Fin.val_natAdd,
                Fin.val_castAdd] at hval; have := v.2; omega
            have hsum_union : ∑ w ∈ H₁.map embL ∪ (H₂ i).map embR, x w =
                y + ∑ u ∈ H₂ i, x₂ u := by
              rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl
            rw [hval_H₁, hsum_union]
            let idx_i : Idx_t := (mT, some (⟨p, hp⟩, H₂ i))
            have hpt : b + val_t x₂ mT - evalTuple q y + evalTuple p (y + ∑ u ∈ H₂ i, x₂ u) =
                b + evalTuple p (y + ∑ u ∈ H₂ i, x₂ u) - evalTuple p (∑ u ∈ H₂ i, x₂ u) -
                  evalTuple q y + pt_t x₂ idx_i := by
              funext j; simp only [idx_i, pt_t, Pi.add_apply, Pi.sub_apply]; omega
            rw [hpt, hShiftEq p hp (H₂ i) idx_i]; exact hcs i p hp

private lemma exists_ipr_template_nonzero.{u} {ℓ : ℕ}
    (F : Finset (Fin ℓ → Polynomial ℤ))
    (hF : ∀ p ∈ F, p ≠ 0 ∧ IsZeroConst p)
    (κ : Type u) [Finite κ] :
    ∃ (N M : ℕ) (val : (Fin N → ℤ) → Fin M → (Fin ℓ → ℤ)),
      1 ≤ N ∧ 1 ≤ M ∧ ∀ (x : Fin N → ℤ) (c : (Fin ℓ → ℤ) → κ),
        ∃ (m₀ : Fin M) (H : Finset (Fin N)) (col : κ),
          H.Nonempty ∧ c (val x m₀) = col ∧
          ∀ p ∈ F, c (val x m₀ + evalTuple p (∑ i ∈ H, x i)) = col := by
  classical
  let P : Multiset ℕ → Prop := fun w ↦
    ∀ (ℓ₀ : ℕ) (F₀ : Finset (Fin ℓ₀ → Polynomial ℤ)),
      polyWeight F₀ = w → (∀ p ∈ F₀, p ≠ 0 ∧ IsZeroConst p) →
      ∀ (κ' : Type u) [Finite κ'],
        ∃ (N M : ℕ) (val : (Fin N → ℤ) → Fin M → (Fin ℓ₀ → ℤ)),
          1 ≤ N ∧ 1 ≤ M ∧ ∀ (x : Fin N → ℤ) (c : (Fin ℓ₀ → ℤ) → κ'),
            ∃ (m₀ : Fin M) (H : Finset (Fin N)) (col : κ'),
              H.Nonempty ∧ c (val x m₀) = col ∧
              ∀ p ∈ F₀, c (val x m₀ + evalTuple p (∑ i ∈ H, x i)) = col
  have hmain : ∀ w, P w := by
    intro w
    refine Multiset.wellFounded_isDershowitzMannaLT.induction (C := P) w ?_
    intro w ih ℓ₀ F₀ rfl hF₀ κ' _
    rcases F₀.eq_empty_or_nonempty with rfl | hne
    · refine ⟨1, 1, fun _ _ ↦ 0, le_rfl, le_rfl,
        fun _ c ↦ ⟨0, {0}, c 0, Finset.singleton_nonempty 0, rfl, ?_⟩⟩
      intro p hp
      exact absurd hp (Finset.notMem_empty p)
    · obtain ⟨q, hqF, hq_min⟩ := Finset.exists_min_image F₀ tupleNatDeg hne
      let _ : Fintype κ' := Fintype.ofFinite κ'
      obtain ⟨N, M, val, hN, hM, hFocus⟩ :=
        ipr_color_focusing_induction (κ := κ') hF₀ hqF hq_min
          (fun ℓ' G hG_lt hG_zero κ'' _ ↦ ih (polyWeight G) hG_lt ℓ' G rfl hG_zero κ'')
          (Fintype.card κ' + 1)
      refine ⟨N, M, val, hN, hM, fun x c ↦ ?_⟩
      rcases hFocus x c with hWin | ⟨_, _, cols, _, hcols_inj, _⟩
      · exact hWin
      · have hle := Fintype.card_le_of_injective cols hcols_inj
        rw [Fintype.card_fin] at hle
        omega
  exact hmain (polyWeight F) ℓ F rfl hF κ

private lemma exists_ipr_template.{u} {ℓ : ℕ}
    (F : Finset (Fin ℓ → Polynomial ℤ))
    (hF : ∀ p ∈ F, ∀ j, (p j).eval 0 = 0)
    (κ : Type u) [Finite κ] :
    ∃ (N M : ℕ) (val : (Fin N → ℤ) → Fin M → (Fin ℓ → ℤ)),
      1 ≤ N ∧ 1 ≤ M ∧ ∀ (x : Fin N → ℤ) (c : (Fin ℓ → ℤ) → κ),
        ∃ (m₀ : Fin M) (H : Finset (Fin N)) (col : κ),
          H.Nonempty ∧ c (val x m₀) = col ∧
          ∀ p ∈ F, c (val x m₀ + evalTuple p (∑ i ∈ H, x i)) = col := by
  classical
  have hF0 : ∀ p ∈ F.erase 0, p ≠ 0 ∧ IsZeroConst p := fun p hp ↦
    ⟨(Finset.mem_erase.mp hp).1, hF p (Finset.mem_erase.mp hp).2⟩
  obtain ⟨N, M, val, hN, hM, hmono⟩ := exists_ipr_template_nonzero (F.erase 0) hF0 κ
  refine ⟨N, M, val, hN, hM, fun x c ↦ ?_⟩
  obtain ⟨m₀, H, col, hH, hca, hcp⟩ := hmono x c
  refine ⟨m₀, H, col, hH, hca, fun p hp ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    have hev0 : evalTuple (0 : Fin ℓ → Polynomial ℤ) (∑ i ∈ H, x i) = 0 :=
      funext fun _ ↦ by simp [evalTuple]
    simpa [hev0] using hca
  · exact hcp p (Finset.mem_erase.mpr ⟨hp0, hp⟩)

/-- **Walters' multidimensional $\mathrm{IP}_N$ integer polynomial van der Waerden theorem**:
for every finite color type `κ`, dimension `ℓ`, and finite family `F` of zero-constant integer
polynomial tuples `Fin ℓ → ℤ[X]`, there exists a uniform bound `N ≥ 1` such that for every
`x : Fin N → ℤ` and every coloring `c : (Fin ℓ → ℤ) → κ`, there exist a basepoint `a : Fin ℓ → ℤ`,
a nonempty subset `H ⊆ Fin N`, and a color `col : κ` such that `c a = col` and
`c (a + p(∑ i ∈ H, x i)) = col` for all `p ∈ F`. -/
theorem exists_ipr_mono_poly_int_pi {κ : Type*} [Finite κ] {ℓ : ℕ}
    (F : Finset (Fin ℓ → Polynomial ℤ))
    (hF : ∀ p ∈ F, ∀ j, (p j).eval 0 = 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (x : Fin N → ℤ) (c : (Fin ℓ → ℤ) → κ),
      ∃ (a : Fin ℓ → ℤ) (H : Finset (Fin N)) (col : κ),
        H.Nonempty ∧ c a = col ∧
        ∀ p ∈ F, c (fun j ↦ a j + (p j).eval (∑ i ∈ H, x i)) = col := by
  obtain ⟨N, _, val, hN, _, hmono⟩ := exists_ipr_template F hF κ
  refine ⟨N, hN, fun x c ↦ ?_⟩
  obtain ⟨m₀, H, col, hH, hca, hcp⟩ := hmono x c
  exact ⟨val x m₀, H, col, hH, hca, hcp⟩

/-- **One-dimensional $\mathrm{IP}_N$ integer polynomial van der Waerden theorem**:
for every finite color type `κ` and finite family `F` of zero-constant integer polynomials
`ℤ[X]`, there exists `N ≥ 1` such that for every `x : Fin N → ℤ` and coloring `c : ℤ → κ`, there
exist `a : ℤ`, nonempty `H ⊆ Fin N`, and `col : κ` with `c a = col` and
`c (a + p.eval (∑ i ∈ H, x i)) = col` for all `p ∈ F`. -/
theorem exists_ipr_mono_poly_int {κ : Type*} [Finite κ]
    (F : Finset (Polynomial ℤ))
    (hF : ∀ p ∈ F, p.eval 0 = 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (x : Fin N → ℤ) (c : ℤ → κ),
      ∃ (a : ℤ) (H : Finset (Fin N)) (col : κ),
        H.Nonempty ∧ c a = col ∧
        ∀ p ∈ F, c (a + p.eval (∑ i ∈ H, x i)) = col := by
  classical
  let F' : Finset (Fin 1 → Polynomial ℤ) := F.image (fun p _ ↦ p)
  have hF' : ∀ q ∈ F', ∀ j : Fin 1, (q j).eval 0 = 0 := by
    intro q hq _
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact hF p hp
  obtain ⟨N, hN, hmono⟩ := exists_ipr_mono_poly_int_pi (κ := κ) F' hF'
  refine ⟨N, hN, fun x c ↦ ?_⟩
  obtain ⟨a, H, col, hH, hca, hcp⟩ := hmono x (fun v ↦ c (v 0))
  exact ⟨a 0, H, col, hH, hca, fun p hp ↦ hcp (fun _ ↦ p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩

end Combinatorics

/-! ### 3. `IP_n*` rational polynomial van der Waerden theorem on piecewise syndetic sets -/

namespace Set

open scoped PaperLib.UltrafilterSemigroup

/-- The *rational polynomial shift preimage* $A - p(d)$ in `ℕ+`: the set of positive integers
`a : ℕ+` for which there exists `b ∈ A` satisfying `(b : ℚ) = (a : ℚ) + p.eval (d : ℚ)`. -/
@[expose] def ratPolyShiftPreimage (p : Polynomial ℚ) (d : ℕ+) (A : Set ℕ+) : Set ℕ+ :=
  {a : ℕ+ | ∃ b ∈ A, (b : ℚ) = (a : ℚ) + p.eval (d : ℚ)}

/-- Definitional unfolding of `Set.ratPolyShiftPreimage`. -/
theorem ratPolyShiftPreimage_def (p : Polynomial ℚ) (d : ℕ+) (A : Set ℕ+) :
    ratPolyShiftPreimage p d A =
      {a : ℕ+ | ∃ b ∈ A, (b : ℚ) = (a : ℚ) + p.eval (d : ℚ)} := rfl

/-- Membership characterization for `Set.ratPolyShiftPreimage`. -/
@[simp, grind =] theorem mem_ratPolyShiftPreimage_iff {p : Polynomial ℚ} {d a : ℕ+} {A : Set ℕ+} :
    a ∈ ratPolyShiftPreimage p d A ↔ ∃ b ∈ A, (b : ℚ) = (a : ℚ) + p.eval (d : ℚ) := Iff.rfl

/-- Shifting by the zero polynomial leaves any subset `A : Set ℕ+` unchanged. -/
@[simp] theorem ratPolyShiftPreimage_zero (d : ℕ+) (A : Set ℕ+) :
    ratPolyShiftPreimage 0 d A = A := by
  ext a
  simp only [mem_ratPolyShiftPreimage_iff, Polynomial.eval_zero, add_zero]
  constructor
  · rintro ⟨b, hb, heq⟩
    have hnat : (b : ℕ) = (a : ℕ) := Nat.cast_injective heq
    exact (PNat.eq hnat) ▸ hb
  · intro ha
    exact ⟨a, ha, rfl⟩

/-- For linear monomials `m * X` (`m : ℕ+`), `Set.ratPolyShiftPreimage` coincides with the
additive left-translation preimage `Set.leftAddPreimageSet (m * d) A`. -/
theorem ratPolyShiftPreimage_C_natCast_mul_X (m d : ℕ+) (A : Set ℕ+) :
    ratPolyShiftPreimage (Polynomial.C ((m : ℕ) : ℚ) * Polynomial.X) d A =
      leftAddPreimageSet (m * d) A := by
  ext a
  simp only [mem_ratPolyShiftPreimage_iff, mem_leftAddPreimageSet_iff, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  constructor
  · rintro ⟨b, hb, heq⟩
    have hcast : ((m * d + a : ℕ+) : ℚ) = (a : ℚ) + (m : ℚ) * (d : ℚ) := by
      simp [PNat.add_coe, PNat.mul_coe, add_comm]
    have hba : b = m * d + a := PNat.eq (Nat.cast_injective (heq.trans hcast.symm))
    exact hba ▸ hb
  · intro hmem
    refine ⟨m * d + a, hmem, ?_⟩
    simp [PNat.add_coe, PNat.mul_coe, add_comm]

private noncomputable def intScaledPoly (D : ℕ) (p : Polynomial ℚ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc 1 p.natDegree,
    Polynomial.monomial k ((p.coeff k).num * ((D ^ k / (p.coeff k).den : ℕ) : ℤ))

private lemma intScaledPoly_eval_zero (D : ℕ) (p : Polynomial ℚ) :
    (intScaledPoly D p).eval 0 = 0 := by
  rw [intScaledPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  simp [Polynomial.eval_monomial, zero_pow hk0]

private lemma intScaledPoly_eval_cast {D : ℕ} {p : Polynomial ℚ} (hp0 : p.eval 0 = 0)
    (hdvd : ∀ k ∈ Finset.Icc 1 p.natDegree, (p.coeff k).den ∣ D ^ k) (z : ℤ) :
    (((intScaledPoly D p).eval z : ℤ) : ℚ) = p.eval ((D : ℚ) * (z : ℚ)) := by
  rw [intScaledPoly, Polynomial.eval_finsetSum, Int.cast_sum, Polynomial.eval_eq_sum_range]
  have hrng : Finset.range (p.natDegree + 1) = insert 0 (Finset.Icc 1 p.natDegree) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 p.natDegree := by simp
  have hc0 : p.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hp0
  rw [hrng, Finset.sum_insert h0_not, hc0, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Polynomial.eval_monomial]
  push_cast
  have hden_ne : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).den_ne_zero
  have hnum : ((p.coeff k).num : ℚ) = p.coeff k * ((p.coeff k).den : ℚ) := by
    have hdiv := (p.coeff k).num_div_den
    exact ((eq_div_iff hden_ne).mp hdiv.symm).symm
  have hq : ((D ^ k / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) = (D : ℚ) ^ k := by
    exact_mod_cast Nat.div_mul_cancel (hdvd k hk)
  calc ((p.coeff k).num : ℚ) * ((D ^ k / (p.coeff k).den : ℕ) : ℚ) * (z : ℚ) ^ k
      = p.coeff k *
          (((D ^ k / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ)) * (z : ℚ) ^ k := by
          rw [hnum]; ring
    _ = p.coeff k * (D : ℚ) ^ k * (z : ℚ) ^ k := by rw [hq]
    _ = p.coeff k * ((D : ℚ) * (z : ℚ)) ^ k := by rw [mul_pow, mul_assoc]

/-- **$\mathrm{IP}_n^*$ rational polynomial van der Waerden theorem on additively piecewise syndetic
sets**: for every additively piecewise syndetic subset `A ⊆ ℕ+` and every finite family
`P : Finset (Polynomial ℚ)` of rational polynomials satisfying `p.eval 0 = 0` (`p ∈ P`), there
exists `n : ℕ+` such that the set of steps `d : ℕ+` for which
`A ∩ ⋂ p ∈ P, ratPolyShiftPreimage p d A` is additively piecewise syndetic is an
$\mathrm{IP}_n^*$-set in `(ℕ+, +)`. -/
theorem IsAddPiecewiseSyndeticSet.exists_isIPrStar_ratPolyShiftPreimage
    {A : Set ℕ+} (hA : A.IsAddPiecewiseSyndeticSet)
    {P : Finset (Polynomial ℚ)} (hP : ∀ p ∈ P, p.eval 0 = 0) :
    ∃ n : ℕ+,
      ({d : ℕ+ | (A ∩ ⋂ p ∈ P, ratPolyShiftPreimage p d A).IsAddPiecewiseSyndeticSet}).IsIPrStar
        (n : ℕ) := by
  classical
  obtain ⟨G, hGne, hT⟩ := isAddPiecewiseSyndeticSet_iff.mp hA
  obtain ⟨L, hL, hLsub⟩ := PaperLib.Set.isAddThickSet_iff_exists_isMinimalLeftIdeal_subset.mp hT
  obtain ⟨u, huL⟩ := hL.nonempty
  have huK : ∀ b : ℕ+, (pure b : Ultrafilter ℕ+) + u ∈ AddSemigroup.minimalIdeal (Ultrafilter ℕ+) :=
    fun b ↦ hL.subset_minimalIdeal (hL.add_mem (pure b) huL)
  have hcovB : ∀ b : ℕ+, ∃ g : ↥G, leftAddPreimageSet (g.1 + b) A ∈ u := by
    intro b
    have hmem_add : (⋃ g ∈ G, leftAddPreimageSet g A) ∈ (pure b : Ultrafilter ℕ+) + u :=
      hLsub (hL.add_mem (pure b) huL)
    rw [Ultrafilter.mem_pure_add_iff] at hmem_add
    have hsub : leftAddPreimageSet b (⋃ g ∈ G, leftAddPreimageSet g A) ⊆
        ⋃ g ∈ G, leftAddPreimageSet (g + b) A := by
      intro x hx
      rw [mem_leftAddPreimageSet_iff, Set.mem_iUnion₂] at hx
      obtain ⟨g, hgG, hgx⟩ := hx
      rw [mem_leftAddPreimageSet_iff, ← add_assoc] at hgx
      exact Set.mem_iUnion₂.mpr ⟨g, hgG, mem_leftAddPreimageSet_iff.mpr hgx⟩
    obtain ⟨g, hgG, hgu⟩ :=
      (Ultrafilter.finite_biUnion_mem_iff G.finite_toSet).mp (Filter.mem_of_superset hmem_add hsub)
    exact ⟨⟨g, hgG⟩, hgu⟩
  choose colorB hcolorB using hcovB
  have hfin_prod_pos : ∀ (α : Type) (s : Finset α) (f : α → ℕ),
      (∀ a ∈ s, 0 < f a) → 0 < ∏ a ∈ s, f a := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact Nat.mul_pos (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
  let D_nat : ℕ := ∏ p ∈ P, ∏ k ∈ Finset.range (p.natDegree + 1), (p.coeff k).den
  have hD_pos : 0 < D_nat :=
    hfin_prod_pos (Polynomial ℚ) P _ fun p _ ↦
      hfin_prod_pos ℕ (Finset.range (p.natDegree + 1)) _ fun k _ ↦ (p.coeff k).den_pos
  let D : ℕ+ := ⟨D_nat, hD_pos⟩
  have hdvd_D : ∀ p ∈ P, ∀ k ∈ Finset.Icc 1 p.natDegree, (p.coeff k).den ∣ D_nat ^ k := by
    intro p hp k hk
    have hk_mem : k ∈ Finset.range (p.natDegree + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    have hd1 : (p.coeff k).den ∣ ∏ j ∈ Finset.range (p.natDegree + 1), (p.coeff j).den :=
      Finset.dvd_prod_of_mem _ hk_mem
    have hd2 : (∏ j ∈ Finset.range (p.natDegree + 1), (p.coeff j).den) ∣ D_nat :=
      Finset.dvd_prod_of_mem _ hp
    exact dvd_trans (dvd_trans hd1 hd2)
      (dvd_pow_self D_nat (by have := (Finset.mem_Icc.mp hk).1; omega))
  let F : Finset (Fin 1 → Polynomial ℤ) := P.image (fun p _ ↦ intScaledPoly D_nat p)
  have hF0 : ∀ q ∈ F, ∀ j : Fin 1, (q j).eval 0 = 0 := by
    intro q hq _
    rcases Finset.mem_image.mp hq with ⟨p, -, rfl⟩
    exact intScaledPoly_eval_zero D_nat p
  obtain ⟨N₀, M₀, val, hN₀, _, hmono⟩ := Combinatorics.exists_ipr_template F hF0 ↥G
  let n : ℕ+ := ⟨D_nat * N₀, Nat.mul_pos hD_pos hN₀⟩
  refine ⟨n, ?_⟩
  rintro B_ip ⟨w, hw⟩
  have hbound : ∀ (k : Fin N₀) (i : Fin D_nat), k.1 * D_nat + i.1 < (n : ℕ) := fun k i ↦ by
    calc k.1 * D_nat + i.1 < k.1 * D_nat + D_nat := by have := i.2; omega
      _ = (k.1 + 1) * D_nat := by ring
      _ ≤ N₀ * D_nat := Nat.mul_le_mul_right D_nat (Nat.succ_le_of_lt k.2)
      _ = D_nat * N₀ := Nat.mul_comm N₀ D_nat
  let embBlock : ∀ k : Fin N₀, Fin D_nat ↪ Fin (n : ℕ) := fun k ↦
    ⟨fun i ↦ ⟨k.1 * D_nat + i.1, hbound k i⟩,
      fun i₁ i₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hblock : ∀ k : Fin N₀, ∃ J : Finset (Fin D_nat), J.Nonempty ∧
      ∃ zp : ℕ+, ∑ i ∈ J, (w (embBlock k i) : ℕ) = D_nat * (zp : ℕ) := fun k ↦ by
    let wk : Fin D_nat → ℕ+ := fun i ↦ w (embBlock k i)
    obtain ⟨s, ⟨zp, _, rfl⟩, hsFS⟩ :=
      isIPrStar_pnat_smul_univ D (B := {s : ℕ+ | Hindman.FSFin wk s}) ⟨wk, fun _ hs ↦ hs⟩
    obtain ⟨J, hJne, hJsum⟩ := Hindman.fsFin_pnat_iff_exists_finsetSum.mp hsFS
    exact ⟨J, hJne, zp, hJsum⟩
  choose J hJne zp hJsum using hblock
  let z : Fin N₀ → ℤ := fun k ↦ ((zp k : ℕ) : ℤ)
  let Cand : Finset ℤ :=
    (Finset.univ : Finset (Fin M₀)).biUnion fun m ↦
      insert (val z m 0)
        ((Finset.univ : Finset (Finset (Fin N₀))).biUnion fun H ↦
          P.image fun p ↦ val z m 0 + (intScaledPoly D_nat p).eval (∑ k ∈ H, z k))
  let B_shift : ℤ := ((Cand.sup Int.natAbs + 1 : ℕ) : ℤ)
  have hB_pos : ∀ v ∈ Cand, 1 ≤ B_shift + v := fun v hv ↦ by
    have habs : |v| ≤ ((Cand.sup Int.natAbs : ℕ) : ℤ) := by
      simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr (Finset.le_sup (f := Int.natAbs) hv)
    have := (abs_le.mp habs).1; dsimp only [B_shift]; omega
  let g_def : ↥G := ⟨hGne.choose, hGne.choose_spec⟩
  let c : (Fin 1 → ℤ) → ↥G := fun v ↦
    if hv : 1 ≤ B_shift + v 0 then colorB ⟨(B_shift + v 0).toNat, by omega⟩ else g_def
  obtain ⟨m₀, H, gStar, hHne, hc_base, hc_shift⟩ := hmono z c
  have hbase_pos : 1 ≤ B_shift + val z m₀ 0 :=
    hB_pos _ (Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_univ m₀, Finset.mem_insert_self _ _⟩)
  let b_base : ℕ+ := ⟨(B_shift + val z m₀ 0).toNat, by omega⟩
  have hg_base : colorB b_base = gStar := by simpa [c, hbase_pos, b_base] using hc_base
  have hu_base : leftAddPreimageSet (gStar.1 + b_base) A ∈ u := hg_base ▸ hcolorB b_base
  let blockFinset : Fin N₀ → Finset (Fin (n : ℕ)) := fun k ↦ (J k).map (embBlock k)
  have hdisj_blocks : (H : Set (Fin N₀)).PairwiseDisjoint blockFinset := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro idx h₁ h₂
    rcases Finset.mem_map.mp h₁ with ⟨i₁, -, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨i₂, -, heq⟩
    have hval : k₂.1 * D_nat + i₂.1 = k₁.1 * D_nat + i₁.1 := congrArg Fin.val heq
    have hi₁ := i₁.2; have hi₂ := i₂.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt <;>
      { have hle := Nat.mul_le_mul_right D_nat (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at hle; omega }
  let H_full : Finset (Fin (n : ℕ)) := H.biUnion blockFinset
  have hH_full_ne : H_full.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := hHne; obtain ⟨i₀, hi₀⟩ := hJne k₀
    exact ⟨embBlock k₀ i₀, Finset.mem_biUnion.mpr ⟨k₀, hk₀, Finset.mem_map.mpr ⟨i₀, hi₀, rfl⟩⟩⟩
  let d : ℕ+ := ⟨∑ idx ∈ H_full, (w idx : ℕ), Finset.sum_pos (fun idx _ ↦ (w idx).2) hH_full_ne⟩
  have hd_FS : Hindman.FSFin w d :=
    Hindman.fsFin_pnat_iff_exists_finsetSum.mpr ⟨H_full, hH_full_ne, rfl⟩
  have hd_nat : (d : ℕ) = D_nat * ∑ k ∈ H, (zp k : ℕ) := by
    change ∑ idx ∈ H_full, (w idx : ℕ) = D_nat * ∑ k ∈ H, (zp k : ℕ)
    have hterm : ∀ k ∈ H, ∑ idx ∈ blockFinset k, (w idx : ℕ) = D_nat * (zp k : ℕ) := fun k _ ↦ by
      dsimp only [blockFinset]; rw [Finset.sum_map]; exact hJsum k
    rw [Finset.sum_biUnion hdisj_blocks, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hd_rat : ((d : ℕ) : ℚ) = (D_nat : ℚ) * ((∑ k ∈ H, z k : ℤ) : ℚ) := by
    have hz_sum : (∑ k ∈ H, z k : ℤ) = ((∑ k ∈ H, (zp k : ℕ) : ℕ) : ℤ) := by simp [z]
    rw [hz_sum]; exact_mod_cast hd_nat
  have hshift_u : ∀ p ∈ P,
      leftAddPreimageSet (gStar.1 + b_base) (ratPolyShiftPreimage p d A) ∈ u := by
    intro p hp
    let vp : ℤ := val z m₀ 0 + (intScaledPoly D_nat p).eval (∑ k ∈ H, z k)
    have hvp_pos : 1 ≤ B_shift + vp := hB_pos _
      (Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_univ m₀, Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨H, Finset.mem_univ H, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)⟩)
    let bp : ℕ+ := ⟨(B_shift + vp).toNat, by omega⟩
    have hc_p := hc_shift (fun _ ↦ intScaledPoly D_nat p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    have hg_p : colorB bp = gStar := by
      simpa [c, Combinatorics.evalTuple, vp, hvp_pos, bp] using hc_p
    refine Filter.mem_of_superset (hg_p ▸ hcolorB bp) fun x hx ↦ ?_
    rw [mem_leftAddPreimageSet_iff] at hx ⊢
    refine mem_ratPolyShiftPreimage_iff.mpr ⟨gStar.1 + bp + x, hx, ?_⟩
    have hbp_int : ((bp : ℕ) : ℤ) = B_shift + vp := Int.toNat_of_nonneg (by omega)
    have hbase_int : ((b_base : ℕ) : ℤ) = B_shift + val z m₀ 0 := Int.toNat_of_nonneg (by omega)
    have hdiff_int : ((bp : ℕ) : ℤ) = ((b_base : ℕ) : ℤ) +
        (intScaledPoly D_nat p).eval (∑ k ∈ H, z k) := by dsimp only [vp] at hbp_int; omega
    have heval_rat : p.eval ((d : ℕ) : ℚ) =
        (((intScaledPoly D_nat p).eval (∑ k ∈ H, z k) : ℤ) : ℚ) := by
      rw [hd_rat, ← intScaledPoly_eval_cast (hP p hp) (hdvd_D p hp) (∑ k ∈ H, z k)]
    have hbp_rat : ((bp : ℕ) : ℚ) = ((b_base : ℕ) : ℚ) + p.eval ((d : ℕ) : ℚ) := by
      rw [heval_rat]; exact_mod_cast hdiff_int
    simp only [PNat.add_coe, Nat.cast_add]; rw [hbp_rat]; ring
  have h_inter_u :
      leftAddPreimageSet (gStar.1 + b_base) (A ∩ ⋂ p ∈ P, ratPolyShiftPreimage p d A) ∈ u := by
    refine Filter.mem_of_superset
        (Filter.inter_mem hu_base ((Filter.biInter_finset_mem P).mpr hshift_u)) fun x hx ↦ ?_
    rw [mem_leftAddPreimageSet_iff]
    refine ⟨mem_leftAddPreimageSet_iff.mp hx.1, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
    have hx2 := hx.2; rw [Set.mem_iInter₂] at hx2; exact mem_leftAddPreimageSet_iff.mp (hx2 p hp)
  exact ⟨d, PaperLib.Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr
    ⟨(pure (gStar.1 + b_base) : Ultrafilter ℕ+) + u, huK (gStar.1 + b_base),
      Ultrafilter.mem_pure_add_iff.mpr h_inter_u⟩, hw d hd_FS⟩

/-- **Explicit finite-subset-sum corollary of the $\mathrm{IP}_n^*$ rational polynomial van der
Waerden theorem**: for every additively piecewise syndetic `A ⊆ ℕ+` and finite zero-constant family
`P : Finset (Polynomial ℚ)`, there exists `n : ℕ+` such that every `S : Finset ℕ+` with
`(n : ℕ) ≤ S.card` contains a nonempty subset `F ⊆ S` whose sum `d = ∑ s ∈ F, s` makes
`A ∩ ⋂ p ∈ P, ratPolyShiftPreimage p d A` additively piecewise syndetic. -/
theorem IsAddPiecewiseSyndeticSet.exists_finset_sum_ratPolyShiftPreimage
    {A : Set ℕ+} (hA : A.IsAddPiecewiseSyndeticSet)
    {P : Finset (Polynomial ℚ)} (hP : ∀ p ∈ P, p.eval 0 = 0) :
    ∃ n : ℕ+, ∀ S : Finset ℕ+, (n : ℕ) ≤ S.card →
      ∃ (F : Finset ℕ+) (hF : F.Nonempty), F ⊆ S ∧
        let d : ℕ+ := ⟨∑ s ∈ F, (s : ℕ), Finset.sum_pos (fun s _ ↦ s.2) hF⟩
        (A ∩ ⋂ p ∈ P, ratPolyShiftPreimage p d A).IsAddPiecewiseSyndeticSet := by
  classical
  obtain ⟨n, hn⟩ := hA.exists_isIPrStar_ratPolyShiftPreimage hP
  refine ⟨n, fun S hS ↦ ?_⟩
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  let w : Fin (n : ℕ) → ℕ+ := fun i ↦ (e (Fin.castLE hS i)).1
  have hw_inj : Function.Injective w := fun i₁ i₂ h ↦
    Fin.castLE_injective hS (e.injective (Subtype.ext h))
  obtain ⟨d, hd_ps, hd_FS⟩ :=
    hn (B := {d : ℕ+ | Hindman.FSFin w d}) ⟨w, fun _ hs ↦ hs⟩
  rw [Set.mem_ofPred_eq, Hindman.fsFin_pnat_iff_exists_finsetSum] at hd_FS
  obtain ⟨H, hH, hsum⟩ := hd_FS
  refine ⟨H.image w, hH.image w, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, -, rfl⟩
    exact (e (Fin.castLE hS i)).2
  · have hd_eq : (⟨∑ s ∈ H.image w, (s : ℕ),
        Finset.sum_pos (fun s _ ↦ s.2) (hH.image w)⟩ : ℕ+) = d := PNat.eq <| by
      change ∑ s ∈ H.image w, (s : ℕ) = (d : ℕ)
      rw [Finset.sum_image fun i₁ _ i₂ _ h ↦ hw_inj h]
      exact hsum
    dsimp only
    rw [hd_eq]
    exact hd_ps

/-! ### 4. Sharpness counterexample and concrete rational witness -/

/-- **Sharpness of the zero-constant-term hypothesis (`p.eval 0 = 0`)**: the set
`E = {x : ℕ+ | Even (x : ℕ)}` of even positive integers is additively piecewise syndetic in `ℕ+`,
yet for the nonzero constant polynomial `P = {1}` (`1.eval 0 = 1 ≠ 0`), the step set
`{d : ℕ+ | (E ∩ ratPolyShiftPreimage 1 d E).IsAddPiecewiseSyndeticSet}` is empty and hence fails to
be $\mathrm{IP}_r^*$ for every `r : ℕ`. -/
theorem not_exists_isIPrStar_ratPolyShiftPreimage_const_one :
    let E : Set ℕ+ := {x : ℕ+ | Even (x : ℕ)}
    E.IsAddPiecewiseSyndeticSet ∧
      ∀ r : ℕ,
        ¬ ({d : ℕ+ |
            (E ∩ ⋂ p ∈ ({(1 : Polynomial ℚ)} : Finset (Polynomial ℚ)),
              ratPolyShiftPreimage p d E).IsAddPiecewiseSyndeticSet}).IsIPrStar r := by
  dsimp only
  refine ⟨isAddSyndeticSet_even_pnat.1.isAddPiecewiseSyndeticSet, fun r hr ↦ ?_⟩
  have hempty : {d : ℕ+ |
      ({x : ℕ+ | Even (x : ℕ)} ∩
        ⋂ p ∈ ({(1 : Polynomial ℚ)} : Finset (Polynomial ℚ)),
          ratPolyShiftPreimage p d {x : ℕ+ | Even (x : ℕ)}).IsAddPiecewiseSyndeticSet} = ∅ := by
    ext d
    simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    have hcap : {x : ℕ+ | Even (x : ℕ)} ∩
        ratPolyShiftPreimage 1 d {x : ℕ+ | Even (x : ℕ)} = ∅ := by
      ext a
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_ratPolyShiftPreimage_iff,
        Polynomial.eval_one, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      rintro ⟨k, hk⟩ b ⟨m, hm⟩ hba
      have hnat : (b : ℕ) = (a : ℕ) + 1 := by exact_mod_cast hba
      omega
    rw [hcap]
    exact not_isAddPiecewiseSyndeticSet_empty
  rw [hempty] at hr
  exact not_isIPStar_empty hr.isIPStar

/-- **Concrete rational-coefficient witness (`p(X) = (1 / 2) X ^ 2`)**: on the additively piecewise
syndetic set `E = {x : ℕ+ | Even (x : ℕ)}` and the non-integer rational polynomial
`p = C (1 / 2) * X ^ 2` (`p.eval 1 = 1 / 2`), the piecewise-syndetic step set equals
`(2 : ℕ+) • univ` and therefore belongs to $\mathrm{IP}_2^*$ while failing to belong to
$\mathrm{IP}_1^*$. -/
theorem isIPrStar_two_ratPolyShiftPreimage_half_sq_even_pnat :
    let E : Set ℕ+ := {x : ℕ+ | Even (x : ℕ)}
    let p : Polynomial ℚ := Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2
    p.eval 0 = 0 ∧ p.eval 1 = (1 / 2 : ℚ) ∧
      ({d : ℕ+ | (E ∩ ratPolyShiftPreimage p d E).IsAddPiecewiseSyndeticSet}).IsIPrStar 2 ∧
      ¬ ({d : ℕ+ | (E ∩ ratPolyShiftPreimage p d E).IsAddPiecewiseSyndeticSet}).IsIPrStar 1 := by
  dsimp only
  let E : Set ℕ+ := {x : ℕ+ | Even (x : ℕ)}
  let p : Polynomial ℚ := Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2
  have hp0 : p.eval 0 = 0 := by simp [p]
  have hp1 : p.eval 1 = (1 / 2 : ℚ) := by simp [p]
  have hset : {d : ℕ+ | (E ∩ ratPolyShiftPreimage p d E).IsAddPiecewiseSyndeticSet} =
      (2 : ℕ+) • (Set.univ : Set ℕ+) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, Set.mem_univ, true_and]
    constructor
    · intro hps
      by_contra hodd_d
      have hd_odd : Odd (d : ℕ) := by
        rw [← Nat.not_even_iff_odd]
        rintro ⟨k, hk⟩
        have hd_pos : 0 < (d : ℕ) := d.2
        have hk_pos : 0 < k := by omega
        exact hodd_d ⟨⟨k, hk_pos⟩, PNat.eq (by change 2 * k = (d : ℕ); omega)⟩
      have hcap : E ∩ ratPolyShiftPreimage p d E = ∅ := by
        ext a
        simp only [Set.mem_inter_iff, mem_ratPolyShiftPreimage_iff, Set.mem_empty_iff_false,
          iff_false, not_and, not_exists]
        intro _ b _ hba
        have heval : p.eval ((d : ℕ) : ℚ) = (1 / 2 : ℚ) * ((d : ℕ) : ℚ) ^ 2 := by simp [p]
        have hmul : 2 * ((b : ℕ) : ℚ) = 2 * ((a : ℕ) : ℚ) + ((d : ℕ) : ℚ) ^ 2 := by
          have hba' : ((b : ℕ) : ℚ) = ((a : ℕ) : ℚ) + p.eval ((d : ℕ) : ℚ) := hba
          rw [hba', heval]; ring
        have hnat : 2 * (b : ℕ) = 2 * (a : ℕ) + (d : ℕ) ^ 2 := by exact_mod_cast hmul
        rcases hd_odd with ⟨k, hk⟩
        rw [hk] at hnat
        have : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
        omega
      rw [hcap] at hps
      exact not_isAddPiecewiseSyndeticSet_empty hps
    · rintro ⟨k, rfl⟩
      have hcap : E ∩ ratPolyShiftPreimage p ((2 : ℕ+) • k) E = E := by
        ext a
        simp only [Set.mem_inter_iff, mem_ratPolyShiftPreimage_iff, and_iff_left_iff_imp]
        intro ha
        let shift : ℕ+ := ⟨2 * (k : ℕ) ^ 2, by have := k.2; positivity⟩
        refine ⟨a + shift, ?_, ?_⟩
        · rcases ha with ⟨m, hm⟩
          refine ⟨m + (k : ℕ) ^ 2, ?_⟩
          change (a : ℕ) + 2 * (k : ℕ) ^ 2 = (m + (k : ℕ) ^ 2) + (m + (k : ℕ) ^ 2)
          rw [hm]; ring
        · have hsh : ((a + shift : ℕ+) : ℕ) = (a : ℕ) + 2 * (k : ℕ) ^ 2 := rfl
          have h2k : (((2 : ℕ+) • k : ℕ+) : ℕ) = 2 * (k : ℕ) := rfl
          change (((a + shift : ℕ+) : ℕ) : ℚ) =
            ((a : ℕ) : ℚ) + p.eval ((((2 : ℕ+) • k : ℕ+) : ℕ) : ℚ)
          rw [hsh, h2k]
          simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X]
          push_cast; ring
      rw [hcap]
      exact isAddSyndeticSet_even_pnat.1.isAddPiecewiseSyndeticSet
  rw [hset]
  exact ⟨hp0, hp1, isIPrStar_pnat_smul_univ 2,
    not_isIPrStar_pnat_smul_univ_pred (m := 2) (by decide)⟩

end Set
