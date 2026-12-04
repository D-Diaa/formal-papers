module

public import PaperLib.Combinatorics.ReverseSidorenko.KernelInequality
public import PaperLib.Combinatorics.ReverseSidorenko.SymmetricMoment
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Biclique List-Coloring Local Inequalities

This module formalizes Section 4.3 of Sah, Sawhney, Stoner, and Zhao, *A reverse Sidorenko
inequality*, Inventiones Mathematicae **221** (2020), 665–711, specialized to proper list colorings
(where no color is looped).

## Main Definitions

* `SimpleGraph.bicliqueListCount` — proper list-coloring count
  `L(a, b; A, B) = ∑_{x ∈ A^b} |B \ Im(x)|^a` of the complete bipartite graph `K_{a, b}` with color
  lists `A` and `B`.
* `SimpleGraph.listProperKernel` — indicator kernel `1_{x ∈ A ∧ y ∈ B ∧ x ≠ y}`.

## Main Theorems

* `SimpleGraph.bicliqueListCount_eq_bicliqueKernelCount` — bridge between `bicliqueListCount` and
  `bicliqueKernelCount` for `1 ≤ a`.
* `SimpleGraph.bicliqueListCount_swap` — symmetry `L(a, b; A, B) = L(b, a; B, A)` for `1 ≤ a, b`.
* `SimpleGraph.bicliqueListCount_local_pow_le` — list-coloring specialization of Lemma 3.3.
* `SimpleGraph.bicliqueListCount_rpow_le` — Lemma 4.6 of Sah–Sawhney–Stoner–Zhao (2020).
* `SimpleGraph.bicliqueListCount_slice_pow_le` — Lemma 4.7 of Sah–Sawhney–Stoner–Zhao (2020).
* `SimpleGraph.bicliqueListCount_triangle_sum_le` — Lemma 4.8 of Sah–Sawhney–Stoner–Zhao (2020).
-/

open scoped BigOperators

section PrivateTupleHelpers

private theorem image_univ_fin_cons {Ω : Type*} [DecidableEq Ω] {m : ℕ} (a : Ω) (y : Fin m → Ω) :
    Finset.univ.image (Fin.cons a y) = insert a (Finset.univ.image y) := by
  ext z
  simp [Fin.exists_fin_succ, eq_comm]

private theorem prod_univ_fin_cons {Ω : Type*} {m : ℕ} (α : Ω → ℝ) (a : Ω) (y : Fin m → Ω) :
    (∏ i : Fin (m + 1), α ((Fin.cons a y : Fin (m + 1) → Ω) i)) =
      α a * ∏ j : Fin m, α (y j) := by
  rw [Fin.prod_univ_succ]
  rfl

private theorem sum_piFinset_succ {Ω : Type*} (S : Finset Ω) (m : ℕ)
    (F : (Fin (m + 1) → Ω) → ℝ) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ S), F x) =
      ∑ a ∈ S, ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ S), F (Fin.cons a y) := by
  classical
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : Ω × (Fin m → Ω)) _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨a, y⟩ hp
    rcases Finset.mem_product.mp hp with ⟨ha, hy⟩
    rw [Fintype.mem_piFinset] at hy ⊢
    exact Fin.cases ha hy
  · rintro ⟨a₁, y₁⟩ _ ⟨a₂, y₂⟩ _ hEq
    have ha : a₁ = a₂ := by simpa using congrFun hEq 0
    have hy : y₁ = y₂ := by
      ext j
      simpa using congrFun hEq j.succ
    exact Prod.ext ha hy
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    refine ⟨(x 0, Fin.tail x), Finset.mem_product.mpr ⟨hx 0, Fintype.mem_piFinset.mpr fun j ↦
      hx j.succ⟩, Fin.cons_self_tail x⟩
  · rintro ⟨a, y⟩ _
    rfl

end PrivateTupleHelpers

namespace SimpleGraph

public section BicliqueListInequalities

/-- Proper list-coloring count `L(a, b; A, B) = ∑_{x ∈ A^b} |B \ Im(x)|^a` of the complete
bipartite graph `K_{a, b}` when vertices on the `b`-vertex side carry list `A` (degree `a`) and
vertices on the `a`-vertex side carry list `B` (degree `b`). -/
@[expose] noncomputable def bicliqueListCount {Ω : Type*} [DecidableEq Ω] (a b : ℕ)
    (A B : Finset Ω) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin b ↦ A), ((B \ Finset.univ.image x).card : ℝ) ^ a

/-- Definitional unfolding of `SimpleGraph.bicliqueListCount`. -/
theorem bicliqueListCount_def {Ω : Type*} [DecidableEq Ω] (a b : ℕ)
    (A B : Finset Ω) :
    bicliqueListCount a b A B =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin b ↦ A), ((B \ Finset.univ.image x).card : ℝ) ^ a :=
  rfl

/-- Nonnegativity of `bicliqueListCount`. -/
theorem bicliqueListCount_nonneg {Ω : Type*} [DecidableEq Ω] (a b : ℕ) (A B : Finset Ω) :
    0 ≤ bicliqueListCount a b A B :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Indicator kernel `1_{x ∈ A ∧ y ∈ B ∧ x ≠ y}` for proper list colorings on an ambient finite
palette `Ω`. -/
@[expose] noncomputable def listProperKernel {Ω : Type*} [DecidableEq Ω] (A B : Finset Ω)
    (x y : Ω) : ℝ :=
  if x ∈ A ∧ y ∈ B ∧ x ≠ y then 1 else 0

/-- Definitional unfolding of `SimpleGraph.listProperKernel`. -/
theorem listProperKernel_def {Ω : Type*} [DecidableEq Ω] (A B : Finset Ω) (x y : Ω) :
    listProperKernel A B x y = if x ∈ A ∧ y ∈ B ∧ x ≠ y then 1 else 0 :=
  rfl

/-- For `1 ≤ a` and `1 ≤ b`, `bicliqueListCount a b A B` coincides with
`bicliqueKernelCount a b` applied to `listProperKernel A B`. -/
theorem bicliqueListCount_eq_bicliqueKernelCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (A B : Finset Ω) :
    bicliqueListCount a b A B = bicliqueKernelCount a b (listProperKernel A B) := by
  rw [bicliqueListCount_def, bicliqueKernelCount_def]
  rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset fun _ : Fin b ↦ A))]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxA : ∀ i, x i ∈ A := Fintype.mem_piFinset.mp hx
    congr 1
    have hprod : ∀ y : Ω,
        (∏ i : Fin b, listProperKernel A B (x i) y) =
          if y ∈ B \ Finset.univ.image x then 1 else 0 := fun y ↦ by
      by_cases hy : y ∈ B \ Finset.univ.image x
      · simp only [hy, ↓reduceIte]
        rcases Finset.mem_sdiff.mp hy with ⟨hyB, hy_not⟩
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have hne : x i ≠ y := fun h ↦ hy_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        simp [listProperKernel, hxA i, hyB, hne]
      · simp only [hy, ↓reduceIte]
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, not_and,
          not_not] at hy
        by_cases hyB : y ∈ B
        · obtain ⟨i₀, hi₀⟩ := hy hyB
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [listProperKernel, hi₀]
        · refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hb⟩) ?_
          simp [listProperKernel, hyB]
    simp_rw [hprod, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  · intro x _ hx_not
    rw [Fintype.mem_piFinset, not_forall] at hx_not
    obtain ⟨i₀, hi₀⟩ := hx_not
    have hsum0 : (∑ y : Ω, ∏ i : Fin b, listProperKernel A B (x i) y) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [listProperKernel, hi₀]
    rw [hsum0, zero_pow (by omega)]

/-- Symmetry `L(a, b; A, B) = L(b, a; B, A)` for all `a, b : ℕ` and finite lists `A, B`. -/
theorem bicliqueListCount_swap {Ω : Type*} [DecidableEq Ω] (a b : ℕ) (A B : Finset Ω) :
    bicliqueListCount a b A B = bicliqueListCount b a B A := by
  unfold bicliqueListCount
  let PA := Fintype.piFinset (fun _ : Fin b ↦ A)
  let PB := Fintype.piFinset (fun _ : Fin a ↦ B)
  have hexp1 : ∀ x ∈ PA,
      (((B \ Finset.univ.image x).card : ℝ) ^ a) =
        ((PB.filter fun y ↦ ∀ i j, x i ≠ y j).card : ℝ) := fun x _ ↦ by
    have hfeq : (PB.filter fun y ↦ ∀ i j, x i ≠ y j) =
        Fintype.piFinset (fun _ : Fin a ↦ B \ Finset.univ.image x) := by
      ext y
      simp only [PB, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact ⟨fun ⟨hB, hne⟩ j ↦ ⟨hB j, fun i hi ↦ hne i j hi⟩,
        fun h ↦ ⟨fun j ↦ (h j).1, fun i j hij ↦ (h j).2 i hij⟩⟩
    rw [hfeq, Fintype.card_piFinset_const]
    norm_cast
  have hexp2 : ∀ y ∈ PB,
      (((A \ Finset.univ.image y).card : ℝ) ^ b) =
        ((PA.filter fun x ↦ ∀ i j, x i ≠ y j).card : ℝ) := fun y _ ↦ by
    have hfeq : (PA.filter fun x ↦ ∀ i j, x i ≠ y j) =
        Fintype.piFinset (fun _ : Fin b ↦ A \ Finset.univ.image y) := by
      ext x
      simp only [PA, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact ⟨fun ⟨hA, hne⟩ i ↦ ⟨hA i, fun j hj ↦ hne i j hj.symm⟩,
        fun h ↦ ⟨fun i ↦ (h i).1, fun i j hij ↦ (h i).2 j hij.symm⟩⟩
    rw [hfeq, Fintype.card_piFinset_const]
    norm_cast
  rw [Finset.sum_congr rfl hexp1, Finset.sum_congr rfl hexp2]
  simp_rw [← Finset.sum_boole, Finset.sum_comm (s := PA)]

/-- List-coloring specialization of `bicliqueKernelCount_local_pow_le` (Lemma 3.3): for
`1 ≤ c ≤ a` and `2 ≤ b`,
`(∑_{u ∈ A} L(b - 1, c; B \ {u}, C)^{a / c})^b ≤
(L(b, c; B, C)^{a / c})^{b - 1} * L(a, b; A, B)`. -/
theorem bicliqueListCount_local_pow_le {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    {a b c : ℕ} (hc_pos : 1 ≤ c) (hc_le : c ≤ a) (hb2 : 2 ≤ b) (A B C : Finset Ω) :
    (∑ u ∈ A, (bicliqueListCount (b - 1) c (B.erase u) C) ^ ((a : ℝ) / (c : ℝ))) ^ b ≤
      ((bicliqueListCount b c B C) ^ ((a : ℝ) / (c : ℝ))) ^ (b - 1) *
        bicliqueListCount a b A B := by
  cases nonempty_fintype Ω
  have ha_pos : 1 ≤ a := le_trans hc_pos hc_le
  have hb1_pos : 1 ≤ b - 1 := by omega
  have hg1_nn : ∀ x y : Ω, 0 ≤ listProperKernel A B x y := fun x y ↦ by
    unfold listProperKernel; split_ifs <;> norm_num
  have hg2_nn : ∀ y z : Ω, 0 ≤ listProperKernel B C y z := fun y z ↦ by
    unfold listProperKernel; split_ifs <;> norm_num
  have h33 := bicliqueKernelCount_local_pow_le (listProperKernel A B) (listProperKernel B C)
    hg1_nn hg2_nn hc_pos hc_le hb2
  rw [← bicliqueListCount_eq_bicliqueKernelCount (by omega) hc_pos B C,
    ← bicliqueListCount_eq_bicliqueKernelCount ha_pos (by omega) A B] at h33
  refine le_trans ?_ h33
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg
    (bicliqueListCount_nonneg _ _ _ _) _) ?_ b
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · refine le_of_eq (Finset.sum_congr rfl fun u hu ↦ ?_)
    rw [bicliqueListCount_eq_bicliqueKernelCount hb1_pos hc_pos (B.erase u) C]
    congr 1
    congr 1
    ext y z
    have hpow01 : (listProperKernel A B u y) ^ (1 / ((b - 1 : ℕ) : ℝ)) =
        listProperKernel A B u y := by
      unfold listProperKernel
      split_ifs
      · exact Real.one_rpow _
      · exact Real.zero_rpow (by positivity)
    rw [hpow01]
    unfold listProperKernel
    by_cases hy : y ∈ B ∧ u ≠ y ∧ y ∈ B ∧ z ∈ C ∧ y ≠ z
    · rcases hy with ⟨hyB, hne, _, hzC, hyz⟩
      have hy_er : y ∈ B.erase u := Finset.mem_erase.mpr ⟨hne.symm, hyB⟩
      simp [hu, hyB, hne, hzC, hyz, hy_er]
    · by_cases hy_er : y ∈ B.erase u ∧ z ∈ C ∧ y ≠ z
      · rcases hy_er with ⟨her, hzC, hyz⟩
        rcases Finset.mem_erase.mp her with ⟨hne, hyB⟩
        exact False.elim (hy ⟨hyB, hne.symm, hyB, hzC, hyz⟩)
      · simp only [hy_er, ↓reduceIte]
        split_ifs with h1 h2
        · exact False.elim (hy ⟨h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩)
        · ring
        · ring
        · ring
  · intro u _ hu_not
    have hk0 : (fun y z : Ω ↦
        (listProperKernel A B u y) ^ (1 / ((b - 1 : ℕ) : ℝ)) * listProperKernel B C y z) =
        fun _ _ ↦ 0 := by
      ext y z
      have h0 : listProperKernel A B u y = 0 := by simp [listProperKernel, hu_not]
      rw [h0, Real.zero_rpow (by positivity), zero_mul]
    rw [hk0]
    have hbic0 : bicliqueKernelCount (b - 1) c (fun _ _ : Ω ↦ (0 : ℝ)) = 0 := by
      rw [bicliqueKernelCount_def]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hprod0 : ∀ z : Ω, (∏ i : Fin c, (0 : ℝ)) = 0 := fun _ ↦
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, hc_pos⟩) rfl
      rw [Finset.sum_congr rfl fun z _ ↦ hprod0 z, Finset.sum_const_zero]
      exact zero_pow (by omega)
    rw [hbic0]
    exact Real.zero_rpow (by positivity)

/-- **Sah–Sawhney–Stoner–Zhao Lemma 4.6**: for any finite lists `A, B ⊆ Ω`, integer `k`, and
`r ≤ s ≤ t` with `r < t`,
`L(s, k; A, B) ≤ L(r, k; A, B)^{(t - s) / (t - r)} * L(t, k; A, B)^{(s - r) / (t - r)}`. -/
theorem bicliqueListCount_rpow_le {Ω : Type*} [DecidableEq Ω] (k : ℕ) {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t) (hrt : r < t) (A B : Finset Ω) :
    bicliqueListCount s k A B ≤
      (bicliqueListCount r k A B) ^ (((t - s : ℕ) : ℝ) / ((t - r : ℕ) : ℝ)) *
        (bicliqueListCount t k A B) ^ (((s - r : ℕ) : ℝ) / ((t - r : ℕ) : ℝ)) := by
  rcases eq_or_lt_of_le hrs with rfl | hrs_lt
  · have h1 : ((t - r : ℕ) : ℝ) / ((t - r : ℕ) : ℝ) = 1 :=
      div_self (Nat.cast_ne_zero.mpr (by omega))
    simp [h1]
  · rcases eq_or_lt_of_le hst with rfl | hst_lt
    · have h1 : ((s - r : ℕ) : ℝ) / ((s - r : ℕ) : ℝ) = 1 :=
        div_self (Nat.cast_ne_zero.mpr (by omega))
      simp [h1]
    · let w : Fin 2 → ℝ := ![((t - s : ℕ) : ℝ) / ((t - r : ℕ) : ℝ),
        ((s - r : ℕ) : ℝ) / ((t - r : ℕ) : ℝ)]
      let P := Fintype.piFinset (fun _ : Fin k ↦ A)
      let F : Fin 2 → (Fin k → Ω) → ℝ :=
        ![fun x ↦ ((B \ Finset.univ.image x).card : ℝ) ^ r,
          fun x ↦ ((B \ Finset.univ.image x).card : ℝ) ^ t]
      have htr_pos : (0 : ℝ) < (t - r : ℕ) := Nat.cast_pos.mpr (by omega)
      have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < w i := by
        intro i _
        fin_cases i
        · dsimp [w]; exact div_pos (Nat.cast_pos.mpr (by omega)) htr_pos
        · dsimp [w]; exact div_pos (Nat.cast_pos.mpr (by omega)) htr_pos
      have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1 := by
        rw [Fin.sum_univ_two]
        dsimp [w]
        rw [← add_div, div_eq_one_iff_eq htr_pos.ne']
        exact_mod_cast (show (t - s) + (s - r) = t - r by omega)
      have hF_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ x ∈ P, 0 ≤ F i x := by
        intro i _ x _
        fin_cases i <;> dsimp [F] <;> positivity
      have hhold := Finset.sum_prod_rpow_le_prod_sum_of_pos P Finset.univ w F hw_pos hw_sum hF_nn
      rw [Fin.prod_univ_two] at hhold
      have hlhs_eq :
          (∑ x ∈ P, ∏ i ∈ (Finset.univ : Finset (Fin 2)), (F i x) ^ (w i)) =
            bicliqueListCount s k A B := by
        unfold bicliqueListCount
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Fin.prod_univ_two]
        dsimp [F, w]
        let z : ℝ := ((B \ Finset.univ.image x).card : ℝ)
        have hz_nn : 0 ≤ z := Nat.cast_nonneg _
        change (z ^ r) ^ (((t - s : ℕ) : ℝ) / ((t - r : ℕ) : ℝ)) *
          (z ^ t) ^ (((s - r : ℕ) : ℝ) / ((t - r : ℕ) : ℝ)) = z ^ s
        rcases eq_or_lt_of_le hz_nn with hz0 | hz_pos
        · have hsr_pos : (0 : ℝ) < ((s - r : ℕ) : ℝ) / ((t - r : ℕ) : ℝ) :=
            div_pos (Nat.cast_pos.mpr (by omega)) htr_pos
          rw [← hz0, zero_pow (by omega : t ≠ 0), Real.zero_rpow hsr_pos.ne', mul_zero,
            zero_pow (by omega : s ≠ 0)]
        · rw [← Real.rpow_natCast z r, ← Real.rpow_natCast z t, ← Real.rpow_natCast z s,
            ← Real.rpow_mul hz_nn, ← Real.rpow_mul hz_nn, ← Real.rpow_add hz_pos]
          congr 1
          have hlin : (r : ℝ) * ((t - s : ℕ) : ℝ) + (t : ℝ) * ((s - r : ℕ) : ℝ) =
              (s : ℝ) * ((t - r : ℕ) : ℝ) := by
            have hts : ((t - s : ℕ) : ℝ) = (t : ℝ) - (s : ℝ) := Nat.cast_sub hst
            have hsr : ((s - r : ℕ) : ℝ) = (s : ℝ) - (r : ℝ) := Nat.cast_sub hrs
            have htr : ((t - r : ℕ) : ℝ) = (t : ℝ) - (r : ℝ) := Nat.cast_sub hrt.le
            rw [hts, hsr, htr]; ring
          field_simp [htr_pos.ne']
          linarith
      rwa [hlhs_eq] at hhold

/-- Coupling inequality for Lemma 4.7: for `u ∈ C` and `u ∉ B₀`,
`|C|^m * ∑_{y' ∈ (C \ {u})^m} |B₀ \ Im(y')|^r ≤ (|C| - 1)^m * ∑_{y ∈ C^m} |B₀ \ Im(y)|^r`. -/
private theorem sum_sdiff_image_pow_erase_le {Ω : Type*} [DecidableEq Ω] (C : Finset Ω)
    {u : Ω} (huC : u ∈ C) (m r : ℕ) :
    ∀ (B₀ : Finset Ω), u ∉ B₀ →
      ((C.card : ℝ) ^ m) *
          (∑ y' ∈ Fintype.piFinset (fun _ : Fin m ↦ C.erase u),
            ((B₀ \ Finset.univ.image y').card : ℝ) ^ r) ≤
        (((C.card - 1 : ℕ) : ℝ) ^ m) *
          ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ C),
            ((B₀ \ Finset.univ.image y).card : ℝ) ^ r := by
  induction m with
  | zero =>
    intro B₀ _
    simp
  | succ m ihm =>
    intro B₀ huB
    rw [sum_piFinset_succ (C.erase u) m, sum_piFinset_succ C m]
    have hsdiff_cons : ∀ (z : Ω) (w : Fin m → Ω),
        B₀ \ Finset.univ.image (Fin.cons z w) = (B₀.erase z) \ Finset.univ.image w :=
      fun z w ↦ by
        ext v
        simp only [image_univ_fin_cons, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
    simp_rw [hsdiff_cons]
    have hstep_ih :
        ((C.card : ℝ) ^ (m + 1)) *
            (∑ z ∈ C.erase u, ∑ w' ∈ Fintype.piFinset (fun _ : Fin m ↦ C.erase u),
              (((B₀.erase z) \ Finset.univ.image w').card : ℝ) ^ r) ≤
          (C.card : ℝ) * (((C.card - 1 : ℕ) : ℝ) ^ m) *
            ∑ z ∈ C.erase u, ∑ w ∈ Fintype.piFinset (fun _ : Fin m ↦ C),
              (((B₀.erase z) \ Finset.univ.image w).card : ℝ) ^ r := by
      rw [pow_succ', mul_assoc, Finset.mul_sum]
      have hrhs :
          (C.card : ℝ) * (((C.card - 1 : ℕ) : ℝ) ^ m) *
              (∑ z ∈ C.erase u, ∑ w ∈ Fintype.piFinset (fun _ : Fin m ↦ C),
                (((B₀.erase z) \ Finset.univ.image w).card : ℝ) ^ r) =
            (C.card : ℝ) * ∑ z ∈ C.erase u, (((C.card - 1 : ℕ) : ℝ) ^ m) *
              ∑ w ∈ Fintype.piFinset (fun _ : Fin m ↦ C),
                (((B₀.erase z) \ Finset.univ.image w).card : ℝ) ^ r := by
        rw [← Finset.mul_sum, mul_assoc]
      rw [hrhs]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ ?_) (Nat.cast_nonneg _)
      exact ihm (B₀.erase z) (fun h ↦ huB (Finset.mem_of_mem_erase h))
    refine hstep_ih.trans ?_
    rw [Finset.sum_comm (s := C.erase u), Finset.sum_comm (s := C)]
    have h1d : ∀ w ∈ Fintype.piFinset (fun _ : Fin m ↦ C),
        (C.card : ℝ) *
            (∑ z ∈ C.erase u, (((B₀.erase z) \ Finset.univ.image w).card : ℝ) ^ r) ≤
          ((C.card - 1 : ℕ) : ℝ) *
            ∑ z ∈ C, (((B₀.erase z) \ Finset.univ.image w).card : ℝ) ^ r := by
      intro w _
      let B₁ := B₀ \ Finset.univ.image w
      have hcomm_er : ∀ z : Ω, (B₀.erase z) \ Finset.univ.image w = B₁.erase z := fun z ↦ by
        ext v; simp only [B₁, Finset.mem_sdiff, Finset.mem_erase]; tauto
      simp_rw [hcomm_er]
      have huB₁ : u ∉ B₁ := fun h ↦ huB (Finset.mem_sdiff.mp h).1
      rw [← Finset.add_sum_erase C (fun z ↦ ((B₁.erase z).card : ℝ) ^ r) huC,
        Finset.erase_eq_of_notMem huB₁]
      have hsum_er_le :
          (∑ z ∈ C.erase u, ((B₁.erase z).card : ℝ) ^ r) ≤
            ((C.card - 1 : ℕ) : ℝ) * ((B₁.card : ℝ) ^ r) := by
        have hpt : ∀ z ∈ C.erase u, ((B₁.erase z).card : ℝ) ^ r ≤ (B₁.card : ℝ) ^ r :=
          fun z _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.cast_le.mpr (Finset.card_erase_le)) r
        refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_erase_of_mem huC, nsmul_eq_mul]
      have hc_split : (C.card : ℝ) = ((C.card - 1 : ℕ) : ℝ) + 1 := by
        have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨u, huC⟩
        exact_mod_cast (Nat.sub_add_cancel hpos).symm
      rw [hc_split]
      linarith [hsum_er_le]
    have hsum_w := Finset.sum_le_sum h1d
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_w
    have hexp : ((C.card - 1 : ℕ) : ℝ) ^ (m + 1) =
        (((C.card - 1 : ℕ) : ℝ) ^ m) * ((C.card - 1 : ℕ) : ℝ) := pow_succ _ _
    rw [hexp]
    have hm_nn : (0 : ℝ) ≤ ((C.card - 1 : ℕ) : ℝ) ^ m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum_w hm_nn]

/-- Expectation bound `(1 - 1 / |C|)^k ≤ E_{x ∈ D^k}[1 - |Im(x)| / |C|]` for nonempty `D ⊆ C`:
stated in cleared-denominator form
`(|D|^k) * ((|C| - 1)^k) ≤ (|C|^(k - 1)) * ∑_{x ∈ D^k} |C \ Im(x)|`. -/
private theorem mean_sdiff_card_piFinset_ge {Ω : Type*} [DecidableEq Ω] {C D : Finset Ω}
    (hDC : D ⊆ C) (hD : D.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    ((D.card : ℝ) ^ k) * (((C.card - 1 : ℕ) : ℝ) ^ k) ≤
      ((C.card : ℝ) ^ (k - 1)) *
        ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ D), ((C \ Finset.univ.image x).card : ℝ) := by
  let P := Fintype.piFinset (fun _ : Fin k ↦ D)
  have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr hD
  have hDC_card : D.card ≤ C.card := Finset.card_le_card hDC
  have hC_pos : 1 ≤ C.card := le_trans hD_pos hDC_card
  have hD_r : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD_pos
  have hC_r : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC_pos
  have hsum_exact :
      (∑ x ∈ P, ((C \ Finset.univ.image x).card : ℝ)) =
        ((C.card - D.card : ℕ) : ℝ) * ((D.card : ℝ) ^ k) +
          (D.card : ℝ) * (((D.card - 1 : ℕ) : ℝ) ^ k) := by
    have hcard_split : ∀ x ∈ P,
        (C \ Finset.univ.image x).card =
          (C.card - D.card) + (D \ Finset.univ.image x).card := fun x hx ↦ by
      have himD : Finset.univ.image x ⊆ D := by
        intro u hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        exact Fintype.mem_piFinset.mp hx i
      have himC : Finset.univ.image x ⊆ C := himD.trans hDC
      rw [Finset.card_sdiff_of_subset himC, Finset.card_sdiff_of_subset himD]
      have hle : (Finset.univ.image x).card ≤ D.card := Finset.card_le_card himD
      omega
    have hcast_split : ∀ x ∈ P,
        ((C \ Finset.univ.image x).card : ℝ) =
          ((C.card - D.card : ℕ) : ℝ) + ((D \ Finset.univ.image x).card : ℝ) :=
      fun x hx ↦ by exact_mod_cast hcard_split x hx
    rw [Finset.sum_congr rfl hcast_split, Finset.sum_add_distrib, Finset.sum_const,
      Fintype.card_piFinset_const, nsmul_eq_mul, Nat.cast_pow, mul_comm ((D.card : ℝ) ^ k)]
    congr 1
    have hsdiff_sum :
        (∑ x ∈ P, ((D \ Finset.univ.image x).card : ℝ)) =
          ∑ u ∈ D, (((Fintype.piFinset fun _ : Fin k ↦ D.erase u).card : ℝ)) := by
      have h1 : ∀ x ∈ P,
          ((D \ Finset.univ.image x).card : ℝ) =
            ∑ u ∈ D, if u ∉ Finset.univ.image x then (1 : ℝ) else 0 := fun x _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext u; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxD, hu_not⟩
        refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_erase.mpr ⟨?_,
          Fintype.mem_piFinset.mp hxD i⟩
        intro h_eq
        exact hu_not (h_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · intro x hx
        refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_of_mem_erase (Fintype.mem_piFinset.mp hx i), ?_⟩, rfl⟩
        intro hu_in
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu_in
        exact (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hx i)).1 rfl
    rw [hsdiff_sum]
    have her_c : ∀ u ∈ D,
        ((Fintype.piFinset fun _ : Fin k ↦ D.erase u).card : ℝ) =
          ((D.card - 1 : ℕ) : ℝ) ^ k := fun u hu ↦ by
      rw [Fintype.card_piFinset_const, Finset.card_erase_of_mem hu]
      norm_cast
    rw [Finset.sum_congr rfl her_c, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_exact]
  -- Geometric series identity: `∑_{j < k} (1 - 1 / d)^j = d * (1 - (1 - 1 / d)^k)`.
  have hgeom : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) - (m : ℝ) * (1 - 1 / (m : ℝ)) ^ k =
        ∑ j ∈ Finset.range k, (1 - 1 / (m : ℝ)) ^ j := by
    intro m hm
    have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hg := geom_sum_mul_neg (1 - 1 / (m : ℝ)) k
    have hsub : 1 - (1 - 1 / (m : ℝ)) = 1 / (m : ℝ) := by ring
    rw [hsub] at hg
    field_simp [hm_r.ne'] at hg ⊢
    linarith
  have h1D_le_1C : 1 - 1 / (D.card : ℝ) ≤ 1 - 1 / (C.card : ℝ) := by
    have hdiv : 1 / (C.card : ℝ) ≤ 1 / (D.card : ℝ) :=
      one_div_le_one_div_of_le hD_r (Nat.cast_le.mpr hDC_card)
    linarith
  have h1D_nn : 0 ≤ 1 - 1 / (D.card : ℝ) := by
    have hle : 1 / (D.card : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hD_pos) hD_r.le
    linarith
  have hsum_geom_le :
      (∑ j ∈ Finset.range k, (1 - 1 / (D.card : ℝ)) ^ j) ≤
        ∑ j ∈ Finset.range k, (1 - 1 / (C.card : ℝ)) ^ j :=
    Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ h1D_nn h1D_le_1C j
  rw [← hgeom D.card hD_pos, ← hgeom C.card hC_pos] at hsum_geom_le
  have hpow_ratio : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * (1 - 1 / (m : ℝ)) ^ k =
        (((m - 1 : ℕ) : ℝ) ^ k) / ((m : ℝ) ^ (k - 1)) := by
    intro m hm
    have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsub : 1 - 1 / (m : ℝ) = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hm1]; field_simp [hm_r.ne']
    rw [hsub, div_pow]
    have hmk : (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hmk]
    field_simp [hm_r.ne']
  rw [hpow_ratio D.card hD_pos, hpow_ratio C.card hC_pos] at hsum_geom_le
  have hCD_sub : ((C.card - D.card : ℕ) : ℝ) = (C.card : ℝ) - (D.card : ℝ) :=
    Nat.cast_sub hDC_card
  rw [hCD_sub]
  have hineq_div :
      (((C.card - 1 : ℕ) : ℝ) ^ k) / ((C.card : ℝ) ^ (k - 1)) ≤
        ((C.card : ℝ) - (D.card : ℝ)) +
          (((D.card - 1 : ℕ) : ℝ) ^ k) / ((D.card : ℝ) ^ (k - 1)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hineq_div (pow_nonneg hC_r.le (k - 1)))
    (pow_nonneg hD_r.le k)
  have hDk_split : (D.card : ℝ) ^ k = (D.card : ℝ) * (D.card : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hlhs_simp :
      ((D.card : ℝ) ^ k) * (((C.card : ℝ) ^ (k - 1)) *
        ((((C.card - 1 : ℕ) : ℝ) ^ k) / ((C.card : ℝ) ^ (k - 1)))) =
        ((D.card : ℝ) ^ k) * (((C.card - 1 : ℕ) : ℝ) ^ k) := by
    field_simp [hC_r.ne']
  have hrhs_simp :
      ((D.card : ℝ) ^ k) * (((C.card : ℝ) ^ (k - 1)) *
        (((C.card : ℝ) - (D.card : ℝ)) +
          (((D.card - 1 : ℕ) : ℝ) ^ k) / ((D.card : ℝ) ^ (k - 1)))) =
        ((C.card : ℝ) ^ (k - 1)) *
          (((C.card : ℝ) - (D.card : ℝ)) * ((D.card : ℝ) ^ k) +
            (D.card : ℝ) * (((D.card - 1 : ℕ) : ℝ) ^ k)) := by
    conv_lhs => rw [hDk_split]
    conv_rhs => rw [hDk_split]
    field_simp [hD_r.ne']
  rwa [hlhs_simp, hrhs_simp] at hmul

/-- Uniform power-mean inequality `(∑_{x ∈ s} z x)^p ≤ |s|^{p - 1} * ∑_{x ∈ s} (z x)^p` for
`1 ≤ p` and `s.Nonempty`. -/
private theorem rpow_sum_le_card_rpow_mul_sum_rpow {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (z : α → ℝ) (hz : ∀ x ∈ s, 0 ≤ z x) {p : ℝ} (hp : 1 ≤ p) :
    (∑ x ∈ s, z x) ^ p ≤ ((s.card : ℝ) ^ (p - 1)) * ∑ x ∈ s, (z x) ^ p := by
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  let w : α → ℝ := fun _ ↦ 1 / (s.card : ℝ)
  have hw_nn : ∀ x ∈ s, 0 ≤ w x := fun _ _ ↦ by positivity
  have hw_sum : ∑ x ∈ s, w x = 1 := by
    dsimp [w]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hs_pos.ne']
  have hpm := Real.rpow_arith_mean_le_arith_mean_rpow s w z hw_nn hw_sum hz hp
  dsimp [w] at hpm
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    Real.mul_rpow (by positivity) (Finset.sum_nonneg hz)] at hpm
  have h1 : (1 / (s.card : ℝ)) ^ p = ((s.card : ℝ) ^ p)⁻¹ := by
    rw [one_div, Real.inv_rpow hs_pos.le]
  rw [h1] at hpm
  have hmul := mul_le_mul_of_nonneg_left hpm (Real.rpow_pos_of_pos hs_pos p).le
  rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs_pos p).ne', one_mul,
    ← mul_assoc] at hmul
  refine hmul.trans (le_of_eq ?_)
  congr 1
  rw [Real.rpow_sub hs_pos, Real.rpow_one]
  ring

/-- **Sah–Sawhney–Stoner–Zhao Lemma 4.7** (specialized to proper list colorings): for `D ⊆ C`,
`B : Finset Ω`, integers `b ≥ 2`, `c ≥ 1`, `k ≥ 1`, and real `t ≥ 1`,
`(∑_{u ∈ D} L(b - 1, c - 1; B \ {u}, C \ {u})^{t / (b - 1)})^k ≤
|C|^{(k / c - 1) * t} * ∑_{x ∈ D^k} |C \ Im(x)|^t *
∏_{i = 1}^k L(b - 1, c; B \ {x_i}, C)^{t(c - 1) / (c(b - 1))}`. -/
theorem bicliqueListCount_slice_pow_le {Ω : Type*} [DecidableEq Ω] {B C D : Finset Ω}
    (hDC : D ⊆ C) {b c k : ℕ} (hb2 : 2 ≤ b) (hc1 : 1 ≤ c) (hk1 : 1 ≤ k) {t : ℝ} (ht1 : 1 ≤ t) :
    (∑ u ∈ D, (bicliqueListCount (b - 1) (c - 1) (B.erase u) (C.erase u)) ^
        (t / ((b - 1 : ℕ) : ℝ))) ^ k ≤
      ((C.card : ℝ) ^ (((k : ℝ) / (c : ℝ) - 1) * t)) *
        ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ D),
          (((C \ Finset.univ.image x).card : ℝ) ^ t) *
            ∏ i : Fin k, (bicliqueListCount (b - 1) c (B.erase (x i)) C) ^
              (t * ((c - 1 : ℕ) : ℝ) / ((c : ℝ) * ((b - 1 : ℕ) : ℝ))) := by
  have hb1_pos_r : (0 : ℝ) < (b - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hc_pos_r : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
  by_cases hD : D = ∅
  · subst hD
    rw [Finset.sum_empty, zero_pow (by omega)]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _))
  · have hD_ne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
    have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr hD_ne
    have hC_pos : 1 ≤ C.card := le_trans hD_pos (Finset.card_le_card hDC)
    by_cases hC1 : C.card = 1
    · have hlhs0 :
          (∑ u ∈ D, (bicliqueListCount (b - 1) (c - 1) (B.erase u) (C.erase u)) ^
            (t / ((b - 1 : ℕ) : ℝ))) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have her_empty : C.erase u = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (hDC hu), hC1]
        rw [her_empty]
        have hbic0 : bicliqueListCount (b - 1) (c - 1) (B.erase u) ∅ = 0 := by
          unfold bicliqueListCount
          exact Finset.sum_eq_zero fun x _ ↦ by simp [zero_pow (by omega : b - 1 ≠ 0)]
        rw [hbic0, Real.zero_rpow (by positivity)]
      rw [hlhs0, zero_pow (by omega)]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _))
    · -- Main regime: `2 ≤ C.card` and `D.Nonempty`.
      have hC2 : 2 ≤ C.card := by omega
      have hC_r : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC_pos
      have hC1_r : (0 : ℝ) < (C.card - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hD_r : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD_pos
      -- Note: to use `sum_sdiff_image_pow_erase_le` on `C^{b - 1}`, swap `bicliqueListCount`!
      -- Wait: let's express `bicliqueListCount m r X Y = ∑ y ∈ Y^m, |X \ Im(y)|^r` directly!
      have hswap_gen : ∀ (m r : ℕ) (X Y : Finset Ω),
          bicliqueListCount m r X Y =
            ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ Y),
              ((X \ Finset.univ.image y).card : ℝ) ^ r := by
        intro m r X Y
        unfold bicliqueListCount
        -- Count proper bipartite pairs `(x, y) ∈ X^r × Y^m` with `∀ i j, x i ≠ y j`!
        let PX := Fintype.piFinset (fun _ : Fin r ↦ X)
        let PY := Fintype.piFinset (fun _ : Fin m ↦ Y)
        have hexp1 : ∀ x ∈ PX,
            (((Y \ Finset.univ.image x).card : ℝ) ^ m) =
              ((PY.filter fun y ↦ ∀ i j, x i ≠ y j).card : ℝ) := fun x _ ↦ by
          have hfeq : (PY.filter fun y ↦ ∀ i j, x i ≠ y j) =
              Fintype.piFinset (fun _ : Fin m ↦ Y \ Finset.univ.image x) := by
            ext y
            simp only [PY, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_sdiff,
              Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            exact ⟨fun ⟨hY, hne⟩ j ↦ ⟨hY j, fun i hi ↦ hne i j hi⟩,
              fun h ↦ ⟨fun j ↦ (h j).1, fun i j hij ↦ (h j).2 i hij⟩⟩
          rw [hfeq, Fintype.card_piFinset_const]
          norm_cast
        have hexp2 : ∀ y ∈ PY,
            (((X \ Finset.univ.image y).card : ℝ) ^ r) =
              ((PX.filter fun x ↦ ∀ i j, x i ≠ y j).card : ℝ) := fun y _ ↦ by
          have hfeq : (PX.filter fun x ↦ ∀ i j, x i ≠ y j) =
              Fintype.piFinset (fun _ : Fin r ↦ X \ Finset.univ.image y) := by
            ext x
            simp only [PX, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_sdiff,
              Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            exact ⟨fun ⟨hX, hne⟩ i ↦ ⟨hX i, fun j hj ↦ hne i j hj.symm⟩,
              fun h ↦ ⟨fun i ↦ (h i).1, fun i j hij ↦ (h i).2 j hij.symm⟩⟩
          rw [hfeq, Fintype.card_piFinset_const]
          norm_cast
        rw [Finset.sum_congr rfl hexp1, Finset.sum_congr rfl hexp2]
        simp_rw [← Finset.sum_boole, Finset.sum_comm (s := PX)]
      -- Step 1: For each `u ∈ D`, bound `L(b - 1, c - 1; B \ {u}, C \ {u})` by coupling + Lp!
      let α_u : Ω → ℝ := fun u ↦
        ((∑ y ∈ Fintype.piFinset (fun _ : Fin (b - 1) ↦ C),
          (((B.erase u) \ Finset.univ.image y).card : ℝ) ^ (c - 1)) /
          ((C.card : ℝ) ^ (b - 1))) ^ (t / ((b - 1 : ℕ) : ℝ))
      have hα_nn : ∀ u ∈ D, 0 ≤ α_u u := fun u _ ↦
        Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (by positivity)) _
      have hcouple_u : ∀ u ∈ D,
          (bicliqueListCount (b - 1) (c - 1) (B.erase u) (C.erase u)) ^
            (t / ((b - 1 : ℕ) : ℝ)) ≤
          (((C.card - 1 : ℕ) : ℝ) ^ t) * α_u u := fun u hu ↦ by
        rw [hswap_gen (b - 1) (c - 1) (B.erase u) (C.erase u)]
        have hcpl := sum_sdiff_image_pow_erase_le C (hDC hu) (b - 1) (c - 1) (B.erase u)
          (Finset.notMem_erase u B)
        have hdiv :
            (∑ y' ∈ Fintype.piFinset (fun _ : Fin (b - 1) ↦ C.erase u),
              (((B.erase u) \ Finset.univ.image y').card : ℝ) ^ (c - 1)) ≤
            (((C.card - 1 : ℕ) : ℝ) ^ (b - 1)) *
              ((∑ y ∈ Fintype.piFinset (fun _ : Fin (b - 1) ↦ C),
                (((B.erase u) \ Finset.univ.image y).card : ℝ) ^ (c - 1)) /
                ((C.card : ℝ) ^ (b - 1))) := by
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          linarith
        have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hdiv
          (by positivity : (0 : ℝ) ≤ t / ((b - 1 : ℕ) : ℝ))
        refine hrpow.trans (le_of_eq ?_)
        rw [Real.mul_rpow (by positivity) (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (by positivity)), ← Real.rpow_natCast _ (b - 1), ← Real.rpow_mul hC1_r.le,
          mul_div_cancel₀ _ hb1_pos_r.ne']
      have hlhs_step1 :
          (∑ u ∈ D, (bicliqueListCount (b - 1) (c - 1) (B.erase u) (C.erase u)) ^
            (t / ((b - 1 : ℕ) : ℝ))) ^ k ≤
          (((C.card - 1 : ℕ) : ℝ) ^ (k * t)) *
            ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ D), ∏ i : Fin k, α_u (x i) := by
        have hsum_u := Finset.sum_le_sum hcouple_u
        rw [← Finset.mul_sum] at hsum_u
        have hpow_k := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _) hsum_u k
        refine hpow_k.trans (le_of_eq ?_)
        rw [mul_pow, ← Real.rpow_natCast (((C.card - 1 : ℕ) : ℝ) ^ t) k,
          ← Real.rpow_mul hC1_r.le, mul_comm t (k : ℝ)]
        congr 1
        rw [Finset.sum_prod_piFinset D (fun (_ : Fin k) u ↦ α_u u), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      -- Step 2: Bound `((C.card - 1) ^ (k * t)) * (D.card ^ k)` via expectation + Jensen.
      let PD := Fintype.piFinset (fun _ : Fin k ↦ D)
      have hPD_ne : PD.Nonempty := Finset.Nonempty.piFinset_const hD_ne
      have hjensen :
          (((D.card : ℝ) ^ k) * (((C.card - 1 : ℕ) : ℝ) ^ (k * t))) ≤
            ((C.card : ℝ) ^ (((k : ℝ) - 1) * t)) *
              ∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t) := by
        have hmean := mean_sdiff_card_piFinset_ge hDC hD_ne hk1
        have hrpow := Real.rpow_le_rpow (by positivity) hmean (by linarith : 0 ≤ t)
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _),
          ← Real.rpow_natCast (D.card : ℝ) k, ← Real.rpow_mul hD_r.le,
          ← Real.rpow_natCast ((C.card - 1 : ℕ) : ℝ) k, ← Real.rpow_mul hC1_r.le,
          ← Real.rpow_natCast (C.card : ℝ) (k - 1), ← Real.rpow_mul hC_r.le] at hrpow
        have hpm := rpow_sum_le_card_rpow_mul_sum_rpow hPD_ne
          (fun x ↦ ((C \ Finset.univ.image x).card : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) ht1
        have hPD_card : (PD.card : ℝ) = (D.card : ℝ) ^ k := by
          rw [Fintype.card_piFinset_const]; norm_cast
        rw [hPD_card, ← Real.rpow_natCast (D.card : ℝ) k, ← Real.rpow_mul hD_r.le] at hpm
        have hcomb := hrpow.trans (mul_le_mul_of_nonneg_left hpm (by positivity))
        have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [hk1_cast] at hcomb
        -- Cancel `D.card ^ (k * (t - 1))` by multiplying by `D.card ^ (k * (1 - t))`!
        have hmul := mul_le_mul_of_nonneg_left hcomb
          (Real.rpow_pos_of_pos hD_r ((k : ℝ) * (1 - t))).le
        have hlhs_eq :
            ((D.card : ℝ) ^ ((k : ℝ) * (1 - t))) *
              (((D.card : ℝ) ^ ((k : ℝ) * t)) * (((C.card - 1 : ℕ) : ℝ) ^ ((k : ℝ) * t))) =
              (((D.card : ℝ) ^ k) * (((C.card - 1 : ℕ) : ℝ) ^ ((k : ℝ) * t))) := by
          rw [← mul_assoc, ← Real.rpow_add hD_r, ← Real.rpow_natCast (D.card : ℝ) k]
          congr 2; ring
        have hrhs_eq :
            ((D.card : ℝ) ^ ((k : ℝ) * (1 - t))) *
              (((C.card : ℝ) ^ (((k : ℝ) - 1) * t)) *
                (((D.card : ℝ) ^ ((k : ℝ) * (t - 1))) *
                  ∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t))) =
              ((C.card : ℝ) ^ (((k : ℝ) - 1) * t)) *
                ∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t) := by
          have hd_canc : ((D.card : ℝ) ^ ((k : ℝ) * (1 - t))) *
              ((D.card : ℝ) ^ ((k : ℝ) * (t - 1))) = 1 := by
            rw [← Real.rpow_add hD_r]
            have h0 : (k : ℝ) * (1 - t) + (k : ℝ) * (t - 1) = 0 := by ring
            rw [h0, Real.rpow_zero]
          calc
            ((D.card : ℝ) ^ ((k : ℝ) * (1 - t))) *
                (((C.card : ℝ) ^ (((k : ℝ) - 1) * t)) *
                  (((D.card : ℝ) ^ ((k : ℝ) * (t - 1))) *
                    ∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t)))
                = (((D.card : ℝ) ^ ((k : ℝ) * (1 - t))) *
                    ((D.card : ℝ) ^ ((k : ℝ) * (t - 1)))) *
                    (((C.card : ℝ) ^ (((k : ℝ) - 1) * t)) *
                      ∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t)) := by ring
            _ = _ := by rw [hd_canc, one_mul]
        rwa [hlhs_eq, hrhs_eq] at hmul
      -- Step 3: Apply Corollary 4.5 with `g ℓ = ((C.card - ℓ : ℕ) : ℝ) ^ t`!
      let g_card : ℕ → ℝ := fun ℓ ↦ (((C.card - ℓ : ℕ) : ℝ) ^ t)
      have hg_eq : ∀ x ∈ PD, ((C \ Finset.univ.image x).card : ℝ) ^ t =
          g_card (Finset.univ.image x).card := fun x hx ↦ by
        have himC : Finset.univ.image x ⊆ C := by
          intro u hu
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact hDC (Fintype.mem_piFinset.mp hx i)
        dsimp only [g_card]
        rw [Finset.card_sdiff_of_subset himC]
      have hg_anti : ∀ ℓ₁ ℓ₂, 1 ≤ ℓ₁ → ℓ₁ ≤ ℓ₂ → ℓ₂ ≤ min D.card k →
          g_card ℓ₂ ≤ g_card ℓ₁ := fun ℓ₁ ℓ₂ _ h12 _ ↦
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (by linarith)
      have hcor45 := Finset.sum_antitone_distinctCard_mul_prod_ge hk1 D hα_nn hg_anti
      have hg_sum :
          (∑ x ∈ PD, g_card (Finset.univ.image x).card) =
            ∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t) :=
        Finset.sum_congr rfl fun x hx ↦ (hg_eq x hx).symm
      have hg_mul :
          (∑ x ∈ PD, g_card (Finset.univ.image x).card * ∏ i : Fin k, α_u (x i)) =
            ∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t) * ∏ i : Fin k, α_u (x i) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [hg_eq x hx]
      rw [hg_sum, hg_mul] at hcor45
      -- Step 4: Bound `α_u u` by Lp monotonicity (`c - 1 ≤ c`)!
      have hLp_u : ∀ u ∈ D,
          α_u u ≤ ((C.card : ℝ) ^ (- (t * ((c - 1 : ℕ) : ℝ) / (c : ℝ)))) *
            (bicliqueListCount (b - 1) c (B.erase u) C) ^
              (t * ((c - 1 : ℕ) : ℝ) / ((c : ℝ) * ((b - 1 : ℕ) : ℝ))) := fun u _ ↦ by
        rw [bicliqueListCount_swap (b - 1) c (B.erase u) C]
        unfold bicliqueListCount
        rcases eq_or_lt_of_le hc1 with rfl | hc2
        · -- Case `c = 1`: `c - 1 = 0`, both sides equal `1`!
          dsimp only [α_u]
          simp only [Nat.sub_self, pow_zero, Finset.sum_const, Fintype.card_piFinset_const,
            nsmul_eq_mul, mul_one, Nat.cast_pow, div_self (pow_ne_zero (b - 1) hC_r.ne'),
            Real.one_rpow, Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.rpow_zero,
            le_rfl]
        · -- Case `2 ≤ c`: apply `rpow_sum_le_card_rpow_mul_sum_rpow` with `p = c / (c - 1) > 1`!
          let PC := Fintype.piFinset (fun _ : Fin (b - 1) ↦ C)
          have hPC_ne : PC.Nonempty :=
            Finset.Nonempty.piFinset_const (Finset.card_pos.mp hC_pos)
          have hc1_pos_r : (0 : ℝ) < (c - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          let p : ℝ := (c : ℝ) / ((c - 1 : ℕ) : ℝ)
          have hp_gt1 : 1 ≤ p := by
            dsimp [p]
            rw [one_le_div hc1_pos_r]
            exact_mod_cast (show c - 1 ≤ c by omega)
          have hpm := rpow_sum_le_card_rpow_mul_sum_rpow hPC_ne
            (fun y ↦ (((B.erase u) \ Finset.univ.image y).card : ℝ) ^ (c - 1))
            (fun _ _ ↦ by positivity) hp_gt1
          have hPC_c : (PC.card : ℝ) = (C.card : ℝ) ^ (b - 1) := by
            rw [Fintype.card_piFinset_const]; norm_cast
          have hpow_c : ∀ y ∈ PC,
              ((((B.erase u) \ Finset.univ.image y).card : ℝ) ^ (c - 1)) ^ p =
                (((B.erase u) \ Finset.univ.image y).card : ℝ) ^ c := fun y _ ↦ by
            rw [← Real.rpow_natCast _ (c - 1), ← Real.rpow_mul (Nat.cast_nonneg _),
              ← Real.rpow_natCast _ c]
            congr 1
            dsimp [p]; field_simp [hc1_pos_r.ne']
          have hsum_c :
              (∑ y ∈ PC, ((((B.erase u) \ Finset.univ.image y).card : ℝ) ^ (c - 1)) ^ p) =
                ∑ y ∈ PC, (((B.erase u) \ Finset.univ.image y).card : ℝ) ^ c :=
            Finset.sum_congr rfl hpow_c
          rw [hPC_c, hsum_c] at hpm
          have hS1_nn :
              0 ≤ ∑ y ∈ PC, (((B.erase u) \ Finset.univ.image y).card : ℝ) ^ (c - 1) :=
            Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _
          have hS2_nn :
              0 ≤ ∑ y ∈ PC, (((B.erase u) \ Finset.univ.image y).card : ℝ) ^ c :=
            Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _
          have hrpow_inv := Real.rpow_le_rpow (Real.rpow_nonneg hS1_nn p) hpm
            (by positivity : (0 : ℝ) ≤ ((c - 1 : ℕ) : ℝ) / (c : ℝ))
          have hlhs_p :
              ((∑ y ∈ PC, (((B.erase u) \ Finset.univ.image y).card : ℝ) ^ (c - 1)) ^ p) ^
                (((c - 1 : ℕ) : ℝ) / (c : ℝ)) =
              ∑ y ∈ PC, (((B.erase u) \ Finset.univ.image y).card : ℝ) ^ (c - 1) := by
            rw [← Real.rpow_mul hS1_nn]
            dsimp [p]
            have h1 : (c : ℝ) / ((c - 1 : ℕ) : ℝ) * (((c - 1 : ℕ) : ℝ) / (c : ℝ)) = 1 := by
              field_simp [hc1_pos_r.ne', hc_pos_r.ne']
            rw [h1, Real.rpow_one]
          rw [hlhs_p, Real.mul_rpow (by positivity) hS2_nn,
            ← Real.rpow_natCast (C.card : ℝ) (b - 1), ← Real.rpow_mul hC_r.le,
            ← Real.rpow_mul hC_r.le] at hrpow_inv
          have hdiv_c := div_le_div_of_nonneg_right hrpow_inv
            (by positivity : (0 : ℝ) ≤ (C.card : ℝ) ^ (b - 1))
          have hrpow_t := Real.rpow_le_rpow
            (div_nonneg hS1_nn (by positivity))
            hdiv_c (by positivity : (0 : ℝ) ≤ t / ((b - 1 : ℕ) : ℝ))
          refine hrpow_t.trans (le_of_eq ?_)
          have hdiv_eq :
              ((C.card : ℝ) ^ ((((b - 1 : ℕ) : ℝ) * (p - 1)) * (((c - 1 : ℕ) : ℝ) / (c : ℝ))) *
                (∑ y ∈ PC, (((B.erase u) \ Finset.univ.image y).card : ℝ) ^ c) ^
                  (((c - 1 : ℕ) : ℝ) / (c : ℝ))) / ((C.card : ℝ) ^ (b - 1)) =
              ((C.card : ℝ) ^ (- (((b - 1 : ℕ) : ℝ) * ((c - 1 : ℕ) : ℝ) / (c : ℝ)))) *
                (∑ y ∈ PC, (((B.erase u) \ Finset.univ.image y).card : ℝ) ^ c) ^
                  (((c - 1 : ℕ) : ℝ) / (c : ℝ)) := by
            rw [mul_div_right_comm, ← Real.rpow_natCast (C.card : ℝ) (b - 1),
              ← Real.rpow_sub hC_r]
            congr 2
            dsimp [p]
            field_simp [hc1_pos_r.ne', hc_pos_r.ne']
            ring
          rw [hdiv_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hS2_nn _),
            ← Real.rpow_mul hC_r.le, ← Real.rpow_mul hS2_nn]
          congr 2
          · field_simp [hb1_pos_r.ne', hc_pos_r.ne']
          · field_simp [hb1_pos_r.ne', hc_pos_r.ne']
      -- Assemble Steps 1–4!
      have hprod_Lp : ∀ x ∈ PD,
          (∏ i : Fin k, α_u (x i)) ≤
            ((C.card : ℝ) ^ (- ((k : ℝ) * t * ((c - 1 : ℕ) : ℝ) / (c : ℝ)))) *
              ∏ i : Fin k, (bicliqueListCount (b - 1) c (B.erase (x i)) C) ^
                (t * ((c - 1 : ℕ) : ℝ) / ((c : ℝ) * ((b - 1 : ℕ) : ℝ))) := fun x hx ↦ by
        have hxD := Fintype.mem_piFinset.mp hx
        have hp := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ hα_nn (x i) (hxD i))
          (fun i _ ↦ hLp_u (x i) (hxD i))
        refine hp.trans (le_of_eq ?_)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast _ k, ← Real.rpow_mul hC_r.le]
        congr 2; ring
      have hDk_pos : (0 : ℝ) < (D.card : ℝ) ^ k := pow_pos hD_r k
      have hcomb12 :
          ((D.card : ℝ) ^ k) *
              ((((C.card - 1 : ℕ) : ℝ) ^ ((k : ℝ) * t)) * ∑ x ∈ PD, ∏ i : Fin k, α_u (x i)) ≤
            ((C.card : ℝ) ^ (((k : ℝ) - 1) * t)) *
              ((D.card : ℝ) ^ k * ∑ x ∈ PD,
                (((C \ Finset.univ.image x).card : ℝ) ^ t) * ∏ i : Fin k, α_u (x i)) := by
        calc
          ((D.card : ℝ) ^ k) *
              ((((C.card - 1 : ℕ) : ℝ) ^ ((k : ℝ) * t)) * ∑ x ∈ PD, ∏ i : Fin k, α_u (x i))
              = (((D.card : ℝ) ^ k) * (((C.card - 1 : ℕ) : ℝ) ^ ((k : ℝ) * t))) *
                  ∑ x ∈ PD, ∏ i : Fin k, α_u (x i) := by ring
          _ ≤ (((C.card : ℝ) ^ (((k : ℝ) - 1) * t)) *
                ∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t)) *
                ∑ x ∈ PD, ∏ i : Fin k, α_u (x i) :=
              mul_le_mul_of_nonneg_right hjensen
                (Finset.sum_nonneg fun x hx ↦ Finset.prod_nonneg fun i _ ↦
                  hα_nn (x i) (Fintype.mem_piFinset.mp hx i))
          _ = ((C.card : ℝ) ^ (((k : ℝ) - 1) * t)) *
                ((∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t)) *
                  ∑ x ∈ PD, ∏ i : Fin k, α_u (x i)) := by ring
          _ ≤ ((C.card : ℝ) ^ (((k : ℝ) - 1) * t)) *
                ((D.card : ℝ) ^ k * ∑ x ∈ PD,
                  (((C \ Finset.univ.image x).card : ℝ) ^ t) * ∏ i : Fin k, α_u (x i)) :=
              mul_le_mul_of_nonneg_left hcor45 (by positivity)
      have hdiv_Dk :
          (((C.card - 1 : ℕ) : ℝ) ^ ((k : ℝ) * t)) * (∑ x ∈ PD, ∏ i : Fin k, α_u (x i)) ≤
            ((C.card : ℝ) ^ (((k : ℝ) - 1) * t)) *
              ∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t) * ∏ i : Fin k, α_u (x i) := by
        refine le_of_mul_le_mul_left ?_ hDk_pos
        linarith
      refine hlhs_step1.trans (hdiv_Dk.trans ?_)
      have hsum_Lp :
          (∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t) * ∏ i : Fin k, α_u (x i)) ≤
            ((C.card : ℝ) ^ (- ((k : ℝ) * t * ((c - 1 : ℕ) : ℝ) / (c : ℝ)))) *
              ∑ x ∈ PD, (((C \ Finset.univ.image x).card : ℝ) ^ t) *
                ∏ i : Fin k, (bicliqueListCount (b - 1) c (B.erase (x i)) C) ^
                  (t * ((c - 1 : ℕ) : ℝ) / ((c : ℝ) * ((b - 1 : ℕ) : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hm := mul_le_mul_of_nonneg_left (hprod_Lp x hx)
          (Real.rpow_nonneg (Nat.cast_nonneg (C \ Finset.univ.image x).card) t)
        linarith
      refine (mul_le_mul_of_nonneg_left hsum_Lp (by positivity)).trans (le_of_eq ?_)
      rw [← mul_assoc, ← Real.rpow_add hC_r]
      congr 2
      have hc1_sub : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
        rw [Nat.cast_sub hc1, Nat.cast_one]
      rw [hc1_sub]
      field_simp [hc_pos_r.ne']
      ring

/-- Binomial expansion of `∑_{x ∈ A^m} |((C \ S₀) \ Im(x))|^t ∏_{i = 1}^m g(x_i)` along the
partition `A = (A ∩ C) ⊔ (A \ C)`. -/
private theorem sum_piFinset_inter_sdiff_binomial {Ω : Type*} [DecidableEq Ω] (A C : Finset Ω)
    (t : ℝ) (g : Ω → ℝ) (m : ℕ) :
    ∀ S₀ : Finset Ω,
      (∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ A),
          ((((C \ S₀) \ Finset.univ.image x).card : ℝ) ^ t) * ∏ i : Fin m, g (x i)) =
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
          (∑ y ∈ Fintype.piFinset (fun _ : Fin k ↦ A ∩ C),
            ((((C \ S₀) \ Finset.univ.image y).card : ℝ) ^ t) * ∏ j : Fin k, g (y j)) *
          (∑ v ∈ A \ C, g v) ^ (m - k) := by
  let D := A ∩ C
  let E := A \ C
  have hDE_disj : Disjoint D E :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hDE_union : D ∪ E = A := by
    ext u; by_cases hu : u ∈ C <;> simp [D, E]
  let H : Finset Ω → ℕ → ℝ := fun S₀ k ↦
    ∑ y ∈ Fintype.piFinset (fun _ : Fin k ↦ D),
      ((((C \ S₀) \ Finset.univ.image y).card : ℝ) ^ t) * ∏ j : Fin k, g (y j)
  let GE : ℝ := ∑ v ∈ E, g v
  induction m with
  | zero =>
    intro S₀
    simp
  | succ m ihm =>
    intro S₀
    change (∑ x ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ A),
        ((((C \ S₀) \ Finset.univ.image x).card : ℝ) ^ t) * ∏ i : Fin (m + 1), g (x i)) =
      ∑ k ∈ Finset.range (m + 2), (Nat.choose (m + 1) k : ℝ) * H S₀ k * GE ^ (m + 1 - k)
    rw [sum_piFinset_succ A m, ← hDE_union, Finset.sum_union hDE_disj]
    have hH_rec : ∀ k : ℕ, H S₀ (k + 1) = ∑ a ∈ D, g a * H (insert a S₀) k := fun k ↦ by
      dsimp only [H]
      rw [sum_piFinset_succ D k]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [image_univ_fin_cons, prod_univ_fin_cons]
      have hsdiff_eq : (C \ S₀) \ insert a (Finset.univ.image y) =
          (C \ insert a S₀) \ Finset.univ.image y := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]; tauto
      rw [hsdiff_eq]; ring
    have hD_part :
        (∑ a ∈ D, ∑ w ∈ Fintype.piFinset (fun _ : Fin m ↦ A),
          ((((C \ S₀) \ Finset.univ.image (Fin.cons a w)).card : ℝ) ^ t) *
            ∏ i : Fin (m + 1), g ((Fin.cons a w : Fin (m + 1) → Ω) i)) =
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * H S₀ (k + 1) * GE ^ (m - k) := by
      have ha_eq : ∀ a ∈ D,
          (∑ w ∈ Fintype.piFinset (fun _ : Fin m ↦ A),
            ((((C \ S₀) \ Finset.univ.image (Fin.cons a w)).card : ℝ) ^ t) *
              ∏ i : Fin (m + 1), g ((Fin.cons a w : Fin (m + 1) → Ω) i)) =
          g a * ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℝ) * H (insert a S₀) k * GE ^ (m - k) := fun a _ ↦ by
        rw [← ihm (insert a S₀), Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [image_univ_fin_cons, prod_univ_fin_cons]
        have hsdiff_eq : (C \ S₀) \ insert a (Finset.univ.image w) =
            (C \ insert a S₀) \ Finset.univ.image w := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]; tauto
        rw [hsdiff_eq]; ring
      rw [Finset.sum_congr rfl ha_eq]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hH_rec k, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hE_part :
        (∑ a ∈ E, ∑ w ∈ Fintype.piFinset (fun _ : Fin m ↦ A),
          ((((C \ S₀) \ Finset.univ.image (Fin.cons a w)).card : ℝ) ^ t) *
            ∏ i : Fin (m + 1), g ((Fin.cons a w : Fin (m + 1) → Ω) i)) =
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * H S₀ k * GE ^ (m + 1 - k) := by
      have ha_eq : ∀ a ∈ E,
          (∑ w ∈ Fintype.piFinset (fun _ : Fin m ↦ A),
            ((((C \ S₀) \ Finset.univ.image (Fin.cons a w)).card : ℝ) ^ t) *
              ∏ i : Fin (m + 1), g ((Fin.cons a w : Fin (m + 1) → Ω) i)) =
          g a * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * H S₀ k * GE ^ (m - k) :=
        fun a ha ↦ by
          have ha_notC : a ∉ C := (Finset.mem_sdiff.mp ha).2
          rw [← ihm S₀, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [image_univ_fin_cons, prod_univ_fin_cons]
          have hsdiff_eq : (C \ S₀) \ insert a (Finset.univ.image w) =
              (C \ S₀) \ Finset.univ.image w := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨⟨hzC, hzS⟩, hz_ins⟩ ↦ ⟨⟨hzC, hzS⟩, fun h ↦ hz_ins (Or.inr h)⟩,
              fun ⟨⟨hzC, hzS⟩, hzw⟩ ↦ ⟨⟨hzC, hzS⟩, fun h ↦
                h.elim (fun hza ↦ ha_notC (hza ▸ hzC)) hzw⟩⟩
          rw [hsdiff_eq]; ring
      rw [Finset.sum_congr rfl ha_eq, ← Finset.sum_mul]
      change GE * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * H S₀ k * GE ^ (m - k) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hpow : m + 1 - k = (m - k) + 1 := by
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        omega
      rw [hpow, pow_succ]
      ring
    rw [hDE_union, hD_part, hE_part]
    -- Pascal's triangle identity combining the two range sums:
    rw [Finset.sum_range_succ' _ (m + 1), Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero]
    conv_lhs =>
      arg 2
      rw [Finset.sum_range_succ' _ m, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero]
    rw [Finset.sum_range_succ _ m, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
      mul_one]
    rw [Finset.sum_range_succ _ m, Nat.choose_self, Nat.cast_one, one_mul,
      show m + 1 - (m + 1) = 0 by omega, pow_zero, mul_one]
    have hmid :
        (∑ k ∈ Finset.range m, (m.choose k : ℝ) * H S₀ (k + 1) * GE ^ (m - k)) +
            (∑ k ∈ Finset.range m, (m.choose (k + 1) : ℝ) * H S₀ (k + 1) *
              GE ^ (m + 1 - (k + 1))) =
          ∑ k ∈ Finset.range m,
            ((m + 1).choose (k + 1) : ℝ) * H S₀ (k + 1) * GE ^ (m + 1 - (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]
      ring
    linarith

/-- **Sah–Sawhney–Stoner–Zhao Lemma 4.8** (local triangle inequality for proper list colorings):
for finite color lists `A, B, C ⊆ Ω` and integers `b ≥ 2`, `c ≥ 2`, `max b c ≤ a`,
`∑_{u ∈ A} L(b - 1, c - 1; B \ {u}, C \ {u})^{a / (b + c - 2)} ≤
L(a, b; A, B)^{(c - 1) / (b(b + c - 2))} * L(a, c; A, C)^{(b - 1) / (c(b + c - 2))} *
L(b, c; B, C)^{a(b - 1)(c - 1) / (bc(b + c - 2))}`. -/
theorem bicliqueListCount_triangle_sum_le {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    {a b c : ℕ} (hb2 : 2 ≤ b) (hc2 : 2 ≤ c) (_hba : b ≤ a) (hca : c ≤ a) (A B C : Finset Ω) :
    (∑ u ∈ A, (bicliqueListCount (b - 1) (c - 1) (B.erase u) (C.erase u)) ^
        ((a : ℝ) / ((b + c - 2 : ℕ) : ℝ))) ≤
      (bicliqueListCount a b A B) ^ (((c - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b + c - 2 : ℕ) : ℝ))) *
        (bicliqueListCount a c A C) ^ (((b - 1 : ℕ) : ℝ) / ((c : ℝ) * ((b + c - 2 : ℕ) : ℝ))) *
        (bicliqueListCount b c B C) ^
          (((a : ℝ) * ((b - 1 : ℕ) : ℝ) * ((c - 1 : ℕ) : ℝ)) /
            ((b : ℝ) * (c : ℝ) * ((b + c - 2 : ℕ) : ℝ))) := by
  have ha_pos_r : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos_r : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hc_pos_r : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
  have hb1_pos_r : (0 : ℝ) < (b - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hc1_pos_r : (0 : ℝ) < (c - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hbc2_pos_r : (0 : ℝ) < (b + c - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  by_cases hC_em : C = ∅
  · subst hC_em
    have hlhs0 :
        (∑ u ∈ A, (bicliqueListCount (b - 1) (c - 1) (B.erase u) ((∅ : Finset Ω).erase u)) ^
          ((a : ℝ) / ((b + c - 2 : ℕ) : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hbic0 : bicliqueListCount (b - 1) (c - 1) (B.erase u) ∅ = 0 := by
        unfold bicliqueListCount
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [zero_pow (by omega : b - 1 ≠ 0)]
      rw [Finset.erase_empty, hbic0, Real.zero_rpow (by positivity)]
    rw [hlhs0]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _)
      (Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _))
      (Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _)
  · have hC_ne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC_em
    have hC_pos_r : (0 : ℝ) < C.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hC_ne)
    let t : ℝ := (a : ℝ) * ((b - 1 : ℕ) : ℝ) / ((b + c - 2 : ℕ) : ℝ)
    have ht1 : 1 ≤ t := by
      dsimp [t]
      rw [one_le_div hbc2_pos_r]
      have hnat : b + c - 2 ≤ a * (b - 1) := by
        have h1 : c ≤ a := hca
        have h2 : b - 2 ≤ a * (b - 2) := Nat.le_mul_of_pos_left _ (by omega)
        have h3 : a * (b - 1) = a * (b - 2) + a := by
          have hb_eq : b - 1 = (b - 2) + 1 := by omega
          rw [hb_eq, Nat.mul_add, Nat.mul_one]
        omega
      exact_mod_cast hnat
    let f : Ω → ℝ := fun u ↦
      (bicliqueListCount (b - 1) (c - 1) (B.erase u) (C.erase u)) ^
        (t / ((b - 1 : ℕ) : ℝ))
    let g : Ω → ℝ := fun u ↦
      (bicliqueListCount (b - 1) c (B.erase u) C) ^
        (t * ((c - 1 : ℕ) : ℝ) / ((c : ℝ) * ((b - 1 : ℕ) : ℝ)))
    have hf_eq : ∀ u : Ω,
        (bicliqueListCount (b - 1) (c - 1) (B.erase u) (C.erase u)) ^
          ((a : ℝ) / ((b + c - 2 : ℕ) : ℝ)) = f u := fun u ↦ by
      dsimp only [f, t]
      congr 1; field_simp [hb1_pos_r.ne']
    have hg_eq : ∀ u : Ω,
        g u = (bicliqueListCount (b - 1) c (B.erase u) C) ^
          (((a : ℝ) * ((c - 1 : ℕ) : ℝ)) / ((c : ℝ) * ((b + c - 2 : ℕ) : ℝ))) := fun u ↦ by
      dsimp only [g, t]
      congr 1; field_simp [hb1_pos_r.ne', hc_pos_r.ne', hbc2_pos_r.ne']
    simp_rw [hf_eq]
    -- Step 1: Bound `(∑_{u ∈ A} f u)^c` via `A = (A ∩ C) ⊔ (A \ C)` + Lemma 4.7 + Lemma 4.6!
    let D := A ∩ C
    let E := A \ C
    have hDE_disj : Disjoint D E :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hDE_union : D ∪ E = A := by
      ext u; by_cases hu : u ∈ C <;> simp [D, E]
    have hE_pt : ∀ v ∈ E, f v ≤ ((C.card : ℝ) ^ (t / (c : ℝ))) * g v := fun v hv ↦ by
      have hv_notC : v ∉ C := (Finset.mem_sdiff.mp hv).2
      dsimp only [f, g]
      rw [Finset.erase_eq_of_notMem hv_notC]
      -- Swap arguments and apply `bicliqueListCount_rpow_le` for `0 ≤ c - 1 ≤ c`.
      rw [bicliqueListCount_swap (b - 1) (c - 1) (B.erase v) C,
        bicliqueListCount_swap (b - 1) c (B.erase v) C]
      have h46 := bicliqueListCount_rpow_le (b - 1) (Nat.zero_le (c - 1))
        (by omega : c - 1 ≤ c) (by omega : 0 < c) C (B.erase v)
      have hL0 : bicliqueListCount 0 (b - 1) C (B.erase v) = ((C.card : ℝ) ^ (b - 1)) := by
        unfold bicliqueListCount
        simp
      rw [hL0, show c - (c - 1) = 1 by omega, Nat.sub_zero, Nat.sub_zero, Nat.cast_one] at h46
      have hrpow := Real.rpow_le_rpow (bicliqueListCount_nonneg _ _ _ _) h46
        (by positivity : (0 : ℝ) ≤ t / ((b - 1 : ℕ) : ℝ))
      refine hrpow.trans (le_of_eq ?_)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _),
        ← Real.rpow_natCast (C.card : ℝ) (b - 1), ← Real.rpow_mul hC_pos_r.le,
        ← Real.rpow_mul hC_pos_r.le, ← Real.rpow_mul (bicliqueListCount_nonneg _ _ _ _)]
      congr 2
      · field_simp [hb1_pos_r.ne', hc_pos_r.ne']
      · field_simp [hb1_pos_r.ne', hc_pos_r.ne']
    have hE_sum : (∑ v ∈ E, f v) ≤ ((C.card : ℝ) ^ (t / (c : ℝ))) * ∑ v ∈ E, g v := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hE_pt
    have hpow_c_le :
        (∑ u ∈ A, f u) ^ c ≤
          ∑ x ∈ Fintype.piFinset (fun _ : Fin c ↦ A),
            (((C \ Finset.univ.image x).card : ℝ) ^ t) * ∏ i : Fin c, g (x i) := by
      have hbin := sum_piFinset_inter_sdiff_binomial A C t g c ∅
      simp only [Finset.sdiff_empty] at hbin
      rw [← hDE_union, Finset.sum_union hDE_disj, add_pow, hDE_union, hbin]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_le : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hD_k :
          (∑ u ∈ D, f u) ^ k ≤
            ((C.card : ℝ) ^ (((k : ℝ) / (c : ℝ) - 1) * t)) *
              ∑ y ∈ Fintype.piFinset (fun _ : Fin k ↦ D),
                (((C \ Finset.univ.image y).card : ℝ) ^ t) * ∏ j : Fin k, g (y j) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hpi0 : Fintype.piFinset (fun _ : Fin 0 ↦ D) = {Fin.elim0} := by
            ext y
            simp only [Fintype.mem_piFinset, Finset.mem_singleton]
            exact ⟨fun _ ↦ Subsingleton.elim y Fin.elim0, fun _ i ↦ i.elim0⟩
          have him0 : Finset.univ.image (Fin.elim0 : Fin 0 → Ω) = ∅ := rfl
          rw [pow_zero, hpi0, Finset.sum_singleton, him0, Finset.sdiff_empty, Fin.prod_univ_zero,
            mul_one, Nat.cast_zero, zero_div, zero_sub, neg_one_mul, ← Real.rpow_add hC_pos_r,
            neg_add_cancel, Real.rpow_zero]
        · exact bicliqueListCount_slice_pow_le Finset.inter_subset_right hb2 (by omega) hk_pos ht1
      have hE_ck :
          (∑ v ∈ E, f v) ^ (c - k) ≤
            ((C.card : ℝ) ^ ((1 - (k : ℝ) / (c : ℝ)) * t)) * (∑ v ∈ E, g v) ^ (c - k) := by
        have hp := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _) hE_sum (c - k)
        refine hp.trans (le_of_eq ?_)
        rw [mul_pow, ← Real.rpow_natCast _ (c - k), ← Real.rpow_mul hC_pos_r.le]
        congr 2
        have hck : ((c - k : ℕ) : ℝ) = (c : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
        rw [hck]; field_simp [hc_pos_r.ne']
      have hmul := mul_le_mul hD_k hE_ck
        (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
          (bicliqueListCount_nonneg _ _ _ _) _) _)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦
            Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _)))
      have hmul_ch := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg (c.choose k))
      refine hmul_ch.trans (le_of_eq ?_)
      have hcanc :
          ((C.card : ℝ) ^ (((k : ℝ) / (c : ℝ) - 1) * t)) *
            ((C.card : ℝ) ^ ((1 - (k : ℝ) / (c : ℝ)) * t)) = 1 := by
        rw [← Real.rpow_add hC_pos_r]
        have h0 : ((k : ℝ) / (c : ℝ) - 1) * t + (1 - (k : ℝ) / (c : ℝ)) * t = 0 := by ring
        rw [h0, Real.rpow_zero]
      calc
        ((C.card : ℝ) ^ (((k : ℝ) / (c : ℝ) - 1) * t) *
            ∑ y ∈ Fintype.piFinset (fun _ : Fin k ↦ D),
              (((C \ Finset.univ.image y).card : ℝ) ^ t) * ∏ j : Fin k, g (y j)) *
          (((C.card : ℝ) ^ ((1 - (k : ℝ) / (c : ℝ)) * t)) * (∑ v ∈ E, g v) ^ (c - k)) *
          (c.choose k : ℝ)
            = (((C.card : ℝ) ^ (((k : ℝ) / (c : ℝ) - 1) * t)) *
                ((C.card : ℝ) ^ ((1 - (k : ℝ) / (c : ℝ)) * t))) *
              ((c.choose k : ℝ) *
                (∑ y ∈ Fintype.piFinset (fun _ : Fin k ↦ D),
                  (((C \ Finset.univ.image y).card : ℝ) ^ t) * ∏ j : Fin k, g (y j)) *
                (∑ v ∈ E, g v) ^ (c - k)) := by ring
        _ = _ := by rw [hcanc, one_mul]
    -- Step 2: Two-factor Hölder on `A^c`.
    let PA := Fintype.piFinset (fun _ : Fin c ↦ A)
    let wH : Fin 2 → ℝ := ![((b - 1 : ℕ) : ℝ) / ((b + c - 2 : ℕ) : ℝ),
      ((c - 1 : ℕ) : ℝ) / ((b + c - 2 : ℕ) : ℝ)]
    let FH : Fin 2 → (Fin c → Ω) → ℝ :=
      ![fun x ↦ ((C \ Finset.univ.image x).card : ℝ) ^ a,
        fun x ↦ ∏ i : Fin c, (bicliqueListCount (b - 1) c (B.erase (x i)) C) ^
          ((a : ℝ) / (c : ℝ))]
    have hwH_pos : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 < wH j := by
      intro j _; fin_cases j <;> dsimp [wH] <;> positivity
    have hwH_sum : ∑ j ∈ (Finset.univ : Finset (Fin 2)), wH j = 1 := by
      rw [Fin.sum_univ_two]; dsimp [wH]
      rw [← add_div, div_eq_one_iff_eq hbc2_pos_r.ne']
      exact_mod_cast (show (b - 1) + (c - 1) = b + c - 2 by omega)
    have hFH_nn : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ x ∈ PA, 0 ≤ FH j x := by
      intro j _ x _
      fin_cases j
      · dsimp [FH]; positivity
      · dsimp [FH]; exact Finset.prod_nonneg fun _ _ ↦
          Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _
    have hhold := Finset.sum_prod_rpow_le_prod_sum_of_pos PA Finset.univ wH FH
      hwH_pos hwH_sum hFH_nn
    rw [Fin.prod_univ_two] at hhold
    have hlhs_hold :
        (∑ x ∈ PA, ∏ j ∈ (Finset.univ : Finset (Fin 2)), (FH j x) ^ (wH j)) =
          ∑ x ∈ PA, (((C \ Finset.univ.image x).card : ℝ) ^ t) * ∏ i : Fin c, g (x i) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fin.prod_univ_two]
      dsimp [FH, wH]
      congr 1
      · rw [← Real.rpow_natCast _ a, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; dsimp [t]; ring
      · rw [← Real.finsetProd_rpow _ _ fun _ _ ↦
          Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hg_eq (x i), ← Real.rpow_mul (bicliqueListCount_nonneg _ _ _ _)]
        congr 1; field_simp [hc_pos_r.ne', hbc2_pos_r.ne']
    rw [hlhs_hold] at hhold
    have hsum_FH0 : (∑ x ∈ PA, FH 0 x) = bicliqueListCount a c A C := rfl
    have hsum_FH1 :
        (∑ x ∈ PA, FH 1 x) =
          (∑ u ∈ A, (bicliqueListCount (b - 1) c (B.erase u) C) ^ ((a : ℝ) / (c : ℝ))) ^ c := by
      dsimp [FH, PA]
      rw [Finset.sum_prod_piFinset A (fun (_ : Fin c) u ↦
          (bicliqueListCount (b - 1) c (B.erase u) C) ^ ((a : ℝ) / (c : ℝ))),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsum_FH0, hsum_FH1] at hhold
    -- Step 3: Bound the second sum via `bicliqueListCount_local_pow_le`.
    have hloc := bicliqueListCount_local_pow_le (by omega) hca hb2 A B C
    have hloc_rpow := Real.rpow_le_rpow
      (pow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _) b)
      hloc (by positivity : (0 : ℝ) ≤ ((c : ℝ) * ((c - 1 : ℕ) : ℝ)) /
        ((b : ℝ) * ((b + c - 2 : ℕ) : ℝ)))
    have hloc_lhs :
        (((∑ u ∈ A, (bicliqueListCount (b - 1) c (B.erase u) C) ^ ((a : ℝ) / (c : ℝ))) ^ b) ^
          (((c : ℝ) * ((c - 1 : ℕ) : ℝ)) / ((b : ℝ) * ((b + c - 2 : ℕ) : ℝ)))) =
        (((∑ u ∈ A, (bicliqueListCount (b - 1) c (B.erase u) C) ^ ((a : ℝ) / (c : ℝ))) ^ c) ^
          (wH 1)) := by
      dsimp [wH]
      have hS_nn : 0 ≤ ∑ u ∈ A, (bicliqueListCount (b - 1) c (B.erase u) C) ^
          ((a : ℝ) / (c : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _
      rw [← Real.rpow_natCast _ b, ← Real.rpow_natCast _ c,
        ← Real.rpow_mul hS_nn, ← Real.rpow_mul hS_nn]
      congr 1; field_simp [hb_pos_r.ne', hbc2_pos_r.ne']
    rw [hloc_lhs] at hloc_rpow
    have hcomb_c :
        (∑ u ∈ A, f u) ^ c ≤
          ((bicliqueListCount a c A C) ^ (wH 0)) *
            ((((bicliqueListCount b c B C) ^ ((a : ℝ) / (c : ℝ))) ^ (b - 1) *
              bicliqueListCount a b A B) ^
              (((c : ℝ) * ((c - 1 : ℕ) : ℝ)) / ((b : ℝ) * ((b + c - 2 : ℕ) : ℝ)))) :=
      hpow_c_le.trans (hhold.trans (mul_le_mul_of_nonneg_left hloc_rpow
        (Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _)))
    -- Step 4: Take `c`-th roots!
    have hroot := Real.rpow_le_rpow
      (pow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _) c)
      hcomb_c (by positivity : (0 : ℝ) ≤ 1 / (c : ℝ))
    have hroot_lhs :
        (((∑ u ∈ A, f u) ^ c) ^ (1 / (c : ℝ))) = ∑ u ∈ A, f u := by
      rw [← Real.rpow_natCast _ c, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _),
        mul_one_div_cancel hc_pos_r.ne', Real.rpow_one]
    rw [hroot_lhs] at hroot
    refine hroot.trans (le_of_eq ?_)
    have hLAC_nn := bicliqueListCount_nonneg a c A C
    have hLBC_nn := bicliqueListCount_nonneg b c B C
    have hLAB_nn := bicliqueListCount_nonneg a b A B
    rw [Real.mul_rpow (Real.rpow_nonneg hLAC_nn _) (Real.rpow_nonneg (mul_nonneg
      (pow_nonneg (Real.rpow_nonneg hLBC_nn _) _) hLAB_nn) _),
      ← Real.rpow_mul hLAC_nn, ← Real.rpow_mul (mul_nonneg
        (pow_nonneg (Real.rpow_nonneg hLBC_nn _) _) hLAB_nn),
      Real.mul_rpow (pow_nonneg (Real.rpow_nonneg hLBC_nn _) _) hLAB_nn,
      ← Real.rpow_natCast _ (b - 1), ← Real.rpow_mul (Real.rpow_nonneg hLBC_nn _),
      ← Real.rpow_mul hLBC_nn]
    dsimp [wH]
    have eAC : (((b - 1 : ℕ) : ℝ) / ((b + c - 2 : ℕ) : ℝ)) * (1 / (c : ℝ)) =
        ((b - 1 : ℕ) : ℝ) / ((c : ℝ) * ((b + c - 2 : ℕ) : ℝ)) := by ring
    have eAB : (((c : ℝ) * ((c - 1 : ℕ) : ℝ)) / ((b : ℝ) * ((b + c - 2 : ℕ) : ℝ))) *
        (1 / (c : ℝ)) =
        ((c - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b + c - 2 : ℕ) : ℝ)) := by
      field_simp [hc_pos_r.ne', hb_pos_r.ne', hbc2_pos_r.ne']
    have eBC : ((a : ℝ) / (c : ℝ)) * (((b - 1 : ℕ) : ℝ) *
        ((((c : ℝ) * ((c - 1 : ℕ) : ℝ)) / ((b : ℝ) * ((b + c - 2 : ℕ) : ℝ))) *
          (1 / (c : ℝ)))) =
        ((a : ℝ) * ((b - 1 : ℕ) : ℝ) * ((c - 1 : ℕ) : ℝ)) /
          ((b : ℝ) * (c : ℝ) * ((b + c - 2 : ℕ) : ℝ)) := by
      field_simp [hc_pos_r.ne', hb_pos_r.ne', hbc2_pos_r.ne']
    rw [eAC, eBC, eAB]
    ring

end BicliqueListInequalities

end SimpleGraph
