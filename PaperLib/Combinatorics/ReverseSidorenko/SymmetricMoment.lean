module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Surjective Tuple Moments and Distinct-Entry Slice Monotonicity

This module formalizes Section 4.2 of Sah, Sawhney, Stoner, and Zhao, *A reverse Sidorenko
inequality*, Inventiones Mathematicae **221** (2020), 665–711. Given nonnegative weights `α` on a
finite set `D`, we show that the conditional expectation of `∏_{i = 1}^k α(x_i)` on `D^k` given
`|Im(x)| = ℓ` is nonincreasing in `ℓ`, and deduce positive correlation with any antitone function
of `|Im(x)|`.

## Main Definitions

* `Finset.surjTupleSum` — weighted sum `∑_{x ∈ S^k, Im(x) = S} ∏_{i = 1}^k α(x_i)` over surjective
  tuples onto `S`.
* `Finset.surjTupleCount` — number of surjections `Fin k → Finset.range ℓ`.
* `Finset.surjTupleMean` — uniform expectation `f_{k, S}` of `∏_i α(x_i)` over surjections onto `S`.
* `Finset.distinctSliceMean` — average of `∏_i α(x_i)` over `x ∈ D^k` with `|Im(x)| = ℓ`.

## Main Theorems

* `Finset.surjTupleMean_step_ge` — Lemma 4.3 of Sah–Sawhney–Stoner–Zhao (2020):
  `(1 / |S| * ∑_{x ∈ S} α x) * f_{k - 1, S} ≤ f_{k, S}` for `1 ≤ |S| < k`.
* `Finset.surjTupleMean_le_avg_erase` — Lemma 4.4 of Sah–Sawhney–Stoner–Zhao (2020):
  `f_{k, S} ≤ 1 / |S| * ∑_{x ∈ S} f_{k, S \ {x}}` for `2 ≤ |S| ≤ k`.
* `Finset.distinctSliceMean_antitone` — Proposition 4.2 of Sah–Sawhney–Stoner–Zhao (2020):
  `m_{ℓ_2} ≤ m_{ℓ_1}` for `1 ≤ ℓ_1 ≤ ℓ_2 ≤ min(|D|, k)`.
* `Finset.sum_antitone_distinctCard_mul_prod_ge` — Corollary 4.5 of Sah–Sawhney–Stoner–Zhao (2020):
  Chebyshev positive correlation on `D^k` for antitone functions of `|Im(x)|`.
-/


open scoped BigOperators

/-! ### 1. Tuple Support and Surjective Moment Identities -/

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

public section SurjectiveMoments

/-- Weighted sum `∑_{x ∈ S^k, Im(x) = S} ∏_{i = 1}^k α(x_i)` over tuples `Fin k → Ω` whose image
is the entire finite set `S`. -/
@[expose] noncomputable def Finset.surjTupleSum {Ω : Type*} [DecidableEq Ω] (k : ℕ)
    (S : Finset Ω) (α : Ω → ℝ) : ℝ :=
  ∑ x ∈ (Fintype.piFinset fun _ : Fin k ↦ S).filter (fun x ↦ Finset.univ.image x = S),
    ∏ i : Fin k, α (x i)

/-- Number of surjections from `Fin k` onto a canonical finite set of cardinality `ℓ`. -/
@[expose] def Finset.surjTupleCount (k ℓ : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin k ↦ Finset.range ℓ).filter
    fun x ↦ Finset.univ.image x = Finset.range ℓ).card

/-- Uniform average `f_{k, S} = E_{x ∈ S^k, Im(x) = S}[∏_i α(x_i)]` over surjective tuples onto
`S`. -/
@[expose] noncomputable def Finset.surjTupleMean {Ω : Type*} [DecidableEq Ω] (k : ℕ)
    (S : Finset Ω) (α : Ω → ℝ) : ℝ :=
  Finset.surjTupleSum k S α / (Finset.surjTupleCount k S.card : ℝ)

private theorem surjFilter_card_eq_surjTupleCount {Ω : Type*} [DecidableEq Ω] (k : ℕ)
    (S : Finset Ω) :
    ((Fintype.piFinset fun _ : Fin k ↦ S).filter (fun x ↦ Finset.univ.image x = S)).card =
      Finset.surjTupleCount k S.card := by
  have hcard : S.card = (Finset.range S.card).card := (Finset.card_range S.card).symm
  let e : ↥S ≃ ↥(Finset.range S.card) := Finset.equivOfCardEq hcard
  let φ : (Fin k → Ω) → (Fin k → ℕ) := fun x i ↦
    if hx : x i ∈ S then (e ⟨x i, hx⟩).1 else 0
  refine Finset.card_bij (fun x _ ↦ φ x) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx_pi, hx_im⟩
    have hxS : ∀ i, x i ∈ S := Fintype.mem_piFinset.mp hx_pi
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
    · simp only [φ, hxS i, ↓reduceDIte]
      exact (e ⟨x i, hxS i⟩).2
    · ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and, φ]
      constructor
      · rintro ⟨i, rfl⟩
        simp only [hxS i, ↓reduceDIte]
        exact (e ⟨x i, hxS i⟩).2
      · intro hm
        obtain ⟨u, hu⟩ := e.surjective ⟨m, hm⟩
        have hu_mem : u.1 ∈ Finset.univ.image x := hx_im ▸ u.2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu_mem
        refine ⟨i, ?_⟩
        have hsub : (⟨x i, hxS i⟩ : ↥S) = u := Subtype.ext hi
        simp only [hxS i, ↓reduceDIte, hsub, hu]
  · intro x₁ hx₁ x₂ hx₂ hEq
    have hx₁S : ∀ i, x₁ i ∈ S := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₁).1
    have hx₂S : ∀ i, x₂ i ∈ S := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₂).1
    ext i
    have hi := congrFun hEq i
    simp only [φ, hx₁S i, hx₂S i, ↓reduceDIte] at hi
    have heq_sub : e ⟨x₁ i, hx₁S i⟩ = e ⟨x₂ i, hx₂S i⟩ := Subtype.ext hi
    exact congrArg Subtype.val (e.injective heq_sub)
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hy_pi, hy_im⟩
    have hyR : ∀ i, y i ∈ Finset.range S.card := Fintype.mem_piFinset.mp hy_pi
    let x : Fin k → Ω := fun i ↦ (e.symm ⟨y i, hyR i⟩).1
    have hxS : ∀ i, x i ∈ S := fun i ↦ (e.symm ⟨y i, hyR i⟩).2
    refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hxS, ?_⟩, ?_⟩
    · ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
      constructor
      · rintro ⟨i, rfl⟩
        exact hxS i
      · intro hu
        have hm : (e ⟨u, hu⟩).1 ∈ Finset.univ.image y := by
          rw [hy_im]
          exact (e ⟨u, hu⟩).2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
        refine ⟨i, ?_⟩
        have hsub : (⟨y i, hyR i⟩ : ↥(Finset.range S.card)) = e ⟨u, hu⟩ := Subtype.ext hi
        simp [hsub]
    · ext i
      simp only [φ, hxS i, ↓reduceDIte, x]
      have hsub : (⟨(e.symm ⟨y i, hyR i⟩).1, hxS i⟩ : ↥S) = e.symm ⟨y i, hyR i⟩ := rfl
      rw [hsub, e.apply_symm_apply]

private theorem surjTupleSum_const_one {Ω : Type*} [DecidableEq Ω] (k : ℕ) (S : Finset Ω) :
    Finset.surjTupleSum k S (fun _ ↦ (1 : ℝ)) = (Finset.surjTupleCount k S.card : ℝ) := by
  simp [Finset.surjTupleSum, surjFilter_card_eq_surjTupleCount]

/-- Evaluating `Finset.surjTupleSum` on constant unit weights yields `Finset.surjTupleCount`. -/
@[simp]
theorem Finset.surjTupleSum_const_one {Ω : Type*} [DecidableEq Ω] (k : ℕ) (S : Finset Ω) :
    Finset.surjTupleSum k S (fun _ ↦ (1 : ℝ)) = (Finset.surjTupleCount k S.card : ℝ) := by
  simp [Finset.surjTupleSum, surjFilter_card_eq_surjTupleCount]

private theorem surjTupleSum_nonneg {Ω : Type*} [DecidableEq Ω] (k : ℕ) (S : Finset Ω)
    {α : Ω → ℝ} (hα : ∀ u ∈ S, 0 ≤ α u) :
    0 ≤ Finset.surjTupleSum k S α := by
  refine Finset.sum_nonneg fun x hx ↦ Finset.prod_nonneg fun i _ ↦ ?_
  exact hα (x i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 i)

private theorem surjTupleMean_nonneg {Ω : Type*} [DecidableEq Ω] (k : ℕ) (S : Finset Ω)
    {α : Ω → ℝ} (hα : ∀ u ∈ S, 0 ≤ α u) :
    0 ≤ Finset.surjTupleMean k S α :=
  div_nonneg (surjTupleSum_nonneg k S hα) (Nat.cast_nonneg _)

private theorem surjTupleSum_eq_zero_of_lt {Ω : Type*} [DecidableEq Ω] {k : ℕ} {S : Finset Ω}
    (hk : k < S.card) (α : Ω → ℝ) :
    Finset.surjTupleSum k S α = 0 := by
  refine Finset.sum_eq_zero fun x hx ↦ False.elim ?_
  have him : Finset.univ.image x = S := (Finset.mem_filter.mp hx).2
  have hle : (Finset.univ.image x).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  rw [him] at hle
  omega

private theorem surjTupleCount_eq_zero_of_lt {k ℓ : ℕ} (hk : k < ℓ) :
    Finset.surjTupleCount k ℓ = 0 := by
  have h0 := surjTupleSum_eq_zero_of_lt (S := Finset.range ℓ) (k := k)
    (by rw [Finset.card_range]; exact hk) (fun _ ↦ (1 : ℝ))
  rw [surjTupleSum_const_one, Finset.card_range] at h0
  exact_mod_cast h0

private theorem surjTupleCount_pos {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    0 < Finset.surjTupleCount k ℓ := by
  rw [Finset.surjTupleCount, Finset.card_pos]
  let x : Fin k → ℕ := fun i ↦ if i.1 < ℓ then i.1 else 0
  refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩⟩
  · simp only [x, Finset.mem_range]
    split_ifs with hi
    · exact hi
    · omega
  · ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, x]
    constructor
    · rintro ⟨i, rfl⟩
      split_ifs with hi
      · exact hi
      · omega
    · intro hm
      refine ⟨⟨m, lt_of_lt_of_le hm hℓk⟩, ?_⟩
      simp [hm]

private theorem surjTupleSum_singleton {Ω : Type*} [DecidableEq Ω] (k : ℕ) (hk : 1 ≤ k) (u : Ω)
    (α : Ω → ℝ) :
    Finset.surjTupleSum k {u} α = (α u) ^ k := by
  have hfilt :
      ((Fintype.piFinset fun _ : Fin k ↦ ({u} : Finset Ω)).filter
        fun x ↦ Finset.univ.image x = {u}) =
      {fun _ : Fin k ↦ u} := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, _⟩
      ext i
      exact hx i
    · rintro rfl
      refine ⟨fun _ ↦ rfl, ?_⟩
      have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
      exact Finset.image_const hne u
  rw [Finset.surjTupleSum, hfilt, Finset.sum_singleton, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private theorem surjTupleCount_one (k : ℕ) (hk : 1 ≤ k) :
    Finset.surjTupleCount k 1 = 1 := by
  have h1 := surjTupleSum_singleton k hk (0 : ℕ) (fun _ ↦ (1 : ℝ))
  have hrange : ({0} : Finset ℕ) = Finset.range 1 := by decide
  rw [hrange, surjTupleSum_const_one, Finset.card_range, one_pow] at h1
  exact_mod_cast h1

private theorem surjTupleMean_singleton {Ω : Type*} [DecidableEq Ω] (k : ℕ) (hk : 1 ≤ k) (u : Ω)
    (α : Ω → ℝ) :
    Finset.surjTupleMean k {u} α = (α u) ^ k := by
  rw [Finset.surjTupleMean, surjTupleSum_singleton k hk u α, Finset.card_singleton,
    surjTupleCount_one k hk, Nat.cast_one, div_one]

/-- Weighted Stirling recursion for surjective tuple sums: peeling the first coordinate partitions
surjections `Fin (m + 1) → S` according to whether `x 0` also appears among `x 1, …, x m`. -/
private theorem surjTupleSum_succ {Ω : Type*} [DecidableEq Ω] (m : ℕ) (S : Finset Ω)
    (α : Ω → ℝ) :
    Finset.surjTupleSum (m + 1) S α =
      (∑ a ∈ S, α a) * Finset.surjTupleSum m S α +
        ∑ a ∈ S, α a * Finset.surjTupleSum m (S.erase a) α := by
  unfold Finset.surjTupleSum
  have hlhs :
      (∑ x ∈ (Fintype.piFinset fun _ : Fin (m + 1) ↦ S).filter (fun x ↦ Finset.univ.image x = S),
        ∏ i : Fin (m + 1), α (x i)) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ S),
        if Finset.univ.image x = S then ∏ i : Fin (m + 1), α (x i) else 0 :=
    Finset.sum_filter _ _
  rw [hlhs, sum_piFinset_succ, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  simp_rw [image_univ_fin_cons, prod_univ_fin_cons]
  let A₁ : Finset (Fin m → Ω) :=
    (Fintype.piFinset fun _ : Fin m ↦ S).filter fun y ↦ Finset.univ.image y = S
  let A₂ : Finset (Fin m → Ω) :=
    (Fintype.piFinset fun _ : Fin m ↦ S.erase a).filter fun y ↦ Finset.univ.image y = S.erase a
  have hdisj : Disjoint A₁ A₂ := by
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    have h1 : Finset.univ.image y = S := (Finset.mem_filter.mp hy₁).2
    have h2 : Finset.univ.image y = S.erase a := (Finset.mem_filter.mp hy₂).2
    have ha_in : a ∈ S.erase a := h2 ▸ h1 ▸ ha
    exact (Finset.notMem_erase a S) ha_in
  have hfilt_eq :
      ((Fintype.piFinset fun _ : Fin m ↦ S).filter
        fun y ↦ insert a (Finset.univ.image y) = S) = A₁ ∪ A₂ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union, A₁, A₂, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hyS, hins⟩
      by_cases hay : a ∈ Finset.univ.image y
      · left
        exact ⟨hyS, by rwa [Finset.insert_eq_of_mem hay] at hins⟩
      · right
        have him : Finset.univ.image y = S.erase a := by
          rw [← hins, Finset.erase_insert hay]
        refine ⟨fun j ↦ ?_, him⟩
        rw [← him]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · rintro (⟨hyS, him⟩ | ⟨hyE, him⟩)
      · exact ⟨hyS, by rw [him, Finset.insert_eq_of_mem ha]⟩
      · exact ⟨fun j ↦ Finset.mem_of_mem_erase (hyE j),
          by rw [him, Finset.insert_erase ha]⟩
  rw [← Finset.sum_filter, hfilt_eq, Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]

private theorem surjTupleCount_succ (m ℓ : ℕ) :
    Finset.surjTupleCount (m + 1) ℓ =
      ℓ * Finset.surjTupleCount m ℓ + ℓ * Finset.surjTupleCount m (ℓ - 1) := by
  have h := surjTupleSum_succ m (Finset.range ℓ) (fun _ ↦ (1 : ℝ))
  simp only [surjTupleSum_const_one, Finset.card_range, Finset.sum_const, nsmul_eq_mul,
    mul_one] at h
  have herase : ∀ a ∈ Finset.range ℓ,
      Finset.surjTupleCount m ((Finset.range ℓ).erase a).card =
        Finset.surjTupleCount m (ℓ - 1) := fun a ha ↦ by
    rw [Finset.card_erase_of_mem ha, Finset.card_range]
  rw [Finset.sum_congr rfl fun a ha ↦ by rw [herase a ha], Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, one_mul] at h
  exact_mod_cast h

/-- Opposite-sorting swap inequalities for surjective tuple sums onto `S \ {x}` vs `S \ {y}`. -/
private theorem surjTupleSum_erase_swap_le {Ω : Type*} [DecidableEq Ω] {m : ℕ} {S : Finset Ω}
    {x y : Ω} (hx : x ∈ S) (hy : y ∈ S) (hxy_ne : x ≠ y) {α : Ω → ℝ}
    (hα : ∀ z ∈ S, 0 ≤ α z) (hxy : α x ≤ α y) :
    Finset.surjTupleSum m (S.erase y) α ≤ Finset.surjTupleSum m (S.erase x) α ∧
      α y * Finset.surjTupleSum m (S.erase y) α ≤ α x * Finset.surjTupleSum m (S.erase x) α := by
  let τ : Ω ≃ Ω := Equiv.swap x y
  have hτ_im : ∀ w : Fin m → Ω,
      (∀ i, w i ∈ S.erase y) →
        (Finset.univ.image (fun i ↦ τ (w i)) = S.erase x ↔
          Finset.univ.image w = S.erase y) := fun w _ ↦ by
    have hmap : Finset.univ.image (fun i ↦ τ (w i)) = (Finset.univ.image w).image τ := by
      ext z; simp
    rw [hmap]
    have hS_im : (S.erase y).image τ = S.erase x := by
      ext z
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨u, ⟨huy, huS⟩, rfl⟩
        by_cases hux : u = x
        · subst hux
          rw [Equiv.swap_apply_left]
          exact ⟨hxy_ne.symm, hy⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hux huy]
          exact ⟨hux, huS⟩
      · rintro ⟨hzx, hzS⟩
        by_cases hzy : z = y
        · rw [hzy]
          exact ⟨x, ⟨hxy_ne, hx⟩, Equiv.swap_apply_left x y⟩
        · exact ⟨z, ⟨hzy, hzS⟩, Equiv.swap_apply_of_ne_of_ne hzx hzy⟩
    rw [← hS_im]
    exact ⟨fun h ↦ Finset.image_injective τ.injective h, fun h ↦ congrArg _ h⟩
  let F_y := (Fintype.piFinset fun _ : Fin m ↦ S.erase y).filter
    fun w ↦ Finset.univ.image w = S.erase y
  let F_x := (Fintype.piFinset fun _ : Fin m ↦ S.erase x).filter
    fun w ↦ Finset.univ.image w = S.erase x
  have hbij_sum : ∀ g : (Fin m → Ω) → ℝ,
      (∑ w ∈ F_x, g w) = ∑ w ∈ F_y, g (fun i ↦ τ (w i)) := fun g ↦ by
    refine (Finset.sum_bij (fun w _ i ↦ τ (w i)) ?_ ?_ ?_ ?_).symm
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw_pi, hw_im⟩
      have hwS := Fintype.mem_piFinset.mp hw_pi
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, (hτ_im w hwS).mpr hw_im⟩
      rcases Finset.mem_erase.mp (hwS i) with ⟨hwy, hwSi⟩
      by_cases hwx : w i = x
      · rw [hwx, Equiv.swap_apply_left]
        exact Finset.mem_erase.mpr ⟨hxy_ne.symm, hy⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]
        exact Finset.mem_erase.mpr ⟨hwx, hwSi⟩
    · intro w₁ _ w₂ _ hEq
      ext i
      exact τ.injective (congrFun hEq i)
    · intro w' hw'
      rcases Finset.mem_filter.mp hw' with ⟨hw'_pi, hw'_im⟩
      have hw'S := Fintype.mem_piFinset.mp hw'_pi
      let w : Fin m → Ω := fun i ↦ τ (w' i)
      have hw_eq : (fun i ↦ τ (w i)) = w' := by
        ext i; simp [w, τ, Equiv.swap_apply_self]
      have hwS : ∀ i, w i ∈ S.erase y := fun i ↦ by
        rcases Finset.mem_erase.mp (hw'S i) with ⟨hw'x, hw'Si⟩
        by_cases hw'y : w' i = y
        · dsimp only [w, τ]; rw [hw'y, Equiv.swap_apply_right]
          exact Finset.mem_erase.mpr ⟨hxy_ne, hx⟩
        · dsimp only [w, τ]; rw [Equiv.swap_apply_of_ne_of_ne hw'x hw'y]
          exact Finset.mem_erase.mpr ⟨hw'y, hw'Si⟩
      refine ⟨w, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hwS,
        (hτ_im w hwS).mp (hw_eq.symm ▸ hw'_im)⟩, hw_eq⟩
    · intros; rfl
  have hterm : ∀ w ∈ F_y,
      (∏ i : Fin m, α (w i)) ≤ ∏ i : Fin m, α (τ (w i)) ∧
        α y * (∏ i : Fin m, α (w i)) ≤ α x * ∏ i : Fin m, α (τ (w i)) := fun w hw ↦ by
    rcases Finset.mem_filter.mp hw with ⟨hw_pi, hw_im⟩
    have hwS := Fintype.mem_piFinset.mp hw_pi
    let Ix := Finset.univ.filter fun i : Fin m ↦ w i = x
    let J := Finset.univ.filter fun i : Fin m ↦ w i ≠ x
    have hdisj : Disjoint Ix J := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : Ix ∪ J = Finset.univ := by
      ext i; simp only [Ix, J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hJ_eq : ∀ i ∈ J, τ (w i) = w i := fun i hi ↦ by
      have hwx : w i ≠ x := (Finset.mem_filter.mp hi).2
      have hwy : w i ≠ y := (Finset.mem_erase.mp (hwS i)).1
      exact Equiv.swap_apply_of_ne_of_ne hwx hwy
    have hIx_w : (∏ i ∈ Ix, α (w i)) = (α x) ^ Ix.card := by
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]
    have hIx_τ : (∏ i ∈ Ix, α (τ (w i))) = (α y) ^ Ix.card := by
      have hpt : ∀ i ∈ Ix, α (τ (w i)) = α y := fun i hi ↦ by
        dsimp only [τ]
        rw [(Finset.mem_filter.mp hi).2, Equiv.swap_apply_left]
      rw [Finset.prod_congr rfl hpt, Finset.prod_const]
    have hpw : (∏ i : Fin m, α (w i)) = (α x) ^ Ix.card * ∏ i ∈ J, α (w i) := by
      rw [← hunion, Finset.prod_union hdisj, hIx_w]
    have hpτ : (∏ i : Fin m, α (τ (w i))) = (α y) ^ Ix.card * ∏ i ∈ J, α (w i) := by
      rw [← hunion, Finset.prod_union hdisj, hIx_τ,
        Finset.prod_congr rfl fun i hi ↦ congrArg α (hJ_eq i hi)]
    have hPJ_nn : 0 ≤ ∏ i ∈ J, α (w i) :=
      Finset.prod_nonneg fun i _ ↦ hα (w i) (Finset.mem_of_mem_erase (hwS i))
    have hx_mem : x ∈ Finset.univ.image w := by
      rw [hw_im]
      exact Finset.mem_erase.mpr ⟨hxy_ne, hx⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hx_mem
    have hIx_pos : 1 ≤ Ix.card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    rw [hpw, hpτ]
    refine ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hα x hx) hxy _) hPJ_nn, ?_⟩
    have hpow_split : Ix.card = (Ix.card - 1) + 1 := by omega
    rw [hpow_split, pow_succ, pow_succ]
    have hmid : (α x) ^ (Ix.card - 1) ≤ (α y) ^ (Ix.card - 1) :=
      pow_le_pow_left₀ (hα x hx) hxy _
    have hprod_nn : 0 ≤ α x * α y * ∏ i ∈ J, α (w i) :=
      mul_nonneg (mul_nonneg (hα x hx) (hα y hy)) hPJ_nn
    nlinarith [mul_le_mul_of_nonneg_right hmid hprod_nn]
  change (∑ w ∈ F_y, ∏ i, α (w i)) ≤ (∑ w ∈ F_x, ∏ i, α (w i)) ∧
    α y * (∑ w ∈ F_y, ∏ i, α (w i)) ≤ α x * (∑ w ∈ F_x, ∏ i, α (w i))
  rw [hbij_sum, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun w hw ↦ (hterm w hw).1,
    Finset.sum_le_sum fun w hw ↦ (hterm w hw).2⟩

private theorem surjTupleMean_erase_swap_le {Ω : Type*} [DecidableEq Ω] {m : ℕ} {S : Finset Ω}
    {x y : Ω} (hx : x ∈ S) (hy : y ∈ S) (hxy_ne : x ≠ y) {α : Ω → ℝ}
    (hα : ∀ z ∈ S, 0 ≤ α z) (hxy : α x ≤ α y) :
    Finset.surjTupleMean m (S.erase y) α ≤ Finset.surjTupleMean m (S.erase x) α ∧
      α y * Finset.surjTupleMean m (S.erase y) α ≤ α x * Finset.surjTupleMean m (S.erase x) α := by
  obtain ⟨h1, h2⟩ := surjTupleSum_erase_swap_le hx hy hxy_ne hα hxy
  have hcard : (S.erase y).card = (S.erase x).card := by
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
  unfold Finset.surjTupleMean
  rw [hcard]
  have hc_nn : (0 : ℝ) ≤ Finset.surjTupleCount m (S.erase x).card := Nat.cast_nonneg _
  refine ⟨div_le_div_of_nonneg_right h1 hc_nn, ?_⟩
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h2 hc_nn

/-- Pairwise opposite-sorting inequality on a finite set `S` (`|S| ≥ 2`): if `(a x - a y) *
(b x - b y) ≤ 0` for all distinct `x, y ∈ S`, then
`(|S| - 1) * ∑_{x ∈ S} a x * b x ≤ ∑_{x ∈ S} ∑_{y ∈ S \ {x}} a y * b x`. -/
private theorem sum_mul_le_sum_erase_of_oppositely_sorted {Ω : Type*} [DecidableEq Ω]
    {S : Finset Ω} {a b : Ω → ℝ}
    (hopp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (a x - a y) * (b x - b y) ≤ 0) :
    ((S.card - 1 : ℕ) : ℝ) * (∑ x ∈ S, a x * b x) ≤
      ∑ x ∈ S, ∑ y ∈ S.erase x, a y * b x := by
  have h1 :
      ((S.card - 1 : ℕ) : ℝ) * (∑ x ∈ S, a x * b x) =
        ∑ x ∈ S, ∑ y ∈ S.erase x, a x * b x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem hx, nsmul_eq_mul]
  rw [h1]
  have hdiff_le :
      (∑ x ∈ S, ∑ y ∈ S.erase x, (a x * b x - a y * b x)) ≤ 0 := by
    have hdouble :
        2 * (∑ x ∈ S, ∑ y ∈ S.erase x, (a x * b x - a y * b x)) =
          ∑ x ∈ S, ∑ y ∈ S.erase x, (a x - a y) * (b x - b y) := by
      have hswap :
          (∑ x ∈ S, ∑ y ∈ S.erase x, (a y * b y - a x * b y)) =
            ∑ x ∈ S, ∑ y ∈ S.erase x, (a x * b x - a y * b x) := by
        let P := (S ×ˢ S).filter fun p : Ω × Ω ↦ p.1 ≠ p.2
        have hs1 : ∀ F : Ω → Ω → ℝ,
            (∑ x ∈ S, ∑ y ∈ S.erase x, F x y) = ∑ p ∈ P, F p.1 p.2 := fun F ↦ by
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext y
          simp only [Finset.mem_erase, Finset.mem_filter]
          tauto
        rw [hs1, hs1]
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpS, hne⟩
          rcases Finset.mem_product.mp hpS with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hne.symm⟩
        · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hEq
          simp only [Prod.mk.injEq] at hEq
          exact Prod.ext hEq.2 hEq.1
        · rintro ⟨x, y⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hpS, hne⟩
          rcases Finset.mem_product.mp hpS with ⟨h1, h2⟩
          exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hne.symm⟩, rfl⟩
        · intros; rfl
      calc
        2 * (∑ x ∈ S, ∑ y ∈ S.erase x, (a x * b x - a y * b x))
            = (∑ x ∈ S, ∑ y ∈ S.erase x, (a x * b x - a y * b x)) +
                ∑ x ∈ S, ∑ y ∈ S.erase x, (a y * b y - a x * b y) := by
              rw [hswap]; ring
        _ = ∑ x ∈ S, ∑ y ∈ S.erase x, (a x - a y) * (b x - b y) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hrhs_le : (∑ x ∈ S, ∑ y ∈ S.erase x, (a x - a y) * (b x - b y)) ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦ Finset.sum_nonpos fun y hy ↦
        hopp x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
    linarith
  have hsub :
      (∑ x ∈ S, ∑ y ∈ S.erase x, a x * b x) - (∑ x ∈ S, ∑ y ∈ S.erase x, a y * b x) =
        ∑ x ∈ S, ∑ y ∈ S.erase x, (a x * b x - a y * b x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ (Finset.sum_sub_distrib _ _).symm
  linarith

private theorem surjTupleMean_step_aux {Ω : Type*} [DecidableEq Ω] (n : ℕ) {α : Ω → ℝ} :
    ∀ {k : ℕ} {T : Finset Ω},
      T.card + k = n → (∀ u ∈ T, 0 ≤ α u) →
        (1 ≤ T.card → T.card < k →
          ((1 / (T.card : ℝ)) * ∑ x ∈ T, α x) * Finset.surjTupleMean (k - 1) T α ≤
            Finset.surjTupleMean k T α) ∧
        (2 ≤ T.card → T.card ≤ k →
          Finset.surjTupleMean k T α ≤
            (1 / (T.card : ℝ)) * ∑ x ∈ T, α x * Finset.surjTupleMean (k - 1) (T.erase x) α) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k T hsum hαT
    let ℓ := T.card
    have hrec_mean : 2 ≤ ℓ → ℓ ≤ k →
        (Finset.surjTupleCount k ℓ : ℝ) * Finset.surjTupleMean k T α =
          ((ℓ : ℝ) * (Finset.surjTupleCount (k - 1) ℓ : ℝ)) *
              (((1 / (ℓ : ℝ)) * ∑ x ∈ T, α x) * Finset.surjTupleMean (k - 1) T α) +
            ((ℓ : ℝ) * (Finset.surjTupleCount (k - 1) (ℓ - 1) : ℝ)) *
              ((1 / (ℓ : ℝ)) * ∑ x ∈ T, α x * Finset.surjTupleMean (k - 1) (T.erase x) α) := by
      intro hℓ2 hℓk
      have hk_eq : k = (k - 1) + 1 := by omega
      have hℓ_pos_r : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
      have hc_pos : 0 < Finset.surjTupleCount k ℓ := surjTupleCount_pos (by omega) hℓk
      have hc_pos_r : (0 : ℝ) < Finset.surjTupleCount k ℓ := Nat.cast_pos.mpr hc_pos
      unfold Finset.surjTupleMean
      change (Finset.surjTupleCount k ℓ : ℝ) *
          (Finset.surjTupleSum k T α / (Finset.surjTupleCount k ℓ : ℝ)) = _
      rw [mul_div_cancel₀ _ hc_pos_r.ne']
      conv_lhs => rw [hk_eq, surjTupleSum_succ]
      congr 1
      · by_cases hlt : ℓ < k
        · have hc1 : 0 < Finset.surjTupleCount (k - 1) ℓ :=
            surjTupleCount_pos (by omega) (by omega)
          have hc1_r : (0 : ℝ) < Finset.surjTupleCount (k - 1) ℓ := Nat.cast_pos.mpr hc1
          change (∑ a ∈ T, α a) * Finset.surjTupleSum (k - 1) T α =
            ((ℓ : ℝ) * (Finset.surjTupleCount (k - 1) ℓ : ℝ)) *
              (((1 / (ℓ : ℝ)) * ∑ x ∈ T, α x) *
                (Finset.surjTupleSum (k - 1) T α / (Finset.surjTupleCount (k - 1) ℓ : ℝ)))
          calc
            (∑ a ∈ T, α a) * Finset.surjTupleSum (k - 1) T α
                = ((ℓ : ℝ) * (1 / (ℓ : ℝ)) * ∑ x ∈ T, α x) *
                    ((Finset.surjTupleCount (k - 1) ℓ : ℝ) *
                      (Finset.surjTupleSum (k - 1) T α /
                        (Finset.surjTupleCount (k - 1) ℓ : ℝ))) := by
                  rw [mul_one_div_cancel hℓ_pos_r.ne', one_mul, mul_div_cancel₀ _ hc1_r.ne']
            _ = _ := by ring
        · have heq : k - 1 < ℓ := by omega
          rw [surjTupleSum_eq_zero_of_lt heq, surjTupleCount_eq_zero_of_lt heq]
          simp only [Nat.cast_zero, mul_zero, zero_mul]
      · have hc2 : 0 < Finset.surjTupleCount (k - 1) (ℓ - 1) :=
          surjTupleCount_pos (by omega) (by omega)
        have hc2_r : (0 : ℝ) < Finset.surjTupleCount (k - 1) (ℓ - 1) := Nat.cast_pos.mpr hc2
        have hsum_erase :
            (∑ x ∈ T, α x * (Finset.surjTupleSum (k - 1) (T.erase x) α /
              (Finset.surjTupleCount (k - 1) (T.erase x).card : ℝ))) =
            (∑ x ∈ T, α x * Finset.surjTupleSum (k - 1) (T.erase x) α) /
              (Finset.surjTupleCount (k - 1) (ℓ - 1) : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.card_erase_of_mem hx, mul_div_assoc]
        change _ = ((ℓ : ℝ) * (Finset.surjTupleCount (k - 1) (ℓ - 1) : ℝ)) *
          ((1 / (ℓ : ℝ)) * ∑ x ∈ T, α x * (Finset.surjTupleSum (k - 1) (T.erase x) α /
            (Finset.surjTupleCount (k - 1) (T.erase x).card : ℝ)))
        rw [hsum_erase]
        calc
          (∑ a ∈ T, α a * Finset.surjTupleSum (k - 1) (T.erase a) α)
              = ((ℓ : ℝ) * (1 / (ℓ : ℝ))) *
                  ((Finset.surjTupleCount (k - 1) (ℓ - 1) : ℝ) *
                    ((∑ x ∈ T, α x * Finset.surjTupleSum (k - 1) (T.erase x) α) /
                      (Finset.surjTupleCount (k - 1) (ℓ - 1) : ℝ))) := by
                rw [mul_one_div_cancel hℓ_pos_r.ne', one_mul, mul_div_cancel₀ _ hc2_r.ne']
          _ = _ := by ring
    have hAB : 2 ≤ ℓ → ℓ < k →
        ((1 / (ℓ : ℝ)) * ∑ x ∈ T, α x) * Finset.surjTupleMean (k - 1) T α ≤
          (1 / (ℓ : ℝ)) * ∑ y ∈ T, α y * Finset.surjTupleMean (k - 1) (T.erase y) α := by
      intro hℓ2 hℓk
      let M := k - 1
      have hM_ge_ℓ : ℓ ≤ M := by omega
      have hℓ_pos_r : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
      have hℓ1_pos_r : (0 : ℝ) < (ℓ - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hstep1 :
          Finset.surjTupleMean M T α ≤
            (1 / (ℓ : ℝ)) * ∑ y ∈ T, α y * Finset.surjTupleMean (M - 1) (T.erase y) α :=
        (ih (T.card + M) (by omega) rfl hαT).2 hℓ2 hM_ge_ℓ
      have havg_nn : 0 ≤ (1 / (ℓ : ℝ)) * ∑ x ∈ T, α x :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx ↦ hαT x hx)
      have hmul1 := mul_le_mul_of_nonneg_left hstep1 havg_nn
      let bfun : Ω → ℝ := fun y ↦ α y * Finset.surjTupleMean (M - 1) (T.erase y) α
      have hopp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (α x - α y) * (bfun x - bfun y) ≤ 0 := by
        intro x hx y hy hne
        rcases le_total (α x) (α y) with hxy | hyx
        · have hb := (surjTupleMean_erase_swap_le (m := M - 1) hx hy hne hαT hxy).2
          dsimp only [bfun]
          nlinarith
        · have hb := (surjTupleMean_erase_swap_le (m := M - 1) hy hx hne.symm hαT hyx).2
          dsimp only [bfun]
          nlinarith
      have hrearr := sum_mul_le_sum_erase_of_oppositely_sorted hopp
      have hstep2 :
          ((1 / (ℓ : ℝ)) * ∑ x ∈ T, α x) * ((1 / (ℓ : ℝ)) * ∑ y ∈ T, bfun y) ≤
            (1 / (ℓ : ℝ)) * ∑ y ∈ T, ((1 / ((ℓ - 1 : ℕ) : ℝ)) * ∑ x ∈ T.erase y, α x) * bfun y := by
        have hsplit :
            (∑ x ∈ T, α x) * (∑ y ∈ T, bfun y) =
              (∑ y ∈ T, α y * bfun y) + ∑ y ∈ T, ∑ x ∈ T.erase y, α x * bfun y := by
          rw [Finset.sum_mul]
          conv_lhs =>
            arg 2; ext x
            rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ y ∈ T,
              (∑ x ∈ T, α x * bfun y) =
                α y * bfun y + ∑ x ∈ T.erase y, α x * bfun y :=
            fun y hy ↦ (Finset.add_sum_erase T (fun x ↦ α x * bfun y) hy).symm
          rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        have hcast_ℓ : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ ℓ)
        have hlin :
            ((ℓ - 1 : ℕ) : ℝ) * ((∑ x ∈ T, α x) * (∑ y ∈ T, bfun y)) ≤
              (ℓ : ℝ) * ∑ y ∈ T, ∑ x ∈ T.erase y, α x * bfun y := by
          rw [hsplit, ← hcast_ℓ]
          dsimp only [ℓ]
          linarith [hrearr]
        have hrhs_eq :
            (1 / (ℓ : ℝ)) * (∑ y ∈ T, ((1 / ((ℓ - 1 : ℕ) : ℝ)) * ∑ x ∈ T.erase y, α x) * bfun y) =
              (∑ y ∈ T, ∑ x ∈ T.erase y, α x * bfun y) / ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) := by
          have h1 : ∀ y ∈ T,
              ((1 / ((ℓ - 1 : ℕ) : ℝ)) * ∑ x ∈ T.erase y, α x) * bfun y =
                (∑ x ∈ T.erase y, α x * bfun y) / ((ℓ - 1 : ℕ) : ℝ) := fun y _ ↦ by
            rw [← Finset.sum_mul]
            ring
          rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
          ring
        rw [hrhs_eq]
        have hlhs_eq :
            ((1 / (ℓ : ℝ)) * ∑ x ∈ T, α x) * ((1 / (ℓ : ℝ)) * ∑ y ∈ T, bfun y) =
              ((∑ x ∈ T, α x) * (∑ y ∈ T, bfun y)) / ((ℓ : ℝ) * (ℓ : ℝ)) := by ring
        rw [hlhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hlin, hℓ_pos_r]
      have hstep3 : ∀ y ∈ T,
          ((1 / ((ℓ - 1 : ℕ) : ℝ)) * ∑ x ∈ T.erase y, α x) * bfun y ≤
            α y * Finset.surjTupleMean M (T.erase y) α := fun y hy ↦ by
        have hcard_er : (T.erase y).card = ℓ - 1 := Finset.card_erase_of_mem hy
        have hih_er := (ih ((T.erase y).card + M) (by rw [hcard_er]; omega) rfl
          (fun u hu ↦ hαT u (Finset.mem_of_mem_erase hu))).1
          (by rw [hcard_er]; omega) (by rw [hcard_er]; omega)
        rw [hcard_er] at hih_er
        dsimp only [bfun]
        have hmul := mul_le_mul_of_nonneg_left hih_er (hαT y hy)
        linarith
      exact hmul1.trans (hstep2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep3)
        (by positivity)))
    have hcount_split : 2 ≤ ℓ → ℓ ≤ k →
        (Finset.surjTupleCount k ℓ : ℝ) =
          (ℓ : ℝ) * (Finset.surjTupleCount (k - 1) ℓ : ℝ) +
            (ℓ : ℝ) * (Finset.surjTupleCount (k - 1) (ℓ - 1) : ℝ) := by
      intro _ hℓk
      have hk_eq : k = (k - 1) + 1 := by omega
      have h := surjTupleCount_succ (k - 1) ℓ
      rw [← hk_eq] at h
      exact_mod_cast h
    constructor
    · intro hℓ1 hℓk
      rcases eq_or_lt_of_le hℓ1 with h1_eq | hℓ2
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1_eq.symm
        have hk2 : 2 ≤ k := by simp at hℓk; omega
        rw [Finset.card_singleton, Nat.cast_one, div_one, Finset.sum_singleton,
          surjTupleMean_singleton (k - 1) (by omega) u α,
          surjTupleMean_singleton k (by omega) u α]
        refine le_of_eq ?_
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        ring
      · have hab := hAB hℓ2 hℓk
        have hrm := hrec_mean hℓ2 hℓk.le
        have hcs := hcount_split hℓ2 hℓk.le
        have hc_pos : (0 : ℝ) < Finset.surjTupleCount k ℓ :=
          Nat.cast_pos.mpr (surjTupleCount_pos hℓ1 hℓk.le)
        have hw2_nn : (0 : ℝ) ≤ (ℓ : ℝ) * (Finset.surjTupleCount (k - 1) (ℓ - 1) : ℝ) := by
          positivity
        have hmul_le :
            (Finset.surjTupleCount k ℓ : ℝ) *
                (((1 / (ℓ : ℝ)) * ∑ x ∈ T, α x) * Finset.surjTupleMean (k - 1) T α) ≤
              (Finset.surjTupleCount k ℓ : ℝ) * Finset.surjTupleMean k T α := by
          rw [hrm, hcs]
          nlinarith [mul_le_mul_of_nonneg_left hab hw2_nn]
        exact le_of_mul_le_mul_left hmul_le hc_pos
    · intro hℓ2 hℓk
      have hrm := hrec_mean hℓ2 hℓk
      have hcs := hcount_split hℓ2 hℓk
      have hc_pos : (0 : ℝ) < Finset.surjTupleCount k ℓ :=
        Nat.cast_pos.mpr (surjTupleCount_pos (by omega) hℓk)
      rcases eq_or_lt_of_le hℓk with rfl | hlt
      · have hc0 : Finset.surjTupleCount (ℓ - 1) ℓ = 0 := surjTupleCount_eq_zero_of_lt (by omega)
        rw [hc0, Nat.cast_zero, mul_zero, zero_mul, zero_add] at hrm
        rw [hc0, Nat.cast_zero, mul_zero, zero_add] at hcs
        rw [← hcs] at hrm
        exact le_of_mul_le_mul_left hrm.le hc_pos
      · have hab := hAB hℓ2 hlt
        have hw1_nn : (0 : ℝ) ≤ (ℓ : ℝ) * (Finset.surjTupleCount (k - 1) ℓ : ℝ) := by
          positivity
        have hmul_le :
            (Finset.surjTupleCount k ℓ : ℝ) * Finset.surjTupleMean k T α ≤
              (Finset.surjTupleCount k ℓ : ℝ) *
                ((1 / (ℓ : ℝ)) * ∑ x ∈ T, α x * Finset.surjTupleMean (k - 1) (T.erase x) α) := by
          rw [hrm, hcs]
          nlinarith [mul_le_mul_of_nonneg_left hab hw1_nn]
        exact le_of_mul_le_mul_left hmul_le hc_pos

/-- **Sah–Sawhney–Stoner–Zhao Lemma 4.3**: for every finite set `S` with `1 ≤ |S| < k` and
nonnegative weights `α`, `(1 / |S| * ∑_{x ∈ S} α x) * f_{k - 1, S} ≤ f_{k, S}`. -/
theorem Finset.surjTupleMean_step_ge {Ω : Type*} [DecidableEq Ω] {k : ℕ} {S : Finset Ω}
    (h1 : 1 ≤ S.card) (hSk : S.card < k) {α : Ω → ℝ} (hα : ∀ u ∈ S, 0 ≤ α u) :
    ((1 / (S.card : ℝ)) * ∑ x ∈ S, α x) * Finset.surjTupleMean (k - 1) S α ≤
      Finset.surjTupleMean k S α :=
  (surjTupleMean_step_aux (S.card + k) rfl hα).1 h1 hSk

/-- **Sah–Sawhney–Stoner–Zhao Lemma 4.4**: for every finite set `S` with `2 ≤ |S| ≤ k` and
nonnegative weights `α`, `f_{k, S} ≤ 1 / |S| * ∑_{x ∈ S} f_{k, S \ {x}}`. -/
theorem Finset.surjTupleMean_le_avg_erase {Ω : Type*} [DecidableEq Ω] {k : ℕ} {S : Finset Ω}
    (h2 : 2 ≤ S.card) (hSk : S.card ≤ k) {α : Ω → ℝ} (hα : ∀ u ∈ S, 0 ≤ α u) :
    Finset.surjTupleMean k S α ≤
      (1 / (S.card : ℝ)) * ∑ x ∈ S, Finset.surjTupleMean k (S.erase x) α := by
  let ℓ := S.card
  have hℓ_pos_r : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hℓ1_pos_r : (0 : ℝ) < (ℓ - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1 := (surjTupleMean_step_aux (S.card + k) rfl hα).2 h2 hSk
  have hopp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (α x - α y) * (Finset.surjTupleMean (k - 1) (S.erase x) α -
        Finset.surjTupleMean (k - 1) (S.erase y) α) ≤ 0 := by
    intro x hx y hy hne
    rcases le_total (α x) (α y) with hxy | hyx
    · have hb := (surjTupleMean_erase_swap_le (m := k - 1) hx hy hne hα hxy).1
      nlinarith
    · have hb := (surjTupleMean_erase_swap_le (m := k - 1) hy hx hne.symm hα hyx).1
      nlinarith
  have hrearr := sum_mul_le_sum_erase_of_oppositely_sorted hopp
  have h2_step :
      (1 / (ℓ : ℝ)) * (∑ x ∈ S, α x * Finset.surjTupleMean (k - 1) (S.erase x) α) ≤
        (1 / (ℓ : ℝ)) * ∑ x ∈ S,
          ((1 / ((ℓ - 1 : ℕ) : ℝ)) * ∑ y ∈ S.erase x, α y) *
            Finset.surjTupleMean (k - 1) (S.erase x) α := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hrhs_eq :
        (∑ x ∈ S, ((1 / ((ℓ - 1 : ℕ) : ℝ)) * ∑ y ∈ S.erase x, α y) *
          Finset.surjTupleMean (k - 1) (S.erase x) α) =
        (∑ x ∈ S, ∑ y ∈ S.erase x, α y * Finset.surjTupleMean (k - 1) (S.erase x) α) /
          ((ℓ - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_mul]
      ring
    rw [hrhs_eq, le_div_iff₀ hℓ1_pos_r, mul_comm]
    exact hrearr
  have h3_step : ∀ x ∈ S,
      ((1 / ((ℓ - 1 : ℕ) : ℝ)) * ∑ y ∈ S.erase x, α y) *
          Finset.surjTupleMean (k - 1) (S.erase x) α ≤
        Finset.surjTupleMean k (S.erase x) α := fun x hx ↦ by
    have hcard_er : (S.erase x).card = ℓ - 1 := Finset.card_erase_of_mem hx
    have hge := Finset.surjTupleMean_step_ge (S := S.erase x) (k := k)
      (by rw [hcard_er]; omega) (by rw [hcard_er]; omega)
      (fun u hu ↦ hα u (Finset.mem_of_mem_erase hu))
    rwa [hcard_er] at hge
  exact h1.trans (h2_step.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3_step)
    (by positivity)))

/-- Average of `∏_{i = 1}^k α(x_i)` over all tuples `x ∈ D^k` having `|Im(x)| = ℓ` distinct
entries. -/
@[expose] noncomputable def Finset.distinctSliceMean {Ω : Type*} [DecidableEq Ω] (k ℓ : ℕ)
    (D : Finset Ω) (α : Ω → ℝ) : ℝ :=
  (∑ x ∈ (Fintype.piFinset fun _ : Fin k ↦ D).filter (fun x ↦ (Finset.univ.image x).card = ℓ),
    ∏ i : Fin k, α (x i)) /
    (((Fintype.piFinset fun _ : Fin k ↦ D).filter
      fun x ↦ (Finset.univ.image x).card = ℓ).card : ℝ)

private theorem sum_distinctSlice_eq_powersetCard {Ω : Type*} [DecidableEq Ω] (k ℓ : ℕ)
    (D : Finset Ω) (α : Ω → ℝ) :
    (∑ x ∈ (Fintype.piFinset fun _ : Fin k ↦ D).filter (fun x ↦ (Finset.univ.image x).card = ℓ),
      ∏ i : Fin k, α (x i)) =
    ∑ S ∈ D.powersetCard ℓ, Finset.surjTupleSum k S α := by
  let X := (Fintype.piFinset fun _ : Fin k ↦ D).filter (fun x ↦ (Finset.univ.image x).card = ℓ)
  have hmaps : ∀ x ∈ X, Finset.univ.image x ∈ D.powersetCard ℓ := fun x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨hxD, hcard⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, hcard⟩
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact Fintype.mem_piFinset.mp hxD i
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSD : S ⊆ D := (Finset.mem_powersetCard.mp hS).1
  have hScard : S.card = ℓ := (Finset.mem_powersetCard.mp hS).2
  unfold Finset.surjTupleSum
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [X, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨_, _⟩, rfl⟩
    refine ⟨fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩
  · rintro ⟨hxS, him⟩
    exact ⟨⟨fun i ↦ hSD (hxS i), by rw [him, hScard]⟩, him⟩

private theorem card_distinctSlice_eq {Ω : Type*} [DecidableEq Ω] (k ℓ : ℕ) (D : Finset Ω) :
    ((Fintype.piFinset fun _ : Fin k ↦ D).filter
      fun x ↦ (Finset.univ.image x).card = ℓ).card =
    (D.card.choose ℓ) * Finset.surjTupleCount k ℓ := by
  have h1 := sum_distinctSlice_eq_powersetCard k ℓ D (fun _ ↦ (1 : ℝ))
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    surjTupleSum_const_one] at h1
  have hcongr :
      (∑ S ∈ D.powersetCard ℓ, (Finset.surjTupleCount k S.card : ℝ)) =
        (D.card.choose ℓ : ℝ) * (Finset.surjTupleCount k ℓ : ℝ) := by
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2],
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  rw [hcongr] at h1
  exact_mod_cast h1

private theorem distinctSliceMean_eq_avg_powersetCard {Ω : Type*} [DecidableEq Ω] {k ℓ : ℕ}
    {D : Finset Ω} (h1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (α : Ω → ℝ) :
    Finset.distinctSliceMean k ℓ D α =
      (∑ S ∈ D.powersetCard ℓ, Finset.surjTupleMean k S α) / (D.card.choose ℓ : ℝ) := by
  unfold Finset.distinctSliceMean Finset.surjTupleMean
  rw [sum_distinctSlice_eq_powersetCard, card_distinctSlice_eq]
  have hc_pos : (0 : ℝ) < Finset.surjTupleCount k ℓ :=
    Nat.cast_pos.mpr (surjTupleCount_pos h1 hℓk)
  have hsum :
      (∑ S ∈ D.powersetCard ℓ, Finset.surjTupleSum k S α /
        (Finset.surjTupleCount k S.card : ℝ)) =
      (∑ S ∈ D.powersetCard ℓ, Finset.surjTupleSum k S α) /
        (Finset.surjTupleCount k ℓ : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hsum, div_div, mul_comm (Finset.surjTupleCount k ℓ : ℝ), Nat.cast_mul]

/-- **Sah–Sawhney–Stoner–Zhao Proposition 4.2**: for nonnegative weights `α` on `D`, the slice
expectations `m_ℓ = E_{x ∈ D^k, |Im(x)| = ℓ}[∏_i α(x_i)]` satisfy `m_{ℓ_2} ≤ m_{ℓ_1}` whenever
`1 ≤ ℓ_1 ≤ ℓ_2 ≤ min(|D|, k)`. -/
theorem Finset.distinctSliceMean_antitone {Ω : Type*} [DecidableEq Ω] {k ℓ₁ ℓ₂ : ℕ}
    {D : Finset Ω} (h1 : 1 ≤ ℓ₁) (h12 : ℓ₁ ≤ ℓ₂) (h2D : ℓ₂ ≤ D.card) (h2k : ℓ₂ ≤ k)
    {α : Ω → ℝ} (hα : ∀ u ∈ D, 0 ≤ α u) :
    Finset.distinctSliceMean k ℓ₂ D α ≤ Finset.distinctSliceMean k ℓ₁ D α := by
  have hstep : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ D.card → ℓ ≤ k →
      Finset.distinctSliceMean k ℓ D α ≤ Finset.distinctSliceMean k (ℓ - 1) D α := by
    intro ℓ hℓ2 hℓD hℓk
    rw [distinctSliceMean_eq_avg_powersetCard (by omega) hℓk,
      distinctSliceMean_eq_avg_powersetCard (by omega) (by omega)]
    have hch1_pos : (0 : ℝ) < D.card.choose (ℓ - 1) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch2_pos : (0 : ℝ) < D.card.choose ℓ :=
      Nat.cast_pos.mpr (Nat.choose_pos hℓD)
    have h44 : ∀ S ∈ D.powersetCard ℓ,
        Finset.surjTupleMean k S α ≤
          (1 / (ℓ : ℝ)) * ∑ u ∈ S, Finset.surjTupleMean k (S.erase u) α := fun S hS ↦ by
      rcases Finset.mem_powersetCard.mp hS with ⟨hSD, hSc⟩
      have h := Finset.surjTupleMean_le_avg_erase (S := S) (k := k)
        (by rw [hSc]; exact hℓ2) (by rw [hSc]; exact hℓk) (fun u hu ↦ hα u (hSD hu))
      rwa [hSc] at h
    have hsum_le := Finset.sum_le_sum h44
    rw [← Finset.mul_sum] at hsum_le
    have hdouble :
        (∑ S ∈ D.powersetCard ℓ, ∑ u ∈ S, Finset.surjTupleMean k (S.erase u) α) =
          ((D.card - (ℓ - 1) : ℕ) : ℝ) *
            ∑ T ∈ D.powersetCard (ℓ - 1), Finset.surjTupleMean k T α := by
      let P₁ := (D.powersetCard ℓ ×ˢ D).filter fun p : Finset Ω × Ω ↦ p.2 ∈ p.1
      let P₂ := (D.powersetCard (ℓ - 1) ×ˢ D).filter fun q : Finset Ω × Ω ↦ q.2 ∉ q.1
      have hs1 :
          (∑ S ∈ D.powersetCard ℓ, ∑ u ∈ S, Finset.surjTupleMean k (S.erase u) α) =
            ∑ p ∈ P₁, Finset.surjTupleMean k (p.1.erase p.2) α := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSD : S ⊆ D := (Finset.mem_powersetCard.mp hS).1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext u
        simp only [Finset.mem_filter]
        exact ⟨fun hu ↦ ⟨hSD hu, hu⟩, fun ⟨_, hu⟩ ↦ hu⟩
      have hs2 :
          (∑ q ∈ P₂, Finset.surjTupleMean k q.1 α) =
            ((D.card - (ℓ - 1) : ℕ) : ℝ) *
              ∑ T ∈ D.powersetCard (ℓ - 1), Finset.surjTupleMean k T α := by
        rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rcases Finset.mem_powersetCard.mp hT with ⟨hTD, hTc⟩
        dsimp only
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        have hfeq : (D.filter fun u ↦ u ∉ T) = D \ T := by
          ext u; simp
        rw [hfeq, Finset.card_sdiff_of_subset hTD, hTc]
      rw [hs1, ← hs2]
      refine Finset.sum_bij (fun p _ ↦ (p.1.erase p.2, p.2)) ?_ ?_ ?_ ?_
      · rintro ⟨S, u⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hpD, huS⟩
        rcases Finset.mem_product.mp hpD with ⟨hS, huD⟩
        rcases Finset.mem_powersetCard.mp hS with ⟨hSD, hSc⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
          huD⟩, Finset.notMem_erase u S⟩
        · exact (Finset.erase_subset u S).trans hSD
        · rw [Finset.card_erase_of_mem huS, hSc]
      · rintro ⟨S₁, u₁⟩ hp₁ ⟨S₂, u₂⟩ hp₂ hEq
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨hT, rfl⟩
        have hu₁ : u₁ ∈ S₁ := (Finset.mem_filter.mp hp₁).2
        have hu₂ : u₁ ∈ S₂ := (Finset.mem_filter.mp hp₂).2
        have hS : S₁ = S₂ := by
          rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, hT]
        exact Prod.ext hS rfl
      · rintro ⟨T, u⟩ hq
        rcases Finset.mem_filter.mp hq with ⟨hqD, hu_not_T⟩
        rcases Finset.mem_product.mp hqD with ⟨hT, huD⟩
        rcases Finset.mem_powersetCard.mp hT with ⟨hTD, hTc⟩
        refine ⟨(insert u T, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, huD⟩, Finset.mem_insert_self u T⟩, ?_⟩
        · exact Finset.insert_subset_iff.mpr ⟨huD, hTD⟩
        · rw [Finset.card_insert_of_notMem hu_not_T, hTc]; omega
        · simp [Finset.erase_insert hu_not_T]
      · intros; rfl
    rw [hdouble] at hsum_le
    have hchoose_id :
        (D.card.choose ℓ : ℝ) * (ℓ : ℝ) =
          (D.card.choose (ℓ - 1) : ℝ) * ((D.card - (ℓ - 1) : ℕ) : ℝ) := by
      have hnat := Nat.choose_succ_right_eq D.card (ℓ - 1)
      have hsub : ℓ - 1 + 1 = ℓ := by omega
      rw [hsub] at hnat
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hsum_le hch2_pos.le
    refine hdiv.trans (le_of_eq ?_)
    have hℓ_pos_r : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
    field_simp [hℓ_pos_r.ne', hch1_pos.ne', hch2_pos.ne']
    linear_combination
      -(∑ T ∈ D.powersetCard (ℓ - 1), Finset.surjTupleMean k T α) * hchoose_id
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => simp only [Nat.add_zero, le_rfl]
  | succ d ihd =>
    have hcurr := hstep (ℓ₁ + d + 1) (by omega) h2D h2k
    have hsub : ℓ₁ + d + 1 - 1 = ℓ₁ + d := by omega
    rw [hsub] at hcurr
    exact hcurr.trans (ihd (by omega) (by omega) (by omega))

/-- **Sah–Sawhney–Stoner–Zhao Corollary 4.5** (multiplication-form Chebyshev correlation on `D^k`):
for nonnegative weights `α` on `D` and any function `g : ℕ → ℝ` that is antitone on
`{1, …, min(|D|, k)}`,
`(|D|^k) * ∑_{x ∈ D^k} g(|Im(x)|) ∏_i α(x_i) ≥
(∑_{x ∈ D^k} g(|Im(x)|)) * (∑_{x ∈ D^k} ∏_i α(x_i))`. -/
theorem Finset.sum_antitone_distinctCard_mul_prod_ge {Ω : Type*} [DecidableEq Ω] {k : ℕ}
    (hk : 1 ≤ k) (D : Finset Ω) {α : Ω → ℝ} (hα : ∀ u ∈ D, 0 ≤ α u) {g : ℕ → ℝ}
    (hg_anti : ∀ ℓ₁ ℓ₂, 1 ≤ ℓ₁ → ℓ₁ ≤ ℓ₂ → ℓ₂ ≤ min D.card k → g ℓ₂ ≤ g ℓ₁) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ D), g (Finset.univ.image x).card) *
        (∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ D), ∏ i : Fin k, α (x i)) ≤
      ((D.card : ℝ) ^ k) *
        ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ D),
          g (Finset.univ.image x).card * ∏ i : Fin k, α (x i) := by
  let P := Fintype.piFinset (fun _ : Fin k ↦ D)
  by_cases hD : D = ∅
  · subst hD
    have hP_empty : P = ∅ := by
      ext x
      simp only [P, Fintype.mem_piFinset, Finset.notMem_empty]
      exact ⟨fun hx ↦ hx ⟨0, hk⟩, False.elim⟩
    simp [P, hP_empty]
  · have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
    let L := Finset.Icc 1 (min D.card k)
    let slice : ℕ → Finset (Fin k → Ω) := fun ℓ ↦
      P.filter fun x ↦ (Finset.univ.image x).card = ℓ
    have hmaps : ∀ x ∈ P, (Finset.univ.image x).card ∈ L := fun x hx ↦ by
      refine Finset.mem_Icc.mpr ⟨?_, le_min ?_ ?_⟩
      · exact Finset.card_pos.mpr ⟨x ⟨0, hk⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · refine Finset.card_le_card fun u hu ↦ ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        exact Fintype.mem_piFinset.mp hx i
      · exact Finset.card_image_le.trans (by simp)
    let N : ℕ → ℝ := fun ℓ ↦ ((slice ℓ).card : ℝ)
    let S_sum : ℕ → ℝ := fun ℓ ↦ ∑ x ∈ slice ℓ, ∏ i : Fin k, α (x i)
    have hP_card : ((D.card : ℝ) ^ k) = ∑ ℓ ∈ L, N ℓ := by
      have hc := Finset.card_eq_sum_card_fiberwise hmaps
      have hP_c : P.card = D.card ^ k := Fintype.card_piFinset_const D k
      rw [hP_c] at hc
      dsimp only [N, slice]
      rw [← Nat.cast_sum, ← hc]
      norm_cast
    have hsum_g : (∑ x ∈ P, g (Finset.univ.image x).card) = ∑ ℓ ∈ L, N ℓ * g ℓ := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
        Finset.sum_const, nsmul_eq_mul]
    have hsum_α : (∑ x ∈ P, ∏ i : Fin k, α (x i)) = ∑ ℓ ∈ L, S_sum ℓ :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    have hsum_gα :
        (∑ x ∈ P, g (Finset.univ.image x).card * ∏ i : Fin k, α (x i)) =
          ∑ ℓ ∈ L, g ℓ * S_sum ℓ := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
        ← Finset.mul_sum]
    rw [hP_card, hsum_g, hsum_α, hsum_gα]
    have hpair : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L,
        (g ℓ₁ - g ℓ₂) * (N ℓ₂ * S_sum ℓ₁ - N ℓ₁ * S_sum ℓ₂) ≥ 0 := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
      rcases Finset.mem_Icc.mp hℓ₁ with ⟨h1_lo, h1_hi⟩
      rcases Finset.mem_Icc.mp hℓ₂ with ⟨h2_lo, h2_hi⟩
      have hN_pos : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ min D.card k → 0 < N ℓ := fun ℓ hlo hhi ↦ by
        dsimp only [N, slice, P]
        rw [card_distinctSlice_eq]
        have hch : 0 < D.card.choose ℓ := Nat.choose_pos (le_trans hhi (min_le_left _ _))
        have hsc : 0 < Finset.surjTupleCount k ℓ :=
          surjTupleCount_pos hlo (le_trans hhi (min_le_right _ _))
        exact_mod_cast Nat.mul_pos hch hsc
      have hS_eq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ min D.card k →
          S_sum ℓ = N ℓ * Finset.distinctSliceMean k ℓ D α := fun ℓ hlo hhi ↦ by
        have hp := hN_pos ℓ hlo hhi
        unfold Finset.distinctSliceMean
        dsimp only [S_sum, N, slice, P]
        rw [mul_div_cancel₀ _ hp.ne']
      rw [hS_eq ℓ₁ h1_lo h1_hi, hS_eq ℓ₂ h2_lo h2_hi]
      have hfac :
          (g ℓ₁ - g ℓ₂) *
            (N ℓ₂ * (N ℓ₁ * Finset.distinctSliceMean k ℓ₁ D α) -
              N ℓ₁ * (N ℓ₂ * Finset.distinctSliceMean k ℓ₂ D α)) =
          N ℓ₁ * N ℓ₂ * ((g ℓ₁ - g ℓ₂) *
            (Finset.distinctSliceMean k ℓ₁ D α - Finset.distinctSliceMean k ℓ₂ D α)) := by
        ring
      rw [hfac]
      have hN12_nn : 0 ≤ N ℓ₁ * N ℓ₂ :=
        mul_nonneg (hN_pos ℓ₁ h1_lo h1_hi).le (hN_pos ℓ₂ h2_lo h2_hi).le
      refine mul_nonneg hN12_nn ?_
      rcases le_total ℓ₁ ℓ₂ with hle | hge
      · have hg := hg_anti ℓ₁ ℓ₂ h1_lo hle h2_hi
        have hm := Finset.distinctSliceMean_antitone h1_lo hle
          (le_trans h2_hi (min_le_left _ _)) (le_trans h2_hi (min_le_right _ _)) hα
        exact mul_nonneg (by linarith) (by linarith)
      · have hg := hg_anti ℓ₂ ℓ₁ h2_lo hge h1_hi
        have hm := Finset.distinctSliceMean_antitone h2_lo hge
          (le_trans h1_hi (min_le_left _ _)) (le_trans h1_hi (min_le_right _ _)) hα
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hident :
        2 * (((∑ ℓ ∈ L, N ℓ) * ∑ ℓ ∈ L, g ℓ * S_sum ℓ) -
            (∑ ℓ ∈ L, N ℓ * g ℓ) * ∑ ℓ ∈ L, S_sum ℓ) =
          ∑ ℓ₁ ∈ L, ∑ ℓ₂ ∈ L, (g ℓ₁ - g ℓ₂) * (N ℓ₂ * S_sum ℓ₁ - N ℓ₁ * S_sum ℓ₂) := by
      have expand_pair : ∀ f₁ f₂ : ℕ → ℝ,
          (∑ ℓ₁ ∈ L, f₁ ℓ₁) * (∑ ℓ₂ ∈ L, f₂ ℓ₂) =
            ∑ ℓ₁ ∈ L, ∑ ℓ₂ ∈ L, f₁ ℓ₁ * f₂ ℓ₂ := fun f₁ f₂ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      have hrhs :
          (∑ ℓ₁ ∈ L, ∑ ℓ₂ ∈ L, (g ℓ₁ - g ℓ₂) * (N ℓ₂ * S_sum ℓ₁ - N ℓ₁ * S_sum ℓ₂)) =
            (∑ ℓ₁ ∈ L, ∑ ℓ₂ ∈ L, (g ℓ₁ * S_sum ℓ₁) * N ℓ₂) +
              (∑ ℓ₁ ∈ L, ∑ ℓ₂ ∈ L, N ℓ₁ * (g ℓ₂ * S_sum ℓ₂)) -
              (∑ ℓ₁ ∈ L, ∑ ℓ₂ ∈ L, (N ℓ₁ * g ℓ₁) * S_sum ℓ₂) -
              (∑ ℓ₁ ∈ L, ∑ ℓ₂ ∈ L, S_sum ℓ₁ * (N ℓ₂ * g ℓ₂)) := by
        have hpt : ∀ ℓ₁ ℓ₂,
            (g ℓ₁ - g ℓ₂) * (N ℓ₂ * S_sum ℓ₁ - N ℓ₁ * S_sum ℓ₂) =
              (((g ℓ₁ * S_sum ℓ₁) * N ℓ₂ + N ℓ₁ * (g ℓ₂ * S_sum ℓ₂)) -
                (N ℓ₁ * g ℓ₁) * S_sum ℓ₂) - S_sum ℓ₁ * (N ℓ₂ * g ℓ₂) :=
          fun _ _ ↦ by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hrhs, ← expand_pair, ← expand_pair, ← expand_pair, ← expand_pair]
      ring
    have hsum_nn :
        0 ≤ ∑ ℓ₁ ∈ L, ∑ ℓ₂ ∈ L, (g ℓ₁ - g ℓ₂) * (N ℓ₂ * S_sum ℓ₁ - N ℓ₁ * S_sum ℓ₂) :=
      Finset.sum_nonneg fun ℓ₁ hℓ₁ ↦ Finset.sum_nonneg fun ℓ₂ hℓ₂ ↦ hpair ℓ₁ hℓ₁ ℓ₂ hℓ₂
    linarith

end SurjectiveMoments
