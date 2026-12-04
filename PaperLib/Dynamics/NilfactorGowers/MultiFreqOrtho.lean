module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multi-Frequency Orthogonality and Even-Exponent Khintchine

Combinatorial and Rademacher building blocks for the Ionescu–Wainger multi-frequency
multiplier theorem:

1. **Generalized hypergraph Hölder / vertex-elimination inequality** (`hypergraph_holder_le`,
   `exists_vertex_elim_sum_le`): controls `2r`-fold sums over `k`-element prime sets in which
   every prime appears at least twice by `C(k, r) * (∑ w(S)^2)^r`.
2. **Uniform finite averages** (`finAvg`) and basic algebraic/convexity identities.
3. **Hilbert-valued even-exponent Khintchine and Marcinkiewicz–Zygmund inequalities**
   (`hilbert_khintchine_lower_even`, `exists_hilbert_khintchine_upper_even`,
   `exists_hilbert_mz_even_le`): pure finite-average Rademacher bounds for Hilbert-valued
   operators at even exponents `2r`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory

namespace MeasureTheory.IonescuWainger

/-! ### 1. Generalized Hypergraph Hölder and Vertex Elimination -/

/-- The finite box of functions `Fin m → ℕ` whose `v`-th coordinate lies in `P` for `v ∈ U`
and equals `0` for `v ∉ U`. -/
def boxOn {m : ℕ} (P : Finset ℕ) (U : Finset (Fin m)) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun v : Fin m ↦ if v ∈ U then P else {0}

lemma mem_boxOn {m : ℕ} {P : Finset ℕ} {U : Finset (Fin m)} {x : Fin m → ℕ} :
    x ∈ boxOn P U ↔ ∀ v : Fin m, (v ∈ U → x v ∈ P) ∧ (v ∉ U → x v = 0) := by
  simp only [boxOn, Fintype.mem_piFinset]
  constructor
  · intro h v
    have hv := h v
    by_cases hmem : v ∈ U
    · simp only [hmem, ↓reduceIte] at hv
      exact ⟨fun _ ↦ hv, fun hne ↦ absurd hmem hne⟩
    · simp only [hmem, ↓reduceIte, Finset.mem_singleton] at hv
      exact ⟨fun h' ↦ absurd h' hmem, fun _ ↦ hv⟩
  · intro h v
    by_cases hmem : v ∈ U
    · simp only [hmem, ↓reduceIte]
      exact (h v).1 hmem
    · simp only [hmem, ↓reduceIte, Finset.mem_singleton]
      exact (h v).2 hmem

@[simp]
lemma boxOn_empty {m : ℕ} (P : Finset ℕ) :
    boxOn P (∅ : Finset (Fin m)) = {0} := by
  ext x
  simp only [mem_boxOn, Finset.notMem_empty, IsEmpty.forall_iff, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun v ↦ h v not_false, fun h v _ ↦ by simp [h]⟩

lemma sum_boxOn_insert {m : ℕ} {P : Finset ℕ} {U : Finset (Fin m)} {v : Fin m}
    (hv : v ∉ U) (f : (Fin m → ℕ) → ℝ) :
    ∑ x ∈ boxOn P (insert v U), f x =
      ∑ x ∈ boxOn P U, ∑ p ∈ P, f (Function.update x v p) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ ↦ (Function.update x v 0, x v)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product]
    rw [mem_boxOn] at hx
    refine ⟨mem_boxOn.mpr fun w ↦ ?_, (hx v).1 (Finset.mem_insert_self v U)⟩
    dsimp only
    by_cases hw : w = v
    · subst hw
      exact ⟨fun h ↦ absurd h hv, fun _ ↦ Function.update_self w 0 x⟩
    · rw [Function.update_of_ne hw]
      exact ⟨fun h ↦ (hx w).1 (Finset.mem_insert_of_mem h),
        fun h ↦ (hx w).2 (by simpa [hw] using h)⟩
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Prod.mk.injEq] at h
    funext w
    by_cases hw : w = v
    · subst hw; exact h.2
    · have h1 := congrFun h.1 w
      simpa [Function.update_of_ne hw] using h1
  · intro ⟨x, p⟩ hxp
    rw [Finset.mem_product] at hxp
    have hxU := mem_boxOn.mp hxp.1
    refine ⟨Function.update x v p, mem_boxOn.mpr fun w ↦ ?_, ?_⟩
    · by_cases hw : w = v
      · subst hw
        simp [Function.update_self, hxp.2]
      · rw [Function.update_of_ne hw]
        exact ⟨fun h ↦ (hxU w).1 (by simpa [hw] using h),
          fun h ↦ (hxU w).2 (fun hwU ↦ h (Finset.mem_insert_of_mem hwU))⟩
    · simp only [Prod.mk.injEq, Function.update_idem, Function.update_self, and_true]
      funext w
      by_cases hw : w = v
      · subst hw
        have hxw : x w = 0 := (hxU w).2 hv
        simp [Function.update_self, hxw]
      · simp [Function.update_of_ne hw]
  · intro x _
    simp [Function.update_idem, Function.update_eq_self]

/-- For `K ≥ 2` nonnegative vectors `u t` on `P`, `∑ p ∈ P, ∏ t ∈ I, u t p ≤ ∏ t ∈ I, ‖u t‖₂`. -/
lemma sum_prod_le_prod_sqrt_sum_sq {ι α : Type*} (P : Finset α) (I : Finset ι)
    (hI : 2 ≤ I.card) {u : ι → α → ℝ} (hu : ∀ t ∈ I, ∀ p ∈ P, 0 ≤ u t p) :
    ∑ p ∈ P, ∏ t ∈ I, u t p ≤ ∏ t ∈ I, Real.sqrt (∑ p ∈ P, u t p ^ 2) := by
  have hIpos : 0 < I.card := by omega
  have hI_real_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hIpos
  have h1 : ∀ p ∈ P, ∏ t ∈ I, u t p ≤
      ∏ t ∈ I, ((∑ q ∈ P, u t q ^ I.card) ^ (1 / (I.card : ℝ))) *
        (if ∑ q ∈ P, u t q ^ I.card = 0 then 0
          else u t p / (∑ q ∈ P, u t q ^ I.card) ^ (1 / (I.card : ℝ))) := by
    intro p hp
    refine le_of_eq (Finset.prod_congr rfl fun t ht ↦ ?_)
    by_cases hsum : ∑ q ∈ P, u t q ^ I.card = 0
    · simp only [hsum, ↓reduceIte, mul_zero]
      have hle : u t p ^ I.card ≤ ∑ q ∈ P, u t q ^ I.card :=
        Finset.single_le_sum (fun q hq ↦ pow_nonneg (hu t ht q hq) _) hp
      have h0 : u t p ^ I.card = 0 := le_antisymm (hsum ▸ hle) (pow_nonneg (hu t ht p hp) _)
      exact eq_zero_of_pow_eq_zero h0
    · simp only [hsum, ↓reduceIte]
      have hpos : 0 < ∑ q ∈ P, u t q ^ I.card :=
        lt_of_le_of_ne (Finset.sum_nonneg fun q hq ↦ pow_nonneg (hu t ht q hq) _) (Ne.symm hsum)
      have hrpos : 0 < (∑ q ∈ P, u t q ^ I.card) ^ (1 / (I.card : ℝ)) :=
        Real.rpow_pos_of_pos hpos _
      exact (mul_div_cancel₀ _ hrpos.ne').symm
  -- Generalized Hölder via AM-GM on normalized vectors
  have hholder : ∑ p ∈ P, ∏ t ∈ I, u t p ≤
      ∏ t ∈ I, (∑ q ∈ P, u t q ^ I.card) ^ (1 / (I.card : ℝ)) := by
    by_cases hzero : ∃ t ∈ I, ∑ q ∈ P, u t q ^ I.card = 0
    · obtain ⟨t₀, ht₀, hsum₀⟩ := hzero
      have hprod0 : ∏ t ∈ I, (∑ q ∈ P, u t q ^ I.card) ^ (1 / (I.card : ℝ)) = 0 := by
        refine Finset.prod_eq_zero ht₀ ?_
        rw [hsum₀, Real.zero_rpow (by positivity)]
      rw [hprod0]
      refine le_of_eq (Finset.sum_eq_zero fun p hp ↦ Finset.prod_eq_zero ht₀ ?_)
      have hle : u t₀ p ^ I.card ≤ ∑ q ∈ P, u t₀ q ^ I.card :=
        Finset.single_le_sum (fun q hq ↦ pow_nonneg (hu t₀ ht₀ q hq) _) hp
      exact eq_zero_of_pow_eq_zero (le_antisymm (hsum₀ ▸ hle) (pow_nonneg (hu t₀ ht₀ p hp) _))
    · push Not at hzero
      have hSpos : ∀ t ∈ I, 0 < ∑ q ∈ P, u t q ^ I.card := fun t ht ↦
        lt_of_le_of_ne (Finset.sum_nonneg fun q hq ↦ pow_nonneg (hu t ht q hq) _)
          (Ne.symm (hzero t ht))
      let M : ι → ℝ := fun t ↦ (∑ q ∈ P, u t q ^ I.card) ^ (1 / (I.card : ℝ))
      have hMpos : ∀ t ∈ I, 0 < M t := fun t ht ↦ Real.rpow_pos_of_pos (hSpos t ht) _
      have hMprod_pos : 0 < ∏ t ∈ I, M t := Finset.prod_pos hMpos
      suffices hnorm : ∑ p ∈ P, ∏ t ∈ I, (u t p / M t) ≤ 1 by
        calc ∑ p ∈ P, ∏ t ∈ I, u t p
            = ∑ p ∈ P, (∏ t ∈ I, M t) * ∏ t ∈ I, (u t p / M t) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun t ht ↦ (mul_div_cancel₀ _ (hMpos t ht).ne').symm
          _ = (∏ t ∈ I, M t) * ∑ p ∈ P, ∏ t ∈ I, (u t p / M t) := by rw [Finset.mul_sum]
          _ ≤ (∏ t ∈ I, M t) * 1 := mul_le_mul_of_nonneg_left hnorm hMprod_pos.le
          _ = ∏ t ∈ I, M t := mul_one _
      have hamgm : ∀ p ∈ P, ∏ t ∈ I, (u t p / M t) ≤
          ∑ t ∈ I, (1 / (I.card : ℝ)) * (u t p / M t) ^ I.card := by
        intro p hp
        have h := Real.geom_mean_le_arith_mean_weighted I
          (fun _ ↦ (1 / (I.card : ℝ)))
          (fun t ↦ (u t p / M t) ^ I.card)
          (fun _ _ ↦ by positivity)
          (by simp [Finset.sum_const, nsmul_eq_mul, hI_real_pos.ne'])
          (fun t ht ↦ pow_nonneg (div_nonneg (hu t ht p hp) (hMpos t ht).le) _)
        convert h using 1
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        have hnn : 0 ≤ u t p / M t := div_nonneg (hu t ht p hp) (hMpos t ht).le
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn,
          mul_one_div_cancel hI_real_pos.ne', Real.rpow_one]
      calc ∑ p ∈ P, ∏ t ∈ I, (u t p / M t)
          ≤ ∑ p ∈ P, ∑ t ∈ I, (1 / (I.card : ℝ)) * (u t p / M t) ^ I.card :=
            Finset.sum_le_sum hamgm
        _ = ∑ t ∈ I, (1 / (I.card : ℝ)) * ∑ p ∈ P, (u t p / M t) ^ I.card := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ by rw [Finset.mul_sum]
        _ = ∑ t ∈ I, (1 / (I.card : ℝ)) * 1 := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            congr 1
            have hMp : M t ^ I.card = ∑ q ∈ P, u t q ^ I.card := by
              dsimp only [M]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (hSpos t ht).le,
                one_div_mul_cancel hI_real_pos.ne', Real.rpow_one]
            simp_rw [div_pow, ← Finset.sum_div, hMp]
            exact div_self (hSpos t ht).ne'
        _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, hI_real_pos.ne']
  -- Monotonicity of ℓ^p norms: (∑ u^K)^(1/K) ≤ (∑ u^2)^(1/2) for K ≥ 2
  refine hholder.trans ?_
  gcongr with t ht
  · exact fun t ht ↦ Real.rpow_nonneg (Finset.sum_nonneg fun q hq ↦ pow_nonneg (hu t ht q hq) _) _
  rw [Real.sqrt_eq_rpow]
  set S₂ : ℝ := ∑ q ∈ P, u t q ^ 2
  have hS₂nn : 0 ≤ S₂ := Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  by_cases hS₂ : S₂ = 0
  · have hzero : ∀ q ∈ P, u t q = 0 := fun q hq ↦ by
      have hle : u t q ^ 2 ≤ S₂ := Finset.single_le_sum (fun x _ ↦ sq_nonneg _) hq
      exact sq_eq_zero_iff.mp (le_antisymm (hS₂ ▸ hle) (sq_nonneg _))
    rw [hS₂, Real.zero_rpow (by positivity)]
    have hsum0 : ∑ q ∈ P, u t q ^ I.card = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by rw [hzero q hq, zero_pow hIpos.ne']
    rw [hsum0, Real.zero_rpow (by positivity)]
  · have hS₂pos : 0 < S₂ := lt_of_le_of_ne hS₂nn (Ne.symm hS₂)
    have hle_sum : ∑ q ∈ P, u t q ^ I.card ≤ S₂ ^ ((I.card : ℝ) / 2) := by
      have hterm : ∀ q ∈ P, u t q ^ I.card ≤ (u t q ^ 2) * S₂ ^ ((I.card - 2 : ℕ) / (2 : ℝ)) := by
        intro q hq
        have hq2 : u t q ^ 2 ≤ S₂ := Finset.single_le_sum (fun x _ ↦ sq_nonneg _) hq
        have hq_le : u t q ≤ S₂ ^ (1 / 2 : ℝ) := by
          have := Real.rpow_le_rpow (sq_nonneg (u t q)) hq2 (by positivity : (0 : ℝ) ≤ 1 / 2)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (hu t ht q hq),
            show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at this
        have hpow : u t q ^ (I.card - 2) ≤ (S₂ ^ (1 / 2 : ℝ)) ^ (I.card - 2) :=
          pow_le_pow_left₀ (hu t ht q hq) hq_le _
        calc u t q ^ I.card
            = u t q ^ 2 * u t q ^ (I.card - 2) := by
              rw [← pow_add, Nat.add_sub_of_le hI]
          _ ≤ u t q ^ 2 * (S₂ ^ (1 / 2 : ℝ)) ^ (I.card - 2) :=
              mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
          _ = u t q ^ 2 * S₂ ^ ((I.card - 2 : ℕ) / (2 : ℝ)) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul hS₂nn]
              ring_nf
      calc ∑ q ∈ P, u t q ^ I.card
          ≤ ∑ q ∈ P, u t q ^ 2 * S₂ ^ ((I.card - 2 : ℕ) / (2 : ℝ)) := Finset.sum_le_sum hterm
        _ = S₂ * S₂ ^ ((I.card - 2 : ℕ) / (2 : ℝ)) := by rw [← Finset.sum_mul]
        _ = S₂ ^ (1 + ((I.card - 2 : ℕ) : ℝ) / 2) := by
            rw [← Real.rpow_one_add' hS₂nn (by positivity)]
        _ = S₂ ^ ((I.card : ℝ) / 2) := by
            congr 1
            rw [Nat.cast_sub hI]
            push_cast
            ring
    calc (∑ q ∈ P, u t q ^ I.card) ^ (1 / (I.card : ℝ))
        ≤ (S₂ ^ ((I.card : ℝ) / 2)) ^ (1 / (I.card : ℝ)) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun q hq ↦ pow_nonneg (hu t ht q hq) _)
            hle_sum (by positivity)
      _ = S₂ ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hS₂nn]
          congr 1
          field_simp [hI_real_pos.ne']

/-- **Generalized hypergraph Hölder / Loomis–Whitney inequality**:
If every active variable `v ∈ U` appears in at least two hyperedges `E t`, and `a t` is
nonnegative and depends only on coordinates in `E t`, then
`∑ x ∈ boxOn P U, ∏ t, a t x ≤ ∏ t, √(∑ y ∈ boxOn P (E t), a t y ^ 2)`. -/
public theorem hypergraph_holder_le {m K : ℕ} (P : Finset ℕ) :
    ∀ (U : Finset (Fin m)) (E : Fin K → Finset (Fin m))
      (_hEU : ∀ t, E t ⊆ U)
      (_hdeg : ∀ v ∈ U, 2 ≤ (Finset.univ.filter (fun t : Fin K ↦ v ∈ E t)).card)
      (a : Fin K → (Fin m → ℕ) → ℝ)
      (_ha_nn : ∀ t x, 0 ≤ a t x)
      (_ha_dep : ∀ t x y, (∀ v ∈ E t, x v = y v) → a t x = a t y),
      ∑ x ∈ boxOn P U, ∏ t : Fin K, a t x ≤
        ∏ t : Fin K, Real.sqrt (∑ y ∈ boxOn P (E t), a t y ^ 2) := by
  classical
  intro U
  induction U using Finset.induction with
  | empty =>
    intro E hEU _ a ha_nn _
    have hE0 : ∀ t, E t = ∅ := fun t ↦ Finset.subset_empty.mp (hEU t)
    simp only [boxOn_empty, hE0, Finset.sum_singleton]
    exact le_of_eq (Finset.prod_congr rfl fun t _ ↦ (Real.sqrt_sq (ha_nn t 0)).symm)
  | insert v U' hv ih =>
    intro E hEU hdeg a ha_nn ha_dep
    let I : Finset (Fin K) := Finset.univ.filter (fun t : Fin K ↦ v ∈ E t)
    have hIcard : 2 ≤ I.card := hdeg v (Finset.mem_insert_self v U')
    let E' : Fin K → Finset (Fin m) := fun t ↦ (E t).erase v
    let b : Fin K → (Fin m → ℕ) → ℝ := fun t x ↦
      if t ∈ I then Real.sqrt (∑ p ∈ P, a t (Function.update x v p) ^ 2) else a t x
    have hE'U : ∀ t, E' t ⊆ U' := fun t w hw ↦ by
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
      exact (Finset.mem_insert.mp (hEU t hmem)).resolve_left hne
    have hdeg' : ∀ w ∈ U', 2 ≤ (Finset.univ.filter (fun t : Fin K ↦ w ∈ E' t)).card := by
      intro w hw
      have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
      have hfilt : Finset.univ.filter (fun t : Fin K ↦ w ∈ E' t) =
          Finset.univ.filter (fun t : Fin K ↦ w ∈ E t) := by
        ext t
        simp [E', hwv]
      rw [hfilt]
      exact hdeg w (Finset.mem_insert_of_mem hw)
    have hb_nn : ∀ t x, 0 ≤ b t x := fun t x ↦ by
      dsimp only [b]
      split_ifs
      · exact Real.sqrt_nonneg _
      · exact ha_nn t x
    have hb_dep : ∀ t x y, (∀ w ∈ E' t, x w = y w) → b t x = b t y := by
      intro t x y hxy
      dsimp only [b]
      split_ifs with ht
      · congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 1
        refine ha_dep t _ _ fun w hw ↦ ?_
        by_cases hwv : w = v
        · subst hwv; simp [Function.update_self]
        · rw [Function.update_of_ne hwv, Function.update_of_ne hwv]
          exact hxy w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
      · refine ha_dep t x y fun w hw ↦ ?_
        have hwv : w ≠ v := fun h ↦ ht (by simp [I, h ▸ hw])
        exact hxy w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
    -- Peel off variable `v` using `sum_prod_le_prod_sqrt_sum_sq`
    have hpeel : ∑ x ∈ boxOn P (insert v U'), ∏ t : Fin K, a t x ≤
        ∑ x ∈ boxOn P U', ∏ t : Fin K, b t x := by
      rw [sum_boxOn_insert hv]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hsplit : ∀ p ∈ P, ∏ t : Fin K, a t (Function.update x v p) =
          (∏ t ∈ Iᶜ, a t x) * ∏ t ∈ I, a t (Function.update x v p) := by
        intro p _
        rw [← Finset.prod_compl_mul_prod I]
        congr 1
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        refine ha_dep t _ _ fun w hw ↦ ?_
        have hwv : w ≠ v := fun h ↦ by
          have : t ∈ I := by simp [I, h ▸ hw]
          exact (Finset.mem_compl.mp ht) this
        exact Function.update_of_ne hwv p x
      calc ∑ p ∈ P, ∏ t : Fin K, a t (Function.update x v p)
          = ∑ p ∈ P, (∏ t ∈ Iᶜ, a t x) * ∏ t ∈ I, a t (Function.update x v p) :=
            Finset.sum_congr rfl hsplit
        _ = (∏ t ∈ Iᶜ, a t x) * ∑ p ∈ P, ∏ t ∈ I, a t (Function.update x v p) := by
            rw [← Finset.mul_sum]
        _ ≤ (∏ t ∈ Iᶜ, a t x) * ∏ t ∈ I, Real.sqrt (∑ p ∈ P, a t (Function.update x v p) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (sum_prod_le_prod_sqrt_sum_sq P I hIcard fun t _ p _ ↦ ha_nn t _)
              (Finset.prod_nonneg fun t _ ↦ ha_nn t x)
        _ = ∏ t : Fin K, b t x := by
            rw [← Finset.prod_compl_mul_prod I]
            congr 1
            · refine Finset.prod_congr rfl fun t ht ↦ ?_
              simp [b, Finset.mem_compl.mp ht]
            · refine Finset.prod_congr rfl fun t ht ↦ ?_
              simp [b, ht]
    refine hpeel.trans ((ih E' hE'U hdeg' b hb_nn hb_dep).trans (le_of_eq ?_))
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    congr 1
    by_cases ht : t ∈ I
    · have hvEt : v ∈ E t := (Finset.mem_filter.mp ht).2
      have hins : insert v (E' t) = E t := Finset.insert_erase hvEt
      rw [← hins, sum_boxOn_insert (Finset.notMem_erase v (E t))]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [b, ht, ↓reduceIte]
      exact Real.sq_sqrt (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
    · have hvEt : v ∉ E t := fun h ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
      have hEq : E' t = E t := Finset.erase_eq_of_notMem hvEt
      rw [hEq]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [b, ht]

/-- A `2r`-tuple of finite sets of naturals is *paired* if every element appearing in the union
of the tuple appears in at least two of the `2r` sets. -/
def isPairedTuple {r : ℕ} (S : Fin (2 * r) → Finset ℕ) : Prop :=
  ∀ p ∈ Finset.univ.biUnion S,
    2 ≤ (Finset.univ.filter (fun t : Fin (2 * r) ↦ p ∈ S t)).card

instance {r : ℕ} (S : Fin (2 * r) → Finset ℕ) : Decidable (isPairedTuple S) := by
  unfold isPairedTuple
  infer_instance

/-- **Vertex-elimination hypergraph bound** (Ionescu–Wainger Lemma 2.1):
Summing `∏ t : Fin (2 * r), w (S t)` over all paired `2r`-tuples `S` of `k`-element subsets of `P`
is controlled by `C(k, r) * (∑ A ∈ P.powersetCard k, w A ^ 2) ^ r` uniformly in `P`. -/
public theorem exists_vertex_elim_sum_le (k r : ℕ) :
    ∃ C : ℝ≥0, ∀ (P : Finset ℕ) (w : Finset ℕ → ℝ), (∀ A, 0 ≤ w A) →
      ∑ S ∈ (Fintype.piFinset fun _ : Fin (2 * r) ↦ P.powersetCard k).filter
          (fun S ↦ isPairedTuple S),
        ∏ t : Fin (2 * r), w (S t) ≤
      (C : ℝ) * (∑ A ∈ P.powersetCard k, w A ^ 2) ^ r := by
  classical
  let m : ℕ := 2 * r * k
  let patterns : Finset (Finset (Fin m) × (Fin (2 * r) → Finset (Fin m))) :=
    (Finset.univ : Finset (Finset (Fin m) × (Fin (2 * r) → Finset (Fin m)))).filter fun pat ↦
      (∀ t, pat.2 t ⊆ pat.1) ∧
      (∀ t, (pat.2 t).card = k) ∧
      (∀ v ∈ pat.1, 2 ≤ (Finset.univ.filter (fun t : Fin (2 * r) ↦ v ∈ pat.2 t)).card)
  refine ⟨⟨(patterns.card : ℝ) * (k.factorial : ℝ) ^ r, by positivity⟩, fun P w hw ↦ ?_⟩
  let goodS := (Fintype.piFinset fun _ : Fin (2 * r) ↦ P.powersetCard k).filter
    (fun S ↦ isPairedTuple S)
  let canonU (S : Fin (2 * r) → Finset ℕ) : Finset (Fin m) :=
    Finset.univ.filter fun v : Fin m ↦ v.1 < (Finset.univ.biUnion S).card
  let canonX (S : Fin (2 * r) → Finset ℕ) (v : Fin m) : ℕ :=
    let L := (Finset.univ.biUnion S).sort (· ≤ ·)
    if h : v.1 < L.length then L.get ⟨v.1, h⟩ else 0
  let canonE (S : Fin (2 * r) → Finset ℕ) (t : Fin (2 * r)) : Finset (Fin m) :=
    (canonU S).filter fun v ↦ canonX S v ∈ S t
  have hcanon_len : ∀ S ∈ goodS, (Finset.univ.biUnion S).card ≤ m := by
    intro S hS
    have hmem := (Finset.mem_filter.mp hS).1
    rw [Fintype.mem_piFinset] at hmem
    calc (Finset.univ.biUnion S).card
        ≤ ∑ t : Fin (2 * r), (S t).card := Finset.card_biUnion_le
      _ = ∑ _t : Fin (2 * r), k := Finset.sum_congr rfl fun t _ ↦
          (Finset.mem_powersetCard.mp (hmem t)).2
      _ = m := by simp [m]
  have hcanonX_lt : ∀ (S : Fin (2 * r) → Finset ℕ) (v : Fin m)
      (h : v.1 < ((Finset.univ.biUnion S).sort (· ≤ ·)).length),
      canonX S v = ((Finset.univ.biUnion S).sort (· ≤ ·)).get ⟨v.1, h⟩ := by
    intro S v h
    change (if h' : v.1 < ((Finset.univ.biUnion S).sort (· ≤ ·)).length then
      ((Finset.univ.biUnion S).sort (· ≤ ·)).get ⟨v.1, h'⟩ else 0) = _
    split_ifs
    rfl
  have hcanon_img : ∀ S ∈ goodS, ∀ t : Fin (2 * r), (canonE S t).image (canonX S) = S t := by
    intro S hS t
    have hle := hcanon_len S hS
    set B := Finset.univ.biUnion S
    set L := B.sort (· ≤ ·)
    have hLlen : L.length = B.card := Finset.length_sort _
    ext p
    simp only [Finset.mem_image, canonE, canonU, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩
      exact hv
    · intro hp
      have hpB : p ∈ B := Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hp⟩
      have hpL : p ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hpB
      obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hpL
      have hidx_lt : idx.1 < m := lt_of_lt_of_le (hLlen ▸ idx.2) hle
      have hval : canonX S ⟨idx.1, hidx_lt⟩ = p := by
        rw [hcanonX_lt S ⟨idx.1, hidx_lt⟩ idx.2]
        exact hget
      exact ⟨⟨idx.1, hidx_lt⟩, ⟨hLlen ▸ idx.2, hval.symm ▸ hp⟩, hval⟩
  have hcanon_inj : ∀ S ∈ goodS, Set.InjOn (canonX S) (canonU S : Set (Fin m)) := by
    intro S _ v₁ hv₁ v₂ hv₂ hEq
    set B := Finset.univ.biUnion S
    set L := B.sort (· ≤ ·)
    have hLlen : L.length = B.card := Finset.length_sort _
    have h1 : v₁.1 < L.length := by
      rw [hLlen]; exact (Finset.mem_filter.mp hv₁).2
    have h2 : v₂.1 < L.length := by
      rw [hLlen]; exact (Finset.mem_filter.mp hv₂).2
    rw [hcanonX_lt S v₁ h1, hcanonX_lt S v₂ h2] at hEq
    have hnd : L.Nodup := Finset.sort_nodup _ _
    have hfin : (⟨v₁.1, h1⟩ : Fin L.length) = ⟨v₂.1, h2⟩ :=
      (List.Nodup.get_inj_iff hnd).mp hEq
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hcanon_pat : ∀ S ∈ goodS, (canonU S, canonE S) ∈ patterns := by
    intro S hS
    have hpair := (Finset.mem_filter.mp hS).2
    have hmem := (Finset.mem_filter.mp hS).1
    rw [Fintype.mem_piFinset] at hmem
    simp only [patterns, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t ↦ Finset.filter_subset _ _, fun t ↦ ?_, fun v hv ↦ ?_⟩
    · have hcard : ((canonE S t).image (canonX S)).card = (canonE S t).card :=
        Finset.card_image_of_injOn
          ((hcanon_inj S hS).mono (by exact_mod_cast Finset.filter_subset _ _))
      rw [← hcard, hcanon_img S hS t]
      exact (Finset.mem_powersetCard.mp (hmem t)).2
    · set B := Finset.univ.biUnion S
      set L := B.sort (· ≤ ·)
      have hLlen : L.length = B.card := Finset.length_sort _
      have hv_lt : v.1 < L.length := hLlen ▸ (Finset.mem_filter.mp hv).2
      have hpB : canonX S v ∈ B := by
        have hmemL : canonX S v ∈ L := by
          rw [hcanonX_lt S v hv_lt]
          exact List.get_mem L ⟨v.1, hv_lt⟩
        exact (Finset.mem_sort (· ≤ ·)).mp hmemL
      have hfilt : Finset.univ.filter (fun t : Fin (2 * r) ↦ v ∈ canonE S t) =
          Finset.univ.filter (fun t : Fin (2 * r) ↦ canonX S v ∈ S t) := by
        ext t
        simp [canonE, hv]
      rw [hfilt]
      exact hpair (canonX S v) hpB
  have hcanon_box : ∀ S ∈ goodS, canonX S ∈ boxOn P (canonU S) := by
    intro S hS
    have hmem := (Finset.mem_filter.mp hS).1
    rw [Fintype.mem_piFinset] at hmem
    set B := Finset.univ.biUnion S
    set L := B.sort (· ≤ ·)
    have hLlen : L.length = B.card := Finset.length_sort _
    rw [mem_boxOn]
    intro v
    constructor
    · intro hv
      have hv_lt : v.1 < L.length := hLlen ▸ (Finset.mem_filter.mp hv).2
      have hpB : canonX S v ∈ B := by
        have hmemL : canonX S v ∈ L := by
          rw [hcanonX_lt S v hv_lt]
          exact List.get_mem L ⟨v.1, hv_lt⟩
        exact (Finset.mem_sort (· ≤ ·)).mp hmemL
      obtain ⟨t, _, hpt⟩ := Finset.mem_biUnion.mp hpB
      exact (Finset.mem_powersetCard.mp (hmem t)).1 hpt
    · intro hv
      have hnot : ¬ v.1 < L.length := by
        rw [hLlen]
        intro h
        exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      change (if h' : v.1 < L.length then L.get ⟨v.1, h'⟩ else 0) = 0
      simp [hnot]
  -- Group `S ∈ goodS` by its canonical pattern `(U, E) ∈ patterns`
  have hgroup :
      ∑ S ∈ goodS, ∏ t : Fin (2 * r), w (S t) ≤
        ∑ pat ∈ patterns,
          ∑ x ∈ boxOn P pat.1,
            ∏ t : Fin (2 * r),
              (if (pat.2 t).image x ∈ P.powersetCard k then w ((pat.2 t).image x) else 0) := by
    have hfiber :
        ∑ S ∈ goodS, ∏ t : Fin (2 * r), w (S t) =
          ∑ pat ∈ patterns, ∑ S ∈ goodS.filter (fun S ↦ (canonU S, canonE S) = pat),
            ∏ t : Fin (2 * r), w (S t) := by
      rw [← Finset.sum_fiberwise_of_maps_to hcanon_pat]
    rw [hfiber]
    refine Finset.sum_le_sum fun pat _ ↦ ?_
    let f_pat (x : Fin m → ℕ) : ℝ :=
      ∏ t : Fin (2 * r),
        (if (pat.2 t).image x ∈ P.powersetCard k then w ((pat.2 t).image x) else 0)
    have hnonneg : ∀ x, 0 ≤ f_pat x := fun x ↦
      Finset.prod_nonneg fun t _ ↦ by split_ifs <;> [exact hw _; exact le_rfl]
    have hinj : Set.InjOn canonX
        ((goodS.filter fun S ↦ (canonU S, canonE S) = pat) : Set _) := by
      intro S₁ hS₁ S₂ hS₂ hEq
      have h1 := Finset.mem_filter.mp hS₁
      have h2 := Finset.mem_filter.mp hS₂
      have hE : canonE S₁ = canonE S₂ := by
        have := h1.2.trans h2.2.symm
        exact congrArg Prod.snd this
      funext t
      rw [← hcanon_img S₁ h1.1 t, ← hcanon_img S₂ h2.1 t, hE, hEq]
    calc ∑ S ∈ goodS.filter (fun S ↦ (canonU S, canonE S) = pat),
            ∏ t : Fin (2 * r), w (S t)
        = ∑ S ∈ goodS.filter (fun S ↦ (canonU S, canonE S) = pat), f_pat (canonX S) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hSf := Finset.mem_filter.mp hS
          have hpatE : pat.2 = canonE S := (congrArg Prod.snd hSf.2).symm
          have hmem := (Finset.mem_filter.mp hSf.1).1
          rw [Fintype.mem_piFinset] at hmem
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [hpatE, hcanon_img S hSf.1 t]
          simp [hmem t]
      _ = ∑ x ∈ (goodS.filter (fun S ↦ (canonU S, canonE S) = pat)).image canonX, f_pat x := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ x ∈ boxOn P pat.1, f_pat x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun x _ _ ↦ hnonneg x)
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
          have hSf := Finset.mem_filter.mp hS
          have hpatU : pat.1 = canonU S := (congrArg Prod.fst hSf.2).symm
          rw [hpatU]
          exact hcanon_box S hSf.1
  -- Bound each pattern via `hypergraph_holder_le` and fiber cardinality `≤ k!`
  have hpat_bound : ∀ pat ∈ patterns,
      ∑ x ∈ boxOn P pat.1,
        ∏ t : Fin (2 * r),
          (if (pat.2 t).image x ∈ P.powersetCard k then w ((pat.2 t).image x) else 0) ≤
      (k.factorial : ℝ) ^ r * (∑ A ∈ P.powersetCard k, w A ^ 2) ^ r := by
    intro pat hpat
    have hpf := (Finset.mem_filter.mp hpat).2
    let a : Fin (2 * r) → (Fin m → ℕ) → ℝ := fun t x ↦
      if (pat.2 t).image x ∈ P.powersetCard k then w ((pat.2 t).image x) else 0
    have hhh := hypergraph_holder_le P pat.1 pat.2 hpf.1 hpf.2.2 a
      (fun t x ↦ by dsimp only [a]; split_ifs <;> [exact hw _; exact le_rfl])
      (fun t x y hxy ↦ by
        dsimp only [a]
        have himg : (pat.2 t).image x = (pat.2 t).image y := Finset.image_congr hxy
        rw [himg])
    refine hhh.trans ?_
    have hsingle : ∀ t : Fin (2 * r),
        ∑ y ∈ boxOn P (pat.2 t), a t y ^ 2 ≤
          (k.factorial : ℝ) * ∑ A ∈ P.powersetCard k, w A ^ 2 := by
      intro t
      have hfiber :
          ∑ y ∈ boxOn P (pat.2 t), a t y ^ 2 =
            ∑ A ∈ P.powersetCard k,
              ∑ y ∈ (boxOn P (pat.2 t)).filter (fun y ↦ (pat.2 t).image y = A), w A ^ 2 := by
        have hsplit :
            ∑ y ∈ boxOn P (pat.2 t), a t y ^ 2 =
              ∑ y ∈ (boxOn P (pat.2 t)).filter
                  (fun y ↦ (pat.2 t).image y ∈ P.powersetCard k), a t y ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          dsimp only [a]
          split_ifs <;> simp
        rw [hsplit]
        have hsub : (boxOn P (pat.2 t)).filter
            (fun y ↦ (pat.2 t).image y ∈ P.powersetCard k) ⊆
            (P.powersetCard k).biUnion fun A ↦
              (boxOn P (pat.2 t)).filter fun y ↦ (pat.2 t).image y = A := by
          intro y hy
          have hmem := Finset.mem_filter.mp hy
          exact Finset.mem_biUnion.mpr ⟨(pat.2 t).image y, hmem.2,
            Finset.mem_filter.mpr ⟨hmem.1, rfl⟩⟩
        calc ∑ y ∈ (boxOn P (pat.2 t)).filter
                (fun y ↦ (pat.2 t).image y ∈ P.powersetCard k), a t y ^ 2
            = ∑ y ∈ (P.powersetCard k).biUnion (fun A ↦
                (boxOn P (pat.2 t)).filter fun y ↦ (pat.2 t).image y = A), a t y ^ 2 := by
              refine Finset.sum_subset hsub fun y hy hny ↦ ?_
              obtain ⟨A, hA, hyA⟩ := Finset.mem_biUnion.mp hy
              have hyf := Finset.mem_filter.mp hyA
              exact absurd (Finset.mem_filter.mpr ⟨hyf.1, hyf.2 ▸ hA⟩) hny
          _ = ∑ A ∈ P.powersetCard k,
                ∑ y ∈ (boxOn P (pat.2 t)).filter (fun y ↦ (pat.2 t).image y = A),
                  a t y ^ 2 := by
              rw [Finset.sum_biUnion]
              intro A₁ _ A₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro y hy₁ hy₂
              exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
          _ = ∑ A ∈ P.powersetCard k,
                ∑ y ∈ (boxOn P (pat.2 t)).filter (fun y ↦ (pat.2 t).image y = A),
                  w A ^ 2 := by
              refine Finset.sum_congr rfl fun A hA ↦
                Finset.sum_congr rfl fun y hy ↦ ?_
              have hyEq := (Finset.mem_filter.mp hy).2
              dsimp only [a]
              rw [hyEq]
              simp [hA]
      rw [hfiber, Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hcardA : A.card = k := (Finset.mem_powersetCard.mp hA).2
      have hcardE : (pat.2 t).card = k := hpf.2.1 t
      let defaultEquiv : pat.2 t ≃ A := Fintype.equivOfCardEq (by simp [hcardE, hcardA])
      have hfib_card : ((boxOn P (pat.2 t)).filter (fun y ↦ (pat.2 t).image y = A)).card ≤
          Fintype.card (pat.2 t ≃ A) := by
        let toEquiv (y : Fin m → ℕ)
            (hy : y ∈ (boxOn P (pat.2 t)).filter (fun y ↦ (pat.2 t).image y = A)) :
            pat.2 t ≃ A := by
          have himg : (pat.2 t).image y = A := (Finset.mem_filter.mp hy).2
          have hmaps : ∀ v : pat.2 t, y v.1 ∈ A := fun v ↦
            himg ▸ Finset.mem_image_of_mem y v.2
          have hsurj : Function.Surjective (fun v : pat.2 t ↦ (⟨y v.1, hmaps v⟩ : A)) := by
            intro ⟨a, ha⟩
            rw [← himg] at ha
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
            exact ⟨⟨v, hv⟩, rfl⟩
          have hbij : Function.Bijective (fun v : pat.2 t ↦ (⟨y v.1, hmaps v⟩ : A)) :=
            (Fintype.bijective_iff_surjective_and_card _).mpr
              ⟨hsurj, by simp [hcardE, hcardA]⟩
          exact Equiv.ofBijective _ hbij
        refine Finset.card_le_card_of_injOn
          (fun y ↦ if h : y ∈ (boxOn P (pat.2 t)).filter (fun y ↦ (pat.2 t).image y = A)
            then toEquiv y h else defaultEquiv)
          (fun _ _ ↦ Finset.mem_univ _) ?_
        intro y₁ hy₁ y₂ hy₂ hEq
        simp only [Finset.mem_coe] at hy₁ hy₂
        simp only [hy₁, hy₂, ↓reduceDIte] at hEq
        funext v
        by_cases hv : v ∈ pat.2 t
        · have hvEq := congrArg (fun e : pat.2 t ≃ A ↦ (e ⟨v, hv⟩).1) hEq
          simpa [toEquiv] using hvEq
        · have h1 := (mem_boxOn.mp (Finset.mem_filter.mp hy₁).1 v).2 hv
          have h2 := (mem_boxOn.mp (Finset.mem_filter.mp hy₂).1 v).2 hv
          exact h1.trans h2.symm
      have hcard_equiv : Fintype.card (pat.2 t ≃ A) = k.factorial := by
        rw [Fintype.card_equiv defaultEquiv, Fintype.card_coe, hcardE]
      exact_mod_cast hcard_equiv ▸ hfib_card
    calc ∏ t : Fin (2 * r), Real.sqrt (∑ y ∈ boxOn P (pat.2 t), a t y ^ 2)
        ≤ ∏ _t : Fin (2 * r),
            Real.sqrt ((k.factorial : ℝ) * ∑ A ∈ P.powersetCard k, w A ^ 2) := by
          gcongr with t _
          exact hsingle t
      _ = (Real.sqrt ((k.factorial : ℝ) * ∑ A ∈ P.powersetCard k, w A ^ 2)) ^ (2 * r) := by
          simp [Finset.prod_const]
      _ = ((k.factorial : ℝ) * ∑ A ∈ P.powersetCard k, w A ^ 2) ^ r := by
          rw [pow_mul, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      _ = (k.factorial : ℝ) ^ r * (∑ A ∈ P.powersetCard k, w A ^ 2) ^ r := mul_pow _ _ _
  calc ∑ S ∈ goodS, ∏ t : Fin (2 * r), w (S t)
      ≤ ∑ pat ∈ patterns,
          ∑ x ∈ boxOn P pat.1,
            ∏ t : Fin (2 * r),
              (if (pat.2 t).image x ∈ P.powersetCard k then w ((pat.2 t).image x) else 0) :=
        hgroup
    _ ≤ ∑ _pat ∈ patterns,
          (k.factorial : ℝ) ^ r * (∑ A ∈ P.powersetCard k, w A ^ 2) ^ r :=
        Finset.sum_le_sum hpat_bound
    _ = ((patterns.card : ℝ) * (k.factorial : ℝ) ^ r) *
          (∑ A ∈ P.powersetCard k, w A ^ 2) ^ r := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-! ### 2. Uniform Finite Averages -/

/-- Uniform average of a real-valued function over a nonempty finite type. -/
noncomputable def finAvg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x

lemma finAvg_def {α : Type*} [Fintype α] (f : α → ℝ) :
    finAvg f = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x := rfl

lemma finAvg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ finAvg f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ ↦ hf x)

lemma finAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    finAvg (fun _ : α ↦ c) = c := by
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [finAvg, Finset.sum_const, nsmul_eq_mul, hpos]

lemma finAvg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    finAvg (fun x ↦ f x + g x) = finAvg f + finAvg g := by
  simp [finAvg, Finset.sum_add_distrib, mul_add]

lemma finAvg_mul_const {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    finAvg (fun x ↦ c * f x) = c * finAvg f := by
  simp only [finAvg, ← Finset.mul_sum]
  ring

lemma finAvg_sum {α β : Type*} [Fintype α] (s : Finset β) (f : β → α → ℝ) :
    finAvg (fun x ↦ ∑ b ∈ s, f b x) = ∑ b ∈ s, finAvg (f b) := by
  simp [finAvg, Finset.sum_comm (s := Finset.univ) (t := s), Finset.mul_sum]

lemma finAvg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    finAvg f ≤ finAvg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ h x)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma finAvg_pow_le {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (r : ℕ) :
    finAvg f ^ r ≤ finAvg (fun x ↦ f x ^ r) := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hconv := (convexOn_pow r).map_sum_le
    (t := Finset.univ) (w := fun _ : α ↦ (Fintype.card α : ℝ)⁻¹) (p := f)
    (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hpos.ne'])
    (fun x _ ↦ Set.mem_Ici.mpr (hf x))
  simpa [finAvg, smul_eq_mul, ← Finset.mul_sum] using hconv


/-! ### 3. Hilbert-Valued Even-Exponent Khintchine and Marcinkiewicz–Zygmund Inequalities -/

/-- Rademacher sign `{false ↦ -1, true ↦ 1}` in `ℂ`. -/
def radSign (b : Bool) : ℂ := if b then 1 else -1

lemma radSign_sq (b : Bool) : radSign b * radSign b = 1 := by
  cases b <;> simp [radSign]

lemma radSign_conj (b : Bool) : starRingEnd ℂ (radSign b) = radSign b := by
  cases b <;> simp [radSign]

lemma sum_radSign_eq_zero : ∑ b : Bool, radSign b = 0 := by
  simp [radSign]

/-- Real Rademacher sign `{false ↦ -1, true ↦ 1}` in `ℝ`. -/
def radSignR (b : Bool) : ℝ := if b then 1 else -1

lemma radSign_eq_ofReal (b : Bool) : radSign b = (radSignR b : ℂ) := by
  cases b <;> simp [radSign, radSignR]

lemma finAvg_rad_prod_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : Fin m → ι)
    (hodd : ∃ i₀ : ι, Odd (Finset.univ.filter (fun t : Fin m ↦ f t = i₀)).card) :
    finAvg (fun ε : ι → Bool ↦ ∏ t : Fin m, radSignR (ε (f t))) = 0 := by
  obtain ⟨i₀, hodd₀⟩ := hodd
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun ε ↦ Function.update ε i₀ (!ε i₀)
      invFun := fun ε ↦ Function.update ε i₀ (!ε i₀)
      left_inv := fun ε ↦ by
        funext i
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun ε ↦ by
        funext i
        by_cases h : i = i₀
        · subst h; simp
        · simp [h] }
  have hflip : ∀ ε : ι → Bool,
      ∏ t : Fin m, radSignR (flip ε (f t)) = -(∏ t : Fin m, radSignR (ε (f t))) := by
    intro ε
    have hpt : ∀ t : Fin m,
        radSignR (flip ε (f t)) =
          (if f t = i₀ then -1 else 1) * radSignR (ε (f t)) := by
      intro t
      by_cases h : f t = i₀
      · simp only [h, ↓reduceIte, flip, Equiv.coe_fn_mk, Function.update_self]
        cases ε i₀ <;> simp [radSignR]
      · simp only [h, ↓reduceIte, one_mul, flip, Equiv.coe_fn_mk, Function.update_of_ne h]
    simp_rw [hpt, Finset.prod_mul_distrib]
    have hneg : ∏ t : Fin m, (if f t = i₀ then (-1 : ℝ) else 1) = -1 := by
      rw [← Finset.prod_filter, Finset.prod_const]
      exact hodd₀.neg_one_pow
    rw [hneg, neg_one_mul]
  have hsum : ∑ ε : ι → Bool, ∏ t : Fin m, radSignR (ε (f t)) =
      -(∑ ε : ι → Bool, ∏ t : Fin m, radSignR (ε (f t))) := by
    conv_lhs => rw [← flip.sum_comp]
    simp_rw [hflip, Finset.sum_neg_distrib]
  have h0 : ∑ ε : ι → Bool, ∏ t : Fin m, radSignR (ε (f t)) = 0 := by linarith
  simp [finAvg, h0]

/-- **Lower Khintchine inequality** at even exponent `2r` in any finite-dimensional complex
Euclidean space (constant `1`, proved via convexity of `t ↦ t^r` on `[0, ∞)`). -/
public theorem hilbert_khintchine_lower_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (v : ι → Fin M → ℂ) (r : ℕ) :
    (∑ i : ι, ∑ k : Fin M, ‖v i k‖ ^ 2) ^ r ≤
      finAvg (fun ε : ι → Bool ↦
        (∑ k : Fin M, ‖∑ i : ι, radSign (ε i) * v i k‖ ^ 2) ^ r) := by
  have hnorm_nn : ∀ ε : ι → Bool,
      0 ≤ ∑ k : Fin M, ‖∑ i : ι, radSign (ε i) * v i k‖ ^ 2 := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmean :
      finAvg (fun ε : ι → Bool ↦ ∑ k : Fin M, ‖∑ i : ι, radSign (ε i) * v i k‖ ^ 2) =
        ∑ i : ι, ∑ k : Fin M, ‖v i k‖ ^ 2 := by
    have hexpand : ∀ (ε : ι → Bool) (k : Fin M),
        ‖∑ i : ι, radSign (ε i) * v i k‖ ^ 2 =
          ∑ i : ι, ∑ j : ι,
            radSignR (ε i) * radSignR (ε j) * (v i k * starRingEnd ℂ (v j k)).re := by
      intro ε k
      have hsq : ((‖∑ i : ι, radSign (ε i) * v i k‖ ^ 2 : ℝ) : ℂ) =
          (∑ i : ι, radSign (ε i) * v i k) * starRingEnd ℂ (∑ j : ι, radSign (ε j) * v j k) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re hsq
      rw [Complex.ofReal_re] at hre
      rw [hre, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_mul, radSign_conj]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [radSign_eq_ofReal, radSign_eq_ofReal]
      have hmul : (radSignR (ε i) : ℂ) * v i k * ((radSignR (ε j) : ℂ) * starRingEnd ℂ (v j k)) =
          ((radSignR (ε i) * radSignR (ε j) : ℝ) : ℂ) * (v i k * starRingEnd ℂ (v j k)) := by
        push_cast; ring
      rw [hmul, Complex.re_ofReal_mul]
    simp_rw [hexpand]
    rw [finAvg_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [finAvg_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finAvg_sum]
    have hoff : ∀ j : ι,
        finAvg (fun ε : ι → Bool ↦
          radSignR (ε i) * radSignR (ε j) * (v i k * starRingEnd ℂ (v j k)).re) =
        if j = i then ‖v i k‖ ^ 2 else 0 := by
      intro j
      have hpull :
          finAvg (fun ε : ι → Bool ↦
            radSignR (ε i) * radSignR (ε j) * (v i k * starRingEnd ℂ (v j k)).re) =
          (v i k * starRingEnd ℂ (v j k)).re *
            finAvg (fun ε : ι → Bool ↦ radSignR (ε i) * radSignR (ε j)) := by
        rw [← finAvg_mul_const]
        congr 1; funext ε; ring
      rw [hpull]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        have h1 : ∀ ε : ι → Bool, radSignR (ε j) * radSignR (ε j) = 1 := fun ε ↦ by
          cases ε j <;> simp [radSignR]
        simp_rw [h1, finAvg_const, mul_one]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      · simp only [hji, ↓reduceIte]
        have havg0 : finAvg (fun ε : ι → Bool ↦ radSignR (ε i) * radSignR (ε j)) = 0 := by
          have h := finAvg_rad_prod_eq_zero (m := 2) (fun t : Fin 2 ↦ if t.1 = 0 then i else j)
            ⟨i, by
              have hfilt : Finset.univ.filter (fun t : Fin 2 ↦ (if t.1 = 0 then i else j) = i) =
                  {0} := by
                ext t
                fin_cases t <;> simp [hji]
              rw [hfilt, Finset.card_singleton]
              exact odd_one⟩
          simpa [Fin.prod_univ_two] using h
        rw [havg0, mul_zero]
    simp_rw [hoff]
    simp
  rw [← hmean]
  exact finAvg_pow_le hnorm_nn r

/-- **Upper Khintchine inequality** at even exponent `2r` in any finite-dimensional complex
Euclidean space, with explicit constant depending only on `r`. -/
public theorem exists_hilbert_khintchine_upper_even (r : ℕ) :
    ∃ C : ℝ≥0, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} (v : ι → Fin M → ℂ),
      finAvg (fun ε : ι → Bool ↦
        (∑ k : Fin M, ‖∑ i : ι, radSign (ε i) * v i k‖ ^ 2) ^ r) ≤
      (C : ℝ) * (∑ i : ι, ∑ k : Fin M, ‖v i k‖ ^ 2) ^ r := by
  classical
  obtain ⟨Cve, hCve⟩ := exists_vertex_elim_sum_le 1 r
  refine ⟨Cve, fun {ι} _ _ {M} v ↦ ?_⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P : Finset ℕ := (Finset.univ : Finset (Fin (Fintype.card ι))).image Fin.val
  let w : Finset ℕ → ℝ := fun S ↦
    if h : ∃ n : Fin (Fintype.card ι), S = {n.1} then
      Real.sqrt (∑ k : Fin M, ‖v (e.symm h.choose) k‖ ^ 2)
    else 0
  have hw_nn : ∀ S, 0 ≤ w S := fun S ↦ by dsimp only [w]; split_ifs <;> positivity
  have hw_single : ∀ i : ι,
      w {(e i).1} = Real.sqrt (∑ k : Fin M, ‖v i k‖ ^ 2) := by
    intro i
    have hex : ∃ n : Fin (Fintype.card ι), ({(e i).1} : Finset ℕ) = {n.1} := ⟨e i, rfl⟩
    simp only [w, hex, ↓reduceDIte]
    have hch : hex.choose = e i :=
      Fin.ext (Finset.singleton_injective hex.choose_spec).symm
    rw [hch, Equiv.symm_apply_apply]
  have hnorm_sq : ∀ ε : ι → Bool,
      ∑ k : Fin M, ‖∑ i : ι, radSign (ε i) * v i k‖ ^ 2 =
        ∑ p : ι × ι, radSignR (ε p.1) * radSignR (ε p.2) *
          (∑ k : Fin M, (v p.1 k * starRingEnd ℂ (v p.2 k)).re) := by
    intro ε
    have h1 : ∀ k : Fin M, ‖∑ i : ι, radSign (ε i) * v i k‖ ^ 2 =
        ∑ p : ι × ι, radSignR (ε p.1) * radSignR (ε p.2) *
          (v p.1 k * starRingEnd ℂ (v p.2 k)).re := fun k ↦ by
      rw [Fintype.sum_prod_type]
      have hsq : ((‖∑ i : ι, radSign (ε i) * v i k‖ ^ 2 : ℝ) : ℂ) =
          (∑ i : ι, radSign (ε i) * v i k) * starRingEnd ℂ (∑ j : ι, radSign (ε j) * v j k) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re hsq
      rw [Complex.ofReal_re] at hre
      rw [hre, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_mul, radSign_conj]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [radSign_eq_ofReal, radSign_eq_ofReal]
      have hmul : (radSignR (ε i) : ℂ) * v i k * ((radSignR (ε j) : ℂ) * starRingEnd ℂ (v j k)) =
          ((radSignR (ε i) * radSignR (ε j) : ℝ) : ℂ) * (v i k * starRingEnd ℂ (v j k)) := by
        push_cast; ring
      rw [hmul, Complex.re_ofReal_mul]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.mul_sum]
  let pairInner (i j : ι) : ℝ := ∑ k : Fin M, (v i k * starRingEnd ℂ (v j k)).re
  have hcs_pair : ∀ i j : ι, |pairInner i j| ≤
      Real.sqrt (∑ k : Fin M, ‖v i k‖ ^ 2) * Real.sqrt (∑ k : Fin M, ‖v j k‖ ^ 2) := by
    intro i j
    calc |pairInner i j|
        ≤ ∑ k : Fin M, |(v i k * starRingEnd ℂ (v j k)).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin M, ‖v i k‖ * ‖v j k‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          calc |(v i k * starRingEnd ℂ (v j k)).re|
              ≤ ‖v i k * starRingEnd ℂ (v j k)‖ := Complex.abs_re_le_norm _
            _ = ‖v i k‖ * ‖v j k‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ Real.sqrt (∑ k : Fin M, ‖v i k‖ ^ 2) * Real.sqrt (∑ k : Fin M, ‖v j k‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
  let split2r : (Fin (2 * r) → ι) ≃ (Fin r → ι × ι) :=
    { toFun := fun f j ↦ (f ⟨2 * j.1, by omega⟩, f ⟨2 * j.1 + 1, by omega⟩)
      invFun := fun g t ↦
        if t.1 % 2 = 0 then (g ⟨t.1 / 2, by omega⟩).1 else (g ⟨t.1 / 2, by omega⟩).2
      left_inv := fun f ↦ by
        funext ⟨t, ht⟩
        by_cases h : t % 2 = 0
        · simp only [h, ↓reduceIte]
          congr 1; apply Fin.ext; dsimp; omega
        · simp only [h, ↓reduceIte]
          congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun g ↦ by
        funext j
        ext
        · simp only [Nat.mul_mod_right, ↓reduceIte]
          congr 2; apply Fin.ext; dsimp; omega
        · have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
          simp only [hmod, ↓reduceIte]
          congr 2; apply Fin.ext; dsimp; omega }
  have hexp_pow : ∀ ε : ι → Bool,
      (∑ k : Fin M, ‖∑ i : ι, radSign (ε i) * v i k‖ ^ 2) ^ r =
        ∑ f : Fin (2 * r) → ι,
          (∏ t : Fin (2 * r), radSignR (ε (f t))) *
            ∏ j : Fin r, pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩) := by
    intro ε
    rw [hnorm_sq ε, Finset.sum_pow']
    simp only [Fintype.piFinset_univ]
    rw [← split2r.sum_comp]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    dsimp only [split2r, Equiv.coe_fn_mk]
    rw [Finset.prod_mul_distrib]
    congr 1
    let e2 : Fin r × Fin 2 ≃ Fin (2 * r) :=
      { toFun := fun ⟨j, b⟩ ↦ ⟨2 * j.1 + b.1, by omega⟩
        invFun := fun t ↦ (⟨t.1 / 2, by omega⟩, ⟨t.1 % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨j, b⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun t ↦ by apply Fin.ext; dsimp; omega }
    rw [← e2.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [e2, Fin.prod_univ_two]
  let evenF := (Finset.univ : Finset (Fin (2 * r) → ι)).filter fun f ↦
    ∀ i : ι, Even (Finset.univ.filter (fun t : Fin (2 * r) ↦ f t = i)).card
  have hsum_even :
      ∑ f : Fin (2 * r) → ι,
        finAvg (fun ε : ι → Bool ↦
          (∏ t : Fin (2 * r), radSignR (ε (f t))) *
            ∏ j : Fin r, pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)) ≤
      ∑ f ∈ evenF,
        ∏ t : Fin (2 * r), w {(e (f t)).1} := by
    have hkill : ∀ f : Fin (2 * r) → ι,
        finAvg (fun ε : ι → Bool ↦
          (∏ t : Fin (2 * r), radSignR (ε (f t))) *
            ∏ j : Fin r, pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)) ≤
        if f ∈ evenF then ∏ t : Fin (2 * r), w {(e (f t)).1} else 0 := by
      intro f
      have hpull :
          finAvg (fun ε : ι → Bool ↦
            (∏ t : Fin (2 * r), radSignR (ε (f t))) *
              ∏ j : Fin r, pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)) =
          (∏ j : Fin r, pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)) *
            finAvg (fun ε : ι → Bool ↦ ∏ t : Fin (2 * r), radSignR (ε (f t))) := by
        rw [← finAvg_mul_const]
        congr 1; funext ε; ring
      rw [hpull]
      by_cases hf : f ∈ evenF
      · simp only [hf, ↓reduceIte]
        have hrad_le : |finAvg (fun ε : ι → Bool ↦ ∏ t : Fin (2 * r), radSignR (ε (f t)))| ≤ 1 := by
          have habs : ∀ ε : ι → Bool, |∏ t : Fin (2 * r), radSignR (ε (f t))| ≤ 1 := fun ε ↦ by
            rw [Finset.abs_prod]
            calc ∏ t : Fin (2 * r), |radSignR (ε (f t))|
                = ∏ _t : Fin (2 * r), (1 : ℝ) :=
                  Finset.prod_congr rfl fun t _ ↦ by cases ε (f t) <;> simp [radSignR]
              _ = 1 := by simp
              _ ≤ 1 := le_rfl
          have h1 : finAvg (fun ε : ι → Bool ↦ ∏ t : Fin (2 * r), radSignR (ε (f t))) ≤ 1 :=
            (finAvg_mono fun ε ↦ (le_abs_self _).trans (habs ε)).trans_eq (finAvg_const 1)
          have h2 : -1 ≤ finAvg (fun ε : ι → Bool ↦ ∏ t : Fin (2 * r), radSignR (ε (f t))) := by
            have := finAvg_mono (f := fun _ : ι → Bool ↦ (-1 : ℝ))
              (fun ε ↦ neg_le_of_abs_le (habs ε))
            simpa [finAvg_const] using this
          exact abs_le.mpr ⟨h2, h1⟩
        have hprod_le :
            |∏ j : Fin r, pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)| ≤
              ∏ t : Fin (2 * r), w {(e (f t)).1} := by
          rw [Finset.abs_prod]
          calc ∏ j : Fin r, |pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)|
              ≤ ∏ j : Fin r, (w {(e (f ⟨2 * j.1, by omega⟩)).1} *
                  w {(e (f ⟨2 * j.1 + 1, by omega⟩)).1}) := by
                gcongr with j _
                rw [hw_single, hw_single]
                exact hcs_pair _ _
            _ = ∏ t : Fin (2 * r), w {(e (f t)).1} := by
                let e2 : Fin r × Fin 2 ≃ Fin (2 * r) :=
                  { toFun := fun ⟨j, b⟩ ↦ ⟨2 * j.1 + b.1, by omega⟩
                    invFun := fun t ↦ (⟨t.1 / 2, by omega⟩, ⟨t.1 % 2, Nat.mod_lt _ (by decide)⟩)
                    left_inv := fun ⟨j, b⟩ ↦ by ext <;> dsimp <;> omega
                    right_inv := fun t ↦ by apply Fin.ext; dsimp; omega }
                rw [← e2.prod_comp, Fintype.prod_prod_type]
                exact Finset.prod_congr rfl fun j _ ↦ by simp [e2, Fin.prod_univ_two]
        calc (∏ j : Fin r, pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)) *
                finAvg (fun ε : ι → Bool ↦ ∏ t : Fin (2 * r), radSignR (ε (f t)))
            ≤ |(∏ j : Fin r, pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)) *
                finAvg (fun ε : ι → Bool ↦ ∏ t : Fin (2 * r), radSignR (ε (f t)))| := le_abs_self _
          _ = |∏ j : Fin r, pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)| *
                |finAvg (fun ε : ι → Bool ↦ ∏ t : Fin (2 * r), radSignR (ε (f t)))| := abs_mul _ _
          _ ≤ (∏ t : Fin (2 * r), w {(e (f t)).1}) * 1 :=
                mul_le_mul hprod_le hrad_le (abs_nonneg _)
                  (Finset.prod_nonneg fun _ _ ↦ hw_nn _)
          _ = ∏ t : Fin (2 * r), w {(e (f t)).1} := mul_one _
      · simp only [hf, ↓reduceIte]
        simp only [evenF, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
          Nat.not_even_iff_odd] at hf
        rw [finAvg_rad_prod_eq_zero f hf, mul_zero]
    calc ∑ f : Fin (2 * r) → ι,
            finAvg (fun ε : ι → Bool ↦
              (∏ t : Fin (2 * r), radSignR (ε (f t))) *
                ∏ j : Fin r, pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩))
        ≤ ∑ f : Fin (2 * r) → ι, if f ∈ evenF then ∏ t : Fin (2 * r), w {(e (f t)).1} else 0 :=
          Finset.sum_le_sum fun f _ ↦ hkill f
      _ = ∑ f ∈ evenF, ∏ t : Fin (2 * r), w {(e (f t)).1} := by
          rw [← Finset.sum_filter]; congr 1; ext f; simp
  let goodS := (Fintype.piFinset fun _ : Fin (2 * r) ↦ P.powersetCard 1).filter
    (fun S ↦ isPairedTuple S)
  let toTuple (f : Fin (2 * r) → ι) : Fin (2 * r) → Finset ℕ := fun t ↦ {(e (f t)).1}
  have hmaps : evenF.image toTuple ⊆ goodS := by
    intro S hS
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hS
    have hfe := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t ↦
      Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr
        (Finset.mem_image_of_mem Fin.val (Finset.mem_univ _)), Finset.card_singleton _⟩, ?_⟩
    intro p hp
    obtain ⟨t₀, _, hpt₀⟩ := Finset.mem_biUnion.mp hp
    have hp_eq : p = (e (f t₀)).1 := Finset.mem_singleton.mp hpt₀
    have hfilt : Finset.univ.filter (fun t : Fin (2 * r) ↦ p ∈ toTuple f t) =
        Finset.univ.filter (fun t : Fin (2 * r) ↦ f t = f t₀) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, toTuple, Finset.mem_singleton,
        hp_eq]
      exact ⟨fun h ↦ e.injective (Fin.ext h.symm), fun h ↦ by rw [h]⟩
    rw [hfilt]
    have hpos : 0 < (Finset.univ.filter (fun t : Fin (2 * r) ↦ f t = f t₀)).card :=
      Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, rfl⟩⟩
    obtain ⟨c, hc⟩ := hfe (f t₀)
    omega
  have hinj : Set.InjOn toTuple (evenF : Set _) := fun f₁ _ f₂ _ hEq ↦ by
    funext t
    have ht := Finset.singleton_injective (congrFun hEq t)
    exact e.injective (Fin.ext ht)
  have hsum_w : ∑ A ∈ P.powersetCard 1, w A ^ 2 = ∑ i : ι, ∑ k : Fin M, ‖v i k‖ ^ 2 := by
    refine (Finset.sum_bij (fun i _ ↦ ({(e i).1} : Finset ℕ))
      (fun i _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr
        (Finset.mem_image_of_mem Fin.val (Finset.mem_univ _)), Finset.card_singleton _⟩)
      (fun i₁ _ i₂ _ h ↦ e.injective (Fin.ext (Finset.singleton_injective h)))
      (fun A hA ↦ by
        obtain ⟨hAP, hcard⟩ := Finset.mem_powersetCard.mp hA
        obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (hAP (Finset.mem_singleton_self p))
        exact ⟨e.symm n, Finset.mem_univ _, by simp⟩)
      (fun i _ ↦ by
        rw [hw_single, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])).symm
  calc finAvg (fun ε : ι → Bool ↦
          (∑ k : Fin M, ‖∑ i : ι, radSign (ε i) * v i k‖ ^ 2) ^ r)
      = ∑ f : Fin (2 * r) → ι,
          finAvg (fun ε : ι → Bool ↦
            (∏ t : Fin (2 * r), radSignR (ε (f t))) *
              ∏ j : Fin r, pairInner (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)) := by
        simp_rw [hexp_pow]; rw [finAvg_sum]
    _ ≤ ∑ f ∈ evenF, ∏ t : Fin (2 * r), w {(e (f t)).1} := hsum_even
    _ = ∑ S ∈ evenF.image toTuple, ∏ t : Fin (2 * r), w (S t) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ S ∈ goodS, ∏ t : Fin (2 * r), w (S t) :=
        Finset.sum_le_sum_of_subset_of_nonneg hmaps
          fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hw_nn _
    _ ≤ (Cve : ℝ) * (∑ A ∈ P.powersetCard 1, w A ^ 2) ^ r := hCve P w hw_nn
    _ = (Cve : ℝ) * (∑ i : ι, ∑ k : Fin M, ‖v i k‖ ^ 2) ^ r := by rw [hsum_w]

/-- **Hilbert-valued even-exponent Marcinkiewicz–Zygmund inequality** for linear operators
from `L^{2r}(μ; ℂ^{M₁})` to `L^{2r}(ν; ℂ^{M₂})` at even exponent `2r`. -/
public theorem exists_hilbert_mz_even_le (r : ℕ) :
    ∃ C : ℝ≥0, ∀ {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
      {μ : Measure α} {ν : Measure β} [Fintype ι] [DecidableEq ι] {M₁ M₂ : ℕ}
      (T : ι → β → Fin M₂ → ℂ) (Φ : ι → α → Fin M₁ → ℂ) (A : ℝ≥0),
      Integrable (fun y : β ↦ (∑ i : ι, ∑ k : Fin M₂, ‖T i y k‖ ^ 2) ^ r) ν →
      Integrable (fun x : α ↦ (∑ i : ι, ∑ k : Fin M₁, ‖Φ i x k‖ ^ 2) ^ r) μ →
      (∀ ε : ι → Bool,
        Integrable (fun y : β ↦
          (∑ k : Fin M₂, ‖∑ i : ι, radSign (ε i) * T i y k‖ ^ 2) ^ r) ν) →
      (∀ ε : ι → Bool,
        Integrable (fun x : α ↦
          (∑ k : Fin M₁, ‖∑ i : ι, radSign (ε i) * Φ i x k‖ ^ 2) ^ r) μ) →
      (∀ ε : ι → Bool,
        ∫ y : β, (∑ k : Fin M₂, ‖∑ i : ι, radSign (ε i) * T i y k‖ ^ 2) ^ r ∂ν ≤
          (A : ℝ) ^ (2 * r) *
            ∫ x : α, (∑ k : Fin M₁, ‖∑ i : ι, radSign (ε i) * Φ i x k‖ ^ 2) ^ r ∂μ) →
      ∫ y : β, (∑ i : ι, ∑ k : Fin M₂, ‖T i y k‖ ^ 2) ^ r ∂ν ≤
        (C : ℝ) * (A : ℝ) ^ (2 * r) *
          ∫ x : α, (∑ i : ι, ∑ k : Fin M₁, ‖Φ i x k‖ ^ 2) ^ r ∂μ := by
  obtain ⟨Ck, hCk⟩ := exists_hilbert_khintchine_upper_even r
  refine ⟨Ck, fun {α β ι} _ _ {μ ν} _ _ {M₁ M₂} T Φ A hTsq hΦsq hTint hΦint hbound ↦ ?_⟩
  have hlow_int :
      ∫ y : β, (∑ i : ι, ∑ k : Fin M₂, ‖T i y k‖ ^ 2) ^ r ∂ν ≤
        finAvg (fun ε : ι → Bool ↦
          ∫ y : β, (∑ k : Fin M₂, ‖∑ i : ι, radSign (ε i) * T i y k‖ ^ 2) ^ r ∂ν) := by
    have havg_eq :
        finAvg (fun ε : ι → Bool ↦
          ∫ y : β, (∑ k : Fin M₂, ‖∑ i : ι, radSign (ε i) * T i y k‖ ^ 2) ^ r ∂ν) =
        ∫ y : β, finAvg (fun ε : ι → Bool ↦
          (∑ k : Fin M₂, ‖∑ i : ι, radSign (ε i) * T i y k‖ ^ 2) ^ r) ∂ν := by
      simp only [finAvg]
      rw [← integral_finsetSum _ (fun ε _ ↦ hTint ε), ← integral_const_mul]
    rw [havg_eq]
    exact integral_mono hTsq
      (by simp only [finAvg]; exact (integrable_finsetSum _ fun ε _ ↦ hTint ε).const_mul _)
      fun y ↦ hilbert_khintchine_lower_even (fun i k ↦ T i y k) r
  have hmid :
      finAvg (fun ε : ι → Bool ↦
        ∫ y : β, (∑ k : Fin M₂, ‖∑ i : ι, radSign (ε i) * T i y k‖ ^ 2) ^ r ∂ν) ≤
      (A : ℝ) ^ (2 * r) * finAvg (fun ε : ι → Bool ↦
        ∫ x : α, (∑ k : Fin M₁, ‖∑ i : ι, radSign (ε i) * Φ i x k‖ ^ 2) ^ r ∂μ) := by
    rw [← finAvg_mul_const]
    exact finAvg_mono hbound
  have hup_int :
      finAvg (fun ε : ι → Bool ↦
        ∫ x : α, (∑ k : Fin M₁, ‖∑ i : ι, radSign (ε i) * Φ i x k‖ ^ 2) ^ r ∂μ) ≤
      (Ck : ℝ) * ∫ x : α, (∑ i : ι, ∑ k : Fin M₁, ‖Φ i x k‖ ^ 2) ^ r ∂μ := by
    have havg_eq :
        finAvg (fun ε : ι → Bool ↦
          ∫ x : α, (∑ k : Fin M₁, ‖∑ i : ι, radSign (ε i) * Φ i x k‖ ^ 2) ^ r ∂μ) =
        ∫ x : α, finAvg (fun ε : ι → Bool ↦
          (∑ k : Fin M₁, ‖∑ i : ι, radSign (ε i) * Φ i x k‖ ^ 2) ^ r) ∂μ := by
      simp only [finAvg]
      rw [← integral_finsetSum _ (fun ε _ ↦ hΦint ε), ← integral_const_mul]
    rw [havg_eq, ← integral_const_mul]
    exact integral_mono
      (by simp only [finAvg]; exact (integrable_finsetSum _ fun ε _ ↦ hΦint ε).const_mul _)
      (hΦsq.const_mul _)
      fun x ↦ hCk (fun i k ↦ Φ i x k)
  calc ∫ y : β, (∑ i : ι, ∑ k : Fin M₂, ‖T i y k‖ ^ 2) ^ r ∂ν
      ≤ (A : ℝ) ^ (2 * r) * finAvg (fun ε : ι → Bool ↦
          ∫ x : α, (∑ k : Fin M₁, ‖∑ i : ι, radSign (ε i) * Φ i x k‖ ^ 2) ^ r ∂μ) :=
        hlow_int.trans hmid
    _ ≤ (A : ℝ) ^ (2 * r) * ((Ck : ℝ) *
          ∫ x : α, (∑ i : ι, ∑ k : Fin M₁, ‖Φ i x k‖ ^ 2) ^ r ∂μ) :=
        mul_le_mul_of_nonneg_left hup_int (pow_nonneg (NNReal.coe_nonneg _) _)
    _ = (Ck : ℝ) * (A : ℝ) ^ (2 * r) *
          ∫ x : α, (∑ i : ι, ∑ k : Fin M₁, ‖Φ i x k‖ ^ 2) ^ r ∂μ := by ring

end MeasureTheory.IonescuWainger


