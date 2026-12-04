module

public import PaperLib.Probability.RandomAssignment.Wastlund.CavityConvergence
public import PaperLib.Probability.RandomAssignment.Wastlund.WeibullSplit

import Mathlib.Analysis.Convex.Birkhoff

/-!
# Birkhoff Polytope Patching, Greedy Picking, and Submatrix Extraction

This module provides the deterministic and row-peeling building blocks used to patch a
$\lambda$-relaxed optimal partial matching into a full perfect matching with small edges:

- `ProbabilityTheory.ae_nonneg_weibullMatrixMeasure`: entries of `weibullMatrixMeasure d n` are
  almost surely nonnegative.
- `ProbabilityTheory.measurePreserving_submatrix_weibull`: injective row/column submatrix
  extraction preserves `weibullMatrixMeasure`.
- `ProbabilityTheory.exists_perm_of_partialMatching_and_gadgets`: deterministic Birkhoff polytope
  patching producing a perfect matching $\sigma$ with bounded max edge and total cost.
- `ProbabilityTheory.greedyPick` and `ProbabilityTheory.greedyPick_weight_bounds`: sequential
  greedy vertex picking inside a block and its row-peeling expectation and upper-tail bounds.
- `ProbabilityTheory.optMatching` and `ProbabilityTheory.optMatching_spec`: canonical optimal
  partial matching selector.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal

namespace ProbabilityTheory

public section

/-! ### 1. Almost-sure nonnegativity and submatrix extraction for `weibullMatrixMeasure` -/

/-- Almost every matrix under `weibullMatrixMeasure d n` has nonnegative entries. -/
lemma ae_nonneg_weibullMatrixMeasure {d : ℝ} (hd : 0 < d) (n : ℕ) :
    ∀ᵐ Z : Fin n → Fin n → ℝ ∂weibullMatrixMeasure d n, ∀ i j : Fin n, 0 ≤ Z i j := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos
  let _ : IsProbabilityMeasure (weibullRowMeasure d n) :=
    isProbabilityMeasure_weibullRowMeasure hd n
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  have hev :=
    (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.weibullMeasure d 1) j).comp
      (measurePreserving_eval (fun _ : Fin n ↦ weibullRowMeasure d n) i)
  exact hev.quasiMeasurePreserving.ae
    ((TauCeti.Probability.ae_pos_weibullMeasure d 1).mono fun _ h ↦ h.le)

/-- Pulling back a finite product of identical probability measures along an injective index map
is measure-preserving. -/
lemma measurePreserving_comp_injective_pi {α ι κ : Type*} [MeasurableSpace α]
    [Fintype ι] [Fintype κ]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : κ → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun x : ι → α ↦ x ∘ f)
      (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : κ ↦ μ) := by
  have hmeas : Measurable (fun x : ι → α ↦ x ∘ f) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (f k)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  classical
  let t : ι → Set α := fun i ↦ if h : ∃ k : κ, f k = i then s h.choose else Set.univ
  have ht_f : ∀ k : κ, t (f k) = s k := fun k ↦ by
    have hex : ∃ k' : κ, f k' = f k := ⟨k, rfl⟩
    simp only [t, dite_eq_left hex]
    congr 1
    exact hf hex.choose_spec
  have hpre : (fun x : ι → α ↦ x ∘ f) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro hx i
      by_cases hex : ∃ k : κ, f k = i
      · simp only [t, dite_eq_left hex]
        have h1 := hx hex.choose
        rwa [hex.choose_spec] at h1
      · simp [t, dite_eq_right hex]
    · intro hx k
      have hk := hx (f k)
      rwa [ht_f k] at hk
  rw [hpre, Measure.pi_pi]
  have hsplit : ∏ i : ι, μ (t i) = ∏ i ∈ Finset.univ.image f, μ (t i) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hnot : ¬ ∃ k : κ, f k = i := by
      rintro ⟨k, rfl⟩
      exact hi (Finset.mem_image_of_mem f (Finset.mem_univ k))
    simp [t, dite_eq_right hnot]
  rw [hsplit, Finset.prod_image fun k₁ _ k₂ _ h ↦ hf h]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [ht_f k]

/-- Extracting an `N × N` submatrix along injective row and column index maps preserves
`weibullMatrixMeasure`. -/
lemma measurePreserving_submatrix_weibull {d : ℝ} (hd : 0 < d) {n N : ℕ}
    {f g : Fin N → Fin n} (hf : Function.Injective f) (hg : Function.Injective g) :
    MeasurePreserving (fun (Z : Fin n → Fin n → ℝ) (u v : Fin N) ↦ Z (f u) (g v))
      (weibullMatrixMeasure d n) (weibullMatrixMeasure d N) := by
  let μ := TauCeti.Probability.weibullMeasure d 1
  let _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd
    one_pos
  let _ : IsProbabilityMeasure (weibullRowMeasure d n) :=
    isProbabilityMeasure_weibullRowMeasure hd n
  let _ : IsProbabilityMeasure (weibullRowMeasure d N) :=
    isProbabilityMeasure_weibullRowMeasure hd N
  have hflat_n := measurePreserving_uncurry_weibullMatrixMeasure hd n
  have hflat_N := measurePreserving_uncurry_weibullMatrixMeasure hd N
  let eN : (Fin N → Fin N → ℝ) ≃ᵐ (Fin N × Fin N → ℝ) :=
    { toFun := fun Z p ↦ Z p.1 p.2
      invFun := fun W u v ↦ W (u, v)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := hflat_N.measurable
      measurable_invFun := Measurable.of_eval fun u ↦ Measurable.of_eval fun v ↦
        measurable_pi_apply (u, v) }
  have hsymm_N : MeasurePreserving eN.symm
      (Measure.pi fun _ : Fin N × Fin N ↦ μ) (weibullMatrixMeasure d N) :=
    hflat_N.symm eN
  have hinj : Function.Injective (Prod.map f g) := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦
    Prod.ext (hf (Prod.mk.inj h).1) (hg (Prod.mk.inj h).2)
  have hproj := measurePreserving_comp_injective_pi μ hinj
  exact (hsymm_N.comp hproj).comp hflat_n

/-! ### 2. Deterministic Birkhoff polytope patching theorem -/

private lemma sum_mul_permMatrix_eq {n : ℕ} (Y : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, (σ.permMatrix ℝ i j) * Y i j) = matchingCost Y σ := by
  rw [matchingCost_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- From a doubly stochastic matrix `B` supported on edges of weight `≤ δ₀`, Birkhoff's theorem
extracts a permutation `σ` with every edge `≤ δ₀` and cost `≤ ∑ i, ∑ j, B i j * Y i j`. -/
lemma exists_perm_of_doublyStochastic {n : ℕ} {Y : Fin n → Fin n → ℝ} {δ₀ : ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ doublyStochastic ℝ (Fin n))
    (hsupp : ∀ i j, 0 < B i j → Y i j ≤ δ₀) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i, Y i (σ i) ≤ δ₀) ∧
      matchingCost Y σ ≤ ∑ i : Fin n, ∑ j : Fin n, B i j * Y i j := by
  obtain ⟨w, hw0, hw1, hwB⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hB
  set C : ℝ := ∑ i : Fin n, ∑ j : Fin n, B i j * Y i j
  have havg : ∑ σ : Equiv.Perm (Fin n), w σ * matchingCost Y σ = C := by
    calc ∑ σ : Equiv.Perm (Fin n), w σ * matchingCost Y σ
        = ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, ∑ j, (σ.permMatrix ℝ i j) * Y i j := by
          simp_rw [sum_mul_permMatrix_eq]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (∑ σ : Equiv.Perm (Fin n), w σ • σ.permMatrix ℝ) i j * Y i j := by
          simp_rw [Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = C := by rw [hwB]
  have hex : ∃ σ : Equiv.Perm (Fin n), 0 < w σ ∧ matchingCost Y σ ≤ C := by
    by_contra hnot
    push Not at hnot
    have hpos_ex : ∃ σ₀ : Equiv.Perm (Fin n), 0 < w σ₀ := by
      by_contra hall
      push Not at hall
      have hzero : ∑ σ : Equiv.Perm (Fin n), w σ = 0 :=
        Finset.sum_eq_zero fun σ _ ↦ le_antisymm (hall σ) (hw0 σ)
      linarith
    obtain ⟨σ₀, hσ₀⟩ := hpos_ex
    have hlt : ∑ σ : Equiv.Perm (Fin n), w σ * C <
        ∑ σ : Equiv.Perm (Fin n), w σ * matchingCost Y σ := by
      refine Finset.sum_lt_sum (fun σ _ ↦ ?_) ⟨σ₀, Finset.mem_univ _, ?_⟩
      · rcases eq_or_lt_of_le (hw0 σ) with h0 | hp
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hnot σ hp).le hp.le
      · exact mul_lt_mul_of_pos_left (hnot σ₀ hσ₀) hσ₀
    rw [← Finset.sum_mul, hw1, one_mul, havg] at hlt
    exact lt_irrefl C hlt
  obtain ⟨σ, hσ_pos, hσ_cost⟩ := hex
  refine ⟨σ, fun i ↦ hsupp i (σ i) ?_, hσ_cost⟩
  have hB_ge : w σ ≤ B i (σ i) := by
    rw [← hwB, Matrix.sum_apply]
    have hterm : w σ = (w σ • σ.permMatrix ℝ) i (σ i) := by
      simp [Matrix.smul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    rw [hterm]
    refine Finset.single_le_sum
      (f := fun σ' : Equiv.Perm (Fin n) ↦ (w σ' • σ'.permMatrix ℝ) i (σ i))
      (fun σ' _ ↦ ?_) (Finset.mem_univ σ)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine mul_nonneg (hw0 σ') ?_
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    split_ifs <;> norm_num
  exact hσ_pos.trans_le hB_ge

/-- Deterministic Birkhoff patching: given a partial matching `M` with `m ≥ 1` unmatched pairs,
multiplicity `k ≥ 1`, `N = k * m` disjoint injective gadget endpoints `fA, fB : Fin N → I_A`,
and a bijection `eW : Equiv.Perm (Fin N)`, there exists a perfect matching
`σ : Equiv.Perm (Fin n)` supported on the union of `M` and the three gadget edge families with
cost bounded by the `1 / k`-weighted Birkhoff combination. -/
theorem exists_perm_of_partialMatching_and_gadgets {n m k : ℕ} (_hm : 0 < m) (hk : 0 < k)
    {M : Finset (Fin n × Fin n)} (hM : IsPartialMatching Finset.univ Finset.univ M)
    {φ : Fin n → Fin n} (hφ_mem : ∀ i ∈ M.image Prod.fst, (i, φ i) ∈ M)
    {uA uB : Fin m → Fin n}
    (huA_inj : Function.Injective uA)
    (huA_img : Finset.univ.image uA = Finset.univ \ M.image Prod.fst)
    (huB_inj : Function.Injective uB)
    (huB_img : Finset.univ.image uB = Finset.univ \ M.image Prod.snd)
    {fA fB : Fin (k * m) → Fin n}
    (hfA_inj : Function.Injective fA) (hfA_sub : ∀ u, fA u ∈ M.image Prod.fst)
    (hfB_inj : Function.Injective fB) (hfB_sub : ∀ v, fB v ∈ M.image Prod.fst)
    (hdisj_f : ∀ u v, fA u ≠ fB v)
    (eW : Equiv.Perm (Fin (k * m)))
    {Y : Fin n → Fin n → ℝ} (hY_nonneg : ∀ i j, 0 ≤ Y i j) {δ₀ : ℝ}
    (hM_edge : ∀ e ∈ M, Y e.1 e.2 ≤ δ₀)
    (hgA_edge : ∀ u, Y (uA (finProdFinEquiv.symm u).2) (φ (fA u)) ≤ δ₀)
    (hW_edge : ∀ u, Y (fA u) (φ (fB (eW u))) ≤ δ₀)
    (hgB_edge : ∀ v, Y (fB v) (uB (finProdFinEquiv.symm v).2) ≤ δ₀) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i, Y i (σ i) ≤ δ₀) ∧
      matchingCost Y σ ≤
        (∑ e ∈ M, Y e.1 e.2) +
          (1 / (k : ℝ)) *
            ((∑ u : Fin (k * m), Y (uA (finProdFinEquiv.symm u).2) (φ (fA u))) +
             (∑ u : Fin (k * m), Y (fA u) (φ (fB (eW u)))) +
             (∑ v : Fin (k * m), Y (fB v) (uB (finProdFinEquiv.symm v).2))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1k_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk_ge1
    linarith
  set I_A : Finset (Fin n) := M.image Prod.fst
  set I_B : Finset (Fin n) := M.image Prod.snd
  set U_A : Finset (Fin n) := Finset.univ \ I_A
  set U_B : Finset (Fin n) := Finset.univ \ I_B
  set S_A : Finset (Fin n) := Finset.univ.image fA
  set S_B : Finset (Fin n) := Finset.univ.image fB
  let aOf : Fin (k * m) → Fin n := fun u ↦ uA (finProdFinEquiv.symm u).2
  let bOf : Fin (k * m) → Fin n := fun v ↦ uB (finProdFinEquiv.symm v).2
  have hφ_inj : Set.InjOn φ I_A := fun x hx y hy hxy ↦ by
    have h1 := hφ_mem x hx
    have h2 := hφ_mem y hy
    rw [hxy] at h1
    exact (Prod.mk.inj (hM.2.2 _ h1 _ h2 rfl)).1
  have hφ_img : I_A.image φ = I_B := by
    ext j
    simp only [Finset.mem_image, I_A, I_B, Prod.exists]
    constructor
    · rintro ⟨x, ⟨a, b, hab, rfl⟩, rfl⟩
      exact ⟨a, φ a, hφ_mem a (Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩), rfl⟩
    · rintro ⟨a, b, hab, rfl⟩
      have ha : a ∈ I_A := Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩
      have hφa := hφ_mem a ha
      have hbeq : φ a = b := (Prod.mk.inj (hM.2.1 _ hφa _ hab rfl)).2
      exact ⟨a, ⟨a, b, hab, rfl⟩, hbeq⟩
  have hM_eq : M = I_A.image (fun i ↦ (i, φ i)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hij
      have hi : i ∈ I_A := Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
      exact ⟨i, hi, rfl, (Prod.mk.inj (hM.2.1 _ (hφ_mem i hi) _ hij rfl)).2⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact hφ_mem x hx
  have hS_A_sub : S_A ⊆ I_A := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩; exact hfA_sub u
  have hS_B_sub : S_B ⊆ I_A := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩; exact hfB_sub v
  have hS_disj : Disjoint S_A S_B := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v, _, hv⟩
    exact hdisj_f u v hv.symm
  let B₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if i ∈ I_A \ (S_A ∪ S_B) ∧ j = φ i then 1 else 0
  let B₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if i ∈ S_A ∪ S_B ∧ j = φ i then 1 - 1 / (k : ℝ) else 0
  let B₃ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    (1 / (k : ℝ)) * ∑ u : Fin (k * m), if i = aOf u ∧ j = φ (fA u) then 1 else 0
  let B₄ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    (1 / (k : ℝ)) * ∑ u : Fin (k * m), if i = fA u ∧ j = φ (fB (eW u)) then 1 else 0
  let B₅ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    (1 / (k : ℝ)) * ∑ v : Fin (k * m), if i = fB v ∧ j = bOf v then 1 else 0
  let B : Matrix (Fin n) (Fin n) ℝ := B₁ + B₂ + B₃ + B₄ + B₅
  have hB1_nn : ∀ i j, 0 ≤ B₁ i j := fun i j ↦ by dsimp [B₁]; split_ifs <;> norm_num
  have hB2_nn : ∀ i j, 0 ≤ B₂ i j := fun i j ↦ by dsimp [B₂]; split_ifs <;> linarith
  have hB3_nn : ∀ i j, 0 ≤ B₃ i j := fun i j ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have hB4_nn : ∀ i j, 0 ≤ B₄ i j := fun i j ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have hB5_nn : ∀ i j, 0 ≤ B₅ i j := fun i j ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have hsum_aOf : ∀ i : Fin n,
      (∑ u : Fin (k * m), if i = aOf u then (1 : ℝ) else 0) =
        if i ∈ U_A then (k : ℝ) else 0 := fun i ↦ by
    have hcomp := Equiv.sum_comp finProdFinEquiv (fun u : Fin (k * m) ↦
      if i = aOf u then (1 : ℝ) else 0)
    rw [← hcomp, Fintype.sum_prod_type]
    have hinner : (∑ t : Fin m, if i = uA t then (1 : ℝ) else 0) =
        if i ∈ U_A then 1 else 0 := by
      by_cases hi : i ∈ U_A
      · rw [ite_eq_left hi]
        rw [← huA_img] at hi
        obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hi
        rw [Finset.sum_eq_single t₀]
        · simp
        · intro t _ hne; exact ite_eq_right fun h ↦ hne (huA_inj h.symm)
        · intro h; exact absurd (Finset.mem_univ t₀) h
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ hi ?_
        rw [h, ← huA_img]; exact Finset.mem_image_of_mem uA (Finset.mem_univ t)
    dsimp only [aOf]
    simp only [Equiv.symm_apply_apply]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> ring
  have hsum_bOf : ∀ j : Fin n,
      (∑ v : Fin (k * m), if j = bOf v then (1 : ℝ) else 0) =
        if j ∈ U_B then (k : ℝ) else 0 := fun j ↦ by
    have hcomp := Equiv.sum_comp finProdFinEquiv (fun v : Fin (k * m) ↦
      if j = bOf v then (1 : ℝ) else 0)
    rw [← hcomp, Fintype.sum_prod_type]
    have hinner : (∑ t : Fin m, if j = uB t then (1 : ℝ) else 0) =
        if j ∈ U_B then 1 else 0 := by
      by_cases hj : j ∈ U_B
      · rw [ite_eq_left hj]
        rw [← huB_img] at hj
        obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.sum_eq_single t₀]
        · simp
        · intro t _ hne; exact ite_eq_right fun h ↦ hne (huB_inj h.symm)
        · intro h; exact absurd (Finset.mem_univ t₀) h
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ hj ?_
        rw [h, ← huB_img]; exact Finset.mem_image_of_mem uB (Finset.mem_univ t)
    dsimp only [bOf]
    simp only [Equiv.symm_apply_apply]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> ring
  have hsum_inj : ∀ {α : Type} [Fintype α] {g : α → Fin n}, Function.Injective g →
      ∀ x : Fin n, (∑ a : α, if x = g a then (1 : ℝ) else 0) =
        if x ∈ Finset.univ.image g then 1 else 0 := fun {α} _ {g} hg x ↦ by
    by_cases hx : x ∈ Finset.univ.image g
    · rw [ite_eq_left hx]
      obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ hne; exact ite_eq_right fun h ↦ hne (hg h.symm)
      · intro h; exact absurd (Finset.mem_univ a₀) h
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun (h : x = g a) ↦
        hx (h ▸ Finset.mem_image_of_mem g (Finset.mem_univ a))
  have hB_mem : B ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by
      simp only [B, Matrix.add_apply]
      linarith [hB1_nn i j, hB2_nn i j, hB3_nn i j, hB4_nn i j, hB5_nn i j], ?_, ?_⟩
    · intro i
      simp only [B, Matrix.add_apply, Finset.sum_add_distrib]
      have hr1 : ∑ j : Fin n, B₁ i j = if i ∈ I_A \ (S_A ∪ S_B) then 1 else 0 := by
        simp only [B₁, Matrix.of_apply, ite_and]
        split_ifs with hi <;> simp
      have hr2 : ∑ j : Fin n, B₂ i j = if i ∈ S_A ∪ S_B then 1 - 1 / (k : ℝ) else 0 := by
        simp only [B₂, Matrix.of_apply, ite_and]
        split_ifs with hi <;> simp
      have hr3 : ∑ j : Fin n, B₃ i j = if i ∈ U_A then 1 else 0 := by
        simp only [B₃, Matrix.of_apply, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ u : Fin (k * m),
            (∑ j : Fin n, if i = aOf u ∧ j = φ (fA u) then (1 : ℝ) else 0) =
              if i = aOf u then 1 else 0 := fun u ↦ by
          simp only [ite_and]; split_ifs <;> simp
        simp_rw [hstep, hsum_aOf i]
        split_ifs <;> [field_simp [hk_pos.ne']; ring]
      have hr4 : ∑ j : Fin n, B₄ i j = if i ∈ S_A then 1 / (k : ℝ) else 0 := by
        simp only [B₄, Matrix.of_apply, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ u : Fin (k * m),
            (∑ j : Fin n, if i = fA u ∧ j = φ (fB (eW u)) then (1 : ℝ) else 0) =
              if i = fA u then 1 else 0 := fun u ↦ by
          simp only [ite_and]; split_ifs <;> simp
        simp_rw [hstep, hsum_inj hfA_inj i]
        split_ifs <;> ring
      have hr5 : ∑ j : Fin n, B₅ i j = if i ∈ S_B then 1 / (k : ℝ) else 0 := by
        simp only [B₅, Matrix.of_apply, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ v : Fin (k * m),
            (∑ j : Fin n, if i = fB v ∧ j = bOf v then (1 : ℝ) else 0) =
              if i = fB v then 1 else 0 := fun v ↦ by
          simp only [ite_and]; split_ifs <;> simp
        simp_rw [hstep, hsum_inj hfB_inj i]
        split_ifs <;> ring
      rw [hr1, hr2, hr3, hr4, hr5]
      by_cases hiA : i ∈ I_A
      · have hnotU : i ∉ U_A := fun h ↦ (Finset.mem_sdiff.mp h).2 hiA
        by_cases hSA : i ∈ S_A
        · have hnotSB : i ∉ S_B := Finset.disjoint_left.mp hS_disj hSA
          have hmemU : i ∈ S_A ∪ S_B := Finset.mem_union_left _ hSA
          have hnotD : i ∉ I_A \ (S_A ∪ S_B) := fun h ↦ (Finset.mem_sdiff.mp h).2 hmemU
          simp [hnotD, hmemU, hnotU, hSA, hnotSB]
        · by_cases hSB : i ∈ S_B
          · have hmemU : i ∈ S_A ∪ S_B := Finset.mem_union_right _ hSB
            have hnotD : i ∉ I_A \ (S_A ∪ S_B) := fun h ↦ (Finset.mem_sdiff.mp h).2 hmemU
            simp [hnotD, hmemU, hnotU, hSA, hSB]
          · have hnotU2 : i ∉ S_A ∪ S_B := by simp [hSA, hSB]
            have hmemD : i ∈ I_A \ (S_A ∪ S_B) := Finset.mem_sdiff.mpr ⟨hiA, hnotU2⟩
            simp [hmemD, hnotU2, hnotU, hSA, hSB]
      · have hU : i ∈ U_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiA⟩
        have hnotSA : i ∉ S_A := fun h ↦ hiA (hS_A_sub h)
        have hnotSB : i ∉ S_B := fun h ↦ hiA (hS_B_sub h)
        have hnotU2 : i ∉ S_A ∪ S_B := by simp [hnotSA, hnotSB]
        have hnotD : i ∉ I_A \ (S_A ∪ S_B) := fun h ↦ hiA (Finset.mem_sdiff.mp h).1
        simp [hnotD, hnotU2, hU, hnotSA, hnotSB]
    · intro j
      simp only [B, Matrix.add_apply, Finset.sum_add_distrib]
      have hφfA_inj : Function.Injective (fun u ↦ φ (fA u)) := fun u₁ u₂ h ↦
        hfA_inj (hφ_inj (hfA_sub u₁) (hfA_sub u₂) h)
      have hφfBeW_inj : Function.Injective (fun u ↦ φ (fB (eW u))) := fun u₁ u₂ h ↦
        eW.injective (hfB_inj (hφ_inj (hfB_sub (eW u₁)) (hfB_sub (eW u₂)) h))
      have hc3 : ∑ i : Fin n, B₃ i j = if j ∈ S_A.image φ then 1 / (k : ℝ) else 0 := by
        simp only [B₃, Matrix.of_apply, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ u : Fin (k * m),
            (∑ i : Fin n, if i = aOf u ∧ j = φ (fA u) then (1 : ℝ) else 0) =
              if j = φ (fA u) then 1 else 0 := fun u ↦ by
          have : ∀ i : Fin n, (if i = aOf u ∧ j = φ (fA u) then (1 : ℝ) else 0) =
              if i = aOf u then (if j = φ (fA u) then 1 else 0) else 0 := fun i ↦ by
            split_ifs <;> tauto
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hstep, hsum_inj hφfA_inj j]
        have himg : Finset.univ.image (fun u ↦ φ (fA u)) = S_A.image φ := by
          ext y; simp [S_A]
        rw [himg]; split_ifs <;> ring
      have hc4 : ∑ i : Fin n, B₄ i j = if j ∈ S_B.image φ then 1 / (k : ℝ) else 0 := by
        simp only [B₄, Matrix.of_apply, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ u : Fin (k * m),
            (∑ i : Fin n, if i = fA u ∧ j = φ (fB (eW u)) then (1 : ℝ) else 0) =
              if j = φ (fB (eW u)) then 1 else 0 := fun u ↦ by
          have : ∀ i : Fin n, (if i = fA u ∧ j = φ (fB (eW u)) then (1 : ℝ) else 0) =
              if i = fA u then (if j = φ (fB (eW u)) then 1 else 0) else 0 := fun i ↦ by
            split_ifs <;> tauto
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hstep, hsum_inj hφfBeW_inj j]
        have himg : Finset.univ.image (fun u ↦ φ (fB (eW u))) = S_B.image φ := by
          ext y; simp only [S_B, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, rfl⟩; exact ⟨fB (eW u), ⟨eW u, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨eW.symm v, by simp⟩
        rw [himg]; split_ifs <;> ring
      have hc5 : ∑ i : Fin n, B₅ i j = if j ∈ U_B then 1 else 0 := by
        simp only [B₅, Matrix.of_apply, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ v : Fin (k * m),
            (∑ i : Fin n, if i = fB v ∧ j = bOf v then (1 : ℝ) else 0) =
              if j = bOf v then 1 else 0 := fun v ↦ by
          have : ∀ i : Fin n, (if i = fB v ∧ j = bOf v then (1 : ℝ) else 0) =
              if i = fB v then (if j = bOf v then 1 else 0) else 0 := fun i ↦ by
            split_ifs <;> tauto
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hstep, hsum_bOf j]
        split_ifs <;> [field_simp [hk_pos.ne']; ring]
      have hsum_sub : ∀ (T : Finset (Fin n)) (c : ℝ), T ⊆ I_A →
          (∑ i : Fin n, if i ∈ T ∧ j = φ i then c else 0) =
            if j ∈ T.image φ then c else 0 := fun T c hT ↦ by
        by_cases hj : j ∈ T.image φ
        · rw [ite_eq_left hj]
          obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hj
          rw [Finset.sum_eq_single x₀]
          · simp [hx₀]
          · intro x _ hne
            exact ite_eq_right fun ⟨hxT, hφeq⟩ ↦
              hne (hφ_inj (hT hxT) (hT hx₀) hφeq.symm)
          · intro h; exact absurd (Finset.mem_univ x₀) h
        · rw [ite_eq_right hj]
          refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun ⟨hxT, hφeq⟩ ↦ hj ?_
          rw [hφeq]; exact Finset.mem_image_of_mem φ hxT
      have hc1 : ∑ i : Fin n, B₁ i j = if j ∈ (I_A \ (S_A ∪ S_B)).image φ then 1 else 0 :=
        hsum_sub _ 1 Finset.sdiff_subset
      have hc2 : ∑ i : Fin n, B₂ i j =
          if j ∈ (S_A ∪ S_B).image φ then 1 - 1 / (k : ℝ) else 0 :=
        hsum_sub _ (1 - 1 / (k : ℝ)) (Finset.union_subset hS_A_sub hS_B_sub)
      rw [hc1, hc2, hc3, hc4, hc5]
      by_cases hjB : j ∈ I_B
      · have hnotU : j ∉ U_B := fun h ↦ (Finset.mem_sdiff.mp h).2 hjB
        rw [← hφ_img] at hjB
        obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hjB
        have hmem_iff : ∀ T : Finset (Fin n), T ⊆ I_A → (φ x ∈ T.image φ ↔ x ∈ T) :=
          fun T hT ↦ ⟨fun h ↦ by
            obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp h
            rwa [hφ_inj (hT hyT) hxA hy] at hyT,
            fun h ↦ Finset.mem_image_of_mem φ h⟩
        simp only [hmem_iff _ Finset.sdiff_subset,
          hmem_iff _ (Finset.union_subset hS_A_sub hS_B_sub),
          hmem_iff _ hS_A_sub, hmem_iff _ hS_B_sub]
        by_cases hSA : x ∈ S_A
        · have hnotSB : x ∉ S_B := Finset.disjoint_left.mp hS_disj hSA
          have hmemU : x ∈ S_A ∪ S_B := Finset.mem_union_left _ hSA
          have hnotD : x ∉ I_A \ (S_A ∪ S_B) := fun h ↦ (Finset.mem_sdiff.mp h).2 hmemU
          simp [hnotD, hmemU, hnotU, hSA, hnotSB]
        · by_cases hSB : x ∈ S_B
          · have hmemU : x ∈ S_A ∪ S_B := Finset.mem_union_right _ hSB
            have hnotD : x ∉ I_A \ (S_A ∪ S_B) := fun h ↦ (Finset.mem_sdiff.mp h).2 hmemU
            simp [hnotD, hmemU, hnotU, hSA, hSB]
          · have hnotU2 : x ∉ S_A ∪ S_B := by simp [hSA, hSB]
            have hmemD : x ∈ I_A \ (S_A ∪ S_B) := Finset.mem_sdiff.mpr ⟨hxA, hnotU2⟩
            simp [hmemD, hnotU2, hnotU, hSA, hSB]
      · have hU : j ∈ U_B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjB⟩
        have hnot_img : ∀ T : Finset (Fin n), T ⊆ I_A → j ∉ T.image φ := fun T hT h ↦
          hjB (hφ_img ▸ Finset.image_subset_image hT h)
        simp [hnot_img _ Finset.sdiff_subset,
          hnot_img _ (Finset.union_subset hS_A_sub hS_B_sub),
          hnot_img _ hS_A_sub, hnot_img _ hS_B_sub, hU]
  have hsupp : ∀ i j, 0 < B i j → Y i j ≤ δ₀ := by
    intro i j hpos
    simp only [B, Matrix.add_apply] at hpos
    by_cases h1 : 0 < B₁ i j
    · dsimp [B₁] at h1
      split_ifs at h1 with h
      · exact hM_edge (i, φ i) (hφ_mem i (Finset.mem_sdiff.mp h.1).1) |> fun hle ↦ h.2 ▸ hle
      · linarith
    · by_cases h2 : 0 < B₂ i j
      · dsimp [B₂] at h2
        split_ifs at h2 with h
        · have hiA : i ∈ I_A := Finset.union_subset hS_A_sub hS_B_sub h.1
          exact hM_edge (i, φ i) (hφ_mem i hiA) |> fun hle ↦ h.2 ▸ hle
        · linarith
      · by_cases h3 : 0 < B₃ i j
        · dsimp [B₃] at h3
          have hsum_pos : 0 < ∑ u : Fin (k * m),
              if i = aOf u ∧ j = φ (fA u) then (1 : ℝ) else 0 := by
            by_contra hle; push Not at hle
            have : (1 / (k : ℝ)) * ∑ u : Fin (k * m),
                (if i = aOf u ∧ j = φ (fA u) then (1 : ℝ) else 0) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
            linarith
          have hex : ∃ u : Fin (k * m), i = aOf u ∧ j = φ (fA u) := by
            by_contra hnot; push Not at hnot
            have hz : ∑ u : Fin (k * m),
                (if i = aOf u ∧ j = φ (fA u) then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hnot u h1 h2
            linarith
          obtain ⟨u, rfl, rfl⟩ := hex
          exact hgA_edge u
        · by_cases h4 : 0 < B₄ i j
          · dsimp [B₄] at h4
            have hsum_pos : 0 < ∑ u : Fin (k * m),
                if i = fA u ∧ j = φ (fB (eW u)) then (1 : ℝ) else 0 := by
              by_contra hle; push Not at hle
              have : (1 / (k : ℝ)) * ∑ u : Fin (k * m),
                  (if i = fA u ∧ j = φ (fB (eW u)) then (1 : ℝ) else 0) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
              linarith
            have hex : ∃ u : Fin (k * m), i = fA u ∧ j = φ (fB (eW u)) := by
              by_contra hnot; push Not at hnot
              have hz : ∑ u : Fin (k * m),
                  (if i = fA u ∧ j = φ (fB (eW u)) then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hnot u h1 h2
              linarith
            obtain ⟨u, rfl, rfl⟩ := hex
            exact hW_edge u
          · have h5 : 0 < B₅ i j := by
              linarith [hB1_nn i j, hB2_nn i j, hB3_nn i j, hB4_nn i j]
            dsimp [B₅] at h5
            have hsum_pos : 0 < ∑ v : Fin (k * m),
                if i = fB v ∧ j = bOf v then (1 : ℝ) else 0 := by
              by_contra hle; push Not at hle
              have : (1 / (k : ℝ)) * ∑ v : Fin (k * m),
                  (if i = fB v ∧ j = bOf v then (1 : ℝ) else 0) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
              linarith
            have hex : ∃ v : Fin (k * m), i = fB v ∧ j = bOf v := by
              by_contra hnot; push Not at hnot
              have hz : ∑ v : Fin (k * m),
                  (if i = fB v ∧ j = bOf v then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hnot v h1 h2
              linarith
            obtain ⟨v, rfl, rfl⟩ := hex
            exact hgB_edge v
  obtain ⟨σ, hσ_edge, hσ_cost⟩ := exists_perm_of_doublyStochastic hB_mem hsupp
  refine ⟨σ, hσ_edge, hσ_cost.trans ?_⟩
  have hcost12 : ∑ i : Fin n, ∑ j : Fin n, (B₁ i j + B₂ i j) * Y i j ≤
      ∑ e ∈ M, Y e.1 e.2 := by
    rw [hM_eq, Finset.sum_image (fun x _ y _ h ↦ (Prod.mk.inj h).1)]
    have hpt : ∀ i : Fin n, ∑ j : Fin n, (B₁ i j + B₂ i j) * Y i j ≤
        if i ∈ I_A then Y i (φ i) else 0 := fun i ↦ by
      have hterm : ∀ j : Fin n, (B₁ i j + B₂ i j) * Y i j ≤
          if j = φ i then (if i ∈ I_A then Y i (φ i) else 0) else 0 := fun j ↦ by
        dsimp [B₁, B₂]
        by_cases hj : j = φ i
        · subst hj
          by_cases hiA : i ∈ I_A
          · by_cases hiS : i ∈ S_A ∪ S_B
            · have hnotD : i ∉ I_A \ (S_A ∪ S_B) := fun h ↦ (Finset.mem_sdiff.mp h).2 hiS
              simp only [hnotD, hiS, hiA, and_true, ↓reduceIte, zero_add]
              have hle1 : 1 - 1 / (k : ℝ) ≤ 1 := by
                linarith [show (0 : ℝ) < 1 / (k : ℝ) by positivity]
              exact mul_le_of_le_one_left (hY_nonneg i (φ i)) hle1
            · have hmemD : i ∈ I_A \ (S_A ∪ S_B) := Finset.mem_sdiff.mpr ⟨hiA, hiS⟩
              simp [hmemD, hiS, hiA]
          · have hnotS : i ∉ S_A ∪ S_B := fun h ↦
              hiA (Finset.union_subset hS_A_sub hS_B_sub h)
            have hnotD : i ∉ I_A \ (S_A ∪ S_B) := fun h ↦ hiA (Finset.mem_sdiff.mp h).1
            simp [hnotD, hnotS, hiA]
        · simp [hj]
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
      simp
    exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by simp)
  have hsum_dirac : ∀ {α : Type} [Fintype α] (p q : α → Fin n),
      (∑ i : Fin n, ∑ j : Fin n,
        ((1 / (k : ℝ)) * ∑ a : α, if i = p a ∧ j = q a then (1 : ℝ) else 0) * Y i j) =
        (1 / (k : ℝ)) * ∑ a : α, Y (p a) (q a) := fun {α} _ p q ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    congr 1
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ a : α,
            (if i = p a ∧ j = q a then (1 : ℝ) else 0) * Y i j
        = ∑ i : Fin n, ∑ a : α, ∑ j : Fin n,
            (if i = p a ∧ j = q a then (1 : ℝ) else 0) * Y i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ a : α, ∑ i : Fin n, ∑ j : Fin n,
            (if i = p a ∧ j = q a then (1 : ℝ) else 0) * Y i j := Finset.sum_comm
      _ = ∑ a : α, Y (p a) (q a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have h1 : ∀ i : Fin n,
              (∑ j : Fin n, (if i = p a ∧ j = q a then (1 : ℝ) else 0) * Y i j) =
                if i = p a then Y (p a) (q a) else 0 := fun i ↦ by
            by_cases hi : i = p a
            · subst hi; simp
            · simp [hi]
          simp_rw [h1]; simp
  have hcost3 : ∑ i : Fin n, ∑ j : Fin n, B₃ i j * Y i j =
      (1 / (k : ℝ)) * ∑ u : Fin (k * m), Y (aOf u) (φ (fA u)) :=
    hsum_dirac aOf (fun u ↦ φ (fA u))
  have hcost4 : ∑ i : Fin n, ∑ j : Fin n, B₄ i j * Y i j =
      (1 / (k : ℝ)) * ∑ u : Fin (k * m), Y (fA u) (φ (fB (eW u))) :=
    hsum_dirac fA (fun u ↦ φ (fB (eW u)))
  have hcost5 : ∑ i : Fin n, ∑ j : Fin n, B₅ i j * Y i j =
      (1 / (k : ℝ)) * ∑ v : Fin (k * m), Y (fB v) (bOf v) := hsum_dirac fB bOf
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, B i j * Y i j =
      (∑ i, ∑ j, (B₁ i j + B₂ i j) * Y i j) +
      (∑ i, ∑ j, B₃ i j * Y i j) +
      (∑ i, ∑ j, B₄ i j * Y i j) +
      (∑ i, ∑ j, B₅ i j * Y i j) := by
    simp only [B, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hsplit, hcost3, hcost4, hcost5]
  linarith

/-! ### 3. Sequential greedy picking inside a block and row-peeling bounds -/

/-- Canonical argmin on a finset `S ⊆ Fin n` breaking ties by smallest index. -/
private noncomputable def argminFinset {n : ℕ} (dflt : Fin n) (S : Finset (Fin n))
    (v : Fin n → ℝ) : Fin n :=
  if hS : S.Nonempty then
    let M := S.filter fun x ↦ v x = S.inf' hS v
    have hM : M.Nonempty := by
      obtain ⟨x, hx, hv⟩ := Finset.exists_mem_eq_inf' hS v
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hv.symm⟩⟩
    M.min' hM
  else dflt

private lemma argminFinset_mem {n : ℕ} (dflt : Fin n) {S : Finset (Fin n)} (hS : S.Nonempty)
    (v : Fin n → ℝ) : argminFinset dflt S v ∈ S := by
  unfold argminFinset
  rw [dite_eq_left hS]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private lemma val_argminFinset {n : ℕ} (dflt : Fin n) {S : Finset (Fin n)} (hS : S.Nonempty)
    (v : Fin n → ℝ) : v (argminFinset dflt S v) = S.inf' hS v := by
  unfold argminFinset
  rw [dite_eq_left hS]
  dsimp only
  let M : Finset (Fin n) := S.filter fun x ↦ v x = S.inf' hS v
  have hM : M.Nonempty := by
    obtain ⟨x, hx, hv⟩ := Finset.exists_mem_eq_inf' hS v
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hv.symm⟩⟩
  exact (Finset.mem_filter.mp (M.min'_mem hM)).2

private lemma measurableSet_argminFinset_eq {n : ℕ} (dflt : Fin n) (S : Finset (Fin n))
    (x₀ : Fin n) : MeasurableSet {v : Fin n → ℝ | argminFinset dflt S v = x₀} := by
  by_cases hS : S.Nonempty
  · have hiff : ∀ v : Fin n → ℝ, argminFinset dflt S v = x₀ ↔
        x₀ ∈ S ∧ (∀ y ∈ S, v x₀ ≤ v y) ∧ (∀ y ∈ S, y < x₀ → v x₀ < v y) := by
      intro v
      constructor
      · rintro rfl
        have hmem := argminFinset_mem dflt hS v
        have hval := val_argminFinset dflt hS v
        refine ⟨hmem, fun y hy ↦ hval.symm ▸ Finset.inf'_le v hy, fun y hy hlt ↦ ?_⟩
        have hle : v (argminFinset dflt S v) ≤ v y := hval.symm ▸ Finset.inf'_le v hy
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hyM : y ∈ S.filter fun x ↦ v x = S.inf' hS v :=
          Finset.mem_filter.mpr ⟨hy, heq.symm.trans hval⟩
        have hmin_le : argminFinset dflt S v ≤ y := by
          unfold argminFinset; rw [dite_eq_left hS]; exact Finset.min'_le _ y hyM
        exact not_lt_of_ge hmin_le hlt
      · rintro ⟨hx₀, hle, hlt⟩
        have hval : v x₀ = S.inf' hS v :=
          le_antisymm (Finset.le_inf' hS v hle) (Finset.inf'_le v hx₀)
        have hx₀M : x₀ ∈ S.filter fun x ↦ v x = S.inf' hS v :=
          Finset.mem_filter.mpr ⟨hx₀, hval⟩
        unfold argminFinset; rw [dite_eq_left hS]
        refine le_antisymm (Finset.min'_le _ x₀ hx₀M) ?_
        refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        by_contra hny
        push Not at hny
        have hy_mem := Finset.mem_filter.mp hy
        have := hlt y hy_mem.1 hny
        linarith [hy_mem.2, hval]
    have hset : {v : Fin n → ℝ | argminFinset dflt S v = x₀} =
        {v | x₀ ∈ S} ∩ (⋂ y ∈ S, {v | v x₀ ≤ v y}) ∩
          (⋂ y ∈ S.filter (· < x₀), {v | v x₀ < v y}) := by
      ext v
      simp only [hiff, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_filter, and_imp]
      tauto
    rw [hset]
    refine ((MeasurableSet.const _).inter ?_).inter ?_
    · exact Finset.measurableSet_biInter S fun y _ ↦
        measurableSet_le (measurable_pi_apply x₀) (measurable_pi_apply y)
    · exact Finset.measurableSet_biInter _ fun y _ ↦
        measurableSet_lt (measurable_pi_apply x₀) (measurable_pi_apply y)
  · have hset : {v : Fin n → ℝ | argminFinset dflt S v = x₀} = {v | dflt = x₀} := by
      ext v; simp [argminFinset, dite_eq_right hS]
    rw [hset]
    exact MeasurableSet.const _

/-- Remaining candidates in block `B` after `t` sequential greedy picks using rows
`u 0, ..., u (t-1)` and column map `ψ`. -/
private noncomputable def greedyRem {n m : ℕ} (u : Fin m → Fin n) (ψ : Fin n → Fin n)
    (B : Finset (Fin n)) (Z : Fin n → Fin n → ℝ) : ℕ → Finset (Fin n)
  | 0 => B
  | t + 1 =>
    if ht : t < m then
      let S := greedyRem u ψ B Z t
      S.erase (argminFinset (u ⟨t, ht⟩) S fun x ↦ Z (u ⟨t, ht⟩) (ψ x))
    else greedyRem u ψ B Z t

/-- The `t`-th sequentially picked vertex from block `B`. -/
noncomputable def greedyPick {n m : ℕ} (u : Fin m → Fin n) (ψ : Fin n → Fin n)
    (B : Finset (Fin n)) (Z : Fin n → Fin n → ℝ) (t : Fin m) : Fin n :=
  argminFinset (u t) (greedyRem u ψ B Z t.val) (fun x ↦ Z (u t) (ψ x))

private lemma greedyRem_subset {n m : ℕ} (u : Fin m → Fin n) (ψ : Fin n → Fin n)
    (B : Finset (Fin n)) (Z : Fin n → Fin n → ℝ) : ∀ t, greedyRem u ψ B Z t ⊆ B
  | 0 => Finset.Subset.refl B
  | t + 1 => by
    unfold greedyRem
    split_ifs
    · exact (Finset.erase_subset _ _).trans (greedyRem_subset u ψ B Z t)
    · exact greedyRem_subset u ψ B Z t

private lemma greedyRem_anti {n m : ℕ} (u : Fin m → Fin n) (ψ : Fin n → Fin n)
    (B : Finset (Fin n)) (Z : Fin n → Fin n → ℝ) :
    ∀ {t₁ t₂}, t₁ ≤ t₂ → greedyRem u ψ B Z t₂ ⊆ greedyRem u ψ B Z t₁ := by
  intro t₁ t₂ hle
  induction hle with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih =>
    have hstep : greedyRem u ψ B Z (k + 1) ⊆ greedyRem u ψ B Z k := by
      simp only [greedyRem]
      split_ifs
      · exact Finset.erase_subset _ _
      · exact Finset.Subset.refl _
    exact hstep.trans ih

private lemma greedyRem_card {n m : ℕ} (u : Fin m → Fin n) (ψ : Fin n → Fin n)
    (B : Finset (Fin n)) (Z : Fin n → Fin n → ℝ) (hmB : m ≤ B.card) :
    ∀ {t}, t ≤ m → (greedyRem u ψ B Z t).card = B.card - t := by
  intro t ht
  induction t with
  | zero => simp [greedyRem]
  | succ t ih =>
    have hlt : t < m := Nat.lt_of_succ_le ht
    have hcard_t : (greedyRem u ψ B Z t).card = B.card - t := ih hlt.le
    have hne : (greedyRem u ψ B Z t).Nonempty := Finset.card_pos.mp (by omega)
    unfold greedyRem
    rw [dite_eq_left hlt, Finset.card_erase_of_mem (argminFinset_mem _ hne _), hcard_t]
    omega

private lemma greedyPick_mem_rem {n m : ℕ} (u : Fin m → Fin n) (ψ : Fin n → Fin n)
    (B : Finset (Fin n)) (Z : Fin n → Fin n → ℝ) (hmB : m ≤ B.card) (t : Fin m) :
    greedyPick u ψ B Z t ∈ greedyRem u ψ B Z t.val := by
  have hne : (greedyRem u ψ B Z t.val).Nonempty :=
    Finset.card_pos.mp (by rw [greedyRem_card u ψ B Z hmB t.isLt.le]; omega)
  exact argminFinset_mem (u t) hne _

lemma greedyPick_mem {n m : ℕ} (u : Fin m → Fin n) (ψ : Fin n → Fin n)
    (B : Finset (Fin n)) (Z : Fin n → Fin n → ℝ) (hmB : m ≤ B.card) (t : Fin m) :
    greedyPick u ψ B Z t ∈ B :=
  greedyRem_subset u ψ B Z t.val (greedyPick_mem_rem u ψ B Z hmB t)

lemma greedyPick_injective {n m : ℕ} (u : Fin m → Fin n) (ψ : Fin n → Fin n)
    (B : Finset (Fin n)) (Z : Fin n → Fin n → ℝ) (hmB : m ≤ B.card) :
    Function.Injective (greedyPick u ψ B Z) := by
  have haux : ∀ t₁ t₂ : Fin m, t₁.val < t₂.val →
      greedyPick u ψ B Z t₁ ≠ greedyPick u ψ B Z t₂ := fun t₁ t₂ hlt heq ↦ by
    have hmem2 : greedyPick u ψ B Z t₂ ∈ greedyRem u ψ B Z (t₁.val + 1) :=
      greedyRem_anti u ψ B Z (Nat.succ_le_of_lt hlt) (greedyPick_mem_rem u ψ B Z hmB t₂)
    rw [← heq] at hmem2
    have hnot : greedyPick u ψ B Z t₁ ∉ greedyRem u ψ B Z (t₁.val + 1) := by
      unfold greedyRem greedyPick
      rw [dite_eq_left t₁.isLt]
      exact Finset.notMem_erase _ _
    exact hnot hmem2
  intro t₁ t₂ heq
  rcases lt_trichotomy t₁.val t₂.val with hlt | heqv | hgt
  · exact absurd heq (haux t₁ t₂ hlt)
  · exact Fin.ext heqv
  · exact absurd heq.symm (haux t₂ t₁ hgt)

private lemma greedyRem_congr_rows {n m : ℕ} (u : Fin m → Fin n) (ψ : Fin n → Fin n)
    (B : Finset (Fin n)) {Z Z' : Fin n → Fin n → ℝ} :
    ∀ t, (∀ s : Fin m, s.val < t → Z (u s) = Z' (u s)) →
      greedyRem u ψ B Z t = greedyRem u ψ B Z' t := by
  intro t hagree
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih fun s hs ↦ hagree s (Nat.lt_succ_of_lt hs)
    unfold greedyRem
    split_ifs with ht
    · rw [hprev, hagree ⟨t, ht⟩ (Nat.lt_succ_self t)]
    · exact hprev

private lemma greedyRem_update_self {n m : ℕ} {u : Fin m → Fin n} (hu : Function.Injective u)
    (ψ : Fin n → Fin n) (B : Finset (Fin n)) (Z : Fin n → Fin n → ℝ) (t : Fin m)
    (r : Fin n → ℝ) :
    greedyRem u ψ B (Function.update Z (u t) r) t.val = greedyRem u ψ B Z t.val :=
  greedyRem_congr_rows u ψ B t.val fun s hs ↦ by
    have hne : u s ≠ u t := fun h ↦ (ne_of_lt hs) (congrArg Fin.val (hu h))
    exact Function.update_of_ne hne r Z

private lemma measurableSet_greedyRem_eq {n m : ℕ} (u : Fin m → Fin n) (ψ : Fin n → Fin n)
    (B : Finset (Fin n)) :
    ∀ (t : ℕ) (S : Finset (Fin n)),
      MeasurableSet {Z : Fin n → Fin n → ℝ | greedyRem u ψ B Z t = S}
  | 0, S => by
    have : {Z : Fin n → Fin n → ℝ | greedyRem u ψ B Z 0 = S} = {Z | B = S} := rfl
    rw [this]; exact MeasurableSet.const _
  | t + 1, S => by
    by_cases ht : t < m
    · have hdecomp : {Z : Fin n → Fin n → ℝ | greedyRem u ψ B Z (t + 1) = S} =
          ⋃ S' : Finset (Fin n), ⋃ x₀ : Fin n,
            if S'.erase x₀ = S then
              {Z | greedyRem u ψ B Z t = S'} ∩
                {Z | argminFinset (u ⟨t, ht⟩) S' (fun x ↦ Z (u ⟨t, ht⟩) (ψ x)) = x₀}
            else ∅ := by
        ext Z
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro h
          refine ⟨greedyRem u ψ B Z t,
            argminFinset (u ⟨t, ht⟩) (greedyRem u ψ B Z t)
              (fun x ↦ Z (u ⟨t, ht⟩) (ψ x)), ?_⟩
          have heq : (greedyRem u ψ B Z t).erase
              (argminFinset (u ⟨t, ht⟩) (greedyRem u ψ B Z t)
                (fun x ↦ Z (u ⟨t, ht⟩) (ψ x))) = S := by
            simpa only [greedyRem, dite_eq_left ht] using h
          simp [heq]
        · rintro ⟨S', x₀, hmem⟩
          split_ifs at hmem with heq
          · rcases hmem with ⟨h1, h2⟩
            unfold greedyRem
            rw [dite_eq_left ht]
            dsimp only
            rw [h1, h2, heq]
          · exact False.elim hmem
      rw [hdecomp]
      refine MeasurableSet.iUnion fun S' ↦ MeasurableSet.iUnion fun x₀ ↦ ?_
      split_ifs
      · refine (measurableSet_greedyRem_eq u ψ B t S').inter ?_
        have hmap_m :
            Measurable (fun (Z : Fin n → Fin n → ℝ) (x : Fin n) ↦ Z (u ⟨t, ht⟩) (ψ x)) :=
          Measurable.of_eval fun x ↦
            (measurable_pi_apply (ψ x)).comp (measurable_pi_apply (u ⟨t, ht⟩))
        exact hmap_m (measurableSet_argminFinset_eq (u ⟨t, ht⟩) S' x₀)
      · exact MeasurableSet.empty
    · have : {Z : Fin n → Fin n → ℝ | greedyRem u ψ B Z (t + 1) = S} =
          {Z | greedyRem u ψ B Z t = S} := by
        ext Z; simp [greedyRem, dite_eq_right ht]
      rw [this]; exact measurableSet_greedyRem_eq u ψ B t S

lemma measurableSet_greedyPick_eq {n m : ℕ} (u : Fin m → Fin n) (ψ : Fin n → Fin n)
    (B : Finset (Fin n)) (t : Fin m) (x₀ : Fin n) :
    MeasurableSet {Z : Fin n → Fin n → ℝ | greedyPick u ψ B Z t = x₀} := by
  have hdecomp : {Z : Fin n → Fin n → ℝ | greedyPick u ψ B Z t = x₀} =
      ⋃ S : Finset (Fin n), {Z | greedyRem u ψ B Z t.val = S} ∩
        {Z | argminFinset (u t) S (fun x ↦ Z (u t) (ψ x)) = x₀} := by
    ext Z
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, greedyPick]
    constructor
    · intro h; exact ⟨greedyRem u ψ B Z t.val, rfl, h⟩
    · rintro ⟨S, rfl, h⟩; exact h
  rw [hdecomp]
  refine MeasurableSet.iUnion fun S ↦ (measurableSet_greedyRem_eq u ψ B t.val S).inter ?_
  have hmap_m : Measurable (fun (Z : Fin n → Fin n → ℝ) (x : Fin n) ↦ Z (u t) (ψ x)) :=
    Measurable.of_eval fun x ↦ (measurable_pi_apply (ψ x)).comp (measurable_pi_apply (u t))
  exact hmap_m (measurableSet_argminFinset_eq (u t) S x₀)

/-- Row-peeling law of `r ↦ S.inf' hS (fun x ↦ r (ψ x))` when `ψ` is injective on `S`. -/
private lemma map_inf_comp_weibullRow {d : ℝ} (hd : 0 < d) {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) {ψ : Fin n → Fin n} (hψ : Set.InjOn ψ S) :
    (weibullRowMeasure d n).map (fun r : Fin n → ℝ ↦ S.inf' hS fun x ↦ r (ψ x)) =
      TauCeti.Probability.weibullMeasure d ((S.card : ℝ) ^ (-(1 / d))) := by
  have hcard : (S.image ψ).card = S.card := Finset.card_image_of_injOn hψ
  have hne : (S.image ψ).Nonempty := hS.image ψ
  have heq : (fun r : Fin n → ℝ ↦ S.inf' hS fun x ↦ r (ψ x)) =
      (fun r : Fin n → ℝ ↦ (S.image ψ).inf' hne r) := by
    funext r
    exact (Finset.inf'_image (s := S) (f := ψ) (g := r) hne).symm
  rw [heq]
  have hm := map_inf_weibullMeasure (d := d) (s := 1) hd one_pos hne
  rw [hcard, one_div, ← rpow_neg (Nat.cast_nonneg S.card)] at hm
  exact hm

/-- Row-peeling expectation and upper-tail bounds for the `t`-th greedy pick inside a block `B`
with `m < B.card`. -/
lemma greedyPick_weight_bounds {d : ℝ} (hd : 1 ≤ d) {n m : ℕ} {B : Finset (Fin n)}
    (hmB : m < B.card) {u : Fin m → Fin n} (hu : Function.Injective u)
    {ψ : Fin n → Fin n} (hψ : Set.InjOn ψ B) (t : Fin m) :
    Integrable (fun Z : Fin n → Fin n → ℝ ↦ Z (u t) (ψ (greedyPick u ψ B Z t)))
      (weibullMatrixMeasure d n) ∧
    (∫ Z, Z (u t) (ψ (greedyPick u ψ B Z t)) ∂weibullMatrixMeasure d n ≤
      2 * ((B.card - m : ℕ) : ℝ) ^ (-(1 / d))) ∧
    (∀ τ : ℝ, 0 < τ →
      (weibullMatrixMeasure d n).real
          {Z | τ < Z (u t) (ψ (greedyPick u ψ B Z t))} ≤
        exp (-((B.card - m : ℕ) : ℝ) * τ ^ d)) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  let P := weibullMatrixMeasure d n
  let R := weibullRowMeasure d n
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_weibullMatrixMeasure hd_pos n
  let _ : IsProbabilityMeasure R := isProbabilityMeasure_weibullRowMeasure hd_pos n
  let _ : IsProbabilityMeasure (P.prod R) := inferInstance
  set c : ℕ := B.card - t.val
  have hc_pos : 0 < c := by omega
  have hcm : B.card - m ≤ c := by omega
  have hbm_pos : (0 : ℝ) < ((B.card - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos_r : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  set fam : Finset (Finset (Fin n)) := B.powersetCard c
  let E : Finset (Fin n) → Set (Fin n → Fin n → ℝ) :=
    fun S ↦ {Z | greedyRem u ψ B Z t.val = S}
  have hE_meas : ∀ S, MeasurableSet (E S) := fun S ↦ measurableSet_greedyRem_eq u ψ B t.val S
  have hE_disj : Pairwise (Function.onFun Disjoint E) :=
    fun S₁ S₂ hne ↦ Set.disjoint_left.mpr fun Z h1 h2 ↦ hne (h1.symm.trans h2)
  have hE_cover : ∀ Z, greedyRem u ψ B Z t.val ∈ fam := fun Z ↦
    Finset.mem_powersetCard.mpr ⟨greedyRem_subset u ψ B Z t.val,
      greedyRem_card u ψ B Z hmB.le t.isLt.le⟩
  have hsum_E : ∑ S ∈ fam, P.real (E S) = 1 := by
    rw [← measureReal_biUnion_finset (hE_disj.set_pairwise _) (fun S _ ↦ hE_meas S)]
    have huniv : (⋃ S ∈ fam, E S) = Set.univ := by
      ext Z; simp only [mem_iUnion, mem_univ, iff_true]
      exact ⟨greedyRem u ψ B Z t.val, hE_cover Z, rfl⟩
    rw [huniv, probReal_univ]
  let W : (Fin n → Fin n → ℝ) → ℝ := fun Z ↦ Z (u t) (ψ (greedyPick u ψ B Z t))
  have hmp := measurePreserving_update_row hd_pos n (u t)
  have hpiece : ∀ S ∈ fam,
      Integrable ((E S).indicator W) P ∧
      (∫ Z, (E S).indicator W Z ∂P ≤
        P.real (E S) * (2 * ((B.card - m : ℕ) : ℝ) ^ (-(1 / d)))) ∧
      (∀ τ : ℝ, 0 < τ → P.real (E S ∩ {Z | τ < W Z}) ≤
        P.real (E S) * exp (-((B.card - m : ℕ) : ℝ) * τ ^ d)) := by
    intro S hSfam
    have hS_sub : S ⊆ B := (Finset.mem_powersetCard.mp hSfam).1
    have hS_card : S.card = c := (Finset.mem_powersetCard.mp hSfam).2
    have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card ▸ hc_pos)
    let gS : (Fin n → ℝ) → ℝ := fun r ↦ S.inf' hS_ne fun x ↦ r (ψ x)
    have hgS_cont : Continuous gS :=
      continuous_finset_inf' hS_ne fun x _ ↦ continuous_apply (ψ x)
    have hgS_map : R.map gS = TauCeti.Probability.weibullMeasure d ((c : ℝ) ^ (-(1 / d))) := by
      simpa only [gS, hS_card] using map_inf_comp_weibullRow hd_pos hS_ne (hψ.mono hS_sub)
    have hsc_pos : (0 : ℝ) < (c : ℝ) ^ (-(1 / d)) := rpow_pos_of_pos hc_pos_r _
    have hsc_le : (c : ℝ) ^ (-(1 / d)) ≤ ((B.card - m : ℕ) : ℝ) ^ (-(1 / d)) :=
      rpow_le_rpow_of_nonpos hbm_pos (Nat.cast_le.mpr hcm) (neg_nonpos.mpr (by positivity))
    have hgS_int : Integrable gS R := by
      have hint_id : Integrable (fun y : ℝ ↦ y)
          (TauCeti.Probability.weibullMeasure d ((c : ℝ) ^ (-(1 / d)))) := by
        simpa only [pow_one] using
          TauCeti.Probability.integrable_pow_weibullMeasure d ((c : ℝ) ^ (-(1 / d))) 1
      have hmp_g : MeasurePreserving gS R
          (TauCeti.Probability.weibullMeasure d ((c : ℝ) ^ (-(1 / d)))) :=
        ⟨hgS_cont.measurable, hgS_map⟩
      exact hmp_g.integrable_comp_of_integrable hint_id
    have hgS_exp : ∫ r, gS r ∂R ≤ 2 * ((B.card - m : ℕ) : ℝ) ^ (-(1 / d)) := by
      have h1 := integral_map hgS_cont.measurable.aemeasurable (f := fun y : ℝ ↦ y)
        (by rw [hgS_map]; exact aestronglyMeasurable_id)
      rw [hgS_map] at h1
      have hle2 := integral_weibullMeasure_le_two_mul hd hsc_pos
      have : ∫ r, gS r ∂R ≤ 2 * (c : ℝ) ^ (-(1 / d)) := h1.symm ▸ hle2
      exact this.trans (mul_le_mul_of_nonneg_left hsc_le (by norm_num))
    have hpull_fn : ∀ p : (Fin n → Fin n → ℝ) × (Fin n → ℝ),
        (E S).indicator W (Function.update p.1 (u t) p.2) =
          (E S).indicator (fun _ ↦ (1 : ℝ)) p.1 * gS p.2 := fun ⟨Z, r⟩ ↦ by
      have hrem : greedyRem u ψ B (Function.update Z (u t) r) t.val = greedyRem u ψ B Z t.val :=
        greedyRem_update_self hu ψ B Z t r
      by_cases hZ : Z ∈ E S
      · have hZ' : Function.update Z (u t) r ∈ E S := by
          simp only [E, mem_ofPred_eq, hrem]; exact hZ
        rw [indicator_of_mem hZ', indicator_of_mem hZ, one_mul]
        dsimp only [W, greedyPick, gS]
        have hS_eq : greedyRem u ψ B (Function.update Z (u t) r) t.val = S := hZ'
        have hval := val_argminFinset (u t) hS_ne (fun x ↦ Function.update Z (u t) r (u t) (ψ x))
        simp only [hS_eq, Function.update_self] at hval ⊢
        exact hval
      · have hZ' : Function.update Z (u t) r ∉ E S := fun h ↦ hZ (by simpa [E, hrem] using h)
        rw [indicator_of_notMem hZ', indicator_of_notMem hZ, zero_mul]
    have hE_ind_int : Integrable ((E S).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (hE_meas S)
    have hprod_int : Integrable (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) ↦
        (E S).indicator W (Function.update p.1 (u t) p.2)) (P.prod R) := by
      simp_rw [hpull_fn]
      exact hE_ind_int.smul_prod hgS_int
    have hW_meas_ind : Measurable ((E S).indicator W) := by
      have heq_ind : (E S).indicator W =
          (E S).indicator (fun Z ↦ gS (Z (u t))) := by
        funext Z
        by_cases hZ : Z ∈ E S
        · rw [indicator_of_mem hZ, indicator_of_mem hZ]
          dsimp only [W, greedyPick, gS]
          have hS_eq : greedyRem u ψ B Z t.val = S := hZ
          rw [hS_eq]
          exact val_argminFinset (u t) hS_ne (fun x ↦ Z (u t) (ψ x))
        · rw [indicator_of_notMem hZ, indicator_of_notMem hZ]
      rw [heq_ind]
      exact (hgS_cont.measurable.comp (measurable_pi_apply (u t))).indicator (hE_meas S)
    have hmap_eq : (P.prod R).map (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) ↦
        Function.update p.1 (u t) p.2) = P := hmp.map_eq
    have hpiece_int : Integrable ((E S).indicator W) P := by
      rw [← hmap_eq]
      exact (integrable_map_measure (by rw [hmap_eq]; exact hW_meas_ind.aestronglyMeasurable)
        hmp.measurable.aemeasurable).mpr hprod_int
    have hpiece_exp : ∫ Z, (E S).indicator W Z ∂P ≤
        P.real (E S) * (2 * ((B.card - m : ℕ) : ℝ) ^ (-(1 / d))) := by
      have heq := integral_map hmp.measurable.aemeasurable
        (f := (E S).indicator W) (by rw [hmap_eq]; exact hW_meas_ind.aestronglyMeasurable)
      rw [hmap_eq] at heq
      rw [heq]
      simp_rw [hpull_fn]
      rw [integral_prod_mul, integral_indicator_const _ (hE_meas S), smul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left hgS_exp measureReal_nonneg
    refine ⟨hpiece_int, hpiece_exp, fun τ hτ ↦ ?_⟩
    have hset_eq : E S ∩ {Z | τ < W Z} = E S ∩ {Z | τ < gS (Z (u t))} := by
      ext Z
      simp only [mem_inter_iff, mem_ofPred_eq]
      refine and_congr_right fun hZ ↦ ?_
      have hS_eq : greedyRem u ψ B Z t.val = S := hZ
      dsimp only [W, greedyPick, gS]
      rw [hS_eq, val_argminFinset (u t) hS_ne (fun x ↦ Z (u t) (ψ x))]
    have hset_meas : MeasurableSet (E S ∩ {Z | τ < gS (Z (u t))}) :=
      (hE_meas S).inter (measurableSet_lt measurable_const
        (hgS_cont.measurable.comp (measurable_pi_apply (u t))))
    have hpre_eq : (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) ↦
        Function.update p.1 (u t) p.2) ⁻¹' (E S ∩ {Z | τ < gS (Z (u t))}) =
        E S ×ˢ {r | τ < gS r} := by
      ext ⟨Z, r⟩
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_prod, E,
        greedyRem_update_self hu ψ B Z t r, Function.update_self]
    rw [hset_eq, measureReal_def, ← hmp.measure_preimage hset_meas.nullMeasurableSet,
      hpre_eq, ← measureReal_def, measureReal_prod_prod]
    have htail_g : R.real {r | τ < gS r} ≤ exp (-((B.card - m : ℕ) : ℝ) * τ ^ d) := by
      have hpre_g : {r : Fin n → ℝ | τ < gS r} = gS ⁻¹' Ioi τ := rfl
      rw [hpre_g, ← map_measureReal_apply hgS_cont.measurable measurableSet_Ioi, hgS_map,
        TauCeti.Probability.measureReal_Ioi_weibullMeasure hd_pos hsc_pos hτ]
      have hpow : (τ / (c : ℝ) ^ (-(1 / d))) ^ d = (c : ℝ) * τ ^ d := by
        rw [div_rpow hτ.le hsc_pos.le, ← rpow_mul hc_pos_r.le, neg_mul,
          one_div_mul_cancel hd_pos.ne', rpow_neg_one, div_inv_eq_mul, mul_comm]
      rw [hpow]
      refine Real.exp_le_exp.mpr ?_
      have hle_c : ((B.card - m : ℕ) : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hcm
      have hτd : 0 ≤ τ ^ d := rpow_nonneg hτ.le d
      nlinarith
    exact mul_le_mul_of_nonneg_left htail_g measureReal_nonneg
  have hW_sum : ∀ Z, W Z = ∑ S ∈ fam, (E S).indicator W Z := fun Z ↦ by
    rw [Finset.sum_eq_single (greedyRem u ψ B Z t.val)]
    · rw [indicator_of_mem (show Z ∈ E (greedyRem u ψ B Z t.val) from rfl)]
    · intro S _ hne
      rw [indicator_of_notMem (fun (h : Z ∈ E S) ↦ hne h.symm)]
    · intro h; exact absurd (hE_cover Z) h
  have hW_int : Integrable W P := by
    have h1 := integrable_finsetSum fam fun S hS ↦ (hpiece S hS).1
    exact h1.congr (ae_of_all _ fun Z ↦ (hW_sum Z).symm)
  have hW_exp : ∫ Z, W Z ∂P ≤ 2 * ((B.card - m : ℕ) : ℝ) ^ (-(1 / d)) := by
    have hcongr : ∫ Z, W Z ∂P = ∫ Z, (∑ S ∈ fam, (E S).indicator W Z) ∂P :=
      integral_congr_ae (ae_of_all _ hW_sum)
    rw [hcongr, integral_finsetSum fam fun S hS ↦ (hpiece S hS).1]
    refine (Finset.sum_le_sum fun S hS ↦ (hpiece S hS).2.1).trans ?_
    rw [← Finset.sum_mul, hsum_E, one_mul]
  refine ⟨hW_int, hW_exp, fun τ hτ ↦ ?_⟩
  have hcov : {Z | τ < W Z} ⊆ ⋃ S ∈ fam, (E S ∩ {Z | τ < W Z}) := fun Z hZ ↦
    mem_biUnion (hE_cover Z) ⟨rfl, hZ⟩
  refine (measureReal_mono hcov (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le fam _).trans ?_
  refine (Finset.sum_le_sum fun S hS ↦ (hpiece S hS).2.2 τ hτ).trans ?_
  rw [← Finset.sum_mul, hsum_E, one_mul]

/-! ### 4. Canonical optimal partial matching selector -/

/-- Canonical selector picking an optimal `lam`-partial matching for `W`. -/
noncomputable def optMatching {n : ℕ} (lam : ℝ) (W : Fin n → Fin n → ℝ) :
    Finset (Fin n × Fin n) :=
  let e := (Fintype.equivFin
    (partialMatchings (Finset.univ : Finset (Fin n)) Finset.univ)).symm
  let S := Finset.univ.filter fun r ↦
    partialCost lam Finset.univ Finset.univ W (e r).1 =
      minPartialCost lam Finset.univ Finset.univ W
  if hS : S.Nonempty then (e (S.min' hS)).1 else ∅

lemma optMatching_spec {n : ℕ} (lam : ℝ) (W : Fin n → Fin n → ℝ) :
    IsPartialMatching Finset.univ Finset.univ (optMatching lam W) ∧
      partialCost lam Finset.univ Finset.univ W (optMatching lam W) =
        minPartialCost lam Finset.univ Finset.univ W := by
  unfold optMatching
  dsimp only
  set e := (Fintype.equivFin
    (partialMatchings (Finset.univ : Finset (Fin n)) Finset.univ)).symm
  obtain ⟨M, hM, hopt⟩ := exists_partialCost_eq_minPartialCost lam Finset.univ Finset.univ W
  have hne : (Finset.univ.filter fun r ↦
      partialCost lam Finset.univ Finset.univ W (e r).1 =
        minPartialCost lam Finset.univ Finset.univ W).Nonempty := by
    refine ⟨e.symm ⟨M, mem_partialMatchings_iff.mpr hM⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa only [Equiv.apply_symm_apply] using hopt
  rw [dite_eq_left hne]
  have hmin := Finset.min'_mem _ hne
  exact ⟨mem_partialMatchings_iff.mp (e _).2, (Finset.mem_filter.mp hmin).2⟩

end

end ProbabilityTheory
