/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Duality and Weak*-Compactness for Countable $c_0$-Sums of Finite-Dimensional Spaces

Establishes the isometric duality `(c0Sum (fun m ↦ StrongDual ℝ (G m)))* ≃ₗᵢ[ℝ] lp G 1` for
finite-dimensional normed spaces `G m`, the quotient dual equivalence `(c0Sum ⧸ W)* ≃L[ℝ] Wᗮ`,
and coordinatewise sequential weak*-compactness of the unit ball of `Wᗮ` inside `lp G 1`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace NormedSpace

namespace JohnsonSzankowski

section C0Sum

/-- The countable $c_0$-direct sum of a sequence of normed spaces `F : ℕ → Type*`, realized as a
closed submodule of `lp F ⊤`. -/
def c0Sum (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)] [∀ m, NormedSpace ℝ (F m)] :
    Submodule ℝ (lp F ⊤) where
  carrier := {x : lp F ⊤ | Tendsto (fun m ↦ ‖x m‖) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have h0 : Tendsto (fun m ↦ ‖x m‖ + ‖y m‖) atTop (𝓝 0) := by
      simpa using hx.add hy
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 ?_ ?_
    · intro m; exact norm_nonneg _
    · intro m
      change ‖(x + y) m‖ ≤ ‖x m‖ + ‖y m‖
      rw [lp.coeFn_add, Pi.add_apply]
      exact norm_add_le (x m) (y m)
  smul_mem' c {x} hx := by
    have h0 : Tendsto (fun m ↦ ‖c‖ * ‖x m‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 ?_ ?_
    · intro m; exact norm_nonneg _
    · intro m
      change ‖(c • x) m‖ ≤ ‖c‖ * ‖x m‖
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul]

@[simp]
theorem mem_c0Sum (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)] [∀ m, NormedSpace ℝ (F m)]
    {x : lp F ⊤} :
    x ∈ c0Sum F ↔ Tendsto (fun m ↦ ‖x m‖) atTop (𝓝 0) := Iff.rfl

/-- `c0Sum F` is closed in `lp F ⊤`. -/
theorem isClosed_c0Sum (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] :
    IsClosed (c0Sum F : Set (lp F ⊤)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hx
  change Tendsto (fun m ↦ ‖x m‖) atTop (𝓝 0)
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hx (ε / 2) (by positivity)
  have huN : Tendsto (fun m ↦ ‖(u N) m‖) atTop (𝓝 0) := hu N
  rw [Metric.tendsto_atTop] at huN
  obtain ⟨M, hM⟩ := huN (ε / 2) (by positivity)
  refine ⟨M, fun m hm ↦ ?_⟩
  have h1 : dist ‖(u N) m‖ 0 < ε / 2 := hM m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
  have h2 : ‖x m - (u N) m‖ ≤ dist (u N) x := by
    rw [dist_comm, dist_eq_norm]
    have hsub : x m - (u N) m = (x - u N) m := by
      rw [lp.coeFn_sub, Pi.sub_apply]
    rw [hsub]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x - u N) m
  have h3 : dist (u N) x < ε / 2 := hN N le_rfl
  have htri : ‖x m‖ ≤ ‖x m - (u N) m‖ + ‖(u N) m‖ := by
    simpa [sub_add_cancel] using norm_add_le (x m - (u N) m) ((u N) m)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

/-- Single-coordinate inclusion `F m →L[ℝ] c0Sum F`. -/
noncomputable def singleC0 (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (m : ℕ) : F m →L[ℝ] c0Sum F :=
  let lm : F m →ₗ[ℝ] c0Sum F :=
    { toFun := fun v ↦ ⟨⟨Pi.single m v, memℓp_infty (by
          refine ⟨‖v‖, ?_⟩
          rintro _ ⟨k, rfl⟩
          by_cases hk : k = m
          · subst hk; simp
          · simp [Pi.single, hk, norm_nonneg])⟩, by
        change Tendsto (fun k ↦ ‖Pi.single m v k‖) atTop (𝓝 0)
        refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun k hk ↦ ?_
        have hne : k ≠ m := by omega
        simp [Pi.single, hne]⟩
      map_add' := fun u v ↦ by
        ext k
        by_cases hk : k = m
        · subst hk
          change Pi.single k (u + v) k = (Pi.single k u + Pi.single k v) k
          simp
        · change Pi.single m (u + v) k = (Pi.single m u + Pi.single m v) k
          simp [hk]
      map_smul' := fun c v ↦ by
        ext k
        by_cases hk : k = m
        · subst hk
          change Pi.single k (c • v) k = (c • Pi.single k v) k
          simp
        · change Pi.single m (c • v) k = (c • Pi.single m v) k
          simp [hk] }
  lm.mkContinuous 1 fun v ↦ by
    rw [one_mul]
    change ‖(⟨Pi.single m v, _⟩ : lp F ⊤)‖ ≤ ‖v‖
    refine lp.norm_le_of_forall_le (norm_nonneg v) fun k ↦ ?_
    by_cases hk : k = m
    · subst hk; simp
    · simp [Pi.single, hk, norm_nonneg]

@[simp]
theorem singleC0_apply_same (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (m : ℕ) (v : F m) :
    ((singleC0 F m v).1) m = v := by
  simp [singleC0]

@[simp]
theorem singleC0_apply_ne (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] {m k : ℕ} (h : k ≠ m) (v : F m) :
    ((singleC0 F m v).1) k = 0 := by
  simp [singleC0, Pi.single, h]

theorem coe_sum_singleC0 (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (s : Finset ℕ) (f : ∀ m, F m) (k : ℕ) :
    ((∑ m ∈ s, singleC0 F m (f m)).1) k = ∑ m ∈ s, ((singleC0 F m (f m)).1) k := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add,
      lp.coeFn_add, Pi.add_apply, ih]

theorem norm_singleC0_sum_le (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (N : ℕ) (f : ∀ m, F m) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖∑ m ∈ Finset.range N, singleC0 F m (f m)‖ ≤ 1 := by
  change ‖(∑ m ∈ Finset.range N, singleC0 F m (f m)).1‖ ≤ 1
  refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
  rw [coe_sum_singleC0]
  by_cases hk : k ∈ Finset.range N
  · rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [singleC0_apply_ne F hm.symm])
      (fun h ↦ absurd hk h)]
    simpa using hf k
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      have hne : k ≠ m := fun h ↦ hk (h ▸ hm)
      exact singleC0_apply_ne F hne (f m)]
    simp

/-- Partial-sum approximation of elements of `c0Sum F` by finite sums of `singleC0`. -/
theorem tendsto_sum_singleC0 (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (x : c0Sum F) :
    Tendsto (fun N ↦ ∑ m ∈ Finset.range N, singleC0 F m (x.1 m)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hx : Tendsto (fun m ↦ ‖x.1 m‖) atTop (𝓝 0) := x.2
  rw [Metric.tendsto_atTop] at hx
  obtain ⟨N, hN⟩ := hx (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖(∑ m ∈ Finset.range n, singleC0 F m (x.1 m)) - x‖ ≤ ε / 2 := by
    change ‖(∑ m ∈ Finset.range n, singleC0 F m (x.1 m)).1 - x.1‖ ≤ ε / 2
    refine lp.norm_le_of_forall_le (by positivity) fun k ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, coe_sum_singleC0]
    by_cases hk : k < n
    · have hkmem : k ∈ Finset.range n := Finset.mem_range.mpr hk
      rw [Finset.sum_eq_single k (fun m _ hm ↦ singleC0_apply_ne F hm.symm _)
        (fun h ↦ absurd hkmem h), singleC0_apply_same, sub_self, norm_zero]
      positivity
    · have hk_ge : N ≤ k := le_trans hn (not_lt.mp hk)
      rw [Finset.sum_eq_zero fun m hm ↦ by
          have hne : k ≠ m := fun h ↦ hk (h ▸ Finset.mem_range.mp hm)
          exact singleC0_apply_ne F hne (x.1 m), zero_sub, norm_neg]
      have hd := hN k hk_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
      exact hd.le
  linarith

end C0Sum

section Duality

variable (G : ℕ → Type) [∀ m, NormedAddCommGroup (G m)] [∀ m, NormedSpace ℝ (G m)]

/-- Summability of coordinatewise pairings between `lp G 1` and
`c0Sum (fun m ↦ StrongDual ℝ (G m))`. -/
theorem summable_pairing (z : lp G 1) (x : c0Sum (fun m ↦ StrongDual ℝ (G m))) :
    Summable (fun m ↦ (x.1 m) (z m)) := by
  have hz : Summable (fun m ↦ ‖z m‖) := by
    simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable
  refine Summable.of_norm_bounded (g := fun m ↦ ‖x.1‖ * ‖z m‖) (hz.mul_left _) fun m ↦ ?_
  rw [Real.norm_eq_abs]
  calc |(x.1 m) (z m)| ≤ ‖x.1 m‖ * ‖z m‖ := (x.1 m).le_opNorm _
    _ ≤ ‖x.1‖ * ‖z m‖ :=
        mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 m)
          (norm_nonneg _)

theorem pairing_bound (z : lp G 1) (x : c0Sum (fun m ↦ StrongDual ℝ (G m))) :
    |∑' m, (x.1 m) (z m)| ≤ ‖z‖ * ‖x‖ := by
  have hz : Summable (fun m ↦ ‖z m‖) := by
    simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable
  have htsum : ‖z‖ = ∑' m, ‖z m‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
    simp
  calc |∑' m, (x.1 m) (z m)|
      ≤ ∑' m, |(x.1 m) (z m)| := norm_tsum_le_tsum_norm (summable_pairing G z x).norm
    _ ≤ ∑' m, ‖x.1‖ * ‖z m‖ := by
        refine Summable.tsum_le_tsum (fun m ↦ ?_) (summable_pairing G z x).norm (hz.mul_left _)
        change |(x.1 m) (z m)| ≤ ‖x.1‖ * ‖z m‖
        exact le_trans ((x.1 m).le_opNorm _)
          (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 m)
            (norm_nonneg _))
    _ = ‖x‖ * ‖z‖ := by rw [tsum_mul_left, ← htsum]; rfl
    _ = ‖z‖ * ‖x‖ := mul_comm _ _

/-- The underlying bounded linear functional of `lpOnePairing G z`. -/
noncomputable def pairingCLM (z : lp G 1) :
    StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))) :=
  let lm : c0Sum (fun m ↦ StrongDual ℝ (G m)) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑' m, (x.1 m) (z m)
      map_add' := fun x y ↦ by
        have h : (fun m ↦ ((x + y).1 m) (z m)) = fun m ↦ (x.1 m) (z m) + (y.1 m) (z m) := by
          ext m; simp
        rw [h, (summable_pairing G z x).tsum_add (summable_pairing G z y)]
      map_smul' := fun c x ↦ by
        have h : (fun m ↦ ((c • x).1 m) (z m)) = fun m ↦ c * (x.1 m) (z m) := by
          ext m; simp
        change (∑' m, ((c • x).1 m) (z m)) = c * ∑' m, (x.1 m) (z m)
        rw [h, tsum_mul_left] }
  lm.mkContinuous ‖z‖ (pairing_bound G z)

/-- Canonical isometric embedding
`lp G 1 →ₗᵢ[ℝ] StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))`. -/
noncomputable def lpOnePairing :
    lp G 1 →ₗᵢ[ℝ] StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))) where
  toFun := pairingCLM G
  map_add' z w := by
    ext x
    change (∑' m, (x.1 m) ((z + w) m)) = (∑' m, (x.1 m) (z m)) + (∑' m, (x.1 m) (w m))
    have h : (fun m ↦ (x.1 m) ((z + w) m)) = fun m ↦ (x.1 m) (z m) + (x.1 m) (w m) := by
      ext m; simp [map_add]
    rw [h, (summable_pairing G z x).tsum_add (summable_pairing G w x)]
  map_smul' c z := by
    ext x
    change (∑' m, (x.1 m) ((c • z) m)) = c * ∑' m, (x.1 m) (z m)
    have h : (fun m ↦ (x.1 m) ((c • z) m)) = fun m ↦ c * (x.1 m) (z m) := by
      ext m; simp [map_smul]
    rw [h, tsum_mul_left]
  norm_map' z := by
    apply le_antisymm
    · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg z) (pairing_bound G z)
    · have hfin : ∀ N : ℕ, ∑ m ∈ Finset.range N, ‖z m‖ ≤ ‖pairingCLM G z‖ := by
        intro N
        have hdual : ∀ m : ℕ, ∃ f : StrongDual ℝ (G m), ‖f‖ ≤ 1 ∧ f (z m) = ‖z m‖ := fun m ↦ by
          by_cases hm : z m = 0
          · refine ⟨0, by simp, by simp [hm]⟩
          · obtain ⟨f, hf1, hfeq⟩ := exists_dual_vector ℝ (z m) (norm_ne_zero_iff.mpr hm)
            exact ⟨f, hf1.le, hfeq⟩
        choose f hf_norm hf_val using hdual
        let xN : c0Sum (fun m ↦ StrongDual ℝ (G m)) :=
          ∑ m ∈ Finset.range N, singleC0 (fun m ↦ StrongDual ℝ (G m)) m (f m)
        have hxN_norm : ‖xN‖ ≤ 1 := norm_singleC0_sum_le _ N f hf_norm
        have hxN_eval : (∑ m ∈ Finset.range N, ‖z m‖) =
            ∑' k, (xN.1 k) (z k) := by
          have hsupp : ∀ k, k ∉ Finset.range N → (xN.1 k) (z k) = 0 := fun k hk ↦ by
            change ((∑ m ∈ Finset.range N,
              singleC0 (fun m ↦ StrongDual ℝ (G m)) m (f m)).1 k) (z k) = 0
            rw [coe_sum_singleC0, Finset.sum_eq_zero fun m hm ↦ by
              have hne : k ≠ m := fun h ↦ hk (h ▸ hm)
              exact singleC0_apply_ne (fun m ↦ StrongDual ℝ (G m)) hne (f m)]
            simp
          rw [tsum_eq_sum hsupp]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          change _ = ((∑ m ∈ Finset.range N,
            singleC0 (fun m ↦ StrongDual ℝ (G m)) m (f m)).1 k) (z k)
          rw [coe_sum_singleC0,
            Finset.sum_eq_single k
              (fun m _ hm ↦ singleC0_apply_ne (fun m ↦ StrongDual ℝ (G m)) hm.symm (f m))
              (fun h ↦ absurd hk h),
            singleC0_apply_same, hf_val k]
        calc ∑ m ∈ Finset.range N, ‖z m‖
            = ∑' k, (xN.1 k) (z k) := hxN_eval
          _ ≤ |∑' k, (xN.1 k) (z k)| := le_abs_self _
          _ ≤ ‖pairingCLM G z‖ * ‖xN‖ := ContinuousLinearMap.le_opNorm (pairingCLM G z) xN
          _ ≤ ‖pairingCLM G z‖ * 1 := mul_le_mul_of_nonneg_left hxN_norm (norm_nonneg _)
          _ = ‖pairingCLM G z‖ := mul_one _
      have hhas := (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).tendsto_sum_nat
      simp only [ENNReal.toReal_one, Real.rpow_one] at hhas
      exact le_of_tendsto hhas (Filter.Eventually.of_forall hfin)

@[simp]
theorem lpOnePairing_apply (z : lp G 1) (x : c0Sum (fun m ↦ StrongDual ℝ (G m))) :
    lpOnePairing G z x = ∑' m, (x.1 m) (z m) := rfl

/-- The annihilator submodule of `W ≤ c0Sum (fun m ↦ StrongDual ℝ (G m))` inside `lp G 1`. -/
def annihilatorSubmodule (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))) :
    Submodule ℝ (lp G 1) where
  carrier := {z : lp G 1 | ∀ x ∈ W, lpOnePairing G z x = 0}
  zero_mem' x _ := by simp
  add_mem' {z w} hz hw x hx := by simp [map_add, hz x hx, hw x hx]
  smul_mem' c {z} hz x hx := by simp [map_smul, hz x hx]

@[simp]
theorem mem_annihilatorSubmodule {W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))}
    {z : lp G 1} :
    z ∈ annihilatorSubmodule G W ↔ ∀ x ∈ W, lpOnePairing G z x = 0 := Iff.rfl

variable [∀ m, FiniteDimensional ℝ (G m)]

/-- Surjectivity of `lpOnePairing G`, yielding the isometric dual equivalence
`lp G 1 ≃ₗᵢ[ℝ] StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))`. -/
noncomputable def c0SumDualEquiv :
    lp G 1 ≃ₗᵢ[ℝ] StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))) := by
  refine LinearIsometryEquiv.ofSurjective (lpOnePairing G) ?_
  intro φ
  have hev : ∀ m : ℕ, Function.Bijective
      (NormedSpace.inclusionInDoubleDualLi ℝ :
        G m →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ (G m))).toLinearMap := fun m ↦ by
    refine ⟨(NormedSpace.inclusionInDoubleDualLi ℝ).injective, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hinj := (NormedSpace.inclusionInDoubleDualLi ℝ :
      G m →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ (G m))).injective
    have hr := LinearMap.finrank_range_of_inj hinj
    let d1 : StrongDual ℝ (G m) ≃ₗ[ℝ] Module.Dual ℝ (G m) :=
      { toFun := ContinuousLinearMap.toLinearMap
        invFun := LinearMap.toContinuousLinearMap
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let d2 : StrongDual ℝ (StrongDual ℝ (G m)) ≃ₗ[ℝ] Module.Dual ℝ (StrongDual ℝ (G m)) :=
      { toFun := ContinuousLinearMap.toLinearMap
        invFun := LinearMap.toContinuousLinearMap
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hd1 : Module.finrank ℝ (StrongDual ℝ (G m)) = Module.finrank ℝ (G m) :=
      d1.finrank_eq.trans Subspace.dual_finrank_eq
    have hd2 : Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ (G m))) =
        Module.finrank ℝ (StrongDual ℝ (G m)) :=
      d2.finrank_eq.trans Subspace.dual_finrank_eq
    omega
  let e : ∀ m : ℕ, G m ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ (G m)) := fun m ↦
    { LinearEquiv.ofBijective
        (NormedSpace.inclusionInDoubleDualLi ℝ :
          G m →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ (G m))).toLinearMap (hev m) with
      norm_map' := (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map }
  let z_coord : ∀ m : ℕ, G m := fun m ↦
    (e m).symm (φ.comp (singleC0 (fun k ↦ StrongDual ℝ (G k)) m))
  have hz_eval : ∀ m (f : StrongDual ℝ (G m)),
      f (z_coord m) = φ (singleC0 (fun k ↦ StrongDual ℝ (G k)) m f) := fun m f ↦ by
    have h := LinearIsometryEquiv.apply_symm_apply (e m)
      (φ.comp (singleC0 (fun k ↦ StrongDual ℝ (G k)) m))
    exact DFunLike.congr_fun h f
  have hfin_bound : ∀ N : ℕ, ∑ m ∈ Finset.range N, ‖z_coord m‖ ≤ ‖φ‖ := fun N ↦ by
    have hdual : ∀ m : ℕ, ∃ f : StrongDual ℝ (G m), ‖f‖ ≤ 1 ∧ f (z_coord m) = ‖z_coord m‖ :=
      fun m ↦ by
        by_cases hm : z_coord m = 0
        · refine ⟨0, by simp, by simp [hm]⟩
        · obtain ⟨f, hf1, hfeq⟩ := exists_dual_vector ℝ (z_coord m) (norm_ne_zero_iff.mpr hm)
          exact ⟨f, hf1.le, hfeq⟩
    choose f hf_norm hf_val using hdual
    let xN : c0Sum (fun m ↦ StrongDual ℝ (G m)) :=
      ∑ m ∈ Finset.range N, singleC0 (fun m ↦ StrongDual ℝ (G m)) m (f m)
    have hxN_norm : ‖xN‖ ≤ 1 := norm_singleC0_sum_le _ N f hf_norm
    calc ∑ m ∈ Finset.range N, ‖z_coord m‖
        = ∑ m ∈ Finset.range N, f m (z_coord m) :=
          Finset.sum_congr rfl fun m _ ↦ (hf_val m).symm
      _ = ∑ m ∈ Finset.range N, φ (singleC0 (fun k ↦ StrongDual ℝ (G k)) m (f m)) :=
          Finset.sum_congr rfl fun m _ ↦ hz_eval m (f m)
      _ = φ xN := by simp [xN, map_sum]
      _ ≤ ‖φ‖ * ‖xN‖ := le_trans (le_abs_self _) (φ.le_opNorm _)
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hxN_norm (norm_nonneg _)
      _ = ‖φ‖ := mul_one _
  have hz_mem : z_coord ∈ lp G 1 := by
    change Memℓp z_coord 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hfin_bound
  refine ⟨⟨z_coord, hz_mem⟩, ?_⟩
  ext x
  have h1 : Tendsto (fun N ↦ lpOnePairing G ⟨z_coord, hz_mem⟩
      (∑ m ∈ Finset.range N, singleC0 (fun k ↦ StrongDual ℝ (G k)) m (x.1 m))) atTop
      (𝓝 (lpOnePairing G ⟨z_coord, hz_mem⟩ x)) :=
    (lpOnePairing G ⟨z_coord, hz_mem⟩).continuous.continuousAt.tendsto.comp
      (tendsto_sum_singleC0 _ x)
  have h2 : Tendsto (fun N ↦ φ (∑ m ∈ Finset.range N,
      singleC0 (fun k ↦ StrongDual ℝ (G k)) m (x.1 m))) atTop (𝓝 (φ x)) :=
    φ.continuous.continuousAt.tendsto.comp (tendsto_sum_singleC0 _ x)
  have heq : ∀ N : ℕ, lpOnePairing G ⟨z_coord, hz_mem⟩
      (∑ m ∈ Finset.range N, singleC0 (fun k ↦ StrongDual ℝ (G k)) m (x.1 m)) =
      φ (∑ m ∈ Finset.range N, singleC0 (fun k ↦ StrongDual ℝ (G k)) m (x.1 m)) := fun N ↦ by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (∑' k, ((singleC0 (fun j ↦ StrongDual ℝ (G j)) m (x.1 m)).1 k) (z_coord k)) = _
    rw [tsum_eq_single m (fun k hk ↦ by simp [singleC0_apply_ne _ hk]),
      singleC0_apply_same, hz_eval m (x.1 m)]
  exact tendsto_nhds_unique (by simpa [heq] using h1) h2

@[simp]
theorem c0SumDualEquiv_apply (z : lp G 1) :
    c0SumDualEquiv G z = lpOnePairing G z := rfl

/-- Isomorphism between the strong dual of `c0Sum ⧸ W` and `annihilatorSubmodule G W` when `W`
is closed. -/
noncomputable def quotientDualEquiv
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))] :
    StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) ≃L[ℝ]
      annihilatorSubmodule G W := by
  let q : c0Sum (fun m ↦ StrongDual ℝ (G m)) →L[ℝ]
      (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) := W.mkQL
  have hmem : ∀ ψ : StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W),
      (c0SumDualEquiv G).symm (ψ.comp q) ∈ annihilatorSubmodule G W := fun ψ x hx ↦ by
    have hcomp : lpOnePairing G ((c0SumDualEquiv G).symm (ψ.comp q)) = ψ.comp q :=
      LinearIsometryEquiv.apply_symm_apply (c0SumDualEquiv G) (ψ.comp q)
    rw [hcomp]
    change ψ (W.mkQ x) = 0
    have hx0 : W.mkQ x = 0 := (Submodule.ker_mkQ W).ge hx
    rw [hx0, map_zero]
  let toFun : StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) →ₗ[ℝ]
      annihilatorSubmodule G W :=
    { toFun := fun ψ ↦ ⟨(c0SumDualEquiv G).symm (ψ.comp q), hmem ψ⟩
      map_add' := fun ψ₁ ψ₂ ↦ by ext m; simp [ContinuousLinearMap.add_comp]
      map_smul' := fun c ψ ↦ by ext m; simp [ContinuousLinearMap.smul_comp] }
  let invFun : annihilatorSubmodule G W →ₗ[ℝ]
      StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) :=
    { toFun := fun z ↦
        W.liftQL (lpOnePairing G z.1) fun x hx ↦ (mem_annihilatorSubmodule G).mp z.2 x hx
      map_add' := fun z₁ z₂ ↦ by
        ext y
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change (lpOnePairing G (z₁ + z₂).1) x =
          (lpOnePairing G z₁.1) x + (lpOnePairing G z₂.1) x
        rw [Submodule.coe_add, map_add, add_apply]
      map_smul' := fun c z ↦ by
        ext y
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change (lpOnePairing G (c • z).1) x = c * (lpOnePairing G z.1) x
        rw [SetLike.val_smul, map_smul, smul_apply, smul_eq_mul] }
  let eLin : StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) ≃ₗ[ℝ]
      annihilatorSubmodule G W :=
    { toLinearMap := toFun
      invFun := invFun
      left_inv := fun ψ ↦ by
        ext y
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hcomp : lpOnePairing G ((c0SumDualEquiv G).symm (ψ.comp q)) = ψ.comp q :=
          LinearIsometryEquiv.apply_symm_apply (c0SumDualEquiv G) (ψ.comp q)
        change (lpOnePairing G ((c0SumDualEquiv G).symm (ψ.comp q))) x =
          ψ (Submodule.Quotient.mk x)
        exact DFunLike.congr_fun hcomp x
      right_inv := fun z ↦ by
        ext m
        have hcomp : (invFun z).comp q = lpOnePairing G z.1 := by
          ext x
          change (lpOnePairing G z.1) x = lpOnePairing G z.1 x
          rfl
        change ((c0SumDualEquiv G).symm ((invFun z).comp q)) m = z.1 m
        rw [hcomp]
        change ((c0SumDualEquiv G).symm (c0SumDualEquiv G z.1)) m = z.1 m
        rw [LinearIsometryEquiv.symm_apply_apply] }
  have hmkQL : ‖q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le W x
  have hliftQL : ∀ z : annihilatorSubmodule G W,
      ‖W.liftQL (lpOnePairing G z.1) (fun x hx ↦ (mem_annihilatorSubmodule G).mp z.2 x hx)‖ ≤
        ‖lpOnePairing G z.1‖ := fun z ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt y hε
    change |(lpOnePairing G z.1) a| ≤
      ‖lpOnePairing G z.1‖ * ‖(Submodule.Quotient.mk a :
        c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W)‖ + ε
    have hnorm : |(lpOnePairing G z.1) a| ≤ ‖lpOnePairing G z.1‖ * ‖a‖ :=
      (lpOnePairing G z.1).le_opNorm a
    by_cases hf : ‖lpOnePairing G z.1‖ = 0
    · simp only [hf, zero_mul, zero_add] at hnorm ⊢
      exact hnorm.trans hε.le
    · have hf_pos : 0 < ‖lpOnePairing G z.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf)
      have hδ : 0 < ε / ‖lpOnePairing G z.1‖ := div_pos hε hf_pos
      obtain ⟨b, hb_eq, hb_lt⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk a :
        c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) hδ
      have hval : (lpOnePairing G z.1) a = (lpOnePairing G z.1) b := by
        have hsub : b - a ∈ W := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hb_eq, sub_self]
        have hz := (mem_annihilatorSubmodule G).mp z.2 (b - a) hsub
        rw [map_sub, sub_eq_zero] at hz
        exact hz.symm
      rw [hval]
      calc |(lpOnePairing G z.1) b|
          ≤ ‖lpOnePairing G z.1‖ * ‖b‖ := (lpOnePairing G z.1).le_opNorm b
        _ ≤ ‖lpOnePairing G z.1‖ * (‖(Submodule.Quotient.mk a :
              c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W)‖ + ε / ‖lpOnePairing G z.1‖) :=
            mul_le_mul_of_nonneg_left hb_lt.le hf_pos.le
        _ = ‖lpOnePairing G z.1‖ * ‖(Submodule.Quotient.mk a :
              c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W)‖ + ε := by
            rw [mul_add, mul_div_cancel₀ _ hf]
  refine
    { toLinearEquiv := eLin
      continuous_toFun := by
        refine AddMonoidHomClass.continuous_of_bound eLin.toLinearMap 1 fun ψ ↦ ?_
        rw [one_mul]
        change ‖(c0SumDualEquiv G).symm (ψ.comp q)‖ ≤ ‖ψ‖
        rw [LinearIsometryEquiv.norm_map]
        calc ‖ψ.comp q‖ ≤ ‖ψ‖ * ‖q‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖ψ‖ * 1 := mul_le_mul_of_nonneg_left hmkQL (norm_nonneg _)
          _ = ‖ψ‖ := mul_one _
      continuous_invFun := by
        refine AddMonoidHomClass.continuous_of_bound eLin.symm.toLinearMap 1 fun z ↦ ?_
        rw [one_mul]
        change ‖W.liftQL (lpOnePairing G z.1) _‖ ≤ ‖z.1‖
        calc ‖W.liftQL (lpOnePairing G z.1) _‖
            ≤ ‖lpOnePairing G z.1‖ := hliftQL z
          _ = ‖z.1‖ := (lpOnePairing G).norm_map _ }

@[simp]
theorem quotientDualEquiv_val
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))]
    (ψ : StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W)) :
    (quotientDualEquiv G W ψ).1 = (c0SumDualEquiv G).symm (ψ.comp W.mkQL) := rfl

@[simp]
theorem quotientDualEquiv_symm_apply_mk
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))]
    (u : annihilatorSubmodule G W) (y : c0Sum (fun m ↦ StrongDual ℝ (G m))) :
    (quotientDualEquiv G W).symm u (Submodule.Quotient.mk y) = lpOnePairing G u.1 y := rfl

theorem quotientDualEquiv_symm_apply_mkQL
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))]
    (u : annihilatorSubmodule G W) (y : c0Sum (fun m ↦ StrongDual ℝ (G m))) :
    (quotientDualEquiv G W).symm u (W.mkQL y) = lpOnePairing G u.1 y := rfl

/-- Coordinatewise sequential weak*-compactness of the unit ball of `annihilatorSubmodule G W`. -/
theorem annihilator_ball_seqCompact
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    (z : ℕ → lp G 1) (hzW : ∀ n, z n ∈ annihilatorSubmodule G W) (hz1 : ∀ n, ‖z n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (z_inf : lp G 1), StrictMono φ ∧
      z_inf ∈ annihilatorSubmodule G W ∧ ‖z_inf‖ ≤ 1 ∧
      ∀ m : ℕ, Tendsto (fun k ↦ (z (φ k)) m) atTop (𝓝 (z_inf m)) := by
  let K : Set (Π m : ℕ, G m) := Set.univ.pi fun m ↦ Metric.closedBall (0 : G m) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun m ↦ isCompact_closedBall 0 1
  let seq : ℕ → K := fun n ↦ ⟨fun m ↦ (z n) m, fun m _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (lp.norm_apply_le_norm one_ne_zero (z n) m) (hz1 n)⟩
  have hK_seq : IsSeqCompact K := hK_compact.isSeqCompact
  obtain ⟨w, hwK, φ, hφ_strict, hφ_tend⟩ := hK_seq.subseq_of_frequently_in
    (Filter.Frequently.of_forall fun n ↦ (seq n).2)
  have hcoord : ∀ m : ℕ, Tendsto (fun k ↦ (z (φ k)) m) atTop (𝓝 (w m)) := fun m ↦
    (continuous_apply m).continuousAt.tendsto.comp hφ_tend
  have htend_sum : ∀ {s : Finset ℕ} {f : ℕ → ℕ → ℝ} {l : ℕ → ℝ},
      (∀ m ∈ s, Tendsto (fun k ↦ f m k) atTop (𝓝 (l m))) →
      Tendsto (fun k ↦ ∑ m ∈ s, f m k) atTop (𝓝 (∑ m ∈ s, l m)) := by
    intro s f l hf
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))
  have hfin_bound : ∀ N : ℕ, ∑ m ∈ Finset.range N, ‖w m‖ ≤ 1 := fun N ↦ by
    have ht : Tendsto (fun k ↦ ∑ m ∈ Finset.range N, ‖(z (φ k)) m‖) atTop
        (𝓝 (∑ m ∈ Finset.range N, ‖w m‖)) :=
      htend_sum fun m _ ↦ (hcoord m).norm
    refine le_of_tendsto ht (Filter.Eventually.of_forall fun k ↦ ?_)
    have hsum : Summable (fun m ↦ ‖(z (φ k)) m‖) := by
      simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (z (φ k))).summable
    have hsum_le : ∑ m ∈ Finset.range N, ‖(z (φ k)) m‖ ≤ ‖z (φ k)‖ := by
      have hts : ‖z (φ k)‖ = ∑' m, ‖(z (φ k)) m‖ := by
        rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
        simp
      rw [hts]
      exact hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _
    exact le_trans hsum_le (hz1 (φ k))
  have hw_mem : w ∈ lp G 1 := by
    change Memℓp w 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hfin_bound
  let z_inf : lp G 1 := ⟨w, hw_mem⟩
  have hz_inf_norm : ‖z_inf‖ ≤ 1 := by
    have hhas := (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z_inf).tendsto_sum_nat
    exact le_of_tendsto (by simpa using hhas) (Filter.Eventually.of_forall hfin_bound)
  have hpair : ∀ x : c0Sum (fun m ↦ StrongDual ℝ (G m)),
      Tendsto (fun k ↦ lpOnePairing G (z (φ k)) x) atTop (𝓝 (lpOnePairing G z_inf x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hx : Tendsto (fun m ↦ ‖x.1 m‖) atTop (𝓝 0) := x.2
    rw [Metric.tendsto_atTop] at hx
    obtain ⟨M, hM⟩ := hx (ε / 4) (by positivity)
    have hfin_lim : Tendsto (fun k ↦ ∑ m ∈ Finset.range M, ((x.1 m) ((z (φ k)) m) - (x.1 m) (w m)))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _m ∈ Finset.range M, (0 : ℝ) := by simp
      rw [h0]
      refine htend_sum fun m _ ↦ ?_
      have ht := ((x.1 m).continuous.continuousAt.tendsto.comp (hcoord m)).sub_const ((x.1 m) (w m))
      simpa using ht
    rw [Metric.tendsto_atTop] at hfin_lim
    obtain ⟨K₀, hK₀⟩ := hfin_lim (ε / 4) (by positivity)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hdiff : lpOnePairing G (z (φ k)) x - lpOnePairing G z_inf x =
        ∑' m, ((x.1 m) ((z (φ k)) m) - (x.1 m) (w m)) := by
      rw [lpOnePairing_apply, lpOnePairing_apply,
        (summable_pairing G (z (φ k)) x).tsum_sub (summable_pairing G z_inf x)]
    have hsplit : ∑' m, ((x.1 m) ((z (φ k)) m) - (x.1 m) (w m)) =
        (∑ m ∈ Finset.range M, ((x.1 m) ((z (φ k)) m) - (x.1 m) (w m))) +
          ∑' m : {m : ℕ // m ∉ Finset.range M},
            ((x.1 m.1) ((z (φ k)) m.1) - (x.1 m.1) (w m.1)) := by
      have hs := (summable_pairing G (z (φ k)) x).sub (summable_pairing G z_inf x)
      exact (hs.sum_add_tsum_compl (s := Finset.range M)).symm
    have h1_sum : Summable (fun m ↦ ‖(z (φ k)) m‖) := by
      simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (z (φ k))).summable
    have h2_sum : Summable (fun m ↦ ‖w m‖) := by
      simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z_inf).summable
    have htail_sum : Summable (fun m : {m : ℕ // m ∉ Finset.range M} ↦
        (ε / 4) * (‖(z (φ k)) m.1‖ + ‖w m.1‖)) :=
      ((h1_sum.add h2_sum).subtype _).mul_left _
    have htail_norm : |∑' m : {m : ℕ // m ∉ Finset.range M},
        ((x.1 m.1) ((z (φ k)) m.1) - (x.1 m.1) (w m.1))| ≤ ε / 2 := by
      have hs_sub : Summable (fun m : {m : ℕ // m ∉ Finset.range M} ↦
          (x.1 m.1) ((z (φ k)) m.1) - (x.1 m.1) (w m.1)) :=
        ((summable_pairing G (z (φ k)) x).sub (summable_pairing G z_inf x)).subtype _
      calc |∑' m : {m : ℕ // m ∉ Finset.range M},
            ((x.1 m.1) ((z (φ k)) m.1) - (x.1 m.1) (w m.1))|
          ≤ ∑' m : {m : ℕ // m ∉ Finset.range M},
              |(x.1 m.1) ((z (φ k)) m.1) - (x.1 m.1) (w m.1)| :=
            norm_tsum_le_tsum_norm hs_sub.norm
        _ ≤ ∑' m : {m : ℕ // m ∉ Finset.range M}, (ε / 4) * (‖(z (φ k)) m.1‖ + ‖w m.1‖) := by
            refine Summable.tsum_le_tsum (fun m ↦ ?_) hs_sub.norm htail_sum
            change |(x.1 m.1) ((z (φ k)) m.1) - (x.1 m.1) (w m.1)| ≤ _
            rw [← map_sub]
            have hm_ge : M ≤ m.1 := by
              have hnot : ¬m.1 < M := fun hlt ↦ m.2 (Finset.mem_range.mpr hlt)
              omega
            have hm_norm : ‖x.1 m.1‖ < ε / 4 := by
              have hd := hM m.1 hm_ge
              rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
            calc |(x.1 m.1) ((z (φ k)) m.1 - w m.1)|
                ≤ ‖x.1 m.1‖ * ‖(z (φ k)) m.1 - w m.1‖ := (x.1 m.1).le_opNorm _
              _ ≤ (ε / 4) * (‖(z (φ k)) m.1‖ + ‖w m.1‖) :=
                  mul_le_mul hm_norm.le (norm_sub_le _ _) (norm_nonneg _) (by positivity)
        _ = (ε / 4) * ∑' m : {m : ℕ // m ∉ Finset.range M},
              (‖(z (φ k)) m.1‖ + ‖w m.1‖) := tsum_mul_left
        _ ≤ (ε / 4) * (1 + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hadd : (∑' m : {m : ℕ // m ∉ Finset.range M},
                (‖(z (φ k)) m.1‖ + ‖w m.1‖)) =
                (∑' m : {m : ℕ // m ∉ Finset.range M}, ‖(z (φ k)) m.1‖) +
                  ∑' m : {m : ℕ // m ∉ Finset.range M}, ‖w m.1‖ :=
              (h1_sum.subtype _).tsum_add (h2_sum.subtype _)
            rw [hadd]
            have hb1 : ∑' m : {m : ℕ // m ∉ Finset.range M}, ‖(z (φ k)) m.1‖ ≤ ‖z (φ k)‖ := by
              have hts : ‖z (φ k)‖ = ∑' m, ‖(z (φ k)) m‖ := by
                rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp
              rw [hts]
              have heq := tsum_subtype ({m : ℕ | m ∉ Finset.range M} : Set ℕ)
                (fun m ↦ ‖(z (φ k)) m‖)
              change (∑' m : {m : ℕ | m ∉ Finset.range M}, ‖(z (φ k)) m.1‖) ≤ _
              rw [heq]
              exact Summable.tsum_le_tsum (fun m ↦ by
                by_cases hM_le : M ≤ m <;> simp [Set.indicator, hM_le])
                (h1_sum.indicator _) h1_sum
            have hb2 : ∑' m : {m : ℕ // m ∉ Finset.range M}, ‖w m.1‖ ≤ ‖z_inf‖ := by
              have hts : ‖z_inf‖ = ∑' m, ‖w m‖ := by
                rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
                dsimp only [z_inf]
                simp
              rw [hts]
              have heq := tsum_subtype ({m : ℕ | m ∉ Finset.range M} : Set ℕ) (fun m ↦ ‖w m‖)
              change (∑' m : {m : ℕ | m ∉ Finset.range M}, ‖w m.1‖) ≤ _
              rw [heq]
              exact Summable.tsum_le_tsum (fun m ↦ by
                by_cases hM_le : M ≤ m <;> simp [Set.indicator, hM_le])
                (h2_sum.indicator _) h2_sum
            linarith [hz1 (φ k), hz_inf_norm]
        _ = ε / 2 := by ring
    have hfin_k := hK₀ k hk
    rw [Real.dist_eq, sub_zero] at hfin_k
    rw [Real.dist_eq, hdiff, hsplit]
    calc |∑ m ∈ Finset.range M, ((x.1 m) ((z (φ k)) m) - (x.1 m) (w m)) +
            ∑' m : {m : ℕ // m ∉ Finset.range M},
              ((x.1 m.1) ((z (φ k)) m.1) - (x.1 m.1) (w m.1))|
        ≤ |∑ m ∈ Finset.range M, ((x.1 m) ((z (φ k)) m) - (x.1 m) (w m))| +
            |∑' m : {m : ℕ // m ∉ Finset.range M},
              ((x.1 m.1) ((z (φ k)) m.1) - (x.1 m.1) (w m.1))| :=
          abs_add_le _ _
      _ < ε / 4 + ε / 2 := add_lt_add_of_lt_of_le hfin_k htail_norm
      _ < ε := by linarith
  have hz_inf_W : z_inf ∈ annihilatorSubmodule G W := fun x hx ↦ by
    have ht := hpair x
    have h0 : (fun k ↦ lpOnePairing G (z (φ k)) x) = fun _ ↦ 0 :=
      funext fun k ↦ hzW (φ k) x hx
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  exact ⟨φ, z_inf, hφ_strict, hz_inf_W, hz_inf_norm, hcoord⟩

end Duality

end JohnsonSzankowski

end NormedSpace
