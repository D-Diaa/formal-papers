module

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.LaurentHuffing

/-!
# Infinite $q$-Pochhammer Symbols, Ramanujan Theta Series, and Triple and Quintuple Products

Over any field $K$, the $X$-adic valuation endows the formal Laurent series field `K⸨X⸩` with the
structure of a complete nonarchimedean topological field. This module develops:

1. Infinite $q$-Pochhammer symbols `LaurentSeries.qPochhammerInf`, ultrametric infinite-product
   convergence for `Valued.v q < 1`, shift-factorization, non-vanishing criteria, and
   compatibility with `LaurentSeries.expandLaurent`.
2. Ramanujan's general two-variable theta series `LaurentSeries.ramanujanTheta`, its exact bridge
   to `QAnalogue.jacobiTerm`, sharp convergence for `Valued.v (a * b) < 1` and divergence on the
   boundary `a * b = 1`, symmetry, specializations at `0` and `-1`, quasi-periodicity under index
   shift, and compatibility with `LaurentSeries.expandLaurent`.
3. **Jacobi's Triple Product identity** (`LaurentSeries.ramanujanTheta_eq_qPochhammerInf_mul`) and
   the resulting non-vanishing criterion `LaurentSeries.ramanujanTheta_ne_zero`.
4. **Watson's Quintuple Product identity** in bilateral theta-series form
   (`LaurentSeries.ramanujanTheta_quintuple_product`).

## Main declarations

* `LaurentSeries.qPochhammerInf`, `LaurentSeries.multipliable_one_sub_mul_pow`,
  `LaurentSeries.qPochhammerInf_eq_mul_shift`, `LaurentSeries.qPochhammerInf_ne_zero`,
  `LaurentSeries.expandLaurent_qPochhammerInf`.
* `LaurentSeries.ramanujanTheta`, `LaurentSeries.ramanujanTheta_term_eq_jacobiTerm`,
  `LaurentSeries.ramanujanTheta_eq_tsum_jacobiTerm`,
  `LaurentSeries.summable_ramanujanTheta_term`,
  `LaurentSeries.not_summable_ramanujanTheta_term_of_mul_eq_one`,
  `LaurentSeries.ramanujanTheta_comm`, `LaurentSeries.ramanujanTheta_neg_one_left`,
  `LaurentSeries.ramanujanTheta_neg_one_right`, `LaurentSeries.mul_ramanujanTheta_mul_inv`,
  `LaurentSeries.ramanujanTheta_shift`, `LaurentSeries.expandLaurent_ramanujanTheta`.
* `LaurentSeries.ramanujanTheta_eq_qPochhammerInf_mul`, `LaurentSeries.ramanujanTheta_ne_zero`.
* `LaurentSeries.ramanujanTheta_quintuple_product`.
-/

public section

namespace LaurentSeries

open Filter
open scoped Topology WithZero

local instance instNonarchimedeanRingLaurentTheta {K : Type*} [Field K] :
    NonarchimedeanRing K⸨X⸩ where
  is_nonarchimedean U hU := by
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
    exact ⟨{ toAddSubgroup := Valuation.ltAddSubgroup Valued.v.restrict γ
             isOpen' := Valued.isOpen_ball K⸨X⸩ γ.1 }, hγ⟩

private lemma exists_exp_eq {c : ℤᵐ⁰} (hc : c ≠ 0) : ∃ m : ℤ, c = WithZero.exp m := by
  obtain ⟨m, hm⟩ := Multiplicative.ofAdd.surjective (WithZero.unzero hc)
  exact ⟨m, by change c = WithZero.coe (Multiplicative.ofAdd m); rw [hm, WithZero.coe_unzero hc]⟩

private lemma nhds_zero_ball_mem {K : Type*} [Field K] {c : ℤᵐ⁰} (hc : c ≠ 0) :
    {x : K⸨X⸩ | Valued.v x < c} ∈ 𝓝 (0 : K⸨X⸩) := by
  obtain ⟨y, hy⟩ := valuation_surjective K c
  have hy_res : Valued.v.restrict y ≠ 0 := fun h0 ↦
    hc (hy ▸ MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff.mp h0)
  refine Valued.mem_nhds_zero.mpr ⟨Units.mk0 (Valued.v.restrict y) hy_res, fun x hx ↦ ?_⟩
  rwa [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff, hy] at hx

private lemma tendsto_zero_of_valuation_lt {α K : Type*} [Field K] {l : Filter α} {f : α → K⸨X⸩}
    (h : ∀ c : ℤᵐ⁰, c ≠ 0 → ∀ᶠ i in l, Valued.v (f i) < c) : Tendsto f l (𝓝 0) := by
  rw [tendsto_def]
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  let c : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
  have hc : c ≠ 0 := fun h0 ↦ γ.ne_zero (by simp [c] at h0)
  refine (h c hc).mono fun i hi ↦ hγ ?_
  rwa [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]

private lemma valuation_one_sub_eq_one {K : Type*} [Field K] {u : K⸨X⸩} (hu : Valued.v u < 1) :
    Valued.v (1 - u) = 1 := by
  have h1 : Valued.v u < Valued.v (1 : K⸨X⸩) := by simpa using hu
  rw [← neg_sub, Valuation.map_neg, Valuation.map_sub_eq_of_lt_right _ h1, Valuation.map_one]

/-! ### Infinite $q$-Pochhammer Symbol `qPochhammerInf` -/

section QPochhammerInf
variable {K : Type*} [Field K]

/-- The infinite $q$-Pochhammer symbol $(a; q)_\infty = \prod_{k = 0}^\infty (1 - a q^k)$
in `K⸨X⸩`. -/
noncomputable def qPochhammerInf (a q : K⸨X⸩) : K⸨X⸩ := ∏' k : ℕ, (1 - a * q ^ k)

/-- Explicit infinite-product unfolding of `LaurentSeries.qPochhammerInf`. -/
theorem qPochhammerInf_def (a q : K⸨X⸩) :
    qPochhammerInf a q = ∏' k : ℕ, (1 - a * q ^ k) := by rfl

private lemma valuation_prod_one_sub_eq_one {u : ℕ → K⸨X⸩} (hu : ∀ k, Valued.v (u k) < 1)
    (s : Finset ℕ) : Valued.v (∏ k ∈ s, (1 - u k)) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    rw [Finset.prod_insert hks, map_mul, valuation_one_sub_eq_one (hu k), ih, one_mul]

private lemma valuation_prod_one_sub_sub_one_le {u : ℕ → K⸨X⸩} (hu : ∀ k, Valued.v (u k) < 1)
    {c : ℤᵐ⁰} (s : Finset ℕ) (hc : ∀ k ∈ s, Valued.v (u k) ≤ c) :
    Valued.v ((∏ k ∈ s, (1 - u k)) - 1) ≤ c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    rw [Finset.prod_insert hks, show (1 - u k) * (∏ i ∈ s, (1 - u i)) - 1 =
      ((∏ i ∈ s, (1 - u i)) - 1) - u k * ∏ i ∈ s, (1 - u i) by ring]
    refine (Valuation.map_sub _ _ _).trans
      (max_le (ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)) ?_)
    rw [map_mul, valuation_prod_one_sub_eq_one hu s, mul_one]
    exact hc k (Finset.mem_insert_self k s)

private lemma exists_hasProd_one_sub_of_lt_one {u : ℕ → K⸨X⸩}
    (hu0 : Tendsto u atTop (𝓝 0)) (hu1 : ∀ k, Valued.v (u k) < 1) :
    ∃ L : K⸨X⸩, HasProd (fun k ↦ 1 - u k) L ∧ Valued.v L = 1 := by
  let F : Finset ℕ → K⸨X⸩ := fun s ↦ ∏ k ∈ s, (1 - u k)
  have hcauchy : Cauchy (atTop.map F) := by
    rw [Valued.cauchy_iff]
    refine ⟨inferInstance, fun γ ↦ ?_⟩
    let c' : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    obtain ⟨m, hc'_eq⟩ := exists_exp_eq (c := c') fun h0 ↦ γ.ne_zero (by simp [c'] at h0)
    let c : ℤᵐ⁰ := WithZero.exp (min m 0 - 1)
    have hcc' : c < c' := by rw [hc'_eq, WithZero.exp_lt_exp]; omega
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hu0 (nhds_zero_ball_mem WithZero.coe_ne_zero))
    let S₀ : Finset ℕ := Finset.range M
    refine ⟨F '' {s | S₀ ⊆ s}, Filter.image_mem_map (Filter.mem_atTop S₀), ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have hbound : ∀ s : Finset ℕ, S₀ ⊆ s → Valued.v (F s - F S₀) ≤ c := fun s hs ↦ by
      have hdiff : F s - F S₀ = (F (s \ S₀) - 1) * F S₀ := by
        dsimp only [F]; rw [← Finset.prod_sdiff hs]; ring
      rw [hdiff, map_mul, valuation_prod_one_sub_eq_one hu1 S₀, mul_one]
      refine valuation_prod_one_sub_sub_one_le hu1 (s \ S₀) fun k hk ↦ le_of_lt (hM k ?_)
      exact Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hk).2)
    have h12 : Valued.v (F s₂ - F S₀ - (F s₁ - F S₀)) ≤ c :=
      (Valuation.map_sub _ _ _).trans (max_le (hbound s₂ hs₂) (hbound s₁ hs₁))
    rw [sub_sub_sub_cancel_right] at h12
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt h12 hcc'
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  refine ⟨L, hL, ?_⟩
  have hnhds : {x : K⸨X⸩ | Valued.v (x - L) < 1} ∈ 𝓝 L :=
    Valued.mem_nhds.mpr ⟨1, fun x hx ↦ by simpa [Valuation.restrict_lt_iff] using hx⟩
  have hmem : ∀ᶠ s : Finset ℕ in atTop, Valued.v (F s - L) < 1 := hL hnhds
  obtain ⟨s, hs⟩ := hmem.exists
  have hFs : Valued.v (F s) = 1 := valuation_prod_one_sub_eq_one hu1 s
  have hlt : Valued.v (F s - L) < Valued.v (F s) := by rwa [hFs]
  rw [show L = -((F s - L) - F s) by ring, Valuation.map_neg,
    Valuation.map_sub_eq_of_lt_right _ hlt, hFs]

private lemma hasProd_of_hasProd_nat_add (g : ℕ → K⸨X⸩) (N : ℕ) {L : K⸨X⸩}
    (hL : HasProd (fun k ↦ g (k + N)) L) :
    HasProd g ((∏ i ∈ Finset.range N, g i) * L) := by
  have hmul :
      Tendsto (fun t : Finset ℕ ↦ (∏ i ∈ Finset.range N, g i) * ∏ k ∈ t, g (k + N))
        atTop (𝓝 ((∏ i ∈ Finset.range N, g i) * L)) := tendsto_const_nhds.mul hL
  rw [HasProd, tendsto_def]
  intro U hU
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hmul hU)
  refine eventually_atTop.mpr ⟨Finset.range N ∪ T₀.image (· + N), fun s hs ↦ ?_⟩
  let t : Finset ℕ := (s.filter (N ≤ ·)).image (· - N)
  have hT₀t : T₀ ⊆ t := fun k hk ↦ Finset.mem_image.mpr
    ⟨k + N, Finset.mem_filter.mpr
      ⟨hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)), Nat.le_add_left N k⟩,
      Nat.add_sub_cancel k N⟩
  have hs_eq : s = Finset.range N ∪ t.image (· + N) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, t, Finset.mem_filter]
    refine ⟨fun hms ↦ ?_, ?_⟩
    · rcases lt_or_ge m N with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr ⟨m - N, ⟨m, ⟨hms, hge⟩, rfl⟩, Nat.sub_add_cancel hge⟩
    · rintro (hlt | ⟨k, ⟨m', ⟨hm's, hm'ge⟩, rfl⟩, rfl⟩)
      · exact hs (Finset.mem_union_left _ (Finset.mem_range.mpr hlt))
      · rwa [Nat.sub_add_cancel hm'ge]
  have hdisj : Disjoint (Finset.range N) (t.image (· + N)) := by
    rw [Finset.disjoint_left]
    intro m hm himg
    rcases Finset.mem_image.mp himg with ⟨k, _, rfl⟩
    exact absurd (Finset.mem_range.mp hm) (by omega)
  change ∏ m ∈ s, g m ∈ U
  rw [hs_eq, Finset.prod_union hdisj, Finset.prod_image fun _ _ _ _ h ↦ Nat.add_right_cancel h]
  exact hT₀ t hT₀t

/-- When `Valued.v q < 1` in `K⸨X⸩`, the infinite product $\prod_{k = 0}^\infty (1 - a q^k)$ is
unconditionally multipliable. -/
theorem multipliable_one_sub_mul_pow (a : K⸨X⸩) {q : K⸨X⸩} (hq : Valued.v q < 1) :
    Multipliable fun k : ℕ ↦ 1 - a * q ^ k := by
  have hu0 : Tendsto (fun k : ℕ ↦ a * q ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_valuation_lt_one hq)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu0 (nhds_zero_ball_mem one_ne_zero))
  obtain ⟨L, hL, _⟩ :=
    exists_hasProd_one_sub_of_lt_one (hu0.comp (tendsto_add_atTop_nat N)) fun k ↦
      hN (k + N) (Nat.le_add_left N k)
  exact (hasProd_of_hasProd_nat_add (fun k ↦ 1 - a * q ^ k) N hL).multipliable

/-- Evaluating `qPochhammerInf` at $a = 0$ gives $(0; q)_\infty = 1$. -/
@[simp] theorem qPochhammerInf_zero_left (q : K⸨X⸩) : qPochhammerInf 0 q = 1 := by
  simp [qPochhammerInf_def]

/-- Evaluating `qPochhammerInf` at $q = 0$ gives $(a; 0)_\infty = 1 - a$. -/
@[simp] theorem qPochhammerInf_zero_right (a : K⸨X⸩) : qPochhammerInf a 0 = 1 - a := by
  rw [qPochhammerInf_def, tprod_eq_prod (s := {0}) fun k hk ↦ by
    simp [zero_pow (Finset.mem_singleton.not.mp hk)], Finset.prod_singleton, pow_zero, mul_one]

/-- Evaluating `qPochhammerInf` at $a = 1$ gives $(1; q)_\infty = 0$. -/
@[simp] theorem qPochhammerInf_one_left (q : K⸨X⸩) : qPochhammerInf 1 q = 0 := by
  rw [qPochhammerInf_def]; exact tprod_of_exists_eq_zero ⟨0, by simp⟩

/-- First-factor shift identity $(a; q)_\infty = (1 - a) (a q; q)_\infty$ for `Valued.v q < 1`. -/
theorem qPochhammerInf_eq_mul_shift (a : K⸨X⸩) {q : K⸨X⸩} (hq : Valued.v q < 1) :
    qPochhammerInf a q = (1 - a) * qPochhammerInf (a * q) q := by
  rw [qPochhammerInf_def, qPochhammerInf_def]
  have hshift :
      HasProd (fun k : ℕ ↦ 1 - a * q ^ (k + 1)) (∏' k : ℕ, (1 - a * q * q ^ k)) := by
    have hcongr : (fun k : ℕ ↦ 1 - a * q ^ (k + 1)) = fun k : ℕ ↦ 1 - a * q * q ^ k := by
      ext k; rw [pow_succ', ← mul_assoc]
    rw [hcongr]; exact (multipliable_one_sub_mul_pow (a * q) hq).hasProd
  have h := (hasProd_of_hasProd_nat_add (fun k ↦ 1 - a * q ^ k) 1 hshift).tprod_eq
  simpa using h

/-- Non-vanishing criterion: when `Valued.v q < 1` and $a q^k \ne 1$ for all $k \in \mathbb{N}$,
`(a; q)_∞ ≠ 0`. -/
theorem qPochhammerInf_ne_zero {a q : K⸨X⸩} (hq : Valued.v q < 1)
    (ha : ∀ k : ℕ, a * q ^ k ≠ 1) : qPochhammerInf a q ≠ 0 := by
  rw [qPochhammerInf_def]
  have hu0 : Tendsto (fun k : ℕ ↦ a * q ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_valuation_lt_one hq)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu0 (nhds_zero_ball_mem one_ne_zero))
  obtain ⟨L, hL, hvL⟩ :=
    exists_hasProd_one_sub_of_lt_one (hu0.comp (tendsto_add_atTop_nat N)) fun k ↦
      hN (k + N) (Nat.le_add_left N k)
  rw [(hasProd_of_hasProd_nat_add (fun k ↦ 1 - a * q ^ k) N hL).tprod_eq]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (ha i).symm) ?_
  exact (Valuation.ne_zero_iff Valued.v).mp (by rw [hvL]; exact one_ne_zero)

/-- `expandLaurent M hM` commutes with `qPochhammerInf` when `Valued.v q < 1`. -/
theorem expandLaurent_qPochhammerInf (M : ℕ) (hM : M ≠ 0) (a : K⸨X⸩) {q : K⸨X⸩}
    (hq : Valued.v q < 1) :
    expandLaurent M hM (qPochhammerInf a q) =
      qPochhammerInf (expandLaurent M hM a) (expandLaurent M hM q) := by
  rw [qPochhammerInf_def, expandLaurent_tprod M hM (multipliable_one_sub_mul_pow a hq),
    qPochhammerInf_def]
  congr 1; ext k; simp

end QPochhammerInf

/-! ### Ramanujan's General Theta Series `ramanujanTheta` -/

section RamanujanTheta
variable {K : Type*} [Field K]

/-- Ramanujan's general two-variable theta series
$f(a, b) = \sum_{n \in \mathbb{Z}} a^{n(n + 1)/2} b^{n(n - 1)/2}$ over `K⸨X⸩`. -/
noncomputable def ramanujanTheta (a b : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℤ, a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)

/-- Explicit series unfolding of `LaurentSeries.ramanujanTheta`. -/
theorem ramanujanTheta_def (a b : K⸨X⸩) :
    ramanujanTheta a b = ∑' n : ℤ, a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) := by rfl

private lemma two_dvd_mul_sub_one (n : ℤ) : 2 ∣ n * (n - 1) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · exact ⟨k * (2 * k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

private lemma two_dvd_mul_add_one (n : ℤ) : 2 ∣ n * (n + 1) := by
  simpa [mul_comm, add_sub_cancel_right] using two_dvd_mul_sub_one (n + 1)

private lemma int_tri_pos_ofNat (m : ℕ) :
    (m : ℤ) * ((m : ℤ) + 1) / 2 = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
  have htZ : (m : ℤ) * ((m : ℤ) + 1) = 2 * (t : ℤ) := by exact_mod_cast ht
  rw [ht, htZ]; omega

private lemma int_tri_neg_ofNat (m : ℕ) :
    (m : ℤ) * ((m : ℤ) - 1) / 2 = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
  cases m with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k, ← int_tri_pos_ofNat k]
    congr 1; push_cast; ring

private lemma int_tri_diff (n : ℤ) : n * (n + 1) / 2 - n * (n - 1) / 2 = n := by
  linarith [Int.ediv_mul_cancel (two_dvd_mul_add_one n),
    Int.ediv_mul_cancel (two_dvd_mul_sub_one n)]

private lemma tsum_equiv_sum {α β γ : Type*} (e : α ⊕ β ≃ γ) {f : γ → K⸨X⸩} (hf : Summable f) :
    ∑' c : γ, f c = (∑' a : α, f (e (Sum.inl a))) + ∑' b : β, f (e (Sum.inr b)) := by
  have hinl : Summable (f ∘ e ∘ Sum.inl) := hf.comp_injective (e.injective.comp Sum.inl_injective)
  have hinr : Summable (f ∘ e ∘ Sum.inr) := hf.comp_injective (e.injective.comp Sum.inr_injective)
  rw [← e.tsum_eq f]
  exact (hinl.hasSum.sum hinr.hasSum).tsum_eq

/-- Exact termwise agreement between `ramanujanTheta` summands and `QAnalogue.jacobiTerm`. -/
theorem ramanujanTheta_term_eq_jacobiTerm (a b : K⸨X⸩) (n : ℤ) :
    a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) = QAnalogue.jacobiTerm a b n := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, int_tri_pos_ofNat, int_tri_neg_ofNat, zpow_natCast, zpow_natCast,
      QAnalogue.jacobiTerm_natCast]
  | negSucc m =>
    have h1 : Int.negSucc m * (Int.negSucc m + 1) = (m : ℤ) * ((m : ℤ) + 1) := by
      rw [Int.negSucc_eq]; ring
    have h2 : Int.negSucc m * (Int.negSucc m - 1) =
        ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [h1, h2, int_tri_pos_ofNat m, int_tri_pos_ofNat (m + 1), zpow_natCast, zpow_natCast,
      QAnalogue.jacobiTerm_negSucc]

/-- Bridge rewriting `ramanujanTheta a b` as the `tsum` of `QAnalogue.jacobiTerm a b`. -/
theorem ramanujanTheta_eq_tsum_jacobiTerm (a b : K⸨X⸩) :
    ramanujanTheta a b = ∑' n : ℤ, QAnalogue.jacobiTerm a b n := by
  simp_rw [ramanujanTheta_def, ramanujanTheta_term_eq_jacobiTerm]

private lemma tendsto_pow_mul_pow_tri_zero {u Q : K⸨X⸩} (hQ : Valued.v Q < 1) :
    Tendsto (fun m : ℕ ↦ u ^ m * Q ^ (m * (m - 1) / 2)) atTop (𝓝 0) := by
  have hQ' : Valued.v Q ≤ WithZero.exp (-1 : ℤ) :=
    valuation_lt_one_iff_le_ofAdd_neg_one.mp hQ
  refine tendsto_zero_of_valuation_lt fun c hc ↦ ?_
  obtain ⟨d, rfl⟩ := exists_exp_eq hc
  rcases eq_or_ne u 0 with rfl | hu
  · refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    rw [zero_pow (Nat.ne_zero_of_lt hm), zero_mul, Valuation.map_zero]
    exact WithZero.zero_lt_coe _
  · obtain ⟨r, hu_eq⟩ := exists_exp_eq ((Valuation.ne_zero_iff Valued.v).mpr hu)
    let B : ℕ := 2 * (r.natAbs + d.natAbs + 2)
    refine eventually_atTop.mpr ⟨B + 1, fun m hm ↦ ?_⟩
    have hm_tri : r * (m : ℤ) - ((m * (m - 1) / 2 : ℕ) : ℤ) < d := by
      rw [← int_tri_neg_ofNat m]
      have hev := Int.ediv_mul_cancel (two_dvd_mul_sub_one (m : ℤ))
      have hsub : 2 * r + 2 ≤ (m : ℤ) - 1 := by omega
      have hprod : 2 * (r * (m : ℤ)) + 2 * (m : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) :=
        calc
          2 * (r * (m : ℤ)) + 2 * (m : ℤ) = (m : ℤ) * (2 * r + 2) := by ring
          _ ≤ (m : ℤ) * ((m : ℤ) - 1) := mul_le_mul_of_nonneg_left hsub (by omega)
      linarith [(by omega : -(d.natAbs : ℤ) ≤ d), (by omega : 2 * (d.natAbs : ℤ) < m),
        (by omega : (0 : ℤ) ≤ d.natAbs)]
    have hval_le :
        Valued.v (u ^ m * Q ^ (m * (m - 1) / 2)) ≤
          WithZero.exp (r * (m : ℤ) - ((m * (m - 1) / 2 : ℕ) : ℤ)) := by
      rw [map_mul, map_pow, hu_eq, map_pow, ← WithZero.exp_nsmul, nsmul_eq_mul,
        mul_comm (m : ℤ) r]
      calc
        WithZero.exp (r * m) * Valued.v Q ^ (m * (m - 1) / 2)
          ≤ WithZero.exp (r * m) * WithZero.exp (-1 : ℤ) ^ (m * (m - 1) / 2) :=
            mul_le_mul_right (pow_le_pow_left' hQ' _) _
        _ = WithZero.exp (r * m - ((m * (m - 1) / 2 : ℕ) : ℤ)) := by
            rw [← WithZero.exp_nsmul, smul_neg, nsmul_one, ← WithZero.exp_add, sub_eq_add_neg]
    exact lt_of_le_of_lt hval_le (WithZero.exp_lt_exp.mpr hm_tri)

/-- When `Valued.v (a * b) < 1`, the bilateral series defining `ramanujanTheta a b` is
unconditionally summable in `K⸨X⸩`. -/
theorem summable_ramanujanTheta_term {a b : K⸨X⸩} (hab : Valued.v (a * b) < 1) :
    Summable fun n : ℤ ↦ a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) := by
  simp_rw [ramanujanTheta_term_eq_jacobiTerm]
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  have hpos := tendsto_pow_mul_pow_tri_zero (u := a) hab
  have hneg := tendsto_pow_mul_pow_tri_zero (u := b) hab
  rw [tendsto_def]
  intro U hU
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpos hU)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hneg hU)
  let N : ℕ := max N₁ N₂
  rw [Filter.mem_cofinite]
  refine (Set.finite_Icc (-(N : ℤ)) N).subset fun k hk ↦ ?_
  by_contra hnotIcc
  have hgt : N < k.natAbs := by rw [Set.mem_Icc] at hnotIcc; omega
  apply hk
  rw [Set.mem_preimage, QAnalogue.jacobiTerm_eq_mul_pow]
  split_ifs with hk0
  · exact hN₁ k.toNat (by omega)
  · exact hN₂ k.natAbs (by omega)

/-- Sharp boundary divergence: when `a * b = 1`, the bilateral series defining
`ramanujanTheta a b` is not summable in `K⸨X⸩`. -/
theorem not_summable_ramanujanTheta_term_of_mul_eq_one {a b : K⸨X⸩} (hab : a * b = 1) :
    ¬ Summable fun n : ℤ ↦ a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  have hterm : ∀ n : ℤ, a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) = a ^ n := fun n ↦ by
    rw [hb, inv_zpow, ← zpow_neg, ← zpow_add₀ ha, ← sub_eq_add_neg, int_tri_diff]
  intro hsum
  have htend :
      ∀ᶠ n : ℤ in cofinite, Valued.v (a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)) < 1 :=
    hsum.tendsto_cofinite_zero.eventually (nhds_zero_ball_mem one_ne_zero)
  rw [eventually_cofinite] at htend
  rcases le_or_gt (1 : ℤᵐ⁰) (Valued.v a) with hge1 | hlt1
  · refine Set.infinite_univ.not_finite ((htend.preimage Nat.cast_injective.injOn).subset ?_)
    intro m _
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hterm, zpow_natCast, map_pow, not_lt]
    exact one_le_pow₀ hge1
  · have hva0 : Valued.v a ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr ha
    have hinv_ge : (1 : ℤᵐ⁰) ≤ Valued.v a⁻¹ := by
      rw [map_inv₀]; exact (one_le_inv₀ (pos_iff_ne_zero.mpr hva0)).mpr hlt1.le
    have hinj : Function.Injective (fun m : ℕ ↦ -(m : ℤ)) :=
      fun _ _ (h : -(_ : ℤ) = -(_ : ℤ)) ↦ by omega
    refine Set.infinite_univ.not_finite ((htend.preimage hinj.injOn).subset ?_)
    intro m _
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hterm, zpow_neg, zpow_natCast, ← inv_pow,
      map_pow, not_lt]
    exact one_le_pow₀ hinv_ge

/-- Symmetry $f(a, b) = f(b, a)$ under $n \mapsto -n$. -/
theorem ramanujanTheta_comm (a b : K⸨X⸩) : ramanujanTheta a b = ramanujanTheta b a := by
  rw [ramanujanTheta_eq_tsum_jacobiTerm, ramanujanTheta_eq_tsum_jacobiTerm,
    ← (Equiv.neg ℤ).tsum_eq]
  simp_rw [Equiv.neg_apply, QAnalogue.jacobiTerm_neg]

/-- Specialization $f(0, b) = 1 + b$. -/
@[simp] theorem ramanujanTheta_zero_left (b : K⸨X⸩) : ramanujanTheta 0 b = 1 + b := by
  rw [ramanujanTheta_def, tsum_eq_sum (s := {0, -1}) fun n hn ↦ ?_,
    Finset.sum_pair (by decide)]
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hpos : 0 < n * (n + 1) / 2 := by
      rcases lt_or_gt_of_ne hn.1 with hlt | hgt
      · nlinarith [Int.ediv_mul_cancel (two_dvd_mul_add_one n), show n ≤ -2 by omega]
      · nlinarith [Int.ediv_mul_cancel (two_dvd_mul_add_one n), show 1 ≤ n by omega]
    rw [zero_zpow _ hpos.ne', zero_mul]

/-- Specialization $f(a, 0) = 1 + a$. -/
@[simp] theorem ramanujanTheta_zero_right (a : K⸨X⸩) : ramanujanTheta a 0 = 1 + a := by
  rw [ramanujanTheta_comm, ramanujanTheta_zero_left]

/-- Vanishing $f(-1, b) = 0$ for `Valued.v b < 1`. -/
@[simp] theorem ramanujanTheta_neg_one_left {b : K⸨X⸩} (hb : Valued.v b < 1) :
    ramanujanTheta (-1) b = 0 := by
  have hsum : Summable fun n : ℤ ↦ (-1 : K⸨X⸩) ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) :=
    summable_ramanujanTheta_term (by simpa using hb)
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k : ℕ ↦ (k : ℤ) + 1) (fun k : ℕ ↦ -(k : ℤ))
      invFun := fun n ↦ if 1 ≤ n then Sum.inl (n - 1).toNat else Sum.inr (-n).toNat
      left_inv := by rintro (k | k) <;> simp; omega
      right_inv := fun n ↦ by by_cases h : 1 ≤ n <;> simp [h] <;> omega }
  have hinl : Summable fun k : ℕ ↦
      (-1 : K⸨X⸩) ^ (e (Sum.inl k) * (e (Sum.inl k) + 1) / 2) *
        b ^ (e (Sum.inl k) * (e (Sum.inl k) - 1) / 2) :=
    hsum.comp_injective (e.injective.comp Sum.inl_injective)
  have hinr : Summable fun k : ℕ ↦
      (-1 : K⸨X⸩) ^ (e (Sum.inr k) * (e (Sum.inr k) + 1) / 2) *
        b ^ (e (Sum.inr k) * (e (Sum.inr k) - 1) / 2) :=
    hsum.comp_injective (e.injective.comp Sum.inr_injective)
  rw [ramanujanTheta_def, tsum_equiv_sum e hsum, ← hinl.tsum_add hinr]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  have hb_exp : ((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) / 2 = (-(k : ℤ)) * (-(k : ℤ) - 1) / 2 := by
    congr 1; ring
  have hodd : ((k : ℤ) + 1) * ((k : ℤ) + 1 + 1) / 2 =
      (-(k : ℤ)) * (-(k : ℤ) + 1) / 2 + (2 * (k : ℤ) + 1) := by
    linarith [Int.ediv_mul_cancel (two_dvd_mul_add_one ((k : ℤ) + 1)),
      Int.ediv_mul_cancel (two_dvd_mul_add_one (-(k : ℤ)))]
  have hneg1 : (-1 : K⸨X⸩) ^ (2 * (k : ℤ) + 1) = -1 := by
    rw [zpow_add₀ (by simp), zpow_one, zpow_mul]; simp
  rw [hb_exp, hodd, zpow_add₀ (by simp), hneg1]; ring

/-- Vanishing $f(a, -1) = 0$ for `Valued.v a < 1`. -/
@[simp] theorem ramanujanTheta_neg_one_right {a : K⸨X⸩} (ha : Valued.v a < 1) :
    ramanujanTheta a (-1) = 0 := by
  rw [ramanujanTheta_comm, ramanujanTheta_neg_one_left ha]

/-- Symmetric functional equation $a \, f(a^2 b, a^{-1}) = f(a, b)$ under index shift. -/
theorem mul_ramanujanTheta_mul_inv {a b : K⸨X⸩} (ha : a ≠ 0) (hab : Valued.v (a * b) < 1) :
    a * ramanujanTheta (a ^ 2 * b) a⁻¹ = ramanujanTheta a b := by
  have hab' : Valued.v ((a ^ 2 * b) * a⁻¹) < 1 := by
    rwa [sq, mul_assoc a a b, mul_comm a b, ← mul_assoc a b a, mul_assoc (a * b) a a⁻¹,
      mul_inv_cancel₀ ha, mul_one]
  have hsum := (summable_ramanujanTheta_term hab').hasSum.mul_left a
  rw [← (Equiv.subRight (1 : ℤ)).hasSum_iff] at hsum
  refine hsum.tsum_eq.symm.trans (tsum_congr fun m ↦ ?_)
  simp only [Function.comp_apply, Equiv.subRight_apply]
  have hb_exp : (m - 1) * (m - 1 + 1) / 2 = m * (m - 1) / 2 := by congr 1; ring
  have ha_exp :
      1 + 2 * (m * (m - 1) / 2) - (m - 1) * (m - 1 - 1) / 2 = m * (m + 1) / 2 := by
    linarith [Int.ediv_mul_cancel (two_dvd_mul_sub_one m),
      Int.ediv_mul_cancel (two_dvd_mul_sub_one (m - 1)),
      Int.ediv_mul_cancel (two_dvd_mul_add_one m)]
  rw [hb_exp, mul_zpow, ← zpow_natCast a 2, ← zpow_mul, inv_zpow, ← zpow_neg,
    show a * (a ^ (((2 : ℕ) : ℤ) * (m * (m - 1) / 2)) * b ^ (m * (m - 1) / 2) *
      a ^ (-((m - 1) * (m - 1 - 1) / 2))) =
      (a ^ (1 : ℤ) * a ^ (2 * (m * (m - 1) / 2)) * a ^ (-((m - 1) * (m - 1 - 1) / 2))) *
      b ^ (m * (m - 1) / 2) by simp; ring,
    ← zpow_add₀ ha, ← zpow_add₀ ha, ← sub_eq_add_neg, ha_exp]

/-- Shifted functional equation $f(a^2 b, a^{-1}) = a^{-1} f(b, a)$ for `a ≠ 0` and
`Valued.v (a * b) < 1`. -/
theorem ramanujanTheta_shift {a b : K⸨X⸩} (ha : a ≠ 0) (hab : Valued.v (a * b) < 1) :
    ramanujanTheta (a ^ 2 * b) a⁻¹ = a⁻¹ * ramanujanTheta b a := by
  rw [ramanujanTheta_comm b a, ← mul_ramanujanTheta_mul_inv ha hab, inv_mul_cancel_left₀ ha]

/-- `expandLaurent M hM` commutes with `ramanujanTheta` when `Valued.v (a * b) < 1`. -/
theorem expandLaurent_ramanujanTheta (M : ℕ) (hM : M ≠ 0) {a b : K⸨X⸩}
    (hab : Valued.v (a * b) < 1) :
    expandLaurent M hM (ramanujanTheta a b) =
      ramanujanTheta (expandLaurent M hM a) (expandLaurent M hM b) := by
  rw [ramanujanTheta_def, expandLaurent_tsum M hM (summable_ramanujanTheta_term hab),
    ramanujanTheta_def]
  congr 1; ext n; simp

end RamanujanTheta

/-! ### Jacobi's Triple Product Identity -/

section JacobiTripleProduct
variable {K : Type*} [Field K]

private lemma valuation_qPochhammer_self_eq_one {Q : K⸨X⸩} (hQ : Valued.v Q < 1) (m : ℕ) :
    Valued.v (QAnalogue.qPochhammer Q Q m) = 1 := by
  rw [QAnalogue.qPochhammer_def]
  refine valuation_prod_one_sub_eq_one (fun k ↦ ?_) (Finset.range m)
  rw [← pow_succ', map_pow]
  exact pow_lt_one₀ zero_le hQ (Nat.succ_ne_zero k)

private lemma valuation_qBinom_eq_one {Q : K⸨X⸩} (hQ : Valued.v Q < 1) {n j : ℕ} (hj : j ≤ n) :
    Valued.v (QAnalogue.qBinom Q n j) = 1 := by
  have h := congr_arg (Valued.v : K⸨X⸩ → ℤᵐ⁰)
    (QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer Q hj)
  simpa [valuation_qPochhammer_self_eq_one hQ] using h

private lemma valuation_qPochhammer_self_sub_le {Q : K⸨X⸩} (hQ : Valued.v Q < 1) {M m : ℕ}
    (hMm : M ≤ m) :
    Valued.v (QAnalogue.qPochhammer Q Q m - QAnalogue.qPochhammer Q Q M) ≤
      WithZero.exp (-((M + 1 : ℕ) : ℤ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMm
  rw [QAnalogue.qPochhammer_add, ← mul_sub_one, map_mul, valuation_qPochhammer_self_eq_one hQ M,
    one_mul, ← pow_succ', QAnalogue.qPochhammer_def]
  have hQM : Valued.v (Q ^ (M + 1)) ≤ WithZero.exp (-((M + 1 : ℕ) : ℤ)) := by
    calc
      Valued.v (Q ^ (M + 1)) = Valued.v Q ^ (M + 1) := map_pow _ Q (M + 1)
      _ ≤ WithZero.exp (-1 : ℤ) ^ (M + 1) :=
          pow_le_pow_left' (valuation_lt_one_iff_le_ofAdd_neg_one.mp hQ) (M + 1)
      _ = WithZero.exp (-((M + 1 : ℕ) : ℤ)) := by rw [← WithZero.exp_nsmul, smul_neg, nsmul_one]
  refine valuation_prod_one_sub_sub_one_le (fun k ↦ ?_) (Finset.range d) fun k _ ↦ ?_
  · rw [← pow_add, map_pow]
    exact pow_lt_one₀ zero_le hQ (by omega)
  · rw [map_mul, map_pow _ Q k]
    exact (mul_le_mul_right (pow_le_one₀ zero_le hQ.le) _).trans (by rw [mul_one]; exact hQM)

private lemma valuation_qPochhammer_mul_qBinom_sub_one_le {Q : K⸨X⸩} (hQ : Valued.v Q < 1)
    {M N j : ℕ} (hMN : M ≤ N) (hMj : M ≤ j) (hMj' : M ≤ 2 * N - j) (hj : j ≤ 2 * N) :
    Valued.v (QAnalogue.qPochhammer Q Q N * QAnalogue.qBinom Q (2 * N) j - 1) ≤
      WithZero.exp (-((M + 1 : ℕ) : ℤ)) := by
  have hmul :
      (QAnalogue.qPochhammer Q Q j * QAnalogue.qPochhammer Q Q (2 * N - j)) *
          (QAnalogue.qPochhammer Q Q N * QAnalogue.qBinom Q (2 * N) j - 1) =
        QAnalogue.qPochhammer Q Q N * QAnalogue.qPochhammer Q Q (2 * N) -
          QAnalogue.qPochhammer Q Q j * QAnalogue.qPochhammer Q Q (2 * N - j) := by
    rw [mul_sub, mul_one]; congr 1
    rw [← QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer Q hj]; ring
  have hval_eq :
      Valued.v (QAnalogue.qPochhammer Q Q N * QAnalogue.qBinom Q (2 * N) j - 1) =
        Valued.v (QAnalogue.qPochhammer Q Q N * QAnalogue.qPochhammer Q Q (2 * N) -
          QAnalogue.qPochhammer Q Q j * QAnalogue.qPochhammer Q Q (2 * N - j)) := by
    rw [← hmul, map_mul, map_mul, valuation_qPochhammer_self_eq_one hQ j,
      valuation_qPochhammer_self_eq_one hQ (2 * N - j), mul_one, one_mul]
  rw [hval_eq]
  set P := QAnalogue.qPochhammer Q Q M
  rw [show QAnalogue.qPochhammer Q Q N * QAnalogue.qPochhammer Q Q (2 * N) -
        QAnalogue.qPochhammer Q Q j * QAnalogue.qPochhammer Q Q (2 * N - j) =
      ((QAnalogue.qPochhammer Q Q N - P) * QAnalogue.qPochhammer Q Q (2 * N) +
        P * (QAnalogue.qPochhammer Q Q (2 * N) - P)) -
      ((QAnalogue.qPochhammer Q Q j - P) * QAnalogue.qPochhammer Q Q (2 * N - j) +
        P * (QAnalogue.qPochhammer Q Q (2 * N - j) - P)) by ring]
  refine (Valuation.map_sub _ _ _).trans (max_le
    ((Valuation.map_add _ _ _).trans (max_le ?_ ?_))
    ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)))
  · rw [map_mul, valuation_qPochhammer_self_eq_one hQ (2 * N), mul_one]
    exact valuation_qPochhammer_self_sub_le hQ hMN
  · rw [map_mul, valuation_qPochhammer_self_eq_one hQ M, one_mul]
    exact valuation_qPochhammer_self_sub_le hQ (by omega : M ≤ 2 * N)
  · rw [map_mul, valuation_qPochhammer_self_eq_one hQ (2 * N - j), mul_one]
    exact valuation_qPochhammer_self_sub_le hQ hMj
  · rw [map_mul, valuation_qPochhammer_self_eq_one hQ M, one_mul]
    exact valuation_qPochhammer_self_sub_le hQ hMj'

private lemma tendsto_sum_Icc_of_hasSum {f : ℤ → K⸨X⸩} {S : K⸨X⸩} (hf : HasSum f S) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) atTop (𝓝 S) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (hf hU)
  refine eventually_atTop.mpr ⟨S₀.sup Int.natAbs, fun N hN ↦
    hS₀ (Finset.Icc (-(N : ℤ)) N) fun k hk ↦ ?_⟩
  have hle : k.natAbs ≤ N := (Finset.le_sup hk).trans hN
  rw [Finset.mem_Icc]; omega

/-- **Jacobi's Triple Product Identity** in `K⸨X⸩`: for `Valued.v (a * b) < 1`,
$f(a, b) = (-a; a b)_\infty (-b; a b)_\infty (a b; a b)_\infty$. -/
theorem ramanujanTheta_eq_qPochhammerInf_mul {a b : K⸨X⸩} (hab : Valued.v (a * b) < 1) :
    ramanujanTheta a b =
      qPochhammerInf (-a) (a * b) * qPochhammerInf (-b) (a * b) *
        qPochhammerInf (a * b) (a * b) := by
  set Q : K⸨X⸩ := a * b
  let P : ℕ → K⸨X⸩ := fun N ↦
    (∏ i ∈ Finset.range N, (1 + a * Q ^ i)) *
      (∏ i ∈ Finset.range N, (1 + b * Q ^ i)) * QAnalogue.qPochhammer Q Q N
  let T : ℕ → K⸨X⸩ := fun N ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, QAnalogue.jacobiTerm a b k
  have hP_prod :
      Tendsto P atTop
        (𝓝 (qPochhammerInf (-a) Q * qPochhammerInf (-b) Q * qPochhammerInf Q Q)) := by
    have hA : Tendsto (fun N ↦ ∏ i ∈ Finset.range N, (1 + a * Q ^ i)) atTop
        (𝓝 (qPochhammerInf (-a) Q)) := by
      simpa only [neg_mul, sub_neg_eq_add, qPochhammerInf_def] using
        (multipliable_one_sub_mul_pow (-a) hab).hasProd.tendsto_prod_nat
    have hB : Tendsto (fun N ↦ ∏ i ∈ Finset.range N, (1 + b * Q ^ i)) atTop
        (𝓝 (qPochhammerInf (-b) Q)) := by
      simpa only [neg_mul, sub_neg_eq_add, qPochhammerInf_def] using
        (multipliable_one_sub_mul_pow (-b) hab).hasProd.tendsto_prod_nat
    have hC : Tendsto (fun N ↦ QAnalogue.qPochhammer Q Q N) atTop
        (𝓝 (qPochhammerInf Q Q)) := by
      simpa only [QAnalogue.qPochhammer_def, qPochhammerInf_def] using
        (multipliable_one_sub_mul_pow Q hab).hasProd.tendsto_prod_nat
    exact (hA.mul hB).mul hC
  have hsum_jt : Summable (QAnalogue.jacobiTerm a b) :=
    (summable_ramanujanTheta_term hab).congr (ramanujanTheta_term_eq_jacobiTerm a b)
  have hT_lim : Tendsto T atTop (𝓝 (ramanujanTheta a b)) := by
    rw [ramanujanTheta_eq_tsum_jacobiTerm]
    exact tendsto_sum_Icc_of_hasSum hsum_jt.hasSum
  have hdiff_zero : Tendsto (fun N ↦ P N - T N) atTop (𝓝 0) := by
    have hfin1 : {k : ℤ | ¬ Valued.v (QAnalogue.jacobiTerm a b k) < 1}.Finite := by
      have hev : ∀ᶠ k in cofinite, Valued.v (QAnalogue.jacobiTerm a b k) < 1 :=
        hsum_jt.tendsto_cofinite_zero.eventually (nhds_zero_ball_mem one_ne_zero)
      rwa [eventually_cofinite] at hev
    classical
    let vJT : ℤ → ℤᵐ⁰ := fun k ↦ Valued.v (QAnalogue.jacobiTerm a b k)
    let B : ℤᵐ⁰ := 1 ⊔ hfin1.toFinset.sup vJT
    have hB_bound : ∀ k : ℤ, Valued.v (QAnalogue.jacobiTerm a b k) ≤ B := fun k ↦ by
      by_cases hk : Valued.v (QAnalogue.jacobiTerm a b k) < 1
      · exact hk.le.trans le_sup_left
      · exact (Finset.le_sup (f := vJT) (hfin1.mem_toFinset.mpr hk)).trans le_sup_right
    obtain ⟨bExp, hB_eq⟩ := exists_exp_eq (c := B)
      (ne_of_gt (lt_of_lt_of_le zero_lt_one le_sup_left))
    refine tendsto_zero_of_valuation_lt fun c hc ↦ ?_
    obtain ⟨d, rfl⟩ := exists_exp_eq hc
    let c₀ : ℤᵐ⁰ := WithZero.exp (d - 1)
    have hc₀_lt : c₀ < WithZero.exp d := by rw [WithZero.exp_lt_exp]; omega
    have hfin_c : {k : ℤ | ¬ Valued.v (QAnalogue.jacobiTerm a b k) < c₀}.Finite := by
      have hev : ∀ᶠ k in cofinite, Valued.v (QAnalogue.jacobiTerm a b k) < c₀ :=
        hsum_jt.tendsto_cofinite_zero.eventually (nhds_zero_ball_mem WithZero.coe_ne_zero)
      rwa [eventually_cofinite] at hev
    let K₀ : ℕ := hfin_c.toFinset.sup Int.natAbs
    let M : ℕ := (bExp - d + 1).toNat
    refine eventually_atTop.mpr ⟨K₀ + M, fun N hN ↦ ?_⟩
    have hP_eq :
        P N - T N =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (QAnalogue.qPochhammer Q Q N * QAnalogue.qBinom Q (2 * N) (N + k).toNat - 1) *
              QAnalogue.jacobiTerm a b k := by
      dsimp only [P, T]
      rw [← Finset.prod_mul_distrib, QAnalogue.prod_one_add_mul_one_add_eq_sum_Icc,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hP_eq]
    refine lt_of_le_of_lt (Valuation.map_sum_le _ fun k hk ↦ ?_) hc₀_lt
    rw [Finset.mem_Icc] at hk
    set j : ℕ := (N + k).toNat
    have hj_le : j ≤ 2 * N := by omega
    by_cases hkK : k.natAbs ≤ K₀
    · have hcoeff := valuation_qPochhammer_mul_qBinom_sub_one_le hab
        (M := M) (by omega) (by omega) (by omega) hj_le
      rw [map_mul]
      calc
        Valued.v (QAnalogue.qPochhammer Q Q N * QAnalogue.qBinom Q (2 * N) j - 1) *
            Valued.v (QAnalogue.jacobiTerm a b k)
          ≤ WithZero.exp (-((M + 1 : ℕ) : ℤ)) * B := mul_le_mul' hcoeff (hB_bound k)
        _ = WithZero.exp (-((M + 1 : ℕ) : ℤ) + bExp) := by rw [hB_eq, WithZero.exp_add]
        _ ≤ c₀ := by rw [WithZero.exp_le_exp]; omega
    · have hk_lt : Valued.v (QAnalogue.jacobiTerm a b k) < c₀ := by
        by_contra hnot; exact hkK (Finset.le_sup (hfin_c.mem_toFinset.mpr hnot))
      have hcoeff1 :
          Valued.v (QAnalogue.qPochhammer Q Q N * QAnalogue.qBinom Q (2 * N) j - 1) ≤ 1 := by
        refine (Valuation.map_sub _ _ _).trans (max_le ?_ (by simp))
        rw [map_mul, valuation_qPochhammer_self_eq_one hab N,
          valuation_qBinom_eq_one hab hj_le, mul_one]
      rw [map_mul]
      exact (mul_le_mul' hcoeff1 hk_lt.le).trans (by simp)
  have hP_theta : Tendsto P atTop (𝓝 (ramanujanTheta a b)) := by
    have hadd := hdiff_zero.add hT_lim; rw [zero_add] at hadd
    exact hadd.congr fun N ↦ sub_add_cancel (P N) (T N)
  exact tendsto_nhds_unique hP_theta hP_prod

/-- Non-vanishing of `ramanujanTheta a b` whenever `Valued.v (a * b) < 1` and neither `-a` nor
`-b` is a non-positive power of `a * b`. -/
theorem ramanujanTheta_ne_zero {a b : K⸨X⸩} (hab : Valued.v (a * b) < 1)
    (ha : ∀ k : ℕ, (-a) * (a * b) ^ k ≠ 1)
    (hb : ∀ k : ℕ, (-b) * (a * b) ^ k ≠ 1) : ramanujanTheta a b ≠ 0 := by
  rw [ramanujanTheta_eq_qPochhammerInf_mul hab]
  refine mul_ne_zero (mul_ne_zero (qPochhammerInf_ne_zero hab ha) (qPochhammerInf_ne_zero hab hb))
    (qPochhammerInf_ne_zero hab fun k hk ↦ ?_)
  have hv : Valued.v ((a * b) * (a * b) ^ k) < 1 := by
    rw [← pow_succ', map_pow]; exact pow_lt_one₀ zero_le hab (Nat.succ_ne_zero k)
  rw [hk, Valuation.map_one] at hv
  exact lt_irrefl _ hv

end JacobiTripleProduct

/-! ### Watson's Quintuple Product Identity -/

section QuintupleProduct
variable {K : Type*} [Field K]

private lemma two_dvd_pent_minus (n : ℤ) : 2 ∣ n * (3 * n - 1) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · exact ⟨k * (6 * k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩

private lemma two_dvd_pent_plus (n : ℤ) : 2 ∣ n * (3 * n + 1) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · exact ⟨k * (6 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

private lemma pent_minus_eq' (n : ℤ) : 3 * (n * (n - 1) / 2) + n = n * (3 * n - 1) / 2 := by
  linarith [Int.ediv_mul_cancel (two_dvd_mul_sub_one n),
    Int.ediv_mul_cancel (two_dvd_pent_minus n)]

private lemma pent_plus_eq' (n : ℤ) : 3 * (n * (n - 1) / 2) + 2 * n = n * (3 * n + 1) / 2 := by
  linarith [Int.ediv_mul_cancel (two_dvd_mul_sub_one n),
    Int.ediv_mul_cancel (two_dvd_pent_plus n)]

private lemma theta_term_of_mul_eq {a b w : K⸨X⸩} (ha : a ≠ 0) (hab : a * b = w) (n : ℤ) :
    a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) = w ^ (n * (n - 1) / 2) * a ^ n := by
  have hb : b = w * a⁻¹ := by rw [← hab, mul_comm a b, mul_assoc, mul_inv_cancel₀ ha, mul_one]
  rw [hb, mul_zpow, inv_zpow, ← zpow_neg, mul_comm (w ^ _), ← mul_assoc, ← zpow_add₀ ha,
    ← sub_eq_add_neg, int_tri_diff, mul_comm]

/-- **Watson's Quintuple Product Identity** in theta-series form over `K⸨X⸩`: for `Valued.v Q < 1`
and `x ≠ 0`,
$f(-x^2, -Q/x^2) f(-Q, -Q^2) =
  f(-x, -Q/x) \bigl(f(-Q x^3, -Q^2/x^3) + x \, f(-Q^2 x^3, -Q/x^3)\bigr)$. -/
theorem ramanujanTheta_quintuple_product {Q x : K⸨X⸩} (hQ : Valued.v Q < 1) (hx : x ≠ 0) :
    ramanujanTheta (-x ^ 2) (-Q / x ^ 2) * ramanujanTheta (-Q) (-Q ^ 2) =
      ramanujanTheta (-x) (-Q / x) *
        (ramanujanTheta (-Q * x ^ 3) (-Q ^ 2 / x ^ 3) +
          x * ramanujanTheta (-Q ^ 2 * x ^ 3) (-Q / x ^ 3)) := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp; ring
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hQ3 : Valued.v (Q ^ 3) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hQ (by decide)
  have hp1 : (-x ^ 2) * (-Q / x ^ 2) = Q := by field_simp [hx2]
  have hp2 : (-Q) * (-Q ^ 2) = Q ^ 3 := by ring
  have hp3 : (-x) * (-Q / x) = Q := by field_simp [hx]
  have hp4 : (-Q * x ^ 3) * (-Q ^ 2 / x ^ 3) = Q ^ 3 := by field_simp [hx3]
  have hp5 : (-Q ^ 2 * x ^ 3) * (-Q / x ^ 3) = Q ^ 3 := by field_simp [hx3]
  have hsL1 := summable_ramanujanTheta_term (hp1.symm ▸ hQ)
  have hsL2 := summable_ramanujanTheta_term (hp2.symm ▸ hQ3)
  have hsR0 := summable_ramanujanTheta_term (hp3.symm ▸ hQ)
  have hsR1 := summable_ramanujanTheta_term (hp4.symm ▸ hQ3)
  have hsR2 := (summable_ramanujanTheta_term (hp5.symm ▸ hQ3)).mul_left x
  let L : ℤ × ℤ → K⸨X⸩ := fun p ↦
    (-1 : K⸨X⸩) ^ (p.1 + p.2) *
      Q ^ (p.1 * (p.1 - 1) / 2 + p.2 * (3 * p.2 - 1) / 2) * x ^ (2 * p.1)
  let R₁ : ℤ × ℤ → K⸨X⸩ := fun p ↦
    (-1 : K⸨X⸩) ^ (p.1 + p.2) *
      Q ^ (p.1 * (p.1 - 1) / 2 + p.2 * (3 * p.2 - 1) / 2) * x ^ (p.1 + 3 * p.2)
  let R₂ : ℤ × ℤ → K⸨X⸩ := fun p ↦
    (-1 : K⸨X⸩) ^ (p.1 + p.2) *
      Q ^ (p.1 * (p.1 - 1) / 2 + p.2 * (3 * p.2 + 1) / 2) * x ^ (p.1 + 3 * p.2 + 1)
  have hL_eq : ∀ p : ℤ × ℤ,
      ((-x ^ 2) ^ (p.1 * (p.1 + 1) / 2) * (-Q / x ^ 2) ^ (p.1 * (p.1 - 1) / 2)) *
        ((-Q) ^ (p.2 * (p.2 + 1) / 2) * (-Q ^ 2) ^ (p.2 * (p.2 - 1) / 2)) = L p := fun p ↦ by
    rw [theta_term_of_mul_eq (neg_ne_zero.mpr hx2) hp1,
      theta_term_of_mul_eq (neg_ne_zero.mpr hQ0) hp2, neg_eq_neg_one_mul (x ^ 2),
      neg_eq_neg_one_mul Q, mul_zpow, mul_zpow, ← zpow_natCast x 2, ← zpow_mul,
      ← zpow_natCast Q 3, ← zpow_mul]
    dsimp only [L]
    rw [zpow_add₀ (by simp), zpow_add₀ hQ0, ← pent_minus_eq' p.2, zpow_add₀ hQ0]; push_cast; ring
  have hR1_eq : ∀ p : ℤ × ℤ,
      ((-x) ^ (p.1 * (p.1 + 1) / 2) * (-Q / x) ^ (p.1 * (p.1 - 1) / 2)) *
        ((-Q * x ^ 3) ^ (p.2 * (p.2 + 1) / 2) * (-Q ^ 2 / x ^ 3) ^ (p.2 * (p.2 - 1) / 2)) =
        R₁ p := fun p ↦ by
    rw [theta_term_of_mul_eq (neg_ne_zero.mpr hx) hp3,
      theta_term_of_mul_eq (mul_ne_zero (neg_ne_zero.mpr hQ0) hx3) hp4,
      show -Q * x ^ 3 = (-1 : K⸨X⸩) * Q * x ^ 3 by ring, neg_eq_neg_one_mul x,
      mul_zpow, mul_zpow, mul_zpow, ← zpow_natCast x 3, ← zpow_mul, ← zpow_natCast Q 3,
      ← zpow_mul]
    dsimp only [R₁]
    rw [zpow_add₀ (by simp), zpow_add₀ hQ0, zpow_add₀ hx, ← pent_minus_eq' p.2, zpow_add₀ hQ0]
    push_cast; ring
  have hR2_eq : ∀ p : ℤ × ℤ,
      ((-x) ^ (p.1 * (p.1 + 1) / 2) * (-Q / x) ^ (p.1 * (p.1 - 1) / 2)) *
        (x * ((-Q ^ 2 * x ^ 3) ^ (p.2 * (p.2 + 1) / 2) * (-Q / x ^ 3) ^ (p.2 * (p.2 - 1) / 2))) =
        R₂ p := fun p ↦ by
    rw [theta_term_of_mul_eq (neg_ne_zero.mpr hx) hp3,
      theta_term_of_mul_eq (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hQ0)) hx3) hp5,
      show -Q ^ 2 * x ^ 3 = (-1 : K⸨X⸩) * Q ^ 2 * x ^ 3 by ring, neg_eq_neg_one_mul x,
      mul_zpow, mul_zpow, mul_zpow, ← zpow_natCast x 3, ← zpow_mul, ← zpow_natCast Q 2,
      ← zpow_mul, ← zpow_natCast Q 3, ← zpow_mul]
    dsimp only [R₂]
    rw [zpow_add₀ (by simp), zpow_add₀ hQ0, zpow_add₀ hx, zpow_add₀ hx, zpow_one,
      ← pent_plus_eq' p.2, zpow_add₀ hQ0]
    push_cast; ring
  have hsL : Summable L := (hsL1.mul_of_nonarchimedean hsL2).congr hL_eq
  have hsR₁ : Summable R₁ := (hsR0.mul_of_nonarchimedean hsR1).congr hR1_eq
  have hsR₂ : Summable R₂ := (hsR0.mul_of_nonarchimedean hsR2).congr hR2_eq
  have hLHS :
      ramanujanTheta (-x ^ 2) (-Q / x ^ 2) * ramanujanTheta (-Q) (-Q ^ 2) = ∑' p, L p := by
    rw [ramanujanTheta_def, ramanujanTheta_def, tsum_mul_tsum_of_nonarchimedean hsL1 hsL2]
    exact tsum_congr hL_eq
  have hRHS :
      ramanujanTheta (-x) (-Q / x) *
        (ramanujanTheta (-Q * x ^ 3) (-Q ^ 2 / x ^ 3) +
          x * ramanujanTheta (-Q ^ 2 * x ^ 3) (-Q / x ^ 3)) =
        (∑' p, R₁ p) + ∑' p, R₂ p := by
    rw [mul_add, ramanujanTheta_def (-Q ^ 2 * x ^ 3), ← tsum_mul_left,
      ramanujanTheta_def (-x), ramanujanTheta_def (-Q * x ^ 3),
      tsum_mul_tsum_of_nonarchimedean hsR0 hsR1, tsum_mul_tsum_of_nonarchimedean hsR0 hsR2]
    exact congr_arg₂ (· + ·) (tsum_congr hR1_eq) (tsum_congr hR2_eq)
  rw [hLHS, hRHS]
  let e₁ : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := Sum.elim (fun q ↦ (2 * q.1 - 3 * q.2, q.2)) (fun q ↦ (2 * q.1 + 1 - 3 * q.2, q.2))
      invFun := fun p ↦
        if (p.1 + 3 * p.2) % 2 = 0 then Sum.inl ((p.1 + 3 * p.2) / 2, p.2)
        else Sum.inr ((p.1 + 3 * p.2 - 1) / 2, p.2)
      left_inv := by rintro (⟨m, s⟩ | ⟨m, s⟩) <;> simp
      right_inv := fun ⟨r, s⟩ ↦ by by_cases h : (r + 3 * s) % 2 = 0 <;> simp [h] <;> omega }
  let e₂ : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := Sum.elim (fun q ↦ (2 * q.1 - 1 - 3 * q.2, q.2))
        (fun q ↦ (-q.1 + 3 * q.2, q.1 - q.2))
      invFun := fun p ↦
        if (p.1 + 3 * p.2 + 1) % 2 = 0 then Sum.inl ((p.1 + 3 * p.2 + 1) / 2, p.2)
        else Sum.inr ((p.1 + 3 * p.2) / 2, (p.1 + 3 * p.2) / 2 - p.2)
      left_inv := by
        rintro (⟨m, s⟩ | ⟨m, s⟩)
        · simp
        · have h1 : (-m + 3 * s + 3 * (m - s) + 1) % 2 = 1 := by omega
          have h2 : (-m + 3 * s + 3 * (m - s)) / 2 = m := by omega
          simp [h1, h2]
      right_inv := fun ⟨r, s⟩ ↦ by
        by_cases h : (r + 3 * s + 1) % 2 = 0
        · simp [h]; omega
        · simp only [h, ↓reduceIte, Sum.elim_inr, Prod.mk.injEq]; omega }
  let eL : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := Sum.elim (fun q ↦ (q.1, q.1 - 2 * q.2)) (fun q ↦ (q.1, 2 * q.2 + 1 - q.1))
      invFun := fun p ↦
        if (p.1 - p.2) % 2 = 0 then Sum.inl (p.1, (p.1 - p.2) / 2)
        else Sum.inr (p.1, (p.1 + p.2 - 1) / 2)
      left_inv := by rintro (⟨m, s⟩ | ⟨m, s⟩) <;> simp; omega
      right_inv := fun ⟨m, n⟩ ↦ by by_cases h : (m - n) % 2 = 0 <;> simp [h] <;> omega }
  rw [tsum_equiv_sum eL hsL, tsum_equiv_sum e₁ hsR₁, tsum_equiv_sum e₂ hsR₂]
  have hev1 : ∀ q : ℤ × ℤ, L (eL (Sum.inl q)) = R₁ (e₁ (Sum.inl q)) := fun ⟨m, s⟩ ↦ by
    dsimp only [L, R₁, eL, e₁, Equiv.coe_fn_mk, Sum.elim_inl]
    have hQ_exp : m * (m - 1) / 2 + (m - 2 * s) * (3 * (m - 2 * s) - 1) / 2 =
        (2 * m - 3 * s) * (2 * m - 3 * s - 1) / 2 + s * (3 * s - 1) / 2 := by
      linarith [Int.ediv_mul_cancel (two_dvd_mul_sub_one m),
        Int.ediv_mul_cancel (two_dvd_pent_minus (m - 2 * s)),
        Int.ediv_mul_cancel (two_dvd_mul_sub_one (2 * m - 3 * s)),
        Int.ediv_mul_cancel (two_dvd_pent_minus s)]
    exact congr_arg₂ (· * ·)
      (congr_arg₂ (· * ·) (congr_arg _ (by ring)) (congr_arg _ hQ_exp)) (congr_arg _ (by ring))
  have hev2 : ∀ q : ℤ × ℤ, L (eL (Sum.inr q)) = R₂ (e₂ (Sum.inl q)) := fun ⟨m, s⟩ ↦ by
    dsimp only [L, R₂, eL, e₂, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    have hsign : (-1 : K⸨X⸩) ^ (m + (2 * s + 1 - m)) = (-1 : K⸨X⸩) ^ (2 * m - 1 - 3 * s + s) := by
      rw [show m + (2 * s + 1 - m) = 2 * s + 1 by ring,
        show 2 * m - 1 - 3 * s + s = 2 * (m - s - 1) + 1 by ring,
        zpow_add₀ (by simp), zpow_add₀ (by simp), zpow_mul, zpow_mul]
      simp
    have hQ_exp : m * (m - 1) / 2 + (2 * s + 1 - m) * (3 * (2 * s + 1 - m) - 1) / 2 =
        (2 * m - 1 - 3 * s) * (2 * m - 1 - 3 * s - 1) / 2 + s * (3 * s + 1) / 2 := by
      linarith [Int.ediv_mul_cancel (two_dvd_mul_sub_one m),
        Int.ediv_mul_cancel (two_dvd_pent_minus (2 * s + 1 - m)),
        Int.ediv_mul_cancel (two_dvd_mul_sub_one (2 * m - 1 - 3 * s)),
        Int.ediv_mul_cancel (two_dvd_pent_plus s)]
    exact congr_arg₂ (· * ·)
      (congr_arg₂ (· * ·) hsign (congr_arg _ hQ_exp)) (congr_arg _ (by ring))
  have hodd_cancel : ∀ q : ℤ × ℤ, R₁ (e₁ (Sum.inr q)) + R₂ (e₂ (Sum.inr q)) = 0 := fun ⟨m, s⟩ ↦ by
    dsimp only [R₁, R₂, e₁, e₂, Equiv.coe_fn_mk, Sum.elim_inr]
    have hsign1 : (-1 : K⸨X⸩) ^ (2 * m + 1 - 3 * s + s) = -1 := by
      rw [show 2 * m + 1 - 3 * s + s = 2 * (m - s) + 1 by ring, zpow_add₀ (by simp), zpow_mul]
      simp
    have hsign2 : (-1 : K⸨X⸩) ^ (-m + 3 * s + (m - s)) = 1 := by
      rw [show -m + 3 * s + (m - s) = 2 * s by ring, zpow_mul]; simp
    have hQ_exp : (2 * m + 1 - 3 * s) * (2 * m + 1 - 3 * s - 1) / 2 + s * (3 * s - 1) / 2 =
        (-m + 3 * s) * (-m + 3 * s - 1) / 2 + (m - s) * (3 * (m - s) + 1) / 2 := by
      linarith [Int.ediv_mul_cancel (two_dvd_mul_sub_one (2 * m + 1 - 3 * s)),
        Int.ediv_mul_cancel (two_dvd_pent_minus s),
        Int.ediv_mul_cancel (two_dvd_mul_sub_one (-m + 3 * s)),
        Int.ediv_mul_cancel (two_dvd_pent_plus (m - s))]
    rw [hsign1, hsign2, hQ_exp, show 2 * m + 1 - 3 * s + 3 * s = -m + 3 * s + 3 * (m - s) + 1
      by ring]; ring
  have hs_odd1 : Summable fun q ↦ R₁ (e₁ (Sum.inr q)) :=
    hsR₁.comp_injective (e₁.injective.comp Sum.inr_injective)
  have hs_odd2 : Summable fun q ↦ R₂ (e₂ (Sum.inr q)) :=
    hsR₂.comp_injective (e₂.injective.comp Sum.inr_injective)
  have hodd_sum : (∑' q, R₁ (e₁ (Sum.inr q))) + ∑' q, R₂ (e₂ (Sum.inr q)) = 0 := by
    rw [← hs_odd1.tsum_add hs_odd2]; simp_rw [hodd_cancel, tsum_zero]
  simp_rw [hev1, hev2]
  calc
    (∑' a, R₁ (e₁ (Sum.inl a))) + ∑' b, R₂ (e₂ (Sum.inl b))
      = ((∑' a, R₁ (e₁ (Sum.inl a))) + ∑' b, R₂ (e₂ (Sum.inl b))) +
          ((∑' b, R₁ (e₁ (Sum.inr b))) + ∑' b, R₂ (e₂ (Sum.inr b))) := by rw [hodd_sum, add_zero]
    _ = _ := by ring

end QuintupleProduct

end LaurentSeries
