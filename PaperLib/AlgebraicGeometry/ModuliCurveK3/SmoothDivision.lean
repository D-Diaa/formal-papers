/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwistedChain

/-!
# `T`-adic Division in Bivariate Power Series and `A_{e-1}` Node Rings

This file proves the elementary `T`-adic division and companion-matrix lemmas used in
`TwistedSpecialization` to count zeroes of functions on `twistedChainField e u₀ g` specializing
to smooth points and `A_{e-1}` nodes:

* `AlgebraicGeometry.powerSeries_bivar_div_span` and
  `AlgebraicGeometry.powerSeries_bivar_exists_dep`:
  smooth-point `T`-adic division in `(K⟦u⟧)⟦T⟧` modulo a series `Φ` whose `T = 0` reduction has
  `u`-order `m`, bounding the `K⸨T⸩`-dimension of `(K⟦u⟧)⟦T⟧[T⁻¹] / (Φ)` by `m`.
* `AlgebraicGeometry.nodeWeight`, `AlgebraicGeometry.nodeWeightedMem`: the weighted `T`-adic
  submodule `R_Δ ⊆ (K⸨u⸩)⟦T⟧` associated to a slope offset `Δ : ℤ`.
* `AlgebraicGeometry.nodeGenU`, `AlgebraicGeometry.nodeGenT`,
  `AlgebraicGeometry.nodeWeightedBasisElem`: generators and leading-boundary lemmas for
  `nodeSubring K e`.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

section SmoothBivarDivision

variable {K : Type u} [Field K]

/-- Single-step `T = 0` division in `K⟦u⟧`: if `f₀ = u^m * unit`, then any `r : K⟦u⟧` splits
as a polynomial of degree `< m` plus `q₀ * f₀`. -/
private theorem powerSeries_univar_div {m : ℕ} {f₀ : PowerSeries K} {u : (PowerSeries K)ˣ}
    (hf₀ : f₀ = PowerSeries.X ^ m * u.1) (r : PowerSeries K) :
    let q₀ : PowerSeries K :=
      (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + m) r) * (u⁻¹ : (PowerSeries K)ˣ).1
    r = (∑ j : Fin m, PowerSeries.C (PowerSeries.coeff j.1 r) * PowerSeries.X ^ j.1) +
        q₀ * f₀ := by
  intro q₀
  have hq : q₀ * f₀ = PowerSeries.X ^ m * PowerSeries.mk fun k ↦ PowerSeries.coeff (k + m) r := by
    dsimp only [q₀]
    rw [hf₀]
    calc (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + m) r) * (u⁻¹ : (PowerSeries K)ˣ).1 *
            (PowerSeries.X ^ m * u.1)
        = PowerSeries.X ^ m * (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + m) r) *
            ((u⁻¹ : (PowerSeries K)ˣ).1 * u.1) := by ring
      _ = PowerSeries.X ^ m * (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + m) r) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  rw [hq]
  ext n
  rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
  have hsum : ∑ j : Fin m, PowerSeries.coeff n
      (PowerSeries.C (PowerSeries.coeff j.1 r) * PowerSeries.X ^ j.1) =
      if n < m then PowerSeries.coeff n r else 0 := by
    have hterm : ∀ j : Fin m, PowerSeries.coeff n
        (PowerSeries.C (PowerSeries.coeff j.1 r) * PowerSeries.X ^ j.1) =
        if j.1 = n then PowerSeries.coeff n r else 0 := by
      intro j
      rw [PowerSeries.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    by_cases hn : n < m
    · simp only [hn, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro j _ hne
        have : j.1 ≠ n := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hn, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have : j.1 ≠ n := by omega
      simp [this]
  rw [hsum]
  by_cases hn : n < m
  · have hnot : ¬ m ≤ n := by omega
    simp [hn, hnot]
  · have hle : m ≤ n := by omega
    simp [hn, hle, Nat.sub_add_cancel hle]

/-- **Smooth-point `T`-adic division in `(K⟦u⟧)⟦T⟧`**: if `Φ : PowerSeries (PowerSeries K)` has
`T = 0` reduction `constantCoeff Φ = X^m * u` with `u` a unit in `K⟦u⟧`, then every
`g : PowerSeries (PowerSeries K)` can be written as
`g = (∑ j : Fin m, PowerSeries.map PowerSeries.C (c j) * PowerSeries.C (X^j)) + q * Φ`. -/
theorem powerSeries_bivar_div_span {m : ℕ} {Φ : PowerSeries (PowerSeries K)}
    {u : (PowerSeries K)ˣ} (hΦ : PowerSeries.constantCoeff Φ = PowerSeries.X ^ m * u.1)
    (g : PowerSeries (PowerSeries K)) :
    ∃ (c : Fin m → PowerSeries K) (q : PowerSeries (PowerSeries K)),
      g = (∑ j : Fin m,
            PowerSeries.map PowerSeries.C (c j) * PowerSeries.C (PowerSeries.X ^ j.1)) +
          q * Φ := by
  let stepQ : PowerSeries (PowerSeries K) → PowerSeries K := fun w ↦
    (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + m) (PowerSeries.constantCoeff w)) *
      (u⁻¹ : (PowerSeries K)ˣ).1
  let stepRem : PowerSeries (PowerSeries K) → PowerSeries (PowerSeries K) := fun w ↦
    PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1)
      (w - (∑ j : Fin m,
            PowerSeries.C (PowerSeries.C (PowerSeries.coeff j.1 (PowerSeries.constantCoeff w)) *
              PowerSeries.X ^ j.1)) - PowerSeries.C (stepQ w) * Φ)
  let rem : ℕ → PowerSeries (PowerSeries K) := Nat.rec g fun _ w ↦ stepRem w
  have hrem_step : ∀ n : ℕ,
      rem n = (∑ j : Fin m,
          PowerSeries.C (PowerSeries.C (PowerSeries.coeff j.1 (PowerSeries.constantCoeff (rem n))) *
            PowerSeries.X ^ j.1)) +
        PowerSeries.C (stepQ (rem n)) * Φ + PowerSeries.X * rem (n + 1) := by
    intro n
    set D : PowerSeries (PowerSeries K) :=
      rem n - (∑ j : Fin m,
          PowerSeries.C (PowerSeries.C (PowerSeries.coeff j.1 (PowerSeries.constantCoeff (rem n))) *
            PowerSeries.X ^ j.1)) - PowerSeries.C (stepQ (rem n)) * Φ
    have hD0 : PowerSeries.constantCoeff D = 0 := by
      simp only [D, map_sub, map_sum, map_mul, PowerSeries.constantCoeff_C]
      have hdiv := powerSeries_univar_div hΦ (PowerSeries.constantCoeff (rem n))
      dsimp only at hdiv
      rw [sub_sub, sub_eq_zero]
      exact hdiv
    have hXrem : PowerSeries.X * rem (n + 1) = D := by
      refine PowerSeries.ext fun k ↦ ?_
      cases k with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
          zero_mul, hD0]
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul]
        change PowerSeries.coeff k (stepRem (rem n)) = PowerSeries.coeff (k + 1) D
        simp [stepRem, D]
    rw [hXrem]; dsimp only [D]; abel
  let c : Fin m → PowerSeries K := fun j ↦
    PowerSeries.mk fun n ↦ PowerSeries.coeff j.1 (PowerSeries.constantCoeff (rem n))
  let q : PowerSeries (PowerSeries K) := PowerSeries.mk fun n ↦ stepQ (rem n)
  refine ⟨c, q, ?_⟩
  have hpart : ∀ N : ℕ,
      g = (∑ k ∈ Finset.range N, PowerSeries.X ^ k *
            ((∑ j : Fin m, PowerSeries.C (PowerSeries.C (PowerSeries.coeff k (c j)) *
                PowerSeries.X ^ j.1)) +
              PowerSeries.C (PowerSeries.coeff k q) * Φ)) +
          PowerSeries.X ^ N * rem N := by
    intro N
    induction N with
    | zero => simp [rem]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hstep := hrem_step N
      have hmul := congrArg (fun t ↦ PowerSeries.X ^ N * t) hstep
      have hcq : PowerSeries.X ^ N *
          ((∑ j : Fin m, PowerSeries.C (PowerSeries.C (PowerSeries.coeff N (c j)) *
              PowerSeries.X ^ j.1)) +
            PowerSeries.C (PowerSeries.coeff N q) * Φ) +
          PowerSeries.X ^ (N + 1) * rem (N + 1) =
          PowerSeries.X ^ N * rem N := by
        simp only [c, q, PowerSeries.coeff_mk]
        rw [hmul, pow_succ]; ring
      rw [hcq]; exact ih
  refine PowerSeries.ext fun N ↦ ?_
  have h1 := congrArg (PowerSeries.coeff N) (hpart (N + 1))
  have htail : PowerSeries.coeff N (PowerSeries.X ^ (N + 1) * rem (N + 1)) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp [Nat.not_le.mpr (Nat.lt_succ_self N)]
  rw [map_add, htail, add_zero] at h1
  rw [h1, map_sum, map_add, map_sum]
  have hsum_split :
      ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff N (PowerSeries.X ^ k *
          ((∑ j : Fin m, PowerSeries.C (PowerSeries.C (PowerSeries.coeff k (c j)) *
              PowerSeries.X ^ j.1)) + PowerSeries.C (PowerSeries.coeff k q) * Φ)) =
      (∑ j : Fin m, PowerSeries.coeff N (PowerSeries.map PowerSeries.C (c j) *
          PowerSeries.C (PowerSeries.X ^ j.1))) +
        PowerSeries.coeff N (q * Φ) := by
    have hsplit_term : ∀ k ∈ Finset.range (N + 1),
        PowerSeries.coeff N (PowerSeries.X ^ k *
          ((∑ j : Fin m, PowerSeries.C (PowerSeries.C (PowerSeries.coeff k (c j)) *
              PowerSeries.X ^ j.1)) + PowerSeries.C (PowerSeries.coeff k q) * Φ)) =
        (∑ j : Fin m, if k = N then
            PowerSeries.C (PowerSeries.coeff k (c j)) * PowerSeries.X ^ j.1 else 0) +
          PowerSeries.coeff k q * PowerSeries.coeff (N - k) Φ := by
      intro k hk
      have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_add, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
        map_sum, PowerSeries.coeff_C_mul]
      simp only [hkle, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.coeff_C]
      by_cases hkn : k = N
      · subst hkn; simp
      · have hne : N - k ≠ 0 := by omega
        simp [hkn, hne]
    rw [Finset.sum_congr rfl hsplit_term, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single N (fun k _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h)]
      simp only [↓reduceIte]
      rw [mul_comm (PowerSeries.map PowerSeries.C (c j)), PowerSeries.coeff_C_mul,
        PowerSeries.coeff_map, mul_comm]
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l ↦ PowerSeries.coeff k q * PowerSeries.coeff l Φ)]
  exact hsum_split

/-- Any `N × m` matrix over `PowerSeries K` with `m < N` has a nontrivial `PowerSeries K`-kernel
element (found over `LaurentSeries K` and cleared of denominators). -/
theorem exists_powerSeries_ker_of_lt {m N : ℕ} (hNm : m < N)
    (α : Fin N → Fin m → PowerSeries K) :
    ∃ c : Fin N → PowerSeries K, (∃ r : Fin N, c r ≠ 0) ∧
      ∀ j : Fin m, ∑ r : Fin N, c r * α r j = 0 := by
  let fLin : (Fin N → LaurentSeries K) →ₗ[LaurentSeries K] (Fin m → LaurentSeries K) :=
    { toFun := fun v j ↦ ∑ r : Fin N, v r * HahnSeries.ofPowerSeries ℤ K (α r j)
      map_add' := fun v w ↦ funext fun j ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s v ↦ funext fun j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hlt : Module.finrank (LaurentSeries K) (Fin m → LaurentSeries K) <
      Module.finrank (LaurentSeries K) (Fin N → LaurentSeries K) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]; exact hNm
  have hnot_inj : ¬ Function.Injective fLin := fun hinj ↦
    not_le_of_gt hlt (LinearMap.finrank_le_finrank_of_injective hinj)
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v, hv0, hv_ne⟩ := hnot_inj
  have hv_ex : ∃ r₀ : Fin N, v r₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  obtain ⟨r₀, hr₀⟩ := hv_ex
  let k : ℕ := Finset.univ.sup fun r : Fin N ↦ (-(v r).order).toNat
  let c : Fin N → PowerSeries K := fun r ↦
    PowerSeries.mk fun n ↦ (HahnSeries.single (k : ℤ) (1 : K) * v r).coeff (n : ℤ)
  have hsing_ne : (HahnSeries.single (k : ℤ) (1 : K) : LaurentSeries K) ≠ 0 := by
    intro h0; have := congrArg (fun f : LaurentSeries K ↦ f.coeff (k : ℤ)) h0; simp at this
  have hc_eq : ∀ r : Fin N,
      HahnSeries.ofPowerSeries ℤ K (c r) = HahnSeries.single (k : ℤ) (1 : K) * v r := by
    intro r; ext t
    by_cases ht : 0 ≤ t
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    · push Not at ht
      rw [ofPowerSeries_coeff_of_neg _ ht]
      by_cases hvr : v r = 0
      · simp [hvr]
      · have hle : (-(v r).order).toNat ≤ k :=
          Finset.le_sup (f := fun r' : Fin N ↦ (-(v r').order).toNat) (Finset.mem_univ r)
        have hord : 0 ≤ (HahnSeries.single (k : ℤ) (1 : K) * v r).order := by
          rw [HahnSeries.order_mul hsing_ne hvr, HahnSeries.order_single one_ne_zero]; omega
        exact (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le ht hord)).symm
  have hc_ne : c r₀ ≠ 0 := by
    intro h0
    have h1 := hc_eq r₀; rw [h0, map_zero] at h1
    exact hr₀ ((mul_eq_zero.mp h1.symm).resolve_left hsing_ne)
  refine ⟨c, ⟨r₀, hc_ne⟩, fun j ↦ ?_⟩
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_zero, map_sum]
  have hmul : ∑ r : Fin N, HahnSeries.ofPowerSeries ℤ K (c r * α r j) =
      HahnSeries.single (k : ℤ) (1 : K) * (fLin v j) := by
    change ∑ r : Fin N, HahnSeries.ofPowerSeries ℤ K (c r * α r j) =
      HahnSeries.single (k : ℤ) (1 : K) *
        ∑ r : Fin N, v r * HahnSeries.ofPowerSeries ℤ K (α r j)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, hc_eq r, mul_assoc]
  rw [hmul, hv0, Pi.zero_apply, mul_zero]

/-- If `N > m` elements `g : Fin N → (K⟦u⟧)⟦T⟧` are given and `Φ` has `T = 0` reduction of
`u`-order `m`, then there exist `c : Fin N → K⟦T⟧` (not all zero) and `q : (K⟦u⟧)⟦T⟧` such that
`∑ r, map C (c r) * g r = q * Φ`. -/
theorem powerSeries_bivar_exists_dep {m N : ℕ} (hNm : m < N)
    {Φ : PowerSeries (PowerSeries K)} {u : (PowerSeries K)ˣ}
    (hΦ : PowerSeries.constantCoeff Φ = PowerSeries.X ^ m * u.1)
    (g : Fin N → PowerSeries (PowerSeries K)) :
    ∃ (c : Fin N → PowerSeries K) (q : PowerSeries (PowerSeries K)),
      (∃ r : Fin N, c r ≠ 0) ∧
      ∑ r : Fin N, PowerSeries.map PowerSeries.C (c r) * g r = q * Φ := by
  have hdiv : ∀ r : Fin N, ∃ (α : Fin m → PowerSeries K) (qg : PowerSeries (PowerSeries K)),
      g r = (∑ j : Fin m,
              PowerSeries.map PowerSeries.C (α j) * PowerSeries.C (PowerSeries.X ^ j.1)) +
            qg * Φ := fun r ↦ powerSeries_bivar_div_span hΦ (g r)
  choose α qg hg_eq using hdiv
  obtain ⟨c, hc_ne, hsum_α⟩ := exists_powerSeries_ker_of_lt hNm α
  refine ⟨c, ∑ r : Fin N, PowerSeries.map PowerSeries.C (c r) * qg r, hc_ne, ?_⟩
  have hstep1 : ∑ r : Fin N, PowerSeries.map PowerSeries.C (c r) * g r =
      ∑ r : Fin N,
        ((∑ j : Fin m, PowerSeries.map PowerSeries.C (c r * α r j) *
            PowerSeries.C (PowerSeries.X ^ j.1)) +
          PowerSeries.map PowerSeries.C (c r) * qg r * Φ) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hg_eq r, mul_add, Finset.mul_sum, mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
  rw [hstep1, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_mul]
  have h0 : ∑ j : Fin m, ∑ r : Fin N,
      PowerSeries.map PowerSeries.C (c r * α r j) * PowerSeries.C (PowerSeries.X ^ j.1) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← map_sum, hsum_α j, map_zero, zero_mul]
  rw [h0, zero_add]

end SmoothBivarDivision

section NodeAnnulusDivision

variable {K : Type u} [Field K]

/-- Weight function `w_Δ(n) = max(0, Δ - e * n)` on `ℤ` for slope offset `Δ : ℤ` and thickness
`e : ℕ`. -/
def nodeWeight (e : ℕ) (Δ n : ℤ) : ℕ :=
  (max 0 (Δ - (e : ℤ) * n)).toNat

@[simp]
theorem nodeWeight_cast (e : ℕ) (Δ n : ℤ) :
    (nodeWeight e Δ n : ℤ) = max 0 (Δ - (e : ℤ) * n) :=
  Int.toNat_of_nonneg (le_max_left 0 _)

theorem nodeWeight_le_add {e : ℕ} (Δ r s : ℤ) :
    nodeWeight e Δ (r + s) ≤ nodeWeight e 0 r + nodeWeight e Δ s := by
  have h1 : (nodeWeight e Δ (r + s) : ℤ) ≤
      (nodeWeight e 0 r : ℤ) + (nodeWeight e Δ s : ℤ) := by
    rw [nodeWeight_cast, nodeWeight_cast, nodeWeight_cast]
    have h0r : (0 : ℤ) ≤ max 0 (0 - (e : ℤ) * r) := le_max_left _ _
    have h0s : (0 : ℤ) ≤ max 0 (Δ - (e : ℤ) * s) := le_max_left _ _
    have her : -(e : ℤ) * r ≤ max 0 (0 - (e : ℤ) * r) := by
      have := le_max_right (0 : ℤ) (0 - (e : ℤ) * r); linarith
    have hes : Δ - (e : ℤ) * s ≤ max 0 (Δ - (e : ℤ) * s) := le_max_right _ _
    exact max_le (by linarith) (by nlinarith)
  exact_mod_cast h1

/-- Membership in the weighted submodule `R_Δ ⊆ (K⸨u⸩)⟦T⟧`: every nonzero `u^n T^j`-coefficient
satisfies `Δ ≤ e * n + j` (equivalently `nodeWeight e Δ n ≤ j`). -/
def nodeWeightedMem (e : ℕ) (Δ : ℤ) (f : PowerSeries (LaurentSeries K)) : Prop :=
  ∀ (j : ℕ) (n : ℤ), (PowerSeries.coeff j f).coeff n ≠ 0 → Δ ≤ (e : ℤ) * n + (j : ℤ)

theorem nodeWeightedMem_iff_weight (e : ℕ) (Δ : ℤ) (f : PowerSeries (LaurentSeries K)) :
    nodeWeightedMem e Δ f ↔
      ∀ (j : ℕ) (n : ℤ), (PowerSeries.coeff j f).coeff n ≠ 0 → nodeWeight e Δ n ≤ j := by
  constructor <;> intro h j n hne
  · have h1 := h j n hne
    have h2 : (nodeWeight e Δ n : ℤ) ≤ (j : ℤ) := by
      rw [nodeWeight_cast]; exact max_le (Nat.cast_nonneg j) (by linarith)
    exact_mod_cast h2
  · have h1 : (nodeWeight e Δ n : ℤ) ≤ (j : ℤ) := by exact_mod_cast h j n hne
    rw [nodeWeight_cast] at h1
    have := le_trans (le_max_right (0 : ℤ) (Δ - (e : ℤ) * n)) h1
    linarith

/-- Every `h ∈ nodeSubring K e` satisfies `nodeToLeft K he h ∈ R_0`. -/
theorem nodeToLeft_mem_weighted_zero {e : ℕ} (he : 1 ≤ e) (h : nodeSubring K e) :
    nodeWeightedMem e 0 (nodeToLeft K he h) := by
  intro j n hne
  rw [coeff_coeff_nodeToLeft] at hne
  by_contra hlt; push Not at hlt
  simp [not_le.mpr hlt] at hne

/-- Conversely, every `f ∈ R_0` is in the image of `nodeToLeft K he : nodeSubring K e →+* ...`. -/
theorem exists_nodeSubring_of_weighted_zero {e : ℕ} (he : 1 ≤ e)
    {f : PowerSeries (LaurentSeries K)} (hf : nodeWeightedMem e 0 f) :
    ∃ h : nodeSubring K e, nodeToLeft K he h = f := by
  let raw : PowerSeries (PowerSeries K) :=
    PowerSeries.mk fun j ↦ PowerSeries.mk fun i ↦
      if (e : ℤ) ∣ (i : ℤ) - (j : ℤ) then
        (PowerSeries.coeff j f).coeff (((i : ℤ) - (j : ℤ)) / (e : ℤ))
      else 0
  have hmem : raw ∈ nodeSubring K e := by
    intro i j hne
    simp only [raw, PowerSeries.coeff_mk] at hne
    by_contra hndvd; simp [hndvd] at hne
  refine ⟨⟨raw, hmem⟩, ?_⟩
  ext j n
  rw [coeff_coeff_nodeToLeft]
  by_cases hnn : 0 ≤ (e : ℤ) * n + (j : ℤ)
  · simp only [hnn, ↓reduceIte, raw, PowerSeries.coeff_mk]
    have hcast : (((e : ℤ) * n + (j : ℤ)).toNat : ℤ) = (e : ℤ) * n + (j : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hdvd : (e : ℤ) ∣ (((e : ℤ) * n + (j : ℤ)).toNat : ℤ) - (j : ℤ) := by
      rw [hcast]; exact ⟨n, by ring⟩
    simp only [hdvd, ↓reduceIte]
    have hdiv : ((((e : ℤ) * n + (j : ℤ)).toNat : ℤ) - (j : ℤ)) / (e : ℤ) = n := by
      rw [hcast, add_sub_cancel_right]
      exact Int.mul_ediv_cancel_left n (by omega)
    rw [hdiv]
  · simp only [hnn, ↓reduceIte]
    symm; by_contra hne
    exact hnn (hf j n hne)

end NodeAnnulusDivision

/-- `R_Δ` is closed under zero, addition, subtraction, and multiplication on the left by `R_0`. -/
theorem nodeWeightedMem_zero (K : Type u) [Field K] (e : ℕ) (Δ : ℤ) :
    nodeWeightedMem (K := K) e Δ 0 := by
  intro j n h; simp at h

section NodeAnnulusDivision

variable {K : Type u} [Field K]

theorem nodeWeightedMem_add {e : ℕ} {Δ : ℤ} {f g : PowerSeries (LaurentSeries K)}
    (hf : nodeWeightedMem e Δ f) (hg : nodeWeightedMem e Δ g) :
    nodeWeightedMem e Δ (f + g) := by
  intro j n hne
  rw [map_add, HahnSeries.coeff_add] at hne
  by_cases h1 : (PowerSeries.coeff j f).coeff n = 0
  · exact hg j n (by intro h2; exact hne (by rw [h1, h2, add_zero]))
  · exact hf j n h1

theorem nodeWeightedMem_sub {e : ℕ} {Δ : ℤ} {f g : PowerSeries (LaurentSeries K)}
    (hf : nodeWeightedMem e Δ f) (hg : nodeWeightedMem e Δ g) :
    nodeWeightedMem e Δ (f - g) := by
  intro j n hne
  rw [map_sub, HahnSeries.coeff_sub] at hne
  by_cases h1 : (PowerSeries.coeff j f).coeff n = 0
  · exact hg j n (by intro h2; exact hne (by rw [h1, h2, sub_zero]))
  · exact hf j n h1

theorem nodeWeightedMem_mul_left {e : ℕ} {Δ : ℤ} {q f : PowerSeries (LaurentSeries K)}
    (hq : nodeWeightedMem e 0 q) (hf : nodeWeightedMem e Δ f) :
    nodeWeightedMem e Δ (q * f) := by
  intro j n hne
  rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum] at hne
  obtain ⟨⟨j₁, j₂⟩, hjj, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
  rw [HahnSeries.coeff_mul] at hterm
  obtain ⟨⟨n₁, n₂⟩, hnn, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
  rw [Finset.mem_antidiagonal] at hnn
  have h1 := hq j₁ n₁ (left_ne_zero_of_mul hprod)
  have h2 := hf j₂ n₂ (right_ne_zero_of_mul hprod)
  have hj : (j : ℤ) = (j₁ : ℤ) + (j₂ : ℤ) := by exact_mod_cast hjj.symm
  have hn : n = n₁ + n₂ := hnn.2.2.symm
  rw [hn, hj]; nlinarith

/-- Leading `T`-boundary functional on `R_Δ`: extracts the `(n, nodeWeight e Δ n)` coefficient. -/
noncomputable def nodeLeadCoeff (e : ℕ) (Δ : ℤ) (f : PowerSeries (LaurentSeries K)) (n : ℤ) : K :=
  (PowerSeries.coeff (nodeWeight e Δ n) f).coeff n

/-- Definitional equation for `nodeLeadCoeff`. -/
theorem nodeLeadCoeff_def (e : ℕ) (Δ : ℤ) (f : PowerSeries (LaurentSeries K)) (n : ℤ) :
    nodeLeadCoeff e Δ f n = (PowerSeries.coeff (nodeWeight e Δ n) f).coeff n :=
  rfl

/-- If `f ∈ R_Δ` has `nodeLeadCoeff e Δ f n = 0` for all `n : ℤ`, then `f = X * f'` with
`f' ∈ R_Δ`. -/
theorem exists_X_mul_of_nodeLeadCoeff_eq_zero {e : ℕ} {Δ : ℤ}
    {f : PowerSeries (LaurentSeries K)} (hf : nodeWeightedMem e Δ f)
    (hlead : ∀ n : ℤ, nodeLeadCoeff e Δ f n = 0) :
    ∃ f' : PowerSeries (LaurentSeries K), nodeWeightedMem e Δ f' ∧ f = PowerSeries.X * f' := by
  let f' : PowerSeries (LaurentSeries K) := PowerSeries.mk fun j ↦ PowerSeries.coeff (j + 1) f
  have hf_strict : ∀ (j : ℕ) (n : ℤ), (PowerSeries.coeff j f).coeff n ≠ 0 →
      nodeWeight e Δ n < j := by
    intro j n hne
    have hle := (nodeWeightedMem_iff_weight e Δ f).mp hf j n hne
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact hne (heq ▸ hlead n)
  refine ⟨f', ?_, ?_⟩
  · rw [nodeWeightedMem_iff_weight]
    intro j n hne
    simp only [f', PowerSeries.coeff_mk] at hne
    have := hf_strict (j + 1) n hne
    omega
  · ext j n
    cases j with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
      by_contra hne
      have := hf_strict 0 n (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hne)
      omega
    | succ j =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp [f']

end NodeAnnulusDivision

/-- The canonical left-branch generator `U = X^e` in `nodeSubring K e` (`nodeToLeft U = u`). -/
noncomputable def nodeGenU (K : Type u) [Field K] {e : ℕ} (he : 1 ≤ e) : nodeSubring K e :=
  ⟨PowerSeries.C ((PowerSeries.X : PowerSeries K) ^ e), by
    intro i j hne
    rw [PowerSeries.coeff_C] at hne
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, PowerSeries.coeff_X_pow] at hne
      have hi : i = e := by by_contra h; simp [h] at hne
      subst hi; simp
    · simp [hj] at hne⟩

/-- The canonical `T`-parameter `T_node = X * Y` in `nodeSubring K e` (`nodeToLeft T = X`). -/
noncomputable def nodeGenT (K : Type u) [Field K] (e : ℕ) : nodeSubring K e :=
  ⟨PowerSeries.C (PowerSeries.X : PowerSeries K) * PowerSeries.X, by
    intro i j hne
    cases j with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, mul_zero,
        map_zero] at hne
      exact absurd rfl hne
    | succ j =>
      rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C] at hne
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, PowerSeries.coeff_X] at hne
        have hi : i = 1 := by by_contra h; simp [h] at hne
        subst hi; simp
      · simp [hj] at hne⟩

section NodeAnnulusDivision

variable {K : Type u} [Field K]

@[simp]
theorem nodeToLeft_nodeGenU {e : ℕ} (he : 1 ≤ e) :
    nodeToLeft K he (nodeGenU K he) = PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) := by
  ext j n
  rw [coeff_coeff_nodeToLeft, PowerSeries.coeff_C]
  change (if 0 ≤ (e : ℤ) * n + (j : ℤ) then
      PowerSeries.coeff ((e : ℤ) * n + (j : ℤ)).toNat
        (PowerSeries.coeff j (PowerSeries.C ((PowerSeries.X : PowerSeries K) ^ e))) else 0) = _
  rw [PowerSeries.coeff_C]
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, Nat.cast_zero, add_zero, PowerSeries.coeff_X_pow,
      HahnSeries.coeff_single]
    by_cases hn : n = 1
    · subst hn
      simp only [↓reduceIte, mul_one, Nat.cast_nonneg, Int.toNat_natCast]
    · simp only [hn, ↓reduceIte]
      split_ifs with hnn hEq
      · exfalso
        have h1 : (e : ℤ) * n = (e : ℤ) * 1 := by omega
        exact hn (mul_left_cancel₀ (by omega : (e : ℤ) ≠ 0) h1)
      · rfl
      · rfl
  · simp [hj]

@[simp]
theorem nodeToLeft_nodeGenT {e : ℕ} (he : 1 ≤ e) :
    nodeToLeft K he (nodeGenT K e) = PowerSeries.X := by
  ext j n
  rw [coeff_coeff_nodeToLeft, PowerSeries.coeff_X]
  change (if 0 ≤ (e : ℤ) * n + (j : ℤ) then
      PowerSeries.coeff ((e : ℤ) * n + (j : ℤ)).toNat
        (PowerSeries.coeff j (PowerSeries.C (PowerSeries.X : PowerSeries K) * PowerSeries.X))
    else 0) = _
  cases j with
  | zero => simp
  | succ j =>
    rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, Nat.zero_add, Nat.cast_one, PowerSeries.coeff_X, HahnSeries.coeff_one]
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte]
        split_ifs with hnn hEq
        · exfalso
          have h1 : (e : ℤ) * n + 1 = 1 := by omega
          have h2 : (e : ℤ) * n = 0 := by omega
          exact hn ((mul_eq_zero.mp h2).resolve_left (by omega))
        · rfl
        · rfl
    · simp [hj]

/-- Pure `L`-side element in `R_0` from `p : PowerSeries K`: `∑_{r ≥ 0} coeff r p · u^r`. -/
noncomputable def liftLeftR0 (p : PowerSeries K) : PowerSeries (LaurentSeries K) :=
  PowerSeries.C (HahnSeries.ofPowerSeries ℤ K p)

/-- Definitional equation for `liftLeftR0`. -/
theorem liftLeftR0_def (p : PowerSeries K) :
    liftLeftR0 p = PowerSeries.C (HahnSeries.ofPowerSeries ℤ K p) :=
  rfl

theorem liftLeftR0_mem (e : ℕ) (p : PowerSeries K) :
    nodeWeightedMem e 0 (liftLeftR0 p) := by
  intro j n hne
  simp only [liftLeftR0, PowerSeries.coeff_C] at hne
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte] at hne
    have hn : 0 ≤ n := by
      by_contra hlt; push Not at hlt
      exact hne (ofPowerSeries_coeff_of_neg p hlt)
    have : (0 : ℤ) ≤ (e : ℤ) * n := mul_nonneg (Nat.cast_nonneg e) hn
    linarith
  · simp [hj] at hne

/-- Pure `R`-side element in `R_0` from `p : PowerSeries K` (with `constantCoeff p = 0`):
`∑_{l ≥ 1} coeff l p · u^{-l} T^{e l}`. -/
noncomputable def liftRightR0 (e : ℕ) (p : PowerSeries K) :
    PowerSeries (LaurentSeries K) :=
  PowerSeries.mk fun j ↦
    if e ∣ j ∧ j ≠ 0 then
      HahnSeries.single (-((j / e : ℕ) : ℤ)) (PowerSeries.coeff (j / e) p)
    else 0

/-- Definitional equation for `liftRightR0`. -/
theorem liftRightR0_def (e : ℕ) (p : PowerSeries K) :
    liftRightR0 e p = PowerSeries.mk fun j ↦
      if e ∣ j ∧ j ≠ 0 then
        HahnSeries.single (-((j / e : ℕ) : ℤ)) (PowerSeries.coeff (j / e) p)
      else 0 :=
  rfl

theorem liftRightR0_mem {e : ℕ} (_he : 1 ≤ e) (p : PowerSeries K) :
    nodeWeightedMem e 0 (liftRightR0 e p) := by
  intro j n hne
  simp only [liftRightR0, PowerSeries.coeff_mk] at hne
  split_ifs at hne with hdiv
  · rw [HahnSeries.coeff_single] at hne
    have hn : n = -((j / e : ℕ) : ℤ) := by
      split_ifs at hne with h
      · exact h
      · exact absurd rfl hne
    subst hn
    have hmul : e * (j / e) = j := Nat.mul_div_cancel' hdiv.1
    have hmulZ : (e : ℤ) * ((j / e : ℕ) : ℤ) = (j : ℤ) := by exact_mod_cast hmul
    linarith
  · simp at hne

end NodeAnnulusDivision

/-- The elementary monomial `T^{w_Δ(n)} u^n ∈ R_Δ`. -/
noncomputable def nodeWeightedBasisElem (K : Type u) [Field K] (e : ℕ) (Δ n : ℤ) :
    PowerSeries (LaurentSeries K) :=
  PowerSeries.X ^ (nodeWeight e Δ n) * PowerSeries.C (HahnSeries.single n (1 : K))

/-- Definitional equation for `nodeWeightedBasisElem`. -/
theorem nodeWeightedBasisElem_def (K : Type u) [Field K] (e : ℕ) (Δ n : ℤ) :
    nodeWeightedBasisElem K e Δ n =
      PowerSeries.X ^ (nodeWeight e Δ n) * PowerSeries.C (HahnSeries.single n (1 : K)) :=
  rfl

theorem nodeWeightedBasisElem_mem (K : Type u) [Field K] (e : ℕ) (Δ n : ℤ) :
    nodeWeightedMem e Δ (nodeWeightedBasisElem K e Δ n) := by
  rw [nodeWeightedMem_iff_weight]
  intro j m hne
  simp only [nodeWeightedBasisElem, PowerSeries.coeff_X_pow_mul'] at hne
  split_ifs at hne with hle
  · rw [PowerSeries.coeff_C] at hne
    split_ifs at hne with h0
    · rw [HahnSeries.coeff_single] at hne
      have hm : m = n := by
        split_ifs at hne with h
        · exact h
        · exact absurd rfl hne
      subst hm; exact hle
    · simp at hne
  · simp at hne

@[simp]
theorem nodeLeadCoeff_basisElem (K : Type u) [Field K] (e : ℕ) (Δ n m : ℤ) :
    nodeLeadCoeff e Δ (nodeWeightedBasisElem K e Δ n) m = if m = n then 1 else 0 := by
  simp only [nodeLeadCoeff, nodeWeightedBasisElem]
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hm : m = n
  · subst hm; simp
  · split_ifs with hle
    · rw [PowerSeries.coeff_C]
      split_ifs with h0
      · simp [hm]
      · simp
    · simp

section NodeAnnulusDivision

variable {K : Type u} [Field K]

/-- `nodeLeadCoeff` of `liftLeftR0 p * h` for `h ∈ R_Δ` satisfying the strict boundary condition
`∀ s < mL, s > -mR → nodeLeadCoeff e Δ h s = 0` and `-e * mR < Δ < e * mL` (or `mL + mR = 0`). -/
theorem nodeLeadCoeff_liftLeftR0_mul {e : ℕ} (he : 1 ≤ e) {Δ mL mR : ℤ}
    {h : PowerSeries (LaurentSeries K)} (hh : nodeWeightedMem e Δ h)
    (hstrict : (mL + mR = 0 ∧ Δ = (e : ℤ) * mL) ∨
      (0 < mL + mR ∧ -(e : ℤ) * mR < Δ ∧ Δ < (e : ℤ) * mL))
    (hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff e Δ h s = 0)
    (p : PowerSeries K) (n : ℤ) (hn : mL ≤ n) :
    nodeLeadCoeff e Δ (liftLeftR0 p * h) n =
      ∑ r ∈ Finset.range ((n - mL).toNat + 1),
        PowerSeries.coeff r p * nodeLeadCoeff e Δ h (n - (r : ℤ)) := by
  have hw_n : nodeWeight e Δ n = 0 := by
    have hle : Δ ≤ (e : ℤ) * n := by
      rcases hstrict with ⟨_, hΔ⟩ | ⟨_, _, hΔ⟩ <;> nlinarith
    have : (nodeWeight e Δ n : ℤ) = 0 := by rw [nodeWeight_cast]; omega
    exact_mod_cast this
  simp only [nodeLeadCoeff, hw_n, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, liftLeftR0,
    PowerSeries.constantCoeff_C, HahnSeries.coeff_mul]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hterm0 : ∀ s : ℤ, s < mL → (PowerSeries.coeff 0 h).coeff s = 0 := by
    intro s hs
    by_contra hne
    have hw_s : nodeWeight e Δ s = 0 :=
      Nat.eq_zero_of_le_zero ((nodeWeightedMem_iff_weight e Δ h).mp hh 0 s hne)
    have hΔs : Δ ≤ (e : ℤ) * s := by simpa using hh 0 s hne
    rcases hstrict with ⟨_, hΔ⟩ | ⟨_, hΔR, hΔL⟩
    · nlinarith
    · by_cases hsr : -mR < s
      · exact hne (by simpa [nodeLeadCoeff, hw_s] using hmid s hsr hs)
      · nlinarith
  let S : Finset (ℤ × ℤ) :=
    (Finset.range ((n - mL).toNat + 1)).image fun r : ℕ ↦ ((r : ℤ), n - (r : ℤ))
  have hsum_eq : ∑ x ∈ Finset.antidiagonal (HahnSeries.ofPowerSeries ℤ K p).isPWO_support
      (PowerSeries.coeff 0 h).isPWO_support n,
        (HahnSeries.ofPowerSeries ℤ K p).coeff x.1 * (PowerSeries.coeff 0 h).coeff x.2 =
      ∑ x ∈ S, (HahnSeries.ofPowerSeries ℤ K p).coeff x.1 * (PowerSeries.coeff 0 h).coeff x.2 := by
    refine Finset.sum_subset ?_ fun x hxS hxnot ↦ ?_
    · intro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      have ha_ne : (HahnSeries.ofPowerSeries ℤ K p).coeff a ≠ 0 := hab.1
      have hb_ne : (PowerSeries.coeff 0 h).coeff b ≠ 0 := hab.2.1
      have ha0 : 0 ≤ a := by
        by_contra hlt; push Not at hlt; exact ha_ne (ofPowerSeries_coeff_of_neg p hlt)
      have hb_ge : mL ≤ b := by
        by_contra hlt; push Not at hlt; exact hb_ne (hterm0 b hlt)
      obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
      have hr_lt : r < (n - mL).toNat + 1 := by omega
      refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
      ext
      · rfl
      · dsimp; omega
    · by_cases h1 : (HahnSeries.ofPowerSeries ℤ K p).coeff x.1 = 0
      · simp [h1]
      · by_cases h2 : (PowerSeries.coeff 0 h).coeff x.2 = 0
        · rw [h2, mul_zero]
        · exfalso
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxS
          exact hxnot (Finset.mem_antidiagonal.mpr ⟨h1, h2, by ring⟩)
  rw [hsum_eq, Finset.sum_image]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ (n - mL).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hge : mL ≤ n - (r : ℤ) := by omega
    have hw_sub : nodeWeight e Δ (n - (r : ℤ)) = 0 := by
      have hle : Δ ≤ (e : ℤ) * (n - (r : ℤ)) := by
        rcases hstrict with ⟨_, hΔ⟩ | ⟨_, _, hΔ⟩ <;> nlinarith
      have : (nodeWeight e Δ (n - (r : ℤ)) : ℤ) = 0 := by rw [nodeWeight_cast]; omega
      exact_mod_cast this
    rw [HahnSeries.ofPowerSeries_apply_coeff, hw_sub]
  · intro a _ b _ hab
    have h1 : (a : ℤ) = (b : ℤ) := congrArg Prod.fst hab
    exact_mod_cast h1

/-- `nodeLeadCoeff` of `liftRightR0 e p * h` vanishes on all `n ≥ mL` (when `0 < mL + mR` and
`Δ < e * mL`) and equals `K⟦v⟧`-convolution on all `n ≤ -mR - 1`. -/
theorem nodeLeadCoeff_liftRightR0_mul_left_zero {e : ℕ} (_he : 1 ≤ e) {Δ mL : ℤ}
    {h : PowerSeries (LaurentSeries K)} (_hh : nodeWeightedMem e Δ h)
    (hΔL : Δ < (e : ℤ) * mL) (p : PowerSeries K) (n : ℤ) (hn : mL ≤ n) :
    nodeLeadCoeff e Δ (liftRightR0 e p * h) n = 0 := by
  have hw_n : nodeWeight e Δ n = 0 := by
    have : (nodeWeight e Δ n : ℤ) = 0 := by
      rw [nodeWeight_cast]; exact max_eq_left (by nlinarith)
    exact_mod_cast this
  simp only [nodeLeadCoeff, hw_n, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
  have hp0 : PowerSeries.constantCoeff (liftRightR0 e p) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [liftRightR0]
  rw [hp0, zero_mul, HahnSeries.coeff_zero]

theorem nodeLeadCoeff_liftRightR0_mul_right {e : ℕ} (he : 1 ≤ e) {Δ mL mR : ℤ}
    {h : PowerSeries (LaurentSeries K)} (hh : nodeWeightedMem e Δ h)
    (hΔR : -(e : ℤ) * mR < Δ) (hΔL : Δ < (e : ℤ) * mL)
    (hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff e Δ h s = 0)
    (p : PowerSeries K) (_hp0 : PowerSeries.constantCoeff p = 0)
    (n : ℤ) (hn : n ≤ -mR - 1) :
    nodeLeadCoeff e Δ (liftRightR0 e p * h) n =
      ∑ l ∈ Finset.Icc 1 (-mR - n).toNat,
        PowerSeries.coeff l p * nodeLeadCoeff e Δ h (n + (l : ℤ)) := by
  have hwn_cast : (nodeWeight e Δ n : ℤ) = Δ - (e : ℤ) * n := by
    rw [nodeWeight_cast]; exact max_eq_right (by nlinarith)
  simp only [nodeLeadCoeff, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  have hterm : ∀ jj ∈ Finset.HasAntidiagonal.antidiagonal (nodeWeight e Δ n),
      (PowerSeries.coeff jj.1 (liftRightR0 e p) * PowerSeries.coeff jj.2 h).coeff n =
      if e ∣ jj.1 ∧ jj.1 ≠ 0 ∧ 1 ≤ jj.1 / e ∧ jj.1 / e ≤ (-mR - n).toNat then
        PowerSeries.coeff (jj.1 / e) p * nodeLeadCoeff e Δ h (n + ((jj.1 / e : ℕ) : ℤ))
      else 0 := by
    intro ⟨j₁, j₂⟩ hjj
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    dsimp only [liftRightR0]
    rw [PowerSeries.coeff_mk]
    split_ifs with hdiv hfull hfull
    · rw [HahnSeries.coeff_single_mul]
      set l : ℕ := j₁ / e
      have hlj : e * l = j₁ := Nat.mul_div_cancel' hdiv.1
      have hsub_eq : n - -(l : ℤ) = n + (l : ℤ) := by ring
      rw [hsub_eq]
      have hj₂_eq : (j₂ : ℤ) = Δ - (e : ℤ) * (n + (l : ℤ)) := by
        have h1 : (j₁ : ℤ) + (j₂ : ℤ) = Δ - (e : ℤ) * n := by
          have : (j₁ + j₂ : ℕ) = nodeWeight e Δ n := hjj
          have h2 : ((j₁ + j₂ : ℕ) : ℤ) = (nodeWeight e Δ n : ℤ) := by exact_mod_cast this
          rw [Nat.cast_add, hwn_cast] at h2; exact h2
        have h3 : (e : ℤ) * (l : ℤ) = (j₁ : ℤ) := by exact_mod_cast hlj
        linarith
      have hnl_le : n + (l : ℤ) ≤ -mR := by have := hfull.2.2.2; omega
      have hw_nl : (nodeWeight e Δ (n + (l : ℤ)) : ℤ) = (j₂ : ℤ) := by
        rw [nodeWeight_cast, hj₂_eq]; exact max_eq_right (by nlinarith)
      have hw_nat : nodeWeight e Δ (n + (l : ℤ)) = j₂ := by exact_mod_cast hw_nl
      rw [nodeLeadCoeff, hw_nat]
    · rw [HahnSeries.coeff_single_mul]
      set l : ℕ := j₁ / e
      have hlj : e * l = j₁ := Nat.mul_div_cancel' hdiv.1
      have hl1 : 1 ≤ l := Nat.pos_of_ne_zero fun h0 ↦ hdiv.2 (by rw [← hlj, h0, mul_zero])
      have hnotle : ¬ l ≤ (-mR - n).toNat := fun hle ↦ hfull ⟨hdiv.1, hdiv.2, hl1, hle⟩
      have hsub_eq : n - -(l : ℤ) = n + (l : ℤ) := by ring
      rw [hsub_eq]
      have hj₂_eq : (j₂ : ℤ) = Δ - (e : ℤ) * (n + (l : ℤ)) := by
        have h1 : (j₁ : ℤ) + (j₂ : ℤ) = Δ - (e : ℤ) * n := by
          have : (j₁ + j₂ : ℕ) = nodeWeight e Δ n := hjj
          have h2 : ((j₁ + j₂ : ℕ) : ℤ) = (nodeWeight e Δ n : ℤ) := by exact_mod_cast this
          rw [Nat.cast_add, hwn_cast] at h2; exact h2
        have h3 : (e : ℤ) * (l : ℤ) = (j₁ : ℤ) := by exact_mod_cast hlj
        linarith
      have hgt : -mR < n + (l : ℤ) := by omega
      have hcoeff0 : (PowerSeries.coeff j₂ h).coeff (n + (l : ℤ)) = 0 := by
        by_contra hne
        have hle_w := (nodeWeightedMem_iff_weight e Δ h).mp hh j₂ (n + (l : ℤ)) hne
        have hle_wZ : (nodeWeight e Δ (n + (l : ℤ)) : ℤ) ≤ (j₂ : ℤ) := by exact_mod_cast hle_w
        rw [nodeWeight_cast] at hle_wZ
        by_cases hlt_mL : n + (l : ℤ) < mL
        · have heq_w : (nodeWeight e Δ (n + (l : ℤ)) : ℤ) = (j₂ : ℤ) := by
            rw [nodeWeight_cast]; exact le_antisymm hle_wZ (by rw [hj₂_eq]; exact le_max_right _ _)
          have heq_nat : nodeWeight e Δ (n + (l : ℤ)) = j₂ := by exact_mod_cast heq_w
          exact hne (by simpa [nodeLeadCoeff, heq_nat] using hmid (n + (l : ℤ)) hgt hlt_mL)
        · have hge_mL : mL ≤ n + (l : ℤ) := by omega
          have hneg : Δ - (e : ℤ) * (n + (l : ℤ)) < 0 := by nlinarith
          omega
      rw [hcoeff0, mul_zero]
    · exfalso; exact hdiv ⟨hfull.1, hfull.2.1⟩
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun jj _ ↦ jj.1 / e)
    (fun l _ ↦ (e * l, nodeWeight e Δ n - e * l))
    ?_ ?_ ?_ ?_ ?_
  · intro jj hjj
    simp only [Finset.mem_filter] at hjj
    exact Finset.mem_Icc.mpr ⟨hjj.2.2.2.1, hjj.2.2.2.2⟩
  · intro l hl
    rw [Finset.mem_Icc] at hl
    have hel_le : e * l ≤ nodeWeight e Δ n := by
      have h1 : ((e * l : ℕ) : ℤ) ≤ (nodeWeight e Δ n : ℤ) := by
        rw [hwn_cast]; push_cast
        have hlZ : (l : ℤ) ≤ -mR - n := by omega
        nlinarith
      exact_mod_cast h1
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    have hel_ne : e * l ≠ 0 := mul_ne_zero (by omega) (by omega)
    refine ⟨Nat.add_sub_of_le hel_le, dvd_mul_right e l, hel_ne, ?_, ?_⟩
    · rw [Nat.mul_div_cancel_left l (by omega)]; exact hl.1
    · rw [Nat.mul_div_cancel_left l (by omega)]; exact hl.2
  · intro ⟨j₁, j₂⟩ hjj
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    have hmul : e * (j₁ / e) = j₁ := Nat.mul_div_cancel' hjj.2.1
    ext <;> dsimp <;> omega
  · intro l _
    exact Nat.mul_div_cancel_left l (by omega)
  · intro _ _; rfl

/-- `nodeLeadCoeff` of `liftLeftR0 p * h` at `n = -mR` (for `0 < mL + mR`) equals
`constantCoeff p * nodeLeadCoeff h (-mR)`. -/
theorem nodeLeadCoeff_liftLeftR0_mul_neg_mR {e : ℕ} (he : 1 ≤ e) {Δ mL mR : ℤ}
    {h : PowerSeries (LaurentSeries K)} (hh : nodeWeightedMem e Δ h)
    (hΔR : -(e : ℤ) * mR < Δ) (_hΔL : Δ < (e : ℤ) * mL)
    (_hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff e Δ h s = 0)
    (p : PowerSeries K) (n : ℤ) (hn : n ≤ -mR) :
    nodeLeadCoeff e Δ (liftLeftR0 p * h) n =
      PowerSeries.constantCoeff p * nodeLeadCoeff e Δ h n := by
  have hwn_cast : (nodeWeight e Δ n : ℤ) = Δ - (e : ℤ) * n := by
    rw [nodeWeight_cast]; exact max_eq_right (by nlinarith)
  simp only [nodeLeadCoeff, liftLeftR0, PowerSeries.coeff_C_mul, HahnSeries.coeff_mul]
  rw [Finset.sum_eq_single ((0 : ℤ), n)]
  · change (HahnSeries.ofPowerSeries ℤ K p).coeff ((0 : ℕ) : ℤ) * _ = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
  · intro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have ha_ne : (HahnSeries.ofPowerSeries ℤ K p).coeff a ≠ 0 := hab.1
    have ha0 : 0 ≤ a := by
      by_contra hlt; push Not at hlt
      exact ha_ne (ofPowerSeries_coeff_of_neg p hlt)
    have hapos : 0 < a := by
      by_contra h0; have : a = 0 := by omega
      apply hne; ext <;> dsimp <;> omega
    exfalso
    have hb_ne : (PowerSeries.coeff (nodeWeight e Δ n) h).coeff b ≠ 0 := hab.2.1
    have hle := hh (nodeWeight e Δ n) b hb_ne
    rw [hwn_cast] at hle
    have : (e : ℤ) * b + (Δ - (e : ℤ) * n) = Δ - (e : ℤ) * a := by
      have : b = n - a := by omega
      rw [this]; ring
    nlinarith
  · intro hnot
    by_cases h1 : PowerSeries.constantCoeff p = 0
    · change (HahnSeries.ofPowerSeries ℤ K p).coeff ((0 : ℕ) : ℤ) * _ = 0
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff, h1,
        zero_mul]
    · by_cases h2 : (PowerSeries.coeff (nodeWeight e Δ n) h).coeff n = 0
      · simp [h2]
      · exfalso; apply hnot
        refine Finset.mem_antidiagonal.mpr ⟨?_, h2, zero_add n⟩
        change (HahnSeries.ofPowerSeries ℤ K p).coeff ((0 : ℕ) : ℤ) ≠ 0
        rwa [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]

/-- `nodeLeadCoeff` of `q * h` vanishes on the middle band `-mR < n < mL` for every `q ∈ R_0`. -/
theorem nodeLeadCoeff_mul_mid_zero {e : ℕ} (he : 1 ≤ e) {Δ mL mR : ℤ}
    {q h : PowerSeries (LaurentSeries K)}
    (hq : nodeWeightedMem e 0 q) (hh : nodeWeightedMem e Δ h)
    (hΔR : -(e : ℤ) * mR < Δ) (hΔL : Δ < (e : ℤ) * mL)
    (hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff e Δ h s = 0)
    (n : ℤ) (hnL : -mR < n) (hnR : n < mL) :
    nodeLeadCoeff e Δ (q * h) n = 0 := by
  simp only [nodeLeadCoeff, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun ⟨j₁, j₂⟩ hjj ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ⟨r, s⟩ hrs ↦ ?_
  rw [Finset.mem_antidiagonal] at hrs
  have hq1 := (nodeWeightedMem_iff_weight e 0 q).mp hq j₁ r hrs.1
  have hh2 := (nodeWeightedMem_iff_weight e Δ h).mp hh j₂ s hrs.2.1
  have hsum_w : nodeWeight e 0 r + nodeWeight e Δ s = nodeWeight e Δ n := by
    have hle := hrs.2.2 ▸ nodeWeight_le_add (e := e) Δ r s
    omega
  have hj₂_eq : j₂ = nodeWeight e Δ s := by omega
  have hnr : (e : ℤ) * n = (e : ℤ) * r + (e : ℤ) * s := by rw [← hrs.2.2]; ring
  by_cases hsL : s < mL
  · by_cases hsR : -mR < s
    · exfalso; exact hrs.2.1 (by simpa [nodeLeadCoeff, hj₂_eq] using hmid s hsR hsL)
    · have hr_pos : 0 < r := by omega
      have hcast : (nodeWeight e 0 r : ℤ) + (nodeWeight e Δ s : ℤ) = (nodeWeight e Δ n : ℤ) := by
        exact_mod_cast hsum_w
      rw [nodeWeight_cast, nodeWeight_cast, nodeWeight_cast] at hcast
      have h1 : max (0 : ℤ) (0 - (e : ℤ) * r) = 0 := max_eq_left (by nlinarith)
      have h2 : max (0 : ℤ) (Δ - (e : ℤ) * s) = Δ - (e : ℤ) * s := max_eq_right (by nlinarith)
      rw [h1, h2, zero_add] at hcast
      have hlt : max (0 : ℤ) (Δ - (e : ℤ) * n) < Δ - (e : ℤ) * s :=
        max_lt (by nlinarith) (by nlinarith)
      linarith
  · have hs_ge : mL ≤ s := not_lt.mp hsL
    have hr_neg : r < 0 := by omega
    have hcast : (nodeWeight e 0 r : ℤ) + (nodeWeight e Δ s : ℤ) = (nodeWeight e Δ n : ℤ) := by
      exact_mod_cast hsum_w
    rw [nodeWeight_cast, nodeWeight_cast, nodeWeight_cast] at hcast
    have h1 : max (0 : ℤ) (0 - (e : ℤ) * r) = 0 - (e : ℤ) * r := max_eq_right (by nlinarith)
    have h2 : max (0 : ℤ) (Δ - (e : ℤ) * s) = 0 := max_eq_left (by nlinarith)
    rw [h1, h2, add_zero] at hcast
    have hlt : max (0 : ℤ) (Δ - (e : ℤ) * n) < 0 - (e : ℤ) * r :=
      max_lt (by nlinarith) (by nlinarith)
    linarith

end NodeAnnulusDivision

end AlgebraicGeometry
