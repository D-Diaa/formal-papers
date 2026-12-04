module

public import PaperLib.NumberTheory.LSeries.SubringZeta.Counting
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Dirichlet

import Mathlib.Data.ZMod.QuotientGroup

/-!
# Subring Zeta Functions, Local Euler Factors, and Low-Rank Evaluations

This module defines the subring zeta function $\zeta_{\mathbb{Z}^n}(s) = \sum_{k=1}^\infty f_n(k)
k^{-s}$ and its local Euler factors $Z_{\mathbb{Z}^n, p}(s) = \sum_{e=0}^\infty f_n(p^e) p^{-es}$,
proves the Euler product expansion across rational primes whenever the Dirichlet series converges
absolutely, identifies $\zeta_{\mathbb{Z}^0}(s) = \zeta_{\mathbb{Z}^1}(s) = 1$ and
$\zeta_{\mathbb{Z}^2}(s) = \zeta(s)$, and establishes concrete evaluations $f_3(2) = 3$ and
$f_2(6) = 1$.

## Main declarations

- `NumberTheory.subringZeta`, `NumberTheory.subringZeta_def`,
  `NumberTheory.subringZetaLocal`, `NumberTheory.subringZetaLocal_def`:
  subring zeta Dirichlet series and local Euler factors at rational primes.
- `NumberTheory.hasProd_subringZetaLocal_of_LSeriesSummable`,
  `NumberTheory.subringZeta_eq_tprod_of_LSeriesSummable`:
  Euler product expansion in `HasProd` and `tprod` forms.
- `NumberTheory.subringZetaLocal_zero_dim`, `NumberTheory.subringZetaLocal_one`,
  `NumberTheory.subringZeta_zero_dim_eq_one`, `NumberTheory.subringZeta_one_eq_one`,
  `NumberTheory.LSeriesSummable_subringCount_two_iff`, `NumberTheory.subringZetaLocal_two`,
  `NumberTheory.subringZeta_two_eq_riemannZeta`:
  exact formulas in dimensions $n \in \{0, 1, 2\}$.
- `NumberTheory.subringCount_three_two_eq_three`, `NumberTheory.subringCount_two_six`:
  concrete subring count evaluations $f_3(2) = 3$ and $f_2(6) = 1$.
-/

namespace NumberTheory

section SubringZeta

open Complex

/-- The subring zeta function of $\mathbb{Z}^n$, defined as the Dirichlet series
$\zeta_{\mathbb{Z}^n}(s) = \sum_{k=1}^\infty f_n(k) k^{-s}$ via `LSeries`. -/
@[expose] public noncomputable def subringZeta (n : ℕ) (s : ℂ) : ℂ :=
  LSeries (fun k ↦ (subringCount n k : ℂ)) s

/-- Definitional unfolding of `NumberTheory.subringZeta`. -/
public lemma subringZeta_def (n : ℕ) (s : ℂ) :
    subringZeta n s = LSeries (fun k ↦ (subringCount n k : ℂ)) s := rfl

/-- The local Euler factor at prime $p$ of the subring zeta function of $\mathbb{Z}^n$:
$\sum_{e=0}^\infty f_n(p^e) p^{-es}$. -/
@[expose] public noncomputable def subringZetaLocal (n p : ℕ) (s : ℂ) : ℂ :=
  ∑' e : ℕ, (subringCount n (p ^ e) : ℂ) * (p : ℂ) ^ (-(e : ℂ) * s)

/-- Definitional unfolding of `NumberTheory.subringZetaLocal`. -/
public lemma subringZetaLocal_def (n p : ℕ) (s : ℂ) :
    subringZetaLocal n p s = ∑' e : ℕ, (subringCount n (p ^ e) : ℂ) * (p : ℂ) ^ (-(e : ℂ) * s) :=
  rfl

private lemma term_subringCount_prime_pow {n p e : ℕ} (hp : p.Prime) (s : ℂ) :
    LSeries.term (fun k ↦ (subringCount n k : ℂ)) s (p ^ e) =
      (subringCount n (p ^ e) : ℂ) * (p : ℂ) ^ (-(e : ℂ) * s) := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  rw [LSeries.term_of_ne_zero hpe, div_eq_mul_inv, Nat.cast_pow,
    ← natCast_cpow_natCast_mul p e s, ← cpow_neg, neg_mul]

/-- Euler product (`HasProd` form) for `NumberTheory.subringZeta`: whenever the Dirichlet series
of $f_n$ converges absolutely at $s \in \mathbb{C}$, the infinite product over primes of the local
Euler factors `NumberTheory.subringZetaLocal n p s` converges to
`NumberTheory.subringZeta n s`. -/
public theorem hasProd_subringZetaLocal_of_LSeriesSummable {n : ℕ} {s : ℂ}
    (hsum : LSeriesSummable (fun k ↦ (subringCount n k : ℂ)) s) :
    HasProd (fun p : Nat.Primes ↦ subringZetaLocal n p s) (subringZeta n s) := by
  let g : ℕ → ℂ := LSeries.term (fun k ↦ (subringCount n k : ℂ)) s
  have hg₁ : g 1 = 1 := by
    simp [g]
  have hg_mul : ∀ {k₁ k₂ : ℕ}, Nat.Coprime k₁ k₂ → g (k₁ * k₂) = g k₁ * g k₂ := by
    intro k₁ k₂ hk
    rcases eq_or_ne k₁ 0 with rfl | hk₁
    · simp [g]
    rcases eq_or_ne k₂ 0 with rfl | hk₂
    · simp [g]
    have h12 : k₁ * k₂ ≠ 0 := mul_ne_zero hk₁ hk₂
    simp only [g, LSeries.term_of_ne_zero hk₁, LSeries.term_of_ne_zero hk₂,
      LSeries.term_of_ne_zero h12, subringCount_mul_of_coprime n hk, Nat.cast_mul,
      natCast_mul_natCast_cpow]
    ring
  have hg_norm : Summable (fun k ↦ ‖g k‖) := hsum.norm
  have h_ep := EulerProduct.eulerProduct_hasProd hg₁ hg_mul hg_norm (LSeries.term_zero _ s)
  change HasProd (fun p : Nat.Primes ↦ ∑' e : ℕ, g ((p : ℕ) ^ e)) (subringZeta n s) at h_ep
  refine h_ep.congr_fun fun p ↦ ?_
  dsimp only [g, subringZetaLocal]
  exact tsum_congr fun e ↦ (term_subringCount_prime_pow p.2 s).symm

/-- Euler product (`tprod` form) for `NumberTheory.subringZeta`: whenever the Dirichlet series of
$f_n$ converges absolutely at $s \in \mathbb{C}$,
$\zeta_{\mathbb{Z}^n}(s) = \prod_p Z_{\mathbb{Z}^n, p}(s)$. -/
public theorem subringZeta_eq_tprod_of_LSeriesSummable {n : ℕ} {s : ℂ}
    (hsum : LSeriesSummable (fun k ↦ (subringCount n k : ℂ)) s) :
    subringZeta n s = ∏' p : Nat.Primes, subringZetaLocal n p s :=
  (hasProd_subringZetaLocal_of_LSeriesSummable hsum).tprod_eq.symm

/-- In dimension $n = 0$, the local Euler factor at every prime $p$ equals $1$ for all
$s \in \mathbb{C}$. -/
@[simp]
public theorem subringZetaLocal_zero_dim {p : ℕ} (hp : p.Prime) (s : ℂ) :
    subringZetaLocal 0 p s = 1 := by
  rw [subringZetaLocal_def]
  have hterm : (fun e : ℕ ↦ (subringCount 0 (p ^ e) : ℂ) * (p : ℂ) ^ (-(e : ℂ) * s)) =
      fun e : ℕ ↦ if e = 0 then 1 else 0 := by
    ext e
    rcases e with _ | e
    · simp
    · have hgt : 1 < p ^ (e + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero e)
      simp [subringCount_zero_dim hgt]
  rw [hterm, tsum_ite_eq]

/-- In dimension $n = 1$, the local Euler factor at every prime $p$ equals $1$ for all
$s \in \mathbb{C}$. -/
@[simp]
public theorem subringZetaLocal_one {p : ℕ} (hp : p.Prime) (s : ℂ) :
    subringZetaLocal 1 p s = 1 := by
  rw [subringZetaLocal_def]
  have hterm : (fun e : ℕ ↦ (subringCount 1 (p ^ e) : ℂ) * (p : ℂ) ^ (-(e : ℂ) * s)) =
      fun e : ℕ ↦ if e = 0 then 1 else 0 := by
    ext e
    rcases e with _ | e
    · simp
    · have hgt : 1 < p ^ (e + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero e)
      simp [subringCount_one_dim hgt]
  rw [hterm, tsum_ite_eq]

/-- In dimension $n = 0$, the subring zeta function equals $1$ for all $s \in \mathbb{C}$. -/
@[simp]
public theorem subringZeta_zero_dim_eq_one (s : ℂ) : subringZeta 0 s = 1 := by
  rw [subringZeta_def]
  have hcongr : LSeries (fun k ↦ (subringCount 0 k : ℂ)) s = LSeries LSeries.delta s := by
    refine LSeries_congr (fun {k} hk ↦ ?_) s
    rcases eq_or_ne k 1 with rfl | hk1
    · simp [LSeries.delta]
    · have hgt : 1 < k := lt_of_le_of_ne (Nat.pos_of_ne_zero hk) hk1.symm
      simp [subringCount_zero_dim hgt, LSeries.delta, hk1]
  rw [hcongr, LSeries_delta, Pi.one_apply]

/-- In dimension $n = 1$, the subring zeta function equals $1$ for all $s \in \mathbb{C}$. -/
@[simp]
public theorem subringZeta_one_eq_one (s : ℂ) : subringZeta 1 s = 1 := by
  rw [subringZeta_def]
  have hcongr : LSeries (fun k ↦ (subringCount 1 k : ℂ)) s = LSeries LSeries.delta s := by
    refine LSeries_congr (fun {k} hk ↦ ?_) s
    rcases eq_or_ne k 1 with rfl | hk1
    · simp [LSeries.delta]
    · have hgt : 1 < k := lt_of_le_of_ne (Nat.pos_of_ne_zero hk) hk1.symm
      simp [subringCount_one_dim hgt, LSeries.delta, hk1]
  rw [hcongr, LSeries_delta, Pi.one_apply]

/-- In dimension $n = 2$, the Dirichlet series of $f_2$ is summable at $s \in \mathbb{C}$ if and
only if $\mathrm{Re}(s) > 1$. -/
public theorem LSeriesSummable_subringCount_two_iff {s : ℂ} :
    LSeriesSummable (fun k ↦ (subringCount 2 k : ℂ)) s ↔ 1 < s.re := by
  have hcongr : ∀ {k : ℕ}, k ≠ 0 → (subringCount 2 k : ℂ) = (1 : ℕ → ℂ) k := fun {k} hk ↦ by
    simp [subringCount_two (Nat.pos_of_ne_zero hk)]
  exact (LSeriesSummable_congr s hcongr).trans LSeriesSummable_one_iff

/-- In dimension $n = 2$, for any prime $p$ and $\mathrm{Re}(s) > 1$, the local Euler factor
equals $(1 - p^{-s})^{-1}$. -/
public theorem subringZetaLocal_two {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    subringZetaLocal 2 p s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [subringZetaLocal_def]
  have hterm : ∀ e : ℕ,
      (subringCount 2 (p ^ e) : ℂ) * (p : ℂ) ^ (-(e : ℂ) * s) = ((p : ℂ) ^ (-s)) ^ e := by
    intro e
    have hpe : 0 < p ^ e := pow_pos hp.pos e
    rw [subringCount_two hpe, Nat.cast_one, one_mul, neg_mul, ← mul_neg, cpow_nat_mul]
  simp_rw [hterm]
  refine tsum_geometric_of_norm_lt_one ?_
  rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

/-- In dimension $n = 2$, for $\mathrm{Re}(s) > 1$, the subring zeta function of $\mathbb{Z}^2$
coincides with the Riemann zeta function $\zeta(s)$. -/
public theorem subringZeta_two_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    subringZeta 2 s = riemannZeta s := by
  rw [subringZeta_def]
  have hcongr : ∀ {k : ℕ}, k ≠ 0 → (subringCount 2 k : ℂ) = (1 : ℕ → ℂ) k := fun {k} hk ↦ by
    simp [subringCount_two (Nat.pos_of_ne_zero hk)]
  rw [LSeries_congr hcongr s, LSeries_one_eq_riemannZeta hs]

end SubringZeta

section Examples

private lemma mem_zsmul_basis_iff_even {S : Subring (Fin 3 → ℤ)}
    (hS : S.toAddSubgroup.index = 2) {e : Fin 3 → ℤ} (he : e ∉ S) (m : ℤ) :
    m • e ∈ S ↔ (2 : ℤ) ∣ m := by
  have he2 : (2 : ℕ) • e ∈ S := nsmul_mem_of_index_eq hS e
  constructor
  · intro hm
    have hdiv : 2 * (m / 2) + m % 2 = m := by omega
    have hm_eq : m • e = (m / 2) • ((2 : ℕ) • e) + (m % 2) • e := by
      ext t
      simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, nsmul_eq_mul]
      calc
        m * e t = (2 * (m / 2) + m % 2) * e t := by rw [hdiv]
        _ = m / 2 * ((2 : ℤ) * e t) + m % 2 * e t := by ring
    rw [hm_eq] at hm
    have hrem : (m % 2) • e ∈ S := by
      have hsub := S.sub_mem hm (S.zsmul_mem he2 (m / 2))
      simpa using hsub
    rcases Int.emod_two_eq_zero_or_one m with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · rw [h1, one_smul] at hrem
      exact (he hrem).elim
  · rintro ⟨c, rfl⟩
    have hc : (2 * c) • e = c • ((2 : ℕ) • e) := by
      ext t
      simp only [Pi.smul_apply]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [hc]
    exact S.zsmul_mem he2 c

private lemma subring_three_two_of_basis {S : Subring (Fin 3 → ℤ)}
    (hS : S.toAddSubgroup.index = 2) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hkS : Pi.single k (1 : ℤ) ∈ S) (hiS : Pi.single i (1 : ℤ) ∉ S) :
    S = pairSubring 3 2 i j := by
  let ei : Fin 3 → ℤ := Pi.single i 1
  let ej : Fin 3 → ℤ := Pi.single j 1
  let ek : Fin 3 → ℤ := Pi.single k 1
  have hsum_one : ei + ej + ek = (1 : Fin 3 → ℤ) := by
    ext t
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases t <;> simp_all [ei, ej, ek]
  have heij : ei + ej ∈ S := by
    have hsub : ei + ej = (1 : Fin 3 → ℤ) - ek := eq_sub_of_add_eq hsum_one
    rw [hsub]
    exact S.sub_mem S.one_mem hkS
  ext x
  rw [mem_pairSubring, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hx_decomp : x = (x i - x j) • ei + ((x j) • (ei + ej) + (x k) • ek) := by
    ext t
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases t <;> simp_all [ei, ej, ek]
  have hx_base : (x j) • (ei + ej) + (x k) • ek ∈ S :=
    S.add_mem (S.zsmul_mem heij (x j)) (S.zsmul_mem hkS (x k))
  have hx_mem : x ∈ S ↔ (x i - x j) • ei ∈ S := by
    constructor
    · intro hx
      have hsub := S.sub_mem hx hx_base
      have hdiff : x - ((x j) • (ei + ej) + (x k) • ek) = (x i - x j) • ei := by
        conv_lhs => arg 1; rw [hx_decomp]
        abel
      rwa [hdiff] at hsub
    · intro hx
      rw [hx_decomp]
      exact S.add_mem hx hx_base
  rw [hx_mem, mem_zsmul_basis_iff_even hS hiS (x i - x j), dvd_sub_comm]
  norm_cast

/-- Concrete evaluation: there are exactly $3$ unital subrings of $\mathbb{Z}^3$ of index $2$,
namely $\{x \in \mathbb{Z}^3 \mid x_i \equiv x_j \pmod{2}\}$ for the three pairs
$\{0, 1\}, \{0, 2\}, \{1, 2\}$. -/
public theorem subringCount_three_two_eq_three : subringCount 3 2 = 3 := by
  have h2 : 0 < 2 := by decide
  rw [subringCount_eq_natCard h2]
  let f : Fin 3 → {S : Subring (Fin 3 → ℤ) // S.toAddSubgroup.index = 2}
    | 0 => ⟨pairSubring 3 2 1 2, pairSubring_index h2 (by decide)⟩
    | 1 => ⟨pairSubring 3 2 0 2, pairSubring_index h2 (by decide)⟩
    | 2 => ⟨pairSubring 3 2 0 1, pairSubring_index h2 (by decide)⟩
  have hf_mem : ∀ a : Fin 3, (Pi.single a (1 : ℤ) : Fin 3 → ℤ) ∈ (f a).1 := by
    intro a; fin_cases a <;> simp [f]
  have hf_not : ∀ a b : Fin 3, a ≠ b → (Pi.single a (1 : ℤ) : Fin 3 → ℤ) ∉ (f b).1 := by
    intro a b hne; fin_cases a <;> fin_cases b <;> simp_all [f]
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hmem := hf_mem a
    rw [hab] at hmem
    exact hf_not a b hne hmem
  have hf_surj : Function.Surjective f := by
    rintro ⟨S, hS⟩
    let e0 : Fin 3 → ℤ := Pi.single 0 1
    let e1 : Fin 3 → ℤ := Pi.single 1 1
    let e2 : Fin 3 → ℤ := Pi.single 2 1
    have hsum1 : e0 + e1 + e2 = (1 : Fin 3 → ℤ) := by
      ext t; fin_cases t <;> simp [e0, e1, e2]
    have hnot_all : ¬(e0 ∈ S ∧ e1 ∈ S ∧ e2 ∈ S) := by
      rintro ⟨h0, h1, h2'⟩
      have htop : S = ⊤ := S.eq_top_iff'.mpr fun x ↦ by
        have hx : x = x 0 • e0 + x 1 • e1 + x 2 • e2 := by
          ext t; fin_cases t <;> simp [e0, e1, e2]
        rw [hx]
        exact S.add_mem (S.add_mem (S.zsmul_mem h0 (x 0)) (S.zsmul_mem h1 (x 1)))
          (S.zsmul_mem h2' (x 2))
      have : S.toAddSubgroup.index = 1 := by simp [htop]
      omega
    have hmem_of_not : ∀ a b, a ∉ S → b ∉ S → a + b ∈ S := fun a b ha hb ↦
      (AddSubgroup.add_mem_iff_of_index_two hS).mpr (by simp [ha, hb])
    by_cases h0 : e0 ∈ S
    · have h1 : e1 ∉ S := fun h1' ↦ by
        have h2' : e2 ∈ S := by
          have : e2 = (1 : Fin 3 → ℤ) - (e0 + e1) := eq_sub_of_add_eq' hsum1
          rw [this]
          exact S.sub_mem S.one_mem (S.add_mem h0 h1')
        exact hnot_all ⟨h0, h1', h2'⟩
      refine ⟨0, Subtype.ext ?_⟩
      exact (subring_three_two_of_basis hS (by decide) (by decide) (by decide) h0 h1).symm
    · by_cases h1 : e1 ∈ S
      · refine ⟨1, Subtype.ext ?_⟩
        exact (subring_three_two_of_basis hS (by decide) (by decide) (by decide) h1 h0).symm
      · have h2' : e2 ∈ S := by
          have : e2 = (1 : Fin 3 → ℤ) - (e0 + e1) := eq_sub_of_add_eq' hsum1
          rw [this]
          exact S.sub_mem S.one_mem (hmem_of_not e0 e1 h0 h1)
        refine ⟨2, Subtype.ext ?_⟩
        exact (subring_three_two_of_basis hS (by decide) (by decide) (by decide) h2' h0).symm
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  simpa using hcard.symm

/-- Concrete evaluation: there is a unique unital subring of $\mathbb{Z}^2$ of index $6$,
so $f_2(6) = 1$. -/
public theorem subringCount_two_six : subringCount 2 6 = 1 :=
  subringCount_two (by decide)

end Examples

end NumberTheory
