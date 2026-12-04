module

public import PaperLib.NumberTheory.MultipleZeta.FiniteBernoulli
public import Mathlib.Data.Fintype.Pi

import Mathlib.FieldTheory.Finite.Basic

/-!
# Integer-Exponent Finite Multiple Zeta Values and Finite Multiple Omega Values

This module extends finite multiple harmonic sums and classical finite multiple zeta values in the
Kontsevich--Kaneko--Zagier $\mathbb{Q}$-algebra $\mathcal{A}$ to arbitrary integer exponents
$\bm{k} \in \mathbb{Z}^r$, proves Komori's depth-two non-positive evaluation via cyclic-group
power-sum cancellation and Faulhaber--Bernoulli congruences, and develops finite multiple omega
sums $\omega_n^{(K)}(\bm{k})$ and finite multiple omega values
$\omega_{\mathcal{A}}(\bm{k}) \in \mathcal{A}$ (depths $0, 1, 2, 3$ and non-positive triples).

## Main declarations

- `MultipleZeta.truncatedMultipleHarmonicIntSum`: integer-exponent truncated multiple harmonic sum
  $H_M^{(K)}(k_1, \dots, k_r) = \sum_{1 \le n_1 < \dots < n_r \le M} \prod_{j=1}^r (n_j : K)^{-k_j}$
  over any field $K$.
- `MultipleZeta.finiteMultipleZetaInt`: integer-exponent finite multiple zeta value
  $\zeta_{\mathcal{A}}(k_1, \dots, k_r) \in \mathcal{A}$.
- `MultipleZeta.sum_Icc_zmod_zpow_eq_zero`: cyclic-group power-sum vanishing
  $\sum_{x=1}^{p-1} x^d = 0$ in $\mathbb{Z}/p\mathbb{Z}$ for $(p - 1) \nmid d$.
- `MultipleZeta.finiteMultipleZetaInt_neg_pair`: Komori's depth-two non-positive FMZV evaluation
  $\zeta_{\mathcal{A}}(-a, -b) = \delta_{a,0}\delta_{b,0}$.
- `MultipleZeta.finiteOmegaSum`: finite multiple omega sum
  $\omega_n^{(K)}(k_1, \dots, k_r) = \sum_{n_1+\dots+n_r=n,\, n_j \ge 1}
  \prod_{j=1}^r (n_j : K)^{-k_j}$ over any field $K$.
- `MultipleZeta.finiteMultipleOmega`: finite multiple omega value
  $\omega_{\mathcal{A}}(k_1, \dots, k_r) \in \mathcal{A}$ (totalized to $0$ at depth $1$).
- `MultipleZeta.finiteMultipleOmega_pair_of_add_ne_zero`: depth-two vanishing
  $\omega_{\mathcal{A}}(k_1, k_2) = 0$ whenever $k_1 + k_2 \ne 0$.
- `MultipleZeta.finiteMultipleOmega_zero_mid`: middle-zero specialization
  $\omega_{\mathcal{A}}(k_1, 0, k_3) = (-1)^{k_3} \cdot \zeta_{\mathcal{A}}(k_1, k_3)$.
- `MultipleZeta.finiteMultipleOmega_neg_triple_eq_sum`,
  `MultipleZeta.finiteMultipleOmega_neg_triple`: binomial reduction of
  $\omega_{\mathcal{A}}(-m_1, -m_2, -m_3)$ to depth-two FMZVs and its evaluation
  $\omega_{\mathcal{A}}(-m_1, -m_2, -m_3) = \delta_{m_1,0}\delta_{m_2,0}\delta_{m_3,0}$.
-/

@[expose] public section

namespace MultipleZeta

/-! ### Section 1: Integer-Exponent Truncated Multiple Harmonic Sums and FMZVs -/

section TruncatedMultipleHarmonicIntSum

/-- Integer-exponent truncated multiple harmonic sum
$H_M^{(K)}(k_1, \dots, k_r) = \sum_{1 \le n_1 < \dots < n_r \le M}
  \prod_{j=1}^r (n_j : K)^{-k_j}$
over a field $K$, with $H_M^{(K)}(\varnothing) = 1$. -/
def truncatedMultipleHarmonicIntSum (K : Type*) [Field K] (M : ℕ) (k : List ℤ) : K :=
  ∑ s ∈ (Finset.powersetCard k.length (Finset.Icc 1 M)).attach,
    ∏ j : Fin k.length,
      ((s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 j : ℕ) : K) ^ (-k[j.1])

/-- Definitional expansion of `truncatedMultipleHarmonicIntSum`. -/
lemma truncatedMultipleHarmonicIntSum_def (K : Type*) [Field K] (M : ℕ) (k : List ℤ) :
    truncatedMultipleHarmonicIntSum K M k =
      ∑ s ∈ (Finset.powersetCard k.length (Finset.Icc 1 M)).attach,
        ∏ j : Fin k.length,
          ((s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 j : ℕ) : K) ^ (-k[j.1]) :=
  rfl

/-- At the empty list `[]`, `truncatedMultipleHarmonicIntSum K M []` equals $1$. -/
@[simp, grind =]
theorem truncatedMultipleHarmonicIntSum_nil (K : Type*) [Field K] (M : ℕ) :
    truncatedMultipleHarmonicIntSum K M [] = 1 := by
  simp only [truncatedMultipleHarmonicIntSum_def, List.length_nil, Finset.univ_eq_empty,
    Finset.prod_empty, Finset.sum_const, Finset.card_attach, Finset.powersetCard_zero,
    Finset.card_singleton, one_smul]

/-- When $M < k.\mathrm{length}$, there are no $k.\mathrm{length}$-element subsets of
$\{1, \dots, M\}$, so `truncatedMultipleHarmonicIntSum K M k` vanishes. -/
theorem truncatedMultipleHarmonicIntSum_of_lt (K : Type*) [Field K] {M : ℕ} {k : List ℤ}
    (h : M < k.length) :
    truncatedMultipleHarmonicIntSum K M k = 0 := by
  rw [truncatedMultipleHarmonicIntSum_def]
  have hemp : Finset.powersetCard k.length (Finset.Icc 1 M) = ∅ := by
    apply Finset.powersetCard_eq_empty.mpr
    simpa only [Nat.card_Icc, add_tsub_cancel_right] using h
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  exact False.elim (by simpa only [hemp, Finset.notMem_empty] using s.2)

private lemma orderEmbOfFin_insert_gt_Icc {t : Finset ℕ} {r M : ℕ} (ht : t ⊆ Finset.Icc 1 M)
    (hcard : t.card = r) (hnotMem : M + 1 ∉ t) :
    (↑((insert (M + 1) t).orderEmbOfFin
        (by rw [Finset.card_insert_of_notMem hnotMem, hcard])) : Fin (r + 1) → ℕ) =
      Fin.snoc (t.orderEmbOfFin hcard) (M + 1) := by
  symm
  refine Finset.orderEmbOfFin_unique _ (fun x ↦ ?_) (fun i j hij ↦ ?_)
  · refine Fin.lastCases ?_ (fun i ↦ ?_) x <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Finset.mem_insert, Finset.orderEmbOfFin_mem,
        true_or, or_true]
  · induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
    | cast i₀ =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hmem : t.orderEmbOfFin hcard i₀ ∈ Finset.Icc 1 M :=
          ht (Finset.orderEmbOfFin_mem t hcard i₀)
        exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hmem).2
      | cast j₀ =>
        simp only [Fin.snoc_castSucc]
        exact (t.orderEmbOfFin hcard).strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Upper-bound step recurrence for `truncatedMultipleHarmonicIntSum` on
$k \mathbin{+\!\!+} [a]$. -/
@[simp, grind =]
theorem truncatedMultipleHarmonicIntSum_succ (K : Type*) [Field K] (M : ℕ)
    (k : List ℤ) (a : ℤ) :
    truncatedMultipleHarmonicIntSum K (M + 1) (k ++ [a]) =
      truncatedMultipleHarmonicIntSum K M (k ++ [a]) +
        truncatedMultipleHarmonicIntSum K M k * ((M + 1 : K) ^ (-a)) := by
  have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : M + 1 ∉ Finset.Icc 1 M := by
    simp only [Finset.mem_Icc]
    omega
  let r := k.length
  have hlen : (k ++ [a]).length = r + 1 := by simp [r]
  have hpow : Finset.powersetCard (k ++ [a]).length (Finset.Icc 1 (M + 1)) =
      Finset.powersetCard (k ++ [a]).length (Finset.Icc 1 M) ∪
        (Finset.powersetCard r (Finset.Icc 1 M)).image (insert (M + 1)) := by
    rw [hlen, hIcc, Finset.powersetCard_succ_insert hnotMem r]
  have hdisj : Disjoint (Finset.powersetCard (k ++ [a]).length (Finset.Icc 1 M))
      ((Finset.powersetCard r (Finset.Icc 1 M)).image (insert (M + 1))) := by
    rw [Finset.disjoint_left]
    rintro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₂ with ⟨t, _, rfl⟩
    exact hnotMem ((Finset.mem_powersetCard.mp hs₁).1 (Finset.mem_insert_self _ _))
  rw [truncatedMultipleHarmonicIntSum_def, truncatedMultipleHarmonicIntSum_def,
    truncatedMultipleHarmonicIntSum_def]
  let g : Finset ℕ → K := fun s ↦
    if hs : s.card = (k ++ [a]).length then
      ∏ j : Fin (k ++ [a]).length,
        ((s.orderEmbOfFin hs j : ℕ) : K) ^ (-(k ++ [a])[j.1])
    else 0
  have hattach_eq : ∀ I : Finset ℕ,
      (∑ s ∈ (Finset.powersetCard (k ++ [a]).length I).attach,
        ∏ j : Fin (k ++ [a]).length,
          ((s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 j : ℕ) : K) ^
            (-(k ++ [a])[j.1])) =
        ∑ s ∈ Finset.powersetCard (k ++ [a]).length I, g s := fun I ↦ by
    rw [← Finset.sum_attach (Finset.powersetCard (k ++ [a]).length I) g]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [g, (Finset.mem_powersetCard.mp s.2).2, dite_true]
  rw [hattach_eq, hattach_eq, hpow, Finset.sum_union hdisj, Finset.sum_mul]
  congr 1
  have hinj :
      Set.InjOn (insert (M + 1))
        (Finset.powersetCard r (Finset.Icc 1 M) : Set (Finset ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hn₁ : M + 1 ∉ t₁ := fun h ↦ hnotMem ((Finset.mem_powersetCard.mp ht₁).1 h)
    have hn₂ : M + 1 ∉ t₂ := fun h ↦ hnotMem ((Finset.mem_powersetCard.mp ht₂).1 h)
    simpa only [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using
      congr_arg (Finset.erase · (M + 1)) heq
  rw [Finset.sum_image hinj,
    ← Finset.sum_attach (Finset.powersetCard r (Finset.Icc 1 M))
      (fun t ↦ g (insert (M + 1) t))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht_sub : t.1 ⊆ Finset.Icc 1 M := (Finset.mem_powersetCard.mp t.2).1
  have ht_card : t.1.card = r := (Finset.mem_powersetCard.mp t.2).2
  have ht_notMem : M + 1 ∉ t.1 := fun h ↦ hnotMem (ht_sub h)
  have hins_card : (insert (M + 1) t.1).card = (k ++ [a]).length := by
    rw [Finset.card_insert_of_notMem ht_notMem, ht_card, hlen]
  simp only [g, hins_card, dite_true]
  let e : Fin (r + 1) ≃ Fin (k ++ [a]).length := finCongr hlen.symm
  rw [← e.prod_comp, Fin.prod_univ_castSucc]
  have hins_r : (insert (M + 1) t.1).card = r + 1 := hlen ▸ hins_card
  have hemb := orderEmbOfFin_insert_gt_Icc ht_sub ht_card ht_notMem
  have horder_eq : ∀ j : Fin (r + 1),
      (insert (M + 1) t.1).orderEmbOfFin hins_card (e j) =
        (insert (M + 1) t.1).orderEmbOfFin hins_r j := by
    intro j
    have he_mono : StrictMono e := fun _ _ h ↦ h
    exact congr_fun (Finset.orderEmbOfFin_unique hins_r
      (fun x ↦ Finset.orderEmbOfFin_mem (insert (M + 1) t.1) hins_card (e x))
      (((insert (M + 1) t.1).orderEmbOfFin hins_card).strictMono.comp he_mono)) j
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hemb_i : (insert (M + 1) t.1).orderEmbOfFin hins_card (e i.castSucc) =
        t.1.orderEmbOfFin ht_card i := by
      rw [horder_eq i.castSucc]
      simpa only [Fin.snoc_castSucc] using congr_fun hemb i.castSucc
    have hget : (k ++ [a])[(e i.castSucc).1] = k[i.1] := List.getElem_append_left i.2
    rw [hemb_i, hget]
  · have hemb_last : (insert (M + 1) t.1).orderEmbOfFin hins_card (e (Fin.last r)) = M + 1 := by
      rw [horder_eq (Fin.last r)]
      simpa only [Fin.snoc_last] using congr_fun hemb (Fin.last r)
    have hget_last : (k ++ [a])[(e (Fin.last r)).1] = a := by
      change (k ++ [a])[k.length] = a
      simp only [List.getElem_append_right (le_refl k.length), Nat.sub_self,
        List.getElem_cons_zero]
    rw [hemb_last, hget_last, Nat.cast_succ]

/-- Explicit depth-one formula for `truncatedMultipleHarmonicIntSum`. -/
@[simp, grind =]
theorem truncatedMultipleHarmonicIntSum_singleton (K : Type*) [Field K] (M : ℕ) (k₀ : ℤ) :
    truncatedMultipleHarmonicIntSum K M [k₀] = ∑ m ∈ Finset.Icc 1 M, (m : K) ^ (-k₀) := by
  induction M with
  | zero =>
    rw [truncatedMultipleHarmonicIntSum_of_lt K (by simp), Finset.Icc_eq_empty_of_lt (by decide),
      Finset.sum_empty]
  | succ M ih =>
    have hsing : ([k₀] : List ℤ) = [] ++ [k₀] := rfl
    rw [hsing, truncatedMultipleHarmonicIntSum_succ, ← hsing, ih,
      truncatedMultipleHarmonicIntSum_nil, one_mul,
      Finset.sum_Icc_succ_top (Nat.succ_pos M), Nat.cast_succ]

/-- Explicit depth-two formula for `truncatedMultipleHarmonicIntSum`. -/
theorem truncatedMultipleHarmonicIntSum_pair (K : Type*) [Field K] (M : ℕ) (k₁ k₂ : ℤ) :
    truncatedMultipleHarmonicIntSum K M [k₁, k₂] =
      ∑ m₂ ∈ Finset.Icc 1 M, ∑ m₁ ∈ Finset.Icc 1 (m₂ - 1),
        (m₁ : K) ^ (-k₁) * (m₂ : K) ^ (-k₂) := by
  induction M with
  | zero =>
    rw [truncatedMultipleHarmonicIntSum_of_lt K (by simp), Finset.Icc_eq_empty_of_lt (by decide),
      Finset.sum_empty]
  | succ M ih =>
    have hpair : ([k₁, k₂] : List ℤ) = [k₁] ++ [k₂] := rfl
    rw [hpair, truncatedMultipleHarmonicIntSum_succ, ← hpair, ih,
      truncatedMultipleHarmonicIntSum_singleton, Finset.sum_mul,
      Finset.sum_Icc_succ_top (Nat.succ_pos M), Nat.add_sub_cancel, Nat.cast_succ]

/-- Compatibility of `truncatedMultipleHarmonicIntSum` on natural-number lists with
`truncatedMultipleHarmonicList`. -/
theorem truncatedMultipleHarmonicIntSum_map_natCast (K : Type*) [Field K] (M : ℕ) (k : List ℕ) :
    truncatedMultipleHarmonicIntSum K M (k.map Nat.cast) = truncatedMultipleHarmonicList K M k := by
  induction k using List.reverseRecOn generalizing M with
  | nil =>
    simp only [List.map_nil, truncatedMultipleHarmonicIntSum_nil,
      truncatedMultipleHarmonicList_nil]
  | append_singleton k a ih =>
    rw [List.map_append, List.map_singleton]
    induction M with
    | zero =>
      rw [truncatedMultipleHarmonicIntSum_of_lt K (by simp), truncatedMultipleHarmonicList_def,
        truncatedMultipleHarmonicSum_zero_of_pos K (by simp)]
    | succ M ihM =>
      rw [truncatedMultipleHarmonicIntSum_succ, truncatedMultipleHarmonicList_succ_append_singleton,
        ihM, ih M, zpow_neg, zpow_natCast]

end TruncatedMultipleHarmonicIntSum

/-! ### Section 2: Cyclic-Group Power-Sum Vanishing and Komori's Depth-Two Evaluation -/

section KomoriDepthTwo

/-- Cyclic-group power-sum vanishing in $\mathbb{Z}/p\mathbb{Z}$: for every prime $p$ and integer
$d \in \mathbb{Z}$ not divisible by $p - 1$,
$\sum_{x=1}^{p-1} (x : \mathbb{Z}/p\mathbb{Z})^d = 0$. -/
theorem sum_Icc_zmod_zpow_eq_zero {p : ℕ} [hp_fact : Fact p.Prime] {d : ℤ}
    (hd : ¬ ((p - 1 : ℤ) ∣ d)) :
    ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ d = 0 := by
  have hp : p.Prime := hp_fact.out
  have hp_pos : 0 < p := hp.pos
  have hsum_units :
      (∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ d) =
        ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ d := by
    refine Finset.sum_bij (fun x hx ↦ Units.mk0 (x : ZMod p) ?_) ?_ ?_ ?_ ?_
    · intro hzero
      rw [ZMod.natCast_eq_zero_iff] at hzero
      have hx_le : x ≤ p - 1 := (Finset.mem_Icc.mp hx).2
      have hx_pos : 0 < x := (Finset.mem_Icc.mp hx).1
      exact absurd (Nat.le_of_dvd hx_pos hzero) (by omega)
    · intro _ _
      exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have hval : (x₁ : ZMod p).val = (x₂ : ZMod p).val :=
        congr_arg ZMod.val (congr_arg Units.val heq)
      have hx₁_lt : x₁ < p := by have := (Finset.mem_Icc.mp hx₁).2; omega
      have hx₂_lt : x₂ < p := by have := (Finset.mem_Icc.mp hx₂).2; omega
      rwa [ZMod.val_natCast_of_lt hx₁_lt, ZMod.val_natCast_of_lt hx₂_lt] at hval
    · intro u _
      have hu_ne : (u : ZMod p).val ≠ 0 := by
        intro h0
        exact Units.ne_zero u ((ZMod.val_eq_zero (u : ZMod p)).mp h0)
      have hu_lt : (u : ZMod p).val < p := ZMod.val_lt (u : ZMod p)
      refine ⟨(u : ZMod p).val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      ext
      simp only [Units.val_mk0, ZMod.natCast_zmod_val]
    · intro _ _
      rfl
  rw [hsum_units]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hgd_ne_one : (g : ZMod p) ^ d ≠ 1 := by
    intro h1
    have hg_pow : g ^ d = 1 := by
      ext
      rw [Units.val_zpow_eq_zpow_val, Units.val_one, h1]
    have hdvd : (orderOf g : ℤ) ∣ d := orderOf_dvd_iff_zpow_eq_one.mpr hg_pow
    rw [hord, Nat.cast_sub hp.pos, Nat.cast_one] at hdvd
    exact hd hdvd
  let S : ZMod p := ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ d
  have hS_mul : S = (g : ZMod p) ^ d * S := by
    dsimp [S]
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u ↦ ?_).symm
    simp only [Equiv.coe_mulLeft, ← Units.val_zpow_eq_zpow_val, mul_zpow, Units.val_mul]
  have hzero_mul : ((g : ZMod p) ^ d - 1) * S = 0 := by
    rw [sub_mul, one_mul, ← hS_mul, sub_self]
  exact (mul_eq_zero.mp hzero_mul).resolve_left (sub_ne_zero.mpr hgd_ne_one)

/-- Specialization of `sum_Icc_zmod_zpow_eq_zero` to $1 \le d < p - 1$. -/
theorem sum_Icc_zmod_zpow_eq_zero_of_lt {p : ℕ} [hp_fact : Fact p.Prime] {d : ℤ}
    (hd1 : 1 ≤ d) (hdp : d < (p - 1 : ℤ)) :
    ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ d = 0 := by
  refine sum_Icc_zmod_zpow_eq_zero fun hdvd ↦ ?_
  have hle : (p - 1 : ℤ) ≤ d := Int.le_of_dvd (by omega) hdvd
  omega

/-- Natural-exponent specialization of `sum_Icc_zmod_zpow_eq_zero_of_lt` for $1 \le d < p - 1$. -/
theorem sum_Icc_zmod_pow_eq_zero_of_lt {p d : ℕ} [Fact p.Prime] (hd1 : 1 ≤ d) (hdp : d < p - 1) :
    ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ d = 0 := by
  have h := sum_Icc_zmod_zpow_eq_zero_of_lt (p := p) (d := (d : ℤ)) (by omega) (by omega)
  simpa only [zpow_natCast] using h

end KomoriDepthTwo

section FiniteMultipleZetaInt

/-- Integer-exponent finite multiple zeta value
$\zeta_{\mathcal{A}}(k_1, \dots, k_r) \in \mathcal{A}$ in the Kontsevich--Kaneko--Zagier ring. -/
def finiteMultipleZetaInt (k : List ℤ) : KanekoZagierRing :=
  mkKanekoZagier fun p : Nat.Primes ↦
    let : Fact p.1.Prime := ⟨p.2⟩
    truncatedMultipleHarmonicIntSum (ZMod p.1) (p.1 - 1) k

/-- Definitional expansion of `finiteMultipleZetaInt`. -/
lemma finiteMultipleZetaInt_def (k : List ℤ) :
    finiteMultipleZetaInt k =
      mkKanekoZagier fun p : Nat.Primes ↦
        let : Fact p.1.Prime := ⟨p.2⟩
        truncatedMultipleHarmonicIntSum (ZMod p.1) (p.1 - 1) k :=
  rfl

/-- At the empty list `[]`, `finiteMultipleZetaInt []` equals $1$ in $\mathcal{A}$. -/
@[simp, grind =]
theorem finiteMultipleZetaInt_nil : finiteMultipleZetaInt [] = 1 := by
  rw [finiteMultipleZetaInt_def, ← map_one mkKanekoZagier]
  congr 1
  ext p
  let : Fact p.1.Prime := ⟨p.2⟩
  exact truncatedMultipleHarmonicIntSum_nil (ZMod p.1) (p.1 - 1)

/-- Depth-one evaluation of `finiteMultipleZetaInt`: $\zeta_{\mathcal{A}}(k_0) = -1$ if $k_0 = 0$
and $\zeta_{\mathcal{A}}(k_0) = 0$ if $k_0 \ne 0$. -/
theorem finiteMultipleZetaInt_singleton (k₀ : ℤ) :
    finiteMultipleZetaInt [k₀] = if k₀ = 0 then -1 else 0 := by
  by_cases hk₀ : k₀ = 0
  · subst hk₀
    rw [ite_eq_left rfl, finiteMultipleZetaInt_def, ← map_one mkKanekoZagier,
      ← map_neg mkKanekoZagier]
    congr 1
    ext p
    let : Fact p.1.Prime := ⟨p.2⟩
    rw [truncatedMultipleHarmonicIntSum_singleton]
    have hp_pos : 1 ≤ p.1 := p.2.pos
    simp only [neg_zero, zpow_zero, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, mul_one, Nat.cast_sub hp_pos, CharP.cast_eq_zero, Nat.cast_one, zero_sub,
      Pi.neg_apply, Pi.one_apply]
  · rw [ite_eq_right hk₀, finiteMultipleZetaInt_def]
    refine mkKanekoZagier_eq_zero_of_forall_gt (k₀.natAbs + 1) fun p hp ↦ ?_
    let : Fact p.1.Prime := ⟨p.2⟩
    rw [truncatedMultipleHarmonicIntSum_singleton]
    refine sum_Icc_zmod_zpow_eq_zero fun hdvd ↦ ?_
    have hle : (p.1 - 1 : ℤ) ≤ (-k₀).natAbs := by
      have hpos : (0 : ℤ) < ((-k₀).natAbs : ℤ) :=
        Int.natCast_pos.mpr (Int.natAbs_pos.mpr (neg_ne_zero.mpr hk₀))
      have habs : (p.1 - 1 : ℤ) ∣ ((-k₀).natAbs : ℤ) := Int.dvd_natAbs.mpr hdvd
      exact Int.le_of_dvd hpos habs
    have hnat : (-k₀).natAbs = k₀.natAbs := Int.natAbs_neg k₀
    omega

/-- Compatibility of `finiteMultipleZetaInt` on natural-number lists with
`finiteMultipleZetaList`. -/
theorem finiteMultipleZetaInt_map_natCast (k : List ℕ) :
    finiteMultipleZetaInt (k.map Nat.cast) = finiteMultipleZetaList k := by
  rw [finiteMultipleZetaInt_def, finiteMultipleZetaList_def, finiteMultipleZeta_def]
  congr 1
  ext p
  let : Fact p.1.Prime := ⟨p.2⟩
  exact truncatedMultipleHarmonicIntSum_map_natCast (ZMod p.1) (p.1 - 1) k

private def faulhaberProd (a : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (a + 1), (bernoulli j).den

private def faulhaberDen (a : ℕ) : ℕ :=
  (a + 1) * faulhaberProd a

private def faulhaberCoeff (a j : ℕ) : ℤ :=
  (bernoulli j).num * Int.ofNat (faulhaberProd a / (bernoulli j).den) * ((a + 1).choose j : ℤ)

private lemma faulhaberCoeff_mul_den (a j : ℕ) (hj : j ∈ Finset.range (a + 1)) :
    faulhaberCoeff a j * ((bernoulli j).den : ℤ) =
      (bernoulli j).num * (faulhaberProd a : ℤ) * ((a + 1).choose j : ℤ) := by
  have hden_dvd : (bernoulli j).den ∣ faulhaberProd a := Finset.dvd_prod_of_mem _ hj
  have hdivZ : ((bernoulli j).den : ℤ) * Int.ofNat (faulhaberProd a / (bernoulli j).den) =
      (faulhaberProd a : ℤ) := by
    change ((bernoulli j).den : ℤ) * ((faulhaberProd a / (bernoulli j).den : ℕ) : ℤ) =
      (faulhaberProd a : ℤ)
    exact_mod_cast Nat.mul_div_cancel' hden_dvd
  rw [faulhaberCoeff]
  calc (bernoulli j).num * Int.ofNat (faulhaberProd a / (bernoulli j).den) *
        ((a + 1).choose j : ℤ) * ((bernoulli j).den : ℤ)
    _ = (bernoulli j).num *
          (((bernoulli j).den : ℤ) * Int.ofNat (faulhaberProd a / (bernoulli j).den)) *
          ((a + 1).choose j : ℤ) := by ring
    _ = (bernoulli j).num * (faulhaberProd a : ℤ) * ((a + 1).choose j : ℤ) := by rw [hdivZ]

private lemma faulhaber_Icc_int_eq (a m₂ : ℕ) (hm₂ : 1 ≤ m₂) :
    (faulhaberDen a : ℤ) * ∑ m₁ ∈ Finset.Icc 1 (m₂ - 1), (m₁ : ℤ) ^ a =
      (∑ j ∈ Finset.range (a + 1), faulhaberCoeff a j * (m₂ : ℤ) ^ (a + 1 - j)) -
        if a = 0 then (faulhaberDen a : ℤ) else 0 := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    apply_ite Int.cast, Int.cast_zero]
  have hrange : Finset.range m₂ = insert 0 (Finset.Icc 1 (m₂ - 1)) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsplit : (∑ m₁ ∈ Finset.Icc 1 (m₂ - 1), (m₁ : ℚ) ^ a) =
      (∑ m₁ ∈ Finset.range m₂, (m₁ : ℚ) ^ a) - (if a = 0 then 1 else 0) := by
    have h0 : (∑ m₁ ∈ Finset.range m₂, (m₁ : ℚ) ^ a) =
        (0 : ℚ) ^ a + ∑ m₁ ∈ Finset.Icc 1 (m₂ - 1), (m₁ : ℚ) ^ a := by
      rw [hrange, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero]
    have hzero : (0 : ℚ) ^ a = if a = 0 then 1 else 0 := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · simp [ha]
    linarith
  rw [hsplit, sum_range_pow m₂ a, mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have ha1 : (a + 1 : ℚ) ≠ 0 := by positivity
    have hden_ne : ((bernoulli j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bernoulli j).den_nz
    have hmul_den : bernoulli j * ((bernoulli j).den : ℚ) = ((bernoulli j).num : ℚ) := by
      have hq := (Rat.num_div_den (bernoulli j)).symm
      calc bernoulli j * ((bernoulli j).den : ℚ)
        _ = (((bernoulli j).num : ℚ) / ((bernoulli j).den : ℚ)) * ((bernoulli j).den : ℚ) := by
              nth_rw 1 [hq]
        _ = ((bernoulli j).num : ℚ) := div_mul_cancel₀ _ hden_ne
    have hC_mul : (faulhaberCoeff a j : ℚ) * ((bernoulli j).den : ℚ) =
        ((bernoulli j).num : ℚ) * (faulhaberProd a : ℚ) * ((a + 1).choose j : ℚ) := by
      have hz := congr_arg (Int.cast : ℤ → ℚ) (faulhaberCoeff_mul_den a j hj)
      simpa only [Int.cast_mul, Int.cast_natCast] using hz
    have hC_cast : (faulhaberCoeff a j : ℚ) =
        bernoulli j * (faulhaberProd a : ℚ) * ((a + 1).choose j : ℚ) := by
      apply mul_right_cancel₀ hden_ne
      rw [hC_mul, ← hmul_den]
      ring
    have hD_eq : (faulhaberDen a : ℚ) = (a + 1 : ℚ) * (faulhaberProd a : ℚ) := by
      rw [faulhaberDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc (faulhaberDen a : ℚ) *
          (bernoulli j * ((a + 1).choose j : ℚ) * (m₂ : ℚ) ^ (a + 1 - j) / (a + 1 : ℚ))
      _ = (faulhaberProd a : ℚ) * bernoulli j * ((a + 1).choose j : ℚ) *
            (m₂ : ℚ) ^ (a + 1 - j) := by
            rw [hD_eq]
            field_simp [ha1]
      _ = (bernoulli j * (faulhaberProd a : ℚ) * ((a + 1).choose j : ℚ)) *
            (m₂ : ℚ) ^ (a + 1 - j) := by
            ring
      _ = (faulhaberCoeff a j : ℚ) * (m₂ : ℚ) ^ (a + 1 - j) := by
            rw [← hC_cast]
  · split_ifs <;> simp

/-- **Komori's depth-two non-positive FMZV evaluation**: for all $a, b \in \mathbb{N}$,
$\zeta_{\mathcal{A}}(-a, -b) = 1$ if $a = 0 \land b = 0$, and $0$ otherwise. -/
theorem finiteMultipleZetaInt_neg_pair (a b : ℕ) :
    finiteMultipleZetaInt [-(a : ℤ), -(b : ℤ)] = if a = 0 ∧ b = 0 then 1 else 0 := by
  by_cases h : a = 0 ∧ b = 0
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, finiteMultipleZetaInt_def, ← map_one mkKanekoZagier]
    refine mkKanekoZagier_eq_of_forall_gt 2 fun p hp ↦ ?_
    let : Fact p.1.Prime := ⟨p.2⟩
    rw [truncatedMultipleHarmonicIntSum_pair]
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, Finset.sum_const, Nat.card_Icc,
      add_tsub_cancel_right, nsmul_eq_mul, Pi.one_apply]
    have hreindex : (∑ m₂ ∈ Finset.Icc 1 (p.1 - 1), ((m₂ - 1 : ℕ) : ZMod p.1)) =
        ∑ i ∈ Finset.range (p.1 - 1), (i : ZMod p.1) := by
      refine Finset.sum_bij (fun m₂ _ ↦ m₂ - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro m₂ hm₂
        rw [Finset.mem_Icc] at hm₂
        rw [Finset.mem_range]
        omega
      · intro m₂ hm₂ m₂' hm₂' heq
        rw [Finset.mem_Icc] at hm₂ hm₂'
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    rw [hreindex]
    have hnat : (∑ i ∈ Finset.range (p.1 - 1), i) * 2 = (p.1 - 1) * (p.1 - 1 - 1) :=
      Finset.sum_range_id_mul_two (p.1 - 1)
    have hmod := congr_arg (Nat.cast : ℕ → ZMod p.1) hnat
    push_cast at hmod
    have hp_ge : 2 ≤ p.1 := p.2.two_le
    have hp1 : ((p.1 - 1 : ℕ) : ZMod p.1) = -1 := by
      rw [Nat.cast_sub (by omega), CharP.cast_eq_zero, Nat.cast_one, zero_sub]
    have hp2 : ((p.1 - 1 - 1 : ℕ) : ZMod p.1) = -2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), CharP.cast_eq_zero, Nat.cast_one,
        zero_sub]
      ring
    rw [hp1, hp2] at hmod
    have htwo_ne : (2 : ZMod p.1) ≠ 0 := by
      intro h0
      have hdvd : p.1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p.1).mp h0
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
    apply mul_right_cancel₀ htwo_ne
    rw [hmod]
    ring
  · rw [ite_eq_right h, finiteMultipleZetaInt_def]
    refine mkKanekoZagier_eq_zero_of_forall_gt (a + b + 3) fun p hp ↦ ?_
    let : Fact p.1.Prime := ⟨p.2⟩
    rw [truncatedMultipleHarmonicIntSum_pair]
    have hP_ndvd : ¬ p.1 ∣ faulhaberProd a := by
      rw [faulhaberProd]
      suffices hprod : ∀ s : Finset ℕ, (∀ j ∈ s, j < p.1 - 1) →
          ¬ p.1 ∣ ∏ j ∈ s, (bernoulli j).den from
        hprod (Finset.range (a + 1)) fun j hj ↦ by rw [Finset.mem_range] at hj; omega
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using p.2.not_dvd_one
      | insert j s hj ih =>
        rw [Finset.prod_insert hj]
        intro hdvd
        rcases p.2.dvd_mul.mp hdvd with hjd | hsd
        · exact not_dvd_den_bernoulli_of_lt (hs j (Finset.mem_insert_self j s)) hjd
        · exact ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)) hsd
    have hD_ndvd : ¬ p.1 ∣ faulhaberDen a := by
      rw [faulhaberDen]
      intro hdvd
      rcases p.2.dvd_mul.mp hdvd with ha1 | hP
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos a) ha1) (by omega)
      · exact hP_ndvd hP
    have hD_ne : (faulhaberDen a : ZMod p.1) ≠ 0 :=
      fun h0 ↦ hD_ndvd ((ZMod.natCast_eq_zero_iff (faulhaberDen a) p.1).mp h0)
    apply mul_left_cancel₀ hD_ne
    rw [mul_zero, Finset.mul_sum]
    have hinner : ∀ m₂ ∈ Finset.Icc 1 (p.1 - 1),
        (faulhaberDen a : ZMod p.1) * (∑ m₁ ∈ Finset.Icc 1 (m₂ - 1),
          (m₁ : ZMod p.1) ^ (-(-(a : ℤ))) * (m₂ : ZMod p.1) ^ (-(-(b : ℤ)))) =
        (∑ j ∈ Finset.range (a + 1),
            (faulhaberCoeff a j : ZMod p.1) * (m₂ : ZMod p.1) ^ (a + 1 - j + b)) -
          (if a = 0 then (faulhaberDen a : ZMod p.1) else 0) * (m₂ : ZMod p.1) ^ b := by
      intro m₂ hm₂
      have hm₂_ge : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
      have hfaul :
          (faulhaberDen a : ZMod p.1) * ∑ m₁ ∈ Finset.Icc 1 (m₂ - 1), (m₁ : ZMod p.1) ^ a =
            (∑ j ∈ Finset.range (a + 1),
                (faulhaberCoeff a j : ZMod p.1) * (m₂ : ZMod p.1) ^ (a + 1 - j)) -
              if a = 0 then (faulhaberDen a : ZMod p.1) else 0 := by
        have hz := congr_arg (Int.cast : ℤ → ZMod p.1) (faulhaber_Icc_int_eq a m₂ hm₂_ge)
        simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Int.cast_sub,
          apply_ite Int.cast, Int.cast_zero] using hz
      simp only [neg_neg, zpow_natCast, ← Finset.sum_mul, ← mul_assoc]
      rw [hfaul, sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, ← pow_add]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_comm]
    have hfirst : ∑ j ∈ Finset.range (a + 1), ∑ m₂ ∈ Finset.Icc 1 (p.1 - 1),
        (faulhaberCoeff a j : ZMod p.1) * (m₂ : ZMod p.1) ^ (a + 1 - j + b) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [← Finset.mul_sum]
      have hj_le : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [sum_Icc_zmod_pow_eq_zero_of_lt (by omega) (by omega), mul_zero]
    have hsecond : ∑ m₂ ∈ Finset.Icc 1 (p.1 - 1),
        (if a = 0 then (faulhaberDen a : ZMod p.1) else 0) * (m₂ : ZMod p.1) ^ b = 0 := by
      by_cases ha : a = 0
      · have hb : 1 ≤ b := by omega
        rw [ite_eq_left ha, ← Finset.mul_sum, sum_Icc_zmod_pow_eq_zero_of_lt hb (by omega),
          mul_zero]
      · simp [ha]
    rw [hfirst, hsecond, sub_self]

end FiniteMultipleZetaInt

/-! ### Section 3: Finite Multiple Omega Sums and Values -/

section FiniteOmegaSum

/-- Finite multiple omega sum
$\omega_n^{(K)}(k_1, \dots, k_r) =
  \sum_{\substack{n_1 + \dots + n_r = n \\ n_1, \dots, n_r \ge 1}} \prod_{j=1}^r (n_j : K)^{-k_j}$
over a field $K$. -/
def finiteOmegaSum (K : Type*) [Field K] (n : ℕ) (k : List ℤ) : K :=
  ∑ u ∈ (Fintype.piFinset fun _ : Fin k.length ↦ Finset.Icc 1 n).filter
      (fun u ↦ ∑ j, u j = n),
    ∏ j : Fin k.length, ((u j : ℕ) : K) ^ (-k[j.1])

/-- Definitional expansion of `finiteOmegaSum`. -/
lemma finiteOmegaSum_def (K : Type*) [Field K] (n : ℕ) (k : List ℤ) :
    finiteOmegaSum K n k =
      ∑ u ∈ (Fintype.piFinset fun _ : Fin k.length ↦ Finset.Icc 1 n).filter
          (fun u ↦ ∑ j, u j = n),
        ∏ j : Fin k.length, ((u j : ℕ) : K) ^ (-k[j.1]) :=
  rfl

/-- At the empty list `[]`, `finiteOmegaSum K n []` equals $1$ if $n = 0$ and $0$ otherwise. -/
@[simp, grind =]
theorem finiteOmegaSum_nil (K : Type*) [Field K] (n : ℕ) :
    finiteOmegaSum K n [] = if n = 0 then 1 else 0 := by
  rw [finiteOmegaSum_def]
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl]
    let u₀ : Fin ([] : List ℤ).length → ℕ := fun j ↦ j.elim0
    have huniq : ((Fintype.piFinset fun _ : Fin ([] : List ℤ).length ↦ Finset.Icc 1 0).filter
        (fun u ↦ ∑ j, u j = 0)) = {u₀} := by
      ext u
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _
        ext j
        exact j.elim0
      · intro hu
        subst hu
        exact ⟨fun j ↦ j.elim0, Finset.sum_eq_zero fun j _ ↦ j.elim0⟩
    rw [huniq, Finset.sum_singleton]
    exact Finset.prod_eq_one fun j _ ↦ j.elim0
  · rw [ite_eq_right hn]
    refine Finset.sum_eq_zero fun u hu ↦ False.elim ?_
    rw [Finset.mem_filter] at hu
    have hsum : ∑ j : Fin ([] : List ℤ).length, u j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ j.elim0
    exact hn (hu.2.symm.trans hsum)

/-- Explicit depth-one evaluation of `finiteOmegaSum`. -/
@[simp, grind =]
theorem finiteOmegaSum_singleton (K : Type*) [Field K] (n : ℕ) (k₀ : ℤ) :
    finiteOmegaSum K n [k₀] = if n = 0 then 0 else (n : K) ^ (-k₀) := by
  rw [finiteOmegaSum_def]
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl]
    refine Finset.sum_eq_zero fun u hu ↦ False.elim ?_
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hu
    have h0 := hu.1 0
    simp only [Finset.mem_Icc] at h0
    omega
  · rw [ite_eq_right hn]
    have huniq : ((Fintype.piFinset fun _ : Fin ([k₀] : List ℤ).length ↦ Finset.Icc 1 n).filter
        (fun u ↦ ∑ j, u j = n)) = {fun _ ↦ n} := by
      ext u
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsum⟩
        change ∑ j : Fin 1, u j = n at hsum
        rw [Fin.sum_univ_one] at hsum
        refine funext fun j ↦ ?_
        have hlt : j.1 < 1 := j.isLt
        have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp hlt)
        rw [hj, hsum]
      · rintro rfl
        refine ⟨fun _ ↦ ⟨Nat.pos_of_ne_zero hn, le_rfl⟩, ?_⟩
        change ∑ j : Fin 1, n = n
        rw [Fin.sum_univ_one]
    rw [huniq, Finset.sum_singleton]
    change (∏ j : Fin 1, (n : K) ^ (-[k₀][j.1])) = (n : K) ^ (-k₀)
    rw [Fin.prod_univ_one]
    rfl

/-- Explicit depth-two formula for `finiteOmegaSum`. -/
theorem finiteOmegaSum_pair (K : Type*) [Field K] (n : ℕ) (k₁ k₂ : ℤ) :
    finiteOmegaSum K n [k₁, k₂] =
      ∑ m ∈ Finset.Icc 1 (n - 1), (m : K) ^ (-k₁) * ((n - m : ℕ) : K) ^ (-k₂) := by
  rw [finiteOmegaSum_def]
  refine Finset.sum_bij (fun u _ ↦ u 0) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hu
    have h0 := Finset.mem_Icc.mp (hu.1 0)
    have h1 := Finset.mem_Icc.mp (hu.1 1)
    have hsum : u 0 + u 1 = n := by
      have hs : ∑ j : Fin 2, u j = n := hu.2
      rwa [Fin.sum_univ_two] at hs
    exact Finset.mem_Icc.mpr ⟨h0.1, by omega⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_filter] at hu₁ hu₂
    have hs₁ : u₁ 0 + u₁ 1 = n := by
      have hs : ∑ j : Fin 2, u₁ j = n := hu₁.2
      rwa [Fin.sum_univ_two] at hs
    have hs₂ : u₂ 0 + u₂ 1 = n := by
      have hs : ∑ j : Fin 2, u₂ j = n := hu₂.2
      rwa [Fin.sum_univ_two] at hs
    have h1 : u₁ 1 = u₂ 1 := by omega
    refine funext ?_
    change ∀ i : Fin 2, u₁ i = u₂ i
    intro i
    match i with
    | ⟨0, _⟩ => exact heq
    | ⟨1, _⟩ => exact h1
  · intro m hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    have hm_mem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
    have hnm_mem : n - m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨![m, n - m], Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, rfl⟩
    · change ∀ j : Fin 2, ![m, n - m] j ∈ Finset.Icc 1 n
      intro j
      match j with
      | ⟨0, _⟩ => exact hm_mem
      | ⟨1, _⟩ => exact hnm_mem
    · change ∑ j : Fin 2, ![m, n - m] j = n
      rw [Fin.sum_univ_two]
      change m + (n - m) = n
      omega
  · intro u hu
    rw [Finset.mem_filter] at hu
    have hsum : u 0 + u 1 = n := by
      have hs : ∑ j : Fin 2, u j = n := hu.2
      rwa [Fin.sum_univ_two] at hs
    have hu1 : u 1 = n - u 0 := by omega
    change (∏ j : Fin 2, ((u j : ℕ) : K) ^ (-[k₁, k₂][j.1])) = _
    rw [Fin.prod_univ_two, hu1]
    rfl

/-- Explicit depth-three formula for `finiteOmegaSum`. -/
theorem finiteOmegaSum_triple (K : Type*) [Field K] (n : ℕ) (k₁ k₂ k₃ : ℤ) :
    finiteOmegaSum K n [k₁, k₂, k₃] =
      ∑ m₂ ∈ Finset.Icc 2 (n - 1), ∑ m₁ ∈ Finset.Icc 1 (m₂ - 1),
        (m₁ : K) ^ (-k₁) * ((m₂ - m₁ : ℕ) : K) ^ (-k₂) * ((n - m₂ : ℕ) : K) ^ (-k₃) := by
  have hsigma :
      (∑ m₂ ∈ Finset.Icc 2 (n - 1), ∑ m₁ ∈ Finset.Icc 1 (m₂ - 1),
        (m₁ : K) ^ (-k₁) * ((m₂ - m₁ : ℕ) : K) ^ (-k₂) * ((n - m₂ : ℕ) : K) ^ (-k₃)) =
      ∑ x ∈ (Finset.Icc 2 (n - 1)).sigma (fun m₂ ↦ Finset.Icc 1 (m₂ - 1)),
        (x.2 : K) ^ (-k₁) * ((x.1 - x.2 : ℕ) : K) ^ (-k₂) * ((n - x.1 : ℕ) : K) ^ (-k₃) :=
    (Finset.sum_sigma' (Finset.Icc 2 (n - 1)) (fun m₂ ↦ Finset.Icc 1 (m₂ - 1))
      fun m₂ m₁ ↦ (m₁ : K) ^ (-k₁) * ((m₂ - m₁ : ℕ) : K) ^ (-k₂) * ((n - m₂ : ℕ) : K) ^ (-k₃))
  rw [finiteOmegaSum_def, hsigma]
  refine Finset.sum_bij (fun u _ ↦ ⟨u 0 + u 1, u 0⟩) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hu
    have h0 := Finset.mem_Icc.mp (hu.1 0)
    have h1 := Finset.mem_Icc.mp (hu.1 1)
    have h2 := Finset.mem_Icc.mp (hu.1 2)
    have hsum : u 0 + u 1 + u 2 = n := by
      have hs : ∑ j : Fin 3, u j = n := hu.2
      rwa [Fin.sum_univ_three] at hs
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_filter] at hu₁ hu₂
    have hs₁ : u₁ 0 + u₁ 1 + u₁ 2 = n := by
      have hs : ∑ j : Fin 3, u₁ j = n := hu₁.2
      rwa [Fin.sum_univ_three] at hs
    have hs₂ : u₂ 0 + u₂ 1 + u₂ 2 = n := by
      have hs : ∑ j : Fin 3, u₂ j = n := hu₂.2
      rwa [Fin.sum_univ_three] at hs
    have hfst : u₁ 0 + u₁ 1 = u₂ 0 + u₂ 1 := congr_arg Sigma.fst heq
    have hsnd : u₁ 0 = u₂ 0 := eq_of_heq (Sigma.ext_iff.mp heq).2
    have h1 : u₁ 1 = u₂ 1 := by omega
    have h2 : u₁ 2 = u₂ 2 := by omega
    refine funext ?_
    change ∀ i : Fin 3, u₁ i = u₂ i
    intro i
    match i with
    | ⟨0, _⟩ => exact hsnd
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
    rcases x with ⟨m₂, m₁⟩
    rcases hx with ⟨⟨hm₂_lo, hm₂_hi⟩, ⟨hm₁_lo, hm₁_hi⟩⟩
    dsimp only at hm₂_lo hm₂_hi hm₁_lo hm₁_hi
    have hm₁_mem : m₁ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm₂_mem : m₂ - m₁ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm₃_mem : n - m₂ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨![m₁, m₂ - m₁, n - m₂],
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, ?_⟩
    · change ∀ j : Fin 3, ![m₁, m₂ - m₁, n - m₂] j ∈ Finset.Icc 1 n
      intro j
      match j with
      | ⟨0, _⟩ => exact hm₁_mem
      | ⟨1, _⟩ => exact hm₂_mem
      | ⟨2, _⟩ => exact hm₃_mem
    · change ∑ j : Fin 3, ![m₁, m₂ - m₁, n - m₂] j = n
      rw [Fin.sum_univ_three]
      change m₁ + (m₂ - m₁) + (n - m₂) = n
      omega
    · have hadd : ![m₁, m₂ - m₁, n - m₂] 0 + ![m₁, m₂ - m₁, n - m₂] 1 = m₂ := by
        change m₁ + (m₂ - m₁) = m₂
        omega
      have hfst' : ![m₁, m₂ - m₁, n - m₂] 0 = m₁ := rfl
      exact Sigma.ext hadd (heq_of_eq hfst')
  · intro u hu
    rw [Finset.mem_filter] at hu
    have hsum : u 0 + u 1 + u 2 = n := by
      have hs : ∑ j : Fin 3, u j = n := hu.2
      rwa [Fin.sum_univ_three] at hs
    have hu1 : u 1 = (u 0 + u 1) - u 0 := by omega
    have hu2 : u 2 = n - (u 0 + u 1) := by omega
    change (∏ j : Fin 3, ((u j : ℕ) : K) ^ (-[k₁, k₂, k₃][j.1])) = _
    rw [Fin.prod_univ_three]
    conv_lhs => rw [hu1, hu2]
    rfl

end FiniteOmegaSum

section FiniteMultipleOmega

/-- The finite multiple omega value
$\omega_{\mathcal{A}}(k_1, \dots, k_r) \in \mathcal{A}$ in the Kontsevich--Kaneko--Zagier ring,
defined at $r \ne 1$ by $\bigl(\omega_p^{(\mathbb{Z}/p\mathbb{Z})}(k_1, \dots, k_r)\bigr)_p$
and totalized to $0$ at depth $1$. -/
def finiteMultipleOmega (k : List ℤ) : KanekoZagierRing :=
  if k.length = 1 then 0
  else mkKanekoZagier fun p : Nat.Primes ↦
    let : Fact p.1.Prime := ⟨p.2⟩
    finiteOmegaSum (ZMod p.1) p.1 k

/-- Definitional expansion of `finiteMultipleOmega`. -/
lemma finiteMultipleOmega_def (k : List ℤ) :
    finiteMultipleOmega k =
      if k.length = 1 then 0
      else mkKanekoZagier fun p : Nat.Primes ↦
        let : Fact p.1.Prime := ⟨p.2⟩
        finiteOmegaSum (ZMod p.1) p.1 k :=
  rfl

/-- Explicit `mkKanekoZagier` presentation of `finiteMultipleOmega` when `k.length ≠ 1`. -/
lemma finiteMultipleOmega_of_length_ne_one {k : List ℤ} (hk : k.length ≠ 1) :
    finiteMultipleOmega k =
      mkKanekoZagier fun p : Nat.Primes ↦
        let : Fact p.1.Prime := ⟨p.2⟩
        finiteOmegaSum (ZMod p.1) p.1 k := by
  rw [finiteMultipleOmega_def, ite_eq_right hk]

/-- Depth-$0$ vanishing of finite multiple omega values: $\omega_{\mathcal{A}}(\varnothing) = 0$. -/
@[simp, grind =]
theorem finiteMultipleOmega_nil : finiteMultipleOmega [] = 0 := by
  rw [finiteMultipleOmega_of_length_ne_one (by decide), ← map_zero mkKanekoZagier]
  congr 1
  ext p
  let : Fact p.1.Prime := ⟨p.2⟩
  rw [finiteOmegaSum_nil, ite_eq_right p.2.ne_zero]
  rfl

/-- Depth-$1$ vanishing (by definition) of finite multiple omega values:
$\omega_{\mathcal{A}}(k_0) = 0$. -/
@[simp, grind =]
theorem finiteMultipleOmega_singleton (k₀ : ℤ) : finiteMultipleOmega [k₀] = 0 := by
  rw [finiteMultipleOmega_def, ite_eq_left (by simp)]

/-- Depth-two vanishing of finite multiple omega values whenever $k_1 + k_2 \ne 0$. -/
theorem finiteMultipleOmega_pair_of_add_ne_zero {k₁ k₂ : ℤ} (h : k₁ + k₂ ≠ 0) :
    finiteMultipleOmega [k₁, k₂] = 0 := by
  rw [finiteMultipleOmega_of_length_ne_one (by simp)]
  refine mkKanekoZagier_eq_zero_of_forall_gt ((k₁ + k₂).natAbs + 1) fun p hp ↦ ?_
  let : Fact p.1.Prime := ⟨p.2⟩
  rw [finiteOmegaSum_pair]
  have hterm : ∀ m ∈ Finset.Icc 1 (p.1 - 1),
      (m : ZMod p.1) ^ (-k₁) * ((p.1 - m : ℕ) : ZMod p.1) ^ (-k₂) =
        (-1 : ZMod p.1) ^ (-k₂) * (m : ZMod p.1) ^ (-(k₁ + k₂)) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmp : m < p.1 := by have := (Finset.mem_Icc.mp hm).2; omega
    have hm_ne : (m : ZMod p.1) ≠ 0 := by
      intro h0
      exact absurd (Nat.le_of_dvd hm1 ((ZMod.natCast_eq_zero_iff m p.1).mp h0)) (by omega)
    have hsub : ((p.1 - m : ℕ) : ZMod p.1) = (-1 : ZMod p.1) * (m : ZMod p.1) := by
      rw [Nat.cast_sub hmp.le, CharP.cast_eq_zero, zero_sub]
      ring
    rw [hsub, mul_zpow, neg_add_rev, add_comm (-k₂) (-k₁), zpow_add₀ hm_ne]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_zero : ∑ m ∈ Finset.Icc 1 (p.1 - 1), (m : ZMod p.1) ^ (-(k₁ + k₂)) = 0 := by
    refine sum_Icc_zmod_zpow_eq_zero fun hdvd ↦ ?_
    have hpos : (0 : ℤ) < ((-(k₁ + k₂)).natAbs : ℤ) :=
      Int.natCast_pos.mpr (Int.natAbs_pos.mpr (neg_ne_zero.mpr h))
    have hle : (p.1 - 1 : ℤ) ≤ (-(k₁ + k₂)).natAbs :=
      Int.le_of_dvd hpos (Int.dvd_natAbs.mpr hdvd)
    rw [Int.natAbs_neg] at hle
    omega
  rw [hsum_zero, mul_zero]

/-- At positive integer pairs $k_1, k_2 \ge 1$, $\omega_{\mathcal{A}}(k_1, k_2) = 0$. -/
theorem finiteMultipleOmega_pair_of_pos {k₁ k₂ : ℤ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    finiteMultipleOmega [k₁, k₂] = 0 :=
  finiteMultipleOmega_pair_of_add_ne_zero (by omega)

/-- Depth-three middle-zero specialization:
$\omega_{\mathcal{A}}(k_1, 0, k_3) = (-1)^{k_3} \cdot \zeta_{\mathcal{A}}(k_1, k_3)$ in
$\mathcal{A}$. -/
theorem finiteMultipleOmega_zero_mid (k₁ k₃ : ℤ) :
    finiteMultipleOmega [k₁, 0, k₃] = ((-1 : ℚ) ^ k₃) • finiteMultipleZetaInt [k₁, k₃] := by
  rw [finiteMultipleOmega_of_length_ne_one (by simp), Algebra.smul_def,
    finiteMultipleZetaInt_def]
  have hrat : algebraMap ℚ KanekoZagierRing ((-1 : ℚ) ^ k₃) =
      mkKanekoZagier fun p ↦
        let : Fact p.1.Prime := ⟨p.2⟩
        (-1 : ZMod p.1) ^ (-k₃) := by
    rw [neg_one_zpow_eq_ite]
    split_ifs with hev
    · rw [map_one, ← map_one mkKanekoZagier]
      congr 1
      ext p
      let : Fact p.1.Prime := ⟨p.2⟩
      rw [(hev.neg).neg_one_zpow]
      rfl
    · rw [map_neg, map_one, ← map_one mkKanekoZagier, ← map_neg mkKanekoZagier]
      congr 1
      ext p
      let : Fact p.1.Prime := ⟨p.2⟩
      have hodd : Odd (-k₃) := Int.not_even_iff_odd.mp (by simpa only [even_neg] using hev)
      rw [hodd.neg_one_zpow]
      rfl
  rw [hrat, ← map_mul]
  congr 1
  ext p
  let : Fact p.1.Prime := ⟨p.2⟩
  dsimp only [Pi.mul_apply]
  rw [finiteOmegaSum_triple, truncatedMultipleHarmonicIntSum_pair]
  have hp_ge : 2 ≤ p.1 := p.2.two_le
  have hIcc_split : Finset.Icc 1 (p.1 - 1) = insert 1 (Finset.Icc 2 (p.1 - 1)) := by
    ext m₂
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : 1 ∉ Finset.Icc 2 (p.1 - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hinner : ∀ m₂ ∈ Finset.Icc 2 (p.1 - 1),
      (∑ m₁ ∈ Finset.Icc 1 (m₂ - 1),
        (m₁ : ZMod p.1) ^ (-k₁) * ((m₂ - m₁ : ℕ) : ZMod p.1) ^ (-(0 : ℤ)) *
          ((p.1 - m₂ : ℕ) : ZMod p.1) ^ (-k₃)) =
      (-1 : ZMod p.1) ^ (-k₃) *
        ∑ m₁ ∈ Finset.Icc 1 (m₂ - 1), (m₁ : ZMod p.1) ^ (-k₁) * (m₂ : ZMod p.1) ^ (-k₃) := by
    intro m₂ hm₂
    have hm₂_le : m₂ ≤ p.1 := by have := (Finset.mem_Icc.mp hm₂).2; omega
    have hsub : ((p.1 - m₂ : ℕ) : ZMod p.1) = (-1 : ZMod p.1) * (m₂ : ZMod p.1) := by
      rw [Nat.cast_sub hm₂_le, CharP.cast_eq_zero, zero_sub]
      ring
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [neg_zero, zpow_zero, mul_one, hsub, mul_zpow]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  congr 1
  have hIcc10 : Finset.Icc 1 (1 - 1) = ∅ := by decide
  rw [hIcc_split, Finset.sum_insert hnotMem, hIcc10, Finset.sum_empty, zero_add]

/-- Binomial reduction of non-positive depth-three finite multiple omega values to depth-two
integer-exponent finite multiple zeta values:
$\omega_{\mathcal{A}}(-m_1, -m_2, -m_3) = (-1)^{m_2 + m_3} \sum_{l=0}^{m_2} (-1)^l \binom{m_2}{l}
  \zeta_{\mathcal{A}}(-m_1 - m_2 + l, -m_3 - l)$. -/
theorem finiteMultipleOmega_neg_triple_eq_sum (m₁ m₂ m₃ : ℕ) :
    finiteMultipleOmega [-(m₁ : ℤ), -(m₂ : ℤ), -(m₃ : ℤ)] =
      (-1 : KanekoZagierRing) ^ (m₂ + m₃) *
        ∑ l ∈ Finset.range (m₂ + 1),
          (-1 : KanekoZagierRing) ^ l * (m₂.choose l : KanekoZagierRing) *
            finiteMultipleZetaInt [-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ), -(m₃ : ℤ) - (l : ℤ)] := by
  rw [finiteMultipleOmega_of_length_ne_one (by simp)]
  have hrhs :
      (-1 : KanekoZagierRing) ^ (m₂ + m₃) *
          ∑ l ∈ Finset.range (m₂ + 1),
            (-1 : KanekoZagierRing) ^ l * (m₂.choose l : KanekoZagierRing) *
              finiteMultipleZetaInt [-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ), -(m₃ : ℤ) - (l : ℤ)] =
        mkKanekoZagier fun p : Nat.Primes ↦
          let : Fact p.1.Prime := ⟨p.2⟩
          (-1 : ZMod p.1) ^ (m₂ + m₃) *
            ∑ l ∈ Finset.range (m₂ + 1), (-1 : ZMod p.1) ^ l * (m₂.choose l : ZMod p.1) *
              truncatedMultipleHarmonicIntSum (ZMod p.1) (p.1 - 1)
                [-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ), -(m₃ : ℤ) - (l : ℤ)] := by
    have hpow_neg : ∀ n : ℕ, (-1 : KanekoZagierRing) ^ n =
        mkKanekoZagier fun p ↦ (-1 : ZMod p.1) ^ n := fun n ↦ by
      rw [← map_one mkKanekoZagier, ← map_neg mkKanekoZagier, ← map_pow]
      rfl
    have hsum_mk :
        (∑ l ∈ Finset.range (m₂ + 1),
          (-1 : KanekoZagierRing) ^ l * (m₂.choose l : KanekoZagierRing) *
            finiteMultipleZetaInt [-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ), -(m₃ : ℤ) - (l : ℤ)]) =
          mkKanekoZagier fun p : Nat.Primes ↦
            let : Fact p.1.Prime := ⟨p.2⟩
            ∑ l ∈ Finset.range (m₂ + 1), (-1 : ZMod p.1) ^ l * (m₂.choose l : ZMod p.1) *
              truncatedMultipleHarmonicIntSum (ZMod p.1) (p.1 - 1)
                [-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ), -(m₃ : ℤ) - (l : ℤ)] := by
      have hterm : ∀ l : ℕ,
          (-1 : KanekoZagierRing) ^ l * (m₂.choose l : KanekoZagierRing) *
              finiteMultipleZetaInt [-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ), -(m₃ : ℤ) - (l : ℤ)] =
            mkKanekoZagier fun p : Nat.Primes ↦
              let : Fact p.1.Prime := ⟨p.2⟩
              (-1 : ZMod p.1) ^ l * (m₂.choose l : ZMod p.1) *
                truncatedMultipleHarmonicIntSum (ZMod p.1) (p.1 - 1)
                  [-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ), -(m₃ : ℤ) - (l : ℤ)] := fun l ↦ by
        rw [hpow_neg l, natCast_kanekoZagierRing, finiteMultipleZetaInt_def, ← map_mul, ← map_mul]
        rfl
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← map_sum]
      congr 1
      ext p
      simp only [Finset.sum_apply]
    rw [hpow_neg (m₂ + m₃), hsum_mk, ← map_mul]
    rfl
  rw [hrhs]
  congr 1
  ext p
  let : Fact p.1.Prime := ⟨p.2⟩
  rw [finiteOmegaSum_triple]
  have hp_ge : 2 ≤ p.1 := p.2.two_le
  have hIcc_split : Finset.Icc 1 (p.1 - 1) = insert 1 (Finset.Icc 2 (p.1 - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : 1 ∉ Finset.Icc 2 (p.1 - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hIcc10 : Finset.Icc 1 (1 - 1) = ∅ := by decide
  have hsum_extend : ∀ l ∈ Finset.range (m₂ + 1),
      truncatedMultipleHarmonicIntSum (ZMod p.1) (p.1 - 1)
        [-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ), -(m₃ : ℤ) - (l : ℤ)] =
      ∑ x ∈ Finset.Icc 2 (p.1 - 1), ∑ y ∈ Finset.Icc 1 (x - 1),
        (y : ZMod p.1) ^ (m₁ + (m₂ - l)) * (x : ZMod p.1) ^ (m₃ + l) := by
    intro l hl
    have hl_le : l ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have he1 : -(-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ)) = ((m₁ + (m₂ - l) : ℕ) : ℤ) := by omega
    have he2 : -(-(m₃ : ℤ) - (l : ℤ)) = ((m₃ + l : ℕ) : ℤ) := by omega
    rw [truncatedMultipleHarmonicIntSum_pair, hIcc_split, Finset.sum_insert hnotMem,
      hIcc10, Finset.sum_empty, zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [he1, he2, zpow_natCast, zpow_natCast]
  have hbinom_inner : ∀ x ∈ Finset.Icc 2 (p.1 - 1), ∀ y ∈ Finset.Icc 1 (x - 1),
      (y : ZMod p.1) ^ (-(-(m₁ : ℤ))) * ((x - y : ℕ) : ZMod p.1) ^ (-(-(m₂ : ℤ))) *
        ((p.1 - x : ℕ) : ZMod p.1) ^ (-(-(m₃ : ℤ))) =
      (-1 : ZMod p.1) ^ (m₂ + m₃) * ∑ l ∈ Finset.range (m₂ + 1),
        (-1 : ZMod p.1) ^ l * (m₂.choose l : ZMod p.1) *
          ((y : ZMod p.1) ^ (m₁ + (m₂ - l)) * (x : ZMod p.1) ^ (m₃ + l)) := by
    intro x hx y hy
    have hx_le : x ≤ p.1 := by have := (Finset.mem_Icc.mp hx).2; omega
    have hy_le : y ≤ x := by have := (Finset.mem_Icc.mp hy).2; omega
    have hsub_x : ((p.1 - x : ℕ) : ZMod p.1) = (-1 : ZMod p.1) * (x : ZMod p.1) := by
      rw [Nat.cast_sub hx_le, CharP.cast_eq_zero, zero_sub]
      ring
    have hsub_xy : ((x - y : ℕ) : ZMod p.1) =
        (-1 : ZMod p.1) * (-(x : ZMod p.1) + (y : ZMod p.1)) := by
      rw [Nat.cast_sub hy_le]
      ring
    simp only [neg_neg, zpow_natCast]
    rw [hsub_x, hsub_xy, mul_pow, mul_pow, add_pow]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hneg_x : (-(x : ZMod p.1)) ^ l = (-1 : ZMod p.1) ^ l * (x : ZMod p.1) ^ l := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg_x]
    simp only [pow_add]
    ring
  calc
    (∑ x ∈ Finset.Icc 2 (p.1 - 1), ∑ y ∈ Finset.Icc 1 (x - 1),
        (y : ZMod p.1) ^ (-(-(m₁ : ℤ))) * ((x - y : ℕ) : ZMod p.1) ^ (-(-(m₂ : ℤ))) *
          ((p.1 - x : ℕ) : ZMod p.1) ^ (-(-(m₃ : ℤ))))
        = ∑ x ∈ Finset.Icc 2 (p.1 - 1), ∑ y ∈ Finset.Icc 1 (x - 1),
            (-1 : ZMod p.1) ^ (m₂ + m₃) * ∑ l ∈ Finset.range (m₂ + 1),
              (-1 : ZMod p.1) ^ l * (m₂.choose l : ZMod p.1) *
                ((y : ZMod p.1) ^ (m₁ + (m₂ - l)) * (x : ZMod p.1) ^ (m₃ + l)) := by
          refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
            hbinom_inner x hx y hy
    _ = (-1 : ZMod p.1) ^ (m₂ + m₃) *
          ∑ l ∈ Finset.range (m₂ + 1), (-1 : ZMod p.1) ^ l * (m₂.choose l : ZMod p.1) *
            ∑ x ∈ Finset.Icc 2 (p.1 - 1), ∑ y ∈ Finset.Icc 1 (x - 1),
              (y : ZMod p.1) ^ (m₁ + (m₂ - l)) * (x : ZMod p.1) ^ (m₃ + l) := by
          simp_rw [← Finset.mul_sum]
          congr 1
          have hswap1 :
              (∑ x ∈ Finset.Icc 2 (p.1 - 1), ∑ y ∈ Finset.Icc 1 (x - 1),
                  ∑ l ∈ Finset.range (m₂ + 1), (-1 : ZMod p.1) ^ l * (m₂.choose l : ZMod p.1) *
                    ((y : ZMod p.1) ^ (m₁ + (m₂ - l)) * (x : ZMod p.1) ^ (m₃ + l))) =
                ∑ x ∈ Finset.Icc 2 (p.1 - 1), ∑ l ∈ Finset.range (m₂ + 1),
                  ∑ y ∈ Finset.Icc 1 (x - 1), (-1 : ZMod p.1) ^ l * (m₂.choose l : ZMod p.1) *
                    ((y : ZMod p.1) ^ (m₁ + (m₂ - l)) * (x : ZMod p.1) ^ (m₃ + l)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [hswap1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
    _ = (-1 : ZMod p.1) ^ (m₂ + m₃) *
          ∑ l ∈ Finset.range (m₂ + 1), (-1 : ZMod p.1) ^ l * (m₂.choose l : ZMod p.1) *
            truncatedMultipleHarmonicIntSum (ZMod p.1) (p.1 - 1)
              [-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ), -(m₃ : ℤ) - (l : ℤ)] := by
          congr 1
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [hsum_extend l hl]

/-- Non-positive depth-three evaluation of finite multiple omega values:
$\omega_{\mathcal{A}}(-m_1, -m_2, -m_3) = 1$ if $m_1 = m_2 = m_3 = 0$, and $0$ otherwise. -/
theorem finiteMultipleOmega_neg_triple (m₁ m₂ m₃ : ℕ) :
    finiteMultipleOmega [-(m₁ : ℤ), -(m₂ : ℤ), -(m₃ : ℤ)] =
      if m₁ = 0 ∧ m₂ = 0 ∧ m₃ = 0 then 1 else 0 := by
  rw [finiteMultipleOmega_neg_triple_eq_sum]
  have hterm : ∀ l ∈ Finset.range (m₂ + 1),
      finiteMultipleZetaInt [-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ), -(m₃ : ℤ) - (l : ℤ)] =
        if m₁ + (m₂ - l) = 0 ∧ m₃ + l = 0 then 1 else 0 := fun l hl ↦ by
    have hl_le : l ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 : -(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ) = -((m₁ + (m₂ - l) : ℕ) : ℤ) := by omega
    have h2 : -(m₃ : ℤ) - (l : ℤ) = -((m₃ + l : ℕ) : ℤ) := by omega
    rw [h1, h2, finiteMultipleZetaInt_neg_pair]
  by_cases h : m₁ = 0 ∧ m₂ = 0 ∧ m₃ = 0
  · rcases h with ⟨rfl, rfl, rfl⟩
    have h00 : finiteMultipleZetaInt [0, 0] = 1 := by
      simpa only [Nat.cast_zero, neg_zero, and_self, ite_true] using
        finiteMultipleZetaInt_neg_pair 0 0
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩, add_zero, Finset.sum_range_one]
    simp only [Nat.cast_zero, neg_zero, sub_zero, add_zero, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one, h00]
  · rw [ite_eq_right h]
    have hzero : ∑ l ∈ Finset.range (m₂ + 1),
        (-1 : KanekoZagierRing) ^ l * (m₂.choose l : KanekoZagierRing) *
          finiteMultipleZetaInt [-(m₁ : ℤ) - (m₂ : ℤ) + (l : ℤ), -(m₃ : ℤ) - (l : ℤ)] = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl_le : l ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [hterm l hl, ite_eq_right (by omega), mul_zero]
    rw [hzero, mul_zero]

end FiniteMultipleOmega

end MultipleZeta
