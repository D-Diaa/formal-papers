module

public import Mathlib.Analysis.Fourier.ZMod

/-!
# Cyclic Idempotents and the Green–Konyagin Test Pair on `ZMod q`

This module develops the discrete harmonic-analytic foundations on $\mathbb{Z}/q\mathbb{Z}$
($q \neq 0$) underlying the Green–Konyagin cyclic Littlewood theorem:
1. Cyclic exponential sums and convolution idempotents (`ZMod.cyclicIdempotent`) associated to a
   frequency subset $H \subseteq \mathbb{Z}/q\mathbb{Z}$, character orthogonality and discrete
   Fourier evaluation (`ZMod.dft_cyclicIdempotent`), complement duality away from the origin
   (`ZMod.cyclicIdempotent_compl_of_ne_zero`), unit-rescaling $\ell^p$ invariance, and the
   half-cardinality $\ell^1$ concentration reduction
   (`ZMod.exists_card_le_half_cyclicIdempotent_conc`).
2. The Green–Konyagin normalized zero-at-origin test function (`ZMod.gkTestFun`) and its
   real-valued mean-zero spectrum (`ZMod.gkSpectrum`), establishing the exact $\ell^1$ norm
   formula (`ZMod.sum_norm_gkTestFun`), discrete Fourier duality
   (`ZMod.dft_gkTestFun_eq_gkSpectrum`, `ZMod.invDFT_gkSpectrum_eq_gkTestFun`), mean-zero law
   (`ZMod.sum_gkSpectrum`), and uniform frequency lower bound $|\psi_H(\xi)| \ge 1$ whenever
   $1 \le |H| \le q / 2$ (`ZMod.one_le_abs_gkSpectrum`).

## Main declarations

- `ZMod.cyclicIdempotent`, `ZMod.dft_cyclicIdempotent`, `ZMod.cyclicIdempotent_compl_of_ne_zero`,
  `ZMod.exists_card_le_half_cyclicIdempotent_conc`: cyclic idempotent exponential sums on `ZMod q`,
  discrete Fourier transform, complement symmetry, and half-cardinality reduction.
- `ZMod.gkTestFun`, `ZMod.gkSpectrum`, `ZMod.sum_norm_gkTestFun`,
  `ZMod.dft_gkTestFun_eq_gkSpectrum`, `ZMod.invDFT_gkSpectrum_eq_gkTestFun`,
  `ZMod.sum_gkSpectrum`, `ZMod.one_le_abs_gkSpectrum`: the Green–Konyagin test pair $(g_H, \psi_H)$
  on `ZMod q`.

## Source correspondence

- `sec:hic-cyclic` ↔ Module root
- `def:hic-cyclic-idempotent` ↔ `ZMod.cyclicIdempotent`, `ZMod.cyclicIdempotent_apply`,
  `ZMod.cyclicIdempotent_def`
- `prop:hic-cyclic-idempotent-compl` ↔ `ZMod.cyclicIdempotent_empty`,
  `ZMod.cyclicIdempotent_empty_eq`, `ZMod.cyclicIdempotent_singleton_zero`,
  `ZMod.cyclicIdempotent_zero`, `ZMod.cyclicIdempotent_eq_zero_iff`,
  `ZMod.cyclicIdempotent_neg`, `ZMod.norm_cyclicIdempotent_neg`,
  `ZMod.norm_cyclicIdempotent_le_card`, `ZMod.cyclicIdempotent_univ`,
  `ZMod.dft_cyclicIdempotent`, `ZMod.cyclicIdempotent_compl_zero`,
  `ZMod.cyclicIdempotent_compl_of_ne_zero`, `ZMod.norm_cyclicIdempotent_compl_of_ne_zero`,
  `ZMod.cyclicIdempotent_mul_unit_eval`, `ZMod.sum_norm_rpow_cyclicIdempotent_mul_unit`,
  `ZMod.exists_card_le_half_cyclicIdempotent_conc_of_nonempty`,
  `ZMod.exists_card_le_half_cyclicIdempotent_conc`
- `def:hic-gk-test-function` ↔ `ZMod.gkTestFun`, `ZMod.gkTestFun_apply`, `ZMod.gkTestFun_def`,
  `ZMod.gkTestFun_empty_eq`, `ZMod.gkSpectrum`, `ZMod.gkSpectrum_apply`, `ZMod.gkSpectrum_def`
- `thm:hic-gk-test-fourier` ↔ `ZMod.gkTestFun_zero`, `ZMod.gkTestFun_of_ne_zero`,
  `ZMod.gkTestFun_eq_sub_ite`, `ZMod.sum_norm_gkTestFun`,
  `ZMod.sum_gkTestFun_mul_stdAddChar_neg`, `ZMod.dft_gkTestFun_eq_gkSpectrum`,
  `ZMod.invDFT_gkSpectrum_eq_gkTestFun`, `ZMod.sum_gkSpectrum`, `ZMod.one_le_abs_gkSpectrum`
-/

@[expose] public section

namespace ZMod

section CyclicIdempotents

private lemma stdAddChar_neg_eq_conj {q : ℕ} [NeZero q] (z : ZMod q) :
    ZMod.stdAddChar (-z) = starRingEnd ℂ (ZMod.stdAddChar z) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

private lemma sum_stdAddChar_mul {q : ℕ} [NeZero q] (t : ZMod q) :
    (∑ x : ZMod q, ZMod.stdAddChar (t * x)) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

/-- The cyclic convolution-idempotent exponential sum
$f_H(k) = \sum_{h \in H} e(h k / q)$ on `ZMod q` ($q \neq 0$) associated to a frequency subset
$H \subseteq \mathbb{Z}/q\mathbb{Z}$. -/
noncomputable def cyclicIdempotent (q : ℕ) [NeZero q] (H : Finset (ZMod q)) (k : ZMod q) : ℂ :=
  ∑ h ∈ H, ZMod.stdAddChar (h * k)

/-- Pointwise evaluation of `ZMod.cyclicIdempotent` at `k`. -/
@[simp, grind =]
lemma cyclicIdempotent_apply (q : ℕ) [NeZero q] (H : Finset (ZMod q)) (k : ZMod q) :
    cyclicIdempotent q H k = ∑ h ∈ H, ZMod.stdAddChar (h * k) := rfl

/-- Definitional unfolding of `ZMod.cyclicIdempotent` as a function on `ZMod q`. -/
lemma cyclicIdempotent_def (q : ℕ) [NeZero q] (H : Finset (ZMod q)) :
    cyclicIdempotent q H = fun k ↦ ∑ h ∈ H, ZMod.stdAddChar (h * k) := rfl

/-- The cyclic idempotent of the empty spectrum vanishes identically. -/
theorem cyclicIdempotent_empty (q : ℕ) [NeZero q] (k : ZMod q) :
    cyclicIdempotent q ∅ k = 0 := by
  simp

/-- The unapplied cyclic idempotent of the empty spectrum is the zero function. -/
@[simp]
theorem cyclicIdempotent_empty_eq (q : ℕ) [NeZero q] :
    cyclicIdempotent q ∅ = 0 :=
  funext (cyclicIdempotent_empty q)

/-- The cyclic idempotent of $\{0\}$ is identically $1$. -/
theorem cyclicIdempotent_singleton_zero (q : ℕ) [NeZero q] (k : ZMod q) :
    cyclicIdempotent q {0} k = 1 := by
  simp

/-- At $k = 0$, the cyclic idempotent evaluates to the cardinality of $H$. -/
theorem cyclicIdempotent_zero (q : ℕ) [NeZero q] (H : Finset (ZMod q)) :
    cyclicIdempotent q H 0 = (H.card : ℂ) := by
  simp

/-- The cyclic idempotent vanishes identically if and only if the frequency set $H$ is empty. -/
@[simp]
theorem cyclicIdempotent_eq_zero_iff {q : ℕ} [NeZero q] {H : Finset (ZMod q)} :
    cyclicIdempotent q H = 0 ↔ H = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cyclicIdempotent_empty_eq q⟩
  have h0 : cyclicIdempotent q H 0 = 0 := congr_fun h 0
  rw [cyclicIdempotent_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at h0
  exact h0

/-- Negating the spatial argument of `ZMod.cyclicIdempotent` conjugates its value:
$f_H(-k) = \overline{f_H(k)}$. -/
theorem cyclicIdempotent_neg (q : ℕ) [NeZero q] (H : Finset (ZMod q)) (k : ZMod q) :
    cyclicIdempotent q H (-k) = starRingEnd ℂ (cyclicIdempotent q H k) := by
  rw [cyclicIdempotent_apply, cyclicIdempotent_apply, map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [mul_neg, stdAddChar_neg_eq_conj]

/-- Reflection invariance of the modulus of `ZMod.cyclicIdempotent`:
$\|f_H(-k)\| = \|f_H(k)\|$. -/
theorem norm_cyclicIdempotent_neg (q : ℕ) [NeZero q] (H : Finset (ZMod q)) (k : ZMod q) :
    ‖cyclicIdempotent q H (-k)‖ = ‖cyclicIdempotent q H k‖ := by
  rw [cyclicIdempotent_neg, RCLike.norm_conj]

/-- Triangle-inequality bound $\|f_H(k)\| \le |H|$ for `ZMod.cyclicIdempotent`. -/
theorem norm_cyclicIdempotent_le_card (q : ℕ) [NeZero q] (H : Finset (ZMod q)) (k : ZMod q) :
    ‖cyclicIdempotent q H k‖ ≤ (H.card : ℝ) := by
  rw [cyclicIdempotent_apply]
  refine (norm_sum_le H fun h ↦ ZMod.stdAddChar (h * k)).trans_eq ?_
  simp

/-- Character orthogonality for the full spectrum:
$f_{\mathbb{Z}/q\mathbb{Z}}(k) = q \delta_{k,0}$. -/
theorem cyclicIdempotent_univ (q : ℕ) [NeZero q] (k : ZMod q) :
    cyclicIdempotent q Finset.univ k = if k = 0 then (q : ℂ) else 0 := by
  simp_rw [cyclicIdempotent_apply, mul_comm _ k, sum_stdAddChar_mul]

/-- The discrete Fourier transform of `ZMod.cyclicIdempotent` is $q$ times the indicator of $H$:
$\widehat{f_H}(\xi) = q \mathbf{1}_H(\xi)$. -/
@[simp, grind =]
theorem dft_cyclicIdempotent (q : ℕ) [NeZero q] (H : Finset (ZMod q)) (ξ : ZMod q) :
    ZMod.dft (cyclicIdempotent q H) ξ = if ξ ∈ H then (q : ℂ) else 0 := by
  rw [ZMod.dft_apply]
  simp_rw [cyclicIdempotent_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ h ∈ H,
      (∑ k : ZMod q, ZMod.stdAddChar (-(k * ξ)) * ZMod.stdAddChar (h * k)) =
        if h = ξ then (q : ℂ) else 0 := fun h _ ↦ by
    have hch : ∀ k : ZMod q,
        ZMod.stdAddChar (-(k * ξ)) * ZMod.stdAddChar (h * k) =
          ZMod.stdAddChar ((h - ξ) * k) := fun k ↦ by
      rw [← ZMod.stdAddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hch, sum_stdAddChar_mul, sub_eq_zero]
  rw [Finset.sum_congr rfl hinner]
  simp

/-- At $k = 0$, the complement idempotent $f_{H^c}(0)$ equals $q - |H|$. -/
theorem cyclicIdempotent_compl_zero (q : ℕ) [NeZero q] (H : Finset (ZMod q)) :
    cyclicIdempotent q Hᶜ 0 = ((q - H.card : ℕ) : ℂ) := by
  rw [cyclicIdempotent_zero, Finset.card_compl, ZMod.card]

/-- Complement negation identity away from $0$: for $k \neq 0$, $f_{H^c}(k) = - f_H(k)$. -/
theorem cyclicIdempotent_compl_of_ne_zero {q : ℕ} [NeZero q] (H : Finset (ZMod q))
    {k : ZMod q} (hk : k ≠ 0) :
    cyclicIdempotent q Hᶜ k = -cyclicIdempotent q H k := by
  have hadd : cyclicIdempotent q H k + cyclicIdempotent q Hᶜ k =
      cyclicIdempotent q Finset.univ k := by
    simp only [cyclicIdempotent_apply]
    exact Finset.sum_add_sum_compl H fun h ↦ ZMod.stdAddChar (h * k)
  simp only [cyclicIdempotent_univ, hk, ↓reduceIte] at hadd
  calc cyclicIdempotent q Hᶜ k
      = (cyclicIdempotent q H k + cyclicIdempotent q Hᶜ k) - cyclicIdempotent q H k := by ring
    _ = 0 - cyclicIdempotent q H k := by rw [hadd]
    _ = -cyclicIdempotent q H k := zero_sub _

/-- Complement norm invariance away from $0$: for $k \neq 0$, $\|f_{H^c}(k)\| = \|f_H(k)\|$. -/
theorem norm_cyclicIdempotent_compl_of_ne_zero {q : ℕ} [NeZero q] (H : Finset (ZMod q))
    {k : ZMod q} (hk : k ≠ 0) :
    ‖cyclicIdempotent q Hᶜ k‖ = ‖cyclicIdempotent q H k‖ := by
  rw [cyclicIdempotent_compl_of_ne_zero H hk, norm_neg]

/-- Unit-rescaling evaluation on `ZMod q`: reindexing $H$ by $h \mapsto u^{-1} h$ for a unit
$u \in (\mathbb{Z}/q\mathbb{Z})^\times$ evaluates at $k$ to $f_H(u^{-1} k)$. -/
theorem cyclicIdempotent_mul_unit_eval {q : ℕ} [NeZero q] (H : Finset (ZMod q))
    (u : (ZMod q)ˣ) (k : ZMod q) :
    cyclicIdempotent q (H.map ⟨fun h ↦ (↑u⁻¹ : ZMod q) * h,
      fun a b hab ↦ by
        simpa [← mul_assoc] using congr_arg (fun z : ZMod q ↦ (u : ZMod q) * z) hab⟩)
        k = cyclicIdempotent q H ((↑u⁻¹ : ZMod q) * k) := by
  simp only [cyclicIdempotent_apply, Finset.sum_map]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  congr 1
  change (↑u⁻¹ : ZMod q) * h * k = h * ((↑u⁻¹ : ZMod q) * k)
  ring

/-- Unit-rescaling $\ell^p$ invariance on `ZMod q`: reindexing $H$ by $h \mapsto u^{-1} h$ for
$u \in (\mathbb{Z}/q\mathbb{Z})^\times$ preserves
$\sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f(k)\|^p$. -/
theorem sum_norm_rpow_cyclicIdempotent_mul_unit {q : ℕ} [NeZero q] (H : Finset (ZMod q))
    (u : (ZMod q)ˣ) (p : ℝ) :
    (∑ k : ZMod q, ‖cyclicIdempotent q (H.map ⟨fun h ↦ (↑u⁻¹ : ZMod q) * h,
      fun a b hab ↦ by
        simpa [← mul_assoc] using congr_arg (fun z : ZMod q ↦ (u : ZMod q) * z) hab⟩)
        k‖ ^ p) = ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p := by
  simp_rw [cyclicIdempotent_mul_unit_eval]
  let e : ZMod q ≃ ZMod q :=
    { toFun := fun k ↦ (↑u⁻¹ : ZMod q) * k
      invFun := fun k ↦ (u : ZMod q) * k
      left_inv := fun k ↦ by simp [← mul_assoc]
      right_inv := fun k ↦ by simp [← mul_assoc] }
  exact Equiv.sum_comp e fun k ↦ ‖cyclicIdempotent q H k‖ ^ p

/-- Half-cardinality reduction for nonempty cyclic $\ell^1$ concentration: if $q \ge 2$,
$\gamma > 0$, $H \subseteq \mathbb{Z}/q\mathbb{Z}$ is nonempty, and
$2 \|f_H(1)\| \ge \gamma \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|$, then either $H$ itself
or $H^c$ has cardinality in $[1, q / 2]$ and satisfies the same $\ell^1$ concentration bound. -/
theorem exists_card_le_half_cyclicIdempotent_conc_of_nonempty {q : ℕ} (hq : 2 ≤ q) [NeZero q]
    {γ : ℝ} (hγ : 0 < γ) {H : Finset (ZMod q)} (hH : H.Nonempty)
    (hconc : γ * (∑ k : ZMod q, ‖cyclicIdempotent q H k‖) ≤
      2 * ‖cyclicIdempotent q H 1‖) :
    ∃ H' : Finset (ZMod q), 1 ≤ H'.card ∧ H'.card ≤ q / 2 ∧
      γ * (∑ k : ZMod q, ‖cyclicIdempotent q H' k‖) ≤ 2 * ‖cyclicIdempotent q H' 1‖ := by
  have : Fact (1 < q) := ⟨by omega⟩
  have h1_ne : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hsum_pos : 0 < ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ := by
    refine Finset.sum_pos' (fun k _ ↦ norm_nonneg _) ⟨0, Finset.mem_univ 0, ?_⟩
    rw [cyclicIdempotent_zero, Complex.norm_natCast]
    exact Nat.cast_pos.mpr hH.card_pos
  have hf1_pos : 0 < ‖cyclicIdempotent q H 1‖ := by
    have hmul : 0 < γ * ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ := mul_pos hγ hsum_pos
    linarith
  have hne_univ : H ≠ Finset.univ := by
    intro huniv
    subst huniv
    simp only [cyclicIdempotent_univ, h1_ne, ↓reduceIte, norm_zero] at hf1_pos
    exact lt_irrefl 0 hf1_pos
  by_cases hle : H.card ≤ q / 2
  · exact ⟨H, hH.card_pos, hle, hconc⟩
  · refine ⟨Hᶜ, ?_, ?_, ?_⟩
    · rw [Finset.card_compl, ZMod.card]
      have hlt' := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_univ)
      rw [Finset.card_univ, ZMod.card] at hlt'
      omega
    · rw [Finset.card_compl, ZMod.card]
      omega
    · rw [norm_cyclicIdempotent_compl_of_ne_zero H h1_ne]
      refine le_trans ?_ hconc
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
      have hrest : (∑ x ∈ Finset.univ.erase (0 : ZMod q), ‖cyclicIdempotent q Hᶜ x‖) =
          ∑ x ∈ Finset.univ.erase (0 : ZMod q), ‖cyclicIdempotent q H x‖ :=
        Finset.sum_congr rfl fun x hx ↦
          norm_cyclicIdempotent_compl_of_ne_zero H (Finset.ne_of_mem_erase hx)
      rw [hrest, cyclicIdempotent_compl_zero, cyclicIdempotent_zero,
        Complex.norm_natCast, Complex.norm_natCast]
      have hle_cast : ((q - H.card : ℕ) : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast (by omega)
      linarith

/-- Half-cardinality reduction for cyclic $\ell^1$ concentration: if $q \ge 2$, $\gamma > 0$,
and $H \subseteq \mathbb{Z}/q\mathbb{Z}$ satisfies
$2 \|f_H(1)\| \ge \gamma \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|$ with $f_H \neq 0$, then
there exists $H' \subseteq \mathbb{Z}/q\mathbb{Z}$ with $1 \le |H'| \le q / 2$ satisfying
$2 \|f_{H'}(1)\| \ge \gamma \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_{H'}(k)\|$. -/
theorem exists_card_le_half_cyclicIdempotent_conc {q : ℕ} (hq : 2 ≤ q) [NeZero q]
    {γ : ℝ} (hγ : 0 < γ) {H : Finset (ZMod q)} (hne : cyclicIdempotent q H ≠ 0)
    (hconc : γ * (∑ k : ZMod q, ‖cyclicIdempotent q H k‖) ≤
      2 * ‖cyclicIdempotent q H 1‖) :
    ∃ H' : Finset (ZMod q), 1 ≤ H'.card ∧ H'.card ≤ q / 2 ∧
      γ * (∑ k : ZMod q, ‖cyclicIdempotent q H' k‖) ≤ 2 * ‖cyclicIdempotent q H' 1‖ :=
  exists_card_le_half_cyclicIdempotent_conc_of_nonempty hq hγ
    (Finset.nonempty_iff_ne_empty.mpr (by simpa using hne)) hconc

end CyclicIdempotents

section GreenKonyaginTestFunction

/-- The normalized zero-at-origin cyclic test function $g_H(x) = 0$ at $x = 0$ and
$g_H(x) = |H|^{-1} f_H(x)$ for $x \neq 0$ on `ZMod q` ($q \neq 0$). -/
noncomputable def gkTestFun (q : ℕ) [NeZero q] (H : Finset (ZMod q)) (x : ZMod q) : ℂ :=
  if x = 0 then 0 else ((H.card : ℂ))⁻¹ * cyclicIdempotent q H x

/-- Pointwise evaluation of `ZMod.gkTestFun` at `x`. -/
@[simp, grind =]
lemma gkTestFun_apply (q : ℕ) [NeZero q] (H : Finset (ZMod q)) (x : ZMod q) :
    gkTestFun q H x = if x = 0 then 0 else ((H.card : ℂ))⁻¹ * cyclicIdempotent q H x := rfl

/-- Definitional unfolding of `ZMod.gkTestFun` as a function on `ZMod q`. -/
lemma gkTestFun_def (q : ℕ) [NeZero q] (H : Finset (ZMod q)) :
    gkTestFun q H = fun x ↦ if x = 0 then 0 else ((H.card : ℂ))⁻¹ * cyclicIdempotent q H x := rfl

/-- The normalized cyclic test function `ZMod.gkTestFun` of the empty set is the zero function. -/
@[simp]
theorem gkTestFun_empty_eq (q : ℕ) [NeZero q] :
    gkTestFun q ∅ = 0 := by
  ext x
  simp

/-- The normalized cyclic test function `ZMod.gkTestFun` vanishes at $0$. -/
theorem gkTestFun_zero (q : ℕ) [NeZero q] (H : Finset (ZMod q)) :
    gkTestFun q H 0 = 0 := by
  simp

/-- Away from $0$, `ZMod.gkTestFun` equals $|H|^{-1} f_H(x)$. -/
theorem gkTestFun_of_ne_zero (q : ℕ) [NeZero q] (H : Finset (ZMod q)) {x : ZMod q} (hx : x ≠ 0) :
    gkTestFun q H x = ((H.card : ℂ))⁻¹ * cyclicIdempotent q H x := by
  simp [hx]

/-- Pointwise decomposition $|H|^{-1} f_H(x) - \delta_{x,0}$ of `ZMod.gkTestFun` for nonempty
$H$. -/
theorem gkTestFun_eq_sub_ite {q : ℕ} [NeZero q] {H : Finset (ZMod q)} (hH : H.Nonempty)
    (x : ZMod q) :
    gkTestFun q H x =
      ((H.card : ℂ))⁻¹ * cyclicIdempotent q H x - if x = 0 then 1 else 0 := by
  have hr_ne : (H.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH.card_pos.ne'
  by_cases hx : x = 0
  · subst hx
    rw [gkTestFun_zero, cyclicIdempotent_zero, inv_mul_cancel₀ hr_ne]
    simp
  · rw [gkTestFun_of_ne_zero q H hx]
    simp [hx]

/-- Exact $\ell^1$ norm formula for `ZMod.gkTestFun` when $H$ is nonempty:
$\sum_{x \in \mathbb{Z}/q\mathbb{Z}} \|g_H(x)\| =
|H|^{-1} \sum_{x \in \mathbb{Z}/q\mathbb{Z}} \|f_H(x)\| - 1$. -/
theorem sum_norm_gkTestFun {q : ℕ} [NeZero q] {H : Finset (ZMod q)} (hH : H.Nonempty) :
    ∑ x : ZMod q, ‖gkTestFun q H x‖ =
      ((H.card : ℝ))⁻¹ * (∑ x : ZMod q, ‖cyclicIdempotent q H x‖) - 1 := by
  have hr_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
    ← Finset.add_sum_erase _ (fun x ↦ ‖cyclicIdempotent q H x‖) (Finset.mem_univ (0 : ZMod q))]
  rw [gkTestFun_zero, norm_zero, zero_add, cyclicIdempotent_zero, Complex.norm_natCast]
  have herase : (∑ x ∈ Finset.univ.erase (0 : ZMod q), ‖gkTestFun q H x‖) =
      ((H.card : ℝ))⁻¹ * ∑ x ∈ Finset.univ.erase (0 : ZMod q), ‖cyclicIdempotent q H x‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [gkTestFun_of_ne_zero q H (Finset.ne_of_mem_erase hx), norm_mul, norm_inv,
      Complex.norm_natCast]
  rw [herase, mul_add, inv_mul_cancel₀ hr_pos.ne']
  ring

/-- The real-valued frequency spectrum $\psi_H(\xi) = \frac{q}{|H|} \mathbf{1}_H(\xi) - 1$ of
`ZMod.gkTestFun` on `ZMod q`. -/
noncomputable def gkSpectrum (q : ℕ) (H : Finset (ZMod q)) (ξ : ZMod q) : ℝ :=
  (q : ℝ) / (H.card : ℝ) * (if ξ ∈ H then 1 else 0) - 1

/-- Pointwise evaluation of `ZMod.gkSpectrum` at `ξ`. -/
@[simp, grind =]
lemma gkSpectrum_apply (q : ℕ) (H : Finset (ZMod q)) (ξ : ZMod q) :
    gkSpectrum q H ξ = (q : ℝ) / (H.card : ℝ) * (if ξ ∈ H then 1 else 0) - 1 := rfl

/-- Definitional unfolding of `ZMod.gkSpectrum` as a function on `ZMod q`. -/
lemma gkSpectrum_def (q : ℕ) (H : Finset (ZMod q)) :
    gkSpectrum q H = fun ξ ↦ (q : ℝ) / (H.card : ℝ) * (if ξ ∈ H then 1 else 0) - 1 := rfl

/-- Unnormalized discrete Fourier transform of `ZMod.gkTestFun` on `ZMod q`: for nonempty $H$,
$\sum_{x \in \mathbb{Z}/q\mathbb{Z}} g_H(x) e(-\xi x / q) = \psi_H(\xi)$. -/
theorem sum_gkTestFun_mul_stdAddChar_neg {q : ℕ} [NeZero q] {H : Finset (ZMod q)}
    (hH : H.Nonempty) (ξ : ZMod q) :
    (∑ x : ZMod q, gkTestFun q H x * ZMod.stdAddChar (-(ξ * x))) = (gkSpectrum q H ξ : ℂ) := by
  simp_rw [gkTestFun_eq_sub_ite hH, sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ x : ZMod q, (if x = 0 then (1 : ℂ) else 0) * ZMod.stdAddChar (-(ξ * x))) = 1 := by
    simp [Finset.sum_ite_eq']
  have h2 : (∑ x : ZMod q,
      ((H.card : ℂ))⁻¹ * cyclicIdempotent q H x * ZMod.stdAddChar (-(ξ * x))) =
      (q : ℂ) / (H.card : ℂ) * (if ξ ∈ H then 1 else 0) := by
    simp_rw [cyclicIdempotent_apply, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ h ∈ H,
        (∑ x : ZMod q, ZMod.stdAddChar (h * x) * ZMod.stdAddChar (-(ξ * x))) =
          if h = ξ then (q : ℂ) else 0 := fun h _ ↦ by
      have hch : ∀ x : ZMod q,
          ZMod.stdAddChar (h * x) * ZMod.stdAddChar (-(ξ * x)) =
            ZMod.stdAddChar ((h - ξ) * x) := fun x ↦ by
        rw [← ZMod.stdAddChar.map_add_eq_mul]
        congr 1
        ring
      simp_rw [hch, sum_stdAddChar_mul, sub_eq_zero]
    rw [Finset.sum_congr rfl hinner]
    by_cases hξ : ξ ∈ H
    · simp [hξ, div_eq_inv_mul]
    · simp [hξ]
  rw [h1, h2, gkSpectrum_apply]
  by_cases hξ : ξ ∈ H <;> simp [hξ]

/-- Canonical `ZMod.dft` evaluation of `ZMod.gkTestFun`: for nonempty $H$,
$\widehat{g_H}(\xi) = \psi_H(\xi)$. -/
theorem dft_gkTestFun_eq_gkSpectrum {q : ℕ} [NeZero q] {H : Finset (ZMod q)}
    (hH : H.Nonempty) (ξ : ZMod q) :
    ZMod.dft (gkTestFun q H) ξ = (gkSpectrum q H ξ : ℂ) := by
  rw [ZMod.dft_apply, ← sum_gkTestFun_mul_stdAddChar_neg hH ξ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm x ξ, mul_comm]

/-- Inverse Fourier reconstruction of `ZMod.gkTestFun` from `ZMod.gkSpectrum`: for nonempty $H$,
$q^{-1} \sum_{\eta \in \mathbb{Z}/q\mathbb{Z}} \psi_H(\eta) e(\eta x / q) = g_H(x)$. -/
theorem invDFT_gkSpectrum_eq_gkTestFun {q : ℕ} [NeZero q] {H : Finset (ZMod q)}
    (hH : H.Nonempty) (x : ZMod q) :
    (q : ℂ)⁻¹ * (∑ η : ZMod q, (gkSpectrum q H η : ℂ) * ZMod.stdAddChar (η * x)) =
      gkTestFun q H x := by
  have hdft : ZMod.dft (gkTestFun q H) = fun η ↦ (gkSpectrum q H η : ℂ) :=
    funext (dft_gkTestFun_eq_gkSpectrum hH)
  have hinv := congr_fun (ZMod.dft.symm_apply_apply (gkTestFun q H)) x
  rw [hdft, ZMod.invDFT_apply] at hinv
  rw [← hinv, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Mean-zero property of the real-valued spectrum `ZMod.gkSpectrum`: for nonempty $H$,
$\sum_{\xi \in \mathbb{Z}/q\mathbb{Z}} \psi_H(\xi) = 0$. -/
theorem sum_gkSpectrum {q : ℕ} [NeZero q] {H : Finset (ZMod q)} (hH : H.Nonempty) :
    ∑ ξ : ZMod q, gkSpectrum q H ξ = 0 := by
  have hr_ne : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.card_pos.ne'
  simp_rw [gkSpectrum_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcard : (∑ x : ZMod q, if x ∈ H then (1 : ℝ) else 0) = (H.card : ℝ) := by
    simp [Finset.sum_ite_mem]
  rw [hcard, div_mul_cancel₀ _ hr_ne]
  simp [ZMod.card]

/-- Uniform frequency lower bound for `ZMod.gkSpectrum`: whenever $1 \le |H| \le q / 2$,
$|\psi_H(\xi)| \ge 1$ for every $\xi \in \mathbb{Z}/q\mathbb{Z}$. -/
theorem one_le_abs_gkSpectrum {q : ℕ} {H : Finset (ZMod q)}
    (h1 : 1 ≤ H.card) (hle : H.card ≤ q / 2) (ξ : ZMod q) :
    1 ≤ |gkSpectrum q H ξ| := by
  rw [gkSpectrum_apply]
  by_cases hξ : ξ ∈ H
  · simp only [hξ, ↓reduceIte, mul_one]
    have h2r : 2 * H.card ≤ q := by omega
    have h2r_real : 2 * (H.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2r
    have hr_pos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast h1
    have hge2 : (2 : ℝ) ≤ (q : ℝ) / (H.card : ℝ) := (le_div_iff₀ hr_pos).mpr h2r_real
    have hsub : (1 : ℝ) ≤ (q : ℝ) / (H.card : ℝ) - 1 := by linarith
    exact hsub.trans (le_abs_self _)
  · simp [hξ]

end GreenKonyaginTestFunction

end ZMod
