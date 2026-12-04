module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.FejerKernel

/-!
# Smooth de la Vallée Poussin Dyadic Blocks on `ZMod N`

Constructs the smooth de la Vallée Poussin dyadic partition of unity on $\mathbb{Z}/N\mathbb{Z}$
(`ZMod N`, `[NeZero N]`): with $J = \lfloor \log_2 \lfloor N/2 \rfloor \rfloor$
(`ZMod.dlvpScaleCount`), blocks $\psi_0, \dots, \psi_J$ (`ZMod.dlvpKernel`) sum identically to the
unit impulse $\delta_0$, have real nonnegative trapezoid differences in frequency with
$\sum_j \widehat{\psi_j} = 1$ and $\sum_j |\widehat{\psi_j}(k)|^2 \le 1$, satisfy nearest-neighbor
frequency orthogonality $\widehat{\psi_j} \widehat{\psi_l} = 0$ for $|j - l| \ge 2$, possess the
exact reproducing family `ZMod.dlvpReprodKernel`, and satisfy the uniform top-block $L^1$ bound
$\|\psi_J\|_1 \le 4$.

## Main declarations

* `ZMod.dlvpScaleCount`, `ZMod.dlvpPartial`, `ZMod.dlvpKernel`, `ZMod.dlvpReprodKernel`,
  `ZMod.dlvpPartialHatReal`, `ZMod.dlvpKernelHatReal`: smooth dyadic blocks and frequency profiles.
* `ZMod.dlvpPartial_even`, `ZMod.star_dlvpPartial`, `ZMod.dlvpKernel_even`,
  `ZMod.star_dlvpKernel`, `ZMod.dlvpKernel_conj_neg`: evenness and reality symmetries.
* `ZMod.sum_dlvpKernel_eq_delta`, `ZMod.dft_dlvpPartial_eq`, `ZMod.dft_dlvpKernel_eq_ofReal`,
  `ZMod.dlvpKernelHatReal_nonneg`, `ZMod.sum_dft_dlvpKernel_eq_one`,
  `ZMod.sum_norm_dft_dlvpKernel_sq_le_one`, `ZMod.dft_dlvpKernel_mul_eq_zero_of_two_le_dist`,
  `ZMod.sum_dft_dlvpKernel_mul_reprod_eq_one`, `ZMod.sum_norm_dlvpKernel_last_le_four`:
  partition of unity, spectral orthogonality, reproducing identity, and top-block $L^1$ bound.
-/

public section

open scoped BigOperators ComplexConjugate ZMod

namespace ZMod

/-! ### 1. De la Vallée Poussin Smooth Dyadic Decomposition on `ZMod N` -/

section DlvpBlocks

/-- Number of low smooth dyadic scales `J = Nat.log 2 (N / 2)` on `ZMod N`.
For `N < 4`, `J = 0` (only the single trivial block `δ₀`). For `N ≥ 4`, `2 ^ J ≤ N / 2`. -/
def dlvpScaleCount (N : ℕ) : ℕ := Nat.log 2 (N / 2)

/-- Definitional formula for `ZMod.dlvpScaleCount`. -/
theorem dlvpScaleCount_def (N : ℕ) : dlvpScaleCount N = Nat.log 2 (N / 2) := by rfl

/-- The `j`-th de la Vallée Poussin cumulative kernel `V_j = 2 F_{2^{j+1}} - F_{2^j}`. -/
noncomputable def dlvpPartial (N j : ℕ) [NeZero N] (u : ZMod N) : ℂ :=
  2 * fejerKernel N (2 ^ (j + 1)) u - fejerKernel N (2 ^ j) u

/-- Definitional formula for `ZMod.dlvpPartial`. -/
theorem dlvpPartial_def (N j : ℕ) [NeZero N] (u : ZMod N) :
    dlvpPartial N j u = 2 * fejerKernel N (2 ^ (j + 1)) u - fejerKernel N (2 ^ j) u := by rfl

/-- The `j`-th smooth de la Vallée Poussin dyadic block kernel `ψ_j` on `ZMod N`
for `j : Fin (dlvpScaleCount N + 1)`:
- if `dlvpScaleCount N = 0`: `ψ_0 = δ₀`;
- if `dlvpScaleCount N ≥ 1`: `ψ_0 = V_0`, `ψ_j = V_j - V_{j-1}` for `1 ≤ j < J`,
  and `ψ_J = δ₀ - V_{J-1}`. -/
noncomputable def dlvpKernel (N : ℕ) [NeZero N] (j : Fin (dlvpScaleCount N + 1)) (u : ZMod N) : ℂ :=
  if j.val = dlvpScaleCount N then
    if dlvpScaleCount N = 0 then (if u = 0 then 1 else 0)
    else (if u = 0 then 1 else 0) - dlvpPartial N (dlvpScaleCount N - 1) u
  else if j.val = 0 then dlvpPartial N 0 u
  else dlvpPartial N j.val u - dlvpPartial N (j.val - 1) u

/-- Definitional formula for `ZMod.dlvpKernel`. -/
theorem dlvpKernel_def (N : ℕ) [NeZero N] (j : Fin (dlvpScaleCount N + 1)) (u : ZMod N) :
    dlvpKernel N j u =
      if j.val = dlvpScaleCount N then
        if dlvpScaleCount N = 0 then (if u = 0 then 1 else 0)
        else (if u = 0 then 1 else 0) - dlvpPartial N (dlvpScaleCount N - 1) u
      else if j.val = 0 then dlvpPartial N 0 u
      else dlvpPartial N j.val u - dlvpPartial N (j.val - 1) u := by rfl

/-- Adjacent reproducing kernel `ψ̃_j = ∑_{|l - j| ≤ 1} ψ_l` on `ZMod N`. -/
noncomputable def dlvpReprodKernel (N : ℕ) [NeZero N]
    (j : Fin (dlvpScaleCount N + 1)) (u : ZMod N) : ℂ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (dlvpScaleCount N + 1) ↦
    Int.natAbs ((l.val : ℤ) - (j.val : ℤ)) ≤ 1), dlvpKernel N l u

/-- Definitional formula for `ZMod.dlvpReprodKernel`. -/
theorem dlvpReprodKernel_def (N : ℕ) [NeZero N]
    (j : Fin (dlvpScaleCount N + 1)) (u : ZMod N) :
    dlvpReprodKernel N j u =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (dlvpScaleCount N + 1) ↦
        Int.natAbs ((l.val : ℤ) - (j.val : ℤ)) ≤ 1), dlvpKernel N l u := by rfl

/-- Exact real trapezoid value of `𝓕 (dlvpPartial N j) k` for `j < dlvpScaleCount N`. -/
noncomputable def dlvpPartialHatReal (N j : ℕ) (k : ZMod N) : ℝ :=
  2 * max 0 (1 - circDist N k 0 / (2 ^ (j + 1) : ℝ)) - max 0 (1 - circDist N k 0 / (2 ^ j : ℝ))

/-- Definitional formula for `ZMod.dlvpPartialHatReal`. -/
theorem dlvpPartialHatReal_def (N j : ℕ) (k : ZMod N) :
    dlvpPartialHatReal N j k =
      2 * max 0 (1 - circDist N k 0 / (2 ^ (j + 1) : ℝ)) -
        max 0 (1 - circDist N k 0 / (2 ^ j : ℝ)) := by rfl

/-- Real value of `𝓕 (dlvpKernel N j) k`. -/
noncomputable def dlvpKernelHatReal (N : ℕ)
    (j : Fin (dlvpScaleCount N + 1)) (k : ZMod N) : ℝ :=
  if j.val = dlvpScaleCount N then
    if dlvpScaleCount N = 0 then 1
    else 1 - dlvpPartialHatReal N (dlvpScaleCount N - 1) k
  else if j.val = 0 then dlvpPartialHatReal N 0 k
  else dlvpPartialHatReal N j.val k - dlvpPartialHatReal N (j.val - 1) k

/-- Definitional formula for `ZMod.dlvpKernelHatReal`. -/
theorem dlvpKernelHatReal_def (N : ℕ)
    (j : Fin (dlvpScaleCount N + 1)) (k : ZMod N) :
    dlvpKernelHatReal N j k =
      if j.val = dlvpScaleCount N then
        if dlvpScaleCount N = 0 then 1
        else 1 - dlvpPartialHatReal N (dlvpScaleCount N - 1) k
      else if j.val = 0 then dlvpPartialHatReal N 0 k
      else dlvpPartialHatReal N j.val k - dlvpPartialHatReal N (j.val - 1) k := by rfl

private lemma two_pow_le_half_of_lt_dlvpScaleCount {N j : ℕ} (hj : j < dlvpScaleCount N) :
    2 * 2 ^ (j + 1) ≤ N := by
  have hpos : 0 < N / 2 := by
    by_contra h0; push Not at h0
    have : dlvpScaleCount N = 0 := by rw [dlvpScaleCount_def, Nat.eq_zero_of_le_zero h0]; rfl
    omega
  have hlog : 2 ^ dlvpScaleCount N ≤ N / 2 := Nat.pow_log_le_self 2 (by omega)
  have hpow : 2 ^ (j + 1) ≤ 2 ^ dlvpScaleCount N := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

section
variable {N : ℕ} [NeZero N]

@[simp] theorem dlvpPartial_even (j : ℕ) (u : ZMod N) :
    dlvpPartial N j (-u) = dlvpPartial N j u := by
  simp only [dlvpPartial_def, fejerKernel_even]

@[simp] theorem star_dlvpPartial (j : ℕ) (u : ZMod N) :
    star (dlvpPartial N j u) = dlvpPartial N j u := by
  simp only [dlvpPartial_def, star_sub, star_mul', star_ofNat, star_fejerKernel]

@[simp] theorem dlvpKernel_even (j : Fin (dlvpScaleCount N + 1)) (u : ZMod N) :
    dlvpKernel N j (-u) = dlvpKernel N j u := by
  rw [dlvpKernel_def, dlvpKernel_def]
  simp only [neg_eq_zero, dlvpPartial_even]

@[simp] theorem star_dlvpKernel (j : Fin (dlvpScaleCount N + 1)) (u : ZMod N) :
    star (dlvpKernel N j u) = dlvpKernel N j u := by
  rw [dlvpKernel_def]
  split_ifs <;> simp [star_dlvpPartial]

theorem dlvpKernel_conj_neg (j : Fin (dlvpScaleCount N + 1)) (u : ZMod N) :
    star (dlvpKernel N j (-u)) = dlvpKernel N j u := by
  rw [dlvpKernel_even, star_dlvpKernel]

/-- Exact partition of unity: `∑ j, dlvpKernel N j u = δ₀(u)`. -/
theorem sum_dlvpKernel_eq_delta (u : ZMod N) :
    ∑ j : Fin (dlvpScaleCount N + 1), dlvpKernel N j u = if u = 0 then (1 : ℂ) else 0 := by
  set J := dlvpScaleCount N
  by_cases hJ : J = 0
  · have h1 : (Finset.univ : Finset (Fin (J + 1))) = {⟨0, by omega⟩} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
    rw [h1, Finset.sum_singleton, dlvpKernel_def]
    simp [J, hJ]
  · have hlow : ∀ (m : ℕ), 1 ≤ m → ∀ (hmJ : m ≤ J),
        ∑ j : Fin m, dlvpKernel N ⟨j.val, Nat.lt_succ_of_lt (lt_of_lt_of_le j.isLt hmJ)⟩ u =
          dlvpPartial N (m - 1) u := by
      intro m hm1 hmJ
      induction m with
      | zero => omega
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.val_last, dlvpKernel_def,
            show (0 : ℕ) ≠ dlvpScaleCount N by omega, ↓reduceIte, tsub_self]
        · have hprev : ∑ j : Fin m,
              dlvpKernel N ⟨j.castSucc.val, Nat.lt_succ_of_lt
                (lt_of_lt_of_le j.castSucc.isLt hmJ)⟩ u = dlvpPartial N (m - 1) u :=
            ih (by omega) (by omega)
          rw [hprev, dlvpKernel_def]
          have hne : m ≠ dlvpScaleCount N := by omega
          simp only [Fin.val_last, hne, ↓reduceIte, hm0, Nat.add_sub_cancel]
          ring
    rw [Fin.sum_univ_castSucc]
    have hlowJ : ∑ j : Fin J, dlvpKernel N j.castSucc u = dlvpPartial N (J - 1) u := by
      have := hlow J (by omega) le_rfl
      exact (Finset.sum_congr rfl fun j _ ↦ by congr 1).trans this
    rw [hlowJ, dlvpKernel_def]
    simp [J, hJ]

theorem dft_dlvpPartial_eq {j : ℕ} (hj : j < dlvpScaleCount N) (k : ZMod N) :
    𝓕 (dlvpPartial N j) k = (dlvpPartialHatReal N j k : ℂ) := by
  have h2 := two_pow_le_half_of_lt_dlvpScaleCount hj
  have h1 : 2 * 2 ^ j ≤ N + 1 := by
    have : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hfn : dlvpPartial N j =
      (2 : ℂ) • fejerKernel N (2 ^ (j + 1)) - fejerKernel N (2 ^ j) := by
    ext u; simp [dlvpPartial_def]
  rw [hfn, map_sub, Pi.sub_apply, dft.map_smul, Pi.smul_apply, smul_eq_mul,
    dft_fejerKernel (Nat.one_le_pow _ 2 (by norm_num)) (by omega),
    dft_fejerKernel (Nat.one_le_pow _ 2 (by norm_num)) h1]
  simp [dlvpPartialHatReal_def]

omit [NeZero N] in
private lemma dlvpPartialHatReal_bounds (j : ℕ) (k : ZMod N) :
    0 ≤ dlvpPartialHatReal N j k ∧ dlvpPartialHatReal N j k ≤ 1 ∧
    (circDist N k 0 ≤ (2 : ℝ) ^ j → dlvpPartialHatReal N j k = 1) ∧
    ((2 : ℝ) ^ (j + 1) ≤ circDist N k 0 → dlvpPartialHatReal N j k = 0) := by
  set d := circDist N k 0
  have hd0 : 0 ≤ d := circDist_nonneg k 0
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
  rw [dlvpPartialHatReal_def, h2j1]
  by_cases h1 : d ≤ (2 : ℝ) ^ j
  · have ha : 0 ≤ 1 - d / (2 * (2 : ℝ) ^ j) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hb : 0 ≤ 1 - d / (2 : ℝ) ^ j := by rw [sub_nonneg, div_le_one h2j]; exact h1
    rw [max_eq_right ha, max_eq_right hb]
    have heq : 2 * (1 - d / (2 * (2 : ℝ) ^ j)) - (1 - d / (2 : ℝ) ^ j) = 1 := by
      field_simp [h2j.ne']; ring
    rw [heq]; refine ⟨by norm_num, le_rfl, fun _ ↦ rfl, fun hge ↦ by linarith⟩
  · push Not at h1
    have hb : 1 - d / (2 : ℝ) ^ j ≤ 0 := by rw [sub_nonpos, one_le_div h2j]; linarith
    rw [max_eq_left hb, sub_zero]
    by_cases h2 : d ≤ 2 * (2 : ℝ) ^ j
    · have ha : 0 ≤ 1 - d / (2 * (2 : ℝ) ^ j) := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact h2
      rw [max_eq_right ha]
      refine ⟨by linarith, ?_, fun h ↦ by linarith, fun hge ↦ ?_⟩
      · have : 1 / 2 ≤ d / (2 * (2 : ℝ) ^ j) := by
          rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith
        linarith
      · have heq : d = 2 * (2 : ℝ) ^ j := by linarith
        rw [heq, div_self (by positivity)]; ring
    · push Not at h2
      have ha : 1 - d / (2 * (2 : ℝ) ^ j) ≤ 0 := by
        rw [sub_nonpos, one_le_div (by positivity)]; linarith
      rw [max_eq_left ha, mul_zero]
      exact ⟨le_rfl, by norm_num, fun h ↦ by linarith, fun _ ↦ rfl⟩

omit [NeZero N] in
private lemma dlvpPartialHatReal_mono {j : ℕ} (k : ZMod N) :
    dlvpPartialHatReal N j k ≤ dlvpPartialHatReal N (j + 1) k := by
  by_cases h : circDist N k 0 ≤ (2 : ℝ) ^ (j + 1)
  · rw [(dlvpPartialHatReal_bounds (j + 1) k).2.2.1 h]; exact (dlvpPartialHatReal_bounds j k).2.1
  · push Not at h
    rw [(dlvpPartialHatReal_bounds j k).2.2.2 h.le]; exact (dlvpPartialHatReal_bounds (j + 1) k).1

theorem dft_dlvpKernel_eq_ofReal (j : Fin (dlvpScaleCount N + 1)) (k : ZMod N) :
    𝓕 (dlvpKernel N j) k = (dlvpKernelHatReal N j k : ℂ) := by
  have hdelta : 𝓕 (fun u : ZMod N ↦ if u = 0 then (1 : ℂ) else 0) k = 1 := by
    have hfun : (fun u : ZMod N ↦ if u = 0 then (1 : ℂ) else 0) = Pi.single 0 (1 : ℂ) := by
      ext u; by_cases hu : u = 0 <;> simp [hu]
    rw [hfun, dft_delta]; simp
  rw [dlvpKernelHatReal_def]
  split_ifs with h1 h2 h3
  · have hfn : dlvpKernel N j = fun u : ZMod N ↦ if u = 0 then (1 : ℂ) else 0 := by
      ext u; simp only [dlvpKernel_def, h1, h2, ↓reduceIte]
    rw [hfn, hdelta]; simp
  · have hfn : dlvpKernel N j =
        (fun u : ZMod N ↦ if u = 0 then (1 : ℂ) else 0) -
          dlvpPartial N (dlvpScaleCount N - 1) := by
      ext u; simp only [dlvpKernel_def, h1, h2, ↓reduceIte, Pi.sub_apply]
    rw [hfn, map_sub, Pi.sub_apply, hdelta, dft_dlvpPartial_eq (by omega) k]; simp
  · have hfn : dlvpKernel N j = dlvpPartial N 0 := by
      ext u; rw [dlvpKernel_def]; simp only [h1, ↓reduceIte]; simp only [h3, ↓reduceIte]
    rw [hfn, dft_dlvpPartial_eq (by have := j.isLt; omega) k]
  · have hfn : dlvpKernel N j = dlvpPartial N j.val - dlvpPartial N (j.val - 1) := by
      ext u; simp only [dlvpKernel_def, h1, h3, ↓reduceIte, Pi.sub_apply]
    rw [hfn, map_sub, Pi.sub_apply,
      dft_dlvpPartial_eq (by have := j.isLt; omega) k,
      dft_dlvpPartial_eq (by have := j.isLt; omega) k]; simp

omit [NeZero N] in
/-- Nonnegativity and `[0, 1]` bounds for `dlvpKernelHatReal N j k`. -/
theorem dlvpKernelHatReal_nonneg (j : Fin (dlvpScaleCount N + 1)) (k : ZMod N) :
    0 ≤ dlvpKernelHatReal N j k ∧ dlvpKernelHatReal N j k ≤ 1 := by
  rw [dlvpKernelHatReal_def]
  split_ifs with h1 h2 h3
  · exact ⟨by norm_num, le_rfl⟩
  · have hb := dlvpPartialHatReal_bounds (N := N) (dlvpScaleCount N - 1) k
    exact ⟨by linarith, by linarith⟩
  · have hb := dlvpPartialHatReal_bounds (N := N) 0 k
    exact ⟨hb.1, hb.2.1⟩
  · have hmono : dlvpPartialHatReal N (j.val - 1) k ≤ dlvpPartialHatReal N j.val k := by
      have : j.val - 1 + 1 = j.val := by omega
      simpa [this] using dlvpPartialHatReal_mono (N := N) (j := j.val - 1) k
    have hb1 := dlvpPartialHatReal_bounds (N := N) j.val k
    have hb2 := dlvpPartialHatReal_bounds (N := N) (j.val - 1) k
    exact ⟨by linarith, by linarith⟩

/-- Exact frequency partition of unity: `∑ j, 𝓕 (dlvpKernel N j) k = 1`. -/
theorem sum_dft_dlvpKernel_eq_one (k : ZMod N) :
    ∑ j : Fin (dlvpScaleCount N + 1), 𝓕 (dlvpKernel N j) k = 1 := by
  have hsum : ∑ j : Fin (dlvpScaleCount N + 1), 𝓕 (dlvpKernel N j) k =
      𝓕 (fun u : ZMod N ↦ ∑ j : Fin (dlvpScaleCount N + 1), dlvpKernel N j u) k := by
    rw [← Finset.sum_apply, ← map_sum]
    exact congrArg (fun f ↦ 𝓕 f k) (by ext u; simp)
  rw [hsum]
  have hfn : (fun u : ZMod N ↦ ∑ j : Fin (dlvpScaleCount N + 1), dlvpKernel N j u) =
      Pi.single 0 (1 : ℂ) := by
    ext u; rw [sum_dlvpKernel_eq_delta]; by_cases hu : u = 0 <;> simp [hu]
  rw [hfn, dft_delta]; simp

/-- Uniform `L²` spectral sum bound: `∑ j, ‖𝓕 (dlvpKernel N j) k‖ ^ 2 ≤ 1`. -/
theorem sum_norm_dft_dlvpKernel_sq_le_one (k : ZMod N) :
    ∑ j : Fin (dlvpScaleCount N + 1), ‖𝓕 (dlvpKernel N j) k‖ ^ 2 ≤ 1 := by
  have h1 : ∑ j : Fin (dlvpScaleCount N + 1), dlvpKernelHatReal N j k = 1 := by
    have h := sum_dft_dlvpKernel_eq_one (N := N) k
    simp only [dft_dlvpKernel_eq_ofReal] at h
    exact Complex.ofReal_injective (by simpa using h)
  have hle : ∑ j : Fin (dlvpScaleCount N + 1), ‖𝓕 (dlvpKernel N j) k‖ ^ 2 ≤
      ∑ j : Fin (dlvpScaleCount N + 1), dlvpKernelHatReal N j k := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [dft_dlvpKernel_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have ⟨hnn, hle1⟩ := dlvpKernelHatReal_nonneg j k
    rw [abs_of_nonneg hnn]; nlinarith
  exact hle.trans_eq h1

/-- Nearest-neighbor frequency disjointness: if `|j - l| ≥ 2`, then
`𝓕 (dlvpKernel N j) k * 𝓕 (dlvpKernel N l) k = 0`. -/
theorem dft_dlvpKernel_mul_eq_zero_of_two_le_dist {j l : Fin (dlvpScaleCount N + 1)}
    (hdist : 2 ≤ Int.natAbs ((l.val : ℤ) - (j.val : ℤ))) (k : ZMod N) :
    𝓕 (dlvpKernel N j) k * 𝓕 (dlvpKernel N l) k = 0 := by
  suffices hord : ∀ a b : Fin (dlvpScaleCount N + 1), a.val + 2 ≤ b.val →
      dlvpKernelHatReal N a k * dlvpKernelHatReal N b k = 0 by
    rw [dft_dlvpKernel_eq_ofReal, dft_dlvpKernel_eq_ofReal, ← Complex.ofReal_mul]
    have : dlvpKernelHatReal N j k * dlvpKernelHatReal N l k = 0 := by
      rcases lt_or_gt_of_ne (show j.val ≠ l.val by omega) with hlt | hgt
      · exact hord j l (by omega)
      · rw [mul_comm]; exact hord l j (by omega)
    rw [this, Complex.ofReal_zero]
  intro a b hab
  have ha_lt : a.val < dlvpScaleCount N := by have := b.isLt; omega
  by_cases hcase : circDist N k 0 ≤ (2 : ℝ) ^ (a.val + 1)
  · suffices hb0 : dlvpKernelHatReal N b k = 0 by rw [hb0, mul_zero]
    have hpow : (2 : ℝ) ^ (a.val + 1) ≤ (2 : ℝ) ^ (b.val - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hle : circDist N k 0 ≤ (2 : ℝ) ^ (b.val - 1) := hcase.trans hpow
    rw [dlvpKernelHatReal_def]
    split_ifs with h1 h2 h3
    · omega
    · rw [(dlvpPartialHatReal_bounds (dlvpScaleCount N - 1) k).2.2.1 (by rwa [← h1]), sub_self]
    · omega
    · have hle2 : circDist N k 0 ≤ (2 : ℝ) ^ b.val :=
        hle.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [(dlvpPartialHatReal_bounds b.val k).2.2.1 hle2,
        (dlvpPartialHatReal_bounds (b.val - 1) k).2.2.1 hle, sub_self]
  · push Not at hcase
    suffices ha0 : dlvpKernelHatReal N a k = 0 by rw [ha0, zero_mul]
    rw [dlvpKernelHatReal_def]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · exact (dlvpPartialHatReal_bounds 0 k).2.2.2 (by simpa [h3] using hcase.le)
    · have hge2 : (2 : ℝ) ^ (a.val - 1 + 1) ≤ circDist N k 0 := by
        have : a.val - 1 + 1 = a.val := by omega
        rw [this]
        exact (pow_le_pow_right₀ (by norm_num) (by omega : a.val ≤ a.val + 1)).trans hcase.le
      rw [(dlvpPartialHatReal_bounds a.val k).2.2.2 hcase.le,
        (dlvpPartialHatReal_bounds (a.val - 1) k).2.2.2 hge2, sub_self]

/-- Exact reproducing identity in frequency: `∑ j, 𝓕 (ψ_j) k * 𝓕 (ψ̃_j) k = 1`. -/
theorem sum_dft_dlvpKernel_mul_reprod_eq_one (k : ZMod N) :
    ∑ j : Fin (dlvpScaleCount N + 1),
      𝓕 (dlvpKernel N j) k * 𝓕 (dlvpReprodKernel N j) k = 1 := by
  have hrep : ∀ j : Fin (dlvpScaleCount N + 1),
      𝓕 (dlvpKernel N j) k * 𝓕 (dlvpReprodKernel N j) k = 𝓕 (dlvpKernel N j) k := fun j ↦ by
    have hfun : 𝓕 (dlvpReprodKernel N j) k =
        ∑ l ∈ Finset.univ.filter (fun l : Fin (dlvpScaleCount N + 1) ↦
          Int.natAbs ((l.val : ℤ) - (j.val : ℤ)) ≤ 1), 𝓕 (dlvpKernel N l) k := by
      have : dlvpReprodKernel N j = ∑ l ∈ Finset.univ.filter (fun l : Fin (dlvpScaleCount N + 1) ↦
          Int.natAbs ((l.val : ℤ) - (j.val : ℤ)) ≤ 1), dlvpKernel N l := by
        ext u; rw [dlvpReprodKernel_def, Finset.sum_apply]
      rw [this, map_sum, Finset.sum_apply]
    rw [hfun, Finset.mul_sum]
    have heq : ∑ l ∈ Finset.univ.filter (fun l : Fin (dlvpScaleCount N + 1) ↦
          Int.natAbs ((l.val : ℤ) - (j.val : ℤ)) ≤ 1),
        𝓕 (dlvpKernel N j) k * 𝓕 (dlvpKernel N l) k =
        ∑ l : Fin (dlvpScaleCount N + 1), 𝓕 (dlvpKernel N j) k * 𝓕 (dlvpKernel N l) k := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
      have hge : 2 ≤ Int.natAbs ((l.val : ℤ) - (j.val : ℤ)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl; omega
      exact dft_dlvpKernel_mul_eq_zero_of_two_le_dist hge k
    rw [heq, ← Finset.mul_sum, sum_dft_dlvpKernel_eq_one, mul_one]
  rw [Finset.sum_congr rfl fun j _ ↦ hrep j, sum_dft_dlvpKernel_eq_one]

/-- Top-block $L^1$ norm bound: `∑ u, ‖dlvpKernel N (Fin.last J) u‖ ≤ 4`. -/
theorem sum_norm_dlvpKernel_last_le_four :
    ∑ u : ZMod N, ‖dlvpKernel N (Fin.last (dlvpScaleCount N)) u‖ ≤ 4 := by
  set J := dlvpScaleCount N
  by_cases hJ : J = 0
  · have hdelta : ∀ u : ZMod N,
        ‖dlvpKernel N (Fin.last J) u‖ = if u = 0 then (1 : ℝ) else 0 := fun u ↦ by
      rw [dlvpKernel_def]; simp only [Fin.val_last, ↓reduceIte, J, hJ]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun u _ ↦ hdelta u, Finset.sum_ite_eq']
    simp
  · have h2 : 2 * 2 ^ (J - 1 + 1) ≤ N := two_pow_le_half_of_lt_dlvpScaleCount (by omega)
    have hpow1 : 1 ≤ 2 ^ J := Nat.one_le_pow J 2 (by norm_num)
    have hpow2 : 1 ≤ 2 ^ (J - 1) := Nat.one_le_pow (J - 1) 2 (by norm_num)
    have hJ1 : J - 1 + 1 = J := by omega
    rw [hJ1] at h2
    have hMN1 : 2 ^ J ≤ N := by omega
    have hMN2 : 2 ^ (J - 1) ≤ N :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : J - 1 ≤ J)).trans hMN1
    have hterm : ∀ u : ZMod N,
        ‖dlvpKernel N (Fin.last J) u‖ ≤
          (if u = 0 then (1 : ℝ) else 0) + 2 * fejerKernelReal N (2 ^ J) u +
            fejerKernelReal N (2 ^ (J - 1)) u := fun u ↦ by
      rw [dlvpKernel_def]
      simp only [Fin.val_last, show J = dlvpScaleCount N from rfl, ↓reduceIte,
        show dlvpScaleCount N ≠ 0 from hJ, dlvpPartial_def]
      rw [show dlvpScaleCount N - 1 + 1 = J by omega]
      change ‖(if u = 0 then (1 : ℂ) else 0) -
        (2 * fejerKernel N (2 ^ J) u - fejerKernel N (2 ^ (J - 1)) u)‖ ≤ _
      calc ‖(if u = 0 then (1 : ℂ) else 0) -
            (2 * fejerKernel N (2 ^ J) u - fejerKernel N (2 ^ (J - 1)) u)‖
        _ ≤ ‖if u = 0 then (1 : ℂ) else 0‖ +
              ‖2 * fejerKernel N (2 ^ J) u - fejerKernel N (2 ^ (J - 1)) u‖ := norm_sub_le _ _
        _ ≤ (if u = 0 then (1 : ℝ) else 0) +
              (‖(2 : ℂ) * fejerKernel N (2 ^ J) u‖ + ‖fejerKernel N (2 ^ (J - 1)) u‖) :=
            add_le_add (by split_ifs <;> simp) (norm_sub_le _ _)
        _ = (if u = 0 then (1 : ℝ) else 0) + 2 * fejerKernelReal N (2 ^ J) u +
              fejerKernelReal N (2 ^ (J - 1)) u := by
            rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, fejerKernel_apply, fejerKernel_apply,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (fejerKernelReal_nonneg ..), abs_of_nonneg (fejerKernelReal_nonneg ..)]
            ring
    calc ∑ u : ZMod N, ‖dlvpKernel N (Fin.last J) u‖
      _ ≤ ∑ u : ZMod N, ((if u = 0 then (1 : ℝ) else 0) + 2 * fejerKernelReal N (2 ^ J) u +
            fejerKernelReal N (2 ^ (J - 1)) u) := Finset.sum_le_sum fun u _ ↦ hterm u
      _ = 1 + 2 * 1 + 1 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, sum_fejerKernelReal_eq_one hpow1 hMN1,
            sum_fejerKernelReal_eq_one hpow2 hMN2]
      _ = 4 := by norm_num

end
end DlvpBlocks

end ZMod
