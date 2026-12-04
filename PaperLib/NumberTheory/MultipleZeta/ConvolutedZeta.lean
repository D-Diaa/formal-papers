module

public import PaperLib.NumberTheory.MultipleZeta.MultiVarPolylog

/-!
# Kaneko--Yamamoto Convoluted Multiple Zeta Values and Multi-Variable Extensions

This module defines the Kaneko--Yamamoto convoluted multiple zeta value
$\zeta(\mathbf{k} \circledast \mathbf{l})$ and its multi-variable complex extension
$\mathrm{Li}_{\mathbf{k} \circledast \mathbf{l}}(\mathbf{x}; \mathbf{y})$, establishing:
* explicit definitions, empty-list boundary evaluations, and nonempty cons expansions;
* absolute summability (`MultipleZeta.summable_norm_convolutedMvZeta`) and summability
  (`MultipleZeta.summable_convolutedMvZeta`) under the head-weight condition $k_1 + l_1 \ge 2$,
  positive tail weights, and prefix-product norm bounds
  $\bigl\|\prod_{i=1}^j x_i\bigr\| \le 1$, $\bigl\|\prod_{i=1}^j y_i\bigr\| \le 1$, derived
  directly from the logarithmic-power bounds in
  `PaperLib.NumberTheory.MultipleZeta.MultiVarPolylog`;
* summability of the real convoluted MZV series (`MultipleZeta.summable_convolutedZeta`), all-unit
  specialization bridges (`MultipleZeta.convolutedMvZeta_replicate_one`,
  `MultipleZeta.convolutedZeta_eq_convolutedMvZeta_one`), depth-$(1, 1)$ evaluations, and concrete
  non-vacuity witnesses.

## Main declarations

- `MultipleZeta.convolutedZeta`, `MultipleZeta.convolutedMvZeta`: Kaneko--Yamamoto convoluted
  multiple zeta values and multi-variable convoluted series
- `MultipleZeta.convolutedZeta_def`, `MultipleZeta.convolutedMvZeta_def`: explicit definitions
- `MultipleZeta.summable_norm_convolutedMvZeta`, `MultipleZeta.summable_convolutedMvZeta`,
  `MultipleZeta.summable_convolutedZeta`: absolute and real summability on prefix-product domains
- `MultipleZeta.convolutedMvZeta_replicate_one`,
  `MultipleZeta.convolutedZeta_eq_convolutedMvZeta_one`: specialization bridges to `convolutedZeta`
- `MultipleZeta.convolutedMvZeta_singleton`, `MultipleZeta.convolutedZeta_singleton`,
  `MultipleZeta.one_le_convolutedZeta_two_two`, `MultipleZeta.convolutedZeta_two_two_ne_zero`,
  `MultipleZeta.summable_convolutedMvZeta_prefix_witness`: depth-$(1, 1)$ evaluations and
  non-vacuity witnesses
-/

@[expose] public section

namespace MultipleZeta

section ConvolutedZeta

/-- **Kaneko--Yamamoto convoluted multiple zeta value** $\zeta(\mathbf{k} \circledast \mathbf{l})$:
for $\mathbf{k} = (k_1, \mathrm{ks})$ and $\mathbf{l} = (l_1, \mathrm{ls})$,
$\sum_{n=0}^\infty \frac{Z_n(\mathrm{ks})\,Z_{n+1}^\star(\mathrm{ls})}{(n + 1)^{k_1 + l_1}}$,
and $0$ if either list is empty. -/
noncomputable def convolutedZeta (k l : List ℕ) : ℝ :=
  match k, l with
  | k₁ :: ks, l₁ :: ls =>
      ∑' n : ℕ,
        seqHarmonicSum n (ks.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj) *
          seqHarmonicStarSum (n + 1) (ls.map fun lj m ↦ (1 : ℝ) / (m : ℝ) ^ lj) /
          ((n + 1 : ℝ) ^ (k₁ + l₁))
  | _, _ => 0

/-- **Multi-variable convoluted multiple zeta / polylogarithm series**
$\mathrm{Li}_{\mathbf{k} \circledast \mathbf{l}}(\mathbf{x}; \mathbf{y})$:
for $\mathbf{k} = (k_1, \mathrm{ks})$, $\mathbf{x} = (x_1, \mathrm{xs})$,
$\mathbf{l} = (l_1, \mathrm{ls})$, $\mathbf{y} = (y_1, \mathrm{ys})$,
$\sum_{n=0}^\infty \frac{(x_1 y_1)^{n+1}}{(n + 1)^{k_1 + l_1}}
  Z_n(\mathrm{ks}; \mathrm{xs})\,Z_{n+1}^\star(\mathrm{ls}; \mathrm{ys})$,
and $0$ otherwise. -/
noncomputable def convolutedMvZeta (k : List ℕ) (x : List ℂ) (l : List ℕ) (y : List ℂ) :
    ℂ :=
  match k, x, l, y with
  | k₁ :: ks, x₁ :: xs, l₁ :: ls, y₁ :: ys =>
      ∑' n : ℕ,
        (x₁ * y₁) ^ (n + 1) / ((n + 1 : ℂ) ^ (k₁ + l₁)) *
          mvHarmonicSum n ks xs * mvHarmonicStarSum (n + 1) ls ys
  | _, _, _, _ => 0

/-- Explicit definition of `MultipleZeta.convolutedZeta`. -/
theorem convolutedZeta_def (k l : List ℕ) :
    convolutedZeta k l = match k, l with
      | k₁ :: ks, l₁ :: ls =>
          ∑' n : ℕ,
            seqHarmonicSum n (ks.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj) *
              seqHarmonicStarSum (n + 1) (ls.map fun lj m ↦ (1 : ℝ) / (m : ℝ) ^ lj) /
              ((n + 1 : ℝ) ^ (k₁ + l₁))
      | _, _ => 0 := rfl

/-- Explicit definition of `MultipleZeta.convolutedMvZeta`. -/
theorem convolutedMvZeta_def (k : List ℕ) (x : List ℂ) (l : List ℕ) (y : List ℂ) :
    convolutedMvZeta k x l y = match k, x, l, y with
      | k₁ :: ks, x₁ :: xs, l₁ :: ls, y₁ :: ys =>
          ∑' n : ℕ,
            (x₁ * y₁) ^ (n + 1) / ((n + 1 : ℂ) ^ (k₁ + l₁)) *
              mvHarmonicSum n ks xs * mvHarmonicStarSum (n + 1) ls ys
      | _, _, _, _ => 0 := rfl

@[simp, grind =]
theorem convolutedZeta_nil_left (l : List ℕ) : convolutedZeta [] l = 0 := rfl

@[simp, grind =]
theorem convolutedZeta_nil_right (k : List ℕ) : convolutedZeta k [] = 0 := by
  cases k <;> rfl

@[simp, grind =]
theorem convolutedZeta_cons (k₁ : ℕ) (ks : List ℕ) (l₁ : ℕ) (ls : List ℕ) :
    convolutedZeta (k₁ :: ks) (l₁ :: ls) =
      ∑' n : ℕ,
        seqHarmonicSum n (ks.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj) *
          seqHarmonicStarSum (n + 1) (ls.map fun lj m ↦ (1 : ℝ) / (m : ℝ) ^ lj) /
          ((n + 1 : ℝ) ^ (k₁ + l₁)) := rfl

@[simp, grind =]
theorem convolutedMvZeta_nil_k (x : List ℂ) (l : List ℕ) (y : List ℂ) :
    convolutedMvZeta [] x l y = 0 := rfl

@[simp, grind =]
theorem convolutedMvZeta_nil_x (k : List ℕ) (l : List ℕ) (y : List ℂ) :
    convolutedMvZeta k [] l y = 0 := by cases k <;> rfl

@[simp, grind =]
theorem convolutedMvZeta_nil_l (k : List ℕ) (x : List ℂ) (y : List ℂ) :
    convolutedMvZeta k x [] y = 0 := by cases k <;> cases x <;> rfl

@[simp, grind =]
theorem convolutedMvZeta_nil_y (k : List ℕ) (x : List ℂ) (l : List ℕ) :
    convolutedMvZeta k x l [] = 0 := by cases k <;> cases x <;> cases l <;> rfl

@[simp, grind =]
theorem convolutedMvZeta_cons (k₁ : ℕ) (ks : List ℕ) (x₁ : ℂ) (xs : List ℂ)
    (l₁ : ℕ) (ls : List ℕ) (y₁ : ℂ) (ys : List ℂ) :
    convolutedMvZeta (k₁ :: ks) (x₁ :: xs) (l₁ :: ls) (y₁ :: ys) =
      ∑' n : ℕ,
        (x₁ * y₁) ^ (n + 1) / ((n + 1 : ℂ) ^ (k₁ + l₁)) *
          mvHarmonicSum n ks xs * mvHarmonicStarSum (n + 1) ls ys := rfl

/-- Absolute summability of the series defining `convolutedMvZeta` when $k_1 + l_1 \ge 2$,
positive tail weights, and prefix products of $x$ and $y$ bounded in norm by $1$. -/
theorem summable_norm_convolutedMvZeta {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ} {xs : List ℂ}
    {l₁ : ℕ} {ls : List ℕ} {y₁ : ℂ} {ys : List ℂ}
    (hlenx : (k₁ :: ks).length = (x₁ :: xs).length)
    (hleny : (l₁ :: ls).length = (y₁ :: ys).length)
    (hkl : 2 ≤ k₁ + l₁) (hks : ∀ c ∈ ks, 1 ≤ c) (hls : ∀ d ∈ ls, 1 ≤ d)
    (hprefx : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ 1)
    (hprefy : ∀ j < (y₁ :: ys).length, ‖((y₁ :: ys).take (j + 1)).prod‖ ≤ 1) :
    Summable (fun n : ℕ ↦ ‖(x₁ * y₁) ^ (n + 1) / ((n + 1 : ℂ) ^ (k₁ + l₁)) *
      mvHarmonicSum n ks xs * mvHarmonicStarSum (n + 1) ls ys‖) := by
  let Cx : ℝ := ((4 * (ks.length + 1) + 1 : ℕ) : ℝ) ^ ks.length
  let Cy : ℝ := 2 * ((4 * (ls.length + 1) + 1 : ℕ) : ℝ) ^ ls.length
  have hdom :
      Summable (fun n : ℕ ↦
        (Cx * Cy) * ((n + 1 : ℝ) ^ (1 / 2 : ℝ) / (n + 1 : ℝ) ^ 2)) := by
    have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-3 / 2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    refine ((hs.comp_injective (add_left_injective 1)).mul_left (Cx * Cy)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast _ 2,
      ← Real.rpow_sub (by positivity : (0 : ℝ) < n + 1)]
    norm_num
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  have hrew : (x₁ * y₁) ^ (n + 1) / ((n + 1 : ℂ) ^ (k₁ + l₁)) *
      mvHarmonicSum n ks xs * mvHarmonicStarSum (n + 1) ls ys =
      (x₁ ^ (n + 1) * mvHarmonicSum n ks xs) *
        (y₁ ^ (n + 1) * mvHarmonicStarSum (n + 1) ls ys) / ((n + 1 : ℂ) ^ (k₁ + l₁)) := by
    rw [mul_pow]; ring
  rw [hrew, norm_div, norm_mul, norm_pow]
  have hn_c : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
    rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hn_c]
  have hbx : ‖x₁ ^ (n + 1) * mvHarmonicSum n ks xs‖ ≤ Cx * (n + 1 : ℝ) ^ (1 / 4 : ℝ) :=
    (norm_mul_pow_mvHarmonicSum_le_log_pow (by simpa using hlenx) hks hprefx n).trans
      (one_add_log_pow_le_rpow_quarter ks.length n)
  have hby :
      ‖y₁ ^ (n + 1) * mvHarmonicStarSum (n + 1) ls ys‖ ≤
        Cy * (n + 1 : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := (norm_mul_pow_mvHarmonicStarSum_le_log_pow (by simpa using hleny) hls hprefy n).trans
      (one_add_log_pow_le_rpow_quarter ls.length (n + 1))
    have h24 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one])
    have hr : ((n + 1 : ℕ) + 1 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (n + 1 : ℝ) ^ (1 / 4 : ℝ) := by
      calc ((n + 1 : ℕ) + 1 : ℝ) ^ (1 / 4 : ℝ)
          ≤ (2 * (n + 1 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by positivity)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (n + 1 : ℝ) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow zero_le_two (by positivity)
        _ ≤ 2 * (n + 1 : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h24 (by positivity)
    exact h1.trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by dsimp [Cy]; ring))
  have hpow_ge : (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ (k₁ + l₁) :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hkl
  have hmul : ‖x₁ ^ (n + 1) * mvHarmonicSum n ks xs‖ *
      ‖y₁ ^ (n + 1) * mvHarmonicStarSum (n + 1) ls ys‖ ≤
      (Cx * Cy) * (n + 1 : ℝ) ^ (1 / 2 : ℝ) := by
    calc ‖x₁ ^ (n + 1) * mvHarmonicSum n ks xs‖ *
          ‖y₁ ^ (n + 1) * mvHarmonicStarSum (n + 1) ls ys‖
        ≤ (Cx * (n + 1 : ℝ) ^ (1 / 4 : ℝ)) * (Cy * (n + 1 : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hbx hby (norm_nonneg _) (by positivity)
      _ = (Cx * Cy) * ((n + 1 : ℝ) ^ (1 / 4 : ℝ) * (n + 1 : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = (Cx * Cy) * (n + 1 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < n + 1)]
          norm_num
  calc ‖x₁ ^ (n + 1) * mvHarmonicSum n ks xs‖ *
        ‖y₁ ^ (n + 1) * mvHarmonicStarSum (n + 1) ls ys‖ / (n + 1 : ℝ) ^ (k₁ + l₁)
      ≤ ((Cx * Cy) * (n + 1 : ℝ) ^ (1 / 2 : ℝ)) / (n + 1 : ℝ) ^ 2 :=
        (div_le_div_of_nonneg_right hmul (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge)
    _ = (Cx * Cy) * ((n + 1 : ℝ) ^ (1 / 2 : ℝ) / (n + 1 : ℝ) ^ 2) := by ring

/-- Summability of the series defining `convolutedMvZeta` when $k_1 + l_1 \ge 2$, positive tail
weights, and prefix products of $x$ and $y$ bounded in norm by $1$. -/
theorem summable_convolutedMvZeta {k₁ : ℕ} {ks : List ℕ} {x₁ : ℂ} {xs : List ℂ}
    {l₁ : ℕ} {ls : List ℕ} {y₁ : ℂ} {ys : List ℂ}
    (hlenx : (k₁ :: ks).length = (x₁ :: xs).length)
    (hleny : (l₁ :: ls).length = (y₁ :: ys).length)
    (hkl : 2 ≤ k₁ + l₁) (hks : ∀ c ∈ ks, 1 ≤ c) (hls : ∀ d ∈ ls, 1 ≤ d)
    (hprefx : ∀ j < (x₁ :: xs).length, ‖((x₁ :: xs).take (j + 1)).prod‖ ≤ 1)
    (hprefy : ∀ j < (y₁ :: ys).length, ‖((y₁ :: ys).take (j + 1)).prod‖ ≤ 1) :
    Summable (fun n : ℕ ↦ (x₁ * y₁) ^ (n + 1) / ((n + 1 : ℂ) ^ (k₁ + l₁)) *
      mvHarmonicSum n ks xs * mvHarmonicStarSum (n + 1) ls ys) :=
  (summable_norm_convolutedMvZeta hlenx hleny hkl hks hls hprefx hprefy).of_norm

private lemma zipWith_replicate_one_eq_map (ks : List ℕ) :
    List.zipWith (fun kj (xj : ℂ) (m : ℕ) ↦ xj ^ m / (m : ℂ) ^ kj)
        ks (List.replicate ks.length (1 : ℂ)) =
      (ks.map fun kj (m : ℕ) ↦ (1 : ℝ) / (m : ℝ) ^ kj).map
        fun f m ↦ Complex.ofRealHom (f m) := by
  induction ks with
  | nil => simp
  | cons kj ks' ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons,
      List.cons.injEq]
    exact ⟨funext fun m ↦ by simp [Complex.ofRealHom], ih⟩

private lemma mvHarmonicSum_replicate_one_eq_ofReal (n : ℕ) (ks : List ℕ) :
    mvHarmonicSum n ks (List.replicate ks.length 1) =
      ((seqHarmonicSum n (ks.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj) : ℝ) : ℂ) := by
  rw [mvHarmonicSum_def, ← Complex.ofRealHom_eq_coe,
    seqHarmonicSum_map_ringHom Complex.ofRealHom, zipWith_replicate_one_eq_map]

private lemma mvHarmonicStarSum_replicate_one_eq_ofReal (n : ℕ) (ls : List ℕ) :
    mvHarmonicStarSum n ls (List.replicate ls.length 1) =
      ((seqHarmonicStarSum n (ls.map fun lj m ↦ (1 : ℝ) / (m : ℝ) ^ lj) : ℝ) : ℂ) := by
  rw [mvHarmonicStarSum_def, ← Complex.ofRealHom_eq_coe,
    seqHarmonicStarSum_map_ringHom Complex.ofRealHom, zipWith_replicate_one_eq_map]

/-- Summability of the real series defining `convolutedZeta (k₁ :: ks) (l₁ :: ls)` when
$k_1 + l_1 \ge 2$ and all tail entries are $\ge 1$. -/
theorem summable_convolutedZeta {k₁ : ℕ} {ks : List ℕ} {l₁ : ℕ} {ls : List ℕ}
    (hkl : 2 ≤ k₁ + l₁) (hks : ∀ c ∈ ks, 1 ≤ c) (hls : ∀ d ∈ ls, 1 ≤ d) :
    Summable (fun n : ℕ ↦
      seqHarmonicSum n (ks.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj) *
        seqHarmonicStarSum (n + 1) (ls.map fun lj m ↦ (1 : ℝ) / (m : ℝ) ^ lj) /
        ((n + 1 : ℝ) ^ (k₁ + l₁))) := by
  have hunit : ∀ (r : ℕ), ∀ z ∈ (1 : ℂ) :: List.replicate r (1 : ℂ), ‖z‖ ≤ 1 := by
    intro r z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · simp
    · rw [List.eq_of_mem_replicate hz']; simp
  have hc := summable_norm_convolutedMvZeta (k₁ := k₁) (ks := ks) (x₁ := 1)
    (xs := List.replicate ks.length 1) (l₁ := l₁) (ls := ls) (y₁ := 1)
    (ys := List.replicate ls.length 1) (by simp) (by simp) hkl hks hls
    (norm_prod_take_le_one_of_norm_le_one (hunit ks.length))
    (norm_prod_take_le_one_of_norm_le_one (hunit ls.length))
  have hnonneg : ∀ n : ℕ,
      0 ≤ seqHarmonicSum n (ks.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj) *
        seqHarmonicStarSum (n + 1) (ls.map fun lj m ↦ (1 : ℝ) / (m : ℝ) ^ lj) /
        ((n + 1 : ℝ) ^ (k₁ + l₁)) := fun n ↦ by
    have h1 : 0 ≤ seqHarmonicSum n (ks.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj) := by
      rw [seqHarmonicSum_eq_sum_strictAnti]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ by
        simp only [Fin.getElem_fin, List.getElem_map]; positivity
    have h2 :
        0 ≤ seqHarmonicStarSum (n + 1) (ls.map fun lj m ↦ (1 : ℝ) / (m : ℝ) ^ lj) := by
      rw [seqHarmonicStarSum_eq_sum_antitone]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ by
        simp only [Fin.getElem_fin, List.getElem_map]; positivity
    exact div_nonneg (mul_nonneg h1 h2) (by positivity)
  refine hc.congr fun n ↦ ?_
  rw [mvHarmonicSum_replicate_one_eq_ofReal, mvHarmonicStarSum_replicate_one_eq_ofReal,
    mul_one, one_pow]
  have hcast : (1 : ℂ) / ((n + 1 : ℂ) ^ (k₁ + l₁)) *
      ((seqHarmonicSum n (ks.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj) : ℝ) : ℂ) *
      ((seqHarmonicStarSum (n + 1) (ls.map fun lj m ↦ (1 : ℝ) / (m : ℝ) ^ lj) : ℝ) : ℂ) =
      (((seqHarmonicSum n (ks.map fun kj m ↦ (1 : ℝ) / (m : ℝ) ^ kj) *
        seqHarmonicStarSum (n + 1) (ls.map fun lj m ↦ (1 : ℝ) / (m : ℝ) ^ lj) /
        ((n + 1 : ℝ) ^ (k₁ + l₁)) : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (hnonneg n)]

/-- Bridge: at all-unit arguments $x = \{1\}^{|\mathbf{k}|}$ and $y = \{1\}^{|\mathbf{l}|}$,
`convolutedMvZeta` equals `(convolutedZeta k l : ℂ)`. -/
@[simp, grind =]
theorem convolutedMvZeta_replicate_one (k l : List ℕ) :
    convolutedMvZeta k (List.replicate k.length 1) l (List.replicate l.length 1) =
      (convolutedZeta k l : ℂ) := by
  cases k with
  | nil => simp
  | cons k₁ ks =>
    cases l with
    | nil => simp
    | cons l₁ ls =>
      simp only [List.length_cons, List.replicate_succ, convolutedMvZeta_cons, convolutedZeta_cons,
        Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [mvHarmonicSum_replicate_one_eq_ofReal, mvHarmonicStarSum_replicate_one_eq_ofReal]
      push_cast; ring

/-- Real-part specialization of `convolutedMvZeta` at all-unit arguments to `convolutedZeta`. -/
theorem convolutedZeta_eq_convolutedMvZeta_one (k l : List ℕ) :
    convolutedZeta k l =
      (convolutedMvZeta k (List.replicate k.length 1) l (List.replicate l.length 1)).re := by
  rw [convolutedMvZeta_replicate_one, Complex.ofReal_re]

/-- Depth-$(1, 1)$ evaluation of `MultipleZeta.convolutedMvZeta`:
$\mathrm{Li}_{[k_1] \circledast [l_1]}([x_1]; [y_1]) =
\sum_{n=0}^\infty \frac{(x_1 y_1)^{n+1}}{(n + 1)^{k_1 + l_1}}$. -/
theorem convolutedMvZeta_singleton (k₁ l₁ : ℕ) (x₁ y₁ : ℂ) :
    convolutedMvZeta [k₁] [x₁] [l₁] [y₁] =
      ∑' n : ℕ, (x₁ * y₁) ^ (n + 1) / ((n + 1 : ℂ) ^ (k₁ + l₁)) := by
  simp

/-- Depth-$(1, 1)$ evaluation of `MultipleZeta.convolutedZeta`:
$\zeta([k_1] \circledast [l_1]) = \sum_{n=0}^\infty \frac{1}{(n + 1)^{k_1 + l_1}}$. -/
theorem convolutedZeta_singleton (k₁ l₁ : ℕ) :
    convolutedZeta [k₁] [l₁] = ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ (k₁ + l₁)) := by
  simp

/-- Concrete non-vacuity witness: $1 \le \zeta([2] \circledast [2])$. -/
theorem one_le_convolutedZeta_two_two : 1 ≤ convolutedZeta [2] [2] := by
  rw [convolutedZeta_singleton]
  have hs : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ (2 + 2))) := by
    simpa using summable_convolutedZeta (k₁ := 2) (ks := []) (l₁ := 2) (ls := []) (by decide)
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
  simpa using hs.le_tsum 0 (fun _ _ ↦ by positivity)

/-- Concrete non-vanishing witness: $\zeta([2] \circledast [2]) \ne 0$. -/
theorem convolutedZeta_two_two_ne_zero : convolutedZeta [2] [2] ≠ 0 := by
  linarith [one_le_convolutedZeta_two_two]

/-- Concrete prefix-product summability witness where a tail entry has norm $> 1$:
`[1 / 2, 2]` has entry `2` of norm $2 > 1$, yet all nonempty prefix products have norm $\le 1$, so
`convolutedMvZeta [1, 1] [1 / 2, 2] [1] [1]` is summable. -/
theorem summable_convolutedMvZeta_prefix_witness :
    Summable (fun n : ℕ ↦
      ((1 / 2 : ℂ) * 1) ^ (n + 1) / ((n + 1 : ℂ) ^ (1 + 1)) *
        mvHarmonicSum n [1] [2] * mvHarmonicStarSum (n + 1) [] []) := by
  refine summable_convolutedMvZeta (k₁ := 1) (ks := [1]) (x₁ := 1 / 2) (xs := [2])
    (l₁ := 1) (ls := []) (y₁ := 1) (ys := []) rfl rfl (by decide)
    (fun c hc ↦ by simp only [List.mem_singleton] at hc; omega) (fun _ h ↦ nomatch h)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rcases j with _ | _ | j
    · norm_num
    · norm_num
    · simp at hj
  · rcases j with _ | j
    · simp
    · simp at hj

end ConvolutedZeta

end MultipleZeta
