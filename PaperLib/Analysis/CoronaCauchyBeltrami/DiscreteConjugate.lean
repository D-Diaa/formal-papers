module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DiscretePotential

/-!
# Global Discrete Harmonic Conjugate and Uniform Collar Oscillation Bound

Given the fine-grid Poisson/Neumann potentials `(U, F)` from `DiscretePotential`, this module:
1. Constructs the explicit global discrete harmonic conjugate `v = discConj Jx Jy` on `diskGrid k`
   using coordinate-rectangle convexity of `diskGrid k`, with exact discrete Cauchy-Riemann
   equations `v(i, j) - v(i, j - 1) = Jx(i, j)` and `v(i, j) - v(i - 1, j) = -Jy(i, j)`.
2. Proves `v - L.im` is `O(η)`-constant (`c j`) on each component `T j` of `Ω`.
3. Proves the uniform `δ`-only collar oscillation bound
   `|v p - (d.L (dyadicCenter k p)).im - c j| ≤ conjCollarBound δ + C_err * dyadicSide k`
   on every collar square `w ∈ d.cc.A2 j` using the edge bridges (`d.cc.hbridge`) and the
   interior/half-box Neumann gradient estimates from `DiscreteHarmonic`.
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal Real

namespace Complex

/-! ### Section 1: Global Discrete Harmonic Conjugate on `diskGrid k` -/

/-- Oriented discrete line integral `∑_{t=a}^{b-1} f t` on `ℤ`. -/
@[expose] public def sumInt (f : ℤ → ℝ) (a b : ℤ) : ℝ :=
  if a ≤ b then ∑ t ∈ Finset.Ico a b, f t else -(∑ t ∈ Finset.Ico b a, f t)

public lemma sumInt_def (f : ℤ → ℝ) (a b : ℤ) :
    sumInt f a b =
      if a ≤ b then ∑ t ∈ Finset.Ico a b, f t else -(∑ t ∈ Finset.Ico b a, f t) := rfl

@[simp] public lemma sumInt_self (f : ℤ → ℝ) (a : ℤ) : sumInt f a a = 0 := by
  simp [sumInt]

public lemma sumInt_step (f : ℤ → ℝ) (a b : ℤ) :
    sumInt f a (b + 1) - sumInt f a b = f b := by
  unfold sumInt
  by_cases hab : a ≤ b
  · have h1 : a ≤ b + 1 := by omega
    simp only [hab, h1, ↓reduceIte]
    have hico : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]; ring
  · by_cases heq : a = b + 1
    · subst heq
      have hnot : ¬(b + 1 ≤ b) := by omega
      simp only [le_refl, hnot, ↓reduceIte, Finset.Ico_self, Finset.sum_empty]
      have hico : Finset.Ico b (b + 1) = {b} := by ext x; simp; omega
      rw [hico, Finset.sum_singleton]; ring
    · have hnot1 : ¬(a ≤ b + 1) := by omega
      simp only [hab, hnot1, ↓reduceIte]
      have hico : Finset.Ico b a = insert b (Finset.Ico (b + 1) a) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]; ring

public lemma sumInt_step_sub (f : ℤ → ℝ) (a b : ℤ) :
    sumInt f a b - sumInt f a (b - 1) = f (b - 1) := by
  simpa [sub_add_cancel] using sumInt_step f a (b - 1)

private lemma sumInt_sub (f g : ℤ → ℝ) (a b : ℤ) :
    sumInt (fun t ↦ f t - g t) a b = sumInt f a b - sumInt g a b := by
  unfold sumInt; split_ifs
  · rw [Finset.sum_sub_distrib]
  · rw [Finset.sum_sub_distrib]; ring

private lemma sumInt_congr {f g : ℤ → ℝ} {a b : ℤ}
    (h : ∀ t, min a b ≤ t → t < max a b → f t = g t) :
    sumInt f a b = sumInt g a b := by
  unfold sumInt; split_ifs with hab
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
    exact h t (by rw [min_eq_left hab]; exact h1) (by rw [max_eq_right hab]; exact h2)
  · congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
    exact h t (by rw [min_eq_right (by omega)]; exact h1)
      (by rw [max_eq_left (by omega)]; exact h2)

private lemma sum_Ico_int_sub (g : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (g (t + 1) - g t) = g b - g a := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  subst hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hico : Finset.Ico a (a + (n + 1 : ℕ)) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp), ih (by omega)]
    push_cast; rw [add_assoc]; ring

public lemma sumInt_telescope (g : ℤ → ℝ) (a b : ℤ) :
    sumInt (fun t ↦ g (t + 1) - g t) a b = g b - g a := by
  unfold sumInt; split_ifs with hab
  · exact sum_Ico_int_sub g hab
  · rw [sum_Ico_int_sub g (by omega : b ≤ a)]; ring

public lemma abs_sumInt_le {f : ℤ → ℝ} {a b : ℤ} {B : ℝ}
    (hf : ∀ t, min a b ≤ t → t < max a b → |f t| ≤ B) :
    |sumInt f a b| ≤ (|b - a| : ℝ) * B := by
  unfold sumInt; split_ifs with hab
  · have hsum : |∑ t ∈ Finset.Ico a b, f t| ≤ ∑ _t ∈ Finset.Ico a b, B :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun t ht ↦ by
        rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
        exact hf t (by rw [min_eq_left hab]; exact h1) (by rw [max_eq_right hab]; exact h2)
    rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul] at hsum
    have hcard : ((b - a).toNat : ℝ) = (|b - a| : ℝ) := by
      have : ((b - a).toNat : ℤ) = |b - a| := by rw [abs_of_nonneg (by omega)]; omega
      exact_mod_cast this
    rwa [hcard] at hsum
  · rw [abs_neg]
    have hsum : |∑ t ∈ Finset.Ico b a, f t| ≤ ∑ _t ∈ Finset.Ico b a, B :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun t ht ↦ by
        rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
        exact hf t (by rw [min_eq_right (by omega)]; exact h1)
          (by rw [max_eq_left (by omega)]; exact h2)
    rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul] at hsum
    have hcard : ((a - b).toNat : ℝ) = (|b - a| : ℝ) := by
      have : ((a - b).toNat : ℤ) = |b - a| := by rw [abs_of_neg (by omega)]; omega
      exact_mod_cast this
    rwa [hcard] at hsum

/-- Horizontal discrete flux `Jx (i, j)` across primal edge `(i, j) → (i + 1, j)`. -/
@[expose] public def discFluxX (Ω : Finset (ℤ × ℤ)) (U F : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (if p ∈ Ω ∨ (p.1 + 1, p.2) ∈ Ω then 0 else F (p.1 + 1, p.2) - F p) + (U (p.1 + 1, p.2) - U p)

/-- Vertical discrete flux `Jy (i, j)` across primal edge `(i, j) → (i, j + 1)`. -/
@[expose] public def discFluxY (Ω : Finset (ℤ × ℤ)) (U F : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (if p ∈ Ω ∨ (p.1, p.2 + 1) ∈ Ω then 0 else F (p.1, p.2 + 1) - F p) + (U (p.1, p.2 + 1) - U p)

public lemma discFluxX_def (Ω : Finset (ℤ × ℤ)) (U F : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discFluxX Ω U F p =
      (if p ∈ Ω ∨ (p.1 + 1, p.2) ∈ Ω then 0 else F (p.1 + 1, p.2) - F p) +
        (U (p.1 + 1, p.2) - U p) := rfl

public lemma discFluxY_def (Ω : Finset (ℤ × ℤ)) (U F : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discFluxY Ω U F p =
      (if p ∈ Ω ∨ (p.1, p.2 + 1) ∈ Ω then 0 else F (p.1, p.2 + 1) - F p) +
        (U (p.1, p.2 + 1) - U p) := rfl

/-- Discrete divergence of a flux pair `(Jx, Jy)` at `p`. -/
@[expose] public def discDiv (Jx Jy : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  Jx p - Jx (p.1 - 1, p.2) + Jy p - Jy (p.1, p.2 - 1)

/-- Explicit global discrete harmonic conjugate on `ℤ × ℤ` associated to `(Jx, Jy)`. -/
@[expose] public def discConj (Jx Jy : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  sumInt (fun x ↦ -Jy (x + 1, 0)) 0 p.1 + sumInt (fun y ↦ Jx (p.1, y + 1)) 0 p.2

/-- Coordinate-rectangle convexity in `y` for the integer-defined `diskGrid k`. -/
public lemma diskGrid_y_between {k : ℕ} {i j y : ℤ} (hij : (i, j) ∈ diskGrid k)
    (hy1 : min 0 j ≤ y) (hy2 : y ≤ max 0 j) : (i, y) ∈ diskGrid k := by
  have hmem := (Finset.mem_filter.mp hij).2
  have hsq : (2 * y + 1) ^ 2 ≤ (2 * j + 1) ^ 2 := by
    by_cases hj : 0 ≤ j
    · rw [min_eq_left hj] at hy1; rw [max_eq_right hj] at hy2; nlinarith
    · rw [min_eq_right (by omega)] at hy1; rw [max_eq_left (by omega)] at hy2
      by_cases hy0 : y = 0
      · subst hy0; nlinarith
      · nlinarith
  have hlt : (2 * i + 1) ^ 2 + (2 * y + 1) ^ 2 < 4 * (4 : ℤ) ^ k := by linarith
  have hbox : (i, y) ∈ gridBox ((2 : ℤ) ^ k + 2) := by
    have h4 : (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2p : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
    have hcoord : ∀ x : ℤ, (2 * x + 1) ^ 2 < 4 * (4 : ℤ) ^ k → |x| ≤ (2 : ℤ) ^ k + 2 := by
      intro x hx; rw [h4] at hx; rw [abs_le]; constructor <;> nlinarith
    exact mem_gridBox_iff.mpr (max_le (hcoord i (by nlinarith [sq_nonneg (2 * y + 1)]))
      (hcoord y (by nlinarith [sq_nonneg (2 * i + 1)])))
  exact Finset.mem_filter.mpr ⟨hbox, hlt⟩

/-- Zero divergence of `(discFluxX Ω U F, discFluxY Ω U F)` at every point of `diskGrid k`. -/
public lemma discDiv_flux_eq_zero {k : ℕ} {Ω : Finset (ℤ × ℤ)} {U F : ℤ × ℤ → ℝ}
    (hUΩ : ∀ p ∈ Ω, discLap U p = 0)
    (hFV : ∀ p ∈ diskGrid k \ Ω, discLapNeu Ω F p = -discLap U p)
    {p : ℤ × ℤ} (hp : p ∈ diskGrid k) :
    discDiv (discFluxX Ω U F) (discFluxY Ω U F) p = 0 := by
  unfold discDiv discFluxX discFluxY
  have hU_part : (U (p.1 + 1, p.2) - U p) - (U (p.1 - 1 + 1, p.2) - U (p.1 - 1, p.2)) +
      (U (p.1, p.2 + 1) - U p) - (U (p.1, p.2 - 1 + 1) - U (p.1, p.2 - 1)) = discLap U p := by
    rw [sub_add_cancel, sub_add_cancel, discLap_eq]; ring
  by_cases hpΩ : p ∈ Ω
  · have h1 : p ∈ Ω ∨ (p.1 + 1, p.2) ∈ Ω := Or.inl hpΩ
    have h2 : (p.1 - 1, p.2) ∈ Ω ∨ (p.1 - 1 + 1, p.2) ∈ Ω := Or.inr (by simpa using hpΩ)
    have h3 : p ∈ Ω ∨ (p.1, p.2 + 1) ∈ Ω := Or.inl hpΩ
    have h4 : (p.1, p.2 - 1) ∈ Ω ∨ (p.1, p.2 - 1 + 1) ∈ Ω := Or.inr (by simpa using hpΩ)
    simp only [h1, h2, h3, h4, ↓reduceIte, zero_add]
    rw [hU_part, hUΩ p hpΩ]
  · have hpV : p ∈ diskGrid k \ Ω := Finset.mem_sdiff.mpr ⟨hp, hpΩ⟩
    have hF_part :
        (if p ∈ Ω ∨ (p.1 + 1, p.2) ∈ Ω then 0 else F (p.1 + 1, p.2) - F p) -
        (if (p.1 - 1, p.2) ∈ Ω ∨ (p.1 - 1 + 1, p.2) ∈ Ω then 0
          else F (p.1 - 1 + 1, p.2) - F (p.1 - 1, p.2)) +
        (if p ∈ Ω ∨ (p.1, p.2 + 1) ∈ Ω then 0 else F (p.1, p.2 + 1) - F p) -
        (if (p.1, p.2 - 1) ∈ Ω ∨ (p.1, p.2 - 1 + 1) ∈ Ω then 0
          else F (p.1, p.2 - 1 + 1) - F (p.1, p.2 - 1)) = discLapNeu Ω F p := by
      rw [sub_add_cancel, sub_add_cancel]
      simp only [discLapNeu_def, nbrsNeu_def]
      rw [Finset.sum_filter, nbrs4_def]
      have hne1 : (p.1 + 1, p.2) ∉
          ({(p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} : Finset (ℤ × ℤ)) := by
        simp [Prod.ext_iff]; omega
      have hne2 : (p.1 - 1, p.2) ∉ ({(p.1, p.2 + 1), (p.1, p.2 - 1)} : Finset (ℤ × ℤ)) := by
        simp [Prod.ext_iff]
      have hne3 : (p.1, p.2 + 1) ∉ ({(p.1, p.2 - 1)} : Finset (ℤ × ℤ)) := by
        simp [Prod.ext_iff]; omega
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
        Finset.sum_singleton]
      simp only [hpΩ, false_or, or_false]
      split_ifs <;> ring
    have hF_eq := hFV p hpV
    linarith [hU_part, hF_part, hF_eq]

/-- Exact vertical difference of `discConj` everywhere on `ℤ × ℤ`. -/
public lemma discConj_dy (Jx Jy : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discConj Jx Jy p - discConj Jx Jy (p.1, p.2 - 1) = Jx p := by
  unfold discConj
  have h := sumInt_step_sub (fun y ↦ Jx (p.1, y + 1)) 0 p.2
  simp only [sub_add_cancel] at h
  linarith

/-- Exact horizontal difference of `discConj` on `diskGrid k` when `discDiv Jx Jy = 0`. -/
public lemma discConj_dx {k : ℕ} {Jx Jy : ℤ × ℤ → ℝ}
    (hdiv : ∀ q ∈ diskGrid k, discDiv Jx Jy q = 0) {p : ℤ × ℤ} (hp : p ∈ diskGrid k) :
    discConj Jx Jy p - discConj Jx Jy (p.1 - 1, p.2) = -Jy p := by
  unfold discConj
  have h1 : sumInt (fun x ↦ -Jy (x + 1, 0)) 0 p.1 -
      sumInt (fun x ↦ -Jy (x + 1, 0)) 0 (p.1 - 1) = -Jy (p.1, 0) := by
    have := sumInt_step_sub (fun x ↦ -Jy (x + 1, 0)) 0 p.1
    simpa [sub_add_cancel] using this
  have h2 : sumInt (fun y ↦ Jx (p.1, y + 1)) 0 p.2 -
      sumInt (fun y ↦ Jx (p.1 - 1, y + 1)) 0 p.2 =
      sumInt (fun y ↦ -(Jy (p.1, y + 1) - Jy (p.1, y))) 0 p.2 := by
    rw [← sumInt_sub]
    refine sumInt_congr fun y hy1 hy2 ↦ ?_
    have hy_in : (p.1, y + 1) ∈ diskGrid k := by
      refine diskGrid_y_between hp ?_ ?_
      · rcases le_total 0 p.2 with h0 | h0
        · rw [min_eq_left h0] at hy1 ⊢; omega
        · rw [min_eq_right h0] at hy1 ⊢; omega
      · rcases le_total 0 p.2 with h0 | h0
        · rw [max_eq_right h0] at hy2 ⊢; omega
        · rw [max_eq_left h0] at hy2 ⊢; omega
    have hd := hdiv (p.1, y + 1) hy_in
    unfold discDiv at hd
    simp only [add_sub_cancel_right] at hd
    linarith
  have h3 : sumInt (fun y ↦ -(Jy (p.1, y + 1) - Jy (p.1, y))) 0 p.2 =
      -(Jy (p.1, p.2) - Jy (p.1, 0)) := by
    have ht := sumInt_telescope (fun y ↦ -Jy (p.1, y)) 0 p.2
    have hfun : (fun y ↦ -(Jy (p.1, y + 1) - Jy (p.1, y))) =
        fun y ↦ -Jy (p.1, y + 1) - -Jy (p.1, y) := by ext y; ring
    rw [hfun, ht]; ring
  linarith

/-- Horizontal line-integration bound for `discConj`. -/
public lemma abs_discConj_sub_horiz {k : ℕ} {Jx Jy : ℤ × ℤ → ℝ}
    (hdiv : ∀ q ∈ diskGrid k, discDiv Jx Jy q = 0) {x₁ x₂ y : ℤ} {B : ℝ}
    (hstep : ∀ i, min x₁ x₂ < i → i ≤ max x₁ x₂ → (i, y) ∈ diskGrid k ∧ |Jy (i, y)| ≤ B) :
    |discConj Jx Jy (x₂, y) - discConj Jx Jy (x₁, y)| ≤ (|x₂ - x₁| : ℝ) * B := by
  have ht := sumInt_telescope (fun x ↦ discConj Jx Jy (x, y)) x₁ x₂
  rw [← ht]
  have hcongr : sumInt (fun x ↦ discConj Jx Jy (x + 1, y) - discConj Jx Jy (x, y)) x₁ x₂ =
      sumInt (fun x ↦ -Jy (x + 1, y)) x₁ x₂ := by
    refine sumInt_congr fun x hx1 hx2 ↦ ?_
    have hmem := (hstep (x + 1) (by omega) (by omega)).1
    simpa [add_sub_cancel_right] using discConj_dx hdiv hmem
  rw [hcongr]
  refine abs_sumInt_le fun x hx1 hx2 ↦ ?_
  rw [abs_neg]
  exact (hstep (x + 1) (by omega) (by omega)).2

/-- Vertical line-integration bound for `discConj`. -/
public lemma abs_discConj_sub_vert {Jx Jy : ℤ × ℤ → ℝ} {x y₁ y₂ : ℤ} {B : ℝ}
    (hstep : ∀ j, min y₁ y₂ < j → j ≤ max y₁ y₂ → |Jx (x, j)| ≤ B) :
    |discConj Jx Jy (x, y₂) - discConj Jx Jy (x, y₁)| ≤ (|y₂ - y₁| : ℝ) * B := by
  have ht := sumInt_telescope (fun y ↦ discConj Jx Jy (x, y)) y₁ y₂
  rw [← ht]
  have hcongr : sumInt (fun y ↦ discConj Jx Jy (x, y + 1) - discConj Jx Jy (x, y)) y₁ y₂ =
      sumInt (fun y ↦ Jx (x, y + 1)) y₁ y₂ := by
    refine sumInt_congr fun y _ _ ↦ ?_
    simpa [add_sub_cancel_right] using discConj_dy Jx Jy (x, y + 1)
  rw [hcongr]
  exact abs_sumInt_le fun y hy1 hy2 ↦ hstep (y + 1) (by omega) (by omega)

/-! ### Section 2: Component-Constant Accuracy of `v - L.im` on `T j` -/

/-- Real Cauchy-Riemann identities in `fderiv` form for a complex-differentiable function. -/
private lemma holo_cauchy_riemann_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    fderiv ℝ (fun w ↦ (f w).im) z 1 = -fderiv ℝ (fun w ↦ (f w).re) z Complex.I ∧
    fderiv ℝ (fun w ↦ (f w).im) z Complex.I = fderiv ℝ (fun w ↦ (f w).re) z 1 := by
  have hd : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)) z :=
    hf.hasDerivAt.hasFDerivAt
  have hdR := hd.restrictScalars ℝ
  have hre := (Complex.reCLM.hasFDerivAt.comp z hdR).fderiv
  have him := (Complex.imCLM.hasFDerivAt.comp z hdR).fderiv
  have hre1 : fderiv ℝ (fun w ↦ (f w).re) z 1 = (deriv f z).re := by
    change fderiv ℝ (Complex.reCLM ∘ f) z 1 = (deriv f z).re
    rw [hre]; simp
  have hreI : fderiv ℝ (fun w ↦ (f w).re) z Complex.I = -(deriv f z).im := by
    change fderiv ℝ (Complex.reCLM ∘ f) z Complex.I = -(deriv f z).im
    rw [hre]; simp
  have him1 : fderiv ℝ (fun w ↦ (f w).im) z 1 = (deriv f z).im := by
    change fderiv ℝ (Complex.imCLM ∘ f) z 1 = (deriv f z).im
    rw [him]; simp
  have himI : fderiv ℝ (fun w ↦ (f w).im) z Complex.I = (deriv f z).re := by
    change fderiv ℝ (Complex.imCLM ∘ f) z Complex.I = (deriv f z).re
    rw [him]; simp
  exact ⟨by linarith, by linarith⟩

/-- Induction on `ReflTransGen` extracting a step count independent of the test function. -/
private lemma reflTransGen_dist_bound {α : Type*} {S : Finset α} {r : α → α → Prop}
    {a b : α} (h : Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ r x y) a b) :
    ∃ n : ℕ, ∀ (f : α → ℝ) (E : ℝ), 0 ≤ E →
      (∀ x ∈ S, ∀ y ∈ S, r x y → |f x - f y| ≤ E) → |f a - f b| ≤ (n : ℝ) * E := by
  induction h with
  | refl =>
      refine ⟨0, fun f E _ _ ↦ ?_⟩
      simp
  | @tail y z _ hyz ih =>
      rcases ih with ⟨n, hn⟩
      rcases hyz with ⟨hyS, hzS, hryz⟩
      refine ⟨n + 1, fun f E hE hstep ↦ ?_⟩
      have h1 := hn f E hE hstep
      have h2 := hstep y hyS z hzS hryz
      have htri : |f a - f z| ≤ |f a - f y| + |f y - f z| := by
        have := abs_add_le (f a - f y) (f y - f z)
        simpa [sub_add_sub_cancel] using this
      push_cast; linarith

/-- Clamping `x ∈ [a, b]` (`a < b`) into `[a, b - 1]` stays within `{⌊x⌋, ⌊x⌋ - 1}`. -/
private lemma clamp_int_mem_and_close {a b : ℤ} {x : ℝ} (hab : a < b)
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    let m : ℤ := if (b : ℝ) ≤ x then b - 1 else ⌊x⌋
    a ≤ m ∧ m < b ∧ (m = ⌊x⌋ ∨ m = ⌊x⌋ - 1) := by
  intro m
  dsimp [m]; split_ifs with h
  · have hxeq : x = (b : ℝ) := le_antisymm hxb h
    have hfl : ⌊x⌋ = b := by rw [hxeq, Int.floor_intCast]
    exact ⟨by omega, by omega, Or.inr (by omega)⟩
  · push Not at h
    exact ⟨Int.le_floor.mpr hax, Int.floor_lt.mpr h, Or.inl rfl⟩

/-- Touching dyadic squares contain 8-adjacent level-`k` subcells (`k ≥ max q₁.1 q₂.1`). -/
private lemma exists_adj8_of_sqTouch {k : ℕ} {q₁ q₂ : ℕ × ℤ × ℤ}
    (h1 : q₁.1 ≤ k) (h2 : q₂.1 ≤ k) (ht : sqTouch q₁ q₂) :
    ∃ a₁ ∈ gridRefineSquare k q₁.1 q₁.2, ∃ a₂ ∈ gridRefineSquare k q₂.1 q₂.2,
      |a₁.1 - a₂.1| ≤ 1 ∧ |a₁.2 - a₂.2| ≤ 1 := by
  obtain ⟨z, hz1, hz2⟩ := ht
  have hη : 0 < dyadicSide k := dyadicSide_pos k
  set L₁ : ℤ := (2 : ℤ) ^ (k - q₁.1)
  set L₂ : ℤ := (2 : ℤ) ^ (k - q₂.1)
  have hL₁ : 0 < L₁ := by dsimp [L₁]; positivity
  have hL₂ : 0 < L₂ := by dsimp [L₂]; positivity
  have hbd : ∀ (q : ℕ × ℤ × ℤ) (hq : q.1 ≤ k), z ∈ dyadicSquare q.1 q.2 →
      ((q.2.1 * (2 : ℤ) ^ (k - q.1) : ℤ) : ℝ) ≤ z.re / dyadicSide k ∧
      z.re / dyadicSide k ≤ (((q.2.1 + 1) * (2 : ℤ) ^ (k - q.1) : ℤ) : ℝ) ∧
      ((q.2.2 * (2 : ℤ) ^ (k - q.1) : ℤ) : ℝ) ≤ z.im / dyadicSide k ∧
      z.im / dyadicSide k ≤ (((q.2.2 + 1) * (2 : ℤ) ^ (k - q.1) : ℤ) : ℝ) := by
    intro q hq ⟨hx1, hx2, hy1, hy2⟩
    have hs := dyadicSide_eq_pow_mul hq
    rw [hs] at hx1 hx2 hy1 hy2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hη]; push_cast; linarith
    · rw [div_le_iff₀ hη]; push_cast; linarith
    · rw [le_div_iff₀ hη]; push_cast; linarith
    · rw [div_le_iff₀ hη]; push_cast; linarith
  obtain ⟨hx1l, hx1u, hy1l, hy1u⟩ := hbd q₁ h1 hz1
  obtain ⟨hx2l, hx2u, hy2l, hy2u⟩ := hbd q₂ h2 hz2
  have cx1 := clamp_int_mem_and_close (by nlinarith : q₁.2.1 * L₁ < (q₁.2.1 + 1) * L₁) hx1l hx1u
  have cy1 := clamp_int_mem_and_close (by nlinarith : q₁.2.2 * L₁ < (q₁.2.2 + 1) * L₁) hy1l hy1u
  have cx2 := clamp_int_mem_and_close (by nlinarith : q₂.2.1 * L₂ < (q₂.2.1 + 1) * L₂) hx2l hx2u
  have cy2 := clamp_int_mem_and_close (by nlinarith : q₂.2.2 * L₂ < (q₂.2.2 + 1) * L₂) hy2l hy2u
  set ix1 : ℤ := if (((q₁.2.1 + 1) * L₁ : ℤ) : ℝ) ≤ z.re / dyadicSide k
    then (q₁.2.1 + 1) * L₁ - 1 else ⌊z.re / dyadicSide k⌋
  set iy1 : ℤ := if (((q₁.2.2 + 1) * L₁ : ℤ) : ℝ) ≤ z.im / dyadicSide k
    then (q₁.2.2 + 1) * L₁ - 1 else ⌊z.im / dyadicSide k⌋
  set ix2 : ℤ := if (((q₂.2.1 + 1) * L₂ : ℤ) : ℝ) ≤ z.re / dyadicSide k
    then (q₂.2.1 + 1) * L₂ - 1 else ⌊z.re / dyadicSide k⌋
  set iy2 : ℤ := if (((q₂.2.2 + 1) * L₂ : ℤ) : ℝ) ≤ z.im / dyadicSide k
    then (q₂.2.2 + 1) * L₂ - 1 else ⌊z.im / dyadicSide k⌋
  refine ⟨(ix1, iy1), mem_gridRefineSquare_iff.mpr ⟨cx1.1, cx1.2.1, cy1.1, cy1.2.1⟩,
    (ix2, iy2), mem_gridRefineSquare_iff.mpr ⟨cx2.1, cx2.2.1, cy2.1, cy2.2.1⟩, ?_, ?_⟩
  · rcases cx1.2.2 with h | h <;> rcases cx2.2.2 with h' | h' <;>
      rw [h, h', abs_le] <;> omega
  · rcases cy1.2.2 with h | h <;> rcases cy2.2.2 with h' | h' <;>
      rw [h, h', abs_le] <;> omega

/-- Every cell of `gridRefineSquare k q.1 q.2` (`q ∈ d.cc.T j`) belongs to `omegaGrid d k`. -/
public lemma gridRefineSquare_T_subset_omegaGrid {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ}
    {A₂ : Finset ℂ} (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hk : d.cc.M₀ ≤ k)
    {j : Fin d.cc.N} {q : ℕ × ℤ × ℤ} (hq : q ∈ d.cc.T j) {p : ℤ × ℤ}
    (hp : p ∈ gridRefineSquare k q.1 q.2) : p ∈ omegaGrid d k := by
  have hqΩ : q ∈ d.cc.sOmega := d.cc.hT_sub j hq
  have hqM : q.1 ≤ d.cc.M₀ := by have := d.cc.hM q (d.cc.hS_Ω_sub hqΩ); omega
  have hpar : dyadicParent^[k - q.1] p = q.2 := mem_gridRefineSquare_iff_parent.mp hp
  set r : ℤ × ℤ := dyadicParent^[k - d.cc.M₀] p
  have hr : r ∈ gridRefineSquare d.cc.M₀ q.1 q.2 := by
    rw [mem_gridRefineSquare_iff_parent]
    dsimp [r]
    rw [← Function.iterate_add_apply, show d.cc.M₀ - q.1 + (k - d.cc.M₀) = k - q.1 by omega]
    exact hpar
  exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_biUnion.mpr ⟨q, hqΩ, hr⟩,
    mem_gridRefineSquare_iff_parent.mpr rfl⟩

/-- Every closed dyadic square is compact. -/
public lemma isCompact_dyadicSquare (n : ℕ) (p : ℤ × ℤ) : IsCompact (dyadicSquare n p) := by
  have hcl : IsClosed (dyadicSquare n p) := by
    have heq : dyadicSquare n p =
        (Complex.re ⁻¹' Icc ((p.1 : ℝ) * dyadicSide n) (((p.1 : ℝ) + 1) * dyadicSide n)) ∩
        (Complex.im ⁻¹' Icc ((p.2 : ℝ) * dyadicSide n) (((p.2 : ℝ) + 1) * dyadicSide n)) := by
      ext z; simp [dyadicSquare_def, and_assoc]
    rw [heq]
    exact (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  have hsub : dyadicSquare n p ⊆ closedBall (dyadicCenter n p) (2 * dyadicSide n) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (dist_le_of_mem_dyadicSquare hz (dyadicCenter_mem_square n p)).trans
      (by linarith [dyadicSide_pos n])
  exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub

/-- Single-step accuracy of `v - L.im` across a dual edge touching `omegaGrid d k` inside `U_j`. -/
private lemma step_error_on_Uj {δ : ℝ} (hδ0 : 0 < δ) {u₁ u₂ : Circle} {A₁ : Multiset ℂ}
    {A₂ : Finset ℂ} (d : CarlesonContour δ u₁ u₂ A₁ A₂)
    {k : ℕ} {U F : ℤ × ℤ → ℝ} {C_u C_2 C_lip : ℝ}
    (hdiv : ∀ q ∈ diskGrid k, discDiv (discFluxX (omegaGrid d k) U F)
      (discFluxY (omegaGrid d k) U F) q = 0)
    (hU_grad : ∀ p, ‖dyadicCenter k p‖ ≤ (3 + d.r₀) / 4 →
      |discDx (fun q ↦ U q - truncLogPotential δ u₁ A₁ (dyadicCenter k q)) p| ≤
        C_u * (dyadicSide k) ^ 2 ∧
      |discDy (fun q ↦ U q - truncLogPotential δ u₁ A₁ (dyadicCenter k q)) p| ≤
        C_u * (dyadicSide k) ^ 2)
    {j : Fin d.cc.N} {K_j : Set ℂ} (hKj_sub : K_j ⊆ gridThickening d.cc.M₀ (d.cc.fillCells j))
    (hfwd_re : ∀ p, dyadicCenter k p ∈ K_j →
      |discDx (fun q ↦ (d.L (dyadicCenter k q)).re) p -
        dyadicSide k * fderiv ℝ (fun w ↦ (d.L w).re) (dyadicCenter k p) 1| ≤
        C_2 * (dyadicSide k) ^ 2 ∧
      |discDy (fun q ↦ (d.L (dyadicCenter k q)).re) p -
        dyadicSide k * fderiv ℝ (fun w ↦ (d.L w).re) (dyadicCenter k p) Complex.I| ≤
        C_2 * (dyadicSide k) ^ 2)
    (hfwd_im : ∀ p, dyadicCenter k p ∈ K_j →
      |discDx (fun q ↦ (d.L (dyadicCenter k q)).im) p -
        dyadicSide k * fderiv ℝ (fun w ↦ (d.L w).im) (dyadicCenter k p) 1| ≤
        C_2 * (dyadicSide k) ^ 2 ∧
      |discDy (fun q ↦ (d.L (dyadicCenter k q)).im) p -
        dyadicSide k * fderiv ℝ (fun w ↦ (d.L w).im) (dyadicCenter k p) Complex.I| ≤
        C_2 * (dyadicSide k) ^ 2)
    (hstep_in_U : ∀ p, dyadicCenter k p ∈ K_j →
      dyadicCenter k (p.1 + 1, p.2) ∈ gridThickening d.cc.M₀ (d.cc.fillCells j) ∧
      dyadicCenter k (p.1, p.2 + 1) ∈ gridThickening d.cc.M₀ (d.cc.fillCells j))
    {p q : ℤ × ℤ} (hpK : dyadicCenter k p ∈ K_j) (hqK : dyadicCenter k q ∈ K_j)
    (hlip_pq :
      |fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k q) 1 -
        fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k p) 1| ≤ C_lip * dyadicSide k ∧
      |fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k q) Complex.I -
        fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k p) Complex.I| ≤ C_lip * dyadicSide k)
    (hstep : (q = (p.1 + 1, p.2) ∧ (q ∈ omegaGrid d k ∨ (q.1, q.2 + 1) ∈ omegaGrid d k)) ∨
      (q = (p.1, p.2 + 1) ∧ (q ∈ omegaGrid d k ∨ (q.1 + 1, q.2) ∈ omegaGrid d k))) :
    let v := discConj (discFluxX (omegaGrid d k) U F) (discFluxY (omegaGrid d k) U F)
    |(v q - (d.L (dyadicCenter k q)).im) - (v p - (d.L (dyadicCenter k p)).im)| ≤
      (C_u + 2 * C_2 + C_lip) * (dyadicSide k) ^ 2 := by
  intro v
  set η : ℝ := dyadicSide k
  have hη : 0 < η := dyadicSide_pos k
  have hu0_eq : ∀ z ∈ gridThickening d.cc.M₀ (d.cc.fillCells j),
      truncLogPotential δ u₁ A₁ z = (d.L z).re := fun z hz ↦ by
    rw [d.hL_re_eq j z hz]
    exact truncLogPotential_eq_log_norm_of_ge hδ0 u₁ A₁ (by linarith [(d.hB_in.2.2.2 j z hz).2])
  have hqU : dyadicCenter k q ∈ gridThickening d.cc.M₀ (d.cc.fillCells j) := hKj_sub hqK
  have hq_rad : ‖dyadicCenter k q‖ ≤ (3 + d.r₀) / 4 := by
    have h1 : ‖dyadicCenter k q‖ ≤ (d.r₀ + 1) / 2 :=
      mem_closedBall_zero_iff.mp (d.cc.hU_rad j hqU)
    linarith [d.hr₀_lt]
  have hq_disk : q ∈ diskGrid k := by
    rw [mem_diskGrid_iff, mem_ball_zero_iff]; linarith [d.hr₀_lt]
  have hL_diff_q : DifferentiableAt ℂ d.L (dyadicCenter k q) :=
    (d.hL_diff j).differentiableAt ((isOpen_gridThickening _ _).mem_nhds hqU)
  obtain ⟨hcr1, hcr2⟩ := holo_cauchy_riemann_fderiv hL_diff_q
  rcases hstep with ⟨rfl, hΩ⟩ | ⟨rfl, hΩ⟩
  · have hv : v (p.1 + 1, p.2) - v p = -discFluxY (omegaGrid d k) U F (p.1 + 1, p.2) := by
      simpa [add_sub_cancel_right] using discConj_dx hdiv hq_disk
    have hJy : discFluxY (omegaGrid d k) U F (p.1 + 1, p.2) = discDy U (p.1 + 1, p.2) := by
      simp only [discFluxY, discDy_def]; simp only [hΩ, ↓reduceIte, zero_add]
    have hUq := (hU_grad (p.1 + 1, p.2) hq_rad).2
    have hdy_u0 : discDy (fun r ↦ truncLogPotential δ u₁ A₁ (dyadicCenter k r)) (p.1 + 1, p.2) =
        discDy (fun r ↦ (d.L (dyadicCenter k r)).re) (p.1 + 1, p.2) := by
      simp only [discDy_def]; rw [hu0_eq _ hqU, hu0_eq _ (hstep_in_U _ hqK).2]
    have hre := (hfwd_re (p.1 + 1, p.2) hqK).2
    have him := (hfwd_im p hpK).1
    have hlipη : |η * (fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k (p.1 + 1, p.2)) 1 -
        fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k p) 1)| ≤ C_lip * η ^ 2 := by
      rw [abs_mul, abs_of_pos hη]
      calc η * |fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k (p.1 + 1, p.2)) 1 -
            fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k p) 1|
          ≤ η * (C_lip * η) := mul_le_mul_of_nonneg_left hlip_pq.1 hη.le
        _ = C_lip * η ^ 2 := by ring
    have hd1 : discDy U (p.1 + 1, p.2) =
        discDy (fun r ↦ U r - truncLogPotential δ u₁ A₁ (dyadicCenter k r)) (p.1 + 1, p.2) +
        discDy (fun r ↦ (d.L (dyadicCenter k r)).re) (p.1 + 1, p.2) := by
      rw [← hdy_u0]; simp only [discDy_def]; ring
    have hdx_im : discDx (fun r ↦ (d.L (dyadicCenter k r)).im) p =
        (d.L (dyadicCenter k (p.1 + 1, p.2))).im - (d.L (dyadicCenter k p)).im := rfl
    have hident : (v (p.1 + 1, p.2) - (d.L (dyadicCenter k (p.1 + 1, p.2))).im) -
        (v p - (d.L (dyadicCenter k p)).im) =
        -(discDy (fun r ↦ U r - truncLogPotential δ u₁ A₁ (dyadicCenter k r)) (p.1 + 1, p.2)) -
        (discDy (fun r ↦ (d.L (dyadicCenter k r)).re) (p.1 + 1, p.2) -
          η * fderiv ℝ (fun w ↦ (d.L w).re) (dyadicCenter k (p.1 + 1, p.2)) Complex.I) -
        (discDx (fun r ↦ (d.L (dyadicCenter k r)).im) p -
          η * fderiv ℝ (fun w ↦ (d.L w).im) (dyadicCenter k p) 1) +
        η * (fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k (p.1 + 1, p.2)) 1 -
          fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k p) 1) := by
      rw [hcr1]; linarith [hv, hJy, hd1, hdx_im]
    rw [hident]
    have h1 := abs_le.mp hUq
    have h2 := abs_le.mp hre
    have h3 := abs_le.mp him
    have h4 := abs_le.mp hlipη
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hv : v (p.1, p.2 + 1) - v p = discFluxX (omegaGrid d k) U F (p.1, p.2 + 1) := by
      simpa [add_sub_cancel_right] using discConj_dy _ _ (p.1, p.2 + 1)
    have hJx : discFluxX (omegaGrid d k) U F (p.1, p.2 + 1) = discDx U (p.1, p.2 + 1) := by
      simp only [discFluxX, discDx_def]; simp only [hΩ, ↓reduceIte, zero_add]
    have hUq := (hU_grad (p.1, p.2 + 1) hq_rad).1
    have hdx_u0 : discDx (fun r ↦ truncLogPotential δ u₁ A₁ (dyadicCenter k r)) (p.1, p.2 + 1) =
        discDx (fun r ↦ (d.L (dyadicCenter k r)).re) (p.1, p.2 + 1) := by
      simp only [discDx_def]; rw [hu0_eq _ hqU, hu0_eq _ (hstep_in_U _ hqK).1]
    have hre := (hfwd_re (p.1, p.2 + 1) hqK).1
    have him := (hfwd_im p hpK).2
    have hlipη : |η * (fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k (p.1, p.2 + 1)) Complex.I -
        fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k p) Complex.I)| ≤ C_lip * η ^ 2 := by
      rw [abs_mul, abs_of_pos hη]
      calc η * |fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k (p.1, p.2 + 1)) Complex.I -
            fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k p) Complex.I|
          ≤ η * (C_lip * η) := mul_le_mul_of_nonneg_left hlip_pq.2 hη.le
        _ = C_lip * η ^ 2 := by ring
    have hd1 : discDx U (p.1, p.2 + 1) =
        discDx (fun r ↦ U r - truncLogPotential δ u₁ A₁ (dyadicCenter k r)) (p.1, p.2 + 1) +
        discDx (fun r ↦ (d.L (dyadicCenter k r)).re) (p.1, p.2 + 1) := by
      rw [← hdx_u0]; simp only [discDx_def]; ring
    have hdy_im : discDy (fun r ↦ (d.L (dyadicCenter k r)).im) p =
        (d.L (dyadicCenter k (p.1, p.2 + 1))).im - (d.L (dyadicCenter k p)).im := rfl
    have hident : (v (p.1, p.2 + 1) - (d.L (dyadicCenter k (p.1, p.2 + 1))).im) -
        (v p - (d.L (dyadicCenter k p)).im) =
        discDx (fun r ↦ U r - truncLogPotential δ u₁ A₁ (dyadicCenter k r)) (p.1, p.2 + 1) +
        (discDx (fun r ↦ (d.L (dyadicCenter k r)).re) (p.1, p.2 + 1) -
          η * fderiv ℝ (fun w ↦ (d.L w).re) (dyadicCenter k (p.1, p.2 + 1)) 1) -
        (discDy (fun r ↦ (d.L (dyadicCenter k r)).im) p -
          η * fderiv ℝ (fun w ↦ (d.L w).im) (dyadicCenter k p) Complex.I) +
        η * (fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k (p.1, p.2 + 1)) Complex.I -
          fderiv ℝ (fun u ↦ (d.L u).im) (dyadicCenter k p) Complex.I) := by
      rw [hcr2]; linarith [hv, hJx, hd1, hdy_im]
    rw [hident]
    have h1 := abs_le.mp hUq
    have h2 := abs_le.mp hre
    have h3 := abs_le.mp him
    have h4 := abs_le.mp hlipη
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Compact neighborhood of `K_{T j}` inside `U_j` where `L` has bounded 2nd derivatives. -/
private lemma exists_component_smooth_bounds {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ}
    {A₂ : Finset ℂ} (d : CarlesonContour δ u₁ u₂ A₁ A₂) (j : Fin d.cc.N) :
    ∃ ρ > 0, ∃ C₂ C_lip : ℝ, 0 ≤ C₂ ∧ 0 ≤ C_lip ∧
      ∃ K_j : Set ℂ, K_j ⊆ gridThickening d.cc.M₀ (d.cc.fillCells j) ∧
        (∀ q ∈ d.cc.T j, ∀ z ∈ dyadicSquare q.1 q.2, ∀ w : ℂ, ‖w - z‖ ≤ ρ → w ∈ K_j) ∧
        (∀ z ∈ K_j, ∀ w : ℂ, ‖w - z‖ ≤ ρ → w ∈ gridThickening d.cc.M₀ (d.cc.fillCells j)) ∧
        (∀ k : ℕ, dyadicSide k ≤ ρ → ∀ p : ℤ × ℤ, dyadicCenter k p ∈ K_j →
          |discDx (fun q ↦ (d.L (dyadicCenter k q)).re) p -
            dyadicSide k * fderiv ℝ (fun w ↦ (d.L w).re) (dyadicCenter k p) 1| ≤
            C₂ * (dyadicSide k) ^ 2 ∧
          |discDy (fun q ↦ (d.L (dyadicCenter k q)).re) p -
            dyadicSide k * fderiv ℝ (fun w ↦ (d.L w).re) (dyadicCenter k p) Complex.I| ≤
            C₂ * (dyadicSide k) ^ 2 ∧
          |discDx (fun q ↦ (d.L (dyadicCenter k q)).im) p -
            dyadicSide k * fderiv ℝ (fun w ↦ (d.L w).im) (dyadicCenter k p) 1| ≤
            C₂ * (dyadicSide k) ^ 2 ∧
          |discDy (fun q ↦ (d.L (dyadicCenter k q)).im) p -
            dyadicSide k * fderiv ℝ (fun w ↦ (d.L w).im) (dyadicCenter k p) Complex.I| ≤
            C₂ * (dyadicSide k) ^ 2) ∧
        (∀ z w : ℂ, z ∈ K_j → w ∈ K_j → ‖z - w‖ ≤ ρ →
          |fderiv ℝ (fun u ↦ (d.L u).im) z 1 - fderiv ℝ (fun u ↦ (d.L u).im) w 1| ≤
            C_lip * ‖z - w‖ ∧
          |fderiv ℝ (fun u ↦ (d.L u).im) z Complex.I -
            fderiv ℝ (fun u ↦ (d.L u).im) w Complex.I| ≤ C_lip * ‖z - w‖) := by
  classical
  set U_j : Set ℂ := gridThickening d.cc.M₀ (d.cc.fillCells j)
  have hU_open : IsOpen U_j := isOpen_gridThickening _ _
  set K₀ : Set ℂ := ⋃ q ∈ d.cc.T j, dyadicSquare q.1 q.2
  have hK₀_comp : IsCompact K₀ :=
    (d.cc.T j).isCompact_biUnion fun q _ ↦ isCompact_dyadicSquare q.1 q.2
  have hK₀_sub : K₀ ⊆ U_j := d.cc.hK_Ω_sub_U j
  have hrad : ∀ z ∈ K₀, ∃ r > 0, closedBall z (4 * r) ⊆ U_j := fun z hz ↦ by
    obtain ⟨r', hr', hsub⟩ := Metric.isOpen_iff.mp hU_open z (hK₀_sub hz)
    refine ⟨r' / 8, by positivity, fun w hw ↦ hsub ?_⟩
    rw [mem_ball]; have := mem_closedBall.mp hw; linarith
  have hcov : K₀ ⊆ ⋃ z : K₀, ball z.1 (Classical.choose (hrad z.1 z.2)) := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (Classical.choose_spec (hrad z hz)).1⟩
  obtain ⟨S, hS⟩ := hK₀_comp.elim_finite_subcover
    (fun z : K₀ ↦ ball z.1 (Classical.choose (hrad z.1 z.2)))
    (fun _ ↦ isOpen_ball) hcov
  have hS_ne : S.Nonempty := by
    obtain ⟨q, hq⟩ := d.cc.hT_nonempty j
    have hz0 : dyadicCenter q.1 q.2 ∈ K₀ := Set.mem_biUnion hq (dyadicCenter_mem_square q.1 q.2)
    obtain ⟨u, huS, _⟩ := Set.mem_iUnion₂.mp (hS hz0)
    exact ⟨u, huS⟩
  let Rset : Finset ℝ := S.image fun z : K₀ ↦ Classical.choose (hrad z.1 z.2)
  have hRset_ne : Rset.Nonempty := hS_ne.image _
  let r₀ : ℝ := Rset.min' hRset_ne
  have hr₀ : 0 < r₀ := by
    obtain ⟨z, _, hz_eq⟩ := Finset.mem_image.mp (Finset.min'_mem Rset hRset_ne)
    dsimp [r₀]; rw [← hz_eq]; exact (Classical.choose_spec (hrad z.1 z.2)).1
  let K_j : Set ℂ := ⋃ z ∈ S, closedBall z.1 (2 * Classical.choose (hrad z.1 z.2))
  let K_j' : Set ℂ := ⋃ z ∈ S, closedBall z.1 (3 * Classical.choose (hrad z.1 z.2))
  have hKj_comp : IsCompact K_j := S.isCompact_biUnion fun z _ ↦ isCompact_closedBall _ _
  have hKj'_comp : IsCompact K_j' := S.isCompact_biUnion fun z _ ↦ isCompact_closedBall _ _
  have hKj_sub : K_j ⊆ U_j := by
    intro w hw; rcases Set.mem_iUnion₂.mp hw with ⟨z, _, hzw⟩
    exact (Classical.choose_spec (hrad z.1 z.2)).2 (closedBall_subset_closedBall
      (by linarith [(Classical.choose_spec (hrad z.1 z.2)).1]) hzw)
  have hKj'_sub : K_j' ⊆ U_j := by
    intro w hw; rcases Set.mem_iUnion₂.mp hw with ⟨z, _, hzw⟩
    exact (Classical.choose_spec (hrad z.1 z.2)).2 (closedBall_subset_closedBall
      (by linarith [(Classical.choose_spec (hrad z.1 z.2)).1]) hzw)
  have hK₀_to_Kj : ∀ z ∈ K₀, ∀ w : ℂ, ‖w - z‖ ≤ r₀ → w ∈ K_j := fun z hz w hw ↦ by
    obtain ⟨u, huS, hzu⟩ := Set.mem_iUnion₂.mp (hS hz)
    have hru : r₀ ≤ Classical.choose (hrad u.1 u.2) :=
      Finset.min'_le Rset _ (Finset.mem_image_of_mem _ huS)
    refine Set.mem_biUnion huS (mem_closedBall.mpr ?_)
    have h1 := mem_ball.mp hzu
    rw [dist_eq_norm] at h1 ⊢
    have htri : ‖w - u.1‖ ≤ ‖w - z‖ + ‖z - u.1‖ := by
      have := norm_add_le (w - z) (z - u.1); rwa [sub_add_sub_cancel] at this
    linarith
  have hKj_to_Kj' : ∀ z ∈ K_j, ∀ w : ℂ, ‖w - z‖ ≤ r₀ → w ∈ K_j' := fun z hz w hw ↦ by
    obtain ⟨u, huS, hzu⟩ := Set.mem_iUnion₂.mp hz
    have hru : r₀ ≤ Classical.choose (hrad u.1 u.2) :=
      Finset.min'_le Rset _ (Finset.mem_image_of_mem _ huS)
    refine Set.mem_biUnion huS (mem_closedBall.mpr ?_)
    have h1 := mem_closedBall.mp hzu
    rw [dist_eq_norm] at h1 ⊢
    have htri : ‖w - u.1‖ ≤ ‖w - z‖ + ‖z - u.1‖ := by
      have := norm_add_le (w - z) (z - u.1); rwa [sub_add_sub_cancel] at this
    linarith
  have hL_sm : ContDiffOn ℝ (⊤ : ℕ∞) d.L U_j :=
    ((d.hL_diff j).contDiffOn hU_open).restrict_scalars ℝ
  have hre_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ (d.L w).re) U_j :=
    Complex.reCLM.contDiff.comp_contDiffOn hL_sm
  have him_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ (d.L w).im) U_j :=
    Complex.imCLM.contDiff.comp_contDiffOn hL_sm
  obtain ⟨ρ₁, hρ₁, C₂₁, hC₂₁, hfwd1⟩ :=
    exists_fwd_diff_error_on_compact hU_open hKj_comp hKj_sub hre_sm
  obtain ⟨ρ₂, hρ₂, C₂₂, hC₂₂, hfwd2⟩ :=
    exists_fwd_diff_error_on_compact hU_open hKj_comp hKj_sub him_sm
  have hfd_im_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun u ↦ (d.L u).im)) U_j :=
    him_sm.fderiv_of_isOpen hU_open (by simp)
  have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (fun u ↦ (d.L u).im))) K_j' :=
    (hfd_im_sm.fderiv_of_isOpen hU_open
      (by simp : (0 : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).continuousOn.mono hKj'_sub
  obtain ⟨M₂', hM₂'⟩ := hKj'_comp.exists_bound_of_continuousOn hfd2_cont
  let C_lip : ℝ := max 0 M₂'
  let ρ : ℝ := min r₀ (min ρ₁ ρ₂)
  have hρ : 0 < ρ := lt_min hr₀ (lt_min hρ₁ hρ₂)
  let C₂ : ℝ := max C₂₁ C₂₂
  refine ⟨ρ, hρ, C₂, C_lip, hC₂₁.trans (le_max_left _ _), le_max_left _ _,
    K_j, hKj_sub, ?_, ?_, ?_, ?_⟩
  · intro q hq z hz w hw
    exact hK₀_to_Kj z (Set.mem_biUnion hq hz) w (hw.trans (min_le_left _ _))
  · intro z hz w hw
    exact hKj'_sub (hKj_to_Kj' z hz w (hw.trans (min_le_left _ _)))
  · intro k hk p hp
    have h1 := hfwd1 k (hk.trans ((min_le_right _ _).trans (min_le_left _ _))) p hp
    have h2 := hfwd2 k (hk.trans ((min_le_right _ _).trans (min_le_right _ _))) p hp
    have hsq : 0 ≤ (dyadicSide k) ^ 2 := sq_nonneg _
    exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq),
      h1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq),
      h2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq),
      h2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq)⟩
  · intro z w hz _ hzw
    have hball_sub : closedBall z r₀ ⊆ K_j' := fun u hu ↦
      hKj_to_Kj' z hz u (by simpa [mem_closedBall, dist_eq_norm] using hu)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (C := C_lip)
      (fun u hu ↦ (hfd_im_sm.differentiableOn (by simp)).differentiableAt
        (hU_open.mem_nhds (hKj'_sub (hball_sub hu))))
      (fun u hu ↦ (hM₂' u (hball_sub hu)).trans (le_max_right _ _))
      (convex_closedBall z r₀)
      (mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev]; exact hzw.trans (min_le_left _ _)))
      (mem_closedBall_self hr₀.le)
    have hdir : ∀ v : ℂ, ‖v‖ = 1 →
        |fderiv ℝ (fun u ↦ (d.L u).im) z v - fderiv ℝ (fun u ↦ (d.L u).im) w v| ≤
          C_lip * ‖z - w‖ := fun v hv ↦ by
      have h1 : |fderiv ℝ (fun u ↦ (d.L u).im) z v - fderiv ℝ (fun u ↦ (d.L u).im) w v| =
          ‖(fderiv ℝ (fun u ↦ (d.L u).im) z - fderiv ℝ (fun u ↦ (d.L u).im) w) v‖ := by
        simp [Real.norm_eq_abs]
      rw [h1]
      calc ‖(fderiv ℝ (fun u ↦ (d.L u).im) z - fderiv ℝ (fun u ↦ (d.L u).im) w) v‖
          ≤ ‖fderiv ℝ (fun u ↦ (d.L u).im) z - fderiv ℝ (fun u ↦ (d.L u).im) w‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fun u ↦ (d.L u).im) z - fderiv ℝ (fun u ↦ (d.L u).im) w‖ := by
            rw [hv, mul_one]
        _ ≤ C_lip * ‖z - w‖ := hmvt
    exact ⟨hdir 1 (by simp), hdir Complex.I Complex.norm_I⟩

/-- Oscillation of a grid function `g` across a single square `q' ∈ d.cc.T j`. -/
private lemma osc_on_square_T {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hkM : d.cc.M₀ ≤ k)
    {j : Fin d.cc.N} {K_j : Set ℂ} {g : ℤ × ℤ → ℝ} {C_step : ℝ} (hC_step : 0 ≤ C_step)
    (hcell_K : ∀ q' ∈ d.cc.T j, ∀ r ∈ gridRefineSquare k q'.1 q'.2, dyadicCenter k r ∈ K_j)
    (hstep_bound : ∀ r s : ℤ × ℤ, dyadicCenter k r ∈ K_j → dyadicCenter k s ∈ K_j →
      ((s = (r.1 + 1, r.2) ∧ (s ∈ omegaGrid d k ∨ (s.1, s.2 + 1) ∈ omegaGrid d k)) ∨
        (s = (r.1, r.2 + 1) ∧ (s ∈ omegaGrid d k ∨ (s.1 + 1, s.2) ∈ omegaGrid d k))) →
      |g s - g r| ≤ C_step * (dyadicSide k) ^ 2)
    {q' : ℕ × ℤ × ℤ} (hq' : q' ∈ d.cc.T j) {r s : ℤ × ℤ}
    (hr : r ∈ gridRefineSquare k q'.1 q'.2) (hs : s ∈ gridRefineSquare k q'.1 q'.2) :
    |g s - g r| ≤ 2 * C_step * dyadicSide k := by
  set η : ℝ := dyadicSide k
  have hη : 0 < η := dyadicSide_pos k
  have hq'k : q'.1 ≤ k := by have := d.cc.hM q' (d.cc.hS_Ω_sub (d.cc.hT_sub j hq')); omega
  rcases mem_gridRefineSquare_iff.mp hr with ⟨hrx1, hrx2, hry1, hry2⟩
  rcases mem_gridRefineSquare_iff.mp hs with ⟨hsx1, hsx2, hsy1, hsy2⟩
  set L : ℤ := (2 : ℤ) ^ (k - q'.1)
  have hL_def : (2 : ℤ) ^ (k - q'.1) = L := rfl
  have hLx : (q'.2.1 + 1) * L = q'.2.1 * L + L := by ring
  have hLy : (q'.2.2 + 1) * L = q'.2.2 * L + L := by ring
  have hLη : (L : ℝ) * η ≤ 1 := by
    have h1 := dyadicSide_eq_pow_mul hq'k
    have h2 : dyadicSide q'.1 ≤ 1 := by
      have := dyadicSide_anti (Nat.zero_le q'.1); simpa [dyadicSide_def] using this
    dsimp [L, η]; push_cast; linarith
  have hdx_le : (|s.1 - r.1| : ℝ) * η ≤ 1 := by
    have h1 : (|s.1 - r.1| : ℤ) ≤ L := by rw [abs_le]; constructor <;> omega
    have h1r : (|s.1 - r.1| : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
    exact (mul_le_mul_of_nonneg_right h1r hη.le).trans hLη
  have hdy_le : (|s.2 - r.2| : ℝ) * η ≤ 1 := by
    have h1 : (|s.2 - r.2| : ℤ) ≤ L := by rw [abs_le]; constructor <;> omega
    have h1r : (|s.2 - r.2| : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
    exact (mul_le_mul_of_nonneg_right h1r hη.le).trans hLη
  have hleg1 : |g (s.1, r.2) - g (r.1, r.2)| ≤ C_step * η := by
    rw [← sumInt_telescope (fun x ↦ g (x, r.2)) r.1 s.1]
    refine (abs_sumInt_le (B := C_step * η ^ 2) fun x hx1 hx2 ↦ ?_).trans ?_
    · have hxa : (x, r.2) ∈ gridRefineSquare k q'.1 q'.2 := by
        rw [mem_gridRefineSquare_iff, hL_def]; exact ⟨by omega, by omega, hry1, hry2⟩
      have hxb : (x + 1, r.2) ∈ gridRefineSquare k q'.1 q'.2 := by
        rw [mem_gridRefineSquare_iff, hL_def]; exact ⟨by omega, by omega, hry1, hry2⟩
      exact hstep_bound _ _ (hcell_K q' hq' _ hxa) (hcell_K q' hq' _ hxb)
        (Or.inl ⟨rfl, Or.inl (gridRefineSquare_T_subset_omegaGrid d hkM hq' hxb)⟩)
    · calc (|s.1 - r.1| : ℝ) * (C_step * η ^ 2)
          = ((|s.1 - r.1| : ℝ) * η) * (C_step * η) := by ring
        _ ≤ 1 * (C_step * η) :=
            mul_le_mul_of_nonneg_right hdx_le (mul_nonneg hC_step hη.le)
        _ = C_step * η := one_mul _
  have hleg2 : |g (s.1, s.2) - g (s.1, r.2)| ≤ C_step * η := by
    rw [← sumInt_telescope (fun y ↦ g (s.1, y)) r.2 s.2]
    refine (abs_sumInt_le (B := C_step * η ^ 2) fun y hy1 hy2 ↦ ?_).trans ?_
    · have hya : (s.1, y) ∈ gridRefineSquare k q'.1 q'.2 := by
        rw [mem_gridRefineSquare_iff, hL_def]; exact ⟨hsx1, hsx2, by omega, by omega⟩
      have hyb : (s.1, y + 1) ∈ gridRefineSquare k q'.1 q'.2 := by
        rw [mem_gridRefineSquare_iff, hL_def]; exact ⟨hsx1, hsx2, by omega, by omega⟩
      exact hstep_bound _ _ (hcell_K q' hq' _ hya) (hcell_K q' hq' _ hyb)
        (Or.inr ⟨rfl, Or.inl (gridRefineSquare_T_subset_omegaGrid d hkM hq' hyb)⟩)
    · calc (|s.2 - r.2| : ℝ) * (C_step * η ^ 2)
          = ((|s.2 - r.2| : ℝ) * η) * (C_step * η) := by ring
        _ ≤ 1 * (C_step * η) :=
            mul_le_mul_of_nonneg_right hdy_le (mul_nonneg hC_step hη.le)
        _ = C_step * η := one_mul _
  have htri : |g s - g r| ≤ |g (s.1, s.2) - g (s.1, r.2)| + |g (s.1, r.2) - g (r.1, r.2)| := by
    have := abs_add_le (g (s.1, s.2) - g (s.1, r.2)) (g (s.1, r.2) - g (r.1, r.2))
    simpa [sub_add_sub_cancel] using this
  linarith

/-- 8-adjacent step bound between cells of touching squares `q₁, q₂ ∈ d.cc.T j`. -/
private lemma adj8_step_on_T {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hkM : d.cc.M₀ ≤ k)
    {j : Fin d.cc.N} {K_j : Set ℂ} {ρ C_step : ℝ} (hC_step : 0 ≤ C_step)
    (hη_ρ : 2 * dyadicSide k ≤ ρ)
    (hK_thick : ∀ q ∈ d.cc.T j, ∀ z ∈ dyadicSquare q.1 q.2, ∀ w : ℂ, ‖w - z‖ ≤ ρ → w ∈ K_j)
    (hcell_sq : ∀ q' ∈ d.cc.T j, ∀ r ∈ gridRefineSquare k q'.1 q'.2,
      dyadicCenter k r ∈ dyadicSquare q'.1 q'.2)
    (hcell_K : ∀ q' ∈ d.cc.T j, ∀ r ∈ gridRefineSquare k q'.1 q'.2, dyadicCenter k r ∈ K_j)
    {g : ℤ × ℤ → ℝ}
    (hstep_bound : ∀ r s : ℤ × ℤ, dyadicCenter k r ∈ K_j → dyadicCenter k s ∈ K_j →
      ((s = (r.1 + 1, r.2) ∧ (s ∈ omegaGrid d k ∨ (s.1, s.2 + 1) ∈ omegaGrid d k)) ∨
        (s = (r.1, r.2 + 1) ∧ (s ∈ omegaGrid d k ∨ (s.1 + 1, s.2) ∈ omegaGrid d k))) →
      |g s - g r| ≤ C_step * (dyadicSide k) ^ 2)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁ : q₁ ∈ d.cc.T j) (hq₂ : q₂ ∈ d.cc.T j)
    {a₁ a₂ : ℤ × ℤ} (ha₁ : a₁ ∈ gridRefineSquare k q₁.1 q₁.2)
    (ha₂ : a₂ ∈ gridRefineSquare k q₂.1 q₂.2)
    (hdx : |a₁.1 - a₂.1| ≤ 1) (hdy : |a₁.2 - a₂.2| ≤ 1) :
    |g a₁ - g a₂| ≤ 2 * C_step * (dyadicSide k) ^ 2 := by
  set η : ℝ := dyadicSide k
  have hη : 0 < η := dyadicSide_pos k
  have h1Ω : a₁ ∈ omegaGrid d k := gridRefineSquare_T_subset_omegaGrid d hkM hq₁ ha₁
  have h2Ω : a₂ ∈ omegaGrid d k := gridRefineSquare_T_subset_omegaGrid d hkM hq₂ ha₂
  have h1K : dyadicCenter k a₁ ∈ K_j := hcell_K q₁ hq₁ a₁ ha₁
  have h2K : dyadicCenter k a₂ ∈ K_j := hcell_K q₂ hq₂ a₂ ha₂
  have h1sq : dyadicCenter k a₁ ∈ dyadicSquare q₁.1 q₁.2 := hcell_sq q₁ hq₁ a₁ ha₁
  have hmid_x : ∀ (t : ℤ), |t - a₁.1| ≤ 1 → dyadicCenter k (t, a₁.2) ∈ K_j := fun t ht ↦ by
    refine hK_thick q₁ hq₁ _ h1sq _ ?_
    have hsub : dyadicCenter k (t, a₁.2) - dyadicCenter k a₁ =
        ((((t - a₁.1 : ℤ) : ℝ) * η : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [wCenter_def, η]; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hη]
    have ht' : |((t - a₁.1 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ht
    nlinarith
  have hmid_down : dyadicCenter k (a₁.1, a₁.2 - 1) ∈ K_j := by
    refine hK_thick q₁ hq₁ _ h1sq _ ?_
    have hsub : dyadicCenter k (a₁.1, a₁.2 - 1) - dyadicCenter k a₁ = -(η : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [wCenter_def, η]; ring
    rw [hsub, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg hη.le]
    linarith
  have hdx' : a₂.1 = a₁.1 ∨ a₂.1 = a₁.1 + 1 ∨ a₂.1 = a₁.1 - 1 := by rw [abs_le] at hdx; omega
  have hdy' : a₂.2 = a₁.2 ∨ a₂.2 = a₁.2 + 1 ∨ a₂.2 = a₁.2 - 1 := by rw [abs_le] at hdy; omega
  have hCη2 : 0 ≤ C_step * η ^ 2 := mul_nonneg hC_step (sq_nonneg η)
  rcases hdx' with hx | hx | hx <;> rcases hdy' with hy | hy | hy
  · have : a₂ = a₁ := Prod.ext hx hy; rw [this, sub_self, abs_zero]; linarith
  · have heq : a₂ = (a₁.1, a₁.2 + 1) := Prod.ext hx hy
    rw [abs_sub_comm]
    have := hstep_bound a₁ a₂ h1K h2K (Or.inr ⟨heq, Or.inl h2Ω⟩); linarith
  · have heq : a₁ = (a₂.1, a₂.2 + 1) := Prod.ext hx.symm (by omega)
    have := hstep_bound a₂ a₁ h2K h1K (Or.inr ⟨heq, Or.inl h1Ω⟩); linarith
  · have heq : a₂ = (a₁.1 + 1, a₁.2) := Prod.ext hx hy
    rw [abs_sub_comm]
    have := hstep_bound a₁ a₂ h1K h2K (Or.inl ⟨heq, Or.inl h2Ω⟩); linarith
  · -- NE: `a₁ → (a₁.1 + 1, a₁.2) → a₂`
    set m : ℤ × ℤ := (a₁.1 + 1, a₁.2)
    have hmK : dyadicCenter k m ∈ K_j := hmid_x (a₁.1 + 1) (by simp)
    have hm2 : (m.1, m.2 + 1) = a₂ := Prod.ext hx.symm hy.symm
    have h1 := hstep_bound a₁ m h1K hmK (Or.inl ⟨rfl, Or.inr (hm2.symm ▸ h2Ω)⟩)
    have h2 := hstep_bound m a₂ hmK h2K (Or.inr ⟨hm2.symm, Or.inl h2Ω⟩)
    rw [abs_sub_comm]
    have htri : |g a₂ - g a₁| ≤ |g a₂ - g m| + |g m - g a₁| := by
      have := abs_add_le (g a₂ - g m) (g m - g a₁); simpa [sub_add_sub_cancel] using this
    linarith
  · -- SE: `a₂ ← (a₁.1, a₁.2 - 1) → a₁`
    set m : ℤ × ℤ := (a₁.1, a₁.2 - 1)
    have h2m : a₂ = (m.1 + 1, m.2) := Prod.ext hx hy
    have h1m : a₁ = (m.1, m.2 + 1) := Prod.ext rfl (by dsimp [m]; omega)
    have h1 := hstep_bound m a₂ hmid_down h2K (Or.inl ⟨h2m, Or.inl h2Ω⟩)
    have h2 := hstep_bound m a₁ hmid_down h1K (Or.inr ⟨h1m, Or.inl h1Ω⟩)
    have htri : |g a₁ - g a₂| ≤ |g a₁ - g m| + |g a₂ - g m| := by
      have := abs_sub_le (g a₁) (g m) (g a₂); rwa [abs_sub_comm (g m) (g a₂)] at this
    linarith
  · have heq : a₁ = (a₂.1 + 1, a₂.2) := Prod.ext (by omega) hy.symm
    have := hstep_bound a₂ a₁ h2K h1K (Or.inl ⟨heq, Or.inl h1Ω⟩); linarith
  · -- NW: `a₁ ← (a₁.1 - 1, a₁.2) → a₂`
    set m : ℤ × ℤ := (a₁.1 - 1, a₁.2)
    have hmK : dyadicCenter k m ∈ K_j := hmid_x (a₁.1 - 1) (by simp)
    have h1m : a₁ = (m.1 + 1, m.2) := Prod.ext (by dsimp [m]; omega) rfl
    have h2m : a₂ = (m.1, m.2 + 1) := Prod.ext hx hy
    have h1 := hstep_bound m a₁ hmK h1K (Or.inl ⟨h1m, Or.inl h1Ω⟩)
    have h2 := hstep_bound m a₂ hmK h2K (Or.inr ⟨h2m, Or.inl h2Ω⟩)
    have htri : |g a₁ - g a₂| ≤ |g a₁ - g m| + |g a₂ - g m| := by
      have := abs_sub_le (g a₁) (g m) (g a₂); rwa [abs_sub_comm (g m) (g a₂)] at this
    linarith
  · -- SW: `a₂ → (a₁.1, a₁.2 - 1) → a₁`
    set m : ℤ × ℤ := (a₁.1, a₁.2 - 1)
    have hm2 : m = (a₂.1 + 1, a₂.2) := Prod.ext (by dsimp [m]; omega) hy.symm
    have hm1 : a₁ = (m.1, m.2 + 1) := Prod.ext rfl (by dsimp [m]; omega)
    have h1 := hstep_bound a₂ m h2K hmid_down (Or.inl ⟨hm2, Or.inr (hm1 ▸ h1Ω)⟩)
    have h2 := hstep_bound m a₁ hmid_down h1K (Or.inr ⟨hm1, Or.inl h1Ω⟩)
    have htri : |g a₁ - g a₂| ≤ |g a₁ - g m| + |g m - g a₂| := by
      have := abs_add_le (g a₁ - g m) (g m - g a₂); simpa [sub_add_sub_cancel] using this
    linarith

/-- Component-constant oscillation bound: on each `T j`, `v - L.im` is constant up to `C_T * η`. -/
public lemma exists_component_constants {δ : ℝ} (hδ0 : 0 < δ) {u₁ u₂ : Circle} {A₁ : Multiset ℂ}
    {A₂ : Finset ℂ} (d : CarlesonContour δ u₁ u₂ A₁ A₂) {C_u : ℝ} (hC_u : 0 ≤ C_u) :
    ∃ K_T : ℕ, d.cc.M₀ + 8 ≤ K_T ∧ ∃ C_T : ℝ, 0 ≤ C_T ∧
      ∀ k ≥ K_T, ∀ U F : ℤ × ℤ → ℝ,
        (∀ q ∈ diskGrid k, discDiv (discFluxX (omegaGrid d k) U F)
          (discFluxY (omegaGrid d k) U F) q = 0) →
        (∀ p, ‖dyadicCenter k p‖ ≤ (3 + d.r₀) / 4 →
          |discDx (fun q ↦ U q - truncLogPotential δ u₁ A₁ (dyadicCenter k q)) p| ≤
            C_u * (dyadicSide k) ^ 2 ∧
          |discDy (fun q ↦ U q - truncLogPotential δ u₁ A₁ (dyadicCenter k q)) p| ≤
            C_u * (dyadicSide k) ^ 2) →
        ∃ c : Fin d.cc.N → ℝ, ∀ j : Fin d.cc.N, ∀ q ∈ d.cc.T j,
          ∀ p ∈ gridRefineSquare k q.1 q.2,
            |discConj (discFluxX (omegaGrid d k) U F) (discFluxY (omegaGrid d k) U F) p -
              (d.L (dyadicCenter k p)).im - c j| ≤ C_T * dyadicSide k := by
  classical
  let ρ_fn : Fin d.cc.N → ℝ := fun j ↦ Classical.choose (exists_component_smooth_bounds d j)
  have hρ_spec := fun j ↦ Classical.choose_spec (exists_component_smooth_bounds d j)
  let C₂_fn : Fin d.cc.N → ℝ := fun j ↦ Classical.choose (hρ_spec j).2
  have hC₂_spec := fun j ↦ Classical.choose_spec (hρ_spec j).2
  let Clip_fn : Fin d.cc.N → ℝ := fun j ↦ Classical.choose (hC₂_spec j)
  have hClip_spec := fun j ↦ Classical.choose_spec (hC₂_spec j)
  let K_fn : Fin d.cc.N → Set ℂ := fun j ↦ Classical.choose (hClip_spec j).2.2
  have hK_spec := fun j ↦ Classical.choose_spec (hClip_spec j).2.2
  let q_anch : Fin d.cc.N → ℕ × ℤ × ℤ := fun j ↦ Classical.choose (d.cc.hT_nonempty j)
  have hq_anch : ∀ j, q_anch j ∈ d.cc.T j := fun j ↦ Classical.choose_spec (d.cc.hT_nonempty j)
  let stepCount : Fin d.cc.N → ℕ × ℤ × ℤ → ℕ := fun j q ↦
    if hq : q ∈ d.cc.T j then
      Classical.choose (reflTransGen_dist_bound (d.cc.hT_conn j (q_anch j) (hq_anch j) q hq))
    else 0
  obtain ⟨N_max, hN_max⟩ : ∃ N : ℕ, ∀ j : Fin d.cc.N, ∀ q ∈ d.cc.T j, stepCount j q ≤ N :=
    ⟨Finset.univ.sup fun j : Fin d.cc.N ↦ (d.cc.T j).sup (stepCount j), fun j q hq ↦
      (Finset.le_sup hq).trans
        (Finset.le_sup (f := fun i : Fin d.cc.N ↦ (d.cc.T i).sup (stepCount i))
          (Finset.mem_univ j))⟩
  let k_need : Fin d.cc.N → ℕ := fun j ↦
    Classical.choose (exists_pow_lt_of_lt_one (show 0 < ρ_fn j / 4 by linarith [(hρ_spec j).1])
      (by norm_num : (2 : ℝ)⁻¹ < 1))
  let K_T : ℕ := max (d.cc.M₀ + 8) (Finset.univ.sup k_need)
  let C_step_fn : Fin d.cc.N → ℝ := fun j ↦ C_u + 2 * C₂_fn j + Clip_fn j
  have hC_step_nn : ∀ j, 0 ≤ C_step_fn j := fun j ↦ by
    dsimp [C_step_fn]; linarith [(hClip_spec j).1, (hClip_spec j).2.1]
  obtain ⟨C_step_max, hC_step_max_nn, hC_step_le⟩ :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ j : Fin d.cc.N, C_step_fn j ≤ M :=
    ⟨∑ j : Fin d.cc.N, C_step_fn j, Finset.sum_nonneg fun i _ ↦ hC_step_nn i,
      fun j ↦ Finset.single_le_sum (fun i _ ↦ hC_step_nn i) (Finset.mem_univ j)⟩
  obtain ⟨C_T, hC_T_eq⟩ : ∃ x : ℝ, x = (2 + 6 * (N_max : ℝ)) * C_step_max := ⟨_, rfl⟩
  refine ⟨K_T, le_max_left _ _, C_T, by rw [hC_T_eq]; positivity, fun k hk U F hdiv hU_grad ↦ ?_⟩
  set v := discConj (discFluxX (omegaGrid d k) U F) (discFluxY (omegaGrid d k) U F)
  set η : ℝ := dyadicSide k
  have hη : 0 < η := dyadicSide_pos k
  have hη_le1 : η ≤ 1 := by
    dsimp [η]; have := dyadicSide_anti (Nat.zero_le k); simpa [dyadicSide_def] using this
  have hkM : d.cc.M₀ ≤ k := by have := le_max_left (d.cc.M₀ + 8) (Finset.univ.sup k_need); omega
  let a_cell : ℕ × ℤ × ℤ → ℤ × ℤ :=
    fun q ↦ (q.2.1 * (2 : ℤ) ^ (k - q.1), q.2.2 * (2 : ℤ) ^ (k - q.1))
  have ha_cell_mem : ∀ q : ℕ × ℤ × ℤ, a_cell q ∈ gridRefineSquare k q.1 q.2 := fun q ↦ by
    rw [mem_gridRefineSquare_iff]
    have hpow : (0 : ℤ) < (2 : ℤ) ^ (k - q.1) := by positivity
    dsimp [a_cell]; exact ⟨le_rfl, by nlinarith, le_rfl, by nlinarith⟩
  let g : ℤ × ℤ → ℝ := fun p ↦ v p - (d.L (dyadicCenter k p)).im
  refine ⟨fun j ↦ g (a_cell (q_anch j)), fun j q hq p hp ↦ ?_⟩
  have hη_ρ : 2 * η ≤ ρ_fn j := by
    have hk_j : k_need j ≤ k :=
      (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right _ _).trans hk)
    have hspec := Classical.choose_spec (exists_pow_lt_of_lt_one
      (show 0 < ρ_fn j / 4 by linarith [(hρ_spec j).1]) (by norm_num : (2 : ℝ)⁻¹ < 1))
    have hle : η < ρ_fn j / 4 := by
      dsimp [η]
      refine (dyadicSide_anti hk_j).trans_lt ?_
      simpa [dyadicSide_def, k_need] using hspec
    linarith
  have hK_sub := (hK_spec j).1
  have hK_thick := (hK_spec j).2.1
  have hK_to_U := (hK_spec j).2.2.1
  have hfwd := (hK_spec j).2.2.2.1 k (by linarith)
  have hlip := (hK_spec j).2.2.2.2
  have hdist_x : ∀ r : ℤ × ℤ, ‖dyadicCenter k (r.1 + 1, r.2) - dyadicCenter k r‖ = η := fun r ↦ by
    have : dyadicCenter k (r.1 + 1, r.2) - dyadicCenter k r = (η : ℂ) := by
      apply Complex.ext <;> simp [wCenter_def, η]; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg hη.le]
  have hdist_y : ∀ r : ℤ × ℤ, ‖dyadicCenter k (r.1, r.2 + 1) - dyadicCenter k r‖ = η := fun r ↦ by
    have : dyadicCenter k (r.1, r.2 + 1) - dyadicCenter k r = (η : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [wCenter_def, η]; ring
    rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hη.le]
  have hstep_U : ∀ r, dyadicCenter k r ∈ K_fn j →
      dyadicCenter k (r.1 + 1, r.2) ∈ gridThickening d.cc.M₀ (d.cc.fillCells j) ∧
      dyadicCenter k (r.1, r.2 + 1) ∈ gridThickening d.cc.M₀ (d.cc.fillCells j) := fun r hr ↦
    ⟨hK_to_U _ hr _ (by rw [hdist_x]; linarith), hK_to_U _ hr _ (by rw [hdist_y]; linarith)⟩
  have hstep_bound : ∀ r s : ℤ × ℤ, dyadicCenter k r ∈ K_fn j → dyadicCenter k s ∈ K_fn j →
      ((s = (r.1 + 1, r.2) ∧ (s ∈ omegaGrid d k ∨ (s.1, s.2 + 1) ∈ omegaGrid d k)) ∨
        (s = (r.1, r.2 + 1) ∧ (s ∈ omegaGrid d k ∨ (s.1 + 1, s.2) ∈ omegaGrid d k))) →
      |g s - g r| ≤ C_step_fn j * η ^ 2 := fun r s hr hs hst ↦ by
    have hdist_eq : ‖dyadicCenter k s - dyadicCenter k r‖ = η := by
      rcases hst with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hdist_x r
      · exact hdist_y r
    have hlip_rs := hlip _ _ hs hr (by rw [hdist_eq]; linarith)
    rw [hdist_eq] at hlip_rs
    exact step_error_on_Uj hδ0 d hdiv hU_grad hK_sub
      (fun u hu ↦ ⟨(hfwd u hu).1, (hfwd u hu).2.1⟩)
      (fun u hu ↦ ⟨(hfwd u hu).2.2.1, (hfwd u hu).2.2.2⟩)
      hstep_U hr hs hlip_rs hst
  have hcell_sq : ∀ q' ∈ d.cc.T j, ∀ r ∈ gridRefineSquare k q'.1 q'.2,
      dyadicCenter k r ∈ dyadicSquare q'.1 q'.2 := fun q' hq' r hr ↦ by
    have hq'k : q'.1 ≤ k := by have := d.cc.hM q' (d.cc.hS_Ω_sub (d.cc.hT_sub j hq')); omega
    rw [← biUnion_gridRefineSquare_eq hq'k q'.2]
    exact Set.mem_biUnion hr (dyadicCenter_mem_square k r)
  have hcell_K : ∀ q' ∈ d.cc.T j, ∀ r ∈ gridRefineSquare k q'.1 q'.2,
      dyadicCenter k r ∈ K_fn j := fun q' hq' r hr ↦
    hK_thick q' hq' _ (hcell_sq q' hq' r hr) _
      (by rw [sub_self, norm_zero]; linarith [(hρ_spec j).1])
  have hosc_sq : ∀ q' ∈ d.cc.T j, ∀ r s : ℤ × ℤ,
      r ∈ gridRefineSquare k q'.1 q'.2 → s ∈ gridRefineSquare k q'.1 q'.2 →
      |g s - g r| ≤ 2 * C_step_fn j * η := fun q' hq' _ _ hr hs ↦
    osc_on_square_T d hkM (hC_step_nn j) hcell_K hstep_bound hq' hr hs
  have htouch_step : ∀ q₁ ∈ d.cc.T j, ∀ q₂ ∈ d.cc.T j, sqTouch q₁ q₂ →
      |g (a_cell q₁) - g (a_cell q₂)| ≤ 6 * C_step_fn j * η := fun q₁ hq₁ q₂ hq₂ ht ↦ by
    have hq₁k : q₁.1 ≤ k := by have := d.cc.hM q₁ (d.cc.hS_Ω_sub (d.cc.hT_sub j hq₁)); omega
    have hq₂k : q₂.1 ≤ k := by have := d.cc.hM q₂ (d.cc.hS_Ω_sub (d.cc.hT_sub j hq₂)); omega
    obtain ⟨a₁, ha₁, a₂, ha₂, hdx, hdy⟩ := exists_adj8_of_sqTouch hq₁k hq₂k ht
    have h1 := hosc_sq q₁ hq₁ a₁ (a_cell q₁) ha₁ (ha_cell_mem q₁)
    have h2 := adj8_step_on_T d hkM (hC_step_nn j) hη_ρ hK_thick hcell_sq hcell_K hstep_bound
      hq₁ hq₂ ha₁ ha₂ hdx hdy
    have h3 := hosc_sq q₂ hq₂ (a_cell q₂) a₂ (ha_cell_mem q₂) ha₂
    have hηsq : η ^ 2 ≤ η := by nlinarith [hη, hη_le1]
    have h2' : |g a₁ - g a₂| ≤ 2 * C_step_fn j * η :=
      h2.trans (by nlinarith [hC_step_nn j, hηsq])
    have htri : |g (a_cell q₁) - g (a_cell q₂)| ≤
        |g (a_cell q₁) - g a₁| + |g a₁ - g a₂| + |g a₂ - g (a_cell q₂)| := by
      have t1 := abs_add_le (g (a_cell q₁) - g a₁) (g a₁ - g a₂)
      have t2 := abs_add_le (g (a_cell q₁) - g a₂) (g a₂ - g (a_cell q₂))
      rw [sub_add_sub_cancel] at t1 t2; linarith
    linarith
  have hchain_spec := Classical.choose_spec
    (reflTransGen_dist_bound (d.cc.hT_conn j (q_anch j) (hq_anch j) q hq))
  have hchain := hchain_spec (fun q' ↦ g (a_cell q')) (6 * C_step_fn j * η)
    (by have := hC_step_nn j; positivity) htouch_step
  have hcnt_le : (stepCount j q : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hN_max j q hq
  have hsc_eq : stepCount j q =
      Classical.choose (reflTransGen_dist_bound (d.cc.hT_conn j (q_anch j) (hq_anch j) q hq)) := by
    simp [stepCount, hq]
  rw [← hsc_eq] at hchain
  have hp_osc := hosc_sq q hq (a_cell q) p (ha_cell_mem q) hp
  have htri : |g p - g (a_cell (q_anch j))| ≤
      |g p - g (a_cell q)| + |g (a_cell (q_anch j)) - g (a_cell q)| := by
    rw [abs_sub_comm (g (a_cell (q_anch j))) (g (a_cell q))]
    have := abs_add_le (g p - g (a_cell q)) (g (a_cell q) - g (a_cell (q_anch j)))
    simpa [sub_add_sub_cancel] using this
  have hC_le : C_step_fn j ≤ C_step_max := hC_step_le j
  have h6le : 6 * C_step_fn j * η ≤ 6 * C_step_max * η :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC_le (by norm_num : (0 : ℝ) ≤ 6)) hη.le
  have hmul1 :
      (stepCount j q : ℝ) * (6 * C_step_fn j * η) ≤ (N_max : ℝ) * (6 * C_step_max * η) :=
    (mul_le_mul_of_nonneg_right hcnt_le
      (mul_nonneg (mul_nonneg (by norm_num) (hC_step_nn j)) hη.le)).trans
      (mul_le_mul_of_nonneg_left h6le (Nat.cast_nonneg _))
  have hmul2 : 2 * C_step_fn j * η ≤ 2 * C_step_max * η :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC_le (by norm_num : (0 : ℝ) ≤ 2)) hη.le
  have hfinal : 2 * C_step_max * η + (N_max : ℝ) * (6 * C_step_max * η) = C_T * η := by
    rw [hC_T_eq]; ring
  have hsum : |g p - g (a_cell (q_anch j))| ≤ C_T * η :=
    htri.trans ((add_le_add (hp_osc.trans hmul2) (hchain.trans hmul1)).trans hfinal.le)
  exact hsum

end Complex
