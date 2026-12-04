/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Real Exponential Polynomials, Laguerre's Rule of Signs, and Exponential Kernels

Foundational theory of finite real exponential polynomials
$f(t) = \sum_{i} c_i e^{\lambda_i t}$, zero multiplicities of smooth functions,
Rolle's theorem with multiplicities, sign changes of real lists, Laguerre's rule of signs,
Pólya–Szegő zero bounds, and strict positivity of exponential-kernel determinants.

## Main declarations

- `PaperLib.Real.expPoly`, `PaperLib.Real.expPoly_def`, `PaperLib.Real.expPoly_zero_dim`,
  `PaperLib.Real.expPoly_zero_coeff`, `PaperLib.Real.contDiff_expPoly`,
  `PaperLib.Real.differentiable_expPoly`, `PaperLib.Real.hasDerivAt_expPoly`,
  `PaperLib.Real.deriv_expPoly`, `PaperLib.Real.iteratedDeriv_expPoly`,
  `PaperLib.Real.exp_mul_expPoly`, `PaperLib.Real.expPoly_tendsto_atTop_scaled`,
  `PaperLib.Real.expPoly_tendsto_atTop_sign`
- `PaperLib.Real.HasZeroMultiplicityAt`, `PaperLib.Real.hasZeroMultiplicityAt_def`,
  `PaperLib.Real.hasZeroMultiplicityAt_zero`, `PaperLib.Real.hasZeroMultiplicityAt_one_iff`,
  `PaperLib.Real.HasZeroMultiplicityAt.mono`, `PaperLib.Real.HasZeroMultiplicityAt.apply_eq_zero`,
  `PaperLib.Real.HasZeroMultiplicityAt.deriv`, `PaperLib.Real.hasZeroMultiplicityAt_exp_mul_iff`,
  `PaperLib.Real.exists_finset_zeroMultiplicity_deriv_of_contDiff`
- `PaperLib.Real.listSignChanges`, `PaperLib.Real.signChanges_nil`,
  `PaperLib.Real.signChanges_singleton`, `PaperLib.Real.signChanges_le_length_sub_one`,
  `PaperLib.Real.listSignChanges_eq_zero_of_nonneg`,
  `PaperLib.Real.listSignChanges_eq_zero_of_nonpos`, `PaperLib.Real.exists_shift_signChanges_lt`
- `PaperLib.Real.sum_zeroMultiplicity_expPoly_le_signChanges`,
  `PaperLib.Real.card_zeros_expPoly_le_signChanges`,
  `PaperLib.Real.sum_zeroMultiplicity_expPoly_le_card_sub_one`,
  `PaperLib.Real.sum_zeroMultiplicity_finset_expPoly_le_card_sub_one`,
  `PaperLib.Real.card_pos_zeros_finset_expPoly_le`
- `PaperLib.Real.det_exp_mul_pos`
-/

public section

namespace PaperLib.Real

open _root_.Real

/-! ### Exponential polynomials -/

section ExpPoly

/-- A real exponential polynomial $t \mapsto \sum_{i : \mathrm{Fin}\, m} c_i e^{\lambda_i t}$. -/
@[expose] noncomputable def expPoly {m : ℕ} (c lam : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin m, c i * exp (lam i * t)

/-- Unfolding identity for `PaperLib.Real.expPoly`. -/
theorem expPoly_def {m : ℕ} (c lam : Fin m → ℝ) (t : ℝ) :
    expPoly c lam t = ∑ i : Fin m, c i * exp (lam i * t) := rfl

@[simp]
theorem expPoly_zero_dim (c lam : Fin 0 → ℝ) (t : ℝ) : expPoly c lam t = 0 := by
  simp [expPoly_def]

@[simp]
theorem expPoly_zero_coeff {m : ℕ} (lam : Fin m → ℝ) (t : ℝ) :
    expPoly (0 : Fin m → ℝ) lam t = 0 := by
  simp [expPoly_def]

/-- Every real exponential polynomial is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_expPoly {m : ℕ} (c lam : Fin m → ℝ) :
    ContDiff ℝ ⊤ (expPoly c lam) := by
  change ContDiff ℝ ⊤ fun t ↦ ∑ i : Fin m, c i * exp (lam i * t)
  exact ContDiff.sum fun i _ ↦
    contDiff_const.mul (contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Every real exponential polynomial is differentiable on $\mathbb{R}$. -/
theorem differentiable_expPoly {m : ℕ} (c lam : Fin m → ℝ) :
    Differentiable ℝ (expPoly c lam) :=
  (contDiff_expPoly c lam).differentiable (by simp)

/-- Pointwise derivative of a real exponential polynomial. -/
theorem hasDerivAt_expPoly {m : ℕ} (c lam : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (expPoly c lam) (expPoly (fun i ↦ c i * lam i) lam t) t := by
  change HasDerivAt (fun s ↦ ∑ i : Fin m, c i * exp (lam i * s))
    (∑ i : Fin m, c i * lam i * exp (lam i * t)) t
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h1 : HasDerivAt (fun s ↦ lam i * s) (lam i) t := by
    simpa using (hasDerivAt_id t).const_mul (lam i)
  convert h1.exp.const_mul (c i) using 1
  ring

/-- Derivative formula for `PaperLib.Real.expPoly`. -/
theorem deriv_expPoly {m : ℕ} (c lam : Fin m → ℝ) :
    deriv (expPoly c lam) = expPoly (fun i ↦ c i * lam i) lam := by
  ext t; exact (hasDerivAt_expPoly c lam t).deriv

/-- Iterated derivative formula for `PaperLib.Real.expPoly`. -/
theorem iteratedDeriv_expPoly {m : ℕ} (c lam : Fin m → ℝ) (k : ℕ) :
    iteratedDeriv k (expPoly c lam) = expPoly (fun i ↦ c i * lam i ^ k) lam := by
  induction k generalizing c with
  | zero => ext t; simp [expPoly_def]
  | succ k ih =>
    rw [iteratedDeriv_succ', deriv_expPoly, ih]
    ext t; simp only [expPoly_def]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Multiplying an exponential polynomial by $e^{\mu t}$ shifts all exponents by $\mu$. -/
theorem exp_mul_expPoly {m : ℕ} (c lam : Fin m → ℝ) (μ t : ℝ) :
    exp (μ * t) * expPoly c lam t = expPoly c (fun i ↦ lam i + μ) t := by
  simp only [expPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show exp (μ * t) * (c i * exp (lam i * t)) =
      c i * (exp (lam i * t) * exp (μ * t)) by ring, ← exp_add]
  congr 2; ring

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- When the exponents are strictly increasing and $i_0$ is the top nonzero coefficient index,
scaling by $e^{-\lambda_{i_0} t}$ isolates the leading coefficient $c_{i_0}$ as $t \to +\infty$. -/
theorem expPoly_tendsto_atTop_scaled {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) {i₀ : Fin m} (hmax : ∀ i, i₀ < i → c i = 0) :
    Filter.Tendsto (fun t ↦ exp (-lam i₀ * t) * expPoly c lam t)
      Filter.atTop (nhds (c i₀)) := by
  have heq : (fun t ↦ exp (-lam i₀ * t) * expPoly c lam t) =
      fun t ↦ ∑ i : Fin m, c i * exp ((lam i - lam i₀) * t) := by
    ext t; rw [exp_mul_expPoly, expPoly_def]
    exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
  rw [heq, show c i₀ = ∑ i : Fin m, if i = i₀ then c i₀ else 0 by simp]
  refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi; simp
  · simp only [hi, ↓reduceIte]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hlin : Filter.Tendsto (fun t ↦ (lam i - lam i₀) * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (sub_neg.mpr (hlam hlt)) Filter.tendsto_id
      simpa using (tendsto_exp_atBot.comp hlin).const_mul (c i)
    · rw [hmax i hgt]; simp

/-- Leading-term sign dominance as $t \to +\infty$: for strictly increasing exponents and top
nonzero index $i_0$, $c_{i_0} \cdot \mathrm{expPoly}(c, \lambda)(t) > 0$ for sufficiently large
$t$. -/
theorem expPoly_tendsto_atTop_sign {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) {i₀ : Fin m} (hc₀ : c i₀ ≠ 0) (hmax : ∀ i, i₀ < i → c i = 0) :
    ∀ᶠ t in Filter.atTop, 0 < c i₀ * expPoly c lam t := by
  have htend := (expPoly_tendsto_atTop_scaled hlam hmax).const_mul (c i₀)
  refine (htend.eventually (lt_mem_nhds (mul_self_pos.mpr hc₀))).mono fun t ht ↦ ?_
  exact pos_of_mul_pos_right (by linarith : 0 < exp (-lam i₀ * t) * (c i₀ * expPoly c lam t))
    (exp_pos (-lam i₀ * t)).le

end ExpPoly

/-! ### Zero multiplicity and Rolle's theorem -/

section ZeroMultiplicity

/-- A function $f : \mathbb{R} \to \mathbb{R}$ has zero multiplicity at least $k$ at $x$ if
its iterated derivatives of orders $0, 1, \dots, k - 1$ vanish at $x$. -/
@[expose] def HasZeroMultiplicityAt (f : ℝ → ℝ) (x : ℝ) (k : ℕ) : Prop :=
  ∀ j < k, iteratedDeriv j f x = 0

/-- Unfolding equivalence for `PaperLib.Real.HasZeroMultiplicityAt`. -/
theorem hasZeroMultiplicityAt_def (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    HasZeroMultiplicityAt f x k ↔ ∀ j < k, iteratedDeriv j f x = 0 := Iff.rfl

@[simp]
theorem hasZeroMultiplicityAt_zero (f : ℝ → ℝ) (x : ℝ) :
    HasZeroMultiplicityAt f x 0 := fun _ hj ↦ (Nat.not_lt_zero _ hj).elim

/-- Zero multiplicity at least $1$ at $x$ is equivalent to $f(x) = 0$. -/
theorem hasZeroMultiplicityAt_one_iff (f : ℝ → ℝ) (x : ℝ) :
    HasZeroMultiplicityAt f x 1 ↔ f x = 0 := by
  refine ⟨fun h ↦ by simpa using h 0 Nat.zero_lt_one, fun h j hj ↦ ?_⟩
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst hj0; simpa using h

/-- Monotonicity of zero multiplicity in the order $k$. -/
theorem HasZeroMultiplicityAt.mono {f : ℝ → ℝ} {x : ℝ} {k₁ k₂ : ℕ}
    (h : HasZeroMultiplicityAt f x k₂) (hle : k₁ ≤ k₂) :
    HasZeroMultiplicityAt f x k₁ :=
  fun j hj ↦ h j (lt_of_lt_of_le hj hle)

/-- A function with zero multiplicity at least $1$ at $x$ vanishes at $x$. -/
theorem HasZeroMultiplicityAt.apply_eq_zero {f : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (h : HasZeroMultiplicityAt f x k) (hk : 1 ≤ k) : f x = 0 :=
  (hasZeroMultiplicityAt_one_iff f x).mp (h.mono hk)

/-- Differentiating lowers the zero multiplicity by $1$. -/
theorem HasZeroMultiplicityAt.deriv {f : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (h : HasZeroMultiplicityAt f x (k + 1)) :
    HasZeroMultiplicityAt (deriv f) x k := fun j hj ↦ by
  rw [← iteratedDeriv_succ']; exact h (j + 1) (Nat.succ_lt_succ hj)

private theorem hasZeroMultiplicityAt_exp_mul_of {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (μ x : ℝ) {k : ℕ} (h : HasZeroMultiplicityAt f x k) :
    HasZeroMultiplicityAt (fun t ↦ exp (μ * t) * f t) x k := by
  intro j hj
  have hge : ContDiffAt ℝ j (fun t ↦ exp (μ * t)) x :=
    (contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le le_top
  rw [show (fun t ↦ exp (μ * t) * f t) = (fun t ↦ exp (μ * t)) * f from rfl,
    iteratedDeriv_mul hge (hf.contDiffAt.of_le le_top)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [h (j - i) (lt_of_le_of_lt (Nat.sub_le j i) hj), mul_zero]

/-- Multiplying a smooth function by $e^{\mu t}$ preserves zero multiplicity at every point. -/
theorem hasZeroMultiplicityAt_exp_mul_iff {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (μ x : ℝ) (k : ℕ) :
    HasZeroMultiplicityAt (fun t ↦ exp (μ * t) * f t) x k ↔
      HasZeroMultiplicityAt f x k := by
  refine ⟨fun h ↦ ?_, hasZeroMultiplicityAt_exp_mul_of hf μ x⟩
  have hcd : ContDiff ℝ ⊤ (fun t ↦ exp (μ * t) * f t) :=
    (contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hf
  have hback := hasZeroMultiplicityAt_exp_mul_of hcd (-μ) x h
  have hsimp : (fun t ↦ exp (-μ * t) * (exp (μ * t) * f t)) = f := by
    ext t; rw [← mul_assoc, ← exp_add]; simp
  rwa [hsimp] at hback

private theorem exists_finset_zeroMultiplicity_deriv_le_max {f : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) :
    ∀ n : ℕ, ∀ (S : Finset ℝ) (hS : S.Nonempty) (_ : S.card = n) (m : ℝ → ℕ),
      (∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt f x (m x)) →
      ∃ (S' : Finset ℝ) (m' : ℝ → ℕ),
        (∀ y ∈ S', y ≤ S.max' hS ∧ 1 ≤ m' y ∧ HasZeroMultiplicityAt (deriv f) y (m' y)) ∧
        ∑ x ∈ S, m x ≤ (∑ y ∈ S', m' y) + 1 := by
  intro n
  induction n with
  | zero => intro S hS hcard; exact (hS.ne_empty (Finset.card_eq_zero.mp hcard)).elim
  | succ n ih =>
    intro S hS hcard m hm
    classical
    let b := S.max' hS
    have hb_mem : b ∈ S := Finset.max'_mem S hS
    have hmb1_le : 1 ≤ m b := (hm b hb_mem).1
    have hmb_z : HasZeroMultiplicityAt f b (m b) := (hm b hb_mem).2
    let T := S.erase b
    have hT_card : T.card = n := by simpa [T, hcard] using Finset.card_erase_of_mem hb_mem
    have hsum_split : ∑ x ∈ S, m x = m b + ∑ x ∈ T, m x := (Finset.add_sum_erase S m hb_mem).symm
    by_cases hT : T.Nonempty
    · let a := T.max' hT
      have ha_T : a ∈ T := Finset.max'_mem T hT
      have ha_S : a ∈ S := Finset.mem_of_mem_erase ha_T
      have hab : a < b :=
        lt_of_le_of_ne (Finset.le_max' S a ha_S) (Finset.ne_of_mem_erase ha_T)
      obtain ⟨S₀', m₀', hS₀', hsum₀⟩ := ih T hT hT_card m
        fun x hx ↦ hm x (Finset.mem_of_mem_erase hx)
      obtain ⟨c, hc_Ioo, hdfc⟩ := exists_deriv_eq_zero hab hf.continuous.continuousOn
        (((hm a ha_S).2.apply_eq_zero (hm a ha_S).1).trans (hmb_z.apply_eq_zero hmb1_le).symm)
      have hc_not : c ∉ S₀' := fun h ↦ not_le_of_gt hc_Ioo.1 (hS₀' c h).1
      have hb_not : b ∉ S₀' := fun h ↦ not_le_of_gt hab (hS₀' b h).1
      have hcb : c ≠ b := ne_of_lt hc_Ioo.2
      by_cases hmb1 : m b = 1
      · let m' : ℝ → ℕ := fun y ↦ if y = c then 1 else m₀' y
        refine ⟨insert c S₀', m', fun y hy ↦ ?_, ?_⟩
        · by_cases hyc : y = c
          · rw [hyc]; exact ⟨hc_Ioo.2.le, by simp [m'],
              by simpa [m', hasZeroMultiplicityAt_one_iff] using hdfc⟩
          · have hy₀ := (Finset.mem_insert.mp hy).resolve_left hyc
            simpa [m', hyc] using ⟨(hS₀' y hy₀).1.trans hab.le, (hS₀' y hy₀).2⟩
        · have hsum' : ∑ y ∈ insert c S₀', m' y = 1 + ∑ y ∈ S₀', m₀' y := by
            rw [Finset.sum_insert hc_not]; simp only [m', ↓reduceIte]; congr 1
            exact Finset.sum_congr rfl fun y hy ↦ by simp [show y ≠ c from fun h ↦ hc_not (h ▸ hy)]
          omega
      · let m' : ℝ → ℕ := fun y ↦ if y = b then m b - 1 else if y = c then 1 else m₀' y
        have hb_not_ins : b ∉ insert c S₀' := by simp [hcb.symm, hb_not]
        refine ⟨insert b (insert c S₀'), m', fun y hy ↦ ?_, ?_⟩
        · by_cases hyb : y = b
          · rw [hyb]; have hmb_eq : m b - 1 + 1 = m b := by omega
            refine ⟨le_rfl, by simp only [m', ↓reduceIte]; omega, ?_⟩
            simpa [m'] using (hmb_eq ▸ hmb_z : HasZeroMultiplicityAt f b (m b - 1 + 1)).deriv
          · have hy1 := (Finset.mem_insert.mp hy).resolve_left hyb
            by_cases hyc : y = c
            · rw [hyc]; exact ⟨hc_Ioo.2.le, by simp [m', hcb],
                by simpa [m', hcb, hasZeroMultiplicityAt_one_iff] using hdfc⟩
            · have hy₀ := (Finset.mem_insert.mp hy1).resolve_left hyc
              simpa [m', hyb, hyc] using ⟨(hS₀' y hy₀).1.trans hab.le, (hS₀' y hy₀).2⟩
        · have hsum' : ∑ y ∈ insert b (insert c S₀'), m' y =
              (m b - 1) + 1 + ∑ y ∈ S₀', m₀' y := by
            rw [Finset.sum_insert hb_not_ins, Finset.sum_insert hc_not]
            simp only [m', ↓reduceIte, hcb]
            have hrest : ∑ y ∈ S₀', (if y = b then m b - 1 else if y = c then 1 else m₀' y) =
                ∑ y ∈ S₀', m₀' y :=
              Finset.sum_congr rfl fun y hy ↦ by
                simp [show y ≠ b from fun h ↦ hb_not (h ▸ hy),
                  show y ≠ c from fun h ↦ hc_not (h ▸ hy)]
            rw [hrest]; omega
          omega
    · have hsum_b : ∑ x ∈ S, m x = m b := by
        rw [hsum_split, Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty, add_zero]
      by_cases hmb1 : m b = 1
      · exact ⟨∅, fun _ ↦ 0, fun y hy ↦ (Finset.notMem_empty y hy).elim, by simp [hsum_b, hmb1]⟩
      · refine ⟨{b}, fun _ ↦ m b - 1, fun y hy ↦ ?_, by rw [hsum_b, Finset.sum_singleton]; omega⟩
        rw [Finset.mem_singleton.mp hy]
        have hmb_eq : m b - 1 + 1 = m b := by omega
        exact ⟨le_rfl, by dsimp; omega,
          (hmb_eq ▸ hmb_z : HasZeroMultiplicityAt f b (m b - 1 + 1)).deriv⟩

/-- **Rolle's theorem with multiplicities**: if a smooth function $f : \mathbb{R} \to \mathbb{R}$
has zeros on a nonempty finite set $S$ with multiplicities $m(x) \ge 1$, then $f'$ has zeros on
a finite set $S'$ with multiplicities $m'(y) \ge 1$ satisfying
$\sum_{x \in S} m(x) \le \sum_{y \in S'} m'(y) + 1$. -/
theorem exists_finset_zeroMultiplicity_deriv_of_contDiff {f : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) {S : Finset ℝ} (hS : S.Nonempty) {m : ℝ → ℕ}
    (hm : ∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt f x (m x)) :
    ∃ (S' : Finset ℝ) (m' : ℝ → ℕ),
      (∀ y ∈ S', 1 ≤ m' y ∧ HasZeroMultiplicityAt (deriv f) y (m' y)) ∧
      ∑ x ∈ S, m x ≤ (∑ y ∈ S', m' y) + 1 := by
  obtain ⟨S', m', hS', hsum⟩ :=
    exists_finset_zeroMultiplicity_deriv_le_max hf S.card S hS rfl m hm
  exact ⟨S', m', fun y hy ↦ (hS' y hy).2, hsum⟩

end ZeroMultiplicity

/-! ### Sign changes and the Laguerre shift lemma -/

section SignChanges

private noncomputable def filterNonzero : List ℝ → List ℝ
  | [] => []
  | a :: t => by classical exact if a = 0 then filterNonzero t else a :: filterNonzero t

private noncomputable def signChangesNonzero : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t =>
      (by classical exact if a * b < 0 then 1 else 0) + signChangesNonzero (b :: t)

/-- Number of sign changes in a list of real numbers after deleting all zero entries. -/
noncomputable def listSignChanges (l : List ℝ) : ℕ :=
  signChangesNonzero (filterNonzero l)

private theorem filterNonzero_cons_zero {a : ℝ} (ha : a = 0) (t : List ℝ) :
    filterNonzero (a :: t) = filterNonzero t := by classical simp [filterNonzero, ha]

private theorem filterNonzero_cons_ne_zero {a : ℝ} (ha : a ≠ 0) (t : List ℝ) :
    filterNonzero (a :: t) = a :: filterNonzero t := by classical simp [filterNonzero, ha]

private theorem filterNonzero_append (l₁ l₂ : List ℝ) :
    filterNonzero (l₁ ++ l₂) = filterNonzero l₁ ++ filterNonzero l₂ := by
  induction l₁ with
  | nil => simp [filterNonzero]
  | cons a t ih =>
    by_cases ha : a = 0
    · simp [filterNonzero_cons_zero ha, ih]
    · simp [filterNonzero_cons_ne_zero ha, ih]

private theorem length_filterNonzero_le (l : List ℝ) : (filterNonzero l).length ≤ l.length := by
  induction l with
  | nil => simp [filterNonzero]
  | cons a t ih =>
    by_cases ha : a = 0
    · simp only [filterNonzero_cons_zero ha, List.length_cons]; omega
    · simp only [filterNonzero_cons_ne_zero ha, List.length_cons]; omega

private theorem mem_filterNonzero_iff {x : ℝ} {l : List ℝ} :
    x ∈ filterNonzero l ↔ x ∈ l ∧ x ≠ 0 := by
  induction l with
  | nil => simp [filterNonzero]
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha; simp [filterNonzero_cons_zero rfl, ih]; tauto
    · simp only [filterNonzero_cons_ne_zero ha, List.mem_cons, ih]
      exact ⟨by rintro (rfl | ⟨hx, hne⟩); exacts [⟨Or.inl rfl, ha⟩, ⟨Or.inr hx, hne⟩],
        by rintro ⟨rfl | hx, hne⟩; exacts [Or.inl rfl, Or.inr ⟨hx, hne⟩]⟩

private theorem signChangesNonzero_le_length_sub_one (l : List ℝ) :
    signChangesNonzero l ≤ l.length - 1 := by
  induction l with
  | nil => simp [signChangesNonzero]
  | cons a t ih =>
    cases t with
    | nil => simp [signChangesNonzero]
    | cons b r =>
      classical simp only [signChangesNonzero, List.length_cons] at ih ⊢; split_ifs <;> omega

@[simp]
theorem signChanges_nil : listSignChanges [] = 0 := by
  simp [listSignChanges, filterNonzero, signChangesNonzero]

@[simp]
theorem signChanges_singleton (a : ℝ) : listSignChanges [a] = 0 := by
  by_cases ha : a = 0
  · rw [listSignChanges, filterNonzero_cons_zero ha]; rfl
  · rw [listSignChanges, filterNonzero_cons_ne_zero ha]; rfl

/-- The number of sign changes of a list is at most `l.length - 1`. -/
theorem signChanges_le_length_sub_one (l : List ℝ) : listSignChanges l ≤ l.length - 1 :=
  (signChangesNonzero_le_length_sub_one _).trans
    (Nat.sub_le_sub_right (length_filterNonzero_le l) 1)

private theorem signChangesNonzero_eq_zero_of_mul_nonneg {l : List ℝ}
    (h : ∀ x ∈ l, ∀ y ∈ l, 0 ≤ x * y) : signChangesNonzero l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      classical
      have hnot : ¬ a * b < 0 := not_lt_of_ge (h a (by simp) b (by simp))
      have ih' := ih fun x hx y hy ↦
        h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
      simp [signChangesNonzero, hnot, ih']

/-- A list of nonnegative real numbers has zero sign changes. -/
theorem listSignChanges_eq_zero_of_nonneg {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) :
    listSignChanges l = 0 :=
  signChangesNonzero_eq_zero_of_mul_nonneg fun x hx y hy ↦
    mul_nonneg (hl x (mem_filterNonzero_iff.mp hx).1) (hl y (mem_filterNonzero_iff.mp hy).1)

/-- A list of nonpositive real numbers has zero sign changes. -/
theorem listSignChanges_eq_zero_of_nonpos {l : List ℝ} (hl : ∀ x ∈ l, x ≤ 0) :
    listSignChanges l = 0 :=
  signChangesNonzero_eq_zero_of_mul_nonneg fun x hx y hy ↦
    mul_nonneg_of_nonpos_of_nonpos
      (hl x (mem_filterNonzero_iff.mp hx).1) (hl y (mem_filterNonzero_iff.mp hy).1)

private theorem all_pos_or_all_neg_of_signChangesNonzero_eq_zero {l : List ℝ}
    (hne : ∀ x ∈ l, x ≠ 0) (h0 : signChangesNonzero l = 0) :
    (∀ x ∈ l, 0 < x) ∨ (∀ x ∈ l, x < 0) := by
  induction l with
  | nil => exact Or.inl fun _ h ↦ (List.not_mem_nil h).elim
  | cons a t ih =>
    cases t with
    | nil =>
      rcases lt_or_gt_of_ne (hne a (by simp)) with ha | ha
      · exact Or.inr fun x hx ↦ by rwa [List.mem_singleton.mp hx]
      · exact Or.inl fun x hx ↦ by rwa [List.mem_singleton.mp hx]
    | cons b r =>
      classical
      have h0' : (if a * b < 0 then 1 else 0) + signChangesNonzero (b :: r) = 0 := h0
      have hnot : ¬ a * b < 0 := fun hlt ↦ by simp [hlt] at h0'
      have ht0 : signChangesNonzero (b :: r) = 0 := by
        simpa only [hnot, ↓reduceIte, zero_add] using h0'
      have hab : 0 ≤ a * b := le_of_not_gt hnot
      have ha_ne : a ≠ 0 := hne a (by simp)
      rcases ih (fun x hx ↦ hne x (List.mem_cons_of_mem a hx)) ht0 with hpos | hneg
      · have ha : 0 < a := (lt_or_gt_of_ne ha_ne).resolve_left fun h ↦
          not_lt_of_ge hab (mul_neg_of_neg_of_pos h (hpos b (by simp)))
        exact Or.inl fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) (hpos x)
      · have ha : a < 0 := (lt_or_gt_of_ne ha_ne).resolve_right fun h ↦
          not_lt_of_ge hab (mul_neg_of_pos_of_neg h (hneg b (by simp)))
        exact Or.inr fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) (hneg x)

private theorem all_nonneg_or_all_nonpos_of_signChanges_eq_zero {l : List ℝ}
    (h0 : listSignChanges l = 0) : (∀ x ∈ l, 0 ≤ x) ∨ (∀ x ∈ l, x ≤ 0) := by
  rcases all_pos_or_all_neg_of_signChangesNonzero_eq_zero
      (fun x hx ↦ (mem_filterNonzero_iff.mp hx).2) h0 with hpos | hneg
  · exact Or.inl fun x hx ↦ if hx0 : x = 0 then hx0 ▸ le_rfl
      else (hpos x (mem_filterNonzero_iff.mpr ⟨hx, hx0⟩)).le
  · exact Or.inr fun x hx ↦ if hx0 : x = 0 then hx0 ▸ le_rfl
      else (hneg x (mem_filterNonzero_iff.mpr ⟨hx, hx0⟩)).le

private theorem signChangesNonzero_append_of_last_head {u v : List ℝ} {a b : ℝ}
    (hu : u.getLast? = some a) (hv : v.head? = some b) :
    signChangesNonzero (u ++ v) =
      signChangesNonzero u + (by classical exact if a * b < 0 then 1 else 0) +
        signChangesNonzero v := by
  induction u with
  | nil => simp at hu
  | cons x t ih =>
    cases t with
    | nil =>
      cases v with
      | nil => simp at hv
      | cons y r =>
        classical
        simp only [List.getLast?_singleton, Option.some.injEq] at hu
        simp only [List.head?_cons, Option.some.injEq] at hv
        subst hu; subst hv; simp [signChangesNonzero]
    | cons y r =>
      classical
      have hih := ih (by simpa [List.getLast?_cons_cons] using hu)
      simp only [List.cons_append, signChangesNonzero] at hih ⊢; omega

private theorem filterNonzero_forall₂_mul {σ : ℝ} {l w : List ℝ}
    (h : List.Forall₂ (fun x y ↦ ∃ s, 0 < σ * s ∧ y = x * s) l w) :
    List.Forall₂ (fun x y ↦ ∃ s, 0 < σ * s ∧ y = x * s)
      (filterNonzero l) (filterNonzero w) := by
  induction h with
  | nil => simp [filterNonzero]
  | @cons x y l' w' hxy _ ih =>
    rcases hxy with ⟨s, hs, rfl⟩
    have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
    by_cases hx : x = 0
    · subst hx; simp [filterNonzero_cons_zero rfl, ih]
    · rw [filterNonzero_cons_ne_zero hx, filterNonzero_cons_ne_zero (mul_ne_zero hx hs_ne)]
      exact List.Forall₂.cons ⟨s, hs, rfl⟩ ih

private theorem signChangesNonzero_eq_of_forall₂_mul {σ : ℝ} {u v : List ℝ}
    (h : List.Forall₂ (fun x y ↦ ∃ s, 0 < σ * s ∧ y = x * s) u v) :
    signChangesNonzero v = signChangesNonzero u := by
  induction h with
  | nil => rfl
  | @cons x₁ y₁ u' v' h1 htail ih =>
    cases htail with
    | nil => rfl
    | @cons x₂ y₂ u'' v'' h2 _ =>
      classical
      rcases h1 with ⟨s₁, hs₁, rfl⟩; rcases h2 with ⟨s₂, hs₂, rfl⟩
      have hs12 : 0 < s₁ * s₂ :=
        pos_of_mul_pos_right (by nlinarith [mul_pos hs₁ hs₂] : 0 < σ * σ * (s₁ * s₂))
          (mul_self_nonneg σ)
      have hiff : x₁ * s₁ * (x₂ * s₂) < 0 ↔ x₁ * x₂ < 0 := by
        rw [show x₁ * s₁ * (x₂ * s₂) = (x₁ * x₂) * (s₁ * s₂) by ring]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h hs12⟩
      simp only [signChangesNonzero, hiff] at ih ⊢; omega

private theorem forall₂_getLast? {R : ℝ → ℝ → Prop} {u v : List ℝ} {a : ℝ}
    (h : List.Forall₂ R u v) (hu : u.getLast? = some a) :
    ∃ b, v.getLast? = some b ∧ R a b := by
  induction h with
  | nil => simp at hu
  | @cons x y u' v' hxy htail ih =>
    cases htail with
    | nil => cases hu; exact ⟨y, rfl, hxy⟩
    | @cons _ _ _ _ _ _ =>
      obtain ⟨b, hb, hr⟩ := ih (by simpa [List.getLast?_cons_cons] using hu)
      exact ⟨b, by simpa [List.getLast?_cons_cons] using hb, hr⟩

private theorem forall₂_head? {R : ℝ → ℝ → Prop} {u v : List ℝ} {a : ℝ}
    (h : List.Forall₂ R u v) (hu : u.head? = some a) :
    ∃ b, v.head? = some b ∧ R a b := by
  cases h with
  | nil => simp at hu
  | cons hxy _ => cases hu; exact ⟨_, rfl, hxy⟩

private theorem exists_split_of_signChanges_pos {l : List ℝ} (h : 0 < listSignChanges l) :
    ∃ l₁ l₂ a b, l = l₁ ++ l₂ ∧ (filterNonzero l₁).getLast? = some a ∧
      (filterNonzero l₂).head? = some b ∧ a * b < 0 := by
  induction l with
  | nil => simp [signChanges_nil] at h
  | cons x t ih =>
    by_cases hx : x = 0
    · obtain ⟨t₁, t₂, a, b, rfl, hlast, hhead, hab⟩ :=
        ih (by simpa [listSignChanges, filterNonzero_cons_zero hx] using h)
      exact ⟨x :: t₁, t₂, a, b, rfl, by simpa [filterNonzero_cons_zero hx] using hlast,
        hhead, hab⟩
    · cases hft : filterNonzero t with
      | nil =>
        simp [listSignChanges, filterNonzero_cons_ne_zero hx, hft, signChangesNonzero] at h
      | cons y r =>
        classical
        by_cases hxy : x * y < 0
        · exact ⟨[x], t, x, y, rfl,
            by rw [filterNonzero_cons_ne_zero hx]; rfl, by simp [hft], hxy⟩
        · have ht : 0 < listSignChanges t := by
            have h' : (if x * y < 0 then 1 else 0) + signChangesNonzero (y :: r) > 0 := by
              simpa [listSignChanges, filterNonzero_cons_ne_zero hx, hft, signChangesNonzero]
                using h
            simp only [hxy, ↓reduceIte, zero_add] at h'
            simpa [listSignChanges, hft] using h'
          obtain ⟨t₁, t₂, a, b, rfl, hlast, hhead, hab⟩ := ih ht
          refine ⟨x :: t₁, t₂, a, b, rfl, ?_, hhead, hab⟩
          rw [filterNonzero_cons_ne_zero hx]
          cases hft₁ : filterNonzero t₁ with
          | nil => rw [hft₁] at hlast; simp at hlast
          | cons z zs => rw [hft₁] at hlast; simpa [List.getLast?_cons_cons] using hlast

/-- **Laguerre shift lemma**: if the exponents $\lambda_0 < \dots < \lambda_{m-1}$ are strictly
increasing and $c$ has at least one sign change, then there exists $\mu \in \mathbb{R}$ avoiding
all $\lambda_i$ such that $c_i (\lambda_i - \mu)$ is not identically zero and has strictly fewer
sign changes than $c$. -/
theorem exists_shift_signChanges_lt {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) (hpos : 0 < listSignChanges (List.ofFn c)) :
    ∃ μ : ℝ, (∀ i, lam i ≠ μ) ∧ (∃ i, c i * (lam i - μ) ≠ 0) ∧
      listSignChanges (List.ofFn fun i ↦ c i * (lam i - μ)) < listSignChanges (List.ofFn c) := by
  obtain ⟨l₁, l₂, a, b, hsplit, hlast, hhead, hab⟩ := exists_split_of_signChanges_pos hpos
  have hl₁_ne : l₁ ≠ [] := fun h ↦ by simp [h, filterNonzero] at hlast
  have hl₂_ne : l₂ ≠ [] := fun h ↦ by simp [h, filterNonzero] at hhead
  have hlen : l₁.length + l₂.length = m := by
    simpa [List.length_append, List.length_ofFn] using (congrArg List.length hsplit).symm
  have hp_pos : 0 < l₁.length := List.length_pos_iff.mpr hl₁_ne
  have hp_lt : l₁.length < m := by have := List.length_pos_iff.mpr hl₂_ne; omega
  let p := l₁.length
  let iL : Fin m := ⟨p - 1, by omega⟩
  let iR : Fin m := ⟨p, hp_lt⟩
  have hLltR : lam iL < lam iR := hlam (by simp [Fin.lt_def, iL, iR]; omega)
  let μ := (lam iL + lam iR) / 2
  have hlt_μ : ∀ i : Fin m, i.val < p → lam i < μ := fun i hi ↦ by
    have := hlam.monotone (show i ≤ iL by simp [Fin.le_def, iL]; omega); dsimp [μ]; linarith
  have hgt_μ : ∀ i : Fin m, p ≤ i.val → μ < lam i := fun i hi ↦ by
    have := hlam.monotone (show iR ≤ i by simp [Fin.le_def, iR]; omega); dsimp [μ]; linarith
  have hne_μ : ∀ i, lam i ≠ μ := fun i ↦
    if hi : i.val < p then ne_of_lt (hlt_μ i hi) else ne_of_gt (hgt_μ i (Nat.le_of_not_lt hi))
  have hl₁_eq : l₁ = (List.ofFn c).take p := by rw [hsplit, List.take_left]
  have hl₂_eq : l₂ = (List.ofFn c).drop p := by rw [hsplit, List.drop_left]
  let c' : Fin m → ℝ := fun i ↦ c i * (lam i - μ)
  let w₁ := (List.ofFn c').take p
  let w₂ := (List.ofFn c').drop p
  have hf₁ : List.Forall₂ (fun x y ↦ ∃ s, 0 < (-1 : ℝ) * s ∧ y = x * s) l₁ w₁ := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [w₁, p, List.length_take, List.length_ofFn, hp_lt.le], fun j hj₁ _ ↦ ?_⟩
    exact ⟨lam ⟨j, lt_trans hj₁ hp_lt⟩ - μ, by linarith [hlt_μ ⟨j, lt_trans hj₁ hp_lt⟩ hj₁],
      by simp [hl₁_eq, w₁, c']⟩
  have hf₂ : List.Forall₂ (fun x y ↦ ∃ s, 0 < (1 : ℝ) * s ∧ y = x * s) l₂ w₂ := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp only [w₂, List.length_drop, List.length_ofFn, p]; omega, fun j hj₁ _ ↦ ?_⟩
    have hjm : p + j < m := by omega
    exact ⟨lam ⟨p + j, hjm⟩ - μ, by linarith [hgt_μ ⟨p + j, hjm⟩ (Nat.le_add_right p j)],
      by simp [hl₂_eq, w₂, c']⟩
  have hfn₁ := filterNonzero_forall₂_mul hf₁
  have hfn₂ := filterNonzero_forall₂_mul hf₂
  obtain ⟨a', ha'_last, s₁, hs₁, ha'_eq⟩ := forall₂_getLast? hfn₁ hlast
  obtain ⟨b', hb'_head, s₂, hs₂, hb'_eq⟩ := forall₂_head? hfn₂ hhead
  have ha'b' : ¬ a' * b' < 0 := by
    rw [ha'_eq, hb'_eq, show a * s₁ * (b * s₂) = (a * b) * (s₁ * s₂) by ring]
    exact not_lt_of_ge (mul_pos_of_neg_of_neg hab (by nlinarith)).le
  have hsc_orig : listSignChanges (List.ofFn c) =
      signChangesNonzero (filterNonzero l₁) + 1 + signChangesNonzero (filterNonzero l₂) := by
    classical
    rw [listSignChanges, hsplit, filterNonzero_append,
      signChangesNonzero_append_of_last_head hlast hhead]; simp [hab]
  have hsc_new : listSignChanges (List.ofFn c') =
      signChangesNonzero (filterNonzero w₁) + signChangesNonzero (filterNonzero w₂) := by
    classical
    rw [listSignChanges, ← List.take_append_drop p (List.ofFn c'), filterNonzero_append,
      signChangesNonzero_append_of_last_head ha'_last hb'_head]; simp [ha'b']
  have hsc_lt : listSignChanges (List.ofFn c') < listSignChanges (List.ofFn c) := by
    rw [hsc_new, hsc_orig, signChangesNonzero_eq_of_forall₂_mul hfn₁,
      signChangesNonzero_eq_of_forall₂_mul hfn₂]; omega
  have ha_mem := mem_filterNonzero_iff.mp (List.mem_of_getLast? hlast)
  obtain ⟨i₀, hi₀⟩ := List.mem_ofFn.mp (hsplit ▸ List.mem_append_left l₂ ha_mem.1)
  exact ⟨μ, hne_μ, ⟨i₀, mul_ne_zero (hi₀ ▸ ha_mem.2) (sub_ne_zero.mpr (hne_μ i₀))⟩, hsc_lt⟩

end SignChanges

/-! ### Laguerre's rule of signs and Pólya–Szegő zero bounds -/

section LaguerreAndPolyaSzego

private theorem expPoly_ne_zero_of_signChanges_eq_zero {m : ℕ} {c lam : Fin m → ℝ}
    (hc : ∃ i, c i ≠ 0) (h0 : listSignChanges (List.ofFn c) = 0) (t : ℝ) :
    expPoly c lam t ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hc
  have hmem : ∀ i : Fin m, c i ∈ List.ofFn c := fun i ↦ List.mem_ofFn.mpr ⟨i, rfl⟩
  rcases all_nonneg_or_all_nonpos_of_signChanges_eq_zero h0 with hnonneg | hnonpos
  · have hpos_i₀ : 0 < c i₀ := lt_of_le_of_ne (hnonneg _ (hmem i₀)) hi₀.symm
    have hle : c i₀ * exp (lam i₀ * t) ≤ expPoly c lam t := by
      rw [expPoly_def]
      exact Finset.single_le_sum (f := fun i ↦ c i * exp (lam i * t))
        (fun i _ ↦ mul_nonneg (hnonneg _ (hmem i)) (exp_pos _).le) (Finset.mem_univ i₀)
    exact (lt_of_lt_of_le (mul_pos hpos_i₀ (exp_pos _)) hle).ne'
  · have hneg_i₀ : c i₀ < 0 := lt_of_le_of_ne (hnonpos _ (hmem i₀)) hi₀
    have hle : expPoly c lam t ≤ c i₀ * exp (lam i₀ * t) := by
      rw [expPoly_def]
      have hneg_sum : -(c i₀ * exp (lam i₀ * t)) ≤
          ∑ i : Fin m, -(c i * exp (lam i * t)) :=
        Finset.single_le_sum (f := fun i ↦ -(c i * exp (lam i * t)))
          (fun i _ ↦ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
            (hnonpos _ (hmem i)) (exp_pos _).le)) (Finset.mem_univ i₀)
      rw [Finset.sum_neg_distrib] at hneg_sum; linarith
    exact (lt_of_le_of_lt hle (mul_neg_of_neg_of_pos hneg_i₀ (exp_pos _))).ne

/-- **Laguerre's rule of signs** for exponential polynomials: if $\lambda_0 < \dots < \lambda_{m-1}$
are strictly increasing and $c \ne 0$, then the sum of zero multiplicities of
$f(t) = \sum_i c_i e^{\lambda_i t}$ over any finite set of real numbers is at most the number of
sign changes in $(c_0, \dots, c_{m-1})$. -/
theorem sum_zeroMultiplicity_expPoly_le_signChanges {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) (hc : ∃ i, c i ≠ 0) {S : Finset ℝ} {mult : ℝ → ℕ}
    (hmult : ∀ x ∈ S, 1 ≤ mult x ∧ HasZeroMultiplicityAt (expPoly c lam) x (mult x)) :
    ∑ x ∈ S, mult x ≤ listSignChanges (List.ofFn c) := by
  have hmain : ∀ k : ℕ, ∀ (c lam : Fin m → ℝ),
      StrictMono lam → (∃ i, c i ≠ 0) → listSignChanges (List.ofFn c) ≤ k →
      ∀ (S : Finset ℝ) (mult : ℝ → ℕ),
        (∀ x ∈ S, 1 ≤ mult x ∧ HasZeroMultiplicityAt (expPoly c lam) x (mult x)) →
        ∑ x ∈ S, mult x ≤ listSignChanges (List.ofFn c) := by
    intro k
    induction k with
    | zero =>
      intro c lam _ hc hsc S mult hmult
      have hSempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        expPoly_ne_zero_of_signChanges_eq_zero hc (Nat.eq_zero_of_le_zero hsc) x
          ((hmult x hx).2.apply_eq_zero (hmult x hx).1)
      simp [hSempty]
    | succ k ih =>
      intro c lam hlam hc hsc S mult hmult
      by_cases hsc0 : listSignChanges (List.ofFn c) = 0
      · exact ih c lam hlam hc (by omega) S mult hmult
      · by_cases hS : S.Nonempty
        · obtain ⟨μ, _, hc', hlt⟩ :=
            exists_shift_signChanges_lt hlam (Nat.pos_of_ne_zero hsc0)
          have hlam' : StrictMono (fun i ↦ lam i - μ) := fun _ _ hij ↦ sub_lt_sub_right (hlam hij) μ
          have hg_eq : expPoly c (fun i ↦ lam i - μ) =
              fun t ↦ exp (-μ * t) * expPoly c lam t := by
            ext t; rw [exp_mul_expPoly]; simp only [expPoly_def]
            exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
          have hmult_g : ∀ x ∈ S, 1 ≤ mult x ∧
              HasZeroMultiplicityAt (expPoly c (fun i ↦ lam i - μ)) x (mult x) :=
            fun x hx ↦ ⟨(hmult x hx).1, by
              rw [hg_eq]
              exact (hasZeroMultiplicityAt_exp_mul_iff (contDiff_expPoly c lam) (-μ) x
                (mult x)).mpr (hmult x hx).2⟩
          obtain ⟨S', mult', hmult', hrolle⟩ :=
            exists_finset_zeroMultiplicity_deriv_of_contDiff
              (contDiff_expPoly c (fun i ↦ lam i - μ)) hS hmult_g
          rw [deriv_expPoly] at hmult'
          have hih := ih (fun i ↦ c i * (lam i - μ)) (fun i ↦ lam i - μ) hlam' hc'
            (by omega) S' mult' hmult'
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  exact hmain (listSignChanges (List.ofFn c)) c lam hlam hc le_rfl S mult hmult

/-- A nonzero exponential polynomial with strictly increasing exponents has at most
`listSignChanges (List.ofFn c)` distinct real zeros. -/
theorem card_zeros_expPoly_le_signChanges {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) (hc : ∃ i, c i ≠ 0) {S : Finset ℝ}
    (hS : ∀ x ∈ S, expPoly c lam x = 0) :
    S.card ≤ listSignChanges (List.ofFn c) := by
  simpa using sum_zeroMultiplicity_expPoly_le_signChanges hlam hc (S := S) (mult := fun _ ↦ 1)
    fun x hx ↦ ⟨le_rfl, (hasZeroMultiplicityAt_one_iff _ x).mpr (hS x hx)⟩

/-- **Pólya–Szegő zero bound** for `Fin`-indexed exponential polynomials: a nonzero exponential
polynomial with $m$ strictly increasing exponents has total zero multiplicity at most $m - 1$. -/
theorem sum_zeroMultiplicity_expPoly_le_card_sub_one {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) (hc : ∃ i, c i ≠ 0) {S : Finset ℝ} {mult : ℝ → ℕ}
    (hmult : ∀ x ∈ S, 1 ≤ mult x ∧ HasZeroMultiplicityAt (expPoly c lam) x (mult x)) :
    ∑ x ∈ S, mult x ≤ m - 1 := by
  calc
    ∑ x ∈ S, mult x ≤ listSignChanges (List.ofFn c) :=
      sum_zeroMultiplicity_expPoly_le_signChanges hlam hc hmult
    _ ≤ (List.ofFn c).length - 1 := signChanges_le_length_sub_one _
    _ = m - 1 := by simp

/-- **Pólya–Szegő zero bound** for `Finset`-indexed exponential polynomials: for a finite set of
real exponents $A$ and coefficients $c$ not identically zero on $A$, the sum of zero
multiplicities of $t \mapsto \sum_{a \in A} c(a) e^{a t}$ over any finite set $S$ is at most
$|A| - 1$. -/
theorem sum_zeroMultiplicity_finset_expPoly_le_card_sub_one {A : Finset ℝ} {c : ℝ → ℝ}
    (hc : ∃ a ∈ A, c a ≠ 0) {S : Finset ℝ} {mult : ℝ → ℕ}
    (hmult : ∀ x ∈ S, 1 ≤ mult x ∧
      HasZeroMultiplicityAt (fun t ↦ ∑ a ∈ A, c a * exp (a * t)) x (mult x)) :
    ∑ x ∈ S, mult x ≤ A.card - 1 := by
  let e : Fin A.card ↪o ℝ := A.orderEmbOfFin rfl
  have hfun : (fun t ↦ ∑ a ∈ A, c a * exp (a * t)) = expPoly (c ∘ e) e := by
    ext t; rw [expPoly_def]; symm
    refine Finset.sum_bij (fun i _ ↦ e i) (fun i _ ↦ A.orderEmbOfFin_mem rfl i)
      (fun _ _ _ _ h ↦ e.injective h) ?_ (fun _ _ ↦ rfl)
    intro a ha
    obtain ⟨i, hi⟩ : a ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
    exact ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨a₀, ha₀, hca₀⟩ := hc
  obtain ⟨i₀, hi₀⟩ : a₀ ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
  rw [hfun] at hmult
  exact sum_zeroMultiplicity_expPoly_le_card_sub_one e.strictMono
    ⟨i₀, by simpa [hi₀] using hca₀⟩ hmult

/-- If a nonzero `Finset`-indexed exponential polynomial $f(t) = \sum_{a \in A} c(a) e^{a t}$
vanishes to order at least $k_0$ at $0$, then any finite set $S$ of strictly positive zeros of
$f$ satisfies $|S| + k_0 \le |A| - 1$. -/
theorem card_pos_zeros_finset_expPoly_le {A : Finset ℝ} {c : ℝ → ℝ}
    (hc : ∃ a ∈ A, c a ≠ 0) {k₀ : ℕ}
    (hk₀ : HasZeroMultiplicityAt (fun t ↦ ∑ a ∈ A, c a * exp (a * t)) 0 k₀)
    {S : Finset ℝ}
    (hS : ∀ x ∈ S, 0 < x ∧ ∑ a ∈ A, c a * exp (a * x) = 0) :
    S.card + k₀ ≤ A.card - 1 := by
  classical
  by_cases hk0 : k₀ = 0
  · subst hk0
    simpa using sum_zeroMultiplicity_finset_expPoly_le_card_sub_one hc (S := S)
      (mult := fun _ ↦ 1) fun x hx ↦ ⟨le_rfl, (hasZeroMultiplicityAt_one_iff _ x).mpr (hS x hx).2⟩
  · have h0_not_S : (0 : ℝ) ∉ S := fun h0 ↦ lt_irrefl (0 : ℝ) (hS 0 h0).1
    let mult : ℝ → ℕ := fun x ↦ if x = 0 then k₀ else 1
    have hmult : ∀ x ∈ insert (0 : ℝ) S, 1 ≤ mult x ∧
        HasZeroMultiplicityAt (fun t ↦ ∑ a ∈ A, c a * exp (a * t)) x (mult x) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨by simp only [mult, ↓reduceIte]; exact Nat.pos_of_ne_zero hk0,
          by simpa [mult] using hk₀⟩
      · have hxS := (Finset.mem_insert.mp hx).resolve_left hx0
        simp only [mult, hx0, ↓reduceIte]
        exact ⟨le_rfl, (hasZeroMultiplicityAt_one_iff _ x).mpr (hS x hxS).2⟩
    have hbound := sum_zeroMultiplicity_finset_expPoly_le_card_sub_one hc hmult
    have hsum : ∑ x ∈ insert (0 : ℝ) S, mult x = S.card + k₀ := by
      rw [Finset.sum_insert h0_not_S]; simp only [mult, ↓reduceIte]
      have hrest : ∑ x ∈ S, (if x = 0 then k₀ else 1) = ∑ _ ∈ S, 1 :=
        Finset.sum_congr rfl fun x hx ↦ by simp [(hS x hx).1.ne']
      rw [hrest, Finset.sum_const, smul_eq_mul, mul_one]; omega
    omega

end LaguerreAndPolyaSzego

/-! ### Exponential-kernel determinant positivity -/

section ExponentialKernel

/-- **Strict positivity of exponential-kernel determinants**: for strictly increasing real
sequences $x_0 < \dots < x_{n-1}$ and $y_0 < \dots < y_{n-1}$, the generalized Vandermonde
matrix $(\exp(x_i y_j))_{i,j}$ has strictly positive determinant. -/
theorem det_exp_mul_pos {n : ℕ} {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    0 < (Matrix.of fun i j ↦ exp (x i * y j)).det := by
  induction n with
  | zero => rw [Matrix.det_isEmpty]; exact zero_lt_one
  | succ n ih =>
    classical
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦ exp (x i * y j)
    let M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun t ↦
      Matrix.of fun i j ↦ exp (Function.update x (Fin.last n) t i * y j)
    let c : Fin (n + 1) → ℝ := fun j ↦
      (-1 : ℝ) ^ (n + j.val) * (A.submatrix Fin.castSucc j.succAbove).det
    have hf_eq : ∀ t : ℝ, (M t).det = expPoly c y t := fun t ↦ by
      rw [Matrix.det_succ_row (M t) (Fin.last n), expPoly_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : (M t).submatrix (Fin.last n).succAbove j.succAbove =
          A.submatrix Fin.castSucc j.succAbove := by
        ext i k; simp only [Matrix.submatrix_apply, Fin.succAbove_last, M, A, Matrix.of_apply,
          Function.update_of_ne (Fin.castSucc_lt_last i).ne]
      rw [hsub]; simp only [M, Matrix.of_apply, Function.update_self, Fin.val_last, c]; ring_nf
    have hM_last : M (x (Fin.last n)) = A := by
      ext i j; simp only [M, A, Matrix.of_apply, Function.update_eq_self]
    have hcs : StrictMono (Fin.castSucc : Fin n → Fin (n + 1)) := fun _ _ h ↦ h
    have hx_sub : StrictMono (x ∘ Fin.castSucc) := hx.comp hcs
    have hy_sub : StrictMono (y ∘ Fin.castSucc) := hy.comp hcs
    have hc_last_pos : 0 < c (Fin.last n) := by
      have hsub_eq : A.submatrix Fin.castSucc (Fin.last n).succAbove =
          Matrix.of fun i j : Fin n ↦
            exp ((x ∘ Fin.castSucc) i * (y ∘ Fin.castSucc) j) := by
        ext i j; simp [A, Fin.succAbove_last]
      have heven : (-1 : ℝ) ^ (n + (Fin.last n).val) = 1 := by
        simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [show c (Fin.last n) = (-1 : ℝ) ^ (n + (Fin.last n).val) *
          (A.submatrix Fin.castSucc (Fin.last n).succAbove).det from rfl,
        heven, one_mul, hsub_eq]
      exact ih hx_sub hy_sub
    have hzero_prev : ∀ k : Fin n, expPoly c y (x (Fin.castSucc k)) = 0 := fun k ↦ by
      rw [← hf_eq]
      exact Matrix.det_zero_of_row_eq (Fin.castSucc_lt_last k).ne (by ext j; simp [M])
    let S₀ : Finset ℝ := Finset.univ.image (x ∘ Fin.castSucc)
    have hS₀_card : S₀.card = n := by
      rw [Finset.card_image_of_injective _ hx_sub.injective, Finset.card_fin]
    have hne_ge : ∀ t, x (Fin.last n) ≤ t → expPoly c y t ≠ 0 := by
      intro t ht hft
      have ht_not_S₀ : t ∉ S₀ := fun ht_mem ↦ by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ht_mem
        have := hx (Fin.castSucc_lt_last k); change x (Fin.castSucc k) = t at hk; linarith
      have hS_zero : ∀ z ∈ insert t S₀, expPoly c y z = 0 := fun z hz ↦
        (Finset.mem_insert.mp hz).elim (· ▸ hft) fun hz₀ ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz₀; exact hzero_prev k
      have hbound : (insert t S₀).card ≤ n := by
        simpa using sum_zeroMultiplicity_expPoly_le_card_sub_one hy ⟨Fin.last n, hc_last_pos.ne'⟩
          (S := insert t S₀) (mult := fun _ ↦ 1) fun z hz ↦
            ⟨le_rfl, (hasZeroMultiplicityAt_one_iff _ z).mpr (hS_zero z hz)⟩
      rw [Finset.card_insert_of_notMem ht_not_S₀, hS₀_card] at hbound; omega
    have hev_pos : ∀ᶠ t in Filter.atTop, 0 < expPoly c y t :=
      (expPoly_tendsto_atTop_sign hy hc_last_pos.ne'
        fun j hj ↦ (not_lt_of_ge (Fin.le_last j) hj).elim).mono fun t ht ↦
          pos_of_mul_pos_right ht hc_last_pos.le
    obtain ⟨T, hT_pos, hT_ge⟩ :=
      (hev_pos.and (Filter.eventually_ge_atTop (x (Fin.last n)))).exists
    have hval_pos : 0 < expPoly c y (x (Fin.last n)) := by
      by_contra hle
      have hlt : expPoly c y (x (Fin.last n)) < 0 :=
        lt_of_le_of_ne (not_lt.mp hle) (hne_ge _ le_rfl)
      obtain ⟨t₀, ht₀_Icc, ht₀_zero⟩ := intermediate_value_Icc hT_ge
        (contDiff_expPoly c y).continuous.continuousOn ⟨hlt.le, hT_pos.le⟩
      exact hne_ge t₀ ht₀_Icc.1 ht₀_zero
    rwa [← hf_eq, hM_last] at hval_pos

end ExponentialKernel

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Sharpness and non-vacuity witness on $\mathbb{R}$: $e^{2t} - 2e^t + 1 = (e^t - 1)^2$ has
$2$ sign changes, a zero of multiplicity $2$ at $0$ (attaining Laguerre's bound), and does not
have zero multiplicity $3$ at $0$. -/
private theorem expPoly_double_zero_witness :
    let c : Fin 3 → ℝ := ![1, -2, 1]
    let lam : Fin 3 → ℝ := ![0, 1, 2]
    listSignChanges (List.ofFn c) = 2 ∧
      HasZeroMultiplicityAt (expPoly c lam) 0 2 ∧
      ¬ HasZeroMultiplicityAt (expPoly c lam) 0 3 := by
  intro c lam
  refine ⟨?_, ?_, ?_⟩
  · have hlist : List.ofFn c = [1, -2, 1] := by simp [List.ofFn_succ, c]
    classical
    rw [hlist, listSignChanges, filterNonzero_cons_ne_zero (by norm_num),
      filterNonzero_cons_ne_zero (by norm_num), filterNonzero_cons_ne_zero (by norm_num)]
    norm_num [filterNonzero, signChangesNonzero]
  · intro j hj
    rw [iteratedDeriv_expPoly, expPoly_def, Fin.sum_univ_three]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> norm_num [c, lam]
  · intro h3
    have h2 := h3 2 (by omega)
    rw [iteratedDeriv_expPoly, expPoly_def, Fin.sum_univ_three] at h2
    norm_num [c, lam] at h2

/-- Positive-coefficient witness on $\mathbb{R}$: $e^t + e^{2t}$ has $0$ sign changes, vanishes
nowhere on $\mathbb{R}$, and fails to have zero multiplicity $1$ at $0$. -/
private theorem expPoly_no_zeros_witness :
    let c : Fin 2 → ℝ := ![1, 1]
    let lam : Fin 2 → ℝ := ![1, 2]
    listSignChanges (List.ofFn c) = 0 ∧
      (∀ t : ℝ, expPoly c lam t ≠ 0) ∧
      ¬ HasZeroMultiplicityAt (expPoly c lam) 0 1 := by
  intro c lam
  have hsc : listSignChanges (List.ofFn c) = 0 :=
    listSignChanges_eq_zero_of_nonneg fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; fin_cases i <;> norm_num [c]
  have hne : ∀ t : ℝ, expPoly c lam t ≠ 0 :=
    expPoly_ne_zero_of_signChanges_eq_zero ⟨0, by norm_num [c]⟩ hsc
  exact ⟨hsc, hne, by rw [hasZeroMultiplicityAt_one_iff]; exact hne 0⟩

/-- Concrete $2 \times 2$ exponential-kernel determinant positivity witness: for $x = y = (0, 1)$,
the determinant of $(\exp(x_i y_j))$ is strictly positive. -/
private theorem det_exp_mul_two_witness :
    let x : Fin 2 → ℝ := ![0, 1]
    0 < (Matrix.of fun i j : Fin 2 ↦ exp (x i * x j)).det := by
  intro x
  have hx : StrictMono x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
  exact det_exp_mul_pos hx hx

end Witnesses

end PaperLib.Real
