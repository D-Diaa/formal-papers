module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.SharpDyadic1D
public import PaperLib.Analysis.Fourier.DiscreteTorus

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Multi-Dimensional Rectangular Interval Projections and Sharp Littlewood–Paley Equivalence

Lifts the 1D vector-valued Riesz inequality (`ZMod.intervalProj_vector_lp_bound`) and 1D sharp
dyadic Littlewood–Paley equivalence (`ZMod.sharpLittlewoodPaley_upper_bound_1D`,
`ZMod.sharpLittlewoodPaley_lower_bound_1D`) to arbitrary finite dimension $d \in \mathbb{N}$ on
$(\mathbb{Z}/N\mathbb{Z})^d$ (and $(\mathbb{Z}/(2L)\mathbb{Z})^d$ for $L \ge 1$) for arbitrary
complex Hilbert spaces $E$ and all $1 < p < \infty$:

1. **`ZMod.rectIntervalProj`**: recursively iterates `ZMod.intervalProj` across coordinates
   `0, 1, ..., d - 1` on `(Fin d → ZMod N) → E`, with Fourier characterization
   `ZMod.piDFT_rectIntervalProj` on complex-valued functions and scalar homogeneity
   `ZMod.rectIntervalProj_smul`.
2. **`ZMod.rectProj_vector_lp_bound`**: iterating `ZMod.intervalProj_vector_lp_bound` across
   coordinates by Fubini yields the $d$-dimensional vector-valued rectangular Riesz bound with
   constant `(intervalProjConst p) ^ d`.
3. **`ZMod.piSharpDyadicProj` and $d$-dimensional sharp Littlewood–Paley equivalence**:
   iterating the 1D Hilbert-space-valued bounds with fiber `PiLp 2` over the tail dyadic indices
   yields `ZMod.piSharpLittlewoodPaley_upper_bound` with constant `(sharpLPUpperConst p) ^ d` and
   `ZMod.piSharpLittlewoodPaley_lower_bound` with constant `(sharpLPLowerConst p) ^ d`.

## Main declarations

* `ZMod.rectIntervalProj`, `ZMod.rectIntervalProj_zero`, `ZMod.rectIntervalProj_succ`,
  `ZMod.rectIntervalProj_smul`, `ZMod.piDFT_rectIntervalProj`: multi-dimensional rectangular
  frequency projections.
* `ZMod.rectProj_vector_lp_bound`: $d$-dimensional vector-valued rectangular Riesz inequality
  with constant `(intervalProjConst p) ^ d`.
* `ZMod.activeDyadicTuples`, `ZMod.piSharpDyadicProj`, `ZMod.piDFT_piSharpDyadicProj`:
  active multi-dimensional dyadic index tuples and sharp dyadic projections.
* `ZMod.piSharpLittlewoodPaley_upper_bound`, `ZMod.piSharpLittlewoodPaley_lower_bound`:
  two-sided $d$-dimensional sharp dyadic Littlewood–Paley square-function equivalence.
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace ZMod

namespace ZMod

private lemma sum_fin_succ_zmod {N d : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (g : (Fin (d + 1) → ZMod N) → M) :
    ∑ x : Fin (d + 1) → ZMod N, g x =
      ∑ x₀ : ZMod N, ∑ x' : Fin d → ZMod N, g (Fin.cons x₀ x') := by
  have heq : ∑ x : Fin (d + 1) → ZMod N, g x =
      ∑ p : ZMod N × (Fin d → ZMod N), g (Fin.cons p.1 p.2) :=
    Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ZMod N)).symm
      g (fun p ↦ g (Fin.cons p.1 p.2)) fun x ↦ by
        change g x = g (Fin.cons (x 0) (Fin.tail x))
        rw [Fin.cons_self_tail]
  exact heq.trans (Fintype.sum_prod_type _)

private lemma sum_fin_succ_zmod_comm {N d : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (g : (Fin (d + 1) → ZMod N) → M) :
    ∑ x : Fin (d + 1) → ZMod N, g x =
      ∑ x' : Fin d → ZMod N, ∑ x₀ : ZMod N, g (Fin.cons x₀ x') :=
  (sum_fin_succ_zmod g).trans Finset.sum_comm

private lemma rpow_p_bound_iff {p C A B : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ (1 / p) ≤ C * B ^ (1 / p) ↔ A ≤ C ^ p * B := by
  constructor
  · intro h
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA _) h hp.le
    rw [← Real.rpow_mul hA, one_div_mul_cancel hp.ne', Real.rpow_one,
      Real.mul_rpow hC (Real.rpow_nonneg hB _), ← Real.rpow_mul hB,
      one_div_mul_cancel hp.ne', Real.rpow_one] at h1
    exact h1
  · intro h
    have h1 := Real.rpow_le_rpow hA h (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (Real.rpow_nonneg hC p) hB, ← Real.rpow_mul hC,
      mul_one_div_cancel hp.ne', Real.rpow_one] at h1
    exact h1

/-! ### 1. Multi-Dimensional Rectangular Interval Projections -/

section MultiDimRectProj

/-- Multi-dimensional rectangular frequency projection on `(Fin d → ZMod N) → E`, defined
recursively by iterating `ZMod.intervalProj` across coordinates `0, 1, ..., d - 1`. -/
noncomputable def rectIntervalProj (N : ℕ) [NeZero N] :
    ∀ {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E],
      (Fin d → ℕ) → (Fin d → ℕ) → ((Fin d → ZMod N) → E) → (Fin d → ZMod N) → E
  | 0, _, _, _, _, _, f => f
  | _ + 1, _, _, _, a, b, f => fun x ↦
      intervalProj N (a 0) (b 0)
        (fun t ↦ rectIntervalProj N (fun i ↦ a i.succ) (fun i ↦ b i.succ)
          (fun y' ↦ f (Fin.cons t y')) (Fin.tail x))
        (x 0)

theorem rectIntervalProj_zero (N : ℕ) [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (a b : Fin 0 → ℕ) (f : (Fin 0 → ZMod N) → E) :
    rectIntervalProj N a b f = f := by rfl

theorem rectIntervalProj_succ (N : ℕ) [NeZero N] {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (a b : Fin (d + 1) → ℕ) (f : (Fin (d + 1) → ZMod N) → E) (x : Fin (d + 1) → ZMod N) :
    rectIntervalProj N a b f x =
      intervalProj N (a 0) (b 0)
        (fun t ↦ rectIntervalProj N (fun i ↦ a i.succ) (fun i ↦ b i.succ)
          (fun y' ↦ f (Fin.cons t y')) (Fin.tail x))
        (x 0) := by rfl

theorem rectIntervalProj_smul (N : ℕ) [NeZero N] {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (a b : Fin d → ℕ) (c : ℂ) (f : (Fin d → ZMod N) → E) (x : Fin d → ZMod N) :
    rectIntervalProj N a b (fun y ↦ c • f y) x = c • rectIntervalProj N a b f x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [rectIntervalProj_succ, rectIntervalProj_succ]
    have h1 : (fun t ↦ rectIntervalProj N (fun i ↦ a i.succ) (fun i ↦ b i.succ)
        (fun y' ↦ c • f (Fin.cons t y')) (Fin.tail x)) =
        c • (fun t ↦ rectIntervalProj N (fun i ↦ a i.succ) (fun i ↦ b i.succ)
          (fun y' ↦ f (Fin.cons t y')) (Fin.tail x)) := by
      ext t; exact ih (fun i ↦ a i.succ) (fun i ↦ b i.succ) (fun y' ↦ f (Fin.cons t y')) _
    rw [h1]
    have hsm : ∀ (g : ZMod N → E), intervalProj N (a 0) (b 0) (c • g) =
        c • intervalProj N (a 0) (b 0) g := fun g ↦ by
      apply dft.injective; ext k
      rw [dft.map_smul, Pi.smul_apply, dft_intervalProj_apply, dft_intervalProj_apply,
        dft.map_smul, Pi.smul_apply]
      split_ifs <;> simp
    rw [hsm]; rfl

private lemma piDFT_cons_factor {N d : ℕ} [NeZero N] (f : (Fin (d + 1) → ZMod N) → ℂ)
    (m : Fin (d + 1) → ZMod N) :
    piDFT f m =
      𝓕 (fun x₀ : ZMod N ↦ piDFT (fun x' ↦ f (Fin.cons x₀ x')) (Fin.tail m)) (m 0) := by
  rw [piDFT_apply_stdAddChar, ZMod.dft_apply,
    sum_fin_succ_zmod (fun s ↦ stdAddChar (-(m ⬝ᵥ s)) * f s)]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [piDFT_apply_stdAddChar, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  have hdot : m ⬝ᵥ Fin.cons x₀ x' = m 0 * x₀ + Fin.tail m ⬝ᵥ x' := by
    rw [dotProduct, Fin.sum_univ_succ]; rfl
  rw [hdot, neg_add, AddChar.map_add_eq_mul, mul_assoc]
  have hcomm : -(m 0 * x₀) = -(x₀ * m 0) := by ring
  rw [hcomm]

/-- Fourier-domain characterization of `ZMod.rectIntervalProj` on complex-valued signals:
`piDFT (rectIntervalProj N a b f) m` is `piDFT f m` when `∀ i, a i ≤ (m i).val ≤ b i`,
and `0` otherwise. -/
theorem piDFT_rectIntervalProj {N d : ℕ} [NeZero N] (a b : Fin d → ℕ)
    (f : (Fin d → ZMod N) → ℂ) (m : Fin d → ZMod N) :
    piDFT (rectIntervalProj N a b f) m =
      if ∀ i : Fin d, a i ≤ (m i).val ∧ (m i).val ≤ b i then piDFT f m else 0 := by
  induction d with
  | zero => simp [rectIntervalProj_zero]
  | succ d ih =>
    rw [piDFT_cons_factor]
    have hfun : (fun x₀ : ZMod N ↦ piDFT (fun x' ↦ rectIntervalProj N a b f (Fin.cons x₀ x'))
        (Fin.tail m)) =
        intervalProj N (a 0) (b 0)
          (fun t ↦ piDFT (fun y' ↦ rectIntervalProj N (fun i ↦ a i.succ) (fun i ↦ b i.succ)
            (fun z' ↦ f (Fin.cons t z')) y') (Fin.tail m)) := by
      ext x₀
      rw [piDFT_apply_stdAddChar]
      have hlin : ∀ (h : (Fin d → ZMod N) → ZMod N → ℂ),
          (∑ x' : Fin d → ZMod N, stdAddChar (-(Fin.tail m ⬝ᵥ x')) *
            intervalProj N (a 0) (b 0) (h x') x₀) =
          intervalProj N (a 0) (b 0)
            (fun t ↦ ∑ x' : Fin d → ZMod N, stdAddChar (-(Fin.tail m ⬝ᵥ x')) * h x' t) x₀ := by
        intro h
        have hf1 : (fun t ↦ ∑ x' : Fin d → ZMod N, stdAddChar (-(Fin.tail m ⬝ᵥ x')) * h x' t) =
            ∑ x' : Fin d → ZMod N, stdAddChar (-(Fin.tail m ⬝ᵥ x')) • h x' := by
          ext t; simp [Finset.sum_apply]
        have hlin' : intervalProj N (a 0) (b 0)
            (∑ x' : Fin d → ZMod N, stdAddChar (-(Fin.tail m ⬝ᵥ x')) • h x') =
            ∑ x' : Fin d → ZMod N,
              stdAddChar (-(Fin.tail m ⬝ᵥ x')) • intervalProj N (a 0) (b 0) (h x') := by
          apply dft.injective; ext k
          simp only [dft_intervalProj_apply, map_sum, Finset.sum_apply, dft.map_smul, Pi.smul_apply]
          split_ifs <;> simp
        rw [hf1, hlin', Finset.sum_apply]
        exact Finset.sum_congr rfl fun x' _ ↦ rfl
      have harg : ∀ x' : Fin d → ZMod N,
          rectIntervalProj N a b f (Fin.cons x₀ x') =
            intervalProj N (a 0) (b 0)
              (fun t ↦ rectIntervalProj N (fun i ↦ a i.succ) (fun i ↦ b i.succ)
                (fun y' ↦ f (Fin.cons t y')) x') x₀ := fun x' ↦ by
        rw [rectIntervalProj_succ]; simp
      simp_rw [harg]
      rw [hlin (fun x' t ↦ rectIntervalProj N (fun i ↦ a i.succ) (fun i ↦ b i.succ)
        (fun y' ↦ f (Fin.cons t y')) x')]
      congr 1; ext t; rw [piDFT_apply_stdAddChar]
    rw [hfun, dft_intervalProj_apply]
    have hinner : (fun t ↦ piDFT (fun y' ↦ rectIntervalProj N (fun i ↦ a i.succ) (fun i ↦ b i.succ)
          (fun z' ↦ f (Fin.cons t z')) y') (Fin.tail m)) =
        fun t ↦ if ∀ i : Fin d, a i.succ ≤ (m i.succ).val ∧ (m i.succ).val ≤ b i.succ
          then piDFT (fun z' ↦ f (Fin.cons t z')) (Fin.tail m) else 0 := by
      ext t; simpa [Fin.tail] using ih (fun i ↦ a i.succ) (fun i ↦ b i.succ)
        (fun z' ↦ f (Fin.cons t z')) (Fin.tail m)
    rw [hinner]
    by_cases htail : ∀ i : Fin d, a i.succ ≤ (m i.succ).val ∧ (m i.succ).val ≤ b i.succ
    · have hfn' : (fun t : ZMod N ↦
          if ∀ i : Fin d, a i.succ ≤ (m i.succ).val ∧ (m i.succ).val ≤ b i.succ then
            piDFT (fun z' ↦ f (Fin.cons t z')) (Fin.tail m) else 0) =
          fun t : ZMod N ↦ piDFT (fun z' ↦ f (Fin.cons t z')) (Fin.tail m) := by
        ext t; simp [htail]
      rw [hfn']
      by_cases h0 : a 0 ≤ (m 0).val ∧ (m 0).val ≤ b 0
      · have hall : ∀ i : Fin (d + 1), a i ≤ (m i).val ∧ (m i).val ≤ b i :=
          Fin.forall_fin_succ.mpr ⟨h0, htail⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ (h h0).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hall).elim), piDFT_cons_factor]
      · have hnot : ¬ ∀ i : Fin (d + 1), a i ≤ (m i).val ∧ (m i).val ≤ b i :=
          fun h ↦ h0 (h 0)
        simp only [h0, hnot, ↓reduceIte]
    · have hfn' : (fun t : ZMod N ↦
          if ∀ i : Fin d, a i.succ ≤ (m i.succ).val ∧ (m i.succ).val ≤ b i.succ then
            piDFT (fun z' ↦ f (Fin.cons t z')) (Fin.tail m) else 0) = 0 := by
        ext t; simp [htail]
      have hnot : ¬ ∀ i : Fin (d + 1), a i ≤ (m i).val ∧ (m i).val ≤ b i :=
        fun h ↦ htail fun i ↦ h i.succ
      simp only [hfn', map_zero, Pi.zero_apply, ite_self, hnot, ↓reduceIte]

/-- **Multi-dimensional vector-valued Riesz / rectangular interval projection bound**:
for every $d \in \mathbb{N}$, $N \ge 1$, finite index type $\iota$, complex Hilbert space $E$,
family of boxes $\prod_{i=1}^d [a_{k,i}, b_{k,i}] \subseteq [0, N-1]^d$, and $1 < p < \infty$,
$$
  \Bigl(\sum_{x} \Bigl(\sum_{k \in \iota} \|P_{R_k} f_k(x)\|^2\Bigr)^{p/2}\Bigr)^{1/p}
  \le \bigl(\mathrm{intervalProjConst}(p)\bigr)^d
    \Bigl(\sum_{x} \Bigl(\sum_{k \in \iota} \|f_k(x)\|^2\Bigr)^{p/2}\Bigr)^{1/p}.
$$ -/
theorem rectProj_vector_lp_bound {N d : ℕ} [NeZero N] {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℝ} (hp : 1 < p) (a b : ι → Fin d → ℕ)
    (hab : ∀ (k : ι) (i : Fin d), a k i ≤ b k i ∧ b k i < N)
    (f : ι → (Fin d → ZMod N) → E) :
    (∑ x : Fin d → ZMod N, (∑ k : ι,
        ‖rectIntervalProj N (a k) (b k) (f k) x‖ ^ 2) ^ (p / 2)) ^ (1 / p) ≤
      (intervalProjConst p) ^ d *
        (∑ x : Fin d → ZMod N, (∑ k : ι, ‖f k x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC_pos : 0 < intervalProjConst p := intervalProjConst_pos hp
  have hpow : ∀ (d : ℕ) (a b : ι → Fin d → ℕ),
      (∀ (k : ι) (i : Fin d), a k i ≤ b k i ∧ b k i < N) →
      ∀ (f : ι → (Fin d → ZMod N) → E),
      ∑ x : Fin d → ZMod N, (∑ k : ι,
          ‖rectIntervalProj N (a k) (b k) (f k) x‖ ^ 2) ^ (p / 2) ≤
        ((intervalProjConst p) ^ d) ^ p *
          ∑ x : Fin d → ZMod N, (∑ k : ι, ‖f k x‖ ^ 2) ^ (p / 2) := by
    intro d
    induction d with
    | zero => intro a b _ f; simp [rectIntervalProj_zero]
    | succ d ih =>
      intro a b hab f
      let g : ι → ZMod N → (Fin d → ZMod N) → E := fun k t x' ↦
        rectIntervalProj N (fun i ↦ a k i.succ) (fun i ↦ b k i.succ)
          (fun y' ↦ f k (Fin.cons t y')) x'
      have h1 : ∀ x' : Fin d → ZMod N,
          ∑ x₀ : ZMod N, (∑ k : ι,
              ‖rectIntervalProj N (a k) (b k) (f k) (Fin.cons x₀ x')‖ ^ 2) ^ (p / 2) ≤
            (intervalProjConst p) ^ p *
              ∑ x₀ : ZMod N, (∑ k : ι, ‖g k x₀ x'‖ ^ 2) ^ (p / 2) := fun x' ↦ by
        have hstep := intervalProj_vector_lp_bound (N := N) hp (fun k ↦ a k 0) (fun k ↦ b k 0)
          (fun k ↦ hab k 0) (fun k t ↦ g k t x')
        have hnn1 : 0 ≤ ∑ x₀ : ZMod N, (∑ k : ι,
            ‖intervalProj N (a k 0) (b k 0) (fun t ↦ g k t x') x₀‖ ^ 2) ^ (p / 2) :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
        have hnn2 : 0 ≤ ∑ x₀ : ZMod N, (∑ k : ι, ‖g k x₀ x'‖ ^ 2) ^ (p / 2) :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
        have h' := (rpow_p_bound_iff hp0 hC_pos.le hnn1 hnn2).mp hstep
        refine (le_of_eq ?_).trans h'
        exact Finset.sum_congr rfl fun x₀ _ ↦ rfl
      have h2 : ∀ x₀ : ZMod N,
          ∑ x' : Fin d → ZMod N, (∑ k : ι, ‖g k x₀ x'‖ ^ 2) ^ (p / 2) ≤
            ((intervalProjConst p) ^ d) ^ p *
              ∑ x' : Fin d → ZMod N, (∑ k : ι, ‖f k (Fin.cons x₀ x')‖ ^ 2) ^ (p / 2) := fun x₀ ↦
        ih (fun k i ↦ a k i.succ) (fun k i ↦ b k i.succ) (fun k i ↦ hab k i.succ)
          (fun k y' ↦ f k (Fin.cons x₀ y'))
      rw [sum_fin_succ_zmod_comm, sum_fin_succ_zmod]
      calc ∑ x' : Fin d → ZMod N, ∑ x₀ : ZMod N, (∑ k : ι,
              ‖rectIntervalProj N (a k) (b k) (f k) (Fin.cons x₀ x')‖ ^ 2) ^ (p / 2)
        _ ≤ ∑ x' : Fin d → ZMod N, (intervalProjConst p) ^ p *
              ∑ x₀ : ZMod N, (∑ k : ι, ‖g k x₀ x'‖ ^ 2) ^ (p / 2) :=
            Finset.sum_le_sum fun x' _ ↦ h1 x'
        _ = (intervalProjConst p) ^ p *
              ∑ x₀ : ZMod N, ∑ x' : Fin d → ZMod N, (∑ k : ι, ‖g k x₀ x'‖ ^ 2) ^ (p / 2) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (intervalProjConst p) ^ p *
              ∑ x₀ : ZMod N, ((intervalProjConst p) ^ d) ^ p *
                ∑ x' : Fin d → ZMod N, (∑ k : ι, ‖f k (Fin.cons x₀ x')‖ ^ 2) ^ (p / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₀ _ ↦ h2 x₀)
              (Real.rpow_nonneg hC_pos.le _)
        _ = ((intervalProjConst p) ^ (d + 1)) ^ p *
              ∑ x₀ : ZMod N, ∑ x' : Fin d → ZMod N,
                (∑ k : ι, ‖f k (Fin.cons x₀ x')‖ ^ 2) ^ (p / 2) := by
            rw [← Finset.mul_sum, ← mul_assoc, pow_succ',
              Real.mul_rpow hC_pos.le (pow_nonneg hC_pos.le d)]
  have hnn1 : 0 ≤ ∑ x : Fin d → ZMod N, (∑ k : ι,
      ‖rectIntervalProj N (a k) (b k) (f k) x‖ ^ 2) ^ (p / 2) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hnn2 : 0 ≤ ∑ x : Fin d → ZMod N, (∑ k : ι, ‖f k x‖ ^ 2) ^ (p / 2) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  exact (rpow_p_bound_iff hp0 (pow_nonneg hC_pos.le d) hnn1 hnn2).mpr (hpow d a b hab f)

end MultiDimRectProj

/-! ### 2. Multi-Dimensional Sharp Dyadic Littlewood–Paley Equivalence -/

section SharpLPND

/-- The finite set of active multi-dimensional dyadic index tuples
$A_L^d = \{k : \mathrm{Fin}\, d \to \mathbb{Z} \mid \forall i,\; k_i \in A_L\}$. -/
def activeDyadicTuples (d L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ activeDyadicIndices L

/-- Definitional formula for `ZMod.activeDyadicTuples`. -/
theorem activeDyadicTuples_def (d L : ℕ) :
    activeDyadicTuples d L = Fintype.piFinset fun _ : Fin d ↦ activeDyadicIndices L := by rfl

@[simp]
theorem mem_activeDyadicTuples_iff (d L : ℕ) (k : Fin d → ℤ) :
    k ∈ activeDyadicTuples d L ↔ ∀ i : Fin d, k i ∈ activeDyadicIndices L := by
  simp [activeDyadicTuples_def]

theorem activeDyadicTuples_nonempty (d : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (activeDyadicTuples d L).Nonempty :=
  ⟨0, (mem_activeDyadicTuples_iff d L 0).mpr fun _ ↦ zero_mem_activeDyadicIndices hL⟩

/-- Multi-dimensional sharp dyadic Fourier projection onto $\prod_i (D(k_i) \cap I_L)$ on
`(Fin d → ZMod (2 * L)) → E`. Returns `0` if any coordinate $k_i \notin A_L$. -/
noncomputable def piSharpDyadicProj (L : ℕ) [NeZero (2 * L)] {d : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℂ E] (k : Fin d → ℤ) (f : (Fin d → ZMod (2 * L)) → E) :
    (Fin d → ZMod (2 * L)) → E :=
  if k ∈ activeDyadicTuples d L then
    rectIntervalProj (2 * L) (fun i ↦ dyadicBlockLo L (k i)) (fun i ↦ dyadicBlockHi L (k i)) f
  else 0

theorem piSharpDyadicProj_def (L : ℕ) [NeZero (2 * L)] {d : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℂ E] (k : Fin d → ℤ) (f : (Fin d → ZMod (2 * L)) → E) :
    piSharpDyadicProj L k f =
      if k ∈ activeDyadicTuples d L then
        rectIntervalProj (2 * L) (fun i ↦ dyadicBlockLo L (k i)) (fun i ↦ dyadicBlockHi L (k i)) f
      else 0 := by rfl

theorem piDFT_piSharpDyadicProj {L d : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    (k : Fin d → ℤ) (f : (Fin d → ZMod (2 * L)) → ℂ) (m : Fin d → ZMod (2 * L)) :
    piDFT (piSharpDyadicProj L k f) m =
      if ∀ i : Fin d, symmRep L (m i) ∈ dyadicBlock L (k i) then piDFT f m else 0 := by
  rw [piSharpDyadicProj_def]
  by_cases hk : k ∈ activeDyadicTuples d L
  · simp only [hk, ↓reduceIte, piDFT_rectIntervalProj]
    have heq : (∀ i : Fin d, dyadicBlockLo L (k i) ≤ (m i).val ∧
          (m i).val ≤ dyadicBlockHi L (k i)) ↔
        ∀ i : Fin d, symmRep L (m i) ∈ dyadicBlock L (k i) :=
      forall_congr' fun i ↦
        (mem_dyadicBlock_iff_val_mem_Icc hL ((mem_activeDyadicTuples_iff d L k).mp hk i)
          (m i)).symm
    simp only [heq]
  · simp only [hk, ↓reduceIte, piDFT_zero, Pi.zero_apply]
    have hnot : ¬ ∀ i : Fin d, symmRep L (m i) ∈ dyadicBlock L (k i) := fun h ↦ hk <|
      (mem_activeDyadicTuples_iff d L k).mpr fun i ↦
        (mem_activeDyadicIndices_iff L (k i)).mpr ⟨_, h i⟩
    simp [hnot]

private lemma piSharpDyadicProj_cons_eq {L d : ℕ} [NeZero (2 * L)] {E : Type*}
    [AddCommGroup E] [Module ℂ E]
    (k₀ : ℤ) (hk₀ : k₀ ∈ activeDyadicIndices L)
    (k' : Fin d → ℤ) (hk' : k' ∈ activeDyadicTuples d L)
    (f : (Fin (d + 1) → ZMod (2 * L)) → E) (x₀ : ZMod (2 * L)) (x' : Fin d → ZMod (2 * L)) :
    piSharpDyadicProj L (Fin.cons k₀ k') f (Fin.cons x₀ x') =
      sharpDyadicProj L k₀
        (fun t ↦ piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons t y')) x') x₀ := by
  have hk : Fin.cons k₀ k' ∈ activeDyadicTuples (d + 1) L :=
    (mem_activeDyadicTuples_iff (d + 1) L _).mpr
      (Fin.forall_fin_succ.mpr ⟨hk₀, (mem_activeDyadicTuples_iff d L k').mp hk'⟩)
  simp only [piSharpDyadicProj_def, hk, hk', ↓reduceIte, rectIntervalProj_succ,
    sharpDyadicProj_def, hk₀, Fin.cons_zero, Fin.tail_cons]
  rfl

private lemma sharpDyadicProj_piLp_apply {L : ℕ} [NeZero (2 * L)] {α : Type*}
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ℓ : ℤ) (F : ZMod (2 * L) → PiLp 2 (fun _ : α ↦ E)) (x : ZMod (2 * L)) (j : α) :
    (sharpDyadicProj L ℓ F x).ofLp j =
      sharpDyadicProj L ℓ (fun t ↦ (F t).ofLp j) x := by
  rw [sharpDyadicProj_def, sharpDyadicProj_def]
  split_ifs with hℓ
  · suffices hfun : (fun u : ZMod (2 * L) ↦
        (intervalProj (2 * L) (dyadicBlockLo L ℓ) (dyadicBlockHi L ℓ) F u).ofLp j) =
        intervalProj (2 * L) (dyadicBlockLo L ℓ) (dyadicBlockHi L ℓ) (fun t ↦ (F t).ofLp j) by
      exact congrFun hfun x
    apply dft.injective; ext k
    have hcomm : ∀ (g : ZMod (2 * L) → PiLp 2 (fun _ : α ↦ E)),
        𝓕 (fun u ↦ (g u).ofLp j) k = (𝓕 g k).ofLp j := fun g ↦ by
      rw [ZMod.dft_apply, ZMod.dft_apply, WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun u _ ↦ rfl
    rw [hcomm, dft_intervalProj_apply, dft_intervalProj_apply, hcomm]
    split_ifs
    · rfl
    · exact rfl
  · rfl

private lemma sum_activeDyadicTuples_succ {d L : ℕ} {M : Type*} [AddCommMonoid M]
    (g : (Fin (d + 1) → ℤ) → M) :
    ∑ k ∈ activeDyadicTuples (d + 1) L, g k =
      ∑ k₀ ∈ activeDyadicIndices L, ∑ k' ∈ activeDyadicTuples d L, g (Fin.cons k₀ k') := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun k _ ↦ (k 0, Fin.tail k)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_activeDyadicTuples_iff] at hk
    exact Finset.mem_product.mpr ⟨hk 0, (mem_activeDyadicTuples_iff d L _).mpr fun i ↦ hk i.succ⟩
  · intro a _ b _ h
    have h0 : a 0 = b 0 := congrArg Prod.fst h
    have ht : Fin.tail a = Fin.tail b := congrArg Prod.snd h
    exact funext (Fin.forall_fin_succ.mpr ⟨h0, fun i ↦ congrFun ht i⟩)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h0, ht⟩
    refine ⟨Fin.cons p.1 p.2, (mem_activeDyadicTuples_iff (d + 1) L _).mpr ?_, by simp⟩
    exact Fin.forall_fin_succ.mpr ⟨h0, (mem_activeDyadicTuples_iff d L _).mp ht⟩
  · intro k _; simp

private lemma sum_piSharpDyadicProj_succ_sq {d L : ℕ} [NeZero (2 * L)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : (Fin (d + 1) → ZMod (2 * L)) → E) (x₀ : ZMod (2 * L)) (x' : Fin d → ZMod (2 * L)) :
    ∑ k ∈ activeDyadicTuples (d + 1) L,
      ‖piSharpDyadicProj L k f (Fin.cons x₀ x')‖ ^ 2 =
    ∑ k₀ ∈ activeDyadicIndices L,
      ‖sharpDyadicProj L k₀ (fun t ↦ WithLp.toLp 2 (fun k' : {k' // k' ∈ activeDyadicTuples d L} ↦
        piSharpDyadicProj L k'.val (fun y' ↦ f (Fin.cons t y')) x')) x₀‖ ^ 2 := by
  rw [sum_activeDyadicTuples_succ]
  refine Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
  let α := {k' : Fin d → ℤ // k' ∈ activeDyadicTuples d L}
  let F : ZMod (2 * L) → PiLp 2 (fun _ : α ↦ E) := fun t ↦
    WithLp.toLp 2 fun k' : α ↦ piSharpDyadicProj L k'.val (fun y' ↦ f (Fin.cons t y')) x'
  change ∑ k' ∈ activeDyadicTuples d L,
      ‖piSharpDyadicProj L (Fin.cons k₀ k') f (Fin.cons x₀ x')‖ ^ 2 =
    ‖sharpDyadicProj L k₀ F x₀‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : α ↦ E)]
  have hcoord : ∀ k' : α,
      ‖(sharpDyadicProj L k₀ F x₀).ofLp k'‖ ^ 2 =
        ‖sharpDyadicProj L k₀ (fun t ↦
          piSharpDyadicProj L k'.val (fun y' ↦ f (Fin.cons t y')) x') x₀‖ ^ 2 := fun k' ↦ by
    rw [sharpDyadicProj_piLp_apply]
  simp_rw [hcoord]
  rw [Finset.sum_coe_sort (activeDyadicTuples d L)
    (fun k' ↦ ‖sharpDyadicProj L k₀ (fun t ↦
      piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons t y')) x') x₀‖ ^ 2)]
  exact Finset.sum_congr rfl fun k' hk' ↦ by rw [piSharpDyadicProj_cons_eq k₀ hk₀ k' hk' f x₀ x']

private lemma piSharpLittlewoodPaley_upper_pow {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    {p : ℝ} (hp : 1 < p) :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (f : (Fin d → ZMod (2 * L)) → E),
      ∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
          ‖piSharpDyadicProj L k f x‖ ^ 2) ^ (p / 2) ≤
        ((sharpLPUpperConst p) ^ d) ^ p * ∑ x : Fin d → ZMod (2 * L), ‖f x‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC_pos : 0 < sharpLPUpperConst p := sharpLPUpperConst_pos hp
  induction d with
  | zero =>
    intro E _ _ _ f
    have hA : activeDyadicTuples 0 L = {Fin.elim0} := by
      ext k; simp only [mem_activeDyadicTuples_iff, Finset.mem_singleton, true_iff,
        IsEmpty.forall_iff]; exact Subsingleton.elim _ _
    rw [hA, pow_zero, Real.one_rpow, one_mul]
    refine le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    have hmem : Fin.elim0 ∈ activeDyadicTuples 0 L :=
      (mem_activeDyadicTuples_iff 0 L _).mpr fun i ↦ i.elim0
    simp only [Finset.sum_singleton, piSharpDyadicProj_def, hmem, ↓reduceIte, rectIntervalProj_zero]
    rw [← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  | succ d ih =>
    intro E _ _ _ f
    let α := {k' : Fin d → ℤ // k' ∈ activeDyadicTuples d L}
    let F : (Fin d → ZMod (2 * L)) → ZMod (2 * L) → PiLp 2 (fun _ : α ↦ E) := fun x' t ↦
      WithLp.toLp 2 fun k' : α ↦ piSharpDyadicProj L k'.val (fun y' ↦ f (Fin.cons t y')) x'
    have hF_norm : ∀ x' x₀, ‖F x' x₀‖ ^ p =
        (∑ k' ∈ activeDyadicTuples d L,
          ‖piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons x₀ y')) x'‖ ^ 2) ^ (p / 2) := fun x' x₀ ↦ by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_div_mul_eq_div]
      congr 1
      exact Finset.sum_coe_sort (activeDyadicTuples d L)
        (fun k' ↦ ‖piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons x₀ y')) x'‖ ^ 2)
    have hstep : ∀ x' : Fin d → ZMod (2 * L),
        ∑ x₀ : ZMod (2 * L), (∑ k ∈ activeDyadicTuples (d + 1) L,
            ‖piSharpDyadicProj L k f (Fin.cons x₀ x')‖ ^ 2) ^ (p / 2) ≤
          (sharpLPUpperConst p) ^ p *
            ∑ x₀ : ZMod (2 * L), (∑ k' ∈ activeDyadicTuples d L,
              ‖piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons x₀ y')) x'‖ ^ 2) ^ (p / 2) :=
      fun x' ↦ by
      have h1d := sharpLittlewoodPaley_upper_bound_1D hL hp (F x')
      have hnn1 : 0 ≤ ∑ x₀ : ZMod (2 * L), (∑ k₀ ∈ activeDyadicIndices L,
          ‖sharpDyadicProj L k₀ (F x') x₀‖ ^ 2) ^ (p / 2) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
      have hnn2 : 0 ≤ ∑ x₀ : ZMod (2 * L), ‖F x' x₀‖ ^ p :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have h1d' := (rpow_p_bound_iff hp0 hC_pos.le hnn1 hnn2).mp h1d
      simp_rw [hF_norm] at h1d'
      refine (le_of_eq (Finset.sum_congr rfl fun x₀ _ ↦ ?_)).trans h1d'
      rw [sum_piSharpDyadicProj_succ_sq f x₀ x']
    rw [sum_fin_succ_zmod_comm, sum_fin_succ_zmod]
    calc ∑ x' : Fin d → ZMod (2 * L), ∑ x₀ : ZMod (2 * L),
            (∑ k ∈ activeDyadicTuples (d + 1) L,
              ‖piSharpDyadicProj L k f (Fin.cons x₀ x')‖ ^ 2) ^ (p / 2)
      _ ≤ ∑ x' : Fin d → ZMod (2 * L), (sharpLPUpperConst p) ^ p *
            ∑ x₀ : ZMod (2 * L), (∑ k' ∈ activeDyadicTuples d L,
              ‖piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons x₀ y')) x'‖ ^ 2) ^ (p / 2) :=
          Finset.sum_le_sum fun x' _ ↦ hstep x'
      _ = (sharpLPUpperConst p) ^ p *
            ∑ x₀ : ZMod (2 * L), ∑ x' : Fin d → ZMod (2 * L), (∑ k' ∈ activeDyadicTuples d L,
              ‖piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons x₀ y')) x'‖ ^ 2) ^ (p / 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (sharpLPUpperConst p) ^ p *
            ∑ x₀ : ZMod (2 * L), ((sharpLPUpperConst p) ^ d) ^ p *
              ∑ x' : Fin d → ZMod (2 * L), ‖f (Fin.cons x₀ x')‖ ^ p :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x₀ _ ↦ ih (fun y' ↦ f (Fin.cons x₀ y')))
            (Real.rpow_nonneg hC_pos.le _)
      _ = ((sharpLPUpperConst p) ^ (d + 1)) ^ p *
            ∑ x₀ : ZMod (2 * L), ∑ x' : Fin d → ZMod (2 * L), ‖f (Fin.cons x₀ x')‖ ^ p := by
          rw [← Finset.mul_sum, ← mul_assoc, pow_succ',
            Real.mul_rpow hC_pos.le (pow_nonneg hC_pos.le d)]

/-- **$d$-dimensional sharp dyadic Littlewood–Paley upper bound** on `Fin d → ZMod (2 * L)`
for arbitrary complex Hilbert spaces $E$ and all $1 < p < \infty$:
$$
  \Bigl(\sum_x \Bigl(\sum_{k \in A_L^d} \|P_k f(x)\|^2\Bigr)^{p/2}\Bigr)^{1/p}
  \le \bigl(\mathrm{sharpLPUpperConst}(p)\bigr)^d \Bigl(\sum_x \|f(x)\|^p\Bigr)^{1/p}.
$$ -/
theorem piSharpLittlewoodPaley_upper_bound {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℝ} (hp : 1 < p) (f : (Fin d → ZMod (2 * L)) → E) :
    (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
        ‖piSharpDyadicProj L k f x‖ ^ 2) ^ (p / 2)) ^ (1 / p) ≤
      (sharpLPUpperConst p) ^ d * (∑ x : Fin d → ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC_pos : 0 < sharpLPUpperConst p := sharpLPUpperConst_pos hp
  have hnn1 : 0 ≤ ∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
      ‖piSharpDyadicProj L k f x‖ ^ 2) ^ (p / 2) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hnn2 : 0 ≤ ∑ x : Fin d → ZMod (2 * L), ‖f x‖ ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  exact (rpow_p_bound_iff hp0 (pow_nonneg hC_pos.le d) hnn1 hnn2).mpr
    (piSharpLittlewoodPaley_upper_pow hL hp f)

private lemma piSharpLittlewoodPaley_lower_pow {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    {p : ℝ} (hp : 1 < p) :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (f : (Fin d → ZMod (2 * L)) → E),
      ∑ x : Fin d → ZMod (2 * L), ‖f x‖ ^ p ≤
        ((sharpLPLowerConst p) ^ d) ^ p *
          ∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
            ‖piSharpDyadicProj L k f x‖ ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC_pos : 0 < sharpLPLowerConst p := sharpLPLowerConst_pos hp
  induction d with
  | zero =>
    intro E _ _ _ f
    have hA : activeDyadicTuples 0 L = {Fin.elim0} := by
      ext k; simp only [mem_activeDyadicTuples_iff, Finset.mem_singleton, true_iff,
        IsEmpty.forall_iff]; exact Subsingleton.elim _ _
    rw [hA, pow_zero, Real.one_rpow, one_mul]
    refine le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    have hmem : Fin.elim0 ∈ activeDyadicTuples 0 L :=
      (mem_activeDyadicTuples_iff 0 L _).mpr fun i ↦ i.elim0
    simp only [Finset.sum_singleton, piSharpDyadicProj_def, hmem, ↓reduceIte, rectIntervalProj_zero]
    rw [← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  | succ d ih =>
    intro E _ _ _ f
    let α := {k' : Fin d → ℤ // k' ∈ activeDyadicTuples d L}
    let F : (Fin d → ZMod (2 * L)) → ZMod (2 * L) → PiLp 2 (fun _ : α ↦ E) := fun x' t ↦
      WithLp.toLp 2 fun k' : α ↦ piSharpDyadicProj L k'.val (fun y' ↦ f (Fin.cons t y')) x'
    have hF_norm : ∀ x' x₀, ‖F x' x₀‖ ^ p =
        (∑ k' ∈ activeDyadicTuples d L,
          ‖piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons x₀ y')) x'‖ ^ 2) ^ (p / 2) := fun x' x₀ ↦ by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_div_mul_eq_div]
      congr 1
      exact Finset.sum_coe_sort (activeDyadicTuples d L)
        (fun k' ↦ ‖piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons x₀ y')) x'‖ ^ 2)
    have hstep : ∀ x' : Fin d → ZMod (2 * L),
        ∑ x₀ : ZMod (2 * L), (∑ k' ∈ activeDyadicTuples d L,
            ‖piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons x₀ y')) x'‖ ^ 2) ^ (p / 2) ≤
          (sharpLPLowerConst p) ^ p *
            ∑ x₀ : ZMod (2 * L), (∑ k ∈ activeDyadicTuples (d + 1) L,
              ‖piSharpDyadicProj L k f (Fin.cons x₀ x')‖ ^ 2) ^ (p / 2) := fun x' ↦ by
      have h1d := sharpLittlewoodPaley_lower_bound_1D hL hp (F x')
      have hnn1 : 0 ≤ ∑ x₀ : ZMod (2 * L), ‖F x' x₀‖ ^ p :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hnn2 : 0 ≤ ∑ x₀ : ZMod (2 * L), (∑ k₀ ∈ activeDyadicIndices L,
          ‖sharpDyadicProj L k₀ (F x') x₀‖ ^ 2) ^ (p / 2) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
      have h1d' := (rpow_p_bound_iff hp0 hC_pos.le hnn1 hnn2).mp h1d
      simp_rw [hF_norm] at h1d'
      refine h1d'.trans_eq (congrArg _ (Finset.sum_congr rfl fun x₀ _ ↦ ?_))
      rw [sum_piSharpDyadicProj_succ_sq f x₀ x']
    rw [sum_fin_succ_zmod, sum_fin_succ_zmod_comm]
    calc ∑ x₀ : ZMod (2 * L), ∑ x' : Fin d → ZMod (2 * L), ‖f (Fin.cons x₀ x')‖ ^ p
      _ ≤ ∑ x₀ : ZMod (2 * L), ((sharpLPLowerConst p) ^ d) ^ p *
            ∑ x' : Fin d → ZMod (2 * L), (∑ k' ∈ activeDyadicTuples d L,
              ‖piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons x₀ y')) x'‖ ^ 2) ^ (p / 2) :=
          Finset.sum_le_sum fun x₀ _ ↦ ih (fun y' ↦ f (Fin.cons x₀ y'))
      _ = ((sharpLPLowerConst p) ^ d) ^ p *
            ∑ x' : Fin d → ZMod (2 * L), ∑ x₀ : ZMod (2 * L), (∑ k' ∈ activeDyadicTuples d L,
              ‖piSharpDyadicProj L k' (fun y' ↦ f (Fin.cons x₀ y')) x'‖ ^ 2) ^ (p / 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ((sharpLPLowerConst p) ^ d) ^ p *
            ∑ x' : Fin d → ZMod (2 * L), (sharpLPLowerConst p) ^ p *
              ∑ x₀ : ZMod (2 * L), (∑ k ∈ activeDyadicTuples (d + 1) L,
                ‖piSharpDyadicProj L k f (Fin.cons x₀ x')‖ ^ 2) ^ (p / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ ↦ hstep x')
            (Real.rpow_nonneg (pow_nonneg hC_pos.le d) _)
      _ = ((sharpLPLowerConst p) ^ (d + 1)) ^ p *
            ∑ x' : Fin d → ZMod (2 * L), ∑ x₀ : ZMod (2 * L),
              (∑ k ∈ activeDyadicTuples (d + 1) L,
                ‖piSharpDyadicProj L k f (Fin.cons x₀ x')‖ ^ 2) ^ (p / 2) := by
          rw [← Finset.mul_sum, ← mul_assoc, pow_succ,
            Real.mul_rpow (pow_nonneg hC_pos.le d) hC_pos.le]

/-- **$d$-dimensional sharp dyadic Littlewood–Paley lower bound** on `Fin d → ZMod (2 * L)`
for arbitrary complex Hilbert spaces $E$ and all $1 < p < \infty$:
$$
  \Bigl(\sum_x \|f(x)\|^p\Bigr)^{1/p}
  \le \bigl(\mathrm{sharpLPLowerConst}(p)\bigr)^d
    \Bigl(\sum_x \Bigl(\sum_{k \in A_L^d} \|P_k f(x)\|^2\Bigr)^{p/2}\Bigr)^{1/p}.
$$ -/
theorem piSharpLittlewoodPaley_lower_bound {d L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℝ} (hp : 1 < p) (f : (Fin d → ZMod (2 * L)) → E) :
    (∑ x : Fin d → ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / p) ≤
      (sharpLPLowerConst p) ^ d *
        (∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
          ‖piSharpDyadicProj L k f x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC_pos : 0 < sharpLPLowerConst p := sharpLPLowerConst_pos hp
  have hnn1 : 0 ≤ ∑ x : Fin d → ZMod (2 * L), ‖f x‖ ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hnn2 : 0 ≤ ∑ x : Fin d → ZMod (2 * L), (∑ k ∈ activeDyadicTuples d L,
      ‖piSharpDyadicProj L k f x‖ ^ 2) ^ (p / 2) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  exact (rpow_p_bound_iff hp0 (pow_nonneg hC_pos.le d) hnn1 hnn2).mpr
    (piSharpLittlewoodPaley_lower_pow hL hp f)

end SharpLPND

end ZMod
