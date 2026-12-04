module

public import PaperLib.Analysis.Spectral.JacobiOperator.Transfer

/-!
# Three-Block Gordon Structure and Absence of Point Spectrum

Gordon's three-block periodicity criterion excluding $\ell^2(\mathbb{Z}; \mathbb{C})$
eigenvectors for discrete Schrödinger operators $H_V = J_{\mathbf{1}, V}$: the three-block Gordon
predicate `HasThreeBlockGordon`, its functorial stability under post-composition and sequential
scale characterization, the $\mathrm{SL}(2, \mathbb{C})$ transfer-matrix and $2 \times 2$
Cayley–Hamilton amplitude bound proving vanishing of every $\ell^2(\mathbb{Z}; \mathbb{C})$
formal solution of $\tau_{\mathbf{1}, V} u = z u$, absence of eigenvalues of
`discreteSchrodinger V`, and positive (free discrete Laplacian) and sharpness (single-site
impurity) witnesses.

## Main declarations

- `HasThreeBlockGordon`, `hasThreeBlockGordon_def`, `hasThreeBlockGordon_iff`,
  `HasThreeBlockGordon.comp`, `hasThreeBlockGordon_iff_forall_exists`: three-block Gordon predicate
  on $\mathbb{Z}$-indexed sequences, post-composition preservation, and sequential period-scale
  characterization.
- `formalDiff_eq_zero_of_hasThreeBlockGordon_of_memℓp`,
  `eq_zero_of_discreteSchrodinger_eq_smul_of_hasThreeBlockGordon`,
  `not_hasEigenvalue_discreteSchrodinger_of_hasThreeBlockGordon`: Gordon's absence-of-point-spectrum
  theorems for formal $\ell^2(\mathbb{Z}; \mathbb{C})$ solutions and bounded discrete Schrödinger
  operators `discreteSchrodinger V`.
- `hasThreeBlockGordon_const`, `hasThreeBlockGordon_zero`,
  `not_hasEigenvalue_discreteSchrodinger_zero`: positive witness for constant potentials and the
  free discrete Laplacian `discreteSchrodinger 0`.
- `singleSiteImpurityPotential`, `singleSiteImpurityEigenvec`,
  `not_hasThreeBlockGordon_singleSiteImpurityPotential`,
  `discreteSchrodinger_singleSiteImpurityPotential_eigenvec`,
  `hasEigenvalue_discreteSchrodinger_singleSiteImpurityPotential`: sharpness counterexample via the
  single-site impurity potential $V = \frac{3}{2} \delta_0$, which admits an exponentially decaying
  $\ell^2$ eigenvector with eigenvalue $5/2$.
-/

public section

noncomputable section

open Filter
open scoped ENNReal Topology

namespace JacobiOperator

/-! ### Three-Block Gordon Structure -/

/-- A two-sided sequence $x : \mathbb{Z} \to A$ satisfies the *three-block Gordon condition* if
there exists a sequence of period scales $q_k \to \infty$ such that for every $k \in \mathbb{N}$
and every $-q_k < i \le 0$, $x_i = x_{i - q_k}$ and $x_i = x_{i + q_k}$. -/
def HasThreeBlockGordon {A : Type*} (x : ℤ → A) : Prop :=
  ∃ q : ℕ → ℕ, Filter.Tendsto q Filter.atTop Filter.atTop ∧
    ∀ k : ℕ, ∀ i : ℤ, -(q k : ℤ) < i → i ≤ 0 →
      x i = x (i - (q k : ℤ)) ∧ x i = x (i + (q k : ℤ))

/-- Definitional equality for `HasThreeBlockGordon`. -/
lemma hasThreeBlockGordon_def {A : Type*} (x : ℤ → A) :
    HasThreeBlockGordon x =
      (∃ q : ℕ → ℕ, Filter.Tendsto q Filter.atTop Filter.atTop ∧
        ∀ k : ℕ, ∀ i : ℤ, -(q k : ℤ) < i → i ≤ 0 →
          x i = x (i - (q k : ℤ)) ∧ x i = x (i + (q k : ℤ))) := by rfl

/-- Unfolded characterization of `HasThreeBlockGordon x`. -/
@[simp, grind =]
lemma hasThreeBlockGordon_iff {A : Type*} {x : ℤ → A} :
    HasThreeBlockGordon x ↔
      ∃ q : ℕ → ℕ, Filter.Tendsto q Filter.atTop Filter.atTop ∧
        ∀ k : ℕ, ∀ i : ℤ, -(q k : ℤ) < i → i ≤ 0 →
          x i = x (i - (q k : ℤ)) ∧ x i = x (i + (q k : ℤ)) := Iff.rfl

/-- Post-composition by any map `f : A → B` preserves `HasThreeBlockGordon`. -/
theorem HasThreeBlockGordon.comp {A B : Type*} {x : ℤ → A}
    (hx : HasThreeBlockGordon x) (f : A → B) : HasThreeBlockGordon (f ∘ x) := by
  obtain ⟨q, hq_lim, hq_per⟩ := hasThreeBlockGordon_iff.mp hx
  refine hasThreeBlockGordon_iff.mpr ⟨q, hq_lim, fun k i hlo hhi ↦ ?_⟩
  obtain ⟨hl, hr⟩ := hq_per k i hlo hhi
  exact ⟨congrArg f hl, congrArg f hr⟩

/-- Sequential characterization of `HasThreeBlockGordon x` in terms of arbitrarily large positive
three-block period scales. -/
theorem hasThreeBlockGordon_iff_forall_exists {A : Type*} (x : ℤ → A) :
    HasThreeBlockGordon x ↔
      ∀ M : ℕ, ∃ q : ℕ, M ≤ q ∧ 1 ≤ q ∧
        ∀ i : ℤ, -(q : ℤ) < i → i ≤ 0 → x i = x (i - (q : ℤ)) ∧ x i = x (i + (q : ℤ)) := by
  constructor
  · intro hx M
    obtain ⟨q, hq_lim, hq_per⟩ := hasThreeBlockGordon_iff.mp hx
    obtain ⟨k, hk⟩ := (hq_lim.eventually (eventually_ge_atTop (max M 1))).exists
    exact ⟨q k, (le_max_left M 1).trans hk, (le_max_right M 1).trans hk, hq_per k⟩
  · intro hall
    choose q hq_ge _ hq_per using hall
    refine hasThreeBlockGordon_iff.mpr ⟨q, ?_, hq_per⟩
    exact tendsto_atTop_mono hq_ge tendsto_id

/-! ### Three-Block Gordon Lemma and Absence of Point Spectrum -/

private lemma int_two_step_induction {P : ℤ → Prop} (h0 : P 0) (h1 : P 1)
    (hfwd : ∀ n : ℤ, P (n - 1) → P n → P (n + 1))
    (hbwd : ∀ n : ℤ, P n → P (n + 1) → P (n - 1)) (n : ℤ) : P n := by
  have hnat : ∀ k : ℕ, P k ∧ P ((k : ℤ) + 1) := fun k ↦ by
    induction k with
    | zero => simpa using ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨by simpa [Nat.cast_add, Nat.cast_one] using ih.2, ?_⟩
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        hfwd ((k : ℤ) + 1) (by simpa using ih.1) ih.2
  have hneg : ∀ k : ℕ, P (-(k : ℤ)) ∧ P (1 - (k : ℤ)) := fun k ↦ by
    induction k with
    | zero => simpa using ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨?_, by simpa [Nat.cast_add, Nat.cast_one, sub_eq_add_neg, add_comm] using ih.1⟩
      have hstep := hbwd (-(k : ℤ)) ih.1 (by simpa [sub_eq_add_neg, add_comm] using ih.2)
      simpa [Nat.cast_add, Nat.cast_one, sub_eq_add_neg, add_comm, add_left_comm] using hstep
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact (hnat k).1
  · exact (hneg k).1

private lemma eq_zero_of_formalDiff_one_eq_of_zero_one {V : ℤ → ℝ} {u : ℤ → ℂ} {z : ℂ}
    (hsol : ∀ n : ℤ, formalDiff 1 V u n = z * u n) (h0 : u 0 = 0) (h1 : u 1 = 0) :
    ∀ n : ℤ, u n = 0 :=
  int_two_step_induction h0 h1
    (fun m hmm1 hm ↦ by
      have h := hsol m
      simpa [formalDiff_apply, hmm1, hm] using h)
    (fun m hm hmp1 ↦ by
      have h := hsol m
      simpa [formalDiff_apply, hm, hmp1] using h)

private lemma cayley_hamilton_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det = 1) :
    A ^ 2 + 1 = A.trace • A := by
  ext i j
  rw [Matrix.det_fin_two] at hdet
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma det_transferProd_one (b : ℤ → ℝ) (z : ℂ) (N : ℕ) :
    (transferProd 1 b z N).det = 1 := by
  induction N with
  | zero => simp [transferProd_zero]
  | succ k ih => rw [transferProd_succ, Matrix.det_mul, det_transferStep b one_ne_zero, ih, mul_one]

private lemma transferStep_one_congr {b₁ b₂ : ℤ → ℝ} {z : ℂ} {n₁ n₂ : ℤ}
    (hb : b₁ n₁ = b₂ n₂) : transferStep 1 b₁ z n₁ = transferStep 1 b₂ z n₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb]

private lemma transferProd_one_congr {b₁ b₂ : ℤ → ℝ} (z : ℂ) (N : ℕ)
    (hb : ∀ j : ℕ, j < N → b₁ (j : ℤ) = b₂ (j : ℤ)) :
    transferProd 1 b₁ z N = transferProd 1 b₂ z N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [transferProd_succ, transferProd_succ, ih fun j hj ↦ hb j (Nat.lt_succ_of_lt hj),
      transferStep_one_congr (hb k (Nat.lt_succ_self k))]

private lemma transferProd_shift_mulVec {V : ℤ → ℝ} {u : ℤ → ℂ} {z : ℂ}
    (hsol : ∀ n : ℤ, formalDiff 1 V u n = z * u n) (m : ℤ) (N : ℕ) :
    (transferProd 1 (fun j : ℤ ↦ V (m + j)) z N).mulVec ![u m, u (m - 1)] =
      ![u (m + (N : ℤ)), u (m + (N : ℤ) - 1)] := by
  have hstep : ∀ n : ℤ, ![u (n + 1), u n] = (transferStep 1 V z n).mulVec ![u n, u (n - 1)] :=
    fun n ↦ by
      have h := (formalDiff_eq_iff_transferStep (a := (1 : ℤ → ℝ))
        V (fun _ ↦ one_ne_zero) u z).mp hsol n
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul] at h
      exact h
  induction N with
  | zero => simp
  | succ k ih =>
    have heq :
        transferStep 1 (fun j : ℤ ↦ V (m + j)) z (k : ℤ) = transferStep 1 V z (m + (k : ℤ)) :=
      transferStep_one_congr rfl
    rw [transferProd_succ, ← Matrix.mulVec_mulVec, ih, heq, ← hstep (m + (k : ℤ))]
    ext i
    fin_cases i
    · dsimp; congr 1; ring
    · dsimp; congr 1; ring

private lemma gordon_block_bound {V : ℤ → ℝ} {u : ℤ → ℂ} {z : ℂ}
    (hsol : ∀ n : ℤ, formalDiff 1 V u n = z * u n) {q : ℕ}
    (hper : ∀ i : ℤ, -(q : ℤ) < i → i ≤ 0 → V i = V (i - (q : ℤ)) ∧ V i = V (i + (q : ℤ))) :
    max ‖u 1‖ ‖u 0‖ ≤
      max ‖u ((q : ℤ) + 1)‖ ‖u (q : ℤ)‖ +
        max ‖u (-(q : ℤ) + 1)‖ ‖u (-(q : ℤ))‖ +
        max ‖u (-2 * (q : ℤ) + 1)‖ ‖u (-2 * (q : ℤ))‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := transferProd 1 (fun j : ℤ ↦ V (-(q : ℤ) + 1 + j)) z q
  have hA_left : transferProd 1 (fun j : ℤ ↦ V (-2 * (q : ℤ) + 1 + j)) z q = A :=
    transferProd_one_congr z q fun j hj ↦ by
      have hl := (hper (-(q : ℤ) + 1 + (j : ℤ)) (by omega) (by omega)).1
      have hidx : -(q : ℤ) + 1 + (j : ℤ) - (q : ℤ) = -2 * (q : ℤ) + 1 + (j : ℤ) := by ring
      simpa [hidx] using hl.symm
  have hA_right : transferProd 1 (fun j : ℤ ↦ V (1 + j)) z q = A :=
    transferProd_one_congr z q fun j hj ↦ by
      have hr := (hper (-(q : ℤ) + 1 + (j : ℤ)) (by omega) (by omega)).2
      have hidx : -(q : ℤ) + 1 + (j : ℤ) + (q : ℤ) = 1 + (j : ℤ) := by ring
      simpa [hidx] using hr.symm
  let w₀ : Fin 2 → ℂ := ![u (-2 * (q : ℤ) + 1), u (-2 * (q : ℤ))]
  let w₁ : Fin 2 → ℂ := ![u (-(q : ℤ) + 1), u (-(q : ℤ))]
  let w₂ : Fin 2 → ℂ := ![u 1, u 0]
  let w₃ : Fin 2 → ℂ := ![u ((q : ℤ) + 1), u (q : ℤ)]
  have hw₀₁ : A.mulVec w₀ = w₁ := by
    have hm := transferProd_shift_mulVec hsol (-2 * (q : ℤ) + 1) q
    rw [hA_left] at hm
    have harg : ![u (-2 * (q : ℤ) + 1), u (-2 * (q : ℤ) + 1 - 1)] = w₀ := by
      ext i
      fin_cases i
      · rfl
      · dsimp [w₀]; congr 1; ring
    rw [harg] at hm
    rw [hm]
    ext i
    fin_cases i <;> (dsimp [w₁]; congr 1; ring)
  have hw₁₂ : A.mulVec w₁ = w₂ := by
    have hm := transferProd_shift_mulVec hsol (-(q : ℤ) + 1) q
    have harg : ![u (-(q : ℤ) + 1), u (-(q : ℤ) + 1 - 1)] = w₁ := by
      ext i
      fin_cases i
      · rfl
      · dsimp [w₁]; congr 1; ring
    rw [harg] at hm
    rw [hm]
    ext i
    fin_cases i <;> (dsimp [w₂]; congr 1; ring)
  have hw₂₃ : A.mulVec w₂ = w₃ := by
    have hm := transferProd_shift_mulVec hsol 1 q
    rw [hA_right] at hm
    have harg : ![u (1 : ℤ), u ((1 : ℤ) - 1)] = w₂ := by
      ext i; fin_cases i <;> rfl
    rw [harg] at hm
    rw [hm]
    ext i
    fin_cases i <;> (dsimp [w₃]; congr 1; ring)
  have hCH : A ^ 2 + 1 = A.trace • A := cayley_hamilton_fin_two A (det_transferProd_one _ z q)
  have hrel₀ : w₂ + w₀ = A.trace • w₁ := by
    calc w₂ + w₀ = A.mulVec (A.mulVec w₀) + (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec w₀ := by
          rw [hw₀₁, hw₁₂, Matrix.one_mulVec]
      _ = (A ^ 2 + 1).mulVec w₀ := by rw [Matrix.add_mulVec, pow_two, Matrix.mulVec_mulVec]
      _ = (A.trace • A).mulVec w₀ := by rw [hCH]
      _ = A.trace • w₁ := by rw [Matrix.smul_mulVec, hw₀₁]
  have hrel₁ : w₃ + w₁ = A.trace • w₂ := by
    calc w₃ + w₁ = A.mulVec (A.mulVec w₁) + (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec w₁ := by
          rw [hw₁₂, hw₂₃, Matrix.one_mulVec]
      _ = (A ^ 2 + 1).mulVec w₁ := by rw [Matrix.add_mulVec, pow_two, Matrix.mulVec_mulVec]
      _ = (A.trace • A).mulVec w₁ := by rw [hCH]
      _ = A.trace • w₂ := by rw [Matrix.smul_mulVec, hw₁₂]
  have hw₂_norm : ∀ i : Fin 2, ‖w₂ i‖ ≤
      max ‖w₃ 0‖ ‖w₃ 1‖ + max ‖w₁ 0‖ ‖w₁ 1‖ + max ‖w₀ 0‖ ‖w₀ 1‖ := fun i ↦ by
    have hle_max : ∀ (v : Fin 2 → ℂ), ‖v i‖ ≤ max ‖v 0‖ ‖v 1‖ := fun v ↦ by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    by_cases htr : ‖A.trace‖ ≤ 1
    · have hi : w₂ i = A.trace * w₁ i - w₀ i := eq_sub_of_add_eq (congrFun hrel₀ i)
      have hmul : ‖A.trace‖ * ‖w₁ i‖ ≤ 1 * ‖w₁ i‖ :=
        mul_le_mul_of_nonneg_right htr (norm_nonneg _)
      calc ‖w₂ i‖ = ‖A.trace * w₁ i - w₀ i‖ := by rw [hi]
        _ ≤ ‖A.trace * w₁ i‖ + ‖w₀ i‖ := norm_sub_le _ _
        _ = ‖A.trace‖ * ‖w₁ i‖ + ‖w₀ i‖ := by rw [norm_mul]
        _ ≤ 1 * ‖w₁ i‖ + ‖w₀ i‖ := by linarith
        _ = ‖w₁ i‖ + ‖w₀ i‖ := by rw [one_mul]
        _ ≤ max ‖w₁ 0‖ ‖w₁ 1‖ + max ‖w₀ 0‖ ‖w₀ 1‖ := add_le_add (hle_max w₁) (hle_max w₀)
        _ ≤ max ‖w₃ 0‖ ‖w₃ 1‖ + max ‖w₁ 0‖ ‖w₁ 1‖ + max ‖w₀ 0‖ ‖w₀ 1‖ := by
          have h0 : 0 ≤ max ‖w₃ 0‖ ‖w₃ 1‖ := le_max_of_le_left (norm_nonneg _)
          linarith
    · have htr_gt : 1 ≤ ‖A.trace‖ := le_of_not_ge htr
      have hi : A.trace * w₂ i = w₃ i + w₁ i := (congrFun hrel₁ i).symm
      calc ‖w₂ i‖ ≤ ‖A.trace‖ * ‖w₂ i‖ := le_mul_of_one_le_left (norm_nonneg _) htr_gt
        _ = ‖w₃ i + w₁ i‖ := by rw [← norm_mul, hi]
        _ ≤ ‖w₃ i‖ + ‖w₁ i‖ := norm_add_le _ _
        _ ≤ max ‖w₃ 0‖ ‖w₃ 1‖ + max ‖w₁ 0‖ ‖w₁ 1‖ := add_le_add (hle_max w₃) (hle_max w₁)
        _ ≤ max ‖w₃ 0‖ ‖w₃ 1‖ + max ‖w₁ 0‖ ‖w₁ 1‖ + max ‖w₀ 0‖ ‖w₀ 1‖ :=
          le_add_of_nonneg_right (le_max_of_le_left (norm_nonneg _))
  exact max_le (hw₂_norm 0) (hw₂_norm 1)

private lemma tendsto_norm_affine_zero {u : ℤ → ℂ}
    (hco : Tendsto (fun n : ℤ ↦ ‖u n‖) cofinite (𝓝 0)) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (c : ℤ) (hc : c ≠ 0) (d : ℤ) :
    Tendsto (fun k : ℕ ↦ ‖u (c * (q k : ℤ) + d)‖) atTop (𝓝 0) := by
  have hinj : Function.Injective (fun n : ℕ ↦ c * (n : ℤ) + d) := fun a b h ↦
    Nat.cast_injective (mul_left_cancel₀ hc (add_right_cancel h))
  have hco_nat : Tendsto (fun n : ℕ ↦ c * (n : ℤ) + d) atTop cofinite :=
    Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite
  exact hco.comp (hco_nat.comp hq)

/-- **Three-block Gordon lemma**: if $V : \mathbb{Z} \to \mathbb{R}$ has the three-block Gordon
structure and $u \in \ell^2(\mathbb{Z}; \mathbb{C})$ is a formal solution of
$\tau_{\mathbf{1}, V} u = z u$ ($z \in \mathbb{C}$), then $u = 0$. -/
theorem formalDiff_eq_zero_of_hasThreeBlockGordon_of_memℓp {V : ℤ → ℝ}
    (hV : HasThreeBlockGordon V) {u : ℤ → ℂ} (hu : Memℓp u 2) {z : ℂ}
    (hsol : ∀ n : ℤ, formalDiff 1 V u n = z * u n) : u = 0 := by
  obtain ⟨q, hq_lim, hq_per⟩ := hasThreeBlockGordon_iff.mp hV
  have hsum : Summable (fun n : ℤ ↦ ‖u n‖ ^ 2) := by
    simpa using hu.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hco : Tendsto (fun n : ℤ ↦ ‖u n‖) cofinite (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_cofinite_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have ht₁ := tendsto_norm_affine_zero hco hq_lim 1 one_ne_zero 1
  have ht₂ := tendsto_norm_affine_zero hco hq_lim 1 one_ne_zero 0
  have ht₃ := tendsto_norm_affine_zero hco hq_lim (-1) (by decide) 1
  have ht₄ := tendsto_norm_affine_zero hco hq_lim (-1) (by decide) 0
  have ht₅ := tendsto_norm_affine_zero hco hq_lim (-2) (by decide) 1
  have ht₆ := tendsto_norm_affine_zero hco hq_lim (-2) (by decide) 0
  have hbound : ∀ k : ℕ, max ‖u 1‖ ‖u 0‖ ≤
      max ‖u ((q k : ℤ) + 1)‖ ‖u (q k : ℤ)‖ +
        max ‖u (-(q k : ℤ) + 1)‖ ‖u (-(q k : ℤ))‖ +
        max ‖u (-2 * (q k : ℤ) + 1)‖ ‖u (-2 * (q k : ℤ))‖ :=
    fun k ↦ gordon_block_bound hsol (hq_per k)
  have hrhs : Tendsto (fun k : ℕ ↦
      max ‖u ((q k : ℤ) + 1)‖ ‖u (q k : ℤ)‖ +
        max ‖u (-(q k : ℤ) + 1)‖ ‖u (-(q k : ℤ))‖ +
        max ‖u (-2 * (q k : ℤ) + 1)‖ ‖u (-2 * (q k : ℤ))‖) atTop (𝓝 0) := by
    have hmax1 : Tendsto (fun k ↦ max ‖u ((q k : ℤ) + 1)‖ ‖u (q k : ℤ)‖) atTop (𝓝 0) := by
      simpa using (ht₁.congr fun k ↦ by simp).max (ht₂.congr fun k ↦ by simp)
    have hmax2 : Tendsto (fun k ↦ max ‖u (-(q k : ℤ) + 1)‖ ‖u (-(q k : ℤ))‖) atTop (𝓝 0) := by
      simpa using (ht₃.congr fun k ↦ by simp).max (ht₄.congr fun k ↦ by simp)
    have hmax3 :
        Tendsto (fun k ↦ max ‖u (-2 * (q k : ℤ) + 1)‖ ‖u (-2 * (q k : ℤ))‖) atTop (𝓝 0) := by
      simpa using (ht₅.congr fun k ↦ by simp).max (ht₆.congr fun k ↦ by simp)
    simpa using (hmax1.add hmax2).add hmax3
  have hle0 : max ‖u 1‖ ‖u 0‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs hbound
  have hu0 : u 0 = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans hle0)
  have hu1 : u 1 = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hle0)
  exact funext (eq_zero_of_formalDiff_one_eq_of_zero_one hsol hu0 hu1)

/-- If $V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$ satisfies `HasThreeBlockGordon`, then every
$\psi \in \ell^2(\mathbb{Z}; \mathbb{C})$ solving $H_V \psi = z \psi$ vanishes. -/
theorem eq_zero_of_discreteSchrodinger_eq_smul_of_hasThreeBlockGordon
    {V : lp (fun _ : ℤ ↦ ℝ) ⊤} (hV : HasThreeBlockGordon V)
    {ψ : lp (fun _ : ℤ ↦ ℂ) 2} {z : ℂ} (heig : discreteSchrodinger V ψ = z • ψ) : ψ = 0 := by
  have hsol : ∀ n : ℤ, formalDiff 1 (V : ℤ → ℝ) (ψ : ℤ → ℂ) n = z * ψ n := fun n ↦ by
    have hn : discreteSchrodinger V ψ n = z * ψ n := by
      simpa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using congr($heig n)
    simpa [formalDiff_apply, discreteSchrodinger_apply] using hn
  exact lp.ext (formalDiff_eq_zero_of_hasThreeBlockGordon_of_memℓp hV (lp.memℓp ψ) hsol)

/-- Absence of point spectrum: if $V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$ satisfies
`HasThreeBlockGordon`, then `discreteSchrodinger V` has no eigenvalues in $\mathbb{C}$. -/
theorem not_hasEigenvalue_discreteSchrodinger_of_hasThreeBlockGordon
    {V : lp (fun _ : ℤ ↦ ℝ) ⊤} (hV : HasThreeBlockGordon V) (z : ℂ) :
    ¬ Module.End.HasEigenvalue (discreteSchrodinger V : Module.End ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) z := by
  intro hz
  obtain ⟨ψ, hψ_eig, hψ_ne⟩ := hz.exists_hasEigenvector
  exact hψ_ne (eq_zero_of_discreteSchrodinger_eq_smul_of_hasThreeBlockGordon hV
    (by simpa [ContinuousLinearMap.coe_coe] using hψ_eig))

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Positive witness: every constant sequence on $\mathbb{Z}$ satisfies `HasThreeBlockGordon`. -/
theorem hasThreeBlockGordon_const {A : Type*} (c : A) :
    HasThreeBlockGordon (fun _ : ℤ ↦ c) :=
  hasThreeBlockGordon_iff.mpr ⟨fun k ↦ k + 1, tendsto_add_atTop_nat 1, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- The zero potential $0 \in \ell^\infty(\mathbb{Z}; \mathbb{R})$ satisfies
`HasThreeBlockGordon`. -/
theorem hasThreeBlockGordon_zero :
    HasThreeBlockGordon (0 : lp (fun _ : ℤ ↦ ℝ) ⊤) := by
  change HasThreeBlockGordon (fun _ : ℤ ↦ (0 : ℝ))
  exact hasThreeBlockGordon_const (0 : ℝ)

/-- Positive witness: the free discrete Laplacian `discreteSchrodinger 0` has no eigenvalues in
$\mathbb{C}$. -/
theorem not_hasEigenvalue_discreteSchrodinger_zero (z : ℂ) :
    ¬ Module.End.HasEigenvalue
      (discreteSchrodinger 0 : Module.End ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) z :=
  not_hasEigenvalue_discreteSchrodinger_of_hasThreeBlockGordon hasThreeBlockGordon_zero z

/-- Single-site impurity potential $V_n = \frac{3}{2}$ at $n = 0$ and $0$ otherwise, as an element
of $\ell^\infty(\mathbb{Z}; \mathbb{R})$. -/
def singleSiteImpurityPotential : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  lp.single ⊤ (0 : ℤ) (3 / 2 : ℝ)

/-- Definitional equality for `singleSiteImpurityPotential`. -/
lemma singleSiteImpurityPotential_def :
    singleSiteImpurityPotential = lp.single ⊤ (0 : ℤ) (3 / 2 : ℝ) := by rfl

/-- Coordinate evaluation of `singleSiteImpurityPotential`. -/
@[simp, grind =]
lemma singleSiteImpurityPotential_apply (n : ℤ) :
    singleSiteImpurityPotential n = if n = 0 then (3 / 2 : ℝ) else 0 := by
  simp [singleSiteImpurityPotential, lp.single_apply, Pi.single_apply]

/-- Exponentially decaying bound state $u_n = (1/2)^{|n|}$ in $\ell^2(\mathbb{Z}; \mathbb{C})$ for
`singleSiteImpurityPotential`. -/
def singleSiteImpurityEigenvec : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨fun n : ℤ ↦ (1 / 2 : ℂ) ^ n.natAbs, by
    refine memℓp_gen ?_
    have hnorm : (fun n : ℤ ↦ ‖(1 / 2 : ℂ) ^ n.natAbs‖ ^ (2 : ℝ≥0∞).toReal) =
        fun n : ℤ ↦ (1 / 4 : ℝ) ^ n.natAbs := by
      ext n
      rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
        ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hnorm, summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa using summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    · simpa using summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)⟩

/-- Definitional equality for the underlying sequence of `singleSiteImpurityEigenvec`. -/
lemma singleSiteImpurityEigenvec_def :
    (singleSiteImpurityEigenvec : ℤ → ℂ) = fun n : ℤ ↦ (1 / 2 : ℂ) ^ n.natAbs := by rfl

/-- Coordinate evaluation of `singleSiteImpurityEigenvec`. -/
@[simp, grind =]
lemma singleSiteImpurityEigenvec_apply (n : ℤ) :
    singleSiteImpurityEigenvec n = (1 / 2 : ℂ) ^ n.natAbs := by rfl

/-- Sharpness witness: `singleSiteImpurityPotential` fails `HasThreeBlockGordon`. -/
theorem not_hasThreeBlockGordon_singleSiteImpurityPotential :
    ¬ HasThreeBlockGordon singleSiteImpurityPotential := by
  intro hV
  obtain ⟨q, hq_lim, hq_per⟩ := hasThreeBlockGordon_iff.mp hV
  obtain ⟨k, hk⟩ := (hq_lim.eventually (eventually_ge_atTop 1)).exists
  have hr := (hq_per k 0 (by omega) le_rfl).2
  simp [singleSiteImpurityPotential_apply] at hr
  omega

/-- `singleSiteImpurityEigenvec` is an eigenvector of `discreteSchrodinger
singleSiteImpurityPotential` with eigenvalue $5/2$. -/
theorem discreteSchrodinger_singleSiteImpurityPotential_eigenvec :
    discreteSchrodinger singleSiteImpurityPotential singleSiteImpurityEigenvec =
      (5 / 2 : ℂ) • singleSiteImpurityEigenvec := by
  ext n
  simp only [discreteSchrodinger_apply, singleSiteImpurityPotential_apply,
    singleSiteImpurityEigenvec_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases Int.lt_trichotomy n 0 with hn | rfl | hn
  · have hne0 : n ≠ 0 := hn.ne
    have hm : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨n.natAbs - 1, by omega⟩
    obtain ⟨m, rfl⟩ := hm
    have ha1 : (-((m : ℤ) + 1) + 1).natAbs = m := by omega
    have ha2 : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
    have ha3 : (-((m : ℤ) + 1) - 1).natAbs = m + 2 := by omega
    simp only [hne0, ↓reduceIte, Complex.ofReal_zero, zero_mul, add_zero, ha1, ha2, ha3]
    ring
  · norm_num
  · have hne0 : n ≠ 0 := hn.ne'
    have hm : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨n.natAbs - 1, by omega⟩
    obtain ⟨m, rfl⟩ := hm
    have ha1 : ((m : ℤ) + 1 + 1).natAbs = m + 2 := by omega
    have ha2 : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    have ha3 : ((m : ℤ) + 1 - 1).natAbs = m := by omega
    simp only [hne0, ↓reduceIte, Complex.ofReal_zero, zero_mul, add_zero, ha1, ha2, ha3]
    ring

/-- Sharpness witness: `discreteSchrodinger singleSiteImpurityPotential` admits the genuine
eigenvalue $5/2 \in \mathbb{C}$. -/
theorem hasEigenvalue_discreteSchrodinger_singleSiteImpurityPotential :
    Module.End.HasEigenvalue
      (discreteSchrodinger singleSiteImpurityPotential :
        Module.End ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) (5 / 2 : ℂ) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := singleSiteImpurityEigenvec)
    ⟨?_, fun h0 ↦ ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    exact discreteSchrodinger_singleSiteImpurityPotential_eigenvec
  · have h0_eval : singleSiteImpurityEigenvec 0 = 0 := congr($h0 0)
    simp at h0_eval

end JacobiOperator

end
