module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ResolventCalculus

import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Multidimensional Long-Range Lattice Operators, Elementary Regions, and Restricted Resolvents

Foundations (under standard Lean axioms) for bounded self-adjoint multidimensional long-range
lattice
Hamiltonians
$H = A + V$ on $\ell^2(\mathbb{Z}^d; \mathbb{C})$ (`lp (fun _ : Fin d → ℤ ↦ ℂ) 2`),
elementary regions $\mathcal{E}_N^0$ and $\mathcal{E}_N$, restricted Green's functions
$G_\Lambda(z)$, the geometric resolvent (Poisson) identity, and strongly good regions
$\mathrm{SG}_N$.

## Main declarations

- **Lattice summability & long-range kernels**: `summable_exp_neg_mul_norm`,
  `summable_norm_pow_mul_exp_neg_mul_norm`, `IsLongRangeKernel`, `IsTranslationInvariantKernel`,
  `HasSchurBound`, `longRangeHoppingOp`, `potentialOp`, `longRangeOp`, and their norm,
  self-adjointness, and spectral-enclosure APIs.
- **Elementary regions**: `CornerCut`, `latticeBox`, `cornerSet`, `centeredElementaryRegions`,
  `elementaryRegions`, `zero_mem_of_mem_centeredElementaryRegions`,
  `subset_latticeBox_of_mem_centeredElementaryRegions`, `card_centeredElementaryRegions_le`,
  `mem_translate_self_of_mem_centeredElementaryRegions`.
- **Restricted resolvents, Poisson identity & strongly good regions**: `latticeSubspaceIncl`,
  `latticeRestriction`, `restrictedOp`, `greenOp`, `greenEntry`, `norm_greenOp_le`,
  `norm_greenEntry_le_norm_greenOp`, `latticeRestriction_saResolvent_longRangeOp_eq`,
  `norm_latticeRestriction_saResolvent_longRangeOp_le`,
  `saResolvent_longRangeOp_apply_eq_sum_greenEntry`, `IsStronglyGoodRegion`, `badShiftFinset`, and
  `[Nontrivial]` positive and negative witnesses.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Dynamics

/-! ### 1. Geometric Lattice Summability, Long-Range Kernels, and Bounded Operators -/

private lemma summable_exp_neg_mul_abs_int {r : ℝ} (hr : 0 < r) :
    Summable fun k : ℤ ↦ Real.exp (-r * |(k : ℝ)|) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hgeo : Summable fun n : ℕ ↦ (Real.exp (-r)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hr))
  refine ⟨hgeo.congr fun n ↦ ?_, hgeo.congr fun n ↦ ?_⟩
  · simp [← Real.exp_nat_mul, mul_comm]
  · simp [← Real.exp_nat_mul, mul_comm]

private lemma summable_fin_prod_of_nonneg {f : ℤ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf : Summable f) :
    ∀ d : ℕ, Summable fun m : Fin d → ℤ ↦ ∏ i : Fin d, f (m i)
  | 0 => Summable.of_finite
  | d + 1 => by
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ℤ) p.1 p.2
        invFun := fun m ↦ (m 0, Fin.tail m)
        left_inv := fun p ↦ by
          ext : 1
          · rfl
          · ext i; rfl
        right_inv := fun m ↦ by
          ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← Equiv.summable_iff e]
    have hprod : ((fun m : Fin (d + 1) → ℤ ↦ ∏ i : Fin (d + 1), f (m i)) ∘ e) =
        fun p : ℤ × (Fin d → ℤ) ↦ f p.1 * ∏ i : Fin d, f (p.2 i) := by
      ext ⟨a, v⟩
      exact Fin.prod_univ_succ fun i ↦ f (Fin.cons (α := fun _ ↦ ℤ) a v i)
    rw [hprod, summable_prod_of_nonneg fun p ↦ mul_nonneg (hf0 p.1)
      (Finset.prod_nonneg fun _ _ ↦ hf0 _)]
    have ih := summable_fin_prod_of_nonneg hf0 hf d
    refine ⟨fun x ↦ ih.mul_left (f x), ?_⟩
    simpa only [tsum_mul_left] using hf.mul_right (∑' v : Fin d → ℤ, ∏ i : Fin d, f (v i))

/-- Geometric summability of `m ↦ exp (-c * ‖m‖)` on `Fin d → ℤ` (equipped with the $\ell^\infty$
norm `‖m‖`) for any decay rate `c > 0`. -/
theorem summable_exp_neg_mul_norm {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable fun m : Fin d → ℤ ↦ Real.exp (-c * ‖m‖) := by
  let D : ℝ := max (d : ℝ) 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r : ℝ := c / D
  have hr : 0 < r := div_pos hc hD
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_)
    (summable_fin_prod_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
      (summable_exp_neg_mul_abs_int hr) d)
  have hsum_le : ∑ i : Fin d, |(m i : ℝ)| ≤ D * ‖m‖ := by
    calc ∑ i : Fin d, |(m i : ℝ)|
        ≤ ∑ _i : Fin d, ‖m‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Int.norm_eq_abs] using norm_le_pi_norm m i
      _ = (d : ℝ) * ‖m‖ := by simp
      _ ≤ D * ‖m‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg m)
  have hexp_le : -c * ‖m‖ ≤ -r * ∑ i : Fin d, |(m i : ℝ)| := by
    have hmul : r * ∑ i : Fin d, |(m i : ℝ)| ≤ c * ‖m‖ := by
      calc r * ∑ i : Fin d, |(m i : ℝ)| ≤ r * (D * ‖m‖) := mul_le_mul_of_nonneg_left hsum_le hr.le
        _ = c * ‖m‖ := by dsimp only [r]; field_simp [hD.ne']
    linarith
  calc Real.exp (-c * ‖m‖)
      ≤ Real.exp (-r * ∑ i : Fin d, |(m i : ℝ)|) := Real.exp_le_exp.2 hexp_le
    _ = Real.exp (∑ i : Fin d, (-r * |(m i : ℝ)|)) := by rw [Finset.mul_sum]
    _ = ∏ i : Fin d, Real.exp (-r * |(m i : ℝ)|) := Real.exp_sum Finset.univ _

/-- Polynomial-weighted geometric summability of `m ↦ ‖m‖ ^ k * exp (-c * ‖m‖)` on `Fin d → ℤ`
for any `c > 0` and `k : ℕ`. -/
theorem summable_norm_pow_mul_exp_neg_mul_norm {d : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun m : Fin d → ℤ ↦ ‖m‖ ^ k * Real.exp (-c * ‖m‖) := by
  have hc2 : 0 < c / 2 := half_pos hc
  let C : ℝ := (Nat.factorial k : ℝ) / (c / 2) ^ k
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (pow_nonneg (norm_nonneg m) k)
    (Real.exp_pos _).le) (fun m ↦ ?_) ((summable_exp_neg_mul_norm (d := d) hc2).mul_left C)
  have hpow : ((c / 2) * ‖m‖) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((c / 2) * ‖m‖) :=
    Real.pow_div_factorial_le_exp _ (mul_nonneg hc2.le (norm_nonneg m)) k
  have hm_le : ‖m‖ ^ k ≤ C * Real.exp ((c / 2) * ‖m‖) := by
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos k))] at hpow
    have hpos : 0 < (c / 2) ^ k := pow_pos hc2 k
    dsimp only [C]
    calc ‖m‖ ^ k = ((c / 2) ^ k * ‖m‖ ^ k) / (c / 2) ^ k := by field_simp [hpos.ne']
      _ ≤ (Real.exp ((c / 2) * ‖m‖) * (Nat.factorial k : ℝ)) / (c / 2) ^ k := by gcongr
      _ = ((Nat.factorial k : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * ‖m‖) := by ring
  calc ‖m‖ ^ k * Real.exp (-c * ‖m‖)
      ≤ (C * Real.exp ((c / 2) * ‖m‖)) * Real.exp (-c * ‖m‖) := by gcongr
    _ = C * Real.exp (-(c / 2) * ‖m‖) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Predicate asserting that a kernel `A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ` is Hermitian and decays
exponentially with prefactor `C₁ > 0` and rate `c₁ > 0`. -/
def IsLongRangeKernel {d : ℕ} (C₁ c₁ : ℝ) (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : Prop :=
  0 < C₁ ∧ 0 < c₁ ∧ (∀ n n', ‖A n n'‖ ≤ C₁ * Real.exp (-c₁ * ‖n - n'‖)) ∧
    (∀ n n', A n n' = starRingEnd ℂ (A n' n))

/-- Definitional equality for `IsLongRangeKernel`. -/
lemma isLongRangeKernel_def {d : ℕ} (C₁ c₁ : ℝ) (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    IsLongRangeKernel C₁ c₁ A = (0 < C₁ ∧ 0 < c₁ ∧
      (∀ n n', ‖A n n'‖ ≤ C₁ * Real.exp (-c₁ * ‖n - n'‖)) ∧
      (∀ n n', A n n' = starRingEnd ℂ (A n' n))) := by rfl

/-- Characterization of `IsLongRangeKernel`. -/
@[simp, grind =]
lemma isLongRangeKernel_iff {d : ℕ} {C₁ c₁ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} :
    IsLongRangeKernel C₁ c₁ A ↔ 0 < C₁ ∧ 0 < c₁ ∧
      (∀ n n', ‖A n n'‖ ≤ C₁ * Real.exp (-c₁ * ‖n - n'‖)) ∧
      (∀ n n', A n n' = starRingEnd ℂ (A n' n)) := by rfl

/-- Predicate asserting that a kernel `A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ` is translation-invariant.
-/
def IsTranslationInvariantKernel {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : Prop :=
  ∀ n n' k, A (n + k) (n' + k) = A n n'

/-- Definitional equality for `IsTranslationInvariantKernel`. -/
lemma isTranslationInvariantKernel_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    IsTranslationInvariantKernel A = (∀ n n' k, A (n + k) (n' + k) = A n n') := by rfl

/-- Characterization of `IsTranslationInvariantKernel`. -/
@[simp, grind =]
lemma isTranslationInvariantKernel_iff {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} :
    IsTranslationInvariantKernel A ↔ ∀ n n' k, A (n + k) (n' + k) = A n n' := by rfl

/-- Symmetric Schur-boundedness condition for a matrix kernel `A` on `Fin d → ℤ` with bound `M`.
-/
def HasSchurBound {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ (∀ n, Summable (fun n' ↦ ‖A n n'‖) ∧ (∑' n', ‖A n n'‖) ≤ M) ∧
    (∀ n', Summable (fun n ↦ ‖A n n'‖) ∧ (∑' n, ‖A n n'‖) ≤ M)

/-- Definitional equality for `HasSchurBound`. -/
lemma hasSchurBound_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (M : ℝ) :
    HasSchurBound A M = (0 ≤ M ∧ (∀ n, Summable (fun n' ↦ ‖A n n'‖) ∧ (∑' n', ‖A n n'‖) ≤ M) ∧
      (∀ n', Summable (fun n ↦ ‖A n n'‖) ∧ (∑' n, ‖A n n'‖) ≤ M)) := by rfl

/-- Characterization of `HasSchurBound`. -/
@[simp, grind =]
lemma hasSchurBound_iff {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {M : ℝ} :
    HasSchurBound A M ↔ 0 ≤ M ∧ (∀ n, Summable (fun n' ↦ ‖A n n'‖) ∧ (∑' n', ‖A n n'‖) ≤ M) ∧
      (∀ n', Summable (fun n ↦ ‖A n n'‖) ∧ (∑' n, ‖A n n'‖) ≤ M) := by rfl

/-- An exponentially decaying long-range kernel satisfies `HasSchurBound` with bound
`C₁ * ∑' m, exp (-c₁ * ‖m‖)`. -/
theorem hasSchurBound_of_isLongRangeKernel {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A) :
    HasSchurBound A (C₁ * ∑' m : Fin d → ℤ, Real.exp (-c₁ * ‖m‖)) := by
  rcases hA with ⟨hC₁, hc₁, hdec, _⟩
  have hsum : Summable fun m : Fin d → ℤ ↦ Real.exp (-c₁ * ‖m‖) := summable_exp_neg_mul_norm hc₁
  refine ⟨mul_nonneg hC₁.le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le), fun n ↦ ?_, fun n' ↦ ?_⟩
  · have hrow : Summable fun n' ↦ C₁ * Real.exp (-c₁ * ‖n - n'‖) :=
      ((Equiv.subLeft n).summable_iff.2 hsum).mul_left C₁
    refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n' ↦ hdec n n') hrow, ?_⟩
    calc ∑' n', ‖A n n'‖ ≤ ∑' n', C₁ * Real.exp (-c₁ * ‖n - n'‖) :=
          Summable.tsum_le_tsum (fun n' ↦ hdec n n')
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n' ↦ hdec n n') hrow) hrow
      _ = C₁ * ∑' m : Fin d → ℤ, Real.exp (-c₁ * ‖m‖) := by
          rw [tsum_mul_left]
          congr 1
          exact (Equiv.subLeft n).tsum_eq fun m ↦ Real.exp (-c₁ * ‖m‖)
  · have hcol : Summable fun n ↦ C₁ * Real.exp (-c₁ * ‖n - n'‖) :=
      ((Equiv.subRight n').summable_iff.2 hsum).mul_left C₁
    refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hdec n n') hcol, ?_⟩
    calc ∑' n, ‖A n n'‖ ≤ ∑' n, C₁ * Real.exp (-c₁ * ‖n - n'‖) :=
          Summable.tsum_le_tsum (fun n ↦ hdec n n')
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hdec n n') hcol) hcol
      _ = C₁ * ∑' m : Fin d → ℤ, Real.exp (-c₁ * ‖m‖) := by
          rw [tsum_mul_left]
          congr 1
          exact (Equiv.subRight n').tsum_eq fun m ↦ Real.exp (-c₁ * ‖m‖)

private lemma summable_lp_norm_sq {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) :
    Summable fun i : ι ↦ ‖u i‖ ^ 2 := by
  have hs := u.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  exact hs.congr fun i ↦ by simp

private lemma tsum_lp_norm_sq {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) :
    ∑' i : ι, ‖u i‖ ^ 2 = ‖u‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.symm

private lemma summable_kernel_mul_of_hasSchurBound {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {M : ℝ} (hM : HasSchurBound A M)
    (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    Summable fun n' ↦ A n n' * u n' := by
  refine Summable.of_norm ?_
  have hrow := hM.2.1 n
  have hu2 := summable_lp_norm_sq u
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n' ↦ ?_)
    (((hrow.1).add (hu2.mul_left M)).mul_left (1 / 2 : ℝ))
  have hA_le : ‖A n n'‖ ≤ M :=
    (hrow.1.le_tsum n' fun _ _ ↦ norm_nonneg _).trans hrow.2
  have h_amgm : ‖A n n'‖ * ‖u n'‖ ≤ (1 / 2 : ℝ) * (‖A n n'‖ + M * ‖u n'‖ ^ 2) := by
    have hsq : 0 ≤ (1 - ‖u n'‖) ^ 2 := sq_nonneg _
    have hu_le : ‖u n'‖ ≤ (1 / 2 : ℝ) * (1 + ‖u n'‖ ^ 2) := by linarith
    calc ‖A n n'‖ * ‖u n'‖ ≤ ‖A n n'‖ * ((1 / 2 : ℝ) * (1 + ‖u n'‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)
      _ = (1 / 2 : ℝ) * (‖A n n'‖ + ‖A n n'‖ * ‖u n'‖ ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * (‖A n n'‖ + M * ‖u n'‖ ^ 2) := by gcongr
  simpa only [norm_mul] using h_amgm

private lemma memℓp_schur_and_norm_le {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {M : ℝ}
    (hM : HasSchurBound A M) (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    Memℓp (fun n ↦ ∑' n', A n n' * u n') 2 ∧
      (∀ t : Finset (Fin d → ℤ),
        ∑ n ∈ t, ‖∑' n', A n n' * u n'‖ ^ 2 ≤ (M * ‖u‖) ^ 2) := by
  have hu2 := summable_lp_norm_sq u
  have hcol_sum (n' : Fin d → ℤ) (t : Finset (Fin d → ℤ)) :
      ∑ n ∈ t, ‖A n n'‖ ≤ M :=
    ((hM.2.2 n').1.sum_le_tsum t fun _ _ ↦ norm_nonneg _).trans (hM.2.2 n').2
  have hprod_sum (n : Fin d → ℤ) : Summable fun n' ↦ ‖A n n'‖ * ‖u n'‖ ^ 2 := by
    have hA_le : ∀ n', ‖A n n'‖ ≤ M := fun n' ↦
      ((hM.2.1 n).1.le_tsum n' fun _ _ ↦ norm_nonneg _).trans (hM.2.1 n).2
    exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
      (fun n' ↦ mul_le_mul_of_nonneg_right (hA_le n') (sq_nonneg _)) (hu2.mul_left M)
  have hrow_sq (n : Fin d → ℤ) :
      ‖∑' n', A n n' * u n'‖ ^ 2 ≤ M * ∑' n', ‖A n n'‖ * ‖u n'‖ ^ 2 := by
    have hs_norm : Summable fun n' ↦ ‖A n n' * u n'‖ :=
      (summable_kernel_mul_of_hasSchurBound hM u n).norm
    have htri : ‖∑' n', A n n' * u n'‖ ≤ ∑' n', ‖A n n'‖ * ‖u n'‖ := by
      simpa only [norm_mul] using norm_tsum_le_tsum_norm hs_norm
    have hfin : ∀ s : Finset (Fin d → ℤ),
        (∑ n' ∈ s, ‖A n n'‖ * ‖u n'‖) ^ 2 ≤ M * ∑' n', ‖A n n'‖ * ‖u n'‖ ^ 2 := by
      intro s
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun n' ↦ Real.sqrt ‖A n n'‖) (fun n' ↦ Real.sqrt ‖A n n'‖ * ‖u n'‖)
      have h1 : (∑ n' ∈ s, Real.sqrt ‖A n n'‖ * (Real.sqrt ‖A n n'‖ * ‖u n'‖)) =
          ∑ n' ∈ s, ‖A n n'‖ * ‖u n'‖ :=
        Finset.sum_congr rfl fun n' _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have h2 : (∑ n' ∈ s, Real.sqrt ‖A n n'‖ ^ 2) = ∑ n' ∈ s, ‖A n n'‖ :=
        Finset.sum_congr rfl fun n' _ ↦ Real.sq_sqrt (norm_nonneg _)
      have h3 : (∑ n' ∈ s, (Real.sqrt ‖A n n'‖ * ‖u n'‖) ^ 2) =
          ∑ n' ∈ s, ‖A n n'‖ * ‖u n'‖ ^ 2 :=
        Finset.sum_congr rfl fun n' _ ↦ by
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      rw [h1, h2, h3] at hcs
      have ha : ∑ n' ∈ s, ‖A n n'‖ ≤ M :=
        ((hM.2.1 n).1.sum_le_tsum s fun _ _ ↦ norm_nonneg _).trans (hM.2.1 n).2
      have hb : ∑ n' ∈ s, ‖A n n'‖ * ‖u n'‖ ^ 2 ≤ ∑' n', ‖A n n'‖ * ‖u n'‖ ^ 2 :=
        (hprod_sum n).sum_le_tsum s fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
      exact hcs.trans (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (norm_nonneg _) (sq_nonneg _)) hM.1)
    have htend : Tendsto (fun s : Finset (Fin d → ℤ) ↦ (∑ n' ∈ s, ‖A n n'‖ * ‖u n'‖) ^ 2)
        atTop (𝓝 ((∑' n', ‖A n n'‖ * ‖u n'‖) ^ 2)) :=
      ((hs_norm.congr fun n' ↦ norm_mul _ _).hasSum).pow 2
    have htsum_sq : (∑' n', ‖A n n'‖ * ‖u n'‖) ^ 2 ≤ M * ∑' n', ‖A n n'‖ * ‖u n'‖ ^ 2 :=
      le_of_tendsto htend (Eventually.of_forall hfin)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans htsum_sq
  have hbound : ∀ t : Finset (Fin d → ℤ),
      ∑ n ∈ t, ‖∑' n', A n n' * u n'‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    intro t
    calc ∑ n ∈ t, ‖∑' n', A n n' * u n'‖ ^ 2
        ≤ ∑ n ∈ t, M * ∑' n', ‖A n n'‖ * ‖u n'‖ ^ 2 := Finset.sum_le_sum fun n _ ↦ hrow_sq n
      _ = M * ∑ n ∈ t, ∑' n', ‖A n n'‖ * ‖u n'‖ ^ 2 := (Finset.mul_sum ..).symm
      _ = M * ∑' n', ∑ n ∈ t, ‖A n n'‖ * ‖u n'‖ ^ 2 := by
          rw [Summable.tsum_finsetSum fun n _ ↦ hprod_sum n]
      _ = M * ∑' n', (∑ n ∈ t, ‖A n n'‖) * ‖u n'‖ ^ 2 := by
          congr 1; exact tsum_congr fun n' ↦ (Finset.sum_mul ..).symm
      _ ≤ M * ∑' n', M * ‖u n'‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun n' ↦ ?_) ?_
            (hu2.mul_left M)) hM.1
          · exact mul_le_mul_of_nonneg_right (hcol_sum n' t) (sq_nonneg _)
          · exact Summable.of_nonneg_of_le (fun n' ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦
                norm_nonneg _) (sq_nonneg _))
              (fun n' ↦ mul_le_mul_of_nonneg_right (hcol_sum n' t) (sq_nonneg _)) (hu2.mul_left M)
      _ = (M * ‖u‖) ^ 2 := by rw [tsum_mul_left, tsum_lp_norm_sq, mul_pow]; ring
  refine ⟨memℓp_gen' (C := (M * ‖u‖) ^ 2) fun t ↦ ?_, hbound⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hbound t

private def schurLinearMap {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) {M : ℝ}
    (hM : HasSchurBound A M) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ ∑' n', A n n' * u n', (memℓp_schur_and_norm_le hM u).1⟩
      map_add' := fun u v ↦ by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_kernel_mul_of_hasSchurBound hM u n).tsum_add
          (summable_kernel_mul_of_hasSchurBound hM v n)
      map_smul' := fun c u ↦ by
        ext n
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun n' ↦ A n n' * (c * u n')) = fun n' ↦ c * (A n n' * u n') := by
          ext n'; ring
        rw [hmul, tsum_mul_left] }
    M fun u ↦ by
      refine lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hM.1 (norm_nonneg u)) fun t ↦ ?_
      change ∑ n ∈ t, ‖∑' n', A n n' * u n'‖ ^ (2 : ℝ≥0∞).toReal ≤ (M * ‖u‖) ^ (2 : ℝ≥0∞).toReal
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_schur_and_norm_le hM u).2 t

private lemma schurLinearMap_apply {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) {M : ℝ}
    (hM : HasSchurBound A M) (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    schurLinearMap A hM u n = ∑' n', A n n' * u n' := rfl

/-- Bounded hopping operator `(longRangeHoppingOp A u) n = ∑' n', A n n' * u n'` on
`ℓ²(ℤ^d; ℂ)` constructed via Schur's test, totalized to `0` when `A` has no Schur bound. -/
def longRangeHoppingOp {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := by
  classical
  exact if h : ∃ M, HasSchurBound A M then schurLinearMap A h.choose_spec else 0

/-- When `A` admits no Schur bound, `longRangeHoppingOp A = 0`. -/
theorem longRangeHoppingOp_eq_zero_of_not_exists_hasSchurBound {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (h : ¬ ∃ M, HasSchurBound A M) :
    longRangeHoppingOp A = 0 := by
  classical
  exact dite_eq_right h

/-- Coordinatewise summability of `n' ↦ A n n' * u n'` for any long-range kernel `A` and
`u ∈ ℓ²(ℤ^d; ℂ)`. -/
theorem summable_longRangeKernel_mul {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    Summable fun n' ↦ A n n' * u n' :=
  summable_kernel_mul_of_hasSchurBound (hasSchurBound_of_isLongRangeKernel hA) u n

/-- Coordinate evaluation of `longRangeHoppingOp A` for any Schur-bounded kernel `A`. -/
theorem longRangeHoppingOp_apply_of_hasSchurBound {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {M : ℝ} (hM : HasSchurBound A M)
    (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    longRangeHoppingOp A u n = ∑' n', A n n' * u n' := by
  classical
  have hex : ∃ M', HasSchurBound A M' := ⟨M, hM⟩
  change (if h : ∃ M', HasSchurBound A M' then schurLinearMap A h.choose_spec else 0) u n = _
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact schurLinearMap_apply A hex.choose_spec u n

/-- Coordinate evaluation `(longRangeHoppingOp A u) n = ∑' n', A n n' * u n'` for any
long-range kernel `A`. -/
theorem longRangeHoppingOp_apply {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    longRangeHoppingOp A u n = ∑' n', A n n' * u n' :=
  longRangeHoppingOp_apply_of_hasSchurBound (hasSchurBound_of_isLongRangeKernel hA) u n

/-- Operator-norm bound `‖longRangeHoppingOp A‖ ≤ M` for any Schur bound `M` on `A`. -/
theorem norm_longRangeHoppingOp_le_of_hasSchurBound {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {M : ℝ} (hM : HasSchurBound A M) :
    ‖longRangeHoppingOp A‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM.1 fun u ↦ ?_
  refine lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hM.1 (norm_nonneg u)) fun t ↦ ?_
  simp_rw [longRangeHoppingOp_apply_of_hasSchurBound hM u]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_schur_and_norm_le hM u).2 t

/-- Operator-norm bound `‖longRangeHoppingOp A‖ ≤ C₁ * ∑' m, exp (-c₁ * ‖m‖)` for any
long-range kernel `A`. -/
theorem norm_longRangeHoppingOp_le {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A) :
    ‖longRangeHoppingOp A‖ ≤ C₁ * ∑' m : Fin d → ℤ, Real.exp (-c₁ * ‖m‖) :=
  norm_longRangeHoppingOp_le_of_hasSchurBound (hasSchurBound_of_isLongRangeKernel hA)

/-- Self-adjointness of `longRangeHoppingOp A` for any Hermitian kernel `A`. -/
theorem isSelfAdjoint_longRangeHoppingOp_of_hermitian {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hHerm : ∀ n n', A n n' = starRingEnd ℂ (A n' n)) :
    IsSelfAdjoint (longRangeHoppingOp A) := by
  classical
  by_cases hex : ∃ M, HasSchurBound A M
  · obtain ⟨M, hM⟩ := hex
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    change ⟪longRangeHoppingOp A u, v⟫_ℂ = ⟪u, longRangeHoppingOp A v⟫_ℂ
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    have hsum_u : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖A p.2 p.1‖ * ‖u p.2‖ ^ 2 := by
      have hs : Summable fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖A q.1 q.2‖ * ‖u q.1‖ ^ 2 := by
        rw [summable_prod_of_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)]
        refine ⟨fun n' ↦ (hM.2.1 n').1.mul_right (‖u n'‖ ^ 2), ?_⟩
        refine Summable.of_nonneg_of_le
          (fun n' ↦ tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun n' ↦ ?_)
          ((summable_lp_norm_sq u).mul_left M)
        dsimp only
        rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (hM.2.1 n').2 (sq_nonneg _)
      exact (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).summable_iff.1 hs
    have hsum_v : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖A p.2 p.1‖ * ‖v p.1‖ ^ 2 := by
      rw [summable_prod_of_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)]
      refine ⟨fun n ↦ (hM.2.2 n).1.mul_right (‖v n‖ ^ 2), ?_⟩
      refine Summable.of_nonneg_of_le
        (fun n ↦ tsum_nonneg fun n' ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun n ↦ ?_)
        ((summable_lp_norm_sq v).mul_left M)
      dsimp only
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hM.2.2 n).2 (sq_nonneg _)
    let F : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun n n' ↦ starRingEnd ℂ (u n') * A n' n * v n
    have hs_prod : Summable (Function.uncurry F) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
        ((hsum_u.add hsum_v).mul_left (1 / 2 : ℝ))
      have hsq : 0 ≤ (‖u p.2‖ - ‖v p.1‖) ^ 2 := sq_nonneg _
      have huv : ‖u p.2‖ * ‖v p.1‖ ≤ (1 / 2 : ℝ) * (‖u p.2‖ ^ 2 + ‖v p.1‖ ^ 2) := by linarith
      calc ‖Function.uncurry F p‖
          = ‖A p.2 p.1‖ * (‖u p.2‖ * ‖v p.1‖) := by
            dsimp only [Function.uncurry, F]
            rw [norm_mul, norm_mul, Complex.norm_conj]; ring
        _ ≤ ‖A p.2 p.1‖ * ((1 / 2 : ℝ) * (‖u p.2‖ ^ 2 + ‖v p.1‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left huv (norm_nonneg _)
        _ = (1 / 2 : ℝ) * (‖A p.2 p.1‖ * ‖u p.2‖ ^ 2 + ‖A p.2 p.1‖ * ‖v p.1‖ ^ 2) := by ring
    have hL (n : Fin d → ℤ) : ⟪longRangeHoppingOp A u n, v n⟫_ℂ = ∑' n', F n n' := by
      rw [longRangeHoppingOp_apply_of_hasSchurBound hM u n, RCLike.inner_apply']
      have hconj : starRingEnd ℂ (∑' n', A n n' * u n') =
          ∑' n', starRingEnd ℂ (u n') * A n' n := by
        rw [Complex.conj_tsum]
        refine tsum_congr fun n' ↦ ?_
        rw [map_mul, ← hHerm n' n, mul_comm]
      rw [hconj, ← tsum_mul_right]
    have hR (n' : Fin d → ℤ) : ⟪u n', longRangeHoppingOp A v n'⟫_ℂ = ∑' n, F n n' := by
      rw [longRangeHoppingOp_apply_of_hasSchurBound hM v n', RCLike.inner_apply', ← tsum_mul_left]
      exact tsum_congr fun n ↦ by dsimp only [F]; ring
    simp_rw [hL, hR]
    exact (Summable.tsum_comm' hs_prod
      (fun n ↦ hs_prod.comp_injective (i := fun n' : Fin d → ℤ ↦ (n, n'))
        fun _ _ h ↦ (Prod.mk.inj h).2)
      (fun n' ↦ hs_prod.comp_injective (i := fun n : Fin d → ℤ ↦ (n, n'))
        fun _ _ h ↦ (Prod.mk.inj h).1)).symm
  · rw [longRangeHoppingOp_eq_zero_of_not_exists_hasSchurBound hex]
    exact IsSelfAdjoint.zero _

/-- Self-adjointness of `longRangeHoppingOp A` for any long-range kernel `A`. -/
theorem isSelfAdjoint_longRangeHoppingOp {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A) :
    IsSelfAdjoint (longRangeHoppingOp A) :=
  isSelfAdjoint_longRangeHoppingOp_of_hermitian hA.2.2.2

/-- Bounded real multiplication potential operator `(potentialOp V u) n = (V n : ℂ) * u n` on
`ℓ²(ℤ^d; ℂ)`, totalized to `0` when `¬ BddAbove (Set.range fun n ↦ |V n|)`. -/
def potentialOp {d : ℕ} (V : (Fin d → ℤ) → ℝ) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := by
  classical
  exact if hV : Memℓp (fun n ↦ (V n : ℂ)) ⊤ then lp.diagonalCLM (p := 2) ⟨_, hV⟩ else 0

private lemma bddAbove_abs_iff_memℓp_infty {d : ℕ} (V : (Fin d → ℤ) → ℝ) :
    BddAbove (Set.range fun n ↦ |V n|) ↔ Memℓp (fun n ↦ (V n : ℂ)) ⊤ := by
  simp only [memℓp_infty_iff, Complex.norm_real, Real.norm_eq_abs]

/-- When `V` is unbounded (`¬ BddAbove (Set.range fun n ↦ |V n|)`), `potentialOp V = 0`. -/
theorem potentialOp_eq_zero_of_not_bddAbove {d : ℕ} {V : (Fin d → ℤ) → ℝ}
    (hV : ¬ BddAbove (Set.range fun n ↦ |V n|)) : potentialOp V = 0 := by
  classical
  have hnot : ¬ Memℓp (fun n ↦ (V n : ℂ)) ⊤ := (bddAbove_abs_iff_memℓp_infty V).not.mp hV
  change (if h : Memℓp (fun n ↦ (V n : ℂ)) ⊤ then lp.diagonalCLM (p := 2) ⟨_, h⟩ else 0) = 0
  exact dite_eq_right hnot

/-- Coordinate evaluation `(potentialOp V u) n = (V n : ℂ) * u n` for any bounded potential `V`. -/
theorem potentialOp_apply {d : ℕ} {V : (Fin d → ℤ) → ℝ}
    (hV : BddAbove (Set.range fun n ↦ |V n|))
    (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    potentialOp V u n = (V n : ℂ) * u n := by
  classical
  have hm : Memℓp (fun k ↦ (V k : ℂ)) ⊤ := (bddAbove_abs_iff_memℓp_infty V).mp hV
  change (if h : Memℓp (fun k ↦ (V k : ℂ)) ⊤ then lp.diagonalCLM (p := 2) ⟨_, h⟩ else 0) u n = _
  rw [dite_eq_left_of_eq_true (eq_true hm), lp.diagonalCLM_apply]

/-- Coordinate evaluation `(potentialOp V u) n = (V n : ℂ) * u n` under `∀ n, |V n| ≤ M`. -/
theorem potentialOp_apply_of_forall_abs_le {d : ℕ} {V : (Fin d → ℤ) → ℝ} {M : ℝ}
    (hV : ∀ n, |V n| ≤ M) (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    potentialOp V u n = (V n : ℂ) * u n :=
  potentialOp_apply ⟨M, by rintro _ ⟨k, rfl⟩; exact hV k⟩ u n

/-- Self-adjointness of `potentialOp V` for any real potential `V : (Fin d → ℤ) → ℝ`. -/
theorem isSelfAdjoint_potentialOp {d : ℕ} (V : (Fin d → ℤ) → ℝ) :
    IsSelfAdjoint (potentialOp V) := by
  classical
  by_cases hV : Memℓp (fun n ↦ (V n : ℂ)) ⊤
  · change IsSelfAdjoint (if h : Memℓp (fun n ↦ (V n : ℂ)) ⊤ then
      lp.diagonalCLM (p := 2) ⟨_, h⟩ else 0)
    rw [dite_eq_left_of_eq_true (eq_true hV), lp.isSelfAdjoint_diagonalCLM_iff]
    intro n; simp
  · rw [potentialOp_eq_zero_of_not_bddAbove ((bddAbove_abs_iff_memℓp_infty V).not.mpr hV)]
    exact IsSelfAdjoint.zero _

/-- Operator-norm bound `‖potentialOp V‖ ≤ M` whenever `∀ n, |V n| ≤ M` with `0 ≤ M`. -/
theorem norm_potentialOp_le {d : ℕ} {V : (Fin d → ℤ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hV : ∀ n, |V n| ≤ M) : ‖potentialOp V‖ ≤ M := by
  classical
  have hm : Memℓp (fun n ↦ (V n : ℂ)) ⊤ :=
    (bddAbove_abs_iff_memℓp_infty V).mp ⟨M, by rintro _ ⟨n, rfl⟩; exact hV n⟩
  change ‖(if h : Memℓp (fun n ↦ (V n : ℂ)) ⊤ then
    lp.diagonalCLM (p := 2) ⟨_, h⟩ else 0)‖ ≤ M
  rw [dite_eq_left_of_eq_true (eq_true hm), lp.norm_diagonalCLM]
  exact lp.norm_le_of_forall_le hM fun n ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hV n

/-- Full multidimensional long-range lattice Hamiltonian `H = longRangeHoppingOp A + potentialOp V`
on `ℓ²(ℤ^d; ℂ)`. -/
def longRangeOp {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (V : (Fin d → ℤ) → ℝ) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  longRangeHoppingOp A + potentialOp V

/-- Definitional equality for `longRangeOp`. -/
lemma longRangeOp_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (V : (Fin d → ℤ) → ℝ) :
    longRangeOp A V = longRangeHoppingOp A + potentialOp V := by rfl

/-- Coordinate evaluation of `longRangeOp A V` for a long-range kernel `A` and bounded `V`. -/
theorem longRangeOp_apply {d : ℕ} {C₁ c₁ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hA : IsLongRangeKernel C₁ c₁ A) {V : (Fin d → ℤ) → ℝ}
    (hV : BddAbove (Set.range fun n ↦ |V n|))
    (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    longRangeOp A V u n = (∑' n', A n n' * u n') + (V n : ℂ) * u n := by
  rw [longRangeOp_def, add_apply, lp.coeFn_add, Pi.add_apply,
    longRangeHoppingOp_apply hA, potentialOp_apply hV]

/-- Self-adjointness of `longRangeOp A V` for any long-range kernel `A` and real potential `V`. -/
theorem isSelfAdjoint_longRangeOp {d : ℕ} {C₁ c₁ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hA : IsLongRangeKernel C₁ c₁ A) (V : (Fin d → ℤ) → ℝ) :
    IsSelfAdjoint (longRangeOp A V) :=
  (isSelfAdjoint_longRangeHoppingOp hA).add (isSelfAdjoint_potentialOp V)

private lemma nontrivial_l2_lattice (d : ℕ) : Nontrivial (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :=
  ⟨⟨lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 0 1, 0, fun h ↦ by
    have h0 := congrArg (fun f : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ↦ f 0) h
    simp at h0⟩⟩

/-- Spectral enclosure: for any long-range kernel `A` and real potential `V`, there exists `K > 1`
such that `spectrum ℂ (longRangeOp A V) ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1)`. -/
theorem exists_spectrum_longRangeOp_subset {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (V : (Fin d → ℤ) → ℝ) :
    ∃ K : ℝ, 1 < K ∧
      spectrum ℂ (longRangeOp A V) ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1) := by
  have : Nontrivial (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) := nontrivial_l2_lattice d
  refine ⟨‖longRangeOp A V‖ + 2, by linarith [norm_nonneg (longRangeOp A V)], fun z hz ↦ ?_⟩
  have hre : z = (z.re : ℂ) := (isSelfAdjoint_longRangeOp hA V).mem_spectrum_eq_re hz
  have hnorm : |z.re| ≤ ‖longRangeOp A V‖ := by
    have h1 := spectrum.norm_le_norm_of_mem hz
    rw [hre, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  refine ⟨z.re, ⟨by linarith [abs_le.1 hnorm], by linarith [abs_le.1 hnorm]⟩, hre.symm⟩

/-! ### 2. Elementary Regions (`\mathcal{E}_N^0` and `\mathcal{E}_N`) -/

/-- Coordinate-wise quadrant cut constraint (`< 0`, `> 0`, or unconstrained) defining elementary
regions in `ℤ^d`. -/
inductive CornerCut : Type
  | ltZero
  | gtZero
  | none
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `CornerCut` with three elements. -/
instance instFintypeCornerCut : Fintype CornerCut where
  elems := {.ltZero, .gtZero, .none}
  complete := fun c ↦ by cases c <;> simp

/-- Satisfaction predicate for a `CornerCut` constraint on an integer coordinate. -/
@[expose] def CornerCut.Sat : CornerCut → ℤ → Prop
  | .ltZero, x => x < 0
  | .gtZero, x => 0 < x
  | .none, _ => True

/-- Decidability of `CornerCut.Sat`. -/
instance instDecidableSatCornerCut (c : CornerCut) (x : ℤ) : Decidable (c.Sat x) := by
  cases c <;> dsimp [CornerCut.Sat] <;> infer_instance

@[simp] lemma CornerCut.sat_ltZero (x : ℤ) : CornerCut.ltZero.Sat x ↔ x < 0 := Iff.rfl

@[simp] lemma CornerCut.sat_gtZero (x : ℤ) : CornerCut.gtZero.Sat x ↔ 0 < x := Iff.rfl

@[simp] lemma CornerCut.sat_none (x : ℤ) : CornerCut.none.Sat x ↔ True := Iff.rfl

private lemma card_cornerCut : Fintype.card CornerCut = 3 := by
  let e : CornerCut ≃ Fin 3 :=
    { toFun := fun | .ltZero => 0 | .gtZero => 1 | .none => 2
      invFun := fun i => match i.1 with | 0 => .ltZero | 1 => .gtZero | _ => .none
      left_inv := fun c => by cases c <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  simpa using Fintype.card_congr e

/-- Centered integer lattice box `[-N, N]^d` in `Fin d → ℤ`. -/
def latticeBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Definitional equality for `latticeBox`. -/
lemma latticeBox_def (d N : ℕ) :
    latticeBox d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) := by rfl

/-- Coordinatewise membership characterization of `latticeBox d N`. -/
@[simp, grind =]
lemma mem_latticeBox_iff {d N : ℕ} {n : Fin d → ℤ} :
    n ∈ latticeBox d N ↔ ∀ i : Fin d, -(N : ℤ) ≤ n i ∧ n i ≤ N := by
  simp [latticeBox_def]

/-- Norm characterization of `latticeBox d N`: `n ∈ latticeBox d N ↔ ‖n‖ ≤ (N : ℝ)`. -/
lemma mem_latticeBox_iff_norm_le {d N : ℕ} {n : Fin d → ℤ} :
    n ∈ latticeBox d N ↔ ‖n‖ ≤ (N : ℝ) := by
  rw [mem_latticeBox_iff, Pi.norm_def, show (N : ℝ) = ((N : NNReal) : ℝ) by simp,
    NNReal.coe_le_coe, Finset.sup_le_iff]
  constructor
  · intro h i _
    have h1 : |n i| ≤ (N : ℤ) := abs_le.2 (h i)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Int.norm_eq_abs]
    simpa using (show (|n i| : ℝ) ≤ (N : ℝ) by exact_mod_cast h1)
  · intro h i
    have hi := h i (Finset.mem_univ i)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Int.norm_eq_abs] at hi
    have h1 : |n i| ≤ (N : ℤ) := by exact_mod_cast (by simpa using hi : (|n i| : ℝ) ≤ (N : ℝ))
    exact abs_le.1 h1

/-- Corner subset of `latticeBox d N` removed by a coordinate cut configuration `ς`. -/
def cornerSet (d N : ℕ) (ς : Fin d → CornerCut) : Finset (Fin d → ℤ) :=
  (latticeBox d N).filter fun n ↦ ∀ i, (ς i).Sat (n i)

/-- Definitional equality for `cornerSet`. -/
lemma cornerSet_def (d N : ℕ) (ς : Fin d → CornerCut) :
    cornerSet d N ς = (latticeBox d N).filter fun n ↦ ∀ i, (ς i).Sat (n i) := by rfl

/-- Membership characterization of `cornerSet d N ς`. -/
@[simp, grind =]
lemma mem_cornerSet_iff {d N : ℕ} {ς : Fin d → CornerCut} {n : Fin d → ℤ} :
    n ∈ cornerSet d N ς ↔ n ∈ latticeBox d N ∧ ∀ i, (ς i).Sat (n i) := by
  simp [cornerSet_def]

/-- The finite collection `\mathcal{E}_N^0` of centered elementary regions of size `N` in `ℤ^d`. -/
def centeredElementaryRegions (d N : ℕ) : Finset (Finset (Fin d → ℤ)) :=
  if d ≤ 1 then {latticeBox d N}
  else
    insert (latticeBox d N)
      ((Finset.univ.filter fun ς : Fin d → CornerCut ↦
          2 ≤ (Finset.univ.filter fun i ↦ ς i ≠ .none).card).image
        fun ς ↦ latticeBox d N \ cornerSet d N ς)

/-- Definitional equality for `centeredElementaryRegions`. -/
lemma centeredElementaryRegions_def (d N : ℕ) :
    centeredElementaryRegions d N =
      if d ≤ 1 then {latticeBox d N}
      else
        insert (latticeBox d N)
          ((Finset.univ.filter fun ς : Fin d → CornerCut ↦
              2 ≤ (Finset.univ.filter fun i ↦ ς i ≠ .none).card).image
            fun ς ↦ latticeBox d N \ cornerSet d N ς) := by rfl

/-- The collection `\mathcal{E}_N` of all translates `n + Q` (`Q ∈ \mathcal{E}_N^0`) in `ℤ^d`. -/
def elementaryRegions (d N : ℕ) : Set (Finset (Fin d → ℤ)) :=
  {Λ : Finset (Fin d → ℤ) | ∃ n : Fin d → ℤ, ∃ Q ∈ centeredElementaryRegions d N,
    Λ = Q.image (fun q ↦ n + q)}

/-- Definitional equality for `elementaryRegions`. -/
lemma elementaryRegions_def (d N : ℕ) :
    elementaryRegions d N = {Λ : Finset (Fin d → ℤ) | ∃ n : Fin d → ℤ,
      ∃ Q ∈ centeredElementaryRegions d N, Λ = Q.image (fun q ↦ n + q)} := by rfl

/-- Membership characterization for `elementaryRegions d N`. -/
@[simp, grind =]
lemma mem_elementaryRegions_iff {d N : ℕ} {Λ : Finset (Fin d → ℤ)} :
    Λ ∈ elementaryRegions d N ↔
      ∃ n : Fin d → ℤ, ∃ Q ∈ centeredElementaryRegions d N, Λ = Q.image (fun q ↦ n + q) := by
  rfl

/-- Every centered elementary region contains the origin `0`. -/
theorem zero_mem_of_mem_centeredElementaryRegions {d N : ℕ} {Q : Finset (Fin d → ℤ)}
    (hQ : Q ∈ centeredElementaryRegions d N) : (0 : Fin d → ℤ) ∈ Q := by
  have h0box : (0 : Fin d → ℤ) ∈ latticeBox d N :=
    mem_latticeBox_iff.2 fun _ ↦ by
      simp only [Pi.zero_apply]
      exact ⟨by omega, by omega⟩
  rw [centeredElementaryRegions_def] at hQ
  split_ifs at hQ with hd
  · rw [Finset.mem_singleton] at hQ; exact hQ ▸ h0box
  · rcases Finset.mem_insert.1 hQ with rfl | himg
    · exact h0box
    · obtain ⟨ς, hς, rfl⟩ := Finset.mem_image.1 himg
      rw [Finset.mem_sdiff, mem_cornerSet_iff, not_and]
      refine ⟨h0box, fun _ hsat ↦ ?_⟩
      have hne : (Finset.univ.filter fun i ↦ ς i ≠ .none).Nonempty := by
        rw [← Finset.card_pos]
        exact lt_of_lt_of_le (by omega) (Finset.mem_filter.1 hς).2
      obtain ⟨i, hi⟩ := hne
      have hi' : ς i ≠ .none := (Finset.mem_filter.1 hi).2
      have hsi := hsat i
      cases hci : ς i <;> simp [hci] at hi' hsi

/-- Every centered elementary region of size `N` is contained in `latticeBox d N`. -/
theorem subset_latticeBox_of_mem_centeredElementaryRegions {d N : ℕ} {Q : Finset (Fin d → ℤ)}
    (hQ : Q ∈ centeredElementaryRegions d N) : Q ⊆ latticeBox d N := by
  rw [centeredElementaryRegions_def] at hQ
  split_ifs at hQ with hd
  · rw [Finset.mem_singleton] at hQ; exact hQ ▸ Finset.Subset.rfl
  · rcases Finset.mem_insert.1 hQ with rfl | himg
    · exact Finset.Subset.rfl
    · obtain ⟨ς, _, rfl⟩ := Finset.mem_image.1 himg
      exact Finset.sdiff_subset

/-- Cardinality bound `(centeredElementaryRegions d N).card ≤ 3 ^ d + 1`. -/
theorem card_centeredElementaryRegions_le (d N : ℕ) :
    (centeredElementaryRegions d N).card ≤ 3 ^ d + 1 := by
  rw [centeredElementaryRegions_def]
  split_ifs with hd
  · rw [Finset.card_singleton]; exact Nat.le_add_left 1 (3 ^ d)
  · calc (insert (latticeBox d N) ((Finset.univ.filter fun ς : Fin d → CornerCut ↦
            2 ≤ (Finset.univ.filter fun i ↦ ς i ≠ .none).card).image
            fun ς ↦ latticeBox d N \ cornerSet d N ς)).card
        ≤ ((Finset.univ.filter fun ς : Fin d → CornerCut ↦
            2 ≤ (Finset.univ.filter fun i ↦ ς i ≠ .none).card).image
            fun ς ↦ latticeBox d N \ cornerSet d N ς).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ.filter fun ς : Fin d → CornerCut ↦
            2 ≤ (Finset.univ.filter fun i ↦ ς i ≠ .none).card).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ (Finset.univ : Finset (Fin d → CornerCut)).card + 1 :=
          Nat.add_le_add_right (Finset.card_filter_le _ _) 1
      _ = 3 ^ d + 1 := by
          rw [Finset.card_univ, Fintype.card_fun, card_cornerCut, Fintype.card_fin]

/-- Any translate `n + Q` of a centered elementary region `Q` contains `n`. -/
theorem mem_translate_self_of_mem_centeredElementaryRegions {d N : ℕ} {Q : Finset (Fin d → ℤ)}
    (hQ : Q ∈ centeredElementaryRegions d N) (n : Fin d → ℤ) :
    n ∈ Q.image (fun q ↦ n + q) :=
  Finset.mem_image.2 ⟨0, zero_mem_of_mem_centeredElementaryRegions hQ, add_zero n⟩

/-! ### 3. Restricted Resolvents (`G_Λ(z)`), Poisson Identity, and Class `SG_N` -/

private def subspaceInclFun {d : ℕ} (Λ : Set (Fin d → ℤ))
    (u : lp (fun _ : Λ ↦ ℂ) 2) (n : Fin d → ℤ) : ℂ := by
  classical
  exact if h : n ∈ Λ then u ⟨n, h⟩ else 0

private lemma subspaceInclFun_of_mem {d : ℕ} {Λ : Set (Fin d → ℤ)}
    (u : lp (fun _ : Λ ↦ ℂ) 2) {n : Fin d → ℤ} (hn : n ∈ Λ) :
    subspaceInclFun Λ u n = u ⟨n, hn⟩ := by
  classical
  unfold subspaceInclFun
  exact dite_eq_left_of_eq_true (eq_true hn)

private lemma subspaceInclFun_of_notMem {d : ℕ} {Λ : Set (Fin d → ℤ)}
    (u : lp (fun _ : Λ ↦ ℂ) 2) {n : Fin d → ℤ} (hn : n ∉ Λ) :
    subspaceInclFun Λ u n = 0 := by
  classical
  unfold subspaceInclFun
  exact dite_eq_right hn

private lemma sum_subspaceInclFun_norm_sq {d : ℕ} (Λ : Set (Fin d → ℤ))
    (u : lp (fun _ : Λ ↦ ℂ) 2) (t : Finset (Fin d → ℤ)) :
    ∑ n ∈ t, ‖subspaceInclFun Λ u n‖ ^ 2 =
      ∑ x ∈ t.preimage Subtype.val Subtype.val_injective.injOn, ‖u x‖ ^ 2 := by
  classical
  rw [← Finset.sum_filter_of_ne (p := (· ∈ Λ))
    (by intro n _ hne; by_contra hnot; exact hne (by simp [subspaceInclFun_of_notMem u hnot]))]
  refine (Finset.sum_bij (fun (x : Λ) _ ↦ x.1)
    (fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_preimage.1 hx, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun n hn ↦ ⟨⟨n, (Finset.mem_filter.1 hn).2⟩,
      Finset.mem_preimage.2 (Finset.mem_filter.1 hn).1, rfl⟩)
    (fun x _ ↦ by rw [subspaceInclFun_of_mem u x.2])).symm

private lemma memℓp_subspaceIncl {d : ℕ} (Λ : Set (Fin d → ℤ))
    (u : lp (fun _ : Λ ↦ ℂ) 2) : Memℓp (subspaceInclFun Λ u) 2 := by
  refine memℓp_gen' (C := ‖u‖ ^ 2) fun t ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [sum_subspaceInclFun_norm_sq]
  exact ((summable_lp_norm_sq u).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq (tsum_lp_norm_sq u)

/-- Isometric subspace inclusion `ι_Λ : ℓ²(Λ; ℂ) →ₗᵢ[ℂ] ℓ²(ℤ^d; ℂ)` extending by `0` off `Λ`. -/
def latticeSubspaceIncl {d : ℕ} (Λ : Set (Fin d → ℤ)) :
    lp (fun _ : Λ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun u := ⟨subspaceInclFun Λ u, memℓp_subspaceIncl Λ u⟩
  map_add' u v := by
    ext n
    by_cases hn : n ∈ Λ
    · change subspaceInclFun Λ (u + v) n = subspaceInclFun Λ u n + subspaceInclFun Λ v n
      rw [subspaceInclFun_of_mem _ hn, subspaceInclFun_of_mem _ hn, subspaceInclFun_of_mem _ hn]
      rfl
    · change subspaceInclFun Λ (u + v) n = subspaceInclFun Λ u n + subspaceInclFun Λ v n
      rw [subspaceInclFun_of_notMem _ hn, subspaceInclFun_of_notMem _ hn,
        subspaceInclFun_of_notMem _ hn, add_zero]
  map_smul' c u := by
    ext n
    by_cases hn : n ∈ Λ
    · change subspaceInclFun Λ (c • u) n = c * subspaceInclFun Λ u n
      rw [subspaceInclFun_of_mem _ hn, subspaceInclFun_of_mem _ hn]; rfl
    · change subspaceInclFun Λ (c • u) n = c * subspaceInclFun Λ u n
      rw [subspaceInclFun_of_notMem _ hn, subspaceInclFun_of_notMem _ hn, mul_zero]
  norm_map' u := by
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg u) fun t ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      change ∑ n ∈ t, ‖subspaceInclFun Λ u n‖ ^ 2 ≤ ‖u‖ ^ 2
      rw [sum_subspaceInclFun_norm_sq]
      exact ((summable_lp_norm_sq u).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq
        (tsum_lp_norm_sq u)
    · refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) fun s ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      let w : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := ⟨subspaceInclFun Λ u, memℓp_subspaceIncl Λ u⟩
      have hsum_eq : ∑ x ∈ s, ‖u x‖ ^ 2 = ∑ n ∈ s.image Subtype.val, ‖w n‖ ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
        exact Finset.sum_congr rfl fun x _ ↦ by
          change ‖u x‖ ^ 2 = ‖subspaceInclFun Λ u x.1‖ ^ 2
          rw [subspaceInclFun_of_mem u x.2]
      exact hsum_eq.trans_le (((summable_lp_norm_sq w).sum_le_tsum _
        (fun _ _ ↦ sq_nonneg _)).trans_eq (tsum_lp_norm_sq w))

/-- Coordinate evaluation of `latticeSubspaceIncl Λ u` at `n ∈ Λ`. -/
@[simp, grind =]
theorem latticeSubspaceIncl_apply_of_mem {d : ℕ} {Λ : Set (Fin d → ℤ)}
    (u : lp (fun _ : Λ ↦ ℂ) 2) {n : Fin d → ℤ} (hn : n ∈ Λ) :
    latticeSubspaceIncl Λ u n = u ⟨n, hn⟩ :=
  subspaceInclFun_of_mem u hn

/-- Coordinate evaluation of `latticeSubspaceIncl Λ u` at `n ∉ Λ`. -/
@[simp, grind =]
theorem latticeSubspaceIncl_apply_of_notMem {d : ℕ} {Λ : Set (Fin d → ℤ)}
    (u : lp (fun _ : Λ ↦ ℂ) 2) {n : Fin d → ℤ} (hn : n ∉ Λ) :
    latticeSubspaceIncl Λ u n = 0 :=
  subspaceInclFun_of_notMem u hn

private lemma latticeSubspaceIncl_single {d : ℕ} (Λ : Set (Fin d → ℤ)) (x : Λ) (c : ℂ) :
    latticeSubspaceIncl Λ (lp.single 2 x c) = lp.single 2 x.1 c := by
  classical
  ext n
  by_cases hn : n ∈ Λ
  · rw [latticeSubspaceIncl_apply_of_mem _ hn]
    by_cases hnx : n = x.1
    · subst hnx
      have hx' : (⟨x.1, hn⟩ : Λ) = x := Subtype.ext rfl
      rw [hx', lp.single_apply_self, lp.single_apply_self]
    · have hx' : (⟨n, hn⟩ : Λ) ≠ x := fun h ↦ hnx (congrArg Subtype.val h)
      rw [lp.single_apply_ne (E := fun _ : Λ ↦ ℂ) 2 x c hx',
        lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 x.1 c hnx]
  · have hne : n ≠ x.1 := fun h ↦ hn (h ▸ x.2)
    rw [latticeSubspaceIncl_apply_of_notMem _ hn,
      lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 x.1 c hne]

/-- Orthogonal restriction operator `R_Λ = ι_Λ^* : ℓ²(ℤ^d; ℂ) →L[ℂ] ℓ²(Λ; ℂ)`. -/
def latticeRestriction {d : ℕ} (Λ : Set (Fin d → ℤ)) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Λ ↦ ℂ) 2 :=
  ContinuousLinearMap.adjoint (latticeSubspaceIncl Λ).toContinuousLinearMap

/-- Definitional equality for `latticeRestriction`. -/
lemma latticeRestriction_def {d : ℕ} (Λ : Set (Fin d → ℤ)) :
    latticeRestriction Λ =
      ContinuousLinearMap.adjoint (latticeSubspaceIncl Λ).toContinuousLinearMap := by rfl

/-- Coordinate evaluation `(latticeRestriction Λ u) x = u x.1`. -/
@[simp]
theorem latticeRestriction_apply {d : ℕ} (Λ : Set (Fin d → ℤ))
    (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (x : Λ) :
    latticeRestriction Λ u x = u x.1 := by
  classical
  have h1 : ⟪lp.single 2 x (1 : ℂ), latticeRestriction Λ u⟫_ℂ = latticeRestriction Λ u x := by
    simp [lp.inner_single_left]
  rw [← h1, latticeRestriction_def, ContinuousLinearMap.adjoint_inner_right]
  change ⟪latticeSubspaceIncl Λ (lp.single 2 x (1 : ℂ)), u⟫_ℂ = _
  rw [latticeSubspaceIncl_single]
  simp [lp.inner_single_left]

/-- Left inverse identity `R_Λ ∘ ι_Λ = id` on `ℓ²(Λ; ℂ)`. -/
@[simp]
theorem latticeRestriction_comp_incl {d : ℕ} (Λ : Set (Fin d → ℤ)) :
    (latticeRestriction Λ).comp (latticeSubspaceIncl Λ).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (lp (fun _ : Λ ↦ ℂ) 2) := by
  ext u x; simp

/-- Orthogonal splitting `u = ι_Λ (R_Λ u) + ι_{Λᶜ} (R_{Λᶜ} u)`. -/
theorem latticeSubspaceIncl_restriction_add_compl {d : ℕ} (Λ : Set (Fin d → ℤ))
    (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    latticeSubspaceIncl Λ (latticeRestriction Λ u) +
      latticeSubspaceIncl Λᶜ (latticeRestriction Λᶜ u) = u := by
  ext n
  rw [lp.coeFn_add, Pi.add_apply]
  by_cases hn : n ∈ Λ
  · have hnc : n ∉ Λᶜ := Set.notMem_compl_iff.2 hn
    rw [latticeSubspaceIncl_apply_of_mem _ hn,
      latticeSubspaceIncl_apply_of_notMem _ hnc, latticeRestriction_apply, add_zero]
  · rw [latticeSubspaceIncl_apply_of_notMem _ hn,
      latticeSubspaceIncl_apply_of_mem _ (show n ∈ Λᶜ from hn), latticeRestriction_apply, zero_add]

/-- Operator-norm contraction bound `‖latticeRestriction Λ‖ ≤ 1`. -/
theorem norm_latticeRestriction_le_one {d : ℕ} (Λ : Set (Fin d → ℤ)) :
    ‖latticeRestriction Λ‖ ≤ 1 := by
  rw [latticeRestriction_def, LinearIsometryEquiv.norm_map]
  exact (latticeSubspaceIncl Λ).norm_toContinuousLinearMap_le

/-- Compressed (restricted) operator `H_Λ = R_Λ H ι_Λ` on `ℓ²(Λ; ℂ)`. -/
def restrictedOp {d : ℕ} (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (Λ : Set (Fin d → ℤ)) : lp (fun _ : Λ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Λ ↦ ℂ) 2 :=
  H.compression (latticeSubspaceIncl Λ).toContinuousLinearMap

/-- Definitional equality for `restrictedOp`. -/
lemma restrictedOp_def {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (Λ : Set (Fin d → ℤ)) :
    restrictedOp H Λ = H.compression (latticeSubspaceIncl Λ).toContinuousLinearMap := by rfl

/-- Evaluation formula `restrictedOp H Λ u = latticeRestriction Λ (H (latticeSubspaceIncl Λ u))`.
-/
@[simp]
theorem restrictedOp_apply {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (Λ : Set (Fin d → ℤ)) (u : lp (fun _ : Λ ↦ ℂ) 2) :
    restrictedOp H Λ u = latticeRestriction Λ (H (latticeSubspaceIncl Λ u)) := by
  rw [restrictedOp_def, ContinuousLinearMap.compression_apply, latticeRestriction_def]
  rfl

/-- Self-adjointness is preserved by compression to any lattice subset `Λ`. -/
theorem isSelfAdjoint_restrictedOp {d : ℕ}
    {H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) (Λ : Set (Fin d → ℤ)) : IsSelfAdjoint (restrictedOp H Λ) := by
  rw [restrictedOp_def, ContinuousLinearMap.compression_def]
  exact hH.adjoint_conj (latticeSubspaceIncl Λ).toContinuousLinearMap

/-- Compression of `H - z • id` equals `restrictedOp H Λ - z • id`. -/
theorem restrictedOp_sub_smul_id {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (Λ : Set (Fin d → ℤ)) (z : ℂ) :
    restrictedOp (H - z • ContinuousLinearMap.id ℂ _) Λ =
      restrictedOp H Λ - z • ContinuousLinearMap.id ℂ _ := by
  ext u x
  rw [restrictedOp_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
    sub_apply, smul_apply, ContinuousLinearMap.id_apply, restrictedOp_apply,
    lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_smul, Pi.smul_apply, latticeRestriction_apply, latticeRestriction_apply,
    latticeSubspaceIncl_apply_of_mem _ x.2]

/-- Restricted Green's operator `G_Λ(z) = (H_Λ - z I)^{-1}` on `ℓ²(Λ; ℂ)`. -/
def greenOp {d : ℕ} (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (Λ : Set (Fin d → ℤ)) (z : ℂ) : lp (fun _ : Λ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Λ ↦ ℂ) 2 :=
  saResolvent (restrictedOp H Λ) z

/-- Definitional equality for `greenOp`. -/
lemma greenOp_def {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (Λ : Set (Fin d → ℤ)) (z : ℂ) :
    greenOp H Λ z = saResolvent (restrictedOp H Λ) z := by rfl

/-- Matrix element `G_Λ(z)(n, n') = ⟪δ_n, G_Λ(z) δ_{n'}⟫` (totalized to `0` if `n ∉ Λ` or
`n' ∉ Λ`). -/
def greenEntry {d : ℕ} (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (Λ : Set (Fin d → ℤ)) (z : ℂ) (n n' : Fin d → ℤ) : ℂ := by
  classical
  exact if h : n ∈ Λ ∧ n' ∈ Λ then
    ⟪lp.single (E := fun _ : Λ ↦ ℂ) 2 ⟨n, h.1⟩ 1,
      greenOp H Λ z (lp.single (E := fun _ : Λ ↦ ℂ) 2 ⟨n', h.2⟩ 1)⟫_ℂ
  else 0

/-- Evaluation of `greenEntry` on sites `n, n' ∈ Λ`. -/
theorem greenEntry_apply_of_mem {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    {Λ : Set (Fin d → ℤ)} (z : ℂ) {n n' : Fin d → ℤ} (hn : n ∈ Λ) (hn' : n' ∈ Λ) :
    greenEntry H Λ z n n' =
      (greenOp H Λ z (lp.single (E := fun _ : Λ ↦ ℂ) 2 ⟨n', hn'⟩ 1)) ⟨n, hn⟩ := by
  classical
  change (if h : n ∈ Λ ∧ n' ∈ Λ then _ else 0) = _
  rw [dite_eq_left_of_eq_true (eq_true ⟨hn, hn'⟩)]
  simp [lp.inner_single_left]

/-- Operator-norm bound `‖greenOp H Λ z‖ ≤ |z.im|⁻¹` for self-adjoint `H` and `z.im ≠ 0`. -/
theorem norm_greenOp_le {d : ℕ}
    {H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) (Λ : Set (Fin d → ℤ)) {z : ℂ} (hz : z.im ≠ 0) :
    ‖greenOp H Λ z‖ ≤ |z.im|⁻¹ :=
  norm_saResolvent_le (isSelfAdjoint_restrictedOp hH Λ) hz

/-- Matrix-element bound `‖greenEntry H Λ z n n'‖ ≤ ‖greenOp H Λ z‖`. -/
theorem norm_greenEntry_le_norm_greenOp {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (Λ : Set (Fin d → ℤ)) (z : ℂ) (n n' : Fin d → ℤ) :
    ‖greenEntry H Λ z n n'‖ ≤ ‖greenOp H Λ z‖ := by
  classical
  by_cases h : n ∈ Λ ∧ n' ∈ Λ
  · rw [greenEntry_apply_of_mem H z h.1 h.2]
    have hsingle : ‖lp.single (E := fun _ : Λ ↦ ℂ) 2 ⟨n', h.2⟩ (1 : ℂ)‖ = 1 := by
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    calc ‖greenOp H Λ z (lp.single (E := fun _ : Λ ↦ ℂ) 2 ⟨n', h.2⟩ 1) ⟨n, h.1⟩‖
        ≤ ‖greenOp H Λ z (lp.single (E := fun _ : Λ ↦ ℂ) 2 ⟨n', h.2⟩ 1)‖ :=
          lp.norm_apply_le_norm (by norm_num) _ _
      _ ≤ ‖greenOp H Λ z‖ * ‖lp.single (E := fun _ : Λ ↦ ℂ) 2 ⟨n', h.2⟩ (1 : ℂ)‖ :=
          (greenOp H Λ z).le_opNorm _
      _ = ‖greenOp H Λ z‖ := by rw [hsingle, mul_one]
  · change ‖if h' : n ∈ Λ ∧ n' ∈ Λ then _ else 0‖ ≤ _
    rw [dite_eq_right h, norm_zero]
    exact norm_nonneg _

/-- **Geometric resolvent (Poisson) identity on an arbitrary subset `Λ ⊆ ℤ^d`**: if
`u = saResolvent (longRangeOp A V) z φ` with `φ = 0` on `Λ`, then
`R_Λ u = - G_Λ(z) (R_Λ (longRangeHoppingOp A) (ι_{Λᶜ} (R_{Λᶜ} u)))`. -/
theorem latticeRestriction_saResolvent_longRangeOp_eq {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {z : ℂ} (hz : z.im ≠ 0) {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (Λ : Set (Fin d → ℤ)) (hφ : ∀ x ∈ Λ, φ x = 0) :
    let u := saResolvent (longRangeOp A V) z φ
    latticeRestriction Λ u =
      -greenOp (longRangeOp A V) Λ z
        (latticeRestriction Λ (longRangeHoppingOp A
          (latticeSubspaceIncl Λᶜ (latticeRestriction Λᶜ u)))) := by
  intro u
  let Iall := ContinuousLinearMap.id ℂ (lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
  let Isub := ContinuousLinearMap.id ℂ (lp (fun _ : Λ ↦ ℂ) 2)
  have hH : IsSelfAdjoint (longRangeOp A V) := isSelfAdjoint_longRangeOp hA V
  have hres : (longRangeOp A V - z • Iall) u = φ := sub_apply_saResolvent hH hz φ
  have hRφ : latticeRestriction Λ φ = 0 := by
    ext x; rw [latticeRestriction_apply, lp.coeFn_zero, Pi.zero_apply]; exact hφ x.1 x.2
  have hpot_compl : latticeRestriction Λ (potentialOp V
      (latticeSubspaceIncl Λᶜ (latticeRestriction Λᶜ u))) = 0 := by
    ext x
    rw [latticeRestriction_apply, potentialOp_apply hV,
      latticeSubspaceIncl_apply_of_notMem _ (Set.notMem_compl_iff.2 x.2), mul_zero,
      lp.coeFn_zero, Pi.zero_apply]
  have hid_compl : latticeRestriction Λ
      (latticeSubspaceIncl Λᶜ (latticeRestriction Λᶜ u)) = 0 := by
    ext x
    rw [latticeRestriction_apply,
      latticeSubspaceIncl_apply_of_notMem _ (Set.notMem_compl_iff.2 x.2),
      lp.coeFn_zero, Pi.zero_apply]
  have hsplit : (restrictedOp (longRangeOp A V) Λ - z • Isub) (latticeRestriction Λ u) +
      latticeRestriction Λ (longRangeHoppingOp A
        (latticeSubspaceIncl Λᶜ (latticeRestriction Λᶜ u))) = 0 := by
    have h0 : latticeRestriction Λ ((longRangeOp A V - z • Iall) u) = 0 := by
      rw [hres, hRφ]
    rw [← latticeSubspaceIncl_restriction_add_compl Λ u, map_add, map_add] at h0
    have h1 : latticeRestriction Λ ((longRangeOp A V - z • Iall)
        (latticeSubspaceIncl Λ (latticeRestriction Λ u))) =
        (restrictedOp (longRangeOp A V) Λ - z • Isub) (latticeRestriction Λ u) := by
      rw [← restrictedOp_sub_smul_id, restrictedOp_apply]
    have h2 : latticeRestriction Λ ((longRangeOp A V - z • Iall)
        (latticeSubspaceIncl Λᶜ (latticeRestriction Λᶜ u))) =
        latticeRestriction Λ (longRangeHoppingOp A
          (latticeSubspaceIncl Λᶜ (latticeRestriction Λᶜ u))) := by
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul, hid_compl,
        smul_zero, sub_zero, longRangeOp_def, add_apply, map_add, hpot_compl, add_zero]
    rw [h1, h2] at h0
    exact h0
  have heq : (restrictedOp (longRangeOp A V) Λ - z • Isub) (latticeRestriction Λ u) =
      -latticeRestriction Λ (longRangeHoppingOp A
        (latticeSubspaceIncl Λᶜ (latticeRestriction Λᶜ u))) := eq_neg_of_add_eq_zero_left hsplit
  calc latticeRestriction Λ u
      = greenOp (longRangeOp A V) Λ z
          ((restrictedOp (longRangeOp A V) Λ - z • Isub) (latticeRestriction Λ u)) :=
        (saResolvent_sub_apply (isSelfAdjoint_restrictedOp hH Λ) hz _).symm
    _ = -greenOp (longRangeOp A V) Λ z
          (latticeRestriction Λ (longRangeHoppingOp A
            (latticeSubspaceIncl Λᶜ (latticeRestriction Λᶜ u)))) := by
        rw [heq, map_neg]

/-- Norm corollary of the Poisson identity on an arbitrary subset `Λ ⊆ ℤ^d`. -/
theorem norm_latticeRestriction_saResolvent_longRangeOp_le {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {z : ℂ} (hz : z.im ≠ 0) {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (Λ : Set (Fin d → ℤ)) (hφ : ∀ x ∈ Λ, φ x = 0) :
    let u := saResolvent (longRangeOp A V) z φ
    ‖latticeRestriction Λ u‖ ≤ |z.im|⁻¹ *
      ‖latticeRestriction Λ (longRangeHoppingOp A
        (latticeSubspaceIncl Λᶜ (latticeRestriction Λᶜ u)))‖ := by
  intro u
  rw [latticeRestriction_saResolvent_longRangeOp_eq hA hV hz Λ hφ, norm_neg]
  calc ‖greenOp (longRangeOp A V) Λ z _‖
      ≤ ‖greenOp (longRangeOp A V) Λ z‖ * _ := (greenOp _ _ _).le_opNorm _
    _ ≤ |z.im|⁻¹ * _ := mul_le_mul_of_nonneg_right
        (norm_greenOp_le (isSelfAdjoint_longRangeOp hA V) Λ hz) (norm_nonneg _)

/-- **Pointwise Poisson identity on a finite subset `Q : Finset (Fin d → ℤ)`**: if
`u = saResolvent (longRangeOp A V) z φ`, `n ∈ Q`, and `φ = 0` on `Q`, then
`u n = - ∑ y ∈ Q, G_Q(z)(n, y) * ∑'_{w ∉ Q} A(y, w) u(w)`. -/
theorem saResolvent_longRangeOp_apply_eq_sum_greenEntry {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {z : ℂ} (hz : z.im ≠ 0) {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    {Q : Finset (Fin d → ℤ)} (hφ : ∀ x ∈ Q, φ x = 0) {n : Fin d → ℤ} (hn : n ∈ Q) :
    let u := saResolvent (longRangeOp A V) z φ
    u n = -∑ y ∈ Q, greenEntry (longRangeOp A V) (Q : Set (Fin d → ℤ)) z n y *
      (∑' w : {w : Fin d → ℤ // w ∉ Q}, A y w.1 * u w.1) := by
  classical
  intro u
  set v : lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 :=
    latticeRestriction (Q : Set (Fin d → ℤ)) (longRangeHoppingOp A
      (latticeSubspaceIncl (Q : Set (Fin d → ℤ))ᶜ
        (latticeRestriction (Q : Set (Fin d → ℤ))ᶜ u)))
  have hpois := latticeRestriction_saResolvent_longRangeOp_eq hA hV hz (Q : Set (Fin d → ℤ))
    (fun x hx ↦ hφ x (Finset.mem_coe.1 hx))
  have hv_expand : v = ∑ y ∈ Q.attach, v ⟨y.1, Finset.mem_coe.2 y.2⟩ •
      lp.single (E := fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 ⟨y.1, Finset.mem_coe.2 y.2⟩ 1 := by
    ext x
    rw [lp.coeFn_sum, Finset.sum_apply]
    have hterm : ∀ y : {y : Fin d → ℤ // y ∈ Q},
        (v ⟨y.1, Finset.mem_coe.2 y.2⟩ •
          lp.single (E := fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 ⟨y.1, Finset.mem_coe.2 y.2⟩ 1) x =
        if y = ⟨x.1, Finset.mem_coe.1 x.2⟩ then v x else 0 := by
      intro y
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hy : y = ⟨x.1, Finset.mem_coe.1 x.2⟩
      · subst hy; simp
      · have hne : x ≠ ⟨y.1, Finset.mem_coe.2 y.2⟩ := fun h ↦
          hy (Subtype.ext (congrArg Subtype.val h).symm)
        rw [ite_eq_right (fun h ↦ (hy h).elim),
          lp.single_apply_ne (E := fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 _ 1 hne, mul_zero]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  have hv_coord (y : Fin d → ℤ) (hy : y ∈ Q) :
      v ⟨y, Finset.mem_coe.2 hy⟩ = ∑' w : {w : Fin d → ℤ // w ∉ Q}, A y w.1 * u w.1 := by
    dsimp only [v]
    rw [latticeRestriction_apply, longRangeHoppingOp_apply hA]
    have hind : (fun n' : Fin d → ℤ ↦ A y n' *
        latticeSubspaceIncl (Q : Set (Fin d → ℤ))ᶜ
          (latticeRestriction (Q : Set (Fin d → ℤ))ᶜ u) n') =
        ({w : Fin d → ℤ | w ∉ Q}).indicator (fun n' ↦ A y n' * u n') := by
      ext n'
      by_cases hn' : n' ∈ Q
      · have hnot : n' ∉ (Q : Set (Fin d → ℤ))ᶜ := fun h ↦ h (Finset.mem_coe.2 hn')
        rw [latticeSubspaceIncl_apply_of_notMem _ hnot, mul_zero,
          Set.indicator_of_notMem (by simp [hn'])]
      · have hmem : n' ∈ (Q : Set (Fin d → ℤ))ᶜ := fun h ↦ hn' (Finset.mem_coe.1 h)
        rw [latticeSubspaceIncl_apply_of_mem _ hmem, latticeRestriction_apply,
          Set.indicator_of_mem (by simp [hn'])]
    rw [hind]
    exact (tsum_subtype ({w : Fin d → ℤ | w ∉ Q}) (fun n' ↦ A y n' * u n')).symm
  have hun : u n = -(greenOp (longRangeOp A V) (Q : Set (Fin d → ℤ)) z v)
      ⟨n, Finset.mem_coe.2 hn⟩ := by
    have h := congrArg (fun f : lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 ↦
      f ⟨n, Finset.mem_coe.2 hn⟩) hpois
    simpa only [latticeRestriction_apply, lp.coeFn_neg, Pi.neg_apply] using h
  rw [hun, hv_expand, map_sum, lp.coeFn_sum, Finset.sum_apply]
  congr 1
  rw [← Finset.sum_attach Q]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    greenEntry_apply_of_mem _ _ (Finset.mem_coe.2 hn) (Finset.mem_coe.2 y.2),
    hv_coord y.1 y.2, mul_comm]

/-- A finite region `Λ : Finset (Fin d → ℤ)` is strongly good of scale `N` (`SG_N`) for `(H, z)`
with parameters `(c₂, σ₁)` if `‖G_Λ(z)‖ ≤ exp (N ^ σ₁)` and
`|G_Λ(z)(n, n')| ≤ exp (-c₂ * ‖n - n'‖)` whenever `n, n' ∈ Λ` and `‖n - n'‖ ≥ N / 10`. -/
def IsStronglyGoodRegion {d : ℕ} (c₂ σ₁ : ℝ)
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (z : ℂ) (N : ℕ) (Λ : Finset (Fin d → ℤ)) : Prop :=
  ‖greenOp H (Λ : Set (Fin d → ℤ)) z‖ ≤ Real.exp ((N : ℝ) ^ σ₁) ∧
    ∀ n ∈ Λ, ∀ n' ∈ Λ, (N : ℝ) / 10 ≤ ‖n - n'‖ →
      ‖greenEntry H (Λ : Set (Fin d → ℤ)) z n n'‖ ≤ Real.exp (-c₂ * ‖n - n'‖)

/-- Definitional equality for `IsStronglyGoodRegion`. -/
lemma isStronglyGoodRegion_def {d : ℕ} (c₂ σ₁ : ℝ)
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (z : ℂ) (N : ℕ) (Λ : Finset (Fin d → ℤ)) :
    IsStronglyGoodRegion c₂ σ₁ H z N Λ =
      (‖greenOp H (Λ : Set (Fin d → ℤ)) z‖ ≤ Real.exp ((N : ℝ) ^ σ₁) ∧
        ∀ n ∈ Λ, ∀ n' ∈ Λ, (N : ℝ) / 10 ≤ ‖n - n'‖ →
          ‖greenEntry H (Λ : Set (Fin d → ℤ)) z n n'‖ ≤ Real.exp (-c₂ * ‖n - n'‖)) := by rfl

/-- Characterization of `IsStronglyGoodRegion`. -/
@[simp, grind =]
lemma isStronglyGoodRegion_iff {d : ℕ} {c₂ σ₁ : ℝ}
    {H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    {z : ℂ} {N : ℕ} {Λ : Finset (Fin d → ℤ)} :
    IsStronglyGoodRegion c₂ σ₁ H z N Λ ↔
      ‖greenOp H (Λ : Set (Fin d → ℤ)) z‖ ≤ Real.exp ((N : ℝ) ^ σ₁) ∧
        ∀ n ∈ Λ, ∀ n' ∈ Λ, (N : ℝ) / 10 ≤ ‖n - n'‖ →
          ‖greenEntry H (Λ : Set (Fin d → ℤ)) z n n'‖ ≤ Real.exp (-c₂ * ‖n - n'‖) := by rfl

/-- The finset `\mathcal{B}_{N, N₁}` of bad shifts `n ∈ [-N, N]^d` admitting a centered
elementary region `Q ∈ \mathcal{E}_{N₁}^0` whose translate `n + Q` fails `SG_{N₁}`. -/
def badShiftFinset {d : ℕ} (c₂ σ₁ : ℝ)
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (z : ℂ) (N N₁ : ℕ) : Finset (Fin d → ℤ) := by
  classical
  exact (latticeBox d N).filter fun n ↦
    ∃ Q ∈ centeredElementaryRegions d N₁,
      ¬ IsStronglyGoodRegion c₂ σ₁ H z N₁ (Q.image fun q ↦ n + q)

/-- Membership characterization of `badShiftFinset`. -/
@[simp, grind =]
theorem mem_badShiftFinset_iff {d : ℕ} {c₂ σ₁ : ℝ}
    {H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    {z : ℂ} {N N₁ : ℕ} {n : Fin d → ℤ} :
    n ∈ badShiftFinset c₂ σ₁ H z N N₁ ↔
      n ∈ latticeBox d N ∧ ∃ Q ∈ centeredElementaryRegions d N₁,
        ¬ IsStronglyGoodRegion c₂ σ₁ H z N₁ (Q.image fun q ↦ n + q) := by
  classical
  change n ∈ (latticeBox d N).filter _ ↔ _
  exact Finset.mem_filter

/-! ### 4. Non-Vacuity and Separation Witnesses -/

/-- Witness: the identically zero kernel satisfies `IsLongRangeKernel 1 1`. -/
theorem isLongRangeKernel_zero (d : ℕ) :
    IsLongRangeKernel (d := d) 1 1 (fun _ _ ↦ (0 : ℂ)) :=
  ⟨zero_lt_one, zero_lt_one, fun _ _ ↦ by rw [norm_zero]; positivity, fun _ _ ↦ by simp⟩

/-- Nonzero witness: the nearest-neighbor hopping kernel `1_{‖n - n'‖ = 1}` is a translation-
invariant long-range kernel with `C₁ = Real.exp 1` and `c₁ = 1`. -/
theorem isLongRangeKernel_nearestNeighbor (d : ℕ) :
    let A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun n n' ↦ if ‖n - n'‖ = 1 then 1 else 0
    IsLongRangeKernel (Real.exp 1) 1 A ∧ IsTranslationInvariantKernel A := by
  intro A
  refine ⟨⟨Real.exp_pos 1, zero_lt_one, fun n n' ↦ ?_, fun n n' ↦ ?_⟩, fun n n' k ↦ ?_⟩
  · dsimp only [A]; split_ifs with h
    · rw [norm_one, h, neg_one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [norm_zero]; positivity
  · dsimp only [A]; rw [norm_sub_rev n n']; split_ifs <;> simp
  · dsimp only [A]; rw [add_sub_add_right_eq_sub]

/-- Negative witness (`[NeZero d]`): the constant unit kernel fails `HasSchurBound` for all `M`. -/
theorem not_hasSchurBound_const_one {d : ℕ} [NeZero d] (M : ℝ) :
    ¬ HasSchurBound (fun _ _ : Fin d → ℤ ↦ (1 : ℂ)) M := by
  rintro ⟨_, hrow, _⟩
  obtain ⟨hs, hle⟩ := hrow 0
  obtain ⟨K, hK⟩ := exists_nat_gt M
  let ι : ℕ → (Fin d → ℤ) := fun k _ ↦ (k : ℤ)
  have hι : Function.Injective ι := fun a b h ↦ Int.ofNat.inj (congrFun h ⟨0, NeZero.pos d⟩)
  have hsum : (K : ℝ) ≤ M :=
    calc (K : ℝ) = ∑ x ∈ (Finset.range K).image ι, ‖(1 : ℂ)‖ := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hι h]; simp
      _ ≤ ∑' n' : Fin d → ℤ, ‖(1 : ℂ)‖ := hs.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
      _ ≤ M := hle
  linarith

/-- Negative witness (`[NeZero d]`): the constant unit kernel fails `IsLongRangeKernel C₁ c₁`. -/
theorem not_isLongRangeKernel_const_one {d : ℕ} [NeZero d] (C₁ c₁ : ℝ) :
    ¬ IsLongRangeKernel C₁ c₁ (fun _ _ : Fin d → ℤ ↦ (1 : ℂ)) :=
  fun h ↦ not_hasSchurBound_const_one _ (hasSchurBound_of_isLongRangeKernel h)

/-- Separation witness (`[NeZero d]`): the rank-one origin kernel `1_{n = 0 ∧ n' = 0}` satisfies
`IsLongRangeKernel 1 1` while failing `IsTranslationInvariantKernel`. -/
theorem isLongRangeKernel_and_not_isTranslationInvariantKernel_origin {d : ℕ} [NeZero d] :
    let A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun n n' ↦ if n = 0 ∧ n' = 0 then 1 else 0
    IsLongRangeKernel 1 1 A ∧ ¬ IsTranslationInvariantKernel A := by
  classical
  intro A
  refine ⟨⟨zero_lt_one, zero_lt_one, fun n n' ↦ ?_, fun n n' ↦ ?_⟩, fun htr ↦ ?_⟩
  · dsimp only [A]; split_ifs with h
    · rw [h.1, h.2, sub_self, norm_zero, mul_zero, Real.exp_zero, mul_one, norm_one]
    · rw [norm_zero]; positivity
  · dsimp only [A]
    by_cases h : n = 0 ∧ n' = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (n' = 0 ∧ n = 0) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
      simp [h, h']
  · let e₁ : Fin d → ℤ := fun _ ↦ 1
    have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h ⟨0, NeZero.pos d⟩
    have h0 := htr 0 0 e₁
    simp [A, he₁] at h0

private lemma greenOp_zero_apply {d : ℕ} (Λ : Set (Fin d → ℤ)) {z : ℂ} (hz : z.im ≠ 0)
    (v : lp (fun _ : Λ ↦ ℂ) 2) :
    greenOp (0 : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2) Λ z v =
      (-z⁻¹) • v := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hR0 : restrictedOp (0 : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] _) Λ = 0 := by ext u x; simp
  let Z : lp (fun _ : Λ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Λ ↦ ℂ) 2 := 0
  let Isub := ContinuousLinearMap.id ℂ (lp (fun _ : Λ ↦ ℂ) 2)
  rw [greenOp_def, hR0]
  have hsub : (Z - z • Isub) ((-z⁻¹) • v) = v := by
    rw [sub_apply, zero_apply, zero_sub, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      ← neg_smul, show -(z * -z⁻¹) = 1 by field_simp [hz0], one_smul]
  calc saResolvent Z z v
      = saResolvent Z z ((Z - z • Isub) ((-z⁻¹) • v)) := by rw [hsub]
    _ = (-z⁻¹) • v := saResolvent_sub_apply (IsSelfAdjoint.zero _) hz ((-z⁻¹) • v)

/-- Positive witness: `latticeBox d 10` is a strongly good region of scale `10`
for `H = 0` at `z = i`. -/
theorem isStronglyGoodRegion_zero_im_one {d : ℕ} :
    IsStronglyGoodRegion 1 1
      (0 : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
      Complex.I 10 (latticeBox d 10) := by
  classical
  refine ⟨?_, fun n hn n' hn' hdist ↦ ?_⟩
  · refine (norm_greenOp_le (IsSelfAdjoint.zero _) _ (by simp)).trans ?_
    have h1 : (1 : ℝ) ≤ Real.exp (((10 : ℕ) : ℝ) ^ (1 : ℝ)) := Real.one_le_exp (by positivity)
    simpa only [Complex.I_im, abs_one, inv_one] using h1
  · have hne : n ≠ n' := fun heq ↦ by rw [heq, sub_self, norm_zero] at hdist; norm_num at hdist
    have hne_sub : (⟨n, Finset.mem_coe.2 hn⟩ : (latticeBox d 10 : Set (Fin d → ℤ))) ≠
        ⟨n', Finset.mem_coe.2 hn'⟩ := fun h ↦ hne (congrArg Subtype.val h)
    rw [greenEntry_apply_of_mem _ _ (Finset.mem_coe.2 hn) (Finset.mem_coe.2 hn'),
      greenOp_zero_apply _ (by simp), lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply_ne _ _ _ hne_sub, mul_zero, norm_zero]
    positivity

/-- Negative witness: `latticeBox d 0` fails `IsStronglyGoodRegion 1 1` for `H = 0`
at `z = (1 / 4) * i`. -/
theorem not_isStronglyGoodRegion_zero_small_im {d : ℕ} :
    ¬ IsStronglyGoodRegion 1 1
      (0 : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
      ((1 / 4 : ℂ) * Complex.I) 0 (latticeBox d 0) := by
  classical
  rintro ⟨hnorm, _⟩
  have hzim : ((1 / 4 : ℂ) * Complex.I).im ≠ 0 := by simp
  have h0 : (0 : Fin d → ℤ) ∈ (latticeBox d 0 : Set (Fin d → ℤ)) := by simp
  let e₀ : lp (fun _ : (latticeBox d 0 : Set (Fin d → ℤ)) ↦ ℂ) 2 := lp.single 2 ⟨0, h0⟩ 1
  have he₀ : ‖e₀‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have happ : ‖greenOp (0 : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] _)
      (latticeBox d 0 : Set (Fin d → ℤ)) ((1 / 4 : ℂ) * Complex.I) e₀‖ = 4 := by
    rw [greenOp_zero_apply _ hzim, norm_smul, he₀, mul_one, norm_neg, norm_inv]; simp
  have hle : (4 : ℝ) ≤ Real.exp (((0 : ℕ) : ℝ) ^ (1 : ℝ)) :=
    calc (4 : ℝ) = _ := happ.symm
      _ ≤ ‖greenOp _ _ _‖ * ‖e₀‖ := (greenOp _ _ _).le_opNorm e₀
      _ = ‖greenOp _ _ _‖ := by rw [he₀, mul_one]
      _ ≤ Real.exp (((0 : ℕ) : ℝ) ^ (1 : ℝ)) := hnorm
  rw [Nat.cast_zero, Real.zero_rpow one_ne_zero, Real.exp_zero] at hle
  norm_num at hle

end Dynamics
