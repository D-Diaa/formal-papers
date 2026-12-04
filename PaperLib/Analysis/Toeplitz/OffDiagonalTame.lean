module

public import PaperLib.Analysis.Toeplitz.OffDiagonalOperator

/-!
# Tame Off-Diagonal Sobolev Bounds and Witnesses for Toeplitz Operators

This module extends `PaperLib.Analysis.Toeplitz.OffDiagonalOperator` with tame composition and
action estimates in weighted Sobolev norms `sobolevNorm` (`HasSobolevNorm`), together with concrete
positive and negative witnesses under standard Lean axioms:

- Pointwise off-diagonal supremum bound `diagSup_toeplitzComp_le` for `toeplitzComp`;
- Weighted Sobolev `ℓ²` space `HasSobolevNorm` and `sobolevNorm`;
- Tame composition bounds `hasOffDiagNorm_toeplitzComp` and `offDiagNorm_toeplitzComp_le`;
- Tame Sobolev action inequality `sobolevNorm_toeplitzApply_le` for `toeplitzApply`;
- Positive witnesses `witness_real_reversibilityPreserving` and `witness_real_reversible` using
  diagonal Fourier multipliers `diagKernel evenRationalSymbol` and
  `diagKernel oddImaginarySymbol`, and negative witnesses `witness_not_isToeplitzInTime`,
  `witness_not_isReversibleMatrix`, and `witness_not_isReversibilityPreservingMatrix`.
-/

public section

namespace ToeplitzOffDiag

private lemma rpow_two_mul_eq_sq (x s : ℝ) (hx : 0 ≤ x) :
    x ^ (2 * s) = (x ^ s) ^ 2 := by
  rw [mul_comm, Real.rpow_mul hx, Real.rpow_two]

section TameBounds

variable {ι : Type*}

/-- Pointwise off-diagonal supremum dominance for Toeplitz kernel composition. -/
theorem diagSup_toeplitzComp_le {K₁ K₂ : (ι → ℤ) → ℤ → ℤ → ℂ} {l : ι → ℤ} {m : ℤ}
    (h₁ : ∀ l' m', BddAbove (Set.range fun k : ℤ ↦ ‖K₁ l' (k + m') k‖))
    (h₂ : ∀ l' m', BddAbove (Set.range fun k : ℤ ↦ ‖K₂ l' (k + m') k‖))
    (hsum : Summable fun p : (ι → ℤ) × ℤ ↦
      diagSup K₁ (l - p.1) (m - p.2) * diagSup K₂ p.1 p.2) :
    diagSup (toeplitzComp K₁ K₂) l m ≤
      ∑' p : (ι → ℤ) × ℤ, diagSup K₁ (l - p.1) (m - p.2) * diagSup K₂ p.1 p.2 := by
  rw [diagSup_def]
  refine ciSup_le fun k ↦ ?_
  simp only [toeplitzComp_apply]
  let e : ((ι → ℤ) × ℤ) ≃ ((ι → ℤ) × ℤ) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight k)
  rw [← e.tsum_eq]
  have hdom : ∀ p : (ι → ℤ) × ℤ,
      ‖K₁ (l - p.1) (k + m) (p.2 + k) * K₂ p.1 (p.2 + k) k‖ ≤
        diagSup K₁ (l - p.1) (m - p.2) * diagSup K₂ p.1 p.2 := fun p ↦ by
    rw [norm_mul]
    have h1eq : (p.2 + k) + (m - p.2) = k + m := by ring
    have h2eq : k + p.2 = p.2 + k := add_comm k p.2
    have hb1 : ‖K₁ (l - p.1) (k + m) (p.2 + k)‖ ≤ diagSup K₁ (l - p.1) (m - p.2) := by
      simpa [h1eq] using norm_le_diagSup (h₁ (l - p.1) (m - p.2)) (p.2 + k)
    have hb2 : ‖K₂ p.1 (p.2 + k) k‖ ≤ diagSup K₂ p.1 p.2 := by
      simpa [h2eq] using norm_le_diagSup (h₂ p.1 p.2) k
    exact mul_le_mul hb1 hb2 (norm_nonneg _) (diagSup_nonneg _ _ _)
  have hnorm_sum : Summable fun p : (ι → ℤ) × ℤ ↦
      ‖K₁ (l - p.1) (k + m) (p.2 + k) * K₂ p.1 (p.2 + k) k‖ :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  calc
    ‖∑' p : (ι → ℤ) × ℤ, K₁ (l - (e p).1) (k + m) (e p).2 * K₂ (e p).1 (e p).2 k‖
        ≤ ∑' p : (ι → ℤ) × ℤ, ‖K₁ (l - p.1) (k + m) (p.2 + k) * K₂ p.1 (p.2 + k) k‖ := by
          simpa [e] using norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' p : (ι → ℤ) × ℤ, diagSup K₁ (l - p.1) (m - p.2) * diagSup K₂ p.1 p.2 :=
          hnorm_sum.tsum_le_tsum hdom hsum

variable [Fintype ι]

/-- Weighted Sobolev `ℓ²` summability predicate on Fourier sequences `c : (ι → ℤ) → ℤ → ℂ`. -/
def HasSobolevNorm (c : (ι → ℤ) → ℤ → ℂ) (s : ℝ) : Prop :=
  Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s) * ‖c p.1 p.2‖ ^ 2

theorem hasSobolevNorm_def (c : (ι → ℤ) → ℤ → ℂ) (s : ℝ) :
    HasSobolevNorm c s ↔
      Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s) * ‖c p.1 p.2‖ ^ 2 := by
  rfl

@[simp]
theorem hasSobolevNorm_iff (c : (ι → ℤ) → ℤ → ℂ) (s : ℝ) :
    HasSobolevNorm c s ↔
      Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s) * ‖c p.1 p.2‖ ^ 2 := by
  rfl

/-- Weighted Sobolev `ℓ²` norm of a Fourier coefficient sequence. -/
noncomputable def sobolevNorm (c : (ι → ℤ) → ℤ → ℂ) (s : ℝ) : ℝ :=
  Real.sqrt (∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (2 * s) * ‖c p.1 p.2‖ ^ 2)

theorem sobolevNorm_def (c : (ι → ℤ) → ℤ → ℂ) (s : ℝ) :
    sobolevNorm c s =
      Real.sqrt (∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (2 * s) * ‖c p.1 p.2‖ ^ 2) := by
  rfl

theorem sobolevNorm_nonneg (c : (ι → ℤ) → ℤ → ℂ) (s : ℝ) : 0 ≤ sobolevNorm c s :=
  Real.sqrt_nonneg _

theorem hasSobolevNorm_zero (s : ℝ) :
    HasSobolevNorm (0 : (ι → ℤ) → ℤ → ℂ) s := by
  rw [hasSobolevNorm_iff]
  simp [summable_zero]

theorem sobolevNorm_zero (s : ℝ) :
    sobolevNorm (0 : (ι → ℤ) → ℤ → ℂ) s = 0 := by
  rw [sobolevNorm_def]
  simp

/-- Unconditional nonzero finite-support witness for `HasSobolevNorm` and `sobolevNorm`. -/
theorem hasSobolevNorm_single_origin (s : ℝ) :
    let c : (ι → ℤ) → ℤ → ℂ := fun l j ↦ if l = 0 ∧ j = 0 then 1 else 0
    HasSobolevNorm c s ∧ sobolevNorm c s = 1 := by
  intro c
  classical
  have hfn : (fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s) * ‖c p.1 p.2‖ ^ 2) =
      fun p ↦ if p = ((0 : ι → ℤ), (0 : ℤ)) then (1 : ℝ) else 0 := by
    ext ⟨l, j⟩
    by_cases h : l = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      simp [c, freqWeight_zero]
    · have hne : (l, j) ≠ ((0 : ι → ℤ), (0 : ℤ)) := fun heq ↦ h (Prod.ext_iff.mp heq)
      simp [c, h, hne]
  constructor
  · rw [hasSobolevNorm_iff, hfn]
    exact (hasSum_ite_eq ((0 : ι → ℤ), (0 : ℤ)) (1 : ℝ)).summable
  · rw [sobolevNorm_def, hfn, tsum_ite_eq, Real.sqrt_one]

private theorem summable_weighted_conv_term {f g : (ι → ℤ) × ℤ → ℝ} {s s₀ : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p)
    (hS₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (-2 * s₀))
    (hfs : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s) * f p ^ 2)
    (hg₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2)
    (q : (ι → ℤ) × ℤ) :
    Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * g p := by
  let A : (ι → ℤ) × ℤ → ℝ := fun r ↦ freqWeight r.1 r.2 ^ (2 * s) * f r ^ 2
  let B : (ι → ℤ) × ℤ → ℝ := fun p ↦ freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2
  have hA_le : ∀ r, A r ≤ ∑' x, A x := fun r ↦
    hfs.le_tsum r fun x _ ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (sq_nonneg _)
  have hAB : Summable fun p : (ι → ℤ) × ℤ ↦ A (q - p) * B p := by
    refine (hg₀.mul_left (∑' x, A x)).of_nonneg_of_le
      (fun p ↦ mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (sq_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (sq_nonneg _)))
      fun p ↦ mul_le_mul_of_nonneg_right (hA_le (q - p))
        (mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (sq_nonneg _))
  refine ((hAB.add hS₀).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
    (fun p ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (hf _)) (hg _))
    fun p ↦ ?_
  have hwpos : 0 < freqWeight p.1 p.2 := freqWeight_pos p.1 p.2
  have hcancel : freqWeight p.1 p.2 ^ s₀ * freqWeight p.1 p.2 ^ (-s₀) = 1 := by
    rw [← Real.rpow_add hwpos, add_neg_cancel, Real.rpow_zero]
  set u := freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * (freqWeight p.1 p.2 ^ s₀ * g p)
  set v := freqWeight p.1 p.2 ^ (-s₀)
  have hu2 : u ^ 2 = A (q - p) * B p := by
    simp only [u, A, B, mul_pow, rpow_two_mul_eq_sq _ _ (freqWeight_nonneg _ _)]
  have hv2 : v ^ 2 = freqWeight p.1 p.2 ^ (-2 * s₀) := by
    simp only [v, ← rpow_two_mul_eq_sq _ _ (freqWeight_nonneg _ _)]
    ring_nf
  have huv : freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * g p = u * v := by
    dsimp only [u, v]
    calc
      freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * g p
          = freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * g p *
              (freqWeight p.1 p.2 ^ s₀ * freqWeight p.1 p.2 ^ (-s₀)) := by
            rw [hcancel, mul_one]
      _ = _ := by ring
  rw [huv, ← hu2, ← hv2]
  nlinarith [sq_nonneg (u - v)]

private theorem summable_conv_of_weighted_l2 {f g : (ι → ℤ) × ℤ → ℝ} {s s₀ : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) (hs : 0 ≤ s)
    (hS₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (-2 * s₀))
    (hfs : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s) * f p ^ 2)
    (hg₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2)
    (q : (ι → ℤ) × ℤ) :
    Summable fun p : (ι → ℤ) × ℤ ↦ f (q - p) * g p := by
  refine (summable_weighted_conv_term hf hg hS₀ hfs hg₀ q).of_nonneg_of_le
    (fun p ↦ mul_nonneg (hf _) (hg _)) fun p ↦ ?_
  have hw1 : 1 ≤ freqWeight (q - p).1 (q - p).2 ^ s := one_le_freqWeight_rpow _ _ hs
  have hfg : 0 ≤ f (q - p) * g p := mul_nonneg (hf _) (hg _)
  nlinarith

private theorem weighted_conv_single_pointwise {A B : (ι → ℤ) × ℤ → ℝ} {s s₀ : ℝ}
    (hA : ∀ r, 0 ≤ A r) (hB : ∀ p, 0 ≤ B p)
    (hS₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (-2 * s₀))
    {f g : (ι → ℤ) × ℤ → ℝ} (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p)
    (hAf : ∀ r, A r = freqWeight r.1 r.2 ^ (2 * s) * f r ^ 2)
    (hBg : ∀ p, B p = freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2)
    (q : (ι → ℤ) × ℤ)
    (hinner : Summable fun p : (ι → ℤ) × ℤ ↦ A (q - p) * B p) :
    (∑' p : (ι → ℤ) × ℤ, freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * g p) ^ 2 ≤
      (∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)) *
        ∑' p : (ι → ℤ) × ℤ, A (q - p) * B p := by
  let a : (ι → ℤ) × ℤ → ℝ :=
    fun p ↦ freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * (freqWeight p.1 p.2 ^ s₀ * g p)
  let b : (ι → ℤ) × ℤ → ℝ := fun p ↦ freqWeight p.1 p.2 ^ (-s₀)
  have ha0 : ∀ p, 0 ≤ a p := fun p ↦ mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (hf _))
    (mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (hg _))
  have hb0 : ∀ p, 0 ≤ b p := fun p ↦ Real.rpow_nonneg (freqWeight_nonneg _ _) _
  have ha2 : (fun p ↦ a p ^ 2) = fun p ↦ A (q - p) * B p := by
    ext p
    rw [hAf (q - p), hBg p]
    simp only [a, mul_pow, rpow_two_mul_eq_sq _ _ (freqWeight_nonneg _ _)]
  have hb2 : (fun p ↦ b p ^ 2) = fun p ↦ freqWeight p.1 p.2 ^ (-2 * s₀) := by
    ext p
    simp only [b, ← rpow_two_mul_eq_sq _ _ (freqWeight_nonneg _ _)]
    ring_nf
  have hcs := tsum_mul_le_sqrt_mul_sqrt ha0 hb0 (ha2.symm ▸ hinner) (hb2.symm ▸ hS₀)
  have hFeq : (∑' p : (ι → ℤ) × ℤ, freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * g p) =
      ∑' p, a p * b p := by
    congr 1
    ext p
    have hwpos : 0 < freqWeight p.1 p.2 := freqWeight_pos p.1 p.2
    have hcancel : freqWeight p.1 p.2 ^ s₀ * freqWeight p.1 p.2 ^ (-s₀) = 1 := by
      rw [← Real.rpow_add hwpos, add_neg_cancel, Real.rpow_zero]
    dsimp only [a, b]
    calc
      freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * g p
          = freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * g p *
              (freqWeight p.1 p.2 ^ s₀ * freqWeight p.1 p.2 ^ (-s₀)) := by
            rw [hcancel, mul_one]
      _ = _ := by ring
  set Fq := ∑' p : (ι → ℤ) × ℤ, freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * g p
  set S₀ := ∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)
  set Iq := ∑' p : (ι → ℤ) × ℤ, A (q - p) * B p
  have hFq0 : 0 ≤ Fq := tsum_nonneg fun p ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (hf _)) (hg _)
  have hIq0 : 0 ≤ Iq := tsum_nonneg fun p ↦ mul_nonneg (hA _) (hB _)
  have hS₀0 : 0 ≤ S₀ := tsum_nonneg fun p ↦ Real.rpow_nonneg (freqWeight_nonneg _ _) _
  have h1 : ∑' x, a x ^ 2 = Iq := by rw [ha2]
  have h2 : ∑' x, b x ^ 2 = S₀ := by rw [hb2]
  have hcs' : Fq ≤ Real.sqrt Iq * Real.sqrt S₀ := by
    rw [hFeq]
    exact hcs.2.trans_eq (by rw [h1, h2])
  have hsq1 : Fq ^ 2 ≤ (Real.sqrt Iq * Real.sqrt S₀) ^ 2 := by
    nlinarith [Real.sqrt_nonneg Iq, Real.sqrt_nonneg S₀]
  rw [mul_pow, Real.sq_sqrt hIq0, Real.sq_sqrt hS₀0] at hsq1
  linarith

private theorem weighted_conv_single_bound {f g : (ι → ℤ) × ℤ → ℝ} {s s₀ : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p)
    (hS₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (-2 * s₀))
    (hfs : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s) * f p ^ 2)
    (hg₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2) :
    let F : (ι → ℤ) × ℤ → ℝ :=
      fun q ↦ ∑' p : (ι → ℤ) × ℤ, freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * g p
    Summable (fun q ↦ F q ^ 2) ∧
      ∑' q, F q ^ 2 ≤
        (∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)) *
          ((∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (2 * s) * f p ^ 2) *
            ∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2) := by
  intro F
  let A : (ι → ℤ) × ℤ → ℝ := fun r ↦ freqWeight r.1 r.2 ^ (2 * s) * f r ^ 2
  let B : (ι → ℤ) × ℤ → ℝ := fun p ↦ freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2
  have hA0 : ∀ r, 0 ≤ A r := fun r ↦
    mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (sq_nonneg _)
  have hB0 : ∀ p, 0 ≤ B p := fun p ↦
    mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (sq_nonneg _)
  set S₀ := ∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)
  have hprod_sum : Summable fun x : ((ι → ℤ) × ℤ) × ((ι → ℤ) × ℤ) ↦ A x.1 * B x.2 :=
    Summable.mul_of_nonneg hfs hg₀ hA0 hB0
  let e : (((ι → ℤ) × ℤ) × ((ι → ℤ) × ℤ)) ≃ (((ι → ℤ) × ℤ) × ((ι → ℤ) × ℤ)) :=
    { toFun := fun x ↦ (x.1 - x.2, x.2)
      invFun := fun x ↦ (x.1 + x.2, x.2)
      left_inv := fun ⟨q, p⟩ ↦ by simp
      right_inv := fun ⟨r, p⟩ ↦ by simp }
  have hshift_sum : Summable fun x : ((ι → ℤ) × ℤ) × ((ι → ℤ) × ℤ) ↦ A (x.1 - x.2) * B x.2 :=
    e.summable_iff.mpr hprod_sum
  have houter_hasSum :
      HasSum (fun q : (ι → ℤ) × ℤ ↦ ∑' p : (ι → ℤ) × ℤ, A (q - p) * B p)
        (∑' x : ((ι → ℤ) × ℤ) × ((ι → ℤ) × ℤ), A (x.1 - x.2) * B x.2) :=
    hshift_sum.hasSum.prod_fiberwise fun q ↦ (hshift_sum.prod_factor q).hasSum
  have houter_sum : Summable fun q : (ι → ℤ) × ℤ ↦ ∑' p : (ι → ℤ) × ℤ, A (q - p) * B p :=
    houter_hasSum.summable
  have houter_eq :
      (∑' q : (ι → ℤ) × ℤ, ∑' p : (ι → ℤ) × ℤ, A (q - p) * B p) =
        (∑' r, A r) * (∑' p, B p) := by
    have he : (∑' x : ((ι → ℤ) × ℤ) × ((ι → ℤ) × ℤ), A (x.1 - x.2) * B x.2) =
        ∑' x : ((ι → ℤ) × ℤ) × ((ι → ℤ) × ℤ), A x.1 * B x.2 :=
      e.tsum_eq fun x ↦ A x.1 * B x.2
    rw [houter_hasSum.tsum_eq, he]
    exact (Summable.tsum_mul_tsum hfs hg₀ hprod_sum).symm
  have hpt : ∀ q, F q ^ 2 ≤ S₀ * ∑' p : (ι → ℤ) × ℤ, A (q - p) * B p := by
    intro q
    exact weighted_conv_single_pointwise hA0 hB0 hS₀ hf hg (fun _ ↦ rfl) (fun _ ↦ rfl) q
      (hshift_sum.prod_factor q)
  have hF2_sum : Summable fun q ↦ F q ^ 2 :=
    (houter_sum.mul_left S₀).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
  refine ⟨hF2_sum, ?_⟩
  calc
    ∑' q, F q ^ 2 ≤ ∑' q, S₀ * ∑' p, A (q - p) * B p :=
      hF2_sum.tsum_le_tsum hpt (houter_sum.mul_left S₀)
    _ = S₀ * ∑' q, ∑' p, A (q - p) * B p := tsum_mul_left
    _ = S₀ * ((∑' r, A r) * (∑' p, B p)) := by rw [houter_eq]

omit [Fintype ι] in
private theorem weighted_conv_tame_sum_le {F₁ F₂ : (ι → ℤ) × ℤ → ℝ} {c2 : ℝ}
    (hc2 : 0 ≤ c2) (hF1_0 : ∀ q, 0 ≤ F₁ q) (hF2_0 : ∀ q, 0 ≤ F₂ q)
    (h1 : Summable fun q ↦ F₁ q ^ 2) (h2 : Summable fun q ↦ F₂ q ^ 2) :
    Summable (fun q ↦ (c2 * (F₁ q + F₂ q)) ^ 2) ∧
      Real.sqrt (∑' q, (c2 * (F₁ q + F₂ q)) ^ 2) ≤
        c2 * (Real.sqrt (∑' q, F₁ q ^ 2) + Real.sqrt (∑' q, F₂ q ^ 2)) := by
  have hcs := tsum_mul_le_sqrt_mul_sqrt hF1_0 hF2_0 h1 h2
  have hdom : Summable fun q ↦ c2 ^ 2 * (F₁ q ^ 2 + 2 * (F₁ q * F₂ q) + F₂ q ^ 2) :=
    ((h1.add (hcs.1.mul_left 2)).add h2).mul_left _
  have heq : (fun q : (ι → ℤ) × ℤ ↦ (c2 * (F₁ q + F₂ q)) ^ 2) =
      fun q ↦ c2 ^ 2 * (F₁ q ^ 2 + 2 * (F₁ q * F₂ q) + F₂ q ^ 2) := by
    ext q; ring
  rw [heq]
  refine ⟨hdom, ?_⟩
  rw [tsum_mul_left, (h1.add (hcs.1.mul_left 2)).tsum_add h2, h1.tsum_add (hcs.1.mul_left 2),
    tsum_mul_left]
  set R1 := Real.sqrt (∑' q, F₁ q ^ 2)
  set R2 := Real.sqrt (∑' q, F₂ q ^ 2)
  refine Real.sqrt_le_iff.mpr
    ⟨mul_nonneg hc2 (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ?_⟩
  have hsq1 : ∑' q, F₁ q ^ 2 = R1 ^ 2 := (Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)).symm
  have hsq2 : ∑' q, F₂ q ^ 2 = R2 ^ 2 := (Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)).symm
  have hcs12 : ∑' q, F₁ q * F₂ q ≤ R1 * R2 := hcs.2
  nlinarith [sq_nonneg c2]

private theorem weighted_conv_tame_bound {f g : (ι → ℤ) × ℤ → ℝ} {s s₀ : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) (hs : 0 ≤ s)
    (hS₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (-2 * s₀))
    (hfs : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s) * f p ^ 2)
    (hf₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s₀) * f p ^ 2)
    (hgs : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s) * g p ^ 2)
    (hg₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2) :
    let C : (ι → ℤ) × ℤ → ℝ := fun q ↦ ∑' p : (ι → ℤ) × ℤ, f (q - p) * g p
    Summable (fun q ↦ freqWeight q.1 q.2 ^ (2 * s) * C q ^ 2) ∧
      Real.sqrt (∑' q, freqWeight q.1 q.2 ^ (2 * s) * C q ^ 2) ≤
        (2 : ℝ) ^ s * Real.sqrt (∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)) *
          (Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s) * f p ^ 2) *
              Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2) +
            Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s₀) * f p ^ 2) *
              Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s) * g p ^ 2)) := by
  intro C
  let F₁ : (ι → ℤ) × ℤ → ℝ :=
    fun q ↦ ∑' p : (ι → ℤ) × ℤ, freqWeight (q - p).1 (q - p).2 ^ s * f (q - p) * g p
  let F₂ : (ι → ℤ) × ℤ → ℝ :=
    fun q ↦ ∑' p : (ι → ℤ) × ℤ, freqWeight (q - p).1 (q - p).2 ^ s * g (q - p) * f p
  have h1 := weighted_conv_single_bound hf hg hS₀ hfs hg₀
  have h2 := weighted_conv_single_bound hg hf hS₀ hgs hf₀
  have hpt : ∀ q, freqWeight q.1 q.2 ^ s * C q ≤ (2 : ℝ) ^ s * (F₁ q + F₂ q) := by
    intro q
    let e : ((ι → ℤ) × ℤ) ≃ ((ι → ℤ) × ℤ) :=
      { toFun := fun p ↦ q - p
        invFun := fun p ↦ q - p
        left_inv := fun p ↦ sub_sub_cancel q p
        right_inv := fun p ↦ sub_sub_cancel q p }
    have hCsum := summable_conv_of_weighted_l2 hf hg hs hS₀ hfs hg₀ q
    have hF1sum := summable_weighted_conv_term hf hg hS₀ hfs hg₀ q
    have hF2sum : Summable fun p : (ι → ℤ) × ℤ ↦ f (q - p) * (freqWeight p.1 p.2 ^ s * g p) := by
      have hterm := e.summable_iff.mpr (summable_weighted_conv_term hg hf hS₀ hgs hf₀ q)
      convert hterm using 1
      ext p
      simp only [e, Function.comp_apply, Equiv.coe_fn_mk, sub_sub_cancel]
      ring
    have hF2eq : F₂ q = ∑' p : (ι → ℤ) × ℤ, f (q - p) * (freqWeight p.1 p.2 ^ s * g p) := by
      rw [(e.tsum_eq fun p ↦ f (q - p) * (freqWeight p.1 p.2 ^ s * g p)).symm]
      refine tsum_congr fun p ↦ ?_
      simp only [e, Equiv.coe_fn_mk, sub_sub_cancel]
      ring
    rw [hF2eq, ← hF1sum.tsum_add hF2sum, ← tsum_mul_left, ← tsum_mul_left]
    refine (hCsum.mul_left _).tsum_le_tsum (fun p ↦ ?_) ((hF1sum.add hF2sum).mul_left _)
    have hwle : freqWeight q.1 q.2 ^ s ≤
        (2 : ℝ) ^ s * (freqWeight (q - p).1 (q - p).2 ^ s + freqWeight p.1 p.2 ^ s) := by
      simpa [Prod.fst_add, Prod.snd_add, sub_add_cancel] using
        freqWeight_add_rpow_le (q - p).1 p.1 (q - p).2 p.2 hs
    have hfg : 0 ≤ f (q - p) * g p := mul_nonneg (hf _) (hg _)
    nlinarith
  have hF1_0 : ∀ q, 0 ≤ F₁ q := fun q ↦ tsum_nonneg fun p ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (hf _)) (hg _)
  have hF2_0 : ∀ q, 0 ≤ F₂ q := fun q ↦ tsum_nonneg fun p ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (hg _)) (hf _)
  have hC0 : ∀ q, 0 ≤ C q := fun q ↦ tsum_nonneg fun p ↦ mul_nonneg (hf _) (hg _)
  set c2 : ℝ := (2 : ℝ) ^ s
  have hc2_0 : 0 ≤ c2 := Real.rpow_nonneg (by positivity) s
  have hsum_aux := weighted_conv_tame_sum_le hc2_0 hF1_0 hF2_0 h1.1 h2.1
  have hpt_sq : ∀ q, freqWeight q.1 q.2 ^ (2 * s) * C q ^ 2 ≤ (c2 * (F₁ q + F₂ q)) ^ 2 := by
    intro q
    rw [rpow_two_mul_eq_sq _ _ (freqWeight_nonneg _ _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (hC0 q))
      (hpt q) 2
  have hC2_sum : Summable fun q ↦ freqWeight q.1 q.2 ^ (2 * s) * C q ^ 2 :=
    hsum_aux.1.of_nonneg_of_le
      (fun q ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (sq_nonneg _)) hpt_sq
  refine ⟨hC2_sum, ?_⟩
  have hnn1 : 0 ≤ ∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (freqWeight_nonneg _ _) _
  have hnn_f : 0 ≤ ∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (2 * s) * f p ^ 2 :=
    tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (sq_nonneg _)
  have hnn_g : 0 ≤ ∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (2 * s) * g p ^ 2 :=
    tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (sq_nonneg _)
  have hsqrt1 : Real.sqrt (∑' q, F₁ q ^ 2) ≤
      Real.sqrt (∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)) *
        (Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s) * f p ^ 2) *
          Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2)) := by
    calc
      Real.sqrt (∑' q, F₁ q ^ 2)
          ≤ Real.sqrt ((∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)) *
              ((∑' p, freqWeight p.1 p.2 ^ (2 * s) * f p ^ 2) *
                ∑' p, freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2)) := Real.sqrt_le_sqrt h1.2
      _ = _ := by rw [Real.sqrt_mul hnn1, Real.sqrt_mul hnn_f]
  have hsqrt2 : Real.sqrt (∑' q, F₂ q ^ 2) ≤
      Real.sqrt (∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)) *
        (Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s₀) * f p ^ 2) *
          Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s) * g p ^ 2)) := by
    calc
      Real.sqrt (∑' q, F₂ q ^ 2)
          ≤ Real.sqrt ((∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)) *
              ((∑' p, freqWeight p.1 p.2 ^ (2 * s) * g p ^ 2) *
                ∑' p, freqWeight p.1 p.2 ^ (2 * s₀) * f p ^ 2)) := Real.sqrt_le_sqrt h2.2
      _ = Real.sqrt (∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)) *
            (Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s) * g p ^ 2) *
              Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s₀) * f p ^ 2)) := by
          rw [Real.sqrt_mul hnn1, Real.sqrt_mul hnn_g]
      _ = _ := by ring
  calc
    Real.sqrt (∑' q, freqWeight q.1 q.2 ^ (2 * s) * C q ^ 2)
        ≤ Real.sqrt (∑' q, (c2 * (F₁ q + F₂ q)) ^ 2) :=
          Real.sqrt_le_sqrt (hC2_sum.tsum_le_tsum hpt_sq hsum_aux.1)
    _ ≤ c2 * (Real.sqrt (∑' q, F₁ q ^ 2) + Real.sqrt (∑' q, F₂ q ^ 2)) := hsum_aux.2
    _ ≤ c2 *
          (Real.sqrt (∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)) *
            (Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s) * f p ^ 2) *
                Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s₀) * g p ^ 2) +
              Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s₀) * f p ^ 2) *
                Real.sqrt (∑' p, freqWeight p.1 p.2 ^ (2 * s) * g p ^ 2))) := by
          gcongr
          linarith
    _ = _ := by ring

/-- Tame off-diagonal Sobolev decay bound for Toeplitz kernel composition. -/
theorem hasOffDiagNorm_toeplitzComp {K₁ K₂ : (ι → ℤ) → ℤ → ℤ → ℂ} {s s₀ : ℝ}
    (hs : 0 ≤ s)
    (hS₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (-2 * s₀))
    (h₁s : HasOffDiagNorm K₁ s) (h₁₀ : HasOffDiagNorm K₁ s₀)
    (h₂s : HasOffDiagNorm K₂ s) (h₂₀ : HasOffDiagNorm K₂ s₀) :
    HasOffDiagNorm (toeplitzComp K₁ K₂) s := by
  rw [hasOffDiagNorm_iff] at h₁s h₁₀ h₂s h₂₀ ⊢
  let f : (ι → ℤ) × ℤ → ℝ := fun p ↦ diagSup K₁ p.1 p.2
  let g : (ι → ℤ) × ℤ → ℝ := fun p ↦ diagSup K₂ p.1 p.2
  have htame := weighted_conv_tame_bound (f := f) (g := g)
    (fun p ↦ diagSup_nonneg K₁ p.1 p.2) (fun p ↦ diagSup_nonneg K₂ p.1 p.2)
    hs hS₀ h₁s.2 h₁₀.2 h₂s.2 h₂₀.2
  have hconv_sum : ∀ q : (ι → ℤ) × ℤ,
      Summable fun p : (ι → ℤ) × ℤ ↦ f (q - p) * g p :=
    fun q ↦ summable_conv_of_weighted_l2
      (fun p ↦ diagSup_nonneg K₁ p.1 p.2) (fun p ↦ diagSup_nonneg K₂ p.1 p.2)
      hs hS₀ h₁s.2 h₂₀.2 q
  refine ⟨fun l m ↦ ?_, ?_⟩
  · refine ⟨∑' p : (ι → ℤ) × ℤ, diagSup K₁ (l - p.1) (m - p.2) * diagSup K₂ p.1 p.2, ?_⟩
    rintro _ ⟨k, rfl⟩
    let e : ((ι → ℤ) × ℤ) ≃ ((ι → ℤ) × ℤ) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight k)
    simp only [toeplitzComp_apply]
    rw [← e.tsum_eq]
    have hdom : ∀ p : (ι → ℤ) × ℤ,
        ‖K₁ (l - p.1) (k + m) (p.2 + k) * K₂ p.1 (p.2 + k) k‖ ≤
          diagSup K₁ (l - p.1) (m - p.2) * diagSup K₂ p.1 p.2 := fun p ↦ by
      rw [norm_mul]
      have h1eq : (p.2 + k) + (m - p.2) = k + m := by ring
      have h2eq : k + p.2 = p.2 + k := add_comm k p.2
      exact mul_le_mul
        (by simpa [h1eq] using norm_le_diagSup (h₁s.1 (l - p.1) (m - p.2)) (p.2 + k))
        (by simpa [h2eq] using norm_le_diagSup (h₂s.1 p.1 p.2) k)
        (norm_nonneg _) (diagSup_nonneg _ _ _)
    have hns : Summable fun p : (ι → ℤ) × ℤ ↦
        ‖K₁ (l - p.1) (k + m) (p.2 + k) * K₂ p.1 (p.2 + k) k‖ :=
      (hconv_sum (l, m)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
    calc
      ‖∑' p : (ι → ℤ) × ℤ, K₁ (l - (e p).1) (k + m) (e p).2 * K₂ (e p).1 (e p).2 k‖
          ≤ ∑' p : (ι → ℤ) × ℤ, ‖K₁ (l - p.1) (k + m) (p.2 + k) * K₂ p.1 (p.2 + k) k‖ := by
            simpa [e] using norm_tsum_le_tsum_norm hns
      _ ≤ ∑' p : (ι → ℤ) × ℤ, diagSup K₁ (l - p.1) (m - p.2) * diagSup K₂ p.1 p.2 :=
            hns.tsum_le_tsum hdom (hconv_sum (l, m))
  · refine htame.1.of_nonneg_of_le
      (fun q ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (sq_nonneg _)) fun q ↦ ?_
    have hle := diagSup_toeplitzComp_le h₁s.1 h₂s.1 (hconv_sum q)
    have h0 : 0 ≤ diagSup (toeplitzComp K₁ K₂) q.1 q.2 := diagSup_nonneg _ _ _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2)
      (Real.rpow_nonneg (freqWeight_nonneg _ _) _)

/-- Tame composition inequality for off-diagonal Sobolev decay norms. -/
theorem offDiagNorm_toeplitzComp_le {K₁ K₂ : (ι → ℤ) → ℤ → ℤ → ℂ} {s s₀ : ℝ}
    (hs : 0 ≤ s)
    (hS₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (-2 * s₀))
    (h₁s : HasOffDiagNorm K₁ s) (h₁₀ : HasOffDiagNorm K₁ s₀)
    (h₂s : HasOffDiagNorm K₂ s) (h₂₀ : HasOffDiagNorm K₂ s₀) :
    offDiagNorm (toeplitzComp K₁ K₂) s ≤
      (2 : ℝ) ^ s * Real.sqrt (∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)) *
        (offDiagNorm K₁ s * offDiagNorm K₂ s₀ + offDiagNorm K₁ s₀ * offDiagNorm K₂ s) := by
  have h₁s' := (hasOffDiagNorm_iff K₁ s).mp h₁s
  have h₁₀' := (hasOffDiagNorm_iff K₁ s₀).mp h₁₀
  have h₂s' := (hasOffDiagNorm_iff K₂ s).mp h₂s
  have h₂₀' := (hasOffDiagNorm_iff K₂ s₀).mp h₂₀
  let f : (ι → ℤ) × ℤ → ℝ := fun p ↦ diagSup K₁ p.1 p.2
  let g : (ι → ℤ) × ℤ → ℝ := fun p ↦ diagSup K₂ p.1 p.2
  have htame := weighted_conv_tame_bound (f := f) (g := g)
    (fun p ↦ diagSup_nonneg K₁ p.1 p.2) (fun p ↦ diagSup_nonneg K₂ p.1 p.2)
    hs hS₀ h₁s'.2 h₁₀'.2 h₂s'.2 h₂₀'.2
  have hcomp := (hasOffDiagNorm_iff _ _).mp (hasOffDiagNorm_toeplitzComp hs hS₀ h₁s h₁₀ h₂s h₂₀)
  have hconv_sum : ∀ q : (ι → ℤ) × ℤ,
      Summable fun p : (ι → ℤ) × ℤ ↦ f (q - p) * g p :=
    fun q ↦ summable_conv_of_weighted_l2
      (fun p ↦ diagSup_nonneg K₁ p.1 p.2) (fun p ↦ diagSup_nonneg K₂ p.1 p.2)
      hs hS₀ h₁s'.2 h₂₀'.2 q
  calc
    offDiagNorm (toeplitzComp K₁ K₂) s
        ≤ Real.sqrt (∑' q : (ι → ℤ) × ℤ,
            freqWeight q.1 q.2 ^ (2 * s) * (∑' p : (ι → ℤ) × ℤ, f (q - p) * g p) ^ 2) := by
          rw [offDiagNorm_def]
          refine Real.sqrt_le_sqrt (hcomp.2.tsum_le_tsum (fun q ↦ ?_) htame.1)
          have hle := diagSup_toeplitzComp_le h₁s'.1 h₂s'.1 (hconv_sum q)
          have h0 : 0 ≤ diagSup (toeplitzComp K₁ K₂) q.1 q.2 := diagSup_nonneg _ _ _
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2)
            (Real.rpow_nonneg (freqWeight_nonneg _ _) _)
    _ ≤ _ := by simpa only [offDiagNorm_def, f, g] using htame.2

/-- Tame action inequality for a Toeplitz kernel acting on a weighted Sobolev sequence. -/
theorem sobolevNorm_toeplitzApply_le {K : (ι → ℤ) → ℤ → ℤ → ℂ} {c : (ι → ℤ) → ℤ → ℂ} {s s₀ : ℝ}
    (hs : 0 ≤ s)
    (hS₀ : Summable fun p : (ι → ℤ) × ℤ ↦ freqWeight p.1 p.2 ^ (-2 * s₀))
    (hKs : HasOffDiagNorm K s) (hK₀ : HasOffDiagNorm K s₀)
    (hcs : HasSobolevNorm c s) (hc₀ : HasSobolevNorm c s₀) :
    HasSobolevNorm (toeplitzApply K c) s ∧
      sobolevNorm (toeplitzApply K c) s ≤
        (2 : ℝ) ^ s * Real.sqrt (∑' p : (ι → ℤ) × ℤ, freqWeight p.1 p.2 ^ (-2 * s₀)) *
          (offDiagNorm K s * sobolevNorm c s₀ + offDiagNorm K s₀ * sobolevNorm c s) := by
  have hKs' := (hasOffDiagNorm_iff K s).mp hKs
  have hK₀' := (hasOffDiagNorm_iff K s₀).mp hK₀
  let f : (ι → ℤ) × ℤ → ℝ := fun p ↦ diagSup K p.1 p.2
  let g : (ι → ℤ) × ℤ → ℝ := fun p ↦ ‖c p.1 p.2‖
  have htame := weighted_conv_tame_bound (f := f) (g := g)
    (fun p ↦ diagSup_nonneg K p.1 p.2) (fun p ↦ norm_nonneg _)
    hs hS₀ hKs'.2 hK₀'.2 hcs hc₀
  have hconv_sum : ∀ q : (ι → ℤ) × ℤ,
      Summable fun p : (ι → ℤ) × ℤ ↦ f (q - p) * g p :=
    fun q ↦ summable_conv_of_weighted_l2
      (fun p ↦ diagSup_nonneg K p.1 p.2) (fun p ↦ norm_nonneg _)
      hs hS₀ hKs'.2 hc₀ q
  have hpt : ∀ q : (ι → ℤ) × ℤ,
      ‖toeplitzApply K c q.1 q.2‖ ≤ ∑' p : (ι → ℤ) × ℤ, f (q - p) * g p := by
    intro q
    simp only [toeplitzApply_apply]
    have hdom : ∀ p : (ι → ℤ) × ℤ,
        ‖K (q.1 - p.1) q.2 p.2 * c p.1 p.2‖ ≤ f (q - p) * g p := fun p ↦ by
      rw [norm_mul]
      exact mul_le_mul (norm_entry_le_diagSup (hKs'.1 (q.1 - p.1) (q.2 - p.2)))
        le_rfl (norm_nonneg _) (diagSup_nonneg _ _ _)
    have hns : Summable fun p : (ι → ℤ) × ℤ ↦ ‖K (q.1 - p.1) q.2 p.2 * c p.1 p.2‖ :=
      (hconv_sum q).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
    exact le_trans (norm_tsum_le_tsum_norm hns) (hns.tsum_le_tsum hdom (hconv_sum q))
  have hsob : HasSobolevNorm (toeplitzApply K c) s := by
    refine htame.1.of_nonneg_of_le
      (fun q ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg _ _) _) (sq_nonneg _)) fun q ↦ ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpt q) 2)
      (Real.rpow_nonneg (freqWeight_nonneg _ _) _)
  refine ⟨hsob, ?_⟩
  calc
    sobolevNorm (toeplitzApply K c) s
        ≤ Real.sqrt (∑' q : (ι → ℤ) × ℤ,
            freqWeight q.1 q.2 ^ (2 * s) * (∑' p : (ι → ℤ) × ℤ, f (q - p) * g p) ^ 2) := by
          rw [sobolevNorm_def]
          refine Real.sqrt_le_sqrt (hsob.tsum_le_tsum (fun q ↦ ?_) htame.1)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpt q) 2)
            (Real.rpow_nonneg (freqWeight_nonneg _ _) _)
    _ ≤ _ := by simpa only [offDiagNorm_def, sobolevNorm_def, f, g] using htame.2

end TameBounds

section Witnesses

variable {ι : Type*}

/-- Even real-valued symbol `j ↦ 1 / (1 + j^2)` for a positive reversibility-preserving witness. -/
@[expose] noncomputable def evenRationalSymbol (j : ℤ) : ℂ :=
  (1 : ℂ) / (1 + (j : ℂ) ^ 2)

theorem evenRationalSymbol_def :
    evenRationalSymbol = fun j : ℤ ↦ (1 : ℂ) / (1 + (j : ℂ) ^ 2) := by
  rfl

@[simp]
theorem evenRationalSymbol_apply (j : ℤ) :
    evenRationalSymbol j = (1 : ℂ) / (1 + (j : ℂ) ^ 2) := by
  rfl

/-- Odd purely imaginary symbol `j ↦ i * j / (1 + j^2)` for a positive reversible witness. -/
@[expose] noncomputable def oddImaginarySymbol (j : ℤ) : ℂ :=
  Complex.I * ((j : ℂ) / (1 + (j : ℂ) ^ 2))

theorem oddImaginarySymbol_def :
    oddImaginarySymbol = fun j : ℤ ↦ Complex.I * ((j : ℂ) / (1 + (j : ℂ) ^ 2)) := by
  rfl

@[simp]
theorem oddImaginarySymbol_apply (j : ℤ) :
    oddImaginarySymbol j = Complex.I * ((j : ℂ) / (1 + (j : ℂ) ^ 2)) := by
  rfl

private theorem norm_evenRationalSymbol (j : ℤ) :
    ‖evenRationalSymbol j‖ = 1 / (1 + (j : ℝ) ^ 2) := by
  have hpos : (0 : ℝ) < 1 + (j : ℝ) ^ 2 := by positivity
  have hcast : (1 : ℂ) + (j : ℂ) ^ 2 = ((1 + (j : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [evenRationalSymbol_apply, norm_div, norm_one, hcast, Complex.norm_real,
    Real.norm_of_nonneg hpos.le]

private theorem norm_evenRationalSymbol_le_one (j : ℤ) : ‖evenRationalSymbol j‖ ≤ 1 := by
  rw [norm_evenRationalSymbol]
  have hpos : (0 : ℝ) < 1 + (j : ℝ) ^ 2 := by positivity
  rw [div_le_one hpos]
  nlinarith [sq_nonneg (j : ℝ)]

private theorem norm_oddImaginarySymbol (j : ℤ) :
    ‖oddImaginarySymbol j‖ = |(j : ℝ)| / (1 + (j : ℝ) ^ 2) := by
  have hpos : (0 : ℝ) < 1 + (j : ℝ) ^ 2 := by positivity
  have hcast : (1 : ℂ) + (j : ℂ) ^ 2 = ((1 + (j : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [oddImaginarySymbol_apply, norm_mul, Complex.norm_I, one_mul, norm_div, hcast,
    Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.norm_intCast]

private theorem norm_oddImaginarySymbol_le_half (j : ℤ) : ‖oddImaginarySymbol j‖ ≤ 1 / 2 := by
  rw [norm_oddImaginarySymbol]
  have hpos : (0 : ℝ) < 1 + (j : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  have hsq : |(j : ℝ)| ^ 2 = (j : ℝ) ^ 2 := sq_abs (j : ℝ)
  nlinarith [sq_nonneg (|(j : ℝ)| - 1)]

/-- Positive witness: `diagKernel evenRationalSymbol` is a real, reversibility-preserving
Toeplitz kernel with finite off-diagonal norm equal to `1` for every `s : ℝ`. -/
theorem witness_real_reversibilityPreserving [Fintype ι] (s : ℝ) :
    let K : (ι → ℤ) → ℤ → ℤ → ℂ := diagKernel evenRationalSymbol
    IsToeplitzInTime (ofToeplitzKernel K) ∧
      IsRealMatrix (ofToeplitzKernel K) ∧
      IsReversibilityPreservingMatrix (ofToeplitzKernel K) ∧
      HasOffDiagNorm K s ∧
      offDiagNorm K s = 1 := by
  intro K
  have hbdd : BddAbove (Set.range fun k : ℤ ↦ ‖evenRationalSymbol k‖) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact norm_evenRationalSymbol_le_one k⟩
  refine ⟨isToeplitzInTime_ofToeplitzKernel K, ?_, ?_,
    hasOffDiagNorm_diagKernel hbdd s, ?_⟩
  · rw [isRealMatrix_ofToeplitzKernel_diagKernel_iff]
    intro j
    simp [evenRationalSymbol_apply]
  · rw [isReversibilityPreservingMatrix_ofToeplitzKernel_diagKernel_iff]
    intro j
    simp [evenRationalSymbol_apply]
  · rw [offDiagNorm_diagKernel]
    refine le_antisymm (ciSup_le norm_evenRationalSymbol_le_one) ?_
    have h0 : ‖evenRationalSymbol 0‖ = 1 := by
      rw [norm_evenRationalSymbol]
      norm_num
    rw [← h0]
    exact le_ciSup hbdd 0

/-- Positive witness: `diagKernel oddImaginarySymbol` is a real, reversible Toeplitz kernel with
finite off-diagonal norm equal to `1 / 2` for every `s : ℝ`. -/
theorem witness_real_reversible [Fintype ι] (s : ℝ) :
    let K : (ι → ℤ) → ℤ → ℤ → ℂ := diagKernel oddImaginarySymbol
    IsToeplitzInTime (ofToeplitzKernel K) ∧
      IsRealMatrix (ofToeplitzKernel K) ∧
      IsReversibleMatrix (ofToeplitzKernel K) ∧
      HasOffDiagNorm K s ∧
      offDiagNorm K s = 1 / 2 := by
  intro K
  have hbdd : BddAbove (Set.range fun k : ℤ ↦ ‖oddImaginarySymbol k‖) :=
    ⟨1 / 2, by rintro _ ⟨k, rfl⟩; exact norm_oddImaginarySymbol_le_half k⟩
  refine ⟨isToeplitzInTime_ofToeplitzKernel K, ?_, ?_,
    hasOffDiagNorm_diagKernel hbdd s, ?_⟩
  · rw [isRealMatrix_ofToeplitzKernel_diagKernel_iff]
    intro j
    simp [oddImaginarySymbol_apply]
    ring
  · rw [isReversibleMatrix_ofToeplitzKernel_diagKernel_iff]
    intro j
    simp [oddImaginarySymbol_apply]
    ring
  · rw [offDiagNorm_diagKernel]
    refine le_antisymm (ciSup_le norm_oddImaginarySymbol_le_half) ?_
    have h1 : ‖oddImaginarySymbol 1‖ = 1 / 2 := by
      rw [norm_oddImaginarySymbol]
      norm_num
    rw [← h1]
    exact le_ciSup hbdd 1

/-- Negative witness: a matrix supported solely at `(0, 0, 0, 0)` is not Toeplitz in time whenever
`ι` is nonempty. -/
theorem witness_not_isToeplitzInTime [Nonempty ι] :
    ¬IsToeplitzInTime (fun l j l₀ j₀ : _ ↦ by
      classical
      exact if l = (0 : ι → ℤ) ∧ j = (0 : ℤ) ∧ l₀ = (0 : ι → ℤ) ∧ j₀ = (0 : ℤ)
        then (1 : ℂ) else 0) := by
  classical
  intro h
  rw [isToeplitzInTime_iff] at h
  let l₁ : ι → ℤ := fun _ ↦ 1
  have hl₁ : l₁ ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congr_fun h0 i
    norm_num [l₁] at this
  have hspec := h l₁ l₁ 0 0
  split_ifs at hspec <;> simp_all

/-- Negative witness: `ofToeplitzKernel (diagKernel evenRationalSymbol)` is not reversible. -/
theorem witness_not_isReversibleMatrix :
    ¬IsReversibleMatrix (ofToeplitzKernel (diagKernel (ι := ι) evenRationalSymbol)) := by
  intro h
  rw [isReversibleMatrix_iff] at h
  have h0 := h 0 0 0 0
  simp only [ofToeplitzKernel_apply, neg_zero, sub_self, diagKernel_apply] at h0
  split_ifs at h0 with hcond
  · have hev : evenRationalSymbol 0 = 1 := by
      rw [evenRationalSymbol_apply]
      norm_num
    rw [hev] at h0
    norm_num at h0
  · simp at hcond

/-- Negative witness: `ofToeplitzKernel (diagKernel oddImaginarySymbol)` is not
reversibility-preserving. -/
theorem witness_not_isReversibilityPreservingMatrix :
    ¬IsReversibilityPreservingMatrix
      (ofToeplitzKernel (diagKernel (ι := ι) oddImaginarySymbol)) := by
  intro h
  rw [isReversibilityPreservingMatrix_iff] at h
  have h1 := h 0 1 0 1
  simp only [ofToeplitzKernel_apply, neg_zero, sub_self, diagKernel_apply] at h1
  split_ifs at h1 with hcond
  · simp only [oddImaginarySymbol_apply, Int.cast_neg, Int.cast_one, neg_sq, one_pow] at h1
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    apply hI
    linear_combination -h1
  · simp at hcond

end Witnesses

end ToeplitzOffDiag

end
