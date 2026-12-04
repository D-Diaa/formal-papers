module

public import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.SequenceAlgebra
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Purely Infinite Simple $C^*$-Algebra Calculus and Matrix Stabilization

Develops exact polar extraction (`star y * a * y = 1`), orthogonal Cuntz isometries of arbitrary
finite length, infinite-dimensionality, and matrix-algebra preservation (`M_k(A)`) for unital
purely infinite simple $C^*$-algebras.

## Main declarations
- `CStarAlgebra.Kirchberg.exists_star_mul_mul_eq_one`: exact extraction `star y * a * y = 1` from
  any nonzero positive element `a` in a unital purely infinite simple $C^*$-algebra.
- `CStarAlgebra.Kirchberg.exists_two_orthogonal_isometries`: existence of two orthogonal isometries.
- `CStarAlgebra.Kirchberg.exists_orthogonal_isometries`: existence of `n` pairwise orthogonal
  isometries.
- `CStarAlgebra.Kirchberg.not_finiteDimensional_of_isPurelyInfiniteSimple`: every unital purely
  infinite simple $C^*$-algebra is infinite-dimensional over $\mathbb{C}$.
- `CStarAlgebra.Kirchberg.isSimpleCStarAlgebra_cstarMatrix_of_isSimple`: matrix stability of
  simplicity for unital $C^*$-algebras.
- `CStarAlgebra.Kirchberg.exists_star_mul_mul_eq_one_cstarMatrix`: one-line row extraction
  `star V * M * V = 1` for nonzero positive matrices over a unital purely infinite simple algebra.
- `CStarAlgebra.Kirchberg.isPurelyInfiniteSimple_cstarMatrix_of_isPurelyInfiniteSimple`: matrix
  stability of purely infinite simplicity.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra Matrix

namespace CStarAlgebra.Kirchberg

section AlgebraicHelpers

variable {A : Type*} [CStarAlgebra A]

private lemma exists_sa_not_mem_range_algebraMap [Nontrivial A] (hne : IsEmpty (A ≃⋆ₐ[ℂ] ℂ)) :
    ∃ h : A, IsSelfAdjoint h ∧ h ∉ Set.range (algebraMap ℂ A) := by
  by_contra h_all; push Not at h_all
  have hsurj : Function.Surjective (algebraMap ℂ A) := fun x ↦ by
    let h₁ : A := (2 : ℂ)⁻¹ • (x + star x)
    let h₂ : A := ((2 : ℂ)⁻¹ * (-Complex.I)) • (x - star x)
    have hh₁ : IsSelfAdjoint h₁ := by
      change star h₁ = h₁; simp [h₁, star_smul, star_add, add_comm]
    have hh₂ : IsSelfAdjoint h₂ := by
      change star h₂ = h₂
      have hc : star ((2 : ℂ)⁻¹ * -Complex.I) = -((2 : ℂ)⁻¹ * -Complex.I) := by
        simp [Complex.conj_I]
      rw [star_smul, hc, star_sub, star_star, neg_smul, ← smul_neg, neg_sub]
    obtain ⟨c₁, hc₁⟩ := h_all h₁ hh₁
    obtain ⟨c₂, hc₂⟩ := h_all h₂ hh₂
    refine ⟨c₁ + Complex.I * c₂, ?_⟩
    rw [map_add, map_mul, hc₁, hc₂, Algebra.algebraMap_eq_smul_one Complex.I, smul_mul_assoc,
      one_mul]
    simp only [h₁, h₂, smul_smul, smul_add, smul_sub]
    have hI2 : Complex.I * ((2 : ℂ)⁻¹ * -Complex.I) = (2 : ℂ)⁻¹ := by
      rw [mul_neg, mul_neg, ← mul_assoc, mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
    rw [hI2, show (2 : ℂ)⁻¹ • x + (2 : ℂ)⁻¹ • star x + ((2 : ℂ)⁻¹ • x - (2 : ℂ)⁻¹ • star x) =
      ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • x by rw [add_smul]; abel,
      show ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ : ℂ) = 1 by norm_num, one_smul]
  exact hne.false (StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ A)
    ⟨RingHom.injective (algebraMap ℂ A), hsurj⟩).symm

private lemma star_pow_mul_pow_eq_one {s : A} (hs : star s * s = 1) :
    ∀ k : ℕ, star (s ^ k) * s ^ k = 1
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', star_mul]
      calc star (s ^ k) * star s * (s * s ^ k)
          = star (s ^ k) * (star s * s) * s ^ k := by simp only [mul_assoc]
        _ = star (s ^ k) * s ^ k := by rw [hs, mul_one]
        _ = 1 := star_pow_mul_pow_eq_one hs k

private lemma star_cuntzWord_mul_cuntzWord {s₁ s₂ : A}
    (hs₁ : star s₁ * s₁ = 1) (hs₂ : star s₂ * s₂ = 1) (hs₁₂ : star s₁ * s₂ = 0)
    (k m : ℕ) :
    star (s₁ ^ k * s₂) * (s₁ ^ m * s₂) = if k = m then 1 else 0 := by
  have hs₂₁ : star s₂ * s₁ = 0 := by
    have := congrArg star hs₁₂; simpa [star_mul] using this
  have hlt {a b : ℕ} (hab : a < b) : star (s₁ ^ a * s₂) * (s₁ ^ b * s₂) = 0 := by
    obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    rw [star_mul, pow_add, pow_succ']
    calc star s₂ * star (s₁ ^ a) * (s₁ ^ a * (s₁ * s₁ ^ d) * s₂)
        = star s₂ * (star (s₁ ^ a) * s₁ ^ a) * s₁ * s₁ ^ d * s₂ := by simp only [mul_assoc]
      _ = (star s₂ * s₁) * s₁ ^ d * s₂ := by rw [star_pow_mul_pow_eq_one hs₁ a, mul_one]
      _ = 0 := by rw [hs₂₁, zero_mul, zero_mul]
  rcases lt_trichotomy k m with h | rfl | h
  · simp only [Nat.ne_of_lt h, ↓reduceIte]; exact hlt h
  · simp only [↓reduceIte, star_mul]
    calc star s₂ * star (s₁ ^ k) * (s₁ ^ k * s₂)
        = star s₂ * (star (s₁ ^ k) * s₁ ^ k) * s₂ := by simp only [mul_assoc]
      _ = star s₂ * s₂ := by rw [star_pow_mul_pow_eq_one hs₁ k, mul_one]
      _ = 1 := hs₂
  · simp only [Nat.ne_of_gt h, ↓reduceIte]
    have := congrArg star (hlt h)
    simpa [star_mul] using this

end AlgebraicHelpers

section SingleAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- In a unital purely infinite simple $C^*$-algebra, every nonzero positive element `a` satisfies
`star y * a * y = 1` for some `y : A`. -/
theorem exists_star_mul_mul_eq_one (hpi : IsPurelyInfiniteSimple A)
    {a : A} (ha : 0 ≤ a) (ha0 : a ≠ 0) :
    ∃ y : A, star y * a * y = 1 := by
  obtain ⟨d, hd⟩ := hpi.2.2 a 1 ha ha0 zero_le_one (1 / 2) (by norm_num)
  let s : A := star d * a * d
  have hs : IsSelfAdjoint s := by
    change star (star d * a * d) = star d * a * d
    rw [star_mul, star_mul, star_star, ha.isSelfAdjoint.star_eq, mul_assoc]
  refine ⟨d * polarInvSqrt s, ?_⟩
  rw [star_mul, (isSelfAdjoint_polarInvSqrt s).star_eq]
  calc polarInvSqrt s * star d * a * (d * polarInvSqrt s)
      = polarInvSqrt s * (star d * a * d) * polarInvSqrt s := by simp only [mul_assoc]
    _ = 1 := polarInvSqrt_mul_self_mul hs hd

/-- Every unital purely infinite simple $C^*$-algebra contains two orthogonal isometries. -/
theorem exists_two_orthogonal_isometries (hpi : IsPurelyInfiniteSimple A) :
    ∃ s₁ s₂ : A, star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ star s₁ * s₂ = 0 := by
  have _ : Nontrivial A := hpi.1.1
  obtain ⟨h, hh, hnot⟩ := exists_sa_not_mem_range_algebraMap hpi.2.1
  obtain ⟨lam₁, hlam₁⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) h hh
  have htwo : ∃ lam₂ ∈ spectrum ℝ h, lam₂ ≠ lam₁ := by
    by_contra h1; push Not at h1
    have hEq : h = algebraMap ℂ A (lam₁ : ℂ) := by
      calc h = cfc (fun t : ℝ ↦ t) h := (cfc_id' ℝ h hh).symm
        _ = cfc (fun _ : ℝ ↦ lam₁) h := cfc_congr fun t ht ↦ h1 t ht
        _ = algebraMap ℝ A lam₁ := cfc_const lam₁ h hh
        _ = algebraMap ℂ A (lam₁ : ℂ) := by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    exact hnot ⟨(lam₁ : ℂ), hEq.symm⟩
  obtain ⟨lam₂, hlam₂, hne12⟩ := htwo
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hμlt⟩ :
      ∃ μ₁ μ₂ : ℝ, μ₁ ∈ spectrum ℝ h ∧ μ₂ ∈ spectrum ℝ h ∧ μ₁ < μ₂ :=
    (lt_or_gt_of_ne hne12).elim (fun hlt ↦ ⟨lam₂, lam₁, hlam₂, hlam₁, hlt⟩)
      (fun hgt ↦ ⟨lam₁, lam₂, hlam₁, hlam₂, hgt⟩)
  let r : ℝ := (μ₂ - μ₁) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let f₁ : ℝ → ℝ := fun t ↦ max (1 - |t - μ₁| / r) 0
  let f₂ : ℝ → ℝ := fun t ↦ max (1 - |t - μ₂| / r) 0
  let g₁ : ℝ → ℝ := fun t ↦ Real.sqrt (f₁ t)
  let g₂ : ℝ → ℝ := fun t ↦ Real.sqrt (f₂ t)
  have hfc (μ : ℝ) : Continuous (fun t : ℝ ↦ max (1 - |t - μ| / r) 0) :=
    (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const r)).max
      continuous_const
  have hf₁c : Continuous f₁ := hfc μ₁
  have hf₂c : Continuous f₂ := hfc μ₂
  have hg₁c : Continuous g₁ := Real.continuous_sqrt.comp hf₁c
  have hg₂c : Continuous g₂ := Real.continuous_sqrt.comp hf₂c
  have hdisj (t : ℝ) : f₁ t = 0 ∨ f₂ t = 0 := by
    by_cases ht : t ≤ (μ₁ + μ₂) / 2
    · exact Or.inr <| max_eq_right <| sub_nonpos.mpr <|
        (one_le_div hr).mpr (by rw [abs_of_nonpos (by linarith)]; dsimp [r]; linarith)
    · exact Or.inl <| max_eq_right <| sub_nonpos.mpr <|
        (one_le_div hr).mpr (by rw [abs_of_nonneg (by linarith)]; dsimp [r]; linarith)
  have hne_zero {f : ℝ → ℝ} (hc : Continuous f) {μ : ℝ} (hμ : μ ∈ spectrum ℝ h)
      (hval : f μ = 1) : cfc f h ≠ 0 := fun h0 ↦ by
    have hmem : (1 : ℝ) ∈ spectrum ℝ (cfc f h) :=
      (cfc_map_spectrum f h hh hc.continuousOn).symm ▸ ⟨μ, hμ, hval⟩
    rw [h0, spectrum.zero_eq] at hmem
    exact one_ne_zero (Set.mem_singleton_iff.mp hmem)
  let a₁ : A := cfc f₁ h
  let a₂ : A := cfc f₂ h
  let b₁ : A := cfc g₁ h
  let b₂ : A := cfc g₂ h
  have ha₁ : 0 ≤ a₁ := cfc_nonneg fun t _ ↦ le_max_right _ _
  have ha₂ : 0 ≤ a₂ := cfc_nonneg fun t _ ↦ le_max_right _ _
  have ha₁0 : a₁ ≠ 0 := hne_zero hf₁c hμ₁ (by simp [f₁])
  have ha₂0 : a₂ ≠ 0 := hne_zero hf₂c hμ₂ (by simp [f₂])
  have hb₁_sa : IsSelfAdjoint b₁ := IsSelfAdjoint.cfc
  have hb₂_sa : IsSelfAdjoint b₂ := IsSelfAdjoint.cfc
  have hb₁_sq : b₁ * b₁ = a₁ := by
    rw [← cfc_mul g₁ g₁ h hg₁c.continuousOn hg₁c.continuousOn]
    exact cfc_congr fun t _ ↦ Real.mul_self_sqrt (le_max_right _ _)
  have hb₂_sq : b₂ * b₂ = a₂ := by
    rw [← cfc_mul g₂ g₂ h hg₂c.continuousOn hg₂c.continuousOn]
    exact cfc_congr fun t _ ↦ Real.mul_self_sqrt (le_max_right _ _)
  have hb₁₂ : b₁ * b₂ = 0 := by
    rw [← cfc_mul g₁ g₂ h hg₁c.continuousOn hg₂c.continuousOn]
    have hmul : ∀ t : ℝ, g₁ t * g₂ t = 0 := fun t ↦ by
      rcases hdisj t with h0 | h0 <;> simp [g₁, g₂, h0]
    simp [hmul]
  obtain ⟨y₁, hy₁⟩ := exists_star_mul_mul_eq_one hpi ha₁ ha₁0
  obtain ⟨y₂, hy₂⟩ := exists_star_mul_mul_eq_one hpi ha₂ ha₂0
  refine ⟨b₁ * y₁, b₂ * y₂, ?_, ?_, ?_⟩
  · rw [star_mul, hb₁_sa.star_eq]
    calc star y₁ * b₁ * (b₁ * y₁) = star y₁ * (b₁ * b₁) * y₁ := by simp only [mul_assoc]
      _ = star y₁ * a₁ * y₁ := by rw [hb₁_sq]
      _ = 1 := hy₁
  · rw [star_mul, hb₂_sa.star_eq]
    calc star y₂ * b₂ * (b₂ * y₂) = star y₂ * (b₂ * b₂) * y₂ := by simp only [mul_assoc]
      _ = star y₂ * a₂ * y₂ := by rw [hb₂_sq]
      _ = 1 := hy₂
  · rw [star_mul, hb₁_sa.star_eq]
    calc star y₁ * b₁ * (b₂ * y₂) = star y₁ * (b₁ * b₂) * y₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hb₁₂, mul_zero, zero_mul]

/-- Every unital purely infinite simple $C^*$-algebra contains `n` pairwise orthogonal
isometries for every `n : ℕ`. -/
theorem exists_orthogonal_isometries (hpi : IsPurelyInfiniteSimple A) (n : ℕ) :
    ∃ t : Fin n → A, ∀ i j : Fin n, star (t i) * t j = if i = j then 1 else 0 := by
  obtain ⟨s₁, s₂, hs₁, hs₂, hs₁₂⟩ := exists_two_orthogonal_isometries hpi
  refine ⟨fun i ↦ s₁ ^ (i : ℕ) * s₂, fun i j ↦ ?_⟩
  rw [star_cuntzWord_mul_cuntzWord hs₁ hs₂ hs₁₂ i.val j.val]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp [hij, hval]

/-- Every unital purely infinite simple $C^*$-algebra is infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_of_isPurelyInfiniteSimple (hpi : IsPurelyInfiniteSimple A) :
    ¬ FiniteDimensional ℂ A := by
  intro hfd
  have _ : Nontrivial A := hpi.1.1
  let N : ℕ := Module.finrank ℂ A + 1
  obtain ⟨t, ht⟩ := exists_orthogonal_isometries hpi N
  let p : Fin N → A := fun i ↦ t i * star (t i)
  have hp_mul (i j : Fin N) : p i * p j = if i = j then p i else 0 := by
    calc p i * p j = t i * (star (t i) * t j) * star (t j) := by simp only [p, mul_assoc]
      _ = t i * (if i = j then (1 : A) else 0) * star (t j) := by rw [ht i j]
      _ = if i = j then p i else 0 := by
          split_ifs with h
          · subst h; simp [p]
          · simp
  have hp_ne (i : Fin N) : p i ≠ 0 := fun h0 ↦ by
    have h1 : (1 : A) = 0 := by
      calc (1 : A) = (star (t i) * t i) * (star (t i) * t i) := by
            simp [ht i i]
        _ = star (t i) * p i * t i := by simp only [p, mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    exact one_ne_zero h1
  have hli : LinearIndependent ℂ p := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hmul : (∑ i : Fin N, g i • p i) * p j = 0 := by rw [hg, zero_mul]
    rw [Finset.sum_mul] at hmul
    have hsimp : ∑ i : Fin N, (g i • p i) * p j = g j • p j := by
      rw [Finset.sum_eq_single j]
      · simp [hp_mul]
      · intro i _ hij
        simp [hp_mul, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsimp] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right (hp_ne j)
  have hcard : Fintype.card (Fin N) ≤ Module.finrank ℂ A := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  dsimp [N] at hcard
  omega

end SingleAlgebra

section MatrixEntryHelpers

variable {A : Type*} [CStarAlgebra A]

/-- Matrix unit in `CStarMatrix (Fin k) (Fin k) A` placing `a` at `(r, s)` and `0` elsewhere. -/
def entryMat {k : ℕ} (r s : Fin k) (a : A) : CStarMatrix (Fin k) (Fin k) A :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = r ∧ j = s then a else 0)

lemma entryMat_apply {k : ℕ} (r s i j : Fin k) (a : A) :
    entryMat r s a i j = if i = r ∧ j = s then a else 0 := rfl

lemma entryMat_add {k : ℕ} (r s : Fin k) (a b : A) :
    entryMat r s (a + b) = entryMat r s a + entryMat r s b := by
  ext i j
  change entryMat r s (a + b) i j = entryMat r s a i j + entryMat r s b i j
  simp only [entryMat_apply]
  split_ifs <;> simp

lemma entryMat_zero {k : ℕ} (r s : Fin k) :
    entryMat (A := A) r s 0 = 0 := by
  ext i j
  change entryMat (A := A) r s 0 i j = 0
  simp [entryMat_apply]

lemma entryMat_neg {k : ℕ} (r s : Fin k) (a : A) :
    entryMat r s (-a) = -entryMat r s a := by
  ext i j
  change entryMat r s (-a) i j = -(entryMat r s a i j)
  simp only [entryMat_apply]
  split_ifs <;> simp

lemma entryMat_smul {k : ℕ} (r s : Fin k) (c : ℂ) (a : A) :
    entryMat r s (c • a) = c • entryMat r s a := by
  ext i j
  change entryMat r s (c • a) i j = c • entryMat r s a i j
  simp only [entryMat_apply]
  split_ifs <;> simp

lemma entryMat_mul_entryMat {k : ℕ} (r s t : Fin k) (a b : A) :
    entryMat r s a * entryMat s t b = entryMat r t (a * b) := by
  ext i j
  rw [CStarMatrix.mul_apply, entryMat_apply]
  rw [Finset.sum_eq_single s]
  · simp only [entryMat_apply, and_true, true_and]
    by_cases hir : i = r <;> by_cases hjt : j = t <;> simp [hir, hjt]
  · intro l _ hls
    simp [entryMat_apply, hls]
  · intro hs; exact absurd (Finset.mem_univ s) hs

lemma entryMat_mul_mat_mul_entryMat {k : ℕ} (r a b s : Fin k)
    (M : CStarMatrix (Fin k) (Fin k) A) :
    entryMat r a (1 : A) * M * entryMat b s (1 : A) = entryMat r s (M a b) := by
  ext i j
  simp only [CStarMatrix.mul_apply, entryMat_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · by_cases hir : i = r <;> by_cases hjs : j = s <;> simp [hir, hjs]
    · intro l _ hla; simp [hla]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro l _ hlb; simp [hlb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

lemma one_eq_sum_entryMat {k : ℕ} :
    (1 : CStarMatrix (Fin k) (Fin k) A) = ∑ i : Fin k, entryMat i i (1 : A) := by
  ext r s
  rw [CStarMatrix.one_apply]
  have hsum : (∑ i : Fin k, entryMat i i (1 : A)) r s = ∑ i : Fin k, entryMat i i (1 : A) r s :=
    CStarMatrix.sum_apply _ _ r s
  rw [hsum, Finset.sum_eq_single r]
  · simp [entryMat_apply, eq_comm]
  · intro i _ hir; simp [entryMat_apply, Ne.symm hir]
  · intro hr; exact absurd (Finset.mem_univ r) hr

lemma continuous_entryMat {k : ℕ} (r s : Fin k) :
    Continuous (entryMat (A := A) (k := k) r s) := by
  have hM : Continuous (fun a : A ↦
      (Matrix.of fun i j : Fin k ↦ if i = r ∧ j = s then a else 0 : Matrix (Fin k) (Fin k) A)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases h : i = r ∧ j = s
    · convert (continuous_id : Continuous (fun a : A ↦ a)) using 1; ext a; simp [h]
    · convert (continuous_const : Continuous (fun _ : A ↦ (0 : A))) using 1; ext a; simp [h]
  exact CStarMatrix.ofMatrixL.continuous.comp hM

end MatrixEntryHelpers

section MatrixAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If `A` is a simple unital $C^*$-algebra and `k ≥ 1`, then `M_k(A)` is simple. -/
theorem isSimpleCStarAlgebra_cstarMatrix_of_isSimple (hS : IsSimpleCStarAlgebra A)
    {k : ℕ} (hk : 1 ≤ k) :
    IsSimpleCStarAlgebra (CStarMatrix (Fin k) (Fin k) A) := by
  have _ : Nontrivial A := hS.1
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨inferInstance, fun I hI_closed ↦ (eq_or_ne I ⊥).imp_right fun hI_ne ↦ ?_⟩
  let J : TwoSidedIdeal A :=
    TwoSidedIdeal.mk' {a : A | ∀ r s : Fin k, entryMat r s a ∈ I}
      (fun r s ↦ by rw [entryMat_zero]; exact I.zero_mem)
      (fun ha hb r s ↦ by rw [entryMat_add]; exact I.add_mem (ha r s) (hb r s))
      (fun ha r s ↦ by rw [entryMat_neg]; exact I.neg_mem (ha r s))
      (fun {x a} ha r s ↦ by
        rw [← entryMat_mul_entryMat r r s x a]; exact I.mul_mem_left _ _ (ha r s))
      (fun {a x} ha r s ↦ by
        rw [← entryMat_mul_entryMat r s s a x]; exact I.mul_mem_right _ _ (ha r s))
  have hJ_mem (a : A) : a ∈ J ↔ ∀ r s : Fin k, entryMat r s a ∈ I :=
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a
  have hJ_closed : IsClosed (J : Set A) := by
    have hset : (J : Set A) = ⋂ r : Fin k, ⋂ s : Fin k, entryMat r s ⁻¹' (I : Set _) := by
      ext a; simp [hJ_mem]
    rw [hset]
    exact isClosed_iInter fun r ↦
      isClosed_iInter fun s ↦ hI_closed.preimage (continuous_entryMat r s)
  have hJ_ne : J ≠ ⊥ := by
    have ⟨M, hMI, hM0⟩ : ∃ M ∈ I, M ≠ 0 := by
      by_contra h; push Not at h
      exact hI_ne (TwoSidedIdeal.ext fun x ↦ ⟨fun hx ↦ by simp [h x hx], fun hx ↦ by
        rw [TwoSidedIdeal.mem_bot] at hx; exact hx.symm ▸ I.zero_mem⟩)
    have ⟨a, b, hab⟩ : ∃ a b : Fin k, M a b ≠ 0 := by
      by_contra h; push Not at h; exact hM0 (CStarMatrix.ext fun a b ↦ h a b)
    intro hbot
    have hmem : M a b ∈ J := (hJ_mem _).mpr fun r s ↦ by
      rw [← entryMat_mul_mat_mul_entryMat r a b s M]
      exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hMI)
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem
    exact hab hmem
  have hJ_top : J = ⊤ := (hS.2 J hJ_closed).resolve_left hJ_ne
  have h1_mem : (1 : CStarMatrix (Fin k) (Fin k) A) ∈ I := by
    rw [one_eq_sum_entryMat]
    have h1J : (1 : A) ∈ J := by rw [hJ_top]; trivial
    exact sum_mem fun i _ ↦ (hJ_mem 1).mp h1J i i
  exact TwoSidedIdeal.ext fun w ↦
    ⟨fun _ ↦ trivial, fun _ ↦ by simpa using I.mul_mem_left w 1 h1_mem⟩

/-- Every nonzero positive matrix in `CStarMatrix (Fin k) (Fin k) A` has a nonzero positive
diagonal entry. -/
theorem exists_diag_nonneg_ne_zero {k : ℕ} {M : CStarMatrix (Fin k) (Fin k) A}
    (hM : 0 ≤ M) (hM0 : M ≠ 0) :
    ∃ i₀ : Fin k, 0 ≤ M i₀ i₀ ∧ M i₀ i₀ ≠ 0 := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  have hdiag (j : Fin k) : M j j = ∑ l : Fin k, star (R l j) * R l j := by
    rw [hR, CStarMatrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [CStarMatrix.star_apply]
  have hdiag_nonneg (j : Fin k) : 0 ≤ M j j := by
    rw [hdiag j]
    exact Finset.sum_nonneg fun l _ ↦ star_mul_self_nonneg (R l j)
  by_contra hall; push Not at hall
  have hR0 : R = 0 := by
    ext l j
    have hj0 : ∑ m : Fin k, star (R m j) * R m j = 0 := by
      rw [← hdiag j]; exact hall j (hdiag_nonneg j)
    have hterm_le : star (R l j) * R l j ≤ ∑ m : Fin k, star (R m j) * R m j :=
      Finset.single_le_sum (fun m _ ↦ star_mul_self_nonneg (R m j)) (Finset.mem_univ l)
    rw [hj0] at hterm_le
    exact star_mul_self_eq_zero.mp (le_antisymm hterm_le (star_mul_self_nonneg (R l j)))
  exact hM0 (by rw [hR, hR0, star_zero, zero_mul])

/-- One-line row extraction in `M_k(A)`: if `A` is unital purely infinite simple and `M ≥ 0`,
`M ≠ 0`, then `star V * M * V = 1` for some `V : CStarMatrix (Fin k) (Fin k) A`. -/
theorem exists_star_mul_mul_eq_one_cstarMatrix (hpi : IsPurelyInfiniteSimple A)
    {k : ℕ} {M : CStarMatrix (Fin k) (Fin k) A} (hM : 0 ≤ M) (hM0 : M ≠ 0) :
    ∃ V : CStarMatrix (Fin k) (Fin k) A, star V * M * V = 1 := by
  obtain ⟨i₀, hi₀_nn, hi₀_ne⟩ := exists_diag_nonneg_ne_zero hM hM0
  obtain ⟨y, hy⟩ := exists_star_mul_mul_eq_one hpi hi₀_nn hi₀_ne
  obtain ⟨t, ht⟩ := exists_orthogonal_isometries hpi k
  let V : CStarMatrix (Fin k) (Fin k) A :=
    CStarMatrix.ofMatrix (Matrix.of fun r s ↦ if r = i₀ then y * t s else 0)
  refine ⟨V, ?_⟩
  ext r s
  rw [CStarMatrix.mul_apply, CStarMatrix.one_apply]
  rw [Finset.sum_eq_single i₀]
  · rw [CStarMatrix.mul_apply, Finset.sum_eq_single i₀]
    · simp only [V, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        ↓reduceIte, star_mul]
      calc star (t r) * star y * M i₀ i₀ * (y * t s)
          = star (t r) * (star y * M i₀ i₀ * y) * t s := by simp only [mul_assoc]
        _ = star (t r) * t s := by rw [hy, mul_one]
        _ = if r = s then 1 else 0 := ht r s
    · intro l _ hli₀
      simp [V, CStarMatrix.star_apply, hli₀]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  · intro l _ hli₀
    simp [V, hli₀]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

/-- Matrix algebras `M_k(A)` (`k ≥ 1`) over a unital purely infinite simple $C^*$-algebra `A`
are purely infinite simple. -/
theorem isPurelyInfiniteSimple_cstarMatrix_of_isPurelyInfiniteSimple
    (hpi : IsPurelyInfiniteSimple A) {k : ℕ} (hk : 1 ≤ k) :
    IsPurelyInfiniteSimple (CStarMatrix (Fin k) (Fin k) A) := by
  refine ⟨isSimpleCStarAlgebra_cstarMatrix_of_isSimple hpi.1 hk, ⟨fun e ↦ ?_⟩,
    fun M N hM hM0 hN ↦ ?_⟩
  · let z0 : Fin k := ⟨0, hk⟩
    let f : A →ₗ[ℂ] ℂ :=
      { toFun := fun a ↦ e (entryMat z0 z0 a)
        map_add' := fun a b ↦ by rw [entryMat_add, map_add]
        map_smul' := fun c a ↦ by rw [entryMat_smul, map_smul]; rfl }
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have hEq : entryMat z0 z0 a = entryMat z0 z0 b := e.injective hab
      have h00 := congrArg (fun M : CStarMatrix (Fin k) (Fin k) A ↦ M z0 z0) hEq
      simpa [entryMat_apply] using h00
    exact not_finiteDimensional_of_isPurelyInfiniteSimple hpi
      (FiniteDimensional.of_injective f hf_inj)
  · obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN
    obtain ⟨V, hV⟩ := exists_star_mul_mul_eq_one_cstarMatrix hpi hM hM0
    intro ε hε
    refine ⟨V * B, ?_⟩
    have hEq : star (V * B) * M * (V * B) = N := by
      rw [star_mul]
      calc star B * star V * M * (V * B)
          = star B * (star V * M * V) * B := by simp only [mul_assoc]
        _ = star B * B := by rw [hV, mul_one]
        _ = N := hB.symm
    rw [hEq, sub_self, norm_zero]
    exact hε

end MatrixAlgebra

end CStarAlgebra.Kirchberg
