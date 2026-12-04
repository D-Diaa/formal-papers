module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Weak Residual Cones, Ridged Scales, and Euclidean Ball Projection

This module develops basic cone-duality and projection geometry on real vector spaces and real
inner product spaces, under standard Lean axioms.

## Main Definitions

* `Statistics.IsSymmetricCone`: sets closed under negation and nonnegative scalar multiplication.
* `Statistics.IsSymPosHomog`: nonnegative, even, positively homogeneous scale functionals.
* `Statistics.ridgedScale`: Euclidean combination $\sqrt{\| \psi \|^2 + \tau^2 \beta(\psi)^2}$.
* `Statistics.projectedResidual`: supremum of $A(\psi) / s(\psi)$ over $\psi \in \Psi$ with
  $s(\psi) \neq 0$.
* `Statistics.coneScale`: gauge-like infimum of $|c|$ over representations $\psi = c \cdot \varphi$
  with $\varphi$ in a generating set (defaulting to $0$ via `Real.sInf ∅ = 0` outside the cone
  $\mathbb{R} \cdot \mathrm{gen}$).
* `Statistics.ballProjection`: radial projection onto the closed ball of radius $G$.

## Main Results

* `Statistics.fenchel_cone_identity`: Fenchel conjugate identity over a symmetric cone,
  $\sup_{\psi \in \Psi} \bigl(A(\psi) - \frac{\alpha}{2} s(\psi)^2\bigr)
  = \frac{1}{2\alpha} \bigl(\sup_{\psi \in \Psi,\, s(\psi) \neq 0} A(\psi)/s(\psi)\bigr)^2$.
* `Statistics.coneScale_isSymPosHomog`: `coneScale gen` is nonnegative, even, and positively
  homogeneous for every generating set `gen`.
* `Statistics.lipschitzWith_one_ballProjection`: Euclidean ball projection is $1$-Lipschitz
  on every real inner product space.
-/

namespace Statistics

public section

section ConesAndScales

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A subset `Ψ` of a real vector space is a symmetric cone if it is closed under negation and
nonnegative scalar multiplication. -/
def IsSymmetricCone (Ψ : Set V) : Prop :=
  (∀ ψ ∈ Ψ, -ψ ∈ Ψ) ∧ (∀ r : ℝ, 0 ≤ r → ∀ ψ ∈ Ψ, r • ψ ∈ Ψ)

/-- Unfolding lemma for `IsSymmetricCone`. -/
theorem isSymmetricCone_def (Ψ : Set V) :
    IsSymmetricCone Ψ =
      ((∀ ψ ∈ Ψ, -ψ ∈ Ψ) ∧ (∀ r : ℝ, 0 ≤ r → ∀ ψ ∈ Ψ, r • ψ ∈ Ψ)) := by
  rfl

/-- Characterization of `IsSymmetricCone`. -/
theorem isSymmetricCone_iff (Ψ : Set V) :
    IsSymmetricCone Ψ ↔
      (∀ ψ ∈ Ψ, -ψ ∈ Ψ) ∧ (∀ r : ℝ, 0 ≤ r → ∀ ψ ∈ Ψ, r • ψ ∈ Ψ) := by
  rfl

/-- A symmetric cone is closed under negation. -/
theorem IsSymmetricCone.neg_mem {Ψ : Set V} (hΨ : IsSymmetricCone Ψ) {ψ : V} (hψ : ψ ∈ Ψ) :
    -ψ ∈ Ψ :=
  hΨ.1 ψ hψ

/-- A symmetric cone is closed under nonnegative scalar multiplication. -/
theorem IsSymmetricCone.smul_mem_of_nonneg {Ψ : Set V} (hΨ : IsSymmetricCone Ψ)
    {r : ℝ} (hr : 0 ≤ r) {ψ : V} (hψ : ψ ∈ Ψ) : r • ψ ∈ Ψ :=
  hΨ.2 r hr ψ hψ

/-- Every nonempty symmetric cone contains `0`. -/
theorem IsSymmetricCone.zero_mem {Ψ : Set V} (hΨ : IsSymmetricCone Ψ) (hne : Ψ.Nonempty) :
    (0 : V) ∈ Ψ := by
  rcases hne with ⟨ψ, hψ⟩
  have h := hΨ.2 0 le_rfl ψ hψ
  rwa [zero_smul] at h

/-- A symmetric cone is closed under arbitrary real scalar multiplication. -/
theorem IsSymmetricCone.smul_mem {Ψ : Set V} (hΨ : IsSymmetricCone Ψ)
    (c : ℝ) {ψ : V} (hψ : ψ ∈ Ψ) : c • ψ ∈ Ψ := by
  rcases le_total 0 c with hc | hc
  · exact hΨ.2 c hc ψ hψ
  · have h := hΨ.2 (-c) (neg_nonneg.mpr hc) (-ψ) (hΨ.1 ψ hψ)
    simpa [neg_smul, smul_neg] using h

/-- A functional `s : V → ℝ` is symmetric and positively homogeneous if it is nonnegative, even,
and satisfies `s (r • ψ) = r * s ψ` for all `r ≥ 0`. -/
def IsSymPosHomog (s : V → ℝ) : Prop :=
  (∀ ψ, 0 ≤ s ψ) ∧ (∀ ψ, s (-ψ) = s ψ) ∧ (∀ r : ℝ, 0 ≤ r → ∀ ψ, s (r • ψ) = r * s ψ)

/-- Unfolding lemma for `IsSymPosHomog`. -/
theorem isSymPosHomog_def (s : V → ℝ) :
    IsSymPosHomog s =
      ((∀ ψ, 0 ≤ s ψ) ∧ (∀ ψ, s (-ψ) = s ψ) ∧
        (∀ r : ℝ, 0 ≤ r → ∀ ψ, s (r • ψ) = r * s ψ)) := by
  rfl

/-- Characterization of `IsSymPosHomog`. -/
theorem isSymPosHomog_iff (s : V → ℝ) :
    IsSymPosHomog s ↔
      (∀ ψ, 0 ≤ s ψ) ∧ (∀ ψ, s (-ψ) = s ψ) ∧ (∀ r : ℝ, 0 ≤ r → ∀ ψ, s (r • ψ) = r * s ψ) := by
  rfl

/-- A symmetric positively homogeneous functional is nonnegative everywhere. -/
theorem IsSymPosHomog.nonneg {s : V → ℝ} (hs : IsSymPosHomog s) (ψ : V) : 0 ≤ s ψ :=
  hs.1 ψ

/-- A symmetric positively homogeneous functional is even. -/
theorem IsSymPosHomog.map_neg {s : V → ℝ} (hs : IsSymPosHomog s) (ψ : V) : s (-ψ) = s ψ :=
  hs.2.1 ψ

/-- A symmetric positively homogeneous functional scales linearly under nonnegative scalars. -/
theorem IsSymPosHomog.map_smul_of_nonneg {s : V → ℝ} (hs : IsSymPosHomog s)
    {r : ℝ} (hr : 0 ≤ r) (ψ : V) : s (r • ψ) = r * s ψ :=
  hs.2.2 r hr ψ

/-- A symmetric positively homogeneous functional vanishes at `0`. -/
theorem IsSymPosHomog.map_zero {s : V → ℝ} (hs : IsSymPosHomog s) : s 0 = 0 := by
  have h := hs.2.2 0 le_rfl (0 : V)
  simpa using h

/-- A symmetric positively homogeneous functional scales by `|c|` under arbitrary real scalars. -/
theorem IsSymPosHomog.map_smul {s : V → ℝ} (hs : IsSymPosHomog s) (c : ℝ) (ψ : V) :
    s (c • ψ) = |c| * s ψ := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, hs.2.2 c hc ψ]
  · rw [abs_of_nonpos hc]
    have h1 : c • ψ = (-c) • (-ψ) := by simp [neg_smul, smul_neg]
    rw [h1, hs.2.2 (-c) (neg_nonneg.mpr hc) (-ψ), hs.2.1 ψ]

end ConesAndScales

section RidgedScale

variable {V : Type*}

/-- Ridged scale combining a base scale `normV` and an auxiliary penalty scale `bullet` with
weight `τ`: $\sqrt{\mathrm{normV}(\psi)^2 + \tau^2\,\mathrm{bullet}(\psi)^2}$. -/
noncomputable def ridgedScale (normV bullet : V → ℝ) (τ : ℝ) (ψ : V) : ℝ :=
  Real.sqrt (normV ψ ^ 2 + τ ^ 2 * bullet ψ ^ 2)

/-- Unfolding lemma for `ridgedScale`. -/
theorem ridgedScale_def (normV bullet : V → ℝ) (τ : ℝ) :
    ridgedScale normV bullet τ = fun ψ ↦ Real.sqrt (normV ψ ^ 2 + τ ^ 2 * bullet ψ ^ 2) := by
  rfl

/-- Pointwise evaluation of `ridgedScale`. -/
@[simp]
theorem ridgedScale_apply (normV bullet : V → ℝ) (τ : ℝ) (ψ : V) :
    ridgedScale normV bullet τ ψ = Real.sqrt (normV ψ ^ 2 + τ ^ 2 * bullet ψ ^ 2) := by
  rfl

/-- `ridgedScale` is always nonnegative. -/
theorem ridgedScale_nonneg (normV bullet : V → ℝ) (τ : ℝ) (ψ : V) :
    0 ≤ ridgedScale normV bullet τ ψ :=
  Real.sqrt_nonneg _

/-- The square of `ridgedScale` equals the sum of squared components. -/
theorem ridgedScale_sq (normV bullet : V → ℝ) (τ : ℝ) (ψ : V) :
    ridgedScale normV bullet τ ψ ^ 2 = normV ψ ^ 2 + τ ^ 2 * bullet ψ ^ 2 := by
  rw [ridgedScale_apply, Real.sq_sqrt]
  positivity

/-- The base scale is bounded above by `ridgedScale`. -/
theorem normV_le_ridgedScale {normV bullet : V → ℝ} {τ : ℝ} {ψ : V} (h : 0 ≤ normV ψ) :
    normV ψ ≤ ridgedScale normV bullet τ ψ := by
  rw [ridgedScale_apply]
  have h1 : normV ψ ^ 2 ≤ normV ψ ^ 2 + τ ^ 2 * bullet ψ ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  calc
    normV ψ = Real.sqrt (normV ψ ^ 2) := (Real.sqrt_sq h).symm
    _ ≤ Real.sqrt (normV ψ ^ 2 + τ ^ 2 * bullet ψ ^ 2) := Real.sqrt_le_sqrt h1

/-- The weighted auxiliary scale is bounded above by `ridgedScale`. -/
theorem mul_bullet_le_ridgedScale {normV bullet : V → ℝ} {τ : ℝ} {ψ : V}
    (hτ : 0 ≤ τ) (hb : 0 ≤ bullet ψ) :
    τ * bullet ψ ≤ ridgedScale normV bullet τ ψ := by
  rw [ridgedScale_apply]
  have h1 : (τ * bullet ψ) ^ 2 ≤ normV ψ ^ 2 + τ ^ 2 * bullet ψ ^ 2 := by
    rw [mul_pow]
    exact le_add_of_nonneg_left (sq_nonneg _)
  calc
    τ * bullet ψ = Real.sqrt ((τ * bullet ψ) ^ 2) := (Real.sqrt_sq (mul_nonneg hτ hb)).symm
    _ ≤ Real.sqrt (normV ψ ^ 2 + τ ^ 2 * bullet ψ ^ 2) := Real.sqrt_le_sqrt h1

/-- `ridgedScale` is monotone in nonnegative ridge weights `τ`. -/
theorem ridgedScale_mono_tau {normV bullet : V → ℝ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂)
    (ψ : V) : ridgedScale normV bullet τ₁ ψ ≤ ridgedScale normV bullet τ₂ ψ := by
  rw [ridgedScale_apply, ridgedScale_apply]
  apply Real.sqrt_le_sqrt
  have hsq : τ₁ ^ 2 ≤ τ₂ ^ 2 := by nlinarith
  have hmul : τ₁ ^ 2 * bullet ψ ^ 2 ≤ τ₂ ^ 2 * bullet ψ ^ 2 :=
    mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  linarith

/-- The ridged combination of two symmetric positively homogeneous functionals is again symmetric
and positively homogeneous. -/
theorem IsSymPosHomog.ridgedScale [AddCommGroup V] [Module ℝ V] {normV bullet : V → ℝ}
    (hnorm : IsSymPosHomog normV) (hbul : IsSymPosHomog bullet) (τ : ℝ) :
    IsSymPosHomog (ridgedScale normV bullet τ) := by
  refine ⟨fun ψ ↦ ridgedScale_nonneg normV bullet τ ψ, fun ψ ↦ ?_, fun r hr ψ ↦ ?_⟩
  · simp [ridgedScale_apply, hnorm.map_neg, hbul.map_neg]
  · rw [ridgedScale_apply, ridgedScale_apply, hnorm.map_smul_of_nonneg hr,
      hbul.map_smul_of_nonneg hr]
    have hfac :
        (r * normV ψ) ^ 2 + τ ^ 2 * (r * bullet ψ) ^ 2 =
          r ^ 2 * (normV ψ ^ 2 + τ ^ 2 * bullet ψ ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

end RidgedScale

section ProjectedResidual

variable {V : Type*}

/-- Supremum of the ratio `A ψ / scale ψ` over elements `ψ ∈ Ψ` with `scale ψ ≠ 0`.
Because `Real.sSup` returns `0` on empty or unbounded-above sets, this defaults to `0` when no
element of `Ψ` has nonzero scale or when the ratios are not bounded above. -/
noncomputable def projectedResidual (A : V → ℝ) (Ψ : Set V) (scale : V → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ ψ ∈ Ψ, scale ψ ≠ 0 ∧ r = A ψ / scale ψ }

/-- Unfolding lemma for `projectedResidual`. -/
theorem projectedResidual_def (A : V → ℝ) (Ψ : Set V) (scale : V → ℝ) :
    projectedResidual A Ψ scale =
      sSup { r : ℝ | ∃ ψ ∈ Ψ, scale ψ ≠ 0 ∧ r = A ψ / scale ψ } := by
  rfl

/-- If `|A ψ| ≤ C * scale ψ` for all `ψ ∈ Ψ` with `0 ≤ C`, then `projectedResidual A Ψ scale ≤ C`.
-/
theorem projectedResidual_le_of_bound {A : V → ℝ} {Ψ : Set V} {scale : V → ℝ} {C : ℝ}
    (hscale : ∀ ψ ∈ Ψ, 0 ≤ scale ψ) (hbound : ∀ ψ ∈ Ψ, |A ψ| ≤ C * scale ψ) (hC : 0 ≤ C) :
    projectedResidual A Ψ scale ≤ C := by
  rw [projectedResidual_def]
  apply Real.sSup_le _ hC
  rintro r ⟨ψ, hψ, hsne, rfl⟩
  have hpos : 0 < scale ψ := lt_of_le_of_ne (hscale ψ hψ) (Ne.symm hsne)
  rw [div_le_iff₀ hpos]
  exact le_trans (le_abs_self (A ψ)) (hbound ψ hψ)

variable [AddCommGroup V] [Module ℝ V]

/-- The projected residual of an odd functional over a symmetric cone with a symmetric positively
homogeneous scale is nonnegative. -/
theorem projectedResidual_nonneg {A : V → ℝ} {Ψ : Set V} {scale : V → ℝ}
    (hΨ : IsSymmetricCone Ψ) (hscale : IsSymPosHomog scale) (hodd : ∀ ψ, A (-ψ) = -A ψ) :
    0 ≤ projectedResidual A Ψ scale := by
  rw [projectedResidual_def]
  set S : Set ℝ := { r : ℝ | ∃ ψ ∈ Ψ, scale ψ ≠ 0 ∧ r = A ψ / scale ψ }
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · rcases hne with ⟨r, ψ, hψ, hsne, rfl⟩
      rcases le_total 0 (A ψ / scale ψ) with hr | hr
      · exact le_trans hr (le_csSup hbdd ⟨ψ, hψ, hsne, rfl⟩)
      · have hneg_mem : -(A ψ / scale ψ) ∈ S := by
          refine ⟨-ψ, hΨ.neg_mem hψ, ?_, ?_⟩
          · rwa [hscale.map_neg]
          · rw [hodd, hscale.map_neg, neg_div]
        exact le_trans (neg_nonneg.mpr hr) (le_csSup hbdd hneg_mem)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Pointwise bound `|A ψ| ≤ projectedResidual A Ψ scale * scale ψ` on a symmetric cone when `A`
vanishes on the null set of `scale` and admits a finite ratio bound. -/
theorem abs_le_projectedResidual_mul_scale {A : V → ℝ} {Ψ : Set V} {scale : V → ℝ}
    (hΨ : IsSymmetricCone Ψ) (hscale : IsSymPosHomog scale) (hodd : ∀ ψ, A (-ψ) = -A ψ)
    (hzero : ∀ ψ ∈ Ψ, scale ψ = 0 → A ψ = 0)
    (hbdd : ∃ C, ∀ ψ ∈ Ψ, |A ψ| ≤ C * scale ψ) {ψ : V} (hψ : ψ ∈ Ψ) :
    |A ψ| ≤ projectedResidual A Ψ scale * scale ψ := by
  by_cases hs0 : scale ψ = 0
  · simp [hzero ψ hψ hs0, hs0]
  · have hpos : 0 < scale ψ := lt_of_le_of_ne (hscale.nonneg ψ) (Ne.symm hs0)
    rw [projectedResidual_def]
    set S : Set ℝ := { r : ℝ | ∃ φ ∈ Ψ, scale φ ≠ 0 ∧ r = A φ / scale φ }
    have hbddS : BddAbove S := by
      rcases hbdd with ⟨C, hC⟩
      refine ⟨C, ?_⟩
      rintro r ⟨φ, hφ, hφne, rfl⟩
      have hφpos : 0 < scale φ := lt_of_le_of_ne (hscale.nonneg φ) (Ne.symm hφne)
      rw [div_le_iff₀ hφpos]
      exact le_trans (le_abs_self (A φ)) (hC φ hφ)
    have h1 : A ψ / scale ψ ≤ sSup S := le_csSup hbddS ⟨ψ, hψ, hs0, rfl⟩
    have h2 : -(A ψ / scale ψ) ≤ sSup S := by
      apply le_csSup hbddS
      refine ⟨-ψ, hΨ.neg_mem hψ, ?_, ?_⟩
      · rwa [hscale.map_neg]
      · rw [hodd, hscale.map_neg, neg_div]
    have habs : |A ψ / scale ψ| ≤ sSup S := abs_le.mpr ⟨by linarith, h1⟩
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at habs
    exact habs

/-- Monotonicity of `projectedResidual` in the denominator scale functional. -/
theorem projectedResidual_antitone_scale {A : V → ℝ} {Ψ : Set V} {scale₁ scale₂ : V → ℝ}
    (hΨ : IsSymmetricCone Ψ) (hscale₁ : IsSymPosHomog scale₁) (hscale₂ : IsSymPosHomog scale₂)
    (hodd : ∀ ψ, A (-ψ) = -A ψ) (hle : ∀ ψ ∈ Ψ, scale₁ ψ ≤ scale₂ ψ)
    (hzero : ∀ ψ ∈ Ψ, scale₁ ψ = 0 → A ψ = 0)
    (hbdd : ∃ C, ∀ ψ ∈ Ψ, |A ψ| ≤ C * scale₁ ψ) :
    projectedResidual A Ψ scale₂ ≤ projectedResidual A Ψ scale₁ := by
  have hM : 0 ≤ projectedResidual A Ψ scale₁ := projectedResidual_nonneg hΨ hscale₁ hodd
  refine projectedResidual_le_of_bound (fun ψ _ ↦ hscale₂.nonneg ψ) (fun ψ hψ ↦ ?_) hM
  calc
    |A ψ| ≤ projectedResidual A Ψ scale₁ * scale₁ ψ :=
      abs_le_projectedResidual_mul_scale hΨ hscale₁ hodd hzero hbdd hψ
    _ ≤ projectedResidual A Ψ scale₁ * scale₂ ψ :=
      mul_le_mul_of_nonneg_left (hle ψ hψ) hM

/-- The projected residual with `ridgedScale` is antitone in nonnegative ridge weights `τ`. -/
theorem projectedResidual_antitone_tau {A normV bullet : V → ℝ} {Ψ : Set V} {τ₁ τ₂ : ℝ}
    (hΨ : IsSymmetricCone Ψ) (hnorm : IsSymPosHomog normV) (hbul : IsSymPosHomog bullet)
    (hodd : ∀ ψ, A (-ψ) = -A ψ) (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂)
    (hzero : ∀ ψ ∈ Ψ, ridgedScale normV bullet τ₁ ψ = 0 → A ψ = 0)
    (hbdd : ∃ C, ∀ ψ ∈ Ψ, |A ψ| ≤ C * ridgedScale normV bullet τ₁ ψ) :
    projectedResidual A Ψ (ridgedScale normV bullet τ₂) ≤
      projectedResidual A Ψ (ridgedScale normV bullet τ₁) :=
  projectedResidual_antitone_scale hΨ (hnorm.ridgedScale hbul τ₁) (hnorm.ridgedScale hbul τ₂)
    hodd (fun ψ _ ↦ ridgedScale_mono_tau hτ₁ hτ ψ) hzero hbdd

/-- Fenchel conjugate identity over a symmetric cone: maximizing the quadratic penalized functional
$A(\psi) - \frac{\alpha}{2} s(\psi)^2$ over $\psi \in \Psi$ yields
$\frac{1}{2\alpha} (\mathrm{projectedResidual}\;A\;\Psi\;s)^2$. -/
theorem fenchel_cone_identity {A : V → ℝ} {Ψ : Set V} {scale : V → ℝ} {α : ℝ}
    (hΨ : IsSymmetricCone Ψ) (h0 : (0 : V) ∈ Ψ) (hscale : IsSymPosHomog scale)
    (hodd : ∀ ψ, A (-ψ) = -A ψ) (hhom : ∀ r : ℝ, 0 ≤ r → ∀ ψ, A (r • ψ) = r * A ψ)
    (hzero : ∀ ψ ∈ Ψ, scale ψ = 0 → A ψ = 0)
    (hbdd : ∃ C, ∀ ψ ∈ Ψ, |A ψ| ≤ C * scale ψ) (hα : 0 < α) :
    sSup { r : ℝ | ∃ ψ ∈ Ψ, r = A ψ - (α / 2) * (scale ψ) ^ 2 } =
      (projectedResidual A Ψ scale) ^ 2 / (2 * α) := by
  set S_F : Set ℝ := { r : ℝ | ∃ ψ ∈ Ψ, r = A ψ - (α / 2) * (scale ψ) ^ 2 }
  set M : ℝ := projectedResidual A Ψ scale
  have hM : 0 ≤ M := projectedResidual_nonneg hΨ hscale hodd
  have h0_mem : (0 : ℝ) ∈ S_F := by
    refine ⟨0, h0, ?_⟩
    have hA0 : A 0 = 0 := by
      have h := hhom 0 le_rfl (0 : V)
      simpa using h
    simp [hA0, hscale.map_zero]
  have hupper_elem : ∀ r ∈ S_F, r ≤ M ^ 2 / (2 * α) := by
    rintro r ⟨ψ, hψ, rfl⟩
    have hA : A ψ ≤ M * scale ψ :=
      le_trans (le_abs_self (A ψ)) (abs_le_projectedResidual_mul_scale hΨ hscale hodd hzero hbdd hψ)
    have hsq : 0 ≤ (α / 2) * (scale ψ - M / α) ^ 2 := by positivity
    have hid :
        M * scale ψ - (α / 2) * (scale ψ) ^ 2 =
          M ^ 2 / (2 * α) - (α / 2) * (scale ψ - M / α) ^ 2 := by
      field_simp [hα.ne']
      ring
    linarith
  have hbddF : BddAbove S_F := ⟨M ^ 2 / (2 * α), hupper_elem⟩
  have hle : sSup S_F ≤ M ^ 2 / (2 * α) := Real.sSup_le hupper_elem (by positivity)
  have hSF_nonneg : 0 ≤ sSup S_F := le_csSup hbddF h0_mem
  have hge : M ^ 2 / (2 * α) ≤ sSup S_F := by
    set B : ℝ := Real.sqrt (2 * α * sSup S_F)
    have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
    have hB_sq : B ^ 2 = 2 * α * sSup S_F := Real.sq_sqrt (by positivity)
    have hMB : M ≤ B := by
      rw [show M = projectedResidual A Ψ scale from rfl, projectedResidual_def]
      apply Real.sSup_le _ hB_nonneg
      rintro r ⟨ψ, hψ, hsne, rfl⟩
      rcases le_total (A ψ / scale ψ) 0 with hr | hr
      · exact le_trans hr hB_nonneg
      · have hspos : 0 < scale ψ := lt_of_le_of_ne (hscale.nonneg ψ) (Ne.symm hsne)
        set r0 : ℝ := A ψ / scale ψ
        set t : ℝ := r0 / (α * scale ψ)
        have ht : 0 ≤ t := by positivity
        have hmem : r0 ^ 2 / (2 * α) ∈ S_F := by
          refine ⟨t • ψ, hΨ.smul_mem_of_nonneg ht hψ, ?_⟩
          rw [hhom t ht ψ, hscale.map_smul_of_nonneg ht ψ]
          have hAeq : A ψ = r0 * scale ψ := (div_eq_iff hspos.ne').mp rfl
          rw [hAeq]
          simp only [t]
          field_simp [hα.ne', hspos.ne']
          ring
        have hleSF : r0 ^ 2 / (2 * α) ≤ sSup S_F := le_csSup hbddF hmem
        have hr0_sq : r0 ^ 2 ≤ B ^ 2 := by
          rw [hB_sq]
          exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * α)).mp hleSF |>.trans_eq (by ring)
        have hr0_le : r0 ≤ Real.sqrt (B ^ 2) := by
          calc
            r0 = Real.sqrt (r0 ^ 2) := (Real.sqrt_sq hr).symm
            _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hr0_sq
        rwa [Real.sqrt_sq hB_nonneg] at hr0_le
    have hM_sq : M ^ 2 ≤ 2 * α * sSup S_F := by
      calc
        M ^ 2 ≤ B ^ 2 := by nlinarith
        _ = 2 * α * sSup S_F := hB_sq
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * α)]
    linarith
  exact le_antisymm hle hge

end ProjectedResidual

section ConeScale

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Infimum of `|c|` over representations `ψ = c • φ` with `φ ∈ gen`.
Because `Real.sInf ∅ = 0`, this defaults to `0` on vectors outside the cone `ℝ • gen`. -/
noncomputable def coneScale (gen : Set V) (ψ : V) : ℝ :=
  sInf { r : ℝ | ∃ c : ℝ, ∃ φ ∈ gen, ψ = c • φ ∧ r = |c| }

/-- Unfolding lemma for `coneScale`. -/
theorem coneScale_def (gen : Set V) :
    coneScale gen = fun ψ ↦ sInf { r : ℝ | ∃ c : ℝ, ∃ φ ∈ gen, ψ = c • φ ∧ r = |c| } := by
  rfl

/-- Pointwise evaluation of `coneScale`. -/
@[simp]
theorem coneScale_apply (gen : Set V) (ψ : V) :
    coneScale gen ψ = sInf { r : ℝ | ∃ c : ℝ, ∃ φ ∈ gen, ψ = c • φ ∧ r = |c| } := by
  rfl

/-- `coneScale` is always nonnegative. -/
theorem coneScale_nonneg (gen : Set V) (ψ : V) : 0 ≤ coneScale gen ψ := by
  rw [coneScale_apply]
  apply Real.sInf_nonneg
  rintro r ⟨c, -, -, -, rfl⟩
  exact abs_nonneg c

/-- `coneScale` vanishes at `0`. -/
theorem coneScale_zero (gen : Set V) : coneScale gen 0 = 0 := by
  apply le_antisymm _ (coneScale_nonneg gen 0)
  rw [coneScale_apply]
  by_cases hne : gen.Nonempty
  · rcases hne with ⟨φ, hφ⟩
    have hbdd : BddBelow { r : ℝ | ∃ c : ℝ, ∃ φ' ∈ gen, (0 : V) = c • φ' ∧ r = |c| } := by
      refine ⟨0, ?_⟩
      rintro r ⟨c, -, -, -, rfl⟩
      exact abs_nonneg c
    have hmem : (0 : ℝ) ∈ { r : ℝ | ∃ c : ℝ, ∃ φ' ∈ gen, (0 : V) = c • φ' ∧ r = |c| } :=
      ⟨0, φ, hφ, (zero_smul ℝ φ).symm, abs_zero.symm⟩
    exact csInf_le hbdd hmem
  · have hemp : { r : ℝ | ∃ c : ℝ, ∃ φ' ∈ gen, (0 : V) = c • φ' ∧ r = |c| } = ∅ := by
      ext r
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨c, φ, hφ, -, -⟩
      exact hne ⟨φ, hφ⟩
    rw [hemp, Real.sInf_empty]

/-- `coneScale` is even. -/
theorem coneScale_neg (gen : Set V) (ψ : V) : coneScale gen (-ψ) = coneScale gen ψ := by
  rw [coneScale_apply, coneScale_apply]
  congr 1
  ext r
  constructor
  · rintro ⟨c, φ, hφ, hψ, rfl⟩
    refine ⟨-c, φ, hφ, ?_, (abs_neg c).symm⟩
    rw [neg_smul, ← hψ, neg_neg]
  · rintro ⟨c, φ, hφ, hψ, rfl⟩
    refine ⟨-c, φ, hφ, ?_, (abs_neg c).symm⟩
    rw [neg_smul, ← hψ]

/-- `coneScale` is positively homogeneous under strictly positive scalars. -/
theorem coneScale_smul_pos (gen : Set V) {r : ℝ} (hr : 0 < r) (ψ : V) :
    coneScale gen (r • ψ) = r * coneScale gen ψ := by
  rw [coneScale_apply, coneScale_apply]
  set S₁ : Set ℝ := { t : ℝ | ∃ c : ℝ, ∃ φ ∈ gen, r • ψ = c • φ ∧ t = |c| }
  set S₂ : Set ℝ := { t : ℝ | ∃ c : ℝ, ∃ φ ∈ gen, ψ = c • φ ∧ t = |c| }
  have hS₁ : S₁ = (fun t ↦ r * t) '' S₂ := by
    ext u
    constructor
    · rintro ⟨c, φ, hφ, heq, rfl⟩
      refine ⟨|r⁻¹ * c|, ⟨r⁻¹ * c, φ, hφ, ?_, rfl⟩, ?_⟩
      · calc
          ψ = r⁻¹ • (r • ψ) := (inv_smul_smul₀ hr.ne' ψ).symm
          _ = r⁻¹ • (c • φ) := by rw [heq]
          _ = (r⁻¹ * c) • φ := smul_smul r⁻¹ c φ
      · dsimp only
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    · rintro ⟨t, ⟨c, φ, hφ, heq, rfl⟩, rfl⟩
      refine ⟨r * c, φ, hφ, ?_, ?_⟩
      · rw [mul_smul, ← heq]
      · rw [abs_mul, abs_of_pos hr]
  rw [hS₁]
  by_cases hne : S₂.Nonempty
  · have hbdd₂ : BddBelow S₂ := ⟨0, by rintro t ⟨c, -, -, -, rfl⟩; exact abs_nonneg c⟩
    have hbdd₁ : BddBelow ((fun t ↦ r * t) '' S₂) := by
      refine ⟨0, ?_⟩
      rintro u ⟨t, ⟨c, -, -, -, rfl⟩, rfl⟩
      exact mul_nonneg hr.le (abs_nonneg c)
    apply le_antisymm
    · rw [← div_le_iff₀' hr]
      apply le_csInf hne
      intro t ht
      rw [div_le_iff₀' hr]
      exact csInf_le hbdd₁ ⟨t, ht, rfl⟩
    · apply le_csInf (hne.image _)
      rintro u ⟨t, ht, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd₂ ht) hr.le
  · have hemp : S₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hemp]

/-- `coneScale gen` is symmetric and positively homogeneous on the whole space for any
generating set `gen` (including outside `ℝ • gen`, where the `Real.sInf ∅ = 0` convention gives
the value `0`). -/
theorem coneScale_isSymPosHomog (gen : Set V) : IsSymPosHomog (coneScale gen) := by
  refine ⟨coneScale_nonneg gen, coneScale_neg gen, fun r hr ψ ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hpos
  · rw [zero_smul, zero_mul, coneScale_zero]
  · exact coneScale_smul_pos gen hpos ψ

/-- If `φ ∈ gen`, then `coneScale gen (c • φ) ≤ |c|`. -/
theorem coneScale_le_abs {gen : Set V} {φ : V} (hφ : φ ∈ gen) (c : ℝ) :
    coneScale gen (c • φ) ≤ |c| := by
  rw [coneScale_apply]
  have hbdd : BddBelow { r : ℝ | ∃ d : ℝ, ∃ φ' ∈ gen, c • φ = d • φ' ∧ r = |d| } := by
    refine ⟨0, ?_⟩
    rintro r ⟨d, -, -, -, rfl⟩
    exact abs_nonneg d
  exact csInf_le hbdd ⟨c, φ, hφ, rfl, rfl⟩

end ConeScale

section BallProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial projection onto the closed ball of radius `G` centered at the origin (for `G ≥ 0`). -/
noncomputable def ballProjection (G : ℝ) (v : E) : E :=
  min 1 (G / ‖v‖) • v

/-- Unfolding lemma for `ballProjection`. -/
theorem ballProjection_def (G : ℝ) :
    ballProjection (E := E) G = fun v ↦ min 1 (G / ‖v‖) • v := by
  rfl

/-- Pointwise evaluation of `ballProjection`. -/
@[simp]
theorem ballProjection_apply (G : ℝ) (v : E) :
    ballProjection G v = min 1 (G / ‖v‖) • v := by
  rfl

/-- `ballProjection` maps `0` to `0`. -/
theorem ballProjection_zero (G : ℝ) : ballProjection G (0 : E) = 0 := by
  simp [ballProjection_apply]

/-- `ballProjection` fixes every vector of norm at most `G`. -/
theorem ballProjection_eq_self_of_norm_le {G : ℝ} {v : E} (hv : ‖v‖ ≤ G) :
    ballProjection G v = v := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have h1 : 1 ≤ G / ‖v‖ := (one_le_div hpos).mpr hv
    rw [ballProjection_apply, min_eq_left h1, one_smul]

/-- The image of any vector under `ballProjection G` has norm at most `G`. -/
theorem norm_ballProjection_le {G : ℝ} (hG : 0 ≤ G) (v : E) :
    ‖ballProjection G v‖ ≤ G := by
  by_cases hv0 : v = 0
  · subst hv0; simpa
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hdiv_nonneg : 0 ≤ G / ‖v‖ := div_nonneg hG hpos.le
    have hmin_nonneg : 0 ≤ min 1 (G / ‖v‖) := le_min zero_le_one hdiv_nonneg
    rw [ballProjection_apply, norm_smul, Real.norm_of_nonneg hmin_nonneg]
    calc
      min 1 (G / ‖v‖) * ‖v‖ ≤ (G / ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = G := div_mul_cancel₀ G hpos.ne'

private theorem inner_sub_ballProjection_nonpos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : ℝ} (hG : 0 ≤ G) (x z : H) (hz : ‖z‖ ≤ G) :
    inner ℝ (x - ballProjection G x) (z - ballProjection G x) ≤ 0 := by
  by_cases hx : ‖x‖ ≤ G
  · rw [ballProjection_eq_self_of_norm_le hx, sub_self, inner_zero_left]
  · push Not at hx
    have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hG hx
    have hdiv_lt : G / ‖x‖ < 1 := (div_lt_one hxpos).mpr hx
    have hproj : ballProjection G x = (G / ‖x‖) • x := by
      rw [ballProjection_apply, min_eq_right hdiv_lt.le]
    have hdiff : x - ballProjection G x = (1 - G / ‖x‖) • x := by
      rw [hproj, sub_smul, one_smul]
    rw [hdiff, hproj, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hc : 0 < 1 - G / ‖x‖ := sub_pos.mpr hdiv_lt
    have hcs : inner ℝ x z ≤ G * ‖x‖ := by
      calc
        inner ℝ x z ≤ ‖x‖ * ‖z‖ := real_inner_le_norm x z
        _ ≤ ‖x‖ * G := mul_le_mul_of_nonneg_left hz hxpos.le
        _ = G * ‖x‖ := mul_comm _ _
    have hterm : (G / ‖x‖) * ‖x‖ ^ 2 = G * ‖x‖ := by
      field_simp [hxpos.ne']
    rw [hterm]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hcs)

/-- Euclidean ball projection is `1`-Lipschitz on every real inner product space. -/
theorem lipschitzWith_one_ballProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : ℝ} (hG : 0 ≤ G) :
    LipschitzWith 1 (ballProjection (E := H) G) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set px := ballProjection G x
  set py := ballProjection G y
  have h1 : inner ℝ (x - px) (py - px) ≤ 0 :=
    inner_sub_ballProjection_nonpos hG x py (norm_ballProjection_le hG y)
  have h2 : inner ℝ (y - py) (px - py) ≤ 0 :=
    inner_sub_ballProjection_nonpos hG y px (norm_ballProjection_le hG x)
  have hsum : inner ℝ (x - px) (py - px) + inner ℝ (y - py) (px - py) ≤ 0 := add_nonpos h1 h2
  have hrewrite :
      inner ℝ (x - px) (py - px) + inner ℝ (y - py) (px - py) =
        ‖px - py‖ ^ 2 - inner ℝ (x - y) (px - py) := by
    have hneg : py - px = -(px - py) := by abel
    rw [hneg, inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
      show (y - py) - (x - px) = (px - py) - (x - y) by abel,
      inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hrewrite, sub_nonpos] at hsum
  have hsq : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ :=
    le_trans hsum (real_inner_le_norm (x - y) (px - py))
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end BallProjection

end

end Statistics
