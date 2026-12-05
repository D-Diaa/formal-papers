module

public import PaperLib.Geometry.Affine.Galilean.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Pseudo-Galilean Metric, Cross Product, Causal Classification, and Motion Group

This module develops the foundational metric, causal, cross-product, and symmetry structures on
three-dimensional pseudo-Galilean space $\mathbb{G}_3^1$, represented on `Fin 3 → ℝ` using
coordinate triples `PaperLib.GalileanSpace.vec3`:

- Causal classification of isotropic vectors ($X_0 = 0$) into spacelike ($X_1^2 - X_2^2 > 0$),
  timelike ($X_1^2 - X_2^2 < 0$), and lightlike ($X_1^2 - X_2^2 = 0$) vectors.
- The piecewise pseudo-Galilean scalar product `PaperLib.PseudoGalileanSpace.pgInner`,
  pseudo-Galilean norm `PaperLib.PseudoGalileanSpace.pgNorm`, unit vectors
  `PaperLib.PseudoGalileanSpace.IsUnitPGVec`, and an explicit counterexample to global additivity
  of `pgInner`.
- The globally $\mathbb{R}$-bilinear pseudo-Galilean cross product
  `PaperLib.PseudoGalileanSpace.pgCross`, anticommutativity, isotropic-valuedness, and
  unconditional left/right orthogonality with respect to `pgInner`.
- The six-parameter pseudo-Galilean rigid motion group `PaperLib.PseudoGalileanSpace.pgMotion`,
  exact inversion, and invariance of `pgInner` and `pgNorm` on displacements.

## Main definitions

- `PaperLib.PseudoGalileanSpace.isoLorentz`, `PaperLib.PseudoGalileanSpace.IsSpacelikeIsoVec`,
  `PaperLib.PseudoGalileanSpace.IsTimelikeIsoVec`,
  `PaperLib.PseudoGalileanSpace.IsLightlikeIsoVec`: isotropic $(1, 1)$-Lorentzian pairing and
  causal trichotomy predicates.
- `PaperLib.PseudoGalileanSpace.pgInner`, `PaperLib.PseudoGalileanSpace.pgNorm`,
  `PaperLib.PseudoGalileanSpace.IsUnitPGVec`: piecewise pseudo-Galilean metric, norm, and unit
  vectors.
- `PaperLib.PseudoGalileanSpace.pgCross`, `PaperLib.PseudoGalileanSpace.pgCrossBilin`:
  pseudo-Galilean cross product and bundled bilinear map.
- `PaperLib.PseudoGalileanSpace.pgMotion`: six-parameter pseudo-Galilean rigid motion group.

## Main results

- `PaperLib.PseudoGalileanSpace.isSpacelike_or_timelike_or_lightlike`: causal trichotomy for
  isotropic vectors.
- `PaperLib.PseudoGalileanSpace.pgInner_e₁_add_e₂_e₂_ne`,
  `PaperLib.PseudoGalileanSpace.pgNorm_eq_zero_iff`, `PaperLib.PseudoGalileanSpace.pgNorm_smul`:
  non-additivity of `pgInner`, norm vanishing criterion, and absolute homogeneity.
- `PaperLib.PseudoGalileanSpace.pgInner_pgCross_left`,
  `PaperLib.PseudoGalileanSpace.pgInner_pgCross_right`: unconditional left and right orthogonality
  of the cross product.
- `PaperLib.PseudoGalileanSpace.pgInner_pgMotion_sub`,
  `PaperLib.PseudoGalileanSpace.pgNorm_pgMotion_sub`: invariance of `pgInner` and `pgNorm` under
  pseudo-Galilean rigid motions.

## References

- B. Divjak and Ž. Milin Šipuš, *Special curves on ruled surfaces in Galilean and
  pseudo-Galilean spaces*, Acta Math. Hungar., 2002, DOI: `10.1023/a:1022821824927`.
- B. Divjak and Ž. Milin Šipuš, *Some special surfaces in the pseudo-Galilean space*,
  Acta Math. Hungar., 2007, DOI: `10.1007/s10474-007-6171-x`.
- A. Ballesteros, F. J. Herranz, M. A. del Olmo, and M. Santander, *Quantum structure of the
  motion groups of the two-dimensional Cayley-Klein geometries*, J. Phys. A, 1993,
  DOI: `10.1088/0305-4470/26/21/019`.
- D. N. Kupeli, *Singular Semi-Riemannian Geometry*, Springer, 1996,
  DOI: `10.1007/978-94-015-8761-7`.
-/

public section

namespace PaperLib.PseudoGalileanSpace

open PaperLib.GalileanSpace

section CausalClassification

/-- The isotropic $(+, -)$ Lorentzian bilinear pairing $X_1 Y_1 - X_2 Y_2$ on `Fin 3 → ℝ`. -/
@[expose]
def isoLorentz (X Y : Fin 3 → ℝ) : ℝ :=
  X 1 * Y 1 - X 2 * Y 2

/-- Definitional formula for `PaperLib.PseudoGalileanSpace.isoLorentz`. -/
lemma isoLorentz_def (X Y : Fin 3 → ℝ) : isoLorentz X Y = X 1 * Y 1 - X 2 * Y 2 := rfl

@[simp, grind =]
lemma isoLorentz_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    isoLorentz (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = y₁ * y₂ - z₁ * z₂ := rfl

/-- Symmetry of `PaperLib.PseudoGalileanSpace.isoLorentz`. -/
lemma isoLorentz_comm (X Y : Fin 3 → ℝ) : isoLorentz X Y = isoLorentz Y X := by
  simp only [isoLorentz_def]
  ring

@[simp, grind =]
lemma isoLorentz_zero_left (Y : Fin 3 → ℝ) : isoLorentz 0 Y = 0 := by
  simp [isoLorentz_def]

@[simp, grind =]
lemma isoLorentz_zero_right (X : Fin 3 → ℝ) : isoLorentz X 0 = 0 := by
  simp [isoLorentz_def]

lemma isoLorentz_add_left (X Y Z : Fin 3 → ℝ) :
    isoLorentz (X + Y) Z = isoLorentz X Z + isoLorentz Y Z := by
  simp only [isoLorentz_def, Pi.add_apply]
  ring

lemma isoLorentz_add_right (X Y Z : Fin 3 → ℝ) :
    isoLorentz X (Y + Z) = isoLorentz X Y + isoLorentz X Z := by
  simp only [isoLorentz_def, Pi.add_apply]
  ring

lemma isoLorentz_smul_left (c : ℝ) (X Y : Fin 3 → ℝ) :
    isoLorentz (c • X) Y = c * isoLorentz X Y := by
  simp only [isoLorentz_def, Pi.smul_apply, smul_eq_mul]
  ring

lemma isoLorentz_smul_right (c : ℝ) (X Y : Fin 3 → ℝ) :
    isoLorentz X (c • Y) = c * isoLorentz X Y := by
  simp only [isoLorentz_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- An isotropic vector $X \in \mathbb{G}_3^1$ is *spacelike* if $X_0 = 0$ and
$X_1^2 - X_2^2 > 0$. -/
@[expose]
def IsSpacelikeIsoVec (X : Fin 3 → ℝ) : Prop :=
  IsIsotropicVec X ∧ 0 < X 1 ^ 2 - X 2 ^ 2

lemma isSpacelikeIsoVec_def (X : Fin 3 → ℝ) :
    IsSpacelikeIsoVec X = (IsIsotropicVec X ∧ 0 < X 1 ^ 2 - X 2 ^ 2) := rfl

@[grind =]
lemma isSpacelikeIsoVec_iff (X : Fin 3 → ℝ) :
    IsSpacelikeIsoVec X ↔ X 0 = 0 ∧ 0 < X 1 ^ 2 - X 2 ^ 2 := Iff.rfl

/-- An isotropic vector $X \in \mathbb{G}_3^1$ is *timelike* if $X_0 = 0$ and
$X_1^2 - X_2^2 < 0$. -/
@[expose]
def IsTimelikeIsoVec (X : Fin 3 → ℝ) : Prop :=
  IsIsotropicVec X ∧ X 1 ^ 2 - X 2 ^ 2 < 0

lemma isTimelikeIsoVec_def (X : Fin 3 → ℝ) :
    IsTimelikeIsoVec X = (IsIsotropicVec X ∧ X 1 ^ 2 - X 2 ^ 2 < 0) := rfl

@[grind =]
lemma isTimelikeIsoVec_iff (X : Fin 3 → ℝ) :
    IsTimelikeIsoVec X ↔ X 0 = 0 ∧ X 1 ^ 2 - X 2 ^ 2 < 0 := Iff.rfl

/-- An isotropic vector $X \in \mathbb{G}_3^1$ is *lightlike* if $X_0 = 0$ and
$X_1^2 - X_2^2 = 0$. -/
@[expose]
def IsLightlikeIsoVec (X : Fin 3 → ℝ) : Prop :=
  IsIsotropicVec X ∧ X 1 ^ 2 - X 2 ^ 2 = 0

lemma isLightlikeIsoVec_def (X : Fin 3 → ℝ) :
    IsLightlikeIsoVec X = (IsIsotropicVec X ∧ X 1 ^ 2 - X 2 ^ 2 = 0) := rfl

@[grind =]
lemma isLightlikeIsoVec_iff (X : Fin 3 → ℝ) :
    IsLightlikeIsoVec X ↔ X 0 = 0 ∧ X 1 ^ 2 - X 2 ^ 2 = 0 := Iff.rfl

lemma isLightlikeIsoVec_iff_eq_or_eq_neg {X : Fin 3 → ℝ} (hX : IsIsotropicVec X) :
    IsLightlikeIsoVec X ↔ X 1 = X 2 ∨ X 1 = -X 2 := by
  rw [isLightlikeIsoVec_iff]
  have hsq : X 1 ^ 2 - X 2 ^ 2 = (X 1 - X 2) * (X 1 + X 2) := by ring
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hX, ?_⟩⟩
  · rw [hsq, mul_eq_zero] at h
    rcases h with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rcases h with h1 | h2
    · rw [h1, sub_self]
    · rw [h2]; ring

/-- Every isotropic vector is spacelike, timelike, or lightlike. -/
theorem isSpacelike_or_timelike_or_lightlike {X : Fin 3 → ℝ} (hX : IsIsotropicVec X) :
    IsSpacelikeIsoVec X ∨ IsTimelikeIsoVec X ∨ IsLightlikeIsoVec X := by
  rcases lt_trichotomy (X 1 ^ 2 - X 2 ^ 2) 0 with hlt | heq | hgt
  · exact Or.inr (Or.inl ⟨hX, hlt⟩)
  · exact Or.inr (Or.inr ⟨hX, heq⟩)
  · exact Or.inl ⟨hX, hgt⟩

lemma not_isSpacelikeIsoVec_and_isTimelikeIsoVec (X : Fin 3 → ℝ) :
    ¬ (IsSpacelikeIsoVec X ∧ IsTimelikeIsoVec X) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  linarith

lemma not_isSpacelikeIsoVec_and_isLightlikeIsoVec (X : Fin 3 → ℝ) :
    ¬ (IsSpacelikeIsoVec X ∧ IsLightlikeIsoVec X) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  linarith

lemma not_isTimelikeIsoVec_and_isLightlikeIsoVec (X : Fin 3 → ℝ) :
    ¬ (IsTimelikeIsoVec X ∧ IsLightlikeIsoVec X) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  linarith

end CausalClassification

section PseudoGalileanInnerAndNorm

/-- The *pseudo-Galilean scalar product* $g(X, Y)$ on $\mathbb{G}_3^1$: $X_1 Y_1 - X_2 Y_2$ when
$X_0 = Y_0 = 0$, and $X_0 Y_0$ when $X_0 \neq 0$ or $Y_0 \neq 0$. -/
@[expose]
noncomputable def pgInner (X Y : Fin 3 → ℝ) : ℝ :=
  if X 0 = 0 ∧ Y 0 = 0 then isoLorentz X Y else X 0 * Y 0

lemma pgInner_def (X Y : Fin 3 → ℝ) :
    pgInner X Y = if X 0 = 0 ∧ Y 0 = 0 then isoLorentz X Y else X 0 * Y 0 := rfl

lemma pgInner_of_isotropic {X Y : Fin 3 → ℝ} (hX : X 0 = 0) (hY : Y 0 = 0) :
    pgInner X Y = X 1 * Y 1 - X 2 * Y 2 :=
  ite_eq_left ⟨hX, hY⟩

lemma pgInner_of_or_ne_zero {X Y : Fin 3 → ℝ} (h : X 0 ≠ 0 ∨ Y 0 ≠ 0) :
    pgInner X Y = X 0 * Y 0 :=
  ite_eq_right fun ⟨hX, hY⟩ ↦ h.elim (absurd hX) (absurd hY)

lemma pgInner_of_nonIsotropic_left {X : Fin 3 → ℝ} (hX : X 0 ≠ 0) (Y : Fin 3 → ℝ) :
    pgInner X Y = X 0 * Y 0 :=
  pgInner_of_or_ne_zero (Or.inl hX)

lemma pgInner_of_nonIsotropic_right (X : Fin 3 → ℝ) {Y : Fin 3 → ℝ} (hY : Y 0 ≠ 0) :
    pgInner X Y = X 0 * Y 0 :=
  pgInner_of_or_ne_zero (Or.inr hY)

@[simp, grind =]
lemma pgInner_vec3_isotropic (y₁ z₁ y₂ z₂ : ℝ) :
    pgInner (vec3 0 y₁ z₁) (vec3 0 y₂ z₂) = y₁ * y₂ - z₁ * z₂ :=
  pgInner_of_isotropic rfl rfl

lemma pgInner_self (X : Fin 3 → ℝ) :
    pgInner X X = if X 0 = 0 then X 1 ^ 2 - X 2 ^ 2 else X 0 ^ 2 := by
  by_cases hX : X 0 = 0
  · rw [ite_eq_left hX, pgInner_of_isotropic hX hX]
    ring
  · rw [ite_eq_right hX, pgInner_of_nonIsotropic_left hX X]
    ring

/-- Symmetry of `PaperLib.PseudoGalileanSpace.pgInner`. -/
theorem pgInner_comm (X Y : Fin 3 → ℝ) : pgInner X Y = pgInner Y X := by
  by_cases h : X 0 = 0 ∧ Y 0 = 0
  · rw [pgInner_of_isotropic h.1 h.2, pgInner_of_isotropic h.2 h.1]
    ring
  · have h₁ : X 0 ≠ 0 ∨ Y 0 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h hc
    rw [pgInner_of_or_ne_zero h₁, pgInner_of_or_ne_zero h₁.symm, mul_comm]

@[simp, grind =]
lemma pgInner_zero_left (Y : Fin 3 → ℝ) : pgInner 0 Y = 0 := by
  by_cases hY : Y 0 = 0
  · rw [pgInner_of_isotropic rfl hY]
    simp
  · rw [pgInner_of_nonIsotropic_right 0 hY]
    simp

@[simp, grind =]
lemma pgInner_zero_right (X : Fin 3 → ℝ) : pgInner X 0 = 0 := by
  rw [pgInner_comm, pgInner_zero_left]

/-- Left scalar homogeneity of `PaperLib.PseudoGalileanSpace.pgInner`. -/
theorem pgInner_smul_left (c : ℝ) (X Y : Fin 3 → ℝ) :
    pgInner (c • X) Y = c * pgInner X Y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases h : X 0 = 0 ∧ Y 0 = 0
    · have hcX : (c • X) 0 = 0 := by simp [h.1]
      rw [pgInner_of_isotropic hcX h.2, pgInner_of_isotropic h.1 h.2]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · have h₁ : X 0 ≠ 0 ∨ Y 0 ≠ 0 := by
        by_contra hc'
        push Not at hc'
        exact h hc'
      have h₂ : (c • X) 0 ≠ 0 ∨ Y 0 ≠ 0 :=
        h₁.imp (fun hX ↦ by simp [hc, hX]) id
      rw [pgInner_of_or_ne_zero h₂, pgInner_of_or_ne_zero h₁]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Right scalar homogeneity of `PaperLib.PseudoGalileanSpace.pgInner`. -/
theorem pgInner_smul_right (c : ℝ) (X Y : Fin 3 → ℝ) :
    pgInner X (c • Y) = c * pgInner X Y := by
  rw [pgInner_comm X (c • Y), pgInner_smul_left, pgInner_comm Y X]

theorem pgInner_smul_same (c : ℝ) (X Y : Fin 3 → ℝ) :
    pgInner (c • X) (c • Y) = c ^ 2 * pgInner X Y := by
  rw [pgInner_smul_left, pgInner_smul_right]
  ring

@[simp, grind =]
lemma pgInner_neg_neg (X Y : Fin 3 → ℝ) : pgInner (-X) (-Y) = pgInner X Y := by
  simpa using pgInner_smul_same (-1) X Y

lemma pgInner_add_left_of_isotropic {X Y Z : Fin 3 → ℝ}
    (hX : X 0 = 0) (hY : Y 0 = 0) (hZ : Z 0 = 0) :
    pgInner (X + Y) Z = pgInner X Z + pgInner Y Z := by
  have hXY : (X + Y) 0 = 0 := by simp [hX, hY]
  rw [pgInner_of_isotropic hXY hZ, pgInner_of_isotropic hX hZ, pgInner_of_isotropic hY hZ]
  simp only [Pi.add_apply]
  ring

lemma pgInner_add_right_of_isotropic {X Y Z : Fin 3 → ℝ}
    (hX : X 0 = 0) (hY : Y 0 = 0) (hZ : Z 0 = 0) :
    pgInner X (Y + Z) = pgInner X Y + pgInner X Z := by
  rw [pgInner_comm X (Y + Z), pgInner_add_left_of_isotropic hY hZ hX,
    pgInner_comm Y X, pgInner_comm Z X]

lemma pgInner_add_left_of_nonIsotropic_right {X Y Z : Fin 3 → ℝ} (hZ : Z 0 ≠ 0) :
    pgInner (X + Y) Z = pgInner X Z + pgInner Y Z := by
  rw [pgInner_of_nonIsotropic_right (X + Y) hZ, pgInner_of_nonIsotropic_right X hZ,
    pgInner_of_nonIsotropic_right Y hZ]
  simp only [Pi.add_apply]
  ring

lemma pgInner_add_right_of_nonIsotropic_left {X Y Z : Fin 3 → ℝ} (hX : X 0 ≠ 0) :
    pgInner X (Y + Z) = pgInner X Y + pgInner X Z := by
  rw [pgInner_comm X (Y + Z), pgInner_add_left_of_nonIsotropic_right hX,
    pgInner_comm Y X, pgInner_comm Z X]

/-- Explicit counterexample showing `pgInner` is not globally additive in its first argument:
$g(e_1 + e_2, e_2) = 0 \neq 1 = g(e_1, e_2) + g(e_2, e_2)$. -/
theorem pgInner_e₁_add_e₂_e₂_ne :
    pgInner (e₁ + e₂) e₂ ≠ pgInner e₁ e₂ + pgInner e₂ e₂ := by
  have h1 : pgInner (e₁ + e₂) e₂ = 0 := by
    rw [pgInner_of_nonIsotropic_left (by simp) e₂]
    simp
  have h2 : pgInner e₁ e₂ = 0 := by
    rw [pgInner_of_nonIsotropic_left (by simp) e₂]
    simp
  have h3 : pgInner e₂ e₂ = 1 := by
    rw [pgInner_of_isotropic rfl rfl]
    norm_num
  rw [h1, h2, h3]
  norm_num

/-- The *pseudo-Galilean norm* $\lVert X \rVert_{\mathbb{G}_3^1}$:
$\sqrt{\lvert g(X, X) \rvert}$, equal to $\lvert X_0 \rvert$ for non-isotropic vectors and to
$\sqrt{\lvert X_1^2 - X_2^2 \rvert}$ for isotropic vectors. -/
@[expose]
noncomputable def pgNorm (X : Fin 3 → ℝ) : ℝ :=
  Real.sqrt |pgInner X X|

lemma pgNorm_def (X : Fin 3 → ℝ) : pgNorm X = Real.sqrt |pgInner X X| := rfl

lemma pgNorm_eq_ite (X : Fin 3 → ℝ) :
    pgNorm X = if X 0 = 0 then Real.sqrt |X 1 ^ 2 - X 2 ^ 2| else |X 0| := by
  rw [pgNorm_def, pgInner_self]
  by_cases hX : X 0 = 0
  · simp [hX]
  · simp [hX, Real.sqrt_sq_eq_abs]

lemma pgNorm_of_isotropic {X : Fin 3 → ℝ} (hX : X 0 = 0) :
    pgNorm X = Real.sqrt |X 1 ^ 2 - X 2 ^ 2| := by
  rw [pgNorm_eq_ite, ite_eq_left hX]

lemma pgNorm_of_nonIsotropic {X : Fin 3 → ℝ} (hX : X 0 ≠ 0) :
    pgNorm X = |X 0| := by
  rw [pgNorm_eq_ite, ite_eq_right hX]

@[simp, grind =]
lemma pgNorm_vec3_isotropic (y z : ℝ) :
    pgNorm (vec3 0 y z) = Real.sqrt |y ^ 2 - z ^ 2| :=
  pgNorm_of_isotropic rfl

lemma pgNorm_nonneg (X : Fin 3 → ℝ) : 0 ≤ pgNorm X := Real.sqrt_nonneg _

@[simp, grind =]
lemma pgNorm_zero : pgNorm 0 = 0 := by
  simp [pgNorm_def]

lemma pgNorm_sq (X : Fin 3 → ℝ) : pgNorm X ^ 2 = |pgInner X X| := by
  rw [pgNorm_def, Real.sq_sqrt (abs_nonneg _)]

/-- Vanishing criterion: $\lVert X \rVert_{\mathbb{G}_3^1} = 0$ if and only if $X$ is an
isotropic lightlike vector. -/
theorem pgNorm_eq_zero_iff (X : Fin 3 → ℝ) :
    pgNorm X = 0 ↔ IsLightlikeIsoVec X := by
  rw [pgNorm_eq_ite, isLightlikeIsoVec_iff]
  by_cases hX : X 0 = 0
  · simp [hX, Real.sqrt_eq_zero (abs_nonneg _)]
  · simp [hX]

/-- Absolute homogeneity of `PaperLib.PseudoGalileanSpace.pgNorm`:
$\lVert c X \rVert_{\mathbb{G}_3^1} = \lvert c \rvert \lVert X \rVert_{\mathbb{G}_3^1}$. -/
theorem pgNorm_smul (c : ℝ) (X : Fin 3 → ℝ) : pgNorm (c • X) = |c| * pgNorm X := by
  rw [pgNorm_def, pgInner_smul_same, abs_mul, abs_sq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, pgNorm_def]

/-- A vector $X \in \mathbb{G}_3^1$ is a *unit pseudo-Galilean vector* if
$\lVert X \rVert_{\mathbb{G}_3^1} = 1$. -/
@[expose]
def IsUnitPGVec (X : Fin 3 → ℝ) : Prop :=
  pgNorm X = 1

lemma isUnitPGVec_def (X : Fin 3 → ℝ) : IsUnitPGVec X = (pgNorm X = 1) := rfl

@[grind =]
lemma isUnitPGVec_iff (X : Fin 3 → ℝ) : IsUnitPGVec X ↔ pgNorm X = 1 := Iff.rfl

lemma isUnitPGVec_of_nonIsotropic_iff {X : Fin 3 → ℝ} (hX : X 0 ≠ 0) :
    IsUnitPGVec X ↔ X 0 = 1 ∨ X 0 = -1 := by
  rw [isUnitPGVec_iff, pgNorm_of_nonIsotropic hX, abs_eq zero_le_one]

lemma isUnitPGVec_of_isotropic_iff {X : Fin 3 → ℝ} (hX : X 0 = 0) :
    IsUnitPGVec X ↔ X 1 ^ 2 - X 2 ^ 2 = 1 ∨ X 1 ^ 2 - X 2 ^ 2 = -1 := by
  rw [isUnitPGVec_iff, pgNorm_of_isotropic hX, Real.sqrt_eq_one, abs_eq zero_le_one]

theorem isUnitPGVec_inv_pgNorm_smul {X : Fin 3 → ℝ} (hX : ¬ IsLightlikeIsoVec X) :
    IsUnitPGVec ((pgNorm X)⁻¹ • X) := by
  have hpos : 0 < pgNorm X := lt_of_le_of_ne (pgNorm_nonneg X)
    (fun h ↦ hX ((pgNorm_eq_zero_iff X).mp h.symm))
  rw [isUnitPGVec_iff, pgNorm_smul, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

lemma isUnitPGVec_e₁ : IsUnitPGVec e₁ :=
  (isUnitPGVec_of_nonIsotropic_iff (by simp)).mpr (Or.inl rfl)

lemma isUnitPGVec_e₂ : IsUnitPGVec e₂ :=
  (isUnitPGVec_of_isotropic_iff rfl).mpr (Or.inl (by norm_num))

lemma isUnitPGVec_e₃ : IsUnitPGVec e₃ :=
  (isUnitPGVec_of_isotropic_iff rfl).mpr (Or.inr (by norm_num))

end PseudoGalileanInnerAndNorm

section PseudoGalileanCrossProduct

/-- The *pseudo-Galilean cross product* $X \times_{\mathbb{G}_3^1} Y$ given by cofactor
expansion of $\det \begin{pmatrix} 0 & -e_2 & e_3 \\ X_0 & X_1 & X_2 \\ Y_0 & Y_1 & Y_2
\end{pmatrix}$ along the first row:
$(0, X_0 Y_2 - X_2 Y_0, X_0 Y_1 - X_1 Y_0)$. -/
@[expose]
def pgCross (X Y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vec3 0 (X 0 * Y 2 - X 2 * Y 0) (X 0 * Y 1 - X 1 * Y 0)

lemma pgCross_def (X Y : Fin 3 → ℝ) :
    pgCross X Y = vec3 0 (X 0 * Y 2 - X 2 * Y 0) (X 0 * Y 1 - X 1 * Y 0) := rfl

@[simp, grind =] lemma pgCross_zero (X Y : Fin 3 → ℝ) : pgCross X Y 0 = 0 := rfl

@[simp, grind =] lemma pgCross_one (X Y : Fin 3 → ℝ) :
    pgCross X Y 1 = X 0 * Y 2 - X 2 * Y 0 := rfl

@[simp, grind =] lemma pgCross_two (X Y : Fin 3 → ℝ) :
    pgCross X Y 2 = X 0 * Y 1 - X 1 * Y 0 := rfl

lemma isIsotropicVec_pgCross (X Y : Fin 3 → ℝ) : IsIsotropicVec (pgCross X Y) :=
  (isIsotropicVec_iff _).mpr rfl

theorem pgCross_anticomm (X Y : Fin 3 → ℝ) : pgCross X Y = -pgCross Y X := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp, grind =]
theorem pgCross_self (X : Fin 3 → ℝ) : pgCross X X = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Bundled $\mathbb{R}$-bilinear map realizing `PaperLib.PseudoGalileanSpace.pgCross`. -/
@[expose]
def pgCrossBilin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ pgCross
    (fun u₁ u₂ v ↦ by ext i; fin_cases i <;> simp [pgCross_def] <;> ring)
    (fun c u v ↦ by ext i; fin_cases i <;> simp [pgCross_def] <;> ring)
    (fun u v₁ v₂ ↦ by ext i; fin_cases i <;> simp [pgCross_def] <;> ring)
    (fun c u v ↦ by ext i; fin_cases i <;> simp [pgCross_def] <;> ring)

@[simp, grind =]
lemma pgCrossBilin_apply (X Y : Fin 3 → ℝ) : pgCrossBilin X Y = pgCross X Y := rfl

lemma pgCross_add_left (X₁ X₂ Y : Fin 3 → ℝ) :
    pgCross (X₁ + X₂) Y = pgCross X₁ Y + pgCross X₂ Y :=
  pgCrossBilin.map_add₂ X₁ X₂ Y

lemma pgCross_add_right (X Y₁ Y₂ : Fin 3 → ℝ) :
    pgCross X (Y₁ + Y₂) = pgCross X Y₁ + pgCross X Y₂ :=
  map_add (pgCrossBilin X) Y₁ Y₂

lemma pgCross_smul_left (c : ℝ) (X Y : Fin 3 → ℝ) :
    pgCross (c • X) Y = c • pgCross X Y :=
  pgCrossBilin.map_smul₂ c X Y

lemma pgCross_smul_right (c : ℝ) (X Y : Fin 3 → ℝ) :
    pgCross X (c • Y) = c • pgCross X Y :=
  map_smul (pgCrossBilin X) c Y

/-- Unconditional left orthogonality $g(X \times_{\mathbb{G}_3^1} Y, X) = 0$. -/
theorem pgInner_pgCross_left (X Y : Fin 3 → ℝ) : pgInner (pgCross X Y) X = 0 := by
  by_cases hX : X 0 = 0
  · rw [pgInner_of_isotropic (pgCross_zero X Y) hX, pgCross_one, pgCross_two, hX]
    ring
  · rw [pgInner_of_nonIsotropic_right (pgCross X Y) hX, pgCross_zero, zero_mul]

/-- Unconditional right orthogonality $g(X \times_{\mathbb{G}_3^1} Y, Y) = 0$. -/
theorem pgInner_pgCross_right (X Y : Fin 3 → ℝ) : pgInner (pgCross X Y) Y = 0 := by
  rw [pgCross_anticomm, ← neg_one_smul ℝ (pgCross Y X), pgInner_smul_left,
    pgInner_pgCross_left, mul_zero]

lemma pgCross_vec3_one_zero_left (y₁ z₁ y₂ z₂ : ℝ) :
    pgCross (vec3 1 y₁ z₁) (vec3 0 y₂ z₂) = vec3 0 z₂ y₂ := by
  ext i
  fin_cases i <;> simp

end PseudoGalileanCrossProduct

section PseudoGalileanMotions

/-- Six-parameter pseudo-Galilean rigid motion on $\mathbb{G}_3^1$:
$(x, y, z) \mapsto (a + x, b + c x + y \cosh\varphi + z \sinh\varphi,
d + e x + y \sinh\varphi + z \cosh\varphi)$. -/
@[expose]
noncomputable def pgMotion (a b c d e φ : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vec3 (a + X 0)
    (b + c * X 0 + X 1 * Real.cosh φ + X 2 * Real.sinh φ)
    (d + e * X 0 + X 1 * Real.sinh φ + X 2 * Real.cosh φ)

lemma pgMotion_def (a b c d e φ : ℝ) (X : Fin 3 → ℝ) :
    pgMotion a b c d e φ X =
      vec3 (a + X 0)
        (b + c * X 0 + X 1 * Real.cosh φ + X 2 * Real.sinh φ)
        (d + e * X 0 + X 1 * Real.sinh φ + X 2 * Real.cosh φ) := rfl

@[simp, grind =] lemma pgMotion_zero (a b c d e φ : ℝ) (X : Fin 3 → ℝ) :
    pgMotion a b c d e φ X 0 = a + X 0 := rfl

@[simp, grind =] lemma pgMotion_one (a b c d e φ : ℝ) (X : Fin 3 → ℝ) :
    pgMotion a b c d e φ X 1 = b + c * X 0 + X 1 * Real.cosh φ + X 2 * Real.sinh φ := rfl

@[simp, grind =] lemma pgMotion_two (a b c d e φ : ℝ) (X : Fin 3 → ℝ) :
    pgMotion a b c d e φ X 2 = d + e * X 0 + X 1 * Real.sinh φ + X 2 * Real.cosh φ := rfl

lemma pgMotion_sub_eq (a b c d e φ : ℝ) (X Y : Fin 3 → ℝ) :
    pgMotion a b c d e φ X - pgMotion a b c d e φ Y =
      vec3 (X 0 - Y 0)
        (c * (X 0 - Y 0) + (X 1 - Y 1) * Real.cosh φ + (X 2 - Y 2) * Real.sinh φ)
        (e * (X 0 - Y 0) + (X 1 - Y 1) * Real.sinh φ + (X 2 - Y 2) * Real.cosh φ) := by
  ext i
  fin_cases i <;> simp [pgMotion_def] <;> ring

/-- Every pseudo-Galilean rigid motion preserves the pseudo-Galilean scalar product of
displacements. -/
theorem pgInner_pgMotion_sub (a b c d e φ : ℝ) (X Y Z W : Fin 3 → ℝ) :
    pgInner (pgMotion a b c d e φ X - pgMotion a b c d e φ Y)
      (pgMotion a b c d e φ Z - pgMotion a b c d e φ W) =
      pgInner (X - Y) (Z - W) := by
  rw [pgMotion_sub_eq, pgMotion_sub_eq]
  have h01 : (vec3 (X 0 - Y 0)
      (c * (X 0 - Y 0) + (X 1 - Y 1) * Real.cosh φ + (X 2 - Y 2) * Real.sinh φ)
      (e * (X 0 - Y 0) + (X 1 - Y 1) * Real.sinh φ + (X 2 - Y 2) * Real.cosh φ)) 0 =
      (X - Y) 0 := rfl
  have h02 : (vec3 (Z 0 - W 0)
      (c * (Z 0 - W 0) + (Z 1 - W 1) * Real.cosh φ + (Z 2 - W 2) * Real.sinh φ)
      (e * (Z 0 - W 0) + (Z 1 - W 1) * Real.sinh φ + (Z 2 - W 2) * Real.cosh φ)) 0 =
      (Z - W) 0 := rfl
  by_cases h : (X - Y) 0 = 0 ∧ (Z - W) 0 = 0
  · rw [pgInner_of_isotropic (h01.trans h.1) (h02.trans h.2), pgInner_of_isotropic h.1 h.2]
    have hxy : X 0 - Y 0 = 0 := h.1
    have hzw : Z 0 - W 0 = 0 := h.2
    have hch : Real.cosh φ ^ 2 - Real.sinh φ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq φ
    simp only [vec3_one, vec3_two, Pi.sub_apply, hxy, hzw, mul_zero, zero_add]
    calc
      ((X 1 - Y 1) * Real.cosh φ + (X 2 - Y 2) * Real.sinh φ) *
          ((Z 1 - W 1) * Real.cosh φ + (Z 2 - W 2) * Real.sinh φ) -
        ((X 1 - Y 1) * Real.sinh φ + (X 2 - Y 2) * Real.cosh φ) *
          ((Z 1 - W 1) * Real.sinh φ + (Z 2 - W 2) * Real.cosh φ)
          = ((X 1 - Y 1) * (Z 1 - W 1) - (X 2 - Y 2) * (Z 2 - W 2)) *
              (Real.cosh φ ^ 2 - Real.sinh φ ^ 2) := by ring
      _ = (X 1 - Y 1) * (Z 1 - W 1) - (X 2 - Y 2) * (Z 2 - W 2) := by rw [hch, mul_one]
  · have h₁ : (X - Y) 0 ≠ 0 ∨ (Z - W) 0 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h hc
    have h₂ : (vec3 (X 0 - Y 0)
        (c * (X 0 - Y 0) + (X 1 - Y 1) * Real.cosh φ + (X 2 - Y 2) * Real.sinh φ)
        (e * (X 0 - Y 0) + (X 1 - Y 1) * Real.sinh φ + (X 2 - Y 2) * Real.cosh φ)) 0 ≠ 0 ∨
      (vec3 (Z 0 - W 0)
        (c * (Z 0 - W 0) + (Z 1 - W 1) * Real.cosh φ + (Z 2 - W 2) * Real.sinh φ)
        (e * (Z 0 - W 0) + (Z 1 - W 1) * Real.sinh φ + (Z 2 - W 2) * Real.cosh φ)) 0 ≠ 0 :=
      by rwa [h01, h02]
    rw [pgInner_of_or_ne_zero h₂, pgInner_of_or_ne_zero h₁, h01, h02]

/-- Every pseudo-Galilean rigid motion preserves the pseudo-Galilean norm of displacements. -/
theorem pgNorm_pgMotion_sub (a b c d e φ : ℝ) (X Y : Fin 3 → ℝ) :
    pgNorm (pgMotion a b c d e φ X - pgMotion a b c d e φ Y) = pgNorm (X - Y) := by
  rw [pgNorm_def, pgInner_pgMotion_sub, pgNorm_def]

end PseudoGalileanMotions

end PaperLib.PseudoGalileanSpace
