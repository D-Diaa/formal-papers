module

public import Mathlib.Geometry.Convex.Cone.Basic

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Interval

/-!
# Convex-Cone Bigness, Rational Picard Group, and Divisor Slopes of $\overline{\mathcal{M}}_g$

Under standard Lean axioms, algebraic and convex-geometric foundations for cone bigness, the
rational Picard space
$\mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$, Harris--Morrison divisor slopes, Petri
pencil-degree ranges, and Mumford weighted Chern classes:

1. **Convex-Cone Bigness** (`ConvexCone.IsBigOn`, `ConvexCone.sum_nonneg_smul_mem`,
   `ConvexCone.add_sum_nonneg_smul_mem`): canonical rational cone bigness `D = H + F` with
   `H ∈ amp`, `F ∈ eff`, closed under positive scaling and effective perturbation.
2. **Canonical Rational Picard Space `AlgebraicGeometry.CurveModuliPicQ`**: encodes
   $a\lambda - \sum_{i=0}^{\lfloor g/2 \rfloor} b_i \delta_i \in
   \mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$ via `lambdaCoeff` and `boundaryNegCoeff`,
   with `AddCommGroup`, `Module ℚ`, `Nontrivial`, basis classes `hodgeClass` ($\lambda$),
   `boundaryClass` ($\delta_i$), `totalBoundaryClass` ($\delta$), Mumford classes `mumfordKappaOne`
   ($12\lambda - \delta$) and `mumfordQuadDiffClass` ($13\lambda - \delta$), `partialRestrict`,
   `CurveModuliPicQ.HasPositiveBoundary`, `CurveModuliPicQ.minBoundaryCoeff`, and
   `CurveModuliPicQ.curveDivisorSlope`.
3. **Petri Pencil-Degree Range and Mumford Weighted Chern Classes**: `petriMinPencilDeg`,
   `petriPencilDegRange`, and `mumfordWeightedChernClass` ($u(13\lambda - \delta) - v\lambda$)
   with exact slope $13 - v / u$.

## Main declarations

* `ConvexCone.IsBigOn`, `ConvexCone.sum_nonneg_smul_mem`, `ConvexCone.add_sum_nonneg_smul_mem`
* `AlgebraicGeometry.CurveModuliPicQ`, `AlgebraicGeometry.hodgeClass`,
  `AlgebraicGeometry.boundaryClass`, `AlgebraicGeometry.totalBoundaryClass`,
  `AlgebraicGeometry.partialRestrict`, `AlgebraicGeometry.mumfordKappaOne`,
  `AlgebraicGeometry.partialRestrict_mumfordKappaOne`,
  `AlgebraicGeometry.mumfordQuadDiffClass`,
  `AlgebraicGeometry.hasPositiveBoundary_mumfordQuadDiffClass`,
  `AlgebraicGeometry.curveDivisorSlope_mumfordQuadDiffClass`,
  `AlgebraicGeometry.partialRestrict_mumfordQuadDiffClass`,
  `AlgebraicGeometry.CurveModuliPicQ.HasPositiveBoundary`,
  `AlgebraicGeometry.CurveModuliPicQ.minBoundaryCoeff`,
  `AlgebraicGeometry.CurveModuliPicQ.curveDivisorSlope`,
  `AlgebraicGeometry.CurveModuliPicQ.curveDivisorSlope_eq_div_zero_of_le`,
  `AlgebraicGeometry.CurveModuliPicQ.curveDivisorSlope_smul`,
  `AlgebraicGeometry.CurveModuliPicQ.curveDivisorSlope_le_iff`
* `AlgebraicGeometry.petriMinPencilDeg`, `AlgebraicGeometry.petriPencilDegRange`,
  `AlgebraicGeometry.mem_petriPencilDegRange_iff`,
  `AlgebraicGeometry.petriPencilDegRange_nonempty_iff`,
  `AlgebraicGeometry.mumfordWeightedChernClass`,
  `AlgebraicGeometry.curveDivisorSlope_mumfordWeightedChernClass`
-/

@[expose] public section

/-! ### 1. Convex-cone bigness and non-negative finite combinations -/

namespace ConvexCone

section Bigness

variable {E : Type*} [AddCommMonoid E] [Module ℚ E]

/-- An element `D` of a `ℚ`-module is **big** relative to cones `amp` and `eff` if `D = H + F`
for some `H ∈ amp` and `F ∈ eff`. -/
def IsBigOn (amp eff : ConvexCone ℚ E) (D : E) : Prop :=
  ∃ H ∈ amp, ∃ F ∈ eff, D = H + F

/-- Definitional unfolding of `ConvexCone.IsBigOn`. -/
lemma isBigOn_def (amp eff : ConvexCone ℚ E) (D : E) :
    amp.IsBigOn eff D = (∃ H ∈ amp, ∃ F ∈ eff, D = H + F) := rfl

/-- Characterization of `ConvexCone.IsBigOn` as a sum of an ample and an effective class. -/
@[simp, grind =] lemma isBigOn_iff {amp eff : ConvexCone ℚ E} {D : E} :
    amp.IsBigOn eff D ↔ ∃ H ∈ amp, ∃ F ∈ eff, D = H + F := Iff.rfl

/-- Positive rational scaling preserves `ConvexCone.IsBigOn`. -/
theorem IsBigOn.smul {amp eff : ConvexCone ℚ E} {D : E} {c : ℚ}
    (hc : 0 < c) (hD : amp.IsBigOn eff D) : amp.IsBigOn eff (c • D) := by
  rcases hD with ⟨H, hH, F, hF, rfl⟩
  exact ⟨c • H, amp.smul_mem hc hH, c • F, eff.smul_mem hc hF, smul_add c H F⟩

/-- Adding an effective element on the right preserves `ConvexCone.IsBigOn`. -/
theorem IsBigOn.add_right {amp eff : ConvexCone ℚ E} {D F : E}
    (hD : amp.IsBigOn eff D) (hF : F ∈ eff) : amp.IsBigOn eff (D + F) := by
  rcases hD with ⟨H, hH, G, hG, rfl⟩
  exact ⟨H, hH, G + F, eff.add_mem hG hF, add_assoc H G F⟩

/-- Adding an effective element on the left preserves `ConvexCone.IsBigOn`. -/
theorem IsBigOn.add_left {amp eff : ConvexCone ℚ E} {D F : E}
    (hF : F ∈ eff) (hD : amp.IsBigOn eff D) : amp.IsBigOn eff (F + D) := by
  rw [add_comm]; exact hD.add_right hF

/-- The sum of two big elements is big. -/
theorem IsBigOn.add {amp eff : ConvexCone ℚ E} {D₁ D₂ : E}
    (h₁ : amp.IsBigOn eff D₁) (h₂ : amp.IsBigOn eff D₂) : amp.IsBigOn eff (D₁ + D₂) := by
  rcases h₁ with ⟨H₁, hH₁, F₁, hF₁, rfl⟩; rcases h₂ with ⟨H₂, hH₂, F₂, hF₂, rfl⟩
  exact ⟨H₁ + H₂, amp.add_mem hH₁ hH₂, F₁ + F₂, eff.add_mem hF₁ hF₂, add_add_add_comm H₁ F₁ H₂ F₂⟩

/-- Every ample class is big whenever `0 ∈ eff`. -/
theorem IsBigOn.of_mem_amp {amp eff : ConvexCone ℚ E} {H : E}
    (h0 : (0 : E) ∈ eff) (hH : H ∈ amp) : amp.IsBigOn eff H :=
  ⟨H, hH, 0, h0, (add_zero H).symm⟩

/-- Monotonicity of `ConvexCone.IsBigOn` in both cones. -/
theorem IsBigOn.mono {amp₁ amp₂ eff₁ eff₂ : ConvexCone ℚ E} {D : E}
    (hamp : amp₁ ≤ amp₂) (heff : eff₁ ≤ eff₂) (hD : amp₁.IsBigOn eff₁ D) :
    amp₂.IsBigOn eff₂ D := by
  rcases hD with ⟨H, hH, F, hF, rfl⟩
  exact ⟨H, hamp hH, F, heff hF, rfl⟩

/-- Any non-negative rational combination of elements of a pointed `ConvexCone ℚ E` stays in it. -/
theorem sum_nonneg_smul_mem {ι : Type*} {eff : ConvexCone ℚ E} (h0 : (0 : E) ∈ eff)
    (s : Finset ι) {w : ι → ℚ} {D : ι → E} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hD : ∀ i ∈ s, D i ∈ eff) : (∑ i ∈ s, w i • D i) ∈ eff := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hrest := ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hD i (Finset.mem_insert_of_mem hi))
    rcases eq_or_lt_of_le (hw a (Finset.mem_insert_self a s)) with hzero | hpos
    · rw [← hzero, zero_smul, zero_add]; exact hrest
    · exact eff.add_mem (eff.smul_mem hpos (hD a (Finset.mem_insert_self a s))) hrest

/-- Adding a non-negative rational combination of elements of `eff` to `x ∈ eff` stays in `eff`,
without requiring `0 ∈ eff`. -/
theorem add_sum_nonneg_smul_mem {ι : Type*} {eff : ConvexCone ℚ E} {x : E} (hx : x ∈ eff)
    (s : Finset ι) {w : ι → ℚ} {D : ι → E} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hD : ∀ i ∈ s, D i ∈ eff) : x + ∑ i ∈ s, w i • D i ∈ eff := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← add_assoc, add_right_comm]
    have hrest := ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hD i (Finset.mem_insert_of_mem hi))
    rcases eq_or_lt_of_le (hw a (Finset.mem_insert_self a s)) with hzero | hpos
    · rw [← hzero, zero_smul, add_zero]; exact hrest
    · exact eff.add_mem hrest (eff.smul_mem hpos (hD a (Finset.mem_insert_self a s)))

end Bigness

end ConvexCone

/-! ### 2. Canonical rational Picard space `CurveModuliPicQ` and divisor slope -/

namespace AlgebraicGeometry

/-- The canonical rational Picard space $\mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$ of
genus-$g$ stable curves, encoding $a\lambda - \sum_{i=0}^{\lfloor g/2 \rfloor} b_i \delta_i$ via
`lambdaCoeff = a` and `boundaryNegCoeff i = b_i`. -/
@[ext]
structure CurveModuliPicQ (g : ℕ) where
  /-- Coefficient $a$ of the Hodge class $\lambda$ in $a\lambda - \sum_i b_i \delta_i$. -/
  lambdaCoeff : ℚ
  /-- Negated boundary coefficients $b_i$ in $a\lambda - \sum_{i=0}^{\lfloor g/2 \rfloor} b_i
  \delta_i$. -/
  boundaryNegCoeff : Fin (g / 2 + 1) → ℚ

namespace CurveModuliPicQ

variable {g : ℕ}

/-- Zero divisor class $0 \in \mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$. -/
instance instZero : Zero (CurveModuliPicQ g) := ⟨⟨0, 0⟩⟩

/-- Addition of divisor classes in $\mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$. -/
instance instAdd : Add (CurveModuliPicQ g) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.lambdaCoeff + D₂.lambdaCoeff, D₁.boundaryNegCoeff + D₂.boundaryNegCoeff⟩⟩

/-- Negation of a divisor class in $\mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$. -/
instance instNeg : Neg (CurveModuliPicQ g) := ⟨fun D ↦ ⟨-D.lambdaCoeff, -D.boundaryNegCoeff⟩⟩

/-- Subtraction of divisor classes in $\mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$. -/
instance instSub : Sub (CurveModuliPicQ g) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.lambdaCoeff - D₂.lambdaCoeff, D₁.boundaryNegCoeff - D₂.boundaryNegCoeff⟩⟩

/-- Rational scalar multiplication on $\mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$. -/
instance instSMulRat : SMul ℚ (CurveModuliPicQ g) :=
  ⟨fun c D ↦ ⟨c * D.lambdaCoeff, fun i ↦ c * D.boundaryNegCoeff i⟩⟩

/-- The Hodge coefficient of the zero divisor class is $0$. -/
@[simp, grind =] lemma zero_lambdaCoeff : (0 : CurveModuliPicQ g).lambdaCoeff = 0 := rfl

/-- Every negated boundary coefficient of the zero divisor class is $0$. -/
@[simp, grind =] lemma zero_boundaryNegCoeff (i : Fin (g / 2 + 1)) :
    (0 : CurveModuliPicQ g).boundaryNegCoeff i = 0 := rfl

/-- The Hodge coefficient is additive on `CurveModuliPicQ g`. -/
@[simp, grind =] lemma add_lambdaCoeff (D₁ D₂ : CurveModuliPicQ g) :
    (D₁ + D₂).lambdaCoeff = D₁.lambdaCoeff + D₂.lambdaCoeff := rfl

/-- Each negated boundary coefficient is additive on `CurveModuliPicQ g`. -/
@[simp, grind =] lemma add_boundaryNegCoeff (D₁ D₂ : CurveModuliPicQ g) (i : Fin (g / 2 + 1)) :
    (D₁ + D₂).boundaryNegCoeff i = D₁.boundaryNegCoeff i + D₂.boundaryNegCoeff i := rfl

/-- Negation negates the Hodge coefficient of a divisor class. -/
@[simp, grind =] lemma neg_lambdaCoeff (D : CurveModuliPicQ g) :
    (-D).lambdaCoeff = -D.lambdaCoeff := rfl

/-- Negation negates each negated boundary coefficient of a divisor class. -/
@[simp, grind =] lemma neg_boundaryNegCoeff (D : CurveModuliPicQ g) (i : Fin (g / 2 + 1)) :
    (-D).boundaryNegCoeff i = -D.boundaryNegCoeff i := rfl

/-- Subtraction subtracts the Hodge coefficients of divisor classes. -/
@[simp, grind =] lemma sub_lambdaCoeff (D₁ D₂ : CurveModuliPicQ g) :
    (D₁ - D₂).lambdaCoeff = D₁.lambdaCoeff - D₂.lambdaCoeff := rfl

/-- Subtraction subtracts each negated boundary coefficient of divisor classes. -/
@[simp, grind =] lemma sub_boundaryNegCoeff (D₁ D₂ : CurveModuliPicQ g) (i : Fin (g / 2 + 1)) :
    (D₁ - D₂).boundaryNegCoeff i = D₁.boundaryNegCoeff i - D₂.boundaryNegCoeff i := rfl

/-- Rational scaling multiplies the Hodge coefficient by the scalar. -/
@[simp, grind =] lemma smul_lambdaCoeff (c : ℚ) (D : CurveModuliPicQ g) :
    (c • D).lambdaCoeff = c * D.lambdaCoeff := rfl

/-- Rational scaling multiplies each negated boundary coefficient by the scalar. -/
@[simp, grind =] lemma smul_boundaryNegCoeff (c : ℚ) (D : CurveModuliPicQ g)
    (i : Fin (g / 2 + 1)) :
    (c • D).boundaryNegCoeff i = c * D.boundaryNegCoeff i := rfl

/-- Additive commutative group structure on `CurveModuliPicQ g`. -/
instance instAddCommGroup : AddCommGroup (CurveModuliPicQ g) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `ℚ`-vector space structure on `CurveModuliPicQ g`. -/
instance instModuleRat : Module ℚ (CurveModuliPicQ g) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- `CurveModuliPicQ g` is nontrivial for every genus `g : ℕ`, witnessed by $\lambda \neq 0$. -/
instance instNontrivial : Nontrivial (CurveModuliPicQ g) :=
  ⟨⟨⟨1, 0⟩, 0, fun h ↦ one_ne_zero (congrArg lambdaCoeff h)⟩⟩

/-- Finite sums commute with taking the Hodge coefficient. -/
@[simp, grind =] lemma sum_lambdaCoeff {ι : Type*} (s : Finset ι) (f : ι → CurveModuliPicQ g) :
    (∑ x ∈ s, f x).lambdaCoeff = ∑ x ∈ s, (f x).lambdaCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Finite sums commute with taking each negated boundary coefficient. -/
@[simp, grind =] lemma sum_boundaryNegCoeff {ι : Type*} (s : Finset ι)
    (f : ι → CurveModuliPicQ g) (i : Fin (g / 2 + 1)) :
    (∑ x ∈ s, f x).boundaryNegCoeff i = ∑ x ∈ s, (f x).boundaryNegCoeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- A divisor class $a\lambda - \sum_i b_i \delta_i$ has **positive boundary** if $b_i > 0$ for
every $0 \le i \le \lfloor g/2 \rfloor$. -/
def HasPositiveBoundary (D : CurveModuliPicQ g) : Prop :=
  ∀ i : Fin (g / 2 + 1), 0 < D.boundaryNegCoeff i

/-- Definitional unfolding of `CurveModuliPicQ.HasPositiveBoundary`. -/
lemma hasPositiveBoundary_def (D : CurveModuliPicQ g) :
    D.HasPositiveBoundary = (∀ i : Fin (g / 2 + 1), 0 < D.boundaryNegCoeff i) := rfl

/-- Characterization of `CurveModuliPicQ.HasPositiveBoundary` via positivity of every
negated boundary coefficient. -/
@[simp, grind =] lemma hasPositiveBoundary_iff {D : CurveModuliPicQ g} :
    D.HasPositiveBoundary ↔ ∀ i : Fin (g / 2 + 1), 0 < D.boundaryNegCoeff i := Iff.rfl

/-- If $b_0(D) > 0$ and $b_0(D) \le b_i(D)$ for all $i$, then $D$ has positive boundary. -/
theorem hasPositiveBoundary_of_zero_pos_of_le {D : CurveModuliPicQ g}
    (h0 : 0 < D.boundaryNegCoeff 0) (hle : ∀ i, D.boundaryNegCoeff 0 ≤ D.boundaryNegCoeff i) :
    D.HasPositiveBoundary := fun i ↦ lt_of_lt_of_le h0 (hle i)

/-- Positive rational scaling preserves `HasPositiveBoundary`. -/
theorem HasPositiveBoundary.smul {D : CurveModuliPicQ g} {c : ℚ}
    (hc : 0 < c) (hD : D.HasPositiveBoundary) : (c • D).HasPositiveBoundary :=
  fun i ↦ by simpa using mul_pos hc (hD i)

/-- Addition preserves `HasPositiveBoundary`. -/
theorem HasPositiveBoundary.add {D₁ D₂ : CurveModuliPicQ g}
    (h₁ : D₁.HasPositiveBoundary) (h₂ : D₂.HasPositiveBoundary) :
    (D₁ + D₂).HasPositiveBoundary := fun i ↦ by simpa using add_pos (h₁ i) (h₂ i)

/-- Non-tautology witness: `0 : CurveModuliPicQ g` does not satisfy `HasPositiveBoundary`. -/
theorem not_hasPositiveBoundary_zero : ¬ (0 : CurveModuliPicQ g).HasPositiveBoundary := by
  intro h; have h0 := h 0; simp at h0

/-- Minimal negated boundary coefficient $\min_{0 \le i \le \lfloor g/2 \rfloor} b_i(D)$. -/
def minBoundaryCoeff (D : CurveModuliPicQ g) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty D.boundaryNegCoeff

/-- Definitional unfolding of `CurveModuliPicQ.minBoundaryCoeff`. -/
lemma minBoundaryCoeff_def (D : CurveModuliPicQ g) :
    D.minBoundaryCoeff = Finset.univ.inf' Finset.univ_nonempty D.boundaryNegCoeff := rfl

/-- `D.minBoundaryCoeff` is at most every `D.boundaryNegCoeff i`. -/
theorem minBoundaryCoeff_le (D : CurveModuliPicQ g) (i : Fin (g / 2 + 1)) :
    D.minBoundaryCoeff ≤ D.boundaryNegCoeff i :=
  Finset.inf'_le D.boundaryNegCoeff (Finset.mem_univ i)

/-- Lower-bound characterization of `minBoundaryCoeff`. -/
theorem le_minBoundaryCoeff_iff {D : CurveModuliPicQ g} {q : ℚ} :
    q ≤ D.minBoundaryCoeff ↔ ∀ i : Fin (g / 2 + 1), q ≤ D.boundaryNegCoeff i := by
  rw [minBoundaryCoeff_def, Finset.le_inf'_iff]; simp

/-- Strict lower-bound characterization of `minBoundaryCoeff`. -/
theorem lt_minBoundaryCoeff_iff {D : CurveModuliPicQ g} {q : ℚ} :
    q < D.minBoundaryCoeff ↔ ∀ i : Fin (g / 2 + 1), q < D.boundaryNegCoeff i := by
  rw [minBoundaryCoeff_def, Finset.lt_inf'_iff]; simp

/-- Positivity of `minBoundaryCoeff` is equivalent to `HasPositiveBoundary`. -/
@[simp, grind =] lemma minBoundaryCoeff_pos_iff {D : CurveModuliPicQ g} :
    0 < D.minBoundaryCoeff ↔ D.HasPositiveBoundary := lt_minBoundaryCoeff_iff

/-- Positivity of `D.minBoundaryCoeff` from `D.HasPositiveBoundary`. -/
theorem HasPositiveBoundary.minBoundaryCoeff_pos {D : CurveModuliPicQ g}
    (hD : D.HasPositiveBoundary) : 0 < D.minBoundaryCoeff := minBoundaryCoeff_pos_iff.mpr hD

/-- When `D.boundaryNegCoeff` is minimized at `0`, `D.minBoundaryCoeff = D.boundaryNegCoeff 0`. -/
theorem minBoundaryCoeff_eq_zero_of_le {D : CurveModuliPicQ g}
    (hle : ∀ i : Fin (g / 2 + 1), D.boundaryNegCoeff 0 ≤ D.boundaryNegCoeff i) :
    D.minBoundaryCoeff = D.boundaryNegCoeff 0 :=
  le_antisymm (minBoundaryCoeff_le D 0) (le_minBoundaryCoeff_iff.mpr hle)

/-- When all negated boundary coefficients equal `q`, `D.minBoundaryCoeff = q`. -/
theorem minBoundaryCoeff_eq_const {D : CurveModuliPicQ g} {q : ℚ}
    (h : ∀ i : Fin (g / 2 + 1), D.boundaryNegCoeff i = q) : D.minBoundaryCoeff = q := by
  rw [minBoundaryCoeff_eq_zero_of_le (fun i ↦ by rw [h 0, h i]), h 0]

/-- Positive rational homogeneity of `minBoundaryCoeff`. -/
theorem minBoundaryCoeff_smul {D : CurveModuliPicQ g} {c : ℚ} (hc : 0 < c) :
    (c • D).minBoundaryCoeff = c * D.minBoundaryCoeff := by
  refine le_antisymm ?_ (le_minBoundaryCoeff_iff.mpr fun i ↦
    mul_le_mul_of_nonneg_left (minBoundaryCoeff_le D i) hc.le)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty D.boundaryNegCoeff
  calc (c • D).minBoundaryCoeff ≤ (c • D).boundaryNegCoeff i := minBoundaryCoeff_le (c • D) i
    _ = c * D.boundaryNegCoeff i := rfl
    _ = c * D.minBoundaryCoeff := by rw [minBoundaryCoeff_def, hi]

/-- The **Harris--Morrison divisor slope**
$s(D) = a / \min_{0 \le i \le \lfloor g/2 \rfloor} b_i \in \mathbb{Q}$ (meaningful under
`D.HasPositiveBoundary`). -/
def curveDivisorSlope (D : CurveModuliPicQ g) : ℚ := D.lambdaCoeff / D.minBoundaryCoeff

/-- Definitional unfolding of `CurveModuliPicQ.curveDivisorSlope`. -/
lemma curveDivisorSlope_def (D : CurveModuliPicQ g) :
    D.curveDivisorSlope = D.lambdaCoeff / D.minBoundaryCoeff := rfl

/-- When the minimal boundary coefficient is attained at $\delta_0$, `D.curveDivisorSlope =
D.lambdaCoeff / D.boundaryNegCoeff 0`. -/
theorem curveDivisorSlope_eq_div_zero_of_le {D : CurveModuliPicQ g}
    (hle : ∀ i : Fin (g / 2 + 1), D.boundaryNegCoeff 0 ≤ D.boundaryNegCoeff i) :
    D.curveDivisorSlope = D.lambdaCoeff / D.boundaryNegCoeff 0 := by
  rw [curveDivisorSlope_def, minBoundaryCoeff_eq_zero_of_le hle]

/-- Positive rational scale invariance of `curveDivisorSlope`. -/
theorem curveDivisorSlope_smul {D : CurveModuliPicQ g} {c : ℚ} (hc : 0 < c) :
    (c • D).curveDivisorSlope = D.curveDivisorSlope := by
  rw [curveDivisorSlope_def, curveDivisorSlope_def, smul_lambdaCoeff, minBoundaryCoeff_smul hc,
    mul_div_mul_left _ _ hc.ne']

/-- Guarded upper-bound equivalence for `curveDivisorSlope` under `HasPositiveBoundary`. -/
theorem curveDivisorSlope_le_iff {D : CurveModuliPicQ g} (hD : D.HasPositiveBoundary) {s : ℚ} :
    D.curveDivisorSlope ≤ s ↔ D.lambdaCoeff ≤ s * D.minBoundaryCoeff :=
  div_le_iff₀ hD.minBoundaryCoeff_pos

/-- Guarded strict upper-bound equivalence for `curveDivisorSlope` under `HasPositiveBoundary`. -/
theorem curveDivisorSlope_lt_iff {D : CurveModuliPicQ g} (hD : D.HasPositiveBoundary) {s : ℚ} :
    D.curveDivisorSlope < s ↔ D.lambdaCoeff < s * D.minBoundaryCoeff :=
  div_lt_iff₀ hD.minBoundaryCoeff_pos

/-- Guarded lower-bound equivalence for `curveDivisorSlope` under `HasPositiveBoundary`. -/
theorem le_curveDivisorSlope_iff {D : CurveModuliPicQ g} (hD : D.HasPositiveBoundary) {s : ℚ} :
    s ≤ D.curveDivisorSlope ↔ s * D.minBoundaryCoeff ≤ D.lambdaCoeff :=
  le_div_iff₀ hD.minBoundaryCoeff_pos

end CurveModuliPicQ

section BasisAndMumfordClasses

/-- The Hodge class $\lambda \in \mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$. -/
def hodgeClass (g : ℕ) : CurveModuliPicQ g := ⟨1, 0⟩

/-- Definitional unfolding of `hodgeClass`. -/
lemma hodgeClass_def (g : ℕ) : hodgeClass g = ⟨1, 0⟩ := rfl

/-- The Hodge coefficient of $\lambda$ is $1$. -/
@[simp, grind =] lemma hodgeClass_lambdaCoeff (g : ℕ) : (hodgeClass g).lambdaCoeff = 1 := rfl

/-- Every negated boundary coefficient of $\lambda$ is $0$. -/
@[simp, grind =] lemma hodgeClass_boundaryNegCoeff (g : ℕ) (i : Fin (g / 2 + 1)) :
    (hodgeClass g).boundaryNegCoeff i = 0 := rfl

/-- The $i$-th boundary divisor class $\delta_i \in
\mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$, with `boundaryNegCoeff j = -1` at `j = i`
so that $a\lambda - \sum_i b_i \delta_i$ has `lambdaCoeff = a` and `boundaryNegCoeff i = b_i`. -/
def boundaryClass (g : ℕ) (i : Fin (g / 2 + 1)) : CurveModuliPicQ g :=
  ⟨0, fun j ↦ if j = i then -1 else 0⟩

/-- Definitional unfolding of `boundaryClass`. -/
lemma boundaryClass_def (g : ℕ) (i : Fin (g / 2 + 1)) :
    boundaryClass g i = ⟨0, fun j ↦ if j = i then -1 else 0⟩ := rfl

/-- The Hodge coefficient of $\delta_i$ is $0$. -/
@[simp, grind =] lemma boundaryClass_lambdaCoeff (g : ℕ) (i : Fin (g / 2 + 1)) :
    (boundaryClass g i).lambdaCoeff = 0 := rfl

/-- The $j$-th negated boundary coefficient of $\delta_i$ is $-1$ if $j = i$ and $0$ otherwise. -/
@[simp, grind =] lemma boundaryClass_boundaryNegCoeff (g : ℕ) (i j : Fin (g / 2 + 1)) :
    (boundaryClass g i).boundaryNegCoeff j = if j = i then -1 else 0 := rfl

/-- Canonical basis expansion $D = a\lambda - \sum_i b_i \delta_i$ for every
$D \in \mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$. -/
theorem eq_hodgeClass_sub_sum_boundaryClass {g : ℕ} (D : CurveModuliPicQ g) :
    D = D.lambdaCoeff • hodgeClass g -
      ∑ i : Fin (g / 2 + 1), D.boundaryNegCoeff i • boundaryClass g i := by
  ext j <;> simp

/-- The total boundary divisor class $\delta = \sum_{i=0}^{\lfloor g/2 \rfloor} \delta_i$. -/
def totalBoundaryClass (g : ℕ) : CurveModuliPicQ g :=
  ∑ i : Fin (g / 2 + 1), boundaryClass g i

/-- Definitional unfolding of `totalBoundaryClass`. -/
lemma totalBoundaryClass_def (g : ℕ) :
    totalBoundaryClass g = ∑ i : Fin (g / 2 + 1), boundaryClass g i := rfl

/-- The Hodge coefficient of the total boundary class $\delta$ is $0$. -/
@[simp, grind =] lemma totalBoundaryClass_lambdaCoeff (g : ℕ) :
    (totalBoundaryClass g).lambdaCoeff = 0 := by simp [totalBoundaryClass_def]

/-- Every negated boundary coefficient of the total boundary class $\delta$ is $-1$. -/
@[simp, grind =] lemma totalBoundaryClass_boundaryNegCoeff (g : ℕ) (i : Fin (g / 2 + 1)) :
    (totalBoundaryClass g).boundaryNegCoeff i = -1 := by simp [totalBoundaryClass_def]

/-- Restriction homomorphism $r_g \colon \mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}} \to
\mathbb{Q} \times \mathbb{Q}$ to $\widetilde{\mathcal{M}}_g = \mathcal{M}_g \cup \Delta_0$,
sending $a\lambda - \sum_i b_i \delta_i \mapsto (a, b_0)$. -/
def partialRestrict (g : ℕ) : CurveModuliPicQ g →ₗ[ℚ] (ℚ × ℚ) where
  toFun D := (D.lambdaCoeff, D.boundaryNegCoeff 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional evaluation of `partialRestrict`. -/
lemma partialRestrict_def (g : ℕ) (D : CurveModuliPicQ g) :
    partialRestrict g D = (D.lambdaCoeff, D.boundaryNegCoeff 0) := rfl

/-- The first coordinate of `partialRestrict g D` is `D.lambdaCoeff`. -/
@[simp, grind =] lemma partialRestrict_fst (g : ℕ) (D : CurveModuliPicQ g) :
    (partialRestrict g D).1 = D.lambdaCoeff := rfl

/-- The second coordinate of `partialRestrict g D` is `D.boundaryNegCoeff 0`. -/
@[simp, grind =] lemma partialRestrict_snd (g : ℕ) (D : CurveModuliPicQ g) :
    (partialRestrict g D).2 = D.boundaryNegCoeff 0 := rfl

/-- Restriction of the Hodge class $\lambda$ to $\widetilde{\mathcal{M}}_g$ is $(1, 0)$. -/
@[simp, grind =] lemma partialRestrict_hodgeClass (g : ℕ) :
    partialRestrict g (hodgeClass g) = (1, 0) := rfl

/-- Restriction of the irreducible boundary class $\delta_0$ to $\widetilde{\mathcal{M}}_g$ is
$(0, -1)$. -/
@[simp, grind =] lemma partialRestrict_boundaryClass_zero (g : ℕ) :
    partialRestrict g (boundaryClass g 0) = (0, -1) := by ext <;> simp

/-- Every reducible boundary class $\delta_i$ ($i \neq 0$) restricts to $(0, 0)$ on
$\widetilde{\mathcal{M}}_g$. -/
@[simp, grind =] lemma partialRestrict_boundaryClass_of_ne_zero (g : ℕ)
    {i : Fin (g / 2 + 1)} (hi : i ≠ 0) :
    partialRestrict g (boundaryClass g i) = (0, 0) := by ext <;> simp [hi.symm]

/-- Restriction of the total boundary class $\delta$ to $\widetilde{\mathcal{M}}_g$ is
$(0, -1)$. -/
@[simp, grind =] lemma partialRestrict_totalBoundaryClass (g : ℕ) :
    partialRestrict g (totalBoundaryClass g) = (0, -1) := by ext <;> simp

/-- Mumford's tautological class $\kappa_1 = 12\lambda - \delta$. -/
def mumfordKappaOne (g : ℕ) : CurveModuliPicQ g :=
  (12 : ℚ) • hodgeClass g - totalBoundaryClass g

/-- Definitional unfolding of `mumfordKappaOne`. -/
lemma mumfordKappaOne_def (g : ℕ) :
    mumfordKappaOne g = (12 : ℚ) • hodgeClass g - totalBoundaryClass g := rfl

/-- The Hodge coefficient of $\kappa_1 = 12\lambda - \delta$ is $12$. -/
@[simp, grind =] lemma mumfordKappaOne_lambdaCoeff (g : ℕ) :
    (mumfordKappaOne g).lambdaCoeff = 12 := by simp [mumfordKappaOne_def]

/-- Every negated boundary coefficient of $\kappa_1 = 12\lambda - \delta$ is $1$. -/
@[simp, grind =] lemma mumfordKappaOne_boundaryNegCoeff (g : ℕ) (i : Fin (g / 2 + 1)) :
    (mumfordKappaOne g).boundaryNegCoeff i = 1 := by simp [mumfordKappaOne_def]

/-- Non-vacuity witness: `mumfordKappaOne g` has positive boundary for every genus `g : ℕ`. -/
theorem hasPositiveBoundary_mumfordKappaOne (g : ℕ) :
    (mumfordKappaOne g).HasPositiveBoundary := fun _ ↦ by simp

/-- The Harris--Morrison slope of Mumford's class $\kappa_1 = 12\lambda - \delta$ is $12$. -/
@[simp, grind =] lemma curveDivisorSlope_mumfordKappaOne (g : ℕ) :
    (mumfordKappaOne g).curveDivisorSlope = 12 := by
  rw [CurveModuliPicQ.curveDivisorSlope_eq_div_zero_of_le (fun _ ↦ by simp)]; simp

/-- Restriction of Mumford's class $\kappa_1 = 12\lambda - \delta$ to $\widetilde{\mathcal{M}}_g$
is $(12, 1)$. -/
@[simp, grind =] lemma partialRestrict_mumfordKappaOne (g : ℕ) :
    partialRestrict g (mumfordKappaOne g) = (12, 1) := by ext <;> simp

/-- Mumford's quadratic-differential pushforward class $c_1(\pi_* \omega_\pi^{\otimes 2}) =
13\lambda - \delta$. -/
def mumfordQuadDiffClass (g : ℕ) : CurveModuliPicQ g :=
  (13 : ℚ) • hodgeClass g - totalBoundaryClass g

/-- Definitional unfolding of `mumfordQuadDiffClass`. -/
lemma mumfordQuadDiffClass_def (g : ℕ) :
    mumfordQuadDiffClass g = (13 : ℚ) • hodgeClass g - totalBoundaryClass g := rfl

/-- The Hodge coefficient of $13\lambda - \delta$ is $13$. -/
@[simp, grind =] lemma mumfordQuadDiffClass_lambdaCoeff (g : ℕ) :
    (mumfordQuadDiffClass g).lambdaCoeff = 13 := by simp [mumfordQuadDiffClass_def]

/-- Every negated boundary coefficient of $13\lambda - \delta$ is $1$. -/
@[simp, grind =] lemma mumfordQuadDiffClass_boundaryNegCoeff (g : ℕ) (i : Fin (g / 2 + 1)) :
    (mumfordQuadDiffClass g).boundaryNegCoeff i = 1 := by simp [mumfordQuadDiffClass_def]

/-- Non-vacuity witness: `mumfordQuadDiffClass g` has positive boundary for every genus
`g : ℕ`. -/
theorem hasPositiveBoundary_mumfordQuadDiffClass (g : ℕ) :
    (mumfordQuadDiffClass g).HasPositiveBoundary := fun _ ↦ by simp

/-- The Harris--Morrison slope of `mumfordQuadDiffClass g` is $13$. -/
@[simp, grind =] lemma curveDivisorSlope_mumfordQuadDiffClass (g : ℕ) :
    (mumfordQuadDiffClass g).curveDivisorSlope = 13 := by
  rw [CurveModuliPicQ.curveDivisorSlope_eq_div_zero_of_le (fun _ ↦ by simp)]; simp

/-- Restriction of `mumfordQuadDiffClass g` ($13\lambda - \delta$) to $\widetilde{\mathcal{M}}_g$
is $(13, 1)$. -/
@[simp, grind =] lemma partialRestrict_mumfordQuadDiffClass (g : ℕ) :
    partialRestrict g (mumfordQuadDiffClass g) = (13, 1) := by ext <;> simp

end BasisAndMumfordClasses

/-! ### 3. Petri pencil-degree range and Mumford weighted Chern classes -/

section PetriAndWeightedChern

/-- Minimal Petri pencil degree $k_{\min}(g) = \lfloor (g + 2) / 2 \rfloor$. -/
def petriMinPencilDeg (g : ℕ) : ℕ := (g + 2) / 2

/-- Definitional unfolding of `petriMinPencilDeg`. -/
@[simp, grind =] lemma petriMinPencilDeg_def (g : ℕ) : petriMinPencilDeg g = (g + 2) / 2 := rfl

/-- Finite interval $\{\lfloor (g + 2) / 2 \rfloor, \dots, g - 1\}$ of Petri pencil degrees,
expressed without saturating `ℕ`-subtraction as `Finset.Ico (petriMinPencilDeg g) g`. -/
def petriPencilDegRange (g : ℕ) : Finset ℕ := Finset.Ico (petriMinPencilDeg g) g

/-- Definitional unfolding of `petriPencilDegRange`. -/
lemma petriPencilDegRange_def (g : ℕ) :
    petriPencilDegRange g = Finset.Ico (petriMinPencilDeg g) g := rfl

/-- Membership characterization for `petriPencilDegRange g`. -/
@[simp, grind =] lemma mem_petriPencilDegRange_iff {g k : ℕ} :
    k ∈ petriPencilDegRange g ↔ (g + 2) / 2 ≤ k ∧ k < g := Finset.mem_Ico

/-- Nonemptiness characterization of `petriPencilDegRange g`: nonempty iff $g \ge 3$. -/
@[simp, grind =] lemma petriPencilDegRange_nonempty_iff {g : ℕ} :
    (petriPencilDegRange g).Nonempty ↔ 3 ≤ g :=
  ⟨fun ⟨_, hk⟩ ↦ by have := mem_petriPencilDegRange_iff.mp hk; omega,
   fun hg ↦ ⟨g - 1, mem_petriPencilDegRange_iff.mpr ⟨by omega, by omega⟩⟩⟩

/-- Emptiness characterization of `petriPencilDegRange g`: empty iff $g < 3$. -/
@[simp, grind =] lemma petriPencilDegRange_eq_empty_iff {g : ℕ} :
    petriPencilDegRange g = ∅ ↔ g < 3 := by
  rw [← Finset.not_nonempty_iff_eq_empty, petriPencilDegRange_nonempty_iff, not_le]

/-- Low-genus evaluations of `petriPencilDegRange` at $g \in \{4, 5, 6\}$. -/
theorem petriPencilDegRange_low_genera :
    petriPencilDegRange 4 = {3} ∧
      petriPencilDegRange 5 = {3, 4} ∧
      petriPencilDegRange 6 = {4, 5} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- General $(u, v)$-weighted Mumford Chern combination $u(13\lambda - \delta) - v\lambda$. -/
def mumfordWeightedChernClass (g : ℕ) (u v : ℚ) : CurveModuliPicQ g :=
  u • mumfordQuadDiffClass g - v • hodgeClass g

/-- Definitional unfolding of `mumfordWeightedChernClass`. -/
lemma mumfordWeightedChernClass_def (g : ℕ) (u v : ℚ) :
    mumfordWeightedChernClass g u v = u • mumfordQuadDiffClass g - v • hodgeClass g := rfl

/-- Standard-basis expansion $u(13\lambda - \delta) - v\lambda = (13u - v)\lambda - u\delta$. -/
theorem mumfordWeightedChernClass_eq (g : ℕ) (u v : ℚ) :
    mumfordWeightedChernClass g u v =
      (13 * u - v) • hodgeClass g - u • totalBoundaryClass g := by
  ext i
  · simp [mumfordWeightedChernClass_def]; ring
  · simp [mumfordWeightedChernClass_def]

/-- The Hodge coefficient of `mumfordWeightedChernClass g u v` is $13u - v$. -/
@[simp, grind =] lemma mumfordWeightedChernClass_lambdaCoeff (g : ℕ) (u v : ℚ) :
    (mumfordWeightedChernClass g u v).lambdaCoeff = 13 * u - v := by
  simp [mumfordWeightedChernClass_eq]

/-- Every negated boundary coefficient of `mumfordWeightedChernClass g u v` is $u$. -/
@[simp, grind =] lemma mumfordWeightedChernClass_boundaryNegCoeff (g : ℕ) (u v : ℚ)
    (i : Fin (g / 2 + 1)) :
    (mumfordWeightedChernClass g u v).boundaryNegCoeff i = u := by
  simp [mumfordWeightedChernClass_eq]

/-- Restriction of `mumfordWeightedChernClass g u v` to $\widetilde{\mathcal{M}}_g$ is
$(13u - v, u)$. -/
@[simp, grind =] lemma partialRestrict_mumfordWeightedChernClass (g : ℕ) (u v : ℚ) :
    partialRestrict g (mumfordWeightedChernClass g u v) = (13 * u - v, u) := by ext <;> simp

/-- `mumfordWeightedChernClass g u v` has positive boundary if and only if $u > 0$. -/
@[grind =] lemma hasPositiveBoundary_mumfordWeightedChernClass_iff (g : ℕ) (u v : ℚ) :
    (mumfordWeightedChernClass g u v).HasPositiveBoundary ↔ 0 < u :=
  ⟨fun h ↦ by simpa using h 0, fun hu _ ↦ by simpa using hu⟩

/-- For $u > 0$, `mumfordWeightedChernClass g u v` has positive boundary. -/
theorem hasPositiveBoundary_mumfordWeightedChernClass (g : ℕ) {u : ℚ} (hu : 0 < u) (v : ℚ) :
    (mumfordWeightedChernClass g u v).HasPositiveBoundary :=
  (hasPositiveBoundary_mumfordWeightedChernClass_iff g u v).mpr hu

/-- For $u > 0$, the Harris--Morrison slope of `mumfordWeightedChernClass g u v` is
$13 - v / u$. -/
theorem curveDivisorSlope_mumfordWeightedChernClass (g : ℕ) {u : ℚ} (hu : 0 < u) (v : ℚ) :
    (mumfordWeightedChernClass g u v).curveDivisorSlope = 13 - v / u := by
  rw [CurveModuliPicQ.curveDivisorSlope_eq_div_zero_of_le (fun _ ↦ by simp)]
  simp [sub_div, hu.ne']

end PetriAndWeightedChern

end AlgebraicGeometry
