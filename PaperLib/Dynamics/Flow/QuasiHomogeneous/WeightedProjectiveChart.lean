module

public import PaperLib.Dynamics.Flow.QuasiHomogeneous.Kovalevskaya
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Weighted Projective Orbifold Charts and Chiba's Chart Jacobian Spectrum

Weighted projective spaces over arbitrary fields, cyclic orbifold affine chart quotients, complex
orbifold chart atlases, Chiba's desingularized chart vector fields, and the exact Fréchet Jacobian
characteristic polynomial formula. All results are proved using standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.weightedProjSetoid`, `PaperLib.Dynamics.WeightedProjectiveSpace`:
  weighted projective space $\mathbb{P}_K(w) = (K^N \setminus \{0\}) / K^\times$ over a field
  $K$.
- `PaperLib.Dynamics.chartExtendOne`: unit-slot affine chart extension
  $\iota_j \colon K^{\{i \neq j\}} \to K^m$ inserting $1$ at coordinate $j$.
- `PaperLib.Dynamics.weightedChartSetoid`, `PaperLib.Dynamics.WeightedChartQuotient`,
  `PaperLib.Dynamics.weightedChartDescend`: cyclic root-of-unity orbifold affine chart quotients
  $K^{\{i \neq j\}} / \mu_{w_j}(K)$ and canonical chart descent into $\mathbb{P}_K(w)$.
- `PaperLib.Dynamics.weightedChartVecField`: Chiba's desingularized local chart vector field on
  $\mathbb{C}^{\{i \neq j\}} \times \mathbb{C} \times \mathbb{C}$.
- `PaperLib.Dynamics.painleveOneChartField`: perturbed Painlevé I chart vector field input.

## Main results

- `PaperLib.Dynamics.chartExtendOne_ne_zero`, `PaperLib.Dynamics.chartExtendOne_injective`,
  `PaperLib.Dynamics.weightedChartDescend_injective`: injectivity of the unit-slot chart
  extension and cyclic orbifold chart embedding over arbitrary fields.
- `PaperLib.Dynamics.weightedProjCoordNeZero_respects`,
  `PaperLib.Dynamics.range_weightedChartDescend_complex`,
  `PaperLib.Dynamics.iUnion_range_weightedChartDescend_complex`: complex orbifold chart locus
  characterization and global orbifold atlas cover when $1 \le w_j$.
- `PaperLib.Dynamics.chartExtendOne_indicial_eq_weightedScale`,
  `PaperLib.Dynamics.eval_chart_denom_eq_neg_mul`, `PaperLib.Dynamics.eval_chart_denom_ne_zero`,
  `PaperLib.Dynamics.weightedChartVecField_eq_zero`,
  `PaperLib.Dynamics.differentiableAt_weightedChartVecField`: equilibrium and differentiability of
  Chiba's desingularized chart vector field at indicial points.
- `PaperLib.Dynamics.charpoly_fderiv_weightedChartVecField`,
  `PaperLib.Dynamics.charpoly_fderiv_weightedChartVecField_of_charpoly_eq`: Chiba's exact Fréchet
  Jacobian characteristic polynomial theorem relating $D\mathcal{V}(X_*, 0, 0)$ and
  $K(p, F^{\mathrm{aut}}, \xi)$.
- `PaperLib.Dynamics.exists_painleveOne_orbifold_isotropy`,
  `PaperLib.Dynamics.weightedChartVecField_painleveOne_eq_zero`,
  `PaperLib.Dynamics.charpoly_fderiv_weightedChartVecField_painleveOne`: nontrivial $\mu_3$
  orbifold isotropy in $\mathbb{P}_{\mathbb{C}}(2, 3)$ and Painlevé I chart Jacobian spectrum
  $(X - 4)(X - 5)(X - 6)$.

## References

- H. Yoshida, *Necessary condition for the existence of algebraic first integrals*,
  Celestial Mech. 31 (1983), no. 4, 363–379, DOI: `10.1007/bf01230292`.
- D. A. Cox, J. Little, and D. O'Shea, *Ideals, varieties, and algorithms - an introduction to
  computational algebraic geometry and commutative algebra*, 2nd ed., Undergraduate Texts in
  Mathematics, Springer, 1997, ISBN `978-0-387-94680-1`, DOI: `10.1007/978-1-4757-2693-0`.
- A. Goriely, *Integrability and Nonintegrability of Dynamical Systems*,
  Advanced Series in Nonlinear Dynamics, World Scientific, 2001,
  ISBN `9789810235338`, DOI: `10.1142/9789812811943`.
- H. Chiba, *The first, second and fourth Painlevé equations on weighted projective spaces*,
  J. Differential Equations 260 (2015), no. 2, 1263–1313,
  DOI: `10.1016/j.jde.2015.09.020`.
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix

section ChartExtend

/-- Unit-slot affine chart extension $\iota_j \colon K^{\{i \neq j\}} \to K^m$ inserting $1$ at
coordinate $j$ and retaining $X_i$ for $i \neq j$. -/
def chartExtendOne {m : ℕ} {K : Type*} [One K] (j : Fin m)
    (X : {i : Fin m // i ≠ j} → K) : Fin m → K :=
  fun i ↦ if h : i = j then 1 else X ⟨i, h⟩

/-- Definitional equality for `chartExtendOne`. -/
lemma chartExtendOne_def {m : ℕ} {K : Type*} [One K] (j : Fin m)
    (X : {i : Fin m // i ≠ j} → K) :
    chartExtendOne j X = fun i ↦ if h : i = j then 1 else X ⟨i, h⟩ :=
  by rfl

@[simp, grind =]
lemma chartExtendOne_self {m : ℕ} {K : Type*} [One K] (j : Fin m)
    (X : {i : Fin m // i ≠ j} → K) :
    chartExtendOne j X j = 1 := by
  simp [chartExtendOne_def]

@[simp, grind =]
lemma chartExtendOne_ne {m : ℕ} {K : Type*} [One K] {j i : Fin m} (h : i ≠ j)
    (X : {i : Fin m // i ≠ j} → K) :
    chartExtendOne j X i = X ⟨i, h⟩ := by
  simp [chartExtendOne_def, h]

/-- Over any type with distinct $0$ and $1$, `chartExtendOne j X` is nonzero since its $j$-th
coordinate equals $1$. -/
theorem chartExtendOne_ne_zero {m : ℕ} {K : Type*} [Zero K] [One K] [NeZero (1 : K)]
    (j : Fin m) (X : {i : Fin m // i ≠ j} → K) :
    chartExtendOne j X ≠ 0 := by
  intro h0
  have hj : chartExtendOne j X j = 0 := congrFun h0 j
  rw [chartExtendOne_self] at hj
  exact one_ne_zero hj

/-- Unit-slot extension `chartExtendOne j` is injective. -/
theorem chartExtendOne_injective {m : ℕ} {K : Type*} [One K] (j : Fin m) :
    Function.Injective (chartExtendOne (K := K) j) := by
  intro X₁ X₂ h
  ext i
  have hi := congrFun h i.1
  rwa [chartExtendOne_ne i.2, chartExtendOne_ne i.2] at hi

end ChartExtend

section WeightedProjectiveSpace

/-- The $K^\times$-orbit equivalence relation on $K^N \setminus \{0\}$ defining weighted projective
space with weight vector $w \colon [N] \to \mathbb{N}$: $y_1 \sim_w y_2$ iff $y_2 = \tau_w(t, y_1)$
for some $t \in K^\times$. -/
def weightedProjSetoid (K : Type*) [Field K] {N : ℕ} (w : Fin N → ℕ) :
    Setoid {y : Fin N → K // y ≠ 0} where
  r y₁ y₂ := ∃ t : Kˣ, y₂.1 = weightedScale w (t : K) y₁.1
  iseqv := by
    refine ⟨fun y ↦ ⟨1, (weightedScale_one w y.1).symm⟩, ?_, ?_⟩
    · rintro y₁ y₂ ⟨t, ht⟩
      refine ⟨t⁻¹, ?_⟩
      ext i
      rw [ht, weightedScale_apply, weightedScale_apply, Units.val_inv_eq_inv_val, ← mul_assoc,
        ← mul_pow, inv_mul_cancel₀ t.ne_zero, one_pow, one_mul]
    · rintro y₁ y₂ y₃ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      refine ⟨t₂ * t₁, ?_⟩
      rw [Units.val_mul, weightedScale_mul, ← ht₁, ht₂]

lemma weightedProjSetoid_rel_iff {K : Type*} [Field K] {N : ℕ} (w : Fin N → ℕ)
    (y₁ y₂ : {y : Fin N → K // y ≠ 0}) :
    (weightedProjSetoid K w).r y₁ y₂ ↔ ∃ t : Kˣ, y₂.1 = weightedScale w (t : K) y₁.1 :=
  Iff.rfl

/-- Weighted projective space $\mathbb{P}_K(w) = (K^N \setminus \{0\}) / K^\times$ over a field $K$
with weights $w \colon [N] \to \mathbb{N}$. -/
abbrev WeightedProjectiveSpace (K : Type*) [Field K] {N : ℕ} (w : Fin N → ℕ) : Type _ :=
  Quotient (weightedProjSetoid K w)

/-- The cyclic root-of-unity equivalence relation on $K^{\{i \neq j\}}$ generated by
$\{\zeta \in K^\times \mid \zeta^{w_j} = 1\}$ acting via $(\zeta \cdot X)_i = \zeta^{w_i} X_i$. -/
def weightedChartSetoid (K : Type*) [Field K] {N : ℕ} (w : Fin N → ℕ) (j : Fin N) :
    Setoid ({i : Fin N // i ≠ j} → K) where
  r X₁ X₂ := ∃ ζ : {ζ : Kˣ // (ζ : K) ^ w j = 1},
    ∀ i : {i : Fin N // i ≠ j}, X₂ i = (ζ.1 : K) ^ w i.1 * X₁ i
  iseqv := by
    refine ⟨fun X ↦ ⟨⟨1, by simp⟩, fun _ ↦ by simp⟩, ?_, ?_⟩
    · rintro X₁ X₂ ⟨⟨ζ, hζ⟩, hX⟩
      refine ⟨⟨ζ⁻¹, ?_⟩, fun i ↦ ?_⟩
      · rw [Units.val_inv_eq_inv_val, inv_pow, hζ, inv_one]
      · rw [hX i, Units.val_inv_eq_inv_val, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ ζ.ne_zero, one_pow, one_mul]
    · rintro X₁ X₂ X₃ ⟨⟨ζ₁, hζ₁⟩, hX₁⟩ ⟨⟨ζ₂, hζ₂⟩, hX₂⟩
      refine ⟨⟨ζ₂ * ζ₁, ?_⟩, fun i ↦ ?_⟩
      · rw [Units.val_mul, mul_pow, hζ₂, hζ₁, one_mul]
      · rw [hX₂ i, hX₁ i, Units.val_mul, mul_pow, mul_assoc]

lemma weightedChartSetoid_rel_iff {K : Type*} [Field K] {N : ℕ} (w : Fin N → ℕ) (j : Fin N)
    (X₁ X₂ : {i : Fin N // i ≠ j} → K) :
    (weightedChartSetoid K w j).r X₁ X₂ ↔
      ∃ ζ : {ζ : Kˣ // (ζ : K) ^ w j = 1},
        ∀ i : {i : Fin N // i ≠ j}, X₂ i = (ζ.1 : K) ^ w i.1 * X₁ i :=
  Iff.rfl

/-- The $j$-th orbifold affine chart quotient $K^{\{i \neq j\}} / \mu_{w_j}(K)$ of
$\mathbb{P}_K(w)$. -/
abbrev WeightedChartQuotient (K : Type*) [Field K] {N : ℕ} (w : Fin N → ℕ) (j : Fin N) :
    Type _ :=
  Quotient (weightedChartSetoid K w j)

/-- Canonical orbifold chart map descending $X \mapsto [\iota_j(X)]$ from
`WeightedChartQuotient K w j` to `WeightedProjectiveSpace K w`. -/
def weightedChartDescend {K : Type*} [Field K] {N : ℕ} (w : Fin N → ℕ) (j : Fin N) :
    WeightedChartQuotient K w j → WeightedProjectiveSpace K w :=
  Quotient.lift
    (fun X ↦ Quotient.mk (weightedProjSetoid K w)
      ⟨chartExtendOne j X, chartExtendOne_ne_zero j X⟩)
    (by
      rintro X₁ X₂ ⟨⟨ζ, hζ⟩, hX⟩
      apply Quotient.sound
      refine ⟨ζ, ?_⟩
      ext k
      dsimp only
      by_cases hk : k = j
      · subst hk
        rw [chartExtendOne_self, weightedScale_apply, chartExtendOne_self, hζ, one_mul]
      · rw [chartExtendOne_ne hk, weightedScale_apply, chartExtendOne_ne hk, hX ⟨k, hk⟩])

@[simp, grind =]
lemma weightedChartDescend_mk {K : Type*} [Field K] {N : ℕ} (w : Fin N → ℕ) (j : Fin N)
    (X : {i : Fin N // i ≠ j} → K) :
    weightedChartDescend w j (Quotient.mk (weightedChartSetoid K w j) X) =
      Quotient.mk (weightedProjSetoid K w) ⟨chartExtendOne j X, chartExtendOne_ne_zero j X⟩ :=
  by rfl

/-- The orbifold chart map `weightedChartDescend w j` is injective over every field $K$. -/
theorem weightedChartDescend_injective {K : Type*} [Field K] {N : ℕ} (w : Fin N → ℕ) (j : Fin N) :
    Function.Injective (weightedChartDescend (K := K) w j) := by
  intro q₁ q₂ hq
  refine Quotient.inductionOn₂ q₁ q₂ (fun X₁ X₂ h ↦ ?_) hq
  rw [weightedChartDescend_mk, weightedChartDescend_mk] at h
  obtain ⟨t, ht⟩ := Quotient.exact h
  apply Quotient.sound
  have htj : (t : K) ^ w j = 1 := by
    simpa [chartExtendOne_self, weightedScale_apply] using (congrFun ht j).symm
  refine ⟨⟨t, htj⟩, fun i ↦ ?_⟩
  simpa [chartExtendOne_ne i.2, weightedScale_apply] using congrFun ht i.1

/-- Coordinate nonvanishing $y_j \neq 0$ respects `weightedProjSetoid K w`. -/
theorem weightedProjCoordNeZero_respects {K : Type*} [Field K] {N : ℕ} (w : Fin N → ℕ) (j : Fin N)
    (y₁ y₂ : {y : Fin N → K // y ≠ 0}) (h : (weightedProjSetoid K w).r y₁ y₂) :
    (y₁.1 j ≠ 0) = (y₂.1 j ≠ 0) := by
  obtain ⟨t, ht⟩ := h
  have htj : y₂.1 j = (t : K) ^ w j * y₁.1 j := by rw [ht, weightedScale_apply]
  exact propext ⟨fun hy₁ ↦ htj ▸ mul_ne_zero (pow_ne_zero (w j) t.ne_zero) hy₁,
    fun hy₂ hy₁ ↦ hy₂ (by simp [htj, hy₁])⟩

/-- Over $\mathbb{C}$, when $1 \le w_j$, the image of `weightedChartDescend w j` is precisely the
open affine nonvanishing locus $\{[y] \in \mathbb{P}_{\mathbb{C}}(w) \mid y_j \neq 0\}$. -/
theorem range_weightedChartDescend_complex {N : ℕ} (w : Fin N → ℕ) {j : Fin N} (hwj : 1 ≤ w j) :
    Set.range (weightedChartDescend (K := ℂ) w j) =
      {pt : WeightedProjectiveSpace ℂ w |
        Quotient.liftOn pt (fun y ↦ y.1 j ≠ 0) (weightedProjCoordNeZero_respects w j)} := by
  ext pt
  refine Quotient.inductionOn pt fun y ↦ ?_
  simp only [Set.mem_range, Set.mem_ofPred_eq, Quotient.liftOn_mk]
  constructor
  · rintro ⟨q, hq⟩
    refine Quotient.inductionOn q (fun X hX ↦ ?_) hq
    rw [weightedChartDescend_mk] at hX
    have heq := weightedProjCoordNeZero_respects w j
      ⟨chartExtendOne j X, chartExtendOne_ne_zero j X⟩ y (Quotient.exact hX)
    exact Eq.mp heq (by simp)
  · intro hyj
    have hwj_ne : (w j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hwj)
    let c : ℂ := (y.1 j)⁻¹
    let t₀ : ℂ := c ^ ((w j : ℂ)⁻¹)
    have ht₀_ne : t₀ ≠ 0 := fun h0 ↦
      inv_ne_zero hyj ((Complex.cpow_eq_zero_iff c ((w j : ℂ)⁻¹)).mp h0).1
    have ht₀_pow : t₀ ^ w j = c := by
      dsimp [t₀]
      rw [← Complex.cpow_nat_mul, mul_inv_cancel₀ hwj_ne, Complex.cpow_one]
    let X : {i : Fin N // i ≠ j} → ℂ := fun i ↦ t₀ ^ w i.1 * y.1 i.1
    refine ⟨Quotient.mk (weightedChartSetoid ℂ w j) X, ?_⟩
    rw [weightedChartDescend_mk]
    apply Quotient.sound
    refine ⟨(Units.mk0 t₀ ht₀_ne)⁻¹, ?_⟩
    ext k
    dsimp only
    rw [weightedScale_apply, Units.val_inv_eq_inv_val, Units.val_mk0]
    by_cases hk : k = j
    · subst hk
      rw [chartExtendOne_self, mul_one, inv_pow, ht₀_pow, inv_inv]
    · rw [chartExtendOne_ne hk]
      dsimp [X]
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht₀_ne, one_pow, one_mul]

/-- **Complex Orbifold Atlas Cover**: when $1 \le w_j$ for every $j \in [N]$, the orbifold chart
images `Set.range (weightedChartDescend w j)` cover `WeightedProjectiveSpace ℂ w`. -/
theorem iUnion_range_weightedChartDescend_complex {N : ℕ} (w : Fin N → ℕ)
    (hw : ∀ j : Fin N, 1 ≤ w j) :
    (⋃ j : Fin N, Set.range (weightedChartDescend (K := ℂ) w j)) = Set.univ := by
  ext pt
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine Quotient.inductionOn pt fun y ↦ ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.mp y.2
  refine ⟨j, ?_⟩
  rw [range_weightedChartDescend_complex w (hw j)]
  exact hj

end WeightedProjectiveSpace

section ChibaChartJacobian

/-- Chiba's desingularized local chart vector field on
$\mathbb{C}^{\{i \neq j\}} \times \mathbb{C} \times \mathbb{C}$ associated to weights $p$, chart
index $j$, non-autonomous scaling exponents $(r, s)$, and perturbed field $F$. -/
noncomputable def weightedChartVecField {m : ℕ} (p : Fin m → ℕ) (j : Fin m) (r s : ℕ)
    (F : Fin m → (Fin m → ℂ) → ℂ → ℂ → ℂ)
    (q : ({i : Fin m // i ≠ j} → ℂ) × ℂ × ℂ) :
    ({i : Fin m // i ≠ j} → ℂ) × ℂ × ℂ :=
  (fun i ↦ (p i.1 : ℂ) * q.1 i -
      (p j : ℂ) * (F i.1 (chartExtendOne j q.1) q.2.1 q.2.2 /
        F j (chartExtendOne j q.1) q.2.1 q.2.2),
    ((r : ℂ) * q.2.1 - (p j : ℂ) * q.2.2 / F j (chartExtendOne j q.1) q.2.1 q.2.2,
      (s : ℂ) * q.2.2))

/-- Definitional equality for `weightedChartVecField`. -/
lemma weightedChartVecField_def {m : ℕ} (p : Fin m → ℕ) (j : Fin m) (r s : ℕ)
    (F : Fin m → (Fin m → ℂ) → ℂ → ℂ → ℂ)
    (q : ({i : Fin m // i ≠ j} → ℂ) × ℂ × ℂ) :
    weightedChartVecField p j r s F q =
      (fun i ↦ (p i.1 : ℂ) * q.1 i -
          (p j : ℂ) * (F i.1 (chartExtendOne j q.1) q.2.1 q.2.2 /
            F j (chartExtendOne j q.1) q.2.1 q.2.2),
        ((r : ℂ) * q.2.1 - (p j : ℂ) * q.2.2 / F j (chartExtendOne j q.1) q.2.1 q.2.2,
          (s : ℂ) * q.2.2)) :=
  by rfl

@[simp, grind =]
lemma weightedChartVecField_fst_apply {m : ℕ} (p : Fin m → ℕ) (j : Fin m) (r s : ℕ)
    (F : Fin m → (Fin m → ℂ) → ℂ → ℂ → ℂ)
    (q : ({i : Fin m // i ≠ j} → ℂ) × ℂ × ℂ) (i : {i : Fin m // i ≠ j}) :
    (weightedChartVecField p j r s F q).1 i =
      (p i.1 : ℂ) * q.1 i -
        (p j : ℂ) * (F i.1 (chartExtendOne j q.1) q.2.1 q.2.2 /
          F j (chartExtendOne j q.1) q.2.1 q.2.2) :=
  by rfl

@[simp, grind =]
lemma weightedChartVecField_snd_fst {m : ℕ} (p : Fin m → ℕ) (j : Fin m) (r s : ℕ)
    (F : Fin m → (Fin m → ℂ) → ℂ → ℂ → ℂ)
    (q : ({i : Fin m // i ≠ j} → ℂ) × ℂ × ℂ) :
    (weightedChartVecField p j r s F q).2.1 =
      (r : ℂ) * q.2.1 - (p j : ℂ) * q.2.2 / F j (chartExtendOne j q.1) q.2.1 q.2.2 :=
  by rfl

@[simp, grind =]
lemma weightedChartVecField_snd_snd {m : ℕ} (p : Fin m → ℕ) (j : Fin m) (r s : ℕ)
    (F : Fin m → (Fin m → ℂ) → ℂ → ℂ → ℂ)
    (q : ({i : Fin m // i ≠ j} → ℂ) × ℂ × ℂ) :
    (weightedChartVecField p j r s F q).2.2 = (s : ℂ) * q.2.2 :=
  by rfl

/-- Extending the rescaled indicial coordinates $X_{*, i} = \xi_i \alpha^{p_i}$ ($i \neq j$) by $1$
at index $j$ coincides with `weightedScale p α ξ` whenever $\xi_j \alpha^{p_j} = 1$. -/
theorem chartExtendOne_indicial_eq_weightedScale {m : ℕ} (p : Fin m → ℕ) (j : Fin m)
    {ξ : Fin m → ℂ} {α : ℂ} (hξα : ξ j * α ^ p j = 1) :
    chartExtendOne j (fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1) =
      weightedScale p α ξ := by
  ext k
  by_cases hk : k = j
  · subst hk
    rw [chartExtendOne_self, weightedScale_apply, mul_comm, hξα]
  · rw [chartExtendOne_ne hk, weightedScale_apply, mul_comm]

section IndicialEquilibrium

variable {m : ℕ} {p : Fin m → ℕ} {j : Fin m} {F_aut : Fin m → MvPolynomial (Fin m) ℂ}
  {ξ : Fin m → ℂ} {α : ℂ} {F : Fin m → (Fin m → ℂ) → ℂ → ℂ → ℂ}

private lemma eval_chart_indicial_all
    (hF_aut : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F_aut i) (p i + 1))
    (hξ : IsIndicialLocus p (fun i x ↦ MvPolynomial.eval x (F_aut i)) ξ)
    (hξα : ξ j * α ^ p j = 1)
    (hF0 : ∀ (i : Fin m) (x : Fin m → ℂ), F i x 0 0 = MvPolynomial.eval x (F_aut i))
    (k : Fin m) :
    F k (chartExtendOne j (fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1)) 0 0 =
      -(p k : ℂ) * α * (ξ k * α ^ p k) := by
  rw [hF0, chartExtendOne_indicial_eq_weightedScale p j hξα,
    eval_weightedScale_of_isWeightedHomogeneous (hF_aut k), ← hξ.eq k]
  ring

/-- At an indicial chart point $X_{*, i} = \xi_i \alpha^{p_i}$ with $\xi_j \alpha^{p_j} = 1$, the
$j$-th component $F_j(\iota_j(X_*), 0, 0)$ evaluates to $-p_j \alpha$. -/
theorem eval_chart_denom_eq_neg_mul
    (hF_aut : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F_aut i) (p i + 1))
    (hξ : IsIndicialLocus p (fun i x ↦ MvPolynomial.eval x (F_aut i)) ξ)
    (hξα : ξ j * α ^ p j = 1)
    (hF0 : ∀ (i : Fin m) (x : Fin m → ℂ), F i x 0 0 = MvPolynomial.eval x (F_aut i)) :
    F j (chartExtendOne j (fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1)) 0 0 =
      -(p j : ℂ) * α := by
  rw [eval_chart_indicial_all hF_aut hξ hξα hF0 j, hξα, mul_one]

/-- When $1 \le p_j$ and $\alpha \neq 0$, the denominator $F_j(\iota_j(X_*), 0, 0)$ is nonzero. -/
theorem eval_chart_denom_ne_zero (hpj : 1 ≤ p j)
    (hF_aut : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F_aut i) (p i + 1))
    (hξ : IsIndicialLocus p (fun i x ↦ MvPolynomial.eval x (F_aut i)) ξ)
    (hα : α ≠ 0) (hξα : ξ j * α ^ p j = 1)
    (hF0 : ∀ (i : Fin m) (x : Fin m → ℂ), F i x 0 0 = MvPolynomial.eval x (F_aut i)) :
    F j (chartExtendOne j (fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1)) 0 0 ≠ 0 := by
  rw [eval_chart_denom_eq_neg_mul hF_aut hξ hξα hF0]
  exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpj))) hα

/-- Every indicial point $\xi$ with $\xi_j \alpha^{p_j} = 1$ yields an equilibrium $(X_*, 0, 0)$ of
`weightedChartVecField p j r s F`. -/
theorem weightedChartVecField_eq_zero (hpj : 1 ≤ p j) (r s : ℕ)
    (hF_aut : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F_aut i) (p i + 1))
    (hξ : IsIndicialLocus p (fun i x ↦ MvPolynomial.eval x (F_aut i)) ξ)
    (hα : α ≠ 0) (hξα : ξ j * α ^ p j = 1)
    (hF0 : ∀ (i : Fin m) (x : Fin m → ℂ), F i x 0 0 = MvPolynomial.eval x (F_aut i)) :
    weightedChartVecField p j r s F
      ((fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1), 0, 0) = 0 := by
  have hpj_ne : (p j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpj)
  ext i
  · rw [weightedChartVecField_fst_apply]
    dsimp only
    rw [Prod.fst_zero, Pi.zero_apply, eval_chart_indicial_all hF_aut hξ hξα hF0 i.1,
      eval_chart_denom_eq_neg_mul hF_aut hξ hξα hF0]
    field_simp [hpj_ne, hα]
    ring
  · simp [weightedChartVecField_snd_fst]
  · simp [weightedChartVecField_snd_snd]

end IndicialEquilibrium

private lemma hasFDerivAt_div_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {f' g' : E →L[ℂ] ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x := by
    refine ((hasFDerivAt_inv hg0).comp x hg).congr_fderiv ?_
    ext v
    simp [mul_comm]
  have hmul : HasFDerivAt (fun y ↦ f y * (g y)⁻¹)
      ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
    refine (hf.mul hinv).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  simpa only [div_eq_mul_inv] using hmul

private noncomputable def chartExtendZero {m : ℕ} (j : Fin m) :
    ({i : Fin m // i ≠ j} → ℂ) →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun k ↦
    if hk : k = j then 0 else ContinuousLinearMap.proj (R := ℂ) ⟨k, hk⟩

private lemma hasFDerivAt_chartExtendOne {m : ℕ} (j : Fin m)
    (X : {i : Fin m // i ≠ j} → ℂ) :
    HasFDerivAt (chartExtendOne (K := ℂ) j) (chartExtendZero j) X := by
  have heq : (chartExtendOne (K := ℂ) j) =
      fun Y ↦ chartExtendOne (K := ℂ) j 0 + chartExtendZero j Y := by
    ext Y k
    by_cases hk : k = j
    · subst hk
      simp [chartExtendZero]
    · simp [chartExtendZero, hk]
  rw [heq]
  simpa using (hasFDerivAt_const (𝕜 := ℂ) (chartExtendOne (K := ℂ) j 0) X).add
    (chartExtendZero j).hasFDerivAt

private lemma chartExtendZero_single {m : ℕ} (j : Fin m) (l : {i : Fin m // i ≠ j}) :
    chartExtendZero j (Pi.single l 1) = Pi.single l.1 1 := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp [chartExtendZero, l.2.symm]
  · simp [chartExtendZero, hk, Pi.single_apply, Subtype.ext_iff]

private lemma inv_mul_eval_pderiv_weightedScale {m : ℕ} {p : Fin m → ℕ} {d : ℕ}
    {P : MvPolynomial (Fin m) ℂ}
    (hP : MvPolynomial.IsWeightedHomogeneous p P (d + 1))
    {α : ℂ} (hα : α ≠ 0) (ξ : Fin m → ℂ) (l' : Fin m) :
    α⁻¹ * MvPolynomial.eval (weightedScale p α ξ) (MvPolynomial.pderiv l' P) =
      α ^ d * MvPolynomial.eval ξ (MvPolynomial.pderiv l' P) * (α ^ p l')⁻¹ := by
  let S : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearMap.pi fun k ↦ (α ^ p k) • ContinuousLinearMap.proj (R := ℂ) k
  have hS_eq : ∀ x : Fin m → ℂ, S x = weightedScale p α x := fun x ↦ by ext k; simp [S]
  have hLHS : HasFDerivAt (fun x : Fin m → ℂ ↦ MvPolynomial.eval (weightedScale p α x) P)
      ((∑ k : Fin m, MvPolynomial.eval (weightedScale p α ξ) (MvPolynomial.pderiv k P) •
          (ContinuousLinearMap.proj k : (Fin m → ℂ) →L[ℂ] ℂ)).comp S) ξ := by
    simpa [Function.comp_def, hS_eq] using (P.hasFDerivAt_eval (S ξ)).comp ξ S.hasFDerivAt
  have hRHS : HasFDerivAt (fun x : Fin m → ℂ ↦ MvPolynomial.eval (weightedScale p α x) P)
      ((α ^ (d + 1)) • ∑ k : Fin m, MvPolynomial.eval ξ (MvPolynomial.pderiv k P) •
          (ContinuousLinearMap.proj k : (Fin m → ℂ) →L[ℂ] ℂ)) ξ := by
    have heval_eq : (fun x : Fin m → ℂ ↦ MvPolynomial.eval (weightedScale p α x) P) =
        fun x ↦ α ^ (d + 1) * MvPolynomial.eval x P :=
      funext fun x ↦ eval_weightedScale_of_isWeightedHomogeneous hP α x
    rw [heval_eq]
    simpa using (P.hasFDerivAt_eval ξ).const_mul (α ^ (d + 1))
  have hS_single : S (Pi.single l' 1) = (α ^ p l') • Pi.single l' 1 := by
    ext k
    by_cases hkl : k = l'
    · subst hkl; simp [S]
    · simp [S, hkl]
  have hlin := congrArg (fun T : (Fin m → ℂ) →L[ℂ] ℂ ↦ T (Pi.single l' 1)) (hLHS.unique hRHS)
  simp only [ContinuousLinearMap.comp_apply, hS_single, map_smul, smul_apply,
    sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul] at hlin
  have hαl_ne : α ^ p l' ≠ 0 := pow_ne_zero (p l') hα
  calc
    α⁻¹ * MvPolynomial.eval (weightedScale p α ξ) (MvPolynomial.pderiv l' P)
        = α⁻¹ * (α ^ p l' *
            MvPolynomial.eval (weightedScale p α ξ) (MvPolynomial.pderiv l' P)) *
            (α ^ p l')⁻¹ := by field_simp [hαl_ne]
    _ = α⁻¹ * (α ^ (d + 1) * MvPolynomial.eval ξ (MvPolynomial.pderiv l' P)) * (α ^ p l')⁻¹ := by
          rw [hlin]
    _ = α ^ d * MvPolynomial.eval ξ (MvPolynomial.pderiv l' P) * (α ^ p l')⁻¹ := by
          rw [pow_succ']
          field_simp [hα]

/-- Block column elimination for a matrix `K_tilde` admitting a `-1`-eigenvector `w_vec` with
nonzero `j`-th entry: `K_tilde.charpoly = (X + 1) * J_X.charpoly` where
`J_X i l = K_tilde i.1 l.1 - (w_vec i.1 / w_vec j) * K_tilde j l.1`. -/
private lemma charpoly_blockElim_neg_one {m : ℕ} (j : Fin m)
    (K_tilde : Matrix (Fin m) (Fin m) ℂ) (w_vec : Fin m → ℂ)
    (hK_w : K_tilde *ᵥ w_vec = (-1 : ℂ) • w_vec) (hw_j_ne : w_vec j ≠ 0) :
    K_tilde.charpoly =
      (Polynomial.X + 1) *
        (Matrix.of fun (i l : {i : Fin m // i ≠ j}) ↦
          K_tilde i.1 l.1 - (w_vec i.1 / w_vec j) * K_tilde j l.1).charpoly := by
  classical
  let SubIdx := {i : Fin m // i ≠ j}
  let J_X : Matrix SubIdx SubIdx ℂ := Matrix.of fun i l ↦
    K_tilde i.1 l.1 - (w_vec i.1 / w_vec j) * K_tilde j l.1
  let e_split : Unit ⊕ SubIdx ≃ Fin m :=
    { toFun := Sum.elim (fun _ ↦ j) Subtype.val
      invFun := fun k ↦ if hk : k = j then Sum.inl () else Sum.inr ⟨k, hk⟩
      left_inv := fun s ↦ by cases s with | inl _ => simp | inr i => simp [i.2]
      right_inv := fun k ↦ by by_cases hk : k = j <;> simp [hk] }
  have hsum_split : ∀ g : Fin m → ℂ, ∑ k : Fin m, g k = g j + ∑ i : SubIdx, g i.1 := fun g ↦ by
    rw [← e_split.sum_comp g, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit]; rfl
  let A : Matrix (Unit ⊕ SubIdx) (Unit ⊕ SubIdx) ℂ :=
    Matrix.reindex e_split.symm e_split.symm K_tilde
  let A₁₁ : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ K_tilde j j
  let A₁₂ : Matrix Unit SubIdx ℂ := Matrix.of fun _ l ↦ K_tilde j l.1
  let A₂₁ : Matrix SubIdx Unit ℂ := Matrix.of fun i _ ↦ K_tilde i.1 j
  let A₂₂ : Matrix SubIdx SubIdx ℂ := Matrix.of fun i l ↦ K_tilde i.1 l.1
  have hA_blocks : A = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
    ext u v; cases u <;> cases v <;> rfl
  let u_col : Matrix SubIdx Unit ℂ := Matrix.of fun i _ ↦ w_vec i.1 / w_vec j
  let P_mat : Matrix (Unit ⊕ SubIdx) (Unit ⊕ SubIdx) ℂ := Matrix.fromBlocks 1 0 u_col 1
  let P_inv : Matrix (Unit ⊕ SubIdx) (Unit ⊕ SubIdx) ℂ := Matrix.fromBlocks 1 0 (-u_col) 1
  have hP_mul : P_mat * P_inv = 1 := by
    dsimp [P_mat, P_inv]; rw [Matrix.fromBlocks_multiply]; simp [← Matrix.fromBlocks_one]
  have hrow_div : ∀ k : Fin m,
      K_tilde k j + ∑ l : SubIdx, K_tilde k l.1 * (w_vec l.1 / w_vec j) =
        -(w_vec k / w_vec j) := by
    intro k
    have hrow := congrFun hK_w k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    rw [hsum_split] at hrow
    calc
      K_tilde k j + ∑ l : SubIdx, K_tilde k l.1 * (w_vec l.1 / w_vec j)
          = (K_tilde k j * w_vec j + ∑ l : SubIdx, K_tilde k l.1 * w_vec l.1) / w_vec j := by
            rw [add_div, mul_div_cancel_right₀ _ hw_j_ne, Finset.sum_div]
            congr 1
            exact Finset.sum_congr rfl fun l _ ↦ (mul_div_assoc _ _ _).symm
      _ = (-1 * w_vec k) / w_vec j := by rw [hrow]
      _ = -(w_vec k / w_vec j) := by ring
  have hblk₁₁ : A₁₁ + A₁₂ * u_col = Matrix.of (fun _ _ : Unit ↦ (-1 : ℂ)) := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, A₁₁, A₁₂, u_col, Matrix.of_apply]
    rw [hrow_div j, div_self hw_j_ne]
  have hblk₂₁ : -u_col * (A₁₁ + A₁₂ * u_col) + (A₂₁ + A₂₂ * u_col) = 0 := by
    rw [hblk₁₁]; ext i ⟨⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Fintype.sum_unique, A₂₁, A₂₂,
      u_col, Matrix.of_apply, Matrix.zero_apply, hrow_div i.1]
    ring
  have hblk₂₂ : -u_col * A₁₂ + A₂₂ = J_X := by
    ext i l
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Fintype.sum_unique, u_col,
      A₁₂, A₂₂, J_X, Matrix.of_apply]
    ring
  have hPAP :
      P_inv * A * P_mat =
        Matrix.fromBlocks (Matrix.of (fun _ _ : Unit ↦ (-1 : ℂ))) A₁₂ 0 J_X := by
    rw [Matrix.mul_assoc, hA_blocks]
    dsimp [P_inv, P_mat]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hblk₂₁, hblk₁₁, hblk₂₂]
  have hchar_unit : (Matrix.of (fun _ _ : Unit ↦ (-1 : ℂ))).charpoly = Polynomial.X + 1 := by
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique, sub_neg_eq_add]
  calc
    K_tilde.charpoly = A.charpoly := (Matrix.charpoly_reindex _ _).symm
    _ = (P_mat * P_inv * A).charpoly := by rw [hP_mul, Matrix.one_mul]
    _ = (P_inv * A * P_mat).charpoly := by
          rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc]
    _ = (Polynomial.X + 1) * J_X.charpoly := by
          rw [hPAP, Matrix.charpoly_fromBlocks_zero₂₁, hchar_unit]

section ChibaMain

variable {m : ℕ} {p : Fin m → ℕ} {j : Fin m} {F_aut : Fin m → MvPolynomial (Fin m) ℂ}
  {ξ : Fin m → ℂ} {α : ℂ} {F : Fin m → (Fin m → ℂ) → ℂ → ℂ → ℂ}

/-- Explicit `HasFDerivAt` formula for `weightedChartVecField` at `(X_star, 0, 0)`. -/
private lemma hasFDerivAt_weightedChartVecField_at (hpj : 1 ≤ p j) (r s : ℕ)
    (hF_aut : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F_aut i) (p i + 1))
    (hξ : IsIndicialLocus p (fun i x ↦ MvPolynomial.eval x (F_aut i)) ξ)
    (hα : α ≠ 0) (hξα : ξ j * α ^ p j = 1)
    (hF0 : ∀ (i : Fin m) (x : Fin m → ℂ), F i x 0 0 = MvPolynomial.eval x (F_aut i))
    (hF_diff : ∀ i : Fin m,
      DifferentiableAt ℂ
        (fun q : ({i : Fin m // i ≠ j} → ℂ) × ℂ × ℂ ↦
          F i (chartExtendOne j q.1) q.2.1 q.2.2)
        ((fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1), 0, 0)) :
    let SubIdx := {i : Fin m // i ≠ j}
    let q_star : (SubIdx → ℂ) × ℂ × ℂ := ((fun i ↦ ξ i.1 * α ^ p i.1), 0, 0)
    let G : Fin m → ((SubIdx → ℂ) × ℂ × ℂ) → ℂ :=
      fun k q ↦ F k (chartExtendOne j q.1) q.2.1 q.2.2
    let dG : Fin m → ((SubIdx → ℂ) × ℂ × ℂ) →L[ℂ] ℂ := fun k ↦ fderiv ℂ (G k) q_star
    let projX : SubIdx → ((SubIdx → ℂ) × ℂ × ℂ) →L[ℂ] ℂ :=
      fun i ↦ (ContinuousLinearMap.proj (R := ℂ) i).comp
        (ContinuousLinearMap.fst ℂ (SubIdx → ℂ) (ℂ × ℂ))
    let projZ : ((SubIdx → ℂ) × ℂ × ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (SubIdx → ℂ) (ℂ × ℂ))
    let projE : ((SubIdx → ℂ) × ℂ × ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (SubIdx → ℂ) (ℂ × ℂ))
    HasFDerivAt (weightedChartVecField p j r s F)
      ((ContinuousLinearMap.pi fun i ↦
          (p i.1 : ℂ) • projX i -
            (p j : ℂ) • ((G j q_star)⁻¹ • dG i.1 - (G i.1 q_star / G j q_star ^ 2) • dG j)).prod
        (((r : ℂ) • projZ -
            ((G j q_star)⁻¹ • ((p j : ℂ) • projE) - ((0 : ℂ) / G j q_star ^ 2) • dG j)).prod
          ((s : ℂ) • projE)))
      q_star := by
  intro SubIdx q_star G dG projX projZ projE
  have hGj_ne : G j q_star ≠ 0 := eval_chart_denom_ne_zero hpj hF_aut hξ hα hξα hF0
  have hdG : ∀ k : Fin m, HasFDerivAt (G k) (dG k) q_star := fun k ↦ (hF_diff k).hasFDerivAt
  refine HasFDerivAt.prodMk ?_ (HasFDerivAt.prodMk ?_ ?_)
  · rw [hasFDerivAt_pi]
    intro i
    exact ((projX i).hasFDerivAt.const_mul (p i.1 : ℂ)).sub
      ((hasFDerivAt_div_complex (hdG i.1) (hdG j) hGj_ne).const_mul (p j : ℂ))
  · have hpE : HasFDerivAt (fun q : (SubIdx → ℂ) × ℂ × ℂ ↦ (p j : ℂ) * q.2.2)
        ((p j : ℂ) • projE) q_star := projE.hasFDerivAt.const_mul (p j : ℂ)
    have hpE0 : (p j : ℂ) * q_star.2.2 = 0 := by simp [q_star]
    have hdivZ := hasFDerivAt_div_complex hpE (hdG j) hGj_ne
    rw [hpE0] at hdivZ
    exact (projZ.hasFDerivAt.const_mul (r : ℂ)).sub hdivZ
  · exact projE.hasFDerivAt.const_mul (s : ℂ)

/-- If each chart-composed component $q \mapsto F_i(\iota_j(q_1), q_{2,1}, q_{2,2})$ is
$\mathbb{C}$-differentiable at $(X_*, 0, 0)$, then `weightedChartVecField p j r s F` is
$\mathbb{C}$-differentiable at $(X_*, 0, 0)$. -/
theorem differentiableAt_weightedChartVecField (hpj : 1 ≤ p j) (r s : ℕ)
    (hF_aut : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F_aut i) (p i + 1))
    (hξ : IsIndicialLocus p (fun i x ↦ MvPolynomial.eval x (F_aut i)) ξ)
    (hα : α ≠ 0) (hξα : ξ j * α ^ p j = 1)
    (hF0 : ∀ (i : Fin m) (x : Fin m → ℂ), F i x 0 0 = MvPolynomial.eval x (F_aut i))
    (hF_diff : ∀ i : Fin m,
      DifferentiableAt ℂ
        (fun q : ({i : Fin m // i ≠ j} → ℂ) × ℂ × ℂ ↦
          F i (chartExtendOne j q.1) q.2.1 q.2.2)
        ((fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1), 0, 0)) :
    DifferentiableAt ℂ (weightedChartVecField p j r s F)
      ((fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1), 0, 0) :=
  (hasFDerivAt_weightedChartVecField_at hpj r s hF_aut hξ hα hξα hF0 hF_diff).differentiableAt

/-- **Chiba's Chart Jacobian Characteristic Polynomial Theorem**: at an indicial chart equilibrium
$(X_*, 0, 0)$ with $X_{*, i} = \xi_i \alpha^{p_i}$ ($i \neq j$), $1 \le p_j$, $\alpha \neq 0$, and
$\xi_j \alpha^{p_j} = 1$, the $\mathbb{C}$-Fréchet derivative of `weightedChartVecField p j r s F`
satisfies
$$(X + 1)\,\chi_{D\mathcal{V}(X_*, 0, 0)}(X)
  = (X - r)(X - s)\,\chi_{K(p, F^{\mathrm{aut}}, \xi)}(X).$$ -/
theorem charpoly_fderiv_weightedChartVecField (hpj : 1 ≤ p j) (r s : ℕ)
    (hF_aut : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F_aut i) (p i + 1))
    (hξ : IsIndicialLocus p (fun i x ↦ MvPolynomial.eval x (F_aut i)) ξ)
    (hα : α ≠ 0) (hξα : ξ j * α ^ p j = 1)
    (hF0 : ∀ (i : Fin m) (x : Fin m → ℂ), F i x 0 0 = MvPolynomial.eval x (F_aut i))
    (hF_diff : ∀ i : Fin m,
      DifferentiableAt ℂ
        (fun q : ({i : Fin m // i ≠ j} → ℂ) × ℂ × ℂ ↦
          F i (chartExtendOne j q.1) q.2.1 q.2.2)
        ((fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1), 0, 0)) :
    (Polynomial.X + 1) *
        LinearMap.charpoly
          (fderiv ℂ (weightedChartVecField p j r s F)
            ((fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1), 0, 0)).toLinearMap =
      (Polynomial.X - Polynomial.C (r : ℂ)) * (Polynomial.X - Polynomial.C (s : ℂ)) *
        (kovalevskayaMatrix p F_aut ξ).charpoly := by
  classical
  let SubIdx := {i : Fin m // i ≠ j}
  let X_star : SubIdx → ℂ := fun i ↦ ξ i.1 * α ^ p i.1
  let q_star : (SubIdx → ℂ) × ℂ × ℂ := (X_star, 0, 0)
  let G : Fin m → ((SubIdx → ℂ) × ℂ × ℂ) → ℂ :=
    fun k q ↦ F k (chartExtendOne j q.1) q.2.1 q.2.2
  have hpj_ne : (p j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpj)
  have hGj_val : G j q_star = -(p j : ℂ) * α :=
    eval_chart_denom_eq_neg_mul hF_aut hξ hξα hF0
  have hGi_val : ∀ i : SubIdx, G i.1 q_star = -(p i.1 : ℂ) * α * X_star i :=
    fun i ↦ eval_chart_indicial_all hF_aut hξ hξα hF0 i.1
  let dG : Fin m → ((SubIdx → ℂ) × ℂ × ℂ) →L[ℂ] ℂ := fun k ↦ fderiv ℂ (G k) q_star
  let projX : SubIdx → ((SubIdx → ℂ) × ℂ × ℂ) →L[ℂ] ℂ :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ (SubIdx → ℂ) (ℂ × ℂ))
  let projZ : ((SubIdx → ℂ) × ℂ × ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (SubIdx → ℂ) (ℂ × ℂ))
  let projE : ((SubIdx → ℂ) × ℂ × ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (SubIdx → ℂ) (ℂ × ℂ))
  let dV₁ : SubIdx → ((SubIdx → ℂ) × ℂ × ℂ) →L[ℂ] ℂ := fun i ↦
    (p i.1 : ℂ) • projX i -
      (p j : ℂ) • ((G j q_star)⁻¹ • dG i.1 - (G i.1 q_star / G j q_star ^ 2) • dG j)
  let dV_Z : ((SubIdx → ℂ) × ℂ × ℂ) →L[ℂ] ℂ :=
    (r : ℂ) • projZ -
      ((G j q_star)⁻¹ • ((p j : ℂ) • projE) - ((0 : ℂ) / G j q_star ^ 2) • dG j)
  let dV_E : ((SubIdx → ℂ) × ℂ × ℂ) →L[ℂ] ℂ := (s : ℂ) • projE
  let L : ((SubIdx → ℂ) × ℂ × ℂ) →ₗ[ℂ] ((SubIdx → ℂ) × ℂ × ℂ) :=
    (fderiv ℂ (weightedChartVecField p j r s F) q_star).toLinearMap
  have hL_eq : L = ((ContinuousLinearMap.pi dV₁).prod (dV_Z.prod dV_E)).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap
      (hasFDerivAt_weightedChartVecField_at hpj r s hF_aut hξ hα hξα hF0 hF_diff).fderiv
  let Φ : ((SubIdx → ℂ) × ℂ × ℂ) ≃ₗ[ℂ] ((SubIdx ⊕ Fin 2) → ℂ) :=
    { toFun := fun q ↦ Sum.elim q.1 ![q.2.1, q.2.2]
      map_add' := fun _ _ ↦ by ext u; cases u with | inl _ => rfl | inr b => fin_cases b <;> rfl
      map_smul' := fun _ _ ↦ by ext u; cases u with | inl _ => rfl | inr b => fin_cases b <;> rfl
      invFun := fun v ↦ (v ∘ Sum.inl, (v (Sum.inr 0), v (Sum.inr 1)))
      left_inv := fun _ ↦ by ext _ <;> rfl
      right_inv := fun _ ↦ by ext u; cases u with | inl _ => rfl | inr b => fin_cases b <;> rfl }
  let M_L : Matrix (SubIdx ⊕ Fin 2) (SubIdx ⊕ Fin 2) ℂ := LinearMap.toMatrix' (Φ.conj L)
  let J_X : Matrix SubIdx SubIdx ℂ := Matrix.of fun i l ↦ M_L (Sum.inl i) (Sum.inl l)
  let B_blk : Matrix SubIdx (Fin 2) ℂ := Matrix.of fun i b ↦ M_L (Sum.inl i) (Sum.inr b)
  let M_ZE : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(r : ℂ), -(p j : ℂ) * (G j q_star)⁻¹], ![0, (s : ℂ)]]
  have hsymm_inl : ∀ l : SubIdx, Φ.symm (Pi.single (Sum.inl l) 1) = (Pi.single l 1, (0, 0)) :=
    fun l ↦ by ext _ <;> simp [Φ, Pi.single_apply]
  have hM_L_blocks : M_L = Matrix.fromBlocks J_X B_blk 0 M_ZE := by
    ext u v
    cases u with
    | inl _ => cases v <;> rfl
    | inr a =>
      cases v with
      | inl l =>
        fin_cases a <;>
          simp [M_L, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply, hL_eq, Φ, dV_Z, dV_E,
            projZ, projE]
      | inr b =>
        fin_cases a <;> fin_cases b <;>
          simp [M_L, M_ZE, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply, hL_eq, Φ, dV_Z,
            dV_E, projZ, projE, mul_comm]
  have hchar_L_prod :
      L.charpoly =
        J_X.charpoly *
          ((Polynomial.X - Polynomial.C (r : ℂ)) * (Polynomial.X - Polynomial.C (s : ℂ))) := by
    have hchar_M_ZE :
        M_ZE.charpoly =
          (Polynomial.X - Polynomial.C (r : ℂ)) * (Polynomial.X - Polynomial.C (s : ℂ)) := by
      rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      simp only [M_ZE, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
        sub_zero, map_add, map_mul]
      ring
    rw [← Φ.charpoly_conj L, ← Matrix.toLin'_toMatrix' (Φ.conj L), Matrix.charpoly_toLin']
    change M_L.charpoly = _
    rw [hM_L_blocks, Matrix.charpoly_fromBlocks_zero₂₁, hchar_M_ZE]
  let y_star : Fin m → ℂ := weightedScale p α ξ
  have hy_star_eq : chartExtendOne j X_star = y_star :=
    chartExtendOne_indicial_eq_weightedScale p j hξα
  have hdG_inl : ∀ (k : Fin m) (l : SubIdx),
      dG k (Pi.single l 1, (0, 0)) =
        MvPolynomial.eval y_star (MvPolynomial.pderiv l.1 (F_aut k)) := by
    intro k l
    let inlX : (SubIdx → ℂ) →L[ℂ] ((SubIdx → ℂ) × ℂ × ℂ) :=
      ContinuousLinearMap.inl ℂ (SubIdx → ℂ) (ℂ × ℂ)
    have hcomp1 : HasFDerivAt (fun X : SubIdx → ℂ ↦ G k (X, 0, 0))
        ((dG k).comp inlX) X_star := by
      change HasFDerivAt ((G k) ∘ inlX) ((dG k).comp inlX) X_star
      exact ((hF_diff k).hasFDerivAt).comp X_star inlX.hasFDerivAt
    have hcomp2 : HasFDerivAt (fun X : SubIdx → ℂ ↦ G k (X, 0, 0))
        ((∑ r' : Fin m, MvPolynomial.eval y_star (MvPolynomial.pderiv r' (F_aut k)) •
            (ContinuousLinearMap.proj r' : (Fin m → ℂ) →L[ℂ] ℂ)).comp
          (chartExtendZero j)) X_star := by
      have hfun : (fun X : SubIdx → ℂ ↦ G k (X, 0, 0)) =
          fun X ↦ MvPolynomial.eval (chartExtendOne j X) (F_aut k) :=
        funext fun X ↦ hF0 k (chartExtendOne j X)
      rw [hfun]
      have hc := ((F_aut k).hasFDerivAt_eval (chartExtendOne j X_star)).comp X_star
        (hasFDerivAt_chartExtendOne j X_star)
      rwa [hy_star_eq] at hc
    have heq_clm := congrArg (fun T : (SubIdx → ℂ) →L[ℂ] ℂ ↦ T (Pi.single l 1))
      (hcomp1.unique hcomp2)
    dsimp only [inlX] at heq_clm
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, chartExtendZero_single] at heq_clm
    rw [Prod.mk_zero_zero]
    simpa [Pi.single_apply] using heq_clm
  let K_mat : Matrix (Fin m) (Fin m) ℂ := kovalevskayaMatrix p F_aut ξ
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun k ↦ α ^ p k
  let D_inv : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun k ↦ (α ^ p k)⁻¹
  let K_tilde : Matrix (Fin m) (Fin m) ℂ := D * K_mat * D_inv
  have hD_inv_D : D_inv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin m) (α := ℂ) with k
    exact inv_mul_cancel₀ (pow_ne_zero (p k) hα)
  have hchar_K_tilde : K_tilde.charpoly = K_mat.charpoly := by
    dsimp [K_tilde]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hD_inv_D, Matrix.one_mul]
  have hK_tilde_apply : ∀ k l' : Fin m,
      K_tilde k l' =
        α⁻¹ * MvPolynomial.eval y_star (MvPolynomial.pderiv l' (F_aut k)) +
          if k = l' then (p k : ℂ) else 0 := by
    intro k l'
    dsimp [K_tilde, D, D_inv, K_mat]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, kovalevskayaMatrix_apply,
      inv_mul_eval_pderiv_weightedScale (hF_aut k) hα ξ l']
    by_cases hkl : k = l'
    · subst hkl
      simp only [↓reduceIte]
      have hαk : α ^ p k ≠ 0 := pow_ne_zero (p k) hα
      field_simp [hαk]
    · simp only [hkl, ↓reduceIte, add_zero]
  let w_vec : Fin m → ℂ := D *ᵥ fun k ↦ (p k : ℂ) * ξ k
  have hw_apply : ∀ k : Fin m, w_vec k = (p k : ℂ) * y_star k := fun k ↦ by
    dsimp [w_vec, D, y_star]; rw [Matrix.mulVec_diagonal, weightedScale_apply]; ring
  have hw_j : w_vec j = (p j : ℂ) := by
    rw [hw_apply j, ← hy_star_eq, chartExtendOne_self, mul_one]
  have hJ_X_eq : J_X = Matrix.of fun i l ↦
      K_tilde i.1 l.1 - (w_vec i.1 / w_vec j) * K_tilde j l.1 := by
    ext i l
    have hJL : J_X i l = dV₁ i (Pi.single l 1, (0, 0)) := by
      change (Φ (L (Φ.symm (Pi.single (Sum.inl l) 1)))) (Sum.inl i) = _
      rw [hsymm_inl l, hL_eq]
      rfl
    have hw_i : w_vec i.1 = (p i.1 : ℂ) * X_star i := by
      rw [hw_apply i.1, ← hy_star_eq, chartExtendOne_ne i.2]
    have hprojX : projX i (Pi.single l 1, (0, 0)) = if i = l then 1 else 0 := by
      simp [projX, Pi.single_apply]
    rw [hJL, Matrix.of_apply, hw_i, hw_j]
    simp only [dV₁, sub_apply, smul_apply, smul_eq_mul, hprojX, hdG_inl, hGj_val, hGi_val i,
      hK_tilde_apply i.1 l.1, hK_tilde_apply j l.1, l.2.symm, ↓reduceIte, add_zero,
      Subtype.ext_iff.symm]
    by_cases hil : i = l <;> (simp only [hil, ↓reduceIte]; field_simp [hpj_ne, hα]; ring)
  have hK_tilde_w : K_tilde *ᵥ w_vec = (-1 : ℂ) • w_vec := by
    have hD_inv_w : D_inv *ᵥ w_vec = fun k ↦ (p k : ℂ) * ξ k := by
      dsimp [w_vec]; rw [Matrix.mulVec_mulVec, hD_inv_D, Matrix.one_mulVec]
    change (D * K_mat * D_inv) *ᵥ w_vec = (-1 : ℂ) • w_vec
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hD_inv_w,
      kovalevskayaMatrix_mulVec_of_isIndicialLocus hF_aut hξ, Matrix.mulVec_smul]
  have hK_elim := charpoly_blockElim_neg_one j K_tilde w_vec hK_tilde_w (hw_j ▸ hpj_ne)
  rw [← hJ_X_eq, hchar_K_tilde] at hK_elim
  rw [hchar_L_prod, hK_elim]
  ring

/-- Factored form of Chiba's characteristic polynomial theorem: if
$\chi_{K(p, F^{\mathrm{aut}}, \xi)}(X) = (X + 1) Q(X)$ in $\mathbb{C}[X]$, cancelling $X + 1$
yields $\chi_{D\mathcal{V}(X_*, 0, 0)}(X) = (X - r)(X - s) Q(X)$. -/
theorem charpoly_fderiv_weightedChartVecField_of_charpoly_eq (hpj : 1 ≤ p j) (r s : ℕ)
    (hF_aut : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F_aut i) (p i + 1))
    (hξ : IsIndicialLocus p (fun i x ↦ MvPolynomial.eval x (F_aut i)) ξ)
    (hα : α ≠ 0) (hξα : ξ j * α ^ p j = 1)
    (hF0 : ∀ (i : Fin m) (x : Fin m → ℂ), F i x 0 0 = MvPolynomial.eval x (F_aut i))
    (hF_diff : ∀ i : Fin m,
      DifferentiableAt ℂ
        (fun q : ({i : Fin m // i ≠ j} → ℂ) × ℂ × ℂ ↦
          F i (chartExtendOne j q.1) q.2.1 q.2.2)
        ((fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1), 0, 0))
    {Q : Polynomial ℂ}
    (hQ : (kovalevskayaMatrix p F_aut ξ).charpoly = (Polynomial.X + 1) * Q) :
    LinearMap.charpoly
        (fderiv ℂ (weightedChartVecField p j r s F)
          ((fun i : {i : Fin m // i ≠ j} ↦ ξ i.1 * α ^ p i.1), 0, 0)).toLinearMap =
      (Polynomial.X - Polynomial.C (r : ℂ)) * (Polynomial.X - Polynomial.C (s : ℂ)) * Q := by
  have hX1_ne : (Polynomial.X + 1 : Polynomial ℂ) ≠ 0 := by
    simpa using Polynomial.X_add_C_ne_zero (1 : ℂ)
  apply mul_left_cancel₀ hX1_ne
  rw [charpoly_fderiv_weightedChartVecField hpj r s hF_aut hξ hα hξα hF0 hF_diff, hQ]
  ring

end ChibaMain

end ChibaChartJacobian

section PainleveOneChartBenchmarks

/-- **Nontrivial Orbifold Isotropy in $\mathbb{P}_{\mathbb{C}}(2, 3)$**: in chart $j = 1$
($p_1 = 3$), there exist two distinct affine coordinate tuples $X_1 \neq X_2$ in
$\mathbb{C}^{\{i \neq 1\}}$ representing the identical orbifold point in
`WeightedChartQuotient ℂ painleveOneWeights 1` and `WeightedProjectiveSpace ℂ painleveOneWeights`.
-/
theorem exists_painleveOne_orbifold_isotropy :
    ∃ X₁ X₂ : {i : Fin 2 // i ≠ 1} → ℂ,
      X₁ ≠ X₂ ∧
        Quotient.mk (weightedChartSetoid ℂ painleveOneWeights 1) X₁ =
          Quotient.mk (weightedChartSetoid ℂ painleveOneWeights 1) X₂ ∧
        weightedChartDescend painleveOneWeights 1
            (Quotient.mk (weightedChartSetoid ℂ painleveOneWeights 1) X₁) =
          weightedChartDescend painleveOneWeights 1
            (Quotient.mk (weightedChartSetoid ℂ painleveOneWeights 1) X₂) := by
  let ω : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
  have hsqrt : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hcycl : ω ^ 2 + ω + 1 = 0 := by
    dsimp [ω]
    linear_combination (3 / 4 : ℂ) * Complex.I_sq + (1 / 4 : ℂ) * Complex.I ^ 2 * hsqrt
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hcycl
  have hω_ne_zero : ω ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hω3
    exact zero_ne_one hω3
  have hω2_ne_one : ω ^ 2 ≠ 1 := fun h2 ↦ by
    have hω_eq_one : ω = 1 := by
      calc
        ω = ω * 1 := (mul_one ω).symm
        _ = ω * ω ^ 2 := by rw [← h2]
        _ = ω ^ 3 := by ring
        _ = 1 := hω3
    rw [hω_eq_one] at hcycl
    norm_num at hcycl
  let X₁ : {i : Fin 2 // i ≠ 1} → ℂ := fun _ ↦ 1
  let X₂ : {i : Fin 2 // i ≠ 1} → ℂ := fun _ ↦ ω ^ 2
  have hrel : (weightedChartSetoid ℂ painleveOneWeights 1).r X₁ X₂ := by
    refine ⟨⟨Units.mk0 ω hω_ne_zero, by simp [hω3]⟩, fun i ↦ ?_⟩
    have hi0 : i.1 = 0 := by fin_cases i; rfl
    simp [X₁, X₂, hi0]
  refine ⟨X₁, X₂, fun h12 ↦ hω2_ne_one (congrFun h12 ⟨0, by decide⟩).symm,
    Quotient.sound hrel, congrArg _ (Quotient.sound hrel)⟩

/-- Perturbed Painlevé I local chart input $F_0(x, Z, \varepsilon) = x_1$,
$F_1(x, Z, \varepsilon) = 6 x_0^2 + Z$. -/
def painleveOneChartField : Fin 2 → (Fin 2 → ℂ) → ℂ → ℂ → ℂ :=
  ![fun x _ _ ↦ x 1, fun x Z _ ↦ 6 * x 0 ^ 2 + Z]

/-- Definitional equality for `painleveOneChartField`. -/
lemma painleveOneChartField_def :
    painleveOneChartField = ![fun x _ _ ↦ x 1, fun x Z _ ↦ 6 * x 0 ^ 2 + Z] :=
  by rfl

@[simp, grind =]
lemma painleveOneChartField_zero (x : Fin 2 → ℂ) (Z ε : ℂ) :
    painleveOneChartField 0 x Z ε = x 1 :=
  by rfl

@[simp, grind =]
lemma painleveOneChartField_one (x : Fin 2 → ℂ) (Z ε : ℂ) :
    painleveOneChartField 1 x Z ε = 6 * x 0 ^ 2 + Z :=
  by rfl

private lemma painleveOneChartField_zero_zero (i : Fin 2) (x : Fin 2 → ℂ) :
    painleveOneChartField i x 0 0 = MvPolynomial.eval x (painleveOneAut (K := ℂ) i) := by
  fin_cases i <;> simp

private lemma differentiableAt_painleveOneChartField
    (q₀ : ({i : Fin 2 // i ≠ 0} → ℂ) × ℂ × ℂ) (i : Fin 2) :
    DifferentiableAt ℂ
      (fun q : ({i : Fin 2 // i ≠ 0} → ℂ) × ℂ × ℂ ↦
        painleveOneChartField i (chartExtendOne 0 q.1) q.2.1 q.2.2) q₀ := by
  fin_cases i
  · exact (((ContinuousLinearMap.proj (R := ℂ) (⟨1, by decide⟩ : {i : Fin 2 // i ≠ 0})).comp
      (ContinuousLinearMap.fst ℂ ({i : Fin 2 // i ≠ 0} → ℂ)
        (ℂ × ℂ))).differentiableAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun q ↦ by simp))
  · exact ((differentiableAt_const (6 : ℂ)).add
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℂ ({i : Fin 2 // i ≠ 0} → ℂ)
          (ℂ × ℂ))).differentiableAt)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun q ↦ by simp))

/-- Equilibrium of the desingularized Painlevé I chart vector field in chart $j = 0$ at
$X_{*, 1} = -2$, $Z = \varepsilon = 0$. -/
theorem weightedChartVecField_painleveOne_eq_zero :
    weightedChartVecField painleveOneWeights 0 4 5 painleveOneChartField
      ((fun i : {i : Fin 2 // i ≠ 0} ↦
        painleveOneIndicial (K := ℂ) i.1 * (1 : ℂ) ^ painleveOneWeights i.1), 0, 0) = 0 :=
  weightedChartVecField_eq_zero (by simp) 4 5 isWeightedHomogeneous_painleveOneAut
    isIndicialLocus_painleveOne one_ne_zero (by simp) painleveOneChartField_zero_zero

/-- **Painlevé I Desingularized Chart Spectrum**: at the indicial chart equilibrium in chart $j = 0$
with scaling exponents $(r, s) = (4, 5)$, the Fréchet Jacobian characteristic polynomial of the
desingularized Painlevé I vector field equals $(X - 4)(X - 5)(X - 6)$. -/
theorem charpoly_fderiv_weightedChartVecField_painleveOne :
    LinearMap.charpoly
        (fderiv ℂ (weightedChartVecField painleveOneWeights 0 4 5 painleveOneChartField)
          ((fun i : {i : Fin 2 // i ≠ 0} ↦
            painleveOneIndicial (K := ℂ) i.1 *
              (1 : ℂ) ^ painleveOneWeights i.1), 0, 0)).toLinearMap =
      (Polynomial.X - 4) * (Polynomial.X - 5) * (Polynomial.X - 6) := by
  have h := charpoly_fderiv_weightedChartVecField_of_charpoly_eq
    (p := painleveOneWeights) (j := 0) (by simp) 4 5
    isWeightedHomogeneous_painleveOneAut isIndicialLocus_painleveOne
    (α := (1 : ℂ)) one_ne_zero (by simp) painleveOneChartField_zero_zero
    (differentiableAt_painleveOneChartField _)
    (charpoly_kovalevskayaMatrix_painleveOne (K := ℂ))
  simpa [map_ofNat] using h

end PainleveOneChartBenchmarks

end PaperLib.Dynamics
