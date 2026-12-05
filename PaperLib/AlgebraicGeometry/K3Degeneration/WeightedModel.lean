module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Weighted Projective Models of Degree-2 K3 Surfaces and Degenerations

Weighted projective ambient spaces, defining equations, covering involutions, Hilbert function
identities, and double-curve restrictions for hyperelliptic and unigonal degree-$2$ K3 surfaces:

- **Weighted projective spaces (`\label{def:k3deg-weighted-proj}`)**: $\mathbb{P}(1, 1, 1, 3)$ and
  $\mathbb{P}(1, 1, 1, 2, 3)$ via `AlgebraicGeometry.Proj` of weighted homogeneous submodules.
- **Hyperelliptic & unigonal models (`\label{prop:k3deg-hyperelliptic-unigonal}`)**: defining
  equations $w^2 - f_6(x_0, x_1, x_2)$ and $(f_2(x_0, x_1, x_2), z^2 - f_6(x_0, x_1, x_2, y))$,
  weighted homogeneity, and covering involutions $w \mapsto -w$, $z \mapsto -z$ with fixed-point
  characterizations when $2 \ne 0$.
- **Hilbert function identities (`\label{thm:k3deg-hilbert-identities}`)**: $h(0) = 1$,
  $h(n) = n^2 + 2$ ($n \ge 1$) matches both the hyperelliptic normal-form count and the unigonal
  sum over the plane-quadric Hilbert function $q(k) = 2k + 1$.
- **Unigonal restriction (`\label{thm:k3deg-unigonal-restriction}`)**: non-vanishing of the $y^3$
  term (equivalent to missing $[0 : 0 : 0 : 1 : 0]$), exact cubic fiber restriction, and
  separability dichotomy between smooth elliptic (Type `II.4`) and nodal rational (Type `III.4`)
  double curves, with explicit $\mathbb{Q}$-witnesses.

## Main declarations

- `weights1113`, `weights11123`, `weightedProj1113GradedSubmodule`, `weightedProj1113`,
  `weightedProj11123GradedSubmodule`, `weightedProj11123`,
  `finite_weightedProj1113GradedSubmodule`, `finite_weightedProj11123GradedSubmodule`.
- `hyperellipticPoly`, `isWeightedHomogeneous_hyperellipticPoly`, `hyperellipticInvolution`,
  `hyperellipticInvolution_involutive`, `hyperellipticInvolution_hyperellipticPoly`,
  `hyperellipticPointInvolution`, `eval_hyperellipticInvolution`,
  `hyperellipticInvolution_fixed_iff`.
- `unigonalSexticPoly`, `unigonalQuadricPoly`, `isWeightedHomogeneous_unigonalSexticPoly`,
  `isWeightedHomogeneous_unigonalQuadricPoly`, `unigonalInvolution`,
  `unigonalInvolution_involutive`, `unigonalInvolution_unigonalSexticPoly`,
  `unigonalInvolution_unigonalQuadricPoly`, `unigonalPointInvolution`,
  `eval_unigonalInvolution`, `unigonalInvolution_fixed_iff`.
- `k3DegreeTwoHilbert`, `quadricHilbert`, `quadricHilbert_eq_choose_sub`,
  `hyperelliptic_hilbert_identity`, `sum_quadricHilbert_eq_choose`, `unigonal_hilbert_identity`.
- `IsNonDegenerateUnigonal`, `isNonDegenerateUnigonal_iff_eval_ne_zero`,
  `eval_unigonalSexticPoly_vertex`, `restrictUnigonalAtPoint`, `natDegree_restrictUnigonalAtPoint`,
  `leadingCoeff_restrictUnigonalAtPoint`, `cubic_separable_iff_card_roots_toFinset_eq_three`,
  `cubic_not_separable_iff_exists_sq_dvd`, `restrictUnigonalAtPoint_separable_iff_three_roots`,
  `restrictUnigonalAtPoint_not_separable_iff_repeated_root`,
  `exists_isNonDegenerateUnigonal_and_not_rat`, `exists_unigonal_smooth_and_nodal_witnesses_rat`.
-/

@[expose] public section

namespace AlgebraicGeometry.K3Degeneration

universe u

section WeightedProjectiveSpaces

/-- Weight vector `(1, 1, 1, 3)` defining the weighted projective space `ℙ(1, 1, 1, 3)`. -/
def weights1113 : Fin 4 → ℕ := ![1, 1, 1, 3]

theorem weights1113_def : weights1113 = ![1, 1, 1, 3] := rfl

@[simp, grind =] theorem weights1113_zero : weights1113 0 = 1 := rfl

@[simp, grind =] theorem weights1113_one : weights1113 1 = 1 := rfl

@[simp, grind =] theorem weights1113_two : weights1113 2 = 1 := rfl

@[simp, grind =] theorem weights1113_three : weights1113 3 = 3 := rfl

/-- Every coordinate weight of `ℙ(1, 1, 1, 3)` is nonzero. -/
theorem weights1113_ne_zero (i : Fin 4) : weights1113 i ≠ 0 := by fin_cases i <;> decide

/-- Explicit evaluation of `Finsupp.weight weights1113` on `e : Fin 4 →₀ ℕ`. -/
theorem weight_weights1113 (e : Fin 4 →₀ ℕ) :
    Finsupp.weight weights1113 e = e 0 + e 1 + e 2 + 3 * e 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Fin.sum_univ_four, smul_eq_mul, weights1113_zero, weights1113_one,
    weights1113_two, weights1113_three, mul_one]; ring

/-- Weight vector `(1, 1, 1, 2, 3)` defining the weighted projective space `ℙ(1, 1, 1, 2, 3)`. -/
def weights11123 : Fin 5 → ℕ := ![1, 1, 1, 2, 3]

theorem weights11123_def : weights11123 = ![1, 1, 1, 2, 3] := rfl

@[simp, grind =] theorem weights11123_zero : weights11123 0 = 1 := rfl

@[simp, grind =] theorem weights11123_one : weights11123 1 = 1 := rfl

@[simp, grind =] theorem weights11123_two : weights11123 2 = 1 := rfl

@[simp, grind =] theorem weights11123_three : weights11123 3 = 2 := rfl

@[simp, grind =] theorem weights11123_four : weights11123 4 = 3 := rfl

/-- Every coordinate weight of `ℙ(1, 1, 1, 2, 3)` is nonzero. -/
theorem weights11123_ne_zero (i : Fin 5) : weights11123 i ≠ 0 := by fin_cases i <;> decide

/-- Explicit evaluation of `Finsupp.weight weights11123` on `e : Fin 5 →₀ ℕ`. -/
theorem weight_weights11123 (e : Fin 5 →₀ ℕ) :
    Finsupp.weight weights11123 e = e 0 + e 1 + e 2 + 2 * e 3 + 3 * e 4 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Fin.sum_univ_five, smul_eq_mul, weights11123_zero, weights11123_one,
    weights11123_two, weights11123_three, weights11123_four, mul_one]; ring

section ProjSchemes

variable (R : Type u) [CommRing R]

/-- Degree-`d` weighted homogeneous piece of the coordinate ring of `ℙ(1, 1, 1, 3)`. -/
def weightedProj1113GradedSubmodule (d : ℕ) : Submodule R (MvPolynomial (Fin 4) R) :=
  MvPolynomial.weightedHomogeneousSubmodule R weights1113 d

theorem weightedProj1113GradedSubmodule_def (d : ℕ) :
    weightedProj1113GradedSubmodule R d =
      MvPolynomial.weightedHomogeneousSubmodule R weights1113 d := rfl

/-- The `(1, 1, 1, 3)`-weighted grading equips `R[x₀, x₁, x₂, w]` with a `GradedAlgebra`. -/
noncomputable instance instGradedAlgebraWeightedProj1113 :
    GradedAlgebra (weightedProj1113GradedSubmodule R) :=
  MvPolynomial.weightedGradedAlgebra R weights1113

/-- Every graded piece of `ℙ(1, 1, 1, 3)` is a finitely generated `R`-module. -/
theorem finite_weightedProj1113GradedSubmodule (d : ℕ) :
    Module.Finite R (weightedProj1113GradedSubmodule R d) :=
  Module.Finite.iff_fg.mpr
    (MvPolynomial.weightedHomogeneousSubmodule_fg R weights1113 weights1113_ne_zero d)

/-- The weighted projective space `ℙ(1, 1, 1, 3) = Proj R[x₀, x₁, x₂, w]`. -/
noncomputable def weightedProj1113 : Scheme.{u} :=
  AlgebraicGeometry.Proj (weightedProj1113GradedSubmodule R)

theorem weightedProj1113_def :
    weightedProj1113 R = AlgebraicGeometry.Proj (weightedProj1113GradedSubmodule R) := rfl

/-- Degree-`d` weighted homogeneous piece of the coordinate ring of `ℙ(1, 1, 1, 2, 3)`. -/
def weightedProj11123GradedSubmodule (d : ℕ) : Submodule R (MvPolynomial (Fin 5) R) :=
  MvPolynomial.weightedHomogeneousSubmodule R weights11123 d

theorem weightedProj11123GradedSubmodule_def (d : ℕ) :
    weightedProj11123GradedSubmodule R d =
      MvPolynomial.weightedHomogeneousSubmodule R weights11123 d := rfl

/-- The `(1, 1, 1, 2, 3)`-weighted grading equips `R[x₀, x₁, x₂, y, z]` with a `GradedAlgebra`. -/
noncomputable instance instGradedAlgebraWeightedProj11123 :
    GradedAlgebra (weightedProj11123GradedSubmodule R) :=
  MvPolynomial.weightedGradedAlgebra R weights11123

/-- Every graded piece of `ℙ(1, 1, 1, 2, 3)` is a finitely generated `R`-module. -/
theorem finite_weightedProj11123GradedSubmodule (d : ℕ) :
    Module.Finite R (weightedProj11123GradedSubmodule R d) :=
  Module.Finite.iff_fg.mpr
    (MvPolynomial.weightedHomogeneousSubmodule_fg R weights11123 weights11123_ne_zero d)

/-- The weighted projective space `ℙ(1, 1, 1, 2, 3) = Proj R[x₀, x₁, x₂, y, z]`. -/
noncomputable def weightedProj11123 : Scheme.{u} :=
  AlgebraicGeometry.Proj (weightedProj11123GradedSubmodule R)

theorem weightedProj11123_def :
    weightedProj11123 R = AlgebraicGeometry.Proj (weightedProj11123GradedSubmodule R) := rfl

end ProjSchemes

@[simp, grind =] theorem mem_weightedProj1113GradedSubmodule_iff {R : Type u} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 4) R} :
    p ∈ weightedProj1113GradedSubmodule R d ↔ p.IsWeightedHomogeneous weights1113 d := Iff.rfl

@[simp, grind =] theorem mem_weightedProj11123GradedSubmodule_iff {R : Type u} [CommRing R]
    {d : ℕ} {p : MvPolynomial (Fin 5) R} :
    p ∈ weightedProj11123GradedSubmodule R d ↔ p.IsWeightedHomogeneous weights11123 d := Iff.rfl

end WeightedProjectiveSpaces

section EquationsAndInvolutions

open MvPolynomial

private lemma isWeightedHomogeneous_rename {R : Type*} [CommSemiring R] {σ τ : Type*}
    {w₁ : σ → ℕ} {w₂ : τ → ℕ} {f : σ → τ} (hw : ∀ i, w₂ (f i) = w₁ i)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsWeightedHomogeneous w₁ d) :
    (rename f p).IsWeightedHomogeneous w₂ d := by
  classical
  rw [p.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum p.support _ d fun s hs ↦ ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial w₂ _ _ ?_
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun i ↦ zero_smul ℕ (w₂ i))
    (fun i _ _ ↦ add_smul _ _ (w₂ i))]
  have hwt : s.sum (fun i n ↦ n • w₂ (f i)) = Finsupp.weight w₁ s := by
    rw [Finsupp.weight_apply]; exact Finsupp.sum_congr fun i _ ↦ by rw [hw i]
  rw [hwt]; exact hp (mem_support_iff.mp hs)

private lemma isWeightedHomogeneous_aeval_scale {R : Type*} [CommRing R] {σ : Type*}
    {w : σ → ℕ} (s : σ → R) {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsWeightedHomogeneous w d) :
    (aeval (fun i ↦ C (s i) * X i) p).IsWeightedHomogeneous w d := by
  classical
  rw [p.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum p.support _ d fun e he ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  have hprod : (e.prod fun i k ↦ (C (s i) * X i) ^ k) =
      C (e.prod fun i k ↦ s i ^ k) * monomial e 1 := by
    simp only [monomial_eq, map_one, one_mul, Finsupp.prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, map_pow]
  rw [hprod, ← mul_assoc, ← C_mul, C_mul_monomial, mul_one]
  exact isWeightedHomogeneous_monomial w e _ (hp (mem_support_iff.mp he))

private lemma fixed_point_last_neg_iff {R : Type*} [Ring R] [NoZeroDivisors R] {n : ℕ}
    (h2 : (2 : R) ≠ 0) (p : Fin (n + 1) → R) :
    (fun i ↦ if i = Fin.last n then -p (Fin.last n) else p i) = p ↔ p (Fin.last n) = 0 := by
  constructor
  · intro h
    have hl : -p (Fin.last n) = p (Fin.last n) := by simpa using congrFun h (Fin.last n)
    have hmul : (2 : R) * p (Fin.last n) = 0 := by
      rw [two_mul]; conv_lhs => arg 1; rw [← hl]
      exact neg_add_cancel _
    exact (mul_eq_zero.mp hmul).resolve_left h2
  · intro hl; funext i; split_ifs with hi
    · subst hi; simp [hl]
    · rfl

section Involutions

variable (R : Type*) [CommRing R]

/-- The hyperelliptic covering involution on `R[x₀, x₁, x₂, w]`, fixing `x₀, x₁, x₂` and sending
`w ↦ -w`. -/
noncomputable def hyperellipticInvolution : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R :=
  AlgEquiv.ofAlgHom
    (aeval fun i : Fin 4 ↦ if i = 3 then -X 3 else X i)
    (aeval fun i : Fin 4 ↦ if i = 3 then -X 3 else X i)
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

/-- Definitional unfolding of `hyperellipticInvolution` on polynomials. -/
theorem hyperellipticInvolution_def (p : MvPolynomial (Fin 4) R) :
    hyperellipticInvolution R p = aeval (fun i : Fin 4 ↦ if i = 3 then -X 3 else X i) p := rfl

@[simp] theorem hyperellipticInvolution_symm :
    (hyperellipticInvolution R).symm = hyperellipticInvolution R := rfl

@[simp] theorem hyperellipticInvolution_X (i : Fin 4) :
    hyperellipticInvolution R (X i) = if i = 3 then -X 3 else X i := by
  simp [hyperellipticInvolution]

theorem hyperellipticInvolution_X_castSucc (i : Fin 3) :
    hyperellipticInvolution R (X i.castSucc) = X i.castSucc := by
  have hne : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i; simp [hne]

/-- The hyperelliptic involution is involutive: `ι (ι p) = p`. -/
theorem hyperellipticInvolution_involutive : Function.Involutive (hyperellipticInvolution R) :=
  (hyperellipticInvolution R).symm_apply_apply

/-- The unigonal covering involution on `R[x₀, x₁, x₂, y, z]`, fixing `x₀, x₁, x₂, y` and sending
`z ↦ -z`. -/
noncomputable def unigonalInvolution : MvPolynomial (Fin 5) R ≃ₐ[R] MvPolynomial (Fin 5) R :=
  AlgEquiv.ofAlgHom
    (aeval fun i : Fin 5 ↦ if i = 4 then -X 4 else X i)
    (aeval fun i : Fin 5 ↦ if i = 4 then -X 4 else X i)
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

/-- Definitional unfolding of `unigonalInvolution` on polynomials. -/
theorem unigonalInvolution_def (p : MvPolynomial (Fin 5) R) :
    unigonalInvolution R p = aeval (fun i : Fin 5 ↦ if i = 4 then -X 4 else X i) p := rfl

@[simp] theorem unigonalInvolution_symm :
    (unigonalInvolution R).symm = unigonalInvolution R := rfl

@[simp] theorem unigonalInvolution_X (i : Fin 5) :
    unigonalInvolution R (X i) = if i = 4 then -X 4 else X i := by simp [unigonalInvolution]

theorem unigonalInvolution_X_castSucc (i : Fin 4) :
    unigonalInvolution R (X i.castSucc) = X i.castSucc := by
  have hne : i.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last i; simp [hne]

/-- The unigonal involution is involutive: `ι (ι p) = p`. -/
theorem unigonalInvolution_involutive : Function.Involutive (unigonalInvolution R) :=
  (unigonalInvolution R).symm_apply_apply

end Involutions

section CommRingModels

variable {R : Type*} [CommRing R]

/-- The hyperelliptic degree-`2` K3 defining polynomial `w² - f₆(x₀, x₁, x₂)`. -/
noncomputable def hyperellipticPoly (f₆ : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 4) R :=
  X 3 ^ 2 - rename Fin.castSucc f₆

theorem hyperellipticPoly_def (f₆ : MvPolynomial (Fin 3) R) :
    hyperellipticPoly f₆ = X 3 ^ 2 - rename Fin.castSucc f₆ := rfl

/-- If `f₆` is homogeneous of degree `6`, then `hyperellipticPoly f₆` has `weights1113`-degree
`6`. -/
theorem isWeightedHomogeneous_hyperellipticPoly {f₆ : MvPolynomial (Fin 3) R}
    (hf₆ : f₆.IsHomogeneous 6) : (hyperellipticPoly f₆).IsWeightedHomogeneous weights1113 6 := by
  have hX3 : (X (3 : Fin 4) ^ 2 : MvPolynomial (Fin 4) R).IsWeightedHomogeneous weights1113 6 := by
    simpa [weights1113_three] using (isWeightedHomogeneous_X R weights1113 3).pow 2
  exact hX3.sub (isWeightedHomogeneous_rename (w₁ := 1) (fun i ↦ by fin_cases i <;> rfl) hf₆)

@[simp] theorem hyperellipticInvolution_apply_apply (p : MvPolynomial (Fin 4) R) :
    hyperellipticInvolution R (hyperellipticInvolution R p) = p :=
  hyperellipticInvolution_involutive R p

/-- The hyperelliptic involution fixes every polynomial pulled back from `R[x₀, x₁, x₂]`. -/
theorem hyperellipticInvolution_rename_castSucc (f : MvPolynomial (Fin 3) R) :
    hyperellipticInvolution R (rename Fin.castSucc f) = rename Fin.castSucc f :=
  AlgHom.congr_fun
    (show (hyperellipticInvolution R).toAlgHom.comp (rename Fin.castSucc) = rename Fin.castSucc
      from algHom_ext fun i ↦ by simpa using hyperellipticInvolution_X_castSucc R i) f

/-- The hyperelliptic involution leaves `hyperellipticPoly f₆` invariant. -/
theorem hyperellipticInvolution_hyperellipticPoly (f₆ : MvPolynomial (Fin 3) R) :
    hyperellipticInvolution R (hyperellipticPoly f₆) = hyperellipticPoly f₆ := by
  rw [hyperellipticPoly_def, map_sub, map_pow, hyperellipticInvolution_X, ite_eq_left rfl,
    neg_sq, hyperellipticInvolution_rename_castSucc]

/-- The hyperelliptic involution preserves the `(1, 1, 1, 3)`-weighted grading. -/
theorem isWeightedHomogeneous_hyperellipticInvolution {p : MvPolynomial (Fin 4) R} {d : ℕ}
    (hp : p.IsWeightedHomogeneous weights1113 d) :
    (hyperellipticInvolution R p).IsWeightedHomogeneous weights1113 d := by
  have heq : (hyperellipticInvolution R).toAlgHom =
      aeval (fun i : Fin 4 ↦ C (if i = 3 then (-1 : R) else 1) * X i) :=
    algHom_ext fun i ↦ by fin_cases i <;> simp
  change ((hyperellipticInvolution R).toAlgHom p).IsWeightedHomogeneous weights1113 d
  rw [heq]; exact isWeightedHomogeneous_aeval_scale _ hp

/-- The unigonal sextic defining polynomial `z² - f₆(x₀, x₁, x₂, y)`. -/
noncomputable def unigonalSexticPoly (f₆ : MvPolynomial (Fin 4) R) : MvPolynomial (Fin 5) R :=
  X 4 ^ 2 - rename Fin.castSucc f₆

theorem unigonalSexticPoly_def (f₆ : MvPolynomial (Fin 4) R) :
    unigonalSexticPoly f₆ = X 4 ^ 2 - rename Fin.castSucc f₆ := rfl

/-- The unigonal quadric defining polynomial `f₂(x₀, x₁, x₂)` embedded in `R[x₀, x₁, x₂, y, z]`. -/
noncomputable def unigonalQuadricPoly (f₂ : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 5) R :=
  rename (Fin.castSucc ∘ Fin.castSucc) f₂

theorem unigonalQuadricPoly_def (f₂ : MvPolynomial (Fin 3) R) :
    unigonalQuadricPoly f₂ = rename (Fin.castSucc ∘ Fin.castSucc) f₂ := rfl

/-- If `f₆` has weighted degree `6` for `(1, 1, 1, 2)`, then `unigonalSexticPoly f₆` has
`weights11123`-degree `6`. -/
theorem isWeightedHomogeneous_unigonalSexticPoly {f₆ : MvPolynomial (Fin 4) R}
    (hf₆ : f₆.IsWeightedHomogeneous ![1, 1, 1, 2] 6) :
    (unigonalSexticPoly f₆).IsWeightedHomogeneous weights11123 6 := by
  have hX4 : (X (4 : Fin 5) ^ 2 : MvPolynomial (Fin 5) R).IsWeightedHomogeneous weights11123 6 := by
    simpa [weights11123_four] using (isWeightedHomogeneous_X R weights11123 4).pow 2
  exact hX4.sub
    (isWeightedHomogeneous_rename (w₁ := ![1, 1, 1, 2]) (fun i ↦ by fin_cases i <;> rfl) hf₆)

/-- If `f₂` is homogeneous of degree `2`, then `unigonalQuadricPoly f₂` has `weights11123`-degree
`2`. -/
theorem isWeightedHomogeneous_unigonalQuadricPoly {f₂ : MvPolynomial (Fin 3) R}
    (hf₂ : f₂.IsHomogeneous 2) :
    (unigonalQuadricPoly f₂).IsWeightedHomogeneous weights11123 2 :=
  isWeightedHomogeneous_rename (w₁ := 1) (fun i ↦ by fin_cases i <;> rfl) hf₂

@[simp] theorem unigonalInvolution_apply_apply (p : MvPolynomial (Fin 5) R) :
    unigonalInvolution R (unigonalInvolution R p) = p := unigonalInvolution_involutive R p

/-- The unigonal involution fixes every polynomial pulled back from `R[x₀, x₁, x₂, y]`. -/
theorem unigonalInvolution_rename_castSucc (f : MvPolynomial (Fin 4) R) :
    unigonalInvolution R (rename Fin.castSucc f) = rename Fin.castSucc f :=
  AlgHom.congr_fun
    (show (unigonalInvolution R).toAlgHom.comp (rename Fin.castSucc) = rename Fin.castSucc
      from algHom_ext fun i ↦ by simpa using unigonalInvolution_X_castSucc R i) f

/-- The unigonal involution leaves `unigonalSexticPoly f₆` invariant. -/
theorem unigonalInvolution_unigonalSexticPoly (f₆ : MvPolynomial (Fin 4) R) :
    unigonalInvolution R (unigonalSexticPoly f₆) = unigonalSexticPoly f₆ := by
  rw [unigonalSexticPoly_def, map_sub, map_pow, unigonalInvolution_X, ite_eq_left rfl,
    neg_sq, unigonalInvolution_rename_castSucc]

/-- The unigonal involution leaves `unigonalQuadricPoly f₂` invariant. -/
theorem unigonalInvolution_unigonalQuadricPoly (f₂ : MvPolynomial (Fin 3) R) :
    unigonalInvolution R (unigonalQuadricPoly f₂) = unigonalQuadricPoly f₂ := by
  rw [unigonalQuadricPoly_def, ← rename_rename, unigonalInvolution_rename_castSucc]

/-- The unigonal involution preserves the `(1, 1, 1, 2, 3)`-weighted grading. -/
theorem isWeightedHomogeneous_unigonalInvolution {p : MvPolynomial (Fin 5) R} {d : ℕ}
    (hp : p.IsWeightedHomogeneous weights11123 d) :
    (unigonalInvolution R p).IsWeightedHomogeneous weights11123 d := by
  have heq : (unigonalInvolution R).toAlgHom =
      aeval (fun i : Fin 5 ↦ C (if i = 4 then (-1 : R) else 1) * X i) :=
    algHom_ext fun i ↦ by fin_cases i <;> simp
  change ((unigonalInvolution R).toAlgHom p).IsWeightedHomogeneous weights11123 d
  rw [heq]; exact isWeightedHomogeneous_aeval_scale _ hp

end CommRingModels

/-- Pointwise coordinate action `(p₀, p₁, p₂, p₃) ↦ (p₀, p₁, p₂, -p₃)`. -/
def hyperellipticPointInvolution {R : Type*} [Ring R] (p : Fin 4 → R) : Fin 4 → R :=
  fun i ↦ if i = 3 then -p 3 else p i

theorem hyperellipticPointInvolution_def {R : Type*} [Ring R] (p : Fin 4 → R) :
    hyperellipticPointInvolution p = fun i ↦ if i = 3 then -p 3 else p i := rfl

@[simp, grind =] theorem hyperellipticPointInvolution_apply {R : Type*} [Ring R]
    (p : Fin 4 → R) (i : Fin 4) :
    hyperellipticPointInvolution p i = if i = 3 then -p 3 else p i := rfl

/-- Evaluating `hyperellipticInvolution R f` at `p` equals evaluating `f` at
`hyperellipticPointInvolution p`. -/
theorem eval_hyperellipticInvolution {R : Type*} [CommRing R] (p : Fin 4 → R)
    (f : MvPolynomial (Fin 4) R) :
    eval p (hyperellipticInvolution R f) = eval (hyperellipticPointInvolution p) f := by
  have hcomp : (aeval p).comp (hyperellipticInvolution R).toAlgHom =
      aeval (hyperellipticPointInvolution p) :=
    algHom_ext fun i ↦ by fin_cases i <;> simp [hyperellipticPointInvolution]
  simpa using AlgHom.congr_fun hcomp f

/-- When `2 ≠ 0` in a ring without zero divisors, the fixed points of `hyperellipticPointInvolution`
are precisely those with `p 3 = 0`. -/
theorem hyperellipticInvolution_fixed_iff {R : Type*} [Ring R] [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) (p : Fin 4 → R) :
    hyperellipticPointInvolution p = p ↔ p 3 = 0 := fixed_point_last_neg_iff h2 p

/-- Pointwise coordinate action `(p₀, p₁, p₂, p₃, p₄) ↦ (p₀, p₁, p₂, p₃, -p₄)`. -/
def unigonalPointInvolution {R : Type*} [Ring R] (p : Fin 5 → R) : Fin 5 → R :=
  fun i ↦ if i = 4 then -p 4 else p i

theorem unigonalPointInvolution_def {R : Type*} [Ring R] (p : Fin 5 → R) :
    unigonalPointInvolution p = fun i ↦ if i = 4 then -p 4 else p i := rfl

@[simp, grind =] theorem unigonalPointInvolution_apply {R : Type*} [Ring R]
    (p : Fin 5 → R) (i : Fin 5) :
    unigonalPointInvolution p i = if i = 4 then -p 4 else p i := rfl

/-- Evaluating `unigonalInvolution R f` at `p` equals evaluating `f` at
`unigonalPointInvolution p`. -/
theorem eval_unigonalInvolution {R : Type*} [CommRing R] (p : Fin 5 → R)
    (f : MvPolynomial (Fin 5) R) :
    eval p (unigonalInvolution R f) = eval (unigonalPointInvolution p) f := by
  have hcomp : (aeval p).comp (unigonalInvolution R).toAlgHom =
      aeval (unigonalPointInvolution p) :=
    algHom_ext fun i ↦ by fin_cases i <;> simp [unigonalPointInvolution]
  simpa using AlgHom.congr_fun hcomp f

/-- When `2 ≠ 0` in a ring without zero divisors, the fixed points of `unigonalPointInvolution`
are precisely those with `p 4 = 0`. -/
theorem unigonalInvolution_fixed_iff {R : Type*} [Ring R] [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) (p : Fin 5 → R) :
    unigonalPointInvolution p = p ↔ p 4 = 0 := fixed_point_last_neg_iff h2 p

end EquationsAndInvolutions

section HilbertFunction

private lemma choose_add_one_two (n : ℕ) : Nat.choose (n + 1) 2 = n + Nat.choose n 2 := by
  simpa [Nat.choose_one_right] using Nat.choose_succ_succ n 1

private lemma hyperelliptic_hilbert_add_three (m : ℕ) :
    Nat.choose (m + 5) 2 + Nat.choose (m + 2) 2 = (m + 3) ^ 2 + 2 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h1 : Nat.choose (k + 1 + 5) 2 = k + 5 + Nat.choose (k + 5) 2 := by
      simpa [show k + 1 + 5 = (k + 5) + 1 by omega] using choose_add_one_two (k + 5)
    have h2 : Nat.choose (k + 1 + 2) 2 = k + 2 + Nat.choose (k + 2) 2 := by
      simpa [show k + 1 + 2 = (k + 2) + 1 by omega] using choose_add_one_two (k + 2)
    have hsq : (k + 1 + 3) ^ 2 = (k + 3) ^ 2 + (2 * k + 7) := by ring
    omega

/-- The Hilbert function `h⁰(X, L^{⊗ n})` of a degree-`2` polarized K3 surface `(X, L)`:
`1` at `n = 0` and `n² + 2` for `n ≥ 1`. -/
def k3DegreeTwoHilbert (n : ℕ) : ℕ := if n = 0 then 1 else n ^ 2 + 2

theorem k3DegreeTwoHilbert_def (n : ℕ) :
    k3DegreeTwoHilbert n = if n = 0 then 1 else n ^ 2 + 2 := rfl

@[simp, grind =] theorem k3DegreeTwoHilbert_zero : k3DegreeTwoHilbert 0 = 1 := rfl

@[simp, grind =] theorem k3DegreeTwoHilbert_of_pos {n : ℕ} (hn : 0 < n) :
    k3DegreeTwoHilbert n = n ^ 2 + 2 := ite_eq_right (Nat.ne_of_gt hn)

theorem k3DegreeTwoHilbert_one : k3DegreeTwoHilbert 1 = 3 := rfl

theorem k3DegreeTwoHilbert_two : k3DegreeTwoHilbert 2 = 6 := rfl

theorem k3DegreeTwoHilbert_three : k3DegreeTwoHilbert 3 = 11 := rfl

/-- **Hyperelliptic Graded Dimension Identity**: for every `n : ℕ`, the weighted degree-`n`
normal-form monomial count in `K[x₀, x₁, x₂, w] / (w² - f₆)` equals `k3DegreeTwoHilbert n`. -/
theorem hyperelliptic_hilbert_identity (n : ℕ) :
    Nat.choose (n + 2) 2 + (if 3 ≤ n then Nat.choose (n - 1) 2 else 0) = k3DegreeTwoHilbert n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | m + 3 =>
    simp only [show 3 ≤ m + 3 by omega, ↓reduceIte, show m + 3 - 1 = m + 2 by omega,
      k3DegreeTwoHilbert_of_pos (Nat.succ_pos _)]
    exact hyperelliptic_hilbert_add_three m

/-- The Hilbert function `2n + 1` of a plane quadric `K[x₀, x₁, x₂] / (f₂)`. -/
def quadricHilbert (n : ℕ) : ℕ := 2 * n + 1

theorem quadricHilbert_def (n : ℕ) : quadricHilbert n = 2 * n + 1 := rfl

/-- The Hilbert function of a plane quadric equals `choose (n + 2) 2 - choose n 2`. -/
theorem quadricHilbert_eq_choose_sub (n : ℕ) :
    quadricHilbert n = Nat.choose (n + 2) 2 - Nat.choose n 2 := by
  rw [quadricHilbert_def, show n + 2 = (n + 1) + 1 from rfl, choose_add_one_two (n + 1),
    choose_add_one_two n]; omega

/-- Summing the plane-quadric Hilbert function over powers of the weight-`2` variable `y`
recovers `choose (n + 2) 2`. -/
theorem sum_quadricHilbert_eq_choose (n : ℕ) :
    (∑ j ∈ Finset.range (n / 2 + 1), quadricHilbert (n - 2 * j)) = Nat.choose (n + 2) 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      rw [show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega, Finset.sum_range_succ']
      have hshift :
          (∑ j ∈ Finset.range (m / 2 + 1), quadricHilbert (m + 2 - 2 * (j + 1))) =
            ∑ j ∈ Finset.range (m / 2 + 1), quadricHilbert (m - 2 * j) :=
        Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
      rw [hshift, ih m (by omega)]
      have hq : quadricHilbert (m + 2 - 2 * 0) = 2 * m + 5 := by rw [quadricHilbert_def]; omega
      have h1 : Nat.choose (m + 2 + 2) 2 = m + 3 + Nat.choose (m + 3) 2 := by
        simpa [show m + 2 + 2 = (m + 3) + 1 by omega] using choose_add_one_two (m + 3)
      have h2 : Nat.choose (m + 3) 2 = m + 2 + Nat.choose (m + 2) 2 := choose_add_one_two (m + 2)
      omega

/-- **Unigonal Graded Dimension Identity**: for every `n : ℕ`, the weighted degree-`n`
normal-form dimension of `K[x₀, x₁, x₂, y, z] / (f₂, z² - f₆)` equals `k3DegreeTwoHilbert n`. -/
theorem unigonal_hilbert_identity (n : ℕ) :
    (∑ j ∈ Finset.range (n / 2 + 1), quadricHilbert (n - 2 * j)) +
      (if 3 ≤ n then ∑ j ∈ Finset.range ((n - 3) / 2 + 1), quadricHilbert (n - 3 - 2 * j)
      else 0) = k3DegreeTwoHilbert n := by
  rw [sum_quadricHilbert_eq_choose n]
  by_cases h3 : 3 ≤ n
  · rw [ite_eq_left h3, sum_quadricHilbert_eq_choose (n - 3), show n - 3 + 2 = n - 1 by omega]
    simpa [h3] using hyperelliptic_hilbert_identity n
  · rw [ite_eq_right h3]; simpa [h3] using hyperelliptic_hilbert_identity n

end HilbertFunction

section UnigonalRestriction

private lemma weight_1112 (e : Fin 4 →₀ ℕ) :
    Finsupp.weight (![1, 1, 1, 2] : Fin 4 → ℕ) e = e 0 + e 1 + e 2 + 2 * e 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Fin.sum_univ_four, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_one]; ring

private lemma eq_single_three_three_of_weight_six {d : Fin 4 →₀ ℕ}
    (hw : d 0 + d 1 + d 2 + 2 * d 3 = 6) (h0 : d 0 = 0) (h1 : d 1 = 0) (h2 : d 2 = 0) :
    d = Finsupp.single 3 3 := by
  ext i; fin_cases i
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · have h3 : d 3 = 3 := by omega
    simpa [Finsupp.single_apply] using h3

section SemiringRestriction

variable {R : Type*} [CommSemiring R]

/-- Non-degeneracy of a unigonal sextic `f₆ ∈ R[x₀, x₁, x₂, y]`: the coefficient of `y³` is
nonzero, ensuring the surface misses `[0 : 0 : 0 : 1 : 0]` in `ℙ(1, 1, 1, 2, 3)`. -/
def IsNonDegenerateUnigonal (f₆ : MvPolynomial (Fin 4) R) : Prop :=
  f₆.coeff (Finsupp.single 3 3) ≠ 0

theorem isNonDegenerateUnigonal_def (f₆ : MvPolynomial (Fin 4) R) :
    IsNonDegenerateUnigonal f₆ = (f₆.coeff (Finsupp.single 3 3) ≠ 0) := rfl

@[simp, grind =] theorem isNonDegenerateUnigonal_iff (f₆ : MvPolynomial (Fin 4) R) :
    IsNonDegenerateUnigonal f₆ ↔ f₆.coeff (Finsupp.single 3 3) ≠ 0 := Iff.rfl

/-- Restricting a unigonal sextic `f₆ ∈ R[x₀, x₁, x₂, y]` to the fiber over `p : Fin 3 → R`
by substituting `xᵢ ↦ p i` and `y ↦ X`. -/
noncomputable def restrictUnigonalAtPoint (p : Fin 3 → R) (f₆ : MvPolynomial (Fin 4) R) :
    Polynomial R :=
  MvPolynomial.aeval (Fin.lastCases Polynomial.X (fun i ↦ Polynomial.C (p i))) f₆

theorem restrictUnigonalAtPoint_def (p : Fin 3 → R) (f₆ : MvPolynomial (Fin 4) R) :
    restrictUnigonalAtPoint p f₆ =
      MvPolynomial.aeval (Fin.lastCases Polynomial.X (fun i ↦ Polynomial.C (p i))) f₆ := rfl

@[simp] theorem restrictUnigonalAtPoint_C (p : Fin 3 → R) (c : R) :
    restrictUnigonalAtPoint p (MvPolynomial.C c) = Polynomial.C c := by
  simp [restrictUnigonalAtPoint_def]

@[simp] theorem restrictUnigonalAtPoint_X_castSucc (p : Fin 3 → R) (i : Fin 3) :
    restrictUnigonalAtPoint p (MvPolynomial.X i.castSucc) = Polynomial.C (p i) := by
  simp [restrictUnigonalAtPoint_def]

@[simp] theorem restrictUnigonalAtPoint_X_three (p : Fin 3 → R) :
    restrictUnigonalAtPoint p (MvPolynomial.X 3) = Polynomial.X := by
  rw [restrictUnigonalAtPoint_def, MvPolynomial.aeval_X]; exact Fin.lastCases_last

@[simp] theorem restrictUnigonalAtPoint_mul (p : Fin 3 → R) (f g : MvPolynomial (Fin 4) R) :
    restrictUnigonalAtPoint p (f * g) =
      restrictUnigonalAtPoint p f * restrictUnigonalAtPoint p g := map_mul _ f g

@[simp] theorem restrictUnigonalAtPoint_pow (p : Fin 3 → R) (f : MvPolynomial (Fin 4) R) (n : ℕ) :
    restrictUnigonalAtPoint p (f ^ n) = restrictUnigonalAtPoint p f ^ n := map_pow _ f n

private lemma restrictUnigonalAtPoint_monomial (p : Fin 3 → R) (d : Fin 4 →₀ ℕ) (a : R) :
    restrictUnigonalAtPoint p (MvPolynomial.monomial d a) =
      Polynomial.C (a * p 0 ^ d 0 * p 1 ^ d 1 * p 2 ^ d 2) * Polynomial.X ^ d 3 := by
  rw [restrictUnigonalAtPoint_def, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]
  have h0 : Fin.lastCases (Polynomial.X : Polynomial R) (fun i ↦ Polynomial.C (p i)) 0 =
      Polynomial.C (p 0) := Fin.lastCases_castSucc (0 : Fin 3)
  have h1 : Fin.lastCases (Polynomial.X : Polynomial R) (fun i ↦ Polynomial.C (p i)) 1 =
      Polynomial.C (p 1) := Fin.lastCases_castSucc (1 : Fin 3)
  have h2 : Fin.lastCases (Polynomial.X : Polynomial R) (fun i ↦ Polynomial.C (p i)) 2 =
      Polynomial.C (p 2) := Fin.lastCases_castSucc (2 : Fin 3)
  have h3 : Fin.lastCases (Polynomial.X : Polynomial R) (fun i ↦ Polynomial.C (p i)) 3 =
      Polynomial.X := Fin.lastCases_last
  rw [h0, h1, h2, h3, Polynomial.algebraMap_eq]; simp only [← map_pow, ← map_mul, ← mul_assoc]

/-- Evaluating a `(1, 1, 1, 2)`-weighted degree-`6` polynomial `f₆` at `(0, 0, 0, 1)` extracts
the coefficient of `y³`. -/
theorem eval_zero_zero_zero_one_eq_coeff {f₆ : MvPolynomial (Fin 4) R}
    (hf₆ : f₆.IsWeightedHomogeneous ![1, 1, 1, 2] 6) :
    MvPolynomial.eval (![0, 0, 0, 1] : Fin 4 → R) f₆ = f₆.coeff (Finsupp.single 3 3) := by
  classical
  conv_lhs => rw [f₆.as_sum]
  rw [map_sum]
  have hterm : ∀ d ∈ f₆.support,
      MvPolynomial.eval (![0, 0, 0, 1] : Fin 4 → R) (MvPolynomial.monomial d (f₆.coeff d)) =
        if d = Finsupp.single 3 3 then f₆.coeff d else 0 := by
    intro d hd
    have hw : d 0 + d 1 + d 2 + 2 * d 3 = 6 := by
      rw [← weight_1112]; exact hf₆ (MvPolynomial.mem_support_iff.mp hd)
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
    split_ifs with hdeq
    · subst hdeq; simp
    · have hnz : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 := by
        by_contra h; push Not at h
        exact hdeq (eq_single_three_three_of_weight_six hw h.1 h.2.1 h.2.2)
      rcases hnz with h0 | h1 | h2 <;> simp [zero_pow ‹_›]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

/-- A `(1, 1, 1, 2)`-weighted degree-`6` polynomial `f₆` is non-degenerate unigonal iff it does
not vanish at `(0, 0, 0, 1)`. -/
theorem isNonDegenerateUnigonal_iff_eval_ne_zero {f₆ : MvPolynomial (Fin 4) R}
    (hf₆ : f₆.IsWeightedHomogeneous ![1, 1, 1, 2] 6) :
    IsNonDegenerateUnigonal f₆ ↔ MvPolynomial.eval (![0, 0, 0, 1] : Fin 4 → R) f₆ ≠ 0 := by
  rw [isNonDegenerateUnigonal_iff, eval_zero_zero_zero_one_eq_coeff hf₆]

/-- For a `(1, 1, 1, 2)`-weighted degree-`6` polynomial `f₆`, `restrictUnigonalAtPoint p f₆` has
zero coefficients in all degrees `k > 3`. -/
theorem coeff_restrictUnigonalAtPoint_of_gt_three (p : Fin 3 → R) {f₆ : MvPolynomial (Fin 4) R}
    (hf₆ : f₆.IsWeightedHomogeneous ![1, 1, 1, 2] 6) {k : ℕ} (hk : 3 < k) :
    (restrictUnigonalAtPoint p f₆).coeff k = 0 := by
  classical
  rw [f₆.as_sum, restrictUnigonalAtPoint_def, map_sum, ← Polynomial.lcoeff_apply (R := R) k,
    map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hw : d 0 + d 1 + d 2 + 2 * d 3 = 6 := by
    rw [← weight_1112]; exact hf₆ (MvPolynomial.mem_support_iff.mp hd)
  change (restrictUnigonalAtPoint p (MvPolynomial.monomial d (f₆.coeff d))).coeff k = 0
  rw [restrictUnigonalAtPoint_monomial, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- For a `(1, 1, 1, 2)`-weighted degree-`6` polynomial `f₆`, the degree-`3` coefficient of
`restrictUnigonalAtPoint p f₆` equals `f₆.coeff (Finsupp.single 3 3)`. -/
theorem coeff_restrictUnigonalAtPoint_three (p : Fin 3 → R) {f₆ : MvPolynomial (Fin 4) R}
    (hf₆ : f₆.IsWeightedHomogeneous ![1, 1, 1, 2] 6) :
    (restrictUnigonalAtPoint p f₆).coeff 3 = f₆.coeff (Finsupp.single 3 3) := by
  classical
  conv_lhs => rw [f₆.as_sum]
  rw [restrictUnigonalAtPoint_def, map_sum, ← Polynomial.lcoeff_apply (R := R) 3, map_sum]
  have hterm : ∀ d ∈ f₆.support,
      (restrictUnigonalAtPoint p (MvPolynomial.monomial d (f₆.coeff d))).coeff 3 =
        if d = Finsupp.single 3 3 then f₆.coeff d else 0 := by
    intro d hd
    have hw : d 0 + d 1 + d 2 + 2 * d 3 = 6 := by
      rw [← weight_1112]; exact hf₆ (MvPolynomial.mem_support_iff.mp hd)
    rw [restrictUnigonalAtPoint_monomial, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · exact (h2 (eq_single_three_three_of_weight_six hw (by omega) (by omega) (by omega))).elim
    · subst h2; simp at h1
    · rfl
  change ∑ d ∈ f₆.support,
      (restrictUnigonalAtPoint p (MvPolynomial.monomial d (f₆.coeff d))).coeff 3 = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

/-- **Unigonal Cubic Restriction Theorem**: if `f₆` has `(1, 1, 1, 2)`-weighted degree `6` and is
non-degenerate unigonal, then `restrictUnigonalAtPoint p f₆` has exact degree `3`. -/
theorem natDegree_restrictUnigonalAtPoint (p : Fin 3 → R) {f₆ : MvPolynomial (Fin 4) R}
    (hf₆ : f₆.IsWeightedHomogeneous ![1, 1, 1, 2] 6) (hnd : IsNonDegenerateUnigonal f₆) :
    (restrictUnigonalAtPoint p f₆).natDegree = 3 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦
      coeff_restrictUnigonalAtPoint_of_gt_three p hf₆ hk)
    (by rw [coeff_restrictUnigonalAtPoint_three p hf₆]; exact hnd)

/-- Under the hypotheses of `natDegree_restrictUnigonalAtPoint`, the leading coefficient of
`restrictUnigonalAtPoint p f₆` equals `f₆.coeff (Finsupp.single 3 3)`. -/
theorem leadingCoeff_restrictUnigonalAtPoint (p : Fin 3 → R) {f₆ : MvPolynomial (Fin 4) R}
    (hf₆ : f₆.IsWeightedHomogeneous ![1, 1, 1, 2] 6) (hnd : IsNonDegenerateUnigonal f₆) :
    (restrictUnigonalAtPoint p f₆).leadingCoeff = f₆.coeff (Finsupp.single 3 3) := by
  rw [Polynomial.leadingCoeff, natDegree_restrictUnigonalAtPoint p hf₆ hnd,
    coeff_restrictUnigonalAtPoint_three p hf₆]

end SemiringRestriction

@[simp] theorem restrictUnigonalAtPoint_sub {R : Type*} [CommRing R] (p : Fin 3 → R)
    (f g : MvPolynomial (Fin 4) R) :
    restrictUnigonalAtPoint p (f - g) =
      restrictUnigonalAtPoint p f - restrictUnigonalAtPoint p g := map_sub _ f g

/-- Evaluating `unigonalSexticPoly f₆` at `(0, 0, 0, 1, 0)` gives `-f₆.coeff (single 3 3)`. -/
theorem eval_unigonalSexticPoly_vertex {R : Type*} [CommRing R]
    {f₆ : MvPolynomial (Fin 4) R} (hf₆ : f₆.IsWeightedHomogeneous ![1, 1, 1, 2] 6) :
    MvPolynomial.eval (![0, 0, 0, 1, 0] : Fin 5 → R) (unigonalSexticPoly f₆) =
      -f₆.coeff (Finsupp.single 3 3) := by
  rw [unigonalSexticPoly_def, map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename]
  have hcomp : (![0, 0, 0, 1, 0] : Fin 5 → R) ∘ Fin.castSucc = ![0, 0, 0, 1] := by
    funext i; fin_cases i <;> rfl
  rw [hcomp, eval_zero_zero_zero_one_eq_coeff hf₆]; simp

section FieldSeparability

variable {K : Type*} [Field K]

/-- A split cubic polynomial over a field `K` is separable (smooth elliptic double cover in
`ℙ(1, 2, 3)`, Type `II.4`) iff it has `3` distinct roots in `K`. -/
theorem cubic_separable_iff_card_roots_toFinset_eq_three [DecidableEq K]
    {g : Polynomial K} (hdeg : g.natDegree = 3) (hsplit : g.Splits) :
    g.Separable ↔ g.roots.toFinset.card = 3 := by
  have hg : g ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hcard : g.roots.card = 3 := by rw [← hsplit.natDegree_eq_card_roots, hdeg]
  rw [← Polynomial.nodup_roots_iff_of_splits hg hsplit,
    ← Multiset.toFinset_card_eq_card_iff_nodup, hcard]

/-- A split cubic polynomial over a field `K` fails to be separable (singular rational double
cover, Type `III.4`) iff it has a repeated root `(X - C r)² ∣ g` in `K`. -/
theorem cubic_not_separable_iff_exists_sq_dvd {g : Polynomial K} (hdeg : g.natDegree = 3)
    (hsplit : g.Splits) :
    ¬ g.Separable ↔ ∃ r : K, (Polynomial.X - Polynomial.C r) ^ 2 ∣ g := by
  classical
  have hg : g ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  rw [← Polynomial.nodup_roots_iff_of_splits hg hsplit, Multiset.nodup_iff_count_le_one]
  push Not
  refine exists_congr fun r ↦ ?_
  rw [Polynomial.count_roots, ← Polynomial.le_rootMultiplicity_iff hg]; omega

/-- Fiber restriction of a non-degenerate unigonal sextic `f₆` at `p` (when split over `K`) is
separable (smooth elliptic double curve, Type `II.4`) iff it has `3` distinct roots in `K`. -/
theorem restrictUnigonalAtPoint_separable_iff_three_roots [DecidableEq K] (p : Fin 3 → K)
    {f₆ : MvPolynomial (Fin 4) K} (hf₆ : f₆.IsWeightedHomogeneous ![1, 1, 1, 2] 6)
    (hnd : IsNonDegenerateUnigonal f₆) (hsplit : (restrictUnigonalAtPoint p f₆).Splits) :
    (restrictUnigonalAtPoint p f₆).Separable ↔
      (restrictUnigonalAtPoint p f₆).roots.toFinset.card = 3 :=
  cubic_separable_iff_card_roots_toFinset_eq_three
    (natDegree_restrictUnigonalAtPoint p hf₆ hnd) hsplit

/-- Fiber restriction of a non-degenerate unigonal sextic `f₆` at `p` (when split over `K`) is
not separable (singular rational double curve, Type `III.4`) iff it has a repeated root. -/
theorem restrictUnigonalAtPoint_not_separable_iff_repeated_root (p : Fin 3 → K)
    {f₆ : MvPolynomial (Fin 4) K} (hf₆ : f₆.IsWeightedHomogeneous ![1, 1, 1, 2] 6)
    (hnd : IsNonDegenerateUnigonal f₆) (hsplit : (restrictUnigonalAtPoint p f₆).Splits) :
    ¬ (restrictUnigonalAtPoint p f₆).Separable ↔
      ∃ r : K, (Polynomial.X - Polynomial.C r) ^ 2 ∣ restrictUnigonalAtPoint p f₆ :=
  cubic_not_separable_iff_exists_sq_dvd (natDegree_restrictUnigonalAtPoint p hf₆ hnd) hsplit

end FieldSeparability

/-- Non-vacuity and non-tautology witness for `IsNonDegenerateUnigonal` over `ℚ`: both
non-degenerate (`y³`) and degenerate (`x₀⁶`) `(1, 1, 1, 2)`-weighted sextics exist. -/
theorem exists_isNonDegenerateUnigonal_and_not_rat :
    (∃ f : MvPolynomial (Fin 4) ℚ,
      f.IsWeightedHomogeneous ![1, 1, 1, 2] 6 ∧ IsNonDegenerateUnigonal f) ∧
    (∃ g : MvPolynomial (Fin 4) ℚ,
      g.IsWeightedHomogeneous ![1, 1, 1, 2] 6 ∧ ¬ IsNonDegenerateUnigonal g) := by
  refine ⟨⟨MvPolynomial.X 3 ^ 3, ?_, ?_⟩, ⟨MvPolynomial.X 0 ^ 6, ?_, ?_⟩⟩
  · simpa using (MvPolynomial.isWeightedHomogeneous_X ℚ (![1, 1, 1, 2] : Fin 4 → ℕ) 3).pow 3
  · rw [isNonDegenerateUnigonal_iff, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      ite_eq_left rfl]; norm_num
  · simpa using (MvPolynomial.isWeightedHomogeneous_X ℚ (![1, 1, 1, 2] : Fin 4 → ℕ) 0).pow 6
  · rw [isNonDegenerateUnigonal_iff, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      ite_eq_right (fun h ↦ by have h0 := congrArg (fun e : Fin 4 →₀ ℕ ↦ e 0) h; simp at h0)]
    simp

/-- Explicit `ℚ`-witnesses separating smooth elliptic (`II.4`, `y³ - x₀⁴ y`) and nodal rational
(`III.4`, `y³ - x₀² y²`) unigonal fiber restrictions at `p = (1, 0, 0)`. -/
theorem exists_unigonal_smooth_and_nodal_witnesses_rat :
    (∃ f : MvPolynomial (Fin 4) ℚ,
      f.IsWeightedHomogeneous ![1, 1, 1, 2] 6 ∧ IsNonDegenerateUnigonal f ∧
      (restrictUnigonalAtPoint ![1, 0, 0] f).Splits ∧
      (restrictUnigonalAtPoint ![1, 0, 0] f).Separable ∧
      (restrictUnigonalAtPoint ![1, 0, 0] f).roots.toFinset.card = 3) ∧
    (∃ g : MvPolynomial (Fin 4) ℚ,
      g.IsWeightedHomogeneous ![1, 1, 1, 2] 6 ∧ IsNonDegenerateUnigonal g ∧
      (restrictUnigonalAtPoint ![1, 0, 0] g).Splits ∧
      ¬ (restrictUnigonalAtPoint ![1, 0, 0] g).Separable ∧
      ∃ r : ℚ, (Polynomial.X - Polynomial.C r) ^ 2 ∣ restrictUnigonalAtPoint ![1, 0, 0] g) := by
  let f : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 3 ^ 3 - MvPolynomial.X 0 ^ 4 * MvPolynomial.X 3
  let g : MvPolynomial (Fin 4) ℚ :=
    MvPolynomial.X 3 ^ 3 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 ^ 2
  have hX3 : (MvPolynomial.X (3 : Fin 4) ^ 3 : MvPolynomial (Fin 4) ℚ).IsWeightedHomogeneous
      ![1, 1, 1, 2] 6 := by
    simpa using (MvPolynomial.isWeightedHomogeneous_X ℚ (![1, 1, 1, 2] : Fin 4 → ℕ) 3).pow 3
  have hA0 : restrictUnigonalAtPoint (![1, 0, 0] : Fin 3 → ℚ) (MvPolynomial.X 0) =
      Polynomial.C 1 := restrictUnigonalAtPoint_X_castSucc _ 0
  have hf_hom : f.IsWeightedHomogeneous ![1, 1, 1, 2] 6 := hX3.sub <| by
    simpa using ((MvPolynomial.isWeightedHomogeneous_X ℚ (![1, 1, 1, 2] : Fin 4 → ℕ) 0).pow 4).mul
      (MvPolynomial.isWeightedHomogeneous_X ℚ (![1, 1, 1, 2] : Fin 4 → ℕ) 3)
  have hf_nd : IsNonDegenerateUnigonal f := by
    rw [isNonDegenerateUnigonal_iff_eval_ne_zero hf_hom]; simp [f]
  have hf_res : restrictUnigonalAtPoint (![1, 0, 0] : Fin 3 → ℚ) f =
      (Polynomial.X - Polynomial.C (0 : ℚ)) * (Polynomial.X - Polynomial.C (1 : ℚ)) *
        (Polynomial.X - Polynomial.C (-1 : ℚ)) := by
    dsimp only [f]; simp only [restrictUnigonalAtPoint_sub, restrictUnigonalAtPoint_mul,
      restrictUnigonalAtPoint_pow, restrictUnigonalAtPoint_X_three, hA0, map_zero, map_one,
      map_neg, sub_zero, one_pow, one_mul]; ring
  have hf_split : (restrictUnigonalAtPoint (![1, 0, 0] : Fin 3 → ℚ) f).Splits := by
    rw [hf_res]
    exact ((Polynomial.Splits.X_sub_C 0).mul (Polynomial.Splits.X_sub_C 1)).mul
      (Polynomial.Splits.X_sub_C (-1))
  have hf_sep : (restrictUnigonalAtPoint (![1, 0, 0] : Fin 3 → ℚ) f).Separable := by
    rw [hf_res]
    exact (Polynomial.separable_X_sub_C.mul Polynomial.separable_X_sub_C
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (by norm_num))).mul
      Polynomial.separable_X_sub_C
      ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub (by norm_num)).mul_left
        (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (by norm_num)))
  have hg_hom : g.IsWeightedHomogeneous ![1, 1, 1, 2] 6 := hX3.sub <| by
    simpa using ((MvPolynomial.isWeightedHomogeneous_X ℚ (![1, 1, 1, 2] : Fin 4 → ℕ) 0).pow 2).mul
      ((MvPolynomial.isWeightedHomogeneous_X ℚ (![1, 1, 1, 2] : Fin 4 → ℕ) 3).pow 2)
  have hg_nd : IsNonDegenerateUnigonal g := by
    rw [isNonDegenerateUnigonal_iff_eval_ne_zero hg_hom]; simp [g]
  have hg_res : restrictUnigonalAtPoint (![1, 0, 0] : Fin 3 → ℚ) g =
      (Polynomial.X - Polynomial.C (0 : ℚ)) ^ 2 * (Polynomial.X - Polynomial.C (1 : ℚ)) := by
    dsimp only [g]; simp only [restrictUnigonalAtPoint_sub, restrictUnigonalAtPoint_mul,
      restrictUnigonalAtPoint_pow, restrictUnigonalAtPoint_X_three, hA0, map_zero, map_one,
      sub_zero, one_pow, one_mul]; ring
  have hg_split : (restrictUnigonalAtPoint (![1, 0, 0] : Fin 3 → ℚ) g).Splits := by
    rw [hg_res, sq]
    exact ((Polynomial.Splits.X_sub_C 0).mul (Polynomial.Splits.X_sub_C 0)).mul
      (Polynomial.Splits.X_sub_C 1)
  have hg_dvd : (Polynomial.X - Polynomial.C (0 : ℚ)) ^ 2 ∣
      restrictUnigonalAtPoint (![1, 0, 0] : Fin 3 → ℚ) g :=
    ⟨Polynomial.X - Polynomial.C 1, hg_res⟩
  exact ⟨⟨f, hf_hom, hf_nd, hf_split, hf_sep,
      (restrictUnigonalAtPoint_separable_iff_three_roots _ hf_hom hf_nd hf_split).mp hf_sep⟩,
    ⟨g, hg_hom, hg_nd, hg_split,
      (restrictUnigonalAtPoint_not_separable_iff_repeated_root _ hg_hom hg_nd hg_split).mpr
        ⟨0, hg_dvd⟩, ⟨0, hg_dvd⟩⟩⟩

end UnigonalRestriction

end AlgebraicGeometry.K3Degeneration
