module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.Symmetrizer

/-!
# Strictly Hyperbolic Scalar Symbols and Calderón's Companion Reduction

Scalar principal characteristic polynomials of order `m`, weighted positive homogeneity,
strict hyperbolicity with real characteristic root symbols, Calderón's homogeneous degree-one
`m × m` companion matrix symbol on `EuclideanSpace ℂ (Fin m)`, its normalized Vandermonde
eigenstructure, Calderón–Kreiss symmetrizability with universal coercivity `1 / m`, and the
contrast between the variable-speed acoustic wave symbol and elliptic/parabolic obstructions.

## Main declarations

- `TauCeti.HomogeneousSymbol.charPoly`, `TauCeti.HomogeneousSymbol.charPolyEval`: principal
  characteristic polynomial `P_a(x, τ, ξ) = τ ^ m + ∑ j : Fin m, a_{m - j}(x, ξ) τ ^ j` and
  weighted degree-`m` positive homogeneity (`charPolyEval_smul`).
- `TauCeti.HomogeneousSymbol.IsStrictlyHyperbolicScalarWith`: strict hyperbolicity of an `m`-th
  order scalar homogeneous symbol family `a` with real characteristic root symbols `lam`.
- `TauCeti.HomogeneousSymbol.calderonCompanion`: Calderón's homogeneous degree-one companion
  matrix symbol `A_comp[a]` on `EuclideanSpace ℂ (Fin m)` and its coordinate action
  (`coefficient_calderonCompanion_apply_of_lt`,
  `coefficient_calderonCompanion_apply_of_add_one_eq`).
- `TauCeti.HomogeneousSymbol.vandermondeMode`: normalized Vandermonde frequency vector
  `v(τ, ξ)_j = (τ / ‖ξ‖) ^ j`, eigenmode equivalence
  (`calderonCompanion_vandermondeMode_eq_smul_iff`), Vandermonde basis theorems
  (`linearIndependent_vandermondeMode`, `span_vandermondeMode_eq_top`), first-order strict
  hyperbolicity (`IsStrictlyHyperbolicScalarWith.isStrictlyHyperbolicWith_calderonCompanion`),
  and Taylor Gram symmetrizability
  (`IsStrictlyHyperbolicScalarWith.isSymmetrizableHyperbolic_I_smul_calderonCompanion`).
- `TauCeti.HomogeneousSymbol.realSpatialSmul`, `TauCeti.HomogeneousSymbol.acousticWaveCoeffs`,
  `TauCeti.HomogeneousSymbol.acousticWaveRoots`,
  `TauCeti.HomogeneousSymbol.ellipticLaplaceCoeffs`,
  `TauCeti.HomogeneousSymbol.parabolicDoubleCharCoeffs`: variable-speed acoustic wave witness
  versus elliptic Laplace–Cauchy and double-characteristic parabolic non-symmetrizability and
  non-strict-hyperbolicity witnesses (`not_isStrictlyHyperbolicScalarWith_ellipticLaplaceCoeffs`,
  `not_isStrictlyHyperbolicScalarWith_parabolicDoubleCharCoeffs`).
-/

public section
open Set Polynomial
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace TauCeti.HomogeneousSymbol

/-! ### Scalar characteristic polynomials and weighted homogeneity -/

section CharacteristicPolynomial
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- Monic characteristic polynomial `T ^ m + ∑ j : Fin m, a_{m - j}(x, ξ) T ^ j ∈ ℂ[X]` of a
homogeneous scalar symbol family `a` of order `m` at `(x, ξ)`. -/
noncomputable def charPoly
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ)))
    (x : X) (ξ : E) : ℂ[X] :=
  Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (scalarValue (a j) x ξ) * Polynomial.X ^ (j : ℕ)

/-- Definitional unfolding of `charPoly`. -/
lemma charPoly_def (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ)))
    (x : X) (ξ : E) : charPoly a x ξ = Polynomial.X ^ m +
      ∑ j : Fin m, Polynomial.C (scalarValue (a j) x ξ) * Polynomial.X ^ (j : ℕ) := by rfl

/-- Evaluation `P_a(x, τ, ξ) = τ ^ m + ∑ j : Fin m, a_{m - j}(x, ξ) τ ^ j` of the principal
characteristic polynomial in the temporal frequency `τ ∈ ℂ`. -/
def charPolyEval (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ)))
    (x : X) (τ : ℂ) (ξ : E) : ℂ :=
  τ ^ m + ∑ j : Fin m, scalarValue (a j) x ξ * τ ^ (j : ℕ)

/-- Definitional unfolding of `charPolyEval`. -/
lemma charPolyEval_def (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ)))
    (x : X) (τ : ℂ) (ξ : E) : charPolyEval a x τ ξ =
      τ ^ m + ∑ j : Fin m, scalarValue (a j) x ξ * τ ^ (j : ℕ) := by rfl

/-- Evaluating `charPoly a x ξ` at `τ` agrees with `charPolyEval a x τ ξ`. -/
@[simp, grind =] theorem eval_charPoly
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ)))
    (x : X) (τ : ℂ) (ξ : E) : (charPoly a x ξ).eval τ = charPolyEval a x τ ξ := by
  rw [charPoly_def, charPolyEval_def, ← coe_evalRingHom, map_add, map_sum]
  simp

/-- At the zero covector `ξ = 0`, `charPoly a x 0` reduces to `Polynomial.X ^ m`. -/
@[simp, grind =] theorem charPoly_zero_covector
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ))) (x : X) :
    charPoly a x 0 = Polynomial.X ^ m := by simp [charPoly_def]

/-- At the zero covector `ξ = 0`, `charPolyEval a x τ 0` reduces to `τ ^ m`. -/
@[simp, grind =] theorem charPolyEval_zero_covector
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ))) (x : X) (τ : ℂ) :
    charPolyEval a x τ 0 = τ ^ m := by simp [charPolyEval_def]

/-- **Weighted degree-`m` positive homogeneity**: for all `x`, `ξ`, `τ`, and `t > 0`,
`P_a(x, t τ, t • ξ) = t ^ m P_a(x, τ, ξ)`. -/
theorem charPolyEval_smul
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ)))
    (x : X) (τ : ℂ) (ξ : E) {t : ℝ} (ht : 0 < t) :
    charPolyEval a x ((t : ℂ) * τ) (t • ξ) = (t : ℂ) ^ m * charPolyEval a x τ ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [mul_pow]
  · simp only [charPolyEval_def, mul_pow, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have haj : scalarValue (a j) x (t • ξ) =
        ((t ^ ((m : ℝ) - (j : ℕ)) : ℝ) : ℂ) * scalarValue (a j) x ξ := by
      simp [scalarValue_def, (a j).homogeneous x ξ t ht, Complex.real_smul]
    have hpow :
        ((t ^ ((m : ℝ) - (j : ℕ)) : ℝ) : ℂ) * (t : ℂ) ^ (j : ℕ) = (t : ℂ) ^ m := by
      have hr : t ^ ((m : ℝ) - (j : ℕ)) * t ^ (j : ℕ) = t ^ m := by
        rw [← Real.rpow_natCast t j, ← Real.rpow_add ht, sub_add_cancel, Real.rpow_natCast]
      exact_mod_cast hr
    calc scalarValue (a j) x (t • ξ) * ((t : ℂ) ^ (j : ℕ) * τ ^ (j : ℕ))
        = (((t ^ ((m : ℝ) - (j : ℕ)) : ℝ) : ℂ) * (t : ℂ) ^ (j : ℕ)) *
            (scalarValue (a j) x ξ * τ ^ (j : ℕ)) := by rw [haj]; ring
      _ = (t : ℂ) ^ m * (scalarValue (a j) x ξ * τ ^ (j : ℕ)) := by rw [hpow]

/-- Strict hyperbolicity of a scalar homogeneous symbol family `a` of order `m` (`m ≥ 1`) with
real characteristic root symbols `lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1`: each `lam k` is
self-adjoint, the roots are distinct at every `ξ ≠ 0`, and they factor `P_a(x, τ, ξ)`. -/
def IsStrictlyHyperbolicScalarWith
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ)))
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) : Prop :=
  0 < m ∧ (∀ k : Fin m, (lam k).IsSelfAdjoint) ∧
    (∀ (x : X) (ξ : E), ξ ≠ 0 → Function.Injective fun k ↦ scalarValue (lam k) x ξ) ∧
    ∀ (x : X) (ξ : E), ξ ≠ 0 → ∀ τ : ℂ,
      charPolyEval a x τ ξ = ∏ k : Fin m, (τ - scalarValue (lam k) x ξ)

/-- Definitional characterization of `IsStrictlyHyperbolicScalarWith`. -/
@[simp, grind =] theorem isStrictlyHyperbolicScalarWith_iff
    {a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ))}
    {lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1} :
    IsStrictlyHyperbolicScalarWith a lam ↔
      0 < m ∧ (∀ k : Fin m, (lam k).IsSelfAdjoint) ∧
        (∀ (x : X) (ξ : E), ξ ≠ 0 →
          Function.Injective fun k ↦ scalarValue (lam k) x ξ) ∧
        ∀ (x : X) (ξ : E), ξ ≠ 0 → ∀ τ : ℂ,
          charPolyEval a x τ ξ = ∏ k : Fin m, (τ - scalarValue (lam k) x ξ) := Iff.rfl
end CharacteristicPolynomial

/-! ### Calderón's homogeneous degree-one companion symbol -/

section CalderonCompanion
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def coordEmbed {m : ℕ} (j : Fin m) :
    HomogeneousSymbol X E ℂ (EuclideanSpace ℂ (Fin m)) 0 :=
  mk' (fun _ ↦ ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single j (1 : ℂ)))
    contDiffOn_const (fun _ _ _ _ _ ↦ by simp)

private noncomputable def coordProj {m : ℕ} (l : Fin m) :
    HomogeneousSymbol X E (EuclideanSpace ℂ (Fin m)) ℂ 0 :=
  mk' (fun _ ↦ EuclideanSpace.proj (𝕜 := ℂ) l) contDiffOn_const (fun _ _ _ _ _ ↦ by simp)

/-- Matrix-unit homogeneous symbol sending `w` to `(s(x, ξ) * w_l) e_j` of degree `1`. -/
private noncomputable def coordMatrixEntry {m : ℕ} (j l : Fin m)
    (s : HomogeneousSymbol X E ℂ ℂ 1) :
    HomogeneousSymbol X E (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin m)) 1 :=
  (((coordEmbed (X := X) (E := E) j).comp s).comp
    (coordProj (X := X) (E := E) l)).castDegree (by ring)

@[simp] private lemma coordMatrixEntry_apply {m : ℕ} (j l i : Fin m)
    (s : HomogeneousSymbol X E ℂ ℂ 1) (x : X) {ξ : E} (hξ : ξ ≠ 0)
    (w : EuclideanSpace ℂ (Fin m)) :
    ((coordMatrixEntry j l s).coefficient (x, ξ) w) i =
      if i = j then scalarValue s x ξ * w l else 0 := by
  have hs : s.coefficient (x, ξ) (w l) = scalarValue s x ξ * w l := by
    rw [coefficient_eq_scalarValue_smul_id]; simp
  by_cases hij : i = j <;> simp [coordMatrixEntry, coordEmbed, coordProj, hξ, hs, hij]

/-- **Calderón's companion principal symbol** `A_comp[a]` of degree `1` on
`EuclideanSpace ℂ (Fin m)` associated to a homogeneous scalar symbol family `a` of order `m`.
For `ξ ≠ 0`, its superdiagonal rows (`j + 1 < m`) act by `‖ξ‖ w_{j + 1}` and its bottom row
(`j = m - 1`) acts by `- ∑ l, ‖ξ‖ ^ (l + 1 - m) a_{m - l}(x, ξ) w_l`. -/
noncomputable def calderonCompanion {m : ℕ}
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ))) :
    HomogeneousSymbol X E (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin m)) 1 :=
  (∑ j : Fin (m - 1),
    coordMatrixEntry ⟨(j : ℕ), by omega⟩ ⟨(j : ℕ) + 1, by omega⟩ (normRpow X E ℂ 1)) -
  if hm : 0 < m then
    ∑ l : Fin m,
      coordMatrixEntry ⟨m - 1, Nat.sub_lt hm one_pos⟩ l
        (((normRpow X E ℂ ((l : ℝ) + 1 - (m : ℝ))).comp (a l)).castDegree (by ring))
  else 0

/-- Superdiagonal coordinate formula (`0 ≤ j < m - 1`) for `calderonCompanion a`. -/
@[simp, grind =] theorem coefficient_calderonCompanion_apply_of_lt {m : ℕ}
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ)))
    (x : X) {ξ : E} (hξ : ξ ≠ 0) (w : EuclideanSpace ℂ (Fin m))
    (j : Fin m) (hj : (j : ℕ) + 1 < m) :
    ((calderonCompanion a).coefficient (x, ξ) w) j =
      (‖ξ‖ : ℂ) * w ⟨(j : ℕ) + 1, hj⟩ := by
  have hm : 0 < m := pos_of_gt j.2
  have hjne : j ≠ ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [calderonCompanion, dite_eq_left_of_eq_true (eq_true hm)]
  simp only [coefficient_sub, Pi.sub_apply, sub_apply, PiLp.sub_apply, coefficient_sum,
    Finset.sum_apply, sum_apply, WithLp.ofLp_sum, coordMatrixEntry_apply _ _ _ _ _ hξ,
    hjne, ↓reduceIte, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_eq_single ⟨(j : ℕ), by omega⟩]
  · simp [scalarValue_def, hξ]
  · intro k _ hk
    have hjk : j ≠ ⟨(k : ℕ), by omega⟩ := by
      intro h; apply hk; ext; exact (congrArg Fin.val h).symm
    simp [hjk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Bottom-row coordinate formula (`j = m - 1`) for `calderonCompanion a`. -/
@[simp, grind =] theorem coefficient_calderonCompanion_apply_of_add_one_eq {m : ℕ}
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ)))
    (x : X) {ξ : E} (hξ : ξ ≠ 0) (w : EuclideanSpace ℂ (Fin m))
    (j : Fin m) (hj : (j : ℕ) + 1 = m) :
    ((calderonCompanion a).coefficient (x, ξ) w) j =
      -∑ l : Fin m,
        ((‖ξ‖ ^ ((l : ℝ) + 1 - (m : ℝ)) : ℝ) : ℂ) * scalarValue (a l) x ξ * w l := by
  have hm : 0 < m := pos_of_gt j.2
  have hjeq : j = ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by ext; dsimp; omega
  subst hjeq
  have htop : ∀ k : Fin (m - 1), (⟨m - 1, Nat.sub_lt hm one_pos⟩ : Fin m) ≠
      ⟨(k : ℕ), by omega⟩ := by
    intro k h; have := congrArg Fin.val h; dsimp at this; omega
  rw [calderonCompanion, dite_eq_left_of_eq_true (eq_true hm)]
  simp only [coefficient_sub, Pi.sub_apply, sub_apply, PiLp.sub_apply, coefficient_sum,
    Finset.sum_apply, sum_apply, WithLp.ofLp_sum, coordMatrixEntry_apply _ _ _ _ _ hξ,
    htop, ↓reduceIte, Finset.sum_const_zero, zero_sub, neg_inj]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [scalarValue_def, hξ, Complex.real_smul, mul_assoc]

/-- Coordinatewise description of `calderonCompanion a` at nonzero frequency `ξ ≠ 0`. -/
lemma calderonCompanion_def {m : ℕ}
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ))) (x : X) {ξ : E}
    (hξ : ξ ≠ 0) (w : EuclideanSpace ℂ (Fin m)) (j : Fin m) :
    ((calderonCompanion a).coefficient (x, ξ) w) j =
      if hj : (j : ℕ) + 1 < m then (‖ξ‖ : ℂ) * w ⟨(j : ℕ) + 1, hj⟩
      else -∑ l : Fin m,
        ((‖ξ‖ ^ ((l : ℝ) + 1 - (m : ℝ)) : ℝ) : ℂ) * scalarValue (a l) x ξ * w l := by
  split_ifs with hj
  · exact coefficient_calderonCompanion_apply_of_lt a x hξ w j hj
  · exact coefficient_calderonCompanion_apply_of_add_one_eq a x hξ w j (by have := j.2; omega)
end CalderonCompanion

/-! ### Normalized Vandermonde eigenstructure and Calderón–Kreiss symmetrizability -/

section VandermondeBasis
variable {E : Type*} [NormedAddCommGroup E]

/-- The normalized Vandermonde vector
`v(τ, ξ) = (1, τ / ‖ξ‖, ..., (τ / ‖ξ‖) ^ (m - 1)) ∈ EuclideanSpace ℂ (Fin m)`. -/
noncomputable def vandermondeMode (m : ℕ) (τ : ℂ) (ξ : E) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ (τ / (‖ξ‖ : ℂ)) ^ (j : ℕ)

/-- Definitional unfolding of `vandermondeMode`. -/
lemma vandermondeMode_def (m : ℕ) (τ : ℂ) (ξ : E) : vandermondeMode m τ ξ =
    WithLp.toLp 2 fun j : Fin m ↦ (τ / (‖ξ‖ : ℂ)) ^ (j : ℕ) := by rfl

/-- Coordinatewise evaluation of `vandermondeMode m τ ξ`. -/
@[simp, grind =] theorem vandermondeMode_apply (m : ℕ) (τ : ℂ) (ξ : E) (j : Fin m) :
    vandermondeMode m τ ξ j = (τ / (‖ξ‖ : ℂ)) ^ (j : ℕ) := by rfl

/-- For `m ≥ 1`, every Vandermonde mode `vandermondeMode m τ ξ` is nonzero. -/
theorem vandermondeMode_ne_zero {m : ℕ} (hm : 0 < m) (τ : ℂ) (ξ : E) :
    vandermondeMode m τ ξ ≠ 0 := by
  intro h0
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v ⟨0, hm⟩) h0
  simp at h1

/-- Distinct complex frequencies `μ_1, ..., μ_m` yield `ℂ`-linearly independent Vandermonde
modes `vandermondeMode m (μ k) ξ` at every `ξ ≠ 0`. -/
theorem linearIndependent_vandermondeMode {m : ℕ} {μ : Fin m → ℂ} {ξ : E} (hξ : ξ ≠ 0)
    (hinj : Function.Injective μ) :
    LinearIndependent ℂ fun k : Fin m ↦ vandermondeMode m (μ k) ξ := by
  have hn0 : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  have hinj_div : Function.Injective fun k : Fin m ↦ μ k / (‖ξ‖ : ℂ) := fun i j hij ↦
    hinj ((div_left_inj₀ hn0).mp hij)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ i : Fin m,
      ∑ k : Fin m, g k * (μ k / (‖ξ‖ : ℂ)) ^ (i : ℕ) = 0 := fun i ↦ by
    simpa [map_sum] using congrArg (EuclideanSpace.proj (𝕜 := ℂ) i) hg
  exact congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj_div hcoord)

/-- Distinct complex frequencies `μ_1, ..., μ_m` (`m ≥ 1`) span all of
`EuclideanSpace ℂ (Fin m)` via their Vandermonde modes at every `ξ ≠ 0`. -/
theorem span_vandermondeMode_eq_top {m : ℕ} (hm : 0 < m) {μ : Fin m → ℂ} {ξ : E}
    (hξ : ξ ≠ 0) (hinj : Function.Injective μ) :
    Submodule.span ℂ (Set.range fun k : Fin m ↦ vandermondeMode m (μ k) ξ) = ⊤ := by
  have hne : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact (linearIndependent_vandermondeMode hξ hinj).span_eq_top_of_card_eq_finrank (by simp)
end VandermondeBasis

section VandermondeEigenstructure
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

private lemma rpow_mul_inv_pow_eq {l m : ℕ} {r : ℝ} (hr : 0 < r) :
    ((r ^ ((l : ℝ) + 1 - (m : ℝ)) : ℝ) : ℂ) * (r : ℂ)⁻¹ ^ l =
      ((r ^ (1 - (m : ℝ)) : ℝ) : ℂ) := by
  have hreal : r ^ ((l : ℝ) + 1 - (m : ℝ)) * r⁻¹ ^ l = r ^ (1 - (m : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast r l, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1; ring
  have hcast : ((r⁻¹ ^ l : ℝ) : ℂ) = (r : ℂ)⁻¹ ^ l := by push_cast; rfl
  rw [← hcast, ← Complex.ofReal_mul, hreal]

private lemma aeval_prod_X_sub_C_eq_zero_of_span_eq_top {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (T : V →L[ℂ] V) (z : Fin m → ℂ) (v : Fin m → V)
    (hspan : Submodule.span ℂ (Set.range v) = ⊤)
    (heig : ∀ k : Fin m, T (v k) = z k • v k) :
    aeval T (∏ j : Fin m, (Polynomial.X - Polynomial.C (z j))) = 0 := by
  let P : V →L[ℂ] V := aeval T (∏ j : Fin m, (Polynomial.X - Polynomial.C (z j)))
  have hPv : ∀ k : Fin m, P (v k) = 0 := fun k ↦ by
    have hk : P = aeval T ((∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (z j))) *
        (Polynomial.X - Polynomial.C (z k))) := by
      simp [P, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    have hsub : (aeval T (Polynomial.X - Polynomial.C (z k))) (v k) = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, heig k]
    rw [hk, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hsub, map_zero]
  have hker : ∀ w ∈ Submodule.span ℂ (Set.range v), P w = 0 := fun w hw ↦
    Submodule.span_induction (by rintro _ ⟨k, rfl⟩; exact hPv k) (map_zero P)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [map_smul, hx, smul_zero]) hw
  ext w
  simpa [P] using hker w (hspan.symm ▸ Submodule.mem_top)

/-- For `0 ≤ j < m - 1` and `ξ ≠ 0`, the `j`-th component of
`((calderonCompanion a)(x, ξ) - τ I_m) v(τ, ξ)` vanishes identically. -/
theorem calderonCompanion_sub_smul_vandermondeMode_of_lt
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ)))
    (x : X) {ξ : E} (hξ : ξ ≠ 0) (τ : ℂ) (j : Fin m) (hj : (j : ℕ) + 1 < m) :
    (((calderonCompanion a).coefficient (x, ξ) -
      τ • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))
        (vandermondeMode m τ ξ)) j = 0 := by
  have hn0 : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, coefficient_calderonCompanion_apply_of_lt a x hξ _ j hj,
    vandermondeMode_apply, pow_succ']
  let q : ℂ := (τ / (‖ξ‖ : ℂ)) ^ (j : ℕ)
  calc (‖ξ‖ : ℂ) * (τ / (‖ξ‖ : ℂ) * q) - τ * q
      = ((‖ξ‖ : ℂ) * (τ / (‖ξ‖ : ℂ)) - τ) * q := by ring
    _ = 0 := by rw [mul_div_cancel₀ _ hn0, sub_self, zero_mul]

/-- For `j = m - 1` and `ξ ≠ 0`, the `(m - 1)`-st component of
`((calderonCompanion a)(x, ξ) - τ I_m) v(τ, ξ)` equals `- ‖ξ‖ ^ (1 - m) P_a(x, τ, ξ)`. -/
theorem calderonCompanion_sub_smul_vandermondeMode_of_add_one_eq
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ)))
    (x : X) {ξ : E} (hξ : ξ ≠ 0) (τ : ℂ) (j : Fin m) (hj : (j : ℕ) + 1 = m) :
    (((calderonCompanion a).coefficient (x, ξ) -
      τ • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))
        (vandermondeMode m τ ξ)) j =
      -((‖ξ‖ ^ (1 - (m : ℝ)) : ℝ) : ℂ) * charPolyEval a x τ ξ := by
  have hnpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul,
    coefficient_calderonCompanion_apply_of_add_one_eq a x hξ _ j hj, vandermondeMode_apply,
    charPolyEval_def]
  let c₀ : ℂ := (‖ξ‖ ^ (1 - (m : ℝ)) : ℝ)
  have hsum : ∑ l : Fin m,
        ((‖ξ‖ ^ ((l : ℝ) + 1 - (m : ℝ)) : ℝ) : ℂ) * scalarValue (a l) x ξ *
          (τ / (‖ξ‖ : ℂ)) ^ (l : ℕ) =
      c₀ * ∑ l : Fin m, scalarValue (a l) x ξ * τ ^ (l : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [div_eq_mul_inv, mul_pow]
    let rl : ℂ := (‖ξ‖ ^ ((l : ℝ) + 1 - (m : ℝ)) : ℝ)
    calc rl * scalarValue (a l) x ξ * (τ ^ (l : ℕ) * (‖ξ‖ : ℂ)⁻¹ ^ (l : ℕ))
        = (rl * (‖ξ‖ : ℂ)⁻¹ ^ (l : ℕ)) *
            (scalarValue (a l) x ξ * τ ^ (l : ℕ)) := by ring
      _ = c₀ * (scalarValue (a l) x ξ * τ ^ (l : ℕ)) := by
          dsimp [rl, c₀]; rw [rpow_mul_inv_pow_eq hnpos]
  have hlead : τ * (τ / (‖ξ‖ : ℂ)) ^ (j : ℕ) = c₀ * τ ^ m := by
    have hinv : (‖ξ‖ : ℂ)⁻¹ ^ (j : ℕ) = c₀ := by
      have hr : ‖ξ‖⁻¹ ^ (j : ℕ) = ‖ξ‖ ^ (1 - (m : ℝ)) := by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hnpos.le]
        congr 1
        have hjm : (m : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj.symm
        linarith
      calc (‖ξ‖ : ℂ)⁻¹ ^ (j : ℕ)
          = ((‖ξ‖⁻¹ ^ (j : ℕ) : ℝ) : ℂ) := by push_cast; rfl
        _ = c₀ := by dsimp [c₀]; rw [hr]
    rw [div_eq_mul_inv, mul_pow, ← mul_assoc, ← pow_succ', hj, hinv, mul_comm]
  rw [hsum, hlead]; dsimp [c₀]; ring

/-- **Vandermonde eigenmode equivalence**: for `m ≥ 1` and `ξ ≠ 0`, `v(τ, ξ)` is an
eigenvector of `A_comp[a](x, ξ)` with eigenvalue `τ` if and only if `P_a(x, τ, ξ) = 0`. -/
theorem calderonCompanion_vandermondeMode_eq_smul_iff
    (a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ))) (hm : 0 < m)
    (x : X) {ξ : E} (hξ : ξ ≠ 0) (τ : ℂ) :
    (calderonCompanion a).coefficient (x, ξ) (vandermondeMode m τ ξ) =
      τ • vandermondeMode m τ ξ ↔ charPolyEval a x τ ξ = 0 := by
  have hrpow_ne : ((‖ξ‖ ^ (1 - (m : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) _).ne'
  rw [← sub_eq_zero]
  let I_m := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m))
  change ((calderonCompanion a).coefficient (x, ξ) - τ • I_m)
    (vandermondeMode m τ ξ) = 0 ↔ _
  constructor
  · intro h
    let jLast : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
    have hlast := congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v jLast) h
    rw [PiLp.zero_apply,
      calderonCompanion_sub_smul_vandermondeMode_of_add_one_eq a x hξ τ jLast
        (by dsimp [jLast]; omega),
      neg_mul, neg_eq_zero, mul_eq_zero] at hlast
    exact hlast.resolve_left hrpow_ne
  · intro hchar
    ext j
    by_cases hj : (j : ℕ) + 1 < m
    · exact calderonCompanion_sub_smul_vandermondeMode_of_lt a x hξ τ j hj
    · have hjeq : (j : ℕ) + 1 = m := by have := j.2; omega
      rw [calderonCompanion_sub_smul_vandermondeMode_of_add_one_eq a x hξ τ j hjeq, hchar,
        mul_zero, PiLp.zero_apply]

/-- **Calderón companion strict hyperbolicity**: if a scalar symbol family `a` of order `m` is
strictly hyperbolic with root symbols `lam`, then its companion matrix symbol `calderonCompanion a`
is strictly hyperbolic in the first-order system sense with the same root symbols `lam`. -/
theorem IsStrictlyHyperbolicScalarWith.isStrictlyHyperbolicWith_calderonCompanion
    {a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ))}
    {lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1}
    (ha : IsStrictlyHyperbolicScalarWith a lam) :
    (calderonCompanion a).IsStrictlyHyperbolicWith lam := by
  rw [isStrictlyHyperbolicWith_iff_aeval]
  refine ⟨ha.1, ha.2.1, ha.2.2.1, fun x ξ hξ ↦ ?_⟩
  refine aeval_prod_X_sub_C_eq_zero_of_span_eq_top _
    (fun k ↦ scalarValue (lam k) x ξ)
    (fun k ↦ vandermondeMode m (scalarValue (lam k) x ξ) ξ)
    (span_vandermondeMode_eq_top ha.1 hξ (ha.2.2.1 x ξ hξ)) fun k ↦ ?_
  rw [calderonCompanion_vandermondeMode_eq_smul_iff a ha.1 x hξ, ha.2.2.2 x ξ hξ]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)

/-- **Universal coercivity of the companion Gram symmetrizer**: Taylor's Gram symmetrizer for
`calderonCompanion a` has universal lower bound `(1 / m) ‖v‖ ^ 2` for `ξ ≠ 0`. -/
theorem IsStrictlyHyperbolicScalarWith.coercive_gramSymmetrizer_calderonCompanion
    {a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ))}
    {lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1}
    (ha : IsStrictlyHyperbolicScalarWith a lam) (x : X) {ξ : E} (hξ : ξ ≠ 0)
    (v : EuclideanSpace ℂ (Fin m)) :
    (m : ℝ)⁻¹ * ‖v‖ ^ 2 ≤
      (⟪(gramSymmetrizer (calderonCompanion a) lam
        ha.isStrictlyHyperbolicWith_calderonCompanion).coefficient (x, ξ) v, v⟫_ℂ).re :=
  inv_mul_norm_sq_le_re_inner_gramSymmetrizer (calderonCompanion a) lam
    ha.isStrictlyHyperbolicWith_calderonCompanion x hξ v

/-- **Taylor Gram symmetrizer for Calderón's companion**: `gramSymmetrizer` is a
Friedrichs–Kreiss hyperbolic symmetrizer for `Complex.I • calderonCompanion a`. -/
theorem IsStrictlyHyperbolicScalarWith.isHyperbolicSymmetrizer_calderonCompanion
    {a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ))}
    {lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1}
    (ha : IsStrictlyHyperbolicScalarWith a lam) :
    IsHyperbolicSymmetrizer
      (gramSymmetrizer (calderonCompanion a) lam ha.isStrictlyHyperbolicWith_calderonCompanion)
      (Complex.I • calderonCompanion a) :=
  isHyperbolicSymmetrizer_gramSymmetrizer (calderonCompanion a) lam
    ha.isStrictlyHyperbolicWith_calderonCompanion

/-- **Calderón–Kreiss symmetrizability**: for every strictly hyperbolic scalar symbol family `a`,
`Complex.I • calderonCompanion a` is symmetrizable hyperbolic. -/
theorem IsStrictlyHyperbolicScalarWith.isSymmetrizableHyperbolic_I_smul_calderonCompanion
    {a : (j : Fin m) → HomogeneousSymbol X E ℂ ℂ ((m : ℝ) - (j : ℕ))}
    {lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1}
    (ha : IsStrictlyHyperbolicScalarWith a lam) :
    (Complex.I • calderonCompanion a).IsSymmetrizableHyperbolic :=
  ha.isStrictlyHyperbolicWith_calderonCompanion.isSymmetrizableHyperbolic_I_smul
end VandermondeEigenstructure

/-! ### Variable-speed acoustic wave symbol versus elliptic and parabolic obstructions -/

section SpatialMultiplier
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℝ}

/-- Left multiplication of a homogeneous symbol `a` by a smooth real spatial function
`φ : X → ℝ`, preserving degree `d`. -/
noncomputable def realSpatialSmul [NormedAddCommGroup V] [NormedSpace ℂ V]
    (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (a : HomogeneousSymbol X E V V d) :
    HomogeneousSymbol X E V V d :=
  mk' (fun p ↦ φ p.1 • a.coefficient p)
    (((hφ.comp contDiff_fst).contDiffOn).smul a.contDiffOn_coefficient)
    (fun x ξ _ t ht ↦ by rw [a.homogeneous x ξ t ht, smul_comm])

/-- Pointwise coefficient of `realSpatialSmul φ hφ a`: `φ(x) • a(x, ξ)`. -/
@[simp, grind =] theorem coefficient_realSpatialSmul [NormedAddCommGroup V] [NormedSpace ℂ V]
    (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (a : HomogeneousSymbol X E V V d) (x : X)
    (ξ : E) :
    (realSpatialSmul φ hφ a).coefficient (x, ξ) = φ x • a.coefficient (x, ξ) := by
  by_cases hξ : ξ = 0 <;> simp [realSpatialSmul, hξ]

/-- Multiplication by a smooth real-valued spatial function preserves self-adjointness. -/
theorem IsSelfAdjoint.realSpatialSmul [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {a : HomogeneousSymbol X E V V d} (ha : a.IsSelfAdjoint)
    (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (HomogeneousSymbol.realSpatialSmul φ hφ a).IsSelfAdjoint := by
  rw [isSelfAdjoint_iff]; rintro ⟨x, ξ⟩
  have hcoe : φ x • a.coefficient (x, ξ) =
    (φ x : ℂ) • a.coefficient (x, ξ) := by ext v; rfl
  rw [coefficient_realSpatialSmul, hcoe, map_smulₛₗ ContinuousLinearMap.adjoint,
    Complex.conj_ofReal, isSelfAdjoint_iff.mp ha (x, ξ)]
end SpatialMultiplier

section AcousticEllipticParabolic
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-order (`m = 2`) variable-speed acoustic wave coefficient family:
`a_2(x, ξ) = -c(x)^2 ‖ξ‖^2` (`j = 0`, degree `2`) and `a_1 = 0` (`j = 1`, degree `1`). -/
noncomputable def acousticWaveCoeffs (c : X → ℝ) (hc_smooth : ContDiff ℝ ∞ c) :
    (j : Fin 2) → HomogeneousSymbol X E ℂ ℂ ((2 : ℝ) - (j : ℕ))
  | ⟨0, _⟩ =>
      (-realSpatialSmul (fun x ↦ c x ^ 2) (hc_smooth.pow 2) (normRpow X E ℂ 2)).castDegree
        (by norm_num)
  | ⟨1, _⟩ => 0

/-- Degree-`2` coefficient of `acousticWaveCoeffs c hc_smooth` at index `0`. -/
lemma acousticWaveCoeffs_zero (c : X → ℝ) (hc_smooth : ContDiff ℝ ∞ c) :
    acousticWaveCoeffs (E := E) c hc_smooth 0 =
      (-realSpatialSmul (fun x ↦ c x ^ 2) (hc_smooth.pow 2) (normRpow X E ℂ 2)).castDegree
        (by norm_num) := by rfl

/-- Degree-`1` coefficient of `acousticWaveCoeffs c hc_smooth` at index `1` vanishes. -/
lemma acousticWaveCoeffs_one (c : X → ℝ) (hc_smooth : ContDiff ℝ ∞ c) :
    acousticWaveCoeffs (E := E) c hc_smooth 1 = 0 := by rfl

/-- Pointwise scalar values of `acousticWaveCoeffs c hc_smooth` at nonzero frequency `ξ ≠ 0`. -/
@[simp] theorem scalarValue_acousticWaveCoeffs (c : X → ℝ) (hc_smooth : ContDiff ℝ ∞ c)
    (j : Fin 2) (x : X) {ξ : E} (hξ : ξ ≠ 0) :
    scalarValue (acousticWaveCoeffs (E := E) c hc_smooth j) x ξ =
      if j = 0 then -((c x : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) else 0 := by
  fin_cases j
  · change scalarValue (acousticWaveCoeffs (E := E) c hc_smooth 0) x ξ = _
    simp [acousticWaveCoeffs_zero, scalarValue_def, hξ, Real.rpow_ofNat, Complex.real_smul]
  · change scalarValue (acousticWaveCoeffs (E := E) c hc_smooth 1) x ξ = _
    simp [acousticWaveCoeffs_one, scalarValue_def]

/-- Symmetric light-cone characteristic root symbols `λ_±(x, ξ) = ± c(x) ‖ξ‖` for the
variable-speed acoustic wave operator. -/
noncomputable def acousticWaveRoots (c : X → ℝ) (hc_smooth : ContDiff ℝ ∞ c) :
    Fin 2 → HomogeneousSymbol X E ℂ ℂ 1 :=
  ![realSpatialSmul c hc_smooth (normRpow X E ℂ 1),
    -realSpatialSmul c hc_smooth (normRpow X E ℂ 1)]

/-- Definitional unfolding of `acousticWaveRoots`. -/
lemma acousticWaveRoots_def (c : X → ℝ) (hc_smooth : ContDiff ℝ ∞ c) :
    acousticWaveRoots (E := E) c hc_smooth =
      ![realSpatialSmul c hc_smooth (normRpow X E ℂ 1),
        -realSpatialSmul c hc_smooth (normRpow X E ℂ 1)] := by rfl

/-- Pointwise scalar values `± c(x) ‖ξ‖` of `acousticWaveRoots c hc_smooth`. -/
@[simp] theorem scalarValue_acousticWaveRoots (c : X → ℝ) (hc_smooth : ContDiff ℝ ∞ c)
    (k : Fin 2) (x : X) (ξ : E) :
    scalarValue (acousticWaveRoots (E := E) c hc_smooth k) x ξ =
      if k = 0 then (c x : ℂ) * (‖ξ‖ : ℂ) else -((c x : ℂ) * (‖ξ‖ : ℂ)) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · fin_cases k <;> simp
  · fin_cases k <;> simp [acousticWaveRoots_def, scalarValue_def, hξ, Complex.real_smul]

/-- For `ξ ≠ 0`, the principal characteristic polynomial of `acousticWaveCoeffs c hc_smooth` is
`τ ^ 2 - c(x) ^ 2 ‖ξ‖ ^ 2`. -/
@[simp] theorem charPolyEval_acousticWaveCoeffs (c : X → ℝ) (hc_smooth : ContDiff ℝ ∞ c)
    (x : X) (τ : ℂ) {ξ : E} (hξ : ξ ≠ 0) :
    charPolyEval (acousticWaveCoeffs c hc_smooth) x τ ξ =
      τ ^ 2 - (c x : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 := by
  rw [charPolyEval_def, Fin.sum_univ_two, scalarValue_acousticWaveCoeffs c hc_smooth 0 x hξ,
    scalarValue_acousticWaveCoeffs c hc_smooth 1 x hξ]
  simp; ring

/-- For any smooth strictly positive wave speed `c(x) > 0`, `acousticWaveCoeffs c hc_smooth` is
strictly hyperbolic with characteristic root symbols `acousticWaveRoots c hc_smooth`. -/
theorem isStrictlyHyperbolicScalarWith_acousticWaveCoeffs {c : X → ℝ}
    (hc_smooth : ContDiff ℝ ∞ c) (hc_pos : ∀ x : X, 0 < c x) :
    IsStrictlyHyperbolicScalarWith (E := E) (acousticWaveCoeffs c hc_smooth)
      (acousticWaveRoots c hc_smooth) := by
  refine ⟨by decide, fun k ↦ ?_, fun x ξ hξ i j hij ↦ ?_, fun x ξ hξ τ ↦ ?_⟩
  · fin_cases k
    · exact (isSelfAdjoint_normRpow X E ℂ 1).realSpatialSmul c hc_smooth
    · exact ((isSelfAdjoint_normRpow X E ℂ 1).realSpatialSmul c hc_smooth).neg
  · simp only [scalarValue_acousticWaveRoots] at hij
    by_contra hne
    have hprod_pos : 0 < c x * ‖ξ‖ := mul_pos (hc_pos x) (norm_pos_iff.mpr hξ)
    fin_cases i <;> fin_cases j
    · exact hne rfl
    · have hre : c x * ‖ξ‖ = -(c x * ‖ξ‖) := by simpa using congrArg Complex.re hij
      linarith
    · have hre : -(c x * ‖ξ‖) = c x * ‖ξ‖ := by simpa using congrArg Complex.re hij
      linarith
    · exact hne rfl
  · rw [charPolyEval_acousticWaveCoeffs c hc_smooth x τ hξ, Fin.prod_univ_two,
      scalarValue_acousticWaveRoots, scalarValue_acousticWaveRoots]
    simp; ring

/-- For any smooth strictly positive wave speed `c(x) > 0`, the `2 × 2` Calderón companion symbol
`Complex.I • calderonCompanion (acousticWaveCoeffs c hc_smooth)` is symmetrizable hyperbolic. -/
theorem isSymmetrizableHyperbolic_I_smul_calderonCompanion_acousticWaveCoeffs {c : X → ℝ}
    (hc_smooth : ContDiff ℝ ∞ c) (hc_pos : ∀ x : X, 0 < c x) :
    (Complex.I •
      calderonCompanion (E := E) (acousticWaveCoeffs c hc_smooth)).IsSymmetrizableHyperbolic :=
  (isStrictlyHyperbolicScalarWith_acousticWaveCoeffs hc_smooth
    hc_pos).isSymmetrizableHyperbolic_I_smul_calderonCompanion

variable (X E) in
/-- Second-order (`m = 2`) elliptic Laplace–Cauchy scalar symbol family:
`a_2(x, ξ) = +‖ξ‖^2` (`j = 0`, degree `2`) and `a_1 = 0` (`j = 1`, degree `1`). -/
noncomputable def ellipticLaplaceCoeffs :
    (j : Fin 2) → HomogeneousSymbol X E ℂ ℂ ((2 : ℝ) - (j : ℕ))
  | ⟨0, _⟩ => (normRpow X E ℂ 2).castDegree (by norm_num)
  | ⟨1, _⟩ => 0

/-- Degree-`2` coefficient of `ellipticLaplaceCoeffs X E` at index `0`. -/
lemma ellipticLaplaceCoeffs_zero :
    ellipticLaplaceCoeffs X E 0 = (normRpow X E ℂ 2).castDegree (by norm_num) := by rfl

/-- Degree-`1` coefficient of `ellipticLaplaceCoeffs X E` at index `1` vanishes. -/
lemma ellipticLaplaceCoeffs_one : ellipticLaplaceCoeffs X E 1 = 0 := by rfl

/-- At every `ξ ≠ 0`, `(1, -i) ∈ EuclideanSpace ℂ (Fin 2)` is an eigenvector of
`Complex.I • calderonCompanion (ellipticLaplaceCoeffs X E)` with real eigenvalue `‖ξ‖`. -/
theorem eigenvalue_I_smul_calderonCompanion_ellipticLaplaceCoeffs
    (x : X) {ξ : E} (hξ : ξ ≠ 0) :
    (Complex.I • calderonCompanion (ellipticLaplaceCoeffs X E)).coefficient (x, ξ)
      (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 (-Complex.I)) =
      (‖ξ‖ : ℂ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 (-Complex.I)) := by
  set v : EuclideanSpace ℂ (Fin 2) :=
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 (-Complex.I)
  have hv0 : v 0 = 1 := by simp [v]
  have hv1 : v 1 = -Complex.I := by simp [v]
  ext j
  fin_cases j
  · change Complex.I *
        (((calderonCompanion (ellipticLaplaceCoeffs X E)).coefficient (x, ξ) v) 0) =
      (‖ξ‖ : ℂ) * v 0
    have hidx : (⟨(0 : Fin 2) + 1, by decide⟩ : Fin 2) = 1 := rfl
    rw [coefficient_calderonCompanion_apply_of_lt _ x hξ v 0 (by decide), hidx, hv0, hv1]
    linear_combination -(‖ξ‖ : ℂ) * Complex.I_sq
  · change Complex.I *
        (((calderonCompanion (ellipticLaplaceCoeffs X E)).coefficient (x, ξ) v) 1) =
      (‖ξ‖ : ℂ) * v 1
    rw [coefficient_calderonCompanion_apply_of_add_one_eq _ x hξ v 1 (by decide),
      Fin.sum_univ_two]
    have ha0 : scalarValue (ellipticLaplaceCoeffs X E 0) x ξ = (‖ξ‖ : ℂ) ^ 2 := by
      simp [ellipticLaplaceCoeffs_zero, scalarValue_def, hξ, Real.rpow_ofNat, Complex.real_smul]
    have ha1 : scalarValue (ellipticLaplaceCoeffs X E 1) x ξ = 0 := by
      simp [ellipticLaplaceCoeffs_one, scalarValue_def]
    have hrpow : ((‖ξ‖ ^ (((0 : Fin 2) : ℝ) + 1 - (2 : ℕ)) : ℝ) : ℂ) *
        (‖ξ‖ : ℂ) ^ 2 = (‖ξ‖ : ℂ) := by
      have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hr : ‖ξ‖ ^ (((0 : Fin 2) : ℝ) + 1 - (2 : ℕ)) * ‖ξ‖ ^ 2 = ‖ξ‖ := by
        rw [show ((0 : Fin 2) : ℝ) + 1 - (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, sq,
          ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
      exact_mod_cast hr
    rw [ha0, ha1, hv0, hv1, mul_zero, zero_mul, add_zero, mul_one, hrpow]
    ring

variable (X E) in
/-- **Elliptic obstruction**: over any nontrivial real inner product frequency space `E`,
`Complex.I • calderonCompanion (ellipticLaplaceCoeffs X E)` is *not* symmetrizable hyperbolic. -/
theorem not_isSymmetrizableHyperbolic_I_smul_calderonCompanion_ellipticLaplaceCoeffs
    [Nontrivial E] :
    ¬(Complex.I • calderonCompanion (ellipticLaplaceCoeffs X E)).IsSymmetrizableHyperbolic := by
  intro hsym
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : E)
  let v : EuclideanSpace ℂ (Fin 2) :=
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 (-Complex.I)
  have hv : v ≠ 0 := by
    intro h0
    have h1 : v 0 = 0 := by simp [h0]
    simp [v] at h1
  have hre := hsym.re_eigenvalue_eq_zero (x := (0 : X)) hξ₀ hv
    (eigenvalue_I_smul_calderonCompanion_ellipticLaplaceCoeffs 0 hξ₀)
  rw [Complex.ofReal_re, norm_eq_zero] at hre
  exact hξ₀ hre

variable (X E) in
/-- Non-tautology witness for `IsStrictlyHyperbolicScalarWith`: over any nontrivial real inner
product frequency space `E`, `ellipticLaplaceCoeffs X E` is not strictly hyperbolic for any
characteristic root family `lam`. -/
theorem not_isStrictlyHyperbolicScalarWith_ellipticLaplaceCoeffs [Nontrivial E]
    (lam : Fin 2 → HomogeneousSymbol X E ℂ ℂ 1) :
    ¬IsStrictlyHyperbolicScalarWith (ellipticLaplaceCoeffs X E) lam :=
  fun h ↦ not_isSymmetrizableHyperbolic_I_smul_calderonCompanion_ellipticLaplaceCoeffs X E
    h.isSymmetrizableHyperbolic_I_smul_calderonCompanion

variable (X E) in
/-- Second-order (`m = 2`) double-characteristic parabolic scalar symbol family (`a_2 = 0`,
`a_1 = 0`, with principal characteristic polynomial `τ ^ 2`). -/
noncomputable def parabolicDoubleCharCoeffs :
    (j : Fin 2) → HomogeneousSymbol X E ℂ ℂ ((2 : ℝ) - (j : ℕ)) :=
  fun _ ↦ 0

variable (X E) in
/-- Definitional unfolding of `parabolicDoubleCharCoeffs`. -/
lemma parabolicDoubleCharCoeffs_def :
    parabolicDoubleCharCoeffs X E = fun _ ↦ 0 := by rfl

/-- The principal characteristic polynomial of `parabolicDoubleCharCoeffs X E` is `τ ^ 2`. -/
@[simp] theorem charPolyEval_parabolicDoubleCharCoeffs (x : X) (τ : ℂ) (ξ : E) :
    charPolyEval (parabolicDoubleCharCoeffs X E) x τ ξ = τ ^ 2 := by
  simp [charPolyEval_def, parabolicDoubleCharCoeffs, scalarValue_def]

variable (X E) in
/-- The Calderón companion evolution symbol of `parabolicDoubleCharCoeffs X E` is the `2 × 2`
Lax–Mizohata nilpotent Jordan-block symbol `jordanNilpotentSymbol X E`. -/
@[simp] theorem I_smul_calderonCompanion_parabolicDoubleCharCoeffs_eq_jordanNilpotentSymbol :
    Complex.I •
      calderonCompanion (parabolicDoubleCharCoeffs X E) = jordanNilpotentSymbol X E := by
  refine ext_of_ne_zero fun x ξ hξ ↦ ?_
  ext v j
  fin_cases j
  · change Complex.I *
        (((calderonCompanion (parabolicDoubleCharCoeffs X E)).coefficient (x, ξ) v) 0) =
      ((jordanNilpotentSymbol X E).coefficient (x, ξ) v) 0
    rw [coefficient_calderonCompanion_apply_of_lt _ x hξ v 0 (by decide),
      coefficient_jordanNilpotentSymbol_apply]
    simp [mul_assoc]
  · change Complex.I *
        (((calderonCompanion (parabolicDoubleCharCoeffs X E)).coefficient (x, ξ) v) 1) =
      ((jordanNilpotentSymbol X E).coefficient (x, ξ) v) 1
    rw [coefficient_calderonCompanion_apply_of_add_one_eq _ x hξ v 1 (by decide),
      coefficient_jordanNilpotentSymbol_apply]
    simp [parabolicDoubleCharCoeffs, scalarValue_def]

variable (X E) in
/-- **Parabolic double-characteristic obstruction**: over any nontrivial real inner product
frequency space `E`, `Complex.I • calderonCompanion (parabolicDoubleCharCoeffs X E)` is *not*
symmetrizable hyperbolic. -/
theorem not_isSymmetrizableHyperbolic_I_smul_calderonCompanion_parabolicDoubleCharCoeffs
    [Nontrivial E] :
    ¬(Complex.I •
      calderonCompanion (parabolicDoubleCharCoeffs X E)).IsSymmetrizableHyperbolic := by
  rw [I_smul_calderonCompanion_parabolicDoubleCharCoeffs_eq_jordanNilpotentSymbol]
  exact not_isSymmetrizableHyperbolic_jordanNilpotentSymbol X E

variable (X E) in
/-- Non-tautology witness for `IsStrictlyHyperbolicScalarWith`: over any nontrivial real inner
product frequency space `E`, `parabolicDoubleCharCoeffs X E` (`τ ^ 2`) is not strictly hyperbolic
for any characteristic root family `lam`. -/
theorem not_isStrictlyHyperbolicScalarWith_parabolicDoubleCharCoeffs [Nontrivial E]
    (lam : Fin 2 → HomogeneousSymbol X E ℂ ℂ 1) :
    ¬IsStrictlyHyperbolicScalarWith (parabolicDoubleCharCoeffs X E) lam :=
  fun h ↦ not_isSymmetrizableHyperbolic_I_smul_calderonCompanion_parabolicDoubleCharCoeffs X E
    h.isSymmetrizableHyperbolic_I_smul_calderonCompanion
end AcousticEllipticParabolic

end TauCeti.HomogeneousSymbol
