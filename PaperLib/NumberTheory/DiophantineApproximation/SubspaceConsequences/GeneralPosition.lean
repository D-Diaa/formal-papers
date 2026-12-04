module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import TauCeti.NumberTheory.Height.ProjectiveTuple

import Mathlib.Data.Fin.Tuple.Sort

/-!
# General-Position Families of Linear Forms, Coefficient Norms, and Ratio Sorting

Under standard Lean axioms, general-position predicate `LinearMap.IsInGeneralPosition`,
coefficient supremum norm
`LinearMap.absNorm`, absolute multiplicative projective Weil height `LinearMap.absMulHeight`,
normalized evaluation ratio `LinearMap.normRatio`, and the local general-position ratio-sorting
theorem `LinearMap.IsInGeneralPosition.exists_subset_prod_normRatio_le`.

## Main declarations

- **General position (`LinearMap`)**:
  `IsInGeneralPosition`, `isInGeneralPosition_iff`,
  `IsInGeneralPosition.linearIndependent_of_card_le`, `IsInGeneralPosition.ne_zero`,
  `IsInGeneralPosition.of_linearIndependent`, `isInGeneralPosition_threeForms_finTwo`,
  `not_isInGeneralPosition_repeated_finTwo`, `exists_nontrivial_isInGeneralPosition`,
  `exists_nontrivial_not_isInGeneralPosition`.
- **Linear-form coefficient norms & heights (`LinearMap`)**:
  `absNorm`, `absNorm_def`, `absNorm_nonneg`, `absNorm_zero`, `absNorm_neg`, `absNorm_smul`,
  `le_absNorm`, `absNorm_proj`, `absNorm_pos_of_ne_zero`, `apply_le_mul`,
  `absMulHeight`, `absMulHeight_def`, `one_le_absMulHeight`, `absMulHeight_pos`,
  `absMulHeight_zero`, `absMulHeight_smul`.
- **Normalized evaluation ratios & general-position sorting (`LinearMap`)**:
  `normRatio`, `normRatio_def`, `normRatio_nonneg`, `normRatio_zero_left`, `normRatio_zero_right`,
  `normRatio_smul_right`, `normRatio_le_card`, `normRatio_le_mul_min`,
  `IsInGeneralPosition.exists_pos_le_normRatio_of_card_eq`,
  `IsInGeneralPosition.exists_subset_prod_normRatio_le`.
-/

public section

open AbsoluteValue Finset Module Real

namespace LinearMap

section GeneralPosition

variable {E ι I : Type*} [Field E] [Fintype ι]

/-- A family `L : I → Module.Dual E (ι → E)` of `E`-linear forms on `E^ι` is in **general
position** if every subfamily of cardinality at most `Fintype.card ι` is `E`-linearly
independent. -/
def IsInGeneralPosition (L : I → Module.Dual E (ι → E)) : Prop :=
  ∀ J : Finset I, J.card ≤ Fintype.card ι → LinearIndependent E (fun j : J ↦ L j)

/-- Equivalence characterization of `LinearMap.IsInGeneralPosition`. -/
@[grind =]
theorem isInGeneralPosition_iff (L : I → Module.Dual E (ι → E)) :
    IsInGeneralPosition L ↔
      ∀ J : Finset I, J.card ≤ Fintype.card ι → LinearIndependent E (fun j : J ↦ L j) :=
  Iff.rfl

/-- Any subfamily of cardinality at most `Fintype.card ι` in a general-position family is linearly
independent. -/
theorem IsInGeneralPosition.linearIndependent_of_card_le {L : I → Module.Dual E (ι → E)}
    (hL : IsInGeneralPosition L) {J : Finset I} (hJ : J.card ≤ Fintype.card ι) :
    LinearIndependent E (fun j : J ↦ L j) :=
  hL J hJ

/-- Over a nonempty coordinate type `ι`, every linear form in a general-position family is
nonzero. -/
theorem IsInGeneralPosition.ne_zero [Nonempty ι] {L : I → Module.Dual E (ι → E)}
    (hL : IsInGeneralPosition L) (i : I) : L i ≠ 0 :=
  (hL {i} (by simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := ι)))).ne_zero
    ⟨i, Finset.mem_singleton_self i⟩

/-- Any linearly independent family of linear forms is in general position. -/
theorem IsInGeneralPosition.of_linearIndependent {L : I → Module.Dual E (ι → E)}
    (hL : LinearIndependent E L) : IsInGeneralPosition L :=
  fun _ _ ↦ hL.comp Subtype.val Subtype.val_injective

/-- Concrete positive witness: the three linear forms `{X₀, X₁, X₀ + X₁}` on `ℚ^2` are in general
position. -/
theorem isInGeneralPosition_threeForms_finTwo :
    IsInGeneralPosition
      (![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0,
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1,
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0 +
          LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1] :
        Fin 3 → Module.Dual ℚ (Fin 2 → ℚ)) := by
  intro J hJ
  set L : Fin 3 → Module.Dual ℚ (Fin 2 → ℚ) :=
    ![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0,
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1,
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0 +
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1]
  have hpair (a b : Fin 3) (hab : a ≠ b) : LinearIndependent ℚ ![L a, L b] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have h0 := LinearMap.congr_fun hc ![1, 0]
    have h1 := LinearMap.congr_fun hc ![0, 1]
    simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at h0 h1
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (simp only [L, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, LinearMap.proj_apply, LinearMap.add_apply,
          mul_one, mul_zero, add_zero, zero_add] at h0 h1
         fin_cases i <;> dsimp <;> linarith)
  have hcard : J.card ≤ 2 := by simpa using hJ
  have hJsub : ∃ a b : Fin 3, a ≠ b ∧ ∀ x ∈ J, x = a ∨ x = b := by
    by_cases h0 : (0 : Fin 3) ∉ J
    · exact ⟨1, 2, by decide, fun x hx ↦ by fin_cases x <;> simp_all⟩
    · by_cases h1 : (1 : Fin 3) ∉ J
      · exact ⟨0, 2, by decide, fun x hx ↦ by fin_cases x <;> simp_all⟩
      · have h2 : (2 : Fin 3) ∉ J := fun h2 ↦ by
          push Not at h0 h1
          have := Finset.card_le_card (show (Finset.univ : Finset (Fin 3)) ⊆ J from
            fun x _ ↦ by fin_cases x <;> assumption)
          simp at this; omega
        exact ⟨0, 1, by decide, fun x hx ↦ by fin_cases x <;> simp_all⟩
  obtain ⟨a, b, hab, hmem⟩ := hJsub
  let idx : J → Fin 2 := fun x ↦ if x.1 = a then 0 else 1
  have hinj : Function.Injective idx := fun x y hxy ↦ Subtype.ext <| by
    rcases hmem x.1 x.2 with hx | hx <;> rcases hmem y.1 y.2 with hy | hy
    · exact hx.trans hy.symm
    · simp [idx, hx, hy, hab.symm] at hxy
    · simp [idx, hx, hy, hab.symm] at hxy
    · exact hx.trans hy.symm
  have hcomp : (fun x : J ↦ L x) = ![L a, L b] ∘ idx := by
    funext x; rcases hmem x.1 x.2 with hx | hx <;> simp [idx, hx, hab.symm]
  rw [hcomp]
  exact (hpair a b hab).comp idx hinj

/-- Concrete negative witness: the repeated family `{X₀, X₀}` on `ℚ^2` is not in general
position. -/
theorem not_isInGeneralPosition_repeated_finTwo :
    ¬ IsInGeneralPosition
      (![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0,
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0] :
        Fin 2 → Module.Dual ℚ (Fin 2 → ℚ)) := fun hGP ↦ by
  have hli := hGP Finset.univ (by simp)
  exact absurd (congrArg Subtype.val (hli.injective
    (show (fun j : (Finset.univ : Finset (Fin 2)) ↦
        (![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0,
          LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0] :
          Fin 2 → Module.Dual ℚ (Fin 2 → ℚ)) j) ⟨0, Finset.mem_univ _⟩ =
      (fun j : (Finset.univ : Finset (Fin 2)) ↦
        (![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0,
          LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0] :
          Fin 2 → Module.Dual ℚ (Fin 2 → ℚ)) j) ⟨1, Finset.mem_univ _⟩ from rfl))) (by decide)

/-- Non-vacuity witness: `LinearMap.IsInGeneralPosition` is satisfiable on a nontrivial vector
space with strictly more forms than the dimension. -/
theorem exists_nontrivial_isInGeneralPosition :
    ∃ (E ι I : Type) (_ : Field E) (_ : Fintype ι) (_ : Nontrivial (ι → E))
      (L : I → Module.Dual E (ι → E)), IsInGeneralPosition L :=
  ⟨ℚ, Fin 2, Fin 3, inferInstance, inferInstance, inferInstance,
    ![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0,
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1,
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0 +
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1],
    isInGeneralPosition_threeForms_finTwo⟩

/-- Non-tautology witness: `LinearMap.IsInGeneralPosition` can fail on a nontrivial vector space.
-/
theorem exists_nontrivial_not_isInGeneralPosition :
    ∃ (E ι I : Type) (_ : Field E) (_ : Fintype ι) (_ : Nontrivial (ι → E))
      (L : I → Module.Dual E (ι → E)), ¬ IsInGeneralPosition L :=
  ⟨ℚ, Fin 2, Fin 2, inferInstance, inferInstance, inferInstance,
    ![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0,
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0],
    not_isInGeneralPosition_repeated_finTwo⟩

end GeneralPosition

section AbsNorm

variable {E ι : Type*} [CommSemiring E]

/-- The $w$-supremum coefficient norm $\lVert \varphi \rVert_w = \sup_{j \in \iota} w(\varphi(e_j))$
of a linear form $\varphi : (\iota \to E) \to_E E$ with respect to an absolute value `w` on `E`. -/
noncomputable def absNorm (w : AbsoluteValue E ℝ) (φ : Module.Dual E (ι → E)) : ℝ := by
  classical
  exact ⨆ j : ι, w (φ (Pi.single j 1))

/-- Unfolding equation for `LinearMap.absNorm`. -/
theorem absNorm_def [DecidableEq ι] (w : AbsoluteValue E ℝ) (φ : Module.Dual E (ι → E)) :
    absNorm w φ = ⨆ j : ι, w (φ (Pi.single j 1)) := by
  dsimp only [absNorm]; congr!

/-- The coefficient supremum norm `absNorm w φ` is non-negative. -/
theorem absNorm_nonneg (w : AbsoluteValue E ℝ) (φ : Module.Dual E (ι → E)) :
    0 ≤ absNorm w φ := by
  classical
  rw [absNorm_def]; exact Real.iSup_nonneg fun _ ↦ w.nonneg _

/-- The coefficient supremum norm of the zero linear form is `0`. -/
@[simp]
theorem absNorm_zero (w : AbsoluteValue E ℝ) : absNorm w (0 : Module.Dual E (ι → E)) = 0 := by
  classical
  rw [absNorm_def]
  exact le_antisymm (Real.iSup_le (fun _ ↦ by simp) le_rfl) (Real.iSup_nonneg fun _ ↦ w.nonneg _)

/-- Negating a linear form preserves its coefficient supremum norm `absNorm`. -/
@[simp]
theorem absNorm_neg {E' : Type*} [CommRing E'] (w : AbsoluteValue E' ℝ)
    (φ : Module.Dual E' (ι → E')) : absNorm w (-φ) = absNorm w φ := by
  classical
  simp [absNorm_def]

/-- Homogeneity of `absNorm` under scalar multiplication: `absNorm w (c • φ) = w c * absNorm w φ`.
-/
theorem absNorm_smul (w : AbsoluteValue E ℝ) (c : E) (φ : Module.Dual E (ι → E)) :
    absNorm w (c • φ) = w c * absNorm w φ := by
  classical
  simp only [absNorm_def, LinearMap.smul_apply, smul_eq_mul, map_mul,
    Real.mul_iSup_of_nonneg (w.nonneg c)]

/-- Each basis coefficient norm `w (φ (Pi.single j 1))` is bounded above by `absNorm w φ`. -/
theorem le_absNorm [Finite ι] [DecidableEq ι] (w : AbsoluteValue E ℝ)
    (φ : Module.Dual E (ι → E)) (j : ι) : w (φ (Pi.single j 1)) ≤ absNorm w φ := by
  rw [absNorm_def]
  exact le_ciSup (f := fun k : ι ↦ w (φ (Pi.single k 1))) (Finite.bddAbove_range _) j

/-- The `i`-th coordinate projection linear form has `absNorm` equal to `1`. -/
@[simp]
theorem absNorm_proj [Nontrivial E] [Finite ι] (w : AbsoluteValue E ℝ) (i : ι) :
    absNorm w (LinearMap.proj (R := E) (φ := fun _ : ι ↦ E) i) = 1 := by
  classical
  have hge : 1 ≤ absNorm w (LinearMap.proj (R := E) (φ := fun _ : ι ↦ E) i) := by
    simpa [map_one] using le_absNorm w (LinearMap.proj (R := E) (φ := fun _ : ι ↦ E) i) i
  refine le_antisymm ?_ hge
  rw [absNorm_def]
  refine Real.iSup_le (fun j ↦ ?_) zero_le_one
  by_cases hji : j = i
  · subst hji; simp [map_one]
  · simp [Pi.single_eq_of_ne (Ne.symm hji)]

/-- Every nonzero linear form on a finite coordinate space has strictly positive `absNorm`. -/
theorem absNorm_pos_of_ne_zero [Finite ι] (w : AbsoluteValue E ℝ)
    {φ : Module.Dual E (ι → E)} (hφ : φ ≠ 0) : 0 < absNorm w φ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hex : ∃ j : ι, φ (Pi.single j 1) ≠ 0 := by
    by_contra h; push Not at h
    refine hφ (LinearMap.ext fun x ↦ ?_)
    rw [show x = ∑ j : ι, x j • Pi.single j (1 : E) by
      ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    simp [h]
  obtain ⟨j₀, hj₀⟩ := hex
  exact (w.pos hj₀).trans_le (le_absNorm w φ j₀)

/-- Cauchy–triangle upper bound `w (φ x) ≤ (#ι) * absNorm w φ * (⨆ j, w (x j))`. -/
theorem apply_le_mul [Fintype ι] (w : AbsoluteValue E ℝ) (φ : Module.Dual E (ι → E))
    (x : ι → E) : w (φ x) ≤ (Fintype.card ι : ℝ) * absNorm w φ * ⨆ j : ι, w (x j) := by
  classical
  have hsum_le : ∀ (s : Finset ι) (f : ι → E), w (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w (f j) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (w.add_le _ _).trans (by gcongr)
  have hx : x = ∑ j : ι, x j • Pi.single j (1 : E) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  calc w (∑ j : ι, φ (x j • Pi.single j 1))
      ≤ ∑ j : ι, w (φ (x j • Pi.single j 1)) := hsum_le Finset.univ _
    _ = ∑ j : ι, w (φ (Pi.single j 1)) * w (x j) := Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, smul_eq_mul, map_mul, mul_comm]
    _ ≤ ∑ _j : ι, absNorm w φ * ⨆ k : ι, w (x k) := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (le_absNorm w φ j)
          (le_ciSup (f := fun k : ι ↦ w (x k)) (Finite.bddAbove_range _) j)
          (w.nonneg _) (absNorm_nonneg w φ)
    _ = (Fintype.card ι : ℝ) * absNorm w φ * ⨆ j : ι, w (x j) := by simp [mul_assoc]

end AbsNorm

section AbsMulHeight

variable {E ι : Type*} [Field E] [CharZero E] [Finite ι]

/-- The absolute multiplicative projective Weil height of a linear form `φ : Module.Dual E (ι → E)`,
defined as the absolute projective tuple height of its coefficient vector
`j ↦ φ (Pi.single j 1)`. -/
noncomputable def absMulHeight (φ : Module.Dual E (ι → E)) : ℝ := by
  classical
  exact TauCeti.absoluteProjectiveTupleHeight (fun j : ι ↦ φ (Pi.single j 1))

/-- Unfolding equation for `LinearMap.absMulHeight`. -/
theorem absMulHeight_def [DecidableEq ι] (φ : Module.Dual E (ι → E)) :
    absMulHeight φ = TauCeti.absoluteProjectiveTupleHeight (fun j : ι ↦ φ (Pi.single j 1)) := by
  dsimp only [absMulHeight]; congr!

/-- The absolute multiplicative projective height of a linear form is at least `1`. -/
theorem one_le_absMulHeight (φ : Module.Dual E (ι → E)) : 1 ≤ absMulHeight φ := by
  classical
  rw [absMulHeight_def]; exact TauCeti.one_le_absoluteProjectiveTupleHeight _

/-- The absolute multiplicative projective height of a linear form is strictly positive. -/
theorem absMulHeight_pos (φ : Module.Dual E (ι → E)) : 0 < absMulHeight φ :=
  zero_lt_one.trans_le (one_le_absMulHeight φ)

/-- The absolute multiplicative projective height of the zero linear form is `1`. -/
@[simp]
theorem absMulHeight_zero : absMulHeight (0 : Module.Dual E (ι → E)) = 1 := by
  classical
  rw [absMulHeight_def]; exact TauCeti.absoluteProjectiveTupleHeight_zero

/-- Projective invariance of `LinearMap.absMulHeight` under scaling by a nonzero algebraic scalar
`c : E`. -/
theorem absMulHeight_smul (φ : Module.Dual E (ι → E)) {c : E} (hc : c ≠ 0)
    (hcalg : IsAlgebraic ℚ c) : absMulHeight (c • φ) = absMulHeight φ := by
  classical
  rw [absMulHeight_def, absMulHeight_def,
    show (fun j : ι ↦ (c • φ) (Pi.single j 1)) = c • fun j : ι ↦ φ (Pi.single j 1) by
      ext j; simp [Pi.smul_apply, smul_eq_mul],
    TauCeti.absoluteProjectiveTupleHeight_smul _ hc hcalg]

end AbsMulHeight

section NormRatio

variable {E ι : Type*} [CommSemiring E]

/-- Normalized evaluation ratio
`w (φ x) / (LinearMap.absNorm w φ * ⨆ j, w (x j))` of a linear form `φ` at a vector `x`. -/
noncomputable def normRatio (w : AbsoluteValue E ℝ) (φ : Module.Dual E (ι → E))
    (x : ι → E) : ℝ :=
  w (φ x) / (absNorm w φ * ⨆ j : ι, w (x j))

/-- Unfolding equation for `LinearMap.normRatio`. -/
theorem normRatio_def (w : AbsoluteValue E ℝ) (φ : Module.Dual E (ι → E)) (x : ι → E) :
    normRatio w φ x = w (φ x) / (absNorm w φ * ⨆ j : ι, w (x j)) := by rfl

/-- The normalized evaluation ratio `normRatio w φ x` is non-negative. -/
theorem normRatio_nonneg (w : AbsoluteValue E ℝ) (φ : Module.Dual E (ι → E)) (x : ι → E) :
    0 ≤ normRatio w φ x :=
  div_nonneg (w.nonneg _) (mul_nonneg (absNorm_nonneg w φ) (Real.iSup_nonneg fun _ ↦ w.nonneg _))

/-- The normalized evaluation ratio of the zero linear form is `0`. -/
@[simp]
theorem normRatio_zero_left (w : AbsoluteValue E ℝ) (x : ι → E) :
    normRatio w (0 : Module.Dual E (ι → E)) x = 0 := by simp [normRatio_def]

/-- The normalized evaluation ratio at the zero vector is `0`. -/
@[simp]
theorem normRatio_zero_right (w : AbsoluteValue E ℝ) (φ : Module.Dual E (ι → E)) :
    normRatio w φ 0 = 0 := by simp [normRatio_def]

/-- Projective scale invariance of `normRatio` under nonzero scalar multiplication of `x`. -/
theorem normRatio_smul_right {F : Type*} [Field F] (w : AbsoluteValue F ℝ)
    (φ : Module.Dual F (ι → F)) {c : F} (hc : c ≠ 0) (x : ι → F) :
    normRatio w φ (c • x) = normRatio w φ x := by
  simp only [normRatio_def, map_smul, smul_eq_mul, map_mul, Pi.smul_apply,
    ← Real.mul_iSup_of_nonneg (w.nonneg c)]
  rw [mul_left_comm (absNorm w φ) (w c), mul_div_mul_left _ _ (w.pos hc).ne']

/-- Upper bound `normRatio w φ x ≤ Fintype.card ι`. -/
theorem normRatio_le_card [Fintype ι] (w : AbsoluteValue E ℝ) (φ : Module.Dual E (ι → E))
    (x : ι → E) : normRatio w φ x ≤ Fintype.card ι := by
  rw [normRatio_def]
  by_cases hden : absNorm w φ * ⨆ j : ι, w (x j) = 0
  · rw [hden, div_zero]; exact Nat.cast_nonneg _
  · have hpos : 0 < absNorm w φ * ⨆ j : ι, w (x j) :=
      lt_of_le_of_ne (mul_nonneg (absNorm_nonneg w φ) (Real.iSup_nonneg fun _ ↦ w.nonneg _))
        (Ne.symm hden)
    rw [div_le_iff₀ hpos, ← mul_assoc]; exact apply_le_mul w φ x

/-- Bound `normRatio w φ x ≤ (Fintype.card ι : ℝ) * min 1 (normRatio w φ x)` comparing the
untruncated and `1`-truncated normalized ratios. -/
theorem normRatio_le_mul_min [Fintype ι] [Nonempty ι] (w : AbsoluteValue E ℝ)
    (φ : Module.Dual E (ι → E)) (x : ι → E) :
    normRatio w φ x ≤ (Fintype.card ι : ℝ) * min 1 (normRatio w φ x) := by
  rcases le_total 1 (normRatio w φ x) with h1 | h1
  · rw [min_eq_left h1, mul_one]; exact normRatio_le_card w φ x
  · rw [min_eq_right h1]
    have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hcard (normRatio_nonneg w φ x))

end NormRatio

section GeneralPositionSorting

private lemma iSup_pos_of_ne_zero {F ι : Type*} [Field F] [Finite ι] (w : AbsoluteValue F ℝ)
    {x : ι → F} (hx : x ≠ 0) : 0 < ⨆ j : ι, w (x j) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  exact (w.pos hj₀).trans_le (le_ciSup (f := fun j : ι ↦ w (x j)) (Finite.bddAbove_range _) j₀)

private lemma absNorm_mul_normRatio_mul_iSup {F ι : Type*} [Field F] [Finite ι]
    (w : AbsoluteValue F ℝ) {φ : Module.Dual F (ι → F)} (hφ : φ ≠ 0) (x : ι → F) :
    absNorm w φ * (normRatio w φ x * ⨆ j : ι, w (x j)) = w (φ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hφ0 : absNorm w φ ≠ 0 := (absNorm_pos_of_ne_zero w hφ).ne'
    have hx0 : (⨆ j : ι, w (x j)) ≠ 0 := (iSup_pos_of_ne_zero w hx).ne'
    rw [normRatio_def]; field_simp

/-- Uniform positive lower bound on the maximum `normRatio` over every `(#ι)`-element subfamily of
a general-position family of linear forms on `F^ι`. -/
theorem IsInGeneralPosition.exists_pos_le_normRatio_of_card_eq {F ι I : Type*} [Field F]
    [Fintype ι] [Nonempty ι] [Finite I] (w : AbsoluteValue F ℝ)
    {L : I → Module.Dual F (ι → F)} (hGP : IsInGeneralPosition L) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      ∀ J : Finset I, J.card = Fintype.card ι →
        ∀ {x : ι → F}, x ≠ 0 → ∃ i ∈ J, γ ≤ normRatio w (L i) x := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have hsingle : ∀ J : Finset I, J.card = Fintype.card ι →
      ∃ γJ : ℝ, 0 < γJ ∧ γJ ≤ 1 ∧
        ∀ {x : ι → F}, x ≠ 0 → ∃ i ∈ J, γJ ≤ normRatio w (L i) x := fun J hJ ↦ by
    have hJne : J.Nonempty := Finset.card_pos.mp (hJ.symm ▸ Fintype.card_pos (α := ι))
    have : Nonempty J := hJne.to_subtype
    have hLI : LinearIndependent F (fun i : J ↦ L i) := hGP.linearIndependent_of_card_le hJ.le
    have hdim : Fintype.card J = Module.finrank F (Module.Dual F (ι → F)) := by
      rw [Fintype.card_coe, hJ, Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card]
    let B := basisOfLinearIndependentOfCardEqFinrank hLI hdim
    let M : ℝ := 1 + ∑ j : ι, ∑ i : J,
      w (B.repr (LinearMap.proj (R := F) j) i) * absNorm w (L i)
    have hM1 : 1 ≤ M := by
      have : 0 ≤ ∑ j : ι, ∑ i : J,
          w (B.repr (LinearMap.proj (R := F) j) i) * absNorm w (L i) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦
          mul_nonneg (w.nonneg _) (absNorm_nonneg w (L i))
      linarith
    have hMpos : 0 < M := zero_lt_one.trans_le hM1
    refine ⟨M⁻¹, inv_pos.mpr hMpos, inv_le_one_of_one_le₀ hM1, fun {x} hx ↦ ?_⟩
    obtain ⟨i₀, hi₀, hmax⟩ := J.exists_max_image (fun i ↦ normRatio w (L i) x) hJne
    refine ⟨i₀, hi₀, ?_⟩
    have hx_pos : 0 < ⨆ j : ι, w (x j) := iSup_pos_of_ne_zero w hx
    have hsup_le : (⨆ j : ι, w (x j)) ≤ M * (normRatio w (L i₀) x * ⨆ j : ι, w (x j)) := by
      refine ciSup_le fun j ↦ ?_
      have hj_eq : x j = ∑ i : J, B.repr (LinearMap.proj (R := F) j) i * L i x := by
        simpa [B, coe_basisOfLinearIndependentOfCardEqFinrank, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul] using
          LinearMap.congr_fun (B.sum_repr (LinearMap.proj (R := F) j)).symm x
      rw [hj_eq]
      calc w (∑ i : J, B.repr (LinearMap.proj (R := F) j) i * L i x)
          ≤ ∑ i : J, w (B.repr (LinearMap.proj (R := F) j) i * L i x) := w.sum_le _ _
        _ = ∑ i : J, (w (B.repr (LinearMap.proj (R := F) j) i) * absNorm w (L i)) *
              (normRatio w (L i) x * ⨆ k : ι, w (x k)) := Finset.sum_congr rfl fun i _ ↦ by
            rw [map_mul, mul_assoc, absNorm_mul_normRatio_mul_iSup w (hGP.ne_zero i) x]
        _ ≤ ∑ i : J, (w (B.repr (LinearMap.proj (R := F) j) i) * absNorm w (L i)) *
              (normRatio w (L i₀) x * ⨆ k : ι, w (x k)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hmax i.1 i.2) hx_pos.le)
              (mul_nonneg (w.nonneg _) (absNorm_nonneg w (L i)))
        _ = (∑ i : J, w (B.repr (LinearMap.proj (R := F) j) i) * absNorm w (L i)) *
              (normRatio w (L i₀) x * ⨆ k : ι, w (x k)) := (Finset.sum_mul _ _ _).symm
        _ ≤ M * (normRatio w (L i₀) x * ⨆ k : ι, w (x k)) := by
            have hj_le : (∑ i : J, w (B.repr (LinearMap.proj (R := F) j) i) * absNorm w (L i)) ≤
                M := by
              have hle := Finset.single_le_sum
                (f := fun j' : ι ↦ ∑ i : J,
                  w (B.repr (LinearMap.proj (R := F) j') i) * absNorm w (L i))
                (fun _ _ ↦ Finset.sum_nonneg fun i _ ↦
                  mul_nonneg (w.nonneg _) (absNorm_nonneg w (L i))) (Finset.mem_univ j)
              linarith
            exact mul_le_mul_of_nonneg_right hj_le
              (mul_nonneg (normRatio_nonneg w (L i₀) x) hx_pos.le)
    rw [inv_le_iff_one_le_mul₀' hMpos]
    exact le_of_mul_le_mul_right (by linarith [hsup_le]) hx_pos
  let γFun : Finset I → ℝ := fun J ↦
    if hJ : J.card = Fintype.card ι then (hsingle J hJ).choose else 1
  let γSet : Finset ℝ := insert 1 ((Finset.univ.powersetCard (Fintype.card ι)).image γFun)
  let γ : ℝ := γSet.inf' (Finset.insert_nonempty 1 _) fun r ↦ r
  refine ⟨γ, ?_, Finset.inf'_le (fun r ↦ r) (Finset.mem_insert_self 1 _), fun J hJ {x} hx ↦ ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨J, hJmem, rfl⟩ := Finset.mem_image.mp hr'
      have hJ : J.card = Fintype.card ι := (Finset.mem_powersetCard.mp hJmem).2
      simpa [γFun, hJ] using (hsingle J hJ).choose_spec.1
  · obtain ⟨i, hi, hγJ⟩ := (hsingle J hJ).choose_spec.2.2 hx
    refine ⟨i, hi, le_trans ?_ hγJ⟩
    have hmem : γFun J ∈ γSet := Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem γFun (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ⟩))
    simpa [γFun, hJ] using Finset.inf'_le (fun r ↦ r) hmem

/-- **Under standard Lean axioms, general-position local ratio-sorting theorem**: given
`Fintype.card ι ≤ Fintype.card I` linear forms `L : I → Module.Dual F (ι → F)` in general position
and an absolute value `w` on `F`, there exists a constant `C > 0` depending only on `(w, L)` such
that for every nonzero `x : ι → F`, there exists a `(#ι)`-element subset `J : Finset I` (hence
linearly independent) satisfying
`∏ i ∈ J, normRatio w (L i) x ≤ C * ∏ i : I, min 1 (normRatio w (L i) x)`. -/
theorem IsInGeneralPosition.exists_subset_prod_normRatio_le {F ι I : Type*} [Field F]
    [Fintype ι] [Nonempty ι] [Fintype I] (w : AbsoluteValue F ℝ)
    {L : I → Module.Dual F (ι → F)} (hGP : IsInGeneralPosition L)
    (hcard : Fintype.card ι ≤ Fintype.card I) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x : ι → F}, x ≠ 0 →
        ∃ J : Finset I, J.card = Fintype.card ι ∧
          ∏ i ∈ J, normRatio w (L i) x ≤ C * ∏ i : I, min 1 (normRatio w (L i) x) := by
  classical
  obtain ⟨γ, hγ_pos, hγ_le1, hγ⟩ := hGP.exists_pos_le_normRatio_of_card_eq w
  let n : ℕ := Fintype.card ι
  let q : ℕ := Fintype.card I
  have hn_pos : 0 < n := Fintype.card_pos
  refine ⟨(n : ℝ) ^ n * (γ⁻¹) ^ (q - n), by positivity, fun {x} hx ↦ ?_⟩
  let eI : Fin q ≃ I := (Fintype.equivFin I).symm
  let perm : Equiv.Perm (Fin q) := Tuple.sort fun k : Fin q ↦ normRatio w (L (eI k)) x
  let σ : Fin q ≃ I := perm.trans eI
  have hmono : Monotone fun k : Fin q ↦ normRatio w (L (σ k)) x :=
    Tuple.monotone_sort fun k : Fin q ↦ normRatio w (L (eI k)) x
  let S₀ : Finset (Fin q) := Finset.univ.map ⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩
  have hmem_S₀ : ∀ k : Fin q, k ∈ S₀ ↔ k.val < n := fun k ↦ by
    simp only [S₀, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩⟩
  let J₀ : Finset I := S₀.map σ.toEmbedding
  refine ⟨J₀, by simp [J₀, S₀], ?_⟩
  have hlarge : ∀ k ∈ Finset.univ \ S₀, 1 ≤ γ⁻¹ * min 1 (normRatio w (L (σ k)) x) := fun k hk ↦ by
    have hkn : n ≤ k.val := Nat.le_of_not_lt ((hmem_S₀ k).not.mp (Finset.mem_sdiff.mp hk).2)
    have hn1q : n - 1 ≤ q := by omega
    let Spre : Finset (Fin q) := Finset.univ.map ⟨Fin.castLE hn1q, Fin.castLE_injective hn1q⟩
    have hk_not : k ∉ Spre := fun hmem ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
      have : i.val = k.val := by simpa using congrArg Fin.val hi
      exact absurd i.isLt (by omega)
    let Jk : Finset I := (insert k Spre).map σ.toEmbedding
    have hJk_card : Jk.card = n := by
      rw [Finset.card_map, Finset.card_insert_of_notMem hk_not]; simp [Spre]; omega
    obtain ⟨i₁, hi₁, hγi₁⟩ := hγ Jk hJk_card hx
    obtain ⟨m, hmSk, rfl⟩ := Finset.mem_map.mp hi₁
    have hmk : m ≤ k := by
      rcases Finset.mem_insert.mp hmSk with rfl | hmPre
      · exact le_rfl
      · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmPre
        have : i.val = m.val := by simpa using congrArg Fin.val hi
        exact Fin.le_def.mpr (by omega)
    calc (1 : ℝ) = γ⁻¹ * γ := (inv_mul_cancel₀ hγ_pos.ne').symm
      _ ≤ γ⁻¹ * min 1 (normRatio w (L (σ k)) x) :=
          mul_le_mul_of_nonneg_left (le_min hγ_le1 (hγi₁.trans (hmono hmk)))
            (inv_nonneg.mpr hγ_pos.le)
  have hsmall_prod : ∏ k ∈ S₀, normRatio w (L (σ k)) x ≤
      (n : ℝ) ^ n * ∏ k ∈ S₀, min 1 (normRatio w (L (σ k)) x) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ normRatio_nonneg w _ x) fun k _ ↦
      normRatio_le_mul_min w (L (σ k)) x).trans_eq (by
      rw [Finset.prod_mul_distrib, Finset.prod_const]; simp [S₀, n])
  have hcard_sdiff : (Finset.univ \ S₀).card = q - n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ, Fintype.card_fin]
    simp [S₀, n]
  have hlarge_prod : (1 : ℝ) ≤
      (γ⁻¹) ^ (q - n) * ∏ k ∈ Finset.univ \ S₀, min 1 (normRatio w (L (σ k)) x) := by
    calc (1 : ℝ) = ∏ _k ∈ Finset.univ \ S₀, (1 : ℝ) := by simp
      _ ≤ ∏ k ∈ Finset.univ \ S₀, (γ⁻¹ * min 1 (normRatio w (L (σ k)) x)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) hlarge
      _ = (γ⁻¹) ^ (q - n) * ∏ k ∈ Finset.univ \ S₀, min 1 (normRatio w (L (σ k)) x) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_sdiff]
  have htot_eq : (∏ k ∈ Finset.univ \ S₀, min 1 (normRatio w (L (σ k)) x)) *
      (∏ k ∈ S₀, min 1 (normRatio w (L (σ k)) x)) =
      ∏ i : I, min 1 (normRatio w (L i) x) := by
    rw [Finset.prod_sdiff (Finset.subset_univ S₀)]
    exact Equiv.prod_comp σ fun i : I ↦ min 1 (normRatio w (L i) x)
  calc ∏ i ∈ J₀, normRatio w (L i) x
      = (∏ k ∈ S₀, normRatio w (L (σ k)) x) * 1 := by rw [mul_one, Finset.prod_map]; rfl
    _ ≤ ((n : ℝ) ^ n * ∏ k ∈ S₀, min 1 (normRatio w (L (σ k)) x)) *
          ((γ⁻¹) ^ (q - n) * ∏ k ∈ Finset.univ \ S₀, min 1 (normRatio w (L (σ k)) x)) :=
        mul_le_mul hsmall_prod hlarge_prod zero_le_one
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) n)
            (Finset.prod_nonneg fun k _ ↦ le_min zero_le_one (normRatio_nonneg w _ x)))
    _ = (n : ℝ) ^ n * (γ⁻¹) ^ (q - n) *
          ((∏ k ∈ Finset.univ \ S₀, min 1 (normRatio w (L (σ k)) x)) *
            (∏ k ∈ S₀, min 1 (normRatio w (L (σ k)) x))) := by ring
    _ = (n : ℝ) ^ n * (γ⁻¹) ^ (q - n) * ∏ i : I, min 1 (normRatio w (L i) x) := by rw [htot_eq]

end GeneralPositionSorting

end LinearMap
