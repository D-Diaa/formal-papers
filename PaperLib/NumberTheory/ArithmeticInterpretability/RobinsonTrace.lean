module

public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol

import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
import TauCeti.NumberTheory.LocalField.QuadraticForm.AnisotropicQuaternary
import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy
import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import TauCeti.NumberTheory.QuadraticForm.Global.HigherRank
import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary

/-!
# Hasse–Minkowski and Quaternion Trace Characterization for Julia Robinson's Theorem

This helper module establishes the quadratic-form core of the Poonen–Robinson quaternion-trace
proof of Julia Robinson's definability theorem for rings of algebraic integers in number fields:
1. **Hasse–Minkowski in ranks 3, 4, and 5** over every algebraic number field `K : Type`, deduced
   from `TauCeti`'s quadratic cyclic Hasse norm theorem and quaternary/higher-rank descent.
2. **Totally positive elements (`FirstOrder.Ring.IsTP`)**: characterization of nonzero sums of four
   squares as elements positive at every real place of `K`.
3. **Quaternion norm-1 trace predicate (`FirstOrder.Ring.QuatTrace`)**: local-global
   characterization of `t^2 + 4 a b x^2 = 4 + 4 a v^2 + 4 b w^2` in terms of nonsquareness of
   `t^2 - 4` at the finite places where the Hilbert symbol `(a, b)_v = -1`.

## Main declarations

- `FirstOrder.Ring.IsTP`, `FirstOrder.Ring.QuatTrace`, `FirstOrder.Ring.QuatDiff`:
  first-order arithmetic predicates used in the Poonen–Robinson formula.
- `FirstOrder.Ring.isTP_iff_forall_realPlace_pos`:
  sum-of-four-squares characterization of totally positive elements.
- `FirstOrder.Ring.quatTrace_iff_forall_hilbertSymbol`:
  local-global characterization of the quaternion norm-1 trace predicate.
-/

namespace FirstOrder.Ring

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  QuadraticMap TauCeti

section HasseMinkowski

/-- Given a nontrivial zero of a nondegenerate diagonal ternary form `c₀ X₀² + c₁ X₁² + c₂ X₂² = 0`
over a field of characteristic not two, `-c₂ / c₀` is represented by `x² - (-c₁ / c₀) y²`. -/
private lemma exists_sq_sub_mul_sq_of_ternary_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {c₀ c₁ c₂ : F} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) {X : Fin 3 → F}
    (hX0 : X ≠ 0) (hX : c₀ * (X 0 * X 0) + c₁ * (X 1 * X 1) + c₂ * (X 2 * X 2) = 0) :
    ∃ x y : F, -(c₂ / c₀) = x ^ 2 - (-(c₁ / c₀)) * y ^ 2 := by
  by_cases hX2 : X 2 = 0
  · have hX1 : X 1 ≠ 0 := by
      intro h1
      apply hX0
      funext i
      fin_cases i
      · have h0 : c₀ * (X 0 * X 0) = 0 := by simpa [h1, hX2] using hX
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hc₀
        · exact mul_self_eq_zero.mp h
      · exact h1
      · exact hX2
    have hX0' : X 0 ≠ 0 := by
      intro h0
      have h1 : c₁ * (X 1 * X 1) = 0 := by simpa [h0, hX2] using hX
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hc₁
      · exact hX1 (mul_self_eq_zero.mp h)
    set s : F := X 0 / X 1
    have hs0 : s ≠ 0 := div_ne_zero hX0' hX1
    have hs2 : s ^ 2 = -(c₁ / c₀) := by
      have h01 : c₀ * (X 0 * X 0) + c₁ * (X 1 * X 1) = 0 := by simpa [hX2] using hX
      simp only [s]
      field_simp [hc₀, hX1]
      linear_combination h01
    set a : F := -(c₂ / c₀)
    refine ⟨(a + 1) / 2, (a - 1) / (2 * s), ?_⟩
    rw [← hs2]
    field_simp [h2, hs0]
    ring
  · refine ⟨X 0 / X 2, X 1 / X 2, ?_⟩
    field_simp [hc₀, hX2]
    linear_combination -hX

/-- **Ternary Hasse–Minkowski theorem** for diagonal regular forms over any number field `L : Type`,
deduced from the quadratic cyclic Hasse norm theorem. -/
private lemma not_anisotropic_presentedForm_three {L : Type} [Field L] [NumberField L]
    (p : RegularFormPresentation L) (hp : p.1 = 3)
    (hloc : (presentedForm p).IsLocallyIsotropic) : ¬ (presentedForm p).Anisotropic := by
  obtain ⟨n, w⟩ := p
  dsimp only at hp
  subst hp
  rw [QuadraticForm.isLocallyIsotropic_iff] at hloc
  let d : L := -((w 1 : L) / (w 0 : L))
  let a : Lˣ := -(w 2 / w 0)
  by_cases hd : IsSquare d
  · obtain ⟨s, hs⟩ := hd
    refine (QuadraticMap.not_anisotropic_iff_exists _).mpr ⟨![s, 1, 0], ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h 1)
    · rw [presentedForm_apply, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, mul_one, add_zero]
      have hss : s * s = -((w 1 : L) / (w 0 : L)) := hs.symm
      rw [hss]
      have hw0 : (w 0 : L) ≠ 0 := (w 0).ne_zero
      field_simp [hw0]
      ring
  · have hlocal : (∀ v : HeightOneSpectrum (𝓞 L), ∃ x y : v.adicCompletion L,
        algebraMap L (v.adicCompletion L) (a : L) =
          x ^ 2 - algebraMap L (v.adicCompletion L) d * y ^ 2) ∧
        ∀ u : InfinitePlace L, ∃ x y : u.Completion,
          algebraMap L u.Completion (a : L) =
            x ^ 2 - algebraMap L u.Completion d * y ^ 2 := by
      refine ⟨fun v ↦ ?_, fun u ↦ ?_⟩
      · have hv := hloc.1 v
        rw [presentedForm_eq_weightedSumSquares_coe,
          QuadraticMap.Equivalent.anisotropic_iff
            ⟨QuadraticForm.atFinitePlaceWeightedSumSquares v _⟩,
          QuadraticMap.not_anisotropic_iff_exists] at hv
        obtain ⟨X, hX0, hX⟩ := hv
        rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three] at hX
        have h2v : (2 : v.adicCompletion L) ≠ 0 := by
          have : CharZero (v.adicCompletion L) :=
            charZero_of_injective_algebraMap (algebraMap L (v.adicCompletion L)).injective
          exact two_ne_zero
        have hc0 : algebraMap L (v.adicCompletion L) (w 0 : L) ≠ 0 :=
          map_ne_zero_iff _ (algebraMap L (v.adicCompletion L)).injective |>.mpr (w 0).ne_zero
        have hc1 : algebraMap L (v.adicCompletion L) (w 1 : L) ≠ 0 :=
          map_ne_zero_iff _ (algebraMap L (v.adicCompletion L)).injective |>.mpr (w 1).ne_zero
        have hnorm := exists_sq_sub_mul_sq_of_ternary_zero h2v hc0 hc1 hX0
          (by simpa [smul_eq_mul] using hX)
        simpa [a, d, map_neg, map_div₀] using hnorm
      · by_cases hur : u.IsReal
        · have hu := hloc.2 ⟨u, hur⟩
          rw [presentedForm_eq_weightedSumSquares_coe,
            QuadraticMap.Equivalent.anisotropic_iff
              ⟨QuadraticForm.atRealPlaceWeightedSumSquares ⟨u, hur⟩ _⟩,
            QuadraticMap.not_anisotropic_iff_exists] at hu
          obtain ⟨X, hX0, hX⟩ := hu
          rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three] at hX
          have hc0 : embedding_of_isReal hur (w 0 : L) ≠ 0 :=
            (map_ne_zero_iff _ (embedding_of_isReal hur).injective).mpr (w 0).ne_zero
          have hc1 : embedding_of_isReal hur (w 1 : L) ≠ 0 :=
            (map_ne_zero_iff _ (embedding_of_isReal hur).injective).mpr (w 1).ne_zero
          obtain ⟨xr, yr, hxy⟩ := exists_sq_sub_mul_sq_of_ternary_zero two_ne_zero hc0 hc1 hX0
            (by simpa [smul_eq_mul] using hX)
          let e : u.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hur
          have he_alg (z : L) : e (algebraMap L u.Completion z) = embedding_of_isReal hur z := by
            simp only [e, InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
              AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
              Algebra.algebraMap_self_apply]
            exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hur
              (WithAbs.toAbs u.1 z)).trans (by simp)
          refine ⟨e.symm xr, e.symm yr, ?_⟩
          apply e.injective
          rw [he_alg, map_sub, map_mul, map_pow, map_pow, he_alg, e.apply_symm_apply,
            e.apply_symm_apply]
          simpa [a, d, map_neg, map_div₀] using hxy
        · have huc : u.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hur
          let e : u.Completion ≃+* ℂ := InfinitePlace.Completion.ringEquivComplexOfIsComplex huc
          obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (e (algebraMap L u.Completion (a : L)))
          refine ⟨e.symm z, 0, ?_⟩
          apply e.injective
          rw [map_sub, map_mul, map_pow, map_pow, map_zero, e.apply_symm_apply]
          simpa [pow_two] using hz
    obtain ⟨x, y, hxy⟩ :=
      (ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion hd a).mpr hlocal
    refine (QuadraticMap.not_anisotropic_iff_exists _).mpr ⟨![x, y, 1], ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h 2)
    · rw [presentedForm_apply, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_one]
      have hw0 : (w 0 : L) ≠ 0 := (w 0).ne_zero
      simp only [a, d, Units.val_neg, Units.val_div_eq_div_val] at hxy
      have hxy' : -((w 2 : L) / (w 0 : L)) = x * x - -((w 1 : L) / (w 0 : L)) * (y * y) := by
        simpa [pow_two] using hxy
      field_simp [hw0] at hxy'
      linear_combination -hxy'

/-- **Quaternary Hasse–Minkowski theorem** over any number field `K : Type`. -/
private lemma not_anisotropic_quaternary {K : Type} [Field K] [NumberField K]
    {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) (hrank : Module.finrank K V = 4)
    (hloc : Q.IsLocallyIsotropic) : ¬ Q.Anisotropic :=
  QuadraticForm.not_anisotropic_of_isLocallyIsotropic_quaternary hQ hrank hloc
    (fun _ _ _ p hp hloc' ↦ not_anisotropic_presentedForm_three p hp hloc')

/-- **Quinary Hasse–Minkowski theorem** over any number field `K : Type`. -/
private lemma not_anisotropic_quinary {K : Type} [Field K] [NumberField K]
    {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) (hrank : Module.finrank K V = 5)
    (hloc : Q.IsLocallyIsotropic) : ¬ Q.Anisotropic :=
  QuadraticForm.not_anisotropic_of_isLocallyIsotropic_of_five_le_finrank hQ (by omega) hloc
    (fun p hp hloc' ↦ not_anisotropic_quaternary (nondegenerate_presentedForm p)
      (by rw [Module.finrank_fin_fun]; omega) hloc')

end HasseMinkowski

section TotallyPositive

/-- Any isotropic nondegenerate diagonal quadratic form over a field of characteristic not two is
universal: it represents every scalar `c`. -/
private lemma exists_weightedSumSquares_eq_of_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {n : ℕ} {d : Fin n → F} (hd : ∀ i, d i ≠ 0) {x : Fin n → F}
    (hx0 : x ≠ 0) (hx : ∑ i, d i * (x i * x i) = 0) (c : F) :
    ∃ y : Fin n → F, ∑ i, d i * (y i * y i) = c := by
  classical
  have hex : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let t : F := (c - d i₀) / (2 * d i₀ * x i₀)
  refine ⟨fun j ↦ t * x j + if j = i₀ then 1 else 0, ?_⟩
  have hexpand : ∀ j : Fin n,
      d j * ((t * x j + if j = i₀ then 1 else 0) * (t * x j + if j = i₀ then 1 else 0)) =
        t * t * (d j * (x j * x j)) +
        (if j = i₀ then 2 * t * d i₀ * x i₀ + d i₀ else 0) := by
    intro j
    split_ifs with hj
    · subst hj; ring
    · ring
  simp only [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_zero, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [t]
  field_simp [h2, hd i₀, hi₀]
  ring

/-- Nonzero sum-of-four-squares predicate `TP(a)` in a field `K`. -/
public def IsTP {K : Type*} [Field K] (a : K) : Prop :=
  a ≠ 0 ∧ ∃ s₁ s₂ s₃ s₄ : K, a = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2

/-- Definitional characterization of `IsTP`. -/
public lemma isTP_iff {K : Type*} [Field K] (a : K) :
    IsTP a ↔ a ≠ 0 ∧ ∃ s₁ s₂ s₃ s₄ : K, a = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2 :=
  Iff.rfl

/-- `1` is a nonzero sum of four squares in any field. -/
@[simp]
public lemma isTP_one {K : Type*} [Field K] : IsTP (1 : K) :=
  ⟨one_ne_zero, 1, 0, 0, 0, by ring⟩

/-- Every element satisfying `IsTP a` is nonzero. -/
public lemma IsTP.ne_zero {K : Type*} [Field K] {a : K} (ha : IsTP a) : a ≠ 0 :=
  ha.1

/-- In a number field `K`, an element `a` satisfies `IsTP a` if and only if `a ≠ 0` and `a` is
positive at every real place of `K`. -/
public theorem isTP_iff_forall_realPlace_pos {K : Type} [Field K] [NumberField K] (a : K) :
    IsTP a ↔ a ≠ 0 ∧ ∀ w : {w : InfinitePlace K // w.IsReal}, 0 < embedding_of_isReal w.2 a := by
  constructor
  · rintro ⟨ha, s₁, s₂, s₃, s₄, rfl⟩
    refine ⟨ha, fun w ↦ ?_⟩
    have hne : embedding_of_isReal w.2 (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2) ≠ 0 :=
      (map_ne_zero_iff _ (embedding_of_isReal w.2).injective).mpr ha
    have hnn : 0 ≤ embedding_of_isReal w.2 (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2) := by
      simp only [map_add, map_pow]
      positivity
    exact lt_of_le_of_ne hnn hne.symm
  · rintro ⟨ha, hpos⟩
    refine ⟨ha, ?_⟩
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    let aᵤ : Kˣ := Units.mk0 a ha
    let w : Fin 5 → Kˣ := ![1, 1, 1, 1, -aᵤ]
    let Q : QuadraticForm K (Fin 5 → K) := presentedForm ⟨5, w⟩
    have hloc : Q.IsLocallyIsotropic := by
      refine (QuadraticForm.isLocallyIsotropic_iff Q).mpr ⟨fun v ↦ ?_, fun u ↦ ?_⟩
      · exact QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank Q (by simp) v
      · rw [show Q = QuadraticMap.weightedSumSquares K (fun i ↦ (w i : K)) from
            presentedForm_eq_weightedSumSquares_coe w,
          QuadraticMap.Equivalent.anisotropic_iff
            ⟨QuadraticForm.atRealPlaceWeightedSumSquares u _⟩,
          QuadraticMap.not_anisotropic_iff_exists]
        let r : ℝ := Real.sqrt (embedding_of_isReal u.2 a)
        refine ⟨![r, 0, 0, 0, 1], fun h ↦ one_ne_zero (congrFun h 4), ?_⟩
        rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_five]
        have hr : r * r = embedding_of_isReal u.2 a := Real.mul_self_sqrt (hpos u).le
        simp [w, aᵤ, hr]
    have hiso : ¬ Q.Anisotropic :=
      not_anisotropic_quinary (nondegenerate_presentedForm ⟨5, w⟩) (by simp) hloc
    obtain ⟨x, hx0, hx⟩ := (QuadraticMap.not_anisotropic_iff_exists Q).mp hiso
    rw [presentedForm_apply, Fin.sum_univ_five] at hx
    simp only [w, aᵤ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Units.val_one, Units.val_neg, Units.val_mk0, one_mul, neg_mul] at hx
    by_cases hx4 : x 4 = 0
    · have h4sum : ∑ i : Fin 4, (1 : K) * (x i.castSucc * x i.castSucc) = 0 := by
        rw [Fin.sum_univ_four]
        simpa [hx4] using hx
      have h4ne : (fun i : Fin 4 ↦ x i.castSucc) ≠ 0 := by
        intro h
        apply hx0
        funext i
        fin_cases i
        · exact congrFun h 0
        · exact congrFun h 1
        · exact congrFun h 2
        · exact congrFun h 3
        · exact hx4
      obtain ⟨y, hy⟩ := exists_weightedSumSquares_eq_of_zero (two_ne_zero' K)
        (d := fun _ : Fin 4 ↦ (1 : K)) (fun _ ↦ one_ne_zero) h4ne h4sum a
      refine ⟨y 0, y 1, y 2, y 3, ?_⟩
      rw [Fin.sum_univ_four] at hy
      simpa [pow_two] using hy.symm
    · refine ⟨x 0 / x 4, x 1 / x 4, x 2 / x 4, x 3 / x 4, ?_⟩
      field_simp [hx4]
      linear_combination -hx

end TotallyPositive

section QuaternionTrace

/-- Quaternion norm-1 trace predicate `T(a, b; t)`: solvability of
`t^2 + 4 a b x^2 = 4 + 4 a v^2 + 4 b w^2` in `K`. -/
public def QuatTrace {K : Type*} [Field K] (a b t : K) : Prop :=
  ∃ v w x : K, t ^ 2 + 4 * a * b * x ^ 2 = 4 + 4 * a * v ^ 2 + 4 * b * w ^ 2

/-- Definitional characterization of `QuatTrace`. -/
public lemma quatTrace_iff {K : Type*} [Field K] (a b t : K) :
    QuatTrace a b t ↔
      ∃ v w x : K, t ^ 2 + 4 * a * b * x ^ 2 = 4 + 4 * a * v ^ 2 + 4 * b * w ^ 2 :=
  Iff.rfl

/-- `t = 2` always satisfies `QuatTrace a b 2`. -/
@[simp]
public lemma quatTrace_two {K : Type*} [Field K] (a b : K) : QuatTrace a b 2 :=
  ⟨0, 0, 0, by norm_num⟩

/-- `t = -2` always satisfies `QuatTrace a b (-2)`. -/
@[simp]
public lemma quatTrace_neg_two {K : Type*} [Field K] (a b : K) : QuatTrace a b (-2) :=
  ⟨0, 0, 0, by norm_num⟩

/-- Difference predicate `U(a, b; z)`: `z + t₂ = t₁` for two solutions of `T(a, b; ·)`. -/
public def QuatDiff {K : Type*} [Field K] (a b z : K) : Prop :=
  ∃ t₁ t₂ : K, QuatTrace a b t₁ ∧ QuatTrace a b t₂ ∧ z + t₂ = t₁

/-- Definitional characterization of `QuatDiff`. -/
public lemma quatDiff_iff {K : Type*} [Field K] (a b z : K) :
    QuatDiff a b z ↔ ∃ t₁ t₂ : K, QuatTrace a b t₁ ∧ QuatTrace a b t₂ ∧ z + t₂ = t₁ :=
  Iff.rfl

/-- Local quaternary isotropy criterion for `⟨c, -a, -b, a b⟩` over a nonarchimedean local field:
it is isotropic if and only if `(a, b) = -1` implies `c` is a nonsquare. -/
private lemma not_anisotropic_quatForm_local {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Invertible (2 : F)]
    (a b c : Fˣ) :
    ¬ (presentedForm ⟨4, ![c, -a, -b, a * b]⟩).Anisotropic ↔
      (hilbertSymbol a b = -1 → ¬ IsSquare c) := by
  by_cases hc : IsSquare c
  · obtain ⟨s, rfl⟩ := hc
    let e : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
      { toFun := fun x i ↦ if i = 0 then (s : F) * x 0 else x i
        invFun := fun x i ↦ if i = 0 then ((s⁻¹ : Fˣ) : F) * x 0 else x i
        map_add' := fun x y ↦ by
          funext i
          by_cases h : i = 0 <;> simp [h, mul_add]
        map_smul' := fun r x ↦ by
          funext i
          by_cases h : i = 0 <;> simp [h, mul_left_comm]
        left_inv := fun x ↦ by
          funext i
          dsimp only
          by_cases h : i = 0
          · subst h; simp
          · simp [h]
        right_inv := fun x ↦ by
          funext i
          dsimp only
          by_cases h : i = 0
          · subst h; simp
          · simp [h] }
    have hequiv : (presentedForm ⟨4, ![s * s, -a, -b, a * b]⟩).Equivalent
        (presentedForm ⟨4, ![1, -a, -b, a * b]⟩) := by
      refine ⟨{ toLinearEquiv := e, map_app' := fun x ↦ ?_ }⟩
      rw [presentedForm_apply, presentedForm_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, Units.val_mul, Units.val_one, one_mul]
      ring
    have hpf : (presentedForm ⟨4, ![1, -a, -b, a * b]⟩).Anisotropic ↔ hilbertSymbol a b = -1 := by
      rw [← RegularFormClass.anisotropic_mk, ← pfisterFormClass_two a b]
      exact anisotropic_pfisterFormClass_two_iff_hilbertSymbol_eq_neg_one a b
    rw [hequiv.anisotropic_iff, hpf]
    simp [IsSquare.mul_self s]
  · simp only [hc, not_false_eq_true, implies_true, iff_true]
    refine not_anisotropic_presentedForm_four_of_not_isSquare ![c, -a, -b, a * b] ?_
    intro hsq
    apply hc
    have hprod : (![c, -a, -b, a * b] : Fin 4 → Fˣ) 0 * (![c, -a, -b, a * b] : Fin 4 → Fˣ) 1 *
        (![c, -a, -b, a * b] : Fin 4 → Fˣ) 2 * (![c, -a, -b, a * b] : Fin 4 → Fˣ) 3 =
        c * (a * b) ^ 2 := by
      ext
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val]
      ring
    rw [hprod] at hsq
    have hinv : IsSquare ((a * b) ^ 2)⁻¹ := (IsSquare.sq (a * b)).inv
    simpa [mul_assoc] using hsq.mul hinv

/-- Local-global characterization of `QuatTrace a b t` for totally positive `a` and nonzero `b`. -/
public theorem quatTrace_iff_forall_hilbertSymbol {K : Type} [Field K] [NumberField K]
    {a b : K} (ha : IsTP a) (hb : b ≠ 0) (t : K) :
    QuatTrace a b t ↔
      ∀ v : HeightOneSpectrum (𝓞 K),
        hilbertSymbol (v.unitAtFinitePlace (Units.mk0 a ha.ne_zero))
          (v.unitAtFinitePlace (Units.mk0 b hb)) = -1 →
          t = 2 ∨ t = -2 ∨ ¬ IsSquare (algebraMap K (v.adicCompletion K) (t ^ 2 - 4)) := by
  by_cases ht : t = 2 ∨ t = -2
  · have hqt : QuatTrace a b t := by
      rcases ht with rfl | rfl
      · exact quatTrace_two a b
      · exact quatTrace_neg_two a b
    exact ⟨fun _ _ _ ↦ ht.imp_right Or.inl, fun _ ↦ hqt⟩
  · push Not at ht
    have hc : t ^ 2 - 4 ≠ 0 := by
      intro h
      have hfac : (t - 2) * (t + 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact ht.1 (sub_eq_zero.mp h1)
      · exact ht.2 (eq_neg_of_add_eq_zero_left h2)
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    let aᵤ : Kˣ := Units.mk0 a ha.ne_zero
    let bᵤ : Kˣ := Units.mk0 b hb
    let cᵤ : Kˣ := Units.mk0 (t ^ 2 - 4) hc
    let w : Fin 4 → Kˣ := ![cᵤ, -aᵤ, -bᵤ, aᵤ * bᵤ]
    let Q : QuadraticForm K (Fin 4 → K) := presentedForm ⟨4, w⟩
    have hQ_iff : QuatTrace a b t ↔ ¬ Q.Anisotropic := by
      constructor
      · rintro ⟨v, u, x, h⟩
        refine (QuadraticMap.not_anisotropic_iff_exists Q).mpr ⟨![1, 2 * v, 2 * u, 2 * x], ?_, ?_⟩
        · intro hz
          exact one_ne_zero (congrFun hz 0)
        · rw [presentedForm_apply, Fin.sum_univ_four]
          simp only [w, aᵤ, bᵤ, cᵤ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Units.val_mk0, Units.val_neg, Units.val_mul]
          linear_combination h
      · intro hiso
        obtain ⟨y, hy0, hy⟩ := (QuadraticMap.not_anisotropic_iff_exists Q).mp hiso
        rw [presentedForm_apply, Fin.sum_univ_four] at hy
        simp only [w, aᵤ, bᵤ, cᵤ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Units.val_mk0, Units.val_neg, Units.val_mul] at hy
        by_cases hy0' : y 0 = 0
        · have h3sum : ∑ i : Fin 3, (![-a, -b, a * b] : Fin 3 → K) i *
              (y i.succ * y i.succ) = 0 := by
            rw [Fin.sum_univ_three]
            simpa [hy0'] using hy
          have h3ne : (fun i : Fin 3 ↦ y i.succ) ≠ 0 := by
            intro hz
            apply hy0
            funext i
            fin_cases i
            · exact hy0'
            · exact congrFun hz 0
            · exact congrFun hz 1
            · exact congrFun hz 2
          have hd3 : ∀ i : Fin 3, (![-a, -b, a * b] : Fin 3 → K) i ≠ 0 := by
            intro i
            fin_cases i
            · exact neg_ne_zero.mpr ha.ne_zero
            · exact neg_ne_zero.mpr hb
            · exact mul_ne_zero ha.ne_zero hb
          obtain ⟨z, hz⟩ := exists_weightedSumSquares_eq_of_zero (two_ne_zero' K) hd3 h3ne h3sum
            (-(t ^ 2 - 4))
          rw [Fin.sum_univ_three] at hz
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz
          refine ⟨z 0 / 2, z 1 / 2, z 2 / 2, ?_⟩
          linear_combination hz
        · refine ⟨y 1 / (2 * y 0), y 2 / (2 * y 0), y 3 / (2 * y 0), ?_⟩
          field_simp [hy0']
          linear_combination 4 * hy
    have hHM : ¬ Q.Anisotropic ↔ Q.IsLocallyIsotropic :=
      ⟨Q.isLocallyIsotropic_of_not_anisotropic,
        not_anisotropic_quaternary (nondegenerate_presentedForm ⟨4, w⟩) (by simp)⟩
    have hreal : ∀ u : {u : InfinitePlace K // u.IsReal}, ¬ (Q.atRealPlace u).Anisotropic := by
      intro u
      have ha_pos : 0 < embedding_of_isReal u.2 a := ((isTP_iff_forall_realPlace_pos a).mp ha).2 u
      have hb_ne : embedding_of_isReal u.2 b ≠ 0 :=
        (map_ne_zero_iff _ (embedding_of_isReal u.2).injective).mpr hb
      rw [show Q = QuadraticMap.weightedSumSquares K (fun i ↦ (w i : K)) from
            presentedForm_eq_weightedSumSquares_coe w,
          QuadraticMap.Equivalent.anisotropic_iff
            ⟨QuadraticForm.atRealPlaceWeightedSumSquares u _⟩,
          QuadraticMap.not_anisotropic_iff_exists]
      rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
      · refine ⟨![0, Real.sqrt (-embedding_of_isReal u.2 b),
            Real.sqrt (embedding_of_isReal u.2 a), 0], ?_, ?_⟩
        · intro hz
          have h2 : Real.sqrt (embedding_of_isReal u.2 a) = 0 := congrFun hz 2
          exact (Real.sqrt_pos.mpr ha_pos).ne' h2
        · rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
          have hs1 := Real.mul_self_sqrt (neg_pos.mpr hb_neg).le
          have hs2 := Real.mul_self_sqrt ha_pos.le
          simp only [w, aᵤ, bᵤ, cᵤ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Units.val_neg, Units.val_mul, Units.val_mk0, map_neg, map_mul, smul_eq_mul,
            mul_zero, zero_add, add_zero, hs1, hs2]
          ring
      · refine ⟨![0, Real.sqrt (embedding_of_isReal u.2 b), 0, 1],
            fun hz ↦ one_ne_zero (congrFun hz 3), ?_⟩
        rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
        have hs := Real.mul_self_sqrt hb_pos.le
        simp only [w, aᵤ, bᵤ, cᵤ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Units.val_neg, Units.val_mul, Units.val_mk0, map_neg, map_mul, smul_eq_mul,
          mul_zero, zero_add, add_zero, mul_one, hs]
        ring
    have hform_at (v : HeightOneSpectrum (𝓞 K)) :
        QuadraticMap.weightedSumSquares (v.adicCompletion K)
            (fun i ↦ algebraMap K (v.adicCompletion K) (w i : K)) =
          presentedForm ⟨4, ![v.unitAtFinitePlace cᵤ, -v.unitAtFinitePlace aᵤ,
            -v.unitAtFinitePlace bᵤ, v.unitAtFinitePlace aᵤ * v.unitAtFinitePlace bᵤ]⟩ := by
      rw [presentedForm_eq_weightedSumSquares_coe]
      congr 1
      funext i
      fin_cases i <;> simp [w, v.unitAtFinitePlace_apply]
    rw [hQ_iff, hHM, QuadraticForm.isLocallyIsotropic_iff]
    refine ⟨fun h v hv ↦ Or.inr (Or.inr ?_), fun h ↦ ⟨fun v ↦ ?_, hreal⟩⟩
    · have hv' := h.1 v
      let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      let : Invertible (2 : v.adicCompletion K) :=
        (Invertible.map (algebraMap K (v.adicCompletion K)) 2).copy 2 (map_ofNat _ _).symm
      rw [show Q = QuadraticMap.weightedSumSquares K (fun i ↦ (w i : K)) from
            presentedForm_eq_weightedSumSquares_coe w,
          QuadraticMap.Equivalent.anisotropic_iff
            ⟨QuadraticForm.atFinitePlaceWeightedSumSquares v _⟩,
          hform_at v, not_anisotropic_quatForm_local] at hv'
      intro hsq
      exact hv' hv (Units.isSquare_coe_iff.mp (by simpa [cᵤ, v.unitAtFinitePlace_apply] using hsq))
    · let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      let : Invertible (2 : v.adicCompletion K) :=
        (Invertible.map (algebraMap K (v.adicCompletion K)) 2).copy 2 (map_ofNat _ _).symm
      rw [show Q = QuadraticMap.weightedSumSquares K (fun i ↦ (w i : K)) from
            presentedForm_eq_weightedSumSquares_coe w,
          QuadraticMap.Equivalent.anisotropic_iff
            ⟨QuadraticForm.atFinitePlaceWeightedSumSquares v _⟩,
          hform_at v, not_anisotropic_quatForm_local]
      intro hv hsq
      rcases h v hv with h1 | h2 | hnsq
      · exact ht.1 h1
      · exact ht.2 h2
      · exact hnsq (by simpa [cᵤ, v.unitAtFinitePlace_apply] using Units.isSquare_coe_iff.mpr hsq)

end QuaternionTrace

end FirstOrder.Ring
