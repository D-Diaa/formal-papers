module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unit-Circle Weighted Complex Sums and Modulus Range

Given a finite family of complex coefficients `c : ι → ℂ`, this module characterizes the set of
values attained by unit-circle weighted sums `∑ i, θ i * c i` as `θ : ι → ℂ` varies over all
functions satisfying `∀ i, ‖θ i‖ = 1`:

1. **Phase alignment (`Complex.phaseAlign`)**: `Complex.phaseAlign c i = exp (↑(c i).arg * I)`
   has unit modulus and satisfies `starRingEnd ℂ z * exp (↑z.arg * I) = ↑‖z‖`, maximizing
   `‖∑ i, starRingEnd ℂ (c i) * θ i‖` over `{θ : ι → ℂ | ∀ i, ‖θ i‖ = 1}` with maximum
   `∑ i, ‖c i‖`.
2. **Modulus bounds (`Complex.unitCircleSumLower`, `Complex.unitCircleSumUpper`)**: for every
   unit-modulus weight family `θ`, the sum norm `‖∑ i, θ i * c i‖` lies in the closed interval
   `[unitCircleSumLower c, unitCircleSumUpper c]`, where `unitCircleSumUpper c = ∑ i, ‖c i‖` and
   `unitCircleSumLower c = max 0 (2 * max_i ‖c i‖ - ∑ j, ‖c j‖)` (defaulting to `0` when `ι` is
   empty).
3. **Polygon closure (`Complex.exists_sum_mul_eq_zero_of_two_mul_le`)**: whenever every term
   satisfies `2 * ‖c i‖ ≤ ∑ j, ‖c j‖` (equivalently `unitCircleSumLower c = 0`), there exist
   unit-modulus weights `θ` with `∑ i, θ i * c i = 0`.
4. **Full modulus range, polar realization, and annulus image**: the range of
   `θ ↦ ‖∑ i, θ i * c i‖` over unit-modulus weights equals
   `Set.Icc (unitCircleSumLower c) (unitCircleSumUpper c)` (`Complex.mem_range_norm_sum_mul_iff`),
   every target in polar form `r * exp (φ * I)` with `r` in that interval is realized as
   `θ₀ * ∑ i, θ i * c i` with `‖θ₀‖ = 1` and `‖θ i‖ = 1` (`Complex.exists_mul_sum_mul_eq_polar`,
   `Complex.exists_norm_and_arg_eq_of_mem_Ioc`), and the image of `θ ↦ ∑ i, θ i * c i` is the
   closed annulus `{z : ℂ | unitCircleSumLower c ≤ ‖z‖ ∧ ‖z‖ ≤ unitCircleSumUpper c}`
   (`Complex.mem_range_sum_mul_iff`).

## Main declarations

- **Phase alignment**: `Complex.phaseAlign`, `Complex.phaseAlign_def`, `Complex.phaseAlign_apply`,
  `Complex.norm_phaseAlign`, `Complex.conj_mul_exp_arg_mul_I`, `Complex.norm_sum_conj_mul_le`,
  `Complex.sum_conj_mul_phaseAlign`, `Complex.norm_sum_conj_mul_phaseAlign`,
  `Complex.isMaxOn_norm_sum_conj_mul_phaseAlign`.
- **Modulus bounds**: `Complex.unitCircleSumUpper`, `Complex.unitCircleSumLower`,
  `Complex.unitCircleSumUpper_def`, `Complex.unitCircleSumLower_def`,
  `Complex.zero_le_unitCircleSumUpper`, `Complex.zero_le_unitCircleSumLower`,
  `Complex.unitCircleSumLower_le_upper`, `Complex.unitCircleSumLower_eq_zero_iff`,
  `Complex.unitCircleSumLower_le_norm_sum_mul`, `Complex.norm_sum_mul_le_unitCircleSumUpper`.
- **Polygon closure**: `Complex.exists_sum_mul_eq_zero_of_two_mul_le`.
- **Modulus range & polar realization**: `Complex.exists_norm_sum_mul_eq_unitCircleSumLower`,
  `Complex.exists_norm_sum_mul_eq_unitCircleSumUpper`, `Complex.mem_range_norm_sum_mul_iff`,
  `Complex.exists_mul_sum_mul_eq_polar`, `Complex.exists_norm_and_arg_eq_of_mem_Ioc`,
  `Complex.mem_range_sum_mul_iff`.
-/

public section

namespace Complex

section PhaseAlignment

/-- Unimodular phase alignment factor `exp (↑(c i).arg * I)` for a complex family `c : ι → ℂ`.
Multiplying `starRingEnd ℂ (c i)` by `phaseAlign c i` aligns the product onto the nonnegative
real axis with value `↑‖c i‖`. -/
noncomputable def phaseAlign {ι : Type*} (c : ι → ℂ) (i : ι) : ℂ :=
  exp (↑(c i).arg * I)

/-- Definitional expansion of `Complex.phaseAlign`. -/
theorem phaseAlign_def {ι : Type*} (c : ι → ℂ) :
    phaseAlign c = fun i ↦ exp (↑(c i).arg * I) := by rfl

/-- Pointwise evaluation of `Complex.phaseAlign`. -/
@[simp, grind =]
theorem phaseAlign_apply {ι : Type*} (c : ι → ℂ) (i : ι) :
    phaseAlign c i = exp (↑(c i).arg * I) := by rfl

/-- Every entry of `Complex.phaseAlign c` lies on the unit circle. -/
theorem norm_phaseAlign {ι : Type*} (c : ι → ℂ) (i : ι) :
    ‖phaseAlign c i‖ = 1 :=
  norm_exp_ofReal_mul_I (c i).arg

/-- Multiplying the complex conjugate `starRingEnd ℂ z` by `exp (↑z.arg * I)` yields `↑‖z‖`. -/
theorem conj_mul_exp_arg_mul_I (z : ℂ) :
    starRingEnd ℂ z * exp (↑z.arg * I) = ↑‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    apply mul_left_cancel₀ hnz
    calc
      (‖z‖ : ℂ) * (starRingEnd ℂ z * exp (↑z.arg * I))
          = starRingEnd ℂ z * (↑‖z‖ * exp (↑z.arg * I)) := by ring
      _ = starRingEnd ℂ z * z := by rw [norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ) * (‖z‖ : ℂ) := by rw [conj_mul', sq]

private lemma starRingEnd_phaseAlign_mul {ι : Type*} (c : ι → ℂ) (i : ι) :
    starRingEnd ℂ (phaseAlign c i) * c i = ↑‖c i‖ := by
  have h := congrArg (starRingEnd ℂ) (conj_mul_exp_arg_mul_I (c i))
  simpa [phaseAlign_apply, map_mul, RingHomCompTriple.comp_apply, conj_ofReal, mul_comm] using h

/-- Triangle-inequality upper bound `‖∑ i, starRingEnd ℂ (c i) * θ i‖ ≤ ∑ i, ‖c i‖` for any
unit-modulus weight family `θ`. -/
theorem norm_sum_conj_mul_le {ι : Type*} [Fintype ι] (c θ : ι → ℂ)
    (hθ : ∀ i, ‖θ i‖ = 1) :
    ‖∑ i, starRingEnd ℂ (c i) * θ i‖ ≤ ∑ i, ‖c i‖ := by
  calc
    ‖∑ i, starRingEnd ℂ (c i) * θ i‖
        ≤ ∑ i, ‖starRingEnd ℂ (c i) * θ i‖ := norm_sum_le _ _
    _ = ∑ i, ‖c i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_conj, hθ i, mul_one]

/-- Exact alignment identity `∑ i, starRingEnd ℂ (c i) * phaseAlign c i = ↑(∑ i, ‖c i‖)`. -/
theorem sum_conj_mul_phaseAlign {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    ∑ i, starRingEnd ℂ (c i) * phaseAlign c i = ↑(∑ i, ‖c i‖) := by
  simp_rw [phaseAlign_apply, conj_mul_exp_arg_mul_I, ofReal_sum]

/-- Norm attainment at `Complex.phaseAlign`:
`‖∑ i, starRingEnd ℂ (c i) * phaseAlign c i‖ = ∑ i, ‖c i‖`. -/
theorem norm_sum_conj_mul_phaseAlign {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    ‖∑ i, starRingEnd ℂ (c i) * phaseAlign c i‖ = ∑ i, ‖c i‖ := by
  rw [sum_conj_mul_phaseAlign,
    Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]

/-- `Complex.phaseAlign c` maximizes `θ ↦ ‖∑ i, starRingEnd ℂ (c i) * θ i‖` over the torus
`{θ : ι → ℂ | ∀ i, ‖θ i‖ = 1}`. -/
theorem isMaxOn_norm_sum_conj_mul_phaseAlign {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    IsMaxOn (fun θ ↦ ‖∑ i, starRingEnd ℂ (c i) * θ i‖)
      {θ : ι → ℂ | ∀ i, ‖θ i‖ = 1} (phaseAlign c) := by
  intro θ hθ
  dsimp only
  rw [norm_sum_conj_mul_phaseAlign]
  exact norm_sum_conj_mul_le c θ hθ

end PhaseAlignment

section ModulusBounds

/-- Sharp upper bound `∑ i, ‖c i‖` on the modulus `‖∑ i, θ i * c i‖` over unit-modulus weights
`θ : ι → ℂ`. -/
noncomputable def unitCircleSumUpper {ι : Type*} [Fintype ι] (c : ι → ℂ) : ℝ :=
  ∑ i, ‖c i‖

/-- Sharp lower bound `max 0 (2 * max_i ‖c i‖ - ∑ j, ‖c j‖)` on the modulus `‖∑ i, θ i * c i‖`
over unit-modulus weights `θ : ι → ℂ` (returning `0` when `ι` is empty). -/
noncomputable def unitCircleSumLower {ι : Type*} [Fintype ι] (c : ι → ℂ) : ℝ :=
  let _ := Classical.propDecidable (Nonempty ι)
  if h : Nonempty ι then
    max 0 (2 * Finset.univ.sup' (@Finset.univ_nonempty ι _ h) (fun i ↦ ‖c i‖) - ∑ j, ‖c j‖)
  else 0

/-- Definitional expansion of `Complex.unitCircleSumUpper`. -/
theorem unitCircleSumUpper_def {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    unitCircleSumUpper c = ∑ i, ‖c i‖ := by rfl

/-- Definitional expansion of `Complex.unitCircleSumLower`. -/
theorem unitCircleSumLower_def {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    unitCircleSumLower c =
      let _ := Classical.propDecidable (Nonempty ι)
      if h : Nonempty ι then
        max 0 (2 * Finset.univ.sup' (@Finset.univ_nonempty ι _ h) (fun i ↦ ‖c i‖) -
          ∑ j, ‖c j‖)
      else 0 := by rfl

/-- Nonnegativity of `Complex.unitCircleSumUpper c`. -/
theorem zero_le_unitCircleSumUpper {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    0 ≤ unitCircleSumUpper c :=
  Finset.sum_nonneg fun i _ ↦ norm_nonneg (c i)

/-- Nonnegativity of `Complex.unitCircleSumLower c`. -/
theorem zero_le_unitCircleSumLower {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    0 ≤ unitCircleSumLower c := by
  classical
  rw [unitCircleSumLower_def]
  split_ifs
  · exact le_max_left 0 _
  · exact le_rfl

/-- Ordering `unitCircleSumLower c ≤ unitCircleSumUpper c` between the extremal modulus bounds. -/
theorem unitCircleSumLower_le_upper {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    unitCircleSumLower c ≤ unitCircleSumUpper c := by
  classical
  rw [unitCircleSumLower_def, unitCircleSumUpper_def]
  split_ifs with h
  · have := h
    refine max_le (Finset.sum_nonneg fun i _ ↦ norm_nonneg (c i)) ?_
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖c i‖) ≤ ∑ j, ‖c j‖ :=
      Finset.sup'_le _ _ fun i _ ↦
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (c j)) (Finset.mem_univ i)
    linarith
  · exact Finset.sum_nonneg fun i _ ↦ norm_nonneg (c i)

/-- Characterization of when the lower modulus bound vanishes: `unitCircleSumLower c = 0` holds if
and only if `c` satisfies the polygon condition `∀ i, 2 * ‖c i‖ ≤ ∑ j, ‖c j‖`. -/
theorem unitCircleSumLower_eq_zero_iff {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    unitCircleSumLower c = 0 ↔ ∀ i, 2 * ‖c i‖ ≤ ∑ j, ‖c j‖ := by
  classical
  rw [unitCircleSumLower_def]
  split_ifs with h
  · have := h
    rw [max_eq_left_iff, sub_nonpos]
    constructor
    · intro hsup i
      have hi : ‖c i‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖c j‖) :=
        Finset.le_sup' (fun j ↦ ‖c j‖) (Finset.mem_univ i)
      linarith
    · intro hc
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖c i‖)
      rw [hi₀]
      exact hc i₀
  · exact ⟨fun _ i ↦ (h ⟨i⟩).elim, fun _ ↦ rfl⟩

/-- Lower bound `unitCircleSumLower c ≤ ‖∑ i, θ i * c i‖` for every unit-modulus weight family `θ`.
-/
theorem unitCircleSumLower_le_norm_sum_mul {ι : Type*} [Fintype ι] (c θ : ι → ℂ)
    (hθ : ∀ i, ‖θ i‖ = 1) :
    unitCircleSumLower c ≤ ‖∑ i, θ i * c i‖ := by
  classical
  rw [unitCircleSumLower_def]
  split_ifs with h
  · have := h
    refine max_le (norm_nonneg _) ?_
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖c i‖)
    rw [hi₀]
    have hsplit : ∑ i, θ i * c i =
        θ i₀ * c i₀ - (- ∑ i ∈ Finset.univ.erase i₀, θ i * c i) := by
      rw [sub_neg_eq_add,
        ← Finset.add_sum_erase Finset.univ (fun i ↦ θ i * c i) (Finset.mem_univ i₀)]
    have hrest : ‖- ∑ i ∈ Finset.univ.erase i₀, θ i * c i‖ ≤
        ∑ i ∈ Finset.univ.erase i₀, ‖c i‖ := by
      rw [norm_neg]
      calc
        ‖∑ i ∈ Finset.univ.erase i₀, θ i * c i‖
            ≤ ∑ i ∈ Finset.univ.erase i₀, ‖θ i * c i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.univ.erase i₀, ‖c i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, hθ i, one_mul]
    have hsum_norm : ‖c i₀‖ + ∑ i ∈ Finset.univ.erase i₀, ‖c i‖ = ∑ j, ‖c j‖ :=
      Finset.add_sum_erase Finset.univ (fun i ↦ ‖c i‖) (Finset.mem_univ i₀)
    have hrev := norm_sub_norm_le (θ i₀ * c i₀) (- ∑ i ∈ Finset.univ.erase i₀, θ i * c i)
    rw [← hsplit, norm_mul, hθ i₀, one_mul] at hrev
    linarith
  · exact norm_nonneg _

/-- Upper bound `‖∑ i, θ i * c i‖ ≤ unitCircleSumUpper c` for every unit-modulus weight family `θ`.
-/
theorem norm_sum_mul_le_unitCircleSumUpper {ι : Type*} [Fintype ι] (c θ : ι → ℂ)
    (hθ : ∀ i, ‖θ i‖ = 1) :
    ‖∑ i, θ i * c i‖ ≤ unitCircleSumUpper c := by
  rw [unitCircleSumUpper_def]
  calc
    ‖∑ i, θ i * c i‖ ≤ ∑ i, ‖θ i * c i‖ := norm_sum_le _ _
    _ = ∑ i, ‖c i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, hθ i, one_mul]

end ModulusBounds

section PolygonClosure

private lemma exists_unit_mul_ofReal_sum_eq_zero :
    ∀ (n : ℕ) (κ : Type) [Fintype κ], Fintype.card κ = n →
      ∀ (r : κ → ℝ), (∀ i, 0 ≤ r i) → (∀ i, 2 * r i ≤ ∑ j, r j) →
        ∃ ω : κ → ℂ, (∀ i, ‖ω i‖ = 1) ∧ ∑ i, ω i * (r i : ℂ) = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro κ _ hcard r hr_nonneg hr_poly
    rcases n with _ | _ | _ | m
    · have hempty : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
      refine ⟨fun i ↦ hempty.elim i, fun i ↦ hempty.elim i, ?_⟩
      simp [Finset.univ_eq_empty]
    · have hpos : 0 < Fintype.card κ := hcard ▸ Nat.one_pos
      obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
      have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      have herase : Finset.univ.erase i₀ = ∅ :=
        Finset.eq_empty_of_forall_notMem fun j hj ↦
          (Finset.ne_of_mem_erase hj) (Subsingleton.elim j i₀)
      have hsum : ∑ j : κ, r j = r i₀ := by
        rw [← Finset.add_sum_erase Finset.univ r (Finset.mem_univ i₀),
          herase, Finset.sum_empty, add_zero]
      have hr0 : r i₀ = 0 := by linarith [hr_nonneg i₀, hr_poly i₀]
      refine ⟨fun _ ↦ 1, fun _ ↦ norm_one, ?_⟩
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Subsingleton.elim i i₀, hr0]
      simp
    · let e : κ ≃ Fin 2 := (Fintype.equivFin κ).trans (finCongr hcard)
      let i₀ : κ := e.symm 0
      let i₁ : κ := e.symm 1
      have hsum : ∑ j : κ, r j = r i₀ + r i₁ := by
        rw [← Equiv.sum_comp e.symm r, Fin.sum_univ_two]
      have hr_eq : r i₀ = r i₁ := by
        linarith [hr_poly i₀, hr_poly i₁]
      let ω : κ → ℂ := fun i ↦ if e i = 0 then 1 else -1
      refine ⟨ω, fun i ↦ ?_, ?_⟩
      · simp only [ω]
        split_ifs <;> simp
      · rw [← Equiv.sum_comp e.symm (fun i ↦ ω i * (r i : ℂ)), Fin.sum_univ_two]
        have h0 : ω i₀ = 1 := by simp [ω, i₀]
        have h1 : ω i₁ = -1 := by simp [ω, i₁]
        rw [h0, h1, hr_eq]
        ring
    · have hpos : 0 < Fintype.card κ := by omega
      obtain ⟨j_init⟩ := Fintype.card_pos_iff.mp hpos
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_max_image Finset.univ r ⟨j_init, Finset.mem_univ j_init⟩
      have herase_ne : (Finset.univ.erase i₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, hcard]
        omega
      obtain ⟨i₁, hi₁_mem⟩ := herase_ne
      have hi₁_ne : i₁ ≠ i₀ := Finset.ne_of_mem_erase hi₁_mem
      have hi₁_le : r i₁ ≤ r i₀ := hi₀ i₁ (Finset.mem_univ i₁)
      let s : Finset κ := (Finset.univ.erase i₀).erase i₁
      let R : ℝ := ∑ j ∈ s, r j
      have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ hr_nonneg j
      have hS_eq : ∑ j : κ, r j = r i₀ + r i₁ + R := by
        rw [← Finset.add_sum_erase Finset.univ r (Finset.mem_univ i₀),
          ← Finset.add_sum_erase (Finset.univ.erase i₀) r hi₁_mem, add_assoc]
      let target : ℝ := min (r i₀ + r i₁) R
      have h_low : r i₀ - r i₁ ≤ target := by
        refine le_min ?_ ?_
        · linarith [hr_nonneg i₁]
        · linarith [hr_poly i₀]
      have h_high : target ≤ r i₀ + r i₁ := min_le_left _ _
      have h_target_nonneg : 0 ≤ target := by linarith
      let f : ℝ → ℝ := fun φ ↦ ‖(r i₀ : ℂ) + exp (↑φ * I) * (r i₁ : ℂ)‖
      have hf_cont : Continuous f := by fun_prop
      have hf_zero : f 0 = r i₀ + r i₁ := by
        simp only [f, ofReal_zero, zero_mul, exp_zero, one_mul, ← ofReal_add]
        exact Complex.norm_of_nonneg (by linarith [hr_nonneg i₀, hr_nonneg i₁])
      have hf_pi : f Real.pi = r i₀ - r i₁ := by
        simp only [f, exp_pi_mul_I, neg_one_mul, ← sub_eq_add_neg, ← ofReal_sub]
        exact Complex.norm_of_nonneg (by linarith)
      have hmem : target ∈ Set.Icc (f Real.pi) (f 0) := by
        rw [hf_pi, hf_zero]
        exact ⟨h_low, h_high⟩
      obtain ⟨φ, -, hφ⟩ :=
        intermediate_value_Icc' Real.pi_pos.le hf_cont.continuousOn hmem
      let z : ℂ := (r i₀ : ℂ) + exp (↑φ * I) * (r i₁ : ℂ)
      let u : ℂ := exp (↑(-z.arg) * I)
      let η₀ : ℂ := u
      let η₁ : ℂ := u * exp (↑φ * I)
      have hη₀ : ‖η₀‖ = 1 := norm_exp_ofReal_mul_I (-z.arg)
      have hη₁ : ‖η₁‖ = 1 := by
        dsimp only [η₁]
        rw [norm_mul, hη₀, norm_exp_ofReal_mul_I, mul_one]
      have hη_sum : η₀ * (r i₀ : ℂ) + η₁ * (r i₁ : ℂ) = (target : ℂ) := by
        calc
          η₀ * (r i₀ : ℂ) + η₁ * (r i₁ : ℂ)
              = u * z := by simp only [η₀, η₁, z]; ring
          _ = u * (↑‖z‖ * exp (↑z.arg * I)) := by rw [norm_mul_exp_arg_mul_I]
          _ = ↑‖z‖ * (exp (↑(-z.arg) * I) * exp (↑z.arg * I)) := by simp only [u]; ring
          _ = ↑‖z‖ * exp (↑(-z.arg) * I + ↑z.arg * I) := by rw [← exp_add]
          _ = (target : ℂ) := by
              have hnorm_z : ‖z‖ = target := hφ
              have hexp0 : ↑(-z.arg) * I + ↑z.arg * I = (0 : ℂ) := by push_cast; ring
              rw [hnorm_z, hexp0, exp_zero, mul_one]
      have hs_card : s.card = m + 1 := by
        rw [Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, hcard]
        omega
      have hcard' : Fintype.card (Option {j : κ // j ∈ s}) = m + 2 := by
        rw [Fintype.card_option, Fintype.card_coe, hs_card]
      let r' : Option {j : κ // j ∈ s} → ℝ := fun x ↦
        match x with
        | none => target
        | some j => r j.1
      have hr'_nonneg : ∀ x, 0 ≤ r' x := by
        rintro (_ | ⟨j, hj⟩)
        · exact h_target_nonneg
        · exact hr_nonneg j
      have hsum' : ∑ x, r' x = target + R := by
        rw [Fintype.sum_option]
        exact congrArg (target + ·) (Finset.sum_coe_sort s r)
      have hr'_poly : ∀ x, 2 * r' x ≤ ∑ y, r' y := by
        rw [hsum']
        rintro (_ | ⟨j, hj⟩)
        · linarith [min_le_right (r i₀ + r i₁) R]
        · rcases le_total (r i₀ + r i₁) R with hle | hle
          · have ht : target = r i₀ + r i₁ := min_eq_left hle
            linarith [hr_poly j]
          · have ht : target = R := min_eq_right hle
            have hj_le : r j ≤ R := Finset.single_le_sum (fun k _ ↦ hr_nonneg k) hj
            linarith
      obtain ⟨ω', hω', hω'_sum⟩ :=
        ih (m + 2) (by omega) (Option {j : κ // j ∈ s}) hcard' r' hr'_nonneg hr'_poly
      let ω : κ → ℂ := fun j ↦
        if hj : j ∈ s then ω' (some ⟨j, hj⟩)
        else if j = i₀ then ω' none * η₀
        else ω' none * η₁
      refine ⟨ω, fun j ↦ ?_, ?_⟩
      · by_cases hj : j ∈ s
        · dsimp only [ω]
          rw [dite_eq_left hj]
          exact hω' (some ⟨j, hj⟩)
        · dsimp only [ω]
          rw [dite_eq_right hj]
          split_ifs
          · rw [norm_mul, hω' none, hη₀, mul_one]
          · rw [norm_mul, hω' none, hη₁, mul_one]
      · have hi₀_not : i₀ ∉ s := fun h ↦ Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
        have hi₁_not : i₁ ∉ s := Finset.notMem_erase _ _
        have hω_i₀ : ω i₀ = ω' none * η₀ := by
          dsimp only [ω]
          rw [dite_eq_right hi₀_not, ite_eq_left rfl]
        have hω_i₁ : ω i₁ = ω' none * η₁ := by
          dsimp only [ω]
          rw [dite_eq_right hi₁_not, ite_eq_right hi₁_ne]
        have hω_s : ∑ j ∈ s, ω j * (r j : ℂ) =
            ∑ j : {j : κ // j ∈ s}, ω' (some j) * (r j.1 : ℂ) := by
          rw [← Finset.sum_coe_sort s (fun j ↦ ω j * (r j : ℂ))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [ω]
          rw [dite_eq_left j.2]
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ω j * (r j : ℂ)) (Finset.mem_univ i₀),
          ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun j ↦ ω j * (r j : ℂ)) hi₁_mem]
        change ω i₀ * (r i₀ : ℂ) + (ω i₁ * (r i₁ : ℂ) + ∑ j ∈ s, ω j * (r j : ℂ)) = 0
        rw [hω_i₀, hω_i₁, hω_s]
        calc
          ω' none * η₀ * (r i₀ : ℂ) +
              (ω' none * η₁ * (r i₁ : ℂ) +
                ∑ j : {j : κ // j ∈ s}, ω' (some j) * (r j.1 : ℂ))
              = ω' none * (η₀ * (r i₀ : ℂ) + η₁ * (r i₁ : ℂ)) +
                  ∑ j : {j : κ // j ∈ s}, ω' (some j) * (r j.1 : ℂ) := by ring
          _ = ω' none * (target : ℂ) +
                ∑ j : {j : κ // j ∈ s}, ω' (some j) * (r j.1 : ℂ) := by rw [hη_sum]
          _ = ∑ x, ω' x * (r' x : ℂ) := by rw [Fintype.sum_option]
          _ = 0 := hω'_sum

/-- **Polygon closure theorem**: if `c : ι → ℂ` satisfies `∀ i, 2 * ‖c i‖ ≤ ∑ j, ‖c j‖`, then
there exist unit-modulus weights `θ : ι → ℂ` with `∑ i, θ i * c i = 0`. -/
theorem exists_sum_mul_eq_zero_of_two_mul_le {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (hc : ∀ i, 2 * ‖c i‖ ≤ ∑ j, ‖c j‖) :
    ∃ θ : ι → ℂ, (∀ i, ‖θ i‖ = 1) ∧ ∑ i, θ i * c i = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let r : Fin (Fintype.card ι) → ℝ := fun k ↦ ‖c (e.symm k)‖
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k ↦ norm_nonneg _
  have hr_poly : ∀ k, 2 * r k ≤ ∑ j, r j := by
    intro k
    rw [Equiv.sum_comp e.symm (fun i ↦ ‖c i‖)]
    exact hc (e.symm k)
  obtain ⟨ω, hω, hω_sum⟩ := exists_unit_mul_ofReal_sum_eq_zero
    (Fintype.card ι) (Fin (Fintype.card ι)) (Fintype.card_fin _) r hr_nonneg hr_poly
  let θ : ι → ℂ := fun i ↦ ω (e i) * starRingEnd ℂ (phaseAlign c i)
  refine ⟨θ, fun i ↦ ?_, ?_⟩
  · rw [norm_mul, hω (e i), Complex.norm_conj, norm_phaseAlign, mul_one]
  · have hterm : ∀ i, θ i * c i = ω (e i) * (r (e i) : ℂ) := by
      intro i
      simp only [θ, r, Equiv.symm_apply_apply]
      rw [mul_assoc, starRingEnd_phaseAlign_mul]
    simp_rw [hterm, Equiv.sum_comp e (fun k ↦ ω k * (r k : ℂ))]
    exact hω_sum

end PolygonClosure

section ModulusRange

/-- Attainment of `Complex.unitCircleSumLower c`: there exists a unit-modulus weight family
`θ : ι → ℂ` such that `‖∑ i, θ i * c i‖ = unitCircleSumLower c`. -/
theorem exists_norm_sum_mul_eq_unitCircleSumLower {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    ∃ θ : ι → ℂ, (∀ i, ‖θ i‖ = 1) ∧ ‖∑ i, θ i * c i‖ = unitCircleSumLower c := by
  classical
  by_cases hzero : unitCircleSumLower c = 0
  · obtain ⟨θ, hθ, hsum⟩ :=
      exists_sum_mul_eq_zero_of_two_mul_le c ((unitCircleSumLower_eq_zero_iff c).mp hzero)
    exact ⟨θ, hθ, by rw [hsum, norm_zero, hzero]⟩
  · have hne : Nonempty ι := by
      by_contra h
      apply hzero
      rw [unitCircleSumLower_def, dite_eq_right h]
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖c i‖)
    have hpos : 0 < 2 * ‖c i₀‖ - ∑ j, ‖c j‖ := by
      by_contra hle
      push Not at hle
      apply hzero
      rw [unitCircleSumLower_def, dite_eq_left hne, hi₀, max_eq_left hle]
    have hlow_eq : unitCircleSumLower c = 2 * ‖c i₀‖ - ∑ j, ‖c j‖ := by
      rw [unitCircleSumLower_def, dite_eq_left hne, hi₀, max_eq_right hpos.le]
    let θ : ι → ℂ := fun i ↦
      if i = i₀ then starRingEnd ℂ (phaseAlign c i) else - starRingEnd ℂ (phaseAlign c i)
    refine ⟨θ, fun i ↦ ?_, ?_⟩
    · simp only [θ]
      split_ifs <;> simp
    · have hsum_split : ∑ i, θ i * c i = ((2 * ‖c i₀‖ - ∑ j, ‖c j‖ : ℝ) : ℂ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ θ i * c i) (Finset.mem_univ i₀)]
        have hi₀_term : θ i₀ * c i₀ = ↑‖c i₀‖ := by
          simp only [θ, ite_true]
          exact starRingEnd_phaseAlign_mul c i₀
        have herase_term : ∑ i ∈ Finset.univ.erase i₀, θ i * c i =
            - ∑ i ∈ Finset.univ.erase i₀, (‖c i‖ : ℂ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [θ, Finset.ne_of_mem_erase hi, ite_false, neg_mul]
          rw [starRingEnd_phaseAlign_mul]
        have hnorm_sum : ‖c i₀‖ + ∑ i ∈ Finset.univ.erase i₀, ‖c i‖ = ∑ j, ‖c j‖ :=
          Finset.add_sum_erase Finset.univ (fun i ↦ ‖c i‖) (Finset.mem_univ i₀)
        rw [hi₀_term, herase_term, ← ofReal_sum, ← sub_eq_add_neg, ← ofReal_sub]
        congr 1
        linarith
      rw [hsum_split, Complex.norm_of_nonneg hpos.le, hlow_eq]

/-- Attainment of `Complex.unitCircleSumUpper c`: there exists a unit-modulus weight family
`θ : ι → ℂ` such that `‖∑ i, θ i * c i‖ = unitCircleSumUpper c`. -/
theorem exists_norm_sum_mul_eq_unitCircleSumUpper {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    ∃ θ : ι → ℂ, (∀ i, ‖θ i‖ = 1) ∧ ‖∑ i, θ i * c i‖ = unitCircleSumUpper c := by
  let θ : ι → ℂ := fun i ↦ starRingEnd ℂ (phaseAlign c i)
  refine ⟨θ, fun i ↦ ?_, ?_⟩
  · rw [Complex.norm_conj, norm_phaseAlign]
  · have hsum : ∑ i, θ i * c i = (unitCircleSumUpper c : ℂ) := by
      simp_rw [θ, starRingEnd_phaseAlign_mul]
      rw [← ofReal_sum, ← unitCircleSumUpper_def]
    rw [hsum, Complex.norm_of_nonneg (zero_le_unitCircleSumUpper c)]

/-- **Exact modulus range theorem**: a real number `r` equals `‖∑ i, θ i * c i‖` for some
unit-modulus weight family `θ : ι → ℂ` if and only if
`unitCircleSumLower c ≤ r ∧ r ≤ unitCircleSumUpper c`. -/
theorem mem_range_norm_sum_mul_iff {ι : Type*} [Fintype ι] (c : ι → ℂ) (r : ℝ) :
    (∃ θ : ι → ℂ, (∀ i, ‖θ i‖ = 1) ∧ ‖∑ i, θ i * c i‖ = r) ↔
      unitCircleSumLower c ≤ r ∧ r ≤ unitCircleSumUpper c := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨unitCircleSumLower_le_norm_sum_mul c θ hθ, norm_sum_mul_le_unitCircleSumUpper c θ hθ⟩
  · rintro ⟨hr₁, hr₂⟩
    obtain ⟨θ_min, hθ_min, hmin⟩ := exists_norm_sum_mul_eq_unitCircleSumLower c
    obtain ⟨θ_max, hθ_max, hmax⟩ := exists_norm_sum_mul_eq_unitCircleSumUpper c
    let γ : ℝ → ι → ℂ := fun t i ↦
      exp (↑((1 - t) * (θ_min i).arg + t * (θ_max i).arg) * I)
    let g : ℝ → ℝ := fun t ↦ ‖∑ i, γ t i * c i‖
    have hg_cont : Continuous g := by fun_prop
    have hγ₀ : γ 0 = θ_min := by
      ext i
      simp only [γ, sub_zero, one_mul, zero_mul, add_zero]
      have h := norm_mul_exp_arg_mul_I (θ_min i)
      rwa [hθ_min i, ofReal_one, one_mul] at h
    have hγ₁ : γ 1 = θ_max := by
      ext i
      simp only [γ, sub_self, zero_mul, one_mul, zero_add]
      have h := norm_mul_exp_arg_mul_I (θ_max i)
      rwa [hθ_max i, ofReal_one, one_mul] at h
    have hg₀ : g 0 = unitCircleSumLower c := by simp [g, hγ₀, hmin]
    have hg₁ : g 1 = unitCircleSumUpper c := by simp [g, hγ₁, hmax]
    have hmem : r ∈ Set.Icc (g 0) (g 1) := by
      rw [hg₀, hg₁]
      exact ⟨hr₁, hr₂⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hmem
    exact ⟨γ t, fun i ↦ norm_exp_ofReal_mul_I _, ht⟩

/-- **Polar realization**: for every `r` in `[unitCircleSumLower c, unitCircleSumUpper c]` and
every real phase `φ : ℝ`, there exist `θ₀ : ℂ` with `‖θ₀‖ = 1` and `θ : ι → ℂ` with `∀ i, ‖θ i‖ = 1`
such that `θ₀ * ∑ i, θ i * c i = ↑r * exp (↑φ * I)`. -/
theorem exists_mul_sum_mul_eq_polar {ι : Type*} [Fintype ι] (c : ι → ℂ) {r : ℝ}
    (hr₁ : unitCircleSumLower c ≤ r) (hr₂ : r ≤ unitCircleSumUpper c) (φ : ℝ) :
    ∃ (θ₀ : ℂ) (θ : ι → ℂ),
      ‖θ₀‖ = 1 ∧ (∀ i, ‖θ i‖ = 1) ∧ θ₀ * ∑ i, θ i * c i = ↑r * exp (↑φ * I) := by
  obtain ⟨θ, hθ, hS⟩ := (mem_range_norm_sum_mul_iff c r).mpr ⟨hr₁, hr₂⟩
  let S : ℂ := ∑ i, θ i * c i
  let θ₀ : ℂ := exp (↑(φ - S.arg) * I)
  refine ⟨θ₀, θ, norm_exp_ofReal_mul_I _, hθ, ?_⟩
  calc
    θ₀ * S = exp (↑(φ - S.arg) * I) * (↑‖S‖ * exp (↑S.arg * I)) := by
        rw [norm_mul_exp_arg_mul_I]
    _ = ↑‖S‖ * (exp (↑(φ - S.arg) * I) * exp (↑S.arg * I)) := by ring
    _ = ↑r * exp (↑(φ - S.arg) * I + ↑S.arg * I) := by
        rw [hS, ← exp_add]
    _ = ↑r * exp (↑φ * I) := by
        have hexp : ↑(φ - S.arg) * I + ↑S.arg * I = ↑φ * I := by push_cast; ring
        rw [hexp]

/-- **Principal-argument polar realization**: for every positive `r` in
`[unitCircleSumLower c, unitCircleSumUpper c]` and every `φ ∈ Set.Ioc (-Real.pi) Real.pi`, there
exist `θ₀ : ℂ` with `‖θ₀‖ = 1` and `θ : ι → ℂ` with `∀ i, ‖θ i‖ = 1` such that
`‖θ₀ * ∑ i, θ i * c i‖ = r` and `(θ₀ * ∑ i, θ i * c i).arg = φ`. -/
theorem exists_norm_and_arg_eq_of_mem_Ioc {ι : Type*} [Fintype ι] (c : ι → ℂ) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : unitCircleSumLower c ≤ r) (hr₂ : r ≤ unitCircleSumUpper c)
    {φ : ℝ} (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    ∃ (θ₀ : ℂ) (θ : ι → ℂ),
      ‖θ₀‖ = 1 ∧ (∀ i, ‖θ i‖ = 1) ∧
        ‖θ₀ * ∑ i, θ i * c i‖ = r ∧ (θ₀ * ∑ i, θ i * c i).arg = φ := by
  obtain ⟨θ₀, θ, hθ₀, hθ, h_eq⟩ := exists_mul_sum_mul_eq_polar c hr₁ hr₂ φ
  refine ⟨θ₀, θ, hθ₀, hθ, ?_, ?_⟩
  · rw [h_eq, norm_mul, Complex.norm_of_nonneg hr₀.le, norm_exp_ofReal_mul_I, mul_one]
  · rw [h_eq, exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I hr₀ hφ

/-- **Closed-annulus image theorem**: a complex number `z` is of the form `∑ i, θ i * c i` for some
unit-modulus weight family `θ : ι → ℂ` if and only if
`unitCircleSumLower c ≤ ‖z‖ ∧ ‖z‖ ≤ unitCircleSumUpper c`. -/
theorem mem_range_sum_mul_iff {ι : Type*} [Fintype ι] (c : ι → ℂ) (z : ℂ) :
    (∃ θ : ι → ℂ, (∀ i, ‖θ i‖ = 1) ∧ ∑ i, θ i * c i = z) ↔
      unitCircleSumLower c ≤ ‖z‖ ∧ ‖z‖ ≤ unitCircleSumUpper c := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨unitCircleSumLower_le_norm_sum_mul c θ hθ, norm_sum_mul_le_unitCircleSumUpper c θ hθ⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ := exists_mul_sum_mul_eq_polar c h₁ h₂ z.arg
    refine ⟨fun i ↦ θ₀ * θ i, fun i ↦ by rw [norm_mul, hθ₀, hθ i, mul_one], ?_⟩
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [heq, norm_mul_exp_arg_mul_I]

end ModulusRange

end Complex
