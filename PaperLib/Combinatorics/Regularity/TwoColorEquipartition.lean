module

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Combinatorics.Regularity.EnergyIncrement
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Regularity.Partition.Energy

/-!
# Two-Color Szemerédi Equipartition Regularity Below a Seed

This module defines the quantitative regularity constants (`SzemerediRegularity.twoColorDegEps`,
`SzemerediRegularity.twoColorStartSize`, `SzemerediRegularity.twoColorDegBound`) and proves the
two-color Szemerédi regularity lemma below an arbitrary initial equipartition `P₁`
(`SimpleGraph.exists_twoColor_isUniform_equipartition_le`).

Using the sum of size-weighted partition energies `G₁.weightedEnergy P + G₂.weightedEnergy P`
(which stays monotone in the untouched graph when stepping whichever graph fails `ε'`-uniformity),
comparing size-weighted and unweighted energies on equipartitions shows that at most
`⌊16 / ε' ^ 5⌋₊ + 1` refinement steps suffice.

## Main declarations

- `SzemerediRegularity.twoColorDegEps`: internal regularity tolerance `min ε (1 / 2) ^ 2 / 16384`.
- `SzemerediRegularity.twoColorStartSize`: initial equipartition size relative to `ε`, `m₀`, `ℓ`.
- `SzemerediRegularity.twoColorDegBound`: quantitative vertex-count threshold `M(ε, m₀, ℓ)`.
- `SimpleGraph.exists_twoColor_isUniform_equipartition_le`: two-color energy-increment
  regularity lemma below a starting equipartition `P₁`.
- `SimpleGraph.twoColorDegBound_witness_pos`: positivity sanity witness for the regularity
  constants.
-/

@[expose] public section

open Finset Finpartition Fintype SzemerediRegularity

namespace SzemerediRegularity

/-- Auxiliary regularity parameter `min ε (1 / 2) ^ 2 / 16384` used in the two-color degree form
regularity construction. -/
noncomputable def twoColorDegEps (ε : ℝ) : ℝ :=
  min ε (1 / 2) ^ 2 / 16384

/-- Unfolding lemma for `SzemerediRegularity.twoColorDegEps`. -/
theorem twoColorDegEps_def (ε : ℝ) :
    twoColorDegEps ε = min ε (1 / 2) ^ 2 / 16384 :=
  (rfl)

/-- Initial equipartition size `t₀` guaranteeing cluster-count lower bounds, `W`-refinement error
bounds, and the Szemerédi energy threshold `100 ≤ 4 ^ t₀ * ε' ^ 5`. -/
noncomputable def twoColorStartSize (ε : ℝ) (m₀ ℓ : ℕ) : ℕ :=
  max (max (2 * m₀) (max (64 * ℓ * ⌈1 / min ε (1 / 2)⌉₊) 7))
    (⌈32 / (twoColorDegEps ε) ^ 5⌉₊ + 1)

/-- Unfolding lemma for `SzemerediRegularity.twoColorStartSize`. -/
theorem twoColorStartSize_def (ε : ℝ) (m₀ ℓ : ℕ) :
    twoColorStartSize ε m₀ ℓ =
      max (max (2 * m₀) (max (64 * ℓ * ⌈1 / min ε (1 / 2)⌉₊) 7))
        (⌈32 / (twoColorDegEps ε) ^ 5⌉₊ + 1) :=
  (rfl)

/-- Vertex threshold `M(ε, m₀, ℓ)` for the two-color degree form of Szemerédi's regularity lemma. -/
noncomputable def twoColorDegBound (ε : ℝ) (m₀ ℓ : ℕ) : ℕ :=
  let ε₀ := min ε (1 / 2)
  let ε' := twoColorDegEps ε
  let K := stepBound^[⌊16 / ε' ^ 5⌋₊ + 1] (twoColorStartSize ε m₀ ℓ)
  max (K * 16 ^ K) (max (⌈224 / ε' ^ 5⌉₊ * K) (2048 * K * ⌈1 / ε₀⌉₊))

/-- Unfolding lemma for `SzemerediRegularity.twoColorDegBound`. -/
theorem twoColorDegBound_def (ε : ℝ) (m₀ ℓ : ℕ) :
    twoColorDegBound ε m₀ ℓ =
      let ε₀ := min ε (1 / 2)
      let ε' := twoColorDegEps ε
      let K := stepBound^[⌊16 / ε' ^ 5⌋₊ + 1] (twoColorStartSize ε m₀ ℓ)
      max (K * 16 ^ K) (max (⌈224 / ε' ^ 5⌉₊ * K) (2048 * K * ⌈1 / ε₀⌉₊)) :=
  (rfl)

@[simp]
theorem twoColorDegEps_zero : twoColorDegEps 0 = 0 := by
  simp [twoColorDegEps_def]

@[simp]
theorem twoColorDegEps_nonneg (ε : ℝ) : 0 ≤ twoColorDegEps ε := by
  rw [twoColorDegEps_def]
  positivity

@[simp]
theorem twoColorDegEps_eq_zero {ε : ℝ} : twoColorDegEps ε = 0 ↔ ε = 0 := by
  rw [twoColorDegEps_def]
  constructor
  · intro h
    have hsq : min ε (1 / 2) ^ 2 = 0 := by linarith
    have hm : min ε (1 / 2) = 0 := sq_eq_zero_iff.1 hsq
    rcases min_cases ε (1 / 2) with ⟨he, _⟩ | ⟨he, hle⟩
    · exact he ▸ hm
    · linarith
  · rintro rfl
    simp

theorem twoColorDegEps_pos {ε : ℝ} (hε : 0 < ε) : 0 < twoColorDegEps ε := by
  rw [twoColorDegEps_def]
  have hε₀ : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  positivity

theorem seven_le_twoColorStartSize (ε : ℝ) (m₀ ℓ : ℕ) : 7 ≤ twoColorStartSize ε m₀ ℓ :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

@[simp]
theorem twoColorStartSize_pos (ε : ℝ) (m₀ ℓ : ℕ) : 0 < twoColorStartSize ε m₀ ℓ :=
  lt_of_lt_of_le (by omega) (seven_le_twoColorStartSize ε m₀ ℓ)

@[simp]
theorem twoColorDegBound_pos (ε : ℝ) (m₀ ℓ : ℕ) : 0 < twoColorDegBound ε m₀ ℓ := by
  rw [twoColorDegBound_def]
  dsimp only
  have hK : 0 < stepBound^[⌊16 / twoColorDegEps ε ^ 5⌋₊ + 1] (twoColorStartSize ε m₀ ℓ) :=
    lt_of_lt_of_le (twoColorStartSize_pos ε m₀ ℓ)
      (Function.id_le_iterate_of_id_le le_stepBound _ _)
  exact lt_of_lt_of_le (mul_pos hK (pow_pos (by norm_num) _)) (le_max_left _ _)

end SzemerediRegularity

namespace SimpleGraph

section EnergyComparison

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma four_mul_le_four_pow (t : ℕ) (ht : 1 ≤ t) : 4 * t ≤ 4 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le ht with h1 | hgt
    · have : t = 0 := by omega
      subst this; decide
    · calc 4 * (t + 1) ≤ 4 * (4 * t) := by omega
        _ ≤ 4 * 4 ^ t := Nat.mul_le_mul_left 4 (ih (by omega))
        _ = 4 ^ (t + 1) := by rw [pow_succ']

private lemma abs_part_mul_div_sub_inv_sq_le {P : Finpartition (univ : Finset V)}
    (hP : P.IsEquipartition) (hk1 : 1 ≤ #P.parts) (hkn : #P.parts ≤ Fintype.card V)
    {u v : Finset V} (hu : u ∈ P.parts) (hv : v ∈ P.parts) :
    |(#u : ℝ) * #v / (Fintype.card V : ℝ) ^ 2 - 1 / (#P.parts : ℝ) ^ 2| ≤
      3 / ((#P.parts : ℝ) * Fintype.card V) := by
  have hposV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (by omega)
  have hposK : (0 : ℝ) < #P.parts := Nat.cast_pos.2 (by omega)
  have hpart : ∀ w ∈ P.parts,
      (Fintype.card V : ℝ) - #P.parts ≤ (#w : ℝ) * #P.parts ∧
        (#w : ℝ) * #P.parts ≤ Fintype.card V + #P.parts := by
    intro w hw
    have hw_ge : Fintype.card V / #P.parts ≤ #w := by
      simpa [Finset.card_univ] using hP.average_le_card_part hw
    have hw_le : #w ≤ Fintype.card V / #P.parts + 1 := by
      simpa [Finset.card_univ] using hP.card_part_le_average_add_one hw
    have hmod := Nat.div_add_mod (Fintype.card V) #P.parts
    have hlt : Fintype.card V % #P.parts < #P.parts := Nat.mod_lt _ (by omega)
    have h1 : Fintype.card V ≤ #w * #P.parts + #P.parts := by
      calc Fintype.card V
          = #P.parts * (Fintype.card V / #P.parts) + Fintype.card V % #P.parts := hmod.symm
        _ ≤ (Fintype.card V / #P.parts) * #P.parts + #P.parts := by
            rw [mul_comm]; exact Nat.add_le_add_left hlt.le _
        _ ≤ #w * #P.parts + #P.parts := Nat.add_le_add_right (Nat.mul_le_mul_right _ hw_ge) _
    have h2 : #w * #P.parts ≤ Fintype.card V + #P.parts := by
      calc #w * #P.parts ≤ (Fintype.card V / #P.parts + 1) * #P.parts :=
            Nat.mul_le_mul_right _ hw_le
        _ = Fintype.card V / #P.parts * #P.parts + #P.parts := by ring
        _ ≤ Fintype.card V + #P.parts := by gcongr; exact Nat.div_mul_le_self _ _
    have h1R : (Fintype.card V : ℝ) ≤ (#w : ℝ) * #P.parts + #P.parts := by exact_mod_cast h1
    have h2R : (#w : ℝ) * #P.parts ≤ Fintype.card V + #P.parts := by exact_mod_cast h2
    exact ⟨by linarith, h2R⟩
  obtain ⟨hu1, hu2⟩ := hpart u hu
  obtain ⟨hv1, hv2⟩ := hpart v hv
  have hkR : (#P.parts : ℝ) ≤ Fintype.card V := Nat.cast_le.2 hkn
  have hkV0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - #P.parts := by linarith
  have hmul_lo : (Fintype.card V : ℝ) ^ 2 - 3 * (#P.parts : ℝ) * Fintype.card V ≤
      ((#u : ℝ) * #P.parts) * ((#v : ℝ) * #P.parts) := by
    nlinarith [mul_le_mul hu1 hv1 hkV0 (by positivity)]
  have hmul_hi : ((#u : ℝ) * #P.parts) * ((#v : ℝ) * #P.parts) ≤
      (Fintype.card V : ℝ) ^ 2 + 3 * (#P.parts : ℝ) * Fintype.card V := by
    nlinarith
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    field_simp
    linarith

private lemma abs_offDiagWeightedEnergy_sub_energy_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition)
    (hk1 : 1 ≤ #P.parts) (hkn : #P.parts ≤ Fintype.card V) :
    |G.offDiagWeightedEnergy P - (P.energy G : ℝ)| ≤ 3 * (#P.parts : ℝ) / Fintype.card V := by
  have hposV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (by omega)
  have hposK : (0 : ℝ) < #P.parts := Nat.cast_pos.2 (by omega)
  rw [G.offDiagWeightedEnergy_def P, Finpartition.coe_energy, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ uv ∈ P.parts.offDiag,
      |(#uv.1 * #uv.2 / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 -
        (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 / (#P.parts : ℝ) ^ 2| ≤
        3 / ((#P.parts : ℝ) * Fintype.card V) := by
    intro uv huv
    obtain ⟨hu, hv, -⟩ := Finset.mem_offDiag.1 huv
    have hd0 : (0 : ℝ) ≤ (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 := sq_nonneg _
    have hd1 : (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 ≤ 1 :=
      pow_le_one₀ (mod_cast G.edgeDensity_nonneg _ _) (mod_cast G.edgeDensity_le_one _ _)
    have hfac : (#uv.1 * #uv.2 / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 -
        (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 / (#P.parts : ℝ) ^ 2 =
        (#uv.1 * #uv.2 / (Fintype.card V : ℝ) ^ 2 - 1 / (#P.parts : ℝ) ^ 2) *
          (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 := by ring
    rw [hfac, abs_mul, abs_of_nonneg hd0]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd1).trans
      (abs_part_mul_div_sub_inv_sq_le hP hk1 hkn hu hv)
  calc ∑ uv ∈ P.parts.offDiag,
        |(#uv.1 * #uv.2 / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 -
          (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 / (#P.parts : ℝ) ^ 2|
      ≤ ∑ _uv ∈ P.parts.offDiag, (3 / ((#P.parts : ℝ) * Fintype.card V)) :=
        Finset.sum_le_sum hterm
    _ = (#P.parts.offDiag : ℝ) * (3 / ((#P.parts : ℝ) * Fintype.card V)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((#P.parts : ℝ) ^ 2) * (3 / ((#P.parts : ℝ) * Fintype.card V)) := by
        gcongr
        rw [Finset.offDiag_card]
        exact_mod_cast (by rw [sq]; exact Nat.sub_le _ _)
    _ = 3 * (#P.parts : ℝ) / Fintype.card V := by field_simp

private lemma weightedEnergy_sub_energy_le_of_isEquipartition (G : SimpleGraph V)
    [DecidableRel G.Adj] {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition)
    (hk1 : 1 ≤ #P.parts) (hkn : #P.parts ≤ Fintype.card V) :
    G.weightedEnergy P - (P.energy G : ℝ) ≤
      1 / (#P.parts : ℝ) + 4 * (#P.parts : ℝ) / Fintype.card V := by
  have hposV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (by omega)
  have hposK : (0 : ℝ) < #P.parts := Nat.cast_pos.2 (by omega)
  rw [G.weightedEnergy_eq_offDiagWeightedEnergy_add_diagWeightedEnergy P]
  have hdiag : G.diagWeightedEnergy P ≤ 1 / (#P.parts : ℝ) + 1 / Fintype.card V := by
    refine (G.diagWeightedEnergy_le_of_card_le P (m := Fintype.card V / #P.parts + 1)
      fun A hA ↦ by simpa [Finset.card_univ] using hP.card_part_le_average_add_one hA).trans ?_
    have hdiv : ((Fintype.card V / #P.parts : ℕ) : ℝ) ≤ Fintype.card V / #P.parts :=
      (le_div_iff₀ hposK).2 (by exact_mod_cast Nat.div_mul_le_self (Fintype.card V) #P.parts)
    rw [Nat.cast_add, Nat.cast_one, add_div]
    refine add_le_add ?_ le_rfl
    rw [div_le_iff₀ hposV]
    calc ((Fintype.card V / #P.parts : ℕ) : ℝ) ≤ Fintype.card V / #P.parts := hdiv
      _ = (1 / (#P.parts : ℝ)) * Fintype.card V := by ring
  have hoff := (abs_le.1 (abs_offDiagWeightedEnergy_sub_energy_le G hP hk1 hkn)).2
  have hring : 1 / (Fintype.card V : ℝ) + 3 * (#P.parts : ℝ) / Fintype.card V ≤
      4 * (#P.parts : ℝ) / Fintype.card V := by
    have hk1R : (1 : ℝ) ≤ #P.parts := by exact_mod_cast hk1
    rw [← add_div, div_le_div_iff_of_pos_right hposV]
    linarith
  linarith

private lemma energy_sub_weightedEnergy_le_of_isEquipartition (G : SimpleGraph V)
    [DecidableRel G.Adj] {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition)
    (hk1 : 1 ≤ #P.parts) (hkn : #P.parts ≤ Fintype.card V) :
    (P.energy G : ℝ) - G.weightedEnergy P ≤ 3 * (#P.parts : ℝ) / Fintype.card V := by
  have h1 := (abs_le.1 (abs_offDiagWeightedEnergy_sub_energy_le G hP hk1 hkn)).1
  have h2 := G.offDiagWeightedEnergy_le_weightedEnergy P
  linarith

end EnergyComparison

section TwoColorRegularity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma twoColor_energy_step (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition)
    {ε' : ℝ} (hε₀ : 0 < ε') (hε₁ : ε' ≤ 1) (hP₇ : 7 ≤ #P.parts)
    (hPk : 32 / ε' ^ 5 ≤ (#P.parts : ℝ)) (hPε : 100 ≤ 4 ^ #P.parts * ε' ^ 5)
    (hPα : #P.parts * 16 ^ #P.parts ≤ Fintype.card V)
    (hPn : 7 * (stepBound #P.parts : ℝ) / Fintype.card V ≤ ε' ^ 5 / 32)
    (hPG : ¬P.IsUniform G₁ ε') :
    ∃ Q : Finpartition (univ : Finset V), Q ≤ P ∧ Q.IsEquipartition ∧
      #Q.parts = stepBound #P.parts ∧
      G₁.weightedEnergy P + G₂.weightedEnergy P + ε' ^ 5 / 8 ≤
        G₁.weightedEnergy Q + G₂.weightedEnergy Q := by
  have hNonempty : Nonempty V := by
    obtain ⟨A, hA⟩ := nonempty_of_not_uniform hPG
    obtain ⟨a, -⟩ := P.nonempty_of_mem_parts hA
    exact ⟨a⟩
  let Q := increment hP G₁ ε'
  have hQP : Q ≤ P := Finpartition.bind_le _ _
  have hQeq : Q.IsEquipartition := increment_isEquipartition hP G₁ ε'
  have hQcard : #Q.parts = stepBound #P.parts := card_increment hPα hPG
  have hPkn : #P.parts ≤ Fintype.card V :=
    hPα.trans' (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _))
  have hQkn : #Q.parts ≤ Fintype.card V := by
    rw [hQcard]
    refine hPα.trans' ?_
    rw [stepBound]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
  have hQk1 : 1 ≤ #Q.parts := by rw [hQcard]; exact (by omega : 1 ≤ #P.parts).trans (le_stepBound _)
  have hinc : (P.energy G₁ : ℝ) + ε' ^ 5 / 4 ≤ Q.energy G₁ :=
    energy_increment hP hP₇ hPε hPα hPG hε₀.le hε₁
  have hP_diff := weightedEnergy_sub_energy_le_of_isEquipartition G₁ hP (by omega) hPkn
  have hQ_diff := energy_sub_weightedEnergy_le_of_isEquipartition G₁ hQeq hQk1 hQkn
  have hmono2 : G₂.weightedEnergy P ≤ G₂.weightedEnergy Q := G₂.weightedEnergy_mono_of_refines hQP
  have h1k : 1 / (#P.parts : ℝ) ≤ ε' ^ 5 / 32 := by
    have hmul : 32 ≤ (#P.parts : ℝ) * ε' ^ 5 := (div_le_iff₀ (pow_pos hε₀ 5)).1 hPk
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (by norm_num)]
    linarith
  have hstep_le : (#P.parts : ℝ) ≤ stepBound #P.parts := by exact_mod_cast le_stepBound #P.parts
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hcomb : 4 * (#P.parts : ℝ) / Fintype.card V + 3 * (#Q.parts : ℝ) / Fintype.card V ≤
      ε' ^ 5 / 32 := by
    rw [hQcard]
    calc 4 * (#P.parts : ℝ) / Fintype.card V + 3 * (stepBound #P.parts : ℝ) / Fintype.card V
        ≤ 4 * (stepBound #P.parts : ℝ) / Fintype.card V +
            3 * (stepBound #P.parts : ℝ) / Fintype.card V := by gcongr
      _ = 7 * (stepBound #P.parts : ℝ) / Fintype.card V := by ring
      _ ≤ ε' ^ 5 / 32 := hPn
  have hgap1 : G₁.weightedEnergy P + ε' ^ 5 / 8 ≤ G₁.weightedEnergy Q := by
    have hsum_err : 1 / (#P.parts : ℝ) +
        (4 * (#P.parts : ℝ) / Fintype.card V + 3 * (#Q.parts : ℝ) / Fintype.card V) ≤
        ε' ^ 5 / 16 := by
      calc 1 / (#P.parts : ℝ) +
            (4 * (#P.parts : ℝ) / Fintype.card V + 3 * (#Q.parts : ℝ) / Fintype.card V)
          ≤ ε' ^ 5 / 32 + ε' ^ 5 / 32 := add_le_add h1k hcomb
        _ = ε' ^ 5 / 16 := by ring
    have h16_8 : ε' ^ 5 / 8 + ε' ^ 5 / 16 ≤ ε' ^ 5 / 4 := by
      have : 0 ≤ ε' ^ 5 := by positivity
      linarith
    linarith
  refine ⟨Q, hQP, hQeq, hQcard, ?_⟩
  linarith

/-- **Two-color Szemerédi regularity lemma below a starting equipartition.** Given two simple
graphs `G₁, G₂` and an equipartition `P₁` of `univ` satisfying the size and vertex thresholds,
there exists an equipartition `P ≤ P₁` that is simultaneously `ε'`-uniform for both `G₁` and `G₂`,
with `#P.parts ≤ stepBound^[⌊16 / ε' ^ 5⌋₊ + 1] #P₁.parts`. -/
theorem exists_twoColor_isUniform_equipartition_le (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {P₁ : Finpartition (univ : Finset V)} (hP₁ : P₁.IsEquipartition)
    {ε' : ℝ} (hε₀ : 0 < ε') (hε₁ : ε' ≤ 1) (hP₇ : 7 ≤ #P₁.parts)
    (hPk : 32 / ε' ^ 5 ≤ (#P₁.parts : ℝ))
    (hα : stepBound^[⌊16 / ε' ^ 5⌋₊ + 1] #P₁.parts *
      16 ^ stepBound^[⌊16 / ε' ^ 5⌋₊ + 1] #P₁.parts ≤ Fintype.card V)
    (hVn : 7 * (stepBound^[⌊16 / ε' ^ 5⌋₊ + 1] #P₁.parts : ℝ) / Fintype.card V ≤ ε' ^ 5 / 32) :
    ∃ P : Finpartition (univ : Finset V), P ≤ P₁ ∧ P.IsEquipartition ∧
      P.IsUniform G₁ ε' ∧ P.IsUniform G₂ ε' ∧
      #P.parts ≤ stepBound^[⌊16 / ε' ^ 5⌋₊ + 1] #P₁.parts := by
  suffices h : ∀ i : ℕ, i ≤ ⌊16 / ε' ^ 5⌋₊ + 1 →
      ∃ P : Finpartition (univ : Finset V), P ≤ P₁ ∧ P.IsEquipartition ∧
        #P.parts ≤ stepBound^[i] #P₁.parts ∧
        ((P.IsUniform G₁ ε' ∧ P.IsUniform G₂ ε') ∨
          ε' ^ 5 / 8 * i ≤ G₁.weightedEnergy P + G₂.weightedEnergy P) by
    obtain ⟨P, hPP₁, hPeq, hPcard, hPG⟩ := h (⌊16 / ε' ^ 5⌋₊ + 1) le_rfl
    have hcontra : ε' ^ 5 / 8 * ((⌊16 / ε' ^ 5⌋₊ + 1 : ℕ) : ℝ) ≤
        G₁.weightedEnergy P + G₂.weightedEnergy P → False := by
      intro hE
      have hsum : G₁.weightedEnergy P + G₂.weightedEnergy P ≤ 2 := by
        linarith [G₁.weightedEnergy_le_one P, G₂.weightedEnergy_le_one P]
      have hgt : (2 : ℝ) < ε' ^ 5 / 8 * (⌊16 / ε' ^ 5⌋₊ + 1 : ℕ) := by
        push_cast
        calc (2 : ℝ) = ε' ^ 5 / 8 * (16 / ε' ^ 5) := by field_simp; norm_num
          _ < ε' ^ 5 / 8 * (⌊16 / ε' ^ 5⌋₊ + 1) := by gcongr; exact Nat.lt_floor_add_one _
      linarith
    rcases hPG with ⟨h1, h2⟩ | hE
    · exact ⟨P, hPP₁, hPeq, h1, h2, hPcard⟩
    · exact False.elim (hcontra hE)
  intro i hi
  induction i with
  | zero =>
    refine ⟨P₁, le_rfl, hP₁, le_rfl, Or.inr ?_⟩
    rw [Nat.cast_zero, mul_zero]
    linarith [G₁.weightedEnergy_nonneg P₁, G₂.weightedEnergy_nonneg P₁]
  | succ i ih =>
    obtain ⟨P, hPP₁, hPeq, hPcard, hPG⟩ := ih (Nat.le_of_succ_le hi)
    by_cases hunif : P.IsUniform G₁ ε' ∧ P.IsUniform G₂ ε'
    · refine ⟨P, hPP₁, hPeq, ?_, Or.inl hunif⟩
      rw [Function.iterate_succ_apply']
      exact hPcard.trans (le_stepBound _)
    replace hPG := hPG.resolve_left hunif
    have hP₁P : #P₁.parts ≤ #P.parts := Finpartition.card_mono hPP₁
    have hP₇' : 7 ≤ #P.parts := hP₇.trans hP₁P
    have hPk' : 32 / ε' ^ 5 ≤ (#P.parts : ℝ) := hPk.trans (Nat.cast_le.2 hP₁P)
    have hPε' : 100 ≤ 4 ^ #P.parts * ε' ^ 5 := by
      have hpk : 32 ≤ (#P.parts : ℝ) * ε' ^ 5 := (div_le_iff₀ (pow_pos hε₀ 5)).1 hPk'
      have h4 : (4 * (#P.parts : ℝ)) * ε' ^ 5 ≤ 4 ^ #P.parts * ε' ^ 5 := by
        gcongr; exact_mod_cast four_mul_le_four_pow #P.parts (by omega)
      nlinarith
    have hile : i ≤ ⌊16 / ε' ^ 5⌋₊ := Nat.lt_succ_iff.1 hi
    have hsize : #P.parts ≤ stepBound^[⌊16 / ε' ^ 5⌋₊] #P₁.parts :=
      hPcard.trans (Function.monotone_iterate_of_id_le le_stepBound hile _)
    have hstep_le : stepBound #P.parts ≤ stepBound^[⌊16 / ε' ^ 5⌋₊ + 1] #P₁.parts := by
      rw [Function.iterate_succ_apply']
      exact stepBound_mono hsize
    have hPα : #P.parts * 16 ^ #P.parts ≤ Fintype.card V := by
      have hK_le : #P.parts ≤ stepBound^[⌊16 / ε' ^ 5⌋₊ + 1] #P₁.parts :=
        (le_stepBound #P.parts).trans hstep_le
      exact (Nat.mul_le_mul hK_le (Nat.pow_le_pow_right (by norm_num) hK_le)).trans hα
    have hPn : 7 * (stepBound #P.parts : ℝ) / Fintype.card V ≤ ε' ^ 5 / 32 := by
      refine hVn.trans' ?_; gcongr
    have hstep_rhs : ∀ {Q : Finpartition (univ : Finset V)},
        Q ≤ P → Q.IsEquipartition → #Q.parts = stepBound #P.parts →
        G₁.weightedEnergy P + G₂.weightedEnergy P + ε' ^ 5 / 8 ≤
          G₁.weightedEnergy Q + G₂.weightedEnergy Q →
        Q ≤ P₁ ∧ Q.IsEquipartition ∧ #Q.parts ≤ stepBound^[i + 1] #P₁.parts ∧
          ((Q.IsUniform G₁ ε' ∧ Q.IsUniform G₂ ε') ∨
            ε' ^ 5 / 8 * ((i + 1 : ℕ) : ℝ) ≤ G₁.weightedEnergy Q + G₂.weightedEnergy Q) := by
      intro Q hQP hQeq hQcard hEinc
      refine ⟨hQP.trans hPP₁, hQeq, ?_, Or.inr ?_⟩
      · rw [hQcard, Function.iterate_succ_apply']; exact stepBound_mono hPcard
      · rw [Nat.cast_succ, mul_add, mul_one]; linarith
    by_cases h1 : P.IsUniform G₁ ε'
    · have h2 : ¬P.IsUniform G₂ ε' := fun h2 ↦ hunif ⟨h1, h2⟩
      obtain ⟨Q, hQP, hQeq, hQcard, hEinc⟩ :=
        twoColor_energy_step G₂ G₁ hPeq hε₀ hε₁ hP₇' hPk' hPε' hPα hPn h2
      rw [add_comm (G₂.weightedEnergy P), add_comm (G₂.weightedEnergy Q)] at hEinc
      exact ⟨Q, hstep_rhs hQP hQeq hQcard hEinc⟩
    · obtain ⟨Q, hQP, hQeq, hQcard, hEinc⟩ :=
        twoColor_energy_step G₁ G₂ hPeq hε₀ hε₁ hP₇' hPk' hPε' hPα hPn h1
      exact ⟨Q, hstep_rhs hQP hQeq hQcard hEinc⟩

end TwoColorRegularity

section Witnesses

/-- Positivity sanity witness: at `ε = 1 / 4` and `m₀ = ℓ = 1`, both `twoColorDegEps (1 / 4)` and
`twoColorDegBound (1 / 4) 1 1` are strictly positive. -/
theorem twoColorDegBound_witness_pos :
    0 < twoColorDegEps (1 / 4) ∧ 0 < twoColorDegBound (1 / 4) 1 1 :=
  ⟨twoColorDegEps_pos (by norm_num), twoColorDegBound_pos _ _ _⟩

end Witnesses

end SimpleGraph
