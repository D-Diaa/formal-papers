module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Multivariate Polynomial Zero Sets and 4D Jordan Lattice Counting

This module establishes two reusable measure-theoretic foundations for geometry of numbers:

1. `volume_mvPolynomial_zeroSet_eq_zero`: the zero set of any nonzero multivariate polynomial
   over `ℝ` has Lebesgue measure zero (by induction on dimension via `MvPolynomial.finSuccEquiv`
   and Tonelli's theorem).
2. `tendsto_lattice_count_mod`: 4D Jordan lattice point counting inside any bounded region
   `Ω ⊆ (Fin 4 → ℝ)` with `volume (frontier Ω) = 0`, restricted to a fixed congruence class
   modulo `Q` and dilated by `L = N^(1/4)`.

## Main declarations

* `TauCeti.CubicLatticeCount.volume_mvPolynomial_zeroSet_eq_zero`
* `TauCeti.CubicLatticeCount.tendsto_lattice_count_mod`
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Real

namespace TauCeti.CubicLatticeCount

/-- The zero set of a nonzero multivariate polynomial over `ℝ` has Lebesgue measure zero. -/
theorem volume_mvPolynomial_zeroSet_eq_zero :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) ℝ}, P ≠ 0 →
      volume {x : Fin n → ℝ | MvPolynomial.eval x P = 0} = 0
  | 0, P, hP => by
    have hPeq : P = MvPolynomial.C (P.coeff 0) := by
      simpa using (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm_apply_apply P |>.symm
    have hc : P.coeff 0 ≠ 0 := by
      intro h0
      apply hP
      rw [hPeq, h0, map_zero]
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      change MvPolynomial.eval x P = 0 at hx
      rw [hPeq, MvPolynomial.eval_C] at hx
      exact hc hx
    rw [hempty, measure_empty]
  | n + 1, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n P
    have hQne : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [Q] using h0))
    have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hbad : volume {y : Fin n → ℝ | MvPolynomial.eval y Q.leadingCoeff = 0} = 0 :=
      volume_mvPolynomial_zeroSet_eq_zero hlc_ne
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let S : Set (Fin (n + 1) → ℝ) := {x | MvPolynomial.eval x P = 0}
    let T : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' S
    have hSmeas : MeasurableSet S :=
      (isClosed_eq (MvPolynomial.continuous_eval (p := P)) continuous_const).measurableSet
    have hTmeas : MeasurableSet T := hSmeas.preimage e.symm.measurable
    have hvol : volume S = (volume.prod volume) T := by
      have hpre : e ⁻¹' T = S := by
        ext x; simp [T]
      rw [← hpre, hmp.measure_preimage hTmeas.nullMeasurableSet]
    rw [hvol, Measure.prod_apply_symm hTmeas]
    have hzero_ae : ∀ᵐ (y : Fin n → ℝ) ∂volume,
        volume ((fun t : ℝ ↦ (t, y)) ⁻¹' T) = 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hbad] with y hy
      have hy_ne : MvPolynomial.eval y Q.leadingCoeff ≠ 0 := hy
      let py : Polynomial ℝ := Q.map (MvPolynomial.eval y)
      have hpy_ne : py ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun f : Polynomial ℝ ↦ f.coeff Q.natDegree) h0
        simp only [py, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree]
          at hcoeff
        exact hy_ne hcoeff
      have hsub : ((fun t : ℝ ↦ (t, y)) ⁻¹' T) ⊆ {t : ℝ | py.eval t = 0} := by
        intro t ht
        change MvPolynomial.eval (e.symm (t, y)) P = 0 at ht
        have heval : MvPolynomial.eval (e.symm (t, y)) P = py.eval t := by
          have h1 : e.symm (t, y) = Fin.cons t y := by
            ext i; simp [e, MeasurableEquiv.piFinSuccAbove]
          rw [h1, MvPolynomial.eval_eq_eval_mv_eval']
        exact heval.symm.trans ht
      exact measure_mono_null hsub ((Polynomial.finite_setOfPred_isRoot hpy_ne).measure_zero volume)
    rw [lintegral_congr_ae hzero_ae, lintegral_zero]

/-- Disjoint `Q/L`-cube at lattice point `z : Fin 4 → ℤ`. -/
private noncomputable def latticeCube (Q : ℕ) (L : ℝ) (z : Fin 4 → ℤ) : Set (Fin 4 → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Ico ((z i : ℝ) / L) (((z i : ℝ) + (Q : ℝ)) / L)

private theorem measurableSet_latticeCube (Q : ℕ) (L : ℝ) (z : Fin 4 → ℤ) :
    MeasurableSet (latticeCube Q L z) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private theorem volume_latticeCube {Q : ℕ} {L : ℝ} (hL : 0 < L) (z : Fin 4 → ℤ) :
    volume (latticeCube Q L z) = ENNReal.ofReal (((Q : ℝ) / L) ^ 4) := by
  rw [latticeCube, Real.volume_pi_Ico]
  have hcoord : ∀ i : Fin 4,
      ENNReal.ofReal ((((z i : ℝ) + (Q : ℝ)) / L) - (z i : ℝ) / L) =
        ENNReal.ofReal ((Q : ℝ) / L) := fun i ↦ by
    congr 1; ring
  simp only [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg Q) hL.le) 4).symm

private theorem pairwiseDisjoint_latticeCube {Q : ℕ} {L : ℝ} (hL : 0 < L)
    (r : Fin 4 → ZMod Q) :
    Set.PairwiseDisjoint {z : Fin 4 → ℤ | ∀ i, (z i : ZMod Q) = r i} (latticeCube Q L) := by
  intro z₁ hz₁ z₂ hz₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  have h1 := hx₁ i (mem_univ i)
  have h2 := hx₂ i (mem_univ i)
  have hlt1 : (z₁ i : ℝ) < (z₂ i : ℝ) + (Q : ℝ) := by
    have : (z₁ i : ℝ) / L < ((z₂ i : ℝ) + (Q : ℝ)) / L := lt_of_le_of_lt h1.1 h2.2
    exact (div_lt_div_iff_of_pos_right hL).mp this
  have hlt2 : (z₂ i : ℝ) < (z₁ i : ℝ) + (Q : ℝ) := by
    have : (z₂ i : ℝ) / L < ((z₁ i : ℝ) + (Q : ℝ)) / L := lt_of_le_of_lt h2.1 h1.2
    exact (div_lt_div_iff_of_pos_right hL).mp this
  have hlt1Z : z₁ i < z₂ i + (Q : ℤ) := by exact_mod_cast hlt1
  have hlt2Z : z₂ i < z₁ i + (Q : ℤ) := by exact_mod_cast hlt2
  have hdvd : (Q : ℤ) ∣ z₁ i - z₂ i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hz₁ i, hz₂ i, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private theorem dist_le_of_mem_latticeCube {Q : ℕ} {L : ℝ} (hL : 0 < L)
    {z : Fin 4 → ℤ} {x : Fin 4 → ℝ} (hx : x ∈ latticeCube Q L z) :
    dist x (fun i ↦ (z i : ℝ) / L) ≤ (Q : ℝ) / L := by
  rw [dist_pi_le_iff (div_nonneg (Nat.cast_nonneg Q) hL.le)]
  intro i
  have hi := hx i (mem_univ i)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.1)]
  have : ((z i : ℝ) + (Q : ℝ)) / L - (z i : ℝ) / L = (Q : ℝ) / L := by ring
  linarith [hi.2]

private theorem exists_latticeCube_mem {Q : ℕ} (hQ : 0 < Q) {L : ℝ} (hL : 0 < L)
    (r : Fin 4 → ZMod Q) (x : Fin 4 → ℝ) :
    ∃ z : Fin 4 → ℤ, (∀ i, (z i : ZMod Q) = r i) ∧ x ∈ latticeCube Q L z := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  let z : Fin 4 → ℤ := fun i ↦
    ((r i).val : ℤ) + (Q : ℤ) * ⌊(L * x i - ((r i).val : ℝ)) / (Q : ℝ)⌋
  refine ⟨z, fun i ↦ ?_, fun i _ ↦ ?_⟩
  · simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]
  · set t : ℝ := (L * x i - ((r i).val : ℝ)) / (Q : ℝ)
    have hfl1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hfl2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    have hmul1 : (Q : ℝ) * (⌊t⌋ : ℝ) ≤ L * x i - ((r i).val : ℝ) := by
      have := (le_div_iff₀ hQpos).mp hfl1; linarith
    have hmul2 : L * x i - ((r i).val : ℝ) < (Q : ℝ) * ((⌊t⌋ : ℝ) + 1) := by
      have := (div_lt_iff₀ hQpos).mp hfl2; linarith
    have hz_cast : (z i : ℝ) = ((r i).val : ℝ) + (Q : ℝ) * (⌊t⌋ : ℝ) := by
      simp [z, t]
    constructor
    · rw [div_le_iff₀ hL, hz_cast]; linarith
    · rw [lt_div_iff₀ hL, hz_cast]; linarith

/-- 4D Jordan lattice counting in a fixed residue class modulo `Q` with scaling `L = N^(1/4)`. -/
theorem tendsto_lattice_count_mod {Ω : Set (Fin 4 → ℝ)}
    (hbd : Bornology.IsBounded Ω) (hfr : volume (frontier Ω) = 0)
    {Q : ℕ} (hQ : 0 < Q) (r : Fin 4 → ZMod Q) :
    (∀ N : ℕ, 0 < N →
      {z : Fin 4 → ℤ | (∀ i, (z i : ZMod Q) = r i) ∧
        (fun i ↦ (z i : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) ∈ Ω}.Finite) ∧
    Tendsto
      (fun N : ℕ ↦
        (({z : Fin 4 → ℤ | (∀ i, (z i : ZMod Q) = r i) ∧
          (fun i ↦ (z i : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) ∈ Ω}.ncard : ℝ) / (N : ℝ)))
      atTop (nhds (volume.real Ω / (Q : ℝ) ^ 4)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : Fin 4 → ℝ)
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  let R' := max R 0
  have hΩsub : Ω ⊆ Metric.closedBall (0 : Fin 4 → ℝ) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  have hfin : ∀ N : ℕ, 0 < N →
      {z : Fin 4 → ℤ | (∀ i, (z i : ZMod Q) = r i) ∧
        (fun i ↦ (z i : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) ∈ Ω}.Finite := by
    intro N hN
    let L : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
    have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
    let B : ℤ := ⌈L * R'⌉ + 1
    refine ((Set.finite_univ (α := Fin 4 → Finset.Icc (-B) B)).image
      (fun f : Fin 4 → Finset.Icc (-B) B ↦ fun i ↦ (f i : ℤ))).subset ?_
    intro z hz
    have hball : (fun i ↦ (z i : ℝ) / L) ∈ Metric.closedBall (0 : Fin 4 → ℝ) R' := hΩsub hz.2
    rw [Metric.mem_closedBall, dist_pi_le_iff hR0] at hball
    have hcoord : ∀ i, z i ∈ Finset.Icc (-B) B := fun i ↦ by
      have hi := hball i
      simp only [Pi.zero_apply, Real.dist_eq, sub_zero] at hi
      have habs : |(z i : ℝ)| ≤ L * R' := by
        rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at hi; linarith
      have hceil : L * R' ≤ (⌈L * R'⌉ : ℝ) := Int.le_ceil _
      have h1 : (-(B : ℝ)) ≤ (z i : ℝ) := by
        have := (abs_le.mp habs).1; dsimp only [B]; push_cast; linarith
      have h2 : (z i : ℝ) ≤ (B : ℝ) := by
        have := (abs_le.mp habs).2; dsimp only [B]; push_cast; linarith
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    exact ⟨fun i ↦ ⟨z i, hcoord i⟩, mem_univ _, by ext i; rfl⟩
  refine ⟨hfin, ?_⟩
  let Ωout (δ : ℝ) : Set (Fin 4 → ℝ) := ⋃ y ∈ Ω, Metric.ball y (2 * δ)
  let Ωin (δ : ℝ) : Set (Fin 4 → ℝ) := (⋃ y ∈ (interior Ω)ᶜ, Metric.ball y (2 * δ))ᶜ
  have hΩout_meas : ∀ δ : ℝ, MeasurableSet (Ωout δ) := fun δ ↦
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet
  have hΩout_antitone : Antitone fun n : ℕ ↦ Ωout (1 / ((n : ℝ) + 1)) := by
    intro m n hmn x hx
    simp only [Ωout, mem_iUnion, Metric.mem_ball] at hx ⊢
    obtain ⟨y, hy, hdist⟩ := hx
    refine ⟨y, hy, lt_of_lt_of_le hdist ?_⟩
    gcongr
  have hΩin_mono : Monotone fun n : ℕ ↦ Ωin (1 / ((n : ℝ) + 1)) := by
    intro m n hmn x hx
    simp only [Ωin, mem_compl_iff, mem_iUnion, Metric.mem_ball, not_exists] at hx ⊢
    intro y hy hdist
    refine hx y hy (lt_of_lt_of_le hdist ?_)
    gcongr
  have hΩout_iInter : (⋂ n : ℕ, Ωout (1 / ((n : ℝ) + 1))) = closure Ω := by
    ext x
    simp only [mem_iInter, Ωout, mem_iUnion, Metric.mem_ball, Metric.mem_closure_iff]
    constructor
    · intro hx ε hε
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      obtain ⟨y, hy, hdist⟩ := hx n
      refine ⟨y, hy, lt_trans hdist ?_⟩
      rw [mul_one_div, div_lt_iff₀ hn1]
      have h2 : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
      nlinarith
    · intro hx n
      have hpos : (0 : ℝ) < 2 * (1 / ((n : ℝ) + 1)) := by positivity
      obtain ⟨b, hb, hdb⟩ := hx _ hpos
      exact ⟨b, hb, hdb⟩
  have hΩin_iUnion : (⋃ n : ℕ, Ωin (1 / ((n : ℝ) + 1))) = interior Ω := by
    ext x
    simp only [mem_iUnion, Ωin, mem_compl_iff, Metric.mem_ball, not_exists]
    constructor
    · rintro ⟨n, hn⟩
      by_contra hnot
      exact hn x hnot (by simp only [dist_self]; positivity)
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
      refine ⟨n, fun y hy hdist ↦ hy (hball ?_)⟩
      rw [Metric.mem_ball, dist_comm]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine lt_trans hdist ?_
      rw [mul_one_div, div_lt_iff₀ hn1]
      have h2 : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
      nlinarith
  have hΩout_fin : volume (Ωout (1 / ((0 : ℕ) + 1 : ℝ))) ≠ ∞ := by
    have hsub : Ωout (1 / ((0 : ℕ) + 1 : ℝ)) ⊆ Metric.closedBall (0 : Fin 4 → ℝ) (R' + 2) := by
      intro x hx
      simp only [Ωout, mem_iUnion, Metric.mem_ball] at hx
      obtain ⟨y, hy, hdist⟩ := hx
      have hyb : dist y 0 ≤ R' := Metric.mem_closedBall.mp (hΩsub hy)
      have h2 : 2 * (1 / ((0 : ℕ) + 1 : ℝ)) = 2 := by norm_num
      rw [Metric.mem_closedBall]
      linarith [dist_triangle x y 0]
    exact ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono hsub)
  have hvol_cl_eq : volume (closure Ω) = volume Ω := by
    have hsub : closure Ω = Ω ∪ frontier Ω := by
      ext x
      constructor
      · intro hcl
        by_cases hx : x ∈ Ω
        · exact Or.inl hx
        · exact Or.inr ⟨hcl, fun hi ↦ hx (interior_subset hi)⟩
      · rintro (hx | ⟨hcl, _⟩)
        · exact subset_closure hx
        · exact hcl
    have hle1 : volume Ω ≤ volume (closure Ω) := measure_mono subset_closure
    have hle2 : volume (closure Ω) ≤ volume Ω := by
      calc volume (closure Ω) = volume (Ω ∪ frontier Ω) := by rw [hsub]
        _ ≤ volume Ω + volume (frontier Ω) := measure_union_le _ _
        _ = volume Ω := by rw [hfr, add_zero]
    exact le_antisymm hle2 hle1
  have hvol_int_eq : volume (interior Ω) = volume Ω := by
    have hsub : Ω ⊆ interior Ω ∪ frontier Ω := fun x hx ↦ by
      by_cases hi : x ∈ interior Ω
      · exact Or.inl hi
      · exact Or.inr ⟨subset_closure hx, hi⟩
    have hle1 : volume (interior Ω) ≤ volume Ω := measure_mono interior_subset
    have hle2 : volume Ω ≤ volume (interior Ω) := by
      calc volume Ω ≤ volume (interior Ω ∪ frontier Ω) := measure_mono hsub
        _ ≤ volume (interior Ω) + volume (frontier Ω) := measure_union_le _ _
        _ = volume (interior Ω) := by rw [hfr, add_zero]
    exact le_antisymm hle1 hle2
  have hvol_ne_top : volume Ω ≠ ∞ :=
    ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono hΩsub)
  have ht_out : Tendsto (fun n : ℕ ↦ (volume (Ωout (1 / ((n : ℝ) + 1)))).toReal)
      atTop (nhds (volume.real Ω)) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hΩout_meas _).nullMeasurableSet)
      hΩout_antitone ⟨0, hΩout_fin⟩
    rw [hΩout_iInter, hvol_cl_eq] at ht
    exact (ENNReal.tendsto_toReal hvol_ne_top).comp ht
  have ht_in : Tendsto (fun n : ℕ ↦ (volume (Ωin (1 / ((n : ℝ) + 1)))).toReal)
      atTop (nhds (volume.real Ω)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := volume) hΩin_mono
    rw [hΩin_iUnion, hvol_int_eq] at ht
    exact (ENNReal.tendsto_toReal hvol_ne_top).comp ht
  have hsand : ∀ (N : ℕ), 0 < N →
      let L : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
      let δ : ℝ := (Q : ℝ) / L
      let S := {z : Fin 4 → ℤ | (∀ i, (z i : ZMod Q) = r i) ∧ (fun i ↦ (z i : ℝ) / L) ∈ Ω}
      (volume (Ωin δ)).toReal / (Q : ℝ) ^ 4 ≤ (S.ncard : ℝ) / (N : ℝ) ∧
        (S.ncard : ℝ) / (N : ℝ) ≤ (volume (Ωout δ)).toReal / (Q : ℝ) ^ 4 := by
    intro N hN L δ S
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hL : 0 < L := Real.rpow_pos_of_pos hNpos _
    have hL4 : L ^ 4 = (N : ℝ) := by
      dsimp only [L]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    have hSfin : S.Finite := hfin N hN
    let SF : Finset (Fin 4 → ℤ) := hSfin.toFinset
    have hcard_eq : S.ncard = SF.card := by
      rw [← Set.ncard_coe_finset SF, Set.Finite.coe_toFinset]
    have hUvol : volume (⋃ z ∈ SF, latticeCube Q L z) =
        ENNReal.ofReal ((SF.card : ℝ) * (((Q : ℝ) / L) ^ 4)) := by
      rw [measure_biUnion_finset]
      · simp only [volume_latticeCube hL, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      · exact (pairwiseDisjoint_latticeCube hL r).subset fun z hz ↦
          ((hSfin.mem_toFinset).mp hz).1
      · intro z _; exact measurableSet_latticeCube Q L z
    have hsub_out : (⋃ z ∈ SF, latticeCube Q L z) ⊆ Ωout δ := by
      intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨z, hz, hxcube⟩ := hx
      have hzS : z ∈ S := hSfin.mem_toFinset.mp hz
      simp only [Ωout, mem_iUnion, Metric.mem_ball]
      refine ⟨fun i ↦ (z i : ℝ) / L, hzS.2, ?_⟩
      have hdist := dist_le_of_mem_latticeCube hL hxcube
      have hδpos : 0 < δ := div_pos hQpos hL
      linarith
    have hsub_in : Ωin δ ⊆ ⋃ z ∈ SF, latticeCube Q L z := by
      intro x hx
      obtain ⟨z, hzr, hxcube⟩ := exists_latticeCube_mem hQ hL r x
      have hzint : (fun i ↦ (z i : ℝ) / L) ∈ interior Ω := by
        by_contra hnot
        simp only [Ωin, mem_compl_iff, mem_iUnion, Metric.mem_ball, not_exists] at hx
        have hdist := dist_le_of_mem_latticeCube hL hxcube
        have hδpos : 0 < δ := div_pos hQpos hL
        exact hx (fun i ↦ (z i : ℝ) / L) hnot (by linarith)
      simp only [mem_iUnion]
      exact ⟨z, hSfin.mem_toFinset.mpr ⟨hzr, interior_subset hzint⟩, hxcube⟩
    have hU_ne_top : volume (⋃ z ∈ SF, latticeCube Q L z) ≠ ∞ := by
      rw [hUvol]; exact ENNReal.ofReal_ne_top
    have hOut_ne_top : volume (Ωout δ) ≠ ∞ := by
      have hsub : Ωout δ ⊆ Metric.closedBall (0 : Fin 4 → ℝ) (R' + 2 * δ) := by
        intro x hx
        simp only [Ωout, mem_iUnion, Metric.mem_ball] at hx
        obtain ⟨y, hy, hdist⟩ := hx
        have hyb : dist y 0 ≤ R' := Metric.mem_closedBall.mp (hΩsub hy)
        rw [Metric.mem_closedBall]
        linarith [dist_triangle x y 0]
      exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hsub)
    have h1 : (volume (Ωin δ)).toReal ≤ (SF.card : ℝ) * (((Q : ℝ) / L) ^ 4) := by
      have hle := ENNReal.toReal_mono hU_ne_top (measure_mono hsub_in)
      rw [hUvol, ENNReal.toReal_ofReal (by positivity)] at hle
      exact hle
    have h2 : (SF.card : ℝ) * (((Q : ℝ) / L) ^ 4) ≤ (volume (Ωout δ)).toReal := by
      have hle := ENNReal.toReal_mono hOut_ne_top (measure_mono hsub_out)
      rw [hUvol, ENNReal.toReal_ofReal (by positivity)] at hle
      exact hle
    have heq : (SF.card : ℝ) * (((Q : ℝ) / L) ^ 4) =
        ((S.ncard : ℝ) / (N : ℝ)) * (Q : ℝ) ^ 4 := by
      rw [hcard_eq, div_pow, hL4]; ring
    rw [heq] at h1 h2
    have hQ4pos : (0 : ℝ) < (Q : ℝ) ^ 4 := by positivity
    exact ⟨(div_le_iff₀ hQ4pos).mpr h1, (le_div_iff₀ hQ4pos).mpr h2⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hQ4pos : (0 : ℝ) < (Q : ℝ) ^ 4 := by positivity
  obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop.mp ht_out (ε * (Q : ℝ) ^ 4) (mul_pos hε hQ4pos)
  obtain ⟨m₂, hm₂⟩ := Metric.tendsto_atTop.mp ht_in (ε * (Q : ℝ) ^ 4) (mul_pos hε hQ4pos)
  let m : ℕ := max m₁ m₂
  have hm_out : (volume (Ωout (1 / ((m : ℝ) + 1)))).toReal <
      volume.real Ω + ε * (Q : ℝ) ^ 4 := by
    have h := hm₁ m (le_max_left m₁ m₂)
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hm_in : volume.real Ω - ε * (Q : ℝ) ^ 4 <
      (volume (Ωin (1 / ((m : ℝ) + 1)))).toReal := by
    have h := hm₂ m (le_max_right m₁ m₂)
    rw [Real.dist_eq, abs_lt] at h; linarith
  let N₀ : ℕ := max 1 (Nat.ceil (((Q : ℝ) * ((m : ℝ) + 1)) ^ 4) + 1)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (by omega : 0 < 1) (le_trans (le_max_left _ _) hN)
  have hδle : (Q : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4)) ≤ 1 / ((m : ℝ) + 1) := by
    have hLpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNpos) _
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hLpos hm1pos, one_mul]
    have hNbig : ((Q : ℝ) * ((m : ℝ) + 1)) ^ 4 ≤ (N : ℝ) := by
      have h1 : Nat.ceil (((Q : ℝ) * ((m : ℝ) + 1)) ^ 4) ≤ N :=
        le_trans (by omega) (le_trans (le_max_right _ _) hN)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h4 : (((Q : ℝ) * ((m : ℝ) + 1)) ^ 4) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hNbig (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h4
  have hΩout_mono_δ : Ωout ((Q : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) ⊆
      Ωout (1 / ((m : ℝ) + 1)) := by
    intro x hx
    simp only [Ωout, mem_iUnion, Metric.mem_ball] at hx ⊢
    obtain ⟨y, hy, hdist⟩ := hx
    exact ⟨y, hy, lt_of_lt_of_le hdist (by linarith)⟩
  have hΩin_mono_δ : Ωin (1 / ((m : ℝ) + 1)) ⊆
      Ωin ((Q : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) := by
    intro x hx
    simp only [Ωin, mem_compl_iff, mem_iUnion, Metric.mem_ball, not_exists] at hx ⊢
    intro y hy hdist
    exact hx y hy (lt_of_lt_of_le hdist (by linarith))
  obtain ⟨hlo, hhi⟩ := hsand N hNpos
  have hOut_fin_m : volume (Ωout (1 / ((m : ℝ) + 1))) ≠ ∞ :=
    ne_top_of_le_ne_top hΩout_fin (measure_mono (hΩout_antitone (Nat.zero_le m)))
  have hIn_fin_δ : volume (Ωin ((Q : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4)))) ≠ ∞ := by
    have hsub : Ωin ((Q : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) ⊆ interior Ω := fun x hx ↦ by
      by_contra hnot
      simp only [Ωin, mem_compl_iff, mem_iUnion, Metric.mem_ball, not_exists] at hx
      exact hx x hnot (by simp only [dist_self]; positivity)
    exact ne_top_of_le_ne_top hvol_ne_top (measure_mono (hsub.trans interior_subset))
  have hlo' : (volume (Ωin (1 / ((m : ℝ) + 1)))).toReal / (Q : ℝ) ^ 4 ≤
      (volume (Ωin ((Q : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))))).toReal / (Q : ℝ) ^ 4 :=
    div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hIn_fin_δ (measure_mono hΩin_mono_δ)) hQ4pos.le
  have hhi' : (volume (Ωout ((Q : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))))).toReal / (Q : ℝ) ^ 4 ≤
      (volume (Ωout (1 / ((m : ℝ) + 1)))).toReal / (Q : ℝ) ^ 4 :=
    div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hOut_fin_m (measure_mono hΩout_mono_δ)) hQ4pos.le
  rw [Real.dist_eq, abs_lt]
  have h1 : volume.real Ω / (Q : ℝ) ^ 4 - ε <
      (volume (Ωin (1 / ((m : ℝ) + 1)))).toReal / (Q : ℝ) ^ 4 := by
    have := (div_lt_div_iff_of_pos_right hQ4pos).mpr hm_in
    rwa [sub_div, mul_div_cancel_right₀ _ hQ4pos.ne'] at this
  have h2 : (volume (Ωout (1 / ((m : ℝ) + 1)))).toReal / (Q : ℝ) ^ 4 <
      volume.real Ω / (Q : ℝ) ^ 4 + ε := by
    have := (div_lt_div_iff_of_pos_right hQ4pos).mpr hm_out
    rwa [add_div, mul_div_cancel_right₀ _ hQ4pos.ne'] at this
  exact ⟨by linarith, by linarith⟩

end TauCeti.CubicLatticeCount

end
