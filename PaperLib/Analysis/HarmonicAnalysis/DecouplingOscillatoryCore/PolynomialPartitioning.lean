module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import PaperLib.Geometry.Discrete.MassPartition.HamSandwich
import PaperLib.Geometry.RealAlgebraic.MilnorThom
import TauCeti.Topology.ConnectedComponents

/-!
# Guth $L^1$-Measure Polynomial Partitioning

This module establishes Guth's $L^1$-measure polynomial partitioning theorem on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms via iterated Ham Sandwich bisection
along Veronese embeddings.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore` theorem
  `guth_l1_measure_polynomial_partitioning`: for any dimension `1 ≤ d`, nonnegative integrable
  a nonzero polynomial `P` of degree at most `D` whose zero-set complement has at most
  `2 * 3 ^ d * D ^ d` connected components, each carrying at most
  `C_part * D ^ (-d) * ∫ x, W x` of the $L^1$ mass of `W`.

## References

* L. Guth, *A restriction estimate using polynomial partitioning*, J. Amer. Math. Soc. 29 (2016),
  371–413.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace BigOperators

namespace PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

section GuthL1Partitioning

private lemma volume_eval_eq_zero_of_ne_zero :
    ∀ {d : ℕ} (Q : MvPolynomial (Fin d) ℝ), Q ≠ 0 →
      (volume : Measure (Fin d → ℝ)) {y | MvPolynomial.eval y Q = 0} = 0
  | 0, Q, hQ => by
    have hdeg0 : Q.totalDegree ≤ 0 := by
      rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun s _ ↦ by rw [Subsingleton.elim s 0]; simp
    have hQ_c : Q = MvPolynomial.C (Q.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg0)
    have hc : Q.coeff 0 ≠ 0 := fun h ↦ hQ (by simpa [h] using hQ_c)
    have hemp : {y : Fin 0 → ℝ | MvPolynomial.eval y Q = 0} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rw [hQ_c, MvPolynomial.eval_C]; exact hc
    rw [hemp, measure_empty]
  | m + 1, Q, hQ => by
    let q : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m Q
    have hq_ne : q ≠ 0 := fun h0 ↦
      hQ ((MvPolynomial.finSuccEquiv ℝ m).injective (by simpa [q] using h0))
    let a : MvPolynomial (Fin m) ℝ := q.leadingCoeff
    have ha_null : (volume : Measure (Fin m → ℝ)) {y' | MvPolynomial.eval y' a = 0} = 0 :=
      volume_eval_eq_zero_of_ne_zero a (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
    let S : Set (Fin (m + 1) → ℝ) := {y | MvPolynomial.eval y Q = 0}
    have hS_meas : MeasurableSet S :=
      (isClosed_eq (MvPolynomial.continuous_eval Q) continuous_const).measurableSet
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have he_mp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    rw [show volume S = (volume.prod volume) (e.symm ⁻¹' S) from
        (he_mp.symm.measure_preimage hS_meas.nullMeasurableSet).symm,
      Measure.prod_apply_symm (e.symm.measurable hS_meas)]
    have hae : ∀ᵐ y' ∂(volume : Measure (Fin m → ℝ)), MvPolynomial.eval y' a ≠ 0 :=
      ae_iff.mpr (by simpa only [not_not] using ha_null)
    refine lintegral_eq_zero_of_ae_eq_zero (hae.mono fun y' hy' ↦ ?_)
    change (volume : Measure ℝ) {t : ℝ | MvPolynomial.eval (e.symm (t, y')) Q = 0} = 0
    let r : Polynomial ℝ := Polynomial.map (MvPolynomial.eval y') q
    have hr_ne : r ≠ 0 := fun hr0 ↦ hy' <| by
      simpa [r, Polynomial.coeff_map,
        a] using congrArg (fun p : Polynomial ℝ ↦ p.coeff q.natDegree) hr0
    have hsub : {t : ℝ | MvPolynomial.eval (e.symm (t, y')) Q =
      0} ⊆ (r.roots.toFinset : Set ℝ) := by
      intro t ht
      have hcons : e.symm (t, y') = fun i : Fin (m + 1) ↦ Fin.cases t y' i := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      have hev : MvPolynomial.eval (e.symm (t, y')) Q = r.eval t := by
        rw [hcons]
        have h1 := MvPolynomial.eval_polynomial_eval_finSuccEquiv Q (MvPolynomial.C t) (x := y')
        simp only [MvPolynomial.eval_C] at h1
        rw [← h1]
        change MvPolynomial.eval y' (Polynomial.eval (MvPolynomial.C t) q) = r.eval t
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
          map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [mem_ofPred_eq, hev] at ht
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr ht))
    exact measure_mono_null hsub ((Finset.finite_toSet _).measure_zero volume)

private noncomputable def r2 (d : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))

private lemma one_lt_r2 {d : ℕ} (hd : 1 ≤ d) : 1 < r2 d :=
  Real.one_lt_rpow (by norm_num) (div_pos one_pos (by exact_mod_cast (by omega : 0 < d)))

private lemma r2_le_two {d : ℕ} (hd : 1 ≤ d) : r2 d ≤ 2 :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity))).trans_eq (Real.rpow_one 2)

private lemma r2_pow_d {d : ℕ} (hd : 1 ≤ d) : (r2 d) ^ d = 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  dsimp [r2]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd_ne,
    Real.rpow_one]

private lemma r2_pow_mul_d {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : ((r2 d) ^ n) ^ d = (2 : ℝ) ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, r2_pow_d hd]

private noncomputable def l1ScaleConst (d : ℕ) : ℝ :=
  if d = 0 then 1 else (4 * (d : ℝ) + 1) / (r2 d - 1)

private lemma five_le_l1ScaleConst {d : ℕ} (hd : 1 ≤ d) : 5 ≤ l1ScaleConst d := by
  have hd_ne : d ≠ 0 := by omega
  have hr_gt := one_lt_r2 hd; have hr_le := r2_le_two hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [l1ScaleConst, hd_ne, ↓reduceIte, le_div_iff₀ (sub_pos.mpr hr_gt)]; linarith

private noncomputable def l1CoordDeg (d j : ℕ) : ℕ := Nat.ceil ((r2 d) ^ (j + 1))

private lemma card_box_ge_two_pow {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    2 ^ j ≤ (l1CoordDeg d j + 1) ^ d := by
  have hr_pos : 0 ≤ (r2 d) ^ (j + 1) := pow_nonneg (zero_le_one.trans (one_lt_r2 hd).le) _
  have hpow_r : (2 : ℝ) ^ (j + 1) ≤ (l1CoordDeg d j : ℝ) ^ d := by
    rw [← r2_pow_mul_d hd (j + 1)]; exact pow_le_pow_left₀ hr_pos (Nat.le_ceil _) d
  have hpow_n : 2 ^ (j + 1) ≤ (l1CoordDeg d j) ^ d := by exact_mod_cast hpow_r
  exact (Nat.pow_le_pow_right two_pos (Nat.le_succ j)).trans
    (hpow_n.trans (Nat.pow_le_pow_left (Nat.le_succ _) d))

private lemma exists_l1ExpEmb {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    ∃ emb : Fin (2 ^ j) ↪ (Fin d →₀ ℕ),
      (∀ c : Fin (2 ^ j), emb c ≠ 0) ∧
      (∀ c : Fin (2 ^ j), (emb c).sum (fun _ a ↦ a) ≤ d * l1CoordDeg d j + 1) := by
  let eBox : Fin ((l1CoordDeg d j + 1) ^ d) ≃ (Fin d → Fin (l1CoordDeg d j + 1)) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let i0 : Fin d := ⟨0, hd⟩
  let embFun : Fin (2 ^ j) → (Fin d →₀ ℕ) := fun c ↦
    Finsupp.equivFunOnFinite.symm
      (fun i : Fin d ↦ (eBox (Fin.castLE (card_box_ge_two_pow hd j) c) i).1) +
      Finsupp.single i0 1
  let emb : Fin (2 ^ j) ↪ (Fin d →₀ ℕ) :=
    { toFun := embFun
      inj' := fun c₁ c₂ hEq ↦ by
        have hEq' := add_right_cancel hEq
        have heBox : eBox (Fin.castLE (card_box_ge_two_pow hd j) c₁) =
            eBox (Fin.castLE (card_box_ge_two_pow hd j) c₂) :=
          funext fun i ↦ Fin.ext (by simpa using DFunLike.congr_fun hEq' i)
        exact Fin.castLE_injective _ (eBox.injective heBox) }
  refine ⟨emb, fun c h0 ↦ ?_, fun c ↦ ?_⟩
  · have hc0 := DFunLike.congr_fun h0 i0
    change embFun c i0 = 0 at hc0; dsimp only [embFun] at hc0
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hc0; omega
  · change (embFun c).sum (fun _ a ↦ a) ≤ d * l1CoordDeg d j + 1; dsimp only [embFun]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_fintype _ (fun _ a ↦ a) (fun _ ↦ rfl)]
    refine Nat.add_le_add_right ?_ 1
    calc ∑ i : Fin d, (eBox (Fin.castLE (card_box_ge_two_pow hd j) c) i).1
        ≤ ∑ _ : Fin d, l1CoordDeg d j := Finset.sum_le_sum fun i _ ↦
          Nat.lt_succ_iff.mp (eBox (Fin.castLE (card_box_ge_two_pow hd j) c) i).2
      _ = d * l1CoordDeg d j := by simp

private noncomputable def l1ExpEmb {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    Fin (2 ^ j) ↪ (Fin d →₀ ℕ) := (exists_l1ExpEmb hd j).choose

private lemma l1ExpEmb_ne_zero {d : ℕ} (hd : 1 ≤ d) (j : ℕ) (c : Fin (2 ^ j)) :
    l1ExpEmb hd j c ≠ 0 := (exists_l1ExpEmb hd j).choose_spec.1 c

private lemma l1ExpEmb_sum_le {d : ℕ} (hd : 1 ≤ d) (j : ℕ) (c : Fin (2 ^ j)) :
    (l1ExpEmb hd j c).sum (fun _ a ↦ a) ≤ d * l1CoordDeg d j + 1 :=
  (exists_l1ExpEmb hd j).choose_spec.2 c

private lemma sum_l1Factor_degrees_le {d S D : ℕ} (hd : 1 ≤ d)
    (hS_low : l1ScaleConst d * (r2 d) ^ S ≤ (D : ℝ)) :
    (∑ j : Fin S, (d * l1CoordDeg d j.1 + 1)) ≤ D := by
  have hd_ne : d ≠ 0 := by omega
  have hr_gt := one_lt_r2 hd; have hr_le := r2_le_two hd
  have hsub_pos : 0 < r2 d - 1 := sub_pos.mpr hr_gt
  have hterm_le : ∀ j : ℕ, ((d * l1CoordDeg d j + 1 : ℕ) : ℝ) ≤
      (4 * (d : ℝ) + 1) * (r2 d) ^ j := fun j ↦ by
    have hceil_lt : (l1CoordDeg d j : ℝ) < (r2 d) ^ (j + 1) + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hr_gt.le) _)
    have hr_ge1 : 1 ≤ (r2 d) ^ (j + 1) := one_le_pow₀ hr_gt.le
    have hrj_nn : 0 ≤ (r2 d) ^ j := pow_nonneg (zero_le_one.trans hr_gt.le) _
    have hrj_ge1 : 1 ≤ (r2 d) ^ j := one_le_pow₀ hr_gt.le
    have _hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc ((d * l1CoordDeg d j + 1 : ℕ) : ℝ) = (d : ℝ) * (l1CoordDeg d j : ℝ) + 1 := by
          push_cast; ring
      _ ≤ (d : ℝ) * (2 * (r2 d) ^ (j + 1)) + 1 := by gcongr; linarith
      _ = 2 * (d : ℝ) * r2 d * (r2 d) ^ j + 1 := by rw [pow_succ']; ring
      _ ≤ 4 * (d : ℝ) * (r2 d) ^ j + 1 * (r2 d) ^ j := by
          have h1 : 2 * (d : ℝ) * r2 d ≤ 4 * (d : ℝ) := by nlinarith
          linarith [mul_le_mul_of_nonneg_right h1 hrj_nn]
      _ = (4 * (d : ℝ) + 1) * (r2 d) ^ j := by ring
  have hsum_r : ((∑ j : Fin S, (d * l1CoordDeg d j.1 + 1) : ℕ) : ℝ) ≤ (D : ℝ) := by
    rw [Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j ↦ ((d * l1CoordDeg d j + 1 : ℕ) : ℝ))]
    calc ∑ j ∈ Finset.range S, ((d * l1CoordDeg d j + 1 : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.range S, ((4 * (d : ℝ) + 1) * (r2 d) ^ j) :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (4 * (d : ℝ) + 1) * (((r2 d) ^ S - 1) / (r2 d - 1)) := by
          rw [← Finset.mul_sum, geom_sum_eq (ne_of_gt hr_gt) S]
      _ ≤ (4 * (d : ℝ) + 1) * ((r2 d) ^ S / (r2 d - 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hsub_pos.le)
            (by positivity)
      _ = l1ScaleConst d * (r2 d) ^ S := by simp only [l1ScaleConst, hd_ne, ↓reduceIte]; ring
      _ ≤ (D : ℝ) := hS_low
  exact_mod_cast hsum_r

private lemma exists_l1DyadicScale {d D : ℕ} (hd : 1 ≤ d)
    (hD_big : 2 * l1ScaleConst d ≤ (D : ℝ)) : ∃ S : ℕ, 1 ≤ S ∧
      l1ScaleConst d * (r2 d) ^ S ≤ (D : ℝ) ∧
      (D : ℝ) ^ d ≤ 2 * (l1ScaleConst d) ^ d * (2 : ℝ) ^ S := by
  classical
  have hr_gt := one_lt_r2 hd
  have hA_pos : 0 < l1ScaleConst d := lt_of_lt_of_le (by norm_num) (five_le_l1ScaleConst hd)
  have hex : ∃ n : ℕ, (D : ℝ) < l1ScaleConst d * (r2 d) ^ (n + 1) := by
    obtain ⟨n₀, hn₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr_gt).eventually
      (Filter.eventually_gt_atTop ((D : ℝ) / l1ScaleConst d))).exists
    refine ⟨n₀, ((div_lt_iff₀ hA_pos).mp hn₀).trans_le ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr_gt.le (Nat.le_succ n₀)) hA_pos.le
  let S : ℕ := Nat.find hex
  have hS_spec : (D : ℝ) < l1ScaleConst d * (r2 d) ^ (S + 1) := Nat.find_spec hex
  have hS_pos : 1 ≤ S := by
    by_contra h0; rw [show S = 0 by omega, zero_add, pow_one] at hS_spec
    nlinarith [r2_le_two hd]
  have hS_low : l1ScaleConst d * (r2 d) ^ S ≤ (D : ℝ) := by
    have hmin := Nat.find_min hex (show S - 1 < S by omega)
    rw [show S - 1 + 1 = S by omega] at hmin; exact not_lt.mp hmin
  have hdiv : (D : ℝ) / l1ScaleConst d ≤ r2 d * (r2 d) ^ S := by
    rw [div_le_iff₀ hA_pos]; have hpow' : (r2 d) ^ (S + 1) = r2 d * (r2 d) ^ S := pow_succ' _ _
    rw [hpow'] at hS_spec; linarith
  have hpow := pow_le_pow_left₀ (by positivity) hdiv d
  rw [div_pow, mul_pow, r2_pow_d hd, r2_pow_mul_d hd S, div_le_iff₀ (pow_pos hA_pos d)] at hpow
  exact ⟨S, hS_pos, hS_low, by linarith⟩

private def eucSignCell {d s : ℕ} (P : Fin s → MvPolynomial (Fin d) ℝ)
    (σ : Fin s → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin s, if σ j then 0 < MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) (P j)
    else MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) (P j) < 0}

private lemma measurableSet_eucSignCell {d s : ℕ} (P : Fin s → MvPolynomial (Fin d) ℝ)
    (σ : Fin s → Bool) : MeasurableSet (eucSignCell P σ) := by
  have heq : eucSignCell P σ = ⋂ j : Fin s, {x : EuclideanSpace ℝ (Fin d) |
      if σ j then 0 < MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) (P j)
      else MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) (P j) < 0} := by
    ext x; simp [eucSignCell]
  rw [heq]; refine MeasurableSet.iInter fun j ↦ ?_
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) (P j) :=
    (MvPolynomial.continuous_eval (P j)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  cases σ j <;> [exact (isOpen_lt hcont continuous_const).measurableSet;
    exact (isOpen_lt continuous_const hcont).measurableSet]

private noncomputable def linCombPoly {d N : ℕ} (emb : Fin N ↪ (Fin d →₀ ℕ))
    (u : EuclideanSpace ℝ (Fin N)) (c : ℝ) : MvPolynomial (Fin d) ℝ :=
  (∑ k : Fin N, MvPolynomial.C (u k) * MvPolynomial.monomial (emb k) (1 : ℝ)) - MvPolynomial.C c

private lemma linCombPoly_ne_zero {d N : ℕ} {emb : Fin N ↪ (Fin d →₀ ℕ)}
    (hemb : ∀ k, emb k ≠ 0) {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) (c : ℝ) :
    linCombPoly emb u c ≠ 0 := by
  have hcoeff : ∀ k : Fin N, (linCombPoly emb u c).coeff (emb k) = u k := fun k ↦ by
    dsimp only [linCombPoly]; rw [sub_eq_add_neg]; change AddMonoidAlgebra.coeff _ (emb k) = u k
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg]
    change (∑ k, MvPolynomial.C (u k) * MvPolynomial.monomial (emb k) (1 : ℝ)).coeff (emb k) +
      -((MvPolynomial.C c).coeff (emb k)) = u k
    simp only [MvPolynomial.coeff_C, (hemb k).symm, ↓reduceIte, neg_zero, add_zero]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [emb.injective.ne hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  intro h0
  have hu0 : u = 0 := by
    ext k; simpa [hcoeff k] using congrArg (fun p : MvPolynomial (Fin d) ℝ ↦ p.coeff (emb k)) h0
  rw [hu0, norm_zero] at hu; exact zero_ne_one hu

private lemma linCombPoly_eval {d N : ℕ} (emb : Fin N ↪ (Fin d →₀ ℕ))
    (u : EuclideanSpace ℝ (Fin N)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) (linCombPoly emb u c) =
      inner ℝ u (WithLp.toLp 2 fun k : Fin N ↦ MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x)
        (MvPolynomial.monomial (emb k) (1 : ℝ))) - c := by
  have hin : inner ℝ u (WithLp.toLp 2 fun k : Fin N ↦
      MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) (MvPolynomial.monomial (emb k) (1 : ℝ))) =
      ∑ k : Fin N, u k * MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x)
        (MvPolynomial.monomial (emb k) (1 : ℝ)) := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  simp only [linCombPoly, map_sub, map_sum, map_mul, MvPolynomial.eval_C, ← hin]

private lemma exists_bisect_poly_step {d j : ℕ} (hd : 1 ≤ d)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≪ volume)
    (P : Fin j → MvPolynomial (Fin d) ℝ)
    (hbal : ∀ σ : Fin j → Bool, (2 : ENNReal) ^ j * μ₀ (eucSignCell P σ) = μ₀ Set.univ) :
    ∃ Q : MvPolynomial (Fin d) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ d * l1CoordDeg d j + 1 ∧
      ∀ σ : Fin (j + 1) → Bool,
        (2 : ENNReal) ^ (j + 1) * μ₀ (eucSignCell (Fin.snoc P Q) σ) = μ₀ Set.univ := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (2 ^ j)) := fun x ↦
    WithLp.toLp 2 fun k : Fin (2 ^ j) ↦ MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x)
      (MvPolynomial.monomial (l1ExpEmb hd j k) (1 : ℝ))
  have hΦ_meas : Measurable Φ :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ (MvPolynomial.continuous_eval _).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)))).measurable
  let eIdx : Fin (2 ^ j) ≃ (Fin j → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  let ν : Fin (2 ^ j) → Measure (EuclideanSpace ℝ (Fin (2 ^ j))) :=
    fun r ↦ (μ₀.restrict (eucSignCell P (eIdx r))).map Φ
  have hν_fin : ∀ r, IsFiniteMeasure (ν r) := fun r ↦ ⟨by
    rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top μ₀ Set.univ)⟩
  have hν_null : ∀ r, PaperLib.MeasureTheory.IsHyperplaneNull (ν r) := fun r H hH ↦ by
    obtain ⟨u, c, hu, rfl⟩ := hH.exists_unit_normal
    have hH_meas : MeasurableSet
        (PaperLib.EuclideanSpace.hyperplaneOfNormal u c :
          Set (EuclideanSpace ℝ (Fin (2 ^ j)))) := by
      have hset : (PaperLib.EuclideanSpace.hyperplaneOfNormal u c :
          Set (EuclideanSpace ℝ (Fin (2 ^ j)))) = {z | inner ℝ u z = c} := by
        ext z; exact PaperLib.EuclideanSpace.mem_hyperplaneOfNormal_iff hu
      rw [hset]; exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [Measure.map_apply hΦ_meas hH_meas]
    let Q_H := linCombPoly (l1ExpEmb hd j) u c
    have hQ_ne : Q_H ≠ 0 := linCombPoly_ne_zero (l1ExpEmb_ne_zero hd j) hu c
    have hpre_sub : Φ ⁻¹' (PaperLib.EuclideanSpace.hyperplaneOfNormal u c :
        Set (EuclideanSpace ℝ (Fin (2 ^ j)))) ⊆
        {x : EuclideanSpace ℝ (Fin d) |
          MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) Q_H = 0} := fun x hx ↦ by
      rw [Set.mem_preimage, SetLike.mem_coe,
        PaperLib.EuclideanSpace.mem_hyperplaneOfNormal_iff hu] at hx
      change MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) Q_H = 0
      rw [linCombPoly_eval]; exact sub_eq_zero.mpr hx
    have hvol0 : volume {x : EuclideanSpace ℝ (Fin d) |
        MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) Q_H = 0} = 0 := by
      have hmp := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
        (isClosed_eq (MvPolynomial.continuous_eval Q_H) (continuous_const :
          Continuous fun _ : Fin d → ℝ ↦ (0 : ℝ))).measurableSet.nullMeasurableSet
      change volume (WithLp.ofLp ⁻¹' {y : Fin d → ℝ | MvPolynomial.eval y Q_H = 0}) = 0
      rw [hmp]; exact volume_eval_eq_zero_of_ne_zero Q_H hQ_ne
    exact measure_mono_null hpre_sub
      (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (by rw [hμ₀ hvol0])))
  obtain ⟨u, c, hu, hbis⟩ :=
    PaperLib.MeasureTheory.exists_hyperplane_bisect_fin Nat.one_le_two_pow le_rfl ν hν_null
  let Q := linCombPoly (l1ExpEmb hd j) u c
  have hQ_deg : Q.totalDegree ≤ d * l1CoordDeg d j + 1 := by
    rw [show Q = (∑ k : Fin (2 ^ j), MvPolynomial.C (u k) *
        MvPolynomial.monomial (l1ExpEmb hd j k) (1 : ℝ)) + MvPolynomial.C (-c) by
      simp [Q, linCombPoly, sub_eq_add_neg]]
    refine (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ ↦ by
        rw [MvPolynomial.C_mul_monomial]
        exact (MvPolynomial.totalDegree_monomial_le _ _).trans (l1ExpEmb_sum_le hd j k)))
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
  refine ⟨Q, linCombPoly_ne_zero (l1ExpEmb_ne_zero hd j) hu c, hQ_deg, fun σ ↦ ?_⟩
  let σ' : Fin j → Bool := Fin.init σ; let b : Bool := σ (Fin.last j)
  have heval_Q : ∀ x, MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) Q = inner ℝ u (Φ x) - c :=
    linCombPoly_eval (l1ExpEmb hd j) u c
  have hcell_eq : eucSignCell (Fin.snoc P Q) σ =
      eucSignCell P σ' ∩ if b then {x | c < inner ℝ u (Φ x)} else {x | inner ℝ u (Φ x) < c} := by
    ext x; simp only [eucSignCell, mem_ofPred_eq, mem_inter_iff]; constructor
    · refine fun hx ↦ ⟨fun i ↦ by simpa [σ', Fin.init, Fin.snoc_castSucc] using hx i.castSucc, ?_⟩
      have hlast := hx (Fin.last j); simp only [Fin.snoc_last, heval_Q] at hlast
      cases hb : σ (Fin.last j)
      · simp only [b, hb, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at hlast ⊢
        exact sub_neg.mp hlast
      · simp only [b, hb, ↓reduceIte, mem_ofPred_eq] at hlast ⊢; exact sub_pos.mp hlast
    · rintro ⟨hx', hxb⟩ i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [Fin.snoc_last, heval_Q]
        cases hb : σ (Fin.last j)
        · simp only [b, hb, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at hxb ⊢
          exact sub_neg.mpr hxb
        · simp only [b, hb, ↓reduceIte, mem_ofPred_eq] at hxb ⊢; exact sub_pos.mpr hxb
      · simpa [σ', Fin.init, Fin.snoc_castSucc] using hx' i'
  have hr := hbis (eIdx.symm σ'); dsimp only [ν] at hr; rw [Equiv.apply_symm_apply] at hr
  have hgt_m : MeasurableSet {z : EuclideanSpace ℝ (Fin (2 ^ j)) | c < inner ℝ u z} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hlt_m : MeasurableSet {z : EuclideanSpace ℝ (Fin (2 ^ j)) | inner ℝ u z < c} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have huniv_eq : μ₀ (eucSignCell P σ') = (μ₀.restrict (eucSignCell P σ')).map Φ Set.univ := by
    rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [hcell_eq, pow_succ, mul_assoc]
  cases hb : b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt_eq : μ₀ (eucSignCell P σ' ∩ {x | inner ℝ u (Φ x) < c}) =
        (μ₀.restrict (eucSignCell P σ')).map Φ {z | inner ℝ u z < c} := by
      rw [Measure.map_apply hΦ_meas hlt_m, Measure.restrict_apply (hlt_m.preimage hΦ_meas),
        Set.inter_comm]; rfl
    rw [hlt_eq, hr.2, ← huniv_eq, hbal σ']
  · simp only [↓reduceIte]
    have hgt_eq : μ₀ (eucSignCell P σ' ∩ {x | c < inner ℝ u (Φ x)}) =
        (μ₀.restrict (eucSignCell P σ')).map Φ {z | c < inner ℝ u z} := by
      rw [Measure.map_apply hΦ_meas hgt_m, Measure.restrict_apply (hgt_m.preimage hΦ_meas),
        Set.inter_comm]; rfl
    rw [hgt_eq, hr.1, ← huniv_eq, hbal σ']

private lemma exists_balanced_poly_family {d : ℕ} (hd : 1 ≤ d)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≪ volume) :
    ∀ s : ℕ, ∃ P : Fin s → MvPolynomial (Fin d) ℝ,
      (∀ j : Fin s, P j ≠ 0 ∧ (P j).totalDegree ≤ d * l1CoordDeg d j.1 + 1) ∧
      ∀ σ : Fin s → Bool, (2 : ENNReal) ^ s * μ₀ (eucSignCell P σ) = μ₀ Set.univ
  | 0 => ⟨Fin.elim0, fun j ↦ j.elim0, fun σ ↦ by
      have heq : eucSignCell (Fin.elim0 : Fin 0 → MvPolynomial (Fin d) ℝ) σ = Set.univ := by
        ext x; simp [eucSignCell]
      rw [heq, pow_zero, one_mul]⟩
  | s + 1 => by
    obtain ⟨P, hP_deg, hP_bal⟩ := exists_balanced_poly_family hd hμ₀ s
    obtain ⟨Q, hQ_ne, hQ_deg, hQ_bal⟩ := exists_bisect_poly_step hd hμ₀ P hP_bal
    refine ⟨Fin.snoc P Q, fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j, hQ_bal⟩
    · simpa using ⟨hQ_ne, hQ_deg⟩
    · simpa using hP_deg i

private lemma totalDegree_fin_prod_le {d : ℕ} : ∀ (s : ℕ) (P : Fin s → MvPolynomial (Fin d) ℝ),
    (∏ j : Fin s, P j).totalDegree ≤ ∑ j : Fin s, (P j).totalDegree
  | 0, _ => by simp
  | s + 1, P => by
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_fin_prod_le s (fun j ↦ P j.castSucc)) le_rfl)

/-- **Guth's $L^1$-measure polynomial partitioning theorem**: for every dimension `d ≥ 1`, there
exists `C_part ≥ 1` such that for every nonnegative integrable weight `W` on
`EuclideanSpace ℝ (Fin d)` and every degree `D ≥ 1`, there is a nonzero polynomial
`P : MvPolynomial (Fin d) ℝ` of total degree at most `D` whose complement
`{y : Fin d → ℝ | MvPolynomial.eval y P ≠ 0}` has at most `2 * 3 ^ d * D ^ d` connected components,
each carrying at most `C_part * D ^ (-d) * ∫ x, W x` of the $L^1$ mass of `W`. -/
theorem guth_l1_measure_polynomial_partitioning (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_part : ℝ, 1 ≤ C_part ∧
      ∀ (W : EuclideanSpace ℝ (Fin d) → ℝ), (∀ x, 0 ≤ W x) → Integrable W volume →
        ∀ D : ℕ, 1 ≤ D → ∃ P : MvPolynomial (Fin d) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
          Finite (ConnectedComponents {y : Fin d → ℝ | MvPolynomial.eval y P ≠ 0}) ∧
          Nat.card (ConnectedComponents {y : Fin d → ℝ | MvPolynomial.eval y P ≠ 0}) ≤
            2 * 3 ^ d * D ^ d ∧
          ∀ c : ConnectedComponents {y : Fin d → ℝ | MvPolynomial.eval y P ≠ 0},
            ∫ x in {x : EuclideanSpace ℝ (Fin d) |
              ∃ hy : MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) P ≠ 0,
                ConnectedComponents.mk ⟨_, hy⟩ = c}, W x ≤
              C_part * (D : ℝ) ^ (-(d : ℝ)) * ∫ x, W x := by
  let C_part : ℝ := max 1 ((2 * l1ScaleConst d) ^ d * 2)
  refine ⟨C_part, le_max_left _ _, fun W hW_nn hW_int D hD ↦ ?_⟩
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD)
  have hA_nn : 0 ≤ l1ScaleConst d := (by norm_num : (0 : ℝ) ≤ 5).trans (five_le_l1ScaleConst hd)
  by_cases hsmall : (D : ℝ) < 2 * l1ScaleConst d
  · obtain ⟨hfin, hcard⟩ :=
      PaperLib.MvPolynomial.card_connectedComponents_eval_ne_zero_le_three_pow hD
        (1 : MvPolynomial (Fin d) ℝ) (by simp)
    refine ⟨1, one_ne_zero, by simp, hfin, hcard, fun c ↦ ?_⟩
    have hD_pow : (D : ℝ) ^ d ≤ C_part := (pow_le_pow_left₀ hD_pos.le hsmall.le d).trans
      ((le_mul_of_one_le_right (by positivity) (by norm_num)).trans (le_max_right _ _))
    rw [← Real.rpow_natCast (D : ℝ) d] at hD_pow
    have hC_ge1 : 1 ≤ C_part * (D : ℝ) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg hD_pos.le]
      calc (1 : ℝ) = (D : ℝ) ^ (d : ℝ) * ((D : ℝ) ^ (d : ℝ))⁻¹ :=
            (mul_inv_cancel₀ (Real.rpow_pos_of_pos hD_pos _).ne').symm
        _ ≤ C_part * ((D : ℝ) ^ (d : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hD_pow (by positivity)
    exact (setIntegral_le_integral hW_int (ae_of_all _ hW_nn)).trans
      (le_mul_of_one_le_left (integral_nonneg hW_nn) hC_ge1)
  push Not at hsmall
  obtain ⟨S, -, hS_low, hD_pow_S⟩ := exists_l1DyadicScale hd hsmall
  let W' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (hW_int.aestronglyMeasurable.mk W x) 0
  have hW'_nn : ∀ x, 0 ≤ W' x := fun x ↦ le_max_right _ _
  have hW'_ae : W =ᵐ[volume] W' := hW_int.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
    dsimp only [W']; rw [← hx, max_eq_left (hW_nn x)]
  have hW'_int : Integrable W' volume := hW_int.congr hW'_ae
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun x ↦ ENNReal.ofReal (W' x)
  have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hlt := hW'_int.hasFiniteIntegral; rw [HasFiniteIntegral] at hlt
    rwa [show (fun x ↦ ENNReal.ofReal (W' x)) = fun x ↦ ‖W' x‖ₑ from
      funext fun x ↦ (Real.eNorm_of_nonneg (hW'_nn x)).symm]⟩
  obtain ⟨P_fam, hP_fam, hP_bal⟩ :=
    exists_balanced_poly_family (μ₀ := μ₀) hd (withDensity_absolutelyContinuous volume _) S
  let P : MvPolynomial (Fin d) ℝ := ∏ j : Fin S, P_fam j
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hP_fam j).1
  have hP_deg : P.totalDegree ≤ D := (totalDegree_fin_prod_le S P_fam).trans
    ((Finset.sum_le_sum fun j _ ↦ (hP_fam j).2).trans (sum_l1Factor_degrees_le hd hS_low))
  obtain ⟨hfin, hcard⟩ :=
    PaperLib.MvPolynomial.card_connectedComponents_eval_ne_zero_le_three_pow hD P hP_deg
  refine ⟨P, hP_ne, hP_deg, hfin, hcard, fun c ↦ ?_⟩
  obtain ⟨⟨y₀, hy₀⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  let K_c : Set (Fin d → ℝ) := connectedComponentIn {y | MvPolynomial.eval y P ≠ 0} y₀
  have hKc_conn : IsConnected K_c := isConnected_connectedComponentIn_iff.mpr hy₀
  have hKc_sub : K_c ⊆ {y | MvPolynomial.eval y P ≠ 0} :=
    connectedComponentIn_subset {y | MvPolynomial.eval y P ≠ 0} y₀
  let σ₀ : Fin S → Bool := fun j ↦ decide (0 < MvPolynomial.eval y₀ (P_fam j))
  have hKc_cell : ∀ y ∈ K_c, ∀ j : Fin S, if σ₀ j then 0 < MvPolynomial.eval y (P_fam j)
      else MvPolynomial.eval y (P_fam j) < 0 := fun y hy j ↦ by
    let sgn : K_c → Bool := fun z ↦ decide (0 < MvPolynomial.eval z.1 (P_fam j))
    have hsgn_cont : Continuous sgn := continuous_def.mpr fun U _ ↦ by
      have hj_ne : ∀ z : K_c, MvPolynomial.eval z.1 (P_fam j) ≠ 0 := fun z ↦ by
        have hz : MvPolynomial.eval z.1 (∏ i : Fin S, P_fam i) ≠ 0 := hKc_sub z.2
        rw [map_prod] at hz; exact (Finset.prod_ne_zero_iff.mp hz) j (Finset.mem_univ j)
      have hcont_j : Continuous fun z : K_c ↦ MvPolynomial.eval z.1 (P_fam j) :=
        (MvPolynomial.continuous_eval (P_fam j)).comp continuous_subtype_val
      by_cases ht : true ∈ U <;> by_cases hf : false ∈ U
      · convert isOpen_univ using 1
        ext z; simp only [mem_preimage, mem_univ, iff_true]; cases sgn z <;> assumption
      · convert isOpen_lt (continuous_const (y := (0 : ℝ))) hcont_j using 1
        ext z; simp only [mem_preimage, sgn, mem_ofPred_eq]
        by_cases hgt : 0 < MvPolynomial.eval z.1 (P_fam j) <;> simp [hgt, ht, hf]
      · convert isOpen_lt hcont_j (continuous_const (y := (0 : ℝ))) using 1
        ext z; simp only [mem_preimage, sgn, mem_ofPred_eq]
        rcases lt_or_gt_of_ne (hj_ne z) with hlt | hgt
        · simp only [decide_eq_false (not_lt.mpr hlt.le), hf, true_iff]; exact hlt
        · simp only [decide_eq_true hgt, ht, false_iff, not_lt]; exact hgt.le
      · convert isOpen_empty using 1
        ext z; simp only [mem_preimage, mem_empty_iff_false, iff_false]; cases sgn z <;> assumption
    have hEq : sgn ⟨y, hy⟩ = sgn ⟨y₀, mem_connectedComponentIn hy₀⟩ :=
      ((isPreconnected_iff_preconnectedSpace.mp hKc_conn.2).isPreconnected_univ.image sgn
        hsgn_cont.continuousOn).subsingleton ⟨⟨y, hy⟩, trivial, rfl⟩
        ⟨⟨y₀, mem_connectedComponentIn hy₀⟩, trivial, rfl⟩
    have hj_ne : MvPolynomial.eval y (P_fam j) ≠ 0 := by
      have hyP : MvPolynomial.eval y (∏ i : Fin S, P_fam i) ≠ 0 := hKc_sub hy
      rw [map_prod] at hyP; exact (Finset.prod_ne_zero_iff.mp hyP) j (Finset.mem_univ j)
    dsimp only [sgn, σ₀] at hEq ⊢
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hf : decide (0 < MvPolynomial.eval y₀ (P_fam j)) = false := by
        rw [← hEq]; simp [not_lt.mpr hlt.le]
      simp [hf, hlt]
    · have ht : decide (0 < MvPolynomial.eval y₀ (P_fam j)) = true := by rw [← hEq]; simp [hgt]
      simp [ht, hgt]
  let U_P : Set (Fin d → ℝ) := {y | MvPolynomial.eval y P ≠ 0}
  let A_c : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∃ hy : MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) P ≠ 0,
      ConnectedComponents.mk (⟨_, hy⟩ : U_P) = ConnectedComponents.mk (⟨y₀, hy₀⟩ : U_P)}
  have hAc_sub : A_c ⊆ eucSignCell P_fam σ₀ := fun x ⟨hx, hmk⟩ ↦ hKc_cell _ <| by
    dsimp only [K_c]
    rw [← (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx hy₀).mp hmk]
    exact mem_connectedComponentIn hx
  have hAc_meas : MeasurableSet A_c := by
    have hEq : A_c = (WithLp.equiv 2 (Fin d → ℝ)) ⁻¹' K_c := by
      ext x; simp only [A_c, mem_preimage, K_c, mem_ofPred_eq]
      exact ⟨fun ⟨hx, hmk⟩ ↦ by
          rw [← (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx hy₀).mp hmk]
          exact mem_connectedComponentIn hx,
        fun hxK ↦ ⟨hKc_sub hxK, (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
          (hKc_sub hxK) hy₀).mpr (connectedComponentIn_eq hxK).symm⟩⟩
    rw [hEq]
    exact ((isOpen_ne_fun (MvPolynomial.continuous_eval P)
      continuous_const).connectedComponentIn).measurableSet.preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hInt_Ac : ∫ x in A_c, W x = (μ₀ A_c).toReal := by
    rw [setIntegral_congr_ae hAc_meas (hW'_ae.mono fun x hx _ ↦ hx), withDensity_apply _ hAc_meas,
      ← ofReal_integral_eq_lintegral_ofReal hW'_int.integrableOn (ae_of_all _ hW'_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hAc_meas fun x _ ↦ hW'_nn x)]
  have hInt_univ : (μ₀ Set.univ).toReal = ∫ x, W x := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hW'_int (ae_of_all _ hW'_nn),
      ENNReal.toReal_ofReal (integral_nonneg hW'_nn), integral_congr_ae hW'_ae]
  have hμ_bal : (μ₀ (eucSignCell P_fam σ₀)).toReal =
      (2 : ℝ) ^ (-(S : ℝ)) * (μ₀ Set.univ).toReal := by
    have hr := congrArg ENNReal.toReal (hP_bal σ₀)
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero S two_ne_zero)).mpr hr
  have hpow_le : (2 : ℝ) ^ (-(S : ℝ)) ≤ C_part * (D : ℝ) ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, Real.rpow_neg hD_pos.le, Real.rpow_natCast]
    have h1 : ((2 : ℝ) ^ S)⁻¹ ≤ (2 * (l1ScaleConst d) ^ d) * ((D : ℝ) ^ d)⁻¹ := by
      rw [inv_eq_one_div, div_le_iff₀ (pow_pos two_pos S), mul_assoc,
        mul_comm ((D : ℝ) ^ d)⁻¹, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hD_pos d)]
      linarith [hD_pow_S]
    have h2 : 2 * (l1ScaleConst d) ^ d ≤ C_part := by
      have hpow1 : (l1ScaleConst d) ^ d ≤ (2 * l1ScaleConst d) ^ d :=
        pow_le_pow_left₀ hA_nn (by linarith) d
      calc 2 * (l1ScaleConst d) ^ d ≤ 2 * (2 * l1ScaleConst d) ^ d :=
            mul_le_mul_of_nonneg_left hpow1 zero_le_two
        _ = (2 * l1ScaleConst d) ^ d * 2 := by ring
        _ ≤ C_part := le_max_right _ _
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  calc ∫ x in A_c, W x = (μ₀ A_c).toReal := hInt_Ac
    _ ≤ (μ₀ (eucSignCell P_fam σ₀)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hAc_sub)
    _ = (2 : ℝ) ^ (-(S : ℝ)) * ∫ x, W x := by rw [hμ_bal, hInt_univ]
    _ ≤ (C_part * (D : ℝ) ^ (-(d : ℝ))) * ∫ x, W x :=
        mul_le_mul_of_nonneg_right hpow_le (integral_nonneg hW_nn)

end GuthL1Partitioning

end PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

end
