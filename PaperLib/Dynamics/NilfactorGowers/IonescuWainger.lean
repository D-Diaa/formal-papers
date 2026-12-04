module

public import PaperLib.Dynamics.NilfactorGowers.MultiFreqLayer
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# The Multi-Frequency Ionescu–Wainger Multiplier Theorem

This file completes the **Ionescu–Wainger multi-frequency multiplier theorem** on `ℤ^d` for all
exponents `1 < p < ∞`, in both Hilbert-valued (`ℓ²(Fin M)`) and scalar forms, for individual
`PrimeGrid` layers `(ps.P.powersetCard k).biUnion (blockFreqs d ps)` as well as for the full
explicit Ionescu–Wainger frequency set `iwSet d N ρ`.

## Main results

- `exists_layer_multiFreqMult_hilbert_le`, `exists_layer_multiFreqMult_scalar_le`: general
  `PrimeGrid`-level layerwise bounds for all `1 < p < ∞`, obtained from the even-exponent and
  dual endpoint theorems in `MultiFreqLayer.lean` via finite-support Marcinkiewicz interpolation
  (`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le`).
- `exists_ionescu_wainger_even_le`: full `iwSet d N ρ` Hilbert-valued bound at even exponents
  `p = 2r` (`r ≥ 1`), requiring only the single continuous `L^{2r}(ℝ^d)` hypothesis.
- `exists_ionescu_wainger_hilbert_le`, `exists_ionescu_wainger_scalar_le`: full `iwSet d N ρ`
  Hilbert-valued and scalar Ionescu–Wainger multiplier theorems for all `1 < p < ∞`.
-/

open MeasureTheory Filter Set MeasureTheory.GaussSampling
open scoped ENNReal NNReal Topology BigOperators

namespace MeasureTheory.IonescuWainger

/-! ### 1. Layerwise Finite-Box Duality (`q = 2r / (2r - 1)`) -/

/-- **Layerwise Hilbert-valued multi-frequency bound at conjugate exponents
`q = 2r / (2r - 1) ∈ (1, 2)`** (`r ≥ 2`), obtained via finite-box duality on `ℤ^d`. -/
public theorem exists_layer_multiFreqMult_hilbert_dual_le (d r k : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ (ps : PrimeGrid) {R B : ℝ}, 0 < R → 0 ≤ B →
      (∀ U ⊆ ps.P, U.card ≤ 2 * r * k →
        ((max 16 (4 * r) : ℕ) : ℝ) * R * (ps.blockMod U : ℝ) ≤ 1) →
      ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
        (∀ j, AEStronglyMeasurable (m j) volume) →
        (∀ j ξ, ‖m j ξ‖ ≤ B) →
        (∀ j ξ, (∃ i : Fin d, R ≤ |ξ i|) → m j ξ = 0) →
        (∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
          Integrable (contFourier F) volume →
          eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ j : Fin M, ‖contMult (m j) F x‖ ^ 2))
            (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) volume ≤
            (A : ℝ≥0∞) *
              eLpNorm F (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) volume) →
      ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
        eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
            ‖∑ S ∈ ps.P.powersetCard k,
              discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2))
          (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) Measure.count ≤
          ((C * A : ℝ≥0) : ℝ≥0∞) *
            eLpNorm f (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) Measure.count := by
  classical
  obtain ⟨Cd, hCd⟩ := exists_layer_adjoint_even_le d r k hr
  let p : ℝ := 2 * (r : ℝ)
  let q : ℝ := p / (p - 1)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp_gt2 : (2 : ℝ) < p := by dsimp only [p]; linarith
  have hp1_pos : (0 : ℝ) < p - 1 := by linarith
  have hq_pos : 0 < q := div_pos (by linarith) hp1_pos
  have hq_gt1 : 1 < q := by dsimp only [q]; rw [one_lt_div hp1_pos]; linarith
  have hqp : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq_gt1, ?_⟩
    dsimp only [q]; field_simp [show p ≠ 0 by linarith, hp1_pos.ne']; ring
  let Ctot : ℝ := (Cd : ℝ) ^ (1 / p)
  refine ⟨⟨Ctot, Real.rpow_nonneg (NNReal.coe_nonneg Cd) _⟩,
    fun ps {R B} hR hB hR_mod {M} {m} {A} hm_meas hm_bdd hm_supp hcont_q {f} hf ↦ ?_⟩
  let T : Fin M → (Fin d → ℤ) → ℂ := fun j n ↦
    ∑ S ∈ ps.P.powersetCard k, discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n
  let V : (Fin d → ℤ) → ℝ := fun n ↦ Real.sqrt (∑ j : Fin M, ‖T j n‖ ^ 2)
  have hV_nn : ∀ n, 0 ≤ V n := fun _ ↦ Real.sqrt_nonneg _
  have hbox_le : ∀ Fbox : Finset (Fin d → ℤ),
      (∑ n ∈ Fbox, (V n) ^ q) ^ (1 / q) ≤
        Ctot * (A : ℝ) * (∑ y ∈ hf.toFinset, ‖f y‖ ^ q) ^ (1 / q) := by
    intro Fbox
    let g : Fin M → (Fin d → ℤ) → ℂ := fun j n ↦
      if n ∈ Fbox ∧ V n ≠ 0 then (((V n) ^ (q - 2) : ℝ) : ℂ) * T j n else 0
    have hg_supp : ∀ j, Function.support (g j) ⊆ (Fbox : Set (Fin d → ℤ)) := fun j n hn ↦ by
      by_contra hnot
      have hnot' : n ∉ Fbox := hnot
      exact hn (by simp [g, hnot'])
    have hg_fin : ∀ j, (Function.support (g j)).Finite := fun j ↦
      Fbox.finite_toSet.subset (hg_supp j)
    let Lstar (n : Fin d → ℤ) : ℂ :=
      ∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
        discMult (multiFreqMult (blockFreqs d ps S) (fun ξ ↦ starRingEnd ℂ (m j ξ))) (g j) n
    have hduality : ((∑ n ∈ Fbox, (V n) ^ q : ℝ) : ℂ) =
        ∑ y ∈ hf.toFinset, f y * starRingEnd ℂ (Lstar y) := by
      have hlhs : ((∑ n ∈ Fbox, (V n) ^ q : ℝ) : ℂ) =
          ∑ n ∈ Fbox, ∑ j : Fin M, T j n * starRingEnd ℂ (g j n) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        by_cases hV0 : V n = 0
        · rw [hV0, Real.zero_rpow hq_pos.ne', Complex.ofReal_zero]
          symm; exact Finset.sum_eq_zero fun j _ ↦ by simp [g, hV0]
        · have hVpos : 0 < V n := lt_of_le_of_ne (hV_nn n) (Ne.symm hV0)
          have hterm : ∀ j : Fin M, T j n * starRingEnd ℂ (g j n) =
              (((V n) ^ (q - 2) : ℝ) : ℂ) * ((‖T j n‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
            have hg_val : g j n = (((V n) ^ (q - 2) : ℝ) : ℂ) * T j n := by
              dsimp only [g]; split_ifs with h
              · rfl
              · exact (h ⟨hn, hV0⟩).elim
            rw [hg_val, map_mul, Complex.conj_ofReal, ← Complex.normSq_eq_norm_sq,
              ← Complex.mul_conj]
            ring
          simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
          congr 1
          have hsq : ∑ j : Fin M, ‖T j n‖ ^ 2 = (V n) ^ 2 :=
            (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
          rw [hsq, ← Real.rpow_two, ← Real.rpow_add hVpos, sub_add_cancel]
      rw [hlhs]
      have hswap : ∑ n ∈ Fbox, ∑ j : Fin M, T j n * starRingEnd ℂ (g j n) =
          ∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M, ∑ n ∈ Fbox,
            discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n * starRingEnd ℂ (g j n) := by
        simp_rw [T, Finset.sum_mul]
        calc ∑ n ∈ Fbox, ∑ j : Fin M, ∑ S ∈ ps.P.powersetCard k,
                discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n * starRingEnd ℂ (g j n)
            = ∑ j : Fin M, ∑ n ∈ Fbox, ∑ S ∈ ps.P.powersetCard k,
                discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n * starRingEnd ℂ (g j n) :=
              Finset.sum_comm
          _ = ∑ j : Fin M, ∑ S ∈ ps.P.powersetCard k, ∑ n ∈ Fbox,
                discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n * starRingEnd ℂ (g j n) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      have hadj : ∀ S ∈ ps.P.powersetCard k, ∀ j : Fin M,
          ∑ n ∈ Fbox, discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n *
              starRingEnd ℂ (g j n) =
            ∑ y ∈ hf.toFinset, f y * starRingEnd ℂ (discMult (multiFreqMult (blockFreqs d ps S)
              (fun ξ ↦ starRingEnd ℂ (m j ξ))) (g j) y) := by
        intro S _ j
        obtain ⟨hmeas, Cμ, hCμ⟩ :=
          multiFreqMult_unitCube_props (blockFreqs d ps S) (hm_meas j) (hm_bdd j) (hm_supp j)
        have h1 := discMult_adjoint_finsetSum (le_max_right Cμ 0) hmeas
          (fun ξ hξ ↦ (hCμ ξ hξ).trans (le_max_left _ _))
          (fun y hy ↦ hf.mem_toFinset.mpr hy) (hg_supp j)
        have hconj_eq : (fun ξ ↦ starRingEnd ℂ (multiFreqMult (blockFreqs d ps S) (m j) ξ)) =
            multiFreqMult (blockFreqs d ps S) (fun ξ ↦ starRingEnd ℂ (m j ξ)) :=
          funext fun ξ ↦ conj_multiFreqMult _ _ ξ
        rwa [hconj_eq] at h1
      calc ∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M, ∑ n ∈ Fbox,
              discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n * starRingEnd ℂ (g j n)
          = ∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M, ∑ y ∈ hf.toFinset,
              f y * starRingEnd ℂ (discMult (multiFreqMult (blockFreqs d ps S)
                (fun ξ ↦ starRingEnd ℂ (m j ξ))) (g j) y) :=
            Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun j _ ↦ hadj S hS j
        _ = ∑ y ∈ hf.toFinset, ∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
              f y * starRingEnd ℂ (discMult (multiFreqMult (blockFreqs d ps S)
                (fun ξ ↦ starRingEnd ℂ (m j ξ))) (g j) y) := by
            simp_rw [Finset.sum_comm (s := Finset.univ) (t := hf.toFinset)]
            exact Finset.sum_comm
        _ = ∑ y ∈ hf.toFinset, f y * starRingEnd ℂ (Lstar y) :=
            Finset.sum_congr rfl fun y _ ↦ by
              dsimp only [Lstar]; rw [map_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun S _ ↦ by rw [map_sum, Finset.mul_sum]
    have hVsum_le : ∑ n ∈ Fbox, (V n) ^ q ≤
        (∑ y ∈ hf.toFinset, ‖f y‖ ^ q) ^ (1 / q) *
          (∑ y ∈ hf.toFinset, ‖Lstar y‖ ^ p) ^ (1 / p) := by
      have h1 : ∑ n ∈ Fbox, (V n) ^ q = ‖((∑ n ∈ Fbox, (V n) ^ q : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (hV_nn n) q)]
      rw [h1, hduality]
      calc ‖∑ y ∈ hf.toFinset, f y * starRingEnd ℂ (Lstar y)‖
          ≤ ∑ y ∈ hf.toFinset, ‖f y‖ * ‖Lstar y‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ by
              rw [norm_mul, Complex.norm_conj])
        _ ≤ (∑ y ∈ hf.toFinset, ‖f y‖ ^ q) ^ (1 / q) *
              (∑ y ∈ hf.toFinset, ‖Lstar y‖ ^ p) ^ (1 / p) := by
            simpa only [abs_norm] using
              Real.inner_le_Lp_mul_Lq hf.toFinset (fun y ↦ ‖f y‖) (fun y ↦ ‖Lstar y‖) hqp
    have hLstar_le : ∑ y ∈ hf.toFinset, ‖Lstar y‖ ^ p ≤
        (Cd : ℝ) * (A : ℝ) ^ (2 * r) * ∑ n ∈ Fbox, (V n) ^ q := by
      have hg_norm : ∑' n : Fin d → ℤ, (∑ j : Fin M, ‖g j n‖ ^ 2) ^ r = ∑ n ∈ Fbox, (V n) ^ q := by
        rw [tsum_eq_sum (s := Fbox) fun n hn ↦ by
          have h0 : ∀ j : Fin M, g j n = 0 := fun j ↦ by simp [g, hn]
          simp [h0, show r ≠ 0 by omega]]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        by_cases hV0 : V n = 0
        · rw [hV0, Real.zero_rpow hq_pos.ne']
          have h0 : ∀ j : Fin M, g j n = 0 := fun j ↦ by simp [g, hV0]
          simp [h0, show r ≠ 0 by omega]
        · have hVpos : 0 < V n := lt_of_le_of_ne (hV_nn n) (Ne.symm hV0)
          have hterm : ∀ j : Fin M, ‖g j n‖ ^ 2 = ((V n) ^ (q - 2)) ^ 2 * ‖T j n‖ ^ 2 := fun j ↦ by
            have hg_val : g j n = (((V n) ^ (q - 2) : ℝ) : ℂ) * T j n := by
              dsimp only [g]; split_ifs with h
              · rfl
              · exact (h ⟨hn, hV0⟩).elim
            rw [hg_val, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (hV_nn n) _), mul_pow]
          simp_rw [hterm, ← Finset.mul_sum]
          have hsq : ∑ j : Fin M, ‖T j n‖ ^ 2 = (V n) ^ 2 :=
            (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
          rw [hsq, ← Real.rpow_natCast ((V n) ^ (q - 2)) 2, ← Real.rpow_mul (hV_nn n),
            ← Real.rpow_natCast (V n) 2, ← Real.rpow_add hVpos,
            ← Real.rpow_natCast _ r, ← Real.rpow_mul (hV_nn n)]
          congr 1
          have h2r1_ne : (2 * (r : ℝ) - 1) ≠ 0 := by linarith
          dsimp only [q, p]; push_cast
          field_simp [h2r1_ne]; ring
      obtain ⟨hsumm_Lstar, htsum_Lstar⟩ :=
        hCd ps hR hB hR_mod hm_meas hm_bdd hm_supp hcont_q hg_fin
      have hcast_p : ∀ y : Fin d → ℤ, ‖Lstar y‖ ^ p = ‖Lstar y‖ ^ (2 * r) := fun y ↦ by
        have : p = ((2 * r : ℕ) : ℝ) := by dsimp only [p]; push_cast; ring
        rw [this, Real.rpow_natCast]
      simp_rw [hcast_p]
      calc ∑ y ∈ hf.toFinset, ‖Lstar y‖ ^ (2 * r)
          ≤ ∑' y : Fin d → ℤ, ‖Lstar y‖ ^ (2 * r) :=
            hsumm_Lstar.sum_le_tsum hf.toFinset fun _ _ ↦ pow_nonneg (norm_nonneg _) _
        _ ≤ (Cd : ℝ) * (A : ℝ) ^ (2 * r) * ∑' n : Fin d → ℤ, (∑ j : Fin M, ‖g j n‖ ^ 2) ^ r :=
            htsum_Lstar
        _ = (Cd : ℝ) * (A : ℝ) ^ (2 * r) * ∑ n ∈ Fbox, (V n) ^ q := by rw [hg_norm]
    set S_V : ℝ := ∑ n ∈ Fbox, (V n) ^ q
    have hSV_nn : 0 ≤ S_V := Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (hV_nn n) q
    by_cases hSV0 : S_V = 0
    · rw [hSV0, Real.zero_rpow (by positivity)]; positivity
    · have hSV_pos : 0 < S_V := lt_of_le_of_ne hSV_nn (Ne.symm hSV0)
      have hLstar_root : (∑ y ∈ hf.toFinset, ‖Lstar y‖ ^ p) ^ (1 / p) ≤
          Ctot * (A : ℝ) * S_V ^ (1 / p) := by
        calc (∑ y ∈ hf.toFinset, ‖Lstar y‖ ^ p) ^ (1 / p)
            ≤ ((Cd : ℝ) * (A : ℝ) ^ (2 * r) * S_V) ^ (1 / p) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                hLstar_le (by positivity)
          _ = Ctot * (A : ℝ) * S_V ^ (1 / p) := by
              rw [Real.mul_rpow (by positivity) hSV_nn,
                Real.mul_rpow (NNReal.coe_nonneg Cd) (pow_nonneg (NNReal.coe_nonneg A) _)]
              congr 1; congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg A)]
              have h1 : ((2 * r : ℕ) : ℝ) * (1 / p) = 1 := by
                dsimp only [p]; push_cast; field_simp [show (r : ℝ) ≠ 0 by positivity]
              rw [h1, Real.rpow_one]
      have hcomb : S_V ≤ (∑ y ∈ hf.toFinset, ‖f y‖ ^ q) ^ (1 / q) *
          (Ctot * (A : ℝ) * S_V ^ (1 / p)) :=
        hVsum_le.trans (mul_le_mul_of_nonneg_left hLstar_root
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _))
      have h1qp : 1 / q + 1 / p = 1 := by
        dsimp only [q]; field_simp [show p ≠ 0 by linarith, hp1_pos.ne']; ring
      have hsplit : S_V = S_V ^ (1 / q) * S_V ^ (1 / p) := by
        rw [← Real.rpow_add hSV_pos, h1qp, Real.rpow_one]
      have hdiv : S_V ^ (1 / q) * S_V ^ (1 / p) ≤
          (Ctot * (A : ℝ) * (∑ y ∈ hf.toFinset, ‖f y‖ ^ q) ^ (1 / q)) * S_V ^ (1 / p) := by
        rw [← hsplit]; linarith
      exact le_of_mul_le_mul_right hdiv (Real.rpow_pos_of_pos hSV_pos _)
  have hq0 : ENNReal.ofReal q ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hqt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_count_eq_tsum_rpow _ hq0 hqt, eLpNorm_count_eq_tsum_rpow _ hq0 hqt,
    ENNReal.toReal_ofReal hq_pos.le]
  have hf_sum : (∑' y : Fin d → ℤ, ‖f y‖ₑ ^ q) ^ (1 / q) =
      ENNReal.ofReal ((∑ y ∈ hf.toFinset, ‖f y‖ ^ q) ^ (1 / q)) := by
    rw [tsum_eq_sum (s := hf.toFinset) fun y hy ↦ by
      have h0 : f y = 0 := Function.notMem_support.mp fun h ↦ hy (hf.mem_toFinset.mpr h)
      rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]]
    rw [← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  rw [hf_sum, tsum_eq_iSup_sum]
  have hrhs_enn : ((⟨Ctot, Real.rpow_nonneg (NNReal.coe_nonneg Cd) _⟩ * A : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal ((∑ y ∈ hf.toFinset, ‖f y‖ ^ q) ^ (1 / q)) =
      ENNReal.ofReal (Ctot * (A : ℝ) * (∑ y ∈ hf.toFinset, ‖f y‖ ^ q) ^ (1 / q)) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    rfl
  rw [hrhs_enn]
  have hsup : (⨆ Fbox : Finset (Fin d → ℤ), ∑ n ∈ Fbox, ‖V n‖ₑ ^ q) ≤
      ENNReal.ofReal (Ctot * (A : ℝ) * (∑ y ∈ hf.toFinset, ‖f y‖ ^ q) ^ (1 / q)) ^ q := by
    refine iSup_le fun Fbox ↦ ?_
    have hF_eq : ∑ n ∈ Fbox, ‖V n‖ₑ ^ q = ENNReal.ofReal (∑ n ∈ Fbox, (V n) ^ q) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ Real.rpow_nonneg (hV_nn n) q]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (hV_nn n),
        ENNReal.ofReal_rpow_of_nonneg (hV_nn n) hq_pos.le]
    rw [hF_eq, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (hV_nn n) q) _)
      (hbox_le Fbox) hq_pos.le
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (hV_nn n) q),
      one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow
  calc (⨆ Fbox : Finset (Fin d → ℤ), ∑ n ∈ Fbox, ‖V n‖ₑ ^ q) ^ (1 / q)
      ≤ (ENNReal.ofReal (Ctot * (A : ℝ) * (∑ y ∈ hf.toFinset, ‖f y‖ ^ q) ^ (1 / q)) ^ q) ^
          (1 / q) := ENNReal.rpow_le_rpow hsup (by positivity)
    _ = ENNReal.ofReal (Ctot * (A : ℝ) * (∑ y ∈ hf.toFinset, ‖f y‖ ^ q) ^ (1 / q)) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

/-! ### 2. Finite-Support Marcinkiewicz Interpolation & General Layer Bounds (`1 < p < ∞`) -/

private lemma sqrt_sum_add_le {M : ℕ} (a b : Fin M → ℂ) :
    Real.sqrt (∑ j : Fin M, ‖a j + b j‖ ^ 2) ≤
      Real.sqrt (∑ j : Fin M, ‖a j‖ ^ 2) + Real.sqrt (∑ j : Fin M, ‖b j‖ ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : Fin M ↦ ‖a j‖)
    (fun j : Fin M ↦ ‖b j‖)
  calc ∑ j : Fin M, ‖a j + b j‖ ^ 2
      ≤ ∑ j : Fin M, (‖a j‖ + ‖b j‖) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ = ∑ j : Fin M, ‖a j‖ ^ 2 + 2 * ∑ j : Fin M, ‖a j‖ * ‖b j‖ + ∑ j : Fin M, ‖b j‖ ^ 2 := by
        have hexp : ∀ j : Fin M, (‖a j‖ + ‖b j‖) ^ 2 =
            ‖a j‖ ^ 2 + 2 * (‖a j‖ * ‖b j‖) + ‖b j‖ ^ 2 := fun _ ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ ∑ j : Fin M, ‖a j‖ ^ 2 +
          2 * (Real.sqrt (∑ j : Fin M, ‖a j‖ ^ 2) * Real.sqrt (∑ j : Fin M, ‖b j‖ ^ 2)) +
          ∑ j : Fin M, ‖b j‖ ^ 2 := by linarith
    _ = (Real.sqrt (∑ j : Fin M, ‖a j‖ ^ 2) + Real.sqrt (∑ j : Fin M, ‖b j‖ ^ 2)) ^ 2 := by
        have h1 := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg ‖a j‖)
        have h2 := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg ‖b j‖)
        nlinarith

private lemma continuous_contMult_iw {d : ℕ} {m : (Fin d → ℝ) → ℂ} {B : ℝ}
    (hm_meas : AEStronglyMeasurable m volume) (hm_bdd : ∀ ξ, ‖m ξ‖ ≤ B)
    {F : (Fin d → ℝ) → ℂ} (hF_hat_int : Integrable (contFourier F) volume) :
    Continuous (contMult m F) := by
  have hE1 : ∀ (x ξ : Fin d → ℝ),
      ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 :=
    fun x ξ ↦ by
      have hre : (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)).re = 0 := by
        have hsum : (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) = ((∑ i : Fin d, x i * ξ i : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hsum, show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin d, x i * ξ i : ℝ) : ℂ) =
          (((2 * Real.pi * ∑ i : Fin d, x i * ξ i : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint : Integrable (fun ξ : Fin d → ℝ ↦ m ξ * contFourier F ξ) volume :=
    (hF_hat_int.norm.const_mul (max B 0)).mono' (hm_meas.mul hF_hat_int.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hm_bdd ξ).trans (le_max_left B 0)) (norm_nonneg _))
  refine continuous_of_dominated (bound := fun ξ ↦ ‖m ξ * contFourier F ξ‖) ?_ ?_ hint.norm ?_
  · intro x
    have hEc : Continuous fun ξ : Fin d → ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by fun_prop
    exact hint.aestronglyMeasurable.mul hEc.aestronglyMeasurable
  · intro x; exact ae_of_all _ fun ξ ↦ by rw [norm_mul, hE1, mul_one]
  · exact ae_of_all _ fun ξ ↦ continuous_const.mul (by fun_prop)

private lemma discrete_marcinkiewicz_hilbert_le {d M : ℕ}
    {p₀ p p₁ : ℝ} (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁)
    {C₀ C₁ A : ℝ≥0}
    {T : ((Fin d → ℤ) → ℂ) → Fin M → (Fin d → ℤ) → ℂ}
    (hT_add : ∀ {g h : (Fin d → ℤ) → ℂ}, (Function.support g).Finite →
      (Function.support h).Finite → ∀ j n, T (g + h) j n = T g j n + T h j n)
    (hstrong₀ : ∀ {g : (Fin d → ℤ) → ℂ}, (Function.support g).Finite →
      eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖T g j n‖ ^ 2)) (ENNReal.ofReal p₀) Measure.count ≤
        ((C₀ * A : ℝ≥0) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p₀) Measure.count)
    (hstrong₁ : ∀ {g : (Fin d → ℤ) → ℂ}, (Function.support g).Finite →
      eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖T g j n‖ ^ 2)) (ENNReal.ofReal p₁) Measure.count ≤
        ((C₁ * A : ℝ≥0) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p₁) Measure.count)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite) :
    eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖T f j n‖ ^ 2)) (ENNReal.ofReal p) Measure.count ≤
      (((⟨(p / (p - p₀) * (2 : ℝ) ^ p₀ * (C₀ : ℝ) ^ p₀ +
          p / (p₁ - p) * (2 : ℝ) ^ p₁ * (C₁ : ℝ) ^ p₁) ^ (1 / p),
        Real.rpow_nonneg (by
          have : 0 < p := hp₀.trans hlt₀
          have : 0 < p - p₀ := sub_pos.mpr hlt₀
          have : 0 < p₁ - p := sub_pos.mpr hlt₁
          positivity) _⟩ * A : ℝ≥0) : ℝ≥0∞)) *
        eLpNorm f (ENNReal.ofReal p) Measure.count := by
  classical
  have hp_pos : 0 < p := hp₀.trans hlt₀
  have hp₁_pos : 0 < p₁ := hp_pos.trans hlt₁
  let F₀ : Finset (Fin d → ℤ) := hf.toFinset
  let ext₀ (g : F₀ → ℂ) (n : Fin d → ℤ) : ℂ := if h : n ∈ F₀ then g ⟨n, h⟩ else 0
  have hext_fin : ∀ g : F₀ → ℂ, (Function.support (ext₀ g)).Finite := fun g ↦
    F₀.finite_toSet.subset fun n hn ↦ by
      by_contra hnot
      have hnot' : n ∉ F₀ := hnot
      refine hn ?_
      dsimp only [ext₀]; split_ifs; rfl
  have hext_add : ∀ g h : F₀ → ℂ, ext₀ (g + h) = ext₀ g + ext₀ h := fun g h ↦ funext fun n ↦ by
    dsimp only [ext₀, Pi.add_apply]; split_ifs <;> simp
  have hext_eLp : ∀ (q : ℝ), 0 < q → ∀ (g : F₀ → ℂ),
      (∫⁻ x : F₀, ‖g x‖ₑ ^ q ∂Measure.count) =
        (eLpNorm (ext₀ g) (ENNReal.ofReal q) Measure.count) ^ q := by
    intro q hq g
    have hq0 : ENNReal.ofReal q ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    rw [eLpNorm_count_eq_tsum_rpow _ hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one, lintegral_count]
    rw [tsum_eq_sum (s := F₀) fun n hn ↦ by simp [ext₀, hn, ENNReal.zero_rpow_of_pos hq]]
    rw [tsum_fintype, ← Finset.sum_attach F₀]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [ext₀, x.2]
  by_cases hA0 : A = 0
  · subst hA0
    have h0 := hstrong₀ hf
    simp only [mul_zero, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at h0
    have hq0 : ENNReal.ofReal p₀ ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    rw [eLpNorm_count_eq_tsum_rpow _ hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp₀.le] at h0
    have hts0 : ∑' n : Fin d → ℤ, ‖Real.sqrt (∑ j : Fin M, ‖T f j n‖ ^ 2)‖ₑ ^ p₀ = 0 := by
      by_contra hne
      exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) (by positivity)).ne' h0
    have hall0 : ∀ n, Real.sqrt (∑ j : Fin M, ‖T f j n‖ ^ 2) = 0 := fun n ↦ by
      have hterm0 : ‖Real.sqrt (∑ j : Fin M, ‖T f j n‖ ^ 2)‖ₑ ^ p₀ = 0 :=
        (tsum_eq_zero_iff.mp hts0) n
      have hne0 : ‖Real.sqrt (∑ j : Fin M, ‖T f j n‖ ^ 2)‖ₑ = 0 := by
        by_contra hne
        exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) hp₀.le).ne' hterm0
      simpa using hne0
    have hp_ne : ENNReal.ofReal p ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    rw [eLpNorm_count_eq_tsum_rpow _ hp_ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
    simp only [hall0, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos, tsum_zero,
      ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / p)]
    exact zero_le
  · have hApos : (0 : ℝ) < (A : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hA0)
    let opS (g : F₀ → ℂ) (n : Fin d → ℤ) : ℝ≥0∞ :=
      ENNReal.ofReal ((A : ℝ)⁻¹ * Real.sqrt (∑ j : Fin M, ‖T (ext₀ g) j n‖ ^ 2))
    have hadd : ∀ (g h : F₀ → ℂ), AEMeasurable g Measure.count → AEMeasurable h Measure.count →
        opS (g + h) ≤ᵐ[Measure.count] opS g + opS h := fun g h _ _ ↦ ae_of_all _ fun n ↦ by
      dsimp only [opS, Pi.add_apply]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hext_add g h]
      simp_rw [hT_add (hext_fin g) (hext_fin h)]
      exact sqrt_sum_add_le (fun j ↦ T (ext₀ g) j n) (fun j ↦ T (ext₀ h) j n)
    have hweak_of_strong : ∀ (q : ℝ) (Cq : ℝ≥0), 0 < q →
        (∀ {g : (Fin d → ℤ) → ℂ}, (Function.support g).Finite →
          eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖T g j n‖ ^ 2))
            (ENNReal.ofReal q) Measure.count ≤
            ((Cq * A : ℝ≥0) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) Measure.count) →
        ∀ (g : F₀ → ℂ), AEMeasurable g Measure.count → ∀ r : ℝ≥0∞,
          r ^ q * Measure.count {y | r < opS g y} ≤
            ENNReal.ofReal ((Cq : ℝ) ^ q) * ∫⁻ x : F₀, ‖g x‖ₑ ^ q ∂Measure.count := by
      intro q Cq hq hst g _ r
      have hcheb : r ^ q * Measure.count {y | r < opS g y} ≤
          ∫⁻ y : Fin d → ℤ, opS g y ^ q ∂Measure.count := by
        calc r ^ q * Measure.count {y | r < opS g y}
            ≤ r ^ q * Measure.count {y | r ^ q ≤ opS g y ^ q} := by
              gcongr; exact fun hy ↦ ENNReal.rpow_le_rpow (le_of_lt hy) hq.le
          _ ≤ ∫⁻ y : Fin d → ℤ, opS g y ^ q ∂Measure.count :=
              mul_meas_ge_le_lintegral₀ (Measurable.of_discrete.aemeasurable) _
      refine hcheb.trans ?_
      have hq0 : ENNReal.ofReal q ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
      have hlhs_eq : (∫⁻ y : Fin d → ℤ, opS g y ^ q ∂Measure.count) =
          ENNReal.ofReal ((A : ℝ)⁻¹ ^ q) *
            (eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖T (ext₀ g) j n‖ ^ 2))
              (ENNReal.ofReal q) Measure.count) ^ q := by
        rw [eLpNorm_count_eq_tsum_rpow _ hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one, lintegral_count,
          ← ENNReal.tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        dsimp only [opS]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hq.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← ofReal_norm,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [hlhs_eq, hext_eLp q hq g]
      calc ENNReal.ofReal ((A : ℝ)⁻¹ ^ q) *
            (eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖T (ext₀ g) j n‖ ^ 2))
              (ENNReal.ofReal q) Measure.count) ^ q
          ≤ ENNReal.ofReal ((A : ℝ)⁻¹ ^ q) *
              (((Cq * A : ℝ≥0) : ℝ≥0∞) *
                eLpNorm (ext₀ g) (ENNReal.ofReal q) Measure.count) ^ q := by
            gcongr; exact hst (hext_fin g)
        _ = ENNReal.ofReal ((Cq : ℝ) ^ q) *
              (eLpNorm (ext₀ g) (ENNReal.ofReal q) Measure.count) ^ q := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
              ← ENNReal.ofReal_mul (by positivity),
              Real.mul_rpow (NNReal.coe_nonneg Cq) hApos.le,
              ← mul_assoc, mul_comm ((A : ℝ)⁻¹ ^ q), mul_assoc,
              ← Real.mul_rpow (by positivity) hApos.le, inv_mul_cancel₀ hApos.ne',
              Real.one_rpow, mul_one]
    let v : F₀ → ℂ := fun x ↦ f x.1
    have hv_ext : ext₀ v = f := funext fun n ↦ by
      dsimp only [ext₀, v]
      split_ifs with hn
      · rfl
      · exact (Function.notMem_support.mp fun h ↦ hn (hf.mem_toFinset.mpr h)).symm
    have hmarc := TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le
      (v := v) (T := opS) (μ := Measure.count) (ν := Measure.count)
      (p₀ := p₀) (p := p) (p₁ := p₁) (c := 1) (d := 1 / 2) (e := 1 / 2)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      hp₀ hlt₀ hlt₁ zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      hadd (hweak_of_strong p₀ C₀ hp₀ hstrong₀) (hweak_of_strong p₁ C₁ hp₁_pos hstrong₁)
    have hconst_eq :
        ENNReal.ofReal (p * (1 : ℝ) ^ (p₀ - p) / (p - p₀)) *
          (ENNReal.ofReal ((C₀ : ℝ) ^ p₀) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-p₀))) +
        ENNReal.ofReal (p * (1 : ℝ) ^ (p₁ - p) / (p₁ - p)) *
          (ENNReal.ofReal ((C₁ : ℝ) ^ p₁) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-p₁))) =
        ENNReal.ofReal (p / (p - p₀) * (2 : ℝ) ^ p₀ * (C₀ : ℝ) ^ p₀ +
          p / (p₁ - p) * (2 : ℝ) ^ p₁ * (C₁ : ℝ) ^ p₁) := by
      have h2p0 : (1 / 2 : ℝ) ^ (-p₀) = (2 : ℝ) ^ p₀ := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      have h2p1 : (1 / 2 : ℝ) ^ (-p₁) = (2 : ℝ) ^ p₁ := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      have hp0_sub : 0 < p - p₀ := sub_pos.mpr hlt₀
      have hp1_sub : 0 < p₁ - p := sub_pos.mpr hlt₁
      rw [Real.one_rpow, Real.one_rpow, mul_one, h2p0, h2p1,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [hconst_eq, hext_eLp p hp_pos v, hv_ext] at hmarc
    have hp_ne : ENNReal.ofReal p ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have hlhs_p : (∫⁻ y : Fin d → ℤ, opS v y ^ p ∂Measure.count) =
        ENNReal.ofReal ((A : ℝ)⁻¹ ^ p) *
          (eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖T f j n‖ ^ 2))
            (ENNReal.ofReal p) Measure.count) ^ p := by
      rw [eLpNorm_count_eq_tsum_rpow _ hp_ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, lintegral_count,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [opS]; rw [hv_ext, ENNReal.ofReal_mul (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le, ← ofReal_norm,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [hlhs_p] at hmarc
    have hmulA := mul_le_mul_right hmarc (ENNReal.ofReal ((A : ℝ) ^ p))
    have hAp_cancel : ENNReal.ofReal ((A : ℝ) ^ p) * ENNReal.ofReal ((A : ℝ)⁻¹ ^ p) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hApos.le (by positivity),
        mul_inv_cancel₀ hApos.ne', Real.one_rpow, ENNReal.ofReal_one]
    rw [← mul_assoc, hAp_cancel, one_mul, ← mul_assoc] at hmulA
    have hroot := ENNReal.rpow_le_rpow hmulA (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hroot
    refine hroot.trans (le_of_eq ?_)
    congr 1
    have hp0_sub : 0 < p - p₀ := sub_pos.mpr hlt₀
    have hp1_sub : 0 < p₁ - p := sub_pos.mpr hlt₁
    rw [← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (((A : ℝ) ^ p * (p / (p - p₀) * (2 : ℝ) ^ p₀ * (C₀ : ℝ) ^ p₀ +
        p / (p₁ - p) * (2 : ℝ) ^ p₁ * (C₁ : ℝ) ^ p₁)) ^ (1 / p)) =
      ENNReal.ofReal ((p / (p - p₀) * (2 : ℝ) ^ p₀ * (C₀ : ℝ) ^ p₀ +
        p / (p₁ - p) * (2 : ℝ) ^ p₁ * (C₁ : ℝ) ^ p₁) ^ (1 / p) * (A : ℝ))
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hApos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one, mul_comm]

/-- **General `PrimeGrid`-level layerwise Hilbert-valued Ionescu–Wainger multiplier bound**
for all `1 < p < ∞`. -/
public theorem exists_layer_multiFreqMult_hilbert_le (d k : ℕ) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpt : p ≠ ⊤) :
    ∃ (C : ℝ≥0) (c : ℝ) (K : ℕ) (q₀ q₁ : ℝ≥0∞),
      0 < c ∧ 1 < q₀ ∧ q₀ ≤ q₁ ∧ q₁ ≠ ⊤ ∧
      ∀ (ps : PrimeGrid) {R : ℝ}, 0 < R →
        (∀ U ⊆ ps.P, U.card ≤ K * k → c * R * (ps.blockMod U : ℝ) ≤ 1) →
        ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
          (∀ j, AEStronglyMeasurable (m j) volume) →
          (∀ j, ∃ B : ℝ, ∀ ξ, ‖m j ξ‖ ≤ B) →
          (∀ j ξ, ξ ∉ symmCube d R → m j ξ = 0) →
          (∀ q ∈ ({q₀, q₁} : Finset ℝ≥0∞),
            ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
              Integrable (contFourier F) volume →
              eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ j : Fin M, ‖contMult (m j) F x‖ ^ 2))
                q volume ≤ (A : ℝ≥0∞) * eLpNorm F q volume) →
        ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
          eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
              ‖discMult (multiFreqMult ((ps.P.powersetCard k).biUnion (blockFreqs d ps)) (m j))
                f n‖ ^ 2)) p Measure.count ≤
            ((C * A : ℝ≥0) : ℝ≥0∞) * eLpNorm f p Measure.count := by
  classical
  have hpr1 : (1 : ℝ) < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp1
  have hp_eq_ofReal : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hpt).symm
  have hsupp_2R : ∀ {M : ℕ} {R : ℝ} (hR : 0 < R) {m : Fin M → (Fin d → ℝ) → ℂ},
      (∀ j ξ, ξ ∉ symmCube d R → m j ξ = 0) →
      ∀ j ξ, (∃ i : Fin d, 2 * R ≤ |ξ i|) → m j ξ = 0 := by
    intro M R hR m hs j ξ ⟨i, hi⟩
    refine hs j ξ fun hmem ↦ ?_
    have hle : |ξ i| ≤ R := abs_le.mpr (hmem i (Set.mem_univ i))
    linarith
  have hB_unif : ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ},
      (∀ j, ∃ B : ℝ, ∀ ξ, ‖m j ξ‖ ≤ B) → ∃ B : ℝ, 0 ≤ B ∧ ∀ j ξ, ‖m j ξ‖ ≤ B := by
    intro M m hb
    choose B hB using hb
    refine ⟨∑ j : Fin M, max (B j) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _, fun j ξ ↦
      ((hB j ξ).trans (le_max_left _ _)).trans
        (Finset.single_le_sum (f := fun j' ↦ max (B j') 0)
          (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j))⟩
  have hbiU_eq : ∀ (ps : PrimeGrid) {R B : ℝ} (hB : 0 ≤ B)
      {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ},
      (∀ j, AEStronglyMeasurable (m j) volume) →
      (∀ j ξ, ‖m j ξ‖ ≤ B) →
      (∀ j ξ, (∃ i : Fin d, 2 * R ≤ |ξ i|) → m j ξ = 0) →
      ∀ {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite) (j : Fin M) (n : Fin d → ℤ),
        discMult (multiFreqMult ((ps.P.powersetCard k).biUnion (blockFreqs d ps)) (m j)) f n =
          ∑ S ∈ ps.P.powersetCard k,
            discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n := by
    intro ps R B hB M m hm_meas hm_bdd hm_supp f hf j n
    refine discMult_multiFreqMult_biUnion (ps.P.powersetCard k) (blockFreqs d ps) ?_
      (hm_meas j) (hm_bdd j) (hm_supp j) hf n
    intro S₁ hS₁ S₂ hS₂ hne
    exact disjoint_blockFreqs (Finset.mem_powersetCard.mp hS₁).1
      (Finset.mem_powersetCard.mp hS₂).1 hne
  rcases lt_trichotomy p.toReal 2 with hlt2 | heq2 | hgt2
  · let pDual : ℝ := p.toReal / (p.toReal - 1)
    let r : ℕ := Nat.floor (pDual / 2) + 1
    have hpDual_gt2 : (2 : ℝ) < pDual := by
      dsimp only [pDual]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hr2 : 2 ≤ r := by
      have h2 : 1 ≤ Nat.floor (pDual / 2) := Nat.le_floor (by linarith)
      dsimp only [r]; omega
    have h2r_gt_pDual : pDual < 2 * (r : ℝ) := by
      have hfl := Nat.lt_floor_add_one (pDual / 2)
      dsimp only [r]; push_cast; linarith
    let q : ℝ := (2 * (r : ℝ)) / (2 * (r : ℝ) - 1)
    have h2r1_pos : (0 : ℝ) < 2 * (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    have hq_gt1 : 1 < q := by dsimp only [q]; rw [one_lt_div h2r1_pos]; linarith
    have hq_lt_p : q < p.toReal := by
      dsimp only [q, pDual] at h2r_gt_pDual ⊢
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < p.toReal - 1)] at h2r_gt_pDual
      rw [div_lt_iff₀ h2r1_pos]; nlinarith
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
    obtain ⟨C₀, hC₀⟩ := exists_layer_multiFreqMult_hilbert_dual_le d r k hr2
    obtain ⟨C₁, hC₁⟩ := exists_layer_multiFreqMult_hilbert_even_le d 1 k le_rfl
    let Cinterp : ℝ≥0 := ⟨(p.toReal / (p.toReal - q) * (2 : ℝ) ^ q * (C₀ : ℝ) ^ q +
        p.toReal / (2 - p.toReal) * (2 : ℝ) ^ (2 : ℝ) * (C₁ : ℝ) ^ (2 : ℝ)) ^ (1 / p.toReal),
      Real.rpow_nonneg (by positivity) _⟩
    let c₀ : ℝ := 2 * ((max 16 (4 * r) : ℕ) : ℝ)
    refine ⟨Cinterp, c₀, 2 * r, ENNReal.ofReal q, 2, by positivity,
      by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq_gt1,
      by rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (hq_lt_p.trans hlt2).le,
      by norm_num, fun ps {R} hR hR_mod {M} {m} {A} hm_meas hm_bdd_ex hm_supp hcont {f} hf ↦ ?_⟩
    obtain ⟨B, hB0, hm_bdd⟩ := hB_unif hm_bdd_ex
    have hm_supp2 := hsupp_2R hR hm_supp
    have hR2_r : ∀ U ⊆ ps.P, U.card ≤ 2 * r * k →
        ((max 16 (4 * r) : ℕ) : ℝ) * (2 * R) * (ps.blockMod U : ℝ) ≤ 1 := fun U hUP hUc ↦ by
      have h := hR_mod U hUP hUc
      dsimp only [c₀] at h; linarith
    have hR2_1 : ∀ U ⊆ ps.P, U.card ≤ 2 * 1 * k →
        ((max 16 (4 * 1) : ℕ) : ℝ) * (2 * R) * (ps.blockMod U : ℝ) ≤ 1 := fun U hUP hUc ↦ by
      have h := hR2_r U hUP (hUc.trans (by nlinarith))
      have hle : ((max 16 (4 * 1) : ℕ) : ℝ) ≤ ((max 16 (4 * r) : ℕ) : ℝ) := by
        exact_mod_cast max_le_max_left 16 (by omega : 4 * 1 ≤ 4 * r)
      have hQpos : (0 : ℝ) < (ps.blockMod U : ℝ) := Nat.cast_pos.mpr (ps.blockMod_pos hUP)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (by positivity)) hQpos.le).trans h
    have hcont_q0 := hcont (ENNReal.ofReal q) (Finset.mem_insert_self _ _)
    have hcont_2 := hcont 2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let T (g : (Fin d → ℤ) → ℂ) (j : Fin M) (n : Fin d → ℤ) : ℂ :=
      ∑ S ∈ ps.P.powersetCard k, discMult (multiFreqMult (blockFreqs d ps S) (m j)) g n
    have hT_add : ∀ {g h : (Fin d → ℤ) → ℂ}, (Function.support g).Finite →
        (Function.support h).Finite → ∀ j n, T (g + h) j n = T g j n + T h j n := by
      intro g h hg hh j n
      dsimp only [T]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      obtain ⟨hmeas, Cμ, hCμ⟩ :=
        multiFreqMult_unitCube_props (blockFreqs d ps S) (hm_meas j) (hm_bdd j) (hm_supp2 j)
      exact discMult_add hmeas ⟨Cμ, (ae_restrict_iff' (measurableSet_unitCube d)).mpr
        (ae_of_all _ hCμ)⟩ hg hh n
    have hst0 : ∀ {g : (Fin d → ℤ) → ℂ}, (Function.support g).Finite →
        eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖T g j n‖ ^ 2)) (ENNReal.ofReal q) Measure.count ≤
          ((C₀ * A : ℝ≥0) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) Measure.count := fun hg ↦
      hC₀ ps (by positivity) hB0 hR2_r hm_meas hm_bdd hm_supp2 hcont_q0 hg
    have hst1 : ∀ {g : (Fin d → ℤ) → ℂ}, (Function.support g).Finite →
        eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖T g j n‖ ^ 2)) (ENNReal.ofReal 2) Measure.count ≤
          ((C₁ * A : ℝ≥0) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal 2) Measure.count := fun hg ↦ by
      have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
      rw [h2eq]
      exact hC₁ ps (by positivity) hB0 hR2_1 hm_meas hm_bdd hm_supp2
        (by simpa only [Nat.mul_one, Nat.cast_ofNat] using hcont_2) hg
    have hbi_f : (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
        ‖discMult (multiFreqMult ((ps.P.powersetCard k).biUnion (blockFreqs d ps)) (m j))
          f n‖ ^ 2)) =
        fun n ↦ Real.sqrt (∑ j : Fin M, ‖T f j n‖ ^ 2) :=
      funext fun n ↦ congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by
        rw [hbiU_eq ps hB0 hm_meas hm_bdd hm_supp2 hf j n])
    rw [hbi_f, hp_eq_ofReal]
    exact discrete_marcinkiewicz_hilbert_le hq_pos hq_lt_p hlt2 hT_add hst0 hst1 hf
  · obtain ⟨C₁, hC₁⟩ := exists_layer_multiFreqMult_hilbert_even_le d 1 k le_rfl
    let c₀ : ℝ := 2 * ((max 16 (4 * 1) : ℕ) : ℝ)
    refine ⟨C₁, c₀, 2 * 1, 2, 2, by positivity, by norm_num, le_rfl, by norm_num,
      fun ps {R} hR hR_mod {M} {m} {A} hm_meas hm_bdd_ex hm_supp hcont {f} hf ↦ ?_⟩
    obtain ⟨B, hB0, hm_bdd⟩ := hB_unif hm_bdd_ex
    have hm_supp2 := hsupp_2R hR hm_supp
    have hR2_1 : ∀ U ⊆ ps.P, U.card ≤ 2 * 1 * k →
        ((max 16 (4 * 1) : ℕ) : ℝ) * (2 * R) * (ps.blockMod U : ℝ) ≤ 1 := fun U hUP hUc ↦ by
      have h := hR_mod U hUP hUc
      dsimp only [c₀] at h; linarith
    have hp2 : p = ((2 * 1 : ℕ) : ℝ≥0∞) := by rw [hp_eq_ofReal, heq2]; norm_num
    have hcont_2 := hcont 2 (Finset.mem_insert_self _ _)
    have hbi_f : (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
        ‖discMult (multiFreqMult ((ps.P.powersetCard k).biUnion (blockFreqs d ps)) (m j))
          f n‖ ^ 2)) =
        fun n ↦ Real.sqrt (∑ j : Fin M,
          ‖∑ S ∈ ps.P.powersetCard k,
            discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2) :=
      funext fun n ↦ congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by
        rw [hbiU_eq ps hB0 hm_meas hm_bdd hm_supp2 hf j n])
    rw [hbi_f, hp2]
    exact hC₁ ps (by positivity) hB0 hR2_1 hm_meas hm_bdd hm_supp2
      (by simpa only [Nat.mul_one, Nat.cast_ofNat] using hcont_2) hf
  · let r : ℕ := Nat.floor (p.toReal / 2) + 1
    have hr2 : 2 ≤ r := by
      have h2 : 1 ≤ Nat.floor (p.toReal / 2) := Nat.le_floor (by linarith)
      dsimp only [r]; omega
    have hp_lt_2r : p.toReal < 2 * (r : ℝ) := by
      have hfl := Nat.lt_floor_add_one (p.toReal / 2)
      dsimp only [r]; push_cast; linarith
    obtain ⟨C₀, hC₀⟩ := exists_layer_multiFreqMult_hilbert_even_le d 1 k le_rfl
    obtain ⟨C₁, hC₁⟩ := exists_layer_multiFreqMult_hilbert_even_le d r k (by omega)
    let Cinterp : ℝ≥0 := ⟨(p.toReal / (p.toReal - 2) * (2 : ℝ) ^ (2 : ℝ) * (C₀ : ℝ) ^ (2 : ℝ) +
        p.toReal / (2 * (r : ℝ) - p.toReal) * (2 : ℝ) ^ (2 * (r : ℝ)) *
          (C₁ : ℝ) ^ (2 * (r : ℝ))) ^ (1 / p.toReal),
      Real.rpow_nonneg (by positivity) _⟩
    let c₀ : ℝ := 2 * ((max 16 (4 * r) : ℕ) : ℝ)
    refine ⟨Cinterp, c₀, 2 * r, 2, ((2 * r : ℕ) : ℝ≥0∞), by positivity, by norm_num,
      by exact_mod_cast (show 2 ≤ 2 * r by omega), ENNReal.natCast_ne_top _,
      fun ps {R} hR hR_mod {M} {m} {A} hm_meas hm_bdd_ex hm_supp hcont {f} hf ↦ ?_⟩
    obtain ⟨B, hB0, hm_bdd⟩ := hB_unif hm_bdd_ex
    have hm_supp2 := hsupp_2R hR hm_supp
    have hR2_r : ∀ U ⊆ ps.P, U.card ≤ 2 * r * k →
        ((max 16 (4 * r) : ℕ) : ℝ) * (2 * R) * (ps.blockMod U : ℝ) ≤ 1 := fun U hUP hUc ↦ by
      have h := hR_mod U hUP hUc
      dsimp only [c₀] at h; linarith
    have hR2_1 : ∀ U ⊆ ps.P, U.card ≤ 2 * 1 * k →
        ((max 16 (4 * 1) : ℕ) : ℝ) * (2 * R) * (ps.blockMod U : ℝ) ≤ 1 := fun U hUP hUc ↦ by
      have h := hR2_r U hUP (hUc.trans (by nlinarith))
      have hle : ((max 16 (4 * 1) : ℕ) : ℝ) ≤ ((max 16 (4 * r) : ℕ) : ℝ) := by
        exact_mod_cast max_le_max_left 16 (by omega : 4 * 1 ≤ 4 * r)
      have hQpos : (0 : ℝ) < (ps.blockMod U : ℝ) := Nat.cast_pos.mpr (ps.blockMod_pos hUP)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (by positivity)) hQpos.le).trans h
    have hcont_2 := hcont 2 (Finset.mem_insert_self _ _)
    have hcont_2r := hcont ((2 * r : ℕ) : ℝ≥0∞)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let T (g : (Fin d → ℤ) → ℂ) (j : Fin M) (n : Fin d → ℤ) : ℂ :=
      ∑ S ∈ ps.P.powersetCard k, discMult (multiFreqMult (blockFreqs d ps S) (m j)) g n
    have hT_add : ∀ {g h : (Fin d → ℤ) → ℂ}, (Function.support g).Finite →
        (Function.support h).Finite → ∀ j n, T (g + h) j n = T g j n + T h j n := by
      intro g h hg hh j n
      dsimp only [T]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      obtain ⟨hmeas, Cμ, hCμ⟩ :=
        multiFreqMult_unitCube_props (blockFreqs d ps S) (hm_meas j) (hm_bdd j) (hm_supp2 j)
      exact discMult_add hmeas ⟨Cμ, (ae_restrict_iff' (measurableSet_unitCube d)).mpr
        (ae_of_all _ hCμ)⟩ hg hh n
    have hst0 : ∀ {g : (Fin d → ℤ) → ℂ}, (Function.support g).Finite →
        eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖T g j n‖ ^ 2)) (ENNReal.ofReal 2) Measure.count ≤
          ((C₀ * A : ℝ≥0) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal 2) Measure.count := fun hg ↦ by
      have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
      rw [h2eq]
      exact hC₀ ps (by positivity) hB0 hR2_1 hm_meas hm_bdd hm_supp2
        (by simpa only [Nat.mul_one, Nat.cast_ofNat] using hcont_2) hg
    have hst1 : ∀ {g : (Fin d → ℤ) → ℂ}, (Function.support g).Finite →
        eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖T g j n‖ ^ 2))
            (ENNReal.ofReal (2 * (r : ℝ))) Measure.count ≤
          ((C₁ * A : ℝ≥0) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal (2 * (r : ℝ))) Measure.count :=
      fun hg ↦ by
        have h2req : ENNReal.ofReal (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ≥0∞) := by
          rw [← Nat.cast_ofNat, ← Nat.cast_mul, ENNReal.ofReal_natCast]
        rw [h2req]
        exact hC₁ ps (by positivity) hB0 hR2_r hm_meas hm_bdd hm_supp2 hcont_2r hg
    have hbi_f : (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
        ‖discMult (multiFreqMult ((ps.P.powersetCard k).biUnion (blockFreqs d ps)) (m j))
          f n‖ ^ 2)) =
        fun n ↦ Real.sqrt (∑ j : Fin M, ‖T f j n‖ ^ 2) :=
      funext fun n ↦ congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by
        rw [hbiU_eq ps hB0 hm_meas hm_bdd hm_supp2 hf j n])
    rw [hbi_f, hp_eq_ofReal]
    exact discrete_marcinkiewicz_hilbert_le (by norm_num) hgt2 hp_lt_2r hT_add hst0 hst1 hf

/-- **General `PrimeGrid`-level layerwise scalar Ionescu–Wainger multiplier bound**
for all `1 < p < ∞`. -/
public theorem exists_layer_multiFreqMult_scalar_le (d k : ℕ) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpt : p ≠ ⊤) :
    ∃ (C : ℝ≥0) (c : ℝ) (K : ℕ) (q₀ q₁ : ℝ≥0∞),
      0 < c ∧ 1 < q₀ ∧ q₀ ≤ q₁ ∧ q₁ ≠ ⊤ ∧
      ∀ (ps : PrimeGrid) {R : ℝ}, 0 < R →
        (∀ U ⊆ ps.P, U.card ≤ K * k → c * R * (ps.blockMod U : ℝ) ≤ 1) →
        ∀ {m : (Fin d → ℝ) → ℂ} {A : ℝ≥0},
          AEStronglyMeasurable m volume →
          (∃ B : ℝ, ∀ ξ, ‖m ξ‖ ≤ B) →
          (∀ ξ, ξ ∉ symmCube d R → m ξ = 0) →
          (∀ q ∈ ({q₀, q₁} : Finset ℝ≥0∞),
            ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
              Integrable (contFourier F) volume →
              eLpNorm (contMult m F) q volume ≤ (A : ℝ≥0∞) * eLpNorm F q volume) →
        ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
          eLpNorm (discMult (multiFreqMult ((ps.P.powersetCard k).biUnion (blockFreqs d ps)) m) f)
            p Measure.count ≤
            ((C * A : ℝ≥0) : ℝ≥0∞) * eLpNorm f p Measure.count := by
  obtain ⟨C, c, K, q₀, q₁, hc, hq₀, hq₀₁, hq₁, hbound⟩ :=
    exists_layer_multiFreqMult_hilbert_le d k hp1 hpt
  refine ⟨C, c, K, q₀, q₁, hc, hq₀, hq₀₁, hq₁,
    fun ps {R} hR hR_mod {m} {A} hm_meas hm_bdd hm_supp hcont {f} hf ↦ ?_⟩
  have hcont1 : ∀ q ∈ ({q₀, q₁} : Finset ℝ≥0∞),
      ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
        Integrable (contFourier F) volume →
        eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ _ : Fin 1, ‖contMult m F x‖ ^ 2)) q volume ≤
          (A : ℝ≥0∞) * eLpNorm F q volume := fun q hq F hFc hFi hFh ↦ by
    have hnorm : eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ _ : Fin 1, ‖contMult m F x‖ ^ 2))
        q volume = eLpNorm (contMult m F) q volume := by
      obtain ⟨B, hB⟩ := hm_bdd
      simp_rw [Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
      exact eLpNorm_norm (contMult m F) (continuous_contMult_iw hm_meas hB hFh).aestronglyMeasurable
    rw [hnorm]; exact hcont q hq F hFc hFi hFh
  have h1 := hbound (M := 1) ps hR hR_mod (m := fun _ ↦ m) (fun _ ↦ hm_meas) (fun _ ↦ hm_bdd)
    (fun _ ↦ hm_supp) hcont1 hf
  have hnorm_lhs : eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ _ : Fin 1,
      ‖discMult (multiFreqMult ((ps.P.powersetCard k).biUnion (blockFreqs d ps)) m) f n‖ ^ 2))
      p Measure.count =
      eLpNorm (discMult (multiFreqMult ((ps.P.powersetCard k).biUnion (blockFreqs d ps)) m) f)
        p Measure.count := by
    simp_rw [Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    exact eLpNorm_norm _ StronglyMeasurable.of_discrete.aestronglyMeasurable
  rwa [hnorm_lhs] at h1

/-! ### 2. Full `iwSet d N ρ` Multi-Frequency Ionescu–Wainger Theorems -/

private lemma iwPrimeSystem_blockMod_mult_le {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C_exp : ℝ≥0, 0 < C_exp ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (R : ℝ), 0 < R →
        R ≤ Real.exp (-(C_exp : ℝ) * (N : ℝ) ^ ρ) →
        ∀ U ⊆ (iwPrimeSystem N ρ).P, U.card ≤ K * iwMaxLayer ρ →
          c * R * ((iwPrimeSystem N ρ).blockMod U : ℝ) ≤ 1 := by
  classical
  obtain ⟨C₀, hC₀, hdenom⟩ := exists_iwSet_denom_bound hρ
  let D : ℕ := iwMaxLayer ρ
  let K' : ℕ := max K 1
  have hK'1 : 1 ≤ K' := le_max_right K 1
  have hKK' : K ≤ K' := le_max_left K 1
  let extra : ℝ := Real.log (max c 1) + 1
  have hextra_pos : 0 < extra := by
    have h0 : 0 ≤ Real.log (max c 1) := Real.log_nonneg (le_max_right c 1)
    dsimp only [extra]; linarith
  let Cval : ℝ := (K' : ℝ) * (C₀ : ℝ) + extra
  have hCval_pos : 0 < Cval := by positivity
  refine ⟨⟨Cval, hCval_pos.le⟩, hCval_pos, fun N hN R hR hR_le U hUP hUcard ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNρ : (1 : ℝ) ≤ (N : ℝ) ^ ρ := Real.one_le_rpow hN1 hρ.le
  have hmul_le : ∀ (m : ℕ) (S : Finset ℕ), S ⊆ (iwPrimeSystem N ρ).P → S.card ≤ (m + 1) * D →
      ((iwPrimeSystem N ρ).blockMod S : ℝ) ≤
        Real.exp (((m + 1 : ℕ) : ℝ) * (C₀ : ℝ) * (N : ℝ) ^ ρ) := by
    intro m
    induction m with
    | zero =>
      intro S hSP hSc
      have hSc' : S.card ≤ D := by simpa using hSc
      simpa using hdenom N hN S hSP hSc'
    | succ m ih =>
      intro S hSP hSc
      by_cases hle : S.card ≤ (m + 1) * D
      · refine (ih S hSP hle).trans (Real.exp_le_exp.mpr ?_)
        have hstep : (((m + 1 : ℕ) : ℝ)) ≤ (((m + 2 : ℕ) : ℝ)) := by exact_mod_cast Nat.le_succ _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hstep (NNReal.coe_nonneg C₀)) (by positivity)
      · push Not at hle
        have hDle : D ≤ S.card := by nlinarith
        obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq hDle
        let S₂ : Finset ℕ := S \ S₁
        have hS₁P : S₁ ⊆ (iwPrimeSystem N ρ).P := hS₁sub.trans hSP
        have hS₂P : S₂ ⊆ (iwPrimeSystem N ρ).P := Finset.sdiff_subset.trans hSP
        have hS₂card : S₂.card ≤ (m + 1) * D := by
          have hmul : (m + 1 + 1) * D = (m + 1) * D + D := by ring
          rw [Finset.card_sdiff_of_subset hS₁sub, hS₁card]; omega
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
        have hunion : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS₁sub
        have hbm_le : (iwPrimeSystem N ρ).blockMod S ≤
            (iwPrimeSystem N ρ).blockMod S₁ * (iwPrimeSystem N ρ).blockMod S₂ := by
          change (iwPrimeSystem N ρ).Q₀ * S.prod (iwPrimeSystem N ρ).q ≤
            ((iwPrimeSystem N ρ).Q₀ * S₁.prod (iwPrimeSystem N ρ).q) *
              ((iwPrimeSystem N ρ).Q₀ * S₂.prod (iwPrimeSystem N ρ).q)
          rw [← hunion, Finset.prod_union hdisj]
          have hQ1 : 1 ≤ (iwPrimeSystem N ρ).Q₀ := (iwPrimeSystem N ρ).hQ₀
          calc (iwPrimeSystem N ρ).Q₀ * (S₁.prod (iwPrimeSystem N ρ).q *
                  S₂.prod (iwPrimeSystem N ρ).q)
              = 1 * ((iwPrimeSystem N ρ).Q₀ * (S₁.prod (iwPrimeSystem N ρ).q *
                  S₂.prod (iwPrimeSystem N ρ).q)) := (one_mul _).symm
            _ ≤ (iwPrimeSystem N ρ).Q₀ * ((iwPrimeSystem N ρ).Q₀ *
                  (S₁.prod (iwPrimeSystem N ρ).q * S₂.prod (iwPrimeSystem N ρ).q)) :=
                Nat.mul_le_mul_right _ hQ1
            _ = _ := by ring
        have h1 := hdenom N hN S₁ hS₁P (le_of_eq hS₁card)
        have h2 := ih S₂ hS₂P hS₂card
        calc ((iwPrimeSystem N ρ).blockMod S : ℝ)
            ≤ ((iwPrimeSystem N ρ).blockMod S₁ : ℝ) * ((iwPrimeSystem N ρ).blockMod S₂ : ℝ) := by
              exact_mod_cast hbm_le
          _ ≤ Real.exp ((C₀ : ℝ) * (N : ℝ) ^ ρ) *
                Real.exp (((m + 1 : ℕ) : ℝ) * (C₀ : ℝ) * (N : ℝ) ^ ρ) :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (((m + 2 : ℕ) : ℝ) * (C₀ : ℝ) * (N : ℝ) ^ ρ) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
  have hbmU : ((iwPrimeSystem N ρ).blockMod U : ℝ) ≤
      Real.exp ((K' : ℝ) * (C₀ : ℝ) * (N : ℝ) ^ ρ) := by
    have hK'eq : K' = (K' - 1) + 1 := (Nat.sub_add_cancel hK'1).symm
    have hUc' : U.card ≤ ((K' - 1) + 1) * D := by
      rw [← hK'eq]; exact hUcard.trans (Nat.mul_le_mul_right D hKK')
    simpa only [← hK'eq] using hmul_le (K' - 1) U hUP hUc'
  have hRbm : R * ((iwPrimeSystem N ρ).blockMod U : ℝ) ≤ Real.exp (-extra * (N : ℝ) ^ ρ) := by
    calc R * ((iwPrimeSystem N ρ).blockMod U : ℝ)
        ≤ Real.exp (-(Cval : ℝ) * (N : ℝ) ^ ρ) * Real.exp ((K' : ℝ) * (C₀ : ℝ) * (N : ℝ) ^ ρ) :=
          mul_le_mul hR_le hbmU (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-extra * (N : ℝ) ^ ρ) := by
          rw [← Real.exp_add]; congr 1; dsimp only [Cval]; ring
  have hexp_le : Real.exp (-extra * (N : ℝ) ^ ρ) ≤ (max c 1)⁻¹ := by
    have hle : -extra * (N : ℝ) ^ ρ ≤ -Real.log (max c 1) := by
      dsimp only [extra]; nlinarith [Real.log_nonneg (le_max_right c 1)]
    calc Real.exp (-extra * (N : ℝ) ^ ρ)
        ≤ Real.exp (-Real.log (max c 1)) := Real.exp_le_exp.mpr hle
      _ = (max c 1)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right c 1))]
  calc c * R * ((iwPrimeSystem N ρ).blockMod U : ℝ)
      = c * (R * ((iwPrimeSystem N ρ).blockMod U : ℝ)) := by ring
    _ ≤ c * (max c 1)⁻¹ := mul_le_mul_of_nonneg_left (hRbm.trans hexp_le) hc.le
    _ ≤ max c 1 * (max c 1)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left c 1) (by positivity)
    _ = 1 := mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (le_max_right c 1)).ne'

private lemma discMult_multiFreqMult_iwSet_eq_sum {d N : ℕ} {ρ R B : ℝ}
    {m : (Fin d → ℝ) → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_bdd : ∀ ξ, ‖m ξ‖ ≤ B) (hm_supp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → m ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite) (n : Fin d → ℤ) :
    discMult (multiFreqMult (iwSet d N ρ) m) f n =
      ∑ k ∈ Finset.range (iwMaxLayer ρ + 1),
        ∑ S ∈ (iwPrimeSystem N ρ).P.powersetCard k,
          discMult (multiFreqMult (blockFreqs d (iwPrimeSystem N ρ) S) m) f n := by
  have hdisj_layers :
      ((Finset.range (iwMaxLayer ρ + 1) : Set ℕ)).PairwiseDisjoint (iwLayer d N ρ) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (iwLayer d N ρ k₁) (iwLayer d N ρ k₂)
    rw [Finset.disjoint_left]
    intro θ hθ₁ hθ₂
    obtain ⟨S₁, hS₁, hmem₁⟩ := Finset.mem_biUnion.mp hθ₁
    obtain ⟨S₂, hS₂, hmem₂⟩ := Finset.mem_biUnion.mp hθ₂
    have heq₁ := ((mem_blockFreqs (Finset.mem_powersetCard.mp hS₁).1).mp hmem₁).2
    have heq₂ := ((mem_blockFreqs (Finset.mem_powersetCard.mp hS₂).1).mp hmem₂).2
    have hS : S₁ = S₂ := heq₁.symm.trans heq₂
    have hk₁ := (Finset.mem_powersetCard.mp hS₁).2
    have hk₂ := (Finset.mem_powersetCard.mp hS₂).2
    exact hne (hk₁.symm.trans (hS ▸ hk₂))
  have h1 : discMult (multiFreqMult (iwSet d N ρ) m) f n =
      ∑ k ∈ Finset.range (iwMaxLayer ρ + 1), discMult (multiFreqMult (iwLayer d N ρ k) m) f n :=
    discMult_multiFreqMult_biUnion (Finset.range (iwMaxLayer ρ + 1)) (iwLayer d N ρ)
      hdisj_layers hm_meas hm_bdd hm_supp hf n
  rw [h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine discMult_multiFreqMult_biUnion ((iwPrimeSystem N ρ).P.powersetCard k)
    (blockFreqs d (iwPrimeSystem N ρ)) ?_ hm_meas hm_bdd hm_supp hf n
  intro S₁ hS₁ S₂ hS₂ hne
  exact disjoint_blockFreqs (Finset.mem_powersetCard.mp hS₁).1
    (Finset.mem_powersetCard.mp hS₂).1 hne

private lemma eLpNorm_sqrt_sum_le {d M : ℕ} {ι : Type*} (I : Finset ι) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (u : ι → Fin M → (Fin d → ℤ) → ℂ) :
    eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M, ‖∑ a ∈ I, u a j n‖ ^ 2)) p Measure.count ≤
      ∑ a ∈ I, eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M, ‖u a j n‖ ^ 2))
        p Measure.count := by
  classical
  have hpt : ∀ n : Fin d → ℤ,
      Real.sqrt (∑ j : Fin M, ‖∑ a ∈ I, u a j n‖ ^ 2) ≤
        ∑ a ∈ I, Real.sqrt (∑ j : Fin M, ‖u a j n‖ ^ 2) := by
    intro n
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (sqrt_sum_add_le (fun j ↦ u a j n) (fun j ↦ ∑ b ∈ s, u b j n)).trans
        (add_le_add_right ih _)
  have hsum_fn : (fun n : Fin d → ℤ ↦ ∑ a ∈ I, Real.sqrt (∑ j : Fin M, ‖u a j n‖ ^ 2)) =
      ∑ a ∈ I, fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M, ‖u a j n‖ ^ 2) :=
    funext fun n ↦
      (Finset.sum_apply n I (fun a n ↦ Real.sqrt (∑ j : Fin M, ‖u a j n‖ ^ 2))).symm
  calc eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M, ‖∑ a ∈ I, u a j n‖ ^ 2)) p Measure.count
      ≤ eLpNorm (fun n : Fin d → ℤ ↦ ∑ a ∈ I, Real.sqrt (∑ j : Fin M, ‖u a j n‖ ^ 2))
          p Measure.count :=
        eLpNorm_mono_ae StronglyMeasurable.of_discrete.aestronglyMeasurable
          (ae_of_all _ fun n ↦ by
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
              Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
            exact hpt n)
    _ ≤ ∑ a ∈ I, eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M, ‖u a j n‖ ^ 2))
          p Measure.count := by
        rw [hsum_fn]; exact eLpNorm_sum_le hp1

/-- **Full Ionescu–Wainger multi-frequency multiplier theorem at even exponents `p = 2r` (`r ≥ 1`)**
on `iwSet d N ρ`, requiring only the single continuous `L^{2r}(ℝ^d)` Hilbert-valued bound. -/
public theorem exists_ionescu_wainger_even_le (d r : ℕ) (hr : 1 ≤ r) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C C_exp : ℝ≥0, 0 < C_exp ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (R : ℝ), 0 < R →
        R ≤ Real.exp (-(C_exp : ℝ) * (N : ℝ) ^ ρ) →
        ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
          (∀ j, AEStronglyMeasurable (m j) volume) →
          (∀ j, ∃ B : ℝ, ∀ ξ, ‖m j ξ‖ ≤ B) →
          (∀ j ξ, ξ ∉ symmCube d R → m j ξ = 0) →
          (∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
            Integrable (contFourier F) volume →
            eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ j : Fin M, ‖contMult (m j) F x‖ ^ 2))
              ((2 * r : ℕ) : ℝ≥0∞) volume ≤
              (A : ℝ≥0∞) * eLpNorm F ((2 * r : ℕ) : ℝ≥0∞) volume) →
        ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
          eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
              ‖discMult (multiFreqMult (iwSet d N ρ) (m j)) f n‖ ^ 2))
            ((2 * r : ℕ) : ℝ≥0∞) Measure.count ≤
            ((C * A : ℝ≥0) : ℝ≥0∞) * eLpNorm f ((2 * r : ℕ) : ℝ≥0∞) Measure.count := by
  classical
  choose Cl hCl using fun k : ℕ ↦ exists_layer_multiFreqMult_hilbert_even_le d r k hr
  let c₀ : ℝ := 2 * ((max 16 (4 * r) : ℕ) : ℝ)
  obtain ⟨C_exp, hC_exp, hR_iw⟩ := iwPrimeSystem_blockMod_mult_le hρ (2 * r) c₀ (by positivity)
  let Ctot : ℝ≥0 := ∑ k ∈ Finset.range (iwMaxLayer ρ + 1), Cl k
  refine ⟨Ctot, C_exp, hC_exp,
    fun N hN R hR hR_le {M} {m} {A} hm_meas hm_bdd_ex hm_supp hcont {f} hf ↦ ?_⟩
  choose B_j hBj using hm_bdd_ex
  let B : ℝ := ∑ j : Fin M, max (B_j j) 0
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hm_bdd : ∀ j ξ, ‖m j ξ‖ ≤ B := fun j ξ ↦
    ((hBj j ξ).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (f := fun j' ↦ max (B_j j') 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j))
  have hm_supp2 : ∀ j ξ, (∃ i : Fin d, 2 * R ≤ |ξ i|) → m j ξ = 0 := fun j ξ ⟨i, hi⟩ ↦
    hm_supp j ξ fun hmem ↦ by
      have hle : |ξ i| ≤ R := abs_le.mpr (hmem i (Set.mem_univ i)); linarith
  have hsum_eq : (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
        ‖discMult (multiFreqMult (iwSet d N ρ) (m j)) f n‖ ^ 2)) =
      fun n ↦ Real.sqrt (∑ j : Fin M, ‖∑ k ∈ Finset.range (iwMaxLayer ρ + 1),
        ∑ S ∈ (iwPrimeSystem N ρ).P.powersetCard k,
          discMult (multiFreqMult (blockFreqs d (iwPrimeSystem N ρ) S) (m j)) f n‖ ^ 2) :=
    funext fun n ↦ congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by
      rw [discMult_multiFreqMult_iwSet_eq_sum (hm_meas j) (hm_bdd j) (hm_supp2 j) hf n])
  rw [hsum_eq]
  have hp1 : (1 : ℝ≥0∞) ≤ ((2 * r : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ 2 * r by omega)
  calc eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M, ‖∑ k ∈ Finset.range (iwMaxLayer ρ + 1),
          ∑ S ∈ (iwPrimeSystem N ρ).P.powersetCard k,
            discMult (multiFreqMult (blockFreqs d (iwPrimeSystem N ρ) S) (m j)) f n‖ ^ 2))
        ((2 * r : ℕ) : ℝ≥0∞) Measure.count
      ≤ ∑ k ∈ Finset.range (iwMaxLayer ρ + 1),
          eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
            ‖∑ S ∈ (iwPrimeSystem N ρ).P.powersetCard k,
              discMult (multiFreqMult (blockFreqs d (iwPrimeSystem N ρ) S) (m j)) f n‖ ^ 2))
            ((2 * r : ℕ) : ℝ≥0∞) Measure.count := eLpNorm_sqrt_sum_le _ hp1 _
    _ ≤ ∑ k ∈ Finset.range (iwMaxLayer ρ + 1),
          ((Cl k * A : ℝ≥0) : ℝ≥0∞) * eLpNorm f ((2 * r : ℕ) : ℝ≥0∞) Measure.count := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_le : k ≤ iwMaxLayer ρ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact hCl k (iwPrimeSystem N ρ) (by positivity) hB0
          (fun U hUP hUc ↦ by
            have h1 := hR_iw N hN R hR hR_le U hUP (hUc.trans (Nat.mul_le_mul_left (2 * r) hk_le))
            dsimp only [c₀] at h1; linarith)
          hm_meas hm_bdd hm_supp2 hcont hf
    _ = ((Ctot * A : ℝ≥0) : ℝ≥0∞) * eLpNorm f ((2 * r : ℕ) : ℝ≥0∞) Measure.count := by
        rw [← Finset.sum_mul]; congr 1
        dsimp only [Ctot]; rw [Finset.sum_mul]; push_cast; rfl

private theorem exists_ionescu_wainger_dual_le (d r : ℕ) (hr : 2 ≤ r) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C C_exp : ℝ≥0, 0 < C_exp ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (R : ℝ), 0 < R →
        R ≤ Real.exp (-(C_exp : ℝ) * (N : ℝ) ^ ρ) →
        ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
          (∀ j, AEStronglyMeasurable (m j) volume) →
          (∀ j, ∃ B : ℝ, ∀ ξ, ‖m j ξ‖ ≤ B) →
          (∀ j ξ, ξ ∉ symmCube d R → m j ξ = 0) →
          (∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
            Integrable (contFourier F) volume →
            eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ j : Fin M, ‖contMult (m j) F x‖ ^ 2))
              (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) volume ≤
              (A : ℝ≥0∞) *
                eLpNorm F (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) volume) →
        ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
          eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
              ‖discMult (multiFreqMult (iwSet d N ρ) (m j)) f n‖ ^ 2))
            (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) Measure.count ≤
            ((C * A : ℝ≥0) : ℝ≥0∞) *
              eLpNorm f (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) Measure.count := by
  classical
  choose Cl hCl using fun k : ℕ ↦ exists_layer_multiFreqMult_hilbert_dual_le d r k hr
  let c₀ : ℝ := 2 * ((max 16 (4 * r) : ℕ) : ℝ)
  obtain ⟨C_exp, hC_exp, hR_iw⟩ := iwPrimeSystem_blockMod_mult_le hρ (2 * r) c₀ (by positivity)
  let Ctot : ℝ≥0 := ∑ k ∈ Finset.range (iwMaxLayer ρ + 1), Cl k
  refine ⟨Ctot, C_exp, hC_exp,
    fun N hN R hR hR_le {M} {m} {A} hm_meas hm_bdd_ex hm_supp hcont {f} hf ↦ ?_⟩
  choose B_j hBj using hm_bdd_ex
  let B : ℝ := ∑ j : Fin M, max (B_j j) 0
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hm_bdd : ∀ j ξ, ‖m j ξ‖ ≤ B := fun j ξ ↦
    ((hBj j ξ).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (f := fun j' ↦ max (B_j j') 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j))
  have hm_supp2 : ∀ j ξ, (∃ i : Fin d, 2 * R ≤ |ξ i|) → m j ξ = 0 := fun j ξ ⟨i, hi⟩ ↦
    hm_supp j ξ fun hmem ↦ by
      have hle : |ξ i| ≤ R := abs_le.mpr (hmem i (Set.mem_univ i)); linarith
  have hsum_eq : (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
        ‖discMult (multiFreqMult (iwSet d N ρ) (m j)) f n‖ ^ 2)) =
      fun n ↦ Real.sqrt (∑ j : Fin M, ‖∑ k ∈ Finset.range (iwMaxLayer ρ + 1),
        ∑ S ∈ (iwPrimeSystem N ρ).P.powersetCard k,
          discMult (multiFreqMult (blockFreqs d (iwPrimeSystem N ρ) S) (m j)) f n‖ ^ 2) :=
    funext fun n ↦ congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by
      rw [discMult_multiFreqMult_iwSet_eq_sum (hm_meas j) (hm_bdd j) (hm_supp2 j) hf n])
  rw [hsum_eq]
  have h2r1_pos : (0 : ℝ) < 2 * (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ h2r1_pos).mpr (by linarith))
  calc eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M, ‖∑ k ∈ Finset.range (iwMaxLayer ρ + 1),
          ∑ S ∈ (iwPrimeSystem N ρ).P.powersetCard k,
            discMult (multiFreqMult (blockFreqs d (iwPrimeSystem N ρ) S) (m j)) f n‖ ^ 2))
        (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) Measure.count
      ≤ ∑ k ∈ Finset.range (iwMaxLayer ρ + 1),
          eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
            ‖∑ S ∈ (iwPrimeSystem N ρ).P.powersetCard k,
              discMult (multiFreqMult (blockFreqs d (iwPrimeSystem N ρ) S) (m j)) f n‖ ^ 2))
            (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) Measure.count :=
        eLpNorm_sqrt_sum_le _ hq1 _
    _ ≤ ∑ k ∈ Finset.range (iwMaxLayer ρ + 1),
          ((Cl k * A : ℝ≥0) : ℝ≥0∞) *
            eLpNorm f (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) Measure.count := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_le : k ≤ iwMaxLayer ρ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact hCl k (iwPrimeSystem N ρ) (by positivity) hB0
          (fun U hUP hUc ↦ by
            have h1 := hR_iw N hN R hR hR_le U hUP (hUc.trans (Nat.mul_le_mul_left (2 * r) hk_le))
            dsimp only [c₀] at h1; linarith)
          hm_meas hm_bdd hm_supp2 hcont hf
    _ = ((Ctot * A : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) Measure.count := by
        rw [← Finset.sum_mul]; congr 1
        dsimp only [Ctot]; rw [Finset.sum_mul]; push_cast; rfl

/-- **Full Hilbert-valued Ionescu–Wainger multi-frequency multiplier theorem** on `iwSet d N ρ`
for all exponents `1 < p < ∞`. -/
public theorem exists_ionescu_wainger_hilbert_le (d : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ⊤)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (C C_exp : ℝ≥0) (q₀ q₁ : ℝ≥0∞),
      0 < C_exp ∧ 1 < q₀ ∧ q₀ ≤ q₁ ∧ q₁ ≠ ⊤ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (R : ℝ), 0 < R →
        R ≤ Real.exp (-(C_exp : ℝ) * (N : ℝ) ^ ρ) →
        ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
          (∀ j, AEStronglyMeasurable (m j) volume) →
          (∀ j, ∃ B : ℝ, ∀ ξ, ‖m j ξ‖ ≤ B) →
          (∀ j ξ, ξ ∉ symmCube d R → m j ξ = 0) →
          (∀ q ∈ ({q₀, q₁} : Finset ℝ≥0∞),
            ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
              Integrable (contFourier F) volume →
              eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ j : Fin M, ‖contMult (m j) F x‖ ^ 2))
                q volume ≤ (A : ℝ≥0∞) * eLpNorm F q volume) →
        ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
          eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
              ‖discMult (multiFreqMult (iwSet d N ρ) (m j)) f n‖ ^ 2)) p Measure.count ≤
            ((C * A : ℝ≥0) : ℝ≥0∞) * eLpNorm f p Measure.count := by
  classical
  have hpr1 : (1 : ℝ) < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp1
  have hp_eq_ofReal : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hpt).symm
  have hT_add_gen : ∀ (N : ℕ) {R : ℝ} (hR : 0 < R) {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ},
      (∀ j, AEStronglyMeasurable (m j) volume) →
      (∀ j, ∃ B : ℝ, ∀ ξ, ‖m j ξ‖ ≤ B) →
      (∀ j ξ, ξ ∉ symmCube d R → m j ξ = 0) →
      ∀ {g h : (Fin d → ℤ) → ℂ}, (Function.support g).Finite → (Function.support h).Finite →
        ∀ j n, discMult (multiFreqMult (iwSet d N ρ) (m j)) (g + h) n =
          discMult (multiFreqMult (iwSet d N ρ) (m j)) g n +
            discMult (multiFreqMult (iwSet d N ρ) (m j)) h n := by
    intro N R hR M m hm_meas hm_bdd_ex hm_supp g h hg hh j n
    obtain ⟨B, hB⟩ := hm_bdd_ex j
    have hsupp2 : ∀ ξ, (∃ i : Fin d, 2 * R ≤ |ξ i|) → m j ξ = 0 := fun ξ ⟨i, hi⟩ ↦
      hm_supp j ξ fun hmem ↦ by
        have hle : |ξ i| ≤ R := abs_le.mpr (hmem i (Set.mem_univ i)); linarith
    obtain ⟨hmeas, Cμ, hCμ⟩ := multiFreqMult_unitCube_props (iwSet d N ρ) (hm_meas j) hB hsupp2
    exact discMult_add hmeas ⟨Cμ, (ae_restrict_iff' (measurableSet_unitCube d)).mpr
      (ae_of_all _ hCμ)⟩ hg hh n
  rcases lt_trichotomy p.toReal 2 with hlt2 | heq2 | hgt2
  · let pDual : ℝ := p.toReal / (p.toReal - 1)
    let r : ℕ := Nat.floor (pDual / 2) + 1
    have hpDual_gt2 : (2 : ℝ) < pDual := by
      dsimp only [pDual]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hr2 : 2 ≤ r := by
      have h1 : 1 ≤ Nat.floor (pDual / 2) := Nat.le_floor (by linarith)
      dsimp only [r]; omega
    have h2r_gt_pDual : pDual < 2 * (r : ℝ) := by
      have hfl := Nat.lt_floor_add_one (pDual / 2)
      dsimp only [r]; push_cast; linarith
    let q : ℝ := (2 * (r : ℝ)) / (2 * (r : ℝ) - 1)
    have h2r1_pos : (0 : ℝ) < 2 * (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    have hq_gt1 : 1 < q := by dsimp only [q]; rw [one_lt_div h2r1_pos]; linarith
    have hq_lt_p : q < p.toReal := by
      dsimp only [q, pDual] at h2r_gt_pDual ⊢
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < p.toReal - 1)] at h2r_gt_pDual
      rw [div_lt_iff₀ h2r1_pos]; nlinarith
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
    obtain ⟨C₀, Ce₀, hCe₀, h0⟩ := exists_ionescu_wainger_dual_le d r hr2 hρ
    obtain ⟨C₁, Ce₁, hCe₁, h1⟩ := exists_ionescu_wainger_even_le d 1 le_rfl hρ
    let Cinterp : ℝ≥0 := ⟨(p.toReal / (p.toReal - q) * (2 : ℝ) ^ q * (C₀ : ℝ) ^ q +
        p.toReal / (2 - p.toReal) * (2 : ℝ) ^ (2 : ℝ) * (C₁ : ℝ) ^ (2 : ℝ)) ^ (1 / p.toReal),
      Real.rpow_nonneg (by positivity) _⟩
    let Ce : ℝ≥0 := max Ce₀ Ce₁
    refine ⟨Cinterp, Ce, ENNReal.ofReal q, 2, lt_of_lt_of_le hCe₀ (le_max_left _ _),
      by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq_gt1,
      by rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (hq_lt_p.trans hlt2).le,
      by norm_num, fun N hN R hR hR_le {M} {m} {A} hm_meas hm_bdd hm_supp hcont {f} hf ↦ ?_⟩
    have hNρ_nn : 0 ≤ (N : ℝ) ^ ρ := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hR0 : R ≤ Real.exp (-(Ce₀ : ℝ) * (N : ℝ) ^ ρ) := hR_le.trans (Real.exp_le_exp.mpr (by
      have hle : (Ce₀ : ℝ) ≤ (Ce : ℝ) := by exact_mod_cast le_max_left Ce₀ Ce₁
      nlinarith))
    have hR1 : R ≤ Real.exp (-(Ce₁ : ℝ) * (N : ℝ) ^ ρ) := hR_le.trans (Real.exp_le_exp.mpr (by
      have hle : (Ce₁ : ℝ) ≤ (Ce : ℝ) := by exact_mod_cast le_max_right Ce₀ Ce₁
      nlinarith))
    have hcont_q := hcont (ENNReal.ofReal q) (Finset.mem_insert_self _ _)
    have hcont_2 := hcont 2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hp_eq_ofReal]
    exact discrete_marcinkiewicz_hilbert_le (T := fun g j n ↦
        discMult (multiFreqMult (iwSet d N ρ) (m j)) g n)
      hq_pos hq_lt_p hlt2 (hT_add_gen N hR hm_meas hm_bdd hm_supp)
      (fun hg ↦ h0 N hN R hR hR0 hm_meas hm_bdd hm_supp hcont_q hg)
      (fun hg ↦ by
        have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
        rw [h2eq]
        exact h1 N hN R hR hR1 hm_meas hm_bdd hm_supp
          (by simpa only [Nat.mul_one, Nat.cast_ofNat] using hcont_2) hg)
      hf
  · obtain ⟨C₁, Ce₁, hCe₁, h1⟩ := exists_ionescu_wainger_even_le d 1 le_rfl hρ
    refine ⟨C₁, Ce₁, 2, 2, hCe₁, by norm_num, le_rfl, by norm_num,
      fun N hN R hR hR_le {M} {m} {A} hm_meas hm_bdd hm_supp hcont {f} hf ↦ ?_⟩
    have hp2 : p = ((2 * 1 : ℕ) : ℝ≥0∞) := by rw [hp_eq_ofReal, heq2]; norm_num
    have hcont_2 := hcont 2 (Finset.mem_insert_self _ _)
    rw [hp2]
    exact h1 N hN R hR hR_le hm_meas hm_bdd hm_supp
      (by simpa only [Nat.mul_one, Nat.cast_ofNat] using hcont_2) hf
  · let r : ℕ := Nat.floor (p.toReal / 2) + 1
    have hr2 : 2 ≤ r := by
      have h1 : 1 ≤ Nat.floor (p.toReal / 2) := Nat.le_floor (by linarith)
      dsimp only [r]; omega
    have hp_lt_2r : p.toReal < 2 * (r : ℝ) := by
      have hfl := Nat.lt_floor_add_one (p.toReal / 2)
      dsimp only [r]; push_cast; linarith
    obtain ⟨C₀, Ce₀, hCe₀, h0⟩ := exists_ionescu_wainger_even_le d 1 le_rfl hρ
    obtain ⟨C₁, Ce₁, hCe₁, h1⟩ := exists_ionescu_wainger_even_le d r (by omega) hρ
    let Cinterp : ℝ≥0 := ⟨(p.toReal / (p.toReal - 2) * (2 : ℝ) ^ (2 : ℝ) * (C₀ : ℝ) ^ (2 : ℝ) +
        p.toReal / (2 * (r : ℝ) - p.toReal) * (2 : ℝ) ^ (2 * (r : ℝ)) *
          (C₁ : ℝ) ^ (2 * (r : ℝ))) ^ (1 / p.toReal),
      Real.rpow_nonneg (by positivity) _⟩
    let Ce : ℝ≥0 := max Ce₀ Ce₁
    refine ⟨Cinterp, Ce, 2, ((2 * r : ℕ) : ℝ≥0∞), lt_of_lt_of_le hCe₀ (le_max_left _ _),
      by norm_num, by exact_mod_cast (show 2 ≤ 2 * r by omega), ENNReal.natCast_ne_top _,
      fun N hN R hR hR_le {M} {m} {A} hm_meas hm_bdd hm_supp hcont {f} hf ↦ ?_⟩
    have hNρ_nn : 0 ≤ (N : ℝ) ^ ρ := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hR0 : R ≤ Real.exp (-(Ce₀ : ℝ) * (N : ℝ) ^ ρ) := hR_le.trans (Real.exp_le_exp.mpr (by
      have hle : (Ce₀ : ℝ) ≤ (Ce : ℝ) := by exact_mod_cast le_max_left Ce₀ Ce₁
      nlinarith))
    have hR1 : R ≤ Real.exp (-(Ce₁ : ℝ) * (N : ℝ) ^ ρ) := hR_le.trans (Real.exp_le_exp.mpr (by
      have hle : (Ce₁ : ℝ) ≤ (Ce : ℝ) := by exact_mod_cast le_max_right Ce₀ Ce₁
      nlinarith))
    have hcont_2 := hcont 2 (Finset.mem_insert_self _ _)
    have hcont_2r := hcont ((2 * r : ℕ) : ℝ≥0∞)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hp_eq_ofReal]
    exact discrete_marcinkiewicz_hilbert_le (T := fun g j n ↦
        discMult (multiFreqMult (iwSet d N ρ) (m j)) g n)
      (by norm_num) hgt2 hp_lt_2r (hT_add_gen N hR hm_meas hm_bdd hm_supp)
      (fun hg ↦ by
        have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
        rw [h2eq]
        exact h0 N hN R hR hR0 hm_meas hm_bdd hm_supp
          (by simpa only [Nat.mul_one, Nat.cast_ofNat] using hcont_2) hg)
      (fun hg ↦ by
        have h2req : ENNReal.ofReal (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ≥0∞) := by
          rw [← Nat.cast_ofNat, ← Nat.cast_mul, ENNReal.ofReal_natCast]
        rw [h2req]
        exact h1 N hN R hR hR1 hm_meas hm_bdd hm_supp hcont_2r hg)
      hf

/-- **Full scalar Ionescu–Wainger multi-frequency multiplier theorem** on `iwSet d N ρ`
for all exponents `1 < p < ∞`. -/
public theorem exists_ionescu_wainger_scalar_le (d : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ⊤)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (C C_exp : ℝ≥0) (q₀ q₁ : ℝ≥0∞),
      0 < C_exp ∧ 1 < q₀ ∧ q₀ ≤ q₁ ∧ q₁ ≠ ⊤ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (R : ℝ), 0 < R →
        R ≤ Real.exp (-(C_exp : ℝ) * (N : ℝ) ^ ρ) →
        ∀ {m : (Fin d → ℝ) → ℂ} {A : ℝ≥0},
          AEStronglyMeasurable m volume →
          (∃ B : ℝ, ∀ ξ, ‖m ξ‖ ≤ B) →
          (∀ ξ, ξ ∉ symmCube d R → m ξ = 0) →
          (∀ q ∈ ({q₀, q₁} : Finset ℝ≥0∞),
            ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
              Integrable (contFourier F) volume →
              eLpNorm (contMult m F) q volume ≤ (A : ℝ≥0∞) * eLpNorm F q volume) →
        ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
          eLpNorm (discMult (multiFreqMult (iwSet d N ρ) m) f) p Measure.count ≤
            ((C * A : ℝ≥0) : ℝ≥0∞) * eLpNorm f p Measure.count := by
  obtain ⟨C, C_exp, q₀, q₁, hC_exp, hq₀, hq₀₁, hq₁, hbound⟩ :=
    exists_ionescu_wainger_hilbert_le d hp1 hpt hρ
  refine ⟨C, C_exp, q₀, q₁, hC_exp, hq₀, hq₀₁, hq₁,
    fun N hN R hR hR_le {m} {A} hm_meas hm_bdd hm_supp hcont {f} hf ↦ ?_⟩
  have hcont1 : ∀ q ∈ ({q₀, q₁} : Finset ℝ≥0∞),
      ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
        Integrable (contFourier F) volume →
        eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ _ : Fin 1, ‖contMult m F x‖ ^ 2)) q volume ≤
          (A : ℝ≥0∞) * eLpNorm F q volume := fun q hq F hFc hFi hFh ↦ by
    have hnorm : eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ _ : Fin 1, ‖contMult m F x‖ ^ 2))
        q volume = eLpNorm (contMult m F) q volume := by
      obtain ⟨B, hB⟩ := hm_bdd
      simp_rw [Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
      exact eLpNorm_norm (contMult m F) (continuous_contMult_iw hm_meas hB hFh).aestronglyMeasurable
    rw [hnorm]; exact hcont q hq F hFc hFi hFh
  have h1 := hbound (M := 1) N hN R hR hR_le (m := fun _ ↦ m) (fun _ ↦ hm_meas) (fun _ ↦ hm_bdd)
    (fun _ ↦ hm_supp) hcont1 hf
  have hnorm_lhs : eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ _ : Fin 1,
      ‖discMult (multiFreqMult (iwSet d N ρ) m) f n‖ ^ 2)) p Measure.count =
      eLpNorm (discMult (multiFreqMult (iwSet d N ρ) m) f) p Measure.count := by
    simp_rw [Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    exact eLpNorm_norm _ StronglyMeasurable.of_discrete.aestronglyMeasurable
  rwa [hnorm_lhs] at h1

end MeasureTheory.IonescuWainger
