module

public import PaperLib.NumberTheory.DiophantineApproximation.GaloisMinima
public import TauCeti.LinearAlgebra.ExteriorPower.LinearForms
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Basic

import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Exterior Flag Geometry and Explicit Determinant/Height Bounds

Provides:
1. Explicit polynomial-in-`M` determinant bounds (`deltaL_bounds`),
2. Uniform explicit twisted-height lower bound over all extensions (`twistedHeight_ge_explicit`),
3. `twistedSubspaceDet_bot`,
4. Lift membership descent (`mem_of_liftVec_mem_liftSubmodule`),
5. Flag-adapted `K`-basis (`exists_flag_adapted_basis`),
6. Hyperplane Arakelov log-height comparison (`subspaceLogHeight_ker_dotForm_le`), and
7. Plücker-hyperplane uniqueness (`wedgeHyperplane_determines_subspace`).
-/

public noncomputable section

open Finset Function Module Set Set.powersetCard Submodule TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators Matrix NumberField

namespace NumberField

/-- Any strictly monotone self-map of `Fin n` is the identity. -/
private theorem strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    f = id := by
  have hge (k : ℕ) (hk : k < n) : k ≤ (f ⟨k, hk⟩).1 := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have h1 := ih (by omega)
      omega
  have hle (k : ℕ) (hk : k < n) : (f ⟨k, hk⟩).1 ≤ k := by
    by_contra hgt
    push Not at hgt
    have hstep : ∀ d : ℕ, (hkd : k + d < n) → k + d + 1 ≤ (f ⟨k + d, hkd⟩).1 := by
      intro d
      induction d with
      | zero =>
        intro hkd
        have heq : (⟨k + 0, hkd⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (Nat.add_zero k)
        rw [heq]; omega
      | succ d ih =>
        intro hkd
        have hlt : f ⟨k + d, by omega⟩ < f ⟨k + d + 1, hkd⟩ :=
          hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
        have h1 := ih (by omega)
        have heq : (⟨k + (d + 1), hkd⟩ : Fin n) = ⟨k + d + 1, hkd⟩ :=
          Fin.ext (Nat.add_assoc k d 1).symm
        rw [heq]
        have hlt' : (f ⟨k + d, by omega⟩).1 < (f ⟨k + d + 1, hkd⟩).1 := hlt
        omega
    have hlast := hstep (n - 1 - k) (by omega)
    have hlt_n := (f ⟨k + (n - 1 - k), by omega⟩).isLt
    omega
  ext i
  exact le_antisymm (hle i.1 i.2) (hge i.1 i.2)

/-- Explicit upper and lower bounds on `deltaL L` in terms of `n`, `S.card`, and `M`. -/
theorem deltaL_bounds {K : Type*} [Field K] [NumberField K] {n : ℕ} (_hn : 1 ≤ n)
    {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {M : ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hLnorm : ∀ v ∈ S, ∀ i, ∃ j, L v i j = 1)
    (hM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M) (hM1 : 1 ≤ M) :
    ((n.factorial : ℝ) * M ^ n) ^ (-(S.card : ℝ)) ≤ deltaL (fun v ↦ Matrix.of (L v)) ∧
      deltaL (fun v ↦ Matrix.of (L v)) ≤ ((n.factorial : ℝ) * M ^ n) ^ S.card := by
  have hBpos : 0 < (n.factorial : ℝ) * M ^ n := by
    have hMpos : 0 < M := zero_lt_one.trans_le hM1
    positivity
  have hdim : extDim n n = 1 := by rw [extDim_eq_choose, Nat.choose_self]
  let a₀ : Fin (extDim n n) := ⟨0, by omega⟩
  have ha₀_uniq (b : Fin (extDim n n)) : b = a₀ := Fin.ext (by omega)
  have hidx_id : extIdx n n a₀ = id := strictMono_fin_eq_id (extIdx_strictMono n n a₀)
  have hdet_eq (v : Place K) : wedgeQForms n L v a₀ a₀ = (Matrix.of (L v)).det := by
    rw [wedgeQForms_apply]
    congr 1; ext r s; simp [hidx_id]
  have hv_bounds (v : Place K) (hv : v ∈ S) :
      ((n.factorial : ℝ) * M ^ n)⁻¹ ≤ normAbs v (Matrix.of (L v)).det ∧
        normAbs v (Matrix.of (L v)).det ≤ (n.factorial : ℝ) * M ^ n := by
    have hsc := normAbs_rowNormScalar_wedgeQ_bounds (q := n) hL hLnorm hM hM1 hv a₀
    have hdet_ne : (Matrix.of (L v)).det ≠ 0 := det_of_linearIndependent_rows (hL v)
    have hrow_ne : wedgeQForms n L v a₀ ≠ 0 := by
      intro h0
      have := congrFun h0 a₀
      rw [hdet_eq v, Pi.zero_apply] at this
      exact hdet_ne this
    have hsc_eq : rowNormScalar (wedgeQForms n L v a₀) = ((Matrix.of (L v)).det)⁻¹ := by
      obtain ⟨b, hb⟩ := rowNorm_exists_one hrow_ne
      rw [ha₀_uniq b, rowNorm_apply, hdet_eq v] at hb
      exact mul_right_cancel₀ hdet_ne (hb.trans (inv_mul_cancel₀ hdet_ne).symm)
    rw [hsc_eq, map_inv₀] at hsc
    have hpos_det : 0 < normAbs v (Matrix.of (L v)).det := normAbs_pos v hdet_ne
    refine ⟨?_, ?_⟩
    · exact (inv_le_comm₀ hpos_det hBpos).mp hsc.2
    · exact (inv_le_inv₀ hBpos hpos_det).mp hsc.1
  have hdelta_eq : deltaL (fun v ↦ Matrix.of (L v)) =
      ∏ v ∈ S, normAbs v (Matrix.of (L v)).det := by
    rw [deltaL_def]
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_
    by_contra hvS
    have h1 : Matrix.of (L v) = 1 := by
      ext i j; simp [hLout v hvS, coordForms_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    simp [Function.mem_mulSupport, h1] at hv
  rw [hdelta_eq]
  refine ⟨?_, ?_⟩
  · calc ((n.factorial : ℝ) * M ^ n) ^ (-(S.card : ℝ))
        = (((n.factorial : ℝ) * M ^ n)⁻¹) ^ S.card := by
          rw [Real.rpow_neg hBpos.le, Real.rpow_natCast, inv_pow]
      _ = ∏ _v ∈ S, ((n.factorial : ℝ) * M ^ n)⁻¹ := (Finset.prod_const _).symm
      _ ≤ ∏ v ∈ S, normAbs v (Matrix.of (L v)).det :=
          Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr hBpos.le) fun v hv ↦ (hv_bounds v hv).1
  · calc ∏ v ∈ S, normAbs v (Matrix.of (L v)).det
        ≤ ∏ _v ∈ S, ((n.factorial : ℝ) * M ^ n) :=
          Finset.prod_le_prod₀ (fun v _ ↦ normAbs_nonneg v _) fun v hv ↦ (hv_bounds v hv).2
      _ = ((n.factorial : ℝ) * M ^ n) ^ S.card := Finset.prod_const _

/-- Explicit uniform lower bound on `twistedHeight` over ANY finite extension `F / K`, depending
only on `(n, S.card, M, Q, C_c)`. -/
theorem twistedHeight_ge_explicit {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    {M Q C_c : ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hLnorm : ∀ v ∈ S, ∀ i, ∃ j, L v i j = 1)
    (hM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M) (hM1 : 1 ≤ M)
    (hcout : ∀ v ∉ S, c v = 0)
    (hcabs : ∑ v ∈ S, ∑ i : Fin n, |c v i| ≤ C_c)
    (hQ1 : 1 ≤ Q) {y : Fin n → F} (hy : y ≠ 0) :
    ((n : ℝ) * ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ S.card * Q ^ C_c)⁻¹ ≤
      twistedHeight (liftForms K F L) (liftWeights K F c) Q y := by
  classical
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ1
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hadj_le (v : Place K) (hv : v ∈ S) (j i : Fin n) :
      normAbs v ((Matrix.of (L v)).adjugate j i) ≤ (n.factorial : ℝ) * M ^ n := by
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    have hsum := normAbs_sum_le v (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun σ ↦ (Equiv.Perm.sign σ : K) * ∏ r : Fin n,
        (Matrix.of (L v)).updateRow i (Pi.single j 1) (σ r) r)
    have hcard : (max 1 ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ)) =
        (n.factorial : ℝ) := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      exact max_eq_right (Nat.one_le_cast.mpr (Nat.factorial_pos n))
    have harch :
        placeArchFactor (max 1 ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ)) v ≤
          (n.factorial : ℝ) := by
      rw [hcard]
      exact placeArchFactor_le (Nat.one_le_cast.mpr (Nat.factorial_pos n)) v
    have hterm (σ : Equiv.Perm (Fin n)) :
        normAbs v ((Equiv.Perm.sign σ : K) *
          ∏ r : Fin n, (Matrix.of (L v)).updateRow i (Pi.single j 1) (σ r) r) ≤ M ^ n := by
      rw [map_mul, map_prod]
      have hsign : normAbs v (Equiv.Perm.sign σ : K) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, normAbs_neg]
      rw [hsign, one_mul]
      calc ∏ r : Fin n, normAbs v ((Matrix.of (L v)).updateRow i (Pi.single j 1) (σ r) r)
          ≤ ∏ _r : Fin n, M := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ normAbs_nonneg _ _) fun r _ ↦ ?_
            by_cases hσ : σ r = i
            · rw [hσ, Matrix.updateRow_self, Pi.single_apply]
              split_ifs <;> simp [hM1, hMpos.le]
            · rw [Matrix.updateRow_ne hσ, Matrix.of_apply]
              have hle1 : normAbs v (L v (σ r) r) ≤ ⨆ l : Fin n, normAbs v (L v (σ r) l) :=
                le_ciSup (f := fun l ↦ normAbs v (L v (σ r) l)) (Set.finite_range _).bddAbove r
              exact hle1.trans ((iSup_normAbs_le_twistedHeight_of_exists_eq_one
                (hLnorm v hv (σ r)) v).trans (hM v hv (σ r)))
        _ = M ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsup : ⨆ σ : (Finset.univ : Finset (Equiv.Perm (Fin n))),
        normAbs v ((Equiv.Perm.sign σ.1 : K) *
          ∏ r : Fin n, (Matrix.of (L v)).updateRow i (Pi.single j 1) (σ.1 r) r) ≤ M ^ n :=
      Real.iSup_le (fun σ ↦ hterm σ.1) (pow_nonneg hMpos.le n)
    calc normAbs v (∑ σ : Equiv.Perm (Fin n),
            Equiv.Perm.sign σ • ∏ r : Fin n,
              (Matrix.of (L v)).updateRow i (Pi.single j 1) (σ r) r)
        = normAbs v (∑ σ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign σ : K) * ∏ r : Fin n,
              (Matrix.of (L v)).updateRow i (Pi.single j 1) (σ r) r) := by
          congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Units.smul_def, zsmul_eq_mul]
      _ ≤ placeArchFactor (max 1 ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ)) v *
            ⨆ σ : (Finset.univ : Finset (Equiv.Perm (Fin n))),
              normAbs v ((Equiv.Perm.sign σ.1 : K) * ∏ r : Fin n,
                (Matrix.of (L v)).updateRow i (Pi.single j 1) (σ.1 r) r) := hsum
      _ ≤ (n.factorial : ℝ) * M ^ n :=
          mul_le_mul harch hsup (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
            (Nat.cast_nonneg _)
  set B : ℝ := (n.factorial : ℝ) * M ^ n
  have hB1 : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos n)) (one_le_pow₀ hM1)
  have hBpos : 0 < B := zero_lt_one.trans_le hB1
  let eExp (w : Place F) : ℝ := (localDeg K w : ℝ) / Module.finrank K F
  have heExp_nonneg (w : Place F) : 0 ≤ eExp w := by positivity
  let fDet (w : Place F) : ℝ := normAbs w ((Matrix.of (liftForms K F L w)).det)
  let fB (w : Place F) : ℝ := if w ∈ liftPlaces K S then B ^ eExp w else 1
  let fQ (w : Place F) : ℝ :=
    if w ∈ liftPlaces K S then Q ^ (∑ i : Fin n, |liftWeights K F c w i|) else 1
  have hloc (w : Place F) :
      fDet w * (⨆ j : Fin n, normAbs w (y j)) ≤
        placeArchFactor (n : ℝ) w * fB w * fQ w *
          twistedLocalHeight (liftForms K F L) (liftWeights K F c) Q w y := by
    by_cases hw : w ∈ liftPlaces K S
    · have hvS : placeDown K w ∈ S := mem_liftPlaces.mp hw
      have hfB_eq : fB w = B ^ eExp w := ite_eq_left hw
      have hfQ_eq : fQ w = Q ^ (∑ i : Fin n, |liftWeights K F c w i|) := ite_eq_left hw
      have hfB_nn : 0 ≤ fB w := by rw [hfB_eq]; positivity
      have hfQ_nn : 0 ≤ fQ w := by rw [hfQ_eq]; positivity
      have hAw : Matrix.of (liftForms K F L w) =
          (algebraMap K F).mapMatrix (Matrix.of (L (placeDown K w))) := by
        ext i j; simp [liftForms_apply]
      have hcoord (j : Fin n) :
          fDet w * normAbs w (y j) ≤
            placeArchFactor (n : ℝ) w * fB w * fQ w *
              twistedLocalHeight (liftForms K F L) (liftWeights K F c) Q w y := by
        set Aw := Matrix.of (liftForms K F L w)
        have hcr : Aw.det • y = Aw.adjugate *ᵥ (Aw *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        have hcr_j : Aw.det * y j =
            ∑ i : Fin n, Aw.adjugate j i * (liftForms K F L w i ⬝ᵥ y) := by
          have := congrFun hcr j
          simpa [Matrix.mulVec, dotProduct, Aw] using this
        have hsum := normAbs_sum_le w (Finset.univ : Finset (Fin n))
          (fun i ↦ Aw.adjugate j i * (liftForms K F L w i ⬝ᵥ y))
        have hcard : (max 1 ((Finset.univ : Finset (Fin n)).card : ℝ)) = (n : ℝ) := by
          rw [Finset.card_univ, Fintype.card_fin]; exact max_eq_right h1n
        rw [hcard] at hsum
        have hterm (i : Fin n) :
            normAbs w (Aw.adjugate j i * (liftForms K F L w i ⬝ᵥ y)) ≤
              fB w * fQ w * twistedLocalHeight (liftForms K F L) (liftWeights K F c) Q w y := by
          rw [map_mul]
          have hadj_w : normAbs w (Aw.adjugate j i) ≤ fB w := by
            have hadj_map : Aw.adjugate j i =
                algebraMap K F ((Matrix.of (L (placeDown K w))).adjugate j i) := by
              have h1 := RingHom.map_adjugate (algebraMap K F) (Matrix.of (L (placeDown K w)))
              have h2 := congrFun (congrFun h1.symm j) i
              simpa [Aw, hAw] using h2
            rw [hadj_map, normAbs_algebraMap, hfB_eq]
            exact Real.rpow_le_rpow (normAbs_nonneg _ _)
              (hadj_le (placeDown K w) hvS j i) (heExp_nonneg w)
          have hdot_w : normAbs w (liftForms K F L w i ⬝ᵥ y) ≤
              fQ w * twistedLocalHeight (liftForms K F L) (liftWeights K F c) Q w y := by
            have h1 : normAbs w (liftForms K F L w i ⬝ᵥ y) * Q ^ (-liftWeights K F c w i) ≤
                twistedLocalHeight (liftForms K F L) (liftWeights K F c) Q w y := by
              rw [twistedLocalHeight_def]
              exact le_ciSup (f := fun l ↦ normAbs w (liftForms K F L w l ⬝ᵥ y) *
                Q ^ (-liftWeights K F c w l)) (Set.finite_range _).bddAbove i
            have h2 : Q ^ (liftWeights K F c w i) ≤ fQ w := by
              rw [hfQ_eq]
              exact Real.rpow_le_rpow_of_exponent_le hQ1
                ((le_abs_self _).trans (Finset.single_le_sum
                  (f := fun l ↦ |liftWeights K F c w l|) (fun l _ ↦ abs_nonneg _)
                  (Finset.mem_univ i)))
            calc normAbs w (liftForms K F L w i ⬝ᵥ y)
                = Q ^ (liftWeights K F c w i) *
                    (normAbs w (liftForms K F L w i ⬝ᵥ y) * Q ^ (-liftWeights K F c w i)) := by
                  rw [← mul_assoc, mul_comm (Q ^ _), mul_assoc, ← Real.rpow_add hQpos,
                    add_neg_cancel, Real.rpow_zero, mul_one]
              _ ≤ fQ w * twistedLocalHeight (liftForms K F L) (liftWeights K F c) Q w y :=
                  mul_le_mul h2 h1
                    (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQpos.le _)) hfQ_nn
          rw [mul_assoc]
          exact mul_le_mul hadj_w hdot_w (normAbs_nonneg _ _) hfB_nn
        have hloc_nn : 0 ≤ twistedLocalHeight (liftForms K F L) (liftWeights K F c) Q w y :=
          twistedLocalHeight_nonneg hQpos.le w y
        calc fDet w * normAbs w (y j)
            = normAbs w (Aw.det * y j) := (map_mul _ _ _).symm
          _ = normAbs w (∑ i : Fin n, Aw.adjugate j i * (liftForms K F L w i ⬝ᵥ y)) := by
              rw [hcr_j]
          _ ≤ placeArchFactor (n : ℝ) w *
                ⨆ i : (Finset.univ : Finset (Fin n)),
                  normAbs w (Aw.adjugate j i.1 * (liftForms K F L w i.1 ⬝ᵥ y)) := hsum
          _ ≤ placeArchFactor (n : ℝ) w * (fB w * fQ w *
                twistedLocalHeight (liftForms K F L) (liftWeights K F c) Q w y) := by
              refine mul_le_mul_of_nonneg_left ?_ (placeArchFactor_nonneg hn_pos.le w)
              exact Real.iSup_le (fun i ↦ hterm i.1) (by positivity)
          _ = placeArchFactor (n : ℝ) w * fB w * fQ w *
                twistedLocalHeight (liftForms K F L) (liftWeights K F c) Q w y := by ring
      rw [Real.mul_iSup_of_nonneg (normAbs_nonneg _ _)]
      refine Real.iSup_le hcoord ?_
      have hpa_nn := placeArchFactor_nonneg hn_pos.le w
      have hloc_nn := twistedLocalHeight_nonneg (L := liftForms K F L) (c := liftWeights K F c)
        hQpos.le w y
      positivity
    · have hLw : liftForms K F L w = coordForms F n w := liftForms_out hLout hw
      have hcw : liftWeights K F c w = 0 := liftWeights_out hcout hw
      have hfDet1 : fDet w = 1 := by
        have hmat : Matrix.of (liftForms K F L w) = 1 := by
          ext i j; simp [hLw, coordForms_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
        simp [fDet, hmat]
      have hloc_eq : twistedLocalHeight (liftForms K F L) (liftWeights K F c) Q w y =
          ⨆ j : Fin n, normAbs w (y j) := by
        rw [twistedLocalHeight_def]
        congr 1; ext j
        simp [hLw, hcw, coordForms_apply]
      rw [hfDet1, one_mul, hloc_eq, show fB w = 1 from ite_eq_right hw,
        show fQ w = 1 from ite_eq_right hw, mul_one, mul_one]
      exact le_mul_of_one_le_left (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
        (one_le_placeArchFactor h1n w)
  have hfin_det : Function.HasFiniteMulSupport fDet := by
    refine Set.Finite.subset (liftPlaces (E := F) K S).finite_toSet fun w hw ↦ ?_
    by_contra hwS
    have hLw := liftForms_out (E := F) hLout hwS
    have hmat : Matrix.of (liftForms K F L w) = 1 := by
      ext i j; simp [hLw, coordForms_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    simp [Function.mem_mulSupport, fDet, hmat] at hw
  have hfin_y : Function.HasFiniteMulSupport (fun w : Place F ↦ ⨆ j : Fin n, normAbs w (y j)) :=
    hasFiniteMulSupport_iSup_normAbs hy
  have hfin_pa : Function.HasFiniteMulSupport (fun w : Place F ↦ placeArchFactor (n : ℝ) w) :=
    hasFiniteMulSupport_placeArchFactor (n : ℝ)
  have hfin_B : Function.HasFiniteMulSupport fB :=
    Set.Finite.subset (liftPlaces (E := F) K S).finite_toSet fun w hw ↦ by
      by_contra hwS
      exact hw (ite_eq_right hwS)
  have hfin_Q : Function.HasFiniteMulSupport fQ :=
    Set.Finite.subset (liftPlaces (E := F) K S).finite_toSet fun w hw ↦ by
      by_contra hwS
      exact hw (ite_eq_right hwS)
  have hfin_rangeL : (Set.range (liftForms K F L)).Finite := by
    refine (((liftPlaces (E := F) K S).finite_toSet.image (liftForms K F L)).union
      (Set.finite_singleton (fun i : Fin n ↦ Pi.single i (1 : F)))).subset ?_
    rintro _ ⟨w, rfl⟩
    by_cases hw : w ∈ liftPlaces K S
    · exact Or.inl ⟨w, hw, rfl⟩
    · refine Or.inr ?_
      rw [Set.mem_singleton_iff, liftForms_out hLout hw]
      ext i j; exact congrFun (coordForms_apply w i) j
  have hfin_supp_c : Function.HasFiniteSupport (liftWeights K F c) :=
    (liftPlaces (E := F) K S).finite_toSet.subset fun w hw ↦ by
      by_contra hwS; exact hw (liftWeights_out hcout hwS)
  have hfin_th : Function.HasFiniteMulSupport
      (fun w : Place F ↦ twistedLocalHeight (liftForms K F L) (liftWeights K F c) Q w y) :=
    hasFiniteMulSupport_twistedLocalHeight (liftForms_linearIndependent hL)
      hfin_rangeL hfin_supp_c hy
  have hprod_le :
      (∏ᶠ w, fDet w) * (∏ᶠ w, ⨆ j : Fin n, normAbs w (y j)) ≤
        (∏ᶠ w : Place F, placeArchFactor (n : ℝ) w) * (∏ᶠ w, fB w) * (∏ᶠ w, fQ w) *
          twistedHeight (liftForms K F L) (liftWeights K F c) Q y := by
    let fPB : Place F → ℝ := fun w ↦ placeArchFactor (n : ℝ) w * fB w
    have hfin_PB : Function.HasFiniteMulSupport fPB := hfin_pa.mul hfin_B
    let fPBQ : Place F → ℝ := fun w ↦ fPB w * fQ w
    have hfin_PBQ : Function.HasFiniteMulSupport fPBQ := hfin_PB.mul hfin_Q
    rw [twistedHeight_of_ne_zero hy, ← finprod_mul_distrib hfin_det hfin_y,
      ← finprod_mul_distrib hfin_pa hfin_B]
    change _ ≤ ((∏ᶠ w, fPB w) * ∏ᶠ w, fQ w) * _
    rw [← finprod_mul_distrib hfin_PB hfin_Q]
    change _ ≤ (∏ᶠ w, fPBQ w) * _
    rw [← finprod_mul_distrib hfin_PBQ hfin_th]
    exact finprod_le_finprod₀ (hfin_det.mul hfin_y)
      (fun w ↦ mul_nonneg (normAbs_nonneg _ _) (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _))
      (hfin_PBQ.mul hfin_th) hloc
  have hprod_det : ∏ᶠ w, fDet w = deltaL (fun v ↦ Matrix.of (L v)) := by
    rw [finprod_place_eq_finprod_prod_placesAbove (K := K) hfin_det, deltaL_def]
    refine finprod_congr fun v ↦ ?_
    have hterm (w : Place F) (hw : w ∈ placesAbove K F v) :
        fDet w = normAbs v (Matrix.of (L v)).det ^ eExp w := by
      have hv_eq : placeDown K w = v := mem_placesAbove.mp hw
      have hAw : Matrix.of (liftForms K F L w) =
          (algebraMap K F).mapMatrix (Matrix.of (L v)) := by
        ext i j; simp [liftForms_apply, hv_eq]
      rw [show fDet w = normAbs w (Matrix.of (liftForms K F L w)).det from rfl, hAw,
        ← RingHom.map_det, normAbs_algebraMap, hv_eq]
    rw [Finset.prod_congr rfl hterm, ← Real.rpow_sum_of_pos (normAbs_pos v
      (det_of_linearIndependent_rows (hL v))), sum_localDeg_div_finrank_placesAbove K (E := F) v,
      Real.rpow_one]
  have hprod_y : 1 ≤ ∏ᶠ w : Place F, ⨆ j : Fin n, normAbs w (y j) := by
    have heq : (∏ᶠ w : Place F, ⨆ j : Fin n, normAbs w (y j)) =
        twistedHeight (coordForms F n) 0 1 y := by
      rw [twistedHeight_of_ne_zero hy]
      refine finprod_congr fun w ↦ ?_
      rw [twistedLocalHeight_coordForms_zero]
    rw [heq, twistedHeight_coordForms_zero hy]
    exact Real.one_le_rpow (Height.one_le_mulHeight y) (by positivity)
  have hprod_pa : ∏ᶠ w : Place F, placeArchFactor (n : ℝ) w = (n : ℝ) :=
    finprod_placeArchFactor_eq hn_pos
  have hprod_B : ∏ᶠ w, fB w = B ^ S.card := by
    rw [finprod_place_eq_finprod_prod_placesAbove (K := K) hfin_B]
    have hinner (v : Place K) :
        ∏ w ∈ placesAbove K F v, fB w = if v ∈ S then B else 1 := by
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte]
        have hterm (w : Place F) (hw : w ∈ placesAbove K F v) : fB w = B ^ eExp w := by
          have hwS : w ∈ liftPlaces K S := mem_liftPlaces.mpr (by rwa [mem_placesAbove.mp hw])
          dsimp only [fB]; simp only [hwS, ↓reduceIte]
        rw [Finset.prod_congr rfl hterm, ← Real.rpow_sum_of_pos hBpos,
          sum_localDeg_div_finrank_placesAbove K (E := F) v, Real.rpow_one]
      · simp only [hv, ↓reduceIte]
        refine Finset.prod_eq_one fun w hw ↦ ?_
        have hwS : w ∉ liftPlaces K S := fun h ↦
          hv (by rwa [← mem_placesAbove.mp hw, ← mem_liftPlaces])
        dsimp only [fB]; simp only [hwS, ↓reduceIte]
    simp_rw [hinner]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun v hv ↦ by
      by_contra hvS; rw [Finset.mem_coe] at hvS
      exact hv (by simp only [hvS, ↓reduceIte]))]
    have hEqB : (∏ v ∈ S, if v ∈ S then B else 1) = ∏ _v ∈ S, B :=
      Finset.prod_congr rfl fun v hv ↦ by simp only [hv, ↓reduceIte]
    rw [hEqB, Finset.prod_const]
  have hprod_Q : ∏ᶠ w, fQ w ≤ Q ^ C_c := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := liftPlaces K S) (fun w hw ↦ by
      by_contra hwS; rw [Finset.mem_coe] at hwS
      exact hw (by dsimp only [fQ]; simp only [hwS, ↓reduceIte]))]
    have hEqQ : (∏ w ∈ liftPlaces K S, fQ w) =
        ∏ w ∈ liftPlaces K S, Q ^ ∑ i : Fin n, |liftWeights K F c w i| :=
      Finset.prod_congr rfl fun w hw ↦ by dsimp only [fQ]; simp only [hw, ↓reduceIte]
    rw [hEqQ, ← Real.rpow_sum_of_pos hQpos]
    refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
    have habs_eq (w : Place F) (i : Fin n) :
        |liftWeights K F c w i| = liftWeights K F (fun v j ↦ |c v j|) w i := by
      rw [liftWeights_apply, liftWeights_apply, abs_mul, abs_of_nonneg (heExp_nonneg w)]
    simp_rw [habs_eq]
    rw [sum_liftWeights_eq S (fun v j ↦ |c v j|)]
    exact hcabs
  have hdelta_lo := (deltaL_bounds hn hL hLout hLnorm hM hM1).1
  have hB2 : B ^ S.card * B ^ S.card = ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ S.card := by
    rw [← mul_pow]; congr 1; dsimp [B]; ring
  have hcomb : B ^ (-(S.card : ℝ)) ≤
      (n : ℝ) * B ^ S.card * Q ^ C_c *
        twistedHeight (liftForms K F L) (liftWeights K F c) Q y := by
    calc B ^ (-(S.card : ℝ))
        ≤ deltaL (fun v ↦ Matrix.of (L v)) * 1 := by rw [mul_one]; exact hdelta_lo
      _ ≤ (∏ᶠ w, fDet w) * (∏ᶠ w, ⨆ j : Fin n, normAbs w (y j)) := by
          rw [hprod_det]
          exact mul_le_mul_of_nonneg_left hprod_y ((Real.rpow_nonneg hBpos.le _).trans hdelta_lo)
      _ ≤ (∏ᶠ w, placeArchFactor (n : ℝ) w) * (∏ᶠ w, fB w) * (∏ᶠ w, fQ w) *
            twistedHeight (liftForms K F L) (liftWeights K F c) Q y := hprod_le
      _ ≤ (n : ℝ) * B ^ S.card * Q ^ C_c *
            twistedHeight (liftForms K F L) (liftWeights K F c) Q y := by
          rw [hprod_pa, hprod_B]
          gcongr
          exact twistedHeight_nonneg hQpos.le _
  have hden_pos : 0 < (n : ℝ) * ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ S.card * Q ^ C_c := by
    positivity
  rw [inv_le_iff_one_le_mul₀ hden_pos]
  have hBS_pos : 0 < B ^ S.card := pow_pos hBpos _
  have h1 := mul_le_mul_of_nonneg_left hcomb hBS_pos.le
  have h1_lhs : B ^ S.card * B ^ (-(S.card : ℝ)) = 1 := by
    rw [← Real.rpow_natCast B S.card, ← Real.rpow_add hBpos, add_neg_cancel, Real.rpow_zero]
  rw [h1_lhs] at h1
  calc (1 : ℝ) ≤ B ^ S.card * ((n : ℝ) * B ^ S.card * Q ^ C_c *
          twistedHeight (liftForms K F L) (liftWeights K F c) Q y) := h1
    _ = (n : ℝ) * (B ^ S.card * B ^ S.card) * Q ^ C_c *
          twistedHeight (liftForms K F L) (liftWeights K F c) Q y := by ring
    _ = (n : ℝ) * ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ S.card * Q ^ C_c *
          twistedHeight (liftForms K F L) (liftWeights K F c) Q y := by rw [hB2]
    _ = twistedHeight (liftForms K F L) (liftWeights K F c) Q y *
          ((n : ℝ) * ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ S.card * Q ^ C_c) := mul_comm _ _

/-- The twisted subspace determinant of the zero subspace `⊥` is `1`. -/
@[simp]
theorem twistedSubspaceDet_bot {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) (Q : ℝ) :
    twistedSubspaceDet L c Q (⊥ : Submodule K (Fin n → K)) = 1 := by
  let b0 : Module.Basis (Fin 0) K (⊥ : Submodule K (Fin n → K)) :=
    Module.Basis.empty (⊥ : Submodule K (Fin n → K))
  rw [twistedSubspaceDet_eq_of_basis L c Q b0]
  have hloc (v : Place K) :
      localTwistedSubspaceDet L c Q v (fun k ↦ (b0 k : Fin n → K)) = 1 := by
    rw [localTwistedSubspaceDet_def]
    have hval (s : powersetCard (Fin n) 0) :
        normAbs v (plucker (fun (k : Fin 0) i ↦ L v i ⬝ᵥ (b0 k : Fin n → K)) s) *
          Q ^ (-∑ i ∈ s.1, c v i) = 1 := by
      have hs : s.1 = ∅ := Finset.card_eq_zero.mp s.2
      rw [plucker_fin_zero, map_one, one_mul, hs, Finset.sum_empty, neg_zero, Real.rpow_zero]
    simp_rw [hval]
    exact @ciSup_const _ _ _ ⟨⟨∅, Finset.card_empty⟩⟩ (1 : ℝ)
  simp_rw [hloc]
  exact finprod_one

/-- Membership descent along `liftSubmodule`: if `liftVec K E x ∈ liftSubmodule K E W`, then
`x ∈ W`. -/
theorem mem_of_liftVec_mem_liftSubmodule {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n : ℕ} {W : Submodule K (Fin n → K)} {x : Fin n → K}
    (hx : liftVec K E x ∈ liftSubmodule K E W) : x ∈ W := by
  by_contra hxW
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  have hsup : W ⊔ U = ⊤ := hWU.sup_eq_top
  obtain ⟨w, hw, u, hu, hwu⟩ :=
    Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : x ∈ W ⊔ U)
  have hu0 : u ≠ 0 := fun h0 ↦ hxW (by rw [← hwu, h0, add_zero]; exact hw)
  have hlu_W : liftVec K E u ∈ liftSubmodule K E W := by
    have hadd : liftVec K E x = liftVec K E w + liftVec K E u := by
      ext i; simp [liftVec_apply, ← hwu]
    have heq : liftVec K E u = liftVec K E x - liftVec K E w := by rw [hadd, add_sub_cancel_left]
    rw [heq]
    exact Submodule.sub_mem _ hx (mem_liftSubmodule_of_mem hw)
  have hlu_U : liftVec K E u ∈ liftSubmodule K E U := mem_liftSubmodule_of_mem hu
  have htop_E : liftSubmodule K E W ⊔ liftSubmodule K E U = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hsum : y = ∑ i : Fin n, y i • liftVec K E (Pi.single i (1 : K)) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftVec_apply, Pi.single_apply]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨wi, hwi, ui, hui, hwui⟩ := Submodule.mem_sup.mp
      (hsup.symm ▸ Submodule.mem_top : (Pi.single i (1 : K) : Fin n → K) ∈ W ⊔ U)
    have hli : liftVec K E (Pi.single i (1 : K)) = liftVec K E wi + liftVec K E ui := by
      ext j; simp [liftVec_apply, ← hwui]
    rw [hli]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (mem_liftSubmodule_of_mem hwi))
      (Submodule.mem_sup_right (mem_liftSubmodule_of_mem hui))
  have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq
    (liftSubmodule K E W) (liftSubmodule K E U)
  have hdim_K := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [hsup, hWU.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, add_zero] at hdim_K
  rw [htop_E, finrank_top, Module.finrank_fin_fun, finrank_liftSubmodule,
    finrank_liftSubmodule] at hdim_add
  have hinf0 : Module.finrank E ↥(liftSubmodule K E W ⊓ liftSubmodule K E U) = 0 := by omega
  have hinf_bot : liftSubmodule K E W ⊓ liftSubmodule K E U = ⊥ :=
    Submodule.finrank_eq_zero.mp hinf0
  have hlu0 : liftVec K E u = 0 :=
    (Submodule.mem_bot E).mp (hinf_bot ▸ Submodule.mem_inf.mpr ⟨hlu_W, hlu_U⟩)
  exact hu0 ((liftVec_eq_zero_iff u).mp hlu0)

/-- Existence of a `K`-basis adapted to any finite monotone chain of `K`-subspaces of `W ≤ K^N`. -/
private theorem exists_flag_adapted_basis_aux {K : Type*} [Field K] {N : ℕ} :
    ∀ (m : ℕ) (W : Submodule K (Fin N → K)) (cuts : Finset ℕ),
      cuts.card ≤ m →
      ∀ (hcuts_le : ∀ d ∈ cuts, d ≤ Module.finrank K W)
        (U : ∀ d, d ∈ cuts → Submodule K (Fin N → K)),
        (∀ d (hd : d ∈ cuts), U d hd ≤ W) →
        (∀ d (hd : d ∈ cuts), Module.finrank K (U d hd) = d) →
        (∀ d₁ d₂ (h₁ : d₁ ∈ cuts) (h₂ : d₂ ∈ cuts), d₁ ≤ d₂ → U d₁ h₁ ≤ U d₂ h₂) →
        ∃ e : Fin (Module.finrank K W) → Fin N → K,
          LinearIndependent K e ∧
          Submodule.span K (Set.range e) = W ∧
          ∀ d (hd : d ∈ cuts),
            Submodule.span K (Set.range fun i : Fin d ↦
              e ⟨i.1, by have := hcuts_le d hd; omega⟩) =
              U d hd := by
  classical
  intro m
  induction m with
  | zero =>
    intro W cuts hcard _ _ _ _ _
    have hce : cuts = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    let b := Module.finBasis K W
    refine ⟨fun i ↦ (b i : Fin N → K), b.linearIndependent_coe_basis, ?_,
      fun d hd ↦ (by rw [hce] at hd; exact (Finset.notMem_empty d hd).elim)⟩
    refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).2)) ?_
    intro x hx
    have hsum := congrArg (fun v : W ↦ (v : Fin N → K)) (b.sum_repr ⟨x, hx⟩).symm
    rw [Submodule.coe_sum] at hsum; dsimp only at hsum; rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  | succ m ih =>
    intro W cuts hcard hcuts_le U hU_le hU_rank hU_mono
    rcases cuts.eq_empty_or_nonempty with rfl | hne
    · exact ih W ∅ (by simp) hcuts_le U hU_le hU_rank hU_mono
    · set d := cuts.max' hne
      have hd : d ∈ cuts := Finset.max'_mem cuts hne
      set cuts' := cuts.erase d
      have hcard' : cuts'.card ≤ m := by
        have h1 : cuts'.card = cuts.card - 1 := Finset.card_erase_of_mem hd
        omega
      have hcuts'_le : ∀ d' ∈ cuts', d' ≤ Module.finrank K (U d hd) := by
        intro d' hd'
        rw [hU_rank d hd]
        exact Finset.le_max' cuts d' (Finset.mem_of_mem_erase hd')
      let U' : ∀ d', d' ∈ cuts' → Submodule K (Fin N → K) :=
        fun d' hd' ↦ U d' (Finset.mem_of_mem_erase hd')
      have hU'_le : ∀ d' (hd' : d' ∈ cuts'), U' d' hd' ≤ U d hd := fun d' hd' ↦
        hU_mono d' d (Finset.mem_of_mem_erase hd') hd
          (Finset.le_max' cuts d' (Finset.mem_of_mem_erase hd'))
      obtain ⟨e₁, he₁_li, he₁_span, he₁_cuts⟩ :=
        ih (U d hd) cuts' hcard' hcuts'_le U' hU'_le
          (fun d' hd' ↦ hU_rank d' (Finset.mem_of_mem_erase hd'))
          (fun d₁ d₂ h₁ h₂ hle ↦
            hU_mono d₁ d₂ (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂) hle)
      let Ud_sub : Submodule K W := (U d hd).comap W.subtype
      obtain ⟨C_sub, hcompl⟩ := Submodule.exists_isCompl Ud_sub
      let C : Submodule K (Fin N → K) := C_sub.map W.subtype
      have hC_le : C ≤ W := by rintro _ ⟨v, _, rfl⟩; exact v.2
      have hinf_bot : U d hd ⊓ C = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        have hmem_sub : (⟨x, hU_le d hd hx.1⟩ : W) ∈ Ud_sub ⊓ C_sub := by
          refine ⟨hx.1, ?_⟩
          obtain ⟨v, hv, hvx⟩ := hx.2
          have : v = ⟨x, hU_le d hd hx.1⟩ := Subtype.ext hvx
          rwa [← this]
        have h0 : (⟨x, hU_le d hd hx.1⟩ : W) = 0 :=
          (Submodule.mem_bot K).mp (hcompl.inf_eq_bot ▸ hmem_sub)
        exact congrArg Subtype.val h0
      have hsup_W : U d hd ⊔ C = W := by
        refine le_antisymm (sup_le (hU_le d hd) hC_le) fun x hx ↦ ?_
        obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.mp
          (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : (⟨x, hx⟩ : W) ∈ Ud_sub ⊔ C_sub)
        have hx_eq : x = (u : Fin N → K) + (c : Fin N → K) := (congrArg Subtype.val huc).symm
        rw [hx_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hu)
          (Submodule.mem_sup_right ⟨c, hc, rfl⟩)
      let dW : ℕ := Module.finrank K (U d hd)
      have hdim_sum : dW + Module.finrank K C = Module.finrank K W := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq (U d hd) C
        rw [hsup_W, hinf_bot, finrank_bot, add_zero] at h
        exact h.symm
      let bC := Module.finBasis K C
      let e : Fin (Module.finrank K W) → Fin N → K := fun i ↦
        if h : i.1 < dW then e₁ ⟨i.1, h⟩
        else (bC ⟨i.1 - dW, by omega⟩ : Fin N → K)
      have he_li : LinearIndependent K e := by
        refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
        have hsplit : ∑ i : Fin (Module.finrank K W), g i • e i =
            (∑ j : Fin dW, g ⟨j.1, by omega⟩ • e₁ j) +
            (∑ k : Fin (Module.finrank K C),
              g ⟨dW + k.1, by omega⟩ • (bC k : Fin N → K)) := by
          have hfin : (Finset.univ : Finset (Fin (Module.finrank K W))) =
              (Finset.univ.filter fun i : Fin (Module.finrank K W) ↦ i.1 < dW) ∪
              (Finset.univ.filter fun i : Fin (Module.finrank K W) ↦ ¬ i.1 < dW) :=
            (Finset.filter_union_filter_not_eq _ _).symm
          rw [hfin, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
          congr 1
          · refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin dW))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              fun i hi ↦ ?_
            have hi' : i.1 < dW := (Finset.mem_filter.mp hi).2
            simp [e, hi']
          · refine Finset.sum_bij
              (fun i hi ↦ (⟨i.1 - dW, by have := (Finset.mem_filter.mp hi).2; omega⟩ :
                Fin (Module.finrank K C)))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b hb h ↦ by
                have ha' := (Finset.mem_filter.mp ha).2
                have hb' := (Finset.mem_filter.mp hb).2
                have hv : a.1 - dW = b.1 - dW := by simpa using congrArg Fin.val h
                exact Fin.ext (by omega))
              (fun k _ ↦ ⟨⟨dW + k.1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dW]⟩, Fin.ext (by simp)⟩)
              fun i hi ↦ ?_
            have hi' : ¬ i.1 < dW := (Finset.mem_filter.mp hi).2
            have heq : (⟨dW + (i.1 - dW), by omega⟩ : Fin (Module.finrank K W)) = i :=
              Fin.ext (Nat.add_sub_of_le (not_lt.mp hi'))
            rw [heq]; simp [e, hi']
        rw [hsplit] at hg
        have h1_mem : ∑ j : Fin dW, g ⟨j.1, by omega⟩ • e₁ j ∈ U d hd := by
          rw [← he₁_span]
          exact Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have h2_mem : ∑ k : Fin (Module.finrank K C),
            g ⟨dW + k.1, by omega⟩ • (bC k : Fin N → K) ∈ C :=
          Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (bC k).2
        have h1_zero : ∑ j : Fin dW, g ⟨j.1, by omega⟩ • e₁ j = 0 := by
          have hmem : ∑ j : Fin dW, g ⟨j.1, by omega⟩ • e₁ j ∈ U d hd ⊓ C := by
            refine ⟨h1_mem, ?_⟩
            have heq := eq_neg_of_add_eq_zero_left hg
            rw [heq]; exact C.neg_mem h2_mem
          exact (Submodule.mem_bot K).mp (hinf_bot ▸ hmem)
        have h2_zero : ∑ k : Fin (Module.finrank K C),
            g ⟨dW + k.1, by omega⟩ • (bC k : Fin N → K) = 0 := by
          rw [h1_zero, zero_add] at hg; exact hg
        have hg1 := Fintype.linearIndependent_iff.mp he₁_li _ h1_zero
        have hg2 := Fintype.linearIndependent_iff.mp bC.linearIndependent_coe_basis _ h2_zero
        intro i
        by_cases hi : i.1 < dW
        · exact hg1 ⟨i.1, hi⟩
        · have heq : (⟨dW + (i.1 - dW), by omega⟩ : Fin (Module.finrank K W)) = i :=
            Fin.ext (Nat.add_sub_of_le (not_lt.mp hi))
          simpa [heq] using hg2 ⟨i.1 - dW, by omega⟩
      have he_span : Submodule.span K (Set.range e) = W := by
        refine le_antisymm (Submodule.span_le.mpr ?_) ?_
        · rintro _ ⟨i, rfl⟩
          dsimp only [e]
          split_ifs with hi
          · have hmem : e₁ ⟨i.1, hi⟩ ∈ Submodule.span K (Set.range e₁) :=
              Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩
            rw [he₁_span] at hmem
            exact hU_le d hd hmem
          · exact hC_le (bC _).2
        · have hsubU : U d hd ≤ Submodule.span K (Set.range e) := by
            rw [← he₁_span, Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            refine Submodule.subset_span ⟨⟨j.1, by omega⟩, ?_⟩
            have hjW : j.1 < dW := j.2
            dsimp only [e]; split_ifs; rfl
          have hsubC : C ≤ Submodule.span K (Set.range e) := by
            intro x hx
            have hsum := congrArg (fun v : C ↦ (v : Fin N → K)) (bC.sum_repr ⟨x, hx⟩).symm
            rw [Submodule.coe_sum] at hsum; dsimp only at hsum; rw [hsum]
            refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
            refine Submodule.subset_span ⟨⟨dW + k.1, by omega⟩, ?_⟩
            simp [e]
          have hsup_le : U d hd ⊔ C ≤ Submodule.span K (Set.range e) := sup_le hsubU hsubC
          rwa [hsup_W] at hsup_le
      refine ⟨e, he_li, he_span, fun d' hd' ↦ ?_⟩
      by_cases hdd' : d' = d
      · subst hdd'
        rw [← he₁_span]
        congr 1; ext x; constructor
        · rintro ⟨i, rfl⟩
          have hi : i.1 < dW := by have := hU_rank d hd; have := i.2; omega
          exact ⟨⟨i.1, hi⟩, by dsimp only [e]; split_ifs; rfl⟩
        · rintro ⟨i, rfl⟩
          have hi : i.1 < d := by have := hU_rank d hd; have := i.2; omega
          have hiW : i.1 < dW := i.2
          exact ⟨⟨i.1, hi⟩, by dsimp only [e]; split_ifs; rfl⟩
      · have hd'_mem : d' ∈ cuts' := Finset.mem_erase.mpr ⟨hdd', hd'⟩
        have hEq_U : U' d' hd'_mem = U d' hd' := rfl
        rw [← hEq_U, ← he₁_cuts d' hd'_mem]
        congr 1; ext x; constructor
        · rintro ⟨i, rfl⟩
          have hi : i.1 < dW := by
            have := hcuts'_le d' hd'_mem; omega
          exact ⟨i, by simp [e, hi]⟩
        · rintro ⟨i, rfl⟩
          have hi : i.1 < dW := by
            have := hcuts'_le d' hd'_mem; omega
          exact ⟨i, by simp [e, hi]⟩

/-- Existence of a `K`-basis of `K^N` adapted to any finite monotone chain of `K`-subspaces. -/
theorem exists_flag_adapted_basis {K : Type*} [Field K] {N : ℕ}
    (cuts : Finset ℕ) (hcuts_le : ∀ d ∈ cuts, d ≤ N)
    (U : ∀ d, d ∈ cuts → Submodule K (Fin N → K))
    (hU_rank : ∀ d (hd : d ∈ cuts), Module.finrank K (U d hd) = d)
    (hU_mono : ∀ d₁ d₂ (h₁ : d₁ ∈ cuts) (h₂ : d₂ ∈ cuts), d₁ ≤ d₂ → U d₁ h₁ ≤ U d₂ h₂) :
    ∃ e : Fin N → Fin N → K, LinearIndependent K e ∧
      ∀ d (hd : d ∈ cuts),
        Submodule.span K (Set.range fun i : Fin d ↦ e ⟨i.1, by have := hcuts_le d hd; omega⟩) =
          U d hd := by
  have htop : Module.finrank K (⊤ : Submodule K (Fin N → K)) = N := by
    rw [finrank_top, Module.finrank_fin_fun]
  obtain ⟨e₀, he₀_li, _, he₀_cuts⟩ := exists_flag_adapted_basis_aux cuts.card ⊤ cuts le_rfl
    (fun d hd ↦ by rw [htop]; exact hcuts_le d hd) U (fun _ _ ↦ le_top) hU_rank hU_mono
  let e : Fin N → Fin N → K := fun i ↦ e₀ ⟨i.1, by omega⟩
  refine ⟨e, he₀_li.comp (fun i : Fin N ↦ (⟨i.1, by omega⟩ : Fin _))
    (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)), fun d hd ↦ ?_⟩
  exact he₀_cuts d hd

/-- Upper bound on the Arakelov logarithmic height of a hyperplane `ker (dotForm M_hyp)` in terms
of the absolute logarithmic height of `M_hyp`. -/
theorem subspaceLogHeight_ker_dotForm_le {K : Type*} [Field K] [NumberField K] {N : ℕ}
    {M_hyp : Fin N → K} (hM : M_hyp ≠ 0) :
    (LinearMap.ker (dotForm M_hyp)).subspaceLogHeight ≤
      Real.log N / 2 + Height.logHeight M_hyp / Module.finrank ℚ K := by
  have hker : LinearMap.ker (dotForm M_hyp) = (K ∙ M_hyp).euclideanDual := by
    ext y; rw [LinearMap.mem_ker, dotForm_apply, Submodule.mem_euclideanDual_span]
    simp [dotProduct_comm]
  rw [hker, Submodule.subspaceLogHeight_euclideanDual]
  have hle := Submodule.subspaceLogHeight_le_log_choose_div_two_add_relativeSubspaceLogHeight_div
    (K ∙ M_hyp)
  rwa [Submodule.relativeSubspaceLogHeight_span_singleton, finrank_span_singleton hM,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.choose_one_right] at hle

/-- The exterior hyperplane `H` associated to a `p'`-dimensional subspace `V ≤ K^n` uniquely
characterizes membership in `V` over `K` (independent of any Galois extension `G` or basis `v`). -/
theorem wedgeHyperplane_determines_subspace {K G : Type*} [Field K] [Field G] [Algebra K G]
    {n p' q : ℕ} (hpq : p' + q = n)
    {v : Fin n → Fin n → G} (hv : LinearIndependent G v)
    {V : Submodule K (Fin n → K)} {H : Submodule K (Fin (extDim n q) → K)}
    (hV : liftSubmodule K G V =
      Submodule.span G (Set.range fun i : Fin p' ↦ v ⟨i.1, by omega⟩))
    (hH : liftSubmodule K G H =
      Submodule.span G ((fun a : Fin (extDim n q) ↦
        extPlucker (fun r : Fin q ↦ v (extIdx n q a r))) ''
        {a : Fin (extDim n q) | ∃ r : Fin q, (extIdx n q a r).1 < p'})) :
    ∀ u : Fin n → K, u ∈ V ↔
      ∀ (ω : Fin q → Fin n → K) (b : Fin q), ω b = u → extPlucker ω ∈ H := by
  have hpq' : p' + q = Fintype.card (Fin n) := by simpa using hpq
  let eCard : Fin (Fintype.card (Fin n)) ≃o Fin n := Fin.castOrderIso (Fintype.card_fin n)
  let v' : Fin (Fintype.card (Fin n)) → Fin n → G := v ∘ eCard
  have hv' : LinearIndependent G v' := hv.comp eCard eCard.injective
  let e_ext : (Fin (extDim n q) → G) ≃ₗ[G] (powersetCard (Fin n) q → G) :=
    LinearEquiv.funCongrLeft G G (extEquiv n q)
  have he_ext_plucker (ω : Fin q → Fin n → G) : e_ext (extPlucker ω) = plucker ω := by
    ext s
    change extPlucker ω (extEquiv n q s) = plucker ω s
    rw [extPlucker_apply, plucker_apply]
    congr 1; ext r j; simp only [Matrix.of_apply]; rw [extIdx_eq, Equiv.symm_apply_apply]
  have hwedge_eq : wedgeSpan p' q v = wedgeSpan p' q v' := by
    refine le_antisymm (wedgeSpan_le_iff.mpr fun J ⟨j, hjJ, hjp⟩ ↦ ?_)
      (wedgeSpan_le_iff.mpr fun J ⟨j, hjJ, hjp⟩ ↦ ?_)
    · let J' : powersetCard (Fin (Fintype.card (Fin n))) q :=
        ofFinEmbEquiv ((ofFinEmbEquiv.symm J).trans eCard.symm.toOrderEmbedding)
      have hJ' : ofFinEmbEquiv.symm J' =
          (ofFinEmbEquiv.symm J).trans eCard.symm.toOrderEmbedding := Equiv.symm_apply_apply _ _
      have heq : v ∘ ofFinEmbEquiv.symm J = v' ∘ ofFinEmbEquiv.symm J' := by
        ext r l; simp [v', hJ']
      obtain ⟨r, hr⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem J j).mpr hjJ
      have hmem : eCard.symm j ∈ J' :=
        (mem_range_ofFinEmbEquiv_symm_iff_mem J' (eCard.symm j)).mp ⟨r, by simp [hJ', hr]⟩
      rw [heq]
      exact plucker_comp_mem_wedgeSpan v' ⟨eCard.symm j, hmem, by simpa [eCard] using hjp⟩
    · let J' : powersetCard (Fin n) q :=
        ofFinEmbEquiv ((ofFinEmbEquiv.symm J).trans eCard.toOrderEmbedding)
      have hJ' : ofFinEmbEquiv.symm J' =
          (ofFinEmbEquiv.symm J).trans eCard.toOrderEmbedding := Equiv.symm_apply_apply _ _
      have heq : v' ∘ ofFinEmbEquiv.symm J = v ∘ ofFinEmbEquiv.symm J' := by
        ext r l; simp [v', hJ']
      obtain ⟨r, hr⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem J j).mpr hjJ
      have hmem : eCard j ∈ J' :=
        (mem_range_ofFinEmbEquiv_symm_iff_mem J' (eCard j)).mp ⟨r, by simp [hJ', hr]⟩
      rw [heq]
      exact plucker_comp_mem_wedgeSpan v ⟨eCard j, hmem, by simpa [eCard] using hjp⟩
  have hH_wedge : (liftSubmodule K G H).map e_ext.toLinearMap = wedgeSpan p' q v' := by
    rw [← hwedge_eq, hH, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (wedgeSpan_le_iff.mpr ?_)
    · rintro _ ⟨_, ⟨a, ⟨r, hr⟩, rfl⟩, rfl⟩
      have heq : e_ext.toLinearMap (extPlucker (fun s : Fin q ↦ v (extIdx n q a s))) =
          plucker (v ∘ ofFinEmbEquiv.symm ((extEquiv n q).symm a)) := by
        change e_ext (extPlucker (fun s : Fin q ↦ v (extIdx n q a s))) = _
        rw [he_ext_plucker]
        congr 1; ext s j; rw [extIdx_eq]; rfl
      rw [SetLike.mem_coe, heq]
      exact plucker_comp_mem_wedgeSpan v ⟨extIdx n q a r, extIdx_mem n q a r, hr⟩
    · intro J ⟨j, hjJ, hjp⟩
      obtain ⟨r, hr⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem J j).mpr hjJ
      refine Submodule.subset_span
        ⟨extPlucker (fun s : Fin q ↦ v (extIdx n q (extEquiv n q J) s)),
        ⟨extEquiv n q J, ⟨r, by simpa [extIdx_eq, hr] using hjp⟩, rfl⟩, ?_⟩
      change e_ext (extPlucker (fun s : Fin q ↦ v (extIdx n q (extEquiv n q J) s))) = _
      rw [he_ext_plucker]
      congr 1; ext s l; simp [extIdx_eq]
  have hV_span : liftSubmodule K G V =
      Submodule.span G (v' '' {j : Fin (Fintype.card (Fin n)) | (j : ℕ) < p'}) := by
    rw [hV]
    congr 1; ext z; constructor
    · rintro ⟨i, rfl⟩
      refine ⟨eCard.symm ⟨i.1, by omega⟩, by simp [eCard], ?_⟩
      simp [v']
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨(eCard j).1, by simpa [eCard] using hj⟩, ?_⟩
      exact congrArg v (Fin.ext (by simp [eCard]))
  intro u
  constructor
  · intro hu ω b hb
    refine mem_of_liftVec_mem_liftSubmodule (K := K) (E := G) ?_
    have hmem_V : liftVec K G u ∈
        Submodule.span G (v' '' {j : Fin (Fintype.card (Fin n)) | (j : ℕ) < p'}) := by
      rw [← hV_span]; exact mem_liftSubmodule_of_mem hu
    have hmem_w : plucker (fun r ↦ liftVec K G (ω r)) ∈ wedgeSpan p' q v' :=
      (mem_span_iff_forall_plucker_mem_wedgeSpan hv' hpq' (liftVec K G u)).mp hmem_V
        (fun r ↦ liftVec K G (ω r)) b (by rw [hb])
    rw [← hH_wedge] at hmem_w
    obtain ⟨z, hzH, hzeq⟩ := hmem_w
    have hpl_eq : liftVec K G (extPlucker ω) = z := by
      apply e_ext.injective
      have h1 : liftVec K G (extPlucker ω) = extPlucker (fun r ↦ liftVec K G (ω r)) := by
        ext a; rw [liftVec_apply, ← extPlucker_map (algebraMap K G)]; rfl
      rw [h1, he_ext_plucker]; exact hzeq.symm
    rwa [hpl_eq]
  · intro hpl
    refine mem_of_liftVec_mem_liftSubmodule (K := K) (E := G) ?_
    rw [hV_span, mem_span_iff_forall_plucker_mem_wedgeSpan hv' hpq']
    intro ωG b hb
    obtain ⟨f, hf⟩ := hv'.exists_dual_forall_apply_eq_ite
    rw [wedgeSpan_eq_ker hf hpq', LinearMap.mem_ker]
    have hK_van (l : Fin q → Fin n) :
        TauCeti.wedgeForms f q (topBlock hpq')
          (plucker (fun r : Fin q ↦ if r = b then liftVec K G u
            else liftVec K G (Pi.single (l r) (1 : K)))) = 0 := by
      let ωK : Fin q → Fin n → K := fun r ↦ if r = b then u else Pi.single (l r) (1 : K)
      have hmemH : extPlucker ωK ∈ H := hpl ωK b (by simp [ωK])
      have hmemG : liftVec K G (extPlucker ωK) ∈ liftSubmodule K G H :=
        mem_liftSubmodule_of_mem hmemH
      have hmemW : e_ext (liftVec K G (extPlucker ωK)) ∈ wedgeSpan p' q v' := by
        rw [← hH_wedge]; exact ⟨_, hmemG, rfl⟩
      have h1 : liftVec K G (extPlucker ωK) =
          extPlucker (fun r ↦ if r = b then liftVec K G u
            else liftVec K G (Pi.single (l r) (1 : K))) := by
        ext a
        rw [liftVec_apply, ← extPlucker_map (algebraMap K G)]
        congr 1; ext r j; dsimp [ωK]; split_ifs <;> rfl
      rw [h1, he_ext_plucker, wedgeSpan_eq_ker hf hpq', LinearMap.mem_ker] at hmemW
      exact hmemW
    rw [wedgeForms_plucker]
    set t := ofFinEmbEquiv.symm (topBlock hpq')
    have hexpand : ∀ (s : Finset (Fin q)) (ω : Fin q → Fin n → G),
        (∀ r ∉ s, r = b ∨ ∃ j : Fin n, ω r = liftVec K G (Pi.single j (1 : K))) →
        (∀ r, r = b → ω r = liftVec K G u) →
        (Matrix.of fun a r ↦ f (t a) (ω r)).det = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro ω hω hbω
        choose jfun hjfun using fun r (hr : r ≠ b) ↦
          (hω r (Finset.notMem_empty r)).resolve_left hr
        let l : Fin q → Fin n := fun r ↦ if hr : r = b then ⟨0, by omega⟩ else jfun r hr
        have hω_eq : ω = fun r ↦ if r = b then liftVec K G u
            else liftVec K G (Pi.single (l r) (1 : K)) := by
          ext r j
          by_cases hr : r = b
          · rw [hbω r hr]; simp [hr]
          · simp [hr, l, hjfun r hr]
        rw [hω_eq, ← wedgeForms_plucker]
        exact hK_van l
      | insert r₀ s hr₀ ih =>
        intro ω hω hbω
        by_cases hrb : r₀ = b
        · refine ih ω (fun r hr ↦ ?_) hbω
          by_cases hrr₀ : r = r₀
          · exact Or.inl (hrr₀.trans hrb)
          · exact hω r (fun hm ↦ (Finset.mem_insert.mp hm).elim hrr₀ hr)
        · have hdecom : ω r₀ = ∑ j : Fin n, ω r₀ j • liftVec K G (Pi.single j (1 : K)) := by
            ext k
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftVec_apply, Pi.single_apply]
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
              (fun h ↦ (h (Finset.mem_univ k)).elim)]
            simp
          have hmat_col : (Matrix.of fun a r ↦ f (t a) (ω r)) =
              (Matrix.of fun a r ↦ f (t a) (ω r)).updateCol r₀
                (∑ j : Fin n,
                  ω r₀ j • fun a ↦ f (t a) (liftVec K G (Pi.single j (1 : K)))) := by
            ext a r
            by_cases hrr₀ : r = r₀
            · subst hrr₀
              simp only [Matrix.updateCol_self, Finset.sum_apply, Pi.smul_apply, Matrix.of_apply]
              conv_lhs => rw [hdecom, map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
            · simp [Matrix.updateCol_ne hrr₀]
          rw [hmat_col]
          have hdet_sum :
              ((Matrix.of fun a r ↦ f (t a) (ω r)).updateCol r₀
                (∑ j : Fin n,
                  ω r₀ j • fun a ↦ f (t a) (liftVec K G (Pi.single j (1 : K))))).det =
              ∑ j : Fin n, ω r₀ j *
                ((Matrix.of fun a r ↦ f (t a) (ω r)).updateCol r₀
                  (fun a ↦ f (t a) (liftVec K G (Pi.single j (1 : K))))).det := by
            have htr (vcol : Fin q → G) :
                ((Matrix.of fun a r ↦ f (t a) (ω r)).updateCol r₀ vcol)ᵀ =
                  (Matrix.of fun a r ↦ f (t a) (ω r))ᵀ.updateRow r₀ vcol := by
              ext i j; by_cases h : i = r₀ <;> simp [h]
            rw [← Matrix.det_transpose, htr]
            have hlin (T : Finset (Fin n)) (g : Fin n → Fin q → G) :
                ((Matrix.of fun a r ↦ f (t a) (ω r))ᵀ.updateRow r₀ (∑ j ∈ T, g j)).det =
                  ∑ j ∈ T, ((Matrix.of fun a r ↦ f (t a) (ω r))ᵀ.updateRow r₀ (g j)).det := by
              induction T using Finset.induction_on with
              | empty =>
                rw [Finset.sum_empty, Finset.sum_empty]
                exact Matrix.det_eq_zero_of_row_eq_zero r₀ (fun _ ↦ by simp)
              | insert j T hj ihT =>
                rw [Finset.sum_insert hj, Matrix.det_updateRow_add, ihT, Finset.sum_insert hj]
            rw [hlin Finset.univ
              (fun j ↦ ω r₀ j • fun a ↦ f (t a) (liftVec K G (Pi.single j (1 : K))))]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.det_updateRow_smul, ← htr, Matrix.det_transpose]
          rw [hdet_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have h0 : ((Matrix.of fun a r ↦ f (t a) (ω r)).updateCol r₀
              (fun a ↦ f (t a) (liftVec K G (Pi.single j (1 : K))))).det = 0 := by
            have heq : (Matrix.of fun a r ↦ f (t a) (ω r)).updateCol r₀
                (fun a ↦ f (t a) (liftVec K G (Pi.single j (1 : K)))) =
                Matrix.of fun a r ↦ f (t a)
                  (Function.update ω r₀ (liftVec K G (Pi.single j (1 : K))) r) := by
              ext a r
              by_cases hrr₀ : r = r₀ <;> simp [hrr₀]
            rw [heq]
            refine ih (Function.update ω r₀ (liftVec K G (Pi.single j (1 : K)))) (fun r hr ↦ ?_)
              (fun r hr ↦ by
                rw [Function.update_of_ne (hr.symm ▸ Ne.symm hrb)]; exact hbω r hr)
            by_cases hrr₀ : r = r₀
            · exact Or.inr ⟨j, by simp [hrr₀]⟩
            · simpa [Function.update_of_ne hrr₀] using
                hω r (fun hm ↦ (Finset.mem_insert.mp hm).elim hrr₀ hr)
          rw [h0, mul_zero]
    exact hexpand Finset.univ ωG (fun r hr ↦ (hr (Finset.mem_univ r)).elim)
      (fun r hr ↦ by rw [hr, hb])

end NumberField

end
