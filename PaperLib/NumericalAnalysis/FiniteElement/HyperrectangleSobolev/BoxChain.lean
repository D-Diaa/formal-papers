module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation

import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Chained Hyperrectangle Polynomial Approximation and Enlargement Estimates

Develops scale-invariant `L^2` polynomial norm-enlargement inequalities on axis-aligned open
hyperrectangles, chains of aspect-ratio-bounded overlapping hyperrectangles inside general open
domains, and single-polynomial coordinate-degree Sobolev approximation estimates propagated along
bounded-length hyperrectangle chains, together with non-convex L-shaped and disconnected-domain
sharpness witnesses.

## Main declarations
- `FiniteElement.exists_poly_l2_enlarge_unit_cube`, `FiniteElement.exists_poly_l2_enlarge_const`
- `FiniteElement.IsBoundedBoxChain`, `FiniteElement.isBoundedBoxChain_def`,
  `FiniteElement.isBoundedBoxChain_iff`
- `FiniteElement.exists_chained_box_coordPoly_approx_const`
- `FiniteElement.exists_l_shaped_box_chain_witness`,
  `FiniteElement.exists_disconnected_two_boxes_no_const_approx`
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff

namespace FiniteElement

section Enlargement

variable {n : ℕ}

private theorem restrictL_polyToWkp {U₁ U₂ : Opens (EuclideanSpace ℝ (Fin n))} (hU : U₁ ≤ U₂)
    (hUb₁ : Bornology.IsBounded (U₁ : Set (EuclideanSpace ℝ (Fin n))))
    (hUb₂ : Bornology.IsBounded (U₂ : Set (EuclideanSpace ℝ (Fin n))))
    (m : ℕ) {p : Fin n → ℕ} (q : coordPolySubmodule p) :
    TauCeti.Wkp.restrictL hU m (polyToWkp U₂ hUb₂ m q) = polyToWkp U₁ hUb₁ m q :=
  TauCeti.Wkp.restrictL_eq_of_value_ae_eq_restrict hU m (value_polyToWkp_ae U₂ hUb₂ m q)
    (value_polyToWkp_ae U₁ hUb₁ m q)

private theorem sobolevSeminorm_polyToWkp_zero_eq (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    {p : Fin n → ℕ} (q : coordPolySubmodule p) :
    sobolevSeminorm U 0 m (Nat.zero_le m) (polyToWkp U hUb m q) =
      sobolevSeminorm U 0 0 le_rfl (polyToWkp U hUb 0 q) := by
  rw [sobolevSeminorm_zero_order, sobolevSeminorm_zero_order]
  exact congrArg norm
    (Lp.ext ((value_polyToWkp_ae U hUb m q).trans (value_polyToWkp_ae U hUb 0 q).symm))

private theorem polyToWkp_sub (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    {p : Fin n → ℕ} (q₁ q₂ : coordPolySubmodule p) :
    polyToWkp U hUb m (q₁ - q₂) = polyToWkp U hUb m q₁ - polyToWkp U hUb m q₂ := by
  simpa only [← polyToWkpLM_apply] using map_sub (polyToWkpLM U hUb m p) q₁ q₂

private theorem hasBoundedAspectRatio_of_lt {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    HasBoundedAspectRatio a b (1 + ∑ j : Fin n, boxMeshSize a b / (b j - a j)) := by
  have hnn : ∀ j : Fin n, 0 ≤ boxMeshSize a b / (b j - a j) := fun j ↦
    div_nonneg (boxMeshSize_nonneg fun k ↦ (hab k).le) (sub_pos.mpr (hab j)).le
  rw [hasBoundedAspectRatio_iff]
  refine ⟨by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hnn j], hab, fun i ↦ ?_⟩
  have hle : boxMeshSize a b / (b i - a i) ≤ 1 + ∑ j : Fin n, boxMeshSize a b / (b j - a j) := by
    linarith [Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)]
  exact (div_le_iff₀ (sub_pos.mpr (hab i))).mp hle

private theorem polyToWkp_pullback_openBox_l2 (hn : 0 < n) {a b : Fin n → ℝ} {γ : ℝ}
    (hγ : HasBoundedAspectRatio a b γ) {p : Fin n → ℕ} (q : coordPolySubmodule p) :
    sobolevSeminorm (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) 0 0 le_rfl
        (polyToWkp (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) (isBounded_openBox 0 1) 0
          ⟨fun x ↦ q.1 (boxAffineMap a b x), comp_boxAffineMap_mem_coordPolySubmodule a b q.2⟩) ≤
      (∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2) *
        sobolevSeminorm (openBox a b) 0 0 le_rfl
          (polyToWkp (openBox a b) (isBounded_openBox a b) 0 q) ∧
    sobolevSeminorm (openBox a b) 0 0 le_rfl
        (polyToWkp (openBox a b) (isBounded_openBox a b) 0 q) ≤
      (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
        sobolevSeminorm (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) 0 0 le_rfl
          (polyToWkp (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) (isBounded_openBox 0 1) 0
            ⟨fun x ↦ q.1 (boxAffineMap a b x),
              comp_boxAffineMap_mem_coordPolySubmodule a b q.2⟩) := by
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  let Q := openBox a b
  have hab : ∀ i, a i < b i := (hasBoundedAspectRatio_iff.mp hγ).2.1
  let u := polyToWkp Q (isBounded_openBox a b) 0 q
  obtain ⟨w, hw_ae, hfwd, hrev⟩ := exists_pullback_openBox hn hγ 0 u
  let qhat : coordPolySubmodule p :=
    ⟨fun x ↦ q.1 (boxAffineMap a b x), comp_boxAffineMap_mem_coordPolySubmodule a b q.2⟩
  have hfun : ∀ x, boxLinearEquiv hab x + WithLp.toLp 2 a = boxAffineMap a b x := fun x ↦
    (boxAffineMap_eq_boxLinearEquiv_add hab x).symm
  have hUV : (Q₀ : Set _) = (fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a) ⁻¹' (Q : Set _) := by
    rw [show (fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a) = boxAffineMap a b from funext hfun,
      preimage_boxAffineMap_openBox hab]
  have hqmp := qmp_affine_restrict (boxLinearEquiv hab) (WithLp.toLp 2 a) hUV
  have hw_eq : w = polyToWkp Q₀ (isBounded_openBox 0 1) 0 qhat := by
    apply TauCeti.Wkp.ext 0; apply Lp.ext
    have hqmp' : (fun x ↦ TauCeti.Wkp.value 0 u (boxAffineMap a b x)) =ᵐ[
        volume.restrict (Q₀ : Set _)] qhat.1 :=
      (hqmp.ae (value_polyToWkp_ae Q (isBounded_openBox a b) 0 q)).mono fun x hx ↦ by
        change TauCeti.Wkp.value 0 u (boxAffineMap a b x) = q.1 (boxAffineMap a b x)
        rw [← hfun x]; exact hx
    exact hw_ae.trans (hqmp'.trans (value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) 0 qhat).symm)
  rw [hw_eq] at hfwd hrev
  exact ⟨by simpa only [pow_zero, one_mul] using hfwd 0 le_rfl,
    by simpa only [pow_zero, one_mul] using hrev 0 le_rfl⟩

/-- Finite-dimensional polynomial `L^2` norm-enlargement inequality from the reference unit cube
  `(0, 1)^n` to the enlarged cube `(-R, 1 + R)^n` for `R ≥ 1`. -/
public theorem exists_poly_l2_enlarge_unit_cube (p : Fin n → ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C > 0, ∀ q : coordPolySubmodule p,
      sobolevSeminorm (openBox (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ 1 + R)) 0 0 le_rfl
        (polyToWkp (openBox (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ 1 + R))
          (isBounded_openBox _ _) 0 q) ≤
      C * sobolevSeminorm (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) 0 0 le_rfl
        (polyToWkp (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) (isBounded_openBox 0 1) 0 q) := by
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  let Q_R := openBox (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ 1 + R)
  have hsub : Q₀ ≤ Q_R := fun x hx ↦ by
    simp only [Q₀, Q_R, mem_openBox_iff, Pi.zero_apply, Pi.one_apply] at hx ⊢
    exact fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  let T₀ : coordPolySubmodule p →ₗ[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (TauCeti.Wkp.valueL (mu := volume) (Omega := Q₀) (p := 2) 0).toLinearMap.comp
      ((TauCeti.Wkp.restrictL (mu := volume) (p := 2) hsub 0).toLinearMap.comp
        (polyToWkpLM Q_R (isBounded_openBox _ _) 0 p))
  have hT₀_apply : ∀ q : coordPolySubmodule p,
      T₀ q = TauCeti.Wkp.value 0 (polyToWkp Q₀ (isBounded_openBox 0 1) 0 q) := fun q ↦ by
    change (TauCeti.Wkp.valueL 0) ((TauCeti.Wkp.restrictL hsub 0)
      ((polyToWkpLM Q_R (isBounded_openBox _ _) 0 p) q)) = _
    rw [polyToWkpLM_apply, restrictL_polyToWkp hsub (isBounded_openBox 0 1) (isBounded_openBox _ _)
      0 q, TauCeti.Wkp.valueL_apply]
  have hT₀_inj : Function.Injective T₀ := fun q₁ q₂ h ↦
    polyToWkp_value_injective_zero_one 0 p (by simpa only [hT₀_apply] using h)
  let e : coordPolySubmodule p ≃ₗ[ℝ] LinearMap.range T₀ := LinearEquiv.ofInjective T₀ hT₀_inj
  have : FiniteDimensional ℝ (LinearMap.range T₀) := LinearMap.finiteDimensional_range T₀
  let L : LinearMap.range T₀ →L[ℝ] TauCeti.Wkp volume Q_R 2 0 :=
    ((polyToWkpLM Q_R (isBounded_openBox _ _) 0 p).comp e.symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖L‖ + 1, by positivity, fun q ↦ ?_⟩
  let y : LinearMap.range T₀ := e q
  have hLy : L y = polyToWkp Q_R (isBounded_openBox _ _) 0 q := by
    change (polyToWkpLM Q_R (isBounded_openBox _ _) 0 p) (e.symm (e q)) = _
    rw [LinearEquiv.symm_apply_apply, polyToWkpLM_apply]
  have hy_norm :
      ‖y‖ = sobolevSeminorm Q₀ 0 0 le_rfl (polyToWkp Q₀ (isBounded_openBox 0 1) 0 q) := by
    change ‖T₀ q‖ = _; rw [hT₀_apply, sobolevSeminorm_zero_order]
  calc sobolevSeminorm Q_R 0 0 le_rfl (polyToWkp Q_R (isBounded_openBox _ _) 0 q)
      ≤ ‖polyToWkp Q_R (isBounded_openBox _ _) 0 q‖ := sobolevSeminorm_le_norm Q_R 0 0 le_rfl _
    _ = ‖L y‖ := by rw [hLy]
    _ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
    _ ≤ (‖L‖ + 1) * ‖y‖ := by gcongr; linarith
    _ = (‖L‖ + 1) * sobolevSeminorm Q₀ 0 0 le_rfl
          (polyToWkp Q₀ (isBounded_openBox 0 1) 0 q) := by rw [hy_norm]

/-- Scale-invariant polynomial `L^2` norm-enlargement inequality `‖q‖_{L^2(B)} ≤ C_tr ‖q‖_{L^2(D)}`
  from an aspect-ratio-bounded hyperrectangle `D` to any hyperrectangle `B` contained in an
  `M h_D`-enlargement of `D`. -/
public theorem exists_poly_l2_enlarge_const (hn : 0 < n) (p : Fin n → ℕ) {γ M : ℝ}
    (hγ1 : 1 ≤ γ) (hM1 : 1 ≤ M) :
    ∃ C_tr > 0, ∀ (a_D b_D a_B b_B : Fin n → ℝ),
      HasBoundedAspectRatio a_D b_D γ →
      (∀ i, a_B i < b_B i) →
      (∀ i, a_D i - M * boxMeshSize a_D b_D ≤ a_B i ∧
        b_B i ≤ b_D i + M * boxMeshSize a_D b_D) →
      ∀ q : coordPolySubmodule p,
        sobolevSeminorm (openBox a_B b_B) 0 0 le_rfl
          (polyToWkp (openBox a_B b_B) (isBounded_openBox a_B b_B) 0 q) ≤
        C_tr * sobolevSeminorm (openBox a_D b_D) 0 0 le_rfl
          (polyToWkp (openBox a_D b_D) (isBounded_openBox a_D b_D) 0 q) := by
  let R : ℝ := M * γ
  obtain ⟨C₀, hC₀, hcube⟩ := exists_poly_l2_enlarge_unit_cube p
    (one_le_mul_of_one_le_of_one_le hM1 hγ1 : 1 ≤ R)
  refine ⟨C₀, hC₀, fun a_D b_D a_B b_B hγD habB henlarge q ↦ ?_⟩
  have habD : ∀ i, a_D i < b_D i := (hasBoundedAspectRatio_iff.mp hγD).2.1
  have hγD_le : ∀ i, boxMeshSize a_D b_D ≤ γ * (b_D i - a_D i) :=
    (hasBoundedAspectRatio_iff.mp hγD).2.2
  let a_hat : Fin n → ℝ := fun i ↦ (b_D i - a_D i)⁻¹ * (a_B i - a_D i)
  let b_hat : Fin n → ℝ := fun i ↦ (b_D i - a_D i)⁻¹ * (b_B i - a_D i)
  have hab_hat : ∀ i, a_hat i < b_hat i := fun i ↦
    mul_lt_mul_of_pos_left (by linarith [habB i]) (inv_pos.mpr (sub_pos.mpr (habD i)))
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  let Q_R := openBox (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ 1 + R)
  have hsub_R : openBox a_hat b_hat ≤ Q_R := fun x hx ↦ by
    rw [mem_openBox_iff] at hx ⊢
    intro i
    have hd_pos : 0 < b_D i - a_D i := sub_pos.mpr (habD i)
    have hMh : M * boxMeshSize a_D b_D ≤ R * (b_D i - a_D i) := by
      simpa only [R, mul_assoc] using mul_le_mul_of_nonneg_left (hγD_le i) (by linarith)
    have ha_le : -R ≤ a_hat i := by
      calc -R = (b_D i - a_D i)⁻¹ * ((-R) * (b_D i - a_D i)) := by field_simp [hd_pos.ne']
        _ ≤ (b_D i - a_D i)⁻¹ * (a_B i - a_D i) :=
            mul_le_mul_of_nonneg_left (by linarith [(henlarge i).1]) (inv_pos.mpr hd_pos).le
    have hb_le : b_hat i ≤ 1 + R := by
      calc (b_D i - a_D i)⁻¹ * (b_B i - a_D i)
          ≤ (b_D i - a_D i)⁻¹ * ((1 + R) * (b_D i - a_D i)) :=
            mul_le_mul_of_nonneg_left (by linarith [(henlarge i).2]) (inv_pos.mpr hd_pos).le
        _ = 1 + R := by field_simp [hd_pos.ne']
    exact ⟨lt_of_le_of_lt ha_le (hx i).1, lt_of_lt_of_le (hx i).2 hb_le⟩
  let qhat : coordPolySubmodule p :=
    ⟨fun x ↦ q.1 (boxAffineMap a_D b_D x), comp_boxAffineMap_mem_coordPolySubmodule a_D b_D q.2⟩
  let qB0 : coordPolySubmodule p :=
    ⟨fun z ↦ q.1 (boxAffineMap a_B b_B z), comp_boxAffineMap_mem_coordPolySubmodule a_B b_B q.2⟩
  have hqhat_comp : (⟨fun z ↦ qhat.1 (boxAffineMap a_hat b_hat z),
      comp_boxAffineMap_mem_coordPolySubmodule a_hat b_hat qhat.2⟩ : coordPolySubmodule p) =
      qB0 := Subtype.ext <| funext fun z ↦
    congrArg q.1 <| by
      ext i
      have hd_ne : b_D i - a_D i ≠ 0 := (sub_pos.mpr (habD i)).ne'
      simp only [boxAffineMap_apply, a_hat, b_hat]; field_simp [hd_ne]; ring
  have hB_pull := (polyToWkp_pullback_openBox_l2 hn (hasBoundedAspectRatio_of_lt habB) q).2
  have hhat_pull := (polyToWkp_pullback_openBox_l2 hn (hasBoundedAspectRatio_of_lt hab_hat) qhat).1
  rw [hqhat_comp] at hhat_pull
  have hD_pull := (polyToWkp_pullback_openBox_l2 hn hγD q).1
  have hJD : 0 < ∏ i : Fin n, (b_D i - a_D i) := Finset.prod_pos fun i _ ↦ sub_pos.mpr (habD i)
  have hJhat : 0 < ∏ i : Fin n, (b_hat i - a_hat i) :=
    Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab_hat i)
  have hJB_eq : ∏ i : Fin n, (b_B i - a_B i) =
      (∏ i : Fin n, (b_D i - a_D i)) * (∏ i : Fin n, (b_hat i - a_hat i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hd_ne : b_D i - a_D i ≠ 0 := (sub_pos.mpr (habD i)).ne'
    dsimp only [a_hat, b_hat]; field_simp [hd_ne]; ring
  have hJ_prod : (∏ i : Fin n, (b_B i - a_B i)) ^ ((1 : ℝ) / 2) *
      (∏ i : Fin n, (b_hat i - a_hat i)) ^ (-(1 : ℝ) / 2) =
      (∏ i : Fin n, (b_D i - a_D i)) ^ ((1 : ℝ) / 2) := by
    rw [hJB_eq, Real.mul_rpow hJD.le hJhat.le, mul_assoc, ← Real.rpow_add hJhat]; norm_num
  have hJD_cancel : (∏ i : Fin n, (b_D i - a_D i)) ^ ((1 : ℝ) / 2) *
      (∏ i : Fin n, (b_D i - a_D i)) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hJD]; norm_num
  have hmono : sobolevSeminorm (openBox a_hat b_hat) 0 0 le_rfl
        (polyToWkp (openBox a_hat b_hat) (isBounded_openBox _ _) 0 qhat) ≤
      sobolevSeminorm Q_R 0 0 le_rfl (polyToWkp Q_R (isBounded_openBox _ _) 0 qhat) := by
    rw [← restrictL_polyToWkp hsub_R (isBounded_openBox _ _) (isBounded_openBox _ _) 0 qhat]
    exact sobolevSeminorm_restrictL_le hsub_R 0 0 le_rfl _
  have hJB_nn : 0 ≤ (∏ i : Fin n, (b_B i - a_B i)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ (sub_pos.mpr (habB i)).le) _
  have hJD_nn : 0 ≤ (∏ i : Fin n, (b_D i - a_D i)) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hJD.le _
  calc sobolevSeminorm (openBox a_B b_B) 0 0 le_rfl
          (polyToWkp (openBox a_B b_B) (isBounded_openBox a_B b_B) 0 q)
      ≤ (∏ i : Fin n, (b_B i - a_B i)) ^ ((1 : ℝ) / 2) *
          sobolevSeminorm Q₀ 0 0 le_rfl (polyToWkp Q₀ (isBounded_openBox 0 1) 0 qB0) := hB_pull
    _ ≤ (∏ i : Fin n, (b_B i - a_B i)) ^ ((1 : ℝ) / 2) *
          ((∏ i : Fin n, (b_hat i - a_hat i)) ^ (-(1 : ℝ) / 2) *
            sobolevSeminorm (openBox a_hat b_hat) 0 0 le_rfl
              (polyToWkp (openBox a_hat b_hat) (isBounded_openBox _ _) 0 qhat)) :=
        mul_le_mul_of_nonneg_left hhat_pull hJB_nn
    _ = (∏ i : Fin n, (b_D i - a_D i)) ^ ((1 : ℝ) / 2) *
          sobolevSeminorm (openBox a_hat b_hat) 0 0 le_rfl
            (polyToWkp (openBox a_hat b_hat) (isBounded_openBox _ _) 0 qhat) := by
        rw [← mul_assoc, hJ_prod]
    _ ≤ (∏ i : Fin n, (b_D i - a_D i)) ^ ((1 : ℝ) / 2) *
          (C₀ * sobolevSeminorm Q₀ 0 0 le_rfl (polyToWkp Q₀ (isBounded_openBox 0 1) 0 qhat)) :=
        mul_le_mul_of_nonneg_left (hmono.trans (hcube qhat)) hJD_nn
    _ ≤ (∏ i : Fin n, (b_D i - a_D i)) ^ ((1 : ℝ) / 2) *
          (C₀ * ((∏ i : Fin n, (b_D i - a_D i)) ^ (-(1 : ℝ) / 2) *
            sobolevSeminorm (openBox a_D b_D) 0 0 le_rfl
              (polyToWkp (openBox a_D b_D) (isBounded_openBox a_D b_D) 0 q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_pull hC₀.le) hJD_nn
    _ = C₀ * sobolevSeminorm (openBox a_D b_D) 0 0 le_rfl
          (polyToWkp (openBox a_D b_D) (isBounded_openBox a_D b_D) 0 q) := by
        have hassoc : (∏ i : Fin n, (b_D i - a_D i)) ^ ((1 : ℝ) / 2) *
            (C₀ * ((∏ i : Fin n, (b_D i - a_D i)) ^ (-(1 : ℝ) / 2) *
              sobolevSeminorm (openBox a_D b_D) 0 0 le_rfl
                (polyToWkp (openBox a_D b_D) (isBounded_openBox a_D b_D) 0 q))) =
            C₀ * ((∏ i : Fin n, (b_D i - a_D i)) ^ ((1 : ℝ) / 2) *
              (∏ i : Fin n, (b_D i - a_D i)) ^ (-(1 : ℝ) / 2)) *
              sobolevSeminorm (openBox a_D b_D) 0 0 le_rfl
                (polyToWkp (openBox a_D b_D) (isBounded_openBox a_D b_D) 0 q) := by ring
        rw [hassoc, hJD_cancel, mul_one]

end Enlargement

section ChainedApproximation

variable {n : ℕ}

/-- Chain of `r + 1` open hyperrectangles in `U` with uniform aspect-ratio bound `γ`, mesh-size
  ratio bound `M` relative to the initial box, and pairwise overlap hyperrectangles of aspect ratio
  at most `γ` whose `M`-enlargements cover each successor box. -/
@[expose] public def IsBoundedBoxChain {r : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n))) (γ M : ℝ)
    (a b : Fin (r + 1) → Fin n → ℝ) (a_ov b_ov : Fin r → Fin n → ℝ) : Prop :=
  (∀ t : Fin (r + 1), openBox (a t) (b t) ≤ U) ∧
  (∀ t : Fin (r + 1), HasBoundedAspectRatio (a t) (b t) γ) ∧
  (∀ t : Fin (r + 1), boxMeshSize (a t) (b t) ≤ M * boxMeshSize (a 0) (b 0)) ∧
  (∀ t : Fin r, openBox (a_ov t) (b_ov t) ≤ openBox (a t.castSucc) (b t.castSucc) ∧
    openBox (a_ov t) (b_ov t) ≤ openBox (a t.succ) (b t.succ)) ∧
  (∀ t : Fin r, HasBoundedAspectRatio (a_ov t) (b_ov t) γ) ∧
  (∀ t : Fin r, ∀ i : Fin n,
    a_ov t i - M * boxMeshSize (a_ov t) (b_ov t) ≤ a t.succ i ∧
    b t.succ i ≤ b_ov t i + M * boxMeshSize (a_ov t) (b_ov t))

public theorem isBoundedBoxChain_def {r : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n))) (γ M : ℝ)
    (a b : Fin (r + 1) → Fin n → ℝ) (a_ov b_ov : Fin r → Fin n → ℝ) :
    IsBoundedBoxChain U γ M a b a_ov b_ov ↔
      (∀ t : Fin (r + 1), openBox (a t) (b t) ≤ U) ∧
      (∀ t : Fin (r + 1), HasBoundedAspectRatio (a t) (b t) γ) ∧
      (∀ t : Fin (r + 1), boxMeshSize (a t) (b t) ≤ M * boxMeshSize (a 0) (b 0)) ∧
      (∀ t : Fin r, openBox (a_ov t) (b_ov t) ≤ openBox (a t.castSucc) (b t.castSucc) ∧
        openBox (a_ov t) (b_ov t) ≤ openBox (a t.succ) (b t.succ)) ∧
      (∀ t : Fin r, HasBoundedAspectRatio (a_ov t) (b_ov t) γ) ∧
      (∀ t : Fin r, ∀ i : Fin n,
        a_ov t i - M * boxMeshSize (a_ov t) (b_ov t) ≤ a t.succ i ∧
        b t.succ i ≤ b_ov t i + M * boxMeshSize (a_ov t) (b_ov t)) :=
  Iff.rfl

public theorem isBoundedBoxChain_iff {r : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))} {γ M : ℝ}
    {a b : Fin (r + 1) → Fin n → ℝ} {a_ov b_ov : Fin r → Fin n → ℝ} :
    IsBoundedBoxChain U γ M a b a_ov b_ov ↔
      (∀ t : Fin (r + 1), openBox (a t) (b t) ≤ U) ∧
      (∀ t : Fin (r + 1), HasBoundedAspectRatio (a t) (b t) γ) ∧
      (∀ t : Fin (r + 1), boxMeshSize (a t) (b t) ≤ M * boxMeshSize (a 0) (b 0)) ∧
      (∀ t : Fin r, openBox (a_ov t) (b_ov t) ≤ openBox (a t.castSucc) (b t.castSucc) ∧
        openBox (a_ov t) (b_ov t) ≤ openBox (a t.succ) (b t.succ)) ∧
      (∀ t : Fin r, HasBoundedAspectRatio (a_ov t) (b_ov t) γ) ∧
      (∀ t : Fin r, ∀ i : Fin n,
        a_ov t i - M * boxMeshSize (a_ov t) (b_ov t) ≤ a t.succ i ∧
        b t.succ i ≤ b_ov t i + M * boxMeshSize (a_ov t) (b_ov t)) :=
  Iff.rfl

private def chainConstSeq (A K : ℝ) : ℕ → ℝ
  | 0 => K
  | s + 1 => A * chainConstSeq A K s + A * K

private theorem chainConstSeq_pos {A K : ℝ} (hA : 0 < A) (hK : 0 < K) :
    ∀ s : ℕ, 0 < chainConstSeq A K s
  | 0 => hK
  | s + 1 => add_pos (mul_pos hA (chainConstSeq_pos hA hK s)) (mul_pos hA hK)

private theorem chainConstSeq_mono {A K : ℝ} (hA1 : 1 ≤ A) (hK : 0 < K) :
    Monotone (chainConstSeq A K) :=
  monotone_nat_of_le_succ fun s ↦ by
    have hs : 0 < chainConstSeq A K s := chainConstSeq_pos (by linarith) hK s
    have h1 : chainConstSeq A K s ≤ A * chainConstSeq A K s := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA1 hs.le
    change chainConstSeq A K s ≤ A * chainConstSeq A K s + A * K
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) hK.le]

/-- Single-polynomial coordinate-degree approximation on an initial hyperrectangle `B₀ ⊆ U` and
  uniform `L^2` error propagation to the terminal box of every `(γ, M)`-bounded hyperrectangle
  chain in `U` starting at `B₀` of length at most `R`. -/
public theorem exists_chained_box_coordPoly_approx_const (hn : 0 < n) (p : Fin n → ℕ) (m R : ℕ)
    (hmp : ∀ i, m ≤ p i + 1) {γ M : ℝ} (hγ1 : 1 ≤ γ) (hM1 : 1 ≤ M) :
    ∃ C_chain > 0, ∀ {U : Opens (EuclideanSpace ℝ (Fin n))}
      (u : TauCeti.Wkp volume U 2 m) (a₀ b₀ : Fin n → ℝ)
      (hB₀ : openBox a₀ b₀ ≤ U), HasBoundedAspectRatio a₀ b₀ γ →
      ∃ q₀ : coordPolySubmodule p,
        (∀ k (hkm : k ≤ m),
          sobolevSeminorm (openBox a₀ b₀) k m hkm
            (TauCeti.Wkp.restrictL hB₀ m u -
              polyToWkp (openBox a₀ b₀) (isBounded_openBox a₀ b₀) m q₀) ≤
            C_chain * (boxMeshSize a₀ b₀) ^ (m - k) * sobolevSeminorm U m m le_rfl u) ∧
        (∀ {r : ℕ}, r ≤ R →
          ∀ (a b : Fin (r + 1) → Fin n → ℝ) (a_ov b_ov : Fin r → Fin n → ℝ)
            (hchain : IsBoundedBoxChain U γ M a b a_ov b_ov),
            a 0 = a₀ → b 0 = b₀ →
            sobolevSeminorm (openBox (a (Fin.last r)) (b (Fin.last r))) 0 m (Nat.zero_le m)
              (TauCeti.Wkp.restrictL (hchain.1 (Fin.last r)) m u -
                polyToWkp (openBox (a (Fin.last r)) (b (Fin.last r)))
                  (isBounded_openBox _ _) m q₀) ≤
              C_chain * (boxMeshSize a₀ b₀) ^ m * sobolevSeminorm U m m le_rfl u) := by
  obtain ⟨C_bh, hC_bh, hbh⟩ := exists_box_coordPoly_approx_const hn p m hmp hγ1
  obtain ⟨C_tr, hC_tr, htr⟩ := exists_poly_l2_enlarge_const hn p hγ1 hM1
  let K : ℝ := C_bh * M ^ m
  let A : ℝ := C_tr + 1
  have hK_pos : 0 < K := mul_pos hC_bh (pow_pos (by linarith) m)
  have hA1 : 1 ≤ A := by linarith
  have hC_bh_le_K : C_bh ≤ K := by
    simpa only [K, mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hM1 : (1 : ℝ) ≤ M ^ m)
      hC_bh.le
  let C_chain : ℝ := chainConstSeq A K R
  refine ⟨C_chain, chainConstSeq_pos (by linarith) hK_pos R, fun {U} u a₀ b₀ hB₀ hγ₀ ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := hbh a₀ b₀ hγ₀ (TauCeti.Wkp.restrictL hB₀ m u)
  have hh₀_nn : 0 ≤ boxMeshSize a₀ b₀ :=
    (boxMeshSize_pos hn (hasBoundedAspectRatio_iff.mp hγ₀).2.1).le
  have hS_nn : 0 ≤ sobolevSeminorm U m m le_rfl u := sobolevSeminorm_nonneg U m m le_rfl u
  have hB₀_bound : ∀ k (hkm : k ≤ m),
      sobolevSeminorm (openBox a₀ b₀) k m hkm
        (TauCeti.Wkp.restrictL hB₀ m u -
          polyToWkp (openBox a₀ b₀) (isBounded_openBox a₀ b₀) m q₀) ≤
        C_bh * (boxMeshSize a₀ b₀) ^ (m - k) * sobolevSeminorm U m m le_rfl u := fun k hkm ↦
    (hq₀ k hkm).trans (mul_le_mul_of_nonneg_left
      (sobolevSeminorm_restrictL_le hB₀ m m le_rfl u)
      (mul_nonneg hC_bh.le (pow_nonneg hh₀_nn _)))
  refine ⟨q₀, fun k hkm ↦ (hB₀_bound k hkm).trans ?_,
      fun {r} hr a b a_ov b_ov hchain ha0 hb0 ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (hC_bh_le_K.trans (chainConstSeq_mono hA1 hK_pos (Nat.zero_le R)))
        (pow_nonneg hh₀_nn _)) hS_nn
  · obtain ⟨hB_in, hγ, hmesh, hov_sub, hov_γ, hov_enl⟩ := isBoundedBoxChain_def U γ M a b a_ov
      b_ov |>.mp hchain
    have hstep : ∀ (s : ℕ) (hs : s ≤ r),
        sobolevSeminorm (openBox (a ⟨s, Nat.lt_succ_of_le hs⟩) (b ⟨s, Nat.lt_succ_of_le hs⟩))
          0 m (Nat.zero_le m)
          (TauCeti.Wkp.restrictL (hB_in ⟨s, Nat.lt_succ_of_le hs⟩) m u -
            polyToWkp (openBox (a ⟨s, Nat.lt_succ_of_le hs⟩) (b ⟨s, Nat.lt_succ_of_le hs⟩))
              (isBounded_openBox _ _) m q₀) ≤
          chainConstSeq A K s * (boxMeshSize a₀ b₀) ^ m * sobolevSeminorm U m m le_rfl u := by
      intro s
      induction s with
      | zero =>
        intro hs
        have ht0 : (⟨0, Nat.lt_succ_of_le hs⟩ : Fin (r + 1)) = 0 := rfl
        have hsub0 : openBox (a 0) (b 0) ≤ openBox a₀ b₀ := by rw [ha0, hb0]
        have hres0 : TauCeti.Wkp.restrictL (hB_in 0) m u -
            polyToWkp (openBox (a 0) (b 0)) (isBounded_openBox _ _) m q₀ =
            TauCeti.Wkp.restrictL hsub0 m (TauCeti.Wkp.restrictL hB₀ m u -
              polyToWkp (openBox a₀ b₀) (isBounded_openBox a₀ b₀) m q₀) := by
          rw [map_sub, TauCeti.Wkp.restrictL_restrictL,
            restrictL_polyToWkp hsub0 (isBounded_openBox _ _) (isBounded_openBox a₀ b₀) m q₀]
        rw [ht0, hres0]
        have h0_bound := hB₀_bound 0 (Nat.zero_le m)
        rw [Nat.sub_zero] at h0_bound
        exact (sobolevSeminorm_restrictL_le hsub0 0 m (Nat.zero_le m) _).trans
          (h0_bound.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_bh_le_K (pow_nonneg hh₀_nn m)) hS_nn))
      | succ s ih =>
        intro hs
        let t : Fin r := ⟨s, hs⟩
        let B_cur := openBox (a t.castSucc) (b t.castSucc)
        let B_nxt := openBox (a t.succ) (b t.succ)
        let D_ov := openBox (a_ov t) (b_ov t)
        obtain ⟨q_nxt, hq_nxt⟩ := hbh (a t.succ) (b t.succ) (hγ t.succ)
          (TauCeti.Wkp.restrictL (hB_in t.succ) m u)
        have hab_nxt : ∀ i, a t.succ i < b t.succ i :=
          (hasBoundedAspectRatio_iff.mp (hγ t.succ)).2.1
        have hh_nxt_le : boxMeshSize (a t.succ) (b t.succ) ≤ M * boxMeshSize a₀ b₀ := by
          simpa only [ha0, hb0] using hmesh t.succ
        have hloc_nxt : sobolevSeminorm B_nxt 0 m (Nat.zero_le m)
            (TauCeti.Wkp.restrictL (hB_in t.succ) m u -
              polyToWkp B_nxt (isBounded_openBox _ _) m q_nxt) ≤
            K * (boxMeshSize a₀ b₀) ^ m * sobolevSeminorm U m m le_rfl u := by
          calc sobolevSeminorm B_nxt 0 m (Nat.zero_le m)
                (TauCeti.Wkp.restrictL (hB_in t.succ) m u -
                  polyToWkp B_nxt (isBounded_openBox _ _) m q_nxt)
              ≤ C_bh * (boxMeshSize (a t.succ) (b t.succ)) ^ m *
                  sobolevSeminorm B_nxt m m le_rfl (TauCeti.Wkp.restrictL (hB_in t.succ) m u) := by
                simpa only [Nat.sub_zero] using hq_nxt 0 (Nat.zero_le m)
            _ ≤ C_bh * (M * boxMeshSize a₀ b₀) ^ m * sobolevSeminorm U m m le_rfl u :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (boxMeshSize_pos hn hab_nxt).le hh_nxt_le m) hC_bh.le)
                  (sobolevSeminorm_restrictL_le (hB_in t.succ) m m le_rfl u)
                  (sobolevSeminorm_nonneg _ _ _ _ _)
                  (mul_nonneg hC_bh.le (pow_nonneg (mul_nonneg (by linarith) hh₀_nn) m))
            _ = K * (boxMeshSize a₀ b₀) ^ m * sobolevSeminorm U m m le_rfl u := by
                simp only [K, mul_pow]; ring
        have hpoly_enl : sobolevSeminorm B_nxt 0 m (Nat.zero_le m)
            (polyToWkp B_nxt (isBounded_openBox _ _) m (q_nxt - q₀)) ≤
            C_tr * sobolevSeminorm D_ov 0 m (Nat.zero_le m)
              (polyToWkp D_ov (isBounded_openBox _ _) m (q_nxt - q₀)) := by
          rw [sobolevSeminorm_polyToWkp_zero_eq B_nxt, sobolevSeminorm_polyToWkp_zero_eq D_ov]
          exact htr (a_ov t) (b_ov t) (a t.succ) (b t.succ) (hov_γ t) hab_nxt (hov_enl t)
            (q_nxt - q₀)
        have hD_in : D_ov ≤ U := (hov_sub t).1.trans (hB_in t.castSucc)
        have hov_cur : TauCeti.Wkp.restrictL hD_in m u -
            polyToWkp D_ov (isBounded_openBox _ _) m q₀ =
            TauCeti.Wkp.restrictL (hov_sub t).1 m
              (TauCeti.Wkp.restrictL (hB_in t.castSucc) m u -
                polyToWkp B_cur (isBounded_openBox _ _) m q₀) := by
          rw [map_sub, TauCeti.Wkp.restrictL_restrictL,
            restrictL_polyToWkp (hov_sub t).1 (isBounded_openBox _ _) (isBounded_openBox _ _) m q₀]
        have hov_nxt : TauCeti.Wkp.restrictL hD_in m u -
            polyToWkp D_ov (isBounded_openBox _ _) m q_nxt =
            TauCeti.Wkp.restrictL (hov_sub t).2 m
              (TauCeti.Wkp.restrictL (hB_in t.succ) m u -
                polyToWkp B_nxt (isBounded_openBox _ _) m q_nxt) := by
          rw [map_sub, TauCeti.Wkp.restrictL_restrictL,
            restrictL_polyToWkp (hov_sub t).2 (isBounded_openBox _ _) (isBounded_openBox _ _) m
              q_nxt]
        have hov_bound : sobolevSeminorm D_ov 0 m (Nat.zero_le m)
            (polyToWkp D_ov (isBounded_openBox _ _) m (q_nxt - q₀)) ≤
            chainConstSeq A K s * (boxMeshSize a₀ b₀) ^ m * sobolevSeminorm U m m le_rfl u +
              K * (boxMeshSize a₀ b₀) ^ m * sobolevSeminorm U m m le_rfl u := by
          rw [show polyToWkp D_ov (isBounded_openBox _ _) m (q_nxt - q₀) =
              (TauCeti.Wkp.restrictL hD_in m u - polyToWkp D_ov (isBounded_openBox _ _) m q₀) +
                -(TauCeti.Wkp.restrictL hD_in m u -
                  polyToWkp D_ov (isBounded_openBox _ _) m q_nxt) by rw [polyToWkp_sub]; abel]
          refine (sobolevSeminorm_add_le D_ov 0 m (Nat.zero_le m) _ _).trans ?_
          rw [sobolevSeminorm_neg, hov_cur, hov_nxt]
          exact add_le_add
            ((sobolevSeminorm_restrictL_le (hov_sub t).1 0 m (Nat.zero_le m) _).trans
              (ih (Nat.le_of_lt hs)))
            ((sobolevSeminorm_restrictL_le (hov_sub t).2 0 m (Nat.zero_le m) _).trans hloc_nxt)
        have hIH_nn : 0 ≤ chainConstSeq A K s * (boxMeshSize a₀ b₀) ^ m *
            sobolevSeminorm U m m le_rfl u :=
          mul_nonneg (mul_nonneg (chainConstSeq_pos (by linarith) hK_pos s).le
            (pow_nonneg hh₀_nn m)) hS_nn
        have hloc_nn : 0 ≤ K * (boxMeshSize a₀ b₀) ^ m * sobolevSeminorm U m m le_rfl u :=
          mul_nonneg (mul_nonneg hK_pos.le (pow_nonneg hh₀_nn m)) hS_nn
        change sobolevSeminorm B_nxt 0 m (Nat.zero_le m)
          (TauCeti.Wkp.restrictL (hB_in t.succ) m u -
            polyToWkp B_nxt (isBounded_openBox _ _) m q₀) ≤ _
        rw [show TauCeti.Wkp.restrictL (hB_in t.succ) m u -
            polyToWkp B_nxt (isBounded_openBox _ _) m q₀ =
            (TauCeti.Wkp.restrictL (hB_in t.succ) m u -
              polyToWkp B_nxt (isBounded_openBox _ _) m q_nxt) +
              polyToWkp B_nxt (isBounded_openBox _ _) m (q_nxt - q₀) by rw [polyToWkp_sub]; abel]
        calc sobolevSeminorm B_nxt 0 m (Nat.zero_le m) _
            ≤ sobolevSeminorm B_nxt 0 m (Nat.zero_le m)
                (TauCeti.Wkp.restrictL (hB_in t.succ) m u -
                  polyToWkp B_nxt (isBounded_openBox _ _) m q_nxt) +
              sobolevSeminorm B_nxt 0 m (Nat.zero_le m)
                (polyToWkp B_nxt (isBounded_openBox _ _) m (q_nxt - q₀)) :=
              sobolevSeminorm_add_le B_nxt 0 m (Nat.zero_le m) _ _
          _ ≤ K * (boxMeshSize a₀ b₀) ^ m * sobolevSeminorm U m m le_rfl u +
              C_tr * (chainConstSeq A K s * (boxMeshSize a₀ b₀) ^ m *
                sobolevSeminorm U m m le_rfl u +
                K * (boxMeshSize a₀ b₀) ^ m * sobolevSeminorm U m m le_rfl u) :=
              add_le_add hloc_nxt (hpoly_enl.trans (mul_le_mul_of_nonneg_left hov_bound hC_tr.le))
          _ ≤ (A * chainConstSeq A K s + A * K) * (boxMeshSize a₀ b₀) ^ m *
                sobolevSeminorm U m m le_rfl u := by
              dsimp only [A]; nlinarith
    exact (hstep r le_rfl).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (chainConstSeq_mono hA1 hK_pos hr) (pow_nonneg hh₀_nn m)) hS_nn)

end ChainedApproximation

section Witnesses

private theorem exists_mem_openBox_of_ae {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hae : ∀ᵐ x ∂volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))), P x) :
    ∃ x ∈ openBox a b, P x := by
  have hne : volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 := fun hz ↦
    (volume_openBox_pos hab).ne' (by
      simpa using congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦ μ Set.univ) hz)
  have : (ae (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))))).NeBot :=
    ae_neBot.mpr hne
  exact ((ae_restrict_mem (openBox a b).isOpen.measurableSet).and hae).exists

private theorem boxMeshSize_pair_zero (b₀ b₁ : ℝ) :
    boxMeshSize ![0, 0] ![b₀, b₁] = max b₀ b₁ := by
  rw [boxMeshSize_def]
  split_ifs with h
  · refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp
    · exact le_trans (by simp)
        (Finset.le_sup' (fun i : Fin 2 ↦ (![b₀, b₁] : Fin 2 → ℝ) i - (![0, 0] : Fin 2 → ℝ) i)
          (Finset.mem_univ 0))
    · exact le_trans (by simp)
        (Finset.le_sup' (fun i : Fin 2 ↦ (![b₀, b₁] : Fin 2 → ℝ) i - (![0, 0] : Fin 2 → ℝ) i)
          (Finset.mem_univ 1))
  · exact absurd ⟨0, Finset.mem_univ _⟩ h

/-- Non-vacuity witness on the planar non-convex L-shaped domain
  `U = (0, 2) × (0, 1) ∪ (0, 1) × (0, 2)` exhibiting a length-`1` bounded-aspect-ratio box chain
  with unit-square overlap `(0, 1)^2` and a smooth `W^{1, 2}(U)` function with strictly positive
  `H^1(U)` seminorm. -/
public theorem exists_l_shaped_box_chain_witness :
    ∃ (a b : Fin 2 → Fin 2 → ℝ) (a_ov b_ov : Fin 1 → Fin 2 → ℝ)
      (u : TauCeti.Wkp volume
        (openBox ![0, 0] ![2, 1] ⊔ openBox ![0, 0] ![1, 2]) 2 1),
      ¬ Convex ℝ (((openBox ![0, 0] ![2, 1] ⊔ openBox ![0, 0] ![1, 2]) :
        Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∧
      a 0 = ![0, 0] ∧ b 0 = ![2, 1] ∧
      a (Fin.last 1) = ![0, 0] ∧ b (Fin.last 1) = ![1, 2] ∧
      a_ov 0 = ![0, 0] ∧ b_ov 0 = ![1, 1] ∧
      IsBoundedBoxChain (openBox ![0, 0] ![2, 1] ⊔ openBox ![0, 0] ![1, 2])
        2 2 a b a_ov b_ov ∧
      0 < sobolevSeminorm (openBox ![0, 0] ![2, 1] ⊔ openBox ![0, 0] ![1, 2])
        1 1 le_rfl u := by
  let B₀ : Opens (EuclideanSpace ℝ (Fin 2)) := openBox ![0, 0] ![2, 1]
  let B₁ : Opens (EuclideanSpace ℝ (Fin 2)) := openBox ![0, 0] ![1, 2]
  let U : Opens (EuclideanSpace ℝ (Fin 2)) := B₀ ⊔ B₁
  let a : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![0, 0]
  let b : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![2, 1] else ![1, 2]
  let a_ov : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 0]
  let b_ov : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 1]
  have hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2))) :=
    (isBounded_openBox ![0, 0] ![2, 1]).union (isBounded_openBox ![0, 0] ![1, 2])
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  let u : TauCeti.Wkp volume U 2 1 := smoothToWkp U hUb 1 f hf
  refine ⟨a, b, a_ov, b_ov, u, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro hconv
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 1 / 2]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 3 / 2]
    have hx : x ∈ (U : Set _) :=
      Or.inl (mem_openBox_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x])
    have hy : y ∈ (U : Set _) :=
      Or.inr (mem_openBox_iff.mpr fun i ↦ by fin_cases i <;> norm_num [y])
    rcases hconv hx hy (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) with h0 | h1
    · have h0' := (mem_openBox_iff.mp h0) 1
      norm_num [x, y, PiLp.add_apply, PiLp.smul_apply] at h0'
    · have h1' := (mem_openBox_iff.mp h1) 0
      norm_num [x, y, PiLp.add_apply, PiLp.smul_apply] at h1'
  · have hmesh0 : boxMeshSize ![0, 0] ![2, 1] = 2 := by rw [boxMeshSize_pair_zero]; norm_num
    have hmesh1 : boxMeshSize ![0, 0] ![1, 2] = 2 := by rw [boxMeshSize_pair_zero]; norm_num
    have ha_ov_eq : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    have hb_ov_eq : (![1, 1] : Fin 2 → ℝ) = 1 := by ext i; fin_cases i <;> rfl
    rw [isBoundedBoxChain_def]
    refine ⟨Fin.forall_fin_two.mpr ⟨le_sup_left, le_sup_right⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨by simp only [a, b, ↓reduceIte, hmesh0]; norm_num,
        by simp only [a, b, one_ne_zero, ↓reduceIte, hmesh1, hmesh0]; norm_num⟩,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hasBoundedAspectRatio_iff]
      refine ⟨by norm_num, Fin.forall_fin_two.mpr ⟨by norm_num [a, b], by norm_num [a, b]⟩, ?_⟩
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        (simp only [a, b, ↓reduceIte, hmesh0]; norm_num)
    · rw [hasBoundedAspectRatio_iff]
      refine ⟨by norm_num, Fin.forall_fin_two.mpr ⟨by norm_num [a, b], by norm_num [a, b]⟩, ?_⟩
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        (simp only [a, b, one_ne_zero, ↓reduceIte, hmesh1]; norm_num)
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      constructor
      · intro x hx
        rw [mem_openBox_iff, Fin.forall_fin_two] at hx ⊢
        simp only [a, b, a_ov, b_ov, Fin.castSucc_zero, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hx ⊢
        exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
      · intro x hx
        rw [mem_openBox_iff, Fin.forall_fin_two] at hx ⊢
        simp only [a, b, a_ov, b_ov, Fin.succ_zero_eq_one, one_ne_zero, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hx ⊢
        exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      dsimp only [a_ov, b_ov]; rw [ha_ov_eq, hb_ov_eq]
      exact hasBoundedAspectRatio_zero_one (by norm_num)
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        (simp only [a, b, a_ov, b_ov, Fin.succ_zero_eq_one, one_ne_zero, ↓reduceIte,
          boxMeshSize_pair_zero]; norm_num)
  · refine lt_of_le_of_ne (sobolevSeminorm_nonneg _ _ _ _ _) (Ne.symm fun h0 ↦ ?_)
    let Q₀ : Opens (EuclideanSpace ℝ (Fin 2)) := openBox 0 1
    have hQ₀U : Q₀ ≤ U :=
      le_trans (fun x hx ↦ by
        rw [mem_openBox_iff, Fin.forall_fin_two] at hx ⊢
        simp only [Pi.zero_apply, Pi.one_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hx ⊢
        exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩) le_sup_left
    have hf_U : ContDiffOn ℝ 1 f U := (hf.of_le (by simp)).contDiffOn
    have hlp : lpNorm (iteratedFDeriv ℝ 1 f) 2 (volume.restrict (U : Set _)) = 0 := by
      rw [← sobolevSeminorm_of_contDiffOn U 1 1 le_rfl u hf_U (value_smoothToWkp_ae U hUb 1 f hf)]
      exact h0
    have hmem : MemLp (iteratedFDeriv ℝ 1 f) 2 (volume.restrict (U : Set _)) :=
      TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 1 u hf_U
        (value_smoothToWkp_ae U hUb 1 f hf) 1 le_rfl
    have haeU : iteratedFDeriv ℝ 1 f =ᵐ[volume.restrict (U : Set _)] 0 :=
      (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).mp
        ((ENNReal.toReal_eq_zero_iff _).mp hlp |>.resolve_right hmem.eLpNorm_ne_top)
    obtain ⟨x₀, _, hx₀⟩ := exists_mem_openBox_of_ae (fun _ : Fin 2 ↦ zero_lt_one)
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hQ₀U) haeU)
    let v₁ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    have hval0 : iteratedFDeriv ℝ 1 f x₀ v₁ = 0 := by rw [hx₀]; simp
    have hf_eq : f = ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) := rfl
    have hval1 : iteratedFDeriv ℝ 1 f x₀ v₁ = 1 := by
      rw [iteratedFDeriv_one_apply, hf_eq,
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.fderiv]; rfl
    linarith

/-- Sharpness counterexample on the disconnected two-box domain `U = (0, 1) ∪ (2, 3) ⊆ ℝ^1`:
  without a connecting hyperrectangle chain, there exists `u ∈ W^{1, 2}(U)` with vanishing `H^1`
  seminorm `|u|_{H^1(U)} = 0` whose `L^2(U)` distance to every constant polynomial in `𝒬_0` is
  strictly positive. -/
public theorem exists_disconnected_two_boxes_no_const_approx :
    ∃ (hUb : Bornology.IsBounded
        (((openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) ⊔
          openBox (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 3)) :
            Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))))
      (u : TauCeti.Wkp volume
        (openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) ⊔
          openBox (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 3)) 2 1),
      sobolevSeminorm
        (openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) ⊔
          openBox (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 3)) 1 1 le_rfl u = 0 ∧
      ∀ q : coordPolySubmodule (fun _ : Fin 1 ↦ 0),
        0 < sobolevSeminorm
          (openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) ⊔
            openBox (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 3)) 0 1 (Nat.zero_le 1)
          (u - polyToWkp _ hUb 1 q) := by
  let B₀ : Opens (EuclideanSpace ℝ (Fin 1)) := openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)
  let B₁ : Opens (EuclideanSpace ℝ (Fin 1)) := openBox (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 3)
  let U : Opens (EuclideanSpace ℝ (Fin 1)) := B₀ ⊔ B₁
  have hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 1))) :=
    (isBounded_openBox 0 1).union (isBounded_openBox (fun _ ↦ 2) (fun _ ↦ 3))
  let V₀ : Opens (EuclideanSpace ℝ (Fin 1)) := openBox (fun _ ↦ -1) (fun _ ↦ (3 / 2 : ℝ))
  let V₁ : Opens (EuclideanSpace ℝ (Fin 1)) := openBox (fun _ ↦ (3 / 2 : ℝ)) (fun _ ↦ 4)
  let W : Set (EuclideanSpace ℝ (Fin 1)) := (V₀ : Set _) ∪ (V₁ : Set _)
  let K : Set (EuclideanSpace ℝ (Fin 1)) :=
    ((WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ''
      (Set.univ.pi fun _ : Fin 1 ↦ Icc (0 : ℝ) 1)) ∪
    ((WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ''
      (Set.univ.pi fun _ : Fin 1 ↦ Icc (2 : ℝ) 3))
  have hK_compact : IsCompact K :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)).union
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _))
  have hUK : (U : Set (EuclideanSpace ℝ (Fin 1))) ⊆ K := by
    rintro x (hx | hx)
    · exact Or.inl ⟨fun i ↦ x i, fun i _ ↦ ⟨(mem_openBox_iff.mp hx i).1.le,
        (mem_openBox_iff.mp hx i).2.le⟩, rfl⟩
    · exact Or.inr ⟨fun i ↦ x i, fun i _ ↦ ⟨(mem_openBox_iff.mp hx i).1.le,
        (mem_openBox_iff.mp hx i).2.le⟩, rfl⟩
  have hKW : K ⊆ W := by
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Or.inl (mem_openBox_iff.mpr fun i ↦
        ⟨by linarith [(hy i (Set.mem_univ i)).1], by linarith [(hy i (Set.mem_univ i)).2]⟩)
    · exact Or.inr (mem_openBox_iff.mpr fun i ↦
        ⟨by linarith [(hy i (Set.mem_univ i)).1], by linarith [(hy i (Set.mem_univ i)).2]⟩)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 3 / 2 then 0 else 1
  have hf_loc : ∀ x ∈ W, (∃ c : ℝ, f =ᶠ[nhds x] fun _ ↦ c) := by
    rintro x (hx | hx)
    · refine ⟨0, Filter.mem_of_superset (V₀.isOpen.mem_nhds hx) fun y hy ↦ ?_⟩
      have hy0 : y 0 < 3 / 2 := (mem_openBox_iff.mp hy 0).2
      change f y = 0; simp only [f, hy0, ↓reduceIte]
    · refine ⟨1, Filter.mem_of_superset (V₁.isOpen.mem_nhds hx) fun y hy ↦ ?_⟩
      have hy0 : ¬ y 0 < 3 / 2 := by linarith [(mem_openBox_iff.mp hy 0).1]
      change f y = 1; simp only [f, hy0, ↓reduceIte]
  have hf_W : ContDiffOn ℝ (1 : ℕ) f W := fun x hx ↦ by
    obtain ⟨c, hc⟩ := hf_loc x hx
    exact (contDiffAt_const.congr_of_eventuallyEq hc).contDiffWithinAt
  obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := U) (p := 2) 1 (V₀.isOpen.union V₁.isOpen) hf_W hK_compact hUK hKW
  refine ⟨hUb, u, ?_, ?_⟩
  · rw [sobolevSeminorm_of_contDiffOn U 1 1 le_rfl u (hf_W.mono (hUK.trans hKW)) hu]
    have hae0 : iteratedFDeriv ℝ 1 f =ᵐ[volume.restrict (U : Set _)] 0 := by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      obtain ⟨c, hc⟩ := hf_loc x (hKW (hUK hx))
      rw [(hc.iteratedFDeriv ℝ 1).self_of_nhds, iteratedFDeriv_succ_const]
    simp only [lpNorm]; rw [eLpNorm_congr_ae hae0, eLpNorm_zero, ENNReal.toReal_zero]
  · intro q
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := q.1
    have hq_const : ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1), g x = c := by
      have hmem : g ∈ coordPolySubmodule (fun _ : Fin 1 ↦ 0) := q.2
      rw [coordPolySubmodule_def] at hmem
      refine Submodule.span_induction ?_ ⟨0, fun _ ↦ rfl⟩
        (fun _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, fun x ↦ by simp [hc₁ x, hc₂ x]⟩)
        (fun r _ _ ⟨c, hc⟩ ↦ ⟨r * c, fun x ↦ by simp [hc x]⟩) hmem
      rintro _ ⟨α, hα, rfl⟩
      exact ⟨1, fun x ↦ by
        rw [monomialFun_def, Fin.prod_univ_one, Nat.eq_zero_of_le_zero (hα 0), pow_zero]⟩
    obtain ⟨c, hc⟩ := hq_const
    refine lt_of_le_of_ne (sobolevSeminorm_nonneg _ _ _ _ _) (Ne.symm fun h0 ↦ ?_)
    have hval0 : TauCeti.Wkp.value 1 (u - polyToWkp U hUb 1 q) = 0 :=
      norm_eq_zero.mp (by rwa [sobolevSeminorm_zero_order] at h0)
    have hae_diff : ∀ᵐ x ∂volume.restrict (U : Set _), f x - c = 0 := by
      have hsub : TauCeti.Wkp.value 1 (u - polyToWkp U hUb 1 q) =
          TauCeti.Wkp.value 1 u - TauCeti.Wkp.value 1 (polyToWkp U hUb 1 q) := by
        simpa only [← TauCeti.Wkp.valueL_apply] using
          map_sub (TauCeti.Wkp.valueL 1) u (polyToWkp U hUb 1 q)
      filter_upwards [hu, value_polyToWkp_ae U hUb 1 q,
        Lp.coeFn_sub (TauCeti.Wkp.value 1 u) (TauCeti.Wkp.value 1 (polyToWkp U hUb 1 q)),
        show (TauCeti.Wkp.value 1 (u - polyToWkp U hUb 1 q) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
          volume.restrict (U : Set _)] 0 by rw [hval0]; exact Lp.coeFn_zero _ _ _]
        with x hux hqx hsubx hz
      rw [hsub] at hz
      have hz' : (TauCeti.Wkp.value 1 u - TauCeti.Wkp.value 1 (polyToWkp U hUb 1 q)) x = 0 := hz
      rw [hsubx, Pi.sub_apply, hux, hqx] at hz'
      simpa only [g, hc x] using hz'
    obtain ⟨x₀, hx₀, hc0⟩ := exists_mem_openBox_of_ae (fun _ : Fin 1 ↦ zero_lt_one)
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (le_sup_left : B₀ ≤ U))
        hae_diff)
    obtain ⟨x₁, hx₁, hc1⟩ := exists_mem_openBox_of_ae
      (a := fun _ : Fin 1 ↦ (2 : ℝ)) (b := fun _ : Fin 1 ↦ (3 : ℝ)) (fun _ ↦ by norm_num)
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (le_sup_right : B₁ ≤ U))
        hae_diff)
    have hx₀_lt : x₀ 0 < 3 / 2 := by linarith [(mem_openBox_iff.mp hx₀ 0).2]
    have hx₁_nlt : ¬ x₁ 0 < 3 / 2 := by linarith [(mem_openBox_iff.mp hx₁ 0).1]
    simp only [f, hx₀_lt, hx₁_nlt, ↓reduceIte] at hc0 hc1
    linarith

end Witnesses

end FiniteElement

end
