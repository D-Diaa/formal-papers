module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddBlock

/-!
# Intertwining of the Spinor Quasi-$R$-Matrix $\Theta_{M, S}$

We complete the proof that for every finite-dimensional $U_q(\mathfrak{so}_{2r+1})$-module $M$
over a commutative ring $R$ with `SoOddQReg s`, the spinor quasi-$R$-matrix
$\Theta_{M, S} = \Theta^{(0)} \cdots \Theta^{(r-1)}$ intertwines the standard and twisted
coproducts for all $0 \le k < r$, and package $c_{M, S} = \tau_{M, S} D_{M, S} \Theta_{M, S}$
as an invertible $U_q(\mathfrak{so}_{2r+1})$-module intertwiner `betaMSOfReg`.
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

/-! ### 1. Rank $\ge 2$, $k = 0$ Factorization, Telescoping, and Twice-Lifted Commutation -/

section RankGe2Zero

variable {R : Type*} [CommRing R] {s : Rˣ}

private lemma s4_mul_inv_s4 (s : Rˣ) :
    ((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 4 : Rˣ) : R) = 1 := by
  rw [← Units.val_mul, ← Units.val_one]; congr 1; rw [inv_pow, mul_inv_cancel]

private lemma soOddCm_mul_soOddCp_neg_s4 (s : Rˣ) :
    soOddCm s * soOddCp s * -((s ^ 4 : Rˣ) : R) =
      soOddCp s * ((1 : R) - ((s ^ 4 : Rˣ) : R) * ((s ^ 4 : Rˣ) : R)) := by
  have h := neg_s4_mul_soOddCm s
  calc soOddCm s * soOddCp s * -((s ^ 4 : Rˣ) : R)
      = soOddCp s * (-((s ^ 4 : Rˣ) : R) * soOddCm s) := by ring
    _ = soOddCp s * ((1 : R) - ((s ^ 4 : Rˣ) : R) * ((s ^ 4 : Rˣ) : R)) := by rw [h]

private lemma soOddCp_mul_s4_sub_one (s : Rˣ) :
    soOddCp s * (((s ^ 4 : Rˣ) : R) - 1) = -(soOddCp s * soOddCp s) := by
  rw [soOddCp_def]; ring

private lemma sum_fin_split_mid {α : Type*} [AddCommMonoid α] {r : ℕ} (hr : 2 ≤ r)
    (f : Fin (2 * r - 3) → α) (g1 g2 : ℕ → α) (gm : α)
    (h1 : ∀ t : Fin (2 * r - 3), t.1 < r - 2 → f t = g1 (t.1 + 2))
    (hm : ∀ t : Fin (2 * r - 3), t.1 = r - 2 → f t = gm)
    (h2 : ∀ t : Fin (2 * r - 3), r - 2 < t.1 → f t = g2 (2 * r - 2 - t.1)) :
    ∑ t : Fin (2 * r - 3), f t =
      (∑ j ∈ Finset.Ioo 1 r, g1 j) + gm + (∑ j ∈ Finset.Ioo 1 r, g2 j) := by
  let S1 : Finset (Fin (2 * r - 3)) := Finset.univ.filter fun t ↦ t.1 < r - 2
  let Sm : Finset (Fin (2 * r - 3)) := Finset.univ.filter fun t ↦ t.1 = r - 2
  let S2 : Finset (Fin (2 * r - 3)) := Finset.univ.filter fun t ↦ r - 2 < t.1
  have hpart : (Finset.univ : Finset (Fin (2 * r - 3))) = (S1 ∪ Sm) ∪ S2 := by
    ext t
    have _ := t.isLt
    simp only [S1, Sm, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hd1m : Disjoint S1 Sm := Finset.disjoint_filter.mpr fun t _ hlt heq ↦ by omega
  have hd12 : Disjoint (S1 ∪ Sm) S2 :=
    Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [S1, Sm, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht1 ht2
      omega
  rw [show (∑ t : Fin (2 * r - 3), f t) = ∑ t ∈ (S1 ∪ Sm) ∪ S2, f t by rw [← hpart],
    Finset.sum_union hd12, Finset.sum_union hd1m]
  have hs1 : ∑ t ∈ S1, f t = ∑ j ∈ Finset.Ioo 1 r, g1 j :=
    Finset.sum_bij (fun t _ ↦ t.1 + 2)
      (fun t ht ↦ by simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at ht
                     exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ hab ↦ Fin.ext (by omega))
      (fun j hj ↦ by
        simp only [Finset.mem_Ioo] at hj
        refine ⟨⟨j - 2, by omega⟩, ?_, by dsimp; omega⟩
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun t ht ↦ h1 t (Finset.mem_filter.mp ht).2)
  have hsm : ∑ t ∈ Sm, f t = gm := by
    let mid : Fin (2 * r - 3) := ⟨r - 2, by omega⟩
    have hSm_eq : Sm = {mid} := by
      ext t; simp only [Sm, mid, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
    rw [hSm_eq, Finset.sum_singleton]
    exact hm mid rfl
  have hs2 : ∑ t ∈ S2, f t = ∑ j ∈ Finset.Ioo 1 r, g2 j :=
    Finset.sum_bij (fun t _ ↦ 2 * r - 2 - t.1)
      (fun t ht ↦ by
        have _ := t.isLt
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
      (fun a ha b hb hab ↦ by
        have _ := a.isLt; have _ := b.isLt
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by omega))
      (fun j hj ↦ by
        simp only [Finset.mem_Ioo] at hj
        refine ⟨⟨2 * r - 2 - j, by omega⟩, ?_, by dsimp; omega⟩
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun t ht ↦ h2 t (Finset.mem_filter.mp ht).2)
  rw [hs1, hsm, hs2]

private lemma thetaBlockDiff_zero_split {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) :
    thetaBlockDiff M 0 =
      soOddCm s • (soOddE M 0 ⊗ₖ soOddF (SoOddQMod.spinor r R s) 0) +
      soOddCp s • (soOddEp M 0 1 ⊗ₖ spinorFpHat r R s 0 1) +
      ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB0Op M t ⊗ₖ spinorB0F r R s t) := by
  have hIoo : Finset.Ioo 0 r = insert 1 (Finset.Ioo 1 r) := by
    ext j; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
  have h1_not : (1 : ℕ) ∉ Finset.Ioo 1 r := by simp
  rw [thetaBlockDiff_def, hIoo, Finset.sum_insert h1_not, Finset.sum_insert h1_not,
    soOddEm_succ M (by omega), spinorFm_succ s (by omega)]
  have hB0 : ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB0Op M t ⊗ₖ spinorB0F r R s t) =
      (∑ j ∈ Finset.Ioo 1 r, soOddCm s • (soOddEm M 0 j ⊗ₖ spinorFm r R s 0 j)) +
      soOddCs s • (soOddEs M 0 ⊗ₖ spinorFs r R s 0) +
      (∑ j ∈ Finset.Ioo 1 r, soOddCp s • (soOddEp M 0 j ⊗ₖ spinorFpHat r R s 0 j)) :=
    sum_fin_split_mid hr _ _ _ _
      (fun t ht ↦ by rw [soOddBCoef_of_lt s ht, soOddB0Op_of_lt M ht, spinorB0F_of_lt s ht])
      (fun t ht ↦ by rw [soOddBCoef_mid s ht, soOddB0Op_mid M ht, spinorB0F_mid s ht])
      (fun t ht ↦ by rw [soOddBCoef_of_gt s ht, soOddB0Op_of_gt M ht, spinorB0F_of_gt s ht])
  rw [hB0]; abel

private lemma thetaBlockDiff_one_eq_B1 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) :
    thetaBlockDiff M 1 =
      ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB1Op M t ⊗ₖ spinorB1F r R s t) := by
  rw [thetaBlockDiff_def]
  exact (sum_fin_split_mid hr _ _ _ _
    (fun t ht ↦ by rw [soOddBCoef_of_lt s ht, soOddB1Op_of_lt M ht, spinorB1F_of_lt s ht])
    (fun t ht ↦ by rw [soOddBCoef_mid s ht, soOddB1Op_mid M ht, spinorB1F_mid s ht])
    (fun t ht ↦ by rw [soOddBCoef_of_gt s ht, soOddB1Op_of_gt M ht, spinorB1F_of_gt s ht])).symm

private lemma thetaBlock_zero_mul_one_factor {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) :
    let U := soOddCm s • (soOddE M 0 ⊗ₖ soOddF (SoOddQMod.spinor r R s) 0)
    let P := soOddCp s • (soOddEp M 0 1 ⊗ₖ spinorFpHat r R s 0 1)
    let B0 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB0Op M t ⊗ₖ spinorB0F r R s t)
    let B1 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB1Op M t ⊗ₖ spinorB1F r R s t)
    thetaBlock M 0 * thetaBlock M 1 = (1 + U) * (1 + (B0 + B1) + (P + B0 * B1)) := by
  intro U P B0 B1
  have hUP : U * P = 0 := by
    simp only [U, P, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul,
      f0_mul_spinorFpHat01 s hr, Matrix.kronecker_zero, smul_zero]
  have hUB0 : U * B0 = 0 := by
    simp only [U, B0, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [f0_mul_spinorB0F s hr t, Matrix.kronecker_zero, smul_zero, smul_zero]
  have hPB1 : P * B1 = 0 := by
    simp only [P, B1, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [spinorFpHat01_mul_spinorB1F s hr t, Matrix.kronecker_zero, smul_zero, smul_zero]
  rw [thetaBlock_def, thetaBlock_def, thetaBlockDiff_zero_split M hr, thetaBlockDiff_one_eq_B1 M hr]
  change (1 + (U + P + B0)) * (1 + B1) = (1 + U) * (1 + (B0 + B1) + (P + B0 * B1))
  calc (1 + (U + P + B0)) * (1 + B1)
      = 1 + U + P + B0 + B1 + U * B1 + P * B1 + B0 * B1 := by noncomm_ring
    _ = 1 + U + P + B0 + B1 + U * B1 + B0 * B1 := by rw [hPB1, add_zero]
    _ = 1 + (B0 + B1) + (P + B0 * B1) + U + (U * B0 + U * B1) + (U * P + (U * B0) * B1) := by
        rw [hUB0, hUP, zero_mul, zero_add, add_zero, add_zero]; abel
    _ = (1 + U) * (1 + (B0 + B1) + (P + B0 * B1)) := by noncomm_ring

private lemma t0_intertwine_dE0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) :
    let U := soOddCm s • (soOddE M 0 ⊗ₖ soOddF (SoOddQMod.spinor r R s) 0)
    soOddTdE M 0 * (1 + U) = (1 + U) * soOddDE M 0 := by
  intro U
  rw [soOddTdE_def, soOddDE_def]
  refine sl2_t0_intertwine_e (soOddCm s) _ _ _ _ _ ?_ ?_
  · rw [soOddF_spinor_lt s hr, soOddK_spinor_lt s hr, soOddKInv_spinor_lt s hr,
      monomialMat_mul_diagonal, diagonal_mul_monomialMat]
    refine monomialMat_congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) fun x hx ↦ ?_
    simp [hx.1, hx.2, spinorSet2_apply]
  · have h := qComm_eOp_fOp_self (SoOddQMod.spinor r R s) (k := 0) (by omega)
    rw [qComm_def, one_smul] at h
    have hs := soOddCm_smul_hOp_lt (SoOddQMod.spinor r R s) (k := 0) hr
    rw [← h] at hs
    calc soOddCm s • (soOddF (SoOddQMod.spinor r R s) 0 * soOddE (SoOddQMod.spinor r R s) 0 -
            soOddE (SoOddQMod.spinor r R s) 0 * soOddF (SoOddQMod.spinor r R s) 0)
        = -(soOddCm s • (soOddE (SoOddQMod.spinor r R s) 0 * soOddF (SoOddQMod.spinor r R s) 0 -
            soOddF (SoOddQMod.spinor r R s) 0 * soOddE (SoOddQMod.spinor r R s) 0)) := by
            rw [← smul_neg, neg_sub]
      _ = soOddKInv (SoOddQMod.spinor r R s) 0 - soOddK (SoOddQMod.spinor r R s) 0 := by
            rw [hs, neg_sub]

private lemma t0_intertwine_dF0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) :
    let U := soOddCm s • (soOddE M 0 ⊗ₖ soOddF (SoOddQMod.spinor r R s) 0)
    soOddTdF M 0 * (1 + U) = (1 + U) * soOddDF M 0 := by
  intro U
  rw [soOddTdF_def, soOddDF_def]
  refine sl2_t0_intertwine_f (soOddCm s) _ _ _ _ _ ?_ ?_
  · rw [← spinorFm_succ s hr]
    exact isBlockIOp_mul_eq_zero (isBlockIOp_spinorFm r 0 1 s) (isBlockIOp_spinorFm r 0 1 s)
  · have h := qComm_eOp_fOp_self M (k := 0) (by omega)
    rw [qComm_def, one_smul] at h
    have hs := soOddCm_smul_hOp_lt M (k := 0) hr
    rwa [← h] at hs

private lemma b0_add_b1_comm_dE0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) :
    let B0 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB0Op M t ⊗ₖ spinorB0F r R s t)
    let B1 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB1Op M t ⊗ₖ spinorB1F r R s t)
    qComm (1 : R) (B0 + B1) (soOddDE M 0) = 0 := by
  intro B0 B1
  rw [qComm_add_left, qComm_sum_left, qComm_sum_left, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [qComm_smul_left, qComm_smul_left, ← smul_add, soOddDE_def]
  have hK0 : soOddK (SoOddQMod.spinor r R s) 0 * spinorB0F r R s t =
      ((s⁻¹ ^ 4 : Rˣ) : R) • (spinorB0F r R s t * soOddK (SoOddQMod.spinor r R s) 0) := by
    rw [spinorB0F_mul_k0 s hr t, smul_smul, mul_comm ((s⁻¹ ^ 4 : Rˣ) : R), s4_mul_inv_s4, one_smul]
  have hterm0 : qComm (1 : R) (soOddB0Op M t ⊗ₖ spinorB0F r R s t)
        (soOddE M 0 ⊗ₖ soOddK (SoOddQMod.spinor r R s) 0 +
          (1 : Matrix ι ι R) ⊗ₖ soOddE (SoOddQMod.spinor r R s) 0) =
      soOddB0Op M t ⊗ₖ (soOddK (SoOddQMod.spinor r R s) 0 * spinorB1F r R s t) := by
    rw [kronecker_qComm_e _ _ _ _ _ _ hK0, soOddB0Op_qComm_e0 M hr t, spinorB0F_comm_e0 s hr t,
      Matrix.zero_kronecker, zero_add]
  have hterm1 : qComm (1 : R) (soOddB1Op M t ⊗ₖ spinorB1F r R s t)
        (soOddE M 0 ⊗ₖ soOddK (SoOddQMod.spinor r R s) 0 +
          (1 : Matrix ι ι R) ⊗ₖ soOddE (SoOddQMod.spinor r R s) 0) =
      -(soOddB0Op M t ⊗ₖ (soOddK (SoOddQMod.spinor r R s) 0 * spinorB1F r R s t)) := by
    simp only [qComm_def, one_smul, mul_add, add_mul, ← Matrix.mul_kronecker_mul,
      spinorB1F_mul_k0 s hr t, spinorB1F_mul_e0 s hr t, e0_mul_spinorB1F s hr t,
      Matrix.kronecker_zero, add_zero, Matrix.kronecker_smul]
    rw [soOddB0Op_eq_qComm M hr t, qComm_def, sub_kronecker, Matrix.smul_kronecker, neg_sub]
  rw [hterm0, hterm1, add_neg_cancel, smul_zero]

private lemma b0_add_b1_comm_dF0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) :
    let B0 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB0Op M t ⊗ₖ spinorB0F r R s t)
    let B1 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB1Op M t ⊗ₖ spinorB1F r R s t)
    qComm (1 : R) (B0 + B1) (soOddDF M 0) = 0 := by
  intro B0 B1
  rw [qComm_add_left, qComm_sum_left, qComm_sum_left, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [qComm_smul_left, qComm_smul_left, ← smul_add, soOddDF_def]
  have hterm0 : qComm (1 : R) (soOddB0Op M t ⊗ₖ spinorB0F r R s t)
        (soOddF M 0 ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R) +
          soOddKInv M 0 ⊗ₖ soOddF (SoOddQMod.spinor r R s) 0) =
      -((soOddB1Op M t * soOddKInv M 0) ⊗ₖ spinorB0F r R s t) := by
    simp only [qComm_def, one_smul, mul_add, add_mul, ← Matrix.mul_kronecker_mul,
      mul_one, one_mul, spinorB0F_mul_f0 s hr t, f0_mul_spinorB0F s hr t,
      Matrix.kronecker_zero, add_zero]
    rw [← sub_kronecker]
    have h := soOddB0Op_comm_f0 M hr t
    rw [qComm_def, one_smul] at h
    rw [h, neg_kronecker]
  have hterm1 : qComm (1 : R) (soOddB1Op M t ⊗ₖ spinorB1F r R s t)
        (soOddF M 0 ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R) +
          soOddKInv M 0 ⊗ₖ soOddF (SoOddQMod.spinor r R s) 0) =
      (soOddB1Op M t * soOddKInv M 0) ⊗ₖ spinorB0F r R s t := by
    simp only [qComm_def, one_smul, mul_add, add_mul, ← Matrix.mul_kronecker_mul,
      mul_one, one_mul, kInvOp_zero_mul_soOddB1Op M hr t, Matrix.smul_kronecker]
    have h1 := (qComm_one_eq_zero_iff (R := R) _ _).mp (soOddB1Op_comm_f0 M hr t)
    have h2 := spinorB1F_qComm_f0 s hr t
    rw [qComm_def] at h2
    rw [h1, ← Matrix.kronecker_smul]
    calc (soOddF M 0 * soOddB1Op M t) ⊗ₖ spinorB1F r R s t +
            (soOddB1Op M t * soOddKInv M 0) ⊗ₖ
              (spinorB1F r R s t * soOddF (SoOddQMod.spinor r R s) 0) -
          ((soOddF M 0 * soOddB1Op M t) ⊗ₖ spinorB1F r R s t +
            (soOddB1Op M t * soOddKInv M 0) ⊗ₖ
              (((s ^ 4 : Rˣ) : R) • (soOddF (SoOddQMod.spinor r R s) 0 * spinorB1F r R s t)))
        = (soOddB1Op M t * soOddKInv M 0) ⊗ₖ
            (spinorB1F r R s t * soOddF (SoOddQMod.spinor r R s) 0 -
              ((s ^ 4 : Rˣ) : R) • (soOddF (SoOddQMod.spinor r R s) 0 * spinorB1F r R s t)) := by
            rw [kronecker_sub]; abel
      _ = (soOddB1Op M t * soOddKInv M 0) ⊗ₖ spinorB0F r R s t := by rw [h2]
  rw [hterm0, hterm1, neg_add_cancel, smul_zero]

private lemma kronecker_pair01_qComm_dE0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) (A : Matrix ι ι R)
    {Z : Matrix (Fin r → Bool) (Fin r → Bool) R} (hZ : IsPair01Op r Z) :
    qComm (1 : R) (A ⊗ₖ Z) (soOddDE M 0) = qComm (1 : R) A (soOddE M 0) ⊗ₖ Z := by
  rw [soOddDE_def]
  simp only [qComm_def, one_smul, mul_add, add_mul, ← Matrix.mul_kronecker_mul,
    isPair01Op_mul_k0 s hr hZ, k0_mul_isPair01Op s hr hZ,
    isPair01Op_mul_e0 s hr hZ, e0_mul_isPair01Op s hr hZ,
    Matrix.kronecker_zero, add_zero, sub_kronecker]

private lemma kronecker_pair01_qComm_dF0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) (A : Matrix ι ι R)
    {Z : Matrix (Fin r → Bool) (Fin r → Bool) R} (hZ : IsPair01Op r Z) :
    qComm (1 : R) (A ⊗ₖ Z) (soOddDF M 0) = qComm (1 : R) A (soOddF M 0) ⊗ₖ Z := by
  rw [soOddDF_def]
  simp only [qComm_def, one_smul, mul_add, add_mul, ← Matrix.mul_kronecker_mul,
    mul_one, one_mul, isPair01Op_mul_f0 s hr hZ, f0_mul_isPair01Op s hr hZ,
    Matrix.kronecker_zero, add_zero, sub_kronecker]

private lemma qComm_mul_e0_from_rel {A : Type*} [Ring A] [Algebra R A] (s : Rˣ)
    {a b e c : A} (ha : qComm (((s⁻¹ ^ 4 : Rˣ) : R)) a e = 0)
    (hb : qComm (((s⁻¹ ^ 4 : Rˣ) : R)) e b = c) :
    qComm (1 : R) (a * b) e = -((s ^ 4 : Rˣ) : R) • (a * c) := by
  have hu : ((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 4 : Rˣ) : R) = 1 := s4_mul_inv_s4 s
  have ha' : a * e = ((s⁻¹ ^ 4 : Rˣ) : R) • (e * a) := sub_eq_zero.mp ha
  have hb' : b * e = ((s ^ 4 : Rˣ) : R) • (e * b - c) := by
    have h1 : ((s⁻¹ ^ 4 : Rˣ) : R) • (b * e) = e * b - c := by
      rw [← hb, qComm_def]; abel
    calc b * e = (((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 4 : Rˣ) : R)) • (b * e) := by rw [hu, one_smul]
      _ = ((s ^ 4 : Rˣ) : R) • (e * b - c) := by rw [mul_smul, h1]
  rw [qComm_def, one_smul, mul_assoc a b e, hb', mul_smul_comm, mul_sub, ← mul_assoc a e b, ha',
    smul_mul_assoc, smul_sub, smul_smul, hu, one_smul, mul_assoc, sub_sub_cancel_left, neg_smul]

private lemma soOddB0Op_mul_B1Op_comm_e0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) (a b : Fin (2 * r - 3)) :
    qComm (1 : R) (soOddB0Op M a * soOddB1Op M b) (soOddE M 0) =
      -((s ^ 4 : Rˣ) : R) • (soOddB0Op M a * soOddB0Op M b) :=
  qComm_mul_e0_from_rel s (soOddB0Op_qComm_e0 M hr a) (soOddB0Op_eq_qComm M hr b).symm

private lemma soOddB0Op_mul_B1Op_comm_f0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) (a b : Fin (2 * r - 3)) :
    qComm (1 : R) (soOddB0Op M a * soOddB1Op M b) (soOddF M 0) =
      -((s ^ 4 : Rˣ) : R) • (soOddB1Op M a * soOddB1Op M b * soOddKInv M 0) := by
  have h1 := soOddB0Op_comm_f0 M hr a
  have h2 := (qComm_one_eq_zero_iff (R := R) _ _).mp (soOddB1Op_comm_f0 M hr b)
  rw [qComm_def, one_smul] at h1 ⊢
  calc soOddB0Op M a * soOddB1Op M b * soOddF M 0 - soOddF M 0 * (soOddB0Op M a * soOddB1Op M b)
      = (soOddB0Op M a * soOddF M 0 - soOddF M 0 * soOddB0Op M a) * soOddB1Op M b := by
        rw [sub_mul, mul_assoc (soOddB0Op M a), h2, mul_assoc (soOddF M 0), mul_assoc]
    _ = -(soOddB1Op M a * (soOddKInv M 0 * soOddB1Op M b)) := by rw [h1, neg_mul, mul_assoc]
    _ = -((s ^ 4 : Rˣ) : R) • (soOddB1Op M a * soOddB1Op M b * soOddKInv M 0) := by
        rw [kInvOp_zero_mul_soOddB1Op M hr b, mul_smul_comm, ← mul_assoc, neg_smul]

private lemma soOddEp_zero_one_comm_e0_r2 {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod 2 R s ι) :
    qComm (1 : R) (soOddEp M 0 1) (soOddE M 0) =
      -((((s ^ 4 : Rˣ) : R) - 1) • (soOddEs M 0 * soOddEs M 0)) := by
  have hep : soOddEp M 0 1 = soOddEs M 0 * soOddE M 1 - soOddE M 1 * soOddEs M 0 := by
    have h := soOddEp_last M (i := 0) (by omega)
    rw [show (2 : ℕ) - 1 = 1 from rfl, qComm_def, one_smul] at h
    exact h
  rw [hep, qComm_def, one_smul]
  have h1 : qComm (1 : R) (soOddEs M 0 * soOddE M 1) (soOddE M 0) =
      -((s ^ 4 : Rˣ) : R) • (soOddEs M 0 * soOddEs M 0) :=
    qComm_mul_e0_from_rel s (soOddEs_qComm_e0 M (by omega))
      (by rw [soOddEs_step M (by omega), soOddEs_last M (by omega)])
  have h2 : qComm (1 : R) (soOddE M 1 * soOddEs M 0) (soOddE M 0) =
      -(soOddEs M 0 * soOddEs M 0) := by
    have hu := s4_mul_inv_s4 s
    have hes : soOddEs M 0 * soOddE M 0 = ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddE M 0 * soOddEs M 0) :=
      sub_eq_zero.mp (soOddEs_qComm_e0 M (by omega))
    have he1 : soOddE M 1 * soOddE M 0 =
        ((s ^ 4 : Rˣ) : R) • (soOddE M 0 * soOddE M 1 - soOddEs M 0) := by
      have h := soOddEs_step M (i := 0) (by omega)
      rw [soOddEs_last M (by omega), qComm_def] at h
      have h' : ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddE M 1 * soOddE M 0) =
          soOddE M 0 * soOddE M 1 - soOddEs M 0 := by rw [h]; abel
      calc soOddE M 1 * soOddE M 0
          = (((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 4 : Rˣ) : R)) • (soOddE M 1 * soOddE M 0) := by
              rw [hu, one_smul]
        _ = ((s ^ 4 : Rˣ) : R) • (soOddE M 0 * soOddE M 1 - soOddEs M 0) := by rw [mul_smul, h']
    rw [qComm_def, one_smul, mul_assoc, hes, mul_smul_comm, ← mul_assoc, he1, smul_mul_assoc,
      smul_smul, mul_comm ((s⁻¹ ^ 4 : Rˣ) : R), hu, one_smul, sub_mul, mul_assoc,
      sub_sub_cancel_left]
  rw [qComm_def, one_smul] at h1 h2
  calc (soOddEs M 0 * soOddE M 1 - soOddE M 1 * soOddEs M 0) * soOddE M 0 -
          soOddE M 0 * (soOddEs M 0 * soOddE M 1 - soOddE M 1 * soOddEs M 0)
      = (soOddEs M 0 * soOddE M 1 * soOddE M 0 - soOddE M 0 * (soOddEs M 0 * soOddE M 1)) -
          (soOddE M 1 * soOddEs M 0 * soOddE M 0 - soOddE M 0 * (soOddE M 1 * soOddEs M 0)) := by
          noncomm_ring
    _ = -((s ^ 4 : Rˣ) : R) • (soOddEs M 0 * soOddEs M 0) - -(soOddEs M 0 * soOddEs M 0) := by
          rw [h1, h2]
    _ = -((((s ^ 4 : Rˣ) : R) - 1) • (soOddEs M 0 * soOddEs M 0)) := by
          rw [sub_smul, one_smul, neg_sub, sub_neg_eq_add, neg_smul]; abel

private lemma soOddEp_zero_one_comm_e0_ge3 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 3 ≤ r) :
    qComm (1 : R) (soOddEp M 0 1) (soOddE M 0) =
      -(((s ^ 4 : Rˣ) : R) • (soOddEp M 0 2 * soOddEm M 0 2) -
        ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddEm M 0 2 * soOddEp M 0 2)) := by
  rw [soOddEp_step M (by omega) (by omega), qComm_def, one_smul, qComm_def]
  have h1 : qComm (1 : R) (soOddEp M 0 2 * soOddE M 1) (soOddE M 0) =
      -((s ^ 4 : Rˣ) : R) • (soOddEp M 0 2 * soOddEm M 0 2) :=
    qComm_mul_e0_from_rel s (soOddEp_qComm_e0 M (by omega) (by omega))
      (by rw [soOddEm_step M (by omega) (by omega), soOddEm_succ M (by omega)])
  have h2 : qComm (1 : R) (soOddE M 1 * soOddEp M 0 2) (soOddE M 0) =
      -(soOddEm M 0 2 * soOddEp M 0 2) := by
    have hu := s4_mul_inv_s4 s
    have hep : soOddEp M 0 2 * soOddE M 0 =
        ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddE M 0 * soOddEp M 0 2) :=
      sub_eq_zero.mp (soOddEp_qComm_e0 M (by omega) (by omega))
    have he1 : soOddE M 1 * soOddE M 0 =
        ((s ^ 4 : Rˣ) : R) • (soOddE M 0 * soOddE M 1 - soOddEm M 0 2) := by
      have h := soOddEm_step M (i := 0) (j := 2) (by omega) (by omega)
      rw [soOddEm_succ M (by omega), qComm_def] at h
      have h' : ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddE M 1 * soOddE M 0) =
          soOddE M 0 * soOddE M 1 - soOddEm M 0 2 := by rw [h]; abel
      calc soOddE M 1 * soOddE M 0
          = (((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 4 : Rˣ) : R)) • (soOddE M 1 * soOddE M 0) := by
              rw [hu, one_smul]
        _ = ((s ^ 4 : Rˣ) : R) • (soOddE M 0 * soOddE M 1 - soOddEm M 0 2) := by rw [mul_smul, h']
    rw [qComm_def, one_smul, mul_assoc, hep, mul_smul_comm, ← mul_assoc, he1, smul_mul_assoc,
      smul_smul, mul_comm ((s⁻¹ ^ 4 : Rˣ) : R), hu, one_smul, sub_mul, mul_assoc,
      sub_sub_cancel_left]
  rw [qComm_def, one_smul] at h1 h2
  calc (soOddEp M 0 2 * soOddE M 1 - ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddE M 1 * soOddEp M 0 2)) *
          soOddE M 0 -
        soOddE M 0 * (soOddEp M 0 2 * soOddE M 1 -
          ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddE M 1 * soOddEp M 0 2))
      = (soOddEp M 0 2 * soOddE M 1 * soOddE M 0 - soOddE M 0 * (soOddEp M 0 2 * soOddE M 1)) -
          ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddE M 1 * soOddEp M 0 2 * soOddE M 0 -
            soOddE M 0 * (soOddE M 1 * soOddEp M 0 2)) := by
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    _ = -((s ^ 4 : Rˣ) : R) • (soOddEp M 0 2 * soOddEm M 0 2) -
          ((s⁻¹ ^ 4 : Rˣ) : R) • -(soOddEm M 0 2 * soOddEp M 0 2) := by rw [h1, h2]
    _ = -(((s ^ 4 : Rˣ) : R) • (soOddEp M 0 2 * soOddEm M 0 2) -
          ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddEm M 0 2 * soOddEp M 0 2)) := by
          rw [smul_neg, sub_neg_eq_add, neg_sub, neg_smul]; abel

/-- Unified pair-sum telescoping identity used for both $E_0$ (Block 0) and $F_0$ (Block 1). -/
private theorem soOdd_pairSum_eq_zero {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hr : 2 ≤ r) (Em' Ep' : ℕ → Matrix ι ι R) (Es' : Matrix ι ι R)
    (X : Fin (2 * r - 3) → Matrix ι ι R)
    (hX_lt : ∀ t : Fin (2 * r - 3), t.1 < r - 2 → X t = Em' (t.1 + 2))
    (hX_mid : ∀ t : Fin (2 * r - 3), t.1 = r - 2 → X t = Es')
    (hX_gt : ∀ t : Fin (2 * r - 3), r - 2 < t.1 → X t = Ep' (2 * r - 2 - t.1))
    (hq : ∀ a b : Fin (2 * r - 3), a.1 < b.1 → a.1 + b.1 ≠ 2 * r - 4 →
      qComm ((s ^ 4 : Rˣ) : R) (X a) (X b) = 0)
    (hbase : 3 ≤ r → qComm (1 : R) (Em' (r - 1)) (Ep' (r - 1)) =
      (((s ^ 4 : Rˣ) : R) - 1) • (Es' * Es'))
    (hstep : ∀ j, 2 ≤ j → j + 1 < r →
      qComm (1 : R) (Em' j) (Ep' j) =
        ((s ^ 4 : Rˣ) : R) • (Ep' (j + 1) * Em' (j + 1)) -
          ((s⁻¹ ^ 4 : Rˣ) : R) • (Em' (j + 1) * Ep' (j + 1))) :
    let T : ℕ → Matrix ι ι R := fun m ↦
      if m < r then
        ((s ^ 4 : Rˣ) : R) • (Ep' m * Em' m) - ((s⁻¹ ^ 4 : Rˣ) : R) • (Em' m * Ep' m)
      else
        (((s ^ 4 : Rˣ) : R) - 1) • (Es' * Es')
    (soOddCp s • (-T 2)) ⊗ₖ spinorFpHat r R s 0 1 +
      ∑ a : Fin (2 * r - 3), ∑ b : Fin (2 * r - 3),
        (soOddBCoef r s a * soOddBCoef r s b * -((s ^ 4 : Rˣ) : R)) •
          ((X a * X b) ⊗ₖ (spinorB0F r R s a * spinorB1F r R s b)) = 0 := by
  intro T
  let F : Fin (2 * r - 3) × Fin (2 * r - 3) →
      Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R := fun p ↦
    (soOddBCoef r s p.1 * soOddBCoef r s p.2 * -((s ^ 4 : Rˣ) : R)) •
      ((X p.1 * X p.2) ⊗ₖ (spinorB0F r R s p.1 * spinorB1F r R s p.2))
  have hdouble : (∑ a : Fin (2 * r - 3), ∑ b : Fin (2 * r - 3), F (a, b)) =
      ∑ p : Fin (2 * r - 3) × Fin (2 * r - 3), F p := (Fintype.sum_prod_type F).symm
  change (soOddCp s • (-T 2)) ⊗ₖ spinorFpHat r R s 0 1 +
      ∑ a : Fin (2 * r - 3), ∑ b : Fin (2 * r - 3), F (a, b) = 0
  rw [hdouble]
  let Scomp : Finset (Fin (2 * r - 3) × Fin (2 * r - 3)) :=
    Finset.univ.filter fun p ↦ p.1.1 + p.2.1 = 2 * r - 4
  let Snc : Finset (Fin (2 * r - 3) × Fin (2 * r - 3)) :=
    Finset.univ.filter fun p ↦ p.1.1 + p.2.1 ≠ 2 * r - 4
  have hnc_zero : ∑ p ∈ Snc, F p = 0 := by
    let Slt := Snc.filter fun p ↦ p.1.1 < p.2.1
    let Seq := Snc.filter fun p ↦ p.1.1 = p.2.1
    let Sgt := Snc.filter fun p ↦ p.2.1 < p.1.1
    have hpart : Snc = (Slt ∪ Seq) ∪ Sgt := by
      ext p; by_cases hp : p ∈ Snc <;> simp [Slt, Seq, Sgt, hp]; omega
    have hd1 : Disjoint Slt Seq := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd2 : Disjoint (Slt ∪ Seq) Sgt := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Slt, Seq, Sgt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
    have hSeq : ∑ p ∈ Seq, F p = 0 := Finset.sum_eq_zero fun p hp ↦ by
      simp only [Seq, Snc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have heq : p.2 = p.1 := Fin.ext hp.2.symm
      rw [show F p = (soOddBCoef r s p.1 * soOddBCoef r s p.2 * -((s ^ 4 : Rˣ) : R)) •
        ((X p.1 * X p.2) ⊗ₖ (spinorB0F r R s p.1 * spinorB1F r R s p.2)) from rfl, heq,
        spinorB0F_mul_spinorB1F_diag s hr (by omega), Matrix.kronecker_zero, smul_zero]
    have hSgt : ∑ p ∈ Sgt, F p = ∑ p ∈ Slt, F p.swap :=
      Finset.sum_bij (fun p _ ↦ p.swap)
        (fun p hp ↦ by
          simp only [Sgt, Slt, Snc, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.fst_swap, Prod.snd_swap] at hp ⊢
          exact ⟨by omega, hp.2⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun p hp ↦ ⟨p.swap, by
          simp only [Sgt, Slt, Snc, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.fst_swap, Prod.snd_swap] at hp ⊢
          exact ⟨by omega, hp.2⟩, Prod.swap_swap p⟩)
        (fun p _ ↦ by rw [Prod.swap_swap])
    rw [hSeq, add_zero, hSgt, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Slt, Snc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    change (soOddBCoef r s p.1 * soOddBCoef r s p.2 * -((s ^ 4 : Rˣ) : R)) •
        ((X p.1 * X p.2) ⊗ₖ (spinorB0F r R s p.1 * spinorB1F r R s p.2)) +
      (soOddBCoef r s p.2 * soOddBCoef r s p.1 * -((s ^ 4 : Rˣ) : R)) •
        ((X p.2 * X p.1) ⊗ₖ (spinorB0F r R s p.2 * spinorB1F r R s p.1)) = 0
    rw [spinorB0F_mul_spinorB1F_swap s hr hp.2 hp.1, Matrix.kronecker_smul,
      mul_comm (soOddBCoef r s p.2), ← smul_add, ← Matrix.smul_kronecker,
      ← Matrix.add_kronecker, neg_smul, ← sub_eq_add_neg, ← qComm_def, hq p.1 p.2 hp.2 hp.1,
      Matrix.zero_kronecker, smul_zero]
  have hsplit : ∑ p : Fin (2 * r - 3) × Fin (2 * r - 3), F p = ∑ p ∈ Scomp, F p := by
    have hu : (Finset.univ : Finset (Fin (2 * r - 3) × Fin (2 * r - 3))) = Scomp ∪ Snc := by
      ext p; simp [Scomp, Snc, em]
    have hd : Disjoint Scomp Snc := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [show (∑ p : Fin (2 * r - 3) × Fin (2 * r - 3), F p) = ∑ p ∈ Scomp ∪ Snc, F p by
      rw [← hu], Finset.sum_union hd, hnc_zero, add_zero]
  rw [hsplit]
  let compOf : Fin (2 * r - 3) → Fin (2 * r - 3) := fun a ↦ ⟨2 * r - 4 - a.1, by omega⟩
  have hcomp_eq : ∑ p ∈ Scomp, F p = ∑ a : Fin (2 * r - 3), F (a, compOf a) :=
    Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [Scomp, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (Fin.ext (by have hv := congrArg Fin.val h; omega)))
      (fun a _ ↦ ⟨(a, compOf a), by have _ := a.isLt; simp [Scomp, compOf]; omega, rfl⟩)
      (fun p hp ↦ by
        simp only [Scomp, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        congr 1; exact Prod.ext rfl (Fin.ext (by simp [compOf]; omega)))
  rw [hcomp_eq]
  let pairL : ℕ → Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R := fun j ↦
    (soOddCp s * ((1 : R) - ((s ^ 4 : Rˣ) : R) * ((s ^ 4 : Rˣ) : R))) •
      ((Em' j * Ep' j) ⊗ₖ (spinorFm r R s 0 j * spinorFpHat r R s 1 j))
  let pairR : ℕ → Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R := fun j ↦
    (soOddCp s * ((1 : R) - ((s ^ 4 : Rˣ) : R) * ((s ^ 4 : Rˣ) : R))) •
      ((Ep' j * Em' j) ⊗ₖ (spinorFpHat r R s 0 j * spinorFm r R s 1 j))
  let midTerm : Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R :=
    (-(soOddCp s * soOddCp s)) • ((Es' * Es') ⊗ₖ (spinorFs r R s 0 * spinorFs r R s 1))
  have hcomp_split : ∑ a : Fin (2 * r - 3), F (a, compOf a) =
      (∑ j ∈ Finset.Ioo 1 r, pairL j) + midTerm + (∑ j ∈ Finset.Ioo 1 r, pairR j) :=
    sum_fin_split_mid hr _ pairL pairR midTerm
      (fun t ht ↦ by
        have hct : r - 2 < (compOf t).1 := by simp [compOf]; omega
        have hcj : 2 * r - 2 - (compOf t).1 = t.1 + 2 := by simp [compOf]; omega
        change (soOddBCoef r s t * soOddBCoef r s (compOf t) * -((s ^ 4 : Rˣ) : R)) •
          ((X t * X (compOf t)) ⊗ₖ (spinorB0F r R s t * spinorB1F r R s (compOf t))) = _
        rw [soOddBCoef_of_lt s ht, soOddBCoef_of_gt s hct, hX_lt t ht, hX_gt (compOf t) hct,
          spinorB0F_of_lt s ht, spinorB1F_of_gt s hct, hcj, soOddCm_mul_soOddCp_neg_s4])
      (fun t ht ↦ by
        have hct : (compOf t).1 = r - 2 := by simp [compOf]; omega
        change (soOddBCoef r s t * soOddBCoef r s (compOf t) * -((s ^ 4 : Rˣ) : R)) •
          ((X t * X (compOf t)) ⊗ₖ (spinorB0F r R s t * spinorB1F r R s (compOf t))) = _
        rw [soOddBCoef_mid s ht, soOddBCoef_mid s hct, hX_mid t ht, hX_mid (compOf t) hct,
          spinorB0F_mid s ht, spinorB1F_mid s hct,
          show soOddCs s * soOddCs s * -((s ^ 4 : Rˣ) : R) =
            -((s ^ 4 : Rˣ) : R) * (soOddCs s * soOddCs s) by ring, neg_s4_mul_soOddCs_sq])
      (fun t ht ↦ by
        have hct : (compOf t).1 < r - 2 := by simp [compOf]; omega
        have hcj : (compOf t).1 + 2 = 2 * r - 2 - t.1 := by have _ := t.isLt; simp [compOf]; omega
        change (soOddBCoef r s t * soOddBCoef r s (compOf t) * -((s ^ 4 : Rˣ) : R)) •
          ((X t * X (compOf t)) ⊗ₖ (spinorB0F r R s t * spinorB1F r R s (compOf t))) = _
        rw [soOddBCoef_of_gt s ht, soOddBCoef_of_lt s hct, hX_gt t ht, hX_lt (compOf t) hct,
          spinorB0F_of_gt s ht, spinorB1F_of_lt s hct, hcj, mul_comm (soOddCp s),
          soOddCm_mul_soOddCp_neg_s4])
  rw [hcomp_split]
  let teleMat : ℕ → Matrix (Fin r → Bool) (Fin r → Bool) R := fun m ↦
    monomialMat (fun x : Fin r → Bool ↦ x ⟨0, by omega⟩ = true ∧ x ⟨1, hr⟩ = true)
      (spinorSet2 r 0 1 false false) (fun x ↦ spinorTeleWt r s x m)
  let tele : ℕ → Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R := fun m ↦
    (soOddCp s • (-T m)) ⊗ₖ teleMat m
  have htele_step : ∀ j, 2 ≤ j → j < r → tele j + (pairL j + pairR j) = tele (j + 1) := by
    intro j hj2 hjr
    have hTj : T j = ((s ^ 4 : Rˣ) : R) • (Ep' j * Em' j) -
        ((s⁻¹ ^ 4 : Rˣ) : R) • (Em' j * Ep' j) := by simp [T, hjr]
    have hqstep : qComm (1 : R) (Em' j) (Ep' j) = T (j + 1) := by
      by_cases hlt : j + 1 < r
      · simp only [T, hlt, ↓reduceIte]; exact hstep j hj2 hlt
      · have hjeq : j = r - 1 := by omega
        subst hjeq
        simp only [T, hlt, ↓reduceIte]; exact hbase (by omega)
    rw [qComm_def, one_smul] at hqstep
    ext ⟨y1, y2⟩ ⟨x1, x2⟩
    simp only [tele, pairL, pairR, teleMat, spinorFm0_mul_spinorFpHat1 s hj2 hjr,
      spinorFpHat0_mul_spinorFm1 s hj2 hjr, Matrix.add_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.neg_apply, smul_eq_mul, monomialMat_apply]
    by_cases hcond : (x2 ⟨0, by omega⟩ = true ∧ x2 ⟨1, hr⟩ = true) ∧
        y2 = spinorSet2 r 0 1 false false x2
    · rcases hcond with ⟨⟨hx0, hx1⟩, hy2⟩
      simp only [hx0, hx1, hy2, true_and, ↓reduceIte]
      have hwt := spinorTeleWt_eq_neg_s4_mul_pair s x2 hjr
      have hs4u := s4_mul_inv_s4 s
      have hT1 : T (j + 1) y1 x1 = (Em' j * Ep' j) y1 x1 - (Ep' j * Em' j) y1 x1 := by
        rw [← hqstep, Matrix.sub_apply]
      cases hxj : x2 ⟨j, hjr⟩
      · have hw1 := spinorTeleWt_succ_false s x2 hj2 hjr hxj
        simp only [reduceCtorEq, false_and, true_and, ↓reduceIte, mul_zero, zero_add,
          hwt, hw1, hTj, hT1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (soOddCp s * (Em' j * Ep' j) y1 x1 *
          spinorTelePairWt r s x2 j) * (-hs4u)
      · have hw1 := spinorTeleWt_succ_true s x2 hj2 hjr hxj
        simp only [reduceCtorEq, false_and, true_and, ↓reduceIte, mul_zero, add_zero,
          hwt, hw1, hTj, hT1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (soOddCp s * (Em' j * Ep' j) y1 x1 *
          spinorTelePairWt r s x2 j) * (-hs4u)
    · have hnotL : ¬((x2 ⟨0, by omega⟩ = true ∧ x2 ⟨1, hr⟩ = true ∧ x2 ⟨j, hjr⟩ = true) ∧
          y2 = spinorSet2 r 0 1 false false x2) := fun h ↦ hcond ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩
      have hnotR : ¬((x2 ⟨0, by omega⟩ = true ∧ x2 ⟨1, hr⟩ = true ∧ x2 ⟨j, hjr⟩ = false) ∧
          y2 = spinorSet2 r 0 1 false false x2) := fun h ↦ hcond ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩
      simp [hcond, hnotL, hnotR]
  have htele_sum : ∀ d, 2 + d ≤ r →
      tele 2 + ∑ j ∈ Finset.Ico 2 (2 + d), (pairL j + pairR j) = tele (2 + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [show 2 + (d + 1) = (2 + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
        ← add_assoc, ih (by omega), htele_step (2 + d) (by omega) (by omega)]
  have hIoo_eq : Finset.Ioo 1 r = Finset.Ico 2 r := by
    ext j; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
  have htele_full := htele_sum (r - 2) (by omega)
  rw [show 2 + (r - 2) = r by omega] at htele_full
  have hstart : (soOddCp s • (-T 2)) ⊗ₖ spinorFpHat r R s 0 1 = tele 2 := by
    simp only [tele, teleMat, spinorFpHat01_eq_monomial s hr]
  have hend : tele r + midTerm = 0 := by
    have hTr : T r = (((s ^ 4 : Rˣ) : R) - 1) • (Es' * Es') := by simp [T]
    simp only [tele, midTerm, hTr, teleMat, ← spinorFs0_mul_spinorFs1 s hr, smul_neg,
      smul_smul, soOddCp_mul_s4_sub_one, neg_neg, Matrix.smul_kronecker, neg_smul, add_neg_cancel]
  calc (soOddCp s • (-T 2)) ⊗ₖ spinorFpHat r R s 0 1 +
          ((∑ j ∈ Finset.Ioo 1 r, pairL j) + midTerm + ∑ j ∈ Finset.Ioo 1 r, pairR j)
      = (tele 2 + ∑ j ∈ Finset.Ico 2 r, (pairL j + pairR j)) + midTerm := by
          rw [hstart, hIoo_eq, Finset.sum_add_distrib]; abel
    _ = tele r + midTerm := by rw [htele_full]
    _ = 0 := hend

private lemma p_add_b0b1_comm_dE0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hr : 2 ≤ r) :
    let P := soOddCp s • (soOddEp M 0 1 ⊗ₖ spinorFpHat r R s 0 1)
    let B0 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB0Op M t ⊗ₖ spinorB0F r R s t)
    let B1 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB1Op M t ⊗ₖ spinorB1F r R s t)
    qComm (1 : R) (P + B0 * B1) (soOddDE M 0) = 0 := by
  intro P B0 B1
  have hB0B1 : B0 * B1 = ∑ a : Fin (2 * r - 3), ∑ b : Fin (2 * r - 3),
      (soOddBCoef r s a * soOddBCoef r s b) •
        ((soOddB0Op M a * soOddB1Op M b) ⊗ₖ (spinorB0F r R s a * spinorB1F r R s b)) := by
    rw [show B0 * B1 = (∑ a : Fin (2 * r - 3),
        soOddBCoef r s a • (soOddB0Op M a ⊗ₖ spinorB0F r R s a)) * B1 from rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (soOddBCoef r s a • (soOddB0Op M a ⊗ₖ spinorB0F r R s a)) * B1 =
        (soOddBCoef r s a • (soOddB0Op M a ⊗ₖ spinorB0F r R s a)) *
          ∑ b : Fin (2 * r - 3), soOddBCoef r s b • (soOddB1Op M b ⊗ₖ spinorB1F r R s b) from rfl,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul, smul_smul]
  rw [hB0B1, qComm_add_left, qComm_smul_left,
    kronecker_pair01_qComm_dE0 M hr _ (isPair01Op_spinorFpHat01 s hr),
    ← Matrix.smul_kronecker, qComm_sum_left]
  have hsum : (∑ a : Fin (2 * r - 3),
        qComm (1 : R) (∑ b : Fin (2 * r - 3),
          (soOddBCoef r s a * soOddBCoef r s b) •
            ((soOddB0Op M a * soOddB1Op M b) ⊗ₖ (spinorB0F r R s a * spinorB1F r R s b)))
          (soOddDE M 0)) =
      ∑ a : Fin (2 * r - 3), ∑ b : Fin (2 * r - 3),
        (soOddBCoef r s a * soOddBCoef r s b * -((s ^ 4 : Rˣ) : R)) •
          ((soOddB0Op M a * soOddB0Op M b) ⊗ₖ (spinorB0F r R s a * spinorB1F r R s b)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [qComm_sum_left]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [qComm_smul_left,
      kronecker_pair01_qComm_dE0 M hr _ (isPair01Op_spinorB0F_mul_spinorB1F s hr a b),
      soOddB0Op_mul_B1Op_comm_e0 M hr a b, Matrix.smul_kronecker, smul_smul]
  rw [hsum]
  have hmain := soOdd_pairSum_eq_zero hr (soOddEm M 0) (soOddEp M 0) (soOddEs M 0) (soOddB0Op M)
    (fun t ht ↦ soOddB0Op_of_lt M ht) (fun t ht ↦ soOddB0Op_mid M ht)
    (fun t ht ↦ soOddB0Op_of_gt M ht)
    (fun a b hab hnc ↦ soOddB0Op_qComm_soOddB0Op M hreg hr a b hab hnc)
    (fun _ ↦ soOdd_telescope_base M hreg hr)
    (fun j hj2 hjr ↦ soOdd_telescope_step M hreg (by omega) hjr)
  have hP : qComm (1 : R) (soOddEp M 0 1) (soOddE M 0) =
      -(if 2 < r then
          ((s ^ 4 : Rˣ) : R) • (soOddEp M 0 2 * soOddEm M 0 2) -
            ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddEm M 0 2 * soOddEp M 0 2)
        else
          (((s ^ 4 : Rˣ) : R) - 1) • (soOddEs M 0 * soOddEs M 0)) := by
    by_cases hr3 : 2 < r
    · simp only [hr3, ↓reduceIte]; exact soOddEp_zero_one_comm_e0_ge3 M hr3
    · have hr2 : r = 2 := by omega
      subst hr2
      simp only [hr3, ↓reduceIte]; exact soOddEp_zero_one_comm_e0_r2 M
  rw [hP]
  exact hmain

private lemma p_add_b0b1_comm_dF0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hr : 2 ≤ r) :
    let P := soOddCp s • (soOddEp M 0 1 ⊗ₖ spinorFpHat r R s 0 1)
    let B0 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB0Op M t ⊗ₖ spinorB0F r R s t)
    let B1 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB1Op M t ⊗ₖ spinorB1F r R s t)
    qComm (1 : R) (P + B0 * B1) (soOddDF M 0) = 0 := by
  intro P B0 B1
  have hB0B1 : B0 * B1 = ∑ a : Fin (2 * r - 3), ∑ b : Fin (2 * r - 3),
      (soOddBCoef r s a * soOddBCoef r s b) •
        ((soOddB0Op M a * soOddB1Op M b) ⊗ₖ (spinorB0F r R s a * spinorB1F r R s b)) := by
    rw [show B0 * B1 = (∑ a : Fin (2 * r - 3),
        soOddBCoef r s a • (soOddB0Op M a ⊗ₖ spinorB0F r R s a)) * B1 from rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (soOddBCoef r s a • (soOddB0Op M a ⊗ₖ spinorB0F r R s a)) * B1 =
        (soOddBCoef r s a • (soOddB0Op M a ⊗ₖ spinorB0F r R s a)) *
          ∑ b : Fin (2 * r - 3), soOddBCoef r s b • (soOddB1Op M b ⊗ₖ spinorB1F r R s b) from rfl,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul, smul_smul]
  rw [hB0B1, qComm_add_left, qComm_smul_left,
    kronecker_pair01_qComm_dF0 M hr _ (isPair01Op_spinorFpHat01 s hr),
    ← Matrix.smul_kronecker, qComm_sum_left]
  have hsum : (∑ a : Fin (2 * r - 3),
        qComm (1 : R) (∑ b : Fin (2 * r - 3),
          (soOddBCoef r s a * soOddBCoef r s b) •
            ((soOddB0Op M a * soOddB1Op M b) ⊗ₖ (spinorB0F r R s a * spinorB1F r R s b)))
          (soOddDF M 0)) =
      (∑ a : Fin (2 * r - 3), ∑ b : Fin (2 * r - 3),
        (soOddBCoef r s a * soOddBCoef r s b * -((s ^ 4 : Rˣ) : R)) •
          ((soOddB1Op M a * soOddB1Op M b) ⊗ₖ (spinorB0F r R s a * spinorB1F r R s b))) *
        (soOddKInv M 0 ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [qComm_sum_left, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [qComm_smul_left,
      kronecker_pair01_qComm_dF0 M hr _ (isPair01Op_spinorB0F_mul_spinorB1F s hr a b),
      soOddB0Op_mul_B1Op_comm_f0 M hr a b, Matrix.smul_kronecker, smul_smul, smul_mul_assoc,
      ← Matrix.mul_kronecker_mul, mul_one]
  rw [hsum]
  have hbase1 : 3 ≤ r → qComm (1 : R) (soOddEm M 1 (r - 1)) (soOddEp M 1 (r - 1)) =
      (((s ^ 4 : Rˣ) : R) - 1) • (soOddEs M 1 * soOddEs M 1) := fun hr3 ↦ by
    cases r with
    | zero => omega
    | succ r' =>
      have h := soOdd_telescope_base M.tail hreg (by omega)
      rw [soOddEm_tail, soOddEp_tail, soOddEs_tail, show r' - 1 + 1 = r' by omega] at h
      exact h
  have hstep1 : ∀ j, 2 ≤ j → j + 1 < r →
      qComm (1 : R) (soOddEm M 1 j) (soOddEp M 1 j) =
        ((s ^ 4 : Rˣ) : R) • (soOddEp M 1 (j + 1) * soOddEm M 1 (j + 1)) -
          ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddEm M 1 (j + 1) * soOddEp M 1 (j + 1)) := fun j hj2 hjr ↦ by
    cases r with
    | zero => omega
    | succ r' =>
      have h := soOdd_telescope_step M.tail hreg (j := j - 1) (by omega) (by omega)
      rw [soOddEm_tail, soOddEp_tail, soOddEp_tail, soOddEm_tail,
        show j - 1 + 1 = j by omega] at h
      exact h
  have hmain := soOdd_pairSum_eq_zero hr (soOddEm M 1) (soOddEp M 1) (soOddEs M 1) (soOddB1Op M)
    (fun t ht ↦ soOddB1Op_of_lt M ht) (fun t ht ↦ soOddB1Op_mid M ht)
    (fun t ht ↦ soOddB1Op_of_gt M ht)
    (fun a b hab hnc ↦ soOddB1Op_qComm_soOddB1Op M hreg hr a b hab hnc) hbase1 hstep1
  have hPf : qComm (1 : R) (soOddEp M 0 1) (soOddF M 0) =
      (-(if 2 < r then
          ((s ^ 4 : Rˣ) : R) • (soOddEp M 1 2 * soOddEm M 1 2) -
            ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddEm M 1 2 * soOddEp M 1 2)
        else
          (((s ^ 4 : Rˣ) : R) - 1) • (soOddEs M 1 * soOddEs M 1))) * soOddKInv M 0 := by
    by_cases hr3 : 2 < r
    · simp only [hr3, ↓reduceIte, neg_mul]; exact soOddEp_comm_f_zero_one_ge3 M hr3
    · have hr2 : r = 2 := by omega
      subst hr2
      simp only [hr3, ↓reduceIte, neg_mul, smul_mul_assoc]; exact soOddEp_comm_f_zero_one_r2 M
  have hP : (soOddCp s • qComm (1 : R) (soOddEp M 0 1) (soOddF M 0)) ⊗ₖ spinorFpHat r R s 0 1 =
      ((soOddCp s • -(if 2 < r then
          ((s ^ 4 : Rˣ) : R) • (soOddEp M 1 2 * soOddEm M 1 2) -
            ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddEm M 1 2 * soOddEp M 1 2)
        else
          (((s ^ 4 : Rˣ) : R) - 1) • (soOddEs M 1 * soOddEs M 1))) ⊗ₖ spinorFpHat r R s 0 1) *
        (soOddKInv M 0 ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) := by
    rw [hPf, ← Matrix.mul_kronecker_mul, mul_one, smul_mul_assoc]
  rw [hP, ← add_mul, hmain, zero_mul]

private lemma thetaBlock_zero_mul_one_intertwine_dE0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hr : 2 ≤ r) :
    soOddTdE M 0 * (thetaBlock M 0 * thetaBlock M 1) =
      (thetaBlock M 0 * thetaBlock M 1) * soOddDE M 0 := by
  rw [thetaBlock_zero_mul_one_factor M hr]
  set U := soOddCm s • (soOddE M 0 ⊗ₖ soOddF (SoOddQMod.spinor r R s) 0)
  set P := soOddCp s • (soOddEp M 0 1 ⊗ₖ spinorFpHat r R s 0 1)
  set B0 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB0Op M t ⊗ₖ spinorB0F r R s t)
  set B1 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB1Op M t ⊗ₖ spinorB1F r R s t)
  set Phi := 1 + (B0 + B1) + (P + B0 * B1)
  have hPhi : Phi * soOddDE M 0 = soOddDE M 0 * Phi := by
    apply (qComm_one_eq_zero_iff (R := R) _ _).mp
    change qComm (1 : R) (1 + (B0 + B1) + (P + B0 * B1)) (soOddDE M 0) = 0
    rw [qComm_add_left, qComm_add_left,
      show qComm (1 : R) 1 (soOddDE M 0) = 0 by simp [qComm_def], zero_add,
      b0_add_b1_comm_dE0 M hr, p_add_b0b1_comm_dE0 M hreg hr, add_zero]
  rw [← mul_assoc, t0_intertwine_dE0 M hr, mul_assoc, ← hPhi, ← mul_assoc]

private lemma thetaBlock_zero_mul_one_intertwine_dF0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hr : 2 ≤ r) :
    soOddTdF M 0 * (thetaBlock M 0 * thetaBlock M 1) =
      (thetaBlock M 0 * thetaBlock M 1) * soOddDF M 0 := by
  rw [thetaBlock_zero_mul_one_factor M hr]
  set U := soOddCm s • (soOddE M 0 ⊗ₖ soOddF (SoOddQMod.spinor r R s) 0)
  set P := soOddCp s • (soOddEp M 0 1 ⊗ₖ spinorFpHat r R s 0 1)
  set B0 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB0Op M t ⊗ₖ spinorB0F r R s t)
  set B1 := ∑ t : Fin (2 * r - 3), soOddBCoef r s t • (soOddB1Op M t ⊗ₖ spinorB1F r R s t)
  set Phi := 1 + (B0 + B1) + (P + B0 * B1)
  have hPhi : Phi * soOddDF M 0 = soOddDF M 0 * Phi := by
    apply (qComm_one_eq_zero_iff (R := R) _ _).mp
    change qComm (1 : R) (1 + (B0 + B1) + (P + B0 * B1)) (soOddDF M 0) = 0
    rw [qComm_add_left, qComm_add_left,
      show qComm (1 : R) 1 (soOddDF M 0) = 0 by simp [qComm_def], zero_add,
      b0_add_b1_comm_dF0 M hr, p_add_b0b1_comm_dF0 M hreg hr, add_zero]
  rw [← mul_assoc, t0_intertwine_dF0 M hr, mul_assoc, ← hPhi, ← mul_assoc]

private lemma spinorLift_twice_kronecker_comm_dE0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 2) R s ι) (A : Matrix ι ι R)
    (B : Matrix (Fin r → Bool) (Fin r → Bool) R)
    (hAE : A * soOddE M 0 = soOddE M 0 * A) :
    spinorLift (r + 1) (spinorLift r (A ⊗ₖ B)) * soOddDE M 0 =
      soOddDE M 0 * spinorLift (r + 1) (spinorLift r (A ⊗ₖ B)) := by
  rw [spinorLift_kronecker, spinorLift_kronecker, soOddDE_def, mul_add, add_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hAE, mul_one, one_mul, spinorLiftMat_twice_comm_k0 s B, spinorLiftMat_twice_comm_e0 s B]

private lemma spinorLift_twice_kronecker_comm_dF0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 2) R s ι) (A : Matrix ι ι R)
    (B : Matrix (Fin r → Bool) (Fin r → Bool) R)
    (hAF : A * soOddF M 0 = soOddF M 0 * A) (hAK : A * soOddKInv M 0 = soOddKInv M 0 * A) :
    spinorLift (r + 1) (spinorLift r (A ⊗ₖ B)) * soOddDF M 0 =
      soOddDF M 0 * spinorLift (r + 1) (spinorLift r (A ⊗ₖ B)) := by
  rw [spinorLift_kronecker, spinorLift_kronecker, soOddDF_def, mul_add, add_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hAF, hAK, mul_one, one_mul, spinorLiftMat_twice_comm_f0 s B]

private lemma kInv0_comm_of_shiftsWt_ge2 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : SoOddQMod (r + 2) R s ι} {w : Fin (r + 2) → ℤ} {A : Matrix ι ι R}
    (hA : ShiftsWt M w A) (hw0 : w 0 = 0) (hw1 : w 1 = 0) :
    A * soOddKInv M 0 = soOddKInv M 0 * A := by
  rw [soOddKInv_of_lt M (by omega)]
  have h := kInvOp_mul_of_shiftsWt hA ⟨0, by omega⟩
  have hexp : soOddKExp (r + 2) ⟨0, by omega⟩ w = 0 := by
    rw [soOddKExp_apply]
    simp only [show 0 + 1 < r + 2 by omega, ↓reduceDIte]
    change w 0 - w 1 = 0
    rw [hw0, hw1]; ring
  rw [hexp, neg_zero, zpow_zero, Units.val_one, one_smul] at h
  exact h.symm

private lemma spinorLift_twice_thetaBlockDiff_comm_dE0 {r i : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : SoOddQMod (r + 2) R s ι) (hi : i < r) :
    spinorLift (r + 1) (spinorLift r (thetaBlockDiff M.tail.tail i)) * soOddDE M 0 =
      soOddDE M 0 * spinorLift (r + 1) (spinorLift r (thetaBlockDiff M.tail.tail i)) := by
  have hE0 : ∀ t, 2 ≤ t → t < r + 2 → soOddE M 0 * soOddE M t = soOddE M t * soOddE M 0 :=
    fun t ht htr ↦ soOddE_comm_of_far M (by omega) htr (Or.inl (by omega))
  rw [thetaBlockDiff_def, spinorLift_add, spinorLift_add, spinorLift_add, spinorLift_add,
    spinorLift_sum, spinorLift_sum, spinorLift_sum, spinorLift_sum,
    spinorLift_smul, spinorLift_smul]
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Ioo] at hj
      rw [spinorLift_smul, spinorLift_smul, smul_mul_assoc, mul_smul_comm, soOddEm_tail,
        soOddEm_tail]
      congr 1
      exact spinorLift_twice_kronecker_comm_dE0 M _ _
        (comm_soOddEm_of_comm_ge M (soOddE M 0) 2 hE0 (by omega) (by omega) (by omega)).symm
    · rw [soOddEs_tail, soOddEs_tail]
      congr 1
      exact spinorLift_twice_kronecker_comm_dE0 M _ _
        (comm_soOddEs_of_comm_ge M (soOddE M 0) 2 hE0 (by omega) (by omega)).symm
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Ioo] at hj
    rw [spinorLift_smul, spinorLift_smul, smul_mul_assoc, mul_smul_comm, soOddEp_tail,
      soOddEp_tail]
    congr 1
    exact spinorLift_twice_kronecker_comm_dE0 M _ _
      (comm_soOddEp_of_comm_ge M (soOddE M 0) 2 hE0 (by omega) (by omega) (by omega)).symm

private lemma spinorLift_twice_thetaBlockDiff_comm_dF0 {r i : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : SoOddQMod (r + 2) R s ι) (hi : i < r) :
    spinorLift (r + 1) (spinorLift r (thetaBlockDiff M.tail.tail i)) * soOddDF M 0 =
      soOddDF M 0 * spinorLift (r + 1) (spinorLift r (thetaBlockDiff M.tail.tail i)) := by
  have hF0 := qComm_f_zero_of_comm M 0 2 (by omega)
  rw [thetaBlockDiff_def, spinorLift_add, spinorLift_add, spinorLift_add, spinorLift_add,
    spinorLift_sum, spinorLift_sum, spinorLift_sum, spinorLift_sum,
    spinorLift_smul, spinorLift_smul]
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Ioo] at hj
      rw [spinorLift_smul, spinorLift_smul, smul_mul_assoc, mul_smul_comm, soOddEm_tail,
        soOddEm_tail]
      congr 1
      refine spinorLift_twice_kronecker_comm_dF0 M _ _
        ((qComm_one_eq_zero_iff (R := R) _ _).mp (hF0.1 (by omega) (by omega) (by omega))) ?_
      exact kInv0_comm_of_shiftsWt_ge2 (shiftsWt_soOddEm M (by omega) (by omega))
        (by rw [soOddRootM_apply]; simp)
        (by rw [soOddRootM_apply]; simp)
    · rw [soOddEs_tail, soOddEs_tail]
      congr 1
      refine spinorLift_twice_kronecker_comm_dF0 M _ _
        ((qComm_one_eq_zero_iff (R := R) _ _).mp (hF0.2.1 (by omega) (by omega))) ?_
      exact kInv0_comm_of_shiftsWt_ge2 (shiftsWt_soOddEs M (by omega))
        (by rw [soOddRootS_apply]; simp)
        (by rw [soOddRootS_apply]; simp)
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Ioo] at hj
    rw [spinorLift_smul, spinorLift_smul, smul_mul_assoc, mul_smul_comm, soOddEp_tail,
      soOddEp_tail]
    congr 1
    refine spinorLift_twice_kronecker_comm_dF0 M _ _
      ((qComm_one_eq_zero_iff (R := R) _ _).mp (hF0.2.2 (by omega) (by omega) (by omega))) ?_
    exact kInv0_comm_of_shiftsWt_ge2 (shiftsWt_soOddEp M (by omega) (by omega))
      (by rw [soOddRootP_apply]; simp)
      (by rw [soOddRootP_apply]; simp)

private lemma list_prod_comm_right {A : Type*} [Monoid A] {X : A} :
    ∀ {l : List A}, (∀ a ∈ l, a * X = X * a) → l.prod * X = X * l.prod
  | [], _ => by simp
  | a :: t, h => by
    simp only [List.prod_cons, mul_assoc]
    rw [list_prod_comm_right (fun b hb ↦ h b (List.mem_cons_of_mem a hb)), ← mul_assoc,
      h a List.mem_cons_self, mul_assoc]

private lemma spinorLift_twice_thetaMS_comm_dE0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 2) R s ι) :
    spinorLift (r + 1) (spinorLift r (thetaMS M.tail.tail)) * soOddDE M 0 =
      soOddDE M 0 * spinorLift (r + 1) (spinorLift r (thetaMS M.tail.tail)) := by
  rw [thetaMS_def, spinorLift_listProd, spinorLift_listProd, List.map_map, List.map_map]
  refine list_prod_comm_right fun A hA ↦ ?_
  rcases List.mem_map.mp hA with ⟨i, hi, rfl⟩
  have hir : i < r := List.mem_range.mp hi
  change spinorLift (r + 1) (spinorLift r (thetaBlock M.tail.tail i)) * soOddDE M 0 =
    soOddDE M 0 * spinorLift (r + 1) (spinorLift r (thetaBlock M.tail.tail i))
  rw [thetaBlock_def, spinorLift_add, spinorLift_add, spinorLift_one, spinorLift_one,
    add_mul, mul_add, one_mul, mul_one, spinorLift_twice_thetaBlockDiff_comm_dE0 M hir]

private lemma spinorLift_twice_thetaMS_comm_dF0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 2) R s ι) :
    spinorLift (r + 1) (spinorLift r (thetaMS M.tail.tail)) * soOddDF M 0 =
      soOddDF M 0 * spinorLift (r + 1) (spinorLift r (thetaMS M.tail.tail)) := by
  rw [thetaMS_def, spinorLift_listProd, spinorLift_listProd, List.map_map, List.map_map]
  refine list_prod_comm_right fun A hA ↦ ?_
  rcases List.mem_map.mp hA with ⟨i, hi, rfl⟩
  have hir : i < r := List.mem_range.mp hi
  change spinorLift (r + 1) (spinorLift r (thetaBlock M.tail.tail i)) * soOddDF M 0 =
    soOddDF M 0 * spinorLift (r + 1) (spinorLift r (thetaBlock M.tail.tail i))
  rw [thetaBlock_def, spinorLift_add, spinorLift_add, spinorLift_one, spinorLift_one,
    add_mul, mul_add, one_mul, mul_one, spinorLift_twice_thetaBlockDiff_comm_dF0 M hir]

end RankGe2Zero

/-! ### 2. Main Intertwining Theorems and the Spinor Braiding `betaMSOfReg` -/

section MainIntertwine

variable {R : Type*} [CommRing R] {s : Rˣ}

/-- Main $E$-intertwining theorem:
$\widetilde{\Delta}(E_k) \Theta_{M, S} = \Theta_{M, S} \Delta(E_k)$
for all $0 \le k < r$ under `SoOddQReg s`. -/
theorem thetaMS_intertwine_dE {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) {k : ℕ} (hk : k < r) :
    soOddTdE M k * thetaMS M = thetaMS M * soOddDE M k := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      have hms : thetaMS M = thetaBlock M 0 := by
        rw [thetaMS_def]; simp
      rw [hms]
      exact thetaBlock_zero_intertwine_r1_dE M
    | succ r' =>
      cases k with
      | zero =>
        have hms : thetaMS M = (thetaBlock M 0 * thetaBlock M 1) *
            spinorLift (r' + 1) (spinorLift r' (thetaMS M.tail.tail)) := by
          rw [thetaMS_succ M, thetaMS_succ M.tail, spinorLift_mul,
            spinorLift_thetaBlock M (by omega), mul_assoc]
        rw [hms, ← mul_assoc, thetaBlock_zero_mul_one_intertwine_dE0 M hreg (by omega),
          mul_assoc, ← spinorLift_twice_thetaMS_comm_dE0 M, ← mul_assoc]
      | succ k' =>
        have htail := ih M.tail (k := k') (by omega)
        have hlift := congrArg (spinorLift (r' + 1)) htail
        rw [spinorLift_mul, spinorLift_mul, spinorLift_soOddTdE M (by omega),
          spinorLift_soOddDE M (by omega)] at hlift
        rw [thetaMS_succ M, ← mul_assoc, thetaBlock_zero_comm_tdE M hreg (by omega) hk,
          mul_assoc, hlift, ← mul_assoc]

/-- Main $F$-intertwining theorem:
$\widetilde{\Delta}(F_k) \Theta_{M, S} = \Theta_{M, S} \Delta(F_k)$
for all $0 \le k < r$ under `SoOddQReg s`. -/
theorem thetaMS_intertwine_dF {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) {k : ℕ} (hk : k < r) :
    soOddTdF M k * thetaMS M = thetaMS M * soOddDF M k := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      have hms : thetaMS M = thetaBlock M 0 := by
        rw [thetaMS_def]; simp
      rw [hms]
      exact thetaBlock_zero_intertwine_r1_dF M
    | succ r' =>
      cases k with
      | zero =>
        have hms : thetaMS M = (thetaBlock M 0 * thetaBlock M 1) *
            spinorLift (r' + 1) (spinorLift r' (thetaMS M.tail.tail)) := by
          rw [thetaMS_succ M, thetaMS_succ M.tail, spinorLift_mul,
            spinorLift_thetaBlock M (by omega), mul_assoc]
        rw [hms, ← mul_assoc, thetaBlock_zero_mul_one_intertwine_dF0 M hreg (by omega),
          mul_assoc, ← spinorLift_twice_thetaMS_comm_dF0 M, ← mul_assoc]
      | succ k' =>
        have htail := ih M.tail (k := k') (by omega)
        have hlift := congrArg (spinorLift (r' + 1)) htail
        rw [spinorLift_mul, spinorLift_mul, spinorLift_soOddTdF M (by omega),
          spinorLift_soOddDF M (by omega)] at hlift
        rw [thetaMS_succ M, ← mul_assoc, thetaBlock_zero_comm_tdF M hreg (by omega) hk,
          mul_assoc, hlift, ← mul_assoc]

/-- Braiding matrix
$c_{M, S} = \tau_{M, S} D_{M, S} \Theta_{M, S} : M \otimes S \to S \otimes M$. -/
def betaMSMat {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    Matrix ((Fin r → Bool) × ι) (ι × (Fin r → Bool)) R :=
  soOddSwapDiag M (SoOddQMod.spinor r R s) * thetaMS M

/-- Inverse braiding matrix
$c_{M, S}^{-1} = \Theta_{M, S}^{-1} D_{M, S}^{-1} \tau_{S, M} : S \otimes M \to M \otimes S$. -/
def betaMSInvMat {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    Matrix (ι × (Fin r → Bool)) ((Fin r → Bool) × ι) R :=
  thetaMSInv M * soOddSwapDiagInv M (SoOddQMod.spinor r R s)

lemma betaMSMat_mul_inv {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    betaMSMat M * betaMSInvMat M = 1 := by
  unfold betaMSMat betaMSInvMat
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (thetaMS M), thetaMS_mul_inv, Matrix.one_mul,
    soOddSwapDiag_mul_inv]

lemma betaMSInvMat_mul {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    betaMSInvMat M * betaMSMat M = 1 := by
  unfold betaMSMat betaMSInvMat
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (soOddSwapDiagInv _ _), soOddSwapDiagInv_mul,
    Matrix.one_mul, thetaMSInv_mul]

lemma betaMSMat_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R')
    {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (M : SoOddQMod r R s ι) :
    (betaMSMat M).map φ = betaMSMat (M.baseChange φ) := by
  unfold betaMSMat
  rw [Matrix.map_mul, soOddSwapDiag_baseChange, thetaMS_baseChange]
  rfl

lemma betaMSInvMat_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R')
    {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (M : SoOddQMod r R s ι) :
    (betaMSInvMat M).map φ = betaMSInvMat (M.baseChange φ) := by
  unfold betaMSInvMat
  rw [Matrix.map_mul, thetaMSInv_baseChange]
  congr 1
  ext y x
  simp only [Matrix.map_apply, soOddSwapDiagInv_apply]
  split_ifs
  · exact congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) s _)
  · exact map_zero φ

lemma betaMSMat_wt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (y : (Fin r → Bool) × ι) (x : ι × (Fin r → Bool))
    (hne : betaMSMat M y x ≠ 0) :
    ((SoOddQMod.spinor r R s).tensor M).wt y = (M.tensor (SoOddQMod.spinor r R s)).wt x := by
  unfold betaMSMat at hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact (soOddSwapDiag_wt M (SoOddQMod.spinor r R s) y z (left_ne_zero_of_mul hz)).trans
    (thetaMS_wt M z x (right_ne_zero_of_mul hz))

lemma betaMSInvMat_wt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (y : ι × (Fin r → Bool)) (x : (Fin r → Bool) × ι)
    (hne : betaMSInvMat M y x ≠ 0) :
    (M.tensor (SoOddQMod.spinor r R s)).wt y = ((SoOddQMod.spinor r R s).tensor M).wt x := by
  have hbi : ∀ {i : ℕ} (hi : i < r) (a b : ι × (Fin r → Bool)),
      thetaBlockInv M i a b ≠ 0 →
      (M.tensor (SoOddQMod.spinor r R s)).wt a = (M.tensor (SoOddQMod.spinor r R s)).wt b := by
    intro i hi a b hab
    by_cases h : a = b
    · rw [h]
    · refine thetaBlockDiff_wt M hi a b fun h0 ↦ hab ?_
      rw [thetaBlockInv_def, Matrix.sub_apply, Matrix.one_apply, h0]; simp [h]
  have hinv_wt : ∀ (a b : ι × (Fin r → Bool)), thetaMSInv M a b ≠ 0 →
      (M.tensor (SoOddQMod.spinor r R s)).wt a = (M.tensor (SoOddQMod.spinor r R s)).wt b := by
    have hprod : ∀ (l : List ℕ), (∀ i ∈ l, i < r) → ∀ a b,
        (l.map (thetaBlockInv M)).prod a b ≠ 0 →
        (M.tensor (SoOddQMod.spinor r R s)).wt a = (M.tensor (SoOddQMod.spinor r R s)).wt b := by
      intro l hl
      induction l with
      | nil =>
        intro a b h
        have hab : a = b := by by_contra hne; apply h; simp [hne]
        rw [hab]
      | cons i t ih =>
        intro a b h
        simp only [List.map_cons, List.prod_cons, Matrix.mul_apply] at h
        obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact (hbi (hl i List.mem_cons_self) a z (left_ne_zero_of_mul hz)).trans
          (ih (fun j hj ↦ hl j (List.mem_cons_of_mem i hj)) z b (right_ne_zero_of_mul hz))
    intro a b h
    have hrev : (((List.range r).map (thetaBlockInv M)).reverse) =
        ((List.range r).reverse).map (thetaBlockInv M) := List.map_reverse.symm
    change (((List.range r).map (thetaBlockInv M)).reverse).prod a b ≠ 0 at h
    rw [hrev] at h
    exact hprod (List.range r).reverse (fun i hi ↦ List.mem_range.mp (List.mem_reverse.mp hi)) a b h
  unfold betaMSInvMat at hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hsd : (M.tensor (SoOddQMod.spinor r R s)).wt z =
      ((SoOddQMod.spinor r R s).tensor M).wt x := by
    have hnz := right_ne_zero_of_mul hz
    simp only [soOddSwapDiagInv_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hnz
    rcases hnz with ⟨hxz, _⟩
    subst hxz
    simp only [SoOddQMod.tensor_wt, Prod.fst_swap, Prod.snd_swap, add_comm]
  exact (hinv_wt y z (left_ne_zero_of_mul hz)).trans hsd

lemma betaMSMat_intertwine_eOp {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (k : Fin r) :
    betaMSMat M * (M.tensor (SoOddQMod.spinor r R s)).eOp k =
      ((SoOddQMod.spinor r R s).tensor M).eOp k * betaMSMat M := by
  unfold betaMSMat
  rw [← soOddDE_of_lt M k.isLt, Matrix.mul_assoc, ← thetaMS_intertwine_dE M hreg k.isLt,
    ← Matrix.mul_assoc, ← soOddSwapDiag_intertwine_eOp M k, Matrix.mul_assoc]

lemma betaMSMat_intertwine_fOp {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (k : Fin r) :
    betaMSMat M * (M.tensor (SoOddQMod.spinor r R s)).fOp k =
      ((SoOddQMod.spinor r R s).tensor M).fOp k * betaMSMat M := by
  unfold betaMSMat
  rw [← soOddDF_of_lt M k.isLt, Matrix.mul_assoc, ← thetaMS_intertwine_dF M hreg k.isLt,
    ← Matrix.mul_assoc, ← soOddSwapDiag_intertwine_fOp M k, Matrix.mul_assoc]

/-- The spinor braiding intertwiner $c_{M, S} : M \otimes S \xrightarrow{\sim} S \otimes M$
for any $U_q(\mathfrak{so}_{2r+1})$-module $M$ under `SoOddQReg s`. -/
def betaMSOfReg {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) :
    SoOddQHom (M.tensor (SoOddQMod.spinor r R s)) ((SoOddQMod.spinor r R s).tensor M) where
  toMatrix := betaMSMat M
  wt_eq := betaMSMat_wt M
  comm_e := betaMSMat_intertwine_eOp M hreg
  comm_f := betaMSMat_intertwine_fOp M hreg

/-- The inverse spinor braiding intertwiner $c_{M, S}^{-1} : S \otimes M \to M \otimes S$
under `SoOddQReg s`. -/
def betaMSInvOfReg {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) :
    SoOddQHom ((SoOddQMod.spinor r R s).tensor M) (M.tensor (SoOddQMod.spinor r R s)) where
  toMatrix := betaMSInvMat M
  wt_eq := betaMSInvMat_wt M
  comm_e k := by
    calc betaMSInvMat M * ((SoOddQMod.spinor r R s).tensor M).eOp k
        = betaMSInvMat M * ((SoOddQMod.spinor r R s).tensor M).eOp k *
            (betaMSMat M * betaMSInvMat M) := by rw [betaMSMat_mul_inv, Matrix.mul_one]
      _ = betaMSInvMat M * (betaMSMat M * (M.tensor (SoOddQMod.spinor r R s)).eOp k) *
            betaMSInvMat M := by
          rw [← Matrix.mul_assoc (betaMSInvMat M * _), Matrix.mul_assoc (betaMSInvMat M),
            ← betaMSMat_intertwine_eOp M hreg k, Matrix.mul_assoc]
      _ = (M.tensor (SoOddQMod.spinor r R s)).eOp k * betaMSInvMat M := by
          rw [← Matrix.mul_assoc (betaMSInvMat M), betaMSInvMat_mul, Matrix.one_mul]
  comm_f k := by
    calc betaMSInvMat M * ((SoOddQMod.spinor r R s).tensor M).fOp k
        = betaMSInvMat M * ((SoOddQMod.spinor r R s).tensor M).fOp k *
            (betaMSMat M * betaMSInvMat M) := by rw [betaMSMat_mul_inv, Matrix.mul_one]
      _ = betaMSInvMat M * (betaMSMat M * (M.tensor (SoOddQMod.spinor r R s)).fOp k) *
            betaMSInvMat M := by
          rw [← Matrix.mul_assoc (betaMSInvMat M * _), Matrix.mul_assoc (betaMSInvMat M),
            ← betaMSMat_intertwine_fOp M hreg k, Matrix.mul_assoc]
      _ = (M.tensor (SoOddQMod.spinor r R s)).fOp k * betaMSInvMat M := by
          rw [← Matrix.mul_assoc (betaMSInvMat M), betaMSInvMat_mul, Matrix.one_mul]

@[simp] lemma betaMSOfReg_toMatrix {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) :
    (betaMSOfReg M hreg).toMatrix = betaMSMat M := rfl

@[simp] lemma betaMSInvOfReg_toMatrix {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) :
    (betaMSInvOfReg M hreg).toMatrix = betaMSInvMat M := rfl

lemma betaMSOfReg_comp_inv {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) :
    (betaMSOfReg M hreg).comp (betaMSInvOfReg M hreg) =
      SoOddQHom.id ((SoOddQMod.spinor r R s).tensor M) := by
  ext y x
  change (betaMSMat M * betaMSInvMat M) y x = (1 : Matrix _ _ R) y x
  rw [betaMSMat_mul_inv]

lemma betaMSInvOfReg_comp {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) :
    (betaMSInvOfReg M hreg).comp (betaMSOfReg M hreg) =
      SoOddQHom.id (M.tensor (SoOddQMod.spinor r R s)) := by
  ext y x
  change (betaMSInvMat M * betaMSMat M) y x = (1 : Matrix _ _ R) y x
  rw [betaMSInvMat_mul]

end MainIntertwine

end CategoryTheory
