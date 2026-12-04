module

public import PaperLib.Analysis.LongRangeQuantumDynamics.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Good-Union Decomposition, Schur Complements, Conjugated Cramer Bounds, and Base-Case CT

Deterministic multi-scale linear algebra, Poisson stepping, block Schur-complement calculus,
conjugated Cramer off-diagonal decay, perturbative polydisc holomorphy, and arbitrary-dimension
base-case diagonal Combes–Thomas resolvent bounds for long-range lattice Hamiltonians.

## Main declarations

- **Base-case diagonal Neumann + Combes–Thomas (arbitrary dimension)**:
  `norm_greenOp_and_entry_le_of_diag_lower_bound`.
- **1D good-union decomposition**: `exists_goodUnion_decomp`.
- **Good-union Poisson bounds**: `greenEntry_goodUnion_le`, `norm_greenOp_goodUnion_le`.
- **Good-site distance, Schur complements, & Cramer bounds**: `goodSiteDist`, `goodSiteDist_def`,
  `goodSiteDist_comm`, `goodSiteDist_self`, `goodSiteDist_triangle`, `goodSiteDist_le_norm`,
  `abs_goodSiteDist_sub_le_norm`, `norm_sub_card_le_goodSiteDist`, `sumEquivUnion`, `schurComp`,
  `schurComp_def`, `det_submatrix_union_eq_mul_det_schurComp`, `isUnit_det_schurComp`,
  `inv_eq_schurComp_blocks`, `schurComp_inv_eq_submatrix_inv`, `norm_det_le_of_entry_le`,
  `norm_inv_entry_le_of_entry_le`, `norm_det_ge_of_inv_entry_le`,
  `norm_schurComp_inv_entry_le_of_exp_decay`.
- **Perturbative invertibility & polydisc holomorphy**: `det_ne_zero_of_rowSum_le`,
  `det_ne_zero_of_diag_perturb_le`, `det_ne_zero_of_perturb_le`,
  `schurComp_det_holomorphic_on_polydisc`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
- T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995,
  `doi:10.1007/978-3-642-66282-9`.
- J.-M. Combes and L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle
  Schrödinger operators*, Comm. Math. Phys. **34** (1973), 251–270, `doi:10.1007/bf01646473`.
- J. Bourgain and M. Goldstein, *On Nonperturbative Localization with Quasi-Periodic Potential*,
  Ann. of Math. **152** (2000), no. 3, 835–879, `doi:10.2307/2661356`.
- J. Bourgain, *Anderson Localization for Quasi-Periodic Lattice Schrödinger Operators on
  $\mathbb{Z}^d$, $d$ Arbitrary*, Geom. Funct. Anal. **17** (2007), 682–706,
  `doi:10.1007/s00039-007-0610-2`.
- W. Liu, *Quantitative inductive estimates for Green's functions of non-self-adjoint matrices*,
  Anal. PDE **15** (2022), no. 8, 2061–2108, `doi:10.2140/apde.2022.15.2061`.
-/

public section

noncomputable section

open Dynamics Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate lp

namespace PaperLib.Analysis.LongRangeQuantumDynamics

/-! ### Shared Private Helpers -/

private lemma hasSchurBound_of_radial_le {d : ℕ} (K : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    {g : (Fin d → ℤ) → ℝ} (hg_sum : Summable g) (hK : ∀ j k, ‖K j k‖ ≤ g (j - k)) :
    HasSchurBound K (∑' m : Fin d → ℤ, g m) := by
  rw [hasSchurBound_iff]
  refine ⟨tsum_nonneg fun m ↦ (norm_nonneg (K m 0)).trans (by simpa using hK m 0),
    fun j ↦ ?_, fun k ↦ ?_⟩
  · have hr := (Equiv.subLeft j).summable_iff.2 hg_sum
    have hK' := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hK j) hr
    exact ⟨hK', (Summable.tsum_le_tsum (hK j) hK' hr).trans_eq ((Equiv.subLeft j).tsum_eq g)⟩
  · have hc := (Equiv.subRight k).summable_iff.2 hg_sum
    have hK' := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hK j k) hc
    exact ⟨hK', (Summable.tsum_le_tsum (fun j ↦ hK j k) hK' hc).trans_eq
      ((Equiv.subRight k).tsum_eq g)⟩

private lemma norm_restrictedOp_le {d : ℕ}
    (T : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (Λ : Set (Fin d → ℤ)) : ‖restrictedOp T Λ‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u ↦ by
    rw [restrictedOp_apply]
    exact ((latticeRestriction Λ).le_opNorm _).trans
      ((mul_le_mul (norm_latticeRestriction_le_one Λ) (T.le_opNorm _) (norm_nonneg _)
        zero_le_one).trans_eq (by rw [one_mul, (latticeSubspaceIncl Λ).norm_map]))

private lemma restrictedOp_hop_apply {d : ℕ} (S : Finset (Fin d → ℤ))
    {K : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {b : ℝ} (hb : HasSchurBound K b)
    (v : lp (fun _ : (S : Set (Fin d → ℤ)) ↦ ℂ) 2) (x : (S : Set (Fin d → ℤ))) :
    (restrictedOp (longRangeHoppingOp K) (S : Set (Fin d → ℤ)) v) x =
      ∑ y ∈ S.attach, K x.1 y.1 * v ⟨y.1, Finset.mem_coe.2 y.2⟩ := by
  rw [restrictedOp_apply, latticeRestriction_apply, longRangeHoppingOp_apply_of_hasSchurBound hb,
    tsum_eq_sum (s := S) (fun n' hn' ↦ by
      rw [latticeSubspaceIncl_apply_of_notMem _ (Finset.mem_coe.not.2 hn'), mul_zero]),
    ← Finset.sum_attach S]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [latticeSubspaceIncl_apply_of_mem _ (Finset.mem_coe.2 y.2)]

private lemma one_add_inv_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hT : ‖-T‖ ≤ r) : ∃ S : E →L[ℂ] E, (1 + T) * S = 1 ∧ ‖S‖ ≤ (1 - r)⁻¹ := by
  refine ⟨∑' m : ℕ, (-T) ^ m,
    by simpa [sub_neg_eq_add] using mul_neg_geom_series (-T) (hT.trans_lt hr1), ?_⟩
  have hpow (m : ℕ) : ‖(-T) ^ m‖ ≤ r ^ m := by
    rcases eq_or_ne m 0 with rfl | hm
    · rw [pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hm)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hT m)
  have hgeo := summable_geometric_of_lt_one hr0 hr1
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow hgeo
  exact (norm_tsum_le_tsum_norm hs).trans ((Summable.tsum_le_tsum hpow hs hgeo).trans_eq
    (by rw [tsum_geometric_of_lt_one hr0 hr1, inv_eq_one_div]))

private lemma lp_finset_expand {d : ℕ} (S : Finset (Fin d → ℤ))
    (f : lp (fun _ : (S : Set (Fin d → ℤ)) ↦ ℂ) 2) :
    f = ∑ y ∈ S.attach, f ⟨y.1, Finset.mem_coe.2 y.2⟩ •
      lp.single (E := fun _ : (S : Set (Fin d → ℤ)) ↦ ℂ) 2
        ⟨y.1, Finset.mem_coe.2 y.2⟩ 1 := by
  classical
  ext x; rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single ⟨x.1, Finset.mem_coe.1 x.2⟩
    (fun y _ hy ↦ by
      have hne : x ≠ ⟨y.1, Finset.mem_coe.2 y.2⟩ :=
        fun h ↦ hy (Subtype.ext (congrArg Subtype.val h).symm)
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.single_apply_ne (E := fun _ : (S : Set (Fin d → ℤ)) ↦ ℂ) 2 _ 1 hne, mul_zero])
    (fun h ↦ absurd (Finset.mem_attach S _) h)]; simp

private lemma norm_fin_one_eq_abs (x : Fin 1 → ℤ) : ‖x‖ = |(x 0 : ℝ)| :=
  (le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by rw [Fin.eq_zero i])
    (norm_le_pi_norm x 0)).trans (Int.norm_eq_abs _)

private lemma mem_latticeBox_one_iff {N : ℕ} {x : Fin 1 → ℤ} :
    x ∈ latticeBox 1 N ↔ -(N : ℤ) ≤ x 0 ∧ x 0 ≤ N := by
  rw [mem_latticeBox_iff]; exact ⟨fun h ↦ h 0, fun h i ↦ Fin.eq_zero i ▸ h⟩

private lemma fin1_eq (x : Fin 1 → ℤ) : (fun _ : Fin 1 ↦ x 0) = x :=
  funext fun i ↦ by rw [Fin.eq_zero i]

private def posExpWeight (d N : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (c : Fin d → ℤ) :
    ℓ^∞((latticeBox d N : Set (Fin d → ℤ)), ℂ) :=
  ⟨fun x ↦ (Real.exp (θ * ‖x.1 - c‖) : ℂ), memℓp_infty_iff.2
    ⟨Real.exp (θ * ((N : ℝ) + ‖c‖)), by
      rintro _ ⟨x, rfl⟩; dsimp only
      have hx : ‖x.1‖ ≤ (N : ℝ) := mem_latticeBox_iff_norm_le.1 (Finset.mem_coe.1 x.2)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        ((norm_sub_le x.1 c).trans (by linarith)) hθ)⟩⟩

private def negExpWeight {d : ℕ} (Λ : Set (Fin d → ℤ)) {θ : ℝ} (hθ : 0 ≤ θ)
    (c : Fin d → ℤ) : ℓ^∞(Λ, ℂ) :=
  ⟨fun x ↦ (Real.exp (-θ * ‖x.1 - c‖) : ℂ), memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨x, rfl⟩; dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hθ) (norm_nonneg _)⟩⟩

/-! ### 1. Base-Case Diagonal Neumann and Combes–Thomas Bound (Arbitrary Dimension) -/

private lemma norm_exp_conj_greenOp_le {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {E ε η : ℝ} (hε : ε ≠ 0) (hη : 0 < η) (N : ℕ)
    (hdiag : ∀ n ∈ latticeBox d N, η ≤ |V n - E|)
    (hsmall : C₁ * (∑' k : Fin d → ℤ, Real.exp (-(c₁ / 2) * ‖k‖)) ≤ (1 / 4) * η)
    (c : Fin d → ℤ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ_le : θ ≤ c₁ / 2) :
    let H := longRangeOp A V; let z : ℂ := (E : ℂ) + (ε : ℂ) * Complex.I
    let Λ := (latticeBox d N : Set (Fin d → ℤ))
    ‖lp.diagonalCLM (p := 2) (posExpWeight d N hθ0 c) * greenOp H Λ z *
      lp.diagonalCLM (p := 2) (negExpWeight Λ hθ0 c)‖ ≤ 2 / η := by
  classical
  intro H z Λ; let wPos := posExpWeight d N hθ0 c; let wNeg := negExpWeight Λ hθ0 c
  obtain ⟨hC₁, hc₁, hdec, _⟩ := isLongRangeKernel_iff.1 hA
  have diag_mul_one (a b : ℓ^∞(Λ, ℂ)) (hab : a * b = 1) :
      lp.diagonalCLM (p := 2) a * lp.diagonalCLM (p := 2) b = 1 := by
    rw [ContinuousLinearMap.mul_def, ← lp.diagonalCLM_mul, hab, lp.diagonalCLM_one]; rfl
  let M := lp.diagonalCLM (p := 2) wPos; let Minv := lp.diagonalCLM (p := 2) wNeg
  have hprod1 : wPos * wNeg = 1 := by
    ext x; change (Real.exp (θ * ‖x.1 - c‖) : ℂ) * (Real.exp (-θ * ‖x.1 - c‖) : ℂ) = 1
    norm_cast; rw [← Real.exp_add]; simp
  have hMM1 : M * Minv = 1 := diag_mul_one _ _ hprod1
  have hMM2 : Minv * M = 1 := diag_mul_one _ _ (mul_comm wPos wNeg ▸ hprod1)
  let dDiag : ℓ^∞(Λ, ℂ) := ⟨fun x ↦ (V x.1 : ℂ) - z, memℓp_infty_iff.2 (by
    obtain ⟨B_V, hBV⟩ := hV; exact ⟨B_V + ‖z‖, by
      rintro _ ⟨x, rfl⟩; exact (norm_sub_le _ _).trans
        (by simpa [Complex.norm_real, Real.norm_eq_abs] using hBV ⟨x.1, rfl⟩)⟩)⟩
  have hdiag_norm (x : Λ) : η ≤ ‖(V x.1 : ℂ) - z‖ :=
    (hdiag x.1 (Finset.mem_coe.1 x.2)).trans
      ((by simp [z] : ((V x.1 : ℂ) - z).re = V x.1 - E) ▸ Complex.abs_re_le_norm _)
  let dInv : ℓ^∞(Λ, ℂ) := ⟨fun x ↦ ((V x.1 : ℂ) - z)⁻¹, memℓp_infty_iff.2 ⟨η⁻¹, by
    rintro _ ⟨x, rfl⟩; change ‖((V x.1 : ℂ) - z)⁻¹‖ ≤ η⁻¹
    rw [norm_inv]; exact inv_anti₀ hη (hdiag_norm x)⟩⟩
  let D := lp.diagonalCLM (p := 2) dDiag; let Dinv := lp.diagonalCLM (p := 2) dInv
  have hD1 : D * Dinv = 1 := diag_mul_one _ _ (by
    ext x; exact mul_inv_cancel₀ fun h ↦ by
      have hdx := hdiag_norm x; change (V x.1 : ℂ) - z = 0 at h
      rw [h, norm_zero] at hdx; linarith)
  have hDinv_norm : ‖Dinv‖ ≤ η⁻¹ := by
    rw [lp.norm_diagonalCLM]; exact lp.norm_le_of_forall_le (inv_nonneg.2 hη.le) fun x ↦ by
      change ‖((V x.1 : ℂ) - z)⁻¹‖ ≤ η⁻¹; rw [norm_inv]; exact inv_anti₀ hη (hdiag_norm x)
  let Ktilde : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun m n ↦
    if m ∈ latticeBox d N ∧ n ∈ latticeBox d N then
      (Real.exp (θ * (‖m - c‖ - ‖n - c‖)) : ℂ) * A m n else 0
  have hKtilde_schur : HasSchurBound Ktilde
      (C₁ * ∑' k : Fin d → ℤ, Real.exp (-(c₁ / 2) * ‖k‖)) := by
    have h1 := hasSchurBound_of_radial_le Ktilde
      ((summable_exp_neg_mul_norm (d := d) (half_pos hc₁)).mul_left C₁) fun m n ↦ by
      dsimp only [Ktilde]; split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have htri : ‖m - c‖ - ‖n - c‖ ≤ ‖m - n‖ := by
          have := norm_sub_norm_le (m - c) (n - c); rwa [sub_sub_sub_cancel_right] at this
        exact (mul_le_mul (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left htri hθ0).trans
          (mul_le_mul_of_nonneg_right hθ_le (norm_nonneg _))))
          (hdec m n) (norm_nonneg _)
          (Real.exp_pos _).le).trans_eq (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
      · rw [norm_zero]; exact mul_nonneg hC₁.le (Real.exp_pos _).le
    rwa [tsum_mul_left] at h1
  let K := restrictedOp (longRangeHoppingOp Ktilde) Λ
  have hK_norm : ‖K‖ ≤ (1 / 4) * η := ((norm_restrictedOp_le _ Λ).trans
    (norm_longRangeHoppingOp_le_of_hasSchurBound hKtilde_schur)).trans hsmall
  let Tz := restrictedOp H Λ - z • ContinuousLinearMap.id ℂ (lp (fun _ : Λ ↦ ℂ) 2)
  have hM_D_Minv : M * D * Minv = D := by
    ext u x; simp only [M, D, Minv, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      lp.diagonalCLM_apply]
    have hpx : wPos x * wNeg x = 1 := by
      change (wPos * wNeg) x = (1 : ℓ^∞(Λ, ℂ)) x; rw [hprod1]
    rw [show (wPos x : ℂ) * (dDiag x * (wNeg x * u x)) =
      (wPos x * wNeg x) * (dDiag x * u x) by ring, hpx, one_mul]
  have hM_hop_Minv : M * restrictedOp (longRangeHoppingOp A) Λ * Minv = K := by
    ext u x; dsimp only [M, Minv]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, lp.diagonalCLM_apply,
      restrictedOp_hop_apply (latticeBox d N) (hasSchurBound_of_isLongRangeKernel hA),
      restrictedOp_hop_apply (latticeBox d N) hKtilde_schur, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [lp.diagonalCLM_apply]
    have hexpC : (Real.exp (θ * ‖x.1 - c‖) : ℂ) * (Real.exp (-θ * ‖y.1 - c‖) : ℂ) =
        (Real.exp (θ * (‖x.1 - c‖ - ‖y.1 - c‖)) : ℂ) := mod_cast
      (by rw [← Real.exp_add]; congr 1; ring : Real.exp _ * Real.exp _ = Real.exp _)
    change (Real.exp _ : ℂ) * (A x.1 y.1 * ((Real.exp _ : ℂ) * u ⟨y.1, _⟩)) =
      Ktilde _ _ * _
    simp only [Ktilde, Finset.mem_coe.1 x.2, y.2, and_self, ↓reduceIte, ← hexpC]; ring
  have hTz_eq : Tz = restrictedOp (longRangeHoppingOp A) Λ + D := by
    ext u x; simp only [Tz, H, D, sub_apply, smul_apply, ContinuousLinearMap.id_apply, add_apply,
      lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add,
      Pi.add_apply, restrictedOp_apply, latticeRestriction_apply, longRangeOp_apply hA hV,
      longRangeHoppingOp_apply hA, lp.diagonalCLM_apply, latticeSubspaceIncl_apply_of_mem _ x.2]
    change _ - z * u x = _ + ((V x.1 : ℂ) - z) * u x; ring
  have hconj_Tz : M * Tz * Minv = D * (1 + Dinv * K) := by
    rw [hTz_eq, mul_add, add_mul, hM_hop_Minv, hM_D_Minv, mul_add, mul_one, ← mul_assoc, hD1,
      one_mul, add_comm]
  have hΔ_le : ‖-(Dinv * K)‖ ≤ 1 / 4 := (norm_neg _).trans_le
    ((ContinuousLinearMap.opNorm_comp_le Dinv K).trans ((mul_le_mul hDinv_norm hK_norm
      (norm_nonneg K) (inv_nonneg.2 hη.le)).trans_eq (by field_simp [hη.ne'])))
  obtain ⟨S, h1Δ_S, hS_norm⟩ :=
    one_add_inv_of_norm_le (Dinv * K) (by norm_num) (by norm_num) hΔ_le
  have hGT : greenOp H Λ z * Tz = 1 := by
    dsimp only [Tz]; rw [greenOp_def]
    exact saResolvent_mul_sub (isSelfAdjoint_restrictedOp (isSelfAdjoint_longRangeOp hA V) Λ)
      (by simp [z, hε])
  have hMGMinv : M * greenOp H Λ z * Minv = S * Dinv := calc
    M * greenOp H Λ z * Minv
      = (M * greenOp H Λ z * Minv) * ((M * Tz * Minv) * (S * Dinv)) := by
        rw [hconj_Tz, mul_assoc D _ (S * Dinv), ← mul_assoc (1 + Dinv * K) S, h1Δ_S, one_mul,
          hD1, mul_one]
    _ = M * (greenOp H Λ z * (Minv * M) * Tz) * Minv * (S * Dinv) := by noncomm_ring
    _ = S * Dinv := by rw [hMM2, mul_one, hGT, mul_one, hMM1, one_mul]
  rw [hMGMinv]
  exact (ContinuousLinearMap.opNorm_comp_le S Dinv).trans ((mul_le_mul
    (hS_norm.trans (by norm_num)) hDinv_norm (norm_nonneg Dinv) (by norm_num)).trans_eq
    (div_eq_mul_inv 2 η).symm)

/-- **Base-case diagonal Neumann and Combes–Thomas bound (arbitrary dimension)**: if
`|V n - E| ≥ η` on `latticeBox d N` and `A` satisfies
`C₁ ∑ exp(-(c₁/2)‖k‖) ≤ η / 4`, then `‖G_{Λ_N}(E + iε)‖ ≤ 2 / η` and
`‖G_{Λ_N}(E + iε)(a, c)‖ ≤ (2 / η) exp(-(c₁/2)‖a - c‖)`. -/
theorem norm_greenOp_and_entry_le_of_diag_lower_bound {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {E ε η : ℝ} (hε : ε ≠ 0) (hη : 0 < η) (N : ℕ)
    (hdiag : ∀ n ∈ latticeBox d N, η ≤ |V n - E|)
    (hsmall : C₁ * (∑' k : Fin d → ℤ, Real.exp (-(c₁ / 2) * ‖k‖)) ≤ (1 / 4) * η) :
    let H := longRangeOp A V; let z : ℂ := (E : ℂ) + (ε : ℂ) * Complex.I
    ‖greenOp H (latticeBox d N : Set (Fin d → ℤ)) z‖ ≤ 2 / η ∧
      ∀ a ∈ latticeBox d N, ∀ c ∈ latticeBox d N,
        ‖greenEntry H (latticeBox d N : Set (Fin d → ℤ)) z a c‖ ≤
          (2 / η) * Real.exp (-(c₁ / 2) * ‖a - c‖) := by
  classical
  intro H z; have hc₁ : 0 < c₁ := (isLongRangeKernel_iff.1 hA).2.1
  refine ⟨?_, fun a ha c hc ↦ ?_⟩
  · have h0 := norm_exp_conj_greenOp_le hA hV hε hη N hdiag hsmall 0 le_rfl (half_pos hc₁).le
    have h1 : posExpWeight d N le_rfl 0 = 1 := by ext; change (Real.exp (0 * _) : ℂ) = 1; simp
    have h2 : negExpWeight (latticeBox d N : Set (Fin d → ℤ)) le_rfl 0 = 1 := by
      ext; change (Real.exp (-0 * _) : ℂ) = 1; simp
    dsimp only at h0; rw [h1, h2, lp.diagonalCLM_one] at h0
    simpa only [← ContinuousLinearMap.one_def, mul_one, one_mul] using h0
  · let Λ := (latticeBox d N : Set (Fin d → ℤ)); let θ := c₁ / 2
    have hconj :=
      norm_exp_conj_greenOp_le hA hV hε hη N hdiag hsmall c (half_pos hc₁).le le_rfl
    let δc : lp (fun _ : Λ ↦ ℂ) 2 := lp.single 2 ⟨c, Finset.mem_coe.2 hc⟩ (1 : ℂ)
    have hMinv_δc : lp.diagonalCLM (p := 2) (negExpWeight Λ (half_pos hc₁).le c) δc = δc := by
      ext x; rw [lp.diagonalCLM_apply]; by_cases hxc : x = ⟨c, Finset.mem_coe.2 hc⟩
      · subst hxc; change (Real.exp (-θ * ‖c - c‖) : ℂ) * δc _ = δc _; simp
      · change _ * δc x = δc x
        rw [lp.single_apply_ne (E := fun _ : Λ ↦ ℂ) 2 _ 1 hxc, mul_zero]
    have heval : Real.exp (θ * ‖a - c‖) * ‖greenEntry H Λ z a c‖ ≤ 2 / η := by
      rw [greenEntry_apply_of_mem H z (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hc)]
      have h1 : Real.exp (θ * ‖a - c‖) * ‖(greenOp H Λ z δc) ⟨a, Finset.mem_coe.2 ha⟩‖ =
          ‖((lp.diagonalCLM (p := 2) (posExpWeight d N (half_pos hc₁).le c) * greenOp H Λ z *
            lp.diagonalCLM (p := 2) (negExpWeight Λ (half_pos hc₁).le c)) δc)
              ⟨a, Finset.mem_coe.2 ha⟩‖ := by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hMinv_δc,
          lp.diagonalCLM_apply]
        change _ = ‖(Real.exp (θ * ‖a - c‖) : ℂ) * (greenOp H Λ z δc) ⟨a, _⟩‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact h1.trans_le ((lp.norm_apply_le_norm (by norm_num) _ _).trans
        ((ContinuousLinearMap.le_opNorm _ δc).trans (by
          rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]; exact hconj)))
    exact ((le_inv_mul_iff₀ (Real.exp_pos (θ * ‖a - c‖))).2 heval).trans_eq
      (by rw [← Real.exp_neg, mul_comm, neg_mul])

/-! ### 2. 1D Good-Union Decomposition -/

private lemma goodUnion_max_interval {N : ℕ} {B₁ : Finset (Fin 1 → ℤ)}
    (x : Fin 1 → ℤ) (hx : x ∈ latticeBox 1 N \ B₁) :
    let G₁ := latticeBox 1 N \ B₁; let I_box := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let pt : ℤ → (Fin 1 → ℤ) := fun t _ ↦ t
    ∃ a b : ℤ, a ∈ I_box ∧ b ∈ I_box ∧ a ≤ x 0 ∧ x 0 ≤ b ∧
      (∀ y ∈ Finset.Icc a b, pt y ∈ G₁) ∧
      (a = -(N : ℤ) ∨ pt (a - 1) ∈ B₁) ∧ (b = (N : ℤ) ∨ pt (b + 1) ∈ B₁) := by
  intro G₁ I_box pt; have hx0 := mem_latticeBox_one_iff.1 (Finset.sdiff_subset hx)
  let Sa := (Finset.Icc (-(N : ℤ)) (x 0)).filter fun a ↦
    ∀ y ∈ Finset.Icc a (x 0), pt y ∈ G₁
  have hx_Sa : x 0 ∈ Sa := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hx0.1, le_rfl⟩,
    fun y hy ↦ by
      dsimp [pt]; rw [le_antisymm (Finset.mem_Icc.1 hy).2 (Finset.mem_Icc.1 hy).1, fin1_eq]
      exact hx⟩
  let a := Sa.min' ⟨x 0, hx_Sa⟩
  have ha_mem := Finset.mem_filter.1 (Sa.min'_mem ⟨x 0, hx_Sa⟩)
  have ha_Icc := Finset.mem_Icc.1 ha_mem.1
  let Sb := (Finset.Icc (x 0) (N : ℤ)).filter fun b ↦
    ∀ y ∈ Finset.Icc (x 0) b, pt y ∈ G₁
  have hx_Sb : x 0 ∈ Sb := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hx0.2⟩,
    fun y hy ↦ by
      dsimp [pt]; rw [le_antisymm (Finset.mem_Icc.1 hy).2 (Finset.mem_Icc.1 hy).1, fin1_eq]
      exact hx⟩
  let b := Sb.max' ⟨x 0, hx_Sb⟩
  have hb_mem := Finset.mem_filter.1 (Sb.max'_mem ⟨x 0, hx_Sb⟩)
  have hb_Icc := Finset.mem_Icc.1 hb_mem.1
  refine ⟨a, b, Finset.mem_Icc.2 ⟨ha_Icc.1, ha_Icc.2.trans hx0.2⟩,
    Finset.mem_Icc.2 ⟨hx0.1.trans hb_Icc.1, hb_Icc.2⟩, ha_Icc.2, hb_Icc.1, fun y hy ↦ ?_, ?_, ?_⟩
  · rcases le_total y (x 0) with hyx | hxy
    · exact ha_mem.2 y (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hy).1, hyx⟩)
    · exact hb_mem.2 y (Finset.mem_Icc.2 ⟨hxy, (Finset.mem_Icc.1 hy).2⟩)
  · refine (eq_or_ne a (-(N : ℤ))).imp_right fun haN ↦ ?_; by_contra hnb
    have hG1 : pt (a - 1) ∈ G₁ := Finset.mem_sdiff.2
      ⟨mem_latticeBox_one_iff.2 ⟨by dsimp [pt]; omega, by dsimp [pt]; omega⟩, hnb⟩
    have := Sa.min'_le (a - 1) (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩,
      fun y hy ↦ by
        rcases eq_or_lt_of_le (Finset.mem_Icc.1 hy).1 with rfl | _
        · exact hG1
        · exact ha_mem.2 y (Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Icc.1 hy).2⟩)⟩); omega
  · refine (eq_or_ne b (N : ℤ)).imp_right fun hbN ↦ ?_; by_contra hnb
    have hG1 : pt (b + 1) ∈ G₁ := Finset.mem_sdiff.2
      ⟨mem_latticeBox_one_iff.2 ⟨by dsimp [pt]; omega, by dsimp [pt]; omega⟩, hnb⟩
    have := Sb.le_max' (b + 1) (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩,
      fun y hy ↦ by
        rcases eq_or_lt_of_le (Finset.mem_Icc.1 hy).2 with h | _
        · rw [h]; exact hG1
        · exact hb_mem.2 y (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hy).1, by omega⟩)⟩); omega

/-- **1D good-union decomposition**: for `1 ≤ N₁`, `2 * N₁ ≤ N`, and any bad set `B_bad`,
`latticeBox 1 N` splits into disjoint `G ∪ B` with `B.card ≤ 8 * N₁ * (B_bad.card + 1)`,
`B = ∅` when `B_bad = ∅`, and every `k ∈ G` covered by a `2 N₁ + 1`-interval `Q_c ⊆ G`
centered at some `c ∈ latticeBox 1 N \ B_bad` that is `N₁`-separated from `G \ Q_c`. -/
theorem exists_goodUnion_decomp {N N₁ : ℕ} (hN₁ : 1 ≤ N₁) (hN : 2 * N₁ ≤ N)
    (B_bad : Finset (Fin 1 → ℤ)) :
    ∃ G B : Finset (Fin 1 → ℤ),
      G ∪ B = latticeBox 1 N ∧ Disjoint G B ∧ B.card ≤ 8 * N₁ * (B_bad.card + 1) ∧
      (B_bad = ∅ → B = ∅ ∧ G = latticeBox 1 N) ∧
      ∀ k ∈ G, ∃ c ∈ latticeBox 1 N, c ∉ B_bad ∧
        let Q_c := (latticeBox 1 N₁).image (fun q ↦ c + q)
        Q_c ⊆ G ∧ k ∈ Q_c ∧ ∀ w ∈ G, w ∉ Q_c → (N₁ : ℝ) < ‖k - w‖ := by
  classical
  let pt : ℤ → (Fin 1 → ℤ) := fun t _ ↦ t
  let B₁ := (latticeBox 1 N).filter fun x ↦ ∃ b ∈ B_bad, ‖x - b‖ ≤ 2 * (N₁ : ℝ)
  let G₁ := latticeBox 1 N \ B₁; let I_box := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let G := G₁.filter fun x ↦ ∃ a ∈ I_box, ∃ b ∈ I_box, a ≤ x 0 ∧ x 0 ≤ b ∧
    2 * (N₁ : ℤ) ≤ b - a ∧ ∀ y ∈ Finset.Icc a b, pt y ∈ G₁
  let B := latticeBox 1 N \ G
  have hG_sub_G₁ : G ⊆ G₁ := Finset.filter_subset _ _
  have hG_sub_box : G ⊆ latticeBox 1 N := hG_sub_G₁.trans Finset.sdiff_subset
  have hB₁_iff {x : Fin 1 → ℤ} :
      x ∈ B₁ ↔ x ∈ latticeBox 1 N ∧ ∃ b ∈ B_bad, |x 0 - b 0| ≤ 2 * (N₁ : ℤ) := by
    simp only [B₁, Finset.mem_filter]; refine and_congr_right fun _ ↦
      exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
    rw [norm_fin_one_eq_abs, Pi.sub_apply]; exact_mod_cast Iff.rfl
  have hG_empty : B_bad = ∅ → B = ∅ ∧ G = latticeBox 1 N := by
    rintro rfl; have hG₁_e : G₁ = latticeBox 1 N := by simp [G₁, B₁]
    have hG_e : G = latticeBox 1 N := Finset.Subset.antisymm hG_sub_box fun x hx ↦
      Finset.mem_filter.2 ⟨hG₁_e ▸ hx, -(N : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩,
        (N : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, (mem_latticeBox_one_iff.1 hx).1,
        (mem_latticeBox_one_iff.1 hx).2, by omega,
        fun _ hy ↦ hG₁_e ▸ mem_latticeBox_one_iff.2 (Finset.mem_Icc.1 hy)⟩
    exact ⟨by simp [B, hG_e], hG_e⟩
  have hG_far {b₀ : Fin 1 → ℤ} (hb₀ : b₀ ∈ B_bad) {y : Fin 1 → ℤ} (hy : y ∈ G) :
      2 * (N₁ : ℤ) < |y 0 - b₀ 0| := lt_of_not_ge fun hle ↦
    (Finset.mem_sdiff.1 (hG_sub_G₁ hy)).2 (hB₁_iff.2 ⟨hG_sub_box hy, b₀, hb₀, hle⟩)
  have hleft_B₁ {a : ℤ} (haG : pt a ∈ G₁) (haB : pt (a - 1) ∈ B₁) :
      ∃ b₀ ∈ B_bad, a = b₀ 0 + 2 * (N₁ : ℤ) + 1 := by
    obtain ⟨_, b₀, hb₀, hdist1⟩ := hB₁_iff.1 haB
    have hdist2 : 2 * (N₁ : ℤ) < |a - b₀ 0| := lt_of_not_ge fun hle ↦
      (Finset.mem_sdiff.1 haG).2 (hB₁_iff.2 ⟨Finset.sdiff_subset haG, b₀, hb₀, hle⟩)
    rw [abs_le] at hdist1; dsimp only [pt] at hdist1
    rcases lt_abs.1 hdist2 with h | h <;> [exact ⟨b₀, hb₀, by omega⟩; omega]
  have hB_card : B.card ≤ 8 * N₁ * (B_bad.card + 1) := by
    let S_left := (Finset.Icc (-(N : ℤ)) (-(N : ℤ) + 2 * (N₁ : ℤ) - 1)).image pt
    let S_bad := B_bad.biUnion fun b₀ ↦
      (Finset.Icc (b₀ 0 - 2 * (N₁ : ℤ)) (b₀ 0 + 4 * (N₁ : ℤ))).image pt
    have hB_cov : B ⊆ S_left ∪ S_bad := fun x hx ↦ by
      obtain ⟨hx_box, hx_nG⟩ := Finset.mem_sdiff.1 hx
      by_cases hxB₁ : x ∈ B₁
      · obtain ⟨_, b₀, hb₀, hdist⟩ := hB₁_iff.1 hxB₁; rw [abs_le] at hdist
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b₀, hb₀,
          Finset.mem_image.2 ⟨x 0, Finset.mem_Icc.2 ⟨by omega, by omega⟩, fin1_eq x⟩⟩)
      · have hxG₁ : x ∈ G₁ := Finset.mem_sdiff.2 ⟨hx_box, hxB₁⟩
        obtain ⟨a, b, haI, hbI, hax, hxb, hIccG₁, ha_end, _⟩ :=
          goodUnion_max_interval x hxG₁
        have hba_lt : b - a < 2 * (N₁ : ℤ) := lt_of_not_ge fun hge ↦
          hx_nG (Finset.mem_filter.2 ⟨hxG₁, a, haI, b, hbI, hax, hxb, hge, hIccG₁⟩)
        rcases ha_end with rfl | haB₁
        · exact Finset.mem_union_left _
            (Finset.mem_image.2 ⟨x 0, Finset.mem_Icc.2 ⟨hax, by omega⟩, fin1_eq x⟩)
        · obtain ⟨b₀, hb₀, ha_eq⟩ :=
            hleft_B₁ (hIccG₁ a (Finset.mem_Icc.2 ⟨le_rfl, hax.trans hxb⟩)) haB₁
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b₀, hb₀,
            Finset.mem_image.2 ⟨x 0, Finset.mem_Icc.2 ⟨by omega, by omega⟩, fin1_eq x⟩⟩)
    have hSl : S_left.card ≤ 8 * N₁ := Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
    have hSb : S_bad.card ≤ 8 * N₁ * B_bad.card := Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun _ _ ↦ (Finset.card_image_le.trans
        (by rw [Int.card_Icc]; omega) : _ ≤ 8 * N₁)).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))
    exact (Finset.card_le_card hB_cov).trans ((Finset.card_union_le _ _).trans (by linarith))
  refine ⟨G, B, Finset.union_sdiff_of_subset hG_sub_box, disjoint_sdiff_self_right,
    hB_card, hG_empty, fun k hkG ↦ ?_⟩
  obtain ⟨_, a', ha'I, b', hb'I, _, _, hba', hIcc'⟩ := Finset.mem_filter.1 hkG
  obtain ⟨a, b, haI, hbI, hak, hkb, hIccG₁, ha_end, hb_end⟩ :=
    goodUnion_max_interval k (hG_sub_G₁ hkG)
  have ha_le : a ≤ a' := le_of_not_gt fun _ ↦ by
    rcases ha_end with rfl | haB₁
    · exact absurd (Finset.mem_Icc.1 ha'I).1 (by omega)
    · exact (Finset.mem_sdiff.1 (hIcc' (a - 1)
        (Finset.mem_Icc.2 ⟨by omega, by omega⟩))).2 haB₁
  have hb_ge : b' ≤ b := le_of_not_gt fun _ ↦ by
    rcases hb_end with rfl | hbB₁
    · exact absurd (Finset.mem_Icc.1 hb'I).2 (by omega)
    · exact (Finset.mem_sdiff.1 (hIcc' (b + 1)
        (Finset.mem_Icc.2 ⟨by omega, by omega⟩))).2 hbB₁
  have hba_ge : 2 * (N₁ : ℤ) ≤ b - a := by omega
  let c₀ : ℤ := min (max (k 0) (a + (N₁ : ℤ))) (b - (N₁ : ℤ))
  let c : Fin 1 → ℤ := pt c₀
  have hc₀ : a + (N₁ : ℤ) ≤ c₀ ∧ c₀ ≤ b - (N₁ : ℤ) := by dsimp only [c₀]; omega
  have hc_box : c ∈ latticeBox 1 N := by
    have ha1 := (Finset.mem_Icc.1 haI).1; have hb2 := (Finset.mem_Icc.1 hbI).2
    exact mem_latticeBox_one_iff.2 ⟨by dsimp [c, pt]; omega, by dsimp [c, pt]; omega⟩
  have hc_nB : c ∉ B_bad := fun hcB ↦
    (Finset.mem_sdiff.1 (hIccG₁ c₀ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))).2
      (hB₁_iff.2 ⟨hc_box, c, hcB, by rw [sub_self, abs_zero]; positivity⟩)
  have hk_dist_c : |k 0 - c₀| ≤ (N₁ : ℤ) := by dsimp only [c₀]; rw [abs_le]; omega
  rw [abs_le] at hk_dist_c; refine ⟨c, hc_box, hc_nB, ?_, ?_, ?_⟩
  · intro y hy; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    have hq0 := mem_latticeBox_one_iff.1 hq
    have hyI : c₀ + q 0 ∈ Finset.Icc a b := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hyG₁ : c + q ∈ G₁ := by
      rw [show c + q = pt (c₀ + q 0) from funext fun i ↦ by rw [Fin.eq_zero i]; rfl]
      exact hIccG₁ _ hyI
    exact Finset.mem_filter.2 ⟨hyG₁, a, haI, b, hbI, (Finset.mem_Icc.1 hyI).1,
      (Finset.mem_Icc.1 hyI).2, hba_ge, hIccG₁⟩
  · refine Finset.mem_image.2 ⟨k - c, mem_latticeBox_one_iff.2
      ⟨by dsimp [c, pt]; omega, by dsimp [c, pt]; omega⟩, by abel⟩
  · intro w hwG hwQ
    have hw_not_c : (N₁ : ℤ) < |w 0 - c₀| := lt_of_not_ge fun hle ↦ by
      rw [abs_le] at hle; exact hwQ (Finset.mem_image.2 ⟨w - c, mem_latticeBox_one_iff.2
        ⟨by dsimp [c, pt]; omega, by dsimp [c, pt]; omega⟩, by abel⟩)
    have hkw_int : (N₁ : ℤ) < |k 0 - w 0| := by
      by_cases hw_in : a ≤ w 0 ∧ w 0 ≤ b
      · dsimp only [c₀] at hw_not_c; rw [lt_abs] at hw_not_c ⊢; omega
      · rcases not_and_or.1 hw_in with hwa | hwb
        · rcases ha_end with rfl | haB₁
          · exact absurd (mem_latticeBox_one_iff.1 (hG_sub_box hwG)).1 (by omega)
          · obtain ⟨b₀, hb₀, ha_eq⟩ :=
              hleft_B₁ (hIccG₁ a (Finset.mem_Icc.2 ⟨le_rfl, hak.trans hkb⟩)) haB₁
            have hfar := hG_far hb₀ hwG; rw [lt_abs] at hfar ⊢; omega
        · rcases hb_end with rfl | hbB₁
          · exact absurd (mem_latticeBox_one_iff.1 (hG_sub_box hwG)).2 (by omega)
          · obtain ⟨_, b₀, hb₀, hdist1⟩ := hB₁_iff.1 hbB₁
            have hdist2 : 2 * (N₁ : ℤ) < |b - b₀ 0| := lt_of_not_ge fun hle ↦
              (Finset.mem_sdiff.1 (hIccG₁ b (Finset.mem_Icc.2 ⟨hak.trans hkb, le_rfl⟩))).2
                (hB₁_iff.2 ⟨hG_sub_box (Finset.mem_filter.2 ⟨hIccG₁ b (Finset.mem_Icc.2
                  ⟨hak.trans hkb, le_rfl⟩), a, haI, b, hbI, hak.trans hkb, le_rfl, hba_ge,
                  hIccG₁⟩), b₀, hb₀, hle⟩)
            rw [abs_le] at hdist1; dsimp only [pt] at hdist1
            have hb_eq : b = b₀ 0 - 2 * (N₁ : ℤ) - 1 := by
              rcases lt_abs.1 hdist2 with h | h <;> omega
            have hfar := hG_far hb₀ hwG; rw [lt_abs] at hfar ⊢; omega
    rw [norm_fin_one_eq_abs, Pi.sub_apply]; exact_mod_cast hkw_int

/-! ### 3. Good-Union Poisson Norm and Exponential Off-Diagonal Decay -/

private lemma greenEntry_sub_eq_of_subset {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {z : ℂ} (hz : z.im ≠ 0) {Q G : Finset (Fin d → ℤ)} (hQG : Q ⊆ G)
    {k v : Fin d → ℤ} (hk : k ∈ Q) (hv : v ∈ G) :
    let H := longRangeOp A V
    greenEntry H (G : Set (Fin d → ℤ)) z k v =
      (if v ∈ Q then greenEntry H (Q : Set (Fin d → ℤ)) z k v else 0) -
        ∑ y ∈ Q, greenEntry H (Q : Set (Fin d → ℤ)) z k y *
          ∑ w ∈ G \ Q, A y w * greenEntry H (G : Set (Fin d → ℤ)) z w v := by
  classical
  intro H; let G' := (G : Set (Fin d → ℤ)); let Q' := (Q : Set (Fin d → ℤ))
  have hH : IsSelfAdjoint H := isSelfAdjoint_longRangeOp hA V
  let ψ := greenOp H G' z (lp.single 2 ⟨v, Finset.mem_coe.2 hv⟩ 1)
  let u := latticeSubspaceIncl G' ψ
  let rhsQ : lp (fun _ : Q' ↦ ℂ) 2 :=
    if hvQ : v ∈ Q then lp.single 2 ⟨v, Finset.mem_coe.2 hvQ⟩ 1 else 0
  have hresG : (restrictedOp H G' - z • .id ℂ _) ψ =
      lp.single 2 ⟨v, Finset.mem_coe.2 hv⟩ 1 := by
    dsimp only [ψ]; rw [greenOp_def]
    exact sub_apply_saResolvent (isSelfAdjoint_restrictedOp hH G') hz _
  have hQ_rhs : latticeRestriction Q' ((H - z • .id ℂ _) u) = rhsQ := by
    ext ⟨y, hyQ⟩; have hyG : y ∈ G' := Finset.mem_coe.2 (hQG (Finset.mem_coe.1 hyQ))
    rw [latticeRestriction_apply, show ((H - z • .id ℂ _) u) y =
      ((restrictedOp H G' - z • .id ℂ _) ψ) ⟨y, hyG⟩ by
        rw [← restrictedOp_sub_smul_id, restrictedOp_apply, latticeRestriction_apply], hresG]
    dsimp only [rhsQ]; split_ifs with hvQ
    · by_cases hyv : y = v
      · subst hyv; simp
      · rw [lp.single_apply_ne (E := fun _ : G' ↦ ℂ) 2 _ 1 fun h ↦ hyv (congrArg Subtype.val h),
          lp.single_apply_ne (E := fun _ : Q' ↦ ℂ) 2 _ 1 fun h ↦ hyv (congrArg Subtype.val h)]
    · rw [lp.single_apply_ne (E := fun _ : G' ↦ ℂ) 2 _ 1 fun h ↦ hvQ (by
        have h' := congrArg Subtype.val h; dsimp at h'; subst h'; exact Finset.mem_coe.1 hyQ),
        lp.coeFn_zero, Pi.zero_apply]
  let uQc := latticeSubspaceIncl Q'ᶜ (latticeRestriction Q'ᶜ u)
  let v_hop := latticeRestriction Q' (longRangeHoppingOp A uQc)
  have hsplit : (restrictedOp H Q' - z • .id ℂ _) (latticeRestriction Q' u) + v_hop = rhsQ := by
    have h0 := hQ_rhs
    rw [← latticeSubspaceIncl_restriction_add_compl Q' u, map_add, map_add] at h0
    have hid_c : latticeRestriction Q' uQc = 0 := by
      ext x; simp [uQc, latticeRestriction_apply,
        latticeSubspaceIncl_apply_of_notMem _ (Set.notMem_compl_iff.2 x.2)]
    have hpot_c : latticeRestriction Q' (potentialOp V uQc) = 0 := by
      ext x; simp [uQc, latticeRestriction_apply, potentialOp_apply hV,
        latticeSubspaceIncl_apply_of_notMem _ (Set.notMem_compl_iff.2 x.2)]
    rwa [show latticeRestriction Q' ((H - z • .id ℂ _)
        (latticeSubspaceIncl Q' (latticeRestriction Q' u))) =
        (restrictedOp H Q' - z • .id ℂ _) (latticeRestriction Q' u) by
          rw [← restrictedOp_sub_smul_id, restrictedOp_apply],
      show latticeRestriction Q' ((H - z • .id ℂ _) uQc) = v_hop by
        dsimp only [H]; rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub,
          map_smul, hid_c, smul_zero, sub_zero, longRangeOp_def A V, add_apply, map_add,
          hpot_c, add_zero]] at h0
  have huQ : latticeRestriction Q' u = greenOp H Q' z rhsQ - greenOp H Q' z v_hop := by
    rw [← map_sub, ← eq_sub_of_add_eq hsplit, greenOp_def]
    exact (saResolvent_sub_apply (isSelfAdjoint_restrictedOp hH Q') hz _).symm
  have hv_coord (y : Fin d → ℤ) (hy : y ∈ Q) :
      v_hop ⟨y, Finset.mem_coe.2 hy⟩ = ∑ w ∈ G \ Q, A y w * greenEntry H G' z w v := by
    dsimp only [v_hop, uQc]; rw [latticeRestriction_apply, longRangeHoppingOp_apply hA,
      tsum_eq_sum (s := G \ Q) (fun n' hn' ↦ by
        by_cases hnQ : n' ∈ Q
        · rw [latticeSubspaceIncl_apply_of_notMem _
            (Set.notMem_compl_iff.2 (Finset.mem_coe.2 hnQ)), mul_zero]
        · rw [latticeSubspaceIncl_apply_of_mem _ ((Set.mem_compl_iff Q' n').2
            (Finset.mem_coe.not.2 hnQ)), latticeRestriction_apply]
          dsimp only [u]; rw [latticeSubspaceIncl_apply_of_notMem _
            (Finset.mem_coe.not.2 fun hG ↦ hn' (Finset.mem_sdiff.2 ⟨hG, hnQ⟩)), mul_zero])]
    refine Finset.sum_congr rfl fun w hw ↦ ?_; obtain ⟨hwG, hwQ⟩ := Finset.mem_sdiff.1 hw
    rw [latticeSubspaceIncl_apply_of_mem _ ((Set.mem_compl_iff Q' w).2
      (Finset.mem_coe.not.2 hwQ)), latticeRestriction_apply]
    dsimp only [u]; rw [latticeSubspaceIncl_apply_of_mem _ (Finset.mem_coe.2 hwG),
      greenEntry_apply_of_mem H z (Finset.mem_coe.2 hwG) (Finset.mem_coe.2 hv)]
  have heval := congrArg (fun f : lp (fun _ : Q' ↦ ℂ) 2 ↦ f ⟨k, Finset.mem_coe.2 hk⟩) huQ
  have hLHS : (latticeRestriction Q' u) ⟨k, Finset.mem_coe.2 hk⟩ = greenEntry H G' z k v := by
    rw [latticeRestriction_apply]; dsimp only [u]
    rw [latticeSubspaceIncl_apply_of_mem _ (Finset.mem_coe.2 (hQG hk)),
      greenEntry_apply_of_mem H z (Finset.mem_coe.2 (hQG hk)) (Finset.mem_coe.2 hv)]
  rw [hLHS, lp.coeFn_sub, Pi.sub_apply] at heval; rw [heval]; congr 1
  · dsimp only [rhsQ]; split_ifs with hvQ
    · exact (greenEntry_apply_of_mem H z (Finset.mem_coe.2 hk) (Finset.mem_coe.2 hvQ)).symm
    · simp
  · conv_lhs => rw [lp_finset_expand Q v_hop, map_sum, lp.coeFn_sum, Finset.sum_apply]
    rw [← Finset.sum_attach Q]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      greenEntry_apply_of_mem H z (Finset.mem_coe.2 hk) (Finset.mem_coe.2 y.2),
      hv_coord y.1 y.2, mul_comm]

private lemma sum_exp_shifted_tail_le {c₁ η δ : ℝ} (hc₁ : 0 < c₁) (hη_c1 : η ≤ c₁ / 2)
    {G Q : Finset (Fin 1 → ℤ)} {N₁ : ℕ} {k y : Fin 1 → ℤ}
    (hQsep : ∀ w ∈ G, w ∉ Q → (N₁ : ℝ) < ‖k - w‖) (hlt : ‖k - y‖ < δ) :
    ∑ w ∈ G \ Q, Real.exp (-(c₁ - η) * ‖y - w‖) ≤
      Real.exp (-(c₁ / 2) * ((N₁ : ℝ) - δ)) *
        ∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖) := by
  let s : ℤ := ⌈(N₁ : ℝ) - δ⌉
  have hs_lt : (s : ℝ) < (N₁ : ℝ) - δ + 1 := Int.ceil_lt_add_one _
  let f_y : (Fin 1 → ℤ) → (Fin 1 → ℤ) := fun w _ ↦
    if y 0 ≤ w 0 then (w 0 - y 0) - s else (w 0 - y 0) + s
  have hdist_yw : ∀ w ∈ G \ Q, s + 1 ≤ |w 0 - y 0| := fun w hw ↦ by
    obtain ⟨hwG, hwQ⟩ := Finset.mem_sdiff.1 hw
    have hkw_int : (N₁ : ℤ) < |k 0 - w 0| := by
      have h := hQsep w hwG hwQ; rw [norm_fin_one_eq_abs, Pi.sub_apply] at h; exact_mod_cast h
    have hkw_ge : ((N₁ : ℝ) + 1) ≤ ‖k - w‖ := by
      rw [norm_fin_one_eq_abs, Pi.sub_apply]
      rcases abs_cases (k 0 - w 0) with _ | _ <;> exact_mod_cast (by omega : (N₁ : ℤ) + 1 ≤ _)
    have htri := norm_add_le (k - y) (y - w)
    rw [show (k - y) + (y - w) = k - w by abel] at htri
    have hyw_gt : (s : ℝ) < ‖y - w‖ := by linarith
    rw [norm_fin_one_eq_abs, Pi.sub_apply] at hyw_gt
    have hyw_int : s < |w 0 - y 0| := by rw [abs_sub_comm]; exact_mod_cast hyw_gt
    rcases abs_cases (w 0 - y 0) with _ | _ <;> omega
  have hf_inj : Set.InjOn f_y (G \ Q : Finset (Fin 1 → ℤ)) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h1 := hdist_yw w₁ hw₁; have h2 := hdist_yw w₂ hw₂
    have heq0 := congrFun heq 0; dsimp only [f_y] at heq0; ext i; rw [Fin.eq_zero i]
    by_cases hy1 : y 0 ≤ w₁ 0 <;> by_cases hy2 : y 0 ≤ w₂ 0 <;>
      simp only [hy1, hy2, ↓reduceIte] at heq0 <;>
      rcases abs_cases (w₁ 0 - y 0) with _ | _ <;>
      rcases abs_cases (w₂ 0 - y 0) with _ | _ <;> omega
  have hf_norm : ∀ w ∈ G \ Q, ((N₁ : ℝ) - δ) + ‖f_y w‖ ≤ ‖y - w‖ := fun w hw ↦ by
    have h1 := hdist_yw w hw; have hs_ge : (N₁ : ℝ) - δ ≤ (s : ℝ) := Int.le_ceil _
    rw [norm_fin_one_eq_abs, norm_fin_one_eq_abs, Pi.sub_apply]; dsimp only [f_y]
    by_cases hyw : y 0 ≤ w 0 <;> simp only [hyw, ↓reduceIte] <;> push_cast
    · rw [abs_of_nonneg (by omega)] at h1
      have h1' : (0 : ℝ) ≤ (w 0 : ℝ) - y 0 - s := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ w 0 - y 0 - s)
      have h2' : (y 0 : ℝ) - w 0 ≤ 0 := by exact_mod_cast (by omega : y 0 - w 0 ≤ 0)
      rw [abs_of_nonneg h1', abs_of_nonpos h2']; linarith
    · rw [abs_of_neg (by omega)] at h1
      have h1' : (w 0 : ℝ) - y 0 + s ≤ 0 := by
        exact_mod_cast (by omega : w 0 - y 0 + s ≤ 0)
      have h2' : (0 : ℝ) ≤ (y 0 : ℝ) - w 0 := by exact_mod_cast (by omega : (0 : ℤ) ≤ y 0 - w 0)
      rw [abs_of_nonpos h1', abs_of_nonneg h2']; linarith
  calc ∑ w ∈ G \ Q, Real.exp (-(c₁ - η) * ‖y - w‖)
      ≤ ∑ w ∈ G \ Q, Real.exp (-(c₁ / 2) * ((N₁ : ℝ) - δ) + -(c₁ / 2) * ‖f_y w‖) :=
        Finset.sum_le_sum fun w hw ↦ Real.exp_le_exp.2 (by
          have := hf_norm w hw; nlinarith [norm_nonneg (y - w)])
    _ = Real.exp (-(c₁ / 2) * ((N₁ : ℝ) - δ)) *
          ∑ m ∈ (G \ Q).image f_y, Real.exp (-(c₁ / 2) * ‖m‖) := by
        simp_rw [Real.exp_add]; rw [← Finset.mul_sum, Finset.sum_image hf_inj]
    _ ≤ Real.exp (-(c₁ / 2) * ((N₁ : ℝ) - δ)) *
          ∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖) := mul_le_mul_of_nonneg_left
        ((summable_exp_neg_mul_norm (d := 1) (half_pos hc₁)).sum_le_tsum _ fun _ _ ↦
          (Real.exp_pos _).le) (Real.exp_pos _).le

/-- **Good-union off-diagonal Green's function decay (1D)**: if every `k ∈ G` lies in a local
subset `Q ⊆ G` of size `≤ 2 N₁ + 1` separated from `G \ Q` by `> N₁` and obeying local norm
and decay bounds `(M_q, M_off, c₂)` beyond cutoff `δ` satisfying the multi-scale contraction
inequality, then `‖G_G(z)(u, v)‖ ≤ 2 (M_q e^{η δ} + M_off) e^{-η ‖u - v‖}` for all `u, v ∈ G`. -/
theorem greenEntry_goodUnion_le {C₁ c₁ c₂ M_q M_off η δ : ℝ}
    {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin 1 → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {z : ℂ} (hz : z.im ≠ 0) (G : Finset (Fin 1 → ℤ)) (N₁ : ℕ)
    (hMq : 0 ≤ M_q) (hMoff : 0 ≤ M_off) (hη0 : 0 ≤ η) (hη_le : η ≤ min (c₁ / 2) c₂)
    (hcover : ∀ k ∈ G, ∃ Q : Finset (Fin 1 → ℤ),
      Q ⊆ G ∧ k ∈ Q ∧ Q.card ≤ 2 * N₁ + 1 ∧
      (∀ w ∈ G, w ∉ Q → (N₁ : ℝ) < ‖k - w‖) ∧
      ‖greenOp (longRangeOp A V) (Q : Set (Fin 1 → ℤ)) z‖ ≤ M_q ∧
      ∀ a ∈ Q, ∀ c ∈ Q, δ ≤ ‖a - c‖ →
        ‖greenEntry (longRangeOp A V) (Q : Set (Fin 1 → ℤ)) z a c‖ ≤
          M_off * Real.exp (-c₂ * ‖a - c‖))
    (hcontr : (2 * (N₁ : ℝ) + 1) * C₁ *
        (∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖)) *
        (M_q * Real.exp (-(c₁ / 2) * ((N₁ : ℝ) - δ) + η * δ) +
          M_off * Real.exp (-(c₂ - η) * δ)) ≤ 1 / 2) :
    ∀ u ∈ G, ∀ v ∈ G, ‖greenEntry (longRangeOp A V) (G : Set (Fin 1 → ℤ)) z u v‖ ≤
      2 * (M_q * Real.exp (η * δ) + M_off) * Real.exp (-η * ‖u - v‖) := by
  classical
  obtain ⟨hC₁, hc₁, hdec, _⟩ := isLongRangeKernel_iff.1 hA
  have hη_c1 : η ≤ c₁ / 2 := hη_le.trans (min_le_left _ _)
  have hη_c2 : η ≤ c₂ := hη_le.trans (min_le_right _ _)
  have hS₁_sum := summable_exp_neg_mul_norm (d := 1) (half_pos hc₁)
  let S₁ : ℝ := ∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖)
  set H := longRangeOp A V; let G' := (G : Set (Fin 1 → ℤ))
  let M₀ : ℝ := M_q * Real.exp (η * δ) + M_off
  intro u hu v hv
  let Φ : (Fin 1 → ℤ) → ℝ := fun x ↦ Real.exp (η * ‖x - v‖)
  let M_sup : ℝ := G.sup' ⟨v, hv⟩ fun x ↦ Φ x * ‖greenEntry H G' z x v‖
  have hM_sup_nonneg : 0 ≤ M_sup :=
    le_trans (by positivity) (Finset.le_sup' (fun x ↦ Φ x * ‖greenEntry H G' z x v‖) hv)
  have hstep : ∀ k ∈ G, Φ k * ‖greenEntry H G' z k v‖ ≤ M₀ + (1 / 2) * M_sup := fun k hk ↦ by
    obtain ⟨Q, hQG, hkQ, hQcard, hQsep, hQop, hQoff⟩ := hcover k hk
    let Q' := (Q : Set (Fin 1 → ℤ))
    have hpois := greenEntry_sub_eq_of_subset hA hV hz hQG hkQ hv
    have hdir : Φ k * ‖if v ∈ Q then greenEntry H Q' z k v else 0‖ ≤ M₀ := by
      split_ifs with hvQ
      · by_cases hdist : δ ≤ ‖k - v‖
        · have h2 : Real.exp (η * ‖k - v‖) * (M_off * Real.exp (-c₂ * ‖k - v‖)) ≤ M_off := by
            rw [mul_left_comm, ← Real.exp_add]
            exact (mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg (k - v)]))
              hMoff).trans_eq (mul_one _)
          exact ((mul_le_mul_of_nonneg_left (hQoff k hkQ v hvQ hdist) (Real.exp_pos _).le).trans
            h2).trans (le_add_of_nonneg_left (by positivity))
        · exact (mul_le_mul
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (lt_of_not_ge hdist).le hη0))
            ((norm_greenEntry_le_norm_greenOp H _ z k v).trans hQop) (norm_nonneg _)
            (Real.exp_pos _).le).trans (by rw [mul_comm]; exact le_add_of_nonneg_right hMoff)
      · rw [norm_zero, mul_zero]; positivity
    let E_tail : ℝ :=
      M_q * Real.exp (-(c₁ / 2) * ((N₁ : ℝ) - δ) + η * δ) +
      M_off * Real.exp (-(c₂ - η) * δ)
    have hy_term : ∀ y ∈ Q, ‖greenEntry H Q' z k y‖ *
        (Φ k * ‖∑ w ∈ G \ Q, A y w * greenEntry H G' z w v‖) ≤ M_sup * C₁ * S₁ * E_tail := by
      intro y hy
      have hw_bound (w : Fin 1 → ℤ) (hw : w ∈ G \ Q) : Φ k * ‖A y w * greenEntry H G' z w v‖ ≤
          M_sup * C₁ * Real.exp (η * ‖k - y‖) * Real.exp (-(c₁ - η) * ‖y - w‖) := by
        have hMw := Finset.le_sup' (fun x ↦ Φ x * ‖greenEntry H G' z x v‖)
          (Finset.mem_sdiff.1 hw).1
        have htri : ‖k - v‖ ≤ ‖k - y‖ + ‖y - w‖ + ‖w - v‖ :=
          (norm_sub_le_norm_sub_add_norm_sub k w v).trans
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub k y w) le_rfl)
        have hΦu : Φ k * ‖greenEntry H G' z w v‖ ≤
            Real.exp (η * ‖k - y‖) * Real.exp (η * ‖y - w‖) * M_sup := by
          have hΦ_kw : Φ k ≤ Real.exp (η * ‖k - y‖) * Real.exp (η * ‖y - w‖) * Φ w := by
            dsimp only [Φ]; rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; nlinarith
          exact (mul_le_mul_of_nonneg_right hΦ_kw (norm_nonneg _)).trans
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hMw (by positivity))
        rw [norm_mul, mul_left_comm]
        exact (mul_le_mul (hdec y w) hΦu (by positivity) (by positivity)).trans_eq (by
          rw [show Real.exp (-(c₁ - η) * ‖y - w‖) = Real.exp (-c₁ * ‖y - w‖) *
            Real.exp (η * ‖y - w‖) by rw [← Real.exp_add]; congr 1; ring]; ring)
      have hsum_w : Φ k * ‖∑ w ∈ G \ Q, A y w * greenEntry H G' z w v‖ ≤
          M_sup * C₁ * Real.exp (η * ‖k - y‖) *
            ∑ w ∈ G \ Q, Real.exp (-(c₁ - η) * ‖y - w‖) := by
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
        rw [Finset.mul_sum]; exact (Finset.sum_le_sum hw_bound).trans_eq (Finset.mul_sum _ _ _).symm
      by_cases hdist : δ ≤ ‖k - y‖
      · have hsum_S₁ : ∑ w ∈ G \ Q, Real.exp (-(c₁ - η) * ‖y - w‖) ≤ S₁ := by
          have himg : ∑ w ∈ G \ Q, Real.exp (-(c₁ / 2) * ‖y - w‖) =
              ∑ m ∈ (G \ Q).image (fun w ↦ y - w), Real.exp (-(c₁ / 2) * ‖m‖) :=
            (Finset.sum_image (f := fun m ↦ Real.exp (-(c₁ / 2) * ‖m‖))
              fun _ _ _ _ h ↦ sub_right_injective h).symm
          exact (Finset.sum_le_sum fun w _ ↦ Real.exp_le_exp.2
            (by nlinarith [norm_nonneg (y - w)])).trans
            (himg ▸ hS₁_sum.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le)
        have hG_off : ‖greenEntry H Q' z k y‖ * Real.exp (η * ‖k - y‖) ≤
            M_off * Real.exp (-(c₂ - η) * δ) := by
          refine (mul_le_mul_of_nonneg_right (hQoff k hkQ y hy hdist) (Real.exp_pos _).le).trans ?_
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hMoff
        have h1 := mul_le_mul_of_nonneg_left (hsum_w.trans (mul_le_mul_of_nonneg_left hsum_S₁
          (by positivity))) (norm_nonneg (greenEntry H Q' z k y))
        rw [show ‖greenEntry H Q' z k y‖ * (M_sup * C₁ * Real.exp (η * ‖k - y‖) * S₁) =
          M_sup * C₁ * S₁ * (‖greenEntry H Q' z k y‖ * Real.exp (η * ‖k - y‖)) by ring] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left hG_off (by positivity)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)))
      · have hlt : ‖k - y‖ < δ := lt_of_not_ge hdist
        have h1 := mul_le_mul ((norm_greenEntry_le_norm_greenOp H _ z k y).trans hQop)
          (hsum_w.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left hlt.le hη0)) (by positivity))
            (sum_exp_shifted_tail_le hc₁ hη_c1 hQsep hlt)
            (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (by positivity))) (by positivity) hMq
        rw [show M_q * (M_sup * C₁ * Real.exp (η * δ) *
            (Real.exp (-(c₁ / 2) * ((N₁ : ℝ) - δ)) * S₁)) = M_sup * C₁ * S₁ *
              (M_q * Real.exp (-(c₁ / 2) * ((N₁ : ℝ) - δ) + η * δ)) by
            rw [Real.exp_add]; ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
          (by positivity))
    have hsum_pois : Φ k * ‖∑ y ∈ Q, greenEntry H Q' z k y *
        ∑ w ∈ G \ Q, A y w * greenEntry H G' z w v‖ ≤ (1 / 2) * M_sup := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
      rw [Finset.mul_sum]
      refine ((Finset.sum_le_sum fun y hy ↦ (le_of_eq (by rw [norm_mul]; ring)).trans
        (hy_term y hy)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
      refine (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hQcard : (Q.card : ℝ) ≤ 2 * (N₁ : ℝ) + 1) (by positivity)).trans ?_
      rw [show (2 * (N₁ : ℝ) + 1) * (M_sup * C₁ * S₁ * E_tail) =
        M_sup * ((2 * (N₁ : ℝ) + 1) * C₁ * S₁ * E_tail) by ring, mul_comm (1 / 2)]
      exact mul_le_mul_of_nonneg_left hcontr hM_sup_nonneg
    have htri : Φ k * ‖greenEntry H G' z k v‖ ≤
        Φ k * ‖if v ∈ Q then greenEntry H Q' z k v else 0‖ + Φ k *
          ‖∑ y ∈ Q, greenEntry H Q' z k y * ∑ w ∈ G \ Q, A y w * greenEntry H G' z w v‖ := by
      rw [hpois, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
    exact htri.trans (add_le_add hdir hsum_pois)
  have hM_sup_le : M_sup ≤ 2 * M₀ := by
    obtain ⟨k₀, hk₀, hmax⟩ :=
      G.exists_mem_eq_sup' ⟨v, hv⟩ (fun x ↦ Φ x * ‖greenEntry H G' z x v‖)
    have h1 := hstep k₀ hk₀; rw [← hmax] at h1; linarith
  have hu_le := (Finset.le_sup' (fun x ↦ Φ x * ‖greenEntry H G' z x v‖) hu).trans hM_sup_le
  exact ((le_inv_mul_iff₀ (Real.exp_pos (η * ‖u - v‖))).2 hu_le).trans_eq
    (by dsimp only [M₀]; rw [mul_comm, ← Real.exp_neg, neg_mul])

/-- **Good-union operator-norm bound (1D)**: under the hypotheses of `greenEntry_goodUnion_le`
with `0 < η` and cutoff `δ`, Schur's test gives
`‖G_G(z)‖ ≤ 2 (M_q e^{η δ} + M_off) ∑_{m ∈ ℤ} e^{-η ‖m‖}`. -/
theorem norm_greenOp_goodUnion_le {C₁ c₁ c₂ M_q M_off η δ : ℝ}
    {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin 1 → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {z : ℂ} (hz : z.im ≠ 0) (G : Finset (Fin 1 → ℤ)) (N₁ : ℕ)
    (hMq : 0 ≤ M_q) (hMoff : 0 ≤ M_off) (hη_pos : 0 < η) (hη_le : η ≤ min (c₁ / 2) c₂)
    (hcover : ∀ k ∈ G, ∃ Q : Finset (Fin 1 → ℤ),
      Q ⊆ G ∧ k ∈ Q ∧ Q.card ≤ 2 * N₁ + 1 ∧
      (∀ w ∈ G, w ∉ Q → (N₁ : ℝ) < ‖k - w‖) ∧
      ‖greenOp (longRangeOp A V) (Q : Set (Fin 1 → ℤ)) z‖ ≤ M_q ∧
      ∀ a ∈ Q, ∀ c ∈ Q, δ ≤ ‖a - c‖ →
        ‖greenEntry (longRangeOp A V) (Q : Set (Fin 1 → ℤ)) z a c‖ ≤
          M_off * Real.exp (-c₂ * ‖a - c‖))
    (hcontr : (2 * (N₁ : ℝ) + 1) * C₁ *
        (∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖)) *
        (M_q * Real.exp (-(c₁ / 2) * ((N₁ : ℝ) - δ) + η * δ) +
          M_off * Real.exp (-(c₂ - η) * δ)) ≤ 1 / 2) :
    ‖greenOp (longRangeOp A V) (G : Set (Fin 1 → ℤ)) z‖ ≤
      2 * (M_q * Real.exp (η * δ) + M_off) *
        (∑' m : Fin 1 → ℤ, Real.exp (-η * ‖m‖)) := by
  classical
  let H := longRangeOp A V; let G' := (G : Set (Fin 1 → ℤ))
  let K_G : ℝ := 2 * (M_q * Real.exp (η * δ) + M_off)
  have hentry := greenEntry_goodUnion_le hA hV hz G N₁ hMq hMoff hη_pos.le hη_le hcover hcontr
  let K_mat : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ := fun u v ↦
    if u ∈ G ∧ v ∈ G then greenEntry H G' z u v else 0
  have hSchur : HasSchurBound K_mat (K_G * ∑' m : Fin 1 → ℤ, Real.exp (-η * ‖m‖)) := by
    have h1 := hasSchurBound_of_radial_le K_mat
      ((summable_exp_neg_mul_norm (d := 1) hη_pos).mul_left K_G) fun u v ↦ by
      dsimp only [K_mat]; split_ifs with h
      · exact hentry u h.1 v h.2
      · rw [norm_zero]; exact mul_nonneg (by positivity) (Real.exp_pos _).le
    rwa [tsum_mul_left] at h1
  have hop_eq : greenOp H G' z = restrictedOp (longRangeHoppingOp K_mat) G' := by
    ext f x
    rw [show (greenOp H G' z f) x =
        ∑ v ∈ G.attach, greenEntry H G' z x.1 v.1 * f ⟨v.1, Finset.mem_coe.2 v.2⟩ by
          conv_lhs => rw [lp_finset_expand G f, map_sum, lp.coeFn_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            greenEntry_apply_of_mem H z x.2 (Finset.mem_coe.2 v.2), mul_comm],
      restrictedOp_hop_apply G hSchur f x]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simp only [K_mat, Finset.mem_coe.1 x.2, v.2, and_self, ↓reduceIte]
  rw [hop_eq]
  exact (norm_restrictedOp_le _ G').trans (norm_longRangeHoppingOp_le_of_hasSchurBound hSchur)

/-! ### 4. Good-Site Distance, Block Schur Complement, and Conjugated Cramer Bounds -/

/-- Number of good sites in `G` in `(min (x 0) (y 0), max (x 0) (y 0)]`. -/
def goodSiteDist (G : Finset (Fin 1 → ℤ)) (x y : Fin 1 → ℤ) : ℕ :=
  ((Finset.Ioc (min (x 0) (y 0)) (max (x 0) (y 0))).filter fun m ↦ (fun _ ↦ m) ∈ G).card

/-- Definitional equality for `goodSiteDist`. -/
lemma goodSiteDist_def (G : Finset (Fin 1 → ℤ)) (x y : Fin 1 → ℤ) :
    goodSiteDist G x y = ((Finset.Ioc (min (x 0) (y 0)) (max (x 0) (y 0))).filter
      fun m ↦ (fun _ ↦ m) ∈ G).card := by rfl

/-- Symmetry of `goodSiteDist`. -/
lemma goodSiteDist_comm (G : Finset (Fin 1 → ℤ)) (x y : Fin 1 → ℤ) :
    goodSiteDist G x y = goodSiteDist G y x := by simp only [goodSiteDist_def, min_comm, max_comm]

/-- Self-distance vanishes for `goodSiteDist`. -/
@[simp]
lemma goodSiteDist_self (G : Finset (Fin 1 → ℤ)) (x : Fin 1 → ℤ) :
    goodSiteDist G x x = 0 := by simp [goodSiteDist_def]

/-- Triangle inequality for `goodSiteDist`. -/
theorem goodSiteDist_triangle (G : Finset (Fin 1 → ℤ)) (x y z : Fin 1 → ℤ) :
    goodSiteDist G x z ≤ goodSiteDist G x y + goodSiteDist G y z := by
  simp only [goodSiteDist_def]
  refine (Finset.card_le_card fun m hm ↦ ?_).trans (Finset.card_union_le _ _)
  obtain ⟨hmI, hmG⟩ := Finset.mem_filter.1 hm; obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.1 hmI
  have hm_lt : min (x 0) (y 0) < m ∧ min (y 0) (z 0) ≤ max (x 0) (z 0) → True := fun _ ↦ trivial
  rcases le_or_gt m (y 0) with hmy | hym
  · rw [Finset.mem_union]; by_cases hxy : min (x 0) (z 0) = x 0
    · left; exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, by omega⟩, hmG⟩
    · right; refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨?_, ?_⟩, hmG⟩ <;> omega
  · rw [Finset.mem_union]; by_cases hxz : max (x 0) (z 0) = z 0
    · right; exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, by omega⟩, hmG⟩
    · left; refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨?_, ?_⟩, hmG⟩ <;> omega

private lemma card_Ioc_eq_norm (x y : Fin 1 → ℤ) :
    ((Finset.Ioc (min (x 0) (y 0)) (max (x 0) (y 0))).card : ℝ) = ‖x - y‖ := by
  rw [norm_fin_one_eq_abs, Pi.sub_apply, Int.card_Ioc]
  have hmax : max (x 0) (y 0) - min (x 0) (y 0) = |x 0 - y 0| := by
    rcases le_total (x 0) (y 0) with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg]
  rw [hmax, ← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg _), Int.cast_abs, Int.cast_sub]

/-- `goodSiteDist G x y` is bounded above by `‖x - y‖`. -/
theorem goodSiteDist_le_norm (G : Finset (Fin 1 → ℤ)) (x y : Fin 1 → ℤ) :
    (goodSiteDist G x y : ℝ) ≤ ‖x - y‖ := by
  rw [goodSiteDist_def, ← card_Ioc_eq_norm x y]; exact_mod_cast Finset.card_filter_le _ _

/-- Reverse triangle inequality: `|goodSiteDist G x z - goodSiteDist G y z| ≤ ‖x - y‖`. -/
theorem abs_goodSiteDist_sub_le_norm (G : Finset (Fin 1 → ℤ)) (x y z : Fin 1 → ℤ) :
    |(goodSiteDist G x z : ℝ) - (goodSiteDist G y z : ℝ)| ≤ ‖x - y‖ := by
  have h1 : (goodSiteDist G x z : ℝ) ≤ goodSiteDist G x y + goodSiteDist G y z := by
    exact_mod_cast goodSiteDist_triangle G x y z
  have h2 : (goodSiteDist G y z : ℝ) ≤ goodSiteDist G x y + goodSiteDist G x z := by
    exact_mod_cast (goodSiteDist_comm G x y ▸ goodSiteDist_triangle G y x z)
  have hle := goodSiteDist_le_norm G x y; rw [abs_sub_le_iff]; constructor <;> linarith

/-- Lower bound on `goodSiteDist G x y` when `G ∪ B = latticeBox 1 N`:
`‖x - y‖ - B.card ≤ goodSiteDist G x y`. -/
theorem norm_sub_card_le_goodSiteDist {N : ℕ} {G B : Finset (Fin 1 → ℤ)}
    (hGB : G ∪ B = latticeBox 1 N) {x y : Fin 1 → ℤ}
    (hx : x ∈ G ∪ B) (hy : y ∈ G ∪ B) :
    ‖x - y‖ - (B.card : ℝ) ≤ (goodSiteDist G x y : ℝ) := by
  rw [hGB] at hx hy
  obtain ⟨hx1, hx2⟩ := mem_latticeBox_one_iff.1 hx
  obtain ⟨hy1, hy2⟩ := mem_latticeBox_one_iff.1 hy
  let I := Finset.Ioc (min (x 0) (y 0)) (max (x 0) (y 0))
  let IG := I.filter fun m ↦ (fun _ ↦ m) ∈ G; let IB := I.filter fun m ↦ (fun _ ↦ m) ∈ B
  have hI_sub : I ⊆ IG ∪ IB := fun m hm ↦ by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.1 hm
    have hm_box : (fun _ ↦ m) ∈ latticeBox 1 N := mem_latticeBox_one_iff.2 ⟨by omega, by omega⟩
    rw [← hGB, Finset.mem_union] at hm_box; rcases hm_box with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hm, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hm, h⟩)
  have hIB_le : IB.card ≤ B.card := by
    rw [← Finset.card_image_of_injOn (f := fun m : ℤ ↦ (fun _ : Fin 1 ↦ m))
      fun _ _ _ _ h ↦ congrFun h 0]
    exact Finset.card_le_card fun z hz ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz; exact (Finset.mem_filter.1 hm).2
  have hI_leR : (I.card : ℝ) ≤ (goodSiteDist G x y : ℝ) + (B.card : ℝ) := by
    rw [goodSiteDist_def]; exact_mod_cast (Finset.card_le_card hI_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hIB_le IG.card))
  rw [← card_Ioc_eq_norm x y]; linarith

section BlockSchur

variable {ι R : Type*} [DecidableEq ι]

/-- Canonical equivalence `G ⊕ B ≃ (G ∪ B : Finset ι)` for disjoint finsets `G, B`. -/
@[expose] def sumEquivUnion (G B : Finset ι) (hdisj : Disjoint G B) :
    G ⊕ B ≃ (G ∪ B : Finset ι) where
  toFun
    | .inl x => ⟨x.1, Finset.mem_union_left B x.2⟩
    | .inr y => ⟨y.1, Finset.mem_union_right G y.2⟩
  invFun z := if h : z.1 ∈ G then .inl ⟨z.1, h⟩
    else .inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left h⟩
  left_inv x := by rcases x with x | y <;> simp [Finset.disjoint_right.mp hdisj]
  right_inv z := by by_cases h : z.1 ∈ G <;> simp [h]

@[simp]
lemma sumEquivUnion_inl (G B : Finset ι) (hdisj : Disjoint G B) (x : G) :
    sumEquivUnion G B hdisj (.inl x) = ⟨x.1, Finset.mem_union_left B x.2⟩ := by rfl

@[simp]
lemma sumEquivUnion_inr (G B : Finset ι) (hdisj : Disjoint G B) (y : B) :
    sumEquivUnion G B hdisj (.inr y) = ⟨y.1, Finset.mem_union_right G y.2⟩ := by rfl

private lemma submatrix_union_sumEquivUnion (M : Matrix ι ι R) (G B : Finset ι)
    (hdisj : Disjoint G B) :
    (M.submatrix (Subtype.val : (G ∪ B : Finset ι) → ι) Subtype.val).submatrix
        (sumEquivUnion G B hdisj) (sumEquivUnion G B hdisj) =
      Matrix.fromBlocks (M.submatrix (Subtype.val : G → ι) (Subtype.val : G → ι))
        (M.submatrix (Subtype.val : G → ι) (Subtype.val : B → ι))
        (M.submatrix (Subtype.val : B → ι) (Subtype.val : G → ι))
        (M.submatrix (Subtype.val : B → ι) (Subtype.val : B → ι)) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl

variable [CommRing R]

/-- Block Schur complement `M_BB - M_BG * M_GG⁻¹ * M_GB` of `M : Matrix ι ι R` with respect
to finite index blocks `G, B : Finset ι`. -/
def schurComp (M : Matrix ι ι R) (G B : Finset ι) : Matrix B B R :=
  M.submatrix (Subtype.val : B → ι) (Subtype.val : B → ι) -
    M.submatrix (Subtype.val : B → ι) (Subtype.val : G → ι) *
      (M.submatrix (Subtype.val : G → ι) (Subtype.val : G → ι))⁻¹ *
      M.submatrix (Subtype.val : G → ι) (Subtype.val : B → ι)

/-- Definitional equality for `schurComp`. -/
lemma schurComp_def (M : Matrix ι ι R) (G B : Finset ι) :
    schurComp M G B = M.submatrix (Subtype.val : B → ι) (Subtype.val : B → ι) -
      M.submatrix (Subtype.val : B → ι) (Subtype.val : G → ι) *
        (M.submatrix (Subtype.val : G → ι) (Subtype.val : G → ι))⁻¹ *
        M.submatrix (Subtype.val : G → ι) (Subtype.val : B → ι) := by rfl

/-- Determinant factorization `det(M_{G∪B}) = det(M_{GG}) * det(schurComp M G B)` when
`G, B` are disjoint and `det(M_{GG})` is a unit. -/
theorem det_submatrix_union_eq_mul_det_schurComp (M : Matrix ι ι R) {G B : Finset ι}
    (hdisj : Disjoint G B)
    (hG : IsUnit (M.submatrix (Subtype.val : G → ι) Subtype.val).det) :
    (M.submatrix (Subtype.val : (G ∪ B : Finset ι) → ι) Subtype.val).det =
      (M.submatrix (Subtype.val : G → ι) Subtype.val).det * (schurComp M G B).det := by
  cases ((Matrix.isUnit_iff_isUnit_det _).2 hG).nonempty_invertible
  rw [← Matrix.det_submatrix_equiv_self (sumEquivUnion G B hdisj) _,
    submatrix_union_sumEquivUnion M G B hdisj, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv, schurComp_def]

/-- Invertibility of `schurComp M G B` from invertibility of `M_{G∪B}` and `M_{GG}`. -/
theorem isUnit_det_schurComp (M : Matrix ι ι R) {G B : Finset ι} (hdisj : Disjoint G B)
    (hM : IsUnit (M.submatrix (Subtype.val : (G ∪ B : Finset ι) → ι) Subtype.val).det)
    (hG : IsUnit (M.submatrix (Subtype.val : G → ι) Subtype.val).det) :
    IsUnit (schurComp M G B).det := by
  rw [det_submatrix_union_eq_mul_det_schurComp M hdisj hG] at hM; exact (IsUnit.mul_iff.1 hM).2

/-- Full 4-block inverse formula for `(M_{G∪B})⁻¹` in terms of `M_{GG}⁻¹` and
`(schurComp M G B)⁻¹`. -/
theorem inv_eq_schurComp_blocks (M : Matrix ι ι R) {G B : Finset ι} (hdisj : Disjoint G B)
    (hM : IsUnit (M.submatrix (Subtype.val : (G ∪ B : Finset ι) → ι) Subtype.val).det)
    (hG : IsUnit (M.submatrix (Subtype.val : G → ι) Subtype.val).det) :
    let M_GG := M.submatrix (Subtype.val : G → ι) (Subtype.val : G → ι)
    let M_GB := M.submatrix (Subtype.val : G → ι) (Subtype.val : B → ι)
    let M_BG := M.submatrix (Subtype.val : B → ι) (Subtype.val : G → ι)
    let S := schurComp M G B
    ((M.submatrix (Subtype.val : (G ∪ B : Finset ι) → ι) Subtype.val)⁻¹).submatrix
        (sumEquivUnion G B hdisj) (sumEquivUnion G B hdisj) =
      Matrix.fromBlocks (M_GG⁻¹ + M_GG⁻¹ * M_GB * S⁻¹ * M_BG * M_GG⁻¹)
        (-(M_GG⁻¹ * M_GB * S⁻¹)) (-(S⁻¹ * M_BG * M_GG⁻¹)) S⁻¹ := by
  intro M_GG M_GB M_BG S
  let M_U : Matrix (G ∪ B : Finset ι) (G ∪ B : Finset ι) R :=
    M.submatrix Subtype.val Subtype.val
  let M_BB : Matrix B B R := M.submatrix Subtype.val Subtype.val
  let e := sumEquivUnion G B hdisj
  cases ((Matrix.isUnit_iff_isUnit_det M_GG).2 hG).nonempty_invertible
  cases ((Matrix.isUnit_iff_isUnit_det S).2
    (isUnit_det_schurComp M hdisj hM hG)).nonempty_invertible
  cases ((Matrix.isUnit_iff_isUnit_det M_U).2 hM).nonempty_invertible
  have hS_eq : M_BB - M_BG * ⅟M_GG * M_GB = S := by
    rw [Matrix.invOf_eq_nonsing_inv, ← schurComp_def]
  let : Invertible (M_BB - M_BG * ⅟M_GG * M_GB) := hS_eq ▸ ‹Invertible S›
  let : Invertible (Matrix.fromBlocks M_GG M_GB M_BG M_BB) :=
    Matrix.fromBlocks₁₁Invertible M_GG M_GB M_BG M_BB
  rw [show (M_U⁻¹).submatrix e e = (Matrix.fromBlocks M_GG M_GB M_BG M_BB)⁻¹ by
    rw [← submatrix_union_sumEquivUnion M G B hdisj, Matrix.inv_submatrix_equiv],
    ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
  simp only [Matrix.invOf_eq_nonsing_inv, show M_BB - M_BG * M_GG⁻¹ * M_GB = S from rfl]

/-- Entrywise identification `(schurComp M G B)⁻¹ a b = (M_{G∪B})⁻¹ a b` for `a, b ∈ B`. -/
theorem schurComp_inv_eq_submatrix_inv (M : Matrix ι ι R) {G B : Finset ι}
    (hdisj : Disjoint G B)
    (hM : IsUnit (M.submatrix (Subtype.val : (G ∪ B : Finset ι) → ι) Subtype.val).det)
    (hG : IsUnit (M.submatrix (Subtype.val : G → ι) Subtype.val).det) (a b : B) :
    (schurComp M G B)⁻¹ a b =
      (M.submatrix (Subtype.val : (G ∪ B : Finset ι) → ι) Subtype.val)⁻¹
        ⟨a.1, Finset.mem_union_right G a.2⟩ ⟨b.1, Finset.mem_union_right G b.2⟩ := by
  simpa using (congrArg (fun X ↦ X (.inr a) (.inr b))
    (inv_eq_schurComp_blocks M hdisj hM hG)).symm

end BlockSchur

private lemma factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left n.le_succ n))

/-- Determinant bound `‖M.det‖ ≤ ((card ι) * K) ^ (card ι)` for `‖M i j‖ ≤ K`. -/
theorem norm_det_le_of_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {K : ℝ} (hK : 0 ≤ K) (hM : ∀ i j, ‖M i j‖ ≤ K) :
    ‖M.det‖ ≤ ((Fintype.card ι : ℝ) * K) ^ Fintype.card ι := by
  rw [Matrix.det_apply']; refine (norm_sum_le _ _).trans ?_
  have hterm (σ : Equiv.Perm ι) :
      ‖(Equiv.Perm.sign σ : ℂ) * ∏ i, M (σ i) i‖ ≤ K ^ Fintype.card ι := by
    rw [norm_mul, norm_prod, show ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hM (σ i) i).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ])
  have hfac : ((Fintype.card ι).factorial : ℝ) ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by
    exact_mod_cast factorial_le_pow (Fintype.card ι)
  exact ((Finset.sum_le_sum fun σ _ ↦ hterm σ).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul])).trans
    ((mul_le_mul_of_nonneg_right hfac (pow_nonneg hK _)).trans_eq (mul_pow _ _ _).symm)

/-- Cramer inverse-entry bound
`‖M⁻¹ i j‖ ≤ ((card ι) * K) ^ (card ι - 1) / ‖M.det‖`. -/
theorem norm_inv_entry_le_of_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hdet : M.det ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ i j, ‖M i j‖ ≤ K) (i j : ι) :
    ‖M⁻¹ i j‖ ≤ ((Fintype.card ι : ℝ) * K) ^ (Fintype.card ι - 1) / ‖M.det‖ := by
  classical
  rw [Matrix.inv_def, Ring.inverse_eq_inv M.det, Matrix.smul_apply, smul_eq_mul, norm_mul,
    norm_inv, mul_comm, ← div_eq_mul_inv, div_le_div_iff_of_pos_right (norm_pos_iff.2 hdet),
    Matrix.adjugate_apply, Matrix.det_apply']
  let P_ij := (Finset.univ : Finset (Equiv.Perm ι)).filter fun σ ↦ σ i = j
  rw [show (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ∏ k, (M.updateRow j (Pi.single i 1)) (σ k) k) = ∑ σ ∈ P_ij,
      (Equiv.Perm.sign σ : ℂ) * ∏ k, (M.updateRow j (Pi.single i 1)) (σ k) k by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hσ ↦ ?_
    have hne : σ i ≠ j := fun h ↦ hσ (Finset.mem_filter.2 ⟨Finset.mem_univ σ, h⟩)
    have hz : ∏ k, (M.updateRow j (Pi.single i 1)) (σ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ j)) (by
        rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j, Matrix.updateRow_self]
        exact Pi.single_eq_of_ne (M := fun _ ↦ ℂ)
          (fun (h : σ⁻¹ j = i) ↦ hne (h ▸ σ.apply_symm_apply j)) (1 : ℂ))
    rw [hz, mul_zero]]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ ∈ P_ij,
      ‖(Equiv.Perm.sign σ : ℂ) * ∏ k, (M.updateRow j (Pi.single i 1)) (σ k) k‖ ≤
        K ^ (Fintype.card ι - 1) := fun σ hσ ↦ by
    have hσi : σ i = j := (Finset.mem_filter.1 hσ).2
    rw [norm_mul, show ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      hσi, Matrix.updateRow_self, Pi.single_eq_same, one_mul, norm_prod]
    have hle : ∀ k ∈ Finset.univ.erase i,
        ‖M.updateRow j (Pi.single i 1) (σ k) k‖ ≤ K := fun k hk ↦ by
      rw [Matrix.updateRow_ne fun h ↦ (Finset.mem_erase.1 hk).1 (σ.injective (h.trans hσi.symm))]
      exact hM (σ k) k
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hle).trans_eq
      (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ])
  let P_i := (Finset.univ : Finset (Equiv.Perm ι)).filter fun σ ↦ σ i = i
  have hP_card : P_ij.card = (Fintype.card ι - 1).factorial := by
    have hbij : P_ij.card = P_i.card := Finset.card_bij (fun σ _ ↦ Equiv.swap i j * σ)
      (fun σ hσ ↦ by simp only [P_i, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.mul_apply, (Finset.mem_filter.1 hσ).2, Equiv.swap_apply_right])
      (fun _ _ _ _ h ↦ mul_left_cancel h) (fun τ hτ ↦ ⟨Equiv.swap i j * τ,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.1 hτ).2]⟩, by simp⟩)
    let toSub (s : {σ : Equiv.Perm ι // σ ∈ P_i}) : Equiv.Perm {k : ι // k ≠ i} :=
      { toFun := fun ⟨k, hk⟩ ↦
          ⟨s.1 k, fun h ↦ hk (s.1.injective (h.trans (Finset.mem_filter.1 s.2).2.symm))⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨s.1⁻¹ k, fun h ↦ hk (by
          simpa [(Finset.mem_filter.1 s.2).2] using congrArg s.1 h)⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (s.1.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (s.1.apply_symm_apply _) }
    have hbij2 : P_i.card = Fintype.card (Equiv.Perm {k : ι // k ≠ i}) := by
      rw [← Fintype.card_coe P_i]; exact Fintype.card_congr
        { toFun := toSub
          invFun := fun τ ↦ ⟨Equiv.Perm.ofSubtype τ, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp)⟩⟩
          left_inv := fun s ↦ Subtype.ext (Equiv.ext fun k ↦ by
            by_cases hk : k = i
            · subst hk; exact (Equiv.Perm.ofSubtype_apply_of_not_mem (toSub s)
                (by simp)).trans (Finset.mem_filter.1 s.2).2.symm
            · exact Equiv.Perm.ofSubtype_apply_of_mem (toSub s) hk)
          right_inv := fun τ ↦ Equiv.ext fun ⟨k, hk⟩ ↦
            Subtype.ext (Equiv.Perm.ofSubtype_apply_of_mem τ hk) }
    rw [hbij, hbij2, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hfac_le : ((Fintype.card ι - 1).factorial : ℝ) ≤
      (Fintype.card ι : ℝ) ^ (Fintype.card ι - 1) := by
    exact_mod_cast (factorial_le_pow (Fintype.card ι - 1)).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ 1) _)
  exact ((Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_const, hP_card, nsmul_eq_mul])).trans ((mul_le_mul_of_nonneg_right hfac_le
      (pow_nonneg hK _)).trans_eq (by rw [← mul_pow]))

/-- Lower bound on `‖M.det‖` from an entrywise bound on `M⁻¹`:
`((card ι) * K_inv) ^ (-(card ι : ℤ)) ≤ ‖M.det‖`. -/
theorem norm_det_ge_of_inv_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hdet : M.det ≠ 0) (hcard : 1 ≤ Fintype.card ι)
    {K_inv : ℝ} (hK_inv : 0 < K_inv) (hMinv : ∀ i j, ‖M⁻¹ i j‖ ≤ K_inv) :
    ((Fintype.card ι : ℝ) * K_inv) ^ (-(Fintype.card ι : ℤ)) ≤ ‖M.det‖ := by
  have h1 := norm_det_le_of_entry_le M⁻¹ hK_inv.le hMinv
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv M.det, norm_inv, zpow_neg, zpow_natCast] at *
  exact (inv_le_comm₀ (norm_pos_iff.2 hdet)
    (pow_pos (mul_pos (Nat.cast_pos.2 hcard) hK_inv) (Fintype.card ι))).1 h1

/-- **Conjugated Cramer off-diagonal decay**: if `S : Matrix B B ℂ` has `S.det ≠ 0` and obeys
`‖S x y‖ ≤ K_S exp(-θ goodSiteDist G x.1 y.1)`, then
`‖S⁻¹ a b‖ ≤ ((B.card * K_S) ^ (B.card - 1) / ‖S.det‖) * exp(-θ goodSiteDist G a.1 b.1)`. -/
theorem norm_schurComp_inv_entry_le_of_exp_decay {G B : Finset (Fin 1 → ℤ)}
    (S : Matrix B B ℂ) (hdet : S.det ≠ 0) {θ K_S : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K_S)
    (hdec : ∀ x y : B, ‖S x y‖ ≤ K_S * Real.exp (-θ * (goodSiteDist G x.1 y.1 : ℝ))) :
    ∀ a b : B, ‖S⁻¹ a b‖ ≤ ((B.card : ℝ) * K_S) ^ (B.card - 1) / ‖S.det‖ *
      Real.exp (-θ * (goodSiteDist G a.1 b.1 : ℝ)) := by
  classical
  intro a b
  let dPos : B → ℂ := fun x ↦ Complex.exp ((θ * (goodSiteDist G x.1 b.1 : ℝ) : ℝ) : ℂ)
  let dNeg : B → ℂ := fun x ↦ Complex.exp ((-θ * (goodSiteDist G x.1 b.1 : ℝ) : ℝ) : ℂ)
  let D_θ := Matrix.diagonal dPos; let D_θ_inv := Matrix.diagonal dNeg
  have hd_prod (x : B) : dPos x * dNeg x = 1 := by
    dsimp only [dPos, dNeg]; rw [← Complex.exp_add]; simp
  have hD1 : D_θ * D_θ_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext x y
    by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply, hd_prod]
  have hD2 : D_θ_inv * D_θ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext x y
    by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply, mul_comm (dNeg _), hd_prod]
  let S_tilde : Matrix B B ℂ := D_θ * S * D_θ_inv
  have hS_tilde_det : S_tilde.det = S.det := by
    have hDdet : D_θ.det * D_θ_inv.det = 1 := by rw [← Matrix.det_mul, hD1, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm S.det, ← mul_assoc, hDdet, one_mul]
  have hS_tilde_inv : S_tilde⁻¹ = D_θ * S⁻¹ * D_θ_inv := Matrix.inv_eq_right_inv (by
    rw [show S_tilde * (D_θ * S⁻¹ * D_θ_inv) =
        D_θ * (S * ((D_θ_inv * D_θ) * S⁻¹)) * D_θ_inv by
        dsimp only [S_tilde]; simp only [Matrix.mul_assoc],
      hD2, Matrix.one_mul, Matrix.mul_nonsing_inv S (Ne.isUnit hdet), Matrix.mul_one, hD1])
  have hS_tilde_entry (x y : B) : ‖S_tilde x y‖ ≤ K_S := by
    dsimp only [S_tilde]; rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, norm_mul,
      norm_mul, ← mul_assoc, mul_right_comm ‖dPos x‖]
    have hd_tri : (goodSiteDist G x.1 b.1 : ℝ) - (goodSiteDist G y.1 b.1 : ℝ) ≤
        (goodSiteDist G x.1 y.1 : ℝ) := by
      rw [sub_le_iff_le_add]; exact_mod_cast goodSiteDist_triangle G x.1 y.1 b.1
    rw [show ‖dPos x‖ * ‖dNeg y‖ =
        Real.exp (θ * ((goodSiteDist G x.1 b.1 : ℝ) - (goodSiteDist G y.1 b.1 : ℝ))) by
      dsimp only [dPos, dNeg]; rw [Complex.norm_exp_ofReal, Complex.norm_exp_ofReal,
        ← Real.exp_add]; congr 1; ring]
    exact (mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd_tri hθ))
      (hdec x y) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by
      rw [mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one])
  have hinv_le :=
    norm_inv_entry_le_of_entry_le S_tilde (hS_tilde_det ▸ hdet) hK hS_tilde_entry a b
  rw [Fintype.card_coe, hS_tilde_det, hS_tilde_inv, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_diagonal, show dNeg b = 1 by simp [dNeg], mul_one, norm_mul,
    Complex.norm_exp_ofReal] at hinv_le
  exact ((le_inv_mul_iff₀ (Real.exp_pos _)).2 hinv_le).trans_eq
    (by rw [← Real.exp_neg, mul_comm (Real.exp _), neg_mul])

/-! ### 5. Perturbative Invertibility and Polydisc Holomorphy -/

/-- Row-sum Neumann perturbation criterion for `Matrix ι ι ℂ`: if `A₀.det ≠ 0`,
`∀ i j, ‖A₀⁻¹ i j‖ ≤ K_G`, and `∀ i, ∑ j, ‖(A₀⁻¹ * (A - A₀)) i j‖ ≤ 1 / 2`, then
`A.det ≠ 0` and `∀ i j, ‖A⁻¹ i j‖ ≤ 2 * K_G`. -/
theorem det_ne_zero_of_rowSum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ A : Matrix ι ι ℂ) (hA₀ : A₀.det ≠ 0) {K_G : ℝ} (hK : 0 ≤ K_G)
    (hA₀inv : ∀ i j, ‖A₀⁻¹ i j‖ ≤ K_G)
    (hrow : ∀ i, ∑ j : ι, ‖(A₀⁻¹ * (A - A₀)) i j‖ ≤ 1 / 2) :
    A.det ≠ 0 ∧ ∀ i j, ‖A⁻¹ i j‖ ≤ 2 * K_G := by
  let Δ : Matrix ι ι ℂ := A₀⁻¹ * (A - A₀)
  let T : (ι → ℂ) →L[ℂ] (ι → ℂ) := (Matrix.mulVecLin Δ).toContinuousLinearMap
  have hT_norm : ‖-T‖ ≤ 1 / 2 := by
    rw [norm_neg]; refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg v))).2 fun i ↦ ?_
    change ‖Matrix.mulVec Δ v i‖ ≤ (1 / 2) * ‖v‖; rw [Matrix.mulVec, dotProduct]
    refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _))).trans_eq
        (Finset.sum_mul _ _ _).symm)).trans (mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg v))
  obtain ⟨S, h1T_S, hS_norm⟩ := one_add_inv_of_norm_le T (by norm_num) (by norm_num) hT_norm
  let S_mat : Matrix ι ι ℂ := LinearMap.toMatrix' S.toLinearMap
  have hS_vec (v : ι → ℂ) : Matrix.mulVec S_mat v = S v := by
    change (LinearMap.toMatrix'.symm (LinearMap.toMatrix' S.toLinearMap)) v = _
    rw [LinearMap.toMatrix'.symm_apply_apply]; rfl
  have h1Δ_S : (1 + Δ) * S_mat = 1 := by
    ext i j; let e_j : ι → ℂ := Pi.single j 1
    rw [show ((1 + Δ) * S_mat) i j = Matrix.mulVec ((1 + Δ) * S_mat) e_j i by
        rw [Matrix.mulVec_single, op_smul_eq_smul, one_smul]; rfl,
      ← Matrix.mulVec_mulVec, hS_vec, Matrix.add_mulVec, Matrix.one_mulVec,
      show (1 : Matrix ι ι ℂ) i j = e_j i by by_cases hij : i = j <;>
        simp [hij, e_j, Matrix.one_apply]]
    exact congrFun (ContinuousLinearMap.ext_iff.1 h1T_S e_j) i
  have hA_fac : A = A₀ * (1 + Δ) := by
    dsimp only [Δ]; rw [mul_add, mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A₀ (Ne.isUnit hA₀), Matrix.one_mul, add_sub_cancel]
  have h1Δ_det : (1 + Δ).det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det h1Δ_S
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
  refine ⟨by rw [hA_fac, Matrix.det_mul]; exact mul_ne_zero hA₀ h1Δ_det, fun i j ↦ ?_⟩
  have hA_inv : A⁻¹ = S_mat * A₀⁻¹ := Matrix.inv_eq_left_inv (by
    rw [hA_fac, ← Matrix.mul_assoc, Matrix.mul_assoc S_mat, Matrix.nonsing_inv_mul A₀
      (Ne.isUnit hA₀), Matrix.mul_one, ← Matrix.inv_eq_right_inv h1Δ_S,
      Matrix.nonsing_inv_mul (1 + Δ) (Ne.isUnit h1Δ_det)])
  rw [hA_inv]; let col_j : ι → ℂ := fun k ↦ A₀⁻¹ k j
  have hcol_norm : ‖col_j‖ ≤ K_G := (pi_norm_le_iff_of_nonneg hK).2 fun k ↦ hA₀inv k j
  rw [show (S_mat * A₀⁻¹) i j = (S col_j) i by
    change Matrix.mulVec S_mat col_j i = _; rw [hS_vec]]
  exact (norm_le_pi_norm (S col_j) i).trans
    ((S.le_opNorm col_j).trans (mul_le_mul (hS_norm.trans (by norm_num)) hcol_norm
      (norm_nonneg _) (by norm_num)))

/-- Diagonal Neumann perturbation bound: if `A - A₀` is diagonal with entries `≤ δ` and
`(card ι) * K_G * δ ≤ 1 / 2`, then `A.det ≠ 0` and `‖A⁻¹ i j‖ ≤ 2 * K_G`. -/
theorem det_ne_zero_of_diag_perturb_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ A : Matrix ι ι ℂ) (hA₀ : A₀.det ≠ 0) {K_G δ : ℝ} (hK : 0 ≤ K_G)
    (hA₀inv : ∀ i j, ‖A₀⁻¹ i j‖ ≤ K_G)
    (hdiag : ∀ i j, i ≠ j → A i j = A₀ i j) (hpert : ∀ i, ‖A i i - A₀ i i‖ ≤ δ)
    (hsmall : (Fintype.card ι : ℝ) * K_G * δ ≤ 1 / 2) :
    A.det ≠ 0 ∧ ∀ i j, ‖A⁻¹ i j‖ ≤ 2 * K_G := by
  refine det_ne_zero_of_rowSum_le A₀ A hA₀ hK hA₀inv fun i ↦ ?_
  have hentry (j : ι) : ‖(A₀⁻¹ * (A - A₀)) i j‖ ≤ K_G * δ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hkj ↦ by
        simp [Matrix.sub_apply, hdiag k j hkj]) (fun h ↦ absurd (Finset.mem_univ j) h),
      Matrix.sub_apply, norm_mul]
    exact mul_le_mul (hA₀inv i j) (hpert j) (norm_nonneg _) hK
  exact (Finset.sum_le_sum fun j _ ↦ hentry j).trans (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith)

/-- General entrywise Neumann perturbation bound: if `‖A i j - A₀ i j‖ ≤ δ` for all
`i, j` and `(card ι)^2 * K_G * δ ≤ 1 / 2`, then `A.det ≠ 0` and `‖A⁻¹ i j‖ ≤ 2 * K_G`. -/
theorem det_ne_zero_of_perturb_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ A : Matrix ι ι ℂ) (hA₀ : A₀.det ≠ 0) {K_G δ : ℝ} (hK : 0 ≤ K_G)
    (hA₀inv : ∀ i j, ‖A₀⁻¹ i j‖ ≤ K_G)
    (hpert : ∀ i j, ‖A i j - A₀ i j‖ ≤ δ)
    (hsmall : (Fintype.card ι : ℝ) ^ 2 * K_G * δ ≤ 1 / 2) :
    A.det ≠ 0 ∧ ∀ i j, ‖A⁻¹ i j‖ ≤ 2 * K_G := by
  refine det_ne_zero_of_rowSum_le A₀ A hA₀ hK hA₀inv fun i ↦ ?_
  have hle (j k : ι) : ‖A₀⁻¹ i k * (A - A₀) k j‖ ≤ K_G * δ := by
    rw [norm_mul, Matrix.sub_apply]; exact mul_le_mul (hA₀inv i k) (hpert k j) (norm_nonneg _) hK
  have hentry (j : ι) : ‖(A₀⁻¹ * (A - A₀)) i j‖ ≤ (Fintype.card ι : ℝ) * K_G * δ := by
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hle j k).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring))
  exact (Finset.sum_le_sum fun j _ ↦ hentry j).trans (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith)

private lemma continuousOn_det_of_entries {α ι : Type*} [TopologicalSpace α]
    [Fintype ι] [DecidableEq ι] {A : α → Matrix ι ι ℂ} {s : Set α}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) s) :
    ContinuousOn (fun x ↦ (A x).det) s := by
  simp_rw [Matrix.det_apply']; exact continuousOn_finsetSum Finset.univ fun σ _ ↦
    continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun i _ ↦ hA (σ i) i)

private lemma differentiableOn_det_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} {s : Set ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) s) :
    DifferentiableOn ℂ (fun z ↦ (A z).det) s := by
  simp_rw [Matrix.det_apply']; exact DifferentiableOn.fun_sum fun σ _ ↦
    (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ ↦ hA (σ i) i)

private lemma continuousOn_inv_of_entries {α ι : Type*} [TopologicalSpace α]
    [Fintype ι] [DecidableEq ι] {A : α → Matrix ι ι ℂ} {s : Set α}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) s) (hdet : ∀ x ∈ s, (A x).det ≠ 0) :
    ∀ i j, ContinuousOn (fun x ↦ (A x)⁻¹ i j) s := fun i j ↦ by
  refine ContinuousOn.congr ((continuousOn_det_of_entries hA).inv₀ hdet |>.mul
    (continuousOn_det_of_entries (A := fun x ↦ (A x).updateRow j (Pi.single i 1))
      fun r c ↦ ?_)) fun x _ ↦ by
    simp only [Pi.mul_apply, Pi.inv_apply, Matrix.inv_def, Ring.inverse_eq_inv,
      Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact continuousOn_const
  · simp only [Matrix.updateRow_ne hr]; exact hA r c

private lemma differentiableOn_inv_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} {s : Set ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) s)
    (hdet : ∀ z ∈ s, (A z).det ≠ 0) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ (A z)⁻¹ i j) s := fun i j ↦ by
  refine DifferentiableOn.congr ((differentiableOn_det_of_entries hA).inv hdet |>.mul
    (differentiableOn_det_of_entries (A := fun z ↦ (A z).updateRow j (Pi.single i 1))
      fun r c ↦ ?_)) fun z _ ↦ by
    simp only [Pi.mul_apply, Pi.inv_apply, Matrix.inv_def, Ring.inverse_eq_inv,
      Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact differentiableOn_const _
  · simp only [Matrix.updateRow_ne hr]; exact hA r c

/-- **Perturbative holomorphy of Schur-complement determinants on a polydisc**: for any center
`x_c : Fin b → ℂ` and radii `r₁ < r₂` (in particular `0 < r₁ < r₂`), if the entries of
`M : (Fin b → ℂ) → Matrix Λ Λ ℂ` are continuous on the closed polydisc of radius `r₁` around
`x_c` and separately holomorphic on each open disc of radius `r₂` when the remaining coordinates
lie in the closed polydisc, and `(M_{GG} w).det ≠ 0` on the open polydisc of radius `r₂`, then
`w ↦ (schurComp (M w) G B).det` enjoys the same continuity and separate holomorphy. -/
theorem schurComp_det_holomorphic_on_polydisc {b : ℕ} {Λ : Type*} [DecidableEq Λ]
    (x_c : Fin b → ℂ) {r₁ r₂ : ℝ} (hr : r₁ < r₂) (G B : Finset Λ)
    (M : (Fin b → ℂ) → Matrix Λ Λ ℂ)
    (hM_cont : ∀ u v : Λ, ContinuousOn (fun w ↦ M w u v)
      {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (x_c i) r₁})
    (hM_diff : ∀ (u v : Λ) (w : Fin b → ℂ),
      (∀ i, w i ∈ Metric.closedBall (x_c i) r₁) →
      ∀ i : Fin b, DifferentiableOn ℂ (fun z ↦ M (Function.update w i z) u v)
        (Metric.ball (x_c i) r₂))
    (hG_det : ∀ w : Fin b → ℂ, (∀ i, w i ∈ Metric.ball (x_c i) r₂) →
      ((M w).submatrix (Subtype.val : G → Λ) Subtype.val).det ≠ 0) :
    let f : (Fin b → ℂ) → ℂ := fun w ↦ (schurComp (M w) G B).det
    ContinuousOn f {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (x_c i) r₁} ∧
      ∀ w : Fin b → ℂ, (∀ i, w i ∈ Metric.closedBall (x_c i) r₁) →
        ∀ i : Fin b, DifferentiableOn ℂ (fun z ↦ f (Function.update w i z))
          (Metric.ball (x_c i) r₂) := by
  intro f
  let P_cl : Set (Fin b → ℂ) :=
    {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (x_c i) r₁}
  have hcl_sub_op : ∀ {w : Fin b → ℂ},
      w ∈ P_cl → ∀ i, w i ∈ Metric.ball (x_c i) r₂ :=
    fun hw i ↦ Metric.closedBall_subset_ball hr (hw i)
  have hschur_apply (w : Fin b → ℂ) (x y : B) :
      schurComp (M w) G B x y = M w x.1 y.1 - ∑ g₁ : G, ∑ g₂ : G, M w x.1 g₁.1 *
        (((M w).submatrix (Subtype.val : G → Λ) Subtype.val)⁻¹ g₁ g₂ * M w g₂.1 y.1) := by
    rw [schurComp_def, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply]; congr 1
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.submatrix_apply, mul_assoc]
    rw [Finset.sum_comm]
  refine ⟨?_, fun w hw i ↦ ?_⟩
  · refine continuousOn_det_of_entries fun x y ↦ ?_
    have hinv_cont := continuousOn_inv_of_entries (s := P_cl)
      (A := fun w ↦ (M w).submatrix (Subtype.val : G → Λ) Subtype.val)
      (fun g₁ g₂ ↦ hM_cont g₁.1 g₂.1) fun w hw ↦ hG_det w (hcl_sub_op hw)
    simp_rw [hschur_apply]
    exact (hM_cont x.1 y.1).sub (continuousOn_finsetSum Finset.univ fun g₁ _ ↦
      continuousOn_finsetSum Finset.univ fun g₂ _ ↦
        (hM_cont x.1 g₁.1).mul ((hinv_cont g₁ g₂).mul (hM_cont g₂.1 y.1)))
  · refine differentiableOn_det_of_entries fun x y ↦ ?_
    have hdet_line : ∀ z ∈ Metric.ball (x_c i) r₂,
        ((M (Function.update w i z)).submatrix (Subtype.val : G → Λ) Subtype.val).det ≠ 0 := by
      intro z hz; refine hG_det (Function.update w i z) fun j ↦ ?_
      by_cases hj : j = i
      · subst hj; simpa [Function.update_self] using hz
      · rw [Function.update_of_ne hj]; exact hcl_sub_op hw j
    have hinv_diff := differentiableOn_inv_of_entries (s := Metric.ball (x_c i) r₂)
      (A := fun z ↦ (M (Function.update w i z)).submatrix (Subtype.val : G → Λ) Subtype.val)
      (fun g₁ g₂ ↦ hM_diff g₁.1 g₂.1 w hw i) hdet_line
    simp_rw [hschur_apply]
    exact (hM_diff x.1 y.1 w hw i).sub (DifferentiableOn.fun_sum fun g₁ _ ↦
      DifferentiableOn.fun_sum fun g₂ _ ↦
        (hM_diff x.1 g₁.1 w hw i).mul ((hinv_diff g₁ g₂).mul (hM_diff g₂.1 y.1 w hw i)))

/-! ### 6. Non-Vacuity Examples -/

example :
    ∃ G B : Finset (Fin 1 → ℤ), G = latticeBox 1 2 ∧ B = ∅ ∧ ∃ c ∈ latticeBox 1 2,
      let Q_c := (latticeBox 1 1).image (fun q ↦ c + q)
      Q_c ⊆ G ∧ (0 : Fin 1 → ℤ) ∈ Q_c := by
  obtain ⟨G, B, -, -, -, hEmpty, hcov⟩ :=
    exists_goodUnion_decomp (N := 2) (N₁ := 1) le_rfl (by norm_num) ∅
  obtain ⟨hB, hG⟩ := hEmpty rfl
  obtain ⟨c, hc, -, hQsub, h0Q, -⟩ := hcov 0 (by rw [hG]; simp)
  exact ⟨G, B, hG, hB, c, hc, hQsub, h0Q⟩

example :
    let A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ := fun m n ↦ if ‖m - n‖ = 1 then 1 else 0
    let H := longRangeOp A (fun _ ↦ (100 : ℝ)); let z : ℂ := Complex.I
    ‖greenOp H (latticeBox 1 1 : Set (Fin 1 → ℤ)) z‖ ≤ 2 / 100 ∧
      ‖greenEntry H (latticeBox 1 1 : Set (Fin 1 → ℤ)) z 0 0‖ ≤ 2 / 100 := by
  intro A H z; have hA := (isLongRangeKernel_nearestNeighbor 1).1
  have hS_le : ∑' k : Fin 1 → ℤ, Real.exp (-(1 / 2 : ℝ) * ‖k‖) ≤ 5 := by
    let e : ℤ ≃ (Fin 1 → ℤ) := ⟨fun k _ ↦ k, fun v ↦ v 0, fun _ ↦ rfl, fun v ↦ fin1_eq v⟩
    rw [← e.tsum_eq]; simp_rw [show ∀ k : ℤ, Real.exp (-(1 / 2 : ℝ) * ‖e k‖) =
      Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) from fun k ↦ by rw [norm_fin_one_eq_abs]; rfl]
    have hq_le : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2 (by linarith)
    have hgeo : Summable fun n : ℕ ↦ (Real.exp (-(1 / 2 : ℝ))) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (hq_le.trans_lt (by norm_num))
    have hsum_int : Summable fun k : ℤ ↦ Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hgeo.congr fun n ↦ by simp [← Real.exp_nat_mul, mul_comm],
        hgeo.congr fun n ↦ by simp [← Real.exp_nat_mul, mul_comm]⟩
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k ↦ by simp [abs_neg]) hsum_int,
      nsmul_eq_mul, Nat.cast_ofNat,
      show (∑' n : ℕ+, Real.exp (-(1 / 2 : ℝ) * |((n : ℤ) : ℝ)|)) = ∑' n : ℕ+,
        Real.exp (-(1 / 2 : ℝ) * ((n : ℕ) : ℝ)) from tsum_congr fun n ↦ by simp,
      tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ Real.exp (-(1 / 2 : ℝ) * (n : ℝ)))]
    have h0 : Real.exp (-(1 / 2 : ℝ) * |((0 : ℤ) : ℝ)|) = 1 := by simp
    have hp : (∑' n : ℕ, Real.exp (-(1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ))) ≤ 2 := by
      rw [show (fun n : ℕ ↦ Real.exp (-(1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ))) =
          fun n : ℕ ↦ Real.exp (-(1 / 2 : ℝ)) * (Real.exp (-(1 / 2 : ℝ))) ^ n by
        ext n; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring, tsum_mul_left,
        tsum_geometric_of_lt_one (Real.exp_pos _).le (hq_le.trans_lt (by norm_num))]
      have hinv : (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ ≤ 3 :=
        (inv_le_comm₀ (by linarith) (by norm_num)).2 (by linarith)
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
    linarith
  have hsmall : Real.exp 1 * ∑' k : Fin 1 → ℤ, Real.exp (-(1 / 2 : ℝ) * ‖k‖) ≤
      (1 / 4 : ℝ) * 100 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos 1]
  have hres := norm_greenOp_and_entry_le_of_diag_lower_bound hA
    (V := fun _ ↦ (100 : ℝ)) ⟨100, by rintro _ ⟨n, rfl⟩; norm_num⟩ (E := 0) (ε := 1)
    (η := 100) one_ne_zero (by norm_num) 1 (fun _ _ ↦ by norm_num) hsmall
  dsimp only at hres
  rw [show ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I = Complex.I by simp] at hres
  have h0 : (0 : Fin 1 → ℤ) ∈ latticeBox 1 1 := by simp
  exact ⟨by simpa [A, H, z] using hres.1, by simpa [A, H, z] using hres.2 0 h0 0 h0⟩

example :
    let G : Finset (Fin 1 → ℤ) := {0}
    let B : Finset (Fin 1 → ℤ) := {fun _ ↦ 1}
    let M : Matrix (Fin 1 → ℤ) (Fin 1 → ℤ) ℂ := Matrix.of fun i j ↦ if i = j then 2 else 1
    (schurComp M G B).det ≠ 0 ∧ ∀ a b : B, ‖(schurComp M G B)⁻¹ a b‖ ≤
      ((B.card : ℝ) * 2) ^ (B.card - 1) / ‖(schurComp M G B).det‖ *
        Real.exp (-1 * (goodSiteDist G a.1 b.1 : ℝ)) := by
  intro G B M
  let g0 : G := ⟨0, Finset.mem_singleton.2 rfl⟩
  let b1 : B := ⟨fun _ ↦ 1, Finset.mem_singleton.2 rfl⟩
  have hg_uniq (x : G) : x = g0 := Subtype.ext (Finset.mem_singleton.1 x.2)
  have hb_uniq (x : B) : x = b1 := Subtype.ext (Finset.mem_singleton.1 x.2)
  have hS_eq : schurComp M G B = Matrix.of fun (_ _ : B) ↦ (3 / 2 : ℂ) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩; simp only [B, Finset.mem_singleton] at hi hj; subst hi hj
    rw [schurComp_def, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    let eG : Unit ≃ G := ⟨fun _ ↦ g0, fun _ ↦ (), fun _ ↦ rfl, fun x ↦ (hg_uniq x).symm⟩
    have hG_inv : ((M.submatrix (Subtype.val : G → Fin 1 → ℤ)
        (Subtype.val : G → Fin 1 → ℤ))⁻¹) g0 g0 = (2 : ℂ)⁻¹ := by
      have hsub : ((M.submatrix (Subtype.val : G → Fin 1 → ℤ)
          (Subtype.val : G → Fin 1 → ℤ)).submatrix eG eG) =
          Matrix.of fun (_ _ : Unit) ↦ (2 : ℂ) := by ext _ _; simp [M]
      have hinv := congrArg (fun X ↦ X () ()) (Matrix.inv_submatrix_equiv
        (M.submatrix (Subtype.val : G → Fin 1 → ℤ) (Subtype.val : G → Fin 1 → ℤ)) eG eG)
      rw [Matrix.submatrix_apply, hsub, Matrix.inv_def, Matrix.det_unique,
        Matrix.adjugate_subsingleton] at hinv
      simpa [eG, Ring.inverse_eq_inv] using hinv.symm
    rw [Fintype.sum_eq_single g0 (fun x hx ↦ absurd (hg_uniq x) hx)]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_eq_single g0 (fun x hx ↦ absurd (hg_uniq x) hx), hG_inv]
    have h01 : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ (0 : Fin 1 → ℤ) :=
      fun h ↦ by simpa using congrFun h 0
    have hM01 : M 0 (fun _ ↦ 1) = 1 := by simp [M, h01.symm]
    have hM10 : M (fun _ ↦ 1) 0 = 1 := by simp [M, h01]
    have hM11 : M (fun _ ↦ 1) (fun _ ↦ 1) = 2 := by simp [M]
    simp only [g0, hM01, hM10, hM11]; norm_num
  have hS_det : (schurComp M G B).det ≠ 0 := by
    let eB : Unit ≃ B := ⟨fun _ ↦ b1, fun _ ↦ (), fun _ ↦ rfl, fun x ↦ (hb_uniq x).symm⟩
    rw [← Matrix.det_submatrix_equiv_self eB, show (schurComp M G B).submatrix eB eB =
      Matrix.of fun (_ _ : Unit) ↦ (3 / 2 : ℂ) by ext _ _; simp [hS_eq], Matrix.det_unique]
    norm_num
  refine ⟨hS_det, norm_schurComp_inv_entry_le_of_exp_decay (schurComp M G B) hS_det (θ := 1)
    (K_S := 2) zero_le_one (by norm_num) fun x y ↦ ?_⟩
  rw [hb_uniq x, hb_uniq y, hS_eq, Matrix.of_apply, goodSiteDist_self, Nat.cast_zero, mul_zero,
    Real.exp_zero, mul_one]; norm_num

end PaperLib.Analysis.LongRangeQuantumDynamics
