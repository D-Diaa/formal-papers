/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LayerPotential.PeriodicCapacitance

import PaperLib.Analysis.PDE.LayerPotential.LatticeGreen.BasisCutoff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Existence and Spectral Properties of the Brillouin-Zone Bloch Capacitance Symbol

Constructive existence and pointwise Hermitian positive semidefiniteness of the continuous
Brillouin-zone Bloch capacitance symbol
$\Phi \in C((\mathbb{R}/\mathbb{Z})^d, \mathbb{C}^{N \times N})$ for any
`PaperLib.LayerPotential.PeriodicResonatorLattice`:
1. Pointwise Hermitian symmetry (`IsQuasiPeriodicCapacitanceSymbol.isHermitian`) and positive
   semidefiniteness (`IsQuasiPeriodicCapacitanceSymbol.posSemidef`) of any continuous symbol,
   proved under standard Lean axioms via finite-array equilibrium symmetry and Bloch–Toeplitz
   Rayleigh limits along cube Følner exhaustions.
2. Uniform smooth-cutoff diagonal capacitance upper bounds, entrywise monotonicity and rigid
   translation invariance of finite-ball capacitance matrices, $\ell^1(\mathbb{Z}^d)$ summability
   of the limiting off-diagonal interaction coefficients from finite-array positive definiteness
   and Maxwell off-diagonal nonpositivity, and Fourier synthesis of the continuous symbol
   (`exists_quasiPeriodicCapacitance_symbol`).

## Main definitions

None (all results operate directly on `PaperLib.LayerPotential.PeriodicResonatorLattice` and
`PaperLib.LayerPotential.IsQuasiPeriodicCapacitanceSymbol`).

## Main results

* `PaperLib.LayerPotential.IsQuasiPeriodicCapacitanceSymbol.isHermitian`: pointwise Hermitian
  symmetry of any continuous Brillouin-zone capacitance symbol (under standard Lean axioms).
* `PaperLib.LayerPotential.IsQuasiPeriodicCapacitanceSymbol.posSemidef`: pointwise positive
  semidefiniteness of any continuous Brillouin-zone capacitance symbol (under standard Lean axioms).
* `PaperLib.LayerPotential.exists_quasiPeriodicCapacitance_symbol`: existence of a continuous
  Brillouin-zone Bloch capacitance symbol whose $(m - n)$-th Fourier coefficients are the
  $r \to +\infty$ finite-array capacitance limits.

## References

* H. Ammari, H. Kang, and H. Lee, *Layer Potential Techniques in Spectral Analysis*,
  Mathematical Surveys and Monographs 153, Amer. Math. Soc., 2009, §2.11.
* H. Ammari, B. Davies, and E. O. Hiltunen, *Functional analytic methods for discrete
  approximations of subwavelength resonator systems*, SIAM J. Math. Anal. 55(6) (2023),
  7616–7634, Theorem 3.2.
-/

public section

noncomputable section

namespace PaperLib.LayerPotential

open _root_.LayerPotential Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace
open scoped Matrix NNReal Topology

private lemma tendsto_sum_local {α β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset β) {f : β → α → E} {g : β → E}
    (hf : ∀ b ∈ s, Tendsto (f b) l (nhds (g b))) :
    Tendsto (fun x ↦ ∑ b ∈ s, f b x) l (nhds (∑ b ∈ s, g b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma volume_haarAddCircle_pi_eq_local {d : ℕ} :
    Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
      (volume : Measure (UnitAddTorus (Fin d))) := by
  have h1 : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    symm
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  change Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
    Measure.pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
  rw [h1]

private lemma mFourierCoeff_eq_integral_volume_local {d : ℕ}
    (f : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f k =
      ∫ theta : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) theta * f theta := by
  simp only [UnitAddTorus.mFourierCoeff, smul_eq_mul]
  change (∫ t, UnitAddTorus.mFourier (-k) t * f t
      ∂Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))) =
    ∫ theta : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) theta * f theta
  rw [volume_haarAddCircle_pi_eq_local]

private lemma norm_mFourier_local {d : ℕ} (k : Fin d → ℤ) (theta : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier k theta‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  refine QuotientAddGroup.induction_on (theta j) fun t ↦ ?_
  rw [fourier_coe_apply,
    show 2 * ↑Real.pi * Complex.I * ↑(k j) * ↑t / ↑(1 : ℝ) =
      ((2 * Real.pi * (k j : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

@[megatheorem_corollary]
private lemma capacitanceMatrix_congr_family {ι : Type*} [Finite ι] {s : ℝ}
    {Ω₁ Ω₂ : ι → Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Ω₁ = Ω₂)
    (h₁ : IsDisjointResonatorFamily s Ω₁) (h₂ : IsDisjointResonatorFamily s Ω₂) :
    capacitanceMatrix h₁ = capacitanceMatrix h₂ := by
  subst hΩ; rfl

/-! ### 1. Pointwise Hermitian and Positive-Semidefinite Properties -/

/-- Every continuous Brillouin-zone capacitance symbol is pointwise Hermitian. -/
theorem IsQuasiPeriodicCapacitanceSymbol.isHermitian {d N : ℕ}
    {S : PeriodicResonatorLattice d N}
    {Phi : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)}
    (hPhi : IsQuasiPeriodicCapacitanceSymbol S Phi) (theta : UnitAddTorus (Fin d)) :
    (Phi theta).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  let f1 : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun t ↦ star (Phi t j i), (Phi.continuous.matrix_elem j i).star⟩
  let f2 : C(UnitAddTorus (Fin d), ℂ) := ⟨fun t ↦ Phi t i j, Phi.continuous.matrix_elem i j⟩
  have heq : f1 = f2 := eq_of_mFourierCoeff_eq_of_continuous fun k ↦ by
    have h1 : UnitAddTorus.mFourierCoeff f1 k =
        star (UnitAddTorus.mFourierCoeff (fun t ↦ Phi t j i) (-k)) := by
      rw [mFourierCoeff_eq_integral_volume_local, mFourierCoeff_eq_integral_volume_local, neg_neg,
        RCLike.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp [f1]; rw [map_mul, ← UnitAddTorus.mFourier_neg]
    have hsymm : ∀ r : ℝ, star (S.truncatedEquilibriumCapacitanceEntry r 0 k j i) =
        S.truncatedEquilibriumCapacitanceEntry r k 0 i j := fun r ↦ by
      by_cases h0 : (0 : Fin d → ℤ) ∈ S.latticeBall r
      · by_cases hk : k ∈ S.latticeBall r
        · rw [S.truncatedEquilibriumCapacitanceEntry_of_mem h0 hk,
            S.truncatedEquilibriumCapacitanceEntry_of_mem hk h0]
          simp [(equilibriumCapacitanceMatrix_isSymm
            (S.isDisjointResonatorFamily_finiteArray (S.latticeBall r))).apply]
        · rw [S.truncatedEquilibriumCapacitanceEntry_of_not_mem (Or.inr hk),
            S.truncatedEquilibriumCapacitanceEntry_of_not_mem (Or.inl hk), star_zero]
      · rw [S.truncatedEquilibriumCapacitanceEntry_of_not_mem (Or.inl h0),
          S.truncatedEquilibriumCapacitanceEntry_of_not_mem (Or.inr h0), star_zero]
    have hlim1 := (isQuasiPeriodicCapacitanceSymbol_iff.mp hPhi 0 k j i).star
    rw [zero_sub] at hlim1
    have hlim2 := isQuasiPeriodicCapacitanceSymbol_iff.mp hPhi k 0 i j
    rw [sub_zero] at hlim2
    rw [h1]
    exact tendsto_nhds_unique (by simpa [hsymm] using hlim1) hlim2
  simpa [f1, f2] using congrArg (fun f : C(UnitAddTorus (Fin d), ℂ) ↦ f theta) heq

/-- Every continuous Brillouin-zone capacitance symbol is pointwise positive semidefinite. -/
theorem IsQuasiPeriodicCapacitanceSymbol.posSemidef {d N : ℕ}
    {S : PeriodicResonatorLattice d N}
    {Phi : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)}
    (hPhi : IsQuasiPeriodicCapacitanceSymbol S Phi) (theta : UnitAddTorus (Fin d)) :
    (Phi theta).PosSemidef := by
  classical
  have hbt_psd (I : Finset (Fin d → ℤ)) : (Matrix.blockToeplitzMatrix Phi I).PosSemidef := by
    let Mr (r : ℝ) : Matrix (↥I × Fin N) (↥I × Fin N) ℂ :=
      Matrix.of fun p q ↦ S.truncatedEquilibriumCapacitanceEntry r p.1.1 q.1.1 p.2 q.2
    have hMr_lim (p q : ↥I × Fin N) :
        Tendsto (fun r : ℝ ↦ Mr r p q) atTop (nhds (Matrix.blockToeplitzMatrix Phi I p q)) := by
      rw [Matrix.blockToeplitzMatrix_apply]
      exact isQuasiPeriodicCapacitanceSymbol_iff.mp hPhi p.1.1 q.1.1 p.2 q.2
    have hMr_psd : ∀ᶠ r : ℝ in atTop, (Mr r).PosSemidef := by
      let R_I : ℝ := max 1 ((I.sup fun m ↦ ⌈‖S.latticePoint m‖⌉₊ : ℕ) : ℝ)
      refine (eventually_ge_atTop R_I).mono fun r hr ↦ ?_
      have hsub : I ⊆ S.latticeBall r := fun m hm ↦ by
        rw [S.mem_latticeBall_iff]
        have h1 : ‖S.latticePoint m‖ ≤ (⌈‖S.latticePoint m‖⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈‖S.latticePoint m‖⌉₊ : ℝ) ≤
            ((I.sup fun n ↦ ⌈‖S.latticePoint n‖⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast Finset.le_sup (f := fun n ↦ ⌈‖S.latticePoint n‖⌉₊) hm
        exact (h1.trans h2).trans ((le_max_right 1 _).trans hr)
      have hJ_ne : (S.latticeBall r).Nonempty := ⟨0, by
        rw [S.mem_latticeBall_iff, S.latticePoint_zero, norm_zero]
        linarith [le_max_left 1 ((I.sup fun n ↦ ⌈‖S.latticePoint n‖⌉₊ : ℕ) : ℝ)]⟩
      let f : ↥I × Fin N → ↥(S.latticeBall r) × Fin N := fun p ↦ (⟨p.1.1, hsub p.1.2⟩, p.2)
      have hmat : Mr r = ((equilibriumCapacitanceMatrix
          (S.isDisjointResonatorFamily_finiteArray (S.latticeBall r))).map Complex.ofReal).submatrix
          f f := by
        ext p q
        exact S.truncatedEquilibriumCapacitanceEntry_of_mem (hsub p.1.2) (hsub q.1.2) p.2 q.2
      rw [hmat]
      rcases hJ_ne with ⟨m₀, hm₀⟩
      have : Nonempty (↥(S.latticeBall r) × Fin N) := ⟨(⟨m₀, hm₀⟩, ⟨0, S.num_pos⟩)⟩
      exact (equilibriumCapacitanceMatrix_posSemidef_map_ofReal
        (S.isDisjointResonatorFamily_finiteArray (S.latticeBall r))).submatrix f
    have hherm : (Matrix.blockToeplitzMatrix Phi I).IsHermitian := by
      ext p q
      have hstar_lim := (hMr_lim q p).star
      have hev : (fun r : ℝ ↦ star (Mr r q p)) =ᶠ[atTop] fun r : ℝ ↦ Mr r p q :=
        hMr_psd.mono fun r hr ↦ by
          simpa [Matrix.conjTranspose_apply] using
            congrArg (fun M : Matrix (↥I × Fin N) (↥I × Fin N) ℂ ↦ M p q) hr.isHermitian
      exact tendsto_nhds_unique (hstar_lim.congr' hev) (hMr_lim p q)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
    have hq_lim : Tendsto (fun r : ℝ ↦ star x ⬝ᵥ (Mr r *ᵥ x)) atTop
        (nhds (star x ⬝ᵥ (Matrix.blockToeplitzMatrix Phi I *ᵥ x))) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact tendsto_sum_local Finset.univ fun p _ ↦
        tendsto_sum_local Finset.univ fun q _ ↦
          ((hMr_lim p q).mul_const (x q)).const_mul (star (x p))
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hq_lim
    have him := Complex.continuous_im.continuousAt.tendsto.comp hq_lim
    have hev_re := hMr_psd.mono fun r hr ↦ (Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg x)).1
    have hev_im : (fun r : ℝ ↦ (star x ⬝ᵥ (Mr r *ᵥ x)).im) =ᶠ[atTop] fun _ : ℝ ↦ (0 : ℝ) :=
      hMr_psd.mono fun r hr ↦ (Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg x)).2.symm
    exact Complex.nonneg_iff.mpr
      ⟨ge_of_tendsto hre hev_re, (tendsto_nhds_unique (him.congr' hev_im) tendsto_const_nhds).symm⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hPhi.isHermitian theta) fun x ↦ ?_
  have hfolner := isFolnerFamily_latticeCubeFinset S.dim_pos
  let u : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 x
  have hbloch := Matrix.tendsto_inner_blochVector_blockToeplitzMatrix Phi hfolner theta u
  have hinner_eq : ∀ {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι),
      ⟪v, M.toEuclideanLin v⟫_ℂ = star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := fun M v ↦ by
    rw [PiLp.inner_apply]; simp [dotProduct, mulVec, RCLike.inner_apply, mul_comm]
  have hinner_u : ⟪u, (Matrix.toEuclideanLin (Phi theta)) u⟫_ℂ = star x ⬝ᵥ ((Phi theta) *ᵥ x) := by
    simpa [u] using hinner_eq (Phi theta) u
  rw [hinner_u] at hbloch
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hbloch
  have him := Complex.continuous_im.continuousAt.tendsto.comp hbloch
  have hM_nn (M : ℕ) : 0 ≤ ⟪Matrix.blochVector (latticeCubeFinset d M) theta u,
      (Matrix.blockToeplitzMatrix Phi (latticeCubeFinset d M)).toEuclideanLin
        (Matrix.blochVector (latticeCubeFinset d M) theta u)⟫_ℂ := by
    have hM_eq : ⟪Matrix.blochVector (latticeCubeFinset d M) theta u,
        (Matrix.blockToeplitzMatrix Phi (latticeCubeFinset d M)).toEuclideanLin
          (Matrix.blochVector (latticeCubeFinset d M) theta u)⟫_ℂ =
        star (Matrix.blochVector (latticeCubeFinset d M) theta u).ofLp ⬝ᵥ
          (Matrix.blockToeplitzMatrix Phi (latticeCubeFinset d M) *ᵥ
            (Matrix.blochVector (latticeCubeFinset d M) theta u).ofLp) := by
      rw [PiLp.inner_apply]; simp [dotProduct, mulVec, RCLike.inner_apply, mul_comm]
    rw [hM_eq]; exact (hbt_psd (latticeCubeFinset d M)).dotProduct_mulVec_nonneg _
  exact Complex.nonneg_iff.mpr
    ⟨ge_of_tendsto' hre fun M ↦ (Complex.nonneg_iff.mp (hM_nn M)).1,
      tendsto_nhds_unique
        (tendsto_const_nhds.congr fun M ↦ (Complex.nonneg_iff.mp (hM_nn M)).2) him⟩

/-! ### 2. Unit-Cell Openness, Diagonal Bounds, and Finite-Ball Convergence -/

private lemma isOpen_openUnitCell_of_lattice {d N : ℕ} (S : PeriodicResonatorLattice d N) :
    IsOpen (openUnitCell S.latticeBasis) := by
  have hunit : IsUnit S.basisMatrix.det := isUnit_iff_ne_zero.mpr S.det_basisMatrix_ne_zero
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have heq : openUnitCell S.latticeBasis =
      ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ⟪x, S.dualLatticeBasis j⟫_ℝ / (2 * Real.pi)) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_openUnitCell_iff, mem_iInter, mem_preimage]
    constructor
    · rintro ⟨c, hc, w, hw, rfl⟩ j
      have hwx : ⟪w, S.dualLatticeBasis j⟫_ℝ = 0 := by
        rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k.1 < d
        · rw [hw k hk, inner_zero_left]
        · rw [S.dualLatticeBasis_apply]; simp [hk]
      rw [inner_add_left, hwx, add_zero, sum_inner]
      simp only [real_inner_smul_left, S.inner_latticeBasis_dualLatticeBasis, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [mul_div_cancel_right₀ _ h2pi]; exact hc j
    · intro h
      let c : Fin d → ℝ := fun j ↦ ⟪x, S.dualLatticeBasis j⟫_ℝ / (2 * Real.pi)
      refine ⟨c, h, x - ∑ j, c j • S.latticeBasis j, fun k hk ↦ ?_, by abel⟩
      simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      have hc_eq (j : Fin d) : c j =
          ∑ a : Fin d, x ⟨a.1, lt_of_lt_of_le a.2 S.dim_le_three⟩ * S.basisMatrix⁻¹ a j := by
        dsimp [c]; rw [PiLp.inner_apply]
        let emb : Fin d ↪ Fin 3 :=
          ⟨Fin.castLE S.dim_le_three, Fin.castLE_injective S.dim_le_three⟩
        have hsum : (∑ m : Fin 3, ⟪x m, S.dualLatticeBasis j m⟫_ℝ) =
            ∑ a : Fin d, (2 * Real.pi) * (x (emb a) * S.basisMatrix⁻¹ a j) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) fun m _ hm ↦ ?_,
            Finset.sum_map]
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hda : S.dualLatticeBasis j (emb a) = 2 * Real.pi * S.basisMatrix⁻¹ a j := by
              rw [S.dualLatticeBasis_apply]; simp [emb, Fin.castLE, a.2]
            rw [RCLike.inner_apply, conj_trivial, hda]; ring
          · have hge : ¬ m.1 < d := fun hlt ↦
              hm (Finset.mem_map.mpr ⟨⟨m.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            rw [S.dualLatticeBasis_apply]; simp [hge]
        rw [hsum, ← Finset.mul_sum, mul_div_cancel_left₀ _ h2pi]; rfl
      have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M)
        (Matrix.nonsing_inv_mul S.basisMatrix hunit)
      have hcalc : (∑ j : Fin d, c j * S.latticeBasis j k) = x k := by
        simp_rw [hc_eq, Finset.sum_mul]; rw [Finset.sum_comm]
        have hstep : ∀ a : Fin d,
            (∑ j : Fin d, x ⟨a.1, lt_of_lt_of_le a.2 S.dim_le_three⟩ *
              S.basisMatrix⁻¹ a j * S.latticeBasis j k) =
            x ⟨a.1, lt_of_lt_of_le a.2 S.dim_le_three⟩ * (if a = ⟨k.1, hk⟩ then 1 else 0) := by
          intro a
          have hba : (∑ j : Fin d, S.basisMatrix⁻¹ a j * S.basisMatrix j ⟨k.1, hk⟩) =
              if a = ⟨k.1, hk⟩ then 1 else 0 := by
            simpa [Matrix.mul_apply, Matrix.one_apply] using
              congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a ⟨k.1, hk⟩) hmul
          rw [← hba, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [S.basisMatrix_apply]; ring
        simp only [hstep, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [hcalc, sub_self]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_Ioo.preimage ((continuous_id.inner continuous_const).div_const _)

private lemma unitCell_shift_eq {d N : ℕ} (S : PeriodicResonatorLattice d N)
    {x y : EuclideanSpace ℝ (Fin 3)} {m p : Fin d → ℤ}
    (hx : x ∈ openUnitCell S.latticeBasis) (hy : y ∈ openUnitCell S.latticeBasis)
    (heq : x + S.latticePoint m = y + S.latticePoint p) : m = p ∧ x = y := by
  obtain ⟨cx, hcx, wx, hwx, rfl⟩ := mem_openUnitCell_iff.mp hx
  obtain ⟨cy, hcy, wy, hwy, rfl⟩ := mem_openUnitCell_iff.mp hy
  have hw : wx = wy := by
    ext k; by_cases hk : k.1 < d
    · rw [hwx k hk, hwy k hk]
    · have hkx := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z k) heq
      simpa only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        S.latticePoint_def, S.basis_perp_zero _ k (Nat.le_of_not_lt hk),
        smul_zero, Finset.sum_const_zero, zero_add, add_zero] using hkx
  subst hw
  have hlin : ∑ j, (cx j + (m j : ℝ) - (cy j + (p j : ℝ))) • S.latticeBasis j = 0 := by
    have h1 : (∑ j, cx j • S.latticeBasis j) + S.latticePoint m =
        (∑ j, cy j • S.latticeBasis j) + S.latticePoint p := by
      calc (∑ j, cx j • S.latticeBasis j) + S.latticePoint m
          = (∑ j, cx j • S.latticeBasis j + wx) + S.latticePoint m - wx := by module
        _ = (∑ j, cy j • S.latticeBasis j + wx) + S.latticePoint p - wx := by rw [heq]
        _ = (∑ j, cy j • S.latticeBasis j) + S.latticePoint p := by module
    rw [S.latticePoint_def, S.latticePoint_def] at h1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at h1
    exact (Finset.sum_congr rfl fun _ _ ↦ by module).trans h1
  have hcoeff := Fintype.linearIndependent_iff.mp S.linearIndependent _ hlin
  have hmp : m = p := funext fun j ↦ by
    have hj := sub_eq_zero.mp (hcoeff j)
    have h1 := Int.cast_lt.mp (show ((m j - p j : ℤ) : ℝ) < (1 : ℤ) by
      push_cast; linarith [(hcx j).1, (hcy j).2])
    have h2 := Int.cast_lt.mp (show ((-1 : ℤ) : ℝ) < ((m j - p j : ℤ) : ℝ) by
      push_cast; linarith [(hcx j).2, (hcy j).1])
    omega
  refine ⟨hmp, ?_⟩; rw [hmp] at heq; exact add_right_cancel heq

@[megatheorem_corollary]
private lemma exists_diag_capacitance_bound {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (i : Fin N) :
    ∃ M : ℝ, ∀ (J : Finset (Fin d → ℤ)) (m : Fin d → ℤ) (hm : m ∈ J),
      capacitanceMatrix (S.isDisjointResonatorFamily_finiteArray J)
        (⟨m, hm⟩, i) (⟨m, hm⟩, i) ≤ M := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closure (S.resonator i)
  have hK : IsCompact K := (S.isResonator i).isBounded.isCompact_closure
  let V : Set (EuclideanSpace ℝ (Fin 3)) :=
    openUnitCell S.latticeBasis \ ⋃ (j : {j : Fin N // j ≠ i}), closure (S.resonator j.1)
  have hV_open : IsOpen V :=
    (isOpen_openUnitCell_of_lattice S).sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
  have hKV : K ⊆ V := fun x hx ↦ ⟨S.closure_subset_unitCell i hx, fun hmem ↦ by
    obtain ⟨⟨j, hji⟩, hxj⟩ := mem_iUnion.mp hmem
    exact (S.pairwise_disjoint hji).le_bot ⟨hxj, hx⟩⟩
  obtain ⟨η, hη_cd, _, hη_one, hη_supp, hη_tsupp⟩ := hK.exists_contDiff_cutoff hV_open hKV
  refine ⟨∑ k : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3),
    (fderiv ℝ η x (EuclideanSpace.single k (1 : ℝ))) ^ 2, fun J m hm ↦ ?_⟩
  let hfam := S.isDisjointResonatorFamily_finiteArray J
  have : Nonempty (↥J × Fin N) := ⟨(⟨m, hm⟩, i)⟩
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ η (x - S.latticePoint m)
  have hv_cd : ContDiff ℝ ∞ v := hη_cd.comp (contDiff_id.sub contDiff_const)
  have hv_supp : HasCompactSupport v := by
    have hcomp : HasCompactSupport (fun x ↦ η (x + -S.latticePoint m)) :=
      hη_supp.comp_homeomorph (Homeomorph.addRight (-S.latticePoint m))
    simpa [v, sub_eq_add_neg] using hcomp
  let hdom := hfam.isBoundedCkHolderDomain_iUnion
  let ψ : ↥J × Fin N → Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure
      (⋃ c, S.finiteArrayFamily J c)) := fun b ↦
    singleLayerInv S.holder_pos S.holder_le_one hdom (memRealBoundaryH1_componentIndicatorLp hfam b)
  have hS : ∀ b, singleLayerOp hdom.isBoundedLipschitzDomain (ψ b) =
      componentIndicatorLp hfam b := fun b ↦
    singleLayerOp_singleLayerInv S.holder_pos S.holder_le_one hdom _
  have hC : ∀ a b, capacitanceMatrix hfam a b = -⟪ψ b, componentIndicatorLp hfam a⟫_ℝ :=
    fun a b ↦ by
      rw [capacitanceMatrix_apply_eq_neg_integral hfam a b, inner_componentIndicatorLp_right]
  have hbound := (posSemidef_and_subsum_le_of_singleLayerOp_eq hfam (capacitanceMatrix hfam)
    ψ hS hC).2 (fun a ↦ a = (⟨m, hm⟩, i)) v hv_cd hv_supp
    (fun a ha x hx ↦ by
      subst ha
      rw [S.finiteArrayFamily_apply] at hx
      have hcl : x ∈ closure ((fun y ↦ y + S.latticePoint m) '' S.resonator i) :=
        frontier_subset_closure hx
      rw [show (fun y ↦ y + S.latticePoint m) = ⇑(Homeomorph.addRight (S.latticePoint m)) from rfl,
        ← (Homeomorph.addRight (S.latticePoint m)).image_closure] at hcl
      obtain ⟨y, hy, rfl⟩ := hcl
      have hy1 : y ∈ η ⁻¹' {1} := interior_subset (hη_one hy)
      simpa [v] using hy1)
    (fun a ha x hx ↦ by
      rw [S.finiteArrayFamily_apply] at hx
      have hcl : x ∈ closure ((fun y ↦ y + S.latticePoint a.1.1) '' S.resonator a.2) :=
        frontier_subset_closure hx
      rw [show (fun y ↦ y + S.latticePoint a.1.1) =
          ⇑(Homeomorph.addRight (S.latticePoint a.1.1)) from rfl,
        ← (Homeomorph.addRight (S.latticePoint a.1.1)).image_closure] at hcl
      obtain ⟨y, hy, rfl⟩ := hcl
      refine image_eq_zero_of_notMem_tsupport fun hts ↦ ha ?_
      have hts_η : y + S.latticePoint a.1.1 - S.latticePoint m ∈ tsupport η := by
        let H := Homeomorph.addRight (-S.latticePoint m)
        have hv_eq : v = η ∘ ⇑H := funext fun z ↦ by simp [v, H, sub_eq_add_neg]
        have hts_eq : tsupport v = ⇑H ⁻¹' tsupport η := by
          rw [hv_eq, tsupport, tsupport, Function.support_comp_eq_preimage, H.preimage_closure]
        rw [hts_eq] at hts
        simpa [H, sub_eq_add_neg] using hts
      have hV := hη_tsupp hts_η
      have heq_shift : (y + S.latticePoint a.1.1 - S.latticePoint m) + S.latticePoint m =
          y + S.latticePoint a.1.1 := sub_add_cancel _ _
      obtain ⟨hpm, hxy⟩ := unitCell_shift_eq S hV.1 (S.closure_subset_unitCell a.2 hy) heq_shift
      have hji : a.2 = i := by
        by_contra hne
        exact hV.2 (mem_iUnion.mpr ⟨⟨a.2, hne⟩, hxy.symm ▸ hy⟩)
      exact Prod.ext (Subtype.ext hpm.symm) hji)
  have hlhs : (∑ a : ↥J × Fin N, ∑ b : ↥J × Fin N,
      (if a = (⟨m, hm⟩, i) then (1 : ℝ) else 0) * capacitanceMatrix hfam a b *
        (if b = (⟨m, hm⟩, i) then (1 : ℝ) else 0)) =
      capacitanceMatrix hfam (⟨m, hm⟩, i) (⟨m, hm⟩, i) := by
    simp [ite_mul, mul_ite]
  have hrhs : ∀ k : Fin 3,
      (∫ x : EuclideanSpace ℝ (Fin 3), (fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))) ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin 3), (fderiv ℝ η x (EuclideanSpace.single k (1 : ℝ))) ^ 2 := by
    intro k
    have hfd (x : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ v x = fderiv ℝ η (x - S.latticePoint m) := by
      have h1 : HasFDerivAt (fun z ↦ z - S.latticePoint m) (ContinuousLinearMap.id ℝ _) x :=
        (hasFDerivAt_id x).sub_const _
      have h2 : HasFDerivAt η (fderiv ℝ η (x - S.latticePoint m)) (x - S.latticePoint m) :=
        (hη_cd.differentiable (by simp) _).hasFDerivAt
      have hcomp : HasFDerivAt v
          ((fderiv ℝ η (x - S.latticePoint m)).comp (ContinuousLinearMap.id ℝ _)) x :=
        h2.comp x h1
      simpa using hcomp.fderiv
    simp_rw [hfd]
    exact MeasureTheory.integral_sub_right_eq_self
      (fun x ↦ (fderiv ℝ η x (EuclideanSpace.single k (1 : ℝ))) ^ 2) (S.latticePoint m)
  rw [hlhs] at hbound
  exact hbound.trans_eq (Finset.sum_congr rfl fun k _ ↦ hrhs k)

@[megatheorem_corollary]
private def truncatedCapReal {d N : ℕ} (S : PeriodicResonatorLattice d N) (r : ℝ)
    (m n : Fin d → ℤ) (i j : Fin N) : ℝ := by
  classical
  exact if hm : m ∈ S.latticeBall r then
    if hn : n ∈ S.latticeBall r then
      capacitanceMatrix (S.isDisjointResonatorFamily_finiteArray (S.latticeBall r))
        (⟨m, hm⟩, i) (⟨n, hn⟩, j)
    else 0
  else 0

@[megatheorem_corollary]
private lemma truncatedCapReal_mono {d N : ℕ} (S : PeriodicResonatorLattice d N)
    {m n : Fin d → ℤ} {r₁ r₂ : ℝ} (hr₁ : max ‖S.latticePoint m‖ ‖S.latticePoint n‖ ≤ r₁)
    (h12 : r₁ ≤ r₂) (i j : Fin N) :
    truncatedCapReal S r₁ m n i j ≤ truncatedCapReal S r₂ m n i j := by
  classical
  have hm₁ : m ∈ S.latticeBall r₁ := S.mem_latticeBall_iff.mpr ((le_max_left _ _).trans hr₁)
  have hn₁ : n ∈ S.latticeBall r₁ := S.mem_latticeBall_iff.mpr ((le_max_right _ _).trans hr₁)
  have hsub : S.latticeBall r₁ ⊆ S.latticeBall r₂ := fun p hp ↦
    S.mem_latticeBall_iff.mpr ((S.mem_latticeBall_iff.mp hp).trans h12)
  have hm₂ : m ∈ S.latticeBall r₂ := hsub hm₁
  have hn₂ : n ∈ S.latticeBall r₂ := hsub hn₁
  dsimp [truncatedCapReal]
  rw [dite_eq_left hm₁, dite_eq_left hn₁, dite_eq_left hm₂, dite_eq_left hn₂]
  let f : ↥(S.latticeBall r₁) × Fin N → ↥(S.latticeBall r₂) × Fin N :=
    fun p ↦ (⟨p.1.1, hsub p.1.2⟩, p.2)
  have hf : Function.Injective f := fun p q h ↦ by
    rcases p with ⟨⟨pm, _⟩, pi⟩; rcases q with ⟨⟨qm, _⟩, qi⟩; cases h; rfl
  have hfam_eq : (fun p : ↥(S.latticeBall r₁) × Fin N ↦
        S.finiteArrayFamily (S.latticeBall r₂) (f p)) =
      S.finiteArrayFamily (S.latticeBall r₁) := by
    funext p; rw [S.finiteArrayFamily_apply, S.finiteArrayFamily_apply]
  have hle := capacitanceMatrix_le_of_injective
    (S.isDisjointResonatorFamily_finiteArray (S.latticeBall r₂)) hf (⟨m, hm₁⟩, i) (⟨n, hn₁⟩, j)
  have hcongr := congrArg (fun M : Matrix _ _ ℝ ↦ M (⟨m, hm₁⟩, i) (⟨n, hn₁⟩, j))
    (capacitanceMatrix_congr_family hfam_eq
      ((S.isDisjointResonatorFamily_finiteArray (S.latticeBall r₂)).comp_injective hf)
      (S.isDisjointResonatorFamily_finiteArray (S.latticeBall r₁)))
  exact hcongr.symm.trans_le hle

@[megatheorem_corollary]
private lemma exists_limit_truncatedCapReal {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (m n : Fin d → ℤ) (i j : Fin N) :
    ∃ L : ℝ, Tendsto (fun r : ℝ ↦ truncatedCapReal S r m n i j) atTop (nhds L) := by
  classical
  let r₀ : ℝ := max ‖S.latticePoint m‖ ‖S.latticePoint n‖
  let g : ℝ → ℝ := fun t ↦ truncatedCapReal S (max t r₀) m n i j
  have hg_mono : Monotone g := fun a b hab ↦
    truncatedCapReal_mono S (le_max_right a r₀) (max_le_max_right r₀ hab) i j
  obtain ⟨Mi, hMi⟩ := exists_diag_capacitance_bound S i
  have hg_bdd : BddAbove (Set.range g) := by
    refine ⟨max Mi 0, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hm : m ∈ S.latticeBall (max t r₀) :=
      S.mem_latticeBall_iff.mpr ((le_max_left _ _).trans (le_max_right t r₀))
    have hn : n ∈ S.latticeBall (max t r₀) :=
      S.mem_latticeBall_iff.mpr ((le_max_right _ _).trans (le_max_right t r₀))
    dsimp [g, truncatedCapReal]; rw [dite_eq_left hm, dite_eq_left hn]
    by_cases hEq : (⟨m, hm⟩, i) = ((⟨n, hn⟩, j) : ↥(S.latticeBall (max t r₀)) × Fin N)
    · rw [← hEq]; exact (hMi _ m hm).trans (le_max_left _ _)
    · exact (capacitanceMatrix_offDiag_nonpos _ hEq).trans (le_max_right _ _)
  refine ⟨⨆ t : ℝ, g t, (tendsto_atTop_ciSup hg_mono hg_bdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop r₀] with r hr
  dsimp [g]; rw [max_eq_left hr]

@[megatheorem_corollary]
private lemma truncatedCapReal_shift_le {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (m n k : Fin d → ℤ) (i j : Fin N) {r : ℝ}
    (hr : max ‖S.latticePoint m‖ ‖S.latticePoint n‖ ≤ r) :
    truncatedCapReal S r m n i j ≤
      truncatedCapReal S (r + ‖S.latticePoint k‖) (m + k) (n + k) i j := by
  classical
  have hm : m ∈ S.latticeBall r := S.mem_latticeBall_iff.mpr ((le_max_left _ _).trans hr)
  have hn : n ∈ S.latticeBall r := S.mem_latticeBall_iff.mpr ((le_max_right _ _).trans hr)
  have hshift (p : Fin d → ℤ) (hp : p ∈ S.latticeBall r) :
      p + k ∈ S.latticeBall (r + ‖S.latticePoint k‖) := by
    rw [S.mem_latticeBall_iff, S.latticePoint_add]
    linarith [norm_add_le (S.latticePoint p) (S.latticePoint k), S.mem_latticeBall_iff.mp hp]
  dsimp [truncatedCapReal]
  rw [dite_eq_left hm, dite_eq_left hn, dite_eq_left (hshift m hm), dite_eq_left (hshift n hn)]
  let f : ↥(S.latticeBall r) × Fin N → ↥(S.latticeBall (r + ‖S.latticePoint k‖)) × Fin N :=
    fun p ↦ (⟨p.1.1 + k, hshift p.1.1 p.1.2⟩, p.2)
  have hf : Function.Injective f := fun p q h ↦ by
    rcases p with ⟨⟨pm, _⟩, pi⟩; rcases q with ⟨⟨qm, _⟩, qi⟩
    have h1 := congrArg (fun z ↦ z.1.1) h; dsimp [f] at h1
    have h2 := congrArg Prod.snd h; dsimp [f] at h2
    exact Prod.ext (Subtype.ext (add_right_cancel h1)) h2
  have hfam_eq : (fun p : ↥(S.latticeBall r) × Fin N ↦
        S.finiteArrayFamily (S.latticeBall (r + ‖S.latticePoint k‖)) (f p)) =
      (fun p ↦ (fun x ↦ x + S.latticePoint k) '' S.finiteArrayFamily (S.latticeBall r) p) := by
    funext p; simp only [f, S.finiteArrayFamily_apply]
    rw [image_image, S.latticePoint_add]
    exact congrArg (· '' S.resonator p.2) (funext fun x ↦ by abel)
  have htr := congrArg (fun M : Matrix _ _ ℝ ↦ M (⟨m, hm⟩, i) (⟨n, hn⟩, j))
    (capacitanceMatrix_translate (S.isDisjointResonatorFamily_finiteArray (S.latticeBall r))
      (S.latticePoint k))
  have hcongr := congrArg (fun M : Matrix _ _ ℝ ↦ M (⟨m, hm⟩, i) (⟨n, hn⟩, j))
    (capacitanceMatrix_congr_family hfam_eq
      ((S.isDisjointResonatorFamily_finiteArray
        (S.latticeBall (r + ‖S.latticePoint k‖))).comp_injective hf)
      ((S.isDisjointResonatorFamily_finiteArray (S.latticeBall r)).translate (S.latticePoint k)))
  have hle := capacitanceMatrix_le_of_injective
    (S.isDisjointResonatorFamily_finiteArray (S.latticeBall (r + ‖S.latticePoint k‖))) hf
    (⟨m, hm⟩, i) (⟨n, hn⟩, j)
  exact (htr.symm.trans hcongr.symm).trans_le hle

/-! ### 3. Existence of the Continuous Bloch Capacitance Symbol -/

/-- **Existence of the continuous Brillouin-zone Bloch capacitance symbol and finite-array
Toeplitz limit** (Ammari–Kang–Lee 2009, Amer. Math. Soc., Math. Surveys Monogr. 153, §2.11;
Ammari–Davies–Hiltunen 2023, *SIAM J. Math. Anal.* 55(6), 7616–7634, Theorem 3.2):
for every `PeriodicResonatorLattice`, there exists a continuous matrix symbol
$\Phi \in C((\mathbb{R}/\mathbb{Z})^d, \mathbb{C}^{N \times N})$ satisfying
`IsQuasiPeriodicCapacitanceSymbol S Phi`. -/
@[megatheorem_corollary]
theorem exists_quasiPeriodicCapacitance_symbol {d N : ℕ}
    (S : PeriodicResonatorLattice d N) :
    ∃ Phi : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ),
      IsQuasiPeriodicCapacitanceSymbol S Phi := by
  classical
  let L : (Fin d → ℤ) → (Fin d → ℤ) → Fin N → Fin N → ℝ :=
    fun m n i j ↦ (exists_limit_truncatedCapReal S m n i j).choose
  have hL : ∀ m n i j, Tendsto (fun r : ℝ ↦ truncatedCapReal S r m n i j) atTop
      (nhds (L m n i j)) := fun m n i j ↦ (exists_limit_truncatedCapReal S m n i j).choose_spec
  have hL_trans (m n : Fin d → ℤ) (i j : Fin N) : L m n i j = L (m - n) 0 i j := by
    have h1 : L m n i j ≤ L (m - n) 0 i j := by
      have hshift : Tendsto (fun r : ℝ ↦ truncatedCapReal S (r + ‖S.latticePoint (-n)‖)
          (m + -n) (n + -n) i j) atTop (nhds (L (m - n) 0 i j)) := by
        simpa [Function.comp_def, sub_eq_add_neg] using (hL (m - n) 0 i j).comp
          (tendsto_id.atTop_add tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto (hL m n i j) hshift
        ((eventually_ge_atTop (max ‖S.latticePoint m‖ ‖S.latticePoint n‖)).mono fun r hr ↦
          truncatedCapReal_shift_le S m n (-n) i j hr)
    have h2 : L (m - n) 0 i j ≤ L m n i j := by
      have hshift : Tendsto (fun r : ℝ ↦ truncatedCapReal S (r + ‖S.latticePoint n‖)
          (m - n + n) (0 + n) i j) atTop (nhds (L m n i j)) := by
        simpa [Function.comp_def] using (hL m n i j).comp
          (tendsto_id.atTop_add tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto (hL (m - n) 0 i j) hshift
        ((eventually_ge_atTop (max ‖S.latticePoint (m - n)‖ ‖S.latticePoint 0‖)).mono fun r hr ↦
          truncatedCapReal_shift_le S (m - n) 0 n i j hr)
    exact le_antisymm h1 h2
  let c : Fin N → Fin N → (Fin d → ℤ) → ℝ := fun i j k ↦ L k 0 i j
  have hc_offDiag {k : Fin d → ℤ} {i j : Fin N} (h : ¬(k = 0 ∧ i = j)) : c i j k ≤ 0 := by
    refine le_of_tendsto (hL k 0 i j)
      ((eventually_ge_atTop (max ‖S.latticePoint k‖ ‖S.latticePoint 0‖)).mono fun r hr ↦ ?_)
    have hk : k ∈ S.latticeBall r := S.mem_latticeBall_iff.mpr ((le_max_left _ _).trans hr)
    have h0 : 0 ∈ S.latticeBall r := S.mem_latticeBall_iff.mpr ((le_max_right _ _).trans hr)
    dsimp [truncatedCapReal]; rw [dite_eq_left hk, dite_eq_left h0]
    exact capacitanceMatrix_offDiag_nonpos _ fun heq ↦
      h ⟨congrArg (fun p ↦ p.1.1) heq, congrArg Prod.snd heq⟩
  have hsum_neg_le (F : Finset (Fin d → ℤ)) :
      (∑ k ∈ F, ∑ i : Fin N, ∑ j : Fin N, if k = 0 ∧ i = j then (0 : ℝ) else -c i j k) ≤
        ∑ i : Fin N, c i i 0 := by
    let R : ℕ := F.sup fun k ↦ Finset.univ.sup fun l : Fin d ↦ (k l).natAbs
    have hF_bd (k : Fin d → ℤ) (hk : k ∈ F) (l : Fin d) : (k l).natAbs ≤ R :=
      (Finset.le_sup (f := fun a : Fin d ↦ (k a).natAbs) (Finset.mem_univ l)).trans
        (Finset.le_sup (f := fun b : Fin d → ℤ ↦ Finset.univ.sup fun a : Fin d ↦ (b a).natAbs) hk)
    let A : ℝ := ∑ k ∈ F, ∑ i : Fin N, ∑ j : Fin N, if k = 0 ∧ i = j then (0 : ℝ) else -c i j k
    let B : ℝ := ∑ i : Fin N, c i i 0
    have hM_ineq : ∀ M : ℕ, R ≤ M →
        (((2 * (M - R) + 1) ^ d : ℕ) : ℝ) / (((2 * M + 1) ^ d : ℕ) : ℝ) * A ≤ B := by
      intro M hRM
      let QM := latticeCubeFinset d M
      let QMR := latticeCubeFinset d (M - R)
      have hQM_pos : (0 : ℝ) < QM.card := by rw [card_latticeCubeFinset]; positivity
      have hquad_nn : 0 ≤ ∑ m ∈ QM, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N, c i j (m - n) := by
        have hlim : Tendsto (fun r : ℝ ↦
            ∑ m ∈ QM, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N, truncatedCapReal S r m n i j) atTop
            (nhds (∑ m ∈ QM, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N, c i j (m - n))) :=
          tendsto_sum_local QM fun m _ ↦ tendsto_sum_local QM fun n _ ↦
            tendsto_sum_local Finset.univ fun i _ ↦ tendsto_sum_local Finset.univ fun j _ ↦ by
              dsimp only [c]; rw [← hL_trans m n i j]; exact hL m n i j
        refine ge_of_tendsto hlim ?_
        let Rq : ℝ := max 1 ((QM.sup fun m ↦ ⌈‖S.latticePoint m‖⌉₊ : ℕ) : ℝ)
        refine (eventually_ge_atTop Rq).mono fun r hr ↦ ?_
        have hsub : QM ⊆ S.latticeBall r := fun m hm ↦ by
          rw [S.mem_latticeBall_iff]
          exact ((Nat.le_ceil _).trans (by
            exact_mod_cast Finset.le_sup (f := fun n ↦ ⌈‖S.latticePoint n‖⌉₊) hm)).trans
            ((le_max_right 1 _).trans hr)
        let hfam_r := S.isDisjointResonatorFamily_finiteArray (S.latticeBall r)
        let x : ↥(S.latticeBall r) × Fin N → ℝ := fun p ↦ if p.1.1 ∈ QM then 1 else 0
        have hpos := (capacitanceMatrix_posDef hfam_r).posSemidef.dotProduct_mulVec_nonneg x
        have heq_sum : star x ⬝ᵥ (capacitanceMatrix hfam_r *ᵥ x) =
            ∑ m ∈ QM, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N, truncatedCapReal S r m n i j := by
          simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          let emb : ↥QM ↪ ↥(S.latticeBall r) :=
            ⟨fun q ↦ ⟨q.1, hsub q.2⟩, fun a b h ↦
              Subtype.ext (congrArg (Subtype.val : ↥(S.latticeBall r) → Fin d → ℤ) h)⟩
          have hemb (q : ↥QM) : emb q = ⟨q.1, hsub q.2⟩ := rfl
          have h1 : ∀ m : ↥(S.latticeBall r),
              (∑ i : Fin N, ∑ n : ↥(S.latticeBall r), ∑ j : Fin N,
                x (m, i) * (capacitanceMatrix hfam_r (m, i) (n, j) * x (n, j))) =
              if m.1 ∈ QM then ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N,
                truncatedCapReal S r m.1 n i j else 0 := fun m ↦ by
            by_cases hm : m.1 ∈ QM
            · rw [ite_eq_left hm]
              trans ∑ i : Fin N, ∑ j : Fin N, ∑ n ∈ QM, truncatedCapReal S r m.1 n i j
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← Finset.sum_attach QM]
                have hzero : ∀ n ∈ Finset.univ, n ∉ Finset.univ.map emb →
                    x (m, i) * (capacitanceMatrix hfam_r (m, i) (n, j) * x (n, j)) = 0 := by
                  intro n _ hnot
                  have hn : n.1 ∉ QM := fun hq ↦
                    hnot (Finset.mem_map.mpr ⟨⟨n.1, hq⟩, Finset.mem_univ _, rfl⟩)
                  simp [x, hn]
                rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) hzero,
                  Finset.sum_map]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                rw [hemb]
                dsimp only [x, truncatedCapReal]
                rw [ite_eq_left hm, ite_eq_left q.2, one_mul, mul_one,
                  dite_eq_left m.2, dite_eq_left (hsub q.2)]
              · trans ∑ i : Fin N, ∑ n ∈ QM, ∑ j : Fin N, truncatedCapReal S r m.1 n i j
                · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
                · exact Finset.sum_comm
            · rw [ite_eq_right hm]
              exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun n _ ↦
                Finset.sum_eq_zero fun j _ ↦ by simp [x, hm]
          simp_rw [h1]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun m _ hnot ↦ by
            have hm : m.1 ∉ QM := fun hq ↦
              hnot (Finset.mem_map.mpr ⟨⟨m.1, hq⟩, Finset.mem_univ _, rfl⟩)
            simp [hm]), Finset.sum_map, ← Finset.sum_attach QM]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hemb]; exact ite_eq_left q.2
        exact heq_sum ▸ hpos
      have hsplit : (∑ m ∈ QM, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N, c i j (m - n)) =
          (QM.card : ℝ) * B + ∑ m ∈ QM, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N,
            if m = n ∧ i = j then (0 : ℝ) else c i j (m - n) := by
        have hterm (m n : Fin d → ℤ) (i j : Fin N) :
            c i j (m - n) = (if m = n ∧ i = j then c i i 0 else 0) +
              (if m = n ∧ i = j then 0 else c i j (m - n)) := by
          split_ifs with h
          · rcases h with ⟨rfl, rfl⟩; rw [sub_self, add_zero]
          · rw [zero_add]
        have hcongr : (∑ m ∈ QM, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N, c i j (m - n)) =
            ∑ m ∈ QM, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N,
              ((if m = n ∧ i = j then c i i 0 else 0) +
                (if m = n ∧ i = j then 0 else c i j (m - n))) :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm m n i j
        rw [hcongr]
        simp_rw [Finset.sum_add_distrib]
        congr 1
        have hdiag (m : Fin d → ℤ) (hm : m ∈ QM) :
            (∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N, if m = n ∧ i = j then c i i 0 else 0) = B := by
          rw [Finset.sum_eq_single m]
          · dsimp only [B]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · rw [ite_eq_left ⟨rfl, rfl⟩]
            · intro j _ hji; rw [ite_eq_right fun h ↦ hji h.2.symm]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          · intro n _ hnm; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
              ite_eq_right fun h ↦ hnm h.1.symm
          · intro hm'; exact (hm' hm).elim
        rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
      have hdrop : (∑ m ∈ QM, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N,
          if m = n ∧ i = j then (0 : ℝ) else c i j (m - n)) ≤ -((QMR.card : ℝ) * A) := by
        have hQMR_sub : QMR ⊆ QM := fun m hm ↦ by
          rw [mem_latticeCubeFinset_iff] at hm ⊢; intro l; have := hm l; omega
        have hoff_le (m n : Fin d → ℤ) (i j : Fin N) :
            (if m = n ∧ i = j then (0 : ℝ) else c i j (m - n)) ≤ 0 := by
          split_ifs with h
          · exact le_rfl
          · exact hc_offDiag fun ⟨h1, h2⟩ ↦ h ⟨sub_eq_zero.mp h1, h2⟩
        have hstep1 : (∑ m ∈ QM, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N,
            if m = n ∧ i = j then (0 : ℝ) else c i j (m - n)) ≤
            ∑ m ∈ QMR, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N,
              if m = n ∧ i = j then (0 : ℝ) else c i j (m - n) :=
          Finset.sum_le_sum_of_subset_of_nonpos hQMR_sub fun m _ _ ↦
            Finset.sum_nonpos fun n _ ↦ Finset.sum_nonpos fun i _ ↦
              Finset.sum_nonpos fun j _ ↦ hoff_le m n i j
        refine hstep1.trans ?_
        have hinner (m : Fin d → ℤ) (hm : m ∈ QMR) :
            (∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N,
              if m = n ∧ i = j then (0 : ℝ) else c i j (m - n)) ≤ -A := by
          let emb : (Fin d → ℤ) ↪ (Fin d → ℤ) := ⟨fun k ↦ m - k, fun a b h ↦ by
            have := congrArg (m - ·) h; simpa using this⟩
          have hF_sub : F.map emb ⊆ QM := fun n hn ↦ by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
            rw [mem_latticeCubeFinset_iff] at hm ⊢; intro l
            have hml := hm l; have hkl := hF_bd k hk l
            change -(M : ℤ) ≤ m l - k l ∧ m l - k l ≤ (M : ℤ)
            omega
          have hle2 : (∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N,
              if m = n ∧ i = j then (0 : ℝ) else c i j (m - n)) ≤
              ∑ n ∈ F.map emb, ∑ i : Fin N, ∑ j : Fin N,
                if m = n ∧ i = j then (0 : ℝ) else c i j (m - n) :=
            Finset.sum_le_sum_of_subset_of_nonpos hF_sub fun n _ _ ↦
              Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ hoff_le m n i j
          refine hle2.trans_eq ?_
          rw [Finset.sum_map]
          simp only [A, ← Finset.sum_neg_distrib]
          have hemb2 (k : Fin d → ℤ) : emb k = m - k := rfl
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hemb2, sub_sub_cancel]
          by_cases h1 : k = 0 ∧ i = j
          · have hm1 : m = m - k ∧ i = j := ⟨by rw [h1.1, sub_zero], h1.2⟩
            rw [ite_eq_left hm1, ite_eq_left h1, neg_zero]
          · have hm1 : ¬(m = m - k ∧ i = j) := fun ⟨hm, hij⟩ ↦
              h1 ⟨by simpa using (congrArg (m - ·) hm).symm, hij⟩
            rw [ite_eq_right hm1, ite_eq_right h1, neg_neg]
        calc (∑ m ∈ QMR, ∑ n ∈ QM, ∑ i : Fin N, ∑ j : Fin N,
              if m = n ∧ i = j then (0 : ℝ) else c i j (m - n))
            ≤ ∑ _m ∈ QMR, (-A) := Finset.sum_le_sum hinner
          _ = -((QMR.card : ℝ) * A) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hAB : (QMR.card : ℝ) * A ≤ (QM.card : ℝ) * B := by linarith
      have hcardM : (QM.card : ℝ) = (((2 * M + 1) ^ d : ℕ) : ℝ) := by
        exact_mod_cast card_latticeCubeFinset d M
      have hcardMR : (QMR.card : ℝ) = (((2 * (M - R) + 1) ^ d : ℕ) : ℝ) := by
        exact_mod_cast card_latticeCubeFinset d (M - R)
      rw [← hcardM, ← hcardMR, div_mul_eq_mul_div, div_le_iff₀ hQM_pos]
      linarith [hAB]
    have hratio : Tendsto (fun M : ℕ ↦
        (((2 * (M - R) + 1) ^ d : ℕ) : ℝ) / (((2 * M + 1) ^ d : ℕ) : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun M : ℕ ↦
          ((2 * (M : ℝ) + 1 - 2 * (R : ℝ)) / (2 * (M : ℝ) + 1)) ^ d) atTop (nhds 1) := by
        have hbase : Tendsto (fun M : ℕ ↦
            (2 * (M : ℝ) + 1 - 2 * (R : ℝ)) / (2 * (M : ℝ) + 1)) atTop (nhds 1) := by
          have hsub_eq : (fun M : ℕ ↦ (2 * (M : ℝ) + 1 - 2 * (R : ℝ)) / (2 * (M : ℝ) + 1)) =
              fun M : ℕ ↦ 1 - (2 * (R : ℝ)) * (2 * (M : ℝ) + 1)⁻¹ := funext fun M ↦ by
            have hp : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hp]
          rw [hsub_eq]
          have hinv : Tendsto (fun M : ℕ ↦ (2 * (M : ℝ) + 1)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add
                tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub (hinv.const_mul (2 * (R : ℝ)))
        simpa using hbase.pow d
      refine h1.congr' ((eventually_ge_atTop R).mono fun M hRM ↦ ?_)
      push_cast [Nat.cast_sub hRM]; rw [← div_pow]; congr 1; ring
    exact le_of_tendsto (by simpa using hratio.mul_const A)
      ((eventually_ge_atTop R).mono hM_ineq)
  have hc_summable (i j : Fin N) : Summable (fun k : Fin d → ℤ ↦ |c i j k|) := by
    refine summable_of_sum_le (c := (∑ a : Fin N, c a a 0) + |c i i 0|) (fun _ ↦ abs_nonneg _)
      fun F ↦ ?_
    have hle1 : (∑ k ∈ F, |c i j k|) ≤
        (∑ k ∈ F, if k = 0 ∧ i = j then (0 : ℝ) else -c i j k) + |c i i 0| := by
      by_cases h0 : (0 : Fin d → ℤ) ∈ F ∧ i = j
      · rcases h0 with ⟨h0F, rfl⟩
        rw [← Finset.add_sum_erase F _ h0F, ← Finset.add_sum_erase F _ h0F]
        simp only [and_self, and_true, ↓reduceIte, zero_add]
        have hrest : (∑ k ∈ F.erase 0, |c i i k|) =
            ∑ k ∈ F.erase 0, if k = 0 ∧ i = i then (0 : ℝ) else -c i i k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            rw [ite_eq_right (fun h ↦ hk0 h.1), abs_of_nonpos (hc_offDiag fun h ↦ hk0 h.1)]
        simp only [and_true] at hrest
        linarith
      · have hrest : (∑ k ∈ F, |c i j k|) =
            ∑ k ∈ F, if k = 0 ∧ i = j then (0 : ℝ) else -c i j k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hne : ¬(k = 0 ∧ i = j) := fun ⟨hk0, hij⟩ ↦ h0 ⟨hk0 ▸ hk, hij⟩
            rw [ite_eq_right hne, abs_of_nonpos (hc_offDiag hne)]
        linarith [abs_nonneg (c i i 0)]
    let term (a b : Fin N) (k : Fin d → ℤ) : ℝ := if k = 0 ∧ a = b then 0 else -c a b k
    have hterm_nn (a b : Fin N) (k : Fin d → ℤ) : 0 ≤ term a b k := by
      dsimp only [term]; split_ifs with h
      · exact le_rfl
      · exact neg_nonneg.mpr (hc_offDiag h)
    have hle2 : (∑ k ∈ F, if k = 0 ∧ i = j then (0 : ℝ) else -c i j k) ≤
        ∑ k ∈ F, ∑ a : Fin N, ∑ b : Fin N, if k = 0 ∧ a = b then (0 : ℝ) else -c a b k :=
      Finset.sum_le_sum fun k _ ↦
        (Finset.single_le_sum (f := fun b ↦ term i b k)
          (fun b _ ↦ hterm_nn i b k) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a ↦ ∑ b : Fin N, term a b k)
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hterm_nn a b k) (Finset.mem_univ i))
    linarith [hsum_neg_le F]
  have hPhi_cont : Continuous (fun theta : UnitAddTorus (Fin d) ↦
      Matrix.of fun i j : Fin N ↦
        ∑' k : Fin d → ℤ, (c i j k : ℂ) * UnitAddTorus.mFourier k theta) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_tsum (fun k ↦ continuous_const.mul (UnitAddTorus.mFourier k).continuous)
        (hc_summable i j) fun k theta ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mFourier_local, mul_one]
  refine ⟨⟨_, hPhi_cont⟩, isQuasiPeriodicCapacitanceSymbol_iff.mpr fun m n i j ↦ ?_⟩
  have hcoeff : UnitAddTorus.mFourierCoeff
      (fun theta ↦ ∑' k : Fin d → ℤ, (c i j k : ℂ) * UnitAddTorus.mFourier k theta) (m - n) =
      (c i j (m - n) : ℂ) := by
    rw [mFourierCoeff_eq_integral_volume_local]
    have hmul (theta : UnitAddTorus (Fin d)) :
        UnitAddTorus.mFourier (-(m - n)) theta *
          (∑' k : Fin d → ℤ, (c i j k : ℂ) * UnitAddTorus.mFourier k theta) =
        ∑' k : Fin d → ℤ, (c i j k : ℂ) * UnitAddTorus.mFourier (k - (m - n)) theta := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [← mul_assoc, mul_comm (UnitAddTorus.mFourier (-(m - n)) theta) (c i j k : ℂ), mul_assoc,
        ← UnitAddTorus.mFourier_add, neg_add_eq_sub]
    simp_rw [hmul]
    have hvol : (volume : Measure (UnitAddTorus (Fin d))) univ = 1 := by
      rw [← volume_haarAddCircle_pi_eq_local, Measure.pi_univ]
      exact Finset.prod_eq_one fun _ _ ↦ measure_univ
    have : IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin d))) := ⟨by rw [hvol]; simp⟩
    have hint (k : Fin d → ℤ) : Integrable (fun theta : UnitAddTorus (Fin d) ↦
        (c i j k : ℂ) * UnitAddTorus.mFourier (k - (m - n)) theta) :=
      Integrable.of_bound
        (continuous_const.mul (UnitAddTorus.mFourier _).continuous).aestronglyMeasurable
        |c i j k| (Eventually.of_forall fun theta ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mFourier_local, mul_one])
    have hlint : (∑' k : Fin d → ℤ, ∫⁻ theta : UnitAddTorus (Fin d),
        ‖(c i j k : ℂ) * UnitAddTorus.mFourier (k - (m - n)) theta‖ₑ) ≠ ⊤ := by
      let nn : (Fin d → ℤ) → ℝ≥0 := fun k ↦ ⟨|c i j k|, abs_nonneg _⟩
      have hterm (k : Fin d → ℤ) :
          (∫⁻ theta : UnitAddTorus (Fin d),
            ‖(c i j k : ℂ) * UnitAddTorus.mFourier (k - (m - n)) theta‖ₑ) = (nn k : ℝ≥0∞) := by
        have hnorm (theta : UnitAddTorus (Fin d)) :
            ‖(c i j k : ℂ) * UnitAddTorus.mFourier (k - (m - n)) theta‖ₑ = (nn k : ℝ≥0∞) := by
          rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            norm_mFourier_local, mul_one, ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]
          rfl
        simp_rw [hnorm, lintegral_const, hvol, mul_one]
      simp_rw [hterm]
      exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp (hc_summable i j))
    rw [MeasureTheory.integral_tsum (fun k ↦ (hint k).aestronglyMeasurable) hlint]
    have hterm_int (k : Fin d → ℤ) :
        (∫ theta : UnitAddTorus (Fin d),
          (c i j k : ℂ) * UnitAddTorus.mFourier (k - (m - n)) theta) =
        if k = m - n then (c i j k : ℂ) else 0 := by
      rw [integral_const_mul, integral_mFourier_unitAddTorus]
      simp only [sub_eq_zero]; split_ifs <;> simp
    simp_rw [hterm_int, tsum_ite_eq]
  dsimp only [ContinuousMap.coe_mk, Matrix.of_apply]
  rw [hcoeff]; dsimp only [c]; rw [← hL_trans m n i j]
  have hlimC : Tendsto (fun r : ℝ ↦ (truncatedCapReal S r m n i j : ℂ)) atTop
      (nhds (L m n i j : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hL m n i j)
  refine hlimC.congr fun r ↦ ?_
  by_cases hm : m ∈ S.latticeBall r
  · by_cases hn : n ∈ S.latticeBall r
    · rw [S.truncatedEquilibriumCapacitanceEntry_eq, S.truncatedCapacitanceEntry_of_mem hm hn]
      dsimp [truncatedCapReal]; rw [dite_eq_left hm, dite_eq_left hn]
    · rw [S.truncatedEquilibriumCapacitanceEntry_of_not_mem (Or.inr hn)]
      dsimp [truncatedCapReal]; rw [dite_eq_left hm, dite_eq_right_iff.mpr fun h ↦ (hn h).elim]
      simp
  · rw [S.truncatedEquilibriumCapacitanceEntry_of_not_mem (Or.inl hm)]
    dsimp [truncatedCapReal]; rw [dite_eq_right_iff.mpr fun h ↦ (hm h).elim]; simp

end PaperLib.LayerPotential

end
