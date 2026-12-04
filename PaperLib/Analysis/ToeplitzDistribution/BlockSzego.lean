/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ToeplitzDistribution.BlockToeplitz

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Følner Exhaustions and Multivariate Block-Toeplitz Eigenvalue Distribution

Følner families and norm-ball lattice exhaustions on $\mathbb{Z}^d$, asymptotic Bloch wave-packet
action, Szegő–Tyrtyshnikov asymptotic multiplicativity of $d$-level block-Toeplitz matrices, and
the multivariate Hermitian block-Toeplitz eigenvalue distribution theorem with its Gray–Szegő
perturbation corollary.

## Main declarations

* `Matrix.IsFolnerFamily`, `Matrix.latticeNormBall`, `Matrix.isFolnerFamily_latticeNormBall`,
  `Matrix.euclideanLatticeBall`, `Matrix.isFolnerFamily_euclideanBall`,
  `Matrix.tendsto_blochVector_mul_sub`, `Matrix.tendsto_inner_blochVector_blockToeplitzMatrix`.
* `Matrix.isAsymptoticallyEquivalent_blockToeplitzMatrix_mul`,
  `Matrix.isAsymptoticallyEquivalent_blockToeplitzMatrix_pow`,
  `Matrix.tendsto_integral_spectralMeasure_blockToeplitzMatrix`,
  `Matrix.tendsto_integral_spectralMeasure_of_isAsymptoticallyEquivalent_blockToeplitzMatrix`.
-/

public section
noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
  Pointwise Topology

namespace Matrix

private lemma continuous_sum_local {X κ E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset κ) {f : κ → X → E}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_seminorm_span {V ι : Type*} [AddCommMonoid V] [Module ℂ V] {l : Filter ι}
    {W : ι → Type*} [∀ r, Zero (W r)] [∀ r, Add (W r)] [∀ r, SMul ℂ (W r)]
    (N : ∀ r, W r → ℝ) (hnn : ∀ r x, 0 ≤ N r x) (hN0 : ∀ r, N r 0 = 0)
    (hNadd : ∀ r x y, N r (x + y) ≤ N r x + N r y)
    (hNsmul : ∀ r (c : ℂ) x, N r (c • x) = ‖c‖ * N r x)
    (F : V → ∀ r, W r) (hF0 : ∀ r, F 0 r = 0) (hFadd : ∀ a b r, F (a + b) r = F a r + F b r)
    (hFsmul : ∀ (c : ℂ) a r, F (c • a) r = c • F a r) {S : Set V} {v : V}
    (hv : v ∈ Submodule.span ℂ S) (hS : ∀ x ∈ S, Tendsto (fun r ↦ N r (F x r)) l (𝓝 0)) :
    Tendsto (fun r ↦ N r (F v r)) l (𝓝 0) := by
  refine Submodule.span_induction (fun x hx ↦ hS x hx) ?_ (fun x y _ _ ihx ihy ↦ ?_)
    (fun c x _ ihx ↦ ?_) hv
  · simp only [hF0, hN0]; exact tendsto_const_nhds
  · refine squeeze_zero (fun r ↦ hnn r _) (fun r ↦ ?_) (by simpa using ihx.add ihy)
    rw [hFadd]; exact hNadd r (F x r) (F y r)
  · refine squeeze_zero (fun r ↦ hnn r _) (fun r ↦ ?_) (by simpa using ihx.const_mul ‖c‖)
    rw [hFsmul, hNsmul]

/-! ### 1. Følner Families and Lattice Norm Balls on `ℤ^d` -/

section FolnerFamilies

/-- A family `I : ι → Finset (Fin d → ℤ)` of finite lattice subsets of `ℤ^d` is a
**Følner family** along a filter `l` if `I r` is eventually nonempty and
`|(m +ᵥ I r) ∆ I r| / |I r| → 0` for every lattice shift `m : Fin d → ℤ`. -/
def IsFolnerFamily {d : ℕ} {ι : Type*} (l : Filter ι) (I : ι → Finset (Fin d → ℤ)) : Prop :=
  (∀ᶠ r in l, (I r).Nonempty) ∧ ∀ m : Fin d → ℤ,
    Tendsto (fun r ↦ ((symmDiff (m +ᵥ I r) (I r)).card : ℝ) / (I r).card) l (𝓝 0)

/-- Definitional unfolding of `Matrix.IsFolnerFamily`. -/
theorem isFolnerFamily_def {d : ℕ} {ι : Type*} (l : Filter ι) (I : ι → Finset (Fin d → ℤ)) :
    IsFolnerFamily l I = ((∀ᶠ r in l, (I r).Nonempty) ∧ ∀ m : Fin d → ℤ,
      Tendsto (fun r ↦ ((symmDiff (m +ᵥ I r) (I r)).card : ℝ) / (I r).card) l (𝓝 0)) := by rfl

@[simp]
theorem isFolnerFamily_iff {d : ℕ} {ι : Type*} {l : Filter ι} {I : ι → Finset (Fin d → ℤ)} :
    IsFolnerFamily l I ↔ (∀ᶠ r in l, (I r).Nonempty) ∧ ∀ m : Fin d → ℤ,
      Tendsto (fun r ↦ ((symmDiff (m +ᵥ I r) (I r)).card : ℝ) / (I r).card) l (𝓝 0) := by rfl

/-- Eventual equality along `l` preserves `Matrix.IsFolnerFamily`. -/
theorem IsFolnerFamily.congr {d : ℕ} {ι : Type*} {l : Filter ι}
    {I J : ι → Finset (Fin d → ℤ)} (hI : IsFolnerFamily l I) (hIJ : ∀ᶠ r in l, I r = J r) :
    IsFolnerFamily l J := by
  rw [isFolnerFamily_iff] at hI ⊢
  exact ⟨(hI.1.and hIJ).mono fun r ⟨hn, heq⟩ ↦ heq ▸ hn,
    fun m ↦ (hI.2 m).congr' (hIJ.mono fun r heq ↦ by rw [heq])⟩

private lemma card_symmDiff_vadd_eq_two_mul {d : ℕ} (m : Fin d → ℤ) (s : Finset (Fin d → ℤ)) :
    (symmDiff (m +ᵥ s) s).card = 2 * (s \ (m +ᵥ s)).card := by
  classical
  have hcard : (m +ᵥ s).card = s.card := (Finset.card_bij (fun x _ ↦ m +ᵥ x)
    (fun x hx ↦ Finset.mem_vadd_finset.mpr ⟨x, hx, rfl⟩) (fun _ _ _ _ h ↦ add_left_cancel h)
    fun y hy ↦ by rcases Finset.mem_vadd_finset.mp hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩).symm
  have hunion : (symmDiff (m +ᵥ s) s).card = ((m +ᵥ s) \ s).card + (s \ (m +ᵥ s)).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter (m +ᵥ s) s
  have h2 := Finset.card_sdiff_add_card_inter s (m +ᵥ s)
  rw [Finset.inter_comm] at h1; omega

private lemma tendsto_card_sdiff_vadd_div_of_isFolnerFamily {d : ℕ} {ι : Type*} {l : Filter ι}
    {I : ι → Finset (Fin d → ℤ)} (hI : IsFolnerFamily l I) (m : Fin d → ℤ) :
    Tendsto (fun r ↦ ((I r \ (m +ᵥ I r)).card : ℝ) / (I r).card) l (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun r ↦ div_le_div_of_nonneg_right ?_
    (Nat.cast_nonneg _)) ((isFolnerFamily_iff.mp hI).2 m)
  have hle : (I r \ (m +ᵥ I r)).card ≤ (symmDiff (m +ᵥ I r) (I r)).card := by
    rw [card_symmDiff_vadd_eq_two_mul]; omega
  exact_mod_cast hle

private lemma exists_antilipschitz_basis_sum {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Fin d → E} (hb : LinearIndependent ℝ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ K * ‖∑ j : Fin d, x j • b j‖ := by
  let L : (Fin d → ℝ) →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑ j : Fin d, x j • b j
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_smul, Finset.smul_sum] }
  have hinj : Function.Injective L := fun x y hxy ↦ funext fun j ↦ sub_eq_zero.mp <|
    Fintype.linearIndependent_iff.mp hb (fun i ↦ x i - y i)
      (by simpa [L, sub_smul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hxy) j
  let Lc : (Fin d → ℝ) →L[ℝ] E := ⟨L, L.continuous_of_finiteDimensional⟩
  obtain ⟨K₀, hK₀⟩ := Lc.antilipschitz_of_isEmbedding
    (L.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).isEmbedding
  refine ⟨(K₀ : ℝ) + 1, by positivity, fun x ↦ ?_⟩
  have h1 : ‖x‖ ≤ (K₀ : ℝ) * ‖∑ j : Fin d, x j • b j‖ := by
    simpa [Lc, L] using hK₀.le_mul_dist x 0
  nlinarith [norm_nonneg (∑ j : Fin d, x j • b j)]

private lemma finite_latticeNormBall_set {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : Fin d → E) (hb : LinearIndependent ℝ b) (r : ℝ) :
    ({m : Fin d → ℤ | ‖∑ j : Fin d, (m j : ℝ) • b j‖ < r}).Finite := by
  obtain ⟨K, hK_pos, hK⟩ := exists_antilipschitz_basis_sum hb
  let B : ℕ := ⌈K * max r 0⌉₊
  refine (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)).finite_toSet.subset
    fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq] at hm
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]; intro j
  have hm_le := (mul_le_mul_of_nonneg_left (hm.le.trans (le_max_left r 0)) hK_pos.le).trans
    (Nat.le_ceil (K * max r 0))
  rcases abs_le.mp (show |(m j : ℝ)| ≤ ((B : ℤ) : ℝ) by simpa using
    (norm_le_pi_norm (fun i : Fin d ↦ (m i : ℝ)) j).trans ((hK _).trans hm_le)) with ⟨hl, hu⟩
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

/-- The finite lattice norm ball `{m ∈ ℤ^d | ‖∑ j, m_j b_j‖ < r}` associated with a linearly
independent basis `b : Fin d → E` in a real normed space `E`. -/
def latticeNormBall {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Fin d → E) (hb : LinearIndependent ℝ b) (r : ℝ) : Finset (Fin d → ℤ) :=
  (finite_latticeNormBall_set b hb r).toFinset

@[simp]
theorem mem_latticeNormBall_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Fin d → E} {hb : LinearIndependent ℝ b} {r : ℝ} {m : Fin d → ℤ} :
    m ∈ latticeNormBall b hb r ↔ ‖∑ j : Fin d, (m j : ℝ) • b j‖ < r := by simp [latticeNormBall]

/-- Every lattice norm ball of positive radius contains the origin and is therefore nonempty. -/
theorem latticeNormBall_nonempty_of_pos {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b : Fin d → E} (hb : LinearIndependent ℝ b) {r : ℝ} (hr : 0 < r) :
    (latticeNormBall b hb r).Nonempty := ⟨0, by simp [hr]⟩

private def latticeUnitCube {d : ℕ} (m : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun j : Fin d ↦ Set.Ico (m j : ℝ) ((m j : ℝ) + 1)

private lemma mem_latticeUnitCube_iff_floor {d : ℕ} {m : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ latticeUnitCube m ↔ ∀ j : Fin d, ⌊x j⌋ = m j := by
  simp only [latticeUnitCube, Set.mem_pi, Set.mem_univ, Set.mem_Ico, forall_true_left,
    ← Int.floor_eq_iff]

private lemma volume_biUnion_latticeUnitCube {d : ℕ} (s : Finset (Fin d → ℤ)) :
    volume (⋃ m ∈ s, latticeUnitCube m) = (s.card : ENNReal) := by
  have hdisj : (s : Set (Fin d → ℤ)).PairwiseDisjoint latticeUnitCube := fun m _ n _ hmn ↦
    Set.disjoint_left.mpr fun x hxm hxn ↦ hmn <| funext fun j ↦ by
      rw [← mem_latticeUnitCube_iff_floor.mp hxm j, mem_latticeUnitCube_iff_floor.mp hxn j]
  rw [measure_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico]
  simp [latticeUnitCube, Real.volume_pi_Ico]

private lemma card_latticeNormBall_bounds {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Fin d → E} (hb : LinearIndependent ℝ b) :
    ∃ (B V₁ : ℝ), 0 < B ∧ 0 < V₁ ∧
      (∀ r : ℝ, 0 < r + B → ((latticeNormBall b hb r).card : ℝ) ≤ (r + B) ^ d * V₁) ∧
      (∀ r : ℝ, B < r → (r - B) ^ d * V₁ ≤ ((latticeNormBall b hb r).card : ℝ)) := by
  let B : ℝ := (∑ j : Fin d, ‖b j‖) + 1
  have hB_pos : 0 < B := by positivity
  let U : ℝ → Set (Fin d → ℝ) := fun R ↦ {x : Fin d → ℝ | ‖∑ j : Fin d, x j • b j‖ < R}
  have hU1_pos : 0 < volume (U 1) :=
    (isOpen_lt (continuous_sum_local Finset.univ fun (j : Fin d) _ ↦
      ((continuous_apply j).smul continuous_const)).norm continuous_const).measure_pos
      volume ⟨0, by simp⟩
  have hU1_lt_top : volume (U 1) < ⊤ := by
    obtain ⟨K, hK_pos, hK⟩ := exists_antilipschitz_basis_sum hb
    have hsub : U 1 ⊆ Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (-(K + 1)) (K + 1) := by
      intro x hx j _; simp only [U, Set.mem_ofPred_eq] at hx
      rcases abs_le.mp ((norm_le_pi_norm x j).trans <| (hK x).trans <|
        (mul_le_mul_of_nonneg_left hx.le hK_pos.le).trans_eq (mul_one K)) with ⟨hl, hu⟩
      exact ⟨by linarith, by linarith⟩
    exact (measure_mono (μ := volume) hsub).trans_lt <| by
      rw [Real.volume_pi_Ico]; exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  let V₁ : ℝ := (volume (U 1)).toReal
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos hU1_pos.ne' hU1_lt_top.ne
  have hvol_U {R : ℝ} (hR : 0 < R) : volume (U R) = ENNReal.ofReal (R ^ d * V₁) := by
    have hsm (c : ℝ) (z : Fin d → ℝ) :
        (∑ j : Fin d, (c * z j) • b j) = c • ∑ j : Fin d, z j • b j := by
      simp [mul_smul, Finset.smul_sum]
    have hsmul : U R = R • U 1 := by
      ext x; simp only [U, Set.mem_ofPred_eq, Set.mem_smul_set]
      refine ⟨fun hx ↦ ⟨R⁻¹ • x, ?_, smul_inv_smul₀ hR.ne' x⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, hsm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
        exact (inv_mul_lt_iff₀ hR).mpr (by simpa using hx)
      · subst hxy
        simp only [Pi.smul_apply, smul_eq_mul, hsm, norm_smul, Real.norm_of_nonneg hR.le]
        nlinarith [norm_nonneg (∑ j : Fin d, y j • b j)]
    rw [hsmul, Measure.addHaar_smul_of_nonneg volume hR.le (U 1), Module.finrank_fin_fun ℝ,
      ← ENNReal.ofReal_toReal hU1_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
  have hcube_diff {m : Fin d → ℤ} {x : Fin d → ℝ} (hx : x ∈ latticeUnitCube m) :
      ‖(∑ j : Fin d, x j • b j) - ∑ j : Fin d, (m j : ℝ) • b j‖ < B := by
    rw [show (∑ j : Fin d, x j • b j) - ∑ j : Fin d, (m j : ℝ) • b j =
      ∑ j : Fin d, (x j - (m j : ℝ)) • b j by simp [sub_smul, Finset.sum_sub_distrib]]
    have h1 : ‖∑ j : Fin d, (x j - (m j : ℝ)) • b j‖ ≤ ∑ j : Fin d, ‖b j‖ :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        have hxj := (Set.mem_pi.mp hx) j (Set.mem_univ j)
        have habs : |x j - (m j : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
        simpa using mul_le_mul_of_nonneg_right habs (norm_nonneg (b j))
    linarith
  refine ⟨B, V₁, hB_pos, hV₁_pos, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hle := measure_mono (μ := volume) (s := ⋃ m ∈ latticeNormBall b hb r, latticeUnitCube m)
      (t := U (r + B)) fun x hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨m, hm, hxm⟩
      rw [mem_latticeNormBall_iff] at hm; simp only [U, Set.mem_ofPred_eq]
      have htri := norm_add_le (∑ j : Fin d, (m j : ℝ) • b j)
        ((∑ j : Fin d, x j • b j) - ∑ j : Fin d, (m j : ℝ) • b j)
      rw [add_sub_cancel] at htri; linarith [hcube_diff hxm]
    rw [volume_biUnion_latticeUnitCube, hvol_U hr] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa using hle)
  · have hle := measure_mono (μ := volume) (s := U (r - B))
      (t := ⋃ m ∈ latticeNormBall b hb r, latticeUnitCube m) fun x hx ↦ by
      simp only [U, Set.mem_ofPred_eq] at hx
      let m : Fin d → ℤ := fun j ↦ ⌊x j⌋
      have hxm : x ∈ latticeUnitCube m := mem_latticeUnitCube_iff_floor.mpr fun _ ↦ rfl
      refine Set.mem_iUnion₂.mpr ⟨m, mem_latticeNormBall_iff.mpr ?_, hxm⟩
      have htri := norm_sub_le (∑ j : Fin d, x j • b j)
        ((∑ j : Fin d, x j • b j) - ∑ j : Fin d, (m j : ℝ) • b j)
      rw [sub_sub_cancel] at htri; linarith [hcube_diff hxm]
    rw [volume_biUnion_latticeUnitCube, hvol_U (sub_pos.mpr hr),
      ← ENNReal.ofReal_natCast (latticeNormBall b hb r).card] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hle

/-- In positive dimension `d > 0`, the cardinality of `latticeNormBall b hb r` diverges to `+∞`
as `r → +∞`. -/
theorem tendsto_card_latticeNormBall_atTop {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Fin d → E}
    (hd : 0 < d) (hb : LinearIndependent ℝ b) :
    Tendsto (fun r : ℝ ↦ (latticeNormBall b hb r).card) atTop atTop := by
  obtain ⟨B, V₁, _, hV₁_pos, _, hlow⟩ := card_latticeNormBall_bounds hb
  exact tendsto_natCast_atTop_iff.mp <| tendsto_atTop_mono' atTop
    ((eventually_gt_atTop B).mono hlow) <|
    ((tendsto_pow_atTop hd.ne').comp (tendsto_id.atTop_add tendsto_const_nhds)).atTop_mul_const
      hV₁_pos

/-- For `d > 0` and any linearly independent basis `b : Fin d → E` in a real normed space, the
lattice norm balls `latticeNormBall b hb r` form a Følner family on `ℤ^d` as `r → +∞`. -/
theorem isFolnerFamily_latticeNormBall {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Fin d → E}
    (hd : 0 < d) (hb : LinearIndependent ℝ b) :
    IsFolnerFamily atTop (latticeNormBall b hb) := by
  rw [isFolnerFamily_iff]
  refine ⟨(eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ latticeNormBall_nonempty_of_pos hb hr,
    fun m ↦ ?_⟩
  obtain ⟨B, V₁, hB_pos, _, hup, hlow⟩ := card_latticeNormBall_bounds hb
  let δ : ℝ := ‖∑ j : Fin d, (m j : ℝ) • b j‖
  have hδ_nonneg : 0 ≤ δ := norm_nonneg _
  have hsdiff_le (r : ℝ) :
      ((latticeNormBall b hb r \ (m +ᵥ latticeNormBall b hb r)).card : ℝ) ≤
        (latticeNormBall b hb r).card - (latticeNormBall b hb (r - δ)).card := by
    have hsub_ball : latticeNormBall b hb (r - δ) ⊆ latticeNormBall b hb r := fun n hn ↦ by
      rw [mem_latticeNormBall_iff] at hn ⊢; linarith
    have hsub_sdiff : latticeNormBall b hb r \ (m +ᵥ latticeNormBall b hb r) ⊆
        latticeNormBall b hb r \ latticeNormBall b hb (r - δ) := fun n hn ↦ by
      rw [Finset.mem_sdiff] at hn ⊢
      refine ⟨hn.1, fun hn_in ↦ hn.2 (Finset.mem_vadd_finset.mpr ⟨n - m, ?_, add_sub_cancel m n⟩)⟩
      rw [mem_latticeNormBall_iff] at hn_in ⊢
      rw [show (∑ j : Fin d, ((n - m) j : ℝ) • b j) =
        (∑ j : Fin d, (n j : ℝ) • b j) - ∑ j : Fin d, (m j : ℝ) • b j by
          simp [sub_smul, Finset.sum_sub_distrib]]
      linarith [norm_sub_le (∑ j : Fin d, (n j : ℝ) • b j) (∑ j : Fin d, (m j : ℝ) • b j)]
    rw [← Nat.cast_sub (Finset.card_le_card hsub_ball)]
    exact_mod_cast (Finset.card_le_card hsub_sdiff).trans_eq
      (Finset.card_sdiff_of_subset hsub_ball)
  have hupper_ev : ∀ᶠ r : ℝ in atTop,
      ((symmDiff (m +ᵥ latticeNormBall b hb r) (latticeNormBall b hb r)).card : ℝ) /
        (latticeNormBall b hb r).card ≤ 2 * (1 - ((r - δ - B) / (r + B)) ^ d) := by
    filter_upwards [eventually_gt_atTop (B + δ), (tendsto_card_latticeNormBall_atTop hd hb
      ).eventually (eventually_gt_atTop 0)] with r hr hpos
    have hr_pos : 0 < r + B := by linarith
    have hc_pos : (0 : ℝ) < (latticeNormBall b hb r).card := by exact_mod_cast hpos
    have hratio : ((r - δ - B) / (r + B)) ^ d ≤
        ((latticeNormBall b hb (r - δ)).card : ℝ) / (latticeNormBall b hb r).card := by
      rw [div_pow, le_div_iff₀ hc_pos]
      have h1 := mul_le_mul_of_nonneg_left (hup r hr_pos)
        (div_nonneg (pow_nonneg (by linarith : 0 ≤ r - δ - B) d) (pow_nonneg hr_pos.le d))
      have h2 : (r - δ - B) ^ d / (r + B) ^ d * ((r + B) ^ d * V₁) = (r - δ - B) ^ d * V₁ := by
        have := pow_ne_zero d hr_pos.ne'; field_simp
      linarith [hlow (r - δ) (by linarith)]
    rw [card_symmDiff_vadd_eq_two_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    linarith [(div_le_div_of_nonneg_right (hsdiff_le r) hc_pos.le).trans_eq
      (by rw [sub_div, div_self hc_pos.ne'])]
  have hrew : (fun r : ℝ ↦ 1 - (δ + 2 * B) / (r + B)) =ᶠ[atTop]
      fun r : ℝ ↦ (r - δ - B) / (r + B) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have : r + B ≠ 0 := by linarith
    field_simp; ring
  have hquot : Tendsto (fun r : ℝ ↦ (r - δ - B) / (r + B)) atTop (𝓝 1) :=
    Tendsto.congr' hrew <| by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
  have htend_rhs : Tendsto (fun r : ℝ ↦ 2 * (1 - ((r - δ - B) / (r + B)) ^ d)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hquot.pow d))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun _ ↦ by positivity) hupper_ev

/-- The Euclidean lattice ball `{m ∈ ℤ^d | ‖m‖_2 < r}` in `ℤ^d`. -/
def euclideanLatticeBall (d : ℕ) (r : ℝ) : Finset (Fin d → ℤ) :=
  latticeNormBall (⇑(EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent r

@[simp]
theorem mem_euclideanLatticeBall_iff {d : ℕ} {r : ℝ} {m : Fin d → ℤ} :
    m ∈ euclideanLatticeBall d r ↔
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (m i : ℝ))‖ < r := by
  rw [euclideanLatticeBall, mem_latticeNormBall_iff, show
    (∑ j : Fin d, (m j : ℝ) • (EuclideanSpace.basisFun (Fin d) ℝ).toBasis j) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (m i : ℝ)) from
    WithLp.ofLp_injective 2 (funext fun i ↦ by
      simp [EuclideanSpace.basisFun_apply, Pi.single_apply])]

/-- For `0 ≤ r`, `m ∈ euclideanLatticeBall d r ↔ ∑ i, (m i : ℝ) ^ 2 < r ^ 2`. -/
theorem mem_euclideanLatticeBall_iff_sum_sq_lt {d : ℕ} {r : ℝ} (hr : 0 ≤ r) {m : Fin d → ℤ} :
    m ∈ euclideanLatticeBall d r ↔ ∑ i : Fin d, (m i : ℝ) ^ 2 < r ^ 2 := by
  rw [mem_euclideanLatticeBall_iff, ← sq_lt_sq₀ (norm_nonneg _) hr, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]; rfl

/-- For `d > 0`, Euclidean lattice balls form a Følner family on `ℤ^d` as `r → +∞`. -/
theorem isFolnerFamily_euclideanBall {d : ℕ} (hd : 0 < d) :
    IsFolnerFamily atTop (euclideanLatticeBall d) :=
  isFolnerFamily_latticeNormBall hd (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent

end FolnerFamilies

/-! ### 2. Asymptotic Bloch Action Along Følner Families -/

section BlochConvergence

variable {d N : ℕ}

private def blochResidual (I : Finset (Fin d → ℤ)) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) (Ψ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) :
    EuclideanSpace ℂ (I × Fin N) :=
  (blockToeplitzMatrix Ψ I).toEuclideanLin (blochVector I α u) -
    blochVector I α ((Ψ α).toEuclideanLin u)

private lemma blochResidual_zero (I : Finset (Fin d → ℤ)) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) : blochResidual I α u 0 = 0 :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp only [blochResidual, blockToeplitzMatrix_zero,
    ContinuousMap.zero_apply, PiLp.sub_apply, PiLp.zero_apply, toLpLin_apply, Matrix.zero_mulVec,
    Pi.zero_apply, blochVector_ofLp_apply, mul_zero, sub_self]

private lemma blochResidual_add (I : Finset (Fin d → ℤ)) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) (Ψ₁ Ψ₂ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) :
    blochResidual I α u (Ψ₁ + Ψ₂) = blochResidual I α u Ψ₁ + blochResidual I α u Ψ₂ := by
  apply WithLp.ofLp_injective 2; ext p; simp only [blochResidual, blockToeplitzMatrix_add,
    ContinuousMap.add_apply, PiLp.sub_apply, PiLp.add_apply, toLpLin_apply, Matrix.add_mulVec,
    Pi.add_apply, blochVector_ofLp_apply]; ring

private lemma blochResidual_smul (I : Finset (Fin d → ℤ)) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) (c : ℂ)
    (Ψ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) :
    blochResidual I α u (c • Ψ) = c • blochResidual I α u Ψ := by
  apply WithLp.ofLp_injective 2; ext p; simp only [blochResidual, blockToeplitzMatrix_smul,
    ContinuousMap.smul_apply, PiLp.sub_apply, PiLp.smul_apply, toLpLin_apply, Matrix.smul_mulVec,
    Pi.smul_apply, blochVector_ofLp_apply, smul_eq_mul]; ring

private lemma norm_mFourier_local (k : Fin d → ℤ) (α : UnitAddTorus (Fin d)) :
    ‖mFourier k α‖ = 1 := by
  have hmul : conj (mFourier k α) * mFourier k α = 1 := by
    rw [← mFourier_neg, ← mFourier_add, neg_add_cancel, mFourier_zero, ContinuousMap.one_apply]
  have hsq : ‖mFourier k α‖ ^ 2 = 1 := by
    have hre := congr_arg Complex.re hmul
    rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K] at hre; norm_cast at hre
  nlinarith [norm_nonneg (mFourier k α)]

private lemma norm_blochResidual_le (I : Finset (Fin d → ℤ)) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) (Ψ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    {ε : ℝ} (hε : 0 ≤ ε) (hΨ : ∀ β, ‖Ψ β‖ ≤ ε) : ‖blochResidual I α u Ψ‖ ≤ 2 * ε * ‖u‖ := by
  have h1 : ‖(blockToeplitzMatrix Ψ I).toEuclideanLin (blochVector I α u)‖ ≤ ε * ‖u‖ :=
    ((blockToeplitzMatrix Ψ I).l2_opNorm_mulVec _).trans
      (mul_le_mul (l2_opNorm_blockToeplitzMatrix_le I hε hΨ) (norm_blochVector_le I α u)
        (norm_nonneg _) hε)
  have h2 : ‖blochVector I α ((Ψ α).toEuclideanLin u)‖ ≤ ε * ‖u‖ :=
    (norm_blochVector_le I α _).trans
      (((Ψ α).l2_opNorm_mulVec u).trans (mul_le_mul_of_nonneg_right (hΨ α) (norm_nonneg u)))
  rw [blochResidual]
  linarith [norm_sub_le ((blockToeplitzMatrix Ψ I).toEuclideanLin (blochVector I α u))
    (blochVector I α ((Ψ α).toEuclideanLin u))]

private lemma blochResidual_fourierMonomialSymbol_norm_sq_le
    {I : Finset (Fin d → ℤ)} (hI : I.Nonempty) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) (h : Fin d → ℤ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖blochResidual I α u (fourierMonomialSymbol h A)‖ ^ 2 ≤
      (((I \ (h +ᵥ I)).card : ℝ) / I.card) * (‖A‖ * ‖u‖) ^ 2 := by
  classical
  have hc_pos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  let g : (Fin d → ℤ) → ℝ := fun x ↦
    if x ∈ I \ (h +ᵥ I) then (I.card : ℝ)⁻¹ * (‖A‖ * ‖u‖) ^ 2 else 0
  have hrow (m : I) : ∑ i : Fin N,
      ‖(blochResidual I α u (fourierMonomialSymbol h A)).ofLp (m, i)‖ ^ 2 ≤ g m.1 := by
    by_cases hm_in : m.1 ∈ h +ᵥ I
    · simp only [g, show m.1 ∉ I \ (h +ᵥ I) from fun hs ↦ (Finset.mem_sdiff.mp hs).2 hm_in,
        ↓reduceIte]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).le
      rcases Finset.mem_vadd_finset.mp hm_in with ⟨n₀, hn₀, hsum⟩
      have hn₀_eq : n₀ = m.1 - h := eq_sub_of_add_eq' hsum
      let n_sub : I := ⟨n₀, hn₀⟩
      have hlhs : ((blockToeplitzMatrix (fourierMonomialSymbol h A) I).toEuclideanLin
          (blochVector I α u)).ofLp (m, i) = (Real.sqrt I.card : ℂ)⁻¹ * mFourier (-m.1) α *
            ∑ j : Fin N, (mFourier h α * A i j) * u.ofLp j := by
        simp only [toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single n_sub]
        · simp only [blockToeplitzMatrix_fourierMonomialSymbol_apply, n_sub, hn₀_eq,
            sub_sub_cancel, ↓reduceIte, blochVector_ofLp_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show -(m.1 - h) = -m.1 + h by abel, mFourier_add]; ring
        · intro n _ hne; refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hdiff : m.1 - n.1 ≠ h := fun heq ↦ hne <| Subtype.ext <| by
            change n.1 = n₀; rw [hn₀_eq, ← heq]; abel
          simp only [blockToeplitzMatrix_fourierMonomialSymbol_apply, hdiff, ↓reduceIte, zero_mul]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      have hrhs : (blochVector I α
          (((fourierMonomialSymbol h A) α).toEuclideanLin u)).ofLp (m, i) =
          (Real.sqrt I.card : ℂ)⁻¹ * mFourier (-m.1) α *
            ∑ j : Fin N, (mFourier h α * A i j) * u.ofLp j := by
        rw [blochVector_ofLp_apply]; congr 1
        simp only [fourierMonomialSymbol_apply, toLpLin_apply, mulVec, dotProduct,
          Matrix.smul_apply, smul_eq_mul]
      rw [blochResidual, PiLp.sub_apply, hlhs, hrhs, sub_self, norm_zero, sq, mul_zero]
    · simp only [g, Finset.mem_sdiff.mpr ⟨m.2, hm_in⟩, ↓reduceIte]
      have hlhs_zero (i : Fin N) :
          ((blockToeplitzMatrix (fourierMonomialSymbol h A) I).toEuclideanLin
            (blochVector I α u)).ofLp (m, i) = 0 := by
        simp only [toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hdiff : m.1 - n.1 ≠ h := fun heq ↦ hm_in <| Finset.mem_vadd_finset.mpr
          ⟨n.1, n.2, by change h + n.1 = m.1; rw [← heq]; abel⟩
        simp only [blockToeplitzMatrix_fourierMonomialSymbol_apply, hdiff, ↓reduceIte, zero_mul]
      have hterm (i : Fin N) :
          ‖(blochResidual I α u (fourierMonomialSymbol h A)).ofLp (m, i)‖ ^ 2 =
            (I.card : ℝ)⁻¹ * ‖(((fourierMonomialSymbol h A) α).toEuclideanLin u).ofLp i‖ ^ 2 := by
        rw [blochResidual, PiLp.sub_apply, hlhs_zero i, zero_sub, norm_neg,
          blochVector_ofLp_apply, norm_mul, norm_mul, norm_mFourier_local, mul_one, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
          Real.sq_sqrt hc_pos.le]
      simp_rw [hterm, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]; gcongr
      exact (((fourierMonomialSymbol h A) α).l2_opNorm_mulVec u).trans_eq
        (by rw [fourierMonomialSymbol_apply, norm_smul, norm_mFourier_local, one_mul])
  refine (Finset.sum_le_sum fun m _ ↦ hrow m).trans_eq <| (Finset.sum_coe_sort I g).trans ?_
  dsimp only [g]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.sum_const, nsmul_eq_mul]; ring

private lemma tendsto_blochResidual_monomial {ι : Type*} {l : Filter ι}
    {I : ι → Finset (Fin d → ℤ)} (hI : IsFolnerFamily l I) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) (h : Fin d → ℤ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Tendsto (fun r ↦ ‖blochResidual (I r) α u (fourierMonomialSymbol h A)‖) l (𝓝 0) := by
  have hrhs : Tendsto (fun r ↦
      (((I r \ (h +ᵥ I r)).card : ℝ) / (I r).card) * (‖A‖ * ‖u‖) ^ 2) l (𝓝 0) := by
    simpa using (tendsto_card_sdiff_vadd_div_of_isFolnerFamily hI h).mul_const ((‖A‖ * ‖u‖) ^ 2)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hI.1.mono fun r hr ↦ blochResidual_fourierMonomialSymbol_norm_sq_le hr α u h A))

/-- **Bloch residual convergence**: along any Følner family `I` on `ℤ^d`, the action of
`blockToeplitzMatrix Φ (I r)` on `blochVector (I r) α u` converges in Euclidean norm to
`blochVector (I r) α ((Φ α).toEuclideanLin u)`. -/
theorem tendsto_blochVector_mul_sub {ι : Type*} {l : Filter ι}
    (Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    {I : ι → Finset (Fin d → ℤ)} (hI : IsFolnerFamily l I)
    (α : UnitAddTorus (Fin d)) (u : EuclideanSpace ℂ (Fin N)) :
    Tendsto (fun r ↦ ‖(blockToeplitzMatrix Φ (I r)).toEuclideanLin (blochVector (I r) α u) -
      blochVector (I r) α ((Φ α).toEuclideanLin u)‖) l (𝓝 0) := by
  change Tendsto (fun r ↦ ‖blochResidual (I r) α u Φ‖) l (𝓝 0)
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε / (4 * (‖u‖ + 1)); have hδ_pos : 0 < δ := by positivity
  obtain ⟨Ψ, hΨ_mem, hΨ_bd⟩ := exists_mem_span_fourierMonomialSymbol_norm_sub_le Φ hδ_pos
  have hΨ_tend : Tendsto (fun r ↦ ‖blochResidual (I r) α u Ψ‖) l (𝓝 0) :=
    tendsto_seminorm_span (fun _ x ↦ ‖x‖) (fun _ ↦ norm_nonneg) (fun _ ↦ norm_zero)
      (fun _ ↦ norm_add_le) (fun _ ↦ norm_smul) (fun Θ r ↦ blochResidual (I r) α u Θ)
      (fun r ↦ blochResidual_zero (I r) α u) (fun a b r ↦ blochResidual_add (I r) α u a b)
      (fun c a r ↦ blochResidual_smul (I r) α u c a) hΨ_mem
      (fun _ ⟨h, A, heq⟩ ↦ heq ▸ tendsto_blochResidual_monomial hI α u h A)
  let Δ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ) :=
    ⟨fun β ↦ Φ β - Ψ β, Φ.continuous.sub Ψ.continuous⟩
  have hΦ_eq : Δ + Ψ = Φ := by ext β i j; simp [Δ]
  filter_upwards [(Metric.tendsto_nhds.mp hΨ_tend) (ε / 2) (by positivity)] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hr ⊢
  have hrem := norm_blochResidual_le (I r) α u Δ hδ_pos.le hΨ_bd
  have hrem_lt : 2 * δ * ‖u‖ < ε / 2 := by
    have : 2 * ‖u‖ < 2 * (‖u‖ + 1) := by linarith
    calc 2 * (ε / (4 * (‖u‖ + 1))) * ‖u‖ = ε * (2 * ‖u‖) / (4 * (‖u‖ + 1)) := by ring
      _ < ε * (2 * (‖u‖ + 1)) / (4 * (‖u‖ + 1)) := by gcongr
      _ = ε / 2 := by field_simp; ring
  have htri : ‖blochResidual (I r) α u Φ‖ ≤
      ‖blochResidual (I r) α u Δ‖ + ‖blochResidual (I r) α u Ψ‖ := by
    rw [← hΦ_eq, blochResidual_add]; exact norm_add_le _ _
  linarith

/-- **Bloch Rayleigh-quotient convergence**: along any Følner family `I`, the quadratic form of
`blockToeplitzMatrix Φ (I r)` on `blochVector (I r) α u` converges to
`⟪u, (Φ α).toEuclideanLin u⟫_ℂ`. -/
theorem tendsto_inner_blochVector_blockToeplitzMatrix {ι : Type*} {l : Filter ι}
    (Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    {I : ι → Finset (Fin d → ℤ)} (hI : IsFolnerFamily l I)
    (α : UnitAddTorus (Fin d)) (u : EuclideanSpace ℂ (Fin N)) :
    Tendsto (fun r ↦ ⟪blochVector (I r) α u,
      (blockToeplitzMatrix Φ (I r)).toEuclideanLin (blochVector (I r) α u)⟫_ℂ) l
      (𝓝 ⟪u, (Φ α).toEuclideanLin u⟫_ℂ) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hres := (tendsto_blochVector_mul_sub Φ hI α u).const_mul ‖u‖; rw [mul_zero] at hres
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hres
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (hI.1.mono fun r hr ↦ ?_)
  rw [← inner_blochVector hr α u ((Φ α).toEuclideanLin u), ← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_blochVector hr])

end BlochConvergence

/-! ### 3. Asymptotic Multiplicativity and Multivariate Block-Szegő Distribution -/

section BlockSzego

variable {d N : ℕ}

private lemma sum_row_norm_sq_le_l2_opNorm_sq {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (p : m) : ∑ q : m, ‖M p q‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  rw [show ∑ q : m, ‖M p q‖ ^ 2 =
      ‖(EuclideanSpace.equiv m ℂ).symm (Mᴴ *ᵥ PiLp.single 2 p (1 : ℂ))‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [Matrix.mulVec_single, conjTranspose_apply],
    ← l2_opNorm_conjTranspose M]
  simpa only [PiLp.norm_single, norm_one, mul_one] using
    pow_le_pow_left₀ (norm_nonneg _) (Mᴴ.l2_opNorm_mulVec (PiLp.single 2 p (1 : ℂ))) 2

private lemma tendsto_frob_monomial_mul {ι : Type*} {l : Filter ι}
    {I : ι → Finset (Fin d → ℤ)} (hI : IsFolnerFamily l I)
    (h₁ h₂ : Fin d → ℤ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    Tendsto (fun r ↦ normalizedFrobeniusNorm
      (blockToeplitzMatrix (fourierMonomialSymbol h₁ A) (I r) *
          blockToeplitzMatrix (fourierMonomialSymbol h₂ B) (I r) -
        blockToeplitzMatrix (fourierMonomialSymbol h₁ A * fourierMonomialSymbol h₂ B) (I r)))
      l (𝓝 0) := by
  let Φ₁ := fourierMonomialSymbol h₁ A; let Φ₂ := fourierMonomialSymbol h₂ B
  have hΦ₁_bd (α) : ‖Φ₁ α‖ ≤ ‖A‖ := by
    simp [Φ₁, fourierMonomialSymbol_apply, norm_smul, norm_mFourier_local]
  have hΦ₂_bd (α) : ‖Φ₂ α‖ ≤ ‖B‖ := by
    simp [Φ₂, fourierMonomialSymbol_apply, norm_smul, norm_mFourier_local]
  let K : ℝ := ‖A‖ * ‖B‖
  have hop₁ (r : ι) : ‖blockToeplitzMatrix Φ₁ (I r) * blockToeplitzMatrix Φ₂ (I r)‖ ≤ K :=
    (l2_opNorm_mul _ _).trans <| mul_le_mul
      (l2_opNorm_blockToeplitzMatrix_le (I r) (norm_nonneg A) hΦ₁_bd)
      (l2_opNorm_blockToeplitzMatrix_le (I r) (norm_nonneg B) hΦ₂_bd) (norm_nonneg _)
      (norm_nonneg A)
  have hop₂ (r : ι) : ‖blockToeplitzMatrix (Φ₁ * Φ₂) (I r)‖ ≤ K :=
    l2_opNorm_blockToeplitzMatrix_le (I r) (by positivity) fun α ↦ (l2_opNorm_mul (Φ₁ α)
      (Φ₂ α)).trans (mul_le_mul (hΦ₁_bd α) (hΦ₂_bd α) (norm_nonneg _) (norm_nonneg A))
  let D : (r : ι) → Matrix (I r × Fin N) (I r × Fin N) ℂ := fun r ↦
    blockToeplitzMatrix Φ₁ (I r) * blockToeplitzMatrix Φ₂ (I r) -
      blockToeplitzMatrix (Φ₁ * Φ₂) (I r)
  have hsq_tend : Tendsto (fun r ↦ normalizedFrobeniusNorm (D r) ^ 2) l (𝓝 0) := by
    have hrhs : Tendsto (fun r ↦
        (((I r \ (h₁ +ᵥ I r)).card : ℝ) / (I r).card) * (2 * K) ^ 2) l (𝓝 0) := by
      simpa using (tendsto_card_sdiff_vadd_div_of_isFolnerFamily hI h₁).mul_const ((2 * K) ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (hI.1.mono fun r hr ↦ ?_)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [show normalizedFrobeniusNorm (D r) ^ 2 = 0 by rw [normalizedFrobeniusNorm_sq_eq]; simp]
      positivity
    · classical
      have hD_op : ‖D r‖ ≤ 2 * K := by
        linarith [norm_sub_le (blockToeplitzMatrix Φ₁ (I r) * blockToeplitzMatrix Φ₂ (I r))
          (blockToeplitzMatrix (Φ₁ * Φ₂) (I r)), hop₁ r, hop₂ r]
      have hrow_zero {m : I r} (hm : m.1 ∈ h₁ +ᵥ I r) (i : Fin N) (q : I r × Fin N) :
          D r (m, i) q = 0 := by
        rcases Finset.mem_vadd_finset.mp hm with ⟨l₀, hl₀, hsum⟩
        have hl₀_eq : l₀ = m.1 - h₁ := eq_sub_of_add_eq' hsum
        let l_sub : I r := ⟨l₀, hl₀⟩
        have hmul_eq : (blockToeplitzMatrix Φ₁ (I r) * blockToeplitzMatrix Φ₂ (I r)) (m, i) q =
            if m.1 - q.1.1 = h₁ + h₂ then (A * B) i q.2 else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l_sub]
          · simp only [Φ₁, Φ₂, blockToeplitzMatrix_fourierMonomialSymbol_apply, l_sub, hl₀_eq,
              sub_sub_cancel, ↓reduceIte]
            by_cases hmq : m.1 - q.1.1 = h₁ + h₂
            · simp [hmq, show m.1 - h₁ - q.1.1 = h₂ by rw [sub_right_comm, hmq]; abel,
                Matrix.mul_apply]
            · simp [hmq, show m.1 - h₁ - q.1.1 ≠ h₂ from fun heq ↦ hmq <| by rw [← heq]; abel]
          · intro l _ hne; refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hdiff : m.1 - l.1 ≠ h₁ := fun heq ↦ hne <| Subtype.ext <| by
              change l.1 = l₀; rw [hl₀_eq, ← heq]; abel
            simp only [Φ₁, blockToeplitzMatrix_fourierMonomialSymbol_apply, hdiff, ↓reduceIte,
              zero_mul]
          · intro hl; exact (hl (Finset.mem_univ _)).elim
        dsimp only [D]; rw [Matrix.sub_apply, hmul_eq]
        simp only [Φ₁, Φ₂, fourierMonomialSymbol_mul,
          blockToeplitzMatrix_fourierMonomialSymbol_apply, sub_self]
      rw [normalizedFrobeniusNorm_sq_eq, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
        Nat.cast_mul, Fintype.sum_prod_type]
      let g : (Fin d → ℤ) → ℝ := fun x ↦
        if x ∈ I r \ (h₁ +ᵥ I r) then (N : ℝ) * (2 * K) ^ 2 else 0
      have hm_le (m : I r) : ∑ i : Fin N, ∑ q : I r × Fin N, ‖D r (m, i) q‖ ^ 2 ≤ g m.1 := by
        by_cases hm_in : m.1 ∈ h₁ +ᵥ I r
        · have hz : ∑ i : Fin N, ∑ q : I r × Fin N, ‖D r (m, i) q‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hrow_zero hm_in]
          simp only [g, show m.1 ∉ I r \ (h₁ +ᵥ I r) from
            fun hs ↦ (Finset.mem_sdiff.mp hs).2 hm_in, ↓reduceIte, hz, le_rfl]
        · simp only [g, Finset.mem_sdiff.mpr ⟨m.2, hm_in⟩, ↓reduceIte]
          exact (Finset.sum_le_sum fun i _ ↦ (sum_row_norm_sq_le_l2_opNorm_sq (D r) (m, i)).trans
            (pow_le_pow_left₀ (norm_nonneg _) hD_op 2)).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hc_pos : (0 : ℝ) < (I r).card := by exact_mod_cast hr.card_pos
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hm_le m)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_coe_sort (I r) g]; dsimp only [g]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.sum_const, nsmul_eq_mul]; field_simp
  simpa [Function.comp_def, D, Real.sqrt_sq (normalizedFrobeniusNorm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend

/-- **Szegő–Tyrtyshnikov asymptotic multiplicativity**: along any Følner family `I` on `ℤ^d`,
`blockToeplitzMatrix Φ (I r) * blockToeplitzMatrix Ψ (I r)` is asymptotically equivalent to
`blockToeplitzMatrix (Φ * Ψ) (I r)`. -/
theorem isAsymptoticallyEquivalent_blockToeplitzMatrix_mul {ι : Type*} {l : Filter ι}
    (Φ Ψ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    {I : ι → Finset (Fin d → ℤ)} (hI : IsFolnerFamily l I) :
    IsAsymptoticallyEquivalent l
      (fun r ↦ blockToeplitzMatrix Φ (I r) * blockToeplitzMatrix Ψ (I r))
      (fun r ↦ blockToeplitzMatrix (Φ * Ψ) (I r)) := by
  let S : Set C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ) :=
    {Θ | ∃ (h : Fin d → ℤ) (A : Matrix (Fin N) (Fin N) ℂ), Θ = fourierMonomialSymbol h A}
  let mulRes (A B : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) (r : ι) :=
    blockToeplitzMatrix A (I r) * blockToeplitzMatrix B (I r) - blockToeplitzMatrix (A * B) (I r)
  let hfrob := tendsto_seminorm_span (V := C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    (l := l) (W := fun r ↦ Matrix (I r × Fin N) (I r × Fin N) ℂ)
    (fun _ ↦ normalizedFrobeniusNorm) (fun _ ↦ normalizedFrobeniusNorm_nonneg)
    (fun _ ↦ normalizedFrobeniusNorm_zero) (fun _ ↦ normalizedFrobeniusNorm_add_le)
    (fun _ ↦ normalizedFrobeniusNorm_smul)
  have hspan_both {Φ₀ Ψ₀ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)}
      (hΦ₀ : Φ₀ ∈ Submodule.span ℂ S) (hΨ₀ : Ψ₀ ∈ Submodule.span ℂ S) :
      Tendsto (fun r ↦ normalizedFrobeniusNorm (mulRes Φ₀ Ψ₀ r)) l (𝓝 0) :=
    hfrob (fun B ↦ mulRes Φ₀ B) (fun _ ↦ by simp [mulRes])
      (fun _ _ _ ↦ by simp only [mulRes, blockToeplitzMatrix_add, mul_add]; abel)
      (fun _ _ _ ↦ by simp [mulRes, blockToeplitzMatrix_smul, smul_sub]) hΨ₀
      (fun _ ⟨h₂, B, heq⟩ ↦ heq ▸ hfrob (fun A ↦ mulRes A (fourierMonomialSymbol h₂ B))
        (fun _ ↦ by simp [mulRes])
        (fun _ _ _ ↦ by simp only [mulRes, blockToeplitzMatrix_add, add_mul]; abel)
        (fun _ _ _ ↦ by simp [mulRes, blockToeplitzMatrix_smul, smul_sub]) hΦ₀
        (fun _ ⟨h₁, A, heq₁⟩ ↦ heq₁ ▸ tendsto_frob_monomial_mul hI h₁ h₂ A B))
  let K₁ : ℝ := ‖Φ‖; let K₂ : ℝ := ‖Ψ‖
  have hK₁0 : 0 ≤ K₁ := norm_nonneg Φ; have hK₂0 : 0 ≤ K₂ := norm_nonneg Ψ
  have hK₁ := ContinuousMap.norm_coe_le_norm Φ; have hK₂ := ContinuousMap.norm_coe_le_norm Ψ
  have hop_mul (r : ι) (A B : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) {a b : ℝ}
      (ha0 : 0 ≤ a) (ha : ∀ α, ‖A α‖ ≤ a) (hb0 : 0 ≤ b) (hb : ∀ α, ‖B α‖ ≤ b) :
      ‖blockToeplitzMatrix A (I r) * blockToeplitzMatrix B (I r)‖ ≤ a * b :=
    (l2_opNorm_mul _ _).trans <| mul_le_mul (l2_opNorm_blockToeplitzMatrix_le (I r) ha0 ha)
      (l2_opNorm_blockToeplitzMatrix_le (I r) hb0 hb) (norm_nonneg _) ha0
  rw [isAsymptoticallyEquivalent_iff]
  refine ⟨⟨K₁ * K₂, Eventually.of_forall fun r ↦ ⟨hop_mul r Φ Ψ hK₁0 hK₁ hK₂0 hK₂,
    l2_opNorm_blockToeplitzMatrix_le (I r) (mul_nonneg hK₁0 hK₂0) fun α ↦
      (l2_opNorm_mul (Φ α) (Ψ α)).trans (mul_le_mul (hK₁ α) (hK₂ α) (norm_nonneg _) hK₁0)⟩⟩, ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := K₁ + K₂ + 2; have hM_pos : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (4 * M)); have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨Φ₀, hΦ₀_mem, hΦ₀_bd⟩ := exists_mem_span_fourierMonomialSymbol_norm_sub_le Φ hδ_pos
  obtain ⟨Ψ₀, hΨ₀_mem, hΨ₀_bd⟩ := exists_mem_span_fourierMonomialSymbol_norm_sub_le Ψ hδ_pos
  have hΨ₀_op (α) : ‖Ψ₀ α‖ ≤ K₂ + 1 := by
    have htri := norm_sub_le (Ψ α) (Ψ α - Ψ₀ α)
    rw [sub_sub_cancel] at htri; linarith [hK₂ α, hΨ₀_bd α, min_le_left 1 (ε / (4 * M))]
  filter_upwards [(Metric.tendsto_nhds.mp (hspan_both hΦ₀_mem hΨ₀_mem))
    (ε / 2) (by positivity)] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (normalizedFrobeniusNorm_nonneg _)] at hr ⊢
  have hsub_bt (A B : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) :
      blockToeplitzMatrix (A - B) (I r) =
        blockToeplitzMatrix A (I r) - blockToeplitzMatrix B (I r) := by
    rw [sub_eq_add_neg, blockToeplitzMatrix_add, show (-B) = (-1 : ℂ) • B by ext α i j; simp,
      blockToeplitzMatrix_smul, neg_one_smul, ← sub_eq_add_neg]
  let E₁ := blockToeplitzMatrix Φ (I r) * blockToeplitzMatrix (Ψ - Ψ₀) (I r) +
    blockToeplitzMatrix (Φ - Φ₀) (I r) * blockToeplitzMatrix Ψ₀ (I r)
  let E₂ := blockToeplitzMatrix (-((Φ - Φ₀) * Ψ₀ + Φ * (Ψ - Ψ₀))) (I r)
  have hdecomp : mulRes Φ Ψ r = E₁ + mulRes Φ₀ Ψ₀ r + E₂ := by
    have hlin : blockToeplitzMatrix (Φ₀ * Ψ₀) (I r) - E₂ = blockToeplitzMatrix (Φ * Ψ) (I r) := by
      dsimp only [E₂]; rw [← hsub_bt]; congr 1; ext α i j
      simp [ContinuousMap.mul_apply, Matrix.sub_mul, Matrix.mul_sub]
    dsimp only [mulRes, E₁]; rw [hsub_bt Φ Φ₀, hsub_bt Ψ Ψ₀, ← hlin, mul_sub, sub_mul]; abel
  have h1 : normalizedFrobeniusNorm E₁ ≤ δ * M :=
    (normalizedFrobeniusNorm_le_l2_opNorm _).trans <| (norm_add_le _ _).trans <| by
      nlinarith [hop_mul r Φ (Ψ - Ψ₀) hK₁0 hK₁ hδ_pos.le hΨ₀_bd,
        hop_mul r (Φ - Φ₀) Ψ₀ hδ_pos.le hΦ₀_bd (by positivity) hΨ₀_op, hδ_pos]
  have h2 : normalizedFrobeniusNorm E₂ ≤ δ * M :=
    (normalizedFrobeniusNorm_le_l2_opNorm _).trans <|
      l2_opNorm_blockToeplitzMatrix_le (I r) (by positivity) fun α ↦ by
        simp only [ContinuousMap.neg_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
          ContinuousMap.sub_apply, norm_neg]
        linarith [(l2_opNorm_mul (Φ α - Φ₀ α) (Ψ₀ α)).trans
          (mul_le_mul (hΦ₀_bd α) (hΨ₀_op α) (norm_nonneg _) hδ_pos.le),
          (l2_opNorm_mul (Φ α) (Ψ α - Ψ₀ α)).trans
          (mul_le_mul (hK₁ α) (hΨ₀_bd α) (norm_nonneg _) hK₁0),
          norm_add_le ((Φ α - Φ₀ α) * Ψ₀ α) (Φ α * (Ψ α - Ψ₀ α)), hδ_pos]
  have hδM : 2 * (δ * M) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (4 * M)))
      hM_pos.le) zero_le_two).trans_eq (by field_simp; ring)
  change normalizedFrobeniusNorm (mulRes Φ Ψ r) < ε; rw [hdecomp]
  linarith [normalizedFrobeniusNorm_add_le (E₁ + mulRes Φ₀ Ψ₀ r) E₂,
    normalizedFrobeniusNorm_add_le E₁ (mulRes Φ₀ Ψ₀ r)]

/-- Along any Følner family `I`, `blockToeplitzMatrix Φ (I r) ^ k` is asymptotically equivalent to
`blockToeplitzMatrix (Φ ^ k) (I r)`. -/
theorem isAsymptoticallyEquivalent_blockToeplitzMatrix_pow {ι : Type*} {l : Filter ι}
    (Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    {I : ι → Finset (Fin d → ℤ)} (hI : IsFolnerFamily l I) (k : ℕ) :
    IsAsymptoticallyEquivalent l
      (fun r ↦ blockToeplitzMatrix Φ (I r) ^ k) (fun r ↦ blockToeplitzMatrix (Φ ^ k) (I r)) := by
  have hrefl := IsAsymptoticallyEquivalent.refl (l := l) ⟨‖Φ‖, Eventually.of_forall fun r ↦
    l2_opNorm_blockToeplitzMatrix_le (I r) (norm_nonneg Φ) (ContinuousMap.norm_coe_le_norm Φ)⟩
  induction k with
  | zero =>
    simp only [pow_zero, blockToeplitzMatrix_one]
    exact IsAsymptoticallyEquivalent.refl ⟨1, Eventually.of_forall fun _ ↦ l2_opNorm_one_le⟩
  | succ k ih =>
    simp only [pow_succ']
    exact (hrefl.mul ih).trans (isAsymptoticallyEquivalent_blockToeplitzMatrix_mul Φ (Φ ^ k) hI)

private lemma integrable_torus {E : Type*} [NormedAddCommGroup E]
    {g : UnitAddTorus (Fin d) → E} (hg : Continuous g) : Integrable g (volume : Measure _) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_const_torus_real (c : ℝ) : (∫ _α : UnitAddTorus (Fin d), c) = c := by
  have hprob : (volume : Measure (UnitAddTorus (Fin d))) Set.univ = 1 := by
    have h1c : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) Set.univ = 1
    simp_rw [h1c]; rw [show (Set.univ : Set (UnitAddTorus (Fin d))) =
      Set.univ.pi fun _ ↦ Set.univ by ext; simp, Measure.pi_pi]; simp
  simp [integral_const, Measure.real, hprob]

private lemma eigenvalues_mem_Icc_of_l2_opNorm_le {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) {K : ℝ} (hMK : ‖M‖ ≤ K) (j : m) :
    hM.eigenvalues j ∈ Set.Icc (-K) K := by
  rw [hM.l2_opNorm_eq_norm_eigenvalues] at hMK
  have hj := norm_le_pi_norm hM.eigenvalues j
  rw [Real.norm_eq_abs] at hj; exact abs_le.mp (hj.trans hMK)

private lemma abs_integral_spectralMeasure_sub_le {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {M : Matrix m m ℂ} (hM : M.IsHermitian) {K δ : ℝ} (hMK : ‖M‖ ≤ K)
    {f g : ℝ → ℝ} (hfg : ∀ x ∈ Set.Icc (-K) K, |f x - g x| ≤ δ) :
    |∫ x, f x ∂(M.spectralMeasure hM : Measure ℝ) -
      ∫ x, g x ∂(M.spectralMeasure hM : Measure ℝ)| ≤ δ := by
  have hcard : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  rw [integral_spectralMeasure, integral_spectralMeasure, smul_eq_mul, smul_eq_mul,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hcard]
  have hsum := (Finset.abs_sum_le_sum_abs
    (fun j : m ↦ f (hM.eigenvalues j) - g (hM.eigenvalues j)) Finset.univ).trans <|
      (Finset.sum_le_sum fun j _ ↦
        hfg _ (eigenvalues_mem_Icc_of_l2_opNorm_le hM hMK j)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (inv_mul_cancel_left₀ hcard.ne' δ)

/-- **Multivariate Hermitian block-Toeplitz eigenvalue distribution theorem**
(Szegő–Tilli–Tyrtyshnikov): for a continuous Hermitian symbol `Φ` (`N > 0`), a Følner family `I`
of nonempty lattice subsets of `ℤ^d`, and any continuous `f : ℝ → ℝ`, the empirical spectral
integral of `f` against `blockToeplitzMatrix Φ (I r)` converges to
`∫ α : UnitAddTorus (Fin d), N⁻¹ * ∑ k, f (λ_k(Φ(α)))`. -/
theorem tendsto_integral_spectralMeasure_blockToeplitzMatrix [NeZero N] {ι : Type*} {l : Filter ι}
    {Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)} (hΦ : ∀ α, (Φ α).IsHermitian)
    {I : ι → Finset (Fin d → ℤ)} [∀ r, Nonempty (I r)] (hI : IsFolnerFamily l I)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun r ↦ ∫ x, f x ∂((blockToeplitzMatrix Φ (I r)).spectralMeasure
        (isHermitian_blockToeplitzMatrix hΦ (I r)) : Measure ℝ)) l
      (𝓝 (∫ α : UnitAddTorus (Fin d), (N : ℝ)⁻¹ * ∑ k : Fin N, f ((hΦ α).eigenvalues k))) := by
  have heig_cont (k : Fin N) : Continuous fun α : UnitAddTorus (Fin d) ↦ (hΦ α).eigenvalues k :=
    (continuous_apply k).comp (Matrix.continuous_eigenvalues.comp (Φ.continuous.subtype_mk hΦ))
  have havg_cont (g : ℝ → ℝ) (hg : Continuous g) :
      Continuous fun α : UnitAddTorus (Fin d) ↦
        (N : ℝ)⁻¹ * ∑ k : Fin N, g ((hΦ α).eigenvalues k) :=
    continuous_const.mul (continuous_sum_local Finset.univ fun k _ ↦ hg.comp (heig_cont k))
  let μSpec (r : ι) : Measure ℝ :=
    (blockToeplitzMatrix Φ (I r)).spectralMeasure (isHermitian_blockToeplitzMatrix hΦ (I r))
  have hpow (m : ℕ) : Tendsto (fun r ↦ ∫ x, x ^ m ∂μSpec r) l
      (𝓝 (∫ α : UnitAddTorus (Fin d), (N : ℝ)⁻¹ * ∑ k : Fin N, ((hΦ α).eigenvalues k) ^ m)) := by
    have hdiff := tendsto_normalized_trace_pow_sub_of_isAsymptoticallyEquivalent
      (isAsymptoticallyEquivalent_blockToeplitzMatrix_pow Φ hI m) 1
    simp only [pow_one] at hdiff
    have hre_diff := Complex.continuous_re.continuousAt.tendsto.comp hdiff
    rw [Complex.zero_re] at hre_diff
    have hconst_rhs (r : ι) :
        ((Fintype.card (I r × Fin N) : ℕ) : ℝ)⁻¹ *
          (blockToeplitzMatrix (Φ ^ m) (I r)).trace.re =
        ∫ α : UnitAddTorus (Fin d), (N : ℝ)⁻¹ * ∑ k : Fin N, ((hΦ α).eigenvalues k) ^ m := by
      have hc_pos : (0 : ℝ) < (I r).card := by simpa using (Fintype.card_pos (α := I r))
      rw [trace_blockToeplitzMatrix, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      have hre_mul : (((I r).card : ℂ) * ∫ α, ((Φ ^ m) α).trace).re =
          ((I r).card : ℝ) * (∫ α, (Φ α ^ m).trace).re := by
        rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]; rfl
      rw [hre_mul, Nat.cast_mul, show (((I r).card : ℝ) * (N : ℝ))⁻¹ *
        (((I r).card : ℝ) * (∫ α, (Φ α ^ m).trace).re) = (N : ℝ)⁻¹ * (∫ α, (Φ α ^ m).trace).re by
          have := hc_pos.ne'; field_simp]
      have hcont_tr : Continuous fun α : UnitAddTorus (Fin d) ↦ (Φ α ^ m).trace :=
        continuous_sum_local Finset.univ fun i _ ↦ (Φ ^ m).continuous.matrix_elem i i
      have hint_tr : (∫ α : UnitAddTorus (Fin d), (Φ α ^ m).trace).re =
          ∫ α : UnitAddTorus (Fin d), (Φ α ^ m).trace.re :=
        ((RCLike.reCLM (K := ℂ)).integral_comp_comm (integrable_torus hcont_tr)).symm
      rw [hint_tr, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
      have hspec := integral_pow_spectralMeasure (Φ α) (hΦ α) m
      rw [integral_spectralMeasure, Fintype.card_fin, smul_eq_mul] at hspec; exact hspec.symm
    rw [← tendsto_sub_nhds_zero_iff]; refine hre_diff.congr fun r ↦ ?_
    dsimp only [Function.comp_def, μSpec]
    rw [integral_pow_spectralMeasure, ← hconst_rhs r, Complex.sub_re,
      show (((Fintype.card (I r × Fin N) : ℕ) : ℂ)⁻¹) =
        ((((Fintype.card (I r × Fin N) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]; rfl
  have hpoly (P : Polynomial ℝ) : Tendsto (fun r ↦ ∫ x, P.eval x ∂μSpec r) l (𝓝 (∫ α :
      UnitAddTorus (Fin d), (N : ℝ)⁻¹ * ∑ k : Fin N, P.eval ((hΦ α).eigenvalues k))) := by
    have hfin (s : Finset ℕ) : Tendsto (fun r ↦ ∑ m ∈ s, P.coeff m * ∫ x, x ^ m ∂μSpec r) l
        (𝓝 (∫ α : UnitAddTorus (Fin d), ∑ m ∈ s,
          P.coeff m * ((N : ℝ)⁻¹ * ∑ k : Fin N, ((hΦ α).eigenvalues k) ^ m))) := by
      induction s using Finset.induction_on with
      | empty => simp [tendsto_const_nhds]
      | insert m s hm ih =>
        simp_rw [Finset.sum_insert hm]
        have hc1 : Continuous fun α : UnitAddTorus (Fin d) ↦
            P.coeff m * ((N : ℝ)⁻¹ * ∑ k : Fin N, ((hΦ α).eigenvalues k) ^ m) :=
          continuous_const.mul (havg_cont _ (continuous_pow m))
        have hc2 : Continuous fun α : UnitAddTorus (Fin d) ↦ ∑ n ∈ s,
            P.coeff n * ((N : ℝ)⁻¹ * ∑ k : Fin N, ((hΦ α).eigenvalues k) ^ n) :=
          continuous_sum_local s fun n _ ↦ continuous_const.mul (havg_cont _ (continuous_pow n))
        rw [integral_add (integrable_torus hc1) (integrable_torus hc2), integral_const_mul]
        exact ((hpow m).const_mul (P.coeff m)).add ih
    have hpoly_avg {κ : Type} [Fintype κ] (c : ℝ) (w : κ → ℝ) :
        c * ∑ k : κ, P.eval (w k) = ∑ m ∈ P.support, P.coeff m * (c * ∑ k : κ, w k ^ m) := by
      simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show (∫ α : UnitAddTorus (Fin d),
        (N : ℝ)⁻¹ * ∑ k : Fin N, P.eval ((hΦ α).eigenvalues k)) =
      ∫ α : UnitAddTorus (Fin d), ∑ m ∈ P.support,
        P.coeff m * ((N : ℝ)⁻¹ * ∑ k : Fin N, ((hΦ α).eigenvalues k) ^ m) from
      integral_congr_ae (ae_of_all _ fun α ↦ by exact hpoly_avg (N : ℝ)⁻¹ (hΦ α).eigenvalues)]
    refine (hfin P.support).congr fun r ↦ ?_
    simp_rw [μSpec, integral_spectralMeasure, smul_eq_mul]
    exact (hpoly_avg (Fintype.card (I r × Fin N) : ℝ)⁻¹
      (isHermitian_blockToeplitzMatrix hΦ (I r)).eigenvalues).symm
  rw [Metric.tendsto_nhds]; intro ε hε
  let K : ℝ := ‖Φ‖; have hK0 : 0 ≤ K := norm_nonneg Φ; have hK := ContinuousMap.norm_coe_le_norm Φ
  obtain ⟨P, hP⟩ :=
    exists_polynomial_near_of_continuousOn (-K) K f hf.continuousOn (ε / 3) (by positivity)
  have hlhs_err (r : ι) : |∫ x, f x ∂μSpec r - ∫ x, P.eval x ∂μSpec r| ≤ ε / 3 :=
    abs_integral_spectralMeasure_sub_le (isHermitian_blockToeplitzMatrix hΦ (I r))
      (l2_opNorm_blockToeplitzMatrix_le (I r) hK0 hK) fun x hx ↦
        by rw [abs_sub_comm]; exact (hP x hx).le
  have hrhs_err :
      |(∫ α : UnitAddTorus (Fin d), (N : ℝ)⁻¹ * ∑ k : Fin N, P.eval ((hΦ α).eigenvalues k)) -
        (∫ α : UnitAddTorus (Fin d), (N : ℝ)⁻¹ * ∑ k : Fin N, f ((hΦ α).eigenvalues k))| ≤
      ε / 3 := by
    have hintP := integrable_torus (havg_cont _ P.continuous)
    have hintf := integrable_torus (havg_cont _ hf)
    rw [← integral_sub hintP hintf, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans <|
      (integral_mono (hintP.sub hintf).norm (integrable_const _) fun α ↦ ?_).trans_eq
        (integral_const_torus_real (ε / 3))
    simpa only [Pi.sub_apply, integral_spectralMeasure, Fintype.card_fin, smul_eq_mul,
      Real.norm_eq_abs] using abs_integral_spectralMeasure_sub_le (hΦ α) (hK α) fun x hx ↦
        (hP x hx).le
  filter_upwards [(Metric.tendsto_nhds.mp (hpoly P)) (ε / 3) (by positivity)] with r hrP
  rw [Real.dist_eq] at hrP ⊢
  change |∫ x, f x ∂μSpec r -
      ∫ α : UnitAddTorus (Fin d), (N : ℝ)⁻¹ * ∑ k : Fin N, f ((hΦ α).eigenvalues k)| < ε
  have h1 := hlhs_err r
  let a := ∫ x, f x ∂μSpec r; let b := ∫ x, P.eval x ∂μSpec r
  let c := ∫ α : UnitAddTorus (Fin d), (N : ℝ)⁻¹ * ∑ k : Fin N, P.eval ((hΦ α).eigenvalues k)
  let e := ∫ α : UnitAddTorus (Fin d), (N : ℝ)⁻¹ * ∑ k : Fin N, f ((hΦ α).eigenvalues k)
  rw [show a - e = (a - b) + (b - c) + (c - e) by ring]
  linarith [abs_add_le ((a - b) + (b - c)) (c - e), abs_add_le (a - b) (b - c)]

/-- **Gray–Szegő eigenvalue distribution theorem**: if `A` is a family of Hermitian matrices
indexed by `I r × Fin N` (`N > 0`) that is asymptotically equivalent along `l` to
`fun r ↦ blockToeplitzMatrix Φ (I r)` for a continuous Hermitian symbol `Φ` and a Følner family
`I`, then for every continuous `f : ℝ → ℝ`, the empirical spectral integral of `f` against `A r`
converges to `∫ α : UnitAddTorus (Fin d), N⁻¹ * ∑ k, f (λ_k(Φ(α)))`. -/
theorem tendsto_integral_spectralMeasure_of_isAsymptoticallyEquivalent_blockToeplitzMatrix
    [NeZero N] {ι : Type*} {l : Filter ι}
    {Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)} (hΦ : ∀ α, (Φ α).IsHermitian)
    {I : ι → Finset (Fin d → ℤ)} [∀ r, Nonempty (I r)] (hI : IsFolnerFamily l I)
    {A : (r : ι) → Matrix (I r × Fin N) (I r × Fin N) ℂ} (hA : ∀ r, (A r).IsHermitian)
    (heqv : IsAsymptoticallyEquivalent l A (fun r ↦ blockToeplitzMatrix Φ (I r)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun r ↦ ∫ x, f x ∂((A r).spectralMeasure (hA r) : Measure ℝ)) l
      (𝓝 (∫ α : UnitAddTorus (Fin d), (N : ℝ)⁻¹ * ∑ k : Fin N, f ((hΦ α).eigenvalues k))) := by
  have hsub := tendsto_integral_spectralMeasure_sub_of_isAsymptoticallyEquivalent
    hA (fun r ↦ isHermitian_blockToeplitzMatrix hΦ (I r)) heqv hf
  have hbt := tendsto_integral_spectralMeasure_blockToeplitzMatrix hΦ hI hf
  simpa only [sub_add_cancel, zero_add] using hsub.add hbt

end BlockSzego
end Matrix
end
