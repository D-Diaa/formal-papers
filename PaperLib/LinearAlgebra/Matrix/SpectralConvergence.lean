module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import TauCeti.Topology.Instances.Matrix

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Spectral Convergence, Root Clustering, and Real Matrix Conjugation Symmetry

This module develops spectral continuity and symmetry infrastructure for matrices and polynomials
over `ℂ` and `ℝ`:

1. **Characteristic-polynomial and invariant-subspace restriction continuity**:
   - Builds on `Matrix.continuous_charpoly_coeff` (from `TauCeti.Topology.Instances.Matrix`) to
     establish `Matrix.tendsto_charpoly_coeff` for convergent matrix families over any commutative
     topological ring `𝕂`.
   - Shows that a finite-dimensional subspace `W : Submodule 𝕂 (ι → 𝕂)` over a complete
     nontrivially normed field `𝕂` is preserved by the limit `L` of a convergent net `B i → L`
     preserving `W` (`Matrix.mulVecLin_mapsTo_of_tendsto`), and that the restricted endomorphisms
     satisfy characteristic-coefficient convergence (`Module.End.tendsto_restrict_charpoly_coeff`).

2. **Polynomial root clustering, power-root modulus dichotomy, and multiplicity invariants**:
   - `Polynomial.norm_le_one_add_sum_coeff_of_isRoot`: Cauchy's root bound in `1 + ∑ k < d, ‖c_k‖`
     form for monic polynomials over any normed division ring.
   - `Polynomial.eventually_roots_mem_iUnion_and_countP_eq`: clustering of all roots into disjoint
     balls around the limit roots with preserved multiplicities under coefficient convergence of
     equal-degree monic complex polynomials (deduced via `TauCeti`'s
     compactness/elementary-symmetric continuity theorem
     `Polynomial.Monic.exists_countP_roots_mem_ball_eq_rootMultiplicity`, with zero contour
     integrals).
   - `Matrix.mem_roots_charpoly_eq_or_norm_eq_one_of_pow_eq`: if `B i ^ c i = A` with `c i → ∞`
     and `B i → L` in `Matrix ι ι ℂ`, every eigenvalue `ν ∈ L.charpoly.roots` satisfies
     `‖ν‖ = 1 ∨ ν = 0`.
   - `Matrix.finrank_maxGenEigenspace_eq_rootMultiplicity`: algebraic multiplicity equals maximal
     generalized eigenspace dimension for `A.mulVecLin`.

3. **Complex-conjugate symmetry for real matrices**:
   - Uses Mathlib's involutive conjugate-linear equivalence
     `starLinearEquiv ℂ : (ι → ℂ) ≃ₛₗ[starRingEnd ℂ] (ι → ℂ)` (`v ↦ star ∘ v`) to prove that for
     real `A : Matrix ι ι ℝ`, entrywise conjugation intertwines `(A.map Complex.ofReal).mulVecLin`
     and restricts to conjugate-linear equivalences between generalized eigenspaces at `μ` and
     `star μ`, yielding `Matrix.finrank_maxGenEigenspace_inter_conj` for intersections of maximal
     generalized eigenspaces of pairs of real matrices `A, L : Matrix ι ι ℝ`.

4. **Concrete `Fin 2` witnesses**:
   - Upper-triangular Jordan-collision sequence `B_k → L` witnessing
     `Polynomial.eventually_roots_mem_iUnion_and_countP_eq` and
     `Matrix.finrank_maxGenEigenspace_eq_rootMultiplicity` on a non-diagonalizable `Fin 2` limit.
   - Real `Fin 2` quarter-turn rotation `Matrix.of ![![0, -1], ![1, 0]]` witnessing
     `Matrix.finrank_maxGenEigenspace_inter_conj` with nontrivial 1-dimensional intersections.

## Main declarations

- `Matrix.tendsto_charpoly_coeff`, `Matrix.mulVecLin_mapsTo_of_tendsto`,
  `Module.End.tendsto_restrict_charpoly_coeff`
- `Polynomial.norm_le_one_add_sum_coeff_of_isRoot`,
  `Polynomial.eventually_roots_mem_iUnion_and_countP_eq`
- `Matrix.mem_roots_charpoly_eq_or_norm_eq_one_of_pow_eq`,
  `Matrix.finrank_maxGenEigenspace_eq_rootMultiplicity`
- `Matrix.star_mulVec_ofReal`, `Matrix.star_mem_genEigenspace_ofReal_iff`,
  `Matrix.star_mem_maxGenEigenspace_ofReal_iff`, `Matrix.map_starLinearEquiv_genEigenspace_ofReal`,
  `Matrix.map_starLinearEquiv_maxGenEigenspace_ofReal`, `Matrix.genEigenspaceConjEquiv`,
  `Matrix.maxGenEigenspaceInterConjEquiv`, `Matrix.finrank_maxGenEigenspace_inter_conj`
- `Matrix.upperTriangularJordan_witness`, `Matrix.rotationQuarterTurn_inter_conj_witness`
-/

@[expose] public section

open Filter Metric Polynomial Topology

/-! ### 1. Characteristic Polynomial and Restriction Continuity -/

namespace Matrix

section CharpolyTendsto

variable {α ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing 𝕂] [TopologicalSpace 𝕂] [IsTopologicalRing 𝕂]

/-- If `B : α → Matrix ι ι 𝕂` converges along `l` to `L` in the entrywise topology over a
commutative topological ring `𝕂`, then for every `k : ℕ` the `k`-th characteristic coefficient
`(B i).charpoly.coeff k` converges to `L.charpoly.coeff k`. -/
theorem tendsto_charpoly_coeff {l : Filter α} {B : α → Matrix ι ι 𝕂} {L : Matrix ι ι 𝕂}
    (hBL : Tendsto B l (𝓝 L)) (k : ℕ) :
    Tendsto (fun i ↦ (B i).charpoly.coeff k) l (𝓝 (L.charpoly.coeff k)) :=
  (continuous_charpoly_coeff k).continuousAt.tendsto.comp hBL

end CharpolyTendsto

section SubmodulePreservation

variable {α ι 𝕂 : Type*} [Fintype ι] [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂]

omit [CompleteSpace 𝕂] in
private lemma continuous_mulVecLin_apply (w : ι → 𝕂) :
    Continuous (fun A : Matrix ι ι 𝕂 ↦ A.mulVecLin w) :=
  continuous_id.matrix_mulVec continuous_const

/-- If `B : α → Matrix ι ι 𝕂` converges along a nontrivial filter `l` to `L` over a complete
nontrivially normed field `𝕂`, and `B i` eventually preserves a subspace `W : Submodule 𝕂 (ι → 𝕂)`,
then `L` also preserves `W` (since finite-dimensional subspaces are closed). -/
theorem mulVecLin_mapsTo_of_tendsto {l : Filter α} [l.NeBot]
    {B : α → Matrix ι ι 𝕂} {L : Matrix ι ι 𝕂} (hBL : Tendsto B l (𝓝 L))
    {W : Submodule 𝕂 (ι → 𝕂)} (hBW : ∀ᶠ i in l, ∀ w ∈ W, (B i).mulVecLin w ∈ W) :
    ∀ w ∈ W, L.mulVecLin w ∈ W := by
  intro w hw
  have hmem : ∀ᶠ i in l, (B i).mulVecLin w ∈ (W : Set (ι → 𝕂)) :=
    hBW.mono fun _ hi ↦ hi w hw
  have htend : Tendsto (fun i ↦ (B i).mulVecLin w) l (𝓝 (L.mulVecLin w)) :=
    (continuous_mulVecLin_apply w).continuousAt.tendsto.comp hBL
  exact W.isClosed_of_finiteDimensional.mem_of_tendsto htend hmem

end SubmodulePreservation

end Matrix

namespace Module.End

/-- If `B : α → Matrix ι ι 𝕂` converges along a nontrivial filter `l` to `L` over a complete
nontrivially normed field `𝕂`, and every `B i` preserves a subspace `W : Submodule 𝕂 (ι → 𝕂)`,
then `L` also preserves `W` and the characteristic-polynomial coefficients of the restrictions of
`(B i).mulVecLin` to `W` converge to those of the restriction of `L.mulVecLin` to `W`. -/
theorem tendsto_restrict_charpoly_coeff {α ι 𝕂 : Type*} [Fintype ι]
    [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂]
    {l : Filter α} [l.NeBot] {B : α → Matrix ι ι 𝕂} {L : Matrix ι ι 𝕂}
    (hBL : Tendsto B l (𝓝 L)) {W : Submodule 𝕂 (ι → 𝕂)}
    (hBW : ∀ i, ∀ w ∈ W, (B i).mulVecLin w ∈ W) :
    ∃ hLW : ∀ w ∈ W, L.mulVecLin w ∈ W,
      ∀ k : ℕ, Tendsto (fun i ↦ ((B i).mulVecLin.restrict (hBW i)).charpoly.coeff k) l
        (𝓝 ((L.mulVecLin.restrict hLW).charpoly.coeff k)) := by
  have hLW : ∀ w ∈ W, L.mulVecLin w ∈ W :=
    Matrix.mulVecLin_mapsTo_of_tendsto hBL (Eventually.of_forall hBW)
  refine ⟨hLW, fun k ↦ ?_⟩
  let b := Module.finBasis 𝕂 W
  let M : α → Matrix (Fin (Module.finrank 𝕂 W)) (Fin (Module.finrank 𝕂 W)) 𝕂 :=
    fun i ↦ LinearMap.toMatrix b b ((B i).mulVecLin.restrict (hBW i))
  let ML : Matrix (Fin (Module.finrank 𝕂 W)) (Fin (Module.finrank 𝕂 W)) 𝕂 :=
    LinearMap.toMatrix b b (L.mulVecLin.restrict hLW)
  have hM : Tendsto M l (𝓝 ML) := by
    refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
    have hvec : Tendsto (fun i ↦ ((B i).mulVecLin.restrict (hBW i)) (b s)) l
        (𝓝 ((L.mulVecLin.restrict hLW) (b s))) := by
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      exact (Matrix.continuous_mulVecLin_apply (b s : ι → 𝕂)).continuousAt.tendsto.comp hBL
    have hcoord : Continuous (fun w : W ↦ b.repr w r) :=
      LinearMap.continuous_of_finiteDimensional ((Finsupp.lapply r).comp b.repr.toLinearMap)
    have hcoord_tendsto :
        Tendsto (fun i ↦ b.repr (((B i).mulVecLin.restrict (hBW i)) (b s)) r) l
          (𝓝 (b.repr ((L.mulVecLin.restrict hLW) (b s)) r)) :=
      hcoord.continuousAt.tendsto.comp hvec
    simpa only [M, ML, LinearMap.toMatrix_apply] using hcoord_tendsto
  simpa only [M, ML, LinearMap.charpoly_toMatrix] using Matrix.tendsto_charpoly_coeff hM k

end Module.End

/-! ### 2. Polynomial Root Clustering and Power-Root Modulus Dichotomy -/

namespace Polynomial

/-- **Cauchy's root bound (sum form)**: every root `z` of a monic polynomial `R` over a normed
division ring satisfies `‖z‖ ≤ 1 + ∑ k ∈ Finset.range R.natDegree, ‖R.coeff k‖`. -/
theorem norm_le_one_add_sum_coeff_of_isRoot {K : Type*} [NormedDivisionRing K]
    {R : K[X]} (hR : R.Monic) {z : K} (hz : R.IsRoot z) :
    ‖z‖ ≤ 1 + ∑ k ∈ Finset.range R.natDegree, ‖R.coeff k‖ := by
  have hlt : ‖z‖₊ < R.cauchyBound := hz.norm_lt_cauchyBound hR.ne_zero
  rw [cauchyBound, hR.leadingCoeff, nnNorm_one, div_one] at hlt
  have hsup : (Finset.range R.natDegree).sup (fun k ↦ ‖R.coeff k‖₊) ≤
      ∑ k ∈ Finset.range R.natDegree, ‖R.coeff k‖₊ :=
    Finset.sup_le fun _ hk ↦
      Finset.single_le_sum (f := fun j ↦ ‖R.coeff j‖₊) (fun _ _ ↦ zero_le) hk
  have hle : (‖z‖₊ : ℝ) ≤ ((∑ k ∈ Finset.range R.natDegree, ‖R.coeff k‖₊) + 1 : NNReal) :=
    (hlt.le.trans (add_le_add_left hsup 1))
  simpa [NNReal.coe_sum, add_comm] using hle

private lemma two_mul_le_norm_sub_of_disjoint_ball {ν₁ ν₂ : ℂ} {r : ℝ}
    (hdisj : Disjoint (Metric.ball ν₁ r) (Metric.ball ν₂ r)) :
    2 * r ≤ ‖ν₁ - ν₂‖ := by
  by_contra hlt
  push Not at hlt
  let mid : ℂ := (ν₁ + ν₂) / 2
  have h1 : mid ∈ Metric.ball ν₁ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hmid : mid - ν₁ = (ν₂ - ν₁) / 2 := by simp only [mid]; ring
    rw [hmid, norm_div, Complex.norm_ofNat, norm_sub_rev]
    linarith
  have h2 : mid ∈ Metric.ball ν₂ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hmid : mid - ν₂ = (ν₁ - ν₂) / 2 := by simp only [mid]; ring
    rw [hmid, norm_div, Complex.norm_ofNat]
    linarith
  exact Set.disjoint_left.mp hdisj h1 h2

/-- **Root clustering and multiplicity preservation under coefficient convergence**: let
`P : α → ℂ[X]` and `Q : ℂ[X]` be monic complex polynomials of the same degree `d` such that
`(P i).coeff k → Q.coeff k` along `l` for every `k`. If `r > 0` separates the distinct roots of `Q`
by disjoint open balls `Metric.ball ν r`, then eventually along `l`:
1. Every root of `(P i)` lies in `Metric.ball ν r` for some `ν ∈ Q.roots.toFinset`;
2. For each `ν ∈ Q.roots.toFinset`, eventually `(P i).roots.countP (· ∈ Metric.ball ν r) =
   Q.roots.count ν`. -/
theorem eventually_roots_mem_iUnion_and_countP_eq {α : Type*} {l : Filter α}
    {P : α → ℂ[X]} {Q : ℂ[X]} {d : ℕ}
    (hP_mon : ∀ i, (P i).Monic) (hQ_mon : Q.Monic)
    (hP_deg : ∀ i, (P i).natDegree = d) (hQ_deg : Q.natDegree = d)
    (hcoeff : ∀ k : ℕ, Tendsto (fun i ↦ (P i).coeff k) l (𝓝 (Q.coeff k)))
    {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ ν₁ ∈ Q.roots.toFinset, ∀ ν₂ ∈ Q.roots.toFinset,
      ν₁ ≠ ν₂ → Disjoint (Metric.ball ν₁ r) (Metric.ball ν₂ r)) :
    (∀ᶠ i in l, ∀ z ∈ (P i).roots, ∃ ν ∈ Q.roots.toFinset, z ∈ Metric.ball ν r) ∧
      ∀ ν ∈ Q.roots.toFinset, ∀ [DecidablePred (· ∈ Metric.ball ν r)], ∀ᶠ i in l,
        Multiset.countP (· ∈ Metric.ball ν r) (P i).roots = Q.roots.count ν := by
  classical
  have hsep : ∀ ν₁ ∈ Q.roots, ∀ ν₂ ∈ Q.roots, ν₁ ≠ ν₂ → 2 * r ≤ ‖ν₁ - ν₂‖ :=
    fun ν₁ h₁ ν₂ h₂ hne ↦ two_mul_le_norm_sub_of_disjoint_ball
      (hdisj ν₁ (Multiset.mem_toFinset.mpr h₁) ν₂ (Multiset.mem_toFinset.mpr h₂) hne)
  obtain ⟨δ, hδ, hball⟩ := hQ_mon.exists_countP_roots_mem_ball_eq_rootMultiplicity hr hsep
  have hev_coeff : ∀ᶠ i in l, ∀ k < Q.natDegree, ‖(P i).coeff k - Q.coeff k‖ < δ := by
    have hrange : ∀ᶠ i in l, ∀ k ∈ Finset.range d, ‖(P i).coeff k - Q.coeff k‖ < δ := by
      refine (eventually_all_finset (Finset.range d)).mpr fun k _ ↦ ?_
      filter_upwards [Metric.tendsto_nhds.mp (hcoeff k) δ hδ] with i hi
      simpa [dist_eq_norm] using hi
    filter_upwards [hrange] with i hi k hk
    exact hi k (Finset.mem_range.mpr (hQ_deg ▸ hk))
  have hmain : ∀ᶠ i in l,
      (∀ z ∈ (P i).roots, ∃ ν ∈ Q.roots.toFinset, z ∈ Metric.ball ν r) ∧
      ∀ ν ∈ Q.roots.toFinset,
        Multiset.countP (· ∈ Metric.ball ν r) (P i).roots = Q.roots.count ν := by
    filter_upwards [hev_coeff] with i hi
    have hres := hball (P i) (hP_mon i) ((hP_deg i).trans hQ_deg.symm) hi
    refine ⟨fun z hz ↦ ?_, fun ν hν ↦ ?_⟩
    · obtain ⟨ν, hν_mem, hdist⟩ := hres.2 z hz
      exact ⟨ν, Multiset.mem_toFinset.mpr hν_mem,
        by simpa [Metric.mem_ball, dist_eq_norm] using hdist⟩
    · have hcnt := hres.1 ν (Multiset.mem_toFinset.mp hν)
      rw [hcnt, Polynomial.count_roots]
  refine ⟨hmain.mono fun _ h ↦ h.1, fun ν hν _ ↦ hmain.mono fun _ h ↦ ?_⟩
  convert h.2 ν hν

end Polynomial

namespace Matrix

section SpectralConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a matrix over a field `K`, the dimension of the maximal generalized eigenspace
`Module.End.maxGenEigenspace A.mulVecLin μ` equals the root multiplicity of `μ` in `A.charpoly`. -/
theorem finrank_maxGenEigenspace_eq_rootMultiplicity {K : Type*} [Field K]
    (A : Matrix ι ι K) (μ : K) :
    Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin μ) =
      A.charpoly.rootMultiplicity μ := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin]

private lemma pow_mulVecLin_apply_of_eq_smul {B : Matrix ι ι ℂ} {μ : ℂ} {v : ι → ℂ}
    (hv : B.mulVecLin v = μ • v) (m : ℕ) :
    (B ^ m).mulVecLin v = (μ ^ m) • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.mulVecLin_mul, LinearMap.comp_apply, ih, LinearMap.map_smul, hv,
      smul_smul, ← pow_succ]

private lemma pow_mem_roots_charpoly_of_pow_eq {B A : Matrix ι ι ℂ} {m : ℕ}
    (hpow : B ^ m = A) {μ : ℂ} (hμ : μ ∈ B.charpoly.roots) :
    μ ^ m ∈ A.charpoly.roots := by
  have hisRoot : B.mulVecLin.charpoly.IsRoot μ := by
    rw [Matrix.charpoly_mulVecLin]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic B).ne_zero).mp hμ
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly B.mulVecLin μ).mpr hisRoot).exists_hasEigenvector
  have hpow_v : A.mulVecLin v = (μ ^ m) • v := by
    rw [← hpow]
    exact pow_mulVecLin_apply_of_eq_smul hv.apply_eq_smul m
  have hA_eig : Module.End.HasEigenvalue A.mulVecLin (μ ^ m) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hpow_v, hv.2⟩
  have hA_root : A.charpoly.IsRoot (μ ^ m) := by
    rw [← Matrix.charpoly_mulVecLin]
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly A.mulVecLin (μ ^ m)).mp hA_eig
  exact (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mpr hA_root

private lemma eventually_exists_root_mem_ball_charpoly {B : ℕ → Matrix ι ι ℂ}
    {L : Matrix ι ι ℂ} (hBL : Tendsto B atTop (𝓝 L)) {ν : ℂ} (hν : ν ∈ L.charpoly.roots)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ μ ∈ (B i).charpoly.roots, ‖μ - ν‖ < ε := by
  classical
  obtain ⟨r, hr, -, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := L.charpoly.roots.toFinset) (U := fun _ ↦ Set.univ) fun _ _ ↦ Filter.univ_mem
  set ρ : ℝ := min ε r
  have hρ : 0 < ρ := lt_min hε hr
  have hdisj : ∀ ν₁ ∈ L.charpoly.roots.toFinset, ∀ ν₂ ∈ L.charpoly.roots.toFinset,
      ν₁ ≠ ν₂ → Disjoint (Metric.ball ν₁ ρ) (Metric.ball ν₂ ρ) := by
    intro ν₁ h₁ ν₂ h₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hlt := hsep ν₁ h₁ ν₂ h₂ hne
    have htri : dist ν₁ ν₂ ≤ dist ν₁ z + dist z ν₂ := dist_triangle ν₁ z ν₂
    rw [dist_comm ν₁ z] at htri
    linarith [Metric.mem_ball.mp hz₁, Metric.mem_ball.mp hz₂, min_le_right ε r]
  have hev := (Polynomial.eventually_roots_mem_iUnion_and_countP_eq
    (P := fun i ↦ (B i).charpoly) (Q := L.charpoly) (d := Fintype.card ι)
    (fun i ↦ Matrix.charpoly_monic (B i)) (Matrix.charpoly_monic L)
    (fun i ↦ Matrix.charpoly_natDegree_eq_dim (B i)) (Matrix.charpoly_natDegree_eq_dim L)
    (fun k ↦ Matrix.tendsto_charpoly_coeff hBL k) hρ hdisj).2 ν
    (Multiset.mem_toFinset.mpr hν)
  filter_upwards [hev] with i hi
  obtain ⟨μ, hμ_mem, hμ_ball⟩ := Multiset.countP_pos.mp (hi ▸ Multiset.count_pos.mpr hν)
  exact ⟨μ, hμ_mem, (dist_eq_norm μ ν ▸ Metric.mem_ball.mp hμ_ball).trans_le (min_le_left ε r)⟩

private lemma ne_zero_of_norm_sub_lt_half {μ ν : ℂ} (hν : 0 < ‖ν‖) (h : ‖μ - ν‖ < ‖ν‖ / 2) :
    μ ≠ 0 := by
  intro h0
  simp only [h0, zero_sub, norm_neg] at h
  linarith

/-- **Modulus dichotomy for limits of high-order matrix roots**: if `B : ℕ → Matrix ι ι ℂ`
converges to `L` and `(B i) ^ (c i) = A` with `c i → ∞`, then every eigenvalue `ν` of `L`
satisfies `‖ν‖ = 1 ∨ ν = 0`. -/
theorem mem_roots_charpoly_eq_or_norm_eq_one_of_pow_eq {B : ℕ → Matrix ι ι ℂ} {c : ℕ → ℕ}
    {L A : Matrix ι ι ℂ} (hc : Tendsto c atTop atTop) (hBL : Tendsto B atTop (𝓝 L))
    (hpow : ∀ i, (B i) ^ (c i) = A) {ν : ℂ} (hν : ν ∈ L.charpoly.roots) :
    ‖ν‖ = 1 ∨ ν = 0 := by
  classical
  by_cases hν0 : ν = 0
  · exact Or.inr hν0
  · refine Or.inl ?_
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have hνpos : 0 < ‖ν‖ := norm_pos_iff.mpr hν0
      let θ : ℝ := (‖ν‖ + 1) / 2
      have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
      have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
      have hν_lt : ‖ν‖ < θ := by dsimp only [θ]; linarith
      let ε : ℝ := min (‖ν‖ / 2) (θ - ‖ν‖)
      have hev_root := eventually_exists_root_mem_ball_charpoly hBL hν
        (lt_min (half_pos hνpos) (sub_pos.mpr hν_lt))
      let S : Finset ℂ := A.charpoly.roots.toFinset.erase 0
      have hpow_mem_of : ∀ i μ, μ ∈ (B i).charpoly.roots → ‖μ - ν‖ < ε → μ ^ c i ∈ S := by
        intro i μ hμ_mem hμ_ball
        have hne : μ ≠ 0 :=
          ne_zero_of_norm_sub_lt_half hνpos (hμ_ball.trans_le (min_le_left _ _))
        exact Finset.mem_erase.mpr ⟨pow_ne_zero (c i) hne,
          Multiset.mem_toFinset.mpr (pow_mem_roots_charpoly_of_pow_eq (hpow i) hμ_mem)⟩
      have hS : S.Nonempty := by
        obtain ⟨i₀, μ₀, hμ₀_mem, hμ₀_ball⟩ := hev_root.exists
        exact ⟨μ₀ ^ c i₀, hpow_mem_of i₀ μ₀ hμ₀_mem hμ₀_ball⟩
      let m : ℝ := S.inf' hS norm
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro w hw
        exact norm_pos_iff.mpr (Finset.mem_erase.mp hw).1
      have hpow_lim : Tendsto (fun i ↦ θ ^ c i) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).comp hc
      obtain ⟨i, hi_pow, μ, hμ_mem, hμ_ball⟩ :=
        ((hpow_lim.eventually (Iio_mem_nhds hm_pos)).and hev_root).exists
      have hμ_lt_θ : ‖μ‖ < θ := by
        have htri : ‖μ‖ ≤ ‖μ - ν‖ + ‖ν‖ := by
          calc ‖μ‖ = ‖(μ - ν) + ν‖ := by ring_nf
            _ ≤ ‖μ - ν‖ + ‖ν‖ := norm_add_le _ _
        linarith [hμ_ball.trans_le (min_le_right _ _)]
      have hm_le : m ≤ ‖μ‖ ^ c i :=
        (Finset.inf'_le norm (hpow_mem_of i μ hμ_mem hμ_ball)).trans_eq (norm_pow μ (c i))
      have hpow_le : ‖μ‖ ^ c i ≤ θ ^ c i :=
        pow_le_pow_left₀ (norm_nonneg μ) hμ_lt_θ.le (c i)
      linarith
    · let η : ℝ := (1 + ‖ν‖) / 2
      have h1_lt_η : 1 < η := by dsimp only [η]; linarith
      have hη_lt_ν : η < ‖ν‖ := by dsimp only [η]; linarith
      have hev_root := eventually_exists_root_mem_ball_charpoly hBL hν (sub_pos.mpr hη_lt_ν)
      let M : ℝ := ((A.charpoly.roots.toFinset.sup nnNorm : NNReal) : ℝ)
      have hpow_lim : Tendsto (fun i ↦ η ^ c i) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt h1_lt_η).comp hc
      obtain ⟨i, hi_pow, μ, hμ_mem, hμ_ball⟩ :=
        ((hpow_lim.eventually (Filter.eventually_gt_atTop M)).and hev_root).exists
      have hη_lt_μ : η < ‖μ‖ := by
        have htri : ‖ν‖ ≤ ‖μ - ν‖ + ‖μ‖ := by
          calc ‖ν‖ = ‖(ν - μ) + μ‖ := by ring_nf
            _ ≤ ‖ν - μ‖ + ‖μ‖ := norm_add_le _ _
            _ = ‖μ - ν‖ + ‖μ‖ := by rw [norm_sub_rev]
        linarith
      have hle_M : ‖μ‖ ^ c i ≤ M := by
        have hmem : μ ^ c i ∈ A.charpoly.roots.toFinset :=
          Multiset.mem_toFinset.mpr (pow_mem_roots_charpoly_of_pow_eq (hpow i) hμ_mem)
        simpa [M, norm_pow] using
          (NNReal.coe_le_coe.mpr (Finset.le_sup (f := nnNorm) hmem))
      have hη_le : η ^ c i ≤ ‖μ‖ ^ c i := pow_le_pow_left₀ (by linarith) hη_lt_μ.le (c i)
      linarith

end SpectralConvergence

/-! ### 3. Real Matrix Complex-Conjugate Symmetry -/

section RealConjugation

variable {ι : Type*} [Fintype ι]

/-- Entrywise conjugation on `ι → ℂ` commutes with the action of a real matrix
`A : Matrix ι ι ℝ` embedded into `Matrix ι ι ℂ`. -/
@[simp]
theorem star_mulVec_ofReal (A : Matrix ι ι ℝ) (v : ι → ℂ) :
    star ((A.map Complex.ofReal).mulVec v) = (A.map Complex.ofReal).mulVec (star v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, star_sum]

private lemma star_mulVecLin_ofReal (A : Matrix ι ι ℝ) (v : ι → ℂ) :
    (A.map Complex.ofReal).mulVecLin (star v) = star ((A.map Complex.ofReal).mulVecLin v) :=
  (star_mulVec_ofReal A v).symm

private lemma pow_sub_smul_star_ofReal (A : Matrix ι ι ℝ) (μ : ℂ) (m : ℕ) (v : ι → ℂ) :
    (((A.map Complex.ofReal).mulVecLin - star μ • (1 : Module.End ℂ (ι → ℂ))) ^ m) (star v) =
      star ((((A.map Complex.ofReal).mulVecLin - μ • (1 : Module.End ℂ (ι → ℂ))) ^ m) v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      star_mulVecLin_ofReal, star_sub, star_smul]

/-- For a real matrix `A : Matrix ι ι ℝ`, entrywise complex conjugation `v ↦ star v` maps the
generalized `μ`-eigenspace of `(A.map Complex.ofReal).mulVecLin` of order `k` onto the
generalized `(star μ)`-eigenspace of order `k`. -/
theorem star_mem_genEigenspace_ofReal_iff (A : Matrix ι ι ℝ) (μ : ℂ) (k : ℕ∞) (v : ι → ℂ) :
    star v ∈ Module.End.genEigenspace (A.map Complex.ofReal).mulVecLin (star μ) k ↔
      v ∈ Module.End.genEigenspace (A.map Complex.ofReal).mulVecLin μ k := by
  simp only [Module.End.mem_genEigenspace, LinearMap.mem_ker, pow_sub_smul_star_ofReal,
    star_eq_zero]

/-- For a real matrix `A : Matrix ι ι ℝ`, `star v` lies in the maximal generalized `(star μ)`-
eigenspace of `(A.map Complex.ofReal).mulVecLin` if and only if `v` lies in the maximal
generalized `μ`-eigenspace. -/
theorem star_mem_maxGenEigenspace_ofReal_iff (A : Matrix ι ι ℝ) (μ : ℂ) (v : ι → ℂ) :
    star v ∈ Module.End.maxGenEigenspace (A.map Complex.ofReal).mulVecLin (star μ) ↔
      v ∈ Module.End.maxGenEigenspace (A.map Complex.ofReal).mulVecLin μ :=
  star_mem_genEigenspace_ofReal_iff A μ ⊤ v

/-- Mathlib's `starLinearEquiv ℂ` maps `Module.End.genEigenspace (A.map Complex.ofReal).mulVecLin
μ k` onto `Module.End.genEigenspace (A.map Complex.ofReal).mulVecLin (star μ) k` for `k : ℕ∞`. -/
theorem map_starLinearEquiv_genEigenspace_ofReal (A : Matrix ι ι ℝ) (μ : ℂ) (k : ℕ∞) :
    (Module.End.genEigenspace (A.map Complex.ofReal).mulVecLin μ k).map
        ((starLinearEquiv ℂ : (ι → ℂ) ≃ₛₗ[starRingEnd ℂ] (ι → ℂ)).toLinearMap) =
      Module.End.genEigenspace (A.map Complex.ofReal).mulVecLin (star μ) k := by
  ext w
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, starLinearEquiv_apply]
  refine ⟨?_, fun hw ↦ ⟨star w, ?_, star_star w⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact (star_mem_genEigenspace_ofReal_iff A μ k v).mpr hv
  · exact (star_mem_genEigenspace_ofReal_iff A μ k (star w)).mp (by simpa [star_star] using hw)

/-- Mathlib's `starLinearEquiv ℂ` maps `Module.End.maxGenEigenspace
(A.map Complex.ofReal).mulVecLin μ` onto `Module.End.maxGenEigenspace
(A.map Complex.ofReal).mulVecLin (star μ)`. -/
theorem map_starLinearEquiv_maxGenEigenspace_ofReal (A : Matrix ι ι ℝ) (μ : ℂ) :
    (Module.End.maxGenEigenspace (A.map Complex.ofReal).mulVecLin μ).map
        ((starLinearEquiv ℂ : (ι → ℂ) ≃ₛₗ[starRingEnd ℂ] (ι → ℂ)).toLinearMap) =
      Module.End.maxGenEigenspace (A.map Complex.ofReal).mulVecLin (star μ) :=
  map_starLinearEquiv_genEigenspace_ofReal A μ ⊤

/-- Conjugate-linear isomorphism between `genEigenspace μ k` and
`genEigenspace (starRingEnd ℂ μ) k` for a real matrix `A : Matrix ι ι ℝ` embedded into
`Matrix ι ι ℂ`. -/
@[simps apply symm_apply]
def genEigenspaceConjEquiv (A : Matrix ι ι ℝ) (μ : ℂ) (k : ℕ∞) :
    Module.End.genEigenspace (A.map Complex.ofReal).mulVecLin μ k ≃ₛₗ[starRingEnd ℂ]
      Module.End.genEigenspace (A.map Complex.ofReal).mulVecLin (starRingEnd ℂ μ) k where
  toFun v := ⟨star v.1, (star_mem_genEigenspace_ofReal_iff A μ k v.1).mpr v.2⟩
  invFun w := ⟨star w.1, (star_mem_genEigenspace_ofReal_iff A μ k (star w.1)).mp <| by
    have hw : w.1 ∈ Module.End.genEigenspace (A.map Complex.ofReal).mulVecLin (star μ) k := w.2
    simpa only [star_star] using hw⟩
  map_add' u v := Subtype.ext (star_add u.1 v.1)
  map_smul' c v := Subtype.ext (star_smul c v.1)
  left_inv v := Subtype.ext (star_star v.1)
  right_inv w := Subtype.ext (star_star w.1)

/-- Conjugate-linear isomorphism between intersections of maximal generalized eigenspaces of two
real matrices `A, L : Matrix ι ι ℝ` at `(μ, ν)` and `(starRingEnd ℂ μ, starRingEnd ℂ ν)`. -/
@[simps apply symm_apply]
def maxGenEigenspaceInterConjEquiv (A L : Matrix ι ι ℝ) (μ ν : ℂ) :
    ↥(Module.End.maxGenEigenspace (A.map Complex.ofReal).mulVecLin μ ⊓
        Module.End.maxGenEigenspace (L.map Complex.ofReal).mulVecLin ν) ≃ₛₗ[starRingEnd ℂ]
      ↥(Module.End.maxGenEigenspace (A.map Complex.ofReal).mulVecLin (starRingEnd ℂ μ) ⊓
        Module.End.maxGenEigenspace (L.map Complex.ofReal).mulVecLin (starRingEnd ℂ ν)) where
  toFun v := ⟨star v.1,
    (star_mem_maxGenEigenspace_ofReal_iff A μ v.1).mpr v.2.1,
    (star_mem_maxGenEigenspace_ofReal_iff L ν v.1).mpr v.2.2⟩
  invFun w := ⟨star w.1,
    (star_mem_maxGenEigenspace_ofReal_iff A μ (star w.1)).mp <| by
      have hw : w.1 ∈ Module.End.maxGenEigenspace (A.map Complex.ofReal).mulVecLin (star μ) := w.2.1
      simpa only [star_star] using hw,
    (star_mem_maxGenEigenspace_ofReal_iff L ν (star w.1)).mp <| by
      have hw : w.1 ∈ Module.End.maxGenEigenspace (L.map Complex.ofReal).mulVecLin (star ν) := w.2.2
      simpa only [star_star] using hw⟩
  map_add' u v := Subtype.ext (star_add u.1 v.1)
  map_smul' c v := Subtype.ext (star_smul c v.1)
  left_inv v := Subtype.ext (star_star v.1)
  right_inv w := Subtype.ext (star_star w.1)

/-- **Complex-conjugate invariance of generalized-eigenspace intersections for real matrices**:
for any `A, L : Matrix ι ι ℝ` and `μ, ν : ℂ`,
`dim (E_μ^∞(A) ∩ E_ν^∞(L)) = dim (E_{star μ}^∞(A) ∩ E_{star ν}^∞(L))`. -/
theorem finrank_maxGenEigenspace_inter_conj (A L : Matrix ι ι ℝ) (μ ν : ℂ) :
    Module.finrank ℂ ↥(Module.End.maxGenEigenspace (A.map Complex.ofReal).mulVecLin μ ⊓
        Module.End.maxGenEigenspace (L.map Complex.ofReal).mulVecLin ν) =
      Module.finrank ℂ ↥(Module.End.maxGenEigenspace (A.map Complex.ofReal).mulVecLin (star μ) ⊓
        Module.End.maxGenEigenspace (L.map Complex.ofReal).mulVecLin (star ν)) :=
  (maxGenEigenspaceInterConjEquiv A L μ ν).finrank_eqₛₗ

end RealConjugation

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

private lemma tendsto_inv_nat_add_one_complex :
    Tendsto (fun k : ℕ ↦ ((k : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun k : ℕ ↦ ‖((k : ℂ) + 1)⁻¹‖) = fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) := by
    ext k
    rw [one_div, norm_inv, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Positive `Fin 2` upper-triangular witness**: along
`B k = Matrix.of ![![1 + ((k : ℂ) + 1)⁻¹, 1], ![0, 1 - ((k : ℂ) + 1)⁻¹]]` converging to the
non-diagonalizable Jordan block `L = Matrix.of ![![1, 1], ![0, 1]]`:
1. Eventually all roots of `(B k).charpoly` lie in `Metric.ball 1 (1 / 2)`, with `countP = 2 =
   L.charpoly.roots.count 1`.
2. `Module.finrank ℂ (Module.End.maxGenEigenspace L.mulVecLin 1) = L.charpoly.rootMultiplicity 1
   = 2`, while `Module.End.eigenspace L.mulVecLin 1 ≠ Module.End.maxGenEigenspace L.mulVecLin 1`. -/
theorem upperTriangularJordan_witness :
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun k ↦ Matrix.of ![![1 + ((k : ℂ) + 1)⁻¹, 1], ![0, 1 - ((k : ℂ) + 1)⁻¹]]
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
    (∀ᶠ k in atTop, ∀ z ∈ (B k).charpoly.roots, z ∈ Metric.ball (1 : ℂ) (1 / 2)) ∧
      (∀ ν ∈ L.charpoly.roots.toFinset, ∀ [DecidablePred (· ∈ Metric.ball ν (1 / 2))],
        ∀ᶠ k in atTop,
          Multiset.countP (· ∈ Metric.ball ν (1 / 2)) (B k).charpoly.roots =
            L.charpoly.roots.count ν) ∧
      (Module.finrank ℂ (Module.End.maxGenEigenspace L.mulVecLin 1) = 2 ∧
        Module.End.eigenspace L.mulVecLin 1 ≠ Module.End.maxGenEigenspace L.mulVecLin 1) := by
  classical
  intro B L
  have hBL : Tendsto B atTop (𝓝 L) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [B, L] using tendsto_const_nhds.add tendsto_inv_nat_add_one_complex
    · simp [B, L]
    · simp [B, L]
    · simpa [B, L] using tendsto_const_nhds.sub tendsto_inv_nat_add_one_complex
  have hL_ut : L.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hL_char : L.charpoly = (X - C (1 : ℂ)) ^ 2 := by
    rw [Matrix.charpoly_of_isUpperTriangular L hL_ut, Fin.prod_univ_two]
    simp [L, sq]
  have hL_toFinset : L.charpoly.roots.toFinset = {1} := by
    rw [hL_char, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
    ext z
    simp
  have hdisj : ∀ ν₁ ∈ L.charpoly.roots.toFinset, ∀ ν₂ ∈ L.charpoly.roots.toFinset,
      ν₁ ≠ ν₂ → Disjoint (Metric.ball ν₁ (1 / 2)) (Metric.ball ν₂ (1 / 2)) := by
    intro ν₁ h₁ ν₂ h₂ hne
    rw [hL_toFinset, Finset.mem_singleton] at h₁ h₂
    exact (hne (h₁.trans h₂.symm)).elim
  obtain ⟨hmem, hcnt⟩ := Polynomial.eventually_roots_mem_iUnion_and_countP_eq
    (P := fun k ↦ (B k).charpoly) (Q := L.charpoly) (d := Fintype.card (Fin 2))
    (fun k ↦ Matrix.charpoly_monic (B k)) (Matrix.charpoly_monic L)
    (fun k ↦ Matrix.charpoly_natDegree_eq_dim (B k)) (Matrix.charpoly_natDegree_eq_dim L)
    (fun m ↦ Matrix.tendsto_charpoly_coeff hBL m) (by norm_num : (0 : ℝ) < 1 / 2) hdisj
  have hmem1 : ∀ᶠ k in atTop, ∀ z ∈ (B k).charpoly.roots, z ∈ Metric.ball (1 : ℂ) (1 / 2) := by
    filter_upwards [hmem] with k hk z hz
    obtain ⟨ν, hν, hzν⟩ := hk z hz
    rw [hL_toFinset, Finset.mem_singleton] at hν
    exact hν ▸ hzν
  have hfr : Module.finrank ℂ (Module.End.maxGenEigenspace L.mulVecLin 1) = 2 := by
    rw [Matrix.finrank_maxGenEigenspace_eq_rootMultiplicity, hL_char,
      Polynomial.rootMultiplicity_X_sub_C_pow]
  have hne_eig : Module.End.eigenspace L.mulVecLin 1 ≠
      Module.End.maxGenEigenspace L.mulVecLin 1 := by
    intro heq
    let e₁ : Fin 2 → ℂ := ![0, 1]
    have hstep1 : (L.mulVecLin - (1 : Module.End ℂ (Fin 2 → ℂ))) e₁ = ![1, 0] := by
      ext i; fin_cases i <;> simp [L, e₁]
    have hstep2 : (L.mulVecLin - (1 : Module.End ℂ (Fin 2 → ℂ))) ![1, 0] = 0 := by
      ext i; fin_cases i <;> simp [L]
    have he₁_max : e₁ ∈ Module.End.maxGenEigenspace L.mulVecLin 1 := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      rw [one_smul, pow_two, mul_apply_eq_comp, hstep1, hstep2]
    have he₁_eig : e₁ ∈ Module.End.eigenspace L.mulVecLin 1 := heq.symm ▸ he₁_max
    rw [Module.End.mem_eigenspace_iff] at he₁_eig
    simpa [L, e₁, Matrix.mulVec, dotProduct] using congrFun he₁_eig 0
  exact ⟨hmem1, fun ν hν _ ↦ by convert hcnt ν hν, hfr, hne_eig⟩

/-- **Concrete real `Fin 2` rotation witness**: for `R = Matrix.of ![![0, -1], ![1, 0]]`,
`Module.End.maxGenEigenspace (R.map Complex.ofReal).mulVecLin Complex.I ⊓
Module.End.maxGenEigenspace ((-R).map Complex.ofReal).mulVecLin (-Complex.I)` and its conjugate
counterpart both have complex dimension `1`, and `Matrix.finrank_maxGenEigenspace_inter_conj`
equates them. -/
theorem rotationQuarterTurn_inter_conj_witness :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    Module.finrank ℂ ↥(Module.End.maxGenEigenspace (R.map Complex.ofReal).mulVecLin Complex.I ⊓
        Module.End.maxGenEigenspace ((-R).map Complex.ofReal).mulVecLin (-Complex.I)) =
      Module.finrank ℂ
        ↥(Module.End.maxGenEigenspace (R.map Complex.ofReal).mulVecLin (-Complex.I) ⊓
          Module.End.maxGenEigenspace ((-R).map Complex.ofReal).mulVecLin Complex.I) ∧
      Module.finrank ℂ ↥(Module.End.maxGenEigenspace (R.map Complex.ofReal).mulVecLin Complex.I ⊓
        Module.End.maxGenEigenspace ((-R).map Complex.ofReal).mulVecLin (-Complex.I)) = 1 := by
  intro R
  have hconj := Matrix.finrank_maxGenEigenspace_inter_conj R (-R) Complex.I (-Complex.I)
  rw [show (star Complex.I : ℂ) = -Complex.I by simp,
    show (star (-Complex.I) : ℂ) = Complex.I by simp] at hconj
  refine ⟨hconj, ?_⟩
  let W := Module.End.maxGenEigenspace (R.map Complex.ofReal).mulVecLin Complex.I ⊓
    Module.End.maxGenEigenspace ((-R).map Complex.ofReal).mulVecLin (-Complex.I)
  have hcharR : (R.map Complex.ofReal).charpoly = X ^ 2 + 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]; simp [R, Matrix.charmatrix, sq]
  have hmultR : (R.map Complex.ofReal).charpoly.rootMultiplicity Complex.I = 1 := by
    have hfac : (R.map Complex.ofReal).charpoly =
        (X - C Complex.I) * (X - C (-Complex.I)) := by
      rw [hcharR]
      calc X ^ 2 + 1 = X ^ 2 - C (Complex.I ^ 2) := by simp [Complex.I_sq]
        _ = (X - C Complex.I) * (X - C (-Complex.I)) := by simp only [map_pow, map_neg]; ring
    have hne_I : Complex.I ≠ -Complex.I := fun h ↦ by
      have him := congrArg Complex.im h; norm_num at him
    rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C]
    simp [hne_I]
  have hle : Module.finrank ℂ W ≤ 1 := by
    calc Module.finrank ℂ W
        ≤ Module.finrank ℂ
            (Module.End.maxGenEigenspace (R.map Complex.ofReal).mulVecLin Complex.I) :=
          Submodule.finrank_mono inf_le_left
      _ = (R.map Complex.ofReal).charpoly.rootMultiplicity Complex.I :=
          Matrix.finrank_maxGenEigenspace_eq_rootMultiplicity (R.map Complex.ofReal) Complex.I
      _ = 1 := hmultR
  have hpos : 0 < Module.finrank ℂ W := by
    let v : Fin 2 → ℂ := ![1, -Complex.I]
    have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
    have hv_memR : v ∈ Module.End.maxGenEigenspace (R.map Complex.ofReal).mulVecLin Complex.I :=
      Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr <| by
        ext i; fin_cases i <;> simp [R, v, Matrix.mulVec, dotProduct])
    have hv_memNegR :
        v ∈ Module.End.maxGenEigenspace ((-R).map Complex.ofReal).mulVecLin (-Complex.I) :=
      Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr <| by
        ext i; fin_cases i <;> simp [R, v, Matrix.mulVec, dotProduct])
    have hnt : Nontrivial W := ⟨⟨⟨v, hv_memR, hv_memNegR⟩, 0, fun h ↦
      hv_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  exact le_antisymm hle hpos

end Witnesses

end Matrix

end
