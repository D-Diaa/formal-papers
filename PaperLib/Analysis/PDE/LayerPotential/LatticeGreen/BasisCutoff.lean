module

public import PaperLib.Analysis.PDE.LayerPotential.LatticeGreen.CubeFolner
public import PaperLib.Analysis.PDE.LayerPotential.SingleLayer
public import PaperLib.Analysis.ToeplitzDistribution.BlockSzego

import PaperLib.Analysis.PDE.LayerPotential.LatticeGreen.CapacityCutoff
import PaperLib.Analysis.PDE.LayerPotential.LatticeGreen.EnergyDuality
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Equilibrium Capacitance Positivity, Basis Cutoffs, and Zero-Momentum Kernel

This module combines three-dimensional single-layer Dirichlet energy duality, smooth sub-extensive
periodic capacity cutoffs under linear Bravais basis rectification, and cube Følner Bloch–Toeplitz
Rayleigh limits to prove the zero-quasi-momentum charge-neutrality kernel identity
$\Phi(0)\,\mathbf{1} = 0$:
1. `LayerPotential.posSemidef_and_subsum_le_of_singleLayerOp_eq` proves that any finite-array
   equilibrium capacitance matrix arising from single-layer solutions $\mathcal{S}_\Omega \psi_b =
   \chi_{\partial\Omega_b}$ is Hermitian positive semidefinite over $\mathbb{C}$ and satisfies a
   Dirichlet-energy upper bound on every indicator sub-sum compatible with a smooth compactly
   supported test function.
2. `LayerPotential.exists_lattice_basis_capacity_cutoff` constructs, for any $1 \le d \le 3$
   linearly independent Bravais basis vectors in $\mathbb{R}^d \times \{0\}^{3-d}$ and any compact
   subset $K$ of the open unit cell, smooth compactly supported cutoffs equal to $1$ on
   $K + \Lambda(m)$ for $m \in [-M, M]^d$, equal to $0$ on $K + \Lambda(m)$ for
   $m \notin [-M, M]^d$, and with Dirichlet energy $o((2M + 1)^d)$.
3. `LayerPotential.symbol_zero_mulVec_one_of_truncated_bounds` passes from finite-array positive
   semidefiniteness and sub-extensive cube-sum bounds to $(Phi\ 0) *ᵥ \mathbf{1} = 0$ via Bloch
   Rayleigh-quotient convergence along `latticeCubeFinset` and positive-semidefinite kernel
   characterization.

## Main declarations

* `LayerPotential.posSemidef_and_subsum_le_of_singleLayerOp_eq`: complex positive semidefiniteness
  and smooth cutoff sub-sum Dirichlet bound for equilibrium capacitance matrices.
* `LayerPotential.exists_lattice_basis_capacity_cutoff`: smooth sub-extensive periodic capacity
  cutoff adapted to an arbitrary Bravais lattice basis and compact unit-cell inclusion set.
* `LayerPotential.symbol_zero_mulVec_one_of_truncated_bounds`: abstract Toeplitz-limit criterion
  yielding `(Phi 0) *ᵥ (fun _ ↦ (1 : ℂ)) = 0`.
-/

@[expose] public section

noncomputable section

namespace LayerPotential

open Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace
open scoped Matrix NNReal Topology

/-! ### 1. Positive Semidefiniteness and Cutoff Sub-Sum Bound for Equilibrium Capacitance -/

private lemma ae_sum_smul_componentIndicatorLp {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    (w : ι → ℝ) (t : Finset ι) :
    (((∑ b ∈ t, w b • componentIndicatorLp hfam b :
        Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω c))) :
        EuclideanSpace ℝ (Fin 3) → ℝ)) =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω c)]
      fun x ↦ ∑ b ∈ t, w b * (frontier (Ω b)).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω c))
  | insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    filter_upwards [
      Lp.coeFn_add (w b • componentIndicatorLp hfam b)
        (∑ c ∈ t, w c • componentIndicatorLp hfam c),
      Lp.coeFn_smul (w b) (componentIndicatorLp hfam b),
      coeFn_componentIndicatorLp hfam b, ih] with x hadd hsmul hcb ht
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hcb, ht]

/-- **Complex positive semidefiniteness and Dirichlet cutoff sub-sum bound for equilibrium
capacitance matrices**: if $\mathcal{S}_\Omega \psi_b = \chi_{\partial\Omega_b}$ and
$C_{ab} = -\langle \psi_b, \chi_{\partial\Omega_a} \rangle_{\mathbb{R}}$ on a nonempty finite
disjoint resonator family, then $C$ (cast to $\mathbb{C}$) is Hermitian positive semidefinite and
every indicator sub-sum compatible with $v \in C_c^\infty(\mathbb{R}^3)$ is bounded by
$\int_{\mathbb{R}^3} |\nabla v|^2\,dx$. -/
theorem posSemidef_and_subsum_le_of_singleLayerOp_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℝ} {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hfam : IsDisjointResonatorFamily s Ω) (Cmat : Matrix ι ι ℝ)
    (ψ : ι → Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω c)))
    (hS : ∀ b : ι,
      singleLayerOp hfam.isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain (ψ b) =
        componentIndicatorLp hfam b)
    (hC : ∀ a b : ι, Cmat a b = -⟪ψ b, componentIndicatorLp hfam a⟫_ℝ) :
    (Cmat.map Complex.ofReal).PosSemidef ∧
    ∀ (P : ι → Prop) [DecidablePred P] (v : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ ∞ v → HasCompactSupport v →
      (∀ a : ι, P a → ∀ x ∈ frontier (Ω a), v x = 1) →
      (∀ a : ι, ¬ P a → ∀ x ∈ frontier (Ω a), v x = 0) →
      (∑ a : ι, ∑ b : ι, (if P a then (1 : ℝ) else 0) * Cmat a b *
        (if P b then (1 : ℝ) else 0)) ≤
        ∑ k : Fin 3,
          ∫ x : EuclideanSpace ℝ (Fin 3),
            (fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))) ^ 2 := by
  let hU : MeasureTheory.IsBoundedLipschitzDomain (⋃ c, Ω c) :=
    hfam.isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω c)
  have hsymm (a b : ι) : Cmat a b = Cmat b a := by
    rw [hC a b, hC b a, ← hS a, ← hS b, inner_singleLayerOp_eq hU (ψ b) (ψ a), real_inner_comm]
  have hquad (w : ι → ℝ) :
      (∑ a : ι, ∑ b : ι, w a * Cmat a b * w b) =
        -⟪∑ b : ι, w b • ψ b, singleLayerOp hU (∑ a : ι, w a • ψ a)⟫_ℝ := by
    rw [map_sum, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, hS a, real_inner_smul_right, sum_inner, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [real_inner_smul_left, hC a b]
    ring
  have hquad_nn (w : ι → ℝ) : 0 ≤ ∑ a : ι, ∑ b : ι, w a * Cmat a b * w b := by
    rw [hquad w]
    exact neg_nonneg.mpr (singleLayerOp_inner_nonpos hU _)
  have hherm : (Cmat.map Complex.ofReal).IsHermitian := by
    ext a b
    simp [Matrix.conjTranspose_apply, hsymm b a]
  have hpsd : (Cmat.map Complex.ofReal).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun z ↦ ?_
    have hdot : star z ⬝ᵥ ((Cmat.map Complex.ofReal) *ᵥ z) =
        ∑ a : ι, ∑ b : ι, star (z a) * (Cmat a b : ℂ) * z b := by
      simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc, Pi.star_apply]
    rw [hdot, Complex.nonneg_iff]
    have hre : (∑ a : ι, ∑ b : ι, star (z a) * (Cmat a b : ℂ) * z b).re =
        (∑ a : ι, ∑ b : ι, (z a).re * Cmat a b * (z b).re) +
          ∑ a : ι, ∑ b : ι, (z a).im * Cmat a b * (z b).im := by
      simp_rw [Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [RCLike.star_def, Complex.mul_re]
    have him : (∑ a : ι, ∑ b : ι, star (z a) * (Cmat a b : ℂ) * z b).im =
        (∑ a : ι, ∑ b : ι, (z a).re * Cmat a b * (z b).im) -
          ∑ a : ι, ∑ b : ι, (z a).im * Cmat a b * (z b).re := by
      simp_rw [Complex.im_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [RCLike.star_def, Complex.mul_im, Complex.mul_re]
      ring
    have him_swap :
        (∑ a : ι, ∑ b : ι, (z a).im * Cmat a b * (z b).re) =
          ∑ a : ι, ∑ b : ι, (z a).re * Cmat a b * (z b).im := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hsymm b a]
      ring
    refine ⟨?_, ?_⟩
    · rw [hre]
      exact add_nonneg (hquad_nn fun a ↦ (z a).re) (hquad_nn fun a ↦ (z a).im)
    · rw [him, him_swap, sub_self]
  refine ⟨hpsd, fun P _ v hv_smooth hv_supp hv_one hv_zero ↦ ?_⟩
  let w : ι → ℝ := fun a ↦ if P a then 1 else 0
  let Φ : Lp ℝ 2 σ := ∑ b : ι, w b • ψ b
  let Q : ℝ := ∑ a : ι, ∑ b : ι, w a * Cmat a b * w b
  let E : ℝ := ∑ k : Fin 3,
    ∫ x : EuclideanSpace ℝ (Fin 3), (fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))) ^ 2
  change Q ≤ E
  have hQ_nn : 0 ≤ Q := hquad_nn w
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hSΦ : singleLayerOp hU Φ = ∑ b : ι, w b • componentIndicatorLp hfam b := by
    dsimp [Φ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [ContinuousLinearMap.map_smul, hS b]
  have hfront_eq : ∀ x ∈ frontier (⋃ c, Ω c),
      (∑ b : ι, w b * (frontier (Ω b)).indicator (fun _ ↦ (1 : ℝ)) x) = v x := by
    intro x hx
    rw [hfam.frontier_iUnion_eq, mem_iUnion] at hx
    rcases hx with ⟨a, hxa⟩
    rw [Finset.sum_eq_single a]
    · rw [indicator_of_mem hxa, mul_one]
      by_cases hPa : P a
      · simp [w, hPa, hv_one a hPa x hxa]
      · simp [w, hPa, hv_zero a hPa x hxa]
    · intro b _ hba
      have hnot : x ∉ frontier (Ω b) :=
        Set.disjoint_left.mp (hfam.pairwise_disjoint_frontier hba.symm) hxa
      rw [indicator_of_notMem hnot, mul_zero]
    · intro ha_not
      exact (ha_not (Finset.mem_univ a)).elim
  have hae_front : ∀ᵐ x ∂σ,
      (∑ b : ι, w b * (frontier (Ω b)).indicator (fun _ ↦ (1 : ℝ)) x) = v x := by
    dsimp [σ]
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall hfront_eq
  have hae_SΦ : ((singleLayerOp hU Φ : Lp ℝ 2 σ) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ] v := by
    rw [hSΦ]
    exact (ae_sum_smul_componentIndicatorLp hfam w Finset.univ).trans hae_front
  have hint_eq : (∫ x, Φ x * v x ∂σ) = -Q := by
    have hinner : ⟪Φ, singleLayerOp hU Φ⟫_ℝ = ∫ x, Φ x * v x ∂σ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae_SΦ] with x hx
      simp [RCLike.inner_apply, hx, mul_comm]
    have hq := hquad w
    change Q = -⟪Φ, singleLayerOp hU Φ⟫_ℝ at hq
    linarith
  have hduality : Q ^ 2 ≤ Q * E := by
    have hd := sq_integral_mul_le_neg_inner_singleLayerOp_mul_grad hU Φ hv_smooth hv_supp
    change (∫ x, Φ x * v x ∂σ) ^ 2 ≤ (-⟪Φ, singleLayerOp hU Φ⟫_ℝ) * E at hd
    have hq : Q = -⟪Φ, singleLayerOp hU Φ⟫_ℝ := hquad w
    rw [hint_eq, neg_sq, ← hq] at hd
    exact hd
  by_cases hQ0 : Q = 0
  · rw [hQ0]
    exact hE_nn
  · have hQ_pos : 0 < Q := lt_of_le_of_ne' hQ_nn hQ0
    rw [sq] at hduality
    exact le_of_mul_le_mul_left hduality hQ_pos

/-! ### 2. Smooth Periodic Capacity Cutoff Adapted to a Bravais Lattice Basis -/

/-- **Smooth sub-extensive periodic capacity cutoff adapted to a Bravais basis**: for $1 \le d \le
3$, linearly independent vectors $b_1, \dots, b_d \in \mathbb{R}^d \times \{0\}^{3-d}$, a compact
subset $K$ of the open unit cell, and $\varepsilon > 0$, for all sufficiently large $M \in
\mathbb{N}$ there exists $v \in C_c^\infty(\mathbb{R}^3)$ equal to $1$ on $K + \Lambda(m)$ for
$m \in [-M, M]^d$, equal to $0$ on $K + \Lambda(m)$ for $m \notin [-M, M]^d$, and with Dirichlet
energy at most $\varepsilon (2M + 1)^d$. -/
theorem exists_lattice_basis_capacity_cutoff {d : ℕ} (hd₁ : 0 < d) (hd₃ : d ≤ 3)
    {b : Fin d → EuclideanSpace ℝ (Fin 3)}
    (hperp : ∀ (j : Fin d) (k : Fin 3), d ≤ k.1 → b j k = 0)
    (hli : LinearIndependent ℝ b)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hK_sub : K ⊆ {x | ∃ c : Fin d → ℝ, (∀ j, c j ∈ Ioo (0 : ℝ) 1) ∧
      ∃ w : EuclideanSpace ℝ (Fin 3), (∀ k : Fin 3, k.1 < d → w k = 0) ∧
        x = ∑ j, c j • b j + w})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ v : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
        (∀ m ∈ latticeCubeFinset d M, ∀ x ∈ K,
          v (x + ∑ j : Fin d, (m j : ℝ) • b j) = 1) ∧
        (∀ m : Fin d → ℤ, m ∉ latticeCubeFinset d M → ∀ x ∈ K,
          v (x + ∑ j : Fin d, (m j : ℝ) • b j) = 0) ∧
        (∑ k : Fin 3,
          ∫ y : EuclideanSpace ℝ (Fin 3),
            (fderiv ℝ v y (EuclideanSpace.single k (1 : ℝ))) ^ 2) ≤
          ε * (((2 * M + 1) ^ d : ℕ) : ℝ) := by
  classical
  let emb : Fin d → Fin 3 := fun l ↦ ⟨l.1, lt_of_lt_of_le l.2 hd₃⟩
  let Bmat : Matrix (Fin d) (Fin d) ℝ := fun j l ↦ b j (emb l)
  have hdet : Bmat.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have hsum0 : ∑ j : Fin d, u j • b j = 0 := by
      ext k
      rw [PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hk : k.1 < d
      · have hk0 := congrArg (fun f : Fin d → ℝ ↦ f ⟨k.1, hk⟩) hu0
        simpa [Matrix.vecMul, dotProduct, Bmat, emb] using hk0
      · exact Finset.sum_eq_zero fun j _ ↦ by
          rw [PiLp.smul_apply, hperp j k (Nat.le_of_not_lt hk), smul_zero]
    exact hu_ne (funext (Fintype.linearIndependent_iff.mp hli u hsum0))
  have hunit : IsUnit Bmat.det := isUnit_iff_ne_zero.mpr hdet
  let Alin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        if hk : k.1 < d then ∑ l : Fin d, x (emb l) * Bmat⁻¹ l ⟨k.1, hk⟩ else x k
      map_add' := fun x y ↦ by
        ext k
        simp only [PiLp.add_apply]
        split_ifs with hk
        · simp [add_mul, Finset.sum_add_distrib]
        · rfl
      map_smul' := fun r x ↦ by
        ext k
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs with hk
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
        · rfl }
  let Tlin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        if hk : k.1 < d then ∑ j : Fin d, y (emb j) * Bmat j ⟨k.1, hk⟩ else y k
      map_add' := fun x y ↦ by
        ext k
        simp only [PiLp.add_apply]
        split_ifs with hk
        · simp [add_mul, Finset.sum_add_distrib]
        · rfl
      map_smul' := fun r x ↦ by
        ext k
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs with hk
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
        · rfl }
  have hAT : Alin.comp Tlin = LinearMap.id := by
    ext y k
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Alin, Tlin, LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.toLp_apply]
    split_ifs with hk
    · have hemb (l : Fin d) :
          (if hl : (emb l).1 < d then ∑ j : Fin d, y (emb j) * Bmat j ⟨(emb l).1, hl⟩
            else y (emb l)) = ∑ j : Fin d, y (emb j) * Bmat j l :=
        dite_eq_left l.2
      simp_rw [hemb, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hmul := Matrix.mul_nonsing_inv Bmat hunit
      have h1 (j : Fin d) :
          (∑ l : Fin d, y (emb j) * Bmat j l * Bmat⁻¹ l ⟨k.1, hk⟩) =
            if j = ⟨k.1, hk⟩ then y (emb j) else 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j ⟨k.1, hk⟩) hmul
        simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
        rw [hentry]
        split_ifs
        · ring
        · ring
      simp_rw [h1]
      simp [emb]
    · rfl
  have hTA : Tlin.comp Alin = LinearMap.id := by
    ext x k
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Alin, Tlin, LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.toLp_apply]
    split_ifs with hk
    · have hemb (j : Fin d) :
          (if hj : (emb j).1 < d then ∑ l : Fin d, x (emb l) * Bmat⁻¹ l ⟨(emb j).1, hj⟩
            else x (emb j)) = ∑ l : Fin d, x (emb l) * Bmat⁻¹ l j :=
        dite_eq_left j.2
      simp_rw [hemb, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hmul := Matrix.nonsing_inv_mul Bmat hunit
      have h1 (l : Fin d) :
          (∑ j : Fin d, x (emb l) * Bmat⁻¹ l j * Bmat j ⟨k.1, hk⟩) =
            if l = ⟨k.1, hk⟩ then x (emb l) else 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M l ⟨k.1, hk⟩) hmul
        simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
        rw [hentry]
        split_ifs
        · ring
        · ring
      simp_rw [h1]
      simp [emb]
    · rfl
  let Aequiv : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofLinearMap Alin Tlin hAT hTA
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearEquiv := Aequiv
      continuous_toFun := Alin.continuous_of_finiteDimensional
      continuous_invFun := Tlin.continuous_of_finiteDimensional }
  let uBasis (j : Fin d) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun k : Fin 3 ↦
      if hk : k.1 < d then (if (⟨k.1, hk⟩ : Fin d) = j then (1 : ℝ) else 0) else 0
  have hT_basis (j : Fin d) : Tlin (uBasis j) = b j := by
    ext k
    simp only [Tlin, uBasis, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hk
    · have hemb (i : Fin d) :
          (if hi : (emb i).1 < d then (if (⟨(emb i).1, hi⟩ : Fin d) = j then (1 : ℝ) else 0)
            else 0) = if i = j then 1 else 0 :=
        dite_eq_left i.2
      simp_rw [hemb, ite_mul, one_mul, zero_mul]
      simp [Bmat, emb]
    · exact (hperp j k (Nat.le_of_not_lt hk)).symm
  have hA_basis (j : Fin d) : A (b j) = uBasis j := by
    change Alin (b j) = uBasis j
    rw [← hT_basis j]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      L (uBasis j)) hAT
  have hA_perp {w : EuclideanSpace ℝ (Fin 3)} (hw : ∀ k : Fin 3, k.1 < d → w k = 0) :
      A w = w := by
    have hTw : Tlin w = w := by
      ext k
      simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hk
      · rw [hw k hk]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hw (emb j) j.2, zero_mul]
      · rfl
    change Alin w = w
    conv_lhs => rw [← hTw]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) ↦ L w) hAT
  have hA_decomp (c : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin 3))
      (hw : ∀ k : Fin 3, k.1 < d → w k = 0) (k : Fin 3) :
      A (∑ j : Fin d, c j • b j + w) k = if hk : k.1 < d then c ⟨k.1, hk⟩ else w k := by
    rw [map_add, map_sum, hA_perp hw, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [ContinuousLinearEquiv.map_smul, hA_basis, PiLp.smul_apply, uBasis, smul_eq_mul]
    split_ifs with hk
    · rw [hw k hk, add_zero]
      simp [mul_ite]
    · rw [Finset.sum_eq_zero (fun _ _ ↦ mul_zero _), zero_add]
  have hA_lat (m : Fin d → ℤ) (k : Fin 3) :
      A (∑ j : Fin d, (m j : ℝ) • b j) k = if hk : k.1 < d then (m ⟨k.1, hk⟩ : ℝ) else 0 := by
    simpa using hA_decomp (fun j ↦ (m j : ℝ)) 0 (fun _ _ ↦ rfl) k
  have hK_Ioo (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ K) (k : Fin 3) (hk : k.1 < d) :
      A x k ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨c, hc, w, hw, rfl⟩ := hK_sub hx
    rw [hA_decomp c w hw k, dite_eq_left hk]
    exact hc ⟨k.1, hk⟩
  have hbounds : ∃ (δ R : ℝ), 0 < δ ∧ δ < 1 / 4 ∧ 1 ≤ R ∧
      (∀ x ∈ K, ∀ k : Fin 3, k.1 < d → A x k ∈ Icc δ (1 - δ)) ∧
      (∀ x ∈ K, ∀ k : Fin 3, d ≤ k.1 → |A x k| ≤ R) := by
    by_cases hKne : K.Nonempty
    · let g (j : Fin d) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
        min (A x (emb j)) (1 - A x (emb j))
      have hg_cont (j : Fin d) : Continuous (g j) := by
        have hproj : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ A x (emb j) :=
          (EuclideanSpace.proj (emb j)).continuous.comp A.continuous
        exact hproj.min (continuous_const.sub hproj)
      have hg_min (j : Fin d) : ∃ xj ∈ K, ∀ x ∈ K, g j xj ≤ g j x := by
        obtain ⟨xj, hxjK, hmin⟩ := hK.exists_isMinOn hKne (hg_cont j).continuousOn
        exact ⟨xj, hxjK, fun x hx ↦ hmin hx⟩
      choose xj hxjK hxj_le using hg_min
      have hgj_pos (j : Fin d) : 0 < g j (xj j) := by
        have hmem := hK_Ioo (xj j) (hxjK j) (emb j) j.2
        exact lt_min hmem.1 (sub_pos.mpr hmem.2)
      have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd₁⟩, Finset.mem_univ _⟩
      let δ₀ : ℝ := Finset.univ.inf' huniv_ne fun j : Fin d ↦ g j (xj j)
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ hgj_pos j
      let δ : ℝ := min δ₀ (1 / 8)
      obtain ⟨xM, _, hxM_max⟩ :=
        hK.exists_isMaxOn hKne (continuous_norm.comp A.continuous).continuousOn
      let R : ℝ := max 1 ‖A xM‖
      refine ⟨δ, R, lt_min hδ₀_pos (by norm_num),
        (min_le_right δ₀ (1 / 8)).trans_lt (by norm_num), le_max_left 1 _,
        fun x hx k hk ↦ ?_, fun x hx k _ ↦ ?_⟩
      · let j : Fin d := ⟨k.1, hk⟩
        have hle : δ ≤ g j x :=
          (min_le_left δ₀ (1 / 8)).trans
            ((Finset.inf'_le (fun i : Fin d ↦ g i (xj i)) (Finset.mem_univ j)).trans
              (hxj_le j x hx))
        have hemb_j : emb j = k := Fin.ext rfl
        dsimp [g] at hle
        rw [hemb_j] at hle
        exact ⟨hle.trans (min_le_left _ _), by linarith [hle.trans (min_le_right _ _)]⟩
      · have h1 : |A x k| ≤ ‖A x‖ := PiLp.norm_apply_le (A x) k
        have h2 : ‖A x‖ ≤ ‖A xM‖ := hxM_max hx
        exact (h1.trans h2).trans (le_max_right 1 _)
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨1 / 8, 1, by norm_num, by norm_num, le_rfl,
        fun _ hx ↦ False.elim hx, fun _ hx ↦ False.elim hx⟩
  obtain ⟨δ, R, hδ₀, hδ₁, hR, hK_in, hK_tr⟩ := hbounds
  obtain ⟨M₀, hM₀⟩ := exists_pullback_capacity_cutoff hd₁ hd₃ A hδ₀ hδ₁ hR hε
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨v, hv_smooth, hv_supp, hv_one, hv_zero, hv_en⟩ := hM₀ M hM
  refine ⟨v, hv_smooth, hv_supp, fun m hm x hx ↦ ?_, fun m hm x hx ↦ ?_, hv_en⟩
  · refine hv_one _ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [map_add, PiLp.add_apply, hA_lat m k, dite_eq_left hk]
      have hmj := (mem_latticeCubeFinset_iff.mp hm) ⟨k.1, hk⟩
      have h1 : -(M : ℝ) ≤ (m ⟨k.1, hk⟩ : ℝ) := by exact_mod_cast hmj.1
      have h2 : (m ⟨k.1, hk⟩ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmj.2
      have hxk := hK_in x hx k hk
      exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
    · have hnot_lt : ¬ k.1 < d := Nat.not_lt.mpr hk
      have hlat0 : A (∑ j : Fin d, (m j : ℝ) • b j) k = 0 := by
        rw [hA_lat m k]
        simp [hnot_lt]
      rw [map_add, PiLp.add_apply, hlat0, add_zero]
      exact hK_tr x hx k hk
  · refine hv_zero _ ?_
    rw [mem_latticeCubeFinset_iff] at hm
    have hex : ∃ j : Fin d, ¬ (-(M : ℤ) ≤ m j ∧ m j ≤ (M : ℤ)) := by
      by_contra hall
      exact hm fun j ↦ Classical.not_not.mp fun hnj ↦ hall ⟨j, hnj⟩
    rcases hex with ⟨j, hj⟩
    refine ⟨emb j, j.2, ?_⟩
    have hlat_j : A (∑ i : Fin d, (m i : ℝ) • b i) (emb j) = (m j : ℝ) := by
      rw [hA_lat m (emb j), dite_eq_left j.2]
    rw [map_add, PiLp.add_apply, hlat_j]
    have hxj := hK_Ioo x hx (emb j) j.2
    intro hmem
    by_cases hlow : -(M : ℤ) ≤ m j
    · have hhigh : (M : ℤ) + 1 ≤ m j := by omega
      have hhigh_r : (M : ℝ) + 1 ≤ (m j : ℝ) := by exact_mod_cast hhigh
      linarith [hxj.1, hmem.2]
    · have hlow' : m j ≤ -(M : ℤ) - 1 := by omega
      have hlow_r : (m j : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast hlow'
      linarith [hxj.2, hmem.1]

/-! ### 3. Zero-Momentum Kernel from Truncated Positive-Semidefinite Cube Bounds -/

private lemma tendsto_sum_local {α β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset β) {f : β → α → E} {g : β → E}
    (hf : ∀ b ∈ s, Tendsto (f b) l (nhds (g b))) :
    Tendsto (fun a ↦ ∑ b ∈ s, f b a) l (nhds (∑ b ∈ s, g b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma inner_toEuclideanLin_eq_dotProduct {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) (v : EuclideanSpace ℂ κ) :
    ⟪v, A.toEuclideanLin v⟫_ℂ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, dotProduct, Pi.star_apply,
    RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma eq_zero_of_forall_dotProduct_mulVec_eq_zero {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : ∀ x : Fin N → ℂ, star x ⬝ᵥ (D *ᵥ x) = 0) : D = 0 := by
  have hbilin (x y : Fin N → ℂ) : star x ⬝ᵥ (D *ᵥ y) = 0 := by
    have hexp (c : ℂ) :
        star (x + c • y) ⬝ᵥ (D *ᵥ (x + c • y)) =
          star x ⬝ᵥ (D *ᵥ x) + c * (star x ⬝ᵥ (D *ᵥ y)) +
            star c * (star y ⬝ᵥ (D *ᵥ x)) + (star c * c) * (star y ⬝ᵥ (D *ᵥ y)) := by
      simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have h1 : star x ⬝ᵥ (D *ᵥ y) + star y ⬝ᵥ (D *ᵥ x) = 0 := by
      have he1 := hexp 1
      rw [hD (x + (1 : ℂ) • y), hD x, hD y, star_one, one_mul, one_mul, mul_zero, zero_add,
        add_zero] at he1
      exact he1.symm
    have h2 : star x ⬝ᵥ (D *ᵥ y) - star y ⬝ᵥ (D *ᵥ x) = 0 := by
      have heI := hexp Complex.I
      have hstarI : star Complex.I = -Complex.I := by simp
      rw [hD (x + Complex.I • y), hD x, hD y, hstarI, mul_zero, zero_add, add_zero] at heI
      have hIprod : Complex.I * (star x ⬝ᵥ (D *ᵥ y) - star y ⬝ᵥ (D *ᵥ x)) = 0 := by
        linear_combination -heI
      exact (mul_eq_zero.mp hIprod).resolve_left Complex.I_ne_zero
    have htwo : (2 : ℂ) * (star x ⬝ᵥ (D *ᵥ y)) = 0 := by linear_combination h1 + h2
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  ext i j
  let eVec (k : Fin N) : Fin N → ℂ := Pi.single k 1
  have hij := hbilin (eVec i) (eVec j)
  have hstar_s : star (eVec i) = eVec i := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp [eVec]
    · simp [eVec, hk]
  rw [hstar_s] at hij
  dsimp [eVec] at hij
  rw [single_dotProduct, one_mul, mulVec_single_one] at hij
  simpa using hij

private lemma isHermitian_of_forall_im_dotProduct_mulVec_eq_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ}
    (him : ∀ x : Fin N → ℂ, (star x ⬝ᵥ (A *ᵥ x)).im = 0) : A.IsHermitian := by
  have hconj (x : Fin N → ℂ) : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (Aᴴ *ᵥ x) := by
    simp only [dotProduct, mulVec, star_sum, star_mul', star_star, Finset.mul_sum,
      conjTranspose_apply, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hD : ∀ x : Fin N → ℂ, star x ⬝ᵥ ((A - Aᴴ) *ᵥ x) = 0 := fun x ↦ by
    have hself : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) :=
      Complex.ext (by simp) (by simp [him x])
    rw [sub_mulVec, dotProduct_sub, ← hconj x, hself, sub_self]
  have hzero := eq_zero_of_forall_dotProduct_mulVec_eq_zero hD
  exact (sub_eq_zero.mp hzero).symm

/-- **Zero-momentum Bloch kernel from truncated positive-semidefinite cube sub-sums**: if the
Fourier coefficients of $\Phi$ are the $r \to +\infty$ limits of positive-semidefinite finite
truncations whose real entry sums on $[-M, M]^d \times \mathrm{Fin}\,N$ are eventually at most
$\varepsilon (2M + 1)^d$ for every $\varepsilon > 0$ and large $M$, then
$\Phi(0)\,\mathbf{1} = 0$. -/
theorem symbol_zero_mulVec_one_of_truncated_bounds {d N : ℕ} (hd : 0 < d)
    (Phi : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    (T : ℝ → (Fin d → ℤ) → (Fin d → ℤ) → Fin N → Fin N → ℂ)
    (hlim : ∀ (m n : Fin d → ℤ) (i j : Fin N),
      Tendsto (fun r : ℝ ↦ T r m n i j) atTop
        (nhds (UnitAddTorus.mFourierCoeff (fun theta ↦ Phi theta i j) (m - n))))
    (hpsd : ∀ I : Finset (Fin d → ℤ),
      ∀ᶠ r : ℝ in atTop,
        (Matrix.of fun p q : ↥I × Fin N ↦ T r p.1.1 q.1.1 p.2 q.2).PosSemidef)
    (hsub : ∀ {ε : ℝ}, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∀ᶠ r : ℝ in atTop,
        (∑ p : ↥(latticeCubeFinset d M) × Fin N,
          ∑ q : ↥(latticeCubeFinset d M) × Fin N,
            (T r p.1.1 q.1.1 p.2 q.2).re) ≤
          ε * (((2 * M + 1) ^ d : ℕ) : ℝ)) :
    (Phi 0) *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
  have hbt_psd (I : Finset (Fin d → ℤ)) : (Matrix.blockToeplitzMatrix Phi I).PosSemidef := by
    let Mr (r : ℝ) : Matrix (↥I × Fin N) (↥I × Fin N) ℂ :=
      Matrix.of fun p q ↦ T r p.1.1 q.1.1 p.2 q.2
    have hMr_lim (p q : ↥I × Fin N) :
        Tendsto (fun r : ℝ ↦ Mr r p q) atTop (nhds (Matrix.blockToeplitzMatrix Phi I p q)) := by
      rw [Matrix.blockToeplitzMatrix_apply]
      exact hlim p.1.1 q.1.1 p.2 q.2
    have hherm : (Matrix.blockToeplitzMatrix Phi I).IsHermitian := by
      ext p q
      have hstar_lim : Tendsto (fun r : ℝ ↦ star (Mr r q p)) atTop
          (nhds (star (Matrix.blockToeplitzMatrix Phi I q p))) := (hMr_lim q p).star
      have hev_eq : (fun r : ℝ ↦ star (Mr r q p)) =ᶠ[atTop] fun r : ℝ ↦ Mr r p q :=
        (hpsd I).mono fun r hr ↦ by
          dsimp [Mr]
          simpa [Matrix.conjTranspose_apply] using
            congrArg (fun M : Matrix (↥I × Fin N) (↥I × Fin N) ℂ ↦ M p q) hr.isHermitian
      exact tendsto_nhds_unique (hstar_lim.congr' hev_eq) (hMr_lim p q)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
    have hq_lim : Tendsto (fun r : ℝ ↦ star x ⬝ᵥ (Mr r *ᵥ x)) atTop
        (nhds (star x ⬝ᵥ (Matrix.blockToeplitzMatrix Phi I *ᵥ x))) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact tendsto_sum_local Finset.univ fun p _ ↦
        tendsto_sum_local Finset.univ fun q _ ↦
          ((hMr_lim p q).mul_const (x q)).const_mul (star (x p))
    have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hq_lim
    have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hq_lim
    have hev_re : ∀ᶠ r : ℝ in atTop, 0 ≤ (star x ⬝ᵥ (Mr r *ᵥ x)).re :=
      (hpsd I).mono fun r hr ↦ (Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg x)).1
    have hev_im : (fun r : ℝ ↦ (star x ⬝ᵥ (Mr r *ᵥ x)).im) =ᶠ[atTop] fun _ : ℝ ↦ (0 : ℝ) :=
      (hpsd I).mono fun r hr ↦ (Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg x)).2.symm
    exact Complex.nonneg_iff.mpr
      ⟨ge_of_tendsto hre_lim hev_re,
        (tendsto_nhds_unique (him_lim.congr' hev_im) tendsto_const_nhds).symm⟩
  have hfolner : Matrix.IsFolnerFamily atTop (latticeCubeFinset d) :=
    isFolnerFamily_latticeCubeFinset hd
  have hPhi0_quad_nn (x : Fin N → ℂ) : 0 ≤ star x ⬝ᵥ ((Phi 0) *ᵥ x) := by
    let u : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 x
    have hbloch := Matrix.tendsto_inner_blochVector_blockToeplitzMatrix Phi hfolner 0 u
    rw [inner_toEuclideanLin_eq_dotProduct] at hbloch
    have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hbloch
    have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hbloch
    have hM_nn (M : ℕ) :
        0 ≤ ⟪Matrix.blochVector (latticeCubeFinset d M) 0 u,
          (Matrix.blockToeplitzMatrix Phi (latticeCubeFinset d M)).toEuclideanLin
            (Matrix.blochVector (latticeCubeFinset d M) 0 u)⟫_ℂ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      exact (hbt_psd (latticeCubeFinset d M)).dotProduct_mulVec_nonneg _
    exact Complex.nonneg_iff.mpr
      ⟨ge_of_tendsto' hre_lim fun M ↦ (Complex.nonneg_iff.mp (hM_nn M)).1,
        tendsto_nhds_unique
          (tendsto_const_nhds.congr fun M ↦ (Complex.nonneg_iff.mp (hM_nn M)).2) him_lim⟩
  have hPhi0_herm : (Phi 0).IsHermitian :=
    isHermitian_of_forall_im_dotProduct_mulVec_eq_zero fun x ↦
      (Complex.nonneg_iff.mp (hPhi0_quad_nn x)).2.symm
  have hPhi0_psd : (Phi 0).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hPhi0_herm hPhi0_quad_nn
  let oneVec : Fin N → ℂ := fun _ ↦ 1
  let u₁ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 oneVec
  have hre_le_eps : ∀ {ε : ℝ}, 0 < ε → (star oneVec ⬝ᵥ ((Phi 0) *ᵥ oneVec)).re ≤ ε := by
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := hsub hε
    have hbloch := Matrix.tendsto_inner_blochVector_blockToeplitzMatrix Phi hfolner 0 u₁
    rw [inner_toEuclideanLin_eq_dotProduct] at hbloch
    have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hbloch
    refine le_of_tendsto hre_lim ((eventually_ge_atTop M₀).mono fun M hM ↦ ?_)
    let I := latticeCubeFinset d M
    have hcard_eq : I.card = (2 * M + 1) ^ d := card_latticeCubeFinset d M
    have hcard_pos : (0 : ℝ) < I.card := by
      rw [hcard_eq]
      positivity
    have hbloch_entry (p : ↥I × Fin N) :
        (Matrix.blochVector I 0 u₁).ofLp p = (Real.sqrt I.card : ℂ)⁻¹ := by
      have hm0 : UnitAddTorus.mFourier (-p.1.1) (0 : UnitAddTorus (Fin d)) = 1 := by
        simp [UnitAddTorus.mFourier, fourier_apply]
      simp [Matrix.blochVector_ofLp_apply, hm0, u₁, oneVec]
    have hrayleigh_eq :
        (⟪Matrix.blochVector I 0 u₁,
            (Matrix.blockToeplitzMatrix Phi I).toEuclideanLin (Matrix.blochVector I 0 u₁)⟫_ℂ).re =
          (I.card : ℝ)⁻¹ *
            ∑ p : ↥I × Fin N, ∑ q : ↥I × Fin N, (Matrix.blockToeplitzMatrix Phi I p q).re := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      have hsum_c :
          star (Matrix.blochVector I 0 u₁).ofLp ⬝ᵥ
              (Matrix.blockToeplitzMatrix Phi I *ᵥ (Matrix.blochVector I 0 u₁).ofLp) =
            (((I.card : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ p : ↥I × Fin N, ∑ q : ↥I × Fin N, Matrix.blockToeplitzMatrix Phi I p q := by
        simp only [dotProduct, mulVec, Pi.star_apply, hbloch_entry, Finset.mul_sum]
        have hinv_sq :
            star ((Real.sqrt I.card : ℂ)⁻¹) * (Real.sqrt I.card : ℂ)⁻¹ =
              (((I.card : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
            ← sq, Real.sq_sqrt hcard_pos.le, Complex.ofReal_inv]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        calc star ((Real.sqrt I.card : ℂ)⁻¹) *
              (Matrix.blockToeplitzMatrix Phi I p q * (Real.sqrt I.card : ℂ)⁻¹)
            = (star ((Real.sqrt I.card : ℂ)⁻¹) * (Real.sqrt I.card : ℂ)⁻¹) *
                Matrix.blockToeplitzMatrix Phi I p q := by ring
          _ = (((I.card : ℝ)⁻¹ : ℝ) : ℂ) * Matrix.blockToeplitzMatrix Phi I p q := by rw [hinv_sq]
      rw [hsum_c, Complex.re_ofReal_mul]
      congr 1
      simp_rw [Complex.re_sum]
    have hsum_bt_le :
        (∑ p : ↥I × Fin N, ∑ q : ↥I × Fin N, (Matrix.blockToeplitzMatrix Phi I p q).re) ≤
          ε * (((2 * M + 1) ^ d : ℕ) : ℝ) := by
      have hsum_lim :
          Tendsto
            (fun r : ℝ ↦ ∑ p : ↥I × Fin N, ∑ q : ↥I × Fin N, (T r p.1.1 q.1.1 p.2 q.2).re)
            atTop
            (nhds (∑ p : ↥I × Fin N, ∑ q : ↥I × Fin N,
              (Matrix.blockToeplitzMatrix Phi I p q).re)) := by
        simp_rw [Matrix.blockToeplitzMatrix_apply]
        exact tendsto_sum_local Finset.univ fun p _ ↦
          tendsto_sum_local Finset.univ fun q _ ↦
            Complex.continuous_re.continuousAt.tendsto.comp (hlim p.1.1 q.1.1 p.2 q.2)
      exact le_of_tendsto hsum_lim (hM₀ M hM)
    change (⟪Matrix.blochVector I 0 u₁,
        (Matrix.blockToeplitzMatrix Phi I).toEuclideanLin (Matrix.blochVector I 0 u₁)⟫_ℂ).re ≤ ε
    rw [hrayleigh_eq]
    have hcard_cast : (I.card : ℝ) = (((2 * M + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hcard_eq
    calc (I.card : ℝ)⁻¹ *
          ∑ p : ↥I × Fin N, ∑ q : ↥I × Fin N, (Matrix.blockToeplitzMatrix Phi I p q).re
        ≤ (I.card : ℝ)⁻¹ * (ε * (I.card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard_pos.le)
          rwa [hcard_cast]
      _ = ε := by field_simp [hcard_pos.ne']
  have hre_nonpos : (star oneVec ⬝ᵥ ((Phi 0) *ᵥ oneVec)).re ≤ 0 := by
    by_contra hgt
    rw [not_le] at hgt
    linarith [hre_le_eps (half_pos hgt)]
  have hnn_one := Complex.nonneg_iff.mp (hPhi0_psd.dotProduct_mulVec_nonneg oneVec)
  have hquad_zero : star oneVec ⬝ᵥ ((Phi 0) *ᵥ oneVec) = 0 :=
    Complex.ext (le_antisymm hre_nonpos hnn_one.1) hnn_one.2.symm
  exact hPhi0_psd.dotProduct_mulVec_zero_iff.mp hquad_zero

private lemma sum_sub_finset_prod_local {d N : ℕ} {I J : Finset (Fin d → ℤ)} (hIJ : I ⊆ J)
    (g : ↥J × Fin N → ℝ) :
    (∑ p : ↥I × Fin N, g (⟨p.1.1, hIJ p.1.2⟩, p.2)) =
      ∑ a : ↥J × Fin N, (if a.1.1 ∈ I then (1 : ℝ) else 0) * g a := by
  classical
  let emb : ↥I × Fin N ↪ ↥J × Fin N :=
    ⟨fun p ↦ (⟨p.1.1, hIJ p.1.2⟩, p.2), fun p q h ↦ by
      rcases p with ⟨⟨pm, hp⟩, pi⟩
      rcases q with ⟨⟨qm, hq⟩, qi⟩
      cases h
      rfl⟩
  change (∑ p : ↥I × Fin N, g (emb p)) = _
  rw [← Finset.sum_map Finset.univ emb g]
  have hcongr :
      (∑ a ∈ Finset.univ.map emb, g a) =
        ∑ a ∈ Finset.univ.map emb, (if a.1.1 ∈ I then (1 : ℝ) else 0) * g a := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rcases Finset.mem_map.mp ha with ⟨p, _, rfl⟩
    have hemb_p : (emb p).1.1 = p.1.1 := rfl
    rw [hemb_p, ite_eq_left p.1.2, one_mul]
  rw [hcongr]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha_not ↦ ?_
  have hnotI : a.1.1 ∉ I := fun haI ↦
    ha_not (Finset.mem_map.mpr ⟨(⟨a.1.1, haI⟩, a.2), Finset.mem_univ _, rfl⟩)
  simp [hnotI]

/-- **Zero-quasi-momentum charge-neutrality kernel for periodic resonator arrays**: combining
equilibrium capacitance positive semidefiniteness, smooth sub-extensive Bravais cutoffs, and cube
Følner Bloch limits yields `(Phi 0) *ᵥ (fun _ ↦ (1 : ℂ)) = 0`. -/
theorem zero_mulVec_one_of_periodic_resonator_family {d N : ℕ} (hd₁ : 0 < d) (hd₃ : d ≤ 3)
    (hN : 0 < N) {s : ℝ} {b : Fin d → EuclideanSpace ℝ (Fin 3)}
    (hperp : ∀ (j : Fin d) (k : Fin 3), d ≤ k.1 → b j k = 0)
    (hli : LinearIndependent ℝ b)
    {D : Fin N → Set (EuclideanSpace ℝ (Fin 3))}
    (hD_res : ∀ i : Fin N, IsResonatorInclusion s (D i))
    (hD_sub : ∀ i : Fin N, closure (D i) ⊆
      {x | ∃ c : Fin d → ℝ, (∀ j, c j ∈ Ioo (0 : ℝ) 1) ∧
        ∃ w : EuclideanSpace ℝ (Fin 3), (∀ k : Fin 3, k.1 < d → w k = 0) ∧
          x = ∑ j, c j • b j + w})
    (hfam_fin : ∀ J : Finset (Fin d → ℤ),
      IsDisjointResonatorFamily s
        (fun p : ↥J × Fin N ↦
          (fun x ↦ x + ∑ j : Fin d, (p.1.1 j : ℝ) • b j) '' D p.2))
    (Cfam : ∀ J : Finset (Fin d → ℤ), Matrix (↥J × Fin N) (↥J × Fin N) ℝ)
    (hCfam : ∀ J : Finset (Fin d → ℤ),
      Cfam J = 0 ∨
        ∀ q : ↥J × Fin N,
          ∃ (_ : Nonempty (↥J × Fin N))
            (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure
              (⋃ p : ↥J × Fin N,
                (fun x ↦ x + ∑ j : Fin d, (p.1.1 j : ℝ) • b j) '' D p.2))),
            singleLayerOp (hfam_fin J).isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain ψ =
              componentIndicatorLp (hfam_fin J) q ∧
            ∀ p : ↥J × Fin N, Cfam J p q = -⟪ψ, componentIndicatorLp (hfam_fin J) p⟫_ℝ)
    (ballFinset : ℝ → Finset (Fin d → ℤ))
    (hball : ∀ (r : ℝ) (m : Fin d → ℤ),
      m ∈ ballFinset r ↔ ‖∑ j : Fin d, (m j : ℝ) • b j‖ ≤ r)
    (Phi : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    (T : ℝ → (Fin d → ℤ) → (Fin d → ℤ) → Fin N → Fin N → ℂ)
    (hT_mem : ∀ (r : ℝ) {m n : Fin d → ℤ} (hm : m ∈ ballFinset r) (hn : n ∈ ballFinset r)
      (i j : Fin N),
      T r m n i j = (Cfam (ballFinset r) (⟨m, hm⟩, i) (⟨n, hn⟩, j) : ℂ))
    (hlim : ∀ (m n : Fin d → ℤ) (i j : Fin N),
      Tendsto (fun r : ℝ ↦ T r m n i j) atTop
        (nhds (UnitAddTorus.mFourierCoeff (fun theta ↦ Phi theta i j) (m - n)))) :
    (Phi 0) *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
  classical
  have hC_props (J : Finset (Fin d → ℤ)) (hJ : J.Nonempty) :
      ((Cfam J).map Complex.ofReal).PosSemidef ∧
      ∀ (P : ↥J × Fin N → Prop) [DecidablePred P] (v : EuclideanSpace ℝ (Fin 3) → ℝ),
        ContDiff ℝ ∞ v → HasCompactSupport v →
        (∀ a : ↥J × Fin N, P a →
          ∀ y ∈ frontier ((fun x ↦ x + ∑ j : Fin d, (a.1.1 j : ℝ) • b j) '' D a.2), v y = 1) →
        (∀ a : ↥J × Fin N, ¬ P a →
          ∀ y ∈ frontier ((fun x ↦ x + ∑ j : Fin d, (a.1.1 j : ℝ) • b j) '' D a.2), v y = 0) →
        (∑ a : ↥J × Fin N, ∑ q : ↥J × Fin N,
          (if P a then (1 : ℝ) else 0) * Cfam J a q * (if P q then (1 : ℝ) else 0)) ≤
          ∑ k : Fin 3,
            ∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ v y (EuclideanSpace.single k (1 : ℝ))) ^ 2 := by
    rcases hJ with ⟨m₀, hm₀⟩
    have : Nonempty (↥J × Fin N) := ⟨(⟨m₀, hm₀⟩, ⟨0, hN⟩)⟩
    rcases hCfam J with h0 | hex
    · rw [h0]
      have hmap0 : (0 : Matrix (↥J × Fin N) (↥J × Fin N) ℝ).map Complex.ofReal = 0 := by
        ext a q
        simp
      rw [hmap0]
      refine ⟨Matrix.PosSemidef.zero, fun _ _ v _ _ _ _ ↦ ?_⟩
      simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    · choose _ ψ hS hC using hex
      exact posSemidef_and_subsum_le_of_singleLayerOp_eq (hfam_fin J) (Cfam J) ψ hS
        fun a q ↦ hC q a
  have hev_sub (I : Finset (Fin d → ℤ)) :
      ∀ᶠ r : ℝ in atTop, (ballFinset r).Nonempty ∧ I ⊆ ballFinset r := by
    let lpt : (Fin d → ℤ) → EuclideanSpace ℝ (Fin 3) := fun m ↦ ∑ j : Fin d, (m j : ℝ) • b j
    let R_I : ℝ := max 1 ((I.sup fun m ↦ ⌈‖lpt m‖⌉₊ : ℕ) : ℝ)
    refine (eventually_ge_atTop R_I).mono fun r hr ↦ ⟨⟨0, ?_⟩, fun m hm ↦ ?_⟩
    · rw [hball r 0]
      have h0 : (∑ j : Fin d, ((0 : Fin d → ℤ) j : ℝ) • b j) = 0 := by simp
      rw [h0, norm_zero]
      linarith [le_max_left 1 ((I.sup fun n ↦ ⌈‖lpt n‖⌉₊ : ℕ) : ℝ)]
    · rw [hball r m]
      have h1 : ‖lpt m‖ ≤ (⌈‖lpt m‖⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈‖lpt m‖⌉₊ : ℝ) ≤ ((I.sup fun n ↦ ⌈‖lpt n‖⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun n ↦ ⌈‖lpt n‖⌉₊) hm
      exact (h1.trans h2).trans ((le_max_right 1 _).trans hr)
  refine symbol_zero_mulVec_one_of_truncated_bounds hd₁ Phi T hlim (fun I ↦ ?_) (fun {ε} hε ↦ ?_)
  · refine (hev_sub I).mono fun r ⟨hJ_ne, hIJ⟩ ↦ ?_
    let f : ↥I × Fin N → ↥(ballFinset r) × Fin N := fun p ↦ (⟨p.1.1, hIJ p.1.2⟩, p.2)
    have hmat :
        (Matrix.of fun p q : ↥I × Fin N ↦ T r p.1.1 q.1.1 p.2 q.2) =
          ((Cfam (ballFinset r)).map Complex.ofReal).submatrix f f := by
      ext p q
      exact hT_mem r (hIJ p.1.2) (hIJ q.1.2) p.2 q.2
    rw [hmat]
    exact (hC_props (ballFinset r) hJ_ne).1.submatrix f
  · let K : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i : Fin N, closure (D i)
    have hK : IsCompact K := isCompact_iUnion fun i ↦
      isCompact_of_isClosed_isBounded isClosed_closure (hD_res i).isBounded.closure
    have hK_sub : K ⊆ {x | ∃ c : Fin d → ℝ, (∀ j, c j ∈ Ioo (0 : ℝ) 1) ∧
        ∃ w : EuclideanSpace ℝ (Fin 3), (∀ k : Fin 3, k.1 < d → w k = 0) ∧
          x = ∑ j, c j • b j + w} := iUnion_subset hD_sub
    obtain ⟨M₀, hM₀⟩ := exists_lattice_basis_capacity_cutoff hd₁ hd₃ hperp hli hK hK_sub hε
    refine ⟨M₀, fun M hM ↦ ?_⟩
    obtain ⟨v, hv_smooth, hv_supp, hv_one, hv_zero, hv_en⟩ := hM₀ M hM
    let I := latticeCubeFinset d M
    refine (hev_sub I).mono fun r ⟨hJ_ne, hIJ⟩ ↦ ?_
    let J := ballFinset r
    have hfront_mem (a : ↥J × Fin N) {y : EuclideanSpace ℝ (Fin 3)}
        (hy : y ∈ frontier ((fun x ↦ x + ∑ j : Fin d, (a.1.1 j : ℝ) • b j) '' D a.2)) :
        ∃ z ∈ K, y = z + ∑ j : Fin d, (a.1.1 j : ℝ) • b j := by
      have hcl := frontier_subset_closure hy
      let Tr := Homeomorph.addRight (∑ j : Fin d, (a.1.1 j : ℝ) • b j)
      rw [show (fun x ↦ x + ∑ j : Fin d, (a.1.1 j : ℝ) • b j) = ⇑Tr from rfl,
        ← Tr.image_closure] at hcl
      rcases hcl with ⟨z, hz, rfl⟩
      exact ⟨z, mem_iUnion.mpr ⟨a.2, hz⟩, rfl⟩
    have hbound := (hC_props J hJ_ne).2 (fun a ↦ a.1.1 ∈ I) v hv_smooth hv_supp
      (fun a ha y hy ↦ by
        rcases hfront_mem a hy with ⟨z, hzK, rfl⟩
        exact hv_one a.1.1 ha z hzK)
      (fun a ha y hy ↦ by
        rcases hfront_mem a hy with ⟨z, hzK, rfl⟩
        exact hv_zero a.1.1 ha z hzK)
    have hsum_eq :
        (∑ p : ↥I × Fin N, ∑ q : ↥I × Fin N, (T r p.1.1 q.1.1 p.2 q.2).re) =
          ∑ a : ↥J × Fin N, ∑ q : ↥J × Fin N,
            (if a.1.1 ∈ I then (1 : ℝ) else 0) * Cfam J a q *
              (if q.1.1 ∈ I then (1 : ℝ) else 0) := by
      have hre (p q : ↥I × Fin N) :
          (T r p.1.1 q.1.1 p.2 q.2).re =
            Cfam J (⟨p.1.1, hIJ p.1.2⟩, p.2) (⟨q.1.1, hIJ q.1.2⟩, q.2) := by
        rw [hT_mem r (hIJ p.1.2) (hIJ q.1.2) p.2 q.2, Complex.ofReal_re]
      simp_rw [hre]
      rw [sum_sub_finset_prod_local hIJ
        (fun a ↦ ∑ q : ↥I × Fin N, Cfam J a (⟨q.1.1, hIJ q.1.2⟩, q.2))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sum_sub_finset_prod_local hIJ (fun q ↦ Cfam J a q), Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    exact (hsum_eq.trans_le hbound).trans hv_en

end LayerPotential

end
