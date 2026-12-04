/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.SpectralRadius
public import PaperLib.Combinatorics.DistanceSpectrum.QuadraticEmbedding

/-!
# Transmission-Regular Graphs and Distance Eigenvalue Bounds

Relates the quadratic embedding constant `SimpleGraph.qec` of a finite simple graph to the ordered
eigenvalues `(G.isHermitian_distanceMatrix ℝ).eigenvalues₀` of its distance matrix
`G.distanceMatrix ℝ`:

1. **All-ones eigenvector & zero-sum invariance**: when
   `PaperLib.SimpleGraph.IsTransmissionRegular G`, the all-ones vector `1 : V → ℝ` is an
   eigenvector of `G.distanceMatrix ℝ` with eigenvalue `(G.maxTransmission : ℝ)`, and the zero-sum
   hyperplane `qecZeroSumSubspace V` is invariant under `G.distanceMatrix ℝ`.
2. **Interlacing & Perron–Frobenius strict inequality**: for any connected finite simple graph `G`
   on `2 ≤ Fintype.card V` vertices, the second largest distance eigenvalue satisfies
   `(G.isHermitian_distanceMatrix ℝ).eigenvalues₀ ⟨1, hV⟩ ≤ G.qec` and
   `G.qec < PaperLib.SimpleGraph.distSpectralRadius G`.
3. **Exact equality for transmission-regular graphs**: when `G` is connected and
   transmission-regular on `2 ≤ Fintype.card V` vertices,
   `G.qec = (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ ⟨1, hV⟩`.
4. **Concrete witnesses**: `cycleGraph 4` (`qec = δ₂ = 0`) and `pathGraph 3`
   (`δ₂ = 1 - √3 < -2/3 = qec`).

## Main declarations

- `SimpleGraph.IsTransmissionRegular.distanceMatrix_mulVec_ones`:
  `G.distanceMatrix ℝ *ᵥ (1 : V → ℝ) = (G.maxTransmission : ℝ) • (1 : V → ℝ)`.
- `SimpleGraph.IsTransmissionRegular.qecCompressedOp_eq_restrict`: on `qecZeroSumSubspace V`,
  `G.qecCompressedOp x` has underlying vector
  `(G.distanceMatrix ℝ) *ᵥ (x : EuclideanSpace ℝ V).ofLp`.
- `SimpleGraph.eigenvalues₀_one_le_qec`:
  `(G.isHermitian_distanceMatrix ℝ).eigenvalues₀ ⟨1, hV⟩ ≤ G.qec`.
- `SimpleGraph.Connected.qec_lt_distSpectralRadius`:
  `G.qec < PaperLib.SimpleGraph.distSpectralRadius G`.
- `SimpleGraph.IsTransmissionRegular.qec_eq_eigenvalues₀_one`:
  `G.qec = (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ ⟨1, hV⟩`.
- `SimpleGraph.qec_cycleGraph_four`, `SimpleGraph.eigenvalues₀_one_distanceMatrix_cycleGraph_four`,
  `SimpleGraph.eigenvalues₀_one_distanceMatrix_pathGraph_three`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace SimpleGraph

/-! ### 1. All-Ones Eigenvector and Zero-Sum Invariance -/

section TransmissionRegularInvariance

variable {V : Type*} [Fintype V]

/-- In a transmission-regular finite simple graph `G`, the all-ones vector `1 : V → ℝ` is an
eigenvector of `G.distanceMatrix ℝ` with eigenvalue `(G.maxTransmission : ℝ)`. -/
theorem IsTransmissionRegular.distanceMatrix_mulVec_ones {G : SimpleGraph V}
    (hreg : PaperLib.SimpleGraph.IsTransmissionRegular G) :
    G.distanceMatrix ℝ *ᵥ (1 : V → ℝ) = (G.maxTransmission : ℝ) • (1 : V → ℝ) := by
  ext u
  simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, Pi.one_apply, mul_one,
    Pi.smul_apply, smul_eq_mul]
  rw [← Nat.cast_sum, ← transmission_def, hreg.transmission_eq_maxTransmission u]

/-- When `G` is transmission-regular, `G.distanceMatrix ℝ` maps zero-sum vectors to zero-sum
vectors, so `(G.qecCompressedOp x : EuclideanSpace ℝ V)` equals
`WithLp.toLp 2 ((G.distanceMatrix ℝ) *ᵥ (x : EuclideanSpace ℝ V).ofLp)`. -/
theorem IsTransmissionRegular.qecCompressedOp_eq_restrict {G : SimpleGraph V}
    (hreg : PaperLib.SimpleGraph.IsTransmissionRegular G) (x : qecZeroSumSubspace V) :
    (G.qecCompressedOp x : EuclideanSpace ℝ V) =
      WithLp.toLp 2 ((G.distanceMatrix ℝ) *ᵥ (x : EuclideanSpace ℝ V).ofLp) := by
  have hsum : ∑ v : V, ((G.distanceMatrix ℝ) *ᵥ (x : EuclideanSpace ℝ V).ofLp) v = 0 := by
    have hdot : (1 : V → ℝ) ⬝ᵥ ((G.distanceMatrix ℝ) *ᵥ (x : EuclideanSpace ℝ V).ofLp) =
        ((G.distanceMatrix ℝ) *ᵥ (1 : V → ℝ)) ⬝ᵥ (x : EuclideanSpace ℝ V).ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, (G.isSymm_distanceMatrix ℝ).eq]
    rw [IsTransmissionRegular.distanceMatrix_mulVec_ones hreg, smul_dotProduct, smul_eq_mul]
      at hdot
    have hx0 : (1 : V → ℝ) ⬝ᵥ (x : EuclideanSpace ℝ V).ofLp = 0 := by
      simpa [dotProduct] using mem_qecZeroSumSubspace_iff.mp x.2
    rw [hx0, mul_zero] at hdot
    simpa [dotProduct] using hdot
  rw [qecCompressedOp_apply, coe_qecZeroSumProj_apply, hsum, zero_div, zero_smul, sub_zero]

end TransmissionRegularInvariance

/-! ### 2. Interlacing Lower Bound, Perron–Frobenius Strict Upper Bound, and Exact Identity -/

section EigenvalueBoundsAndEquality

variable {V : Type*} [Fintype V]

private lemma eig_pos_of_distSpectralRadius {G : SimpleGraph V} (hG : G.Connected)
    {w : V → ℝ} (hw1 : w ⬝ᵥ w = 1)
    (heig : G.distanceMatrix ℝ *ᵥ w = PaperLib.SimpleGraph.distSpectralRadius G • w)
    {u₀ : V} (hu₀ : 0 < w u₀) (u : V) : 0 < w u := by
  have : Nonempty V := hG.nonempty
  let g : V → ℝ := fun v ↦ |w v|
  have hg_dot : g ⬝ᵥ g = 1 := by
    have : g ⬝ᵥ g = w ⬝ᵥ w := by
      simp only [g, dotProduct]; exact Finset.sum_congr rfl fun v _ ↦ abs_mul_abs_self (w v)
    exact this.trans hw1
  have hw_ray : w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ w) =
      PaperLib.SimpleGraph.distSpectralRadius G := by
    rw [heig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
  have hg_le : g ⬝ᵥ (G.distanceMatrix ℝ *ᵥ g) ≤
      PaperLib.SimpleGraph.distSpectralRadius G := by
    simpa [hg_dot] using PaperLib.SimpleGraph.distSpectralRadius_dotProduct_mulVec_le G g
  have hw_le_g : w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ w) ≤ g ⬝ᵥ (G.distanceMatrix ℝ *ᵥ g) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    calc w a * (G.distanceMatrix ℝ a b * w b)
        ≤ |w a * (G.distanceMatrix ℝ a b * w b)| := le_abs_self _
      _ = g a * (G.distanceMatrix ℝ a b * g b) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (G.distanceMatrix_nonneg a b)]
  have hg_att : g ⬝ᵥ (G.distanceMatrix ℝ *ᵥ g) =
      (G.isSymm_distanceMatrix ℝ).maxEigenvalue * (g ⬝ᵥ g) := by
    rw [← PaperLib.SimpleGraph.distSpectralRadius_eq_maxEigenvalue, hg_dot, mul_one]
    exact le_antisymm hg_le (hw_ray ▸ hw_le_g)
  have hg_eig : G.distanceMatrix ℝ *ᵥ g = PaperLib.SimpleGraph.distSpectralRadius G • g := by
    rw [PaperLib.SimpleGraph.distSpectralRadius_eq_maxEigenvalue]
    exact (G.isSymm_distanceMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hg_att
  have hg_pos : ∀ v : V, 0 < g v := by
    have hgu₀ : 0 < g u₀ := by simp [g, abs_of_pos hu₀, hu₀]
    intro v
    by_cases hv : v = u₀
    · exact hv ▸ hgu₀
    · have hrow_v := congrFun hg_eig v
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow_v
      have hd1 : (1 : ℝ) ≤ G.distanceMatrix ℝ v u₀ := by
        rw [distanceMatrix_apply, Nat.one_le_cast]
        exact hG.pos_dist_of_ne hv
      have hterm : g u₀ ≤ G.distanceMatrix ℝ v u₀ * g u₀ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 hgu₀.le
      have hsum : G.distanceMatrix ℝ v u₀ * g u₀ ≤ ∑ j : V, G.distanceMatrix ℝ v j * g j :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (G.distanceMatrix_nonneg v j) (abs_nonneg (w j)))
          (Finset.mem_univ u₀)
      have hmul_pos : 0 < PaperLib.SimpleGraph.distSpectralRadius G * g v := by linarith
      exact pos_of_mul_pos_right hmul_pos (PaperLib.SimpleGraph.distSpectralRadius_nonneg G)
  by_contra hle0
  have hnonpos : w u ≤ 0 := not_lt.mp hle0
  have hne_u₀ : u ≠ u₀ := fun h ↦ by linarith [h ▸ hnonpos]
  have hwg : w u < g u := lt_of_le_of_lt hnonpos (hg_pos u)
  have hd : (0 : ℝ) < G.distanceMatrix ℝ u₀ u := by
    rw [distanceMatrix_apply, Nat.cast_pos]
    exact hG.pos_dist_of_ne hne_u₀.symm
  have hstrict : G.distanceMatrix ℝ u₀ u * w u < G.distanceMatrix ℝ u₀ u * g u :=
    mul_lt_mul_of_pos_left hwg hd
  have hsum_lt : ∑ j : V, G.distanceMatrix ℝ u₀ j * w j <
      ∑ j : V, G.distanceMatrix ℝ u₀ j * g j :=
    Finset.sum_lt_sum
      (fun j _ ↦ mul_le_mul_of_nonneg_left (le_abs_self (w j)) (G.distanceMatrix_nonneg u₀ j))
      ⟨u, Finset.mem_univ u, hstrict⟩
  have hrow := congrFun heig u₀
  have hrow_abs := congrFun hg_eig u₀
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow hrow_abs
  have hgu₀_eq : g u₀ = w u₀ := by simp [g, abs_of_pos hu₀]
  rw [hgu₀_eq] at hrow_abs
  linarith

/-- On a nontrivial finite vertex type `V`, any connected simple graph satisfies
`G.qec < PaperLib.SimpleGraph.distSpectralRadius G`. -/
theorem Connected.qec_lt_distSpectralRadius [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : G.qec < PaperLib.SimpleGraph.distSpectralRadius G := by
  obtain ⟨f, hf_mem, hfeq⟩ := G.exists_mem_qecSphere_eq_qec
  obtain ⟨hf1, hf_sum⟩ := mem_qecSphere_iff.mp hf_mem
  have hf_dot : f ⬝ᵥ f = 1 := by simpa [dotProduct, sq] using hf1
  have hle : G.qec ≤ PaperLib.SimpleGraph.distSpectralRadius G := by
    rw [← hfeq, ← mul_one (PaperLib.SimpleGraph.distSpectralRadius G), ← hf_dot]
    exact PaperLib.SimpleGraph.distSpectralRadius_dotProduct_mulVec_le G f
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have heig : G.distanceMatrix ℝ *ᵥ f = PaperLib.SimpleGraph.distSpectralRadius G • f := by
    rw [PaperLib.SimpleGraph.distSpectralRadius_eq_maxEigenvalue]
    refine (G.isSymm_distanceMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct ?_
    rw [← PaperLib.SimpleGraph.distSpectralRadius_eq_maxEigenvalue, hfeq, heq, hf_dot, mul_one]
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_dot
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hf_ne
  rcases lt_trichotomy (f u₀) 0 with hneg | hzero | hpos
  · have hneg_dot : (-f) ⬝ᵥ (-f) = 1 := by simp [hf_dot]
    have hneg_eig : G.distanceMatrix ℝ *ᵥ (-f) =
        PaperLib.SimpleGraph.distSpectralRadius G • (-f) := by
      rw [Matrix.mulVec_neg, heig, smul_neg]
    have hall : ∀ u : V, 0 < (-f) u :=
      eig_pos_of_distSpectralRadius hG hneg_dot hneg_eig (by simp; linarith)
    have hsum_neg : ∑ u : V, f u < 0 :=
      Finset.sum_neg (fun u _ ↦ by have := hall u; simp at this; linarith) Finset.univ_nonempty
    linarith
  · exact hu₀ hzero
  · have hall : ∀ u : V, 0 < f u := eig_pos_of_distSpectralRadius hG hf_dot heig hpos
    have hsum_pos : 0 < ∑ u : V, f u :=
      Finset.sum_pos (fun u _ ↦ hall u) Finset.univ_nonempty
    linarith

variable [DecidableEq V]

private lemma sum_eigenvectors_two_sq {G : SimpleGraph V} {f : V → ℝ}
    (hf1 : ∑ v : V, f v ^ 2 = 1) :
    ∑ i : Fin (Fintype.card V),
      (⇑((G.isHermitian_distanceMatrix ℝ).eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin _) i)) ⬝ᵥ f) ^ 2 = 1 := by
  let hD := G.isHermitian_distanceMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 f
  have hx_norm : ‖x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simpa [x, RCLike.inner_apply, conj_trivial, sq] using hf1
  have h1 : ‖hD.eigenvectorBasis.repr x‖ ^ 2 = 1 := by
    rw [hD.eigenvectorBasis.repr.norm_map, hx_norm]
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h1
  have hsum_e : ∑ j : V, (⇑(hD.eigenvectorBasis j) ⬝ᵥ f) ^ 2 = 1 := by
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomp : (hD.eigenvectorBasis.repr x).ofLp j = ⇑(hD.eigenvectorBasis j) ⬝ᵥ f := by
      rw [hD.eigenvectorBasis.repr_apply_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [x, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hcomp, RCLike.inner_apply, conj_trivial, sq]
  exact (Equiv.sum_comp e fun j ↦ (⇑(hD.eigenvectorBasis j) ⬝ᵥ f) ^ 2).trans hsum_e

private lemma dotProduct_distanceMatrix_eq_sum_eigenvalues₀ {G : SimpleGraph V} (f : V → ℝ) :
    dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) =
      ∑ i : Fin (Fintype.card V),
        (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ i *
          (⇑((G.isHermitian_distanceMatrix ℝ).eigenvectorBasis
            (Fintype.equivOfCardEq (Fintype.card_fin _) i)) ⬝ᵥ f) ^ 2 := by
  let hD := G.isHermitian_distanceMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 f
  have hinner : dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) =
      ⟪Matrix.toEuclideanLin (G.distanceMatrix ℝ) x, x⟫ := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  rw [hinner, ← hD.eigenvectorBasis.repr.inner_map_map, PiLp.inner_apply]
  have hsum_j : ∑ j : V,
      ⟪(hD.eigenvectorBasis.repr (Matrix.toEuclideanLin (G.distanceMatrix ℝ) x)).ofLp j,
        (hD.eigenvectorBasis.repr x).ofLp j⟫ =
      ∑ j : V, hD.eigenvalues j * (⇑(hD.eigenvectorBasis j) ⬝ᵥ f) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (hD.eigenvectorBasis.repr (Matrix.toEuclideanLin (G.distanceMatrix ℝ) x)).ofLp j =
        hD.eigenvalues j * (⇑(hD.eigenvectorBasis j) ⬝ᵥ f) := by
      rw [hD.eigenvectorBasis.repr_apply_apply,
        ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hD) (hD.eigenvectorBasis j) x]
      have heig : Matrix.toEuclideanLin (G.distanceMatrix ℝ) (hD.eigenvectorBasis j) =
          hD.eigenvalues j • hD.eigenvectorBasis j := by
        ext v
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          congrFun (hD.mulVec_eigenvectorBasis j) v
      rw [heig, inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [x, RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : (hD.eigenvectorBasis.repr x).ofLp j = ⇑(hD.eigenvectorBasis j) ⬝ᵥ f := by
      rw [hD.eigenvectorBasis.repr_apply_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [x, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
  rw [hsum_j, ← Equiv.sum_comp e fun j ↦ hD.eigenvalues j * (⇑(hD.eigenvectorBasis j) ⬝ᵥ f) ^ 2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Matrix.IsHermitian.eigenvalues]
  rw [e.symm_apply_apply]

/-- **Rayleigh interlacing lower bound**: on any finite vertex type `V` with `2 ≤ Fintype.card V`,
the second largest eigenvalue of `G.distanceMatrix ℝ` is at most `G.qec`. -/
theorem eigenvalues₀_one_le_qec (G : SimpleGraph V) (hV : 1 < Fintype.card V) :
    (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ ⟨1, hV⟩ ≤ G.qec := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  let hD := G.isHermitian_distanceMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let v₀ : V → ℝ := ⇑(hD.eigenvectorBasis (e ⟨0, Nat.zero_lt_of_lt hV⟩))
  let v₁ : V → ℝ := ⇑(hD.eigenvectorBasis (e ⟨1, hV⟩))
  have hv₀_norm : v₀ ⬝ᵥ v₀ = 1 := by
    have h := congrArg (· ^ 2) (hD.eigenvectorBasis.orthonormal.1 (e ⟨0, Nat.zero_lt_of_lt hV⟩))
    rw [← real_inner_self_eq_norm_sq, one_pow, PiLp.inner_apply] at h
    simpa [v₀, dotProduct, RCLike.inner_apply, conj_trivial, sq] using h
  have hv₁_norm : v₁ ⬝ᵥ v₁ = 1 := by
    have h := congrArg (· ^ 2) (hD.eigenvectorBasis.orthonormal.1 (e ⟨1, hV⟩))
    rw [← real_inner_self_eq_norm_sq, one_pow, PiLp.inner_apply] at h
    simpa [v₁, dotProduct, RCLike.inner_apply, conj_trivial, sq] using h
  have hv₀₁ : v₀ ⬝ᵥ v₁ = 0 := by
    have hne : e ⟨0, Nat.zero_lt_of_lt hV⟩ ≠ e ⟨1, hV⟩ := e.injective.ne (by simp)
    have h := hD.eigenvectorBasis.orthonormal.2 hne
    dsimp only at h
    rw [PiLp.inner_apply] at h
    simpa [v₀, v₁, dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using h
  let s₀ : ℝ := ∑ v : V, v₀ v
  let s₁ : ℝ := ∑ v : V, v₁ v
  let r : ℝ := Real.sqrt (s₀ ^ 2 + s₁ ^ 2)
  have hchoice : ∃ f ∈ qecSphere V,
      ∀ i : Fin (Fintype.card V), 2 ≤ i.val →
        ⇑(hD.eigenvectorBasis (e i)) ⬝ᵥ f = 0 := by
    by_cases hr0 : s₀ ^ 2 + s₁ ^ 2 = 0
    · have hs₀ : s₀ = 0 := by nlinarith [sq_nonneg s₀, sq_nonneg s₁]
      refine ⟨v₀, mem_qecSphere_iff.mpr ⟨by simpa [dotProduct, sq] using hv₀_norm, hs₀⟩,
        fun i hi ↦ ?_⟩
      have hne : e i ≠ e ⟨0, Nat.zero_lt_of_lt hV⟩ :=
        e.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
      have h := hD.eigenvectorBasis.orthonormal.2 hne
      dsimp only at h
      rw [PiLp.inner_apply] at h
      simpa [v₀, dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using h
    · have hr_pos : 0 < r := Real.sqrt_pos.mpr
        (lt_of_le_of_ne (by positivity) (Ne.symm hr0))
      let c₀ : ℝ := s₁ / r
      let c₁ : ℝ := -s₀ / r
      have hc_sq : c₀ ^ 2 + c₁ ^ 2 = 1 := by
        dsimp only [c₀, c₁]
        have hr_sq : r ^ 2 = s₀ ^ 2 + s₁ ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hr_pos.ne']
        linarith
      let f : V → ℝ := fun v ↦ c₀ * v₀ v + c₁ * v₁ v
      have hf_sq : ∑ v : V, f v ^ 2 = 1 := by
        have hexp : ∑ v : V, f v ^ 2 =
            c₀ ^ 2 * (v₀ ⬝ᵥ v₀) + 2 * c₀ * c₁ * (v₀ ⬝ᵥ v₁) + c₁ ^ 2 * (v₁ ⬝ᵥ v₁) := by
          simp only [f, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
        rw [hexp, hv₀_norm, hv₀₁, hv₁_norm]; ring_nf; exact hc_sq
      have hf_sum : ∑ v : V, f v = 0 := by
        simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum]
        change c₀ * s₀ + c₁ * s₁ = 0
        dsimp only [c₀, c₁]; ring
      refine ⟨f, mem_qecSphere_iff.mpr ⟨hf_sq, hf_sum⟩, fun i hi ↦ ?_⟩
      have hne₀ : e i ≠ e ⟨0, Nat.zero_lt_of_lt hV⟩ :=
        e.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
      have hne₁ : e i ≠ e ⟨1, hV⟩ :=
        e.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
      have ho₀ := hD.eigenvectorBasis.orthonormal.2 hne₀
      have ho₁ := hD.eigenvectorBasis.orthonormal.2 hne₁
      dsimp only at ho₀ ho₁
      rw [PiLp.inner_apply] at ho₀ ho₁
      have hd₀ : ⇑(hD.eigenvectorBasis (e i)) ⬝ᵥ v₀ = 0 := by
        simpa [v₀, dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using ho₀
      have hd₁ : ⇑(hD.eigenvectorBasis (e i)) ⬝ᵥ v₁ = 0 := by
        simpa [v₁, dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using ho₁
      simp only [f, dotProduct, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ v : V, ⇑(hD.eigenvectorBasis (e i)) v * (c₀ * v₀ v) =
          c₀ * (⇑(hD.eigenvectorBasis (e i)) ⬝ᵥ v₀) := by
        dsimp only [dotProduct]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
      have h2 : ∑ v : V, ⇑(hD.eigenvectorBasis (e i)) v * (c₁ * v₁ v) =
          c₁ * (⇑(hD.eigenvectorBasis (e i)) ⬝ᵥ v₁) := by
        dsimp only [dotProduct]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
      rw [h1, h2, hd₀, hd₁, mul_zero, mul_zero, add_zero]
  obtain ⟨f, hf_mem, horth⟩ := hchoice
  have hsum1 := sum_eigenvectors_two_sq (G := G) (mem_qecSphere_iff.mp hf_mem).1
  have hquad := dotProduct_distanceMatrix_eq_sum_eigenvalues₀ (G := G) f
  have hge : hD.eigenvalues₀ ⟨1, hV⟩ ≤ dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) := by
    rw [hquad, ← mul_one (hD.eigenvalues₀ ⟨1, hV⟩), ← hsum1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i.val < 2
    · have hle_idx : i ≤ ⟨1, hV⟩ := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      exact mul_le_mul_of_nonneg_right (hD.eigenvalues₀_antitone hle_idx) (sq_nonneg _)
    · have h0 : ⇑(hD.eigenvectorBasis (e i)) ⬝ᵥ f = 0 := horth i (by omega)
      dsimp only [e] at h0
      simp [h0]
  exact hge.trans (G.le_qec_of_mem_qecSphere hf_mem)

/-- **Obata–Zakiyyah transmission-regular QEC theorem**: if `G` is a connected transmission-regular
finite simple graph on `2 ≤ Fintype.card V` vertices, then `G.qec` equals the second largest
eigenvalue `(G.isHermitian_distanceMatrix ℝ).eigenvalues₀ ⟨1, hV⟩` of `G.distanceMatrix ℝ`. -/
theorem IsTransmissionRegular.qec_eq_eigenvalues₀_one {G : SimpleGraph V}
    (hG : G.Connected) (hreg : PaperLib.SimpleGraph.IsTransmissionRegular G)
    (hV : 1 < Fintype.card V) :
    G.qec = (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ ⟨1, hV⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  refine le_antisymm ?_ (G.eigenvalues₀_one_le_qec hV)
  let hD := G.isHermitian_distanceMatrix ℝ
  obtain ⟨x, hx_norm, hTx⟩ :=
    G.mem_qecLagrangeSpectrum_iff_exists_unit_eigenvector.mp G.isGreatest_qecLagrangeSpectrum.1
  let f : V → ℝ := (x : EuclideanSpace ℝ V).ofLp
  have hf_ne : f ≠ 0 := by
    intro h0
    have : x = 0 := Subtype.ext (WithLp.ofLp_injective (p := 2) (funext (congrFun h0)))
    simp [this] at hx_norm
  have hf_eig : G.distanceMatrix ℝ *ᵥ f = G.qec • f := by
    have h1 := IsTransmissionRegular.qecCompressedOp_eq_restrict hreg x
    rw [hTx] at h1
    ext v
    simpa [f] using congrFun (congrArg WithLp.ofLp h1).symm v
  have hones_ne : (1 : V → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 hG.nonempty.some)
  have hones_eig : G.distanceMatrix ℝ *ᵥ (1 : V → ℝ) = (G.maxTransmission : ℝ) • (1 : V → ℝ) :=
    IsTransmissionRegular.distanceMatrix_mulVec_ones hreg
  have hqec_lt : G.qec < (G.maxTransmission : ℝ) := by
    rw [← (PaperLib.SimpleGraph.Connected.distSpectralRadius_eq_maxTransmission_iff hG).mpr
      hreg]
    exact hG.qec_lt_distSpectralRadius
  have mem_roots_of_eig {v : V → ℝ} {lam : ℝ} (hv : v ≠ 0)
      (he : G.distanceMatrix ℝ *ᵥ v = lam • v) :
      lam ∈ (G.distanceMatrix ℝ).charpoly.roots := by
    have hev : Module.End.HasEigenvalue (Matrix.toEuclideanLin (G.distanceMatrix ℝ)) lam := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 v)
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · ext u
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun he u
      · intro h0; exact hv (funext fun u ↦ congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp u) h0)
    have hspec : lam ∈ spectrum ℝ (G.distanceMatrix ℝ) := by
      rw [← Matrix.spectrum_toLpLin 2]
      exact hev.mem_spectrum
    rw [hD.spectrum_real_eq_range_eigenvalues] at hspec
    obtain ⟨j, rfl⟩ := hspec
    rw [hD.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hmem_t : (G.maxTransmission : ℝ) ∈ (G.distanceMatrix ℝ).charpoly.roots :=
    mem_roots_of_eig hones_ne hones_eig
  have hmem_q : G.qec ∈ (G.distanceMatrix ℝ).charpoly.roots :=
    mem_roots_of_eig hf_ne hf_eig
  rw [hD.roots_charpoly_eq_eigenvalues₀] at hmem_t hmem_q
  obtain ⟨i₀, _, hi₀⟩ := Multiset.mem_map.mp hmem_t
  obtain ⟨i₁, _, hi₁⟩ := Multiset.mem_map.mp hmem_q
  simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at hi₀ hi₁
  have hlt_idx : i₀ < i₁ := by
    by_contra hge
    have hle : i₁ ≤ i₀ := not_lt.mp hge
    have := hD.eigenvalues₀_antitone hle
    linarith
  have : i₀.val < i₁.val := Fin.lt_def.mp hlt_idx
  have h1_le : (⟨1, hV⟩ : Fin (Fintype.card V)) ≤ i₁ :=
    Fin.le_iff_val_le_val.mpr (by dsimp; omega)
  have hle_eig := hD.eigenvalues₀_antitone h1_le
  linarith

end EigenvalueBoundsAndEquality

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- The $4$-cycle `cycleGraph 4` has quadratic embedding constant `0`. -/
theorem qec_cycleGraph_four : (cycleGraph 4).qec = 0 := by
  let e : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) :=
    { toEquiv :=
        { toFun := ![.inl 0, .inr 0, .inl 1, .inr 1]
          invFun := Sum.elim ![0, 2] ![1, 3]
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun x ↦ by
            rcases x with i | j
            · fin_cases i <;> rfl
            · fin_cases j <;> rfl }
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;>
          first
          | exact iff_of_true (by simp [completeBipartiteGraph_adj]) (by decide)
          | exact iff_of_false (by simp [completeBipartiteGraph_adj]) (by decide) }
  exact e.qec_eq.trans qec_completeBipartiteGraph_two_two

/-- The second largest distance eigenvalue of `cycleGraph 4` equals `0`. -/
theorem eigenvalues₀_one_distanceMatrix_cycleGraph_four :
    ((cycleGraph 4).isHermitian_distanceMatrix ℝ).eigenvalues₀ ⟨1, by decide⟩ = 0 :=
  (IsTransmissionRegular.qec_eq_eigenvalues₀_one (connected_cycleGraph_add_one (n := 3))
    (PaperLib.SimpleGraph.isTransmissionRegular_cycleGraph 4) (by decide)).symm.trans
    qec_cycleGraph_four

/-- Separation witness: `pathGraph 3` is not transmission-regular and has
`δ₂(P₃) = 1 - √3 < -2 / 3 = QEC(P₃)`. -/
theorem eigenvalues₀_one_distanceMatrix_pathGraph_three :
    ((pathGraph 3).isHermitian_distanceMatrix ℝ).eigenvalues₀ ⟨1, by decide⟩ =
      1 - Real.sqrt 3 := by
  let hD := (pathGraph 3).isHermitian_distanceMatrix ℝ
  have hpoly : ((pathGraph 3).distanceMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (1 + Real.sqrt 3)) *
        (Polynomial.X - Polynomial.C (1 - Real.sqrt 3)) *
        (Polynomial.X - Polynomial.C (-2)) := by
    let P : Matrix (Fin 3) (Fin 3) (Polynomial ℝ) := Matrix.of fun i j ↦
      if i = j then Polynomial.X else -Polynomial.C (((pathGraph 3).dist i j : ℕ) : ℝ)
    have hcm : ((pathGraph 3).distanceMatrix ℝ).charmatrix = P := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, distanceMatrix_apply] <;> norm_num
    have hd : ∀ a b : Fin 3, (pathGraph 3).dist a b =
        Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) := by
      intro a b
      fin_cases a <;> fin_cases b
      · exact dist_self
      · exact dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
      · rw [dist, edist_eq_two_iff.mpr
          ⟨by decide, by simp [pathGraph_adj],
            ⟨1, by simp [mem_commonNeighbors, pathGraph_adj]⟩⟩]; rfl
      · exact dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
      · exact dist_self
      · exact dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
      · rw [dist, edist_eq_two_iff.mpr
          ⟨by decide, by simp [pathGraph_adj],
            ⟨1, by simp [mem_commonNeighbors, pathGraph_adj]⟩⟩]; rfl
      · exact dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
      · exact dist_self
    have h1 : Polynomial.C (1 + Real.sqrt 3) + Polynomial.C (1 - Real.sqrt 3) = 2 := by
      rw [← map_add]
      have hsum : (1 + Real.sqrt 3) + (1 - Real.sqrt 3) = 2 := by ring
      rw [hsum, map_ofNat]
    have h2 : Polynomial.C (1 + Real.sqrt 3) * Polynomial.C (1 - Real.sqrt 3) = -2 := by
      rw [← map_mul]
      have hval : (1 + Real.sqrt 3) * (1 - Real.sqrt 3) = -2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      rw [hval, map_neg, map_ofNat]
    have h3 : Polynomial.C (-2 : ℝ) = -2 := by simp only [map_neg, map_ofNat]
    have hrhs : (Polynomial.X - Polynomial.C (1 + Real.sqrt 3)) *
        (Polynomial.X - Polynomial.C (1 - Real.sqrt 3)) *
        (Polynomial.X - Polynomial.C (-2)) = Polynomial.X ^ 3 - 6 * Polynomial.X - 4 := by
      calc (Polynomial.X - Polynomial.C (1 + Real.sqrt 3)) *
            (Polynomial.X - Polynomial.C (1 - Real.sqrt 3)) *
            (Polynomial.X - Polynomial.C (-2))
          = (Polynomial.X ^ 2 - (Polynomial.C (1 + Real.sqrt 3) + Polynomial.C (1 - Real.sqrt 3)) *
              Polynomial.X + Polynomial.C (1 + Real.sqrt 3) * Polynomial.C (1 - Real.sqrt 3)) *
              (Polynomial.X - Polynomial.C (-2)) := by ring
        _ = (Polynomial.X ^ 2 - 2 * Polynomial.X + (-2)) * (Polynomial.X - (-2)) := by
              rw [h1, h2, h3]
        _ = Polynomial.X ^ 3 - 6 * Polynomial.X - 4 := by ring
    rw [Matrix.charpoly, hcm, Matrix.det_fin_three, hrhs]
    simp only [P, Matrix.of_apply, hd]
    norm_num
    simp only [map_ofNat]
    ring
  have hroots : ((pathGraph 3).distanceMatrix ℝ).charpoly.roots =
      {1 + Real.sqrt 3, 1 - Real.sqrt 3, -2} := by
    rw [hpoly,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.insert_eq_cons, Multiset.singleton_add, Multiset.cons_add]
  have hroots₀ := hD.roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hroots₀
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt_23 : (-2 : ℝ) < 1 - Real.sqrt 3 := by nlinarith
  have hmem_s : (1 - Real.sqrt 3) ∈
      Multiset.map (RCLike.ofReal ∘ hD.eigenvalues₀) Finset.univ.val := by
    rw [← hroots₀]; simp
  obtain ⟨i₁, _, hi₁⟩ := Multiset.mem_map.mp hmem_s
  simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at hi₁
  have hmem_t : (1 + Real.sqrt 3) ∈
      Multiset.map (RCLike.ofReal ∘ hD.eigenvalues₀) Finset.univ.val := by
    rw [← hroots₀]; simp
  obtain ⟨i₀, _, hi₀⟩ := Multiset.mem_map.mp hmem_t
  simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at hi₀
  have hi₀_lt : i₀ < i₁ := by
    by_contra hge
    have := hD.eigenvalues₀_antitone (not_lt.mp hge)
    linarith
  have h1_le_i₁ : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 3))) ≤ i₁ :=
    Fin.le_iff_val_le_val.mpr (by have := Fin.lt_def.mp hi₀_lt; dsimp at *; omega)
  have hle_eig : 1 - Real.sqrt 3 ≤ hD.eigenvalues₀ ⟨1, by decide⟩ :=
    hi₁ ▸ hD.eigenvalues₀_antitone h1_le_i₁
  have h0_eq : hD.eigenvalues₀ ⟨0, by decide⟩ = 1 + Real.sqrt 3 := by
    have hge : 1 + Real.sqrt 3 ≤ hD.eigenvalues₀ ⟨0, by decide⟩ :=
      hi₀ ▸ hD.eigenvalues₀_antitone (Fin.zero_le i₀)
    have hm : hD.eigenvalues₀ ⟨0, by decide⟩ ∈
        ({1 + Real.sqrt 3, 1 - Real.sqrt 3, -2} : Multiset ℝ) := by
      rw [hroots₀]
      exact Multiset.mem_map.mpr ⟨⟨0, by decide⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with h | h | h <;> linarith
  have h1_mem : hD.eigenvalues₀ ⟨1, by decide⟩ ∈
      ({1 + Real.sqrt 3, 1 - Real.sqrt 3, -2} : Multiset ℝ) := by
    rw [hroots₀]
    exact Multiset.mem_map.mpr ⟨⟨1, by decide⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have h1_ne_top : hD.eigenvalues₀ ⟨1, by decide⟩ ≠ 1 + Real.sqrt 3 := by
    intro h1t
    have hcnt : Multiset.count (1 + Real.sqrt 3)
        ({1 + Real.sqrt 3, 1 - Real.sqrt 3, -2} : Multiset ℝ) = 1 := by
      have hne_m2 : 1 + Real.sqrt 3 ≠ -2 := by linarith
      simp only [Multiset.insert_eq_cons, Multiset.count_cons_self,
        Multiset.count_cons_of_ne (by linarith : 1 + Real.sqrt 3 ≠ 1 - Real.sqrt 3),
        Multiset.count_singleton, hne_m2, ↓reduceIte]
    have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Multiset (Fin (Fintype.card (Fin 3)))) ≤
        Finset.univ.val := by
      rw [Multiset.le_iff_count]
      intro x
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
        Finset.mem_val, Finset.mem_univ, Multiset.count_eq_one_of_mem (Finset.nodup _)]
      split_ifs with h1 h2
      · exfalso; have hval := congrArg Fin.val (h1.symm.trans h2); dsimp at hval; omega
      · omega
      · omega
      · omega
    have hmap_sub :=
      Multiset.map_le_map (f := (RCLike.ofReal : ℝ → ℝ) ∘ hD.eigenvalues₀) hsub
    have hcnt2 : 2 ≤ Multiset.count (1 + Real.sqrt 3)
        ({1 + Real.sqrt 3, 1 - Real.sqrt 3, -2} : Multiset ℝ) := by
      rw [hroots₀]
      calc 2 = Multiset.count (1 + Real.sqrt 3)
              (Multiset.map (RCLike.ofReal ∘ hD.eigenvalues₀)
                {⟨0, by decide⟩, ⟨1, by decide⟩}) := by
            have h0_eq' : hD.eigenvalues₀ 0 = 1 + Real.sqrt 3 := h0_eq
            simp [h0_eq', h1t]
        _ ≤ Multiset.count (1 + Real.sqrt 3)
              (Multiset.map (RCLike.ofReal ∘ hD.eigenvalues₀) Finset.univ.val) :=
            Multiset.count_le_of_le _ hmap_sub
    linarith
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1_mem
  rcases h1_mem with h | h | h
  · exact absurd h h1_ne_top
  · exact h
  · linarith

end Witnesses
end SimpleGraph
