module

public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Aperiodicity
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Iteration
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.RokhlinCone

/-!
# Canonical Rauzy–Veech Symplectic Homology Space

Foundations (under standard Lean axioms) for the canonical $2g$-dimensional real symplectic homology
space
`Dynamics.ietSymplecticSpace π`, its nondegenerate skew-symmetric intersection form
`Dynamics.ietSymplecticForm π`, the iterated symplectic congruence along Rauzy–Veech orbits, and
the symplectic return-time endomorphism `Dynamics.rauzyVeechReturnEnd`.

## Main declarations

- `Dynamics.ietIntersectionMatrixReal`: real linear operator induced by
  `Dynamics.ietIntersectionMatrix π`.
- `Dynamics.ietSymplecticSpace`: canonical symplectic homology space
  `LinearMap.range (ietIntersectionMatrixReal π)`.
- `Dynamics.ietSymplecticForm`, `Dynamics.ietSymplecticForm_apply_eq`,
  `Dynamics.ietSymplecticForm_skew`, `Dynamics.nondegenerate_ietSymplecticForm`: canonical
  nondegenerate skew-symmetric bilinear form on `Dynamics.ietSymplecticSpace π`.
- `Dynamics.transpose_rauzyVeechCocycleMatrix_mul_ietIntersectionMatrix`,
  `Dynamics.rauzyVeechReturnEnd`, `Dynamics.ietSymplecticForm_rauzyVeechReturnEnd`: iterated
  symplectic congruence and return-time symplectic endomorphism along infinitely Rauzy–Veech
  inducible orbits.
-/

@[expose] public section

noncomputable section

open scoped Dynamics Matrix

namespace Dynamics

section RauzyVeechSymplectic

private lemma map_intCast_one_mat {𝒜 : Type*} [DecidableEq 𝒜] :
    (1 : Matrix 𝒜 𝒜 ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

variable {𝒜 : Type*} [Fintype 𝒜]

private lemma map_intCast_mul_mat (M N : Matrix 𝒜 𝒜 ℤ) :
    (M * N).map (Int.cast : ℤ → ℝ) =
      M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

/-- Real linear operator induced by the skew-symmetric IET intersection matrix
`Dynamics.ietIntersectionMatrix π`. -/
def ietIntersectionMatrixReal (π : PermPair 𝒜) : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ) :=
  ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin

lemma ietIntersectionMatrixReal_def (π : PermPair 𝒜) :
    ietIntersectionMatrixReal π =
      ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin := rfl

@[simp, grind =] lemma ietIntersectionMatrixReal_apply (π : PermPair 𝒜) (v : 𝒜 → ℝ) :
    ietIntersectionMatrixReal π v =
      (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ v := rfl

private lemma ietIntersectionMatrixReal_transpose (π : PermPair 𝒜) :
    ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ))ᵀ =
      -((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)) := by
  ext α β
  have h := congrArg (fun M : Matrix 𝒜 𝒜 ℤ ↦ M α β) (ietIntersectionMatrix_transpose π)
  simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢
  exact_mod_cast h

private lemma dotProduct_ietIntersectionMatrixReal_skew (π : PermPair 𝒜) (x y : 𝒜 → ℝ) :
    dotProduct x (ietIntersectionMatrixReal π y) =
      -dotProduct (ietIntersectionMatrixReal π x) y := by
  let Ω : Matrix 𝒜 𝒜 ℝ := (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)
  have htr : Ωᵀ = -Ω := ietIntersectionMatrixReal_transpose π
  change dotProduct x (Ω *ᵥ y) = -dotProduct (Ω *ᵥ x) y
  rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose Ω, Matrix.vecMul_transpose,
    Matrix.transpose_transpose, htr, Matrix.neg_mulVec, neg_dotProduct]

/-- Canonical $2g$-dimensional real symplectic homology space
$H_\pi = \mathrm{im}(\Omega^\pi_{\mathbb{R}}) \le \mathbb{R}^{\mathcal{A}}$ attached to an IET
permutation pair `π`. -/
def ietSymplecticSpace (π : PermPair 𝒜) : Submodule ℝ (𝒜 → ℝ) :=
  LinearMap.range (ietIntersectionMatrixReal π)

lemma ietSymplecticSpace_def (π : PermPair 𝒜) :
    ietSymplecticSpace π = LinearMap.range (ietIntersectionMatrixReal π) := rfl

@[simp, grind =] lemma mem_ietSymplecticSpace_iff {π : PermPair 𝒜} {u : 𝒜 → ℝ} :
    u ∈ ietSymplecticSpace π ↔
      ∃ x : 𝒜 → ℝ, ietIntersectionMatrixReal π x = u := Iff.rfl

private lemma dotProduct_eq_of_ietIntersectionMatrixReal_eq {π : PermPair 𝒜}
    {x₁ x₂ : 𝒜 → ℝ}
    (hx : ietIntersectionMatrixReal π x₁ = ietIntersectionMatrixReal π x₂)
    (v : ietSymplecticSpace π) :
    dotProduct x₁ (v : 𝒜 → ℝ) = dotProduct x₂ (v : 𝒜 → ℝ) := by
  obtain ⟨y, hy⟩ := mem_ietSymplecticSpace_iff.mp v.2
  rw [← hy, dotProduct_ietIntersectionMatrixReal_skew,
    dotProduct_ietIntersectionMatrixReal_skew, hx]

/-- Canonical nondegenerate skew-symmetric bilinear form $\omega_\pi(\Omega^\pi x, v) =
\langle x, v \rangle$ on `Dynamics.ietSymplecticSpace π`. -/
noncomputable def ietSymplecticForm (π : PermPair 𝒜) :
    LinearMap.BilinForm ℝ (ietSymplecticSpace π) :=
  LinearMap.mk₂ ℝ
    (fun u v : ietSymplecticSpace π ↦
      dotProduct (mem_ietSymplecticSpace_iff.mp u.2).choose (v : 𝒜 → ℝ))
    (fun u₁ u₂ v ↦ by
      have hx₁ := (mem_ietSymplecticSpace_iff.mp u₁.2).choose_spec
      have hx₂ := (mem_ietSymplecticSpace_iff.mp u₂.2).choose_spec
      have hsum : ietIntersectionMatrixReal π
          ((mem_ietSymplecticSpace_iff.mp (u₁ + u₂).2).choose) =
          ietIntersectionMatrixReal π ((mem_ietSymplecticSpace_iff.mp u₁.2).choose +
            (mem_ietSymplecticSpace_iff.mp u₂.2).choose) := by
        rw [(mem_ietSymplecticSpace_iff.mp (u₁ + u₂).2).choose_spec, map_add, hx₁, hx₂]; rfl
      rw [dotProduct_eq_of_ietIntersectionMatrixReal_eq hsum v, add_dotProduct])
    (fun c u v ↦ by
      have hx := (mem_ietSymplecticSpace_iff.mp u.2).choose_spec
      have hsm : ietIntersectionMatrixReal π
          ((mem_ietSymplecticSpace_iff.mp (c • u).2).choose) =
          ietIntersectionMatrixReal π (c • (mem_ietSymplecticSpace_iff.mp u.2).choose) := by
        rw [(mem_ietSymplecticSpace_iff.mp (c • u).2).choose_spec, map_smul, hx]; rfl
      rw [dotProduct_eq_of_ietIntersectionMatrixReal_eq hsm v, smul_dotProduct, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp [dotProduct_add])
    (fun c u v ↦ by simp [dotProduct_smul])

lemma ietSymplecticForm_def (π : PermPair 𝒜) (u v : ietSymplecticSpace π) :
    ietSymplecticForm π u v =
      dotProduct (mem_ietSymplecticSpace_iff.mp u.2).choose (v : 𝒜 → ℝ) := rfl

/-- Explicit evaluation of `Dynamics.ietSymplecticForm π` on any preimage representative
`u = ietIntersectionMatrixReal π x`. -/
theorem ietSymplecticForm_apply_eq (π : PermPair 𝒜) {x : 𝒜 → ℝ}
    {u : ietSymplecticSpace π} (hx : ietIntersectionMatrixReal π x = u)
    (v : ietSymplecticSpace π) :
    ietSymplecticForm π u v = dotProduct x (v : 𝒜 → ℝ) :=
  dotProduct_eq_of_ietIntersectionMatrixReal_eq
    ((mem_ietSymplecticSpace_iff.mp u.2).choose_spec.trans hx.symm) v

/-- Skew-symmetry of `Dynamics.ietSymplecticForm π`. -/
theorem ietSymplecticForm_skew (π : PermPair 𝒜) (u v : ietSymplecticSpace π) :
    ietSymplecticForm π v u = -ietSymplecticForm π u v := by
  obtain ⟨x, hx⟩ := mem_ietSymplecticSpace_iff.mp u.2
  obtain ⟨y, hy⟩ := mem_ietSymplecticSpace_iff.mp v.2
  rw [ietSymplecticForm_apply_eq π hy u, ietSymplecticForm_apply_eq π hx v, ← hx, ← hy,
    dotProduct_ietIntersectionMatrixReal_skew, dotProduct_comm]

/-- Nondegeneracy of the canonical symplectic form `Dynamics.ietSymplecticForm π`. -/
theorem nondegenerate_ietSymplecticForm (π : PermPair 𝒜) :
    (ietSymplecticForm π).Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · ext α
    have hzero : dotProduct (u : 𝒜 → ℝ) (u : 𝒜 → ℝ) = 0 := by
      have h := hu ⟨ietIntersectionMatrixReal π (u : 𝒜 → ℝ), ⟨u, rfl⟩⟩
      rw [ietSymplecticForm_skew, neg_eq_zero,
        ietSymplecticForm_apply_eq π rfl u] at h
      exact h
    have hsum : ∑ β : 𝒜, (u : 𝒜 → ℝ) β * (u : 𝒜 → ℝ) β = 0 := hzero
    have hterm : (u : 𝒜 → ℝ) α * (u : 𝒜 → ℝ) α = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦ mul_self_nonneg _).mp
        hsum α (Finset.mem_univ α)
    exact mul_self_eq_zero.mp hterm
  · ext α
    have hzero : dotProduct (v : 𝒜 → ℝ) (v : 𝒜 → ℝ) = 0 := by
      have h := hv ⟨ietIntersectionMatrixReal π (v : 𝒜 → ℝ), ⟨v, rfl⟩⟩
      rwa [ietSymplecticForm_apply_eq π rfl v] at h
    have hsum : ∑ β : 𝒜, (v : 𝒜 → ℝ) β * (v : 𝒜 → ℝ) β = 0 := hzero
    have hterm : (v : 𝒜 → ℝ) α * (v : 𝒜 → ℝ) α = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦ mul_self_nonneg _).mp
        hsum α (Finset.mem_univ α)
    exact mul_self_eq_zero.mp hterm

section IteratedSymplecticCocycle

variable [Nonempty 𝒜]

/-- Iterated symplectic congruence `B(0, n)ᵀ * Ω^π * B(0, n) = Ω^{π^{(n)}}` along any
infinitely Rauzy–Veech inducible orbit. -/
theorem transpose_rauzyVeechCocycleMatrix_mul_ietIntersectionMatrix {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hinf : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    (rauzyVeechCocycleMatrix 0 n π ℓ)ᵀ * ietIntersectionMatrix π *
        rauzyVeechCocycleMatrix 0 n π ℓ =
      ietIntersectionMatrix (rauzyVeechPermIter n π ℓ) := by
  classical
  induction n with
  | zero =>
    rw [rauzyVeechPermIter_zero, rauzyVeechCocycleMatrix_self]
    change (1 : Matrix 𝒜 𝒜 ℤ)ᵀ * ietIntersectionMatrix π * 1 = ietIntersectionMatrix π
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
    let C := rauzyVeechCocycleMatrix 0 k π ℓ
    let S := rauzyVeechStepMatrix k π ℓ
    rw [rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le k), Matrix.transpose_mul]
    have hreassoc : (Sᵀ * Cᵀ) * ietIntersectionMatrix π * (C * S) =
        Sᵀ * (Cᵀ * ietIntersectionMatrix π * C) * S := by
      simp only [Matrix.mul_assoc]
    rw [hreassoc, ih]
    have hk_irr : IsIrreduciblePermPair (rauzyVeechPermIter k π ℓ) :=
      hinf.isIrreduciblePermPair hπ hm k
    have hk_ne := hinf.2 k
    simpa only [S, rauzyVeechStepMatrix_def, rauzyVeechPermIter_succ] using
      transpose_rauzyVeechMatrix_mul_ietIntersectionMatrix hk_irr hm hk_ne

private lemma rauzyVeechReturn_comm_real [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hinf : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hret : rauzyVeechPermIter n π ℓ = π) :
    let B := rauzyVeechCocycleMatrix 0 n π ℓ
    (B.map (Int.cast : ℤ → ℝ))ᵀ * (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) =
      (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *
        B⁻¹.map (Int.cast : ℤ → ℝ) := by
  intro B
  have hdet : B.det = 1 := hinf.det_cocycleMatrix hπ hm 0 n
  have hcong : Bᵀ * ietIntersectionMatrix π * B = ietIntersectionMatrix π := by
    simpa only [B, hret] using
      transpose_rauzyVeechCocycleMatrix_mul_ietIntersectionMatrix hπ hm hinf n
  have hBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (by rw [hdet]; exact isUnit_one)
  have hcomm : Bᵀ * ietIntersectionMatrix π = ietIntersectionMatrix π * B⁻¹ := by
    calc Bᵀ * ietIntersectionMatrix π
        = (Bᵀ * ietIntersectionMatrix π) * 1 := (Matrix.mul_one _).symm
      _ = (Bᵀ * ietIntersectionMatrix π) * (B * B⁻¹) := by rw [hBinv]
      _ = (Bᵀ * ietIntersectionMatrix π * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ietIntersectionMatrix π * B⁻¹ := by rw [hcong]
  have htr : Bᵀ.map (Int.cast : ℤ → ℝ) = (B.map (Int.cast : ℤ → ℝ))ᵀ := by
    ext i j; rfl
  rw [← htr, ← map_intCast_mul_mat, hcomm, map_intCast_mul_mat]

/-- At any return time `n` where `rauzyVeechPermIter n π ℓ = π`, the transpose of the
Rauzy–Veech cocycle matrix `B(0, n)` restricts to an endomorphism of
`Dynamics.ietSymplecticSpace π`. -/
noncomputable def rauzyVeechReturnEnd {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ)
    {n : ℕ} (hret : rauzyVeechPermIter n π ℓ = π) :
    Module.End ℝ (ietSymplecticSpace π) :=
  let _ : DecidableEq 𝒜 := Classical.typeDecidableEq 𝒜
  let B : Matrix 𝒜 𝒜 ℤ := rauzyVeechCocycleMatrix 0 n π ℓ
  let Bℝ : Matrix 𝒜 𝒜 ℝ := B.map (Int.cast : ℤ → ℝ)
  LinearMap.restrict Bℝᵀ.mulVecLin (p := ietSymplecticSpace π)
    (q := ietSymplecticSpace π) fun u hu ↦ by
      obtain ⟨x, rfl⟩ := mem_ietSymplecticSpace_iff.mp hu
      have hcommℝ := rauzyVeechReturn_comm_real hπ hm hinf hret
      refine ⟨B⁻¹.map (Int.cast : ℤ → ℝ) *ᵥ x, ?_⟩
      change (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ
          (B⁻¹.map (Int.cast : ℤ → ℝ) *ᵥ x) =
        Bℝᵀ *ᵥ ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ x)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcommℝ]

@[simp, grind =] lemma rauzyVeechReturnEnd_apply {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hinf : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hret : rauzyVeechPermIter n π ℓ = π) (u : ietSymplecticSpace π) :
    ((rauzyVeechReturnEnd hπ hm hinf hret u : ietSymplecticSpace π) : 𝒜 → ℝ) =
      ((rauzyVeechCocycleMatrix 0 n π ℓ).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ
        (u : 𝒜 → ℝ) := rfl

/-- At every return time `n` (`rauzyVeechPermIter n π ℓ = π`), `Dynamics.rauzyVeechReturnEnd`
preserves the canonical symplectic form `Dynamics.ietSymplecticForm π`. -/
theorem ietSymplecticForm_rauzyVeechReturnEnd {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ)
    {n : ℕ} (hret : rauzyVeechPermIter n π ℓ = π) (u v : ietSymplecticSpace π) :
    ietSymplecticForm π (rauzyVeechReturnEnd hπ hm hinf hret u)
      (rauzyVeechReturnEnd hπ hm hinf hret v) = ietSymplecticForm π u v := by
  classical
  let B : Matrix 𝒜 𝒜 ℤ := rauzyVeechCocycleMatrix 0 n π ℓ
  let Bℝ : Matrix 𝒜 𝒜 ℝ := B.map (Int.cast : ℤ → ℝ)
  have hdet : B.det = 1 := hinf.det_cocycleMatrix hπ hm 0 n
  have hBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (by rw [hdet]; exact isUnit_one)
  have hBinvℝ : Bℝ * B⁻¹.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul_mat, hBinv, map_intCast_one_mat]
  have hcommℝ := rauzyVeechReturn_comm_real hπ hm hinf hret
  obtain ⟨x, hx⟩ := mem_ietSymplecticSpace_iff.mp u.2
  have hpre : ietIntersectionMatrixReal π (B⁻¹.map (Int.cast : ℤ → ℝ) *ᵥ x) =
      (rauzyVeechReturnEnd hπ hm hinf hret u : 𝒜 → ℝ) := by
    rw [rauzyVeechReturnEnd_apply, ← hx, ietIntersectionMatrixReal_apply,
      ietIntersectionMatrixReal_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcommℝ]
  rw [ietSymplecticForm_apply_eq π hpre, ietSymplecticForm_apply_eq π hx,
    rauzyVeechReturnEnd_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, hBinvℝ, Matrix.one_mulVec]

end IteratedSymplecticCocycle

end RauzyVeechSymplectic

end Dynamics
