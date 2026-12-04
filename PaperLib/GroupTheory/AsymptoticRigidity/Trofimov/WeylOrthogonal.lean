module

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.HarmonicRep
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Instances.Matrix

/-!
# Weyl Orthogonalization and Frobenius Commutator Cancellation

standard Lean axioms Weyl orthogonalization of norm-preserving real matrix representations via
Haar
averaging on the compact isometry group `NormIsom N`, together with the Frobenius norm
calculus and non-spectral commutator-cancellation lemma in `U(r)`.
-/

@[expose] public section

open Set Finset BigOperators Matrix MeasureTheory
open scoped Pointwise Matrix

namespace SimpleGraph

/-! ### 1. Weyl Orthogonalization via Compact Haar Averaging -/

section WeylOrthogonalization

/-- A real norm on `Fin r → ℝ` bundled with its defining axioms. -/
structure RealNorm (r : ℕ) where
  /-- Underlying norm function. -/
  toFun : (Fin r → ℝ) → ℝ
  /-- Nonnegativity. -/
  nonneg : ∀ v, 0 ≤ toFun v
  /-- Definiteness. -/
  eq_zero_iff : ∀ v, toFun v = 0 ↔ v = 0
  /-- Subadditivity. -/
  add_le : ∀ u v, toFun (u + v) ≤ toFun u + toFun v
  /-- Absolute homogeneity. -/
  smul : ∀ c v, toFun (c • v) = |c| * toFun v

/-- The compact topological group of real `r × r` matrices preserving a `RealNorm r`. -/
def NormIsom {r : ℕ} (N : RealNorm r) : Type :=
  { A : Matrix (Fin r) (Fin r) ℝ // ∀ v : Fin r → ℝ, N.toFun (A *ᵥ v) = N.toFun v }

private lemma norm_equiv_bounds {r : ℕ} (hr : 0 < r) (N : RealNorm r) :
    ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧ Continuous N.toFun ∧
      ∀ v : Fin r → ℝ, c₁ * ‖v‖ ≤ N.toFun v ∧ N.toFun v ≤ C₂ * ‖v‖ := by
  let C₂ : ℝ := (∑ i : Fin r, N.toFun (Pi.single i 1)) + 1
  have hC₂_pos : 0 < C₂ := by
    have hsum : 0 ≤ ∑ i : Fin r, N.toFun (Pi.single i 1) :=
      Finset.sum_nonneg fun i _ ↦ N.nonneg _
    linarith
  have hN_upper : ∀ v : Fin r → ℝ, N.toFun v ≤ C₂ * ‖v‖ := by
    intro v
    have hdecomp : v = ∑ i : Fin r, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hsum_le : ∀ s : Finset (Fin r),
        N.toFun (∑ i ∈ s, v i • Pi.single i (1 : ℝ)) ≤
          ∑ i ∈ s, |v i| * N.toFun (Pi.single i 1) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact ((N.eq_zero_iff 0).mpr rfl).le
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        calc N.toFun (v a • Pi.single a 1 + ∑ i ∈ s, v i • Pi.single i 1)
            ≤ N.toFun (v a • Pi.single a 1) + N.toFun (∑ i ∈ s, v i • Pi.single i 1) :=
              N.add_le _ _
          _ = |v a| * N.toFun (Pi.single a 1) + N.toFun (∑ i ∈ s, v i • Pi.single i 1) := by
              rw [N.smul]
          _ ≤ |v a| * N.toFun (Pi.single a 1) + ∑ i ∈ s, |v i| * N.toFun (Pi.single i 1) := by
              linarith
    have h1 : N.toFun v ≤ ∑ i : Fin r, |v i| * N.toFun (Pi.single i 1) := by
      conv_lhs => rw [hdecomp]
      exact hsum_le Finset.univ
    have h2 : ∑ i : Fin r, |v i| * N.toFun (Pi.single i 1) ≤
        ∑ i : Fin r, ‖v‖ * N.toFun (Pi.single i 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : |v i| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
      exact mul_le_mul_of_nonneg_right hi (N.nonneg _)
    rw [← Finset.mul_sum] at h2
    have h3 : ‖v‖ * ∑ i : Fin r, N.toFun (Pi.single i 1) ≤ C₂ * ‖v‖ := by
      have hnv := norm_nonneg v
      dsimp only [C₂]; nlinarith
    exact (h1.trans h2).trans h3
  have hN_cont : Continuous N.toFun := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / C₂, div_pos hε hC₂_pos, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hneg : ∀ w, N.toFun (-w) = N.toFun w := fun w ↦ by
      have h := N.smul (-1) w
      simpa using h
    have h1 : N.toFun y - N.toFun x ≤ N.toFun (y - x) := by
      have := N.add_le (y - x) x
      rw [sub_add_cancel] at this; linarith
    have h2 : N.toFun x - N.toFun y ≤ N.toFun (y - x) := by
      have := N.add_le (x - y) y
      rw [sub_add_cancel] at this
      have hxy : N.toFun (x - y) = N.toFun (y - x) := by
        rw [← hneg (y - x), neg_sub]
      linarith
    have habs : |N.toFun y - N.toFun x| ≤ N.toFun (y - x) := abs_le.mpr ⟨by linarith, h1⟩
    have hup : N.toFun (y - x) ≤ C₂ * ‖y - x‖ := hN_upper (y - x)
    rw [dist_eq_norm] at hy
    have hlt : C₂ * ‖y - x‖ < ε := by
      have := mul_lt_mul_of_pos_left hy hC₂_pos
      rwa [mul_div_cancel₀ _ hC₂_pos.ne'] at this
    linarith
  let S : Set (Fin r → ℝ) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := by
    let e0 : Fin r → ℝ := Pi.single ⟨0, hr⟩ 1
    refine ⟨e0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    simp [e0, Pi.norm_single]
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := hS_comp.exists_isMinOn hS_ne hN_cont.continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hv₀S
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_norm
  let c₁ : ℝ := N.toFun v₀
  have hc₁_pos : 0 < c₁ :=
    lt_of_le_of_ne (N.nonneg v₀) (Ne.symm fun h0 ↦ hv₀_ne ((N.eq_zero_iff v₀).mp h0))
  refine ⟨c₁, C₂, hc₁_pos, hC₂_pos, hN_cont, fun v ↦ ⟨?_, hN_upper v⟩⟩
  by_cases hv : v = 0
  · subst hv; simp [N.nonneg 0]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : Fin r → ℝ := (‖v‖)⁻¹ • v
    have hwS : w ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hnv.ne'
    have hle : c₁ ≤ N.toFun w := hv₀_min hwS
    rw [show N.toFun w = |(‖v‖)⁻¹| * N.toFun v from N.smul _ v,
      abs_of_pos (inv_pos.mpr hnv)] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hnv.le
    rwa [mul_comm (‖v‖⁻¹), mul_assoc, inv_mul_cancel₀ hnv.ne', mul_one] at hmul

theorem normIsom_det_ne_zero {r : ℕ} {N : RealNorm r} (A : NormIsom N) : A.1.det ≠ 0 := by
  have hinj : Function.Injective (Matrix.mulVecLin A.1) := by
    intro u v huv
    have h0 : A.1 *ᵥ (u - v) = 0 := by
      change Matrix.mulVecLin A.1 (u - v) = 0
      rw [map_sub, huv, sub_self]
    have hN0 : N.toFun (u - v) = 0 := by
      rw [← A.2 (u - v), h0]; exact (N.eq_zero_iff 0).mpr rfl
    exact sub_eq_zero.mp ((N.eq_zero_iff (u - v)).mp hN0)
  have hbij : Function.Bijective (Matrix.mulVecLin A.1) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective (Matrix.mulVecLin A.1) hbij
  let B : Matrix (Fin r) (Fin r) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hBA : B * A.1 = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    refine LinearMap.ext fun v ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_toMatrix']
    exact e.symm_apply_apply v
  exact Matrix.det_ne_zero_of_left_inverse hBA

theorem exists_normIsom_inv_matrix {r : ℕ} {N : RealNorm r} (A : NormIsom N) :
    ∀ v : Fin r → ℝ, N.toFun (A.1⁻¹ *ᵥ v) = N.toFun v := by
  intro v
  have hdet : IsUnit A.1.det := isUnit_iff_ne_zero.mpr (normIsom_det_ne_zero A)
  calc N.toFun (A.1⁻¹ *ᵥ v) = N.toFun (A.1 *ᵥ (A.1⁻¹ *ᵥ v)) := (A.2 _).symm
    _ = N.toFun ((A.1 * A.1⁻¹) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = N.toFun v := by rw [Matrix.mul_nonsing_inv A.1 hdet, Matrix.one_mulVec]

noncomputable instance instGroupNormIsom {r : ℕ} (N : RealNorm r) : Group (NormIsom N) where
  mul A B := ⟨A.1 * B.1, fun v ↦ by
    have h1 : (A.1 * B.1) *ᵥ v = A.1 *ᵥ (B.1 *ᵥ v) := (Matrix.mulVec_mulVec v A.1 B.1).symm
    rw [h1, A.2, B.2]⟩
  mul_assoc A B C := Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)
  one := ⟨1, fun v ↦ by simp⟩
  one_mul A := Subtype.ext (Matrix.one_mul A.1)
  mul_one A := Subtype.ext (Matrix.mul_one A.1)
  inv A := ⟨A.1⁻¹, exists_normIsom_inv_matrix A⟩
  inv_mul_cancel A := Subtype.ext <|
    Matrix.nonsing_inv_mul A.1 (isUnit_iff_ne_zero.mpr (normIsom_det_ne_zero A))

instance instTopologicalSpaceNormIsom {r : ℕ} (N : RealNorm r) : TopologicalSpace (NormIsom N) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance instT2SpaceNormIsom {r : ℕ} (N : RealNorm r) : T2Space (NormIsom N) :=
  inferInstanceAs (T2Space (Subtype _))

instance instNonemptyNormIsom {r : ℕ} (N : RealNorm r) : Nonempty (NormIsom N) := ⟨1⟩

instance instCompactSpaceNormIsom {r : ℕ} (N : RealNorm r) : CompactSpace (NormIsom N) := by
  by_cases hr : r = 0
  · subst hr
    have : Subsingleton (NormIsom N) := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    exact Finite.compactSpace
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
  obtain ⟨c₁, C₂, hc₁_pos, hC₂_pos, hN_cont, hN_bds⟩ := norm_equiv_bounds hr_pos N
  have hcomp_set :
      IsCompact { A : Matrix (Fin r) (Fin r) ℝ | ∀ v, N.toFun (A *ᵥ v) = N.toFun v } := by
    let M : ℝ := C₂ / c₁
    let Kbox : Set (Matrix (Fin r) (Fin r) ℝ) := (Set.Icc (-M) M).matrix
    have hKbox : IsCompact Kbox := isCompact_Icc.matrix
    have hclosed :
        IsClosed { A : Matrix (Fin r) (Fin r) ℝ | ∀ v, N.toFun (A *ᵥ v) = N.toFun v } := by
      have heq : { A : Matrix (Fin r) (Fin r) ℝ | ∀ v, N.toFun (A *ᵥ v) = N.toFun v } =
          ⋂ v : Fin r → ℝ, { A : Matrix (Fin r) (Fin r) ℝ | N.toFun (A *ᵥ v) = N.toFun v } := by
        ext A; simp
      rw [heq]
      refine isClosed_iInter fun v ↦ isClosed_eq ?_ continuous_const
      refine hN_cont.comp (continuous_pi fun i ↦ ?_)
      change Continuous (fun A : Matrix (Fin r) (Fin r) ℝ ↦ ∑ j : Fin r, A i j * v j)
      fun_prop
    have hsub : { A : Matrix (Fin r) (Fin r) ℝ | ∀ v, N.toFun (A *ᵥ v) = N.toFun v } ⊆ Kbox := by
      intro A hA i j
      let ej : Fin r → ℝ := Pi.single j 1
      have hej_norm : ‖ej‖ = 1 := by simp [ej, Pi.norm_single]
      have h1 : c₁ * ‖A *ᵥ ej‖ ≤ N.toFun (A *ᵥ ej) := (hN_bds (A *ᵥ ej)).1
      have h2 : N.toFun (A *ᵥ ej) = N.toFun ej := hA ej
      have h3 : N.toFun ej ≤ C₂ * ‖ej‖ := (hN_bds ej).2
      have h4 : ‖A *ᵥ ej‖ ≤ M := by
        rw [hej_norm, mul_one] at h3
        exact (le_div_iff₀ hc₁_pos).mpr (by linarith)
      have h5 : |A i j| ≤ ‖A *ᵥ ej‖ := by
        have hcol : (A *ᵥ ej) i = A i j := by simp [ej]
        rw [← hcol]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (A *ᵥ ej) i
      exact abs_le.mp (h5.trans h4)
    exact hKbox.of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcomp_set

private lemma continuous_normIsom_entry {r : ℕ} {N : RealNorm r} (i j : Fin r) :
    Continuous (fun g : NormIsom N ↦ g.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

instance instIsTopologicalGroupNormIsom {r : ℕ} (N : RealNorm r) :
    IsTopologicalGroup (NormIsom N) := by
  have hcont_mul : Continuous (fun p : NormIsom N × NormIsom N ↦ p.1 * p.2) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_matrix fun i j ↦
      continuous_finsetSum Finset.univ fun k _ ↦
        ((continuous_normIsom_entry i k).comp continuous_fst).mul
          ((continuous_normIsom_entry k j).comp continuous_snd)
  have hcont_inv : Continuous (fun A : NormIsom N ↦ A⁻¹) := by
    refine Continuous.subtype_mk ?_ _
    have hval : Continuous (fun A : NormIsom N ↦ A.1) := continuous_subtype_val
    have hdet_cont : Continuous (fun A : NormIsom N ↦ A.1.det) := hval.matrix_det
    have hdet_ne : ∀ A : NormIsom N, A.1.det ≠ 0 := normIsom_det_ne_zero
    have hadj_cont : Continuous (fun A : NormIsom N ↦ A.1.adjugate) := hval.matrix_adjugate
    have hsmul_cont : Continuous (fun A : NormIsom N ↦ (A.1.det)⁻¹ • A.1.adjugate) :=
      (hdet_cont.inv₀ hdet_ne).smul hadj_cont
    refine hsmul_cont.congr fun A ↦ ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  exact { continuous_mul := hcont_mul, continuous_inv := hcont_inv }

instance instMeasurableSpaceNormIsom {r : ℕ} (N : RealNorm r) : MeasurableSpace (NormIsom N) :=
  borel (NormIsom N)

instance instBorelSpaceNormIsom {r : ℕ} (N : RealNorm r) : BorelSpace (NormIsom N) := ⟨rfl⟩

/-- Realizing `NormIsom N` as a compact topological group and averaging `g * gᵀ` over Haar measure
to conjugate any `N`-preserving representation `ρM : G →* GL_r(ℝ)` into `U(r)` with the same
kernel. -/
theorem exists_unitary_conj_of_norm_preserving {r : ℕ} (N : (Fin r → ℝ) → ℝ)
    (hN_nonneg : ∀ v, 0 ≤ N v) (hN_zero : ∀ v, N v = 0 ↔ v = 0)
    (hN_add : ∀ u v, N (u + v) ≤ N u + N v) (hN_smul : ∀ c v, N (c • v) = |c| * N v)
    {G : Type*} [Group G] (ρM : G →* (Matrix (Fin r) (Fin r) ℝ)ˣ)
    (hpres : ∀ g v, N ((ρM g : Matrix (Fin r) (Fin r) ℝ) *ᵥ v) = N v) :
    ∃ ρU : G →* unitary (Matrix (Fin r) (Fin r) ℂ), ρU.ker = ρM.ker := by
  let NR : RealNorm r := ⟨N, hN_nonneg, hN_zero, hN_add, hN_smul⟩
  let K₀ : TopologicalSpace.PositiveCompacts (NormIsom NR) := ⊤
  let μ : Measure (NormIsom NR) := Measure.haarMeasure K₀
  have hint_cont : ∀ f : NormIsom NR → ℝ, Continuous f → Integrable f μ := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let C : Matrix (Fin r) (Fin r) ℝ := fun i j ↦ ∫ g : NormIsom NR, (g.1 * g.1ᵀ) i j ∂μ
  have hentry_cont : ∀ i j : Fin r, Continuous (fun g : NormIsom NR ↦ (g.1 * g.1ᵀ) i j) := by
    intro i j
    exact continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_normIsom_entry i k).mul (continuous_normIsom_entry j k)
  have hC_symm : C.IsHermitian := by
    ext i j
    change C j i = C i j
    dsimp only [C]
    congr 1; ext g
    simp [Matrix.mul_apply, mul_comm]
  have hC_inv : ∀ h : NormIsom NR, h.1 * C * h.1ᵀ = C := by
    intro h
    ext i j
    have hlhs : (h.1 * C * h.1ᵀ) i j =
        ∑ k : Fin r, ∑ l : Fin r, h.1 i k * C k l * h.1 j l := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hlhs]
    have hpull : ∑ k : Fin r, ∑ l : Fin r, h.1 i k * C k l * h.1 j l =
        ∫ g : NormIsom NR, ∑ k : Fin r, ∑ l : Fin r,
          h.1 i k * (g.1 * g.1ᵀ) k l * h.1 j l ∂μ := by
      have hinner : ∀ k : Fin r,
          ∑ l : Fin r, h.1 i k * C k l * h.1 j l =
          ∫ g : NormIsom NR, ∑ l : Fin r, h.1 i k * (g.1 * g.1ᵀ) k l * h.1 j l ∂μ := by
        intro k
        have hfl : ∀ l : Fin r,
            Integrable (fun g : NormIsom NR ↦ h.1 i k * (g.1 * g.1ᵀ) k l * h.1 j l) μ :=
          fun l ↦ hint_cont _ ((continuous_const.mul (hentry_cont k l)).mul continuous_const)
        symm
        rw [integral_finsetSum Finset.univ (fun l _ ↦ hfl l)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [C]
        rw [integral_mul_const, integral_const_mul]
      simp_rw [hinner]
      have hfk : ∀ k : Fin r,
          Integrable (fun g : NormIsom NR ↦ ∑ l : Fin r, h.1 i k * (g.1 * g.1ᵀ) k l * h.1 j l) μ :=
        fun k ↦ hint_cont _ (continuous_finsetSum Finset.univ fun l _ ↦
          (continuous_const.mul (hentry_cont k l)).mul continuous_const)
      symm
      exact integral_finsetSum Finset.univ (fun k _ ↦ hfk k)
    rw [hpull]
    have hfun : (fun g : NormIsom NR ↦
          ∑ k : Fin r, ∑ l : Fin r, h.1 i k * (g.1 * g.1ᵀ) k l * h.1 j l) =
        fun g : NormIsom NR ↦ ((h * g).1 * (h * g).1ᵀ) i j := by
      ext g
      have hmat : ((h.1 * g.1) * (h.1 * g.1)ᵀ) i j =
          (h.1 * (g.1 * g.1ᵀ) * h.1ᵀ) i j := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      change _ = ((h.1 * g.1) * (h.1 * g.1)ᵀ) i j
      rw [hmat]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hfun]
    exact integral_mul_left_eq_self (fun g : NormIsom NR ↦ (g.1 * g.1ᵀ) i j) h
  have hC_pos : C.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hC_symm, fun v hv ↦ ?_⟩
    have hquad : dotProduct (star v) (C *ᵥ v) =
        ∫ g : NormIsom NR, ∑ k : Fin r, ((g.1ᵀ *ᵥ v) k) ^ 2 ∂μ := by
      have h1 : dotProduct (star v) (C *ᵥ v) =
          ∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1]
      have h2 : ∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j =
          ∫ g : NormIsom NR, ∑ i : Fin r, ∑ j : Fin r, v i * (g.1 * g.1ᵀ) i j * v j ∂μ := by
        have hinner : ∀ i : Fin r,
            ∑ j : Fin r, v i * C i j * v j =
            ∫ g : NormIsom NR, ∑ j : Fin r, v i * (g.1 * g.1ᵀ) i j * v j ∂μ := by
          intro i
          have hfj : ∀ j : Fin r,
              Integrable (fun g : NormIsom NR ↦ v i * (g.1 * g.1ᵀ) i j * v j) μ :=
            fun j ↦ hint_cont _ ((continuous_const.mul (hentry_cont i j)).mul continuous_const)
          symm
          rw [integral_finsetSum Finset.univ (fun j _ ↦ hfj j)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [C]
          rw [integral_mul_const, integral_const_mul]
        simp_rw [hinner]
        have hfi : ∀ i : Fin r,
            Integrable (fun g : NormIsom NR ↦ ∑ j : Fin r, v i * (g.1 * g.1ᵀ) i j * v j) μ :=
          fun i ↦ hint_cont _ (continuous_finsetSum Finset.univ fun j _ ↦
            (continuous_const.mul (hentry_cont i j)).mul continuous_const)
        symm
        exact integral_finsetSum Finset.univ (fun i _ ↦ hfi i)
      rw [h2]
      congr 1; ext g
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, sq]
      calc ∑ i : Fin r, ∑ j : Fin r, v i * (∑ k : Fin r, g.1 i k * g.1 j k) * v j
          = ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, (g.1 i k * v i) * (g.1 j k * v j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ i : Fin r, ∑ k : Fin r, ∑ j : Fin r, (g.1 i k * v i) * (g.1 j k * v j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r, (g.1 i k * v i) * (g.1 j k * v j) :=
            Finset.sum_comm
        _ = ∑ k : Fin r, (∑ i : Fin r, g.1 i k * v i) * (∑ j : Fin r, g.1 j k * v j) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hquad]
    let f : NormIsom NR → ℝ := fun g ↦ ∑ k : Fin r, ((g.1ᵀ *ᵥ v) k) ^ 2
    have hf_cont : Continuous f :=
      continuous_finsetSum Finset.univ fun k _ ↦
        (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_normIsom_entry i k).mul continuous_const).pow 2
    have hf_nn : 0 ≤ f := fun g ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hf_ne : f 1 ≠ 0 := by
      have hval : f 1 = ∑ k : Fin r, (v k) ^ 2 := by
        change ∑ k : Fin r, (((1 : Matrix (Fin r) (Fin r) ℝ)ᵀ *ᵥ v) k) ^ 2 = _
        simp [Matrix.transpose_one, Matrix.one_mulVec]
      rw [hval]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
      have hpos : 0 < ∑ i : Fin r, (v i) ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_ne_zero hk)
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ k))
      exact hpos.ne'
    exact hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace f) hf_nn hf_ne
  obtain ⟨P, -, hPC, -, -, -⟩ :=
    exists_simultaneous_diag_posDef hC_pos hC_pos (fun _ ↦ le_rfl)
  let Q : Matrix (Fin r) (Fin r) ℝ := Pᵀ
  have hQC : Q * C * Qᵀ = 1 := by simpa [Q] using hPC
  have hQ_det : IsUnit Q.det := by
    have hdet : Q.det * C.det * Q.det = 1 := by
      have h := congrArg Matrix.det hQC
      simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_det
  have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_det
  have hC_eq : C = Q⁻¹ * (Q⁻¹)ᵀ := by
    have h1 : Q⁻¹ * (Q * C * Qᵀ) * (Q⁻¹)ᵀ = Q⁻¹ * 1 * (Q⁻¹)ᵀ := by rw [hQC]
    have hQt_inv : Qᵀ * (Q⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hQinvQ, Matrix.transpose_one]
    calc C = 1 * C * 1 := by simp
      _ = (Q⁻¹ * Q) * C * (Qᵀ * (Q⁻¹)ᵀ) := by rw [hQinvQ, hQt_inv]
      _ = Q⁻¹ * (Q * C * Qᵀ) * (Q⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * 1 * (Q⁻¹)ᵀ := h1
      _ = Q⁻¹ * (Q⁻¹)ᵀ := by simp
  have horth : ∀ h : NormIsom NR, (Q * h.1 * Q⁻¹) * (Q * h.1 * Q⁻¹)ᵀ = 1 := by
    intro h
    calc (Q * h.1 * Q⁻¹) * (Q * h.1 * Q⁻¹)ᵀ
        = Q * (h.1 * (Q⁻¹ * (Q⁻¹)ᵀ) * h.1ᵀ) * Qᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q * (h.1 * C * h.1ᵀ) * Qᵀ := by rw [← hC_eq]
      _ = Q * C * Qᵀ := by rw [hC_inv h]
      _ = 1 := hQC
  let embedC : Matrix (Fin r) (Fin r) ℝ →+* Matrix (Fin r) (Fin r) ℂ :=
    Complex.ofRealHom.mapMatrix
  let toU : G → unitary (Matrix (Fin r) (Fin r) ℂ) := fun g ↦
    let h : NormIsom NR := ⟨(ρM g : Matrix (Fin r) (Fin r) ℝ), hpres g⟩
    let O : Matrix (Fin r) (Fin r) ℝ := Q * h.1 * Q⁻¹
    let M : Matrix (Fin r) (Fin r) ℂ := embedC O
    have hO_mul : O * Oᵀ = 1 := horth h
    have hO_mul' : Oᵀ * O = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin r))).mp hO_mul
    have hM_star : star M = embedC Oᵀ := by
      ext i j; simp [M, embedC, Matrix.transpose_apply]
    ⟨M, by
      rw [Unitary.mem_iff, hM_star]
      constructor
      · rw [← map_mul, hO_mul', map_one]
      · rw [← map_mul, hO_mul, map_one]⟩
  let ρU : G →* unitary (Matrix (Fin r) (Fin r) ℂ) :=
    { toFun := toU
      map_one' := Subtype.ext <| by
        change embedC (Q * ((ρM 1 : (Matrix (Fin r) (Fin r) ℝ)ˣ) : Matrix (Fin r) (Fin r) ℝ) *
            Q⁻¹) = 1
        rw [map_one ρM, Units.val_one, Matrix.mul_one, hQQinv, map_one]
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| by
        change embedC (Q * ((ρM (g₁ * g₂) : (Matrix (Fin r) (Fin r) ℝ)ˣ) :
            Matrix (Fin r) (Fin r) ℝ) * Q⁻¹) =
          embedC (Q * (ρM g₁ : Matrix (Fin r) (Fin r) ℝ) * Q⁻¹) *
          embedC (Q * (ρM g₂ : Matrix (Fin r) (Fin r) ℝ) * Q⁻¹)
        rw [map_mul ρM, Units.val_mul, ← map_mul]
        congr 1
        let A₁ : Matrix (Fin r) (Fin r) ℝ := (ρM g₁ : Matrix (Fin r) (Fin r) ℝ)
        let A₂ : Matrix (Fin r) (Fin r) ℝ := (ρM g₂ : Matrix (Fin r) (Fin r) ℝ)
        calc Q * (A₁ * A₂) * Q⁻¹
            = Q * A₁ * (Q⁻¹ * Q) * A₂ * Q⁻¹ := by
                rw [hQinvQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Q * A₁ * Q⁻¹) * (Q * A₂ * Q⁻¹) := by simp only [Matrix.mul_assoc] }
  refine ⟨ρU, ?_⟩
  ext g
  simp only [MonoidHom.mem_ker]
  constructor
  · intro hg
    have hmat : embedC (Q * (ρM g : Matrix (Fin r) (Fin r) ℝ) * Q⁻¹) = embedC 1 := by
      rw [map_one]
      exact congrArg Subtype.val hg
    have hreal : Q * (ρM g : Matrix (Fin r) (Fin r) ℝ) * Q⁻¹ = 1 := by
      ext i j
      exact Complex.ofReal_injective (congrFun (congrFun hmat i) j)
    have hreal' : (ρM g : Matrix (Fin r) (Fin r) ℝ) = 1 := by
      calc (ρM g : Matrix (Fin r) (Fin r) ℝ)
          = (Q⁻¹ * Q) * (ρM g : Matrix (Fin r) (Fin r) ℝ) * (Q⁻¹ * Q) := by
            rw [hQinvQ, Matrix.one_mul, Matrix.mul_one]
        _ = Q⁻¹ * (Q * (ρM g : Matrix (Fin r) (Fin r) ℝ) * Q⁻¹) * Q := by
            simp only [Matrix.mul_assoc]
        _ = Q⁻¹ * 1 * Q := by rw [hreal]
        _ = 1 := by rw [Matrix.mul_one, hQinvQ]
    exact Units.ext hreal'
  · intro hg
    refine Subtype.ext ?_
    change embedC (Q * (ρM g : Matrix (Fin r) (Fin r) ℝ) * Q⁻¹) = 1
    rw [hg, Units.val_one, Matrix.mul_one, hQQinv, map_one]

end WeylOrthogonalization

/-! ### 2. Frobenius Norm and Non-Spectral Commutator Cancellation on `U(r)` -/

section FrobeniusAndCommutator

/-- The Frobenius norm `‖A‖_F = √(∑_{i,j} ‖A i j‖^2)` of a complex `r × r` matrix. -/
noncomputable def frobNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin r, ∑ j : Fin r, ‖A i j‖ ^ 2)

@[simp]
theorem frobNorm_zero (r : ℕ) : frobNorm (0 : Matrix (Fin r) (Fin r) ℂ) = 0 := by
  simp [frobNorm]

theorem frobNorm_nonneg {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobNorm_sq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    (frobNorm A) ^ 2 = ∑ i : Fin r, ∑ j : Fin r, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem frobNorm_eq_zero_iff {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    frobNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin r, ∑ j : Fin r, ‖A i j‖ ^ 2 = 0 := by
      rw [← frobNorm_sq A, h]; norm_num
    ext i j
    have hi : ∑ j' : Fin r, ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl; exact frobNorm_zero r

theorem frobNorm_sq_eq_re_trace {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    (frobNorm A) ^ 2 = ((Aᴴ * A).trace).re := by
  rw [frobNorm_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hz : (star (A i j) * A i j).re = ‖A i j‖ ^ 2 := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact hz.symm

theorem frobNorm_conjTranspose {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    frobNorm (Aᴴ) = frobNorm A := by
  unfold frobNorm
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.conjTranspose_apply]

theorem frobNorm_neg {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : frobNorm (-A) = frobNorm A := by
  unfold frobNorm; congr 1; simp

theorem frobNorm_nsmul {r : ℕ} (n : ℕ) (A : Matrix (Fin r) (Fin r) ℂ) :
    frobNorm (n • A) = (n : ℝ) * frobNorm A := by
  unfold frobNorm
  have h : ∑ i : Fin r, ∑ j : Fin r, ‖(n • A) i j‖ ^ 2 =
      (n : ℝ) ^ 2 * ∑ i : Fin r, ∑ j : Fin r, ‖A i j‖ ^ 2 := by
    simp only [Matrix.smul_apply, nsmul_eq_mul, norm_mul, Complex.norm_natCast, mul_pow,
      ← Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)]

theorem frobNorm_unitary_mul {r : ℕ} (U : unitary (Matrix (Fin r) (Fin r) ℂ))
    (A : Matrix (Fin r) (Fin r) ℂ) :
    frobNorm ((U : Matrix (Fin r) (Fin r) ℂ) * A) = frobNorm A := by
  have hsq : (frobNorm ((U : Matrix (Fin r) (Fin r) ℂ) * A)) ^ 2 = (frobNorm A) ^ 2 := by
    rw [frobNorm_sq_eq_re_trace, frobNorm_sq_eq_re_trace]
    have hmat : ((U : Matrix (Fin r) (Fin r) ℂ) * A)ᴴ * ((U : Matrix (Fin r) (Fin r) ℂ) * A) =
        Aᴴ * A := by
      calc ((U : Matrix (Fin r) (Fin r) ℂ) * A)ᴴ * ((U : Matrix (Fin r) (Fin r) ℂ) * A)
          = Aᴴ * ((star (U : Matrix (Fin r) (Fin r) ℂ)) *
              (U : Matrix (Fin r) (Fin r) ℂ)) * A := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]; rfl
        _ = Aᴴ * 1 * A := by rw [Unitary.coe_star_mul_self]
        _ = Aᴴ * A := by rw [Matrix.mul_one]
    rw [hmat]
  nlinarith [frobNorm_nonneg ((U : Matrix (Fin r) (Fin r) ℂ) * A), frobNorm_nonneg A]

theorem frobNorm_mul_unitary {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (U : unitary (Matrix (Fin r) (Fin r) ℂ)) :
    frobNorm (A * (U : Matrix (Fin r) (Fin r) ℂ)) = frobNorm A := by
  rw [← frobNorm_conjTranspose, Matrix.conjTranspose_mul]
  have hUstar : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ =
      ((star U : unitary (Matrix (Fin r) (Fin r) ℂ)) : Matrix (Fin r) (Fin r) ℂ) := rfl
  rw [hUstar, frobNorm_unitary_mul, frobNorm_conjTranspose]

theorem frobNorm_add_le {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hnn : 0 ≤ frobNorm A + frobNorm B := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  have hsq : (frobNorm (A + B)) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq]
    have h1 : ∑ i : Fin r, ∑ j : Fin r, ‖(A + B) i j‖ ^ 2 ≤
        ∑ i : Fin r, ∑ j : Fin r,
          (‖A i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖) + ‖B i j‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have htri : ‖A i j + B i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le _ _
      have hsq' : ‖A i j + B i j‖ ^ 2 ≤ (‖A i j‖ + ‖B i j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      simpa only [Matrix.add_apply] using hsq'.trans (le_of_eq (by ring))
    have hcs :
        (∑ i : Fin r, ∑ j : Fin r, ‖A i j‖ * ‖B i j‖) ≤ frobNorm A * frobNorm B := by
      have hcs_sq : (∑ p : Fin r × Fin r, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 ≤
          (∑ p : Fin r × Fin r, ‖A p.1 p.2‖ ^ 2) *
            (∑ p : Fin r × Fin r, ‖B p.1 p.2‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin r × Fin r ↦ ‖A p.1 p.2‖) (fun p : Fin r × Fin r ↦ ‖B p.1 p.2‖)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← frobNorm_sq A, ← frobNorm_sq B, ← mul_pow] at hcs_sq
      exact le_of_sq_le_sq hcs_sq (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))
    have hexpand : ∑ i : Fin r, ∑ j : Fin r,
          (‖A i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖) + ‖B i j‖ ^ 2) =
        (frobNorm A) ^ 2 + 2 * (∑ i : Fin r, ∑ j : Fin r, ‖A i j‖ * ‖B i j‖) +
          (frobNorm B) ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, frobNorm_sq]
    rw [hexpand] at h1
    nlinarith
  nlinarith [frobNorm_nonneg (A + B)]

theorem frobNorm_sub_le {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]
  exact (frobNorm_add_le A (-B)).trans (by rw [frobNorm_neg])

theorem frobNorm_mul_le {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : (frobNorm (A * B)) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [frobNorm_sq, mul_pow, frobNorm_sq, frobNorm_sq]
    have hentry : ∀ i j : Fin r, ‖(A * B) i j‖ ^ 2 ≤
        (∑ k : Fin r, ‖A i k‖ ^ 2) * (∑ k : Fin r, ‖B k j‖ ^ 2) := by
      intro i j
      have h1 : ‖(A * B) i j‖ ≤ ∑ k : Fin r, ‖A i k‖ * ‖B k j‖ := by
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
      have h2 : ‖(A * B) i j‖ ^ 2 ≤ (∑ k : Fin r, ‖A i k‖ * ‖B k j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k ↦ ‖A i k‖) (fun k ↦ ‖B k j‖))
    calc ∑ i : Fin r, ∑ j : Fin r, ‖(A * B) i j‖ ^ 2
        ≤ ∑ i : Fin r, ∑ j : Fin r,
            (∑ k : Fin r, ‖A i k‖ ^ 2) * (∑ k : Fin r, ‖B k j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (∑ i : Fin r, ∑ k : Fin r, ‖A i k‖ ^ 2) *
            (∑ j : Fin r, ∑ k : Fin r, ‖B k j‖ ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : Fin r, ∑ k : Fin r, ‖A i k‖ ^ 2) *
            (∑ k : Fin r, ∑ j : Fin r, ‖B k j‖ ^ 2) := by
          congr 1; exact Finset.sum_comm
  nlinarith [frobNorm_nonneg (A * B), mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

theorem frobNorm_unitary_inv_sub_one {r : ℕ} (U : unitary (Matrix (Fin r) (Fin r) ℂ)) :
    frobNorm (((U⁻¹ : unitary (Matrix (Fin r) (Fin r) ℂ)) : Matrix (Fin r) (Fin r) ℂ) - 1) =
      frobNorm ((U : Matrix (Fin r) (Fin r) ℂ) - 1) := by
  have hinv : ((U⁻¹ : unitary (Matrix (Fin r) (Fin r) ℂ)) : Matrix (Fin r) (Fin r) ℂ) =
      (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := rfl
  rw [hinv, ← frobNorm_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]

theorem frobNorm_unitary_mul_sub_one {r : ℕ}
    (U V : unitary (Matrix (Fin r) (Fin r) ℂ)) :
    frobNorm (((U * V : unitary (Matrix (Fin r) (Fin r) ℂ)) : Matrix (Fin r) (Fin r) ℂ) - 1) ≤
      frobNorm ((U : Matrix (Fin r) (Fin r) ℂ) - 1) +
        frobNorm ((V : Matrix (Fin r) (Fin r) ℂ) - 1) := by
  have hdecomp : ((U : Matrix (Fin r) (Fin r) ℂ) * (V : Matrix (Fin r) (Fin r) ℂ)) - 1 =
      ((U : Matrix (Fin r) (Fin r) ℂ) - 1) * (V : Matrix (Fin r) (Fin r) ℂ) +
        ((V : Matrix (Fin r) (Fin r) ℂ) - 1) := by
    simp only [sub_mul, one_mul, sub_add_sub_cancel]
  change frobNorm (((U : Matrix (Fin r) (Fin r) ℂ) * (V : Matrix (Fin r) (Fin r) ℂ)) - 1) ≤ _
  rw [hdecomp]
  exact (frobNorm_add_le _ _).trans (by rw [frobNorm_mul_unitary])

theorem frobNorm_unitary_commutator_le {r : ℕ}
    (U V : unitary (Matrix (Fin r) (Fin r) ℂ)) :
    frobNorm (((U * V * U⁻¹ * V⁻¹ : unitary (Matrix (Fin r) (Fin r) ℂ)) :
        Matrix (Fin r) (Fin r) ℂ) - 1) ≤
      2 * frobNorm ((U : Matrix (Fin r) (Fin r) ℂ) - 1) *
        frobNorm ((V : Matrix (Fin r) (Fin r) ℂ) - 1) := by
  let A : Matrix (Fin r) (Fin r) ℂ := (U : Matrix (Fin r) (Fin r) ℂ) - 1
  let B : Matrix (Fin r) (Fin r) ℂ := (V : Matrix (Fin r) (Fin r) ℂ) - 1
  have h1 : (((U * V * U⁻¹ * V⁻¹ : unitary (Matrix (Fin r) (Fin r) ℂ)) :
        Matrix (Fin r) (Fin r) ℂ) - 1) *
        ((V * U : unitary (Matrix (Fin r) (Fin r) ℂ)) : Matrix (Fin r) (Fin r) ℂ) =
      A * B - B * A := by
    have hUV : ((U * V * U⁻¹ * V⁻¹ : unitary (Matrix (Fin r) (Fin r) ℂ)) :
        Matrix (Fin r) (Fin r) ℂ) *
        ((V * U : unitary (Matrix (Fin r) (Fin r) ℂ)) : Matrix (Fin r) (Fin r) ℂ) =
        ((U * V : unitary (Matrix (Fin r) (Fin r) ℂ)) : Matrix (Fin r) (Fin r) ℂ) := by
      have : (U * V * U⁻¹ * V⁻¹) * (V * U) = U * V := by group
      exact congrArg Subtype.val this
    rw [sub_mul, one_mul, hUV]
    dsimp only [A, B]
    simp only [Submonoid.coe_mul, sub_mul, mul_sub, one_mul, mul_one]
    abel
  calc frobNorm (((U * V * U⁻¹ * V⁻¹ : unitary (Matrix (Fin r) (Fin r) ℂ)) :
          Matrix (Fin r) (Fin r) ℂ) - 1)
      = frobNorm ((((U * V * U⁻¹ * V⁻¹ : unitary (Matrix (Fin r) (Fin r) ℂ)) :
          Matrix (Fin r) (Fin r) ℂ) - 1) *
          ((V * U : unitary (Matrix (Fin r) (Fin r) ℂ)) : Matrix (Fin r) (Fin r) ℂ)) :=
        (frobNorm_mul_unitary _ (V * U)).symm
    _ = frobNorm (A * B - B * A) := by rw [h1]
    _ ≤ frobNorm (A * B) + frobNorm (B * A) := frobNorm_sub_le _ _
    _ ≤ frobNorm A * frobNorm B + frobNorm B * frobNorm A :=
        add_le_add (frobNorm_mul_le A B) (frobNorm_mul_le B A)
    _ = 2 * frobNorm A * frobNorm B := by ring

/-- Non-spectral commutator-cancellation lemma in `U(r)`: if `V * U * V⁻¹ = U * W`, `W` commutes
with `V`, and `‖U - 1‖_F < 1 / 4`, then `W = 1`. -/
theorem unitary_commutator_eq_one_of_commute_of_frobNorm_lt {r : ℕ}
    (U V W : unitary (Matrix (Fin r) (Fin r) ℂ))
    (hconj : V * U * V⁻¹ = U * W) (hcomm : V * W = W * V)
    (hU : frobNorm ((U : Matrix (Fin r) (Fin r) ℂ) - 1) < 1 / 4) : W = 1 := by
  have hV_pow_comm : ∀ m : ℕ, V * W ^ m = W ^ m * V := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc]
  have hconj_pow : ∀ m : ℕ, V ^ m * U * (V ^ m)⁻¹ = U * W ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc V ^ (m + 1) * U * (V ^ (m + 1))⁻¹
          = V * (V ^ m * U * (V ^ m)⁻¹) * V⁻¹ := by
            rw [pow_succ', _root_.mul_inv_rev]; group
        _ = V * (U * W ^ m) * V⁻¹ := by rw [ih]
        _ = (V * U * V⁻¹) * (V * W ^ m * V⁻¹) := by group
        _ = (U * W) * W ^ m := by
            rw [hconj, hV_pow_comm m, mul_inv_cancel_right]
        _ = U * W ^ (m + 1) := by rw [pow_succ', mul_assoc]
  have hW_bd : ∀ m : ℕ,
      frobNorm (((W ^ m : unitary (Matrix (Fin r) (Fin r) ℂ)) : Matrix (Fin r) (Fin r) ℂ) - 1) <
        1 / 2 := by
    intro m
    let Um : Matrix (Fin r) (Fin r) ℂ := (U : Matrix (Fin r) (Fin r) ℂ)
    let Vm : Matrix (Fin r) (Fin r) ℂ := ((V ^ m : unitary (Matrix (Fin r) (Fin r) ℂ)) : _)
    let Vmi : Matrix (Fin r) (Fin r) ℂ := (((V ^ m)⁻¹ : unitary (Matrix (Fin r) (Fin r) ℂ)) : _)
    let Wm : Matrix (Fin r) (Fin r) ℂ := ((W ^ m : unitary (Matrix (Fin r) (Fin r) ℂ)) : _)
    have hmat : Um * (Wm - 1) = Vm * (Um - 1) * Vmi - (Um - 1) := by
      have heq : Vm * Um * Vmi = Um * Wm := congrArg Subtype.val (hconj_pow m)
      have hvv : Vm * Vmi = 1 := congrArg Subtype.val (mul_inv_cancel (V ^ m))
      rw [mul_sub, mul_one, mul_sub, mul_one, sub_mul, hvv, heq]
      abel
    have hnorm : frobNorm (Wm - 1) ≤ 2 * frobNorm (Um - 1) := by
      calc frobNorm (Wm - 1)
          = frobNorm (Um * (Wm - 1)) := (frobNorm_unitary_mul U _).symm
        _ ≤ frobNorm (Vm * (Um - 1) * Vmi) + frobNorm (Um - 1) := by
            rw [hmat]; exact frobNorm_sub_le _ _
        _ = 2 * frobNorm (Um - 1) := by
            rw [frobNorm_mul_unitary _ (V ^ m)⁻¹, frobNorm_unitary_mul (V ^ m) _]; ring
    linarith
  have hdouble : ∀ X : unitary (Matrix (Fin r) (Fin r) ℂ),
      frobNorm ((X : Matrix (Fin r) (Fin r) ℂ) - 1) ≤ 1 / 2 →
      (3 / 2 : ℝ) * frobNorm ((X : Matrix (Fin r) (Fin r) ℂ) - 1) ≤
        frobNorm (((X ^ 2 : unitary (Matrix (Fin r) (Fin r) ℂ)) :
          Matrix (Fin r) (Fin r) ℂ) - 1) := by
    intro X hX
    let D : Matrix (Fin r) (Fin r) ℂ := (X : Matrix (Fin r) (Fin r) ℂ) - 1
    let X2m : Matrix (Fin r) (Fin r) ℂ := ((X ^ 2 : unitary (Matrix (Fin r) (Fin r) ℂ)) : _)
    have hsq : (X2m - 1) - D * D = (2 : ℕ) • D := by
      have hX2 : X2m = (X : Matrix (Fin r) (Fin r) ℂ) * (X : Matrix (Fin r) (Fin r) ℂ) := by
        dsimp only [X2m]; rw [sq]; rfl
      rw [hX2]
      dsimp only [D]
      simp only [sub_mul, mul_sub, one_mul, mul_one, two_smul]
      abel
    have h1 : 2 * frobNorm D ≤ frobNorm (X2m - 1) + frobNorm (D * D) := by
      have h2 := frobNorm_sub_le (X2m - 1) (D * D)
      rw [hsq, frobNorm_nsmul 2 D] at h2
      simpa using h2
    have h2 : frobNorm (D * D) ≤ (1 / 2) * frobNorm D :=
      (frobNorm_mul_le D D).trans (mul_le_mul_of_nonneg_right hX (frobNorm_nonneg D))
    linarith
  have hgrow : ∀ k : ℕ,
      (3 / 2 : ℝ) ^ k * frobNorm ((W : Matrix (Fin r) (Fin r) ℂ) - 1) ≤
        frobNorm (((W ^ (2 ^ k) : unitary (Matrix (Fin r) (Fin r) ℂ)) :
          Matrix (Fin r) (Fin r) ℂ) - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : W ^ (2 ^ (k + 1)) = (W ^ (2 ^ k)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      rw [hpow, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans
        (hdouble (W ^ (2 ^ k)) (hW_bd (2 ^ k)).le)
  have hW0 : frobNorm ((W : Matrix (Fin r) (Fin r) ℂ) - 1) = 0 := by
    by_contra hne
    have hpos : 0 < frobNorm ((W : Matrix (Fin r) (Fin r) ℂ) - 1) :=
      lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm hne)
    obtain ⟨k, hk⟩ :=
      exists_nat_gt ((1 : ℝ) / frobNorm ((W : Matrix (Fin r) (Fin r) ℂ) - 1))
    have hbern : (1 : ℝ) + (k : ℝ) * (1 / 2) ≤ (3 / 2 : ℝ) ^ k := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) k
      rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
      exact h
    have hlt1 : (1 / 2 : ℝ) <
        (3 / 2 : ℝ) ^ k * frobNorm ((W : Matrix (Fin r) (Fin r) ℂ) - 1) := by
      have h1 : (1 / 2 : ℝ) <
          (k : ℝ) * (1 / 2) * frobNorm ((W : Matrix (Fin r) (Fin r) ℂ) - 1) := by
        have hmul := mul_lt_mul_of_pos_right hk hpos
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        linarith
      nlinarith
    linarith [hgrow k, hW_bd (2 ^ k)]
  exact Subtype.ext (sub_eq_zero.mp ((frobNorm_eq_zero_iff _).mp hW0))

end FrobeniusAndCommutator

end SimpleGraph
