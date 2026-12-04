module

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations

import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonJordanHelper
import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonL2Helper
import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonMatrixHelper
import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonMicrostateHelper
import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonSpectralHelper
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tsirelson's Problem Implies Connes's Embedding Problem

This module proves that a positive answer to Tsirelson's problem ($C_{qa} = C_{qc}$) implies
Connes's embedding problem for every concrete separable tracial von Neumann algebra `(M, τ)`.

## Main declarations

* `VonNeumannAlgebra.connesEmbeddingProblem_of_tsirelsonProblem`: deduces
  `VonNeumannAlgebra.ConnesEmbeddingProblem` from `CStarAlgebra.TsirelsonProblem` via Jordan
  sign-split microstates, block transposition, and spectral norm cutoffs.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix BigOperators
open TauCeti

namespace VonNeumannAlgebra

section BasisAndSlack

/-! ### Section 1: Self-Adjoint Slack Elements and Finite-Dimensional Self-Adjoint Basis -/

private lemma exists_slack_selfAdjoint {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (x : A) :
    ∃ s : A, IsSelfAdjoint s ∧ star x * x + s * s = ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : A) := by
  have hle : star x * x ≤ algebraMap ℝ A (‖x‖ ^ 2) := CStarAlgebra.star_mul_le_algebraMap_norm_sq x
  have hnn : (0 : A) ≤ algebraMap ℝ A (‖x‖ ^ 2) - star x * x := sub_nonneg.mpr hle
  refine ⟨CFC.sqrt (algebraMap ℝ A (‖x‖ ^ 2) - star x * x),
    (CFC.sqrt_nonneg _).isSelfAdjoint, ?_⟩
  rw [CFC.sqrt_mul_sqrt_self _ hnn, add_sub_cancel, Algebra.algebraMap_eq_smul_one,
    Complex.coe_smul]

private lemma linearIndependent_complex_of_real_sa {A : Type*} [CStarAlgebra A]
    {ι : Type*} {b : ι → A} (hsa : ∀ i, IsSelfAdjoint (b i)) (hli : LinearIndependent ℝ b) :
    LinearIndependent ℂ b := by
  rw [linearIndependent_iff'] at hli ⊢
  intro s c hsum i hi
  have hstar : ∑ j ∈ s, star (c j) • b j = 0 := by
    have := congrArg star hsum
    rw [star_zero, star_sum] at this
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans this
    rw [star_smul, (hsa j).star_eq]
  have hre : ∑ j ∈ s, (c j).re • b j = 0 := by
    have hadd : ∑ j ∈ s, (c j + star (c j)) • b j = 0 := by
      simp_rw [add_smul, Finset.sum_add_distrib, hsum, hstar, add_zero]
    have h2 : ∑ j ∈ s, ((2 : ℝ) • (c j).re) • b j = 0 := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hadd
      rw [show (2 : ℝ) • (c j).re = (2 * (c j).re : ℝ) by rfl, ← Complex.coe_smul]
      congr 1; apply Complex.ext <;> simp; ring
    have h2' : (2 : ℝ) • ∑ j ∈ s, (c j).re • b j = 0 := by
      rw [Finset.smul_sum]; exact (Finset.sum_congr rfl fun j _ ↦ (smul_assoc _ _ _).symm).trans h2
    exact (smul_eq_zero.mp h2').resolve_left (by norm_num)
  have him : ∑ j ∈ s, (c j).im • b j = 0 := by
    have hsub : ∑ j ∈ s, (c j - star (c j)) • b j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, hstar, sub_zero]
    have h2i : (2 * Complex.I) • ∑ j ∈ s, (c j).im • b j = 0 := by
      rw [Finset.smul_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsub
      rw [← Complex.coe_smul, smul_smul]; congr 1; apply Complex.ext <;> simp; ring
    exact (smul_eq_zero.mp h2i).resolve_left (by simp [Complex.I_ne_zero])
  exact Complex.ext (hli s (fun j ↦ (c j).re) hre i hi) (hli s (fun j ↦ (c j).im) him i hi)

private lemma exists_selfAdjoint_basis_of_finset {A : Type*} [CStarAlgebra A]
    (h10 : (1 : A) ≠ 0) (F_all : Finset A) :
    ∃ (d : ℕ) (hd : 1 ≤ d) (b : Fin d → A) (W : Submodule ℂ A),
      b ⟨0, hd⟩ = 1 ∧
      (∀ j, IsSelfAdjoint (b j)) ∧
      LinearIndependent ℂ b ∧
      W = Submodule.span ℂ (Set.range b) ∧
      (1 : A) ∈ W ∧
      (∀ z ∈ F_all, z ∈ W) ∧
      (∀ z ∈ W, star z ∈ W) := by
  classical
  let rePart : A → A := fun z ↦ ((1 / 2 : ℝ) : ℂ) • (z + star z)
  let imPart : A → A := fun z ↦ ((-Complex.I / 2 : ℂ)) • (z - star z)
  have hre_sa (z : A) : IsSelfAdjoint (rePart z) := by
    rw [IsSelfAdjoint]; dsimp [rePart]
    rw [star_smul, star_add, star_star, add_comm]; simp
  have him_sa (z : A) : IsSelfAdjoint (imPart z) := by
    rw [IsSelfAdjoint]; dsimp [imPart]
    rw [star_smul, star_sub, star_star, ← neg_sub, smul_neg]
    simp [neg_div]
  have hdecomp (z : A) : z = rePart z + Complex.I • imPart z := by
    dsimp [rePart, imPart]
    have hc1 : Complex.I * (-Complex.I / 2) = ((1 / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; norm_num
    rw [smul_smul, hc1, ← Complex.coe_smul, ← smul_add,
      show (z + star z) + (z - star z) = (2 : ℂ) • z by rw [two_smul]; abel, smul_smul]
    norm_num
  let S_sa : Finset A := insert 1 (F_all.image rePart ∪ F_all.image imPart)
  have hS_sa (a : A) (ha : a ∈ S_sa) : IsSelfAdjoint a := by
    simp only [S_sa, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ha
    rcases ha with rfl | ⟨z, _, rfl⟩ | ⟨z, _, rfl⟩
    · exact IsSelfAdjoint.one A
    · exact hre_sa z
    · exact him_sa z
  let W_R : Submodule ℝ A := Submodule.span ℝ (S_sa : Set A)
  have hWR_sa (a : A) (ha : a ∈ W_R) : IsSelfAdjoint a := by
    refine Submodule.span_induction (p := fun x _ ↦ IsSelfAdjoint x)
      (fun x hx ↦ hS_sa x hx) (IsSelfAdjoint.zero A)
      (fun _ _ _ _ hx hy ↦ hx.add hy)
      (fun r x _ hx ↦ by
        rw [IsSelfAdjoint, ← Complex.coe_smul, star_smul, hx.star_eq]; simp) ha
  have h1_mem : (1 : A) ∈ W_R := Submodule.subset_span (by simp [S_sa])
  have _ : Module.Finite ℝ W_R := Module.Finite.span_of_finite ℝ (Finset.finite_toSet S_sa)
  let v0 : W_R := ⟨1, h1_mem⟩
  have hv0 : v0 ≠ 0 := fun h ↦ h10 (congrArg Subtype.val h)
  let L : Submodule ℝ W_R := Submodule.span ℝ ({v0} : Set W_R)
  obtain ⟨K, hLK⟩ := Submodule.exists_isCompl L
  let eK := Module.finBasis ℝ K
  let m : ℕ := Module.finrank ℝ K
  let d : ℕ := m + 1
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le m)
  let b : Fin d → A := Fin.cons 1 (fun i : Fin m ↦ ((eK i : W_R) : A))
  have hb0 : b ⟨0, hd⟩ = 1 := rfl
  have hb_sa (j : Fin d) : IsSelfAdjoint (b j) :=
    Fin.cases (IsSelfAdjoint.one A) (fun i ↦ hWR_sa _ (eK i).1.2) j
  have hli_R : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]; intro c hsum
    rw [Fin.sum_univ_succ] at hsum
    have hsum_WR : c 0 • v0 + ∑ i : Fin m, c i.succ • (eK i : W_R) = 0 := by
      apply Subtype.ext; simpa [b, v0, Submodule.coe_sum] using hsum
    have hc0_in : c 0 • v0 ∈ L ⊓ K := by
      refine ⟨Submodule.smul_mem L _ (Submodule.subset_span (Set.mem_singleton v0)), ?_⟩
      rw [eq_neg_of_add_eq_zero_left hsum_WR]
      exact Submodule.neg_mem K (Submodule.sum_mem K fun i _ ↦ Submodule.smul_mem K _ (eK i).2)
    rw [hLK.inf_eq_bot, Submodule.mem_bot] at hc0_in
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc0_in).resolve_right hv0
    have hK0 : ∑ i : Fin m, c i.succ • eK i = 0 := by apply Subtype.ext; simpa [hc0] using hsum_WR
    exact Fin.cases hc0 (fun i ↦ Fintype.linearIndependent_iff.mp eK.linearIndependent
      (fun i ↦ c i.succ) hK0 i)
  have hli_C : LinearIndependent ℂ b := linearIndependent_complex_of_real_sa hb_sa hli_R
  let W : Submodule ℂ A := Submodule.span ℂ (Set.range b)
  have hWR_sub_W (a : A) (ha : a ∈ W_R) : a ∈ W := by
    have hmem : (⟨a, ha⟩ : W_R) ∈ L ⊔ K := by rw [hLK.sup_eq_top]; trivial
    obtain ⟨l, hl, k, hk, hlk⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hl
    have hk_eq : (⟨k, hk⟩ : K) = ∑ i : Fin m, (eK.repr ⟨k, hk⟩ i) • eK i :=
      (eK.sum_repr ⟨k, hk⟩).symm
    have ha_eq : a = (r : ℂ) • b 0 + ∑ i : Fin m, ((eK.repr ⟨k, hk⟩ i : ℝ) : ℂ) • b i.succ := by
      have hval : (l : A) + (k : A) = a := congrArg Subtype.val hlk
      have hk_val : (k : A) = ∑ i : Fin m, (eK.repr ⟨k, hk⟩ i) • ((eK i : W_R) : A) := by
        have h1 : k = ∑ i : Fin m, (eK.repr ⟨k, hk⟩ i) • (eK i : W_R) := by
          have := congrArg (fun x : K ↦ (x : W_R)) hk_eq
          simpa only [Submodule.coe_sum, SetLike.val_smul] using this
        have := congrArg (fun x : W_R ↦ (x : A)) h1
        simpa only [Submodule.coe_sum, SetLike.val_smul] using this
      rw [← hval, ← hr, hk_val]; simp [b, v0, Complex.coe_smul]
    rw [ha_eq]
    exact Submodule.add_mem W (Submodule.smul_mem W _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨i.succ, rfl⟩))
  have hF_sub_W (z : A) (hz : z ∈ F_all) : z ∈ W := by
    rw [hdecomp z]
    exact Submodule.add_mem W
      (hWR_sub_W _ (Submodule.subset_span
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)))))
      (Submodule.smul_mem W _ (hWR_sub_W _ (Submodule.subset_span
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))))))
  have hstar_W (z : A) (hz : z ∈ W) : star z ∈ W :=
    Submodule.span_induction (p := fun x _ ↦ star x ∈ W)
      (fun x hx ↦ by
        obtain ⟨j, rfl⟩ := hx; rw [(hb_sa j).star_eq]; exact Submodule.subset_span ⟨j, rfl⟩)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [star_add]; exact Submodule.add_mem W hx hy)
      (fun c x _ hx ↦ by rw [star_smul]; exact Submodule.smul_mem W _ hx) hz
  exact ⟨d, hd, b, W, hb0, hb_sa, hli_C, rfl, hWR_sub_W 1 h1_mem, hF_sub_W, hstar_W⟩

private lemma exists_linear_ext_on_basis {A : Type*} [CStarAlgebra A] {d K : ℕ}
    {b : Fin d → A} (hb_sa : ∀ j, IsSelfAdjoint (b j))
    (hli : LinearIndependent ℂ b)
    (Y : Fin d → Matrix (Fin K) (Fin K) ℂ) (hYh : ∀ j, (Y j).IsHermitian) :
    let W : Submodule ℂ A := Submodule.span ℂ (Set.range b)
    ∃ φ : A →ₗ[ℂ] Matrix (Fin K) (Fin K) ℂ,
      (∀ j, φ (b j) = Y j) ∧
      (∀ z ∈ W, φ (star z) = (φ z)ᴴ) ∧
      (∀ z ∈ W, ∃ c : Fin d → ℂ, z = ∑ j : Fin d, c j • b j ∧
        φ z = ∑ j : Fin d, c j • Y j) := by
  classical
  intro W
  let eW : Module.Basis (Fin d) ℂ W := Module.Basis.span hli
  have heW (j : Fin d) : (eW j : A) = b j := by
    dsimp [eW]; exact congrArg Subtype.val (Module.Basis.span_apply hli j)
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let φ : A →ₗ[ℂ] Matrix (Fin K) (Fin K) ℂ :=
    (eW.constr ℂ Y).comp (W.projectionOnto W' hcompl)
  have hφW (w : W) : φ w = eW.constr ℂ Y w := by
    change (eW.constr ℂ Y) ((W.projectionOnto W' hcompl) (w : A)) = eW.constr ℂ Y w
    rw [Submodule.projectionOnto_apply_left]
  have hφb (j : Fin d) : φ (b j) = Y j := by
    have hmem : b j ∈ W := Submodule.subset_span ⟨j, rfl⟩
    change φ (⟨b j, hmem⟩ : W) = Y j
    rw [hφW, show (⟨b j, hmem⟩ : W) = eW j from Subtype.ext (heW j).symm, Module.Basis.constr_basis]
  have hcoord (z : A) (hz : z ∈ W) :
      ∃ c : Fin d → ℂ, z = ∑ j : Fin d, c j • b j ∧ φ z = ∑ j : Fin d, c j • Y j := by
    let c : Fin d → ℂ := fun j ↦ eW.repr ⟨z, hz⟩ j
    have hz_eq : z = ∑ j : Fin d, c j • b j := by
      have h1 := congrArg (fun x : W ↦ (x : A)) (eW.sum_repr ⟨z, hz⟩).symm
      simpa only [c, heW, Submodule.coe_sum, SetLike.val_smul] using h1
    refine ⟨c, hz_eq, ?_⟩
    conv_lhs => rw [hz_eq]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hφb]
  have hstar (z : A) (hz : z ∈ W) : φ (star z) = (φ z)ᴴ := by
    obtain ⟨c, hz_eq, hφz⟩ := hcoord z hz
    have hsz : star z = ∑ j : Fin d, star (c j) • b j := by
      conv_lhs => rw [hz_eq]
      rw [star_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [star_smul, (hb_sa j).star_eq]
    rw [hsz, map_sum, hφz, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, hφb, Matrix.conjTranspose_smul, (hYh j).eq]
  exact ⟨φ, hφb, hstar, hcoord⟩

end BasisAndSlack

section SignSplitAndCutoff

/-! ### Section 2: Sign-Splitting, Block-Transpose, and Spectral Norm Cutoff -/

private def ofMatrixLinearMap (K : ℕ) :
    Matrix (Fin K) (Fin K) ℂ →ₗ[ℂ] CStarMatrix (Fin K) (Fin K) ℂ where
  toFun := CStarMatrix.ofMatrix
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ofMatrix_sub_norm_le {K : ℕ} (X Y : Matrix (Fin K) (Fin K) ℂ) :
    ‖CStarMatrix.ofMatrix (X - Y)‖ ≤ ‖CStarMatrix.ofMatrix X‖ + ‖CStarMatrix.ofMatrix Y‖ :=
  norm_sub_le (CStarMatrix.ofMatrix X) (CStarMatrix.ofMatrix Y)

private lemma ofMatrix_smul_norm {K : ℕ} (c : ℂ) (X : Matrix (Fin K) (Fin K) ℂ) :
    ‖CStarMatrix.ofMatrix (c • X)‖ = ‖c‖ * ‖CStarMatrix.ofMatrix X‖ :=
  norm_smul c (CStarMatrix.ofMatrix X)

private lemma ofMatrix_sum_norm_le {K : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Matrix (Fin K) (Fin K) ℂ) :
    ‖CStarMatrix.ofMatrix (∑ i ∈ S, f i)‖ ≤ ∑ i ∈ S, ‖CStarMatrix.ofMatrix (f i)‖ := by
  have h : CStarMatrix.ofMatrix (∑ i ∈ S, f i) = ∑ i ∈ S, CStarMatrix.ofMatrix (f i) :=
    map_sum (ofMatrixLinearMap K) f S
  rw [h]; exact norm_sum_le S _

private lemma trL2_le_opNorm {K : ℕ} (hK : 1 ≤ K) (A : Matrix (Fin K) (Fin K) ℂ) :
    trL2 A ≤ ‖CStarMatrix.ofMatrix A‖ := by
  have h1 : frobNormSq (1 : Matrix (Fin K) (Fin K) ℂ) = (K : ℝ) := by
    rw [← frobNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have htr1 : trL2 (1 : Matrix (Fin K) (Fin K) ℂ) = 1 := by
    rw [trL2_def, h1, div_self (Nat.cast_pos.mpr hK).ne', Real.sqrt_one]
  simpa [Matrix.mul_one, htr1] using trL2_mul_left_le hK A 1

private lemma complex_lin_rel_bound {A : Type*} [CStarAlgebra A] {d K₀ : ℕ}
    (hK₀ : 1 ≤ K₀) (hd : 1 ≤ d) {b : Fin d → A} {cp cm : Fin d → Fin d → A}
    (hb_sa : ∀ j, IsSelfAdjoint (b j))
    (hcp_sa : ∀ j k, IsSelfAdjoint (cp j k)) (hcm_sa : ∀ j k, IsSelfAdjoint (cm j k))
    {B : Fin d → Matrix (Fin K₀) (Fin K₀) ℂ}
    {Cp Cm : Fin d → Fin d → Matrix (Fin K₀) (Fin K₀) ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hreal : ∀ (cb : Fin d → ℝ) (cpw cmw : Fin d → Fin d → ℝ),
      (∑ j : Fin d, (cb j : ℂ) • b j + ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • cp j k +
        ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • cm j k = 0) →
      trL2 (∑ j : Fin d, (cb j : ℂ) • B j + ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • Cp j k +
        ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • Cm j k) ≤
        (3 * (∑ j : Fin d, |cb j| + ∑ j : Fin d, ∑ k : Fin d, |cpw j k| +
          ∑ j : Fin d, ∑ k : Fin d, |cmw j k|) + 12 * |cb ⟨0, hd⟩|) * s)
    (cb : Fin d → ℂ) (cpw cmw : Fin d → Fin d → ℂ)
    (hzero : ∑ j : Fin d, cb j • b j + ∑ j : Fin d, ∑ k : Fin d, cpw j k • cp j k +
      ∑ j : Fin d, ∑ k : Fin d, cmw j k • cm j k = 0) :
    trL2 (∑ j : Fin d, cb j • B j + ∑ j : Fin d, ∑ k : Fin d, cpw j k • Cp j k +
      ∑ j : Fin d, ∑ k : Fin d, cmw j k • Cm j k) ≤
      30 * (∑ j : Fin d, ‖cb j‖ + ∑ j : Fin d, ∑ k : Fin d, ‖cpw j k‖ +
        ∑ j : Fin d, ∑ k : Fin d, ‖cmw j k‖) * s := by
  have hstar : ∑ j : Fin d, star (cb j) • b j +
      ∑ j : Fin d, ∑ k : Fin d, star (cpw j k) • cp j k +
      ∑ j : Fin d, ∑ k : Fin d, star (cmw j k) • cm j k = 0 := by
    have h := congrArg star hzero
    simp only [star_zero, star_add, star_sum, star_smul] at h
    simpa only [(hb_sa _).star_eq, (hcp_sa _ _).star_eq, (hcm_sa _ _).star_eq] using h
  have hre_zero : ∑ j : Fin d, ((cb j).re : ℂ) • b j +
      ∑ j : Fin d, ∑ k : Fin d, ((cpw j k).re : ℂ) • cp j k +
      ∑ j : Fin d, ∑ k : Fin d, ((cmw j k).re : ℂ) • cm j k = 0 := by
    have hadd : (∑ j : Fin d, (cb j + star (cb j)) • b j) +
        (∑ j : Fin d, ∑ k : Fin d, (cpw j k + star (cpw j k)) • cp j k) +
        (∑ j : Fin d, ∑ k : Fin d, (cmw j k + star (cmw j k)) • cm j k) = 0 := by
      simp_rw [add_smul, Finset.sum_add_distrib]
      have h1 := congrArg₂ (· + ·) hzero hstar
      rw [add_zero] at h1; rw [← h1]; abel
    have h2 : (2 : ℂ) • (∑ j : Fin d, ((cb j).re : ℂ) • b j +
        ∑ j : Fin d, ∑ k : Fin d, ((cpw j k).re : ℂ) • cp j k +
        ∑ j : Fin d, ∑ k : Fin d, ((cmw j k).re : ℂ) • cm j k) = 0 := by
      have hc (z : ℂ) : (2 : ℂ) * (z.re : ℂ) = z + star z := by apply Complex.ext <;> simp; ring
      simp only [smul_add, Finset.smul_sum, smul_smul, hc]; exact hadd
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have him_zero : ∑ j : Fin d, ((cb j).im : ℂ) • b j +
      ∑ j : Fin d, ∑ k : Fin d, ((cpw j k).im : ℂ) • cp j k +
      ∑ j : Fin d, ∑ k : Fin d, ((cmw j k).im : ℂ) • cm j k = 0 := by
    have hsub : (∑ j : Fin d, (cb j - star (cb j)) • b j) +
        (∑ j : Fin d, ∑ k : Fin d, (cpw j k - star (cpw j k)) • cp j k) +
        (∑ j : Fin d, ∑ k : Fin d, (cmw j k - star (cmw j k)) • cm j k) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      have h1 := congrArg₂ (· - ·) hzero hstar
      rw [sub_zero] at h1; rw [← h1]; abel
    have h2i : (2 * Complex.I) • (∑ j : Fin d, ((cb j).im : ℂ) • b j +
        ∑ j : Fin d, ∑ k : Fin d, ((cpw j k).im : ℂ) • cp j k +
        ∑ j : Fin d, ∑ k : Fin d, ((cmw j k).im : ℂ) • cm j k) = 0 := by
      have hc (z : ℂ) : (2 * Complex.I) * (z.im : ℂ) = z - star z := by
        apply Complex.ext <;> simp; ring
      simp only [smul_add, Finset.smul_sum, smul_smul, hc]; exact hsub
    exact (smul_eq_zero.mp h2i).resolve_left (by simp [Complex.I_ne_zero])
  have hsplit : ∑ j : Fin d, cb j • B j + ∑ j : Fin d, ∑ k : Fin d, cpw j k • Cp j k +
      ∑ j : Fin d, ∑ k : Fin d, cmw j k • Cm j k =
      (∑ j : Fin d, ((cb j).re : ℂ) • B j +
        ∑ j : Fin d, ∑ k : Fin d, ((cpw j k).re : ℂ) • Cp j k +
        ∑ j : Fin d, ∑ k : Fin d, ((cmw j k).re : ℂ) • Cm j k) +
      Complex.I • (∑ j : Fin d, ((cb j).im : ℂ) • B j +
        ∑ j : Fin d, ∑ k : Fin d, ((cpw j k).im : ℂ) • Cp j k +
        ∑ j : Fin d, ∑ k : Fin d, ((cmw j k).im : ℂ) • Cm j k) := by
    have hz (z : ℂ) : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp
    simp only [smul_add, Finset.smul_sum, smul_smul]
    conv_lhs =>
      arg 1; arg 1; arg 2; ext j; rw [hz (cb j), add_smul]
    conv_lhs =>
      arg 1; arg 2; arg 2; ext j; arg 2; ext k; rw [hz (cpw j k), add_smul]
    conv_lhs =>
      arg 2; arg 2; ext j; arg 2; ext k; rw [hz (cmw j k), add_smul]
    simp only [Finset.sum_add_distrib]; abel
  have hbd_re := hreal (fun j ↦ (cb j).re) (fun j k ↦ (cpw j k).re) (fun j k ↦ (cmw j k).re)
    hre_zero
  have hbd_im := hreal (fun j ↦ (cb j).im) (fun j k ↦ (cpw j k).im) (fun j k ↦ (cmw j k).im)
    him_zero
  have hpart_le (g : ℂ → ℝ) (hg : ∀ z, |g z| ≤ ‖z‖) :
      3 * (∑ j : Fin d, |g (cb j)| + ∑ j : Fin d, ∑ k : Fin d, |g (cpw j k)| +
        ∑ j : Fin d, ∑ k : Fin d, |g (cmw j k)|) + 12 * |g (cb ⟨0, hd⟩)| ≤
      15 * (∑ j : Fin d, ‖cb j‖ + ∑ j : Fin d, ∑ k : Fin d, ‖cpw j k‖ +
        ∑ j : Fin d, ∑ k : Fin d, ‖cmw j k‖) := by
    have h1 : ∑ j : Fin d, |g (cb j)| ≤ ∑ j : Fin d, ‖cb j‖ :=
      Finset.sum_le_sum fun j _ ↦ hg _
    have h2 : ∑ j : Fin d, ∑ k : Fin d, |g (cpw j k)| ≤ ∑ j : Fin d, ∑ k : Fin d, ‖cpw j k‖ :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hg _
    have h3 : ∑ j : Fin d, ∑ k : Fin d, |g (cmw j k)| ≤ ∑ j : Fin d, ∑ k : Fin d, ‖cmw j k‖ :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hg _
    have h0 : |g (cb ⟨0, hd⟩)| ≤ ∑ j : Fin d, ‖cb j‖ :=
      (hg _).trans (Finset.single_le_sum (f := fun j : Fin d ↦ ‖cb j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _))
    have hnn2 : 0 ≤ ∑ j : Fin d, ∑ k : Fin d, ‖cpw j k‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hnn3 : 0 ≤ ∑ j : Fin d, ∑ k : Fin d, ‖cmw j k‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  rw [hsplit]
  refine (trL2_add_le hK₀ _ _).trans ?_
  rw [trL2_smul, Complex.norm_I, one_mul]
  have h1 := hbd_re.trans (mul_le_mul_of_nonneg_right (hpart_le Complex.re Complex.abs_re_le_norm)
    hs)
  have h2 := hbd_im.trans (mul_le_mul_of_nonneg_right (hpart_le Complex.im Complex.abs_im_le_norm)
    hs)
  linarith

private lemma sign_split_flip_bounds {K₀ d : ℕ} (hK₀ : 1 ≤ K₀) (hd : 1 ≤ d)
    {B : Fin d → Matrix (Fin K₀) (Fin K₀) ℂ}
    {Cp Cm : Fin d → Fin d → Matrix (Fin K₀) (Fin K₀) ℂ}
    {J : Matrix (Fin K₀) (Fin K₀) ℂ} {R_b s : ℝ} (hR_ge1 : 1 ≤ R_b) (hs : 0 ≤ s)
    (hB0 : B ⟨0, hd⟩ = 1) (hBh : ∀ j, (B j).IsHermitian)
    (hB_n : ∀ j, ‖CStarMatrix.ofMatrix (B j)‖ ≤ R_b)
    (hJh : J.IsHermitian) (hJ2 : trL2 (J * J - 1) ≤ 400 * s)
    (hJB : ∀ j, trL2 (J * B j - B j * J) ≤ 1000 * R_b ^ 2 * s)
    (hCp : ∀ j k, trL2 ((2 : ℂ) • Cp j k - (B j * B k + B k * B j)) ≤ 400 * R_b ^ 2 * s)
    (hCm : ∀ j k, trL2 ((2 : ℂ) • Cm j k - ((-Complex.I) • (J * (B j * B k - B k * B j)))) ≤
      3200 * R_b ^ 3 * s) :
    ∃ flip : Matrix (Fin K₀) (Fin K₀) ℂ →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ,
      flip (B ⟨0, hd⟩) = 1 ∧
      (∀ j, (flip (B j)).IsHermitian) ∧
      (∀ X, (flip X).trace = X.trace) ∧
      (∀ X, ‖CStarMatrix.ofMatrix (flip X)‖ ≤ ‖CStarMatrix.ofMatrix X‖) ∧
      (∀ X, trL2 (flip X) ≤ 2 * trL2 X) ∧
      (∀ j k, trL2 (flip (Cp j k + Complex.I • Cm j k) - flip (B j) * flip (B k)) ≤
        6200 * R_b ^ 3 * s) := by
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀
  obtain ⟨Pp, Pm, flip, hPph, hPmh, hPp2, hPm2, hPsum, hPpPm, hPmPp, hflip1, hflip_star,
    hflip_tr, hflip_norm, hfrob_J, hflip_prod⟩ := spectral_sign_split_transpose hJh
  have hPp_n : ‖CStarMatrix.ofMatrix Pp‖ ≤ 1 := cstarMatrix_norm_le_one_of_proj hPph hPp2
  have hPm_n : ‖CStarMatrix.ofMatrix Pm‖ ≤ 1 := cstarMatrix_norm_le_one_of_proj hPmh hPm2
  have hJ_diff : trL2 (J - (Pp - Pm)) ≤ 400 * s := by
    have h1 : trL2 (J - (Pp - Pm)) ≤ trL2 (J * J - 1) := by
      rw [trL2_def, trL2_def]; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hfrob_J
        hK₀_pos.le)
    exact h1.trans hJ2
  have hR2 : R_b ≤ R_b ^ 2 := by nlinarith
  have hR23 : R_b ^ 2 ≤ R_b ^ 3 := by nlinarith
  have htrL2_flip (X : Matrix (Fin K₀) (Fin K₀) ℂ) : trL2 (flip X) ≤ 2 * trL2 X := by
    have h0 := hflip_prod 0 0 X
    simp only [map_zero, zero_mul, sub_zero, Matrix.mul_zero] at h0
    have hpp : trL2 (Pp * X * Pp) ≤ trL2 X := by
      have h1 : trL2 (Pp * X) ≤ trL2 X := by
        simpa using trL2_mul_left_bound hK₀ hPp_n (le_refl (trL2 X))
      simpa using trL2_mul_right_bound hK₀ h1 hPp_n
    have hpm : trL2 (Pm * X * Pm) ≤ trL2 X := by
      have h1 : trL2 (Pm * X) ≤ trL2 X := by
        simpa using trL2_mul_left_bound hK₀ hPm_n (le_refl (trL2 X))
      simpa using trL2_mul_right_bound hK₀ h1 hPm_n
    have hsq : frobNormSq (flip X) / (K₀ : ℝ) ≤ (2 * trL2 X) ^ 2 := by
      rw [h0, add_div]
      have h1 : frobNormSq (Pp * X * Pp) / (K₀ : ℝ) ≤ (trL2 X) ^ 2 := by
        rw [← Real.sq_sqrt (div_nonneg (frobNormSq_nonneg _) hK₀_pos.le), ← trL2_def]
        exact pow_le_pow_left₀ (trL2_nonneg _) hpp 2
      have h2 : frobNormSq (Pm * X * Pm) / (K₀ : ℝ) ≤ (trL2 X) ^ 2 := by
        rw [← Real.sq_sqrt (div_nonneg (frobNormSq_nonneg _) hK₀_pos.le), ← trL2_def]
        exact pow_le_pow_left₀ (trL2_nonneg _) hpm 2
      nlinarith [sq_nonneg (trL2 X)]
    rw [trL2_def]
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by linarith [trL2_nonneg X])])
  have hPp_comm (j : Fin d) : trL2 (Pp * B j - B j * Pp) ≤ 900 * R_b ^ 2 * s := by
    have h2 : (2 : ℂ) • (Pp * B j - B j * Pp) =
        -((J - (Pp - Pm)) * B j) + (J * B j - B j * J) + B j * (J - (Pp - Pm)) := by
      have h2Pp : (2 : ℂ) • Pp = 1 + (Pp - Pm) := by
        rw [← hPsum, two_smul]; abel
      rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, h2Pp]
      noncomm_ring
    have hbd : trL2 ((2 : ℂ) • (Pp * B j - B j * Pp)) ≤ 1800 * R_b ^ 2 * s := by
      rw [h2]
      have ha : trL2 (-((J - (Pp - Pm)) * B j)) ≤ 400 * R_b * s := by
        rw [trL2_neg]; have := trL2_mul_right_bound hK₀ hJ_diff (hB_n j); linarith
      have hb : trL2 (B j * (J - (Pp - Pm))) ≤ 400 * R_b * s := by
        have := trL2_mul_left_bound hK₀ (hB_n j) hJ_diff; linarith
      have htri1 := trL2_add_le hK₀ (-((J - (Pp - Pm)) * B j) + (J * B j - B j * J))
        (B j * (J - (Pp - Pm)))
      have htri2 := trL2_add_le hK₀ (-((J - (Pp - Pm)) * B j)) (J * B j - B j * J)
      nlinarith [htri1, htri2, ha, hb, hJB j, hR2, hs]
    rw [trL2_smul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hbd; linarith
  have hPm_comm (j : Fin d) : trL2 (Pm * B j - B j * Pm) ≤ 900 * R_b ^ 2 * s := by
    have hPm_eq : Pm = 1 - Pp := eq_sub_of_add_eq' hPsum
    rw [hPm_eq, show (1 - Pp) * B j - B j * (1 - Pp) = -(Pp * B j - B j * Pp) by noncomm_ring,
      trL2_neg]
    exact hPp_comm j
  refine ⟨flip, by rw [hB0, hflip1], fun j ↦ by rw [Matrix.IsHermitian, hflip_star, (hBh j).eq],
    hflip_tr, hflip_norm, htrL2_flip, fun j k ↦ ?_⟩
  let Z := Cp j k + Complex.I • Cm j k
  have hZ_approx : trL2 (Z - (Pp * (B j * B k) + Pm * (B k * B j))) ≤ 2200 * R_b ^ 3 * s := by
    have h2Z : (2 : ℂ) • (Z - (Pp * (B j * B k) + Pm * (B k * B j))) =
        ((2 : ℂ) • Cp j k - (B j * B k + B k * B j)) +
        Complex.I • ((2 : ℂ) • Cm j k - ((-Complex.I) • (J * (B j * B k - B k * B j)))) +
        (J - (Pp - Pm)) * (B j * B k - B k * B j) := by
      have h2Pp : (2 : ℂ) • Pp = 1 + (Pp - Pm) := by rw [← hPsum, two_smul]; abel
      have h2Pm : (2 : ℂ) • Pm = 1 - (Pp - Pm) := by rw [← hPsum, two_smul]; abel
      have hI : Complex.I * (-Complex.I) = 1 := by simp
      dsimp [Z]
      rw [smul_sub, smul_add, smul_add, smul_comm (2 : ℂ) Complex.I (Cm j k),
        ← smul_mul_assoc, ← smul_mul_assoc, h2Pp, h2Pm, smul_sub]
      simp only [smul_smul, hI, one_smul]
      noncomm_ring
    have hn_comm : ‖CStarMatrix.ofMatrix (B j * B k - B k * B j)‖ ≤ 2 * R_b ^ 2 := by
      refine (ofMatrix_sub_norm_le _ _).trans ?_
      have h1 := ofMatrix_mul_norm_le (hB_n j) (hB_n k)
      have h2 := ofMatrix_mul_norm_le (hB_n k) (hB_n j)
      nlinarith
    have hbd : trL2 ((2 : ℂ) • (Z - (Pp * (B j * B k) + Pm * (B k * B j)))) ≤
        4400 * R_b ^ 3 * s := by
      rw [h2Z]
      have htri1 := trL2_add_le hK₀
        (((2 : ℂ) • Cp j k - (B j * B k + B k * B j)) +
          Complex.I • ((2 : ℂ) • Cm j k - ((-Complex.I) • (J * (B j * B k - B k * B j)))))
        ((J - (Pp - Pm)) * (B j * B k - B k * B j))
      have htri2 := trL2_add_le hK₀ ((2 : ℂ) • Cp j k - (B j * B k + B k * B j))
        (Complex.I • ((2 : ℂ) • Cm j k - ((-Complex.I) • (J * (B j * B k - B k * B j)))))
      have h2' : trL2 (Complex.I • ((2 : ℂ) • Cm j k -
          ((-Complex.I) • (J * (B j * B k - B k * B j))))) ≤ 3200 * R_b ^ 3 * s := by
        rw [trL2_smul, Complex.norm_I, one_mul]; exact hCm j k
      have h3' := trL2_mul_right_bound hK₀ hJ_diff hn_comm
      nlinarith [htri1, htri2, hCp j k, h2', h3', hR23, hs]
    rw [trL2_smul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hbd; linarith
  have hPp_err : trL2 (Pp * Z * Pp - Pp * B j * Pp * B k * Pp) ≤ 3100 * R_b ^ 3 * s := by
    have h1 : Pp * Z * Pp - Pp * B j * B k * Pp =
        Pp * (Z - (Pp * (B j * B k) + Pm * (B k * B j))) * Pp := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pp Pp, hPp2, ← Matrix.mul_assoc Pp Pm, hPpPm, Matrix.zero_mul,
        add_zero]
    have h2 : Pp * B j * B k * Pp - Pp * B j * Pp * B k * Pp =
        (Pp * B j - B j * Pp) * (Pm * B k * Pp) := by
      have hPm_eq : Pm = 1 - Pp := eq_sub_of_add_eq' hPsum
      rw [hPm_eq]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pp Pp, hPp2]; abel
    have hbd1 : trL2 (Pp * Z * Pp - Pp * B j * B k * Pp) ≤ 2200 * R_b ^ 3 * s := by
      rw [h1]
      have ha : trL2 (Pp * (Z - (Pp * (B j * B k) + Pm * (B k * B j)))) ≤ 2200 * R_b ^ 3 * s := by
        simpa using trL2_mul_left_bound hK₀ hPp_n hZ_approx
      simpa using trL2_mul_right_bound hK₀ ha hPp_n
    have hbd2 : trL2 (Pp * B j * B k * Pp - Pp * B j * Pp * B k * Pp) ≤ 900 * R_b ^ 3 * s := by
      rw [h2]
      have hn : ‖CStarMatrix.ofMatrix (Pm * B k * Pp)‖ ≤ R_b := by
        simpa using ofMatrix_mul_norm_le (by simpa using ofMatrix_mul_norm_le hPm_n (hB_n k)) hPp_n
      have := trL2_mul_right_bound hK₀ (hPp_comm j) hn; nlinarith
    exact (trL2_sub_trans hK₀ _ (Pp * B j * B k * Pp) _).trans (by linarith)
  have hPm_err : trL2 (Pm * Z * Pm - Pm * B k * Pm * B j * Pm) ≤ 3100 * R_b ^ 3 * s := by
    have h1 : Pm * Z * Pm - Pm * B k * B j * Pm =
        Pm * (Z - (Pp * (B j * B k) + Pm * (B k * B j))) * Pm := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pm Pm, hPm2, ← Matrix.mul_assoc Pm Pp, hPmPp, Matrix.zero_mul,
        zero_add]
    have h2 : Pm * B k * B j * Pm - Pm * B k * Pm * B j * Pm =
        (Pm * B k - B k * Pm) * (Pp * B j * Pm) := by
      have hPp_eq : Pp = 1 - Pm := eq_sub_of_add_eq hPsum
      rw [hPp_eq]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pm Pm, hPm2]; abel
    have hbd1 : trL2 (Pm * Z * Pm - Pm * B k * B j * Pm) ≤ 2200 * R_b ^ 3 * s := by
      rw [h1]
      have ha : trL2 (Pm * (Z - (Pp * (B j * B k) + Pm * (B k * B j)))) ≤ 2200 * R_b ^ 3 * s := by
        simpa using trL2_mul_left_bound hK₀ hPm_n hZ_approx
      simpa using trL2_mul_right_bound hK₀ ha hPm_n
    have hbd2 : trL2 (Pm * B k * B j * Pm - Pm * B k * Pm * B j * Pm) ≤ 900 * R_b ^ 3 * s := by
      rw [h2]
      have hn : ‖CStarMatrix.ofMatrix (Pp * B j * Pm)‖ ≤ R_b := by
        simpa using ofMatrix_mul_norm_le (by simpa using ofMatrix_mul_norm_le hPp_n (hB_n j)) hPm_n
      have := trL2_mul_right_bound hK₀ (hPm_comm k) hn; nlinarith
    exact (trL2_sub_trans hK₀ _ (Pm * B k * B j * Pm) _).trans (by linarith)
  have hsq :
      frobNormSq (flip Z - flip (B j) * flip (B k)) / (K₀ : ℝ) ≤ (6200 * R_b ^ 3 * s) ^ 2 := by
    rw [hflip_prod (B j) (B k) Z, add_div]
    have h1 : frobNormSq (Pp * Z * Pp - Pp * B j * Pp * B k * Pp) / (K₀ : ℝ) ≤
        (3100 * R_b ^ 3 * s) ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg (frobNormSq_nonneg _) hK₀_pos.le), ← trL2_def]
      exact pow_le_pow_left₀ (trL2_nonneg _) hPp_err 2
    have h2 : frobNormSq (Pm * Z * Pm - Pm * B k * Pm * B j * Pm) / (K₀ : ℝ) ≤
        (3100 * R_b ^ 3 * s) ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg (frobNormSq_nonneg _) hK₀_pos.le), ← trL2_def]
      exact pow_le_pow_left₀ (trL2_nonneg _) hPm_err 2
    nlinarith [sq_nonneg (R_b ^ 3 * s)]
  rw [trL2_def]
  exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])

private lemma lin_ext_mult_bound {A : Type*} [CStarAlgebra A] {d K₀ : ℕ}
    (hK₀ : 1 ≤ K₀) {b : Fin d → A} {cp cm : Fin d → Fin d → A}
    (hcp_def : ∀ j k, cp j k = ((1 / 2 : ℝ) : ℂ) • (b j * b k + b k * b j))
    (hcm_def : ∀ j k, cm j k = ((-Complex.I / 2 : ℂ)) • (b j * b k - b k * b j))
    {B : Fin d → Matrix (Fin K₀) (Fin K₀) ℂ}
    {Cp Cm : Fin d → Fin d → Matrix (Fin K₀) (Fin K₀) ℂ}
    {flip : Matrix (Fin K₀) (Fin K₀) ℂ →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ}
    {φ₀ : A →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ}
    {R_b s : ℝ} (hs : 0 ≤ s)
    (hφb : ∀ j, φ₀ (b j) = flip (B j))
    (htrL2_flip : ∀ X, trL2 (flip X) ≤ 2 * trL2 X)
    (hflip_mul : ∀ j k, trL2 (flip (Cp j k + Complex.I • Cm j k) - flip (B j) * flip (B k)) ≤
      6200 * R_b ^ 3 * s)
    (hclin : ∀ (cb : Fin d → ℂ) (cpw cmw : Fin d → Fin d → ℂ),
      (∑ j : Fin d, cb j • b j + ∑ j : Fin d, ∑ k : Fin d, cpw j k • cp j k +
        ∑ j : Fin d, ∑ k : Fin d, cmw j k • cm j k = 0) →
      trL2 (∑ j : Fin d, cb j • B j + ∑ j : Fin d, ∑ k : Fin d, cpw j k • Cp j k +
        ∑ j : Fin d, ∑ k : Fin d, cmw j k • Cm j k) ≤
        30 * (∑ j : Fin d, ‖cb j‖ + ∑ j : Fin d, ∑ k : Fin d, ‖cpw j k‖ +
          ∑ j : Fin d, ∑ k : Fin d, ‖cmw j k‖) * s)
    {u v : A} {α β γ : Fin d → ℂ} {L : ℝ}
    (hu : u = ∑ j : Fin d, α j • b j) (hv : v = ∑ k : Fin d, β k • b k)
    (huv : u * v = ∑ m : Fin d, γ m • b m)
    (hα : ∑ j : Fin d, ‖α j‖ ≤ L) (hβ : ∑ k : Fin d, ‖β k‖ ≤ L) (hγ : ∑ m : Fin d, ‖γ m‖ ≤ L)
    (hR_nn : 0 ≤ R_b) :
    trL2 (φ₀ (u * v) - φ₀ u * φ₀ v) ≤ (60 * (L + 2 * L ^ 2) + 6200 * R_b ^ 3 * L ^ 2) * s := by
  have hb_mul (j k : Fin d) : b j * b k = cp j k + Complex.I • cm j k := by
    rw [hcp_def, hcm_def, smul_smul,
      show Complex.I * (-Complex.I / 2) = ((1 / 2 : ℝ) : ℂ) by apply Complex.ext <;> simp; norm_num,
      ← smul_add, show (b j * b k + b k * b j) + (b j * b k - b k * b j) = (2 : ℂ) • (b j * b k) by
        rw [two_smul]; abel, smul_smul]
    norm_num
  have hzero : ∑ m : Fin d, γ m • b m +
      ∑ j : Fin d, ∑ k : Fin d, (-(α j * β k)) • cp j k +
      ∑ j : Fin d, ∑ k : Fin d, (-Complex.I * (α j * β k)) • cm j k = 0 := by
    have hprod : u * v = ∑ j : Fin d, ∑ k : Fin d, (α j * β k) • (cp j k + Complex.I • cm j k) := by
      rw [hu, hv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_mul_smul_comm, hb_mul]
    have hsub := sub_eq_zero.mpr (huv.symm.trans hprod)
    rw [← hsub]; simp_rw [smul_add, Finset.sum_add_distrib, neg_mul, neg_smul,
      Finset.sum_neg_distrib, smul_smul, mul_comm Complex.I]
    abel
  have hL_nn : 0 ≤ L := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hα
  have hprod_sum : ∑ j : Fin d, ∑ k : Fin d, ‖α j * β k‖ ≤ L ^ 2 := by
    simp_rw [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (α j),
      Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (β k)]
  have hlin_raw := hclin γ (fun j k ↦ -(α j * β k)) (fun j k ↦ -Complex.I * (α j * β k)) hzero
  have hlin_norm : ∑ m : Fin d, ‖γ m‖ + ∑ j : Fin d, ∑ k : Fin d, ‖-(α j * β k)‖ +
      ∑ j : Fin d, ∑ k : Fin d, ‖-Complex.I * (α j * β k)‖ ≤ L + 2 * L ^ 2 := by
    simp only [norm_neg, norm_mul, Complex.norm_I, one_mul]
    have h1 : ∑ j : Fin d, ∑ k : Fin d, ‖α j‖ * ‖β k‖ ≤ L ^ 2 := by
      simpa only [norm_mul] using hprod_sum
    linarith
  have hlin : trL2 (φ₀ (u * v) -
      ∑ j : Fin d, ∑ k : Fin d, (α j * β k) • flip (Cp j k + Complex.I • Cm j k)) ≤
      60 * (L + 2 * L ^ 2) * s := by
    have heq : φ₀ (u * v) -
        ∑ j : Fin d, ∑ k : Fin d, (α j * β k) • flip (Cp j k + Complex.I • Cm j k) =
        flip (∑ m : Fin d, γ m • B m +
          ∑ j : Fin d, ∑ k : Fin d, (-(α j * β k)) • Cp j k +
          ∑ j : Fin d, ∑ k : Fin d, (-Complex.I * (α j * β k)) • Cm j k) := by
      rw [huv, map_sum]; simp_rw [map_smul, hφb, map_add, map_sum, map_smul, neg_mul, neg_smul,
        Finset.sum_neg_distrib, smul_add, Finset.sum_add_distrib, smul_smul, mul_comm Complex.I]
      abel
    rw [heq]
    exact (htrL2_flip _).trans (by
      have := hlin_raw.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlin_norm (by norm_num : (0 : ℝ) ≤ 30)) hs)
      linarith)
  have hmul : trL2 (∑ j : Fin d, ∑ k : Fin d, (α j * β k) • flip (Cp j k + Complex.I • Cm j k) -
      φ₀ u * φ₀ v) ≤ 6200 * R_b ^ 3 * L ^ 2 * s := by
    have heq : ∑ j : Fin d, ∑ k : Fin d, (α j * β k) • flip (Cp j k + Complex.I • Cm j k) -
        φ₀ u * φ₀ v =
        ∑ j : Fin d, ∑ k : Fin d, (α j * β k) •
          (flip (Cp j k + Complex.I • Cm j k) - flip (B j) * flip (B k)) := by
      have hφu : φ₀ u = ∑ j : Fin d, α j • flip (B j) := by
        rw [hu, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hφb]
      have hφv : φ₀ v = ∑ k : Fin d, β k • flip (B k) := by
        rw [hv, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hφb]
      rw [hφu, hφv, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_mul_smul_comm, ← smul_sub]
    rw [heq]
    have hstep : trL2 (∑ j : Fin d, ∑ k : Fin d, (α j * β k) •
        (flip (Cp j k + Complex.I • Cm j k) - flip (B j) * flip (B k))) ≤
        ∑ j : Fin d, ∑ k : Fin d, ‖α j * β k‖ * (6200 * R_b ^ 3 * s) :=
      (trL2_sum_le hK₀ Finset.univ _).trans
        (Finset.sum_le_sum fun j _ ↦ (trL2_sum_le hK₀ Finset.univ _).trans
          (Finset.sum_le_sum fun k _ ↦ by
            rw [trL2_smul]
            exact mul_le_mul_of_nonneg_left (hflip_mul j k) (norm_nonneg _)))
    refine hstep.trans ?_
    simp_rw [← Finset.sum_mul]
    have hnn : 0 ≤ 6200 * R_b ^ 3 * s := by positivity
    have := mul_le_mul_of_nonneg_right hprod_sum hnn
    linarith
  exact (trL2_sub_trans hK₀ _ _ _).trans (by linarith)

private lemma spectral_cut_preserves_approx {K₀ K₁ : ℕ} (hK₀ : 1 ≤ K₀) (hK₁ : 1 ≤ K₁)
    {R : Matrix (Fin K₀) (Fin K₀) ℂ}
    {cut : Matrix (Fin K₀) (Fin K₀) ℂ →ₗ[ℂ] Matrix (Fin K₁) (Fin K₁) ℂ}
    (hRh : R.IsHermitian) (hR2 : R * R = R) (hcut1 : cut 1 = 1)
    (hcut_tr : ∀ X, (cut X).trace = (R * X * R).trace)
    (hcut_frob : ∀ X, frobNormSq (cut X) = frobNormSq (R * X * R))
    (hcut_mul : ∀ X Y, cut X * cut Y = cut (R * X * R * Y * R))
    (hK0K1 : (K₀ : ℝ) / (K₁ : ℝ) ≤ 2) :
    (∀ X, trL2 (cut X) ≤ 2 * trL2 (R * X * R)) ∧
    (∀ X, trL2 (cut X) ≤ 2 * trL2 X) ∧
    (∀ X Y Z C_X C_Y, ‖CStarMatrix.ofMatrix X‖ ≤ C_X → ‖CStarMatrix.ofMatrix Y‖ ≤ C_Y →
      trL2 (cut Z - cut X * cut Y) ≤
        2 * trL2 (Z - X * Y) + 2 * C_X * C_Y * trL2 (1 - R)) ∧
    (∀ X C_X, ‖CStarMatrix.ofMatrix X‖ ≤ C_X →
      ‖(K₁ : ℂ)⁻¹ * (cut X).trace - (K₀ : ℂ)⁻¹ * X.trace‖ ≤ 3 * C_X * trL2 (1 - R)) := by
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr hK₁
  have hRn : ‖CStarMatrix.ofMatrix R‖ ≤ 1 := cstarMatrix_norm_le_one_of_proj hRh hR2
  have hcut_trL2_R (X : Matrix (Fin K₀) (Fin K₀) ℂ) : trL2 (cut X) ≤ 2 * trL2 (R * X * R) := by
    have hsq : frobNormSq (cut X) / (K₁ : ℝ) ≤ (2 * trL2 (R * X * R)) ^ 2 := by
      rw [hcut_frob, show frobNormSq (R * X * R) / (K₁ : ℝ) =
        ((K₀ : ℝ) / (K₁ : ℝ)) * (frobNormSq (R * X * R) / (K₀ : ℝ)) by
          field_simp [hK₀_pos.ne', hK₁_pos.ne']]
      rw [← Real.sq_sqrt (div_nonneg (frobNormSq_nonneg _) hK₀_pos.le), ← trL2_def]
      nlinarith [sq_nonneg (trL2 (R * X * R))]
    rw [trL2_def]
    exact (Real.sqrt_le_sqrt hsq).trans
      (by rw [Real.sqrt_sq (by linarith [trL2_nonneg (R * X * R)])])
  have hcut_trL2 (X : Matrix (Fin K₀) (Fin K₀) ℂ) : trL2 (cut X) ≤ 2 * trL2 X := by
    have h1 : trL2 (R * X * R) ≤ trL2 X := by
      have ha : trL2 (R * X) ≤ trL2 X := by
        simpa using trL2_mul_left_bound hK₀ hRn (le_refl (trL2 X))
      simpa using trL2_mul_right_bound hK₀ ha hRn
    exact (hcut_trL2_R X).trans (by linarith)
  refine ⟨hcut_trL2_R, hcut_trL2, fun X Y Z C_X C_Y hX hY ↦ ?_, fun X C_X hX ↦ ?_⟩
  · have hsplit : cut Z - cut X * cut Y =
        cut (Z - X * Y) + cut (X * Y - R * X * R * Y * R) := by
      rw [hcut_mul, map_sub, map_sub]; abel
    have hRXR : R * (X * Y - R * X * R * Y * R) * R = (R * X) * (1 - R) * (Y * R) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R R, hR2]
    have hn1 : ‖CStarMatrix.ofMatrix (R * X)‖ ≤ C_X := by
      simpa using ofMatrix_mul_norm_le hRn hX
    have hn2 : ‖CStarMatrix.ofMatrix (Y * R)‖ ≤ C_Y := by
      simpa using ofMatrix_mul_norm_le hY hRn
    have hC_X_nn : 0 ≤ C_X := (norm_nonneg _).trans hX
    have h2 : trL2 (cut (X * Y - R * X * R * Y * R)) ≤ 2 * C_X * C_Y * trL2 (1 - R) := by
      refine (hcut_trL2_R _).trans ?_
      rw [hRXR]
      have ha := trL2_mul_left_bound hK₀ hn1 (le_refl (trL2 (1 - R)))
      have hb := trL2_mul_right_bound hK₀ ha hn2
      nlinarith
    rw [hsplit]
    exact (trL2_add_le hK₁ _ _).trans (by linarith [hcut_trL2 (Z - X * Y), h2])
  · have hR_tr : R.trace = (K₁ : ℂ) := by
      have h := hcut_tr 1
      rw [hcut1, Matrix.trace_one, Fintype.card_fin, Matrix.mul_one, hR2] at h; exact h.symm
    have h1R_tr : (1 - R).trace = (K₀ : ℂ) - (K₁ : ℂ) := by
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hR_tr]
    have hratio : ‖(K₀ : ℂ) / (K₁ : ℂ) - 1‖ ≤ 2 * trL2 (1 - R) := by
      have h1 := norm_trace_div_le_trL2 hK₀ (1 - R)
      rw [h1R_tr] at h1
      have hid : (K₀ : ℂ) / (K₁ : ℂ) - 1 =
          ((K₀ : ℂ) / (K₁ : ℂ)) * ((K₀ : ℂ)⁻¹ * ((K₀ : ℂ) - (K₁ : ℂ))) := by
        have hK₀ne : (K₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hK₁ne : (K₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hK₀ne, hK₁ne]
      rw [hid, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact (mul_le_mul hK0K1 h1 (norm_nonneg _) (by positivity)).trans (by linarith)
    have hcut_RX : (cut X).trace = (R * X).trace := by
      rw [hcut_tr, Matrix.trace_mul_comm (R * X) R, ← Matrix.mul_assoc R R, hR2]
    have hid : (K₁ : ℂ)⁻¹ * (cut X).trace - (K₀ : ℂ)⁻¹ * X.trace =
        ((K₀ : ℂ) / (K₁ : ℂ) - 1) * ((K₀ : ℂ)⁻¹ * (R * X).trace) -
        (K₀ : ℂ)⁻¹ * ((1 - R) * X).trace := by
      have hK₀ne : (K₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hK₁ne : (K₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hcut_RX, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
      field_simp [hK₀ne, hK₁ne]; ring
    have hRX_bd : ‖(K₀ : ℂ)⁻¹ * (R * X).trace‖ ≤ C_X :=
      (norm_trace_div_le_trL2 hK₀ (R * X)).trans
        ((trL2_le_opNorm hK₀ (R * X)).trans (by simpa using ofMatrix_mul_norm_le hRn hX))
    have h1RX_bd : ‖(K₀ : ℂ)⁻¹ * ((1 - R) * X).trace‖ ≤ trL2 (1 - R) * C_X :=
      (norm_trace_div_le_trL2 hK₀ ((1 - R) * X)).trans
        (trL2_mul_right_bound hK₀ (le_refl (trL2 (1 - R))) hX)
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h1 := mul_le_mul hratio hRX_bd (norm_nonneg _) (by linarith [trL2_nonneg (1 - R)])
    linarith

end SignSplitAndCutoff

section MainTheorem

/-! ### Section 3: Main Theorem — Tsirelson's Problem Implies Connes's Embedding Problem -/

private lemma choose_connes_params (nF : ℕ) {R_b L_max ε : ℝ}
    (hR : 1 ≤ R_b) (hL : 1 ≤ L_max) (hε : 0 < ε) :
    let C_op : ℝ := L_max * R_b
    let C_mult : ℝ := 60 * (L_max + 2 * L_max ^ 2) + 6200 * R_b ^ 3 * L_max ^ 2
    let C_slack : ℝ := 2 * C_mult
    ∃ (η C_rho δ : ℝ),
      0 < η ∧ Real.sqrt η ≤ ε ^ 2 / 2 ∧
      0 ≤ C_rho ∧ 0 < δ ∧ δ ≤ 1 / 128 ∧
      (nF : ℝ) * (C_slack ^ 2 * δ) / η ≤ 1 / 2 ∧
      Real.sqrt ((nF : ℝ) * (C_slack ^ 2 * δ) / η) ≤ C_rho * Real.sqrt δ ∧
      (2 * C_mult + 2 * C_op ^ 2 * C_rho) * Real.sqrt δ < ε ∧
      (40 * L_max * R_b + 3 * C_op * C_rho) * Real.sqrt δ < ε := by
  intro C_op C_mult C_slack
  have hL2 : (1 : ℝ) ≤ L_max ^ 2 := one_le_pow₀ hL
  have hR3 : (1 : ℝ) ≤ R_b ^ 3 := one_le_pow₀ hR
  have hC_slack_ge1 : 1 ≤ C_slack := by dsimp [C_slack, C_mult]; nlinarith
  let η : ℝ := min 1 (ε ^ 4 / 4)
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hsqrt_η : Real.sqrt η ≤ ε ^ 2 / 2 :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans
      (by rw [show ε ^ 4 / 4 = (ε ^ 2 / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)])
  let C_rho : ℝ := Real.sqrt ((nF : ℝ) / η) * C_slack
  have hC_rho_nn : 0 ≤ C_rho := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  let C_tot : ℝ := 1 + 40 * L_max * R_b + 2 * C_mult + (2 * C_op ^ 2 + 3 * C_op) * C_rho
  have hC_op_nn : 0 ≤ C_op := mul_nonneg (by linarith) (by linarith)
  have hC_tot_ge1 : 1 ≤ C_tot := by
    have h1 : 0 ≤ 40 * L_max * R_b := by nlinarith
    have h2 : 0 ≤ 2 * C_mult := by linarith
    have h3 : 0 ≤ (2 * C_op ^ 2 + 3 * C_op) * C_rho :=
      mul_nonneg (by nlinarith [sq_nonneg C_op]) hC_rho_nn
    dsimp [C_tot]; linarith
  let δ : ℝ := min (1 / 128)
    (min (η / (2 * ((nF : ℝ) + 1) * C_slack ^ 2)) ((ε / (2 * C_tot)) ^ 2))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (lt_min (div_pos hη_pos (mul_pos (by positivity) (by nlinarith)))
      (pow_pos (div_pos hε (by linarith)) 2))
  have hδ_le : δ ≤ 1 / 128 := min_le_left _ _
  have hδ_markov : δ ≤ η / (2 * ((nF : ℝ) + 1) * C_slack ^ 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ_eps : δ ≤ (ε / (2 * C_tot)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hs_le : Real.sqrt δ ≤ ε / (2 * C_tot) :=
    (Real.sqrt_le_sqrt hδ_eps).trans (by rw [Real.sqrt_sq (div_nonneg hε.le (by linarith))])
  have hmarkov : (nF : ℝ) * (C_slack ^ 2 * δ) / η ≤ 1 / 2 := by
    have h1 : C_slack ^ 2 * δ ≤ η / (2 * ((nF : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hδ_markov (sq_nonneg C_slack)
      rwa [show C_slack ^ 2 * (η / (2 * ((nF : ℝ) + 1) * C_slack ^ 2)) =
        η / (2 * ((nF : ℝ) + 1)) by field_simp [show C_slack ≠ 0 by linarith]] at hmul
    have h2 : (nF : ℝ) * (C_slack ^ 2 * δ) / η ≤ (nF : ℝ) * (η / (2 * ((nF : ℝ) + 1))) / η :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg nF)) hη_pos.le
    refine h2.trans ?_
    rw [show (nF : ℝ) * (η / (2 * ((nF : ℝ) + 1))) / η =
      ((nF : ℝ) / ((nF : ℝ) + 1)) * (1 / 2) by field_simp [hη_pos.ne']]
    have hn : (nF : ℝ) / ((nF : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hrho : Real.sqrt ((nF : ℝ) * (C_slack ^ 2 * δ) / η) ≤ C_rho * Real.sqrt δ := by
    rw [show (nF : ℝ) * (C_slack ^ 2 * δ) / η = ((nF : ℝ) / η) * (C_slack ^ 2 * δ) by ring,
      Real.sqrt_mul (div_nonneg (Nat.cast_nonneg nF) hη_pos.le),
      Real.sqrt_mul (sq_nonneg C_slack), Real.sqrt_sq (by linarith)]
    exact le_of_eq (by dsimp [C_rho]; ring)
  have hC_tot_s : C_tot * Real.sqrt δ ≤ ε / 2 := by
    calc C_tot * Real.sqrt δ ≤ C_tot * (ε / (2 * C_tot)) :=
          mul_le_mul_of_nonneg_left hs_le (by linarith)
      _ = ε / 2 := by field_simp [show C_tot ≠ 0 by linarith]
  have hs_nn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
  refine ⟨η, C_rho, δ, hη_pos, hsqrt_η, hC_rho_nn, hδ_pos, hδ_le, hmarkov, hrho, ?_, ?_⟩
  · have hle : (2 * C_mult + 2 * C_op ^ 2 * C_rho) * Real.sqrt δ ≤ C_tot * Real.sqrt δ :=
      mul_le_mul_of_nonneg_right (by dsimp [C_tot]; nlinarith [hC_op_nn, hC_rho_nn]) hs_nn
    linarith
  · have hle : (40 * L_max * R_b + 3 * C_op * C_rho) * Real.sqrt δ ≤ C_tot * Real.sqrt δ :=
      mul_le_mul_of_nonneg_right
        (by dsimp [C_tot]; nlinarith [hC_op_nn, hC_rho_nn, hC_slack_ge1]) hs_nn
    linarith

private lemma isConnesEmbeddable_of_tsirelsonProblem (hT : CStarAlgebra.TsirelsonProblem)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (hτ_f : τ.IsFaithful) :
    M.IsConnesEmbeddable τ := by
  classical
  rw [isConnesEmbeddable_iff]
  refine ⟨hτ, hτ_f, fun F ε hε ↦ ?_⟩
  have h10 : (1 : M) ≠ 0 := fun h0 ↦ by
    have := hτ.map_one; rw [h0, map_zero] at this; exact zero_ne_one this
  let slack : M → M := fun x ↦ Classical.choose (exists_slack_selfAdjoint x)
  have hslack_sa (x : M) : IsSelfAdjoint (slack x) :=
    (Classical.choose_spec (exists_slack_selfAdjoint x)).1
  have hslack_eq (x : M) : star x * x + slack x * slack x = ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : M) :=
    (Classical.choose_spec (exists_slack_selfAdjoint x)).2
  let F_prod : Finset M := (F ×ˢ F).image (fun p ↦ p.1 * p.2)
  let F_all : Finset M := F ∪ F.image star ∪ F_prod ∪ F.image (fun x ↦ star x * x) ∪
    F.image slack ∪ F.image (fun x ↦ slack x * slack x)
  have hF_all {x : M} (hx : x ∈ F) : x ∈ F_all :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hx))))
  have hFs_all {x : M} (hx : x ∈ F) : star x ∈ F_all :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))))
  have hFmul_all {x y : M} (hx : x ∈ F) (hy : y ∈ F) : x * y ∈ F_all :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p : M × M ↦ p.1 * p.2)
        ((Finset.mem_product (p := (x, y))).mpr ⟨hx, hy⟩)))))
  have hFsx_all {x : M} (hx : x ∈ F) : star x * x ∈ F_all :=
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  have hFsl_all {x : M} (hx : x ∈ F) : slack x ∈ F_all :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  have hFsl2_all {x : M} (hx : x ∈ F) : slack x * slack x ∈ F_all :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  obtain ⟨d, hd, b, W, hb0, hb_sa, hli, hW_eq, _, hF_sub_W, _⟩ :=
    exists_selfAdjoint_basis_of_finset h10 F_all
  let eW : Module.Basis (Fin d) ℂ W := hW_eq ▸ Module.Basis.span hli
  have heW (j : Fin d) : (eW j : M) = b j := by
    subst hW_eq; exact congrArg Subtype.val (Module.Basis.span_apply hli j)
  let coord (z : M) : Fin d → ℂ := fun j ↦ if hz : z ∈ W then eW.repr ⟨z, hz⟩ j else 0
  have hcoord_eq {z : M} (hz : z ∈ W) : z = ∑ j : Fin d, coord z j • b j := by
    have h1 := congrArg (fun x : W ↦ (x : M)) (eW.sum_repr ⟨z, hz⟩).symm
    simpa only [coord, dite_eq_left, hz, heW, Submodule.coe_sum, SetLike.val_smul] using h1
  let R_b : ℝ := 1 + ∑ j : Fin d, ‖b j‖
  have hR_ge1 : 1 ≤ R_b := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (b j)]
  have hb_le_R (j : Fin d) : ‖b j‖ ≤ R_b := by
    linarith [Finset.single_le_sum (f := fun k : Fin d ↦ ‖b k‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ j)]
  obtain ⟨L_max, hL_ge1, hcoord_le⟩ :
      ∃ L_max : ℝ, 1 ≤ L_max ∧ ∀ z ∈ F_all, ∑ j : Fin d, ‖coord z j‖ ≤ L_max :=
    ⟨1 + ∑ z ∈ F_all, ∑ j : Fin d, ‖coord z j‖,
      by linarith [Finset.sum_nonneg (s := F_all) fun z _ ↦
          Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ norm_nonneg (coord z j)],
      fun z hz ↦ by
        linarith [Finset.single_le_sum (f := fun w : M ↦ ∑ j : Fin d, ‖coord w j‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hz]⟩
  let nF : ℕ := F.card
  let eF : Fin nF ≃ {x : M // x ∈ F} := F.equivFin.symm
  obtain ⟨C_op, C_mult, C_slack, hC_op_eq, hC_mult_eq, hC_slack_eq⟩ :
      ∃ C_op C_mult C_slack : ℝ,
        C_op = L_max * R_b ∧
        C_mult = 60 * (L_max + 2 * L_max ^ 2) + 6200 * R_b ^ 3 * L_max ^ 2 ∧
        C_slack = 2 * C_mult :=
    ⟨L_max * R_b, 60 * (L_max + 2 * L_max ^ 2) + 6200 * R_b ^ 3 * L_max ^ 2,
      2 * (60 * (L_max + 2 * L_max ^ 2) + 6200 * R_b ^ 3 * L_max ^ 2), rfl, rfl, rfl⟩
  obtain ⟨η, C_rho, δ, hη_pos, hsqrt_η, hC_rho_nn, hδ_pos, hδ_le, hmarkov_sm, hrho_bd,
    hmult_eps, htr_eps⟩ := choose_connes_params nF hR_ge1 hL_ge1 hε
  rw [← hC_mult_eq] at hmarkov_sm hrho_bd hmult_eps
  rw [← hC_slack_eq] at hmarkov_sm hrho_bd
  rw [← hC_op_eq] at hmult_eps htr_eps
  let s : ℝ := Real.sqrt δ
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg δ
  have hC_op_nn : 0 ≤ C_op := by rw [hC_op_eq]; exact mul_nonneg (by linarith) (by linarith)
  let cp : Fin d → Fin d → M := fun j k ↦ ((1 / 2 : ℝ) : ℂ) • (b j * b k + b k * b j)
  let cm : Fin d → Fin d → M := fun j k ↦ ((-Complex.I / 2 : ℂ)) • (b j * b k - b k * b j)
  have hcp_sa (j k : Fin d) : IsSelfAdjoint (cp j k) := by
    rw [IsSelfAdjoint]; dsimp [cp]
    rw [star_smul, star_add, star_mul, star_mul, (hb_sa j).star_eq, (hb_sa k).star_eq, add_comm]
    simp
  have hcm_sa (j k : Fin d) : IsSelfAdjoint (cm j k) := by
    rw [IsSelfAdjoint]; dsimp [cm]
    rw [star_smul, star_sub, star_mul, star_mul, (hb_sa j).star_eq, (hb_sa k).star_eq, ← neg_sub,
      smul_neg]
    simp [neg_div]
  obtain ⟨K₀, hK₀, B, Cp, Cm, J, hB0, hBh, hBn, hJh, _, hJ2, hJB, hCp, hCm, hTr, hLin⟩ :=
    jordan_sign_split_from_pvm_microstate hT M τ hτ hd b hb0 hb_sa hδ_pos hδ_le
  obtain ⟨flip, hflipB0, hflipBh, hflip_tr, hflip_norm, htrL2_flip, hflip_mul⟩ :=
    sign_split_flip_bounds hK₀ hd hR_ge1 hs_nn hB0 hBh (fun j ↦ (hBn j).trans (hb_le_R j))
      hJh hJ2 hJB hCp hCm
  obtain ⟨φ₀, hφ₀b, hφ₀_star, _⟩ :=
    exists_linear_ext_on_basis hb_sa hli (fun j ↦ flip (B j)) hflipBh
  have hφ₀1 : φ₀ 1 = 1 := by rw [← hb0, hφ₀b, hflipB0]
  have hφ₀_eval {z : M} (hz : z ∈ W) : φ₀ z = ∑ j : Fin d, coord z j • flip (B j) := by
    conv_lhs => rw [hcoord_eq hz]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hφ₀b]
  have hφ₀_op {z : M} (hz : z ∈ F_all) : ‖CStarMatrix.ofMatrix (φ₀ z)‖ ≤ C_op := by
    rw [hφ₀_eval (hF_sub_W z hz), hC_op_eq]
    refine (ofMatrix_sum_norm_le Finset.univ _).trans ?_
    have hterm (j : Fin d) :
        ‖CStarMatrix.ofMatrix (coord z j • flip (B j))‖ ≤ ‖coord z j‖ * R_b := by
      rw [ofMatrix_smul_norm]
      exact mul_le_mul_of_nonneg_left
        ((hflip_norm _).trans ((hBn j).trans (hb_le_R j))) (norm_nonneg _)
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcoord_le z hz) (by linarith)
  have hφ₀_tr {z : M} (hz : z ∈ F_all) :
      ‖(K₀ : ℂ)⁻¹ * (φ₀ z).trace - τ z‖ ≤ 40 * L_max * R_b * s := by
    have hzW := hF_sub_W z hz
    rw [hφ₀_eval hzW, Matrix.trace_sum, Finset.mul_sum]
    conv_lhs => arg 1; arg 2; rw [hcoord_eq hzW, map_sum]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le Finset.univ _).trans ?_
    have hterm (j : Fin d) :
        ‖(K₀ : ℂ)⁻¹ * (coord z j • flip (B j)).trace - τ (coord z j • b j)‖ ≤
          ‖coord z j‖ * (40 * R_b * s) := by
      rw [Matrix.trace_smul, smul_eq_mul, hflip_tr, map_smul, smul_eq_mul,
        show (K₀ : ℂ)⁻¹ * (coord z j * (B j).trace) - coord z j * τ (b j) =
          coord z j * ((K₀ : ℂ)⁻¹ * (B j).trace - τ (b j)) by ring, norm_mul]
      exact mul_le_mul_of_nonneg_left (hTr j) (norm_nonneg _)
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [← Finset.sum_mul]
    have hnn : 0 ≤ 40 * R_b * s := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hs_nn
    have := mul_le_mul_of_nonneg_right (hcoord_le z hz) hnn
    linarith
  have hclin := complex_lin_rel_bound hK₀ hd hb_sa hcp_sa hcm_sa hs_nn hLin
  have hφ₀_mult {u v : M} (hu : u ∈ F_all) (hv : v ∈ F_all) (huv : u * v ∈ F_all) :
      trL2 (φ₀ (u * v) - φ₀ u * φ₀ v) ≤ C_mult * s := by
    rw [hC_mult_eq]
    exact lin_ext_mult_bound hK₀ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hs_nn hφ₀b htrL2_flip hflip_mul
      hclin (hcoord_eq (hF_sub_W u hu)) (hcoord_eq (hF_sub_W v hv))
      (hcoord_eq (hF_sub_W (u * v) huv)) (hcoord_le u hu) (hcoord_le v hv)
      (hcoord_le (u * v) huv) (by linarith)
  have hD_err (i : Fin nF) :
      frobNormSq ((φ₀ (eF i).1)ᴴ * φ₀ (eF i).1 + φ₀ (slack (eF i).1) * φ₀ (slack (eF i).1) -
        ((‖(eF i).1‖ ^ 2 : ℝ) : ℂ) • 1) / (K₀ : ℝ) ≤ C_slack ^ 2 * δ := by
    let x := (eF i).1
    have hxF : x ∈ F := (eF i).2
    have hD_id : (φ₀ x)ᴴ * φ₀ x + φ₀ (slack x) * φ₀ (slack x) - ((‖x‖ ^ 2 : ℝ) : ℂ) • 1 =
        -(φ₀ (star x * x) - φ₀ (star x) * φ₀ x) -
        (φ₀ (slack x * slack x) - φ₀ (slack x) * φ₀ (slack x)) := by
      have hφ_sl : φ₀ (star x * x) + φ₀ (slack x * slack x) = ((‖x‖ ^ 2 : ℝ) : ℂ) • 1 := by
        rw [← map_add, hslack_eq x, map_smul, hφ₀1]
      have hst : φ₀ (star x) = (φ₀ x)ᴴ := hφ₀_star x (hW_eq ▸ hF_sub_W x (hF_all hxF))
      rw [← hφ_sl, hst]; abel
    have htr_D : trL2 ((φ₀ x)ᴴ * φ₀ x + φ₀ (slack x) * φ₀ (slack x) -
        ((‖x‖ ^ 2 : ℝ) : ℂ) • 1) ≤ C_slack * s := by
      rw [hD_id]
      refine (trL2_sub_le hK₀ _ _).trans ?_
      rw [trL2_neg, hC_slack_eq]
      have h1 := hφ₀_mult (hFs_all hxF) (hF_all hxF) (hFsx_all hxF)
      have h2 := hφ₀_mult (hFsl_all hxF) (hFsl_all hxF) (hFsl2_all hxF)
      linarith
    have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀
    rw [← Real.sq_sqrt (div_nonneg (frobNormSq_nonneg _) hK₀_pos.le), ← trL2_def]
    calc (trL2 _) ^ 2 ≤ (C_slack * s) ^ 2 := pow_le_pow_left₀ (trL2_nonneg _) htr_D 2
      _ = C_slack ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ_pos.le]
  have hSh (i : Fin nF) : (φ₀ (slack (eF i).1)).IsHermitian := by
    rw [Matrix.IsHermitian, ← hφ₀_star _ (hW_eq ▸ hF_sub_W _ (hFsl_all (eF i).2)),
      (hslack_sa _).star_eq]
  obtain ⟨K₁, hK₁, R, cut, hRh, hR2, hcut1, hcut_star, hcut_tr, hcut_frob, hcut_mul, _,
    h1R_frob, hK0K1, hcut_op⟩ :=
    spectral_norm_cut hK₀ (fun i : Fin nF ↦ φ₀ (eF i).1) (fun i : Fin nF ↦ φ₀ (slack (eF i).1))
      (fun i : Fin nF ↦ ‖(eF i).1‖) hSh hη_pos hD_err hmarkov_sm
  obtain ⟨_, _, hcut_mul_err, hcut_tr_err⟩ :=
    spectral_cut_preserves_approx hK₀ hK₁ hRh hR2 hcut1 hcut_tr hcut_frob hcut_mul hK0K1
  have h1R_bd : trL2 (1 - R) ≤ C_rho * s := by
    rw [trL2_def]; exact (Real.sqrt_le_sqrt h1R_frob).trans hrho_bd
  let φ : M →ₗ[ℂ] CStarMatrix (Fin K₁) (Fin K₁) ℂ := (ofMatrixLinearMap K₁).comp (cut.comp φ₀)
  refine ⟨K₁, φ, hK₁, ?_, ?_, ?_, ?_, ?_⟩
  · change CStarMatrix.ofMatrix (cut (φ₀ 1)) = 1; rw [hφ₀1, hcut1]; rfl
  · intro x hx
    let i : Fin nF := eF.symm ⟨x, hx⟩
    have hi : (eF i).1 = x := congrArg Subtype.val (eF.apply_symm_apply ⟨x, hx⟩)
    have hop := hcut_op i; rw [hi] at hop
    refine hop.trans ?_
    have hsq : ‖x‖ ^ 2 + Real.sqrt η ≤ (‖x‖ + ε) ^ 2 := by nlinarith [norm_nonneg x, hsqrt_η]
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by linarith [norm_nonneg x])])
  · intro x hx y hy
    change Real.sqrt (matrixTracialL2NormSq
      (CStarMatrix.ofMatrix (cut (φ₀ (x * y)) - cut (φ₀ x) * cut (φ₀ y)))) < ε
    rw [matrixTracialL2NormSq_ofMatrix hK₁, ← trL2_def]
    have h1 := hcut_mul_err (φ₀ x) (φ₀ y) (φ₀ (x * y)) C_op C_op
      (hφ₀_op (hF_all hx)) (hφ₀_op (hF_all hy))
    have h2 := hφ₀_mult (hF_all hx) (hF_all hy) (hFmul_all hx hy)
    have h3 : 2 * C_op * C_op * trL2 (1 - R) ≤ 2 * C_op ^ 2 * (C_rho * s) := by
      rw [show 2 * C_op * C_op = 2 * C_op ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left h1R_bd (mul_nonneg (by norm_num) (sq_nonneg C_op))
    linarith [h1, h2, h3, hmult_eps]
  · intro x hx
    have hst : φ (star x) = star (φ x) := by
      change CStarMatrix.ofMatrix (cut (φ₀ (star x))) = CStarMatrix.ofMatrix (cut (φ₀ x))ᴴ
      rw [hφ₀_star x (hW_eq ▸ hF_sub_W x (hF_all hx)), hcut_star]
    rw [hst, sub_self, matrixTracialL2NormSq_zero, Real.sqrt_zero]; exact hε
  · intro x hx
    change ‖CStarMatrix.normalizedTrace K₁ (CStarMatrix.ofMatrix (cut (φ₀ x))) - τ x‖ < ε
    rw [CStarMatrix.normalizedTrace_apply, CStarMatrix.ofMatrix.symm_apply_apply]
    have h1 := hcut_tr_err (φ₀ x) C_op (hφ₀_op (hF_all hx))
    have h2 := hφ₀_tr (hF_all hx)
    have htri : ‖(K₁ : ℂ)⁻¹ * (cut (φ₀ x)).trace - τ x‖ ≤
        ‖(K₁ : ℂ)⁻¹ * (cut (φ₀ x)).trace - (K₀ : ℂ)⁻¹ * (φ₀ x).trace‖ +
        ‖(K₀ : ℂ)⁻¹ * (φ₀ x).trace - τ x‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le ((K₁ : ℂ)⁻¹ * (cut (φ₀ x)).trace - (K₀ : ℂ)⁻¹ * (φ₀ x).trace)
          ((K₀ : ℂ)⁻¹ * (φ₀ x).trace - τ x)
    have h3 : 3 * C_op * trL2 (1 - R) ≤ 3 * C_op * (C_rho * s) :=
      mul_le_mul_of_nonneg_left h1R_bd (mul_nonneg (by norm_num) hC_op_nn)
    linarith [htri, h1, h2, h3, htr_eps]

/-- **Tsirelson's problem implies Connes's embedding problem**: if every commuting-operator quantum
correlation is a limit of finite-dimensional tensor correlations ($C_{qa} = C_{qc}$), then every
concrete separable tracial von Neumann algebra `(M, τ)` is Connes-embeddable. -/
theorem connesEmbeddingProblem_of_tsirelsonProblem (hT : CStarAlgebra.TsirelsonProblem) :
    VonNeumannAlgebra.ConnesEmbeddingProblem := by
  rw [connesEmbeddingProblem_iff]
  intro H _ _ _ _ M τ hτ hτ_f
  exact isConnesEmbeddable_of_tsirelsonProblem hT M τ hτ hτ_f

end MainTheorem

end VonNeumannAlgebra
