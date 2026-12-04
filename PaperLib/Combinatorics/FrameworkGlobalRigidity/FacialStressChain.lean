module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.UniversalRigidity

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Iterated Borwein--Wolkowicz Facial Exposure of Universally Rigid Frameworks

This module constructs under standard Lean axioms an iterated facial-reduction chain of graph
stresses for any affinely spanning universally rigid bar-and-joint framework $(G, p)$ on
$\mathrm{Fin}\,n$ in $\mathbb{R}^d$ ($1 \le d$, $d + 2 \le n$). Repeatedly separating the centered
Gram matrix $\Gamma(p)$ from the open positive-definite slice along restricted facial subspaces via
the geometric Hahn--Banach theorem produces an orthonormal basis of $\mathrm{im}(A_p)^\perp$
partitioned into blocks on which successive stress matrices $\Omega(\omega_m)$ are block-diagonally
positive definite and strictly upper-triangularly annihilated.

## Main declarations

* `EuclideanGeometry.edgeToStress`: symmetric $G$-supported stress kernel induced by an undirected
  edge-weight vector $x \colon E(G) \to \mathbb{R}$.
* `EuclideanGeometry.isFrameworkStress_edgeToStress`: `edgeToStress G x` is a symmetric
  $G$-supported stress.
* `EuclideanGeometry.exists_facial_stress_basis`: iterated Borwein--Wolkowicz facial stress chain
  and adapted orthonormal basis of $\mathrm{im}(A_p)^\perp$ for a universally rigid framework.
-/

public section

open scoped EuclideanGeometry InnerProductSpace Matrix MatrixOrder Topology

namespace EuclideanGeometry

/-- Symmetric $G$-supported stress kernel $\omega \colon V \to V \to \mathbb{R}$ associated to an
undirected edge-weight vector $x \colon E(G) \to \mathbb{R}$. -/
noncomputable def edgeToStress {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : G.edgeSet → ℝ) (i j : V) : ℝ :=
  if h : G.Adj i j then x ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0

/-- Value of `edgeToStress G x` on an adjacent vertex pair. -/
theorem edgeToStress_of_adj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : G.edgeSet → ℝ) {i j : V} (h : G.Adj i j) :
    edgeToStress G x i j = x ⟨s(i, j), G.mem_edgeSet.mpr h⟩ := by
  simp [edgeToStress, h]

/-- Value of `edgeToStress G x` on a non-adjacent vertex pair. -/
theorem edgeToStress_of_not_adj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : G.edgeSet → ℝ) {i j : V} (h : ¬ G.Adj i j) :
    edgeToStress G x i j = 0 := by
  simp [edgeToStress, h]

/-- Every kernel of the form `edgeToStress G x` is a symmetric $G$-supported framework stress. -/
theorem isFrameworkStress_edgeToStress {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : G.edgeSet → ℝ) : IsFrameworkStress G (edgeToStress G x) := by
  refine ⟨fun i j ↦ ?_, fun i j h ↦ by simp [edgeToStress, h]⟩
  by_cases h : G.Adj i j
  · simpa [edgeToStress, h, h.symm] using congrArg x (Subtype.ext Sym2.eq_swap)
  · simp [edgeToStress, h, show ¬ G.Adj j i from fun hji ↦ h hji.symm]

section SymmConeHelpers

private def symmSpace (m : ℕ) : Submodule ℝ (Fin m × Fin m → ℝ) where
  carrier := {y | ∀ i j : Fin m, y (j, i) = y (i, j)}
  add_mem' {x y} hx hy i j := by simp [hx i j, hy i j]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx i j := by simp [hx i j]

private def toMat {m : ℕ} (y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ y (i, j)

private lemma isSymm_toMat {m : ℕ} (X : symmSpace m) : (toMat X.1).IsSymm :=
  Matrix.ext fun i j ↦ X.2 i j

private lemma continuous_finset_sum_real {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma posDef_iff_sphere_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    A.PosDef ↔
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, 0 < u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ u hu ↦ ?_, fun hpos ↦ ⟨hHerm, fun x hx ↦ ?_⟩⟩
  · have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by
      have hu0 : u = 0 := by ext i; exact congr_fun h0 i
      rw [hu0, norm_zero] at hu_norm
      norm_num at hu_norm
    simpa using hpos hu_ne
  · let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
    have hv_ne : v ≠ 0 := fun h0 ↦ hx (by simpa [v] using congrArg WithLp.ofLp h0)
    have hr_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : EuclideanSpace ℝ (Fin m) := ‖v‖⁻¹ • v
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ (ne_of_gt hr_pos)]
    have hu_pos : 0 < u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := hpos u hu_mem
    have hu_eq : u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = (‖v‖⁻¹ ^ 2) * (x ⬝ᵥ (A *ᵥ x)) := by
      have hof : u.ofLp = ‖v‖⁻¹ • x := rfl
      rw [hof, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hu_eq] at hu_pos
    have hinv_pos : 0 < ‖v‖⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hr_pos)
    rw [star_trivial]
    exact pos_of_mul_pos_right hu_pos (le_of_lt hinv_pos)

private lemma isOpen_posDef_symmSpace {m : ℕ} (hm : 0 < m) :
    IsOpen {X : symmSpace m | (toMat X.1).PosDef} := by
  rw [Metric.isOpen_iff]
  intro X hX
  let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let i₀ : Fin m := ⟨0, hm⟩
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_S : e₀ ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_eq_of_L2]
    have hsum : (∑ i : Fin m, ‖e₀ i‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [e₀, EuclideanSpace.single]
      · intro i _ hne; simp [e₀, EuclideanSpace.single, hne]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    rw [hsum, Real.sqrt_one]
  have hquad_cont : Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦
      u.ofLp ⬝ᵥ (toMat X.1 *ᵥ u.ofLp)) := by
    have heq : (fun u : EuclideanSpace ℝ (Fin m) ↦ u.ofLp ⬝ᵥ (toMat X.1 *ᵥ u.ofLp)) =
        fun u ↦ ∑ i : Fin m, ∑ j : Fin m, u i * X.1 (i, j) * u j := by
      funext u
      simp only [toMat, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    refine continuous_finset_sum_real _ _ fun i _ ↦ continuous_finset_sum_real _ _ fun j _ ↦ ?_
    exact ((PiLp.continuous_apply 2 _ i).mul continuous_const).mul (PiLp.continuous_apply 2 _ j)
  obtain ⟨u₀, hu₀_S, hu₀_min⟩ := hS_comp.exists_isMinOn ⟨e₀, he₀_S⟩ hquad_cont.continuousOn
  let μ : ℝ := u₀.ofLp ⬝ᵥ (toMat X.1 *ᵥ u₀.ofLp)
  have hμ_pos : 0 < μ := (posDef_iff_sphere_pos (isSymm_toMat X)).mp hX u₀ hu₀_S
  let δ : ℝ := μ / ((m : ℝ) ^ 2 + 1)
  have hδ_pos : 0 < δ := div_pos hμ_pos (by positivity)
  refine ⟨δ, hδ_pos, fun Y hY ↦ (posDef_iff_sphere_pos (isSymm_toMat Y)).mpr fun u hu ↦ ?_⟩
  have hdist : ‖Y.1 - X.1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hY
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hu_coord : ∀ i : Fin m, |u.ofLp i| ≤ 1 := fun i ↦ by
    rw [← Real.norm_eq_abs, ← hu_norm]
    exact PiLp.norm_apply_le u i
  have hdiff_eq : u.ofLp ⬝ᵥ (toMat Y.1 *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (toMat X.1 *ᵥ u.ofLp) =
      ∑ i : Fin m, ∑ j : Fin m, u.ofLp i * (Y.1 (i, j) - X.1 (i, j)) * u.ofLp j := by
    simp only [toMat, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hbound : ∀ i j : Fin m,
      |u.ofLp i * (Y.1 (i, j) - X.1 (i, j)) * u.ofLp j| ≤ ‖Y.1 - X.1‖ := fun i j ↦ by
    rw [abs_mul, abs_mul]
    have h1 : |Y.1 (i, j) - X.1 (i, j)| ≤ ‖Y.1 - X.1‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (Y.1 - X.1) (i, j)
    have h2 : |u.ofLp i| * |Y.1 (i, j) - X.1 (i, j)| ≤ 1 * ‖Y.1 - X.1‖ :=
      mul_le_mul (hu_coord i) h1 (abs_nonneg _) zero_le_one
    have hnorm_nn : 0 ≤ 1 * ‖Y.1 - X.1‖ := mul_nonneg zero_le_one (norm_nonneg _)
    have h3 : (|u.ofLp i| * |Y.1 (i, j) - X.1 (i, j)|) * |u.ofLp j| ≤ (1 * ‖Y.1 - X.1‖) * 1 :=
      mul_le_mul h2 (hu_coord j) (abs_nonneg _) hnorm_nn
    linarith
  have habs : |u.ofLp ⬝ᵥ (toMat Y.1 *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (toMat X.1 *ᵥ u.ofLp)| ≤
      (m : ℝ) ^ 2 * ‖Y.1 - X.1‖ := by
    rw [hdiff_eq]
    calc |∑ i : Fin m, ∑ j : Fin m, u.ofLp i * (Y.1 (i, j) - X.1 (i, j)) * u.ofLp j|
        ≤ ∑ i : Fin m, ∑ j : Fin m, |u.ofLp i * (Y.1 (i, j) - X.1 (i, j)) * u.ofLp j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, ‖Y.1 - X.1‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hbound i j
      _ = (m : ℝ) ^ 2 * ‖Y.1 - X.1‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hm_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hm)
  have hmul_lt : (m : ℝ) ^ 2 * ‖Y.1 - X.1‖ < (m : ℝ) ^ 2 * δ :=
    mul_lt_mul_of_pos_left hdist hm_pos
  have hδ_mul : (m : ℝ) ^ 2 * δ < μ := by
    have hden : 0 < (m : ℝ) ^ 2 + 1 := by positivity
    have heq_div : (m : ℝ) ^ 2 * δ = ((m : ℝ) ^ 2 * μ) / ((m : ℝ) ^ 2 + 1) := by
      dsimp only [δ]; ring
    rw [heq_div, div_lt_iff₀ hden]
    linarith
  have hmin_u : μ ≤ u.ofLp ⬝ᵥ (toMat X.1 *ᵥ u.ofLp) := hu₀_min hu
  have hsub := neg_le_abs (u.ofLp ⬝ᵥ (toMat Y.1 *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (toMat X.1 *ᵥ u.ofLp))
  linarith

private lemma posDef_add_posSemidef_smul {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    (t • A + ε • B).PosDef := by
  have hAsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.1
  have hBsymm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.1
  rw [posDef_iff_sphere_pos ((hAsymm.smul t).add (hBsymm.smul ε))]
  intro u hu
  have h1 : 0 ≤ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    simpa using hA.dotProduct_mulVec_nonneg u.ofLp
  have h2 : 0 < u.ofLp ⬝ᵥ (B *ᵥ u.ofLp) := (posDef_iff_sphere_pos hBsymm).mp hB u hu
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  nlinarith

end SymmConeHelpers

section SingleFacialStep

private lemma sum_edgeToStress_pair {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (x : G.edgeSet → ℝ) (g : V → V → ℝ) (hg : ∀ i j, g i j = g j i) :
    ∑ i : V, ∑ j : V, edgeToStress G x i j * g i j =
      2 * ∑ e : G.edgeSet, x e * Sym2.lift ⟨g, hg⟩ e.1 := by
  classical
  let f : G.edgeSet → ℝ := fun e ↦ x e * Sym2.lift ⟨g, hg⟩ e.1
  have h1 : ∑ i : V, ∑ j : V, edgeToStress G x i j * g i j =
      ∑ e : G.edgeSet, ∑ ij : V × V,
        if G.Adj ij.1 ij.2 ∧ s(ij.1, ij.2) = e.1 then f e else 0 := by
    rw [← Fintype.sum_prod_type', Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases h : G.Adj ij.1 ij.2
    · simp only [edgeToStress, h, ↓reduceDIte, true_and]
      rw [Finset.sum_eq_single ⟨s(ij.1, ij.2), G.mem_edgeSet.mpr h⟩]
      · simp [f]
      · exact fun _ _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ (hne (Subtype.ext heq.symm)).elim
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    · simp [edgeToStress, h]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.inductionOn with | _ a b =>
  have hab : G.Adj a b := he
  have hset : (Finset.univ.filter fun ij : V × V ↦ G.Adj ij.1 ij.2 ∧ s(ij.1, ij.2) = s(a, b)) =
      {(a, b), (b, a)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
    exact ⟨And.right, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨hab, Or.inl ⟨rfl, rfl⟩⟩)
      fun ⟨rfl, rfl⟩ ↦ ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩⟩
  rw [← Finset.sum_filter, hset, Finset.sum_const,
    Finset.card_pair fun h ↦ hab.ne (Prod.mk.inj h).1, nsmul_eq_mul, Nat.cast_ofNat]

private lemma dotProduct_mulVec_of_isSymm {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : Ω.IsSymm) (u v : Fin n → ℝ) :
    u ⬝ᵥ (Ω *ᵥ v) = v ⬝ᵥ (Ω *ᵥ u) := by
  calc u ⬝ᵥ (Ω *ᵥ v) = (u ᵥ* Ω) ⬝ᵥ v := Matrix.dotProduct_mulVec u Ω v
    _ = (Ωᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = v ⬝ᵥ (Ω *ᵥ u) := by rw [hΩ.eq, dotProduct_comm]

private lemma sum_edgeToStress_gram_diff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (x : G.edgeSet → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm) :
    ∑ e : G.edgeSet, x e * Sym2.lift ⟨fun i j ↦ X i i + X j j - 2 * X i j,
      fun i j ↦ by
        dsimp only
        rw [show X j i = X i j from congr_fun (congr_fun hX i) j]
        ring⟩ e.1 =
      (stressMatrix (edgeToStress G x) * X).trace := by
  let ω := edgeToStress G x
  have hfs : IsFrameworkStress G ω := isFrameworkStress_edgeToStress G x
  have hpair := sum_edgeToStress_pair G x
    (fun i j ↦ X i i + X j j - 2 * X i j)
    (fun i j ↦ by
      rw [show X j i = X i j from congr_fun (congr_fun hX i) j]
      ring)
  have hsum_ω : ∑ i : Fin n, ∑ j : Fin n, ω i j * (X i i + X j j - 2 * X i j) =
      2 * (stressMatrix ω * X).trace := by
    have hs1 : ∑ i : Fin n, ∑ j : Fin n, ω i j * X i i =
        ∑ i : Fin n, stressMatrix ω i i * X i i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, stressMatrix_apply_diag_of_diag_zero (hfs.diag_eq_zero i)]
    have hs2 : ∑ i : Fin n, ∑ j : Fin n, ω i j * X j j =
        ∑ j : Fin n, stressMatrix ω j j * X j j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : ∑ i : Fin n, ω i j * X j j = ∑ i : Fin n, ω j i * X j j :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hfs.symm i j]
      rw [hsym, ← Finset.sum_mul, stressMatrix_apply_diag_of_diag_zero (hfs.diag_eq_zero j)]
    have hs3 : ∑ i : Fin n, ∑ j : Fin n, (-ω i j) * X i j =
        (∑ i : Fin n, ∑ j : Fin n, stressMatrix ω i j * X i j) -
        ∑ i : Fin n, stressMatrix ω i i * X i i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (-ω i j) * X i j) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ stressMatrix ω i j * X i j)
          (Finset.mem_univ i)]
      have hdiag0 : (-ω i i) * X i i = 0 := by rw [hfs.diag_eq_zero i, neg_zero, zero_mul]
      have hoff : ∑ j ∈ Finset.univ.erase i, (-ω i j) * X i j =
          ∑ j ∈ Finset.univ.erase i, stressMatrix ω i j * X i j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [stressMatrix_apply_of_ne ω (Finset.ne_of_mem_erase hj).symm]
      rw [hdiag0, hoff]
      ring
    have hlin : ∑ i : Fin n, ∑ j : Fin n, ω i j * (X i i + X j j - 2 * X i j) =
        (∑ i : Fin n, ∑ j : Fin n, ω i j * X i i) +
        (∑ i : Fin n, ∑ j : Fin n, ω i j * X j j) +
        2 * ∑ i : Fin n, ∑ j : Fin n, (-ω i j) * X i j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have htr : (stressMatrix ω * X).trace =
        ∑ i : Fin n, ∑ j : Fin n, stressMatrix ω i j * X i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [show X j i = X i j from congr_fun (congr_fun hX i) j]
    rw [hlin, hs1, hs2, hs3, ← htr]
    ring
  linarith

private lemma zero_of_centered_gram_diff_zero {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hzero_row : ∀ i : Fin n, ∑ j : Fin n, M i j = 0)
    (hdiff : ∀ i j : Fin n, M i i + M j j - 2 * M i j = 0) : M = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hrow_sum : ∀ i : Fin n, (n : ℝ) * M i i + ∑ j : Fin n, M j j = 0 := fun i ↦ by
    have hs : ∑ j : Fin n, (M i i + M j j - 2 * M i j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hdiff i j
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hzero_row i,
      mul_zero, sub_zero] at hs
    exact hs
  have htr_zero : ∑ i : Fin n, M i i = 0 := by
    have hs : ∑ i : Fin n, ((n : ℝ) * M i i + ∑ j : Fin n, M j j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hrow_sum i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    have h2 : (2 * (n : ℝ)) * ∑ i : Fin n, M i i = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (by positivity)
  have hdiag_zero : ∀ i : Fin n, M i i = 0 := fun i ↦ by
    have hi := hrow_sum i
    rw [htr_zero, add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left hn_ne
  ext i j
  rw [Matrix.zero_apply]
  have hij := hdiff i j
  rw [hdiag_zero i, hdiag_zero j] at hij
  linarith

private lemma psd_gram_dist_eq_of_isUniversallyRigid {n d : ℕ}
    {G : SimpleGraph (Fin n)} {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hur : IsUniversallyRigid G p) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef)
    (hedge : ∀ ⦃i j : Fin n⦄, G.Adj i j → X i i + X j j - 2 * X i j = ‖p i - p j‖ ^ 2) :
    ∀ i j : Fin n, X i i + X j j - 2 * X i j = ‖p i - p j‖ ^ 2 := by
  let C : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt X)ᵀ
  have hC_sq : Cᵀ * C = X := by
    dsimp only [C]
    rw [Matrix.transpose_transpose]
    exact hX.sqrt_mul_transpose_sqrt
  let q : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (fun k ↦ C k i)
  have hq_dist_sq : ∀ i j : Fin n, ‖q i - q j‖ ^ 2 = X i i + X j j - 2 * X i j := fun i j ↦ by
    have hentry : ∀ a b : Fin n, ∑ k : Fin n, C k a * C k b = X a b := fun a b ↦ by
      rw [← hC_sq, Matrix.mul_apply]; rfl
    rw [EuclideanSpace.norm_sq_eq]
    simp only [q, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hexp : ∑ k : Fin n, (C k i - C k j) ^ 2 =
        (∑ k : Fin n, C k i * C k i) + (∑ k : Fin n, C k j * C k j) -
        2 * (∑ k : Fin n, C k i * C k j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp, hentry i i, hentry j j, hentry i j]
  have hequiv : AreFrameworkEquivalent G p q := fun i j hij ↦ by
    have hsq : ‖p i - p j‖ ^ 2 = ‖q i - q j‖ ^ 2 := by rw [hq_dist_sq, hedge hij]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hcong := hur n q hequiv
  intro i j
  rw [← hq_dist_sq i j, hcong i j]

private noncomputable def affineEvalSubspace {n d : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin d)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (LinearMap.range (stressAffineEvalMap p)).comap (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

private lemma single_facial_step {n d : ℕ} (hd : 1 ≤ d) (hn : d + 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hur : IsUniversallyRigid G p)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hA_le : affineEvalSubspace p ≤ U)
    (hU_gt : d + 1 < Module.finrank ℝ U) :
    ∃ x : G.edgeSet → ℝ,
      let Ω := stressMatrix (edgeToStress G x)
      (∀ u ∈ U, 0 ≤ u.ofLp ⬝ᵥ (Ω *ᵥ u.ofLp)) ∧
      (∃ u₀ ∈ U, 0 < u₀.ofLp ⬝ᵥ (Ω *ᵥ u₀.ofLp)) ∧
      (∀ v ∈ affineEvalSubspace p, ∀ u ∈ U, u.ofLp ⬝ᵥ (Ω *ᵥ v.ofLp) = 0) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn_pos)
  let E := EuclideanSpace ℝ (Fin n)
  let ones_E : E := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hones_A : ones_E ∈ affineEvalSubspace p := ⟨(0, 1), funext fun _ ↦ by simp [ones_E]⟩
  have hones_U : ones_E ∈ U := hA_le hones_A
  have hones_norm_sq : ⟪ones_E, ones_E⟫_ℝ = (n : ℝ) := by
    rw [PiLp.inner_apply]
    simp [ones_E]
  have hones_ne : ones_E ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hones_norm_sq
    exact hn_ne hones_norm_sq.symm
  let U_cent : Submodule ℝ E := (ℝ ∙ ones_E)ᗮ ⊓ U
  have hspan_ones_le : (ℝ ∙ ones_E) ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr hones_U
  have hdim_Ucent : 1 + Module.finrank ℝ U_cent = Module.finrank ℝ U := by
    have hd1 := Submodule.finrank_add_inf_finrank_orthogonal hspan_ones_le
    rwa [finrank_span_singleton hones_ne] at hd1
  let m : ℕ := Module.finrank ℝ U_cent
  have hd_lt_m : d < m := by omega
  have hm_pos : 0 < m := by omega
  let p_bar : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, p i
  let c_vec : Fin d → E := fun s ↦ WithLp.toLp 2 (fun i : Fin n ↦ p i s - p_bar s)
  have hc_mem_A : ∀ s : Fin d, c_vec s ∈ affineEvalSubspace p := fun s ↦ by
    let proj_s : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj s : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap
    refine ⟨(proj_s, -p_bar s), funext fun i ↦ ?_⟩
    simp [c_vec, proj_s, sub_eq_add_neg]
  have hc_orth_ones : ∀ s : Fin d, c_vec s ∈ (ℝ ∙ ones_E)ᗮ := fun s ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
    simp only [ones_E, c_vec, RCLike.inner_apply, conj_trivial, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpbar_s : p_bar s = (n : ℝ)⁻¹ * ∑ i : Fin n, p i s := by
      simp [p_bar, WithLp.ofLp_sum, Finset.sum_apply]
    rw [hpbar_s, mul_inv_cancel_left₀ hn_ne, sub_self]
  have hc_Ucent : ∀ s : Fin d, c_vec s ∈ U_cent := fun s ↦
    ⟨hc_orth_ones s, hA_le (hc_mem_A s)⟩
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin m) ℝ U_cent) := ⟨stdOrthonormalBasis ℝ U_cent⟩
  let B : Matrix (Fin m) (Fin n) ℝ := fun α i ↦ (b α).1 i
  have hBBt : B * Bᵀ = 1 := by
    ext α β
    have h1 := orthonormal_iff_ite.mp b.orthonormal α β
    rw [Submodule.coe_inner, PiLp.inner_apply] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply]
    simp only [B, RCLike.inner_apply, conj_trivial]
    ring
  have hB_ones : B *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
    ext α
    have horth : ⟪ones_E, (b α).1⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b α).2.1
    rw [PiLp.inner_apply] at horth
    simpa [B, ones_E, Matrix.mulVec, dotProduct] using horth
  have hBtB_u : ∀ u : E, u ∈ U_cent → Bᵀ *ᵥ (B *ᵥ u.ofLp) = u.ofLp := fun u hu ↦ by
    have hrepr := congrArg (fun v : U_cent ↦ v.1.ofLp) (b.sum_repr' ⟨u, hu⟩)
    ext i
    have hi := congr_fun hrepr i
    have hlhs : (↑(∑ α : Fin m, ⟪b α, ⟨u, hu⟩⟫_ℝ • b α) : E).ofLp i =
        (Bᵀ *ᵥ (B *ᵥ u.ofLp)) i := by
      rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [SetLike.val_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_inner, PiLp.inner_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      have hinner : (∑ j : Fin n, u.ofLp j * (b α).1.ofLp j) =
          ∑ j : Fin n, B α j * u.ofLp j :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp only [RCLike.inner_apply, conj_trivial, hinner, B]
      ring
    exact hlhs.symm.trans hi
  let y : Fin d → Fin m → ℝ := fun s ↦ B *ᵥ (c_vec s).ofLp
  have hBt_y : ∀ s : Fin d, Bᵀ *ᵥ y s = (c_vec s).ofLp := fun s ↦ hBtB_u (c_vec s) (hc_Ucent s)
  let Y₀_sym : symmSpace m :=
    ⟨fun αβ ↦ ∑ s : Fin d, y s αβ.1 * y s αβ.2, fun α β ↦
      Finset.sum_congr rfl fun s _ ↦ mul_comm _ _⟩
  have hY₀_psd : (toMat Y₀_sym.1).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_toMat Y₀_sym)) fun v ↦ ?_
    have heq : star v ⬝ᵥ (toMat Y₀_sym.1 *ᵥ v) = ∑ s : Fin d, (∑ α : Fin m, v α * y s α) ^ 2 := by
      calc star v ⬝ᵥ (toMat Y₀_sym.1 *ᵥ v)
          = ∑ α : Fin m, ∑ β : Fin m, ∑ s : Fin d, v α * (y s α * y s β * v β) := by
            simp only [toMat, Y₀_sym, star_trivial, dotProduct, Matrix.mulVec]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ α : Fin m, ∑ s : Fin d, ∑ β : Fin m, v α * (y s α * y s β * v β) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ s : Fin d, ∑ α : Fin m, ∑ β : Fin m, v α * (y s α * y s β * v β) :=
            Finset.sum_comm
        _ = ∑ s : Fin d, (∑ α : Fin m, v α * y s α) ^ 2 :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _
  have hBtY₀B : ∀ i j : Fin n,
      (Bᵀ * toMat Y₀_sym.1 * B) i j = ⟪p i - p_bar, p j - p_bar⟫_ℝ := fun i j ↦ by
    have hlhs : (Bᵀ * toMat Y₀_sym.1 * B) i j =
        ∑ s : Fin d, (Bᵀ *ᵥ y s) i * (Bᵀ *ᵥ y s) j := by
      calc (Bᵀ * toMat Y₀_sym.1 * B) i j
          = ∑ β : Fin m, ∑ α : Fin m, ∑ s : Fin d, B α i * y s α * (B β j * y s β) := by
            simp only [toMat, Y₀_sym, Matrix.mul_apply, Matrix.transpose_apply]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ β : Fin m, ∑ s : Fin d, ∑ α : Fin m, B α i * y s α * (B β j * y s β) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ s : Fin d, ∑ β : Fin m, ∑ α : Fin m, B α i * y s α * (B β j * y s β) :=
            Finset.sum_comm
        _ = ∑ s : Fin d, (Bᵀ *ᵥ y s) i * (Bᵀ *ᵥ y s) j :=
            Finset.sum_congr rfl fun _ _ ↦ by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
    rw [hlhs]
    simp_rw [hBt_y]
    simp [c_vec, PiLp.inner_apply, mul_comm]
  have hBtYB_symm : ∀ Y : symmSpace m, (Bᵀ * toMat Y.1 * B).IsSymm := fun Y ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_toMat Y).eq, Matrix.mul_assoc]
  let L_edge : symmSpace m →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet :=
    { toFun := fun Y ↦ WithLp.toLp 2 fun e : G.edgeSet ↦
        Sym2.lift ⟨fun i j ↦
          (Bᵀ * toMat Y.1 * B) i i + (Bᵀ * toMat Y.1 * B) j j - 2 * (Bᵀ * toMat Y.1 * B) i j,
          fun i j ↦ by
            dsimp only
            rw [(hBtYB_symm Y).apply j i]
            ring⟩ e.1
      map_add' := fun Y₁ Y₂ ↦ by
        ext ⟨e, he⟩
        induction e using Sym2.inductionOn with | _ i j =>
        have hadd : toMat (Y₁ + Y₂).1 = toMat Y₁.1 + toMat Y₂.1 := rfl
        simp only [Sym2.lift_mk, PiLp.add_apply, hadd, Matrix.mul_add, Matrix.add_mul,
          Matrix.add_apply]
        ring
      map_smul' := fun r Y ↦ by
        ext ⟨e, he⟩
        induction e using Sym2.inductionOn with | _ i j =>
        have hsmul : toMat (r • Y).1 = r • toMat Y.1 := rfl
        simp only [Sym2.lift_mk, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, hsmul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
        ring }
  -- Primal uniqueness: no Y₁ ∈ symmSpace m with (toMat Y₁.1).PosDef has L_edge Y₁ = L_edge Y₀_sym.
  have hno_posDef_fiber : ∀ Y₁ : symmSpace m, (toMat Y₁.1).PosDef → L_edge Y₁ ≠ L_edge Y₀_sym := by
    intro Y₁ hY₁_pd hL_eq
    let X₁ : Matrix (Fin n) (Fin n) ℝ := Bᵀ * toMat Y₁.1 * B
    have hX₁_psd : X₁.PosSemidef := by
      have hconj : Bᴴ = Bᵀ := by ext i α; simp
      rw [show X₁ = Bᴴ * toMat Y₁.1 * B by rw [hconj]]
      exact hY₁_pd.posSemidef.conjTranspose_mul_mul_same B
    have hedge : ∀ ⦃i j : Fin n⦄, G.Adj i j →
        X₁ i i + X₁ j j - 2 * X₁ i j = ‖p i - p j‖ ^ 2 := fun i j hij ↦ by
      have he := congrArg (fun v : EuclideanSpace ℝ G.edgeSet ↦
        v ⟨s(i, j), G.mem_edgeSet.mpr hij⟩) hL_eq
      simp only [L_edge, LinearMap.coe_mk, AddHom.coe_mk, Sym2.lift_mk] at he
      have hY₀_ij : (Bᵀ * toMat Y₀_sym.1 * B) i i + (Bᵀ * toMat Y₀_sym.1 * B) j j -
          2 * (Bᵀ * toMat Y₀_sym.1 * B) i j = ‖p i - p j‖ ^ 2 := by
        rw [hBtY₀B i i, hBtY₀B j j, hBtY₀B i j, show p i - p j = (p i - p_bar) - (p j - p_bar) by
          abel, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      change X₁ i i + X₁ j j - 2 * X₁ i j = _ at he
      linarith
    have hall_ij := psd_gram_dist_eq_of_isUniversallyRigid hur hX₁_psd hedge
    let M_diff : Matrix (Fin n) (Fin n) ℝ := Bᵀ * (toMat Y₁.1 - toMat Y₀_sym.1) * B
    have hM_row : ∀ i : Fin n, ∑ j : Fin n, M_diff i j = 0 := fun i ↦ by
      have hmv : (M_diff *ᵥ fun _ : Fin n ↦ (1 : ℝ)) i = 0 := by
        dsimp only [M_diff]
        rw [← Matrix.mulVec_mulVec, hB_ones, Matrix.mulVec_zero, Pi.zero_apply]
      simpa [Matrix.mulVec, dotProduct] using hmv
    have hM_diff_zero : ∀ i j : Fin n, M_diff i i + M_diff j j - 2 * M_diff i j = 0 := fun i j ↦ by
      have hY₀_ij : (Bᵀ * toMat Y₀_sym.1 * B) i i + (Bᵀ * toMat Y₀_sym.1 * B) j j -
          2 * (Bᵀ * toMat Y₀_sym.1 * B) i j = ‖p i - p j‖ ^ 2 := by
        rw [hBtY₀B i i, hBtY₀B j j, hBtY₀B i j, show p i - p j = (p i - p_bar) - (p j - p_bar) by
          abel, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      have hsub : M_diff = X₁ - Bᵀ * toMat Y₀_sym.1 * B := by
        dsimp only [M_diff, X₁]
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub]
      simp only [Matrix.sub_apply]
      linarith [hall_ij i j, hY₀_ij]
    have hM0 : M_diff = 0 := zero_of_centered_gram_diff_zero hn_pos hM_row hM_diff_zero
    have hY_eq : toMat Y₁.1 = toMat Y₀_sym.1 := by
      have h1 : B * M_diff * Bᵀ = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]
      dsimp only [M_diff] at h1
      have h2 : B * (Bᵀ * (toMat Y₁.1 - toMat Y₀_sym.1) * B) * Bᵀ =
          (B * Bᵀ) * (toMat Y₁.1 - toMat Y₀_sym.1) * (B * Bᵀ) := by
        simp only [Matrix.mul_assoc]
      rw [h2, hBBt, Matrix.one_mul, Matrix.mul_one] at h1
      exact sub_eq_zero.mp h1
    -- Contradiction: ker(v ↦ (v ⬝ᵥ y s)_s) ≠ ⊥ since d < m, yet toMat Y₁.1 is PosDef.
    let yMap : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun v s ↦ v ⬝ᵥ y s
        map_add' := fun v₁ v₂ ↦ funext fun s ↦ add_dotProduct v₁ v₂ (y s)
        map_smul' := fun r v ↦ funext fun s ↦ smul_dotProduct r v (y s) }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker yMap) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker yMap
      have hr_le : Module.finrank ℝ (LinearMap.range yMap) ≤ d :=
        (Submodule.finrank_le (LinearMap.range yMap)).trans (by simp)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      omega
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := LinearMap.ker yMap) (fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega)
    have hv₀_pd : 0 < star v₀ ⬝ᵥ (toMat Y₁.1 *ᵥ v₀) := hY₁_pd.dotProduct_mulVec_pos hv₀_ne
    rw [hY_eq] at hv₀_pd
    have hv₀_zero : star v₀ ⬝ᵥ (toMat Y₀_sym.1 *ᵥ v₀) = 0 := by
      have hy0 : ∀ s : Fin d, v₀ ⬝ᵥ y s = 0 :=
        fun s ↦ congr_fun (LinearMap.mem_ker.mp hv₀_mem) s
      simp only [toMat, Y₀_sym, star_trivial, dotProduct, Matrix.mulVec]
      have heq : ∑ α : Fin m, v₀ α * ∑ β : Fin m, (∑ s : Fin d, y s α * y s β) * v₀ β =
          ∑ s : Fin d, (v₀ ⬝ᵥ y s) * (v₀ ⬝ᵥ y s) := by
        calc ∑ α : Fin m, v₀ α * ∑ β : Fin m, (∑ s : Fin d, y s α * y s β) * v₀ β
            = ∑ α : Fin m, ∑ β : Fin m, ∑ s : Fin d, v₀ α * y s α * (v₀ β * y s β) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by
                  rw [Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ α : Fin m, ∑ s : Fin d, ∑ β : Fin m, v₀ α * y s α * (v₀ β * y s β) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s : Fin d, ∑ α : Fin m, ∑ β : Fin m, v₀ α * y s α * (v₀ β * y s β) :=
              Finset.sum_comm
          _ = ∑ s : Fin d, (v₀ ⬝ᵥ y s) * (v₀ ⬝ᵥ y s) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                simp only [dotProduct, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      rw [heq]
      exact Finset.sum_eq_zero fun s _ ↦ by rw [hy0 s, mul_zero]
    linarith
  -- Separate z_p from the open convex image S_open in R_sub := range L_edge.
  let R_sub : Submodule ℝ (EuclideanSpace ℝ G.edgeSet) := LinearMap.range L_edge
  let f_surj : symmSpace m →L[ℝ] R_sub := L_edge.rangeRestrict.toContinuousLinearMap
  have hf_range : f_surj.range = ⊤ := by
    ext z
    simp only [LinearMap.mem_range, Submodule.mem_top, iff_true]
    obtain ⟨Y, hY⟩ := z.2
    exact ⟨Y, Subtype.ext hY⟩
  obtain ⟨sect, hsect⟩ := f_surj.exists_rightInverse_of_surjective hf_range
  have hL_sect : ∀ z : R_sub, L_edge (sect z) = z.1 := fun z ↦
    congrArg Subtype.val (ContinuousLinearMap.ext_iff.mp hsect z)
  let S_open : Set R_sub := {z : R_sub | ∃ Y : symmSpace m, (toMat Y.1).PosDef ∧ L_edge Y = z.1}
  have hS_open : IsOpen S_open := by
    rw [isOpen_iff_mem_nhds]
    rintro z₀ ⟨Y₁, hY₁_pd, hL_Y₁⟩
    let g_cont : R_sub → symmSpace m := fun z ↦ Y₁ + sect (z - z₀)
    have hg_cont : Continuous g_cont :=
      continuous_const.add (sect.continuous.comp (continuous_id.sub continuous_const))
    have hg_z₀ : g_cont z₀ = Y₁ := by simp [g_cont]
    have hnhds : g_cont ⁻¹' {Y : symmSpace m | (toMat Y.1).PosDef} ∈ 𝓝 z₀ :=
      ((isOpen_posDef_symmSpace hm_pos).preimage hg_cont).mem_nhds (by simpa [hg_z₀] using hY₁_pd)
    refine Filter.mem_of_superset hnhds fun z hz ↦ ⟨g_cont z, hz, ?_⟩
    dsimp only [g_cont]
    rw [map_add, hL_Y₁, hL_sect, Submodule.coe_sub, add_sub_cancel]
  have hS_conv : Convex ℝ S_open := by
    rintro z₁ ⟨Y₁, hY₁, hL₁⟩ z₂ ⟨Y₂, hY₂, hL₂⟩ a b ha hb hab
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using ⟨Y₂, hY₂, hL₂⟩
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      refine ⟨b • Y₂ + a • Y₁, ?_, ?_⟩
      · have hmat : toMat (b • Y₂ + a • Y₁).1 = b • toMat Y₂.1 + a • toMat Y₁.1 := rfl
        rw [hmat]
        exact posDef_add_posSemidef_smul hY₂.posSemidef hY₁ hb ha_pos
      · rw [map_add, map_smul, map_smul, hL₁, hL₂, add_comm]
        rfl
  let z_p : R_sub := ⟨L_edge Y₀_sym, ⟨Y₀_sym, rfl⟩⟩
  have hzp_not_mem : z_p ∉ S_open := fun ⟨Y₁, hY₁_pd, hL₁⟩ ↦ hno_posDef_fiber Y₁ hY₁_pd hL₁
  obtain ⟨φ₀, hφ₀⟩ := geometric_hahn_banach_open_point hS_conv hS_open hzp_not_mem
  let φ : R_sub →ₗ[ℝ] ℝ := -φ₀.toLinearMap
  have hφ_lt : ∀ z ∈ S_open, φ z_p < φ z := fun z hz ↦ by
    have hlt := hφ₀ z hz
    dsimp only [φ, LinearMap.neg_apply, ContinuousLinearMap.coe_coe]
    linarith
  let x : G.edgeSet → ℝ := fun e ↦
    φ (R_sub.orthogonalProjectionOnto (EuclideanSpace.single e (1 : ℝ)))
  have hφ_eq : ∀ z : R_sub, φ z = ∑ e : G.edgeSet, x e * z.1 e := fun z ↦ by
    have hz_sum : z.1 = ∑ e : G.edgeSet, z.1 e • EuclideanSpace.single e (1 : ℝ) := by
      ext e'
      simp [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, EuclideanSpace.single,
        Pi.single_apply]
    have hproj : R_sub.orthogonalProjectionOnto z.1 = z :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z
    conv_lhs => rw [← hproj, hz_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul]
    dsimp only [x]
    ring
  let Ω : Matrix (Fin n) (Fin n) ℝ := stressMatrix (edgeToStress G x)
  let Ω_B : Matrix (Fin m) (Fin m) ℝ := B * Ω * Bᵀ
  have hΩ_symm : Ω.IsSymm := (isFrameworkStress_edgeToStress G x).isSymm_stressMatrix
  have hΩB_symm : Ω_B.IsSymm := by
    dsimp only [Ω_B]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hΩ_symm.eq, Matrix.mul_assoc]
  have hφ_trace : ∀ Y : symmSpace m, φ ⟨L_edge Y, ⟨Y, rfl⟩⟩ = (Ω_B * toMat Y.1).trace :=
    fun Y ↦ by
      rw [hφ_eq ⟨L_edge Y, ⟨Y, rfl⟩⟩]
      have h1 := sum_edgeToStress_gram_diff G x (Bᵀ * toMat Y.1 * B) (hBtYB_symm Y)
      exact h1.trans (by
        rw [← Matrix.mul_assoc (stressMatrix (edgeToStress G x)) (Bᵀ * toMat Y.1) B,
          Matrix.trace_mul_comm _ B]
        simp only [Ω_B, Ω, Matrix.mul_assoc])
  let I_sym : symmSpace m :=
    ⟨fun αβ ↦ if αβ.1 = αβ.2 then 1 else 0, fun α β ↦ by simp [eq_comm]⟩
  have htoMat_I : toMat I_sym.1 = 1 := by
    ext α β; simp [toMat, I_sym, Matrix.one_apply]
  have hI_pd : (toMat I_sym.1).PosDef := by rw [htoMat_I]; exact Matrix.PosDef.one
  have htr_ΩB_pos : 0 < Ω_B.trace := by
    let Y_test : symmSpace m := Y₀_sym + I_sym
    have hmat : toMat Y_test.1 = (1 : ℝ) • toMat Y₀_sym.1 + (1 : ℝ) • toMat I_sym.1 := by
      ext α β; simp [toMat, Y_test]
    have hpd : (toMat Y_test.1).PosDef := by
      rw [hmat]
      exact posDef_add_posSemidef_smul hY₀_psd hI_pd zero_le_one zero_lt_one
    have hlt := hφ_lt ⟨L_edge Y_test, ⟨Y_test, rfl⟩⟩ ⟨Y_test, hpd, rfl⟩
    change φ ⟨L_edge Y₀_sym, ⟨Y₀_sym, rfl⟩⟩ < φ ⟨L_edge Y_test, ⟨Y_test, rfl⟩⟩ at hlt
    rw [hφ_trace Y₀_sym, hφ_trace Y_test] at hlt
    have htr_add : (Ω_B * toMat Y_test.1).trace = (Ω_B * toMat Y₀_sym.1).trace + Ω_B.trace := by
      have hm_eq : toMat Y_test.1 = toMat Y₀_sym.1 + 1 := by
        rw [← htoMat_I]; rfl
      rw [hm_eq, Matrix.mul_add, Matrix.trace_add, Matrix.mul_one]
    linarith
  have hΩB_psd : Ω_B.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hΩB_symm) fun v ↦ ?_
    let V_sym : symmSpace m := ⟨fun αβ ↦ v αβ.1 * v αβ.2, fun _ _ ↦ mul_comm _ _⟩
    have hV_psd : (toMat V_sym.1).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_toMat V_sym)) fun u ↦ ?_
      have heq : star u ⬝ᵥ (toMat V_sym.1 *ᵥ u) = (∑ α : Fin m, u α * v α) ^ 2 := by
        simp only [toMat, V_sym, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ ↦ by ring
      rw [heq]
      exact sq_nonneg _
    have htr_V : (Ω_B * toMat V_sym.1).trace = star v ⬝ᵥ (Ω_B *ᵥ v) := by
      simp only [toMat, V_sym, star_trivial, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    by_contra hneg
    push Not at hneg
    let t : ℝ := (|(Ω_B * toMat Y₀_sym.1).trace| + Ω_B.trace + 1) / (-(star v ⬝ᵥ (Ω_B *ᵥ v)))
    have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
    let Y_t : symmSpace m := t • V_sym + I_sym
    have hYt_pd : (toMat Y_t.1).PosDef := by
      have hmat : toMat Y_t.1 = t • toMat V_sym.1 + (1 : ℝ) • toMat I_sym.1 := by
        ext α β; simp [toMat, Y_t]
      rw [hmat]
      exact posDef_add_posSemidef_smul hV_psd hI_pd (le_of_lt ht_pos) zero_lt_one
    have hlt := hφ_lt ⟨L_edge Y_t, ⟨Y_t, rfl⟩⟩ ⟨Y_t, hYt_pd, rfl⟩
    change φ ⟨L_edge Y₀_sym, ⟨Y₀_sym, rfl⟩⟩ < φ ⟨L_edge Y_t, ⟨Y_t, rfl⟩⟩ at hlt
    rw [hφ_trace Y₀_sym, hφ_trace Y_t] at hlt
    have htr_Yt : (Ω_B * toMat Y_t.1).trace =
        t * (star v ⬝ᵥ (Ω_B *ᵥ v)) + Ω_B.trace := by
      have hm_eq : toMat Y_t.1 = t • toMat V_sym.1 + 1 := by
        rw [← htoMat_I]; rfl
      rw [hm_eq, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, htr_V, Matrix.mul_one]
    rw [htr_Yt] at hlt
    have hmul : t * (-(star v ⬝ᵥ (Ω_B *ᵥ v))) =
        |(Ω_B * toMat Y₀_sym.1).trace| + Ω_B.trace + 1 :=
      div_mul_cancel₀ _ (by linarith)
    have habs_le := neg_abs_le ((Ω_B * toMat Y₀_sym.1).trace)
    linarith
  have htr_Y₀_eq : (Ω_B * toMat Y₀_sym.1).trace = ∑ s : Fin d, star (y s) ⬝ᵥ (Ω_B *ᵥ y s) := by
    calc (Ω_B * toMat Y₀_sym.1).trace
        = ∑ α : Fin m, ∑ β : Fin m, ∑ s : Fin d, Ω_B α β * (y s β * y s α) := by
          simp only [toMat, Y₀_sym, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ α : Fin m, ∑ s : Fin d, ∑ β : Fin m, Ω_B α β * (y s β * y s α) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ s : Fin d, ∑ α : Fin m, ∑ β : Fin m, Ω_B α β * (y s β * y s α) :=
          Finset.sum_comm
      _ = ∑ s : Fin d, star (y s) ⬝ᵥ (Ω_B *ᵥ y s) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have htr_Y₀_zero : (Ω_B * toMat Y₀_sym.1).trace = 0 := by
    have hnn : 0 ≤ (Ω_B * toMat Y₀_sym.1).trace := by
      rw [htr_Y₀_eq]
      exact Finset.sum_nonneg fun s _ ↦ hΩB_psd.dotProduct_mulVec_nonneg (y s)
    by_contra hne
    have hpos : 0 < (Ω_B * toMat Y₀_sym.1).trace := lt_of_le_of_ne hnn (Ne.symm hne)
    let ε : ℝ := (Ω_B * toMat Y₀_sym.1).trace / (4 * Ω_B.trace)
    have hε_pos : 0 < ε := div_pos hpos (by linarith)
    let Y_half : symmSpace m := (1 / 2 : ℝ) • Y₀_sym + ε • I_sym
    have hYhalf_pd : (toMat Y_half.1).PosDef :=
      posDef_add_posSemidef_smul hY₀_psd hI_pd (by norm_num) hε_pos
    have hlt := hφ_lt ⟨L_edge Y_half, ⟨Y_half, rfl⟩⟩ ⟨Y_half, hYhalf_pd, rfl⟩
    change φ ⟨L_edge Y₀_sym, ⟨Y₀_sym, rfl⟩⟩ < φ ⟨L_edge Y_half, ⟨Y_half, rfl⟩⟩ at hlt
    rw [hφ_trace Y₀_sym, hφ_trace Y_half] at hlt
    have htr_half : (Ω_B * toMat Y_half.1).trace =
        (1 / 2 : ℝ) * (Ω_B * toMat Y₀_sym.1).trace + ε * Ω_B.trace := by
      have hm_eq : toMat Y_half.1 = (1 / 2 : ℝ) • toMat Y₀_sym.1 + ε • 1 := by
        rw [← htoMat_I]; rfl
      rw [hm_eq, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one, smul_eq_mul, smul_eq_mul]
    rw [htr_half] at hlt
    have hε_mul : ε * Ω_B.trace = (Ω_B * toMat Y₀_sym.1).trace / 4 := by
      dsimp only [ε]
      field_simp [ne_of_gt htr_ΩB_pos]
    linarith
  have hy_ker : ∀ s : Fin d, Ω_B *ᵥ y s = 0 := fun s ↦ by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
      hΩB_psd.dotProduct_mulVec_nonneg (y s')).mp (htr_Y₀_eq ▸ htr_Y₀_zero) s (Finset.mem_univ s)
    exact hΩB_psd.dotProduct_mulVec_zero_iff.mp hall
  -- Translate Ω_B properties from U_cent to U = (ℝ ∙ ones_E) ⊕ U_cent.
  have hdecomp_U : ∀ u ∈ U, u - ((n : ℝ)⁻¹ * ⟪ones_E, u⟫_ℝ) • ones_E ∈ U_cent := fun u hu ↦ by
    refine ⟨?_, U.sub_mem hu (U.smul_mem _ hones_U)⟩
    change u - ((n : ℝ)⁻¹ * ⟪ones_E, u⟫_ℝ) • ones_E ∈ (ℝ ∙ ones_E)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, hones_norm_sq]
    field_simp [hn_ne]
    ring
  have hquad_eq : ∀ u ∈ U,
      u.ofLp ⬝ᵥ (Ω *ᵥ u.ofLp) =
        (B *ᵥ (u - ((n : ℝ)⁻¹ * ⟪ones_E, u⟫_ℝ) • ones_E).ofLp) ⬝ᵥ
          (Ω_B *ᵥ (B *ᵥ (u - ((n : ℝ)⁻¹ * ⟪ones_E, u⟫_ℝ) • ones_E).ofLp)) := fun u hu ↦ by
    let α_c : ℝ := (n : ℝ)⁻¹ * ⟪ones_E, u⟫_ℝ
    let u_c : E := u - α_c • ones_E
    have hu_split : u.ofLp = u_c.ofLp + Function.const (Fin n) α_c := by
      ext i
      change u.ofLp i = (u.ofLp i - α_c * 1) + α_c
      ring
    have hΩ_const : Ω *ᵥ Function.const (Fin n) α_c = 0 := stressMatrix_mulVec_const _ α_c
    have hconst_Ω : Function.const (Fin n) α_c ⬝ᵥ (Ω *ᵥ u_c.ofLp) = 0 := by
      rw [dotProduct_mulVec_of_isSymm hΩ_symm, hΩ_const, dotProduct_zero]
    have huc_B : Bᵀ *ᵥ (B *ᵥ u_c.ofLp) = u_c.ofLp := hBtB_u u_c (hdecomp_U u hu)
    calc u.ofLp ⬝ᵥ (Ω *ᵥ u.ofLp)
        = (u_c.ofLp + Function.const (Fin n) α_c) ⬝ᵥ
            (Ω *ᵥ u_c.ofLp + Ω *ᵥ Function.const (Fin n) α_c) := by
            rw [← Matrix.mulVec_add, ← hu_split]
      _ = u_c.ofLp ⬝ᵥ (Ω *ᵥ u_c.ofLp) := by
            rw [hΩ_const, add_zero, add_dotProduct, hconst_Ω, add_zero]
      _ = (Bᵀ *ᵥ (B *ᵥ u_c.ofLp)) ⬝ᵥ (Ω *ᵥ (Bᵀ *ᵥ (B *ᵥ u_c.ofLp))) := by rw [huc_B]
      _ = (B *ᵥ u_c.ofLp) ⬝ᵥ (Ω_B *ᵥ (B *ᵥ u_c.ofLp)) := by
            conv_lhs => arg 1; rw [Matrix.mulVec_transpose]
            rw [← Matrix.dotProduct_mulVec]
            simp only [Ω_B, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro u hu
    rw [hquad_eq u hu]
    simpa only [star_trivial] using
      hΩB_psd.dotProduct_mulVec_nonneg (B *ᵥ (u - ((n : ℝ)⁻¹ * ⟪ones_E, u⟫_ℝ) • ones_E).ofLp)
  · have htr_sum : Ω_B.trace = ∑ α : Fin m, (b α).1.ofLp ⬝ᵥ (Ω *ᵥ (b α).1.ofLp) := by
      dsimp only [Ω_B, Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp only [B]; ring
    rw [htr_sum] at htr_ΩB_pos
    obtain ⟨α₀, _, hα₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt htr_ΩB_pos)
    have hα₀_nn : 0 ≤ (b α₀).1.ofLp ⬝ᵥ (Ω *ᵥ (b α₀).1.ofLp) := by
      rw [hquad_eq (b α₀).1 (b α₀).2.2]
      simpa only [star_trivial] using
        hΩB_psd.dotProduct_mulVec_nonneg
          (B *ᵥ ((b α₀).1 - ((n : ℝ)⁻¹ * ⟪ones_E, (b α₀).1⟫_ℝ) • ones_E).ofLp)
    exact ⟨(b α₀).1, (b α₀).2.2, lt_of_le_of_ne hα₀_nn (Ne.symm hα₀_pos)⟩
  · intro v hv u hu
    obtain ⟨⟨ℓ, c₀⟩, hv_eq⟩ := hv
    have hv_decomp : v.ofLp =
        Function.const (Fin n) (ℓ p_bar + c₀) +
        ∑ s : Fin d, ℓ (EuclideanSpace.single s (1 : ℝ)) • (c_vec s).ofLp := by
      have hp_decomp : ∀ i : Fin n,
          p i = p_bar + ∑ s : Fin d, (p i s - p_bar s) • EuclideanSpace.single s (1 : ℝ) :=
        fun i ↦ by
          ext s'
          simp [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, EuclideanSpace.single,
            Pi.single_apply]
      ext i
      have hvi : v.ofLp i = ℓ (p i) + c₀ := congr_fun hv_eq.symm i
      rw [hvi, hp_decomp i, map_add, map_sum]
      simp only [Pi.add_apply, Function.const_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        map_smul, c_vec]
      rw [add_right_comm]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have huc_orth : ∀ s : Fin d, u.ofLp ⬝ᵥ (Ω *ᵥ (c_vec s).ofLp) = 0 := fun s ↦ by
      let α_u : ℝ := (n : ℝ)⁻¹ * ⟪ones_E, u⟫_ℝ
      let u_c : E := u - α_u • ones_E
      have hu_split : u.ofLp = u_c.ofLp + Function.const (Fin n) α_u := by
        ext i
        change u.ofLp i = (u.ofLp i - α_u * 1) + α_u
        ring
      have huc_B : Bᵀ *ᵥ (B *ᵥ u_c.ofLp) = u_c.ofLp := hBtB_u u_c (hdecomp_U u hu)
      have hc_B : Bᵀ *ᵥ y s = (c_vec s).ofLp := hBt_y s
      have hconst0 : Function.const (Fin n) α_u ⬝ᵥ (Ω *ᵥ (c_vec s).ofLp) = 0 := by
        rw [dotProduct_mulVec_of_isSymm hΩ_symm, stressMatrix_mulVec_const, dotProduct_zero]
      rw [hu_split, add_dotProduct, hconst0, add_zero, ← huc_B, ← hc_B]
      calc (Bᵀ *ᵥ (B *ᵥ u_c.ofLp)) ⬝ᵥ (Ω *ᵥ (Bᵀ *ᵥ y s))
          = (B *ᵥ u_c.ofLp) ⬝ᵥ (Ω_B *ᵥ y s) := by
              conv_lhs => arg 1; rw [Matrix.mulVec_transpose]
              rw [← Matrix.dotProduct_mulVec]
              simp only [Ω_B, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hy_ker s, dotProduct_zero]
    rw [hv_decomp, Matrix.mulVec_add, stressMatrix_mulVec_const, zero_add, Matrix.mulVec_sum,
      dotProduct_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, huc_orth s, smul_eq_mul, mul_zero]

end SingleFacialStep

section IteratedChain

private lemma quad_zero_on_U_of_psd {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : Ω.IsSymm)
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hpsd : ∀ u ∈ U, 0 ≤ u.ofLp ⬝ᵥ (Ω *ᵥ u.ofLp))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ U) (hw0 : w.ofLp ⬝ᵥ (Ω *ᵥ w.ofLp) = 0) :
    ∀ v ∈ U, v.ofLp ⬝ᵥ (Ω *ᵥ w.ofLp) = 0 := by
  intro v hv
  by_contra hne
  let a : ℝ := v.ofLp ⬝ᵥ (Ω *ᵥ v.ofLp)
  let b_val : ℝ := v.ofLp ⬝ᵥ (Ω *ᵥ w.ofLp)
  let t : ℝ := -(a + 1) / (2 * b_val)
  have hmem : v + t • w ∈ U := U.add_mem hv (U.smul_mem t hw)
  have hnn := hpsd (v + t • w) hmem
  have hexp : (v + t • w).ofLp ⬝ᵥ (Ω *ᵥ (v + t • w).ofLp) = a + 2 * t * b_val := by
    have hof : (v + t • w).ofLp = v.ofLp + t • w.ofLp := rfl
    have hsym : w.ofLp ⬝ᵥ (Ω *ᵥ v.ofLp) = b_val :=
      dotProduct_mulVec_of_isSymm hΩ w.ofLp v.ofLp
    rw [hof, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      hw0, hsym]
    simp only [smul_eq_mul, a, b_val]
    ring
  rw [hexp] at hnn
  have hmul : 2 * t * b_val = -(a + 1) := by
    have h2b : 2 * b_val ≠ 0 := mul_ne_zero two_ne_zero hne
    calc 2 * t * b_val = t * (2 * b_val) := by ring
      _ = -(a + 1) := div_mul_cancel₀ _ h2b
  linarith

private lemma sandwich_apply {a n : ℕ} (P : Matrix (Fin a) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (α β : Fin a) :
    (P * M * Pᵀ) α β = (fun i ↦ P α i) ⬝ᵥ (M *ᵥ fun j ↦ P β j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private def blockDiagMat {k₁ k₂ : ℕ} (A : Matrix (Fin k₁) (Fin k₁) ℝ)
    (B : Matrix (Fin k₂) (Fin k₂) ℝ) (e : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂)) :
    Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℝ :=
  Matrix.of fun α β ↦
    match e.symm α, e.symm β with
    | Sum.inl i, Sum.inl j => A i j
    | Sum.inr i, Sum.inr j => B i j
    | _, _ => 0

private lemma posDef_block_diag_sum {k₁ k₂ : ℕ}
    {A : Matrix (Fin k₁) (Fin k₁) ℝ} {B : Matrix (Fin k₂) (Fin k₂) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (e : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂)) :
    (blockDiagMat A B e).PosDef := by
  let M : Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℝ := blockDiagMat A B e
  have hAsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.1
  have hBsymm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.1
  have hMsymm : M.IsSymm := by
    ext α β
    simp only [M, blockDiagMat, Matrix.transpose_apply, Matrix.of_apply]
    rcases e.symm α with i₁ | i₂ <;> rcases e.symm β with j₁ | j₂
    · exact congr_fun (congr_fun hAsymm i₁) j₁
    · rfl
    · rfl
    · exact congr_fun (congr_fun hBsymm i₂) j₂
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hMsymm)
    fun z hz ↦ ?_
  let z₁ : Fin k₁ → ℝ := fun i ↦ z (e (Sum.inl i))
  let z₂ : Fin k₂ → ℝ := fun i ↦ z (e (Sum.inr i))
  have hsplit : star z ⬝ᵥ (M *ᵥ z) = star z₁ ⬝ᵥ (A *ᵥ z₁) + star z₂ ⬝ᵥ (B *ᵥ z₂) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    rw [← e.sum_comp]
    simp_rw [← e.sum_comp]
    simp [Fintype.sum_sum_type, M, blockDiagMat, z₁, z₂]
  rw [hsplit]
  have hz_ne : z₁ ≠ 0 ∨ z₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    refine hz (funext fun α ↦ ?_)
    rw [← e.apply_symm_apply α]
    rcases e.symm α with i₁ | i₂
    · exact congr_fun hboth.1 i₁
    · exact congr_fun hboth.2 i₂
  rcases hz_ne with hz₁ | hz₂
  · have h1 := hA.dotProduct_mulVec_pos hz₁
    have h2 := hB.posSemidef.dotProduct_mulVec_nonneg z₂
    linarith
  · have h1 := hA.posSemidef.dotProduct_mulVec_nonneg z₁
    have h2 := hB.dotProduct_mulVec_pos hz₂
    linarith

private lemma facial_chain_on_subspace {n d : ℕ} (hd : 1 ≤ d) (hn : d + 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp_span : affineSpan ℝ (Set.range p) = ⊤) (hur : IsUniversallyRigid G p) :
    ∀ (k : ℕ) (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      affineEvalSubspace p ≤ U →
      Module.finrank ℝ U = d + 1 + k →
      ∃ (r : ℕ) (x : Fin r → (G.edgeSet → ℝ))
        (Q : Matrix (Fin k) (Fin n) ℝ) (blk : Fin k → Fin r),
        (0 < k → 1 ≤ r) ∧
        Q * Qᵀ = 1 ∧
        (∀ α : Fin k,
          WithLp.toLp 2 (fun i ↦ Q α i) ∈ (affineEvalSubspace p)ᗮ ⊓ U) ∧
        (Matrix.of fun α β : Fin k ↦
          if blk α = blk β then
            (Q * stressMatrix (edgeToStress G (x (blk α))) * Qᵀ) α β
          else 0).PosDef ∧
        (∀ (m : Fin r) (α β : Fin k),
          m.1 ≤ min (blk α).1 (blk β).1 → m.1 < max (blk α).1 (blk β).1 →
          (Q * stressMatrix (edgeToStress G (x m)) * Qᵀ) α β = 0) ∧
        (∀ (m : Fin r) (v : EuclideanSpace ℝ (Fin n)), v ∈ affineEvalSubspace p →
          (∀ w ∈ affineEvalSubspace p,
            w.ofLp ⬝ᵥ (stressMatrix (edgeToStress G (x m)) *ᵥ v.ofLp) = 0) ∧
          (∀ α : Fin k, m.1 ≤ (blk α).1 →
            (Q *ᵥ (stressMatrix (edgeToStress G (x m)) *ᵥ v.ofLp)) α = 0)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U hA_le hdim_U
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, Fin.elim0, fun α ↦ Fin.elim0 α, Fin.elim0,
        fun h ↦ (lt_irrefl 0 h).elim,
        Matrix.ext fun α ↦ Fin.elim0 α,
        fun α ↦ Fin.elim0 α,
        ⟨Matrix.ext fun α ↦ Fin.elim0 α,
          fun z hz ↦ False.elim (hz (Finsupp.ext fun α ↦ Fin.elim0 α))⟩,
        fun m ↦ Fin.elim0 m,
        fun m ↦ Fin.elim0 m⟩
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      obtain ⟨x_head, hpsd_U, ⟨u₀, hu₀_U, hu₀_pos⟩, hvan_A⟩ :=
        single_facial_step hd hn hur U hA_le (by omega)
      let Ω_head : Matrix (Fin n) (Fin n) ℝ := stressMatrix (edgeToStress G x_head)
      have hΩ_head_symm : Ω_head.IsSymm :=
        (isFrameworkStress_edgeToStress G x_head).isSymm_stressMatrix
      let E := EuclideanSpace ℝ (Fin n)
      let U' : Submodule ℝ E :=
        { carrier := {u : E | u ∈ U ∧ ∀ w ∈ U, w.ofLp ⬝ᵥ (Ω_head *ᵥ u.ofLp) = 0}
          add_mem' := fun {u₁ u₂} h₁ h₂ ↦ ⟨U.add_mem h₁.1 h₂.1, fun w hw ↦ by
            change w.ofLp ⬝ᵥ (Ω_head *ᵥ (u₁.ofLp + u₂.ofLp)) = 0
            rw [Matrix.mulVec_add, dotProduct_add, h₁.2 w hw, h₂.2 w hw, add_zero]⟩
          zero_mem' := ⟨U.zero_mem, fun w _ ↦ by
            change w.ofLp ⬝ᵥ (Ω_head *ᵥ 0) = 0
            rw [Matrix.mulVec_zero, dotProduct_zero]⟩
          smul_mem' := fun c {u} hu ↦ ⟨U.smul_mem c hu.1, fun w hw ↦ by
            change w.ofLp ⬝ᵥ (Ω_head *ᵥ (c • u.ofLp)) = 0
            rw [Matrix.mulVec_smul, dotProduct_smul, hu.2 w hw, smul_zero]⟩ }
      have hU'_le : U' ≤ U := fun _ hu ↦ hu.1
      have hA_le_U' : affineEvalSubspace p ≤ U' := fun v hv ↦
        ⟨hA_le hv, fun w hw ↦ hvan_A v hv w hw⟩
      have hu₀_not_U' : u₀ ∉ U' := fun hu₀' ↦ ne_of_gt hu₀_pos (hu₀'.2 u₀ hu₀_U)
      let W_head : Submodule ℝ E := U'ᗮ ⊓ U
      have hdim_split := Submodule.finrank_add_inf_finrank_orthogonal hU'_le
      have hdim_A : Module.finrank ℝ (affineEvalSubspace p) = d + 1 := by
        have heq := LinearEquiv.finrank_map_eq
          (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
          (LinearMap.range (stressAffineEvalMap p))
        have hmap : (LinearMap.range (stressAffineEvalMap p)).map
            (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap = affineEvalSubspace p := by
          ext u
          simp [affineEvalSubspace]
        rw [← hmap, heq]
        exact finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hp_span
      have hdim_U'_ge : d + 1 ≤ Module.finrank ℝ U' :=
        hdim_A ▸ Submodule.finrank_mono hA_le_U'
      have hdim_U'_lt : Module.finrank ℝ U' < Module.finrank ℝ U :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hU'_le fun hge ↦ hu₀_not_U' (hge hu₀_U))
      let k' : ℕ := Module.finrank ℝ U' - (d + 1)
      have hk'_lt : k' < k := by dsimp only [k']; omega
      let k_head : ℕ := Module.finrank ℝ W_head
      have hk_sum : k_head + k' = k := by
        have hsp : Module.finrank ℝ U' + k_head = Module.finrank ℝ U := hdim_split
        dsimp only [k']
        omega
      obtain ⟨b_head⟩ : Nonempty (OrthonormalBasis (Fin k_head) ℝ W_head) :=
        ⟨stdOrthonormalBasis ℝ W_head⟩
      let Q_head : Matrix (Fin k_head) (Fin n) ℝ := fun γ i ↦ (b_head γ).1 i
      have hQh_orth : Q_head * Q_headᵀ = 1 := by
        ext γ₁ γ₂
        have horth := orthonormal_iff_ite.mp b_head.orthonormal γ₁ γ₂
        rw [Submodule.coe_inner, PiLp.inner_apply] at horth
        rw [Matrix.mul_apply, Matrix.one_apply, ← horth]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.transpose_apply]
        simp only [Q_head, RCLike.inner_apply, conj_trivial]
        ring
      have hQh_mem : ∀ γ : Fin k_head,
          WithLp.toLp 2 (fun i ↦ Q_head γ i) ∈ (affineEvalSubspace p)ᗮ ⊓ U := fun γ ↦ by
        have hmem : (b_head γ).1 ∈ U'ᗮ ⊓ U := (b_head γ).2
        have hU'_orth : U'ᗮ ≤ (affineEvalSubspace p)ᗮ := Submodule.orthogonal_le hA_le_U'
        exact ⟨hU'_orth hmem.1, hmem.2⟩
      have hQh_pd : (Q_head * Ω_head * Q_headᵀ).PosDef := by
        have hsymm : (Q_head * Ω_head * Q_headᵀ).IsSymm := by
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hΩ_head_symm.eq, Matrix.mul_assoc]
        refine Matrix.PosDef.of_dotProduct_mulVec_pos
          (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun z hz ↦ ?_
        let w : E := WithLp.toLp 2 (Q_headᵀ *ᵥ z)
        have hw_eq : w = ∑ γ : Fin k_head, z γ • (b_head γ).1 := by
          apply (WithLp.ofLp_injective 2)
          ext i
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          change (Q_headᵀ *ᵥ z) i = ∑ γ : Fin k_head, (z γ • (b_head γ).1).ofLp i
          simp only [Matrix.mulVec, dotProduct, Q_head]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        have hw_mem : w ∈ W_head := by
          rw [hw_eq]
          exact Submodule.sum_mem W_head fun γ _ ↦ W_head.smul_mem (z γ) (b_head γ).2
        have hw_ne : w ≠ 0 := fun hw0 ↦ by
          have hz0 : z = 0 := by
            calc z = (Q_head * Q_headᵀ) *ᵥ z := by rw [hQh_orth, Matrix.one_mulVec]
              _ = Q_head *ᵥ w.ofLp := by rw [← Matrix.mulVec_mulVec]
              _ = 0 := by rw [show w.ofLp = 0 from congrArg WithLp.ofLp hw0, Matrix.mulVec_zero]
          exact hz hz0
        have hdot_eq : star z ⬝ᵥ ((Q_head * Ω_head * Q_headᵀ) *ᵥ z) =
            w.ofLp ⬝ᵥ (Ω_head *ᵥ w.ofLp) := by
          simp only [star_trivial, w]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [hdot_eq]
        have hnn := hpsd_U w hw_mem.2
        refine lt_of_le_of_ne hnn fun h0 ↦ hw_ne ?_
        have hw_U' : w ∈ U' :=
          ⟨hw_mem.2, quad_zero_on_U_of_psd hΩ_head_symm hpsd_U hw_mem.2 h0.symm⟩
        have hw_bot : w ∈ U' ⊓ U'ᗮ := ⟨hw_U', hw_mem.1⟩
        rwa [(Submodule.orthogonal_disjoint U').eq_bot, Submodule.mem_bot] at hw_bot
      by_cases hk'0 : k' = 0
      · have hk_eq : k_head = k := by omega
        let e_k : Fin k_head ≃ Fin k := finCongr hk_eq
        let Q : Matrix (Fin k) (Fin n) ℝ := fun α i ↦ Q_head (e_k.symm α) i
        have hQQ : Q * Qᵀ = 1 := by
          have hsub : Q * Qᵀ = (Q_head * Q_headᵀ).submatrix e_k.symm e_k.symm := rfl
          rw [hsub, hQh_orth]
          ext α β
          simp [Matrix.one_apply]
        have hM0_eq : (Matrix.of fun α β : Fin k ↦
            if (0 : Fin 1) = 0 then (Q * Ω_head * Qᵀ) α β else 0) =
            (Q_head * Ω_head * Q_headᵀ).submatrix e_k.symm e_k.symm := by
          ext α β
          simp only [↓reduceIte, Matrix.of_apply, Matrix.submatrix_apply]
          rw [sandwich_apply, sandwich_apply]
        refine ⟨1, fun _ ↦ x_head, Q, fun _ ↦ 0, fun _ ↦ le_rfl, hQQ,
          fun α ↦ hQh_mem (e_k.symm α),
          by rw [hM0_eq]; exact hQh_pd.submatrix e_k.symm.injective,
          fun m α β _ hlt ↦ (Nat.not_lt_zero m.1 hlt).elim,
          fun m v hv ↦ ?_⟩
        have hm0 : m = 0 := Subsingleton.elim m 0
        subst hm0
        refine ⟨fun w hw ↦ hvan_A v hv w (hA_le hw), fun α _ ↦ ?_⟩
        exact hvan_A v hv (WithLp.toLp 2 (fun i ↦ Q α i)) (hQh_mem (e_k.symm α)).2
      · have hk'_pos : 0 < k' := Nat.pos_of_ne_zero hk'0
        obtain ⟨r', x', Q', blk', hr'_pos_fn, hQ'Q', hQ'_mem, hM0'_pd, htri', hvan'⟩ :=
          ih k' hk'_lt U' hA_le_U' (Nat.add_sub_of_le hdim_U'_ge).symm
        let e_sum : Fin k_head ⊕ Fin k' ≃ Fin k := finSumFinEquiv.trans (finCongr hk_sum)
        let x : Fin (r' + 1) → (G.edgeSet → ℝ) := Fin.cons x_head x'
        let Q : Matrix (Fin k) (Fin n) ℝ := fun α i ↦
          match e_sum.symm α with
          | Sum.inl γ => Q_head γ i
          | Sum.inr α' => Q' α' i
        let blk : Fin k → Fin (r' + 1) := fun α ↦
          match e_sum.symm α with
          | Sum.inl _ => 0
          | Sum.inr α' => (blk' α').succ
        have hQ_mem : ∀ α : Fin k,
            WithLp.toLp 2 (fun i ↦ Q α i) ∈ (affineEvalSubspace p)ᗮ ⊓ U := fun α ↦ by
          dsimp only [Q]
          rcases e_sum.symm α with γ | α'
          · exact hQh_mem γ
          · exact ⟨(hQ'_mem α').1, hU'_le (hQ'_mem α').2⟩
        have hQQ : Q * Qᵀ = 1 := by
          ext α β
          rw [Matrix.mul_apply, Matrix.one_apply]
          have hgoal : (∑ i : Fin n, Q α i * Q β i) =
              if e_sum.symm α = e_sum.symm β then 1 else 0 := by
            dsimp only [Q]
            rcases e_sum.symm α with γ₁ | α₁ <;> rcases e_sum.symm β with γ₂ | α₂
            · simpa [Matrix.mul_apply, Matrix.one_apply] using
                congr_fun (congr_fun hQh_orth γ₁) γ₂
            · simp only [reduceCtorEq, ↓reduceIte]
              have horth := (b_head γ₁).2.1 _ (hQ'_mem α₂).2
              rw [PiLp.inner_apply] at horth
              simpa [Q_head] using horth
            · simp only [reduceCtorEq, ↓reduceIte]
              have horth := (b_head γ₂).2.1 _ (hQ'_mem α₁).2
              rw [PiLp.inner_apply] at horth
              have horth' : (∑ i : Fin n, Q' α₁ i * Q_head γ₂ i) =
                  ∑ i : Fin n, Q_head γ₂ i * Q' α₁ i :=
                Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
              rw [horth']
              simpa [Q_head] using horth
            · simpa [Matrix.mul_apply, Matrix.one_apply] using
                congr_fun (congr_fun hQ'Q' α₁) α₂
          change (∑ i : Fin n, Q α i * Q β i) = if α = β then 1 else 0
          rw [hgoal]
          by_cases hαβ : α = β
          · subst hαβ; simp
          · have hne : e_sum.symm α ≠ e_sum.symm β := fun h ↦ hαβ (e_sum.symm.injective h)
            simp [hαβ, hne]
        have hM0_pd : (Matrix.of fun α β : Fin k ↦
            if blk α = blk β then
              (Q * stressMatrix (edgeToStress G (x (blk α))) * Qᵀ) α β
            else 0).PosDef := by
          let M'_diag : Matrix (Fin k') (Fin k') ℝ := Matrix.of fun α β : Fin k' ↦
            if blk' α = blk' β then
              (Q' * stressMatrix (edgeToStress G (x' (blk' α))) * Q'ᵀ) α β
            else 0
          let e_cast : Fin k ≃ Fin (k_head + k') := finCongr hk_sum.symm
          have hsub_eq : (Matrix.of fun α β : Fin k ↦
              if blk α = blk β then
                (Q * stressMatrix (edgeToStress G (x (blk α))) * Qᵀ) α β
              else 0) =
              (blockDiagMat (Q_head * Ω_head * Q_headᵀ) M'_diag finSumFinEquiv).submatrix
                e_cast e_cast := by
            ext α β
            have hcast : ∀ z : Fin k, finSumFinEquiv.symm (e_cast z) = e_sum.symm z :=
              fun _ ↦ rfl
            simp only [Matrix.submatrix_apply, blockDiagMat, Matrix.of_apply, hcast, blk, x]
            rcases hα : e_sum.symm α with γ₁ | α₁ <;> rcases hβ : e_sum.symm β with γ₂ | α₂
            · simp only [↓reduceIte, Fin.cons_zero]
              rw [sandwich_apply, sandwich_apply]
              simp [Q, hα, hβ, Ω_head]
            · have hne0 : (0 : Fin (r' + 1)) ≠ (blk' α₂).succ := (Fin.succ_ne_zero _).symm
              simp [hne0]
            · have hne0 : (blk' α₁).succ ≠ (0 : Fin (r' + 1)) := Fin.succ_ne_zero _
              simp [hne0]
            · simp only [Fin.succ_inj, Fin.cons_succ, M'_diag, Matrix.of_apply]
              by_cases hb_eq : blk' α₁ = blk' α₂
              · simp only [hb_eq, ↓reduceIte]
                rw [sandwich_apply, sandwich_apply]
                simp [Q, hα, hβ]
              · simp [hb_eq]
          rw [hsub_eq]
          exact (posDef_block_diag_sum hQh_pd hM0'_pd finSumFinEquiv).submatrix e_cast.injective
        refine ⟨r' + 1, x, Q, blk, fun _ ↦ by omega, hQQ, hQ_mem, hM0_pd, ?_, ?_⟩
        · intro m α β hmin hmax
          rw [sandwich_apply]
          revert hmin hmax
          refine Fin.cases ?_ (fun m' ↦ ?_) m
          · intro _ hmax
            dsimp only [x]
            rw [Fin.cons_zero]
            have hmax_pos : 0 < max (blk α).1 (blk β).1 := hmax
            dsimp only [blk] at hmax_pos
            rcases hα : e_sum.symm α with γ₁ | α₁ <;> rcases hβ : e_sum.symm β with γ₂ | α₂
            · simp [hα, hβ] at hmax_pos
            · have hu₁ : WithLp.toLp 2 (fun i ↦ Q α i) ∈ U := (hQ_mem α).2
              have hu₂ : WithLp.toLp 2 (fun j ↦ Q β j) ∈ U' := by
                simpa [Q, hβ] using (hQ'_mem α₂).2
              exact hu₂.2 _ hu₁
            · have hu₁ : WithLp.toLp 2 (fun i ↦ Q α i) ∈ U' := by
                simpa [Q, hα] using (hQ'_mem α₁).2
              have hu₂ : WithLp.toLp 2 (fun j ↦ Q β j) ∈ U := (hQ_mem β).2
              change (fun i ↦ Q α i) ⬝ᵥ (Ω_head *ᵥ fun j ↦ Q β j) = 0
              rw [dotProduct_mulVec_of_isSymm hΩ_head_symm]
              exact hu₁.2 _ hu₂
            · have hu₁ : WithLp.toLp 2 (fun i ↦ Q α i) ∈ U := (hQ_mem α).2
              have hu₂ : WithLp.toLp 2 (fun j ↦ Q β j) ∈ U' := by
                simpa [Q, hβ] using (hQ'_mem α₂).2
              exact hu₂.2 _ hu₁
          · intro hmin hmax
            dsimp only [x]
            rw [Fin.cons_succ]
            have hmin1 : m'.1 + 1 ≤ min (blk α).1 (blk β).1 := hmin
            have hmax1 : m'.1 + 1 < max (blk α).1 (blk β).1 := hmax
            dsimp only [blk] at hmin1 hmax1
            rcases hα : e_sum.symm α with γ₁ | α₁ <;> rcases hβ : e_sum.symm β with γ₂ | α₂
            · simp [hα, hβ] at hmin1
            · simp [hα, hβ] at hmin1
            · simp [hα, hβ] at hmin1
            · simp only [hα, hβ, Fin.val_succ] at hmin1 hmax1
              have h0 := htri' m' α₁ α₂ (by omega) (by omega)
              rw [sandwich_apply] at h0
              simpa [Q, hα, hβ] using h0
        · intro m v hv
          revert m
          refine Fin.cases ?_ (fun m' ↦ ?_)
          · dsimp only [x]
            rw [Fin.cons_zero]
            refine ⟨fun w hw ↦ hvan_A v hv w (hA_le hw), fun α _ ↦ ?_⟩
            exact hvan_A v hv (WithLp.toLp 2 (fun i ↦ Q α i)) (hQ_mem α).2
          · dsimp only [x]
            rw [Fin.cons_succ]
            refine ⟨(hvan' m' v hv).1, fun α hle ↦ ?_⟩
            dsimp only [blk] at hle
            rcases hα : e_sum.symm α with γ | α'
            · simp [hα] at hle
            · simp only [hα, Fin.val_succ] at hle
              have h0 := (hvan' m' v hv).2 α' (by omega)
              simpa [Q, hα, Matrix.mulVec, dotProduct] using h0

/-- **Iterated Borwein--Wolkowicz Facial Stress Chain**: for $d \ge 1$, $n \ge d + 2$, and any
affinely spanning universally rigid framework $(G, p)$ on $\mathrm{Fin}\,n$ in $\mathbb{R}^d$,
setting $M = n - (d + 1)$, there exist $r \ge 1$, edge vectors $x \colon \mathrm{Fin}\,r \to
\mathbb{R}^{E(G)}$, an $M \times n$ matrix $Q$ with orthonormal rows orthogonal to
$\mathrm{im}(A_p)$, and a block map $\mathrm{blk} \colon \mathrm{Fin}\,M \to \mathrm{Fin}\,r$ such
that the block-diagonal restriction of $\Omega(\mathrm{edgeToStress}_G(x_m))$ is positive definite,
the off-diagonal facial blocks vanish whenever $m \le \min(\mathrm{blk}(\alpha),
\mathrm{blk}(\beta))$ and $m < \max(\mathrm{blk}(\alpha), \mathrm{blk}(\beta))$, and every
$\Omega(\mathrm{edgeToStress}_G(x_m)) v$ ($v \in \mathrm{im}(A_p)$) lies in $\mathrm{im}(Q^\top)$
with vanishing $\alpha$-coordinates for $\mathrm{blk}(\alpha) \ge m$. -/
theorem exists_facial_stress_basis {n d : ℕ} (hd : 1 ≤ d) (hn : d + 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp_span : affineSpan ℝ (Set.range p) = ⊤) (hur : IsUniversallyRigid G p) :
    ∃ (r : ℕ) (x : Fin r → (G.edgeSet → ℝ))
      (Q : Matrix (Fin (n - (d + 1))) (Fin n) ℝ)
      (blk : Fin (n - (d + 1)) → Fin r),
      1 ≤ r ∧
      Q * Qᵀ = 1 ∧
      (∀ v : Fin n → ℝ, v ∈ LinearMap.range (stressAffineEvalMap p) → Q *ᵥ v = 0) ∧
      (Matrix.of fun α β : Fin (n - (d + 1)) ↦
        if blk α = blk β then
          (Q * stressMatrix (edgeToStress G (x (blk α))) * Qᵀ) α β
        else 0).PosDef ∧
      (∀ (m : Fin r) (α β : Fin (n - (d + 1))),
        m.1 ≤ min (blk α).1 (blk β).1 → m.1 < max (blk α).1 (blk β).1 →
        (Q * stressMatrix (edgeToStress G (x m)) * Qᵀ) α β = 0) ∧
      (∀ (m : Fin r) (v : Fin n → ℝ), v ∈ LinearMap.range (stressAffineEvalMap p) →
        Qᵀ *ᵥ (Q *ᵥ (stressMatrix (edgeToStress G (x m)) *ᵥ v)) =
          stressMatrix (edgeToStress G (x m)) *ᵥ v ∧
        ∀ α : Fin (n - (d + 1)), m.1 ≤ (blk α).1 →
          (Q *ᵥ (stressMatrix (edgeToStress G (x m)) *ᵥ v)) α = 0) := by
  let M : ℕ := n - (d + 1)
  have hM_pos : 0 < M := by omega
  have htop_dim : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) = d + 1 + M := by
    rw [finrank_top, finrank_euclideanSpace_fin]
    omega
  obtain ⟨r, x, Q, blk, hr_fn, hQQ, hQ_mem, hM0_pd, htri, hvan⟩ :=
    facial_chain_on_subspace hd hn hp_span hur M ⊤ le_top htop_dim
  have hQ_orth_A : ∀ v : Fin n → ℝ, v ∈ LinearMap.range (stressAffineEvalMap p) → Q *ᵥ v = 0 := by
    intro v hv
    ext α
    have hmem : WithLp.toLp 2 v ∈ affineEvalSubspace p := hv
    have horth := (hQ_mem α).1 _ hmem
    rw [PiLp.inner_apply] at horth
    simpa [Matrix.mulVec, dotProduct, mul_comm] using horth
  -- Rows of Q form an orthonormal family of size M = finrank (affineEvalSubspace p)ᗮ, so span it.
  have hdim_Aorth : Module.finrank ℝ (affineEvalSubspace p)ᗮ = M := by
    have hd1 := Submodule.finrank_add_finrank_orthogonal (affineEvalSubspace p)
    have hdim_A : Module.finrank ℝ (affineEvalSubspace p) = d + 1 := by
      have heq := LinearEquiv.finrank_map_eq
        (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
        (LinearMap.range (stressAffineEvalMap p))
      have hmap : (LinearMap.range (stressAffineEvalMap p)).map
          (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap = affineEvalSubspace p := by
        ext u; simp [affineEvalSubspace]
      rw [← hmap, heq]
      exact finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hp_span
    rw [hdim_A, finrank_euclideanSpace_fin] at hd1
    omega
  have hQtQ_on_Aorth : ∀ w : EuclideanSpace ℝ (Fin n),
      w ∈ (affineEvalSubspace p)ᗮ → Qᵀ *ᵥ (Q *ᵥ w.ofLp) = w.ofLp := by
    let qProj : (affineEvalSubspace p)ᗮ →ₗ[ℝ] (Fin M → ℝ) :=
      { toFun := fun u ↦ Q *ᵥ u.1.ofLp
        map_add' := fun u₁ u₂ ↦ Matrix.mulVec_add Q u₁.1.ofLp u₂.1.ofLp
        map_smul' := fun r u ↦ by
          change Q *ᵥ (r • u.1.ofLp) = r • (Q *ᵥ u.1.ofLp)
          exact Matrix.mulVec_smul Q r u.1.ofLp }
    have hqProj_surj : Function.Surjective qProj := fun c ↦ by
      let u_c : EuclideanSpace ℝ (Fin n) :=
        ∑ α : Fin M, c α • WithLp.toLp 2 (fun i ↦ Q α i)
      have huc_mem : u_c ∈ (affineEvalSubspace p)ᗮ :=
        Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ (c α) (hQ_mem α).1
      have huc_ofLp : u_c.ofLp = Qᵀ *ᵥ c := by
        ext i
        simp only [u_c, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      refine ⟨⟨u_c, huc_mem⟩, ?_⟩
      change Q *ᵥ u_c.ofLp = c
      rw [huc_ofLp, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
    have hker_bot : LinearMap.ker qProj = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker qProj
      have hrange_top : LinearMap.range qProj = ⊤ := LinearMap.range_eq_top.mpr hqProj_surj
      rw [hrange_top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
        hdim_Aorth] at hrn
      exact Submodule.finrank_eq_zero.mp (by omega)
    intro w hw
    let u_rem : EuclideanSpace ℝ (Fin n) :=
      w - ∑ α : Fin M, (Q *ᵥ w.ofLp) α • WithLp.toLp 2 (fun i ↦ Q α i)
    have hurem_mem : u_rem ∈ (affineEvalSubspace p)ᗮ :=
      Submodule.sub_mem _ hw
        (Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (hQ_mem α).1)
    have hurem_ofLp : u_rem.ofLp = w.ofLp - Qᵀ *ᵥ (Q *ᵥ w.ofLp) := by
      ext i
      simp only [u_rem, PiLp.sub_apply, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hurem_ker : (⟨u_rem, hurem_mem⟩ : (affineEvalSubspace p)ᗮ) ∈ LinearMap.ker qProj := by
      rw [LinearMap.mem_ker]
      change Q *ᵥ u_rem.ofLp = 0
      rw [hurem_ofLp, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec, sub_self]
    rw [hker_bot, Submodule.mem_bot] at hurem_ker
    have h0 : u_rem.ofLp = 0 := congrArg (fun z : (affineEvalSubspace p)ᗮ ↦ z.1.ofLp) hurem_ker
    rw [hurem_ofLp] at h0
    exact (sub_eq_zero.mp h0).symm
  refine ⟨r, x, Q, blk, hr_fn hM_pos, hQQ, hQ_orth_A, hM0_pd, htri, fun m v hv ↦ ?_⟩
  have hv_mem : WithLp.toLp 2 v ∈ affineEvalSubspace p := hv
  obtain ⟨hvan_w, hvan_α⟩ := hvan m (WithLp.toLp 2 v) hv_mem
  have hΩv_orth : WithLp.toLp 2 (stressMatrix (edgeToStress G (x m)) *ᵥ v) ∈
      (affineEvalSubspace p)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    simpa [dotProduct, mul_comm] using hvan_w w hw
  exact ⟨hQtQ_on_Aorth _ hΩv_orth, hvan_α⟩

end IteratedChain

end EuclideanGeometry
