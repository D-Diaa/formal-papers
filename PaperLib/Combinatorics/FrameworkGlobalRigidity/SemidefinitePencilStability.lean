module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericAlgebraicLift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generic Semidefinite Pencil Stability

This module proves under standard Lean axioms that positive-definite feasibility of a finite
rational-polynomial symmetric matrix pencil cannot fail at a $\mathbb{Q}$-generic point if it holds
at arbitrarily nearby points: given symmetric polynomial matrices
$N_b(X) \in \mathrm{Mat}_{\kappa \times \kappa}(\mathbb{Q}[X_\sigma])$ ($b \in \iota$) over a
$\mathbb{Q}$-algebraically independent point $p \in \mathbb{R}^\sigma$, if arbitrarily close to $p$
there exist parameters $q$ at which some real linear combination $\sum_{b \in \iota} c_b N_b(q)$ is
positive definite, then some real linear combination $\sum_{b \in \iota} c_b N_b(p)$ is positive
definite at $p$.

## Main declarations

* `EuclideanGeometry.exists_posDef_at_generic_of_frequently`: generic stability of positive-definite
  solvability for symmetric $\mathbb{Q}$-polynomial matrix pencils.
-/

public section

open scoped Matrix MatrixOrder Topology

namespace EuclideanGeometry

section PosDefOpenCone

private def symmSpace (m : ℕ) : Submodule ℝ (Fin m × Fin m → ℝ) where
  carrier := {y | ∀ i j : Fin m, y (j, i) = y (i, j)}
  add_mem' {x y} hx hy i j := by simp [hx i j, hy i j]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx i j := by simp [hx i j]

private def toMat {m : ℕ} (y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ y (i, j)

private lemma isSymm_toMat {m : ℕ} (X : symmSpace m) : (toMat X.1).IsSymm :=
  Matrix.ext fun i j ↦ X.2 i j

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

private lemma abs_quad_sub_le {m : ℕ} (x y : Fin m × Fin m → ℝ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    |u.ofLp ⬝ᵥ (toMat y *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (toMat x *ᵥ u.ofLp)| ≤
      (m : ℝ) ^ 2 * ‖y - x‖ := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hu_coord : ∀ i : Fin m, |u.ofLp i| ≤ 1 := fun i ↦ by
    rw [← Real.norm_eq_abs, ← hu_norm]
    exact PiLp.norm_apply_le u i
  have hdiff_eq : u.ofLp ⬝ᵥ (toMat y *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (toMat x *ᵥ u.ofLp) =
      ∑ i : Fin m, ∑ j : Fin m, u.ofLp i * (y (i, j) - x (i, j)) * u.ofLp j := by
    simp only [toMat, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff_eq]
  have hbound : ∀ i j : Fin m,
      |u.ofLp i * (y (i, j) - x (i, j)) * u.ofLp j| ≤ ‖y - x‖ := fun i j ↦ by
    rw [abs_mul, abs_mul]
    have h1 : |y (i, j) - x (i, j)| ≤ ‖y - x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (y - x) (i, j)
    have h2 : |u.ofLp i| * |y (i, j) - x (i, j)| ≤ 1 * ‖y - x‖ :=
      mul_le_mul (hu_coord i) h1 (abs_nonneg _) zero_le_one
    have hnorm_nn : 0 ≤ 1 * ‖y - x‖ := mul_nonneg zero_le_one (norm_nonneg _)
    have h3 : (|u.ofLp i| * |y (i, j) - x (i, j)|) * |u.ofLp j| ≤ (1 * ‖y - x‖) * 1 :=
      mul_le_mul h2 (hu_coord j) (abs_nonneg _) hnorm_nn
    linarith
  calc |∑ i : Fin m, ∑ j : Fin m, u.ofLp i * (y (i, j) - x (i, j)) * u.ofLp j|
      ≤ ∑ i : Fin m, |∑ j : Fin m, u.ofLp i * (y (i, j) - x (i, j)) * u.ofLp j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |u.ofLp i * (y (i, j) - x (i, j)) * u.ofLp j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, ‖y - x‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hbound i j
    _ = (m : ℝ) ^ 2 * ‖y - x‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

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
  have hmin_u : μ ≤ u.ofLp ⬝ᵥ (toMat X.1 *ᵥ u.ofLp) := hu₀_min hu
  have habs := abs_quad_sub_le X.1 Y.1 hu
  have hm_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hm)
  have hmul_lt : (m : ℝ) ^ 2 * ‖Y.1 - X.1‖ < (m : ℝ) ^ 2 * δ :=
    mul_lt_mul_of_pos_left hdist hm_pos
  have hδ_mul : (m : ℝ) ^ 2 * δ < μ := by
    have hden : 0 < (m : ℝ) ^ 2 + 1 := by positivity
    have heq_div : (m : ℝ) ^ 2 * δ = ((m : ℝ) ^ 2 * μ) / ((m : ℝ) ^ 2 + 1) := by
      dsimp only [δ]
      ring
    rw [heq_div, div_lt_iff₀ hden]
    linarith
  have hsub : -(u.ofLp ⬝ᵥ (toMat Y.1 *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (toMat X.1 *ᵥ u.ofLp)) ≤
      |u.ofLp ⬝ᵥ (toMat Y.1 *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (toMat X.1 *ᵥ u.ofLp)| := neg_le_abs _
  linarith

private lemma posDef_smul_of_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • A).PosDef := by
  have hSymm : (c • A).IsSymm := (Matrix.isHermitian_iff_isSymm.mp hA.1).smul c
  rw [posDef_iff_sphere_pos hSymm]
  intro u hu
  have hpos := (posDef_iff_sphere_pos (Matrix.isHermitian_iff_isSymm.mp hA.1)).mp hA u hu
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc hpos

private lemma posDef_add {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A + B).PosDef := by
  have hSymm : (A + B).IsSymm :=
    (Matrix.isHermitian_iff_isSymm.mp hA.1).add (Matrix.isHermitian_iff_isSymm.mp hB.1)
  rw [posDef_iff_sphere_pos hSymm]
  intro u hu
  have hposA := (posDef_iff_sphere_pos (Matrix.isHermitian_iff_isSymm.mp hA.1)).mp hA u hu
  have hposB := (posDef_iff_sphere_pos (Matrix.isHermitian_iff_isSymm.mp hB.1)).mp hB u hu
  rw [Matrix.add_mulVec, dotProduct_add]
  linarith

end PosDefOpenCone

section DualCertificateAndGenericKernel

private noncomputable def symProj (m : ℕ) : (Fin m × Fin m → ℝ) →ₗ[ℝ] symmSpace m where
  toFun y := ⟨fun ij ↦ (1 / 2 : ℝ) * (y ij + y (ij.2, ij.1)), fun i j ↦ by dsimp only; ring⟩
  map_add' x y := Subtype.ext (funext fun ij ↦ by
    simp only [Submodule.coe_add, Pi.add_apply]
    ring)
  map_smul' c x := Subtype.ext (funext fun ij ↦ by
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring)

private lemma symProj_coe {m : ℕ} (X : symmSpace m) : symProj m X.1 = X := by
  apply Subtype.ext
  funext ⟨i, j⟩
  dsimp only [symProj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [X.2 i j]
  ring

private lemma exists_dual_psd_certificate {m : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin m) (Fin m) ℝ) (hM : ∀ b : ι, (M b).IsSymm)
    (hnot : ¬ ∃ c : ι → ℝ, (∑ b : ι, c b • M b).PosDef) :
    ∃ Z₀ : Matrix (Fin m) (Fin m) ℝ,
      Z₀ ≠ 0 ∧ Z₀.PosSemidef ∧ ∀ b : ι, (Z₀ * M b).trace = 0 := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] symmSpace m :=
    { toFun := fun c ↦ ⟨fun ij ↦ ∑ b : ι, c b * M b ij.1 ij.2, fun i j ↦ by
        dsimp only
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [show M b j i = M b i j from congr_fun (congr_fun (hM b) i) j]⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext (funext fun ij ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
      map_smul' := fun r c ↦ Subtype.ext (funext fun ij ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum, mul_assoc]) }
  have htoMat_L : ∀ c : ι → ℝ, toMat (L c).1 = ∑ b : ι, c b • M b := fun c ↦ by
    ext i j
    simp [toMat, L, Matrix.sum_apply]
  let P_cone : Set (symmSpace m) := {X | (toMat X.1).PosDef}
  let K_set : Set (symmSpace m) := ⋃ c : ι → ℝ, (fun W ↦ W + L c) ⁻¹' P_cone
  have hP_open : IsOpen P_cone := isOpen_posDef_symmSpace hm
  have hK_open : IsOpen K_set :=
    isOpen_iUnion fun _ ↦ hP_open.preimage (continuous_id.add continuous_const)
  have hK_conv : Convex ℝ K_set := by
    rintro W₁ hW₁ W₂ hW₂ a b ha hb hab
    obtain ⟨c₁, hc₁⟩ := Set.mem_iUnion.mp hW₁
    obtain ⟨c₂, hc₂⟩ := Set.mem_iUnion.mp hW₂
    change (toMat (W₁ + L c₁).1).PosDef at hc₁
    change (toMat (W₂ + L c₂).1).PosDef at hc₂
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hW₂
    · by_cases hb0 : b = 0
      · subst hb0
        have ha1 : a = 1 := by linarith
        subst ha1
        simpa using hW₁
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        refine Set.mem_iUnion.mpr ⟨a • c₁ + b • c₂, ?_⟩
        change (toMat ((a • W₁ + b • W₂) + L (a • c₁ + b • c₂)).1).PosDef
        have heq : toMat ((a • W₁ + b • W₂) + L (a • c₁ + b • c₂)).1 =
            a • toMat (W₁ + L c₁).1 + b • toMat (W₂ + L c₂).1 := by
          rw [map_add, map_smul, map_smul]
          ext i j
          simp only [toMat, Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [heq]
        exact posDef_add (posDef_smul_of_pos hc₁ ha_pos) (posDef_smul_of_pos hc₂ hb_pos)
  have h0_not_mem : (0 : symmSpace m) ∉ K_set := by
    intro h0
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h0
    change (toMat ((0 : symmSpace m) + L c).1).PosDef at hc
    rw [zero_add, htoMat_L] at hc
    exact hnot ⟨c, hc⟩
  obtain ⟨f₀, hf₀⟩ := geometric_hahn_banach_open_point hK_conv hK_open h0_not_mem
  let g : symmSpace m →ₗ[ℝ] ℝ := -f₀.toLinearMap
  have hg_pos : ∀ W ∈ K_set, 0 < g W := fun W hW ↦ by
    have hlt : f₀ W < 0 := by simpa using hf₀ W hW
    dsimp only [g, LinearMap.neg_apply, ContinuousLinearMap.coe_coe]
    linarith
  let Z₀ : Matrix (Fin m) (Fin m) ℝ :=
    fun i j ↦ g (symProj m (Pi.single (i, j) (1 : ℝ)))
  have hZ₀_symm : Z₀.IsSymm := by
    ext i j
    have hswap : symProj m (Pi.single (j, i) (1 : ℝ)) = symProj m (Pi.single (i, j) (1 : ℝ)) := by
      apply Subtype.ext
      funext ⟨r, s⟩
      simp only [symProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Prod.mk.injEq,
        and_comm]
      ring
    exact congrArg g hswap
  have hg_trace : ∀ X : symmSpace m, g X = (Z₀ * toMat X.1).trace := fun X ↦ by
    have hsum : X.1 = ∑ s : Fin m × Fin m, X.1 s • (Pi.single s (1 : ℝ) : Fin m × Fin m → ℝ) := by
      funext s
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hX : X = ∑ s : Fin m × Fin m, X.1 s • symProj m (Pi.single s (1 : ℝ)) := by
      conv_lhs => rw [← symProj_coe X, hsum, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ map_smul (symProj m) (X.1 s) _
    conv_lhs => rw [hX, map_sum]
    rw [Fintype.sum_prod_type]
    simp only [map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, toMat]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [X.2 i j]
    dsimp only [Z₀]
    ring
  let I_sym : symmSpace m :=
    ⟨fun ij ↦ if ij.1 = ij.2 then 1 else 0, fun i j ↦ by simp [eq_comm]⟩
  have htoMat_I : toMat I_sym.1 = 1 := by
    ext i j; simp [toMat, I_sym, Matrix.one_apply]
  have hI_posDef : (toMat I_sym.1).PosDef := by
    rw [htoMat_I]; exact Matrix.PosDef.one
  have hI_mem : I_sym ∈ K_set := Set.mem_iUnion.mpr ⟨0, by simpa [P_cone] using hI_posDef⟩
  have hgI_pos : 0 < g I_sym := hg_pos I_sym hI_mem
  have hZ₀_ne : Z₀ ≠ 0 := fun h0 ↦ by
    have htr0 : g I_sym = 0 := by rw [hg_trace, h0, zero_mul, Matrix.trace_zero]
    linarith
  have hZ₀_orth : ∀ b : ι, (Z₀ * M b).trace = 0 := fun b ↦ by
    let eb : ι → ℝ := Pi.single b (1 : ℝ)
    have hLb : (Z₀ * M b).trace = g (L eb) := by
      rw [hg_trace, htoMat_L]
      congr 2
      simp [eb]
    rw [hLb]
    by_contra hne
    let t : ℝ := (g I_sym + 1) / g (L eb)
    have hmem : I_sym - L (t • eb) ∈ K_set :=
      Set.mem_iUnion.mpr ⟨t • eb, by simpa [P_cone] using hI_posDef⟩
    have hpos := hg_pos _ hmem
    rw [map_sub, map_smul, map_smul, smul_eq_mul] at hpos
    have ht_mul : t * g (L eb) = g I_sym + 1 := div_mul_cancel₀ _ hne
    linarith
  have hZ₀_psd : Z₀.PosSemidef := by
    have hHerm : Z₀.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hZ₀_symm
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    let Vmat : symmSpace m := ⟨fun ij ↦ v ij.1 * v ij.2, fun i j ↦ mul_comm _ _⟩
    have hV_psd : (toMat Vmat.1).PosSemidef := by
      have hVherm : (toMat Vmat.1).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (isSymm_toMat Vmat)
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hVherm fun u ↦ ?_
      have heq : star u ⬝ᵥ (toMat Vmat.1 *ᵥ u) = (∑ i : Fin m, u i * v i) ^ 2 := by
        simp only [toMat, Vmat, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact sq_nonneg _
    have hgV_eq : g Vmat = star v ⬝ᵥ (Z₀ *ᵥ v) := by
      rw [hg_trace]
      simp only [toMat, Vmat, star_trivial, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    by_contra hneg
    push Not at hneg
    let ε : ℝ := (-g Vmat) / (2 * g I_sym)
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    let Wε : symmSpace m := Vmat + ε • I_sym
    have htoMat_Wε : toMat Wε.1 = toMat Vmat.1 + ε • toMat I_sym.1 := by
      ext i j; simp [toMat, Wε]
    have hWε_posDef : (toMat Wε.1).PosDef := by
      rw [posDef_iff_sphere_pos (isSymm_toMat Wε)]
      intro u hu
      have h1 : 0 ≤ u.ofLp ⬝ᵥ (toMat Vmat.1 *ᵥ u.ofLp) := by
        simpa using hV_psd.dotProduct_mulVec_nonneg u.ofLp
      have h2 : 0 < u.ofLp ⬝ᵥ ((ε • toMat I_sym.1) *ᵥ u.ofLp) :=
        (posDef_iff_sphere_pos ((isSymm_toMat I_sym).smul ε)).mp
          (posDef_smul_of_pos hI_posDef hε_pos) u hu
      rw [htoMat_Wε, Matrix.add_mulVec, dotProduct_add]
      linarith
    have hWε_mem : Wε ∈ K_set := Set.mem_iUnion.mpr ⟨0, by simpa [P_cone] using hWε_posDef⟩
    have hgWε : 0 < g Wε := hg_pos Wε hWε_mem
    have hval : g Wε = g Vmat / 2 := by
      change g (Vmat + ε • I_sym) = g Vmat / 2
      rw [map_add, map_smul, smul_eq_mul]
      dsimp only [ε]
      field_simp [ne_of_gt hgI_pos]
      ring
    linarith
  exact ⟨Z₀, hZ₀_ne, hZ₀_psd, hZ₀_orth⟩

private lemma sum_split_emb {β M : Type*} [Fintype β] [DecidableEq β] [AddCommMonoid M]
    {R : ℕ} (cJ : Fin R ↪ β) (f : β → M) :
    ∑ s : β, f s = (∑ j : Fin R, f (cJ j)) +
      ∑ u : ({s : β | s ∉ Finset.univ.image cJ} : Set β), f u.1 := by
  let Jset : Finset β := Finset.univ.image cJ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : β ↦ s ∈ Jset) f]
  congr 1
  · have hflt : Finset.univ.filter (fun s : β ↦ s ∈ Jset) = Jset := by ext s; simp
    rw [hflt]
    exact Finset.sum_image fun _ _ _ _ h ↦ cJ.injective h
  · exact (Finset.sum_bij (fun (u : ({s : β | s ∉ Jset} : Set β)) _ ↦ u.1)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm

private lemma exists_cramer_kernel_matrix {σ α β : Type*} [Finite α] [Fintype β]
    (T_poly : Matrix α β (MvPolynomial σ ℚ))
    {p : σ → ℝ} (hp : AlgebraicIndependent ℚ p)
    {y₁ : β → ℝ} (hy₁ : (T_poly.map (MvPolynomial.aeval p)) *ᵥ y₁ = 0) :
    ∃ (S : Set β) (_ : Fintype S) (K_poly : Matrix β S (MvPolynomial σ ℚ)) (w₀ : S → ℝ),
      T_poly * K_poly = 0 ∧
      (K_poly.map (MvPolynomial.aeval p)) *ᵥ w₀ = y₁ := by
  classical
  cases nonempty_fintype α
  let T₀ : Matrix α β ℝ := T_poly.map (MvPolynomial.aeval p)
  let R : ℕ := T₀.rank
  obtain ⟨rB, cJ, hdet_p⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := T₀) (p := R)).mp le_rfl
  let Jset : Finset β := Finset.univ.image cJ
  let Jbar : Set β := {s : β | s ∉ Jset}
  let invJ : ∀ s : β, s ∈ Jset → Fin R := fun s hs ↦
    Classical.choose (Finset.mem_image.mp hs)
  have hcJ_invJ : ∀ (s : β) (hs : s ∈ Jset), cJ (invJ s hs) = s := fun s hs ↦
    (Classical.choose_spec (Finset.mem_image.mp hs)).2
  have hinvJ_cJ : ∀ (j : Fin R) (hj : cJ j ∈ Jset), invJ (cJ j) hj = j := fun j hj ↦
    cJ.injective (hcJ_invJ (cJ j) hj)
  let A_poly : Matrix (Fin R) (Fin R) (MvPolynomial σ ℚ) := T_poly.submatrix rB cJ
  let B_poly : Matrix (Fin R) Jbar (MvPolynomial σ ℚ) := fun i u ↦ T_poly (rB i) u.1
  let D_poly : MvPolynomial σ ℚ := A_poly.det
  let K_poly : Matrix β Jbar (MvPolynomial σ ℚ) := fun s u ↦
    if hs : s ∈ Jset then -((A_poly.adjugate * B_poly) (invJ s hs) u)
    else if (⟨s, hs⟩ : Jbar) = u then D_poly else 0
  let φ_p : MvPolynomial σ ℚ →+* ℝ := (MvPolynomial.aeval (R := ℚ) p).toRingHom
  let A₀ : Matrix (Fin R) (Fin R) ℝ := T₀.submatrix rB cJ
  let B₀ : Matrix (Fin R) Jbar ℝ := fun i u ↦ T₀ (rB i) u.1
  have hD₀ : φ_p D_poly = A₀.det := by
    have hmap := RingHom.map_det φ_p A_poly
    exact hmap
  have hK_on_J : ∀ (j : Fin R) (u : Jbar),
      K_poly (cJ j) u = -((A_poly.adjugate * B_poly) j u) := fun j u ↦ by
    have hj : cJ j ∈ Jset := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    simp [K_poly, hj, hinvJ_cJ j hj]
  have hK_off_J : ∀ (v u : Jbar),
      K_poly v.1 u = if v = u then D_poly else 0 := fun ⟨s, hs⟩ u ↦ by
    have hs' : s ∉ Jset := hs
    simp [K_poly, hs']
  have hTK_rB : ∀ (i : Fin R) (u : Jbar), (T_poly * K_poly) (rB i) u = 0 := fun i u ↦ by
    rw [Matrix.mul_apply, sum_split_emb cJ]
    have hs1 : ∑ j : Fin R, T_poly (rB i) (cJ j) * K_poly (cJ j) u =
        -((A_poly * (A_poly.adjugate * B_poly)) i u) := by
      simp_rw [hK_on_J, mul_neg, Finset.sum_neg_distrib]
      rfl
    have hs2 : ∑ v : Jbar, T_poly (rB i) v.1 * K_poly v.1 u = D_poly * B_poly i u := by
      simp_rw [hK_off_J]
      rw [Finset.sum_eq_single u]
      · simp [B_poly, mul_comm]
      · intro v _ hvu; simp [hvu]
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    rw [hs1, hs2, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul]
    exact neg_add_cancel (D_poly * B_poly i u)
  have hTK_zero : T_poly * K_poly = 0 := by
    refine Matrix.ext fun r u ↦ ?_
    rw [Matrix.zero_apply]
    refine algebraicIndependent_iff.mp hp _ ?_
    let C_sub : Matrix β (Fin R) ℝ := (T₀ᵀ).submatrix id rB
    have hker_sub : LinearMap.ker C_sub.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hv_cJ : A₀ᵀ *ᵥ v = 0 := funext fun j ↦ congr_fun hv (cJ j)
      have hadj := congrArg (fun x ↦ (A₀ᵀ).adjugate *ᵥ x) hv_cJ
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
      ext i
      exact (mul_eq_zero.mp (congr_fun hadj i)).resolve_left hdet_p
    have hfin_sub : Module.finrank ℝ (LinearMap.range C_sub.mulVecLin) = R := by
      have hrn := LinearMap.finrank_range_add_finrank_ker C_sub.mulVecLin
      rw [hker_sub, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin] at hrn
      exact hrn
    have hle_range : LinearMap.range C_sub.mulVecLin ≤ LinearMap.range (T₀ᵀ).mulVecLin := by
      rintro _ ⟨v, rfl⟩
      refine ⟨fun row ↦ ∑ i : Fin R, if row = rB i then v i else 0, ?_⟩
      ext s
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, C_sub, Matrix.submatrix_apply,
        id_eq]
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (rB i)]
      · simp
      · intro row _ hne; simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hfin_T₀T : Module.finrank ℝ (LinearMap.range (T₀ᵀ).mulVecLin) = R := by
      change (T₀ᵀ).rank = R
      rw [Matrix.rank_transpose]
    have heq_range : LinearMap.range C_sub.mulVecLin = LinearMap.range (T₀ᵀ).mulVecLin :=
      Submodule.eq_of_le_of_finrank_le hle_range (by omega)
    have hrow_mem : (T₀ᵀ).mulVecLin (Pi.single r (1 : ℝ)) ∈ LinearMap.range C_sub.mulVecLin := by
      rw [heq_range]
      exact ⟨Pi.single r (1 : ℝ), rfl⟩
    obtain ⟨α_vec, hα_vec⟩ := hrow_mem
    have hrow_eq : ∀ s : β, T₀ r s = ∑ i : Fin R, α_vec i * T₀ (rB i) s := fun s ↦ by
      have hs := (congr_fun hα_vec s).symm
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, C_sub, Matrix.submatrix_apply,
        Matrix.transpose_apply, id_eq, Pi.single_apply] at hs
      rw [Finset.sum_eq_single r (fun x _ hne ↦ by simp [hne])
        (fun hm ↦ (hm (Finset.mem_univ r)).elim)] at hs
      simpa [mul_comm] using hs
    change φ_p ((T_poly * K_poly) r u) = 0
    rw [Matrix.mul_apply, map_sum]
    simp_rw [map_mul]
    change ∑ s : β, T₀ r s * φ_p (K_poly s u) = 0
    simp_rw [hrow_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hzero_i : ∑ s : β, T₀ (rB i) s * φ_p (K_poly s u) = 0 := by
      have h := congrArg φ_p (hTK_rB i u)
      simpa [Matrix.mul_apply, map_sum, map_mul, T₀, φ_p] using h
    rw [hzero_i, mul_zero]
  let w₁ : Jbar → ℝ := fun u ↦ y₁ u.1
  let w₀ : Jbar → ℝ := A₀.det⁻¹ • w₁
  have hy₁_rB : A₀ *ᵥ (fun j ↦ y₁ (cJ j)) + B₀ *ᵥ w₁ = 0 := by
    ext i
    have hi : ∑ s : β, T₀ (rB i) s * y₁ s = 0 := congr_fun hy₁ (rB i)
    rw [sum_split_emb cJ] at hi
    exact hi
  have hy₁_on_J : A₀.det • (fun j ↦ y₁ (cJ j)) = -(A₀.adjugate *ᵥ (B₀ *ᵥ w₁)) := by
    have hadj := congrArg (fun v ↦ A₀.adjugate *ᵥ v) (eq_neg_of_add_eq_zero_left hy₁_rB)
    simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_neg] using hadj
  have hw₀_spec : (K_poly.map (MvPolynomial.aeval p)) *ᵥ w₀ = y₁ := by
    have hK_map_adj : ∀ (j : Fin R) (u : Jbar),
        φ_p ((A_poly.adjugate * B_poly) j u) = (A₀.adjugate * B₀) j u := fun j u ↦ by
      have hadj : (A_poly.adjugate).map φ_p = A₀.adjugate := by
        change φ_p.mapMatrix A_poly.adjugate = A₀.adjugate
        rw [RingHom.map_adjugate]
        rfl
      rw [Matrix.mul_apply, map_sum]
      simp_rw [map_mul]
      rw [Matrix.mul_apply, ← hadj]
      rfl
    ext s
    by_cases hs : s ∈ Jset
    · let j := invJ s hs
      have hcj : cJ j = s := hcJ_invJ s hs
      rw [← hcj]
      change ∑ u : Jbar, φ_p (K_poly (cJ j) u) * (A₀.det⁻¹ * w₁ u) = y₁ (cJ j)
      simp_rw [hK_on_J, map_neg, hK_map_adj]
      have h1 : ∑ u : Jbar, -((A₀.adjugate * B₀) j u) * (A₀.det⁻¹ * w₁ u) =
          A₀.det⁻¹ * -(((A₀.adjugate * B₀) *ᵥ w₁) j) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_neg]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hmul_eq : ((A₀.adjugate * B₀) *ᵥ w₁) j = (A₀.adjugate *ᵥ (B₀ *ᵥ w₁)) j := by
        rw [← Matrix.mulVec_mulVec]
      rw [h1, hmul_eq]
      have hj_eq := congr_fun hy₁_on_J j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hj_eq
      rw [← hj_eq, inv_mul_cancel_left₀ hdet_p]
    · change ∑ u : Jbar, φ_p (K_poly s u) * (A₀.det⁻¹ * w₁ u) = y₁ s
      have hK_s : ∀ u : Jbar, K_poly s u = if (⟨s, hs⟩ : Jbar) = u then D_poly else 0 :=
        hK_off_J ⟨s, hs⟩
      simp_rw [hK_s]
      rw [Finset.sum_eq_single (⟨s, hs⟩ : Jbar)]
      · simp only [↓reduceIte, hD₀, w₁]
        have hdet_A₀ : A₀.det ≠ 0 := hdet_p
        field_simp [hdet_A₀]
      · intro u _ hne
        simp [hne.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  exact ⟨Jbar, inferInstance, K_poly, w₀, hTK_zero, hw₀_spec⟩

private lemma posDef_submatrix_equiv_iff {κ₁ κ₂ : Type*} (e : κ₁ ≃ κ₂) (A : Matrix κ₂ κ₂ ℝ) :
    (A.submatrix e e).PosDef ↔ A.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e.injective⟩
  have h' := h.submatrix e.symm.injective
  have heq : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j; simp
  rwa [heq] at h'

/-- **Generic Semidefinite Pencil Stability**: if $N_b(X) \in \mathrm{Mat}_{\kappa \times \kappa}
(\mathbb{Q}[X_\sigma])$ ($b \in \iota$) is a finite family of symmetric rational-polynomial
matrices over a $\mathbb{Q}$-algebraically independent point $p \in \mathbb{R}^\sigma$, and
arbitrarily close to $p$ there exist points $q$ at which some real linear combination
$\sum_{b \in \iota} c_b N_b(q)$ is positive definite, then there exists
$c \colon \iota \to \mathbb{R}$ such that $\sum_{b \in \iota} c_b N_b(p)$ is positive definite. -/
theorem exists_posDef_at_generic_of_frequently
    {σ κ ι : Type*} [Finite σ] [Finite κ] [Fintype ι]
    (N : ι → Matrix κ κ (MvPolynomial σ ℚ))
    (hN_symm : ∀ b : ι, (N b)ᵀ = N b)
    {p : σ → ℝ} (hp : AlgebraicIndependent ℚ p)
    (hfreq : ∃ᶠ q in 𝓝 p,
      ∃ c : ι → ℝ, (∑ b : ι, c b • (N b).map (MvPolynomial.aeval q)).PosDef) :
    ∃ c : ι → ℝ, (∑ b : ι, c b • (N b).map (MvPolynomial.aeval p)).PosDef := by
  classical
  cases nonempty_fintype κ
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨0, ⟨by ext i; exact isEmptyElim i, fun x hx ↦ ?_⟩⟩
    exact False.elim (hx (Finsupp.ext fun i ↦ isEmptyElim i))
  · let m : ℕ := Fintype.card κ
    have hm : 0 < m := Fintype.card_pos
    let eκ : Fin m ≃ κ := (Fintype.equivFin κ).symm
    let N' : ι → Matrix (Fin m) (Fin m) (MvPolynomial σ ℚ) := fun b ↦ (N b).submatrix eκ eκ
    have hN'_symm : ∀ b : ι, (N' b)ᵀ = N' b := fun b ↦
      Matrix.ext fun i j ↦ congr_fun (congr_fun (hN_symm b) (eκ i)) (eκ j)
    have hsub_sum : ∀ (q : σ → ℝ) (c : ι → ℝ),
        (∑ b : ι, c b • (N b).map (MvPolynomial.aeval q)).submatrix eκ eκ =
          ∑ b : ι, c b • (N' b).map (MvPolynomial.aeval q) := fun q c ↦ by
      ext i j
      simp [N', Matrix.sum_apply]
    suffices hfin : ∃ c : ι → ℝ, (∑ b : ι, c b • (N' b).map (MvPolynomial.aeval p)).PosDef by
      obtain ⟨c, hc⟩ := hfin
      exact ⟨c, (posDef_submatrix_equiv_iff eκ _).mp (by rwa [hsub_sum])⟩
    by_contra hnot
    have hM_p_symm : ∀ b : ι, ((N' b).map (MvPolynomial.aeval p)).IsSymm := fun b ↦
      Matrix.ext fun i j ↦ congrArg (MvPolynomial.aeval p) (congr_fun (congr_fun (hN'_symm b) i) j)
    obtain ⟨Z₀, hZ₀_ne, hZ₀_psd, hZ₀_orth⟩ :=
      exists_dual_psd_certificate hm (fun b ↦ (N' b).map (MvPolynomial.aeval p)) hM_p_symm hnot
    let κ₂ := Fin m × Fin m
    let y₀ : κ₂ → ℝ := fun s ↦ Z₀ s.1 s.2
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hZ₀_ne (Matrix.ext fun i j ↦ congr_fun h0 (i, j))
    let S₀ : ℝ := ∑ s : κ₂, (y₀ s) ^ 2
    have hS₀_pos : 0 < S₀ := by
      obtain ⟨s₀, hs₀⟩ : ∃ s : κ₂, y₀ s ≠ 0 := Function.ne_iff.mp hy₀_ne
      exact Finset.sum_pos' (fun s _ ↦ sq_nonneg (y₀ s))
        ⟨s₀, Finset.mem_univ s₀, sq_pos_of_ne_zero hs₀⟩
    let r_norm : ℝ := Real.sqrt S₀
    have hr_pos : 0 < r_norm := Real.sqrt_pos.mpr hS₀_pos
    let Z₁ : Matrix (Fin m) (Fin m) ℝ := r_norm⁻¹ • Z₀
    let y₁ : κ₂ → ℝ := fun s ↦ Z₁ s.1 s.2
    have hy₁_norm : ∑ s : κ₂, (y₁ s) ^ 2 = 1 := by
      have heq : (∑ s : κ₂, (y₁ s) ^ 2) = (r_norm⁻¹ ^ 2) * S₀ := by
        dsimp only [y₁, Z₁, S₀, y₀]
        simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [heq, inv_pow, Real.sq_sqrt (le_of_lt hS₀_pos), inv_mul_cancel₀ (ne_of_gt hS₀_pos)]
    have hZ₁_psd : Z₁.PosSemidef := hZ₀_psd.smul (le_of_lt (inv_pos.mpr hr_pos))
    let C₁ : Matrix (Fin m) (Fin m) ℝ := (CFC.sqrt Z₁)ᵀ
    have hC₁_sq : C₁ᵀ * C₁ = Z₁ := by
      dsimp only [C₁]
      rw [Matrix.transpose_transpose]
      exact hZ₁_psd.sqrt_mul_transpose_sqrt
    let EQ := κ₂ ⊕ ι
    let T_poly : Matrix EQ κ₂ (MvPolynomial σ ℚ) := fun r s ↦
      match r with
      | Sum.inl ij =>
        (if s = ij then 1 else 0) - (if s = (ij.2, ij.1) then 1 else 0)
      | Sum.inr b => N' b s.1 s.2
    have hy₁_ker : (T_poly.map (MvPolynomial.aeval p)) *ᵥ y₁ = 0 := by
      ext r
      rcases r with ⟨i, j⟩ | b
      · change ∑ s : κ₂, MvPolynomial.aeval p
            ((if s = (i, j) then (1 : MvPolynomial σ ℚ) else 0) -
             (if s = (j, i) then 1 else 0)) * y₁ s = 0
        have hs : ∀ s : κ₂, MvPolynomial.aeval p
            ((if s = (i, j) then (1 : MvPolynomial σ ℚ) else 0) -
             (if s = (j, i) then 1 else 0)) * y₁ s =
            (if s = (i, j) then y₁ s else 0) - (if s = (j, i) then y₁ s else 0) := fun s ↦ by
          rw [map_sub]
          split_ifs <;> simp
        simp_rw [hs, Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hZ₁_symm : Z₁ i j = Z₁ j i := by
          have h := Matrix.isHermitian_iff_isSymm.mp hZ₁_psd.1
          exact congr_fun (congr_fun h j) i
        exact sub_eq_zero.mpr hZ₁_symm
      · change ∑ s : κ₂, MvPolynomial.aeval p (N' b s.1 s.2) * y₁ s = 0
        have htr : ∑ s : κ₂, MvPolynomial.aeval p (N' b s.1 s.2) * y₁ s =
            r_norm⁻¹ * (Z₀ * (N' b).map (MvPolynomial.aeval p)).trace := by
          rw [Fintype.sum_prod_type]
          simp only [y₁, Z₁, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
            Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hNb_symm : (N' b) j i = (N' b) i j := congr_fun (congr_fun (hN'_symm b) i) j
          rw [hNb_symm]
          ring
        rw [htr, hZ₀_orth b, mul_zero]
    obtain ⟨ρ, hρ_fin, K_poly, w₀, hTK_zero, hw₀_spec⟩ :=
      exists_cramer_kernel_matrix T_poly hp hy₁_ker
    let Y_var := κ₂ ⊕ ↥ρ
    let symY_entry : κ₂ → MvPolynomial (σ ⊕ Y_var) ℚ := fun s ↦
      ∑ u : ρ, MvPolynomial.rename Sum.inl (K_poly s u) *
        MvPolynomial.X (Sum.inr (Sum.inr u))
    let F : (κ₂ ⊕ Unit) → MvPolynomial (σ ⊕ Y_var) ℚ := fun eq_idx ↦
      match eq_idx with
      | Sum.inl (i, j) =>
        (∑ k : Fin m, MvPolynomial.X (Sum.inr (Sum.inl (k, i))) *
          MvPolynomial.X (Sum.inr (Sum.inl (k, j)))) - symY_entry (i, j)
      | Sum.inr () =>
        (∑ s : κ₂, (symY_entry s) ^ 2) - 1
    let η₀ : Y_var → ℝ := Sum.elim (fun s ↦ C₁ s.1 s.2) w₀
    have haeval_symY : ∀ (q : σ → ℝ) (η_q : Y_var → ℝ) (s : κ₂),
        MvPolynomial.aeval (Sum.elim q η_q) (symY_entry s) =
          ((K_poly.map (MvPolynomial.aeval q)) *ᵥ (fun u ↦ η_q (Sum.inr u))) s :=
      fun q η_q s ↦ by
        simp [symY_entry, map_sum, map_mul, MvPolynomial.aeval_rename, Matrix.mulVec, dotProduct]
    have hF_zero : ∀ eq_idx : κ₂ ⊕ Unit, MvPolynomial.aeval (Sum.elim p η₀) (F eq_idx) = 0 := by
      rintro (⟨i, j⟩ | ⟨⟩)
      · simp only [F, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inr,
          haeval_symY]
        have hc_eq : (∑ k : Fin m, C₁ k i * C₁ k j) = Z₁ i j := by
          rw [← hC₁_sq, Matrix.mul_apply]
          rfl
        have hw_eq : ((K_poly.map (MvPolynomial.aeval p)) *ᵥ w₀) (i, j) = Z₁ i j :=
          congr_fun hw₀_spec (i, j)
        dsimp only [η₀]
        simp only [Sum.elim_inl, Sum.elim_inr, hc_eq, hw_eq, sub_self]
      · simp only [F, map_sub, map_sum, map_pow, map_one, haeval_symY]
        have hw_eq : (fun u ↦ η₀ (Sum.inr u)) = w₀ := rfl
        rw [hw_eq, hw₀_spec, hy₁_norm, sub_self]
    obtain ⟨U, η, hU_open, hp_U, _, _, hη_zero⟩ :=
      exists_continuous_aeval_eq_zero_near_generic F hp hF_zero
    obtain ⟨q, ⟨c, hc_posDef⟩, hq_U⟩ := (hfreq.and_eventually (hU_open.mem_nhds hp_U)).exists
    have hc_posDef' : (∑ b : ι, c b • (N' b).map (MvPolynomial.aeval q)).PosDef := by
      rw [← hsub_sum q c]
      exact (posDef_submatrix_equiv_iff eκ
        (∑ b : ι, c b • (N b).map (MvPolynomial.aeval q))).mpr hc_posDef
    let C_q : Matrix (Fin m) (Fin m) ℝ := fun i j ↦ η q (Sum.inl (i, j))
    let w_q : ρ → ℝ := fun u ↦ η q (Sum.inr u)
    let y_q : κ₂ → ℝ := (K_poly.map (MvPolynomial.aeval q)) *ᵥ w_q
    let Z_q : Matrix (Fin m) (Fin m) ℝ := C_qᵀ * C_q
    have hZq_eq : ∀ i j : Fin m, Z_q i j = y_q (i, j) := fun i j ↦ by
      have h0 := hη_zero q hq_U (Sum.inl (i, j))
      simp only [F, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inr,
        haeval_symY] at h0
      exact sub_eq_zero.mp h0
    have hyq_norm : ∑ s : κ₂, (y_q s) ^ 2 = 1 := by
      have h0 := hη_zero q hq_U (Sum.inr ())
      simp only [F, map_sub, map_sum, map_pow, map_one, haeval_symY] at h0
      exact sub_eq_zero.mp h0
    have hZq_ne : Z_q ≠ 0 := fun h0 ↦ by
      have hsum0 : ∑ s : κ₂, (y_q s) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hs0 : y_q s = 0 := by rw [← hZq_eq s.1 s.2, h0, Matrix.zero_apply]
        rw [hs0, sq, mul_zero]
      linarith
    have hyq_ker : (T_poly.map (MvPolynomial.aeval q)) *ᵥ y_q = 0 := by
      dsimp only [y_q]
      rw [Matrix.mulVec_mulVec]
      have hmul :
          (T_poly.map (MvPolynomial.aeval q)) * (K_poly.map (MvPolynomial.aeval q)) = 0 := by
        refine Matrix.ext fun r u ↦ ?_
        rw [Matrix.mul_apply, Matrix.zero_apply]
        have h0 := congrArg (MvPolynomial.aeval q) (congr_fun (congr_fun hTK_zero r) u)
        simpa [Matrix.mul_apply, map_sum, map_mul] using h0
      rw [hmul, Matrix.zero_mulVec]
    have hZq_orth : ∀ b : ι, (Z_q * (N' b).map (MvPolynomial.aeval q)).trace = 0 := fun b ↦ by
      have hb0 : ∑ s : κ₂, MvPolynomial.aeval q (N' b s.1 s.2) * y_q s = 0 :=
        congr_fun hyq_ker (Sum.inr b)
      rw [Fintype.sum_prod_type] at hb0
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
      rw [← hb0]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hNb_symm : (N' b) j i = (N' b) i j := congr_fun (congr_fun (hN'_symm b) i) j
      rw [hZq_eq i j, hNb_symm, mul_comm]
    let M_q : Matrix (Fin m) (Fin m) ℝ := ∑ b : ι, c b • (N' b).map (MvPolynomial.aeval q)
    have hMq_symm : M_q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hc_posDef'.1
    have htr_zero : (Z_q * M_q).trace = 0 := by
      dsimp only [M_q]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, hZq_orth b, smul_zero]
    have htr_eq : (Z_q * M_q).trace =
        ∑ k : Fin m, (fun j ↦ C_q k j) ⬝ᵥ (M_q *ᵥ fun j ↦ C_q k j) := by
      calc (Z_q * M_q).trace
          = ∑ i : Fin m, ∑ j : Fin m, (∑ k : Fin m, C_q k i * C_q k j) * M_q j i := rfl
        _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, C_q k i * M_q i j * C_q k j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [show M_q j i = M_q i j from congr_fun (congr_fun hMq_symm i) j]
              ring
        _ = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, C_q k i * M_q i j * C_q k j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, C_q k i * M_q i j * C_q k j :=
            Finset.sum_comm
        _ = ∑ k : Fin m, (fun j ↦ C_q k j) ⬝ᵥ (M_q *ᵥ fun j ↦ C_q k j) :=
            Finset.sum_congr rfl fun k _ ↦ by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hCq_ne : C_q ≠ 0 := fun h0 ↦ hZq_ne (by simp [Z_q, h0])
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin m, (fun j ↦ C_q k j) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hCq_ne (Matrix.ext fun k j ↦ congr_fun (hall k) j)
    have htr_pos : 0 < (Z_q * M_q).trace := by
      rw [htr_eq]
      refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · simpa using hc_posDef'.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ C_q k j)
      · simpa using hc_posDef'.dotProduct_mulVec_pos hk₀
    linarith

end DualCertificateAndGenericKernel

end EuclideanGeometry
