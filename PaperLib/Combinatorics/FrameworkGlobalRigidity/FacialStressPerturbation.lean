module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.UniversalRigidity

import PaperLib.Combinatorics.FrameworkGlobalRigidity.CramerStressProjector
import PaperLib.Combinatorics.FrameworkGlobalRigidity.SemidefinitePencilStability
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Ternary Facial Stress Perturbation and Generic Super-Stability Descent

This module completes the proof of the Gortler--Thurston generic universal rigidity necessity
theorem under standard Lean axioms. Given the Borwein--Wolkowicz facial stress chain produced in
`FacialStressChain.lean`, a multiscale ternary perturbation $b_m = 3^r - 3^{r - m}$ constructs
nearby configurations $q(t) \to p$ ($t \to 0^+$) carrying positive-semidefinite equilibrium
stresses of maximal rank $|V| - d - 1$. Restricting the Cramer polynomial stress-matrix pencil of
`CramerStressProjector.lean` to the complement $I$ of an affine basis of $p$ and applying
`exists_posDef_at_generic_of_frequently` yields a maximal-rank positive-semidefinite equilibrium
stress at the generic configuration $p$ itself.

## Main declarations

* `EuclideanGeometry.gortlerThurston_exists_posSemidef_stressMatrix_rank_aux`: standard-Lean-axiom
  proof of Gortler--Thurston positive-semidefinite maximal-rank equilibrium stress necessity.
-/

public section

open scoped EuclideanGeometry InnerProductSpace Matrix Topology

namespace EuclideanGeometry

section TernaryExponentsAndMatrixContinuity

private def ternExp (r : ℕ) (m : Fin r) : ℕ :=
  3 ^ r - 3 ^ (r - m.1)

private lemma ternExp_lt_pow (r : ℕ) (m : Fin r) : ternExp r m + 3 ≤ 3 ^ r := by
  have hm_lt : m.1 < r := m.2
  have h1 : 1 ≤ r - m.1 := by omega
  have hpow_ge : 3 ≤ 3 ^ (r - m.1) := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ (r - m.1) := Nat.pow_le_pow_right (by decide) h1
  have hpow_le : 3 ^ (r - m.1) ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le r m.1)
  dsimp only [ternExp]
  omega

private lemma ternExp_off_gt {r : ℕ} {m i j : Fin r} (h : min i.1 j.1 < m.1) :
    ternExp r i + ternExp r j + 1 ≤ 2 * ternExp r m := by
  have h_wlog : ∀ a b : Fin r, a.1 ≤ b.1 → a.1 < m.1 →
      ternExp r a + ternExp r b + 1 ≤ 2 * ternExp r m := by
    intro a b _ ham
    have hrm_le : r - m.1 ≤ r - a.1 - 1 := by omega
    have hpow_m : 3 ^ (r - m.1) ≤ 3 ^ (r - a.1 - 1) :=
      Nat.pow_le_pow_right (by decide) hrm_le
    have hra_eq : r - a.1 = (r - a.1 - 1) + 1 := by omega
    have hpow_a : 3 ^ (r - a.1) = 3 * 3 ^ (r - a.1 - 1) := by
      calc 3 ^ (r - a.1) = 3 ^ ((r - a.1 - 1) + 1) := congrArg (3 ^ ·) hra_eq
        _ = 3 * 3 ^ (r - a.1 - 1) := by rw [pow_succ]; ring
    have h1_b : 1 ≤ r - b.1 := by have := b.2; omega
    have hpow_b : 3 ≤ 3 ^ (r - b.1) := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (r - b.1) := Nat.pow_le_pow_right (by decide) h1_b
    have ha_le : 3 ^ (r - a.1) ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le r a.1)
    have hb_le : 3 ^ (r - b.1) ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le r b.1)
    have hm_le : 3 ^ (r - m.1) ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le r m.1)
    dsimp only [ternExp]
    omega
  rcases le_total i.1 j.1 with hij | hji
  · exact h_wlog i j hij (by rwa [min_eq_left hij] at h)
  · rw [add_comm (ternExp r i) (ternExp r j)]
    exact h_wlog j i hji (by rwa [min_eq_right hji] at h)

private lemma ternExp_defect_ge {r : ℕ} {m i : Fin r} (h : i.1 < m.1) :
    ternExp r i + (3 ^ r + 1) ≤ 2 * ternExp r m := by
  have hrm_le : r - m.1 ≤ r - i.1 - 1 := by omega
  have hpow_m : 3 ^ (r - m.1) ≤ 3 ^ (r - i.1 - 1) :=
    Nat.pow_le_pow_right (by decide) hrm_le
  have hpow_pos : 1 ≤ 3 ^ (r - i.1 - 1) := Nat.one_le_pow _ 3 (by decide)
  have hri_eq : r - i.1 = (r - i.1 - 1) + 1 := by omega
  have hpow_i : 3 ^ (r - i.1) = 3 * 3 ^ (r - i.1 - 1) := by
    calc 3 ^ (r - i.1) = 3 ^ ((r - i.1 - 1) + 1) := congrArg (3 ^ ·) hri_eq
      _ = 3 * 3 ^ (r - i.1 - 1) := by rw [pow_succ]; ring
  have hi_le : 3 ^ (r - i.1) ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le r i.1)
  have hm_le : 3 ^ (r - m.1) ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le r m.1)
  dsimp only [ternExp]
  omega

private lemma ternExp_strictMono {r : ℕ} {i j : Fin r} (h : i.1 < j.1) :
    ternExp r i < ternExp r j := by
  have hj_lt : j.1 < r := j.2
  have hsub_lt : r - j.1 < r - i.1 := by omega
  have hpow_lt : 3 ^ (r - j.1) < 3 ^ (r - i.1) := Nat.pow_lt_pow_right (by decide) hsub_lt
  have hi_le : 3 ^ (r - i.1) ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le r i.1)
  dsimp only [ternExp]
  omega

private lemma ternExp_le_of_le {r : ℕ} {i j : Fin r} (h : i.1 ≤ j.1) :
    ternExp r i ≤ ternExp r j := by
  rcases eq_or_lt_of_le h with heq | hlt
  · rw [Fin.ext heq]
  · exact le_of_lt (ternExp_strictMono hlt)

private lemma ternExp_add_eq_two_mul_iff {r : ℕ} {m i j : Fin r} :
    ternExp r i + ternExp r j = 2 * ternExp r m ↔ i = m ∧ j = m := by
  refine ⟨fun heq ↦ ?_, fun ⟨hi, hj⟩ ↦ by rw [hi, hj]; ring⟩
  have hmin : m.1 ≤ min i.1 j.1 := by
    by_contra hlt
    have hgt := ternExp_off_gt (lt_of_not_ge hlt)
    omega
  have hmi : m.1 ≤ i.1 := le_trans hmin (min_le_left _ _)
  have hmj : m.1 ≤ j.1 := le_trans hmin (min_le_right _ _)
  have hbi : ternExp r m ≤ ternExp r i := ternExp_le_of_le hmi
  have hbj : ternExp r m ≤ ternExp r j := ternExp_le_of_le hmj
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hlt : ternExp r m < ternExp r i :=
      ternExp_strictMono (lt_of_le_of_ne hmi fun h ↦ hne (Fin.ext h.symm))
    omega
  · by_contra hne
    have hlt : ternExp r m < ternExp r j :=
      ternExp_strictMono (lt_of_le_of_ne hmj fun h ↦ hne (Fin.ext h.symm))
    omega

private lemma continuous_sum_real {X α : Type*} [TopologicalSpace X]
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

private lemma continuous_prod_real {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∏ b ∈ insert a s, f b x) = fun x ↦ f a x * ∏ b ∈ s, f b x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousAt_sum_real {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) {x₀ : X} (hf : ∀ a ∈ s, ContinuousAt (f a) x₀) :
    ContinuousAt (fun x ↦ ∑ a ∈ s, f a x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousAt_prod_real {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) {x₀ : X} (hf : ∀ a ∈ s, ContinuousAt (f a) x₀) :
    ContinuousAt (fun x ↦ ∏ a ∈ s, f a x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∏ b ∈ insert a s, f b x) = fun x ↦ f a x * ∏ b ∈ s, f b x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_det_real {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    (A : X → Matrix ι ι ℝ) (hA : ∀ i j : ι, Continuous (fun x ↦ A x i j)) :
    Continuous (fun x ↦ (A x).det) := by
  have heq : (fun x ↦ (A x).det) = fun x ↦
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact continuous_sum_real _ _ fun σ _ ↦
    continuous_const.mul (continuous_prod_real _ _ fun i _ ↦ hA (σ i) i)

private lemma continuousAt_det_real {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    (A : X → Matrix ι ι ℝ) {x₀ : X} (hA : ∀ i j : ι, ContinuousAt (fun x ↦ A x i j) x₀) :
    ContinuousAt (fun x ↦ (A x).det) x₀ := by
  have heq : (fun x ↦ (A x).det) = fun x ↦
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact continuousAt_sum_real _ _ fun σ _ ↦
    continuousAt_const.mul (continuousAt_prod_real _ _ fun i _ ↦ hA (σ i) i)

private lemma continuous_adjugate_entry_real {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] (A : X → Matrix ι ι ℝ) (hA : ∀ i j : ι, Continuous (fun x ↦ A x i j))
    (i j : ι) :
    Continuous (fun x ↦ (A x).adjugate i j) := by
  have heq : (fun x ↦ (A x).adjugate i j) =
      fun x ↦ ((A x).updateRow j (Pi.single i (1 : ℝ))).det :=
    funext fun x ↦ Matrix.adjugate_apply (A x) i j
  rw [heq]
  refine continuous_det_real _ fun r c ↦ ?_
  by_cases hrj : r = j
  · subst hrj
    simpa [Matrix.updateRow_self] using continuous_const
  · simpa [Matrix.updateRow_ne hrj] using hA r c

private lemma continuousAt_inv_entry_real {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] (A : X → Matrix ι ι ℝ) (hA : ∀ i j : ι, Continuous (fun x ↦ A x i j))
    {x₀ : X} (hdet : (A x₀).det ≠ 0) (i j : ι) :
    ContinuousAt (fun x ↦ (A x)⁻¹ i j) x₀ := by
  have heq : (fun x ↦ (A x)⁻¹ i j) = fun x ↦ ((A x).det)⁻¹ * (A x).adjugate i j := by
    funext x
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((continuous_det_real A hA).continuousAt.inv₀ hdet).mul
    (continuous_adjugate_entry_real A hA i j).continuousAt

private lemma continuousAt_aeval_comp {X σ : Type*} [TopologicalSpace X]
    (γ : X → σ → ℝ) {x₀ : X} (hγ : ∀ s : σ, ContinuousAt (fun x ↦ γ x s) x₀)
    (F : MvPolynomial σ ℚ) :
    ContinuousAt (fun x ↦ MvPolynomial.aeval (γ x) F) x₀ := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have heq : (fun x ↦ MvPolynomial.aeval (γ x) (MvPolynomial.C a)) =
        fun _ ↦ algebraMap ℚ ℝ a := funext fun x ↦ MvPolynomial.aeval_C (γ x) a
    rw [heq]
    exact continuousAt_const
  | add p q hp hq =>
    have heq : (fun x ↦ MvPolynomial.aeval (γ x) (p + q)) =
        fun x ↦ MvPolynomial.aeval (γ x) p + MvPolynomial.aeval (γ x) q :=
      funext fun _ ↦ map_add _ p q
    rw [heq]
    exact hp.add hq
  | mul_X p s hp =>
    have heq : (fun x ↦ MvPolynomial.aeval (γ x) (p * MvPolynomial.X s)) =
        fun x ↦ MvPolynomial.aeval (γ x) p * γ x s :=
      funext fun x ↦ by rw [map_mul, MvPolynomial.aeval_X]
    rw [heq]
    exact hp.mul (hγ s)

private lemma isOpen_posDef_entrywise {X : Type*} [TopologicalSpace X] {m : ℕ} (hm : 0 < m)
    (A : X → Matrix (Fin m) (Fin m) ℝ) {x₀ : X}
    (hSymm : ∀ x : X, (A x).IsSymm)
    (hCont : ∀ i j : Fin m, ContinuousAt (fun x ↦ A x i j) x₀)
    (hPD₀ : (A x₀).PosDef) :
    ∀ᶠ x in 𝓝 x₀, (A x).PosDef := by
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
      u.ofLp ⬝ᵥ (A x₀ *ᵥ u.ofLp)) := by
    have heq : (fun u : EuclideanSpace ℝ (Fin m) ↦ u.ofLp ⬝ᵥ (A x₀ *ᵥ u.ofLp)) =
        fun u ↦ ∑ i : Fin m, ∑ j : Fin m, u i * A x₀ i j * u j := by
      funext u
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    refine continuous_sum_real _ _ fun i _ ↦ continuous_sum_real _ _ fun j _ ↦ ?_
    exact ((PiLp.continuous_apply 2 _ i).mul continuous_const).mul (PiLp.continuous_apply 2 _ j)
  obtain ⟨u₀, hu₀_S, hu₀_min⟩ := hS_comp.exists_isMinOn ⟨e₀, he₀_S⟩ hquad_cont.continuousOn
  let μ : ℝ := u₀.ofLp ⬝ᵥ (A x₀ *ᵥ u₀.ofLp)
  have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hu₀_S
    have hu0 : u₀ = 0 := by ext i; exact congr_fun h0 i
    rw [hu0, norm_zero] at hu₀_norm
    norm_num at hu₀_norm
  have hμ_pos : 0 < μ := by simpa [μ] using hPD₀.dotProduct_mulVec_pos hu₀_ne
  let δ : ℝ := μ / ((m : ℝ) ^ 2 + 1)
  have hδ_pos : 0 < δ := div_pos hμ_pos (by positivity)
  have hev_entry : ∀ i j : Fin m, ∀ᶠ x in 𝓝 x₀, |A x i j - A x₀ i j| < δ := fun i j ↦ by
    have h := Metric.tendsto_nhds.mp (hCont i j) δ hδ_pos
    simpa [Real.dist_eq] using h
  have hev_all : ∀ᶠ x in 𝓝 x₀, ∀ i j : Fin m, |A x i j - A x₀ i j| < δ := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    exact hev_entry i
  refine hev_all.mono fun x hx ↦ ?_
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (hSymm x)) fun v hv ↦ ?_
  let vE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have hvE_ne : vE ≠ 0 := fun h0 ↦ hv (by simpa [vE] using congrArg WithLp.ofLp h0)
  have hr_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE_ne
  let u : EuclideanSpace ℝ (Fin m) := ‖vE‖⁻¹ • vE
  have hu_S : u ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ (ne_of_gt hr_pos)]
  have hu_coord : ∀ i : Fin m, |u.ofLp i| ≤ 1 := fun i ↦ by
    have hu_norm : ‖u‖ = 1 := by simpa [S, Metric.mem_sphere] using hu_S
    rw [← Real.norm_eq_abs, ← hu_norm]
    exact PiLp.norm_apply_le u i
  have hdiff_eq : u.ofLp ⬝ᵥ (A x *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (A x₀ *ᵥ u.ofLp) =
      ∑ i : Fin m, ∑ j : Fin m, u.ofLp i * (A x i j - A x₀ i j) * u.ofLp j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hbound : ∀ i j : Fin m,
      |u.ofLp i * (A x i j - A x₀ i j) * u.ofLp j| ≤ δ := fun i j ↦ by
    rw [abs_mul, abs_mul]
    have h1 : |A x i j - A x₀ i j| ≤ δ := le_of_lt (hx i j)
    have h2 : |u.ofLp i| * |A x i j - A x₀ i j| ≤ 1 * δ :=
      mul_le_mul (hu_coord i) h1 (abs_nonneg _) zero_le_one
    have h3 : (|u.ofLp i| * |A x i j - A x₀ i j|) * |u.ofLp j| ≤ (1 * δ) * 1 :=
      mul_le_mul h2 (hu_coord j) (abs_nonneg _) (by positivity)
    linarith
  have habs : |u.ofLp ⬝ᵥ (A x *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (A x₀ *ᵥ u.ofLp)| ≤ (m : ℝ) ^ 2 * δ := by
    rw [hdiff_eq]
    calc |∑ i : Fin m, ∑ j : Fin m, u.ofLp i * (A x i j - A x₀ i j) * u.ofLp j|
        ≤ ∑ i : Fin m, ∑ j : Fin m, |u.ofLp i * (A x i j - A x₀ i j) * u.ofLp j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, δ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hbound i j
      _ = (m : ℝ) ^ 2 * δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hδ_mul : (m : ℝ) ^ 2 * δ < μ := by
    have hden : 0 < (m : ℝ) ^ 2 + 1 := by positivity
    have heq_div : (m : ℝ) ^ 2 * δ = ((m : ℝ) ^ 2 * μ) / ((m : ℝ) ^ 2 + 1) := by
      dsimp only [δ]; ring
    rw [heq_div, div_lt_iff₀ hden]
    linarith
  have hmin_u : μ ≤ u.ofLp ⬝ᵥ (A x₀ *ᵥ u.ofLp) := hu₀_min hu_S
  have hsub := neg_le_abs (u.ofLp ⬝ᵥ (A x *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (A x₀ *ᵥ u.ofLp))
  have hu_pos : 0 < u.ofLp ⬝ᵥ (A x *ᵥ u.ofLp) := by linarith
  have hu_scale : u.ofLp ⬝ᵥ (A x *ᵥ u.ofLp) = (‖vE‖⁻¹ ^ 2) * (v ⬝ᵥ (A x *ᵥ v)) := by
    have hof : u.ofLp = ‖vE‖⁻¹ • v := rfl
    rw [hof, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hu_scale] at hu_pos
  rw [star_trivial]
  exact pos_of_mul_pos_right hu_pos (le_of_lt (sq_pos_of_pos (inv_pos.mpr hr_pos)))

private lemma posDef_diagonal_sandwich {m : ℕ} {D M : Matrix (Fin m) (Fin m) ℝ}
    {d_fn : Fin m → ℝ} (hD : D = Matrix.diagonal d_fn) (hd_pos : ∀ α : Fin m, 0 < d_fn α)
    (hM : M.PosDef) :
    (D * M * D).PosDef := by
  have hMsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.1
  have hDsymm : D.IsSymm := by
    rw [hD]
    exact Matrix.isSymm_diagonal d_fn
  have hsymm : (D * M * D).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hDsymm.eq, hMsymm.eq,
      Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun z hz ↦ ?_
  have hDz_ne : D *ᵥ z ≠ 0 := fun h0 ↦ hz <| funext fun α ↦ by
    have hα := congr_fun h0 α
    rw [hD, Matrix.mulVec_diagonal] at hα
    exact (mul_eq_zero.mp hα).resolve_left (ne_of_gt (hd_pos α))
  have hquad : star z ⬝ᵥ ((D * M * D) *ᵥ z) = star (D *ᵥ z) ⬝ᵥ (M *ᵥ (D *ᵥ z)) := by
    simp only [star_trivial]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDsymm.eq]
  rw [hquad]
  exact hM.dotProduct_mulVec_pos hDz_ne

end TernaryExponentsAndMatrixContinuity

section AffineBasisComplementAndPerturbation

private lemma sum_split_emb' {β M : Type*} [Fintype β] [DecidableEq β] [AddCommMonoid M]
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

private def homConfigMat {n d : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Option (Fin d)) ℝ :=
  fun i o ↦ Option.rec 1 (fun s ↦ q i s) o

private lemma range_homConfigMat_eq {n d : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin d)) :
    LinearMap.range (homConfigMat q).mulVecLin = LinearMap.range (stressAffineEvalMap q) := by
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨⟨ℓ, c₀⟩, hℓ⟩ ↦ ?_⟩
  · let ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      ∑ s : Fin d,
        c (some s) • (EuclideanSpace.proj s : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap
    refine ⟨(ℓ, c none), funext fun i ↦ ?_⟩
    rw [← hc]
    simpa [homConfigMat, ℓ, Matrix.mulVec, dotProduct, Fintype.sum_option, add_comm] using
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · refine ⟨fun o ↦ Option.rec c₀ (fun s ↦ ℓ (EuclideanSpace.single s (1 : ℝ))) o,
      funext fun i ↦ ?_⟩
    have hqi : q i = ∑ s : Fin d, q i s • EuclideanSpace.single s (1 : ℝ) := by
      ext s'
      simp [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, EuclideanSpace.single,
        Pi.single_apply]
    have hvi : v i = ℓ (q i) + c₀ := congr_fun hℓ.symm i
    rw [hvi, hqi, map_sum]
    simp only [homConfigMat, Matrix.mulVec, dotProduct, Fintype.sum_option, one_mul, map_smul,
      smul_eq_mul]
    rw [add_comm]

private lemma stressMatrix_mul_homConfigMat {n d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableEq (Fin n)] {q : Fin n → EuclideanSpace ℝ (Fin d)} {ω : Fin n → Fin n → ℝ}
    (hω : IsEquilibriumStress G q ω) :
    stressMatrix ω * homConfigMat q = 0 := by
  ext i o
  have hcol : (fun j ↦ homConfigMat q j o) ∈ LinearMap.range (stressAffineEvalMap q) := by
    rw [← range_homConfigMat_eq]
    refine ⟨Pi.single o (1 : ℝ), funext fun j ↦ ?_⟩
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hker := range_stressAffineEvalMap_le_ker_stressMatrix hω hcol
  exact congr_fun hker i

private noncomputable def edgeStressLinearMap {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (G.edgeSet → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (stressMatrixLinearMap (Fin n)).comp
    { toFun := edgeToStress G
      map_add' := fun x y ↦ by
        ext i j
        by_cases h : G.Adj i j
        · simp [edgeToStress_of_adj G _ h]
        · simp [edgeToStress_of_not_adj G _ h]
      map_smul' := fun c x ↦ by
        ext i j
        by_cases h : G.Adj i j
        · rw [Pi.smul_apply, Pi.smul_apply, RingHom.id_apply, edgeToStress_of_adj G _ h,
            edgeToStress_of_adj G _ h, Pi.smul_apply]
        · simp [edgeToStress_of_not_adj G _ h] }

private lemma edgeStressLinearMap_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : G.edgeSet → ℝ) :
    edgeStressLinearMap G x = stressMatrix (edgeToStress G x) := by
  dsimp only [edgeStressLinearMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact stressMatrixLinearMap_apply (edgeToStress G x)

private lemma det_ne_zero_of_ker_mulVecLin_eq_bot {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hker : LinearMap.ker A.mulVecLin = ⊥) : A.det ≠ 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hker, finrank_bot, add_zero] at hrn
  have htop : LinearMap.range A.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hrn
  have hcol : ∀ j : Fin m, ∃ w : Fin m → ℝ, A *ᵥ w = Pi.single j (1 : ℝ) := fun j ↦ by
    have hmem : Pi.single j (1 : ℝ) ∈ LinearMap.range A.mulVecLin := htop.symm ▸ Submodule.mem_top
    simpa [LinearMap.mem_range] using hmem
  choose g hg using hcol
  let G_inv : Matrix (Fin m) (Fin m) ℝ := fun k j ↦ g j k
  have hmul : A * G_inv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hij := congr_fun (hg j) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at hij
    dsimp only [G_inv]
    rw [hij]
  have hdet : A.det * G_inv.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact fun h0 ↦ zero_ne_one (by rw [h0, zero_mul] at hdet; exact hdet)

private lemma posDef_submatrix_of_posDef_Q_sandwich {n d M : ℕ}
    {G : SimpleGraph (Fin n)}
    {q : Fin n → EuclideanSpace ℝ (Fin d)} {ω : Fin n → Fin n → ℝ}
    (hω : IsEquilibriumStress G q ω)
    {Q : Matrix (Fin M) (Fin n) ℝ}
    (hQ_pd : (Q * stressMatrix ω * Qᵀ).PosDef)
    (eFull : Fin M ⊕ Option (Fin d) ≃ Fin n)
    (hΦ_det : (Matrix.of fun i k : Fin n ↦
      match eFull.symm k with
      | Sum.inl α => Q α i
      | Sum.inr o => homConfigMat q i o).det ≠ 0)
    (rJ : Fin (d + 1) ↪ Fin n) (cO : Fin (d + 1) ↪ Option (Fin d))
    (eO : Fin (d + 1) ≃ Option (Fin d)) (heO : ∀ j, cO j = eO j)
    (hHJ_det : ((homConfigMat q).submatrix rJ cO).det ≠ 0) :
    ((stressMatrix ω).submatrix
      (Subtype.val : {i : Fin n | i ∉ Finset.univ.image rJ} → Fin n) Subtype.val).PosDef := by
  classical
  let I_comp : Set (Fin n) := {i : Fin n | i ∉ Finset.univ.image rJ}
  let Ω : Matrix (Fin n) (Fin n) ℝ := stressMatrix ω
  have hΩ_symm : Ω.IsSymm := hω.1.isSymm_stressMatrix
  have hΩ_H : Ω * homConfigMat q = 0 := stressMatrix_mul_homConfigMat hω
  let Φ_q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦
    match eFull.symm k with
    | Sum.inl α => Q α i
    | Sum.inr o => homConfigMat q i o
  have hΦ_unit : IsUnit Φ_q.det := isUnit_iff_ne_zero.mpr hΦ_det
  have hΩI_symm : (Ω.submatrix (Subtype.val : I_comp → Fin n) Subtype.val).IsSymm :=
    Matrix.ext fun u v ↦ congr_fun (congr_fun hΩ_symm u.1) v.1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hΩI_symm) fun y hy ↦ ?_
  let v : Fin n → ℝ := fun i ↦ if hi : i ∈ I_comp then y ⟨i, hi⟩ else 0
  let w : Fin n → ℝ := Φ_q⁻¹ *ᵥ v
  have hΦw : Φ_q *ᵥ w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Φ_q hΦ_unit, Matrix.one_mulVec]
  let z : Fin M → ℝ := fun α ↦ w (eFull (Sum.inl α))
  let β : Option (Fin d) → ℝ := fun o ↦ w (eFull (Sum.inr o))
  have hv_eq : v = Qᵀ *ᵥ z + homConfigMat q *ᵥ β := by
    rw [← hΦw]
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.transpose_apply]
    rw [← eFull.sum_comp]
    simp [Fintype.sum_sum_type, Φ_q, eFull.symm_apply_apply, z, β]
  have hΩ_Hβ : Ω *ᵥ (homConfigMat q *ᵥ β) = 0 := by
    rw [Matrix.mulVec_mulVec, hΩ_H, Matrix.zero_mulVec]
  have hHβ_Ω : ∀ u : Fin n → ℝ, (homConfigMat q *ᵥ β) ⬝ᵥ (Ω *ᵥ u) = 0 := fun u ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ_symm.eq, hΩ_Hβ, zero_dotProduct]
  have hv_quad : v ⬝ᵥ (Ω *ᵥ v) = star z ⬝ᵥ ((Q * Ω * Qᵀ) *ᵥ z) := by
    rw [hv_eq, Matrix.mulVec_add, hΩ_Hβ, add_zero, add_dotProduct, hHβ_Ω, add_zero]
    conv_lhs => arg 1; rw [Matrix.mulVec_transpose]
    rw [← Matrix.dotProduct_mulVec]
    simp only [star_trivial, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hy_quad : star y ⬝ᵥ ((Ω.submatrix (Subtype.val : I_comp → Fin n) Subtype.val) *ᵥ y) =
      v ⬝ᵥ (Ω *ᵥ v) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, v]
    have hsum1 : ∀ i : Fin n,
        (∑ j : Fin n, Ω i j * (if hj : j ∈ I_comp then y ⟨j, hj⟩ else 0)) =
          ∑ v' : I_comp, Ω i v'.1 * y v' := fun i ↦ by
      rw [sum_split_emb' rJ]
      have hJ0 : ∑ k : Fin (d + 1),
          Ω i (rJ k) * (if hj : rJ k ∈ I_comp then y ⟨rJ k, hj⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hnot : rJ k ∉ I_comp := by simp [I_comp, Finset.mem_image]
        simp [hnot]
      rw [hJ0, zero_add]
      exact Finset.sum_congr rfl fun u _ ↦ by
        have hu : u.1 ∈ I_comp := u.2
        simp [hu]
    simp_rw [hsum1]
    rw [sum_split_emb' rJ]
    have hJ0' : ∑ k : Fin (d + 1),
        (if hi : rJ k ∈ I_comp then y ⟨rJ k, hi⟩ else 0) * ∑ v' : I_comp, Ω (rJ k) v'.1 * y v' =
          0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : rJ k ∉ I_comp := by simp [I_comp, Finset.mem_image]
      simp [hnot]
    rw [hJ0', zero_add]
    exact Finset.sum_congr rfl fun u _ ↦ by
      have hu : u.1 ∈ I_comp := u.2
      simp only [hu, ↓reduceDIte]
      rfl
  have hz_ne : z ≠ 0 := fun hz0 ↦ hy <| funext fun u ↦ by
    have hv_H : v = homConfigMat q *ᵥ β := by
      rw [hv_eq, hz0, Matrix.mulVec_zero, zero_add]
    have hsub_β : ((homConfigMat q).submatrix rJ cO) *ᵥ (β ∘ eO) = 0 := by
      ext j
      have hj_not : rJ j ∉ I_comp := by simp [I_comp, Finset.mem_image]
      have hvj : v (rJ j) = 0 := by simp [v, hj_not]
      have hHj : (homConfigMat q *ᵥ β) (rJ j) = 0 := hv_H ▸ hvj
      rw [Pi.zero_apply, ← hHj]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, heO]
      exact eO.sum_comp fun o ↦ homConfigMat q (rJ j) o * β o
    have hadj := congrArg (fun x ↦ ((homConfigMat q).submatrix rJ cO).adjugate *ᵥ x) hsub_β
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    have hβ0 : β = 0 := funext fun o ↦ by
      have hk := congr_fun hadj (eO.symm o)
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply,
        eO.apply_symm_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left hHJ_det
    have hv0 : v u.1 = 0 := by rw [hv_H, hβ0, Matrix.mulVec_zero, Pi.zero_apply]
    simpa [v, u.2] using hv0
  rw [hy_quad, hv_quad]
  exact hQ_pd.dotProduct_mulVec_pos hz_ne

private lemma posSemidef_and_rank_of_posDef_submatrix {n d : ℕ} (hn : d + 2 ≤ n)
    {G : SimpleGraph (Fin n)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hp_span : affineSpan ℝ (Set.range p) = ⊤)
    {ω : Fin n → Fin n → ℝ} (hω : IsEquilibriumStress G p ω)
    (rJ : Fin (d + 1) ↪ Fin n) (cO : Fin (d + 1) ↪ Option (Fin d))
    (eO : Fin (d + 1) ≃ Option (Fin d)) (heO : ∀ j, cO j = eO j)
    (hHJ_det : ((homConfigMat p).submatrix rJ cO).det ≠ 0)
    (hΩI_pd : ((stressMatrix ω).submatrix
      (Subtype.val : {i : Fin n | i ∉ Finset.univ.image rJ} → Fin n) Subtype.val).PosDef) :
    (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank + d + 1 = n := by
  classical
  let Jset : Finset (Fin n) := Finset.univ.image rJ
  let I_comp : Set (Fin n) := {i : Fin n | i ∉ Jset}
  let Ω : Matrix (Fin n) (Fin n) ℝ := stressMatrix ω
  let Ω_I : Matrix I_comp I_comp ℝ := Ω.submatrix Subtype.val Subtype.val
  have hΩ_symm : Ω.IsSymm := hω.1.isSymm_stressMatrix
  have hΩ_H : Ω * homConfigMat p = 0 := stressMatrix_mul_homConfigMat hω
  let H_J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (homConfigMat p).submatrix rJ cO
  have hHJ_unit : IsUnit H_J.det := isUnit_iff_ne_zero.mpr hHJ_det
  refine ⟨?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hΩ_symm) fun v ↦ ?_
    let γ : Fin (d + 1) → ℝ := H_J⁻¹ *ᵥ fun j ↦ v (rJ j)
    let β : Option (Fin d) → ℝ := γ ∘ eO.symm
    let v₀ : Fin n → ℝ := v - homConfigMat p *ᵥ β
    have hv₀_on_J : ∀ j : Fin (d + 1), v₀ (rJ j) = 0 := fun j ↦ by
      have hHγ : (H_J *ᵥ γ) j = v (rJ j) := by
        dsimp only [γ]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H_J hHJ_unit, Matrix.one_mulVec]
      have hHβ : (homConfigMat p *ᵥ β) (rJ j) = (H_J *ᵥ γ) j := by
        simp only [Matrix.mulVec, dotProduct, H_J, Matrix.submatrix_apply, heO, β,
          Function.comp_apply]
        rw [← eO.sum_comp]
        simp [eO.symm_apply_apply]
      simp [v₀, hHβ, hHγ]
    let y : I_comp → ℝ := fun u ↦ v₀ u.1
    have hΩ_Hβ : Ω *ᵥ (homConfigMat p *ᵥ β) = 0 := by
      rw [Matrix.mulVec_mulVec, hΩ_H, Matrix.zero_mulVec]
    have hHβ_Ω : ∀ u : Fin n → ℝ, (homConfigMat p *ᵥ β) ⬝ᵥ (Ω *ᵥ u) = 0 := fun u ↦ by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ_symm.eq, hΩ_Hβ, zero_dotProduct]
    have hv_eq_v₀ : star v ⬝ᵥ (Ω *ᵥ v) = v₀ ⬝ᵥ (Ω *ᵥ v₀) := by
      have hv_sum : v = v₀ + homConfigMat p *ᵥ β := by simp [v₀]
      simp only [star_trivial]
      rw [hv_sum, Matrix.mulVec_add, hΩ_Hβ, add_zero, add_dotProduct, hHβ_Ω, add_zero]
    have hv₀_eq_y : v₀ ⬝ᵥ (Ω *ᵥ v₀) = star y ⬝ᵥ (Ω_I *ᵥ y) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Ω_I, Matrix.submatrix_apply, y]
      have hrow : ∀ i : Fin n, ∑ j : Fin n, Ω i j * v₀ j = ∑ u : I_comp, Ω i u.1 * v₀ u.1 :=
        fun i ↦ by
          rw [sum_split_emb' rJ]
          have h0 : ∑ k : Fin (d + 1), Ω i (rJ k) * v₀ (rJ k) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by rw [hv₀_on_J k, mul_zero]
          rw [h0, zero_add]
      simp_rw [hrow]
      rw [sum_split_emb' rJ]
      have h0' : ∑ k : Fin (d + 1), v₀ (rJ k) * ∑ u : I_comp, Ω (rJ k) u.1 * v₀ u.1 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hv₀_on_J k, zero_mul]
      rw [h0', zero_add]
    rw [hv_eq_v₀, hv₀_eq_y]
    exact hΩI_pd.posSemidef.dotProduct_mulVec_nonneg y
  · have hrank_le : Ω.rank ≤ n - (d + 1) := by
      simpa [Ω, Fintype.card_fin] using rank_stressMatrix_le_card_sub_succ hp_span hω
    let M : ℕ := n - (d + 1)
    have hcard_J : Jset.card = d + 1 := by
      rw [Finset.card_image_of_injective _ rJ.injective, Finset.card_fin]
    have hcard_I : Fintype.card I_comp = M := by
      have hc := Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ Jset)
      rw [Fintype.card_fin, Fintype.card_coe Jset, hcard_J] at hc
      exact hc
    let eI : Fin M ≃ I_comp := (Fintype.equivFinOfCardEq hcard_I).symm
    let embI : Fin M ↪ Fin n := ⟨fun α ↦ (eI α).1, fun _ _ h ↦ eI.injective (Subtype.ext h)⟩
    have hsub_eq : Ω.submatrix embI embI = Matrix.reindex eI.symm eI.symm Ω_I := rfl
    have hdet_ne : (Ω.submatrix embI embI).det ≠ 0 := by
      rw [hsub_eq, Matrix.det_reindex_self]
      exact ne_of_gt hΩI_pd.det_pos
    have hrank_ge : M ≤ Ω.rank :=
      (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := Ω) (p := M)).mpr ⟨embI, embI, hdet_ne⟩
    dsimp only [M, Ω] at hrank_ge hrank_le
    omega

private lemma gortlerThurston_fin {n d : ℕ} (hd : 1 ≤ d) (hn : d + 2 ≤ n)
    {G : SimpleGraph (Fin n)} {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericConfig p) (hur : IsUniversallyRigid G p) :
    ∃ ω : Fin n → Fin n → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).PosSemidef ∧
      (stressMatrix ω).rank + d + 1 = n := by
  classical
  have hp_span : affineSpan ℝ (Set.range p) = ⊤ :=
    hp.affineSpan_eq_top (by rw [Fintype.card_fin]; omega)
  let M : ℕ := n - (d + 1)
  have hM_pos : 0 < M := by omega
  obtain ⟨r, x_chain, Q, blk, _, hQQ, hQ_orth_A, hM0_pd, htri, hvan_A⟩ :=
    exists_facial_stress_basis hd hn hp_span hur
  obtain ⟨Bbar, _, K_stress, D_poly, N_num, hDp_ne, hK_eq_stress, hK_proj_err⟩ :=
    exists_cramer_stress_projector G hp
  -- Step 1: Select an affine-basis row subset rJ of homConfigMat p and its complement I_comp.
  have hrank_Hp : (homConfigMat p).rank = d + 1 := by
    change Module.finrank ℝ (LinearMap.range (homConfigMat p).mulVecLin) = d + 1
    rw [range_homConfigMat_eq, finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hp_span]
  obtain ⟨rJ, cO, hdet_Hp⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := homConfigMat p) (p := d + 1)).mp
      (le_of_eq hrank_Hp.symm)
  have hcO_bij : Function.Bijective cO :=
    (Fintype.bijective_iff_injective_and_card cO).mpr
      ⟨cO.injective, by simp [Fintype.card_option, Fintype.card_fin]⟩
  let eO : Fin (d + 1) ≃ Option (Fin d) := Equiv.ofBijective cO hcO_bij
  have heO : ∀ j : Fin (d + 1), cO j = eO j := fun _ ↦ rfl
  let I_comp : Set (Fin n) := {i : Fin n | i ∉ Finset.univ.image rJ}
  -- Step 2: Full n × n frame matrix Φ_mat(q) = [Qᵀ | homConfigMat q].
  let eFull : Fin M ⊕ Option (Fin d) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl (Fin M)) eO.symm).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let Φ_mat : (Fin n → EuclideanSpace ℝ (Fin d)) → Matrix (Fin n) (Fin n) ℝ := fun q ↦
    Matrix.of fun i k ↦
      match eFull.symm k with
      | Sum.inl α => Q α i
      | Sum.inr o => homConfigMat q i o
  have hΦp_det : (Φ_mat p).det ≠ 0 := by
    refine det_ne_zero_of_ker_mulVecLin_eq_bot ?_
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    let z : Fin M → ℝ := fun α ↦ v (eFull (Sum.inl α))
    let β : Option (Fin d) → ℝ := fun o ↦ v (eFull (Sum.inr o))
    have hv_split : Φ_mat p *ᵥ v = Qᵀ *ᵥ z + homConfigMat p *ᵥ β := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.transpose_apply]
      rw [← eFull.sum_comp]
      simp [Fintype.sum_sum_type, Φ_mat, eFull.symm_apply_apply, z, β, M]
    rw [hv_split] at hv
    have hHz_mem : homConfigMat p *ᵥ β ∈ LinearMap.range (stressAffineEvalMap p) := by
      rw [← range_homConfigMat_eq]; exact ⟨β, rfl⟩
    have hQ_hv := congrArg (fun w ↦ Q *ᵥ w) hv
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec,
      hQ_orth_A _ hHz_mem, add_zero, Matrix.mulVec_zero] at hQ_hv
    have hHp_β : homConfigMat p *ᵥ β = 0 := by
      rwa [hQ_hv, Matrix.mulVec_zero, zero_add] at hv
    have hsub_β : ((homConfigMat p).submatrix rJ cO) *ᵥ (β ∘ eO) = 0 := by
      ext j
      have hj : (homConfigMat p *ᵥ β) (rJ j) = 0 := congr_fun hHp_β (rJ j)
      rw [Pi.zero_apply, ← hj]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, heO]
      exact eO.sum_comp fun o ↦ homConfigMat p (rJ j) o * β o
    have hadj_β := congrArg (fun w ↦ ((homConfigMat p).submatrix rJ cO).adjugate *ᵥ w) hsub_β
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj_β
    have hβ0 : ∀ o : Option (Fin d), β o = 0 := fun o ↦ by
      have hk := congr_fun hadj_β (eO.symm o)
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply,
        eO.apply_symm_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left hdet_Hp
    ext k
    rw [← eFull.apply_symm_apply k]
    rcases eFull.symm k with α | o
    · exact congr_fun hQ_hv α
    · exact hβ0 o
  have hΦpT_unit : IsUnit ((Φ_mat p)ᵀ).det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hΦp_det
  -- Step 3: Multiscale ternary perturbation matrices and curves.
  let b : Fin r → ℕ := ternExp r
  let Ω_m : Fin r → Matrix (Fin n) (Fin n) ℝ :=
    fun m ↦ stressMatrix (edgeToStress G (x_chain m))
  have hΩm_symm : ∀ m : Fin r, (Ω_m m).IsSymm :=
    fun m ↦ (isFrameworkStress_edgeToStress G (x_chain m)).isSymm_stressMatrix
  let x_raw : ℝ → G.edgeSet → ℝ := fun t ↦ ∑ m : Fin r, t ^ (2 * b m) • x_chain m
  let S_mat : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ ∑ m : Fin r, t ^ (2 * b m) • Ω_m m
  have hS_eq : ∀ t : ℝ, stressMatrix (edgeToStress G (x_raw t)) = S_mat t := fun t ↦ by
    rw [← edgeStressLinearMap_apply]
    dsimp only [x_raw, S_mat, Ω_m]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦
      (map_smul (edgeStressLinearMap G) _ _).trans
        (congrArg (t ^ (2 * b m) • ·) (edgeStressLinearMap_apply G (x_chain m)))
  have hS_symm : ∀ t : ℝ, (S_mat t).IsSymm := fun t ↦ by
    rw [← hS_eq t]
    exact (isFrameworkStress_edgeToStress G (x_raw t)).isSymm_stressMatrix
  have hS_ones : ∀ t : ℝ, S_mat t *ᵥ Function.const (Fin n) (1 : ℝ) = 0 := fun t ↦ by
    rw [← hS_eq t]
    exact stressMatrix_mulVec_const _ 1
  let L_mat : ℝ → Matrix (Fin M) (Fin M) ℝ :=
    fun t ↦ Matrix.diagonal (fun α ↦ t ^ b (blk α))
  let E_mat : ℝ → Matrix (Fin M) (Fin M) ℝ :=
    fun t ↦ Matrix.diagonal (fun α ↦ t ^ (3 ^ r + 1 - b (blk α)))
  have hLE_mul : ∀ t : ℝ, L_mat t * E_mat t = t ^ (3 ^ r + 1) • 1 := fun t ↦ by
    ext α β
    simp only [L_mat, E_mat, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases h : α = β
    · subst h
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte, mul_one, ← pow_add]
      congr 1
      have hlt := ternExp_lt_pow r (blk α)
      dsimp only [b]
      omega
    · simp [h]
  have hEL_mul : ∀ t : ℝ, E_mat t * L_mat t = t ^ (3 ^ r + 1) • 1 := fun t ↦ by
    ext α β
    simp only [L_mat, E_mat, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases h : α = β
    · subst h
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte, mul_one, ← pow_add]
      congr 1
      have hlt := ternExp_lt_pow r (blk α)
      dsimp only [b]
      omega
    · simp [h]
  have hE0 : E_mat 0 = 0 := by
    ext α β
    by_cases h : α = β
    · subst h
      simp only [E_mat, Matrix.diagonal_apply_eq, Matrix.zero_apply]
      refine zero_pow ?_
      have hlt := ternExp_lt_pow r (blk α)
      dsimp only [b]
      omega
    · simp [E_mat, Matrix.diagonal_apply_ne _ h]
  let M_poly : ℝ → Matrix (Fin M) (Fin M) ℝ := fun t α β ↦
    ∑ m : Fin r,
      if b (blk α) + b (blk β) ≤ 2 * b m then
        t ^ (2 * b m - (b (blk α) + b (blk β))) * (Q * Ω_m m * Qᵀ) α β
      else 0
  have hMpoly_cont : ∀ α β : Fin M, Continuous (fun t ↦ M_poly t α β) := fun α β ↦
    continuous_sum_real _ _ fun m _ ↦ by
      by_cases h : b (blk α) + b (blk β) ≤ 2 * b m
      · simp only [h, ↓reduceIte]
        exact (continuous_pow _).mul continuous_const
      · simpa [h] using continuous_const
  have hMpoly_symm : ∀ t : ℝ, (M_poly t).IsSymm := fun t ↦
    Matrix.ext fun α β ↦ by
      change M_poly t β α = M_poly t α β
      dsimp only [M_poly]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hadd : b (blk β) + b (blk α) = b (blk α) + b (blk β) := add_comm _ _
      have hQΩ_symm : (Q * Ω_m m * Qᵀ).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (hΩm_symm m).eq, Matrix.mul_assoc]
      rw [hadd, hQΩ_symm.apply α β]
  have hMpoly_zero : M_poly 0 = Matrix.of fun α β ↦
      if blk α = blk β then (Q * Ω_m (blk α) * Qᵀ) α β else 0 := by
    ext α β
    simp only [M_poly, Matrix.of_apply]
    by_cases hblk : blk α = blk β
    · simp only [hblk, ↓reduceIte]
      rw [Finset.sum_eq_single (blk β)]
      · have hle : b (blk β) + b (blk β) ≤ 2 * b (blk β) := by omega
        have hsub : 2 * b (blk β) - (b (blk β) + b (blk β)) = 0 := by omega
        simp [hle, hsub]
      · intro m _ hm_ne
        by_cases hle : b (blk β) + b (blk β) ≤ 2 * b m
        · have hne0 : 2 * b m - (b (blk β) + b (blk β)) ≠ 0 := fun h0 ↦ by
            have heq : b (blk β) + b (blk β) = 2 * b m := by omega
            exact hm_ne (ternExp_add_eq_two_mul_iff.mp heq).1.symm
          simp [hle, zero_pow hne0]
        · simp [hle]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [hblk, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hle : b (blk α) + b (blk β) ≤ 2 * b m
      · have hne0 : 2 * b m - (b (blk α) + b (blk β)) ≠ 0 := fun h0 ↦ by
          have heq : b (blk α) + b (blk β) = 2 * b m := by omega
          obtain ⟨h1, h2⟩ := ternExp_add_eq_two_mul_iff.mp heq
          exact hblk (h1.trans h2.symm)
        simp [hle, zero_pow hne0]
      · simp [hle]
  have hMpoly0_pd : (M_poly 0).PosDef := by
    rw [hMpoly_zero]
    exact hM0_pd
  have hMpoly0_det : (M_poly 0).det ≠ 0 := ne_of_gt hMpoly0_pd.det_pos
  have hLML_eq : ∀ t : ℝ, L_mat t * M_poly t * L_mat t = Q * S_mat t * Qᵀ := fun t ↦ by
    ext α β
    have hlhs : (L_mat t * M_poly t * L_mat t) α β =
        t ^ b (blk α) * M_poly t α β * t ^ b (blk β) := by
      dsimp only [L_mat]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hrhs : (Q * S_mat t * Qᵀ) α β =
        ∑ m : Fin r, t ^ (2 * b m) * (Q * Ω_m m * Qᵀ) α β := by
      calc (Q * S_mat t * Qᵀ) α β
          = ∑ j : Fin n, ∑ i : Fin n, ∑ m : Fin r,
              t ^ (2 * b m) * (Q α i * Ω_m m i j * Q β j) := by
            simp only [S_mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
              Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ = ∑ j : Fin n, ∑ m : Fin r, ∑ i : Fin n,
              t ^ (2 * b m) * (Q α i * Ω_m m i j * Q β j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : Fin r, ∑ j : Fin n, ∑ i : Fin n,
              t ^ (2 * b m) * (Q α i * Ω_m m i j * Q β j) := Finset.sum_comm
        _ = ∑ m : Fin r, t ^ (2 * b m) * (Q * Ω_m m * Qᵀ) α β :=
            Finset.sum_congr rfl fun m _ ↦ by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [hlhs, hrhs]
    dsimp only [M_poly]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hle : b (blk α) + b (blk β) ≤ 2 * b m
    · simp only [hle, ↓reduceIte]
      have hexp : t ^ b (blk α) *
          (t ^ (2 * b m - (b (blk α) + b (blk β))) * (Q * Ω_m m * Qᵀ) α β) * t ^ b (blk β) =
          (t ^ b (blk α) * t ^ b (blk β) * t ^ (2 * b m - (b (blk α) + b (blk β)))) *
            (Q * Ω_m m * Qᵀ) α β := by ring
      rw [hexp, ← pow_add, ← pow_add, Nat.add_sub_of_le hle]
    · simp only [hle, ↓reduceIte, mul_zero, zero_mul]
      have hgt : 2 * b m < b (blk α) + b (blk β) := lt_of_not_ge hle
      have hmin : m.1 ≤ min (blk α).1 (blk β).1 := by
        by_contra hlt
        have hoff := ternExp_off_gt (lt_of_not_ge hlt)
        dsimp only [b] at hgt
        omega
      have hmax : m.1 < max (blk α).1 (blk β).1 := by
        by_contra hge
        have hmα : (blk α).1 ≤ m.1 := le_trans (le_max_left _ _) (le_of_not_gt hge)
        have hmβ : (blk β).1 ≤ m.1 := le_trans (le_max_right _ _) (le_of_not_gt hge)
        have hbα : b (blk α) ≤ b m := ternExp_le_of_le hmα
        have hbβ : b (blk β) ≤ b m := ternExp_le_of_le hmβ
        omega
      rw [htri m α β hmin hmax, mul_zero]
  -- Step 4: Coordinate defect vectors g_vec and configuration perturbation q_pert(t).
  let p_coord_vec : Fin d → Fin n → ℝ := fun s i ↦ p i s
  have hp_mem_A : ∀ s : Fin d, p_coord_vec s ∈ LinearMap.range (stressAffineEvalMap p) :=
    fun s ↦ ⟨((EuclideanSpace.proj s : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap, 0),
      funext fun i ↦ by simp [p_coord_vec]⟩
  let g_vec : Fin d → ℝ → Fin M → ℝ := fun s t α ↦
    ∑ m : Fin r,
      if (blk α).1 < m.1 then
        t ^ (2 * b m - (b (blk α) + (3 ^ r + 1))) * (Q *ᵥ (Ω_m m *ᵥ p_coord_vec s)) α
      else 0
  have hg_cont : ∀ (s : Fin d) (α : Fin M), Continuous (fun t ↦ g_vec s t α) := fun s α ↦
    continuous_sum_real _ _ fun m _ ↦ by
      by_cases h : (blk α).1 < m.1
      · simp only [h, ↓reduceIte]
        exact (continuous_pow _).mul continuous_const
      · simpa [h] using continuous_const
  have hS_mulVec_eq : ∀ (t : ℝ) (v : Fin n → ℝ),
      S_mat t *ᵥ v = ∑ m : Fin r, t ^ (2 * b m) • (Ω_m m *ᵥ v) := fun t v ↦ by
    ext i
    simp only [S_mat, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hQS_p : ∀ (s : Fin d) (t : ℝ),
      Q *ᵥ (S_mat t *ᵥ p_coord_vec s) = t ^ (3 ^ r + 1) • (L_mat t *ᵥ g_vec s t) := fun s t ↦ by
    ext α
    dsimp only [L_mat, g_vec]
    rw [hS_mulVec_eq, Matrix.mulVec_sum, Finset.sum_apply, Pi.smul_apply,
      Matrix.mulVec_diagonal, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hlt : (blk α).1 < m.1
    · simp only [hlt, ↓reduceIte]
      have hdef : b (blk α) + (3 ^ r + 1) ≤ 2 * b m := ternExp_defect_ge hlt
      have hexp : t ^ (3 ^ r + 1) *
          (t ^ b (blk α) *
            (t ^ (2 * b m - (b (blk α) + (3 ^ r + 1))) * (Q *ᵥ (Ω_m m *ᵥ p_coord_vec s)) α)) =
          (t ^ (b (blk α)) * t ^ (3 ^ r + 1) * t ^ (2 * b m - (b (blk α) + (3 ^ r + 1)))) *
            (Q *ᵥ (Ω_m m *ᵥ p_coord_vec s)) α := by ring
      rw [hexp, ← pow_add, ← pow_add, Nat.add_sub_of_le hdef]
    · simp only [hlt, ↓reduceIte, mul_zero]
      have hzero := (hvan_A m (p_coord_vec s) (hp_mem_A s)).2 α (le_of_not_gt hlt)
      rw [hzero, mul_zero]
  have hQtQS_p : ∀ (s : Fin d) (t : ℝ),
      Qᵀ *ᵥ (Q *ᵥ (S_mat t *ᵥ p_coord_vec s)) = S_mat t *ᵥ p_coord_vec s := fun s t ↦ by
    rw [hS_mulVec_eq, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, (hvan_A m (p_coord_vec s) (hp_mem_A s)).1]
  let u_vec : Fin d → ℝ → Fin n → ℝ := fun s t ↦
    -(Qᵀ *ᵥ (E_mat t *ᵥ ((M_poly t)⁻¹ *ᵥ g_vec s t)))
  have hu_zero : ∀ s : Fin d, u_vec s 0 = 0 := fun s ↦ by
    simp [u_vec, hE0]
  have hu_cont : ∀ (s : Fin d) (i : Fin n), ContinuousAt (fun t ↦ u_vec s t i) 0 := fun s i ↦ by
    have heq : (fun t ↦ u_vec s t i) = fun t ↦
        -∑ α : Fin M, Q α i *
          (t ^ (3 ^ r + 1 - b (blk α)) * ∑ β : Fin M, (M_poly t)⁻¹ α β * g_vec s t β) := by
      funext t
      dsimp only [u_vec, E_mat]
      rw [Pi.neg_apply, neg_inj]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single α
        (fun x _ hx ↦ by simp [Matrix.diagonal_apply_ne _ (Ne.symm hx)])
        (fun h ↦ (h (Finset.mem_univ _)).elim), Matrix.diagonal_apply_eq]
    rw [heq]
    refine Filter.Tendsto.neg ?_
    refine continuousAt_sum_real _ _ fun α _ ↦ continuousAt_const.mul ?_
    refine (continuous_pow _).continuousAt.mul ?_
    exact continuousAt_sum_real _ _ fun β _ ↦
      (continuousAt_inv_entry_real M_poly hMpoly_cont hMpoly0_det α β).mul
        (hg_cont s β).continuousAt
  let q_pert : ℝ → Fin n → EuclideanSpace ℝ (Fin d) := fun t i ↦
    p i + WithLp.toLp 2 (fun s ↦ u_vec s t i)
  let γ_curve : ℝ → Fin n × Fin d → ℝ := fun t y ↦ (q_pert t) y.1 y.2
  have hγ_zero : γ_curve 0 = fun y : Fin n × Fin d ↦ p y.1 y.2 := by
    funext ⟨i, s⟩
    simp [γ_curve, q_pert, hu_zero]
  have hγ_cont : ∀ y : Fin n × Fin d, ContinuousAt (fun t ↦ γ_curve t y) 0 := fun ⟨i, s⟩ ↦ by
    have heq : (fun t ↦ γ_curve t (i, s)) = fun t ↦ p i s + u_vec s t i := rfl
    rw [heq]
    exact continuousAt_const.add (hu_cont s i)
  have hγ_pi_cont : ContinuousAt γ_curve 0 := continuousAt_pi.mpr hγ_cont
  -- Step 5: Residual O(t^{2*3^r + 2}) bound for (undirRigMat G (q_pert t))ᵀ *ᵥ x_raw t.
  let rhs_vec : Fin d → ℝ → Fin n → ℝ := fun s t k ↦
    match eFull.symm k with
    | Sum.inr (some s') => -(g_vec s' t ⬝ᵥ ((M_poly t)⁻¹ *ᵥ g_vec s t))
    | _ => 0
  have hrhs_cont : ∀ (s : Fin d) (k : Fin n), ContinuousAt (fun t ↦ rhs_vec s t k) 0 :=
    fun s k ↦ by
      dsimp only [rhs_vec]
      rcases eFull.symm k with α | (_ | s')
      · exact continuousAt_const
      · exact continuousAt_const
      · refine Filter.Tendsto.neg ?_
        have heq : (fun t ↦ g_vec s' t ⬝ᵥ ((M_poly t)⁻¹ *ᵥ g_vec s t)) = fun t ↦
            ∑ α : Fin M, g_vec s' t α * ∑ β : Fin M, (M_poly t)⁻¹ α β * g_vec s t β := rfl
        rw [heq]
        refine continuousAt_sum_real _ _ fun α _ ↦ (hg_cont s' α).continuousAt.mul ?_
        exact continuousAt_sum_real _ _ fun β _ ↦
          (continuousAt_inv_entry_real M_poly hMpoly_cont hMpoly0_det α β).mul
            (hg_cont s β).continuousAt
  have hΦ_Sq : ∀ (s : Fin d) (t : ℝ), IsUnit (M_poly t).det →
      (Φ_mat p)ᵀ *ᵥ (S_mat t *ᵥ (fun i ↦ (q_pert t) i s)) =
        t ^ (2 * 3 ^ r + 2) • rhs_vec s t := fun s t ht_unit ↦ by
    have hq_eq : (fun i ↦ (q_pert t) i s) = p_coord_vec s + u_vec s t := rfl
    have hQ_part : Q *ᵥ (S_mat t *ᵥ (p_coord_vec s + u_vec s t)) = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hQS_p]
      have hu_part : Q *ᵥ (S_mat t *ᵥ u_vec s t) =
          -(t ^ (3 ^ r + 1) • (L_mat t *ᵥ g_vec s t)) := by
        dsimp only [u_vec]
        rw [Matrix.mulVec_neg, Matrix.mulVec_neg, neg_inj]
        have h1 : Q *ᵥ (S_mat t *ᵥ (Qᵀ *ᵥ (E_mat t *ᵥ ((M_poly t)⁻¹ *ᵥ g_vec s t)))) =
            (Q * S_mat t * Qᵀ) *ᵥ (E_mat t *ᵥ ((M_poly t)⁻¹ *ᵥ g_vec s t)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, ← hLML_eq t]
        calc (L_mat t * M_poly t * L_mat t) *ᵥ (E_mat t *ᵥ ((M_poly t)⁻¹ *ᵥ g_vec s t))
            = (L_mat t * (M_poly t * ((L_mat t * E_mat t) * (M_poly t)⁻¹))) *ᵥ g_vec s t := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = t ^ (3 ^ r + 1) • (L_mat t *ᵥ g_vec s t) := by
              rw [hLE_mul t, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
                Matrix.mul_nonsing_inv (M_poly t) ht_unit, Matrix.mul_smul, Matrix.mul_one,
                Matrix.smul_mulVec]
      rw [hu_part, add_neg_cancel]
    rw [hq_eq]
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Φ_mat, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, rhs_vec]
    rcases eFull.symm k with α | (_ | s')
    · simpa [Matrix.mulVec, dotProduct] using congr_fun hQ_part α
    · simp only [homConfigMat, mul_zero]
      have hc : (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ (S_mat t *ᵥ (p_coord_vec s + u_vec s t)) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hS_symm t).eq]
        exact (congrArg (· ⬝ᵥ _) (hS_ones t)).trans (zero_dotProduct _)
      exact hc
    · simp only [homConfigMat]
      change p_coord_vec s' ⬝ᵥ (S_mat t *ᵥ (p_coord_vec s + u_vec s t)) =
        t ^ (2 * 3 ^ r + 2) * -(g_vec s' t ⬝ᵥ ((M_poly t)⁻¹ *ᵥ g_vec s t))
      have hsym_dot : p_coord_vec s' ⬝ᵥ (S_mat t *ᵥ (p_coord_vec s + u_vec s t)) =
          (S_mat t *ᵥ p_coord_vec s') ⬝ᵥ (p_coord_vec s + u_vec s t) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hS_symm t).eq]
      rw [hsym_dot, ← hQtQS_p s' t, dotProduct_add]
      have hp0 : (Qᵀ *ᵥ (Q *ᵥ (S_mat t *ᵥ p_coord_vec s'))) ⬝ᵥ p_coord_vec s = 0 := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hQ_orth_A _ (hp_mem_A s),
          dotProduct_zero]
      rw [hp0, zero_add, hQS_p s' t]
      dsimp only [u_vec]
      rw [dotProduct_neg, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
      have hdiag_dot : (L_mat t *ᵥ g_vec s' t) ⬝ᵥ (E_mat t *ᵥ ((M_poly t)⁻¹ *ᵥ g_vec s t)) =
          t ^ (3 ^ r + 1) * (g_vec s' t ⬝ᵥ ((M_poly t)⁻¹ *ᵥ g_vec s t)) := by
        have hLs : (L_mat t)ᵀ = L_mat t := Matrix.isSymm_diagonal _
        rw [← hLs, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          hLE_mul t, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hdiag_dot, ← mul_assoc, ← pow_add,
        show (3 ^ r + 1) + (3 ^ r + 1) = 2 * 3 ^ r + 2 by omega, mul_neg]
  let err_vec : ℝ → Fin n × Fin d → ℝ := fun t y ↦
    (((Φ_mat p)ᵀ)⁻¹ *ᵥ rhs_vec y.2 t) y.1
  have herr_cont : ∀ y : Fin n × Fin d, ContinuousAt (fun t ↦ err_vec t y) 0 := fun ⟨v, s⟩ ↦ by
    have heq : (fun t ↦ err_vec t (v, s)) =
        fun t ↦ ∑ k : Fin n, ((Φ_mat p)ᵀ)⁻¹ v k * rhs_vec s t k := rfl
    rw [heq]
    exact continuousAt_sum_real _ _ fun k _ ↦ continuousAt_const.mul (hrhs_cont s k)
  have hrig_err : ∀ t : ℝ, IsUnit (M_poly t).det →
      (undirRigMat G (q_pert t))ᵀ *ᵥ x_raw t = t ^ (2 * 3 ^ r + 2) • err_vec t :=
    fun t ht_unit ↦ by
      ext ⟨v, s⟩
      rw [undirRigMat_transpose_mulVec, hS_eq t]
      have hinv := congrArg (fun w ↦ ((Φ_mat p)ᵀ)⁻¹ *ᵥ w) (hΦ_Sq s t ht_unit)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΦpT_unit, Matrix.one_mulVec,
        Matrix.mulVec_smul] at hinv
      exact congr_fun hinv v
  -- Step 6: Cramer stress projection x_proj(t) and perturbed matrix M_tilde(t).
  let d_q : ℝ → ℝ := fun t ↦ MvPolynomial.aeval (γ_curve t) D_poly
  have hdq_zero : d_q 0 ≠ 0 := by simpa [d_q, hγ_zero] using hDp_ne
  have hdq_cont : ContinuousAt d_q 0 := continuousAt_aeval_comp γ_curve hγ_cont D_poly
  let corr_vec : ℝ → G.edgeSet → ℝ := fun t e ↦
    -(d_q t)⁻¹ * ∑ y : Fin n × Fin d, MvPolynomial.aeval (γ_curve t) (N_num e y) * err_vec t y
  have hcorr_cont : ∀ e : G.edgeSet, ContinuousAt (fun t ↦ corr_vec t e) 0 := fun e ↦
    (Filter.Tendsto.neg (hdq_cont.inv₀ hdq_zero)).mul
      (continuousAt_sum_real _ _ fun y _ ↦
        (continuousAt_aeval_comp γ_curve hγ_cont (N_num e y)).mul (herr_cont y))
  let c_x : ℝ → Bbar → ℝ := fun t ↦ (d_q t)⁻¹ • fun u ↦ x_raw t u.1
  let x_proj : ℝ → G.edgeSet → ℝ := fun t ↦ (K_stress.map (MvPolynomial.aeval (γ_curve t))) *ᵥ c_x t
  have hxproj_decomp : ∀ t : ℝ, IsUnit (M_poly t).det → d_q t ≠ 0 →
      x_proj t = x_raw t + t ^ (2 * 3 ^ r + 2) • corr_vec t := fun t ht_unit hdqt_ne ↦ by
    ext e
    have herr := hK_proj_err (q_pert t) hdqt_ne (x_raw t) e
    change x_proj t e - x_raw t e =
      -(d_q t)⁻¹ * ∑ y : Fin n × Fin d,
        MvPolynomial.aeval (γ_curve t) (N_num e y) * ((undirRigMat G (q_pert t))ᵀ *ᵥ x_raw t) y
      at herr
    rw [hrig_err t ht_unit] at herr
    have hpull : -(d_q t)⁻¹ * ∑ y : Fin n × Fin d,
        MvPolynomial.aeval (γ_curve t) (N_num e y) * (t ^ (2 * 3 ^ r + 2) • err_vec t) y =
        t ^ (2 * 3 ^ r + 2) * corr_vec t e := by
      simp only [corr_vec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hpull] at herr
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  let M_tilde : ℝ → Matrix (Fin M) (Fin M) ℝ := fun t ↦
    M_poly t + E_mat t * (Q * stressMatrix (edgeToStress G (corr_vec t)) * Qᵀ) * E_mat t
  have hMtilde_symm : ∀ t : ℝ, (M_tilde t).IsSymm := fun t ↦ by
    have hEsymm : (E_mat t).IsSymm := Matrix.isSymm_diagonal _
    have hΩc : (stressMatrix (edgeToStress G (corr_vec t))).IsSymm :=
      (isFrameworkStress_edgeToStress G (corr_vec t)).isSymm_stressMatrix
    have h2 : (E_mat t * (Q * stressMatrix (edgeToStress G (corr_vec t)) * Qᵀ) * E_mat t).IsSymm :=
      by simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hEsymm.eq,
        hΩc.eq, Matrix.mul_assoc]
    exact (hMpoly_symm t).add h2
  have hMtilde_zero : M_tilde 0 = M_poly 0 := by
    simp [M_tilde, hE0]
  have hMtilde0_pd : (M_tilde 0).PosDef := by
    rw [hMtilde_zero]
    exact hMpoly0_pd
  have hMtilde_cont : ∀ α β : Fin M, ContinuousAt (fun t ↦ M_tilde t α β) 0 := fun α β ↦ by
    have hΩc_cont : ∀ i j : Fin n,
        ContinuousAt (fun t ↦ stressMatrix (edgeToStress G (corr_vec t)) i j) 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        have heq : (fun t ↦ stressMatrix (edgeToStress G (corr_vec t)) i i) =
            fun t ↦ ∑ k ∈ Finset.univ.erase i,
              if h : G.Adj i k then corr_vec t ⟨s(i, k), G.mem_edgeSet.mpr h⟩ else 0 :=
          funext fun t ↦ by
            rw [stressMatrix_apply_diag]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hadj : G.Adj i k
            · simp [edgeToStress_of_adj G (corr_vec t) hadj, hadj]
            · simp [edgeToStress_of_not_adj G (corr_vec t) hadj, hadj]
        rw [heq]
        refine continuousAt_sum_real _ _ fun k _ ↦ ?_
        by_cases hadj : G.Adj i k
        · simpa [hadj] using hcorr_cont ⟨s(i, k), G.mem_edgeSet.mpr hadj⟩
        · simpa [hadj] using continuousAt_const
      · have heq : (fun t ↦ stressMatrix (edgeToStress G (corr_vec t)) i j) =
            fun t ↦ if h : G.Adj i j then -corr_vec t ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0 :=
          funext fun t ↦ by
            rw [stressMatrix_apply_of_ne _ hij]
            by_cases hadj : G.Adj i j
            · simp [edgeToStress_of_adj G (corr_vec t) hadj, hadj]
            · simp [edgeToStress_of_not_adj G (corr_vec t) hadj, hadj]
        rw [heq]
        by_cases hadj : G.Adj i j
        · simp only [hadj, ↓reduceDIte]
          exact Filter.Tendsto.neg (hcorr_cont _)
        · simpa [hadj] using continuousAt_const
    have heq : (fun t ↦ M_tilde t α β) = fun t ↦
        M_poly t α β + t ^ (3 ^ r + 1 - b (blk α)) *
          (∑ i : Fin n, ∑ j : Fin n,
            Q α i * stressMatrix (edgeToStress G (corr_vec t)) i j * Q β j) *
          t ^ (3 ^ r + 1 - b (blk β)) := by
      funext t
      dsimp only [M_tilde, E_mat]
      rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      congr 1
      congr 1
      congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [heq]
    refine (hMpoly_cont α β).continuousAt.add ?_
    refine ((continuous_pow _).continuousAt.mul ?_).mul (continuous_pow _).continuousAt
    exact continuousAt_sum_real _ _ fun i _ ↦ continuousAt_sum_real _ _ fun j _ ↦
      (continuousAt_const.mul (hΩc_cont i j)).mul continuousAt_const
  have hLMtildeL_eq : ∀ t : ℝ, IsUnit (M_poly t).det → d_q t ≠ 0 →
      L_mat t * M_tilde t * L_mat t = Q * stressMatrix (edgeToStress G (x_proj t)) * Qᵀ :=
    fun t ht_unit hdqt_ne ↦ by
      have hΩ_proj : stressMatrix (edgeToStress G (x_proj t)) =
          S_mat t + t ^ (2 * 3 ^ r + 2) • stressMatrix (edgeToStress G (corr_vec t)) := by
        rw [← edgeStressLinearMap_apply, hxproj_decomp t ht_unit hdqt_ne, map_add, map_smul,
          edgeStressLinearMap_apply, edgeStressLinearMap_apply, hS_eq t]
      rw [hΩ_proj]
      dsimp only [M_tilde]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hLML_eq t]
      congr 1
      calc L_mat t * (E_mat t * (Q * stressMatrix (edgeToStress G (corr_vec t)) * Qᵀ) * E_mat t) *
            L_mat t
          = (L_mat t * E_mat t) * (Q * stressMatrix (edgeToStress G (corr_vec t)) * Qᵀ) *
              (E_mat t * L_mat t) := by simp only [Matrix.mul_assoc]
        _ = t ^ (2 * 3 ^ r + 2) • (Q * stressMatrix (edgeToStress G (corr_vec t)) * Qᵀ) := by
            rw [hLE_mul t, hEL_mul t, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
              Matrix.mul_one, smul_smul, ← pow_add,
              show (3 ^ r + 1) + (3 ^ r + 1) = 2 * 3 ^ r + 2 by omega]
  -- Step 7: Open-condition intersection at t = 0 and generic semidefinite pencil descent.
  have hev_Mpoly : ∀ᶠ t in 𝓝 (0 : ℝ), (M_poly t).det ≠ 0 :=
    ((continuous_det_real M_poly hMpoly_cont).continuousAt).eventually_ne hMpoly0_det
  have hev_dq : ∀ᶠ t in 𝓝 (0 : ℝ), d_q t ≠ 0 := hdq_cont.eventually_ne hdq_zero
  have hev_Mtilde : ∀ᶠ t in 𝓝 (0 : ℝ), (M_tilde t).PosDef :=
    isOpen_posDef_entrywise hM_pos M_tilde hMtilde_symm hMtilde_cont hMtilde0_pd
  have hev_Φq : ∀ᶠ t in 𝓝 (0 : ℝ), (Φ_mat (q_pert t)).det ≠ 0 := by
    have hcont : ContinuousAt (fun t ↦ (Φ_mat (q_pert t)).det) 0 := by
      refine continuousAt_det_real (fun t ↦ Φ_mat (q_pert t)) fun i k ↦ ?_
      dsimp only [Φ_mat, Matrix.of_apply]
      rcases eFull.symm k with α | (_ | s)
      · exact continuousAt_const
      · exact continuousAt_const
      · exact hγ_cont (i, s)
    have h0 : (Φ_mat (q_pert 0)).det ≠ 0 := by
      have hq0 : q_pert 0 = p := by
        ext i s
        exact congr_fun hγ_zero (i, s)
      rwa [hq0]
    exact hcont.eventually_ne h0
  have hev_HJ : ∀ᶠ t in 𝓝 (0 : ℝ), ((homConfigMat (q_pert t)).submatrix rJ cO).det ≠ 0 := by
    have hcont : ContinuousAt (fun t ↦ ((homConfigMat (q_pert t)).submatrix rJ cO).det) 0 := by
      refine continuousAt_det_real (fun t ↦ (homConfigMat (q_pert t)).submatrix rJ cO) fun i j ↦ ?_
      simp only [Matrix.submatrix_apply, homConfigMat]
      rcases cO j with _ | s
      · exact continuousAt_const
      · exact hγ_cont (rJ i, s)
    have h0 : ((homConfigMat (q_pert 0)).submatrix rJ cO).det ≠ 0 := by
      have hq0 : q_pert 0 = p := by
        ext i s
        exact congr_fun hγ_zero (i, s)
      rwa [hq0]
    exact hcont.eventually_ne h0
  let N_pencil : Bbar → Matrix I_comp I_comp (MvPolynomial (Fin n × Fin d) ℚ) :=
    fun b_idx ↦ (polyEdgeStressMat G K_stress b_idx).submatrix Subtype.val Subtype.val
  have hN_symm : ∀ b_idx : Bbar, (N_pencil b_idx)ᵀ = N_pencil b_idx := fun b_idx ↦
    Matrix.ext fun u v ↦
      congr_fun (congr_fun (polyEdgeStressMat_transpose G K_stress b_idx) u.1) v.1
  have hN_eval : ∀ (q_c : Fin n × Fin d → ℝ) (c : Bbar → ℝ),
      ∑ b_idx : Bbar, c b_idx • (N_pencil b_idx).map (MvPolynomial.aeval q_c) =
        (stressMatrix (edgeToStress G ((K_stress.map (MvPolynomial.aeval q_c)) *ᵥ c))).submatrix
          (Subtype.val : I_comp → Fin n) Subtype.val := fun q_c c ↦ by
    rw [← sum_polyEdgeStressMat_aeval G K_stress q_c c]
    ext u v
    simp [N_pencil, Matrix.sum_apply]
  have hfreq : ∃ᶠ q_c in 𝓝 (fun y : Fin n × Fin d ↦ p y.1 y.2),
      ∃ c : Bbar → ℝ,
        (∑ b_idx : Bbar, c b_idx • (N_pencil b_idx).map (MvPolynomial.aeval q_c)).PosDef := by
    rw [Filter.frequently_iff]
    intro U_set hU_mem
    have hev_U : ∀ᶠ t in 𝓝 (0 : ℝ), γ_curve t ∈ U_set :=
      hγ_pi_cont.eventually (hγ_zero.symm ▸ hU_mem)
    have hev_all := hev_U.and (hev_Mpoly.and (hev_dq.and (hev_Mtilde.and (hev_Φq.and hev_HJ))))
    obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
    let t₀ : ℝ := ε / 2
    have ht₀_pos : 0 < t₀ := half_pos hε_pos
    have ht₀_dist : dist t₀ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact half_lt_self hε_pos
    obtain ⟨htU, htMpoly, htdq, htMtilde, htΦ, htHJ⟩ := hball ht₀_dist
    have ht_unit : IsUnit (M_poly t₀).det := isUnit_iff_ne_zero.mpr htMpoly
    have hL_pd : (L_mat t₀ * M_tilde t₀ * L_mat t₀).PosDef :=
      posDef_diagonal_sandwich rfl (fun α ↦ pow_pos ht₀_pos _) htMtilde
    rw [hLMtildeL_eq t₀ ht_unit htdq] at hL_pd
    have hω_t₀ : IsEquilibriumStress G (q_pert t₀) (edgeToStress G (x_proj t₀)) :=
      hK_eq_stress (q_pert t₀) (c_x t₀)
    have hsub_pd : ((stressMatrix (edgeToStress G (x_proj t₀))).submatrix
        (Subtype.val : I_comp → Fin n) Subtype.val).PosDef :=
      posDef_submatrix_of_posDef_Q_sandwich hω_t₀ hL_pd eFull htΦ rJ cO eO heO htHJ
    refine ⟨γ_curve t₀, htU, c_x t₀, ?_⟩
    rw [hN_eval (γ_curve t₀) (c_x t₀)]
    exact hsub_pd
  obtain ⟨c₀, hc₀_pd⟩ := exists_posDef_at_generic_of_frequently N_pencil hN_symm hp hfreq
  rw [hN_eval] at hc₀_pd
  let p_c : Fin n × Fin d → ℝ := fun y ↦ p y.1 y.2
  let ω_p : Fin n → Fin n → ℝ := edgeToStress G ((K_stress.map (MvPolynomial.aeval p_c)) *ᵥ c₀)
  have hω_p : IsEquilibriumStress G p ω_p := hK_eq_stress p c₀
  obtain ⟨hpsd, hrank⟩ :=
    posSemidef_and_rank_of_posDef_submatrix hn hp_span hω_p rJ cO eO heO hdet_Hp hc₀_pd
  exact ⟨ω_p, hω_p, hpsd, hrank⟩

/-- **Gortler--Thurston Generic Universal Rigidity Necessity Theorem** ($d \ge 1$,
$|V| \ge d + 2$): every generically placed universally rigid bar-and-joint framework $(G, p)$ in
$\mathbb{R}^d$ admits a positive-semidefinite equilibrium stress $\omega$ achieving maximal rank
$\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$. -/
theorem gortlerThurston_exists_posSemidef_stressMatrix_rank_aux
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hur : IsUniversallyRigid G p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).PosSemidef ∧
      (stressMatrix ω).rank + d + 1 = Fintype.card V := by
  let n : ℕ := Fintype.card V
  let eV : Fin n ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin n) := G.comap eV
  let isoG : G' ≃g G := ⟨eV, fun {_ _} ↦ Iff.rfl⟩
  have hp' : IsGenericConfig (p ∘ isoG) := (isGenericConfig_comp_iso_iff isoG p).mpr hp
  have hur' : IsUniversallyRigid G' (p ∘ isoG) := (isUniversallyRigid_comp_iso_iff isoG p).mpr hur
  obtain ⟨ω', hω', hpsd', hrank'⟩ := gortlerThurston_fin hd hV hp' hur'
  let ω : V → V → ℝ := fun i j ↦ ω' (isoG.symm i) (isoG.symm j)
  have hω_pull : (fun i j ↦ ω (isoG i) (isoG j)) = ω' := by
    ext i j; simp [ω, isoG.symm_apply_apply]
  have hω : IsEquilibriumStress G p ω :=
    (isEquilibriumStress_comp_iso_iff isoG p ω).mp (hω_pull.symm ▸ hω')
  have hpsd : (stressMatrix ω).PosSemidef := by
    have hmat := stressMatrix_comp_iso isoG ω
    rw [hω_pull] at hmat
    rw [hmat] at hpsd'
    exact (Matrix.posSemidef_submatrix_equiv isoG.toEquiv).mp hpsd'
  have hrank : (stressMatrix ω).rank + d + 1 = Fintype.card V := by
    have hrk := rank_stressMatrix_comp_iso isoG ω
    rw [hω_pull] at hrk
    omega
  exact ⟨ω, hω, hpsd, hrank⟩

end AffineBasisComplementAndPerturbation

end EuclideanGeometry
