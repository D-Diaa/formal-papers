/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.TorusDirac.ZakBasis
public import PaperLib.Geometry.Riemannian.TorusDirac.TwistedDirac
public import PaperLib.Analysis.Fredholm.SemiFredholmPath
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Weighted Zak--Hermite `H¹` Sobolev Space and Flat Chiral Twisted Dirac Operator

Constructs the weighted Zak--Hermite Sobolev space `PaperLib.TorusDirac.H1Space m γ` for the
theta bundle `PaperLib.TorusDirac.ThetaFiber m γ` over `UnitAddTorus (Fin (2 * m))`, proves its
compact injective embedding `PaperLib.TorusDirac.h1ToL2` into `PaperLib.TorusDirac.L2Cube m γ`,
defines bounded coordinate covariant derivatives `PaperLib.TorusDirac.covDerivH1` (with `H¹`
coercivity) and continuous bundle-endomorphism multipliers `PaperLib.TorusDirac.l2MulContEnd`,
and proves `PaperLib.TorusDirac.flatDiracPosH1 m` is Fredholm of index `1` when `Even m`.
All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal

namespace PaperLib.TorusDirac

private local instance instIsFiniteMeasureUnitCubeH1 (n : ℕ) :
    IsFiniteMeasure (volume.restrict (unitCube n)) :=
  isFiniteMeasure_unitCube n

/-! ### Helper lemmas and partial-bijection shift operators on complex `ℓ²` spaces -/

private theorem lp2_summable_sq {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) :
    Summable fun i ↦ ‖u i‖ ^ 2 := by
  simpa using (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private theorem lp2_norm_sq {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) : ‖u‖ ^ 2 = ∑' i, ‖u i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u

private theorem lp2_summable_mul_sq {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) (c : ι → ℝ) (C : ℝ)
    (h0 : ∀ i, 0 ≤ c i) (hC : ∀ i, c i ≤ C) : Summable fun i ↦ c i * ‖u i‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (h0 i) (sq_nonneg _))
    (fun i ↦ mul_le_mul_of_nonneg_right (hC i) (sq_nonneg _)) ((lp2_summable_sq u).mul_left C)

private theorem memℓp_two_of_summable_sq {ι : Type*} {f : ι → ℂ}
    (hf : Summable fun i ↦ ‖f i‖ ^ 2) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]; simpa using hf

private theorem lp2_norm_le_of_sq_le {ι₁ ι₂ : Type*} (u : lp (fun _ : ι₁ ↦ ℂ) 2)
    (v : lp (fun _ : ι₂ ↦ ℂ) 2) {C : ℝ} (hC : 0 ≤ C)
    (hsq : ∑' j, ‖v j‖ ^ 2 ≤ C ^ 2 * ∑' i, ‖u i‖ ^ 2) : ‖v‖ ≤ C * ‖u‖ := by
  rw [← lp2_norm_sq u, ← lp2_norm_sq v, ← mul_pow] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC (norm_nonneg u)) (by simpa [sq] using hsq)

private theorem lp2_inner_single_left {ι : Type*} [DecidableEq ι] (i : ι) (c : ℂ)
    (u : lp (fun _ : ι ↦ ℂ) 2) : ⟪lp.single 2 i c, u⟫_ℂ = starRingEnd ℂ c * u i := by
  rw [lp.inner_eq_tsum, tsum_eq_single i (fun j hj ↦ by simp [lp.single_apply, hj])]
  simp [lp.single_apply, RCLike.inner_apply, mul_comm]

private theorem lp2_dense_span_single (ι : Type*) [DecidableEq ι] :
    Dense (Submodule.span ℂ (Set.range fun i : ι ↦ lp.single 2 i (1 : ℂ)) :
      Set (lp (fun _ : ι ↦ ℂ) 2)) := by
  have hbot : (Submodule.span ℂ (Set.range fun i : ι ↦ lp.single 2 i (1 : ℂ)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu; ext i
    have hmem : lp.single 2 i (1 : ℂ) ∈
        Submodule.span ℂ (Set.range fun j : ι ↦ lp.single 2 j (1 : ℂ)) :=
      Submodule.subset_span ⟨i, rfl⟩
    simpa [lp2_inner_single_left] using Submodule.inner_right_of_mem_orthogonal hmem hu
  have htop : (Submodule.span ℂ (Set.range fun i : ι ↦ lp.single 2 i (1 : ℂ))).topologicalClosure =
      ⊤ := by rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot,
        Submodule.bot_orthogonal_eq_top]
  rw [dense_iff_closure_eq]; exact congrArg SetLike.coe htop

private theorem lp2_clm_ext_single {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {T S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] E}
    (h : ∀ i, T (lp.single 2 i (1 : ℂ)) = S (lp.single 2 i (1 : ℂ))) : T = S :=
  ContinuousLinearMap.ext_on (lp2_dense_span_single ι) fun _ ⟨i, hi⟩ ↦ hi ▸ h i

private theorem lp2_finset_sum_apply {ι α : Type*} (s : Finset α)
    (f : α → lp (fun _ : ι ↦ ℂ) 2) (i : ι) : (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply,
    ih]

private theorem tsum_subtype_of_zero {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (P : ι → Prop) (f : ι → M) (hf : ∀ i, ¬ P i → f i = 0) :
    (∑' i : {i // P i}, f i.1) = ∑' i : ι, f i := by
  have hind : Set.indicator {i | P i} f = f := by
    ext i; by_cases hi : P i <;> simp [Set.indicator, hi, hf i]
  have heq : (∑' i : {i // P i}, f i.1) = ∑' i : ↑{i | P i}, f i.1 :=
    (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl).tsum_eq fun i : ↑{i | P i} ↦ f i.1
  rw [heq, tsum_subtype {i | P i} f, hind]

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] :
    ∀ (m : ℕ) (f : Fin (2 * m) → M),
      ∑ a : Fin (2 * m), f a = ∑ j : Fin m, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩)
  | 0, _ => by simp
  | m + 1, f => by
    change ∑ a : Fin (2 * m + 1 + 1), f a = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      show (∑ i : Fin (2 * m), f i.castSucc.castSucc) = ∑ a : Fin (2 * m), f ⟨a.1, by omega⟩
        from Finset.sum_congr rfl fun _ _ ↦ rfl,
      sum_fin_two_mul m (fun a : Fin (2 * m) ↦ f ⟨a.1, by omega⟩), Fin.sum_univ_castSucc,
      add_assoc]; rfl

private theorem sum_offdiag_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M] {m : ℕ}
    (g : Fin m → Fin m → M) (hanti : ∀ j k, j ≠ k → g j k + g k j = 0) :
    ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, g j k = 0 := by
  have herase : ∀ (h : Fin m → Fin m → M) (j : Fin m),
      ∑ k ∈ Finset.univ.erase j, h j k = ∑ k : Fin m, if k ≠ j then h j k else 0 := fun h j ↦ by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext k; simp [and_comm]) fun _ _ ↦ rfl
  have hcomm : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, g j k =
      ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, g k j := by
    simp_rw [herase g, herase (fun j k ↦ g k j)]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      by_cases h : k = j
      · subst h; simp
      · simp [h, Ne.symm h]
  have h2 : (2 : ℂ) • ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, g j k = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [hcomm]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun k hk ↦ hanti j k (Finset.ne_of_mem_erase hk).symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

section LpShift
variable {ι₁ ι₂ : Type*} (σ : ι₂ → ι₁) (P : ι₂ → Prop) [DecidablePred P]
  (hσ : ∀ j₁, P j₁ → ∀ j₂, P j₂ → σ j₁ = σ j₂ → j₁ = j₂) (w : ι₂ → ℂ) {C : ℝ} (hC : 0 ≤ C)
  (hw : ∀ j, P j → ‖w j‖ ≤ C)

/-- Weighted partial injective shift on complex `ℓ²` spaces:
`(lpShift σ P hσ w hC hw u) j = if P j then w j * u (σ j) else 0`. -/
private def lpShift : lp (fun _ : ι₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι₂ ↦ ℂ) 2 :=
  have hmem : ∀ u : lp (fun _ : ι₁ ↦ ℂ) 2,
      Summable (fun j : ι₂ ↦ ‖if P j then w j * u (σ j) else 0‖ ^ 2) ∧
      (∑' j : ι₂, ‖if P j then w j * u (σ j) else 0‖ ^ 2) ≤ C ^ 2 * ∑' i : ι₁, ‖u i‖ ^ 2 := by
    intro u
    have hinj : Function.Injective (fun j : ↑{j : ι₂ | P j} ↦ σ j.1) :=
      fun a b hab ↦ Subtype.ext (hσ a.1 a.2 b.1 b.2 hab)
    have hind : (fun j : ι₂ ↦ if P j then ‖u (σ j)‖ ^ 2 else 0) =
        Set.indicator {j | P j} (fun j ↦ ‖u (σ j)‖ ^ 2) :=
      funext fun j ↦ by by_cases hj : P j <;> simp [Set.indicator, hj]
    have hsub : Summable (fun j : ι₂ ↦ if P j then ‖u (σ j)‖ ^ 2 else 0) := by
      rw [hind]; exact (summable_subtype_iff_indicator (s := {j | P j})).mp
        ((lp2_summable_sq u).comp_injective hinj)
    have hle : ∀ j : ι₂, ‖if P j then w j * u (σ j) else 0‖ ^ 2 ≤
        C ^ 2 * (if P j then ‖u (σ j)‖ ^ 2 else 0) := fun j ↦ by
      by_cases hj : P j
      · simp only [hj, ↓reduceIte, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hw j hj) 2) (sq_nonneg _)
      · simp [hj]
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle (hsub.mul_left (C ^ 2))
    refine ⟨hsum, ?_⟩
    calc ∑' j : ι₂, ‖if P j then w j * u (σ j) else 0‖ ^ 2
        ≤ ∑' j : ι₂, C ^ 2 * (if P j then ‖u (σ j)‖ ^ 2 else 0) :=
          hsum.tsum_le_tsum hle (hsub.mul_left (C ^ 2))
      _ = C ^ 2 * ∑' j : ↑{j : ι₂ | P j}, ‖u (σ j.1)‖ ^ 2 := by
          rw [tsum_mul_left, hind, ← tsum_subtype {j | P j} (fun j ↦ ‖u (σ j)‖ ^ 2)]
      _ ≤ C ^ 2 * ∑' i : ι₁, ‖u i‖ ^ 2 := by
          gcongr; exact tsum_comp_le_tsum_of_inj (lp2_summable_sq u) (fun _ ↦ sq_nonneg _) hinj
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun j ↦ if P j then w j * u (σ j) else 0,
        memℓp_two_of_summable_sq (hmem u).1⟩
      map_add' := fun u v ↦ by
        ext j; change (if P j then w j * (u + v) (σ j) else 0) =
          (if P j then w j * u (σ j) else 0) + (if P j then w j * v (σ j) else 0)
        by_cases hj : P j <;> simp [hj, mul_add]
      map_smul' := fun c u ↦ by
        ext j; change (if P j then w j * (c • u) (σ j) else 0) =
          c * (if P j then w j * u (σ j) else 0)
        by_cases hj : P j <;> simp [hj]; ring }
    C (fun u ↦ lp2_norm_le_of_sq_le u _ hC (hmem u).2)

private theorem lpShift_apply (u : lp (fun _ : ι₁ ↦ ℂ) 2) (j : ι₂) :
    lpShift σ P hσ w hC hw u j = if P j then w j * u (σ j) else 0 := rfl

private theorem norm_lpShift_le : ‖lpShift σ P hσ w hC hw‖ ≤ C := by
  unfold lpShift; exact LinearMap.mkContinuous_norm_le _ hC _

end LpShift

private theorem lpShift_single_of_bij {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {σ : ι₂ → ι₁} {P : ι₂ → Prop} [DecidablePred P]
    {hσ : ∀ j₁, P j₁ → ∀ j₂, P j₂ → σ j₁ = σ j₂ → j₁ = j₂} {w : ι₂ → ℂ} {C : ℝ} {hC : 0 ≤ C}
    {hw : ∀ j, P j → ‖w j‖ ≤ C} (τ : ι₁ → ι₂) (Q : ι₁ → Prop) [DecidablePred Q]
    (hPQ : ∀ j, P j → Q (σ j) ∧ τ (σ j) = j) (hQP : ∀ i, Q i → P (τ i) ∧ σ (τ i) = i) (i : ι₁) :
    lpShift σ P hσ w hC hw (lp.single 2 i (1 : ℂ)) =
      if Q i then w (τ i) • lp.single 2 (τ i) (1 : ℂ) else 0 := by
  ext j; simp only [lpShift_apply, lp.single_apply, Pi.single_apply]
  by_cases hQi : Q i
  · simp only [hQi, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
      Pi.single_apply]
    by_cases hj : j = τ i
    · subst hj; simp [(hQP i hQi).1, (hQP i hQi).2]
    · simp only [hj, ↓reduceIte, mul_zero]
      split_ifs with hPj hσj
      · exact (hj (by rw [← hσj, (hPQ j hPj).2])).elim
      · simp
      · rfl
  · simp only [hQi, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with hPj hσj
    · exact (hQi (hσj ▸ (hPQ j hPj).1)).elim
    · simp
    · rfl

private theorem lpShift_norm_sq_of_bij {ι₁ ι₂ : Type*} {σ : ι₂ → ι₁} {P : ι₂ → Prop}
    [DecidablePred P] {hσ : ∀ j₁, P j₁ → ∀ j₂, P j₂ → σ j₁ = σ j₂ → j₁ = j₂} {w : ι₂ → ℂ} {C : ℝ}
    {hC : 0 ≤ C} {hw : ∀ j, P j → ‖w j‖ ≤ C} (τ : ι₁ → ι₂) (Q : ι₁ → Prop) [DecidablePred Q]
    (hPQ : ∀ j, P j → Q (σ j) ∧ τ (σ j) = j) (hQP : ∀ i, Q i → P (τ i) ∧ σ (τ i) = i)
    (u : lp (fun _ : ι₁ ↦ ℂ) 2) :
    ‖lpShift σ P hσ w hC hw u‖ ^ 2 = ∑' i : ι₁, if Q i then ‖w (τ i)‖ ^ 2 * ‖u i‖ ^ 2 else 0 := by
  let e : {i // Q i} ≃ {j // P j} :=
    ⟨fun i ↦ ⟨τ i.1, (hQP i.1 i.2).1⟩, fun j ↦ ⟨σ j.1, (hPQ j.1 j.2).1⟩,
      fun i ↦ Subtype.ext (hQP i.1 i.2).2, fun j ↦ Subtype.ext (hPQ j.1 j.2).2⟩
  rw [lp2_norm_sq, ← tsum_subtype_of_zero P _ (fun j hj ↦ by simp [lpShift_apply, hj]),
    ← e.tsum_eq, ← tsum_subtype_of_zero Q _ (fun i hi ↦ by simp [hi])]
  exact tsum_congr fun i ↦ by
    simp only [e, Equiv.coe_fn_mk, lpShift_apply, (hQP i.1 i.2).1, (hQP i.1 i.2).2, i.2, ↓reduceIte,
      norm_mul, mul_pow]

private theorem sectionToL2_eq_add_smul {m : ℕ} {γ : Type*} [Fintype γ]
    (s s1 s2 : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯) (c1 c2 : ℂ)
    (h : ∀ v, liftSection s v = c1 • liftSection s1 v + c2 • liftSection s2 v) :
    sectionToL2 m s = c1 • sectionToL2 m s1 + c2 • sectionToL2 m s2 := by
  refine Lp.ext ?_
  filter_upwards [sectionToL2_ae m s, Lp.coeFn_add (c1 • sectionToL2 m s1) (c2 • sectionToL2 m s2),
    Lp.coeFn_smul c1 (sectionToL2 m s1), Lp.coeFn_smul c2 (sectionToL2 m s2),
    sectionToL2_ae m s1, sectionToL2_ae m s2] with v hL hadd hs1 hs2 h1 h2
  rw [hL, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, h1, h2, h v]

/-! ### Section 1: Weighted Zak--Hermite Sobolev space `H1Space` -/

/-- Sobolev `H¹` weight `w_m(α) = √(1 + ∑_{j < m} (α_j + 1))` on Zak--Hermite multi-indices. -/
def h1Weight (m : ℕ) (α : Fin m → ℕ) : ℝ :=
  Real.sqrt (1 + ∑ j : Fin m, ((α j : ℝ) + 1))

theorem h1Weight_def (m : ℕ) (α : Fin m → ℕ) :
    h1Weight m α = Real.sqrt (1 + ∑ j : Fin m, ((α j : ℝ) + 1)) := (rfl)

theorem one_le_h1Weight (m : ℕ) (α : Fin m → ℕ) : 1 ≤ h1Weight m α := by
  rw [h1Weight_def]
  have : 0 ≤ ∑ j : Fin m, ((α j : ℝ) + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
  exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))

theorem h1Weight_pos (m : ℕ) (α : Fin m → ℕ) : 0 < h1Weight m α :=
  lt_of_lt_of_le zero_lt_one (one_le_h1Weight m α)

@[simp] theorem h1Weight_sq (m : ℕ) (α : Fin m → ℕ) :
    h1Weight m α ^ 2 = 1 + ∑ j : Fin m, ((α j : ℝ) + 1) := by
  rw [h1Weight_def, Real.sq_sqrt]
  have : 0 ≤ ∑ j : Fin m, ((α j : ℝ) + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

/-- Weighted Zak--Hermite `H¹` Sobolev space modeled on `ℓ²((Fin m → ℕ) × γ, ℂ)`. -/
abbrev H1Space (m : ℕ) (γ : Type*) := lp (fun _ : (Fin m → ℕ) × γ ↦ ℂ) 2

/-- Weighted Zak--Hermite basis vector `h1Weight m α • e_{α, ε}` in `H1Space m γ`. -/
def h1BasisVec (m : ℕ) (γ : Type*) [DecidableEq γ]
    (α : Fin m → ℕ) (ε : γ) : H1Space m γ :=
  (h1Weight m α : ℂ) • lp.single 2 (α, ε) (1 : ℂ)

theorem h1BasisVec_def (m : ℕ) (γ : Type*) [DecidableEq γ]
    (α : Fin m → ℕ) (ε : γ) :
    h1BasisVec m γ α ε = (h1Weight m α : ℂ) • lp.single 2 (α, ε) (1 : ℂ) := (rfl)

theorem dense_span_h1BasisVec (m : ℕ) (γ : Type*) [DecidableEq γ] :
    Dense (Submodule.span ℂ
      (Set.range fun p : (Fin m → ℕ) × γ ↦ h1BasisVec m γ p.1 p.2) : Set (H1Space m γ)) := by
  refine (lp2_dense_span_single ((Fin m → ℕ) × γ)).mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨α, ε⟩, rfl⟩
  have hw : (h1Weight m α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h1Weight_pos m α).ne'
  have hsm : (h1Weight m α : ℂ)⁻¹ • h1BasisVec m γ α ε ∈
      Submodule.span ℂ (Set.range fun p : (Fin m → ℕ) × γ ↦ h1BasisVec m γ p.1 p.2) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α, ε), rfl⟩)
  rwa [h1BasisVec_def, smul_smul, inv_mul_cancel₀ hw, one_smul] at hsm

/-! ### Section 2: Compact injective embedding `h1ToL2` -/

private theorem norm_inv_h1Weight_le (m : ℕ) (α : Fin m → ℕ) : ‖((h1Weight m α : ℂ))⁻¹‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (h1Weight_pos m α).le]
  exact inv_le_one_of_one_le₀ (one_le_h1Weight m α)

private def diagWeightInv (m : ℕ) (γ : Type*) :
    H1Space m γ →L[ℂ] lp (fun _ : (Fin m → ℕ) × γ ↦ ℂ) 2 :=
  lpShift id (fun _ ↦ True) (fun _ _ _ _ h ↦ h) (fun p ↦ ((h1Weight m p.1 : ℂ))⁻¹) zero_le_one
    (fun p _ ↦ norm_inv_h1Weight_le m p.1)

private theorem diagWeightInv_apply (m : ℕ) (γ : Type*)
    (u : H1Space m γ) (p : (Fin m → ℕ) × γ) :
    diagWeightInv m γ u p = ((h1Weight m p.1 : ℂ))⁻¹ * u p := by
  simp [diagWeightInv, lpShift_apply]

/-- Compact injective Sobolev embedding `H¹ ↪ L²` on Zak--Hermite modes. -/
def h1ToL2 (m : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ] : H1Space m γ →L[ℂ] L2Cube m γ :=
  (zakHermiteBasis m γ).repr.symm.toLinearIsometry.toContinuousLinearMap.comp (diagWeightInv m γ)

@[simp] theorem h1ToL2_h1BasisVec (m : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ]
    (α : Fin m → ℕ) (ε : γ) :
    h1ToL2 m γ (h1BasisVec m γ α ε) = sectionToL2 m (zakHermiteSection m α ε) := by
  have hw : (h1Weight m α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h1Weight_pos m α).ne'
  have hdiag : diagWeightInv m γ (h1BasisVec m γ α ε) = lp.single 2 (α, ε) (1 : ℂ) := by
    ext p; rw [diagWeightInv_apply, h1BasisVec_def]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
    by_cases hp : p = (α, ε)
    · subst hp; simp [hw]
    · simp [hp]
  change (zakHermiteBasis m γ).repr.symm (diagWeightInv m γ (h1BasisVec m γ α ε)) = _
  rw [hdiag, HilbertBasis.repr_symm_single, zakHermiteBasis_apply]

theorem h1ToL2_injective (m : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ] :
    Function.Injective (h1ToL2 m γ) := fun u v huv ↦ by
  have hdiag : diagWeightInv m γ u = diagWeightInv m γ v :=
    (zakHermiteBasis m γ).repr.symm.injective huv
  ext p; have hp := congrArg (fun f : lp (fun _ : (Fin m → ℕ) × γ ↦ ℂ) 2 ↦ f p) hdiag
  rw [diagWeightInv_apply, diagWeightInv_apply] at hp
  exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (h1Weight_pos m p.1).ne')) hp

private def diagWeightInvTrunc (m : ℕ) (γ : Type*) (N : ℕ) :
    H1Space m γ →L[ℂ] lp (fun _ : (Fin m → ℕ) × γ ↦ ℂ) 2 :=
  lpShift id (fun p : (Fin m → ℕ) × γ ↦ ∀ j : Fin m, p.1 j ≤ N) (fun _ _ _ _ h ↦ h)
    (fun p ↦ ((h1Weight m p.1 : ℂ))⁻¹) zero_le_one (fun p _ ↦ norm_inv_h1Weight_le m p.1)

private theorem isCompactOperator_diagWeightInvTrunc (m : ℕ) (γ : Type*) [Finite γ]
    (N : ℕ) : IsCompactOperator (diagWeightInvTrunc m γ N) := by
  classical
  have : Fintype γ := Fintype.ofFinite γ
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  rw [LinearMap.hasFiniteRange_iff_range, Submodule.fg_iff_finiteDimensional]
  let box : Finset ((Fin m → ℕ) × γ) :=
    (Fintype.piFinset fun _ : Fin m ↦ Finset.range (N + 1)) ×ˢ Finset.univ
  let S := Submodule.span ℂ ((fun p : (Fin m → ℕ) × γ ↦ lp.single 2 p (1 : ℂ)) '' (box : Set _))
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (box.finite_toSet.image _)
  refine Submodule.finiteDimensional_of_le (S₂ := S) ?_
  rintro _ ⟨u, rfl⟩
  have heq : diagWeightInvTrunc m γ N u =
      ∑ p ∈ box, (diagWeightInvTrunc m γ N u p) • lp.single 2 p (1 : ℂ) := by
    ext q; rw [lp2_finset_sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    by_cases hq : ∀ j : Fin m, q.1 j ≤ N
    · have hqbox : q ∈ box := by simp [box, fun j ↦ Nat.lt_succ_of_le (hq j)]
      rw [Finset.sum_eq_single q (fun _ _ hpq ↦ by simp [Ne.symm hpq]) (fun h ↦ (h hqbox).elim)]
      simp
    · rw [Finset.sum_eq_zero]
      · simp [diagWeightInvTrunc, lpShift_apply, hq]
      · intro p hp; simp [show q ≠ p from fun h ↦ by
          subst h; simp only [box, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range,
            Finset.mem_univ, and_true] at hp; exact hq fun j ↦ Nat.le_of_lt_succ (hp j)]
  change diagWeightInvTrunc m γ N u ∈ S; rw [heq]
  exact Submodule.sum_mem S fun p hp ↦ Submodule.smul_mem S _ (Submodule.subset_span ⟨p, hp, rfl⟩)

private theorem norm_diagWeightInv_sub_trunc_le (m : ℕ) (γ : Type*) (N : ℕ) :
    ‖diagWeightInv m γ - diagWeightInvTrunc m γ N‖ ≤ (Real.sqrt ((N : ℝ) + 1))⁻¹ := by
  let tail : H1Space m γ →L[ℂ] lp (fun _ : (Fin m → ℕ) × γ ↦ ℂ) 2 :=
    lpShift id (fun p : (Fin m → ℕ) × γ ↦ ¬ ∀ j : Fin m, p.1 j ≤ N) (fun _ _ _ _ h ↦ h)
      (fun p ↦ ((h1Weight m p.1 : ℂ))⁻¹) (C := (Real.sqrt ((N : ℝ) + 1))⁻¹) (by positivity)
      (fun p hp ↦ by
        push Not at hp; obtain ⟨j₀, hj₀⟩ := hp
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (h1Weight_pos m p.1).le]
        refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (by
          rw [h1Weight_def]; refine Real.sqrt_le_sqrt ?_
          have := Finset.single_le_sum (f := fun j : Fin m ↦ (p.1 j : ℝ) + 1)
            (fun _ _ ↦ by positivity) (Finset.mem_univ j₀)
          have : (N : ℝ) + 1 ≤ (p.1 j₀ : ℝ) := by exact_mod_cast hj₀
          linarith))
  rw [show diagWeightInv m γ - diagWeightInvTrunc m γ N = tail by
    ext u p; simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, diagWeightInv, diagWeightInvTrunc,
      tail, lpShift_apply]; by_cases hp : ∀ j : Fin m, p.1 j ≤ N <;> simp [hp]]
  exact norm_lpShift_le _ _ _ _ _ _

theorem isCompactOperator_h1ToL2 (m : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ] :
    IsCompactOperator (h1ToL2 m γ) := by
  have hcomp : IsCompactOperator (diagWeightInv m γ) := by
    refine isCompactOperator_of_tendsto (l := atTop) (F := fun N ↦ diagWeightInvTrunc m γ N) ?_
      (Eventually.of_forall (isCompactOperator_diagWeightInvTrunc m γ))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by rw [norm_sub_rev]; exact norm_diagWeightInv_sub_trunc_le m γ N)
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  exact hcomp.clm_comp (zakHermiteBasis m γ).repr.symm.toLinearIsometry.toContinuousLinearMap

/-! ### Section 3: Bounded coordinate covariant derivatives and `H¹` coercivity -/

private theorem sqrt_pi_mul_div_h1Weight_le (m : ℕ) (α : Fin m → ℕ) (j : Fin m) :
    Real.sqrt (Real.pi * ((α j : ℝ) + 1)) / h1Weight m α ≤ Real.sqrt Real.pi := by
  rw [div_le_iff₀ (h1Weight_pos m α), h1Weight_def, ← Real.sqrt_mul Real.pi_pos.le]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  have := Finset.single_le_sum (f := fun k : Fin m ↦ (α k : ℝ) + 1)
    (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  linarith

private theorem sqrt_pi_nat_div_h1Weight_le (m : ℕ) (α : Fin m → ℕ) (j : Fin m) :
    Real.sqrt (Real.pi * (α j : ℝ)) / h1Weight m α ≤ Real.sqrt Real.pi :=
  (div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le))
    (h1Weight_pos m α).le).trans (sqrt_pi_mul_div_h1Weight_le m α j)

private theorem update_sub_add_bij {m : ℕ} {γ : Type*} (j : Fin m) :
    (∀ q : (Fin m → ℕ) × γ, q.1 j ≠ 0 →
      True ∧ (Function.update (Function.update q.1 j (q.1 j - 1)) j
        (Function.update q.1 j (q.1 j - 1) j + 1), q.2) = q) ∧
    (∀ p : (Fin m → ℕ) × γ, True →
      Function.update p.1 j (p.1 j + 1) j ≠ 0 ∧
        (Function.update (Function.update p.1 j (p.1 j + 1)) j
          (Function.update p.1 j (p.1 j + 1) j - 1), p.2) = p) :=
  ⟨fun ⟨β, _⟩ h ↦ ⟨trivial, Prod.ext (funext fun i ↦ by
      by_cases hi : i = j
      · subst hi; simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
      · simp [hi]) rfl⟩,
   fun ⟨α, _⟩ _ ↦ ⟨by simp, Prod.ext (funext fun i ↦ by by_cases hi : i = j <;> simp [hi]) rfl⟩⟩

private def raiseShiftLp (m : ℕ) (γ : Type*) (j : Fin m) :
    H1Space m γ →L[ℂ] lp (fun _ : (Fin m → ℕ) × γ ↦ ℂ) 2 :=
  lpShift (fun p : (Fin m → ℕ) × γ ↦ (Function.update p.1 j (p.1 j - 1), p.2))
    (fun p : (Fin m → ℕ) × γ ↦ p.1 j ≠ 0)
    (fun p₁ h₁ p₂ h₂ h ↦ ((update_sub_add_bij (γ := γ) j).1 p₁ h₁).2.symm.trans
      ((congrArg (fun q : (Fin m → ℕ) × γ ↦ (Function.update q.1 j (q.1 j + 1), q.2)) h).trans
        ((update_sub_add_bij (γ := γ) j).1 p₂ h₂).2))
    (fun p ↦ ((Real.sqrt (Real.pi * (p.1 j : ℝ)) /
      h1Weight m (Function.update p.1 j (p.1 j - 1)) : ℝ) : ℂ)) (Real.sqrt_nonneg Real.pi)
    (fun p hp ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _)
        (h1Weight_pos m _).le),
        show (p.1 j : ℝ) = ((Function.update p.1 j (p.1 j - 1) j : ℝ) + 1) by
          rw [Function.update_self, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hp), Nat.cast_one]
          ring]
      exact sqrt_pi_mul_div_h1Weight_le m _ j)

private def lowerShiftLp (m : ℕ) (γ : Type*) (j : Fin m) :
    H1Space m γ →L[ℂ] lp (fun _ : (Fin m → ℕ) × γ ↦ ℂ) 2 :=
  lpShift (fun p : (Fin m → ℕ) × γ ↦ (Function.update p.1 j (p.1 j + 1), p.2)) (fun _ ↦ True)
    (fun p₁ _ p₂ _ h ↦ ((update_sub_add_bij (γ := γ) j).2 p₁ trivial).2.symm.trans
      ((congrArg (fun q : (Fin m → ℕ) × γ ↦ (Function.update q.1 j (q.1 j - 1), q.2)) h).trans
        ((update_sub_add_bij (γ := γ) j).2 p₂ trivial).2))
    (fun p ↦ ((Real.sqrt (Real.pi * ((p.1 j : ℝ) + 1)) /
      h1Weight m (Function.update p.1 j (p.1 j + 1)) : ℝ) : ℂ)) (Real.sqrt_nonneg Real.pi)
    (fun p _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _)
        (h1Weight_pos m _).le),
        show ((p.1 j : ℝ) + 1) = (Function.update p.1 j (p.1 j + 1) j : ℝ) by simp]
      exact sqrt_pi_nat_div_h1Weight_le m _ j)

private theorem raiseShiftLp_h1BasisVec (m : ℕ) (γ : Type*) [DecidableEq γ]
    (j : Fin m) (α : Fin m → ℕ) (ε : γ) :
    raiseShiftLp m γ j (h1BasisVec m γ α ε) =
      (Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ) •
        lp.single 2 (Function.update α j (α j + 1), ε) (1 : ℂ) := by
  rw [h1BasisVec_def, map_smul, raiseShiftLp, lpShift_single_of_bij
    (fun p : (Fin m → ℕ) × γ ↦ (Function.update p.1 j (p.1 j + 1), p.2)) (fun _ ↦ True)
    (update_sub_add_bij j).1 (update_sub_add_bij j).2]
  have hback := congrArg Prod.fst ((update_sub_add_bij (γ := γ) j).2 (α, ε) trivial).2
  have hw : (h1Weight m α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h1Weight_pos m α).ne'
  simp only [↓reduceIte, Function.update_self, Nat.cast_add, Nat.cast_one, Complex.ofReal_div,
    smul_smul] at hback ⊢
  rw [hback]; congr 1; field_simp [hw]

private theorem lowerShiftLp_h1BasisVec (m : ℕ) (γ : Type*) [DecidableEq γ]
    (j : Fin m) (α : Fin m → ℕ) (ε : γ) :
    lowerShiftLp m γ j (h1BasisVec m γ α ε) =
      (Real.sqrt (Real.pi * (α j : ℝ)) : ℂ) •
        lp.single 2 (Function.update α j (α j - 1), ε) (1 : ℂ) := by
  rw [h1BasisVec_def, map_smul, lowerShiftLp, lpShift_single_of_bij
    (fun p : (Fin m → ℕ) × γ ↦ (Function.update p.1 j (p.1 j - 1), p.2)) (fun p ↦ p.1 j ≠ 0)
    (update_sub_add_bij j).2 (update_sub_add_bij j).1]
  by_cases hα0 : α j = 0
  · simp [hα0]
  · have hback := congrArg Prod.fst ((update_sub_add_bij (γ := γ) j).1 (α, ε) hα0).2
    have hcast : ((α j - 1 : ℕ) : ℝ) + 1 = (α j : ℝ) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hα0), Nat.cast_one]; ring
    have hw : (h1Weight m α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h1Weight_pos m α).ne'
    simp only [hα0, ne_eq, not_false_eq_true, ↓reduceIte, Function.update_self, hcast,
      Complex.ofReal_div, smul_smul] at hback ⊢
    rw [hback]; congr 1; field_simp [hw]

private theorem zakHermite_update_local (m : ℕ) (α : Fin m → ℕ) (j : Fin m) (k : ℕ)
    (v : Fin (2 * m) → ℝ) :
    zakHermite m (Function.update α j k) v =
      zakHermite1D k (v ⟨2 * j.1, by omega⟩) (v ⟨2 * j.1 + 1, by omega⟩) *
        ∏ i ∈ Finset.univ.erase j,
          zakHermite1D (α i) (v ⟨2 * i.1, by omega⟩) (v ⟨2 * i.1 + 1, by omega⟩) := by
  rw [zakHermite_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

private theorem liftSection_thetaCovDeriv_constVecField (m : ℕ) {γ : Type*} [Fintype γ]
    [DecidableEq γ] (a : Fin (2 * m)) (α : Fin m → ℕ) (ε : γ) (v : Fin (2 * m) → ℝ) :
    liftSection (thetaCovDeriv (constVecField (2 * m) a)
        (contMDiff_constVecField (2 * m) a) (zakHermiteSection m α ε)) v =
      (deriv (fun t : ℝ ↦ zakHermite m α (v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))) 0 +
        thetaConnForm m v (Pi.single (M := fun _ ↦ ℝ) a 1) * zakHermite m α v) •
        EuclideanSpace.single ε (1 : ℂ) := by
  rw [liftSection_thetaCovDeriv, thetaCovDerivLift_apply,
    show liftSection (zakHermiteSection m α ε) =
      fun u ↦ zakHermite m α u • EuclideanSpace.single ε (1 : ℂ)
      from funext (liftSection_zakHermiteSection m α ε), constVecField_apply]
  have hfd : fderiv ℝ (fun u ↦ zakHermite m α u • EuclideanSpace.single ε (1 : ℂ)) v
        (Pi.single (M := fun _ ↦ ℝ) a 1) =
      fderiv ℝ (zakHermite m α) v (Pi.single (M := fun _ ↦ ℝ) a 1) •
        EuclideanSpace.single ε (1 : ℂ) := by
    rw [(((contDiff_zakHermite m α).differentiable (by simp) v).hasFDerivAt.smul_const
      (EuclideanSpace.single ε (1 : ℂ))).fderiv]; rfl
  have hdir : fderiv ℝ (zakHermite m α) v (Pi.single (M := fun _ ↦ ℝ) a 1) =
      deriv (fun t : ℝ ↦ zakHermite m α (v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))) 0 := by
    have h1 : HasFDerivAt (zakHermite m α) (fderiv ℝ (zakHermite m α) v)
        (v + (0 : ℝ) • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)) := by
      simpa using ((contDiff_zakHermite m α).differentiable (by simp) v).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))
        (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))).const_add v
    exact (h1.comp_hasDerivAt (0 : ℝ) h2).deriv.symm
  change fderiv ℝ (fun u ↦ zakHermite m α u • EuclideanSpace.single ε (1 : ℂ)) v _ +
    thetaConnForm m v _ • (zakHermite m α v • EuclideanSpace.single ε (1 : ℂ)) = _
  rw [hfd, hdir, ← mul_smul, ← add_smul]

private theorem deriv_zakHermite_coord (m : ℕ) (α : Fin m → ℕ) (v : Fin (2 * m) → ℝ) (j : Fin m) :
    let P : ℂ := ∏ i ∈ Finset.univ.erase j,
      zakHermite1D (α i) (v ⟨2 * i.1, by omega⟩) (v ⟨2 * i.1 + 1, by omega⟩)
    deriv (fun t : ℝ ↦ zakHermite m α
        (v + t • Pi.single (M := fun _ ↦ ℝ) ⟨2 * j.1, by omega⟩ (1 : ℝ))) 0 =
      deriv (fun u ↦ zakHermite1D (α j) u (v ⟨2 * j.1 + 1, by omega⟩)) (v ⟨2 * j.1, by omega⟩) * P ∧
    deriv (fun t : ℝ ↦ zakHermite m α
        (v + t • Pi.single (M := fun _ ↦ ℝ) ⟨2 * j.1 + 1, by omega⟩ (1 : ℝ))) 0 =
      deriv (fun u ↦ zakHermite1D (α j) (v ⟨2 * j.1, by omega⟩) u)
        (v ⟨2 * j.1 + 1, by omega⟩) * P := by
  intro P; let ae : Fin (2 * m) := ⟨2 * j.1, by omega⟩
  let ao : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
  have hprod : ∀ a : Fin (2 * m), (a = ae ∨ a = ao) → ∀ t : ℝ,
      ∏ i ∈ Finset.univ.erase j,
        zakHermite1D (α i) ((v + t • Pi.single (M := fun _ ↦ ℝ) a 1) ⟨2 * i.1, by omega⟩)
          ((v + t • Pi.single (M := fun _ ↦ ℝ) a 1) ⟨2 * i.1 + 1, by omega⟩) = P := fun a ha t ↦
    Finset.prod_congr rfl fun i hi ↦ by
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hne1 : (⟨2 * i.1, by omega⟩ : Fin (2 * m)) ≠ a := fun h ↦ hij (Fin.ext <| by
        have hv := congrArg Fin.val h; rcases ha with rfl | rfl <;> dsimp [ae, ao] at hv <;> omega)
      have hne2 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)) ≠ a := fun h ↦ hij (Fin.ext <| by
        have hv := congrArg Fin.val h; rcases ha with rfl | rfl <;> dsimp [ae, ao] at hv <;> omega)
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
  have hshift : ∀ (f : ℝ → ℂ) (x₀ : ℝ), DifferentiableAt ℝ f x₀ →
      deriv (fun t : ℝ ↦ f (x₀ + t) * P) 0 = deriv f x₀ * P := fun f x₀ hf ↦ by
    have h1 : HasDerivAt f (deriv f x₀) (x₀ + 0) := by rw [add_zero]; exact hf.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ x₀ + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add x₀
    simpa using ((h1.scomp (0 : ℝ) h2).mul_const P).deriv
  have hne : ao ≠ ae := fun h ↦ by have := congrArg Fin.val h; dsimp [ae, ao] at this; omega
  constructor
  · rw [show (fun t : ℝ ↦ zakHermite m α (v + t • Pi.single (M := fun _ ↦ ℝ) ae 1)) =
      fun t : ℝ ↦ zakHermite1D (α j) (v ae + t) (v ao) * P from funext fun t ↦ by
        rw [zakHermite_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          hprod ae (Or.inl rfl) t]
        exact congrArg (· * P) (congr_arg₂ (zakHermite1D (α j)) (by simp [ae])
          (by change (v + t • Pi.single (M := fun _ ↦ ℝ) ae 1) ao = v ao
              simp [Pi.single_eq_of_ne hne]))]
    exact hshift _ (v ae) (((contDiff_zakHermite1D (α j)).comp
      (contDiff_id.prodMk (contDiff_const (c := v ao)))).differentiable (by simp) (v ae))
  · rw [show (fun t : ℝ ↦ zakHermite m α (v + t • Pi.single (M := fun _ ↦ ℝ) ao 1)) =
      fun t : ℝ ↦ zakHermite1D (α j) (v ae) (v ao + t) * P from funext fun t ↦ by
        rw [zakHermite_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          hprod ao (Or.inr rfl) t]
        exact congrArg (· * P) (congr_arg₂ (zakHermite1D (α j))
          (by change (v + t • Pi.single (M := fun _ ↦ ℝ) ao 1) ae = v ae
              simp [Pi.single_eq_of_ne hne.symm]) (by simp [ao]))]
    exact hshift _ (v ao) (((contDiff_zakHermite1D (α j)).comp
      ((contDiff_const (c := v ae)).prodMk contDiff_id)).differentiable (by simp) (v ao))

private theorem thetaCovDeriv_constVecField_zakHermite_even (m : ℕ) {γ : Type*} [Fintype γ]
    [DecidableEq γ] (α : Fin m → ℕ) (ε : γ) (j : Fin m) :
    sectionToL2 m (thetaCovDeriv (constVecField (2 * m) ⟨2 * j.1, by omega⟩)
        (contMDiff_constVecField (2 * m) ⟨2 * j.1, by omega⟩) (zakHermiteSection m α ε)) =
      (Complex.I * (Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ)) •
          sectionToL2 m (zakHermiteSection m (Function.update α j (α j + 1)) ε) +
        (Complex.I * (Real.sqrt (Real.pi * (α j : ℝ)) : ℂ)) •
          sectionToL2 m (zakHermiteSection m (Function.update α j (α j - 1)) ε) := by
  refine sectionToL2_eq_add_smul _ _ _ _ _ fun v ↦ ?_
  let a : Fin (2 * m) := ⟨2 * j.1, by omega⟩
  have hconn : thetaConnForm m v (Pi.single (M := fun _ ↦ ℝ) a 1) =
      2 * Real.pi * Complex.I * (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) := by
    rw [thetaConnForm_apply, Finset.sum_eq_single j (fun i _ hij ↦ by
      simp [Pi.single_eq_of_ne (show (⟨2 * i.1, by omega⟩ : Fin (2 * m)) ≠ a from fun h ↦
        hij (Fin.ext (by have := congrArg Fin.val h; dsimp [a] at this; omega)))])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp [a]
  rw [liftSection_thetaCovDeriv_constVecField]
  simp only [liftSection_zakHermiteSection, smul_smul, ← add_smul]; congr 1
  rw [(deriv_zakHermite_coord m α v j).1, hconn, zakHermite_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), zakHermite_update_local,
    zakHermite_update_local]
  linear_combination (∏ i ∈ Finset.univ.erase j,
    zakHermite1D (α i) (v ⟨2 * i.1, by omega⟩) (v ⟨2 * i.1 + 1, by omega⟩)) *
    deriv_fst_add_zakHermite1D (α j) (v a) (v ⟨2 * j.1 + 1, by omega⟩)

private theorem thetaCovDeriv_constVecField_zakHermite_odd (m : ℕ) {γ : Type*} [Fintype γ]
    [DecidableEq γ] (α : Fin m → ℕ) (ε : γ) (j : Fin m) :
    sectionToL2 m (thetaCovDeriv (constVecField (2 * m) ⟨2 * j.1 + 1, by omega⟩)
        (contMDiff_constVecField (2 * m) ⟨2 * j.1 + 1, by omega⟩) (zakHermiteSection m α ε)) =
      (Real.sqrt (Real.pi * (α j : ℝ)) : ℂ) •
          sectionToL2 m (zakHermiteSection m (Function.update α j (α j - 1)) ε) -
        (Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ) •
          sectionToL2 m (zakHermiteSection m (Function.update α j (α j + 1)) ε) := by
  rw [sub_eq_add_neg, ← neg_smul]
  refine sectionToL2_eq_add_smul _ _ _ _ _ fun v ↦ ?_
  let a : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
  have hconn : thetaConnForm m v (Pi.single (M := fun _ ↦ ℝ) a 1) = 0 := by
    rw [thetaConnForm_apply, Finset.sum_eq_zero, mul_zero]; intro i _
    simp [Pi.single_eq_of_ne (show (⟨2 * i.1, by omega⟩ : Fin (2 * m)) ≠ a from fun h ↦ by
      have := congrArg Fin.val h; dsimp [a] at this; omega)]
  rw [liftSection_thetaCovDeriv_constVecField]
  simp only [liftSection_zakHermiteSection, smul_smul, ← add_smul]; congr 1
  rw [(deriv_zakHermite_coord m α v j).2, hconn, zero_mul, add_zero, zakHermite_update_local,
    zakHermite_update_local, deriv_snd_zakHermite1D]; ring

private def covDerivLp (m : ℕ) (γ : Type*) (b : Fin (2 * m)) :
    H1Space m γ →L[ℂ] lp (fun _ : (Fin m → ℕ) × γ ↦ ℂ) 2 :=
  let j : Fin m := ⟨b.1 / 2, by omega⟩
  if b.1 % 2 = 0 then Complex.I • (raiseShiftLp m γ j + lowerShiftLp m γ j)
  else lowerShiftLp m γ j - raiseShiftLp m γ j

/-- Bounded coordinate covariant derivative `∇_{∂_b} : H¹ → L²` on `H1Space m γ`. -/
def covDerivH1 (m : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ] (b : Fin (2 * m)) :
    H1Space m γ →L[ℂ] L2Cube m γ :=
  (zakHermiteBasis m γ).repr.symm.toLinearIsometry.toContinuousLinearMap.comp (covDerivLp m γ b)

@[simp] theorem covDerivH1_h1BasisVec (m : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ]
    (b : Fin (2 * m)) (α : Fin m → ℕ) (ε : γ) :
    covDerivH1 m γ b (h1BasisVec m γ α ε) =
      sectionToL2 m (thetaCovDeriv (constVecField (2 * m) b)
        (contMDiff_constVecField (2 * m) b) (zakHermiteSection m α ε)) := by
  let j : Fin m := ⟨b.1 / 2, by omega⟩
  change (zakHermiteBasis m γ).repr.symm (covDerivLp m γ b (h1BasisVec m γ α ε)) = _
  rcases Nat.even_or_odd b.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show b = ⟨2 * j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega)]
    have hj' : (⟨(2 * j.1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    simp only [covDerivLp, Nat.mul_mod_right, ↓reduceIte, hj', smul_apply, add_apply,
      raiseShiftLp_h1BasisVec, lowerShiftLp_h1BasisVec, smul_add, smul_smul, map_add, map_smul,
      HilbertBasis.repr_symm_single, zakHermiteBasis_apply,
      thetaCovDeriv_constVecField_zakHermite_even]
  · rw [show b = ⟨2 * j.1 + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega)]
    have hj' : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    have hmod' : (2 * j.1 + 1) % 2 ≠ 0 := by omega
    simp only [covDerivLp, hmod', ↓reduceIte, hj', sub_apply, raiseShiftLp_h1BasisVec,
      lowerShiftLp_h1BasisVec, map_sub, map_smul, HilbertBasis.repr_symm_single,
      zakHermiteBasis_apply, thetaCovDeriv_constVecField_zakHermite_odd]

private theorem norm_raiseShiftLp_sq (m : ℕ) (γ : Type*) (j : Fin m)
    (u : H1Space m γ) :
    ‖raiseShiftLp m γ j u‖ ^ 2 =
      ∑' p : (Fin m → ℕ) × γ, Real.pi * ((p.1 j : ℝ) + 1) / h1Weight m p.1 ^ 2 * ‖u p‖ ^ 2 := by
  rw [raiseShiftLp, lpShift_norm_sq_of_bij
    (fun p : (Fin m → ℕ) × γ ↦ (Function.update p.1 j (p.1 j + 1), p.2)) (fun _ ↦ True)
    (update_sub_add_bij j).1 (update_sub_add_bij j).2]
  refine tsum_congr fun ⟨α, ε⟩ ↦ ?_
  have hback := congrArg Prod.fst ((update_sub_add_bij (γ := γ) j).2 (α, ε) trivial).2
  simp only [↓reduceIte, Function.update_self, Nat.cast_add, Nat.cast_one, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (h1Weight_pos m _).le), div_pow,
    Real.sq_sqrt (by positivity : 0 ≤ Real.pi * ((α j : ℝ) + 1))] at hback ⊢
  rw [hback]

private theorem norm_lowerShiftLp_sq (m : ℕ) (γ : Type*) (j : Fin m)
    (u : H1Space m γ) :
    ‖lowerShiftLp m γ j u‖ ^ 2 =
      ∑' p : (Fin m → ℕ) × γ, Real.pi * (p.1 j : ℝ) / h1Weight m p.1 ^ 2 * ‖u p‖ ^ 2 := by
  rw [lowerShiftLp, lpShift_norm_sq_of_bij
    (fun p : (Fin m → ℕ) × γ ↦ (Function.update p.1 j (p.1 j - 1), p.2)) (fun p ↦ p.1 j ≠ 0)
    (update_sub_add_bij j).2 (update_sub_add_bij j).1]
  refine tsum_congr fun ⟨α, ε⟩ ↦ ?_
  by_cases hα0 : α j = 0
  · simp [hα0]
  · have hback := congrArg Prod.fst ((update_sub_add_bij (γ := γ) j).1 (α, ε) hα0).2
    have hcast : ((α j - 1 : ℕ) : ℝ) + 1 = (α j : ℝ) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hα0), Nat.cast_one]; ring
    simp only [hα0, ne_eq, not_false_eq_true, ↓reduceIte, Function.update_self, hcast,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _)
        (h1Weight_pos m _).le), div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi * (α j : ℝ))] at hback ⊢
    rw [hback]

theorem norm_sq_le_h1ToL2_add_sum_covDerivH1 (m : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ]
    (u : H1Space m γ) :
    ‖u‖ ^ 2 ≤ ‖h1ToL2 m γ u‖ ^ 2 + ∑ b : Fin (2 * m), ‖covDerivH1 m γ b u‖ ^ 2 := by
  have hl2 : ‖h1ToL2 m γ u‖ ^ 2 =
      ∑' p : (Fin m → ℕ) × γ, (1 : ℝ) / h1Weight m p.1 ^ 2 * ‖u p‖ ^ 2 := by
    rw [show ‖h1ToL2 m γ u‖ = ‖diagWeightInv m γ u‖ from (zakHermiteBasis m γ).repr.symm.norm_map _,
      lp2_norm_sq]
    exact tsum_congr fun p ↦ by
      rw [diagWeightInv_apply, norm_mul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (h1Weight_pos m p.1).le, inv_pow, one_div]
  have hle_pi : ∀ (j : Fin m) (p : (Fin m → ℕ) × γ),
      Real.pi * ((p.1 j : ℝ) + 1) / h1Weight m p.1 ^ 2 ≤ Real.pi := fun j p ↦ by
    have h := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (h1Weight_pos m p.1).le)
      (sqrt_pi_mul_div_h1Weight_le m p.1 j) 2
    rwa [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt Real.pi_pos.le] at h
  have hsr : ∀ j : Fin m, Summable (fun p : (Fin m → ℕ) × γ ↦
      Real.pi * ((p.1 j : ℝ) + 1) / h1Weight m p.1 ^ 2 * ‖u p‖ ^ 2) := fun j ↦
    lp2_summable_mul_sq u _ Real.pi (fun _ ↦ by positivity) (hle_pi j)
  have hsl : ∀ j : Fin m, Summable (fun p : (Fin m → ℕ) × γ ↦
      Real.pi * (p.1 j : ℝ) / h1Weight m p.1 ^ 2 * ‖u p‖ ^ 2) := fun j ↦
    lp2_summable_mul_sq u _ Real.pi (fun _ ↦ by positivity) fun p ↦
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
        (sq_nonneg _)).trans (hle_pi j p)
  have hsum_j : ∀ j : Fin m, Summable (fun p : (Fin m → ℕ) × γ ↦
      2 * Real.pi * (2 * (p.1 j : ℝ) + 1) / h1Weight m p.1 ^ 2 * ‖u p‖ ^ 2) := fun j ↦
    (((hsr j).add (hsl j)).mul_left 2).congr fun _ ↦ by ring
  have hpair : ∀ j : Fin m, ‖covDerivH1 m γ ⟨2 * j.1, by omega⟩ u‖ ^ 2 +
      ‖covDerivH1 m γ ⟨2 * j.1 + 1, by omega⟩ u‖ ^ 2 = ∑' p : (Fin m → ℕ) × γ,
      2 * Real.pi * (2 * (p.1 j : ℝ) + 1) / h1Weight m p.1 ^ 2 * ‖u p‖ ^ 2 := fun j ↦ by
    have hj1 : (⟨(2 * j.1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    have hj2 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    have hmod2 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
    rw [show ‖covDerivH1 m γ ⟨2 * j.1, by omega⟩ u‖ = ‖covDerivLp m γ ⟨2 * j.1, by omega⟩ u‖
        from (zakHermiteBasis m γ).repr.symm.norm_map _,
      show ‖covDerivH1 m γ ⟨2 * j.1 + 1, by omega⟩ u‖ = ‖covDerivLp m γ ⟨2 * j.1 + 1, by omega⟩ u‖
        from (zakHermiteBasis m γ).repr.symm.norm_map _]
    simp only [covDerivLp, Nat.mul_mod_right, hmod2, ↓reduceIte, hj1, hj2, smul_apply, add_apply,
      sub_apply, norm_smul, Complex.norm_I, one_mul]
    rw [add_comm (raiseShiftLp m γ j u)]
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (lowerShiftLp m γ j u) (raiseShiftLp m γ j u)
    rw [show ‖lowerShiftLp m γ j u + raiseShiftLp m γ j u‖ ^ 2 +
        ‖lowerShiftLp m γ j u - raiseShiftLp m γ j u‖ ^ 2 =
        2 * (‖raiseShiftLp m γ j u‖ ^ 2 + ‖lowerShiftLp m γ j u‖ ^ 2) by linarith,
      norm_raiseShiftLp_sq, norm_lowerShiftLp_sq, ← (hsr j).tsum_add (hsl j), ← tsum_mul_left]
    exact tsum_congr fun p ↦ by ring
  have hsl2 := lp2_summable_mul_sq u (fun p : (Fin m → ℕ) × γ ↦ (1 : ℝ) / h1Weight m p.1 ^ 2) 1
    (fun _ ↦ by positivity) fun p ↦
      (div_le_one (sq_pos_of_pos (h1Weight_pos m p.1))).mpr (by nlinarith [one_le_h1Weight m p.1])
  rw [lp2_norm_sq, hl2, sum_fin_two_mul]; simp_rw [hpair]
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hsum_j j),
    ← hsl2.tsum_add (summable_sum fun j _ ↦ hsum_j j)]
  refine (lp2_summable_sq u).tsum_le_tsum (fun p ↦ ?_)
    (hsl2.add (summable_sum fun j _ ↦ hsum_j j))
  have hcoeff : h1Weight m p.1 ^ 2 ≤ 1 + ∑ j : Fin m, 2 * Real.pi * (2 * (p.1 j : ℝ) + 1) := by
    rw [h1Weight_sq]; gcongr with j _
    nlinarith [Real.two_le_pi, Nat.cast_nonneg (α := ℝ) (p.1 j)]
  rw [← Finset.sum_mul, ← Finset.sum_div, ← add_mul, ← add_div]
  simpa using mul_le_mul_of_nonneg_right
    ((one_le_div (sq_pos_of_pos (h1Weight_pos m p.1))).mpr hcoeff) (sq_nonneg ‖u p‖)

/-! ### Section 4: Pointwise continuous bundle-endomorphism multipliers on `L2Cube` -/

section L2Mul
variable {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]

section Single
variable (A : UnitAddTorus (Fin (2 * m)) → (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β))
  (hA : Continuous A)
include hA

private theorem torus_sup_norm_bound :
    0 ≤ sSup (Set.range fun x ↦ ‖A x‖) ∧ ∀ x, ‖A x‖ ≤ sSup (Set.range fun x ↦ ‖A x‖) := by
  have hle : ∀ x, ‖A x‖ ≤ sSup (Set.range fun x ↦ ‖A x‖) := fun x ↦
    le_csSup (isCompact_range (continuous_norm.comp hA)).bddAbove ⟨x, rfl⟩
  exact ⟨le_trans (norm_nonneg (A 0)) (hle 0), hle⟩

private theorem memLp_mulContEnd (f : L2Cube m α) :
    MemLp (fun v ↦ A (ofPi (2 * m) v) ((f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ α) v))
      2 (volume.restrict (unitCube (2 * m))) :=
  ((Lp.memLp f).norm.const_mul _).mono'
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := EuclideanSpace ℂ α)
      (F := EuclideanSpace ℂ β)).continuous.comp_aestronglyMeasurable
      (((hA.comp (contMDiff_ofPi (2 * m)).continuous).aestronglyMeasurable).prodMk
        (Lp.aestronglyMeasurable f)))
    (Eventually.of_forall fun _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((torus_sup_norm_bound A hA).2 _) (norm_nonneg _)))

private theorem norm_toLp_mulContEnd_le {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖A x‖ ≤ C)
    (f : L2Cube m α) :
    ‖(memLp_mulContEnd A hA f).toLp
        (fun v ↦ A (ofPi (2 * m) v) ((f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ α) v))‖ ≤
      C * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have hmono : eLpNorm
      (fun v ↦ A (ofPi (2 * m) v) ((f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ α) v))
      2 (volume.restrict (unitCube (2 * m))) ≤
      eLpNorm (C • (f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ α))
      2 (volume.restrict (unitCube (2 * m))) :=
    eLpNorm_mono_ae (memLp_mulContEnd A hA f).aestronglyMeasurable (Eventually.of_forall fun _ ↦
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)).trans_eq
          (by rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]))
  calc (eLpNorm _ 2 _).toReal
      ≤ (eLpNorm (C • (f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ α)) 2 _).toReal :=
        ENNReal.toReal_mono ((Lp.memLp f).const_smul C).eLpNorm_ne_top hmono
    _ = C * (eLpNorm (f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ α) 2 _).toReal := by
        rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg hC]

/-- Pointwise multiplication on `L2Cube m α` by a continuous family of bundle endomorphisms. -/
def l2MulContEnd : L2Cube m α →L[ℂ] L2Cube m β :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mulContEnd A hA f).toLp
        (fun v ↦ A (ofPi (2 * m) v) ((f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ α) v))
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_mulContEnd A hA (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulContEnd A hA f).toLp _) ((memLp_mulContEnd A hA g).toLp _),
          (memLp_mulContEnd A hA f).coeFn_toLp, (memLp_mulContEnd A hA g).coeFn_toLp,
          Lp.coeFn_add f g] with v hfg hadd hf hg hfg'
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg', Pi.add_apply, map_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_mulContEnd A hA (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulContEnd A hA f).toLp _),
          (memLp_mulContEnd A hA f).coeFn_toLp, Lp.coeFn_smul c f] with v hcf hsm hf hcf'
        rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, hf, hcf', Pi.smul_apply, map_smul] }
    (sSup (Set.range fun x ↦ ‖A x‖))
    (norm_toLp_mulContEnd_le A hA (torus_sup_norm_bound A hA).1 (torus_sup_norm_bound A hA).2)

theorem l2MulContEnd_ae (f : L2Cube m α) :
    (l2MulContEnd A hA f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ β) =ᵐ[
      volume.restrict (unitCube (2 * m))]
      fun v ↦ A (ofPi (2 * m) v) ((f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ α) v) :=
  (memLp_mulContEnd A hA f).coeFn_toLp

theorem l2MulContEnd_sectionToL2_ae
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    (l2MulContEnd A hA (sectionToL2 m s) : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ β) =ᵐ[
      volume.restrict (unitCube (2 * m))]
      fun v ↦ A (ofPi (2 * m) v) (liftSection s v) := by
  filter_upwards [l2MulContEnd_ae A hA (sectionToL2 m s), sectionToL2_ae m s] with v h1 h2
  rw [h1, h2]

theorem norm_l2MulContEnd_le_of_bound {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖A x‖ ≤ C) :
    ‖l2MulContEnd A hA‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_toLp_mulContEnd_le A hA hC hbound)

theorem norm_l2MulContEnd_le : ‖l2MulContEnd A hA‖ ≤ sSup (Set.range fun x ↦ ‖A x‖) :=
  norm_l2MulContEnd_le_of_bound A hA (torus_sup_norm_bound A hA).1 (torus_sup_norm_bound A hA).2

end Single

theorem l2MulContEnd_sub
    (A B : UnitAddTorus (Fin (2 * m)) → (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β))
    (hA : Continuous A) (hB : Continuous B) :
    l2MulContEnd A hA - l2MulContEnd B hB = l2MulContEnd (fun x ↦ A x - B x) (hA.sub hB) := by
  ext1 f; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (l2MulContEnd A hA f) (l2MulContEnd B hB f),
    l2MulContEnd_ae A hA f, l2MulContEnd_ae B hB f,
    l2MulContEnd_ae (fun x ↦ A x - B x) (hA.sub hB) f] with v hsub h1 h2 h3
  rw [sub_apply, hsub, Pi.sub_apply, h1, h2, h3, sub_apply]

theorem norm_l2MulContEnd_sub_le
    (A B : UnitAddTorus (Fin (2 * m)) → (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β))
    (hA : Continuous A) (hB : Continuous B) :
    ‖l2MulContEnd A hA - l2MulContEnd B hB‖ ≤ sSup (Set.range fun x ↦ ‖A x - B x‖) := by
  rw [l2MulContEnd_sub]; exact norm_l2MulContEnd_le (fun x ↦ A x - B x) (hA.sub hB)

@[simp] theorem l2MulContEnd_const (L : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    l2MulContEnd (fun _ ↦ L) continuous_const (sectionToL2 m s) =
      sectionToL2 m (mapSectionCLM L s) := by
  refine Lp.ext ?_
  filter_upwards [l2MulContEnd_sectionToL2_ae (fun _ ↦ L) continuous_const s,
    sectionToL2_ae m (mapSectionCLM L s)] with v h1 h2
  rw [h1, h2, liftSection_mapSectionCLM]

end L2Mul

/-! ### Section 5: Flat chiral twisted Dirac operator and Fredholm index = `1` -/

/-- Flat chiral twisted Dirac operator `D_0^+ = ∑_a c_a^+ ∇_{∂_a} : H¹(S^+ ⊗ E) → L²(S^- ⊗ E)`. -/
def flatDiracPosH1 (m : ℕ) : H1Space m (ParityPos m) →L[ℂ] L2Cube m (ParityNeg m) :=
  ∑ a : Fin (2 * m),
    (l2MulContEnd (fun _ ↦ cliffPosMat m a) continuous_const).comp (covDerivH1 m (ParityPos m) a)

theorem flatDiracPosH1_def (m : ℕ) :
    flatDiracPosH1 m = ∑ a : Fin (2 * m),
      (l2MulContEnd (fun _ ↦ cliffPosMat m a) continuous_const).comp
        (covDerivH1 m (ParityPos m) a) := (rfl)

@[simp] theorem flatDiracPosH1_h1BasisVec (m : ℕ) (α : Fin m → ℕ) (ε : ParityPos m) :
    flatDiracPosH1 m (h1BasisVec m (ParityPos m) α ε) =
      ∑ a : Fin (2 * m), sectionToL2 m (mapSectionCLM (cliffPosMat m a)
        (thetaCovDeriv (constVecField (2 * m) a) (contMDiff_constVecField (2 * m) a)
          (zakHermiteSection m α ε))) := by
  rw [flatDiracPosH1_def, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [ContinuousLinearMap.comp_apply, covDerivH1_h1BasisVec, l2MulContEnd_const]

private theorem flipBitNegToPos_flipBitPosToNeg {m : ℕ} (j : Fin m) (ε : ParityPos m) :
    flipBitNegToPos j (flipBitPosToNeg j ε) = ε :=
  Subtype.ext (by rw [coe_flipBitNegToPos, coe_flipBitPosToNeg, flipBit_flipBit])

private theorem flipBitPosToNeg_flipBitNegToPos {m : ℕ} (j : Fin m) (δ : ParityNeg m) :
    flipBitPosToNeg j (flipBitNegToPos j δ) = δ :=
  Subtype.ext (by rw [coe_flipBitPosToNeg, coe_flipBitNegToPos, flipBit_flipBit])

private def diracShiftCoord {m : ℕ} (α : Fin m → ℕ) (ε : Fin m → Bool) (j : Fin m) : Fin m → ℕ :=
  Function.update α j (if ε j then α j - 1 else α j + 1)

private def diracShiftCoeff {m : ℕ} (α : Fin m → ℕ) (ε : Fin m → Bool) (j : Fin m) : ℝ :=
  -2 * (koszulPrefixSign j ε : ℝ) * Real.sqrt (Real.pi * ((α j : ℝ) + if ε j then 0 else 1))

private abbrev diracValid {m : ℕ} (j : Fin m) (α : Fin m → ℕ) (ε : Fin m → Bool) : Prop :=
  ¬ (ε j = true ∧ α j = 0)

private theorem abs_koszulPrefixSign {m : ℕ} (j : Fin m) (ε : Fin m → Bool) :
    |(koszulPrefixSign j ε : ℝ)| = 1 := by
  have hsq : (koszulPrefixSign j ε : ℝ) ^ 2 = 1 := by
    rw [sq]; exact_mod_cast koszulPrefixSign_mul_self j ε
  nlinarith [sq_abs (koszulPrefixSign j ε : ℝ), abs_nonneg (koszulPrefixSign j ε : ℝ)]

private theorem diracShiftCoeff_sq {m : ℕ} (α : Fin m → ℕ) (ε : Fin m → Bool) (j : Fin m) :
    diracShiftCoeff α ε j ^ 2 = 4 * Real.pi * ((α j : ℝ) + if ε j then 0 else 1) := by
  rw [diracShiftCoeff, mul_pow, mul_pow, Real.sq_sqrt (by split_ifs <;> positivity),
    show (koszulPrefixSign j ε : ℝ) ^ 2 =
      1 by rw [sq]; exact_mod_cast koszulPrefixSign_mul_self j ε]
  ring

private theorem diracValid_shift_self {m : ℕ} (α : Fin m → ℕ) (ε : Fin m → Bool) (j : Fin m) :
    diracValid j (diracShiftCoord α ε j) (flipBit j ε) := by
  simp only [diracValid, flipBit_same, diracShiftCoord, Function.update_self]; cases ε j <;> simp

private theorem diracValid_shift_ne {m : ℕ} (α : Fin m → ℕ) (ε : Fin m → Bool) {j k : Fin m}
    (hjk : j ≠ k) : diracValid j (diracShiftCoord α ε k) (flipBit k ε) ↔ diracValid j α ε := by
  simp [diracValid, diracShiftCoord, Function.update_of_ne hjk, flipBit_of_ne ε hjk]

private theorem diracShiftCoord_invol {m : ℕ} (α : Fin m → ℕ) (ε : Fin m → Bool) (j : Fin m)
    (h : diracValid j α ε) : diracShiftCoord (diracShiftCoord α ε j) (flipBit j ε) j = α := by
  ext i
  by_cases hi : i = j
  · subst hi; simp only [diracShiftCoord, Function.update_self, flipBit_same]
    cases hε : ε i
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have : α i ≠ 0 := fun h0 ↦ h ⟨hε, h0⟩; omega
  · simp [diracShiftCoord, Function.update_of_ne hi]

private theorem diracShiftCoeff_invol {m : ℕ} (α : Fin m → ℕ) (ε : Fin m → Bool) (j : Fin m)
    (h : diracValid j α ε) :
    diracShiftCoeff (diracShiftCoord α ε j) (flipBit j ε) j = diracShiftCoeff α ε j := by
  simp only [diracShiftCoeff, koszulPrefixSign_flipBit_of_le le_rfl, diracShiftCoord,
    Function.update_self, flipBit_same]
  congr 2; cases hε : ε j
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ h ⟨hε, h0⟩), Nat.cast_one]; ring

private theorem diracShiftCoord_comm {m : ℕ} (α : Fin m → ℕ) (ε : Fin m → Bool) {j k : Fin m}
    (hjk : j ≠ k) :
    diracShiftCoord (diracShiftCoord α ε j) (flipBit j ε) k =
      diracShiftCoord (diracShiftCoord α ε k) (flipBit k ε) j := by
  ext i; simp only [diracShiftCoord, flipBit_of_ne ε hjk.symm, flipBit_of_ne ε hjk]
  by_cases hik : i = k
  · subst hik; simp [Function.update_self, Function.update_of_ne hjk.symm]
  · by_cases hij : i = j
    · subst hij; simp [Function.update_self, Function.update_of_ne hjk]
    · simp [Function.update_of_ne hik, Function.update_of_ne hij]

private theorem diracShiftCoeff_anticomm {m : ℕ} (α : Fin m → ℕ) (ε : Fin m → Bool)
    {j k : Fin m} (hjk : j ≠ k) :
    diracShiftCoeff α ε j * diracShiftCoeff (diracShiftCoord α ε j) (flipBit j ε) k +
      diracShiftCoeff α ε k * diracShiftCoeff (diracShiftCoord α ε k) (flipBit k ε) j = 0 := by
  simp only [diracShiftCoeff, diracShiftCoord, Function.update_of_ne hjk.symm,
    Function.update_of_ne hjk, flipBit_of_ne ε hjk.symm, flipBit_of_ne ε hjk]
  have hkos : (koszulPrefixSign j ε : ℝ) * (koszulPrefixSign k (flipBit j ε) : ℝ) +
      (koszulPrefixSign k ε : ℝ) * (koszulPrefixSign j (flipBit k ε) : ℝ) = 0 := by
    exact_mod_cast koszulPrefixSign_anticomm hjk ε
  linear_combination 4 * Real.sqrt (Real.pi * ((α j : ℝ) + if ε j then 0 else 1)) *
    Real.sqrt (Real.pi * ((α k : ℝ) + if ε k then 0 else 1)) * hkos

private theorem diracShiftCoeff_eq_zero_of_not_valid {m : ℕ} (α : Fin m → ℕ) (ε : Fin m → Bool)
    (j : Fin m) (h : ¬ diracValid j α ε) : diracShiftCoeff α ε j = 0 := by
  rw [diracValid, not_not] at h; simp [diracShiftCoeff, h.1, h.2]

private theorem diracStep_bij {m : ℕ} (j : Fin m) :
    (∀ q : (Fin m → ℕ) × ParityNeg m, diracValid j q.1 q.2.1 →
      diracValid j (diracShiftCoord q.1 q.2.1 j) (flipBitNegToPos j q.2).1 ∧
        (diracShiftCoord (diracShiftCoord q.1 q.2.1 j) (flipBitNegToPos j q.2).1 j,
          flipBitPosToNeg j (flipBitNegToPos j q.2)) = q) ∧
    (∀ p : (Fin m → ℕ) × ParityPos m, diracValid j p.1 p.2.1 →
      diracValid j (diracShiftCoord p.1 p.2.1 j) (flipBitPosToNeg j p.2).1 ∧
        (diracShiftCoord (diracShiftCoord p.1 p.2.1 j) (flipBitPosToNeg j p.2).1 j,
          flipBitNegToPos j (flipBitPosToNeg j p.2)) = p) :=
  ⟨fun ⟨β, δ⟩ h ↦ ⟨by rw [coe_flipBitNegToPos]; exact diracValid_shift_self β δ.1 j,
      Prod.ext (by rw [coe_flipBitNegToPos]; exact diracShiftCoord_invol β δ.1 j h)
        (flipBitPosToNeg_flipBitNegToPos j δ)⟩,
   fun ⟨α, ε⟩ h ↦ ⟨by rw [coe_flipBitPosToNeg]; exact diracValid_shift_self α ε.1 j,
      Prod.ext (by rw [coe_flipBitPosToNeg]; exact diracShiftCoord_invol α ε.1 j h)
        (flipBitNegToPos_flipBitPosToNeg j ε)⟩⟩

private theorem cliffPosMat_single (m : ℕ) (a : Fin (2 * m)) (ε : ParityPos m) :
    cliffPosMat m a (EuclideanSpace.single ε (1 : ℂ)) =
      (if a.1 % 2 = 0 then Complex.I * (koszulPrefixSign ⟨a.1 / 2, by omega⟩ ε.1 : ℂ)
      else -(koszulPrefixSign ⟨a.1 / 2, by omega⟩ ε.1 : ℂ) *
        (bitSign (ε.1 ⟨a.1 / 2, by omega⟩) : ℂ)) •
        EuclideanSpace.single (flipBitPosToNeg ⟨a.1 / 2, by omega⟩ ε) (1 : ℂ) := by
  ext δ; rw [cliffPosMat_apply]; simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  let j : Fin m := ⟨a.1 / 2, by omega⟩
  change _ * (if flipBitNegToPos j δ = ε then (1 : ℂ) else 0) =
    _ * (if δ = flipBitPosToNeg j ε then (1 : ℂ) else 0)
  by_cases hδ : δ = flipBitPosToNeg j ε
  · subst hδ; rw [flipBitNegToPos_flipBitPosToNeg, coe_flipBitPosToNeg]
    simp only [↓reduceIte, mul_one]
    change (if a.1 % 2 = 0 then Complex.I * (koszulPrefixSign j (flipBit j ε.1) : ℂ)
      else (koszulPrefixSign j (flipBit j ε.1) : ℂ) * (bitSign (flipBit j ε.1 j) : ℂ)) = _
    rw [koszulPrefixSign_flipBit_of_le le_rfl, flipBit_same, bitSign_not, Complex.ofReal_neg]
    split_ifs <;> ring
  · simp [hδ, show flipBitNegToPos j δ ≠ ε from fun h ↦ hδ <| by
      simpa [flipBitPosToNeg_flipBitNegToPos] using congrArg (flipBitPosToNeg j) h]

private theorem mapSectionCLM_cliffPosMat_zakHermite (m : ℕ) (a : Fin (2 * m))
    (α : Fin m → ℕ) (ε : ParityPos m) :
    sectionToL2 m (mapSectionCLM (cliffPosMat m a) (zakHermiteSection m α ε)) =
      (if a.1 % 2 = 0 then Complex.I * (koszulPrefixSign ⟨a.1 / 2, by omega⟩ ε.1 : ℂ)
      else -(koszulPrefixSign ⟨a.1 / 2, by omega⟩ ε.1 : ℂ) *
        (bitSign (ε.1 ⟨a.1 / 2, by omega⟩) : ℂ)) •
        sectionToL2 m (zakHermiteSection m α (flipBitPosToNeg ⟨a.1 / 2, by omega⟩ ε)) := by
  let c : ℂ := if a.1 % 2 = 0 then Complex.I * (koszulPrefixSign ⟨a.1 / 2, by omega⟩ ε.1 : ℂ)
    else -(koszulPrefixSign ⟨a.1 / 2, by omega⟩ ε.1 : ℂ) * (bitSign (ε.1 ⟨a.1 / 2, by omega⟩) : ℂ)
  let s := sectionToL2 m (zakHermiteSection m α (flipBitPosToNeg ⟨a.1 / 2, by omega⟩ ε))
  refine Lp.ext ?_
  filter_upwards [sectionToL2_ae m (mapSectionCLM (cliffPosMat m a) (zakHermiteSection m α ε)),
    Lp.coeFn_smul c s, sectionToL2_ae m (zakHermiteSection m α
      (flipBitPosToNeg ⟨a.1 / 2, by omega⟩ ε))] with v h1 hsm h2
  rw [h1, hsm, Pi.smul_apply, h2, liftSection_mapSectionCLM, liftSection_zakHermiteSection,
    liftSection_zakHermiteSection, map_smul, cliffPosMat_single, smul_comm]

private theorem flatDiracPosH1_h1BasisVec_paired (m : ℕ) (α : Fin m → ℕ) (ε : ParityPos m) :
    flatDiracPosH1 m (h1BasisVec m (ParityPos m) α ε) =
      ∑ j : Fin m, (diracShiftCoeff α ε.1 j : ℂ) •
        sectionToL2 m (zakHermiteSection m (diracShiftCoord α ε.1 j) (flipBitPosToNeg j ε)) := by
  rw [flatDiracPosH1_def, FunLike.coe_sum, Finset.sum_apply, sum_fin_two_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, covDerivH1_h1BasisVec,
    thetaCovDeriv_constVecField_zakHermite_even, thetaCovDeriv_constVecField_zakHermite_odd,
    map_add, map_sub, map_smul, l2MulContEnd_const, mapSectionCLM_cliffPosMat_zakHermite]
  have hj1 : (⟨(2 * j.1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
  have hj2 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
  have hmod2 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
  simp only [Nat.mul_mod_right, hmod2, ↓reduceIte, hj1, hj2, smul_smul]
  set zP := sectionToL2 m (zakHermiteSection m (Function.update α j (α j +
    1)) (flipBitPosToNeg j ε))
  set zM := sectionToL2 m (zakHermiteSection m (Function.update α j (α j -
    1)) (flipBitPosToNeg j ε))
  set sP : ℂ := (Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ)
  set sM : ℂ := (Real.sqrt (Real.pi * (α j : ℝ)) : ℂ)
  set η : ℂ := (koszulPrefixSign j ε.1 : ℂ)
  rw [show (Complex.I * sP * (Complex.I * η)) • zP + (Complex.I * sM * (Complex.I * η)) • zM +
      ((sM * (-η * (bitSign (ε.1 j) : ℂ))) • zM - (sP * (-η * (bitSign (ε.1 j) : ℂ))) • zP) =
      (Complex.I * sP * (Complex.I * η) - sP * (-η * (bitSign (ε.1 j) : ℂ))) • zP +
      (Complex.I * sM * (Complex.I * η) + sM * (-η * (bitSign (ε.1 j) : ℂ))) • zM by module]
  cases hε : ε.1 j
  · rw [show Complex.I * sP * (Complex.I * η) - sP * (-η * (bitSign false : ℂ)) =
        (diracShiftCoeff α ε.1 j : ℂ) by
          simp only [bitSign_false, diracShiftCoeff, hε, Bool.false_eq_true, ↓reduceIte, sP, η]
          push_cast; linear_combination sP * η * Complex.I_mul_I,
      show Complex.I * sM * (Complex.I * η) + sM * (-η * (bitSign false : ℂ)) = 0 by
          simp only [bitSign_false]; push_cast; linear_combination sM * η * Complex.I_mul_I,
      zero_smul, add_zero]; simp [diracShiftCoord, hε, zP]
  · rw [show Complex.I * sP * (Complex.I * η) - sP * (-η * (bitSign true : ℂ)) = 0 by
          simp only [bitSign_true]; push_cast; linear_combination sP * η * Complex.I_mul_I,
      show Complex.I * sM * (Complex.I * η) + sM * (-η * (bitSign true : ℂ)) =
        (diracShiftCoeff α ε.1 j : ℂ) by
          simp only [bitSign_true, diracShiftCoeff, hε, ↓reduceIte, add_zero, sM, η]
          push_cast; linear_combination sM * η * Complex.I_mul_I,
      zero_smul, zero_add]; simp [diracShiftCoord, hε, zM]

private def flatDiracTermLp (m : ℕ) (j : Fin m) :
    H1Space m (ParityPos m) →L[ℂ] lp (fun _ : (Fin m → ℕ) × ParityNeg m ↦ ℂ) 2 :=
  lpShift (fun q : (Fin m → ℕ) × ParityNeg m ↦ (diracShiftCoord q.1 q.2.1 j, flipBitNegToPos j q.2))
    (fun q : (Fin m → ℕ) × ParityNeg m ↦ diracValid j q.1 q.2.1)
    (fun q₁ h₁ q₂ h₂ h ↦
      ((diracStep_bij j).1 q₁ h₁).2.symm.trans
        ((congrArg (fun p : (Fin m → ℕ) × ParityPos m ↦
          (diracShiftCoord p.1 p.2.1 j, flipBitPosToNeg j p.2)) h).trans
          ((diracStep_bij j).1 q₂ h₂).2))
    (fun q ↦ ((diracShiftCoeff q.1 q.2.1 j /
      h1Weight m (diracShiftCoord q.1 q.2.1 j) : ℝ) : ℂ))
    (C := 2 * Real.sqrt Real.pi) (by positivity)
    (fun q hq ↦ by
      rw [Complex.norm_real, norm_div, Real.norm_of_nonneg (h1Weight_pos m _).le,
        ← diracShiftCoeff_invol q.1 q.2.1 j hq]
      set α := diracShiftCoord q.1 q.2.1 j; set ε := flipBit j q.2.1
      rw [diracShiftCoeff, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_koszulPrefixSign, mul_one, abs_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      cases hεj : ε j
      · simpa [hεj] using sqrt_pi_mul_div_h1Weight_le m α j
      · simpa [hεj] using sqrt_pi_nat_div_h1Weight_le m α j)

private theorem flatDiracTermLp_single (m : ℕ) (j : Fin m) (α : Fin m → ℕ) (ε : ParityPos m) :
    flatDiracTermLp m j (lp.single 2 (α, ε) (1 : ℂ)) =
      ((diracShiftCoeff α ε.1 j / h1Weight m α : ℝ) : ℂ) •
        lp.single 2 (diracShiftCoord α ε.1 j, flipBitPosToNeg j ε) (1 : ℂ) := by
  rw [flatDiracTermLp, lpShift_single_of_bij
    (fun p : (Fin m → ℕ) × ParityPos m ↦ (diracShiftCoord p.1 p.2.1 j, flipBitPosToNeg j p.2))
    (fun p ↦ diracValid j p.1 p.2.1) (diracStep_bij j).1 (diracStep_bij j).2]
  by_cases hv : diracValid j α ε.1
  · dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h hv).elim, coe_flipBitPosToNeg,
      diracShiftCoord_invol α ε.1 j hv, diracShiftCoeff_invol α ε.1 j hv]
  · simp [hv, diracShiftCoeff_eq_zero_of_not_valid α ε.1 j hv]

private theorem flatDiracPosH1_repr_eq_sum (m : ℕ) :
    (zakHermiteBasis m (ParityNeg m)).repr.toLinearIsometry.toContinuousLinearMap.comp
      (flatDiracPosH1 m) = ∑ j : Fin m, flatDiracTermLp m j := by
  refine lp2_clm_ext_single fun ⟨α, ε⟩ ↦ ?_
  have hw : (h1Weight m α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h1Weight_pos m α).ne'
  rw [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply]
  change (zakHermiteBasis m (ParityNeg m)).repr (flatDiracPosH1 m (lp.single 2 (α, ε) 1)) = _
  conv_lhs =>
    rw [show lp.single 2 (α, ε) (1 : ℂ) = (h1Weight m α : ℂ)⁻¹ • h1BasisVec m (ParityPos m) α ε by
        rw [h1BasisVec_def, smul_smul, inv_mul_cancel₀ hw, one_smul],
      map_smul, map_smul, flatDiracPosH1_h1BasisVec_paired, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [flatDiracTermLp_single, map_smul, ← zakHermiteBasis_apply, HilbertBasis.repr_self,
      smul_smul]; congr 1; simp only [Complex.ofReal_div]; ring

private theorem flatDiracTermLp_norm_sq (m : ℕ) (j : Fin m) (u : H1Space m (ParityPos m)) :
    ‖flatDiracTermLp m j u‖ ^ 2 =
      ∑' p : (Fin m → ℕ) × ParityPos m,
        4 * Real.pi * ((p.1 j : ℝ) +
          if p.2.1 j then 0 else 1) / h1Weight m p.1 ^ 2 * ‖u p‖ ^ 2 := by
  rw [flatDiracTermLp, lpShift_norm_sq_of_bij
    (fun p : (Fin m → ℕ) × ParityPos m ↦ (diracShiftCoord p.1 p.2.1 j, flipBitPosToNeg j p.2))
    (fun p ↦ diracValid j p.1 p.2.1) (diracStep_bij j).1 (diracStep_bij j).2]
  refine tsum_congr fun ⟨α, ε⟩ ↦ ?_
  by_cases hv : diracValid j α ε.1
  · dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h hv).elim]
    simp only [coe_flipBitPosToNeg, diracShiftCoord_invol α ε.1 j hv,
      diracShiftCoeff_invol α ε.1 j hv, Complex.norm_real, norm_div, Real.norm_eq_abs, div_pow,
      sq_abs, diracShiftCoeff_sq]
  · simp only [hv, ↓reduceIte]; rw [diracValid, not_not] at hv; simp [hv.1, hv.2]

private theorem flatDiracTermLp_inner_anticomm (m : ℕ) {j k : Fin m} (hjk : j ≠ k)
    (u : H1Space m (ParityPos m)) :
    ⟪flatDiracTermLp m j u, flatDiracTermLp m k u⟫_ℂ +
      ⟪flatDiracTermLp m k u, flatDiracTermLp m j u⟫_ℂ = 0 := by
  let P : (Fin m → ℕ) × ParityNeg m → Prop :=
    fun q ↦ diracValid j q.1 q.2.1 ∧ diracValid k q.1 q.2.1
  let Φ : (Fin m → ℕ) × ParityNeg m → (Fin m → ℕ) × ParityNeg m := fun q ↦
    (diracShiftCoord (diracShiftCoord q.1 q.2.1 j) (flipBit j q.2.1) k,
      flipBitPosToNeg k (flipBitNegToPos j q.2))
  have hΦc : ∀ q, Φ q = (diracShiftCoord (diracShiftCoord q.1 q.2.1 k) (flipBit k q.2.1) j,
      flipBitPosToNeg j (flipBitNegToPos k q.2)) := fun q ↦
    Prod.ext (diracShiftCoord_comm q.1 q.2.1 hjk)
      (Subtype.ext (by simp [Φ, coe_flipBitPosToNeg, coe_flipBitNegToPos, flipBit_comm hjk]))
  have hΦm : ∀ q, P q → P (Φ q) := fun q _ ↦
    ⟨by rw [hΦc q, coe_flipBitPosToNeg, coe_flipBitNegToPos]; exact diracValid_shift_self _ _ j,
     by simp only [Φ, coe_flipBitPosToNeg, coe_flipBitNegToPos]; exact diracValid_shift_self _ _ k⟩
  have hΦj : ∀ q, P q → (diracShiftCoord (Φ q).1 (Φ q).2.1 j, flipBitNegToPos j (Φ q).2) =
      (diracShiftCoord q.1 q.2.1 k, flipBitNegToPos k q.2) := fun q hq ↦ by
    rw [hΦc q]; refine Prod.ext ?_ (flipBitNegToPos_flipBitPosToNeg j _)
    rw [coe_flipBitPosToNeg, coe_flipBitNegToPos]
    exact diracShiftCoord_invol _ _ j ((diracValid_shift_ne q.1 q.2.1 hjk).mpr hq.1)
  have hΦk : ∀ q, P q → (diracShiftCoord (Φ q).1 (Φ q).2.1 k, flipBitNegToPos k (Φ q).2) =
      (diracShiftCoord q.1 q.2.1 j, flipBitNegToPos j q.2) := fun q hq ↦ by
    refine Prod.ext ?_ (flipBitNegToPos_flipBitPosToNeg k _)
    simp only [Φ, coe_flipBitPosToNeg, coe_flipBitNegToPos]
    exact diracShiftCoord_invol _ _ k ((diracValid_shift_ne q.1 q.2.1 hjk.symm).mpr hq.2)
  have hΦi : ∀ q, P q → Φ (Φ q) = q := fun q hq ↦ by
    have hj := hΦj q hq; rcases Prod.mk.inj hj with ⟨hj1, hj2⟩
    refine Prod.ext ?_ ?_
    · change diracShiftCoord (diracShiftCoord (Φ q).1 (Φ q).2.1 j) (flipBit j (Φ q).2.1) k = q.1
      rw [hj1, show flipBit j (Φ q).2.1 = flipBit k q.2.1 by
        simpa [coe_flipBitNegToPos] using congrArg Subtype.val hj2]
      exact diracShiftCoord_invol q.1 q.2.1 k hq.2
    · change flipBitPosToNeg k (flipBitNegToPos j (Φ q).2) = q.2
      rw [hj2, flipBitPosToNeg_flipBitNegToPos]
  let e : {q // P q} ≃ {q // P q} :=
    ⟨fun q ↦ ⟨Φ q.1, hΦm q.1 q.2⟩, fun q ↦ ⟨Φ q.1, hΦm q.1 q.2⟩,
      fun q ↦ Subtype.ext (hΦi q.1 q.2), fun q ↦ Subtype.ext (hΦi q.1 q.2)⟩
  have hzero : ∀ (a b : Fin m) (q : (Fin m → ℕ) × ParityNeg m),
      ¬ (diracValid a q.1 q.2.1 ∧ diracValid b q.1 q.2.1) →
      ⟪flatDiracTermLp m a u q, flatDiracTermLp m b u q⟫_ℂ = 0 := fun a b q hq ↦ by
    rw [flatDiracTermLp, flatDiracTermLp, lpShift_apply, lpShift_apply]
    by_cases ha : diracValid a q.1 q.2.1
    · have hb : ¬ diracValid b q.1 q.2.1 := fun hb ↦ hq ⟨ha, hb⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (hb h).elim, inner_zero_right]
    · rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim, inner_zero_left]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    ← tsum_subtype_of_zero P _ (fun q hq ↦ hzero j k q hq),
    ← tsum_subtype_of_zero P _ (fun q hq ↦ hzero k j q (fun h ↦ hq ⟨h.2, h.1⟩)),
    ← e.tsum_eq]
  rw [show (∑' q : {q // P q}, ⟪flatDiracTermLp m j u (e q).1, flatDiracTermLp m k u (e q).1⟫_ℂ) =
      ∑' q : {q // P q}, - ⟪flatDiracTermLp m k u q.1, flatDiracTermLp m j u q.1⟫_ℂ from
    tsum_congr fun ⟨q, hq⟩ ↦ by
      have ⟨hm1, hm2⟩ := hΦm q hq; have ⟨hq1, hq2⟩ := hq
      have ⟨hj1, hj2⟩ := Prod.mk.inj (hΦj q hq); have ⟨hk1, hk2⟩ := Prod.mk.inj (hΦk q hq)
      have hprodC : (diracShiftCoeff (Φ q).1 (Φ q).2.1 j : ℂ) *
          (diracShiftCoeff (Φ q).1 (Φ q).2.1 k : ℂ) =
          -((diracShiftCoeff q.1 q.2.1 j : ℂ) * (diracShiftCoeff q.1 q.2.1 k : ℂ)) := by
        exact_mod_cast (show diracShiftCoeff (Φ q).1 (Φ q).2.1 j *
            diracShiftCoeff (Φ q).1 (Φ q).2.1 k =
            -(diracShiftCoeff q.1 q.2.1 j * diracShiftCoeff q.1 q.2.1 k) by
          rw [show diracShiftCoeff (Φ q).1 (Φ q).2.1 j =
              diracShiftCoeff (diracShiftCoord q.1 q.2.1 k) (flipBit k q.2.1) j by
                rw [hΦc q, coe_flipBitPosToNeg, coe_flipBitNegToPos]
                exact diracShiftCoeff_invol _ _ j ((diracValid_shift_ne q.1 q.2.1 hjk).mpr hq1),
            show diracShiftCoeff (Φ q).1 (Φ q).2.1 k =
              diracShiftCoeff (diracShiftCoord q.1 q.2.1 j) (flipBit j q.2.1) k by
                simp only [Φ, coe_flipBitPosToNeg, coe_flipBitNegToPos]
                exact diracShiftCoeff_invol _ _ k
                  ((diracValid_shift_ne q.1 q.2.1 hjk.symm).mpr hq2)]
          simp only [diracShiftCoeff, diracShiftCoord, Function.update_of_ne hjk,
            Function.update_of_ne hjk.symm, flipBit_of_ne q.2.1 hjk, flipBit_of_ne q.2.1 hjk.symm]
          set a : ℝ := (koszulPrefixSign j q.2.1 : ℝ); set c : ℝ := (koszulPrefixSign k q.2.1 : ℝ)
          set b : ℝ := (koszulPrefixSign k (flipBit j q.2.1) : ℝ)
          set d : ℝ := (koszulPrefixSign j (flipBit k q.2.1) : ℝ)
          have h1 : a * b + c * d = 0 := by
            dsimp [a, b, c, d]; exact_mod_cast koszulPrefixSign_anticomm hjk q.2.1
          have h2 : b ^ 2 = 1 := by
            dsimp [b]; rw [sq]; exact_mod_cast koszulPrefixSign_mul_self k _
          have h3 : c ^ 2 = 1 := by dsimp [c]; rw [sq]; exact_mod_cast koszulPrefixSign_mul_self k _
          linear_combination 4 * Real.sqrt (Real.pi * ((q.1 j : ℝ) + if q.2.1 j then 0 else 1)) *
            Real.sqrt (Real.pi * ((q.1 k : ℝ) + if q.2.1 k then 0 else 1)) *
            (b * c * h1 - a * c * h2 - b * d * h3))
      change ⟪flatDiracTermLp m j u (Φ q), flatDiracTermLp m k u (Φ q)⟫_ℂ =
        -⟪flatDiracTermLp m k u q, flatDiracTermLp m j u q⟫_ℂ
      rw [flatDiracTermLp, flatDiracTermLp, lpShift_apply, lpShift_apply, lpShift_apply,
        lpShift_apply, ite_eq_left_iff.mpr fun h ↦ (h hm1).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hm2).elim, ite_eq_left_iff.mpr fun h ↦ (h hq1).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hq2).elim, hj1, hj2, hk1, hk2]
      simp only [RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal, div_eq_mul_inv,
        Complex.ofReal_mul, Complex.ofReal_inv]
      linear_combination (starRingEnd ℂ (u (diracShiftCoord q.1 q.2.1 k, flipBitNegToPos k q.2)) *
        u (diracShiftCoord q.1 q.2.1 j, flipBitNegToPos j q.2) *
        (h1Weight m (diracShiftCoord q.1 q.2.1 k) : ℂ)⁻¹ *
        (h1Weight m (diracShiftCoord q.1 q.2.1 j) : ℂ)⁻¹) * hprodC,
    tsum_neg, neg_add_cancel]

/-- Exact `L²` norm-squared identity for `flatDiracPosH1 m` in Zak--Hermite coordinates. -/
theorem norm_flatDiracPosH1_sq (m : ℕ) (u : H1Space m (ParityPos m)) :
    ‖flatDiracPosH1 m u‖ ^ 2 =
      ∑' p : (Fin m → ℕ) × ParityPos m,
        (4 * Real.pi * ∑ j : Fin m, ((p.1 j : ℝ) + if p.2.1 j then 0 else 1)) /
          h1Weight m p.1 ^ 2 * ‖u p‖ ^ 2 := by
  have hnorm : ‖flatDiracPosH1 m u‖ = ‖∑ j : Fin m, flatDiracTermLp m j u‖ := by
    rw [← (zakHermiteBasis m (ParityNeg m)).repr.norm_map (flatDiracPosH1 m u)]
    simpa [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply] using
      congrArg (fun T : H1Space m (ParityPos m) →L[ℂ] _ ↦ ‖T u‖) (flatDiracPosH1_repr_eq_sum m)
  have hinner : ⟪∑ j : Fin m, flatDiracTermLp m j u, ∑ k : Fin m, flatDiracTermLp m k u⟫_ℂ =
      ∑ j : Fin m, ⟪flatDiracTermLp m j u, flatDiracTermLp m j u⟫_ℂ := by
    rw [sum_inner]; simp_rw [inner_sum, fun j ↦ (Finset.add_sum_erase Finset.univ
      (fun k ↦ ⟪flatDiracTermLp m j u, flatDiracTermLp m k u⟫_ℂ) (Finset.mem_univ j)).symm,
      Finset.sum_add_distrib]
    rw [sum_offdiag_eq_zero _ (fun _ _ hjk ↦ flatDiracTermLp_inner_anticomm m hjk u), add_zero]
  have hsq : ‖∑ j : Fin m, flatDiracTermLp m j u‖ ^ 2 =
    ∑ j : Fin m, ‖flatDiracTermLp m j u‖ ^ 2 := by
    have hre := congrArg Complex.re hinner
    simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq (𝕜 := ℂ), map_sum] using hre
  have hsum_j : ∀ j : Fin m, Summable (fun p : (Fin m → ℕ) × ParityPos m ↦
      4 * Real.pi * ((p.1 j : ℝ) + if p.2.1 j then 0 else 1) / h1Weight m p.1 ^ 2 * ‖u p‖ ^ 2) :=
    fun j ↦ lp2_summable_mul_sq u _ (4 * Real.pi) (fun p ↦ by split_ifs <;> positivity) fun p ↦ by
      have hle : (p.1 j : ℝ) + (if p.2.1 j then 0 else 1) ≤ h1Weight m p.1 ^ 2 := by
        rw [h1Weight_sq]
        have := Finset.single_le_sum (f := fun k : Fin m ↦ (p.1 k : ℝ) + 1)
          (fun _ _ ↦ by positivity) (Finset.mem_univ j)
        split_ifs <;> linarith
      exact (div_le_iff₀ (sq_pos_of_pos (h1Weight_pos m p.1))).mpr
        (mul_le_mul_of_nonneg_left hle (by positivity))
  rw [hnorm, hsq]; simp_rw [flatDiracTermLp_norm_sq]
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hsum_j j)]
  exact tsum_congr fun p ↦ by rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]

private def diracEigVal {m : ℕ} (α : Fin m → ℕ) (ε : Fin m → Bool) : ℝ :=
  4 * Real.pi * ∑ j : Fin m, ((α j : ℝ) + if ε j then 0 else 1)

private theorem diracEigVal_pos_of_neg {m : ℕ} (hm : Even m) (β : Fin m → ℕ) (δ : ParityNeg m) :
    4 * Real.pi ≤ diracEigVal β δ.1 := by
  have hex : ∃ j₀ : Fin m, δ.1 j₀ = false := by
    by_contra hall; push Not at hall
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ δ.1 i = true) = Finset.univ := by
      ext i; simp [Bool.eq_true_of_not_eq_false (hall i)]
    exact δ.2 (by rwa [hfilt, Finset.card_univ, Fintype.card_fin])
  obtain ⟨j₀, hj₀⟩ := hex
  have hle := Finset.single_le_sum (f := fun j : Fin m ↦ (β j : ℝ) + if δ.1 j then 0 else 1)
    (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j₀)
  simp only [hj₀, Bool.false_eq_true, ↓reduceIte] at hle
  simpa [diracEigVal] using mul_le_mul_of_nonneg_left
    (by linarith [Nat.cast_nonneg (α := ℝ) (β j₀)] : (1 : ℝ) ≤ _) (by positivity : 0 ≤ 4 * Real.pi)

private def rightInvTermLp {m : ℕ} (hm : Even m) (j : Fin m) :
    lp (fun _ : (Fin m → ℕ) × ParityNeg m ↦ ℂ) 2 →L[ℂ] H1Space m (ParityPos m) :=
  lpShift (fun p : (Fin m → ℕ) × ParityPos m ↦ (diracShiftCoord p.1 p.2.1 j, flipBitPosToNeg j p.2))
    (fun p : (Fin m → ℕ) × ParityPos m ↦ diracValid j p.1 p.2.1)
    (fun p₁ h₁ p₂ h₂ h ↦
      ((diracStep_bij j).2 p₁ h₁).2.symm.trans
        ((congrArg (fun q : (Fin m → ℕ) × ParityNeg m ↦
          (diracShiftCoord q.1 q.2.1 j, flipBitNegToPos j q.2)) h).trans
          ((diracStep_bij j).2 p₂ h₂).2))
    (fun p ↦ ((h1Weight m p.1 * diracShiftCoeff p.1 p.2.1 j /
      diracEigVal (diracShiftCoord p.1 p.2.1 j) (flipBitPosToNeg j p.2).1 : ℝ) : ℂ))
    (C := Real.sqrt ((m : ℝ) + 3) / (2 * Real.sqrt Real.pi)) (by positivity)
    (fun ⟨α, ε⟩ hp ↦ by
      set β := diracShiftCoord α ε.1 j; set δ := flipBitPosToNeg j ε
      set S : ℝ := ∑ i : Fin m, ((β i : ℝ) + if δ.1 i then 0 else 1)
      have hS1 : 1 ≤ S := by
        have := diracEigVal_pos_of_neg hm β δ; unfold diracEigVal at this; nlinarith [Real.pi_pos]
      have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
      have hlam_pos : 0 < diracEigVal β δ.1 := by unfold diracEigVal; positivity
      rw [Complex.norm_real, norm_div, norm_mul, Real.norm_of_nonneg (h1Weight_pos m α).le,
        Real.norm_of_nonneg hlam_pos.le]
      have hw_le : h1Weight m α ≤ Real.sqrt ((m : ℝ) + 3) * Real.sqrt S := by
        rw [h1Weight_def, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have hsum_le : ∑ i : Fin m, ((α i : ℝ) + 1) ≤ S + (m : ℝ) + 1 := by
          calc ∑ i : Fin m, ((α i : ℝ) + 1)
              ≤ ∑ i : Fin m, (((β i : ℝ) + if δ.1 i then 0 else 1) +
                  (1 + if i = j then (1 : ℝ) else 0)) := Finset.sum_le_sum fun i _ ↦ by
                by_cases hij : i = j
                · subst hij
                  rw [show α i = diracShiftCoord β δ.1 i i by
                    rw [coe_flipBitPosToNeg]
                    exact congrFun (diracShiftCoord_invol α ε.1 i hp).symm i]
                  simp only [diracShiftCoord, Function.update_self, ↓reduceIte]
                  cases hδi : δ.1 i
                  · simp
                  · simp only [↓reduceIte, add_zero]
                    have : ((β i - 1 : ℕ) : ℝ) ≤ (β i : ℝ) := by exact_mod_cast Nat.sub_le (β i) 1
                    linarith
                · have hβi : β i = α i := Function.update_of_ne hij _ _
                  simp only [hij, ↓reduceIte, add_zero, hβi]; split_ifs <;> linarith
            _ = S + ∑ i : Fin m, (1 + if i = j then (1 : ℝ) else 0) := Finset.sum_add_distrib
            _ = S + (m : ℝ) + 1 := by rw [Finset.sum_add_distrib]; simp; ring
        nlinarith
      have hc_le : ‖diracShiftCoeff α ε.1 j‖ ≤ 2 * Real.sqrt Real.pi * Real.sqrt S := by
        rw [← diracShiftCoeff_invol α ε.1 j hp, ← coe_flipBitPosToNeg j ε, diracShiftCoeff,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_koszulPrefixSign,
          mul_one, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul Real.pi_pos.le, mul_assoc]
        gcongr
        exact Finset.single_le_sum (f := fun i : Fin m ↦ (β i : ℝ) + if δ.1 i then 0 else 1)
          (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j)
      calc h1Weight m α * ‖diracShiftCoeff α ε.1 j‖ / diracEigVal β δ.1
          ≤ (Real.sqrt ((m : ℝ) + 3) * Real.sqrt S) * (2 * Real.sqrt Real.pi * Real.sqrt S) /
              (4 * Real.pi * S) := by unfold diracEigVal; gcongr
        _ = Real.sqrt ((m : ℝ) + 3) / (2 * Real.sqrt Real.pi) := by
            have hS : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSpos.le
            have hp2 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
              Real.mul_self_sqrt Real.pi_pos.le
            field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hSpos.ne']; nlinarith)

private theorem rightInvTermLp_single {m : ℕ} (hm : Even m) (j : Fin m)
    (β : Fin m → ℕ) (δ : ParityNeg m) :
    rightInvTermLp hm j (lp.single 2 (β, δ) (1 : ℂ)) =
      ((diracShiftCoeff β δ.1 j / diracEigVal β δ.1 : ℝ) : ℂ) •
        h1BasisVec m (ParityPos m) (diracShiftCoord β δ.1 j) (flipBitNegToPos j δ) := by
  rw [rightInvTermLp, lpShift_single_of_bij
    (fun q : (Fin m → ℕ) × ParityNeg m ↦ (diracShiftCoord q.1 q.2.1 j, flipBitNegToPos j q.2))
    (fun q ↦ diracValid j q.1 q.2.1) (diracStep_bij j).2 (diracStep_bij j).1]
  by_cases hv : diracValid j β δ.1
  · dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h hv).elim]
    simp only [coe_flipBitNegToPos, diracShiftCoord_invol β δ.1 j hv,
      diracShiftCoeff_invol β δ.1 j hv, flipBitPosToNeg_flipBitNegToPos, h1BasisVec_def, smul_smul]
    congr 1; simp only [Complex.ofReal_div, Complex.ofReal_mul]; ring
  · simp [hv, diracShiftCoeff_eq_zero_of_not_valid β δ.1 j hv]

private theorem flatDiracPosH1_surjective {m : ℕ} (hm : Even m) :
    Function.Surjective (flatDiracPosH1 m) := by
  let Rlp := ∑ k : Fin m, rightInvTermLp hm k
  let Dlp := (zakHermiteBasis m (ParityNeg m)).repr.toLinearIsometry.toContinuousLinearMap.comp
    (flatDiracPosH1 m)
  have hDR : Dlp.comp Rlp = ContinuousLinearMap.id ℂ _ := by
    refine lp2_clm_ext_single fun ⟨β, δ⟩ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    simp only [Rlp, FunLike.coe_sum, Finset.sum_apply, map_sum, rightInvTermLp_single, map_smul]
    have hD_basis : ∀ (α : Fin m → ℕ) (ε : ParityPos m), Dlp (h1BasisVec m (ParityPos m) α ε) =
        ∑ j : Fin m, (diracShiftCoeff α ε.1 j : ℂ) •
          lp.single 2 (diracShiftCoord α ε.1 j, flipBitPosToNeg j ε) (1 : ℂ) := fun α ε ↦ by
      change (zakHermiteBasis m (ParityNeg m)).repr
        (flatDiracPosH1 m (h1BasisVec m (ParityPos m) α ε)) = _
      simp only [flatDiracPosH1_h1BasisVec_paired, map_sum, map_smul, ← zakHermiteBasis_apply,
        HilbertBasis.repr_self]
    simp_rw [hD_basis, Finset.smul_sum, smul_smul]
    let g : Fin m → Fin m → lp (fun _ : (Fin m → ℕ) × ParityNeg m ↦ ℂ) 2 := fun k j ↦
      (((diracShiftCoeff β δ.1 k / diracEigVal β δ.1 : ℝ) : ℂ) *
        (diracShiftCoeff (diracShiftCoord β δ.1 k) (flipBitNegToPos k δ).1 j : ℂ)) •
        lp.single 2 (diracShiftCoord (diracShiftCoord β δ.1 k) (flipBitNegToPos k δ).1 j,
          flipBitPosToNeg j (flipBitNegToPos k δ)) (1 : ℂ)
    change ∑ k : Fin m, ∑ j : Fin m, g k j = lp.single 2 (β, δ) (1 : ℂ)
    simp_rw [fun k ↦ (Finset.add_sum_erase Finset.univ (g k) (Finset.mem_univ k)).symm,
      Finset.sum_add_distrib]
    rw [sum_offdiag_eq_zero g fun k j hkj ↦ by
      simp only [g, coe_flipBitNegToPos]
      rw [diracShiftCoord_comm β δ.1 hkj.symm,
        show flipBitPosToNeg k (flipBitNegToPos j δ) = flipBitPosToNeg j (flipBitNegToPos k δ)
          from Subtype.ext (by simp [coe_flipBitPosToNeg, coe_flipBitNegToPos, flipBit_comm hkj]),
        ← add_smul, show ((diracShiftCoeff β δ.1 k / diracEigVal β δ.1 : ℝ) : ℂ) *
          (diracShiftCoeff (diracShiftCoord β δ.1 k) (flipBit k δ.1) j : ℂ) +
          ((diracShiftCoeff β δ.1 j / diracEigVal β δ.1 : ℝ) : ℂ) *
          (diracShiftCoeff (diracShiftCoord β δ.1 j) (flipBit j δ.1) k : ℂ) = 0 by
            exact_mod_cast (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
              diracShiftCoeff_anticomm β δ.1 hkj, zero_div] : _ = (0 : ℝ)), zero_smul], add_zero]
    have hterm : ∀ k : Fin m, g k k =
        ((4 * Real.pi * ((β k : ℝ) + if δ.1 k then 0 else 1) / diracEigVal β δ.1 : ℝ) : ℂ) •
          lp.single 2 (β, δ) (1 : ℂ) := fun k ↦ by
      simp only [g, coe_flipBitNegToPos, flipBitPosToNeg_flipBitNegToPos]
      by_cases hv : diracValid k β δ.1
      · rw [diracShiftCoord_invol β δ.1 k hv, diracShiftCoeff_invol β δ.1 k hv]
        congr 1; rw [← Complex.ofReal_mul, div_mul_eq_mul_div, ← sq, diracShiftCoeff_sq]
      · rw [diracShiftCoeff_eq_zero_of_not_valid β δ.1 k hv]; rw [diracValid, not_not] at hv
        simp [hv.1, hv.2]
    simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.sum_div, ← Finset.mul_sum]
    change ((diracEigVal β δ.1 / diracEigVal β δ.1 : ℝ) : ℂ) • _ = _
    rw [div_self (lt_of_lt_of_le (by positivity) (diracEigVal_pos_of_neg hm β δ)).ne',
      Complex.ofReal_one, one_smul]
  intro y; refine ⟨Rlp ((zakHermiteBasis m (ParityNeg m)).repr y), ?_⟩
  apply (zakHermiteBasis m (ParityNeg m)).repr.injective
  simpa [Dlp] using congrArg (fun T : lp (fun _ : (Fin m → ℕ) × ParityNeg m ↦ ℂ) 2 →L[ℂ] _ ↦
    T ((zakHermiteBasis m (ParityNeg m)).repr y)) hDR

/-- For even `m`, the flat chiral twisted Dirac operator `flatDiracPosH1 m` is Fredholm with
index `1`. -/
theorem isFredholm_and_index_eq_one_flatDiracPosH1 {m : ℕ} (hm : Even m) :
    (flatDiracPosH1 m).IsFredholm ∧ (flatDiracPosH1 m).index = 1 := by
  let ε₀ : ParityPos m := ⟨fun _ ↦ true, by simpa using hm⟩
  let v₀ : H1Space m (ParityPos m) := h1BasisVec m (ParityPos m) 0 ε₀
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun u : H1Space m (ParityPos m) ↦ u (0, ε₀)) h0
    simp only [v₀, h1BasisVec_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
      Pi.single_apply, ↓reduceIte, mul_one, lp.coeFn_zero, Pi.zero_apply] at hval
    exact Complex.ofReal_ne_zero.mpr (h1Weight_pos m 0).ne' hval
  have hker : LinearMap.ker (flatDiracPosH1 m).toLinearMap = Submodule.span ℂ {v₀} := by
    ext u; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change flatDiracPosH1 m u = 0 ↔ ∃ c : ℂ, c • v₀ = u
    constructor
    · intro hu
      have hsq := norm_flatDiracPosH1_sq m u
      rw [hu, norm_zero, zero_pow two_ne_zero] at hsq
      have hnn : ∀ p : (Fin m → ℕ) × ParityPos m,
          0 ≤ diracEigVal p.1 p.2.1 / h1Weight m p.1 ^ 2 := fun p ↦ by
        have : 0 ≤ ∑ j : Fin m, ((p.1 j : ℝ) + if p.2.1 j then 0 else 1) :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        unfold diracEigVal; positivity
      have hsum := lp2_summable_mul_sq u (fun p : (Fin m → ℕ) × ParityPos m ↦
          diracEigVal p.1 p.2.1 / h1Weight m p.1 ^ 2) (4 * Real.pi) hnn
        (fun p ↦ (div_le_iff₀ (sq_pos_of_pos (h1Weight_pos m p.1))).mpr
          (mul_le_mul_of_nonneg_left (by
            rw [h1Weight_sq]
            have := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
              show (p.1 j : ℝ) + (if p.2.1 j then 0 else 1) ≤ (p.1 j : ℝ) + 1 by
                split_ifs <;> linarith
            linarith) (by positivity)))
      have hall : ∀ p, diracEigVal p.1 p.2.1 / h1Weight m p.1 ^ 2 * ‖u p‖ ^ 2 = 0 := fun p ↦
        le_antisymm ((hsum.le_tsum p fun q _ ↦ mul_nonneg (hnn q) (sq_nonneg _)).trans_eq hsq.symm)
          (mul_nonneg (hnn p) (sq_nonneg _))
      refine ⟨u (0, ε₀) / (h1Weight m 0 : ℂ), ?_⟩
      ext ⟨α, ε⟩
      simp only [v₀, h1BasisVec_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
        Pi.single_apply]
      by_cases hp : (α, ε) = (0, ε₀)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        have hw : (h1Weight m 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h1Weight_pos m 0).ne'
        simp only [↓reduceIte, mul_one]; field_simp [hw]
      · simp only [hp, ↓reduceIte, mul_zero]
        have hex : ∃ j : Fin m, α j ≠ 0 ∨ ε.1 j = false := by
          by_contra hnone; push Not at hnone; apply hp
          exact Prod.ext (funext fun j ↦ (hnone j).1)
            (Subtype.ext (funext fun j ↦ Bool.eq_true_of_not_eq_false (hnone j).2))
        obtain ⟨j₀, hj₀⟩ := hex
        have hpos : 0 < ∑ j : Fin m, ((α j : ℝ) + if ε.1 j then 0 else 1) :=
          Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> positivity) ⟨j₀, Finset.mem_univ j₀, by
            rcases hj₀ with hα | hε
            · have : (0 : ℝ) < (α j₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hα)
              split_ifs <;> linarith
            · simp [hε]; linarith [Nat.cast_nonneg (α := ℝ) (α j₀)]⟩
        have hcpos : 0 < diracEigVal α ε.1 / h1Weight m α ^ 2 := by
          have : 0 < h1Weight m α ^ 2 := sq_pos_of_pos (h1Weight_pos m α)
          unfold diracEigVal; positivity
        exact (norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((mul_eq_zero.mp (hall (α, ε))).resolve_left hcpos.ne'))).symm
    · rintro ⟨c, rfl⟩
      rw [map_smul, show flatDiracPosH1 m v₀ = 0 from by
        rw [flatDiracPosH1_h1BasisVec_paired]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [diracShiftCoeff_eq_zero_of_not_valid 0 ε₀.1 j (not_not.mpr ⟨rfl, rfl⟩),
            Complex.ofReal_zero, zero_smul], smul_zero]
  have hsurj := flatDiracPosH1_surjective hm
  have hker_fd : FiniteDimensional ℂ (LinearMap.ker (flatDiracPosH1 m).toLinearMap) := by
    rw [hker]; infer_instance
  have hcoker_sub : Subsingleton (L2Cube m (ParityNeg m) ⧸
      LinearMap.range (flatDiracPosH1 m).toLinearMap) := by
    rw [LinearMap.range_eq_top.mpr hsurj]; infer_instance
  refine ⟨(TauCeti.isFredholm_iff_finite_ker_coker (flatDiracPosH1 m)).mpr ⟨hker_fd, inferInstance⟩,
    ?_⟩
  rw [ContinuousLinearMap.index_of_surjective (flatDiracPosH1 m) hsurj]
  change (Module.finrank ℂ (LinearMap.ker (flatDiracPosH1 m).toLinearMap) : ℤ) = 1
  rw [hker, finrank_span_singleton hv₀_ne]; rfl

end PaperLib.TorusDirac

end
