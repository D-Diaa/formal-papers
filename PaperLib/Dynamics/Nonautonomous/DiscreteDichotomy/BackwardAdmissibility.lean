module

public import PaperLib.Dynamics.Nonautonomous.DiscreteDichotomy.Basic

import PaperLib.Dynamics.Nonautonomous.DiscreteDichotomy.GreenOperator
import Mathlib.LinearAlgebra.Projection

/-!
# Backward Half-Line Admissibility for Discrete Exponential Dichotomies

Characterization of uniform exponential dichotomies for discrete-time linear difference equations
`x (n + 1) = A n (x n)` on Banach spaces over the backward half-line `Set.Iic 0` via
bounded-sequence admissibility, backward homogeneous uniqueness at `0`, and closed complementation,
together with automatic closedness of the unstable bounded-orbit subspace.

## Main declarations

- `PaperLib.Dynamics.isClosed_intUnstableSubspace_zero_of_admissible`: automatic closedness of
  `intUnstableSubspace A (Set.Iic 0) 0` under backward admissibility, closed complementation, and
  bounded backward uniqueness at `0`.
- `PaperLib.Dynamics.hasIntExpDichotomy_Iic_zero_iff_admissible_closed`,
  `PaperLib.Dynamics.hasIntExpDichotomy_Iic_zero_iff_admissible`: backward half-line admissibility
  characterizations on `Set.Iic 0`.
-/

public section

open BoundedContinuousFunction Filter Topology

namespace PaperLib.Dynamics

section PrivateBcfHelpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private noncomputable def bddSeqOfBdd {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {f : α → X} (hbdd : BddAbove (Set.range fun n ↦ ‖f n‖)) : α →ᵇ X := by
  classical
  exact ofNormedAddCommGroupDiscrete f (max 0 (Classical.choose hbdd)) fun n ↦
    le_max_of_le_right (Classical.choose_spec hbdd ⟨n, rfl⟩)

private lemma bddSeqOfBdd_apply {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {f : α → X} (hbdd : BddAbove (Set.range fun n ↦ ‖f n‖)) (a : α) :
    bddSeqOfBdd hbdd a = f a := rfl

private lemma bddAbove_range_norm_of_bcf {α : Type*} [TopologicalSpace α] (f : α →ᵇ X) :
    BddAbove (Set.range fun n ↦ ‖f n‖) :=
  ⟨‖f‖, by rintro _ ⟨n, rfl⟩; exact f.norm_coe_le_norm n⟩

private lemma bddAbove_const_zero {α : Type*} :
    BddAbove (Set.range fun _ : α ↦ ‖(0 : X)‖) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩

private lemma bddAbove_range_if {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → X) {M : ℝ}
    (hf : ∀ a, p a → ‖f a‖ ≤ M) : BddAbove (Set.range fun a ↦ ‖if p a then f a else 0‖) :=
  ⟨max 0 M, by rintro _ ⟨a, rfl⟩; dsimp only; split_ifs with h <;>
    [exact le_max_of_le_right (hf a h); simp]⟩

private lemma bddAbove_of_eq_zero_gt (f : ℕ → X) (N : ℕ) (hf : ∀ k, N < k → f k = 0) :
    BddAbove (Set.range fun k ↦ ‖f k‖) :=
  ⟨∑ k ∈ Finset.range (N + 1), ‖f k‖, by
    rintro _ ⟨k, rfl⟩; by_cases hk : k ≤ N
    · exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (f i)) (Finset.mem_range.mpr (by omega))
    · dsimp only; rw [hf k (not_le.mp hk), norm_zero]
      exact Finset.sum_nonneg fun i _ ↦ norm_nonneg (f i)⟩

private noncomputable def evalBcfCLM {α : Type*} [TopologicalSpace α] (n : α) :
    (α →ᵇ X) →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by simpa using f.norm_coe_le_norm n

private noncomputable def singleBcfCLM {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [DecidableEq α] (m : α) : X →L[𝕜] (α →ᵇ X) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ofNormedAddCommGroupDiscrete (fun a ↦ if a = m then v else 0) ‖v‖
        fun a ↦ by split_ifs <;> simp
      map_add' := fun _ _ ↦ by
        ext a; simp only [FunLike.coe_add, Pi.add_apply, coe_ofNormedAddCommGroupDiscrete]
        split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext a; simp only [FunLike.coe_smul, Pi.smul_apply, coe_ofNormedAddCommGroupDiscrete,
          RingHom.id_apply]; split_ifs <;> simp }
    1 fun v ↦ by
      rw [one_mul]; exact norm_ofNormedAddCommGroup_le continuous_of_discreteTopology
        (norm_nonneg v) fun a ↦ by split_ifs <;> simp

private lemma singleBcfCLM_apply {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [DecidableEq α] (m : α) (v : X) (a : α) :
    singleBcfCLM (𝕜 := 𝕜) m v a = if a = m then v else 0 := rfl

private lemma clm_id_sub_mem_ker {P : X →L[𝕜] X} (hP : IsIdempotentElem P) (v : X) :
    (ContinuousLinearMap.id 𝕜 X - P) v ∈ LinearMap.ker (P : X →ₗ[𝕜] X) := by
  rw [LinearMap.mem_ker]; change P (v - P v) = 0
  rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hP.eq, sub_self]

private lemma isClosed_range_of_isIdempotentElem {P : X →L[𝕜] X} (hP : IsIdempotentElem P) :
    IsClosed (LinearMap.range (P : X →ₗ[𝕜] X) : Set X) := by
  have h : LinearMap.range (P : X →ₗ[𝕜] X) =
      LinearMap.ker ((ContinuousLinearMap.id 𝕜 X - P : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
    ext v; refine ⟨?_, fun hv ↦ ⟨v, (sub_eq_zero.mp (LinearMap.mem_ker.mp hv)).symm⟩⟩
    rintro ⟨u, rfl⟩; rw [LinearMap.mem_ker]; change P u - P (P u) = 0
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hP.eq, sub_self]
  exact h ▸ ContinuousLinearMap.isClosed_ker _

private lemma isCompl_range_ker_of_isIdempotentElem {P : X →L[𝕜] X} (hP : IsIdempotentElem P) :
    IsCompl (LinearMap.range (P : X →ₗ[𝕜] X)) (LinearMap.ker (P : X →ₗ[𝕜] X)) :=
  LinearMap.IsIdempotentElem.isCompl <| by
    rw [IsIdempotentElem]; ext v; exact DFunLike.congr_fun hP.eq v

private lemma comm_step_of_range_ker {T P₁ P₂ : X →L[𝕜] X}
    (hP₁ : IsIdempotentElem P₁) (hP₂ : IsIdempotentElem P₂)
    (hmap_r : ∀ v ∈ LinearMap.range (P₁ : X →ₗ[𝕜] X), T v ∈ LinearMap.range (P₂ : X →ₗ[𝕜] X))
    (hmap_k : ∀ v ∈ LinearMap.ker (P₁ : X →ₗ[𝕜] X), T v ∈ LinearMap.ker (P₂ : X →ₗ[𝕜] X)) :
    T.comp P₁ = P₂.comp T := by
  ext v; obtain ⟨w, hw⟩ := hmap_r (P₁ v) ⟨v, rfl⟩
  have hr : P₂ (T (P₁ v)) = T (P₁ v) := by
    change P₂ w = T (P₁ v) at hw; rw [← hw]; exact DFunLike.congr_fun hP₂.eq w
  have hk : P₂ (T (v - P₁ v)) = 0 :=
    LinearMap.mem_ker.mp <| hmap_k (v - P₁ v) (clm_id_sub_mem_ker hP₁ v)
  change T (P₁ v) = P₂ (T v); rw [map_sub, map_sub, sub_eq_zero] at hk
  exact hr.symm.trans hk.symm

private lemma norm_eval_comp_single_le {α β : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [DecidableEq α] [TopologicalSpace β]
    (Γ : (α →ᵇ X) →L[𝕜] (β →ᵇ X)) (b : β) (a : α) :
    ‖(evalBcfCLM (𝕜 := 𝕜) b).comp (Γ.comp (singleBcfCLM (𝕜 := 𝕜) a))‖ ≤ ‖Γ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
    ((Γ (singleBcfCLM (𝕜 := 𝕜) a v)).norm_coe_le_norm b).trans <| (Γ.le_opNorm _).trans <|
      mul_le_mul_of_nonneg_left ((BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr fun x ↦ by
        simp only [singleBcfCLM_apply]; split_ifs <;> simp) (norm_nonneg _)

private lemma norm_id_sub_apply_le {P : X →L[𝕜] X} {D : ℝ} (hP : ‖P‖ ≤ D) (v : X) :
    ‖(ContinuousLinearMap.id 𝕜 X - P) v‖ ≤ (1 + D) * ‖v‖ :=
  (norm_sub_le v (P v)).trans ((add_le_add_right ((P.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hP (norm_nonneg v))) _).trans_eq (by ring))

end PrivateBcfHelpers

/-! ### Backward half-line admissibility and automatic closedness on `Set.Iic 0` -/

section IicAdmissibility

private abbrev IicAdm {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (A : ℤ → X →L[𝕜] X) : Prop :=
  ∀ y : ℤ → X, BddAbove ((fun n ↦ ‖y n‖) '' Set.Iio 0) →
    ∃ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Iic 0) ∧
      ∀ n ∈ Set.Iio (0 : ℤ), x (n + 1) = A n (x n) + y n

private abbrev IicUniq {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (A : ℤ → X →L[𝕜] X) : Prop :=
  ∀ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Iic 0) → x 0 = 0 →
    (∀ n ≤ (0 : ℤ), x n = A (n - 1) (x (n - 1))) → ∀ n ≤ (0 : ℤ), x n = 0

private abbrev IicComp {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (A : ℤ → X →L[𝕜] X) : Prop :=
  PaperLib.Submodule.HasClosedComplement (intUnstableSubspace A (Set.Iic 0) 0)

section IicClosed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X]

private noncomputable abbrev iicCompl {A : ℤ → X →L[𝕜] X} (hcomp : IicComp A) : Submodule 𝕜 X :=
  Classical.choose hcomp

omit [CompleteSpace X] in
private lemma eq_iicSol {A : ℤ → X →L[𝕜] X} (huniq : IicUniq A) (hcomp : IicComp A)
    {y : ℕ → X} {x₁ x₂ : ℕ → X} (hb₁ : BddAbove (Set.range fun n ↦ ‖x₁ n‖))
    (hb₂ : BddAbove (Set.range fun n ↦ ‖x₂ n‖))
    (hx₁0 : x₁ 0 ∈ iicCompl hcomp) (hx₂0 : x₂ 0 ∈ iicCompl hcomp)
    (hx₁ : ∀ k : ℕ, x₁ k = A (-(k : ℤ) - 1) (x₁ (k + 1)) + y k)
    (hx₂ : ∀ k : ℕ, x₂ k = A (-(k : ℤ) - 1) (x₂ (k + 1)) + y k) (n : ℕ) : x₁ n = x₂ n := by
  let dZ : ℤ → X := fun m ↦ if m ≤ 0 then x₁ (-m).toNat - x₂ (-m).toNat else 0
  rcases hb₁ with ⟨M₁, hM₁⟩; rcases hb₂ with ⟨M₂, hM₂⟩
  have hbdd : BddAbove ((fun m ↦ ‖dZ m‖) '' Set.Iic 0) := ⟨M₁ + M₂, by
    rintro _ ⟨m, hm, rfl⟩; simp only [dZ, Set.mem_Iic.mp hm, ↓reduceIte]
    exact (norm_sub_le _ _).trans (add_le_add (hM₁ ⟨(-m).toNat, rfl⟩) (hM₂ ⟨(-m).toNat, rfl⟩))⟩
  have hstep : ∀ m ≤ (0 : ℤ), dZ m = A (m - 1) (dZ (m - 1)) :=
    (forall_le_step_sub_one_iff_forall_lt A dZ 0).mpr fun k hk ↦ by
      set r : ℕ := (-(k + 1)).toNat
      have hr2 : (-k).toNat = r + 1 := by omega
      have hk_eq : k = -(r : ℤ) - 1 := by omega
      dsimp only [dZ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : k + 1 ≤ 0) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk.le h),
        show (-(k + 1)).toNat = r from rfl, hr2, hk_eq, hx₁ r, hx₂ r, map_sub]; abel
  have hd_unst : dZ 0 ∈ intUnstableSubspace A (Set.Iic 0) 0 :=
    (mem_intUnstableSubspace_Iic_zero_iff le_rfl).mpr ⟨dZ, hbdd, rfl, hstep⟩
  have hd_comp : dZ 0 ∈ iicCompl hcomp := by
    simpa [dZ] using (iicCompl hcomp).sub_mem hx₁0 hx₂0
  have hd0 : dZ 0 = 0 :=
    Submodule.disjoint_def.mp (Classical.choose_spec hcomp).2.disjoint (dZ 0) hd_unst hd_comp
  simpa [dZ, show -(n : ℤ) ≤ 0 by omega, sub_eq_zero] using huniq dZ hbdd hd0 hstep (-(n : ℤ))
    (by omega)

omit [CompleteSpace X] in
private lemma exists_iicSol {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (hcomp : IicComp A)
    (y : ℕ →ᵇ X) :
    ∃ x : ℕ →ᵇ X, x 0 ∈ iicCompl hcomp ∧
      ∀ k : ℕ, x k = A (-(k : ℤ) - 1) (x (k + 1)) + y k := by
  let yZ : ℤ → X := fun n ↦ if n < 0 then y (-(n + 1)).toNat else 0
  rcases hadm yZ ⟨‖y‖, by rintro _ ⟨n, hn, rfl⟩; simp [yZ, Set.mem_Iio.mp hn,
    y.norm_coe_le_norm]⟩ with ⟨x₀, ⟨M₀, hM₀⟩, hx₀⟩
  obtain ⟨u, hu, z, hz, huz⟩ := Submodule.mem_sup.mp
    ((Classical.choose_spec hcomp).2.codisjoint.eq_top ▸ Submodule.mem_top :
      x₀ 0 ∈ intUnstableSubspace A (Set.Iic 0) 0 ⊔ iicCompl hcomp)
  rw [mem_intUnstableSubspace_Iic_zero_iff le_rfl] at hu
  rcases hu with ⟨w, ⟨Mw, hMw⟩, hw0, hwstep⟩
  let xf : ℕ → X := fun k ↦ x₀ (-(k : ℤ)) - w (-(k : ℤ))
  have hxb : BddAbove (Set.range fun k ↦ ‖xf k‖) := ⟨M₀ + Mw, by
    rintro _ ⟨k, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add
      (hM₀ ⟨-(k : ℤ), Set.mem_Iic.mpr (by omega), rfl⟩)
      (hMw ⟨-(k : ℤ), Set.mem_Iic.mpr (by omega), rfl⟩))⟩
  refine ⟨bddSeqOfBdd hxb, by simpa [bddSeqOfBdd_apply, xf, hw0, ← huz] using hz, fun k ↦ ?_⟩
  simp only [bddSeqOfBdd_apply, xf, Nat.cast_add, Nat.cast_one]
  have h1 := hx₀ (-(k : ℤ) - 1) (Set.mem_Iio.mpr (by omega))
  have h2 := hwstep (-(k : ℤ)) (by omega)
  simp only [yZ, show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega, show -(k : ℤ) - 1 < 0 by omega,
    ↓reduceIte, neg_neg, Int.toNat_natCast] at h1
  rw [show -(k : ℤ) - 1 = -((k : ℤ) + 1) by omega] at h1 h2 ⊢
  rw [h1, h2, map_sub, add_sub_right_comm]

private noncomputable def iicSolCLM {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) : (ℕ →ᵇ X) →L[𝕜] (ℕ →ᵇ X) :=
  intStepSolCLM A (iicCompl hcomp) (Classical.choose_spec hcomp).1 0 (· + 1) id
    (fun k : ℕ ↦ -(k : ℤ) - 1)
    (fun y ↦ Classical.choose (exists_iicSol hadm hcomp y))
    (fun y ↦ Classical.choose_spec (exists_iicSol hadm hcomp y))
    fun y x hx0 hx ↦ by
      ext n; exact eq_iicSol huniq hcomp (bddAbove_range_norm_of_bcf x)
        (bddAbove_range_norm_of_bcf _) hx0 (Classical.choose_spec (exists_iicSol hadm hcomp y)).1
        hx (Classical.choose_spec (exists_iicSol hadm hcomp y)).2 n

private lemma iicSolCLM_spec {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) (y : ℕ →ᵇ X) :
    iicSolCLM hadm huniq hcomp y 0 ∈ iicCompl hcomp ∧
      ∀ k : ℕ, iicSolCLM hadm huniq hcomp y k =
        A (-(k : ℤ) - 1) (iicSolCLM hadm huniq hcomp y (k + 1)) + y k := by
  rw [iicSolCLM, intStepSolCLM_apply]; exact Classical.choose_spec (exists_iicSol hadm hcomp y)

private lemma eq_iicSolCLM {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) (y : ℕ →ᵇ X) {x : ℕ → X} (hb : BddAbove (Set.range fun n ↦ ‖x n‖))
    (hx0 : x 0 ∈ iicCompl hcomp) (hx : ∀ k : ℕ, x k = A (-(k : ℤ) - 1) (x (k + 1)) + y k)
    (n : ℕ) : x n = iicSolCLM hadm huniq hcomp y n :=
  eq_iicSol huniq hcomp hb (bddAbove_range_norm_of_bcf _) hx0
    (iicSolCLM_spec hadm huniq hcomp y).1 hx (iicSolCLM_spec hadm huniq hcomp y).2 n

private noncomputable def iicProj {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) (n : ℤ) : X →L[𝕜] X :=
  (evalBcfCLM (𝕜 := 𝕜) (-n).toNat).comp
    ((iicSolCLM hadm huniq hcomp).comp (singleBcfCLM (𝕜 := 𝕜) (-n).toNat))

private lemma iicProj_mem_range {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) {n : ℤ} (hn : n ≤ 0) (v : X) :
    intEvol A 0 n (iicProj hadm huniq hcomp n v) ∈ iicCompl hcomp := by
  let x := iicSolCLM hadm huniq hcomp (singleBcfCLM (𝕜 := 𝕜) (-n).toNat v)
  have hx0 : ∀ k ≤ (-n).toNat, x 0 = intEvol A 0 (-(k : ℤ)) (x k) := fun k hk ↦ by
    induction k with | zero => simp | succ k ih =>
      have hsk := (iicSolCLM_spec hadm huniq hcomp (singleBcfCLM (𝕜 := 𝕜) (-n).toNat v)).2 k
      simp only [singleBcfCLM_apply, show k ≠ (-n).toNat by omega, ↓reduceIte, add_zero] at hsk
      have hev := intEvol_add_one_right A (by omega : -(k : ℤ) - 1 + 1 ≤ 0)
      rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by omega] at hev
      rw [ih (by omega), hsk, Nat.cast_add, Nat.cast_one, neg_add, ← sub_eq_add_neg,
        ← ContinuousLinearMap.comp_apply, hev]
  have h0 := hx0 (-n).toNat le_rfl
  rw [show -(((-n).toNat : ℕ) : ℤ) = n by omega] at h0
  change intEvol A 0 n (x (-n).toNat) ∈ iicCompl hcomp
  rw [← h0]; exact (iicSolCLM_spec hadm huniq hcomp (singleBcfCLM (𝕜 := 𝕜) (-n).toNat v)).1

private lemma iicProj_eq_self_of_mem {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) {n : ℤ} (hn : n ≤ 0) {v : X} (hv : intEvol A 0 n v ∈ iicCompl hcomp) :
    iicProj hadm huniq hcomp n v = v := by
  let x : ℕ → X := fun k ↦ if k ≤ (-n).toNat then intEvol A (-(k : ℤ)) n v else 0
  have hx := eq_iicSolCLM hadm huniq hcomp (singleBcfCLM (𝕜 := 𝕜) (-n).toNat v) (x := x)
    (bddAbove_of_eq_zero_gt x (-n).toNat fun k hk ↦ by simp [x, not_le.mpr hk])
    (by simpa [x] using hv) (fun k ↦ by
      dsimp only [x]; rw [singleBcfCLM_apply]
      rcases lt_trichotomy k (-n).toNat with hk | rfl | hk
      · have hev := DFunLike.congr_fun
          (intEvol_add_one_left A (by omega : n ≤ -(k : ℤ) - 1)) v
        rw [ContinuousLinearMap.comp_apply, show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by omega] at hev
        simp [hk.le, show k + 1 ≤ (-n).toNat by omega, hk.ne, Nat.cast_add, Nat.cast_one,
          show -((k : ℤ) + 1) = -(k : ℤ) - 1 by omega, hev]
      · simp [show ¬ (-n).toNat + 1 ≤ (-n).toNat by omega, max_eq_left (by omega : 0 ≤ -n)]
      · simp [show ¬ k ≤ (-n).toNat by omega, show ¬ k + 1 ≤ (-n).toNat by omega, hk.ne'])
    (-n).toNat
  change iicSolCLM hadm huniq hcomp (singleBcfCLM (𝕜 := 𝕜) (-n).toNat v) (-n).toNat = v
  rw [← hx]; simp [x, max_eq_left (by omega : 0 ≤ -n)]

private lemma isIdempotentElem_iicProj {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) {n : ℤ} (hn : n ≤ 0) : IsIdempotentElem (iicProj hadm huniq hcomp n) := by
  rw [IsIdempotentElem]; ext v
  exact iicProj_eq_self_of_mem hadm huniq hcomp hn (iicProj_mem_range hadm huniq hcomp hn v)

private lemma range_iicProj_eq {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) {n : ℤ} (hn : n ≤ 0) :
    LinearMap.range (iicProj hadm huniq hcomp n : X →ₗ[𝕜] X) =
      (iicCompl hcomp).comap ((intEvol A 0 n : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
  ext v; exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ iicProj_mem_range hadm huniq hcomp hn u,
    fun hv ↦ ⟨v, iicProj_eq_self_of_mem hadm huniq hcomp hn hv⟩⟩

private lemma id_sub_iicProj_mem_unstable {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) {n : ℤ} (hn : n ≤ 0) (v : X) :
    (ContinuousLinearMap.id 𝕜 X - iicProj hadm huniq hcomp n) v ∈
      intUnstableSubspace A (Set.Iic 0) n := by
  let x := iicSolCLM hadm huniq hcomp (singleBcfCLM (𝕜 := 𝕜) (-n).toNat v)
  let z : ℤ → X := fun m ↦ if m < n then -(x (-m).toNat) else v - x (-n).toNat
  rw [mem_intUnstableSubspace_Iic_zero_iff hn]
  refine ⟨z, ⟨max ‖x‖ ‖v - x (-n).toNat‖, ?_⟩, by simp [z]; rfl, ?_⟩
  · rintro _ ⟨m, _, rfl⟩; dsimp only [z]
    split_ifs <;> [exact le_max_of_le_left (by simpa using x.norm_coe_le_norm (-m).toNat);
      exact le_max_of_le_right le_rfl]
  · rw [forall_le_step_sub_one_iff_forall_lt]; intro k hkn
    by_cases hkn1 : k + 1 < n
    · have hsk := (iicSolCLM_spec hadm huniq hcomp (singleBcfCLM (𝕜 := 𝕜) (-n).toNat v)).2
        (-(k + 1)).toNat
      have hne : (-(k + 1)).toNat ≠ (-n).toNat := by omega
      rw [singleBcfCLM_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero,
        show -(((-(k + 1)).toNat : ℕ) : ℤ) - 1 = k by omega,
        show (-(k + 1)).toNat + 1 = (-k).toNat by omega] at hsk
      dsimp only [z]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), map_neg, hsk]
    · have hkeq : k = n - 1 := by omega
      subst hkeq
      have hsk := (iicSolCLM_spec hadm huniq hcomp (singleBcfCLM (𝕜 := 𝕜) (-n).toNat v)).2
        (-n).toNat
      rw [singleBcfCLM_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        show -(((-n).toNat : ℕ) : ℤ) - 1 = n - 1 by omega,
        show (-n).toNat + 1 = (-(n - 1)).toNat by omega] at hsk
      dsimp only [z]
      rw [show n - 1 + 1 = n by omega, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl n)),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : n - 1 < n) h), map_neg, hsk]; abel

private lemma iicProj_eq_zero_of_unstable {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) {n : ℤ} (hn : n ≤ 0) {v : X}
    (hv : v ∈ intUnstableSubspace A (Set.Iic 0) n) : iicProj hadm huniq hcomp n v = 0 := by
  rw [mem_intUnstableSubspace_Iic_zero_iff hn] at hv; rcases hv with ⟨z, ⟨M, hM⟩, hzn, hzstep⟩
  let x : ℕ → X := fun k ↦ if (-n).toNat < k then -(z (-(k : ℤ))) else 0
  have hbdd := bddAbove_range_if (fun k : ℕ ↦ (-n).toNat < k) (fun k : ℕ ↦ -(z (-(k : ℤ))))
    fun k hk ↦ by rw [norm_neg]; exact hM ⟨-(k : ℤ), Set.mem_Iic.mpr (by omega), rfl⟩
  have hx := eq_iicSolCLM hadm huniq hcomp (singleBcfCLM (𝕜 := 𝕜) (-n).toNat v) (x := x) hbdd
    (by simp [x, (iicCompl hcomp).zero_mem]) (fun k ↦ by
      dsimp only [x]; rw [singleBcfCLM_apply]
      rcases lt_trichotomy k (-n).toNat with hk | rfl | hk
      · simp [show ¬ (-n).toNat < k by omega, show ¬ (-n).toNat < k + 1 by omega, hk.ne]
      · have hz := hzstep n le_rfl
        rw [ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (-n).toNat < (-n).toNat + 1) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.cast_add, Nat.cast_one,
          show -(((-n).toNat : ℕ) : ℤ) - 1 = n - 1 by omega,
          show -((((-n).toNat : ℕ) : ℤ) + 1) = n - 1 by omega, map_neg, ← hz, hzn]; abel
      · have hz := hzstep (-(k : ℤ)) (by omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (-n).toNat < k + 1) h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk.ne'), add_zero, Nat.cast_add, Nat.cast_one,
          show -((k : ℤ) + 1) = -(k : ℤ) - 1 by omega, map_neg, hz]) (-n).toNat
  change iicSolCLM hadm huniq hcomp (singleBcfCLM (𝕜 := 𝕜) (-n).toNat v) (-n).toNat = 0
  rw [← hx]; simp [x]

private lemma ker_iicProj_eq {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) {n : ℤ} (hn : n ≤ 0) :
    LinearMap.ker (iicProj hadm huniq hcomp n : X →ₗ[𝕜] X) =
      intUnstableSubspace A (Set.Iic 0) n := by
  ext v; refine ⟨fun hv ↦ ?_,
    fun hv ↦ LinearMap.mem_ker.mpr (iicProj_eq_zero_of_unstable hadm huniq hcomp hn hv)⟩
  have hv0 : iicProj hadm huniq hcomp n v = 0 := LinearMap.mem_ker.mp hv
  simpa [hv0] using id_sub_iicProj_mem_unstable hadm huniq hcomp hn v

/-- Automatic closedness of the unstable subspace on `Set.Iic 0` under backward admissibility,
closed complementation, and uniqueness of bounded backward solutions vanishing at `0`. -/
theorem isClosed_intUnstableSubspace_zero_of_admissible {A : ℤ → X →L[𝕜] X}
    (hadm : ∀ y : ℤ → X, BddAbove ((fun n ↦ ‖y n‖) '' Set.Iio 0) →
      ∃ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Iic 0) ∧
        ∀ n ∈ Set.Iio (0 : ℤ), x (n + 1) = A n (x n) + y n)
    (hcomp : PaperLib.Submodule.HasClosedComplement (intUnstableSubspace A (Set.Iic 0) 0))
    (huniq : ∀ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Iic 0) → x 0 = 0 →
      (∀ n ≤ (0 : ℤ), x n = A (n - 1) (x (n - 1))) → ∀ n ≤ (0 : ℤ), x n = 0) :
    IsClosed (intUnstableSubspace A (Set.Iic 0) 0 : Set X) :=
  ker_iicProj_eq hadm huniq hcomp le_rfl ▸ (iicProj hadm huniq hcomp 0).isClosed_ker

private lemma iicProj_comm_step {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) {n : ℤ} (hn : n < 0) :
    (A n).comp (iicProj hadm huniq hcomp n) = (iicProj hadm huniq hcomp (n + 1)).comp (A n) :=
  comm_step_of_range_ker (isIdempotentElem_iicProj hadm huniq hcomp hn.le)
    (isIdempotentElem_iicProj hadm huniq hcomp (by omega))
    (by rw [range_iicProj_eq hadm huniq hcomp hn.le, range_iicProj_eq hadm huniq hcomp (by omega)]
        intro v hv; change intEvol A 0 (n + 1) (A n v) ∈ iicCompl hcomp
        rw [← ContinuousLinearMap.comp_apply, intEvol_add_one_right A (by omega)]; exact hv)
    (by rw [ker_iicProj_eq hadm huniq hcomp hn.le, ker_iicProj_eq hadm huniq hcomp (by omega)]
        exact fun v hv ↦ step_mem_intUnstableSubspace hv)

private lemma iicProj_isIntKerIso_step {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) {n : ℤ} (hn : n < 0) :
    IsIntKerIso (A n) (iicProj hadm huniq hcomp n) (iicProj hadm huniq hcomp (n + 1)) := by
  rw [isIntKerIso_iff_bijOn, ker_iicProj_eq hadm huniq hcomp hn.le,
    ker_iicProj_eq hadm huniq hcomp (by omega)]
  refine ⟨fun v hv ↦ step_mem_intUnstableSubspace hv, fun v₁ hv₁ v₂ hv₂ heq ↦ ?_,
    fun w hw ↦ exists_preimage_intUnstableSubspace (fun k hk ↦ Set.mem_Iic.mpr (by omega)) hw⟩
  obtain ⟨z', ⟨M, hM⟩, hzn, hz0, hzstep⟩ := exists_zero_tail_intUnstableSubspace
    (fun k hk ↦ Set.mem_Iic.mpr (by omega)) (Submodule.sub_mem _ hv₁ hv₂)
    (by rw [map_sub, heq, sub_self])
  have hbdd : BddAbove ((fun k ↦ ‖z' k‖) '' Set.Iic 0) := ⟨max 0 M, by
    rintro _ ⟨k, _, rfl⟩; by_cases hk : k ≤ n
    · exact le_max_of_le_right (hM ⟨k, hk, rfl⟩)
    · simp [hz0 k (not_le.mp hk)]⟩
  exact sub_eq_zero.mp (hzn ▸ huniq z' hbdd (hz0 0 (by omega))
    ((forall_le_step_sub_one_iff_forall_lt A z' 0).mpr fun k _ ↦ hzstep k) n hn.le)

end IicClosed

section IicDichotomy

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

private lemma iic_forward_decay {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) {M : ℝ} (hM : 1 < M) (hΓ : ‖iicSolCLM hadm huniq hcomp‖ ≤ M)
    {m n : ℤ} (hm : m ≤ 0) (hnm : n ≤ m) (v : X) :
    ‖((intEvol A m n).comp (iicProj hadm huniq hcomp n)) v‖ ≤
      M ^ 2 * Real.exp (-Real.log (1 + 1 / M) * ((m : ℝ) - (n : ℝ))) * ‖v‖ := by
  let w₀ := iicProj hadm huniq hcomp n v
  have hw₀_le : ‖w₀‖ ≤ M * ‖v‖ := ((iicProj hadm huniq hcomp n).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right
      ((norm_eval_comp_single_le (iicSolCLM hadm huniq hcomp) (-n).toNat (-n).toNat).trans hΓ)
      (norm_nonneg v))
  have hw₀_rng : intEvol A 0 n w₀ ∈ iicCompl hcomp :=
    iicProj_mem_range hadm huniq hcomp (hnm.trans hm) v
  simpa [ContinuousLinearMap.comp_apply, sq] using
    intEvol_norm_le_of_perronTest (iicSolCLM hadm huniq hcomp) (fun k : ℕ ↦ -(k : ℤ) - 1) A w₀ v
      hnm hM (by linarith) hΓ hw₀_le fun m' _ C₀ y yB x _ hyB hx_lt hx_step hx_ge ↦
      ⟨(-(n + (m' : ℤ))).toNat, by
        have hxbdd := bddAbove_of_eq_zero_gt (fun k : ℕ ↦ x (-(k : ℤ))) (-n).toNat fun k hk ↦
          hx_lt _ (by omega)
        have hx0 : x 0 ∈ iicCompl hcomp := by
          rcases lt_or_ge 0 n with hn0 | hn0
          · rw [hx_lt 0 hn0]; exact (iicCompl hcomp).zero_mem
          · rcases hx_ge 0 hn0 with ⟨c, _, _, hxc⟩
            rw [hxc]; exact (iicCompl hcomp).smul_mem _ hw₀_rng
        have hx := eq_iicSolCLM hadm huniq hcomp yB hxbdd hx0
          (fun k ↦ by
            have hst := hx_step (-(k : ℤ) - 1)
            rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by omega, ← hyB k] at hst
            simpa [Nat.cast_add, Nat.cast_one, show -((k : ℤ) + 1) = -(k : ℤ) - 1 by omega]
              using hst)
          (-(n + (m' : ℤ))).toNat
        have heq : -(((-(n + (m' : ℤ))).toNat : ℕ) : ℤ) = n + (m' : ℤ) := by omega
        rw [heq] at hx; exact hx⟩

private lemma iic_backward_decay {A : ℤ → X →L[𝕜] X} (hadm : IicAdm A) (huniq : IicUniq A)
    (hcomp : IicComp A) {M : ℝ} (hM : 1 < M) (hΓ : ‖iicSolCLM hadm huniq hcomp‖ ≤ M)
    {m n : ℤ} (hn : n ≤ 0) (hmn : m ≤ n) (v : X) :
    ‖intEvolBack A (iicProj hadm huniq hcomp) m n v‖ ≤
      M * (1 + 1 / M) * (1 + M) *
        Real.exp (-Real.log (1 + 1 / M) * ((n : ℝ) - (m : ℝ))) * ‖v‖ := by
  let P := iicProj hadm huniq hcomp
  have hm : m ≤ 0 := hmn.trans hn
  have hPidem : ∀ k ∈ Set.Iic (0 : ℤ), IsIdempotentElem (P k) :=
    fun k hk ↦ isIdempotentElem_iicProj hadm huniq hcomp hk
  have hker_v : (ContinuousLinearMap.id 𝕜 X - P n) v ∈ intUnstableSubspace A (Set.Iic 0) n := by
    rw [← ker_iicProj_eq hadm huniq hcomp hn]; exact clm_id_sub_mem_ker (hPidem n hn) v
  rw [mem_intUnstableSubspace_Iic_zero_iff hn] at hker_v
  rcases hker_v with ⟨z, ⟨B, hB⟩, hzn, hzstep⟩
  have hzm_ker : P m (z m) = 0 := LinearMap.mem_ker.mp <| by
    dsimp only [P]
    rw [ker_iicProj_eq hadm huniq hcomp hm, mem_intUnstableSubspace_Iic_zero_iff hm]
    exact ⟨z, ⟨B, fun _ ⟨k, (hk : k ≤ m), h⟩ ↦ hB ⟨k, hk.trans hmn, h⟩⟩, rfl,
      fun k (hk : k ≤ m) ↦ hzstep k (hk.trans hmn)⟩
  have hPn_le : ‖P n‖ ≤ M :=
    (norm_eval_comp_single_le (iicSolCLM hadm huniq hcomp) (-n).toNat (-n).toNat).trans hΓ
  exact intEvolBack_norm_le_of_perronTest Set.ordConnected_Iic (iicSolCLM hadm huniq hcomp)
    (Set.Iio 0) (fun k : ℕ ↦ -(k : ℤ) - 1) hPidem
    (fun k hk ↦ iicProj_isIntKerIso_step hadm huniq hcomp (by simpa [stepDomain_Iic] using hk))
    hm hn hmn hM (by linarith) hΓ v hzm_ker hzn (hzn ▸ norm_id_sub_apply_le hPn_le v)
    (fun k _ hkn ↦ Set.mem_Iio.mpr (hkn.trans_le hn))
    (fun k ↦ Set.mem_Iio.mpr (by omega))
    (fun k _ hkn ↦ by simpa [add_sub_cancel_right] using hzstep (k + 1) (by omega))
    fun m' _ c₀ hc₀ y yB x _ _ hx_ge hx_le hx_step ↦ ⟨(-(m + (m' : ℤ))).toNat, by
      let F := ∑ k ∈ Finset.Icc m 0, ‖x k‖
      have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hxbdd : BddAbove (Set.range fun k : ℕ ↦ ‖x (-(k : ℤ))‖) :=
        ⟨max 0 (c₀ * max 0 B) + F, by
          rintro _ ⟨k, rfl⟩; dsimp only
          by_cases hk : -(k : ℤ) ≤ m
          · rw [hx_le _ hk, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc₀]
            exact (mul_le_mul_of_nonneg_left
              (le_trans (hB ⟨-(k : ℤ), hk.trans hmn, rfl⟩) (le_max_right 0 B)) hc₀).trans
              ((le_max_right 0 _).trans (le_add_of_nonneg_right hF0))
          · exact (Finset.single_le_sum (s := Finset.Icc m 0) (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_Icc.mpr ⟨(not_le.mp hk).le, by omega⟩)).trans
              (le_add_of_nonneg_left (le_max_left _ _))⟩
      have hx0 : x 0 ∈ iicCompl hcomp := by
        rw [hx_ge 0 (by omega)]; exact (iicCompl hcomp).zero_mem
      have hx := eq_iicSolCLM hadm huniq hcomp yB hxbdd hx0
        (fun k ↦ by
          have hst := hx_step k
          rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hst
          simpa [Nat.cast_add, Nat.cast_one, show -((k : ℤ) + 1) = -(k : ℤ) - 1 by omega]
            using hst)
        (-(m + (m' : ℤ))).toNat
      have heq : -(((-(m + (m' : ℤ))).toNat : ℕ) : ℤ) = m + (m' : ℤ) := by omega
      rw [heq] at hx; exact hx⟩

/-- Half-line backward admissibility characterization (Henry 1994, Corollary 1.11): `A` admits a
uniform exponential dichotomy on `Set.Iic 0` if and only if `A` is backward-admissible on
`Set.Iic 0`, bounded backward homogeneous solutions vanishing at `0` vanish identically,
`intUnstableSubspace A (Set.Iic 0) 0` is closed, and `intUnstableSubspace A (Set.Iic 0) 0`
admits a closed complement. -/
theorem hasIntExpDichotomy_Iic_zero_iff_admissible_closed {A : ℤ → X →L[𝕜] X} :
    HasIntExpDichotomy (Set.Iic 0) A ↔
      (∀ y : ℤ → X, BddAbove ((fun n ↦ ‖y n‖) '' Set.Iio 0) →
        ∃ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Iic 0) ∧
          ∀ n ∈ Set.Iio (0 : ℤ), x (n + 1) = A n (x n) + y n) ∧
      (∀ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Iic 0) → x 0 = 0 →
        (∀ n ≤ (0 : ℤ), x n = A (n - 1) (x (n - 1))) → ∀ n ≤ (0 : ℤ), x n = 0) ∧
      IsClosed (intUnstableSubspace A (Set.Iic 0) 0 : Set X) ∧
      PaperLib.Submodule.HasClosedComplement (intUnstableSubspace A (Set.Iic 0) 0) := by
  constructor
  · rintro ⟨P, K, α, hd⟩
    refine ⟨fun y hy ↦ ?_,
      fun x hbdd hx0 hxstep n hn ↦ eq_zero_of_bdd_homog_le Set.ordConnected_Iic ⟨P, K, α, hd⟩
        (Set.mem_Iic.mpr le_rfl) (fun N ↦ ⟨min N 0, min_le_right N 0, min_le_left _ _⟩)
        (by convert hbdd using 2; ext; simp)
        hx0 (fun k _ hkm ↦ (forall_le_step_sub_one_iff_forall_lt A x 0).mp hxstep k hkm)
        n hn hn, ?_, ?_⟩
    · rcases hy with ⟨M₀, hM₀⟩; let M := max 0 M₀
      have hMy : ∀ j ∈ stepDomain (Set.Iic (0 : ℤ)), ‖y j‖ ≤ M := fun j hj ↦
        le_max_of_le_right (hM₀ ⟨j, by simpa [stepDomain_Iic] using hj, rfl⟩)
      exact ⟨intGreenSol (Set.Iic 0) A P y, bddAbove_intGreenSol hd (le_max_left 0 M₀) hMy,
        fun n hn ↦ intGreenSol_step Set.ordConnected_Iic hd (le_max_left 0 M₀) hMy
          (by simpa [stepDomain_Iic] using hn)⟩
    · rw [← ker_proj_zero_eq_intUnstableSubspace_Iic hd]; exact (P 0).isClosed_ker
    · rw [← ker_proj_zero_eq_intUnstableSubspace_Iic hd]
      exact ⟨LinearMap.range (P 0 : X →ₗ[𝕜] X),
        isClosed_range_of_isIdempotentElem (hd.idempotent (Set.mem_Iic.mpr le_rfl)),
        (isCompl_range_ker_of_isIdempotentElem (hd.idempotent (Set.mem_Iic.mpr le_rfl))).symm⟩
  · rintro ⟨hadm, huniq, _, hcomp⟩
    let M : ℝ := max 2 ‖iicSolCLM hadm huniq hcomp‖
    have hM : 1 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact hasIntExpDichotomy_of_decay (by positivity)
      (Real.log_pos (lt_add_of_pos_right 1 (by positivity)))
      (fun n hn ↦ isIdempotentElem_iicProj hadm huniq hcomp hn)
      (fun n hn ↦ ⟨iicProj_comm_step hadm huniq hcomp (by simpa [stepDomain_Iic] using hn),
        iicProj_isIntKerIso_step hadm huniq hcomp (by simpa [stepDomain_Iic] using hn)⟩)
      (fun m hm n _ hnm v ↦ iic_forward_decay hadm huniq hcomp hM (le_max_right _ _) hm hnm v)
      (fun m _ n hn hmn v ↦ iic_backward_decay hadm huniq hcomp hM (le_max_right _ _) hn hmn v)

/-- Half-line backward admissibility characterization on `Set.Iic 0`, dropping the redundant
closedness hypothesis via `isClosed_intUnstableSubspace_zero_of_admissible`. -/
theorem hasIntExpDichotomy_Iic_zero_iff_admissible {A : ℤ → X →L[𝕜] X} :
    HasIntExpDichotomy (Set.Iic 0) A ↔
      (∀ y : ℤ → X, BddAbove ((fun n ↦ ‖y n‖) '' Set.Iio 0) →
        ∃ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Iic 0) ∧
          ∀ n ∈ Set.Iio (0 : ℤ), x (n + 1) = A n (x n) + y n) ∧
      (∀ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Iic 0) → x 0 = 0 →
        (∀ n ≤ (0 : ℤ), x n = A (n - 1) (x (n - 1))) → ∀ n ≤ (0 : ℤ), x n = 0) ∧
      PaperLib.Submodule.HasClosedComplement (intUnstableSubspace A (Set.Iic 0) 0) :=
  hasIntExpDichotomy_Iic_zero_iff_admissible_closed.trans
    ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩,
     fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, isClosed_intUnstableSubspace_zero_of_admissible h1 h4 h2, h4⟩⟩

end IicDichotomy

end IicAdmissibility

end PaperLib.Dynamics
