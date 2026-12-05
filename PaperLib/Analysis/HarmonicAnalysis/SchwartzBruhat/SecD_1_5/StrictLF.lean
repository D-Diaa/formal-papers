module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Strict LF-Spaces, Dieudonné--Schwartz Theorems, and the Vogt--Palamodov Resolution

Locally convex theory of strict inductive sequences (strict LF-spaces), countable locally convex
direct sums, and the topologically exact Vogt--Palamodov resolution `(D.1.5.5)`--`(D.1.5.6)`:
inf-convolution seminorm extension, step embeddings, closed ranges, Hausdorffness,
Dieudonné--Schwartz regularity, Montel compactness, sequential completeness, bornological/barrelled
permanence, `WithSeminorms` for `DirectSum ℕ E`, topological exactness of
`0 → ⨁ E_m —σ→ ⨁ E_m —q→ L → 0`, and a witness on `EuclideanSpace ℂ (Fin (m + 1))` into `ℕ →₀ ℂ`.

## Main declarations

- `Seminorm.exists_continuous_comp_eq_of_isEmbedding`,
  `Seminorm.exists_continuous_comp_eq_zero_and_pos_of_isClosed_range`
- `LocallyConvex.strictLFTopology`, `LocallyConvex.iterTransition`,
  `LocallyConvex.exists_continuous_seminorm_comp_eq_of_strict`,
  `LocallyConvex.isEmbedding_incl_of_strict`, `LocallyConvex.isClosed_range_incl_of_strict`,
  `LocallyConvex.t2Space_of_strict`, `LocallyConvex.isVonNBounded_iff_exists_eq_image_of_strict`,
  `LocallyConvex.isVonNBounded_iff_exists_subset_image_of_strict`,
  `LocallyConvex.isCompact_of_isClosed_isVonNBounded_of_strict`,
  `LocallyConvex.exists_step_and_tendsto_of_cauchySeq_of_strict`,
  `LocallyConvex.bornologicalSpace_of_strict`, `LocallyConvex.barrelledSpace_of_strict`
- `LocallyConvex.LocallyConvexDirectSum`, `LocallyConvex.directSumTopology`,
  `LocallyConvex.directSumSeminorm`, `LocallyConvex.directSumSeminormFamily`,
  `LocallyConvex.withSeminorms_directSumTopology`, `LocallyConvex.t2Space_directSumTopology`,
  `LocallyConvex.locallyConvexSpace_directSumTopology`,
  `LocallyConvex.continuousSMul_directSumTopology`, `LocallyConvex.continuous_lof`,
  `LocallyConvex.continuous_proj`
- `LocallyConvex.inductiveQuotientMap`, `LocallyConvex.inductiveShiftMap`,
  `LocallyConvex.inductiveShiftInv`, `LocallyConvex.inductiveShiftMap_injective`,
  `LocallyConvex.inductiveQuotientMap_surjective`, `LocallyConvex.inductiveShiftInv_comp_shift`,
  `LocallyConvex.shift_comp_inductiveShiftInv`,
  `LocallyConvex.range_inductiveShiftMap_eq_ker_inductiveQuotientMap`,
  `LocallyConvex.isOpenQuotientMap_inductiveQuotientMap`,
  `LocallyConvex.continuous_inductiveShiftInv`, `LocallyConvex.inductiveShiftEquivKer`,
  `LocallyConvex.isEmbedding_inductiveShiftMap`, `LocallyConvex.isClosed_range_inductiveShiftMap`,
  `LocallyConvex.topologicallyExact_strictLF_resolution`
- `LocallyConvex.zeroPadCLM`, `LocallyConvex.finEuclideanToFinsupp`,
  `LocallyConvex.topologicallyExact_finsuppStrictLF_resolution`

## Source correspondence

Strict inductive limits, Dieudonné--Schwartz regularity, and the topologically exact
Vogt--Palamodov resolution `(D.1.5.5)`--`(D.1.5.6)` for countable strict inductive systems.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder DirectSum NNReal Pointwise Uniformity

/-! ### Part 1: Inf-convolution seminorm extension across a linear topological embedding -/

namespace Seminorm
section InfConvolution
variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

private lemma bddBelow_infConv (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) (y : F) :
    BddBelow (Set.range fun x : E ↦ p x + r (y - T x)) :=
  ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ add_nonneg (apply_nonneg p x) (apply_nonneg r _)⟩

private noncomputable def infConv (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) :
    Seminorm 𝕜 F :=
  let S (y : F) : Set ℝ := Set.range fun x : E ↦ p x + r (y - T x)
  have hne (y : F) : (S y).Nonempty := ⟨p 0 + r (y - T 0), 0, rfl⟩
  let q (y : F) : ℝ := sInf (S y)
  have hq_le (y : F) (x : E) : q y ≤ p x + r (y - T x) :=
    csInf_le (bddBelow_infConv T p r y) ⟨x, rfl⟩
  have hq_zero : q 0 = 0 := le_antisymm ((hq_le 0 0).trans_eq (by simp))
    (le_csInf (hne 0) fun _ ⟨x, hx⟩ ↦ hx ▸ add_nonneg (apply_nonneg p x) (apply_nonneg r _))
  have hq_add (y₁ y₂ : F) : q (y₁ + y₂) ≤ q y₁ + q y₂ := by
    have hstep (x₁ : E) : q (y₁ + y₂) - (p x₁ + r (y₁ - T x₁)) ≤ q y₂ :=
      le_csInf (hne y₂) fun _ ⟨x₂, hx₂⟩ ↦ by
        subst hx₂
        have h3 : r (y₁ + y₂ - T (x₁ + x₂)) ≤ r (y₁ - T x₁) + r (y₂ - T x₂) := by
          rw [map_add, show y₁ + y₂ - (T x₁ + T x₂) = (y₁ - T x₁) + (y₂ - T x₂) by abel]
          exact map_add_le_add r _ _
        linarith [hq_le (y₁ + y₂) (x₁ + x₂), map_add_le_add p x₁ x₂]
    have hstep' : q (y₁ + y₂) - q y₂ ≤ q y₁ :=
      le_csInf (hne y₁) fun _ ⟨x₁, hx₁⟩ ↦ hx₁ ▸ by linarith [hstep x₁]
    linarith
  have hq_smul (c : 𝕜) (y : F) : q (c • y) ≤ ‖c‖ * q y := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp [hq_zero]
    · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← div_le_iff₀' hcn]
      refine le_csInf (hne y) fun _ ⟨x, hx⟩ ↦ ?_
      subst hx; rw [div_le_iff₀' hcn]
      calc q (c • y) ≤ p (c • x) + r (c • y - T (c • x)) := hq_le (c • y) (c • x)
        _ = ‖c‖ * (p x + r (y - T x)) := by
            rw [T.map_smul, ← smul_sub, map_smul_eq_mul, map_smul_eq_mul, mul_add]
  Seminorm.ofSMulLE q hq_zero hq_add hq_smul

private lemma infConv_le (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) :
    infConv T p r ≤ r := fun y ↦ by
  change sInf (Set.range fun x : E ↦ p x + r (y - T x)) ≤ r y
  exact (csInf_le (bddBelow_infConv T p r y) ⟨0, rfl⟩).trans_eq (by simp)

private lemma infConv_comp_eq (T : E →ₗ[𝕜] F) {p : Seminorm 𝕜 E} {r : Seminorm 𝕜 F}
    (hpr : p ≤ r.comp T) : (infConv T p r).comp T = p := by
  ext x₀; change sInf (Set.range fun x : E ↦ p x + r (T x₀ - T x)) = p x₀
  refine le_antisymm ((csInf_le (bddBelow_infConv T p r (T x₀)) ⟨x₀, rfl⟩).trans_eq (by simp))
    (le_csInf ⟨p 0 + r (T x₀ - T 0), 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ ?_)
  subst hx
  calc p x₀ = p (x + (x₀ - x)) := by rw [add_sub_cancel]
    _ ≤ p x + p (x₀ - x) := map_add_le_add p x (x₀ - x)
    _ ≤ p x + r (T (x₀ - x)) := by gcongr; exact hpr (x₀ - x)
    _ = p x + r (T x₀ - T x) := by rw [map_sub]

/-- **Inf-convolution seminorm extension**: every continuous seminorm `p` on `E` extends across a
linear topological embedding `T : E →L[𝕜] F` to a continuous seminorm `q` with `q ∘ T = p`. -/
theorem exists_continuous_comp_eq_of_isEmbedding [TopologicalSpace E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [LocallyConvexSpace ℝ F] (T : E →L[𝕜] F) (hT : Topology.IsEmbedding T) {p : Seminorm 𝕜 E}
    (hp : Continuous p) : ∃ q : Seminorm 𝕜 F, Continuous q ∧ q.comp T.toLinearMap = p := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 F := LocallyConvexSpace.of_real
  let _ : PolynormableSpace 𝕜 F := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨r, hr_cont, hpr⟩ := Seminorm.exists_le_comp_of_isInducing hp hT.isInducing
  exact ⟨infConv T.toLinearMap p r, Seminorm.continuous_of_le hr_cont
    (infConv_le T.toLinearMap p r), infConv_comp_eq T.toLinearMap hpr⟩

/-- **Closed-range seminorm separation**: if `T : E →L[𝕜] F` has closed range and
`y ∉ Set.range T`, there exists a continuous seminorm `s` vanishing on `Set.range T` with
`0 < s y`. -/
theorem exists_continuous_comp_eq_zero_and_pos_of_isClosed_range [TopologicalSpace E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [LocallyConvexSpace ℝ F] (T : E →L[𝕜] F) (hclosed : IsClosed (Set.range T)) {y : F}
    (hy : y ∉ Set.range T) :
    ∃ s : Seminorm 𝕜 F, Continuous s ∧ (∀ x : E, s (T x) = 0) ∧ 0 < s y := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 F := LocallyConvexSpace.of_real
  let _ : PolynormableSpace 𝕜 F := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨r, hr_cont, hr_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 F).mem_iff.mp
    ((continuous_const_add y).continuousAt.preimage_mem_nhds
      (by simpa using hclosed.isOpen_compl.mem_nhds hy))
  have hge (x : E) : (1 : ℝ) ≤ r (y - T x) := by
    by_contra! hlt
    exact hr_sub (by rwa [Seminorm.mem_ball_zero, ← neg_sub, map_neg_eq_map])
      ⟨x, (add_sub_cancel y (T x)).symm⟩
  refine ⟨infConv T.toLinearMap 0 r,
    Seminorm.continuous_of_le hr_cont (infConv_le T.toLinearMap 0 r), fun x ↦ ?_,
    lt_of_lt_of_le one_pos (le_csInf ⟨0 + r (y - T 0), 0, rfl⟩ fun _ ⟨x, hx⟩ ↦
      hx ▸ by simpa using hge x)⟩
  simpa using DFunLike.congr_fun
    (infConv_comp_eq T.toLinearMap (p := 0) (r := r) (fun u ↦ apply_nonneg r (T u))) x

end InfConvolution
end Seminorm

/-! ### Part 2: Strict inductive sequences and Dieudonné--Schwartz theorems -/

namespace LocallyConvex

private lemma polynormableSpace_of_lc {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X] : PolynormableSpace 𝕜 X :=
  have : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 X := LocallyConvexSpace.of_real
  LocallyConvexSpace.toPolynormableSpace

private lemma isVonNBounded_of_isInducing {𝕜 X Y : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] {f : X →ₗ[𝕜] Y}
    (hf : Topology.IsInducing f) {A : Set X} (hA : Bornology.IsVonNBounded 𝕜 (f '' A)) :
    Bornology.IsVonNBounded 𝕜 A := by
  intro U hU; rw [hf.nhds_eq_comap, map_zero] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU; obtain ⟨r, hr_pos, hr⟩ := (hA hV).exists_pos
  refine Absorbs.of_norm ⟨r, fun c hc x hx ↦ ?_⟩
  have hc_ne : c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr_pos hc)
  obtain ⟨v, hv, hcv⟩ := hr c hc (mem_image_of_mem f hx)
  refine ⟨c⁻¹ • x, hVU ?_, by dsimp only; rw [smul_inv_smul₀ hc_ne]⟩
  simpa [show f (c⁻¹ • x) = v by rw [map_smul, ← hcv, inv_smul_smul₀ hc_ne]] using hv

section IterTransition

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)] [∀ m, TopologicalSpace (E m)]

/-- Iterated transition map `E k →L[𝕜] E m` for `k ≤ m` along `j m : E m →L[𝕜] E (m + 1)`. -/
def iterTransition (j : ∀ m, E m →L[𝕜] E (m + 1)) {k : ℕ} : ∀ {m : ℕ}, k ≤ m → (E k →L[𝕜] E m)
  | m, h =>
    if hkm : k = m then hkm ▸ ContinuousLinearMap.id 𝕜 (E k)
    else match m, h, hkm with
      | 0, h, hkm => absurd (Nat.eq_zero_of_le_zero h) hkm
      | m + 1, h, hkm => (j m).comp (iterTransition j (Nat.le_of_lt_succ (lt_of_le_of_ne h hkm)))

@[simp] theorem iterTransition_refl (j : ∀ m, E m →L[𝕜] E (m + 1)) (k : ℕ) :
    iterTransition j (le_refl k) = ContinuousLinearMap.id 𝕜 (E k) := by rw [iterTransition]; simp

theorem iterTransition_succ (j : ∀ m, E m →L[𝕜] E (m + 1)) {k m : ℕ} (h : k ≤ m) :
    iterTransition j (Nat.le_succ_of_le h) = (j m).comp (iterTransition j h) := by
  rw [iterTransition]; simp [Nat.ne_of_lt (Nat.lt_succ_of_le h)]

@[simp] theorem iterTransition_step (j : ∀ m, E m →L[𝕜] E (m + 1)) (k : ℕ) :
    iterTransition j (Nat.le_succ k) = j k := by
  rw [iterTransition_succ j (le_refl k), iterTransition_refl, ContinuousLinearMap.comp_id]

theorem iterTransition_comp (j : ∀ m, E m →L[𝕜] E (m + 1)) {k l m : ℕ} (h₁ : k ≤ l) (h₂ : l ≤ m) :
    (iterTransition j h₂).comp (iterTransition j h₁) = iterTransition j (h₁.trans h₂) := by
  induction h₂ with
  | refl => rw [iterTransition_refl, ContinuousLinearMap.id_comp]
  | @step n hn ih =>
    rw [iterTransition_succ j hn, ContinuousLinearMap.comp_assoc, ih,
      iterTransition_succ j (h₁.trans hn)]

theorem incl_iterTransition {L : Type*} [AddCommGroup L] [Module 𝕜 L]
    {j : ∀ m, E m →L[𝕜] E (m + 1)} {ι : ∀ m, E m →ₗ[𝕜] L}
    (hcompat : ∀ m, (ι (m + 1)).comp (j m).toLinearMap = ι m) {k m : ℕ} (h : k ≤ m) (v : E k) :
    ι m (iterTransition j h v) = ι k v := by
  induction h with
  | refl => simp
  | @step n hn ih =>
    rw [iterTransition_succ j hn, ContinuousLinearMap.comp_apply]
    simpa [LinearMap.comp_apply] using
      (DFunLike.congr_fun (hcompat n) (iterTransition j hn v)).trans ih

/-- Every iterated transition map of a strict inductive sequence is a topological embedding. -/
theorem isEmbedding_iterTransition {j : ∀ m, E m →L[𝕜] E (m + 1)}
    (hstrict : ∀ m, Topology.IsEmbedding (j m)) {k m : ℕ} (h : k ≤ m) :
    Topology.IsEmbedding (iterTransition j h) := by
  induction h with
  | refl => simpa using Topology.IsEmbedding.id
  | @step n hn ih => rw [iterTransition_succ j hn]; exact (hstrict n).comp ih

/-- Every iterated transition map of a closed-range strict inductive sequence has closed range. -/
theorem isClosed_range_iterTransition {j : ∀ m, E m →L[𝕜] E (m + 1)}
    (hstrict : ∀ m, Topology.IsEmbedding (j m)) (hclosed : ∀ m, IsClosed (Set.range (j m)))
    {k m : ℕ} (h : k ≤ m) : IsClosed (Set.range (iterTransition j h)) := by
  induction h with
  | refl => simp
  | @step n hn ih =>
    rw [iterTransition_succ j hn, ContinuousLinearMap.coe_comp, Set.range_comp]
    exact (⟨hstrict n, hclosed n⟩ : Topology.IsClosedEmbedding (j n)).isClosedMap _ ih

end IterTransition

section StrictInductive

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)] [∀ m, Module ℝ (E m)]
  [∀ m, IsScalarTower ℝ 𝕜 (E m)] [∀ m, TopologicalSpace (E m)]
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]

/-- Locally convex inductive limit topology on `L` generated by `ι m : E m →ₗ[𝕜] L`. -/
@[instance_reducible] noncomputable def strictLFTopology (ι : ∀ m, E m →ₗ[𝕜] L) :
    TopologicalSpace L := TauCeti.finalLocallyConvexTopology fun m ↦ (ι m).restrictScalars ℝ

/-- Every step inclusion is continuous into `strictLFTopology ι`. -/
theorem continuous_incl (ι : ∀ m, E m →ₗ[𝕜] L) (m : ℕ) :
    @Continuous (E m) L inferInstance (strictLFTopology ι) (ι m) :=
  TauCeti.FinalLocallyConvexTopology.continuous (fun n ↦ (ι n).restrictScalars ℝ) m

private theorem exists_continuous_seminorm_of_compatible_subseq [∀ m, IsTopologicalAddGroup (E m)]
    {j : ∀ m, E m →L[𝕜] E (m + 1)} {ι : ∀ m, E m →ₗ[𝕜] L}
    (hcompat : ∀ m, (ι (m + 1)).comp (j m).toLinearMap = ι m) (hinj : ∀ m, Injective (ι m))
    (hcover : ∀ x : L, ∃ m y, ι m y = x) (idx : ℕ → ℕ) (hidx : StrictMono idx)
    (q : ∀ k, Seminorm 𝕜 (E (idx k))) (hq_cont : ∀ k, Continuous (q k))
    (hq_compat : ∀ k, (q (k + 1)).comp
      (iterTransition j (hidx (Nat.lt_succ_self k)).le).toLinearMap = q k) :
    ∃ Q : Seminorm 𝕜 L, @Continuous L ℝ (strictLFTopology ι) _ Q ∧ ∀ k, Q.comp (ι (idx k)) = q k :=
  by
  have hq_iter : ∀ {a b : ℕ} (h : a ≤ b) (v : E (idx a)),
      q b (iterTransition j (hidx.monotone h) v) = q a v := fun {a b} h ↦ by
    induction h with
    | refl => intro v; simp
    | @step c hc ih =>
      intro v
      rw [show iterTransition j (hidx.monotone (Nat.le_succ_of_le hc)) v =
        iterTransition j (hidx (Nat.lt_succ_self c)).le (iterTransition j (hidx.monotone hc) v) by
        rw [← ContinuousLinearMap.comp_apply, iterTransition_comp]]
      exact (DFunLike.congr_fun (hq_compat c) _).trans (ih v)
  have hcover' (x : L) : ∃ k : ℕ, ∃ v : E (idx k), ι (idx k) v = x := by
    obtain ⟨m, u, rfl⟩ := hcover x
    exact ⟨m, iterTransition j (hidx.id_le m) u, incl_iterTransition hcompat (hidx.id_le m) u⟩
  let Qfun (x : L) : ℝ :=
    q (Classical.choose (hcover' x)) (Classical.choose (Classical.choose_spec (hcover' x)))
  have hQ_eval (k : ℕ) (v : E (idx k)) : Qfun (ι (idx k) v) = q k v := by
    set k' := Classical.choose (hcover' (ι (idx k) v))
    set v' := Classical.choose (Classical.choose_spec (hcover' (ι (idx k) v)))
    have hEq : iterTransition j (hidx.monotone (le_max_right k k')) v' =
        iterTransition j (hidx.monotone (le_max_left k k')) v := hinj (idx (max k k')) (by
      rw [incl_iterTransition hcompat, incl_iterTransition hcompat]
      exact Classical.choose_spec (Classical.choose_spec (hcover' (ι (idx k) v))))
    change q k' v' = q k v
    rw [← hq_iter (le_max_right k k') v', hEq, hq_iter (le_max_left k k') v]
  have hQ_add (x y : L) : Qfun (x + y) ≤ Qfun x + Qfun y := by
    obtain ⟨k₁, v₁, rfl⟩ := hcover' x; obtain ⟨k₂, v₂, rfl⟩ := hcover' y
    let w₁ := iterTransition j (hidx.monotone (le_max_left k₁ k₂)) v₁
    let w₂ := iterTransition j (hidx.monotone (le_max_right k₁ k₂)) v₂
    rw [show ι (idx k₁) v₁ + ι (idx k₂) v₂ = ι (idx (max k₁ k₂)) (w₁ + w₂) by
      rw [map_add, incl_iterTransition hcompat, incl_iterTransition hcompat],
      hQ_eval, hQ_eval, hQ_eval, ← hq_iter (le_max_left k₁ k₂) v₁,
      ← hq_iter (le_max_right k₁ k₂) v₂]
    exact map_add_le_add (q (max k₁ k₂)) w₁ w₂
  let Q : Seminorm 𝕜 L := Seminorm.ofSMulLE Qfun
    (by rw [show (0 : L) = ι (idx 0) 0 by simp, hQ_eval 0 0, map_zero]) hQ_add (fun c x ↦ by
      obtain ⟨k, v, rfl⟩ := hcover' x; rw [← map_smul, hQ_eval, hQ_eval, map_smul_eq_mul])
  refine ⟨Q, (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff ι Q).mpr fun m ↦ ?_,
    fun k ↦ by ext v; exact hQ_eval k v⟩
  have hm : m ≤ idx m := hidx.id_le m
  rw [show Q.comp (ι m) = (q m).comp (iterTransition j hm).toLinearMap by
    ext u; change Qfun (ι m u) = q m (iterTransition j hm u)
    rw [← incl_iterTransition hcompat hm u]; exact hQ_eval m _]
  exact (hq_cont m).comp (iterTransition j hm).continuous

section Permanence

variable [∀ m, IsTopologicalAddGroup (E m)]

/-- **Bornological permanence**: a countable inductive limit of bornological spaces is
bornological. -/
theorem bornologicalSpace_of_strict [∀ m, BornologicalSpace 𝕜 (E m)] (ι : ∀ m, E m →ₗ[𝕜] L) :
    @BornologicalSpace 𝕜 L _ _ _ (strictLFTopology ι) := by
  let _ : TopologicalSpace L := strictLFTopology ι
  refine ⟨fun p hp ↦ (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff ι p).mpr
    fun m ↦ BornologicalSpace.continuous_of_isBornivorous (p.comp (ι m)) fun B hB ↦ ?_⟩
  let ιm : E m →L[𝕜] L := ⟨ι m, continuous_incl ι m⟩
  obtain ⟨M, hM⟩ := hp (ιm '' B) (hB.image ιm)
  exact ⟨M, forall_mem_image.mpr fun x hx ↦ hM (mem_image_of_mem p (mem_image_of_mem ιm hx))⟩

/-- **Barrelled permanence**: a countable inductive limit of barrelled spaces is barrelled. -/
theorem barrelledSpace_of_strict [∀ m, BarrelledSpace 𝕜 (E m)] (ι : ∀ m, E m →ₗ[𝕜] L) :
    @BarrelledSpace 𝕜 L _ _ _ (strictLFTopology ι) :=
  let _ : TopologicalSpace L := strictLFTopology ι
  ⟨fun p hp ↦ (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff ι p).mpr fun m ↦
    Seminorm.continuous_of_lowerSemicontinuous (p.comp (ι m)) (hp.comp (continuous_incl ι m))⟩

end Permanence

section StrictTheorems

variable [∀ m, IsTopologicalAddGroup (E m)] [∀ m, ContinuousSMul 𝕜 (E m)]
  [∀ m, LocallyConvexSpace ℝ (E m)] {j : ∀ m, E m →L[𝕜] E (m + 1)} {ι : ∀ m, E m →ₗ[𝕜] L}
  (hcompat : ∀ m, (ι (m + 1)).comp (j m).toLinearMap = ι m) (hinj : ∀ m, Injective (ι m))
  (hcover : ∀ x : L, ∃ m y, ι m y = x) (hstrict : ∀ m, Topology.IsEmbedding (j m))

include hcompat hinj hcover hstrict

/-- **Seminorm extension in a strict inductive limit**: every continuous seminorm `p` on `E m₀`
extends to a continuous seminorm `Q` on `(L, strictLFTopology ι)` with `Q.comp (ι m₀) = p`. -/
theorem exists_continuous_seminorm_comp_eq_of_strict (m₀ : ℕ) {p : Seminorm 𝕜 (E m₀)}
    (hp : Continuous p) :
    ∃ Q : Seminorm 𝕜 L, @Continuous L ℝ (strictLFTopology ι) _ Q ∧ Q.comp (ι m₀) = p := by
  let step : ∀ n, { q : Seminorm 𝕜 (E n) // Continuous q } →
      { q : Seminorm 𝕜 (E (n + 1)) // Continuous q } := fun n prev ↦
    if h : n + 1 ≤ m₀ then
      ⟨p.comp (iterTransition j h).toLinearMap, hp.comp (iterTransition j h).continuous⟩
    else
      let hEx := Seminorm.exists_continuous_comp_eq_of_isEmbedding (j n) (hstrict n) prev.2
      ⟨Classical.choose hEx, (Classical.choose_spec hEx).1⟩
  let build : ∀ n, { q : Seminorm 𝕜 (E n) // Continuous q } :=
    Nat.rec ⟨p.comp (iterTransition j (Nat.zero_le m₀)).toLinearMap,
      hp.comp (iterTransition j (Nat.zero_le m₀)).continuous⟩ step
  have hbuild_le (n : ℕ) (h : n ≤ m₀) : (build n).1 = p.comp (iterTransition j h).toLinearMap :=
    match n with
    | 0 => rfl
    | k + 1 => by simp only [build, step, dite_eq_left h]
  have hbuild_compat (n : ℕ) : ((build (n + 1)).1).comp
      (iterTransition j (Nat.le_succ n)).toLinearMap = (build n).1 := by
    rw [iterTransition_step]; by_cases h : n + 1 ≤ m₀
    · rw [hbuild_le (n + 1) h, hbuild_le n (Nat.le_of_succ_le h)]; ext x
      simpa [iterTransition_step] using
        congr_arg p (DFunLike.congr_fun (iterTransition_comp j (Nat.le_succ n) h) x)
    · change (step n (build n)).1.comp (j n).toLinearMap = (build n).1
      simp only [step, dite_eq_right h]
      exact (Classical.choose_spec
        (Seminorm.exists_continuous_comp_eq_of_isEmbedding (j n) (hstrict n) (build n).2)).2
  obtain ⟨Q, hQ_cont, hQ_comp⟩ := exists_continuous_seminorm_of_compatible_subseq
    hcompat hinj hcover id strictMono_id (fun n ↦ (build n).1) (fun n ↦ (build n).2) hbuild_compat
  exact ⟨Q, hQ_cont, (hQ_comp m₀).trans (by rw [hbuild_le m₀ (le_refl m₀)]; ext x; simp)⟩

/-- **Strict step embeddings**: every `ι m` is a topological embedding into `strictLFTopology ι`. -/
theorem isEmbedding_incl_of_strict (m : ℕ) :
    @Topology.IsEmbedding (E m) L inferInstance (strictLFTopology ι) (ι m) := by
  let _ : TopologicalSpace L := strictLFTopology ι
  refine ⟨?_, hinj m⟩; rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine le_antisymm ((continuous_incl ι m).tendsto' 0 0 (map_zero _)).le_comap fun U hU ↦ ?_
  have : PolynormableSpace 𝕜 (E m) := polynormableSpace_of_lc
  obtain ⟨p, hp_cont, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 (E m)).mem_iff.mp hU
  obtain ⟨Q, hQ_cont, hQp⟩ := exists_continuous_seminorm_comp_eq_of_strict
    hcompat hinj hcover hstrict m hp_cont
  refine Filter.mem_comap.mpr
    ⟨Q.ball 0 1, Seminorm.ball_mem_nhds hQ_cont one_pos, fun x hx ↦ hpU ?_⟩
  rw [Seminorm.mem_ball_zero, ← hQp]; exact Q.mem_ball_zero.mp hx

/-- **Closed step ranges**: if every `j m` has closed range, every `Set.range (ι m)` is closed. -/
theorem isClosed_range_incl_of_strict (hclosed : ∀ m, IsClosed (Set.range (j m))) (m : ℕ) :
    @IsClosed L (strictLFTopology ι) (Set.range (ι m)) := by
  let _ : TopologicalSpace L := strictLFTopology ι
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro y hy; obtain ⟨N, v, rfl⟩ := hcover y
  have hmN : m ≤ N := by
    by_contra! hlt; exact hy ⟨iterTransition j hlt.le v, incl_iterTransition hcompat hlt.le v⟩
  let T : E m →L[𝕜] E N := iterTransition j hmN
  have hv_not : v ∉ Set.range T := fun ⟨u, hu⟩ ↦ hy ⟨u, by
    rw [← hu]; exact (incl_iterTransition hcompat hmN u).symm⟩
  obtain ⟨s, hs_cont, hs_zero, hs_pos⟩ :=
    Seminorm.exists_continuous_comp_eq_zero_and_pos_of_isClosed_range T
      (isClosed_range_iterTransition hstrict hclosed hmN) hv_not
  obtain ⟨Q, hQ_cont, hQs⟩ := exists_continuous_seminorm_comp_eq_of_strict
    hcompat hinj hcover hstrict N hs_cont
  refine Filter.mem_of_superset
    ((isOpen_Ioi.preimage hQ_cont).mem_nhds (by simpa [← hQs] using hs_pos)) fun z hz ⟨u, hu⟩ ↦ ?_
  subst hu
  have hQz : Q (ι m u) = 0 := by
    rw [← incl_iterTransition hcompat hmN u]; simpa [← hQs, T] using hs_zero u
  exact lt_irrefl (0 : ℝ) (hQz ▸ hz)

/-- **Hausdorff separation**: if every step `E m` is Hausdorff, so is `(L, strictLFTopology ι)`. -/
theorem t2Space_of_strict [∀ m, T2Space (E m)] : @T2Space L (strictLFTopology ι) := by
  let _ : TopologicalSpace L := strictLFTopology ι
  let _ : ContinuousSMul 𝕜 L := TauCeti.FinalLocallyConvexTopology.continuousSMul ι
  let _ : PolynormableSpace 𝕜 L := TauCeti.FinalLocallyConvexTopology.polynormableSpace ι
  have : T1Space L := (PolynormableSpace.withSeminorms 𝕜 L).T1_of_separating fun x hx ↦ by
    obtain ⟨m, v, rfl⟩ := hcover x; have : PolynormableSpace 𝕜 (E m) := polynormableSpace_of_lc
    obtain ⟨⟨p, hp_cont⟩, hpv⟩ := (PolynormableSpace.withSeminorms 𝕜 (E m)).separating_of_T1 v
      (fun hv0 ↦ hx (by simp [hv0]))
    obtain ⟨Q, hQ_cont, hQp⟩ := exists_continuous_seminorm_comp_eq_of_strict
      hcompat hinj hcover hstrict m hp_cont
    exact ⟨⟨Q, hQ_cont⟩, by simpa [← hQp] using hpv⟩
  exact IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr isClosed_singleton

/-- **Dieudonné--Schwartz regularity**: in a closed-range strict LF-space, `B ⊆ L` is bounded iff
`B ⊆ Set.range (ι m)` for some `m` and `ι m ⁻¹' B` is bounded in `E m`. -/
theorem isVonNBounded_iff_exists_subset_image_of_strict
    (hclosed : ∀ m, IsClosed (Set.range (j m))) {B : Set L} :
    @Bornology.IsVonNBounded 𝕜 L _ _ _ (strictLFTopology ι) B ↔
      ∃ m : ℕ, B ⊆ Set.range (ι m) ∧ Bornology.IsVonNBounded 𝕜 (ι m ⁻¹' B) := by
  let _ : TopologicalSpace L := strictLFTopology ι
  refine ⟨fun hB ↦ ?_, fun ⟨m, hsub, hpre⟩ ↦ by
    let ιm : E m →L[𝕜] L := ⟨ι m, continuous_incl ι m⟩
    rw [← Set.image_preimage_eq_iff.mpr hsub]; exact hpre.image ιm⟩
  suffices hstep : ∃ m : ℕ, B ⊆ Set.range (ι m) by
    obtain ⟨m, hm⟩ := hstep
    refine ⟨m, hm, isVonNBounded_of_isInducing
      (isEmbedding_incl_of_strict hcompat hinj hcover hstrict m).isInducing ?_⟩
    rwa [Set.image_preimage_eq_iff.mpr hm]
  by_contra! hnot
  have hnext (n : ℕ) : ∃ m : ℕ, ∃ w : E m, n < m ∧ ι m w ∈ B ∧ ι m w ∉ Set.range (ι n) := by
    obtain ⟨x, hxB, hx_not⟩ := Set.not_subset.mp (hnot n); obtain ⟨m, w, rfl⟩ := hcover x
    exact ⟨m, w, by by_contra! hle; exact hx_not ⟨iterTransition j hle w,
      incl_iterTransition hcompat hle w⟩, hxB, hx_not⟩
  let idx : ℕ → ℕ := Nat.rec 0 fun _ n ↦ Classical.choose (hnext n)
  let w (k : ℕ) : E (idx (k + 1)) := Classical.choose (Classical.choose_spec (hnext (idx k)))
  have hw_spec (k : ℕ) : idx k < idx (k + 1) ∧ ι (idx (k + 1)) (w k) ∈ B ∧
      ι (idx (k + 1)) (w k) ∉ Set.range (ι (idx k)) :=
    Classical.choose_spec (Classical.choose_spec (hnext (idx k)))
  have hidx : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ (hw_spec k).1
  have hw_not (k : ℕ) : w k ∉ Set.range (iterTransition j (hw_spec k).1.le) := fun ⟨u, hu⟩ ↦
    (hw_spec k).2.2 ⟨u, (incl_iterTransition hcompat (hw_spec k).1.le u).symm.trans
      (congr_arg (ι (idx (k + 1))) hu)⟩
  let stepPair (k : ℕ) (prev : { q : Seminorm 𝕜 (E (idx k)) // Continuous q }) :
      { q : Seminorm 𝕜 (E (idx (k + 1))) // Continuous q ∧
        q.comp (iterTransition j (hw_spec k).1.le).toLinearMap = prev.1 ∧ (k + 1 : ℝ) ≤ q (w k) } :=
    by
    let T := iterTransition j (hw_spec k).1.le
    have hExt := Seminorm.exists_continuous_comp_eq_of_isEmbedding T
      (isEmbedding_iterTransition hstrict (hw_spec k).1.le) prev.2
    have hSep := Seminorm.exists_continuous_comp_eq_zero_and_pos_of_isClosed_range T
      (isClosed_range_iterTransition hstrict hclosed (hw_spec k).1.le) (hw_not k)
    let q' := Classical.choose hExt; let s := Classical.choose hSep
    have hs_pos : 0 < s (w k) := (Classical.choose_spec hSep).2.2
    let c : ℝ≥0 := ((k + 1 : ℝ) / s (w k)).toNNReal
    refine ⟨q' + c • s, (Classical.choose_spec hExt).1.add
      ((Classical.choose_spec hSep).1.const_smul (c : ℝ)), ?_, ?_⟩
    · ext u; change q' (T u) + (c : ℝ) * s (T u) = prev.1 u
      rw [(Classical.choose_spec hSep).2.1 u, mul_zero, add_zero]
      exact DFunLike.congr_fun (Classical.choose_spec hExt).2 u
    · change (k + 1 : ℝ) ≤ q' (w k) + (c : ℝ) * s (w k)
      rw [Real.coe_toNNReal _ (div_nonneg (by positivity) hs_pos.le), div_mul_cancel₀ _ hs_pos.ne']
      linarith [apply_nonneg q' (w k)]
  let qSeq : ∀ k : ℕ, { q : Seminorm 𝕜 (E (idx k)) // Continuous q } :=
    Nat.rec ⟨0, continuous_const⟩ fun k prev ↦ ⟨(stepPair k prev).1, (stepPair k prev).2.1⟩
  obtain ⟨Q, hQ_cont, hQ_comp⟩ := exists_continuous_seminorm_of_compatible_subseq
    hcompat hinj hcover idx hidx (fun k ↦ (qSeq k).1) (fun k ↦ (qSeq k).2)
    (fun k ↦ (stepPair k (qSeq k)).2.2.1)
  obtain ⟨M, hM⟩ := Q.isBornivorous_of_continuous hQ_cont B hB
  let k : ℕ := Nat.ceil (max M 0) + 1
  have hQk_ge : (k + 1 : ℝ) ≤ Q (ι (idx (k + 1)) (w k)) :=
    (DFunLike.congr_fun (hQ_comp (k + 1)) (w k)).symm ▸ (stepPair k (qSeq k)).2.2.2
  have hQk_le : Q (ι (idx (k + 1)) (w k)) ≤ M := hM (mem_image_of_mem Q (hw_spec k).2.1)
  have hM_le : M ≤ (Nat.ceil (max M 0) : ℝ) := (le_max_left M 0).trans (Nat.le_ceil _)
  have hk_cast : (k : ℝ) = (Nat.ceil (max M 0) : ℝ) + 1 := by simp [k]
  linarith

/-- Image-set form of Dieudonné--Schwartz regularity. -/
theorem isVonNBounded_iff_exists_eq_image_of_strict
    (hclosed : ∀ m, IsClosed (Set.range (j m))) {B : Set L} :
    @Bornology.IsVonNBounded 𝕜 L _ _ _ (strictLFTopology ι) B ↔
      ∃ m : ℕ, ∃ A : Set (E m), Bornology.IsVonNBounded 𝕜 A ∧ B = ι m '' A := by
  rw [isVonNBounded_iff_exists_subset_image_of_strict hcompat hinj hcover hstrict hclosed]
  exact ⟨fun ⟨m, hsub, hpre⟩ ↦ ⟨m, ι m ⁻¹' B, hpre, (Set.image_preimage_eq_iff.mpr hsub).symm⟩,
    fun ⟨m, A, hA, hB⟩ ↦ hB ▸ ⟨m, Set.image_subset_range _ _, by
      rwa [Set.preimage_image_eq A (hinj m)]⟩⟩

end StrictTheorems
end StrictInductive

section MontelAndSequentialCompleteness
variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)] [∀ m, Module ℝ (E m)]
  [∀ m, IsScalarTower ℝ 𝕜 (E m)] [∀ m, UniformSpace (E m)] [∀ m, IsUniformAddGroup (E m)]
  [∀ m, ContinuousSMul 𝕜 (E m)] [∀ m, LocallyConvexSpace ℝ (E m)] [∀ m, CompleteSpace (E m)]
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
  {j : ∀ m, E m →L[𝕜] E (m + 1)} {ι : ∀ m, E m →ₗ[𝕜] L}
  (hcompat : ∀ m, (ι (m + 1)).comp (j m).toLinearMap = ι m) (hinj : ∀ m, Injective (ι m))
  (hcover : ∀ x : L, ∃ m y, ι m y = x) (hstrict : ∀ m, Topology.IsEmbedding (j m))
  (hclosed : ∀ m, IsClosed (Set.range (j m)))
include hcompat hinj hcover hstrict hclosed

/-- **Montel compactness**: every closed bounded subset of a strict LF-space of complete Schwartz
spaces is compact. -/
theorem isCompact_of_isClosed_isVonNBounded_of_strict [∀ m, IsSchwartzSpace 𝕜 (E m)]
    {K : Set L} (hK_closed : @IsClosed L (strictLFTopology ι) K)
    (hK_bdd : @Bornology.IsVonNBounded 𝕜 L _ _ _ (strictLFTopology ι) K) :
    @IsCompact L (strictLFTopology ι) K := by
  let _ : TopologicalSpace L := strictLFTopology ι
  obtain ⟨m, hsub, hpre_bdd⟩ :=
    (isVonNBounded_iff_exists_subset_image_of_strict hcompat hinj hcover hstrict hclosed).mp hK_bdd
  have : PolynormableSpace 𝕜 (E m) := polynormableSpace_of_lc
  have hcomp : IsCompact (ι m ⁻¹' K) := IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded
    (hK_closed.preimage (continuous_incl ι m)) hpre_bdd
  rw [← Set.image_preimage_eq_iff.mpr hsub]; exact hcomp.image (continuous_incl ι m)

/-- **Sequential completeness**: every Cauchy sequence lies in some `Set.range (ι m)` and
converges. -/
theorem exists_step_and_tendsto_of_cauchySeq_of_strict {u : ℕ → L}
    (hu : let _ : TopologicalSpace L := strictLFTopology ι
      let _ : UniformSpace L := IsTopologicalAddGroup.rightUniformSpace L
      CauchySeq u) :
    ∃ m : ℕ, ∃ a : E m, (∀ n, u n ∈ Set.range (ι m)) ∧
      @Tendsto ℕ L u atTop (@nhds L (strictLFTopology ι) (ι m a)) := by
  let _ : TopologicalSpace L := strictLFTopology ι
  let _ : UniformSpace L := IsTopologicalAddGroup.rightUniformSpace L
  have : IsUniformAddGroup L := isUniformAddGroup_of_addCommGroup
  let _ : ContinuousSMul 𝕜 L := TauCeti.FinalLocallyConvexTopology.continuousSMul ι
  let _ : PolynormableSpace 𝕜 L := TauCeti.FinalLocallyConvexTopology.polynormableSpace ι
  have hrange_bdd : Bornology.IsVonNBounded 𝕜 (Set.range u) := by
    rw [(PolynormableSpace.withSeminorms 𝕜 L).isVonNBounded_iff_seminorm_bddAbove]
    rintro ⟨p, hp_cont⟩
    obtain ⟨N, hN⟩ := cauchySeq_iff.mp hu _ (by
      rw [uniformity_eq_comap_nhds_zero L]
      exact Filter.preimage_mem_comap (Seminorm.ball_mem_nhds hp_cont one_pos))
    refine ⟨max (p (u N) + 1) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun n ↦ p (u n)), ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; by_cases hn : n ≤ N
    · exact (Finset.le_sup' (f := fun k ↦ p (u k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · have hdiff : p (u n - u N) < 1 := p.mem_ball_zero.mp (hN N le_rfl n (Nat.le_of_not_le hn))
      have htri : p (u n) ≤ p (u n - u N) + p (u N) := by
        simpa [sub_add_cancel] using map_add_le_add p (u n - u N) (u N)
      exact (by linarith : p (u n) ≤ p (u N) + 1).trans (le_max_left _ _)
  obtain ⟨m, hsub, -⟩ :=
    (isVonNBounded_iff_exists_subset_image_of_strict hcompat hinj hcover hstrict hclosed).mp
      hrange_bdd
  choose v hv using fun n ↦ hsub (mem_range_self n)
  have hcomp_eq : (ι m) ∘ v = u := funext hv
  obtain ⟨a, ha⟩ := CompleteSpace.complete <|
    (AddMonoidHom.isUniformInducing_of_isInducing (f := (ι m).toAddMonoidHom)
      (isEmbedding_incl_of_strict hcompat hinj hcover hstrict m).isInducing).cauchy_map_iff.mp
      (by rwa [Filter.map_map, show ⇑(ι m).toAddMonoidHom ∘ v = u from hcomp_eq])
  exact ⟨m, a, fun n ↦ hsub (mem_range_self n),
    hcomp_eq ▸ ((continuous_incl ι m).tendsto a).comp ha⟩

end MontelAndSequentialCompleteness

/-! ### Part 3: Countable locally convex direct sums -/

/-- Type alias for the countable locally convex direct sum `⨁ m : ℕ, E m`. -/
abbrev LocallyConvexDirectSum (E : ℕ → Type*) [∀ m, AddCommGroup (E m)] := DirectSum ℕ E

/-- Countable locally convex direct sum topology on `DirectSum ℕ E`. -/
@[instance_reducible] noncomputable def directSumTopology (E : ℕ → Type*)
    [∀ m, AddCommGroup (E m)] [∀ m, Module ℝ (E m)] [∀ m, TopologicalSpace (E m)] :
    TopologicalSpace (DirectSum ℕ E) := TauCeti.finalLocallyConvexTopology (DirectSum.lof ℝ ℕ E)

section DirectSumSeminorms

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*} [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)]

/-- The $\ell^1$ direct-sum seminorm `f ↦ ∑ᶠ m, p m (f m)`. -/
noncomputable def directSumSeminorm (p : ∀ m, Seminorm 𝕜 (E m)) : Seminorm 𝕜 (DirectSum ℕ E) :=
  let q (f : DirectSum ℕ E) : ℝ := ∑ᶠ m, p m (f m)
  have hq_eq (f : DirectSum ℕ E) (s : Finset ℕ) (hs : {m | f m ≠ 0} ⊆ (s : Set ℕ)) :
      q f = ∑ m ∈ s, p m (f m) :=
    finsum_eq_sum_of_support_subset _ fun m hm ↦ hs fun hfm ↦ hm (by simp [hfm])
  have hsup (f : DirectSum ℕ E) : {m | f m ≠ 0} ⊆ (f.finite_support.toFinset : Set ℕ) :=
    fun _ hm ↦ Finset.mem_coe.mpr (f.finite_support.mem_toFinset.mpr hm)
  have hq_add (f g : DirectSum ℕ E) : q (f + g) ≤ q f + q g := by
    let s : Finset ℕ := f.finite_support.toFinset ∪ g.finite_support.toFinset
    have hsf : {m | f m ≠ 0} ⊆ (s : Set ℕ) := fun _ hm ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (f.finite_support.mem_toFinset.mpr hm))
    have hsg : {m | g m ≠ 0} ⊆ (s : Set ℕ) := fun _ hm ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _ (g.finite_support.mem_toFinset.mpr hm))
    have hsfg : {m | (f + g) m ≠ 0} ⊆ (s : Set ℕ) := fun m hm ↦ by
      by_cases hf : f m = 0
      · exact hsg (by simpa [hf] using hm)
      · exact hsf hf
    rw [hq_eq (f + g) s hsfg, hq_eq f s hsf, hq_eq g s hsg, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦ map_add_le_add (p m) (f m) (g m)
  have hq_smul (c : 𝕜) (f : DirectSum ℕ E) : q (c • f) ≤ ‖c‖ * q f := by
    rw [hq_eq (c • f) f.finite_support.toFinset
        (fun m hm ↦ hsup f fun h0 ↦ hm (by rw [DirectSum.smul_apply, h0, smul_zero])),
      hq_eq f f.finite_support.toFinset (hsup f), Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ ↦ by rw [DirectSum.smul_apply, map_smul_eq_mul]
  Seminorm.ofSMulLE q (by rw [hq_eq 0 ∅ (by simp)]; simp) hq_add hq_smul

theorem directSumSeminorm_apply (p : ∀ m, Seminorm 𝕜 (E m)) (f : DirectSum ℕ E) :
    directSumSeminorm p f = ∑ᶠ m, p m (f m) := rfl

theorem directSumSeminorm_apply_eq_sum (p : ∀ m, Seminorm 𝕜 (E m)) (f : DirectSum ℕ E)
    {s : Finset ℕ} (hs : ∀ m, f m ≠ 0 → m ∈ s) :
    directSumSeminorm p f = ∑ m ∈ s, p m (f m) :=
  finsum_eq_sum_of_support_subset _ fun m hm ↦ Finset.mem_coe.mpr (hs m fun h0 ↦ hm (by simp [h0]))

theorem directSumSeminorm_apply_eq_sum_support [∀ m (x : E m), Decidable (x ≠ 0)]
    (p : ∀ m, Seminorm 𝕜 (E m)) (f : DirectSum ℕ E) :
    directSumSeminorm p f = ∑ m ∈ f.support, p m (f m) :=
  directSumSeminorm_apply_eq_sum p f fun _ hm ↦ DFinsupp.mem_support_iff.mpr hm

@[simp, grind =] theorem directSumSeminorm_lof (p : ∀ m, Seminorm 𝕜 (E m)) (m : ℕ) (x : E m) :
    directSumSeminorm p (DirectSum.lof 𝕜 ℕ E m x) = p m x := by
  rw [directSumSeminorm_apply_eq_sum p _ (s := {m}) (fun k hk ↦ by
    by_contra hk'; have hne : k ≠ m := fun h ↦ hk' (Finset.mem_singleton.mpr h)
    exact hk (by rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne m k x hne))]
  simp [DirectSum.lof_eq_of]

@[simp] theorem directSumSeminorm_comp_lof (p : ∀ m, Seminorm 𝕜 (E m)) (m : ℕ) :
    (directSumSeminorm p).comp (DirectSum.lof 𝕜 ℕ E m) = p m := by
  ext x; exact directSumSeminorm_lof p m x

theorem le_directSumSeminorm (p : ∀ m, Seminorm 𝕜 (E m)) (f : DirectSum ℕ E) (m : ℕ) :
    p m (f m) ≤ directSumSeminorm p f := by
  rw [directSumSeminorm_apply_eq_sum p f (s := insert m f.finite_support.toFinset)
    (fun k hk ↦ Finset.mem_insert_of_mem (f.finite_support.mem_toFinset.mpr hk))]
  exact Finset.single_le_sum (fun k _ ↦ apply_nonneg (p k) (f k)) (Finset.mem_insert_self m _)

end DirectSumSeminorms

/-- The family of all `directSumSeminorm`s built from continuous step seminorms. -/
noncomputable def directSumSeminormFamily (𝕜 : Type*) [RCLike 𝕜] (E : ℕ → Type*)
    [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)] [∀ m, TopologicalSpace (E m)] :
    SeminormFamily 𝕜 (DirectSum ℕ E) (∀ m, { q : Seminorm 𝕜 (E m) // Continuous q }) :=
  fun p ↦ directSumSeminorm fun m ↦ (p m).1

section DirectSumTopProps
variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)] [∀ m, Module ℝ (E m)]
  [∀ m, IsScalarTower ℝ 𝕜 (E m)] [∀ m, TopologicalSpace (E m)]

/-- Local convexity over `𝕜` of `(DirectSum ℕ E, directSumTopology E)`. -/
theorem locallyConvexSpace_directSumTopology :
    @LocallyConvexSpace 𝕜 (DirectSum ℕ E) _ _ _ _ (directSumTopology E) :=
  TauCeti.FinalLocallyConvexTopology.locallyConvexSpace (DirectSum.lof 𝕜 ℕ E)

/-- Joint continuity of `𝕜`-scalar multiplication on `(DirectSum ℕ E, directSumTopology E)`. -/
theorem continuousSMul_directSumTopology [∀ m, ContinuousSMul 𝕜 (E m)] :
    @ContinuousSMul 𝕜 (DirectSum ℕ E) _ _ (directSumTopology E) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (DirectSum.lof 𝕜 ℕ E)

omit [∀ m, IsScalarTower ℝ 𝕜 (E m)] in
/-- Every component inclusion `DirectSum.lof 𝕜 ℕ E m` is continuous into `directSumTopology E`. -/
theorem continuous_lof (m : ℕ) :
    @Continuous (E m) (DirectSum ℕ E) inferInstance (directSumTopology E) (DirectSum.lof 𝕜 ℕ E m) :=
  TauCeti.FinalLocallyConvexTopology.continuous (DirectSum.lof ℝ ℕ E) m

/-- Every coordinate projection `DirectSum.component 𝕜 ℕ E m` is continuous. -/
theorem continuous_proj [∀ m, IsTopologicalAddGroup (E m)] [∀ m, ContinuousSMul 𝕜 (E m)]
    [∀ m, LocallyConvexSpace ℝ (E m)] (m : ℕ) :
    @Continuous (DirectSum ℕ E) (E m) (directSumTopology E) inferInstance
      (DirectSum.component 𝕜 ℕ E m) := by
  have : ContinuousSMul ℝ (E m) := IsScalarTower.continuousSMul 𝕜
  rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp (DirectSum.lof ℝ ℕ E)
    (DirectSum.component 𝕜 ℕ E m)]
  intro k; by_cases hkm : k = m
  · subst hkm
    rw [show (DirectSum.component 𝕜 ℕ E k ∘ DirectSum.lof ℝ ℕ E k) = id from funext fun x ↦ by
      change DirectSum.lof ℝ ℕ E k x k = x; exact DFinsupp.single_eq_same]
    exact continuous_id
  · rw [show (DirectSum.component 𝕜 ℕ E m ∘ DirectSum.lof ℝ ℕ E k) = 0 from funext fun x ↦ by
      change DirectSum.lof ℝ ℕ E k x m = 0
      rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne k m x (Ne.symm hkm)]
    exact continuous_const

/-- Continuity of `directSumSeminorm p` when every `p m` is continuous. -/
theorem continuous_directSumSeminorm [∀ m, IsTopologicalAddGroup (E m)]
    (p : ∀ m, Seminorm 𝕜 (E m)) (hp : ∀ m, Continuous (p m)) :
    @Continuous (DirectSum ℕ E) ℝ (directSumTopology E) _ (directSumSeminorm p) := by
  change @Continuous (DirectSum ℕ E) ℝ
    (TauCeti.finalLocallyConvexTopology fun m ↦ (DirectSum.lof 𝕜 ℕ E m).restrictScalars ℝ) _ _
  rw [TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff (DirectSum.lof 𝕜 ℕ E)]
  intro m; rw [directSumSeminorm_comp_lof]; exact hp m

/-- **Generating seminorm family of the locally convex direct sum**. -/
theorem withSeminorms_directSumTopology [∀ m, IsTopologicalAddGroup (E m)]
    [∀ m, ContinuousSMul 𝕜 (E m)] :
    WithSeminorms (topology := directSumTopology E) (directSumSeminormFamily 𝕜 E) := by
  let _ : TopologicalSpace (DirectSum ℕ E) := directSumTopology E
  let _ : ContinuousSMul 𝕜 (DirectSum ℕ E) := continuousSMul_directSumTopology
  let _ : PolynormableSpace 𝕜 (DirectSum ℕ E) :=
    TauCeti.FinalLocallyConvexTopology.polynormableSpace (DirectSum.lof 𝕜 ℕ E)
  refine IsFundamentalSeminormSystem.withSeminorms ⟨fun p ↦
    continuous_directSumSeminorm (fun m ↦ (p m).1) (fun m ↦ (p m).2), fun q hq ↦
    ⟨fun m ↦ ⟨q.comp (DirectSum.lof 𝕜 ℕ E m), hq.comp (continuous_lof m)⟩, 1, one_pos, fun f ↦ ?_⟩⟩
  classical
  have hsum : f = ∑ m ∈ f.support, DirectSum.lof 𝕜 ℕ E m (f m) := DFinsupp.sum_single.symm
  rw [one_smul, directSumSeminormFamily, directSumSeminorm_apply_eq_sum_support]
  conv_lhs => rw [hsum]
  exact Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) f.support
    (fun m ↦ DirectSum.lof 𝕜 ℕ E m (f m))

/-- Hausdorffness of the countable locally convex direct sum of Hausdorff locally convex spaces. -/
theorem t2Space_directSumTopology [∀ m, IsTopologicalAddGroup (E m)]
    [∀ m, ContinuousSMul 𝕜 (E m)] [∀ m, LocallyConvexSpace ℝ (E m)] [∀ m, T2Space (E m)] :
    @T2Space (DirectSum ℕ E) (directSumTopology E) := by
  let _ : TopologicalSpace (DirectSum ℕ E) := directSumTopology E
  refine ⟨fun f g hfg ↦ ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, f m ≠ g m := by by_contra! h; exact hfg (DFinsupp.ext h)
  obtain ⟨U, V, hU, hV, hfm, hgm, hdisj⟩ := t2_separation hm
  have hproj : Continuous (DirectSum.component 𝕜 ℕ E m) := continuous_proj m
  exact ⟨DirectSum.component 𝕜 ℕ E m ⁻¹' U, DirectSum.component 𝕜 ℕ E m ⁻¹' V,
    hU.preimage hproj, hV.preimage hproj, hfm, hgm, hdisj.preimage _⟩

end DirectSumTopProps

/-! ### Part 4: The topologically exact Vogt--Palamodov resolution sequence -/

section ResolutionQuotientAlg
variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*} [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)]
  {L : Type*} [AddCommGroup L] [Module 𝕜 L]

/-- The summation quotient map `q : ⨁ E_m →ₗ[𝕜] L`, sending `f` to `∑ m, ι m (f m)`. -/
def inductiveQuotientMap (ι : ∀ m, E m →ₗ[𝕜] L) : DirectSum ℕ E →ₗ[𝕜] L :=
  DirectSum.toModule 𝕜 ℕ L ι

@[simp, grind =] theorem inductiveQuotientMap_lof (ι : ∀ m, E m →ₗ[𝕜] L) (m : ℕ) (v : E m) :
    inductiveQuotientMap ι (DirectSum.lof 𝕜 ℕ E m v) = ι m v := DirectSum.toModule_lof 𝕜 m v

theorem inductiveQuotientMap_apply_eq_sum (ι : ∀ m, E m →ₗ[𝕜] L) (f : DirectSum ℕ E)
    {s : Finset ℕ} (hs : ∀ m, f m ≠ 0 → m ∈ s) :
    inductiveQuotientMap ι f = ∑ m ∈ s, ι m (f m) := by
  classical
  have hsum : f = ∑ m ∈ f.support, DirectSum.lof 𝕜 ℕ E m (f m) := DFinsupp.sum_single.symm
  conv_lhs => rw [hsum]; rw [map_sum]
  exact (Finset.sum_subset (fun m hm ↦ hs m (DFinsupp.mem_support_iff.mp hm)) fun m _ hm ↦ by
    have hfm : f m = 0 := DFinsupp.notMem_support_iff.mp hm; simp [hfm]).trans
    (Finset.sum_congr rfl fun m _ ↦ inductiveQuotientMap_lof ι m (f m))

/-- The quotient map `q` is surjective whenever `L = ⋃ m, range (ι m)`. -/
theorem inductiveQuotientMap_surjective {ι : ∀ m, E m →ₗ[𝕜] L}
    (hcover : ∀ x : L, ∃ m y, ι m y = x) : Surjective (inductiveQuotientMap ι) := fun x ↦ by
  obtain ⟨m, y, rfl⟩ := hcover x; exact ⟨DirectSum.lof 𝕜 ℕ E m y, inductiveQuotientMap_lof ι m y⟩
end ResolutionQuotientAlg

section ResolutionShiftAlg
variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)] [∀ m, TopologicalSpace (E m)]

/-- Canonical shift map `σ : ⨁ E_m →ₗ[𝕜] ⨁ E_m`, `lof m v ↦ lof m v - lof (m + 1) (j m v)`. -/
def inductiveShiftMap (j : ∀ m, E m →L[𝕜] E (m + 1)) : DirectSum ℕ E →ₗ[𝕜] DirectSum ℕ E :=
  DirectSum.toModule 𝕜 ℕ (DirectSum ℕ E) fun m ↦
    DirectSum.lof 𝕜 ℕ E m - (DirectSum.lof 𝕜 ℕ E (m + 1)).comp (j m).toLinearMap

@[simp, grind =] theorem inductiveShiftMap_lof (j : ∀ m, E m →L[𝕜] E (m + 1)) (m : ℕ) (v : E m) :
    inductiveShiftMap j (DirectSum.lof 𝕜 ℕ E m v) =
      DirectSum.lof 𝕜 ℕ E m v - DirectSum.lof 𝕜 ℕ E (m + 1) (j m v) := by simp [inductiveShiftMap]

@[simp, grind =] theorem inductiveShiftMap_apply_zero (j : ∀ m, E m →L[𝕜] E (m + 1))
    (f : DirectSum ℕ E) : inductiveShiftMap j f 0 = f 0 := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of k v =>
    change (inductiveShiftMap j (DirectSum.lof 𝕜 ℕ E k v)) 0 = DirectSum.lof 𝕜 ℕ E k v 0
    rw [inductiveShiftMap_lof, DFinsupp.sub_apply,
      show DirectSum.lof 𝕜 ℕ E (k + 1) (j k v) 0 = 0 by
        rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero k).symm,
      sub_zero]
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

@[simp, grind =] theorem inductiveShiftMap_apply_succ (j : ∀ m, E m →L[𝕜] E (m + 1))
    (f : DirectSum ℕ E) (m : ℕ) : inductiveShiftMap j f (m + 1) = f (m + 1) - j m (f m) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of k v =>
    change (inductiveShiftMap j (DirectSum.lof 𝕜 ℕ E k v)) (m + 1) =
      DirectSum.lof 𝕜 ℕ E k v (m + 1) - j m (DirectSum.lof 𝕜 ℕ E k v m)
    rw [inductiveShiftMap_lof, DFinsupp.sub_apply]; congr 1
    by_cases hkm : k = m
    · subst hkm; simp [DirectSum.lof_eq_of]
    · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hkm (Nat.succ.inj h).symm),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkm), map_zero]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, DirectSum.add_apply, ih₁, ih₂, map_add]
    abel

/-- The shift map `σ` is unconditionally injective. -/
theorem inductiveShiftMap_injective (j : ∀ m, E m →L[𝕜] E (m + 1)) :
    Injective (inductiveShiftMap j) := by
  rw [injective_iff_map_eq_zero]; intro f hf; ext m
  induction m with
  | zero => have h0 := DFunLike.congr_fun hf 0; rwa [inductiveShiftMap_apply_zero] at h0
  | succ m ih =>
    have hs := DFunLike.congr_fun hf (m + 1)
    rwa [inductiveShiftMap_apply_succ, ih, DirectSum.zero_apply, map_zero, sub_zero] at hs

/-- Recursive partial sums `m ↦ ∑_{0 ≤ k ≤ m} j_{k,m}(g k)` computing the coordinates of `σ⁻¹`. -/
def inductivePartialSum (j : ∀ m, E m →L[𝕜] E (m + 1)) (g : DirectSum ℕ E) : ∀ m : ℕ, E m
  | 0 => g 0
  | m + 1 => g (m + 1) + j m (inductivePartialSum j g m)

private lemma inductivePartialSum_eq_sum (j : ∀ m, E m →L[𝕜] E (m + 1)) (g : DirectSum ℕ E)
    (m : ℕ) : inductivePartialSum j g m =
      ∑ k : Fin (m + 1), iterTransition j (Nat.le_of_lt_succ k.2) (g k) := by
  induction m with
  | zero => rw [Fin.sum_univ_one]; change g 0 = iterTransition j (le_refl 0) (g 0); simp
  | succ m ih =>
    conv_rhs => rw [Fin.sum_univ_castSucc]
    rw [inductivePartialSum, ih, map_sum, add_comm (g (m + 1))]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦
        (DFunLike.congr_fun (iterTransition_succ j (Nat.le_of_lt_succ k.2)) (g k)).symm
    · change g (m + 1) = iterTransition j (le_refl (m + 1)) (g (m + 1)); simp

variable {L : Type*} [AddCommGroup L] [Module 𝕜 L]

/-- The composition `q ∘ σ` vanishes identically. -/
theorem inductiveQuotientMap_comp_inductiveShiftMap {j : ∀ m, E m →L[𝕜] E (m + 1)}
    {ι : ∀ m, E m →ₗ[𝕜] L} (hcompat : ∀ m, (ι (m + 1)).comp (j m).toLinearMap = ι m) :
    (inductiveQuotientMap ι).comp (inductiveShiftMap j) = 0 := by
  ext m v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, inductiveShiftMap_lof, map_sub,
    inductiveQuotientMap_lof]
  have h := DFunLike.congr_fun (hcompat m) v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at h; rw [h, sub_self]

private lemma incl_inductivePartialSum {j : ∀ m, E m →L[𝕜] E (m + 1)} {ι : ∀ m, E m →ₗ[𝕜] L}
    (hcompat : ∀ m, (ι (m + 1)).comp (j m).toLinearMap = ι m) (g : DirectSum ℕ E) (m : ℕ) :
    ι m (inductivePartialSum j g m) = ∑ k ∈ Finset.range (m + 1), ι k (g k) := by
  induction m with
  | zero => simp [inductivePartialSum]
  | succ m ih =>
    rw [inductivePartialSum, map_add, Finset.sum_range_succ, add_comm]; congr 1
    simpa [LinearMap.comp_apply] using
      (DFunLike.congr_fun (hcompat m) (inductivePartialSum j g m)).trans ih

private lemma inductivePartialSum_eq_zero_of_ge {j : ∀ m, E m →L[𝕜] E (m + 1)}
    {ι : ∀ m, E m →ₗ[𝕜] L} (hcompat : ∀ m, (ι (m + 1)).comp (j m).toLinearMap = ι m)
    (hinj : ∀ m, Injective (ι m)) {g : DirectSum ℕ E} (hg : inductiveQuotientMap ι g = 0)
    {M : ℕ} (hM : ∀ k, g k ≠ 0 → k < M) {m : ℕ} (hm : M ≤ m) : inductivePartialSum j g m = 0 := by
  apply hinj m; rw [map_zero, incl_inductivePartialSum hcompat g m, ← hg]
  exact (inductiveQuotientMap_apply_eq_sum ι g fun k hk ↦
    Finset.mem_range.mpr (lt_of_lt_of_le (hM k hk) (Nat.le_succ_of_le hm))).symm

private lemma sum_lof_inductivePartialSum_apply {j : ∀ m, E m →L[𝕜] E (m + 1)}
    {ι : ∀ m, E m →ₗ[𝕜] L} (hcompat : ∀ m, (ι (m + 1)).comp (j m).toLinearMap = ι m)
    (hinj : ∀ m, Injective (ι m)) (g : LinearMap.ker (inductiveQuotientMap ι)) (m : ℕ) :
    (∑ k ∈ Finset.range (g.1.finite_support.toFinset.sup id + 1),
        DirectSum.lof 𝕜 ℕ E k (inductivePartialSum j g.1 k)) m = inductivePartialSum j g.1 m := by
  rw [DFinsupp.finsetSum_apply]; set M := g.1.finite_support.toFinset.sup id + 1
  by_cases hm : m < M
  · rw [Finset.sum_eq_single m]
    · simp [DirectSum.lof_eq_of]
    · intro k _ hkm; rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkm)
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
  · rw [inductivePartialSum_eq_zero_of_ge hcompat hinj g.2
      (fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id)
        (g.1.finite_support.mem_toFinset.mpr hk))) (Nat.le_of_not_lt hm)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [DirectSum.lof_eq_of]
      exact DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hm (h ▸ Finset.mem_range.mp hk))

section ShiftInverse

variable (j : ∀ m, E m →L[𝕜] E (m + 1)) (ι : ∀ m, E m →ₗ[𝕜] L)
  (hcompat : ∀ m, (ι (m + 1)).comp (j m).toLinearMap = ι m) (hinj : ∀ m, Injective (ι m))
include hcompat hinj

/-- Explicit linear inverse `σ⁻¹ : ker q →ₗ[𝕜] ⨁ E_m`, `g ↦ (∑_{0 ≤ k ≤ m} j_{k,m}(g k))_m`. -/
noncomputable def inductiveShiftInv :
    LinearMap.ker (inductiveQuotientMap ι) →ₗ[𝕜] DirectSum ℕ E where
  toFun g := ∑ k ∈ Finset.range (g.1.finite_support.toFinset.sup id + 1),
    DirectSum.lof 𝕜 ℕ E k (inductivePartialSum j g.1 k)
  map_add' g₁ g₂ := by
    ext m; rw [DirectSum.add_apply, sum_lof_inductivePartialSum_apply hcompat hinj,
      sum_lof_inductivePartialSum_apply hcompat hinj,
      sum_lof_inductivePartialSum_apply hcompat hinj, Submodule.coe_add]
    induction m with
    | zero => exact DirectSum.add_apply g₁.1 g₂.1 0
    | succ m ih => simp only [inductivePartialSum, ih, DirectSum.add_apply, map_add]; abel
  map_smul' c g := by
    ext m; rw [RingHom.id_apply, DirectSum.smul_apply,
      sum_lof_inductivePartialSum_apply hcompat hinj,
      sum_lof_inductivePartialSum_apply hcompat hinj, Submodule.coe_smul_of_tower]
    induction m with
    | zero => exact DirectSum.smul_apply c g.1 0
    | succ m ih => simp only [inductivePartialSum, DirectSum.smul_apply, ih, map_smul, smul_add]

/-- Coordinate formula `(σ⁻¹ g) m = ∑_{0 ≤ k ≤ m} j_{k,m}(g k)` matching `(D.1.5.6)`. -/
theorem inductiveShiftInv_apply (g : LinearMap.ker (inductiveQuotientMap ι)) (m : ℕ) :
    inductiveShiftInv j ι hcompat hinj g m =
      ∑ k : Fin (m + 1), iterTransition j (Nat.le_of_lt_succ k.2) (g.1 k) :=
  (sum_lof_inductivePartialSum_apply hcompat hinj g m).trans (inductivePartialSum_eq_sum j g.1 m)

/-- Left-inverse identity: `σ⁻¹ (σ f) = f` for every `f : ⨁ E_m`. -/
theorem inductiveShiftInv_comp_shift (f : DirectSum ℕ E) :
    inductiveShiftInv j ι hcompat hinj ⟨inductiveShiftMap j f, by
      simpa using DFunLike.congr_fun (inductiveQuotientMap_comp_inductiveShiftMap hcompat) f⟩ =
      f := by
  ext m; rw [show inductiveShiftInv j ι hcompat hinj _ m = inductivePartialSum j _ m from
    sum_lof_inductivePartialSum_apply hcompat hinj _ m]
  induction m with
  | zero => exact inductiveShiftMap_apply_zero j f
  | succ m ih => rw [inductivePartialSum, ih, inductiveShiftMap_apply_succ, sub_add_cancel]

/-- Right-inverse identity: `σ (σ⁻¹ g) = g` for every `g ∈ ker q`. -/
theorem shift_comp_inductiveShiftInv (g : LinearMap.ker (inductiveQuotientMap ι)) :
    inductiveShiftMap j (inductiveShiftInv j ι hcompat hinj g) = g.1 := by
  ext m; cases m with
  | zero =>
    rw [inductiveShiftMap_apply_zero]; exact sum_lof_inductivePartialSum_apply hcompat hinj g 0
  | succ m =>
    rw [inductiveShiftMap_apply_succ,
      show inductiveShiftInv j ι hcompat hinj g (m + 1) = inductivePartialSum j g.1 (m + 1) from
        sum_lof_inductivePartialSum_apply hcompat hinj g (m + 1),
      show inductiveShiftInv j ι hcompat hinj g m = inductivePartialSum j g.1 m from
        sum_lof_inductivePartialSum_apply hcompat hinj g m,
      inductivePartialSum, add_sub_cancel_right]

end ShiftInverse

/-- Exactness in the middle: `range σ = ker q`. -/
theorem range_inductiveShiftMap_eq_ker_inductiveQuotientMap
    {j : ∀ m, E m →L[𝕜] E (m + 1)} {ι : ∀ m, E m →ₗ[𝕜] L}
    (hcompat : ∀ m, (ι (m + 1)).comp (j m).toLinearMap = ι m) (hinj : ∀ m, Injective (ι m)) :
    LinearMap.range (inductiveShiftMap j) = LinearMap.ker (inductiveQuotientMap ι) :=
  le_antisymm
    (by rintro _ ⟨f, rfl⟩
        simpa using DFunLike.congr_fun (inductiveQuotientMap_comp_inductiveShiftMap hcompat) f)
    (fun g hg ↦ ⟨inductiveShiftInv j ι hcompat hinj ⟨g, hg⟩,
      shift_comp_inductiveShiftInv j ι hcompat hinj ⟨g, hg⟩⟩)

end ResolutionShiftAlg

private lemma sum_range_sum_Ico_eq_sum_range_sum_range (M : ℕ) (a : ℕ → ℕ → ℝ) :
    ∑ m ∈ Finset.range M, ∑ k ∈ Finset.Ico (m + 1) M, a m k =
      ∑ k ∈ Finset.range M, ∑ m ∈ Finset.range k, a m k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero, Finset.sum_range_succ,
      ← ih, Finset.sum_congr rfl fun m hm ↦
        Finset.sum_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hm)) (a m),
      Finset.sum_add_distrib]

section ResolutionTopology
variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)] [∀ m, Module ℝ (E m)]
  [∀ m, IsScalarTower ℝ 𝕜 (E m)] [∀ m, TopologicalSpace (E m)]
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]

/-- The summation map `q : ⨁ E_m → L` is continuous into `strictLFTopology ι`. -/
theorem continuous_inductiveQuotientMap (ι : ∀ m, E m →ₗ[𝕜] L) :
    @Continuous (DirectSum ℕ E) L (directSumTopology E) (strictLFTopology ι)
      (inductiveQuotientMap ι) := by
  let _ : TopologicalSpace L := strictLFTopology ι
  rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp (DirectSum.lof ℝ ℕ E)
    (inductiveQuotientMap ι)]
  intro m
  rw [show inductiveQuotientMap ι ∘ DirectSum.lof ℝ ℕ E m = ι m from
    funext fun v ↦ inductiveQuotientMap_lof ι m v]
  exact continuous_incl ι m

/-- `strictLFTopology ι` coincides with the quotient topology from `directSumTopology E`. -/
theorem strictLFTopology_eq_coinduced_inductiveQuotientMap (ι : ∀ m, E m →ₗ[𝕜] L)
    (hcover : ∀ x : L, ∃ m y, ι m y = x) :
    strictLFTopology ι =
      TopologicalSpace.coinduced (inductiveQuotientMap ι) (directSumTopology E) := by
  let q := inductiveQuotientMap ι
  let _ : TopologicalSpace (DirectSum ℕ E) := directSumTopology E
  let tQ : TopologicalSpace L := TopologicalSpace.coinduced q (directSumTopology E)
  have hoq : @IsOpenQuotientMap (DirectSum ℕ E) L (directSumTopology E) tQ q :=
    @AddMonoidHom.isOpenQuotientMap_of_isQuotientMap (DirectSum ℕ E) _ (directSumTopology E) _ L _
      tQ _ _ _ q.toAddMonoidHom ⟨⟨rfl⟩, inductiveQuotientMap_surjective hcover⟩
  have hadd : @ContinuousAdd L tQ _ := by
    let _ : TopologicalSpace L := tQ; refine ⟨(hoq.prodMap hoq).continuous_comp_iff.mp ?_⟩
    rw [show ((fun p : L × L ↦ p.1 + p.2) ∘ Prod.map q q) = q ∘ fun p ↦ p.1 + p.2 from
      funext fun ⟨x, y⟩ ↦ by simp]; exact hoq.continuous.comp continuous_add
  have hneg : @ContinuousNeg L tQ _ := by
    let _ : TopologicalSpace L := tQ; refine ⟨hoq.continuous_comp_iff.mp ?_⟩
    rw [show (Neg.neg ∘ q) = q ∘ Neg.neg from funext fun x ↦ by simp]
    exact hoq.continuous.comp continuous_neg
  have hgrp : @IsTopologicalAddGroup L tQ _ := ⟨⟩
  have hsmul : @ContinuousSMul ℝ L _ _ tQ := by
    let _ : TopologicalSpace L := tQ
    refine ⟨(IsOpenQuotientMap.id.prodMap hoq).continuous_comp_iff.mp ?_⟩
    rw [show ((fun p : ℝ × L ↦ p.1 • p.2) ∘ Prod.map id q) =
        q ∘ fun p : ℝ × DirectSum ℕ E ↦ p.1 • p.2 from funext fun ⟨r, x⟩ ↦ by
      change r • q x = q (r • x)
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]]
    exact hoq.continuous.comp continuous_smul
  have hlc : @LocallyConvexSpace ℝ L _ _ _ _ tQ := by
    let _ : TopologicalSpace L := tQ
    rw [locallyConvexSpace_iff_exists_convex_subset_zero]; intro U hU
    obtain ⟨S, ⟨hS_zero, hS_open, hS_conv⟩, hSU⟩ :=
      (LocallyConvexSpace.convex_open_basis_zero ℝ (DirectSum ℕ E)).mem_iff.mp
        (hoq.continuous.continuousAt.preimage_mem_nhds (by simpa using hU))
    exact ⟨q '' S, (hoq.isOpenMap S hS_open).mem_nhds ⟨0, hS_zero, map_zero _⟩,
      hS_conv.linear_image (q.restrictScalars ℝ), Set.image_subset_iff.mpr hSU⟩
  refine le_antisymm ((TauCeti.FinalLocallyConvexTopology.le_iff _ tQ).mpr fun m ↦ ?_)
    (continuous_iff_coinduced_le.mp (continuous_inductiveQuotientMap ι))
  rw [show (ι m).restrictScalars ℝ = q ∘ DirectSum.lof ℝ ℕ E m from
    funext fun v ↦ (inductiveQuotientMap_lof ι m v).symm]
  exact @Continuous.comp (E m) (DirectSum ℕ E) L inferInstance (directSumTopology E) tQ
    (DirectSum.lof ℝ ℕ E m) q hoq.continuous (continuous_lof (𝕜 := 𝕜) m)

/-- The summation map `q : ⨁ E_m → L` is an open quotient map (both open and quotient). -/
theorem isOpenQuotientMap_inductiveQuotientMap (ι : ∀ m, E m →ₗ[𝕜] L)
    (hcover : ∀ x : L, ∃ m y, ι m y = x) :
    @IsOpenQuotientMap (DirectSum ℕ E) L (directSumTopology E) (strictLFTopology ι)
      (inductiveQuotientMap ι) :=
  let _ : TopologicalSpace (DirectSum ℕ E) := directSumTopology E
  let _ : TopologicalSpace L := strictLFTopology ι
  AddMonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := (inductiveQuotientMap ι).toAddMonoidHom)
    ⟨⟨strictLFTopology_eq_coinduced_inductiveQuotientMap ι hcover⟩,
      inductiveQuotientMap_surjective hcover⟩

/-- The shift map `σ : ⨁ E_m → ⨁ E_m` is continuous for `directSumTopology E`. -/
theorem continuous_inductiveShiftMap (j : ∀ m, E m →L[𝕜] E (m + 1)) :
    @Continuous (DirectSum ℕ E) (DirectSum ℕ E) (directSumTopology E) (directSumTopology E)
      (inductiveShiftMap j) := by
  let _ : TopologicalSpace (DirectSum ℕ E) := directSumTopology E
  rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp (DirectSum.lof ℝ ℕ E)
    (inductiveShiftMap j)]
  intro m
  rw [show (inductiveShiftMap j ∘ DirectSum.lof ℝ ℕ E m) =
      fun v ↦ DirectSum.lof 𝕜 ℕ E m v - DirectSum.lof 𝕜 ℕ E (m + 1) (j m v) from
    funext fun v ↦ inductiveShiftMap_lof j m v]
  exact (continuous_lof (𝕜 := 𝕜) m).sub ((continuous_lof (𝕜 := 𝕜) (m + 1)).comp (j m).continuous)

section Exactness

variable [∀ m, IsTopologicalAddGroup (E m)] [∀ m, ContinuousSMul 𝕜 (E m)]
  [∀ m, LocallyConvexSpace ℝ (E m)] {j : ∀ m, E m →L[𝕜] E (m + 1)} {ι : ∀ m, E m →ₗ[𝕜] L}
  (hcompat : ∀ m, (ι (m + 1)).comp (j m).toLinearMap = ι m) (hinj : ∀ m, Injective (ι m))
  (hcover : ∀ x : L, ∃ m y, ι m y = x) (hstrict : ∀ m, Topology.IsEmbedding (j m))
include hcompat hinj hcover hstrict

/-- **Continuity of `σ⁻¹` on `ker q` (Vogt--Palamodov backward-tail estimate)**. -/
theorem continuous_inductiveShiftInv :
    @Continuous (LinearMap.ker (inductiveQuotientMap ι)) (DirectSum ℕ E)
      (@instTopologicalSpaceSubtype _ _ (directSumTopology E)) (directSumTopology E)
      (inductiveShiftInv j ι hcompat hinj) := by
  let _ : TopologicalSpace (DirectSum ℕ E) := directSumTopology E
  let _ : TopologicalSpace L := strictLFTopology ι
  rw [WithSeminorms.continuous_iff_continuous_comp
    (withSeminorms_directSumTopology (𝕜 := 𝕜) (E := E))]
  intro p
  choose Q hQ_cont hQ_comp using fun m ↦
    exists_continuous_seminorm_comp_eq_of_strict hcompat hinj hcover hstrict m (p m).2
  let r : ∀ k, Seminorm 𝕜 (E k) := fun k ↦ ∑ m ∈ Finset.range k, (Q m).comp (ι k)
  have hr_cont (k : ℕ) : Continuous (r k) :=
    Seminorm.continuous_finsetSum fun m _ ↦ (hQ_cont m).comp (continuous_incl ι k)
  have hle : (directSumSeminormFamily 𝕜 E p).comp (inductiveShiftInv j ι hcompat hinj) ≤
      (directSumSeminorm r).comp (LinearMap.ker (inductiveQuotientMap ι)).subtype := by
    intro g; let M : ℕ := g.1.finite_support.toFinset.sup id + 1
    have hM_g (k : ℕ) (hk : g.1 k ≠ 0) : k < M :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (g.1.finite_support.mem_toFinset.mpr hk))
    have hinv_eq (m : ℕ) : inductiveShiftInv j ι hcompat hinj g m = inductivePartialSum j g.1 m :=
      sum_lof_inductivePartialSum_apply hcompat hinj g m
    have hM_inv (m : ℕ) (hm : inductiveShiftInv j ι hcompat hinj g m ≠ 0) : m < M := by
      by_contra! hge
      exact (hinv_eq m ▸ hm) (inductivePartialSum_eq_zero_of_ge hcompat hinj g.2 hM_g hge)
    change directSumSeminorm (fun m ↦ (p m).1) (inductiveShiftInv j ι hcompat hinj g) ≤
      directSumSeminorm r g.1
    rw [directSumSeminorm_apply_eq_sum _ _ (s := Finset.range M)
        (fun m hm ↦ Finset.mem_range.mpr (hM_inv m hm)),
      directSumSeminorm_apply_eq_sum _ _ (s := Finset.range M)
        (fun k hk ↦ Finset.mem_range.mpr (hM_g k hk))]
    have hterm (m : ℕ) (hm : m ∈ Finset.range M) :
        (p m).1 (inductiveShiftInv j ι hcompat hinj g m) ≤
          ∑ k ∈ Finset.Ico (m + 1) M, Q m (ι k (g.1 k)) := by
      rw [hinv_eq m, ← DFunLike.congr_fun (hQ_comp m) (inductivePartialSum j g.1 m)]
      have htail : ι m (inductivePartialSum j g.1 m) =
          - ∑ k ∈ Finset.Ico (m + 1) M, ι k (g.1 k) := by
        rw [incl_inductivePartialSum hcompat g.1 m]
        have hsplit := Finset.sum_range_add_sum_Ico (fun k ↦ ι k (g.1 k))
          (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
        rw [← inductiveQuotientMap_apply_eq_sum ι g.1
          (fun k hk ↦ Finset.mem_range.mpr (hM_g k hk)), g.2] at hsplit
        exact eq_neg_of_add_eq_zero_left hsplit
      change Q m (ι m (inductivePartialSum j g.1 m)) ≤ _
      rw [htail, map_neg_eq_map]
      exact Finset.le_sum_of_subadditive (Q m) (map_zero _).le (map_add_le_add _) _ _
    calc ∑ m ∈ Finset.range M, (p m).1 (inductiveShiftInv j ι hcompat hinj g m)
        ≤ ∑ m ∈ Finset.range M, ∑ k ∈ Finset.Ico (m + 1) M, Q m (ι k (g.1 k)) :=
          Finset.sum_le_sum hterm
      _ = ∑ k ∈ Finset.range M, ∑ m ∈ Finset.range k, Q m (ι k (g.1 k)) :=
          sum_range_sum_Ico_eq_sum_range_sum_range M fun m k ↦ Q m (ι k (g.1 k))
      _ = ∑ k ∈ Finset.range M, r k (g.1 k) := Finset.sum_congr rfl fun k _ ↦ by
          change _ = FunLike.coeAddMonoidHom _ _ _
            (∑ m ∈ Finset.range k, (Q m).comp (ι k)) (g.1 k)
          simp [map_sum]
  exact Seminorm.continuous_of_le
    ((continuous_directSumSeminorm r hr_cont).comp continuous_subtype_val) hle

/-- Bundled continuous linear isomorphism `⨁ E_m ≃L[𝕜] ker q` for a strict inductive sequence. -/
noncomputable def inductiveShiftEquivKer :
    let _ : TopologicalSpace (DirectSum ℕ E) := directSumTopology E
    DirectSum ℕ E ≃L[𝕜] LinearMap.ker (inductiveQuotientMap ι) :=
  let _ : TopologicalSpace (DirectSum ℕ E) := directSumTopology E
  ContinuousLinearEquiv.equivOfInverse
    { toLinearMap := (inductiveShiftMap j).codRestrict (LinearMap.ker (inductiveQuotientMap ι))
        fun f ↦ by
          simpa using DFunLike.congr_fun (inductiveQuotientMap_comp_inductiveShiftMap hcompat) f
      cont := (continuous_inductiveShiftMap j).subtype_mk _ }
    { toLinearMap := inductiveShiftInv j ι hcompat hinj
      cont := continuous_inductiveShiftInv hcompat hinj hcover hstrict }
    (inductiveShiftInv_comp_shift j ι hcompat hinj)
    (fun g ↦ Subtype.ext (shift_comp_inductiveShiftInv j ι hcompat hinj g))

/-- The shift map `σ : ⨁ E_m → ⨁ E_m` is a linear topological embedding. -/
theorem isEmbedding_inductiveShiftMap :
    @Topology.IsEmbedding (DirectSum ℕ E) (DirectSum ℕ E) (directSumTopology E)
      (directSumTopology E) (inductiveShiftMap j) :=
  let _ : TopologicalSpace (DirectSum ℕ E) := directSumTopology E
  Topology.IsEmbedding.subtypeVal.comp
    (inductiveShiftEquivKer hcompat hinj hcover hstrict).toHomeomorph.isEmbedding

/-- The range of `σ` is closed in `directSumTopology E` when every step `E m` is Hausdorff. -/
theorem isClosed_range_inductiveShiftMap [∀ m, T2Space (E m)] :
    @IsClosed (DirectSum ℕ E) (directSumTopology E) (Set.range (inductiveShiftMap j)) := by
  let _ : TopologicalSpace (DirectSum ℕ E) := directSumTopology E
  let _ : TopologicalSpace L := strictLFTopology ι
  have : T2Space L := t2Space_of_strict hcompat hinj hcover hstrict
  have hEq : Set.range (inductiveShiftMap j) = (inductiveQuotientMap ι) ⁻¹' {0} := by
    ext f; change f ∈ LinearMap.range (inductiveShiftMap j) ↔ inductiveQuotientMap ι f = 0
    rw [range_inductiveShiftMap_eq_ker_inductiveQuotientMap hcompat hinj]; rfl
  rw [hEq]; exact isClosed_singleton.preimage (continuous_inductiveQuotientMap ι)

/-- **Topological exactness of the Vogt--Palamodov resolution sequence `(D.1.5.5)`**. -/
theorem topologicallyExact_strictLF_resolution [∀ m, T2Space (E m)] :
    @Topology.IsEmbedding (DirectSum ℕ E) (DirectSum ℕ E) (directSumTopology E)
        (directSumTopology E) (inductiveShiftMap j) ∧
      @IsClosed (DirectSum ℕ E) (directSumTopology E) (Set.range (inductiveShiftMap j)) ∧
      LinearMap.range (inductiveShiftMap j) = LinearMap.ker (inductiveQuotientMap ι) ∧
      @IsOpenQuotientMap (DirectSum ℕ E) L (directSumTopology E) (strictLFTopology ι)
        (inductiveQuotientMap ι) :=
  ⟨isEmbedding_inductiveShiftMap hcompat hinj hcover hstrict,
    isClosed_range_inductiveShiftMap hcompat hinj hcover hstrict,
    range_inductiveShiftMap_eq_ker_inductiveQuotientMap hcompat hinj,
    isOpenQuotientMap_inductiveQuotientMap ι hcover⟩

end Exactness
end ResolutionTopology

/-! ### Part 5: Concrete nontrivial witness on `EuclideanSpace ℂ (Fin (m + 1))` and `ℕ →₀ ℂ` -/

section ConcreteWitness

/-- Zero-padding linear isometry `EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ]
EuclideanSpace ℂ (Fin (m + 2))`. -/
noncomputable def zeroPadLI (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 2)) where
  toFun v := WithLp.toLp 2 (Fin.lastCases (0 : ℂ) v.ofLp)
  map_add' u v := by ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  map_smul' c v := by ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1; rw [Fin.sum_univ_castSucc]; simp

/-- Continuous zero-padding transition map `EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ]
EuclideanSpace ℂ (Fin (m + 2))`. -/
noncomputable def zeroPadCLM (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 2)) :=
  (zeroPadLI m).toContinuousLinearMap

theorem isEmbedding_zeroPadCLM (m : ℕ) : Topology.IsEmbedding (zeroPadCLM m) :=
  (zeroPadLI m).isometry.isEmbedding

theorem isClosed_range_zeroPadCLM (m : ℕ) : IsClosed (Set.range (zeroPadCLM m)) :=
  (zeroPadLI m).isometry.isClosedEmbedding.isClosed_range

/-- Canonical inclusion of `EuclideanSpace ℂ (Fin (m + 1))` into `ℕ →₀ ℂ`. -/
noncomputable def finEuclideanToFinsupp (m : ℕ) : EuclideanSpace ℂ (Fin (m + 1)) →ₗ[ℂ] (ℕ →₀ ℂ) :=
  ∑ i : Fin (m + 1), (Finsupp.lsingle (i : ℕ)).comp (EuclideanSpace.projₗ (𝕜 := ℂ) i)

theorem finEuclideanToFinsupp_apply (m : ℕ) (v : EuclideanSpace ℂ (Fin (m + 1))) (k : ℕ) :
    finEuclideanToFinsupp m v k = if h : k < m + 1 then v ⟨k, h⟩ else 0 := by
  have hsum : finEuclideanToFinsupp m v = ∑ i : Fin (m + 1), Finsupp.single (i : ℕ) (v i) := by
    simp [finEuclideanToFinsupp, LinearMap.coe_sum, Finset.sum_apply, Finsupp.lsingle_apply]
  have heval : (∑ i : Fin (m + 1), Finsupp.single (i : ℕ) (v i)) k =
      ∑ i : Fin (m + 1), Finsupp.single (i : ℕ) (v i) k :=
    map_sum (Finsupp.applyAddHom k) (fun i : Fin (m + 1) ↦ Finsupp.single (i : ℕ) (v i)) _
  rw [hsum, heval]; split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi; exact Finsupp.single_eq_of_ne (fun h ↦ hi (Fin.ext h.symm))
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (fun h ↦ hk (h ▸ i.2))

theorem finEuclideanToFinsupp_comp_zeroPadCLM (m : ℕ) :
    (finEuclideanToFinsupp (m + 1)).comp (zeroPadCLM m).toLinearMap = finEuclideanToFinsupp m := by
  ext v k
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, finEuclideanToFinsupp_apply]
  by_cases hk : k < m + 1
  · have hk' : k < m + 2 := Nat.lt_succ_of_lt hk
    rw [dite_eq_left hk', dite_eq_left hk]
    change Fin.lastCases (0 : ℂ) v.ofLp (⟨k, hk⟩ : Fin (m + 1)).castSucc = v.ofLp ⟨k, hk⟩
    exact Fin.lastCases_castSucc _
  · rw [dite_eq_right hk]; by_cases hk' : k < m + 2
    · rw [dite_eq_left hk']; change Fin.lastCases (0 : ℂ) v.ofLp ⟨k, hk'⟩ = (0 : ℂ)
      rw [show (⟨k, hk'⟩ : Fin (m + 2)) = Fin.last (m + 1) by
        apply Fin.ext; simp only [Fin.val_last]; omega, Fin.lastCases_last]
    · rw [dite_eq_right hk']

theorem finEuclideanToFinsupp_injective (m : ℕ) : Injective (finEuclideanToFinsupp m) := fun u v h ↦
  by ext i; simpa [finEuclideanToFinsupp_apply, i.2] using DFunLike.congr_fun h (i : ℕ)

theorem finEuclideanToFinsupp_cover (x : ℕ →₀ ℂ) :
    ∃ m : ℕ, ∃ v : EuclideanSpace ℂ (Fin (m + 1)), finEuclideanToFinsupp m v = x := by
  let m : ℕ := x.support.sup id
  refine ⟨m, WithLp.toLp 2 fun i : Fin (m + 1) ↦ x i, ?_⟩
  ext k; rw [finEuclideanToFinsupp_apply]; by_cases hk : k < m + 1
  · simp [hk]
  · rw [dite_eq_right hk]; symm; by_contra hxk
    have hle : k ≤ m := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hxk); omega

/-- The inductive system `(EuclideanSpace ℂ (Fin (m + 1)), zeroPadCLM)` is strictly increasing. -/
theorem single_notMem_range_finEuclideanToFinsupp (m : ℕ) :
    Finsupp.single (m + 1) (1 : ℂ) ∉ Set.range (finEuclideanToFinsupp m) := by
  rintro ⟨v, hv⟩; have h := DFunLike.congr_fun hv (m + 1); simp [finEuclideanToFinsupp_apply] at h

/-- Complete nontrivial witness for `ℕ →₀ ℂ = lim EuclideanSpace ℂ (Fin (m + 1))`. -/
theorem topologicallyExact_finsuppStrictLF_resolution :
    let E : ℕ → Type := fun m ↦ EuclideanSpace ℂ (Fin (m + 1))
    @T2Space (ℕ →₀ ℂ) (strictLFTopology finEuclideanToFinsupp) ∧
      (∀ m, @Topology.IsEmbedding (E m) (ℕ →₀ ℂ) inferInstance
        (strictLFTopology finEuclideanToFinsupp) (finEuclideanToFinsupp m)) ∧
      (∀ m, @IsClosed (ℕ →₀ ℂ) (strictLFTopology finEuclideanToFinsupp)
        (Set.range (finEuclideanToFinsupp m))) ∧
      (∀ B : Set (ℕ →₀ ℂ),
        @Bornology.IsVonNBounded ℂ (ℕ →₀ ℂ) _ _ _ (strictLFTopology finEuclideanToFinsupp) B ↔
          ∃ m, B ⊆ Set.range (finEuclideanToFinsupp m) ∧
            Bornology.IsVonNBounded ℂ (finEuclideanToFinsupp m ⁻¹' B)) ∧
      (∀ K : Set (ℕ →₀ ℂ),
        @IsClosed (ℕ →₀ ℂ) (strictLFTopology finEuclideanToFinsupp) K →
        @Bornology.IsVonNBounded ℂ (ℕ →₀ ℂ) _ _ _ (strictLFTopology finEuclideanToFinsupp) K →
        @IsCompact (ℕ →₀ ℂ) (strictLFTopology finEuclideanToFinsupp) K) ∧
      (@Topology.IsEmbedding (DirectSum ℕ E) (DirectSum ℕ E) (directSumTopology E)
        (directSumTopology E) (inductiveShiftMap zeroPadCLM) ∧
      @IsClosed (DirectSum ℕ E) (directSumTopology E) (Set.range (inductiveShiftMap zeroPadCLM)) ∧
      LinearMap.range (inductiveShiftMap zeroPadCLM) =
        LinearMap.ker (inductiveQuotientMap finEuclideanToFinsupp) ∧
      @IsOpenQuotientMap (DirectSum ℕ E) (ℕ →₀ ℂ) (directSumTopology E)
        (strictLFTopology finEuclideanToFinsupp) (inductiveQuotientMap finEuclideanToFinsupp)) := by
  have : ∀ m, IsSchwartzSpace ℂ (EuclideanSpace ℂ (Fin (m + 1))) := fun m ↦
    let _ : IsNuclearSpace ℂ (EuclideanSpace ℂ (Fin (m + 1))) :=
      IsNuclearSpace.of_finiteDimensional
    IsNuclearSpace.toIsSchwartzSpace
  have hc := finEuclideanToFinsupp_comp_zeroPadCLM; have hi := finEuclideanToFinsupp_injective
  have hv := finEuclideanToFinsupp_cover; have he := isEmbedding_zeroPadCLM
  have hl := isClosed_range_zeroPadCLM
  exact ⟨t2Space_of_strict hc hi hv he, isEmbedding_incl_of_strict hc hi hv he,
    isClosed_range_incl_of_strict hc hi hv he hl,
    fun _ ↦ isVonNBounded_iff_exists_subset_image_of_strict hc hi hv he hl,
    fun _ hKc hKb ↦ isCompact_of_isClosed_isVonNBounded_of_strict hc hi hv he hl hKc hKb,
    topologicallyExact_strictLF_resolution hc hi hv he⟩

end ConcreteWitness
end LocallyConvex
