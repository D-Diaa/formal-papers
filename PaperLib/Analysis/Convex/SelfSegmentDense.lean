module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Self-Segment-Dense Sets and László–Viorel Finite-Hull Density

This module develops the theory of László and Viorel's *self-segment-dense* subsets $U \subseteq V$
of convex sets $V$ in real topological vector spaces, proves the László–Viorel finite-hull density
theorem showing that $\mathrm{conv}(A) \subseteq \overline{\mathrm{conv}(A) \cap U}$ for every
finite subset $A \subseteq U$ (with equality in Hausdorff spaces), establishes the one-dimensional
equivalence with ordinary density on $\mathbb{R}$, and provides concrete separating witnesses on
$[0, 1]$, $[0, 1]^2$, and the Hilbert sequence space $\ell^2$.

## Main declarations

- `ConvexAnalysis.IsSelfSegmentDenseIn`: predicate stating that $U \subseteq V$ is dense in the
  convex set $V$ and $[x, y] \subseteq \overline{[x, y] \cap U}$ for all $x, y \in U$, together
  with `ConvexAnalysis.isSelfSegmentDenseIn_def`, `ConvexAnalysis.isSelfSegmentDenseIn_iff`,
  `ConvexAnalysis.IsSelfSegmentDenseIn.subset`, `ConvexAnalysis.IsSelfSegmentDenseIn.convex`,
  `ConvexAnalysis.IsSelfSegmentDenseIn.dense`, `ConvexAnalysis.IsSelfSegmentDenseIn.segment_dense`,
  and `ConvexAnalysis.isSelfSegmentDenseIn_self`.
- `ConvexAnalysis.isSelfSegmentDenseIn_real_iff`: on $\mathbb{R}$, a subset $U$ of a convex set $V$
  is self-segment-dense in $V$ if and only if $V \subseteq \overline{U}$, illustrated by
  `ConvexAnalysis.isSelfSegmentDenseIn_Ioc_zero_one` and
  `ConvexAnalysis.isSelfSegmentDenseIn_Ioo_zero_one`.
- `ConvexAnalysis.IsSelfSegmentDenseIn.convexHull_finset_subset_closure_inter`,
  `ConvexAnalysis.IsSelfSegmentDenseIn.convexHull_subset_closure_inter`,
  `ConvexAnalysis.IsSelfSegmentDenseIn.closure_convexHull_finset_inter_eq`, and
  `ConvexAnalysis.IsSelfSegmentDenseIn.closure_convexHull_inter_eq`: the László–Viorel finite-hull
  density theorem and its Hausdorff equality form.
- `ConvexAnalysis.unitSquareDenseNotSegmentSet`,
  `ConvexAnalysis.unitSquare_subset_closure_unitSquareDenseNotSegmentSet`,
  `ConvexAnalysis.not_isSelfSegmentDenseIn_unitSquareDenseNotSegmentSet`,
  `ConvexAnalysis.closedUnitBall_subset_closure_weak_unitSphere`,
  `ConvexAnalysis.not_isSelfSegmentDenseIn_unitSphere`,
  `ConvexAnalysis.not_isSelfSegmentDenseIn_weak_unitSphere`, and
  `ConvexAnalysis.lpTwoUnitSphere_weakDense_and_not_isSelfSegmentDenseIn`: concrete separating
  witnesses in $[0, 1]^2$, general normed spaces, and $\ell^2$.
-/

public section

namespace ConvexAnalysis

/-! ### Self-Segment-Dense Sets -/

section Definition

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- A subset $U \subseteq V$ of a convex set $V$ in a real topological vector space is
*self-segment-dense in $V$* if $U$ is dense in $V$ ($V \subseteq \overline{U}$) and for every
$x, y \in U$, the intersection $[x, y] \cap U$ is dense in the line segment $[x, y]$. -/
@[expose] def IsSelfSegmentDenseIn (U V : Set X) : Prop :=
  U ⊆ V ∧ Convex ℝ V ∧ V ⊆ closure U ∧
    ∀ x ∈ U, ∀ y ∈ U, segment ℝ x y ⊆ closure (segment ℝ x y ∩ U)

/-- Definitional unfolding of `ConvexAnalysis.IsSelfSegmentDenseIn`. -/
lemma isSelfSegmentDenseIn_def (U V : Set X) :
    IsSelfSegmentDenseIn U V =
      (U ⊆ V ∧ Convex ℝ V ∧ V ⊆ closure U ∧
        ∀ x ∈ U, ∀ y ∈ U, segment ℝ x y ⊆ closure (segment ℝ x y ∩ U)) :=
  rfl

/-- Characterization of `ConvexAnalysis.IsSelfSegmentDenseIn`. -/
lemma isSelfSegmentDenseIn_iff {U V : Set X} :
    IsSelfSegmentDenseIn U V ↔
      U ⊆ V ∧ Convex ℝ V ∧ V ⊆ closure U ∧
        ∀ x ∈ U, ∀ y ∈ U, segment ℝ x y ⊆ closure (segment ℝ x y ∩ U) :=
  Iff.rfl

/-- If $U$ is self-segment-dense in $V$, then $U \subseteq V$. -/
lemma IsSelfSegmentDenseIn.subset {U V : Set X} (h : IsSelfSegmentDenseIn U V) : U ⊆ V :=
  h.1

/-- If $U$ is self-segment-dense in $V$, then $V$ is convex. -/
lemma IsSelfSegmentDenseIn.convex {U V : Set X} (h : IsSelfSegmentDenseIn U V) : Convex ℝ V :=
  h.2.1

/-- If $U$ is self-segment-dense in $V$, then $V \subseteq \overline{U}$. -/
lemma IsSelfSegmentDenseIn.dense {U V : Set X} (h : IsSelfSegmentDenseIn U V) :
    V ⊆ closure U :=
  h.2.2.1

/-- If $U$ is self-segment-dense in $V$ and $x, y \in U$, then
$[x, y] \subseteq \overline{[x, y] \cap U}$. -/
lemma IsSelfSegmentDenseIn.segment_dense {U V : Set X} (h : IsSelfSegmentDenseIn U V)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    segment ℝ x y ⊆ closure (segment ℝ x y ∩ U) :=
  h.2.2.2 x hx y hy

/-- Every convex subset $V$ of a real topological vector space is self-segment-dense in itself. -/
lemma isSelfSegmentDenseIn_self {V : Set X} (hV : Convex ℝ V) : IsSelfSegmentDenseIn V V := by
  refine ⟨Set.Subset.rfl, hV, subset_closure, fun x hx y hy ↦ ?_⟩
  rw [Set.inter_eq_left.mpr (hV.segment_subset hx hy)]
  exact subset_closure

end Definition

/-! ### One-Dimensional Equivalence on $\mathbb{R}$ -/

section Real

private lemma real_segment_subset_closure_of_lt {U V : Set ℝ} (hUV : U ⊆ V)
    (hV : Convex ℝ V) (hdense : V ⊆ closure U) {x y : ℝ} (hxy : x < y)
    (hx : x ∈ U) (hy : y ∈ U) :
    segment ℝ x y ⊆ closure (segment ℝ x y ∩ U) := by
  have hIoo : Set.Ioo x y ⊆ closure (segment ℝ x y ∩ U) := by
    intro z hzIoo
    have hzV : z ∈ V := hV.segment_subset (hUV hx) (hUV hy)
      ((segment_eq_Icc hxy.le).symm ▸ Set.Ioo_subset_Icc_self hzIoo)
    rw [mem_closure_iff]
    intro O hO hzO
    obtain ⟨u, ⟨huO, huIoo⟩, huU⟩ :=
      mem_closure_iff.mp (hdense hzV) (O ∩ Set.Ioo x y) (hO.inter isOpen_Ioo) ⟨hzO, hzIoo⟩
    exact ⟨u, huO, (segment_eq_Icc hxy.le).symm ▸ Set.Ioo_subset_Icc_self huIoo, huU⟩
  nth_rw 1 [segment_eq_Icc hxy.le]
  rw [← closure_Ioo hxy.ne]
  exact closure_minimal hIoo isClosed_closure

/-- On $\mathbb{R}$, a subset $U$ of a convex set $V$ is self-segment-dense in $V$ if and only
if $V \subseteq \overline{U}$. -/
theorem isSelfSegmentDenseIn_real_iff {U V : Set ℝ} (hUV : U ⊆ V) (hV : Convex ℝ V) :
    IsSelfSegmentDenseIn U V ↔ V ⊆ closure U := by
  refine ⟨fun h ↦ h.dense, fun hdense ↦ ⟨hUV, hV, hdense, fun x hx y hy ↦ ?_⟩⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact real_segment_subset_closure_of_lt hUV hV hdense hxy hx hy
  · rw [segment_same]
    intro z hz
    exact subset_closure ⟨hz, hz ▸ hx⟩
  · rw [segment_symm]
    exact real_segment_subset_closure_of_lt hUV hV hdense hyx hy hx

/-- The half-open interval $(0, 1]$ is self-segment-dense in $[0, 1]$. -/
theorem isSelfSegmentDenseIn_Ioc_zero_one :
    IsSelfSegmentDenseIn (Set.Ioc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  rw [isSelfSegmentDenseIn_real_iff Set.Ioc_subset_Icc_self (convex_Icc (0 : ℝ) 1),
    closure_Ioc (zero_ne_one' ℝ)]

/-- The open interval $(0, 1)$ is self-segment-dense in $[0, 1)$. -/
theorem isSelfSegmentDenseIn_Ioo_zero_one :
    IsSelfSegmentDenseIn (Set.Ioo (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) := by
  rw [isSelfSegmentDenseIn_real_iff Set.Ioo_subset_Ico_self (convex_Ico (0 : ℝ) 1),
    closure_Ioo (zero_ne_one' ℝ)]
  exact Set.Ico_subset_Icc_self

end Real

/-! ### László–Viorel Finite-Hull Density Theorem -/

section FiniteHull

attribute [local instance] Convexity.ConvexSpace.ofModule
  Convexity.IsModuleConvexSpace.of_module in
private lemma isClosed_convexHull_of_finite
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul ℝ X] [T2Space X]
    {A : Set X} (hA : A.Finite) :
    IsClosed (convexHull ℝ A) := by
  have := hA.to_subtype
  have := Fintype.ofFinite A
  rw [Set.convexHull_eq_range_iConvexComb, Convexity.StdSimplex.coe_affineMapMk_of_fintype]
  exact (isCompact_range (by fun_prop)).isClosed

/-- **László–Viorel Finite-Hull Density Theorem**: If $U$ is self-segment-dense in $V$ and
$s \subseteq U$ is a finite subset, then
$\mathrm{conv}(s) \subseteq \overline{\mathrm{conv}(s) \cap U}$. -/
theorem IsSelfSegmentDenseIn.convexHull_finset_subset_closure_inter
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul ℝ X]
    {U V : Set X} (hUV : IsSelfSegmentDenseIn U V)
    (s : Finset X) (hs : (s : Set X) ⊆ U) :
    convexHull ℝ (s : Set X) ⊆ closure (convexHull ℝ (s : Set X) ∩ U) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert a s _ ih =>
    have haU : a ∈ U := hs (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
    have hsU : (s : Set X) ⊆ U :=
      fun y hy ↦ hs (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy))
    have ih' := ih hsU
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · have hsing : ((insert a (∅ : Finset X) : Finset X) : Set X) = {a} := by ext; simp
      rw [hsing, convexHull_singleton]
      intro x hx
      exact subset_closure ⟨hx, hx ▸ haU⟩
    · intro x hx
      rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.mpr hsne),
        mem_convexJoin] at hx
      rcases hx with ⟨a', ha', y, hyHull, hxseg⟩
      rw [Set.mem_singleton_iff] at ha'
      rw [ha'] at hxseg
      rw [segment_eq_image] at hxseg
      rcases hxseg with ⟨t, ⟨ht0, ht1⟩, hxt⟩
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · rw [← hxt]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact subset_closure
          ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self a s)), haU⟩
      · rw [← hxt, mem_closure_iff]
        intro W hW hxW
        let φ : X → X := fun y' ↦ (1 - t) • a + t • y'
        have hφ : Continuous φ := by fun_prop
        have hyW : y ∈ φ ⁻¹' W := hxW
        obtain ⟨u, huW, huHull, huU⟩ :=
          mem_closure_iff.mp (ih' hyHull) (φ ⁻¹' W) (hW.preimage hφ) hyW
        have hφu_seg : φ u ∈ segment ℝ a u := by
          rw [segment_eq_image]
          exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
        obtain ⟨w, hwW, hwseg, hwU⟩ :=
          mem_closure_iff.mp (hUV.segment_dense haU huU hφu_seg) W hW huW
        have ha_ins : a ∈ convexHull ℝ ((insert a s : Finset X) : Set X) :=
          subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        have hu_ins : u ∈ convexHull ℝ ((insert a s : Finset X) : Set X) :=
          convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert a s)) huHull
        exact ⟨w, hwW, (convex_convexHull ℝ _).segment_subset ha_ins hu_ins hwseg, hwU⟩

/-- If $U$ is self-segment-dense in $V$ and $A \subseteq U$ is finite, then
$\mathrm{conv}(A) \subseteq \overline{\mathrm{conv}(A) \cap U}$. -/
theorem IsSelfSegmentDenseIn.convexHull_subset_closure_inter
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul ℝ X]
    {U V A : Set X} (hUV : IsSelfSegmentDenseIn U V) (hA : A.Finite) (hAU : A ⊆ U) :
    convexHull ℝ A ⊆ closure (convexHull ℝ A ∩ U) := by
  rw [← hA.coe_toFinset] at hAU ⊢
  exact hUV.convexHull_finset_subset_closure_inter hA.toFinset hAU

/-- If $X$ is Hausdorff, $U$ is self-segment-dense in $V$, and $s \subseteq U$ is a finite set,
then $\overline{\mathrm{conv}(s) \cap U} = \mathrm{conv}(s)$. -/
theorem IsSelfSegmentDenseIn.closure_convexHull_finset_inter_eq
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul ℝ X] [T2Space X]
    {U V : Set X} (hUV : IsSelfSegmentDenseIn U V)
    (s : Finset X) (hs : (s : Set X) ⊆ U) :
    closure (convexHull ℝ (s : Set X) ∩ U) = convexHull ℝ (s : Set X) :=
  Set.Subset.antisymm
    (closure_minimal Set.inter_subset_left (isClosed_convexHull_of_finite s.finite_toSet))
    (hUV.convexHull_finset_subset_closure_inter s hs)

/-- If $X$ is Hausdorff, $U$ is self-segment-dense in $V$, and $A \subseteq U$ is finite, then
$\overline{\mathrm{conv}(A) \cap U} = \mathrm{conv}(A)$. -/
theorem IsSelfSegmentDenseIn.closure_convexHull_inter_eq
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul ℝ X] [T2Space X]
    {U V A : Set X} (hUV : IsSelfSegmentDenseIn U V) (hA : A.Finite) (hAU : A ⊆ U) :
    closure (convexHull ℝ A ∩ U) = convexHull ℝ A := by
  rw [← hA.coe_toFinset] at hAU ⊢
  exact hUV.closure_convexHull_finset_inter_eq hA.toFinset hAU

end FiniteHull

/-! ### Concrete Separating Witnesses in $[0, 1]^2$ and $\ell^2$ -/

section Witnesses

/-- The subset $N \subseteq [0, 1]^2$ obtained by removing the open horizontal midline
$(0, 1) \times \{1 / 2\}$ from $[0, 1]^2$ while retaining its endpoints $(0, 1/2)$ and
$(1, 1/2)$. -/
@[expose] noncomputable def unitSquareDenseNotSegmentSet : Set (Fin 2 → ℝ) :=
  {x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) | x 1 ≠ 1 / 2} ∪
    {![0, 1 / 2], ![1, 1 / 2]}

/-- Definitional unfolding of `ConvexAnalysis.unitSquareDenseNotSegmentSet`. -/
lemma unitSquareDenseNotSegmentSet_def :
    unitSquareDenseNotSegmentSet =
      {x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) | x 1 ≠ 1 / 2} ∪
        {![0, 1 / 2], ![1, 1 / 2]} :=
  rfl

/-- Membership characterization for `ConvexAnalysis.unitSquareDenseNotSegmentSet`. -/
@[simp, grind =]
lemma mem_unitSquareDenseNotSegmentSet_iff {x : Fin 2 → ℝ} :
    x ∈ unitSquareDenseNotSegmentSet ↔
      (x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) ∧ x 1 ≠ 1 / 2) ∨
        x ∈ ({![0, 1 / 2], ![1, 1 / 2]} : Set (Fin 2 → ℝ)) :=
  Iff.rfl

/-- The unit square $[0, 1]^2$ is contained in the closure of
`ConvexAnalysis.unitSquareDenseNotSegmentSet`. -/
theorem unitSquare_subset_closure_unitSquareDenseNotSegmentSet :
    Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) ⊆
      closure unitSquareDenseNotSegmentSet := by
  intro x hx
  by_cases hx1 : x 1 = 1 / 2
  · let u : ℕ → Fin 2 → ℝ := fun n ↦ ![x 0, 1 / 2 + 1 / ((n : ℝ) + 3)]
    have hu_mem : ∀ n : ℕ, u n ∈ unitSquareDenseNotSegmentSet := by
      intro n
      refine Or.inl ⟨fun i _ ↦ ?_, ?_⟩
      · fin_cases i
        · exact hx 0 (Set.mem_univ 0)
        · dsimp [u]
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          constructor <;> linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < n + 3),
            one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ n + 3)]
      · dsimp [u]
        linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds x) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simp [u]
      · have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop (3 : ℝ) tendsto_natCast_atTop_atTop)
        simpa [u, hx1] using tendsto_const_nhds.add h0
    exact mem_closure_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
  · exact subset_closure (Or.inl ⟨hx, hx1⟩)

/-- `ConvexAnalysis.unitSquareDenseNotSegmentSet` is dense in $[0, 1]^2$ yet fails to be
self-segment-dense in $[0, 1]^2$. -/
theorem not_isSelfSegmentDenseIn_unitSquareDenseNotSegmentSet :
    ¬ IsSelfSegmentDenseIn unitSquareDenseNotSegmentSet
      (Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) := by
  intro h
  let p₀ : Fin 2 → ℝ := ![0, 1 / 2]
  let p₁ : Fin 2 → ℝ := ![1, 1 / 2]
  have hp₀ : p₀ ∈ unitSquareDenseNotSegmentSet := Or.inr (Set.mem_insert p₀ {p₁})
  have hp₁ : p₁ ∈ unitSquareDenseNotSegmentSet :=
    Or.inr (Set.mem_insert_of_mem p₀ (Set.mem_singleton p₁))
  have hseg : segment ℝ p₀ p₁ ⊆ closure (segment ℝ p₀ p₁ ∩ unitSquareDenseNotSegmentSet) :=
    h.segment_dense hp₀ hp₁
  have hinter : segment ℝ p₀ p₁ ∩ unitSquareDenseNotSegmentSet ⊆ {p₀, p₁} := by
    rintro z ⟨⟨a, b, _, _, hab, rfl⟩, hz⟩
    rcases hz with ⟨_, hz1⟩ | hzpair
    · exfalso
      apply hz1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p₀, p₁,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
    · exact hzpair
  have hclosed : IsClosed ({p₀, p₁} : Set (Fin 2 → ℝ)) :=
    (Set.toFinite ({p₀, p₁} : Set (Fin 2 → ℝ))).isClosed
  let m : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hm_seg : m ∈ segment ℝ p₀ p₁ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [p₀, p₁, m]
    norm_num
  have hm_pair : m ∈ ({p₀, p₁} : Set (Fin 2 → ℝ)) :=
    closure_minimal hinter hclosed (hseg hm_seg)
  rcases hm_pair with hm0 | hm1
  · have h0 := congr_fun hm0 0
    simp [m, p₀] at h0
  · have h0 := congr_fun hm1 0
    simp [m, p₁] at h0

private lemma lpTwo_not_finiteDimensional :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfd
  let d := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let T : (Fin (d + 1) → ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    { toFun := fun c ↦ ∑ i : Fin (d + 1), c i • lp.single 2 (i : ℕ) (1 : ℝ)
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext j
    have hj : (T c) (j : ℕ) = 0 := by rw [hc]; rfl
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_sum, lp.coeFn_smul,
      lp.coeFn_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Fin.val_inj, mul_ite, mul_one, mul_zero] at hj
    simpa using hj
  have hle := LinearMap.finrank_le_finrank_of_injective hTinj
  rw [Module.finrank_fin_fun] at hle
  omega

/-- In the Hilbert sequence space $E = \ell^2(\mathbb{N}, \mathbb{R})$, the unit sphere
$S = \{x \in E : \Vert x \Vert = 1\}$ is dense in the closed unit ball
$B = \{x \in E : \Vert x \Vert \le 1\}$ with respect to the weak topology on $E$, yet $S$ fails
to be self-segment-dense in $B$ in both the norm topology and the weak topology. -/
theorem lpTwoUnitSphere_weakDense_and_not_isSelfSegmentDenseIn :
    toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) '' {x : lp (fun _ : ℕ ↦ ℝ) 2 | ‖x‖ ≤ 1} ⊆
      closure
        (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) '' {x : lp (fun _ : ℕ ↦ ℝ) 2 | ‖x‖ = 1}) ∧
      ¬ IsSelfSegmentDenseIn {x : lp (fun _ : ℕ ↦ ℝ) 2 | ‖x‖ = 1}
          {x : lp (fun _ : ℕ ↦ ℝ) 2 | ‖x‖ ≤ 1} ∧
      ¬ IsSelfSegmentDenseIn
          (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) '' {x : lp (fun _ : ℕ ↦ ℝ) 2 | ‖x‖ = 1})
          (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) '' {x : lp (fun _ : ℕ ↦ ℝ) 2 | ‖x‖ ≤ 1}) := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let S : Set E := {x | ‖x‖ = 1}
  let B : Set E := {x | ‖x‖ ≤ 1}
  let e₀ : E := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hp : (0 : ENNReal) < 2 := zero_lt_two
    dsimp [e₀]
    rw [lp.norm_single hp, norm_one]
  have hneg_norm : ‖-e₀‖ = 1 := by simp [he₀_norm]
  have hinter_pair : segment ℝ e₀ (-e₀) ∩ S ⊆ {e₀, -e₀} := by
    rintro z ⟨⟨a, b, ha, hb, hab, rfl⟩, hzS⟩
    have hcomb : a • e₀ + b • (-e₀) = (a - b) • e₀ := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    have habs : |a - b| = 1 := by
      have hz1 : ‖(a - b) • e₀‖ = 1 := hcomb ▸ hzS
      rwa [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one] at hz1
    rcases abs_eq (zero_le_one' ℝ) |>.mp habs with h1 | hm1
    · left
      have ha1 : a = 1 := by linarith
      have hb0 : b = 0 := by linarith
      simp [ha1, hb0]
    · right
      have ha0 : a = 0 := by linarith
      have hb1 : b = 1 := by linarith
      simp [ha0, hb1]
  have hzero_seg : (0 : E) ∈ segment ℝ e₀ (-e₀) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, sub_self, zero_smul]
  have hzero_not_pair : (0 : E) ∉ ({e₀, -e₀} : Set E) := by
    rintro (h0 | h0)
    · have := congr_arg norm h0
      simp [he₀_norm] at this
    · have := congr_arg norm h0
      simp [hneg_norm] at this
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hxB, rfl⟩
    change ‖x‖ ≤ 1 at hxB
    rcases eq_or_lt_of_le hxB with hx1 | hxlt
    · exact subset_closure ⟨x, hx1, rfl⟩
    · rw [mem_closure_iff]
      intro W hW hxW
      let Φ : WeakSpace ℝ E → (E →L[ℝ] ℝ) → ℝ :=
        fun y f ↦ f ((toWeakSpace ℝ E).symm y)
      have hΦ : Topology.IsEmbedding Φ :=
        WeakBilin.isEmbedding (B := (topDualPairing ℝ E).flip) fun u v huv ↦ by
          by_contra hne
          obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
          exact hf congr($huv f)
      rw [hΦ.isOpen_iff] at hW
      rcases hW with ⟨U, hU, rfl⟩
      obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.mp hU _ hxW
      let L : E →ₗ[ℝ] (I → ℝ) :=
        { toFun := fun y f ↦ f.1 y
          map_add' := fun y₁ y₂ ↦ by ext f; exact map_add f.1 y₁ y₂
          map_smul' := fun r y ↦ by ext f; exact map_smul f.1 r y }
      have hker : LinearMap.ker L ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
        exact lpTwo_not_finiteDimensional (FiniteDimensional.of_injective L hinj)
      obtain ⟨v, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hv_zero : ∀ f ∈ I, f v = 0 := by
        intro f hf
        exact congr_fun (LinearMap.mem_ker.mp hvker) ⟨f, hf⟩
      have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
      let T : ℝ → ℝ := fun t ↦ ‖x + t • v‖
      have hTcont : Continuous T := by fun_prop
      have hT0 : T 0 < 1 := by simpa [T] using hxlt
      let M : ℝ := (1 + ‖x‖) / ‖v‖
      have hMpos : 0 < M := div_pos (by positivity) hvnorm
      have hTM : 1 ≤ T M := by
        have hsub : ‖M • v‖ - ‖x‖ ≤ ‖x + M • v‖ := by
          have := norm_sub_le (x + M • v) x
          rw [add_sub_cancel_left] at this
          linarith
        have hMv : ‖M • v‖ = 1 + ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hMpos.le, div_mul_cancel₀ _ hvnorm.ne']
        dsimp [T]
        linarith
      obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc hMpos.le hTcont.continuousOn ⟨hT0.le, hTM⟩
      refine ⟨toWeakSpace ℝ E (x + t₀ • v), ?_, ⟨x + t₀ • v, ht₀, rfl⟩⟩
      apply hIU
      intro f hf
      have hfI : f ∈ I := hf
      have hfeq : Φ (toWeakSpace ℝ E (x + t₀ • v)) f = Φ (toWeakSpace ℝ E x) f := by
        simp [Φ, map_add, map_smul, hv_zero f hfI]
      rw [hfeq]
      exact (hu f hf).2
  · intro h
    have hclosed : IsClosed ({e₀, -e₀} : Set E) := (Set.toFinite ({e₀, -e₀} : Set E)).isClosed
    have hsub := closure_minimal hinter_pair hclosed
    exact hzero_not_pair (hsub (h.segment_dense he₀_norm hneg_norm hzero_seg))
  · intro h
    let φ := toWeakSpace ℝ E
    have hclosed : IsClosed ({φ e₀, φ (-e₀)} : Set (WeakSpace ℝ E)) :=
      (Set.toFinite ({φ e₀, φ (-e₀)} : Set (WeakSpace ℝ E))).isClosed
    have hinter_w :
        segment ℝ (φ e₀) (φ (-e₀)) ∩ (φ '' S) ⊆ {φ e₀, φ (-e₀)} := by
      rintro z ⟨⟨a, b, ha, hb, hab, hzab⟩, w, hwS, rfl⟩
      have hlin : a • φ e₀ + b • φ (-e₀) = φ (a • e₀ + b • (-e₀)) := by
        rw [map_add, map_smul, map_smul]
      have hyw : a • e₀ + b • (-e₀) = w := φ.injective (hlin.symm.trans hzab)
      have hyseg : w ∈ segment ℝ e₀ (-e₀) := ⟨a, b, ha, hb, hab, hyw⟩
      rcases hinter_pair ⟨hyseg, hwS⟩ with h0 | h1
      · exact Or.inl (congr_arg φ h0)
      · exact Or.inr (congr_arg φ h1)
    have h0seg : (0 : WeakSpace ℝ E) ∈ segment ℝ (φ e₀) (φ (-e₀)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [← map_smul, ← map_smul, ← map_add, smul_neg, ← sub_eq_add_neg, ← sub_smul,
        sub_self, zero_smul, map_zero]
    have h0mem := closure_minimal hinter_w hclosed
      (h.segment_dense ⟨e₀, he₀_norm, rfl⟩ ⟨-e₀, hneg_norm, rfl⟩ h0seg)
    rcases h0mem with h0 | h1
    · exact hzero_not_pair (Or.inl (φ.injective (by simpa [φ] using h0)))
    · exact hzero_not_pair (Or.inr (φ.injective (by simpa [φ] using h1)))

end Witnesses

end ConvexAnalysis

end
