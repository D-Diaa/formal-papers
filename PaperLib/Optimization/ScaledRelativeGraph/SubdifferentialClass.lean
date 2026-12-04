module

public import PaperLib.Optimization.ScaledRelativeGraph.Arc
public import PaperLib.Optimization.Convex.ConvexInterpolation.Interpolation
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Scaled Relative Graphs of Convex Subdifferential Classes

Characterizations of the subdifferential operator classes `∂ℱ_{μ, L}` (`subdiffClass μ L`), their
SRG-full hulls `srgHull (subdiffClass μ L)`, their exact scaled relative graphs and resolvent SRGs,
the right-arc property of the SRG-full hulls, and the non-SRG-fullness of `subdiffClass μ L`.

## Main declarations

- `MonotoneOperator.subdiffClass`: class of subdifferentials `∂f` (`IsSmoothStronglyConvex μ L`).
- `MonotoneOperator.srgHull`: smallest SRG-full class containing a given operator class `𝒜`.
- `MonotoneOperator.classSRG_subdiffClass_top` / `finiteClassSRG_subdiffClass_top`:
  exact SRG of `∂ℱ_{μ, ∞}`.
- `MonotoneOperator.classSRG_subdiffClass_coe` / `finiteClassSRG_subdiffClass_coe`:
  exact SRG of `∂ℱ_{μ, L₀}`.
- `MonotoneOperator.classSRG_classResolvent_subdiffClass_top` / `_coe`: resolvent SRG formulas.
- `MonotoneOperator.hasRightArcProperty_srgHull_subdiffClass`: right-arc property of the SRG hull.
- `MonotoneOperator.not_isSRGFull_subdiffClass`: `∂ℱ_{μ, L}` is not SRG-full for `0 ≤ μ < L`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators NNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace MonotoneOperator

universe u v

private abbrev E2 : Type v := PiLp 2 (fun _ : ULift.{v} (Fin 2) ↦ ℝ)

private noncomputable def vec2 (a b : ℝ) : E2.{v} :=
  WithLp.toLp 2 fun i ↦ if i.down = 0 then a else b

private lemma vec2_zero : vec2.{v} 0 0 = 0 := by
  apply (WithLp.ofLp_injective 2); funext i; simp [vec2]

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2.{v} a₁ b₁, vec2.{v} a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  have huniv : (Finset.univ : Finset (ULift.{v} (Fin 2))) = {ULift.up 0, ULift.up 1} := by
    ext ⟨j⟩; fin_cases j <;> simp
  have hne : (ULift.up 0 : ULift.{v} (Fin 2)) ≠ ULift.up 1 := fun h ↦
    Fin.zero_ne_one (congrArg ULift.down h)
  rw [PiLp.inner_apply, huniv, Finset.sum_pair hne]; simp [vec2, mul_comm]

private lemma norm_sq_vec2 (a b : ℝ) : ‖vec2.{v} a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]; ring

private lemma vec2_one_zero_ne_zero : vec2.{v} 1 0 ≠ 0 := fun h ↦ by
  have hn := congrArg (fun v : E2.{v} ↦ ‖v‖ ^ 2) h
  norm_num [norm_sq_vec2] at hn

private lemma norm_vec2_one_zero : ‖vec2.{v} 1 0‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_vec2]; ring)

private noncomputable def rotScale (z : ℂ) (x : E2.{v}) : E2.{v} :=
  vec2 (z.re * x.ofLp (ULift.up 0) - z.im * x.ofLp (ULift.up 1))
    (z.im * x.ofLp (ULift.up 0) + z.re * x.ofLp (ULift.up 1))

private lemma vec2_eq_of_any (x : E2.{v}) :
    x = vec2 (x.ofLp (ULift.up 0)) (x.ofLp (ULift.up 1)) := by
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2]

private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2.{v} a₁ b₁ - vec2.{v} a₂ b₂ = vec2.{v} (a₁ - a₂) (b₁ - b₂) := by
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2]

private lemma rotScale_apply_vec2 (z : ℂ) (a b : ℝ) :
    rotScale.{v} z (vec2 a b) = vec2 (z.re * a - z.im * b) (z.im * a + z.re * b) := by
  dsimp only [rotScale]; simp [vec2]

private lemma rotScale_sub (z : ℂ) (x y : E2.{v}) :
    rotScale z x - rotScale z y =
      vec2 (z.re * (x - y).ofLp (ULift.up 0) - z.im * (x - y).ofLp (ULift.up 1))
        (z.im * (x - y).ofLp (ULift.up 0) + z.re * (x - y).ofLp (ULift.up 1)) := by
  dsimp only [rotScale]; rw [vec2_sub]; congr 1 <;> simp <;> ring

private lemma norm_rotScale_sub (z : ℂ) (x y : E2.{v}) :
    ‖rotScale z x - rotScale z y‖ = ‖z‖ * ‖x - y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, rotScale_sub, norm_sq_vec2]
  have hxy := norm_sq_vec2 ((x - y).ofLp (ULift.up 0)) ((x - y).ofLp (ULift.up 1))
  rw [← vec2_eq_of_any (x - y)] at hxy
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
  rw [hxy, hz]; ring

private lemma inner_rotScale_sub (z : ℂ) (x y : E2.{v}) :
    ⟪x - y, rotScale z x - rotScale z y⟫_ℝ = z.re * ‖x - y‖ ^ 2 := by
  have hxy_eq := vec2_eq_of_any (x - y)
  have hxy_sq := norm_sq_vec2 ((x - y).ofLp (ULift.up 0)) ((x - y).ofLp (ULift.up 1))
  rw [← hxy_eq] at hxy_sq
  conv_lhs => rw [hxy_eq, rotScale_sub]
  rw [inner_vec2, hxy_sq]; ring

private lemma srgPoint_vec2_pair (z : ℂ) :
    ({srgPoint (vec2.{v} z.re z.im) 0 (vec2.{v} 1 0) 0 true,
      srgPoint (vec2.{v} z.re z.im) 0 (vec2.{v} 1 0) 0 false} : Set ℂ) = {z, conj z} := by
  let p := srgPoint (vec2.{v} z.re z.im) 0 (vec2.{v} 1 0) 0 true
  have hp_false : srgPoint (vec2.{v} z.re z.im) 0 (vec2.{v} 1 0) 0 false = conj p :=
    (conj_srgPoint (vec2.{v} z.re z.im) 0 (vec2.{v} 1 0) 0 true).symm
  have hre : p.re = z.re := by
    dsimp only [p]; rw [srgPoint_re _ _ vec2_one_zero_ne_zero, sub_zero, sub_zero,
      norm_vec2_one_zero, inner_vec2]; ring
  have hnorm : ‖p‖ ^ 2 = ‖z‖ ^ 2 := by
    dsimp only [p]; rw [norm_srgPoint, sub_zero, sub_zero, norm_vec2_one_zero, div_one,
      norm_sq_vec2]
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z)
  have him_sq : p.im ^ 2 = z.im ^ 2 := by
    have hp : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq p).symm
    have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
    linarith [hp, hz, show p.re ^ 2 = z.re ^ 2 by rw [hre]]
  change ({p, srgPoint (vec2.{v} z.re z.im) 0 (vec2.{v} 1 0) 0 false} : Set ℂ) = {z, conj z}
  rw [hp_false]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · rw [show p = z from Complex.ext hre him]
  · rw [show p = conj z from Complex.ext (by simp [hre]) (by simp [him]),
      Complex.conj_conj, Set.pair_comm]

private lemma norm_sub_coe_real_sq (z : ℂ) (a : ℝ) :
    ‖z - (a : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * a * z.re + a ^ 2 := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
  have hza : ‖z - (a : ℂ)‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq (z - (a : ℂ))).symm
  rw [hza, hz]; ring

private lemma norm_one_sub_coe_mul_sq (c : ℝ) (w : ℂ) :
    ‖(1 : ℂ) - (c : ℂ) * w‖ ^ 2 = 1 - 2 * c * w.re + c ^ 2 * ‖w‖ ^ 2 := by
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq w).symm
  have h1 : ‖(1 : ℂ) - (c : ℂ) * w‖ ^ 2 = (1 - c * w.re) ^ 2 + (-(c * w.im)) ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq ((1 : ℂ) - (c : ℂ) * w)).symm
  rw [h1, hw]; ring

/-! ### Subdifferential Operator Classes and SRG-Full Hulls -/

/-- Class `∂ℱ_{μ, L}` of subdifferential operators `∂φ` of proper closed `μ`-strongly convex
functions `φ : H → EReal` with `L`-Lipschitz subgradients across real Hilbert spaces `H`. -/
@[expose] def subdiffClass (μ : ℝ) (L : WithTop ℝ) : Set HilbertOperator.{u} :=
  {A | ∃ φ : A.Space → EReal,
    PaperLib.Optimization.IsSmoothStronglyConvex μ L φ ∧
      A.op = TauCeti.subdifferential (innerₗ A.Space) φ}

/-- Definitional unfolding of `MonotoneOperator.subdiffClass`. -/
theorem subdiffClass_def (μ : ℝ) (L : WithTop ℝ) :
    subdiffClass.{u} μ L =
      {A : HilbertOperator.{u} | ∃ φ : A.Space → EReal,
        PaperLib.Optimization.IsSmoothStronglyConvex μ L φ ∧
          A.op = TauCeti.subdifferential (innerₗ A.Space) φ} := rfl

/-- Membership characterization for `MonotoneOperator.subdiffClass`. -/
@[simp, grind =]
theorem mem_subdiffClass_iff {μ : ℝ} {L : WithTop ℝ} {A : HilbertOperator.{u}} :
    A ∈ subdiffClass.{u} μ L ↔
      ∃ φ : A.Space → EReal, PaperLib.Optimization.IsSmoothStronglyConvex μ L φ ∧
        A.op = TauCeti.subdifferential (innerₗ A.Space) φ := Iff.rfl

/-- Space-level membership characterization for `MonotoneOperator.subdiffClass`. -/
@[grind =]
theorem mem_onSpace_subdiffClass_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {μ : ℝ} {L : WithTop ℝ} {A : H → Set H} :
    A ∈ onSpace H (subdiffClass.{u} μ L) ↔
      ∃ φ : H → EReal, PaperLib.Optimization.IsSmoothStronglyConvex μ L φ ∧
        A = TauCeti.subdifferential (innerₗ H) φ := Iff.rfl

/-- Monotonicity of `MonotoneOperator.subdiffClass` in `(μ, L)`: enlarging `μ` or shrinking `L`
shrinks `subdiffClass μ L`. -/
theorem subdiffClass_mono {μ₁ μ₂ : ℝ} {L₁ L₂ : WithTop ℝ} (hμ : μ₁ ≤ μ₂) (hL : L₂ ≤ L₁) :
    subdiffClass.{u} μ₂ L₂ ⊆ subdiffClass.{u} μ₁ L₁ := by
  rintro A ⟨φ, hφ, hA⟩
  exact ⟨φ, hφ.mono hμ hL, hA⟩

/-- Every operator in `MonotoneOperator.subdiffClass μ L` is maximally monotone. -/
theorem isMaximalMonotone_of_mem_subdiffClass {μ : ℝ} {L : WithTop ℝ} {A : HilbertOperator.{u}}
    (hA : A ∈ subdiffClass.{u} μ L) : IsMaximalMonotone A.op := by
  obtain ⟨φ, hφ, hop⟩ := hA
  rw [hop]
  exact isMaximalMonotone_subdifferential ⟨hφ.ne_bot, hφ.exists_ne_top⟩
    hφ.convex_epigraph hφ.lowerSemicontinuous

/-- The smallest SRG-full operator class containing `𝒜`: all operators whose SRG is contained in
`classSRG 𝒜`. -/
@[expose] def srgHull (𝒜 : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  {A | srg A.op ⊆ classSRG 𝒜}

/-- Definitional unfolding of `MonotoneOperator.srgHull`. -/
theorem srgHull_def (𝒜 : Set HilbertOperator.{u}) :
    srgHull 𝒜 = {A | srg A.op ⊆ classSRG 𝒜} := rfl

/-- Membership characterization for `MonotoneOperator.srgHull`. -/
@[simp, grind =]
theorem mem_srgHull_iff {𝒜 : Set HilbertOperator.{u}} {A : HilbertOperator.{u}} :
    A ∈ srgHull 𝒜 ↔ srg A.op ⊆ classSRG 𝒜 := Iff.rfl

/-- Space-level membership characterization for `MonotoneOperator.srgHull`. -/
@[grind =]
theorem mem_onSpace_srgHull_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {𝒜 : Set HilbertOperator.{u}} {A : H → Set H} :
    A ∈ onSpace H (srgHull 𝒜) ↔ srg A ⊆ classSRG 𝒜 := Iff.rfl

/-- Every operator class is contained in its SRG hull. -/
theorem subset_srgHull (𝒜 : Set HilbertOperator.{u}) : 𝒜 ⊆ srgHull 𝒜 :=
  fun _ hA ↦ srg_subset_classSRG hA

/-- Taking `srgHull` preserves `classSRG`. -/
@[simp]
theorem classSRG_srgHull (𝒜 : Set HilbertOperator.{u}) :
    classSRG (srgHull 𝒜) = classSRG 𝒜 := by
  refine Set.Subset.antisymm ?_ (classSRG_mono (subset_srgHull 𝒜))
  intro z hz
  obtain ⟨A, hA, hzA⟩ := mem_classSRG_iff.mp hz
  exact hA hzA

/-- Taking `srgHull` preserves `finiteClassSRG`. -/
@[simp]
theorem finiteClassSRG_srgHull (𝒜 : Set HilbertOperator.{u}) :
    finiteClassSRG (srgHull 𝒜) = finiteClassSRG 𝒜 := by
  simp [finiteClassSRG_def, classSRG_srgHull]

/-- `MonotoneOperator.srgHull 𝒜` is always SRG-full. -/
theorem isSRGFull_srgHull (𝒜 : Set HilbertOperator.{u}) : IsSRGFull (srgHull 𝒜) := by
  rw [isSRGFull_iff]
  intro A
  rw [mem_srgHull_iff, classSRG_srgHull]

/-- Minimality of `srgHull 𝒜`: if `ℬ` is SRG-full and `𝒜 ⊆ ℬ`, then `srgHull 𝒜 ⊆ ℬ`. -/
theorem srgHull_subset_of_isSRGFull {𝒜 ℬ : Set HilbertOperator.{u}}
    (hℬ : IsSRGFull ℬ) (hsub : 𝒜 ⊆ ℬ) : srgHull 𝒜 ⊆ ℬ := by
  intro A hA
  rw [isSRGFull_iff.mp hℬ A]
  exact hA.trans (classSRG_mono hsub)

/-! ### Exact Scaled Relative Graphs of `subdiffClass` -/

private lemma strongConvexOn_norm_add_half_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : ℝ) :
    StrongConvexOn Set.univ μ (fun x : H ↦ ‖x‖ + (μ / 2) * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  simpa [add_sub_cancel_right] using (convexOn_norm (E := H) convex_univ)

/-- Exact SRG of `subdiffClass μ ⊤` for `0 ≤ μ`: `{z : ℂ | μ ≤ z.re} ∪ {∞}`. -/
theorem classSRG_subdiffClass_top {μ : ℝ} (hμ : 0 ≤ μ) :
    classSRG (subdiffClass.{u} μ ⊤) =
      ((↑) '' {z : ℂ | μ ≤ z.re}) ∪ {OnePoint.infty} := by
  rw [← classSRG_stronglyMonotoneClass.{u} μ]
  refine Set.Subset.antisymm (classSRG_mono ?_) ?_
  · rintro A ⟨φ, hφ, hop⟩
    rw [mem_stronglyMonotoneClass_iff, hop]
    exact hφ.stronglyConvex.isSetStronglyMonotone_subdifferential
  · intro z hz
    rw [classSRG_stronglyMonotoneClass] at hz
    rcases hz with ⟨w, hw, rfl⟩ | rfl
    · have hw_cond :
          PaperLib.Optimization.interpolableMinCond μ ⊤ (vec2.{u} 1 0) 0 (vec2.{u} w.re w.im) := by
        rw [PaperLib.Optimization.interpolableMinCond_top_iff, sub_zero, norm_vec2_one_zero,
          one_pow, mul_one, inner_vec2]
        simpa using hw
      obtain ⟨φ, hφ, hg⟩ :=
        (PaperLib.Optimization.exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
          hμ (WithTop.coe_lt_top μ) (vec2.{u} 1 0) 0 (vec2.{u} w.re w.im)).2 hw_cond
      have hA : HilbertOperator.of (TauCeti.subdifferential (innerₗ E2.{u}) φ) ∈
          subdiffClass.{u} μ ⊤ :=
        ⟨φ, hφ.toIsSmoothStronglyConvex, rfl⟩
      refine mem_classSRG_iff.mpr ⟨_, hA, ?_⟩
      have h0 : (0 : E2.{u}) ∈ TauCeti.subdifferential (innerₗ E2.{u}) φ 0 :=
        hφ.zero_mem_subdifferential
      have hpair := srgPoint_vec2_pair.{u} w
      have hw_mem : w ∈ ({w, conj w} : Set ℂ) := by simp
      rw [← hpair] at hw_mem
      rcases hw_mem with heq | heq
      · exact coe_mem_srg_iff.mpr ⟨vec2 1 0, 0, vec2 w.re w.im, 0, true, hg, h0,
          vec2_one_zero_ne_zero, heq⟩
      · exact coe_mem_srg_iff.mpr ⟨vec2 1 0, 0, vec2 w.re w.im, 0, false, hg, h0,
          vec2_one_zero_ne_zero, heq⟩
    · let f : E2.{u} → ℝ := fun x ↦ ‖x‖ + (μ / 2) * ‖x‖ ^ 2
      let φ : E2.{u} → EReal := fun x ↦ (f x : EReal)
      have hf_cont : Continuous f :=
        continuous_norm.add (continuous_const.mul (continuous_norm.pow 2))
      have hφ_ssc : PaperLib.Optimization.IsSmoothStronglyConvex μ ⊤ φ :=
        PaperLib.Optimization.isSmoothStronglyConvex_top_of_strongConvexOn hμ hf_cont
          (strongConvexOn_norm_add_half_sq μ)
      have h0 : (0 : E2.{u}) ∈ TauCeti.subdifferential (innerₗ E2.{u}) φ 0 := by
        rw [TauCeti.mem_subdifferential_coe_iff]
        intro y
        dsimp only [f]
        simp only [innerₗ_apply_apply, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
          sub_zero, inner_zero_right]
        positivity [hμ]
      have he1 : vec2.{u} 1 0 ∈ TauCeti.subdifferential (innerₗ E2.{u}) φ 0 := by
        rw [TauCeti.mem_subdifferential_coe_iff]
        intro y
        dsimp only [f]
        simp only [innerₗ_apply_apply, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
          zero_add, sub_zero]
        have hin : ⟪y, vec2.{u} 1 0⟫_ℝ ≤ ‖y‖ := by
          rw [real_inner_comm]
          simpa [norm_vec2_one_zero] using real_inner_le_norm (vec2.{u} 1 0) y
        have hnn : 0 ≤ (μ / 2) * ‖y‖ ^ 2 := by positivity [hμ]
        linarith
      have hnot_sv : ¬ IsAtMostSingleValued (TauCeti.subdifferential (innerₗ E2.{u}) φ) := by
        rw [isAtMostSingleValued_iff]; push Not
        exact ⟨0, 0, h0, vec2 1 0, he1, vec2_one_zero_ne_zero.symm⟩
      refine mem_classSRG_iff.mpr ⟨HilbertOperator.of (TauCeti.subdifferential (innerₗ E2.{u}) φ),
        ⟨φ, hφ_ssc, rfl⟩, infty_mem_srg_iff.mpr hnot_sv⟩

/-- Finite part of the SRG of `subdiffClass μ ⊤` for `0 ≤ μ`. -/
@[simp]
theorem finiteClassSRG_subdiffClass_top {μ : ℝ} (hμ : 0 ≤ μ) :
    finiteClassSRG (subdiffClass.{u} μ ⊤) = {z : ℂ | μ ≤ z.re} := by
  rw [finiteClassSRG_def, classSRG_subdiffClass_top hμ]
  ext z
  simp [OnePoint.mem_finitePart_iff]

/-- Exact SRG of `subdiffClass μ (L₀ : WithTop ℝ)` for `0 ≤ μ ≤ L₀`:
`closedBall ((L₀ + μ) / 2) ((L₀ - μ) / 2)`. -/
theorem classSRG_subdiffClass_coe {μ L₀ : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L₀) :
    classSRG (subdiffClass.{u} μ (L₀ : WithTop ℝ)) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall (((L₀ + μ) / 2 : ℝ) : ℂ) ((L₀ - μ) / 2) := by
  have hL₀ : 0 ≤ L₀ := hμ.trans hμL
  let c : ℝ := (L₀ + μ) / 2
  let r : ℝ := (L₀ - μ) / 2
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨A, ⟨φ, hφ, hop⟩, hzA⟩ := mem_classSRG_iff.mp hz
    have hL₀_coe :=
      (PaperLib.Optimization.isSmoothStronglyConvex_coe_iff_hasLipschitzGrad hμ hL₀).mp hφ
    obtain ⟨hsc, hfin, g, hLip⟩ := hL₀_coe
    have hsc_real : StrongConvexOn Set.univ μ (fun x ↦ (φ x).toReal) := by
      have hsc' := (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn
        (fun x ↦ (hfin x).1)).mp hsc
      rwa [show {x : A.Space | φ x ≠ ⊤} = Set.univ from
        Set.eq_univ_of_forall fun x ↦ (hfin x).2] at hsc'
    have hconv_real : ConvexOn ℝ Set.univ (fun x ↦ (φ x).toReal) :=
      hsc_real.convexOn fun t ↦ mul_nonneg (div_nonneg hμ (by norm_num)) (sq_nonneg t)
    have hφ_eq : φ = fun x ↦ ((φ x).toReal : EReal) :=
      funext fun x ↦ (EReal.coe_toReal (hfin x).2 (hfin x).1).symm
    have hsingle : IsAtMostSingleValued A.op := by
      rw [hop]
      intro x u hu v hv
      have hu' :
          u ∈ TauCeti.subdifferential (innerₗ A.Space) (fun z ↦ ((φ z).toReal : EReal)) x :=
        hφ_eq ▸ hu
      have hv' :
          v ∈ TauCeti.subdifferential (innerₗ A.Space) (fun z ↦ ((φ z).toReal : EReal)) x :=
        hφ_eq ▸ hv
      rw [(TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
        hconv_real (hLip.hasFDerivAt x)).mp hu',
        (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
          hconv_real (hLip.hasFDerivAt x)).mp hv']
    rw [hop] at hzA
    rw [hop] at hsingle
    induction z using OnePoint.rec with
    | infty =>
      exact absurd hsingle (infty_mem_srg_iff.mp hzA)
    | coe w =>
      obtain ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩ := coe_mem_srg_iff.mp hzA
      have hu' :
          u ∈ TauCeti.subdifferential (innerₗ A.Space) (fun z ↦ ((φ z).toReal : EReal)) x :=
        hφ_eq ▸ hu
      have hv' :
          v ∈ TauCeti.subdifferential (innerₗ A.Space) (fun z ↦ ((φ z).toReal : EReal)) y :=
        hφ_eq ▸ hv
      have hug := (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
        hconv_real (hLip.hasFDerivAt x)).mp hu'
      have hvg := (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
        hconv_real (hLip.hasFDerivAt y)).mp hv'
      have hcoerc : ‖u - v‖ ^ 2 + μ * L₀ * ‖x - y‖ ^ 2 ≤ (L₀ + μ) * ⟪u - v, x - y⟫_ℝ := by
        rw [hug, hvg]
        rcases eq_or_lt_of_le hL₀ with rfl | hL_pos
        · have hμ0 : μ = 0 := le_antisymm hμL hμ
          subst hμ0
          have hgx : g x = g y := by
            have := hLip.lipschitz x y
            rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
            exact this
          simp [hgx]
        · rcases eq_or_lt_of_le hμ with rfl | hμ_pos
          · have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL_pos
              hconv_real hLip.hasFDerivAt
              (fun a b ↦ hLip.apply_le_add_inner_add_div_norm_sq a b) x y
            simpa only [zero_mul, add_zero] using hbh
          · have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
              hμ_pos hL_pos hsc_real hLip x y
            have hmL : 0 < μ + L₀ := add_pos hμ_pos hL_pos
            have hmul := mul_le_mul_of_nonneg_left hnest hmL.le
            have halg : (μ + L₀) *
                (μ * L₀ / (μ + L₀) * ‖x - y‖ ^ 2 + 1 / (μ + L₀) * ‖g x - g y‖ ^ 2) =
                ‖g x - g y‖ ^ 2 + μ * L₀ * ‖x - y‖ ^ 2 := by
              field_simp [hmL.ne']; ring
            have halg2 : (μ + L₀) * ⟪g x - g y, x - y⟫_ℝ = (L₀ + μ) * ⟪g x - g y, x - y⟫_ℝ := by
              ring
            linarith
      refine ⟨srgPoint u v x y sgn, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (sq_le_sq₀ (norm_nonneg _) (div_nonneg (sub_nonneg.mpr hμL) (by norm_num))).mp ?_
      rw [norm_sub_coe_real_sq, norm_srgPoint, srgPoint_re _ _ hxy]
      have hxy_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
      have hxy_ne : ‖x - y‖ ≠ 0 := (norm_sub_pos_iff.mpr hxy).ne'
      refine le_of_mul_le_mul_right ?_ hxy_pos
      have hlhs : (‖u - v‖ / ‖x - y‖) ^ 2 - 2 * ((L₀ + μ) / 2) * (⟪u - v, x - y⟫_ℝ / ‖x - y‖ ^ 2) +
            ((L₀ + μ) / 2) ^ 2 =
          (‖u - v‖ ^ 2 - (L₀ + μ) * ⟪u - v, x - y⟫_ℝ + ((L₀ + μ) / 2) ^ 2 * ‖x - y‖ ^ 2) /
            ‖x - y‖ ^ 2 := by
        rw [div_pow]; field_simp [hxy_ne]
      rw [hlhs, div_mul_cancel₀ _ hxy_pos.ne']
      have hid : ((L₀ + μ) / 2) ^ 2 - ((L₀ - μ) / 2) ^ 2 = μ * L₀ := by ring
      nlinarith [hid]
  · rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rcases eq_or_lt_of_le hμL with rfl | hμL_lt
    · have hw_eq : w = (μ : ℂ) := by
        simpa [add_halves, sub_self, sub_eq_zero] using hw
      subst hw_eq
      let φ : E2.{u} → EReal := PaperLib.Optimization.quadMinFun μ (0 : E2.{u})
      have hφ_min : PaperLib.Optimization.IsSmoothStronglyConvexMin μ (μ : WithTop ℝ) 0 φ :=
        PaperLib.Optimization.isSmoothStronglyConvexMin_quadMinFun μ hμ 0
      have hA : HilbertOperator.of (TauCeti.subdifferential (innerₗ E2.{u}) φ) ∈
          subdiffClass.{u} μ (μ : WithTop ℝ) :=
        ⟨φ, hφ_min.toIsSmoothStronglyConvex, rfl⟩
      have h0 : (0 : E2.{u}) ∈ TauCeti.subdifferential (innerₗ E2.{u}) φ 0 :=
        hφ_min.zero_mem_subdifferential
      have he1 : μ • vec2.{u} 1 0 ∈ TauCeti.subdifferential (innerₗ E2.{u}) φ (vec2.{u} 1 0) := by
        have hf_eq : φ = fun x : E2.{u} ↦ (((μ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by
          funext x; simp [φ, PaperLib.Optimization.quadMinFun_apply]
        rw [hf_eq, TauCeti.mem_subdifferential_coe_iff]
        intro y
        simp only [innerₗ_apply_apply]
        have hid : (μ / 2) * ‖y‖ ^ 2 - ((μ / 2) * ‖vec2.{u} 1 0‖ ^ 2 +
            ⟪y - vec2.{u} 1 0, μ • vec2.{u} 1 0⟫_ℝ) = (μ / 2) * ‖y - vec2.{u} 1 0‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq]
          ring
        have hnn : 0 ≤ (μ / 2) * ‖y - vec2.{u} 1 0‖ ^ 2 := by positivity [hμ]
        linarith
      have hpt : srgPoint (μ • vec2.{u} 1 0) 0 (vec2.{u} 1 0) 0 true = (μ : ℂ) := by
        have hre : (srgPoint (μ • vec2.{u} 1 0) 0 (vec2.{u} 1 0) 0 true).re = μ := by
          rw [srgPoint_re _ _ vec2_one_zero_ne_zero, sub_zero, sub_zero, norm_vec2_one_zero,
            one_pow, div_one, real_inner_smul_left, real_inner_self_eq_norm_sq,
            norm_vec2_one_zero, one_pow, mul_one]
        have hnorm : ‖srgPoint (μ • vec2.{u} 1 0) 0 (vec2.{u} 1 0) 0 true‖ = μ := by
          rw [norm_srgPoint, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg hμ,
            norm_vec2_one_zero, div_one, mul_one]
        have him_sq : (srgPoint (μ • vec2.{u} 1 0) 0 (vec2.{u} 1 0) 0 true).im ^ 2 = 0 := by
          have hs : ‖srgPoint (μ • vec2.{u} 1 0) 0 (vec2.{u} 1 0) 0 true‖ ^ 2 =
              (srgPoint (μ • vec2.{u} 1 0) 0 (vec2.{u} 1 0) 0 true).re ^ 2 +
              (srgPoint (μ • vec2.{u} 1 0) 0 (vec2.{u} 1 0) 0 true).im ^ 2 := by
            simpa [Complex.normSq_apply, sq] using
              (Complex.normSq_eq_norm_sq (srgPoint (μ • vec2.{u} 1 0) 0 (vec2.{u} 1 0) 0 true)).symm
          rw [hre, hnorm] at hs
          linarith
        exact Complex.ext hre (sq_eq_zero_iff.mp him_sq)
      exact mem_classSRG_iff.mpr ⟨_, hA, coe_mem_srg_iff.mpr
        ⟨vec2 1 0, 0, μ • vec2 1 0, 0, true, he1, h0, vec2_one_zero_ne_zero, hpt.symm⟩⟩
    · have hw_ball : ‖vec2.{u} w.re w.im - ((L₀ + μ) / 2) • (vec2.{u} 1 0 - 0)‖ ≤
          ((L₀ - μ) / 2) * ‖vec2.{u} 1 0 - 0‖ := by
        rw [sub_zero, norm_vec2_one_zero, mul_one]
        refine (sq_le_sq₀ (norm_nonneg _) (div_nonneg (sub_nonneg.mpr hμL) (by norm_num))).mp ?_
        have hdiff : vec2.{u} w.re w.im - ((L₀ + μ) / 2) • vec2.{u} 1 0 =
            vec2.{u} (w.re - (L₀ + μ) / 2) w.im := by
          apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2]
        have hnorm_eq : (w.re - (L₀ + μ) / 2) ^ 2 + w.im ^ 2 =
            ‖w - (((L₀ + μ) / 2 : ℝ) : ℂ)‖ ^ 2 := by
          simpa [Complex.normSq_apply, sq] using
            (Complex.normSq_eq_norm_sq (w - (((L₀ + μ) / 2 : ℝ) : ℂ)))
        rw [hdiff, norm_sq_vec2, hnorm_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) hw 2
      obtain ⟨φ, hφ, hg⟩ :=
        (PaperLib.Optimization.exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
          hμ hμL_lt (vec2.{u} 1 0) 0 (vec2.{u} w.re w.im)).2 hw_ball
      have hA : HilbertOperator.of (TauCeti.subdifferential (innerₗ E2.{u}) φ) ∈
          subdiffClass.{u} μ (L₀ : WithTop ℝ) :=
        ⟨φ, hφ.toIsSmoothStronglyConvex, rfl⟩
      refine mem_classSRG_iff.mpr ⟨_, hA, ?_⟩
      have h0 : (0 : E2.{u}) ∈ TauCeti.subdifferential (innerₗ E2.{u}) φ 0 :=
        hφ.zero_mem_subdifferential
      have hpair := srgPoint_vec2_pair.{u} w
      have hw_mem : w ∈ ({w, conj w} : Set ℂ) := by simp
      rw [← hpair] at hw_mem
      rcases hw_mem with heq | heq
      · exact coe_mem_srg_iff.mpr ⟨vec2 1 0, 0, vec2 w.re w.im, 0, true, hg, h0,
          vec2_one_zero_ne_zero, heq⟩
      · exact coe_mem_srg_iff.mpr ⟨vec2 1 0, 0, vec2 w.re w.im, 0, false, hg, h0,
          vec2_one_zero_ne_zero, heq⟩

/-- Finite part of the SRG of `subdiffClass μ (L₀ : WithTop ℝ)` for `0 ≤ μ ≤ L₀`. -/
@[simp]
theorem finiteClassSRG_subdiffClass_coe {μ L₀ : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L₀) :
    finiteClassSRG (subdiffClass.{u} μ (L₀ : WithTop ℝ)) =
      Metric.closedBall (((L₀ + μ) / 2 : ℝ) : ℂ) ((L₀ - μ) / 2) := by
  rw [finiteClassSRG_def, classSRG_subdiffClass_coe hμ hμL]
  ext z
  simp [OnePoint.mem_finitePart_iff]

/-! ### Resolvent SRGs, Arc Properties, and Non-SRG-Fullness -/

/-- Exact SRG of the `α`-resolvent class `classResolvent α (subdiffClass μ ⊤)` for `α > 0`, `μ ≥ 0`.
-/
theorem classSRG_classResolvent_subdiffClass_top {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) :
    classSRG (classResolvent α (subdiffClass.{u} μ ⊤)) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall (((2 * (1 + α * μ))⁻¹ : ℝ) : ℂ) (2 * (1 + α * μ))⁻¹ := by
  have h1 : classSRG (classResolvent α (subdiffClass.{u} μ ⊤)) =
      classSRG (classResolvent α (stronglyMonotoneClass.{u} μ)) := by
    rw [classSRG_classResolvent hα.ne', classSRG_classResolvent hα.ne',
      classSRG_subdiffClass_top hμ, classSRG_stronglyMonotoneClass]
  rw [h1, classResolvent_stronglyMonotoneClass hα,
    classSRG_cocoerciveClass (by positivity [hα, hμ])]

/-- Finite part of the SRG of `classResolvent α (subdiffClass μ ⊤)` for `α > 0`, `μ ≥ 0`. -/
@[simp]
theorem finiteClassSRG_classResolvent_subdiffClass_top {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) :
    finiteClassSRG (classResolvent α (subdiffClass.{u} μ ⊤)) =
      Metric.closedBall (((2 * (1 + α * μ))⁻¹ : ℝ) : ℂ) (2 * (1 + α * μ))⁻¹ := by
  rw [finiteClassSRG_def, classSRG_classResolvent_subdiffClass_top hα hμ]
  ext z
  simp [OnePoint.mem_finitePart_iff]

private lemma invSet_coe_closedBall {c r : ℝ} (hc : 0 < c - r) (hr : 0 ≤ r) :
    OnePoint.invSet (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c : ℂ) r) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall ((((c - r)⁻¹ + (c + r)⁻¹) / 2 : ℝ) : ℂ)
          (((c - r)⁻¹ - (c + r)⁻¹) / 2) := by
  let p : ℝ := (c - r) * (c + r)
  have hcp : 0 < c + r := by linarith
  have hp_pos : 0 < p := mul_pos hc hcp
  let c' : ℝ := ((c - r)⁻¹ + (c + r)⁻¹) / 2
  let r' : ℝ := ((c - r)⁻¹ - (c + r)⁻¹) / 2
  have hc'_eq : c' = c / p := by
    dsimp only [c', p]; field_simp [hc.ne', hcp.ne']; ring
  have hr'_eq : r' = r / p := by
    dsimp only [r', p]; field_simp [hc.ne', hcp.ne']; ring
  have hr'_nonneg : 0 ≤ r' := by rw [hr'_eq]; exact div_nonneg hr hp_pos.le
  have hc'_sub_pos : 0 < c' - r' := by
    dsimp only [c', r']; linarith [inv_pos.mpr hcp]
  have h0_not1 : (0 : ℂ) ∉ Metric.closedBall (c : ℂ) r := by
    rw [Metric.mem_closedBall, dist_zero_left, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have h0_not2 : (0 : ℂ) ∉ Metric.closedBall (c' : ℂ) r' := by
    rw [Metric.mem_closedBall, dist_zero_left, Complex.norm_real,
      Real.norm_of_nonneg (hc'_sub_pos.le.trans (by linarith))]
    linarith
  have hequiv : ∀ z : ℂ, z ≠ 0 →
      (z⁻¹ ∈ Metric.closedBall (c : ℂ) r ↔ z ∈ Metric.closedBall (c' : ℂ) r') := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, Metric.mem_closedBall, dist_eq_norm]
    have hsq1 : ‖z⁻¹ - (c : ℂ)‖ ≤ r ↔ ‖z⁻¹ - (c : ℂ)‖ ^ 2 ≤ r ^ 2 :=
      ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
        fun h ↦ (sq_le_sq₀ (norm_nonneg _) hr).mp h⟩
    have hsq2 : ‖z - (c' : ℂ)‖ ≤ r' ↔ ‖z - (c' : ℂ)‖ ^ 2 ≤ r' ^ 2 :=
      ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
        fun h ↦ (sq_le_sq₀ (norm_nonneg _) hr'_nonneg).mp h⟩
    rw [hsq1, hsq2]
    have hzn : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hmul_z : ‖z⁻¹ - (c : ℂ)‖ ^ 2 ≤ r ^ 2 ↔
        ‖(1 : ℂ) - (c : ℂ) * z‖ ^ 2 ≤ r ^ 2 * ‖z‖ ^ 2 := by
      have hid : ‖z⁻¹ - (c : ℂ)‖ ^ 2 * ‖z‖ ^ 2 = ‖(1 : ℂ) - (c : ℂ) * z‖ ^ 2 := by
        rw [← mul_pow, ← norm_mul, sub_mul, inv_mul_cancel₀ hz]
      constructor <;> intro h
      · simpa [hid] using mul_le_mul_of_nonneg_right h hzn.le
      · rw [← hid] at h; exact le_of_mul_le_mul_right h hzn
    rw [hmul_z, norm_one_sub_coe_mul_sq, norm_sub_coe_real_sq]
    have hp2 : c ^ 2 - r ^ 2 = p := by dsimp only [p]; ring
    have hc'sq : c' ^ 2 - r' ^ 2 = p⁻¹ := by
      dsimp only [c', r', p]; field_simp [hc.ne', hcp.ne']; ring
    have hmul_p : ‖z‖ ^ 2 - 2 * c' * z.re + c' ^ 2 ≤ r' ^ 2 ↔
        p * (‖z‖ ^ 2 - 2 * c' * z.re + c' ^ 2 - r' ^ 2) ≤ 0 := by
      constructor <;> intro h
      · exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le (by linarith)
      · have hnp := nonpos_of_mul_nonpos_right h hp_pos
        linarith
    rw [hmul_p]
    have hid2 : p * (‖z‖ ^ 2 - 2 * c' * z.re + c' ^ 2 - r' ^ 2) =
        (1 - 2 * c * z.re + c ^ 2 * ‖z‖ ^ 2) - r ^ 2 * ‖z‖ ^ 2 := by
      calc p * (‖z‖ ^ 2 - 2 * c' * z.re + c' ^ 2 - r' ^ 2)
          = p * ‖z‖ ^ 2 - 2 * (p * c') * z.re + p * (c' ^ 2 - r' ^ 2) := by ring
        _ = (c ^ 2 - r ^ 2) * ‖z‖ ^ 2 - 2 * c * z.re + 1 := by
            rw [hc'sq, hc'_eq, mul_div_cancel₀ _ hp_pos.ne', mul_inv_cancel₀ hp_pos.ne', ← hp2]
        _ = (1 - 2 * c * z.re + c ^ 2 * ‖z‖ ^ 2) - r ^ 2 * ‖z‖ ^ 2 := by ring
    rw [hid2]; constructor <;> intro h <;> linarith
  ext w; induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.infty_mem_invSet_iff]
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right]
    simp [h0_not1]
  | coe z =>
    rw [OnePoint.mem_invSet_iff]
    by_cases hz : z = 0
    · subst hz
      rw [OnePoint.extInv_zero]
      simp only [Set.mem_image, OnePoint.coe_ne_infty, and_false, exists_false,
        OnePoint.coe_eq_coe, exists_eq_right, false_iff]
      exact h0_not2
    · rw [OnePoint.extInv_coe_of_ne_zero hz]
      simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right]
      exact hequiv z hz

/-- Exact SRG of the `α`-resolvent class `classResolvent α (subdiffClass μ ↑L₀)` for `α > 0`
and `0 ≤ μ ≤ L₀`: closed disk with endpoints `(1 + α * L₀)⁻¹` and `(1 + α * μ)⁻¹`. -/
theorem classSRG_classResolvent_subdiffClass_coe {α μ L₀ : ℝ}
    (hα : 0 < α) (hμ : 0 ≤ μ) (hμL : μ ≤ L₀) :
    classSRG (classResolvent α (subdiffClass.{u} μ (L₀ : WithTop ℝ))) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall ((((1 + α * μ)⁻¹ + (1 + α * L₀)⁻¹) / 2 : ℝ) : ℂ)
          (((1 + α * μ)⁻¹ - (1 + α * L₀)⁻¹) / 2) := by
  rw [classSRG_classResolvent hα.ne', classSRG_subdiffClass_coe hμ hμL]
  let c₀ : ℝ := (L₀ + μ) / 2
  let r₀ : ℝ := (L₀ - μ) / 2
  let c₁ : ℝ := 1 + α * c₀
  let r₁ : ℝ := α * r₀
  have hc₁ : c₁ - r₁ = 1 + α * μ := by dsimp only [c₁, r₁, c₀, r₀]; ring
  have hc₂ : c₁ + r₁ = 1 + α * L₀ := by dsimp only [c₁, r₁, c₀, r₀]; ring
  have hinner : OnePoint.addComplexSet 1 (OnePoint.smulRealSet α
      (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c₀ : ℂ) r₀)) =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c₁ : ℂ) r₁ := by
    ext z; induction z using OnePoint.rec with
    | infty => simp
    | coe w =>
      rw [OnePoint.coe_mem_addComplexSet_iff, OnePoint.coe_mem_smulRealSet_iff hα.ne']
      simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
        dist_eq_norm]
      have hid : α⁻¹ • (w - 1) - (c₀ : ℂ) = ((α : ℂ)⁻¹) * (w - (c₁ : ℂ)) := by
        rw [Complex.real_smul, Complex.ofReal_inv]
        have h1 : (1 : ℂ) + (α : ℂ) * (c₀ : ℂ) = (c₁ : ℂ) := by
          dsimp only [c₁]; push_cast; ring
        calc ((α : ℂ)⁻¹) * (w - 1) - (c₀ : ℂ)
            = ((α : ℂ)⁻¹) * (w - ((1 : ℂ) + (α : ℂ) * (c₀ : ℂ))) := by
                field_simp [hα.ne']; ring
          _ = ((α : ℂ)⁻¹) * (w - (c₁ : ℂ)) := by rw [h1]
      rw [hid, ← Complex.ofReal_inv, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.mpr hα).le, inv_mul_le_iff₀ hα]
  rw [hinner, invSet_coe_closedBall (by rw [hc₁]; positivity [hα, hμ])
    (by dsimp only [r₁, r₀]; positivity [hα, sub_nonneg.mpr hμL]), hc₁, hc₂]

/-- Finite part of the SRG of `classResolvent α (subdiffClass μ ↑L₀)` for `α > 0` and
`0 ≤ μ ≤ L₀`. -/
@[simp]
theorem finiteClassSRG_classResolvent_subdiffClass_coe {α μ L₀ : ℝ}
    (hα : 0 < α) (hμ : 0 ≤ μ) (hμL : μ ≤ L₀) :
    finiteClassSRG (classResolvent α (subdiffClass.{u} μ (L₀ : WithTop ℝ))) =
      Metric.closedBall ((((1 + α * μ)⁻¹ + (1 + α * L₀)⁻¹) / 2 : ℝ) : ℂ)
        (((1 + α * μ)⁻¹ - (1 + α * L₀)⁻¹) / 2) := by
  rw [finiteClassSRG_def, classSRG_classResolvent_subdiffClass_coe hα hμ hμL]
  ext z
  simp [OnePoint.mem_finitePart_iff]

/-- The SRG-full hull `srgHull (subdiffClass μ L)` satisfies `HasRightArcProperty` whenever
`0 ≤ μ` and `(μ : WithTop ℝ) ≤ L`. -/
theorem hasRightArcProperty_srgHull_subdiffClass {μ : ℝ} {L : WithTop ℝ}
    (hμ : 0 ≤ μ) (hμL : (μ : WithTop ℝ) ≤ L) :
    HasRightArcProperty (srgHull (subdiffClass.{u} μ L)) := by
  rcases eq_or_ne L ⊤ with rfl | hL_ne
  · have heq : srgHull (subdiffClass.{u} μ ⊤) = stronglyMonotoneClass.{u} μ := by
      ext A
      rw [mem_srgHull_iff, classSRG_subdiffClass_top hμ, ← classSRG_stronglyMonotoneClass.{u} μ]
      exact (isSRGFull_iff.mp (isSRGFull_stronglyMonotoneClass.{u} μ) A).symm
    rw [heq]
    exact hasRightArcProperty_stronglyMonotoneClass μ
  · obtain ⟨L₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hL_ne
    have hle : μ ≤ L₀ := WithTop.coe_le_coe.mp hμL
    have hc : 0 ≤ (L₀ + μ) / 2 := by linarith
    refine hasRightArcProperty_of_finiteClassSRG_eq_closedBall (R := (L₀ - μ) / 2)
      (isSRGFull_srgHull _) hc ?_
    rw [finiteClassSRG_srgHull, finiteClassSRG_subdiffClass_coe hμ hle]

/-! ### Non-SRG-Fullness of `subdiffClass` via Cyclical Monotonicity -/

private lemma sum_inner_sub_le_zero_of_mem_subdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} (hbot : ∀ x : H, φ x ≠ ⊥)
    {n : ℕ} (hn : 0 < n) {x g : ℕ → H} (hcyc : x n = x 0)
    (hg : ∀ k : ℕ, k < n → g k ∈ TauCeti.subdifferential (innerₗ H) φ (x k)) :
    ∑ k ∈ Finset.range n, ⟪g k, x (k + 1) - x k⟫_ℝ ≤ 0 := by
  have hfin : ∀ k : ℕ, k < n → φ (x k) ≠ ⊤ := fun k hk ↦
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hg k hk)
  have hterm : ∀ k ∈ Finset.range n,
      ⟪g k, x (k + 1) - x k⟫_ℝ ≤ (φ (x (k + 1))).toReal - (φ (x k)).toReal := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hnext_nt : φ (x (k + 1)) ≠ ⊤ := by
      by_cases hk1 : k + 1 = n
      · rw [hk1, hcyc]; exact hfin 0 hn
      · exact hfin (k + 1) (lt_of_le_of_ne hk_lt hk1)
    have hineq : φ (x k) + ((⟪g k, x (k + 1) - x k⟫_ℝ : ℝ) : EReal) ≤ φ (x (k + 1)) := by
      have hsub := hg k hk_lt
      rw [TauCeti.mem_subdifferential_iff] at hsub
      have hpt := hsub.2.2 (x (k + 1))
      simp only [innerₗ_apply_apply] at hpt
      rwa [real_inner_comm] at hpt
    have hto := EReal.toReal_le_toReal hineq
      (by simp [hbot (x k)]) hnext_nt
    rw [EReal.toReal_add (hfin k hk_lt) (hbot (x k)) (by simp) (by simp), EReal.toReal_coe] at hto
    linarith
  calc ∑ k ∈ Finset.range n, ⟪g k, x (k + 1) - x k⟫_ℝ
      ≤ ∑ k ∈ Finset.range n, ((φ (x (k + 1))).toReal - (φ (x k)).toReal) :=
        Finset.sum_le_sum hterm
    _ = (φ (x n)).toReal - (φ (x 0)).toReal := Finset.sum_range_sub (fun k ↦ (φ (x k)).toReal) n
    _ = 0 := by rw [hcyc, sub_self]

/-- For every `0 ≤ μ` and `(μ : WithTop ℝ) < L`, `MonotoneOperator.subdiffClass μ L` is not
SRG-full: the linear 2D rotation-scaling operator `rotScale (c + s * I)` (`s > 0`) lies in
`srgHull (subdiffClass μ L)` while violating cyclical monotonicity on a regular `n`-gon. -/
theorem not_isSRGFull_subdiffClass {μ : ℝ} {L : WithTop ℝ}
    (hμ : 0 ≤ μ) (hμL : (μ : WithTop ℝ) < L) :
    ¬ IsSRGFull (subdiffClass.{u} μ L) := by
  let c : ℝ := match L with
    | ⊤ => μ + 1
    | (L₀ : ℝ) => (L₀ + μ) / 2
  let s : ℝ := match L with
    | ⊤ => 1
    | (L₀ : ℝ) => (L₀ - μ) / 2
  have hs_pos : 0 < s := by
    rcases eq_or_ne L ⊤ with rfl | hL_ne
    · simp [s]
    · obtain ⟨L₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hL_ne
      simp only [s]; linarith [WithTop.coe_lt_coe.mp hμL]
  have hc_nonneg : 0 ≤ c := by
    rcases eq_or_ne L ⊤ with rfl | hL_ne
    · simp only [c]; linarith
    · obtain ⟨L₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hL_ne
      simp only [c]; linarith [WithTop.coe_lt_coe.mp hμL]
  let z : ℂ := ⟨c, s⟩
  have hz_srg : srg (ofFun (rotScale.{u} z)) ⊆ classSRG (subdiffClass.{u} μ L) := by
    intro w hw
    have hw_pair : w = (z : OnePoint ℂ) ∨ w = ((conj z : ℂ) : OnePoint ℂ) := by
      induction w using OnePoint.rec with
      | infty =>
        exact absurd (isAtMostSingleValued_ofFun (rotScale.{u} z)) (infty_mem_srg_iff.mp hw)
      | coe u =>
        obtain ⟨x, y, _, _, sgn, rfl, rfl, hxy, rfl⟩ := coe_mem_srg_iff.mp hw
        have hre : (srgPoint (rotScale.{u} z x) (rotScale.{u} z y) x y sgn).re = z.re := by
          rw [srgPoint_re _ _ hxy, real_inner_comm, inner_rotScale_sub, mul_div_cancel_right₀ _
            (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)).ne']
        have hnorm : ‖srgPoint (rotScale.{u} z x) (rotScale.{u} z y) x y sgn‖ = ‖z‖ := by
          rw [norm_srgPoint, norm_rotScale_sub,
            mul_div_cancel_right₀ _ (norm_sub_pos_iff.mpr hxy).ne']
        have him_sq :
            (srgPoint (rotScale.{u} z x) (rotScale.{u} z y) x y sgn).im ^ 2 = z.im ^ 2 := by
          have hs1 : ‖srgPoint (rotScale.{u} z x) (rotScale.{u} z y) x y sgn‖ ^ 2 =
              (srgPoint (rotScale.{u} z x) (rotScale.{u} z y) x y sgn).re ^ 2 +
              (srgPoint (rotScale.{u} z x) (rotScale.{u} z y) x y sgn).im ^ 2 := by
            simpa [Complex.normSq_apply, sq] using
              (Complex.normSq_eq_norm_sq
                (srgPoint (rotScale.{u} z x) (rotScale.{u} z y) x y sgn)).symm
          have hs2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
            simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
          have hre2 :
              (srgPoint (rotScale.{u} z x) (rotScale.{u} z y) x y sgn).re ^ 2 = z.re ^ 2 := by
            rw [hre]
          have hn2 :
              ‖srgPoint (rotScale.{u} z x) (rotScale.{u} z y) x y sgn‖ ^ 2 = ‖z‖ ^ 2 := by
            rw [hnorm]
          linarith [hs1, hs2, hre2, hn2]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
        · left; exact congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext hre him)
        · right; exact congrArg ((↑) : ℂ → OnePoint ℂ)
            (Complex.ext (by simp [hre]) (by simp [him]))
    have hmem : ∀ q : ℂ, (q = z ∨ q = conj z) →
        (q : OnePoint ℂ) ∈ classSRG (subdiffClass.{u} μ L) := by
      intro q hq
      rcases eq_or_ne L ⊤ with rfl | hL_ne
      · rw [classSRG_subdiffClass_top hμ]
        refine Or.inl ⟨q, ?_, rfl⟩
        rcases hq with rfl | rfl <;> simp [z, c]
      · obtain ⟨L₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hL_ne
        have hle : μ ≤ L₀ := (WithTop.coe_lt_coe.mp hμL).le
        rw [classSRG_subdiffClass_coe hμ hle]
        refine ⟨q, ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        refine (sq_le_sq₀ (norm_nonneg _) (div_nonneg (sub_nonneg.mpr hle) (by norm_num))).mp ?_
        have hq_norm : ‖q‖ ^ 2 = c ^ 2 + s ^ 2 := by
          have hs2 : ‖z‖ ^ 2 = c ^ 2 + s ^ 2 := by
            simpa [Complex.normSq_apply, sq, z] using (Complex.normSq_eq_norm_sq z).symm
          rcases hq with rfl | rfl
          · exact hs2
          · simpa using hs2
        have hq_re : q.re = c := by rcases hq with rfl | rfl <;> simp [z]
        rw [norm_sub_coe_real_sq, hq_norm, hq_re]
        dsimp only [c, s]; linarith
    induction w using OnePoint.rec with
    | infty => rcases hw_pair with h | h <;> simp at h
    | coe q => exact hmem q (by simpa using hw_pair)
  intro hfull
  have hT_mem : HilbertOperator.of (ofFun (rotScale.{u} z)) ∈ subdiffClass.{u} μ L :=
    (isSRGFull_iff.mp hfull _).mpr hz_srg
  obtain ⟨φ, hφ, hTop⟩ := hT_mem
  obtain ⟨n, hn⟩ := exists_nat_gt (max (4 : ℝ) (Real.pi ^ 2 * (c + 1) / s))
  have hn_gt4 : (4 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn_nat_pos : 0 < n := by exact_mod_cast hn_pos
  have hn_pi : Real.pi ^ 2 * (c + 1) / s < n := (le_max_right _ _).trans_lt hn
  let θ : ℝ := 2 * Real.pi / n
  have hθ_pos : 0 < θ := by positivity [Real.pi_pos, hn_pos]
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    rw [div_le_iff₀ hn_pos]
    nlinarith [Real.pi_pos, hn_gt4]
  have hθ_lt_gain : c * (θ ^ 2 / 2) < s * ((2 / Real.pi) * θ) := by
    have hmul : c * θ < 4 * s / Real.pi := by
      have h1 : Real.pi ^ 2 * (c + 1) < n * s := (div_lt_iff₀ hs_pos).mp hn_pi
      have h2 : c * (2 * Real.pi) < 4 * s / Real.pi * n := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
        nlinarith [Real.pi_pos, hc_nonneg]
      dsimp only [θ]
      rw [mul_div_assoc', div_lt_iff₀ hn_pos]
      exact h2
    have hmul2 : c * (θ ^ 2 / 2) < (4 * s / Real.pi) * (θ / 2) := by
      have h := mul_lt_mul_of_pos_right hmul (half_pos hθ_pos)
      linarith [show c * (θ ^ 2 / 2) = (c * θ) * (θ / 2) by ring]
    linarith [show (4 * s / Real.pi) * (θ / 2) = s * ((2 / Real.pi) * θ) by ring]
  have hsin : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ_pos.le hθ_le
  have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hstep_pos : 0 < c * (Real.cos θ - 1) + s * Real.sin θ := by
    have h1 : -(c * (θ ^ 2 / 2)) ≤ c * (Real.cos θ - 1) := by nlinarith [hc_nonneg, hcos]
    have h2 : s * ((2 / Real.pi) * θ) ≤ s * Real.sin θ := mul_le_mul_of_nonneg_left hsin hs_pos.le
    linarith
  let x : ℕ → E2.{u} := fun k ↦ vec2 (Real.cos (k * θ)) (Real.sin (k * θ))
  let g : ℕ → E2.{u} := fun k ↦ rotScale.{u} z (x k)
  have hcyc : x n = x 0 := by
    dsimp only [x]
    have hnt : (n : ℝ) * θ = 2 * Real.pi := by
      dsimp only [θ]; field_simp [hn_pos.ne']
    simp [hnt]
  have hg_sub : ∀ k : ℕ, k < n → g k ∈ TauCeti.subdifferential (innerₗ E2.{u}) φ (x k) := by
    intro k _
    have hmem_of : g k ∈ ofFun (rotScale.{u} z) (x k) := rfl
    change ofFun (rotScale.{u} z) = TauCeti.subdifferential (innerₗ E2.{u}) φ at hTop
    rw [← hTop]
    exact hmem_of
  have hsum_le : ∑ k ∈ Finset.range n, ⟪g k, x (k + 1) - x k⟫_ℝ ≤ 0 :=
    sum_inner_sub_le_zero_of_mem_subdiff hφ.ne_bot hn_nat_pos hcyc hg_sub
  have hterm_eq : ∀ k : ℕ, ⟪g k, x (k + 1) - x k⟫_ℝ = c * (Real.cos θ - 1) + s * Real.sin θ := by
    intro k
    have hk_arg : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    have hsub : x (k + 1) - x k =
        vec2 (Real.cos ((k : ℝ) * θ + θ) - Real.cos ((k : ℝ) * θ))
          (Real.sin ((k : ℝ) * θ + θ) - Real.sin ((k : ℝ) * θ)) := by
      dsimp only [x]; rw [vec2_sub, hk_arg]
    have hg_eq : g k = vec2 (c * Real.cos ((k : ℝ) * θ) - s * Real.sin ((k : ℝ) * θ))
        (s * Real.cos ((k : ℝ) * θ) + c * Real.sin ((k : ℝ) * θ)) := by
      dsimp only [g, x]; exact rotScale_apply_vec2 z _ _
    rw [hg_eq, hsub, inner_vec2]
    rw [Real.cos_add, Real.sin_add]
    have hsc := Real.sin_sq_add_cos_sq ((k : ℝ) * θ)
    nlinarith [hsc]
  have hsum_pos : 0 < ∑ k ∈ Finset.range n, ⟪g k, x (k + 1) - x k⟫_ℝ := by
    simp only [hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_pos hn_pos hstep_pos
  linarith

end MonotoneOperator
