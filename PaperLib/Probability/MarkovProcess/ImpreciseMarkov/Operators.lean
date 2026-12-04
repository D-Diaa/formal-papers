module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.SublinearExpectation.Duality

/-!
# Imprecise Markov Transition and Rate Operators and Row-Separable Credal Duality

Coherent nonlinear transition and rate operators on finite state spaces and their row-by-row
Hahn–Banach credal envelope dualities:

1. **Row-separable matrix families (`PaperLib.Matrix.HasSeparatelySpecifiedRows`)**: closure under
   row-wise recombination, closedness of row slices, and strict row-wise Hahn–Banach separation.
2. **Positively homogeneous gamble operators and induced norm**: `IsNonnegHomogeneous`,
   `IsUnitSphereBounded`, `inducedOpNorm`, `conjugateOp`, and the linear matrix norm identity
   `inducedOpNorm (fun f ↦ A *ᵥ f) = max_x ∑_y |A x y|`.
3. **Lower and upper transition operators (`IsLowerTransitionOp`, `IsUpperTransitionOp`)**:
   bridge to `IsSublinearExpectation`, constant-shift equivariance, monotonicity, `1`-Lipschitz
   regularity, unit induced norm, simultaneous attainment in `dominatingStochasticMatrices`, and
   credal envelope duality with `lowerTransitionOfSet` / `upperTransitionOfSet`.
4. **Lower and upper rate operators (`IsLowerRateOp`, `IsUpperRateOp`)**: constant-shift
   invariance, global Lipschitz regularity, simultaneous attainment in `dominatingRateMatrices`,
   converse envelope duality with `lowerRateOfSet` / `upperRateOfSet`, forward-Euler transition
   steps `f ↦ f + δ • Q_low f`, and `Fin 2` interval and diagonal-coupled witnesses.

## Main declarations

* `PaperLib.Matrix.HasSeparatelySpecifiedRows`,
  `PaperLib.Matrix.HasSeparatelySpecifiedRows.mem_of_forall_le_mulVec`.
* `PaperLib.ProbabilityTheory.IsNonnegHomogeneous`,
  `PaperLib.ProbabilityTheory.IsUnitSphereBounded`,
  `PaperLib.ProbabilityTheory.inducedOpNorm`,
  `PaperLib.ProbabilityTheory.inducedOpNorm_mulVec`,
  `PaperLib.ProbabilityTheory.conjugateOp`.
* `PaperLib.ProbabilityTheory.IsLowerTransitionOp`,
  `PaperLib.ProbabilityTheory.IsUpperTransitionOp`,
  `PaperLib.ProbabilityTheory.dominatingStochasticMatrices`,
  `PaperLib.ProbabilityTheory.lowerTransitionOfSet`,
  `PaperLib.ProbabilityTheory.upperTransitionOfSet`,
  `PaperLib.ProbabilityTheory.dominatingStochasticMatrices_lowerTransitionOfSet`,
  `IsLowerTransitionOp.lowerTransitionOfSet_dominatingStochasticMatrices`.
* `PaperLib.ProbabilityTheory.IsLowerRateOp`, `PaperLib.ProbabilityTheory.IsUpperRateOp`,
  `PaperLib.ProbabilityTheory.dominatingRateMatrices`,
  `PaperLib.ProbabilityTheory.lowerRateOfSet`, `PaperLib.ProbabilityTheory.upperRateOfSet`,
  `PaperLib.ProbabilityTheory.IsLowerRateOp.lowerRateOfSet_dominatingRateMatrices`,
  `PaperLib.ProbabilityTheory.dominatingRateMatrices_lowerRateOfSet`,
  `PaperLib.ProbabilityTheory.isLowerTransitionOp_id_add_smul`,
  `PaperLib.ProbabilityTheory.isLowerTransitionOp_id_add_smul_of_mul_inducedOpNorm_le_one`.
* `PaperLib.ProbabilityTheory.intervalCredalRateSetFinTwo`,
  `PaperLib.ProbabilityTheory.lowerRateOfSet_lt_upperRateOfSet_intervalCredalRateSetFinTwo`,
  `PaperLib.ProbabilityTheory.coupledPairRateSetFinTwo`,
  `PaperLib.ProbabilityTheory.dominatingRateMatrices_lowerRateOfSet_coupledPair_ne`.
-/
public section
open ProbabilityTheory Set
open scoped Matrix NNReal

namespace PaperLib.Matrix

/-! ### 1. Separately specified rows and row-wise Hahn–Banach separation -/

section SeparatelySpecifiedRows

/-- A family `𝓜 : Set (Matrix X X R)` of square matrices has **separately specified rows** if for
every row-selection map `S : X → Matrix X X R` with `∀ x, S x ∈ 𝓜`, the row-recombined matrix
`Matrix.of (fun x y ↦ S x x y)` belongs to `𝓜`. -/
def HasSeparatelySpecifiedRows {X R : Type*} (𝓜 : Set (Matrix X X R)) : Prop :=
  ∀ S : X → Matrix X X R, (∀ x, S x ∈ 𝓜) → Matrix.of (fun x y ↦ S x x y) ∈ 𝓜
theorem hasSeparatelySpecifiedRows_def {X R : Type*} (𝓜 : Set (Matrix X X R)) :
    HasSeparatelySpecifiedRows 𝓜 =
      (∀ S : X → Matrix X X R, (∀ x, S x ∈ 𝓜) → Matrix.of (fun x y ↦ S x x y) ∈ 𝓜) :=by rfl
@[grind =] theorem hasSeparatelySpecifiedRows_iff {X R : Type*} {𝓜 : Set (Matrix X X R)} :
    HasSeparatelySpecifiedRows 𝓜 ↔
      ∀ S : X → Matrix X X R, (∀ x, S x ∈ 𝓜) → Matrix.of (fun x y ↦ S x x y) ∈ 𝓜 :=by rfl
/-- For a nonempty family `𝓜` with separately specified rows, `A ∈ 𝓜` holds iff each row `A x`
appears as row `x` of some matrix in `𝓜`. -/
theorem HasSeparatelySpecifiedRows.mem_iff_forall_row_mem {X R : Type*} {𝓜 : Set (Matrix X X R)}
    (hsep : HasSeparatelySpecifiedRows 𝓜) (hne : 𝓜.Nonempty) {A : Matrix X X R} :
    A ∈ 𝓜 ↔ ∀ x : X, A x ∈ (fun M : Matrix X X R ↦ M x) '' 𝓜 := by
  refine ⟨fun hA x ↦ ⟨A, hA, rfl⟩, fun hrow ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | _
  · obtain ⟨M₀, hM₀⟩ := hne; convert hM₀; ext x; exact IsEmpty.elim hX x
  · choose S hS_mem hS_row using hrow
    have hEq : Matrix.of (fun x y ↦ S x x y) = A := by ext x y; exact congr_fun (hS_row x) y
    exact hEq ▸ hsep S hS_mem
/-- If `𝓜` is nonempty, closed, and has separately specified rows, each projected row slice
`{M x₀ | M ∈ 𝓜}` is closed in `X → ℝ`. -/
theorem HasSeparatelySpecifiedRows.isClosed_row_image {X : Type*} {𝓜 : Set (Matrix X X ℝ)}
    (hsep : HasSeparatelySpecifiedRows 𝓜) (hne : 𝓜.Nonempty) (hcl : IsClosed 𝓜) (x₀ : X) :
    IsClosed ((fun M : Matrix X X ℝ ↦ M x₀) '' 𝓜) := by
  classical
  obtain ⟨M₀, hM₀⟩ := hne
  let ins : (X → ℝ) → Matrix X X ℝ := fun r ↦ Matrix.of fun x y ↦ if x = x₀ then r y else M₀ x y
  have hins_cont : Continuous ins := continuous_matrix fun x y ↦ by
    by_cases hx : x = x₀ <;> simp [ins, hx, continuous_apply, continuous_const]
  have himg : (fun M : Matrix X X ℝ ↦ M x₀) '' 𝓜 = ins ⁻¹' 𝓜 := by
    ext r; constructor
    · rintro ⟨M, hM, rfl⟩
      let S : X → Matrix X X ℝ := fun x ↦ if x = x₀ then M else M₀
      have hS : ∀ x, S x ∈ 𝓜 := fun x ↦ by dsimp only [S]; split_ifs <;> assumption
      have hEq : Matrix.of (fun x y ↦ S x x y) = ins (M x₀) := by
        ext x y; dsimp only [S, ins, Matrix.of_apply]
        split_ifs with hx
        · subst hx; rfl
        · rfl
      have hmem : Matrix.of (fun x y ↦ S x x y) ∈ 𝓜 := hsep S hS
      rwa [hEq] at hmem
    · intro hr; exact ⟨ins r, hr, by ext y; simp [ins]⟩
  rw [himg]; exact hcl.preimage hins_cont
/-- **Row-wise Hahn–Banach membership criterion**: if `𝓜` is a nonempty closed convex family of
real square matrices on a finite type `X` with separately specified rows, any matrix `A` satisfying
every row-wise lower linear inequality valid across `𝓜` belongs to `𝓜`. -/
theorem HasSeparatelySpecifiedRows.mem_of_forall_le_mulVec {X : Type*} [Fintype X]
    {𝓜 : Set (Matrix X X ℝ)} (hsep : HasSeparatelySpecifiedRows 𝓜) (hne : 𝓜.Nonempty)
    (hcl : IsClosed 𝓜) (hconv : Convex ℝ 𝓜) {A : Matrix X X ℝ}
    (hle : ∀ (f : X → ℝ) (x : X) (u : ℝ), (∀ M ∈ 𝓜, u ≤ (M *ᵥ f) x) → u ≤ (A *ᵥ f) x) :
    A ∈ 𝓜 := by
  classical
  by_contra hA
  have hnot_all : ¬ ∀ x : X, A x ∈ (fun M : Matrix X X ℝ ↦ M x) '' 𝓜 :=
    fun hall ↦ hA ((hsep.mem_iff_forall_row_mem hne).mpr hall)
  push Not at hnot_all; obtain ⟨x₀, hx₀⟩ := hnot_all
  let rowProj : Matrix X X ℝ →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun M ↦ M x₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrow_conv : Convex ℝ ((fun M : Matrix X X ℝ ↦ M x₀) '' 𝓜) := hconv.linear_image rowProj
  have hrow_cl : IsClosed ((fun M : Matrix X X ℝ ↦ M x₀) '' 𝓜) :=
    hsep.isClosed_row_image hne hcl x₀
  obtain ⟨φ, u, hφA, hφM⟩ := geometric_hahn_banach_point_closed hrow_conv hrow_cl hx₀
  let f : X → ℝ := fun y ↦ φ (Pi.single y 1)
  have hφ_eq : ∀ B : Matrix X X ℝ, φ (B x₀) = (B *ᵥ f) x₀ := fun B ↦ by
    conv_lhs => rw [pi_eq_sum_univ (B x₀)]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, f]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 2; ext z; simp [Pi.single_apply, eq_comm]
  have hu_le : u ≤ (A *ᵥ f) x₀ :=
    hle f x₀ u fun M hM ↦ (hφ_eq M ▸ (hφM (M x₀) ⟨M, hM, rfl⟩).le)
  linarith [hφ_eq A]

end SeparatelySpecifiedRows

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 2. Positively homogeneous operators, induced norm, and conjugate operator -/

private lemma sum_smul_indicator_singleton {Y : Type*} [Fintype Y] (f : Y → ℝ) :
    (∑ y : Y, f y • Set.indicator ({y} : Set Y) (1 : Y → ℝ)) = f := by
  classical
  ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
    mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
private lemma mulVec_indicator_singleton {Y : Type*} [Fintype Y] (A : Matrix Y Y ℝ) (x y : Y) :
    (A *ᵥ Set.indicator ({y} : Set Y) (1 : Y → ℝ)) x = A x y := by
  classical
  simp [Matrix.mulVec, dotProduct, Set.indicator_apply]

section NonnegHomogeneous

/-- An operator `M : (Y → ℝ) → (Y → ℝ)` on gambles is **non-negatively homogeneous** if
`M (c • f) = c • M f` for all `0 ≤ c` and `f : Y → ℝ`. -/
def IsNonnegHomogeneous {Y : Type*} (M : (Y → ℝ) → (Y → ℝ)) : Prop :=
  ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ f : Y → ℝ, M (c • f) = c • M f
theorem isNonnegHomogeneous_def {Y : Type*} (M : (Y → ℝ) → (Y → ℝ)) :
    IsNonnegHomogeneous M = (∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ f : Y → ℝ, M (c • f) = c • M f) :=by rfl
@[grind =] theorem isNonnegHomogeneous_iff {Y : Type*} {M : (Y → ℝ) → (Y → ℝ)} :
    IsNonnegHomogeneous M ↔ ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ f : Y → ℝ, M (c • f) = c • M f :=by rfl
theorem IsNonnegHomogeneous.apply {Y : Type*} {M : (Y → ℝ) → (Y → ℝ)}
    (hM : IsNonnegHomogeneous M) {c : ℝ} (hc : 0 ≤ c) (f : Y → ℝ) (y : Y) :
    M (c • f) y = c * M f y := congr_fun (hM hc f) y
theorem IsNonnegHomogeneous.map_zero {Y : Type*} {M : (Y → ℝ) → (Y → ℝ)}
    (hM : IsNonnegHomogeneous M) : M 0 = 0 := by simpa using hM le_rfl (0 : Y → ℝ)
theorem isNonnegHomogeneous_id {Y : Type*} : IsNonnegHomogeneous (id : (Y → ℝ) → (Y → ℝ)) :=
  fun _ _ _ ↦ rfl
theorem IsNonnegHomogeneous.comp {Y : Type*} {M N : (Y → ℝ) → (Y → ℝ)}
    (hM : IsNonnegHomogeneous M) (hN : IsNonnegHomogeneous N) : IsNonnegHomogeneous (M ∘ N) :=
  fun _ hc f ↦ by simp only [Function.comp_apply, hN hc f, hM hc (N f)]
theorem IsNonnegHomogeneous.add {Y : Type*} {M N : (Y → ℝ) → (Y → ℝ)}
    (hM : IsNonnegHomogeneous M) (hN : IsNonnegHomogeneous N) : IsNonnegHomogeneous (M + N) :=
  fun _ hc f ↦ by simp only [Pi.add_apply, hM hc f, hN hc f, smul_add]
theorem IsNonnegHomogeneous.smul {Y : Type*} {M : (Y → ℝ) → (Y → ℝ)}
    (hM : IsNonnegHomogeneous M) {a : ℝ} (_ha : 0 ≤ a) : IsNonnegHomogeneous (a • M) :=
  fun _ hc f ↦ by ext y; simp only [Pi.smul_apply, hM hc f, smul_eq_mul]; ring
/-- Linear matrix action `f ↦ A *ᵥ f` is non-negatively homogeneous. -/
theorem isNonnegHomogeneous_mulVec {Y : Type*} [Fintype Y] (A : Matrix Y Y ℝ) :
    IsNonnegHomogeneous (fun f ↦ A *ᵥ f) := fun c _ f ↦ Matrix.mulVec_smul A c f

end NonnegHomogeneous

section InducedOpNorm

variable {Y : Type*} [Fintype Y]

/-- An operator `M : (Y → ℝ) → (Y → ℝ)` is **unit-sphere bounded** if `‖M f‖` is bounded above on
the supremum-norm unit sphere `{f : Y → ℝ | ‖f‖ = 1}`. -/
def IsUnitSphereBounded (M : (Y → ℝ) → (Y → ℝ)) : Prop :=
  BddAbove ((fun f : Y → ℝ ↦ ‖M f‖) '' {f : Y → ℝ | ‖f‖ = 1})
theorem isUnitSphereBounded_def (M : (Y → ℝ) → (Y → ℝ)) :
    IsUnitSphereBounded M = BddAbove ((fun f : Y → ℝ ↦ ‖M f‖) '' {f : Y → ℝ | ‖f‖ = 1}) :=by rfl
@[simp, grind =] theorem isUnitSphereBounded_iff {M : (Y → ℝ) → (Y → ℝ)} :
    IsUnitSphereBounded M ↔ BddAbove ((fun f : Y → ℝ ↦ ‖M f‖) '' {f : Y → ℝ | ‖f‖ = 1}) :=by rfl
/-- Any Lipschitz operator `M` satisfying `M 0 = 0` is unit-sphere bounded. -/
theorem IsUnitSphereBounded.of_lipschitzWith {M : (Y → ℝ) → (Y → ℝ)} {K : ℝ≥0}
    (h0 : M 0 = 0) (hL : LipschitzWith K M) : IsUnitSphereBounded M := by
  refine ⟨K, ?_⟩
  rintro _ ⟨f, hf : ‖f‖ = 1, rfl⟩; simpa [dist_zero_right, h0, hf] using hL.dist_le_mul f 0
/-- **Induced operator norm** `sup {‖M f‖ : ‖f‖ = 1}` of `M : (Y → ℝ) → (Y → ℝ)`. -/
noncomputable def inducedOpNorm (M : (Y → ℝ) → (Y → ℝ)) : ℝ :=
  sSup ((fun f : Y → ℝ ↦ ‖M f‖) '' {f : Y → ℝ | ‖f‖ = 1})
theorem inducedOpNorm_def (M : (Y → ℝ) → (Y → ℝ)) :
    inducedOpNorm M = sSup ((fun f : Y → ℝ ↦ ‖M f‖) '' {f : Y → ℝ | ‖f‖ = 1}) :=by rfl
theorem inducedOpNorm_of_isEmpty [IsEmpty Y] (M : (Y → ℝ) → (Y → ℝ)) : inducedOpNorm M = 0 := by
  have hempty : {f : Y → ℝ | ‖f‖ = 1} = ∅ := by ext f; simp [Pi.norm_def]
  simp [inducedOpNorm_def, hempty]
theorem inducedOpNorm_nonneg (M : (Y → ℝ) → (Y → ℝ)) : 0 ≤ inducedOpNorm M :=
  Real.sSup_nonneg fun _ ⟨_, _, hf⟩ ↦ hf ▸ norm_nonneg _
theorem norm_apply_le_inducedOpNorm_of_norm_eq_one {M : (Y → ℝ) → (Y → ℝ)}
    (hbdd : IsUnitSphereBounded M) {f : Y → ℝ} (hf : ‖f‖ = 1) : ‖M f‖ ≤ inducedOpNorm M :=
  le_csSup hbdd ⟨f, hf, rfl⟩
/-- **Homogeneous operator norm bound**: if `M` is non-negatively homogeneous and unit-sphere
bounded, then `‖M f‖ ≤ inducedOpNorm M * ‖f‖` for every `f : Y → ℝ`. -/
theorem norm_apply_le_inducedOpNorm_mul {M : (Y → ℝ) → (Y → ℝ)}
    (hpos : IsNonnegHomogeneous M) (hbdd : IsUnitSphereBounded M) (f : Y → ℝ) :
    ‖M f‖ ≤ inducedOpNorm M * ‖f‖ := by
  by_cases hf0 : ‖f‖ = 0
  · rw [hf0, mul_zero, norm_eq_zero.mp hf0, hpos.map_zero, norm_zero]
  · have hpos_norm : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    let g : Y → ℝ := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ = 1 := by simp [g, norm_smul, inv_mul_cancel₀ hf0]
    have hfg : f = ‖f‖ • g := by simp [g, smul_smul, mul_inv_cancel₀ hf0]
    calc ‖M f‖ = ‖M (‖f‖ • g)‖ := by rw [← hfg]
      _ = ‖f‖ * ‖M g‖ := by rw [hpos hpos_norm.le g, norm_smul, Real.norm_of_nonneg hpos_norm.le]
      _ ≤ ‖f‖ * inducedOpNorm M :=
        mul_le_mul_of_nonneg_left (norm_apply_le_inducedOpNorm_of_norm_eq_one hbdd hg_norm)
          hpos_norm.le
      _ = inducedOpNorm M * ‖f‖ := mul_comm _ _
theorem inducedOpNorm_le_iff [Nonempty Y] {M : (Y → ℝ) → (Y → ℝ)}
    (hbdd : IsUnitSphereBounded M) {C : ℝ} :
    inducedOpNorm M ≤ C ↔ ∀ f : Y → ℝ, ‖f‖ = 1 → ‖M f‖ ≤ C := by
  have hne : ((fun f : Y → ℝ ↦ ‖M f‖) '' {f : Y → ℝ | ‖f‖ = 1}).Nonempty :=
    ⟨‖M 1‖, 1, norm_one, rfl⟩
  rw [inducedOpNorm_def, csSup_le_iff hbdd hne]
  exact ⟨fun h f hf ↦ h ‖M f‖ ⟨f, hf, rfl⟩, by rintro h _ ⟨f, hf, rfl⟩; exact h f hf⟩
theorem inducedOpNorm_le_iff_of_nonneg {M : (Y → ℝ) → (Y → ℝ)}
    (hbdd : IsUnitSphereBounded M) {C : ℝ} (hC : 0 ≤ C) :
    inducedOpNorm M ≤ C ↔ ∀ f : Y → ℝ, ‖f‖ = 1 → ‖M f‖ ≤ C := by
  rcases isEmpty_or_nonempty Y with hY | _
  · rw [inducedOpNorm_of_isEmpty]; exact ⟨fun _ f hf ↦ by simp [Pi.norm_def] at hf, fun _ ↦ hC⟩
  · exact inducedOpNorm_le_iff hbdd
/-- Submultiplicativity of `inducedOpNorm` under operator composition. -/
theorem inducedOpNorm_comp_le {M N : (Y → ℝ) → (Y → ℝ)}
    (hM_pos : IsNonnegHomogeneous M) (hM_bdd : IsUnitSphereBounded M)
    (hN_bdd : IsUnitSphereBounded N) :
    inducedOpNorm (M ∘ N) ≤ inducedOpNorm M * inducedOpNorm N := by
  have hcomp : IsUnitSphereBounded (M ∘ N) := by
    refine ⟨inducedOpNorm M * inducedOpNorm N, ?_⟩; rintro _ ⟨f, hf, rfl⟩
    exact (norm_apply_le_inducedOpNorm_mul hM_pos hM_bdd (N f)).trans
      (mul_le_mul_of_nonneg_left (norm_apply_le_inducedOpNorm_of_norm_eq_one hN_bdd hf)
        (inducedOpNorm_nonneg M))
  refine (inducedOpNorm_le_iff_of_nonneg hcomp
    (mul_nonneg (inducedOpNorm_nonneg M) (inducedOpNorm_nonneg N))).mpr fun f hf ↦ ?_
  exact (norm_apply_le_inducedOpNorm_mul hM_pos hM_bdd (N f)).trans
    (mul_le_mul_of_nonneg_left (norm_apply_le_inducedOpNorm_of_norm_eq_one hN_bdd hf)
      (inducedOpNorm_nonneg M))
/-- Linear matrix action `f ↦ A *ᵥ f` is unit-sphere bounded. -/
theorem isUnitSphereBounded_mulVec (A : Matrix Y Y ℝ) :
    IsUnitSphereBounded (fun f ↦ A *ᵥ f) := by
  open scoped Matrix.Norms.Operator in refine ⟨‖A‖, ?_⟩
  rintro _ ⟨f, hf : ‖f‖ = 1, rfl⟩; simpa [hf] using Matrix.linfty_opNorm_mulVec A f
/-- On a nonempty finite type `Y`, the `L∞` operator norm of `A : Matrix Y Y ℝ` equals the maximum
absolute row sum `max_{x ∈ Y} ∑_{y ∈ Y} |A x y|`. -/
theorem linfty_opNorm_eq_sup'_sum_abs [Nonempty Y] (A : Matrix Y Y ℝ) :
    (open scoped Matrix.Norms.Operator in ‖A‖) =
      Finset.univ.sup' Finset.univ_nonempty fun x ↦ ∑ y, |A x y| := by
  open scoped Matrix.Norms.Operator in rw [Matrix.linfty_opNorm_def]
  apply le_antisymm
  · have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ y, |A i y| := by
      obtain ⟨x⟩ := ‹Nonempty Y›
      exact (Finset.sum_nonneg fun y _ ↦ abs_nonneg (A x y)).trans
        (Finset.le_sup' (fun i ↦ ∑ y, |A i y|) (Finset.mem_univ x))
    have hnn : (Finset.univ.sup fun x : Y ↦ ∑ y : Y, ‖A x y‖₊) ≤
        Real.toNNReal (Finset.univ.sup' Finset.univ_nonempty fun x ↦ ∑ y, |A x y|) := by
      refine Finset.sup_le fun x _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnonneg]; push_cast
      have hle : ∑ y : Y, |A x y| ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ y, |A i y| :=
        Finset.le_sup' (fun i ↦ ∑ y, |A i y|) (Finset.mem_univ x)
      simpa [Real.norm_eq_abs] using hle
    exact (show ((Finset.univ.sup fun x : Y ↦ ∑ y : Y, ‖A x y‖₊ : ℝ≥0) : ℝ) ≤
        (Real.toNNReal (Finset.univ.sup' Finset.univ_nonempty fun x ↦ ∑ y, |A x y|) : ℝ) by
      exact_mod_cast hnn).trans_eq (Real.coe_toNNReal _ hnonneg)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    have hrow : (∑ y : Y, ‖A x y‖₊ : ℝ) ≤
        ((Finset.univ.sup fun i : Y ↦ ∑ y : Y, ‖A i y‖₊ : ℝ≥0) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun i : Y ↦ ∑ y : Y, ‖A i y‖₊) (Finset.mem_univ x)
    simpa [Real.norm_eq_abs] using hrow
/-- **Linear matrix induced operator norm identity (maximum absolute row sum)**: on a nonempty
finite set `Y`, `inducedOpNorm (fun f ↦ A *ᵥ f) = max_{x ∈ Y} ∑_{y ∈ Y} |A x y|`. -/
theorem inducedOpNorm_mulVec [Nonempty Y] (A : Matrix Y Y ℝ) :
    inducedOpNorm (fun f ↦ A *ᵥ f) =
      Finset.univ.sup' Finset.univ_nonempty fun x ↦ ∑ y, |A x y| := by
  apply le_antisymm
  · refine (inducedOpNorm_le_iff (isUnitSphereBounded_mulVec A)).mpr fun f hf ↦ ?_
    rw [← linfty_opNorm_eq_sup'_sum_abs A]
    open scoped Matrix.Norms.Operator in simpa [hf] using Matrix.linfty_opNorm_mulVec A f
  · obtain ⟨x₀, -, hx₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : Y ↦ ∑ y : Y, |A x y|)
    rw [hx₀]; let f₀ : Y → ℝ := fun y ↦ if 0 ≤ A x₀ y then 1 else -1
    have hf₀_abs : ∀ y : Y, |f₀ y| = 1 := fun y ↦ by dsimp only [f₀]; split_ifs <;> norm_num
    have hf₀_norm : ‖f₀‖ = 1 := by
      apply le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y ↦ (hf₀_abs y).le)
      obtain ⟨y₀⟩ := ‹Nonempty Y›; exact (hf₀_abs y₀).symm.le.trans (norm_le_pi_norm f₀ y₀)
    have hval : (A *ᵥ f₀) x₀ = ∑ y : Y, |A x₀ y| := by
      simp only [Matrix.mulVec, dotProduct, f₀]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    calc ∑ y : Y, |A x₀ y| ≤ |(A *ᵥ f₀) x₀| := by rw [hval]; exact le_abs_self _
      _ ≤ ‖A *ᵥ f₀‖ := norm_le_pi_norm (A *ᵥ f₀) x₀
      _ ≤ inducedOpNorm (fun f ↦ A *ᵥ f) :=
        norm_apply_le_inducedOpNorm_of_norm_eq_one (isUnitSphereBounded_mulVec A) hf₀_norm
/-- The induced operator norm of `f ↦ A *ᵥ f` agrees with Mathlib's `L∞` matrix operator norm
`‖A‖` for every finite index type `Y`. -/
theorem inducedOpNorm_mulVec_eq_linfty_opNorm (A : Matrix Y Y ℝ) :
    inducedOpNorm (fun f ↦ A *ᵥ f) = (open scoped Matrix.Norms.Operator in ‖A‖) := by
  rcases isEmpty_or_nonempty Y with _ | _
  · open scoped Matrix.Norms.Operator in simp [inducedOpNorm_of_isEmpty, Matrix.linfty_opNorm_def]
  · rw [inducedOpNorm_mulVec A, linfty_opNorm_eq_sup'_sum_abs A]

end InducedOpNorm

section ConjugateOp

/-- **Conjugate operator** `M°(f) := -M(-f)` of a gamble operator `M : (Y → ℝ) → (Y → ℝ)`. -/
def conjugateOp {Y : Type*} (M : (Y → ℝ) → (Y → ℝ)) (f : Y → ℝ) : Y → ℝ := -M (-f)
theorem conjugateOp_def {Y : Type*} (M : (Y → ℝ) → (Y → ℝ)) :
    conjugateOp M = fun f ↦ -M (-f) :=by rfl
@[simp, grind =] theorem conjugateOp_apply {Y : Type*} (M : (Y → ℝ) → (Y → ℝ)) (f : Y → ℝ) :
    conjugateOp M f = -M (-f) :=by rfl
@[simp] theorem conjugateOp_conjugateOp {Y : Type*} (M : (Y → ℝ) → (Y → ℝ)) :
    conjugateOp (conjugateOp M) = M := by ext f y; simp [conjugateOp_apply]
theorem conjugateOp_comp {Y : Type*} (M N : (Y → ℝ) → (Y → ℝ)) :
    conjugateOp (M ∘ N) = conjugateOp M ∘ conjugateOp N := by ext f y; simp [conjugateOp_apply]
@[simp] theorem conjugateOp_mulVec {Y : Type*} [Fintype Y] (A : Matrix Y Y ℝ) :
    conjugateOp (fun f ↦ A *ᵥ f) = fun f ↦ A *ᵥ f := by
  ext f y; simp [conjugateOp_apply, Matrix.mulVec_neg]
theorem isNonnegHomogeneous_conjugateOp_iff {Y : Type*} {M : (Y → ℝ) → (Y → ℝ)} :
    IsNonnegHomogeneous (conjugateOp M) ↔ IsNonnegHomogeneous M := by
  refine ⟨fun h c hc f ↦ ?_, fun h c hc f ↦ ?_⟩
  · simpa [conjugateOp_apply, smul_neg] using congr_arg Neg.neg (h hc (-f))
  · simp [conjugateOp_apply, ← smul_neg, h hc (-f)]
private lemma image_norm_conjugateOp_unitSphere {Y : Type*} [Fintype Y] (M : (Y → ℝ) → (Y → ℝ)) :
    (fun f : Y → ℝ ↦ ‖conjugateOp M f‖) '' {f : Y → ℝ | ‖f‖ = 1} =
      (fun f : Y → ℝ ↦ ‖M f‖) '' {f : Y → ℝ | ‖f‖ = 1} := by
  ext r; constructor
  · rintro ⟨f, hf : ‖f‖ = 1, rfl⟩; exact ⟨-f, by simpa using hf, by simp [conjugateOp_apply]⟩
  · rintro ⟨f, hf : ‖f‖ = 1, rfl⟩; exact ⟨-f, by simpa using hf, by simp [conjugateOp_apply]⟩
@[simp] theorem inducedOpNorm_conjugateOp {Y : Type*} [Fintype Y] (M : (Y → ℝ) → (Y → ℝ)) :
    inducedOpNorm (conjugateOp M) = inducedOpNorm M := by
  simp only [inducedOpNorm_def, image_norm_conjugateOp_unitSphere]

end ConjugateOp

private lemma isClosed_rowSum_eq {X : Type*} [Fintype X] (c : ℝ) :
    IsClosed {M : Matrix X X ℝ | ∀ x : X, ∑ y : X, M x y = c} := by
  have hEq : {M : Matrix X X ℝ | ∀ x : X, ∑ y : X, M x y = c} =
      ⋂ x : X, (fun M : Matrix X X ℝ ↦ ∑ y : X, M x y) ⁻¹' {c} := by ext; simp
  rw [hEq]; exact isClosed_iInter fun x ↦ isClosed_singleton.preimage
    (continuous_finsetSum Finset.univ fun y _ ↦ continuous_apply_apply (ι := X) x y)

private lemma isClosed_le_mulVec {X : Type*} [Fintype X] (op : (X → ℝ) → (X → ℝ)) :
    IsClosed {M : Matrix X X ℝ | ∀ (f : X → ℝ) (x : X), op f x ≤ (M *ᵥ f) x} := by
  have hEq : {M : Matrix X X ℝ | ∀ (f : X → ℝ) (x : X), op f x ≤ (M *ᵥ f) x} =
      ⋂ (f : X → ℝ) (x : X), (fun M : Matrix X X ℝ ↦ (M *ᵥ f) x) ⁻¹' Set.Ici (op f x) := by
    ext; simp
  rw [hEq]; exact isClosed_iInter fun f ↦ isClosed_iInter fun x ↦ isClosed_Ici.preimage
    (continuous_finsetSum Finset.univ fun y _ ↦
      (continuous_apply_apply (ι := X) x y).mul continuous_const)

/-! ### 3. Lower and upper transition operators and credal duality -/

section TransitionOperators

variable {X : Type*} [Fintype X]

section NonemptyTransition

variable [Nonempty X]

/-- **Lower transition operator** on a nonempty finite state space `X`: minimum-preserving from
below, superadditive, and non-negatively homogeneous. -/
def IsLowerTransitionOp (T_low : (X → ℝ) → (X → ℝ)) : Prop :=
  (∀ (f : X → ℝ) (x : X), Finset.univ.inf' Finset.univ_nonempty f ≤ T_low f x) ∧
    (∀ f g : X → ℝ, T_low f + T_low g ≤ T_low (f + g)) ∧ IsNonnegHomogeneous T_low
theorem isLowerTransitionOp_def (T_low : (X → ℝ) → (X → ℝ)) :
    IsLowerTransitionOp T_low =
      ((∀ (f : X → ℝ) (x : X), Finset.univ.inf' Finset.univ_nonempty f ≤ T_low f x) ∧
        (∀ f g : X → ℝ, T_low f + T_low g ≤ T_low (f + g)) ∧ IsNonnegHomogeneous T_low) :=by rfl
@[grind =] theorem isLowerTransitionOp_iff {T_low : (X → ℝ) → (X → ℝ)} :
    IsLowerTransitionOp T_low ↔
      (∀ (f : X → ℝ) (x : X), Finset.univ.inf' Finset.univ_nonempty f ≤ T_low f x) ∧
        (∀ f g : X → ℝ, T_low f + T_low g ≤ T_low (f + g)) ∧ IsNonnegHomogeneous T_low :=by rfl
/-- **Upper transition operator** on a nonempty finite state space `X`: maximum-bounded from above,
subadditive, and non-negatively homogeneous. -/
def IsUpperTransitionOp (T_up : (X → ℝ) → (X → ℝ)) : Prop :=
  (∀ (f : X → ℝ) (x : X), T_up f x ≤ Finset.univ.sup' Finset.univ_nonempty f) ∧
    (∀ f g : X → ℝ, T_up (f + g) ≤ T_up f + T_up g) ∧ IsNonnegHomogeneous T_up
theorem isUpperTransitionOp_def (T_up : (X → ℝ) → (X → ℝ)) :
    IsUpperTransitionOp T_up =
      ((∀ (f : X → ℝ) (x : X), T_up f x ≤ Finset.univ.sup' Finset.univ_nonempty f) ∧
        (∀ f g : X → ℝ, T_up (f + g) ≤ T_up f + T_up g) ∧ IsNonnegHomogeneous T_up) :=by rfl
@[grind =] theorem isUpperTransitionOp_iff {T_up : (X → ℝ) → (X → ℝ)} :
    IsUpperTransitionOp T_up ↔
      (∀ (f : X → ℝ) (x : X), T_up f x ≤ Finset.univ.sup' Finset.univ_nonempty f) ∧
        (∀ f g : X → ℝ, T_up (f + g) ≤ T_up f + T_up g) ∧ IsNonnegHomogeneous T_up :=by rfl
theorem IsLowerTransitionOp.inf'_le {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) (f : X → ℝ) (x : X) :
    Finset.univ.inf' Finset.univ_nonempty f ≤ T_low f x := hT.1 f x
theorem IsLowerTransitionOp.add_le_map_add {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) (f g : X → ℝ) : T_low f + T_low g ≤ T_low (f + g) := hT.2.1 f g
theorem IsLowerTransitionOp.isNonnegHomogeneous {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) : IsNonnegHomogeneous T_low := hT.2.2
theorem IsLowerTransitionOp.map_zero {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) : T_low 0 = 0 := hT.isNonnegHomogeneous.map_zero
theorem IsUpperTransitionOp.le_sup' {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) (f : X → ℝ) (x : X) :
    T_up f x ≤ Finset.univ.sup' Finset.univ_nonempty f := hT.1 f x
theorem IsUpperTransitionOp.map_add_le {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) (f g : X → ℝ) : T_up (f + g) ≤ T_up f + T_up g := hT.2.1 f g
theorem IsUpperTransitionOp.isNonnegHomogeneous {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) : IsNonnegHomogeneous T_up := hT.2.2
theorem IsUpperTransitionOp.map_zero {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) : T_up 0 = 0 := hT.isNonnegHomogeneous.map_zero
private lemma inf'_neg_eq_neg_sup' (f : X → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (-f) = -Finset.univ.sup' Finset.univ_nonempty f := by
  apply le_antisymm
  · obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    rw [hy]; exact Finset.inf'_le (-f) (Finset.mem_univ y)
  · obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (-f)
    rw [hy]; exact neg_le_neg (Finset.le_sup' f (Finset.mem_univ y))
/-- The conjugate of a lower transition operator is an upper transition operator. -/
theorem IsLowerTransitionOp.isUpperTransitionOp_conjugateOp {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) : IsUpperTransitionOp (conjugateOp T_low) := by
  refine ⟨fun f x ↦ ?_, fun f g x ↦ ?_, isNonnegHomogeneous_conjugateOp_iff.mpr hT.2.2⟩
  · have h := hT.inf'_le (-f) x; rw [inf'_neg_eq_neg_sup'] at h
    simp only [conjugateOp_apply, Pi.neg_apply]; linarith
  · have h := hT.add_le_map_add (-f) (-g) x; have hneg : -(f + g) = -f + -g := neg_add f g
    simp only [conjugateOp_apply, Pi.neg_apply, Pi.add_apply, hneg] at h ⊢; linarith
/-- The conjugate of an upper transition operator is a lower transition operator. -/
theorem IsUpperTransitionOp.isLowerTransitionOp_conjugateOp {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) : IsLowerTransitionOp (conjugateOp T_up) := by
  refine ⟨fun f x ↦ ?_, fun f g x ↦ ?_, isNonnegHomogeneous_conjugateOp_iff.mpr hT.2.2⟩
  · have h := hT.le_sup' (-f) x; have hinf := inf'_neg_eq_neg_sup' (-f); rw [neg_neg] at hinf
    simp only [conjugateOp_apply, Pi.neg_apply]; linarith
  · have h := hT.map_add_le (-f) (-g) x; have hneg : -(f + g) = -f + -g := neg_add f g
    simp only [conjugateOp_apply, Pi.neg_apply, Pi.add_apply, hneg] at h ⊢; linarith
theorem isUpperTransitionOp_conjugateOp_iff {M : (X → ℝ) → (X → ℝ)} :
    IsUpperTransitionOp (conjugateOp M) ↔ IsLowerTransitionOp M :=
  ⟨fun h ↦ conjugateOp_conjugateOp M ▸ h.isLowerTransitionOp_conjugateOp,
    IsLowerTransitionOp.isUpperTransitionOp_conjugateOp⟩
theorem isLowerTransitionOp_conjugateOp_iff {M : (X → ℝ) → (X → ℝ)} :
    IsLowerTransitionOp (conjugateOp M) ↔ IsUpperTransitionOp M :=
  ⟨fun h ↦ conjugateOp_conjugateOp M ▸ h.isUpperTransitionOp_conjugateOp,
    IsUpperTransitionOp.isLowerTransitionOp_conjugateOp⟩
/-- Right action `f ↦ T *ᵥ f` of a row-stochastic matrix `T` is a lower transition operator. -/
theorem IsStochasticMatrix.isLowerTransitionOp_mulVec {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) : IsLowerTransitionOp (fun f ↦ T *ᵥ f) := by
  refine ⟨fun f x ↦ ?_, fun f g ↦ (Matrix.mulVec_add T f g).ge, isNonnegHomogeneous_mulVec T⟩
  calc Finset.univ.inf' Finset.univ_nonempty f
      = (∑ y : X, T x y) * Finset.univ.inf' Finset.univ_nonempty f := by rw [hT.row_sum x, one_mul]
    _ = ∑ y : X, T x y * Finset.univ.inf' Finset.univ_nonempty f := Finset.sum_mul _ _ _
    _ ≤ ∑ y : X, T x y * f y := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le f (Finset.mem_univ y)) (hT.nonneg x y)
    _ = (T *ᵥ f) x := rfl
theorem IsUpperTransitionOp.map_const {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) (c : ℝ) : T_up (fun _ ↦ c) = fun _ ↦ c := by
  ext x
  have hle : T_up (fun _ ↦ c) x ≤ c :=
    (hT.le_sup' (fun _ ↦ c) x).trans_eq (Finset.sup'_const Finset.univ_nonempty c)
  have hneg : T_up (fun _ ↦ -c) x ≤ -c :=
    (hT.le_sup' (fun _ ↦ -c) x).trans_eq (Finset.sup'_const Finset.univ_nonempty (-c))
  have h0 : 0 ≤ T_up (fun _ ↦ c) x + T_up (fun _ ↦ -c) x := by
    have hadd := hT.map_add_le (fun _ ↦ c) (fun _ ↦ -c) x
    have hzero : ((fun _ : X ↦ c) + fun _ : X ↦ -c) = 0 := by ext; simp
    rw [hzero, hT.map_zero] at hadd; exact hadd
  linarith
theorem IsUpperTransitionOp.monotone {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) : Monotone T_up := by
  intro f g hfg x; have hsplit : f = g + (f - g) := by ext y; simp
  have hsup : Finset.univ.sup' Finset.univ_nonempty (f - g) ≤ 0 :=
    Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ sub_nonpos.mpr (hfg y)
  have h1 : T_up f x ≤ T_up g x + T_up (f - g) x := by
    simpa [← hsplit] using hT.map_add_le g (f - g) x
  have h2 : T_up (f - g) x ≤ 0 := (hT.le_sup' (f - g) x).trans hsup
  linarith
/-- **Row-wise sublinear expectation bridge**: at every state `x : X`, evaluating an upper
transition operator defines a sublinear expectation on `(X → ℝ, 1)`. -/
theorem IsUpperTransitionOp.isSublinearExpectation_eval {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) (x : X) :
    IsSublinearExpectation (1 : X → ℝ) (fun f ↦ T_up f x) :=
  isSublinearExpectation_iff.mpr
    ⟨isNonlinearExpectation_iff.mpr
      ⟨fun _ _ hfg ↦ hT.monotone hfg x, fun c ↦ by
        have heq : c • (1 : X → ℝ) = fun _ ↦ c := by ext; simp
        rw [heq]; exact congr_fun (hT.map_const c) x⟩,
      Subadditive.isSublinear_iff.mpr
        ⟨fun f g ↦ hT.map_add_le f g x, fun c f hc ↦ hT.isNonnegHomogeneous.apply hc f x⟩⟩
theorem IsLowerTransitionOp.isSublinearExpectation_conjugateOp_eval {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) (x : X) :
    IsSublinearExpectation (1 : X → ℝ) (fun f ↦ conjugateOp T_low f x) :=
  hT.isUpperTransitionOp_conjugateOp.isSublinearExpectation_eval x
theorem IsUpperTransitionOp.map_add_const {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) (f : X → ℝ) (c : ℝ) :
    T_up (f + fun _ ↦ c) = T_up f + fun _ ↦ c := by
  have heq : (fun _ : X ↦ c) = c • (1 : X → ℝ) := by ext; simp
  rw [heq]; ext x; simpa using (hT.isSublinearExpectation_eval x).map_add_smul f c
/-- Constant-shift equivariance `T_low (f + fun _ ↦ c) = T_low f + fun _ ↦ c` of a lower transition
operator. -/
theorem IsLowerTransitionOp.map_add_const {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) (f : X → ℝ) (c : ℝ) :
    T_low (f + fun _ ↦ c) = T_low f + fun _ ↦ c := by
  have heq : (fun _ : X ↦ c) = c • (1 : X → ℝ) := by ext; simp
  rw [heq]; ext x
  simpa [lowerExpectation_apply, conjugateOp_apply] using
    (hT.isSublinearExpectation_conjugateOp_eval x).lowerExpectation_add_smul f c
/-- Every lower transition operator is order-monotone. -/
theorem IsLowerTransitionOp.monotone {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) : Monotone T_low := fun f g hfg x ↦ by
  have h := (hT.isSublinearExpectation_conjugateOp_eval x).lowerExpectation_mono hfg
  simpa [lowerExpectation_apply, conjugateOp_apply] using h
/-- Nonnegativity preservation `0 ≤ f → 0 ≤ T_low f` for a lower transition operator. -/
theorem IsLowerTransitionOp.apply_nonneg {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) {f : X → ℝ} (hf : 0 ≤ f) : 0 ≤ T_low f := by
  simpa [hT.map_zero] using hT.monotone hf
omit [Nonempty X] in
private lemma le_norm_smul_one_pi (z : X → ℝ) : z ≤ ‖z‖ • (1 : X → ℝ) := fun x ↦ by
  have h : |z x| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z x
  simpa [Pi.smul_apply, smul_eq_mul] using (le_abs_self (z x)).trans h
theorem IsUpperTransitionOp.norm_sub_le {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) (f g : X → ℝ) : ‖T_up f - T_up g‖ ≤ ‖f - g‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg (f - g))).mpr fun x ↦
    (hT.isSublinearExpectation_eval x).abs_sub_le_norm le_norm_smul_one_pi f g
theorem IsLowerTransitionOp.norm_sub_le {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) (f g : X → ℝ) : ‖T_low f - T_low g‖ ≤ ‖f - g‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg (f - g))).mpr fun x ↦ by
    simpa [lowerExpectation_apply, conjugateOp_apply] using
      (hT.isSublinearExpectation_conjugateOp_eval x).abs_lowerExpectation_sub_le_norm
        le_norm_smul_one_pi f g
theorem IsUpperTransitionOp.lipschitzWith {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) : LipschitzWith 1 T_up :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by simpa [dist_eq_norm] using hT.norm_sub_le f g
/-- Every lower transition operator is `1`-Lipschitz in the supremum norm. -/
theorem IsLowerTransitionOp.lipschitzWith {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) : LipschitzWith 1 T_low :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by simpa [dist_eq_norm] using hT.norm_sub_le f g
theorem IsUpperTransitionOp.inducedOpNorm_eq_one {T_up : (X → ℝ) → (X → ℝ)}
    (hT : IsUpperTransitionOp T_up) : inducedOpNorm T_up = 1 := by
  have hbdd := IsUnitSphereBounded.of_lipschitzWith hT.map_zero hT.lipschitzWith
  apply le_antisymm
  · refine (inducedOpNorm_le_iff hbdd).mpr fun f hf ↦ ?_
    simpa [hT.map_zero, hf] using hT.norm_sub_le f 0
  · have h1 : ‖T_up (1 : X → ℝ)‖ = 1 := by
      rw [show (1 : X → ℝ) = fun _ ↦ 1 from rfl, hT.map_const 1]; simp
    exact h1 ▸ norm_apply_le_inducedOpNorm_of_norm_eq_one hbdd norm_one
/-- Every lower transition operator has induced operator norm equal to `1`. -/
theorem IsLowerTransitionOp.inducedOpNorm_eq_one {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) : inducedOpNorm T_low = 1 := by
  rw [← inducedOpNorm_conjugateOp]; exact hT.isUpperTransitionOp_conjugateOp.inducedOpNorm_eq_one

end NonemptyTransition

section TransitionCredalDefs

/-- **Dominating set of row-stochastic transition matrices**
`{T : Matrix X X ℝ | IsStochasticMatrix T ∧ ∀ f, T_low f ≤ T *ᵥ f}` of `T_low`. -/
def dominatingStochasticMatrices (T_low : (X → ℝ) → (X → ℝ)) : Set (Matrix X X ℝ) :=
  {T : Matrix X X ℝ | IsStochasticMatrix T ∧ ∀ f : X → ℝ, T_low f ≤ T *ᵥ f}
theorem dominatingStochasticMatrices_def (T_low : (X → ℝ) → (X → ℝ)) :
    dominatingStochasticMatrices T_low =
      {T : Matrix X X ℝ | IsStochasticMatrix T ∧ ∀ f : X → ℝ, T_low f ≤ T *ᵥ f} :=by rfl
@[grind =] theorem mem_dominatingStochasticMatrices_iff {T_low : (X → ℝ) → (X → ℝ)}
    {T : Matrix X X ℝ} :
    T ∈ dominatingStochasticMatrices T_low ↔
      IsStochasticMatrix T ∧ ∀ f : X → ℝ, T_low f ≤ T *ᵥ f :=by rfl
/-- **Lower transition operator of a matrix set**
`(lowerTransitionOfSet 𝓣 f)(x) := inf_{T ∈ 𝓣} (T *ᵥ f) x`. -/
noncomputable def lowerTransitionOfSet (𝓣 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) : ℝ :=
  sInf ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝓣)
theorem lowerTransitionOfSet_def (𝓣 : Set (Matrix X X ℝ)) :
    lowerTransitionOfSet 𝓣 = fun f x ↦ sInf ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝓣) :=by rfl
@[simp, grind =] theorem lowerTransitionOfSet_apply (𝓣 : Set (Matrix X X ℝ)) (f : X → ℝ)
    (x : X) : lowerTransitionOfSet 𝓣 f x = sInf ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝓣) :=by rfl
/-- **Upper transition operator of a matrix set**
`(upperTransitionOfSet 𝓣 f)(x) := sup_{T ∈ 𝓣} (T *ᵥ f) x`. -/
noncomputable def upperTransitionOfSet (𝓣 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) : ℝ :=
  sSup ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝓣)
theorem upperTransitionOfSet_def (𝓣 : Set (Matrix X X ℝ)) :
    upperTransitionOfSet 𝓣 = fun f x ↦ sSup ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝓣) :=by rfl
@[simp, grind =] theorem upperTransitionOfSet_apply (𝓣 : Set (Matrix X X ℝ)) (f : X → ℝ)
    (x : X) : upperTransitionOfSet 𝓣 f x = sSup ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝓣) :=by rfl
theorem isClosed_dominatingStochasticMatrices (T_low : (X → ℝ) → (X → ℝ)) :
    IsClosed (dominatingStochasticMatrices T_low) := by
  have h1 : IsClosed {T : Matrix X X ℝ | ∀ x y, 0 ≤ T x y} := by
    have hEq : {T : Matrix X X ℝ | ∀ x y, 0 ≤ T x y} =
        ⋂ (x : X) (y : X), (fun T : Matrix X X ℝ ↦ T x y) ⁻¹' Set.Ici 0 := by ext; simp
    rw [hEq]; exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_Ici.preimage (continuous_apply_apply (ι := X) x y)
  have hEq : dominatingStochasticMatrices T_low =
      ({T | ∀ x y, 0 ≤ T x y} ∩ {T | ∀ x, ∑ y, T x y = 1}) ∩
        {T | ∀ (f : X → ℝ) (x : X), T_low f x ≤ (T *ᵥ f) x} := by
    ext T; simp [mem_dominatingStochasticMatrices_iff, isStochasticMatrix_iff, Pi.le_def]
  rw [hEq]; exact (h1.inter (isClosed_rowSum_eq 1)).inter (isClosed_le_mulVec T_low)
/-- `dominatingStochasticMatrices T_low` is compact in `Matrix X X ℝ`. -/
theorem isCompact_dominatingStochasticMatrices (T_low : (X → ℝ) → (X → ℝ)) :
    IsCompact (dominatingStochasticMatrices T_low) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ℝ)) (b := 1)).matrix
    (isClosed_dominatingStochasticMatrices T_low) fun T hT x y ↦ ?_
  have hstoch := (mem_dominatingStochasticMatrices_iff.mp hT).1
  refine ⟨hstoch.nonneg x y, ?_⟩
  calc T x y ≤ ∑ z : X, T x z :=
      Finset.single_le_sum (fun z _ ↦ hstoch.nonneg x z) (Finset.mem_univ y)
    _ = 1 := hstoch.row_sum x
/-- `dominatingStochasticMatrices T_low` is convex over `ℝ`. -/
theorem convex_dominatingStochasticMatrices (T_low : (X → ℝ) → (X → ℝ)) :
    Convex ℝ (dominatingStochasticMatrices T_low) := by
  rintro T₁ hT₁ T₂ hT₂ a b ha hb hab
  rw [mem_dominatingStochasticMatrices_iff, isStochasticMatrix_iff] at hT₁ hT₂ ⊢
  refine ⟨⟨fun x y ↦ add_nonneg (mul_nonneg ha (hT₁.1.1 x y)) (mul_nonneg hb (hT₂.1.1 x y)),
    fun x ↦ ?_⟩, fun f x ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hT₁.1.2 x, hT₂.1.2 x, mul_one, hab]
  · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc T_low f x = (a + b) * T_low f x := by rw [hab, one_mul]
      _ = a * T_low f x + b * T_low f x := add_mul a b _
      _ ≤ a * (T₁ *ᵥ f) x + b * (T₂ *ᵥ f) x :=
        add_le_add (mul_le_mul_of_nonneg_left (hT₁.2 f x) ha)
          (mul_le_mul_of_nonneg_left (hT₂.2 f x) hb)
/-- `dominatingStochasticMatrices T_low` has separately specified rows. -/
theorem hasSeparatelySpecifiedRows_dominatingStochasticMatrices (T_low : (X → ℝ) → (X → ℝ)) :
    Matrix.HasSeparatelySpecifiedRows (dominatingStochasticMatrices T_low) := by
  intro S hS; rw [mem_dominatingStochasticMatrices_iff, isStochasticMatrix_iff]
  refine ⟨⟨fun x y ↦ (hS x).1.nonneg x y, fun x ↦ (hS x).1.row_sum x⟩, fun f x ↦ (hS x).2 f x⟩
private lemma bddAbove_mulVec_of_stochastic {𝓣 : Set (Matrix X X ℝ)}
    (hstoch : ∀ T ∈ 𝓣, IsStochasticMatrix T) (f : X → ℝ) (x : X) :
    BddAbove ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝓣) := by
  refine ⟨‖f‖, ?_⟩; rintro _ ⟨T, hT, rfl⟩
  have h := Matrix.norm_mulVec_le_of_isStochasticMatrix (hstoch T hT) f
  exact (le_abs_self _).trans ((norm_le_pi_norm (T *ᵥ f) x).trans h)
private lemma bddBelow_mulVec_of_stochastic {𝓣 : Set (Matrix X X ℝ)}
    (hstoch : ∀ T ∈ 𝓣, IsStochasticMatrix T) (f : X → ℝ) (x : X) :
    BddBelow ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝓣) := by
  refine ⟨-‖f‖, ?_⟩; rintro _ ⟨T, hT, rfl⟩
  have h1 := Matrix.norm_mulVec_le_of_isStochasticMatrix (hstoch T hT) (-f)
  have h := (le_abs_self ((T *ᵥ (-f)) x)).trans ((norm_le_pi_norm (T *ᵥ (-f)) x).trans h1)
  rw [Matrix.mulVec_neg, Pi.neg_apply, norm_neg] at h; linarith
theorem conjugateOp_lowerTransitionOfSet {𝓣 : Set (Matrix X X ℝ)} (hne : 𝓣.Nonempty)
    (hstoch : ∀ T ∈ 𝓣, IsStochasticMatrix T) :
    conjugateOp (lowerTransitionOfSet 𝓣) = upperTransitionOfSet 𝓣 := by
  ext f x
  rw [conjugateOp_apply, Pi.neg_apply, lowerTransitionOfSet_apply, upperTransitionOfSet_apply]
  apply le_antisymm
  · have hne_img : ((fun S : Matrix X X ℝ ↦ (S *ᵥ (-f)) x) '' 𝓣).Nonempty :=
      hne.image (fun S : Matrix X X ℝ ↦ (S *ᵥ (-f)) x)
    refine neg_le.mp (le_csInf hne_img ?_)
    rintro _ ⟨T, hT, rfl⟩
    have hle : (T *ᵥ f) x ≤ sSup ((fun S : Matrix X X ℝ ↦ (S *ᵥ f) x) '' 𝓣) :=
      le_csSup (bddAbove_mulVec_of_stochastic hstoch f x) ⟨T, hT, rfl⟩
    have hneg : (T *ᵥ (-f)) x = -(T *ᵥ f) x := by simp [Matrix.mulVec_neg]
    dsimp only; rw [hneg]; linarith
  · have hne_img : ((fun S : Matrix X X ℝ ↦ (S *ᵥ f) x) '' 𝓣).Nonempty :=
      hne.image (fun S : Matrix X X ℝ ↦ (S *ᵥ f) x)
    have hsup : sSup ((fun S : Matrix X X ℝ ↦ (S *ᵥ f) x) '' 𝓣) ≤
        -sInf ((fun S : Matrix X X ℝ ↦ (S *ᵥ (-f)) x) '' 𝓣) := by
      refine csSup_le hne_img ?_
      rintro _ ⟨T, hT, rfl⟩
      have hle : sInf ((fun S : Matrix X X ℝ ↦ (S *ᵥ (-f)) x) '' 𝓣) ≤ (T *ᵥ (-f)) x :=
        csInf_le (bddBelow_mulVec_of_stochastic hstoch (-f) x) ⟨T, hT, rfl⟩
      have hneg : (T *ᵥ (-f)) x = -(T *ᵥ f) x := by simp [Matrix.mulVec_neg]
      rw [hneg] at hle; dsimp only; linarith
    linarith
theorem subset_dominatingStochasticMatrices_lowerTransitionOfSet {𝓣 : Set (Matrix X X ℝ)}
    (hstoch : ∀ T ∈ 𝓣, IsStochasticMatrix T) :
    𝓣 ⊆ dominatingStochasticMatrices (lowerTransitionOfSet 𝓣) :=
  fun T hT ↦
    ⟨hstoch T hT, fun f x ↦ csInf_le (bddBelow_mulVec_of_stochastic hstoch f x) ⟨T, hT, rfl⟩⟩
/-- **Converse credal duality for row-stochastic matrix sets**: if `𝓣` is a nonempty closed convex
family of row-stochastic matrices with separately specified rows, then
`dominatingStochasticMatrices (lowerTransitionOfSet 𝓣) = 𝓣`. -/
theorem dominatingStochasticMatrices_lowerTransitionOfSet {𝓣 : Set (Matrix X X ℝ)}
    (hne : 𝓣.Nonempty) (hstoch : ∀ T ∈ 𝓣, IsStochasticMatrix T) (hcl : IsClosed 𝓣)
    (hconv : Convex ℝ 𝓣) (hsep : Matrix.HasSeparatelySpecifiedRows 𝓣) :
    dominatingStochasticMatrices (lowerTransitionOfSet 𝓣) = 𝓣 := by
  apply Subset.antisymm _ (subset_dominatingStochasticMatrices_lowerTransitionOfSet hstoch)
  intro S hS; refine hsep.mem_of_forall_le_mulVec hne hcl hconv fun f x u hu ↦ ?_
  have hle_inf : u ≤ lowerTransitionOfSet 𝓣 f x := by
    rw [lowerTransitionOfSet_apply]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨T, hT, rfl⟩; exact hu T hT
  exact hle_inf.trans ((mem_dominatingStochasticMatrices_iff.mp hS).2 f x)

end TransitionCredalDefs

section TransitionDuality

variable [Nonempty X]

/-- **Simultaneous row-wise upper attainment**: for a lower transition operator `T_low` and any
gamble `f : X → ℝ`, some `T ∈ dominatingStochasticMatrices T_low` satisfies
`T *ᵥ f = conjugateOp T_low f`. -/
theorem IsLowerTransitionOp.exists_mem_dominatingStochasticMatrices_mulVec_eq_conj
    {T_low : (X → ℝ) → (X → ℝ)} (hT : IsLowerTransitionOp T_low) (f : X → ℝ) :
    ∃ T ∈ dominatingStochasticMatrices T_low, T *ᵥ f = conjugateOp T_low f := by
  have hex : ∀ x : X,
      ∃ φ ∈ dominatingExpectations (1 : X → ℝ) (fun g ↦ conjugateOp T_low g x),
        φ f = conjugateOp T_low f x := fun x ↦
    (hT.isSublinearExpectation_conjugateOp_eval x).exists_mem_dominatingExpectations_apply_eq f
  choose φ hφ_mem hφ_eq using hex
  let T : Matrix X X ℝ := Matrix.of fun x y ↦ φ x (Set.indicator ({y} : Set X) 1)
  have hmul : ∀ (g : X → ℝ) (x : X), (T *ᵥ g) x = φ x g := fun g x ↦ by
    conv_rhs => rw [← sum_smul_indicator_singleton g]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, T, Matrix.of_apply]
    exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  refine ⟨T, ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, fun g x ↦ ?_⟩, funext fun x ↦ (hmul f x).trans (hφ_eq x)⟩
  · have hind : 0 ≤ Set.indicator ({y} : Set X) (1 : X → ℝ) :=
      fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
    simpa [T] using OrderHomClass.mono (φ x) hind
  · have h1 := hmul 1 x; simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h1
    exact h1.trans (mem_dominatingExpectations_iff.mp (hφ_mem x)).1
  · rw [hmul g x]; have hlow := lowerExpectation_le_of_le (ℓ := (φ x).toLinearMap)
      (mem_dominatingExpectations_iff.mp (hφ_mem x)).2 g
    simpa [lowerExpectation_apply, conjugateOp_apply] using hlow
/-- **Simultaneous row-wise lower attainment**: for a lower transition operator `T_low` and any
gamble `f : X → ℝ`, some `T ∈ dominatingStochasticMatrices T_low` satisfies `T *ᵥ f = T_low f`. -/
theorem IsLowerTransitionOp.exists_mem_dominatingStochasticMatrices_mulVec_eq
    {T_low : (X → ℝ) → (X → ℝ)} (hT : IsLowerTransitionOp T_low) (f : X → ℝ) :
    ∃ T ∈ dominatingStochasticMatrices T_low, T *ᵥ f = T_low f := by
  obtain ⟨T, hT_mem, hTf⟩ := hT.exists_mem_dominatingStochasticMatrices_mulVec_eq_conj (-f)
  refine ⟨T, hT_mem, ?_⟩; simpa [Matrix.mulVec_neg, conjugateOp_apply] using congr_arg Neg.neg hTf
theorem IsLowerTransitionOp.nonempty_dominatingStochasticMatrices {T_low : (X → ℝ) → (X → ℝ)}
    (hT : IsLowerTransitionOp T_low) : (dominatingStochasticMatrices T_low).Nonempty :=
  let ⟨T, hT_mem, _⟩ := hT.exists_mem_dominatingStochasticMatrices_mulVec_eq 0; ⟨T, hT_mem⟩
/-- **Lower transition envelope duality**: `T_low` equals the lower transition envelope of
`dominatingStochasticMatrices T_low`. -/
theorem IsLowerTransitionOp.lowerTransitionOfSet_dominatingStochasticMatrices
    {T_low : (X → ℝ) → (X → ℝ)} (hT : IsLowerTransitionOp T_low) :
    lowerTransitionOfSet (dominatingStochasticMatrices T_low) = T_low := by
  ext f x; obtain ⟨T, hT_mem, hTf⟩ := hT.exists_mem_dominatingStochasticMatrices_mulVec_eq f
  have hleast : IsLeast ((fun S : Matrix X X ℝ ↦ (S *ᵥ f) x) '' dominatingStochasticMatrices T_low)
      (T_low f x) :=
    ⟨⟨T, hT_mem, congr_fun hTf x⟩, by rintro _ ⟨S, hS, rfl⟩; exact hS.2 f x⟩
  exact hleast.csInf_eq
/-- **Upper transition envelope duality**: `conjugateOp T_low` equals the upper transition envelope
of `dominatingStochasticMatrices T_low`. -/
theorem IsLowerTransitionOp.upperTransitionOfSet_dominatingStochasticMatrices
    {T_low : (X → ℝ) → (X → ℝ)} (hT : IsLowerTransitionOp T_low) :
    upperTransitionOfSet (dominatingStochasticMatrices T_low) = conjugateOp T_low := by
  rw [← conjugateOp_lowerTransitionOfSet hT.nonempty_dominatingStochasticMatrices
    (fun _ hS ↦ hS.1), hT.lowerTransitionOfSet_dominatingStochasticMatrices]
/-- For any nonempty set `𝓣` of row-stochastic matrices, `lowerTransitionOfSet 𝓣` is a lower
transition operator. -/
theorem isLowerTransitionOp_lowerTransitionOfSet {𝓣 : Set (Matrix X X ℝ)} (hne : 𝓣.Nonempty)
    (hstoch : ∀ T ∈ 𝓣, IsStochasticMatrix T) : IsLowerTransitionOp (lowerTransitionOfSet 𝓣) := by
  refine ⟨fun f x ↦ ?_, fun f g x ↦ ?_, fun c hc f ↦ ?_⟩
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨T, hT, rfl⟩
    exact (IsStochasticMatrix.isLowerTransitionOp_mulVec (hstoch T hT)).inf'_le f x
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨T, hT, rfl⟩; dsimp only; rw [Matrix.mulVec_add, Pi.add_apply]
    exact add_le_add (csInf_le (bddBelow_mulVec_of_stochastic hstoch f x) ⟨T, hT, rfl⟩)
      (csInf_le (bddBelow_mulVec_of_stochastic hstoch g x) ⟨T, hT, rfl⟩)
  · ext x; rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [zero_smul, Pi.zero_apply, lowerTransitionOfSet_apply]
      have himg : ((fun T : Matrix X X ℝ ↦ (T *ᵥ (0 : X → ℝ)) x) '' 𝓣) = {0} := by
        ext r; simp only [Set.mem_image, Matrix.mulVec_zero, Pi.zero_apply, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ let ⟨T₀, hT₀⟩ := hne; ⟨T₀, hT₀, hr.symm⟩⟩
      rw [himg, csInf_singleton]
    · simp only [lowerTransitionOfSet_apply, Pi.smul_apply, smul_eq_mul]
      apply le_antisymm
      · have hle : c⁻¹ * sInf ((fun T : Matrix X X ℝ ↦ (T *ᵥ (c • f)) x) '' 𝓣) ≤
            sInf ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝓣) := by
          refine le_csInf (hne.image _) ?_
          rintro _ ⟨T, hT, rfl⟩
          have hcf : sInf ((fun S : Matrix X X ℝ ↦ (S *ᵥ (c • f)) x) '' 𝓣) ≤ c * (T *ᵥ f) x := by
            simpa [Matrix.mulVec_smul] using
              csInf_le (bddBelow_mulVec_of_stochastic hstoch (c • f) x) ⟨T, hT, rfl⟩
          exact (inv_mul_le_iff₀ hc_pos).mpr hcf
        exact (inv_mul_le_iff₀ hc_pos).mp hle
      · refine le_csInf (hne.image _) ?_
        rintro _ ⟨T, hT, rfl⟩; dsimp only; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (csInf_le (bddBelow_mulVec_of_stochastic hstoch f x) ⟨T, hT, rfl⟩) hc
theorem isUpperTransitionOp_upperTransitionOfSet {𝓣 : Set (Matrix X X ℝ)} (hne : 𝓣.Nonempty)
    (hstoch : ∀ T ∈ 𝓣, IsStochasticMatrix T) : IsUpperTransitionOp (upperTransitionOfSet 𝓣) := by
  rw [← conjugateOp_lowerTransitionOfSet hne hstoch, isUpperTransitionOp_conjugateOp_iff]
  exact isLowerTransitionOp_lowerTransitionOfSet hne hstoch

end TransitionDuality

end TransitionOperators

/-! ### 4. Lower and upper rate operators, credal duality, and forward-Euler steps -/

section RateOperators

section RateDefs

variable {X : Type*}

/-- **Lower rate operator** on `X`: annihilates constant gambles, assigns nonnegative off-diagonal
rates to singleton indicators, and is superadditive and non-negatively homogeneous. -/
def IsLowerRateOp (Q_low : (X → ℝ) → (X → ℝ)) : Prop :=
  (∀ (μ : ℝ) (x : X), Q_low (μ • (1 : X → ℝ)) x = 0) ∧
    (∀ x y : X, y ≠ x → 0 ≤ Q_low (Set.indicator ({y} : Set X) 1) x) ∧
    (∀ f g : X → ℝ, Q_low f + Q_low g ≤ Q_low (f + g)) ∧ IsNonnegHomogeneous Q_low
theorem isLowerRateOp_def (Q_low : (X → ℝ) → (X → ℝ)) :
    IsLowerRateOp Q_low =
      ((∀ (μ : ℝ) (x : X), Q_low (μ • (1 : X → ℝ)) x = 0) ∧
        (∀ x y : X, y ≠ x → 0 ≤ Q_low (Set.indicator ({y} : Set X) 1) x) ∧
        (∀ f g : X → ℝ, Q_low f + Q_low g ≤ Q_low (f + g)) ∧ IsNonnegHomogeneous Q_low) :=by rfl
@[grind =] theorem isLowerRateOp_iff {Q_low : (X → ℝ) → (X → ℝ)} :
    IsLowerRateOp Q_low ↔
      (∀ (μ : ℝ) (x : X), Q_low (μ • (1 : X → ℝ)) x = 0) ∧
        (∀ x y : X, y ≠ x → 0 ≤ Q_low (Set.indicator ({y} : Set X) 1) x) ∧
        (∀ f g : X → ℝ, Q_low f + Q_low g ≤ Q_low (f + g)) ∧ IsNonnegHomogeneous Q_low :=by rfl
/-- **Upper rate operator** on `X`: annihilates constant gambles, assigns nonnegative off-diagonal
rates to singleton indicators, and is subadditive and non-negatively homogeneous. -/
def IsUpperRateOp (Q_up : (X → ℝ) → (X → ℝ)) : Prop :=
  (∀ (μ : ℝ) (x : X), Q_up (μ • (1 : X → ℝ)) x = 0) ∧
    (∀ x y : X, y ≠ x → 0 ≤ Q_up (Set.indicator ({y} : Set X) 1) x) ∧
    (∀ f g : X → ℝ, Q_up (f + g) ≤ Q_up f + Q_up g) ∧ IsNonnegHomogeneous Q_up
theorem isUpperRateOp_def (Q_up : (X → ℝ) → (X → ℝ)) :
    IsUpperRateOp Q_up =
      ((∀ (μ : ℝ) (x : X), Q_up (μ • (1 : X → ℝ)) x = 0) ∧
        (∀ x y : X, y ≠ x → 0 ≤ Q_up (Set.indicator ({y} : Set X) 1) x) ∧
        (∀ f g : X → ℝ, Q_up (f + g) ≤ Q_up f + Q_up g) ∧ IsNonnegHomogeneous Q_up) :=by rfl
@[grind =] theorem isUpperRateOp_iff {Q_up : (X → ℝ) → (X → ℝ)} :
    IsUpperRateOp Q_up ↔
      (∀ (μ : ℝ) (x : X), Q_up (μ • (1 : X → ℝ)) x = 0) ∧
        (∀ x y : X, y ≠ x → 0 ≤ Q_up (Set.indicator ({y} : Set X) 1) x) ∧
        (∀ f g : X → ℝ, Q_up (f + g) ≤ Q_up f + Q_up g) ∧ IsNonnegHomogeneous Q_up :=by rfl
theorem IsLowerRateOp.indicator_nonneg {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) {x y : X} (hyx : y ≠ x) :
    0 ≤ Q_low (Set.indicator ({y} : Set X) 1) x := hQ.2.1 x y hyx
theorem IsLowerRateOp.add_le_map_add {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) (f g : X → ℝ) : Q_low f + Q_low g ≤ Q_low (f + g) := hQ.2.2.1 f g
theorem IsLowerRateOp.isNonnegHomogeneous {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) : IsNonnegHomogeneous Q_low := hQ.2.2.2
theorem IsLowerRateOp.map_zero {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) : Q_low 0 = 0 := hQ.isNonnegHomogeneous.map_zero
theorem IsUpperRateOp.map_add_le {Q_up : (X → ℝ) → (X → ℝ)}
    (hQ : IsUpperRateOp Q_up) (f g : X → ℝ) : Q_up (f + g) ≤ Q_up f + Q_up g := hQ.2.2.1 f g
theorem IsUpperRateOp.isNonnegHomogeneous {Q_up : (X → ℝ) → (X → ℝ)}
    (hQ : IsUpperRateOp Q_up) : IsNonnegHomogeneous Q_up := hQ.2.2.2
theorem IsUpperRateOp.map_zero {Q_up : (X → ℝ) → (X → ℝ)}
    (hQ : IsUpperRateOp Q_up) : Q_up 0 = 0 := hQ.isNonnegHomogeneous.map_zero
theorem IsLowerRateOp.le_conjugateOp {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) (f : X → ℝ) : Q_low f ≤ conjugateOp Q_low f := fun x ↦ by
  have h := hQ.add_le_map_add f (-f) x; rw [add_neg_cancel, hQ.map_zero] at h
  simp only [Pi.add_apply, Pi.zero_apply, conjugateOp_apply, Pi.neg_apply] at h ⊢; linarith
/-- The conjugate `conjugateOp Q_low` of a lower rate operator is an upper rate operator. -/
theorem IsLowerRateOp.isUpperRateOp_conjugateOp {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) : IsUpperRateOp (conjugateOp Q_low) := by
  refine ⟨fun μ x ↦ ?_, fun x y hyx ↦ ?_, fun f g x ↦ ?_,
    isNonnegHomogeneous_conjugateOp_iff.mpr hQ.isNonnegHomogeneous⟩
  · simp [conjugateOp_apply, ← neg_smul, hQ.1 (-μ) x]
  · exact (hQ.indicator_nonneg hyx).trans (hQ.le_conjugateOp _ x)
  · have h := hQ.add_le_map_add (-f) (-g) x
    simp only [conjugateOp_apply, Pi.neg_apply, Pi.add_apply, neg_add] at h ⊢; linarith
theorem IsUpperRateOp.map_add_smul_one {Q_up : (X → ℝ) → (X → ℝ)}
    (hQ : IsUpperRateOp Q_up) (f : X → ℝ) (μ : ℝ) : Q_up (f + μ • (1 : X → ℝ)) = Q_up f := by
  ext x; apply le_antisymm
  · simpa [hQ.1 μ x] using hQ.map_add_le f (μ • 1) x
  · have h := hQ.map_add_le (f + μ • (1 : X → ℝ)) ((-μ) • (1 : X → ℝ)) x
    have hcancel : f + μ • (1 : X → ℝ) + (-μ) • (1 : X → ℝ) = f := by ext y; simp
    rw [hcancel, Pi.add_apply, hQ.1 (-μ) x, add_zero] at h; exact h
/-- Constant-shift invariance `Q_low (f + μ • 1) = Q_low f` of a lower rate operator. -/
theorem IsLowerRateOp.map_add_smul_one {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) (f : X → ℝ) (μ : ℝ) : Q_low (f + μ • (1 : X → ℝ)) = Q_low f := by
  have hneg : -(f + μ • (1 : X → ℝ)) = -f + (-μ) • (1 : X → ℝ) := by ext y; simp; ring
  have h := hQ.isUpperRateOp_conjugateOp.map_add_smul_one (-f) (-μ)
  have hneg_eq := congr_arg Neg.neg h
  simp only [conjugateOp_apply, ← hneg, neg_neg] at hneg_eq; exact hneg_eq
private lemma sublinear_finset_sum_le {Q_up : (X → ℝ) → (X → ℝ)} (hQ : IsUpperRateOp Q_up)
    (s : Finset X) (g : X → (X → ℝ)) (x : X) :
    Q_up (∑ y ∈ s, g y) x ≤ ∑ y ∈ s, Q_up (g y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hQ.map_zero]
  | insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy]
    have h1 : Q_up (g y + ∑ z ∈ s, g z) x ≤ Q_up (g y) x + Q_up (∑ z ∈ s, g z) x :=
      hQ.map_add_le (g y) (∑ z ∈ s, g z) x
    linarith [ih]
theorem conjugateOp_id_add_smul (M : (X → ℝ) → (X → ℝ)) (δ : ℝ) :
    conjugateOp (fun f ↦ f + δ • M f) = fun f ↦ f + δ • conjugateOp M f := by
  ext f x; simp [conjugateOp_apply]; ring

end RateDefs

section FiniteRateOps

variable {X : Type*} [Fintype X]

theorem IsUpperRateOp.exists_lipschitzWith {Q_up : (X → ℝ) → (X → ℝ)}
    (hQ : IsUpperRateOp Q_up) : ∃ L : ℝ≥0, LipschitzWith L Q_up := by
  let e : X → (X → ℝ) := fun y ↦ Set.indicator ({y} : Set X) 1
  let Lr : ℝ := ∑ x : X, ∑ y : X, (|Q_up (e y) x| + |Q_up (-e y) x|)
  have hLr_nonneg : 0 ≤ Lr := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hbound : ∀ (h : X → ℝ) (x : X), Q_up h x ≤ Lr * ‖h‖ := fun h x ↦ by
    have hsmul : ∀ y : X, Q_up (h y • e y) x ≤ ‖h‖ * (|Q_up (e y) x| + |Q_up (-e y) x|) :=
      fun y ↦ by
        have hy_abs : |h y| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h y
        have hpos_sum : 0 ≤ |Q_up (e y) x| + |Q_up (-e y) x| :=
          add_nonneg (abs_nonneg _) (abs_nonneg _)
        rcases le_or_gt 0 (h y) with hy | hy
        · rw [hQ.isNonnegHomogeneous.apply hy (e y) x]
          have h2 : Q_up (e y) x ≤ |Q_up (e y) x| + |Q_up (-e y) x| :=
            (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
          exact (mul_le_mul_of_nonneg_left h2 hy).trans
            (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hy_abs) hpos_sum)
        · have hneg : 0 ≤ -h y := neg_nonneg.mpr hy.le
          rw [show h y • e y = (-h y) • (-e y) by rw [smul_neg, neg_smul, neg_neg],
            hQ.isNonnegHomogeneous.apply hneg (-e y) x]
          have h2 : Q_up (-e y) x ≤ |Q_up (e y) x| + |Q_up (-e y) x| :=
            (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
          exact (mul_le_mul_of_nonneg_left h2 hneg).trans
            (mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hy_abs) hpos_sum)
    have hrow : ∑ y : X, (|Q_up (e y) x| + |Q_up (-e y) x|) ≤ Lr :=
      Finset.single_le_sum (f := fun x' ↦ ∑ y : X, (|Q_up (e y) x'| + |Q_up (-e y) x'|))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ x)
    calc Q_up h x = Q_up (∑ y : X, h y • e y) x := by rw [sum_smul_indicator_singleton h]
      _ ≤ ∑ y : X, Q_up (h y • e y) x := sublinear_finset_sum_le hQ Finset.univ _ x
      _ ≤ ∑ y : X, ‖h‖ * (|Q_up (e y) x| + |Q_up (-e y) x|) := Finset.sum_le_sum fun y _ ↦ hsmul y
      _ = ‖h‖ * ∑ y : X, (|Q_up (e y) x| + |Q_up (-e y) x|) := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖h‖ * Lr := mul_le_mul_of_nonneg_left hrow (norm_nonneg h)
      _ = Lr * ‖h‖ := mul_comm _ _
  refine ⟨⟨Lr, hLr_nonneg⟩, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hLr_nonneg (norm_nonneg (f - g)))).mpr fun x ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hfg : Q_up f x ≤ Q_up g x + Q_up (f - g) x := by
    simpa [sub_add_cancel] using hQ.map_add_le g (f - g) x
  have hgf : Q_up g x ≤ Q_up f x + Q_up (g - f) x := by
    simpa [sub_add_cancel] using hQ.map_add_le f (g - f) x
  have hrev : Lr * ‖g - f‖ = Lr * ‖f - g‖ := by rw [norm_sub_rev]
  exact ⟨by linarith [hbound (g - f) x], by linarith [hbound (f - g) x]⟩
/-- Every lower rate operator is globally Lipschitz in the supremum norm on `X → ℝ`. -/
theorem IsLowerRateOp.exists_lipschitzWith {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) : ∃ L : ℝ≥0, LipschitzWith L Q_low := by
  obtain ⟨L, hL⟩ := hQ.isUpperRateOp_conjugateOp.exists_lipschitzWith
  refine ⟨L, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  have hd := hL.dist_le_mul (-f) (-g); rw [dist_eq_norm, dist_eq_norm] at hd ⊢
  have h1 : ‖conjugateOp Q_low (-f) - conjugateOp Q_low (-g)‖ = ‖Q_low f - Q_low g‖ := by
    rw [show conjugateOp Q_low (-f) - conjugateOp Q_low (-g) = -(Q_low f - Q_low g) by
      ext x; simp [conjugateOp_apply]; ring, norm_neg]
  have h2 : ‖-f - -g‖ = ‖f - g‖ := by
    rw [show -f - -g = -(f - g) by ext x; simp; ring, norm_neg]
  rwa [h1, h2] at hd
theorem IsUpperRateOp.isUnitSphereBounded {Q_up : (X → ℝ) → (X → ℝ)}
    (hQ : IsUpperRateOp Q_up) : IsUnitSphereBounded Q_up := by
  obtain ⟨L, hL⟩ := hQ.exists_lipschitzWith
  exact IsUnitSphereBounded.of_lipschitzWith hQ.map_zero hL
/-- Every lower rate operator is unit-sphere bounded. -/
theorem IsLowerRateOp.isUnitSphereBounded {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) : IsUnitSphereBounded Q_low := by
  have h := hQ.isUpperRateOp_conjugateOp.isUnitSphereBounded
  simpa only [isUnitSphereBounded_iff, image_norm_conjugateOp_unitSphere] using h
/-- **Dominating set of Markov generators**
`{Q : Matrix X X ℝ | Q.IsMarkovGenerator ∧ ∀ f, Q_low f ≤ Q *ᵥ f}` of `Q_low`. -/
def dominatingRateMatrices (Q_low : (X → ℝ) → (X → ℝ)) : Set (Matrix X X ℝ) :=
  {Q : Matrix X X ℝ | Q.IsMarkovGenerator ∧ ∀ f : X → ℝ, Q_low f ≤ Q *ᵥ f}
theorem dominatingRateMatrices_def (Q_low : (X → ℝ) → (X → ℝ)) :
    dominatingRateMatrices Q_low =
      {Q : Matrix X X ℝ | Q.IsMarkovGenerator ∧ ∀ f : X → ℝ, Q_low f ≤ Q *ᵥ f} :=by rfl
@[grind =] theorem mem_dominatingRateMatrices_iff {Q_low : (X → ℝ) → (X → ℝ)}
    {Q : Matrix X X ℝ} :
    Q ∈ dominatingRateMatrices Q_low ↔
      Q.IsMarkovGenerator ∧ ∀ f : X → ℝ, Q_low f ≤ Q *ᵥ f :=by rfl
/-- **Lower rate operator of a generator set**
`(lowerRateOfSet 𝓠 f)(x) := inf_{Q ∈ 𝓠} (Q *ᵥ f) x`. -/
noncomputable def lowerRateOfSet (𝓠 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) : ℝ :=
  sInf ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x) '' 𝓠)
theorem lowerRateOfSet_def (𝓠 : Set (Matrix X X ℝ)) :
    lowerRateOfSet 𝓠 = fun f x ↦ sInf ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x) '' 𝓠) :=by rfl
@[simp, grind =] theorem lowerRateOfSet_apply (𝓠 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) :
    lowerRateOfSet 𝓠 f x = sInf ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x) '' 𝓠) :=by rfl
/-- **Upper rate operator of a generator set**
`(upperRateOfSet 𝓠 f)(x) := sup_{Q ∈ 𝓠} (Q *ᵥ f) x`. -/
noncomputable def upperRateOfSet (𝓠 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) : ℝ :=
  sSup ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x) '' 𝓠)
theorem upperRateOfSet_def (𝓠 : Set (Matrix X X ℝ)) :
    upperRateOfSet 𝓠 = fun f x ↦ sSup ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x) '' 𝓠) :=by rfl
@[simp, grind =] theorem upperRateOfSet_apply (𝓠 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) :
    upperRateOfSet 𝓠 f x = sSup ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x) '' 𝓠) :=by rfl
/-- **Simultaneous row-wise upper rate attainment**: for a lower rate operator `Q_low` and any
gamble `f₀ : X → ℝ`, some `Q ∈ dominatingRateMatrices Q_low` satisfies
`Q *ᵥ f₀ = conjugateOp Q_low f₀`. -/
theorem IsLowerRateOp.exists_mem_dominatingRateMatrices_mulVec_eq_conjugateOp
    {Q_low : (X → ℝ) → (X → ℝ)} (hQ : IsLowerRateOp Q_low) (f₀ : X → ℝ) :
    ∃ Q ∈ dominatingRateMatrices Q_low, Q *ᵥ f₀ = conjugateOp Q_low f₀ := by
  let Q_up := conjugateOp Q_low; have hQ_up : IsUpperRateOp Q_up := hQ.isUpperRateOp_conjugateOp
  have hmul_le : ∀ (x : X) (c : ℝ) (g : X → ℝ), c * Q_up g x ≤ Q_up (c • g) x := fun x c g ↦ by
    rcases le_or_gt 0 c with hc | hc
    · exact (hQ_up.isNonnegHomogeneous.apply hc g x).symm.le
    · have hneg : 0 ≤ -c := neg_nonneg.mpr hc.le
      rw [show c • g = (-c) • (-g) by rw [smul_neg, neg_smul, neg_neg],
        hQ_up.isNonnegHomogeneous.apply hneg (-g) x]
      have h0 : 0 ≤ Q_up g x + Q_up (-g) x := by
        simpa [add_neg_cancel, hQ_up.map_zero] using hQ_up.map_add_le g (-g) x
      nlinarith
  have hex : ∀ x : X, ∃ ℓ : (X → ℝ) →ₗ[ℝ] ℝ, (∀ g : X → ℝ, ℓ g ≤ Q_up g x) ∧ ℓ f₀ = Q_up f₀ x := by
    intro x; have hspan : ∀ c : ℝ, c • f₀ = 0 → (RingHom.id ℝ) c • Q_up f₀ x = 0 := fun c hc ↦ by
      have h1 : c * Q_up f₀ x ≤ 0 :=
        (hmul_le x c f₀).trans_eq (by rw [hc, hQ_up.map_zero, Pi.zero_apply])
      have h2 : (-c) * Q_up f₀ x ≤ 0 := (hmul_le x (-c) f₀).trans_eq
        (by rw [neg_smul, hc, neg_zero, hQ_up.map_zero, Pi.zero_apply])
      simp only [RingHom.id_apply, smul_eq_mul]; linarith
    let p : (X → ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' f₀ (Q_up f₀ x) hspan
    have hp_le : ∀ z : p.domain, p z ≤ Q_up z x := by
      rintro ⟨z, hz⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hpz : p ⟨c • f₀, hz⟩ = c * Q_up f₀ x := by
        simpa [p] using LinearPMap.mkSpanSingleton'_apply f₀ (Q_up f₀ x) hspan c hz
      rw [hpz]; exact hmul_le x c f₀
    obtain ⟨ℓ, hℓ_ext, hℓ_le⟩ := exists_extension_of_le_sublinear p (fun g ↦ Q_up g x)
      (fun _ hc g ↦ hQ_up.isNonnegHomogeneous.apply hc.le g x)
      (fun g₁ g₂ ↦ hQ_up.map_add_le g₁ g₂ x) hp_le
    have hf₀_mem : f₀ ∈ p.domain := Submodule.mem_span_singleton_self f₀
    refine ⟨ℓ, hℓ_le, ?_⟩; rw [hℓ_ext ⟨f₀, hf₀_mem⟩]
    exact LinearPMap.mkSpanSingleton'_apply_self f₀ (Q_up f₀ x) hspan hf₀_mem
  choose ℓ hℓ_le hℓ_eq using hex
  let Q : Matrix X X ℝ := Matrix.of fun x y ↦ ℓ x (Set.indicator ({y} : Set X) 1)
  have hmul : ∀ (g : X → ℝ) (x : X), (Q *ᵥ g) x = ℓ x g := fun g x ↦ by
    conv_rhs => rw [← sum_smul_indicator_singleton g]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Q, Matrix.of_apply]
    exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  have hlow_le : ∀ (g : X → ℝ) (x : X), Q_low g x ≤ ℓ x g := fun g x ↦ by
    have hneg := hℓ_le x (-g); rw [map_neg] at hneg
    simp only [Q_up, conjugateOp_apply, Pi.neg_apply, neg_neg] at hneg; linarith
  refine ⟨Q, mem_dominatingRateMatrices_iff.mpr
    ⟨Matrix.isMarkovGenerator_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun x y hxy ↦ ?_,
      fun x ↦ ?_⟩, fun g x ↦ (hlow_le g x).trans_eq (hmul g x).symm⟩,
    funext fun x ↦ (hmul f₀ x).trans (hℓ_eq x)⟩
  · exact (hQ.indicator_nonneg hxy.symm).trans (hlow_le _ x)
  · have h1 := hmul (1 : X → ℝ) x
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h1
    rw [h1]; apply le_antisymm
    · exact (hℓ_le x (1 : X → ℝ)).trans_eq (by simpa [one_smul] using hQ_up.1 1 x)
    · have h0 : 0 ≤ Q_low (1 : X → ℝ) x := by simpa [one_smul] using (hQ.1 1 x).symm.le
      exact h0.trans (hlow_le (1 : X → ℝ) x)
/-- **Simultaneous row-wise lower rate attainment**: for a lower rate operator `Q_low` and any
gamble `f₀ : X → ℝ`, some `Q ∈ dominatingRateMatrices Q_low` satisfies `Q *ᵥ f₀ = Q_low f₀`. -/
theorem IsLowerRateOp.exists_mem_dominatingRateMatrices_mulVec_eq
    {Q_low : (X → ℝ) → (X → ℝ)} (hQ : IsLowerRateOp Q_low) (f₀ : X → ℝ) :
    ∃ Q ∈ dominatingRateMatrices Q_low, Q *ᵥ f₀ = Q_low f₀ := by
  obtain ⟨Q, hQ_mem, hQf⟩ := hQ.exists_mem_dominatingRateMatrices_mulVec_eq_conjugateOp (-f₀)
  refine ⟨Q, hQ_mem, ?_⟩; simpa [Matrix.mulVec_neg, conjugateOp_apply] using congr_arg Neg.neg hQf
theorem IsLowerRateOp.nonempty_dominatingRateMatrices {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) : (dominatingRateMatrices Q_low).Nonempty :=
  let ⟨Q, hQ_mem, _⟩ := hQ.exists_mem_dominatingRateMatrices_mulVec_eq 0; ⟨Q, hQ_mem⟩
theorem isClosed_dominatingRateMatrices (Q_low : (X → ℝ) → (X → ℝ)) :
    IsClosed (dominatingRateMatrices Q_low) := by
  have h1 : IsClosed {Q : Matrix X X ℝ | Q.IsMetzler} := by
    have hEq : {Q : Matrix X X ℝ | Q.IsMetzler} =
        ⋂ (x : X) (y : X) (_ : x ≠ y), (fun Q : Matrix X X ℝ ↦ Q x y) ⁻¹' Set.Ici 0 := by
      ext Q; simp [Matrix.isMetzler_iff]
    rw [hEq]; exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_Ici.preimage (continuous_apply_apply (ι := X) x y)
  have hEq : dominatingRateMatrices Q_low =
      ({Q | Q.IsMetzler} ∩ {Q | ∀ x : X, ∑ y : X, Q x y = 0}) ∩
        {Q | ∀ (f : X → ℝ) (x : X), Q_low f x ≤ (Q *ᵥ f) x} := by
    ext Q; simp [mem_dominatingRateMatrices_iff, Matrix.isMarkovGenerator_iff, Pi.le_def]
  rw [hEq]; exact (h1.inter (isClosed_rowSum_eq 0)).inter (isClosed_le_mulVec Q_low)
/-- For any lower rate operator `Q_low`, `dominatingRateMatrices Q_low` is compact. -/
theorem IsLowerRateOp.isCompact_dominatingRateMatrices {Q_low : (X → ℝ) → (X → ℝ)}
    (_hQ : IsLowerRateOp Q_low) : IsCompact (dominatingRateMatrices Q_low) := by
  let e : X → (X → ℝ) := fun y ↦ Set.indicator ({y} : Set X) 1
  let B : ℝ := ∑ x : X, ∑ y : X, (|Q_low (e y) x| + |conjugateOp Q_low (e y) x|)
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := -B) (b := B)).matrix
    (isClosed_dominatingRateMatrices Q_low) fun Q hQ_mem x y ↦ ?_
  have hlow : Q_low (e y) x ≤ Q x y := by
    simpa [e, mulVec_indicator_singleton] using hQ_mem.2 (e y) x
  have hup : Q x y ≤ conjugateOp Q_low (e y) x := by
    have hneg := hQ_mem.2 (-e y) x
    rw [Matrix.mulVec_neg, Pi.neg_apply, mulVec_indicator_singleton] at hneg
    simp only [conjugateOp_apply, Pi.neg_apply]; linarith
  have hterm : |Q_low (e y) x| + |conjugateOp Q_low (e y) x| ≤ B := by
    have h1 : |Q_low (e y) x| + |conjugateOp Q_low (e y) x| ≤
        ∑ z : X, (|Q_low (e z) x| + |conjugateOp Q_low (e z) x|) :=
      Finset.single_le_sum (f := fun z ↦ |Q_low (e z) x| + |conjugateOp Q_low (e z) x|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ y)
    exact h1.trans <| Finset.single_le_sum
      (f := fun x' ↦ ∑ z : X, (|Q_low (e z) x'| + |conjugateOp Q_low (e z) x'|))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ x)
  refine ⟨?_, ?_⟩
  · have ha : -|Q_low (e y) x| ≤ Q_low (e y) x := neg_abs_le _
    linarith [abs_nonneg (conjugateOp Q_low (e y) x)]
  · have hb : conjugateOp Q_low (e y) x ≤ |conjugateOp Q_low (e y) x| := le_abs_self _
    linarith [abs_nonneg (Q_low (e y) x)]
/-- `dominatingRateMatrices Q_low` is convex over `ℝ`. -/
theorem convex_dominatingRateMatrices (Q_low : (X → ℝ) → (X → ℝ)) :
    Convex ℝ (dominatingRateMatrices Q_low) := by
  rintro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab; rw [mem_dominatingRateMatrices_iff] at hQ₁ hQ₂ ⊢
  refine ⟨(hQ₁.1.smul ha).add (hQ₂.1.smul hb), fun f x ↦ ?_⟩
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc Q_low f x = (a + b) * Q_low f x := by rw [hab, one_mul]
    _ = a * Q_low f x + b * Q_low f x := add_mul a b _
    _ ≤ a * (Q₁ *ᵥ f) x + b * (Q₂ *ᵥ f) x :=
      add_le_add (mul_le_mul_of_nonneg_left (hQ₁.2 f x) ha)
        (mul_le_mul_of_nonneg_left (hQ₂.2 f x) hb)
/-- `dominatingRateMatrices Q_low` has separately specified rows. -/
theorem hasSeparatelySpecifiedRows_dominatingRateMatrices (Q_low : (X → ℝ) → (X → ℝ)) :
    Matrix.HasSeparatelySpecifiedRows (dominatingRateMatrices Q_low) := by
  intro S hS
  rw [mem_dominatingRateMatrices_iff, Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨⟨fun x y hxy ↦ (hS x).1.offDiag hxy, fun x ↦ (hS x).1.row_sum x⟩,
    fun f x ↦ (hS x).2 f x⟩
open scoped Matrix.Norms.Operator in
private lemma bddAbove_mulVec_of_isBounded {𝓠 : Set (Matrix X X ℝ)}
    (hbdd : Bornology.IsBounded 𝓠) (f : X → ℝ) (x : X) :
    BddAbove ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x) '' 𝓠) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Matrix X X ℝ) |>.mp hbdd
  refine ⟨max R 0 * ‖f‖, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩
  have hQnorm : ‖Q‖ ≤ max R 0 := by
    have h1 : ‖Q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hQ
    exact h1.trans (le_max_left R 0)
  calc (Q *ᵥ f) x ≤ |(Q *ᵥ f) x| := le_abs_self _
    _ ≤ ‖Q *ᵥ f‖ := norm_le_pi_norm (Q *ᵥ f) x
    _ ≤ ‖Q‖ * ‖f‖ := Matrix.linfty_opNorm_mulVec Q f
    _ ≤ max R 0 * ‖f‖ := mul_le_mul_of_nonneg_right hQnorm (norm_nonneg f)
open scoped Matrix.Norms.Operator in
private lemma bddBelow_mulVec_of_isBounded {𝓠 : Set (Matrix X X ℝ)}
    (hbdd : Bornology.IsBounded 𝓠) (f : X → ℝ) (x : X) :
    BddBelow ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x) '' 𝓠) := by
  obtain ⟨B, hB⟩ := bddAbove_mulVec_of_isBounded hbdd (-f) x
  refine ⟨-B, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩
  have h : (Q *ᵥ (-f)) x ≤ B := hB ⟨Q, hQ, rfl⟩
  rw [Matrix.mulVec_neg, Pi.neg_apply] at h; linarith
open scoped Matrix.Norms.Operator in
theorem conjugateOp_lowerRateOfSet {𝓠 : Set (Matrix X X ℝ)} (hne : 𝓠.Nonempty)
    (hbdd : Bornology.IsBounded 𝓠) :
    conjugateOp (lowerRateOfSet 𝓠) = upperRateOfSet 𝓠 := by
  ext f x; rw [conjugateOp_apply, Pi.neg_apply, lowerRateOfSet_apply, upperRateOfSet_apply]
  apply le_antisymm
  · have hne_img : ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ (-f)) x) '' 𝓠).Nonempty :=
      hne.image (fun Q : Matrix X X ℝ ↦ (Q *ᵥ (-f)) x)
    refine neg_le.mp (le_csInf hne_img ?_)
    rintro _ ⟨Q, hQ, rfl⟩
    have hle := le_csSup (bddAbove_mulVec_of_isBounded hbdd f x) ⟨Q, hQ, rfl⟩
    have hneg : (Q *ᵥ (-f)) x = -(Q *ᵥ f) x := by simp [Matrix.mulVec_neg]
    dsimp only; rw [hneg]; linarith
  · have hne_img : ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x) '' 𝓠).Nonempty :=
      hne.image (fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x)
    have hsup : sSup ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x) '' 𝓠) ≤
        -sInf ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ (-f)) x) '' 𝓠) := by
      refine csSup_le hne_img ?_
      rintro _ ⟨Q, hQ, rfl⟩
      have hle : sInf ((fun R : Matrix X X ℝ ↦ (R *ᵥ (-f)) x) '' 𝓠) ≤ (Q *ᵥ (-f)) x :=
        csInf_le (bddBelow_mulVec_of_isBounded hbdd (-f) x) ⟨Q, hQ, rfl⟩
      have hneg : (Q *ᵥ (-f)) x = -(Q *ᵥ f) x := by simp [Matrix.mulVec_neg]
      rw [hneg] at hle; dsimp only; linarith
    linarith
/-- **Lower rate envelope duality**: `Q_low` equals the lower rate envelope of
`dominatingRateMatrices Q_low`. -/
theorem IsLowerRateOp.lowerRateOfSet_dominatingRateMatrices {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) : lowerRateOfSet (dominatingRateMatrices Q_low) = Q_low := by
  ext f x; obtain ⟨Q, hQ_mem, hQf⟩ := hQ.exists_mem_dominatingRateMatrices_mulVec_eq f
  have hleast : IsLeast ((fun R : Matrix X X ℝ ↦ (R *ᵥ f) x) '' dominatingRateMatrices Q_low)
      (Q_low f x) :=
    ⟨⟨Q, hQ_mem, congr_fun hQf x⟩, by rintro _ ⟨R, hR, rfl⟩; exact hR.2 f x⟩
  exact hleast.csInf_eq
/-- **Upper rate envelope duality**: `conjugateOp Q_low` equals the upper rate envelope of
`dominatingRateMatrices Q_low`. -/
theorem IsLowerRateOp.upperRateOfSet_dominatingRateMatrices {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) :
    upperRateOfSet (dominatingRateMatrices Q_low) = conjugateOp Q_low := by
  open scoped Matrix.Norms.Operator in
  rw [← conjugateOp_lowerRateOfSet hQ.nonempty_dominatingRateMatrices
    hQ.isCompact_dominatingRateMatrices.isBounded, hQ.lowerRateOfSet_dominatingRateMatrices]
open scoped Matrix.Norms.Operator in
/-- For any nonempty bounded set `𝓠` of Markov generators, `lowerRateOfSet 𝓠` is a lower rate
operator. -/
theorem isLowerRateOp_lowerRateOfSet {𝓠 : Set (Matrix X X ℝ)} (hne : 𝓠.Nonempty)
    (hbdd : Bornology.IsBounded 𝓠) (hgen : ∀ Q ∈ 𝓠, Q.IsMarkovGenerator) :
    IsLowerRateOp (lowerRateOfSet 𝓠) := by
  refine ⟨fun μ x ↦ ?_, fun x y hyx ↦ ?_, fun f g x ↦ ?_, fun c hc f ↦ ?_⟩
  · have hconst : ∀ Q ∈ 𝓠, (Q *ᵥ (μ • (1 : X → ℝ))) x = 0 := fun Q hQ ↦ by
      have heq : μ • (1 : X → ℝ) = fun _ ↦ μ := by ext; simp
      rw [heq]; exact congr_fun ((hgen Q hQ).mulVec_const μ) x
    have himg : ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ (μ • (1 : X → ℝ))) x) '' 𝓠) = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨Q, hQ, hr⟩ ↦ by rw [← hr, hconst Q hQ],
        fun hr ↦ let ⟨Q₀, hQ₀⟩ := hne; ⟨Q₀, hQ₀, hr ▸ hconst Q₀ hQ₀⟩⟩
    rw [lowerRateOfSet_apply, himg, csInf_singleton]
  · rw [lowerRateOfSet_apply]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩; dsimp only; rw [mulVec_indicator_singleton]
    exact (hgen Q hQ).offDiag hyx.symm
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩; dsimp only; rw [Matrix.mulVec_add, Pi.add_apply]
    exact add_le_add (csInf_le (bddBelow_mulVec_of_isBounded hbdd f x) ⟨Q, hQ, rfl⟩)
      (csInf_le (bddBelow_mulVec_of_isBounded hbdd g x) ⟨Q, hQ, rfl⟩)
  · ext x; rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [zero_smul, Pi.zero_apply, lowerRateOfSet_apply]
      have himg : ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ (0 : X → ℝ)) x) '' 𝓠) = {0} := by
        ext r; simp only [Set.mem_image, Matrix.mulVec_zero, Pi.zero_apply, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ let ⟨Q₀, hQ₀⟩ := hne; ⟨Q₀, hQ₀, hr.symm⟩⟩
      rw [himg, csInf_singleton]
    · simp only [lowerRateOfSet_apply, Pi.smul_apply, smul_eq_mul]
      apply le_antisymm
      · have hle : c⁻¹ * sInf ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ (c • f)) x) '' 𝓠) ≤
            sInf ((fun Q : Matrix X X ℝ ↦ (Q *ᵥ f) x) '' 𝓠) := by
          refine le_csInf (hne.image _) ?_
          rintro _ ⟨Q, hQ, rfl⟩
          have hcf : sInf ((fun R : Matrix X X ℝ ↦ (R *ᵥ (c • f)) x) '' 𝓠) ≤ c * (Q *ᵥ f) x := by
            simpa [Matrix.mulVec_smul] using
              csInf_le (bddBelow_mulVec_of_isBounded hbdd (c • f) x) ⟨Q, hQ, rfl⟩
          exact (inv_mul_le_iff₀ hc_pos).mpr hcf
        exact (inv_mul_le_iff₀ hc_pos).mp hle
      · refine le_csInf (hne.image _) ?_
        rintro _ ⟨Q, hQ, rfl⟩; dsimp only; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (csInf_le (bddBelow_mulVec_of_isBounded hbdd f x) ⟨Q, hQ, rfl⟩) hc
/-- For any nonempty compact set `𝓠` of Markov generators, `lowerRateOfSet 𝓠` is a lower rate
operator. -/
theorem isLowerRateOp_lowerRateOfSet_of_isCompact {𝓠 : Set (Matrix X X ℝ)} (hne : 𝓠.Nonempty)
    (hcomp : IsCompact 𝓠) (hgen : ∀ Q ∈ 𝓠, Q.IsMarkovGenerator) :
    IsLowerRateOp (lowerRateOfSet 𝓠) := by
  open scoped Matrix.Norms.Operator in exact isLowerRateOp_lowerRateOfSet hne hcomp.isBounded hgen
/-- **Converse credal duality for Markov generator sets**: if `𝓠` is a nonempty compact convex
family of Markov generators with separately specified rows, then
`dominatingRateMatrices (lowerRateOfSet 𝓠) = 𝓠`. -/
theorem dominatingRateMatrices_lowerRateOfSet {𝓠 : Set (Matrix X X ℝ)}
    (hne : 𝓠.Nonempty) (hcomp : IsCompact 𝓠) (hconv : Convex ℝ 𝓠)
    (hgen : ∀ Q ∈ 𝓠, Q.IsMarkovGenerator) (hsep : Matrix.HasSeparatelySpecifiedRows 𝓠) :
    dominatingRateMatrices (lowerRateOfSet 𝓠) = 𝓠 := by
  have hsub : 𝓠 ⊆ dominatingRateMatrices (lowerRateOfSet 𝓠) := fun Q hQ ↦
    mem_dominatingRateMatrices_iff.mpr ⟨hgen Q hQ, fun f x ↦ by
      open scoped Matrix.Norms.Operator in
      exact csInf_le (bddBelow_mulVec_of_isBounded hcomp.isBounded f x) ⟨Q, hQ, rfl⟩⟩
  apply Subset.antisymm _ hsub; intro S hS
  refine hsep.mem_of_forall_le_mulVec hne hcomp.isClosed hconv fun f x u hu ↦ ?_
  have hle_inf : u ≤ lowerRateOfSet 𝓠 f x := by
    rw [lowerRateOfSet_apply]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩; exact hu Q hQ
  exact hle_inf.trans ((mem_dominatingRateMatrices_iff.mp hS).2 f x)
/-- Every dominating rate matrix `Q ∈ dominatingRateMatrices Q_low` of a lower rate operator has
departure rate `-Q x x ≤ inducedOpNorm Q_low` at every state `x : X`. -/
theorem IsLowerRateOp.neg_diag_le_inducedOpNorm {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) {Q : Matrix X X ℝ} (hQ_mem : Q ∈ dominatingRateMatrices Q_low)
    (x : X) : -Q x x ≤ inducedOpNorm Q_low := by
  classical
  let g : X → ℝ := -Set.indicator ({x}ᶜ : Set X) (1 : X → ℝ)
  have hg_norm : ‖g‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y ↦ by
    simp only [g, Pi.neg_apply, Set.indicator_apply, Pi.one_apply, Real.norm_eq_abs, abs_neg]
    split_ifs <;> norm_num
  have hQg : (Q *ᵥ g) x = Q x x := by
    have hsum : Q x x + ∑ y ∈ Finset.univ.erase x, Q x y = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ x)]; exact hQ_mem.1.row_sum x
    have hmul : (Q *ᵥ g) x = -∑ y ∈ Finset.univ.erase x, Q x y := by
      simp only [Matrix.mulVec, dotProduct, g, Pi.neg_apply, Set.indicator_apply, mem_compl_iff,
        mem_singleton_iff, Pi.one_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [not_true_eq_false, ↓reduceIte, neg_zero, mul_zero, zero_add,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y hy ↦ ?_; simp [Finset.ne_of_mem_erase hy]
    linarith
  have hlow : Q_low g x ≤ Q x x := hQg ▸ hQ_mem.2 g x
  calc -Q x x ≤ -Q_low g x := neg_le_neg hlow
    _ ≤ |Q_low g x| := neg_le_abs _
    _ ≤ ‖Q_low g‖ := norm_le_pi_norm (Q_low g) x
    _ ≤ inducedOpNorm Q_low * ‖g‖ :=
      norm_apply_le_inducedOpNorm_mul hQ.isNonnegHomogeneous hQ.isUnitSphereBounded g
    _ ≤ inducedOpNorm Q_low * 1 := mul_le_mul_of_nonneg_left hg_norm (inducedOpNorm_nonneg Q_low)
    _ = inducedOpNorm Q_low := mul_one _

section ForwardEulerStep

variable [Nonempty X]

/-- **Forward-Euler lower transition operator step**: if `Q_low` is a lower rate operator, `0 ≤ δ`,
and `δ * (-Q x x) ≤ 1` for all `Q ∈ dominatingRateMatrices Q_low` and `x : X`, then
`f ↦ f + δ • Q_low f` is a lower transition operator. -/
theorem isLowerTransitionOp_id_add_smul {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ Q ∈ dominatingRateMatrices Q_low, ∀ x : X, δ * (-Q x x) ≤ 1) :
    IsLowerTransitionOp (fun f ↦ f + δ • Q_low f) := by
  classical
  refine ⟨fun f x ↦ ?_, fun f g y ↦ ?_, isNonnegHomogeneous_id.add (hQ.isNonnegHomogeneous.smul hδ)⟩
  · obtain ⟨Q, hQ_mem, hQf⟩ := hQ.exists_mem_dominatingRateMatrices_mulVec_eq f
    have hstoch : IsStochasticMatrix (1 + δ • Q) := by
      rw [isStochasticMatrix_iff]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij
          simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
          linarith [hstep Q hQ_mem i]
        · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.smul_apply,
            smul_eq_mul]; exact mul_nonneg hδ (hQ_mem.1.offDiag hij)
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hQ_mem.1.row_sum i, mul_zero, add_zero]; simp [Matrix.one_apply]
    have hmul : ((1 + δ • Q) *ᵥ f) x = f x + δ * Q_low f x := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hQf, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
    simpa [hmul] using (IsStochasticMatrix.isLowerTransitionOp_mulVec hstoch).inf'_le f x
  · have h := hQ.add_le_map_add f g y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    nlinarith
/-- **Forward-Euler upper transition operator step**: under the forward-Euler step bound,
`f ↦ f + δ • conjugateOp Q_low f` is the conjugate upper transition operator of
`f ↦ f + δ • Q_low f`. -/
theorem isUpperTransitionOp_id_add_smul_conjugateOp {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ Q ∈ dominatingRateMatrices Q_low, ∀ x : X, δ * (-Q x x) ≤ 1) :
    IsUpperTransitionOp (fun f ↦ f + δ • conjugateOp Q_low f) := by
  rw [← conjugateOp_id_add_smul, isUpperTransitionOp_conjugateOp_iff]
  exact isLowerTransitionOp_id_add_smul hQ hδ hstep
/-- **Norm-controlled forward-Euler lower transition step**: if `0 ≤ δ` and
`δ * inducedOpNorm Q_low ≤ 1`, then `f ↦ f + δ • Q_low f` is a lower transition operator. -/
theorem isLowerTransitionOp_id_add_smul_of_mul_inducedOpNorm_le_one {Q_low : (X → ℝ) → (X → ℝ)}
    (hQ : IsLowerRateOp Q_low) {δ : ℝ} (hδ : 0 ≤ δ)
    (hnorm : δ * inducedOpNorm Q_low ≤ 1) :
    IsLowerTransitionOp (fun f ↦ f + δ • Q_low f) :=
  isLowerTransitionOp_id_add_smul hQ hδ fun _ hQ_mem x ↦
    (mul_le_mul_of_nonneg_left (hQ.neg_diag_le_inducedOpNorm hQ_mem x) hδ).trans hnorm
/-- **Norm-controlled forward-Euler upper transition step**: if `0 ≤ δ` and
`δ * inducedOpNorm Q_low ≤ 1`, then `f ↦ f + δ • conjugateOp Q_low f` is an upper transition
operator. -/
theorem isUpperTransitionOp_id_add_smul_conjugateOp_of_mul_inducedOpNorm_le_one
    {Q_low : (X → ℝ) → (X → ℝ)} (hQ : IsLowerRateOp Q_low) {δ : ℝ} (hδ : 0 ≤ δ)
    (hnorm : δ * inducedOpNorm Q_low ≤ 1) :
    IsUpperTransitionOp (fun f ↦ f + δ • conjugateOp Q_low f) := by
  rw [← conjugateOp_id_add_smul, isUpperTransitionOp_conjugateOp_iff]
  exact isLowerTransitionOp_id_add_smul_of_mul_inducedOpNorm_le_one hQ hδ hnorm

end ForwardEulerStep

end FiniteRateOps

end RateOperators

/-! ### 5. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section FinTwoWitnesses

/-- Two-state conservative rate matrix on `Fin 2` with departure rate `r i` from state `i`. -/
def twoStateRateMatrix (r : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then -r i else r i
theorem twoStateRateMatrix_def (r : Fin 2 → ℝ) :
    twoStateRateMatrix r = Matrix.of fun i j : Fin 2 ↦ if i = j then -r i else r i :=by rfl
@[simp, grind =] theorem twoStateRateMatrix_apply (r : Fin 2 → ℝ) (i j : Fin 2) :
    twoStateRateMatrix r i j = if i = j then -r i else r i :=by rfl
theorem isMarkovGenerator_twoStateRateMatrix_iff {r : Fin 2 → ℝ} :
    (twoStateRateMatrix r).IsMarkovGenerator ↔ ∀ i : Fin 2, 0 ≤ r i := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun ⟨h, _⟩ i ↦ ?_, fun hr ↦ ⟨fun i j hij ↦ by simp [hij, hr i], fun i ↦ ?_⟩⟩
  · fin_cases i
    · simpa using h (0 : Fin 2) 1 (by decide)
    · simpa using h (1 : Fin 2) 0 (by decide)
  · fin_cases i <;> simp [Fin.sum_univ_two]
/-- **Interval credal rate set on `Fin 2`**: Markov generators whose departure rates `-Q i i` lie
independently in `[1, 2]` for each row `i : Fin 2`. -/
def intervalCredalRateSetFinTwo : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsMarkovGenerator ∧ ∀ i : Fin 2, -Q i i ∈ Set.Icc (1 : ℝ) 2}
@[grind =] theorem mem_intervalCredalRateSetFinTwo_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} :
    Q ∈ intervalCredalRateSetFinTwo ↔
      Q.IsMarkovGenerator ∧ ∀ i : Fin 2, -Q i i ∈ Set.Icc (1 : ℝ) 2 :=by rfl
private lemma twoStateRateMatrix_mem_interval {r : Fin 2 → ℝ} :
    twoStateRateMatrix r ∈ intervalCredalRateSetFinTwo ↔ ∀ i : Fin 2, r i ∈ Set.Icc (1 : ℝ) 2 := by
  rw [mem_intervalCredalRateSetFinTwo_iff, isMarkovGenerator_twoStateRateMatrix_iff]
  refine ⟨fun ⟨_, hr⟩ i ↦ by simpa using hr i, fun hr ↦ ⟨fun i ↦ ?_, fun i ↦ by simpa using hr i⟩⟩
  linarith [(hr i).1]
theorem isCompact_intervalCredalRateSetFinTwo : IsCompact intervalCredalRateSetFinTwo := by
  have hcont : Continuous twoStateRateMatrix := continuous_matrix fun i j ↦ by
    have hci : Continuous fun r : Fin 2 → ℝ ↦ r i := continuous_apply i
    by_cases hij : i = j
    · subst hij; simpa [twoStateRateMatrix_apply] using hci.neg
    · simpa [twoStateRateMatrix_apply, hij] using hci
  have himg : intervalCredalRateSetFinTwo =
      twoStateRateMatrix '' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (1 : ℝ) 2) := by
    ext Q; constructor
    · intro hQ; refine ⟨fun i ↦ -Q i i, fun i _ ↦ hQ.2 i, ?_⟩
      ext i j; have h0 := hQ.1.row_sum 0; rw [Fin.sum_univ_two] at h0
      have h1 := hQ.1.row_sum 1; rw [Fin.sum_univ_two] at h1
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    · rintro ⟨r, hr, rfl⟩
      exact twoStateRateMatrix_mem_interval.mpr fun i ↦ hr i trivial
  rw [himg]
  exact (isCompact_univ_pi (X := fun _ : Fin 2 ↦ ℝ) fun _ ↦ isCompact_Icc).image hcont
/-- **Strict imprecision gap witness on `Fin 2`**: on the gamble `![0, 1]`,
`lowerRateOfSet intervalCredalRateSetFinTwo ![0, 1] 0 = 1 < 2 =
upperRateOfSet intervalCredalRateSetFinTwo ![0, 1] 0`. -/
theorem lowerRateOfSet_lt_upperRateOfSet_intervalCredalRateSetFinTwo :
    lowerRateOfSet intervalCredalRateSetFinTwo ![0, 1] 0 <
      upperRateOfSet intervalCredalRateSetFinTwo ![0, 1] 0 := by
  have hmem1 : twoStateRateMatrix 1 ∈ intervalCredalRateSetFinTwo :=
    twoStateRateMatrix_mem_interval.mpr fun _ ↦ by norm_num
  have hmem2 : twoStateRateMatrix 2 ∈ intervalCredalRateSetFinTwo :=
    twoStateRateMatrix_mem_interval.mpr fun _ ↦ by norm_num
  have hlow_le : lowerRateOfSet intervalCredalRateSetFinTwo ![0, 1] 0 ≤ 1 := by
    rw [lowerRateOfSet_apply]; open scoped Matrix.Norms.Operator in
    refine (csInf_le (bddBelow_mulVec_of_isBounded
      isCompact_intervalCredalRateSetFinTwo.isBounded ![0, 1] 0)
      ⟨twoStateRateMatrix 1, hmem1, rfl⟩).trans ?_
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoStateRateMatrix_apply]
  have hup_ge : 2 ≤ upperRateOfSet intervalCredalRateSetFinTwo ![0, 1] 0 := by
    rw [upperRateOfSet_apply]; open scoped Matrix.Norms.Operator in
    refine le_trans ?_ (le_csSup (bddAbove_mulVec_of_isBounded
      isCompact_intervalCredalRateSetFinTwo.isBounded ![0, 1] 0)
      ⟨twoStateRateMatrix 2, hmem2, rfl⟩)
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoStateRateMatrix_apply]
  linarith
/-- **Two-point diagonal-coupled credal rate set on `Fin 2`**: symmetric rate matrices of common
rate `1` or `2` across both rows, violating `Matrix.HasSeparatelySpecifiedRows`. -/
def coupledPairRateSetFinTwo : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {twoStateRateMatrix 1, twoStateRateMatrix 2}
/-- **Sharpness of `Matrix.HasSeparatelySpecifiedRows`**: for the diagonal-coupled set
`coupledPairRateSetFinTwo`, `dominatingRateMatrices (lowerRateOfSet coupledPairRateSetFinTwo)` is
strictly larger than `coupledPairRateSetFinTwo`. -/
theorem dominatingRateMatrices_lowerRateOfSet_coupledPair_ne :
    dominatingRateMatrices (lowerRateOfSet coupledPairRateSetFinTwo) ≠
      coupledPairRateSetFinTwo := by
  intro hEq; let Qmix : Matrix (Fin 2) (Fin 2) ℝ := twoStateRateMatrix ![1, 2]
  have hmix_not_mem : Qmix ∉ coupledPairRateSetFinTwo := by
    simp only [coupledPairRateSetFinTwo, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h10 := congr_fun (congr_fun h 1) 0; norm_num [Qmix, twoStateRateMatrix_apply] at h10
    · have h01 := congr_fun (congr_fun h 0) 1; norm_num [Qmix, twoStateRateMatrix_apply] at h01
  have hmix_mem : Qmix ∈ dominatingRateMatrices (lowerRateOfSet coupledPairRateSetFinTwo) := by
    rw [mem_dominatingRateMatrices_iff]
    refine ⟨isMarkovGenerator_twoStateRateMatrix_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      fun f x ↦ ?_⟩
    have hfin : coupledPairRateSetFinTwo.Finite := (finite_singleton _).insert _
    open scoped Matrix.Norms.Operator in have hbdd := hfin.isCompact.isBounded
    fin_cases x
    · have heq : (Qmix *ᵥ f) 0 = (twoStateRateMatrix 1 *ᵥ f) 0 := by
        simp [Qmix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoStateRateMatrix_apply]
      change lowerRateOfSet coupledPairRateSetFinTwo f 0 ≤ (Qmix *ᵥ f) 0
      rw [heq, lowerRateOfSet_apply]; open scoped Matrix.Norms.Operator in
      exact csInf_le (bddBelow_mulVec_of_isBounded hbdd f 0) ⟨twoStateRateMatrix 1, Or.inl rfl, rfl⟩
    · have heq : (Qmix *ᵥ f) 1 = (twoStateRateMatrix 2 *ᵥ f) 1 := by
        simp [Qmix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoStateRateMatrix_apply]
      change lowerRateOfSet coupledPairRateSetFinTwo f 1 ≤ (Qmix *ᵥ f) 1
      rw [heq, lowerRateOfSet_apply]; open scoped Matrix.Norms.Operator in
      exact csInf_le (bddBelow_mulVec_of_isBounded hbdd f 1) ⟨twoStateRateMatrix 2, Or.inr rfl, rfl⟩
  exact hmix_not_mem (hEq ▸ hmix_mem)
end FinTwoWitnesses
end PaperLib.ProbabilityTheory
