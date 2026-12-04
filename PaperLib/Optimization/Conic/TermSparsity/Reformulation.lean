module

public import PaperLib.Optimization.Conic.TermSparsity.Constrained
public import PaperLib.Optimization.Conic.TermSparsity.Unconstrained

/-!
# Parity-Type Three-Step TSSOS Reformulation and Cardinality Bounds

This module develops the parity-type three-step reformulation of both unconstrained and constrained
term-sparsity sum-of-squares (TSSOS) hierarchies over `ℝ`, proving exact agreement with the
two-step procedures together with cardinality formulas for parity slices of bounded-degree monomial
bases. All results are proved under standard Lean axioms.

1. **Parity projections and block-matrix lifting**: `PaperLib.Optimization.SumOfSquares.parityProj`,
   `PaperLib.Optimization.SumOfSquares.liftParityMatrix`, and
   `PaperLib.Optimization.SumOfSquares.liftParityFinpartition`, together with the general
   graph-projection equivalence `PaperLib.Matrix.blockClosure_proj_eq` equating
   `PaperLib.Matrix.blockClosure C_A a b` with `PaperLib.Matrix.blockClosure C_par (π a) (π b)`.
2. **Unconstrained three-step parity reformulation**: `tssosParityExtMatrix`,
   `tssosParityNextSupport`, `tssosParityUnconState`, `tssosParityUnconSupp`, and
   `tssosParityUnconMatrix`, proving symmetry, binary structure, positive semidefiniteness, step
   monotonicity, and exact equivalence `liftParityMatrix_tssosParityUnconMatrix_eq` with
   `tssosUnconMatrix` under `PaperLib.MvPolynomial.IsMidpointClosed B` (specialized to
   `boundedDegreeFinset σ d` and `newtonPolytopeBasis f`).
3. **Constrained three-step parity reformulation with sharp hypotheses**:
   `tssosParityConExtMatrix`, `tssosParityConNextSupp`, `tssosParityConState`,
   `tssosParityConSupp`, `tssosParityConMatrix`, and `IsSharpParityConstrained`, proving exact
   equivalence `tssosParityCon_eq_of_isSharpParityConstrained` with `tssosConMatrix` and
   `tssosConSupp`.
4. **Parity-image cardinality formula and witnesses**:
   `PaperLib.MvPolynomial.card_boundedDegreeFinset`,
   `PaperLib.MvPolynomial.card_parityImage_boundedDegreeFinset`, the `n = 8, d = 4` count `495` vs
   `163`, an internal `private` positive `Fin 2` non-vacuity witness, and compiling sharpness
   refutations showing necessity of both `IsMidpointClosed` and `IsSharpParityConstrained`.

## Main definitions

- `PaperLib.Optimization.SumOfSquares.parityProj`,
  `PaperLib.Optimization.SumOfSquares.liftParityMatrix`,
  `PaperLib.Optimization.SumOfSquares.liftParityFinpartition`.
- `PaperLib.Optimization.SumOfSquares.tssosParityExtMatrix`,
  `PaperLib.Optimization.SumOfSquares.tssosParityNextSupport`,
  `PaperLib.Optimization.SumOfSquares.tssosParityUnconState`,
  `PaperLib.Optimization.SumOfSquares.tssosParityUnconSupp`,
  `PaperLib.Optimization.SumOfSquares.tssosParityUnconMatrix`.
- `PaperLib.Optimization.SumOfSquares.tssosParityConExtMatrix`,
  `PaperLib.Optimization.SumOfSquares.tssosParityConNextSupp`,
  `PaperLib.Optimization.SumOfSquares.tssosParityConState`,
  `PaperLib.Optimization.SumOfSquares.tssosParityConSupp`,
  `PaperLib.Optimization.SumOfSquares.tssosParityConMatrix`,
  `PaperLib.Optimization.SumOfSquares.IsSharpParityConstrained`.

## Main results

- `PaperLib.Matrix.blockClosure_proj_eq`,
  `PaperLib.Optimization.SumOfSquares.liftParityMatrix_blockMatrixOfFinpartition`,
  `PaperLib.Optimization.SumOfSquares.posSemidef_liftParityMatrix_of_blockClosure`.
- `PaperLib.Optimization.SumOfSquares.liftParityMatrix_tssosParityUnconMatrix_eq`,
  `PaperLib.Optimization.SumOfSquares.liftParityMatrix_tssosParityUnconMatrix_boundedDegree_eq`,
  `PaperLib.Optimization.SumOfSquares.liftParityMatrix_tssosParityUnconMatrix_newtonPolytope_eq`.
- `PaperLib.Optimization.SumOfSquares.tssosParityCon_eq_of_isSharpParityConstrained`.
- `PaperLib.MvPolynomial.card_boundedDegreeFinset`,
  `PaperLib.MvPolynomial.card_parityImage_boundedDegreeFinset`,
  `PaperLib.MvPolynomial.card_boundedDegreeFinset_finEight_four`,
  `PaperLib.MvPolynomial.card_parityImage_boundedDegreeFinset_finEight_four`.
- `PaperLib.Optimization.SumOfSquares.not_liftParityMatrix_tssosParityUnconMatrix_eq_finOne`,
  `PaperLib.Optimization.SumOfSquares.exists_tssosParityCon_ne_tssosCon_finThree`.

## References

- Jie Wang, Victor Magron, and Jean Bernard Lasserre, *TSSOS: A Moment-SOS Hierarchy That
  Exploits Term Sparsity*, SIAM Journal on Optimization (2021), `10.1137/19m1307871`.
- Bruce Reznick, *Extremal PSD forms with few terms*, Duke Mathematical Journal 45 (1978),
  363–374, `10.1215/s0012-7094-78-04519-2`.
- Jean B. Lasserre, *Global Optimization with Polynomials and the Problem of Moments*, SIAM
  Journal on Optimization 11 (2001), 796–817, `10.1137/s1052623400366802`.
- Jean Bernard Lasserre, *Moments, Positive Polynomials and Their Applications*, Imperial College
  Press (2009), `10.1142/p665`.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press
  (2004), `10.1017/cbo9780511804441`.
-/

public section

open _root_.MvPolynomial Optimization.SumOfSquares PaperLib.MvPolynomial
open scoped Matrix

/-! ### Graph-projection block closure equivalence -/

namespace PaperLib.Matrix

section GraphProjection

/-- Under a surjective projection `π : ι → κ`, if `C_par δ σ = 1` characterizes existence of
fibers `(a, b)` with `C_A a b = 1` and every non-singleton `π`-fiber is connected in `C_A`, then
`blockClosure C_A` lifts `blockClosure C_par` along `π`. -/
theorem blockClosure_proj_eq {ι κ : Type*} (C_A : Matrix ι ι ℝ) (C_par : Matrix κ κ ℝ)
    (π : ι → κ) (hsurj : Function.Surjective π)
    (hproj : ∀ δ σ, C_par δ σ = 1 ↔ ∃ a b : ι, π a = δ ∧ π b = σ ∧ C_A a b = 1)
    (hslice : ∀ a b : ι, π a = π b → a = b ∨ Relation.TransGen (adjRel C_A) a b)
    (a b : ι) :
    blockClosure C_A a b = blockClosure C_par (π a) (π b) := by
  classical
  have htr : Relation.TransGen (adjRel C_A) a b ↔
      Relation.TransGen (adjRel C_par) (π a) (π b) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | single hxy =>
        exact Relation.TransGen.single ((adjRel_iff C_par _ _).mpr
          ((hproj _ _).mpr ⟨_, _, rfl, rfl, (adjRel_iff C_A _ _).mp hxy⟩))
      | @tail u v _ huv ih =>
        exact ih.tail ((adjRel_iff C_par _ _).mpr
          ((hproj _ _).mpr ⟨u, v, rfl, rfl, (adjRel_iff C_A _ _).mp huv⟩))
    · have hsingle : ∀ {u v : ι}, C_par (π u) (π v) = 1 →
          Relation.TransGen (adjRel C_A) u v := fun {u v} h1 ↦ by
        obtain ⟨u', v', hu', hv', huv'⟩ := (hproj (π u) (π v)).mp h1
        have h_uv' : Relation.TransGen (adjRel C_A) u v' := by
          rcases hslice u u' hu'.symm with rfl | huu'
          · exact Relation.TransGen.single ((adjRel_iff C_A _ _).mpr huv')
          · exact huu'.tail ((adjRel_iff C_A _ _).mpr huv')
        rcases hslice v' v hv' with rfl | hv'v
        · exact h_uv'
        · exact h_uv'.trans hv'v
      have hgen : ∀ {δ₁ δ₂ : κ}, Relation.TransGen (adjRel C_par) δ₁ δ₂ →
          ∀ x y : ι, π x = δ₁ → π y = δ₂ → Relation.TransGen (adjRel C_A) x y := by
        intro δ₁ δ₂ hpar
        induction hpar with
        | single h12 =>
          intro x y hx hy; subst hx hy
          exact hsingle ((adjRel_iff C_par _ _).mp h12)
        | @tail δm δ₂ _ hm2 ih =>
          intro x y hx hy; obtain ⟨m, hm⟩ := hsurj δm
          exact (ih x m hx hm).trans (hsingle (by rw [hm, hy]; exact (adjRel_iff C_par _ _).mp hm2))
      exact hgen h a b rfl rfl
  simp only [blockClosure_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (htr.mp h1))
  · exact False.elim (h1 (htr.mpr h2))
  · rfl

end GraphProjection

end PaperLib.Matrix

/-! ### Parity projections, lifted matrices, and lifted finpartitions -/

namespace PaperLib.Optimization.SumOfSquares

section ParityLift

variable {σ : Type*}

/-- Canonical projection mapping an element `β : B` to its parity type in `parityImage B`. -/
noncomputable def parityProj (B : Finset (σ →₀ ℕ)) (β : B) : parityImage B :=
  ⟨parityType β.1, mem_parityImage_iff.mpr ⟨β.1, β.2, rfl⟩⟩

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.parityProj`. -/
theorem parityProj_def (B : Finset (σ →₀ ℕ)) (β : B) :
    parityProj B β = ⟨parityType β.1, mem_parityImage_iff.mpr ⟨β.1, β.2, rfl⟩⟩ := by rfl

/-- Underlying vector value of `parityProj B β`. -/
@[simp, grind =] theorem coe_parityProj (B : Finset (σ →₀ ℕ)) (β : B) :
    (parityProj B β).1 = parityType β.1 := by rfl

/-- `parityProj B` is surjective onto `parityImage B`. -/
theorem surjective_parityProj (B : Finset (σ →₀ ℕ)) : Function.Surjective (parityProj B) := by
  rintro ⟨δ, hδ⟩; obtain ⟨α, hα, rfl⟩ := mem_parityImage_iff.mp hδ; exact ⟨⟨α, hα⟩, rfl⟩

/-- Lift a parity-indexed matrix `M : Matrix (parityImage B) (parityImage B) ℝ` to `Matrix B B ℝ`
via `parityProj B`. -/
noncomputable def liftParityMatrix (B : Finset (σ →₀ ℕ))
    (M : Matrix (parityImage B) (parityImage B) ℝ) : Matrix B B ℝ :=
  Matrix.of fun β γ ↦ M (parityProj B β) (parityProj B γ)

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.liftParityMatrix`. -/
theorem liftParityMatrix_def (B : Finset (σ →₀ ℕ))
    (M : Matrix (parityImage B) (parityImage B) ℝ) :
    liftParityMatrix B M = Matrix.of fun β γ ↦ M (parityProj B β) (parityProj B γ) := by rfl

/-- Entry evaluation formula for `PaperLib.Optimization.SumOfSquares.liftParityMatrix`. -/
@[simp, grind =] lemma liftParityMatrix_apply (B : Finset (σ →₀ ℕ))
    (M : Matrix (parityImage B) (parityImage B) ℝ) (β γ : B) :
    liftParityMatrix B M β γ = M (parityProj B β) (parityProj B γ) := by rfl

/-- Lifting preserves matrix symmetry. -/
theorem isSymm_liftParityMatrix {B : Finset (σ →₀ ℕ)}
    {M : Matrix (parityImage B) (parityImage B) ℝ} (hsym : M.IsSymm) :
    (liftParityMatrix B M).IsSymm := by
  ext β γ; simp only [Matrix.transpose_apply, liftParityMatrix_apply, hsym.apply]

/-- Lifting preserves binary matrices. -/
theorem isBinaryMatrix_liftParityMatrix {B : Finset (σ →₀ ℕ)}
    {M : Matrix (parityImage B) (parityImage B) ℝ}
    (hbin : PaperLib.UnitCommitment.IsBinaryMatrix M) :
    PaperLib.UnitCommitment.IsBinaryMatrix (liftParityMatrix B M) := fun β γ ↦ by
  simpa only [liftParityMatrix_apply] using hbin (parityProj B β) (parityProj B γ)

/-- Lifting preserves entrywise `≤` order. -/
theorem liftParityMatrix_le_of_le {B : Finset (σ →₀ ℕ)}
    {M₁ M₂ : Matrix (parityImage B) (parityImage B) ℝ} (hle : ∀ δ σ, M₁ δ σ ≤ M₂ δ σ)
    (β γ : B) :
    liftParityMatrix B M₁ β γ ≤ liftParityMatrix B M₂ β γ :=
  hle (parityProj B β) (parityProj B γ)

/-- Lift a finite partition `P` of `parityImage B` to a `Finpartition` of `(Finset.univ : Finset B)`
with parts `⋃ δ ∈ p, B_δ`. -/
noncomputable def liftParityFinpartition (B : Finset (σ →₀ ℕ)) [DecidableEq (σ → ZMod 2)]
    [DecidableEq B] (P : Finpartition (Finset.univ : Finset (parityImage B))) :
    Finpartition (Finset.univ : Finset B) where
  parts := P.parts.image fun p ↦ Finset.univ.filter fun β : B ↦ parityProj B β ∈ p
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro q₁ hq₁ q₂ hq₂ hne
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hq₂
    have hnep : p₁ ≠ p₂ := fun heq ↦
      hne (congrArg (fun s ↦ Finset.univ.filter fun β : B ↦ parityProj B β ∈ s) heq)
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro β hβ₁ hβ₂; rw [Finset.mem_filter] at hβ₁ hβ₂
    exact Finset.disjoint_left.mp (P.disjoint hp₁ hp₂ hnep) hβ₁.2 hβ₂.2
  sup_parts := by
    ext β; simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, iff_true]
    have hmem : parityProj B β ∈ P.parts.sup id := by rw [P.sup_parts]; exact Finset.mem_univ _
    obtain ⟨p, hp, hβp⟩ := Finset.mem_sup.mp hmem
    exact ⟨Finset.univ.filter fun γ : B ↦ parityProj B γ ∈ p, ⟨p, hp, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβp⟩⟩
  bot_notMem := by
    simp only [Finset.mem_image, Finset.bot_eq_empty, not_exists, not_and]
    intro p hp hemp
    obtain ⟨δ, hδ⟩ := P.nonempty_of_mem_parts hp
    obtain ⟨β, hβ⟩ := surjective_parityProj B δ
    have hmem : β ∈ Finset.univ.filter fun γ : B ↦ parityProj B γ ∈ p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ ▸ hδ⟩
    rw [hemp] at hmem; exact Finset.notMem_empty β hmem

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.liftParityFinpartition`. -/
theorem liftParityFinpartition_def {B : Finset (σ →₀ ℕ)} [DecidableEq (σ → ZMod 2)] [DecidableEq B]
    (P : Finpartition (Finset.univ : Finset (parityImage B))) :
    (liftParityFinpartition B P).parts =
      P.parts.image fun p ↦ Finset.univ.filter fun β : B ↦ parityProj B β ∈ p := by rfl

/-- Membership in a part of `liftParityFinpartition B P` corresponds to projection membership in
`P`. -/
theorem exists_mem_liftParityFinpartition_iff {B : Finset (σ →₀ ℕ)} [DecidableEq (σ → ZMod 2)]
    [DecidableEq B] (P : Finpartition (Finset.univ : Finset (parityImage B))) (β γ : B) :
    (∃ q ∈ (liftParityFinpartition B P).parts, β ∈ q ∧ γ ∈ q) ↔
      ∃ p ∈ P.parts, parityProj B β ∈ p ∧ parityProj B γ ∈ p := by
  constructor
  · rintro ⟨q, hq, hβ, hγ⟩
    change q ∈
      P.parts.image (fun p ↦ Finset.univ.filter fun α : B ↦ parityProj B α ∈ p) at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_filter] at hβ hγ; exact ⟨p, hp, hβ.2, hγ.2⟩
  · rintro ⟨p, hp, hβ, hγ⟩
    refine ⟨Finset.univ.filter fun α : B ↦ parityProj B α ∈ p, ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩⟩
    change _ ∈ P.parts.image (fun p ↦ Finset.univ.filter fun α : B ↦ parityProj B α ∈ p)
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩

/-- Each part of `liftParityFinpartition B P` is the union of the corresponding parity slices of
`B`. -/
theorem mem_part_liftParityFinpartition_iff {B : Finset (σ →₀ ℕ)} [DecidableEq (σ → ZMod 2)]
    [DecidableEq B] (P : Finpartition (Finset.univ : Finset (parityImage B))) (β γ : B) :
    γ ∈ (liftParityFinpartition B P).part β ↔ parityProj B γ ∈ P.part (parityProj B β) := by
  rw [Finpartition.mem_part_iff_exists, Finpartition.mem_part_iff_exists]
  exact exists_mem_liftParityFinpartition_iff P γ β

/-- Lifting `blockMatrixOfFinpartition P` produces
`blockMatrixOfFinpartition (liftParityFinpartition B P)`. -/
theorem liftParityMatrix_blockMatrixOfFinpartition {B : Finset (σ →₀ ℕ)}
    [DecidableEq (σ → ZMod 2)] [DecidableEq B]
    (P : Finpartition (Finset.univ : Finset (parityImage B))) :
    liftParityMatrix B (PaperLib.Matrix.blockMatrixOfFinpartition P) =
      PaperLib.Matrix.blockMatrixOfFinpartition (liftParityFinpartition B P) := by
  ext β γ
  rw [liftParityMatrix_apply]
  by_cases h : ∃ p ∈ P.parts, parityProj B β ∈ p ∧ parityProj B γ ∈ p
  · rw [(PaperLib.Matrix.blockMatrixOfFinpartition_apply_eq_one_iff P _ _).mpr h,
      (PaperLib.Matrix.blockMatrixOfFinpartition_apply_eq_one_iff
        (liftParityFinpartition B P) β γ).mpr
        ((exists_mem_liftParityFinpartition_iff P β γ).mpr h)]
  · have h' : ¬ ∃ q ∈ (liftParityFinpartition B P).parts, β ∈ q ∧ γ ∈ q :=
      mt (exists_mem_liftParityFinpartition_iff P β γ).mp h
    rw [(PaperLib.Matrix.blockMatrixOfFinpartition_apply_eq_zero_iff P _ _).mpr h,
      (PaperLib.Matrix.blockMatrixOfFinpartition_apply_eq_zero_iff
        (liftParityFinpartition B P) β γ).mpr h']

/-- Lifting any symmetric block-closed binary matrix with all-ones diagonal yields a positive
semidefinite matrix on `B`. -/
theorem posSemidef_liftParityMatrix_of_blockClosure {B : Finset (σ →₀ ℕ)}
    {M : Matrix (parityImage B) (parityImage B) ℝ} (hsym : M.IsSymm)
    (hdiag : ∀ δ, M δ δ = 1) (hbc : PaperLib.Matrix.blockClosure M = M) :
    (liftParityMatrix B M).PosSemidef := by
  classical
  let P := PaperLib.Matrix.finpartitionOfBlockClosure M hsym hdiag
  have hM : M = PaperLib.Matrix.blockMatrixOfFinpartition P :=
    (PaperLib.Matrix.blockMatrixOfFinpartition_finpartitionOfBlockClosure
      M hsym hdiag).trans hbc |>.symm
  rw [hM, liftParityMatrix_blockMatrixOfFinpartition P]
  exact PaperLib.Matrix.posSemidef_blockMatrixOfFinpartition (liftParityFinpartition B P)

end ParityLift

/-! ### Unconstrained three-step parity reformulation -/

section UnconstrainedParity

variable {σ : Type*}

/-- Parity-indexed support-extension matrix `C^{(k)}` for the unconstrained three-step TSSOS
procedure: entry `(δ, σ)` is `1` iff `(B_δ + B_σ) ∩ S ≠ ∅`. -/
noncomputable def tssosParityExtMatrix (S B : Finset (σ →₀ ℕ)) :
    Matrix (parityImage B) (parityImage B) ℝ := by
  classical
  exact Matrix.of fun δ σ ↦
    if ∃ β ∈ paritySlice B δ.1, ∃ γ ∈ paritySlice B σ.1, β + γ ∈ S then 1 else 0

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosParityExtMatrix`. -/
theorem tssosParityExtMatrix_def (S B : Finset (σ →₀ ℕ)) :
    tssosParityExtMatrix S B = (by
      classical
      exact Matrix.of fun δ σ ↦
        if ∃ β ∈ paritySlice B δ.1, ∃ γ ∈ paritySlice B σ.1, β + γ ∈ S then 1 else 0) := by
  rfl

/-- Entry evaluation formula for `PaperLib.Optimization.SumOfSquares.tssosParityExtMatrix`. -/
@[grind =] lemma tssosParityExtMatrix_apply (S B : Finset (σ →₀ ℕ)) (δ τ : parityImage B) :
    tssosParityExtMatrix S B δ τ = (by
      classical
      exact if ∃ β ∈ paritySlice B δ.1, ∃ γ ∈ paritySlice B τ.1, β + γ ∈ S then 1 else 0) := by
  rfl

/-- Entry `(δ, τ)` of `tssosParityExtMatrix S B` equals `1` iff `(B_δ + B_τ) ∩ S ≠ ∅`. -/
theorem tssosParityExtMatrix_apply_eq_one_iff (S B : Finset (σ →₀ ℕ)) (δ τ : parityImage B) :
    tssosParityExtMatrix S B δ τ = 1 ↔
      ∃ β ∈ paritySlice B δ.1, ∃ γ ∈ paritySlice B τ.1, β + γ ∈ S := by
  classical
  simp only [tssosParityExtMatrix_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Entry `(δ, τ)` of `tssosParityExtMatrix S B` equals `0` iff `(B_δ + B_τ) ∩ S = ∅`. -/
theorem tssosParityExtMatrix_apply_eq_zero_iff (S B : Finset (σ →₀ ℕ)) (δ τ : parityImage B) :
    tssosParityExtMatrix S B δ τ = 0 ↔
      ¬ ∃ β ∈ paritySlice B δ.1, ∃ γ ∈ paritySlice B τ.1, β + γ ∈ S := by
  classical
  simp only [tssosParityExtMatrix_apply]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Every parity support-extension matrix `tssosParityExtMatrix S B` is symmetric. -/
theorem isSymm_tssosParityExtMatrix (S B : Finset (σ →₀ ℕ)) :
    (tssosParityExtMatrix S B).IsSymm := by
  ext δ τ; classical
  simp only [Matrix.transpose_apply, tssosParityExtMatrix_apply]
  refine if_congr ⟨fun ⟨β, hβ, γ, hγ, h⟩ ↦ ⟨γ, hγ, β, hβ, add_comm γ β ▸ h⟩,
    fun ⟨γ, hγ, β, hβ, h⟩ ↦ ⟨β, hβ, γ, hγ, add_comm β γ ▸ h⟩⟩ rfl rfl

/-- Every parity support-extension matrix `tssosParityExtMatrix S B` is binary. -/
theorem isBinaryMatrix_tssosParityExtMatrix (S B : Finset (σ →₀ ℕ)) :
    PaperLib.UnitCommitment.IsBinaryMatrix (tssosParityExtMatrix S B) := fun δ τ ↦ by
  classical
  simp only [tssosParityExtMatrix_apply]
  split_ifs <;> simp

/-- Support monotonicity of `tssosParityExtMatrix`. -/
theorem tssosParityExtMatrix_mono {S₁ S₂ B : Finset (σ →₀ ℕ)} (hS : S₁ ⊆ S₂)
    {δ τ : parityImage B} (h1 : tssosParityExtMatrix S₁ B δ τ = 1) :
    tssosParityExtMatrix S₂ B δ τ = 1 := by
  rw [tssosParityExtMatrix_apply_eq_one_iff] at h1 ⊢
  obtain ⟨β, hβ, γ, hγ, h⟩ := h1; exact ⟨β, hβ, γ, hγ, hS h⟩

/-- Parity-level support update `⋃_{[Bmat]_{δ,τ}=1} (B_δ + B_τ)` for the three-step unconstrained
TSSOS procedure. -/
noncomputable def tssosParityNextSupport (B : Finset (σ →₀ ℕ))
    (Bpar : Matrix (parityImage B) (parityImage B) ℝ) : Finset (σ →₀ ℕ) := by
  classical
  exact ((Finset.univ : Finset (parityImage B × parityImage B)).filter
    fun p ↦ Bpar p.1 p.2 = 1).biUnion fun p ↦
      (paritySlice B p.1.1).biUnion fun β ↦ (paritySlice B p.2.1).image fun γ ↦ β + γ

/-- Membership characterization for `PaperLib.Optimization.SumOfSquares.tssosParityNextSupport`. -/
@[grind =] theorem mem_tssosParityNextSupport_iff {B : Finset (σ →₀ ℕ)}
    {Bpar : Matrix (parityImage B) (parityImage B) ℝ} {α : σ →₀ ℕ} :
    α ∈ tssosParityNextSupport B Bpar ↔
      ∃ δ τ : parityImage B, Bpar δ τ = 1 ∧
        ∃ β ∈ paritySlice B δ.1, ∃ γ ∈ paritySlice B τ.1, β + γ = α := by
  classical
  simp only [tssosParityNextSupport, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_image, Prod.exists]

/-- Monotonicity of `tssosParityNextSupport` under entrywise `1`-inclusion. -/
theorem tssosParityNextSupport_mono {B : Finset (σ →₀ ℕ)}
    {M₁ M₂ : Matrix (parityImage B) (parityImage B) ℝ}
    (hM : ∀ δ τ, M₁ δ τ = 1 → M₂ δ τ = 1) :
    tssosParityNextSupport B M₁ ⊆ tssosParityNextSupport B M₂ := fun α hα ↦ by
  obtain ⟨δ, τ, h1, β, hβ, γ, hγ, rfl⟩ := mem_tssosParityNextSupport_iff.mp hα
  exact mem_tssosParityNextSupport_iff.mpr ⟨δ, τ, hM δ τ h1, β, hβ, γ, hγ, rfl⟩

/-- Relation between `tssosParityNextSupport B M` and `tssosNextSupport B (liftParityMatrix B M)`.
-/
theorem tssosParityNextSupport_eq_tssosNextSupport_liftParityMatrix (B : Finset (σ →₀ ℕ))
    (M : Matrix (parityImage B) (parityImage B) ℝ) :
    tssosParityNextSupport B M = tssosNextSupport B (liftParityMatrix B M) := by
  ext α; rw [mem_tssosParityNextSupport_iff, mem_tssosNextSupport_iff]; constructor
  · rintro ⟨δ, τ, h1, β, hβ, γ, hγ, rfl⟩
    obtain ⟨hβB, hβpar⟩ := mem_paritySlice_iff.mp hβ
    obtain ⟨hγB, hγpar⟩ := mem_paritySlice_iff.mp hγ
    refine ⟨⟨β, hβB⟩, ⟨γ, hγB⟩, ?_, rfl⟩
    rw [liftParityMatrix_apply]
    have hδ : parityProj B ⟨β, hβB⟩ = δ := Subtype.ext hβpar
    have hτ : parityProj B ⟨γ, hγB⟩ = τ := Subtype.ext hγpar
    rwa [hδ, hτ]
  · rintro ⟨β, γ, h1, rfl⟩; rw [liftParityMatrix_apply] at h1
    exact ⟨parityProj B β, parityProj B γ, h1, β.1,
      mem_paritySlice_iff.mpr ⟨β.2, rfl⟩, γ.1, mem_paritySlice_iff.mpr ⟨γ.2, rfl⟩, rfl⟩

/-- Recursive state `(S^{(k)}, B^{(k)})` of the unconstrained three-step parity TSSOS hierarchy. -/
noncomputable def tssosParityUnconState (A B : Finset (σ →₀ ℕ)) :
    ℕ → Finset (σ →₀ ℕ) × Matrix (parityImage B) (parityImage B) ℝ
  | 0 => (tssosUnconInitSupport A B, by classical exact 1)
  | k + 1 =>
    let S_prev := (tssosParityUnconState A B k).1
    let Bpar := PaperLib.Matrix.blockClosure (tssosParityExtMatrix S_prev B)
    (tssosParityNextSupport B Bpar, Bpar)

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosParityUnconState`. -/
lemma tssosParityUnconState_def (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    tssosParityUnconState A B k = match k with
      | 0 => (tssosUnconInitSupport A B, by classical exact 1)
      | k' + 1 =>
        let S_prev := (tssosParityUnconState A B k').1
        let Bpar := PaperLib.Matrix.blockClosure (tssosParityExtMatrix S_prev B)
        (tssosParityNextSupport B Bpar, Bpar) := by cases k <;> rfl

/-- Step-`k` exponent support `S^{(k)}` of the three-step unconstrained parity TSSOS hierarchy. -/
noncomputable def tssosParityUnconSupp (A B : Finset (σ →₀ ℕ)) (k : ℕ) : Finset (σ →₀ ℕ) :=
  (tssosParityUnconState A B k).1

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosParityUnconSupp`. -/
lemma tssosParityUnconSupp_def (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    tssosParityUnconSupp A B k = (tssosParityUnconState A B k).1 := by rfl

/-- Step-`k` parity block-closure matrix `B^{(k)}` of the three-step unconstrained parity TSSOS
hierarchy. -/
noncomputable def tssosParityUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    Matrix (parityImage B) (parityImage B) ℝ :=
  (tssosParityUnconState A B k).2

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosParityUnconMatrix`. -/
lemma tssosParityUnconMatrix_def (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    tssosParityUnconMatrix A B k = (tssosParityUnconState A B k).2 := by rfl

/-- Base equation `tssosParityUnconSupp A B 0 = tssosUnconInitSupport A B`. -/
@[simp] lemma tssosParityUnconSupp_zero (A B : Finset (σ →₀ ℕ)) :
    tssosParityUnconSupp A B 0 = tssosUnconInitSupport A B := by rfl

/-- Base equation `tssosParityUnconMatrix A B 0 = 1`. -/
@[simp] lemma tssosParityUnconMatrix_zero (A B : Finset (σ →₀ ℕ)) :
    tssosParityUnconMatrix A B 0 = by classical exact 1 := by rfl

/-- Step equation for `tssosParityUnconMatrix A B (k + 1)`. -/
lemma tssosParityUnconMatrix_succ (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    tssosParityUnconMatrix A B (k + 1) =
      PaperLib.Matrix.blockClosure (tssosParityExtMatrix (tssosParityUnconSupp A B k) B) := by
  rfl

/-- Step equation for `tssosParityUnconSupp A B (k + 1)`. -/
lemma tssosParityUnconSupp_succ (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    tssosParityUnconSupp A B (k + 1) =
      tssosParityNextSupport B (tssosParityUnconMatrix A B (k + 1)) := by rfl

/-- Every parity block-closure matrix `tssosParityUnconMatrix A B k` is symmetric. -/
theorem isSymm_tssosParityUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    (tssosParityUnconMatrix A B k).IsSymm := by
  cases k with
  | zero => rw [tssosParityUnconMatrix_zero]; classical exact Matrix.isSymm_one
  | succ k =>
    rw [tssosParityUnconMatrix_succ]
    exact PaperLib.Matrix.isSymm_blockClosure (isSymm_tssosParityExtMatrix _ _)

/-- Every parity block-closure matrix `tssosParityUnconMatrix A B k` is binary. -/
theorem isBinaryMatrix_tssosParityUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    PaperLib.UnitCommitment.IsBinaryMatrix (tssosParityUnconMatrix A B k) := by
  cases k with
  | zero =>
    intro δ τ; rw [tssosParityUnconMatrix_zero]; classical
    by_cases h : δ = τ
    · right; subst h; exact Matrix.one_apply_eq δ
    · left; exact Matrix.one_apply_ne h
  | succ k =>
    rw [tssosParityUnconMatrix_succ]; exact PaperLib.Matrix.isBinaryMatrix_blockClosure _

/-- Every parity block-closure matrix `tssosParityUnconMatrix A B k` has all-ones diagonal. -/
theorem diag_tssosParityUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) (δ : parityImage B) :
    tssosParityUnconMatrix A B k δ δ = 1 := by
  induction k with
  | zero => rw [tssosParityUnconMatrix_zero]; classical exact Matrix.one_apply_eq δ
  | succ k ih =>
    obtain ⟨β, hβ⟩ := surjective_parityProj B δ
    have hβB : β.1 ∈ paritySlice B δ.1 :=
      mem_paritySlice_iff.mpr ⟨β.2, congrArg Subtype.val hβ⟩
    rw [tssosParityUnconMatrix_succ]
    refine PaperLib.Matrix.apply_eq_one_blockClosure_of_eq_one ?_
    rw [tssosParityExtMatrix_apply_eq_one_iff]
    refine ⟨β.1, hβB, β.1, hβB, ?_⟩
    cases k with
    | zero =>
      rw [tssosParityUnconSupp_zero, ← two_nsmul]
      exact two_nsmul_mem_tssosUnconInitSupport A β.2
    | succ k =>
      rw [tssosParityUnconSupp_succ]
      exact mem_tssosParityNextSupport_iff.mpr ⟨δ, δ, ih, β.1, hβB, β.1, hβB, rfl⟩

/-- Every parity block-closure matrix `tssosParityUnconMatrix A B k` equals its own block
closure. -/
theorem blockClosure_tssosParityUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    PaperLib.Matrix.blockClosure (tssosParityUnconMatrix A B k) =
      tssosParityUnconMatrix A B k := by
  cases k with
  | zero =>
    refine PaperLib.Matrix.blockClosure_eq_of_isBinaryMatrix_trans
      (isBinaryMatrix_tssosParityUnconMatrix A B 0) fun δ τ ν h1 h2 ↦ ?_
    rw [tssosParityUnconMatrix_zero] at h1 h2 ⊢; classical
    have hδτ : δ = τ := by_contra fun hne ↦ by simp [hne] at h1
    have hτν : τ = ν := by_contra fun hne ↦ by simp [hne] at h2
    subst hδτ hτν; simp
  | succ k => rw [tssosParityUnconMatrix_succ]; exact PaperLib.Matrix.blockClosure_blockClosure _

/-- Every parity block-closure matrix `tssosParityUnconMatrix A B k` is positive semidefinite. -/
theorem posSemidef_tssosParityUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    (tssosParityUnconMatrix A B k).PosSemidef := by
  rw [← blockClosure_tssosParityUnconMatrix A B k]
  exact PaperLib.Matrix.posSemidef_blockClosure (isSymm_tssosParityUnconMatrix A B k)

private lemma tssosParityUnconMatrix_step_mono (A B : Finset (σ →₀ ℕ)) (k : ℕ)
    {δ τ : parityImage B} (h1 : tssosParityUnconMatrix A B k δ τ = 1) :
    tssosParityUnconMatrix A B (k + 1) δ τ = 1 := by
  cases k with
  | zero =>
    rw [tssosParityUnconMatrix_zero] at h1; classical
    have hδτ : δ = τ := by_contra fun hne ↦ by simp [hne] at h1
    subst hδτ; exact diag_tssosParityUnconMatrix A B 1 δ
  | succ k =>
    obtain ⟨β, hβ⟩ := surjective_parityProj B δ
    obtain ⟨γ, hγ⟩ := surjective_parityProj B τ
    rw [tssosParityUnconMatrix_succ]
    refine PaperLib.Matrix.apply_eq_one_blockClosure_of_eq_one ?_
    rw [tssosParityExtMatrix_apply_eq_one_iff]
    have hβS : β.1 ∈ paritySlice B δ.1 := mem_paritySlice_iff.mpr ⟨β.2, congrArg Subtype.val hβ⟩
    have hγS : γ.1 ∈ paritySlice B τ.1 := mem_paritySlice_iff.mpr ⟨γ.2, congrArg Subtype.val hγ⟩
    refine ⟨β.1, hβS, γ.1, hγS, ?_⟩
    rw [tssosParityUnconSupp_succ]
    exact mem_tssosParityNextSupport_iff.mpr ⟨δ, τ, h1, β.1, hβS, γ.1, hγS, rfl⟩

/-- Entrywise monotonicity of `1`-entries in `tssosParityUnconMatrix A B k` for `k₁ ≤ k₂`. -/
theorem tssosParityUnconMatrix_apply_eq_one_of_le (A B : Finset (σ →₀ ℕ)) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {δ τ : parityImage B}
    (h1 : tssosParityUnconMatrix A B k₁ δ τ = 1) :
    tssosParityUnconMatrix A B k₂ δ τ = 1 := by
  induction hk with
  | refl => exact h1
  | step _ ih => exact tssosParityUnconMatrix_step_mono A B _ ih

/-- Support monotonicity `tssosParityUnconSupp A B k₁ ⊆ tssosParityUnconSupp A B k₂` for
`1 ≤ k₁ ≤ k₂`. -/
theorem tssosParityUnconSupp_mono (A B : Finset (σ →₀ ℕ)) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk : k₁ ≤ k₂) :
    tssosParityUnconSupp A B k₁ ⊆ tssosParityUnconSupp A B k₂ := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
  rw [tssosParityUnconSupp_succ, tssosParityUnconSupp_succ]
  exact tssosParityNextSupport_mono fun δ τ h1 ↦
    tssosParityUnconMatrix_apply_eq_one_of_le A B hk h1

private lemma two_nsmul_mem_tssosUnconSupp (A B : Finset (σ →₀ ℕ)) (k : ℕ) {γ : σ →₀ ℕ}
    (hγ : γ ∈ B) : 2 • γ ∈ tssosUnconSupp A B k := by
  cases k with
  | zero => rw [tssosUnconSupp_zero]; exact two_nsmul_mem_tssosUnconInitSupport A hγ
  | succ k =>
    rw [tssosUnconSupp_succ, mem_tssosNextSupport_iff]
    exact ⟨⟨γ, hγ⟩, ⟨γ, hγ⟩, diag_tssosUnconMatrix A B (k + 1) ⟨γ, hγ⟩, (two_nsmul γ).symm⟩

private lemma liftParityMatrix_tssosParityExtMatrix_blockClosure {S B : Finset (σ →₀ ℕ)}
    (hB : PaperLib.MvPolynomial.IsMidpointClosed B) (h2 : ∀ γ ∈ B, 2 • γ ∈ S) :
    liftParityMatrix B (PaperLib.Matrix.blockClosure (tssosParityExtMatrix S B)) =
      PaperLib.Matrix.blockClosure (tssosSupportExtMatrix S B) := by
  ext β γ
  rw [liftParityMatrix_apply]
  refine (PaperLib.Matrix.blockClosure_proj_eq (tssosSupportExtMatrix S B)
    (tssosParityExtMatrix S B) (parityProj B) (surjective_parityProj B) (fun δ τ ↦ ?_)
    (fun u v huv ↦ ?_) β γ).symm
  · rw [tssosParityExtMatrix_apply_eq_one_iff]
    constructor
    · rintro ⟨b, hb, c, hc, hbc⟩
      obtain ⟨hbB, hbpar⟩ := mem_paritySlice_iff.mp hb
      obtain ⟨hcB, hcpar⟩ := mem_paritySlice_iff.mp hc
      exact ⟨⟨b, hbB⟩, ⟨c, hcB⟩, Subtype.ext hbpar, Subtype.ext hcpar,
        (tssosSupportExtMatrix_apply_eq_one_iff S B _ _).mpr hbc⟩
    · rintro ⟨b, c, rfl, rfl, hbc⟩
      exact ⟨b.1, mem_paritySlice_iff.mpr ⟨b.2, rfl⟩, c.1, mem_paritySlice_iff.mpr ⟨c.2, rfl⟩,
        (tssosSupportExtMatrix_apply_eq_one_iff S B _ _).mp hbc⟩
  · right
    obtain ⟨w, hwB, hw⟩ :=
      (isMidpointClosed_iff.mp hB) u.1 u.2 v.1 v.2 (congrArg Subtype.val huv)
    exact Relation.TransGen.single ((PaperLib.Matrix.adjRel_iff _ _ _).mpr
      ((tssosSupportExtMatrix_apply_eq_one_iff S B u v).mpr (hw ▸ h2 w hwB)))

/-- **Equivalence between unconstrained three-step and two-step TSSOS** (`IsMidpointClosed B`):
for any midpoint-closed finite basis `B`, the parity-based three-step iteration maintains exact
equality of supports at every `k : ℕ` and lifts to the exact two-step matrix
`tssosUnconMatrix A B k` for all `k ≥ 1`. -/
theorem liftParityMatrix_tssosParityUnconMatrix_eq (A B : Finset (σ →₀ ℕ))
    (hB : PaperLib.MvPolynomial.IsMidpointClosed B) :
    (∀ k : ℕ, tssosParityUnconSupp A B k = tssosUnconSupp A B k) ∧
      (∀ k : ℕ, 1 ≤ k →
        liftParityMatrix B (tssosParityUnconMatrix A B k) = tssosUnconMatrix A B k) := by
  have hsupp : ∀ k : ℕ, tssosParityUnconSupp A B k = tssosUnconSupp A B k := by
    intro k
    induction k with
    | zero => rw [tssosParityUnconSupp_zero, tssosUnconSupp_zero]
    | succ k ih =>
      rw [tssosParityUnconSupp_succ, tssosUnconSupp_succ,
        tssosParityNextSupport_eq_tssosNextSupport_liftParityMatrix,
        tssosParityUnconMatrix_succ, ih, tssosUnconMatrix_succ,
        liftParityMatrix_tssosParityExtMatrix_blockClosure hB
          fun γ hγ ↦ two_nsmul_mem_tssosUnconSupp A B k hγ]
  refine ⟨hsupp, fun k hk ↦ ?_⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [tssosParityUnconMatrix_succ, hsupp k', tssosUnconMatrix_succ]
  exact liftParityMatrix_tssosParityExtMatrix_blockClosure hB
    fun γ hγ ↦ two_nsmul_mem_tssosUnconSupp A B k' hγ

/-- Specialization of `liftParityMatrix_tssosParityUnconMatrix_eq` to the standard bounded-degree
basis `boundedDegreeFinset σ d`. -/
theorem liftParityMatrix_tssosParityUnconMatrix_boundedDegree_eq [Fintype σ]
    (A : Finset (σ →₀ ℕ)) (d : ℕ) :
    (∀ k : ℕ,
        tssosParityUnconSupp A (boundedDegreeFinset σ d) k =
          tssosUnconSupp A (boundedDegreeFinset σ d) k) ∧
      (∀ k : ℕ, 1 ≤ k →
        liftParityMatrix (boundedDegreeFinset σ d)
          (tssosParityUnconMatrix A (boundedDegreeFinset σ d) k) =
          tssosUnconMatrix A (boundedDegreeFinset σ d) k) :=
  liftParityMatrix_tssosParityUnconMatrix_eq A (boundedDegreeFinset σ d)
    (isMidpointClosed_boundedDegreeFinset σ d)

/-- Specialization of `liftParityMatrix_tssosParityUnconMatrix_eq` to the Newton polytope basis
`newtonPolytopeBasis f`. -/
theorem liftParityMatrix_tssosParityUnconMatrix_newtonPolytope_eq [Fintype σ]
    (A : Finset (σ →₀ ℕ)) (f : MvPolynomial σ ℝ) :
    (∀ k : ℕ,
        tssosParityUnconSupp A (newtonPolytopeBasis f) k =
          tssosUnconSupp A (newtonPolytopeBasis f) k) ∧
      (∀ k : ℕ, 1 ≤ k →
        liftParityMatrix (newtonPolytopeBasis f)
          (tssosParityUnconMatrix A (newtonPolytopeBasis f) k) =
          tssosUnconMatrix A (newtonPolytopeBasis f) k) :=
  liftParityMatrix_tssosParityUnconMatrix_eq A (newtonPolytopeBasis f)
    (isMidpointClosed_newtonPolytopeBasis f)

end UnconstrainedParity

/-! ### Constrained three-step parity reformulation and sharp hypotheses -/

section ConstrainedParity

/-- Parity-indexed support-extension matrix `C^{(j,k)}` for constrained TSSOS: entry `(δ, τ)` is
`1` iff `(supp(g_j) + B_δ + B_τ) ∩ U ≠ ∅`. -/
noncomputable def tssosParityConExtMatrix {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B U : Finset (σ →₀ ℕ)) (j : Fin (m + 1)) :
    Matrix (parityImage B) (parityImage B) ℝ := by
  classical
  exact Matrix.of fun δ τ ↦
    if ∃ α ∈ (conPolyExt g j).support,
        ∃ β ∈ paritySlice B δ.1, ∃ γ ∈ paritySlice B τ.1, α + β + γ ∈ U then 1 else 0

/-- Entry evaluation formula for `PaperLib.Optimization.SumOfSquares.tssosParityConExtMatrix`. -/
@[grind =] lemma tssosParityConExtMatrix_apply {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B U : Finset (σ →₀ ℕ)) (j : Fin (m + 1))
    (δ τ : parityImage B) :
    tssosParityConExtMatrix g B U j δ τ = (by
      classical
      exact if ∃ α ∈ (conPolyExt g j).support,
          ∃ β ∈ paritySlice B δ.1, ∃ γ ∈ paritySlice B τ.1, α + β + γ ∈ U then 1 else 0) := by
  rfl

/-- Entry `(δ, τ)` of `tssosParityConExtMatrix g B U j` equals `1` iff
`(supp(g_j) + B_δ + B_τ) ∩ U ≠ ∅`. -/
theorem tssosParityConExtMatrix_apply_eq_one_iff {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B U : Finset (σ →₀ ℕ)) (j : Fin (m + 1))
    (δ τ : parityImage B) :
    tssosParityConExtMatrix g B U j δ τ = 1 ↔
      ∃ α ∈ (conPolyExt g j).support,
        ∃ β ∈ paritySlice B δ.1, ∃ γ ∈ paritySlice B τ.1, α + β + γ ∈ U := by
  classical
  simp only [tssosParityConExtMatrix_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Entry `(δ, τ)` of `tssosParityConExtMatrix g B U j` equals `0` iff
`(supp(g_j) + B_δ + B_τ) ∩ U = ∅`. -/
theorem tssosParityConExtMatrix_apply_eq_zero_iff {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B U : Finset (σ →₀ ℕ)) (j : Fin (m + 1))
    (δ τ : parityImage B) :
    tssosParityConExtMatrix g B U j δ τ = 0 ↔
      ¬ ∃ α ∈ (conPolyExt g j).support,
        ∃ β ∈ paritySlice B δ.1, ∃ γ ∈ paritySlice B τ.1, α + β + γ ∈ U := by
  classical
  simp only [tssosParityConExtMatrix_apply]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Every constrained parity support-extension matrix `tssosParityConExtMatrix g B U j` is
symmetric. -/
theorem isSymm_tssosParityConExtMatrix {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B U : Finset (σ →₀ ℕ)) (j : Fin (m + 1)) :
    (tssosParityConExtMatrix g B U j).IsSymm := by
  ext δ τ
  classical
  simp only [Matrix.transpose_apply, tssosParityConExtMatrix_apply]
  exact if_congr
    ⟨fun ⟨α, hα, β, hβ, γ, hγ, h⟩ ↦ ⟨α, hα, γ, hγ, β, hβ, add_right_comm α γ β ▸ h⟩,
      fun ⟨α, hα, γ, hγ, β, hβ, h⟩ ↦ ⟨α, hα, β, hβ, γ, hγ, add_right_comm α β γ ▸ h⟩⟩ rfl rfl

/-- Every constrained parity support-extension matrix `tssosParityConExtMatrix g B U j` is
binary. -/
theorem isBinaryMatrix_tssosParityConExtMatrix {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B U : Finset (σ →₀ ℕ)) (j : Fin (m + 1)) :
    PaperLib.UnitCommitment.IsBinaryMatrix (tssosParityConExtMatrix g B U j) := fun δ τ ↦ by
  classical
  simp only [tssosParityConExtMatrix_apply]
  split_ifs <;> simp

/-- Parity-level constrained support update `supp(g_j) + ⋃_{[Bmat]_{δ,τ}=1} (B_δ + B_τ)`. -/
noncomputable def tssosParityConNextSupp {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ))
    (Bpar : Matrix (parityImage B) (parityImage B) ℝ) (j : Fin (m + 1)) : Finset (σ →₀ ℕ) := by
  classical
  exact (conPolyExt g j).support.biUnion fun α ↦
    ((Finset.univ : Finset (parityImage B × parityImage B)).filter
      fun p ↦ Bpar p.1 p.2 = 1).biUnion fun p ↦
        (paritySlice B p.1.1).biUnion fun β ↦ (paritySlice B p.2.1).image fun γ ↦ α + β + γ

/-- Membership characterization for
`PaperLib.Optimization.SumOfSquares.tssosParityConNextSupp`. -/
@[grind =] theorem mem_tssosParityConNextSupp_iff {σ : Type*} {m : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {B : Finset (σ →₀ ℕ)}
    {Bpar : Matrix (parityImage B) (parityImage B) ℝ} {j : Fin (m + 1)} {η : σ →₀ ℕ} :
    η ∈ tssosParityConNextSupp g B Bpar j ↔
      ∃ α ∈ (conPolyExt g j).support, ∃ δ τ : parityImage B, Bpar δ τ = 1 ∧
        ∃ β ∈ paritySlice B δ.1, ∃ γ ∈ paritySlice B τ.1, α + β + γ = η := by
  classical
  simp only [tssosParityConNextSupp, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_image, Prod.exists]

/-- Equality between `tssosParityConNextSupp` and `tssosConNextSupp` on lifted matrices. -/
theorem tssosParityConNextSupp_eq_tssosConNextSupp_liftParityMatrix {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ))
    (M : Matrix (parityImage B) (parityImage B) ℝ) (j : Fin (m + 1)) :
    tssosParityConNextSupp g B M j = tssosConNextSupp g B (liftParityMatrix B M) j := by
  ext η; rw [mem_tssosParityConNextSupp_iff, mem_tssosConNextSupp_iff]; constructor
  · rintro ⟨α, hα, δ, τ, h1, β, hβ, γ, hγ, rfl⟩
    obtain ⟨hβB, hβpar⟩ := mem_paritySlice_iff.mp hβ
    obtain ⟨hγB, hγpar⟩ := mem_paritySlice_iff.mp hγ
    refine ⟨α, hα, ⟨β, hβB⟩, ⟨γ, hγB⟩, ?_, rfl⟩; rw [liftParityMatrix_apply]
    have hδ : parityProj B ⟨β, hβB⟩ = δ := Subtype.ext hβpar
    have hτ : parityProj B ⟨γ, hγB⟩ = τ := Subtype.ext hγpar
    rwa [hδ, hτ]
  · rintro ⟨α, hα, β, γ, h1, rfl⟩; rw [liftParityMatrix_apply] at h1
    exact ⟨α, hα, parityProj B β, parityProj B γ, h1, β.1,
      mem_paritySlice_iff.mpr ⟨β.2, rfl⟩, γ.1, mem_paritySlice_iff.mpr ⟨γ.2, rfl⟩, rfl⟩

/-- Coupled recursive state `(S_{j,dHat}^{(k)}, B^{(j,k)})_{j=0}^m` of the constrained
three-step parity TSSOS hierarchy. -/
noncomputable def tssosParityConState {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) :
    ℕ → ∀ j : Fin (m + 1),
      Finset (σ →₀ ℕ) ×
        Matrix (parityImage (conBasis g dHat j)) (parityImage (conBasis g dHat j)) ℝ
  | 0 => fun j ↦ (tssosConInitSupps f g dHat j, by classical exact 1)
  | k + 1 =>
    let prev := tssosParityConState f g dHat k
    let U := tssosConUnionSupp (fun i ↦ (prev i).1)
    fun j ↦
      let Bpar :=
        PaperLib.Matrix.blockClosure (tssosParityConExtMatrix g (conBasis g dHat j) U j)
      (tssosParityConNextSupp g (conBasis g dHat j) Bpar j, Bpar)

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosParityConState`. -/
theorem tssosParityConState_def {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    tssosParityConState f g dHat k j = match k with
      | 0 => (tssosConInitSupps f g dHat j, by classical exact 1)
      | k' + 1 =>
        let prev := tssosParityConState f g dHat k'
        let U := tssosConUnionSupp (fun i ↦ (prev i).1)
        let Bpar :=
          PaperLib.Matrix.blockClosure (tssosParityConExtMatrix g (conBasis g dHat j) U j)
        (tssosParityConNextSupp g (conBasis g dHat j) Bpar j, Bpar) := by cases k <;> rfl

/-- Step-`k` support `S_{j,dHat}^{(k)}` of the constrained three-step parity TSSOS hierarchy. -/
noncomputable def tssosParityConSupp {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    Finset (σ →₀ ℕ) :=
  (tssosParityConState f g dHat k j).1

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosParityConSupp`. -/
theorem tssosParityConSupp_def {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    tssosParityConSupp f g dHat k j = (tssosParityConState f g dHat k j).1 := by rfl

/-- Step-`k` parity block-closure matrix `B^{(j,k)}` of the constrained three-step parity TSSOS
hierarchy. -/
noncomputable def tssosParityConMatrix {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    Matrix (parityImage (conBasis g dHat j)) (parityImage (conBasis g dHat j)) ℝ :=
  (tssosParityConState f g dHat k j).2

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosParityConMatrix`. -/
theorem tssosParityConMatrix_def {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    tssosParityConMatrix f g dHat k j = (tssosParityConState f g dHat k j).2 := by rfl

@[simp] lemma tssosParityConSupp_zero {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) (j : Fin (m + 1)) :
    tssosParityConSupp f g dHat 0 j = tssosConInitSupps f g dHat j := by rfl

@[simp] lemma tssosParityConMatrix_zero {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) (j : Fin (m + 1)) :
    tssosParityConMatrix f g dHat 0 j = by classical exact 1 := by rfl

lemma blockClosure_tssosParityConMatrix {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    tssosParityConMatrix f g dHat (k + 1) j =
      PaperLib.Matrix.blockClosure
        (tssosParityConExtMatrix g (conBasis g dHat j)
          (tssosConUnionSupp (tssosParityConSupp f g dHat k)) j) := by rfl

lemma tssosParityConSupp_succ {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    tssosParityConSupp f g dHat (k + 1) j =
      tssosParityConNextSupp g (conBasis g dHat j)
        (tssosParityConMatrix f g dHat (k + 1) j) j := by rfl

/-- Every constrained parity matrix `tssosParityConMatrix f g dHat k j` is symmetric. -/
theorem isSymm_tssosParityConMatrix {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    (tssosParityConMatrix f g dHat k j).IsSymm := by
  cases k with
  | zero => rw [tssosParityConMatrix_zero]; classical exact Matrix.isSymm_one
  | succ k =>
    rw [blockClosure_tssosParityConMatrix]
    exact PaperLib.Matrix.isSymm_blockClosure (isSymm_tssosParityConExtMatrix g _ _ j)

/-- Every constrained parity matrix `tssosParityConMatrix f g dHat k j` is binary. -/
theorem isBinaryMatrix_tssosParityConMatrix {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    PaperLib.UnitCommitment.IsBinaryMatrix (tssosParityConMatrix f g dHat k j) := by
  cases k with
  | zero =>
    intro δ τ; rw [tssosParityConMatrix_zero]; classical
    by_cases h : δ = τ
    · right; subst h; exact Matrix.one_apply_eq δ
    · left; exact Matrix.one_apply_ne h
  | succ k =>
    rw [blockClosure_tssosParityConMatrix]; exact PaperLib.Matrix.isBinaryMatrix_blockClosure _

/-- Sharp condition guaranteeing that every parity slice of every constraint basis
`conBasis g dHat i.succ` (`i : Fin m`) forms a single connected component (or singleton) in the
constrained TSSOS adjacency graph: for each `i : Fin m`, either `dHat - d_i ≤ 1`, or
`dHat - d_i ≥ Fintype.card σ`, or `supp(g i)` contains an even-parity exponent vector. -/
def IsSharpParityConstrained {σ : Type*} [Fintype σ] {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) : Prop :=
  ∀ i : Fin m,
    dHat - polyHalfDegree (g i) ≤ 1 ∨
      Fintype.card σ ≤ dHat - polyHalfDegree (g i) ∨
      ∃ α ∈ (g i).support, parityType α = 0

/-- Definitional formula for
`PaperLib.Optimization.SumOfSquares.IsSharpParityConstrained`. -/
theorem isSharpParityConstrained_def {σ : Type*} [Fintype σ] {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) :
    IsSharpParityConstrained g dHat =
      (∀ i : Fin m,
        dHat - polyHalfDegree (g i) ≤ 1 ∨
          Fintype.card σ ≤ dHat - polyHalfDegree (g i) ∨
          ∃ α ∈ (g i).support, parityType α = 0) := by rfl

/-- Characterization of `PaperLib.Optimization.SumOfSquares.IsSharpParityConstrained`. -/
@[grind =] theorem isSharpParityConstrained_iff {σ : Type*} [Fintype σ] {m : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {dHat : ℕ} :
    IsSharpParityConstrained g dHat ↔
      ∀ i : Fin m,
        dHat - polyHalfDegree (g i) ≤ 1 ∨
          Fintype.card σ ≤ dHat - polyHalfDegree (g i) ∨
          ∃ α ∈ (g i).support, parityType α = 0 := by exact Iff.rfl

private lemma eq_of_degree_le_one_of_parityType_eq {σ : Type*} {a b : σ →₀ ℕ}
    (ha : a.degree ≤ 1) (hb : b.degree ≤ 1) (hpar : parityType a = parityType b) : a = b := by
  classical
  have hsingle : ∀ u : σ →₀ ℕ, u.degree ≤ 1 →
      u = 0 ∨ ∃ s : σ, u = Finsupp.single s 1 := by
    intro u hu
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · have hex : ∃ s : σ, u s ≠ 0 := by
        by_contra hno; push Not at hno; exact hu0 (Finsupp.ext hno)
      obtain ⟨s, hs⟩ := hex
      have hs_le : u s ≤ u.degree :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs)
      have hs1 : u s = 1 := by omega
      right
      refine ⟨s, Finsupp.ext fun t ↦ ?_⟩
      by_cases hts : t = s
      · subst hts; simp [hs1]
      · have hu_le : ∑ x ∈ ({t, s} : Finset σ), u x ≤ u.degree := by
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ u x)
            (Finset.inter_subset_left (s₁ := u.support) (s₂ := ({t, s} : Finset σ)))
            (fun _ _ _ ↦ Nat.zero_le _)
          have hinter : ∑ x ∈ u.support ∩ ({t, s} : Finset σ), u x =
              ∑ x ∈ ({t, s} : Finset σ), u x :=
            Finset.sum_subset Finset.inter_subset_right fun x hxs hx ↦ by
              rw [Finset.mem_inter, not_and] at hx
              exact Finsupp.notMem_support_iff.mp fun hs' ↦ hx hs' hxs
          change ∑ x ∈ ({t, s} : Finset σ), u x ≤ ∑ x ∈ u.support, u x
          rw [← hinter]; exact hsub
        rw [Finset.sum_pair hts] at hu_le
        have hut0 : u t = 0 := by omega
        simp [hut0, Finsupp.single_eq_of_ne hts]
  rcases hsingle a ha with rfl | ⟨sa, rfl⟩ <;> rcases hsingle b hb with rfl | ⟨sb, rfl⟩
  · rfl
  · exfalso
    have hsb := congrFun hpar sb
    simp only [parityType_apply, Finsupp.zero_apply, Nat.cast_zero, Finsupp.single_eq_same,
      Nat.cast_one] at hsb
    exact zero_ne_one hsb
  · exfalso
    have hsa := congrFun hpar sa
    simp only [parityType_apply, Finsupp.single_eq_same, Nat.cast_one, Finsupp.zero_apply,
      Nat.cast_zero] at hsa
    exact one_ne_zero hsa
  · by_cases hEq : sa = sb
    · subst hEq; rfl
    · exfalso
      have hsa := congrFun hpar sa
      simp [parityType_apply, Finsupp.single_eq_of_ne hEq] at hsa

private lemma two_nsmul_basis_subset_tssosConUnionSupp {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ)
    {γ : σ →₀ ℕ} (hγ : γ.degree ≤ dHat) :
    2 • γ ∈ tssosConUnionSupp (tssosConSupp f g dHat k) :=
  subset_tssosConUnionSupp _ 0
    (two_nsmul_mem_tssosConSupp_zero f g dHat k
      ((conBasis_zero g dHat).symm ▸ mem_boundedDegreeFinset_iff.mpr hγ))

private lemma liftParityMatrix_tssosParityCon_step_eq {σ : Type*} [Fintype σ] {m : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ} {dHat k : ℕ}
    (hcond : IsSharpParityConstrained g dHat) (j : Fin (m + 1)) :
    liftParityMatrix (conBasis g dHat j)
        (PaperLib.Matrix.blockClosure (tssosParityConExtMatrix g (conBasis g dHat j)
          (tssosConUnionSupp (tssosConSupp f g dHat k)) j)) =
      PaperLib.Matrix.blockClosure (tssosConExtMatrix g (conBasis g dHat j)
        (tssosConUnionSupp (tssosConSupp f g dHat k)) j) := by
  let B := conBasis g dHat j
  let U := tssosConUnionSupp (tssosConSupp f g dHat k)
  by_cases hgj : conPolyExt g j = 0
  · have hleft0 : tssosParityConExtMatrix g B U j = 0 := by
      ext δ τ; rw [Matrix.zero_apply, tssosParityConExtMatrix_apply_eq_zero_iff]
      rintro ⟨α, hα, -⟩
      rw [hgj, _root_.MvPolynomial.support_zero] at hα
      exact Finset.notMem_empty α hα
    have hright0 : tssosConExtMatrix g B U j = 0 := by
      ext β γ; rw [Matrix.zero_apply, tssosConExtMatrix_apply_eq_zero_iff]
      rintro ⟨α, hα, -⟩
      rw [hgj, _root_.MvPolynomial.support_zero] at hα
      exact Finset.notMem_empty α hα
    have hbc0_par :
        PaperLib.Matrix.blockClosure (0 : Matrix (parityImage B) (parityImage B) ℝ) = 0 :=
      PaperLib.Matrix.blockClosure_eq_of_isBinaryMatrix_trans (fun _ _ ↦ Or.inl rfl)
        (fun _ _ _ h1 _ ↦ by simp at h1)
    have hbc0_A : PaperLib.Matrix.blockClosure (0 : Matrix B B ℝ) = 0 :=
      PaperLib.Matrix.blockClosure_eq_of_isBinaryMatrix_trans (fun _ _ ↦ Or.inl rfl)
        (fun _ _ _ h1 _ ↦ by simp at h1)
    rw [hleft0, hright0, hbc0_par, hbc0_A]; ext β γ; rfl
  · have hgj_ne : (conPolyExt g j).support.Nonempty :=
      _root_.MvPolynomial.support_nonempty.mpr hgj
    ext β γ
    rw [liftParityMatrix_apply]
    refine (PaperLib.Matrix.blockClosure_proj_eq (tssosConExtMatrix g B U j)
      (tssosParityConExtMatrix g B U j) (parityProj B) (surjective_parityProj B)
      (fun δ τ ↦ ?_) (fun u v huv ↦ ?_) β γ).symm
    · rw [tssosParityConExtMatrix_apply_eq_one_iff]
      constructor
      · rintro ⟨α, hα, b, hb, c, hc, hmem⟩
        obtain ⟨hbB, hbpar⟩ := mem_paritySlice_iff.mp hb
        obtain ⟨hcB, hcpar⟩ := mem_paritySlice_iff.mp hc
        exact ⟨⟨b, hbB⟩, ⟨c, hcB⟩, Subtype.ext hbpar, Subtype.ext hcpar,
          (tssosConExtMatrix_apply_eq_one_iff g B U j _ _).mpr ⟨α, hα, hmem⟩⟩
      · rintro ⟨b, c, rfl, rfl, h1⟩
        obtain ⟨α, hα, hmem⟩ := (tssosConExtMatrix_apply_eq_one_iff g B U j b c).mp h1
        exact ⟨α, hα, b.1, mem_paritySlice_iff.mpr ⟨b.2, rfl⟩,
          c.1, mem_paritySlice_iff.mpr ⟨c.2, rfl⟩, hmem⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · right
        have hu : u.1 ∈ boundedDegreeFinset σ dHat := conBasis_zero g dHat ▸ u.2
        have hv : v.1 ∈ boundedDegreeFinset σ dHat := conBasis_zero g dHat ▸ v.2
        have hpar : parityType u.1 = parityType v.1 := congrArg Subtype.val huv
        obtain ⟨w, hwB, hw⟩ :=
          (isMidpointClosed_iff.mp (isMidpointClosed_boundedDegreeFinset σ dHat))
            u.1 hu v.1 hv hpar
        have h0supp : (0 : σ →₀ ℕ) ∈ (conPolyExt g 0).support := by simp
        have h2w : 2 • w ∈ U := two_nsmul_basis_subset_tssosConUnionSupp f g dHat k
          (mem_boundedDegreeFinset_iff.mp hwB)
        exact Relation.TransGen.single ((PaperLib.Matrix.adjRel_iff _ _ _).mpr
          ((tssosConExtMatrix_apply_eq_one_iff g B U 0 u v).mpr
            ⟨0, h0supp, by rw [zero_add, hw]; exact h2w⟩))
      · have hgi_ne : g i ≠ 0 := fun h0 ↦ hgj (by simp [h0])
        rcases hcond i with hdeg_le | hcard_le | ⟨α, hα, hαpar⟩
        · left
          refine Subtype.ext (eq_of_degree_le_one_of_parityType_eq ?_ ?_ (congrArg Subtype.val huv))
          · exact (mem_conBasis_iff.mp u.2).trans (by simpa using hdeg_le)
          · exact (mem_conBasis_iff.mp v.2).trans (by simpa using hdeg_le)
        · by_cases hσ : Fintype.card σ = 0
          · left
            have hEmpty : IsEmpty σ := Fintype.card_eq_zero_iff.mp hσ
            exact Subtype.ext (Finsupp.ext fun s ↦ isEmptyElim s)
          · right
            have hdi_le : polyHalfDegree (g i) ≤ dHat := by omega
            obtain ⟨α, hα⟩ := _root_.MvPolynomial.support_nonempty.mpr hgi_ne
            have hα' : α ∈ (conPolyExt g i.succ).support := by simpa using hα
            let η : σ →₀ ℕ :=
              Finsupp.equivFunOnFinite.symm fun s ↦ (parityType u.1 s + parityType α s).val
            have hη_coord : ∀ s : σ, η s = (parityType u.1 s + parityType α s).val := fun s ↦ rfl
            have hη_deg : η.degree ≤ dHat - polyHalfDegree (g i) := by
              calc η.degree = ∑ s : σ, η s := Finsupp.sum_fintype η (fun _ e ↦ e) (fun _ ↦ rfl)
                _ ≤ ∑ _s : σ, 1 := Finset.sum_le_sum fun s _ ↦ by
                    have hlt : (parityType u.1 s + parityType α s).val < 2 := ZMod.val_lt _
                    rw [hη_coord s]; omega
                _ = Fintype.card σ := by simp
                _ ≤ dHat - polyHalfDegree (g i) := hcard_le
            have hη_mem : η ∈ conBasis g dHat i.succ :=
              (conBasis_succ g dHat i).symm ▸ mem_boundedDegreeFinset_iff.mpr hη_deg
            have h_edge : ∀ w : conBasis g dHat i.succ, parityType w.1 = parityType u.1 →
                α + w.1 + η ∈ U := fun w hwpar ↦ by
              have hsum_par : parityType (α + w.1 + η) = 0 := by
                ext s
                simp only [parityType_apply, Finsupp.coe_add, Pi.add_apply, Nat.cast_add,
                  Pi.zero_apply, hη_coord s, ZMod.natCast_zmod_val]
                have hw' : (w.1 s : ZMod 2) = (u.1 s : ZMod 2) := by
                  simpa only [parityType_apply] using congrFun hwpar s
                rw [hw']
                have h2x : ∀ x : ZMod 2, x + x = 0 := by decide
                calc (α s : ZMod 2) + (u.1 s : ZMod 2) + ((u.1 s : ZMod 2) + (α s : ZMod 2))
                    = ((α s : ZMod 2) + (u.1 s : ZMod 2)) +
                        ((α s : ZMod 2) + (u.1 s : ZMod 2)) := by ring
                  _ = 0 := h2x _
              obtain ⟨γ, hγ⟩ := parityType_eq_iff_exists_two_mul_aux hsum_par
              have hα_deg : α.degree ≤ 2 * polyHalfDegree (g i) :=
                (_root_.MvPolynomial.le_totalDegree hα).trans
                  (totalDegree_le_two_mul_polyHalfDegree _)
              have hw_deg : w.1.degree ≤ dHat - polyHalfDegree (g i) := by
                have := mem_conBasis_iff.mp w.2; simpa using this
              have hγ_deg : γ.degree ≤ dHat := by
                have hd := congrArg Finsupp.degree hγ
                rw [two_nsmul, map_add, map_add, map_add] at hd
                omega
              rw [hγ]; exact two_nsmul_basis_subset_tssosConUnionSupp f g dHat k hγ_deg
            have h1 : tssosConExtMatrix g B U i.succ u ⟨η, hη_mem⟩ = 1 :=
              (tssosConExtMatrix_apply_eq_one_iff g B U i.succ u ⟨η, hη_mem⟩).mpr
                ⟨α, hα', h_edge u rfl⟩
            have h2 : tssosConExtMatrix g B U i.succ ⟨η, hη_mem⟩ v = 1 :=
              (tssosConExtMatrix_apply_eq_one_iff g B U i.succ ⟨η, hη_mem⟩ v).mpr
                ⟨α, hα', by
                  rw [add_right_comm α η v.1]; exact h_edge v (congrArg Subtype.val huv).symm⟩
            exact (Relation.TransGen.single ((PaperLib.Matrix.adjRel_iff _ _ _).mpr h1)).tail
              ((PaperLib.Matrix.adjRel_iff _ _ _).mpr h2)
        · by_cases hdi_le : polyHalfDegree (g i) ≤ dHat
          · right
            have hα' : α ∈ (conPolyExt g i.succ).support := by simpa using hα
            have hsum_par : parityType (α + u.1 + v.1) = 0 := by
              have huv' : parityType u.1 = parityType v.1 := congrArg Subtype.val huv
              rw [parityType_add, parityType_add, hαpar, zero_add, huv']
              ext s
              have h2x : ∀ x : ZMod 2, x + x = 0 := by decide
              exact h2x (parityType v.1 s)
            obtain ⟨γ, hγ⟩ := parityType_eq_iff_exists_two_mul_aux hsum_par
            have hα_deg : α.degree ≤ 2 * polyHalfDegree (g i) :=
              (_root_.MvPolynomial.le_totalDegree hα).trans
                (totalDegree_le_two_mul_polyHalfDegree _)
            have hu_deg : u.1.degree ≤ dHat - polyHalfDegree (g i) := by
              have := mem_conBasis_iff.mp u.2; simpa using this
            have hv_deg : v.1.degree ≤ dHat - polyHalfDegree (g i) := by
              have := mem_conBasis_iff.mp v.2; simpa using this
            have hγ_deg : γ.degree ≤ dHat := by
              have hd := congrArg Finsupp.degree hγ
              rw [two_nsmul, map_add, map_add, map_add] at hd
              omega
            exact Relation.TransGen.single ((PaperLib.Matrix.adjRel_iff _ _ _).mpr
              ((tssosConExtMatrix_apply_eq_one_iff g B U i.succ u v).mpr
                ⟨α, hα', hγ ▸ two_nsmul_basis_subset_tssosConUnionSupp f g dHat k hγ_deg⟩))
          · left
            have hu_deg : u.1.degree ≤ 1 := by
              have := mem_conBasis_iff.mp u.2; simp only [conPolyExt_succ] at this; omega
            have hv_deg : v.1.degree ≤ 1 := by
              have := mem_conBasis_iff.mp v.2; simp only [conPolyExt_succ] at this; omega
            exact Subtype.ext
              (eq_of_degree_le_one_of_parityType_eq hu_deg hv_deg (congrArg Subtype.val huv))
where
  parityType_eq_iff_exists_two_mul_aux {α : σ →₀ ℕ} (hpar : parityType α = 0) :
      ∃ γ : σ →₀ ℕ, α = 2 • γ := by
    have h0 := parityType_eq_iff_exists_two_nsmul (α := α) (β := 0) |>.mp
      (hpar.trans parityType_zero.symm)
    simpa only [add_zero] using h0

/-- **Sharp equivalence between constrained three-step and two-step TSSOS**: under
`IsSharpParityConstrained g dHat` (for each constraint `g_i`, either `dHat - d_i ≤ 1`, or
`dHat - d_i ≥ Fintype.card σ`, or `supp(g_i)` contains an even-parity exponent), the constrained
three-step parity hierarchy matches `tssosConSupp` at every step `k` and lifts to `tssosConMatrix`
for all `k ≥ 1` and all `j`. -/
theorem tssosParityCon_eq_of_isSharpParityConstrained {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ)
    (hcond : IsSharpParityConstrained g dHat) :
    (∀ k : ℕ, ∀ j : Fin (m + 1),
        tssosParityConSupp f g dHat k j = tssosConSupp f g dHat k j) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ j : Fin (m + 1),
        liftParityMatrix (conBasis g dHat j) (tssosParityConMatrix f g dHat k j) =
          tssosConMatrix f g dHat k j) := by
  have hsupp : ∀ k : ℕ, ∀ j : Fin (m + 1),
      tssosParityConSupp f g dHat k j = tssosConSupp f g dHat k j := by
    intro k
    induction k with
    | zero => intro j; rw [tssosParityConSupp_zero, tssosConSupp_zero]
    | succ k ih =>
      intro j
      have hU : tssosConUnionSupp (tssosParityConSupp f g dHat k) =
          tssosConUnionSupp (tssosConSupp f g dHat k) := by
        ext α; simp only [mem_tssosConUnionSupp_iff]; exact exists_congr fun i ↦ by rw [ih i]
      rw [tssosParityConSupp_succ, tssosConSupp_succ,
        tssosParityConNextSupp_eq_tssosConNextSupp_liftParityMatrix,
        blockClosure_tssosParityConMatrix, hU, blockClosure_tssosConMatrix,
        liftParityMatrix_tssosParityCon_step_eq hcond j]
  refine ⟨hsupp, fun k hk j ↦ ?_⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hU : tssosConUnionSupp (tssosParityConSupp f g dHat k') =
      tssosConUnionSupp (tssosConSupp f g dHat k') := by
    ext α; simp only [mem_tssosConUnionSupp_iff]; exact exists_congr fun i ↦ by rw [hsupp k' i]
  rw [blockClosure_tssosParityConMatrix, hU, blockClosure_tssosConMatrix]
  exact liftParityMatrix_tssosParityCon_step_eq hcond j

end ConstrainedParity

end PaperLib.Optimization.SumOfSquares

/-! ### Cardinality formulas for bounded-degree bases and parity images -/

namespace PaperLib.MvPolynomial

section CardinalityBounds

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

/-- Membership characterization for `parityImage (boundedDegreeFinset σ d)`: a parity vector `δ`
lies in `(ℕ_d^σ)_2` if and only if at most `d` coordinates of `δ` equal `1`. -/
theorem mem_parityImage_boundedDegreeFinset_iff {σ : Type*} [Fintype σ] {d : ℕ}
    {δ : σ → ZMod 2} :
    δ ∈ parityImage (boundedDegreeFinset σ d) ↔
      (by classical exact (Finset.univ.filter fun i : σ ↦ δ i = 1).card) ≤ d := by
  classical
  rw [mem_parityImage_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hα_deg : α.degree ≤ d := mem_boundedDegreeFinset_iff.mp hα
    calc (Finset.univ.filter fun i : σ ↦ parityType α i = 1).card
        = ∑ _i ∈ Finset.univ.filter (fun i : σ ↦ parityType α i = 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : σ ↦ parityType α i = 1), α i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi1 : (α i : ZMod 2) = 1 := by
            simpa only [parityType_apply] using (Finset.mem_filter.mp hi).2
          have hmod : α i % 2 = 1 :=
            (ZMod.natCast_eq_natCast_iff' (α i) 1 2).mp (by simpa using hi1)
          omega
      _ ≤ ∑ i : σ, α i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = α.degree := (Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)).symm
      _ ≤ d := hα_deg
  · intro hcard
    let s : Finset σ := Finset.univ.filter fun i : σ ↦ δ i = 1
    let α : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : σ ↦ if i ∈ s then 1 else 0
    refine ⟨α, mem_boundedDegreeFinset_iff.mpr ?_, ?_⟩
    · calc α.degree = ∑ i : σ, α i := Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)
        _ = ∑ i : σ, (if i ∈ s then 1 else 0) := rfl
        _ = s.card := by simp
        _ ≤ d := hcard
    · ext i
      simp only [parityType_apply]
      change ((if i ∈ s then (1 : ℕ) else 0 : ℕ) : ZMod 2) = δ i
      rcases zmod_two_eq_zero_or_one (δ i) with h0 | h1
      · have hnot : i ∉ s := fun hi ↦ zero_ne_one (h0.symm.trans (Finset.mem_filter.mp hi).2)
        simp [h0, hnot]
      · have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        simp [h1, hmem]

/-- Exact cardinality of `boundedDegreeFinset σ d`: `|ℕ_d^σ| = Nat.choose (d + |σ|) |σ|`. -/
theorem card_boundedDegreeFinset (σ : Type*) [Fintype σ] (d : ℕ) :
    (boundedDegreeFinset σ d).card = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let emb : Optimization.SumOfSquares.BoundedDegreeIndex σ d ↪ (σ →₀ ℕ) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have hset : boundedDegreeFinset σ d =
      (Finset.univ : Finset (Optimization.SumOfSquares.BoundedDegreeIndex σ d)).map emb := by
    ext α; simp [mem_boundedDegreeFinset_iff, emb]
  rw [hset, Finset.card_map, Finset.card_univ, Optimization.SumOfSquares.card_boundedDegreeIndex]

/-- Exact cardinality of `(ℕ_d^σ)_2`: `|(ℕ_d^σ)_2| = ∑ r ≤ min d |σ|, Nat.choose |σ| r`. -/
theorem card_parityImage_boundedDegreeFinset (σ : Type*) [Fintype σ] (d : ℕ) :
    (parityImage (boundedDegreeFinset σ d)).card =
      ∑ r ∈ Finset.range (min d (Fintype.card σ) + 1), (Fintype.card σ).choose r := by
  classical
  let f : Finset σ → (σ → ZMod 2) := fun s i ↦ if i ∈ s then 1 else 0
  have hinj : Function.Injective f := by
    intro s₁ s₂ heq; ext i
    have hi := congrFun heq i
    by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp [f, h1, h2] at hi ⊢
  let U : Finset (Finset σ) :=
    (Finset.range (min d (Fintype.card σ) + 1)).biUnion fun r ↦
      (Finset.univ : Finset σ).powersetCard r
  have himage : parityImage (boundedDegreeFinset σ d) = U.image f := by
    ext δ
    rw [mem_parityImage_boundedDegreeFinset_iff, Finset.mem_image]
    constructor
    · intro hcard
      let s : Finset σ := Finset.univ.filter fun i : σ ↦ δ i = 1
      have hs_le_n : s.card ≤ Fintype.card σ := Finset.card_filter_le _ _
      have hs_lt : s.card < min d (Fintype.card σ) + 1 :=
        Nat.lt_succ_of_le (le_min hcard hs_le_n)
      refine ⟨s, Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_range.mpr hs_lt,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩, ?_⟩
      ext i
      rcases zmod_two_eq_zero_or_one (δ i) with h0 | h1
      · have hnot : i ∉ s := fun hi ↦ zero_ne_one (h0.symm.trans (Finset.mem_filter.mp hi).2)
        simp [f, h0, hnot]
      · have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        simp [f, h1, hmem]
    · rintro ⟨s, hs, rfl⟩
      rw [Finset.mem_biUnion] at hs
      obtain ⟨r, hr, hsr⟩ := hs
      rw [Finset.mem_powersetCard] at hsr
      have hflt : (Finset.univ.filter fun i : σ ↦ f s i = 1) = s := by ext i; simp [f]
      rw [hflt, hsr.2]
      exact (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans (min_le_left _ _)
  have hdisj : Set.Pairwise (Finset.range (min d (Fintype.card σ) + 1) : Set ℕ) fun r₁ r₂ ↦
      Disjoint ((Finset.univ : Finset σ).powersetCard r₁)
        ((Finset.univ : Finset σ).powersetCard r₂) := by
    intro r₁ _ r₂ _ hne
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    exact hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  rw [himage, Finset.card_image_of_injective _ hinj, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.card_powersetCard, Finset.card_univ]

/-- For `n = 8` and `d = 4`, `boundedDegreeFinset (Fin 8) 4` has cardinality `495`. -/
theorem card_boundedDegreeFinset_finEight_four :
    (boundedDegreeFinset (Fin 8) 4).card = 495 := by
  rw [card_boundedDegreeFinset, Fintype.card_fin]; norm_num [Nat.choose]

/-- For `n = 8` and `d = 4`, `parityImage (boundedDegreeFinset (Fin 8) 4)` has cardinality `163`.
-/
theorem card_parityImage_boundedDegreeFinset_finEight_four :
    (parityImage (boundedDegreeFinset (Fin 8) 4)).card = 163 := by
  rw [card_parityImage_boundedDegreeFinset, Fintype.card_fin]
  norm_num [Finset.sum_range_succ, Nat.choose]

end CardinalityBounds

end PaperLib.MvPolynomial

/-! ### Non-vacuity and sharpness witnesses -/

namespace PaperLib.Optimization.SumOfSquares

section Witnesses

/-- Positive `Fin 2` non-vacuity witness: on `f = X 0 ^ 4 + X 1 ^ 4 + 1` with standard quartic
basis `boundedDegreeFinset (Fin 2) 2`, the three-step parity matrix `tssosParityUnconMatrix A B 1`
lifts strictly to `tssosUnconMatrix A B 1`, reduces dimension from `6` monomials to `4` parity
vectors, and agrees with `tssosUnconMatrix` at every step `k ≥ 1`. -/
private theorem tssosParity_finTwo_witness :
    let f : MvPolynomial (Fin 2) ℝ := X 0 ^ 4 + X 1 ^ 4 + 1
    let B : Finset (Fin 2 →₀ ℕ) := boundedDegreeFinset (Fin 2) 2
    let A : Finset (Fin 2 →₀ ℕ) := insert 0 f.support
    B.card = 6 ∧
      (parityImage B).card = 4 ∧
      (∀ k : ℕ, 1 ≤ k →
        liftParityMatrix B (tssosParityUnconMatrix A B k) = tssosUnconMatrix A B k) ∧
      (tssosParityUnconMatrix A B 1).PosSemidef := by
  intro f B A
  have hB : B.card = 6 := by rw [card_boundedDegreeFinset, Fintype.card_fin]; norm_num [Nat.choose]
  have hP : (parityImage B).card = 4 := by
    rw [card_parityImage_boundedDegreeFinset, Fintype.card_fin]
    norm_num [Finset.sum_range_succ, Nat.choose]
  exact ⟨hB, hP, (liftParityMatrix_tssosParityUnconMatrix_boundedDegree_eq A 2).2,
    posSemidef_tssosParityUnconMatrix A B 1⟩

/-- Sharpness witness for `PaperLib.MvPolynomial.IsMidpointClosed` in unconstrained parity
equivalence: for `B = {0, Finsupp.single (0 : Fin 1) 2}` (not midpoint-closed) and `A = ∅`,
`liftParityMatrix B (tssosParityUnconMatrix A B 1)` differs from `tssosUnconMatrix A B 1` at
`(0, e2)`. -/
theorem not_liftParityMatrix_tssosParityUnconMatrix_eq_finOne :
    let e2 : Fin 1 →₀ ℕ := Finsupp.single 0 2
    let B : Finset (Fin 1 →₀ ℕ) := {0, e2}
    ¬ PaperLib.MvPolynomial.IsMidpointClosed B ∧
      liftParityMatrix B (tssosParityUnconMatrix ∅ B 1) ≠ tssosUnconMatrix ∅ B 1 := by
  classical
  intro e2 B
  have h0B : (0 : Fin 1 →₀ ℕ) ∈ B := Finset.mem_insert_self 0 _
  have he2B : e2 ∈ B := Finset.mem_insert_of_mem (Finset.mem_singleton_self e2)
  have hpar_eq : parityType e2 = parityType (0 : Fin 1 →₀ ℕ) := by
    rw [show e2 = 2 • Finsupp.single (0 : Fin 1) 1 by
      exact Finsupp.ext fun i ↦ by fin_cases i; simp [e2],
      parityType_two_nsmul, parityType_zero]
  have hleft1 : liftParityMatrix B (tssosParityUnconMatrix ∅ B 1) ⟨0, h0B⟩ ⟨e2, he2B⟩ = 1 := by
    rw [liftParityMatrix_apply,
      show parityProj B ⟨e2, he2B⟩ = parityProj B ⟨0, h0B⟩ from Subtype.ext hpar_eq]
    exact diag_tssosParityUnconMatrix ∅ B 1 _
  have hS0 : ∀ x ∈ tssosUnconInitSupport (∅ : Finset (Fin 1 →₀ ℕ)) B,
      x = 0 ∨ x = 2 • e2 := fun x hx ↦ by
    rw [mem_tssosUnconInitSupport_iff] at hx
    rcases hx with hx_e | ⟨β, hβ, rfl⟩
    · exact False.elim (Finset.notMem_empty x hx_e)
    · rcases Finset.mem_insert.mp hβ with rfl | hβ'
      · left; simp
      · right; rw [Finset.mem_singleton.mp hβ']
  have hadj_eq : ∀ u v : B,
      PaperLib.Matrix.adjRel (tssosSupportExtMatrix (tssosUnconSupp ∅ B 0) B) u v → u = v := by
    intro u v hadj
    rw [PaperLib.Matrix.adjRel_iff, tssosSupportExtMatrix_apply_eq_one_iff,
      tssosUnconSupp_zero] at hadj
    rcases Finset.mem_insert.mp u.2 with hu | hu <;>
      rcases Finset.mem_insert.mp v.2 with hv | hv
    · exact Subtype.ext (hu.trans hv.symm)
    · exfalso; rw [hu, Finset.mem_singleton.mp hv, zero_add] at hadj
      rcases hS0 e2 hadj with heq | heq <;>
        have h0 := congrArg (fun p : Fin 1 →₀ ℕ ↦ p 0) heq <;> simp [e2] at h0
    · exfalso; rw [Finset.mem_singleton.mp hu, hv, add_zero] at hadj
      rcases hS0 e2 hadj with heq | heq <;>
        have h0 := congrArg (fun p : Fin 1 →₀ ℕ ↦ p 0) heq <;> simp [e2] at h0
    · exact Subtype.ext ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)
  have htr_eq : ∀ u v : B,
      Relation.TransGen
        (PaperLib.Matrix.adjRel (tssosSupportExtMatrix (tssosUnconSupp ∅ B 0) B)) u v →
        u = v := fun u v htr ↦ by
    induction htr with
    | single h => exact hadj_eq u _ h
    | @tail b c _ hbc ih => exact ih.trans (hadj_eq b c hbc)
  have hright0 : tssosUnconMatrix ∅ B 1 ⟨0, h0B⟩ ⟨e2, he2B⟩ = 0 := by
    rw [tssosUnconMatrix_succ, PaperLib.Matrix.blockClosure_apply_eq_zero_iff]
    intro htr; have h0 := congrArg (fun p : B ↦ p.1 0) (htr_eq _ _ htr); simp [e2] at h0
  refine ⟨not_isMidpointClosed_fin1, fun heq ↦ ?_⟩
  have h01 := congrFun (congrFun heq ⟨0, h0B⟩) ⟨e2, he2B⟩
  rw [hleft1, hright0] at h01; exact one_ne_zero h01

/-- Sharpness witness for `IsSharpParityConstrained`: in `n = 3` variables with `f = X 0 ^ 8 +
X 1 ^ 8 + X 2 ^ 8`, `g 0 = X 0 * X 1 * X 2` (`d_1 = 2`), relaxation order `dHat = 4`
(`dHat - d_1 = 2`, strictly between `1` and `n = 3`, and `supp(g 0)` has no even exponent), the
constrained three-step matrix lifted to `conBasis g 4 1` differs from the two-step matrix
`tssosConMatrix f g 4 1 1` at `((2,0,0), (2,0,0))` (`1 ≠ 0`). -/
theorem exists_tssosParityCon_ne_tssosCon_finThree :
    let f : MvPolynomial (Fin 3) ℝ := X 0 ^ 8 + X 1 ^ 8 + X 2 ^ 8
    let g : Fin 1 → MvPolynomial (Fin 3) ℝ := fun _ ↦ X 0 * X 1 * X 2
    ¬ IsSharpParityConstrained g 4 ∧
      liftParityMatrix (conBasis g 4 1) (tssosParityConMatrix f g 4 1 1) ≠
        tssosConMatrix f g 4 1 1 := by
  classical
  intro f g
  let e111 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  let e200 : Fin 3 →₀ ℕ := Finsupp.single 0 2
  have hg_eq : g 0 = monomial e111 1 := by simp only [g, X, monomial_mul_monomial, mul_one, e111]
  have he111_supp : e111 ∈ (g 0).support := by
    rw [hg_eq, _root_.MvPolynomial.support_monomial]; simp
  have he111_deg : e111.degree = 3 := by
    change (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1).degree = 3
    rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, Finsupp.degree_single]
  have hg_tot : (g 0).totalDegree = 3 := by
    rw [hg_eq, _root_.MvPolynomial.totalDegree_monomial _ one_ne_zero]; exact he111_deg
  have hg_deg : polyHalfDegree (g 0) = 2 := by rw [polyHalfDegree_def, hg_tot]
  have hnot_sharp : ¬ IsSharpParityConstrained g 4 := fun hsharp ↦ by
    rcases hsharp 0 with h1 | h3 | ⟨α, hα, hpar⟩
    · rw [hg_deg] at h1; omega
    · rw [hg_deg, Fintype.card_fin] at h3; omega
    · rw [hg_eq, _root_.MvPolynomial.support_monomial] at hα
      have hαeq : α = e111 := Finset.mem_singleton.mp (by simpa using hα)
      subst hαeq; have h0 := congrFun hpar 0; simp [parityType_apply, e111] at h0
  have he200_mem : e200 ∈ conBasis g 4 1 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, conBasis_succ, hg_deg,
      mem_boundedDegreeFinset_iff]
    change (Finsupp.single (0 : Fin 3) 2).degree ≤ 4 - 2; rw [Finsupp.degree_single]
  have h0_mem : (0 : Fin 3 →₀ ℕ) ∈ conBasis g 4 1 := zero_mem_conBasis g 4 1
  have hpar_e200 : parityType e200 = parityType (0 : Fin 3 →₀ ℕ) := by
    rw [show e200 = 2 • Finsupp.single (0 : Fin 3) 1 by
      exact Finsupp.ext fun i ↦ by fin_cases i <;> simp [e200],
      parityType_two_nsmul, parityType_zero]
  have hleft1 : liftParityMatrix (conBasis g 4 1) (tssosParityConMatrix f g 4 1 1)
      ⟨e200, he200_mem⟩ ⟨e200, he200_mem⟩ = 1 := by
    rw [liftParityMatrix_apply,
      show parityProj (conBasis g 4 1) ⟨e200, he200_mem⟩ =
        parityProj (conBasis g 4 1) ⟨0, h0_mem⟩ from Subtype.ext hpar_e200,
      blockClosure_tssosParityConMatrix]
    refine PaperLib.Matrix.apply_eq_one_blockClosure_of_eq_one ?_
    rw [tssosParityConExtMatrix_apply_eq_one_iff]
    refine ⟨e111, conPolyExt_succ g 0 ▸ he111_supp,
      0, mem_paritySlice_iff.mpr ⟨h0_mem, rfl⟩, 0, mem_paritySlice_iff.mpr ⟨h0_mem, rfl⟩, ?_⟩
    rw [add_zero, add_zero]; refine subset_tssosConUnionSupp _ 0 ?_
    rw [tssosParityConSupp_zero, mem_tssosConInitSupps_zero_iff]
    exact Or.inr (Or.inl ⟨0, he111_supp⟩)
  have hf_eq : f = monomial (Finsupp.single 0 8) 1 + monomial (Finsupp.single 1 8) 1 +
      monomial (Finsupp.single 2 8) 1 := by
    simp only [f, X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hf_supp : ∀ α ∈ f.support, α 1 = 0 ∨ α 2 = 0 := fun α hα ↦ by
    rw [hf_eq, mem_support_iff] at hα
    by_cases h0 : Finsupp.single (0 : Fin 3) 8 = α
    · subst h0; left; simp
    · by_cases h1 : Finsupp.single (1 : Fin 3) 8 = α
      · subst h1; right; simp
      · by_cases h2 : Finsupp.single (2 : Fin 3) 8 = α
        · subst h2; left; simp
        · exfalso; apply hα; simp [coeff_monomial, h0, h1, h2]
  have hno_adj : ∀ γ : conBasis g 4 1,
      ¬ PaperLib.Matrix.adjRel (tssosConExtMatrix g (conBasis g 4 1)
        (tssosConUnionSupp (tssosConSupp f g 4 0)) 1) ⟨e200, he200_mem⟩ γ := by
    intro γ hadj
    rw [PaperLib.Matrix.adjRel_iff, tssosConExtMatrix_apply_eq_one_iff] at hadj
    obtain ⟨α, hα, hadj⟩ := hadj; rw [mem_tssosConUnionSupp_iff] at hadj
    obtain ⟨j, hj⟩ := hadj
    have hα' : α ∈ (g 0).support := by
      rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, conPolyExt_succ] at hα; exact hα
    simp only [hg_eq, _root_.MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
      Finset.mem_singleton] at hα'
    subst hα'
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exfalso; have hj' : e111 + e200 + γ.1 ∈ tssosConSupp f g 4 0 (0 : Fin 1).succ := hj
        rw [tssosConSupp_zero, tssosConInitSupps_succ] at hj'; exact Finset.notMem_empty _ hj'
    subst hj0; rw [tssosConSupp_zero, mem_tssosConInitSupps_zero_iff] at hj
    rcases hj with hf_mem | ⟨kw, hg_mem⟩ | ⟨β, _, hβ⟩
    · rcases hf_supp _ hf_mem with h1 | h2
      · simp [e111, e200] at h1
      · simp [e111, e200] at h2
    · obtain rfl : kw = 0 := Fin.eq_zero kw
      simp only [hg_eq, _root_.MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
        Finset.mem_singleton] at hg_mem
      have h0eq := congrArg (fun p : Fin 3 →₀ ℕ ↦ p 0) hg_mem; simp [e111, e200] at h0eq; omega
    · have hc0 := congrArg (fun p : Fin 3 →₀ ℕ ↦ p 0) hβ
      have hc1 := congrArg (fun p : Fin 3 →₀ ℕ ↦ p 1) hβ
      have hc2 := congrArg (fun p : Fin 3 →₀ ℕ ↦ p 2) hβ
      simp only [two_nsmul, Finsupp.add_apply, e111, e200, Finsupp.single_apply] at hc0 hc1 hc2
      norm_num at hc0 hc1 hc2
      have hγ_deg : γ.1.degree ≤ 2 := by
        have hmemγ := mem_conBasis_iff.mp γ.2
        have hcon1 : conPolyExt g 1 = g 0 := conPolyExt_succ g 0
        rw [hcon1, hg_deg] at hmemγ; omega
      have hsum : γ.1.degree = γ.1 0 + γ.1 1 + γ.1 2 := by
        change γ.1.sum (fun _ e ↦ e) = γ.1 0 + γ.1 1 + γ.1 2
        rw [Finsupp.sum_fintype γ.1 (fun _ e ↦ e) (fun _ ↦ rfl), Fin.sum_univ_three]
      omega
  have hright0 : tssosConMatrix f g 4 1 1 ⟨e200, he200_mem⟩ ⟨e200, he200_mem⟩ = 0 := by
    rw [blockClosure_tssosConMatrix, PaperLib.Matrix.blockClosure_apply_eq_zero_iff]
    intro htr; obtain ⟨γ, hγ, _⟩ := Relation.TransGen.head'_iff.mp htr; exact hno_adj γ hγ
  refine ⟨hnot_sharp, fun heq ↦ ?_⟩
  have h01 := congrFun (congrFun heq ⟨e200, he200_mem⟩) ⟨e200, he200_mem⟩
  rw [hleft1, hright0] at h01; exact one_ne_zero h01

end Witnesses

end PaperLib.Optimization.SumOfSquares
