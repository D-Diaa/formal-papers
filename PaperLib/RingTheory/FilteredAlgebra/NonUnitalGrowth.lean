module

public import PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov
public import PaperLib.Topology.ContinuousMap.Ideals.Basic

/-!
# Gelfand–Kirillov Dimension of Non-Unital Associative Algebras

Building on `PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov`, this module extends
Gelfand–Kirillov dimension to associative algebras without a multiplicative identity over a field
`k`. In the absence of `1`, finite-dimensional generating subspaces `V : Submodule k A` are
measured via their cumulative power spans $V^{[n]} = \sum_{j=1}^n V^j$, eliminating the unitality
requirement while agreeing identically with `Algebra.gkDim` whenever `A` is unital:

1. **Non-unital subspace products and cumulative power spans**:
   `Algebra.nonUnitalSubspaceMul`, `Algebra.nonUnitalSubspacePowSucc`,
   `Algebra.nonUnitalSubspacePowSum`, definitional expansions (`nonUnitalSubspaceMul_def`,
   `nonUnitalSubspacePowSum_def`), span characterization (`nonUnitalSubspaceMul_eq_span`),
   membership and monotonicity (`mul_mem_nonUnitalSubspaceMul`, `nonUnitalSubspaceMul_le`,
   `nonUnitalSubspaceMul_mono`, `mul_mem_nonUnitalSubspacePowSucc`,
   `nonUnitalSubspacePowSucc_mono`, `nonUnitalSubspacePowSum_mono`), finite-dimensionality
   (`finite_nonUnitalSubspaceMul`, `finite_nonUnitalSubspacePowSucc`,
   `finite_nonUnitalSubspacePowSum`), and image compatibility under non-unital algebra
   homomorphisms (`nonUnitalSubspaceMul_map`, `nonUnitalSubspacePowSucc_map`,
   `nonUnitalSubspacePowSum_map`).
2. **Non-unital Gelfand–Kirillov dimension (`EReal`)**:
   `Algebra.nonUnitalSubspaceGrowth`, `Algebra.nonUnitalGkDim`, definitional expansions
   (`nonUnitalSubspaceGrowth_def`, `nonUnitalGkDim_def`), unconditional nonnegativity
   (`nonUnitalSubspaceGrowth_nonneg`, `nonUnitalGkDim_nonneg`), and supremum/monotonicity
   characterizations (`finrank_nonUnitalSubspacePowSum_mono`, `nonUnitalSubspaceGrowth_mono`,
   `nonUnitalSubspaceGrowth_le_nonUnitalGkDim`, `nonUnitalGkDim_le_iff`).
3. **Functoriality, equivalence invariance, and finite-dimensional vanishing**:
   `Algebra.nonUnitalSubspaceGrowth_map_of_injective`, `Algebra.nonUnitalGkDim_le_of_injective`,
   `Algebra.nonUnitalGkDim_congr`, `Algebra.nonUnitalGkDim_subalgebra_le`,
   `Algebra.nonUnitalGkDim_le_of_surjective`, `Algebra.nonUnitalGkDim_eq_zero_of_finite`.
4. **Exact bridge to unital `Algebra.gkDim`**:
   `Algebra.nonUnitalSubspaceMul_eq_mul`, `Algebra.nonUnitalSubspacePowSucc_eq_pow_succ`,
   `Algebra.nonUnitalSubspacePowSum_eq_pow_of_one_mem`,
   `Algebra.nonUnitalSubspaceGrowth_eq_subspacePowGrowth`, `Algebra.nonUnitalGkDim_eq_gkDim`.
5. **Exponential growth criteria and binary word independence**:
   `Algebra.nonUnitalSubspaceGrowth_eq_top_of_exponential`,
   `Algebra.nonUnitalGkDim_eq_top_of_two_pow_le`, `Algebra.binaryWordProd`,
   `Algebra.nonUnitalGkDim_eq_top_of_linearIndependent_binaryWords`.
6. **Concrete `ℚ`-algebra separation witnesses**:
   `Algebra.nonUnitalGkDim_rat_self`, `Algebra.nonUnitalGkDim_rat_polynomial`,
   `Algebra.nonUnitalGkDim_freeAlgebra_bool`.

## Main declarations

- `Algebra.nonUnitalSubspaceMul`, `Algebra.nonUnitalSubspacePowSucc`,
  `Algebra.nonUnitalSubspacePowSum`, `Algebra.nonUnitalSubspaceMul_def`,
  `Algebra.nonUnitalSubspaceMul_eq_span`, `Algebra.mul_mem_nonUnitalSubspaceMul`,
  `Algebra.nonUnitalSubspaceMul_le`, `Algebra.nonUnitalSubspaceMul_mono`,
  `Algebra.nonUnitalSubspaceMul_map`, `Algebra.finite_nonUnitalSubspaceMul`,
  `Algebra.nonUnitalSubspacePowSucc_zero`, `Algebra.nonUnitalSubspacePowSucc_succ`,
  `Algebra.mul_mem_nonUnitalSubspacePowSucc`, `Algebra.nonUnitalSubspacePowSucc_mono`,
  `Algebra.finite_nonUnitalSubspacePowSucc`, `Algebra.nonUnitalSubspacePowSucc_map`,
  `Algebra.nonUnitalSubspacePowSum_def`, `Algebra.nonUnitalSubspacePowSum_zero`,
  `Algebra.nonUnitalSubspacePowSum_one`, `Algebra.nonUnitalSubspacePowSum_succ`,
  `Algebra.nonUnitalSubspacePowSucc_le_powSum`, `Algebra.nonUnitalSubspacePowSum_mono`,
  `Algebra.finite_nonUnitalSubspacePowSum`, `Algebra.nonUnitalSubspacePowSum_map`.
- `Algebra.nonUnitalSubspaceGrowth`, `Algebra.nonUnitalGkDim`,
  `Algebra.nonUnitalSubspaceGrowth_def`, `Algebra.nonUnitalGkDim_def`,
  `Algebra.finrank_nonUnitalSubspacePowSum_mono`, `Algebra.nonUnitalSubspaceGrowth_nonneg`,
  `Algebra.nonUnitalSubspaceGrowth_le_nonUnitalGkDim`, `Algebra.nonUnitalGkDim_nonneg`,
  `Algebra.nonUnitalGkDim_le_iff`, `Algebra.nonUnitalSubspaceGrowth_mono`.
- `Algebra.nonUnitalSubspaceGrowth_map_of_injective`, `Algebra.nonUnitalGkDim_le_of_injective`,
  `Algebra.nonUnitalGkDim_congr`, `Algebra.nonUnitalGkDim_subalgebra_le`,
  `Algebra.nonUnitalGkDim_le_of_surjective`, `Algebra.nonUnitalGkDim_eq_zero_of_finite`.
- `Algebra.nonUnitalSubspaceMul_eq_mul`, `Algebra.nonUnitalSubspacePowSucc_eq_pow_succ`,
  `Algebra.nonUnitalSubspacePowSum_eq_pow_of_one_mem`,
  `Algebra.nonUnitalSubspaceGrowth_eq_subspacePowGrowth`, `Algebra.nonUnitalGkDim_eq_gkDim`.
- `Algebra.nonUnitalSubspaceGrowth_eq_top_of_exponential`,
  `Algebra.nonUnitalGkDim_eq_top_of_two_pow_le`, `Algebra.binaryWordProd`,
  `Algebra.binaryWordProd_zero`, `Algebra.binaryWordProd_succ`,
  `Algebra.binaryWordProd_mem_nonUnitalSubspacePowSucc`,
  `Algebra.binaryWordProd_mem_nonUnitalSubspacePowSum`,
  `Algebra.nonUnitalGkDim_eq_top_of_linearIndependent_binaryWords`.
- `Algebra.nonUnitalGkDim_rat_self`, `Algebra.nonUnitalGkDim_rat_polynomial`,
  `Algebra.nonUnitalGkDim_freeAlgebra_bool`.
-/

public section

open scoped Polynomial NonUnitalAlgEquiv

namespace Algebra

/-! ### Private `EReal` `limsup` and logarithm helpers -/

section Helpers

private lemma log_natCast_le_log_of_le {a b : ℕ} (hab : a ≤ b) :
    Real.log (a : ℝ) ≤ Real.log (b : ℝ) := by
  by_cases ha : a = 0
  · subst ha
    rw [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)) (Nat.cast_le.mpr hab)

private lemma tendsto_const_div_log_atTop (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma limsup_coe_le_of_eventually_le {f : ℕ → ℝ} {d : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, f n ≤ d + ε) :
    Filter.limsup (fun n ↦ ((f n : ℝ) : EReal)) Filter.atTop ≤ (d : EReal) := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨r, hdr, hr_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hdr' : d < r := EReal.coe_lt_coe_iff.mp hdr
  have hle : Filter.limsup (fun n ↦ ((f n : ℝ) : EReal)) Filter.atTop ≤ (r : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      ((h (r - d) (sub_pos.mpr hdr')).mono fun _ hn ↦ EReal.coe_le_coe (by linarith))
  exact not_le_of_gt hr_lt hle

private lemma ereal_eq_top_of_forall_coe_le {x : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ x) :
    x = ⊤ := by
  cases x using EReal.rec with
  | bot =>
    have h0 := h 0
    simp at h0
  | coe y =>
    have h1 := EReal.coe_le_coe_iff.mp (h (y + 1))
    linarith
  | top => rfl

end Helpers

/-! ### Non-unital subspace products and cumulative power spans -/

section SubspacePowers

section Basic

variable {k A : Type*} [CommSemiring k] [NonUnitalNonAssocSemiring A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

/-- Product of two `k`-submodules `V, W ≤ A` in a non-unital algebra, defined as the bilinear
image of `LinearMap.mul k A`. -/
def nonUnitalSubspaceMul (V W : Submodule k A) : Submodule k A :=
  Submodule.map₂ (LinearMap.mul k A) V W

/-- Definitional expansion of `Algebra.nonUnitalSubspaceMul`. -/
theorem nonUnitalSubspaceMul_def (V W : Submodule k A) :
    nonUnitalSubspaceMul V W = Submodule.map₂ (LinearMap.mul k A) V W := by
  rfl

/-- Span characterization of `Algebra.nonUnitalSubspaceMul`. -/
theorem nonUnitalSubspaceMul_eq_span (V W : Submodule k A) :
    nonUnitalSubspaceMul V W = Submodule.span k {x : A | ∃ v ∈ V, ∃ w ∈ W, x = v * w} := by
  rw [nonUnitalSubspaceMul_def, Submodule.map₂_eq_span_image2]
  congr 1
  ext x
  simp only [Set.mem_image2, SetLike.mem_coe, LinearMap.mul_apply', Set.mem_ofPred_eq, eq_comm]

/-- If `v ∈ V` and `w ∈ W`, then `v * w ∈ nonUnitalSubspaceMul V W`. -/
theorem mul_mem_nonUnitalSubspaceMul {V W : Submodule k A} {v w : A} (hv : v ∈ V) (hw : w ∈ W) :
    v * w ∈ nonUnitalSubspaceMul V W :=
  Submodule.apply_mem_map₂ (LinearMap.mul k A) hv hw

/-- Characterization of upper bounds on `nonUnitalSubspaceMul V W`. -/
theorem nonUnitalSubspaceMul_le {V W U : Submodule k A} :
    nonUnitalSubspaceMul V W ≤ U ↔ ∀ v ∈ V, ∀ w ∈ W, v * w ∈ U :=
  Submodule.map₂_le

/-- Monotonicity of `nonUnitalSubspaceMul` in both arguments. -/
theorem nonUnitalSubspaceMul_mono {V₁ V₂ W₁ W₂ : Submodule k A} (hV : V₁ ≤ V₂) (hW : W₁ ≤ W₂) :
    nonUnitalSubspaceMul V₁ W₁ ≤ nonUnitalSubspaceMul V₂ W₂ :=
  Submodule.map₂_le_map₂ hV hW

@[simp, grind =]
theorem nonUnitalSubspaceMul_bot_left (W : Submodule k A) :
    nonUnitalSubspaceMul ⊥ W = ⊥ :=
  Submodule.map₂_bot_left (LinearMap.mul k A) W

@[simp, grind =]
theorem nonUnitalSubspaceMul_bot_right (V : Submodule k A) :
    nonUnitalSubspaceMul V ⊥ = ⊥ :=
  Submodule.map₂_bot_right (LinearMap.mul k A) V

/-- The product of two finite-dimensional `k`-submodules is finite-dimensional. -/
theorem finite_nonUnitalSubspaceMul {V W : Submodule k A} (hV : Module.Finite k V)
    (hW : Module.Finite k W) : Module.Finite k (nonUnitalSubspaceMul V W) :=
  Module.Finite.of_fg ((Module.Finite.iff_fg.mp hV).map₂ _ (Module.Finite.iff_fg.mp hW))

/-- Positive subspace powers $V^{n+1}$ in a non-unital `k`-algebra, with `0 ↦ V` and
`n + 1 ↦ nonUnitalSubspaceMul (nonUnitalSubspacePowSucc V n) V`. -/
def nonUnitalSubspacePowSucc (V : Submodule k A) : ℕ → Submodule k A
  | 0 => V
  | n + 1 => nonUnitalSubspaceMul (nonUnitalSubspacePowSucc V n) V

@[simp, grind =]
theorem nonUnitalSubspacePowSucc_zero (V : Submodule k A) :
    nonUnitalSubspacePowSucc V 0 = V := by
  rfl

@[simp, grind =]
theorem nonUnitalSubspacePowSucc_succ (V : Submodule k A) (n : ℕ) :
    nonUnitalSubspacePowSucc V (n + 1) =
      nonUnitalSubspaceMul (nonUnitalSubspacePowSucc V n) V := by
  rfl

/-- Right multiplication by an element of `V` advances `nonUnitalSubspacePowSucc V n` to `n + 1`. -/
theorem mul_mem_nonUnitalSubspacePowSucc {V : Submodule k A} {n : ℕ} {x y : A}
    (hx : x ∈ nonUnitalSubspacePowSucc V n) (hy : y ∈ V) :
    x * y ∈ nonUnitalSubspacePowSucc V (n + 1) :=
  mul_mem_nonUnitalSubspaceMul hx hy

/-- Monotonicity of `nonUnitalSubspacePowSucc` under subspace inclusion. -/
theorem nonUnitalSubspacePowSucc_mono {V W : Submodule k A} (hVW : V ≤ W) (n : ℕ) :
    nonUnitalSubspacePowSucc V n ≤ nonUnitalSubspacePowSucc W n := by
  induction n with
  | zero => exact hVW
  | succ n ih => exact nonUnitalSubspaceMul_mono ih hVW

/-- Every positive subspace power of a finite-dimensional `k`-submodule is finite-dimensional. -/
theorem finite_nonUnitalSubspacePowSucc {V : Submodule k A} (hV : Module.Finite k V) (n : ℕ) :
    Module.Finite k (nonUnitalSubspacePowSucc V n) := by
  induction n with
  | zero => exact hV
  | succ n ih => exact finite_nonUnitalSubspaceMul ih hV

/-- Cumulative power span $V^{[n]} = \sum_{j=1}^n V^j = \bigsqcup_{i : \mathrm{Fin}\, n} V^{i+1}$
of a `k`-submodule `V ≤ A`. -/
def nonUnitalSubspacePowSum (V : Submodule k A) (n : ℕ) : Submodule k A :=
  ⨆ i : Fin n, nonUnitalSubspacePowSucc V i

/-- Definitional expansion of `Algebra.nonUnitalSubspacePowSum`. -/
theorem nonUnitalSubspacePowSum_def (V : Submodule k A) (n : ℕ) :
    nonUnitalSubspacePowSum V n = ⨆ i : Fin n, nonUnitalSubspacePowSucc V i := by
  rfl

@[simp, grind =]
theorem nonUnitalSubspacePowSum_zero (V : Submodule k A) :
    nonUnitalSubspacePowSum V 0 = ⊥ := by
  rw [nonUnitalSubspacePowSum_def]
  exact iSup_of_empty _

@[simp, grind =]
theorem nonUnitalSubspacePowSum_one (V : Submodule k A) :
    nonUnitalSubspacePowSum V 1 = V := by
  rw [nonUnitalSubspacePowSum_def]
  simp

/-- Step recursion $V^{[n+1]} = V^{[n]} \sqcup V^{n+1}$ for cumulative power spans. -/
theorem nonUnitalSubspacePowSum_succ (V : Submodule k A) (n : ℕ) :
    nonUnitalSubspacePowSum V (n + 1) =
      nonUnitalSubspacePowSum V n ⊔ nonUnitalSubspacePowSucc V n := by
  rw [nonUnitalSubspacePowSum_def, nonUnitalSubspacePowSum_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact le_sup_right
    · exact (le_iSup (fun j : Fin n ↦ nonUnitalSubspacePowSucc V j) j).trans le_sup_left
  · refine sup_le (iSup_le fun j ↦ ?_) ?_
    · exact le_iSup (fun i : Fin (n + 1) ↦ nonUnitalSubspacePowSucc V i) j.castSucc
    · exact le_iSup (fun i : Fin (n + 1) ↦ nonUnitalSubspacePowSucc V i) (Fin.last n)

/-- Each positive power $V^{i+1}$ with `i < n` is contained in the cumulative span $V^{[n]}$. -/
theorem nonUnitalSubspacePowSucc_le_powSum {V : Submodule k A} {i n : ℕ} (hi : i < n) :
    nonUnitalSubspacePowSucc V i ≤ nonUnitalSubspacePowSum V n := by
  rw [nonUnitalSubspacePowSum_def]
  exact le_iSup (fun j : Fin n ↦ nonUnitalSubspacePowSucc V j) ⟨i, hi⟩

/-- Joint monotonicity of `nonUnitalSubspacePowSum` in both the subspace and the degree. -/
theorem nonUnitalSubspacePowSum_mono {V W : Submodule k A} {m n : ℕ} (hVW : V ≤ W) (hmn : m ≤ n) :
    nonUnitalSubspacePowSum V m ≤ nonUnitalSubspacePowSum W n := by
  rw [nonUnitalSubspacePowSum_def, nonUnitalSubspacePowSum_def]
  refine iSup_le fun i ↦ ?_
  exact (nonUnitalSubspacePowSucc_mono hVW i).trans
    (le_iSup (fun j : Fin n ↦ nonUnitalSubspacePowSucc W j) ⟨i, Nat.lt_of_lt_of_le i.isLt hmn⟩)

/-- Every cumulative power span $V^{[n]}$ of a finite-dimensional `k`-submodule is
finite-dimensional. -/
theorem finite_nonUnitalSubspacePowSum {V : Submodule k A} (hV : Module.Finite k V) (n : ℕ) :
    Module.Finite k (nonUnitalSubspacePowSum V n) := by
  induction n with
  | zero =>
    rw [nonUnitalSubspacePowSum_zero]
    exact Module.Finite.of_fg Submodule.fg_bot
  | succ n ih =>
    rw [nonUnitalSubspacePowSum_succ]
    exact Module.Finite.of_fg
      ((Module.Finite.iff_fg.mp ih).sup
        (Module.Finite.iff_fg.mp (finite_nonUnitalSubspacePowSucc hV n)))

end Basic

section Map

variable {k A B : Type*} [CommSemiring k] [NonUnitalNonAssocSemiring A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] [NonUnitalNonAssocSemiring B] [Module k B]
  [IsScalarTower k B B] [SMulCommClass k B B]

/-- Non-unital `k`-algebra homomorphisms preserve `nonUnitalSubspaceMul`. -/
theorem nonUnitalSubspaceMul_map (f : A →ₙₐ[k] B) (V W : Submodule k A) :
    (nonUnitalSubspaceMul V W).map (f : A →ₗ[k] B) =
      nonUnitalSubspaceMul (V.map (f : A →ₗ[k] B)) (W.map (f : A →ₗ[k] B)) := by
  rw [nonUnitalSubspaceMul_def, nonUnitalSubspaceMul_def, Submodule.map_map₂,
    Submodule.map₂_map_map]
  congr 1
  ext a b
  exact map_mul f a b

/-- Non-unital `k`-algebra homomorphisms preserve `nonUnitalSubspacePowSucc`. -/
theorem nonUnitalSubspacePowSucc_map (f : A →ₙₐ[k] B) (V : Submodule k A) (n : ℕ) :
    (nonUnitalSubspacePowSucc V n).map (f : A →ₗ[k] B) =
      nonUnitalSubspacePowSucc (V.map (f : A →ₗ[k] B)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nonUnitalSubspacePowSucc_succ, nonUnitalSubspaceMul_map, ih,
      nonUnitalSubspacePowSucc_succ]

/-- Non-unital `k`-algebra homomorphisms preserve `nonUnitalSubspacePowSum`. -/
theorem nonUnitalSubspacePowSum_map (f : A →ₙₐ[k] B) (V : Submodule k A) (n : ℕ) :
    (nonUnitalSubspacePowSum V n).map (f : A →ₗ[k] B) =
      nonUnitalSubspacePowSum (V.map (f : A →ₗ[k] B)) n := by
  rw [nonUnitalSubspacePowSum_def, nonUnitalSubspacePowSum_def, Submodule.map_iSup]
  congr 1
  funext i
  exact nonUnitalSubspacePowSucc_map f V i

end Map

end SubspacePowers

/-! ### Non-unital Gelfand–Kirillov dimension (`EReal`) -/

section Definition

/-- Polynomial growth exponent `limsup_{n → ∞} log(dim_k(V^{[n]})) / log(n)` of the cumulative
power spans $V^{[n]} = \sum_{j=1}^n V^j$ of a `k`-submodule `V ≤ A`. -/
noncomputable def nonUnitalSubspaceGrowth (k : Type*) {A : Type*} [Field k] [NonUnitalRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] (V : Submodule k A) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦
      ((Real.log (Module.finrank k (nonUnitalSubspacePowSum V n) : ℝ) / Real.log (n : ℝ) : ℝ) :
        EReal))
    Filter.atTop

/-- Definitional expansion of `Algebra.nonUnitalSubspaceGrowth`. -/
theorem nonUnitalSubspaceGrowth_def (k : Type*) {A : Type*} [Field k] [NonUnitalRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] (V : Submodule k A) :
    nonUnitalSubspaceGrowth k V =
      Filter.limsup
        (fun n : ℕ ↦
          ((Real.log (Module.finrank k (nonUnitalSubspacePowSum V n) : ℝ) / Real.log (n : ℝ) :
              ℝ) :
            EReal))
        Filter.atTop := by
  rfl

/-- Gelfand–Kirillov dimension of a (possibly non-unital) associative `k`-algebra `A`, defined as
the supremum of `nonUnitalSubspaceGrowth k V` over all finite-dimensional `k`-subspaces `V ≤ A`. -/
noncomputable def nonUnitalGkDim (k A : Type*) [Field k] [NonUnitalRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] : EReal :=
  ⨆ (V : Submodule k A) (_ : Module.Finite k V), nonUnitalSubspaceGrowth k V

/-- Definitional expansion of `Algebra.nonUnitalGkDim`. -/
theorem nonUnitalGkDim_def (k A : Type*) [Field k] [NonUnitalRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] :
    nonUnitalGkDim k A =
      ⨆ (V : Submodule k A) (_ : Module.Finite k V), nonUnitalSubspaceGrowth k V := by
  rfl

/-- The non-unital growth exponent `nonUnitalSubspaceGrowth k V` is always nonnegative in
`EReal`. -/
theorem nonUnitalSubspaceGrowth_nonneg (k : Type*) {A : Type*} [Field k] [NonUnitalRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] (V : Submodule k A) :
    0 ≤ nonUnitalSubspaceGrowth k V := by
  rw [nonUnitalSubspaceGrowth_def]
  refine Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall fun n ↦ ?_).frequently
    (by isBoundedDefault)
  exact EReal.coe_nonneg.mpr
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))

section ImplicitGuards

variable {k A : Type*} [Field k] [NonUnitalRing A] [Module k A] [IsScalarTower k A A]
  [SMulCommClass k A A]

/-- Dimension monotonicity of cumulative power spans along `V ≤ W` when `W` is
finite-dimensional. -/
theorem finrank_nonUnitalSubspacePowSum_mono {V W : Submodule k A} (hW : Module.Finite k W)
    (hVW : V ≤ W) (n : ℕ) :
    Module.finrank k (nonUnitalSubspacePowSum V n) ≤
      Module.finrank k (nonUnitalSubspacePowSum W n) := by
  have hfin : Module.Finite k (nonUnitalSubspacePowSum W n) := finite_nonUnitalSubspacePowSum hW n
  exact Submodule.finrank_mono (nonUnitalSubspacePowSum_mono hVW le_rfl)

/-- The growth exponent of any finite-dimensional `k`-subspace is at most `nonUnitalGkDim k A`. -/
theorem nonUnitalSubspaceGrowth_le_nonUnitalGkDim {V : Submodule k A} (hV : Module.Finite k V) :
    nonUnitalSubspaceGrowth k V ≤ nonUnitalGkDim k A := by
  rw [nonUnitalGkDim_def]
  exact le_iSup₂_of_le V hV le_rfl

/-- Characterization of upper bounds on `nonUnitalGkDim k A` via finite-dimensional
`k`-subspaces. -/
theorem nonUnitalGkDim_le_iff {c : EReal} :
    nonUnitalGkDim k A ≤ c ↔
      ∀ V : Submodule k A, Module.Finite k V → nonUnitalSubspaceGrowth k V ≤ c := by
  rw [nonUnitalGkDim_def]
  simp only [iSup_le_iff]

/-- Monotonicity of `nonUnitalSubspaceGrowth` under inclusion `V ≤ W` when `W` is
finite-dimensional. -/
theorem nonUnitalSubspaceGrowth_mono {V W : Submodule k A} (hW : Module.Finite k W)
    (hVW : V ≤ W) : nonUnitalSubspaceGrowth k V ≤ nonUnitalSubspaceGrowth k W := by
  rw [nonUnitalSubspaceGrowth_def, nonUnitalSubspaceGrowth_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  exact EReal.coe_le_coe
    (div_le_div_of_nonneg_right
      (log_natCast_le_log_of_le (finrank_nonUnitalSubspacePowSum_mono hW hVW n))
      (Real.log_natCast_nonneg n))

end ImplicitGuards

/-- The non-unital Gelfand–Kirillov dimension `nonUnitalGkDim k A` is always nonnegative in
`EReal`. -/
theorem nonUnitalGkDim_nonneg (k A : Type*) [Field k] [NonUnitalRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] : 0 ≤ nonUnitalGkDim k A := by
  have hfin : Module.Finite k (⊥ : Submodule k A) := Module.Finite.of_fg Submodule.fg_bot
  exact (nonUnitalSubspaceGrowth_nonneg k (⊥ : Submodule k A)).trans
    (nonUnitalSubspaceGrowth_le_nonUnitalGkDim hfin)

end Definition

/-! ### Functoriality, equivalence invariance, and finite-dimensional vanishing -/

section Functoriality

section Morphisms

variable {k A B : Type*} [Field k] [NonUnitalRing A] [Module k A] [IsScalarTower k A A]
  [SMulCommClass k A A] [NonUnitalRing B] [Module k B] [IsScalarTower k B B]
  [SMulCommClass k B B]

/-- An injective non-unital `k`-algebra homomorphism preserves `nonUnitalSubspaceGrowth`. -/
theorem nonUnitalSubspaceGrowth_map_of_injective (f : A →ₙₐ[k] B) (hf : Function.Injective f)
    (V : Submodule k A) :
    nonUnitalSubspaceGrowth k (V.map (f : A →ₗ[k] B)) = nonUnitalSubspaceGrowth k V := by
  rw [nonUnitalSubspaceGrowth_def, nonUnitalSubspaceGrowth_def]
  congr 1
  ext n
  rw [← nonUnitalSubspacePowSum_map f V n,
    (Submodule.equivMapOfInjective (f : A →ₗ[k] B) hf (nonUnitalSubspacePowSum V n)).finrank_eq]

/-- An injective non-unital `k`-algebra homomorphism induces
`nonUnitalGkDim k A ≤ nonUnitalGkDim k B`. -/
theorem nonUnitalGkDim_le_of_injective (f : A →ₙₐ[k] B) (hf : Function.Injective f) :
    nonUnitalGkDim k A ≤ nonUnitalGkDim k B := by
  refine nonUnitalGkDim_le_iff.mpr fun V hV ↦ ?_
  have hfin : Module.Finite k (V.map (f : A →ₗ[k] B)) :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.mp hV).map (f : A →ₗ[k] B))
  rw [← nonUnitalSubspaceGrowth_map_of_injective f hf V]
  exact nonUnitalSubspaceGrowth_le_nonUnitalGkDim hfin

/-- Non-unital `k`-algebra equivalences preserve `nonUnitalGkDim`. -/
theorem nonUnitalGkDim_congr (e : A ≃ₙₐ[k] B) : nonUnitalGkDim k A = nonUnitalGkDim k B :=
  le_antisymm (nonUnitalGkDim_le_of_injective e.toNonUnitalAlgHom e.injective)
    (nonUnitalGkDim_le_of_injective e.symm.toNonUnitalAlgHom e.symm.injective)

/-- Any non-unital `k`-subalgebra `S` of `A` satisfies
`nonUnitalGkDim k S ≤ nonUnitalGkDim k A`. -/
theorem nonUnitalGkDim_subalgebra_le (S : NonUnitalSubalgebra k A) :
    nonUnitalGkDim k S ≤ nonUnitalGkDim k A :=
  nonUnitalGkDim_le_of_injective (NonUnitalSubalgebraClass.subtype S) Subtype.coe_injective

/-- A surjective non-unital `k`-algebra homomorphism induces
`nonUnitalGkDim k B ≤ nonUnitalGkDim k A`. -/
theorem nonUnitalGkDim_le_of_surjective (f : A →ₙₐ[k] B) (hf : Function.Surjective f) :
    nonUnitalGkDim k B ≤ nonUnitalGkDim k A := by
  classical
  refine nonUnitalGkDim_le_iff.mpr fun W hW ↦ ?_
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hW
  choose g hg using fun b : B ↦ hf b
  let V : Submodule k A := Submodule.span k (s.image g : Set A)
  have hV_fin : Module.Finite k V :=
    Module.Finite.span_of_finite k (s.image g).finite_toSet
  have hWV : W ≤ V.map (f : A →ₗ[k] B) := by
    rw [← hs, Submodule.span_le]
    intro b hb
    exact ⟨g b, Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem g hb)), hg b⟩
  have hVmap_fin : Module.Finite k (V.map (f : A →ₗ[k] B)) :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.mp hV_fin).map (f : A →ₗ[k] B))
  have hgrowth_le : nonUnitalSubspaceGrowth k W ≤ nonUnitalSubspaceGrowth k V := by
    rw [nonUnitalSubspaceGrowth_def, nonUnitalSubspaceGrowth_def]
    refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    have hpow_le : Module.finrank k (nonUnitalSubspacePowSum W n) ≤
        Module.finrank k (nonUnitalSubspacePowSum V n) := by
      have h1 : Module.finrank k (nonUnitalSubspacePowSum W n) ≤
          Module.finrank k (nonUnitalSubspacePowSum (V.map (f : A →ₗ[k] B)) n) :=
        finrank_nonUnitalSubspacePowSum_mono hVmap_fin hWV n
      have hfin_Vn : Module.Finite k (nonUnitalSubspacePowSum V n) :=
        finite_nonUnitalSubspacePowSum hV_fin n
      have h2 : Module.finrank k (nonUnitalSubspacePowSum (V.map (f : A →ₗ[k] B)) n) ≤
          Module.finrank k (nonUnitalSubspacePowSum V n) := by
        rw [← nonUnitalSubspacePowSum_map f V n]
        exact Submodule.finrank_map_le (f : A →ₗ[k] B) (nonUnitalSubspacePowSum V n)
      exact h1.trans h2
    exact EReal.coe_le_coe
      (div_le_div_of_nonneg_right (log_natCast_le_log_of_le hpow_le) (Real.log_natCast_nonneg n))
  exact hgrowth_le.trans (nonUnitalSubspaceGrowth_le_nonUnitalGkDim hV_fin)

end Morphisms

/-- Every finite-dimensional (possibly non-unital) `k`-algebra has `nonUnitalGkDim k A = 0`. -/
theorem nonUnitalGkDim_eq_zero_of_finite (k A : Type*) [Field k] [NonUnitalRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] [Module.Finite k A] :
    nonUnitalGkDim k A = 0 := by
  refine le_antisymm ?_ (nonUnitalGkDim_nonneg k A)
  refine nonUnitalGkDim_le_iff.mpr fun V _ ↦ ?_
  rw [nonUnitalSubspaceGrowth_def]
  refine limsup_coe_le_of_eventually_le fun ε hε ↦ ?_
  have hdiv : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (Module.finrank k A) / Real.log (n : ℝ) < ε :=
    (tendsto_const_div_log_atTop (Real.log (Module.finrank k A))).eventually (Iio_mem_nhds hε)
  filter_upwards [hdiv, Filter.eventually_ge_atTop 2] with n hn_div hn2
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hle : Real.log (Module.finrank k (nonUnitalSubspacePowSum V n) : ℝ) / Real.log (n : ℝ) ≤
      Real.log (Module.finrank k A) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_right
      (log_natCast_le_log_of_le (Submodule.finrank_le (nonUnitalSubspacePowSum V n))) hlog_pos.le
  linarith

end Functoriality

/-! ### Exact bridge to unital Gelfand–Kirillov dimension -/

section UnitalBridge

section UnitalSubspaces

variable {k A : Type*} [Field k] [Ring A] [_root_.Algebra k A]

/-- In a unital `k`-algebra, `nonUnitalSubspaceMul V W` coincides with `V * W`. -/
theorem nonUnitalSubspaceMul_eq_mul (V W : Submodule k A) :
    nonUnitalSubspaceMul V W = V * W :=
  Submodule.mul_eq_map₂.symm

/-- In a unital `k`-algebra, `nonUnitalSubspacePowSucc V n` coincides with `V ^ (n + 1)`. -/
theorem nonUnitalSubspacePowSucc_eq_pow_succ (V : Submodule k A) (n : ℕ) :
    nonUnitalSubspacePowSucc V n = V ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nonUnitalSubspacePowSucc_succ, nonUnitalSubspaceMul_eq_mul, ih, ← pow_succ]

/-- In a unital `k`-algebra, if `1 ∈ V` and `1 ≤ n`, then the cumulative power span
`nonUnitalSubspacePowSum V n` equals `V ^ n`. -/
theorem nonUnitalSubspacePowSum_eq_pow_of_one_mem {V : Submodule k A} (h1 : (1 : A) ∈ V)
    {n : ℕ} (hn : 1 ≤ n) : nonUnitalSubspacePowSum V n = V ^ n := by
  have h1V : (1 : Submodule k A) ≤ V := Submodule.one_le.mpr h1
  refine le_antisymm ?_ ?_
  · rw [nonUnitalSubspacePowSum_def]
    refine iSup_le fun i ↦ ?_
    rw [nonUnitalSubspacePowSucc_eq_pow_succ]
    exact pow_le_pow_right' h1V (Nat.succ_le_of_lt i.isLt)
  · have hlt : n - 1 < n := by omega
    have hsub : n - 1 + 1 = n := by omega
    calc V ^ n = V ^ (n - 1 + 1) := by rw [hsub]
      _ = nonUnitalSubspacePowSucc V (n - 1) := (nonUnitalSubspacePowSucc_eq_pow_succ V _).symm
      _ ≤ nonUnitalSubspacePowSum V n := nonUnitalSubspacePowSucc_le_powSum hlt

/-- In a unital `k`-algebra, every subspace containing `1` has identical non-unital and unital
growth exponents. -/
theorem nonUnitalSubspaceGrowth_eq_subspacePowGrowth {V : Submodule k A} (h1 : (1 : A) ∈ V) :
    nonUnitalSubspaceGrowth k V = subspacePowGrowth k V := by
  rw [nonUnitalSubspaceGrowth_def, subspacePowGrowth_def]
  refine Filter.limsup_congr ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [nonUnitalSubspacePowSum_eq_pow_of_one_mem h1 hn]

end UnitalSubspaces

/-- **Bridge theorem**: for every unital associative `k`-algebra `A`, the non-unital
Gelfand–Kirillov dimension `nonUnitalGkDim k A` coincides with `gkDim k A`. -/
theorem nonUnitalGkDim_eq_gkDim (k A : Type*) [Field k] [Ring A] [_root_.Algebra k A] :
    nonUnitalGkDim k A = gkDim k A := by
  refine le_antisymm ?_ ?_
  · refine nonUnitalGkDim_le_iff.mpr fun V hV ↦ ?_
    let W : Submodule k A := (1 : Submodule k A) ⊔ V
    have h1_fg : (1 : Submodule k A).FG := by
      rw [Submodule.one_eq_span]
      exact ⟨{1}, by simp⟩
    have hW_fin : Module.Finite k W :=
      Module.Finite.of_fg (h1_fg.sup (Module.Finite.iff_fg.mp hV))
    have h1W : (1 : A) ∈ W := Submodule.mem_sup_left (Submodule.one_le.mp le_rfl)
    have hVW : V ≤ W := le_sup_right
    have hle : nonUnitalSubspaceGrowth k V ≤ subspacePowGrowth k W := by
      rw [← nonUnitalSubspaceGrowth_eq_subspacePowGrowth h1W]
      exact nonUnitalSubspaceGrowth_mono hW_fin hVW
    exact hle.trans (subspacePowGrowth_le_gkDim hW_fin h1W)
  · refine gkDim_le_iff.mpr fun V hV h1 ↦ ?_
    rw [← nonUnitalSubspaceGrowth_eq_subspacePowGrowth h1]
    exact nonUnitalSubspaceGrowth_le_nonUnitalGkDim hV

end UnitalBridge

/-! ### Exponential growth criteria and binary word independence -/

section ExponentialGrowth

/-- Product of a non-empty binary word of length `n + 1` evaluated at `a, b : A`
(`false ↦ a`, `true ↦ b`), associated to the left. -/
def binaryWordProd {A : Type*} [Mul A] (a b : A) : ∀ {n : ℕ}, (Fin (n + 1) → Bool) → A
  | 0, w => cond (w 0) b a
  | n + 1, w =>
    binaryWordProd a b (fun i : Fin (n + 1) ↦ w i.castSucc) * cond (w (Fin.last (n + 1))) b a

@[simp, grind =]
theorem binaryWordProd_zero {A : Type*} [Mul A] (a b : A) (w : Fin 1 → Bool) :
    binaryWordProd a b w = cond (w 0) b a := by
  rfl

@[simp, grind =]
theorem binaryWordProd_succ {A : Type*} [Mul A] (a b : A) {n : ℕ} (w : Fin (n + 2) → Bool) :
    binaryWordProd a b w =
      binaryWordProd a b (fun i : Fin (n + 1) ↦ w i.castSucc) *
        cond (w (Fin.last (n + 1))) b a := by
  rfl

section WordMembership

variable {k A : Type*} [CommSemiring k] [NonUnitalNonAssocSemiring A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

/-- Every binary word of length `n + 1` in elements `a, b ∈ V` lies in
`nonUnitalSubspacePowSucc V n`. -/
theorem binaryWordProd_mem_nonUnitalSubspacePowSucc {V : Submodule k A} {a b : A} (ha : a ∈ V)
    (hb : b ∈ V) : ∀ {n : ℕ} (w : Fin (n + 1) → Bool),
      binaryWordProd a b w ∈ nonUnitalSubspacePowSucc V n
  | 0, w => by
    rw [binaryWordProd_zero, nonUnitalSubspacePowSucc_zero]
    cases w 0 <;> assumption
  | n + 1, w => by
    rw [binaryWordProd_succ]
    refine mul_mem_nonUnitalSubspacePowSucc
      (binaryWordProd_mem_nonUnitalSubspacePowSucc ha hb _) ?_
    cases w (Fin.last (n + 1)) <;> assumption

/-- Every binary word of length `n + 1` in elements `a, b ∈ V` lies in
`nonUnitalSubspacePowSum V (n + 1)`. -/
theorem binaryWordProd_mem_nonUnitalSubspacePowSum {V : Submodule k A} {a b : A} (ha : a ∈ V)
    (hb : b ∈ V) {n : ℕ} (w : Fin (n + 1) → Bool) :
    binaryWordProd a b w ∈ nonUnitalSubspacePowSum V (n + 1) :=
  nonUnitalSubspacePowSucc_le_powSum (Nat.lt_succ_self n)
    (binaryWordProd_mem_nonUnitalSubspacePowSucc ha hb w)

end WordMembership

section Criteria

variable {k A : Type*} [Field k] [NonUnitalRing A] [Module k A] [IsScalarTower k A A]
  [SMulCommClass k A A]

/-- **Exponential growth criterion for subspaces**: if `dim_k(V^{[n]})` grows at least as
`C * c ^ n` (`c > 1`, `C > 0`) for all `n ≥ N`, then `nonUnitalSubspaceGrowth k V = ⊤`. -/
theorem nonUnitalSubspaceGrowth_eq_top_of_exponential (V : Submodule k A) {c C : ℝ} {N : ℕ}
    (hc : 1 < c) (hC : 0 < C)
    (hbound : ∀ n : ℕ, N ≤ n → C * c ^ n ≤ (Module.finrank k (nonUnitalSubspacePowSum V n) : ℝ)) :
    nonUnitalSubspaceGrowth k V = ⊤ := by
  rw [nonUnitalSubspaceGrowth_def]
  refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc
  have hc_pos : 0 < c := zero_lt_one.trans hc
  let B : ℝ := max 0 (2 * (r + 1) / Real.log c)
  have hdiv : ∀ᶠ n : ℕ in Filter.atTop, -1 < Real.log C / Real.log (n : ℝ) :=
    (tendsto_const_div_log_atTop (Real.log C)).eventually (Ioi_mem_nhds (by norm_num))
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (r : EReal) ≤
        ((Real.log (Module.finrank k (nonUnitalSubspacePowSum V n) : ℝ) / Real.log (n : ℝ) : ℝ) :
          EReal) := by
    filter_upwards [hdiv, Filter.eventually_ge_atTop (max (max N 2) (Nat.ceil (B ^ 2)))]
      with n hn_div hn
    have hN : N ≤ n := (le_max_left N 2).trans ((le_max_left _ _).trans hn)
    have hn2 : 2 ≤ n := (le_max_right N 2).trans ((le_max_left _ _).trans hn)
    have hceil : Nat.ceil (B ^ 2) ≤ n := (le_max_right _ _).trans hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hB_le_sqrt : B ≤ Real.sqrt (n : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact (Nat.le_ceil (B ^ 2)).trans (Nat.cast_le.mpr hceil)
    have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hle1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      calc Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    have hratio : Real.sqrt (n : ℝ) / 2 ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlogn_pos]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    have hr1_le : r + 1 ≤ (n : ℝ) * Real.log c / Real.log (n : ℝ) := by
      have hB_ge : 2 * (r + 1) / Real.log c ≤ Real.sqrt (n : ℝ) :=
        (le_max_right 0 _).trans hB_le_sqrt
      have h1 : r + 1 ≤ Real.log c * (Real.sqrt (n : ℝ) / 2) := by
        have h2 := (div_le_iff₀ hlogc_pos).mp hB_ge
        linarith
      calc r + 1 ≤ Real.log c * (Real.sqrt (n : ℝ) / 2) := h1
        _ ≤ Real.log c * ((n : ℝ) / Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio hlogc_pos.le
        _ = (n : ℝ) * Real.log c / Real.log (n : ℝ) := by ring
    have hCcn_pos : 0 < C * c ^ n := mul_pos hC (pow_pos hc_pos n)
    have hlog_ge : Real.log C + (n : ℝ) * Real.log c ≤
        Real.log (Module.finrank k (nonUnitalSubspacePowSum V n) : ℝ) := by
      calc Real.log C + (n : ℝ) * Real.log c
          = Real.log C + Real.log (c ^ n) := by rw [Real.log_pow]
        _ = Real.log (C * c ^ n) := (Real.log_mul hC.ne' (pow_pos hc_pos n).ne').symm
        _ ≤ Real.log (Module.finrank k (nonUnitalSubspacePowSum V n) : ℝ) :=
            Real.log_le_log hCcn_pos (hbound n hN)
    have hdiv_ge : Real.log C / Real.log (n : ℝ) + (n : ℝ) * Real.log c / Real.log (n : ℝ) ≤
        Real.log (Module.finrank k (nonUnitalSubspacePowSum V n) : ℝ) / Real.log (n : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlog_ge hlogn_pos.le
    exact EReal.coe_le_coe (by linarith)
  exact Filter.le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)

/-- If a finite-dimensional `k`-subspace `V ≤ A` satisfies `2 ^ n ≤ dim_k(V^{[n]})` for all
`n ≥ 1`, then `nonUnitalGkDim k A = ⊤`. -/
theorem nonUnitalGkDim_eq_top_of_two_pow_le {V : Submodule k A} (hV : Module.Finite k V)
    (hbound : ∀ n : ℕ, 1 ≤ n → 2 ^ n ≤ Module.finrank k (nonUnitalSubspacePowSum V n)) :
    nonUnitalGkDim k A = ⊤ := by
  have htop : nonUnitalSubspaceGrowth k V = ⊤ := by
    refine nonUnitalSubspaceGrowth_eq_top_of_exponential V (c := 2) (C := 1) (N := 1)
      (by norm_num) zero_lt_one fun n hn ↦ ?_
    simpa using (Nat.cast_le (α := ℝ).mpr (hbound n hn))
  exact top_unique (htop ▸ nonUnitalSubspaceGrowth_le_nonUnitalGkDim hV)

/-- **Binary word linear-independence criterion**: if `a, b : A` generate linearly independent
non-empty binary words of every positive length `n + 1`, then `nonUnitalGkDim k A = ⊤`. -/
theorem nonUnitalGkDim_eq_top_of_linearIndependent_binaryWords (a b : A)
    (hli : ∀ n : ℕ, LinearIndependent k (binaryWordProd a b (n := n))) :
    nonUnitalGkDim k A = ⊤ := by
  let V : Submodule k A := Submodule.span k ({a, b} : Set A)
  have hV_fin : Module.Finite k V :=
    Module.Finite.span_of_finite k ((Set.finite_singleton b).insert a)
  have ha : a ∈ V := Submodule.subset_span (Set.mem_insert a {b})
  have hb : b ∈ V := Submodule.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))
  refine nonUnitalGkDim_eq_top_of_two_pow_le hV_fin fun m hm ↦ ?_
  cases m with
  | zero => omega
  | succ n =>
    have hfin : Module.Finite k (nonUnitalSubspacePowSum V (n + 1)) :=
      finite_nonUnitalSubspacePowSum hV_fin (n + 1)
    let f : (Fin (n + 1) → Bool) → nonUnitalSubspacePowSum V (n + 1) :=
      fun w ↦ ⟨binaryWordProd a b w, binaryWordProd_mem_nonUnitalSubspacePowSum ha hb w⟩
    have hf_li : LinearIndependent k f :=
      LinearIndependent.of_comp (nonUnitalSubspacePowSum V (n + 1)).subtype (hli n)
    have hcard : Fintype.card (Fin (n + 1) → Bool) = 2 ^ (n + 1) := by
      simp
    exact hcard ▸ hf_li.fintype_card_le_finrank

end Criteria

end ExponentialGrowth

/-! ### Concrete `ℚ`-algebra separation witnesses -/

section Witnesses

private def binaryWordToFreeMonoid : ∀ {n : ℕ}, (Fin (n + 1) → Bool) → FreeMonoid Bool
  | 0, w => FreeMonoid.of (w 0)
  | n + 1, w =>
    binaryWordToFreeMonoid (fun i : Fin (n + 1) ↦ w i.castSucc) *
      FreeMonoid.of (w (Fin.last (n + 1)))

private lemma toList_binaryWordToFreeMonoid :
    ∀ {n : ℕ} (w : Fin (n + 1) → Bool),
      FreeMonoid.toList (binaryWordToFreeMonoid w) = List.ofFn w
  | 0, w => by
    simp [binaryWordToFreeMonoid, List.ofFn_succ]
  | n + 1, w => by
    have ih := toList_binaryWordToFreeMonoid (fun i : Fin (n + 1) ↦ w i.castSucc)
    change FreeMonoid.toList (binaryWordToFreeMonoid (fun i : Fin (n + 1) ↦ w i.castSucc)) ++
        [w (Fin.last (n + 1))] = List.ofFn w
    rw [ih, List.ofFn_succ' (f := w), List.concat_eq_append]

private lemma binaryWordToFreeMonoid_injective (n : ℕ) :
    Function.Injective (binaryWordToFreeMonoid (n := n)) := by
  intro w₁ w₂ h
  have hlist : List.ofFn w₁ = List.ofFn w₂ := by
    rw [← toList_binaryWordToFreeMonoid w₁, ← toList_binaryWordToFreeMonoid w₂, h]
  exact List.ofFn_inj.mp hlist

private lemma equivMonoidAlgebraFreeMonoid_binaryWordProd (k : Type*) [Field k] :
    ∀ {n : ℕ} (w : Fin (n + 1) → Bool),
      FreeAlgebra.equivMonoidAlgebraFreeMonoid
        (binaryWordProd (FreeAlgebra.ι k false) (FreeAlgebra.ι k true) w) =
      MonoidAlgebra.basis (FreeMonoid Bool) k (binaryWordToFreeMonoid w)
  | 0, w => by
    rw [binaryWordProd_zero, binaryWordToFreeMonoid]
    cases h : w 0 <;> simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.basis]
  | n + 1, w => by
    rw [binaryWordProd_succ, map_mul, equivMonoidAlgebraFreeMonoid_binaryWordProd k,
      binaryWordToFreeMonoid]
    have hlast :
        FreeAlgebra.equivMonoidAlgebraFreeMonoid
          (cond (w (Fin.last (n + 1))) (FreeAlgebra.ι k true) (FreeAlgebra.ι k false)) =
        MonoidAlgebra.basis (FreeMonoid Bool) k (FreeMonoid.of (w (Fin.last (n + 1)))) := by
      cases h : w (Fin.last (n + 1)) <;>
        simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.basis]
    rw [hlast]
    simp [MonoidAlgebra.basis]

/-- Separation witness (dimension `0`): `nonUnitalGkDim ℚ ℚ = 0`. -/
theorem nonUnitalGkDim_rat_self : nonUnitalGkDim ℚ ℚ = 0 :=
  nonUnitalGkDim_eq_zero_of_finite ℚ ℚ

/-- Separation witness (dimension `1`): `nonUnitalGkDim ℚ ℚ[X] = 1`. -/
theorem nonUnitalGkDim_rat_polynomial : nonUnitalGkDim ℚ ℚ[X] = 1 :=
  (nonUnitalGkDim_eq_gkDim ℚ ℚ[X]).trans gkDim_rat_polynomial

/-- Separation witness (dimension `⊤`): the free associative `ℚ`-algebra on two generators has
`nonUnitalGkDim ℚ (FreeAlgebra ℚ Bool) = ⊤`. -/
theorem nonUnitalGkDim_freeAlgebra_bool : nonUnitalGkDim ℚ (FreeAlgebra ℚ Bool) = ⊤ := by
  refine nonUnitalGkDim_eq_top_of_linearIndependent_binaryWords
    (FreeAlgebra.ι ℚ false) (FreeAlgebra.ι ℚ true) fun n ↦ ?_
  have hcomp :
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Bool)).toLinearMap ∘
        binaryWordProd (FreeAlgebra.ι ℚ false) (FreeAlgebra.ι ℚ true) (n := n) =
      (MonoidAlgebra.basis (FreeMonoid Bool) ℚ) ∘ binaryWordToFreeMonoid (n := n) := by
    funext w
    exact equivMonoidAlgebraFreeMonoid_binaryWordProd ℚ w
  have hli_comp :
      LinearIndependent ℚ
        ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Bool)).toLinearMap ∘
          binaryWordProd (FreeAlgebra.ι ℚ false) (FreeAlgebra.ι ℚ true) (n := n)) := by
    rw [hcomp]
    exact (MonoidAlgebra.basis (FreeMonoid Bool) ℚ).linearIndependent.comp
      (binaryWordToFreeMonoid (n := n)) (binaryWordToFreeMonoid_injective n)
  exact LinearIndependent.of_comp
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Bool)).toLinearMap hli_comp

end Witnesses

end Algebra
