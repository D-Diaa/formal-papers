module

public import PaperLib.Optimization.IntegerProgramming.DisjunctiveProgramming.Defs

/-!
# Binary Exactness, Perspective Hull Relaxations, and Furman's $\varepsilon$-Approximation

Algebraic and convex-analytic theory of Generalized Disjunctive Programming (GDP) reformulations
and their continuous relaxations: unconditional binary exactness of Big-$M$, Binary
Multiplication, and Perspective Hull reformulations; collapse of the continuous Binary
Multiplication relaxation onto the non-convex union of disjuncts; equivalence of the
Lee–Grossmann convex-combination and Ceria–Soares perspective-hull systems on nonempty coordinate
boxes; the Ceria–Soares convex-hull characterization and its dominance (with strict gap witness)
over continuous Big-$M$ relaxations; Balas's affine perspective-hull specialization; and
pointwise convergence, monotone underestimation, and strict sublevel enlargement of the
Furman–Sawaya–Grossmann $\varepsilon$-perspective approximation.

## Main declarations

- **Binary exactness**: `PaperLib.Optimization.isBigMDisjunctionFeasible_single_iff`,
  `PaperLib.Optimization.exists_isBigMDisjunctionFeasible_binary_iff`,
  `PaperLib.Optimization.isBinMulDisjunctionFeasible_single_iff`,
  `PaperLib.Optimization.exists_isBinMulDisjunctionFeasible_binary_iff`,
  `PaperLib.Optimization.isHullDisjunctionFeasible_single_iff`,
  `PaperLib.Optimization.exists_isHullDisjunctionFeasible_single_iff`,
  `PaperLib.Optimization.exists_isHullDisjunctionFeasible_binary_iff`.
- **Binary-multiplication collapse and Lee–Grossmann equivalence**:
  `PaperLib.Optimization.binMulContinuousRelaxation_eq_disjunctionSet`,
  `PaperLib.Optimization.exists_isConvexCombDisjunctionFeasible_iff_exists_isHull`,
  `PaperLib.Optimization.convexCombContinuousRelaxation_eq_hullContinuousRelaxationSet`.
- **Ceria–Soares convex hull characterization and Big-$M$ dominance**:
  `PaperLib.Optimization.hullLiftedSet`, `PaperLib.Optimization.hullLiftedSet_def`,
  `PaperLib.Optimization.mem_hullLiftedSet_iff`,
  `PaperLib.Optimization.hullContinuousRelaxationSet`,
  `PaperLib.Optimization.hullContinuousRelaxationSet_def`,
  `PaperLib.Optimization.mem_hullContinuousRelaxationSet_iff`,
  `PaperLib.Optimization.bigMContinuousRelaxationSet`,
  `PaperLib.Optimization.bigMContinuousRelaxationSet_def`,
  `PaperLib.Optimization.mem_bigMContinuousRelaxationSet_iff`,
  `PaperLib.Optimization.disjunctionSet_subset_hullContinuousRelaxationSet`,
  `PaperLib.Optimization.hullContinuousRelaxationSet_subset_convexHull`,
  `PaperLib.Optimization.convex_hullLiftedSet_of_convexOn`,
  `PaperLib.Optimization.convex_hullContinuousRelaxationSet_of_convexOn`,
  `PaperLib.Optimization.hullContinuousRelaxationSet_eq_convexHull_of_convexOn`,
  `PaperLib.Optimization.IsHullDisjunctionFeasible.isBigMDisjunctionFeasible_of_convexOn`,
  `PaperLib.Optimization.hullContinuousRelaxationSet_subset_bigMContinuousRelaxationSet`.
- **Balas's affine perspective specialization**:
  `PaperLib.Optimization.realPerspective_affine_eq_of_inScaledBox`,
  `PaperLib.Optimization.realPerspective_affine_nonpos_iff`,
  `PaperLib.Optimization.setOf_realPerspective_affine_nonpos_eq`.
- **Furman $\varepsilon$-perspective convergence and monotone enlargement**:
  `PaperLib.Optimization.tendsto_furmanPerspective_nhdsWithin_zero`,
  `PaperLib.Optimization.furmanPerspective_le_realPerspective_of_convexOn`,
  `PaperLib.Optimization.furmanPerspective_antitone_eps_of_convexOn`,
  `PaperLib.Optimization.exactPerspectiveSet`, `PaperLib.Optimization.exactPerspectiveSet_def`,
  `PaperLib.Optimization.mem_exactPerspectiveSet_iff`,
  `PaperLib.Optimization.furmanRelaxationSet`, `PaperLib.Optimization.furmanRelaxationSet_def`,
  `PaperLib.Optimization.mem_furmanRelaxationSet_iff`,
  `PaperLib.Optimization.exactPerspectiveSet_subset_furmanRelaxationSet`,
  `PaperLib.Optimization.furmanRelaxationSet_mono_eps`,
  `PaperLib.Optimization.furmanPerspective_sq_sub_one`.

## References

- E. Balas, *Disjunctive Programming*, Annals of Discrete Mathematics 5, 1979,
  `doi:10.1016/s0167-5060(08)70342-x`.
- S. Ceria and J. Soares, *Convex programming for disjunctive convex optimization*, Math. Program.
  86, 1999, `doi:10.1007/s101070050106`.
- S. Lee and I. E. Grossmann, *New algorithms for nonlinear generalized disjunctive programming*,
  Comput. Chem. Eng. 24, 2000, `doi:10.1016/s0098-1354(00)00581-0`.
- K. C. Furman, N. W. Sawaya, and I. E. Grossmann, *A computationally useful algebraic
  representation of nonlinear disjunctive convex sets using the perspective function*, Comput.
  Optim. Appl. 76, 2020, `doi:10.1007/s10589-020-00176-0`.
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Binary exactness of Big-$M$, Binary Multiplication, and Perspective Hull -/

section BinaryExactness

variable {ι D : Type*} {J : D → Type*}

/-- Fiberwise binary exactness of Big-$M$: when `M i l` upper-bounds `h i l` on `[xLo, xHi]`,
`(x, Pi.single i₀ 1)` satisfies `IsBigMDisjunctionFeasible` if and only if `x` is feasible for
disjunct `i₀`. -/
theorem isBigMDisjunctionFeasible_single_iff [DecidableEq D]
    {xLo xHi : ι → ℝ} {h : (i : D) → J i → (ι → ℝ) → ℝ} {M : (i : D) → J i → ℝ}
    (hM : ∀ z, InCoordBox xLo xHi z → ∀ i l, h i l z ≤ M i l) (i₀ : D) (x : ι → ℝ) :
    IsBigMDisjunctionFeasible xLo xHi h M x (Pi.single i₀ (1 : ℝ)) ↔
      IsDisjunctFeasible xLo xHi h i₀ x := by
  rw [isBigMDisjunctionFeasible_iff, isDisjunctFeasible_iff]
  refine ⟨fun ⟨hxBox, hBM⟩ ↦ ⟨hxBox, fun l ↦ by simpa using hBM i₀ l⟩, fun ⟨hxBox, hFeas⟩ ↦
    ⟨hxBox, fun i l ↦ ?_⟩⟩
  by_cases hi : i = i₀
  · subst hi; simpa using hFeas l
  · simpa [Pi.single_eq_of_ne hi] using hM x hxBox i l

/-- Projection exactness of Big-$M$ over `IsBinarySimplex`: when `M i l` upper-bounds `h i l` on
`[xLo, xHi]`, `x` admits a binary-simplex Big-$M$ witness if and only if `x` belongs to
`disjunctionSet xLo xHi h`. -/
theorem exists_isBigMDisjunctionFeasible_binary_iff [Fintype D]
    {xLo xHi : ι → ℝ} {h : (i : D) → J i → (ι → ℝ) → ℝ} {M : (i : D) → J i → ℝ}
    (hM : ∀ z, InCoordBox xLo xHi z → ∀ i l, h i l z ≤ M i l) (x : ι → ℝ) :
    (∃ y, IsBinarySimplex y ∧ IsBigMDisjunctionFeasible xLo xHi h M x y) ↔
      x ∈ disjunctionSet xLo xHi h := by
  classical
  rw [mem_disjunctionSet_iff]
  refine ⟨?_, fun ⟨i₀, hx⟩ ↦ ⟨Pi.single i₀ (1 : ℝ), isBinarySimplex_single i₀,
    (isBigMDisjunctionFeasible_single_iff hM i₀ x).mpr hx⟩⟩
  rintro ⟨y, hy, hBM⟩
  obtain ⟨i₀, rfl⟩ := isBinarySimplex_iff_exists_single.mp hy
  exact ⟨i₀, (isBigMDisjunctionFeasible_single_iff hM i₀ x).mp hBM⟩

/-- Unconditional fiberwise binary exactness of Binary Multiplication at `y = Pi.single i₀ 1`. -/
theorem isBinMulDisjunctionFeasible_single_iff [DecidableEq D]
    (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ) (i₀ : D) (x : ι → ℝ) :
    IsBinMulDisjunctionFeasible xLo xHi h x (Pi.single i₀ (1 : ℝ)) ↔
      IsDisjunctFeasible xLo xHi h i₀ x := by
  rw [isBinMulDisjunctionFeasible_iff, isDisjunctFeasible_iff]
  refine ⟨fun ⟨hxBox, hBMul⟩ ↦ ⟨hxBox, fun l ↦ by simpa using hBMul i₀ l⟩, fun ⟨hxBox, hFeas⟩ ↦
    ⟨hxBox, fun i l ↦ ?_⟩⟩
  by_cases hi : i = i₀
  · subst hi; simpa using hFeas l
  · simp [Pi.single_eq_of_ne hi]

/-- Unconditional binary exactness of Binary Multiplication over `IsBinarySimplex`. -/
theorem exists_isBinMulDisjunctionFeasible_binary_iff [Fintype D]
    (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    (∃ y, IsBinarySimplex y ∧ IsBinMulDisjunctionFeasible xLo xHi h x y) ↔
      x ∈ disjunctionSet xLo xHi h := by
  classical
  rw [mem_disjunctionSet_iff]
  refine ⟨?_, fun ⟨i₀, hx⟩ ↦ ⟨Pi.single i₀ (1 : ℝ), isBinarySimplex_single i₀,
    (isBinMulDisjunctionFeasible_single_iff xLo xHi h i₀ x).mpr hx⟩⟩
  rintro ⟨y, hy, hBMul⟩
  obtain ⟨i₀, rfl⟩ := isBinarySimplex_iff_exists_single.mp hy
  exact ⟨i₀, (isBinMulDisjunctionFeasible_single_iff xLo xHi h i₀ x).mp hBMul⟩

/-- Unconditional fiberwise exactness and witness uniqueness of the Perspective Hull system at
`y = Pi.single i₀ 1`: `(x, v, Pi.single i₀ 1)` is Hull-feasible if and only if `v = Pi.single i₀ x`
and `x` is feasible for disjunct `i₀`. -/
theorem isHullDisjunctionFeasible_single_iff [Fintype D] [DecidableEq D]
    (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ) (i₀ : D) (x : ι → ℝ)
    (v : D → ι → ℝ) :
    IsHullDisjunctionFeasible xLo xHi h x v (Pi.single i₀ (1 : ℝ)) ↔
      v = Pi.single i₀ x ∧ IsDisjunctFeasible xLo xHi h i₀ x := by
  rw [isHullDisjunctionFeasible_iff, isDisjunctFeasible_iff]
  constructor
  · rintro ⟨hxSum, hv⟩
    have hv_zero : ∀ i, i ≠ i₀ → v i = 0 := fun i hi ↦
      (inScaledBox_zero_iff xLo xHi (v i)).mp (by simpa [Pi.single_eq_of_ne hi] using (hv i).1)
    have hv_i₀ : v i₀ = x := by
      rw [hxSum]; symm
      exact Finset.sum_eq_single i₀ (fun i _ hi ↦ hv_zero i hi)
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀)))
    have hv_eq : v = Pi.single i₀ x := by
      ext i j
      by_cases hi : i = i₀
      · subst hi; simp [hv_i₀]
      · simp [Pi.single_eq_of_ne hi, hv_zero i hi]
    have hxBox : InCoordBox xLo xHi x :=
      (inScaledBox_one_iff xLo xHi x).mp (by simpa [hv_i₀] using (hv i₀).1)
    exact ⟨hv_eq, hxBox, fun l ↦ by simpa [hv_i₀, TauCeti.realPerspective_one] using (hv i₀).2 l⟩
  · rintro ⟨rfl, hxBox, hxCons⟩
    refine ⟨by simp, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi
      simp only [Pi.single_eq_same]
      exact ⟨(inScaledBox_one_iff xLo xHi x).mpr hxBox,
        fun l ↦ by rw [TauCeti.realPerspective_one]; exact hxCons l⟩
    · simp only [Pi.single_eq_of_ne hi]
      exact ⟨(inScaledBox_zero_iff xLo xHi 0).mpr rfl,
        fun l ↦ by rw [TauCeti.realPerspective_zero_right]⟩

/-- Unconditional fiberwise binary exactness of the Perspective Hull system at
`y = Pi.single i₀ 1`, requiring neither convexity of `h` nor `xLo ≤ xHi`. -/
theorem exists_isHullDisjunctionFeasible_single_iff [Fintype D] [DecidableEq D]
    (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ) (i₀ : D) (x : ι → ℝ) :
    (∃ v, IsHullDisjunctionFeasible xLo xHi h x v (Pi.single i₀ (1 : ℝ))) ↔
      IsDisjunctFeasible xLo xHi h i₀ x := by
  simp only [isHullDisjunctionFeasible_single_iff, exists_eq_left]

/-- Unconditional binary exactness of the Perspective Hull system over `IsBinarySimplex`,
requiring neither convexity of `h` nor `xLo ≤ xHi`. -/
theorem exists_isHullDisjunctionFeasible_binary_iff [Fintype D]
    (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    (∃ v y, IsBinarySimplex y ∧ IsHullDisjunctionFeasible xLo xHi h x v y) ↔
      x ∈ disjunctionSet xLo xHi h := by
  classical
  rw [mem_disjunctionSet_iff]
  constructor
  · rintro ⟨v, y, hy, hHull⟩
    obtain ⟨i₀, rfl⟩ := isBinarySimplex_iff_exists_single.mp hy
    exact ⟨i₀, (exists_isHullDisjunctionFeasible_single_iff xLo xHi h i₀ x).mp ⟨v, hHull⟩⟩
  · rintro ⟨i₀, hx⟩
    obtain ⟨v, hv⟩ := (exists_isHullDisjunctionFeasible_single_iff xLo xHi h i₀ x).mpr hx
    exact ⟨v, Pi.single i₀ (1 : ℝ), isBinarySimplex_single i₀, hv⟩

end BinaryExactness

/-! ### 2. Collapse of the continuous Binary Multiplication relaxation -/

section BinMulCollapse

variable {ι D : Type*} {J : D → Type*}

/-- Collapse of the continuous Binary Multiplication relaxation: projecting `(x, y)` with
`IsUnitSimplex y` and `IsBinMulDisjunctionFeasible xLo xHi h x y` onto `x` yields the exact
unrelaxed union `disjunctionSet xLo xHi h`. -/
theorem binMulContinuousRelaxation_eq_disjunctionSet [Fintype D]
    (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ) :
    {x | ∃ y, IsUnitSimplex y ∧ IsBinMulDisjunctionFeasible xLo xHi h x y} =
      disjunctionSet xLo xHi h := by
  classical
  ext x
  simp only [Set.mem_ofPred_eq, mem_disjunctionSet_iff]
  refine ⟨?_, fun ⟨i₀, hx⟩ ↦ ⟨Pi.single i₀ (1 : ℝ), (isBinarySimplex_single i₀).isUnitSimplex,
    (isBinMulDisjunctionFeasible_single_iff xLo xHi h i₀ x).mpr hx⟩⟩
  rintro ⟨y, hy, hBMul⟩
  obtain ⟨i₀, hypos⟩ := hy.exists_pos
  rw [isBinMulDisjunctionFeasible_iff] at hBMul
  refine ⟨i₀, (isDisjunctFeasible_iff xLo xHi h i₀ x).mpr ⟨hBMul.1, fun l ↦ ?_⟩⟩
  by_contra hgt
  push Not at hgt
  linarith [hBMul.2 i₀ l, mul_pos hypos hgt]

end BinMulCollapse

/-! ### 3. Equivalence of Lee–Grossmann and Perspective Hull systems -/

section LeeGrossmann

variable {ι D : Type*} {J : D → Type*}

/-- Equivalence of the Lee–Grossmann convex-combination system and the Perspective Hull system on
any nonempty coordinate box `xLo ≤ xHi` for every nonnegative weight vector `y ≥ 0`. -/
theorem exists_isConvexCombDisjunctionFeasible_iff_exists_isHull [Fintype D]
    {xLo xHi : ι → ℝ} (hBox : ∀ j, xLo j ≤ xHi j)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (x : ι → ℝ) {y : D → ℝ} (hy : ∀ i, 0 ≤ y i) :
    (∃ xCopy, IsConvexCombDisjunctionFeasible xLo xHi h x xCopy y) ↔
      ∃ v, IsHullDisjunctionFeasible xLo xHi h x v y := by
  classical
  constructor
  · rintro ⟨xCopy, hCC⟩
    rw [isConvexCombDisjunctionFeasible_iff] at hCC
    refine ⟨fun i ↦ y i • xCopy i, (isHullDisjunctionFeasible_iff xLo xHi h x _ y).mpr
      ⟨hCC.1, fun i ↦ ⟨(hCC.2 i).1.smul_inScaledBox (hy i), fun l ↦ ?_⟩⟩⟩
    rcases eq_or_lt_of_le (hy i) with hy0 | hypos
    · rw [← hy0, TauCeti.realPerspective_zero_right]
    · rw [TauCeti.realPerspective_of_pos _ hypos, inv_smul_smul₀ hypos.ne']
      exact (hCC.2 i).2 l
  · rintro ⟨v, hHull⟩
    rw [isHullDisjunctionFeasible_iff] at hHull
    let xCopy : D → ι → ℝ := fun i ↦ if 0 < y i then (y i)⁻¹ • v i else xLo
    have hv_eq : ∀ i, y i • xCopy i = v i := fun i ↦ by
      rcases eq_or_lt_of_le (hy i) with hy0 | hypos
      · have hv0 : v i = 0 := (inScaledBox_zero_iff xLo xHi (v i)).mp (hy0 ▸ (hHull.2 i).1)
        simp [xCopy, ← hy0, hv0]
      · simp [xCopy, hypos, smul_inv_smul₀ hypos.ne']
    refine ⟨xCopy, (isConvexCombDisjunctionFeasible_iff xLo xHi h x xCopy y).mpr
      ⟨by simp [hv_eq, hHull.1], fun i ↦ ?_⟩⟩
    rcases eq_or_lt_of_le (hy i) with hy0 | hypos
    · simp only [xCopy, ← hy0, lt_irrefl, ↓reduceIte, zero_mul, le_refl, implies_true, and_true]
      exact (inCoordBox_iff xLo xHi xLo).mpr fun j ↦ ⟨le_rfl, hBox j⟩
    · simp only [xCopy, hypos, ↓reduceIte]
      refine ⟨(inScaledBox_pos_iff hypos xLo xHi (v i)).mp (hHull.2 i).1, fun l ↦ ?_⟩
      have hp := (hHull.2 i).2 l
      rwa [TauCeti.realPerspective_of_pos _ hypos] at hp

end LeeGrossmann

/-! ### 4. Ceria–Soares convex hull characterization and Big-$M$ dominance -/

section CeriaSoares

variable {ι D : Type*} {J : D → Type*}

/-- Lifted continuous Perspective Hull feasible set in `(ι → ℝ) × (D → ι → ℝ) × (D → ℝ)`. -/
def hullLiftedSet [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) : Set ((ι → ℝ) × (D → ι → ℝ) × (D → ℝ)) :=
  {p | IsUnitSimplex p.2.2 ∧ IsHullDisjunctionFeasible xLo xHi h p.1 p.2.1 p.2.2}

/-- Definitional equality for `hullLiftedSet`. -/
theorem hullLiftedSet_def [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) :
    hullLiftedSet xLo xHi h =
      {p | IsUnitSimplex p.2.2 ∧ IsHullDisjunctionFeasible xLo xHi h p.1 p.2.1 p.2.2} := by rfl

/-- Membership characterization for `hullLiftedSet`. -/
@[simp, grind =]
theorem mem_hullLiftedSet_iff [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (p : (ι → ℝ) × (D → ι → ℝ) × (D → ℝ)) :
    p ∈ hullLiftedSet xLo xHi h ↔
      IsUnitSimplex p.2.2 ∧ IsHullDisjunctionFeasible xLo xHi h p.1 p.2.1 p.2.2 := by rfl

/-- Projected continuous Perspective Hull relaxation set in `ι → ℝ`. -/
def hullContinuousRelaxationSet [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) : Set (ι → ℝ) :=
  {x | ∃ v y, IsUnitSimplex y ∧ IsHullDisjunctionFeasible xLo xHi h x v y}

/-- Definitional equality for `hullContinuousRelaxationSet`. -/
theorem hullContinuousRelaxationSet_def [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) :
    hullContinuousRelaxationSet xLo xHi h =
      {x | ∃ v y, IsUnitSimplex y ∧ IsHullDisjunctionFeasible xLo xHi h x v y} := by rfl

/-- Membership characterization for `hullContinuousRelaxationSet`. -/
@[grind =]
theorem mem_hullContinuousRelaxationSet_iff [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    x ∈ hullContinuousRelaxationSet xLo xHi h ↔
      ∃ v y, IsUnitSimplex y ∧ IsHullDisjunctionFeasible xLo xHi h x v y := by rfl

/-- Projected continuous Big-$M$ relaxation set in `ι → ℝ`. -/
def bigMContinuousRelaxationSet [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (M : (i : D) → J i → ℝ) : Set (ι → ℝ) :=
  {x | ∃ y, IsUnitSimplex y ∧ IsBigMDisjunctionFeasible xLo xHi h M x y}

/-- Definitional equality for `bigMContinuousRelaxationSet`. -/
theorem bigMContinuousRelaxationSet_def [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (M : (i : D) → J i → ℝ) :
    bigMContinuousRelaxationSet xLo xHi h M =
      {x | ∃ y, IsUnitSimplex y ∧ IsBigMDisjunctionFeasible xLo xHi h M x y} := by rfl

/-- Membership characterization for `bigMContinuousRelaxationSet`. -/
@[grind =]
theorem mem_bigMContinuousRelaxationSet_iff [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (M : (i : D) → J i → ℝ) (x : ι → ℝ) :
    x ∈ bigMContinuousRelaxationSet xLo xHi h M ↔
      ∃ y, IsUnitSimplex y ∧ IsBigMDisjunctionFeasible xLo xHi h M x y := by rfl

/-- On any nonempty coordinate box `xLo ≤ xHi`, the continuous Lee–Grossmann relaxation projects to
`hullContinuousRelaxationSet xLo xHi h`. -/
theorem convexCombContinuousRelaxation_eq_hullContinuousRelaxationSet [Fintype D]
    {xLo xHi : ι → ℝ} (hBox : ∀ j, xLo j ≤ xHi j) (h : (i : D) → J i → (ι → ℝ) → ℝ) :
    {x | ∃ xCopy y, IsUnitSimplex y ∧ IsConvexCombDisjunctionFeasible xLo xHi h x xCopy y} =
      hullContinuousRelaxationSet xLo xHi h := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_hullContinuousRelaxationSet_iff]
  constructor
  · rintro ⟨xCopy, y, hy, hCC⟩
    have hy0 : ∀ i, 0 ≤ y i := fun i ↦ ((isUnitSimplex_iff y).mp hy).1 i |>.1
    obtain ⟨v, hv⟩ :=
      (exists_isConvexCombDisjunctionFeasible_iff_exists_isHull hBox h x hy0).mp ⟨xCopy, hCC⟩
    exact ⟨v, y, hy, hv⟩
  · rintro ⟨v, y, hy, hHull⟩
    have hy0 : ∀ i, 0 ≤ y i := fun i ↦ ((isUnitSimplex_iff y).mp hy).1 i |>.1
    obtain ⟨xCopy, hxCopy⟩ :=
      (exists_isConvexCombDisjunctionFeasible_iff_exists_isHull hBox h x hy0).mpr ⟨v, hHull⟩
    exact ⟨xCopy, y, hy, hxCopy⟩

/-- Unconditional inner inclusion: `disjunctionSet xLo xHi h` is always contained in
`hullContinuousRelaxationSet xLo xHi h`. -/
theorem disjunctionSet_subset_hullContinuousRelaxationSet [Fintype D]
    (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ) :
    disjunctionSet xLo xHi h ⊆ hullContinuousRelaxationSet xLo xHi h := by
  intro x hx
  obtain ⟨v, y, hy, hHull⟩ := (exists_isHullDisjunctionFeasible_binary_iff xLo xHi h x).mpr hx
  exact (mem_hullContinuousRelaxationSet_iff xLo xHi h x).mpr ⟨v, y, hy.isUnitSimplex, hHull⟩

/-- Unconditional convex-hull outer bound: without assuming convexity of `h`, every point in
`hullContinuousRelaxationSet xLo xHi h` is a convex combination of points in
`disjunctionSet xLo xHi h`. -/
theorem hullContinuousRelaxationSet_subset_convexHull [Fintype D]
    (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ) :
    hullContinuousRelaxationSet xLo xHi h ⊆ convexHull ℝ (disjunctionSet xLo xHi h) := by
  classical
  intro x hx
  obtain ⟨v, y, hy, hHull⟩ := (mem_hullContinuousRelaxationSet_iff xLo xHi h x).mp hx
  rw [isUnitSimplex_iff] at hy
  rw [isHullDisjunctionFeasible_iff] at hHull
  let Dpos : Finset D := Finset.univ.filter fun i ↦ 0 < y i
  have hy_zero : ∀ i, i ∉ Dpos → y i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hy.1 i).1
  have hv_zero : ∀ i, i ∉ Dpos → v i = 0 := fun i hi ↦
    (inScaledBox_zero_iff xLo xHi (v i)).mp (hy_zero i hi ▸ (hHull.2 i).1)
  have hy_sum : ∑ i ∈ Dpos, y i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ Dpos) (fun i _ hi ↦ hy_zero i hi), hy.2]
  let u : D → ι → ℝ := fun i ↦ (y i)⁻¹ • v i
  have hu_mem : ∀ i ∈ Dpos, u i ∈ convexHull ℝ (disjunctionSet xLo xHi h) := fun i hi ↦ by
    have hypos : 0 < y i := (Finset.mem_filter.mp hi).2
    apply subset_convexHull ℝ (disjunctionSet xLo xHi h)
    refine (mem_disjunctionSet_iff xLo xHi h _).mpr
      ⟨i, (isDisjunctFeasible_iff xLo xHi h i (u i)).mpr
        ⟨(inScaledBox_pos_iff hypos xLo xHi (v i)).mp (hHull.2 i).1, fun l ↦ ?_⟩⟩
    have hp := (hHull.2 i).2 l
    rw [TauCeti.realPerspective_of_pos _ hypos] at hp
    by_contra hgt; push Not at hgt; linarith [mul_pos hypos hgt]
  have hx_eq : x = ∑ i ∈ Dpos, y i • u i := by
    calc
      x = ∑ i, v i := hHull.1
      _ = ∑ i ∈ Dpos, v i :=
        (Finset.sum_subset (Finset.subset_univ Dpos) (fun i _ hi ↦ hv_zero i hi)).symm
      _ = ∑ i ∈ Dpos, y i • u i := Finset.sum_congr rfl fun i hi ↦
        (smul_inv_smul₀ (Finset.mem_filter.mp hi).2.ne' (v i)).symm
  rw [hx_eq]
  exact (convex_convexHull ℝ (disjunctionSet xLo xHi h)).sum_mem
    (fun i _ ↦ (hy.1 i).1) hy_sum hu_mem

/-- Joint convexity of the lifted Perspective Hull set `hullLiftedSet xLo xHi h` whenever every
constraint `h i l` is convex on `coordBoxSet xLo xHi`. -/
theorem convex_hullLiftedSet_of_convexOn [Fintype D] {xLo xHi : ι → ℝ}
    {h : (i : D) → J i → (ι → ℝ) → ℝ}
    (hConv : ∀ i l, ConvexOn ℝ (coordBoxSet xLo xHi) (h i l)) :
    Convex ℝ (hullLiftedSet xLo xHi h) := by
  rintro ⟨x₁, v₁, y₁⟩ hp₁ ⟨x₂, v₂, y₂⟩ hp₂ a b ha hb hab
  rw [mem_hullLiftedSet_iff] at hp₁ hp₂ ⊢
  have hy_mem : a • y₁ + b • y₂ ∈ unitSimplexSet D :=
    convex_unitSimplexSet ((mem_unitSimplexSet_iff y₁).mpr hp₁.1)
      ((mem_unitSimplexSet_iff y₂).mpr hp₂.1) ha hb hab
  refine ⟨(mem_unitSimplexSet_iff _).mp hy_mem, ?_⟩
  have hy₁0 : ∀ i, 0 ≤ y₁ i := fun i ↦ ((isUnitSimplex_iff y₁).mp hp₁.1).1 i |>.1
  have hy₂0 : ∀ i, 0 ≤ y₂ i := fun i ↦ ((isUnitSimplex_iff y₂).mp hp₂.1).1 i |>.1
  rcases (isHullDisjunctionFeasible_iff xLo xHi h x₁ v₁ y₁).mp hp₁.2 with ⟨hx₁, hv₁⟩
  rcases (isHullDisjunctionFeasible_iff xLo xHi h x₂ v₂ y₂).mp hp₂.2 with ⟨hx₂, hv₂⟩
  rw [isHullDisjunctionFeasible_iff]
  refine ⟨?_, fun i ↦ ⟨?_, fun l ↦ ?_⟩⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, hx₁, hx₂, Finset.smul_sum, Finset.sum_add_distrib]
  · rw [inScaledBox_iff]
    intro j
    have hb₁ := ((inScaledBox_iff xLo xHi (v₁ i) (y₁ i)).mp (hv₁ i).1) j
    have hb₂ := ((inScaledBox_iff xLo xHi (v₂ i) (y₂ i)).mp (hv₂ i).1) j
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hb₁.1 ha, mul_le_mul_of_nonneg_left hb₂.1 hb],
      by linarith [mul_le_mul_of_nonneg_left hb₁.2 ha, mul_le_mul_of_nonneg_left hb₂.2 hb]⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hay₁ : 0 ≤ a * y₁ i := mul_nonneg ha (hy₁0 i)
    have hby₂ : 0 ≤ b * y₂ i := mul_nonneg hb (hy₂0 i)
    rcases eq_or_lt_of_le (add_nonneg hay₁ hby₂) with hy_zero | hy_pos
    · rw [← hy_zero, TauCeti.realPerspective_zero_right]
    · rcases eq_or_lt_of_le hay₁ with hay₁_zero | hay₁_pos
      · have hav₁ : a • v₁ i = 0 := by
          rcases mul_eq_zero.mp hay₁_zero.symm with rfl | hy₁_zero
          · simp
          · simp [(inScaledBox_zero_iff xLo xHi (v₁ i)).mp (hy₁_zero ▸ (hv₁ i).1)]
        have hby₂_pos : 0 < b * y₂ i := by linarith
        have hb_pos : 0 < b := pos_of_mul_pos_left hby₂_pos (hy₂0 i)
        have hy₂_pos : 0 < y₂ i := pos_of_mul_pos_right hby₂_pos hb
        have hpair : (a • v₁ i + b • v₂ i, a * y₁ i + b * y₂ i) = b • (v₂ i, y₂ i) := by
          ext <;> simp [hav₁, ← hay₁_zero]
        rw [hpair, TauCeti.realPerspective_smul_of_pos (h i l) hb_pos hy₂_pos]
        exact mul_nonpos_of_nonneg_of_nonpos hb ((hv₂ i).2 l)
      · rcases eq_or_lt_of_le hby₂ with hby₂_zero | hby₂_pos
        · have hbv₂ : b • v₂ i = 0 := by
            rcases mul_eq_zero.mp hby₂_zero.symm with rfl | hy₂_zero
            · simp
            · simp [(inScaledBox_zero_iff xLo xHi (v₂ i)).mp (hy₂_zero ▸ (hv₂ i).1)]
          have ha_pos : 0 < a := pos_of_mul_pos_left hay₁_pos (hy₁0 i)
          have hy₁_pos : 0 < y₁ i := pos_of_mul_pos_right hay₁_pos ha
          have hpair : (a • v₁ i + b • v₂ i, a * y₁ i + b * y₂ i) = a • (v₁ i, y₁ i) := by
            ext <;> simp [hbv₂, ← hby₂_zero]
          rw [hpair, TauCeti.realPerspective_smul_of_pos (h i l) ha_pos hy₁_pos]
          exact mul_nonpos_of_nonneg_of_nonpos ha ((hv₁ i).2 l)
        · have hy₁_pos : 0 < y₁ i := pos_of_mul_pos_right hay₁_pos ha
          have hy₂_pos : 0 < y₂ i := pos_of_mul_pos_right hby₂_pos hb
          have hcone₁ : (v₁ i, y₁ i) ∈
              {q : (ι → ℝ) × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ coordBoxSet xLo xHi} :=
            ⟨hy₁_pos, (mem_coordBoxSet_iff xLo xHi _).mpr
              ((inScaledBox_pos_iff hy₁_pos xLo xHi (v₁ i)).mp (hv₁ i).1)⟩
          have hcone₂ : (v₂ i, y₂ i) ∈
              {q : (ι → ℝ) × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ coordBoxSet xLo xHi} :=
            ⟨hy₂_pos, (mem_coordBoxSet_iff xLo xHi _).mpr
              ((inScaledBox_pos_iff hy₂_pos xLo xHi (v₂ i)).mp (hv₂ i).1)⟩
          have hineq :=
            (TauCeti.convexOn_realPerspective (hConv i l)).2 hcone₁ hcone₂ ha hb hab
          simp only [smul_eq_mul] at hineq
          exact hineq.trans (add_nonpos
            (mul_nonpos_of_nonneg_of_nonpos ha ((hv₁ i).2 l))
            (mul_nonpos_of_nonneg_of_nonpos hb ((hv₂ i).2 l)))

/-- Convexity of the projected Perspective Hull relaxation `hullContinuousRelaxationSet xLo xHi h`
whenever every constraint `h i l` is convex on `coordBoxSet xLo xHi`. -/
theorem convex_hullContinuousRelaxationSet_of_convexOn [Fintype D] {xLo xHi : ι → ℝ}
    {h : (i : D) → J i → (ι → ℝ) → ℝ}
    (hConv : ∀ i l, ConvexOn ℝ (coordBoxSet xLo xHi) (h i l)) :
    Convex ℝ (hullContinuousRelaxationSet xLo xHi h) := by
  have hImg : LinearMap.fst ℝ (ι → ℝ) ((D → ι → ℝ) × (D → ℝ)) '' hullLiftedSet xLo xHi h =
      hullContinuousRelaxationSet xLo xHi h := by
    ext x; simp [mem_hullLiftedSet_iff, mem_hullContinuousRelaxationSet_iff]
  rw [← hImg]
  exact (convex_hullLiftedSet_of_convexOn hConv).linear_image _

/-- Ceria–Soares convex hull theorem: when every constraint `h i l` is convex on
`coordBoxSet xLo xHi`, the continuous Perspective Hull relaxation coincides with
`convexHull ℝ (disjunctionSet xLo xHi h)`. -/
theorem hullContinuousRelaxationSet_eq_convexHull_of_convexOn [Fintype D] {xLo xHi : ι → ℝ}
    {h : (i : D) → J i → (ι → ℝ) → ℝ}
    (hConv : ∀ i l, ConvexOn ℝ (coordBoxSet xLo xHi) (h i l)) :
    hullContinuousRelaxationSet xLo xHi h = convexHull ℝ (disjunctionSet xLo xHi h) :=
  Set.Subset.antisymm (hullContinuousRelaxationSet_subset_convexHull xLo xHi h)
    (convexHull_min (disjunctionSet_subset_hullContinuousRelaxationSet xLo xHi h)
      (convex_hullContinuousRelaxationSet_of_convexOn hConv))

/-- Fiberwise dominance of the Perspective Hull relaxation over Big-$M$: if every `h i l` is convex
on `coordBoxSet xLo xHi` and bounded above by `M i l` on `[xLo, xHi]`, then any Hull-feasible tuple
`(x, v, y)` with `IsUnitSimplex y` yields a Big-$M$-feasible pair `(x, y)`. -/
theorem IsHullDisjunctionFeasible.isBigMDisjunctionFeasible_of_convexOn [Fintype D]
    {xLo xHi : ι → ℝ} {h : (i : D) → J i → (ι → ℝ) → ℝ} {M : (i : D) → J i → ℝ}
    {x : ι → ℝ} {v : D → ι → ℝ} {y : D → ℝ}
    (hx : IsHullDisjunctionFeasible xLo xHi h x v y) (hy : IsUnitSimplex y)
    (hConv : ∀ i l, ConvexOn ℝ (coordBoxSet xLo xHi) (h i l))
    (hM : ∀ z, InCoordBox xLo xHi z → ∀ i l, h i l z ≤ M i l) :
    IsBigMDisjunctionFeasible xLo xHi h M x y := by
  classical
  have hxBox : InCoordBox xLo xHi x := hx.inCoordBox hy
  rw [isBigMDisjunctionFeasible_iff]
  refine ⟨hxBox, fun i l ↦ ?_⟩
  rcases (isUnitSimplex_iff y).mp hy with ⟨hyBounds, hySum⟩
  rcases (isHullDisjunctionFeasible_iff xLo xHi h x v y).mp hx with ⟨hxSum, hv⟩
  rcases eq_or_lt_of_le (hyBounds i).1 with hy0 | hypos
  · rw [← hy0, sub_zero, mul_one]; exact hM x hxBox i l
  · rcases eq_or_lt_of_le (hyBounds i).2 with hy1 | hy_lt1
    · have hy_rest : ∑ k ∈ Finset.univ.erase i, y k = 0 := by
        linarith [Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)]
      have hv_rest : ∀ k ∈ Finset.univ.erase i, v k = 0 := fun k hk ↦ by
        have hyk0 : y k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ (hyBounds m).1)).mp hy_rest k hk
        exact (inScaledBox_zero_iff xLo xHi (v k)).mp (hyk0 ▸ (hv k).1)
      have hx_eq : x = v i := by
        rw [hxSum, ← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i),
          Finset.sum_eq_zero hv_rest, add_zero]
      have hp := (hv i).2 l
      rw [hy1, TauCeti.realPerspective_one, ← hx_eq] at hp
      simpa [hy1] using hp
    · have h1my : 0 < 1 - y i := sub_pos.mpr hy_lt1
      let u : ι → ℝ := (y i)⁻¹ • v i
      let vRest : ι → ℝ := ∑ k ∈ Finset.univ.erase i, v k
      let w : ι → ℝ := (1 - y i)⁻¹ • vRest
      have huBox : u ∈ coordBoxSet xLo xHi :=
        (mem_coordBoxSet_iff xLo xHi u).mpr
          ((inScaledBox_pos_iff hypos xLo xHi (v i)).mp (hv i).1)
      have huCons : h i l u ≤ 0 := by
        have hp := (hv i).2 l
        rw [TauCeti.realPerspective_of_pos _ hypos] at hp
        by_contra hgt; push Not at hgt; linarith [mul_pos hypos hgt]
      have hyRest : ∑ k ∈ Finset.univ.erase i, y k = 1 - y i := by
        linarith [Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)]
      have hvRestBox : InScaledBox xLo xHi vRest (1 - y i) := by
        rw [inScaledBox_iff]
        intro j
        have hlo : ∑ k ∈ Finset.univ.erase i, xLo j * y k ≤ ∑ k ∈ Finset.univ.erase i, v k j :=
          Finset.sum_le_sum fun k _ ↦ ((inScaledBox_iff xLo xHi (v k) (y k)).mp (hv k).1 j).1
        have hhi : ∑ k ∈ Finset.univ.erase i, v k j ≤ ∑ k ∈ Finset.univ.erase i, xHi j * y k :=
          Finset.sum_le_sum fun k _ ↦ ((inScaledBox_iff xLo xHi (v k) (y k)).mp (hv k).1 j).2
        simp only [← Finset.mul_sum, hyRest] at hlo hhi
        simp only [vRest, Finset.sum_apply]; exact ⟨hlo, hhi⟩
      have hwBox : w ∈ coordBoxSet xLo xHi :=
        (mem_coordBoxSet_iff xLo xHi w).mpr
          ((inScaledBox_pos_iff h1my xLo xHi vRest).mp hvRestBox)
      have hwM : h i l w ≤ M i l := hM w ((mem_coordBoxSet_iff xLo xHi w).mp hwBox) i l
      have hx_comb : y i • u + (1 - y i) • w = x := by
        rw [smul_inv_smul₀ hypos.ne' (v i), smul_inv_smul₀ h1my.ne' vRest, hxSum,
          ← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)]
      have hconv_ineq := (hConv i l).2 huBox hwBox hypos.le h1my.le (add_sub_cancel (y i) 1)
      rw [hx_comb] at hconv_ineq
      simp only [smul_eq_mul] at hconv_ineq
      linarith [mul_nonpos_of_nonneg_of_nonpos hypos.le huCons,
        mul_le_mul_of_nonneg_left hwM h1my.le]

/-- Projected dominance of the continuous Perspective Hull relaxation over the continuous Big-$M$
relaxation under convexity of `h i l` on `coordBoxSet xLo xHi` and valid box bounds `M i l`. -/
theorem hullContinuousRelaxationSet_subset_bigMContinuousRelaxationSet [Fintype D]
    {xLo xHi : ι → ℝ} {h : (i : D) → J i → (ι → ℝ) → ℝ} {M : (i : D) → J i → ℝ}
    (hConv : ∀ i l, ConvexOn ℝ (coordBoxSet xLo xHi) (h i l))
    (hM : ∀ z, InCoordBox xLo xHi z → ∀ i l, h i l z ≤ M i l) :
    hullContinuousRelaxationSet xLo xHi h ⊆ bigMContinuousRelaxationSet xLo xHi h M := by
  intro x hx
  obtain ⟨v, y, hy, hHull⟩ := (mem_hullContinuousRelaxationSet_iff xLo xHi h x).mp hx
  exact (mem_bigMContinuousRelaxationSet_iff xLo xHi h M x).mpr
    ⟨y, hy, hHull.isBigMDisjunctionFeasible_of_convexOn hy hConv hM⟩

/-- Concrete one-dimensional affine witness showing that `hullContinuousRelaxationSet` can be a
strict subset of `bigMContinuousRelaxationSet` even with tightest-possible box Big-$M$ constants:
on `[0, 6]` with `C₁ = {1}` and `C₂ = {3}`, `4` belongs to `bigMContinuousRelaxationSet` but not
`hullContinuousRelaxationSet`. -/
private theorem exists_strict_bigM_hull_gap_witness :
    ∃ (xLo xHi : Fin 1 → ℝ) (h : Fin 2 → Fin 2 → (Fin 1 → ℝ) → ℝ)
      (M : Fin 2 → Fin 2 → ℝ),
      xLo = (fun _ ↦ 0) ∧ xHi = (fun _ ↦ 6) ∧
      disjunctSet xLo xHi h 0 = {fun _ ↦ 1} ∧
      disjunctSet xLo xHi h 1 = {fun _ ↦ 3} ∧
      (∀ i l, ConvexOn ℝ (coordBoxSet xLo xHi) (h i l)) ∧
      (∀ z, InCoordBox xLo xHi z → ∀ i l, h i l z ≤ M i l) ∧
      (∀ i l, ∃ z, InCoordBox xLo xHi z ∧ h i l z = M i l) ∧
      (fun _ : Fin 1 ↦ (4 : ℝ)) ∈
        bigMContinuousRelaxationSet xLo xHi h M \ hullContinuousRelaxationSet xLo xHi h ∧
      hullContinuousRelaxationSet xLo xHi h ⊂ bigMContinuousRelaxationSet xLo xHi h M := by
  let xLo : Fin 1 → ℝ := fun _ ↦ 0
  let xHi : Fin 1 → ℝ := fun _ ↦ 6
  let h : Fin 2 → Fin 2 → (Fin 1 → ℝ) → ℝ := fun i l x ↦
    match i, l with
    | 0, 0 => x 0 - 1
    | 0, 1 => 1 - x 0
    | 1, 0 => x 0 - 3
    | 1, 1 => 3 - x 0
  let M : Fin 2 → Fin 2 → ℝ := fun i l ↦
    match i, l with
    | 0, 0 => 5
    | 0, 1 => 1
    | 1, 0 => 3
    | 1, 1 => 3
  have hC0 : disjunctSet xLo xHi h 0 = {fun _ ↦ 1} := by
    ext x
    simp only [mem_disjunctSet_iff, isDisjunctFeasible_iff, inCoordBox_iff, Fin.forall_fin_one,
      Fin.forall_fin_two, Set.mem_singleton_iff, xLo, xHi, h]
    exact ⟨fun ⟨_, _h0, _h1⟩ ↦ funext fun j ↦ by rw [Subsingleton.elim j 0]; linarith,
      fun hEq ↦ by subst hEq; norm_num⟩
  have hC1 : disjunctSet xLo xHi h 1 = {fun _ ↦ 3} := by
    ext x
    simp only [mem_disjunctSet_iff, isDisjunctFeasible_iff, inCoordBox_iff, Fin.forall_fin_one,
      Fin.forall_fin_two, Set.mem_singleton_iff, xLo, xHi, h]
    exact ⟨fun ⟨_, _h0, _h1⟩ ↦ funext fun j ↦ by rw [Subsingleton.elim j 0]; linarith,
      fun hEq ↦ by subst hEq; norm_num⟩
  have hConv : ∀ i l, ConvexOn ℝ (coordBoxSet xLo xHi) (h i l) := fun i l ↦ by
    refine ⟨convex_coordBoxSet xLo xHi, fun u _ w _ a b _ _ hab ↦ ?_⟩
    fin_cases i <;> fin_cases l <;>
      simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> linarith
  have hM : ∀ z, InCoordBox xLo xHi z → ∀ i l, h i l z ≤ M i l := fun z hz i l ↦ by
    have hz0 := (inCoordBox_iff xLo xHi z).mp hz 0
    fin_cases i <;> fin_cases l <;> simp only [h, M, xLo, xHi] at hz0 ⊢ <;> linarith
  have hMatt : ∀ i l, ∃ z, InCoordBox xLo xHi z ∧ h i l z = M i l := fun i l ↦ by
    fin_cases i <;> fin_cases l
    · exact ⟨fun _ ↦ 6, by simp [inCoordBox_iff, xLo, xHi], by simp [h, M]; norm_num⟩
    · exact ⟨fun _ ↦ 0, by simp [inCoordBox_iff, xLo, xHi], by simp [h, M]⟩
    · exact ⟨fun _ ↦ 6, by simp [inCoordBox_iff, xLo, xHi], by simp [h, M]; norm_num⟩
    · exact ⟨fun _ ↦ 0, by simp [inCoordBox_iff, xLo, xHi], by simp [h, M]⟩
  have h4_BM : (fun _ : Fin 1 ↦ (4 : ℝ)) ∈ bigMContinuousRelaxationSet xLo xHi h M := by
    rw [mem_bigMContinuousRelaxationSet_iff]
    let y : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    refine ⟨y, ?_, ?_⟩
    · rw [isUnitSimplex_iff]; simp only [Fin.forall_fin_two, Fin.sum_univ_two, y]; norm_num
    · rw [isBigMDisjunctionFeasible_iff]
      refine ⟨by simp [inCoordBox_iff, xLo, xHi]; norm_num, fun i l ↦ ?_⟩
      fin_cases i <;> fin_cases l <;> simp only [h, M, y] <;> norm_num
  have h4_not_hull : (fun _ : Fin 1 ↦ (4 : ℝ)) ∉ hullContinuousRelaxationSet xLo xHi h := by
    intro hmem
    have hconv_mem := hullContinuousRelaxationSet_subset_convexHull xLo xHi h hmem
    have hSub : disjunctionSet xLo xHi h ⊆ {z : Fin 1 → ℝ | z 0 ≤ 3} := by
      intro z hz
      obtain ⟨i, hzi⟩ := (mem_disjunctionSet_iff xLo xHi h z).mp hz
      fin_cases i
      · have hz1 : z = fun _ ↦ 1 := by simpa [hC0] using (mem_disjunctSet_iff xLo xHi h 0 z).mpr hzi
        simp [hz1]
      · have hz3 : z = fun _ ↦ 3 := by simpa [hC1] using (mem_disjunctSet_iff xLo xHi h 1 z).mpr hzi
        simp [hz3]
    have hHalfConv : Convex ℝ {z : Fin 1 → ℝ | z 0 ≤ 3} := fun u hu w hw a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hw ⊢; nlinarith
    have hle : ((fun _ : Fin 1 ↦ (4 : ℝ)) 0) ≤ 3 := convexHull_min hSub hHalfConv hconv_mem
    norm_num at hle
  have hSubBM := hullContinuousRelaxationSet_subset_bigMContinuousRelaxationSet hConv hM
  exact ⟨xLo, xHi, h, M, rfl, rfl, hC0, hC1, hConv, hM, hMatt, ⟨h4_BM, h4_not_hull⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨hSubBM, fun hEq ↦ h4_not_hull (hEq ▸ h4_BM)⟩⟩

end CeriaSoares

/-! ### 5. Balas's affine perspective hull specialization -/

section AffineHull

variable {ι : Type*}

/-- Balas's affine perspective identity: on `InScaledBox xLo xHi v y` with `0 ≤ y`, the closure
perspective of `x ↦ a ⬝ᵥ x - b` simplifies to the linear form `a ⬝ᵥ v - b * y`. -/
theorem realPerspective_affine_eq_of_inScaledBox [Fintype ι] (a xLo xHi : ι → ℝ) (b : ℝ)
    {v : ι → ℝ} {y : ℝ} (hv : InScaledBox xLo xHi v y) (hy : 0 ≤ y) :
    TauCeti.realPerspective (fun x ↦ a ⬝ᵥ x - b) (v, y) = a ⬝ᵥ v - b * y := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · obtain rfl := (inScaledBox_zero_iff xLo xHi v).mp hv; simp
  · rw [TauCeti.realPerspective_of_pos _ hypos, dotProduct_smul, smul_eq_mul]
    field_simp [hypos.ne']

/-- Balas's affine perspective inequality characterization: on `InScaledBox xLo xHi v y` with
`0 ≤ y`, `TauCeti.realPerspective (fun x ↦ a ⬝ᵥ x - b) (v, y) ≤ 0` holds if and only if
`a ⬝ᵥ v ≤ b * y`. -/
theorem realPerspective_affine_nonpos_iff [Fintype ι] (a xLo xHi : ι → ℝ) (b : ℝ)
    {v : ι → ℝ} {y : ℝ} (hv : InScaledBox xLo xHi v y) (hy : 0 ≤ y) :
    TauCeti.realPerspective (fun x ↦ a ⬝ᵥ x - b) (v, y) ≤ 0 ↔ a ⬝ᵥ v ≤ b * y := by
  rw [realPerspective_affine_eq_of_inScaledBox a xLo xHi b hv hy, sub_nonpos]

/-- Set-level affine perspective specialization on `InScaledBox xLo xHi` with `0 ≤ y`. -/
theorem setOf_realPerspective_affine_nonpos_eq [Fintype ι] (a xLo xHi : ι → ℝ) (b : ℝ) :
    {p : (ι → ℝ) × ℝ |
      TauCeti.realPerspective (fun x ↦ a ⬝ᵥ x - b) p ≤ 0 ∧
        InScaledBox xLo xHi p.1 p.2 ∧ 0 ≤ p.2} =
    {p : (ι → ℝ) × ℝ | a ⬝ᵥ p.1 ≤ b * p.2 ∧ InScaledBox xLo xHi p.1 p.2 ∧ 0 ≤ p.2} := by
  ext ⟨v, y⟩
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hp, hv, hy⟩ ↦ ⟨(realPerspective_affine_nonpos_iff a xLo xHi b hv hy).mp hp, hv, hy⟩,
    fun ⟨hp, hv, hy⟩ ↦ ⟨(realPerspective_affine_nonpos_iff a xLo xHi b hv hy).mpr hp, hv, hy⟩⟩

end AffineHull

/-! ### 6. Furman $\varepsilon$-perspective convergence and monotone enlargement -/

section FurmanTopology

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- Pointwise convergence of Furman's $\varepsilon$-perspective to
`TauCeti.realPerspective g (v, y)` as `ε → 0⁺` for `0 ≤ y`, assuming `y = 0 → v = 0` and continuity
of `g` at `y⁻¹ • v` when `0 < y`. -/
theorem tendsto_furmanPerspective_nhdsWithin_zero {g : E → ℝ} {v : E} {y : ℝ}
    (hy0 : 0 ≤ y) (hv0 : y = 0 → v = 0) (hcont : 0 < y → ContinuousAt g (y⁻¹ • v)) :
    Filter.Tendsto (fun ε ↦ furmanPerspective ε g v y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (TauCeti.realPerspective g (v, y))) := by
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · obtain rfl := hv0 rfl
    simp only [furmanPerspective_zero_zero, TauCeti.realPerspective_zero_right]
    exact tendsto_const_nhds
  · rw [TauCeti.realPerspective_of_pos g hypos]
    have hscale : Filter.Tendsto (fun ε : ℝ ↦ furmanScale ε y) (nhds 0) (nhds y) := by
      have h1 : Filter.Tendsto (fun ε : ℝ ↦ (1 - ε) * y + ε) (nhds 0)
          (nhds ((1 - 0) * y + 0)) :=
        ((tendsto_const_nhds.sub Filter.tendsto_id).mul tendsto_const_nhds).add Filter.tendsto_id
      simpa [furmanScale_apply] using h1
    have hsmul : Filter.Tendsto (fun ε : ℝ ↦ (furmanScale ε y)⁻¹ • v) (nhds 0) (nhds (y⁻¹ • v)) :=
      (hscale.inv₀ hypos.ne').smul tendsto_const_nhds
    have hg_tend : Filter.Tendsto (fun ε : ℝ ↦ g ((furmanScale ε y)⁻¹ • v))
        (nhds 0) (nhds (g (y⁻¹ • v))) := (hcont hypos).tendsto.comp hsmul
    have hrem : Filter.Tendsto (fun ε : ℝ ↦ ε * g 0 * (1 - y)) (nhds 0) (nhds 0) := by
      have h0 : Filter.Tendsto (fun ε : ℝ ↦ ε * g 0 * (1 - y)) (nhds 0)
          (nhds ((0 : ℝ) * g 0 * (1 - y))) :=
        (Filter.tendsto_id.mul tendsto_const_nhds).mul tendsto_const_nhds
      simpa using h0
    have hfull : Filter.Tendsto (fun ε : ℝ ↦ furmanPerspective ε g v y)
        (nhds 0) (nhds (y * g (y⁻¹ • v))) := by
      simpa [furmanPerspective_apply] using (hscale.mul hg_tend).sub hrem
    exact hfull.mono_left nhdsWithin_le_nhds

end FurmanTopology

section FurmanConvexity

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Underestimation of `TauCeti.realPerspective g (v, y)` by Furman's $\varepsilon$-perspective
for `0 < ε`, `y ∈ [0, 1]`, and `ConvexOn ℝ S g` with `0 ∈ S`. -/
theorem furmanPerspective_le_realPerspective_of_convexOn {S : Set E} {g : E → ℝ} {ε y : ℝ}
    {v : E} (hε : 0 < ε) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hg : ConvexOn ℝ S g) (h0S : 0 ∈ S)
    (hv0 : y = 0 → v = 0) (hvS : 0 < y → y⁻¹ • v ∈ S) :
    furmanPerspective ε g v y ≤ TauCeti.realPerspective g (v, y) := by
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · obtain rfl := hv0 rfl
    rw [furmanPerspective_zero_zero, TauCeti.realPerspective_zero_right]
  · set s := furmanScale ε y with hs_def
    have hs : 0 < s := furmanScale_pos hε hy0 hy1
    have hs_eq : s = y + ε * (1 - y) := furmanScale_eq_add ε y
    let θ : ℝ := y / s
    let θ' : ℝ := ε * (1 - y) / s
    have hθ0 : 0 ≤ θ := div_nonneg hypos.le hs.le
    have hθ'0 : 0 ≤ θ' := div_nonneg (mul_nonneg hε.le (sub_nonneg.mpr hy1)) hs.le
    have hθsum : θ + θ' = 1 := by simp only [θ, θ', ← add_div, ← hs_eq, div_self hs.ne']
    have hcomb : θ • (y⁻¹ • v) + θ' • (0 : E) = s⁻¹ • v := by
      rw [smul_zero, add_zero, smul_smul]; congr 1; simp only [θ]; field_simp [hypos.ne', hs.ne']
    have hjensen := hg.2 (hvS hypos) h0S hθ0 hθ'0 hθsum
    rw [hcomb] at hjensen; simp only [smul_eq_mul] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hs.le
    have hrhs : s * (θ * g (y⁻¹ • v) + θ' * g 0) = y * g (y⁻¹ • v) + ε * g 0 * (1 - y) := by
      simp only [θ, θ']; field_simp [hs.ne']
    rw [furmanPerspective_apply, ← hs_def, TauCeti.realPerspective_of_pos g hypos]; linarith

/-- Monotonicity (antitonicity in `ε > 0`) of Furman's $\varepsilon$-perspective on `y ∈ [0, 1]`
under `ConvexOn ℝ S g` and `0 ∈ S`: for `0 < ε₁ ≤ ε₂`,
`furmanPerspective ε₂ g v y ≤ furmanPerspective ε₁ g v y`. -/
theorem furmanPerspective_antitone_eps_of_convexOn {S : Set E} {g : E → ℝ} {ε₁ ε₂ y : ℝ}
    {v : E} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hg : ConvexOn ℝ S g) (h0S : 0 ∈ S) (hv0 : y = 0 → v = 0)
    (hvS : 0 < y → y⁻¹ • v ∈ S) :
    furmanPerspective ε₂ g v y ≤ furmanPerspective ε₁ g v y := by
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · obtain rfl := hv0 rfl
    rw [furmanPerspective_zero_zero, furmanPerspective_zero_zero]
  · set s₁ := furmanScale ε₁ y with hs₁_def
    set s₂ := furmanScale ε₂ y with hs₂_def
    have hs₁ : 0 < s₁ := furmanScale_pos hε₁ hy0 hy1
    have hs₂ : 0 < s₂ := furmanScale_pos (hε₁.trans_le hε) hy0 hy1
    have hs₁_eq : s₁ = y + ε₁ * (1 - y) := furmanScale_eq_add ε₁ y
    have hs₂_eq : s₂ = y + ε₂ * (1 - y) := furmanScale_eq_add ε₂ y
    have hu₁S : s₁⁻¹ • v ∈ S := by
      have hθ0 : 0 ≤ y / s₁ := div_nonneg hypos.le hs₁.le
      have hθ'0 : 0 ≤ ε₁ * (1 - y) / s₁ :=
        div_nonneg (mul_nonneg hε₁.le (sub_nonneg.mpr hy1)) hs₁.le
      have hθsum : y / s₁ + ε₁ * (1 - y) / s₁ = 1 := by
        rw [← add_div, ← hs₁_eq, div_self hs₁.ne']
      have hcomb : (y / s₁) • (y⁻¹ • v) + (ε₁ * (1 - y) / s₁) • (0 : E) = s₁⁻¹ • v := by
        rw [smul_zero, add_zero, smul_smul]; congr 1; field_simp [hypos.ne', hs₁.ne']
      exact hcomb ▸ hg.1 (hvS hypos) h0S hθ0 hθ'0 hθsum
    let μ : ℝ := s₁ / s₂
    let μ' : ℝ := (ε₂ - ε₁) * (1 - y) / s₂
    have hμ0 : 0 ≤ μ := div_nonneg hs₁.le hs₂.le
    have hμ'0 : 0 ≤ μ' :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hε) (sub_nonneg.mpr hy1)) hs₂.le
    have hμsum : μ + μ' = 1 := by
      have hnum : s₁ + (ε₂ - ε₁) * (1 - y) = s₂ := by linarith [hs₁_eq, hs₂_eq]
      simp only [μ, μ', ← add_div, hnum, div_self hs₂.ne']
    have hcomb : μ • (s₁⁻¹ • v) + μ' • (0 : E) = s₂⁻¹ • v := by
      rw [smul_zero, add_zero, smul_smul]; congr 1; simp only [μ]; field_simp [hs₁.ne', hs₂.ne']
    have hjensen := hg.2 hu₁S h0S hμ0 hμ'0 hμsum
    rw [hcomb] at hjensen; simp only [smul_eq_mul] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hs₂.le
    have hrhs : s₂ * (μ * g (s₁⁻¹ • v) + μ' * g 0) =
        s₁ * g (s₁⁻¹ • v) + (ε₂ - ε₁) * g 0 * (1 - y) := by
      simp only [μ, μ']; field_simp [hs₂.ne']
    rw [furmanPerspective_apply, furmanPerspective_apply, ← hs₁_def, ← hs₂_def]; linarith

end FurmanConvexity

section FurmanRelaxationSets

variable {ι : Type*}

/-- Exact perspective sublevel set on `InScaledBox xLo xHi` over `y ∈ [0, 1]`. -/
def exactPerspectiveSet (xLo xHi : ι → ℝ) (g : (ι → ℝ) → ℝ) : Set ((ι → ℝ) × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ TauCeti.realPerspective g p ≤ 0 ∧ InScaledBox xLo xHi p.1 p.2}

/-- Definitional equality for `exactPerspectiveSet`. -/
theorem exactPerspectiveSet_def (xLo xHi : ι → ℝ) (g : (ι → ℝ) → ℝ) :
    exactPerspectiveSet xLo xHi g =
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ TauCeti.realPerspective g p ≤ 0 ∧
        InScaledBox xLo xHi p.1 p.2} := by rfl

/-- Membership characterization for `exactPerspectiveSet`. -/
@[grind =]
theorem mem_exactPerspectiveSet_iff (xLo xHi : ι → ℝ) (g : (ι → ℝ) → ℝ)
    (p : (ι → ℝ) × ℝ) :
    p ∈ exactPerspectiveSet xLo xHi g ↔
      0 ≤ p.2 ∧ p.2 ≤ 1 ∧ TauCeti.realPerspective g p ≤ 0 ∧ InScaledBox xLo xHi p.1 p.2 := by
  rfl

/-- Furman's $\varepsilon$-perspective sublevel relaxation set on `InScaledBox xLo xHi` over
`y ∈ [0, 1]`. -/
def furmanRelaxationSet (ε : ℝ) (xLo xHi : ι → ℝ) (g : (ι → ℝ) → ℝ) : Set ((ι → ℝ) × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ furmanPerspective ε g p.1 p.2 ≤ 0 ∧ InScaledBox xLo xHi p.1 p.2}

/-- Definitional equality for `furmanRelaxationSet`. -/
theorem furmanRelaxationSet_def (ε : ℝ) (xLo xHi : ι → ℝ) (g : (ι → ℝ) → ℝ) :
    furmanRelaxationSet ε xLo xHi g =
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ furmanPerspective ε g p.1 p.2 ≤ 0 ∧
        InScaledBox xLo xHi p.1 p.2} := by rfl

/-- Membership characterization for `furmanRelaxationSet`. -/
@[grind =]
theorem mem_furmanRelaxationSet_iff (ε : ℝ) (xLo xHi : ι → ℝ) (g : (ι → ℝ) → ℝ)
    (p : (ι → ℝ) × ℝ) :
    p ∈ furmanRelaxationSet ε xLo xHi g ↔
      0 ≤ p.2 ∧ p.2 ≤ 1 ∧ furmanPerspective ε g p.1 p.2 ≤ 0 ∧ InScaledBox xLo xHi p.1 p.2 := by
  rfl

/-- Outer-relaxation property of Furman's $\varepsilon$-perspective sublevel set: when `0 < ε`,
`ConvexOn ℝ S g`, `0 ∈ S`, and `coordBoxSet xLo xHi ⊆ S`, `exactPerspectiveSet xLo xHi g` is
contained in `furmanRelaxationSet ε xLo xHi g`. -/
theorem exactPerspectiveSet_subset_furmanRelaxationSet {xLo xHi : ι → ℝ}
    {S : Set (ι → ℝ)} {g : (ι → ℝ) → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hg : ConvexOn ℝ S g) (h0S : 0 ∈ S) (hBoxS : coordBoxSet xLo xHi ⊆ S) :
    exactPerspectiveSet xLo xHi g ⊆ furmanRelaxationSet ε xLo xHi g := by
  rintro ⟨v, y⟩ hp
  rcases (mem_exactPerspectiveSet_iff xLo xHi g (v, y)).mp hp with ⟨hy0, hy1, hpersp, hvBox⟩
  refine (mem_furmanRelaxationSet_iff ε xLo xHi g (v, y)).mpr ⟨hy0, hy1, ?_, hvBox⟩
  have hv0 : y = 0 → v = 0 := fun hy_eq ↦ (inScaledBox_zero_iff xLo xHi v).mp (hy_eq ▸ hvBox)
  have hvS : 0 < y → y⁻¹ • v ∈ S := fun hypos ↦
    hBoxS ((mem_coordBoxSet_iff xLo xHi _).mpr ((inScaledBox_pos_iff hypos xLo xHi v).mp hvBox))
  exact (furmanPerspective_le_realPerspective_of_convexOn hε hy0 hy1 hg h0S hv0 hvS).trans hpersp

/-- Monotone enlargement of Furman's $\varepsilon$-perspective sublevel relaxations as `ε`
increases: for `0 < ε₁ ≤ ε₂`, `furmanRelaxationSet ε₁ xLo xHi g ⊆ furmanRelaxationSet ε₂ xLo xHi g`
whenever `ConvexOn ℝ S g`, `0 ∈ S`, and `coordBoxSet xLo xHi ⊆ S`. -/
theorem furmanRelaxationSet_mono_eps {xLo xHi : ι → ℝ}
    {S : Set (ι → ℝ)} {g : (ι → ℝ) → ℝ} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (hg : ConvexOn ℝ S g) (h0S : 0 ∈ S)
    (hBoxS : coordBoxSet xLo xHi ⊆ S) :
    furmanRelaxationSet ε₁ xLo xHi g ⊆ furmanRelaxationSet ε₂ xLo xHi g := by
  rintro ⟨v, y⟩ hp
  rcases (mem_furmanRelaxationSet_iff ε₁ xLo xHi g (v, y)).mp hp with ⟨hy0, hy1, hfur, hvBox⟩
  refine (mem_furmanRelaxationSet_iff ε₂ xLo xHi g (v, y)).mpr ⟨hy0, hy1, ?_, hvBox⟩
  have hv0 : y = 0 → v = 0 := fun hy_eq ↦ (inScaledBox_zero_iff xLo xHi v).mp (hy_eq ▸ hvBox)
  have hvS : 0 < y → y⁻¹ • v ∈ S := fun hypos ↦
    hBoxS ((mem_coordBoxSet_iff xLo xHi _).mpr ((inScaledBox_pos_iff hypos xLo xHi v).mp hvBox))
  exact (furmanPerspective_antitone_eps_of_convexOn hε₁ hε hy0 hy1 hg h0S hv0 hvS).trans hfur

/-- Closed-form identity for Furman's $\varepsilon$-perspective on the one-dimensional convex
quadratic `g x = x 0 ^ 2 - 1` for `0 < ε` and `y ∈ [0, 1]`. -/
theorem furmanPerspective_sq_sub_one {ε y : ℝ} (hε : 0 < ε) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (v : Fin 1 → ℝ) :
    furmanPerspective ε (fun x : Fin 1 → ℝ ↦ x 0 ^ 2 - 1) v y =
      v 0 ^ 2 / (y + ε * (1 - y)) - y := by
  have hs : 0 < furmanScale ε y := furmanScale_pos hε hy0 hy1
  have hs_eq : furmanScale ε y = y + ε * (1 - y) := furmanScale_eq_add ε y
  rw [furmanPerspective_apply]
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_pow two_ne_zero, zero_sub]
  rw [hs_eq] at hs ⊢
  field_simp [hs.ne']
  ring

/-- Explicit quadratic strict-enlargement witness on `[-2, 2]` for `g x = x 0 ^ 2 - 1`,
`ε₁ = 1 / 4`, and `ε₂ = 3 / 4`: `(11 / 20, 1 / 2)` separates `furmanRelaxationSet (1 / 4)` from
`exactPerspectiveSet`, and `(3 / 5, 1 / 2)` separates `furmanRelaxationSet (3 / 4)` from
`furmanRelaxationSet (1 / 4)`, yielding strict inclusions `⊂` at both steps. -/
private theorem furmanRelaxation_strict_enlargement_witness :
    let xLo : Fin 1 → ℝ := fun _ ↦ -2
    let xHi : Fin 1 → ℝ := fun _ ↦ 2
    let g : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 - 1
    ((fun _ : Fin 1 ↦ (11 / 20 : ℝ)), (1 / 2 : ℝ)) ∈
      furmanRelaxationSet (1 / 4) xLo xHi g \ exactPerspectiveSet xLo xHi g ∧
    ((fun _ : Fin 1 ↦ (3 / 5 : ℝ)), (1 / 2 : ℝ)) ∈
      furmanRelaxationSet (3 / 4) xLo xHi g \ furmanRelaxationSet (1 / 4) xLo xHi g ∧
    exactPerspectiveSet xLo xHi g ⊂ furmanRelaxationSet (1 / 4) xLo xHi g ∧
    furmanRelaxationSet (1 / 4) xLo xHi g ⊂ furmanRelaxationSet (3 / 4) xLo xHi g := by
  dsimp only
  let xLo : Fin 1 → ℝ := fun _ ↦ -2
  let xHi : Fin 1 → ℝ := fun _ ↦ 2
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 - 1
  have hgConv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiff : (a * u 0 + b * w 0) ^ 2 - 1 - (a * (u 0 ^ 2 - 1) + b * (w 0 ^ 2 - 1)) =
        -a * b * (u 0 - w 0) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]; ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - w 0))]
  have hp1_in : ((fun _ : Fin 1 ↦ (11 / 20 : ℝ)), (1 / 2 : ℝ)) ∈
      furmanRelaxationSet (1 / 4) xLo xHi g := by
    refine (mem_furmanRelaxationSet_iff (1 / 4) xLo xHi g _).mpr ⟨by norm_num, by norm_num, ?_, ?_⟩
    · rw [furmanPerspective_sq_sub_one (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [inScaledBox_iff, Fin.forall_fin_one, xLo, xHi]; norm_num
  have hp1_out : ((fun _ : Fin 1 ↦ (11 / 20 : ℝ)), (1 / 2 : ℝ)) ∉
      exactPerspectiveSet xLo xHi g := by
    rw [mem_exactPerspectiveSet_iff]
    rintro ⟨_, _, hpersp, _⟩
    rw [TauCeti.realPerspective_of_pos g (by norm_num : (0 : ℝ) < 1 / 2)] at hpersp
    simp only [g, Pi.smul_apply, smul_eq_mul] at hpersp; norm_num at hpersp
  have hp2_in : ((fun _ : Fin 1 ↦ (3 / 5 : ℝ)), (1 / 2 : ℝ)) ∈
      furmanRelaxationSet (3 / 4) xLo xHi g := by
    refine (mem_furmanRelaxationSet_iff (3 / 4) xLo xHi g _).mpr ⟨by norm_num, by norm_num, ?_, ?_⟩
    · rw [furmanPerspective_sq_sub_one (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [inScaledBox_iff, Fin.forall_fin_one, xLo, xHi]; norm_num
  have hp2_out : ((fun _ : Fin 1 ↦ (3 / 5 : ℝ)), (1 / 2 : ℝ)) ∉
      furmanRelaxationSet (1 / 4) xLo xHi g := by
    rw [mem_furmanRelaxationSet_iff]
    rintro ⟨_, _, hfur, _⟩
    rw [furmanPerspective_sq_sub_one (by norm_num) (by norm_num) (by norm_num)] at hfur
    norm_num at hfur
  have hSub1 : exactPerspectiveSet xLo xHi g ⊆ furmanRelaxationSet (1 / 4) xLo xHi g :=
    exactPerspectiveSet_subset_furmanRelaxationSet (by norm_num) hgConv trivial (Set.subset_univ _)
  have hSub2 : furmanRelaxationSet (1 / 4) xLo xHi g ⊆ furmanRelaxationSet (3 / 4) xLo xHi g :=
    furmanRelaxationSet_mono_eps (by norm_num) (by norm_num) hgConv trivial (Set.subset_univ _)
  exact ⟨⟨hp1_in, hp1_out⟩, ⟨hp2_in, hp2_out⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨hSub1, fun hEq ↦ hp1_out (hEq ▸ hp1_in)⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨hSub2, fun hEq ↦ hp2_out (hEq ▸ hp2_in)⟩⟩

end FurmanRelaxationSets

end PaperLib.Optimization
