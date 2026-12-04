module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.LogDiscrepancy

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Real.Irrational

/-!
# Shokurov's Rational Polytope Theorem and Strict Convex Decompositions

Given a finite system of rational linear equations and inequalities $A v \ge b$ with
$A \in M_{\kappa \times \iota}(\mathbb{Q})$ and $b \in \mathbb{Q}^\kappa$, any real solution
$v \in \mathbb{R}^\iota$ lies in the open convex hull of finitely many rational solutions
$x_1, \dots, x_q \in \mathbb{Q}^\iota$ preserving all active equations $(A v)_i = b_i$.

In the first step of Fujino's reduction of real boundaries to $\mathbb{Q}$-boundaries in the
analytic minimal model program, we combine this rational polyhedron theorem with finite-convex
combination linearity of valuation log discrepancies (`logDiscrepancy_finset_combo`) and finite
open-neighborhood intersections (`exists_open_inter_isLogCanonicalOn_finset_combo`). Any effective
$\mathbb{R}$-Weil divisor $B$ supported on a finite set $J$, satisfying finitely many rational
linear Cartier equations and log canonicity on a finite family of valuations with rational base
discrepancies and compatible rational multiplicity functionals, decomposes as a strict real convex
combination $B = \sum_p r_p B_p$ of effective $\mathbb{Q}$-Weil divisors $B_p$ supported on $J$
that preserve both the rational linear Cartier equations and log canonicity.

## Main declarations

- `TauCeti.AlgebraicGeometry.exists_rat_solution_of_exists_real_solution`: descent of solvability
  for rational linear systems in finitely many variables from $\mathbb{R}$ to $\mathbb{Q}$.
- `TauCeti.AlgebraicGeometry.exists_rat_basis_real_ker`: finite $\mathbb{Q}$-basis spanning the
  real kernel of a rational linear system in finitely many variables.
- `TauCeti.AlgebraicGeometry.exists_strictConvexCombination_rat_of_rationalPolyhedron`: Shokurov's
  rational polyhedron strict convex hull theorem preserving all active equalities.
- `TauCeti.AlgebraicGeometry.logDiscrepancy_finset_combo`,
  `TauCeti.AlgebraicGeometry.IsLogCanonicalOn.finset_combo`,
  `TauCeti.AlgebraicGeometry.exists_open_inter_isLogCanonicalOn_finset_combo`: finite convex
  combination identities and open-neighborhood stability for `logDiscrepancy` and
  `IsLogCanonicalOn`.
- `TauCeti.AlgebraicGeometry.exists_ratWeilDivisor_strictConvex_decomp_isLogCanonicalOn`,
  `TauCeti.AlgebraicGeometry.exists_ratWeilDivisor_strictConvex_decomp_isLogCanonicalOn_set`:
  Shokurov rational polytope strict convex decomposition for effective $\mathbb{R}$-Weil divisors
  preserving support, rational Cartier equations, and pointwise or regional log canonicity.
- `TauCeti.AlgebraicGeometry.finTwoCoordMultQ`,
  `TauCeti.AlgebraicGeometry.finTwoCoordMult_toRealWeilDivisor`,
  `TauCeti.AlgebraicGeometry.finTwoIrrationalBoundary`,
  `TauCeti.AlgebraicGeometry.exists_ratWeilDivisor_decomp_finTwoIrrationalBoundary`,
  `TauCeti.AlgebraicGeometry.not_exists_rat_solution_sqrt_two`: concrete nontrivial positive and
  sharpness witnesses on `RealWeilDivisor (Fin 2)` and `Fin 1 → ℝ`.
-/

@[expose] public section

namespace TauCeti.AlgebraicGeometry

/-! ### Part 1: Rational Linear Systems and Kernel $\mathbb{Q}$-Bases over $\mathbb{R}$ -/

section RationalLinearSystems

variable {ι κ : Type*} [Fintype ι]

/-- A rational linear system $A x = b$ in finitely many variables that admits a real solution
$v \in \mathbb{R}^\iota$ also admits a rational solution $x_0 \in \mathbb{Q}^\iota$. -/
theorem exists_rat_solution_of_exists_real_solution (A : κ → ι → ℚ) (b : κ → ℚ)
    (h : ∃ v : ι → ℝ, ∀ i, ∑ j, (A i j : ℝ) * v j = (b i : ℝ)) :
    ∃ x₀ : ι → ℚ, ∀ i, ∑ j, A i j * x₀ j = b i := by
  obtain ⟨v, hv⟩ := h
  have hinj : Function.Injective (Algebra.linearMap ℚ ℝ) := Rat.cast_injective
  obtain ⟨π, hπ⟩ :=
    (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨fun j ↦ π (v j), fun i ↦ ?_⟩
  have hπ_rat : ∀ q : ℚ, π (q : ℝ) = q := fun q ↦ by
    have hq := LinearMap.congr_fun hπ q
    simpa [LinearMap.comp_apply, Algebra.linearMap_apply] using hq
  calc
    ∑ j, A i j * π (v j) = ∑ j, A i j • π (v j) := by simp [smul_eq_mul]
    _ = ∑ j, π (A i j • v j) := by simp [map_smul]
    _ = π (∑ j, A i j • v j) := (map_sum π _ _).symm
    _ = π (∑ j, (A i j : ℝ) * v j) := by simp [Rat.smul_def]
    _ = π (b i : ℝ) := by rw [hv i]
    _ = b i := hπ_rat (b i)

/-- Every rational linear system $A w = 0$ in finitely many variables admits a finite family of
rational kernel vectors $u_1, \dots, u_k \in \mathbb{Q}^\iota$ that spans the real solution space
$\{w \in \mathbb{R}^\iota \mid A w = 0\}$ over $\mathbb{R}$. -/
theorem exists_rat_basis_real_ker (A : κ → ι → ℚ) :
    ∃ (k : ℕ) (u : Fin k → (ι → ℚ)),
      (∀ l i, ∑ j, A i j * u l j = 0) ∧
      ∀ w : ι → ℝ, (∀ i, ∑ j, (A i j : ℝ) * w j = 0) →
        ∃ t : Fin k → ℝ, ∀ j, w j = ∑ l, t l * (u l j : ℝ) := by
  classical
  let L : (ι → ℚ) →ₗ[ℚ] (κ → ℚ) :=
    { toFun := fun x i ↦ ∑ j, A i j * x j
      map_add' := fun x y ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i
        simp [mul_left_comm, Finset.mul_sum] }
  let K : Submodule ℚ (ι → ℚ) := LinearMap.ker L
  let bK : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K := Module.finBasis ℚ K
  refine ⟨Module.finrank ℚ K, fun l ↦ (bK l : ι → ℚ), ?_, ?_⟩
  · intro l i
    have hl : L (bK l : ι → ℚ) = 0 := LinearMap.mem_ker.mp (bK l).2
    exact congr_fun hl i
  · intro w hw
    let B := Module.Basis.ofVectorSpace ℚ ℝ
    have hcoord_ker : ∀ α, (fun j ↦ B.coord α (w j)) ∈ K := by
      intro α
      rw [LinearMap.mem_ker]
      ext i
      calc
        ∑ j, A i j * B.coord α (w j) = ∑ j, A i j • B.coord α (w j) := by simp [smul_eq_mul]
        _ = ∑ j, B.coord α (A i j • w j) := by simp [map_smul]
        _ = B.coord α (∑ j, A i j • w j) := (map_sum (B.coord α) _ _).symm
        _ = B.coord α (∑ j, (A i j : ℝ) * w j) := by simp [Rat.smul_def]
        _ = B.coord α 0 := by rw [hw i]
        _ = 0 := map_zero _
    let xK : Module.Basis.ofVectorSpaceIndex ℚ ℝ → K := fun α ↦
      ⟨fun j ↦ B.coord α (w j), hcoord_ker α⟩
    let S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℝ) :=
      Finset.univ.biUnion fun j : ι ↦ (B.repr (w j)).support
    refine ⟨fun l ↦ ∑ α ∈ S, (bK.repr (xK α) l : ℝ) * B α, fun j ↦ ?_⟩
    have hwj_expand : w j = ∑ α ∈ S, (B.coord α (w j) : ℝ) * B α := by
      have hsub : (B.repr (w j)).support ⊆ S :=
        Finset.subset_biUnion_of_mem (fun j : ι ↦ (B.repr (w j)).support) (Finset.mem_univ j)
      calc
        w j = Finsupp.linearCombination ℚ B (B.repr (w j)) := (B.linearCombination_repr (w j)).symm
        _ = ∑ α ∈ (B.repr (w j)).support, (B.repr (w j) α) • B α := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum]
        _ = ∑ α ∈ S, (B.repr (w j) α) • B α := by
          refine Finset.sum_subset hsub fun α _ hα ↦ ?_
          rw [Finsupp.notMem_support_iff.mp hα, zero_smul]
        _ = ∑ α ∈ S, (B.coord α (w j) : ℝ) * B α := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Rat.smul_def, Module.Basis.coord_apply]
    have hcoord_expand : ∀ α, (B.coord α (w j) : ℝ) =
        ∑ l, (bK.repr (xK α) l : ℝ) * ((bK l : ι → ℚ) j : ℝ) := by
      intro α
      have hrepr : (∑ l, bK.repr (xK α) l • bK l : K) = xK α := bK.sum_repr (xK α)
      have hval : (∑ l, bK.repr (xK α) l * (bK l : ι → ℚ) j : ℚ) = B.coord α (w j) := by
        have h1 : (∑ l, bK.repr (xK α) l • (bK l : ι → ℚ) : ι → ℚ) = (xK α : ι → ℚ) := by
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
            congr_arg Subtype.val hrepr
        have h2 := congr_fun h1 j
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h2
      rw [← hval]
      push_cast
      rfl
    calc
      w j = ∑ α ∈ S, (B.coord α (w j) : ℝ) * B α := hwj_expand
      _ = ∑ α ∈ S, (∑ l, (bK.repr (xK α) l : ℝ) * ((bK l : ι → ℚ) j : ℝ)) * B α := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hcoord_expand α]
      _ = ∑ α ∈ S, ∑ l, ((bK.repr (xK α) l : ℝ) * B α) * ((bK l : ι → ℚ) j : ℝ) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ l, ∑ α ∈ S, ((bK.repr (xK α) l : ℝ) * B α) * ((bK l : ι → ℚ) j : ℝ) :=
        Finset.sum_comm
      _ = ∑ l, (∑ α ∈ S, (bK.repr (xK α) l : ℝ) * B α) * ((bK l : ι → ℚ) j : ℝ) := by
        refine Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm

end RationalLinearSystems

/-! ### Part 2: Shokurov's Rational Polyhedron Strict Convex Hull Theorem -/

section RationalPolyhedron

/-- Product-box barycentric weights for a point `t : Fin k → ℝ` strictly inside the rational box
$\prod_l (p_{\mathrm{lo}}(l), p_{\mathrm{hi}}(l))$. -/
private noncomputable def boxWeight {k : ℕ} (lo hi : Fin k → ℚ) (t : Fin k → ℝ)
    (σ : Fin k → Bool) : ℝ :=
  ∏ l : Fin k, if σ l then (t l - (lo l : ℝ)) / ((hi l : ℝ) - (lo l : ℝ))
    else ((hi l : ℝ) - t l) / ((hi l : ℝ) - (lo l : ℝ))

private lemma boxWeight_pos_and_lt_one {k : ℕ} (hk : 0 < k) {lo hi : Fin k → ℚ} {t : Fin k → ℝ}
    (hlo : ∀ l, (lo l : ℝ) < t l) (hhi : ∀ l, t l < (hi l : ℝ)) (σ : Fin k → Bool) :
    0 < boxWeight lo hi t σ ∧ boxWeight lo hi t σ < 1 := by
  let f : Fin k → ℝ := fun l ↦
    if σ l then (t l - (lo l : ℝ)) / ((hi l : ℝ) - (lo l : ℝ))
    else ((hi l : ℝ) - t l) / ((hi l : ℝ) - (lo l : ℝ))
  have hf_pos : ∀ l, 0 < f l := fun l ↦ by
    have hden : 0 < (hi l : ℝ) - (lo l : ℝ) := sub_pos.mpr ((hlo l).trans (hhi l))
    dsimp only [f]
    split_ifs
    · exact div_pos (sub_pos.mpr (hlo l)) hden
    · exact div_pos (sub_pos.mpr (hhi l)) hden
  have hf_lt : ∀ l, f l < 1 := fun l ↦ by
    have hden : 0 < (hi l : ℝ) - (lo l : ℝ) := sub_pos.mpr ((hlo l).trans (hhi l))
    dsimp only [f]
    split_ifs
    · exact (div_lt_one hden).mpr (by linarith [hhi l])
    · exact (div_lt_one hden).mpr (by linarith [hlo l])
  have hpos : 0 < ∏ l : Fin k, f l := Finset.prod_pos fun l _ ↦ hf_pos l
  have hlt : ∏ l : Fin k, f l < 1 := by
    let l₀ : Fin k := ⟨0, hk⟩
    have hprod_le : ∏ l ∈ Finset.univ.erase l₀, f l ≤ 1 :=
      Finset.prod_le_one₀ (fun l _ ↦ (hf_pos l).le) (fun l _ ↦ (hf_lt l).le)
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ l₀)]
    calc
      f l₀ * ∏ l ∈ Finset.univ.erase l₀, f l ≤ f l₀ * 1 :=
        mul_le_mul_of_nonneg_left hprod_le (hf_pos l₀).le
      _ = f l₀ := mul_one _
      _ < 1 := hf_lt l₀
  exact ⟨hpos, hlt⟩

private lemma sum_boxWeight {k : ℕ} {lo hi : Fin k → ℚ} {t : Fin k → ℝ}
    (hlo : ∀ l, (lo l : ℝ) < t l) (hhi : ∀ l, t l < (hi l : ℝ)) :
    ∑ σ : Fin k → Bool, boxWeight lo hi t σ = 1 := by
  let g : Fin k → Bool → ℝ := fun l b ↦
    if b then (t l - (lo l : ℝ)) / ((hi l : ℝ) - (lo l : ℝ))
    else ((hi l : ℝ) - t l) / ((hi l : ℝ) - (lo l : ℝ))
  have hps : (∏ l : Fin k, ∑ b : Bool, g l b) = ∑ σ : Fin k → Bool, ∏ l : Fin k, g l (σ l) :=
    Fintype.prod_sum g
  rw [show (∑ σ : Fin k → Bool, boxWeight lo hi t σ) =
      ∑ σ : Fin k → Bool, ∏ l : Fin k, g l (σ l) from rfl, ← hps]
  refine Finset.prod_eq_one fun l _ ↦ ?_
  have hden : (hi l : ℝ) - (lo l : ℝ) ≠ 0 := (sub_pos.mpr ((hlo l).trans (hhi l))).ne'
  rw [Fintype.sum_bool]
  dsimp only [g]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  field_simp [hden]
  ring

private lemma sum_boxWeight_mul_corner {k : ℕ} {lo hi : Fin k → ℚ} {t : Fin k → ℝ}
    (hlo : ∀ l, (lo l : ℝ) < t l) (hhi : ∀ l, t l < (hi l : ℝ)) (l₀ : Fin k) :
    ∑ σ : Fin k → Bool, boxWeight lo hi t σ *
        (if σ l₀ then (hi l₀ : ℝ) else (lo l₀ : ℝ)) = t l₀ := by
  let g : Fin k → Bool → ℝ := fun l b ↦
    (if b then (t l - (lo l : ℝ)) / ((hi l : ℝ) - (lo l : ℝ))
      else ((hi l : ℝ) - t l) / ((hi l : ℝ) - (lo l : ℝ))) *
    (if l = l₀ then (if b then (hi l : ℝ) else (lo l : ℝ)) else 1)
  have hterm : ∀ σ : Fin k → Bool,
      boxWeight lo hi t σ * (if σ l₀ then (hi l₀ : ℝ) else (lo l₀ : ℝ)) =
        ∏ l : Fin k, g l (σ l) := by
    intro σ
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ l₀]
    simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hsum : ∀ l : Fin k, ∑ b : Bool, g l b = if l = l₀ then t l₀ else 1 := by
    intro l
    have hden : (hi l : ℝ) - (lo l : ℝ) ≠ 0 := (sub_pos.mpr ((hlo l).trans (hhi l))).ne'
    rw [Fintype.sum_bool]
    dsimp only [g]
    by_cases hl : l = l₀
    · subst hl
      simp only [ite_true, Bool.false_eq_true, ite_false]
      field_simp [hden]
      ring
    · simp only [hl, ite_true, Bool.false_eq_true, ite_false, mul_one]
      field_simp [hden]
      ring
  simp_rw [hsum]
  rw [Finset.prod_ite_eq' Finset.univ l₀]
  simp

private lemma rat_perturbation_satisfies_polyhedron
    {ι κ : Type*} [Fintype ι] {k : ℕ}
    {A : κ → ι → ℚ} {b : κ → ℚ} {v : ι → ℝ}
    {x₀ : ι → ℚ} {u : Fin k → (ι → ℚ)} {t : Fin k → ℝ}
    (hx₀ : ∀ i, ∑ j, (A i j : ℝ) * v j = (b i : ℝ) → ∑ j, A i j * x₀ j = b i)
    (hu_ker : ∀ l i, ∑ j, (A i j : ℝ) * v j = (b i : ℝ) → ∑ j, A i j * u l j = 0)
    (hv_eq : ∀ j, v j = (x₀ j : ℝ) + ∑ l, t l * (u l j : ℝ))
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_bound : ∀ i, ∑ j, (A i j : ℝ) * v j ≠ (b i : ℝ) →
      δ * ((∑ l : Fin k, |∑ j, (A i j : ℝ) * (u l j : ℝ)|) + 1) ≤
        (∑ j, (A i j : ℝ) * v j) - (b i : ℝ))
    (c : Fin k → ℚ) (hc : ∀ l, |(c l : ℝ) - t l| ≤ δ) :
    (∀ i, ∑ j, (A i j : ℝ) * v j = (b i : ℝ) →
        ∑ j, A i j * (x₀ j + ∑ l, c l * u l j) = b i) ∧
    (∀ i, b i ≤ ∑ j, A i j * (x₀ j + ∑ l, c l * u l j)) := by
  let y : ι → ℚ := fun j ↦ x₀ j + ∑ l, c l * u l j
  have hy_eq : ∀ i, ∑ j, (A i j : ℝ) * v j = (b i : ℝ) → ∑ j, A i j * y j = b i := by
    intro i hi_eq
    calc
      ∑ j, A i j * (x₀ j + ∑ l, c l * u l j)
        = (∑ j, A i j * x₀ j) + ∑ j, ∑ l, A i j * (c l * u l j) := by
          simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      _ = b i + ∑ l, c l * ∑ j, A i j * u l j := by
          rw [hx₀ i hi_eq, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = b i := by simp [hu_ker _ i hi_eq]
  refine ⟨hy_eq, fun i ↦ ?_⟩
  by_cases hi_eq : ∑ j, (A i j : ℝ) * v j = (b i : ℝ)
  · exact (hy_eq i hi_eq).ge
  · let M : ℝ := ∑ l : Fin k, |∑ j, (A i j : ℝ) * (u l j : ℝ)|
    have hdiff : (∑ j, (A i j : ℝ) * (y j : ℝ)) - (∑ j, (A i j : ℝ) * v j) =
        ∑ l : Fin k, ((c l : ℝ) - t l) * (∑ j, (A i j : ℝ) * (u l j : ℝ)) := by
      calc
        (∑ j, (A i j : ℝ) * (y j : ℝ)) - (∑ j, (A i j : ℝ) * v j)
          = ∑ j, (A i j : ℝ) * ((y j : ℝ) - v j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j, (A i j : ℝ) * ∑ l, ((c l : ℝ) - t l) * (u l j : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            rw [hv_eq j]
            dsimp only [y]
            push_cast
            rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ j, ∑ l, ((c l : ℝ) - t l) * ((A i j : ℝ) * (u l j : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ l, ∑ j, ((c l : ℝ) - t l) * ((A i j : ℝ) * (u l j : ℝ)) := Finset.sum_comm
        _ = ∑ l, ((c l : ℝ) - t l) * (∑ j, (A i j : ℝ) * (u l j : ℝ)) := by
            refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
    have habs_diff : |(∑ j, (A i j : ℝ) * (y j : ℝ)) - (∑ j, (A i j : ℝ) * v j)| ≤ δ * M := by
      rw [hdiff]
      calc
        |∑ l : Fin k, ((c l : ℝ) - t l) * (∑ j, (A i j : ℝ) * (u l j : ℝ))|
          ≤ ∑ l : Fin k, |((c l : ℝ) - t l) * (∑ j, (A i j : ℝ) * (u l j : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : Fin k, |(c l : ℝ) - t l| * |∑ j, (A i j : ℝ) * (u l j : ℝ)| := by
            refine Finset.sum_congr rfl fun l _ ↦ abs_mul _ _
        _ ≤ ∑ l : Fin k, δ * |∑ j, (A i j : ℝ) * (u l j : ℝ)| :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hc l) (abs_nonneg _)
        _ = δ * M := (Finset.mul_sum _ _ _).symm
    have hstrict_gap : δ * M < (∑ j, (A i j : ℝ) * v j) - (b i : ℝ) :=
      lt_of_lt_of_le (by nlinarith) (hδ_bound i hi_eq)
    have hle_real : (b i : ℝ) ≤ (∑ j, A i j * y j : ℚ) := by
      push_cast
      linarith [(abs_le.mp habs_diff).1]
    exact Rat.cast_le.mp hle_real

/-- **Shokurov's rational polyhedron strict convex hull theorem.** Every real point
$v \in \mathbb{R}^\iota$ in a rational polyhedron $\{x \mid A x \ge b\}$
($A \in M_{\kappa \times \iota}(\mathbb{Q})$, $b \in \mathbb{Q}^\kappa$) is a strict convex
combination $v = \sum_{p=1}^q r_p x_p$ ($0 < r_p < 1$, $\sum_p r_p = 1$) of rational points
$x_p \in \mathbb{Q}^\iota$ lying in the same polyhedron and preserving every active equality
$(A v)_i = b_i$. -/
theorem exists_strictConvexCombination_rat_of_rationalPolyhedron
    {ι κ : Type*} [Fintype ι] [Finite κ] (A : κ → ι → ℚ) (b : κ → ℚ)
    (v : ι → ℝ) (hv : ∀ i, (b i : ℝ) ≤ ∑ j, (A i j : ℝ) * v j) :
    ∃ (q : ℕ) (x : Fin q → (ι → ℚ)) (r : Fin q → ℝ),
      1 ≤ q ∧
      (∀ p, 0 < r p ∧ r p < 1) ∧
      ∑ p, r p = 1 ∧
      (∀ p i, b i ≤ ∑ j, A i j * x p j) ∧
      (∀ p i, ∑ j, (A i j : ℝ) * v j = (b i : ℝ) → ∑ j, A i j * x p j = b i) ∧
      (∀ j, ∑ p, r p * (x p j : ℝ) = v j) := by
  classical
  have := Fintype.ofFinite κ
  let κEq := {i : κ // ∑ j, (A i j : ℝ) * v j = (b i : ℝ)}
  obtain ⟨x₀, hx₀⟩ := exists_rat_solution_of_exists_real_solution
    (fun i : κEq ↦ A i.1) (fun i : κEq ↦ b i.1) ⟨v, fun i ↦ i.2⟩
  obtain ⟨k, u, hu_ker, hu_span⟩ := exists_rat_basis_real_ker (fun i : κEq ↦ A i.1)
  have hw_ker : ∀ i : κEq, ∑ j, (A i.1 j : ℝ) * (v j - (x₀ j : ℝ)) = 0 := fun i ↦ by
    have hsum : ∑ j, (A i.1 j : ℝ) * (x₀ j : ℝ) = (b i.1 : ℝ) := by exact_mod_cast hx₀ i
    calc
      ∑ j, (A i.1 j : ℝ) * (v j - (x₀ j : ℝ))
        = (∑ j, (A i.1 j : ℝ) * v j) - ∑ j, (A i.1 j : ℝ) * (x₀ j : ℝ) := by
          simp [mul_sub, Finset.sum_sub_distrib]
      _ = (b i.1 : ℝ) - (b i.1 : ℝ) := by rw [i.2, hsum]
      _ = 0 := sub_self _
  obtain ⟨t, ht⟩ := hu_span (fun j ↦ v j - (x₀ j : ℝ)) hw_ker
  have hv_eq : ∀ j, v j = (x₀ j : ℝ) + ∑ l, t l * (u l j : ℝ) := fun j ↦ by linarith [ht j]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨2, fun _ ↦ x₀, fun _ ↦ (1 / 2 : ℝ), by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_two]; norm_num
    · intro _ i
      have hv_x₀ : ∀ j, v j = (x₀ j : ℝ) := fun j ↦ by simpa using hv_eq j
      have hle : (b i : ℝ) ≤ (∑ j, A i j * x₀ j : ℚ) := by
        push_cast; simpa [hv_x₀] using hv i
      exact Rat.cast_le.mp hle
    · intro _ i hi; exact hx₀ ⟨i, hi⟩
    · intro j
      rw [Fin.sum_univ_two, hv_eq j]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      ring
  · let strictSet : Finset κ :=
      Finset.univ.filter fun i ↦ ∑ j, (A i j : ℝ) * v j ≠ (b i : ℝ)
    let M : κ → ℝ := fun i ↦ ∑ l : Fin k, |∑ j, (A i j : ℝ) * (u l j : ℝ)|
    have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
        ∀ i, ∑ j, (A i j : ℝ) * v j ≠ (b i : ℝ) →
          δ * (M i + 1) ≤ (∑ j, (A i j : ℝ) * v j) - (b i : ℝ) := by
      rcases strictSet.eq_empty_or_nonempty with hempty | hne
      · refine ⟨1, zero_lt_one, fun i hi ↦ False.elim ?_⟩
        exact Finset.notMem_empty i (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      · let ratio : κ → ℝ := fun i ↦ ((∑ j, (A i j : ℝ) * v j) - (b i : ℝ)) / (M i + 1)
        refine ⟨strictSet.inf' hne ratio, ?_, fun i hi ↦ ?_⟩
        · rw [Finset.lt_inf'_iff]
          intro i hi
          have hlt_i : (b i : ℝ) < ∑ j, (A i j : ℝ) * v j :=
            lt_of_le_of_ne (hv i) (Finset.mem_filter.mp hi).2.symm
          exact div_pos (sub_pos.mpr hlt_i) (by linarith [hM_nonneg i])
        · have hden : 0 < M i + 1 := by linarith [hM_nonneg i]
          exact (le_div_iff₀ hden).mp
            (Finset.inf'_le ratio (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := hδ_exists
    choose lo hlo_gt hlo_lt using fun l : Fin k ↦ exists_rat_btwn (sub_lt_self (t l) hδ_pos)
    choose hi hhi_gt hhi_lt using fun l : Fin k ↦ exists_rat_btwn (lt_add_of_pos_right (t l) hδ_pos)
    let corner : (Fin k → Bool) → (Fin k → ℚ) := fun σ l ↦ if σ l then hi l else lo l
    let y : (Fin k → Bool) → (ι → ℚ) := fun σ j ↦ x₀ j + ∑ l, corner σ l * u l j
    let e : Fin (Fintype.card (Fin k → Bool)) ≃ (Fin k → Bool) :=
      (Fintype.equivFin (Fin k → Bool)).symm
    have hcorner_close : ∀ σ l, |(corner σ l : ℝ) - t l| ≤ δ := fun σ l ↦ by
      dsimp only [corner]
      split_ifs
      · rw [abs_le]; constructor <;> linarith [hhi_gt l, hhi_lt l]
      · rw [abs_le]; constructor <;> linarith [hlo_gt l, hlo_lt l]
    have hpoly : ∀ σ, (∀ i, ∑ j, (A i j : ℝ) * v j = (b i : ℝ) → ∑ j, A i j * y σ j = b i) ∧
        (∀ i, b i ≤ ∑ j, A i j * y σ j) := fun σ ↦
      rat_perturbation_satisfies_polyhedron (fun i h ↦ hx₀ ⟨i, h⟩) (fun l i h ↦ hu_ker l ⟨i, h⟩)
        hv_eq hδ_pos hδ_bound (corner σ) (hcorner_close σ)
    refine ⟨Fintype.card (Fin k → Bool), fun p ↦ y (e p), fun p ↦ boxWeight lo hi t (e p),
      Fintype.card_pos, fun p ↦ boxWeight_pos_and_lt_one hk hlo_lt hhi_gt (e p),
      by rw [Equiv.sum_comp e (boxWeight lo hi t)]; exact sum_boxWeight hlo_lt hhi_gt,
      fun p i ↦ (hpoly (e p)).2 i, fun p i h ↦ (hpoly (e p)).1 i h, fun j ↦ ?_⟩
    rw [Equiv.sum_comp e (fun σ ↦ boxWeight lo hi t σ * (y σ j : ℝ))]
    calc
      ∑ σ : Fin k → Bool, boxWeight lo hi t σ * (y σ j : ℝ)
        = ∑ σ : Fin k → Bool,
            (boxWeight lo hi t σ * (x₀ j : ℝ) +
              ∑ l, (boxWeight lo hi t σ * (corner σ l : ℝ)) * (u l j : ℝ)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          dsimp only [y]
          push_cast
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (∑ σ : Fin k → Bool, boxWeight lo hi t σ) * (x₀ j : ℝ) +
            ∑ l, (∑ σ : Fin k → Bool, boxWeight lo hi t σ * (corner σ l : ℝ)) * (u l j : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 1 * (x₀ j : ℝ) + ∑ l, t l * (u l j : ℝ) := by
          rw [sum_boxWeight hlo_lt hhi_gt]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1
          simpa [corner, apply_ite ((↑) : ℚ → ℝ)] using
            sum_boxWeight_mul_corner hlo_lt hhi_gt l
      _ = v j := by rw [one_mul, hv_eq j]

end RationalPolyhedron

/-! ### Part 3: Convexity and Shokurov Polytope Reduction for Real Weil Divisors -/

section DivisorDecomposition

/-- Finite affine-combination linearity of valuation log discrepancies: whenever $\sum_p r_p = 1$,
$a(e; X, \sum_p r_p \Delta_p) = \sum_p r_p \, a(e; X, \Delta_p)$. -/
theorem logDiscrepancy_finset_combo {E I ι : Type*} [Fintype ι]
    (a₀ : E → ℝ) (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ))
    (r : ι → ℝ) (Δ : ι → RealWeilDivisor I) (hr : ∑ p, r p = 1) (e : E) :
    logDiscrepancy a₀ mult (∑ p, r p • Δ p) e =
      ∑ p, r p * logDiscrepancy a₀ mult (Δ p) e := by
  rw [logDiscrepancy_def, map_sum]
  simp_rw [map_smul, smul_eq_mul, logDiscrepancy_def, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hr, one_mul]

/-- Finite convex combination stability of regional log canonicity `IsLogCanonicalOn`. -/
theorem IsLogCanonicalOn.finset_combo {X E I ι : Type*} [Fintype ι]
    {S : Set E} {center : E → Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {V : Set X}
    {r : ι → ℝ} {Δ : ι → RealWeilDivisor I}
    (hΔ : ∀ p, IsLogCanonicalOn S center a₀ mult (Δ p) V)
    (hr_nonneg : ∀ p, 0 ≤ r p) (hr_sum : ∑ p, r p = 1) :
    IsLogCanonicalOn S center a₀ mult (∑ p, r p • Δ p) V := fun e he hne ↦ by
  rw [logDiscrepancy_finset_combo a₀ mult r Δ hr_sum e]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hr_nonneg p) (hΔ p e he hne)

/-- If each boundary $\Delta_p$ in a finite convex combination $\sum_p r_p \Delta_p$ is log
canonical on an open neighborhood $U_p \supseteq Z$, then the convex combination is log canonical
on the open neighborhood $U = \bigcap_p U_p \supseteq Z$. -/
theorem exists_open_inter_isLogCanonicalOn_finset_combo {X E I ι : Type*}
    [TopologicalSpace X] [Fintype ι]
    {S : Set E} {center : E → Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Z : Set X}
    {r : ι → ℝ} {Δ : ι → RealWeilDivisor I}
    (hr_nonneg : ∀ p, 0 ≤ r p) (hr_sum : ∑ p, r p = 1)
    (hΔ : ∀ p, ∃ U : Set X, IsOpen U ∧ Z ⊆ U ∧
      IsLogCanonicalOn S center a₀ mult (Δ p) U) :
    ∃ U : Set X, IsOpen U ∧ Z ⊆ U ∧
      IsLogCanonicalOn S center a₀ mult (∑ p, r p • Δ p) U := by
  choose U hU_open hZU hU_lc using hΔ
  refine ⟨⋂ p : ι, U p, isOpen_iInter_of_finite hU_open, Set.subset_iInter hZU, ?_⟩
  exact IsLogCanonicalOn.finset_combo
    (fun p ↦ (hU_lc p).mono_set (Set.iInter_subset U p)) hr_nonneg hr_sum

private lemma finsupp_sum_apply {α β R : Type*} [Semiring R] {s : Finset β}
    (f : β → α →₀ R) (a : α) : (∑ b ∈ s, f b) a = ∑ b ∈ s, f b a :=
  map_sum (Finsupp.lapply (R := R) a) f s

private lemma sum_single_coords_apply_mem {I R : Type*} [Semiring R] {J : Finset I}
    (c : {j : I // j ∈ J} → R) {i : I} (hi : i ∈ J) :
    (∑ j : {j : I // j ∈ J}, c j • Finsupp.single j.1 (1 : R)) i = c ⟨i, hi⟩ := by
  classical
  rw [finsupp_sum_apply]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro j _ hjne
    have hne : j.1 ≠ i := fun h ↦ hjne (Subtype.ext h)
    simp [hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma sum_single_coords_apply_notMem {I R : Type*} [Semiring R] {J : Finset I}
    (c : {j : I // j ∈ J} → R) {i : I} (hi : i ∉ J) :
    (∑ j : {j : I // j ∈ J}, c j • Finsupp.single j.1 (1 : R)) i = 0 := by
  classical
  rw [finsupp_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : j.1 ≠ i := fun h ↦ hi (h ▸ j.2)
  simp [hne]

private lemma finsupp_eq_sum_single_of_support_subset {I R : Type*} [Semiring R] {J : Finset I}
    (D : I →₀ R) (hsupp : D.support ⊆ J) :
    D = ∑ j : {j : I // j ∈ J}, D j.1 • Finsupp.single j.1 (1 : R) := by
  apply Finsupp.ext; intro i
  by_cases hi : i ∈ J
  · exact (sum_single_coords_apply_mem (fun j : {j : I // j ∈ J} ↦ D j.1) hi).symm
  · rw [sum_single_coords_apply_notMem _ hi]
    exact Finsupp.notMem_support_iff.mp (fun h ↦ hi (hsupp h))

/-- **Shokurov rational polytope decomposition theorem for divisors.** Let $B$ be an effective
$\mathbb{R}$-Weil divisor supported on a finite set $J$, satisfying finitely many rational linear
Cartier equations $\sum_{j \in J} C_{c, j} B_j = \mathrm{rhs}_c$ and having nonnegative log
discrepancy across a finite set of valuations $E_0$ with rational base discrepancies $a_0$ and
compatible rational multiplicity functionals $\mathrm{mult}_{\mathbb{Q}}$. Then $B$ is a strict
real convex combination $B = \sum_{p=1}^q r_p (B_p)_{\mathbb{R}}$ ($0 < r_p < 1$, $\sum_p r_p = 1$)
of effective $\mathbb{Q}$-Weil divisors $B_p$ supported on $J$ that satisfy the same rational
Cartier equations and retain nonnegative log discrepancy across $E_0$. -/
theorem exists_ratWeilDivisor_strictConvex_decomp_isLogCanonicalOn
    {E I κ : Type*} [Finite κ]
    (J : Finset I) (B : RealWeilDivisor I) (hB_nonneg : 0 ≤ B) (hB_supp : B.support ⊆ J)
    (C : κ → I → ℚ) (rhs : κ → ℚ) (hCartier : ∀ c, ∑ j ∈ J, (C c j : ℝ) * B j = (rhs c : ℝ))
    (E₀ : Finset E) (a₀ : E → ℚ)
    (multQ : E → (RatWeilDivisor I →ₗ[ℚ] ℚ))
    (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ))
    (hcompat : ∀ e D, mult e (RatWeilDivisor.toRealWeilDivisor D) = (multQ e D : ℝ))
    (hlc : ∀ e ∈ E₀, 0 ≤ logDiscrepancy (fun e ↦ (a₀ e : ℝ)) mult B e) :
    ∃ (q : ℕ) (r : Fin q → ℝ) (BQ : Fin q → RatWeilDivisor I),
      1 ≤ q ∧
      (∀ p, 0 < r p ∧ r p < 1) ∧
      ∑ p, r p = 1 ∧
      B = ∑ p, r p • RatWeilDivisor.toRealWeilDivisor (BQ p) ∧
      (∀ p, 0 ≤ BQ p) ∧
      (∀ p, (BQ p).support ⊆ J) ∧
      (∀ p c, ∑ j ∈ J, C c j * BQ p j = rhs c) ∧
      (∀ p, ∀ e ∈ E₀,
        0 ≤ logDiscrepancy (fun e ↦ (a₀ e : ℝ)) mult (RatWeilDivisor.toRealWeilDivisor (BQ p)) e)
      := by
  classical
  let ι := {j : I // j ∈ J}
  let v : ι → ℝ := fun j ↦ B j.1
  have hmult_B : ∀ e : E,
      mult e B = ∑ j : ι, (multQ e (Finsupp.single j.1 (1 : ℚ)) : ℝ) * v j := by
    intro e
    conv_lhs => rw [finsupp_eq_sum_single_of_support_subset B hB_supp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsing : Finsupp.single j.1 (1 : ℝ) =
        RatWeilDivisor.toRealWeilDivisor (Finsupp.single j.1 (1 : ℚ)) := by
      rw [RatWeilDivisor.toRealWeilDivisor_single, Rat.cast_one]
    rw [map_smul, smul_eq_mul, hsing, hcompat, mul_comm]
  let κ' := ι ⊕ κ ⊕ {e : E // e ∈ E₀}
  let A : κ' → ι → ℚ := fun k j ↦
    match k with
    | Sum.inl j₀ => if j = j₀ then 1 else 0
    | Sum.inr (Sum.inl c) => C c j.1
    | Sum.inr (Sum.inr e) => -multQ e.1 (Finsupp.single j.1 (1 : ℚ))
  let b : κ' → ℚ := fun k ↦
    match k with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl c) => rhs c
    | Sum.inr (Sum.inr e) => -(1 + a₀ e.1)
  have hCartier_sub : ∀ c : κ, ∑ j : ι, (C c j.1 : ℝ) * v j = (rhs c : ℝ) := fun c ↦ by
    rw [← hCartier c]
    exact Finset.sum_coe_sort J (fun j ↦ (C c j : ℝ) * B j)
  have hv_ineq : ∀ k : κ', (b k : ℝ) ≤ ∑ j : ι, (A k j : ℝ) * v j := by
    rintro (j₀ | c | e)
    · simp only [A, b, Rat.cast_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_one, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hB_nonneg j₀.1
    · simp only [A, b]; exact (hCartier_sub c).ge
    · simp only [A, b, Rat.cast_neg, Rat.cast_add, Rat.cast_one, neg_mul, Finset.sum_neg_distrib]
      have he := hlc e.1 e.2
      rw [logDiscrepancy_def, hmult_B e.1] at he
      linarith
  obtain ⟨q, x, r, hq, hr_btwn, hr_sum, hx_ineq, hx_eq, hx_combo⟩ :=
    exists_strictConvexCombination_rat_of_rationalPolyhedron A b v hv_ineq
  let BQ : Fin q → RatWeilDivisor I := fun p ↦ ∑ j : ι, x p j • Finsupp.single j.1 (1 : ℚ)
  have hBQ_supp : ∀ p, (BQ p).support ⊆ J := fun p i hi ↦ by
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hi (sum_single_coords_apply_notMem (x p) hnot)
  have hBQ_nonneg : ∀ p, 0 ≤ BQ p := fun p i ↦ by
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hi : i ∈ J
    · rw [sum_single_coords_apply_mem (x p) hi]
      simpa [A, b] using hx_ineq p (Sum.inl ⟨i, hi⟩)
    · rw [sum_single_coords_apply_notMem (x p) hi]
  have hBQ_Cartier : ∀ p c, ∑ j ∈ J, C c j * BQ p j = rhs c := fun p c ↦ by
    have heq := hx_eq p (Sum.inr (Sum.inl c)) (hCartier_sub c)
    rw [← Finset.sum_coe_sort J (fun j ↦ C c j * BQ p j)]
    calc
      ∑ j : ι, C c j.1 * BQ p j.1 = ∑ j : ι, C c j.1 * x p j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [sum_single_coords_apply_mem (x p) j.2]
      _ = rhs c := heq
  have hBQ_lc : ∀ p, ∀ e ∈ E₀,
      0 ≤ logDiscrepancy (fun e ↦ (a₀ e : ℝ)) mult (RatWeilDivisor.toRealWeilDivisor (BQ p)) e := by
    intro p e he
    have hmult_BQ : mult e (RatWeilDivisor.toRealWeilDivisor (BQ p)) =
        ((∑ j : ι, multQ e (Finsupp.single j.1 (1 : ℚ)) * x p j : ℚ) : ℝ) := by
      rw [hcompat]
      congr 1
      dsimp only [BQ]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [logDiscrepancy_def, hmult_BQ]
    have hcast : ((-(1 + a₀ e) : ℚ) : ℝ) ≤
        ((∑ j : ι, (-multQ e (Finsupp.single j.1 (1 : ℚ))) * x p j : ℚ) : ℝ) :=
      Rat.cast_le.mpr (hx_ineq p (Sum.inr (Sum.inr ⟨e, he⟩)))
    push_cast at hcast ⊢
    simp only [neg_mul, Finset.sum_neg_distrib] at hcast
    linarith
  have hB_decomp : B = ∑ p, r p • RatWeilDivisor.toRealWeilDivisor (BQ p) := by
    apply Finsupp.ext; intro i
    rw [finsupp_sum_apply]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RatWeilDivisor.toRealWeilDivisor_apply]
    by_cases hi : i ∈ J
    · have hstep : ∀ p, (BQ p i : ℝ) = (x p ⟨i, hi⟩ : ℝ) := fun p ↦ by
        rw [show BQ p i = x p ⟨i, hi⟩ from sum_single_coords_apply_mem (x p) hi]
      simp_rw [hstep]
      exact (hx_combo ⟨i, hi⟩).symm
    · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hi (hB_supp h))]
      symm
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [sum_single_coords_apply_notMem (x p) hi, Rat.cast_zero, mul_zero]
  exact ⟨q, r, BQ, hq, hr_btwn, hr_sum, hB_decomp, hBQ_nonneg, hBQ_supp, hBQ_Cartier, hBQ_lc⟩

/-- Regional form of Shokurov's rational polytope decomposition for `IsLogCanonicalOn`: if $B$ is
effective, supported on $J$, satisfies rational Cartier equations, and is log canonical on $V$ over
a finite valuation set $S$, then $B = \sum_{p=1}^q r_p (B_p)_{\mathbb{R}}$ with each $B_p$ an
effective $\mathbb{Q}$-Weil divisor supported on $J$, preserving the Cartier equations, and
satisfying `IsLogCanonicalOn` on $V$. -/
theorem exists_ratWeilDivisor_strictConvex_decomp_isLogCanonicalOn_set
    {X E I κ : Type*} [Finite κ]
    (S : Finset E) (center : E → Set X) (V : Set X)
    (J : Finset I) (B : RealWeilDivisor I) (hB_nonneg : 0 ≤ B) (hB_supp : B.support ⊆ J)
    (C : κ → I → ℚ) (rhs : κ → ℚ) (hCartier : ∀ c, ∑ j ∈ J, (C c j : ℝ) * B j = (rhs c : ℝ))
    (a₀ : E → ℚ)
    (multQ : E → (RatWeilDivisor I →ₗ[ℚ] ℚ))
    (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ))
    (hcompat : ∀ e D, mult e (RatWeilDivisor.toRealWeilDivisor D) = (multQ e D : ℝ))
    (hlc : IsLogCanonicalOn (S : Set E) center (fun e ↦ (a₀ e : ℝ)) mult B V) :
    ∃ (q : ℕ) (r : Fin q → ℝ) (BQ : Fin q → RatWeilDivisor I),
      1 ≤ q ∧
      (∀ p, 0 < r p ∧ r p < 1) ∧
      ∑ p, r p = 1 ∧
      B = ∑ p, r p • RatWeilDivisor.toRealWeilDivisor (BQ p) ∧
      (∀ p, 0 ≤ BQ p) ∧
      (∀ p, (BQ p).support ⊆ J) ∧
      (∀ p c, ∑ j ∈ J, C c j * BQ p j = rhs c) ∧
      (∀ p, IsLogCanonicalOn (S : Set E) center (fun e ↦ (a₀ e : ℝ)) mult
        (RatWeilDivisor.toRealWeilDivisor (BQ p)) V) := by
  classical
  let E₀ : Finset E := S.filter fun e ↦ (center e ∩ V).Nonempty
  have hlc₀ : ∀ e ∈ E₀, 0 ≤ logDiscrepancy (fun e ↦ (a₀ e : ℝ)) mult B e := fun e he ↦ by
    obtain ⟨heS, hne⟩ := Finset.mem_filter.mp he
    exact hlc e (Finset.mem_coe.mpr heS) hne
  obtain ⟨q, r, BQ, hq, hr_btwn, hr_sum, hB_decomp, hBQ_nonneg, hBQ_supp, hBQ_Cartier, hBQ_lc⟩ :=
    exists_ratWeilDivisor_strictConvex_decomp_isLogCanonicalOn
      J B hB_nonneg hB_supp C rhs hCartier E₀ a₀ multQ mult hcompat hlc₀
  refine ⟨q, r, BQ, hq, hr_btwn, hr_sum, hB_decomp, hBQ_nonneg, hBQ_supp, hBQ_Cartier, ?_⟩
  intro p e heS hne
  exact hBQ_lc p e (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp heS, hne⟩)

end DivisorDecomposition

/-! ### Part 4: Concrete Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- Rational coordinate multiplicity functional on `RatWeilDivisor (Fin 2)`. -/
def finTwoCoordMultQ (e : Fin 2) : RatWeilDivisor (Fin 2) →ₗ[ℚ] ℚ :=
  Finsupp.lapply e

/-- Definitional unfolding of `finTwoCoordMultQ`. -/
lemma finTwoCoordMultQ_def (e : Fin 2) : finTwoCoordMultQ e = Finsupp.lapply e := rfl

/-- Evaluation of `finTwoCoordMultQ` on a divisor in `RatWeilDivisor (Fin 2)`. -/
@[simp, grind =]
lemma finTwoCoordMultQ_apply (e : Fin 2) (D : RatWeilDivisor (Fin 2)) :
    finTwoCoordMultQ e D = D e := rfl

/-- Compatibility of `finTwoCoordMult` with `finTwoCoordMultQ` under
`RatWeilDivisor.toRealWeilDivisor`. -/
theorem finTwoCoordMult_toRealWeilDivisor (e : Fin 2) (D : RatWeilDivisor (Fin 2)) :
    finTwoCoordMult e (RatWeilDivisor.toRealWeilDivisor D) = (finTwoCoordMultQ e D : ℝ) := by
  rw [finTwoCoordMult_apply, RatWeilDivisor.toRealWeilDivisor_apply, finTwoCoordMultQ_apply]

/-- Irrational boundary divisor $\frac{\sqrt{2}}{2}[0] + (1 - \frac{\sqrt{2}}{2})[1]$ on
`RealWeilDivisor (Fin 2)`. -/
noncomputable def finTwoIrrationalBoundary : RealWeilDivisor (Fin 2) :=
  Finsupp.single 0 (Real.sqrt 2 / 2) + Finsupp.single 1 (1 - Real.sqrt 2 / 2)

/-- Definitional unfolding of `finTwoIrrationalBoundary`. -/
lemma finTwoIrrationalBoundary_def :
    finTwoIrrationalBoundary =
      Finsupp.single 0 (Real.sqrt 2 / 2) + Finsupp.single 1 (1 - Real.sqrt 2 / 2) := rfl

/-- Coefficient of `finTwoIrrationalBoundary` at index `0`. -/
@[simp, grind =]
lemma finTwoIrrationalBoundary_zero : finTwoIrrationalBoundary 0 = Real.sqrt 2 / 2 := by
  simp [finTwoIrrationalBoundary_def]

/-- Coefficient of `finTwoIrrationalBoundary` at index `1`. -/
@[simp, grind =]
lemma finTwoIrrationalBoundary_one : finTwoIrrationalBoundary 1 = 1 - Real.sqrt 2 / 2 := by
  simp [finTwoIrrationalBoundary_def]

/-- Positive Shokurov polytope witness on the nontrivial carrier `RealWeilDivisor (Fin 2)`: the
irrational boundary $\frac{\sqrt{2}}{2}[0] + (1 - \frac{\sqrt{2}}{2})[1]$ decomposes as a strict
convex combination of effective $\mathbb{Q}$-Weil divisors preserving the Cartier equation
$x_0 + x_1 = 1$ and log canonicity. -/
theorem exists_ratWeilDivisor_decomp_finTwoIrrationalBoundary :
    ∃ (q : ℕ) (r : Fin q → ℝ) (BQ : Fin q → RatWeilDivisor (Fin 2)),
      1 ≤ q ∧
      (∀ p, 0 < r p ∧ r p < 1) ∧
      ∑ p, r p = 1 ∧
      finTwoIrrationalBoundary = ∑ p, r p • RatWeilDivisor.toRealWeilDivisor (BQ p) ∧
      (∀ p, 0 ≤ BQ p) ∧
      (∀ p, BQ p 0 + BQ p 1 = 1) ∧
      (∀ p, IsLogCanonicalOn Set.univ (fun e : Fin 2 ↦ {e}) (fun _ ↦ 0) finTwoCoordMult
        (RatWeilDivisor.toRealWeilDivisor (BQ p)) Set.univ) := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hsqrt_le_one : Real.sqrt 2 / 2 ≤ 1 := by
    have hsq : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have hnonneg : 0 ≤ finTwoIrrationalBoundary := fun i ↦ by
    fin_cases i
    · simpa using hsqrt_nonneg
    · simp only [Fin.mk_one, Finsupp.coe_zero, Pi.zero_apply, finTwoIrrationalBoundary_one]
      linarith
  have hCartier : ∀ _ : Fin 1,
      ∑ j ∈ (Finset.univ : Finset (Fin 2)), ((1 : ℚ) : ℝ) * finTwoIrrationalBoundary j =
        ((1 : ℚ) : ℝ) := fun _ ↦ by
    rw [Fin.sum_univ_two]
    simp only [Rat.cast_one, one_mul, finTwoIrrationalBoundary_zero, finTwoIrrationalBoundary_one]
    ring
  have hlc : IsLogCanonicalOn ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))
      (fun e : Fin 2 ↦ {e}) (fun _ ↦ ((0 : ℚ) : ℝ)) finTwoCoordMult
      finTwoIrrationalBoundary Set.univ := fun e _ _ ↦ by
    rw [logDiscrepancy_def, finTwoCoordMult_apply]
    fin_cases e
    · simp only [Fin.zero_eta, Rat.cast_zero, add_zero, finTwoIrrationalBoundary_zero]
      linarith
    · simp only [Fin.mk_one, Rat.cast_zero, add_zero, finTwoIrrationalBoundary_one]
      linarith
  obtain ⟨q, r, BQ, hq, hr_btwn, hr_sum, hdecomp, hBQ_nonneg, -, hBQ_Cartier, hBQ_lc⟩ :=
    exists_ratWeilDivisor_strictConvex_decomp_isLogCanonicalOn_set
      (Finset.univ : Finset (Fin 2)) (fun e : Fin 2 ↦ {e}) Set.univ
      (Finset.univ : Finset (Fin 2)) finTwoIrrationalBoundary hnonneg
      (Finset.subset_univ _) (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℚ)) (fun _ ↦ (1 : ℚ))
      hCartier (fun _ ↦ (0 : ℚ)) finTwoCoordMultQ finTwoCoordMult
      finTwoCoordMult_toRealWeilDivisor hlc
  refine ⟨q, r, BQ, hq, hr_btwn, hr_sum, hdecomp, hBQ_nonneg, fun p ↦ ?_, fun p ↦ ?_⟩
  · have hc := hBQ_Cartier p 0
    rw [Fin.sum_univ_two] at hc
    simpa using hc
  · simpa using hBQ_lc p

/-- Sharpness witness for rationality of defining equations: the linear equation $x = \sqrt{2}$ on
`Fin 1 → ℝ` admits a real solution but no rational solution. -/
theorem not_exists_rat_solution_sqrt_two :
    (∃ v : Fin 1 → ℝ, ∑ j : Fin 1, (1 : ℝ) * v j = Real.sqrt 2) ∧
    ¬ ∃ x₀ : Fin 1 → ℚ, ∑ j : Fin 1, (1 : ℝ) * (x₀ j : ℝ) = Real.sqrt 2 := by
  refine ⟨⟨fun _ ↦ Real.sqrt 2, by simp⟩, ?_⟩
  rintro ⟨x₀, hx₀⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] at hx₀
  exact irrational_sqrt_two ⟨x₀ 0, hx₀⟩

end Witnesses

end TauCeti.AlgebraicGeometry
