module

public import PaperLib.Geometry.Building.LatticeBuilding
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# The Bruhat–Tits $p$-adic Tree: Connectedness, Projective-Line Neighbors, and Regularity

Let `p : ℕ` be a prime (`[Fact p.Prime]`). Building on
`PaperLib.Geometry.Building.LatticeBuilding`, this module constructs the Bruhat–Tits $p$-adic
tree of `PGL(2, ℚ_[p])` as a simple graph under standard Lean axioms and establishes its
connectedness, projective-line vertex links, local finiteness, and `(p + 1)`-regularity:

1. **The Bruhat–Tits $p$-adic graph and connectedness** (`BruhatTits.padicTree`,
   `BruhatTits.stdVertex`, `BruhatTits.diagMatrixGL`, `BruhatTits.padicTree_connected`):
   specializes `BruhatTits.vertexGraph` to `(ℤ_[p], ℚ_[p])` in rank `2` with uniformizer `p` and
   proves connectedness via diagonal lattice operators and Smith normal form over `ℤ_[p]`.
2. **Projective-line neighborhoods and `(p + 1)`-regularity**
   (`BruhatTits.padicTreeNeighborStdEquiv`, `BruhatTits.padicTreeNeighborSmulEquiv`,
   `BruhatTits.instLocallyFinitePadicTree`, `BruhatTits.padicTree_isRegularOfDegree`): establishes
   an explicit bijection between `(padicTree p).neighborSet (stdVertex p)` and the projective line
   `ℙ (ZMod p) (Fin 2 → ZMod p)` over `𝔽_p`, proves `GL(2, ℚ_[p])`-equivariance of neighbor sets,
   and deduces local finiteness and `(p + 1)`-regularity. (Acyclicity `BruhatTits.padicTree_isTree`
   and the `PGL(2, ℚ_[p])`-action live in `PaperLib.Geometry.Building.PadicTreeAction`.)

## Main declarations

* `BruhatTits.algebraMap_p_isUnit`, `BruhatTits.padicTree`, `BruhatTits.stdVertex`,
  `BruhatTits.diagMatrixGL`: unit property of `p` in `ℚ_[p]`, the Bruhat–Tits $p$-adic graph, its
  standard base vertex `[ℤ_[p]²]`, and diagonal operators `diag(p^a, p^b)` in `GL (Fin 2) ℚ_[p]`.
* `BruhatTits.padicTree_connected`: connectedness of `padicTree p` via Smith normal form.
* `BruhatTits.padicTreeNeighborStdEquiv`, `BruhatTits.padicTreeNeighborSmulEquiv`,
  `BruhatTits.instLocallyFinitePadicTree`, `BruhatTits.padicTree_isRegularOfDegree`: `ℙ¹(𝔽_p)`
  neighbor bijection at `stdVertex p`, `GL (Fin 2) ℚ_[p]` neighbor equivariance, local finiteness,
  and `(p + 1)`-regularity.
-/

public section

noncomputable section

open Matrix
open scoped MatrixGroups Pointwise LinearAlgebra.Projectivization

namespace BruhatTits

section PadicTreeDefs

variable (p : ℕ) [Fact p.Prime]

/-- The image of the uniformizer `p : ℤ_[p]` in `ℚ_[p]` is nonzero, hence a unit. -/
theorem algebraMap_p_isUnit : IsUnit (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simpa [PadicInt.algebraMap_apply] using hp.isUnit

/-- The **Bruhat–Tits $p$-adic tree** on `LatticeVertex ℤ_[p] ℚ_[p] 2`, defined via `p`-adjacency
of homothety classes of full-rank `ℤ_[p]`-lattices in `ℚ_[p]²`. -/
@[expose] def padicTree : SimpleGraph (LatticeVertex ℤ_[p] ℚ_[p] 2) :=
  vertexGraph (p : ℤ_[p]) (algebraMap_p_isUnit p)

/-- The **standard base vertex** `[ℤ_[p]²]` of the Bruhat–Tits $p$-adic tree. -/
@[expose] def stdVertex : LatticeVertex ℤ_[p] ℚ_[p] 2 :=
  LatticeVertex.mk (stdLattice ℤ_[p] ℚ_[p] 2)

variable {p}

theorem padicTree_def :
    padicTree p = vertexGraph (p : ℤ_[p]) (algebraMap_p_isUnit p) := rfl

theorem stdVertex_def :
    stdVertex p = LatticeVertex.mk (stdLattice ℤ_[p] ℚ_[p] 2) := rfl

@[simp, grind =]
theorem padicTree_adj_iff {v₁ v₂ : LatticeVertex ℤ_[p] ℚ_[p] 2} :
    (padicTree p).Adj v₁ v₂ ↔ IsAdjacent (p : ℤ_[p]) v₁ v₂ := Iff.rfl

end PadicTreeDefs

section PadicHelpers

private lemma exists_p_pow_mul_mem_stdLattice {p : ℕ} [Fact p.Prime] (v : Fin 2 → ℚ_[p]) :
    ∃ m : ℕ, (p : ℚ_[p]) ^ m • v ∈ stdLattice ℤ_[p] ℚ_[p] 2 := by
  have hnorm : ∃ m : ℕ, ∀ i : Fin 2, ‖(p : ℚ_[p]) ^ m * v i‖ ≤ 1 := by
    have h0 : ∃ m0 : ℕ, ‖(p : ℚ_[p]) ^ m0 * v 0‖ ≤ 1 := by
      rcases eq_or_ne (v 0) 0 with hv0 | hv0
      · exact ⟨0, by simp [hv0]⟩
      · refine ⟨(max (- (v 0).valuation) 0).toNat, ?_⟩
        rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hv0,
          inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by
            exact_mod_cast (Fact.out : p.Prime).ne_zero)]
        rw [zpow_le_one_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)]
        omega
    have h1 : ∃ m1 : ℕ, ‖(p : ℚ_[p]) ^ m1 * v 1‖ ≤ 1 := by
      rcases eq_or_ne (v 1) 0 with hv1 | hv1
      · exact ⟨0, by simp [hv1]⟩
      · refine ⟨(max (- (v 1).valuation) 0).toNat, ?_⟩
        rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hv1,
          inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by
            exact_mod_cast (Fact.out : p.Prime).ne_zero)]
        rw [zpow_le_one_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)]
        omega
    rcases h0 with ⟨m0, hm0⟩
    rcases h1 with ⟨m1, hm1⟩
    refine ⟨max m0 m1, fun i ↦ ?_⟩
    fin_cases i
    · have hle : ‖(p : ℚ_[p]) ^ max m0 m1 * v 0‖ ≤ ‖(p : ℚ_[p]) ^ m0 * v 0‖ := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Padic.norm_p]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hp_inv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
          (by exact_mod_cast (Fact.out : p.Prime).one_le)
        exact pow_le_pow_of_le_one (by positivity) hp_inv (le_max_left _ _)
      exact hle.trans hm0
    · have hle : ‖(p : ℚ_[p]) ^ max m0 m1 * v 1‖ ≤ ‖(p : ℚ_[p]) ^ m1 * v 1‖ := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Padic.norm_p]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hp_inv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
          (by exact_mod_cast (Fact.out : p.Prime).one_le)
        exact pow_le_pow_of_le_one (by positivity) hp_inv (le_max_right _ _)
      exact hle.trans hm1
  rcases hnorm with ⟨m, hm⟩
  refine ⟨m, fun i ↦ ?_⟩
  exact ⟨⟨(p : ℚ_[p]) ^ m * v i, hm i⟩, rfl⟩

private lemma exists_p_pow_smul_le_stdLattice {p : ℕ} [Fact p.Prime]
    (L : FullRankLattice ℤ_[p] ℚ_[p] 2) :
    ∃ m : ℕ, (GeneralLinearGroup.scalar (Fin 2)
      ((algebraMap_p_isUnit p).unit ^ m) • L).toSubmodule ≤ stdSubmodule ℤ_[p] ℚ_[p] 2 := by
  obtain ⟨g, hg⟩ := exists_smul_stdLattice L
  have hcol0 := exists_p_pow_mul_mem_stdLattice
    ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) *ᵥ Pi.single 0 (1 : ℚ_[p]))
  have hcol1 := exists_p_pow_mul_mem_stdLattice
    ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) *ᵥ Pi.single 1 (1 : ℚ_[p]))
  rcases hcol0 with ⟨m0, hm0⟩
  rcases hcol1 with ⟨m1, hm1⟩
  refine ⟨max m0 m1, ?_⟩
  let u : ℚ_[p]ˣ := (algebraMap_p_isUnit p).unit ^ max m0 m1
  rw [← hg, ← mul_smul, GeneralLinearGroup.scalar_commute, mul_smul]
  change (g • (GeneralLinearGroup.scalar (Fin 2) u • stdLattice ℤ_[p] ℚ_[p] 2)).toSubmodule ≤
    (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule
  rw [FullRankLattice.toSubmodule_le_iff]
  have heq :
      g • (GeneralLinearGroup.scalar (Fin 2) u • stdLattice ℤ_[p] ℚ_[p] 2) =
        (g * GeneralLinearGroup.scalar (Fin 2) u) • stdLattice ℤ_[p] ℚ_[p] 2 :=
    (mul_smul _ _ _).symm
  rw [heq, smul_stdLattice_le_stdLattice_iff]
  intro i j
  have hmul :
      ((g * GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) ℚ_[p]) :
        Matrix (Fin 2) (Fin 2) ℚ_[p]) i j =
        (p : ℚ_[p]) ^ max m0 m1 * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j := by
    have hdiag :
        ((GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) ℚ_[p]) :
          Matrix (Fin 2) (Fin 2) ℚ_[p]) =
          Matrix.diagonal fun _ : Fin 2 ↦ (p : ℚ_[p]) ^ max m0 m1 := by
      rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      simp [u, Units.val_pow_eq_pow_val]
    rw [GeneralLinearGroup.coe_mul, hdiag, Matrix.mul_diagonal, mul_comm]
  rw [hmul]
  fin_cases j
  · obtain ⟨k, hk⟩ := le_iff_exists_add.mp (le_max_left m0 m1)
    rw [hk, add_comm, pow_add, mul_assoc]
    have hm0i : (p : ℚ_[p]) ^ m0 * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i 0 ∈
        Set.range (algebraMap ℤ_[p] ℚ_[p]) := by
      simpa [Matrix.mulVec_single_one] using hm0 i
    rcases hm0i with ⟨a, ha⟩
    refine ⟨(p : ℤ_[p]) ^ k * a, ?_⟩
    rw [PadicInt.algebraMap_apply]
    push_cast
    rw [← PadicInt.algebraMap_apply a, ha]
  · obtain ⟨k, hk⟩ := le_iff_exists_add.mp (le_max_right m0 m1)
    rw [hk, add_comm, pow_add, mul_assoc]
    have hm1i : (p : ℚ_[p]) ^ m1 * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i 1 ∈
        Set.range (algebraMap ℤ_[p] ℚ_[p]) := by
      simpa [Matrix.mulVec_single_one] using hm1 i
    rcases hm1i with ⟨a, ha⟩
    refine ⟨(p : ℤ_[p]) ^ k * a, ?_⟩
    rw [PadicInt.algebraMap_apply]
    push_cast
    rw [← PadicInt.algebraMap_apply a, ha]

/-- Diagonal matrix $\mathrm{diag}(p^a, p^b)$ in `GL (Fin 2) ℚ_[p]`. -/
@[expose] def diagMatrixGL (p : ℕ) [Fact p.Prime] (a b : ℤ) : GL (Fin 2) ℚ_[p] :=
  ⟨Matrix.diagonal ![(p : ℚ_[p]) ^ a, (p : ℚ_[p]) ^ b],
    Matrix.diagonal ![(p : ℚ_[p]) ^ (-a), (p : ℚ_[p]) ^ (-b)], by
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hp)], by
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hp)]⟩

lemma diagMatrixGL_apply {p : ℕ} [Fact p.Prime] (a b : ℤ) :
    (diagMatrixGL p a b : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      Matrix.diagonal ![(p : ℚ_[p]) ^ a, (p : ℚ_[p]) ^ b] := rfl

private lemma exists_gl_diag_one_pow (p : ℕ) [Fact p.Prime] (g : GL (Fin 2) ℚ_[p]) :
    ∃ (u : GL (Fin 2) ℤ_[p]) (d : ℕ) (c : ℚ_[p]ˣ),
      g • stdLattice ℤ_[p] ℚ_[p] 2 =
        GeneralLinearGroup.scalar (Fin 2) c •
          (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d) •
            stdLattice ℤ_[p] ℚ_[p] 2 := by
  obtain ⟨m, hm⟩ := exists_p_pow_smul_le_stdLattice (g • stdLattice ℤ_[p] ℚ_[p] 2)
  let c₀ : ℚ_[p]ˣ := (algebraMap_p_isUnit p).unit ^ m
  have hle : (GeneralLinearGroup.scalar (Fin 2) c₀ * g) • stdLattice ℤ_[p] ℚ_[p] 2 ≤
      stdLattice ℤ_[p] ℚ_[p] 2 := by
    rw [mul_smul]
    exact hm
  have hint := smul_stdLattice_le_stdLattice_iff.1 hle
  choose A₀ hA₀ using hint
  let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := Matrix.of A₀
  have hA_coe : A.map (algebraMap ℤ_[p] ℚ_[p]) =
      ((GeneralLinearGroup.scalar (Fin 2) c₀ * g : GL (Fin 2) ℚ_[p]) :
        Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    ext i j
    exact hA₀ i j
  have hAdet : A.det ≠ 0 := by
    intro h0
    have hmap : (A.map (algebraMap ℤ_[p] ℚ_[p])).det = 0 := by
      have hdet_eq : (A.map (algebraMap ℤ_[p] ℚ_[p])).det =
          (algebraMap ℤ_[p] ℚ_[p]) A.det := (RingHom.map_det (algebraMap ℤ_[p] ℚ_[p]) A).symm
      rw [hdet_eq, h0, map_zero]
    rw [hA_coe] at hmap
    exact (GeneralLinearGroup.det_ne_zero (GeneralLinearGroup.scalar (Fin 2) c₀ * g)) hmap
  obtain ⟨L, Q, s, hLdet, hQdet, hdiv, hLAQ⟩ :=
    Matrix.exists_smith_normal_form_of_isDiscreteValuationRing A
  have hs0 : s 0 ≠ 0 := by
    intro h0
    have hdet0 : (L * A * Q).det = 0 := by
      rw [hLAQ, Matrix.det_diagonal, Fin.prod_univ_two, h0, zero_mul]
    rw [Matrix.det_mul, Matrix.det_mul] at hdet0
    rcases mul_eq_zero.1 hdet0 with hLA | hQ0
    · rcases mul_eq_zero.1 hLA with hL0 | hA0
      · exact hLdet.ne_zero hL0
      · exact hAdet hA0
    · exact hQdet.ne_zero hQ0
  have hs1 : s 1 ≠ 0 := by
    intro h1
    have hdet0 : (L * A * Q).det = 0 := by
      rw [hLAQ, Matrix.det_diagonal, Fin.prod_univ_two, h1, mul_zero]
    rw [Matrix.det_mul, Matrix.det_mul] at hdet0
    rcases mul_eq_zero.1 hdet0 with hLA | hQ0
    · rcases mul_eq_zero.1 hLA with hL0 | hA0
      · exact hLdet.ne_zero hL0
      · exact hAdet hA0
    · exact hQdet.ne_zero hQ0
  let Lgl : GL (Fin 2) ℤ_[p] := GeneralLinearGroup.mk'' L hLdet
  let Qgl : GL (Fin 2) ℤ_[p] := GeneralLinearGroup.mk'' Q hQdet
  have hA_eq : A = (Lgl⁻¹ : GL (Fin 2) ℤ_[p]).1 * Matrix.diagonal s *
      (Qgl⁻¹ : GL (Fin 2) ℤ_[p]).1 := by
    have h1 : (Lgl : Matrix (Fin 2) (Fin 2) ℤ_[p]) * A * Qgl = Matrix.diagonal s := hLAQ
    have hL_inv : (Lgl⁻¹ : GL (Fin 2) ℤ_[p]).1 * (Lgl : Matrix (Fin 2) (Fin 2) ℤ_[p]) = 1 :=
      Lgl.inv_mul
    have hQ_inv : (Qgl : Matrix (Fin 2) (Fin 2) ℤ_[p]) * (Qgl⁻¹ : GL (Fin 2) ℤ_[p]).1 = 1 :=
      Qgl.mul_inv
    calc A = ((Lgl⁻¹ : GL (Fin 2) ℤ_[p]).1 * (Lgl : Matrix (Fin 2) (Fin 2) ℤ_[p])) * A *
        ((Qgl : Matrix (Fin 2) (Fin 2) ℤ_[p]) * (Qgl⁻¹ : GL (Fin 2) ℤ_[p]).1) := by
          rw [hL_inv, hQ_inv, Matrix.one_mul, Matrix.mul_one]
      _ = (Lgl⁻¹ : GL (Fin 2) ℤ_[p]).1 * ((Lgl : Matrix (Fin 2) (Fin 2) ℤ_[p]) * A * Qgl) *
        (Qgl⁻¹ : GL (Fin 2) ℤ_[p]).1 := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]
  let a : ℕ := (s 0).valuation
  let b : ℕ := (s 1).valuation
  have hab : a ≤ b := by
    rw [← PadicInt.mem_span_pow_iff_le_valuation (s 1) hs1 a, Ideal.mem_span_singleton]
    have h01 : s 0 ∣ s 1 := hdiv (by decide : (0 : Fin 2) ≤ 1)
    have hp0 : (p : ℤ_[p]) ^ a ∣ s 0 :=
      Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation (s 0) hs0 a).2 le_rfl)
    exact hp0.trans h01
  let d : ℕ := b - a
  let v₀ : ℤ_[p]ˣ := PadicInt.unitCoeff hs0
  let v₁ : ℤ_[p]ˣ := PadicInt.unitCoeff hs1
  have hs0_eq : s 0 = (v₀ : ℤ_[p]) * (p : ℤ_[p]) ^ a := PadicInt.unitCoeff_spec hs0
  have hs1_eq : s 1 = (v₁ : ℤ_[p]) * (p : ℤ_[p]) ^ b := PadicInt.unitCoeff_spec hs1
  let Dunit : GL (Fin 2) ℤ_[p] :=
    GeneralLinearGroup.mk'' (Matrix.diagonal ![v₀.1, v₁.1]) (by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      exact v₀.isUnit.mul v₁.isUnit)
  let u : GL (Fin 2) ℤ_[p] := Lgl⁻¹ * Dunit
  let c : ℚ_[p]ˣ := c₀⁻¹ * (algebraMap_p_isUnit p).unit ^ a
  refine ⟨u, d, c, ?_⟩
  have hmap_Q : GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹ ∈
      MulAction.stabilizer (GL (Fin 2) ℚ_[p]) (stdLattice ℤ_[p] ℚ_[p] 2) :=
    mem_stabilizer_stdLattice_iff_exists_gl.2 ⟨Qgl⁻¹, rfl⟩
  have hQ_stab :
      GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹ • stdLattice ℤ_[p] ℚ_[p] 2 =
        stdLattice ℤ_[p] ℚ_[p] 2 := hmap_Q
  have hdiag_split :
      Matrix.diagonal s =
        Matrix.diagonal ![v₀.1, v₁.1] *
          Matrix.diagonal ![(1 : ℤ_[p]), (p : ℤ_[p]) ^ d] *
          Matrix.diagonal ![(p : ℤ_[p]) ^ a, (p : ℤ_[p]) ^ a] := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext r t
    fin_cases r <;> fin_cases t <;> simp [hs0_eq, hs1_eq, d, ← pow_add,
      Nat.sub_add_cancel hab, mul_assoc]
  have h1 :
      (Matrix.diagonal ![(1 : ℤ_[p]), (p : ℤ_[p]) ^ d]).map (algebraMap ℤ_[p] ℚ_[p]) =
        (diagMatrixGL p 0 d : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    ext r t
    fin_cases r <;> fin_cases t <;>
      simp [diagMatrixGL_apply, PadicInt.algebraMap_apply]
  have h2 :
      (Matrix.diagonal ![(p : ℤ_[p]) ^ a, (p : ℤ_[p]) ^ a]).map
          (algebraMap ℤ_[p] ℚ_[p]) =
        ((GeneralLinearGroup.scalar (Fin 2)
          ((algebraMap_p_isUnit p).unit ^ a) : GL (Fin 2) ℚ_[p]) :
            Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    ext r t
    rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    fin_cases r <;> fin_cases t <;>
      simp [Units.val_pow_eq_pow_val, PadicInt.algebraMap_apply]
  have hu_coe :
      ((GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u : GL (Fin 2) ℚ_[p]) :
        Matrix (Fin 2) (Fin 2) ℚ_[p]) =
        ((Lgl⁻¹ : GL (Fin 2) ℤ_[p]).1).map (algebraMap ℤ_[p] ℚ_[p]) *
          (Matrix.diagonal ![v₀.1, v₁.1]).map (algebraMap ℤ_[p] ℚ_[p]) := by
    have hu_mat : (u : Matrix (Fin 2) (Fin 2) ℤ_[p]) =
        (Lgl⁻¹ : GL (Fin 2) ℤ_[p]).1 * Matrix.diagonal ![v₀.1, v₁.1] := rfl
    change ((u : Matrix (Fin 2) (Fin 2) ℤ_[p])).map (algebraMap ℤ_[p] ℚ_[p]) = _
    rw [hu_mat, Matrix.map_mul]
  have hQ_coe :
      ((GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹ : GL (Fin 2) ℚ_[p]) :
        Matrix (Fin 2) (Fin 2) ℚ_[p]) =
        ((Qgl⁻¹ : GL (Fin 2) ℤ_[p]).1).map (algebraMap ℤ_[p] ℚ_[p]) := rfl
  have hmat :
      (GeneralLinearGroup.scalar (Fin 2) c₀ * g : GL (Fin 2) ℚ_[p]) =
        GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d *
          GeneralLinearGroup.scalar (Fin 2) ((algebraMap_p_isUnit p).unit ^ a) *
          GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹ := by
    apply GeneralLinearGroup.ext
    intro i j
    have hlhs :
        (A.map (algebraMap ℤ_[p] ℚ_[p])) =
          ((GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d *
            GeneralLinearGroup.scalar (Fin 2) ((algebraMap_p_isUnit p).unit ^ a) *
            GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹ : GL (Fin 2) ℚ_[p]) :
              Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
      rw [hA_eq, hdiag_split]
      simp only [Matrix.map_mul, GeneralLinearGroup.coe_mul, ← h1, ← h2, hu_coe, hQ_coe,
        Matrix.mul_assoc]
    rw [← hA_coe]
    exact congrFun (congrFun hlhs i) j
  have hg_eq :
      g = GeneralLinearGroup.scalar (Fin 2) c *
        (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d) *
        GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹ := by
    have hmul : g = GeneralLinearGroup.scalar (Fin 2) c₀⁻¹ *
        (GeneralLinearGroup.scalar (Fin 2) c₀ * g) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [hmul, hmat]
    have hcomm := GeneralLinearGroup.scalar_commute ((algebraMap_p_isUnit p).unit ^ a)
      (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d)
    have hrhs :
        GeneralLinearGroup.scalar (Fin 2) c₀⁻¹ *
          (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d *
            GeneralLinearGroup.scalar (Fin 2) ((algebraMap_p_isUnit p).unit ^ a) *
            GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹) =
          GeneralLinearGroup.scalar (Fin 2) c *
            (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d) *
            GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹ := by
      calc GeneralLinearGroup.scalar (Fin 2) c₀⁻¹ *
            (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d *
              GeneralLinearGroup.scalar (Fin 2) ((algebraMap_p_isUnit p).unit ^ a) *
              GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹)
          = GeneralLinearGroup.scalar (Fin 2) c₀⁻¹ *
              ((GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d *
                GeneralLinearGroup.scalar (Fin 2) ((algebraMap_p_isUnit p).unit ^ a)) *
              GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹) := rfl
        _ = GeneralLinearGroup.scalar (Fin 2) c₀⁻¹ *
              ((GeneralLinearGroup.scalar (Fin 2) ((algebraMap_p_isUnit p).unit ^ a) *
                (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d)) *
              GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹) := by rw [hcomm]
        _ = GeneralLinearGroup.scalar (Fin 2) c *
              (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d) *
              GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) Qgl⁻¹ := by
            dsimp only [c, u]
            rw [map_mul, map_mul]
            simp only [mul_assoc]
    exact hrhs
  rw [hg_eq, mul_smul, mul_smul, hQ_stab]

/-- For every `v : LatticeVertex ℤ_[p] ℚ_[p] 2`, there exist `u : GL (Fin 2) ℤ_[p]` and `d : ℕ`
such that `v = (u * diag(1, p^d)) • stdVertex p`. -/
private lemma exists_gl_diag_vertex (p : ℕ) [Fact p.Prime]
    (v : LatticeVertex ℤ_[p] ℚ_[p] 2) :
    ∃ (u : GL (Fin 2) ℤ_[p]) (d : ℕ),
      v = (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d) •
        stdVertex p := by
  obtain ⟨L, rfl⟩ := LatticeVertex.mk_surjective v
  obtain ⟨g, hg⟩ := exists_smul_stdLattice L
  obtain ⟨u, d, c, hgc⟩ := exists_gl_diag_one_pow p g
  refine ⟨u, d, ?_⟩
  change LatticeVertex.mk L =
    LatticeVertex.mk
      ((GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * diagMatrixGL p 0 d) •
        stdLattice ℤ_[p] ℚ_[p] 2)
  rw [← hg, hgc, LatticeVertex.mk_scalar_smul]

private lemma inv_diagMatrixGL_apply {p : ℕ} [Fact p.Prime] (a b : ℤ) :
    ((diagMatrixGL p a b)⁻¹ : GL (Fin 2) ℚ_[p]).1 =
      Matrix.diagonal ![(p : ℚ_[p]) ^ (-a), (p : ℚ_[p]) ^ (-b)] := rfl

/-- For every `d : ℕ`, `diagMatrixGL p 0 d • stdVertex p` is connected by a walk of length `d`
to `stdVertex p`. -/
private lemma reachable_diagMatrixGL_stdVertex (p : ℕ) [Fact p.Prime] :
    ∀ d : ℕ, (padicTree p).Reachable (stdVertex p) (diagMatrixGL p 0 d • stdVertex p)
  | 0 => by
    have h1 : diagMatrixGL p 0 (0 : ℕ) = 1 := by
      apply GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [diagMatrixGL_apply]
    rw [h1, one_smul]
  | d + 1 => by
    refine (reachable_diagMatrixGL_stdVertex p d).trans ?_
    refine SimpleGraph.Adj.reachable ?_
    rw [padicTree_adj_iff]
    change IsAdjacent (p : ℤ_[p])
      (LatticeVertex.mk (diagMatrixGL p 0 (d : ℕ) • stdLattice ℤ_[p] ℚ_[p] 2))
      (LatticeVertex.mk (diagMatrixGL p 0 (d + 1 : ℕ) • stdLattice ℤ_[p] ℚ_[p] 2))
    have hd_succ :
        diagMatrixGL p 0 (d + 1 : ℕ) = diagMatrixGL p 0 (d : ℕ) * diagMatrixGL p 0 1 := by
      apply GeneralLinearGroup.ext
      intro i j
      rw [GeneralLinearGroup.coe_mul, diagMatrixGL_apply, diagMatrixGL_apply, diagMatrixGL_apply,
        Matrix.diagonal_mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp [zpow_add₀ (by
        exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℚ_[p]) ≠ 0)]
    rw [hd_succ, mul_smul]
    change IsAdjacent (p : ℤ_[p])
      (diagMatrixGL p 0 (d : ℕ) • LatticeVertex.mk (stdLattice ℤ_[p] ℚ_[p] 2))
      (diagMatrixGL p 0 (d : ℕ) •
        LatticeVertex.mk (diagMatrixGL p 0 1 • stdLattice ℤ_[p] ℚ_[p] 2))
    rw [isAdjacent_smul_iff]
    have hne_one : LatticeVertex.mk (stdLattice ℤ_[p] ℚ_[p] 2) ≠
        LatticeVertex.mk (diagMatrixGL p 0 1 • stdLattice ℤ_[p] ℚ_[p] 2) := by
      intro heq
      rcases LatticeVertex.mk_eq_mk_iff.1 heq with ⟨c, hc⟩
      have hst :
          GeneralLinearGroup.scalar (Fin 2) c⁻¹ * diagMatrixGL p 0 1 ∈
            MulAction.stabilizer (GL (Fin 2) ℚ_[p]) (stdLattice ℤ_[p] ℚ_[p] 2) := by
        change (GeneralLinearGroup.scalar (Fin 2) c⁻¹ * diagMatrixGL p 0 1) •
          stdLattice ℤ_[p] ℚ_[p] 2 = stdLattice ℤ_[p] ℚ_[p] 2
        rw [mul_smul, ← hc, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      rw [mem_stabilizer_stdLattice_iff] at hst
      have h00 : ∃ a : ℤ_[p], (algebraMap ℤ_[p] ℚ_[p]) a =
          ((GeneralLinearGroup.scalar (Fin 2) c⁻¹ * diagMatrixGL p 0 1 :
            GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 := hst.1 0 0
      have h00_inv : ∃ a : ℤ_[p], (algebraMap ℤ_[p] ℚ_[p]) a =
          (((GeneralLinearGroup.scalar (Fin 2) c⁻¹ * diagMatrixGL p 0 1)⁻¹ :
            GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 := hst.2 0 0
      have h11_inv : ∃ a : ℤ_[p], (algebraMap ℤ_[p] ℚ_[p]) a =
          (((GeneralLinearGroup.scalar (Fin 2) c⁻¹ * diagMatrixGL p 0 1)⁻¹ :
            GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 := hst.2 1 1
      rcases h00 with ⟨a0, ha0⟩
      rcases h00_inv with ⟨b0, hb0⟩
      have hc0 : (c⁻¹ : ℚ_[p]) = (a0 : ℚ_[p]) := by
        have hmul00 : ((GeneralLinearGroup.scalar (Fin 2) c⁻¹ * diagMatrixGL p 0 1 :
            GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 = (c⁻¹ : ℚ_[p]) := by
          rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
            diagMatrixGL_apply, Matrix.diagonal_mul_diagonal]
          simp
        rw [hmul00, PadicInt.algebraMap_apply] at ha0
        exact ha0.symm
      have hinvmul :
          ((GeneralLinearGroup.scalar (Fin 2) c⁻¹ * diagMatrixGL p 0 1)⁻¹ :
              GL (Fin 2) ℚ_[p]) =
            ((diagMatrixGL p 0 1)⁻¹ * GeneralLinearGroup.scalar (Fin 2) c :
              GL (Fin 2) ℚ_[p]) := by
        rw [_root_.mul_inv_rev, ← map_inv, inv_inv]
      have hc_inv : (c : ℚ_[p]) = (b0 : ℚ_[p]) := by
        rw [hinvmul] at hb0
        have hmul00 : (((diagMatrixGL p 0 1)⁻¹ * GeneralLinearGroup.scalar (Fin 2) c :
            GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 = (c : ℚ_[p]) := by
          rw [GeneralLinearGroup.coe_mul, inv_diagMatrixGL_apply, GeneralLinearGroup.coe_scalar,
            Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]
          simp
        rw [hmul00, PadicInt.algebraMap_apply] at hb0
        exact hb0.symm
      have hc_norm : ‖(c⁻¹ : ℚ_[p])‖ = 1 := by
        apply le_antisymm
        · rw [hc0]; exact PadicInt.norm_le_one a0
        · have hmul1 : ‖(c⁻¹ : ℚ_[p])‖ * ‖(c : ℚ_[p])‖ = 1 := by
            rw [← norm_mul, inv_mul_cancel₀ c.ne_zero, norm_one]
          have hcle : ‖(c : ℚ_[p])‖ ≤ 1 := by rw [hc_inv]; exact PadicInt.norm_le_one b0
          nlinarith [norm_nonneg (c⁻¹ : ℚ_[p]), norm_nonneg (c : ℚ_[p])]
      have h11' : ((diagMatrixGL p 0 1)⁻¹ * GeneralLinearGroup.scalar (Fin 2) c :
          GL (Fin 2) ℚ_[p]) 1 1 = (c : ℚ_[p]) * (p : ℚ_[p])⁻¹ := by
        rw [GeneralLinearGroup.coe_mul, inv_diagMatrixGL_apply, GeneralLinearGroup.coe_scalar,
          Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]
        simp [zpow_neg, mul_comm]
      rw [hinvmul] at h11_inv
      rcases h11_inv with ⟨b1, hb1⟩
      rw [h11', PadicInt.algebraMap_apply] at hb1
      have hnorm_b1 : ‖(c : ℚ_[p]) * (p : ℚ_[p])⁻¹‖ ≤ 1 := by
        rw [← hb1]
        exact PadicInt.norm_le_one b1
      have hnorm_c : ‖(c : ℚ_[p])‖ = 1 := by
        rw [← inv_inv (c : ℚ_[p]), norm_inv, hc_norm, inv_one]
      rw [norm_mul, hnorm_c, one_mul, norm_inv, Padic.norm_p, inv_inv] at hnorm_b1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
      linarith
    refine ⟨hne_one, stdLattice ℤ_[p] ℚ_[p] 2, diagMatrixGL p 0 1 • stdLattice ℤ_[p] ℚ_[p] 2,
      rfl, rfl, ?_, ?_⟩
    · intro v hv
      rw [Submodule.mem_smul_pointwise_iff_exists] at hv
      rcases hv with ⟨u, hu, rfl⟩
      change ((p : ℤ_[p]) • u) ∈ (diagMatrixGL p 0 1 • stdLattice ℤ_[p] ℚ_[p] 2)
      rw [mem_smul_fullRankLattice_iff, mem_stdLattice_iff]
      intro i
      have hinvd : ((diagMatrixGL p 0 1)⁻¹ : GL (Fin 2) ℚ_[p]).1 =
          Matrix.diagonal ![(1 : ℚ_[p]), (p : ℚ_[p])⁻¹] := by
        rw [inv_diagMatrixGL_apply]
        ext r t
        fin_cases r <;> fin_cases t <;> simp [zpow_neg]
      rw [hinvd, Matrix.mulVec_diagonal]
      fin_cases i
      · rcases mem_stdLattice_iff.1 hu 0 with ⟨a, ha⟩
        refine ⟨(p : ℤ_[p]) * a, ?_⟩
        change ((p : ℤ_[p]) * a : ℚ_[p]) =
          ![(1 : ℚ_[p]), (p : ℚ_[p])⁻¹] 0 * ((p : ℚ_[p]) * u 0)
        rw [← PadicInt.algebraMap_apply a, ha]
        simp
      · rcases mem_stdLattice_iff.1 hu 1 with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        simp [Algebra.smul_def, ha, inv_mul_cancel_left₀ hp]
    · rw [FullRankLattice.toSubmodule_le_iff, smul_stdLattice_le_stdLattice_iff]
      intro i j
      fin_cases i <;> fin_cases j
      · exact ⟨1, by simp [diagMatrixGL_apply]⟩
      · exact ⟨0, by simp [diagMatrixGL_apply]⟩
      · exact ⟨0, by simp [diagMatrixGL_apply]⟩
      · exact ⟨(p : ℤ_[p]), by simp [diagMatrixGL_apply]⟩

/-- The Bruhat–Tits $p$-adic tree is connected. -/
theorem padicTree_connected (p : ℕ) [Fact p.Prime] : (padicTree p).Connected := by
  have : Nonempty (LatticeVertex ℤ_[p] ℚ_[p] 2) := ⟨stdVertex p⟩
  refine ⟨fun v₁ v₂ ↦ ?_⟩
  suffices h : ∀ v : LatticeVertex ℤ_[p] ℚ_[p] 2, (padicTree p).Reachable (stdVertex p) v from
    (h v₁).symm.trans (h v₂)
  intro v
  obtain ⟨u, d, rfl⟩ := exists_gl_diag_vertex p v
  let g : GL (Fin 2) ℚ_[p] := GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u
  have hg_stab : g • stdVertex p = stdVertex p := by
    change LatticeVertex.mk (g • stdLattice ℤ_[p] ℚ_[p] 2) = stdVertex p
    have hmem : g ∈ MulAction.stabilizer (GL (Fin 2) ℚ_[p]) (stdLattice ℤ_[p] ℚ_[p] 2) :=
      mem_stabilizer_stdLattice_iff_exists_gl.2 ⟨u, rfl⟩
    rw [MulAction.mem_stabilizer_iff.1 hmem, stdVertex_def]
  obtain ⟨w⟩ := reachable_diagMatrixGL_stdVertex p d
  let φ : padicTree p ≃g padicTree p :=
    { toEquiv := MulAction.toPerm g
      map_rel_iff' := by
        intro x y
        simp only [MulAction.toPerm_apply, padicTree_adj_iff, isAdjacent_smul_iff] }
  have hw' := w.map φ.toHom
  have hφ_def : ∀ x : LatticeVertex ℤ_[p] ℚ_[p] 2, φ.toHom x = g • x := fun _ ↦ rfl
  rw [hφ_def, hφ_def, hg_stab, ← mul_smul] at hw'
  exact ⟨hw'⟩

end PadicHelpers

/-! ### 2. The `ℙ¹(𝔽_p)` neighborhood of `stdVertex p` and `(p + 1)`-regularity -/

private lemma isAdjacent_mk_left_iff {𝒪 K : Type*} [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K]
    {n : ℕ} {π : 𝒪} (hπ : IsUnit (algebraMap 𝒪 K π))
    (L₁ : FullRankLattice 𝒪 K n) (v₂ : LatticeVertex 𝒪 K n) :
    IsAdjacent π (LatticeVertex.mk L₁) v₂ ↔
      LatticeVertex.mk L₁ ≠ v₂ ∧ ∃ L₂ : FullRankLattice 𝒪 K n,
        LatticeVertex.mk L₂ = v₂ ∧
          π • L₁.toSubmodule < L₂.toSubmodule ∧ L₂.toSubmodule < L₁.toSubmodule := by
  constructor
  · intro h
    rcases (isAdjacent_iff_lt hπ).1 h with ⟨hne, L₁', L₂', h₁', h₂', hπL, hL⟩
    rcases LatticeVertex.mk_eq_mk_iff.1 h₁' with ⟨c, hc⟩
    let L₂ : FullRankLattice 𝒪 K n := GeneralLinearGroup.scalar (Fin n) c • L₂'
    have hL₂_mk : LatticeVertex.mk L₂ = v₂ := by
      rw [← h₂']
      exact LatticeVertex.mk_scalar_smul c L₂'
    refine ⟨hne, L₂, hL₂_mk, ?_, ?_⟩
    · rw [← hc]
      have hsub2 :
          L₂.toSubmodule =
            (L₂'.toSubmodule).map
              ((Matrix.mulVecLin ((GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) :
                Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪) := rfl
      rw [smul_toSubmodule_eq, hsub2]
      refine ⟨Submodule.map_mono hπL.le, ?_⟩
      intro hrev
      apply hπL.ne
      apply le_antisymm hπL.le
      intro x hx
      have hx' :
          ((Matrix.mulVecLin ((GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪) x ∈
              (π • L₁'.toSubmodule).map
                ((Matrix.mulVecLin ((GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) :
                  Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪) :=
        hrev (Submodule.mem_map_of_mem hx)
      rw [Submodule.mem_map] at hx'
      rcases hx' with ⟨y, hy, hyx⟩
      have hinj :
          Function.Injective
            ((Matrix.mulVecLin ((GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) :
              Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪) := by
        intro u v huv
        have h1 :
            ((GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) :
              Matrix (Fin n) (Fin n) K) *ᵥ u =
            ((GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) :
              Matrix (Fin n) (Fin n) K) *ᵥ v := huv
        have h2 := congrArg (fun w ↦
          ((GeneralLinearGroup.scalar (Fin n) c⁻¹ : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K) *ᵥ w) h1
        change ((GeneralLinearGroup.scalar (Fin n) c⁻¹ : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K) *ᵥ
            (((GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) :
              Matrix (Fin n) (Fin n) K) *ᵥ u) =
          ((GeneralLinearGroup.scalar (Fin n) c⁻¹ : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K) *ᵥ
            (((GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) :
              Matrix (Fin n) (Fin n) K) *ᵥ v) at h2
        simpa only [Matrix.mulVec_mulVec, ← GeneralLinearGroup.coe_mul, ← map_mul,
          inv_mul_cancel, map_one, GeneralLinearGroup.coe_one, Matrix.one_mulVec] using h2
      rwa [← hinj hyx]
    · rw [← hc, FullRankLattice.toSubmodule_lt_iff, smul_fullRankLattice_lt_iff]
      exact hL
  · rintro ⟨hne, L₂, h₂, hπL, hL⟩
    exact (isAdjacent_iff_lt hπ).2 ⟨hne, L₁, L₂, rfl, h₂, hπL, hL⟩

private def vecToZMod (p : ℕ) [Fact p.Prime] (v : Fin 2 → ℤ_[p]) : Fin 2 → ZMod p :=
  fun i ↦ PadicInt.toZMod (v i)

private lemma vecToZMod_eq_zero_iff {p : ℕ} [Fact p.Prime] (v : Fin 2 → ℤ_[p]) :
    vecToZMod p v = 0 ↔ ∀ i, (p : ℤ_[p]) ∣ v i := by
  simp only [vecToZMod, funext_iff, Pi.zero_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd]

private lemma mem_stdLattice_lift {p : ℕ} [Fact p.Prime] {w : Fin 2 → ℚ_[p]}
    (hw : w ∈ stdLattice ℤ_[p] ℚ_[p] 2) :
    ∃ v : Fin 2 → ℤ_[p], ∀ i, (v i : ℚ_[p]) = w i := by
  choose v hv using hw
  exact ⟨v, hv⟩

private def projLineMat {p : ℕ} [Fact p.Prime] (ℓ : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  Matrix.of fun i j ↦
    if j = 0 then (((ℓ.rep i).val : ℤ_[p]) : ℚ_[p])
    else if ℓ.rep 0 ≠ 0 then (if i = 1 then (p : ℚ_[p]) else 0)
    else (if i = 0 then (p : ℚ_[p]) else 0)

private lemma projLineMat_det_ne_zero {p : ℕ} [Fact p.Prime]
    (ℓ : ℙ (ZMod p) (Fin 2 → ZMod p)) : (projLineMat ℓ).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  by_cases h0 : ℓ.rep 0 ≠ 0
  · have ha0_ne : PadicInt.toZMod ((ℓ.rep 0).val : ℤ_[p]) ≠ 0 := by simpa using h0
    have ha0_u : ((ℓ.rep 0).val : ℤ_[p]) ≠ 0 := fun hz ↦ ha0_ne (by simp [hz])
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hgm0 : projLineMat ℓ 0 1 = 0 := by simp [projLineMat, h0]
    have hgm1 : projLineMat ℓ 1 1 = (p : ℚ_[p]) := by simp [projLineMat, h0]
    rw [hgm0, hgm1, zero_mul, sub_zero]
    change (((ℓ.rep 0).val : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ≠ 0
    exact mul_ne_zero (PadicInt.coe_ne_zero.mpr ha0_u) hp
  · have h1 : ℓ.rep 1 ≠ 0 := by
      intro h1'
      apply ℓ.rep_ne_zero
      ext i; fin_cases i
      · exact not_ne_iff.mp h0
      · exact h1'
    have ha1_ne : PadicInt.toZMod ((ℓ.rep 1).val : ℤ_[p]) ≠ 0 := by simpa using h1
    have ha1_u : ((ℓ.rep 1).val : ℤ_[p]) ≠ 0 := fun hz ↦ ha1_ne (by simp [hz])
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hgm0 : projLineMat ℓ 0 1 = (p : ℚ_[p]) := by simp [projLineMat, h0]
    have hgm1 : projLineMat ℓ 1 1 = 0 := by simp [projLineMat, h0]
    rw [hgm0, hgm1, mul_zero, zero_sub, neg_ne_zero]
    change (p : ℚ_[p]) * (((ℓ.rep 1).val : ℤ_[p]) : ℚ_[p]) ≠ 0
    exact mul_ne_zero hp (PadicInt.coe_ne_zero.mpr ha1_u)

private def projLineToLattice {p : ℕ} [Fact p.Prime]
    (ℓ : ℙ (ZMod p) (Fin 2 → ZMod p)) : FullRankLattice ℤ_[p] ℚ_[p] 2 :=
  GeneralLinearGroup.mkOfDetNeZero (projLineMat ℓ) (projLineMat_det_ne_zero ℓ) •
    stdLattice ℤ_[p] ℚ_[p] 2

private lemma mem_projLineToLattice_iff {p : ℕ} [Fact p.Prime]
    (ℓ : ℙ (ZMod p) (Fin 2 → ZMod p)) (v : Fin 2 → ℚ_[p]) :
    v ∈ projLineToLattice ℓ ↔
      ∃ w : Fin 2 → ℤ_[p], (∀ i, (w i : ℚ_[p]) = v i) ∧
        vecToZMod p w ∈ ℓ.submodule := by
  classical
  let r : Fin 2 → ZMod p := ℓ.rep
  have hr : r ≠ 0 := ℓ.rep_ne_zero
  let a0 : ℤ_[p] := ((r 0).val : ℤ_[p])
  let a1 : ℤ_[p] := ((r 1).val : ℤ_[p])
  have ha0_mod : PadicInt.toZMod a0 = r 0 := by simp [a0]
  have ha1_mod : PadicInt.toZMod a1 = r 1 := by simp [a1]
  have hsub_eq : ℓ.submodule = Submodule.span (ZMod p) {r} := ℓ.submodule_eq
  rw [hsub_eq]
  have hlat :
      (projLineToLattice ℓ).toSubmodule =
        (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule.map
          ((Matrix.mulVecLin (projLineMat ℓ)).restrictScalars ℤ_[p]) := by
    simp [projLineToLattice, toSubmodule_smul_fullRankLattice]
  by_cases h0 : r 0 ≠ 0
  · have ha0_u : IsUnit a0 := by
      rw [← not_not (a := IsUnit a0), PadicInt.not_isUnit_iff_dvd]
      intro hdvd
      apply h0
      rw [← ha0_mod, ← RingHom.mem_ker, PadicInt.ker_toZMod,
        IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd]
      exact hdvd
    constructor
    · intro hv
      change v ∈ (projLineToLattice ℓ).toSubmodule at hv
      rw [hlat, Submodule.mem_map] at hv
      rcases hv with ⟨u, hu, rfl⟩
      rcases mem_stdLattice_lift hu with ⟨c, hc⟩
      let w : Fin 2 → ℤ_[p] := ![c 0 * a0, c 0 * a1 + c 1 * (p : ℤ_[p])]
      refine ⟨w, fun i ↦ ?_, Submodule.mem_span_singleton.2 ⟨PadicInt.toZMod (c 0), ?_⟩⟩
      · change (w i : ℚ_[p]) = (projLineMat ℓ *ᵥ u) i
        rw [Matrix.mulVec_eq_sum]
        fin_cases i
        · simp [w, a0, r, projLineMat, h0, hc 0, mul_comm]
        · simp [w, a1, r, projLineMat, h0, hc 0, hc 1, mul_comm]
      · ext i
        fin_cases i
        · simp [vecToZMod, w, ha0_mod]
        · have hp0 : (PadicInt.toZMod (p : ℤ_[p]) : ZMod p) = 0 := by simp
          simp [vecToZMod, w, ha1_mod, hp0]
    · rintro ⟨w, hw, hw_mem⟩
      rcases Submodule.mem_span_singleton.1 hw_mem with ⟨t, ht⟩
      change v ∈ (projLineToLattice ℓ).toSubmodule
      rw [hlat, Submodule.mem_map]
      have ht0 : t • r 0 = PadicInt.toZMod (w 0) := congrFun ht 0
      have ht1 : t • r 1 = PadicInt.toZMod (w 1) := congrFun ht 1
      obtain ⟨a0u, ha0u⟩ := ha0_u
      let c0 : ℤ_[p] := w 0 * (a0u⁻¹ : ℤ_[p]ˣ)
      have hc0_eq : c0 * a0 = w 0 := by
        rw [← ha0u]; simp [c0, mul_assoc]
      have hc0_mod : PadicInt.toZMod c0 = t := by
        have hmul : PadicInt.toZMod c0 * r 0 = t * r 0 := by
          calc PadicInt.toZMod c0 * r 0
              = PadicInt.toZMod c0 * PadicInt.toZMod a0 := by rw [ha0_mod]
            _ = PadicInt.toZMod (c0 * a0) := (map_mul _ _ _).symm
            _ = PadicInt.toZMod (w 0) := by rw [hc0_eq]
            _ = t * r 0 := by rw [← ht0, smul_eq_mul]
        exact mul_right_cancel₀ h0 hmul
      have hdvd : (p : ℤ_[p]) ∣ w 1 - c0 * a1 := by
        rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.mem_nonunits,
          ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
        simp [hc0_mod, ha1_mod, ← ht1]
      rcases hdvd with ⟨c1, hc1⟩
      have hw1_eq : c0 * a1 + c1 * (p : ℤ_[p]) = w 1 := by
        rw [mul_comm c1 (p : ℤ_[p]), ← hc1]
        ring
      refine ⟨![(c0 : ℚ_[p]), (c1 : ℚ_[p])], ?_, ?_⟩
      · intro i; fin_cases i <;> [exact ⟨c0, rfl⟩; exact ⟨c1, rfl⟩]
      · ext i
        change (projLineMat ℓ *ᵥ ![(c0 : ℚ_[p]), (c1 : ℚ_[p])]) i = v i
        rw [Matrix.mulVec_eq_sum]
        fin_cases i
        · simp [projLineMat, r, h0, ← hw 0, ← hc0_eq, a0]
        · simp [projLineMat, r, h0, ← hw 1, ← hw1_eq, a1]
  · have h1 : r 1 ≠ 0 := by
      intro h1'
      apply hr
      ext i; fin_cases i
      · exact not_ne_iff.mp h0
      · exact h1'
    have ha1_u : IsUnit a1 := by
      rw [← not_not (a := IsUnit a1), PadicInt.not_isUnit_iff_dvd]
      intro hdvd
      apply h1
      rw [← ha1_mod, ← RingHom.mem_ker, PadicInt.ker_toZMod,
        IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd]
      exact hdvd
    constructor
    · intro hv
      change v ∈ (projLineToLattice ℓ).toSubmodule at hv
      rw [hlat, Submodule.mem_map] at hv
      rcases hv with ⟨u, hu, rfl⟩
      rcases mem_stdLattice_lift hu with ⟨c, hc⟩
      let w : Fin 2 → ℤ_[p] := ![c 0 * a0 + c 1 * (p : ℤ_[p]), c 0 * a1]
      refine ⟨w, fun i ↦ ?_, Submodule.mem_span_singleton.2 ⟨PadicInt.toZMod (c 0), ?_⟩⟩
      · change (w i : ℚ_[p]) = (projLineMat ℓ *ᵥ u) i
        rw [Matrix.mulVec_eq_sum]
        fin_cases i
        · simp [w, a0, r, projLineMat, h0, hc 0, hc 1, mul_comm]
        · simp [w, a1, r, projLineMat, h0, hc 0, mul_comm]
      · ext i
        fin_cases i
        · have hp0 : (PadicInt.toZMod (p : ℤ_[p]) : ZMod p) = 0 := by simp
          simp [vecToZMod, w, ha0_mod, hp0]
        · simp [vecToZMod, w, ha1_mod]
    · rintro ⟨w, hw, hw_mem⟩
      rcases Submodule.mem_span_singleton.1 hw_mem with ⟨t, ht⟩
      change v ∈ (projLineToLattice ℓ).toSubmodule
      rw [hlat, Submodule.mem_map]
      have ht0 : t • r 0 = PadicInt.toZMod (w 0) := congrFun ht 0
      have ht1 : t • r 1 = PadicInt.toZMod (w 1) := congrFun ht 1
      obtain ⟨a1u, ha1u⟩ := ha1_u
      let c0 : ℤ_[p] := w 1 * (a1u⁻¹ : ℤ_[p]ˣ)
      have hc0_eq : c0 * a1 = w 1 := by
        rw [← ha1u]; simp [c0, mul_assoc]
      have hc0_mod : PadicInt.toZMod c0 = t := by
        have hmul : PadicInt.toZMod c0 * r 1 = t * r 1 := by
          calc PadicInt.toZMod c0 * r 1
              = PadicInt.toZMod c0 * PadicInt.toZMod a1 := by rw [ha1_mod]
            _ = PadicInt.toZMod (c0 * a1) := (map_mul _ _ _).symm
            _ = PadicInt.toZMod (w 1) := by rw [hc0_eq]
            _ = t * r 1 := by rw [← ht1, smul_eq_mul]
        exact mul_right_cancel₀ h1 hmul
      have hdvd : (p : ℤ_[p]) ∣ w 0 - c0 * a0 := by
        rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.mem_nonunits,
          ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
        simp [hc0_mod, ha0_mod, ← ht0]
      rcases hdvd with ⟨c1, hc1⟩
      have hw0_eq : c0 * a0 + c1 * (p : ℤ_[p]) = w 0 := by
        rw [mul_comm c1 (p : ℤ_[p]), ← hc1]
        ring
      refine ⟨![(c0 : ℚ_[p]), (c1 : ℚ_[p])], ?_, ?_⟩
      · intro i; fin_cases i <;> [exact ⟨c0, rfl⟩; exact ⟨c1, rfl⟩]
      · ext i
        change (projLineMat ℓ *ᵥ ![(c0 : ℚ_[p]), (c1 : ℚ_[p])]) i = v i
        rw [Matrix.mulVec_eq_sum]
        fin_cases i
        · simp [projLineMat, r, h0, ← hw 0, ← hw0_eq, a0]
        · simp [projLineMat, r, h0, ← hw 1, ← hc0_eq, a1]

private lemma projLineToLattice_lt_std {p : ℕ} [Fact p.Prime]
    (ℓ : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    (p : ℤ_[p]) • (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule < (projLineToLattice ℓ).toSubmodule ∧
      (projLineToLattice ℓ).toSubmodule < (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := by
  have hle₁ : (p : ℤ_[p]) • (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule ≤
      (projLineToLattice ℓ).toSubmodule := by
    intro v hv
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv
    rcases hv with ⟨u, hu, rfl⟩
    rcases mem_stdLattice_lift hu with ⟨w, hw⟩
    rw [FullRankLattice.mem_toSubmodule_iff, mem_projLineToLattice_iff]
    refine ⟨(p : ℤ_[p]) • w, fun i ↦ ?_, ?_⟩
    · simp [Algebra.smul_def, hw i]
    · have hzero : vecToZMod p ((p : ℤ_[p]) • w) = 0 := by
        ext i; simp [vecToZMod]
      rw [hzero]
      exact Submodule.zero_mem _
  have hle₂ : (projLineToLattice ℓ).toSubmodule ≤ (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := by
    intro v hv
    rw [FullRankLattice.mem_toSubmodule_iff, mem_projLineToLattice_iff] at hv
    rcases hv with ⟨w, hw, _⟩
    exact fun i ↦ ⟨w i, hw i⟩
  refine ⟨lt_of_le_of_ne hle₁ ?_, lt_of_le_of_ne hle₂ ?_⟩
  · intro heq
    let r := ℓ.rep
    have hr : r ≠ 0 := ℓ.rep_ne_zero
    let w : Fin 2 → ℤ_[p] := fun i ↦ ((r i).val : ℤ_[p])
    have hw_mod : vecToZMod p w = r := by
      ext i; simp [vecToZMod, w]
    have hw_in : (fun i ↦ (w i : ℚ_[p])) ∈ (projLineToLattice ℓ).toSubmodule := by
      rw [FullRankLattice.mem_toSubmodule_iff, mem_projLineToLattice_iff]
      refine ⟨w, fun _ ↦ rfl, ?_⟩
      rw [hw_mod, ℓ.submodule_eq]
      exact Submodule.subset_span (Set.mem_singleton r)
    rw [← heq, Submodule.mem_smul_pointwise_iff_exists] at hw_in
    rcases hw_in with ⟨u, hu, huw⟩
    rcases mem_stdLattice_lift hu with ⟨c, hc⟩
    apply hr
    rw [← hw_mod, vecToZMod_eq_zero_iff]
    intro i
    refine ⟨c i, ?_⟩
    apply PadicInt.coe_inj.1
    have hci := congrFun huw i
    simpa [Algebra.smul_def, PadicInt.algebraMap_apply, hc i] using hci.symm
  · intro heq
    have hex : ∃ y : Fin 2 → ZMod p, y ∉ ℓ.submodule := by
      by_contra hall
      push Not at hall
      have htop : ℓ.submodule = ⊤ := eq_top_iff.2 fun y _ ↦ hall y
      have hrank := Projectivization.finrank_submodule ℓ
      rw [htop, finrank_top, Module.finrank_fin_fun] at hrank
      omega
    rcases hex with ⟨y, hy⟩
    let w : Fin 2 → ℤ_[p] := fun i ↦ ((y i).val : ℤ_[p])
    have hw_mod : vecToZMod p w = y := by
      ext i; simp [vecToZMod, w]
    have hw_in : (fun i ↦ (w i : ℚ_[p])) ∈ (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule :=
      fun i ↦ ⟨w i, rfl⟩
    rw [← heq, FullRankLattice.mem_toSubmodule_iff, mem_projLineToLattice_iff] at hw_in
    rcases hw_in with ⟨w', hw', hmem⟩
    have hww : w' = w := funext fun i ↦ PadicInt.coe_inj.1 (hw' i)
    rw [hww, hw_mod] at hmem
    exact hy hmem

private lemma isAdjacent_stdVertex_projLineToLattice {p : ℕ} [Fact p.Prime]
    (ℓ : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    (padicTree p).Adj (stdVertex p) (LatticeVertex.mk (projLineToLattice ℓ)) := by
  rw [padicTree_adj_iff, stdVertex_def]
  refine (isAdjacent_iff_lt (algebraMap_p_isUnit p)).2 ⟨?_, stdLattice ℤ_[p] ℚ_[p] 2,
    projLineToLattice ℓ, rfl, rfl, ?_, ?_⟩
  · intro heq
    rcases LatticeVertex.mk_eq_mk_iff.1 heq with ⟨c, hc⟩
    have hc_le : (GeneralLinearGroup.scalar (Fin 2) c • stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule <
        (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := by
      rw [hc]
      exact (projLineToLattice_lt_std ℓ).2
    have hmem_c : ∀ i j,
        ((GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) ℚ_[p]) :
          Matrix (Fin 2) (Fin 2) ℚ_[p]) i j ∈ Set.range (algebraMap ℤ_[p] ℚ_[p]) :=
      smul_stdLattice_le_stdLattice_iff.1 hc_le.le
    rcases hmem_c 0 0 with ⟨c₀, hc₀⟩
    have hc_eq : (c : ℚ_[p]) = (c₀ : ℚ_[p]) := by
      simpa [GeneralLinearGroup.coe_scalar, PadicInt.algebraMap_apply] using hc₀.symm
    have hc₀_nonunit : ¬ IsUnit c₀ := by
      intro hu
      apply hc_le.ne
      apply le_antisymm hc_le.le
      obtain ⟨u, hu'⟩ := hu
      have hcu : (GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) ℚ_[p]) =
          GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p])
            (GeneralLinearGroup.scalar (Fin 2) u) := by
        apply GeneralLinearGroup.ext
        intro i j
        have hu_coe : (u : ℚ_[p]) = (c : ℚ_[p]) := by
          rw [← PadicInt.algebraMap_apply, hu', PadicInt.algebraMap_apply, ← hc_eq]
        fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.coe_scalar, hu_coe]
      have hstab : GeneralLinearGroup.scalar (Fin 2) c ∈
          MulAction.stabilizer (GL (Fin 2) ℚ_[p]) (stdLattice ℤ_[p] ℚ_[p] 2) :=
        mem_stabilizer_stdLattice_iff_exists_gl.2 ⟨GeneralLinearGroup.scalar (Fin 2) u, hcu.symm⟩
      exact (MulAction.mem_stabilizer_iff.1 hstab).ge
    have hp_dvd : (p : ℤ_[p]) ∣ c₀ := PadicInt.not_isUnit_iff_dvd.1 hc₀_nonunit
    rcases hp_dvd with ⟨d, hd⟩
    have hc_le_p : (projLineToLattice ℓ).toSubmodule ≤
        (p : ℤ_[p]) • (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := by
      rw [← hc]
      intro v hv
      rw [FullRankLattice.mem_toSubmodule_iff, mem_scalar_smul_fullRankLattice_iff] at hv
      have hcinv : (c : ℚ_[p]) • ((↑c⁻¹ : ℚ_[p]) • v) = v := by
        rw [smul_smul, Units.mul_inv, one_smul]
      rw [← hcinv, hc_eq, ← PadicInt.algebraMap_apply, hd, map_mul, PadicInt.algebraMap_apply]
      rw [Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨(d : ℚ_[p]) • ((↑c⁻¹ : ℚ_[p]) • v), ?_, ?_⟩
      · exact (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule.smul_mem d hv
      · ext i; simp [Algebra.smul_def, PadicInt.algebraMap_apply, mul_assoc]
    exact ((projLineToLattice_lt_std ℓ).1.trans_le hc_le_p).false
  · exact (projLineToLattice_lt_std ℓ).1
  · exact (projLineToLattice_lt_std ℓ).2

private lemma existsUnique_projLine_of_adj_stdVertex {p : ℕ} [Fact p.Prime]
    {v : LatticeVertex ℤ_[p] ℚ_[p] 2} (hv : (padicTree p).Adj (stdVertex p) v) :
    ∃! ℓ : ℙ (ZMod p) (Fin 2 → ZMod p), LatticeVertex.mk (projLineToLattice ℓ) = v := by
  rw [padicTree_adj_iff, stdVertex_def, isAdjacent_mk_left_iff (algebraMap_p_isUnit p)] at hv
  rcases hv with ⟨hne, L, hL_mk, hπL, hL⟩
  have hne_exists : ∃ w₀ : Fin 2 → ℤ_[p],
      (fun i ↦ (w₀ i : ℚ_[p])) ∈ L ∧ vecToZMod p w₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hπL.ne
    apply le_antisymm hπL.le
    intro u hu
    have hu_std : u ∈ stdLattice ℤ_[p] ℚ_[p] 2 := hL.le hu
    rcases mem_stdLattice_lift hu_std with ⟨w, hw⟩
    have hw_in : (fun i ↦ (w i : ℚ_[p])) ∈ L := by
      have huw : (fun i ↦ (w i : ℚ_[p])) = u := funext hw
      rw [huw]
      exact hu
    have hdiv : ∀ i, (p : ℤ_[p]) ∣ w i := (vecToZMod_eq_zero_iff w).1 (hnone w hw_in)
    choose c hc using hdiv
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun i ↦ (c i : ℚ_[p]), fun i ↦ ⟨c i, rfl⟩, ?_⟩
    ext i
    simp [Algebra.smul_def, ← hw i, hc i]
  rcases hne_exists with ⟨w₀, hw₀_mem, hw₀_ne⟩
  let ℓ : ℙ (ZMod p) (Fin 2 → ZMod p) := Projectivization.mk (ZMod p) (vecToZMod p w₀) hw₀_ne
  have hL_eq : L = projLineToLattice ℓ := by
    apply FullRankLattice.toSubmodule_injective
    apply le_antisymm
    · intro u hu
      have hu_std : u ∈ stdLattice ℤ_[p] ℚ_[p] 2 := hL.le hu
      rcases mem_stdLattice_lift hu_std with ⟨w, hw⟩
      rw [FullRankLattice.mem_toSubmodule_iff, mem_projLineToLattice_iff]
      refine ⟨w, hw, ?_⟩
      by_contra hnot
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hnot
      have hspan : Submodule.span (ZMod p) {vecToZMod p w₀, vecToZMod p w} = ⊤ := by
        have hli : LinearIndependent (ZMod p) ![vecToZMod p w₀, vecToZMod p w] := by
          rw [LinearIndependent.pair_iff' hw₀_ne]
          intro c hc
          apply hnot
          exact ⟨c, hc⟩
        have htop_le : Module.finrank (ZMod p)
            (Submodule.span (ZMod p) (Set.range ![vecToZMod p w₀, vecToZMod p w])) = 2 := by
          rw [finrank_span_eq_card hli, Fintype.card_fin]
        have hrange : Set.range ![vecToZMod p w₀, vecToZMod p w] =
            {vecToZMod p w₀, vecToZMod p w} := by
          ext x
          simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        rw [← hrange]
        exact Submodule.eq_top_of_finrank_eq
          (htop_le.trans (Module.finrank_fin_fun (ZMod p)).symm)
      apply hL.ne
      apply le_antisymm hL.le
      intro z hz
      rcases mem_stdLattice_lift hz with ⟨vz, hvz⟩
      have hmem_top :
          vecToZMod p vz ∈ Submodule.span (ZMod p) {vecToZMod p w₀, vecToZMod p w} := by
        rw [hspan]; trivial
      rw [Submodule.mem_span_pair] at hmem_top
      rcases hmem_top with ⟨t₀, t₁, hcomb⟩
      let s₀ : ℤ_[p] := (t₀.val : ℤ_[p])
      let s₁ : ℤ_[p] := (t₁.val : ℤ_[p])
      have hs₀ : PadicInt.toZMod s₀ = t₀ := by simp [s₀]
      have hs₁ : PadicInt.toZMod s₁ = t₁ := by simp [s₁]
      have hdiff_mod : vecToZMod p (vz - (s₀ • w₀ + s₁ • w)) = 0 := by
        ext i
        have hi := congrFun hcomb i
        simp only [vecToZMod, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub,
          map_add, map_mul, hs₀, hs₁] at hi ⊢
        rw [hi, sub_self]
        rfl
      have hdiv : ∀ i, (p : ℤ_[p]) ∣ (vz - (s₀ • w₀ + s₁ • w)) i :=
        (vecToZMod_eq_zero_iff _).1 hdiff_mod
      choose r hr using hdiv
      have hz_diff : z - (s₀ • (fun i ↦ (w₀ i : ℚ_[p])) + s₁ • (fun i ↦ (w i : ℚ_[p]))) ∈
          (p : ℤ_[p]) • (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := by
        rw [Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨fun i ↦ (r i : ℚ_[p]), fun i ↦ ⟨r i, rfl⟩, ?_⟩
        ext i
        have hri : (p : ℚ_[p]) * (r i : ℚ_[p]) =
            ((vz i : ℚ_[p]) - ((s₀ : ℚ_[p]) * (w₀ i : ℚ_[p]) +
              (s₁ : ℚ_[p]) * (w i : ℚ_[p]))) := by
          have := congrArg (algebraMap ℤ_[p] ℚ_[p]) (hr i)
          simpa [PadicInt.algebraMap_apply, Algebra.smul_def, mul_comm] using this.symm
        simpa [Algebra.smul_def, PadicInt.algebraMap_apply, ← hvz i] using hri
      have hw_mem : (fun i ↦ (w i : ℚ_[p])) ∈ L.toSubmodule := by
        convert hu using 1; ext i; exact hw i
      have hlin_mem : s₀ • (fun i ↦ (w₀ i : ℚ_[p])) + s₁ • (fun i ↦ (w i : ℚ_[p])) ∈
          L.toSubmodule :=
        L.toSubmodule.add_mem (L.toSubmodule.smul_mem s₀ hw₀_mem) (L.toSubmodule.smul_mem s₁ hw_mem)
      have hsum := L.toSubmodule.add_mem (hπL.le hz_diff) hlin_mem
      simpa using hsum
    · intro u hu
      rw [FullRankLattice.mem_toSubmodule_iff, mem_projLineToLattice_iff] at hu
      rcases hu with ⟨w, hw, hw_mem⟩
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hw_mem
      rcases hw_mem with ⟨t, ht⟩
      let s : ℤ_[p] := (t.val : ℤ_[p])
      have hs : PadicInt.toZMod s = t := by simp [s]
      have hdiff_mod : vecToZMod p (w - s • w₀) = 0 := by
        ext i
        have hi := congrFun ht i
        simp only [vecToZMod, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hs]
          at hi ⊢
        rw [hi, sub_self]
        rfl
      choose r hr using (vecToZMod_eq_zero_iff _).1 hdiff_mod
      have hu_diff : u - s • (fun i ↦ (w₀ i : ℚ_[p])) ∈
          (p : ℤ_[p]) • (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := by
        rw [Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨fun i ↦ (r i : ℚ_[p]), fun i ↦ ⟨r i, rfl⟩, ?_⟩
        ext i
        have hri : (p : ℚ_[p]) * (r i : ℚ_[p]) =
            (w i : ℚ_[p]) - (s : ℚ_[p]) * (w₀ i : ℚ_[p]) := by
          have := congrArg (algebraMap ℤ_[p] ℚ_[p]) (hr i)
          simpa [PadicInt.algebraMap_apply, Algebra.smul_def, mul_comm] using this.symm
        simpa [Algebra.smul_def, PadicInt.algebraMap_apply, ← hw i] using hri
      have hsum := L.toSubmodule.add_mem (hπL.le hu_diff) (L.toSubmodule.smul_mem s hw₀_mem)
      simpa using hsum
  refine ⟨ℓ, ?_, fun ℓ' hℓ' ↦ ?_⟩
  · dsimp only
    rw [← hL_eq, hL_mk]
  change LatticeVertex.mk (projLineToLattice ℓ') = v at hℓ'
  rw [← hL_mk] at hℓ'
  rw [hL_eq] at hℓ'
  rcases LatticeVertex.mk_eq_mk_iff.1 hℓ' with ⟨c, hc⟩
  have hnorm_c : ‖(c : ℚ_[p])‖ = 1 := by
    by_contra hne1
    have hlt_or_gt : ‖(c : ℚ_[p])‖ < 1 ∨ 1 < ‖(c : ℚ_[p])‖ := lt_or_gt_of_ne hne1
    rcases hlt_or_gt with hlt | hgt
    · let c₀ : ℤ_[p] := ⟨(c : ℚ_[p]), hlt.le⟩
      have hp_dvd : (p : ℤ_[p]) ∣ c₀ := (PadicInt.norm_lt_one_iff_dvd c₀).1 hlt
      rcases hp_dvd with ⟨d, hd⟩
      have hsub_p : (projLineToLattice ℓ).toSubmodule ≤
          (p : ℤ_[p]) • (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := by
        rw [← hc]
        intro x hx
        rw [FullRankLattice.mem_toSubmodule_iff, mem_scalar_smul_fullRankLattice_iff] at hx
        have hx' : ((↑c⁻¹ : ℚ_[p]) • x) ∈ (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule :=
          (projLineToLattice_lt_std ℓ').2.le hx
        have hcx : (c : ℚ_[p]) • ((↑c⁻¹ : ℚ_[p]) • x) = x := by
          rw [smul_smul, Units.mul_inv, one_smul]
        have hc_eq_c0 : (c : ℚ_[p]) = (c₀ : ℚ_[p]) := rfl
        rw [← hcx, hc_eq_c0, ← PadicInt.algebraMap_apply, hd, map_mul, PadicInt.algebraMap_apply,
          Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨(d : ℚ_[p]) • ((↑c⁻¹ : ℚ_[p]) • x),
          (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule.smul_mem d hx', ?_⟩
        ext i; simp [Algebra.smul_def, PadicInt.algebraMap_apply, mul_assoc]
      exact ((projLineToLattice_lt_std ℓ).1.trans_le hsub_p).false
    · have hlt_inv : ‖(↑c⁻¹ : ℚ_[p])‖ < 1 := by
        rw [Units.val_inv_eq_inv_val, norm_inv]
        exact inv_lt_one_of_one_lt₀ hgt
      let c₀ : ℤ_[p] := ⟨(↑c⁻¹ : ℚ_[p]), hlt_inv.le⟩
      have hp_dvd : (p : ℤ_[p]) ∣ c₀ := (PadicInt.norm_lt_one_iff_dvd c₀).1 hlt_inv
      rcases hp_dvd with ⟨d, hd⟩
      have hsub_p : (projLineToLattice ℓ').toSubmodule ≤
          (p : ℤ_[p]) • (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := by
        have hc_inv : GeneralLinearGroup.scalar (Fin 2) c⁻¹ • projLineToLattice ℓ =
            projLineToLattice ℓ' := by
          rw [← hc, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
        rw [← hc_inv]
        intro x hx
        rw [FullRankLattice.mem_toSubmodule_iff, mem_scalar_smul_fullRankLattice_iff, inv_inv] at hx
        have hx' : (c : ℚ_[p]) • x ∈ (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule :=
          (projLineToLattice_lt_std ℓ).2.le hx
        have hcx : (↑c⁻¹ : ℚ_[p]) • ((c : ℚ_[p]) • x) = x := by
          rw [smul_smul, Units.inv_mul, one_smul]
        rw [← hcx, show (↑c⁻¹ : ℚ_[p]) = (c₀ : ℚ_[p]) from rfl, ← PadicInt.algebraMap_apply, hd,
          map_mul, PadicInt.algebraMap_apply, Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨(d : ℚ_[p]) • ((c : ℚ_[p]) • x),
          (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule.smul_mem d hx', ?_⟩
        ext i; simp [Algebra.smul_def, PadicInt.algebraMap_apply, mul_assoc]
      exact ((projLineToLattice_lt_std ℓ').1.trans_le hsub_p).false
  have hlat_eq : projLineToLattice ℓ' = projLineToLattice ℓ := by
    let cu : ℤ_[p]ˣ := PadicInt.mkUnits hnorm_c
    have hc_stab : GeneralLinearGroup.scalar (Fin 2) c ∈
        MulAction.stabilizer (GL (Fin 2) ℚ_[p]) (projLineToLattice ℓ') := by
      rw [MulAction.mem_stabilizer_iff]
      apply FullRankLattice.ext
      intro x
      rw [mem_scalar_smul_fullRankLattice_iff, mem_projLineToLattice_iff, mem_projLineToLattice_iff]
      have hcu : (cu : ℚ_[p]) = (c : ℚ_[p]) := rfl
      have hcu_inv : ((cu⁻¹ : ℤ_[p]ˣ) : ℚ_[p]) = (↑c⁻¹ : ℚ_[p]) := by
        have hmul : ((cu⁻¹ : ℤ_[p]ˣ) : ℚ_[p]) * (c : ℚ_[p]) = 1 := by
          rw [← hcu, ← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
        rw [Units.val_inv_eq_inv_val]
        exact eq_inv_of_mul_eq_one_left hmul
      constructor
      · rintro ⟨w, hw, hw_mem⟩
        refine ⟨cu • w, fun i ↦ ?_, ?_⟩
        · change (((cu : ℤ_[p]) * w i : ℤ_[p]) : ℚ_[p]) = x i
          rw [PadicInt.coe_mul, hcu, hw i]
          change (c : ℚ_[p]) * ((↑c⁻¹ : ℚ_[p]) * x i) = x i
          rw [← mul_assoc, Units.mul_inv, one_mul]
        · have hvec : vecToZMod p (cu • w) = PadicInt.toZMod cu.1 • vecToZMod p w := by
            ext i
            change PadicInt.toZMod ((cu : ℤ_[p]) * w i) =
              PadicInt.toZMod cu.1 * PadicInt.toZMod (w i)
            exact map_mul _ _ _
          rw [hvec]
          exact ℓ'.submodule.smul_mem _ hw_mem
      · rintro ⟨w, hw, hw_mem⟩
        refine ⟨cu⁻¹ • w, fun i ↦ ?_, ?_⟩
        · change (((cu⁻¹ : ℤ_[p]ˣ).1 * w i : ℤ_[p]) : ℚ_[p]) = (↑c⁻¹ : ℚ_[p]) * x i
          rw [PadicInt.coe_mul, hcu_inv, hw i]
        · have hvec : vecToZMod p (cu⁻¹ • w) =
              PadicInt.toZMod ((cu⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • vecToZMod p w := by
            ext i
            change PadicInt.toZMod (((cu⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w i) =
              PadicInt.toZMod ((cu⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * PadicInt.toZMod (w i)
            exact map_mul _ _ _
          rw [hvec]
          exact ℓ'.submodule.smul_mem _ hw_mem
    rw [← hc, MulAction.mem_stabilizer_iff.1 hc_stab]
  apply Projectivization.submodule_injective
  apply le_antisymm
  · rw [ℓ'.submodule_eq, Submodule.span_singleton_le_iff_mem]
    let w' : Fin 2 → ℤ_[p] := fun i ↦ ((ℓ'.rep i).val : ℤ_[p])
    have hw'_mod : vecToZMod p w' = ℓ'.rep := by
      ext i; simp [vecToZMod, w']
    have hw'_in : (fun i ↦ (w' i : ℚ_[p])) ∈ projLineToLattice ℓ' := by
      rw [mem_projLineToLattice_iff]
      refine ⟨w', fun _ ↦ rfl, ?_⟩
      rw [hw'_mod, ℓ'.submodule_eq]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [hlat_eq, mem_projLineToLattice_iff] at hw'_in
    rcases hw'_in with ⟨u, hu, hu_mem⟩
    have hu_eq : u = w' := funext fun i ↦ PadicInt.coe_inj.1 (hu i)
    rwa [← hw'_mod, ← hu_eq]
  · rw [ℓ.submodule_eq, Submodule.span_singleton_le_iff_mem]
    let w : Fin 2 → ℤ_[p] := fun i ↦ ((ℓ.rep i).val : ℤ_[p])
    have hw_mod : vecToZMod p w = ℓ.rep := by
      ext i; simp [vecToZMod, w]
    have hw_in : (fun i ↦ (w i : ℚ_[p])) ∈ projLineToLattice ℓ := by
      rw [mem_projLineToLattice_iff]
      refine ⟨w, fun _ ↦ rfl, ?_⟩
      rw [hw_mod, ℓ.submodule_eq]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [← hlat_eq, mem_projLineToLattice_iff] at hw_in
    rcases hw_in with ⟨u, hu, hu_mem⟩
    have hu_eq : u = w := funext fun i ↦ PadicInt.coe_inj.1 (hu i)
    rwa [← hw_mod, ← hu_eq]

/-- Explicit bijection between the neighbors of `stdVertex p` in `padicTree p` and the
projective line `ℙ (ZMod p) (Fin 2 → ZMod p)` over `𝔽_p`. -/
def padicTreeNeighborStdEquiv (p : ℕ) [Fact p.Prime] :
    (padicTree p).neighborSet (stdVertex p) ≃ ℙ (ZMod p) (Fin 2 → ZMod p) :=
  Equiv.symm <| Equiv.ofBijective
    (fun ℓ ↦ ⟨LatticeVertex.mk (projLineToLattice ℓ), isAdjacent_stdVertex_projLineToLattice ℓ⟩)
    ⟨fun ℓ₁ ℓ₂ h ↦ by
      have hsub := congrArg Subtype.val h
      obtain ⟨ℓ, hℓ, huniq⟩ := existsUnique_projLine_of_adj_stdVertex
        (isAdjacent_stdVertex_projLineToLattice ℓ₁)
      exact (huniq ℓ₁ rfl).trans (huniq ℓ₂ hsub.symm).symm,
    fun ⟨v, hv⟩ ↦ by
      obtain ⟨ℓ, hℓ, -⟩ := existsUnique_projLine_of_adj_stdVertex hv
      exact ⟨ℓ, Subtype.ext hℓ⟩⟩

/-- For any `g : GL (Fin 2) ℚ_[p]`, left multiplication by `g` induces an equivalence between the
neighbors of `v` and the neighbors of `g • v` in `padicTree p`. -/
def padicTreeNeighborSmulEquiv {p : ℕ} [Fact p.Prime] (g : GL (Fin 2) ℚ_[p])
    (v : LatticeVertex ℤ_[p] ℚ_[p] 2) :
    (padicTree p).neighborSet v ≃ (padicTree p).neighborSet (g • v) where
  toFun u := ⟨g • u.1, by
    change (padicTree p).Adj (g • v) (g • u.1)
    rw [padicTree_adj_iff, isAdjacent_smul_iff]
    exact u.2⟩
  invFun w := ⟨g⁻¹ • w.1, by
    change (padicTree p).Adj v (g⁻¹ • w.1)
    rw [padicTree_adj_iff, ← isAdjacent_smul_iff (p : ℤ_[p]) g, smul_inv_smul]
    exact w.2⟩
  left_inv u := Subtype.ext (inv_smul_smul g u.1)
  right_inv w := Subtype.ext (smul_inv_smul g w.1)

/-- The Bruhat–Tits $p$-adic tree is locally finite. -/
instance instLocallyFinitePadicTree (p : ℕ) [Fact p.Prime] :
    (padicTree p).LocallyFinite := by
  intro v
  have hfin : Finite ((padicTree p).neighborSet v) := by
    obtain ⟨L, rfl⟩ := LatticeVertex.mk_surjective v
    obtain ⟨g, hg⟩ := exists_smul_stdLattice L
    have hv_eq : LatticeVertex.mk L = g • stdVertex p := by
      rw [stdVertex_def, ← hg]
      rfl
    rw [hv_eq]
    have : Finite (ℙ (ZMod p) (Fin 2 → ZMod p)) := Projectivization.finite_of_finite _ _
    exact Finite.of_equiv _
      ((padicTreeNeighborSmulEquiv g (stdVertex p)).symm.trans (padicTreeNeighborStdEquiv p)).symm
  exact Fintype.ofFinite _

/-- The Bruhat–Tits $p$-adic tree is `(p + 1)`-regular. -/
theorem padicTree_isRegularOfDegree (p : ℕ) [Fact p.Prime] :
    (padicTree p).IsRegularOfDegree (p + 1) := by
  classical
  intro v
  obtain ⟨L, rfl⟩ := LatticeVertex.mk_surjective v
  obtain ⟨g, hg⟩ := exists_smul_stdLattice L
  have hv_eq : LatticeVertex.mk L = g • stdVertex p := by
    rw [stdVertex_def, ← hg]
    rfl
  rw [hv_eq]
  have e : (padicTree p).neighborSet (g • stdVertex p) ≃ ℙ (ZMod p) (Fin 2 → ZMod p) :=
    (padicTreeNeighborSmulEquiv g (stdVertex p)).symm.trans (padicTreeNeighborStdEquiv p)
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  have hcard : Nat.card (ℙ (ZMod p) (Fin 2 → ZMod p)) = Nat.card (ZMod p) + 1 :=
    Projectivization.card_of_finrank_two (ZMod p) (Fin 2 → ZMod p)
      (Module.finrank_fin_fun (ZMod p))
  rw [hcard, Nat.card_zmod]

end BruhatTits
